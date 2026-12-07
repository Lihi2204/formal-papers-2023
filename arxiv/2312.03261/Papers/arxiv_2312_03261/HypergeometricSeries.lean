module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kuznetsov, "Series expansions for
   the Riemann zeta function", arXiv:2312.03261v2, https://arxiv.org/abs/2312.03261. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GeneralizedOneTwo
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Logic.Equiv.Nat
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel

/-!
# Generalized Hypergeometric Series ${}_1F_2(1; b_1, b_2; z)$ and Rational Cosecant Identities

This module defines the rational cosecant kernel $g(z) = \pi r / \sin(\pi r z)$ and proves the
Pochhammer, contour-shift, and series reduction identities (in terms of canonical
`Complex.hypergeometric1F2`) required for Examples 3 and 4 of `arXiv:2312.03261v2`:

1. **Pochhammer and ${}_1F_2(1; b_1, b_2; z)$ series helpers**:
   the simplified series representation `hypergeometric1F2_one_eq_tsum` of canonical
   `Complex.hypergeometric1F2 1 b₁ b₂ z`, nonvanishing `ascPochhammer_eval_ne_zero`, the
   Pochhammer duplication identity `ascPochhammer_two_mul_eval`, and the Gamma shift formula
   `gamma_add_nat_eq_ascPochhammer_mul`.
2. **Rational cosecant kernel $g(z) = \pi r / \sin(\pi r z)$**:
   `ratCosecKernel`, oddness `ratCosecKernel_neg`, half-argument specialization
   `ratCosecKernel_half_eq`, holomorphicity on the punctured strip $\{z : |\mathrm{Re}\,z| < 1/r,
   z \ne 0\}$ (`differentiableAt_ratCosecKernel`, `differentiableOn_ratCosecKernel`), simple pole
   of residue $1$ at $z = 0$ (`tendsto_mul_ratCosecKernel_nhdsNE_zero`), vertical exponential
   decay (`exists_norm_ratCosecKernel_le_exp_of_one_lt_abs_im`), uniform inverse-sine bounds on
   vertical lines bounded away from poles (`norm_inv_sin_shifted_le_of_dist_poles`), and the
   existence of pole-avoiding contour shift lines (`exists_contour_shift_seq_avoiding_poles`).
3. **Quarter-rational ($r = 1/4$) trigonometric and ${}_1F_2$ identities**:
   splitting the first residue series into even and odd indices
   (`ratCosec_quarter_first_series_eq`), reducing the second residue series via Euler reflection
   and Pochhammer duplication (`ratCosec_quarter_second_seriesLog_eq`), and combining both on
   the logarithmic sheet (`ratCosec_quarter_seriesLog_eq_hypergeom`) and principal punctured plane
   (`ratCosec_quarter_series_eq_hypergeom`).

## Source correspondence

* Examples 3 and 4 (lines 460–540) of `arXiv:2312.03261v2`: rational cosecant kernel
  $g(z) = \pi r / \sin(\pi r z)$, contour-shift lines $\gamma_k \to -\infty$ bounded away from
  poles, and the $r = 1/4$ series simplification in terms of $\cos x$, $\sin x$, and
  ${}_1F_2(1; 1/2 - s/4, 1 - s/4; -x^2/4)$.
-/

public section

noncomputable section

open Complex Real Filter Finset Set
open scoped Nat Topology

namespace Papers.arxiv_2312_03261

/-! ### 1. Pochhammer and ${}_1F_2(1; b_1, b_2; z)$ Series Helpers -/

private lemma eval_ascPochhammer_one (n : ℕ) :
    (ascPochhammer ℂ n).eval 1 = (n ! : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast
    ring

/-- Simplified series representation of canonical `Complex.hypergeometric1F2 1 b₁ b₂ z`, where the
numerator factor `(1)_m = m!` cancels `m!` in the denominator. -/
theorem hypergeometric1F2_one_eq_tsum (b₁ b₂ z : ℂ) :
    Complex.hypergeometric1F2 1 b₁ b₂ z =
      ∑' m : ℕ, z ^ m / ((ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ m).eval b₂) := by
  rw [Complex.hypergeometric1F2_def]
  refine tsum_congr fun m ↦ ?_
  have hfac : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [eval_ascPochhammer_one, mul_comm ((ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ m).eval b₂),
    div_mul_eq_div_div, div_self hfac]
  ring

/-- If `b` is not a nonpositive integer, then `(ascPochhammer ℂ m).eval b ≠ 0` for all `m`. -/
theorem ascPochhammer_eval_ne_zero {b : ℂ} (hb : ∀ n : ℕ, b ≠ -(n : ℂ)) (m : ℕ) :
    (ascPochhammer ℂ m).eval b ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    refine mul_ne_zero ih fun h ↦ hb m ?_
    exact eq_neg_of_add_eq_zero_left h

/-- Duplication identity `(a)_{2m} = 4^m (a/2)_m ((a+1)/2)_m` for complex ascending Pochhammer
symbols. -/
theorem ascPochhammer_two_mul_eval (a : ℂ) (m : ℕ) :
    (ascPochhammer ℂ (2 * m)).eval a =
      (4 : ℂ) ^ m * (ascPochhammer ℂ m).eval (a / 2) *
        (ascPochhammer ℂ m).eval ((a + 1) / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval, pow_succ]
    push_cast
    ring

/-- Expansion of `Γ(a + m)` as `(a)_m Γ(a)` when `a` is not a nonpositive integer. -/
theorem gamma_add_nat_eq_ascPochhammer_mul {a : ℂ}
    (ha : ∀ n : ℕ, a ≠ -(n : ℂ)) (m : ℕ) :
    Complex.Gamma (a + (m : ℂ)) = (ascPochhammer ℂ m).eval a * Complex.Gamma a := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hne : a + (m : ℂ) ≠ 0 := fun h ↦ ha m (eq_neg_of_add_eq_zero_left h)
    have hadd : a + ((m + 1 : ℕ) : ℂ) = (a + (m : ℂ)) + 1 := by
      push_cast
      ring
    rw [hadd, Complex.Gamma_add_one _ hne, ih, ascPochhammer_succ_eval]
    ring

/-! ### 2. Rational Cosecant Kernel and Pole / Line Estimates -/

/-- The rational cosecant kernel `g(z) = π r / sin(π r z)`. -/
def ratCosecKernel (r : ℝ) (z : ℂ) : ℂ :=
  ((Real.pi * r : ℝ) : ℂ) / Complex.sin (((Real.pi * r : ℝ) : ℂ) * z)

/-- Unfolding identity for `ratCosecKernel`. -/
theorem ratCosecKernel_def (r : ℝ) (z : ℂ) :
    ratCosecKernel r z =
      ((Real.pi * r : ℝ) : ℂ) / Complex.sin (((Real.pi * r : ℝ) : ℂ) * z) := by
  rfl

/-- Oddness `ratCosecKernel r (-z) = -ratCosecKernel r z`. -/
@[simp]
theorem ratCosecKernel_neg (r : ℝ) (z : ℂ) :
    ratCosecKernel r (-z) = -ratCosecKernel r z := by
  simp [ratCosecKernel_def, mul_neg, Complex.sin_neg, div_neg]

/-- Specialization of `ratCosecKernel` at `r = 1 / 2`. -/
theorem ratCosecKernel_half_eq (z : ℂ) :
    ratCosecKernel (1 / 2) z =
      ((Real.pi / 2 : ℝ) : ℂ) / Complex.sin (((Real.pi / 2 : ℝ) : ℂ) * z) := by
  simp [ratCosecKernel_def, div_eq_mul_inv]

/-- Nonvanishing of `sin(π r z)` on the punctured open strip `{z : |Re z| < 1 / r ∧ z ≠ 0}`
for `0 < r`. -/
theorem sin_pi_mul_ne_zero_of_abs_re_lt_inv {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hre : |z.re| < 1 / r) (hz : z ≠ 0) :
    Complex.sin (((Real.pi * r : ℝ) : ℂ) * z) ≠ 0 := by
  intro hsin
  have hsplit : ((Real.pi * r : ℝ) : ℂ) * z =
      ((Real.pi * r * z.re : ℝ) : ℂ) + ((Real.pi * r * z.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [mul_assoc]
  have hnorm : ‖Complex.sin (((Real.pi * r : ℝ) : ℂ) * z)‖ ^ 2 = 0 := by
    rw [hsin, norm_zero, zero_pow two_ne_zero]
  rw [hsplit, ExplicitPrimeAbundancy.sq_norm_sin_add_mul_I] at hnorm
  have hsin_re : Real.sin (Real.pi * r * z.re) = 0 := by
    nlinarith [sq_nonneg (Real.sin (Real.pi * r * z.re)),
      sq_nonneg (Real.sinh (Real.pi * r * z.im))]
  have hsinh_im : Real.sinh (Real.pi * r * z.im) = 0 := by
    nlinarith [sq_nonneg (Real.sin (Real.pi * r * z.re)),
      sq_nonneg (Real.sinh (Real.pi * r * z.im))]
  have him0 : z.im = 0 := by
    have hexp : Real.exp (Real.pi * r * z.im) = Real.exp (-(Real.pi * r * z.im)) := by
      linarith [Real.sinh_eq (Real.pi * r * z.im)]
    have hprod : Real.pi * r * z.im = 0 := by linarith [Real.exp_injective hexp]
    exact (mul_eq_zero.mp hprod).resolve_left (mul_pos Real.pi_pos hr).ne'
  rw [Real.sin_eq_zero_iff] at hsin_re
  obtain ⟨k, hk⟩ := hsin_re
  have hkre : (k : ℝ) = r * z.re := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi] at hk ⊢
    linarith
  have hk_abs : |(k : ℝ)| < 1 := by
    rw [hkre, abs_mul, abs_of_pos hr]
    calc r * |z.re| < r * (1 / r) := mul_lt_mul_of_pos_left hre hr
      _ = 1 := mul_one_div_cancel hr.ne'
  have hk0 : k = 0 := by
    rw [abs_lt] at hk_abs
    have hlt1 : (-1 : ℤ) < k := by exact_mod_cast hk_abs.1
    have hlt2 : k < (1 : ℤ) := by exact_mod_cast hk_abs.2
    omega
  have hre0 : z.re = 0 := by
    rw [hk0, Int.cast_zero] at hkre
    exact (mul_eq_zero.mp hkre.symm).resolve_left hr.ne'
  apply hz
  apply Complex.ext <;> simp [hre0, him0]

/-- Complex differentiability of `ratCosecKernel r` at every nonzero point of `{z : |Re z| < 1 / r}`
when `0 < r`. -/
theorem differentiableAt_ratCosecKernel {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hre : |z.re| < 1 / r) (hz : z ≠ 0) :
    DifferentiableAt ℂ (ratCosecKernel r) z := by
  unfold ratCosecKernel
  refine (differentiableAt_const _).div ?_ (sin_pi_mul_ne_zero_of_abs_re_lt_inv hr hre hz)
  exact (Complex.differentiable_sin _).comp z
    ((differentiableAt_const _).mul differentiableAt_id)

/-- Complex differentiability of `ratCosecKernel r` on the punctured open strip
`{z : |Re z| < 1 / r ∧ z ≠ 0}` when `0 < r`. -/
theorem differentiableOn_ratCosecKernel {r : ℝ} (hr : 0 < r) :
    DifferentiableOn ℂ (ratCosecKernel r) {z : ℂ | |z.re| < 1 / r ∧ z ≠ 0} :=
  fun _ hz ↦ (differentiableAt_ratCosecKernel hr hz.1 hz.2).differentiableWithinAt

/-- Simple pole of residue `1` at `z = 0`: `z * ratCosecKernel r z → 1` as `z → 0` (`z ≠ 0`)
for `0 < r`. -/
theorem tendsto_mul_ratCosecKernel_nhdsNE_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun z : ℂ ↦ z * ratCosecKernel r z) (𝓝[≠] 0) (𝓝 1) := by
  set c : ℂ := ((Real.pi * r : ℝ) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos Real.pi_pos hr).ne'
  have hq_diff : DifferentiableAt ℂ (dslope Complex.sin 0) 0 :=
    ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
      Complex.differentiable_sin.differentiableOn).differentiableAt Filter.univ_mem
  have hd0 : dslope Complex.sin 0 0 = 1 := by
    rw [dslope_same, Complex.deriv_sin, Complex.cos_zero]
  have hmul_tend : Tendsto (fun z : ℂ ↦ c * z) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun z : ℂ ↦ c * z) 0 :=
      continuousAt_const.mul continuousAt_id
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hq_tend : Tendsto (fun z : ℂ ↦ dslope Complex.sin 0 (c * z)) (𝓝[≠] 0) (𝓝 1) := by
    rw [← hd0]
    exact hq_diff.continuousAt.tendsto.comp hmul_tend
  have hinv_tend : Tendsto (fun z : ℂ ↦ (dslope Complex.sin 0 (c * z))⁻¹) (𝓝[≠] 0) (𝓝 1) := by
    simpa using hq_tend.inv₀ one_ne_zero
  refine hinv_tend.congr' ?_
  have hev_ne : ∀ᶠ z : ℂ in 𝓝[≠] 0, dslope Complex.sin 0 (c * z) ≠ 0 :=
    hq_tend.eventually_ne one_ne_zero
  filter_upwards [self_mem_nhdsWithin, hev_ne] with z hz hqne
  have hz0 : z ≠ 0 := hz
  have hsin : Complex.sin (c * z) = (c * z) * dslope Complex.sin 0 (c * z) := by
    have h := sub_smul_dslope Complex.sin 0 (c * z)
    rw [Complex.sin_zero, sub_zero, sub_zero, smul_eq_mul] at h
    exact h.symm
  rw [ratCosecKernel_def]
  change (dslope Complex.sin 0 (c * z))⁻¹ = z * (c / Complex.sin (c * z))
  rw [hsin]
  field_simp [hc, hz0, hqne]

/-- Exponential vertical decay of `ratCosecKernel r z` for `|Im z| > 1` when `0 < r`. -/
theorem exists_norm_ratCosecKernel_le_exp_of_one_lt_abs_im {r : ℝ} (hr : 0 < r) :
    ∃ C > 0, ∀ z : ℂ, 1 < |z.im| →
      ‖ratCosecKernel r z‖ < C * Real.exp ((-2 * Real.pi * r) * |z.im| / 2) := by
  set α : ℝ := Real.pi * r
  have hα : 0 < α := mul_pos Real.pi_pos hr
  refine ⟨1 + 2 * α, by positivity, fun z hz ↦ ?_⟩
  set u : ℝ := α * |z.im|
  have hu_gt : α < u := by
    simpa [u] using mul_lt_mul_of_pos_left hz hα
  have hu : 0 < u := hα.trans hu_gt
  have hsplit : ((Real.pi * r : ℝ) : ℂ) * z =
      ((α * z.re : ℝ) : ℂ) + ((α * z.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [α, mul_assoc]
  have hsinh_le : Real.sinh u ≤ ‖Complex.sin (((Real.pi * r : ℝ) : ℂ) * z)‖ := by
    rw [hsplit]
    have h1 := ExplicitPrimeAbundancy.abs_sinh_le_norm_sin_add_mul_I (α * z.re) (α * z.im)
    rwa [ExplicitPrimeAbundancy.abs_sinh_eq_sinh_abs, abs_mul, abs_of_pos hα] at h1
  have hsinh_pos : 0 < Real.sinh u := by
    rw [Real.sinh_eq]
    have hlt : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hinv_sinh : (Real.sinh u)⁻¹ ≤ (u⁻¹ + 2) * Real.exp (-u) :=
    ExplicitPrimeAbundancy.inv_sinh_le_of_pos hu
  have hu_inv : u⁻¹ < α⁻¹ := inv_strictAnti₀ hα hu_gt
  have hexp_eq : Real.exp ((-2 * Real.pi * r) * |z.im| / 2) = Real.exp (-u) := by
    congr 1
    simp only [u, α]
    ring
  rw [ratCosecKernel_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hα.le, hexp_eq]
  calc α / ‖Complex.sin (((Real.pi * r : ℝ) : ℂ) * z)‖
      ≤ α / Real.sinh u := div_le_div_of_nonneg_left hα.le hsinh_pos hsinh_le
    _ = α * (Real.sinh u)⁻¹ := div_eq_mul_inv _ _
    _ ≤ α * ((u⁻¹ + 2) * Real.exp (-u)) := mul_le_mul_of_nonneg_left hinv_sinh hα.le
    _ < α * ((α⁻¹ + 2) * Real.exp (-u)) :=
        mul_lt_mul_of_pos_left
          (mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos (-u))) hα
    _ = (1 + 2 * α) * Real.exp (-u) := by
        have hα_ne : α ≠ 0 := hα.ne'
        field_simp [hα_ne]

/-- Uniform lower bound on `‖Complex.sin z‖` when `z.re` has distance at least `δ > 0` from every
integer multiple of `π`. -/
theorem sin_min_le_norm_sin_of_dist_int_mul_pi {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hdist : ∀ k : ℤ, δ ≤ |z.re - (k : ℝ) * Real.pi|) :
    Real.sin (min δ (Real.pi / 2)) ≤ ‖Complex.sin z‖ := by
  set m : ℤ := round (z.re / Real.pi)
  set t : ℝ := z.re - (m : ℝ) * Real.pi
  have ht_le : |t| ≤ Real.pi / 2 := by
    have hround : |z.re / Real.pi - (m : ℝ)| ≤ 1 / 2 := abs_sub_round (z.re / Real.pi)
    have hmul := mul_le_mul_of_nonneg_left hround Real.pi_pos.le
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have heq : Real.pi * |z.re / Real.pi - (m : ℝ)| = |t| := by
      rw [← abs_of_pos Real.pi_pos, ← abs_mul, abs_of_pos Real.pi_pos]
      congr 1
      simp only [t]
      field_simp [hpi_ne]
    linarith
  have ht_ge : δ ≤ |t| := hdist m
  have hmin_le : min δ (Real.pi / 2) ≤ |t| := min_le_of_left_le ht_ge
  have ht_pi : |t| ≤ Real.pi := ht_le.trans (by linarith [Real.pi_pos])
  have hsin_mono : Real.sin (min δ (Real.pi / 2)) ≤ Real.sin |t| :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [le_min hδ.le (half_pos Real.pi_pos).le]) ht_le hmin_le
  have hsin_abs : Real.sin |t| = |Real.sin z.re| := by
    have hre : z.re = t + (m : ℝ) * Real.pi := by simp [t]
    rw [hre, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at ht_pi ⊢
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0 ht_pi)]
    · rw [abs_of_nonpos ht0] at ht_pi ⊢
      rw [Real.sin_neg, ← abs_neg (Real.sin t), ← Real.sin_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr ht0) ht_pi)]
  have hsplit : z = ((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  calc Real.sin (min δ (Real.pi / 2))
      ≤ Real.sin |t| := hsin_mono
    _ = |Real.sin z.re| := hsin_abs
    _ ≤ ‖Complex.sin (((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * I)‖ :=
        ExplicitPrimeAbundancy.abs_sin_le_norm_sin_add_mul_I z.re z.im
    _ = ‖Complex.sin z‖ := by rw [← hsplit]

/-- Uniform upper bound on `‖(sin(π r (2 w - s)))⁻¹‖` when `w.re` stays at distance at least
`δ > 0` from every pole `(s.re - m / r) / 2` (`m ∈ ℤ`). -/
theorem norm_inv_sin_shifted_le_of_dist_poles {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {s w : ℂ} (hdist : ∀ m : ℤ, δ ≤ |w.re - (s.re - (m : ℝ) / r) / 2|) :
    ‖(Complex.sin (((Real.pi * r : ℝ) : ℂ) * (2 * w - s)))⁻¹‖ ≤
      (Real.sin (min (2 * Real.pi * r * δ) (Real.pi / 2)))⁻¹ := by
  set δ' : ℝ := 2 * Real.pi * r * δ
  have hδ' : 0 < δ' := by positivity
  have hsin_pos : 0 < Real.sin (min δ' (Real.pi / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (lt_min hδ' (half_pos Real.pi_pos))
      ((min_le_right _ _).trans_lt (half_lt_self Real.pi_pos))
  have hdist_pi : ∀ k : ℤ,
      δ' ≤ |(((Real.pi * r : ℝ) : ℂ) * (2 * w - s)).re - (k : ℝ) * Real.pi| := by
    intro k
    have hre : (((Real.pi * r : ℝ) : ℂ) * (2 * w - s)).re - (k : ℝ) * Real.pi =
        (2 * Real.pi * r) * (w.re - (s.re - ((-k : ℤ) : ℝ) / r) / 2) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.sub_re, Complex.re_ofNat, Complex.im_ofNat, Int.cast_neg]
      have hr_ne : r ≠ 0 := hr.ne'
      field_simp [hr_ne]
      ring
    rw [hre, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * r)]
    exact mul_le_mul_of_nonneg_left (hdist (-k)) (by positivity)
  have hlb := sin_min_le_norm_sin_of_dist_int_mul_pi hδ' hdist_pi
  rw [norm_inv]
  exact inv_anti₀ hsin_pos hlb

/-- Existence of a sequence `γ_k → -∞` with `γ_k < γ` staying at distance at least `1 / (8 p)`
from all nonpositive integers `-n` (`n : ℕ`) and all shifted cosecant poles `(s.re - m / r) / 2`
(`m : ℤ`) for `r = p / q`. -/
theorem exists_contour_shift_seq_avoiding_poles {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (s : ℂ) (γ : ℝ) (hγ : 0 < γ) :
    ∃ γ_k : ℕ → ℝ, Tendsto γ_k atTop atBot ∧ (∀ k : ℕ, γ_k k < γ) ∧
      (∀ k : ℕ, ∀ n : ℕ, 1 / (8 * (p : ℝ)) ≤ |γ_k k - -(n : ℝ)|) ∧
      (∀ k : ℕ, ∀ m : ℤ,
        1 / (8 * (p : ℝ)) ≤ |γ_k k - (s.re - (m : ℝ) / ((p : ℝ) / (q : ℝ))) / 2|) := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  set d : ℝ := 1 / (8 * (p : ℝ))
  have hd_pos : 0 < d := by positivity
  have hstep : ∀ K : ℕ, ∃ x : ℝ,
      (-(K + 1 : ℕ) : ℝ) + 2 * d ≤ x ∧ x ≤ -(K : ℝ) - 2 * d ∧
      ∀ m : ℤ, d ≤ |x - (s.re - (m : ℝ) / ((p : ℝ) / (q : ℝ))) / 2| := by
    intro K
    set cand : Finset ℕ := Finset.Icc 1 (4 * p - 1)
    set grid : ℕ → ℝ := fun i ↦ -(K + 1 : ℕ) + (i : ℝ) / (4 * (p : ℝ))
    have hcand_card : cand.card = 4 * p - 1 := by simp [cand]
    set L : ℝ := s.re * (p : ℝ) + (K : ℝ) * (2 * (p : ℝ)) + 1 / 4
    set M₀ : ℤ := ⌊L⌋ + 1
    set J' : Finset ℤ := Finset.Icc M₀ (M₀ + (2 * (p : ℤ) - 1))
    have hJ'_card : J'.card = 2 * p := by
      have hc : J'.card = (2 * (p : ℤ)).toNat := by
        simp only [J', Int.card_Icc]
        congr 1
        ring
      omega
    have hclose_mem_J' : ∀ (i : ℕ) (m : ℤ), i ∈ cand →
        |grid i - (s.re - (m : ℝ) / ((p : ℝ) / (q : ℝ))) / 2| < d →
        m * (q : ℤ) ∈ J' := by
      intro i m hi hlt
      rw [Finset.mem_Icc] at hi
      have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi.1
      have hi2 : (i : ℝ) ≤ 4 * (p : ℝ) - 1 := by
        have hsub_cast : ((4 * p - 1 : ℕ) : ℝ) = 4 * (p : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          ring
        exact hsub_cast ▸ Nat.cast_le.mpr hi.2
      have hgrid_lo : -(K + 1 : ℕ) + 2 * d ≤ grid i := by
        simp only [grid, d]
        have h1 : 2 * (1 / (8 * (p : ℝ))) ≤ (i : ℝ) / (4 * (p : ℝ)) := by
          calc 2 * (1 / (8 * (p : ℝ))) = 1 / (4 * (p : ℝ)) := by
                field_simp [hp_pos.ne']
                ring
            _ ≤ (i : ℝ) / (4 * (p : ℝ)) := div_le_div_of_nonneg_right hi1 (by positivity)
        linarith
      have hgrid_hi : grid i ≤ -(K : ℝ) - 2 * d := by
        simp only [grid, d]
        push_cast
        have h1 : (i : ℝ) / (4 * (p : ℝ)) ≤ 1 - 2 * (1 / (8 * (p : ℝ))) := by
          calc (i : ℝ) / (4 * (p : ℝ))
              ≤ (4 * (p : ℝ) - 1) / (4 * (p : ℝ)) :=
                div_le_div_of_nonneg_right hi2 (by positivity)
            _ = 1 - 2 * (1 / (8 * (p : ℝ))) := by
                field_simp [hp_pos.ne']
                ring
        linarith
      have hpole_eq : (s.re - (m : ℝ) / ((p : ℝ) / (q : ℝ))) / 2 =
          s.re / 2 - ((m * (q : ℤ) : ℤ) : ℝ) / (2 * (p : ℝ)) := by
        push_cast
        field_simp [hp_pos.ne', hq_pos.ne']
      rw [hpole_eq, abs_lt] at hlt
      have hd2p : d * (2 * (p : ℝ)) = 1 / 4 := by
        simp only [d]
        field_simp [hp_pos.ne']
        ring
      have hlo_real : L < ((m * (q : ℤ) : ℤ) : ℝ) := by
        have hlt_hi : s.re / 2 - ((m * (q : ℤ) : ℤ) : ℝ) / (2 * (p : ℝ)) < -(K : ℝ) - d := by
          linarith
        have hmul := mul_lt_mul_of_pos_right hlt_hi (by positivity : 0 < 2 * (p : ℝ))
        have hcancel : (s.re / 2 - ((m * (q : ℤ) : ℤ) : ℝ) / (2 * (p : ℝ))) * (2 * (p : ℝ)) =
            s.re * (p : ℝ) - ((m * (q : ℤ) : ℤ) : ℝ) := by
          field_simp [hp_pos.ne']
        rw [hcancel] at hmul
        simp only [L]
        linarith
      have hhi_real : ((m * (q : ℤ) : ℤ) : ℝ) < L + 2 * (p : ℝ) - 1 / 2 := by
        have hlt_lo : -((K + 1 : ℕ) : ℝ) + d <
            s.re / 2 - ((m * (q : ℤ) : ℤ) : ℝ) / (2 * (p : ℝ)) := by
          linarith
        have hmul := mul_lt_mul_of_pos_right hlt_lo (by positivity : 0 < 2 * (p : ℝ))
        have hcancel : (s.re / 2 - ((m * (q : ℤ) : ℤ) : ℝ) / (2 * (p : ℝ))) * (2 * (p : ℝ)) =
            s.re * (p : ℝ) - ((m * (q : ℤ) : ℤ) : ℝ) := by
          field_simp [hp_pos.ne']
        rw [hcancel] at hmul
        simp only [L]
        push_cast at hmul ⊢
        linarith
      have hlow : M₀ ≤ m * (q : ℤ) := by
        have hfl : (⌊L⌋ : ℝ) < ((m * (q : ℤ) : ℤ) : ℝ) := (Int.floor_le L).trans_lt hlo_real
        have hlt_int : ⌊L⌋ < m * (q : ℤ) := by exact_mod_cast hfl
        omega
      have hhigh : m * (q : ℤ) ≤ M₀ + (2 * (p : ℤ) - 1) := by
        have hfl : L - 1 < (⌊L⌋ : ℝ) := Int.sub_one_lt_floor L
        have hlt_real : ((m * (q : ℤ) : ℤ) : ℝ) < ((M₀ + (2 * (p : ℤ) - 1) + 1 : ℤ) : ℝ) := by
          simp only [M₀, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
            Int.cast_natCast, Int.cast_one]
          push_cast at hhi_real ⊢
          linarith
        have hlt_int : m * (q : ℤ) < M₀ + (2 * (p : ℤ) - 1) + 1 := by exact_mod_cast hlt_real
        omega
      exact Finset.mem_Icc.mpr ⟨hlow, hhigh⟩
    set bad : Finset ℕ := cand.filter fun i ↦
      ∃ m : ℤ, |grid i - (s.re - (m : ℝ) / ((p : ℝ) / (q : ℝ))) / 2| < d
    have hbad_lt : bad.card < cand.card := by
      have hinj : ∀ i₁ ∈ bad, ∀ i₂ ∈ bad,
          ∀ (m₁ m₂ : ℤ),
            |grid i₁ - (s.re - (m₁ : ℝ) / ((p : ℝ) / (q : ℝ))) / 2| < d →
            |grid i₂ - (s.re - (m₂ : ℝ) / ((p : ℝ) / (q : ℝ))) / 2| < d →
            m₁ * (q : ℤ) = m₂ * (q : ℤ) → i₁ = i₂ := by
        intro i₁ _ i₂ _ m₁ m₂ hm₁ hm₂ hmq
        have hpole_eq : (s.re - (m₁ : ℝ) / ((p : ℝ) / (q : ℝ))) / 2 =
            (s.re - (m₂ : ℝ) / ((p : ℝ) / (q : ℝ))) / 2 := by
          have hmq' : ((m₁ * (q : ℤ) : ℤ) : ℝ) = ((m₂ * (q : ℤ) : ℤ) : ℝ) :=
            congrArg Int.cast hmq
          push_cast at hmq'
          have h1 : (m₁ : ℝ) / ((p : ℝ) / (q : ℝ)) = ((m₁ : ℝ) * (q : ℝ)) / (p : ℝ) := by
            field_simp [hp_pos.ne', hq_pos.ne']
          have h2 : (m₂ : ℝ) / ((p : ℝ) / (q : ℝ)) = ((m₂ : ℝ) * (q : ℝ)) / (p : ℝ) := by
            field_simp [hp_pos.ne', hq_pos.ne']
          rw [h1, h2, hmq']
        have hdiff : |grid i₁ - grid i₂| < 2 * d := by
          have hm₂' : |(s.re - (m₂ : ℝ) / ((p : ℝ) / (q : ℝ))) / 2 - grid i₂| < d := by
            rwa [abs_sub_comm]
          calc |grid i₁ - grid i₂|
              ≤ |grid i₁ - (s.re - (m₁ : ℝ) / ((p : ℝ) / (q : ℝ))) / 2| +
                |(s.re - (m₂ : ℝ) / ((p : ℝ) / (q : ℝ))) / 2 - grid i₂| := by
                  rw [hpole_eq]
                  exact abs_sub_le _ _ _
            _ < d + d := add_lt_add hm₁ hm₂'
            _ = 2 * d := by ring
        have hgrid_diff : |grid i₁ - grid i₂| = |(i₁ : ℝ) - (i₂ : ℝ)| / (4 * (p : ℝ)) := by
          simp only [grid]
          have : (-(K + 1 : ℕ) + (i₁ : ℝ) / (4 * (p : ℝ))) -
              (-(K + 1 : ℕ) + (i₂ : ℝ) / (4 * (p : ℝ))) =
              ((i₁ : ℝ) - (i₂ : ℝ)) / (4 * (p : ℝ)) := by ring
          rw [this, abs_div, abs_of_pos (by positivity : 0 < 4 * (p : ℝ))]
        rw [hgrid_diff] at hdiff
        have hlt_one : |(i₁ : ℝ) - (i₂ : ℝ)| < 1 := by
          have hmul := mul_lt_mul_of_pos_right hdiff (by positivity : 0 < 4 * (p : ℝ))
          have h2d : 2 * d * (4 * (p : ℝ)) = 1 := by
            simp only [d]
            field_simp [hp_pos.ne']
            ring
          field_simp [hp_pos.ne'] at hmul
          linarith
        rw [abs_lt] at hlt_one
        have h1 : (i₂ : ℤ) - 1 < (i₁ : ℤ) := by exact_mod_cast (by linarith : (i₂ : ℝ) - 1 < i₁)
        have h2 : (i₁ : ℤ) < (i₂ : ℤ) + 1 := by exact_mod_cast (by linarith : (i₁ : ℝ) < i₂ + 1)
        omega
      choose f hf using fun i (hi : i ∈ bad) ↦ (Finset.mem_filter.mp hi).2
      have hcard_le : bad.card ≤ J'.card := by
        refine Finset.card_le_card_of_injOn (fun i ↦ if hi : i ∈ bad then f i hi * (q : ℤ) else 0)
          (fun i hi ↦ by
            simp only [Finset.mem_coe] at hi ⊢
            simp only [hi, ↓reduceDIte]
            exact hclose_mem_J' i (f i hi) (Finset.mem_filter.mp hi).1 (hf i hi))
          (fun i₁ hi₁ i₂ hi₂ heq ↦ by
            simp only [Finset.mem_coe] at hi₁ hi₂
            simp only [hi₁, hi₂, ↓reduceDIte] at heq
            exact hinj i₁ hi₁ i₂ hi₂ (f i₁ hi₁) (f i₂ hi₂) (hf i₁ hi₁) (hf i₂ hi₂) heq)
      rw [hcand_card]
      rw [hJ'_card] at hcard_le
      omega
    obtain ⟨i, hi_cand, hi_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
    have hi_bounds := Finset.mem_Icc.mp hi_cand
    have hsub_cast : ((4 * p - 1 : ℕ) : ℝ) = 4 * (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    refine ⟨grid i, ?_, ?_, fun m ↦ ?_⟩
    · simp only [grid, d]
      have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi_bounds.1
      calc -(K + 1 : ℕ) + 2 * (1 / (8 * (p : ℝ)))
          = -(K + 1 : ℕ) + 1 / (4 * (p : ℝ)) := by
            field_simp [hp_pos.ne']
            ring
        _ ≤ -(K + 1 : ℕ) + (i : ℝ) / (4 * (p : ℝ)) := by gcongr
    · simp only [grid, d]
      have hi2 : (i : ℝ) ≤ 4 * (p : ℝ) - 1 := hsub_cast ▸ Nat.cast_le.mpr hi_bounds.2
      push_cast
      have h1 : (i : ℝ) / (4 * (p : ℝ)) ≤ 1 - 2 * (1 / (8 * (p : ℝ))) := by
        calc (i : ℝ) / (4 * (p : ℝ))
            ≤ (4 * (p : ℝ) - 1) / (4 * (p : ℝ)) :=
              div_le_div_of_nonneg_right hi2 (by positivity)
          _ = 1 - 2 * (1 / (8 * (p : ℝ))) := by
              field_simp [hp_pos.ne']
              ring
      linarith
    · by_contra hlt
      push Not at hlt
      exact hi_not_bad (Finset.mem_filter.mpr ⟨hi_cand, ⟨m, hlt⟩⟩)
  choose γ_k hlo hhi hpole using hstep
  refine ⟨γ_k, ?_, fun k ↦ ?_, fun k n ↦ ?_, hpole⟩
  · refine tendsto_atBot_mono hhi ?_
    have h1 : Tendsto (fun K : ℕ ↦ -(K : ℝ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    simpa [sub_eq_add_neg] using h1.atBot_add tendsto_const_nhds
  · have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith [hhi k]
  · by_cases hn : n ≤ k
    · have hle : (-(k : ℝ)) ≤ -(n : ℝ) := neg_le_neg (Nat.cast_le.mpr hn)
      have h1 : γ_k k ≤ -(k : ℝ) - 2 * d := hhi k
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hlt : k + 1 ≤ n := by omega
      have hle : -(n : ℝ) ≤ -((k + 1 : ℕ) : ℝ) := neg_le_neg (Nat.cast_le.mpr hlt)
      have h1 : -((k + 1 : ℕ) : ℝ) + 2 * d ≤ γ_k k := hlo k
      rw [abs_of_nonneg (by linarith)]
      linarith

/-! ### 3. Quarter-Rational ($r = 1/4$) Trigonometric and ${}_1F_2$ Identities -/

/-- Nonvanishing of `sin(π s / 4)` when `s ∉ 2 ℤ`. -/
theorem sin_pi_mul_div_four_ne_zero {s : ℂ} (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) :
    Complex.sin ((Real.pi : ℂ) * s / 4) ≠ 0 := by
  intro hsin
  rw [Complex.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  apply hs (2 * k)
  push_cast
  have hmul : (Real.pi : ℂ) * s = (Real.pi : ℂ) * (4 * (k : ℂ)) := by
    linear_combination 4 * hk
  have hs_eq : s = 4 * (k : ℂ) := mul_left_cancel₀ hpi hmul
  linear_combination hs_eq

/-- Nonvanishing of `cos(π s / 4)` when `s ∉ 2 ℤ`. -/
theorem cos_pi_mul_div_four_ne_zero {s : ℂ} (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) :
    Complex.cos ((Real.pi : ℂ) * s / 4) ≠ 0 := by
  intro hcos
  rw [Complex.cos_eq_zero_iff] at hcos
  obtain ⟨k, hk⟩ := hcos
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  apply hs (2 * k + 1)
  push_cast
  have hmul : (Real.pi : ℂ) * s = (Real.pi : ℂ) * (2 * (2 * (k : ℂ) + 1)) := by
    linear_combination 4 * hk
  exact mul_left_cancel₀ hpi hmul

/-- Nonvanishing of `sin(π s / 2)` when `s ∉ 2 ℤ`. -/
theorem sin_pi_mul_div_two_ne_zero {s : ℂ} (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) :
    Complex.sin ((Real.pi : ℂ) * s / 2) ≠ 0 := by
  intro hsin
  rw [Complex.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  apply hs k
  have hmul : (Real.pi : ℂ) * s = (Real.pi : ℂ) * (2 * (k : ℂ)) := by
    linear_combination 2 * hk
  exact mul_left_cancel₀ hpi hmul

private lemma half_sub_div_four_ne_neg_nat {s : ℂ} (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) (n : ℕ) :
    1 / 2 - s / 4 ≠ -(n : ℂ) := by
  intro h
  apply hs (2 * (n : ℤ) + 1)
  push_cast
  linear_combination -4 * h

private lemma one_sub_div_four_ne_neg_nat {s : ℂ} (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) (n : ℕ) :
    1 - s / 4 ≠ -(n : ℂ) := by
  intro h
  apply hs (2 * (n : ℤ) + 2)
  push_cast
  linear_combination -4 * h

private lemma one_sub_div_two_ne_neg_nat {s : ℂ} (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) (n : ℕ) :
    1 - s / 2 ≠ -(n : ℂ) := by
  intro h
  apply hs ((n : ℤ) + 1)
  push_cast
  linear_combination -2 * h

private lemma sin_add_nat_mul_pi (z : ℂ) (m : ℕ) :
    Complex.sin (z + (m : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ m * Complex.sin z := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hadd : z + ((m + 1 : ℕ) : ℂ) * (Real.pi : ℂ) =
        (z + (m : ℂ) * (Real.pi : ℂ)) + (Real.pi : ℂ) := by
      push_cast
      ring
    rw [hadd, Complex.sin_add_pi, ih, pow_succ]
    ring

private lemma sin_sub_nat_mul_two_pi (z : ℂ) (m : ℕ) :
    Complex.sin (z - (m : ℂ) * (2 * (Real.pi : ℂ))) = Complex.sin z := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsub : z - ((m + 1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ)) =
        (z - (m : ℂ) * (2 * (Real.pi : ℂ))) - 2 * (Real.pi : ℂ) := by
      push_cast
      ring
    rw [hsub, Complex.sin_sub_two_pi, ih]

private lemma tsum_nat_eq_even_add_odd {f : ℕ → ℂ} (hf : Summable f) :
    (∑' n : ℕ, f n) = (∑' m : ℕ, f (2 * m)) + ∑' m : ℕ, f (2 * m + 1) := by
  rw [← Equiv.tsum_eq Equiv.natSumNatEquivNat]
  have hf' : Summable (fun x : ℕ ⊕ ℕ ↦ f (Equiv.natSumNatEquivNat x)) :=
    (Equiv.summable_iff Equiv.natSumNatEquivNat).mpr hf
  rw [Summable.tsum_sum (hf'.comp_injective Sum.inl_injective)
    (hf'.comp_injective Sum.inr_injective)]
  rfl

/-- Even/odd trigonometric reduction of the first residue series in Example 4 at `r = 1 / 4`. -/
theorem ratCosec_quarter_first_series_eq {s : ℂ} (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) (x : ℂ) :
    -(Real.pi / 4 : ℂ) *
      ∑' n : ℕ, (-1 : ℂ) ^ n / Complex.sin ((Real.pi : ℂ) * (2 * (n : ℂ) + s) / 4) *
        (x ^ n / (n ! : ℂ)) =
    -(Real.pi / 4 : ℂ) * (Complex.cos x / Complex.sin ((Real.pi : ℂ) * s / 4)) +
      (Real.pi / 4 : ℂ) * (Complex.sin x / Complex.cos ((Real.pi : ℂ) * s / 4)) := by
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * s / 4) ≠ 0 := sin_pi_mul_div_four_ne_zero hs
  have hcos_ne : Complex.cos ((Real.pi : ℂ) * s / 4) ≠ 0 := cos_pi_mul_div_four_ne_zero hs
  set a : ℕ → ℂ := fun n ↦
    (-1 : ℂ) ^ n / Complex.sin ((Real.pi : ℂ) * (2 * (n : ℂ) + s) / 4) *
      (x ^ n / (n ! : ℂ))
  have ha_even : ∀ m : ℕ, a (2 * m) =
      (Complex.sin ((Real.pi : ℂ) * s / 4))⁻¹ *
        ((-1 : ℂ) ^ m * x ^ (2 * m) / ((2 * m)! : ℂ)) := by
    intro m
    have harg : (Real.pi : ℂ) * (2 * ((2 * m : ℕ) : ℂ) + s) / 4 =
        (Real.pi : ℂ) * s / 4 + (m : ℂ) * (Real.pi : ℂ) := by
      push_cast
      ring
    have hsin_m : Complex.sin ((Real.pi : ℂ) * (2 * ((2 * m : ℕ) : ℂ) + s) / 4) =
        (-1 : ℂ) ^ m * Complex.sin ((Real.pi : ℂ) * s / 4) := by
      rw [harg, sin_add_nat_mul_pi]
    have hm1_even : (-1 : ℂ) ^ (2 * m) = 1 := by
      rw [pow_mul]
      norm_num
    have hm1_inv : ((-1 : ℂ) ^ m)⁻¹ = (-1 : ℂ) ^ m := by
      rw [← inv_pow, inv_neg, inv_one]
    simp only [a]
    rw [hsin_m, hm1_even, one_div, mul_inv, hm1_inv]
    ring
  have ha_odd : ∀ m : ℕ, a (2 * m + 1) =
      -(Complex.cos ((Real.pi : ℂ) * s / 4))⁻¹ *
        ((-1 : ℂ) ^ m * x ^ (2 * m + 1) / ((2 * m + 1)! : ℂ)) := by
    intro m
    have harg : (Real.pi : ℂ) * (2 * ((2 * m + 1 : ℕ) : ℂ) + s) / 4 =
        ((Real.pi : ℂ) * s / 4 + (Real.pi : ℂ) / 2) + (m : ℂ) * (Real.pi : ℂ) := by
      push_cast
      ring
    have hsin_m : Complex.sin ((Real.pi : ℂ) * (2 * ((2 * m + 1 : ℕ) : ℂ) + s) / 4) =
        (-1 : ℂ) ^ m * Complex.cos ((Real.pi : ℂ) * s / 4) := by
      rw [harg, sin_add_nat_mul_pi, Complex.sin_add_pi_div_two]
    have hm1_odd : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    have hm1_inv : ((-1 : ℂ) ^ m)⁻¹ = (-1 : ℂ) ^ m := by
      rw [← inv_pow, inv_neg, inv_one]
    simp only [a]
    rw [hsin_m, hm1_odd, div_eq_mul_inv, mul_inv, hm1_inv]
    ring
  have ha_summable : Summable a := by
    set c : ℝ := min ‖Complex.sin ((Real.pi : ℂ) * s / 4)‖ ‖Complex.cos ((Real.pi : ℂ) * s / 4)‖
    have hc : 0 < c := lt_min (norm_pos_iff.mpr hsin_ne) (norm_pos_iff.mpr hcos_ne)
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ c⁻¹ * (‖x‖ ^ n / (n ! : ℝ)))
      ((Real.summable_pow_div_factorial ‖x‖).mul_left c⁻¹) fun n ↦ ?_
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [ha_even m, norm_mul, norm_inv, Complex.norm_div, norm_mul, norm_pow,
        norm_neg, norm_one, one_pow, one_mul, norm_pow, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact inv_anti₀ hc (min_le_left _ _)
    · rw [ha_odd m, norm_mul, norm_neg, norm_inv, Complex.norm_div, norm_mul, norm_pow,
        norm_neg, norm_one, one_pow, one_mul, norm_pow, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact inv_anti₀ hc (min_le_right _ _)
  have hsplit : (∑' n : ℕ, a n) =
      Complex.cos x / Complex.sin ((Real.pi : ℂ) * s / 4) -
        Complex.sin x / Complex.cos ((Real.pi : ℂ) * s / 4) := by
    rw [tsum_nat_eq_even_add_odd ha_summable]
    have heven_sum : (∑' m : ℕ, a (2 * m)) =
        Complex.cos x / Complex.sin ((Real.pi : ℂ) * s / 4) := by
      simp_rw [ha_even]
      rw [tsum_mul_left, ← Complex.cos_eq_tsum, div_eq_inv_mul]
      ring
    have hodd_sum : (∑' m : ℕ, a (2 * m + 1)) =
        -(Complex.sin x / Complex.cos ((Real.pi : ℂ) * s / 4)) := by
      simp_rw [ha_odd]
      rw [tsum_mul_left, ← Complex.sin_eq_tsum, div_eq_inv_mul]
      ring
    rw [heven_sum, hodd_sum, sub_eq_add_neg]
  change -(Real.pi / 4 : ℂ) * (∑' n : ℕ, a n) = _
  rw [hsplit]
  ring

/-- Hypergeometric ${}_1F_2$ reduction of the second residue series in Example 4 at `r = 1 / 4`
on the logarithmic sheet (`x = exp u`). -/
theorem ratCosec_quarter_second_seriesLog_eq {s : ℂ} (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) (u : ℂ) :
    (1 / 2 : ℂ) * (Real.pi : ℂ) * Complex.exp (-s * u / 2) *
      ∑' m : ℕ, (-1 : ℂ) ^ m / Complex.sin ((Real.pi : ℂ) * (s - 4 * (m : ℂ)) / 2) *
        (Complex.exp (2 * (m : ℂ) * u) / Complex.Gamma (1 - s / 2 + 2 * (m : ℂ))) =
    (1 / 2 : ℂ) * Complex.Gamma (s / 2) * Complex.exp (-s * u / 2) *
      Complex.hypergeometric1F2 1 (1 / 2 - s / 4) (1 - s / 4) (-Complex.exp (2 * u) / 4) := by
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * s / 2) ≠ 0 := sin_pi_mul_div_two_ne_zero hs
  have hgamma_ne : Complex.Gamma (1 - s / 2) ≠ 0 :=
    Complex.Gamma_ne_zero (one_sub_div_two_ne_neg_nat hs)
  have hrefl : (Real.pi : ℂ) /
      (Complex.sin ((Real.pi : ℂ) * s / 2) * Complex.Gamma (1 - s / 2)) =
      Complex.Gamma (s / 2) := by
    have hr := Complex.Gamma_mul_Gamma_one_sub (s / 2)
    have harg : (Real.pi : ℂ) * (s / 2) = (Real.pi : ℂ) * s / 2 := by ring
    rw [harg] at hr
    calc (Real.pi : ℂ) /
          (Complex.sin ((Real.pi : ℂ) * s / 2) * Complex.Gamma (1 - s / 2))
        = ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s / 2)) /
            Complex.Gamma (1 - s / 2) := by rw [div_div]
      _ = (Complex.Gamma (s / 2) * Complex.Gamma (1 - s / 2)) /
            Complex.Gamma (1 - s / 2) := by rw [hr]
      _ = Complex.Gamma (s / 2) := mul_div_cancel_right₀ _ hgamma_ne
  have hterm : ∀ m : ℕ,
      (-1 : ℂ) ^ m / Complex.sin ((Real.pi : ℂ) * (s - 4 * (m : ℂ)) / 2) *
        (Complex.exp (2 * (m : ℂ) * u) / Complex.Gamma (1 - s / 2 + 2 * (m : ℂ))) =
      (1 / (Complex.sin ((Real.pi : ℂ) * s / 2) * Complex.Gamma (1 - s / 2))) *
        ((-Complex.exp (2 * u) / 4) ^ m /
          ((ascPochhammer ℂ m).eval (1 / 2 - s / 4) *
            (ascPochhammer ℂ m).eval (1 - s / 4))) := by
    intro m
    have hsin_m : Complex.sin ((Real.pi : ℂ) * (s - 4 * (m : ℂ)) / 2) =
        Complex.sin ((Real.pi : ℂ) * s / 2) := by
      have harg : (Real.pi : ℂ) * (s - 4 * (m : ℂ)) / 2 =
          (Real.pi : ℂ) * s / 2 - (m : ℂ) * (2 * (Real.pi : ℂ)) := by ring
      rw [harg, sin_sub_nat_mul_two_pi]
    have hgamma_m : Complex.Gamma (1 - s / 2 + 2 * (m : ℂ)) =
        (4 : ℂ) ^ m * (ascPochhammer ℂ m).eval (1 / 2 - s / 4) *
          (ascPochhammer ℂ m).eval (1 - s / 4) * Complex.Gamma (1 - s / 2) := by
      have hadd : 1 - s / 2 + 2 * (m : ℂ) = (1 - s / 2) + ((2 * m : ℕ) : ℂ) := by
        push_cast
        ring
      rw [hadd, gamma_add_nat_eq_ascPochhammer_mul (one_sub_div_two_ne_neg_nat hs) (2 * m),
        ascPochhammer_two_mul_eval]
      have ha1 : (1 - s / 2) / 2 = 1 / 2 - s / 4 := by ring
      have ha2 : (1 - s / 2 + 1) / 2 = 1 - s / 4 := by ring
      rw [ha1, ha2]
    have hexp_m : Complex.exp (2 * (m : ℂ) * u) = (Complex.exp (2 * u)) ^ m := by
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have hnum_m : (-Complex.exp (2 * u) / 4) ^ m =
        (-1 : ℂ) ^ m * (Complex.exp (2 * u)) ^ m / (4 : ℂ) ^ m := by
      rw [div_pow, show -Complex.exp (2 * u) = (-1 : ℂ) * Complex.exp (2 * u) by ring, mul_pow]
    have hp1_ne : (ascPochhammer ℂ m).eval (1 / 2 - s / 4) ≠ 0 :=
      ascPochhammer_eval_ne_zero (half_sub_div_four_ne_neg_nat hs) m
    have hp2_ne : (ascPochhammer ℂ m).eval (1 - s / 4) ≠ 0 :=
      ascPochhammer_eval_ne_zero (one_sub_div_four_ne_neg_nat hs) m
    have h4_ne : (4 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    rw [hsin_m, hgamma_m, hexp_m, hnum_m]
    field_simp [hsin_ne, hgamma_ne, hp1_ne, hp2_ne, h4_ne]
  simp_rw [hterm]
  rw [tsum_mul_left, ← hypergeometric1F2_one_eq_tsum]
  calc (1 / 2 : ℂ) * (Real.pi : ℂ) * Complex.exp (-s * u / 2) *
        (1 / (Complex.sin ((Real.pi : ℂ) * s / 2) * Complex.Gamma (1 - s / 2)) *
          Complex.hypergeometric1F2 1 (1 / 2 - s / 4) (1 - s / 4) (-Complex.exp (2 * u) / 4))
      = (1 / 2 : ℂ) *
          ((Real.pi : ℂ) / (Complex.sin ((Real.pi : ℂ) * s / 2) * Complex.Gamma (1 - s / 2))) *
          Complex.exp (-s * u / 2) *
          Complex.hypergeometric1F2 1 (1 / 2 - s / 4) (1 - s / 4) (-Complex.exp (2 * u) / 4) := by
        ring
    _ = (1 / 2 : ℂ) * Complex.Gamma (s / 2) * Complex.exp (-s * u / 2) *
          Complex.hypergeometric1F2 1 (1 / 2 - s / 4) (1 - s / 4) (-Complex.exp (2 * u) / 4) := by
        rw [hrefl]

/-- Complete Example 4 series identity at `r = 1 / 4` on the universal logarithmic covering
`u : ℂ` (`x = exp u`). -/
theorem ratCosec_quarter_seriesLog_eq_hypergeom {s : ℂ} (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) (u : ℂ) :
    (-(Real.pi / 4 : ℂ) *
      ∑' n : ℕ, (-1 : ℂ) ^ n / Complex.sin ((Real.pi : ℂ) * (2 * (n : ℂ) + s) / 4) *
        ((Complex.exp u) ^ n / (n ! : ℂ))) +
    ((1 / 2 : ℂ) * (Real.pi : ℂ) * Complex.exp (-s * u / 2) *
      ∑' m : ℕ, (-1 : ℂ) ^ m / Complex.sin ((Real.pi : ℂ) * (s - 4 * (m : ℂ)) / 2) *
        (Complex.exp (2 * (m : ℂ) * u) / Complex.Gamma (1 - s / 2 + 2 * (m : ℂ)))) =
    -(Real.pi / 4 : ℂ) * (Complex.cos (Complex.exp u) / Complex.sin ((Real.pi : ℂ) * s / 4)) +
      (Real.pi / 4 : ℂ) * (Complex.sin (Complex.exp u) / Complex.cos ((Real.pi : ℂ) * s / 4)) +
      (1 / 2 : ℂ) * Complex.Gamma (s / 2) * Complex.exp (-s * u / 2) *
        Complex.hypergeometric1F2 1 (1 / 2 - s / 4) (1 - s / 4) (-Complex.exp (2 * u) / 4) := by
  rw [ratCosec_quarter_first_series_eq hs (Complex.exp u),
    ratCosec_quarter_second_seriesLog_eq hs u]

/-- Principal-branch Example 4 series identity at `r = 1 / 4` for `x ≠ 0`. -/
theorem ratCosec_quarter_series_eq_hypergeom {s x : ℂ}
    (hs : ∀ k : ℤ, s ≠ 2 * (k : ℂ)) (hx : x ≠ 0) :
    (-(Real.pi / 4 : ℂ) *
      ∑' n : ℕ, (-1 : ℂ) ^ n / Complex.sin ((Real.pi : ℂ) * (2 * (n : ℂ) + s) / 4) *
        (x ^ n / (n ! : ℂ))) +
    ((1 / 2 : ℂ) * (Real.pi : ℂ) * x ^ (-s / 2) *
      ∑' m : ℕ, (-1 : ℂ) ^ m / Complex.sin ((Real.pi : ℂ) * (s - 4 * (m : ℂ)) / 2) *
        (x ^ (2 * m) / Complex.Gamma (1 - s / 2 + 2 * (m : ℂ)))) =
    -(Real.pi / 4 : ℂ) * (Complex.cos x / Complex.sin ((Real.pi : ℂ) * s / 4)) +
      (Real.pi / 4 : ℂ) * (Complex.sin x / Complex.cos ((Real.pi : ℂ) * s / 4)) +
      (1 / 2 : ℂ) * Complex.Gamma (s / 2) * x ^ (-s / 2) *
        Complex.hypergeometric1F2 1 (1 / 2 - s / 4) (1 - s / 4) (-x ^ 2 / 4) := by
  set u : ℂ := Complex.log x
  have hexp_u : Complex.exp u = x := Complex.exp_log hx
  have hcpow : x ^ (-s / 2) = Complex.exp (-s * u / 2) := by
    rw [Complex.cpow_def_of_ne_zero hx]
    congr 1
    simp only [u]
    ring
  have hexp_2mu : ∀ m : ℕ, Complex.exp (2 * (m : ℂ) * u) = x ^ (2 * m) := by
    intro m
    have hmul : 2 * (m : ℂ) * u = ((2 * m : ℕ) : ℂ) * u := by
      push_cast
      ring
    rw [hmul, Complex.exp_nat_mul, hexp_u]
  have hexp_2u : Complex.exp (2 * u) = x ^ 2 := by
    have hmul : 2 * u = ((2 : ℕ) : ℂ) * u := by norm_num
    rw [hmul, Complex.exp_nat_mul, hexp_u]
  have hmain := ratCosec_quarter_seriesLog_eq_hypergeom hs u
  simpa only [hexp_u, hcpow, hexp_2mu, hexp_2u] using hmain

end Papers.arxiv_2312_03261
