module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govind S. Krishnaswami, T. R. Vishnu,
   "Screwon spectral statistics and dispersion relation in the quantum Rajeev-Ranken model",
   arXiv:2312.13122 (v1), https://arxiv.org/abs/2312.13122, DOI:
   https://doi.org/10.1016/j.physd.2024.134170. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Statistics: Spacing Ratios, Number Variance, and Spectral Rigidity

Formalizes Sections 5.2, 5.3, 5.4 and Appendix A (`s:number-variance`, `s:spectral-rigidity`,
`a:spectral-rigidity`, Eqs. 35–49, lines 501–729 and 822–840) of Krishnaswami and Vishnu
(`arXiv:2312.13122v1`):
1. Poisson $i$-th nearest-neighbor spacing distribution $P_i(s) = s^{i-1} e^{-s} / (i-1)!$
   (Eq. 35), its nonnegativity, normalization $\int_0^\infty P_i(s)\,ds = 1$, and first moment
   $\int_0^\infty s P_i(s)\,ds = i$.
2. Nonoverlapping $i$-th spacing ratio distribution $Q_i(r)$ (Eq. 37), derived by integrating
   $P_i(r s) P_i(s) s$ over $s \in (0, \infty)$, its unit normalization
   $\int_0^\infty Q_i(r)\,dr = 1$, and explicit closed forms for $i = 1, 2, 3, 4$.
3. Spectral window level count $n(\xi, L)$, the sample variance identity (Eq. 40), and the
   uncorrelated Poisson 2-point correlation identity $\Sigma^2(L) = L$ (Eqs. 42–44).
4. Spectral rigidity least-squares objective $\sigma(E, L, A, B)$ (Eq. 45), Berry's universal
   small-$L$ integral $(2/L^4) \int_0^L (L^3 - 2L^2 r + r^3) r\,dr = L/15$, and exact Appendix A
   piecewise-polynomial evaluations $I_1, I_2, I_3$ for a staircase cumulative level function
   (Eqs. 47–49).

## Main declarations
- `poissonSpacingDensity`, `poissonSpacingDensity_nonneg`, `integral_poissonSpacingDensity`,
  `integral_mul_poissonSpacingDensity`: Poisson $i$-th spacing density and its moments.
- `spacingRatioDensity`, `integral_poisson_ratio_eq_spacingRatioDensity`,
  `integral_spacingRatioDensity`, `spacingRatioDensity_one`, `spacingRatioDensity_two`,
  `spacingRatioDensity_three`, `spacingRatioDensity_four`: nonoverlapping spacing ratio density.
- `windowLevelCount`, `numberVariance_eq_sub_sq`, `poisson_two_point_number_variance`: number
  variance and uncorrelated 2-point integral identity.
- `rigidityObjective`, `berry_linear_rigidity_integral`, `rigidity_quad_decomp`,
  `appendix_I1_closed_form`, `appendix_I2_staircase`, `appendix_I3_staircase`: spectral rigidity
  and Appendix A piecewise-quadratic integration.

## Source correspondence
- `Screwon-Spectrum.tex` (`s:number-variance`,
  `s:spectral-rigidity`, `a:spectral-rigidity`, lines 501–729 and 822–840, Eqs. 35–49).

## Formalization notes
- Appendix A (line 826) writes $(L/\bar{d}(E))\sigma = I_1 + I_2 + I_3$ with
  $I_3/2 = \int n(A\varepsilon + B)\,d\varepsilon$, whereas expanding
  $[n - (A\varepsilon + B)]^2$ yields $I_1 + I_2 - I_3$.
- Appendix A (Eq. 49, lines 837–838) writes unshifted $E_j^2$ differences without parentheses in
  the $A/2$ term of $I_3/2$ rather than shifted $(E_j - E)^2$ differences.
- Integration-window convention (Eq. 45 and Appendix A, Eqs. 47–49): `rigidityObjective` and
  `rigidity_quad_decomp` reproduce Eq. (45)'s literal bounds
  `E - L / (2 * dbar) .. E + L / (2 * dbar)`, and `appendix_I1_closed_form` is proved for
  arbitrary bounds `Emin .. Emax`. To remain consistent with the shifted argument `n(E + eps)` and
  the right-hand side staircase formulas for $E \ne 0$, `appendix_I2_staircase` and
  `appendix_I3_staircase` integrate `eps` over the centered window
  `-L / (2 * dbar) .. L / (2 * dbar)` (which coincides with `Emin .. Emax` when $E = 0$).
-/

namespace Papers.arxiv_2312_13122

open MeasureTheory Set
open scoped Interval

public noncomputable section

/-! ### 1. Poisson `i`-th nearest-neighbor spacing distribution (Eq. 35) -/

/-- Poisson $i$-th nearest-neighbor level spacing density $P_i(s) = s^{i-1} e^{-s} / (i-1)!$
for $i \ge 1$ (Eq. 35, line 523). -/
def poissonSpacingDensity (i : ℕ) (s : ℝ) : ℝ :=
  s ^ (i - 1) * Real.exp (-s) / ((i - 1).factorial : ℝ)

@[simp]
theorem poissonSpacingDensity_apply (i : ℕ) (s : ℝ) :
    poissonSpacingDensity i s = s ^ (i - 1) * Real.exp (-s) / ((i - 1).factorial : ℝ) := by
  simp [poissonSpacingDensity]

/-- Nonnegativity of $P_i(s)$ for $s \ge 0$. -/
theorem poissonSpacingDensity_nonneg (i : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ poissonSpacingDensity i s := by
  unfold poissonSpacingDensity
  positivity

/-- Normalization $\int_0^\infty P_i(s)\,ds = 1$ for $i \ge 1$ (Eq. 35). -/
theorem integral_poissonSpacingDensity {i : ℕ} (hi : 1 ≤ i) :
    ∫ s in Set.Ioi (0 : ℝ), poissonSpacingDensity i s = 1 := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi hi_pos zero_lt_one
  have hcast : ((i : ℝ) - 1) = ((i - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hi, Nat.cast_one]
  have hint :
      (∫ s in Set.Ioi (0 : ℝ), s ^ (i - 1) * Real.exp (-s)) = ((i - 1).factorial : ℝ) := by
    have heq : (fun s : ℝ ↦ s ^ ((i : ℝ) - 1) * Real.exp (-(1 * s))) =
        (fun s : ℝ ↦ s ^ (i - 1) * Real.exp (-s)) := by
      ext s
      rw [hcast, Real.rpow_natCast, one_mul]
    rw [← heq, hgam, div_one, Real.one_rpow, one_mul]
    have hi_succ : (i : ℝ) = ((i - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hi, Nat.cast_one]
      ring
    rw [hi_succ, Real.Gamma_nat_eq_factorial]
  have hfact_ne : (((i - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [poissonSpacingDensity, div_eq_mul_inv]
  rw [MeasureTheory.integral_mul_const, hint, mul_inv_cancel₀ hfact_ne]

/-- First moment $\int_0^\infty s P_i(s)\,ds = i$ for $i \ge 1$. -/
theorem integral_mul_poissonSpacingDensity {i : ℕ} (hi : 1 ≤ i) :
    ∫ s in Set.Ioi (0 : ℝ), s * poissonSpacingDensity i s = (i : ℝ) := by
  have hstep : (fun s : ℝ ↦ s * poissonSpacingDensity i s) =
      (fun s : ℝ ↦ (i : ℝ) * poissonSpacingDensity (i + 1) s) := by
    ext s
    simp only [poissonSpacingDensity, Nat.add_sub_cancel]
    have hpow : s * s ^ (i - 1) = s ^ i := by
      conv_rhs => rw [← Nat.sub_add_cancel hi, pow_succ']
    have hfact : (i.factorial : ℝ) = (i : ℝ) * ((i - 1).factorial : ℝ) := by
      have hn : i.factorial = i * (i - 1).factorial :=
        (Nat.mul_factorial_pred (Nat.ne_of_gt hi)).symm
      rw [hn, Nat.cast_mul]
    have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hfact]
    calc
      s * (s ^ (i - 1) * Real.exp (-s) / ((i - 1).factorial : ℝ))
          = (s * s ^ (i - 1)) * Real.exp (-s) / ((i - 1).factorial : ℝ) := by ring
      _ = s ^ i * Real.exp (-s) / ((i - 1).factorial : ℝ) := by rw [hpow]
      _ = (i : ℝ) * (s ^ i * Real.exp (-s) / ((i : ℝ) * ((i - 1).factorial : ℝ))) := by
          field_simp [hi_ne]
  rw [hstep, MeasureTheory.integral_const_mul, integral_poissonSpacingDensity (by omega), mul_one]

/-! ### 2. Nonoverlapping `i`-th spacing ratio distribution `Q_i(r)` (Eq. 37) -/

/-- Nonoverlapping $i$-th level spacing ratio density
$Q_i(r) = \frac{(2i-1)!}{[(i-1)!]^2} \frac{r^{i-1}}{(1+r)^{2i}}$ (Eq. 37, line 567). -/
def spacingRatioDensity (i : ℕ) (r : ℝ) : ℝ :=
  (((2 * i - 1).factorial : ℝ) / (((i - 1).factorial : ℝ) ^ 2)) *
    (r ^ (i - 1) / (1 + r) ^ (2 * i))

@[simp]
theorem spacingRatioDensity_apply (i : ℕ) (r : ℝ) :
    spacingRatioDensity i r =
      (((2 * i - 1).factorial : ℝ) / (((i - 1).factorial : ℝ) ^ 2)) *
        (r ^ (i - 1) / (1 + r) ^ (2 * i)) := by
  unfold spacingRatioDensity
  rfl

/-- Ratio integral identity $Q_i(r) = \int_0^\infty P_i(r s) P_i(s) s\,ds$ for $i \ge 1$ and
$r > 0$ (Eq. 37, line 567). -/
theorem integral_poisson_ratio_eq_spacingRatioDensity {i : ℕ} (hi : 1 ≤ i) {r : ℝ} (hr : 0 < r) :
    ∫ s in Set.Ioi (0 : ℝ), poissonSpacingDensity i (r * s) * poissonSpacingDensity i s * s =
      spacingRatioDensity i r := by
  have h2i_pos : (0 : ℝ) < ((2 * i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1r_pos : (0 : ℝ) < 1 + r := by linarith
  have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi h2i_pos h1r_pos
  have hcast : (((2 * i : ℕ) : ℝ) - 1) = ((2 * i - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hint :
      (∫ s in Set.Ioi (0 : ℝ), s ^ (2 * i - 1) * Real.exp (-((1 + r) * s))) =
        ((2 * i - 1).factorial : ℝ) / (1 + r) ^ (2 * i) := by
    have heq : (fun s : ℝ ↦ s ^ (((2 * i : ℕ) : ℝ) - 1) * Real.exp (-((1 + r) * s))) =
        (fun s : ℝ ↦ s ^ (2 * i - 1) * Real.exp (-((1 + r) * s))) := by
      ext s
      rw [hcast, Real.rpow_natCast]
    rw [← heq, hgam, Real.rpow_natCast]
    have h2i_succ : ((2 * i : ℕ) : ℝ) = ((2 * i - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      ring
    rw [h2i_succ, Real.Gamma_nat_eq_factorial, one_div, inv_pow, div_eq_inv_mul]
  have hfn :
      (fun s : ℝ ↦ poissonSpacingDensity i (r * s) * poissonSpacingDensity i s * s) =
        (fun s : ℝ ↦ (r ^ (i - 1) / ((i - 1).factorial : ℝ) ^ 2) *
          (s ^ (2 * i - 1) * Real.exp (-((1 + r) * s)))) := by
    ext s
    have hspow : s ^ (i - 1) * s ^ (i - 1) * s = s ^ (2 * i - 1) := by
      have hexp : (i - 1) + (i - 1) + 1 = 2 * i - 1 := by omega
      rw [← pow_add, ← pow_succ, hexp]
    have hexp_mul : Real.exp (-(r * s)) * Real.exp (-s) = Real.exp (-((1 + r) * s)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [poissonSpacingDensity, mul_pow]
    calc
      (r ^ (i - 1) * s ^ (i - 1) * Real.exp (-(r * s)) / ((i - 1).factorial : ℝ)) *
          (s ^ (i - 1) * Real.exp (-s) / ((i - 1).factorial : ℝ)) * s
          = (r ^ (i - 1) / ((i - 1).factorial : ℝ) ^ 2) *
              ((s ^ (i - 1) * s ^ (i - 1) * s) * (Real.exp (-(r * s)) * Real.exp (-s))) := by
            ring
      _ = (r ^ (i - 1) / ((i - 1).factorial : ℝ) ^ 2) *
            (s ^ (2 * i - 1) * Real.exp (-((1 + r) * s))) := by
          rw [hspow, hexp_mul]
  rw [hfn, MeasureTheory.integral_const_mul, hint]
  simp only [spacingRatioDensity]
  ring

private lemma integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b =
      ((a.factorial : ℝ) * (b.factorial : ℝ)) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [integral_pow, zero_pow (Nat.succ_ne_zero a), one_pow, sub_zero]
    have hfact : ((a + 1).factorial : ℝ) = ((a : ℝ) + 1) * (a.factorial : ℝ) := by
      have hn : (a + 1).factorial = (a + 1) * a.factorial := Nat.factorial_succ a
      rw [hn, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    have hfa : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    rw [hfact]
    field_simp [ha1, hfa]
  | succ b ih =>
    let u : ℝ → ℝ := fun t ↦ (1 - t) ^ (b + 1)
    let u' : ℝ → ℝ := fun t ↦ -((b + 1 : ℝ) * (1 - t) ^ b)
    let v : ℝ → ℝ := fun t ↦ t ^ (a + 1) / ((a : ℝ) + 1)
    let v' : ℝ → ℝ := fun t ↦ t ^ a
    have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      convert (h1.pow (b + 1)) using 1
      dsimp [u']
      push_cast
      ring
    have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' t) t := by
      intro t _
      have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
      convert ((hasDerivAt_pow (a + 1) t).div_const ((a : ℝ) + 1)) using 1
      dsimp [v']
      push_cast
      field_simp [ha1]
    have huv : ∫ t in (0 : ℝ)..1, u t * v' t =
        u 1 * v 1 - u 0 * v 0 - ∫ t in (0 : ℝ)..1, u' t * v t :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hlhs : (fun t : ℝ ↦ t ^ a * (1 - t) ^ (b + 1)) = (fun t : ℝ ↦ u t * v' t) := by
      ext t
      dsimp [u, v']
      ring
    have hrhs : (fun t : ℝ ↦ u' t * v t) =
        (fun t : ℝ ↦ (-(((b : ℝ) + 1) / ((a : ℝ) + 1))) * (t ^ (a + 1) * (1 - t) ^ b)) := by
      ext t
      dsimp [u', v]
      ring
    rw [hlhs, huv, hrhs, intervalIntegral.integral_const_mul, ih (a + 1)]
    have hbd : u 1 * v 1 - u 0 * v 0 = 0 := by
      dsimp [u, v]
      rw [sub_self, zero_pow (Nat.succ_ne_zero b), zero_pow (Nat.succ_ne_zero a)]
      ring
    rw [hbd]
    have hidx : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    have hfb : ((b + 1).factorial : ℝ) = ((b : ℝ) + 1) * (b.factorial : ℝ) := by
      have hn : (b + 1).factorial = (b + 1) * b.factorial := Nat.factorial_succ b
      rw [hn, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfa : ((a + 1).factorial : ℝ) = ((a : ℝ) + 1) * (a.factorial : ℝ) := by
      have hn : (a + 1).factorial = (a + 1) * a.factorial := Nat.factorial_succ a
      rw [hn, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    rw [hidx, hfb, hfa]
    field_simp [ha1]
    ring

/-- Normalization $\int_0^\infty Q_i(r)\,dr = 1$ for $i \ge 1$ via $r = t / (1 - t)$ (Eq. 37). -/
theorem integral_spacingRatioDensity {i : ℕ} (hi : 1 ≤ i) :
    ∫ r in Set.Ioi (0 : ℝ), spacingRatioDensity i r = 1 := by
  let f : ℝ → ℝ := fun t ↦ t / (1 - t)
  let f' : ℝ → ℝ := fun t ↦ 1 / (1 - t) ^ 2
  have himg : f '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
    ext r
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi, f]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact div_pos ht0 (sub_pos.mpr ht1)
    · intro hr
      refine ⟨r / (1 + r), ⟨div_pos hr (by linarith), ?_⟩, ?_⟩
      · rw [div_lt_one (by linarith)]
        linarith
      · have h1r : 1 + r ≠ 0 := by linarith
        field_simp [h1r]
        ring
  have hf' : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Set.Ioo (0 : ℝ) 1) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
    have hnum : HasDerivAt (fun x : ℝ ↦ x) 1 t := hasDerivAt_id t
    have hden : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    refine (hnum.div hden h1t).hasDerivWithinAt.congr_deriv ?_
    dsimp [f']
    field_simp [h1t]
    ring
  have hinj : Set.InjOn f (Set.Ioo (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    dsimp [f] at hEq
    have h1 : 1 - t₁ ≠ 0 := sub_ne_zero.mpr ht₁.2.ne'
    have h2 : 1 - t₂ ≠ 0 := sub_ne_zero.mpr ht₂.2.ne'
    rw [div_eq_div_iff h1 h2] at hEq
    linarith
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hf' hinj (spacingRatioDensity i)
  rw [himg] at hchg
  rw [hchg]
  have hcongr : Set.EqOn (fun t : ℝ ↦ |f' t| • spacingRatioDensity i (f t))
      (fun t : ℝ ↦ (((2 * i - 1).factorial : ℝ) / (((i - 1).factorial : ℝ) ^ 2)) *
        (t ^ (i - 1) * (1 - t) ^ (i - 1))) (Set.Ioo (0 : ℝ) 1) := by
    intro t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1t_ne : 1 - t ≠ 0 := h1t.ne'
    have hf'pos : 0 ≤ f' t := by dsimp [f']; positivity
    have h1f : 1 + f t = 1 / (1 - t) := by
      dsimp [f]
      field_simp [h1t_ne]
      ring
    have hexp : 2 * i = (i - 1) + (i - 1) + 2 := by omega
    change |f' t| • spacingRatioDensity i (f t) = _
    rw [smul_eq_mul, abs_of_nonneg hf'pos]
    dsimp [f', f, spacingRatioDensity]
    rw [h1f, div_pow, div_pow, one_pow, hexp, pow_add, pow_add]
    field_simp [h1t_ne]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul,
    integral_pow_mul_one_sub_pow (i - 1) (i - 1)]
  have hidx : (i - 1) + (i - 1) + 1 = 2 * i - 1 := by omega
  have hf1 : (((2 * i - 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (((i - 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hidx, ← sq]
  field_simp [hf1, hf2]

/-- Explicit $i = 1$ spacing ratio density $Q_1(r) = 1 / (1 + r)^2$ (Fig. 5a). -/
theorem spacingRatioDensity_one (r : ℝ) : spacingRatioDensity 1 r = 1 / (1 + r) ^ 2 := by
  norm_num [spacingRatioDensity, Nat.factorial]

/-- Explicit $i = 2$ spacing ratio density $Q_2(r) = 6 r / (1 + r)^4$ (Fig. 5b). -/
theorem spacingRatioDensity_two (r : ℝ) : spacingRatioDensity 2 r = 6 * r / (1 + r) ^ 4 := by
  norm_num [spacingRatioDensity, Nat.factorial]; ring

/-- Explicit $i = 3$ spacing ratio density $Q_3(r) = 30 r^2 / (1 + r)^6$ (Fig. 5c). -/
theorem spacingRatioDensity_three (r : ℝ) : spacingRatioDensity 3 r = 30 * r ^ 2 / (1 + r) ^ 6 := by
  norm_num [spacingRatioDensity, Nat.factorial]; ring

/-- Explicit $i = 4$ spacing ratio density $Q_4(r) = 140 r^3 / (1 + r)^8$ (Fig. 5d). -/
theorem spacingRatioDensity_four (r : ℝ) : spacingRatioDensity 4 r = 140 * r ^ 3 / (1 + r) ^ 8 := by
  norm_num [spacingRatioDensity, Nat.factorial]; ring

/-! ### 3. Number variance & 2-point correlation identity (Eqs. 38–44) -/

/-- Number of unfolded levels $\xi_i$ lying in the spectral window
$[\xi - L/2, \xi + L/2]$ (Eq. 38, line 614). -/
def windowLevelCount {N : ℕ} (xi : Fin N → ℝ) (center L : ℝ) : ℕ :=
  (Finset.univ.filter fun i ↦ center - L / 2 ≤ xi i ∧ xi i ≤ center + L / 2).card

@[simp]
theorem windowLevelCount_apply {N : ℕ} (xi : Fin N → ℝ) (center L : ℝ) :
    windowLevelCount xi center L =
      (Finset.univ.filter fun i ↦ center - L / 2 ≤ xi i ∧ xi i ≤ center + L / 2).card := by
  unfold windowLevelCount
  rfl

/-- Finite-sample variance identity
$\langle (n - \langle n \rangle)^2 \rangle = \langle n^2 \rangle - \langle n \rangle^2$
(Eq. 40, line 650). -/
theorem numberVariance_eq_sub_sq {M : ℕ} (hM : 0 < M) (f : Fin M → ℝ) :
    ((M : ℝ)⁻¹ * ∑ j, (f j - (M : ℝ)⁻¹ * ∑ k, f k) ^ 2) =
      (M : ℝ)⁻¹ * ∑ j, (f j) ^ 2 - ((M : ℝ)⁻¹ * ∑ j, f j) ^ 2 := by
  set mu : ℝ := (M : ℝ)⁻¹ * ∑ k, f k
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ j : Fin M, (f j - mu) ^ 2 =
      (∑ j : Fin M, (f j) ^ 2) - 2 * mu * (∑ j : Fin M, f j) + (M : ℝ) * mu ^ 2 := by
    have hpt : ∀ j : Fin M, (f j - mu) ^ 2 = (f j) ^ 2 - 2 * mu * f j + mu ^ 2 := fun j ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  dsimp [mu]
  field_simp [hM_ne]
  ring

/-- Uncorrelated Poisson 2-point correlation identity $\Sigma^2(L) = L$ for $\langle d \rangle = 1$
and connected 2-point correlation $\delta(\xi_1 - \xi_2)$ (Eqs. 42–44, lines 654–664). -/
theorem poisson_two_point_number_variance {L : ℝ} (hL : 0 ≤ L) (xi : ℝ) :
    (∫ _x₁ in (xi - L / 2)..(xi + L / 2), ∫ _x₂ in (xi - L / 2)..(xi + L / 2), (1 : ℝ)) +
      (∫ _x₁ in (xi - L / 2)..(xi + L / 2), (1 : ℝ)) - L ^ 2 = L := by
  have _ := hL
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

/-! ### 4. Spectral rigidity, Berry's `L/15` law, and Appendix A (Eqs. 45–49) -/

/-- Least-squares objective $\sigma(E, L, A, B) = (\bar{d}(E) / L) \int_W [n(E + \varepsilon) -
(A \varepsilon + B)]^2 d\varepsilon$ using Eq. (45)'s literal integration bounds
$W = [E - L/(2\bar{d}), E + L/(2\bar{d})]$ (Eq. 45, line 688; note that in Appendix A's
staircase formulas `appendix_I2_staircase` and `appendix_I3_staircase`, the centered window
$[-L/(2\bar{d}), L/(2\bar{d})]$ is used so that $E + \varepsilon$ ranges over
$[E_{\min}, E_{\max}]$ for $E \ne 0$). -/
def rigidityObjective (nFn : ℝ → ℝ) (E L dbar A B : ℝ) : ℝ :=
  (dbar / L) * ∫ eps in (E - L / (2 * dbar))..(E + L / (2 * dbar)),
    (nFn (E + eps) - (A * eps + B)) ^ 2

@[simp]
theorem rigidityObjective_apply (nFn : ℝ → ℝ) (E L dbar A B : ℝ) :
    rigidityObjective nFn E L dbar A B =
      (dbar / L) * ∫ eps in (E - L / (2 * dbar))..(E + L / (2 * dbar)),
        (nFn (E + eps) - (A * eps + B)) ^ 2 := by
  unfold rigidityObjective
  rfl

/-- Berry's universal small-$L$ Poisson spectral rigidity integral
$\Delta_3(L) = \frac{2}{L^4} \int_0^L (L^3 - 2 L^2 r + r^3) r\,dr = \frac{L}{15}$ (line 725). -/
theorem berry_linear_rigidity_integral (L : ℝ) :
    (2 / L ^ 4) * ∫ r in (0 : ℝ)..L, (L ^ 3 - 2 * L ^ 2 * r + r ^ 3) * r = L / 15 := by
  have hpoly : (fun r : ℝ ↦ (L ^ 3 - 2 * L ^ 2 * r + r ^ 3) * r) =
      (fun r : ℝ ↦ L ^ 3 * r - 2 * L ^ 2 * r ^ 2 + r ^ 4) := by
    ext r
    ring
  rw [hpoly,
    intervalIntegral.integral_add
      ((Continuous.intervalIntegrable (by fun_prop) _ _).sub
        (Continuous.intervalIntegrable (by fun_prop) _ _))
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hr1 : ∫ r in (0 : ℝ)..L, r = L ^ 2 / 2 := by
    simp
  have hr2 : ∫ r in (0 : ℝ)..L, r ^ 2 = L ^ 3 / 3 := by
    rw [integral_pow]
    norm_num
  have hr4 : ∫ r in (0 : ℝ)..L, r ^ 4 = L ^ 5 / 5 := by
    rw [integral_pow]
    norm_num
  rw [hr1, hr2, hr4]
  by_cases hL : L = 0
  · subst hL
    norm_num
  · field_simp [hL]
    ring

/-- Quadratic decomposition $(L / \bar{d}(E)) \sigma(E, L, A, B) = I_1 + I_2 - I_3$ for
$L \ne 0$, $\bar{d} \ne 0$ (Appendix A, line 826). -/
theorem rigidity_quad_decomp {nFn : ℝ → ℝ} {E L dbar A B : ℝ}
    (hL : L ≠ 0) (hdbar : dbar ≠ 0)
    (h2 : IntervalIntegrable (fun eps ↦ (nFn (E + eps)) ^ 2) volume
      (E - L / (2 * dbar)) (E + L / (2 * dbar)))
    (h3 : IntervalIntegrable (fun eps ↦ nFn (E + eps) * (A * eps + B)) volume
      (E - L / (2 * dbar)) (E + L / (2 * dbar))) :
    (L / dbar) * rigidityObjective nFn E L dbar A B =
      (∫ eps in (E - L / (2 * dbar))..(E + L / (2 * dbar)), (A * eps + B) ^ 2) +
      (∫ eps in (E - L / (2 * dbar))..(E + L / (2 * dbar)), (nFn (E + eps)) ^ 2) -
      2 * ∫ eps in (E - L / (2 * dbar))..(E + L / (2 * dbar)),
        nFn (E + eps) * (A * eps + B) := by
  have h1 : IntervalIntegrable (fun eps ↦ (A * eps + B) ^ 2) volume
      (E - L / (2 * dbar)) (E + L / (2 * dbar)) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hpt : (fun eps : ℝ ↦ (nFn (E + eps) - (A * eps + B)) ^ 2) =
      (fun eps : ℝ ↦ (A * eps + B) ^ 2 + (nFn (E + eps)) ^ 2 -
        2 * (nFn (E + eps) * (A * eps + B))) := by
    ext eps
    ring
  simp only [rigidityObjective]
  have hcancel : (L / dbar) * (dbar / L) = 1 := by
    field_simp [hL, hdbar]
  rw [← mul_assoc, hcancel, one_mul, hpt,
    intervalIntegral.integral_sub (h1.add h2) (h3.const_mul 2),
    intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul]

/-- Closed-form polynomial evaluation of $I_1 = \int_{E_{\min}}^{E_{\max}} (A \varepsilon + B)^2
d\varepsilon$ (Eq. 47, line 828). -/
theorem appendix_I1_closed_form (Emin Emax A B : ℝ) :
    ∫ eps in Emin..Emax, (A * eps + B) ^ 2 =
      (A ^ 2 * Emax ^ 3 / 3 + A * B * Emax ^ 2 + B ^ 2 * Emax) -
      (A ^ 2 * Emin ^ 3 / 3 + A * B * Emin ^ 2 + B ^ 2 * Emin) := by
  let F : ℝ → ℝ := fun eps ↦ A ^ 2 * eps ^ 3 / 3 + A * B * eps ^ 2 + B ^ 2 * eps
  have hF : ∀ eps ∈ Set.uIcc Emin Emax, HasDerivAt F ((A * eps + B) ^ 2) eps := by
    intro eps _
    have hd1 : HasDerivAt (fun x : ℝ ↦ A ^ 2 * x ^ 3 / 3) (A ^ 2 * eps ^ 2) eps := by
      convert (((hasDerivAt_pow 3 eps).const_mul (A ^ 2)).div_const 3) using 1
      push_cast
      ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ A * B * x ^ 2) (2 * A * B * eps) eps := by
      convert ((hasDerivAt_pow 2 eps).const_mul (A * B)) using 1
      push_cast
      ring
    have hd3 : HasDerivAt (fun x : ℝ ↦ B ^ 2 * x) (B ^ 2) eps := by
      simpa using (hasDerivAt_id eps).const_mul (B ^ 2)
    convert (hd1.add hd2).add hd3 using 1
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) _ _)

private lemma integral_const_mul_affine_of_eqOn {a b c A B : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : Set.EqOn g (fun t ↦ c * (A * t + B)) (Set.Ioo a b)) :
    IntervalIntegrable g volume a b ∧
      ∫ t in a..b, g t = c * (B * (b - a) + (A / 2) * (b ^ 2 - a ^ 2)) := by
  have hint0 : IntervalIntegrable (fun t : ℝ ↦ c * (A * t + B)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → g t = c * (A * t + B) := by
    rw [Set.uIoc_of_le hab]
    have hIoo : ∀ᵐ t ∂volume, t ∈ Set.Ioo a b → g t = c * (A * t + B) :=
      Filter.Eventually.of_forall fun _ ht ↦ hg ht
    have hne : ∀ᵐ t ∂volume, t ≠ b := by simp [ae_iff]
    filter_upwards [hIoo, hne] with t ht1 ht2 htIoc
    exact ht1 ⟨htIoc.1, lt_of_le_of_ne htIoc.2 ht2⟩
  have hae_eq : (fun t : ℝ ↦ c * (A * t + B)) =ᵐ[volume.restrict (Set.uIoc a b)] g :=
    (ae_restrict_iff' measurableSet_uIoc).mpr (hae.mono fun _ ht hmem ↦ (ht hmem).symm)
  have hintg : IntervalIntegrable g volume a b := hint0.congr_ae hae_eq
  let F : ℝ → ℝ := fun t ↦ c * (B * t + (A / 2) * t ^ 2)
  have hF : ∀ t ∈ Set.uIcc a b, HasDerivAt F (c * (A * t + B)) t := by
    intro t _
    have hd1 : HasDerivAt (fun x : ℝ ↦ B * x) B t := by
      simpa using (hasDerivAt_id t).const_mul B
    have hd2 : HasDerivAt (fun x : ℝ ↦ (A / 2) * x ^ 2) (A * t) t := by
      convert ((hasDerivAt_pow 2 t).const_mul (A / 2)) using 1
      push_cast
      ring
    convert (hd1.add hd2).const_mul c using 1
    ring
  have heval : ∫ t in a..b, c * (A * t + B) = c * (B * (b - a) + (A / 2) * (b ^ 2 - a ^ 2)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint0]
    dsimp [F]
    ring
  exact ⟨hintg, (intervalIntegral.integral_congr_ae hae).trans heval⟩

private lemma integral_split_staircase {N : ℕ} (hN : 1 ≤ N) {epsMin epsMax : ℝ}
    {eps : Fin N → ℝ} (hmin : epsMin < eps ⟨0, by omega⟩) (hmono : Monotone eps)
    (hmax : eps ⟨N - 1, by omega⟩ < epsMax) {g : ℝ → ℝ}
    (hintL : IntervalIntegrable g volume epsMin (eps ⟨0, by omega⟩))
    (hintR : IntervalIntegrable g volume (eps ⟨N - 1, by omega⟩) epsMax)
    (hintM : ∀ k : Fin (N - 1),
      IntervalIntegrable g volume (eps ⟨k.1, by omega⟩) (eps ⟨k.1 + 1, by omega⟩)) :
    ∫ t in epsMin..epsMax, g t =
      (∫ t in epsMin..(eps ⟨0, by omega⟩), g t) +
      (∫ t in (eps ⟨N - 1, by omega⟩)..epsMax, g t) +
      ∑ k : Fin (N - 1),
        ∫ t in (eps ⟨k.1, by omega⟩)..(eps ⟨k.1 + 1, by omega⟩), g t := by
  have hmid : ∀ (m : ℕ) (hm : m ≤ N - 1),
      IntervalIntegrable g volume (eps ⟨0, by omega⟩) (eps ⟨m, by omega⟩) ∧
        ∫ t in (eps ⟨0, by omega⟩)..(eps ⟨m, by omega⟩), g t =
          ∑ k : Fin m,
            ∫ t in (eps ⟨k.1, by omega⟩)..(eps ⟨k.1 + 1, by omega⟩), g t := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      obtain ⟨hint_prev, heq_prev⟩ := ih (by omega)
      have hint_step := hintM ⟨m, by omega⟩
      refine ⟨hint_prev.trans hint_step, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_prev hint_step,
        heq_prev, Fin.sum_univ_castSucc]
      rfl
  obtain ⟨hint_all_mid, heq_all_mid⟩ := hmid (N - 1) (le_refl _)
  have _ := (hmin.le).trans ((hmono (Fin.mk_le_mk.mpr (by omega : 0 ≤ N - 1))).trans hmax.le)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hintL.trans hint_all_mid) hintR,
    ← intervalIntegral.integral_add_adjacent_intervals hintL hint_all_mid,
    heq_all_mid]
  ring

/-- Exact staircase evaluation of $I_2 = \int_{-L/(2\bar{d})}^{L/(2\bar{d})}
n(E + \varepsilon)^2\,d\varepsilon$ in shifted coordinates $\varepsilon_j = E_j - E$ (Eq. 48,
line 832). -/
theorem appendix_I2_staircase {N : ℕ} (hN : 1 ≤ N) (n₀ : ℕ) {E L dbar : ℝ}
    (hL : 0 < L) (hdbar : 0 < dbar)
    {energies : Fin N → ℝ}
    (hmin : E - L / (2 * dbar) < energies ⟨0, by omega⟩) (hmono : Monotone energies)
    (hmax : energies ⟨N - 1, by omega⟩ < E + L / (2 * dbar)) {nFn : ℝ → ℝ}
    (hleft : ∀ E' ∈ Set.Iio (energies ⟨0, by omega⟩), nFn E' = (n₀ : ℝ))
    (hmid : ∀ k : Fin (N - 1),
      ∀ E' ∈ Set.Ico (energies ⟨k.1, by omega⟩) (energies ⟨k.1 + 1, by omega⟩),
        nFn E' = ((n₀ + k.1 + 1 : ℕ) : ℝ))
    (hright : ∀ E' ∈ Set.Ici (energies ⟨N - 1, by omega⟩), nFn E' = ((n₀ + N : ℕ) : ℝ)) :
    let Emin : ℝ := E - L / (2 * dbar)
    let Emax : ℝ := E + L / (2 * dbar)
    ∫ eps in (-L / (2 * dbar))..(L / (2 * dbar)), (nFn (E + eps)) ^ 2 =
      (n₀ : ℝ) ^ 2 * (energies ⟨0, by omega⟩ - Emin) +
      ((n₀ + N : ℕ) : ℝ) ^ 2 * (Emax - energies ⟨N - 1, by omega⟩) +
      ∑ k : Fin (N - 1),
        ((n₀ + k.1 + 1 : ℕ) : ℝ) ^ 2 *
          (energies ⟨k.1 + 1, by omega⟩ - energies ⟨k.1, by omega⟩) := by
  have _ := hL
  have _ := hdbar
  let epsMin : ℝ := -L / (2 * dbar)
  let epsMax : ℝ := L / (2 * dbar)
  let eps : Fin N → ℝ := fun k ↦ energies k - E
  have hmin' : epsMin < eps ⟨0, by omega⟩ := by
    dsimp [epsMin, eps]; rw [neg_div]; linarith
  have hmono' : Monotone eps := fun i j hij ↦ sub_le_sub_right (hmono hij) E
  have hmax' : eps ⟨N - 1, by omega⟩ < epsMax := by
    dsimp [epsMax, eps]; linarith
  have hL := integral_const_mul_affine_of_eqOn (c := (n₀ : ℝ) ^ 2) (A := 0) (B := 1) hmin'.le
    (g := fun t ↦ (nFn (E + t)) ^ 2) (fun t ht ↦ by
      have ht' : E + t ∈ Set.Iio (energies ⟨0, by omega⟩) := by
        dsimp [eps] at ht; exact show E + t < energies ⟨0, by omega⟩ by linarith [ht.2]
      dsimp only; rw [hleft (E + t) ht']; ring)
  have hR := integral_const_mul_affine_of_eqOn (c := ((n₀ + N : ℕ) : ℝ) ^ 2) (A := 0) (B := 1)
    hmax'.le (g := fun t ↦ (nFn (E + t)) ^ 2) (fun t ht ↦ by
      have ht' : E + t ∈ Set.Ici (energies ⟨N - 1, by omega⟩) := by
        dsimp [eps] at ht; exact show energies ⟨N - 1, by omega⟩ ≤ E + t by linarith [ht.1]
      dsimp only; rw [hright (E + t) ht']; ring)
  have hM : ∀ k : Fin (N - 1),
      IntervalIntegrable (fun t ↦ (nFn (E + t)) ^ 2) volume
        (eps ⟨k.1, by omega⟩) (eps ⟨k.1 + 1, by omega⟩) ∧
      ∫ t in (eps ⟨k.1, by omega⟩)..(eps ⟨k.1 + 1, by omega⟩), (nFn (E + t)) ^ 2 =
        ((n₀ + k.1 + 1 : ℕ) : ℝ) ^ 2 *
          (energies ⟨k.1 + 1, by omega⟩ - energies ⟨k.1, by omega⟩) := by
    intro k
    have hle : eps ⟨k.1, by omega⟩ ≤ eps ⟨k.1 + 1, by omega⟩ :=
      hmono' (Fin.mk_le_mk.mpr (by omega))
    have hp := integral_const_mul_affine_of_eqOn (c := ((n₀ + k.1 + 1 : ℕ) : ℝ) ^ 2)
      (A := 0) (B := 1) hle (g := fun t ↦ (nFn (E + t)) ^ 2)
      (fun t ht ↦ by
        have ht' : E + t ∈ Set.Ico (energies ⟨k.1, by omega⟩) (energies ⟨k.1 + 1, by omega⟩) := by
          dsimp [eps] at ht
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        dsimp only; rw [hmid k (E + t) ht']; ring)
    refine ⟨hp.1, ?_⟩
    rw [hp.2]
    dsimp [eps]
    ring
  rw [show (-L / (2 * dbar)) = epsMin by rfl, show (L / (2 * dbar)) = epsMax by rfl,
    integral_split_staircase hN hmin' hmono' hmax' hL.1 hR.1 (fun k ↦ (hM k).1),
    hL.2, hR.2, Finset.sum_congr rfl (fun k _ ↦ (hM k).2)]
  dsimp [epsMin, epsMax, eps]
  ring

/-- Exact staircase evaluation of $I_3 / 2 = \int_{-L/(2\bar{d})}^{L/(2\bar{d})}
n(E + \varepsilon)(A \varepsilon + B)\,d\varepsilon$ in shifted coordinates
$\varepsilon_j = E_j - E$ (Eq. 49, lines 837–838). -/
theorem appendix_I3_staircase {N : ℕ} (hN : 1 ≤ N) (n₀ : ℕ) (A B : ℝ) {E L dbar : ℝ}
    (hL : 0 < L) (hdbar : 0 < dbar)
    {energies : Fin N → ℝ}
    (hmin : E - L / (2 * dbar) < energies ⟨0, by omega⟩) (hmono : Monotone energies)
    (hmax : energies ⟨N - 1, by omega⟩ < E + L / (2 * dbar)) {nFn : ℝ → ℝ}
    (hleft : ∀ E' ∈ Set.Iio (energies ⟨0, by omega⟩), nFn E' = (n₀ : ℝ))
    (hmid : ∀ k : Fin (N - 1),
      ∀ E' ∈ Set.Ico (energies ⟨k.1, by omega⟩) (energies ⟨k.1 + 1, by omega⟩),
        nFn E' = ((n₀ + k.1 + 1 : ℕ) : ℝ))
    (hright : ∀ E' ∈ Set.Ici (energies ⟨N - 1, by omega⟩), nFn E' = ((n₀ + N : ℕ) : ℝ)) :
    let Emin : ℝ := E - L / (2 * dbar)
    let Emax : ℝ := E + L / (2 * dbar)
    ∫ eps in (-L / (2 * dbar))..(L / (2 * dbar)), nFn (E + eps) * (A * eps + B) =
      B * ((n₀ : ℝ) * (energies ⟨0, by omega⟩ - Emin) +
        ((n₀ + N : ℕ) : ℝ) * (Emax - energies ⟨N - 1, by omega⟩) +
        ∑ k : Fin (N - 1),
          ((n₀ + k.1 + 1 : ℕ) : ℝ) *
            (energies ⟨k.1 + 1, by omega⟩ - energies ⟨k.1, by omega⟩)) +
      (A / 2) * ((n₀ : ℝ) * ((energies ⟨0, by omega⟩ - E) ^ 2 - (Emin - E) ^ 2) +
        ((n₀ + N : ℕ) : ℝ) * ((Emax - E) ^ 2 - (energies ⟨N - 1, by omega⟩ - E) ^ 2) +
        ∑ k : Fin (N - 1),
          ((n₀ + k.1 + 1 : ℕ) : ℝ) *
            ((energies ⟨k.1 + 1, by omega⟩ - E) ^ 2 - (energies ⟨k.1, by omega⟩ - E) ^ 2)) := by
  have _ := hL
  have _ := hdbar
  let epsMin : ℝ := -L / (2 * dbar)
  let epsMax : ℝ := L / (2 * dbar)
  let eps : Fin N → ℝ := fun k ↦ energies k - E
  have hmin' : epsMin < eps ⟨0, by omega⟩ := by
    dsimp [epsMin, eps]; rw [neg_div]; linarith
  have hmono' : Monotone eps := fun i j hij ↦ sub_le_sub_right (hmono hij) E
  have hmax' : eps ⟨N - 1, by omega⟩ < epsMax := by
    dsimp [epsMax, eps]; linarith
  have hL := integral_const_mul_affine_of_eqOn (c := (n₀ : ℝ)) (A := A) (B := B) hmin'.le
    (g := fun t ↦ nFn (E + t) * (A * t + B)) (fun t ht ↦ by
      have ht' : E + t ∈ Set.Iio (energies ⟨0, by omega⟩) := by
        dsimp [eps] at ht; exact show E + t < energies ⟨0, by omega⟩ by linarith [ht.2]
      dsimp only; rw [hleft (E + t) ht'])
  have hR := integral_const_mul_affine_of_eqOn (c := ((n₀ + N : ℕ) : ℝ)) (A := A) (B := B)
    hmax'.le (g := fun t ↦ nFn (E + t) * (A * t + B)) (fun t ht ↦ by
      have ht' : E + t ∈ Set.Ici (energies ⟨N - 1, by omega⟩) := by
        dsimp [eps] at ht; exact show energies ⟨N - 1, by omega⟩ ≤ E + t by linarith [ht.1]
      dsimp only; rw [hright (E + t) ht'])
  have hM : ∀ k : Fin (N - 1),
      IntervalIntegrable (fun t ↦ nFn (E + t) * (A * t + B)) volume
        (eps ⟨k.1, by omega⟩) (eps ⟨k.1 + 1, by omega⟩) ∧
      ∫ t in (eps ⟨k.1, by omega⟩)..(eps ⟨k.1 + 1, by omega⟩), nFn (E + t) * (A * t + B) =
        ((n₀ + k.1 + 1 : ℕ) : ℝ) *
          (B * (energies ⟨k.1 + 1, by omega⟩ - energies ⟨k.1, by omega⟩) +
            (A / 2) * ((energies ⟨k.1 + 1, by omega⟩ - E) ^ 2 -
              (energies ⟨k.1, by omega⟩ - E) ^ 2)) := by
    intro k
    have hle : eps ⟨k.1, by omega⟩ ≤ eps ⟨k.1 + 1, by omega⟩ :=
      hmono' (Fin.mk_le_mk.mpr (by omega))
    have hp := integral_const_mul_affine_of_eqOn (c := ((n₀ + k.1 + 1 : ℕ) : ℝ))
      (A := A) (B := B) hle (g := fun t ↦ nFn (E + t) * (A * t + B))
      (fun t ht ↦ by
        have ht' : E + t ∈ Set.Ico (energies ⟨k.1, by omega⟩) (energies ⟨k.1 + 1, by omega⟩) := by
          dsimp [eps] at ht
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        dsimp only; rw [hmid k (E + t) ht'])
    refine ⟨hp.1, ?_⟩
    rw [hp.2]
    dsimp [eps]
    ring
  rw [show (-L / (2 * dbar)) = epsMin by rfl, show (L / (2 * dbar)) = epsMax by rfl,
    integral_split_staircase hN hmin' hmono' hmax' hL.1 hR.1 (fun k ↦ (hM k).1),
    hL.2, hR.2, Finset.sum_congr rfl (fun k _ ↦ (hM k).2)]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  dsimp [epsMin, epsMax, eps]
  ring_nf

/-- Counterexample witnessing the Appendix A sign discrepancy (`Screwon-Spectrum.tex` line 826):
for `n(E + ε) = 1`, `A = 0`, `B = 1`, `L = 1`, `dbar = 1`, `E = 0`, the true objective
`(L / dbar) * σ = 0`, whereas `I₁ + I₂ + I₃ = 1 + 1 + 2 = 4 ≠ 0`. -/
theorem erratum_appendix_sign_counterexample :
    let nFn : ℝ → ℝ := fun _ ↦ 1
    let I1 : ℝ := ∫ eps in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ((0 : ℝ) * eps + 1) ^ 2
    let I2 : ℝ := ∫ eps in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (nFn (0 + eps)) ^ 2
    let I3 : ℝ := 2 * ∫ eps in (-1 / 2 : ℝ)..(1 / 2 : ℝ), nFn (0 + eps) * (0 * eps + 1)
    (1 / 1 : ℝ) * rigidityObjective nFn 0 1 1 0 1 = 0 ∧
      I1 + I2 + I3 ≠ (1 / 1 : ℝ) * rigidityObjective nFn 0 1 1 0 1 := by
  dsimp only
  simp only [rigidityObjective_apply, sub_self, zero_mul, zero_add, one_pow, zero_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, intervalIntegral.integral_const,
    smul_eq_mul, mul_one, one_div, inv_one]
  norm_num

/-- Counterexample witnessing the Appendix A Eq. (49) unshifted-energy discrepancy
(`Screwon-Spectrum.tex` lines 837–838): for `E = 10`, `n₀ = 0`, `N = 1`, `E₁ = 10`,
`E_min = 9`, `E_max = 11` (`L = 2`, `dbar = 1`), `A = 1`, `B = 0`, the true shifted integral
`I₃ / 2 = ∫_{-1}^{1} n(10 + ε) ε dε = 1 / 2`, whereas replacing `ε_j^2 = (E_j - E)^2` with
unshifted `E_j^2` yields `10 + 1 / 2 = 21 / 2 ≠ 1 / 2`. -/
theorem erratum_appendix_I3_unshifted_counterexample :
    let E : ℝ := 10
    let L : ℝ := 2
    let dbar : ℝ := 1
    let energies : Fin 1 → ℝ := fun _ ↦ 10
    let nFn : ℝ → ℝ := fun E' ↦ if E' < 10 then 0 else 1
    let trueHalfI3 : ℝ :=
      ∫ eps in (-L / (2 * dbar))..(L / (2 * dbar)), nFn (E + eps) * (1 * eps + 0)
    let unshiftedFormula : ℝ :=
      0 * ((0 : ℝ) * (energies 0 - (E - L / (2 * dbar))) +
        1 * ((E + L / (2 * dbar)) - energies 0)) +
      (1 / 2 : ℝ) * ((0 : ℝ) * (energies 0 ^ 2 - (E - L / (2 * dbar)) ^ 2) +
        1 * ((E + L / (2 * dbar)) ^ 2 - energies 0 ^ 2))
    trueHalfI3 = 1 / 2 ∧ unshiftedFormula ≠ trueHalfI3 := by
  dsimp only
  have htrue : ∫ eps in (-(2 : ℝ) / (2 * 1))..((2 : ℝ) / (2 * 1)),
      (if (10 : ℝ) + eps < 10 then (0 : ℝ) else 1) * (1 * eps + 0) = 1 / 2 := by
    have h := appendix_I3_staircase (N := 1) (by omega) 0 1 0
      (E := 10) (L := 2) (dbar := 1) (by norm_num) (by norm_num)
      (energies := fun _ ↦ 10)
      (by norm_num) (fun _ _ _ ↦ le_rfl) (by norm_num)
      (nFn := fun E' ↦ if E' < 10 then 0 else 1)
      (fun E' hE' ↦ by simp only [Set.mem_Iio] at hE'; simp [hE'])
      (fun k ↦ Fin.elim0 k)
      (fun E' hE' ↦ by simp only [Set.mem_Ici] at hE'; simp [not_lt.mpr hE'])
    simpa [Nat.cast_zero, Nat.cast_one] using h
  rw [htrue]
  refine ⟨rfl, ?_⟩
  norm_num

end

end Papers.arxiv_2312_13122
