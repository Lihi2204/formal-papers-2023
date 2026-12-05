module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourav Arora, Rajesh Kumar, Youcef Mammeri,
   "Elzaki Transform Based Accelerated Homotopy Perturbation Method for Multi-dimensional
   Smoluchowski's Coagulation and Coupled Coagulation-fragmentation Equations",
   arXiv:2301.03215v1, https://arxiv.org/abs/2301.03215. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.03215/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2301_03215.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Bivariate Smoluchowski Coagulation Benchmark, Exact Series, and Moments (`arXiv:2301.03215v1`)

Section 6.3 of Gourav Arora, Rajesh Kumar, and Youcef Mammeri, *"Elzaki Transform Based Accelerated
Homotopy Perturbation Method for Multi-dimensional Smoluchowski's Coagulation and Coupled
Coagulation-fragmentation Equations"* (`arXiv:2301.03215v1`), formalized under standard Lean axioms.

## Main declarations

- `bsceGammaInit`, `bsceEx66Init`, `bsceEx66Init_eq`, `bsceExactSeriesTerm`, `bsceExactSeries`,
  `bsceTable3Literal`, `bsceTable3Literal_at_params`, `summable_bsceExactSeriesTerm`,
  `bsceExactSeries_zero`, `bsceExactSeries_pos`, `bivariateMoment_00_bsceExactSeries`,
  `bivariateMoment_10_bsceExactSeries`, `bivariateMoment_20_bsceExactSeries`,
  `deriv_bsceExactSeries_eq_bivariateCoagOp`, `bsceTerm_ex66_zero`, `bsceTerm_ex66_one`,
  `bsceTerm_ex66_two`.
- `bsceEx66PrintedV2`, `deriv_bsceTerm_ex66_two_at_zero`, `deriv_bsceEx66PrintedV2_at_zero_ne_zero`,
  `bsceTable3Literal_discrepancy_p1_ne_p2`, `bsceTable3Literal_discrepancy_N0_ne_one`,
  `bsceLiteralIterTerm`, `bsceLiteralIterTerm_picard_discrepancy`.

## Source correspondence

- `files/numerical_implimentation.tex` lines 205--237: Example 6.6, Table 3 (`\label{1}`), iterates
  $v_0, v_1, v_2$, and Figure 12 (`\label{fig12}`) moments $\mu_{0,0}, \mu_{1,0}, \mu_{2,0}$.
- `files/AHPETM.tex` lines 87--93: `\eqref{2dagg_iterations}` and `\eqref{2dagg_sol}`.

## Formalization notes

1. **`+ 6 t` in printed $v_2$ (`files/numerical_implimentation.tex` lines 223--225)**: Exact $v_2$
   has only $t^2, t^3$ terms (`bsceTerm_ex66_two`); `+ 6 t` gives nonzero derivative at $t = 0$
   (`deriv_bsceTerm_ex66_two_at_zero`, `deriv_bsceEx66PrintedV2_at_zero_ne_zero`).
2. **Unspecialized formula in Table 3 (`files/numerical_implimentation.tex` line 215)**: Agrees at
   $N_0 = p_1 = p_2 = 1$ (`bsceTable3Literal_at_params`), but writes $(p_1 + 1)^{p_2 + 1}$ instead
   of $(p_2 + 1)^{p_2 + 1}$ in the prefactor and omits $N_0$ in $(N_0 t + 2)$
   (`bsceTable3Literal_discrepancy_p1_ne_p2`, `bsceTable3Literal_discrepancy_N0_ne_one`).
3. **Missing $-\sum_{i=0}^{n-1} H_i$ in `\eqref{2dagg_iterations}` (`files/AHPETM.tex` lines
   87--89)**: Re-integrates $H_0$ in $v_2$ (`bsceLiteralIterTerm_picard_discrepancy`).
-/

@[expose] public section

namespace Papers.arxiv_2301_03215

open ElzakiTransform Filter Function MeasureTheory Set Topology

/-! ### 1. Gamma Basis, Exact Series Solution, Moments, and PDE Satisfaction -/

/-- Parametric bivariate Gamma-product initial density ($p_1 = p_2 = 1$). -/
noncomputable def bsceGammaInit (N₀ m₁ m₂ x y : ℝ) : ℝ :=
  16 * N₀ * x * y / (m₁ ^ 2 * m₂ ^ 2) * Real.exp (-2 * x / m₁ - 2 * y / m₂)

/-- Benchmark bivariate initial density with $N_0 = 1$ and $m_1 = m_2 = 1 / 25$. -/
noncomputable def bsceEx66Init (x y : ℝ) : ℝ := bsceGammaInit 1 (1 / 25) (1 / 25) x y

/-- Explicit exponential-polynomial form $u_0(x, y) = 6250000\, x y\, \mathrm{e}^{-50 x - 50 y}$. -/
theorem bsceEx66Init_eq (x y : ℝ) :
    bsceEx66Init x y = 6250000 * x * y * Real.exp (-50 * x - 50 * y) := by
  rw [bsceEx66Init, bsceGammaInit,
    show -2 * x / (1 / 25 : ℝ) - 2 * y / (1 / 25 : ℝ) = -50 * x - 50 * y by ring]; ring

/-- $k$-th summand of the parametric exact bivariate series solution for $K \equiv 1$. -/
noncomputable def bsceExactSeriesTerm (N₀ m₁ m₂ x y t : ℝ) (k : ℕ) : ℝ :=
  64 * N₀ / (m₁ * m₂ * (N₀ * t + 2) ^ 2) * Real.exp (-2 * x / m₁ - 2 * y / m₂) *
    ((N₀ * t / (N₀ * t + 2)) ^ k * 16 ^ k * (x / m₁) ^ (2 * k + 1) * (y / m₂) ^ (2 * k + 1) /
      (Real.Gamma (2 * (k : ℝ) + 2) * Real.Gamma (2 * (k : ℝ) + 2)))

/-- Parametric exact bivariate series solution $u(x, y, t) = \sum_{k=0}^\infty u_k(x, y, t)$. -/
noncomputable def bsceExactSeries (N₀ m₁ m₂ x y t : ℝ) : ℝ :=
  ∑' k : ℕ, bsceExactSeriesTerm N₀ m₁ m₂ x y t k

/-- Literal transcription of the unspecialized symbolic bivariate series formula. -/
noncomputable def bsceTable3Literal (N₀ p₁ p₂ m₁ m₂ x y t : ℝ) : ℝ :=
  (4 * N₀) / ((m₁ * m₂) * (t + 2) ^ 2) * ((p₁ + 1) ^ (p₁ + 1) * (p₁ + 1) ^ (p₂ + 1)) *
    Real.exp (-((p₁ + 1) * x / m₁) - (p₂ + 1) * y / m₂) * ∑' k : ℕ, ((t / (t + 2)) ^ k *
      (((p₁ + 1) ^ (p₁ + 1)) ^ k * ((p₂ + 1) ^ (p₂ + 1)) ^ k *
        (x / m₁) ^ (((k : ℝ) + 1) * (p₁ + 1) - 1) * (y / m₂) ^ (((k : ℝ) + 1) * (p₂ + 1) - 1))) /
      (Real.Gamma ((p₁ + 1) * ((k : ℝ) + 1)) * Real.Gamma ((p₂ + 1) * ((k : ℝ) + 1)))

/-- At $N_0 = p_1 = p_2 = 1$, `bsceTable3Literal` coincides with `bsceExactSeries`. -/
theorem bsceTable3Literal_at_params (m₁ m₂ x y t : ℝ) :
    bsceTable3Literal 1 1 1 m₁ m₂ x y t = bsceExactSeries 1 m₁ m₂ x y t := by
  rw [bsceTable3Literal, bsceExactSeries, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
  have hp2 : ((1 : ℝ) + 1) ^ ((1 : ℝ) + 1) = 4 := by
    rw [show ((1 : ℝ) + 1) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  rw [bsceExactSeriesTerm, hp2, show (4 : ℝ) ^ k * 4 ^ k = 16 ^ k by rw [← mul_pow]; norm_num,
    show ((k : ℝ) + 1) * (1 + 1) - 1 = ((2 * k + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, Real.rpow_natCast, show (1 + 1) * ((k : ℝ) + 1) = 2 * (k : ℝ) + 2 by ring,
    show -(((1 : ℝ) + 1) * x / m₁) - (1 + 1) * y / m₂ = -2 * x / m₁ - 2 * y / m₂ by ring]; ring

private lemma setIntegral_prod_mul_real (f g : ℝ → ℝ) (s t : Set ℝ) :
    (∫ p in s ×ˢ t, f p.1 * g p.2) = (∫ x in s, f x) * ∫ y in t, g y := by
  rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod_mul]
private lemma integrableOn_prod_mul_real {f g : ℝ → ℝ} {s t : Set ℝ} (hf : IntegrableOn f s)
    (hg : IntegrableOn g t) : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (s ×ˢ t) := by
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]; exact hf.mul_prod hg
private noncomputable def basis1D (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  a ^ (n + 1) * x ^ n / (n.factorial : ℝ) * Real.exp (-(a * x))
private noncomputable def basis2D (m₁ m₂ : ℝ) (k : ℕ) (x y : ℝ) : ℝ :=
  basis1D (2 / m₁) (2 * k + 1) x * basis1D (2 / m₂) (2 * k + 1) y
private noncomputable def coeff (N₀ t : ℝ) (k : ℕ) : ℝ :=
  4 * N₀ / (N₀ * t + 2) ^ 2 * (N₀ * t / (N₀ * t + 2)) ^ k
private lemma basis1D_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ basis1D a n x := by unfold basis1D; positivity
private lemma basis2D_nonneg {m₁ m₂ x y : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) : 0 ≤ basis2D m₁ m₂ k x y :=
  mul_nonneg (basis1D_nonneg (by positivity) _ hx) (basis1D_nonneg (by positivity) _ hy)

private lemma abs_basis1D_le (a : ℝ) (n : ℕ) (x : ℝ) :
    |basis1D a n x| ≤ |a| * Real.exp (|a * x| - a * x) := by
  unfold basis1D; have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
  rw [abs_mul, abs_div, abs_mul, abs_pow, abs_pow, abs_of_pos hfac, abs_of_pos (Real.exp_pos _),
    pow_succ', mul_assoc (|a|), ← mul_pow, ← abs_mul, mul_div_assoc]
  have hle := Real.pow_div_factorial_le_exp |a * x| (abs_nonneg (a * x)) n
  calc |a| * (|a * x| ^ n / (n.factorial : ℝ)) * Real.exp (-(a * x))
      ≤ |a| * Real.exp |a * x| * Real.exp (-(a * x)) := by gcongr
    _ = |a| * Real.exp (|a * x| - a * x) := by rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
private lemma term_eq_basis (N₀ m₁ m₂ x y t : ℝ) (k : ℕ) :
    bsceExactSeriesTerm N₀ m₁ m₂ x y t k = coeff N₀ t k * basis2D m₁ m₂ k x y := by
  rw [bsceExactSeriesTerm, coeff, basis2D, basis1D, basis1D,
    show 2 * (k : ℝ) + 2 = ((2 * k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial,
    show -2 * x / m₁ - 2 * y / m₂ = -(2 / m₁ * x) + -(2 / m₂ * y) by ring, Real.exp_add,
    show (16 : ℝ) ^ k = 4 ^ k * 4 ^ k by rw [← mul_pow]; norm_num]
  have hpow (z m : ℝ) : (2 / m) ^ (2 * k + 1 + 1) * z ^ (2 * k + 1) =
      (4 / m) * 4 ^ k * (z / m) ^ (2 * k + 1) := by
    rw [pow_succ', mul_assoc, ← mul_pow, show 2 / m * z = 2 * (z / m) by ring, mul_pow, pow_add,
      pow_one, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]; ring
  rw [hpow x m₁, hpow y m₂]; simp only [div_eq_mul_inv, mul_inv, sq]; ring
private lemma abs_bsceRatio_lt_one {u : ℝ} (hu : -1 < u) : |u / (u + 2)| < 1 := by
  have hu2 : 0 < u + 2 := by linarith
  rw [abs_div, abs_of_pos hu2, div_lt_one hu2]
  rcases le_or_gt 0 u with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg h]] <;> linarith

/-- Summability of `bsceExactSeriesTerm N₀ m₁ m₂ x y t` for $N_0 > 0$ and $t \ge 0$. -/
theorem summable_bsceExactSeriesTerm {N₀ t : ℝ} (hN₀ : 0 < N₀) (ht : 0 ≤ t) (m₁ m₂ x y : ℝ) :
    Summable (bsceExactSeriesTerm N₀ m₁ m₂ x y t) := by
  let C := |4 * N₀ / (N₀ * t + 2) ^ 2| * (|2 / m₁| * Real.exp (|2 / m₁ * x| - 2 / m₁ * x)) *
    (|2 / m₂| * Real.exp (|2 / m₂ * y| - 2 / m₂ * y))
  have hr : |N₀ * t / (N₀ * t + 2)| < 1 := abs_bsceRatio_lt_one (by linarith [mul_nonneg hN₀.le ht])
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg _) hr).mul_left C) ?_
  intro k; rw [Real.norm_eq_abs, term_eq_basis, coeff, basis2D, abs_mul, abs_mul, abs_mul, abs_pow]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul (abs_basis1D_le (2 / m₁) (2 * k + 1) x)
    (abs_basis1D_le (2 / m₂) (2 * k + 1) y) (abs_nonneg _) (by positivity))
    (by positivity)).trans_eq (by dsimp only [C]; ring)

/-- At $t = 0$, the exact series `bsceExactSeries` recovers `bsceGammaInit` identically. -/
theorem bsceExactSeries_zero (N₀ m₁ m₂ x y : ℝ) :
    bsceExactSeries N₀ m₁ m₂ x y 0 = bsceGammaInit N₀ m₁ m₂ x y := by
  rw [bsceExactSeries, tsum_eq_single 0
      (fun k hk ↦ by rw [term_eq_basis, coeff, mul_zero, zero_div, zero_pow hk]; ring),
    term_eq_basis, coeff, basis2D, basis1D, basis1D, bsceGammaInit,
    show -2 * x / m₁ - 2 * y / m₂ = -(2 / m₁ * x) + -(2 / m₂ * y) by ring, Real.exp_add]
  simp only [mul_zero, zero_add, zero_div, pow_zero, mul_one, Nat.factorial_one, Nat.cast_one]; ring

/-- Strict positivity of `bsceExactSeries` for $N_0, m_1, m_2, x, y > 0$ and $t \ge 0$. -/
theorem bsceExactSeries_pos {N₀ m₁ m₂ x y t : ℝ} (hN₀ : 0 < N₀) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t) : 0 < bsceExactSeries N₀ m₁ m₂ x y t := by
  have h0 : 0 < bsceExactSeriesTerm N₀ m₁ m₂ x y t 0 := by
    rw [term_eq_basis, coeff, pow_zero, mul_one, basis2D, basis1D, basis1D]; positivity
  refine lt_of_lt_of_le h0 ((summable_bsceExactSeriesTerm hN₀ ht m₁ m₂ x y).le_tsum 0 fun k _ ↦ ?_)
  have hnt : 0 ≤ N₀ * t := mul_nonneg hN₀.le ht
  rw [term_eq_basis, coeff]; exact mul_nonneg (by positivity) (basis2D_nonneg hm₁ hm₂ hx.le hy.le k)

private lemma integrableOn_pow_basis2D {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (r k : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 ^ r * basis2D m₁ m₂ k p.1 p.2) (Ioi 0 ×ˢ Ioi 0) := by
  have h1 {a : ℝ} (ha : 0 < a) (s n : ℕ) :
      IntegrableOn (fun z ↦ z ^ s * basis1D a n z) (Ioi 0) := by
    have hi : IntegrableOn (fun z ↦ (a ^ (n + 1) / (n.factorial : ℝ)) *
        (z ^ (s + n) * Real.exp (-(a * z)))) (Ioi 0) :=
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (s + n) ha).const_mul _
    exact hi.congr_fun (fun z _ ↦ by dsimp only [basis1D]; rw [pow_add]; ring) measurableSet_Ioi
  simpa [basis2D, mul_assoc] using integrableOn_prod_mul_real (h1 (by positivity) r (2 * k + 1))
    (by simpa using h1 (a := 2 / m₂) (by positivity) 0 (2 * k + 1))
private lemma integral_pow_basis2D {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (r k : ℕ) :
    (∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), p.1 ^ r * basis2D m₁ m₂ k p.1 p.2) =
      ((r + (2 * k + 1)).factorial : ℝ) / (((2 * k + 1).factorial : ℝ) * (2 / m₁) ^ r) := by
  have h1 {a : ℝ} (ha : 0 < a) (s n : ℕ) : (∫ z in Ioi 0, z ^ s * basis1D a n z) =
      ((s + n).factorial : ℝ) / ((n.factorial : ℝ) * a ^ s) := by
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [show (fun z ↦ z ^ s * basis1D a n z) = fun z ↦ (a ^ (n + 1) / (n.factorial : ℝ)) *
        (z ^ (s + n) * Real.exp (-(a * z))) by ext z; unfold basis1D; rw [pow_add]; ring,
      integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi (s + n) ha,
      show s + n + 1 = s + (n + 1) by omega, pow_add]; field_simp [ha.ne']; ring
  have hfac : ((2 * k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hy := h1 (a := 2 / m₂) (by positivity) 0 (2 * k + 1)
  simp only [pow_zero, one_mul, zero_add, mul_one, div_self hfac] at hy
  rw [show (fun p : ℝ × ℝ ↦ p.1 ^ r * basis2D m₁ m₂ k p.1 p.2) =
      fun p ↦ (p.1 ^ r * basis1D (2 / m₁) (2 * k + 1) p.1) *
        basis1D (2 / m₂) (2 * k + 1) p.2 by ext p; unfold basis2D; ring,
    setIntegral_prod_mul_real (fun x ↦ x ^ r * basis1D (2 / m₁) (2 * k + 1) x)
      (basis1D (2 / m₂) (2 * k + 1)), h1 (by positivity), hy, mul_one]
private lemma hasSum_poly2_geometric {q : ℝ} (hq : ‖q‖ < 1) (c₂ c₁ c₀ : ℝ) :
    HasSum (fun k : ℕ ↦ (c₂ * (k : ℝ) ^ 2 + c₁ * (k : ℝ) + c₀) * q ^ k)
      (c₂ * (q * (1 + q) / (1 - q) ^ 3) + c₁ * (q / (1 - q) ^ 2) + c₀ * (1 - q)⁻¹) :=
  ((((hasSum_sq_mul_geometric_of_norm_lt_one hq).mul_left c₂).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hq).mul_left c₁)).add
    ((hasSum_geometric_of_norm_lt_one hq).mul_left c₀)).congr_fun fun _ ↦ by ring
private lemma moment_eval (r : ℕ) {N₀ m₁ m₂ t : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (ht : -1 < N₀ * t) (c₂ c₁ c₀ : ℝ) (hM : ∀ k : ℕ, ((2 * k + 1).factorial : ℝ) ≠ 0 →
      ((r + (2 * k + 1)).factorial : ℝ) / (((2 * k + 1).factorial : ℝ) * (2 / m₁) ^ r) =
        c₂ * (k : ℝ) ^ 2 + c₁ * (k : ℝ) + c₀) :
    bivariateMoment r 0 (fun x y ↦ bsceExactSeries N₀ m₁ m₂ x y t) =
      N₀ / (N₀ * t + 2) * (c₂ * (N₀ * t) * (N₀ * t + 1) + c₁ * (N₀ * t) + 2 * c₀) := by
  let Qpos : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ); let q : ℝ := N₀ * t / (N₀ * t + 2)
  have hq : ‖q‖ < 1 := by rw [Real.norm_eq_abs]; exact abs_bsceRatio_lt_one ht
  have hqa : ‖|q|‖ < 1 := by simpa [Real.norm_eq_abs] using hq
  have hMk (k : ℕ) := (integral_pow_basis2D hm₁ hm₂ r k).trans
    (hM k (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  let F (k : ℕ) (p : ℝ × ℝ) : ℝ := coeff N₀ t k * (p.1 ^ r * basis2D m₁ m₂ k p.1 p.2)
  have hF_int (k : ℕ) := (integrableOn_pow_basis2D hm₁ hm₂ r k).const_mul (coeff N₀ t k)
  have hF_norm (k : ℕ) : (∫ p in Qpos, ‖F k p‖) =
      |4 * N₀ / (N₀ * t + 2) ^ 2| * ((c₂ * (k : ℝ) ^ 2 + c₁ * (k : ℝ) + c₀) * |q| ^ k) := by
    have hcongr : EqOn (fun p ↦ ‖F k p‖)
        (fun p ↦ |coeff N₀ t k| * (p.1 ^ r * basis2D m₁ m₂ k p.1 p.2)) Qpos := fun p hp ↦ by
      have hnn := mul_nonneg (pow_nonneg hp.1.le r) (basis2D_nonneg hm₁ hm₂ hp.1.le hp.2.le k)
      dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) hcongr,
      integral_const_mul, hMk k]; simp only [coeff, abs_mul, abs_pow, q]; ring
  have hsum_norm : Summable (fun k ↦ ∫ p in Qpos, ‖F k p‖) :=
    (((hasSum_poly2_geometric hqa c₂ c₁ c₀).summable).mul_left _).congr fun k ↦ (hF_norm k).symm
  have hpt : EqOn (fun p : ℝ × ℝ ↦ p.1 ^ r * p.2 ^ 0 * bsceExactSeries N₀ m₁ m₂ p.1 p.2 t)
      (fun p ↦ ∑' k : ℕ, F k p) Qpos := fun p _ ↦ by
    dsimp only [F]; rw [pow_zero, mul_one, bsceExactSeries, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [term_eq_basis]; ring
  rw [bivariateMoment_apply, show Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) = Qpos from rfl,
    setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) hpt,
    ← integral_tsum_of_summable_integral_norm hF_int hsum_norm,
    show (fun k : ℕ ↦ ∫ p in Qpos, F k p) = fun k : ℕ ↦ (4 * N₀ / (N₀ * t + 2) ^ 2) *
      ((c₂ * (k : ℝ) ^ 2 + c₁ * (k : ℝ) + c₀) * q ^ k) by
        ext k; dsimp only [F]; rw [integral_const_mul, hMk k]; dsimp only [coeff, q]; ring,
    tsum_mul_left, (hasSum_poly2_geometric hq c₂ c₁ c₀).tsum_eq]
  have hden : N₀ * t + 2 ≠ 0 := by linarith
  have h1q : 1 - q ≠ 0 := by
    rw [show 1 - q = 2 / (N₀ * t + 2) by dsimp only [q]; field_simp; ring]; positivity
  dsimp only [q] at h1q ⊢; field_simp; ring
private lemma moment_00_of_gt_neg_one {N₀ m₁ m₂ t : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (ht : -1 < N₀ * t) :
    bivariateMoment 0 0 (fun x y ↦ bsceExactSeries N₀ m₁ m₂ x y t) = 2 * N₀ / (2 + N₀ * t) := by
  rw [moment_eval 0 hm₁ hm₂ ht 0 0 1
      (fun _ hfac ↦ by rw [zero_add, pow_zero, mul_one, div_self hfac]; ring),
    show 2 + N₀ * t = N₀ * t + 2 by ring]; ring

/-- Exact zeroth moment $\mu_{0,0}(t) = \frac{2 N_0}{2 + N_0 t}$ of `bsceExactSeries`. -/
theorem bivariateMoment_00_bsceExactSeries {N₀ m₁ m₂ t : ℝ}
    (hN₀ : 0 < N₀) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (ht : 0 ≤ t) :
    bivariateMoment 0 0 (fun x y ↦ bsceExactSeries N₀ m₁ m₂ x y t) = 2 * N₀ / (2 + N₀ * t) :=
  moment_00_of_gt_neg_one hm₁ hm₂ (by linarith [mul_nonneg hN₀.le ht])

/-- Exact first $x$-moment $\mu_{1,0}(t) = N_0 m_1$ of `bsceExactSeries`. -/
theorem bivariateMoment_10_bsceExactSeries {N₀ m₁ m₂ t : ℝ}
    (hN₀ : 0 < N₀) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (ht : 0 ≤ t) :
    bivariateMoment 1 0 (fun x y ↦ bsceExactSeries N₀ m₁ m₂ x y t) = N₀ * m₁ := by
  have ht' : -1 < N₀ * t := by linarith [mul_nonneg hN₀.le ht]
  rw [moment_eval 1 hm₁ hm₂ ht' 0 m₁ m₁ fun k _ ↦ by
    rw [show 1 + (2 * k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, pow_one]
    push_cast; field_simp [hm₁.ne']; ring]; field_simp [show N₀ * t + 2 ≠ 0 by linarith]; ring

/-- Exact second $x$-moment $\mu_{2,0}(t) = \frac{N_0 m_1^2 (3 + 2 N_0 t)}{2}$. -/
theorem bivariateMoment_20_bsceExactSeries {N₀ m₁ m₂ t : ℝ}
    (hN₀ : 0 < N₀) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (ht : 0 ≤ t) :
    bivariateMoment 2 0 (fun x y ↦ bsceExactSeries N₀ m₁ m₂ x y t) =
      N₀ * m₁ ^ 2 * (3 + 2 * N₀ * t) / 2 := by
  have ht' : -1 < N₀ * t := by linarith [mul_nonneg hN₀.le ht]
  rw [moment_eval 2 hm₁ hm₂ ht' (m₁ ^ 2) (5 / 2 * m₁ ^ 2) (3 / 2 * m₁ ^ 2) fun k _ ↦ by
    rw [show 2 + (2 * k + 1) = (2 * k + 1) + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; field_simp [hm₁.ne']; ring]; field_simp [show N₀ * t + 2 ≠ 0 by linarith]; ring

private lemma integral_sub_pow_mul_pow (m : ℕ) : ∀ (n : ℕ) (x : ℝ),
    (∫ u in (0 : ℝ)..x, (x - u) ^ m * u ^ n) =
      (m.factorial : ℝ) * (n.factorial : ℝ) / ((m + n + 1).factorial : ℝ) * x ^ (m + n + 1) := by
  induction m with
  | zero => intro n x; simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add,
      integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ]
            push_cast; field_simp
  | succ m ih =>
    intro n x; let f₁ (u : ℝ) : ℝ := ((n + 1 : ℕ) : ℝ) * ((x - u) ^ (m + 1) * u ^ n)
    let f₂ (u : ℝ) : ℝ := ((m + 1 : ℕ) : ℝ) * ((x - u) ^ m * u ^ (n + 1))
    have hderiv (u : ℝ) (_ : u ∈ uIcc 0 x) :
        HasDerivAt (fun v ↦ (x - v) ^ (m + 1) * v ^ (n + 1)) (f₁ u - f₂ u) u :=
      ((HasDerivAt.comp u (hasDerivAt_pow (m + 1) (x - u))
        (by simpa using (hasDerivAt_id u).const_sub x)).mul (hasDerivAt_pow (n + 1) u)).congr_deriv
        (by simp only [Function.comp_apply, Nat.add_sub_cancel, f₁, f₂]; ring)
    have hf₁ := (by fun_prop : Continuous f₁).intervalIntegrable (μ := volume) 0 x
    have hf₂ := (by fun_prop : Continuous f₂).intervalIntegrable (μ := volume) 0 x
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf₁.sub hf₂)
    rw [show (x - x) ^ (m + 1) * x ^ (n + 1) - (x - 0) ^ (m + 1) * (0 : ℝ) ^ (n + 1) = 0 by
      simp [sub_self, zero_pow (Nat.succ_ne_zero _)], intervalIntegral.integral_sub hf₁ hf₂] at hftc
    have hrel := sub_eq_zero.mp hftc
    simp only [f₁, f₂, intervalIntegral.integral_const_mul, ih (n + 1) x,
      show m + (n + 1) + 1 = m + 1 + n + 1 by omega] at hrel
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      (hrel.trans (by simp only [Nat.factorial_succ]; push_cast; ring))
private lemma integral_basis_conv (m₁ m₂ : ℝ) (i j : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (∫ p in Ioo 0 x ×ˢ Ioo 0 y, basis2D m₁ m₂ i (x - p.1) (y - p.2) * basis2D m₁ m₂ j p.1 p.2) =
      basis2D m₁ m₂ (i + j + 1) x y := by
  have h1d (a : ℝ) (m n : ℕ) {z : ℝ} (hz : 0 < z) :
      (∫ u in Ioo 0 z, basis1D a m (z - u) * basis1D a n u) = basis1D a (m + n + 1) z := by
    rw [show (fun u ↦ basis1D a m (z - u) * basis1D a n u) =
        fun u ↦ (a ^ (m + 1) * a ^ (n + 1) * Real.exp (-(a * z)) /
          ((m.factorial : ℝ) * (n.factorial : ℝ))) * ((z - u) ^ m * u ^ n) by
        ext u; unfold basis1D; rw [mul_mul_mul_comm, ← Real.exp_add,
          show -(a * (z - u)) + -(a * u) = -(a * z) by ring]; ring,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.le,
      intervalIntegral.integral_const_mul, integral_sub_pow_mul_pow m n z, basis1D,
      show a ^ (m + 1) * a ^ (n + 1) = a ^ (m + n + 1 + 1) by rw [← pow_add]; congr 1; omega]
    field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero, Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  rw [show (fun p : ℝ × ℝ ↦ basis2D m₁ m₂ i (x - p.1) (y - p.2) * basis2D m₁ m₂ j p.1 p.2) =
      fun p ↦ (basis1D (2 / m₁) (2 * i + 1) (x - p.1) * basis1D (2 / m₁) (2 * j + 1) p.1) *
        (basis1D (2 / m₂) (2 * i + 1) (y - p.2) * basis1D (2 / m₂) (2 * j + 1) p.2) by
          ext p; unfold basis2D; ring, setIntegral_prod_mul_real
      (fun u ↦ basis1D (2 / m₁) (2 * i + 1) (x - u) * basis1D (2 / m₁) (2 * j + 1) u)
      (fun v ↦ basis1D (2 / m₂) (2 * i + 1) (y - v) * basis1D (2 / m₂) (2 * j + 1) v),
    h1d (2 / m₁) _ _ hx, h1d (2 / m₂) _ _ hy,
    show (2 * i + 1) + (2 * j + 1) + 1 = 2 * (i + j + 1) + 1 by omega, basis2D]
private lemma integrableOn_basis_conv (m₁ m₂ : ℝ) (i j : ℕ) (x y : ℝ) : IntegrableOn
    (fun p : ℝ × ℝ ↦ basis2D m₁ m₂ i (x - p.1) (y - p.2) * basis2D m₁ m₂ j p.1 p.2)
    (Ioo 0 x ×ˢ Ioo 0 y) := by
  have h1d (a z : ℝ) : IntegrableOn (fun u ↦ basis1D a (2 * i + 1) (z - u) *
      basis1D a (2 * j + 1) u) (Ioo 0 z) :=
    ((by unfold basis1D; fun_prop : Continuous _).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  simpa only [basis2D, mul_mul_mul_comm] using
    integrableOn_prod_mul_real (h1d (2 / m₁) x) (h1d (2 / m₂) y)
private noncomputable def gainCoeff (N₀ s : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => (1 / 2) * ((m + 1 : ℕ) : ℝ) * (4 * N₀ / (N₀ * s + 2) ^ 2) ^ 2 *
      (N₀ * s / (N₀ * s + 2)) ^ m
private lemma hasDerivAt_coeff {N₀ s : ℝ} (hs : -2 < N₀ * s) (k : ℕ) : HasDerivAt
    (fun τ ↦ coeff N₀ τ k) (gainCoeff N₀ s k - 2 * N₀ / (2 + N₀ * s) * coeff N₀ s k) s := by
  have hden_ne : N₀ * s + 2 ≠ 0 := by linarith
  have h2den_ne : 2 + N₀ * s ≠ 0 := by linarith
  have hlin : HasDerivAt (fun τ ↦ N₀ * τ) N₀ s := by simpa using (hasDerivAt_id s).const_mul N₀
  have hden : HasDerivAt (fun τ ↦ N₀ * τ + 2) N₀ s := by simpa using hlin.add_const (2 : ℝ)
  have hden_sq : HasDerivAt (fun τ ↦ (N₀ * τ + 2) ^ 2) (2 * (N₀ * s + 2) ^ 1 * N₀) s :=
    (HasDerivAt.comp s (hasDerivAt_pow 2 (N₀ * s + 2)) hden).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have ha : HasDerivAt (fun τ ↦ 4 * N₀ / (N₀ * τ + 2) ^ 2) (-(8 * N₀ ^ 2 / (N₀ * s + 2) ^ 3)) s :=
    ((hasDerivAt_const s (4 * N₀)).div hden_sq (pow_ne_zero 2 hden_ne)).congr_deriv
      (by field_simp; ring)
  have hq : HasDerivAt (fun τ ↦ N₀ * τ / (N₀ * τ + 2)) (2 * N₀ / (N₀ * s + 2) ^ 2) s :=
    (hlin.div hden hden_ne).congr_deriv (by field_simp; ring)
  rcases k with _ | m
  · exact (ha.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by simp [coeff])).congr_deriv
      (by simp only [gainCoeff, coeff, pow_zero, mul_one]; field_simp; ring)
  · refine (ha.mul (HasDerivAt.comp s (hasDerivAt_pow (m + 1) (N₀ * s / (N₀ * s + 2)))
      hq)).congr_deriv ?_
    simp only [gainCoeff, coeff, comp_apply, Nat.add_sub_cancel, pow_succ]; field_simp; ring
/-- The exact bivariate series `bsceExactSeries` satisfies the two-dimensional constant-kernel
($K \equiv 1$) Smoluchowski coagulation PDE on $(0, \infty)^2 \times (0, \infty)$. -/
theorem deriv_bsceExactSeries_eq_bivariateCoagOp {N₀ m₁ m₂ x y t : ℝ}
    (hN₀ : 0 < N₀) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    deriv (bsceExactSeries N₀ m₁ m₂ x y) t =
      bivariateCoagOp (bivariateConstKernel 1) (fun u v ↦ bsceExactSeries N₀ m₁ m₂ u v t) x y := by
  let u := bsceExactSeries N₀ m₁ m₂; let K₁ := bivariateConstKernel 1
  let ϕ (k : ℕ) : ℝ := basis2D m₁ m₂ k x y; let B : ℝ := 4 / (m₁ * m₂)
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hϕ_nn := basis2D_nonneg hm₁ hm₂ hx.le hy.le
  have hb1 {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) (n : ℕ) : basis1D a n z ≤ a := by
    simpa [abs_of_nonneg ha, abs_of_nonneg (mul_nonneg ha hz)] using
      (le_abs_self _).trans (abs_basis1D_le a n z)
  have hϕ_le (k : ℕ) : ϕ k ≤ B := (mul_le_mul (hb1 (by positivity) hx.le _)
    (hb1 (by positivity) hy.le _) (basis1D_nonneg (by positivity) _ hy.le)
    (by positivity)).trans_eq (by dsimp [B]; ring)
  let r : ℝ := 2 * N₀ * t / (2 * N₀ * t + 2); have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
  have hr_norm : ‖r‖ < 1 :=
    Real.norm_eq_abs r ▸ abs_bsceRatio_lt_one (by linarith [mul_pos hN₀ ht])
  let ub : ℕ → ℝ | 0 => N₀ ^ 2 * B | m + 1 => N₀ ^ 2 * B * (((m + 1 : ℕ) : ℝ) + r) * r ^ m
  have hub_sum : Summable ub := (summable_nat_add_iff 1).mp <|
    ((hasSum_poly2_geometric hr_norm 0 (N₀ ^ 2 * B) (N₀ ^ 2 * B * (1 + r))).summable).congr
      fun m ↦ by simp only [ub, Nat.cast_add, Nat.cast_one]; ring
  have hbd (k : ℕ) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) (2 * t)) :
      ‖(gainCoeff N₀ s k - 2 * N₀ / (2 + N₀ * s) * coeff N₀ s k) * ϕ k‖ ≤ ub k := by
    have hns : 0 < N₀ * s := mul_pos hN₀ hs.1; have h4 : 4 ≤ (N₀ * s + 2) ^ 2 := by nlinarith
    have hns_lt : N₀ * s < 2 * N₀ * t := by nlinarith [hs.2]
    have hAs : 4 * N₀ / (N₀ * s + 2) ^ 2 ≤ N₀ := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have hLs : 2 * N₀ / (2 + N₀ * s) ≤ N₀ := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have hqs : N₀ * s / (N₀ * s + 2) ≤ r := by
      dsimp only [r]; rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
    have hqs_nn : 0 ≤ N₀ * s / (N₀ * s + 2) := by positivity
    have hloss_nn : 0 ≤ 2 * N₀ / (2 + N₀ * s) * coeff N₀ s k := by simp only [coeff]; positivity
    have hloss_le : 2 * N₀ / (2 + N₀ * s) * coeff N₀ s k ≤ N₀ ^ 2 * r ^ k :=
      (show 2 * N₀ / (2 + N₀ * s) * (4 * N₀ / (N₀ * s + 2) ^ 2 * (N₀ * s / (N₀ * s + 2)) ^ k) ≤
        N₀ * (N₀ * r ^ k) by gcongr).trans_eq (by ring)
    rcases k with _ | m
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hϕ_nn 0), gainCoeff, zero_sub, abs_neg,
        abs_of_nonneg hloss_nn]
      exact (mul_le_mul (by simpa using hloss_le) (hϕ_le 0) (hϕ_nn 0) (by positivity)).trans_eq rfl
    · have hgain_nn : 0 ≤ gainCoeff N₀ s (m + 1) := by simp only [gainCoeff]; positivity
      have hgain_le : gainCoeff N₀ s (m + 1) ≤ ((m + 1 : ℕ) : ℝ) * N₀ ^ 2 * r ^ m :=
        (show (1 / 2) * ((m + 1 : ℕ) : ℝ) * (4 * N₀ / (N₀ * s + 2) ^ 2) ^ 2 *
            (N₀ * s / (N₀ * s + 2)) ^ m ≤ (1 / 2) * ((m + 1 : ℕ) : ℝ) * N₀ ^ 2 * r ^ m by
          gcongr).trans (by linarith [show 0 ≤ ((m + 1 : ℕ) : ℝ) * N₀ ^ 2 * r ^ m by positivity])
      have habs : |gainCoeff N₀ s (m + 1) - 2 * N₀ / (2 + N₀ * s) * coeff N₀ s (m + 1)| ≤
          ((m + 1 : ℕ) : ℝ) * N₀ ^ 2 * r ^ m + N₀ ^ 2 * r ^ (m + 1) :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg hgain_nn, abs_of_nonneg hloss_nn]; linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hϕ_nn (m + 1))]
      exact (mul_le_mul habs (hϕ_le _) (hϕ_nn _) (by positivity)).trans_eq
        (by simp only [ub, pow_succ]; ring)
  have hmem_t : t ∈ Ioo (0 : ℝ) (2 * t) := ⟨ht, by linarith⟩
  have hsum_u : Summable (fun k : ℕ ↦ coeff N₀ t k * ϕ k) :=
    (summable_bsceExactSeriesTerm hN₀ ht.le m₁ m₂ x y).congr fun k ↦ term_eq_basis N₀ m₁ m₂ x y t k
  have hlhs_eq : deriv (u x y) t =
      ∑' k : ℕ, (gainCoeff N₀ t k - 2 * N₀ / (2 + N₀ * t) * coeff N₀ t k) * ϕ k := by
    rw [show u x y = fun s ↦ ∑' k : ℕ, coeff N₀ s k * ϕ k from
      funext fun s ↦ tsum_congr fun k ↦ term_eq_basis N₀ m₁ m₂ x y s k,
      (hasDerivAt_tsum_of_isPreconnected (t := Ioo (0 : ℝ) (2 * t)) hub_sum isOpen_Ioo
        isPreconnected_Ioo (fun k s hs ↦
          (hasDerivAt_coeff (by linarith [mul_pos hN₀ hs.1]) k).mul_const (ϕ k))
        hbd hmem_t hsum_u hmem_t).deriv]
  let A : ℝ := 4 * N₀ / (N₀ * t + 2) ^ 2; let q : ℝ := N₀ * t / (N₀ * t + 2)
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  have hq_norm : ‖q‖ < 1 :=
    Real.norm_eq_abs q ▸ abs_bsceRatio_lt_one (by linarith [mul_pos hN₀ ht])
  let Qxy : Set (ℝ × ℝ) := Ioo 0 x ×ˢ Ioo 0 y
  let g2 (i j : ℕ) (p : ℝ × ℝ) : ℝ := basis2D m₁ m₂ i (x - p.1) (y - p.2) * basis2D m₁ m₂ j p.1 p.2
  let H (m : ℕ) (p : ℝ × ℝ) : ℝ := ∑ ij ∈ Finset.antidiagonal m, coeff N₀ t ij.1 *
    coeff N₀ t ij.2 * g2 ij.1 ij.2 p
  have hH_int (m : ℕ) : Integrable (H m) (volume.restrict Qxy) :=
    integrable_finsetSum _ fun ij _ ↦ (integrableOn_basis_conv m₁ m₂ ij.1 ij.2 x y).const_mul _
  have hH_val (m : ℕ) : (∫ p in Qxy, H m p) = ((m + 1 : ℕ) : ℝ) * A ^ 2 * q ^ m * ϕ (m + 1) := by
    rw [integral_finsetSum _ fun ij _ ↦ (integrableOn_basis_conv m₁ m₂ ij.1 ij.2 x y).const_mul _]
    have hconst (ij : ℕ × ℕ) (hij : ij ∈ Finset.antidiagonal m) :
        (∫ p in Qxy, coeff N₀ t ij.1 * coeff N₀ t ij.2 * g2 ij.1 ij.2 p) =
          A ^ 2 * q ^ m * ϕ (m + 1) := by
      have hij_eq : ij.1 + ij.2 = m := Finset.mem_antidiagonal.mp hij
      rw [integral_const_mul, integral_basis_conv m₁ m₂ ij.1 ij.2 hx hy, hij_eq]
      change (A * q ^ ij.1) * (A * q ^ ij.2) * ϕ (m + 1) = A ^ 2 * q ^ m * ϕ (m + 1)
      rw [mul_mul_mul_comm A _ A _, ← sq, ← pow_add, hij_eq]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    ring
  have hH_norm (m : ℕ) : (∫ p in Qxy, ‖H m p‖) = ((m + 1 : ℕ) : ℝ) * A ^ 2 * q ^ m * ϕ (m + 1) := by
    rw [← hH_val m]; refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
      fun p hp ↦ Real.norm_of_nonneg (Finset.sum_nonneg fun ij _ ↦ ?_)
    have hc (j : ℕ) : 0 ≤ coeff N₀ t j := by simp only [coeff]; positivity
    exact mul_nonneg (mul_nonneg (hc ij.1) (hc ij.2)) (mul_nonneg
      (basis2D_nonneg hm₁ hm₂ (sub_pos.mpr hp.1.2).le (sub_pos.mpr hp.2.2).le ij.1)
      (basis2D_nonneg hm₁ hm₂ hp.1.1.le hp.2.1.le ij.2))
  have hgain_sum : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * A ^ 2 * q ^ m * ϕ (m + 1)) := by
    refine Summable.of_nonneg_of_le (fun m ↦ by have := hϕ_nn (m + 1); positivity) (fun m ↦ ?_)
      ((hasSum_poly2_geometric hq_norm 0 (A ^ 2 * B) (A ^ 2 * B)).summable)
    calc ((m + 1 : ℕ) : ℝ) * A ^ 2 * q ^ m * ϕ (m + 1)
        ≤ ((m + 1 : ℕ) : ℝ) * A ^ 2 * q ^ m * B := by gcongr; exact hϕ_le (m + 1)
      _ = (0 * (m : ℝ) ^ 2 + A ^ 2 * B * (m : ℝ) + A ^ 2 * B) * q ^ m := by push_cast; ring
  have hgain_k_sum : Summable (fun k : ℕ ↦ gainCoeff N₀ t k * ϕ k) := (summable_nat_add_iff 1).mp
    ((hgain_sum.mul_left (1 / 2)).congr fun m ↦ by simp only [gainCoeff, A, q]; ring)
  have hgain_eq : bivariateGainOp K₁ (fun a b ↦ u a b t) x y =
      ∑' k : ℕ, gainCoeff N₀ t k * ϕ k := by
    let hS := summable_bsceExactSeriesTerm hN₀ ht.le m₁ m₂
    have hpt : EqOn (fun p : ℝ × ℝ ↦ K₁ (x - p.1) (y - p.2) p.1 p.2 *
          u (x - p.1) (y - p.2) t * u p.1 p.2 t) (fun p ↦ ∑' m : ℕ, H m p) Qxy := fun p _ ↦ by
      dsimp only [K₁, u]; rw [bivariateConstKernel_apply, one_mul, bsceExactSeries, bsceExactSeries,
        tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hS _ _).norm (hS _ _).norm]
      exact tsum_congr fun m ↦ Finset.sum_congr rfl fun ij _ ↦ by
        dsimp only [g2]; rw [term_eq_basis, term_eq_basis]; ring
    rw [bivariateGainOp_apply, show Ioo 0 x ×ˢ Ioo 0 y = Qxy from rfl,
      setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hpt,
      ← integral_tsum_of_summable_integral_norm hH_int (hgain_sum.congr fun m ↦ (hH_norm m).symm),
      tsum_congr hH_val, ← tsum_mul_left, hgain_k_sum.tsum_eq_zero_add, gainCoeff, zero_mul]
    rw [zero_add]; exact tsum_congr fun m ↦ by simp only [gainCoeff, A, q]; ring
  have hloss_eq : bivariateLossOp K₁ (fun a b ↦ u a b t) x y =
      ∑' k : ℕ, 2 * N₀ / (2 + N₀ * t) * (coeff N₀ t k * ϕ k) := by
    have hI : (∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), K₁ x p.1 y p.2 * u p.1 p.2 t) =
        2 * N₀ / (2 + N₀ * t) := by
      rw [← bivariateMoment_00_bsceExactSeries hN₀ hm₁ hm₂ ht.le, bivariateMoment_apply]
      dsimp only [K₁, u]; simp only [bivariateConstKernel_apply, pow_zero, one_mul]
    rw [bivariateLossOp_apply, hI, mul_comm]; dsimp only [u]; rw [bsceExactSeries, ← tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [term_eq_basis]
  change deriv (u x y) t = bivariateCoagOp K₁ (fun a b ↦ u a b t) x y
  rw [hlhs_eq, show (fun k : ℕ ↦ (gainCoeff N₀ t k - 2 * N₀ / (2 + N₀ * t) * coeff N₀ t k) * ϕ k) =
      fun k ↦ gainCoeff N₀ t k * ϕ k - 2 * N₀ / (2 + N₀ * t) * (coeff N₀ t k * ϕ k) by ext k; ring,
    hgain_k_sum.tsum_sub (hsum_u.mul_left _), bivariateCoagOp_apply, hgain_eq, hloss_eq]
/-! ### 2. Exact AHPETM Series Components for the Bivariate Benchmark -/
private lemma coagOp_two_mode {m₁ m₂ x y : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hx : 0 < x) (hy : 0 < y) (α₀ α₁ : ℝ) :
    bivariateCoagOp (bivariateConstKernel 1)
      (fun u v ↦ α₀ * basis2D m₁ m₂ 0 u v + α₁ * basis2D m₁ m₂ 1 u v) x y =
      -((α₀ + α₁) * α₀) * basis2D m₁ m₂ 0 x y + ((1 / 2) * α₀ ^ 2 - (α₀ + α₁) * α₁) *
        basis2D m₁ m₂ 1 x y + (α₀ * α₁) * basis2D m₁ m₂ 2 x y +
        ((1 / 2) * α₁ ^ 2) * basis2D m₁ m₂ 3 x y := by
  let α : ℕ → ℝ := fun i ↦ if i = 0 then α₀ else α₁
  let f (u v : ℝ) : ℝ := ∑ i ∈ Finset.range 2, α i * basis2D m₁ m₂ i u v
  have hf : (fun u v ↦ α₀ * basis2D m₁ m₂ 0 u v + α₁ * basis2D m₁ m₂ 1 u v) = f := by
    ext u v; simp [f, α, Finset.sum_range_succ]
  let Qxy : Set (ℝ × ℝ) := Ioo 0 x ×ˢ Ioo 0 y
  let g (i j : ℕ) (p : ℝ × ℝ) : ℝ := basis2D m₁ m₂ i (x - p.1) (y - p.2) * basis2D m₁ m₂ j p.1 p.2
  have hg (i j : ℕ) : IntegrableOn (g i j) Qxy := integrableOn_basis_conv m₁ m₂ i j x y
  have hgain : bivariateGainOp (bivariateConstKernel 1) f x y = (1 / 2) *
      ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, α i * α j * basis2D m₁ m₂ (i + j + 1) x y := by
    rw [bivariateGainOp_apply, show Ioo 0 x ×ˢ Ioo 0 y = Qxy from rfl,
      show (fun p : ℝ × ℝ ↦ bivariateConstKernel 1 (x - p.1) (y - p.2) p.1 p.2 *
        f (x - p.1) (y - p.2) * f p.1 p.2) = fun p ↦ ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2,
          (α i * α j) * g i j p by
        ext p; simp only [bivariateConstKernel_apply, one_mul, f, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by dsimp [g]; ring,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hg i j).const_mul _]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hg i j).const_mul _]; exact Finset.sum_congr rfl fun j _ ↦
      by rw [integral_const_mul, integral_basis_conv m₁ m₂ i j hx hy]
  have hb_val (k : ℕ) : (∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), basis2D m₁ m₂ k p.1 p.2) = 1 := by
    have hfac : ((2 * k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simpa [div_self hfac] using integral_pow_basis2D hm₁ hm₂ 0 k
  have hb_int (i : ℕ) : IntegrableOn (fun p : ℝ × ℝ ↦ basis2D m₁ m₂ i p.1 p.2) (Ioi 0 ×ˢ Ioi 0) :=
    by simpa using integrableOn_pow_basis2D hm₁ hm₂ 0 i
  have hloss : bivariateLossOp (bivariateConstKernel 1) f x y =
      f x y * ∑ i ∈ Finset.range 2, α i := by
    rw [bivariateLossOp_apply, show (fun p : ℝ × ℝ ↦
        bivariateConstKernel 1 x p.1 y p.2 * f p.1 p.2) =
        fun p ↦ ∑ i ∈ Finset.range 2, α i * basis2D m₁ m₂ i p.1 p.2 by
          ext p; simp [bivariateConstKernel_apply, f],
      integral_finsetSum _ fun i _ ↦ (hb_int i).const_mul _]
    simp only [integral_const_mul, hb_val, mul_one]
  rw [hf, bivariateCoagOp_apply, hgain, hloss]
  simp only [f, α, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
private lemma basis_ex66_eval (k : ℕ) (x y : ℝ) :
    basis2D (1 / 25) (1 / 25) k x y = (50 : ℝ) ^ (4 * k + 4) / (((2 * k + 1).factorial : ℝ) ^ 2) *
      (x ^ (2 * k + 1) * y ^ (2 * k + 1) * Real.exp (-50 * x - 50 * y)) := by
  unfold basis2D basis1D; rw [show (2 : ℝ) / (1 / 25 : ℝ) = 50 by norm_num, mul_mul_mul_comm,
    ← Real.exp_add, show -(50 * x) + -(50 * y) = -50 * x - 50 * y by ring,
    ← show (50 : ℝ) ^ (2 * k + 1 + 1) * (50 : ℝ) ^ (2 * k + 1 + 1) = (50 : ℝ) ^ (4 * k + 4) by
      rw [← pow_add]; congr 1; omega]; ring
private lemma bsceEx66Init_eq_basis : bsceEx66Init = basis2D (1 / 25) (1 / 25) 0 := by
  ext x y; rw [bsceEx66Init_eq, basis_ex66_eval 0]; norm_num; ring
/-- Zeroth AHPETM component $v_0(x, y, t) = 6250000\, x y\, \mathrm{e}^{-50 x - 50 y}$. -/
theorem bsceTerm_ex66_zero (x y t : ℝ) : bsceTerm (bivariateConstKernel 1) bsceEx66Init 0 x y t =
    6250000 * x * y * Real.exp (-50 * x - 50 * y) := by rw [bsceTerm_zero, bsceEx66Init_eq]
private lemma bsce_ex66_H0_eval {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    bivariateCoagOp (bivariateConstKernel 1) bsceEx66Init x y =
      (1 / 2) * basis2D (1 / 25) (1 / 25) 1 x y - basis2D (1 / 25) (1 / 25) 0 x y := by
  rw [show bsceEx66Init = fun u v ↦ (1 : ℝ) * basis2D (1 / 25) (1 / 25) 0 u v +
      (0 : ℝ) * basis2D (1 / 25) (1 / 25) 1 u v by ext u v; rw [bsceEx66Init_eq_basis]; ring,
    coagOp_two_mode (by positivity) (by positivity) hx hy 1 0]; ring
private lemma bsceTerm_ex66_one_basis {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t) :
    bsceTerm (bivariateConstKernel 1) bsceEx66Init 1 x y t =
      t * ((1 / 2) * basis2D (1 / 25) (1 / 25) 1 x y - basis2D (1 / 25) (1 / 25) 0 x y) := by
  rw [bsceTerm_succ, accelHePoly_zero, volterraIntegral_apply,
    show (fun s : ℝ ↦ bivariateCoagOp (bivariateConstKernel 1)
      (fun a b ↦ bsceTerm (bivariateConstKernel 1) bsceEx66Init 0 a b s) x y) =
      fun _ ↦ (1 / 2) * basis2D (1 / 25) (1 / 25) 1 x y - basis2D (1 / 25) (1 / 25) 0 x y by
        ext s; simp only [bsceTerm_zero]; exact bsce_ex66_H0_eval hx hy,
    setIntegral_const, Real.volume_real_Ioc_of_le ht, sub_zero, smul_eq_mul]
/-- Exact first AHPETM component $v_1(x, y, t)$ for `bsceEx66Init` on $x, y > 0$ and $t \ge 0$. -/
theorem bsceTerm_ex66_one {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t) :
    bsceTerm (bivariateConstKernel 1) bsceEx66Init 1 x y t = t * x * y *
      Real.exp (-50 * x - 50 * y) * ((4882812500000 / 9) * x ^ 2 * y ^ 2 - 6250000) := by
  rw [bsceTerm_ex66_one_basis hx hy ht, basis_ex66_eval 1, basis_ex66_eval 0]
  norm_num [Nat.factorial]; ring
private lemma bivariateCoagOp_congr_pos (K : ℝ → ℝ → ℝ → ℝ → ℝ) {f₁ f₂ : ℝ → ℝ → ℝ}
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : ∀ a > 0, ∀ b > 0, f₁ a b = f₂ a b) :
    bivariateCoagOp K f₁ x y = bivariateCoagOp K f₂ x y := by
  rw [bivariateCoagOp_apply, bivariateCoagOp_apply, bivariateGainOp_apply, bivariateGainOp_apply,
    bivariateLossOp_apply, bivariateLossOp_apply, h x hx y hy]; congr 2
  · exact setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp ↦ by
      rw [h (x - p.1) (sub_pos.mpr hp.1.2) (y - p.2) (sub_pos.mpr hp.2.2), h p.1 hp.1.1 p.2 hp.2.1]
  · exact setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun p hp ↦
      by rw [h p.1 hp.1 p.2 hp.2]

/-- Exact second AHPETM component $v_2(x, y, t)$ for `bsceEx66Init` on $x, y > 0$ and $t \ge 0$,
consisting purely of $t^2$ and $t^3$ terms (with zero linear-in-$t$ term). -/
theorem bsceTerm_ex66_two {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t) :
    bsceTerm (bivariateConstKernel 1) bsceEx66Init 2 x y t = x * y * Real.exp (-50 * x - 50 * y) *
      ((29802322387695312500000 / 11907) * t ^ 3 * x ^ 6 * y ^ 6 -
        (76293945312500000 / 27) * t ^ 3 * x ^ 4 * y ^ 4 +
        (2441406250000 / 9) * t ^ 3 * x ^ 2 * y ^ 2 - (3125000 / 3) * t ^ 3 +
        (38146972656250000 / 9) * t ^ 2 * x ^ 4 * y ^ 4 -
        (2441406250000 / 3) * t ^ 2 * x ^ 2 * y ^ 2 + 4687500 * t ^ 2) := by
  let K₁ := bivariateConstKernel 1; let ϕ (k : ℕ) : ℝ := basis2D (1 / 25) (1 / 25) k x y
  let G (w : ℝ → ℝ → ℝ → ℝ) (x' y' s : ℝ) : ℝ := bivariateCoagOp K₁ (fun a b ↦ w a b s) x' y'
  let A_lin : ℝ := (3 / 2) * ϕ 0 - (3 / 2) * ϕ 1 + (1 / 2) * ϕ 2
  let B_quad : ℝ := -(1 / 2) * ϕ 0 + (3 / 4) * ϕ 1 - (1 / 2) * ϕ 2 + (1 / 8) * ϕ 3
  have hH1 : EqOn (accelHePoly G (bsceTerm K₁ bsceEx66Init) 1 x y)
      (fun s : ℝ ↦ A_lin * s + B_quad * s ^ 2) (Ioc 0 t) := fun s hs ↦ by
    rw [accelHePoly_succ_eq_sub]; simp only [Pi.sub_apply, G, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Pi.add_apply]
    have h1 : bivariateCoagOp K₁ (fun a b ↦ bsceTerm K₁ bsceEx66Init 0 a b s +
          bsceTerm K₁ bsceEx66Init 1 a b s) x y =
        bivariateCoagOp K₁ (fun a b ↦ (1 - s) * basis2D (1 / 25) (1 / 25) 0 a b +
          (s / 2) * basis2D (1 / 25) (1 / 25) 1 a b) x y :=
      bivariateCoagOp_congr_pos K₁ hx hy fun a ha b hb ↦ by
        dsimp only [K₁]; rw [bsceTerm_zero, bsceTerm_ex66_one_basis ha hb hs.1.le,
          bsceEx66Init_eq_basis]; ring
    have h0 : bivariateCoagOp K₁ (fun a b ↦ bsceTerm K₁ bsceEx66Init 0 a b s) x y =
        (1 / 2) * ϕ 1 - ϕ 0 := by simp only [bsceTerm_zero, K₁, ϕ]; exact bsce_ex66_H0_eval hx hy
    rw [h1, h0]; dsimp only [K₁]
    rw [coagOp_two_mode (by positivity) (by positivity) hx hy (1 - s) (s / 2)]
    dsimp only [A_lin, B_quad, ϕ]; ring
  rw [bsceTerm_succ, volterraIntegral_apply, setIntegral_congr_fun measurableSet_Ioc hH1,
    ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 t)
      ((by fun_prop : Continuous _).intervalIntegrable 0 t),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    show (∫ s in (0 : ℝ)..t, s) = t ^ 2 / 2 by simp,
    show (∫ s in (0 : ℝ)..t, s ^ 2) = t ^ 3 / 3 by rw [integral_pow]; norm_num]
  dsimp only [A_lin, B_quad, ϕ]; rw [basis_ex66_eval 0, basis_ex66_eval 1, basis_ex66_eval 2,
    basis_ex66_eval 3]; norm_num [Nat.factorial]; ring

/-! ### 3. Discrepancy Witnesses and Counterexamples -/

/-- Literal floating-point transcription of the printed $v_2(x, y, t)$ formula with $+ 6 t$. -/
noncomputable def bsceEx66PrintedV2 (x y t : ℝ) : ℝ :=
  (3.10441e-10 : ℝ) * x * y * Real.exp (-50 * x - 50 * y) *
    ((8.06248e27 : ℝ) * t ^ 3 * x ^ 6 * y ^ 6 - (9.10222e24 : ℝ) * t ^ 3 * x ^ 4 * y ^ 4 +
      (8.73813e20 : ℝ) * t ^ 3 * x ^ 2 * y ^ 2 - (3.35544e15 : ℝ) * t ^ 3 +
      (1.36533e25 : ℝ) * t ^ 2 * x ^ 4 * y ^ 4 - (2.62144e21 : ℝ) * t ^ 2 * x ^ 2 * y ^ 2 +
      (1.50995e16 : ℝ) * t ^ 2 + 6 * t)

/-- At $t = 0$, the exact iterate $v_2(x, y, t)$ has vanishing time derivative for $x, y > 0$. -/
theorem deriv_bsceTerm_ex66_two_at_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    deriv (bsceTerm (bivariateConstKernel 1) bsceEx66Init 2 x y) 0 = 0 := by
  let g := bsceTerm (bivariateConstKernel 1) bsceEx66Init 2 x y
  let E := x * y * Real.exp (-50 * x - 50 * y)
  let c₃ := E * ((29802322387695312500000 / 11907) * x ^ 6 * y ^ 6 -
    (76293945312500000 / 27) * x ^ 4 * y ^ 4 + (2441406250000 / 9) * x ^ 2 * y ^ 2 - 3125000 / 3)
  let c₂ := E * ((38146972656250000 / 9) * x ^ 4 * y ^ 4 -
    (2441406250000 / 3) * x ^ 2 * y ^ 2 + 4687500)
  have hleft : HasDerivWithinAt g 0 (Iic 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr
      (fun t ht ↦ by dsimp [g]; rw [bsceTerm_succ]; exact volterraIntegral_eq_zero_of_nonpos _ ht)
      (by dsimp [g]; rw [bsceTerm_succ]; exact volterraIntegral_eval_zero _)
  have hright : HasDerivWithinAt g 0 (Ici 0) 0 :=
    ((((hasDerivAt_pow 3 (0 : ℝ)).const_mul c₃).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c₂)).congr_deriv (by norm_num)).hasDerivWithinAt.congr
      (fun t (ht : 0 ≤ t) ↦ by dsimp [g]; rw [bsceTerm_ex66_two hx hy ht]; dsimp [c₃, c₂, E]; ring)
      (by dsimp [g]; rw [bsceTerm_ex66_two hx hy le_rfl]; dsimp [c₃, c₂, E]; ring)
  exact (hasDerivWithinAt_univ.mp
    (by rw [← Iic_union_Ici (a := (0 : ℝ))]; exact hleft.union hright)).deriv

/-- `bsceEx66PrintedV2` has nonzero time derivative at $t = 0$ for all $x, y > 0$. -/
theorem deriv_bsceEx66PrintedV2_at_zero_ne_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    deriv (bsceEx66PrintedV2 x y) 0 ≠ 0 := by
  let E := (3.10441e-10 : ℝ) * x * y * Real.exp (-50 * x - 50 * y)
  let a₃ := (8.06248e27 : ℝ) * x ^ 6 * y ^ 6 - (9.10222e24 : ℝ) * x ^ 4 * y ^ 4 +
    (8.73813e20 : ℝ) * x ^ 2 * y ^ 2 - (3.35544e15 : ℝ)
  let a₂ := (1.36533e25 : ℝ) * x ^ 4 * y ^ 4 - (2.62144e21 : ℝ) * x ^ 2 * y ^ 2 + (1.50995e16 : ℝ)
  have hd : HasDerivAt (fun t : ℝ ↦ E * (a₃ * t ^ 3 + a₂ * t ^ 2 + 6 * t)) (6 * E) 0 :=
    (((((hasDerivAt_pow 3 (0 : ℝ)).const_mul a₃).add ((hasDerivAt_pow 2 (0 : ℝ)).const_mul a₂)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul 6)).const_mul E).congr_deriv (by norm_num; ring)
  rw [show bsceEx66PrintedV2 x y = fun t : ℝ ↦ E * (a₃ * t ^ 3 + a₂ * t ^ 2 + 6 * t) by
    ext t; rw [bsceEx66PrintedV2]; dsimp only [E, a₃, a₂]; ring, hd.deriv]
  linarith [show 0 < E by dsimp only [E]; positivity]

/-- For $p_1 = 1 \ne 2 = p_2$, `bsceTable3Literal` has zeroth moment $8 / 27 \ne 1$ at $t = 0$. -/
theorem bsceTable3Literal_discrepancy_p1_ne_p2 :
    bivariateMoment 0 0 (fun x y ↦ bsceTable3Literal 1 1 2 1 1 x y 0) ≠ 1 := by
  have hpt : EqOn (fun p : ℝ × ℝ ↦ p.1 ^ 0 * p.2 ^ 0 * bsceTable3Literal 1 1 2 1 1 p.1 p.2 0)
      (fun p : ℝ × ℝ ↦ (16 * (p.1 ^ 1 * Real.exp (-(2 * p.1)))) *
        (p.2 ^ 2 * Real.exp (-(3 * p.2)))) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := fun p _ ↦ by
    dsimp only; rw [pow_zero, pow_zero, one_mul, one_mul, bsceTable3Literal,
      tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk])]; simp only [Nat.cast_zero]
    rw [show ((0 : ℝ) + 1) * (1 + 1) - 1 = ((1 : ℕ) : ℝ) by norm_num,
      show ((0 : ℝ) + 1) * (2 + 1) - 1 = ((2 : ℕ) : ℝ) by norm_num,
      show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast,
      show ((2 : ℕ) : ℝ) * (0 + 1) = ((1 : ℕ) : ℝ) + 1 by norm_num,
      show ((3 : ℕ) : ℝ) * (0 + 1) = ((2 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
      show -(((2 : ℕ) : ℝ) * p.1 / 1) - ((3 : ℕ) : ℝ) * p.2 / 1 = -(2 * p.1) + -(3 * p.2) by
        push_cast; ring, Real.exp_add]; norm_num [Nat.factorial]; ring
  rw [bivariateMoment_apply, setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) hpt,
    setIntegral_prod_mul_real (fun x ↦ 16 * (x ^ 1 * Real.exp (-(2 * x))))
      (fun y ↦ y ^ 2 * Real.exp (-(3 * y))), integral_const_mul,
    TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 (by positivity),
    TauCeti.integral_pow_mul_exp_neg_mul_Ioi 2 (by positivity)]; norm_num [Nat.factorial]

/-- For $N_0 = 2 \ne 1$, the zeroth moment of `bsceTable3Literal` has initial decay rate
$\mu_{0,0}'(0) = -1 \ne -2 = -\frac{1}{2} N_0^2$. -/
theorem bsceTable3Literal_discrepancy_N0_ne_one :
    deriv (fun t ↦ bivariateMoment 0 0 (fun x y ↦ bsceTable3Literal 2 1 1 1 1 x y t)) 0 = -1 ∧
      deriv (fun t ↦ bivariateMoment 0 0 (fun x y ↦ bsceTable3Literal 2 1 1 1 1 x y t)) 0 ≠
        -(1 / 2) * (2 : ℝ) ^ 2 := by
  let μ (t : ℝ) : ℝ := bivariateMoment 0 0 (fun x y ↦ bsceTable3Literal 2 1 1 1 1 x y t)
  have hscale (x y t : ℝ) : bsceTable3Literal 2 1 1 1 1 x y t = 2 * bsceExactSeries 1 1 1 x y t :=
    by rw [← bsceTable3Literal_at_params 1 1 x y t, bsceTable3Literal, bsceTable3Literal]; ring
  have hev : μ =ᶠ[𝓝 0] fun t : ℝ ↦ 4 / (2 + t) := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
      with t ht
    rw [show μ t = 2 * bivariateMoment 0 0 (fun x y ↦ bsceExactSeries 1 1 1 x y t) by
      simp only [μ, bivariateMoment_apply, pow_zero, one_mul, hscale, integral_const_mul],
      moment_00_of_gt_neg_one zero_lt_one zero_lt_one (by linarith [ht.1])]; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 + t) 1 0 := by simpa using (hasDerivAt_id 0).const_add (2 : ℝ)
  have hd : HasDerivAt (fun t : ℝ ↦ 4 / (2 + t)) (-1) 0 :=
    ((hasDerivAt_const (0 : ℝ) (4 : ℝ)).div h2 (by norm_num)).congr_deriv (by norm_num)
  have hval := (hev.hasDerivAt_iff.mpr hd).deriv; exact ⟨hval, by rw [hval]; norm_num⟩

/-- Unrepaired literal bivariate iteration omitting the $-\sum_{i=0}^{n-1} H_i$ subtraction. -/
noncomputable def bsceLiteralIterTerm (K : ℝ → ℝ → ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ → ℝ) :
    ℕ → ℝ → ℝ → ℝ → ℝ
  | 0 => fun x y _ ↦ u₀ x y
  | n + 1 =>
    let v : ℕ → ℝ → ℝ → ℝ → ℝ := fun i ↦ if _hi : i ≤ n then bsceLiteralIterTerm K u₀ i else 0
    fun x y t ↦ volterraIntegral
      (fun s ↦ bivariateCoagOp K (fun a b ↦ ∑ i ∈ Finset.range (n + 1), v i a b s) x y) t
termination_by m => m
decreasing_by exact Nat.lt_succ_of_le _hi

/-- Zeroth component of `bsceLiteralIterTerm`. -/
@[simp, grind =] lemma bsceLiteralIterTerm_zero (K : ℝ → ℝ → ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ → ℝ)
    (x y t : ℝ) : bsceLiteralIterTerm K u₀ 0 x y t = u₀ x y := by rw [bsceLiteralIterTerm]

/-- Recursive step of `bsceLiteralIterTerm`. -/
theorem bsceLiteralIterTerm_succ (K : ℝ → ℝ → ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ → ℝ) (n : ℕ) (x y t : ℝ) :
    bsceLiteralIterTerm K u₀ (n + 1) x y t = volterraIntegral (fun s ↦
      bivariateCoagOp K (fun a b ↦ ∑ i ∈ Finset.range (n + 1), bsceLiteralIterTerm K u₀ i a b s)
        x y) t := by
  conv_lhs => rw [bsceLiteralIterTerm]
  dsimp only; refine congr_fun (congr_arg volterraIntegral (funext fun s ↦ ?_)) t; congr 1; ext a b
  exact Finset.sum_congr rfl fun i hi ↦ by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)]

/-- Discrepancy witness for `bsceLiteralIterTerm` on `bsceEx66Init` at $(x, y, t) = (1/50, 1/50, 1)$
showing failure of the Picard recurrence due to re-integrating $H_0$. -/
theorem bsceLiteralIterTerm_picard_discrepancy :
    let K₁ := bivariateConstKernel 1
    (∑ j ∈ Finset.range 3, bsceLiteralIterTerm K₁ bsceEx66Init j (1 / 50) (1 / 50) 1) ≠
      bsceEx66Init (1 / 50) (1 / 50) + volterraIntegral (fun s ↦
        bivariateCoagOp K₁ (fun a b ↦ ∑ j ∈ Finset.range 2, bsceLiteralIterTerm K₁ bsceEx66Init
          j a b s) (1 / 50) (1 / 50)) 1 := by
  intro K₁ hEq; let vL := bsceLiteralIterTerm K₁ bsceEx66Init
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, bsceLiteralIterTerm_zero,
    ← bsceLiteralIterTerm_succ K₁ bsceEx66Init 1 (1 / 50) (1 / 50) 1] at hEq
  have hv1_zero : vL 1 (1 / 50) (1 / 50) 1 = 0 := by dsimp [vL]; linarith
  have hv1_eq : vL 1 (1 / 50) (1 / 50) 1 = bsceTerm K₁ bsceEx66Init 1 (1 / 50) (1 / 50) 1 := by
    dsimp [vL]; rw [bsceLiteralIterTerm_succ, bsceTerm_succ, accelHePoly_zero]; simp
  rw [hv1_eq, bsceTerm_ex66_one (by positivity) (by positivity) zero_le_one] at hv1_zero
  nlinarith [Real.exp_pos (-50 * (1 / 50 : ℝ) - 50 * (1 / 50 : ℝ))]

end Papers.arxiv_2301_03215
