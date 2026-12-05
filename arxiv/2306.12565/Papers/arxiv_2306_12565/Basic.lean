module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, "Extended
   Blumberg-Dieckmann Series", arXiv:2306.12565, https://arxiv.org/abs/2306.12565. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.HurwitzLerchAbel
public import PaperLib.NumberTheory.LSeries.HurwitzZetaDerivative
public import PaperLib.NumberTheory.LSeries.HurwitzLerchZeta
public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
public import PaperLib.Analysis.SpecialFunctions.LogGammaFourier
public import PaperLib.Analysis.SpecialFunctions.DigammaMultiplication
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Core Definitions and Bridges for Extended Blumberg–Dieckmann Series

Shared definitions, trigonometric shorthands (`csec`, `ccsc`), Catalan's constant and its
exponential-zeta representation, the degenerate alternating-secant summation (Example 2), and
special-value / derivative bridges for `Complex.hurwitzLerchCont (-1) s a`, supporting Robert
Reynolds, *Extended Blumberg–Dieckmann Series* (`arXiv:2306.12565`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_12565.csec`, `Papers.arxiv_2306_12565.ccsc`: complex secant and cosecant.
- `Papers.arxiv_2306_12565.catalanConstant`,
  `Papers.arxiv_2306_12565.catalanConstant_eq_expZeta`.
- `Papers.arxiv_2306_12565.sum_alternating_csec`: finite alternating secant sum (Example 2).
- `Papers.arxiv_2306_12565.hurwitzLerchCont_neg_one_eq_hurwitzZetaReg`,
  `Papers.arxiv_2306_12565.hurwitzLerchCont_neg_one_one_eq_riemannZeta`,
  `Papers.arxiv_2306_12565.hurwitzLerchCont_neg_one_one_one`,
  `Papers.arxiv_2306_12565.deriv_hurwitzLerchCont_neg_one_neg_one`,
  `Papers.arxiv_2306_12565.deriv_hurwitzLerchCont_neg_one_neg_two`,
  `Papers.arxiv_2306_12565.deriv_hurwitzLerchCont_neg_one_half`.

## Source correspondence (`main.tex`)

- `main.tex:65-68` (`\sec`, `\csc`), `main.tex:229-235` (Example 2), `\cite{wolfram}` (`439`).
-/

public section

open Complex Real Set Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2306_12565

/-! ### Complex secant and cosecant shorthands -/

/-- Complex secant $\sec(z) = (\cos z)^{-1}$. -/
noncomputable def csec (z : ℂ) : ℂ := (Complex.cos z)⁻¹

/-- Definitional unfolding of `csec`. -/
theorem csec_def (z : ℂ) : csec z = (Complex.cos z)⁻¹ := by rw [csec]

/-- Simp/grind normalization of `csec z` to `(Complex.cos z)⁻¹`. -/
@[simp, grind =] theorem csec_eq_inv_cos (z : ℂ) : csec z = (Complex.cos z)⁻¹ := by rw [csec]

/-- Complex cosecant $\csc(z) = (\sin z)^{-1}$. -/
noncomputable def ccsc (z : ℂ) : ℂ := (Complex.sin z)⁻¹

/-- Definitional unfolding of `ccsc`. -/
theorem ccsc_def (z : ℂ) : ccsc z = (Complex.sin z)⁻¹ := by rw [ccsc]

/-- Simp/grind normalization of `ccsc z` to `(Complex.sin z)⁻¹`. -/
@[simp, grind =] theorem ccsc_eq_inv_sin (z : ℂ) : ccsc z = (Complex.sin z)⁻¹ := by rw [ccsc]

/-! ### Catalan's constant -/

/-- Catalan's constant $K = \sum_{n=0}^{\infty} \frac{(-1)^n}{(2n + 1)^2}$. -/
noncomputable def catalanConstant : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2

/-- Definitional unfolding of `catalanConstant`. -/
theorem catalanConstant_def :
    catalanConstant = ∑' n : ℕ, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2 := by rw [catalanConstant]

/-- Summability of the alternating odd-square series defining Catalan's constant. -/
theorem summable_catalanTerm :
    Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2) := by
  refine Summable.of_norm ?_
  have hp : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  refine hp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_pow,
    abs_of_pos (by positivity : 0 < 2 * (n : ℝ) + 1)]
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- `HasSum` witness for `catalanConstant`. -/
theorem hasSum_catalanConstant :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2) catalanConstant :=
  summable_catalanTerm.hasSum

/-- Complex-valued `HasSum` witness for `catalanConstant`. -/
theorem hasSum_catalanConstant_complex :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n / ((2 * (n : ℂ) + 1) ^ 2)) (catalanConstant : ℂ) := by
  simpa using Complex.ofRealCLM.hasSum hasSum_catalanConstant

/-- Expressing Catalan's constant via `HurwitzZeta.expZeta` at `± 1 / 4` and `s = 2`. -/
theorem catalanConstant_eq_expZeta :
    (catalanConstant : ℂ) =
      (HurwitzZeta.expZeta ((1 / 4 : ℝ) : UnitAddCircle) 2 -
        HurwitzZeta.expZeta ((-(1 / 4 : ℝ) : ℝ) : UnitAddCircle) 2) / (2 * Complex.I) := by
  have hneg : ((-(1 / 4 : ℝ) : ℝ) : UnitAddCircle) = -((1 / 4 : ℝ) : UnitAddCircle) := by simp
  rw [hneg, ← HurwitzZeta.sinZeta_eq]
  have hsin := HurwitzZeta.hasSum_nat_sinZeta (1 / 4 : ℝ) (by norm_num : 1 < (2 : ℂ).re)
  let g : ℕ → ℕ := fun k ↦ 2 * k + 1
  have hg_inj : Function.Injective g := fun a b h ↦ by dsimp [g] at h; omega
  have heven : ∀ n : ℕ, n ∉ Set.range g →
      (Real.sin (2 * Real.pi * (1 / 4 : ℝ) * (n : ℝ)) : ℂ) / (n : ℂ) ^ (2 : ℂ) = 0 := by
    intro n hn
    have hmod : n % 2 = 0 := by by_contra h; exact hn ⟨n / 2, by dsimp [g]; omega⟩
    have hn_eq : n = 2 * (n / 2) := by omega
    rw [hn_eq, Nat.cast_mul, Nat.cast_ofNat]
    have harg : 2 * Real.pi * (1 / 4 : ℝ) * (2 * ((n / 2 : ℕ) : ℝ)) =
        ((n / 2 : ℕ) : ℝ) * Real.pi := by ring
    rw [harg, Real.sin_nat_mul_pi, Complex.ofReal_zero, zero_div]
  have hodd := (Function.Injective.hasSum_iff hg_inj heven).mpr hsin
  refine hasSum_catalanConstant_complex.unique (hodd.congr_fun fun k ↦ ?_)
  dsimp [g]
  have harg : 2 * Real.pi * (1 / 4 : ℝ) * ((2 * k + 1 : ℕ) : ℝ) =
      Real.pi / 2 + (k : ℝ) * Real.pi := by push_cast; ring
  rw [harg, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_nat_mul_pi,
    Real.cos_nat_mul_pi, mul_zero, add_zero, one_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one]
  rw [show ((2 * k + 1 : ℕ) : ℂ) ^ (2 : ℂ) = (2 * (k : ℂ) + 1) ^ 2 by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; ring]

/-! ### Example 2: The Degenerate Case (`main.tex:229-235`) -/

private lemma cpow_neg_one_pow_mul_two_add_one (n j : ℕ) :
    (Complex.exp (Real.pi * Complex.I / (2 * (n : ℂ) + 1))) ^ (2 * n + 1) = -1 ∧
      (-1 : ℂ) ^ n * (-1 : ℂ) ^ j *
          (Complex.exp (Real.pi * Complex.I / (2 * (n : ℂ) + 1))) ^ j =
        -(-(Complex.exp (Real.pi * Complex.I / (2 * (n : ℂ) + 1))) ^ (2 * j)) ^ (n + 1) := by
  set N : ℕ := 2 * n + 1
  set ζ : ℂ := Complex.exp (Real.pi * Complex.I / (2 * (n : ℂ) + 1))
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζN : ζ ^ N = -1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have harg : (N : ℂ) * (Real.pi * Complex.I / (2 * (n : ℂ) + 1)) = Real.pi * Complex.I := by
      have hcast : (N : ℂ) = 2 * (n : ℂ) + 1 := by dsimp [N]; push_cast; ring
      rw [← hcast, mul_div_cancel₀ _ hN]
    rw [harg, Complex.exp_pi_mul_I]
  refine ⟨hζN, ?_⟩
  have hpow : ζ ^ (2 * j * (n + 1)) = (-1 : ℂ) ^ j * ζ ^ j := by
    have hexp : 2 * j * (n + 1) = N * j + j := by dsimp [N]; ring
    rw [hexp, pow_add, pow_mul, hζN]
  rw [neg_pow (ζ ^ (2 * j)), ← pow_mul, hpow, pow_succ (-1 : ℂ) n]; ring

private lemma geom_sub_sum (x y : ℂ) (n : ℕ) :
    (x - y) * ∑ l ∈ Finset.range (n + 1), x ^ l * y ^ (n - l) =
      x ^ (n + 1) - y ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hshift : ∑ l ∈ Finset.range (m + 1), x ^ l * y ^ (m + 1 - l) =
        y * ∑ l ∈ Finset.range (m + 1), x ^ l * y ^ (m - l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl_le : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [show m + 1 - l = (m - l) + 1 by omega, pow_succ']; ring
    rw [hshift, ← mul_assoc, mul_comm (x - y) y, mul_assoc, ih]
    simp only [Nat.sub_self, pow_zero, mul_one]; ring

private lemma csec_eq_of_two_mul_cos_mul {θ E D : ℂ} (hE : E ≠ 0)
    (h : 2 * Complex.cos θ * E = D) : csec θ = 2 * E / D := by
  rw [csec_eq_inv_cos, inv_eq_iff_eq_inv, inv_div]
  apply mul_right_cancel₀ hE
  calc Complex.cos θ * E = (2 * Complex.cos θ * E) / 2 := by ring
    _ = D / 2 := by rw [h]
    _ = D / (2 * E) * E := by field_simp [hE]

/-- **Example 2 (`main.tex:229-235`, The Degenerate Case)**: finite alternating secant sum. -/
theorem sum_alternating_csec (n : ℕ) {m : ℂ}
    (hm : Complex.cos ((2 * (n : ℂ) + 1) * m) ≠ 0) :
    ∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ j * csec (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m) =
      (-1 : ℂ) ^ n * (2 * (n : ℂ) + 1) * csec (2 * m * (n : ℂ) + m) := by
  let N : ℕ := 2 * n + 1
  let ζ : ℂ := Complex.exp (Real.pi * Complex.I / (2 * (n : ℂ) + 1))
  let T : ℂ := Complex.exp (-2 * Complex.I * m)
  let r : ℕ → ℂ := fun j ↦ -ζ ^ (2 * j)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_cast : (N : ℂ) = 2 * (n : ℂ) + 1 := by dsimp [N]; push_cast; ring
  have hζN : ζ ^ N = -1 := (cpow_neg_one_pow_mul_two_add_one n 0).1
  have hrN : ∀ j : ℕ, (r j) ^ N = -1 := fun j ↦ by
    dsimp [r]
    rw [neg_pow, show (-1 : ℂ) ^ N = -1 from Odd.neg_one_pow ⟨n, rfl⟩,
      ← pow_mul, mul_comm (2 * j) N, pow_mul, hζN, Even.neg_one_pow ⟨j, by ring⟩, mul_one]
  have hTN_eq : T ^ N = Complex.exp (-2 * Complex.I * ((N : ℂ) * m)) := by
    dsimp [T]; rw [← Complex.exp_nat_mul]; ring_nf
  have hcos_rel : Complex.exp ((N : ℂ) * m * Complex.I) * (T ^ N + 1) =
      2 * Complex.cos ((N : ℂ) * m) := by
    rw [hTN_eq, Complex.cos, mul_add, ← Complex.exp_add, mul_one,
      show (N : ℂ) * m * Complex.I + -2 * Complex.I * ((N : ℂ) * m) =
        -((N : ℂ) * m) * Complex.I by ring]
    ring
  have hTN_ne : T ^ N + 1 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hcos_rel
    have hcos0 : Complex.cos ((N : ℂ) * m) = 0 := by linear_combination -hcos_rel / 2
    exact hm (by rwa [← hN_cast])
  have hT_sub_r : ∀ j : ℕ, (T - r j) * ∑ l ∈ Finset.range N, T ^ l * (r j) ^ (2 * n - l) =
      T ^ N + 1 := fun j ↦ by
    have h := geom_sub_sum T (r j) (2 * n)
    rw [show 2 * n + 1 = N from rfl] at h
    rw [h, hrN j, sub_neg_eq_add]
  have hr_ne : ∀ j : ℕ, T - r j ≠ 0 := fun j h0 ↦ by
    have h := hT_sub_r j; rw [h0, zero_mul] at h; exact hTN_ne h.symm
  have hpfe : ∑ j ∈ Finset.range N, (-1 : ℂ) ^ n * (-1 : ℂ) ^ j * ζ ^ j / (T + ζ ^ (2 * j)) =
      (N : ℂ) * T ^ n / (T ^ N + 1) := by
    apply (eq_div_iff hTN_ne).mpr
    rw [Finset.sum_mul]
    have hterm : ∀ j ∈ Finset.range N,
        (-1 : ℂ) ^ n * (-1 : ℂ) ^ j * ζ ^ j / (T + ζ ^ (2 * j)) * (T ^ N + 1) =
          ∑ l ∈ Finset.range N, T ^ l * (-(r j) ^ (3 * n + 1 - l)) := by
      intro j hj
      have hcoef : (-1 : ℂ) ^ n * (-1 : ℂ) ^ j * ζ ^ j = -(r j) ^ (n + 1) :=
        (cpow_neg_one_pow_mul_two_add_one n j).2
      have hTr : T + ζ ^ (2 * j) = T - r j := by dsimp [r]; ring
      rw [hcoef, hTr, ← hT_sub_r j]
      calc -(r j) ^ (n + 1) / (T - r j) *
            ((T - r j) * ∑ l ∈ Finset.range N, T ^ l * (r j) ^ (2 * n - l))
          = -(r j) ^ (n + 1) * ((T - r j) / (T - r j) *
              ∑ l ∈ Finset.range N, T ^ l * (r j) ^ (2 * n - l)) := by ring
        _ = -(r j) ^ (n + 1) * ∑ l ∈ Finset.range N, T ^ l * (r j) ^ (2 * n - l) := by
            rw [div_self (hr_ne j), one_mul]
        _ = ∑ l ∈ Finset.range N, T ^ l * (-(r j) ^ (3 * n + 1 - l)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            have hl_le : l ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
            rw [← show n + 1 + (2 * n - l) = 3 * n + 1 - l by omega, pow_add]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have hinner : ∀ l ∈ Finset.range N,
        ∑ j ∈ Finset.range N, T ^ l * (-(r j) ^ (3 * n + 1 - l)) =
          if l = n then (N : ℂ) * T ^ n else 0 := by
      intro l hl
      rw [← Finset.mul_sum]
      by_cases hln : l = n
      · rw [hln]; simp only [↓reduceIte, show 3 * n + 1 - n = N by dsimp [N]; omega]
        have h1 : ∀ j ∈ Finset.range N, -(r j) ^ N = (1 : ℂ) := fun j _ ↦ by rw [hrN j]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      · simp only [hln, ↓reduceIte]
        set k : ℕ := 3 * n + 1 - l
        have hl_lt : l < N := Finset.mem_range.mp hl
        have hk_gt : n + 1 ≤ k := by dsimp [k]; omega
        have hk_lt : k < 2 * N := by dsimp [k, N]; omega
        have hk_ne : k ≠ N := by dsimp [k, N]; omega
        have hk_ndvd : ¬ N ∣ k := by
          rintro ⟨q, hq⟩
          rcases (by omega : q = 0 ∨ q = 1 ∨ 2 ≤ q) with rfl | rfl | hq2
          · rw [mul_zero] at hq; omega
          · rw [mul_one] at hq; exact hk_ne hq
          · have hmul : 2 * N ≤ q * N := Nat.mul_le_mul_right N hq2
            rw [mul_comm q N] at hmul; omega
        have hsum_r : ∑ j ∈ Finset.range N, -(r j) ^ k =
            -(-1 : ℂ) ^ k * ∑ j ∈ Finset.range N, (ζ ^ (2 * k)) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [r]; rw [neg_pow (ζ ^ (2 * j)), ← pow_mul, ← pow_mul,
            show 2 * j * k = 2 * k * j by ring]; ring
        have hwN : (ζ ^ (2 * k)) ^ N = 1 := by
          rw [← pow_mul, mul_comm (2 * k) N, pow_mul, hζN, pow_mul, neg_one_sq, one_pow]
        have hw1 : ζ ^ (2 * k) ≠ 1 := fun h1 ↦ by
          have hexp : ζ ^ (2 * k) =
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) := by
            dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; rw [hN_cast]; push_cast; ring
          rw [hexp, Complex.exp_eq_one_iff] at h1
          obtain ⟨q, hq⟩ := h1
          have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have hq_eq : (k : ℂ) / (N : ℂ) = (q : ℂ) := mul_left_cancel₀ h2piI (by
            calc 2 * Real.pi * Complex.I * ((k : ℂ) / (N : ℂ))
                = 2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ) := by ring
              _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
              _ = 2 * Real.pi * Complex.I * (q : ℂ) := by ring)
          have hq_int : (k : ℤ) = q * (N : ℤ) := by exact_mod_cast (div_eq_iff hN_ne).mp hq_eq
          exact hk_ndvd (Int.natCast_dvd_natCast.mp ⟨q, by linarith⟩)
        rw [hsum_r, geom_sum_eq hw1 N, hwN, sub_self, zero_div, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    simp [show n ∈ Finset.range N from Finset.mem_range.mpr (by dsimp [N]; omega)]
  have hcsec_j : ∀ j : ℕ, csec (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m) =
      2 * Complex.exp (-Complex.I * m) * ζ ^ j / (T + ζ ^ (2 * j)) := fun j ↦ by
    set θ : ℂ := Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m
    set E : ℂ := Complex.exp (-Complex.I * m) * ζ ^ j
    have hE_ne : E ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero j (Complex.exp_ne_zero _))
    rw [mul_assoc (2 : ℂ)]
    refine csec_eq_of_two_mul_cos_mul hE_ne ?_
    have hE_eq : E = Complex.exp (Real.pi * Complex.I * (j : ℂ) / (2 * (n : ℂ) + 1) -
        Complex.I * m) := by
      dsimp [E, ζ]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
    rw [Complex.cos]
    have h1 : Complex.exp (-θ * Complex.I) * E = T := by
      rw [hE_eq]; dsimp [θ, T]; rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp (θ * Complex.I) * E = ζ ^ (2 * j) := by
      rw [hE_eq]; dsimp [θ, ζ]; rw [← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    change 2 * ((Complex.exp (θ * Complex.I) + Complex.exp (-θ * Complex.I)) / 2) * E =
      T + ζ ^ (2 * j)
    linear_combination h1 + h2
  have hcsec_rhs : csec (2 * m * (n : ℂ) + m) =
      2 * Complex.exp (-Complex.I * m) * T ^ n / (T ^ N + 1) := by
    rw [show 2 * m * (n : ℂ) + m = (N : ℂ) * m by rw [hN_cast]; ring, mul_assoc (2 : ℂ)]
    set E : ℂ := Complex.exp (-Complex.I * m) * T ^ n
    have hE_eq : E = Complex.exp (-((N : ℂ) * m) * Complex.I) := by
      dsimp [E, T]; rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; rw [hN_cast]; ring
    refine csec_eq_of_two_mul_cos_mul (by rw [hE_eq]; exact Complex.exp_ne_zero _) ?_
    rw [hE_eq, Complex.cos, hTN_eq]
    have h1 : Complex.exp (-((N : ℂ) * m) * Complex.I) *
        Complex.exp (-((N : ℂ) * m) * Complex.I) =
        Complex.exp (-2 * Complex.I * ((N : ℂ) * m)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have h2 : Complex.exp ((N : ℂ) * m * Complex.I) *
        Complex.exp (-((N : ℂ) * m) * Complex.I) = 1 := by
      rw [← Complex.exp_add,
        show (N : ℂ) * m * Complex.I + -((N : ℂ) * m) * Complex.I = 0 by ring,
        Complex.exp_zero]
    linear_combination h1 + h2
  have hrewrite : ∑ j ∈ Finset.range N,
      (-1 : ℂ) ^ j * csec (Real.pi * (j : ℂ) / (2 * (n : ℂ) + 1) + m) =
      ((-1 : ℂ) ^ n * (2 * Complex.exp (-Complex.I * m))) *
        ∑ j ∈ Finset.range N, (-1 : ℂ) ^ n * (-1 : ℂ) ^ j * ζ ^ j / (T + ζ ^ (2 * j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcsec_j j]
    have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← pow_add, ← two_mul]; simp
    calc (-1 : ℂ) ^ j * (2 * Complex.exp (-Complex.I * m) * ζ ^ j / (T + ζ ^ (2 * j)))
        = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * ((-1 : ℂ) ^ j * (2 * Complex.exp (-Complex.I * m) *
            ζ ^ j / (T + ζ ^ (2 * j)))) := by rw [hsq, one_mul]
      _ = (-1 : ℂ) ^ n * (2 * Complex.exp (-Complex.I * m)) *
            ((-1 : ℂ) ^ n * (-1 : ℂ) ^ j * ζ ^ j / (T + ζ ^ (2 * j))) := by ring
  rw [show 2 * n + 1 = N from rfl, hrewrite, hpfe, hcsec_rhs, ← hN_cast]; ring

/-! ### Bridges for `Complex.hurwitzLerchCont (-1) s a` -/

private lemma natCast_add_ne_zero_of_re_pos {a : ℂ} (ha : 0 < a.re) (n : ℕ) :
    (n : ℂ) + a ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [add_re, natCast_re, zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma two_cpow_mul_cpow {w : ℂ} (hw : w ≠ 0) (z : ℂ) :
    (2 : ℂ) ^ z * w ^ z = (2 * w) ^ z := by
  have h2w : 2 * w ≠ 0 := mul_ne_zero two_ne_zero hw
  rw [Complex.cpow_def_of_ne_zero two_ne_zero, Complex.cpow_def_of_ne_zero hw,
    Complex.cpow_def_of_ne_zero h2w, ← Complex.exp_add]
  congr 1
  have hlog : Complex.log (2 * w) = Complex.log 2 + Complex.log w := by
    simpa [Complex.ofReal_ofNat, Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)] using
      Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 2) hw
  rw [hlog, add_mul]

private lemma hasDerivAt_one_sub_two_pow (s₀ : ℂ) :
    HasDerivAt (fun s : ℂ ↦ 1 - (2 : ℂ) ^ (1 - s))
      ((2 : ℂ) ^ (1 - s₀) * Complex.log 2) s₀ := by
  have hd := (((hasDerivAt_id' s₀).const_sub 1).const_cpow (Or.inl two_ne_zero))
  refine ((hasDerivAt_const s₀ (1 : ℂ)).sub hd).congr_deriv ?_
  ring

/-- Relating `Complex.hurwitzLerchCont (-1) s a` to the difference of regularized Hurwitz zeta
functions on `Re(s) > -1` for `Re(a) > 0`. -/
theorem hurwitzLerchCont_neg_one_eq_hurwitzZetaReg {a s : ℂ} (ha : 0 < a.re) (hs : -1 < s.re) :
    Complex.hurwitzLerchCont (-1) s a =
      (2 : ℂ) ^ (-s) * (Complex.hurwitzZetaReg s (a / 2) -
        Complex.hurwitzZetaReg s ((a + 1) / 2)) := by
  have ha_ne := natCast_add_ne_zero_of_re_pos ha
  have ha2 : 0 < (a / 2).re := by simp; linarith
  have ha12 : 0 < ((a + 1) / 2).re := by simp; linarith
  let S : Set ℂ := {w : ℂ | -1 < w.re}
  have hS_open : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
  have hf_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ Complex.hurwitzLerchCont (-1) w a) S :=
    (Complex.differentiable_hurwitzLerchCont (Or.inr ⟨by norm_num, by norm_num⟩)
      ha_ne).differentiableOn.analyticOnNhd hS_open
  have hg_an : AnalyticOnNhd ℂ (fun w : ℂ ↦
      (2 : ℂ) ^ (-w) * (Complex.hurwitzZetaReg w (a / 2) -
        Complex.hurwitzZetaReg w ((a + 1) / 2))) S :=
    (((differentiable_id.neg.const_cpow (Or.inl two_ne_zero)).differentiableOn).mul
      ((Complex.differentiableOn_hurwitzZetaReg ha2).sub
        (Complex.differentiableOn_hurwitzZetaReg ha12))).analyticOnNhd hS_open
  have hfreq : (fun w : ℂ ↦ Complex.hurwitzLerchCont (-1) w a) =ᶠ[𝓝 (2 : ℂ)]
      fun w : ℂ ↦ (2 : ℂ) ^ (-w) * (Complex.hurwitzZetaReg w (a / 2) -
        Complex.hurwitzZetaReg w ((a + 1) / 2)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w (hw : 1 < w.re)
    have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hw
    rw [Complex.hurwitzLerchCont_eq_hurwitzLerchZeta_of_one_lt_re
        (by norm_num) (by norm_num) hw ha_ne,
      Complex.hurwitzZetaReg_eq_sub_inv hw1, Complex.hurwitzZetaReg_eq_sub_inv hw1,
      sub_sub_sub_cancel_right]
    have ha2_ne := natCast_add_ne_zero_of_re_pos ha2
    have ha12_ne := natCast_add_ne_zero_of_re_pos ha12
    have hsum_even : HasSum (fun k : ℕ ↦ ((k : ℂ) + a / 2) ^ (-w))
        (Complex.hurwitzZetaCont w (a / 2)) := by
      rw [Complex.hurwitzZetaCont_eq_tsum ha2 hw]
      refine ((summable_hurwitzLerchTerm_of_norm_le_one_of_one_lt_re
        (z := 1) (by norm_num) hw ha2_ne).congr fun k ↦ ?_).hasSum
      rw [one_pow, one_div, Complex.cpow_neg]
    have hsum_odd : HasSum (fun k : ℕ ↦ ((k : ℂ) + (a + 1) / 2) ^ (-w))
        (Complex.hurwitzZetaCont w ((a + 1) / 2)) := by
      rw [Complex.hurwitzZetaCont_eq_tsum ha12 hw]
      refine ((summable_hurwitzLerchTerm_of_norm_le_one_of_one_lt_re
        (z := 1) (by norm_num) hw ha12_ne).congr fun k ↦ ?_).hasSum
      rw [one_pow, one_div, Complex.cpow_neg]
    have hcomb : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n / ((n : ℂ) + a) ^ w)
        ((2 : ℂ) ^ (-w) * Complex.hurwitzZetaCont w (a / 2) +
          -((2 : ℂ) ^ (-w) * Complex.hurwitzZetaCont w ((a + 1) / 2))) := by
      refine HasSum.even_add_odd ?_ ?_
      · refine (hsum_even.mul_left ((2 : ℂ) ^ (-w))).congr_fun fun k ↦ ?_
        rw [two_cpow_mul_cpow (ha2_ne k) (-w), mul_add, mul_div_cancel₀ _ two_ne_zero,
          pow_mul, neg_one_sq, one_pow, one_div, Complex.cpow_neg]; push_cast; rfl
      · refine ((hsum_odd.mul_left ((2 : ℂ) ^ (-w))).neg).congr_fun fun k ↦ ?_
        rw [two_cpow_mul_cpow (ha12_ne k) (-w), mul_add, mul_div_cancel₀ _ two_ne_zero,
          pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, Complex.cpow_neg,
          div_eq_mul_inv, neg_one_mul,
          show (2 : ℂ) * (k : ℂ) + (a + 1) = ((2 * k + 1 : ℕ) : ℂ) + a by push_cast; ring]
    rw [← sub_eq_add_neg, ← mul_sub] at hcomb
    exact (hasSum_hurwitzLerchZeta_of_norm_le_one_of_one_lt_re
      (by norm_num) hw ha_ne).unique hcomb
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an
    (convex_halfSpace_re_gt (-1)).isPreconnected
    (by dsimp [S]; norm_num : (2 : ℂ) ∈ S) hfreq hs

/-- Dirichlet eta / Riemann zeta bridge for `Complex.hurwitzLerchCont (-1) s 1` away from
`s = 1`. -/
theorem hurwitzLerchCont_neg_one_one_eq_riemannZeta {s : ℂ} (hs : s ≠ 1) :
    Complex.hurwitzLerchCont (-1) s 1 = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  let S : Set ℂ := {(1 : ℂ)}ᶜ
  have hS_pre : IsPreconnected S := (isConnected_compl_singleton_of_one_lt_rank
    (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (1 : ℂ)).isPreconnected
  have ha_ne : ∀ n : ℕ, (n : ℂ) + 1 ≠ 0 := natCast_add_ne_zero_of_re_pos zero_lt_one
  have hf_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ Complex.hurwitzLerchCont (-1) w 1) S :=
    (Complex.differentiable_hurwitzLerchCont (Or.inr ⟨by norm_num, by norm_num⟩)
      ha_ne).differentiableOn.analyticOnNhd isOpen_compl_singleton
  have hg_an : AnalyticOnNhd ℂ (fun w : ℂ ↦ (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w) S := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) isOpen_compl_singleton
    exact ((hasDerivAt_one_sub_two_pow w).differentiableAt.mul
      (differentiableAt_riemannZeta (mem_compl_singleton_iff.mp hw))).differentiableWithinAt
  have hfreq : (fun w : ℂ ↦ Complex.hurwitzLerchCont (-1) w 1) =ᶠ[𝓝 (2 : ℂ)]
      fun w : ℂ ↦ (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w (hw : 1 < w.re)
    rw [Complex.hurwitzLerchCont_eq_hurwitzLerchZeta_of_one_lt_re
        (by norm_num) (by norm_num) hw ha_ne,
      hurwitzLerchZeta_neg_one_one_eq_riemannZeta hw]
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an hS_pre
    (mem_compl_singleton_iff.mpr (by norm_num)) hfreq hs

/-- Special value `Complex.hurwitzLerchCont (-1) 1 1 = Real.log 2`. -/
theorem hurwitzLerchCont_neg_one_one_one :
    Complex.hurwitzLerchCont (-1) 1 1 = Real.log 2 := by
  have h1 := Complex.polylogCont_def 1 (-1)
  have h2 := Complex.polylogCont_one (z := -1) (Or.inr ⟨by norm_num, by norm_num⟩)
  rw [h2, show (1 : ℂ) - (-1) = 2 by norm_num, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2), neg_one_mul] at h1
  exact neg_inj.mp h1.symm

/-- Special derivative value at `s = -1`, `a = 1` in terms of the Glaisher–Kinkelin constant. -/
theorem deriv_hurwitzLerchCont_neg_one_neg_one :
    deriv (fun s ↦ Complex.hurwitzLerchCont (-1) s 1) (-1) =
      ((3 * Real.log Real.glaisherKinkelinConstant - 1 / 4 - Real.log 2 / 3 : ℝ) : ℂ) := by
  have hev : (fun s : ℂ ↦ Complex.hurwitzLerchCont (-1) s 1) =ᶠ[𝓝 (-1 : ℂ)]
      fun s : ℂ ↦ (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by norm_num : (-1 : ℂ) ≠ 1)] with s hs
    exact hurwitzLerchCont_neg_one_one_eq_riemannZeta hs
  rw [hev.deriv_eq]
  have hzeta := (differentiableAt_riemannZeta (by norm_num : (-1 : ℂ) ≠ 1)).hasDerivAt
  have hlog2 : Complex.log 2 = (Real.log 2 : ℂ) := by
    rw [← Complex.ofReal_ofNat, Complex.ofReal_log (by norm_num)]
  rw [((hasDerivAt_one_sub_two_pow (-1)).fun_mul hzeta).deriv,
    show (1 - (-1 : ℂ)) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
    show (2 : ℂ) ^ (2 : ℕ) = 4 by norm_num, hlog2,
    show riemannZeta (-1) = (-1 / 12 : ℂ) by
      have hz := riemannZeta_neg_nat_eq_bernoulli 1
      rw [Nat.cast_one, bernoulli_two] at hz; norm_num at hz ⊢; exact hz,
    Complex.deriv_riemannZeta_neg_one_eq_log_glaisher]
  push_cast; ring

/-- Special derivative value at `s = -2`, `a = 1` in terms of Apéry's constant `ζ(3)`. -/
theorem deriv_hurwitzLerchCont_neg_one_neg_two :
    deriv (fun s ↦ Complex.hurwitzLerchCont (-1) s 1) (-2) =
      7 / (4 * (Real.pi : ℂ) ^ 2) * riemannZeta 3 := by
  have hev : (fun s : ℂ ↦ Complex.hurwitzLerchCont (-1) s 1) =ᶠ[𝓝 (-2 : ℂ)]
      fun s : ℂ ↦ (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (by norm_num : (-2 : ℂ) ≠ 1)] with s hs
    exact hurwitzLerchCont_neg_one_one_eq_riemannZeta hs
  rw [hev.deriv_eq]
  have hzeta := (differentiableAt_riemannZeta (by norm_num : (-2 : ℂ) ≠ 1)).hasDerivAt
  rw [((hasDerivAt_one_sub_two_pow (-2)).fun_mul hzeta).deriv,
    show riemannZeta (-2) = 0 by simpa using riemannZeta_neg_two_mul_nat_add_one 0,
    mul_zero, zero_add, show (1 - (-2 : ℂ)) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
    show (2 : ℂ) ^ (3 : ℕ) = 8 by norm_num, Complex.deriv_riemannZeta_neg_two]
  ring

/-- Special derivative value at `s = -1`, `a = 1 / 2` in terms of Catalan's constant. -/
theorem deriv_hurwitzLerchCont_neg_one_half :
    deriv (fun s ↦ Complex.hurwitzLerchCont (-1) s (1 / 2 : ℂ)) (-1) =
      (catalanConstant : ℂ) / (Real.pi : ℂ) := by
  let q : UnitAddCircle := ((1 / 4 : ℝ) : UnitAddCircle)
  have h34 : ((3 / 4 : ℝ) : UnitAddCircle) = -q := by
    dsimp [q]; rw [← AddCircle.coe_neg, QuotientAddGroup.eq_iff_sub_mem]
    exact ⟨(1 : ℤ), by simp only [zsmul_eq_mul, Int.cast_one, mul_one]; norm_num⟩
  have hroot : ∀ s : ℂ, Complex.hurwitzLerchCont (-1) s (1 / 2 : ℂ) =
      (2 : ℂ) ^ (-s) * (2 * HurwitzZeta.hurwitzZetaOdd q s) := fun s ↦ by
    have hr : Complex.hurwitzLerchRoot 2 (-1) s (1 / 2) =
        Complex.hurwitzLerchCont (-1) s (1 / 2 : ℂ) := by
      simpa using Complex.hurwitzLerchRoot_eq_hurwitzLerchCont (M := 2) (z := -1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioc 0 1) s
    rw [← hr, Complex.hurwitzLerchRoot_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, zero_add, pow_zero, one_mul, Nat.cast_one, pow_one, neg_one_mul]
    norm_num; rw [h34, ← sub_eq_add_neg, HurwitzZeta.hurwitzZetaOdd_eq q s]; ring
  have ha_ne : ∀ n : ℕ, (n : ℂ) + (1 / 2 : ℂ) ≠ 0 :=
    natCast_add_ne_zero_of_re_pos (by norm_num)
  have hdiff := Complex.differentiable_hurwitzLerchCont
    (z := -1) (a := (1 / 2 : ℂ)) (Or.inr ⟨by norm_num, by norm_num⟩) ha_ne
  have hd_lhs : HasDerivAt (fun u : ℂ ↦ Complex.hurwitzLerchCont (-1) (1 - u) (1 / 2 : ℂ))
      (-deriv (fun s : ℂ ↦ Complex.hurwitzLerchCont (-1) s (1 / 2 : ℂ)) (-1)) 2 := by
    have hc := (hdiff (1 - (2 : ℂ))).hasDerivAt.comp (2 : ℂ) ((hasDerivAt_id (2 : ℂ)).const_sub 1)
    simpa [Function.comp_def, show (1 : ℂ) - 2 = -1 by norm_num] using hc
  let P : ℂ → ℂ := fun u ↦ (2 : ℂ) ^ (u - 1) *
    (4 * (2 * (Real.pi : ℂ)) ^ (-u) * Complex.Gamma u * HurwitzZeta.sinZeta q u)
  have hev : (fun u : ℂ ↦ Complex.hurwitzLerchCont (-1) (1 - u) (1 / 2 : ℂ)) =ᶠ[𝓝 (2 : ℂ)]
      fun u : ℂ ↦ P u * Complex.sin ((Real.pi : ℂ) * u / 2) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with u (hu : 1 < u.re)
    have hnu : ∀ k : ℕ, u ≠ -(k : ℂ) := fun k h ↦ by
      have hre := congrArg Complex.re h
      simp only [neg_re, natCast_re] at hre; linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [hroot (1 - u), HurwitzZeta.hurwitzZetaOdd_one_sub q hnu]
    dsimp [P]; rw [show -(1 - u) = u - 1 by ring]; ring
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hP_diff : DifferentiableAt ℂ P 2 := by
    have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ (2 : ℂ) ^ (u - 1)) 2 :=
      (((hasDerivAt_id (2 : ℂ)).sub_const 1).const_cpow (Or.inl two_ne_zero)).differentiableAt
    have h2 : DifferentiableAt ℂ (fun u : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (-u)) 2 :=
      (((hasDerivAt_id (2 : ℂ)).neg).const_cpow
        (Or.inl (mul_ne_zero two_ne_zero hpi_ne))).differentiableAt
    have h3 : DifferentiableAt ℂ Complex.Gamma 2 :=
      Complex.differentiableAt_Gamma 2 fun m h ↦ by
        have hre := congrArg Complex.re h; norm_num at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
    exact h1.mul (((((differentiableAt_const 4).mul h2).mul h3).mul
      (HurwitzZeta.differentiableAt_sinZeta q 2)))
  have hsin_deriv : HasDerivAt (fun u : ℂ ↦ Complex.sin ((Real.pi : ℂ) * u / 2))
      (-(Real.pi : ℂ) / 2) 2 := by
    have hlin : HasDerivAt (fun u : ℂ ↦ (Real.pi : ℂ) * u / 2) ((Real.pi : ℂ) / 2) 2 := by
      simpa using ((hasDerivAt_id' (2 : ℂ)).const_mul (Real.pi : ℂ)).div_const 2
    refine hlin.csin.congr_deriv ?_
    rw [show (Real.pi : ℂ) * 2 / 2 = (Real.pi : ℂ) by ring, Complex.cos_pi]; ring
  have hd_rhs : HasDerivAt (fun u : ℂ ↦ P u * Complex.sin ((Real.pi : ℂ) * u / 2))
      (P 2 * (-(Real.pi : ℂ) / 2)) 2 := by
    have hm := hP_diff.hasDerivAt.fun_mul hsin_deriv
    rw [show (Real.pi : ℂ) * 2 / 2 = (Real.pi : ℂ) by ring, Complex.sin_pi, mul_zero, zero_add]
      at hm
    exact hm
  have heq := hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hev)
  have hsin_cat : HurwitzZeta.sinZeta q 2 = (catalanConstant : ℂ) := by
    dsimp [q]; rw [HurwitzZeta.sinZeta_eq, catalanConstant_eq_expZeta]; simp
  have hP2 : P 2 = 2 * (catalanConstant : ℂ) / (Real.pi : ℂ) ^ 2 := by
    dsimp [P]
    rw [show (2 : ℂ) - 1 = 1 by norm_num, Complex.cpow_one,
      show (-(2 : ℂ)) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast,
      show Complex.Gamma 2 = 1 by
        rw [show (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
        norm_num,
      hsin_cat]
    field_simp [hpi_ne]; ring
  rw [hP2] at heq
  have hneg : -deriv (fun s : ℂ ↦ Complex.hurwitzLerchCont (-1) s (1 / 2 : ℂ)) (-1) =
      -(catalanConstant : ℂ) / (Real.pi : ℂ) := by
    rw [heq]; field_simp [hpi_ne]
  linear_combination -hneg

end Papers.arxiv_2306_12565
