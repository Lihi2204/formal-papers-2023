module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15822.ThetaFunction

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Derivative Series, Baernstein Identity, and Chebyshev Expansions for Theta Functions

Formalizes the Chebyshev, Fourier, and Gaussian series representations for `deriv (thetaTilde c)`
and `iteratedDeriv 2 (thetaTilde c)`, Baernstein's hexagonal symmetry derivative identity, and the
Chebyshev `U`-to-`T` polynomial expansions from Section 2.6, Section 5.1, Appendix C, and
Appendix D of Hardin and Tenpas, *Universally Optimal Periodic Configurations in the Plane*
(`arXiv:2307.15822v4`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_15822.deriv_thetaTilde_eq_chebyshevU_tsum`,
  `Papers.arxiv_2307_15822.deriv_thetaTilde_one_eq_tsum`,
  `Papers.arxiv_2307_15822.deriv_thetaTilde_neg_one_eq_tsum`,
  `Papers.arxiv_2307_15822.deriv_thetaTilde_eq_tsum_sin`,
  `Papers.arxiv_2307_15822.iteratedDeriv_two_thetaTilde_eq_tsum_fourier`.
* `Papers.arxiv_2307_15822.deriv_thetaTilde_one_eq_gaussian_sum`,
  `Papers.arxiv_2307_15822.deriv_thetaTilde_neg_one_eq_gaussian_sum`,
  `Papers.arxiv_2307_15822.deriv_thetaTilde_eq_gaussian_sum`,
  `Papers.arxiv_2307_15822.iteratedDeriv_two_thetaTilde_eq_gaussian_sum`.
* `Papers.arxiv_2307_15822.baernstein_deriv_eq`.
* `Papers.arxiv_2307_15822.chebyshevU_even_eq_sum_T`,
  `Papers.arxiv_2307_15822.chebyshevU_odd_eq_sum_T`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.15822v4`):
* Section 2.6 (lines 801–804): `chebyshevU_even_eq_sum_T`, `chebyshevU_odd_eq_sum_T`.
* Section 5.1 (`\eqref{derivative equality}`, line 1476): `baernstein_deriv_eq`.
* Appendices C and D (lines 2116–2180, 2532, 2592, 2615, 2651): `deriv_thetaTilde_*`,
  `iteratedDeriv_two_thetaTilde_*`.

## Formalization Notes

In `main.tex` (`arXiv:2307.15822v4`):
* Line 2129 writes `(-1)^{n+1}` with variable `n` in the series for `\tilde{\theta}'(c; -1)`;
  `deriv_thetaTilde_neg_one_eq_tsum` uses `(-1)^k` for the `(k + 1)`-th summand (`k : ℕ`).
-/

@[expose] public section

namespace Papers.arxiv_2307_15822

open Filter Real Set Topology
open scoped ContDiff

/-! ### 1. Explicit Fourier and Gaussian Derivative Series for `thetaTilde` -/

private lemma summable_nat_succ_pow_mul_exp {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Summable fun k : ℕ ↦
      ((k + 1 : ℕ) : ℝ) ^ m * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) := by
  have hs : Real.sqrt (1 / (2 * Real.pi * c)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hZ : Summable fun n : ℤ ↦ (n : ℝ) ^ m * Real.exp (-Real.pi * (n : ℝ) ^ 2 * c) := by
    refine (Real.summable_pow_mul_exp_neg_sub_sq m 0 hs).congr fun n ↦ ?_
    rw [sub_zero, Real.sq_sqrt (by positivity)]; congr 2; field_simp [Real.pi_ne_zero, hc.ne']
  have hinj : Function.Injective (fun k : ℕ ↦ (k + 1 : ℤ)) := fun a b h ↦ by dsimp only at h; omega
  exact (hZ.comp_injective hinj).congr fun k ↦ by simp only [Function.comp_def]; push_cast; rfl

private lemma summable_gauss_int_pow {c : ℝ} (hc : 0 < c) (x : ℝ) (k : ℕ) :
    Summable fun n : ℤ ↦ (n : ℝ) ^ k * Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c) := by
  have hs : Real.sqrt (c / (2 * Real.pi)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine (Real.summable_pow_mul_exp_neg_sub_sq k (-x) hs).congr fun n ↦ ?_
  rw [sub_neg_eq_add, Real.sq_sqrt (by positivity)]
  congr 2; field_simp [Real.pi_ne_zero, hc.ne']

private lemma summable_gauss_shifted_pow {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (Summable fun n : ℤ ↦ ((n : ℝ) + x) * Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c)) ∧
      Summable fun n : ℤ ↦ ((n : ℝ) + x) ^ 2 * Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c) := by
  have h0 := summable_gauss_int_pow hc x 0
  have h1 := summable_gauss_int_pow hc x 1
  have h2 := summable_gauss_int_pow hc x 2
  refine ⟨(h1.add (h0.mul_left x)).congr fun n ↦ by rw [pow_one, pow_zero, one_mul]; ring, ?_⟩
  exact ((h2.add (h1.mul_left (2 * x))).add (h0.mul_left (x ^ 2))).congr fun n ↦ by
    rw [pow_one, pow_zero, one_mul]; ring

private lemma thetaTilde_cos_eq_one_add_two_tsum {c : ℝ} (hc : 0 < c) (θ : ℝ) :
    thetaTilde c (Real.cos θ) =
      1 + 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) *
        Real.cos (((k + 1 : ℕ) : ℝ) * θ) := by
  rw [show Real.cos θ = Real.cos (2 * Real.pi * (θ / (2 * Real.pi))) by
    rw [mul_div_cancel₀ _ (by positivity)], thetaTilde_cos hc, jacobiTheta3_eq_one_add_two_tsum hc]
  congr 2
  exact tsum_congr fun k ↦ by congr 2; field_simp [Real.pi_ne_zero]

private lemma sin_mul_deriv_thetaTilde_cos {c : ℝ} (hc : 0 < c) (θ : ℝ) :
    Real.sin θ * deriv (thetaTilde c) (Real.cos θ) =
      ∑' k : ℕ, 2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) *
        Real.sin (((k + 1 : ℕ) : ℝ) * θ) := by
  have hLHS : HasDerivAt (fun x ↦ thetaTilde c (Real.cos x))
      (deriv (thetaTilde c) (Real.cos θ) * (-Real.sin θ)) θ :=
    (((contDiff_thetaTilde hc).differentiable (by simp)) (Real.cos θ)).hasDerivAt.comp θ
      (Real.hasDerivAt_cos θ)
  let g : ℕ → ℝ → ℝ := fun k x ↦
    Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) * Real.cos (((k + 1 : ℕ) : ℝ) * x)
  let g' : ℕ → ℝ → ℝ := fun k x ↦
    -((k + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) *
      Real.sin (((k + 1 : ℕ) : ℝ) * x)
  have hg : ∀ k x, HasDerivAt (g k) (g' k x) x := fun k x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ ((k + 1 : ℕ) : ℝ) * y) ((k + 1 : ℕ) : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul ((k + 1 : ℕ) : ℝ)
    have hc_d : HasDerivAt (fun y : ℝ ↦ Real.cos (((k + 1 : ℕ) : ℝ) * y))
        (-Real.sin (((k + 1 : ℕ) : ℝ) * x) * ((k + 1 : ℕ) : ℝ)) x :=
      (Real.hasDerivAt_cos (((k + 1 : ℕ) : ℝ) * x)).comp x hlin
    convert hc_d.const_mul (Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c)) using 1
    ring
  have hg' : ∀ k x, ‖g' k x‖ ≤
      ((k + 1 : ℕ) : ℝ) ^ 1 * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) := fun k x ↦ by
    dsimp only [g']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, pow_one,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hg0 : Summable fun k ↦ g k 0 := (summable_nat_succ_pow_mul_exp hc 0).of_norm_bounded
    fun k ↦ by simp [g, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hRHS := ((hasDerivAt_tsum (summable_nat_succ_pow_mul_exp hc 1) hg hg' hg0 θ).const_mul
    2).const_add 1
  rw [show (fun x ↦ thetaTilde c (Real.cos x)) = fun x ↦ 1 + 2 * ∑' k : ℕ, g k x from
    funext (thetaTilde_cos_eq_one_add_two_tsum hc)] at hLHS
  have hneg : Real.sin θ * deriv (thetaTilde c) (Real.cos θ) = -(2 * ∑' k : ℕ, g' k θ) := by
    linarith [hLHS.unique hRHS]
  rw [hneg, show -(2 * ∑' k : ℕ, g' k θ) = 2 * (-∑' k : ℕ, g' k θ) by ring,
    ← tsum_neg, ← tsum_mul_left]
  exact tsum_congr fun k ↦ by ring

private lemma abs_sin_nat_mul_le (n : ℕ) (θ : ℝ) : |Real.sin (n * θ)| ≤ n * |Real.sin θ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
    calc |Real.sin (↑n * θ) * Real.cos θ + Real.cos (↑n * θ) * Real.sin θ|
        ≤ |Real.sin (↑n * θ)| * |Real.cos θ| + |Real.cos (↑n * θ)| * |Real.sin θ| := by
          simpa only [abs_mul] using
            abs_add_le (Real.sin (↑n * θ) * Real.cos θ) (Real.cos (↑n * θ) * Real.sin θ)
      _ ≤ |Real.sin (↑n * θ)| * 1 + 1 * |Real.sin θ| := by
          gcongr <;> [exact Real.abs_cos_le_one _; exact Real.abs_cos_le_one _]
      _ ≤ (↑n + 1) * |Real.sin θ| := by linarith

private lemma abs_chebyshevU_le_of_mem_Icc (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.U ℝ k).eval t| ≤ (k + 1 : ℝ) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
  · rw [Polynomial.Chebyshev.U_eval_neg_one]
    simp only [Int.cast_negOnePow, Int.cast_natCast, abs_mul, abs_zpow, abs_neg, abs_one,
      one_zpow, one_mul]
    exact le_of_eq (abs_of_pos (by positivity))
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · rw [Polynomial.Chebyshev.U_eval_one, abs_of_pos (by positivity)]; push_cast; rfl
    · have hsin_pos : 0 < Real.sin (Real.arccos t) := by
        rw [Real.sin_arccos]; exact Real.sqrt_pos.mpr (by nlinarith)
      have hU := Polynomial.Chebyshev.U_real_cos (Real.arccos t) k
      rw [Real.cos_arccos ht.1 ht.2] at hU
      have hle : |(Polynomial.Chebyshev.U ℝ k).eval t| * Real.sin (Real.arccos t) ≤
          (k + 1 : ℝ) * Real.sin (Real.arccos t) := by
        rw [← abs_of_pos hsin_pos, ← abs_mul, hU]
        simpa only [Nat.cast_succ, Int.cast_add, Int.cast_natCast, Int.cast_one] using
          abs_sin_nat_mul_le (k + 1) (Real.arccos t)
      exact le_of_mul_le_mul_right hle hsin_pos

/-- Chebyshev second-kind series expansion for `deriv (thetaTilde c)` on `[-1, 1]`. -/
theorem deriv_thetaTilde_eq_chebyshevU_tsum {c : ℝ} (hc : 0 < c) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    deriv (thetaTilde c) t =
      ∑' k : ℕ, 2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) *
        (Polynomial.Chebyshev.U ℝ k).eval t := by
  let term : ℕ → ℝ → ℝ := fun k s ↦
    2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) *
      (Polynomial.Chebyshev.U ℝ k).eval s
  have hIoo : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, deriv (thetaTilde c) s = ∑' k : ℕ, term k s := by
    intro s hs
    have hsin_pos : 0 < Real.sin (Real.arccos s) := by
      rw [Real.sin_arccos]; exact Real.sqrt_pos.mpr (by nlinarith [hs.1, hs.2])
    have hsin_eq := sin_mul_deriv_thetaTilde_cos hc (Real.arccos s)
    rw [Real.cos_arccos hs.1.le hs.2.le] at hsin_eq
    have hterm_eq : (fun k : ℕ ↦ 2 * ((k + 1 : ℕ) : ℝ) *
          Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) *
            Real.sin (((k + 1 : ℕ) : ℝ) * Real.arccos s)) =
        fun k : ℕ ↦ Real.sin (Real.arccos s) * term k s := by
      ext k
      have hU := Polynomial.Chebyshev.U_real_cos (Real.arccos s) k
      rw [Real.cos_arccos hs.1.le hs.2.le] at hU
      have hU' : (Polynomial.Chebyshev.U ℝ k).eval s * Real.sin (Real.arccos s) =
          Real.sin (((k + 1 : ℕ) : ℝ) * Real.arccos s) := by
        rw [hU]; congr 2; push_cast; rfl
      rw [← hU']; ring
    rw [hterm_eq, tsum_mul_left] at hsin_eq
    exact mul_left_cancel₀ hsin_pos.ne' hsin_eq
  have hbound : Summable fun k : ℕ ↦ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 *
      Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) :=
    ((summable_nat_succ_pow_mul_exp hc 2).mul_left 2).congr fun k ↦ by ring
  have hcont_rhs : ContinuousOn (fun s ↦ ∑' k : ℕ, term k s) (Set.Icc (-1) 1) := by
    refine continuousOn_tsum (fun k ↦ by dsimp only [term]; fun_prop) hbound fun k s hs ↦ ?_
    dsimp only [term]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (Real.exp_pos _)]
    calc 2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) *
          |(Polynomial.Chebyshev.U ℝ k).eval s|
        ≤ 2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) *
            ((k + 1 : ℕ) : ℝ) := by
          gcongr; simpa using abs_chebyshevU_le_of_mem_Icc k hs
      _ = 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) := by ring
  exact Set.EqOn.of_subset_closure hIoo
    ((contDiff_thetaTilde hc).continuous_deriv (by simp)).continuousOn hcont_rhs
    Set.Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]) ht

/-- Series formula for `deriv (thetaTilde c) 1` for `0 < c`. -/
theorem deriv_thetaTilde_one_eq_tsum {c : ℝ} (hc : 0 < c) :
    deriv (thetaTilde c) 1 =
      ∑' k : ℕ, 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) := by
  rw [deriv_thetaTilde_eq_chebyshevU_tsum hc ⟨by norm_num, le_rfl⟩]
  exact tsum_congr fun k ↦ by rw [Polynomial.Chebyshev.U_eval_one]; push_cast; ring

/-- Series formula for `deriv (thetaTilde c) (-1)` for `0 < c`. -/
theorem deriv_thetaTilde_neg_one_eq_tsum {c : ℝ} (hc : 0 < c) :
    deriv (thetaTilde c) (-1) =
      ∑' k : ℕ, (-1 : ℝ) ^ k * 2 * ((k + 1 : ℕ) : ℝ) ^ 2 *
        Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) := by
  rw [deriv_thetaTilde_eq_chebyshevU_tsum hc ⟨le_rfl, by norm_num⟩]
  refine tsum_congr fun k ↦ ?_
  rw [Polynomial.Chebyshev.U_eval_neg_one]
  simp only [Int.cast_negOnePow, Int.cast_natCast, zpow_natCast, Nat.cast_add, Nat.cast_one]
  ring

/-- Fourier sine series for `deriv (thetaTilde c) t` on `(-1, 1)` for `0 < c`. -/
theorem deriv_thetaTilde_eq_tsum_sin {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (thetaTilde c) t =
      (∑' k : ℕ, 2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) *
          Real.sin (((k + 1 : ℕ) : ℝ) * Real.arccos t)) /
        Real.sin (Real.arccos t) := by
  have hsin_pos : 0 < Real.sin (Real.arccos t) := by
    rw [Real.sin_arccos]; exact Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
  have hsin := sin_mul_deriv_thetaTilde_cos hc (Real.arccos t)
  rw [Real.cos_arccos ht.1.le ht.2.le] at hsin
  exact eq_div_of_mul_eq hsin_pos.ne' (by rw [mul_comm]; exact hsin)

/-- Fourier series for `iteratedDeriv 2 (thetaTilde c) t` on `(-1, 1)` for `0 < c`. -/
theorem iteratedDeriv_two_thetaTilde_eq_tsum_fourier {c : ℝ} (hc : 0 < c) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    iteratedDeriv 2 (thetaTilde c) t =
      (∑' k : ℕ, 2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) *
           (Real.cot (Real.arccos t) * Real.sin (((k + 1 : ℕ) : ℝ) * Real.arccos t) -
             ((k + 1 : ℕ) : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * Real.arccos t))) /
        Real.sin (Real.arccos t) ^ 2 := by
  set θ : ℝ := Real.arccos t
  have hsin_pos : 0 < Real.sin θ := by
    dsimp only [θ]; rw [Real.sin_arccos]; exact Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
  have hcos_eq : Real.cos θ = t := Real.cos_arccos ht.1.le ht.2.le
  have hd1 : Differentiable ℝ (deriv (thetaTilde c)) :=
    (((contDiff_thetaTilde hc).of_le (by simp : (∞ : ℕ∞ω) ≤ ⊤)).iterate_deriv 1).differentiable
      (by simp)
  have hLHS : HasDerivAt (fun x ↦ Real.sin x * deriv (thetaTilde c) (Real.cos x))
      (Real.cos θ * deriv (thetaTilde c) (Real.cos θ) -
        Real.sin θ ^ 2 * deriv (deriv (thetaTilde c)) (Real.cos θ)) θ := by
    have hcomp : HasDerivAt (fun x ↦ deriv (thetaTilde c) (Real.cos x))
        (deriv (deriv (thetaTilde c)) (Real.cos θ) * (-Real.sin θ)) θ :=
      (hd1 (Real.cos θ)).hasDerivAt.comp θ (Real.hasDerivAt_cos θ)
    convert (Real.hasDerivAt_sin θ).mul hcomp using 1; ring
  let g : ℕ → ℝ → ℝ := fun k x ↦
    2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) *
      Real.sin (((k + 1 : ℕ) : ℝ) * x)
  let g' : ℕ → ℝ → ℝ := fun k x ↦
    2 * ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) *
      Real.cos (((k + 1 : ℕ) : ℝ) * x)
  have hg : ∀ k x, HasDerivAt (g k) (g' k x) x := fun k x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ ((k + 1 : ℕ) : ℝ) * y) ((k + 1 : ℕ) : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul ((k + 1 : ℕ) : ℝ)
    have hs := ((Real.hasDerivAt_sin (((k + 1 : ℕ) : ℝ) * x)).comp x hlin).const_mul
      (2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c))
    exact hs.congr_deriv (by ring)
  have hg' : ∀ k x, ‖g' k x‖ ≤
      2 * (((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c)) := fun k x ↦ by
    dsimp only [g']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
    calc 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) *
          |Real.cos (((k + 1 : ℕ) : ℝ) * x)|
        ≤ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) * 1 := by
          gcongr; exact Real.abs_cos_le_one _
      _ = _ := by ring
  have hg0 : Summable fun k ↦ g k 0 := by
    have h0 : (fun k : ℕ ↦ g k 0) = 0 := funext fun k ↦ by simp [g]
    rw [h0]; exact summable_zero
  have hRHS := hasDerivAt_tsum ((summable_nat_succ_pow_mul_exp hc 2).mul_left 2) hg hg' hg0 θ
  rw [show (fun x ↦ Real.sin x * deriv (thetaTilde c) (Real.cos x)) = fun x ↦ ∑' k : ℕ, g k x from
    funext (sin_mul_deriv_thetaTilde_cos hc)] at hLHS
  have huniq := hLHS.unique hRHS
  rw [hcos_eq] at huniq
  have hsum1 : Summable fun k : ℕ ↦
      Real.cot θ * (2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) *
        Real.sin (((k + 1 : ℕ) : ℝ) * θ)) := by
    refine ((summable_nat_succ_pow_mul_exp hc 1).mul_left (2 * |Real.cot θ|)).of_norm_bounded
      fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
      abs_of_nonneg (Nat.cast_nonneg (k + 1) : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)),
      abs_of_pos (Real.exp_pos _)]
    have hsin1 := Real.abs_sin_le_one (((k + 1 : ℕ) : ℝ) * θ)
    calc |Real.cot θ| * (2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) *
          |Real.sin (((k + 1 : ℕ) : ℝ) * θ)|)
        ≤ |Real.cot θ| * (2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) *
            1) := by gcongr
      _ = 2 * |Real.cot θ| * (((k + 1 : ℕ) : ℝ) ^ 1 *
            Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c)) := by ring
  have hsum2 : Summable fun k : ℕ ↦ g' k θ :=
    ((summable_nat_succ_pow_mul_exp hc 2).mul_left 2).of_norm_bounded fun k ↦ hg' k θ
  have hderiv_t : Real.cos θ * deriv (thetaTilde c) t =
      ∑' k : ℕ, Real.cot θ * (2 * ((k + 1 : ℕ) : ℝ) *
        Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) * Real.sin (((k + 1 : ℕ) : ℝ) * θ)) := by
    rw [deriv_thetaTilde_eq_tsum_sin hc ht, tsum_mul_left, Real.cot_eq_cos_div_sin]; ring
  have hsq : Real.sin θ ^ 2 * iteratedDeriv 2 (thetaTilde c) t =
      ∑' k : ℕ, 2 * ((k + 1 : ℕ) : ℝ) * Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) *
        (Real.cot θ * Real.sin (((k + 1 : ℕ) : ℝ) * θ) -
          ((k + 1 : ℕ) : ℝ) * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    calc Real.sin θ ^ 2 * deriv (deriv (thetaTilde c)) t
        = Real.cos θ * deriv (thetaTilde c) t - ∑' k : ℕ, g' k θ := by
          rw [hcos_eq, ← huniq]; ring
      _ = ∑' k : ℕ, (Real.cot θ * (2 * ((k + 1 : ℕ) : ℝ) *
            Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) *
            Real.sin (((k + 1 : ℕ) : ℝ) * θ)) - g' k θ) := by
          rw [hderiv_t, ← hsum1.tsum_sub hsum2]
      _ = _ := tsum_congr fun k ↦ by ring
  exact eq_div_of_mul_eq (pow_ne_zero 2 hsin_pos.ne') (by rw [mul_comm]; exact hsq)

private lemma sin_two_pi_mul_deriv_thetaTilde_cos_gaussian {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Real.sin (2 * Real.pi * x) * deriv (thetaTilde c) (Real.cos (2 * Real.pi * x)) =
      (c * Real.sqrt c)⁻¹ *
        ∑' n : ℤ, ((n : ℝ) + x) * Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c) := by
  set s : ℝ := Real.sqrt (c / (2 * Real.pi))
  have hs2 : s ^ 2 = c / (2 * Real.pi) := Real.sq_sqrt (by positivity)
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have hc_d : HasDerivAt (fun y : ℝ ↦ Real.cos (2 * Real.pi * y))
      (-Real.sin (2 * Real.pi * x) * (2 * Real.pi)) x :=
    (Real.hasDerivAt_cos (2 * Real.pi * x)).comp x hlin
  have hLHS : HasDerivAt (fun y ↦ thetaTilde c (Real.cos (2 * Real.pi * y)))
      (-2 * Real.pi * Real.sin (2 * Real.pi * x) *
        deriv (thetaTilde c) (Real.cos (2 * Real.pi * x))) x := by
    have h := (((contDiff_thetaTilde hc).differentiable (by simp))
      (Real.cos (2 * Real.pi * x))).hasDerivAt.comp x hc_d
    exact h.congr_deriv (by ring)
  have hgauss := ((Real.hasDerivAt_gaussianLatticeSum (-x) s).comp x
    (hasDerivAt_neg x)).const_mul (Real.sqrt c)⁻¹
  have heq : (fun y ↦ thetaTilde c (Real.cos (2 * Real.pi * y))) =
      fun y ↦ (Real.sqrt c)⁻¹ * Real.gaussianLatticeSum (-y) s := funext fun y ↦ by
    rw [thetaTilde_cos hc y, jacobiTheta3_eq_gaussian_sum hc y]
    congr 1; rw [Real.gaussianLatticeSum_def]
    exact tsum_congr fun n ↦ by
      rw [sub_neg_eq_add, hs2]; congr 1; field_simp [Real.pi_ne_zero, hc.ne']
  rw [heq] at hLHS
  have huniq := hLHS.unique hgauss
  have hsum_eq :
      (∑' n : ℤ, ((n : ℝ) - -x) / s ^ 2 * Real.exp (-((n : ℝ) - -x) ^ 2 / (2 * s ^ 2))) =
        (2 * Real.pi / c) *
          ∑' n : ℤ, ((n : ℝ) + x) * Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [sub_neg_eq_add, hs2, show -((n : ℝ) + x) ^ 2 / (2 * (c / (2 * Real.pi))) =
      -Real.pi * ((n : ℝ) + x) ^ 2 / c by field_simp [Real.pi_ne_zero, hc.ne']]
    field_simp [Real.pi_ne_zero, hc.ne']
  rw [hsum_eq] at huniq
  refine mul_left_cancel₀ (by positivity : (-2 * Real.pi : ℝ) ≠ 0) ?_
  calc -2 * Real.pi * (Real.sin (2 * Real.pi * x) *
        deriv (thetaTilde c) (Real.cos (2 * Real.pi * x)))
      = (Real.sqrt c)⁻¹ * ((2 * Real.pi / c) *
          (∑' n : ℤ, ((n : ℝ) + x) * Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c)) * -1) := by
        linarith
    _ = _ := by field_simp [Real.pi_ne_zero, hc.ne', (Real.sqrt_pos.mpr hc).ne']

private lemma deriv_gaussian_moment_identity {c : ℝ} (hc : 0 < c) (x : ℝ) :
    2 * Real.pi * Real.cos (2 * Real.pi * x) *
        deriv (thetaTilde c) (Real.cos (2 * Real.pi * x)) -
      2 * Real.pi * Real.sin (2 * Real.pi * x) ^ 2 *
        iteratedDeriv 2 (thetaTilde c) (Real.cos (2 * Real.pi * x)) =
      (c * Real.sqrt c)⁻¹ *
        ∑' n : ℤ, (1 - 2 * Real.pi * ((n : ℝ) + x) ^ 2 / c) *
          Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c) := by
  set s : ℝ := Real.sqrt (c / (2 * Real.pi))
  have hs2 : s ^ 2 = c / (2 * Real.pi) := Real.sq_sqrt (by positivity)
  have hd1 : Differentiable ℝ (deriv (thetaTilde c)) :=
    (((contDiff_thetaTilde hc).of_le (by simp : (∞ : ℕ∞ω) ≤ ⊤)).iterate_deriv 1).differentiable
      (by simp)
  have hLHS : HasDerivAt
      (fun y ↦ Real.sin (2 * Real.pi * y) * deriv (thetaTilde c) (Real.cos (2 * Real.pi * y)))
      (2 * Real.pi * Real.cos (2 * Real.pi * x) *
          deriv (thetaTilde c) (Real.cos (2 * Real.pi * x)) -
        2 * Real.pi * Real.sin (2 * Real.pi * x) ^ 2 *
          iteratedDeriv 2 (thetaTilde c) (Real.cos (2 * Real.pi * x))) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    have hsin_d : HasDerivAt (fun y ↦ Real.sin (2 * Real.pi * y))
        (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) x :=
      (Real.hasDerivAt_sin (2 * Real.pi * x)).comp x hlin
    have hcos_d : HasDerivAt (fun y ↦ Real.cos (2 * Real.pi * y))
        (-Real.sin (2 * Real.pi * x) * (2 * Real.pi)) x :=
      (Real.hasDerivAt_cos (2 * Real.pi * x)).comp x hlin
    have ht2 : HasDerivAt (fun y ↦ deriv (thetaTilde c) (Real.cos (2 * Real.pi * y)))
        (iteratedDeriv 2 (thetaTilde c) (Real.cos (2 * Real.pi * x)) *
          (-Real.sin (2 * Real.pi * x) * (2 * Real.pi))) x := by
      have hd := (hd1 (Real.cos (2 * Real.pi * x))).hasDerivAt.comp x hcos_d
      rw [iteratedDeriv_succ', iteratedDeriv_one]
      exact hd
    convert hsin_d.mul ht2 using 1; ring
  have hexp_eq : ∀ y (n : ℤ), -((n : ℝ) - -y) ^ 2 / (2 * s ^ 2) =
      -Real.pi * ((n : ℝ) + y) ^ 2 / c := fun y n ↦ by
    rw [sub_neg_eq_add, hs2]; field_simp [Real.pi_ne_zero, hc.ne']
  let A : ℝ → ℝ := fun y ↦ ∑' n : ℤ, (n : ℝ) * Real.exp (-Real.pi * ((n : ℝ) + y) ^ 2 / c)
  let B : ℝ → ℝ := fun y ↦ ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + y) ^ 2 / c)
  have hA : HasDerivAt A
      (-(2 * Real.pi / c) * ∑' n : ℤ, (n : ℝ) * ((n : ℝ) + x) *
        Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c)) x := by
    have h := (Real.hasDerivAt_tsum_pow_mul_exp_neg_sub_sq 1 (-x) s).comp x (hasDerivAt_neg x)
    have hA_eq : (fun y ↦ ∑' n : ℤ, (n : ℝ) ^ 1 * Real.exp (-((n : ℝ) - -y) ^ 2 / (2 * s ^ 2))) =
        A := funext fun y ↦ tsum_congr fun n ↦ by rw [pow_one, hexp_eq y n]
    rw [Function.comp_def, hA_eq] at h
    have hsum_eq : (∑' n : ℤ, (n : ℝ) ^ 1 * (((n : ℝ) - -x) / s ^ 2 *
          Real.exp (-((n : ℝ) - -x) ^ 2 / (2 * s ^ 2)))) * -1 =
        -(2 * Real.pi / c) * ∑' n : ℤ, (n : ℝ) * ((n : ℝ) + x) *
          Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c) := by
      rw [← tsum_mul_right, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [pow_one, hexp_eq x n, sub_neg_eq_add, hs2]
      field_simp [Real.pi_ne_zero, hc.ne']
    rwa [hsum_eq] at h
  have hB : HasDerivAt B
      (-(2 * Real.pi / c) * ∑' n : ℤ, ((n : ℝ) + x) *
        Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c)) x := by
    have h := (Real.hasDerivAt_tsum_pow_mul_exp_neg_sub_sq 0 (-x) s).comp x (hasDerivAt_neg x)
    have hB_eq : (fun y ↦ ∑' n : ℤ, (n : ℝ) ^ 0 * Real.exp (-((n : ℝ) - -y) ^ 2 / (2 * s ^ 2))) =
        B := funext fun y ↦ tsum_congr fun n ↦ by rw [pow_zero, one_mul, hexp_eq y n]
    rw [Function.comp_def, hB_eq] at h
    have hsum_eq : (∑' n : ℤ, (n : ℝ) ^ 0 * (((n : ℝ) - -x) / s ^ 2 *
          Real.exp (-((n : ℝ) - -x) ^ 2 / (2 * s ^ 2)))) * -1 =
        -(2 * Real.pi / c) * ∑' n : ℤ, ((n : ℝ) + x) *
          Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c) := by
      rw [← tsum_mul_right, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [pow_zero, one_mul, hexp_eq x n, sub_neg_eq_add, hs2]
      field_simp [Real.pi_ne_zero, hc.ne']
    rwa [hsum_eq] at h
  have heq_RHS : (fun y ↦ Real.sin (2 * Real.pi * y) *
        deriv (thetaTilde c) (Real.cos (2 * Real.pi * y))) =
      fun y ↦ (c * Real.sqrt c)⁻¹ * (A y + y * B y) := funext fun y ↦ by
    rw [sin_two_pi_mul_deriv_thetaTilde_cos_gaussian hc y]; congr 1
    have h0 := (summable_gauss_int_pow hc y 0).congr fun n ↦ by rw [pow_zero, one_mul]
    have h1 := (summable_gauss_int_pow hc y 1).congr fun n ↦ by rw [pow_one]
    rw [show y * B y = ∑' n : ℤ, y * Real.exp (-Real.pi * ((n : ℝ) + y) ^ 2 / c) from
      tsum_mul_left.symm, ← h1.tsum_add (h0.mul_left y)]
    exact tsum_congr fun n ↦ by ring
  rw [heq_RHS] at hLHS
  have huniq := hLHS.unique ((hA.add ((hasDerivAt_id x).mul hB)).const_mul (c * Real.sqrt c)⁻¹)
  simp only [id_eq, one_mul] at huniq
  have hs_n1 := (summable_gauss_shifted_pow hc x).1
  have hs_n1' : Summable fun n : ℤ ↦
      (n : ℝ) * ((n : ℝ) + x) * Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c) :=
    ((summable_gauss_int_pow hc x 2).add ((summable_gauss_int_pow hc x 1).mul_left x)).congr
      fun n ↦ by rw [pow_one]; ring
  have hs_exp := (summable_gauss_int_pow hc x 0).congr fun n ↦ by rw [pow_zero, one_mul]
  rw [huniq]; congr 1
  have hmul1 : -(2 * Real.pi / c) * (∑' n : ℤ, (n : ℝ) * ((n : ℝ) + x) *
        Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c)) =
      ∑' n : ℤ, -(2 * Real.pi / c) * ((n : ℝ) * ((n : ℝ) + x) *
        Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c)) := tsum_mul_left.symm
  have hmul2 : x * (-(2 * Real.pi / c) * ∑' n : ℤ, ((n : ℝ) + x) *
        Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c)) =
      ∑' n : ℤ, x * (-(2 * Real.pi / c) * (((n : ℝ) + x) *
        Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c))) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
  have hs1 := hs_n1'.mul_left (-(2 * Real.pi / c))
  have hs2_sum := (hs_n1.mul_left (-(2 * Real.pi / c))).mul_left x
  dsimp only [B]
  rw [hmul1, hmul2, ← hs_exp.tsum_add hs2_sum, ← hs1.tsum_add (hs_exp.add hs2_sum)]
  exact tsum_congr fun n ↦ by ring

/-- Gaussian sum formula for `deriv (thetaTilde c) 1` for `0 < c`. -/
theorem deriv_thetaTilde_one_eq_gaussian_sum {c : ℝ} (hc : 0 < c) :
    deriv (thetaTilde c) 1 =
      (2 * Real.pi * c * Real.sqrt c)⁻¹ *
        ∑' n : ℤ, (1 - 2 * Real.pi * (n : ℝ) ^ 2 / c) *
          Real.exp (-Real.pi * (n : ℝ) ^ 2 / c) := by
  have h := deriv_gaussian_moment_identity hc 0
  simp only [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, zero_pow two_ne_zero, add_zero] at h
  have hmul : deriv (thetaTilde c) 1 * (2 * Real.pi) =
      (c * Real.sqrt c)⁻¹ * ∑' n : ℤ, (1 - 2 * Real.pi * (n : ℝ) ^ 2 / c) *
        Real.exp (-Real.pi * (n : ℝ) ^ 2 / c) := by linarith
  have hdiv := eq_div_of_mul_eq (by positivity : (2 * Real.pi : ℝ) ≠ 0) hmul
  rw [hdiv, div_eq_inv_mul, ← mul_assoc, ← mul_inv]; congr 2; ring

/-- Gaussian sum formula for `deriv (thetaTilde c) (-1)` for `0 < c`. -/
theorem deriv_thetaTilde_neg_one_eq_gaussian_sum {c : ℝ} (hc : 0 < c) :
    deriv (thetaTilde c) (-1) =
      (2 * Real.pi * c * Real.sqrt c)⁻¹ *
        ∑' n : ℤ, (2 * Real.pi * ((n : ℝ) + 1 / 2) ^ 2 / c - 1) *
          Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 / c) := by
  have h := deriv_gaussian_moment_identity hc (1 / 2)
  rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi, Real.sin_pi,
    zero_pow two_ne_zero, mul_zero, zero_mul, sub_zero] at h
  have hpos : deriv (thetaTilde c) (-1) * (2 * Real.pi) =
      (c * Real.sqrt c)⁻¹ * ∑' n : ℤ, (2 * Real.pi * ((n : ℝ) + 1 / 2) ^ 2 / c - 1) *
        Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 / c) := by
    calc deriv (thetaTilde c) (-1) * (2 * Real.pi)
        = -((c * Real.sqrt c)⁻¹ * ∑' n : ℤ, (1 - 2 * Real.pi * ((n : ℝ) + 1 / 2) ^ 2 / c) *
            Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 / c)) := by linarith
      _ = (c * Real.sqrt c)⁻¹ * ∑' n : ℤ, -((1 - 2 * Real.pi * ((n : ℝ) + 1 / 2) ^ 2 / c) *
            Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 / c)) := by rw [← mul_neg, ← tsum_neg]
      _ = _ := by congr 1; exact tsum_congr fun n ↦ by ring
  have hdiv := eq_div_of_mul_eq (by positivity : (2 * Real.pi : ℝ) ≠ 0) hpos
  rw [hdiv, div_eq_inv_mul, ← mul_assoc, ← mul_inv]; congr 2; ring

/-- Gaussian sum formula for `deriv (thetaTilde c) t` on `(-1, 1)` for `0 < c`. -/
theorem deriv_thetaTilde_eq_gaussian_sum {c : ℝ} (hc : 0 < c) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (thetaTilde c) t =
      (c * Real.sqrt c)⁻¹ *
        (∑' n : ℤ, ((n : ℝ) + Real.arccos t / (2 * Real.pi)) *
          Real.exp (-Real.pi * ((n : ℝ) + Real.arccos t / (2 * Real.pi)) ^ 2 / c)) /
        Real.sin (Real.arccos t) := by
  set x : ℝ := Real.arccos t / (2 * Real.pi)
  have hsin_pos : 0 < Real.sin (Real.arccos t) := by
    rw [Real.sin_arccos]; exact Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
  have hsin := sin_two_pi_mul_deriv_thetaTilde_cos_gaussian hc x
  rw [show 2 * Real.pi * x = Real.arccos t by dsimp only [x]; field_simp [Real.pi_ne_zero],
    Real.cos_arccos ht.1.le ht.2.le] at hsin
  exact eq_div_of_mul_eq hsin_pos.ne' (by rw [mul_comm]; exact hsin)

/-- Gaussian sum formula for `iteratedDeriv 2 (thetaTilde c) t` on `(-1, 1)` for `0 < c`. -/
theorem iteratedDeriv_two_thetaTilde_eq_gaussian_sum {c : ℝ} (hc : 0 < c) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    iteratedDeriv 2 (thetaTilde c) t =
      (Real.pi * c * Real.sqrt c)⁻¹ *
        (∑' n : ℤ, (-(1 / 2 : ℝ) + Real.pi * Real.cot (Real.arccos t) *
            ((n : ℝ) + Real.arccos t / (2 * Real.pi)) +
            Real.pi * ((n : ℝ) + Real.arccos t / (2 * Real.pi)) ^ 2 / c) *
          Real.exp (-Real.pi * ((n : ℝ) + Real.arccos t / (2 * Real.pi)) ^ 2 / c)) /
        Real.sin (Real.arccos t) ^ 2 := by
  set x : ℝ := Real.arccos t / (2 * Real.pi)
  have hsin_pos : 0 < Real.sin (Real.arccos t) := by
    rw [Real.sin_arccos]; exact Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])
  have hcos_eq : Real.cos (Real.arccos t) = t := Real.cos_arccos ht.1.le ht.2.le
  have hmom := deriv_gaussian_moment_identity hc x
  rw [show 2 * Real.pi * x = Real.arccos t by dsimp only [x]; field_simp [Real.pi_ne_zero],
    hcos_eq] at hmom
  have hd1 := deriv_thetaTilde_eq_gaussian_sum hc ht
  have hs_n1 := (summable_gauss_shifted_pow hc x).1
  have hs_n2 : Summable fun n : ℤ ↦
      (1 - 2 * Real.pi * ((n : ℝ) + x) ^ 2 / c) *
        Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c) := by
    have h0 := (summable_gauss_int_pow hc x 0).congr fun n ↦ by rw [pow_zero, one_mul]
    exact (h0.sub ((summable_gauss_shifted_pow hc x).2.mul_left (2 * Real.pi / c))).congr fun n ↦ by
      ring
  have hcot_t : t / Real.sin (Real.arccos t) = Real.cot (Real.arccos t) := by
    rw [Real.cot_eq_cos_div_sin, hcos_eq]
  have hterm1 : 2 * Real.pi * t * deriv (thetaTilde c) t =
      (c * Real.sqrt c)⁻¹ *
        ∑' n : ℤ, (2 * Real.pi * Real.cot (Real.arccos t) * ((n : ℝ) + x)) *
          Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c) := by
    have hrhs : (c * Real.sqrt c)⁻¹ *
          ∑' n : ℤ, (2 * Real.pi * Real.cot (Real.arccos t) * ((n : ℝ) + x)) *
            Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c) =
        (c * Real.sqrt c)⁻¹ * (2 * Real.pi * Real.cot (Real.arccos t) *
          ∑' n : ℤ, ((n : ℝ) + x) * Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c)) := by
      congr 1; rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring
    have hd1_mul : 2 * Real.pi * t * deriv (thetaTilde c) t =
        (c * Real.sqrt c)⁻¹ * (2 * Real.pi * Real.cot (Real.arccos t) *
          ∑' n : ℤ, ((n : ℝ) + x) * Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c)) := by
      rw [hd1, ← hcot_t]; ring
    exact hd1_mul.trans hrhs.symm
  have hdiff :
      2 * Real.pi * t * deriv (thetaTilde c) t -
        (c * Real.sqrt c)⁻¹ *
          ∑' n : ℤ, (1 - 2 * Real.pi * ((n : ℝ) + x) ^ 2 / c) *
            Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c) =
        2 * Real.pi * (Real.pi * c * Real.sqrt c)⁻¹ *
          ∑' n : ℤ, (-(1 / 2 : ℝ) + Real.pi * Real.cot (Real.arccos t) * ((n : ℝ) + x) +
              Real.pi * ((n : ℝ) + x) ^ 2 / c) *
            Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c) := by
    have hsum_sub :
        (∑' n : ℤ, (2 * Real.pi * Real.cot (Real.arccos t) * ((n : ℝ) + x)) *
            Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c)) -
          (∑' n : ℤ, (1 - 2 * Real.pi * ((n : ℝ) + x) ^ 2 / c) *
            Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c)) =
        ∑' n : ℤ, (2 * Real.pi * Real.cot (Real.arccos t) * ((n : ℝ) + x) -
            (1 - 2 * Real.pi * ((n : ℝ) + x) ^ 2 / c)) *
          Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c) := by
      rw [← ((hs_n1.mul_left (2 * Real.pi * Real.cot (Real.arccos t))).congr fun n ↦ by
        ring).tsum_sub hs_n2]
      exact tsum_congr fun n ↦ by ring
    rw [hterm1, ← mul_sub, hsum_sub]
    have hpre : (c * Real.sqrt c)⁻¹ = 2 * Real.pi * (Real.pi * c * Real.sqrt c)⁻¹ * (1 / 2) := by
      field_simp [Real.pi_ne_zero, hc.ne', (Real.sqrt_pos.mpr hc).ne']
    rw [hpre, mul_assoc, ← tsum_mul_left]
    congr 1; exact tsum_congr fun n ↦ by ring
  have hcancel : Real.sin (Real.arccos t) ^ 2 * iteratedDeriv 2 (thetaTilde c) t =
      (Real.pi * c * Real.sqrt c)⁻¹ *
        ∑' n : ℤ, (-(1 / 2 : ℝ) + Real.pi * Real.cot (Real.arccos t) * ((n : ℝ) + x) +
            Real.pi * ((n : ℝ) + x) ^ 2 / c) *
          Real.exp (-Real.pi * ((n : ℝ) + x) ^ 2 / c) :=
    mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)
  exact eq_div_of_mul_eq (pow_ne_zero 2 hsin_pos.ne') (by rw [mul_comm]; exact hcancel)

/-! ### 2. Baernstein Derivative Identity for `A_2` Symmetry -/

private noncomputable def a2Gaussian (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑' q : ℤ × ℤ, Real.exp (-a * ((p.1 + (q.1 : ℝ) + (q.2 : ℝ) / 2) ^ 2 +
    (p.2 + Real.sqrt 3 / 2 * (q.2 : ℝ)) ^ 2))

private def a2ParityEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | Sum.inl (m, k) => (m - k, 2 * k)
    | Sum.inr (m, k) => (m - k, 2 * k + 1)
  invFun p :=
    if p.2 % 2 = 0 then Sum.inl (p.1 + p.2 / 2, p.2 / 2)
    else Sum.inr (p.1 + (p.2 - 1) / 2, (p.2 - 1) / 2)
  left_inv
    | Sum.inl (m, k) => by
      dsimp only; split_ifs with h
      · congr 1; rw [Prod.mk.injEq]; omega
      · omega
    | Sum.inr (m, k) => by
      dsimp only; split_ifs with h
      · omega
      · congr 1; rw [Prod.mk.injEq]; omega
  right_inv := fun (u, v) ↦ by
    dsimp only; split_ifs with h <;> (rw [Prod.mk.injEq]; omega)

private lemma a2ParityEquiv_inl (m k : ℤ) :
    a2ParityEquiv (Sum.inl (m, k)) = (m - k, 2 * k) := rfl

private lemma a2ParityEquiv_inr (m k : ℤ) :
    a2ParityEquiv (Sum.inr (m, k)) = (m - k, 2 * k + 1) := rfl

private lemma a2Gaussian_eq_sum_products {a : ℝ} (ha : 0 < a) (p : ℝ × ℝ) :
    a2Gaussian a p =
      (∑' m : ℤ, Real.exp (-a * (p.1 + (m : ℝ)) ^ 2)) *
        (∑' k : ℤ, Real.exp (-(3 * a) * (p.2 / Real.sqrt 3 + (k : ℝ)) ^ 2)) +
      (∑' m : ℤ, Real.exp (-a * (p.1 + 1 / 2 + (m : ℝ)) ^ 2)) *
        (∑' k : ℤ, Real.exp (-(3 * a) * (p.2 / Real.sqrt 3 + 1 / 2 + (k : ℝ)) ^ 2)) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3a : 0 < 3 * a := by positivity
  have hs0_1 := summable_exp_neg_mul_sq ha p.1
  have hs0_2 := summable_exp_neg_mul_sq h3a (p.2 / Real.sqrt 3)
  have hs1_1 := summable_exp_neg_mul_sq ha (p.1 + 1 / 2)
  have hs1_2 := summable_exp_neg_mul_sq h3a (p.2 / Real.sqrt 3 + 1 / 2)
  have hf0_sum := hs0_1.mul_of_nonneg hs0_2
    (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  have hf1_sum := hs1_1.mul_of_nonneg hs1_2
    (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  have hterm_inl : ∀ mk : ℤ × ℤ,
      Real.exp (-a * ((p.1 + ((a2ParityEquiv (Sum.inl mk)).1 : ℝ) +
          ((a2ParityEquiv (Sum.inl mk)).2 : ℝ) / 2) ^ 2 +
        (p.2 + Real.sqrt 3 / 2 * ((a2ParityEquiv (Sum.inl mk)).2 : ℝ)) ^ 2)) =
      Real.exp (-a * (p.1 + (mk.1 : ℝ)) ^ 2) *
        Real.exp (-(3 * a) * (p.2 / Real.sqrt 3 + (mk.2 : ℝ)) ^ 2) := fun ⟨m, k⟩ ↦ by
    rw [a2ParityEquiv_inl, ← Real.exp_add]; congr 1
    push_cast
    have hsq_p : (p.2 + Real.sqrt 3 * (k : ℝ)) ^ 2 =
        3 * (p.2 / Real.sqrt 3 + (k : ℝ)) ^ 2 := by
      have harg : p.2 + Real.sqrt 3 * (k : ℝ) =
          Real.sqrt 3 * (p.2 / Real.sqrt 3 + (k : ℝ)) := by
        rw [mul_add, mul_div_cancel₀ _ hsqrt3_ne]
      rw [harg, mul_pow, hsq3]
    calc -a * ((p.1 + ((m : ℝ) - (k : ℝ)) + 2 * (k : ℝ) / 2) ^ 2 +
          (p.2 + Real.sqrt 3 / 2 * (2 * (k : ℝ))) ^ 2)
        = -a * ((p.1 + (m : ℝ)) ^ 2 + (p.2 + Real.sqrt 3 * (k : ℝ)) ^ 2) := by ring
      _ = -a * (p.1 + (m : ℝ)) ^ 2 + -(3 * a) * (p.2 / Real.sqrt 3 + (k : ℝ)) ^ 2 := by
          rw [hsq_p]; ring
  have hterm_inr : ∀ mk : ℤ × ℤ,
      Real.exp (-a * ((p.1 + ((a2ParityEquiv (Sum.inr mk)).1 : ℝ) +
          ((a2ParityEquiv (Sum.inr mk)).2 : ℝ) / 2) ^ 2 +
        (p.2 + Real.sqrt 3 / 2 * ((a2ParityEquiv (Sum.inr mk)).2 : ℝ)) ^ 2)) =
      Real.exp (-a * (p.1 + 1 / 2 + (mk.1 : ℝ)) ^ 2) *
        Real.exp (-(3 * a) * (p.2 / Real.sqrt 3 + 1 / 2 + (mk.2 : ℝ)) ^ 2) := fun ⟨m, k⟩ ↦ by
    rw [a2ParityEquiv_inr, ← Real.exp_add]; congr 1
    push_cast
    have hsq_p : (p.2 + Real.sqrt 3 * (1 / 2 + (k : ℝ))) ^ 2 =
        3 * (p.2 / Real.sqrt 3 + 1 / 2 + (k : ℝ)) ^ 2 := by
      have harg : p.2 + Real.sqrt 3 * (1 / 2 + (k : ℝ)) =
          Real.sqrt 3 * (p.2 / Real.sqrt 3 + 1 / 2 + (k : ℝ)) := by
        rw [mul_add, mul_add, mul_add, mul_div_cancel₀ _ hsqrt3_ne]; ring
      rw [harg, mul_pow, hsq3]
    calc -a * ((p.1 + ((m : ℝ) - (k : ℝ)) + (2 * (k : ℝ) + 1) / 2) ^ 2 +
          (p.2 + Real.sqrt 3 / 2 * (2 * (k : ℝ) + 1)) ^ 2)
        = -a * ((p.1 + 1 / 2 + (m : ℝ)) ^ 2 +
            (p.2 + Real.sqrt 3 * (1 / 2 + (k : ℝ))) ^ 2) := by ring
      _ = -a * (p.1 + 1 / 2 + (m : ℝ)) ^ 2 +
            -(3 * a) * (p.2 / Real.sqrt 3 + 1 / 2 + (k : ℝ)) ^ 2 := by
          rw [hsq_p]; ring
  let F : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℝ := fun s ↦
    Real.exp (-a * ((p.1 + ((a2ParityEquiv s).1 : ℝ) + ((a2ParityEquiv s).2 : ℝ) / 2) ^ 2 +
      (p.2 + Real.sqrt 3 / 2 * ((a2ParityEquiv s).2 : ℝ)) ^ 2))
  have hsum_inl : Summable (F ∘ Sum.inl) := hf0_sum.congr fun mk ↦ (hterm_inl mk).symm
  have hsum_inr : Summable (F ∘ Sum.inr) := hf1_sum.congr fun mk ↦ (hterm_inr mk).symm
  rw [a2Gaussian, ← a2ParityEquiv.tsum_eq, hsum_inl.tsum_sum hsum_inr,
    tsum_congr hterm_inl, tsum_congr hterm_inr,
    ← tsum_mul_tsum_of_summable_norm hs0_1.norm hs0_2.norm,
    ← tsum_mul_tsum_of_summable_norm hs1_1.norm hs1_2.norm]

private lemma a2Gaussian_eq_theta {a : ℝ} (ha : 0 < a) (p : ℝ × ℝ) :
    a2Gaussian a p =
      (Real.pi / (Real.sqrt 3 * a)) *
        (thetaTilde (Real.pi / a) (Real.cos (2 * Real.pi * p.1)) *
          thetaTilde (Real.pi / (3 * a)) (Real.cos (2 * Real.pi * p.2 / Real.sqrt 3)) +
        thetaTilde (Real.pi / a) (-Real.cos (2 * Real.pi * p.1)) *
          thetaTilde (Real.pi / (3 * a)) (-Real.cos (2 * Real.pi * p.2 / Real.sqrt 3))) := by
  have h3a : 0 < 3 * a := by positivity
  have hc1 : 0 < Real.pi / a := div_pos Real.pi_pos ha
  have hc2 : 0 < Real.pi / (3 * a) := div_pos Real.pi_pos h3a
  have hpre : Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / (3 * a)) =
      Real.pi / (Real.sqrt 3 * a) := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [← Real.sqrt_mul (by positivity)]
    have hmul : Real.pi / a * (Real.pi / (3 * a)) = (Real.pi / (Real.sqrt 3 * a)) ^ 2 := by
      rw [div_pow, mul_pow, hsq3]; ring
    rw [hmul, Real.sqrt_sq (by positivity)]
  have h1 : (∑' m : ℤ, Real.exp (-a * (p.1 + (m : ℝ)) ^ 2)) =
      Real.sqrt (Real.pi / a) * thetaTilde (Real.pi / a) (Real.cos (2 * Real.pi * p.1)) := by
    rw [tsum_exp_neg_mul_sq_eq_jacobiTheta3 ha p.1, thetaTilde_cos hc1]
  have h2 : (∑' k : ℤ, Real.exp (-(3 * a) * (p.2 / Real.sqrt 3 + (k : ℝ)) ^ 2)) =
      Real.sqrt (Real.pi / (3 * a)) *
        thetaTilde (Real.pi / (3 * a)) (Real.cos (2 * Real.pi * p.2 / Real.sqrt 3)) := by
    rw [tsum_exp_neg_mul_sq_eq_jacobiTheta3 h3a (p.2 / Real.sqrt 3),
      ← thetaTilde_cos hc2, mul_div_assoc]
  have h3 : (∑' m : ℤ, Real.exp (-a * (p.1 + 1 / 2 + (m : ℝ)) ^ 2)) =
      Real.sqrt (Real.pi / a) * thetaTilde (Real.pi / a) (-Real.cos (2 * Real.pi * p.1)) := by
    rw [tsum_exp_neg_mul_sq_eq_jacobiTheta3 ha (p.1 + 1 / 2), thetaTilde_neg_cos hc1]
  have h4 : (∑' k : ℤ, Real.exp (-(3 * a) * (p.2 / Real.sqrt 3 + 1 / 2 + (k : ℝ)) ^ 2)) =
      Real.sqrt (Real.pi / (3 * a)) *
        thetaTilde (Real.pi / (3 * a)) (-Real.cos (2 * Real.pi * p.2 / Real.sqrt 3)) := by
    rw [tsum_exp_neg_mul_sq_eq_jacobiTheta3 h3a (p.2 / Real.sqrt 3 + 1 / 2),
      ← thetaTilde_neg_cos hc2, mul_div_assoc]
  rw [a2Gaussian_eq_sum_products ha p, h1, h2, h3, h4, ← hpre]
  ring

private noncomputable def rot2Pi3 (p : ℝ × ℝ) : ℝ × ℝ :=
  (-(1 / 2 : ℝ) * p.1 - Real.sqrt 3 / 2 * p.2, Real.sqrt 3 / 2 * p.1 - (1 / 2 : ℝ) * p.2)

private def a2RotEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun := fun (m, n) ↦ (-m - n - 1, m)
  invFun := fun (u, v) ↦ (v, -u - v - 1)
  left_inv := fun (m, n) ↦ by dsimp only; rw [Prod.mk.injEq]; omega
  right_inv := fun (u, v) ↦ by dsimp only; rw [Prod.mk.injEq]; omega

private lemma a2Gaussian_rot2Pi3_add_one {a : ℝ} (p : ℝ × ℝ) :
    a2Gaussian a (rot2Pi3 p + (1, 0)) = a2Gaussian a p := by
  rw [a2Gaussian, a2Gaussian, ← a2RotEquiv.tsum_eq]
  refine tsum_congr fun ⟨m, n⟩ ↦ ?_
  have he1 : ((a2RotEquiv (m, n)).1 : ℝ) = -(m : ℝ) - (n : ℝ) - 1 := by simp [a2RotEquiv]
  have he2 : ((a2RotEquiv (m, n)).2 : ℝ) = (m : ℝ) := rfl
  dsimp only [rot2Pi3, Prod.fst_add, Prod.snd_add]
  rw [he1, he2]; congr 2
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ring_nf; rw [hsq3]; ring

/-- **Baernstein Derivative Identity**: for `0 < a`,
`θ̃(π / a; -1) θ̃'(π / (3a); 1/2) = θ̃(π / a; 1) θ̃'(π / (3a); -1/2)`. -/
theorem baernstein_deriv_eq {a : ℝ} (ha : 0 < a) :
    thetaTilde (Real.pi / a) (-1) * deriv (thetaTilde (Real.pi / (3 * a))) (1 / 2) =
      thetaTilde (Real.pi / a) 1 * deriv (thetaTilde (Real.pi / (3 * a))) (-1 / 2) := by
  let G : ℝ × ℝ → ℝ := fun p ↦
    thetaTilde (Real.pi / a) (Real.cos (2 * Real.pi * p.1)) *
      thetaTilde (Real.pi / (3 * a)) (Real.cos (2 * Real.pi * p.2 / Real.sqrt 3)) +
    thetaTilde (Real.pi / a) (-Real.cos (2 * Real.pi * p.1)) *
      thetaTilde (Real.pi / (3 * a)) (-Real.cos (2 * Real.pi * p.2 / Real.sqrt 3))
  have hc1 : 0 < Real.pi / a := div_pos Real.pi_pos ha
  have hc2 : 0 < Real.pi / (3 * a) := div_pos Real.pi_pos (by positivity)
  have hG_diff : Differentiable ℝ G := by
    have ht1 := (contDiff_thetaTilde hc1).differentiable (by simp)
    have ht2 := (contDiff_thetaTilde hc2).differentiable (by simp)
    dsimp only [G]; fun_prop
  have hG_symm : ∀ p : ℝ × ℝ, G (rot2Pi3 p + (1, 0)) = G p := fun p ↦ by
    have hF := a2Gaussian_rot2Pi3_add_one (a := a) p
    rw [a2Gaussian_eq_theta ha, a2Gaussian_eq_theta ha] at hF
    exact mul_left_cancel₀ (by positivity : Real.pi / (Real.sqrt 3 * a) ≠ 0) hF
  let p₀ : ℝ × ℝ := (1 / 2, Real.sqrt 3 / 6)
  let L : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ G p₀
  have hL_symm : ∀ v : ℝ × ℝ, L (rot2Pi3 v) = L v := fun v ↦ by
    have hlin : ∀ t : ℝ, rot2Pi3 (p₀ + t • v) + (1, 0) = p₀ + t • rot2Pi3 v := fun t ↦ by
      ext <;> dsimp only [rot2Pi3, p₀, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      · have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num); linarith
      · ring
    have h1 : HasDerivAt (fun t : ℝ ↦ G (p₀ + t • rot2Pi3 v)) (L (rot2Pi3 v)) 0 := by
      have ha_d : HasDerivAt (fun t : ℝ ↦ p₀ + t • rot2Pi3 v) (rot2Pi3 v) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (rot2Pi3 v)).const_add p₀
      exact (by simpa only [zero_smul, add_zero] using (hG_diff p₀).hasFDerivAt :
        HasFDerivAt G L (p₀ + (0 : ℝ) • rot2Pi3 v)).comp_hasDerivAt 0 ha_d
    have h2 : HasDerivAt (fun t : ℝ ↦ G (p₀ + t • v)) (L v) 0 := by
      have ha_d : HasDerivAt (fun t : ℝ ↦ p₀ + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p₀
      exact (by simpa only [zero_smul, add_zero] using (hG_diff p₀).hasFDerivAt :
        HasFDerivAt G L (p₀ + (0 : ℝ) • v)).comp_hasDerivAt 0 ha_d
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp only; rw [← hlin t, hG_symm])).unique h2
  have h10 := hL_symm (1, 0)
  have h01 := hL_symm (0, 1)
  have hdecomp1 : rot2Pi3 (1, 0) = (-(1 / 2 : ℝ)) • (1, 0) + (Real.sqrt 3 / 2) • (0, 1) := by
    ext <;> simp [rot2Pi3]
  have hdecomp2 : rot2Pi3 (0, 1) = (-(Real.sqrt 3 / 2)) • (1, 0) + (-(1 / 2 : ℝ)) • (0, 1) := by
    ext <;> simp [rot2Pi3]
  rw [hdecomp1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h10
  rw [hdecomp2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h01
  have hL01_zero : L (0, 1) = 0 := by
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have h1' : 3 / 2 * L (1, 0) = Real.sqrt 3 / 2 * L (0, 1) := by linarith
    have h3 : Real.sqrt 3 * (3 / 2 * L (1, 0)) = Real.sqrt 3 * (Real.sqrt 3 / 2 * L (0, 1)) :=
      congrArg (Real.sqrt 3 * ·) h1'
    have h4 : 3 / 2 * (Real.sqrt 3 * L (1, 0)) = 3 / 2 * L (0, 1) := by
      calc 3 / 2 * (Real.sqrt 3 * L (1, 0)) = Real.sqrt 3 * (3 / 2 * L (1, 0)) := by ring
        _ = Real.sqrt 3 * (Real.sqrt 3 / 2 * L (0, 1)) := h3
        _ = (Real.sqrt 3 * Real.sqrt 3) / 2 * L (0, 1) := by ring
        _ = 3 / 2 * L (0, 1) := by rw [hsq3]
    linarith
  have hderiv_y : HasDerivAt (fun t : ℝ ↦ G (1 / 2, Real.sqrt 3 / 6 + t)) (L (0, 1)) 0 := by
    have ha_d : HasDerivAt (fun t : ℝ ↦ p₀ + t • (0, 1)) (0, 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (0, 1)).const_add p₀
    have hG0 : HasFDerivAt G L (p₀ + (0 : ℝ) • (0, 1)) := by
      simpa only [zero_smul, add_zero] using (hG_diff p₀).hasFDerivAt
    have hcomp : (fun t : ℝ ↦ G (p₀ + t • (0, 1))) =
        fun t : ℝ ↦ G (1 / 2, Real.sqrt 3 / 6 + t) :=
      funext fun t ↦ congrArg G (by ext <;> simp [p₀])
    rw [← hcomp]
    exact hG0.comp_hasDerivAt 0 ha_d
  have hpi3 : 2 * Real.pi * (Real.sqrt 3 / 6) / Real.sqrt 3 = Real.pi / 3 := by
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']; ring
  have hcos_half : Real.cos (2 * Real.pi * (1 / 2 : ℝ)) = -1 := by
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
  have hG_direct : HasDerivAt (fun t : ℝ ↦ G (1 / 2, Real.sqrt 3 / 6 + t))
      (-Real.pi * (thetaTilde (Real.pi / a) (-1) * deriv (thetaTilde (Real.pi / (3 * a))) (1 / 2) -
        thetaTilde (Real.pi / a) 1 * deriv (thetaTilde (Real.pi / (3 * a))) (-1 / 2))) 0 := by
    have heq_y : (fun t : ℝ ↦ G (1 / 2, Real.sqrt 3 / 6 + t)) = fun t : ℝ ↦
        thetaTilde (Real.pi / a) (-1) *
          thetaTilde (Real.pi / (3 * a))
            (Real.cos (2 * Real.pi * (Real.sqrt 3 / 6 + t) / Real.sqrt 3)) +
        thetaTilde (Real.pi / a) 1 *
          thetaTilde (Real.pi / (3 * a))
            (-Real.cos (2 * Real.pi * (Real.sqrt 3 / 6 + t) / Real.sqrt 3)) :=
      funext fun t ↦ by dsimp only [G]; rw [hcos_half, neg_neg]
    rw [heq_y]
    have hang : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * (Real.sqrt 3 / 6 + t) / Real.sqrt 3)
        (2 * Real.pi / Real.sqrt 3) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add (Real.sqrt 3 / 6)).const_mul
        (2 * Real.pi)).div_const (Real.sqrt 3)
    have hcos_d : HasDerivAt
        (fun t : ℝ ↦ Real.cos (2 * Real.pi * (Real.sqrt 3 / 6 + t) / Real.sqrt 3))
        (-Real.sin (Real.pi / 3) * (2 * Real.pi / Real.sqrt 3)) 0 := by
      have h := (Real.hasDerivAt_cos (2 * Real.pi * (Real.sqrt 3 / 6 + 0) / Real.sqrt 3)).comp
        0 hang
      simpa only [Function.comp_def, add_zero, hpi3] using h
    have ht_pos : HasDerivAt
        (fun t : ℝ ↦ thetaTilde (Real.pi / (3 * a))
          (Real.cos (2 * Real.pi * (Real.sqrt 3 / 6 + t) / Real.sqrt 3)))
        (deriv (thetaTilde (Real.pi / (3 * a))) (1 / 2) *
          (-Real.sin (Real.pi / 3) * (2 * Real.pi / Real.sqrt 3))) 0 :=
      ((((contDiff_thetaTilde hc2).differentiable (by simp)) (1 / 2)).hasDerivAt).comp_of_eq 0
        hcos_d (by rw [add_zero, hpi3, Real.cos_pi_div_three])
    have ht_neg : HasDerivAt
        (fun t : ℝ ↦ thetaTilde (Real.pi / (3 * a))
          (-Real.cos (2 * Real.pi * (Real.sqrt 3 / 6 + t) / Real.sqrt 3)))
        (deriv (thetaTilde (Real.pi / (3 * a))) (-1 / 2) *
          (Real.sin (Real.pi / 3) * (2 * Real.pi / Real.sqrt 3))) 0 := by
      have h :=
        ((((contDiff_thetaTilde hc2).differentiable (by simp)) (-1 / 2)).hasDerivAt).comp_of_eq
          0 hcos_d.fun_neg (by rw [add_zero, hpi3, Real.cos_pi_div_three]; ring)
      exact h.congr_deriv (by ring)
    convert (ht_pos.const_mul (thetaTilde (Real.pi / a) (-1))).add
      (ht_neg.const_mul (thetaTilde (Real.pi / a) 1)) using 1
    rw [Real.sin_pi_div_three]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']; ring
  have huniq := hderiv_y.unique hG_direct
  rw [hL01_zero] at huniq
  linarith [mul_left_cancel₀ (by positivity : Real.pi ≠ 0) (by linarith :
    Real.pi * (thetaTilde (Real.pi / a) (-1) * deriv (thetaTilde (Real.pi / (3 * a))) (1 / 2) -
      thetaTilde (Real.pi / a) 1 * deriv (thetaTilde (Real.pi / (3 * a))) (-1 / 2)) =
      Real.pi * 0)]

/-! ### 3. Chebyshev Polynomial Expansion Identities -/

/-- Even-index Chebyshev `U`-to-`T` expansion: `U_{2ℓ} = 1 + 2 ∑_{j=1}^ℓ T_{2j}` in `R[X]`. -/
theorem chebyshevU_even_eq_sum_T (R : Type*) [CommRing R] (ℓ : ℕ) :
    Polynomial.Chebyshev.U R (2 * ℓ) =
      1 + 2 * ∑ j ∈ Finset.Icc 1 ℓ, Polynomial.Chebyshev.T R (2 * j) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hrec := Polynomial.Chebyshev.U_eq_two_mul_T_add_U R (2 * (ℓ : ℤ))
    have hcast : (2 * ((ℓ + 1 : ℕ) : ℤ)) = 2 * (ℓ : ℤ) + 2 := by push_cast; ring
    have hsum : (∑ j ∈ Finset.Icc 1 (ℓ + 1), Polynomial.Chebyshev.T R (2 * j)) =
        (∑ j ∈ Finset.Icc 1 ℓ, Polynomial.Chebyshev.T R (2 * j)) +
          Polynomial.Chebyshev.T R (2 * (ℓ : ℤ) + 2) := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ ℓ + 1), hcast]
    rw [hcast, hrec, ih, hsum]; ring

/-- Odd-index Chebyshev `U`-to-`T` expansion: `U_{2ℓ+1} = 2 ∑_{j=0}^ℓ T_{2j+1}` in `R[X]`. -/
theorem chebyshevU_odd_eq_sum_T (R : Type*) [CommRing R] (ℓ : ℕ) :
    Polynomial.Chebyshev.U R (2 * ℓ + 1) =
      2 * ∑ j ∈ Finset.range (ℓ + 1), Polynomial.Chebyshev.T R (2 * j + 1) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hrec := Polynomial.Chebyshev.U_eq_two_mul_T_add_U R (2 * (ℓ : ℤ) + 1)
    have hcast : (2 * ((ℓ + 1 : ℕ) : ℤ) + 1) = (2 * (ℓ : ℤ) + 1) + 2 := by push_cast; ring
    have hsum : (∑ j ∈ Finset.range (ℓ + 1 + 1), Polynomial.Chebyshev.T R (2 * j + 1)) =
        (∑ j ∈ Finset.range (ℓ + 1), Polynomial.Chebyshev.T R (2 * j + 1)) +
          Polynomial.Chebyshev.T R (2 * (ℓ : ℤ) + 1 + 2) := by
      rw [Finset.sum_range_succ, hcast]
    rw [hcast, hrec, ih, hsum]; ring

end Papers.arxiv_2307_15822
