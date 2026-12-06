module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Faulhuber, Stefan Steinerberger,
   "Maximal Polarization for Periodic Configurations on the Real Line", arXiv:2305.01532,
   https://arxiv.org/abs/2305.01532v2, DOI: https://doi.org/10.1093/imrn/rnae003. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01532.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2305_01532.PartOneFourier
import Papers.arxiv_2305_01532.PartTwoTrigPoincare

/-!
# Perturbative Fourier Decomposition and Tail Bounds (`arXiv:2305.01532`)

Perturbative Fourier decomposition, Discrete Fourier Transform linearization, and uniform
truncation/intermediate/tail bounds for Part 2 (Sections 5.5, 5.7, 5.8, and the $L^\infty$ bounds
of Section 5.9) of Faulhuber and Steinerberger (*Maximal polarization for periodic configurations
on the real line*, IMRN 2024, `arXiv:2305.01532v2`), proved under standard Lean axioms:

1. **Perturbative Fourier decomposition**: for configurations $x_j = j / n - \varepsilon_j$, the
   periodic theta sum decomposes into multiples of $n$ (`pertTermA`), low frequencies
   $1 \le |k| \le (n - 1) / 2$ (`pertTrigG1`), intermediate frequencies
   $(n - 1) / 2 < |k| \le n - 1$ (`pertTrigG2`), and non-multiple high frequencies $|k| \ge n + 1$
   (`pertTailH`), together with the three-mode main contribution `pertTermB`.
2. **Multiple-of-`n` and DFT Taylor approximations**: quadratic remainder bounds for `pertTermB`
   (`abs_pertTermB_sub_le`), `pertTermA` (`abs_pertTermA_sub_equispaced_le`), and the Discrete
   Fourier Transform linearization (`dftPert`, `norm_pertCoeff_sub_dftPert_le`).
3. **Uniform $L^\infty$ bounds on `pertTrigG2` and `pertTailH`**: `abs_pertTrigG2_le` and
   `abs_pertTailH_le`.

## Main declarations

* `Papers.arxiv_2305_01532.pertCoeff`, `Papers.arxiv_2305_01532.pertTermB`,
  `Papers.arxiv_2305_01532.abs_pertTermB_sub_le`.
* `Papers.arxiv_2305_01532.pertTermA`, `Papers.arxiv_2305_01532.pertTrigG1`,
  `Papers.arxiv_2305_01532.pertTrigG2`, `Papers.arxiv_2305_01532.pertTailH`,
  `Papers.arxiv_2305_01532.perturbedThetaSum_eq_add_four`,
  `Papers.arxiv_2305_01532.coe_pertTrigG1_eq_sum`,
  `Papers.arxiv_2305_01532.coe_pertTrigG2_eq_sum`,
  `Papers.arxiv_2305_01532.coe_pertTrigG1_add_pertTrigG2_eq_sum`,
  `Papers.arxiv_2305_01532.abs_pertTermA_sub_equispaced_le`.
* `Papers.arxiv_2305_01532.dftPert`, `Papers.arxiv_2305_01532.norm_pertCoeff_le_of_not_dvd`,
  `Papers.arxiv_2305_01532.norm_pertCoeff_sub_dftPert_le`.
* `Papers.arxiv_2305_01532.abs_pertTrigG2_le`, `Papers.arxiv_2305_01532.abs_pertTailH_le`.

## Source correspondence

* `polarization_final_arxiv.tex`:
  * Section 5.5 (`polarization_final_arxiv.tex:621-648`) and Section 5.7
    (`polarization_final_arxiv.tex:783-833`): `pertCoeff`, `pertTermB`, `abs_pertTermB_sub_le`,
    `pertTermA`, `pertTrigG1`, `pertTrigG2`, `pertTailH`, `perturbedThetaSum_eq_add_four`,
    `abs_pertTermA_sub_equispaced_le`.
  * Section 5.8 (`polarization_final_arxiv.tex:846-850`): `dftPert`,
    `norm_pertCoeff_sub_dftPert_le`.
  * Section 5.9 (`polarization_final_arxiv.tex:895-914`): `abs_pertTrigG2_le`,
    `abs_pertTailH_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_01532

open Complex MeasureTheory Real

/-! ### Elementary Exponential, Trigonometric, and Root-of-Unity Bounds -/

private lemma abs_cos_sub_one_le (t : ℝ) : |Real.cos t - 1| ≤ t ^ 2 / 2 := by
  have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (t / 2)
    have h2 := Real.cos_sq_add_sin_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h1
    linarith
  have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  rw [hcos, show 1 - 2 * Real.sin (t / 2) ^ 2 - 1 = -(2 * Real.sin (t / 2) ^ 2) by ring,
    abs_neg, abs_of_nonneg (by positivity)]
  linarith

private lemma abs_sin_sub_le_of_pos {t : ℝ} (ht : 0 < t) : |Real.sin t - t| ≤ t ^ 2 / 2 := by
  have hle : Real.sin t ≤ t := Real.sin_le ht.le
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  by_cases ht3 : t ≤ 3
  · have hgt : t - t ^ 3 / 6 < Real.sin t := Real.sin_gt_sub_cube ht
    have hdiff : 0 ≤ t ^ 2 / 2 - t ^ 3 / 6 := by
      have : t ^ 2 / 2 - t ^ 3 / 6 = t ^ 2 * (3 - t) / 6 := by ring
      rw [this]
      exact div_nonneg (mul_nonneg (sq_nonneg t) (by linarith)) (by positivity)
    linarith
  · push Not at ht3
    have hge : -1 ≤ Real.sin t := Real.neg_one_le_sin t
    nlinarith [sq_nonneg (t - 3)]

private lemma abs_sin_sub_le (t : ℝ) : |Real.sin t - t| ≤ t ^ 2 / 2 := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hpos : 0 < -t := neg_pos.mpr ht
    have h := abs_sin_sub_le_of_pos hpos
    rw [Real.sin_neg, show -Real.sin t - -t = -(Real.sin t - t) by ring, abs_neg, neg_sq] at h
    exact h
  · simp
  · exact abs_sin_sub_le_of_pos ht

private lemma norm_cexp_I_mul_sub_one_le (t : ℝ) :
    ‖Complex.exp (Complex.I * t) - 1‖ ≤ |t| := by
  have hexp1 : Complex.exp (Complex.I * (t / 2 : ℝ)) =
      (Real.cos (t / 2) : ℂ) + (Real.sin (t / 2) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp
  have hexp2 : Complex.exp (-(Complex.I * (t / 2 : ℝ))) =
      (Real.cos (t / 2) : ℂ) - (Real.sin (t / 2) : ℂ) * Complex.I := by
    have harg : -(Complex.I * (t / 2 : ℝ)) = ((-(t / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp [sub_eq_add_neg]
  have hfac : Complex.exp (Complex.I * t) - 1 =
      Complex.exp (Complex.I * (t / 2 : ℝ)) *
        (Complex.exp (Complex.I * (t / 2 : ℝ)) - Complex.exp (-(Complex.I * (t / 2 : ℝ)))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : Complex.I * (t / 2 : ℝ) + Complex.I * (t / 2 : ℝ) = Complex.I * t := by
      push_cast; ring
    have h2 : Complex.I * (t / 2 : ℝ) + -(Complex.I * (t / 2 : ℝ)) = 0 := by ring
    rw [h1, h2, Complex.exp_zero]
  rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, hexp1, hexp2,
    show ((Real.cos (t / 2) : ℂ) + (Real.sin (t / 2) : ℂ) * Complex.I) -
        ((Real.cos (t / 2) : ℂ) - (Real.sin (t / 2) : ℂ) * Complex.I) =
      (2 : ℂ) * (Real.sin (t / 2) : ℂ) * Complex.I by ring,
    norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs]
  have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)] at hsin
  linarith

private lemma norm_cexp_I_mul_sub_one_sub_le (t : ℝ) :
    ‖Complex.exp (Complex.I * t) - 1 - Complex.I * t‖ ≤ t ^ 2 := by
  have heq : Complex.exp (Complex.I * t) - 1 - Complex.I * t =
      ((Real.cos t - 1 : ℝ) : ℂ) + ((Real.sin t - t : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (t : ℂ), Complex.exp_mul_I]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [abs_cos_sub_one_le t, abs_sin_sub_le t]

private lemma sum_cexp_roots_of_unity {n : ℕ} (hn : 0 < n) (k : ℤ) :
    ∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * k * ((j : ℝ) / n)) =
      if (n : ℤ) ∣ k then (n : ℂ) else 0 := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  split_ifs with hdvd
  · obtain ⟨m, rfl⟩ := hdvd
    have hterm : ∀ j : Fin n,
        Complex.exp (-2 * Real.pi * Complex.I * (((n : ℤ) * m : ℤ) : ℂ) * ((j : ℝ) / n)) = 1 := by
      intro j
      have harg : -2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) * m : ℤ) : ℂ) * ((j : ℝ) / n) =
          ((-(m * (j : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hn_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
    simp
  · let ω : ℂ := Complex.exp (-2 * Real.pi * Complex.I * k / n)
    have hpow : ∀ j : ℕ,
        ω ^ j = Complex.exp (-2 * Real.pi * Complex.I * k * ((j : ℝ) / n)) := by
      intro j
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hωn : ω ^ n = 1 := by
      rw [hpow n]
      have hnn : (((n : ℝ) : ℂ) / (n : ℂ)) = 1 := by simpa using div_self hn_ne
      rw [hnn, mul_one]
      have harg : -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) =
          ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hω1 : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmul : (-k : ℂ) * (2 * Real.pi * Complex.I) =
          (((n : ℤ) * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hm' := (div_eq_iff hn_ne).mp hm
        push_cast
        linear_combination hm'
      have hcast : (-k : ℂ) = (((n : ℤ) * m : ℤ) : ℂ) := mul_right_cancel₀ h2pi_ne hmul
      have hint : -k = (n : ℤ) * m := by exact_mod_cast hcast
      exact hdvd ⟨-m, by linarith⟩
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ ↦ Complex.exp (-2 * Real.pi * Complex.I * k * ((i : ℝ) / n)))]
    simp_rw [← hpow]
    have hgeom := geom_sum_mul ω n
    rw [hωn, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω1)

private lemma summable_exp_neg_pi_mul_sq {α : ℝ} (hα : 0 < α) :
    Summable fun k : ℤ ↦ Real.exp (-Real.pi * α * (k : ℝ) ^ 2) := by
  have h := Real.summable_periodicGaussian hα 0
  refine h.congr fun k ↦ ?_
  congr 1; ring

/-! ### Perturbative Fourier Decomposition -/

/-- Perturbed exponential sum coefficient
$\sum_{j=0}^{n-1} e^{2 \pi i k \varepsilon_j} e^{-2 \pi i k j / n}$ at integer frequency `k`. -/
def pertCoeff (n : ℕ) (ε : Fin n → ℝ) (k : ℤ) : ℂ :=
  ∑ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * k * ε j) *
    Complex.exp (-2 * Real.pi * Complex.I * k * ((j : ℝ) / n))

/-- Definitional unfolding of `pertCoeff`. -/
theorem pertCoeff_def (n : ℕ) (ε : Fin n → ℝ) (k : ℤ) :
    pertCoeff n ε k =
      ∑ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * k * ε j) *
        Complex.exp (-2 * Real.pi * Complex.I * k * ((j : ℝ) / n)) := by rfl

private lemma pertCoeff_zero_freq (n : ℕ) (ε : Fin n → ℝ) :
    pertCoeff n ε 0 = (n : ℂ) := by
  simp [pertCoeff_def]

private lemma pertCoeff_neg (n : ℕ) (ε : Fin n → ℝ) (k : ℤ) :
    pertCoeff n ε (-k) = starRingEnd ℂ (pertCoeff n ε k) := by
  rw [pertCoeff_def, pertCoeff_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, ← Complex.exp_conj, ← Complex.exp_conj]
  congr 1
  · simp [map_ofNat]
  · simp [map_ofNat]

private lemma pertCoeff_mul_nat {n : ℕ} (hn : 0 < n) (ε : Fin n → ℝ) (m : ℤ) :
    pertCoeff n ε ((n : ℤ) * m) =
      ∑ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) * m : ℤ) * ε j) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [pertCoeff_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have harg : -2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) * m : ℤ) : ℂ) * ((j : ℝ) / n) =
      ((-(m * (j : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hn_ne]
  rw [harg, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma norm_pertCoeff_mul_nat_sub_le {n : ℕ} (hn : 0 < n) {ε : Fin n → ℝ}
    (hsum : ∑ j : Fin n, ε j = 0) (m : ℤ) :
    ‖pertCoeff n ε ((n : ℤ) * m) - (n : ℂ)‖ ≤
      4 * Real.pi ^ 2 * ((n : ℝ) * (m : ℝ)) ^ 2 * ∑ j : Fin n, ε j ^ 2 := by
  rw [pertCoeff_mul_nat hn ε m]
  have hlin : (∑ j : Fin n, (2 * Real.pi * Complex.I * (((n : ℤ) * m : ℤ) : ℂ) * (ε j : ℂ))) =
      0 := by
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, hsum, Complex.ofReal_zero, mul_zero]
  have hrew : (∑ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) * m : ℤ) * ε j)) -
        (n : ℂ) =
      ∑ j : Fin n, (Complex.exp (Complex.I * (2 * Real.pi * ((n : ℝ) * (m : ℝ)) * ε j : ℝ)) - 1 -
        Complex.I * (2 * Real.pi * ((n : ℝ) * (m : ℝ)) * ε j : ℝ)) := by
    have hsub :
        ∑ j : Fin n, (Complex.exp (Complex.I * (2 * Real.pi * ((n : ℝ) * (m : ℝ)) * ε j : ℝ)) - 1 -
          Complex.I * (2 * Real.pi * ((n : ℝ) * (m : ℝ)) * ε j : ℝ)) =
        (∑ j : Fin n, Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) * m : ℤ) * ε j)) -
          (∑ _j : Fin n, (1 : ℂ)) -
          ∑ j : Fin n, (2 * Real.pi * Complex.I * (((n : ℤ) * m : ℤ) : ℂ) * (ε j : ℂ)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) * m : ℤ) * ε j) =
          Complex.exp (Complex.I * (2 * Real.pi * ((n : ℝ) * (m : ℝ)) * ε j : ℝ)) := by
        congr 1; push_cast; ring
      rw [hexp]; push_cast; ring
    have hn_sum : (n : ℂ) = ∑ _j : Fin n, (1 : ℂ) := by simp
    rw [hsub, ← hn_sum, hlin, sub_zero]
  rw [hrew]
  refine (norm_sum_le _ _).trans ?_
  have hle : ∀ j : Fin n,
      ‖Complex.exp (Complex.I * (2 * Real.pi * ((n : ℝ) * (m : ℝ)) * ε j : ℝ)) - 1 -
          Complex.I * (2 * Real.pi * ((n : ℝ) * (m : ℝ)) * ε j : ℝ)‖ ≤
        4 * Real.pi ^ 2 * ((n : ℝ) * (m : ℝ)) ^ 2 * ε j ^ 2 := by
    intro j
    refine (norm_cexp_I_mul_sub_one_sub_le _).trans_eq ?_
    ring
  exact (Finset.sum_le_sum fun j _ ↦ hle j).trans_eq (Finset.mul_sum _ _ _).symm

private lemma cexp_gauss_eq_ofReal (α : ℝ) (k : ℤ) :
    Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) =
      ((Real.exp (-Real.pi * α * (k : ℝ) ^ 2) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]
  congr 1; push_cast; ring

private lemma fourier_term_conj (α : ℝ) {n : ℕ} (ε : Fin n → ℝ) (k : ℤ) (x : ℝ) :
    starRingEnd ℂ (Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k *
        Complex.exp (2 * Real.pi * Complex.I * k * x)) =
      Complex.exp (-Real.pi * α * ((-k : ℤ) : ℂ) ^ 2) * pertCoeff n ε (-k) *
        Complex.exp (2 * Real.pi * Complex.I * (-k : ℤ) * x) := by
  rw [map_mul, map_mul, cexp_gauss_eq_ofReal α k, cexp_gauss_eq_ofReal α (-k),
    Complex.conj_ofReal, ← pertCoeff_neg, ← Complex.exp_conj]
  congr 2
  · congr 1
    rw [Int.cast_neg, neg_sq]
  · simp [map_ofNat]

private lemma coe_re_sum_symm_eq {S : Finset ℤ} (hS : ∀ k : ℤ, k ∈ S ↔ -k ∈ S)
    (α : ℝ) {n : ℕ} (ε : Fin n → ℝ) (x : ℝ) :
    (((∑ k ∈ S, Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k *
        Complex.exp (2 * Real.pi * Complex.I * k * x)).re : ℝ) : ℂ) =
      ∑ k ∈ S, Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k *
        Complex.exp (2 * Real.pi * Complex.I * k * x) := by
  set Z : ℂ := ∑ k ∈ S, Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k *
      Complex.exp (2 * Real.pi * Complex.I * k * x)
  have hconj : starRingEnd ℂ Z = Z := by
    dsimp only [Z]
    rw [map_sum]
    simp_rw [fourier_term_conj]
    exact Finset.sum_equiv (Equiv.neg ℤ) (fun k ↦ by simpa using hS k) (fun _ _ ↦ rfl)
  have him : Z.im = 0 := Complex.conj_eq_iff_im.mp hconj
  exact Complex.ext rfl him.symm

/-- Three-mode main contribution $B(x)$ summing frequencies $k \in \{-n, 0, n\}$. -/
def pertTermB (α : ℝ) {n : ℕ} (ε : Fin n → ℝ) (x : ℝ) : ℝ :=
  (∑ k ∈ ({-(n : ℤ), 0, (n : ℤ)} : Finset ℤ),
    Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k *
      Complex.exp (2 * Real.pi * Complex.I * k * x)).re

/-- Definitional unfolding of `pertTermB`. -/
theorem pertTermB_def (α : ℝ) {n : ℕ} (ε : Fin n → ℝ) (x : ℝ) :
    pertTermB α ε x =
      (∑ k ∈ ({-(n : ℤ), 0, (n : ℤ)} : Finset ℤ),
        Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k *
          Complex.exp (2 * Real.pi * Complex.I * k * x)).re := by rfl

/-- Quadratic Taylor approximation of the three-mode sum `pertTermB` around the equispaced leading
term $n + 2 n e^{-\pi \alpha n^2} \cos(2 \pi n x)$ when $\sum_j \varepsilon_j = 0$. -/
theorem abs_pertTermB_sub_le (α : ℝ) {n : ℕ} (hn : 0 < n) {ε : Fin n → ℝ}
    (hsum : ∑ j : Fin n, ε j = 0) (x : ℝ) :
    |pertTermB α ε x -
        ((n : ℝ) + 2 * (n : ℝ) * Real.exp (-Real.pi * α * (n : ℝ) ^ 2) *
          Real.cos (2 * Real.pi * (n : ℝ) * x))| ≤
      8 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.exp (-Real.pi * α * (n : ℝ) ^ 2) *
        ∑ j : Fin n, ε j ^ 2 := by
  have hne1 : -(n : ℤ) ≠ 0 := by omega
  have hne2 : -(n : ℤ) ≠ (n : ℤ) := by omega
  have hne3 : (0 : ℤ) ≠ (n : ℤ) := by omega
  have hmem0 : -(n : ℤ) ∉ ({0, (n : ℤ)} : Finset ℤ) := by simp [hne1, hne2]
  have hmem1 : (0 : ℤ) ∉ ({(n : ℤ)} : Finset ℤ) := by simp [hne3]
  rw [pertTermB_def, Finset.sum_insert hmem0, Finset.sum_insert hmem1, Finset.sum_singleton]
  have hk0 : Complex.exp (-Real.pi * α * ((0 : ℤ) : ℂ) ^ 2) * pertCoeff n ε 0 *
      Complex.exp (2 * Real.pi * Complex.I * (0 : ℤ) * x) = (n : ℂ) := by
    simp [pertCoeff_zero_freq]
  have hcos : ((Complex.exp (-Real.pi * α * ((-(n : ℤ) : ℤ) : ℂ) ^ 2) * (n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (-(n : ℤ) : ℤ) * x) +
      Complex.exp (-Real.pi * α * ((n : ℤ) : ℂ) ^ 2) * (n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℤ) * x)).re) =
      2 * (n : ℝ) * Real.exp (-Real.pi * α * (n : ℝ) ^ 2) *
        Real.cos (2 * Real.pi * (n : ℝ) * x) := by
    rw [cexp_gauss_eq_ofReal α (-(n : ℤ)), cexp_gauss_eq_ofReal α (n : ℤ)]
    have hexp_pos : Complex.exp (2 * Real.pi * Complex.I * (n : ℤ) * x) =
        (Real.cos (2 * Real.pi * (n : ℝ) * x) : ℂ) +
          (Real.sin (2 * Real.pi * (n : ℝ) * x) : ℂ) * Complex.I := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℤ) : ℂ) * (x : ℂ) =
          ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin]
    have hexp_neg : Complex.exp (2 * Real.pi * Complex.I * (-(n : ℤ) : ℤ) * x) =
        (Real.cos (2 * Real.pi * (n : ℝ) * x) : ℂ) -
          (Real.sin (2 * Real.pi * (n : ℝ) * x) : ℂ) * Complex.I := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * (x : ℂ) =
          ((-(2 * Real.pi * (n : ℝ) * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
    rw [hexp_pos, hexp_neg]
    have hsq : ((-(n : ℤ) : ℤ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by push_cast; ring
    have hsq' : ((n : ℤ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by push_cast; ring
    rw [hsq, hsq']
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero]
    ring
  rw [hk0, ← hcos]
  set diff : ℂ :=
    Complex.exp (-Real.pi * α * ((-(n : ℤ) : ℤ) : ℂ) ^ 2) * (pertCoeff n ε (-(n : ℤ)) - (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (-(n : ℤ) : ℤ) * x) +
      Complex.exp (-Real.pi * α * ((n : ℤ) : ℂ) ^ 2) * (pertCoeff n ε (n : ℤ) - (n : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℤ) * x)
  have hre : (Complex.exp (-Real.pi * α * ((-(n : ℤ) : ℤ) : ℂ) ^ 2) * pertCoeff n ε (-(n : ℤ)) *
        Complex.exp (2 * Real.pi * Complex.I * (-(n : ℤ) : ℤ) * x) +
      ((n : ℂ) + Complex.exp (-Real.pi * α * ((n : ℤ) : ℂ) ^ 2) * pertCoeff n ε (n : ℤ) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℤ) * x))).re -
      ((n : ℝ) + (Complex.exp (-Real.pi * α * ((-(n : ℤ) : ℤ) : ℂ) ^ 2) * (n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (-(n : ℤ) : ℤ) * x) +
        Complex.exp (-Real.pi * α * ((n : ℤ) : ℂ) ^ 2) * (n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℤ) * x)).re) = diff.re := by
    have halg :
      (Complex.exp (-Real.pi * α * ((-(n : ℤ) : ℤ) : ℂ) ^ 2) * pertCoeff n ε (-(n : ℤ)) *
          Complex.exp (2 * Real.pi * Complex.I * (-(n : ℤ) : ℤ) * x) +
        ((n : ℂ) + Complex.exp (-Real.pi * α * ((n : ℤ) : ℂ) ^ 2) * pertCoeff n ε (n : ℤ) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℤ) * x))) -
      ((n : ℂ) + (Complex.exp (-Real.pi * α * ((-(n : ℤ) : ℤ) : ℂ) ^ 2) * (n : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (-(n : ℤ) : ℤ) * x) +
        Complex.exp (-Real.pi * α * ((n : ℤ) : ℂ) ^ 2) * (n : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℤ) * x))) = diff := by
      dsimp only [diff]; ring
    have := congrArg Complex.re halg
    simpa [Complex.sub_re, Complex.add_re] using this
  rw [hre]
  refine (Complex.abs_re_le_norm diff).trans ((norm_add_le _ _).trans ?_)
  have hb_pos : ‖Complex.exp (-Real.pi * α * ((n : ℤ) : ℂ) ^ 2) *
      (pertCoeff n ε (n : ℤ) - (n : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (n : ℤ) * x)‖ ≤
      4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.exp (-Real.pi * α * (n : ℝ) ^ 2) *
        ∑ j : Fin n, ε j ^ 2 := by
    rw [norm_mul, norm_mul, cexp_gauss_eq_ofReal, Complex.norm_real, Real.norm_of_nonneg
      (Real.exp_pos _).le]
    have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℤ) * x)‖ = 1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℤ) : ℂ) * (x : ℂ) =
          Complex.I * ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) := by push_cast; ring
      rw [harg, Complex.norm_exp_I_mul_ofReal]
    have h2 := norm_pertCoeff_mul_nat_sub_le hn hsum 1
    simp only [mul_one, Int.cast_one] at h2
    rw [h1, mul_one, show ((n : ℤ) : ℝ) ^ 2 = (n : ℝ) ^ 2 by push_cast; ring]
    have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-Real.pi * α * (n : ℝ) ^ 2)).le
    linarith
  have hb_neg : ‖Complex.exp (-Real.pi * α * ((-(n : ℤ) : ℤ) : ℂ) ^ 2) *
      (pertCoeff n ε (-(n : ℤ)) - (n : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * (-(n : ℤ) : ℤ) * x)‖ ≤
      4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.exp (-Real.pi * α * (n : ℝ) ^ 2) *
        ∑ j : Fin n, ε j ^ 2 := by
    rw [norm_mul, norm_mul, cexp_gauss_eq_ofReal, Complex.norm_real, Real.norm_of_nonneg
      (Real.exp_pos _).le]
    have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (-(n : ℤ) : ℤ) * x)‖ = 1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * (x : ℂ) =
          Complex.I * ((-2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) := by push_cast; ring
      rw [harg, Complex.norm_exp_I_mul_ofReal]
    have h2 := norm_pertCoeff_mul_nat_sub_le hn hsum (-1)
    rw [show (n : ℤ) * (-1 : ℤ) = -(n : ℤ) by ring,
      show ((n : ℝ) * ((-1 : ℤ) : ℝ)) ^ 2 = (n : ℝ) ^ 2 by push_cast; ring] at h2
    rw [h1, mul_one, show ((-(n : ℤ) : ℤ) : ℝ) ^ 2 = (n : ℝ) ^ 2 by push_cast; ring]
    have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-Real.pi * α * (n : ℝ) ^ 2)).le
    linarith
  linarith

/-- Sum $A(x)$ over all integer multiples $k = n m$ ($m \in \mathbb{Z}$) of the grid size `n`. -/
def pertTermA (α : ℝ) {n : ℕ} (ε : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑' m : ℤ, (Complex.exp (-Real.pi * α * (((n : ℤ) * m : ℤ) : ℂ) ^ 2) *
    pertCoeff n ε ((n : ℤ) * m) *
    Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) * m : ℤ) * x)).re

/-- Definitional unfolding of `pertTermA`. -/
theorem pertTermA_def (α : ℝ) {n : ℕ} (ε : Fin n → ℝ) (x : ℝ) :
    pertTermA α ε x =
      ∑' m : ℤ, (Complex.exp (-Real.pi * α * (((n : ℤ) * m : ℤ) : ℂ) ^ 2) *
        pertCoeff n ε ((n : ℤ) * m) *
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) * m : ℤ) * x)).re := by rfl

/-- Low-frequency trigonometric polynomial $g_1(x)$ over $1 \le |k| \le (n - 1) / 2$. -/
def pertTrigG1 (α : ℝ) {n : ℕ} (ε : Fin n → ℝ) (x : ℝ) : ℝ :=
  (∑ k ∈ (Finset.Icc (-(((n - 1) / 2 : ℕ) : ℤ)) (((n - 1) / 2 : ℕ) : ℤ)).erase 0,
    Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k *
      Complex.exp (2 * Real.pi * Complex.I * k * x)).re

/-- Definitional unfolding of `pertTrigG1`. -/
theorem pertTrigG1_def (α : ℝ) {n : ℕ} (ε : Fin n → ℝ) (x : ℝ) :
    pertTrigG1 α ε x =
      (∑ k ∈ (Finset.Icc (-(((n - 1) / 2 : ℕ) : ℤ)) (((n - 1) / 2 : ℕ) : ℤ)).erase 0,
        Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k *
          Complex.exp (2 * Real.pi * Complex.I * k * x)).re := by rfl

/-- Complex-cast Fourier representation of `pertTrigG1`, showing its imaginary part vanishes by
conjugate symmetry $k \leftrightarrow -k$. -/
theorem coe_pertTrigG1_eq_sum (α : ℝ) {n : ℕ} (ε : Fin n → ℝ) (x : ℝ) :
    (pertTrigG1 α ε x : ℂ) =
      ∑ k ∈ (Finset.Icc (-(((n - 1) / 2 : ℕ) : ℤ)) (((n - 1) / 2 : ℕ) : ℤ)).erase 0,
        Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k *
          Complex.exp (2 * Real.pi * Complex.I * k * x) := by
  rw [pertTrigG1_def]
  refine coe_re_sum_symm_eq ?_ α ε x
  intro k
  simp only [Finset.mem_erase, Finset.mem_Icc]
  omega

/-- Intermediate-frequency trigonometric polynomial $g_2(x)$ over $(n - 1) / 2 < |k| \le n - 1$. -/
def pertTrigG2 (α : ℝ) {n : ℕ} (ε : Fin n → ℝ) (x : ℝ) : ℝ :=
  (∑ k ∈ (Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1)).filter
      (fun k ↦ ((n - 1) / 2 : ℕ) < k.natAbs),
    Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k *
      Complex.exp (2 * Real.pi * Complex.I * k * x)).re

/-- Definitional unfolding of `pertTrigG2`. -/
theorem pertTrigG2_def (α : ℝ) {n : ℕ} (ε : Fin n → ℝ) (x : ℝ) :
    pertTrigG2 α ε x =
      (∑ k ∈ (Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1)).filter
          (fun k ↦ ((n - 1) / 2 : ℕ) < k.natAbs),
        Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k *
          Complex.exp (2 * Real.pi * Complex.I * k * x)).re := by rfl

/-- Complex-cast Fourier representation of `pertTrigG2`. -/
theorem coe_pertTrigG2_eq_sum (α : ℝ) {n : ℕ} (ε : Fin n → ℝ) (x : ℝ) :
    (pertTrigG2 α ε x : ℂ) =
      ∑ k ∈ (Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1)).filter
          (fun k ↦ ((n - 1) / 2 : ℕ) < k.natAbs),
        Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k *
          Complex.exp (2 * Real.pi * Complex.I * k * x) := by
  rw [pertTrigG2_def]
  refine coe_re_sum_symm_eq ?_ α ε x
  intro k
  simp only [Finset.mem_filter, Finset.mem_Icc, Int.natAbs_neg]
  omega

/-- Combined complex-cast Fourier representation of `pertTrigG1 + pertTrigG2` over all nonzero
sub-grid frequencies $1 \le |k| \le n - 1$. -/
theorem coe_pertTrigG1_add_pertTrigG2_eq_sum (α : ℝ) {n : ℕ} (hn : 0 < n) (ε : Fin n → ℝ)
    (x : ℝ) :
    ((pertTrigG1 α ε x + pertTrigG2 α ε x : ℝ) : ℂ) =
      ∑ k ∈ (Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1)).erase 0,
        Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k *
          Complex.exp (2 * Real.pi * Complex.I * k * x) := by
  let SG1 : Finset ℤ := (Finset.Icc (-(((n - 1) / 2 : ℕ) : ℤ)) (((n - 1) / 2 : ℕ) : ℤ)).erase 0
  let SG2 : Finset ℤ := (Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1)).filter
    (fun k ↦ ((n - 1) / 2 : ℕ) < k.natAbs)
  have hdisj : Disjoint SG1 SG2 := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [SG1, SG2, Finset.mem_erase, Finset.mem_Icc, Finset.mem_filter] at hk1 hk2
    omega
  have hunion : SG1 ∪ SG2 = (Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1)).erase 0 := by
    ext k
    simp only [SG1, SG2, Finset.mem_union, Finset.mem_erase, Finset.mem_Icc, Finset.mem_filter]
    omega
  rw [Complex.ofReal_add, coe_pertTrigG1_eq_sum, coe_pertTrigG2_eq_sum]
  exact (Finset.sum_union hdisj).symm.trans (by rw [hunion])

/-- High-frequency non-multiple tail series $h(x)$ over $|k| \ge n + 1$ with $n \nmid k$. -/
def pertTailH (α : ℝ) {n : ℕ} (ε : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℤ, if n < k.natAbs ∧ ¬ (n : ℤ) ∣ k then
    (Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k *
      Complex.exp (2 * Real.pi * Complex.I * k * x)).re
  else 0

/-- Definitional unfolding of `pertTailH`. -/
theorem pertTailH_def (α : ℝ) {n : ℕ} (ε : Fin n → ℝ) (x : ℝ) :
    pertTailH α ε x =
      ∑' k : ℤ, if n < k.natAbs ∧ ¬ (n : ℤ) ∣ k then
        (Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k *
          Complex.exp (2 * Real.pi * Complex.I * k * x)).re
      else 0 := by rfl

private lemma norm_pertCoeff_le_nat (n : ℕ) (ε : Fin n → ℝ) (k : ℤ) :
    ‖pertCoeff n ε k‖ ≤ (n : ℝ) := by
  rw [pertCoeff_def]
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ j : Fin n,
      ‖Complex.exp (2 * Real.pi * Complex.I * k * ε j) *
          Complex.exp (-2 * Real.pi * Complex.I * k * ((j : ℝ) / n))‖ ≤ 1 := by
    intro j
    rw [norm_mul]
    have ha : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ε j : ℂ) =
        Complex.I * ((2 * Real.pi * (k : ℝ) * ε j : ℝ) : ℂ) := by push_cast; ring
    have hb : -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (((j : ℝ) : ℂ) / (n : ℂ)) =
        Complex.I * ((-2 * Real.pi * (k : ℝ) * ((j : ℝ) / n) : ℝ) : ℂ) := by push_cast; ring
    rw [ha, hb, Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal, mul_one]
  exact (Finset.sum_le_sum fun j _ ↦ h1 j).trans_eq (by simp)

private lemma norm_fourier_mode_le (α : ℝ) {n : ℕ} (ε : Fin n → ℝ) (x : ℝ) (k : ℤ) :
    ‖Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k *
        Complex.exp (2 * Real.pi * Complex.I * k * x)‖ ≤
      (n : ℝ) * Real.exp (-Real.pi * α * (k : ℝ) ^ 2) := by
  rw [norm_mul, norm_mul, cexp_gauss_eq_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hx : ‖Complex.exp (2 * Real.pi * Complex.I * k * x)‖ = 1 := by
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ) =
        Complex.I * ((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) := by push_cast; ring
    rw [harg, Complex.norm_exp_I_mul_ofReal]
  rw [hx, mul_one, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_pertCoeff_le_nat n ε k) (Real.exp_pos _).le

/-- Exact four-piece Fourier decomposition of the perturbed periodic theta sum
$\sum_{j=0}^{n-1} \Theta_\alpha(x - j / n + \varepsilon_j)$ into `pertTermA`, `pertTrigG1`,
`pertTrigG2`, and `pertTailH`. -/
theorem perturbedThetaSum_eq_add_four {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    (ε : Fin n → ℝ) (x : ℝ) :
    realThetaSum α (fun j : Fin n ↦ (j : ℝ) / n - ε j) x =
      pertTermA α ε x + pertTrigG1 α ε x + pertTrigG2 α ε x + pertTailH α ε x := by
  set T : ℤ → ℝ := fun k ↦
    (Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k *
      Complex.exp (2 * Real.pi * Complex.I * k * x)).re
  have hT_abs : ∀ k : ℤ, |T k| ≤ (n : ℝ) * Real.exp (-Real.pi * α * (k : ℝ) ^ 2) := fun k ↦
    (Complex.abs_re_le_norm _).trans (norm_fourier_mode_le α ε x k)
  have hbound_summ : Summable fun k : ℤ ↦ (n : ℝ) * Real.exp (-Real.pi * α * (k : ℝ) ^ 2) :=
    (summable_exp_neg_pi_mul_sq hα).mul_left (n : ℝ)
  have hT_summ : Summable T :=
    Summable.of_norm_bounded hbound_summ (fun k ↦ by simpa [Real.norm_eq_abs] using hT_abs k)
  have htheta_eq : realThetaSum α (fun j : Fin n ↦ (j : ℝ) / n - ε j) x = ∑' k : ℤ, T k := by
    let g : Fin n → ℤ → ℂ := fun j k ↦
      Complex.exp (-(Real.pi : ℂ) * α * (k : ℂ) ^ 2) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
          ((x - ((j : ℝ) / n - ε j) : ℝ) : ℂ))
    have hg_summ : ∀ j : Fin n, Summable (g j) := by
      intro j
      refine Summable.of_norm_bounded (summable_exp_neg_pi_mul_sq hα) fun k ↦ ?_
      dsimp only [g]
      have hcexp : Complex.exp (-(Real.pi : ℂ) * α * (k : ℂ) ^ 2) =
          ((Real.exp (-Real.pi * α * (k : ℝ) ^ 2) : ℝ) : ℂ) := cexp_gauss_eq_ofReal α k
      rw [norm_mul, hcexp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hx' : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
          ((x - ((j : ℝ) / n - ε j) : ℝ) : ℂ))‖ = 1 := by
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) *
            ((x - ((j : ℝ) / n - ε j) : ℝ) : ℂ) =
            Complex.I * ((2 * Real.pi * (k : ℝ) * (x - ((j : ℝ) / n - ε j)) : ℝ) : ℂ) := by
          push_cast; ring
        rw [harg, Complex.norm_exp_I_mul_ofReal]
      rw [hx', mul_one]
    have hsum_cexp : ((realThetaSum α (fun j : Fin n ↦ (j : ℝ) / n - ε j) x : ℝ) : ℂ) =
        ∑' k : ℤ, Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k *
          Complex.exp (2 * Real.pi * Complex.I * k * x) := by
      rw [realThetaSum_def, Complex.ofReal_sum]
      simp_rw [Real.periodicTheta_eq_tsum_cexp hα]
      change (∑ j : Fin n, ∑' k : ℤ, g j k) = _
      rw [← Summable.tsum_finsetSum (fun j _ ↦ hg_summ j)]
      refine tsum_congr fun k ↦ ?_
      rw [pertCoeff_def, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [g]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hZ_summ : Summable (fun k : ℤ ↦ Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) *
        pertCoeff n ε k * Complex.exp (2 * Real.pi * Complex.I * k * x)) :=
      Summable.of_norm_bounded hbound_summ (norm_fourier_mode_le α ε x)
    have hre := congrArg Complex.re hsum_cexp
    rw [Complex.ofReal_re, ← Complex.reCLM_apply,
      hZ_summ.map_tsum Complex.reCLM Complex.reCLM.continuous] at hre
    exact hre
  let SG1 : Finset ℤ := (Finset.Icc (-(((n - 1) / 2 : ℕ) : ℤ)) (((n - 1) / 2 : ℕ) : ℤ)).erase 0
  let SG2 : Finset ℤ := (Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1)).filter
    (fun k ↦ ((n - 1) / 2 : ℕ) < k.natAbs)
  let fA : ℤ → ℝ := fun k ↦ if (n : ℤ) ∣ k then T k else 0
  let fG1 : ℤ → ℝ := fun k ↦ if k ∈ SG1 then T k else 0
  let fG2 : ℤ → ℝ := fun k ↦ if k ∈ SG2 then T k else 0
  let fH : ℤ → ℝ := fun k ↦ if n < k.natAbs ∧ ¬ (n : ℤ) ∣ k then T k else 0
  have hfA_summ : Summable fA := Summable.of_norm_bounded hbound_summ fun k ↦ by
    dsimp only [fA]
    split_ifs <;> [simpa [Real.norm_eq_abs] using hT_abs k; (simp only [norm_zero]; positivity)]
  have hfG1_summ : Summable fG1 := Summable.of_norm_bounded hbound_summ fun k ↦ by
    dsimp only [fG1]
    split_ifs <;> [simpa [Real.norm_eq_abs] using hT_abs k; (simp only [norm_zero]; positivity)]
  have hfG2_summ : Summable fG2 := Summable.of_norm_bounded hbound_summ fun k ↦ by
    dsimp only [fG2]
    split_ifs <;> [simpa [Real.norm_eq_abs] using hT_abs k; (simp only [norm_zero]; positivity)]
  have hfH_summ : Summable fH := Summable.of_norm_bounded hbound_summ fun k ↦ by
    dsimp only [fH]
    split_ifs <;> [simpa [Real.norm_eq_abs] using hT_abs k; (simp only [norm_zero]; positivity)]
  have hpart : ∀ k : ℤ, T k = fA k + fG1 k + fG2 k + fH k := by
    intro k
    dsimp only [fA, fG1, fG2, fH]
    have hndvd_of_lt : k ≠ 0 → k.natAbs < n → ¬ (n : ℤ) ∣ k := by
      intro hk0 hlt hdvd
      have hdvd_nat : n ∣ k.natAbs := by
        simpa using Int.natAbs_dvd_natAbs.mpr hdvd
      have hle : n ≤ k.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hk0) hdvd_nat
      omega
    by_cases hk0 : k = 0
    · subst hk0; simp [SG1, SG2]
    · by_cases hk1 : k.natAbs ≤ (n - 1) / 2
      · have hlt : k.natAbs < n := by omega
        have hndvd : ¬ (n : ℤ) ∣ k := hndvd_of_lt hk0 hlt
        have hmem1 : k ∈ SG1 := by
          simp only [SG1, Finset.mem_erase, Finset.mem_Icc]
          exact ⟨hk0, by omega, by omega⟩
        have hmem2 : k ∉ SG2 := by
          simp only [SG2, Finset.mem_filter]; omega
        simp [hndvd, hmem1, hmem2, show ¬ n < k.natAbs by omega]
      · by_cases hk2 : k.natAbs ≤ n - 1
        · have hlt : k.natAbs < n := by omega
          have hndvd : ¬ (n : ℤ) ∣ k := hndvd_of_lt hk0 hlt
          have hmem1 : k ∉ SG1 := by
            simp only [SG1, Finset.mem_erase, Finset.mem_Icc]; omega
          have hmem2 : k ∈ SG2 := by
            simp only [SG2, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨by omega, by omega⟩, by omega⟩
          simp [hndvd, hmem1, hmem2, show ¬ n < k.natAbs by omega]
        · by_cases hk3 : k.natAbs = n
          · have hdvd : (n : ℤ) ∣ k := by
              rcases Int.natAbs_eq k with h | h <;> [exact ⟨1, by omega⟩; exact ⟨-1, by omega⟩]
            have hmem1 : k ∉ SG1 := by
              simp only [SG1, Finset.mem_erase, Finset.mem_Icc]; omega
            have hmem2 : k ∉ SG2 := by
              simp only [SG2, Finset.mem_filter, Finset.mem_Icc]; omega
            simp [hdvd, hmem1, hmem2, show ¬ n < k.natAbs by omega]
          · have hgt : n < k.natAbs := by omega
            have hmem1 : k ∉ SG1 := by
              simp only [SG1, Finset.mem_erase, Finset.mem_Icc]; omega
            have hmem2 : k ∉ SG2 := by
              simp only [SG2, Finset.mem_filter, Finset.mem_Icc]; omega
            by_cases hdvd : (n : ℤ) ∣ k <;> simp [hdvd, hmem1, hmem2, hgt]
  have htsum_A : ∑' k : ℤ, fA k = pertTermA α ε x := by
    have hinj : Function.Injective (fun m : ℤ ↦ (n : ℤ) * m) :=
      mul_right_injective₀ (Nat.cast_ne_zero.mpr hn.ne')
    have hsupp : Function.support fA ⊆ Set.range (fun m : ℤ ↦ (n : ℤ) * m) := by
      intro k hk
      rw [Function.mem_support] at hk
      by_contra hnr
      have hndvd : ¬ (n : ℤ) ∣ k := fun ⟨m, hm⟩ ↦ hnr ⟨m, hm.symm⟩
      exact hk (by simp [fA, hndvd])
    rw [← hinj.tsum_eq hsupp, pertTermA_def]
    refine tsum_congr fun m ↦ ?_
    simp [fA, T]
  have htsum_G1 : ∑' k : ℤ, fG1 k = pertTrigG1 α ε x := by
    rw [tsum_eq_sum (s := SG1) (fun k hk ↦ by simp [fG1, hk]), pertTrigG1_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ∈ SG1 := hk
    simp only [fG1, hk', ↓reduceIte]
    rfl
  have htsum_G2 : ∑' k : ℤ, fG2 k = pertTrigG2 α ε x := by
    rw [tsum_eq_sum (s := SG2) (fun k hk ↦ by simp [fG2, hk]), pertTrigG2_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ∈ SG2 := hk
    simp only [fG2, hk', ↓reduceIte]
    rfl
  rw [htheta_eq, show (∑' k : ℤ, T k) = ∑' k : ℤ, (fA k + fG1 k + fG2 k + fH k) from
    tsum_congr hpart]
  rw [(((hfA_summ.add hfG1_summ).add hfG2_summ).tsum_add hfH_summ),
    ((hfA_summ.add hfG1_summ).tsum_add hfG2_summ), hfA_summ.tsum_add hfG1_summ,
    htsum_A, htsum_G1, htsum_G2, pertTailH_def]

private lemma pertTermA_zero_eq_equispaced {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    pertTermA α (fun _ : Fin n ↦ 0) x = realThetaSum α (realGrid n) x := by
  have hcoef0 : ∀ {k : ℤ}, ¬ (n : ℤ) ∣ k → pertCoeff n (fun _ : Fin n ↦ 0) k = 0 := by
    intro k hk
    rw [pertCoeff_def]
    have h := sum_cexp_roots_of_unity hn k
    simp only [hk, ↓reduceIte] at h
    simpa using h
  have hg1 : pertTrigG1 α (fun _ : Fin n ↦ 0) x = 0 := by
    rw [pertTrigG1_def]
    have hsum0 : (∑ k ∈ (Finset.Icc (-(((n - 1) / 2 : ℕ) : ℤ))
        (((n - 1) / 2 : ℕ) : ℤ)).erase 0,
        Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n (fun _ ↦ 0) k *
          Complex.exp (2 * Real.pi * Complex.I * k * x)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_Icc] at hk
      have hndvd : ¬ (n : ℤ) ∣ k := by
        intro hdvd
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hk.1) (Int.natAbs_dvd_natAbs.mpr hdvd)
        omega
      rw [hcoef0 hndvd, mul_zero, zero_mul]
    rw [hsum0, Complex.zero_re]
  have hg2 : pertTrigG2 α (fun _ : Fin n ↦ 0) x = 0 := by
    rw [pertTrigG2_def]
    have hsum0 : (∑ k ∈ (Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1)).filter
        (fun k ↦ ((n - 1) / 2 : ℕ) < k.natAbs),
        Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n (fun _ ↦ 0) k *
          Complex.exp (2 * Real.pi * Complex.I * k * x)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      have hk0 : k ≠ 0 := by omega
      have hndvd : ¬ (n : ℤ) ∣ k := by
        intro hdvd
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hk0) (Int.natAbs_dvd_natAbs.mpr hdvd)
        omega
      rw [hcoef0 hndvd, mul_zero, zero_mul]
    rw [hsum0, Complex.zero_re]
  have hh : pertTailH α (fun _ : Fin n ↦ 0) x = 0 := by
    rw [pertTailH_def]
    refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    split_ifs with hk
    · rw [hcoef0 hk.2, mul_zero, zero_mul, Complex.zero_re]
    · rfl
  have hdec := perturbedThetaSum_eq_add_four hα hn (fun _ : Fin n ↦ 0) x
  have hgrid : (fun j : Fin n ↦ (j : ℝ) / n - (0 : ℝ)) = realGrid n := by
    ext j; simp [realGrid_def]
  rw [hgrid, hg1, hg2, hh] at hdec
  linarith

/-! ### Geometric Series Helpers and Multiple-of-`n` Error Bound -/

private lemma tsum_succ_sq_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (Summable fun ℓ : ℕ ↦ ((ℓ + 1 : ℕ) : ℝ) ^ 2 * q ^ ℓ) ∧
      ∑' ℓ : ℕ, ((ℓ + 1 : ℕ) : ℝ) ^ 2 * q ^ ℓ ≤ 2 / (1 - q) ^ 3 := by
  let d : ℝ := 1 - q
  have hd : 0 < d := sub_pos.mpr hq1
  let F : ℕ → ℝ := fun ℓ ↦ ((ℓ : ℝ) ^ 2 / d + 2 * (ℓ : ℝ) / d ^ 2 + 2 / d ^ 3) * q ^ ℓ
  have hF_nonneg : ∀ ℓ : ℕ, 0 ≤ F ℓ := fun ℓ ↦ by dsimp only [F]; positivity
  have hstep : ∀ ℓ : ℕ, ((ℓ + 1 : ℕ) : ℝ) ^ 2 * q ^ ℓ ≤ F ℓ - F (ℓ + 1) := by
    intro ℓ
    have hq_eq : q = 1 - d := by dsimp only [d]; ring
    have hid : F ℓ - F (ℓ + 1) = (((ℓ + 1 : ℕ) : ℝ) ^ 2 + 1 / d) * q ^ ℓ := by
      dsimp only [F]
      rw [pow_succ, hq_eq]
      push_cast
      field_simp [hd.ne']
      ring
    rw [hid]
    have hpow : 0 ≤ q ^ ℓ := pow_nonneg hq0 ℓ
    exact mul_le_mul_of_nonneg_right (by linarith [one_div_pos.mpr hd]) hpow
  have hrange : ∀ M : ℕ, ∑ ℓ ∈ Finset.range M, ((ℓ + 1 : ℕ) : ℝ) ^ 2 * q ^ ℓ ≤
      2 / (1 - q) ^ 3 := by
    intro M
    have htel : ∑ ℓ ∈ Finset.range M, (F ℓ - F (ℓ + 1)) = F 0 - F M := by
      induction M with
      | zero => simp
      | succ M ih => rw [Finset.sum_range_succ, ih]; ring
    have hsum_le : ∑ ℓ ∈ Finset.range M, ((ℓ + 1 : ℕ) : ℝ) ^ 2 * q ^ ℓ ≤ F 0 - F M :=
      (Finset.sum_le_sum fun ℓ _ ↦ hstep ℓ).trans_eq htel
    have hF0 : F 0 = 2 / (1 - q) ^ 3 := by dsimp only [F, d]; simp
    linarith [hF_nonneg M, hF0]
  exact ⟨summable_of_sum_range_le (fun ℓ ↦ by positivity) hrange,
    Real.tsum_le_of_sum_range_le (fun ℓ ↦ by positivity) hrange⟩

private lemma tsum_succ_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (Summable fun ℓ : ℕ ↦ ((ℓ + 1 : ℕ) : ℝ) * q ^ ℓ) ∧
      ∑' ℓ : ℕ, ((ℓ + 1 : ℕ) : ℝ) * q ^ ℓ ≤ 1 / (1 - q) ^ 2 := by
  let d : ℝ := 1 - q
  have hd : 0 < d := sub_pos.mpr hq1
  let G : ℕ → ℝ := fun ℓ ↦ ((ℓ : ℝ) / d + 1 / d ^ 2) * q ^ ℓ
  have hG_nonneg : ∀ ℓ : ℕ, 0 ≤ G ℓ := fun ℓ ↦ by dsimp only [G]; positivity
  have hstep : ∀ ℓ : ℕ, ((ℓ + 1 : ℕ) : ℝ) * q ^ ℓ = G ℓ - G (ℓ + 1) := by
    intro ℓ
    have hq_eq : q = 1 - d := by dsimp only [d]; ring
    dsimp only [G]
    rw [pow_succ, hq_eq]
    push_cast
    field_simp [hd.ne']
    ring
  have hrange : ∀ M : ℕ, ∑ ℓ ∈ Finset.range M, ((ℓ + 1 : ℕ) : ℝ) * q ^ ℓ ≤ 1 / (1 - q) ^ 2 := by
    intro M
    have htel : ∑ ℓ ∈ Finset.range M, (G ℓ - G (ℓ + 1)) = G 0 - G M := by
      induction M with
      | zero => simp
      | succ M ih => rw [Finset.sum_range_succ, ih]; ring
    have hsum_eq : ∑ ℓ ∈ Finset.range M, ((ℓ + 1 : ℕ) : ℝ) * q ^ ℓ = G 0 - G M :=
      (Finset.sum_congr rfl fun ℓ _ ↦ hstep ℓ).trans htel
    have hG0 : G 0 = 1 / (1 - q) ^ 2 := by dsimp only [G, d]; simp
    linarith [hG_nonneg M, hG0]
  exact ⟨summable_of_sum_range_le (fun ℓ ↦ by positivity) hrange,
    Real.tsum_le_of_sum_range_le (fun ℓ ↦ by positivity) hrange⟩

private lemma summable_and_tsum_int_of_even_zero {g : ℤ → ℝ} (hg0 : g 0 = 0)
    (hge : ∀ m : ℤ, g (-m) = g m) (hpos : Summable fun ℓ : ℕ ↦ g (ℓ + 1 : ℕ)) :
    Summable g ∧ ∑' m : ℤ, g m = 2 * ∑' ℓ : ℕ, g (ℓ + 1 : ℕ) := by
  have hnat : Summable fun m : ℕ ↦ g m := (summable_nat_add_iff 1).mp hpos
  have hneg_eq : (fun ℓ : ℕ ↦ g (-((ℓ : ℤ) + 1))) = fun ℓ : ℕ ↦ g (ℓ + 1 : ℕ) := by
    ext ℓ
    rw [show -((ℓ : ℤ) + 1) = -(((ℓ + 1 : ℕ) : ℤ)) by push_cast; ring, hge]
  have hneg : Summable fun ℓ : ℕ ↦ g (-((ℓ : ℤ) + 1)) := by rwa [hneg_eq]
  refine ⟨Summable.of_nat_of_neg_add_one hnat hneg, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hnat hneg, hnat.tsum_eq_zero_add, Nat.cast_zero, hg0, zero_add,
    hneg_eq]
  ring

private lemma abs_tsum_le_tsum_of_abs_le {ι : Type*} {f g : ι → ℝ} (hf : Summable f)
    (hg : Summable g) (hle : ∀ i, |f i| ≤ g i) : |∑' i, f i| ≤ ∑' i, g i := by
  have hf_abs : Summable fun i ↦ |f i| :=
    hg.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hneg : -(∑' i, g i) ≤ -(∑' i, |f i|) :=
      neg_le_neg (hf_abs.tsum_le_tsum hle hg)
    refine hneg.trans ?_
    rw [← tsum_neg]
    exact hf_abs.neg.tsum_le_tsum (fun i ↦ neg_abs_le _) hf
  · exact (hf.tsum_le_tsum (fun i ↦ le_abs_self _) hf_abs).trans (hf_abs.tsum_le_tsum hle hg)

/-- Uniform error bound between `pertTermA` and the unperturbed equispaced theta sum when
$\sum_j \varepsilon_j = 0$. -/
theorem abs_pertTermA_sub_equispaced_le {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n)
    {ε : Fin n → ℝ} (hsum : ∑ j : Fin n, ε j = 0) (x : ℝ) :
    |pertTermA α ε x - realThetaSum α (realGrid n) x| ≤
      16 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.exp (-Real.pi * α * (n : ℝ) ^ 2) /
        (1 - Real.exp (-3 * Real.pi * α * (n : ℝ) ^ 2)) ^ 3 * ∑ j : Fin n, ε j ^ 2 := by
  rw [← pertTermA_zero_eq_equispaced hα hn x, pertTermA_def, pertTermA_def]
  set term : (Fin n → ℝ) → ℤ → ℝ := fun η m ↦
    (Complex.exp (-Real.pi * α * (((n : ℤ) * m : ℤ) : ℂ) ^ 2) * pertCoeff n η ((n : ℤ) * m) *
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) * m : ℤ) * x)).re
  have hterm_summ : ∀ η : Fin n → ℝ, Summable (term η) := by
    intro η
    have hmaj :
        Summable fun m : ℤ ↦ (n : ℝ) * Real.exp (-Real.pi * (α * (n : ℝ) ^ 2) * (m : ℝ) ^ 2) :=
      (summable_exp_neg_pi_mul_sq (by positivity : 0 < α * (n : ℝ) ^ 2)).mul_left (n : ℝ)
    refine Summable.of_norm_bounded hmaj fun m ↦ ?_
    rw [Real.norm_eq_abs]
    refine ((Complex.abs_re_le_norm _).trans
      (norm_fourier_mode_le α η x ((n : ℤ) * m))).trans_eq ?_
    congr 2; push_cast; ring
  rw [← (hterm_summ ε).tsum_sub (hterm_summ (fun _ ↦ 0))]
  set E2 : ℝ := ∑ j : Fin n, ε j ^ 2
  set β : ℝ := Real.pi * α * (n : ℝ) ^ 2
  have hβ : 0 < β := by dsimp only [β]; positivity
  set g : ℤ → ℝ := fun m ↦ 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) ^ 2 *
    Real.exp (-β * (m : ℝ) ^ 2) * E2
  have hdiff_le : ∀ m : ℤ, |term ε m - term (fun _ ↦ 0) m| ≤ g m := by
    intro m
    dsimp only [term, g]
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    have hfac :
        Complex.exp (-Real.pi * α * (((n : ℤ) * m : ℤ) : ℂ) ^ 2) * pertCoeff n ε ((n : ℤ) * m) *
          Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) * m : ℤ) * x) -
        Complex.exp (-Real.pi * α * (((n : ℤ) * m : ℤ) : ℂ) ^ 2) *
          pertCoeff n (fun _ ↦ 0) ((n : ℤ) * m) *
          Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) * m : ℤ) * x) =
        Complex.exp (-Real.pi * α * (((n : ℤ) * m : ℤ) : ℂ) ^ 2) *
          (pertCoeff n ε ((n : ℤ) * m) - (n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) * m : ℤ) * x) := by
      have hp0 : pertCoeff n (fun _ ↦ 0) ((n : ℤ) * m) = (n : ℂ) := by
        rw [pertCoeff_mul_nat hn]; simp
      rw [hp0]; ring
    rw [hfac, norm_mul, norm_mul, cexp_gauss_eq_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hx1 : ‖Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) * m : ℤ) * x)‖ = 1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (((n : ℤ) * m : ℤ) : ℂ) * (x : ℂ) =
          Complex.I * ((2 * Real.pi * (((n : ℤ) * m : ℤ) : ℝ) * x : ℝ) : ℂ) := by push_cast; ring
      rw [harg, Complex.norm_exp_I_mul_ofReal]
    rw [hx1, mul_one,
      show -Real.pi * α * (((n : ℤ) * m : ℤ) : ℝ) ^ 2 = -β * (m : ℝ) ^ 2 by
        dsimp only [β]; push_cast; ring]
    have hb := norm_pertCoeff_mul_nat_sub_le hn hsum m
    have := mul_le_mul_of_nonneg_left hb (Real.exp_pos (-β * (m : ℝ) ^ 2)).le
    linarith [show Real.exp (-β * (m : ℝ) ^ 2) *
        (4 * Real.pi ^ 2 * ((n : ℝ) * (m : ℝ)) ^ 2 * E2) =
      4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * (m : ℝ) ^ 2 * Real.exp (-β * (m : ℝ) ^ 2) * E2 by ring]
  let q : ℝ := Real.exp (-3 * β)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hE2 : 0 ≤ E2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  let C : ℝ := 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.exp (-β) * E2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hnat_le : ∀ ℓ : ℕ, g (ℓ + 1 : ℕ) ≤ C * (((ℓ + 1 : ℕ) : ℝ) ^ 2 * q ^ ℓ) := by
    intro ℓ
    dsimp only [g, q, C]
    have hexp_le : Real.exp (-β * ((ℓ + 1 : ℕ) : ℝ) ^ 2) ≤
        Real.exp (-β) * Real.exp (-3 * β) ^ ℓ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsq : (1 : ℝ) + 3 * (ℓ : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) ^ 2 := by
        have hℓ : (ℓ : ℝ) ≤ (ℓ : ℝ) ^ 2 := by
          rcases Nat.eq_zero_or_pos ℓ with rfl | hℓp
          · simp
          · have h1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓp
            nlinarith
        push_cast; nlinarith
      nlinarith
    have hc : 0 ≤ 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * ((ℓ + 1 : ℕ) : ℝ) ^ 2 * E2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hexp_le hc
    push_cast at hmul ⊢
    linarith [show 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * ((ℓ : ℝ) + 1) ^ 2 * E2 *
        (Real.exp (-β) * Real.exp (-3 * β) ^ ℓ) =
      4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.exp (-β) * E2 * (((ℓ : ℝ) + 1) ^ 2 *
        Real.exp (-3 * β) ^ ℓ) by ring,
      show 4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * ((ℓ : ℝ) + 1) ^ 2 * E2 *
        Real.exp (-β * ((ℓ : ℝ) + 1) ^ 2) =
      4 * Real.pi ^ 2 * (n : ℝ) ^ 2 * ((ℓ : ℝ) + 1) ^ 2 *
        Real.exp (-β * ((ℓ : ℝ) + 1) ^ 2) * E2 by ring]
  obtain ⟨hq_summ, hq_le⟩ := tsum_succ_sq_mul_pow_le hq0 hq1
  have hg_pos_summ : Summable fun ℓ : ℕ ↦ g (ℓ + 1 : ℕ) :=
    (hq_summ.mul_left C).of_nonneg_of_le (fun ℓ ↦ by dsimp only [g]; positivity) hnat_le
  have hg0 : g 0 = 0 := by simp [g]
  have hge : ∀ m : ℤ, g (-m) = g m := fun m ↦ by
    dsimp only [g]
    rw [Int.cast_neg, neg_sq]
  obtain ⟨hg_summ, hg_tsum⟩ := summable_and_tsum_int_of_even_zero hg0 hge hg_pos_summ
  have hpos_tsum : ∑' ℓ : ℕ, g (ℓ + 1 : ℕ) ≤ C * (2 / (1 - q) ^ 3) := by
    calc ∑' ℓ : ℕ, g (ℓ + 1 : ℕ)
        ≤ ∑' ℓ : ℕ, C * (((ℓ + 1 : ℕ) : ℝ) ^ 2 * q ^ ℓ) :=
          hg_pos_summ.tsum_le_tsum hnat_le (hq_summ.mul_left C)
      _ = C * ∑' ℓ : ℕ, ((ℓ + 1 : ℕ) : ℝ) ^ 2 * q ^ ℓ := tsum_mul_left
      _ ≤ C * (2 / (1 - q) ^ 3) := mul_le_mul_of_nonneg_left hq_le hC
  refine (abs_tsum_le_tsum_of_abs_le ((hterm_summ ε).sub (hterm_summ (fun _ ↦ 0)))
    hg_summ hdiff_le).trans ?_
  rw [hg_tsum]
  calc 2 * ∑' ℓ : ℕ, g (ℓ + 1 : ℕ) ≤ 2 * (C * (2 / (1 - q) ^ 3)) := by linarith
    _ = 16 * Real.pi ^ 2 * (n : ℝ) ^ 2 * Real.exp (-Real.pi * α * (n : ℝ) ^ 2) /
          (1 - Real.exp (-3 * Real.pi * α * (n : ℝ) ^ 2)) ^ 3 * E2 := by
        dsimp only [C, q, β]
        rw [show -Real.pi * α * (n : ℝ) ^ 2 = -(Real.pi * α * (n : ℝ) ^ 2) by ring,
          show -3 * Real.pi * α * (n : ℝ) ^ 2 = -3 * (Real.pi * α * (n : ℝ) ^ 2) by ring]
        ring

/-! ### Non-Multiple Perturbed Coefficient Linearization and Uniform Tail Bounds -/

/-- Discrete Fourier Transform $\sum_{j=0}^{n-1} \varepsilon_j e^{-2 \pi i k j / n}$ of a real
perturbation vector `ε : Fin n → ℝ` at integer frequency `k`. -/
def dftPert (n : ℕ) (ε : Fin n → ℝ) (k : ℤ) : ℂ :=
  ∑ j : Fin n, (ε j : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * k * ((j : ℝ) / n))

/-- Definitional unfolding of `dftPert`. -/
theorem dftPert_def (n : ℕ) (ε : Fin n → ℝ) (k : ℤ) :
    dftPert n ε k =
      ∑ j : Fin n, (ε j : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * k * ((j : ℝ) / n)) := by
  rfl

private lemma sum_abs_le_sqrt_mul_sqrt {n : ℕ} (ε : Fin n → ℝ) :
    ∑ j : Fin n, |ε j| ≤ Real.sqrt n * Real.sqrt (∑ j : Fin n, ε j ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ ↦ (1 : ℝ)) (fun j ↦ |ε j|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    sq_abs] at hcs
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact hcs

/-- First-order norm bound on `pertCoeff n ε k` at frequencies `k` not divisible by `n`. -/
theorem norm_pertCoeff_le_of_not_dvd {n : ℕ} (hn : 0 < n) (ε : Fin n → ℝ) {k : ℤ}
    (hk : ¬ (n : ℤ) ∣ k) :
    ‖pertCoeff n ε k‖ ≤
      2 * Real.pi * (k.natAbs : ℝ) * Real.sqrt n * Real.sqrt (∑ j : Fin n, ε j ^ 2) := by
  have hroot : ∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * k * ((j : ℝ) / n)) = 0 := by
    simpa [hk] using sum_cexp_roots_of_unity hn k
  have hrew : pertCoeff n ε k =
      ∑ j : Fin n,
        (Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * ε j : ℝ)) - 1) *
          Complex.exp (-2 * Real.pi * Complex.I * k * ((j : ℝ) / n)) := by
    rw [pertCoeff_def, ← sub_zero (∑ j : Fin n, _), ← hroot, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : Complex.exp (2 * Real.pi * Complex.I * k * ε j) =
        Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * ε j : ℝ)) := by
      congr 1; push_cast; ring
    rw [hexp, sub_mul, one_mul]
  rw [hrew]
  have hterm : ∀ j : Fin n,
      ‖(Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * ε j : ℝ)) - 1) *
          Complex.exp (-2 * Real.pi * Complex.I * k * ((j : ℝ) / n))‖ ≤
        2 * Real.pi * (k.natAbs : ℝ) * |ε j| := by
    intro j
    rw [norm_mul]
    have hx : ‖Complex.exp (-2 * Real.pi * Complex.I * k * ((j : ℝ) / n))‖ = 1 := by
      have harg : -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (((j : ℝ) : ℂ) / (n : ℂ)) =
          Complex.I * ((-2 * Real.pi * (k : ℝ) * ((j : ℝ) / n) : ℝ) : ℂ) := by push_cast; ring
      rw [harg, Complex.norm_exp_I_mul_ofReal]
    rw [hx, mul_one]
    refine (norm_cexp_I_mul_sub_one_le _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have hka : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hka]
  calc ‖∑ j : Fin n, (Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * ε j : ℝ)) - 1) *
          Complex.exp (-2 * Real.pi * Complex.I * k * ((j : ℝ) / n))‖
      ≤ ∑ j : Fin n, 2 * Real.pi * (k.natAbs : ℝ) * |ε j| :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j)
    _ = 2 * Real.pi * (k.natAbs : ℝ) * ∑ j : Fin n, |ε j| := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * Real.pi * (k.natAbs : ℝ) * (Real.sqrt n * Real.sqrt (∑ j : Fin n, ε j ^ 2)) :=
        mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_mul_sqrt ε) (by positivity)
    _ = 2 * Real.pi * (k.natAbs : ℝ) * Real.sqrt n * Real.sqrt (∑ j : Fin n, ε j ^ 2) := by ring

/-- Quadratic Taylor linearization of `pertCoeff n ε k` via `dftPert` when `n` does not divide
`k`. -/
theorem norm_pertCoeff_sub_dftPert_le {n : ℕ} (hn : 0 < n) (ε : Fin n → ℝ) {k : ℤ}
    (hk : ¬ (n : ℤ) ∣ k) :
    ‖pertCoeff n ε k - 2 * Real.pi * Complex.I * k * dftPert n ε k‖ ≤
      4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * ∑ j : Fin n, ε j ^ 2 := by
  have hroot : ∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * k * ((j : ℝ) / n)) = 0 := by
    simpa [hk] using sum_cexp_roots_of_unity hn k
  have hrew : pertCoeff n ε k - 2 * Real.pi * Complex.I * k * dftPert n ε k =
      ∑ j : Fin n,
        (Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * ε j : ℝ)) - 1 -
          Complex.I * (2 * Real.pi * (k : ℝ) * ε j : ℝ)) *
          Complex.exp (-2 * Real.pi * Complex.I * k * ((j : ℝ) / n)) := by
    have hsub :
        ∑ j : Fin n,
          (Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * ε j : ℝ)) - 1 -
            Complex.I * (2 * Real.pi * (k : ℝ) * ε j : ℝ)) *
            Complex.exp (-2 * Real.pi * Complex.I * k * ((j : ℝ) / n)) =
        pertCoeff n ε k -
          (∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * k * ((j : ℝ) / n))) -
          2 * Real.pi * Complex.I * k * dftPert n ε k := by
      rw [pertCoeff_def, dftPert_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : Complex.exp (2 * Real.pi * Complex.I * k * ε j) =
          Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * ε j : ℝ)) := by
        congr 1; push_cast; ring
      rw [hexp]
      push_cast; ring
    rw [hsub, hroot, sub_zero]
  rw [hrew]
  have hterm : ∀ j : Fin n,
      ‖(Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * ε j : ℝ)) - 1 -
          Complex.I * (2 * Real.pi * (k : ℝ) * ε j : ℝ)) *
          Complex.exp (-2 * Real.pi * Complex.I * k * ((j : ℝ) / n))‖ ≤
        4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * ε j ^ 2 := by
    intro j
    rw [norm_mul]
    have hx : ‖Complex.exp (-2 * Real.pi * Complex.I * k * ((j : ℝ) / n))‖ = 1 := by
      have harg : -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (((j : ℝ) : ℂ) / (n : ℂ)) =
          Complex.I * ((-2 * Real.pi * (k : ℝ) * ((j : ℝ) / n) : ℝ) : ℂ) := by push_cast; ring
      rw [harg, Complex.norm_exp_I_mul_ofReal]
    rw [hx, mul_one]
    exact (norm_cexp_I_mul_sub_one_sub_le _).trans_eq (by ring)
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j)).trans_eq
    (Finset.mul_sum _ _ _).symm

/-- Uniform $L^\infty$ bound on the intermediate-frequency trigonometric polynomial `pertTrigG2`
for `0 ≤ α` and `0 < n`. -/
theorem abs_pertTrigG2_le {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (hn : 0 < n) (ε : Fin n → ℝ) (x : ℝ) :
    |pertTrigG2 α ε x| ≤
      4 * Real.pi * (n : ℝ) ^ 2 * Real.sqrt n *
        Real.exp (-Real.pi * α * ((n : ℝ) / 2) ^ 2) * Real.sqrt (∑ j : Fin n, ε j ^ 2) := by
  let SG2 : Finset ℤ := (Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1)).filter
    (fun k ↦ ((n - 1) / 2 : ℕ) < k.natAbs)
  let E : ℝ := Real.sqrt (∑ j : Fin n, ε j ^ 2)
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  rw [pertTrigG2_def]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  have hterm : ∀ k ∈ SG2,
      ‖Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k *
          Complex.exp (2 * Real.pi * Complex.I * k * x)‖ ≤
        2 * Real.pi * (n : ℝ) * Real.sqrt n *
          Real.exp (-Real.pi * α * ((n : ℝ) / 2) ^ 2) * E := by
    intro k hk
    simp only [SG2, Finset.mem_filter, Finset.mem_Icc] at hk
    have hk0 : k ≠ 0 := by omega
    have hndvd : ¬ (n : ℤ) ∣ k := by
      intro hdvd
      have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hk0) (Int.natAbs_dvd_natAbs.mpr hdvd)
      omega
    have hk_ge_half : (n : ℝ) / 2 ≤ (k.natAbs : ℝ) := by
      have hnat : n ≤ 2 * k.natAbs := by omega
      have hreal : (n : ℝ) ≤ 2 * (k.natAbs : ℝ) := by exact_mod_cast hnat
      linarith
    have hksq : ((n : ℝ) / 2) ^ 2 ≤ (k : ℝ) ^ 2 := by
      have hka : |(k : ℝ)| = (k.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [← sq_abs (k : ℝ), hka]
      exact pow_le_pow_left₀ (by positivity) hk_ge_half 2
    have hexp_le : Real.exp (-Real.pi * α * (k : ℝ) ^ 2) ≤
        Real.exp (-Real.pi * α * ((n : ℝ) / 2) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_le_mul_of_nonneg_left hksq (by positivity : 0 ≤ Real.pi * α)]
    have hk_le_n : (k.natAbs : ℝ) ≤ n := by exact_mod_cast (by omega : k.natAbs ≤ n)
    have hp := (norm_pertCoeff_le_of_not_dvd hn ε hndvd).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hk_le_n (by positivity)) (Real.sqrt_nonneg n)) hE)
    rw [norm_mul, norm_mul, cexp_gauss_eq_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hx1 : ‖Complex.exp (2 * Real.pi * Complex.I * k * x)‖ = 1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ) =
          Complex.I * ((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) := by push_cast; ring
      rw [harg, Complex.norm_exp_I_mul_ofReal]
    rw [hx1, mul_one]
    calc Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * ‖pertCoeff n ε k‖
        ≤ Real.exp (-Real.pi * α * ((n : ℝ) / 2) ^ 2) *
            (2 * Real.pi * (n : ℝ) * Real.sqrt n * E) :=
          mul_le_mul hexp_le hp (norm_nonneg _) (Real.exp_pos _).le
      _ = 2 * Real.pi * (n : ℝ) * Real.sqrt n *
            Real.exp (-Real.pi * α * ((n : ℝ) / 2) ^ 2) * E := by ring
  have hcard : (SG2.card : ℝ) ≤ 2 * (n : ℝ) := by
    have hsub : SG2 ⊆ Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1) := Finset.filter_subset _ _
    have hle := Finset.card_le_card hsub
    rw [Int.card_Icc] at hle
    exact_mod_cast (by omega : SG2.card ≤ 2 * n)
  calc ∑ k ∈ SG2, ‖Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k *
          Complex.exp (2 * Real.pi * Complex.I * k * x)‖
      ≤ ∑ _k ∈ SG2, (2 * Real.pi * (n : ℝ) * Real.sqrt n *
          Real.exp (-Real.pi * α * ((n : ℝ) / 2) ^ 2) * E) := Finset.sum_le_sum hterm
    _ = (SG2.card : ℝ) * (2 * Real.pi * (n : ℝ) * Real.sqrt n *
          Real.exp (-Real.pi * α * ((n : ℝ) / 2) ^ 2) * E) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (n : ℝ)) * (2 * Real.pi * (n : ℝ) * Real.sqrt n *
          Real.exp (-Real.pi * α * ((n : ℝ) / 2) ^ 2) * E) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 4 * Real.pi * (n : ℝ) ^ 2 * Real.sqrt n *
          Real.exp (-Real.pi * α * ((n : ℝ) / 2) ^ 2) * E := by ring

/-- Uniform $L^\infty$ bound on the high-frequency non-multiple tail series `pertTailH` for
`0 < α` and `0 < n`. -/
theorem abs_pertTailH_le {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 0 < n) (ε : Fin n → ℝ) (x : ℝ) :
    |pertTailH α ε x| ≤
      4 * Real.pi * ((n : ℝ) + 1) * Real.sqrt n *
        Real.exp (-Real.pi * α * ((n : ℝ) + 1) ^ 2) /
          (1 - Real.exp (-3 * Real.pi * α)) ^ 2 * Real.sqrt (∑ j : Fin n, ε j ^ 2) := by
  let E : ℝ := Real.sqrt (∑ j : Fin n, ε j ^ 2)
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  let fH : ℤ → ℝ := fun k ↦ if n < k.natAbs ∧ ¬ (n : ℤ) ∣ k then
    (Complex.exp (-Real.pi * α * (k : ℂ) ^ 2) * pertCoeff n ε k *
      Complex.exp (2 * Real.pi * Complex.I * k * x)).re else 0
  have hfH_summ : Summable fH := by
    refine Summable.of_norm_bounded ((summable_exp_neg_pi_mul_sq hα).mul_left (n : ℝ)) fun k ↦ ?_
    dsimp only [fH]
    split_ifs
    · rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (norm_fourier_mode_le α ε x k)
    · simp only [norm_zero]; positivity
  let g : ℤ → ℝ := fun k ↦ if n < k.natAbs then
    2 * Real.pi * (k.natAbs : ℝ) * Real.sqrt n * Real.exp (-Real.pi * α * (k : ℝ) ^ 2) * E
    else 0
  have hle_g : ∀ k : ℤ, |fH k| ≤ g k := by
    intro k
    dsimp only [fH, g]
    split_ifs with h1 h2
    · refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, cexp_gauss_eq_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hx1 : ‖Complex.exp (2 * Real.pi * Complex.I * k * x)‖ = 1 := by
        have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ) =
            Complex.I * ((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) := by push_cast; ring
        rw [harg, Complex.norm_exp_I_mul_ofReal]
      rw [hx1, mul_one]
      have hp := mul_le_mul_of_nonneg_left (norm_pertCoeff_le_of_not_dvd hn ε h1.2)
        (Real.exp_pos (-Real.pi * α * (k : ℝ) ^ 2)).le
      exact hp.trans_eq (by ring)
    · exact absurd h1.1 h2
    · rw [abs_zero]; positivity
    · simp
  let q : ℝ := Real.exp (-3 * Real.pi * α)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  let C : ℝ := 2 * Real.pi * ((n : ℝ) + 1) * Real.sqrt n *
    Real.exp (-Real.pi * α * ((n : ℝ) + 1) ^ 2) * E
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hshift_le : ∀ ℓ : ℕ, g ((ℓ + (n + 1) : ℕ) : ℤ) ≤ C * (((ℓ + 1 : ℕ) : ℝ) * q ^ ℓ) := by
    intro ℓ
    dsimp only [g, C, q]
    split_ifs with hgt
    · simp only [Int.natAbs_natCast, Int.cast_natCast]
      have hlin : ((ℓ + (n + 1) : ℕ) : ℝ) ≤ ((n : ℝ) + 1) * ((ℓ + 1 : ℕ) : ℝ) := by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        push_cast; nlinarith
      have hexp_le : Real.exp (-Real.pi * α * ((ℓ + (n + 1) : ℕ) : ℝ) ^ 2) ≤
          Real.exp (-Real.pi * α * ((n : ℝ) + 1) ^ 2) * Real.exp (-3 * Real.pi * α) ^ ℓ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hsq : ((n : ℝ) + 1) ^ 2 + 3 * (ℓ : ℝ) ≤ ((ℓ + (n + 1) : ℕ) : ℝ) ^ 2 := by
          have hℓ : (0 : ℝ) ≤ (ℓ : ℝ) ^ 2 := sq_nonneg _
          push_cast; nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ Real.pi * α)]
      have h1 := mul_le_mul hlin hexp_le (Real.exp_pos _).le (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.pi * Real.sqrt n * E)
      calc 2 * Real.pi * ((ℓ + (n + 1) : ℕ) : ℝ) * Real.sqrt n *
              Real.exp (-Real.pi * α * ((ℓ + (n + 1) : ℕ) : ℝ) ^ 2) * E
          = 2 * Real.pi * Real.sqrt n * E * (((ℓ + (n + 1) : ℕ) : ℝ) *
              Real.exp (-Real.pi * α * ((ℓ + (n + 1) : ℕ) : ℝ) ^ 2)) := by ring
        _ ≤ 2 * Real.pi * Real.sqrt n * E * ((((n : ℝ) + 1) * ((ℓ + 1 : ℕ) : ℝ)) *
              (Real.exp (-Real.pi * α * ((n : ℝ) + 1) ^ 2) * Real.exp (-3 * Real.pi * α) ^ ℓ)) := h2
        _ = 2 * Real.pi * ((n : ℝ) + 1) * Real.sqrt n *
              Real.exp (-Real.pi * α * ((n : ℝ) + 1) ^ 2) * E *
              (((ℓ + 1 : ℕ) : ℝ) * Real.exp (-3 * Real.pi * α) ^ ℓ) := by ring
    · exfalso; simp only [Int.natAbs_natCast] at hgt; omega
  obtain ⟨hq_summ, hq_le⟩ := tsum_succ_mul_pow_le hq0 hq1
  have hg_shift_summ : Summable fun ℓ : ℕ ↦ g ((ℓ + (n + 1) : ℕ) : ℤ) :=
    (hq_summ.mul_left C).of_nonneg_of_le
      (fun ℓ ↦ by dsimp only [g]; split_ifs <;> positivity) hshift_le
  have hg_nat_summ : Summable fun m : ℕ ↦ g (m : ℤ) :=
    (summable_nat_add_iff (n + 1)).mp hg_shift_summ
  have hg_pos_summ : Summable fun ℓ : ℕ ↦ g ((ℓ + 1 : ℕ) : ℤ) :=
    (summable_nat_add_iff 1).mpr hg_nat_summ
  have hg0 : g 0 = 0 := by simp [g]
  have hge : ∀ m : ℤ, g (-m) = g m := fun m ↦ by
    dsimp only [g]
    simp [Int.natAbs_neg]
  obtain ⟨hg_summ, hg_tsum⟩ := summable_and_tsum_int_of_even_zero hg0 hge hg_pos_summ
  have hpos_eq : ∑' ℓ : ℕ, g ((ℓ + 1 : ℕ) : ℤ) = ∑' ℓ : ℕ, g ((ℓ + (n + 1) : ℕ) : ℤ) := by
    have h1 : ∑' m : ℕ, g (m : ℤ) = ∑' ℓ : ℕ, g ((ℓ + 1 : ℕ) : ℤ) := by
      rw [hg_nat_summ.tsum_eq_zero_add, Nat.cast_zero, hg0, zero_add]
    have h2 : ∑' m : ℕ, g (m : ℤ) = ∑' ℓ : ℕ, g ((ℓ + (n + 1) : ℕ) : ℤ) := by
      rw [← hg_nat_summ.sum_add_tsum_nat_add (n + 1)]
      have hzero : ∑ i ∈ Finset.range (n + 1), g (i : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        dsimp only [g]
        have hnot : ¬ n < (i : ℤ).natAbs := by simp; omega
        simp only [hnot, ↓reduceIte]
      rw [hzero, zero_add]
    exact h1.symm.trans h2
  have hshift_tsum : ∑' ℓ : ℕ, g ((ℓ + (n + 1) : ℕ) : ℤ) ≤ C * (1 / (1 - q) ^ 2) := by
    calc ∑' ℓ : ℕ, g ((ℓ + (n + 1) : ℕ) : ℤ)
        ≤ ∑' ℓ : ℕ, C * (((ℓ + 1 : ℕ) : ℝ) * q ^ ℓ) :=
          hg_shift_summ.tsum_le_tsum hshift_le (hq_summ.mul_left C)
      _ = C * ∑' ℓ : ℕ, ((ℓ + 1 : ℕ) : ℝ) * q ^ ℓ := tsum_mul_left
      _ ≤ C * (1 / (1 - q) ^ 2) := mul_le_mul_of_nonneg_left hq_le hC
  rw [pertTailH_def]
  refine (abs_tsum_le_tsum_of_abs_le hfH_summ hg_summ hle_g).trans ?_
  rw [hg_tsum, hpos_eq]
  calc 2 * ∑' ℓ : ℕ, g ((ℓ + (n + 1) : ℕ) : ℤ) ≤ 2 * (C * (1 / (1 - q) ^ 2)) := by linarith
    _ = 4 * Real.pi * ((n : ℝ) + 1) * Real.sqrt n *
          Real.exp (-Real.pi * α * ((n : ℝ) + 1) ^ 2) / (1 - q) ^ 2 * E := by
        dsimp only [C]; ring

end Papers.arxiv_2305_01532

end
