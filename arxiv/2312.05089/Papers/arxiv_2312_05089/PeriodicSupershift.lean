module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Colombo, I. Sabadini, D. C. Struppa, A.
   Yger, "Analyticity and supershift with irregular sampling", arXiv:2312.05089,
   https://arxiv.org/abs/2312.05089. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05089.PeriodicAutocorrelation

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Analyticity of Periodic Regular Supershifts

Formalizes the completion of Section 3 (lines 1079–1129 of
`main.tex`) of F. Colombo, I. Sabadini, D. C. Struppa, and A. Yger,
*Analyticity and supershift with irregular sampling* (`arXiv:2312.05089`), together with the
converse direction of Conjecture 3.4 and its resolution for periodic
functions:

1. **Super-exponential Fourier decay (`\label{sect4-eq13}`–`\label{sect4-eq14}`)**:
   `summable_periodicFourierCoeff_mul_exp`, proving that for every $T$-periodic regular
   $\mathbb{C}$-supershift $\psi$ on $\mathbb{R}$ and every $R' \in \mathbb{R}$,
   $\sum_{\kappa \in \mathbb{Z}} |\gamma_\kappa| e^{R' |\kappa|} < \infty$.
2. **Theorem 3.6**:
   `periodic_regularSupershift_exists_entire`, constructing a $T$-periodic entire extension
   $F : \mathbb{C} \to \mathbb{C}$ with $F|_{\mathbb{R}} = \psi$.
3. **Entire restrictions and periodic resolution of Conjecture 3.4**:
   `regularSupershiftEntireConjecture_mpr` proves that the restriction of any entire function to
   $\mathbb{R}$ is a regular $\mathbb{C}$-supershift on $\mathbb{R}$, and
   `regularSupershiftEntireConjecture_periodic` combines it with Theorem 3.6 to resolve
   Conjecture 3.4 for every $T$-periodic function.
4. **Non-vacuity witness**:
   `periodic_regularSupershift_nonvacuity_witness`, instantiating Theorem 3.6 on the non-constant
   $2\pi$-periodic wave $\psi(a) = e^{ia}$.

## Main declarations

* `summable_periodicFourierCoeff_mul_exp`: super-exponential decay of $T$-periodic Fourier
  coefficients for periodic regular $\mathbb{C}$-supershifts.
* `periodic_regularSupershift_exists_entire`: Theorem 3.6.
* `regularSupershiftEntireConjecture_mpr`: every restriction of an entire function to $\mathbb{R}$
  is a regular $\mathbb{C}$-supershift on $\mathbb{R}$.
* `regularSupershiftEntireConjecture_periodic`: equivalence of regular $\mathbb{C}$-supershift and
  entire extendability for $T$-periodic functions.
* `periodic_regularSupershift_nonvacuity_witness`: non-vacuity witness on $\psi(a) = e^{ia}$.

## Source correspondence

In `main.tex` (`arXiv:2312.05089`):

* Section 3, Problem / Conjecture 3.4 —
  `regularSupershiftEntireConjecture_mpr`, `regularSupershiftEntireConjecture_periodic`.
* Section 3, Theorem 3.6 — `periodic_regularSupershift_exists_entire`.
* Section 3, Eqs., —
  `summable_periodicFourierCoeff_mul_exp`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators Nat NNReal

namespace Papers.arxiv_2312_05089

/-! ### 1. Super-Exponential Fourier Decay and Entire Extension of Periodic Regular Supershifts -/

/-- Exact real norm-squared identity for $\cos w + i R \sin w$ when $w, R \in \mathbb{R}$:
$\|\cos w + i R \sin w\|^2 = 1 + (R^2 - 1) \sin^2 w$. -/
private theorem norm_sq_cos_add_I_mul_sin_real (R w : ℝ) :
    ‖Complex.cos (w : ℂ) + Complex.I * (R : ℂ) * Complex.sin (w : ℂ)‖ ^ 2 =
      1 + (R ^ 2 - 1) * Real.sin w ^ 2 := by
  have hre :
      (Complex.cos (w : ℂ) + Complex.I * (R : ℂ) * Complex.sin (w : ℂ)).re = Real.cos w := by
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have him :
      (Complex.cos (w : ℂ) + Complex.I * (R : ℂ) * Complex.sin (w : ℂ)).im = R * Real.sin w := by
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  have htrig := Real.cos_sq_add_sin_sq w
  nlinarith

/-- Quadratic lower bound $(2 / \pi)^2 w^2 \le \sin^2 w$ for $|w| \le 1$ from Jordan's
inequality. -/
private theorem real_sin_sq_lower_bound {w : ℝ} (hw : |w| ≤ 1) :
    (2 / Real.pi) ^ 2 * w ^ 2 ≤ Real.sin w ^ 2 := by
  have hw_pi : |w| ≤ Real.pi / 2 := hw.trans (by linarith [Real.two_le_pi])
  have hjordan := Real.mul_abs_le_abs_sin hw_pi
  have hsq := pow_le_pow_left₀ (by positivity) hjordan 2
  simpa [mul_pow, sq_abs] using hsq

/-- Super-exponential decay of the $T$-periodic Fourier coefficients of any $T$-periodic regular
$\mathbb{C}$-supershift $\psi$ on $\mathbb{R}$: for every real number $R' \in \mathbb{R}$,
$\sum_{\kappa \in \mathbb{Z}} \|\gamma_\kappa\| e^{R' |\kappa|} < \infty$. -/
theorem summable_periodicFourierCoeff_mul_exp.{u} {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℂ}
    (hper : Function.Periodic ψ T) (hψ : IsRegularSupershift.{u} univ ψ) (R' : ℝ) :
    Summable (fun κ : ℤ ↦ ‖periodicFourierCoeff T ψ κ‖ * Real.exp (R' * |(κ : ℝ)|)) := by
  let S₀ : ℝ := Real.exp (4 * (R' + 1))
  let C₀ : ℕ := Nat.ceil (2 * Real.pi / T) + 1
  let R : ℝ := max 2 (T ^ 2 * S₀ * ((C₀ : ℝ) + 2) / 16 + 2)
  have hR_ge2 : 2 ≤ R := le_max_left _ _
  have hR_sq_sub_pos : 0 < R ^ 2 - 1 := by nlinarith
  let M : ℕ := Nat.ceil R + C₀
  have hM_ge1 : 1 ≤ M := by
    dsimp [M, C₀]
    omega
  have hM_gt_2pi : 2 * Real.pi / T < (M : ℝ) := by
    have hceil : 2 * Real.pi / T ≤ (Nat.ceil (2 * Real.pi / T) : ℝ) := Nat.le_ceil _
    have hM_ge_C₀ : (C₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_add_left C₀ (Nat.ceil R)
    dsimp [C₀] at hM_ge_C₀
    push_cast at hM_ge_C₀
    linarith
  have hM_le : (M : ℝ) ≤ R + (C₀ : ℝ) + 1 := by
    have hceil : (Nat.ceil R : ℝ) ≤ R + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    dsimp [M]
    push_cast
    linarith
  have hamp_growth :
      S₀ ≤ 1 + 16 * (R ^ 2 - 1) / ((M : ℝ) * T ^ 2) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hT2_pos : (0 : ℝ) < T ^ 2 := by positivity
    have hM_le_2R : (M : ℝ) ≤ R * ((C₀ : ℝ) + 2) := by
      have h1 : (C₀ : ℝ) ≤ R * (C₀ : ℝ) :=
        le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
      linarith
    have hstep1 : S₀ * ((M : ℝ) * T ^ 2) ≤ 16 * (R ^ 2 - 1) := by
      calc
        S₀ * ((M : ℝ) * T ^ 2)
            ≤ S₀ * ((R * ((C₀ : ℝ) + 2)) * T ^ 2) := by gcongr
        _ = 16 * (T ^ 2 * S₀ * ((C₀ : ℝ) + 2) / 16) * R := by ring
        _ ≤ 16 * (R - 2) * R := by
              have hR_ge : T ^ 2 * S₀ * ((C₀ : ℝ) + 2) / 16 + 2 ≤ R := le_max_right _ _
              nlinarith
        _ ≤ 16 * (R ^ 2 - 1) := by nlinarith
    have hdiv : S₀ ≤ 16 * (R ^ 2 - 1) / ((M : ℝ) * T ^ 2) := by
      rw [le_div_iff₀ (mul_pos hM_pos hT2_pos)]
      exact hstep1
    linarith
  obtain ⟨C, hC_pos, hbern⟩ := exists_bernstein_fourier_uniform_bound.{u} hT hper hψ R
  have hmode_bound : ∀ (κ : ℤ) (N : ℕ), 1 ≤ N → (κ = (N : ℤ) ∨ κ = -(N : ℤ)) →
      ‖periodicFourierCoeff T ψ κ‖ ^ 4 * Real.exp (4 * (R' + 1) * (N : ℝ)) ≤ C := by
    intro κ N hN hκ_pm
    let w : ℝ := 2 * Real.pi * (κ : ℝ) / ((M : ℝ) * (N : ℝ) * T)
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hw_abs : |w| = 2 * Real.pi / ((M : ℝ) * T) := by
      dsimp [w]
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos,
        abs_of_pos (by positivity : (0 : ℝ) < (M : ℝ) * (N : ℝ) * T)]
      have hκ_abs : |(κ : ℝ)| = (N : ℝ) := by
        rcases hκ_pm with rfl | rfl <;> simp
      rw [hκ_abs]
      field_simp [hN_ne, hM_ne, hT.ne']
    have hw_le1 : |w| ≤ 1 := by
      rw [hw_abs, div_le_one (by positivity)]
      have hmul := (div_lt_iff₀ hT).mp hM_gt_2pi
      linarith
    have hsin_sq := real_sin_sq_lower_bound hw_le1
    have hw_sq : w ^ 2 = 4 * Real.pi ^ 2 / ((M : ℝ) ^ 2 * T ^ 2) := by
      have hsq : |w| ^ 2 = (2 * Real.pi / ((M : ℝ) * T)) ^ 2 := congr_arg (· ^ 2) hw_abs
      rw [sq_abs] at hsq
      calc
        w ^ 2 = (2 * Real.pi / ((M : ℝ) * T)) ^ 2 := hsq
        _ = 4 * Real.pi ^ 2 / ((M : ℝ) ^ 2 * T ^ 2) := by ring
    have hsin_lower : 16 / ((M : ℝ) ^ 2 * T ^ 2) ≤ Real.sin w ^ 2 := by
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      calc
        16 / ((M : ℝ) ^ 2 * T ^ 2)
            = (2 / Real.pi) ^ 2 * (4 * Real.pi ^ 2 / ((M : ℝ) ^ 2 * T ^ 2)) := by
              field_simp [hpi_ne]
              ring
        _ = (2 / Real.pi) ^ 2 * w ^ 2 := by rw [hw_sq]
        _ ≤ Real.sin w ^ 2 := hsin_sq
    have hbern_M :
        1 + 16 * (R ^ 2 - 1) / ((M : ℝ) * T ^ 2) ≤
          (1 + (R ^ 2 - 1) * Real.sin w ^ 2) ^ M := by
      have hx_nn : 0 ≤ (R ^ 2 - 1) * Real.sin w ^ 2 :=
        mul_nonneg hR_sq_sub_pos.le (sq_nonneg _)
      have hbern_ineq :=
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ (R ^ 2 - 1) * Real.sin w ^ 2) M
      calc
        1 + 16 * (R ^ 2 - 1) / ((M : ℝ) * T ^ 2)
            = 1 + (M : ℝ) * ((R ^ 2 - 1) * (16 / ((M : ℝ) ^ 2 * T ^ 2))) := by
              field_simp [hM_ne]
        _ ≤ 1 + (M : ℝ) * ((R ^ 2 - 1) * Real.sin w ^ 2) := by gcongr
        _ ≤ (1 + (R ^ 2 - 1) * Real.sin w ^ 2) ^ M := hbern_ineq
    have hbase_sq :
        ‖Complex.cos (2 * Real.pi * (κ : ℂ) / ((M : ℂ) * (N : ℂ) * (T : ℂ))) +
          Complex.I * (R : ℂ) *
            Complex.sin (2 * Real.pi * (κ : ℂ) / ((M : ℂ) * (N : ℂ) * (T : ℂ)))‖ ^ 2 =
        1 + (R ^ 2 - 1) * Real.sin w ^ 2 := by
      have hw_c :
          2 * Real.pi * (κ : ℂ) / ((M : ℂ) * (N : ℂ) * (T : ℂ)) = (w : ℂ) := by
        dsimp [w]
        push_cast
        rfl
      rw [hw_c]
      exact norm_sq_cos_add_I_mul_sin_real R w
    have hpow_lower :
        Real.exp (4 * (R' + 1) * (N : ℝ)) ≤
          ‖Complex.cos (2 * Real.pi * (κ : ℂ) / ((M : ℂ) * (N : ℂ) * (T : ℂ))) +
            Complex.I * (R : ℂ) *
              Complex.sin (2 * Real.pi * (κ : ℂ) / ((M : ℂ) * (N : ℂ) * (T : ℂ)))‖ ^
            (2 * M * N) := by
      have h2MN : 2 * M * N = (2 * M) * N := by ring
      calc
        Real.exp (4 * (R' + 1) * (N : ℝ))
            = S₀ ^ N := by
              dsimp [S₀]
              rw [← Real.exp_nat_mul]
              ring_nf
        _ ≤ (‖Complex.cos (2 * Real.pi * (κ : ℂ) / ((M : ℂ) * (N : ℂ) * (T : ℂ))) +
              Complex.I * (R : ℂ) *
                Complex.sin (2 * Real.pi * (κ : ℂ) / ((M : ℂ) * (N : ℂ) * (T : ℂ)))‖ ^
              (2 * M)) ^ N := by
              refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ N
              rw [pow_mul, hbase_sq]
              exact hamp_growth.trans hbern_M
        _ = ‖Complex.cos (2 * Real.pi * (κ : ℂ) / ((M : ℂ) * (N : ℂ) * (T : ℂ))) +
              Complex.I * (R : ℂ) *
                Complex.sin (2 * Real.pi * (κ : ℂ) / ((M : ℂ) * (N : ℂ) * (T : ℂ)))‖ ^
              (2 * M * N) := by
              rw [← pow_mul, h2MN]
    have hκ_mem : κ ∈ Finset.Icc (-(N : ℤ)) N := by
      rw [Finset.mem_Icc]
      rcases hκ_pm with rfl | rfl
      · exact ⟨by omega, le_rfl⟩
      · exact ⟨le_rfl, by omega⟩
    have hsingle := Finset.single_le_sum
      (f := fun k : ℤ ↦
        ‖periodicFourierCoeff T ψ k‖ ^ 4 *
          ‖Complex.cos (2 * Real.pi * (k : ℂ) / ((M : ℂ) * (N : ℂ) * (T : ℂ))) +
            Complex.I * (R : ℂ) *
              Complex.sin (2 * Real.pi * (k : ℂ) / ((M : ℂ) * (N : ℂ) * (T : ℂ)))‖ ^
            (2 * M * N))
      (fun k _ ↦ by positivity) hκ_mem
    calc
      ‖periodicFourierCoeff T ψ κ‖ ^ 4 * Real.exp (4 * (R' + 1) * (N : ℝ))
          ≤ ‖periodicFourierCoeff T ψ κ‖ ^ 4 *
              ‖Complex.cos (2 * Real.pi * (κ : ℂ) / ((M : ℂ) * (N : ℂ) * (T : ℂ))) +
                Complex.I * (R : ℂ) *
                  Complex.sin (2 * Real.pi * (κ : ℂ) / ((M : ℂ) * (N : ℂ) * (T : ℂ)))‖ ^
                (2 * M * N) := by gcongr
      _ ≤ C := hsingle.trans (hbern M N hM_ge1 hN)
  let B_all : ℝ := max ‖periodicFourierCoeff T ψ 0‖ (C + 1)
  have hB_all_pos : 0 < B_all := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hκ_all : ∀ κ : ℤ,
      ‖periodicFourierCoeff T ψ κ‖ * Real.exp (R' * |(κ : ℝ)|) ≤
        B_all * Real.exp (-|(κ : ℝ)|) := by
    intro κ
    have h_R1 : ‖periodicFourierCoeff T ψ κ‖ * Real.exp ((R' + 1) * |(κ : ℝ)|) ≤ B_all := by
      rcases lt_trichotomy κ 0 with hneg | rfl | hpos
      · obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, 1 ≤ N ∧ κ = -(N : ℤ) :=
          ⟨(-κ).toNat, by omega, by omega⟩
        have hκ_abs : |(κ : ℝ)| = (N : ℝ) := by rw [hN_eq.2]; simp
        rw [hκ_abs]
        have h4 := hmode_bound κ N hN_eq.1 (Or.inr hN_eq.2)
        have hpow4 :
            (‖periodicFourierCoeff T ψ κ‖ * Real.exp ((R' + 1) * (N : ℝ))) ^ 4 ≤ B_all ^ 4 := by
          calc
            (‖periodicFourierCoeff T ψ κ‖ * Real.exp ((R' + 1) * (N : ℝ))) ^ 4
                = ‖periodicFourierCoeff T ψ κ‖ ^ 4 * Real.exp (4 * (R' + 1) * (N : ℝ)) := by
                  rw [mul_pow, ← Real.exp_nat_mul]
                  ring_nf
            _ ≤ C := h4
            _ ≤ C + 1 := by linarith
            _ ≤ B_all := le_max_right _ _
            _ ≤ B_all ^ 4 :=
                  le_self_pow₀
                    (by linarith [le_max_right ‖periodicFourierCoeff T ψ 0‖ (C + 1)])
                    (by decide)
        exact (pow_le_pow_iff_left₀ (by positivity) hB_all_pos.le (by decide)).mp hpow4
      · simp only [Int.cast_zero, abs_zero, mul_zero, Real.exp_zero, mul_one]
        exact le_max_left _ _
      · obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, 1 ≤ N ∧ κ = (N : ℤ) :=
          ⟨κ.toNat, by omega, by omega⟩
        have hκ_abs : |(κ : ℝ)| = (N : ℝ) := by rw [hN_eq.2]; simp
        rw [hκ_abs]
        have h4 := hmode_bound κ N hN_eq.1 (Or.inl hN_eq.2)
        have hpow4 :
            (‖periodicFourierCoeff T ψ κ‖ * Real.exp ((R' + 1) * (N : ℝ))) ^ 4 ≤ B_all ^ 4 := by
          calc
            (‖periodicFourierCoeff T ψ κ‖ * Real.exp ((R' + 1) * (N : ℝ))) ^ 4
                = ‖periodicFourierCoeff T ψ κ‖ ^ 4 * Real.exp (4 * (R' + 1) * (N : ℝ)) := by
                  rw [mul_pow, ← Real.exp_nat_mul]
                  ring_nf
            _ ≤ C := h4
            _ ≤ C + 1 := by linarith
            _ ≤ B_all := le_max_right _ _
            _ ≤ B_all ^ 4 :=
                  le_self_pow₀
                    (by linarith [le_max_right ‖periodicFourierCoeff T ψ 0‖ (C + 1)])
                    (by decide)
        exact (pow_le_pow_iff_left₀ (by positivity) hB_all_pos.le (by decide)).mp hpow4
    calc
      ‖periodicFourierCoeff T ψ κ‖ * Real.exp (R' * |(κ : ℝ)|)
          = (‖periodicFourierCoeff T ψ κ‖ * Real.exp ((R' + 1) * |(κ : ℝ)|)) *
              Real.exp (-|(κ : ℝ)|) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring
      _ ≤ B_all * Real.exp (-|(κ : ℝ)|) :=
            mul_le_mul_of_nonneg_right h_R1 (Real.exp_pos _).le
  have hgeom_nat : Summable (fun n : ℕ ↦ Real.exp (-(n : ℝ))) := by
    have hlt1 : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hs := summable_geometric_of_lt_one (Real.exp_pos _).le hlt1
    convert hs using 1
    ext n
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hgeom_int : Summable (fun κ : ℤ ↦ Real.exp (-|(κ : ℝ)|)) :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨by simpa using hgeom_nat, by simpa using hgeom_nat⟩
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hκ_all (hgeom_int.mul_left B_all)

/-- Every $T$-periodic continuous regular $\mathbb{C}$-supershift $\psi : \mathbb{R} \to \mathbb{C}$
with $T > 0$ extends to a $T$-periodic entire function $F : \mathbb{C} \to \mathbb{C}$ satisfying
$F(a) = \psi(a)$ for all $a \in \mathbb{R}$. -/
theorem periodic_regularSupershift_exists_entire.{u} {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℂ}
    (hper : Function.Periodic ψ T) (hψ : IsRegularSupershift.{u} univ ψ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ Function.Periodic F T ∧ ∀ a : ℝ, F a = ψ a := by
  have hψ_cont : Continuous ψ := continuousOn_univ.mp hψ.continuousOn_ψ
  let F : ℂ → ℂ := fun z ↦
    ∑' κ : ℤ,
      periodicFourierCoeff T ψ κ *
        Complex.exp (2 * Real.pi * Complex.I * (κ : ℂ) * z / (T : ℂ))
  refine ⟨F, ?_, ?_, ?_⟩
  · intro z₀
    let R₀ : ℝ := ‖z₀‖ + 1
    let R' : ℝ := 2 * Real.pi * R₀ / T + 1
    have hsumm_u := summable_periodicFourierCoeff_mul_exp.{u} hT hper hψ R'
    have hdiff_on : DifferentiableOn ℂ F (Metric.ball z₀ 1) := by
      refine Complex.differentiableOn_tsum_of_summable_norm hsumm_u
        (fun κ ↦ (by fun_prop : Differentiable ℂ fun z : ℂ ↦
          periodicFourierCoeff T ψ κ *
            Complex.exp (2 * Real.pi * Complex.I * (κ : ℂ) * z / (T : ℂ))).differentiableOn)
        Metric.isOpen_ball fun κ z hz ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hz_le : ‖z‖ ≤ R₀ := by
        calc
          ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖z₀‖ := by linarith
          _ = R₀ := add_comm _ _
      rw [norm_mul, Complex.norm_exp]
      gcongr
      calc
        (2 * Real.pi * Complex.I * (κ : ℂ) * z / (T : ℂ)).re
            ≤ ‖2 * Real.pi * Complex.I * (κ : ℂ) * z / (T : ℂ)‖ := Complex.re_le_norm _
        _ = 2 * Real.pi * |(κ : ℝ)| * ‖z‖ / T := by
              rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I,
                mul_one, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos hT]
        _ ≤ 2 * Real.pi * |(κ : ℝ)| * R₀ / T := by gcongr
        _ ≤ R' * |(κ : ℝ)| := by
              have hle : 2 * Real.pi * R₀ / T ≤ R' := by
                dsimp [R']
                linarith
              calc
                2 * Real.pi * |(κ : ℝ)| * R₀ / T
                    = (2 * Real.pi * R₀ / T) * |(κ : ℝ)| := by ring
                _ ≤ R' * |(κ : ℝ)| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    exact hdiff_on.differentiableAt (Metric.ball_mem_nhds z₀ zero_lt_one)
  · intro z
    dsimp [F]
    refine tsum_congr fun κ ↦ ?_
    have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    have hexp :
        2 * Real.pi * Complex.I * (κ : ℂ) * (z + (T : ℂ)) / (T : ℂ) =
        2 * Real.pi * Complex.I * (κ : ℂ) * z / (T : ℂ) +
          (κ : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hT_ne]
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · intro a
    have hsumm_norm : Summable (fun κ : ℤ ↦ ‖periodicFourierCoeff T ψ κ‖) := by
      simpa using summable_periodicFourierCoeff_mul_exp.{u} hT hper hψ 0
    exact (hasSum_periodicFourierCoeff_mul_exp hT hψ_cont hper hsumm_norm a).tsum_eq

/-! ### 2. Entire Restrictions and Periodic Equivalence for the Entire-Extension Conjecture -/

/-- If a function $\psi : \mathbb{R} \to \mathbb{C}$ is the restriction to $\mathbb{R}$ of an
entire function $F : \mathbb{C} \to \mathbb{C}$, then $\psi$ is a regular $\mathbb{C}$-supershift
on $\mathbb{R}$. -/
theorem regularSupershiftEntireConjecture_mpr.{u} {ψ : ℝ → ℂ}
    (h : ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ a : ℝ, F a = ψ a) :
    IsRegularSupershift.{u} univ ψ := by
  obtain ⟨F, hF, hF_eq⟩ := h
  have hψ_eq : ψ = fun a : ℝ ↦ F a := funext fun a ↦ (hF_eq a).symm
  rw [hψ_eq]
  have htcsp_single : ∀ {ε : ℕ → ℝ}, IsNullOffsetSeq ε →
      ∀ K ⊆ supershiftDomain univ, IsCompact K →
        TendstoUniformlyOn
          (fun n (p : ℝ × ℝ) ↦
            ∑ ν : Fin (n + 2), regularCoeff n ν p.1 * F ((p.2 + regularFreq ε n ν : ℝ) : ℂ))
          (fun p ↦ F ((p.1 + p.2 : ℝ) : ℂ)) atTop K := fun {ε} hε K hKA hK ↦ by
    have htcsp := (entire_restriction_regular_hasTCSP hε hF).2.2.2.2.2 K hKA hK
    simpa only [smul_eq_mul] using show
      TendstoUniformlyOn
        (fun n (p : ℝ × ℝ) ↦
          ∑ ν : Fin (n + 2), regularCoeff n ν p.1 • F ((p.2 + regularFreq ε n ν : ℝ) : ℂ))
        (fun p ↦ F ((p.1 + p.2 : ℝ) : ℂ)) atTop K from htcsp
  refine
    { isOpen_A := isOpen_univ
      ordConnected_A := ordConnected_univ
      length_gt_two := ⟨0, mem_univ _, 3, mem_univ _, by norm_num⟩
      continuousOn_ψ := (hF.continuous.comp Complex.continuous_ofReal).continuousOn
      tcsp_single := htcsp_single
      tcsp_uniform := fun {ι} {ε} hε_mem hε_unif K hKA hK ↦ ?_ }
  classical
  by_contra hnot
  simp only [Metric.tendstoUniformlyOn_iff, Filter.eventually_atTop] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hbad⟩ := hnot
  let P : ℕ → Prop := fun n ↦
    ∃ i : ι, ∃ p ∈ K,
      δ ≤ dist (F ((p.1 + p.2 : ℝ) : ℂ))
        (∑ ν : Fin (n + 2), regularCoeff n ν p.1 * F ((p.2 + regularFreq (ε i) n ν : ℝ) : ℂ))
  let ε' : ℕ → ℝ := fun n ↦ if hP : P n then ε hP.choose n else 0
  have hε'_null : IsNullOffsetSeq ε' := by
    refine ⟨fun n ↦ ?_, ?_⟩
    · dsimp only [ε']
      split_ifs with hP
      · exact hε_mem hP.choose n
      · exact ⟨le_rfl, zero_lt_one⟩
    · rw [Metric.tendsto_atTop]
      intro η hη
      have hu := Metric.tendstoUniformlyOn_iff.mp hε_unif η hη
      rw [Filter.eventually_atTop] at hu
      obtain ⟨N₀, hN₀⟩ := hu
      refine ⟨N₀, fun n hn ↦ ?_⟩
      dsimp only [ε']
      split_ifs with hP
      · rw [dist_comm]
        exact hN₀ n hn hP.choose (mem_univ _)
      · simpa using hη
  have hsingle := Metric.tendstoUniformlyOn_iff.mp (htcsp_single hε'_null K hKA hK) δ hδ
  rw [Filter.eventually_atTop] at hsingle
  obtain ⟨N₀, hN₀⟩ := hsingle
  obtain ⟨n, hn, q, hq, hge⟩ := hbad N₀
  have hPn : P n := ⟨q.1, q.2, hq.2, hge⟩
  have hε'_eq : ε' n = ε hPn.choose n := dite_eq_left hPn
  obtain ⟨p, hpK, hp_ge⟩ := hPn.choose_spec
  have hlt := hN₀ n hn p hpK
  have hsum_eq :
      (∑ ν : Fin (n + 2), regularCoeff n ν p.1 * F ((p.2 + regularFreq ε' n ν : ℝ) : ℂ)) =
      ∑ ν : Fin (n + 2),
        regularCoeff n ν p.1 * F ((p.2 + regularFreq (ε hPn.choose) n ν : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    simp only [regularFreq_def, hε'_eq]
  rw [hsum_eq] at hlt
  exact not_lt_of_ge hp_ge hlt

/-- Resolution of the entire-extension conjecture for periodic functions: for any $T > 0$ and any
$T$-periodic function $\psi : \mathbb{R} \to \mathbb{C}$, $\psi$ is a regular
$\mathbb{C}$-supershift on $\mathbb{R}$ if and only if $\psi$ is the restriction to $\mathbb{R}$
of an entire function $F : \mathbb{C} \to \mathbb{C}$. -/
theorem regularSupershiftEntireConjecture_periodic.{u} {T : ℝ} (hT : 0 < T) {ψ : ℝ → ℂ}
    (hper : Function.Periodic ψ T) :
    IsRegularSupershift.{u} univ ψ ↔
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ a : ℝ, F a = ψ a :=
  ⟨fun hψ ↦
    let ⟨F, hF, _, hF_eq⟩ := periodic_regularSupershift_exists_entire.{u} hT hper hψ
    ⟨F, hF, hF_eq⟩,
   regularSupershiftEntireConjecture_mpr.{u}⟩

/-! ### 3. Concrete Non-Vacuity Witness on $\psi(a) = e^{ia}$ -/

/-- Non-vacuity witness for the periodic entire-extension theorem: for $T = 2\pi$ and the
non-constant $2\pi$-periodic wave $\psi(a) = e^{i a}$, all hypotheses of
`periodic_regularSupershift_exists_entire` hold jointly and yield a $2\pi$-periodic entire
extension $F : \mathbb{C} \to \mathbb{C}$ with $F|_{\mathbb{R}} = \psi$. -/
theorem periodic_regularSupershift_nonvacuity_witness.{u} :
    let T : ℝ := 2 * Real.pi
    let ψ : ℝ → ℂ := fun a ↦ Complex.exp (Complex.I * (a : ℂ))
    0 < T ∧ Function.Periodic ψ T ∧ IsRegularSupershift.{u} univ ψ ∧ ψ 0 ≠ ψ Real.pi ∧
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ Function.Periodic F T ∧ ∀ a : ℝ, F a = ψ a := by
  dsimp only
  have hT : 0 < 2 * Real.pi := Real.two_pi_pos
  have hper : Function.Periodic (fun a : ℝ ↦ Complex.exp (Complex.I * (a : ℂ))) (2 * Real.pi) := by
    intro a
    dsimp only
    have hexp :
        Complex.I * ((a + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (a : ℂ) + 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hreg : IsRegularSupershift.{u} univ (fun a : ℝ ↦ Complex.exp (Complex.I * (a : ℂ))) :=
    regularSupershiftEntireConjecture_mpr.{u}
      ⟨fun z ↦ Complex.exp (Complex.I * z), by fun_prop, fun _ ↦ rfl⟩
  have hne :
      Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) ≠ Complex.exp (Complex.I * (Real.pi : ℂ)) := by
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_comm, Complex.exp_pi_mul_I]
    norm_num
  exact ⟨hT, hper, hreg, hne, periodic_regularSupershift_exists_entire.{u} hT hper hreg⟩

end Papers.arxiv_2312_05089
