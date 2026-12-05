module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "The resolvent kernel on the discrete circle and twisted cosecant sums",
   arXiv:2305.00202, https://arxiv.org/abs/2305.00202, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128454. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Papers.arxiv_2305_00202.MultiplicativeTwist

import Mathlib.Analysis.Analytic.Polynomial
import Papers.arxiv_2305_00202.DoubleArgumentEvaluations
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.DirichletCharacter.Quadratic

/-!
# Double-Argument Secant L-Functions, Cotangent Identities, and Beta-Differentiation

Formalizes Section 6 double-argument secant $L$-functions (`lines 1056–1069`), Section 7.1
cotangent binomial identities (`lines 1088–1106`), Section 7.2 shifted spectral $L$-function
$\beta$-differentiation (`lines 1107–1136`), and joint intended-domain witnesses modulo `5`
and `4` of Jorgenson–Karlsson–Smajlović (`arXiv:2305.00202`).

## Main declarations

* **Double-argument secant `L`-function & statement discrepancy**: `doubleArgSecSpectralRat`,
  `doubleArgSecSpectralRat_def`, `hasSum_doubleArgSpectralL`, `hasSum_doubleArgSpectralL_mul`,
  `meromorphic_doubleArgSecSpectralRat`, `not_doubleArgSecSpectralL_literal`.
* **Cotangent identity & `β`-differentiation**: `twistedCotSum_even_pow`,
  `not_twistedCotSum_even_pow_const_one`, `hasSum_shiftedSpectralL`,
  `hasDerivAt_shiftedSpectralL_zero`.
* **Joint intended-domain witnesses**: `exists_even_primitive_dirichlet_mod_five_witness`,
  `exists_odd_primitive_dirichlet_mod_four_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2305_00202

noncomputable section

open Filter Metric
open scoped Polynomial Topology

private lemma sum_dirichlet_mul_avg_cexp {m : ℕ} [NeZero m] {ψ : DirichletCharacter ℂ m}
    (hψ : ψ.IsPrimitive) (S : Finset ℕ) (f : ℕ → ℂ) :
    ∑ r ∈ Finset.range m, ψ r * ((m : ℂ)⁻¹ * ∑ j ∈ S,
        f j * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ))) =
      (gaussSum ψ ZMod.stdAddChar / (m : ℂ)) * ∑ j ∈ S, star (ψ j) * f j := by
  simp_rw [mul_left_comm (ψ _), ← Finset.mul_sum]
  have hcomm : ∑ r ∈ Finset.range m, ψ r * ∑ j ∈ S,
      f j * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)) =
      ∑ j ∈ S, f j * ∑ r ∈ Finset.range m,
        ψ r * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hcomm]
  calc (m : ℂ)⁻¹ * ∑ j ∈ S, f j * ∑ r ∈ Finset.range m,
        ψ r * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ))
      = (m : ℂ)⁻¹ * ∑ j ∈ S, f j * (star (ψ j) * gaussSum ψ ZMod.stdAddChar) := by
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sum_dirichlet_cexp_eq_mul_gaussSum hψ j]
    _ = (gaussSum ψ ZMod.stdAddChar / (m : ℂ)) * ∑ j ∈ S, star (ψ j) * f j := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring


/-! ### Section 4: Double-Argument Secant $L$-Function Corollary (`lines 1056–1069`) -/

section DoubleArgSecantL

/-- Rational generating function `\hat{F}_{m,χ}(s)` for the double-argument secant spectral
$L$-values (`line 1065`). -/
def doubleArgSecSpectralRat (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) (s : ℂ) : ℂ :=
  -((m : ℂ) / gaussSum (star χ) ZMod.stdAddChar) *
    ∑ r ∈ Finset.range m, star (χ r) *
      (((Polynomial.Chebyshev.U ℂ ((m : ℤ) - (r : ℤ) - 1)).eval s +
          (Polynomial.Chebyshev.U ℂ ((r : ℤ) - 1)).eval s) /
        ((Polynomial.Chebyshev.T ℂ (m : ℤ)).eval s - 1))

/-- Definitional unfolding of `Papers.arxiv_2305_00202.doubleArgSecSpectralRat`. -/
theorem doubleArgSecSpectralRat_def (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) (s : ℂ) :
    doubleArgSecSpectralRat m χ s =
      -((m : ℂ) / gaussSum (star χ) ZMod.stdAddChar) *
        ∑ r ∈ Finset.range m, star (χ r) *
          (((Polynomial.Chebyshev.U ℂ ((m : ℤ) - (r : ℤ) - 1)).eval s +
              (Polynomial.Chebyshev.U ℂ ((r : ℤ) - 1)).eval s) /
            ((Polynomial.Chebyshev.T ℂ (m : ℤ)).eval s - 1)) := rfl

private lemma doubleArgSecSpectralRat_eq_sum_doubleSecGenRat (m : ℕ) [NeZero m]
    (χ : DirichletCharacter ℂ m) (s : ℂ) :
    doubleArgSecSpectralRat m χ s =
      -((m : ℂ) / gaussSum (star χ) ZMod.stdAddChar) *
        ∑ r ∈ Finset.range m, star (χ r) * doubleSecGenRat m r 0 s := by
  rw [doubleArgSecSpectralRat_def]; congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [doubleSecGenRat_eq_chebyshev, remMod_of_lt (Finset.mem_range.mp hr)]
  simp

private lemma doubleArgSpectralL_zero_eq_zero {m : ℕ} [NeZero m] (hm : 1 < m)
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) :
    doubleArgSpectralL m χ 0 = 0 := by
  rw [doubleArgSpectralL_def]
  simp only [pow_zero, mul_one]
  have hne : χ ≠ 1 := fun h1 ↦ by
    rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at hχ
    omega
  have h0 : χ ((0 : ℕ) : ZMod m) = 0 := by simpa using χ.map_zero' (by omega)
  have hsum := DirichletCharacter.sum_range_eq_zero_of_ne_one χ hne
  rwa [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m), h0, zero_add]
    at hsum

private lemma sum_star_dirichlet_mul_doubleArgSecSum {m : ℕ} [NeZero m] (hm : 1 < m)
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (n : ℕ) :
    ∑ r ∈ Finset.range m, star (χ r) * doubleArgSecSum m r 0 n =
      (gaussSum (star χ) ZMod.stdAddChar / (m : ℂ)) * doubleArgSpectralL m χ n := by
  have hprim : (star χ).IsPrimitive := star_dirichlet_isPrimitive hχ
  have h0 : χ ((0 : ℕ) : ZMod m) = 0 := by simpa using χ.map_zero' (by omega)
  simp_rw [doubleArgSecSum_def, add_zero, Int.cast_natCast,
    show ∀ r : ℕ, star (χ r) = (star χ) r from fun _ ↦ rfl]
  rw [sum_dirichlet_mul_avg_cexp hprim, doubleArgSpectralL_def, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m), MulChar.star_apply, star_star, h0,
    zero_mul, zero_add]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MulChar.star_apply, star_star]

/-- **Repaired double-argument secant `L`-function generating series** (`lines 1056–1069`):
for `1 < m` (`[NeZero m]`), `¬ 4 ∣ m`, primitive `χ`, and `‖s‖ < |cos(2jπ/m)|` (`0 ≤ j < m`),
`∑_{n=0}^∞ doubleArgSpectralL m χ (n + 1) * s^n = doubleArgSecSpectralRat m χ s`. -/
theorem hasSum_doubleArgSpectralL {m : ℕ} [NeZero m] (hm : 1 < m) (hm4 : ¬ 4 ∣ m)
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) {s : ℂ}
    (hs : ∀ j ∈ Finset.range m, ‖s‖ < |Real.cos (2 * (j : ℝ) * Real.pi / m)|) :
    HasSum (fun n : ℕ ↦ doubleArgSpectralL m χ (n + 1) * s ^ n)
      (doubleArgSecSpectralRat m χ s) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hτ : gaussSum (star χ) ZMod.stdAddChar ≠ 0 :=
    gaussSum_stdAddChar_ne_zero (star_dirichlet_isPrimitive hχ)
  have h0 : 4 ∣ m → ∀ k : ℤ, (k : ℝ) ≠ 0 := fun hd ↦ absurd hd hm4
  have h2 : m % 4 = 2 → ∀ k : ℤ, (k : ℝ) ≠ 0 - 1 / 2 := fun _ k hk ↦ by
    have hk2 : (2 * k : ℤ) = -1 := by
      exact_mod_cast show ((2 * k : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) by push_cast; linarith
    omega
  have hodd : ¬ Even m → ∀ k : ℤ, (k : ℝ) ≠ 2 * 0 - 1 / 2 := fun _ k hk ↦ by
    have hk2 : (2 * k : ℤ) = -1 := by
      exact_mod_cast show ((2 * k : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) by push_cast; linarith
    omega
  have hterm (r : ℕ) (_ : r ∈ Finset.range m) :
      HasSum (fun n : ℕ ↦ star (χ r) * -(doubleArgSecSum m r 0 (n + 1) * s ^ n))
        (star (χ r) * doubleSecGenRat m r 0 s) :=
    (hasSum_doubleSecGenRat (by omega : 1 ≤ m) r h0 h2 hodd
      (by simpa only [add_zero] using hs)).mul_left (star (χ r))
  have hsum := (hasSum_sum hterm).mul_left (-((m : ℂ) / gaussSum (star χ) ZMod.stdAddChar))
  rw [← doubleArgSecSpectralRat_eq_sum_doubleSecGenRat] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hcof : ∀ r : ℕ, star (χ r) * -(doubleArgSecSum m r 0 (n + 1) * s ^ n) =
      (-s ^ n) * (star (χ r) * doubleArgSecSum m r 0 (n + 1)) := fun r ↦ by ring
  simp_rw [hcof, ← Finset.mul_sum, sum_star_dirichlet_mul_doubleArgSecSum hm hχ (n + 1)]
  field_simp [hm0, hτ]

/-- Shifted version of `hasSum_doubleArgSpectralL` starting at index `n = 0` (`line 1060`):
`∑_{n=0}^∞ doubleArgSpectralL m χ n * s^n = s * doubleArgSecSpectralRat m χ s`. -/
theorem hasSum_doubleArgSpectralL_mul {m : ℕ} [NeZero m] (hm : 1 < m) (hm4 : ¬ 4 ∣ m)
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) {s : ℂ}
    (hs : ∀ j ∈ Finset.range m, ‖s‖ < |Real.cos (2 * (j : ℝ) * Real.pi / m)|) :
    HasSum (fun n : ℕ ↦ doubleArgSpectralL m χ n * s ^ n)
      (s * doubleArgSecSpectralRat m χ s) := by
  have hshift := (hasSum_doubleArgSpectralL hm hm4 hχ hs).mul_left s
  rw [← hasSum_nat_add_iff' 1]
  have h0 : doubleArgSpectralL m χ 0 * s ^ 0 = 0 := by
    rw [doubleArgSpectralL_zero_eq_zero hm hχ, zero_mul]
  rw [Finset.sum_range_one, h0, sub_zero]
  refine hshift.congr_fun fun n ↦ ?_
  rw [pow_succ']; ring

/-- Global meromorphy of `doubleArgSecSpectralRat m χ` on `ℂ` (`lines 1067–1068`). -/
theorem meromorphic_doubleArgSecSpectralRat (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) :
    Meromorphic (doubleArgSecSpectralRat m χ) := by
  rw [show doubleArgSecSpectralRat m χ = fun s ↦ -((m : ℂ) / gaussSum (star χ) ZMod.stdAddChar) *
      ∑ r ∈ Finset.range m, star (χ r) *
        (((Polynomial.Chebyshev.U ℂ ((m : ℤ) - (r : ℤ) - 1)).eval s +
            (Polynomial.Chebyshev.U ℂ ((r : ℤ) - 1)).eval s) /
          ((Polynomial.Chebyshev.T ℂ (m : ℤ)).eval s - 1)) from
    funext (doubleArgSecSpectralRat_def m χ)]
  intro s
  refine (MeromorphicAt.const _ s).mul (MeromorphicAt.fun_sum fun r _ ↦ ?_)
  have hnum : AnalyticAt ℂ (fun w : ℂ ↦
      (Polynomial.Chebyshev.U ℂ ((m : ℤ) - (r : ℤ) - 1)).eval w +
        (Polynomial.Chebyshev.U ℂ ((r : ℤ) - 1)).eval w) s :=
    (analyticAt_id.aeval_polynomial _).add (analyticAt_id.aeval_polynomial _)
  have hden : AnalyticAt ℂ (fun w : ℂ ↦ (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval w - 1) s :=
    (analyticAt_id.aeval_polynomial _).sub analyticAt_const
  exact (MeromorphicAt.const _ s).mul (hnum.meromorphicAt.div hden.meromorphicAt)

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma quadraticChar_mod5_isPrimitive :
    DirichletCharacter.IsPrimitive ((quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)) := by
  rw [DirichletCharacter.isPrimitive_def]
  simpa only [DirichletCharacter.changeLevel_self] using
    DirichletCharacter.conductor_changeLevel_quadraticChar (p := 5) (R := ℂ) (N := 5)
      (by simp) (by decide) (dvd_refl 5)

private lemma quadraticChar_mod5_vals :
    quadraticChar (ZMod 5) (0 : ZMod 5) = 0 ∧
      quadraticChar (ZMod 5) (1 : ZMod 5) = 1 ∧
      quadraticChar (ZMod 5) (2 : ZMod 5) = -1 ∧
      quadraticChar (ZMod 5) (3 : ZMod 5) = -1 ∧
      quadraticChar (ZMod 5) (4 : ZMod 5) = 1 := by
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have h2_ne0 : (2 : ZMod 5) ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h; change 2 = 0 at hv; omega
  have h3_ne0 : (3 : ZMod 5) ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h; change 3 = 0 at hv; omega
  have h4_eq : (4 : ZMod 5) = (2 : ZMod 5) ^ 2 := by norm_num
  have h2_sq : (2 : ZMod 5) ^ 2 ≠ 1 := fun h ↦ by
    have hv := congrArg ZMod.val h; change 4 = 1 at hv; omega
  have h3_sq : (3 : ZMod 5) ^ 2 ≠ 1 := fun h ↦ by
    have hv := congrArg ZMod.val h; change 4 = 1 at hv; omega
  refine ⟨MulChar.map_zero _, MulChar.map_one _, ?_, ?_, ?_⟩
  · rw [quadraticChar_eq_pow_of_char_ne_two hchar h2_ne0, ZMod.card, show 5 / 2 = 2 by rfl]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h h2_sq
  · rw [quadraticChar_eq_pow_of_char_ne_two hchar h3_ne0, ZMod.card, show 5 / 2 = 2 by rfl]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h h3_sq
  · rw [h4_eq, quadraticChar_sq_one' h2_ne0]

private lemma doubleArgSecSpectralRat_mod5_zero :
    doubleArgSecSpectralRat 5 ((quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)) 0 =
      20 / gaussSum (star ((quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)))
        ZMod.stdAddChar := by
  let χ₅ : DirichletCharacter ℂ 5 := (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)
  rw [doubleArgSecSpectralRat_def]
  have hT5 : (Polynomial.Chebyshev.T ℂ ((5 : ℕ) : ℤ)).eval 0 = 0 :=
    Polynomial.Chebyshev.T_eval_zero_of_odd (R := ℂ) (by decide)
  have hU : ∀ k : ℤ, (Polynomial.Chebyshev.U ℂ k).eval (0 : ℂ) =
      if Even k then ((k / 2).negOnePow : ℂ) else 0 := fun k ↦ by
    rw [Polynomial.Chebyshev.U_eval_zero]; split_ifs
    · rfl
    · simp
  have hstar : ∀ r : ℕ,
      star (((quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)) r) =
        ((quadraticChar (ZMod 5) (r : ZMod 5) : ℤ) : ℂ) :=
    fun r ↦ by simp
  simp_rw [hT5, hU, hstar, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  obtain ⟨hv0, hv1, hv2, hv3, hv4⟩ := quadraticChar_mod5_vals
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hv0, hv1, hv2, hv3, hv4, Int.cast_zero,
    Int.cast_one, Int.cast_neg]
  norm_num [Int.even_iff]; ring

/-- **Erratum (`lines 1060–1065`)**: disproves `∑_{n=0}^∞ doubleArgSpectralL m χ n * s^n =
doubleArgSecSpectralRat m χ s` near `s = 0` (even for `χ.Even`), witnessed at `m = 5`,
`χ₅ = (·/5)`, `s = 0`. -/
theorem not_doubleArgSecSpectralL_literal :
    ¬ (∀ (m : ℕ) [NeZero m], 1 < m → ¬ 4 ∣ m → ∀ (χ : DirichletCharacter ℂ m),
      χ.IsPrimitive → χ.Even → ∀ (s : ℂ),
        (∀ j ∈ Finset.range m, ‖s‖ < |Real.cos (2 * (j : ℝ) * Real.pi / m)|) →
        HasSum (fun n : ℕ ↦ doubleArgSpectralL m χ n * s ^ n)
          (doubleArgSecSpectralRat m χ s)) := by
  intro h
  let χ₅ : DirichletCharacter ℂ 5 := (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)
  have hχ₅_prim : χ₅.IsPrimitive := quadraticChar_mod5_isPrimitive
  have hχ₅_even : χ₅.Even := by
    rw [DirichletCharacter.Even, show (-1 : ZMod 5) = (4 : ZMod 5) by
      rw [← add_left_inj (1 : ZMod 5), neg_add_cancel]
      norm_num; exact (ZMod.natCast_self 5).symm]
    simp [χ₅, quadraticChar_mod5_vals.2.2.2.2]
  have hs0 : ∀ j ∈ Finset.range 5, ‖(0 : ℂ)‖ < |Real.cos (2 * (j : ℝ) * Real.pi / 5)| := by
    intro j hj; rw [Finset.mem_range] at hj; rw [norm_zero, abs_pos]
    have h41 : 4 * j ≠ 5 := by omega
    have h43 : 4 * j ≠ 3 * 5 := by interval_cases j <;> norm_num
    exact cos_two_mul_div_ne_zero hj h41 h43
  have hlit := h 5 (by norm_num) (by decide) χ₅ hχ₅_prim hχ₅_even 0 hs0
  have h0 : HasSum (fun n : ℕ ↦ doubleArgSpectralL 5 χ₅ n * (0 : ℂ) ^ n)
      (doubleArgSpectralL 5 χ₅ 0) := by
    simpa using hasSum_single (0 : ℕ) (f := fun n : ℕ ↦ doubleArgSpectralL 5 χ₅ n * (0 : ℂ) ^ n)
      fun _ hn ↦ by rw [zero_pow hn, mul_zero]
  have heq := (h0.unique hlit).symm
  rw [doubleArgSpectralL_zero_eq_zero (by norm_num) hχ₅_prim, doubleArgSecSpectralRat_mod5_zero]
    at heq
  have hτ : gaussSum (star χ₅) ZMod.stdAddChar ≠ 0 :=
    gaussSum_stdAddChar_ne_zero (star_dirichlet_isPrimitive hχ₅_prim)
  exact div_ne_zero (by norm_num) hτ heq

end DoubleArgSecantL

/-! ### Section 5: Section 7.1 Cotangent Binomial Identity (`lines 1098–1102`) -/

section CotangentBinomial

/-- **Repaired Section 7.1 cotangent binomial identity** (`lines 1098–1101`):
for `1 ≤ m`, `r : ℤ`, `β ∉ ℤ`, and `n : ℕ`,
`m⁻¹ ∑_{j=0}^{m-1} cot^{2n}((j+β)π/m) e^{2π i r j / m} = ∑_{k=0}^n C(n,k) (-1)^{n-k} C_{m,r}(β, k)`
using the true value `twistedCosecSum m r β 0` at `k = 0`. -/
theorem twistedCotSum_even_pow {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {β : ℝ}
    (hβ : ∀ k : ℤ, (k : ℝ) ≠ β) (n : ℕ) :
    (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
        ((Real.cot (((j : ℝ) + β) * Real.pi / m) : ℝ) : ℂ) ^ (2 * n) *
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) * twistedCosecSum m r β k := by
  have hcot (j : ℕ) : ((Real.cot (((j : ℝ) + β) * Real.pi / m) : ℝ) : ℂ) ^ 2 =
      (((Real.sin (((j : ℝ) + β) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ 2 + (-1 : ℂ) := by
    have hsin : Real.sin (((j : ℝ) + β) * Real.pi / m) ≠ 0 := sin_add_div_ne_zero hm hβ j
    have hR : Real.cot (((j : ℝ) + β) * Real.pi / m) ^ 2 =
        (Real.sin (((j : ℝ) + β) * Real.pi / m))⁻¹ ^ 2 - 1 := by
      rw [Real.cot_eq_cos_div_sin, div_pow, inv_pow,
        show Real.cos (((j : ℝ) + β) * Real.pi / m) ^ 2 =
          1 - Real.sin (((j : ℝ) + β) * Real.pi / m) ^ 2 by
          linarith [Real.sin_sq_add_cos_sq (((j : ℝ) + β) * Real.pi / m)]]
      field_simp [hsin]
    have hC := congrArg (Complex.ofReal : ℝ → ℂ) hR
    simp only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one] at hC
    linear_combination hC
  have hpow (j : ℕ) : ((Real.cot (((j : ℝ) + β) * Real.pi / m) : ℝ) : ℂ) ^ (2 * n) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) *
        (((Real.sin (((j : ℝ) + β) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * k) := by
    rw [pow_mul, hcot j, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_mul]; ring
  simp_rw [hpow, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  conv_rhs => rw [twistedCosecSum_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Erratum (`line 1100`)**: disproves defining $C_{m,r}(\beta, 0) = 1$ for all $m, r, \beta$
in the Section 7.1 cotangent binomial identity under all standing hypotheses (`1 < m`, `|r| < m`,
`0 < β`, `β ∉ ℤ`), witnessed at `m = 3, r = 1, β = 1 / 2, n = 1`. -/
theorem not_twistedCotSum_even_pow_const_one :
    ¬ (∀ (m : ℕ), 1 < m → ∀ (r : ℤ), -(m : ℤ) < r → r < m → ∀ (β : ℝ), 0 < β →
      (∀ k : ℤ, (k : ℝ) ≠ β) → ∀ (n : ℕ), 1 ≤ n →
      (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
          ((Real.cot (((j : ℝ) + β) * Real.pi / m) : ℝ) : ℂ) ^ (2 * n) *
            Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)) =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℂ) * (-1 : ℂ) ^ (n - k) *
            (if k = 0 then (1 : ℂ) else twistedCosecSum m r β k)) := by
  intro h
  have hβ : ∀ k : ℤ, (k : ℝ) ≠ 1 / 2 := fun k hk ↦ by
    have hk2 : (2 * k : ℤ) = 1 := by
      exact_mod_cast show ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) by push_cast; linarith
    omega
  have heq := (twistedCotSum_even_pow (by omega : 1 ≤ 3) 1 hβ 1).symm.trans
    (h 3 (by omega) 1 (by omega) (by omega) (1 / 2) (by norm_num) hβ 1 le_rfl)
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ,
    Finset.sum_range_one] at heq
  have h0 : twistedCosecSum 3 1 (1 / 2) 0 = 0 := by
    rw [twistedCosecSum_zero_exp (by omega : 1 ≤ 3) 1 (1 / 2)]
    simp
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, Nat.sub_zero,
    Nat.sub_self, pow_zero, pow_one, ↓reduceIte, one_ne_zero, h0, mul_zero, mul_one] at heq
  norm_num at heq

end CotangentBinomial

/-! ### Section 6: Section 7.2 Differentiation with respect to `β` (`lines 1112–1136`) -/

section ShiftedSpectralLDeriv

/-- **Shifted spectral `L`-function generating series** (`lines 1121–1128`):
for `1 < m` (`[NeZero m]`), primitive `χ`, `β ∉ ℤ`, and `‖t‖ < λ_j(β)` (`0 ≤ j < m`),
`∑_{n=0}^∞ (-1)^n 2^{-(n+1)} star (shiftedSpectralL m χ β (n+1)) t^n` equals
`(m / τ(χ)) * ∑ r, χ r * F_{m,r}(t, β)`. -/
theorem hasSum_shiftedSpectralL {m : ℕ} [NeZero m] (hm : 1 < m)
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) {β : ℝ} (hβ : ∀ k : ℤ, (k : ℝ) ≠ β)
    {t : ℂ} (ht : ∀ j ∈ Finset.range m, ‖t‖ < circleLaplacianEigenval m β j) :
    HasSum
      (fun n : ℕ ↦ (-1 : ℂ) ^ n * (2 : ℂ)⁻¹ ^ (n + 1) *
        star (shiftedSpectralL m χ β ((n + 1 : ℕ) : ℂ)) * t ^ n)
      ((m : ℂ) / gaussSum χ ZMod.stdAddChar *
        ∑ r ∈ Finset.range m, χ r * resolventRat m r β t) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hτ : gaussSum χ ZMod.stdAddChar ≠ 0 := gaussSum_stdAddChar_ne_zero hχ
  have hterm (r : ℕ) (_ : r ∈ Finset.range m) :
      HasSum (fun n : ℕ ↦ χ r * ((-1 : ℂ) ^ n * (2 : ℂ)⁻¹ ^ (n + 1) *
          twistedCosecSum m r β (n + 1) * t ^ n))
        (χ r * resolventRat m r β t) :=
    (hasSum_resolventRat_zero (by omega : 1 ≤ m) r hβ ht).mul_left (χ r)
  have hsum := (hasSum_sum hterm).mul_left ((m : ℂ) / gaussSum χ ZMod.stdAddChar)
  refine hsum.congr_fun fun n ↦ ?_
  have hstar_sh : star (shiftedSpectralL m χ β ((n + 1 : ℕ) : ℂ)) =
      ∑ j ∈ Finset.range m,
        star (χ j) * (((Real.sin (((j : ℝ) + β) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * (n + 1)) := by
    rw [shiftedSpectralL_eq_sum_range hm χ β ((n + 1 : ℕ) : ℂ), Complex.star_def, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show 2 * ((n + 1 : ℕ) : ℂ) = ((2 * (n + 1) : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_natCast]
    simp only [map_mul, map_pow, Complex.conj_ofReal]
  have htwist : ∑ r ∈ Finset.range m, χ r * twistedCosecSum m r β (n + 1) =
      (gaussSum χ ZMod.stdAddChar / (m : ℂ)) *
        star (shiftedSpectralL m χ β ((n + 1 : ℕ) : ℂ)) := by
    simp_rw [twistedCosecSum_def, Int.cast_natCast]
    rw [sum_dirichlet_mul_avg_cexp hχ, hstar_sh]
  have hcof : ∀ r : ℕ, χ r * ((-1 : ℂ) ^ n * (2 : ℂ)⁻¹ ^ (n + 1) *
      twistedCosecSum m r β (n + 1) * t ^ n) =
      ((-1 : ℂ) ^ n * (2 : ℂ)⁻¹ ^ (n + 1) * t ^ n) * (χ r * twistedCosecSum m r β (n + 1)) :=
    fun r ↦ by ring
  simp_rw [hcof, ← Finset.mul_sum, htwist]
  field_simp [hm0, hτ]

/-- **Derivative of the shifted spectral `L`-function at `β = 0`** (`line 1131`):
for `1 < m`, `χ : DirichletCharacter ℂ m`, and `s : ℂ`,
`d/dβ|_{β=0} L_{X_m}(s, χ, β) = (-2 s π / m) * oddSpectralL m χ s`. -/
theorem hasDerivAt_shiftedSpectralL_zero {m : ℕ} (hm : 1 < m) (χ : DirichletCharacter ℂ m)
    (s : ℂ) :
    HasDerivAt (fun β : ℝ ↦ shiftedSpectralL m χ β s)
      ((-2 * s * Real.pi / (m : ℂ)) * oddSpectralL m χ s) 0 := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (fun β : ℝ ↦ shiftedSpectralL m χ β s) = fun β : ℝ ↦ ∑ j ∈ Finset.Ico 1 m,
      χ j * (((Real.sin (((j : ℝ) + β) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * s) from
    funext fun β ↦ shiftedSpectralL_def m χ β s]
  have hterm (j : ℕ) (hj : j ∈ Finset.Ico 1 m) :
      HasDerivAt
        (fun β : ℝ ↦ χ j * (((Real.sin (((j : ℝ) + β) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * s))
        ((-2 * s * Real.pi / (m : ℂ)) *
          (χ j * (((Real.sin ((j : ℝ) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * s) *
            (Real.cot ((j : ℝ) * Real.pi / m) : ℂ))) 0 := by
    rw [Finset.mem_Ico] at hj
    have hsin_pos : 0 < Real.sin ((j : ℝ) * Real.pi / m) := sin_div_pos_of_mem_Ioo hj.1 hj.2
    have hlin : HasDerivAt (fun β : ℝ ↦ ((j : ℝ) + β) * Real.pi / m) (Real.pi / m) 0 := by
      have h1 : HasDerivAt (fun β : ℝ ↦ (j : ℝ) + β) 1 0 := (hasDerivAt_id 0).const_add (j : ℝ)
      simpa using ((h1.mul_const Real.pi).div_const (m : ℝ))
    have hsin_d : HasDerivAt (fun β : ℝ ↦ Real.sin (((j : ℝ) + β) * Real.pi / m))
        (Real.cos (((j : ℝ) + 0) * Real.pi / m) * (Real.pi / m)) 0 := hlin.sin
    have hsin0 : Real.sin (((j : ℝ) + 0) * Real.pi / m) ≠ 0 := by
      simpa using hsin_pos.ne'
    have hinv_d : HasDerivAt (fun β : ℝ ↦ (Real.sin (((j : ℝ) + β) * Real.pi / m))⁻¹)
        (-(Real.cos (((j : ℝ) + 0) * Real.pi / m) * (Real.pi / m)) /
          Real.sin (((j : ℝ) + 0) * Real.pi / m) ^ 2) 0 := hsin_d.inv hsin0
    have hinv_pos : 0 < (Real.sin (((j : ℝ) + 0) * Real.pi / m))⁻¹ := by
      simpa using inv_pos.mpr hsin_pos
    have hslit : (((Real.sin (((j : ℝ) + 0) * Real.pi / m))⁻¹ : ℝ) : ℂ) ∈ Complex.slitPlane :=
      Complex.ofReal_mem_slitPlane.mpr hinv_pos
    have hcpow_id : HasDerivAt (fun z : ℂ ↦ z ^ (2 * s))
        (2 * s * (((Real.sin (((j : ℝ) + 0) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * s - 1) * 1)
        (((Real.sin (((j : ℝ) + 0) * Real.pi / m))⁻¹ : ℝ) : ℂ) :=
      (hasDerivAt_id _).cpow_const hslit
    rw [mul_one] at hcpow_id
    have hcomp := ((hcpow_id.comp_ofReal).scomp_of_eq (0 : ℝ) hinv_d rfl).const_mul (χ j)
    refine hcomp.congr_deriv ?_
    have hinv_ne : (((Real.sin ((j : ℝ) * Real.pi / m))⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero hsin_pos.ne')
    have hcpow_add :
        (((Real.sin ((j : ℝ) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * s - 1) *
          (((Real.sin ((j : ℝ) * Real.pi / m))⁻¹ : ℝ) : ℂ) =
        (((Real.sin ((j : ℝ) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * s) := by
      conv_rhs => rw [show 2 * s = (2 * s - 1) + 1 by ring, Complex.cpow_add _ _ hinv_ne,
        Complex.cpow_one]
    rw [add_zero, Complex.real_smul, Real.cot_eq_cos_div_sin]
    simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_inv, Complex.ofReal_natCast] at hcpow_add ⊢
    calc χ j * (((-((Real.cos ((j : ℝ) * Real.pi / m) : ℂ) * ((Real.pi : ℂ) / (m : ℂ)))) /
          (Real.sin ((j : ℝ) * Real.pi / m) : ℂ) ^ 2) *
          (2 * s * (((Real.sin ((j : ℝ) * Real.pi / m) : ℂ)⁻¹)) ^ (2 * s - 1)))
        = ((-2 * s * Real.pi / (m : ℂ)) * (χ j * ((Real.cos ((j : ℝ) * Real.pi / m) : ℂ) /
            (Real.sin ((j : ℝ) * Real.pi / m) : ℂ)))) *
            (((Real.sin ((j : ℝ) * Real.pi / m) : ℂ)⁻¹) ^ (2 * s - 1) *
              ((Real.sin ((j : ℝ) * Real.pi / m) : ℂ)⁻¹)) := by
          field_simp [hmC, Complex.ofReal_ne_zero.mpr hsin_pos.ne']
      _ = _ := by rw [hcpow_add]; ring
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  rw [oddSpectralL_def, Finset.mul_sum]

end ShiftedSpectralLDeriv

/-! ### Section 7: Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Joint intended-domain witness modulo `5`: the Legendre character `(· / 5)` satisfies
`1 < 5`, `¬ 4 ∣ 5`, primitivity, evenness, and simultaneous nonvanishing of `spectralL 5 χ 1`,
`spectralL 5 χ 2`, and `doubleArgSpectralL 5 χ 1`. -/
theorem exists_even_primitive_dirichlet_mod_five_witness :
    ∃ χ : DirichletCharacter ℂ 5,
      1 < 5 ∧ ¬ 4 ∣ 5 ∧ χ.IsPrimitive ∧ χ.Even ∧
        spectralL 5 χ 1 ≠ 0 ∧ spectralL 5 χ 2 ≠ 0 ∧ doubleArgSpectralL 5 χ 1 ≠ 0 := by
  let χ₅ : DirichletCharacter ℂ 5 := (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)
  have hχ₅_prim : χ₅.IsPrimitive := quadraticChar_mod5_isPrimitive
  obtain ⟨hv0, hv1, hv2, hv3, hv4⟩ := quadraticChar_mod5_vals
  have hχ₅_even : χ₅.Even := by
    rw [DirichletCharacter.Even, show (-1 : ZMod 5) = (4 : ZMod 5) by
      rw [← add_left_inj (1 : ZMod 5), neg_add_cancel]
      norm_num; exact (ZMod.natCast_self 5).symm]
    simp [χ₅, hv4]
  have hstar : ∀ r : ℕ, star (χ₅ r) = ((quadraticChar (ZMod 5) (r : ZMod 5) : ℤ) : ℂ) :=
    fun r ↦ by simp [χ₅]
  have hL1 : spectralL 5 χ₅ 1 ≠ 0 := by
    rw [spectralL_one_eq (by norm_num) hχ₅_prim]
    have hτ : star (gaussSum χ₅ ZMod.stdAddChar) ≠ 0 :=
      star_ne_zero.mpr (gaussSum_stdAddChar_ne_zero hχ₅_prim)
    have hsum : ∑ r ∈ Finset.range 5,
        star (χ₅ r) * (((r : ℂ) - ((5 : ℕ) : ℂ)) * (r : ℂ)) = 4 := by
      simp_rw [hstar, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hv0, hv1, hv2, hv3, hv4,
        Int.cast_zero, Int.cast_one, Int.cast_neg]
      norm_num
    rw [hsum]
    exact mul_ne_zero (div_ne_zero two_ne_zero hτ) (by norm_num)
  have hL2 : spectralL 5 χ₅ 2 ≠ 0 := by
    rw [spectralL_two_repaired (by norm_num) hχ₅_prim]
    have hτ : star (gaussSum χ₅ ZMod.stdAddChar) ≠ 0 :=
      star_ne_zero.mpr (gaussSum_stdAddChar_ne_zero hχ₅_prim)
    have hsum : ∑ r ∈ Finset.range 5,
        star (χ₅ r) * ((r : ℂ) * ((r : ℂ) - ((5 : ℕ) : ℂ)) *
          ((r : ℂ) ^ 2 - ((5 : ℕ) : ℂ) * (r : ℂ) - 2)) = -48 := by
      simp_rw [hstar, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hv0, hv1, hv2, hv3, hv4,
        Int.cast_zero, Int.cast_one, Int.cast_neg]
      norm_num
    rw [hsum]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero two_ne_zero (mul_ne_zero (by norm_num) hτ)))
      (by norm_num)
  have hLhat : doubleArgSpectralL 5 χ₅ 1 ≠ 0 := by
    have hs0 : ∀ j ∈ Finset.range 5, ‖(0 : ℂ)‖ < |Real.cos (2 * (j : ℝ) * Real.pi / 5)| := by
      intro j hj; rw [Finset.mem_range] at hj; rw [norm_zero, abs_pos]
      have h41 : 4 * j ≠ 5 := by omega
      have h43 : 4 * j ≠ 3 * 5 := by interval_cases j <;> norm_num
      exact cos_two_mul_div_ne_zero hj h41 h43
    have hsum := hasSum_doubleArgSpectralL (by norm_num) (by decide) hχ₅_prim hs0
    have h0 : HasSum (fun n : ℕ ↦ doubleArgSpectralL 5 χ₅ (n + 1) * (0 : ℂ) ^ n)
        (doubleArgSpectralL 5 χ₅ 1) := by
      simpa using hasSum_single (0 : ℕ)
        (f := fun n : ℕ ↦ doubleArgSpectralL 5 χ₅ (n + 1) * (0 : ℂ) ^ n)
        fun _ hn ↦ by rw [zero_pow hn, mul_zero]
    rw [h0.unique hsum, doubleArgSecSpectralRat_mod5_zero]
    exact div_ne_zero (by norm_num)
      (gaussSum_stdAddChar_ne_zero (star_dirichlet_isPrimitive hχ₅_prim))
  exact ⟨χ₅, by norm_num, by decide, hχ₅_prim, hχ₅_even, hL1, hL2, hLhat⟩

/-- Joint intended-domain witness modulo `4`: the odd quadratic character `ZMod.χ₄` satisfies
`1 < 4`, primitivity, oddness, `oddSpectralL 4 χ 1 ≠ 0`, and
`deriv (fun β : ℝ ↦ shiftedSpectralL 4 χ β 1) 0 ≠ 0`. -/
theorem exists_odd_primitive_dirichlet_mod_four_witness :
    ∃ χ : DirichletCharacter ℂ 4,
      1 < 4 ∧ χ.IsPrimitive ∧ χ.Odd ∧
        oddSpectralL 4 χ 1 ≠ 0 ∧ deriv (fun β : ℝ ↦ shiftedSpectralL 4 χ β 1) 0 ≠ 0 := by
  let χ₄ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have hχ₄_prim : χ₄.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    refine DirichletCharacter.conductor_eq_four_of_apply_one_ne_apply_three χ₄ ?_
    have h1 : χ₄ (1 : ℤ) = 1 := by simp [χ₄]
    have h3 : χ₄ (3 : ℤ) = -1 := by simp [χ₄]
    rw [h1, h3]; norm_num
  have hχ₄_odd : χ₄.Odd := by
    rw [DirichletCharacter.Odd, show (-1 : ZMod 4) = (3 : ZMod 4) by decide]
    simp [χ₄]
  have hodd_val : oddSpectralL 4 χ₄ 1 = 4 := by
    rw [oddSpectralL_def, show Finset.Ico 1 4 = {1, 2, 3} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    have hx1 : χ₄ (1 : ℕ) = 1 := by simp [χ₄]
    have hx2 : χ₄ (2 : ℕ) = 0 := by simp [χ₄]
    have hx3 : χ₄ (3 : ℕ) = -1 := by simp [χ₄]
    have hs1 : Real.sin ((1 : ℝ) * Real.pi / 4) = Real.sqrt 2 / 2 := by simp
    have hs3 : Real.sin ((3 : ℝ) * Real.pi / 4) = Real.sqrt 2 / 2 := by
      rw [show (3 : ℝ) * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_four]
    have hc1 : Real.cot ((1 : ℝ) * Real.pi / 4) = 1 := by
      rw [Real.cot_eq_cos_div_sin, one_mul, Real.cos_pi_div_four, Real.sin_pi_div_four,
        div_self (by positivity)]
    have hc3 : Real.cot ((3 : ℝ) * Real.pi / 4) = -1 := by
      rw [Real.cot_eq_cos_div_sin, show (3 : ℝ) * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
        Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, neg_div,
        div_self (by positivity)]
    simp_rw [hx1, hx2, hx3, show 2 * (1 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    simp only [Nat.cast_one, Nat.cast_ofNat, zero_mul, zero_add]
    rw [hs1, hs3, hc1, hc3]
    push_cast
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    calc 1 * ((Real.sqrt 2 / 2 : ℂ)⁻¹) ^ 2 * 1 + -1 * ((Real.sqrt 2 / 2 : ℂ)⁻¹) ^ 2 * -1
        = 2 * (4 / (Real.sqrt 2 : ℂ) ^ 2) := by ring
      _ = 4 := by rw [hsq]; norm_num
  have hderiv : deriv (fun β : ℝ ↦ shiftedSpectralL 4 χ₄ β 1) 0 ≠ 0 := by
    rw [(hasDerivAt_shiftedSpectralL_zero (by norm_num : 1 < 4) χ₄ 1).deriv, hodd_val]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) hpi) (by norm_num)) (by norm_num)
  exact ⟨χ₄, by norm_num, hχ₄_prim, hχ₄_odd, by rw [hodd_val]; norm_num, hderiv⟩

end NonVacuityWitnesses

end

end Papers.arxiv_2305_00202
