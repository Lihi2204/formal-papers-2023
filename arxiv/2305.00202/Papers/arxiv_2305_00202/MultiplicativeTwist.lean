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
public import Papers.arxiv_2305_00202.CosecantRecurrences

import Mathlib.Analysis.Analytic.Polynomial
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.GaussSum

/-!
# Multiplicatively Twisted Spectral $L$-Functions on the Discrete Circle

Formalizes Sections 1 and 6 (`main.tex`, lines 386–418,
959–1055) of Jorgenson–Karlsson–Smajlović (`arXiv:2305.00202`): Gauss sum identities for primitive
Dirichlet characters, the rational generating function `spectralLGenRat` for spectral
$L$-values, the finite
evaluation formula `spectralL_nat_eq`, explicit formulas for
$c_{m,r}(0)$, $c_{m,r}(1)$, $L_{X_m}(1,\chi)$, and $L_{X_m}(2,\chi)$, and multivariate
polynomiality in `(m, r)`.

## Main declarations

* **Gauss sum helpers**: `sum_dirichlet_cexp_eq_mul_gaussSum`, `norm_sq_gaussSum_stdAddChar`,
  `gaussSum_stdAddChar_ne_zero`, `star_dirichlet_isPrimitive`,
  `sum_dirichlet_mul_untwistedCosecSum`.
* **Generating function & evaluation**: `spectralLGenRat`, `spectralLGenRat_def`,
  `spectralLGenRat_eq_sum_resolventRatUntwisted`, `hasSum_spectralLGenRat`,
  `tendsto_spectralLGenRat_zero`, `meromorphic_spectralLGenRat`, `spectralL_nat_eq`.
* **Special values, polynomiality & `L(2, χ)` discrepancy**: `cosecRecCoeff_zero_eq`,
  `spectralL_one_eq`, `cosecRecCoeff_one_eq`, `spectralL_two_repaired`, `not_spectralL_two_literal`,
  `exists_mvPolynomial_mul_cosecRecCoeff`, `exists_mvPolynomial_spectralL`.

## Source correspondence

Corresponds to `main.tex` Sections 1 and 6 (`\label{sec: mult twist}`, Example
`lines 1019–1034`).

## Formalization Notes

* **Discrepancy (`line 1027`)**: `not_spectralL_two_literal` refutes the factor
  $(r - 2m)(r - m)r(r + m)$ in $L_{X_m}(2, \chi)$ at $m = 8$ with `ZMod.χ₈`;
  `spectralL_two_repaired` proves the true polynomial factor $r(r - m)(r^2 - mr - 2)$.
-/

@[expose] public section

namespace Papers.arxiv_2305_00202

noncomputable section

open Filter Metric
open scoped Polynomial Topology

/-! ### Section 1: Gauss Sum Helpers (`lines 993–1006`) -/

section GaussSumHelpers

/-- Character orthogonality / Gauss-sum evaluation: for a primitive complex Dirichlet character `χ`
modulo `m` (`[NeZero m]`), `∑ r ∈ range m, χ r * exp (2πi r j / m) = star (χ j) * τ(χ)`. -/
theorem sum_dirichlet_cexp_eq_mul_gaussSum {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (j : ℕ) :
    ∑ r ∈ Finset.range m,
        χ r * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)) =
      star (χ j) * gaussSum χ ZMod.stdAddChar := by
  have hsum :
      ∑ r ∈ Finset.range m,
          χ r * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (m : ℂ)) =
        ∑ r : ZMod m, χ r * (ZMod.stdAddChar.mulShift (j : ZMod m)) r := by
    refine Finset.sum_nbij' (Nat.cast : ℕ → ZMod m) ZMod.val
      (fun _ _ ↦ Finset.mem_univ _) (fun a _ ↦ Finset.mem_range.mpr a.val_lt)
      (fun r hr ↦ ZMod.val_natCast_of_lt (Finset.mem_range.mp hr))
      (fun a _ ↦ ZMod.natCast_zmod_val a) fun r _ ↦ ?_
    rw [AddChar.mulShift_apply,
      show (j : ZMod m) * (r : ZMod m) = (((j * r : ℕ) : ℤ) : ZMod m) by push_cast; ring,
      ZMod.stdAddChar_coe]
    congr 2; push_cast; ring
  rw [hsum]
  change gaussSum χ (ZMod.stdAddChar.mulShift (j : ZMod m)) = _
  rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ (j : ZMod m),
    ← MulChar.star_apply' χ (j : ZMod m)]

/-- Squared norm of the standard Gauss sum of a primitive complex Dirichlet character:
`‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = m`. -/
theorem norm_sq_gaussSum_stdAddChar {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (m : ℝ) := by
  rw [hχ.norm_gaussSum (ZMod.isPrimitive_stdAddChar m), Real.sq_sqrt (Nat.cast_nonneg m)]

/-- Nonvanishing of `gaussSum χ ZMod.stdAddChar` for any primitive complex Dirichlet character `χ`
modulo `m` (`[NeZero m]`). -/
theorem gaussSum_stdAddChar_ne_zero {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) :
    gaussSum χ ZMod.stdAddChar ≠ 0 :=
  DirichletCharacter.gaussSum_ne_zero_of_isPrimitive hχ (ZMod.isPrimitive_stdAddChar m)

/-- The complex conjugate `star χ` of a primitive complex Dirichlet character `χ` modulo `m`
is primitive. -/
theorem star_dirichlet_isPrimitive {m : ℕ}
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) : (star χ).IsPrimitive := by
  rw [MulChar.star_eq_inv]
  exact hχ.inv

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

private lemma star_spectralL_natCast (m : ℕ) (χ : DirichletCharacter ℂ m) (n : ℕ) :
    star (spectralL m χ (n : ℂ)) =
      ∑ j ∈ Finset.Ico 1 m,
        star (χ j) * (((Real.sin ((j : ℝ) * Real.pi / m))⁻¹ : ℝ) : ℂ) ^ (2 * n) := by
  rw [spectralL_natCast, Complex.star_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, map_pow, Complex.conj_ofReal]

/-- Multiplicatively twisted average of untwisted cosecant sums (`line 1000`):
for any primitive complex Dirichlet character `χ` modulo `m` (`[NeZero m]`) and `n : ℕ`,
`∑ r ∈ range m, χ r * untwistedCosecSum m r n = (τ(χ) / m) * star (spectralL m χ n)`. -/
theorem sum_dirichlet_mul_untwistedCosecSum {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (n : ℕ) :
    ∑ r ∈ Finset.range m, χ r * untwistedCosecSum m r n =
      (gaussSum χ ZMod.stdAddChar / (m : ℂ)) * star (spectralL m χ (n : ℂ)) := by
  simp_rw [untwistedCosecSum_def, Int.cast_natCast]
  rw [sum_dirichlet_mul_avg_cexp hχ, star_spectralL_natCast]

end GaussSumHelpers

/-! ### Section 2: Spectral $L$-Function Generating Series & Evaluation (`lines 404, 976–1017`) -/

section SpectralLGenFun

/-- Rational generating function `F_{m,χ}(s)` for the special values of `spectralL m χ`
(`\label{eq:L_series_generating_function}`, line 983). -/
def spectralLGenRat (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) (s : ℂ) : ℂ :=
  ((m : ℂ) / gaussSum χ ZMod.stdAddChar) *
    ∑ r ∈ Finset.range m, χ r *
      (((Polynomial.Chebyshev.U ℂ ((m : ℤ) - (r : ℤ) - 1)).eval (s + 1) +
          (Polynomial.Chebyshev.U ℂ ((r : ℤ) - 1)).eval (s + 1)) /
        ((Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s + 1) - 1) - ((m : ℂ) * s)⁻¹)

/-- Definitional unfolding of `Papers.arxiv_2305_00202.spectralLGenRat`. -/
theorem spectralLGenRat_def (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) (s : ℂ) :
    spectralLGenRat m χ s =
      ((m : ℂ) / gaussSum χ ZMod.stdAddChar) *
        ∑ r ∈ Finset.range m, χ r *
          (((Polynomial.Chebyshev.U ℂ ((m : ℤ) - (r : ℤ) - 1)).eval (s + 1) +
              (Polynomial.Chebyshev.U ℂ ((r : ℤ) - 1)).eval (s + 1)) /
            ((Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s + 1) - 1) - ((m : ℂ) * s)⁻¹) := rfl

/-- Expression of `spectralLGenRat m χ s` in terms of `resolventRatUntwisted` (`line 1004`). -/
theorem spectralLGenRat_eq_sum_resolventRatUntwisted (m : ℕ) [NeZero m]
    (χ : DirichletCharacter ℂ m) (s : ℂ) :
    spectralLGenRat m χ s =
      ((m : ℂ) / gaussSum χ ZMod.stdAddChar) *
        ∑ r ∈ Finset.range m, χ r * resolventRatUntwisted m r s := by
  rw [spectralLGenRat_def]; congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [resolventRatUntwisted_def, remMod_of_lt (Finset.mem_range.mp hr)]

private lemma resolventSpectralUntwisted_zero_eq (m : ℕ) (r : ℤ) :
    resolventSpectralUntwisted m r 0 = (2 : ℂ)⁻¹ * untwistedCosecSum m r 1 := by
  have hs : ∀ j ∈ Finset.Ico 1 m, ‖(0 : ℂ)‖ < circleLaplacianEigenval m 0 j := fun j hj ↦ by
    rw [Finset.mem_Ico] at hj; rw [norm_zero]
    exact circleLaplacianEigenval_zero_pos hj.1 hj.2
  have h0 : HasSum (fun n : ℕ ↦ cosecRecCoeff m r n * (0 : ℂ) ^ n) (cosecRecCoeff m r 0) := by
    simpa using hasSum_single (0 : ℕ) (f := fun n : ℕ ↦ cosecRecCoeff m r n * (0 : ℂ) ^ n)
      fun _ hn ↦ by rw [zero_pow hn, mul_zero]
  rw [(hasSum_resolventSpectralUntwisted m r hs).unique h0, cosecRecCoeff_def]
  simp

private lemma spectralLGenRat_den_ne_zero {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs_ne : s ≠ 0)
    (hs : ∀ j ∈ Finset.Ico 1 m, ‖s‖ < circleLaplacianEigenval m 0 j) :
    (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s + 1) - 1 ≠ 0 := by
  have hden0 : (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s + 1) -
      Complex.cos (2 * Real.pi * (0 : ℝ)) ≠ 0 := by
    refine mt (resolventRat_den_eq_zero_iff hm 0 s).mp ?_
    rintro ⟨j, hj, h0⟩; rw [Finset.mem_range] at hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have hlam0 : circleLaplacianEigenval m 0 0 = 0 := by rw [circleLaplacianEigenval_def]; simp
      rw [hlam0, Complex.ofReal_zero, add_zero] at h0; exact hs_ne h0
    · have hlt := hs j (Finset.mem_Ico.mpr ⟨hj0, hj⟩)
      have hlam_pos := circleLaplacianEigenval_zero_pos hj0 hj
      have hnorm : ‖s‖ = circleLaplacianEigenval m 0 j := by
        rw [eq_neg_of_add_eq_zero_left h0, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg hlam_pos.le]
      linarith
  simpa using hden0

/-- **Generating series for special values of `spectralL`** (`\label{cor: twist by even char}`,
lines 976–989): for `1 < m` (`[NeZero m]`), primitive `χ`, `s ≠ 0` inside the open disk
`‖s‖ < λ_j(0)` (`1 ≤ j < m`),
`∑_{n=0}^∞ (-1)^n 2^{-(n+1)} star (spectralL m χ (n + 1)) s^n = spectralLGenRat m χ s`. -/
theorem hasSum_spectralLGenRat {m : ℕ} [NeZero m] (hm : 1 < m)
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) {s : ℂ} (hs_ne : s ≠ 0)
    (hs : ∀ j ∈ Finset.Ico 1 m, ‖s‖ < circleLaplacianEigenval m 0 j) :
    HasSum
      (fun n : ℕ ↦ (-1 : ℂ) ^ n * (2 : ℂ)⁻¹ ^ (n + 1) *
        star (spectralL m χ ((n + 1 : ℕ) : ℂ)) * s ^ n)
      (spectralLGenRat m χ s) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hτ : gaussSum χ ZMod.stdAddChar ≠ 0 := gaussSum_stdAddChar_ne_zero hχ
  have hden := spectralLGenRat_den_ne_zero (by omega : 1 ≤ m) hs_ne hs
  have hterm (r : ℕ) (_ : r ∈ Finset.range m) :
      HasSum (fun n : ℕ ↦ χ r * (cosecRecCoeff m r n * s ^ n))
        (χ r * resolventRatUntwisted m r s) := by
    rw [resolventRatUntwisted_eq_spectralSum (by omega : 1 ≤ m) r hden]
    exact (hasSum_resolventSpectralUntwisted m r hs).mul_left (χ r)
  have hsum := (hasSum_sum hterm).mul_left ((m : ℂ) / gaussSum χ ZMod.stdAddChar)
  rw [← spectralLGenRat_eq_sum_resolventRatUntwisted] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hcof : ∀ r : ℕ, χ r * (cosecRecCoeff m r n * s ^ n) =
      ((-1 : ℂ) ^ n * (2 : ℂ)⁻¹ ^ (n + 1) * s ^ n) * (χ r * untwistedCosecSum m r (n + 1)) :=
    fun r ↦ by rw [cosecRecCoeff_def]; ring
  simp_rw [hcof, ← Finset.mul_sum, sum_dirichlet_mul_untwistedCosecSum hχ (n + 1)]
  field_simp [hm0, hτ]

/-- Limit of `spectralLGenRat m χ s` as `s → 0` (`s ≠ 0`) equals `2⁻¹ * star (spectralL m χ 1)`
(`lines 985–986`). -/
theorem tendsto_spectralLGenRat_zero {m : ℕ} [NeZero m] (hm : 1 < m)
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) :
    Tendsto (spectralLGenRat m χ) (𝓝[≠] 0) (𝓝 (2⁻¹ * star (spectralL m χ 1))) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hτ : gaussSum χ ZMod.stdAddChar ≠ 0 := gaussSum_stdAddChar_ne_zero hχ
  have hrew : spectralLGenRat m χ = fun s ↦ ((m : ℂ) / gaussSum χ ZMod.stdAddChar) *
      ∑ r ∈ Finset.range m, χ r * resolventRatUntwisted m r s :=
    funext (spectralLGenRat_eq_sum_resolventRatUntwisted m χ)
  have hval : ((m : ℂ) / gaussSum χ ZMod.stdAddChar) *
      ∑ r ∈ Finset.range m, χ r * resolventSpectralUntwisted m r 0 =
      2⁻¹ * star (spectralL m χ 1) := by
    simp_rw [resolventSpectralUntwisted_zero_eq, ← mul_assoc, mul_comm (χ _) (2⁻¹ : ℂ), mul_assoc,
      ← Finset.mul_sum]
    have h1 := sum_dirichlet_mul_untwistedCosecSum hχ 1
    rw [Nat.cast_one] at h1
    rw [h1]; field_simp [hm0, hτ]
  rw [hrew, ← hval]
  refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun r _ ↦ ?_)
  exact tendsto_const_nhds.mul (tendsto_resolventRatUntwisted_zero (by omega : 1 ≤ m) r)

/-- Global meromorphy of `spectralLGenRat m χ` on `ℂ` (`\label{cor: twist by even char}`,
lines 987–988). -/
theorem meromorphic_spectralLGenRat (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m) :
    Meromorphic (spectralLGenRat m χ) := by
  rw [show spectralLGenRat m χ = fun s ↦ ((m : ℂ) / gaussSum χ ZMod.stdAddChar) *
      ∑ r ∈ Finset.range m, χ r *
        (((Polynomial.Chebyshev.U ℂ ((m : ℤ) - (r : ℤ) - 1)).eval (s + 1) +
            (Polynomial.Chebyshev.U ℂ ((r : ℤ) - 1)).eval (s + 1)) /
          ((Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s + 1) - 1) - ((m : ℂ) * s)⁻¹) from
    funext (spectralLGenRat_def m χ)]
  intro s
  have hlin : AnalyticAt ℂ (fun w : ℂ ↦ w + 1) s := by fun_prop
  refine (MeromorphicAt.const _ s).mul (MeromorphicAt.fun_sum fun r _ ↦ ?_)
  have hnum : AnalyticAt ℂ (fun w : ℂ ↦
      (Polynomial.Chebyshev.U ℂ ((m : ℤ) - (r : ℤ) - 1)).eval (w + 1) +
        (Polynomial.Chebyshev.U ℂ ((r : ℤ) - 1)).eval (w + 1)) s :=
    (hlin.aeval_polynomial _).add (hlin.aeval_polynomial _)
  have hden : AnalyticAt ℂ (fun w : ℂ ↦
      (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (w + 1) - 1) s :=
    (hlin.aeval_polynomial _).sub analyticAt_const
  have hpole : MeromorphicAt (fun w : ℂ ↦ ((m : ℂ) * w)⁻¹) s :=
    ((MeromorphicAt.const _ s).mul (MeromorphicAt.id s)).inv
  exact (MeromorphicAt.const _ s).mul ((hnum.meromorphicAt.div hden.meromorphicAt).sub hpole)

/-- **Explicit evaluation of spectral `L`-values at positive integers**
(`\label{eq: evaluation of L at n}`, line 404): for `1 < m` (`[NeZero m]`), primitive `χ`, and
`1 ≤ n`,
`spectralL m χ n = (-1)^(n+1) * 2^n * (m / star τ(χ)) * ∑ r ∈ range m, star (χ r) * c_{m,r}(n-1)`.
-/
theorem spectralL_nat_eq {m : ℕ} [NeZero m] (hm : 1 < m)
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) {n : ℕ} (hn : 1 ≤ n) :
    spectralL m χ (n : ℂ) =
      (-1 : ℂ) ^ (n + 1) * (2 : ℂ) ^ n * ((m : ℂ) / star (gaussSum χ ZMod.stdAddChar)) *
        ∑ r ∈ Finset.range m, star (χ r) * cosecRecCoeff m r (n - 1) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hτ : gaussSum χ ZMod.stdAddChar ≠ 0 := gaussSum_stdAddChar_ne_zero hχ
  have hsum := sum_dirichlet_mul_untwistedCosecSum hχ n
  have hstar_sum : star (spectralL m χ (n : ℂ)) =
      ((m : ℂ) / gaussSum χ ZMod.stdAddChar) *
        ∑ r ∈ Finset.range m, χ r * untwistedCosecSum m r n := by
    rw [hsum]; field_simp [hm0, hτ]
  have hunstar := congrArg star hstar_sum
  rw [star_star, star_mul', star_div₀, Complex.star_def, Complex.conj_natCast,
    ← Complex.star_def, star_sum] at hunstar
  have hterm : ∑ r ∈ Finset.range m, star (χ r * untwistedCosecSum m r n) =
      (-1 : ℂ) ^ (n + 1) * (2 : ℂ) ^ n *
        ∑ r ∈ Finset.range m, star (χ r) * cosecRecCoeff m r (n - 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hc : untwistedCosecSum m r n =
        (-1 : ℂ) ^ (n + 1) * (2 : ℂ) ^ n * cosecRecCoeff m r (n - 1) := by
      rw [cosecRecCoeff_def, show (n - 1) + 1 = n by omega]
      have h1 : (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n - 1) = 1 := by
        rw [← pow_add, show n + 1 + (n - 1) = 2 * n by omega, pow_mul]; norm_num
      have h2 : (2 : ℂ) ^ n * (2 : ℂ)⁻¹ ^ n = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
      calc untwistedCosecSum m r n
          = ((-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n - 1)) * ((2 : ℂ) ^ n * (2 : ℂ)⁻¹ ^ n) *
              untwistedCosecSum m r n := by rw [h1, h2, one_mul, one_mul]
        _ = _ := by ring
    rw [star_mul', hc, star_mul', star_mul', conj_cosecRecCoeff, star_pow, star_pow]
    simp only [star_neg, star_one, star_ofNat]; ring
  rw [hunstar, hterm]; ring

end SpectralLGenFun

/-! ### Section 3: Section 6 Example (`c_{m,r}(0)`, `L(1, χ)`, `L(2, χ)`), Erratum & Poly -/

section Section6ExampleAndPoly

private lemma sum_star_dirichlet_eq_zero {m : ℕ} [NeZero m] (hm : 1 < m)
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) :
    ∑ r ∈ Finset.range m, star (χ r) = 0 := by
  have hprim : (star χ).IsPrimitive := star_dirichlet_isPrimitive hχ
  have hne : star χ ≠ 1 := fun h1 ↦ by
    rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at hprim
    omega
  simpa [MulChar.star_apply] using DirichletCharacter.sum_range_eq_zero_of_ne_one (star χ) hne

/-- Explicit rational formula for `c_{m,r}(0)` (`line 1021`):
for `1 ≤ m` and `r < m`, `c_{m,r}(0) = (m^2 - 6mr + 6r^2 - 1) / (6m)`. -/
theorem cosecRecCoeff_zero_eq {m : ℕ} (hm : 1 ≤ m) {r : ℕ} (hr : r < m) :
    cosecRecCoeff m r 0 =
      (((m : ℂ) ^ 2 - 6 * (m : ℂ) * (r : ℂ) + 6 * (r : ℂ) ^ 2 - 1) / (6 * (m : ℂ))) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrec := cosecRecCoeff_recurrence hm (r : ℤ) 0
  rw [Finset.sum_range_one, Nat.sub_zero, zero_add, remMod_of_lt hr] at hrec
  have ha1 : (chebTCoeffOne m 1 : ℂ) = (m : ℂ) ^ 2 := by
    simp [chebTCoeffOne_def]
  have ha2 : (chebTCoeffOne m 2 : ℂ) = (m : ℂ) ^ 2 * ((m : ℂ) ^ 2 - 1) / 6 := by
    simp [chebTCoeffOne_def, Finset.prod_range_succ]; ring
  have hb1 : ∀ x : ℤ, (chebUCoeffOne (x - 1) 1 : ℂ) =
      (x : ℂ) * ((x : ℂ) ^ 2 - 1) / 3 := fun x ↦ by
    simp [chebUCoeffOne_def]; ring
  have hb1a := hb1 ((m : ℤ) - (r : ℤ))
  have hb1b := hb1 (r : ℤ)
  rw [ha1, ha2, show ((m : ℤ) - (r : ℤ) - 1 : ℤ) = ((m : ℤ) - (r : ℤ)) - 1 by ring, hb1a, hb1b]
    at hrec
  apply mul_left_cancel₀ (pow_ne_zero 2 hm0)
  rw [hrec]; push_cast; field_simp [hm0]; ring

/-- Explicit evaluation of `spectralL m χ 1` (`line 1023`):
for `1 < m` (`[NeZero m]`) and primitive `χ`,
`spectralL m χ 1 = (2 / star τ(χ)) * ∑ r ∈ range m, star (χ r) * ((r - m) * r)`. -/
theorem spectralL_one_eq {m : ℕ} [NeZero m] (hm : 1 < m)
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) :
    spectralL m χ 1 =
      (2 / star (gaussSum χ ZMod.stdAddChar)) *
        ∑ r ∈ Finset.range m, star (χ r) * (((r : ℂ) - (m : ℂ)) * (r : ℂ)) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := spectralL_nat_eq hm hχ le_rfl
  rw [Nat.cast_one, pow_one, show 1 + 1 = 2 by norm_num, neg_one_sq, one_mul, Nat.sub_self] at h1
  have hsum : ∑ r ∈ Finset.range m, star (χ r) * cosecRecCoeff m r 0 =
      (6 * (m : ℂ))⁻¹ *
        ((m : ℂ) ^ 2 - 1) * ∑ r ∈ Finset.range m, star (χ r) +
        (m : ℂ)⁻¹ * ∑ r ∈ Finset.range m, star (χ r) * (((r : ℂ) - (m : ℂ)) * (r : ℂ)) := by
    have hsplit : ∑ r ∈ Finset.range m, star (χ r) * cosecRecCoeff m r 0 =
        ∑ r ∈ Finset.range m,
          ((6 * (m : ℂ))⁻¹ * ((m : ℂ) ^ 2 - 1) * star (χ r) +
            (m : ℂ)⁻¹ * (star (χ r) * (((r : ℂ) - (m : ℂ)) * (r : ℂ)))) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [cosecRecCoeff_zero_eq (by omega : 1 ≤ m) (Finset.mem_range.mp hr)]
      field_simp [hm0]; ring
    rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum, sum_star_dirichlet_eq_zero hm hχ, mul_zero, zero_add] at h1
  rw [h1]; field_simp [hm0]

/-- Explicit rational expression for `(m : ℂ) * cosecRecCoeff m r 1` for `1 ≤ m` and `r < m`. -/
theorem cosecRecCoeff_one_eq {m : ℕ} (hm : 1 ≤ m) {r : ℕ} (hr : r < m) :
    (m : ℂ) * cosecRecCoeff m r 1 =
      (-((m : ℂ) ^ 4) + 30 * (m : ℂ) ^ 2 * (r : ℂ) ^ 2 - 60 * (m : ℂ) * (r : ℂ) ^ 3 +
          30 * (r : ℂ) ^ 4 - 10 * (m : ℂ) ^ 2 + 60 * (m : ℂ) * (r : ℂ) -
          60 * (r : ℂ) ^ 2 + 11) / 180 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrec := cosecRecCoeff_recurrence hm (r : ℤ) 1
  rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self,
    remMod_of_lt hr] at hrec
  have ha1 : (chebTCoeffOne m 1 : ℂ) = (m : ℂ) ^ 2 := by
    simp [chebTCoeffOne_def]
  have ha2 : (chebTCoeffOne m 2 : ℂ) = (m : ℂ) ^ 2 * ((m : ℂ) ^ 2 - 1) / 6 := by
    simp [chebTCoeffOne_def, Finset.prod_range_succ]; ring
  have ha3 : (chebTCoeffOne m 3 : ℂ) =
      (m : ℂ) ^ 2 * ((m : ℂ) ^ 2 - 1) * ((m : ℂ) ^ 2 - 4) / 90 := by
    simp [chebTCoeffOne_def, Finset.prod_range_succ]; ring
  have hb2 : ∀ x : ℤ, (chebUCoeffOne (x - 1) 2 : ℂ) =
      (x : ℂ) * ((x : ℂ) ^ 2 - 1) * ((x : ℂ) ^ 2 - 4) / 30 := fun x ↦ by
    simp [chebUCoeffOne_def, Finset.prod_range_succ]; ring
  have hb2a := hb2 ((m : ℤ) - (r : ℤ))
  have hb2b := hb2 (r : ℤ)
  rw [ha1, ha2, ha3, show ((m : ℤ) - (r : ℤ) - 1 : ℤ) = ((m : ℤ) - (r : ℤ)) - 1 by ring,
    hb2a, hb2b, cosecRecCoeff_zero_eq hm hr] at hrec
  apply mul_left_cancel₀ hm0
  have hmul : (m : ℂ) ^ 2 * cosecRecCoeff m r 1 =
      (((m : ℤ) - (r : ℤ) : ℤ) : ℂ) * ((((m : ℤ) - (r : ℤ) : ℤ) : ℂ) ^ 2 - 1) *
          ((((m : ℤ) - (r : ℤ) : ℤ) : ℂ) ^ 2 - 4) / 30 +
        (r : ℂ) * ((r : ℂ) ^ 2 - 1) * ((r : ℂ) ^ 2 - 4) / 30 -
        (m : ℂ) ^ 2 * ((m : ℂ) ^ 2 - 1) * ((m : ℂ) ^ 2 - 4) / 90 / (m : ℂ) -
        (m : ℂ) ^ 2 * ((m : ℂ) ^ 2 - 1) / 6 *
          (((m : ℂ) ^ 2 - 6 * (m : ℂ) * (r : ℂ) + 6 * (r : ℂ) ^ 2 - 1) / (6 * (m : ℂ))) := by
    linear_combination hrec
  rw [show (m : ℂ) * ((m : ℂ) * cosecRecCoeff m r 1) = (m : ℂ) ^ 2 * cosecRecCoeff m r 1 by ring,
    hmul]
  push_cast; field_simp [hm0]; ring

/-- **Repaired evaluation of `spectralL m χ 2`** (`line 1027`):
for `1 < m` (`[NeZero m]`) and primitive `χ`,
`spectralL m χ 2 = -(2 / (3 * star τ(χ))) * ∑ r ∈ range m, star (χ r) * r * (r-m) * (r^2-mr-2)`.
-/
theorem spectralL_two_repaired {m : ℕ} [NeZero m] (hm : 1 < m)
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) :
    spectralL m χ 2 =
      -(2 / (3 * star (gaussSum χ ZMod.stdAddChar))) *
        ∑ r ∈ Finset.range m,
          star (χ r) * ((r : ℂ) * ((r : ℂ) - (m : ℂ)) * ((r : ℂ) ^ 2 - (m : ℂ) * (r : ℂ) - 2)) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 := spectralL_nat_eq hm hχ (n := 2) (by norm_num)
  rw [Nat.cast_ofNat, show 2 + 1 = 3 by norm_num, show (-1 : ℂ) ^ 3 = -1 by norm_num,
    show 2 - 1 = 1 by norm_num] at h2
  have hsum : (m : ℂ) * ∑ r ∈ Finset.range m, star (χ r) * cosecRecCoeff m r 1 =
      ((-((m : ℂ) ^ 4) - 10 * (m : ℂ) ^ 2 + 11) / 180) * ∑ r ∈ Finset.range m, star (χ r) +
        (1 / 6 : ℂ) * ∑ r ∈ Finset.range m,
          star (χ r) * ((r : ℂ) * ((r : ℂ) - (m : ℂ)) *
            ((r : ℂ) ^ 2 - (m : ℂ) * (r : ℂ) - 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [show (m : ℂ) * (star (χ r) * cosecRecCoeff m r 1) =
        star (χ r) * ((m : ℂ) * cosecRecCoeff m r 1) by ring,
      cosecRecCoeff_one_eq (by omega : 1 ≤ m) (Finset.mem_range.mp hr)]
    ring
  rw [show -1 * (2 : ℂ) ^ 2 * ((m : ℂ) / star (gaussSum χ ZMod.stdAddChar)) *
      ∑ r ∈ Finset.range m, star (χ r) * cosecRecCoeff m r 1 =
      -(4 / star (gaussSum χ ZMod.stdAddChar)) *
        ((m : ℂ) * ∑ r ∈ Finset.range m, star (χ r) * cosecRecCoeff m r 1) by ring,
    hsum, sum_star_dirichlet_eq_zero hm hχ, mul_zero, zero_add] at h2
  rw [h2]; ring

/-- **Erratum (`line 1027`)**: disproves the source's formula for `L_{X_m}(2, χ)` with
polynomial factor `(r - 2m)(r - m) r (r + m)` for even primitive `χ`, witnessed at `m = 8` with
`χ = ZMod.χ₈`. -/
theorem not_spectralL_two_literal :
    ¬ (∀ (m : ℕ) [NeZero m], 1 < m → ∀ (χ : DirichletCharacter ℂ m),
      χ.IsPrimitive → χ.Even →
        spectralL m χ 2 =
          -(2 / (3 * star (gaussSum χ ZMod.stdAddChar))) *
            ∑ r ∈ Finset.range m,
              star (χ r) * (((r : ℂ) - 2 * (m : ℂ)) * ((r : ℂ) - (m : ℂ)) * (r : ℂ) *
                ((r : ℂ) + (m : ℂ)))) := by
  intro h
  let χ₈ : DirichletCharacter ℂ 8 := ZMod.χ₈.ringHomComp (Int.castRingHom ℂ)
  have hχ₈_prim : χ₈.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    refine DirichletCharacter.conductor_eq_eight_of_apply_one_ne_apply_five χ₈ ?_
    have h1 : χ₈ (1 : ℤ) = 1 := by simp [χ₈]
    have h5 : χ₈ (5 : ℤ) = -1 := by simp [χ₈]
    rw [h1, h5]; norm_num
  have hχ₈_even : χ₈.Even := by
    rw [DirichletCharacter.Even, show (-1 : ZMod 8) = (7 : ZMod 8) by decide]
    simp [χ₈]
  have hlit := h 8 (by norm_num) χ₈ hχ₈_prim hχ₈_even
  have hrep := spectralL_two_repaired (by norm_num : 1 < 8) hχ₈_prim
  have hsum_eq := hrep.symm.trans hlit
  have hpref : -(2 / (3 * star (gaussSum χ₈ ZMod.stdAddChar))) ≠ 0 := by
    have hτ : star (gaussSum χ₈ ZMod.stdAddChar) ≠ 0 :=
      star_ne_zero.mpr (gaussSum_stdAddChar_ne_zero hχ₈_prim)
    exact neg_ne_zero.mpr (div_ne_zero two_ne_zero (mul_ne_zero (by norm_num) hτ))
  have hcancel := mul_left_cancel₀ hpref hsum_eq
  have hval : ∀ r : ℕ, star (χ₈ r) = ((ZMod.χ₈ (r : ZMod 8) : ℤ) : ℂ) := fun r ↦ by
    simp [χ₈]
  simp_rw [hval, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hcancel
  have hv0 : ZMod.χ₈ (0 : ZMod 8) = 0 := by decide
  have hv1 : ZMod.χ₈ (1 : ZMod 8) = 1 := by decide
  have hv2 : ZMod.χ₈ (2 : ZMod 8) = 0 := by decide
  have hv3 : ZMod.χ₈ (3 : ZMod 8) = -1 := by decide
  have hv4 : ZMod.χ₈ (4 : ZMod 8) = 0 := by decide
  have hv5 : ZMod.χ₈ (5 : ZMod 8) = -1 := by decide
  have hv6 : ZMod.χ₈ (6 : ZMod 8) = 0 := by decide
  have hv7 : ZMod.χ₈ (7 : ZMod 8) = 1 := by decide
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hv0, hv1, hv2, hv3, hv4, hv5, hv6,
    hv7, Int.cast_zero, Int.cast_one, Int.cast_neg] at hcancel
  norm_num at hcancel

private def chebTOneDivMSqPoly (k : ℕ) : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.C ((k.factorial : ℚ)⁻¹) *
    ∏ i ∈ Finset.Ico 1 k,
      MvPolynomial.C ((2 * (i : ℚ) + 1)⁻¹) * (MvPolynomial.X 0 ^ 2 - MvPolynomial.C ((i : ℚ) ^ 2))

private lemma totalDegree_chebTOneDivMSqPoly (k : ℕ) :
    (chebTOneDivMSqPoly k).totalDegree ≤ 2 * (k - 1) := by
  rw [chebTOneDivMSqPoly]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  have hsum : ∑ i ∈ Finset.Ico 1 k,
      (MvPolynomial.C ((2 * (i : ℚ) + 1)⁻¹) *
        (MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C ((i : ℚ) ^ 2))).totalDegree ≤
      ∑ _i ∈ Finset.Ico 1 k, 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add, sub_eq_add_neg, ← MvPolynomial.C_neg]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans (MvPolynomial.totalDegree_pow _ 2) (by simp)
    · rw [MvPolynomial.totalDegree_C]; omega
  refine hsum.trans_eq ?_
  simp [Nat.card_Ico, mul_comm]

private lemma eval_chebTOneDivMSqPoly {k m r : ℕ} (hk : 1 ≤ k) :
    (m : ℂ) ^ 2 * MvPolynomial.eval ![ (m : ℂ), (r : ℂ) ]
        (MvPolynomial.map (algebraMap ℚ ℂ) (chebTOneDivMSqPoly k)) =
      (chebTCoeffOne m k : ℂ) := by
  rw [MvPolynomial.eval_map, chebTOneDivMSqPoly, chebTCoeffOne_def]
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_prod,
    MvPolynomial.eval₂_sub, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, Matrix.cons_val_zero]
  rw [Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot hk]
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    mul_zero, zero_add, div_one, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_prod, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_pow, map_inv₀, map_natCast, map_add, map_mul, map_ofNat, map_one, map_pow]
  rw [Finset.prod_congr rfl fun i _ ↦ ?_]
  · ring
  · rw [div_eq_mul_inv, mul_comm]; push_cast; rfl

private def uPolyEven (k : ℕ) : ℚ[X] :=
  Polynomial.C ((k.factorial : ℚ)⁻¹) *
    ∏ j ∈ Finset.range k,
      Polynomial.C ((2 * (j : ℚ) + 3)⁻¹) * (Polynomial.X - Polynomial.C (((j : ℚ) + 1) ^ 2))

private lemma natDegree_uPolyEven (k : ℕ) : (uPolyEven k).natDegree ≤ k := by
  rw [uPolyEven]
  refine le_trans Polynomial.natDegree_mul_le ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  have hsum : ∑ j ∈ Finset.range k,
      (Polynomial.C ((2 * (j : ℚ) + 3)⁻¹) *
        (Polynomial.X - Polynomial.C (((j : ℚ) + 1) ^ 2))).natDegree ≤
      ∑ _j ∈ Finset.range k, 1 := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    rw [Polynomial.natDegree_X, Polynomial.natDegree_C]
    exact max_le le_rfl (by omega)
  exact hsum.trans_eq (by simp)

private lemma chebUCoeffOne_eq_sum_uPolyEven (k : ℕ) (x : ℤ) :
    (chebUCoeffOne (x - 1) k : ℂ) =
      ∑ t ∈ Finset.range (k + 1),
        (algebraMap ℚ ℂ ((uPolyEven k).coeff t)) * (x : ℂ) ^ (2 * t + 1) := by
  have heval : (chebUCoeffOne (x - 1) k : ℂ) =
      (x : ℂ) * ((uPolyEven k).map (algebraMap ℚ ℂ)).eval ((x : ℂ) ^ 2) := by
    rw [chebUCoeffOne_def, uPolyEven, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      Int.cast_sub, Int.cast_one, sub_add_cancel, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_prod, Complex.ofReal_div,
      Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    rw [mul_assoc]
    have hprod : ∏ j ∈ Finset.range k,
        ((algebraMap ℚ ℂ) (2 * (j : ℚ) + 3)⁻¹ *
          ((x : ℂ) ^ 2 - (algebraMap ℚ ℂ) (((j : ℚ) + 1) ^ 2))) =
        ∏ j ∈ Finset.range k, ((x : ℂ) ^ 2 - ((j : ℂ) + 1) ^ 2) / (2 * (j : ℂ) + 3) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [map_inv₀, map_add, map_mul, map_pow, map_natCast, map_one, map_ofNat]
      rw [div_eq_mul_inv, mul_comm]
    rw [hprod]
    simp only [map_inv₀, map_natCast]
  rw [heval, Polynomial.eval_eq_sum_range' (n := k + 1)
    ((Polynomial.natDegree_map_le (f := algebraMap ℚ ℂ)).trans_lt
      (Nat.lt_succ_of_le (natDegree_uPolyEven k))),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Polynomial.coeff_map, ← pow_mul, pow_succ]; ring

private lemma add_mul_alt_sum_eq {R : Type*} [CommRing R] (a b : R) (N : ℕ) :
    (a + b) * ∑ i ∈ Finset.range (N + 1), (-b) ^ i * a ^ (N - i) =
      a ^ (N + 1) - (-b) ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hsplit : ∑ i ∈ Finset.range (n + 1), (-b) ^ i * a ^ (n + 1 - i) =
        a * ∑ i ∈ Finset.range (n + 1), (-b) ^ i * a ^ (n - i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hi
      rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ']; ring
    rw [Nat.sub_self, pow_zero, mul_one, hsplit, ← mul_assoc, mul_comm (a + b) a, mul_assoc, ih]
    ring

private def oddSumDivPoly (t : ℕ) : MvPolynomial (Fin 2) ℚ :=
  ∑ i ∈ Finset.range (2 * t + 1),
    MvPolynomial.C ((-1 : ℚ) ^ i) * (MvPolynomial.X 0 - MvPolynomial.X 1) ^ (2 * t - i) *
      MvPolynomial.X 1 ^ i

private lemma totalDegree_oddSumDivPoly (t : ℕ) : (oddSumDivPoly t).totalDegree ≤ 2 * t := by
  refine MvPolynomial.totalDegree_finsetSum_le fun i hi ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  refine le_trans (MvPolynomial.totalDegree_mul _ _)
    (le_trans (add_le_add ?_ ?_) (by omega : (2 * t - i) + i ≤ 2 * t))
  · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_pow _ (2 * t - i)).trans ?_
    have h1 : (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ).totalDegree ≤
        1 := by
      rw [sub_eq_add_neg]
      have hneg : (-MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ).totalDegree =
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℚ).totalDegree := by
        classical simp [MvPolynomial.totalDegree, MvPolynomial.support_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      rw [hneg]; simp
    nlinarith
  · exact le_trans (MvPolynomial.totalDegree_pow _ i)
      (by rw [MvPolynomial.totalDegree_X, mul_one])

private lemma mul_eval_oddSumDivPoly (t m r : ℕ) :
    (m : ℂ) * MvPolynomial.eval ![ (m : ℂ), (r : ℂ) ]
        (MvPolynomial.map (algebraMap ℚ ℂ) (oddSumDivPoly t)) =
      ((m : ℂ) - (r : ℂ)) ^ (2 * t + 1) + (r : ℂ) ^ (2 * t + 1) := by
  rw [MvPolynomial.eval_map, oddSumDivPoly]
  simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← MvPolynomial.coe_eval₂Hom, map_pow, map_neg, map_one]
  have hid := add_mul_alt_sum_eq ((m : ℂ) - (r : ℂ)) (r : ℂ) (2 * t)
  rw [show (m : ℂ) - (r : ℂ) + (r : ℂ) = (m : ℂ) by ring] at hid
  have hsum : ∑ i ∈ Finset.range (2 * t + 1),
      (-1 : ℂ) ^ i * ((m : ℂ) - (r : ℂ)) ^ (2 * t - i) * (r : ℂ) ^ i =
      ∑ i ∈ Finset.range (2 * t + 1), (-(r : ℂ)) ^ i * ((m : ℂ) - (r : ℂ)) ^ (2 * t - i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [neg_pow]; ring
  rw [hsum, hid, neg_pow, show (-1 : ℂ) ^ (2 * t + 1) = -1 by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]]
  ring

private def chebUAddDivMPoly (k : ℕ) : MvPolynomial (Fin 2) ℚ :=
  ∑ t ∈ Finset.range (k + 1), MvPolynomial.C ((uPolyEven k).coeff t) * oddSumDivPoly t

private lemma totalDegree_chebUAddDivMPoly (k : ℕ) : (chebUAddDivMPoly k).totalDegree ≤ 2 * k := by
  refine MvPolynomial.totalDegree_finsetSum_le fun t ht ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at ht
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (totalDegree_oddSumDivPoly t).trans (by omega)

private lemma mul_eval_chebUAddDivMPoly (k m r : ℕ) :
    (m : ℂ) * MvPolynomial.eval ![ (m : ℂ), (r : ℂ) ]
        (MvPolynomial.map (algebraMap ℚ ℂ) (chebUAddDivMPoly k)) =
      (chebUCoeffOne ((m : ℤ) - (r : ℤ) - 1) k : ℂ) + (chebUCoeffOne ((r : ℤ) - 1) k : ℂ) := by
  rw [MvPolynomial.eval_map, chebUAddDivMPoly, MvPolynomial.eval₂_sum, Finset.mul_sum]
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
  rw [show ((m : ℤ) - (r : ℤ) - 1 : ℤ) = ((m : ℤ) - (r : ℤ)) - 1 by ring,
    chebUCoeffOne_eq_sum_uPolyEven k ((m : ℤ) - (r : ℤ)), chebUCoeffOne_eq_sum_uPolyEven k (r : ℤ),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h1 := mul_eval_oddSumDivPoly t m r
  rw [MvPolynomial.eval_map] at h1
  rw [mul_left_comm, h1]
  push_cast; ring

private lemma exists_mvPolynomial_mul_cosecRecCoeff_aux (n : ℕ) :
    ∃ Q : MvPolynomial (Fin 2) ℚ, Q.totalDegree ≤ 2 * (n + 1) ∧
      ∀ {m r : ℕ}, 1 ≤ m → r < m →
        (m : ℂ) * cosecRecCoeff m r n =
          MvPolynomial.eval ![ (m : ℂ), (r : ℂ) ] (MvPolynomial.map (algebraMap ℚ ℂ) Q) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hprev : ∀ j ∈ Finset.Ico 1 (n + 1), ∃ Qj : MvPolynomial (Fin 2) ℚ,
        Qj.totalDegree ≤ 2 * (n - j + 1) ∧ ∀ {m r : ℕ}, 1 ≤ m → r < m →
          (m : ℂ) * cosecRecCoeff m r (n - j) =
            MvPolynomial.eval ![ (m : ℂ), (r : ℂ) ] (MvPolynomial.map (algebraMap ℚ ℂ) Qj) :=
      fun j hj ↦ ih (n - j) (by rw [Finset.mem_Ico] at hj; omega)
    choose Qj hQj_deg hQj_eval using hprev
    let sumQ : MvPolynomial (Fin 2) ℚ := ∑ j ∈ (Finset.Ico 1 (n + 1)).attach,
      chebTOneDivMSqPoly (j.1 + 1) * Qj j.1 j.2
    refine ⟨chebUAddDivMPoly (n + 1) - chebTOneDivMSqPoly (n + 2) - sumQ, ?_, ?_⟩
    · have h1 : (chebUAddDivMPoly (n + 1)).totalDegree ≤ 2 * (n + 1) :=
        totalDegree_chebUAddDivMPoly (n + 1)
      have h2 : (chebTOneDivMSqPoly (n + 2)).totalDegree ≤ 2 * (n + 1) := by
        simpa using totalDegree_chebTOneDivMSqPoly (n + 2)
      have h3 : sumQ.totalDegree ≤ 2 * (n + 1) := by
        refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
        have hj' := Finset.mem_Ico.mp j.2
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        have ha := totalDegree_chebTOneDivMSqPoly (j.1 + 1)
        have hb := hQj_deg j.1 j.2
        omega
      rw [sub_eq_add_neg, sub_eq_add_neg]
      have hneg : ∀ p : MvPolynomial (Fin 2) ℚ, (-p).totalDegree = p.totalDegree := fun p ↦ by
        classical
        simp [MvPolynomial.totalDegree, MvPolynomial.support_neg]
      have hsub1 : (chebUAddDivMPoly (n + 1) + -chebTOneDivMSqPoly (n + 2)).totalDegree ≤
          2 * (n + 1) :=
        (MvPolynomial.totalDegree_add _ _).trans (max_le h1 (by rw [hneg]; exact h2))
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le hsub1 (by rw [hneg]; exact h3))
    · intro m r hm hr
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrec := cosecRecCoeff_recurrence hm (r : ℤ) n
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n), Nat.sub_zero,
        remMod_of_lt hr] at hrec
      have ha1 : (chebTCoeffOne m 1 : ℂ) = (m : ℂ) ^ 2 := by
        simp [chebTCoeffOne_def]
      have hsum_rec :
          (m : ℂ) * ∑ j ∈ Finset.Ico 1 (n + 1),
              (chebTCoeffOne m (j + 1) : ℂ) * cosecRecCoeff m r (n - j) =
            (m : ℂ) ^ 2 * MvPolynomial.eval ![ (m : ℂ), (r : ℂ) ]
              (MvPolynomial.map (algebraMap ℚ ℂ) sumQ) := by
        rw [← Finset.sum_attach (Finset.Ico 1 (n + 1))
          (fun j ↦ (chebTCoeffOne m (j + 1) : ℂ) * cosecRecCoeff m r (n - j))]
        simp only [sumQ, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, MvPolynomial.eval_mul]
        have hT := eval_chebTOneDivMSqPoly (k := j.1 + 1) (m := m) (r := r) (by omega)
        have hQ := hQj_eval j.1 j.2 hm hr
        calc (m : ℂ) * ((chebTCoeffOne m (j.1 + 1) : ℂ) * cosecRecCoeff m r (n - j.1))
            = (chebTCoeffOne m (j.1 + 1) : ℂ) * ((m : ℂ) * cosecRecCoeff m r (n - j.1)) := by ring
          _ = ((m : ℂ) ^ 2 * MvPolynomial.eval ![ (m : ℂ), (r : ℂ) ]
                (MvPolynomial.map (algebraMap ℚ ℂ) (chebTOneDivMSqPoly (j.1 + 1)))) *
              MvPolynomial.eval ![ (m : ℂ), (r : ℂ) ]
                (MvPolynomial.map (algebraMap ℚ ℂ) (Qj j.1 j.2)) := by rw [hT, hQ]
          _ = _ := by ring
      have hLHS : (m : ℂ) ^ 2 * ((m : ℂ) * cosecRecCoeff m r n) =
          (m : ℂ) ^ 2 * MvPolynomial.eval ![ (m : ℂ), (r : ℂ) ]
            (MvPolynomial.map (algebraMap ℚ ℂ)
              (chebUAddDivMPoly (n + 1) - chebTOneDivMSqPoly (n + 2) - sumQ)) := by
        have hmul_rec := congrArg ((m : ℂ) * ·) hrec
        rw [ha1, mul_add, mul_sub, hsum_rec] at hmul_rec
        have hU := mul_eval_chebUAddDivMPoly (n + 1) m r
        have hT := eval_chebTOneDivMSqPoly (k := n + 2) (m := m) (r := r) (by omega)
        have hdiv : (m : ℂ) * ((chebTCoeffOne m (n + 2) : ℂ) / (m : ℂ)) =
            (chebTCoeffOne m (n + 2) : ℂ) := mul_div_cancel₀ _ hm0
        rw [hdiv, ← hT, ← hU] at hmul_rec
        simp only [map_sub]
        linear_combination hmul_rec
      exact mul_left_cancel₀ (pow_ne_zero 2 hm0) hLHS

private lemma eval_map_zero_right_natDegree_le (Q : MvPolynomial (Fin 2) ℚ) :
    (MvPolynomial.eval₂ Polynomial.C ![ Polynomial.X, (0 : ℝ[X]) ]
      (MvPolynomial.map (algebraMap ℚ ℝ) Q)).natDegree ≤ Q.totalDegree := by
  have hq : MvPolynomial.eval₂ Polynomial.C ![ Polynomial.X, (0 : ℝ[X]) ]
      (MvPolynomial.map (algebraMap ℚ ℝ) Q) =
      ∑ d ∈ (MvPolynomial.map (algebraMap ℚ ℝ) Q).support,
        Polynomial.C ((MvPolynomial.map (algebraMap ℚ ℝ) Q).coeff d) *
          (Polynomial.X ^ (d 0) * (0 : ℝ[X]) ^ (d 1)) := by
    rw [MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Fin.prod_univ_two]; rfl
  rw [hq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
  have hdQ : d ∈ Q.support := MvPolynomial.support_map_subset _ _ hd
  have hle : d 0 + d 1 ≤ Q.totalDegree := by
    have h := MvPolynomial.le_totalDegree hdQ
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using h
  by_cases hd1 : d 1 = 0
  · simp only [hd1, pow_zero, mul_one]
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans
      (by omega))
  · simp [zero_pow hd1]

private lemma eval_map_zero_right_eq_eval (Q : MvPolynomial (Fin 2) ℚ) (m : ℕ) :
    (((MvPolynomial.eval₂ Polynomial.C ![ Polynomial.X, (0 : ℝ[X]) ]
        (MvPolynomial.map (algebraMap ℚ ℝ) Q)).eval (m : ℝ) : ℝ) : ℂ) =
      MvPolynomial.eval ![ (m : ℂ), (0 : ℂ) ] (MvPolynomial.map (algebraMap ℚ ℂ) Q) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval₂_map]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add, Polynomial.eval_add, Complex.ofReal_add]
    rw [hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · have h0 : ![ Polynomial.X, (0 : ℝ[X]) ] ⟨0, by decide⟩ = Polynomial.X := rfl
      have h0C : ![ (m : ℂ), (0 : ℂ) ] ⟨0, by decide⟩ = (m : ℂ) := rfl
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul,
        Complex.ofReal_mul]
      rw [hp, h0, h0C, Polynomial.eval_X, Complex.ofReal_natCast]
    · have h1 : ![ Polynomial.X, (0 : ℝ[X]) ] ⟨1, by decide⟩ = 0 := rfl
      have h1C : ![ (m : ℂ), (0 : ℂ) ] ⟨1, by decide⟩ = 0 := rfl
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul,
        Complex.ofReal_mul]
      rw [h1, h1C, Polynomial.eval_zero, Complex.ofReal_zero, mul_zero, mul_zero]

/-- **Polynomiality of `m * c_{m,r}(n)`** (`lines 1029–1030`):
for every `n : ℕ`, there exists `Q : MvPolynomial (Fin 2) ℚ` of `totalDegree = 2 * (n + 1)`
such that `(m : ℂ) * cosecRecCoeff m r n = eval ![m, r] (map (algebraMap ℚ ℂ) Q)` for all
`1 ≤ m`, `r < m`.
-/
theorem exists_mvPolynomial_mul_cosecRecCoeff (n : ℕ) :
    ∃ Q : MvPolynomial (Fin 2) ℚ, Q.totalDegree = 2 * (n + 1) ∧
      ∀ {m r : ℕ}, 1 ≤ m → r < m →
        (m : ℂ) * cosecRecCoeff m r n =
          MvPolynomial.eval ![ (m : ℂ), (r : ℂ) ] (MvPolynomial.map (algebraMap ℚ ℂ) Q) := by
  obtain ⟨Q, hdeg, heval⟩ := exists_mvPolynomial_mul_cosecRecCoeff_aux n
  refine ⟨Q, le_antisymm hdeg ?_, heval⟩
  by_contra hlt
  rw [not_le] at hlt
  set q : ℝ[X] := MvPolynomial.eval₂ Polynomial.C ![ Polynomial.X, (0 : ℝ[X]) ]
    (MvPolynomial.map (algebraMap ℚ ℝ) Q)
  have hq_deg0 : q.natDegree ≤ Q.totalDegree := eval_map_zero_right_natDegree_le Q
  have hq_deg : q.natDegree ≤ 2 * n + 1 := by omega
  have hq_eval (m : ℕ) (hm : 1 ≤ m) :
      |q.eval (m : ℝ)| = (2 : ℝ)⁻¹ ^ (n + 1) * cosecSumBasic m 0 (2 * (n + 1)) := by
    have hC := eval_map_zero_right_eq_eval Q m
    change ((q.eval (m : ℝ) : ℝ) : ℂ) = _ at hC
    have hev := heval hm (by omega : 0 < m)
    simp only [Nat.cast_zero] at hev
    rw [← hC, cosecRecCoeff_def, mul_left_comm, mul_untwistedCosecSum_zero] at hev
    have heqR : q.eval (m : ℝ) =
        (-1 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ (n + 1) * cosecSumBasic m 0 (2 * (n + 1)) := by
      have hC' : ((q.eval (m : ℝ) : ℝ) : ℂ) =
          ((((-1 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ (n + 1) * cosecSumBasic m 0 (2 * (n + 1)) : ℝ) : ℂ)) := by
        push_cast; exact hev.symm
      exact Complex.ofReal_injective hC'
    have hcs_nn : 0 ≤ cosecSumBasic m 0 (2 * (n + 1)) := by
      rw [cosecSumBasic_def, twistDelta_zero]; simp_rw [add_zero]
      exact Finset.sum_nonneg fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        exact pow_nonneg (inv_nonneg.mpr (sin_div_pos_of_mem_Ioo hj.1 hj.2).le) _
    rw [heqR, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), abs_of_nonneg hcs_nn]
  let c : ℝ := (2 : ℝ)⁻¹ ^ (n + 1) * Real.pi⁻¹ ^ (2 * (n + 1))
  have hc_pos : 0 < c := by positivity
  have hlower (m : ℕ) (hm : 2 ≤ m) :
      c * (m : ℝ) ^ (2 * (n + 1)) ≤ |q.eval (m : ℝ)| := by
    rw [hq_eval m (by omega), cosecSumBasic_def, twistDelta_zero]; simp_rw [add_zero]
    have h1 : (Real.sin ((1 : ℕ) * Real.pi / m))⁻¹ ^ (2 * (n + 1)) ≤
        ∑ j ∈ Finset.Ico 1 m, (Real.sin ((j : ℝ) * Real.pi / m))⁻¹ ^ (2 * (n + 1)) :=
      Finset.single_le_sum (f := fun j : ℕ ↦
          (Real.sin ((j : ℝ) * Real.pi / m))⁻¹ ^ (2 * (n + 1)))
        (fun j hj ↦ by
          rw [Finset.mem_Ico] at hj
          exact pow_nonneg (inv_nonneg.mpr (sin_div_pos_of_mem_Ioo hj.1 hj.2).le) _)
        (Finset.mem_Ico.mpr ⟨le_rfl, hm⟩)
    have hsin_pos : 0 < Real.sin (Real.pi / m) := by
      simpa using sin_div_pos_of_mem_Ioo (m := m) (j := 1) Nat.one_pos hm
    have hsin_le : Real.sin (Real.pi / m) ≤ Real.pi / m := Real.sin_le (by positivity)
    have hinv_le : (m : ℝ) / Real.pi ≤ (Real.sin (Real.pi / m))⁻¹ := by
      rw [div_eq_mul_inv, ← div_eq_mul_inv, ← inv_div Real.pi (m : ℝ)]
      exact inv_anti₀ hsin_pos hsin_le
    have hpow_le : ((m : ℝ) / Real.pi) ^ (2 * (n + 1)) ≤
        (Real.sin ((1 : ℕ) * Real.pi / m))⁻¹ ^ (2 * (n + 1)) := by
      simpa using pow_le_pow_left₀ (by positivity) hinv_le (2 * (n + 1))
    calc c * (m : ℝ) ^ (2 * (n + 1))
        = (2 : ℝ)⁻¹ ^ (n + 1) * ((m : ℝ) / Real.pi) ^ (2 * (n + 1)) := by
          dsimp only [c]; rw [div_pow]; ring
      _ ≤ (2 : ℝ)⁻¹ ^ (n + 1) * _ :=
          mul_le_mul_of_nonneg_left (hpow_le.trans h1) (by positivity)
  let B : ℝ := ∑ k ∈ Finset.range (q.natDegree + 1), |q.coeff k|
  have hupper (m : ℕ) (hm : 1 ≤ m) : |q.eval (m : ℝ)| ≤ B * (m : ℝ) ^ (2 * n + 1) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (le_refl q.natDegree))]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range (q.natDegree + 1), |q.coeff k * (m : ℝ) ^ k|
        = ∑ k ∈ Finset.range (q.natDegree + 1), |q.coeff k| * (m : ℝ) ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ by
            rw [abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))]
      _ ≤ ∑ k ∈ Finset.range (q.natDegree + 1), |q.coeff k| * (m : ℝ) ^ (2 * n + 1) := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hm1 ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hq_deg))
            (abs_nonneg _)
      _ = B * (m : ℝ) ^ (2 * n + 1) := by rw [← Finset.sum_mul]
  let M : ℕ := Nat.ceil (B / c) + 2
  have hM2 : 2 ≤ M := by omega
  have hM_bound := (hlower M hM2).trans (hupper M (by omega))
  have hpow_pos : (0 : ℝ) < (M : ℝ) ^ (2 * n + 1) := by positivity
  have hcm : c * (M : ℝ) ≤ B := by
    have hMpow : (M : ℝ) ^ (2 * (n + 1)) = (M : ℝ) * (M : ℝ) ^ (2 * n + 1) := by
      rw [← pow_succ']; congr 1
    rw [hMpow] at hM_bound
    exact le_of_mul_le_mul_right (by linarith [hM_bound]) hpow_pos
  have hB_lt : B < c * (M : ℝ) := by
    have hceil : B / c ≤ (Nat.ceil (B / c) : ℝ) := Nat.le_ceil _
    have hM_gt : B / c < (M : ℝ) := by dsimp only [M]; push_cast; linarith
    exact (div_lt_iff₀' hc_pos).mp hM_gt
  linarith

private lemma totalDegree_C_mul_eq {σ R : Type*} [CommRing R] [IsDomain R] {c : R} (hc : c ≠ 0)
    (p : MvPolynomial σ R) : (MvPolynomial.C c * p).totalDegree = p.totalDegree := by
  classical
  refine le_antisymm ((MvPolynomial.totalDegree_mul _ _).trans (by simp)) ?_
  refine MvPolynomial.totalDegree_le_of_support_subset fun d hd ↦ ?_
  rw [MvPolynomial.mem_support_iff] at hd ⊢
  rw [MvPolynomial.C_mul', MvPolynomial.coeff_smul, smul_eq_mul]
  exact mul_ne_zero hc hd

/-- **Polynomiality of `spectralL m χ n`** (`lines 1030–1033`):
for `1 < m` (`[NeZero m]`), primitive `χ`, and `1 ≤ n`, there exists `P : MvPolynomial (Fin 2) ℂ` of
`totalDegree = 2 * n` such that
`spectralL m χ n = ∑ r ∈ range m, star (χ r) * eval ![r, m] P`. -/
theorem exists_mvPolynomial_spectralL {m : ℕ} [NeZero m] (hm : 1 < m)
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) {n : ℕ} (hn : 1 ≤ n) :
    ∃ P : MvPolynomial (Fin 2) ℂ, P.totalDegree = 2 * n ∧
      spectralL m χ (n : ℂ) =
        ∑ r ∈ Finset.range m, star (χ r) * MvPolynomial.eval ![ (r : ℂ), (m : ℂ) ] P := by
  obtain ⟨Q, hQ_deg, hQ_eval⟩ := exists_mvPolynomial_mul_cosecRecCoeff (n - 1)
  let c : ℂ := (-1 : ℂ) ^ (n + 1) * (2 : ℂ) ^ n / star (gaussSum χ ZMod.stdAddChar)
  have hc_ne : c ≠ 0 := by
    have hτ : star (gaussSum χ ZMod.stdAddChar) ≠ 0 :=
      star_ne_zero.mpr (gaussSum_stdAddChar_ne_zero hχ)
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ two_ne_zero)) hτ
  let P : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C c * MvPolynomial.renameEquiv ℂ (Equiv.swap 0 1)
      (MvPolynomial.map (algebraMap ℚ ℂ) Q)
  refine ⟨P, ?_, ?_⟩
  · dsimp only [P]
    rw [totalDegree_C_mul_eq hc_ne, MvPolynomial.totalDegree_renameEquiv,
      show (MvPolynomial.map (algebraMap ℚ ℂ) Q).totalDegree = Q.totalDegree by
        simp [MvPolynomial.totalDegree,
          MvPolynomial.support_map_of_injective _ (RingHom.injective (algebraMap ℚ ℂ))],
      hQ_deg, show 2 * (n - 1 + 1) = 2 * n by omega]
  · rw [spectralL_nat_eq hm hχ hn]
    have hswap (r : ℕ) : MvPolynomial.eval ![ (r : ℂ), (m : ℂ) ] P =
        c * MvPolynomial.eval ![ (m : ℂ), (r : ℂ) ] (MvPolynomial.map (algebraMap ℚ ℂ) Q) := by
      dsimp only [P]
      rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.renameEquiv_apply,
        MvPolynomial.eval_rename,
        show (![ (r : ℂ), (m : ℂ) ] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![ (m : ℂ), (r : ℂ) ] from
          funext fun i ↦ by fin_cases i <;> rfl]
    simp_rw [hswap]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [← hQ_eval (by omega : 1 ≤ m) (Finset.mem_range.mp hr)]
    dsimp only [c]; ring

end Section6ExampleAndPoly

end

end Papers.arxiv_2305_00202
