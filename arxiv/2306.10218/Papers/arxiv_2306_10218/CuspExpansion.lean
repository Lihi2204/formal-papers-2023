module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Akbary, Zafer Selcuk Aygin, "Bounds
   for orders of zeros of a class of Eisenstein series and their applications on dual pairs of
   eta quotients", arXiv:2306.10218, https://arxiv.org/abs/2306.10218, DOI:
   https://doi.org/10.1090/proc/16533. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10218.Defs
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Cusp Expansions of Scaled Eisenstein Series

Formalization of Section 2 (Lemma 2.1) and the prime-power cusp
expansion specialization (eq. `eqexpf`) of Akbary–Aygin (`arXiv:2306.10218`), together with the
bridge from local cusp `q`-expansion coefficients to
`TauCeti.ModularForm.orderAtCuspTranslationOrbit` and the non-cuspidality and coefficient
uniqueness results for `ℰ_k(p^m)`.

## Main declarations

- `cuspBezoutF`, `cuspBezoutH`, `cuspRootOfUnity`, `not_dvd_mul_cuspBezoutF_prime`: unimodular
  factorization of `[[at, bt], [c, d]]` and the root-of-unity factor `ω_{M, t}`.
- `cuspExpMult_dvd_mul`, `cuspExpMult_pos`, `cuspExpMult_cast_mul_gcd_div`: integrality and
  positivity of the cusp exponent multiplier `gcd(t, c)^2 * N / (t * gcd(c^2, N))`.
- `eisensteinSeries_scale_slash_hasSum`, `eisensteinSpace_cusp_expansion`: single-term cusp
  expansion (eq. `mar01`) and Lemma 2.1.
- `orderAtCuspTranslationOrbit_gamma0CuspOfSL2Z`, `eisensteinSpace_cusp_qExpansion_coeff`,
  `qExpansion_coeff_eq_zero_of_lt_orderAtCuspTranslationOrbit`,
  `orderAtCuspTranslationOrbit_eq_zero_of_constCoeff_ne_zero`: `qExpansion` coefficient extraction
  and order-of-vanishing bridge at `Γ₀(N)` cusps.
- `cuspExpMult_prime_pow`, `cuspRootOfUnity_prime_pow_of_lt`,
  `eisensteinSpace_prime_pow_constCoeff_eq`,
  `exists_cusp_order_eq_zero_of_mem_eisensteinSpace_prime_pow`,
  `eisensteinSpace_prime_pow_coeff_unique`: prime-power specialization (eq. `eqexpf`),
  non-cuspidality of nonzero forms in `ℰ_k(p^m)`, and uniqueness of coefficients `r_{p^j}`.

## Axioms

All results in this module use only standard Lean axioms.
-/

public section

open scoped ArithmeticFunction.sigma MatrixGroups ModularForm Manifold Pointwise Topology
open Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup UpperHalfPlane

namespace Papers.arxiv_2306_10218

/-! ### Unimodular factorization and cusp root of unity (eqs. `exp2`–`exp3`, `gz`, `bg`) -/

/-- The Bezout coefficient `f` in the unimodular factorization `e * h - f * g = 1` where
`e = a * t / gcd(c, t)` and `g = c / gcd(c, t)`. -/
def cuspBezoutF (M : SL(2, ℤ)) (t : ℕ) : ℤ :=
  -Int.gcdB ((M 0 0 * (t : ℤ)) / (Int.gcd (M 1 0) t : ℤ))
    ((M 1 0) / (Int.gcd (M 1 0) t : ℤ))

theorem cuspBezoutF_def (M : SL(2, ℤ)) (t : ℕ) :
    cuspBezoutF M t =
      -Int.gcdB ((M 0 0 * (t : ℤ)) / (Int.gcd (M 1 0) t : ℤ))
        ((M 1 0) / (Int.gcd (M 1 0) t : ℤ)) := by rfl

/-- The Bezout coefficient `h` in the unimodular factorization `e * h - f * g = 1` where
`e = a * t / gcd(c, t)` and `g = c / gcd(c, t)`. -/
def cuspBezoutH (M : SL(2, ℤ)) (t : ℕ) : ℤ :=
  Int.gcdA ((M 0 0 * (t : ℤ)) / (Int.gcd (M 1 0) t : ℤ))
    ((M 1 0) / (Int.gcd (M 1 0) t : ℤ))

theorem cuspBezoutH_def (M : SL(2, ℤ)) (t : ℕ) :
    cuspBezoutH M t =
      Int.gcdA ((M 0 0 * (t : ℤ)) / (Int.gcd (M 1 0) t : ℤ))
        ((M 1 0) / (Int.gcd (M 1 0) t : ℤ)) := by rfl

private lemma int_gcd_pow_natCast (p i j : ℕ) :
    Int.gcd ((p : ℤ) ^ i) ((p ^ j : ℕ) : ℤ) = p ^ min i j := by
  rw [← Nat.cast_pow, Int.gcd_natCast_natCast]
  rcases le_total i j with hle | hle
  · rw [Nat.min_eq_left hle, Nat.gcd_eq_left (Nat.pow_dvd_pow p hle)]
  · rw [Nat.min_eq_right hle, Nat.gcd_eq_right (Nat.pow_dvd_pow p hle)]

/-- For `t > 0` and `M = [[a, b], [c, d]] ∈ SL(2, ℤ)`, the integers `e = a * t / gcd(c, t)` and
`g = c / gcd(c, t)` are coprime. -/
theorem cuspBezout_gcd_eq_one (M : SL(2, ℤ)) {t : ℕ} (ht : 0 < t) :
    Int.gcd ((M 0 0 * (t : ℤ)) / (Int.gcd (M 1 0) t : ℤ))
      ((M 1 0) / (Int.gcd (M 1 0) t : ℤ)) = 1 := by
  set δ : ℕ := Int.gcd (M 1 0) t
  have hδpos : 0 < δ := Int.gcd_pos_of_ne_zero_right (M 1 0) (by exact_mod_cast ht.ne')
  have hδc : (δ : ℤ) ∣ M 1 0 := Int.gcd_dvd_left (M 1 0) t
  have hδt : (δ : ℤ) ∣ (t : ℤ) := Int.gcd_dvd_right (M 1 0) t
  rw [Int.mul_ediv_assoc (M 0 0) hδt]
  have hcop_ag : IsCoprime (M 0 0) ((M 1 0) / (δ : ℤ)) := by
    refine ⟨M 1 1, -(M 0 1 * (δ : ℤ)), ?_⟩
    have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
      have h := M.prop; rw [Matrix.det_fin_two] at h; exact h
    have hmul : (M 1 0) / (δ : ℤ) * (δ : ℤ) = M 1 0 := Int.ediv_mul_cancel hδc
    linear_combination hdet - M 0 1 * hmul
  have hcop_tg : IsCoprime ((t : ℤ) / (δ : ℤ)) ((M 1 0) / (δ : ℤ)) := by
    have hbez := Int.gcd_eq_gcd_ab (M 1 0) t
    refine ⟨Int.gcdB (M 1 0) t, Int.gcdA (M 1 0) t, ?_⟩
    apply mul_right_cancel₀ (show (δ : ℤ) ≠ 0 by exact_mod_cast hδpos.ne')
    have h1 : (t : ℤ) / (δ : ℤ) * (δ : ℤ) = (t : ℤ) := Int.ediv_mul_cancel hδt
    have h2 : M 1 0 / (δ : ℤ) * (δ : ℤ) = M 1 0 := Int.ediv_mul_cancel hδc
    linear_combination Int.gcdB (M 1 0) t * h1 + Int.gcdA (M 1 0) t * h2 - hbez
  exact Int.isCoprime_iff_gcd_eq_one.mp (hcop_ag.mul_left hcop_tg)

/-- The Bezout determinant identity `e * h - f * g = 1` (eq. `exp2`). -/
theorem cuspBezout_det (M : SL(2, ℤ)) {t : ℕ} (ht : 0 < t) :
    ((M 0 0 * (t : ℤ)) / (Int.gcd (M 1 0) t : ℤ)) * cuspBezoutH M t -
      cuspBezoutF M t * ((M 1 0) / (Int.gcd (M 1 0) t : ℤ)) = 1 := by
  rw [cuspBezoutH_def, cuspBezoutF_def]
  have hbez := Int.gcd_eq_gcd_ab
    ((M 0 0 * (t : ℤ)) / (Int.gcd (M 1 0) t : ℤ))
    ((M 1 0) / (Int.gcd (M 1 0) t : ℤ))
  rw [cuspBezout_gcd_eq_one M ht, Nat.cast_one] at hbez
  linarith

/-- The root-of-unity factor `ω_{M, t}` appearing in the cusp expansion of `E_k(tz)` at `M • ∞`. -/
noncomputable def cuspRootOfUnity (M : SL(2, ℤ)) (t : ℕ) : ℂ :=
  if (t : ℤ) ∣ M 1 0 then 1
  else Complex.exp (-2 * Real.pi * Complex.I * (Int.gcd (M 1 0) t : ℂ) *
    (M 1 1 : ℂ) * (cuspBezoutF M t : ℂ) / (t : ℂ))

theorem cuspRootOfUnity_def (M : SL(2, ℤ)) (t : ℕ) :
    cuspRootOfUnity M t =
      if (t : ℤ) ∣ M 1 0 then 1
      else Complex.exp (-2 * Real.pi * Complex.I * (Int.gcd (M 1 0) t : ℂ) *
        (M 1 1 : ℂ) * (cuspBezoutF M t : ℂ) / (t : ℂ)) := by rfl

theorem cuspRootOfUnity_ne_zero (M : SL(2, ℤ)) (t : ℕ) : cuspRootOfUnity M t ≠ 0 := by
  rw [cuspRootOfUnity_def]
  split_ifs
  · exact one_ne_zero
  · exact Complex.exp_ne_zero _

theorem cuspRootOfUnity_eq_one_of_dvd {M : SL(2, ℤ)} {t : ℕ} (h : (t : ℤ) ∣ M 1 0) :
    cuspRootOfUnity M t = 1 := by
  simp [cuspRootOfUnity_def, h]

/-- For every `t > 0`, `cuspRootOfUnity M t` equals the exponential formula unconditionally
(when `t ∣ M 1 0`, the exponent is an integer multiple of `2πi`). -/
theorem cuspRootOfUnity_eq_exp (M : SL(2, ℤ)) {t : ℕ} (ht : 0 < t) :
    cuspRootOfUnity M t =
      Complex.exp (-2 * Real.pi * Complex.I * (Int.gcd (M 1 0) t : ℂ) *
        (M 1 1 : ℂ) * (cuspBezoutF M t : ℂ) / (t : ℂ)) := by
  rw [cuspRootOfUnity_def]
  split_ifs with h
  · have hgcd : Int.gcd (M 1 0) t = t := by
      have hdvd : t ∣ (M 1 0).natAbs := Int.natCast_dvd.mp h
      simpa [Int.gcd] using Nat.gcd_eq_right hdvd
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [hgcd]
    have hexp :
        -2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (M 1 1 : ℂ) * (cuspBezoutF M t : ℂ) / (t : ℂ) =
          ((-(M 1 1 * cuspBezoutF M t) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [ht0]
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  · rfl

/-- For a prime `p`, `0 < i < j`, and `M ∈ SL(2, ℤ)` with `M 1 0 = p^i`, the prime `p` does not
divide `M 1 1 * cuspBezoutF M (p^j)`. -/
theorem not_dvd_mul_cuspBezoutF_prime {p : ℕ} (hp : p.Prime) {i j : ℕ} (hi : 0 < i) (hij : i < j)
    {M : SL(2, ℤ)} (hM : M 1 0 = (p ^ i : ℤ)) :
    ¬ (p : ℤ) ∣ M 1 1 * cuspBezoutF M (p ^ j) := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpi_dvd : (p : ℤ) ∣ (p ^ i : ℤ) := by
    exact_mod_cast dvd_pow_self p hi.ne'
  have hndvd_d : ¬ (p : ℤ) ∣ M 1 1 := fun hd ↦ by
    have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
      have h := M.prop; rw [Matrix.det_fin_two] at h; exact h
    have h1 : (p : ℤ) ∣ 1 := by
      rw [← hdet, hM]
      exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hpi_dvd _)
    exact hp_int.not_isUnit (isUnit_of_dvd_one h1)
  have hndvd_f : ¬ (p : ℤ) ∣ cuspBezoutF M (p ^ j) := fun hf ↦ by
    have hbez := cuspBezout_det M (t := p ^ j) (pow_pos hp.pos j)
    have hgcd : Int.gcd (M 1 0) ((p ^ j : ℕ) : ℤ) = p ^ i := by
      rw [hM, int_gcd_pow_natCast, Nat.min_eq_left hij.le]
    have he_dvd : (p : ℤ) ∣ (M 0 0 * ((p ^ j : ℕ) : ℤ)) / (Int.gcd (M 1 0) (p ^ j) : ℤ) := by
      rw [show (Int.gcd (M 1 0) (p ^ j) : ℤ) = (p ^ i : ℤ) by
        rw [← Nat.cast_pow p j, hgcd, Nat.cast_pow]]
      have hpow : ((p ^ j : ℕ) : ℤ) = ((p ^ (j - i) : ℕ) : ℤ) * (p ^ i : ℤ) := by
        exact_mod_cast (show p ^ j = p ^ (j - i) * p ^ i by
          rw [← pow_add, Nat.sub_add_cancel hij.le])
      rw [hpow, ← mul_assoc, Int.mul_ediv_cancel _ (by exact_mod_cast (pow_pos hp.pos i).ne')]
      have hpji : (p : ℤ) ∣ ((p ^ (j - i) : ℕ) : ℤ) := by
        exact_mod_cast dvd_pow_self p (by omega)
      exact dvd_mul_of_dvd_right hpji _
    have h1 : (p : ℤ) ∣ 1 := by
      rw [← hbez]
      exact dvd_sub (dvd_mul_of_dvd_left he_dvd _) (dvd_mul_of_dvd_left hf _)
    exact hp_int.not_isUnit (isUnit_of_dvd_one h1)
  intro hmul
  rcases hp_int.dvd_or_dvd hmul with hd | hf
  · exact hndvd_d hd
  · exact hndvd_f hf

/-! ### Integrality and positivity of the cusp exponent multiplier -/

/-- For `t ∣ N` (`N > 0`) and any `c : ℤ`, `t * gcd(c^2, N)` divides `gcd(c, t)^2 * N`. -/
theorem cuspExpMult_dvd_mul {t N : ℕ} (hN : 0 < N) (htN : t ∣ N) (c : ℤ) :
    (t * Nat.gcd (c.natAbs ^ 2) N) ∣ (Int.gcd c t ^ 2 * N) := by
  have ht : 0 < t := Nat.pos_of_dvd_of_pos htN hN
  by_cases hc : c = 0
  · subst hc
    simp only [Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Nat.gcd_zero_left, Int.gcd_zero_left, Int.natAbs_natCast]
    exact ⟨t, by ring⟩
  · have ha : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc
    rw [show Int.gcd c t = Nat.gcd c.natAbs t by simp [Int.gcd]]
    have h1 : t * Nat.gcd (c.natAbs ^ 2) N ≠ 0 :=
      Nat.mul_ne_zero ht.ne' (Nat.gcd_pos_of_pos_right _ hN).ne'
    have h2 : Nat.gcd c.natAbs t ^ 2 * N ≠ 0 :=
      Nat.mul_ne_zero (pow_ne_zero 2 (Nat.gcd_pos_of_pos_right _ ht).ne') hN.ne'
    rw [← Nat.factorization_le_iff_dvd h1 h2]
    intro p
    have hle_tN : t.factorization p ≤ N.factorization p :=
      (Nat.factorization_le_iff_dvd ht.ne' hN.ne').mpr htN p
    simp only [Nat.factorization_mul ht.ne' (Nat.gcd_pos_of_pos_right _ hN).ne',
      Nat.factorization_mul (pow_ne_zero 2 (Nat.gcd_pos_of_pos_right _ ht).ne') hN.ne',
      Nat.factorization_gcd (pow_ne_zero 2 ha) hN.ne', Nat.factorization_gcd ha ht.ne',
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.inf_apply, Finsupp.smul_apply, smul_eq_mul]
    omega

/-- The cusp exponent multiplier is strictly positive whenever `t ∣ N` and `0 < N`. -/
theorem cuspExpMult_pos {t N : ℕ} (hN : 0 < N) (htN : t ∣ N) (c : ℤ) :
    0 < cuspExpMult t c N := by
  rw [cuspExpMult_def]
  have ht : 0 < t := Nat.pos_of_dvd_of_pos htN hN
  have hden : 0 < t * Nat.gcd (c.natAbs ^ 2) N :=
    Nat.mul_pos ht (Nat.gcd_pos_of_pos_right _ hN)
  have hnum : 0 < Int.gcd c t ^ 2 * N :=
    Nat.mul_pos (pow_pos (Int.gcd_pos_of_ne_zero_right c (by exact_mod_cast ht.ne')) 2) hN
  exact Nat.div_pos (Nat.le_of_dvd hnum (cuspExpMult_dvd_mul hN htN c)) hden

/-- Exact real-number ratio identity for `cuspExpMult`:
`cuspExpMult t c N * gcd(c^2, N) / N = gcd(c, t)^2 / t`. -/
theorem cuspExpMult_cast_mul_gcd_div {t N : ℕ} (hN : 0 < N) (htN : t ∣ N) (c : ℤ) :
    (cuspExpMult t c N : ℝ) * (Nat.gcd (c.natAbs ^ 2) N : ℝ) / (N : ℝ) =
      (Int.gcd c t : ℝ) ^ 2 / (t : ℝ) := by
  have ht : 0 < t := Nat.pos_of_dvd_of_pos htN hN
  have hmul : cuspExpMult t c N * (t * Nat.gcd (c.natAbs ^ 2) N) = Int.gcd c t ^ 2 * N := by
    rw [cuspExpMult_def]
    exact Nat.div_mul_cancel (cuspExpMult_dvd_mul hN htN c)
  have hmulR : (cuspExpMult t c N : ℝ) * ((t : ℝ) * (Nat.gcd (c.natAbs ^ 2) N : ℝ)) =
      (Int.gcd c t : ℝ) ^ 2 * (N : ℝ) := by exact_mod_cast hmul
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [ht0, hN0]
  linarith

/-! ### Single-term cusp expansion (eq. `mar01`) and Lemma 2.1 -/

private lemma eisensteinSeries_shift_int {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k)
    {z₁ z₂ : ℍ} (n : ℤ) (h : (z₁ : ℂ) = (z₂ : ℂ) + (n : ℂ)) :
    eisensteinSeries k z₁ = eisensteinSeries k z₂ := by
  have hper := (eisensteinSeries_periodic hk hk2).int_mul n (z₂ : ℂ)
  simp only [Function.comp_apply, mul_one] at hper
  have h1 : UpperHalfPlane.ofComplex ((z₂ : ℂ) + (n : ℂ)) = z₁ := by
    rw [← h, UpperHalfPlane.ofComplex_apply_of_im_pos z₁.im_pos]
  rw [h1, UpperHalfPlane.ofComplex_apply_of_im_pos z₂.im_pos] at hper
  exact hper

/-- Single-term Fourier expansion of `(cz + d)^{-k} E_k(t M z)` at the cusp `M • ∞`
(eq. `mar01`). -/
theorem eisensteinSeries_scale_slash_hasSum {k N t : ℕ} (hk : Even k) (hk2 : 2 ≤ k)
    (hN : 0 < N) (htN : t ∣ N) (M : SL(2, ℤ)) (z : ℍ) :
    HasSum
      (fun n : ℕ ↦ (cuspEisensteinCoeff k (M 1 0) t n : ℂ) * cuspRootOfUnity M t ^ n *
        cuspQParam (M 1 0) N z ^ (n * cuspExpMult t (M 1 0) N))
      (denom M z ^ (-(k : ℤ)) *
          eisensteinSeries k (scaleUHP t (Nat.pos_of_dvd_of_pos htN hN) (M • z)) -
        if k = 2 then Complex.I * (M 1 0 : ℂ) / (4 * Real.pi * (t : ℂ) * denom M z) else 0) := by
  have ht : 0 < t := Nat.pos_of_dvd_of_pos htN hN
  set δ : ℕ := Int.gcd (M 1 0) t
  have hδpos : 0 < δ := Int.gcd_pos_of_ne_zero_right (M 1 0) (by exact_mod_cast ht.ne')
  have hδc : (δ : ℤ) ∣ M 1 0 := Int.gcd_dvd_left (M 1 0) t
  have hδt : (δ : ℤ) ∣ (t : ℤ) := Int.gcd_dvd_right (M 1 0) t
  set e : ℤ := (M 0 0 * (t : ℤ)) / (δ : ℤ)
  set g : ℤ := (M 1 0) / (δ : ℤ)
  set f : ℤ := cuspBezoutF M t
  set h : ℤ := cuspBezoutH M t
  have hdetU : e * h - f * g = 1 := cuspBezout_det M ht
  let U : SL(2, ℤ) := ⟨!![e, f; g, h], by simpa [Matrix.det_fin_two] using hdetU⟩
  have heδC : (e : ℂ) * (δ : ℂ) = (M 0 0 : ℂ) * (t : ℂ) := by
    exact_mod_cast Int.ediv_mul_cancel (dvd_mul_of_dvd_right hδt (M 0 0))
  have hgδC : (g : ℂ) * (δ : ℂ) = (M 1 0 : ℂ) := by exact_mod_cast Int.ediv_mul_cancel hδc
  have hdetM : (M 0 0 : ℂ) * (M 1 1 : ℂ) - (M 0 1 : ℂ) * (M 1 0 : ℂ) = 1 := by
    have h' := M.prop; rw [Matrix.det_fin_two] at h'; exact_mod_cast h'
  have hdetUC : (e : ℂ) * (h : ℂ) - (f : ℂ) * (g : ℂ) = 1 := by exact_mod_cast hdetU
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hδ0 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδpos.ne'
  have him_zM' : 0 < (((δ : ℂ) ^ 2 * (z : ℂ) - (δ : ℂ) * (M 1 1 : ℂ) * (f : ℂ)) / (t : ℂ)).im := by
    have hsplit : ((δ : ℂ) ^ 2 * (z : ℂ) - (δ : ℂ) * (M 1 1 : ℂ) * (f : ℂ)) / (t : ℂ) =
        (((δ : ℝ) ^ 2 / (t : ℝ) : ℝ) : ℂ) * (z : ℂ) -
          (((δ : ℝ) * (M 1 1 : ℝ) * (f : ℝ) / (t : ℝ) : ℝ) : ℂ) := by
      push_cast; field_simp [ht0]
    rw [hsplit, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos (div_pos (pow_pos (by exact_mod_cast hδpos) 2) (by exact_mod_cast ht)) z.im_pos
  let zM' : ℍ := ⟨((δ : ℂ) ^ 2 * (z : ℂ) - (δ : ℂ) * (M 1 1 : ℂ) * (f : ℂ)) / (t : ℂ), him_zM'⟩
  have him_zM : 0 < ((zM' : ℂ) + ((δ * M 0 1 * h : ℤ) : ℂ)).im := by
    rwa [Complex.add_im, Complex.intCast_im, add_zero]
  let zM : ℍ := ⟨(zM' : ℂ) + ((δ * M 0 1 * h : ℤ) : ℂ), him_zM⟩
  have hdenU' : (g : ℂ) * (zM : ℂ) + (h : ℂ) =
      ((δ : ℂ) / (t : ℂ)) * ((M 1 0 : ℂ) * (z : ℂ) + (M 1 1 : ℂ)) := by
    simp only [zM, zM', Int.cast_mul, Int.cast_natCast]; field_simp [ht0]
    linear_combination (δ : ℂ) * (z : ℂ) * hgδC + (t : ℂ) * (M 0 1 : ℂ) * (h : ℂ) * hgδC -
      (t : ℂ) * (h : ℂ) * hdetM - (M 1 1 : ℂ) * (h : ℂ) * heδC + (M 1 1 : ℂ) * (δ : ℂ) * hdetUC
  have hdenU : denom U zM = ((δ : ℂ) / (t : ℂ)) * denom M z := by
    change (((g : ℤ) : ℝ) : ℂ) * (zM : ℂ) + (((h : ℤ) : ℝ) : ℂ) =
      ((δ : ℂ) / (t : ℂ)) * ((((M 1 0 : ℤ) : ℝ) : ℂ) * (z : ℂ) + (((M 1 1 : ℤ) : ℝ) : ℂ))
    simpa only [Complex.ofReal_intCast] using hdenU'
  have hscale_eq : scaleUHP t ht (M • z) = U • zM := by
    apply UpperHalfPlane.ext
    rw [coe_scaleUHP, UpperHalfPlane.coe_specialLinearGroup_apply,
      UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [eq_intCast, Complex.ofReal_intCast]
    have hdenM : (M 1 0 : ℂ) * (z : ℂ) + (M 1 1 : ℂ) ≠ 0 := by
      simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero M z
    have hnumU : (e : ℂ) * (zM : ℂ) + (f : ℂ) =
        ((δ : ℂ) / (t : ℂ)) * ((t : ℂ) * ((M 0 0 : ℂ) * (z : ℂ) + (M 0 1 : ℂ))) := by
      simp only [zM, zM', Int.cast_mul, Int.cast_natCast]; field_simp [ht0]
      linear_combination (δ : ℂ) * (z : ℂ) * heδC - (M 1 1 : ℂ) * (f : ℂ) * heδC +
        (t : ℂ) * (M 0 1 : ℂ) * (f : ℂ) * hgδC - (t : ℂ) * (f : ℂ) * hdetM +
        (t : ℂ) * (M 0 1 : ℂ) * (δ : ℂ) * hdetUC
    change (t : ℂ) * (((M 0 0 : ℂ) * (z : ℂ) + (M 0 1 : ℂ)) /
        ((M 1 0 : ℂ) * (z : ℂ) + (M 1 1 : ℂ))) =
      ((e : ℂ) * (zM : ℂ) + (f : ℂ)) / ((g : ℂ) * (zM : ℂ) + (h : ℂ))
    rw [hnumU, hdenU']; field_simp [ht0, hδ0, hdenM]
  have hE_eq :
      denom M z ^ (-(k : ℤ)) * eisensteinSeries k (scaleUHP t ht (M • z)) -
        (if k = 2 then Complex.I * (M 1 0 : ℂ) / (4 * Real.pi * (t : ℂ) * denom M z) else 0) =
      ((δ : ℂ) / (t : ℂ)) ^ k * eisensteinSeries k zM' := by
    rw [hscale_eq, eisensteinSeries_SL_smul hk hk2 U zM,
      eisensteinSeries_shift_int hk hk2 (δ * M 0 1 * h : ℤ) rfl, hdenU]
    have hdenM0 : denom M z ≠ 0 := UpperHalfPlane.denom_ne_zero M z
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    by_cases hk_eq : k = 2
    · subst hk_eq; simp only [ite_true]
      change denom M z ^ (-2 : ℤ) *
          ((((δ : ℂ) / (t : ℂ)) * denom M z) ^ 2 * eisensteinSeries 2 zM' +
            Complex.I * (g : ℂ) / (4 * Real.pi) * (((δ : ℂ) / (t : ℂ)) * denom M z)) -
          Complex.I * (M 1 0 : ℂ) / (4 * Real.pi * (t : ℂ) * denom M z) =
        ((δ : ℂ) / (t : ℂ)) ^ 2 * eisensteinSeries 2 zM'
      rw [← hgδC, _root_.zpow_neg, zpow_ofNat]; field_simp [hdenM0, hpi0, ht0]; ring
    · simp only [ite_eq_right hk_eq, add_zero, sub_zero]
      rw [_root_.zpow_neg, zpow_natCast, mul_pow]; field_simp [hdenM0, ht0]
  rw [hE_eq]
  have hsum := (hasSum_eisensteinSeries hk hk2 zM').const_smul (((δ : ℂ) / (t : ℂ)) ^ k)
  have hq : Function.Periodic.qParam 1 zM' =
      cuspRootOfUnity M t * cuspQParam (M 1 0) N z ^ cuspExpMult t (M 1 0) N := by
    rw [cuspRootOfUnity_eq_exp M ht, cuspQParam_def, Function.Periodic.qParam,
      Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have hg0 : (Nat.gcd ((M 1 0).natAbs ^ 2) N : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.gcd_pos_of_pos_right _ hN).ne'
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hw_cast : ((N / Nat.gcd ((M 1 0).natAbs ^ 2) N : ℕ) : ℂ) =
        (N : ℂ) / (Nat.gcd ((M 1 0).natAbs ^ 2) N : ℂ) :=
      eq_div_of_mul_eq hg0 (by
        exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right ((M 1 0).natAbs ^ 2) N))
    have hratio : (cuspExpMult t (M 1 0) N : ℂ) * (Nat.gcd ((M 1 0).natAbs ^ 2) N : ℂ) /
        (N : ℂ) = (δ : ℂ) ^ 2 / (t : ℂ) := by
      simpa using congrArg Complex.ofReal (cuspExpMult_cast_mul_gcd_div hN htN (M 1 0))
    simp only [zM', Complex.ofReal_one, div_one, Complex.ofReal_natCast]
    rw [hw_cast, show (cuspExpMult t (M 1 0) N : ℂ) *
        (2 * Real.pi * Complex.I * (z : ℂ) / ((N : ℂ) / (Nat.gcd ((M 1 0).natAbs ^ 2) N : ℂ))) =
      2 * Real.pi * Complex.I * (z : ℂ) *
        ((cuspExpMult t (M 1 0) N : ℂ) * (Nat.gcd ((M 1 0).natAbs ^ 2) N : ℂ) / (N : ℂ)) by
      field_simp [hN0, hg0], hratio]
    field_simp [ht0]; ring
  refine hsum.congr_fun fun n ↦ ?_
  rw [hq, mul_pow, ← pow_mul, mul_comm (cuspExpMult t (M 1 0) N) n, cuspEisensteinCoeff_def]
  simp only [smul_eq_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_natCast]; ring

private lemma eisensteinSpace_slash_eq_sum_sub {k N : ℕ}
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) (r : ℕ → ℚ)
    (hr2 : k = 2 → ∑ t ∈ N.divisors, r t / (t : ℚ) = 0)
    (hf : ∀ z : ℍ, f z = ∑ t ∈ N.divisors.attach,
      (r t.1 : ℂ) * eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z))
    (M : SL(2, ℤ)) (z : ℍ) :
    (∑ t ∈ N.divisors.attach, (r t.1 : ℂ) *
      (denom M z ^ (-(k : ℤ)) *
          eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) (M • z)) -
        if k = 2 then Complex.I * (M 1 0 : ℂ) / (4 * Real.pi * (t.1 : ℂ) * denom M z)
        else 0)) = ((f : ℍ → ℂ) ∣[(k : ℤ)] M) z := by
  rw [ModularForm.SL_slash_apply, hf (M • z), Finset.sum_mul]
  simp only [mul_sub, Finset.sum_sub_distrib]
  have hcorr : (∑ t ∈ N.divisors.attach, (r t.1 : ℂ) *
      if k = 2 then Complex.I * (M 1 0 : ℂ) / (4 * Real.pi * (t.1 : ℂ) * denom M z)
      else 0) = 0 := by
    by_cases hk_eq : k = 2
    · simp only [hk_eq, ite_true]
      have hrew : (∑ t ∈ N.divisors.attach,
            (r t.1 : ℂ) * (Complex.I * (M 1 0 : ℂ) / (4 * Real.pi * (t.1 : ℂ) * denom M z))) =
          (Complex.I * (M 1 0 : ℂ) / (4 * Real.pi * denom M z)) *
            (∑ t ∈ N.divisors, (r t : ℂ) / (t : ℂ)) := by
        rw [Finset.mul_sum, ← Finset.sum_attach N.divisors (fun t ↦
          (Complex.I * (M 1 0 : ℂ) / (4 * Real.pi * denom M z)) * ((r t : ℂ) / (t : ℂ)))]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
      have hzero : (∑ t ∈ N.divisors, (r t : ℂ) / (t : ℂ)) = 0 := by exact_mod_cast hr2 hk_eq
      rw [hrew, hzero, mul_zero]
    · simp [hk_eq]
  rw [hcorr, sub_zero]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- **Lemma 2.1**: Fourier series expansion of `f ∈ ℰ_k(N)` at an
arbitrary cusp `M • ∞` (`M ∈ SL(2, ℤ)`). -/
theorem eisensteinSpace_cusp_expansion {k N : ℕ} [NeZero N] (hk : Even k) (hk2 : 2 ≤ k)
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) (r : ℕ → ℚ)
    (hr2 : k = 2 → ∑ t ∈ N.divisors, r t / (t : ℚ) = 0)
    (hf : ∀ z : ℍ, f z = ∑ t ∈ N.divisors.attach,
      (r t.1 : ℂ) * eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z))
    (M : SL(2, ℤ)) (z : ℍ) :
    ((f : ℍ → ℂ) ∣[(k : ℤ)] M) z =
      ∑ t ∈ N.divisors.attach, ∑' n : ℕ,
        (cuspEisensteinCoeff k (M 1 0) t.1 n : ℂ) * (r t.1 : ℂ) *
          cuspRootOfUnity M t.1 ^ n * cuspQParam (M 1 0) N z ^ (n * cuspExpMult t.1 (M 1 0) N) := by
  have htsum : ∀ t ∈ N.divisors.attach,
      (∑' n : ℕ, (cuspEisensteinCoeff k (M 1 0) t.1 n : ℂ) * (r t.1 : ℂ) *
        cuspRootOfUnity M t.1 ^ n * cuspQParam (M 1 0) N z ^ (n * cuspExpMult t.1 (M 1 0) N)) =
      (r t.1 : ℂ) *
        (denom M z ^ (-(k : ℤ)) *
            eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) (M • z)) -
          if k = 2 then Complex.I * (M 1 0 : ℂ) / (4 * Real.pi * (t.1 : ℂ) * denom M z)
          else 0) := by
    intro t _
    have hsingle := (eisensteinSeries_scale_slash_hasSum hk hk2 (NeZero.pos N)
      (Nat.mem_divisors.mp t.2).1 M z).const_smul (r t.1 : ℂ)
    exact (hsingle.congr_fun fun n ↦ by simp only [smul_eq_mul]; ring).tsum_eq
  rw [Finset.sum_congr rfl htsum, eisensteinSpace_slash_eq_sum_sub f r hr2 hf M z]

/-! ### Cusp `qExpansion` coefficient extraction and order-of-vanishing bridge -/

private lemma quotientFunc_gamma0Cusp_eq {N : ℕ} {k : ℤ}
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) (M : SL(2, ℤ)) :
    SlashInvariantForm.quotientFunc (𝒢 := (Gamma0 N).map (mapGL ℝ)) (ℋ := 𝒮ℒ) (k := k) f
      (QuotientGroup.mk ((mapGL ℝ).rangeRestrict M⁻¹)) = ((f : ℍ → ℂ) ∣[k] M) := by
  rw [SlashInvariantForm.quotientFunc_mk]
  have hval : (((mapGL ℝ).rangeRestrict M⁻¹ : 𝒮ℒ) : GL (Fin 2) ℝ)⁻¹ = mapGL ℝ M := by
    rw [MonoidHom.coe_rangeRestrict, map_inv, inv_inv]
  rw [hval, ← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash]

private lemma minimalPeriod_gamma0Cusp_eq (N : ℕ) [NeZero N] (M : SL(2, ℤ)) :
    Function.minimalPeriod (TauCeti.ModularForm.TSL • ·)
      (QuotientGroup.mk ((mapGL ℝ).rangeRestrict M⁻¹) :
        𝒮ℒ ⧸ ((Gamma0 N).map (mapGL ℝ)).subgroupOf 𝒮ℒ) =
      N / Nat.gcd N ((M 1 0).natAbs ^ 2) := by
  have h := TauCeti.ModularForm.cuspTranslationOrbitWidth_Gamma0 N M⁻¹
  rw [TauCeti.ModularForm.cuspTranslationOrbitWidth_mk] at h
  have hc : (M⁻¹ 1 0).natAbs = (M 1 0).natAbs := by simp
  simpa [hc] using h

/-- The vanishing order of `f` at the `Γ₀(N)` cusp represented by `M ∈ SL(2, ℤ)` equals the
`q`-expansion order of `f ∣[k] M` at the cusp width `N / gcd(N, c^2)`. -/
theorem orderAtCuspTranslationOrbit_gamma0CuspOfSL2Z {N : ℕ} [NeZero N] {k : ℤ}
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) (M : SL(2, ℤ)) :
    TauCeti.ModularForm.orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z N M) =
      TauCeti.qExpansionOrderAtCusp ((N / Nat.gcd N ((M 1 0).natAbs ^ 2) : ℕ) : ℝ)
        ((f : ℍ → ℂ) ∣[k] M) := by
  rw [gamma0CuspOfSL2Z_def, TauCeti.ModularForm.orderAtCuspTranslationOrbit_mk,
    minimalPeriod_gamma0Cusp_eq N M, quotientFunc_gamma0Cusp_eq f M]

/-- Explicit formula for the `m`-th coefficient of the width-`N / gcd(N, c^2)` cusp `q`-expansion
of `f ∣[k] M` for `f ∈ ℰ_k(N)`. -/
theorem eisensteinSpace_cusp_qExpansion_coeff {k N : ℕ} [NeZero N] (hk : Even k) (hk2 : 2 ≤ k)
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) (r : ℕ → ℚ)
    (hr2 : k = 2 → ∑ t ∈ N.divisors, r t / (t : ℚ) = 0)
    (hf : ∀ z : ℍ, f z = ∑ t ∈ N.divisors.attach,
      (r t.1 : ℂ) * eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z))
    (M : SL(2, ℤ)) (m : ℕ) :
    PowerSeries.coeff m
      (UpperHalfPlane.qExpansion ((N / Nat.gcd N ((M 1 0).natAbs ^ 2) : ℕ) : ℝ)
        ((f : ℍ → ℂ) ∣[(k : ℤ)] M)) =
      ∑ t ∈ N.divisors.attach,
        if cuspExpMult t.1 (M 1 0) N ∣ m then
          (cuspEisensteinCoeff k (M 1 0) t.1 (m / cuspExpMult t.1 (M 1 0) N) : ℂ) *
            (r t.1 : ℂ) * cuspRootOfUnity M t.1 ^ (m / cuspExpMult t.1 (M 1 0) N)
        else 0 := by
  have hN : 0 < N := NeZero.pos N
  set w : ℕ := N / Nat.gcd N ((M 1 0).natAbs ^ 2)
  have hwR : (0 : ℝ) < (w : ℝ) := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ hN)
  set q0 : 𝒮ℒ ⧸ ((Gamma0 N).map (mapGL ℝ)).subgroupOf 𝒮ℒ :=
    QuotientGroup.mk ((mapGL ℝ).rangeRestrict M⁻¹)
  have hper :
      Function.Periodic (((f : ℍ → ℂ) ∣[(k : ℤ)] M) ∘ UpperHalfPlane.ofComplex) (w : ℝ) := by
    have h := TauCeti.ModularForm.periodic_quotientFunc (𝒢 := (Gamma0 N).map (mapGL ℝ))
      (k := (k : ℤ)) f q0
    rwa [minimalPeriod_gamma0Cusp_eq N M, quotientFunc_gamma0Cusp_eq f M] at h
  have hana : AnalyticAt ℂ (UpperHalfPlane.cuspFunction (w : ℝ) ((f : ℍ → ℂ) ∣[(k : ℤ)] M)) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero hwR hper
      (by rw [← quotientFunc_gamma0Cusp_eq f M]
          exact TauCeti.SlashInvariantForm.mdifferentiable_quotientFunc
            (𝒢 := (Gamma0 N).map (mapGL ℝ)) (ℋ := 𝒮ℒ) (k := (k : ℤ)) f q0)
      (by rw [← quotientFunc_gamma0Cusp_eq f M]
          exact TauCeti.SlashInvariantForm.isBoundedAtImInfty_quotientFunc
            (𝒢 := (Gamma0 N).map (mapGL ℝ)) (ℋ := 𝒮ℒ) (k := (k : ℤ)) f q0)
  have hsum : ∀ τ : ℍ, HasSum (fun n : ℕ ↦
      (∑ t ∈ N.divisors.attach,
        if cuspExpMult t.1 (M 1 0) N ∣ n then
          (cuspEisensteinCoeff k (M 1 0) t.1 (n / cuspExpMult t.1 (M 1 0) N) : ℂ) *
            (r t.1 : ℂ) * cuspRootOfUnity M t.1 ^ (n / cuspExpMult t.1 (M 1 0) N)
        else 0) • Function.Periodic.qParam (w : ℝ) τ ^ n) (((f : ℍ → ℂ) ∣[(k : ℤ)] M) τ) := by
    intro τ
    have hq_eq : cuspQParam (M 1 0) N τ = Function.Periodic.qParam (w : ℝ) τ := by
      rw [cuspQParam_def, Nat.gcd_comm]
    have hsum_t : ∀ t ∈ N.divisors.attach, HasSum (fun n : ℕ ↦
        (if cuspExpMult t.1 (M 1 0) N ∣ n then
          (cuspEisensteinCoeff k (M 1 0) t.1 (n / cuspExpMult t.1 (M 1 0) N) : ℂ) *
            (r t.1 : ℂ) * cuspRootOfUnity M t.1 ^ (n / cuspExpMult t.1 (M 1 0) N)
        else 0) * Function.Periodic.qParam (w : ℝ) τ ^ n)
        ((r t.1 : ℂ) * (denom M τ ^ (-(k : ℤ)) *
          eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) (M • τ)) -
            if k = 2 then Complex.I * (M 1 0 : ℂ) / (4 * Real.pi * (t.1 : ℂ) * denom M τ)
            else 0)) := by
      intro t _
      have htN : t.1 ∣ N := (Nat.mem_divisors.mp t.2).1
      have hd_pos : 0 < cuspExpMult t.1 (M 1 0) N := cuspExpMult_pos hN htN (M 1 0)
      rw [← (mul_left_injective₀ hd_pos.ne').hasSum_iff]
      · refine ((eisensteinSeries_scale_slash_hasSum hk hk2 hN htN M τ).const_smul
          (r t.1 : ℂ)).congr_fun fun n ↦ ?_
        have hdvd : cuspExpMult t.1 (M 1 0) N ∣ n * cuspExpMult t.1 (M 1 0) N := dvd_mul_left _ _
        simp only [Function.comp_apply, hdvd, ite_true, Nat.mul_div_cancel n hd_pos, smul_eq_mul,
          hq_eq]
        ring
      · intro n hn
        have hndvd : ¬ cuspExpMult t.1 (M 1 0) N ∣ n := fun ⟨q, hq⟩ ↦ hn ⟨q, by linarith⟩
        simp [hndvd]
    have htot := hasSum_sum hsum_t
    rw [eisensteinSpace_slash_eq_sum_sub f r hr2 hf M τ] at htot
    exact htot.congr_fun fun n ↦ by rw [smul_eq_mul, Finset.sum_mul]
  exact (TauCeti.UpperHalfPlane.qExpansion_coeff_unique hwR hana hsum m).symm

/-- Every `q`-expansion coefficient strictly below the cusp vanishing order vanishes. -/
theorem qExpansion_coeff_eq_zero_of_lt_orderAtCuspTranslationOrbit {N : ℕ} [NeZero N] {k : ℤ}
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) (M : SL(2, ℤ)) {n : ℕ}
    (hn : (n : ℤ) < TauCeti.ModularForm.orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z N M)) :
    PowerSeries.coeff n
      (UpperHalfPlane.qExpansion ((N / Nat.gcd N ((M 1 0).natAbs ^ 2) : ℕ) : ℝ)
        ((f : ℍ → ℂ) ∣[k] M)) = 0 := by
  rw [orderAtCuspTranslationOrbit_gamma0CuspOfSL2Z, TauCeti.qExpansionOrderAtCusp_def] at hn
  exact PowerSeries.coeff_of_lt_order_toNat n (Int.ofNat_lt.mp hn)

/-- If the constant term of `f ∣[k] M` is nonzero, then `f` has vanishing order `0` at the cusp
`M • ∞`. -/
theorem orderAtCuspTranslationOrbit_eq_zero_of_constCoeff_ne_zero {N : ℕ} [NeZero N] {k : ℤ}
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) (M : SL(2, ℤ))
    (h0 : PowerSeries.coeff 0
      (UpperHalfPlane.qExpansion ((N / Nat.gcd N ((M 1 0).natAbs ^ 2) : ℕ) : ℝ)
        ((f : ℍ → ℂ) ∣[k] M)) ≠ 0) :
    TauCeti.ModularForm.orderAtCuspTranslationOrbit f (gamma0CuspOfSL2Z N M) = 0 := by
  have hnonneg := TauCeti.ModularForm.orderAtCuspTranslationOrbit_nonneg f (gamma0CuspOfSL2Z N M)
  by_contra hne
  exact h0 (qExpansion_coeff_eq_zero_of_lt_orderAtCuspTranslationOrbit f M (n := 0) (by omega))

/-! ### Prime-power specialization (eq. `eqexpf`) and non-cuspidality of `ℰ_k(p^m)` -/

/-- The four-case exponent multiplier `cuspExpMult (p^j) (p^i) (p^m)` for `j ≤ m`
(eq. `eqexpf`). -/
theorem cuspExpMult_prime_pow {p : ℕ} (hp : p.Prime) {i j m : ℕ} (hj : j ≤ m) :
    cuspExpMult (p ^ j) (p ^ i : ℤ) (p ^ m) =
      if m ≤ 2 * i then
        if j ≤ i then p ^ j else p ^ (2 * i - j)
      else
        if j ≤ i then p ^ (m + j - 2 * i) else p ^ (m - j) := by
  rw [cuspExpMult_def, int_gcd_pow_natCast]
  have hgcd2 : Nat.gcd ((p ^ i : ℤ).natAbs ^ 2) (p ^ m) = p ^ min (2 * i) m := by
    rw [← Nat.cast_pow, Int.natAbs_natCast, ← pow_mul, mul_comm i 2]
    rcases le_total (2 * i) m with hle | hle
    · rw [Nat.min_eq_left hle, Nat.gcd_eq_left (Nat.pow_dvd_pow p hle)]
    · rw [Nat.min_eq_right hle, Nat.gcd_eq_right (Nat.pow_dvd_pow p hle)]
  rw [hgcd2, ← pow_mul, ← pow_add, ← pow_add, Nat.pow_div (by omega) hp.pos]
  split_ifs <;> congr 1 <;> omega

/-- Simplified prime-power formula for `cuspRootOfUnity M (p^j)` when `M 1 0 = p^i` and `i < j`. -/
theorem cuspRootOfUnity_prime_pow_of_lt {p : ℕ} (hp : p.Prime) {i j : ℕ} (hij : i < j)
    {M : SL(2, ℤ)} (hM : M 1 0 = (p ^ i : ℤ)) :
    cuspRootOfUnity M (p ^ j) =
      Complex.exp (-2 * Real.pi * Complex.I * (M 1 1 : ℂ) * (cuspBezoutF M (p ^ j) : ℂ) /
        ((p : ℂ) ^ (j - i))) := by
  rw [cuspRootOfUnity_eq_exp M (pow_pos hp.pos j)]
  congr 1
  have hgcd : Int.gcd (M 1 0) ((p ^ j : ℕ) : ℤ) = p ^ i := by
    rw [hM, int_gcd_pow_natCast, Nat.min_eq_left hij.le]
  rw [hgcd]
  have hpi0 : (p : ℂ) ^ i ≠ 0 := pow_ne_zero i (by exact_mod_cast hp.ne_zero)
  have hpow : ((p ^ j : ℕ) : ℂ) = (p : ℂ) ^ i * (p : ℂ) ^ (j - i) := by
    push_cast; rw [← pow_add, Nat.add_sub_cancel' hij.le]
  rw [hpow]; push_cast; field_simp [hpi0]

/-- Constant term of `f ∣[k] M` for `f ∈ ℰ_k(p^m)` at any cusp with `M 1 0 = p^i`. -/
theorem eisensteinSpace_prime_pow_constCoeff_eq {p : ℕ} (hp : p.Prime) {m k i : ℕ}
    (hk : Even k) (hk2 : 2 ≤ k)
    (f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k) (r : ℕ → ℚ)
    (hr2 : k = 2 → ∑ t ∈ (p ^ m).divisors, r t / (t : ℚ) = 0)
    (hf : ∀ z : ℍ, f z = ∑ t ∈ (p ^ m).divisors.attach,
      (r t.1 : ℂ) * eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z))
    {M : SL(2, ℤ)} (hM : M 1 0 = (p ^ i : ℤ)) :
    PowerSeries.coeff 0
      (UpperHalfPlane.qExpansion (((p ^ m) / Nat.gcd (p ^ m) ((M 1 0).natAbs ^ 2) : ℕ) : ℝ)
        ((f : ℍ → ℂ) ∣[(k : ℤ)] M)) =
      (-(bernoulli k : ℂ) / (2 * (k : ℂ))) *
        ∑ j ∈ Finset.range (m + 1),
          (if j ≤ i then (1 : ℂ) else (((p : ℂ) ^ (j - i)) ^ k)⁻¹) * (r (p ^ j) : ℂ) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  rw [eisensteinSpace_cusp_qExpansion_coeff hk hk2 f r hr2 hf M 0]
  simp only [dvd_zero, ite_true, Nat.zero_div, pow_zero, mul_one]
  rw [Finset.sum_attach (p ^ m).divisors (fun t ↦
      (cuspEisensteinCoeff k (M 1 0) t 0 : ℂ) * (r t : ℂ)),
    Nat.divisors_prime_pow hp, Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [cuspEisensteinCoeff_def, eisensteinSeriesCoeff_zero, hM, int_gcd_pow_natCast]
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_neg, Rat.cast_natCast,
    Rat.cast_ofNat, Nat.cast_pow]
  split_ifs with hji
  · rw [Nat.min_eq_right hji, div_self (pow_ne_zero j hp0), one_pow]; ring
  · have hij : i ≤ j := by omega
    rw [Nat.min_eq_left hij]
    have hdiv : (p : ℂ) ^ i / (p : ℂ) ^ j = ((p : ℂ) ^ (j - i))⁻¹ := by
      rw [show (p : ℂ) ^ j = (p : ℂ) ^ i * (p : ℂ) ^ (j - i) by
        rw [← pow_add, Nat.add_sub_cancel' hij],
        div_mul_eq_div_div, div_self (pow_ne_zero i hp0), one_div]
    rw [hdiv, inv_pow]; ring

private lemma bernoulli_factor_ne_zero {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) :
    (-(bernoulli k : ℂ) / (2 * (k : ℂ))) ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast bernoulli_ne_zero_of_even_pos hk hk2))
    (mul_ne_zero two_ne_zero (by exact_mod_cast (show k ≠ 0 by omega)))

/-- Telescoping invertibility of the prime-power constant-term matrix: if all `(m + 1)` weighted
constant-term sums vanish, then `r (p ^ j) = 0` for every `j ≤ m`. -/
private lemma prime_pow_constCoeff_matrix_injective {p : ℕ} (hp : p.Prime) {m k : ℕ}
    (hk2 : 2 ≤ k) (r : ℕ → ℚ)
    (hS : ∀ i ≤ m,
      ∑ j ∈ Finset.range (m + 1),
        (if j ≤ i then (1 : ℂ) else (((p : ℂ) ^ (j - i)) ^ k)⁻¹) * (r (p ^ j) : ℂ) = 0) :
    ∀ j ≤ m, r (p ^ j) = 0 := by
  let α : ℂ := ((p : ℂ) ^ k)⁻¹
  have hpk_ne_one : (p : ℂ) ^ k ≠ 1 := by
    have hgt : 1 < p ^ k :=
      lt_of_lt_of_le hp.one_lt (by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ k by omega))
    exact_mod_cast hgt.ne'
  have h1α : 1 - α ≠ 0 := fun h ↦
    hpk_ne_one (by simpa [α] using congrArg Inv.inv (sub_eq_zero.mp h).symm)
  have hprefix : ∀ i ≤ m, ∑ j ∈ Finset.range (i + 1), (r (p ^ j) : ℂ) = 0 := by
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · refine Eq.trans (Finset.sum_congr rfl fun j hj ↦ ?_) (hS i le_rfl)
      simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
    · have hsub :
          (∑ j ∈ Finset.range (m + 1),
            (if j ≤ i then (1 : ℂ) else (((p : ℂ) ^ (j - i)) ^ k)⁻¹) * (r (p ^ j) : ℂ)) -
          α * (∑ j ∈ Finset.range (m + 1),
            (if j ≤ i + 1 then (1 : ℂ) else (((p : ℂ) ^ (j - (i + 1))) ^ k)⁻¹) *
              (r (p ^ j) : ℂ)) =
          (1 - α) * ∑ j ∈ Finset.range (i + 1), (r (p ^ j) : ℂ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
          ← Finset.sum_subset (Finset.range_mono (show i + 1 ≤ m + 1 by omega))]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          simp [hji, show j ≤ i + 1 by omega]; ring
        · intro j _ hnot
          have hnot_le : ¬ j ≤ i := by simp only [Finset.mem_range, not_lt] at hnot; omega
          simp only [hnot_le, ite_false]
          by_cases hji1 : j ≤ i + 1
          · obtain rfl : j = i + 1 := by omega
            simp [α]
          · simp only [hji1, ite_false]
            rw [show ((p : ℂ) ^ (j - i)) ^ k = (p : ℂ) ^ k * ((p : ℂ) ^ (j - (i + 1))) ^ k by
              rw [← mul_pow, ← pow_succ', show j - (i + 1) + 1 = j - i by omega], mul_inv]
            simp only [α]; ring
      rw [hS i hi, hS (i + 1) (by omega), mul_zero, sub_zero] at hsub
      exact (mul_eq_zero.mp hsub.symm).resolve_left h1α
  intro j hj
  have hC : (r (p ^ j) : ℂ) = 0 := by
    cases j with
    | zero => simpa using hprefix 0 (Nat.zero_le m)
    | succ n =>
      have h1 := hprefix (n + 1) hj
      rwa [Finset.sum_range_succ, hprefix n (by omega), zero_add] at h1
  exact_mod_cast hC

/-- Every nonzero modular form in `ℰ_k(p^m)` (even `k ≥ 2`) has vanishing order `0` at some
cusp of `Γ₀(p^m)` (non-cuspidality of `ℰ_k(p^m)`). -/
theorem exists_cusp_order_eq_zero_of_mem_eisensteinSpace_prime_pow {p : ℕ} (hp : p.Prime) (m : ℕ)
    {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k)
    {f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k}
    (hf : f ∈ eisensteinSpace k (p ^ m)) (hf0 : f ≠ 0) :
    ∃ c : TauCeti.ModularForm.CuspTranslationOrbit ((Gamma0 (p ^ m)).map (mapGL ℝ)),
      TauCeti.ModularForm.orderAtCuspTranslationOrbit f c = 0 := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  obtain ⟨r, hr2, hfeq⟩ := mem_eisensteinSpace_iff.mp hf
  by_contra hno
  push Not at hno
  have hS : ∀ i ≤ m,
      ∑ j ∈ Finset.range (m + 1),
        (if j ≤ i then (1 : ℂ) else (((p : ℂ) ^ (j - i)) ^ k)⁻¹) * (r (p ^ j) : ℂ) = 0 := by
    intro i _
    let M : SL(2, ℤ) := ⟨!![1, 0; (p ^ i : ℤ), 1], by simp [Matrix.det_fin_two]⟩
    have hc0 : PowerSeries.coeff 0
        (UpperHalfPlane.qExpansion (((p ^ m) / Nat.gcd (p ^ m) ((M 1 0).natAbs ^ 2) : ℕ) : ℝ)
          ((f : ℍ → ℂ) ∣[(k : ℤ)] M)) = 0 := by
      by_contra hne
      exact hno (gamma0CuspOfSL2Z (p ^ m) M)
        (orderAtCuspTranslationOrbit_eq_zero_of_constCoeff_ne_zero f M hne)
    rw [eisensteinSpace_prime_pow_constCoeff_eq hp hk hk2 f r hr2 hfeq (show M 1 0 = (p ^ i : ℤ)
      from rfl)] at hc0
    exact (mul_eq_zero.mp hc0).resolve_left (bernoulli_factor_ne_zero hk hk2)
  have hr0 := prime_pow_constCoeff_matrix_injective hp hk2 r hS
  apply hf0
  ext z
  rw [hfeq z, FunLike.coe_zero, Pi.zero_apply]
  refine Finset.sum_eq_zero fun ⟨t, ht⟩ _ ↦ ?_
  have ht_mem : t ∈ (p ^ m).divisors := ht
  rw [Nat.divisors_prime_pow hp, Finset.mem_map] at ht_mem
  obtain ⟨j, hj, htj⟩ := ht_mem
  simp only [Function.Embedding.coeFn_mk] at htj
  subst htj
  rw [hr0 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), Rat.cast_zero, zero_mul]

/-- Uniqueness of the defining rational coefficients `r_{p^j}` (`0 ≤ j ≤ m`) for any element of
`ℰ_k(p^m)` (even `k ≥ 2`). -/
theorem eisensteinSpace_prime_pow_coeff_unique {p : ℕ} (hp : p.Prime) (m : ℕ)
    {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k)
    {f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k} {r₁ r₂ : ℕ → ℚ}
    (hr₁2 : k = 2 → ∑ t ∈ (p ^ m).divisors, r₁ t / (t : ℚ) = 0)
    (hf₁ : ∀ z : ℍ, f z = ∑ t ∈ (p ^ m).divisors.attach,
      (r₁ t.1 : ℂ) * eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z))
    (hr₂2 : k = 2 → ∑ t ∈ (p ^ m).divisors, r₂ t / (t : ℚ) = 0)
    (hf₂ : ∀ z : ℍ, f z = ∑ t ∈ (p ^ m).divisors.attach,
      (r₂ t.1 : ℂ) * eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z))
    {j : ℕ} (hj : j ≤ m) :
    r₁ (p ^ j) = r₂ (p ^ j) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  let r : ℕ → ℚ := fun t ↦ r₁ t - r₂ t
  have hr2 : k = 2 → ∑ t ∈ (p ^ m).divisors, r t / (t : ℚ) = 0 := fun hk_eq ↦ by
    simp only [r, sub_div, Finset.sum_sub_distrib, hr₁2 hk_eq, hr₂2 hk_eq, sub_self]
  have hf0 : ∀ z : ℍ,
      ((0 : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k) : ℍ → ℂ) z =
        ∑ t ∈ (p ^ m).divisors.attach,
          (r t.1 : ℂ) * eisensteinSeries k (scaleUHP t.1 (Nat.pos_of_mem_divisors t.2) z) := by
    intro z
    simp only [FunLike.coe_zero, Pi.zero_apply, r, Rat.cast_sub, sub_mul,
      Finset.sum_sub_distrib, ← hf₁ z, ← hf₂ z, sub_self]
  have hS : ∀ i ≤ m,
      ∑ l ∈ Finset.range (m + 1),
        (if l ≤ i then (1 : ℂ) else (((p : ℂ) ^ (l - i)) ^ k)⁻¹) * (r (p ^ l) : ℂ) = 0 := by
    intro i _
    let M : SL(2, ℤ) := ⟨!![1, 0; (p ^ i : ℤ), 1], by simp [Matrix.det_fin_two]⟩
    have hc0 : PowerSeries.coeff 0
        (UpperHalfPlane.qExpansion (((p ^ m) / Nat.gcd (p ^ m) ((M 1 0).natAbs ^ 2) : ℕ) : ℝ)
          (((0 : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k) : ℍ → ℂ) ∣[(k : ℤ)] M)) = 0 := by
      have hslash0 :
          (((0 : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k) : ℍ → ℂ) ∣[(k : ℤ)] M) = 0 := by
        ext z; simp [ModularForm.SL_slash_apply]
      rw [hslash0, UpperHalfPlane.qExpansion_zero, map_zero]
    rw [eisensteinSpace_prime_pow_constCoeff_eq hp hk hk2 0 r hr2 hf0 (show M 1 0 = (p ^ i : ℤ)
      from rfl)] at hc0
    exact (mul_eq_zero.mp hc0).resolve_left (bernoulli_factor_ne_zero hk hk2)
  exact sub_eq_zero.mp (prime_pow_constCoeff_matrix_injective hp hk2 r hS j hj)

end Papers.arxiv_2306_10218
