module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gregoratti, Xavier Arteaga, Joaquim
   Broquetas, "Mathematical Properties of the Zadoff-Chu Sequences", arXiv:2311.01035 (v1),
   https://arxiv.org/abs/2311.01035. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01035.Discrete
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import PaperLib.NumberTheory.GaussSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

/-!
# Discrete Fourier Transform and Quadratic Gauss Sums of Zadoff--Chu Sequences

This module formalizes the discrete Fourier transform (DFT) of Zadoff--Chu sequences of odd prime
length and the closed-form quadratic Gauss sum evaluation of the zero-frequency DFT coefficient from
Section 3, Section 4, and Appendix B of Gregoratti, Arteaga, and Broquetas,
*"Mathematical Properties of the Zadoff--Chu Sequences"* (`arXiv:2311.01035v1`), in Lean with
standard axioms.

## Main declarations

- `zcDFT`, `zcDFT_def`, `zcDFT_zero`: discrete Fourier transform `X_u[k]` of `zcSeq N u` and its
  zero-frequency term `X_u[0]`.
- `zcEta`, `zcEta_def`, `zcEta_of_mod_four_eq_one`, `zcEta_of_mod_four_eq_three`: fourth-root
  phase factor `η_N` (`1` for `N ≡ 1 (mod 4)`, `-i` for `N ≡ 3 (mod 4)`).
- `gaussQuadSum`, `gaussQuadSum_def`: unnormalized quadratic Gauss sum
  `∑_{n=0}^{N-1} e^{2πi b n²/N}`.
- `zcDFT_periodic`, `zcDFT_neg_eq_sub`, `zcDFT_eq_zmodDft`, `zcIDFT_eq_zcSeq`: `N`-periodicity,
  circular-shift reflection `X_u[-k] = X_u[N - k]`, agreement with `ZMod.dft`, and inverse DFT
  reconstruction of `zcSeq N u`.
- `zcDFT_eq_zero_mul`, `zcDFT_eq_zero_mul_of_mem_Icc`, `conj_zcSeq_mul_inv_eq`: DFT scaling and
  time-scaling modulation identity `X_u[k] = X_u[0] x_u^*[u⁻¹ k]`.
- `gaussQuadSum_one_of_odd_prime`, `gaussQuadSum_eq_legendreSym_mul`, `sum_range_exp_neg_sq_seven`:
  evaluation of quadratic Gauss sums at odd primes via Legendre symbols and the `N = 7` identity.
- `zcDFT_zero_eq`, `zcDFT_zero_eq_of_mem_Icc`: closed-form formula for the zero-frequency DFT
  coefficient `X_u[0]`.
- `norm_zcDFT`, `norm_zcDFT_of_mem_Icc`: constant DFT magnitude `‖X_u[k]‖ = √N`.
- `zcDFT_eq_exp_mod_four_mul_of_odd_inv`, `zcDFT_eq_exp_mod_four_mul`,
  `zcDFT_eq_exp_mod_four_one_of_odd_inv`, `zcDFT_eq_exp_mod_four_one`: single-exponential modular
  formulas for `X_u[k]` when `N ≡ 3 (mod 4)` and `N ≡ 1 (mod 4)`.

## Source correspondence

- DFT definition, scaling property, and modular evaluation: Section 3 and Appendix A
- Zero-frequency closed-form evaluation via quadratic Gauss sums: Section 3, Figure 1, and
  Appendix B
- Circular-shift DFT convention (`zcDFT_neg_eq_sub`) and inverse DFT (`zcIDFT_eq_zcSeq`):
  Section 4 and Appendix C.1

## Formalization Notes

- Section 3 (single-exponential modular DFT formula): the displayed expression
  `χ = [4 u ((N + 1) / 2)^3 - ℓ_{2u} N + 2 k (u⁻¹ k + 1)] mod (4 N)` requires choosing an odd
  representative for the modular inverse `u⁻¹` modulo `N` (e.g., for `N = 3`, `u = 2`, `k = 1`,
  the even representative `u⁻¹ = 2` yields `χ = 7` instead of `χ = 1`, negating `X_2[1]`).
  Choosing the odd representative (`u⁻¹ = 5` above) validates the displayed formula
  (`zcDFT_eq_exp_mod_four_mul_of_odd_inv`, `zcDFT_eq_exp_mod_four_one_of_odd_inv`), whereas for
  an arbitrary modular inverse `u⁻¹` the last term is `2 u⁻¹ k (k + 1) - 2 k (u⁻¹ - 1)(N + 1)`
  (`zcDFT_eq_exp_mod_four_mul`, `zcDFT_eq_exp_mod_four_one`).
-/

@[expose] public section

namespace Papers.arxiv_2311_01035

/-- Discrete Fourier transform of the simplified Zadoff--Chu sequence `zcSeq N u` at frequency
index `k`. -/
noncomputable def zcDFT (N : ℕ) (u k : ℤ) : ℂ :=
  ∑ n ∈ Finset.range N, zcSeq N u n * Complex.exp (-2 * Complex.I * Real.pi * (k * n) / N)

/-- Unfolding lemma for `zcDFT`. -/
theorem zcDFT_def (N : ℕ) (u k : ℤ) :
    zcDFT N u k =
      ∑ n ∈ Finset.range N, zcSeq N u n * Complex.exp (-2 * Complex.I * Real.pi * (k * n) / N) :=
  rfl

/-- Zero-frequency coefficient of the discrete Fourier transform of `zcSeq N u`. -/
theorem zcDFT_zero (N : ℕ) (u : ℤ) : zcDFT N u 0 = ∑ n ∈ Finset.range N, zcSeq N u n := by
  rw [zcDFT_def]
  simp

/-- Fourth-root phase factor appearing in the closed-form zero-frequency DFT of a Zadoff--Chu
sequence of odd length `N`. -/
noncomputable def zcEta (N : ℕ) : ℂ :=
  if N % 4 = 1 then 1 else -Complex.I

/-- Unfolding lemma for `zcEta`. -/
theorem zcEta_def (N : ℕ) :
    zcEta N = if N % 4 = 1 then 1 else -Complex.I :=
  rfl

/-- Value of `zcEta N` when `N ≡ 1 (mod 4)`. -/
@[simp]
theorem zcEta_of_mod_four_eq_one {N : ℕ} (hN : N % 4 = 1) : zcEta N = 1 :=
  ite_eq_left hN

/-- Value of `zcEta N` when `N ≡ 3 (mod 4)`. -/
@[simp]
theorem zcEta_of_mod_four_eq_three {N : ℕ} (hN : N % 4 = 3) : zcEta N = -Complex.I :=
  ite_eq_right (by omega)

/-- Unnormalized quadratic Gauss sum of length `N` and quadratic coefficient `b`. -/
noncomputable def gaussQuadSum (N : ℕ) (b : ℤ) : ℂ :=
  ∑ n ∈ Finset.range N, Complex.exp (2 * Complex.I * Real.pi * b * n ^ 2 / N)

/-- Unfolding lemma for `gaussQuadSum`. -/
theorem gaussQuadSum_def (N : ℕ) (b : ℤ) :
    gaussQuadSum N b =
      ∑ n ∈ Finset.range N, Complex.exp (2 * Complex.I * Real.pi * b * n ^ 2 / N) :=
  rfl

private lemma exp_add_int_mul_two_pi_mul_I (w : ℂ) (m : ℤ) :
    Complex.exp (w + (m : ℂ) * (2 * Real.pi * Complex.I)) = Complex.exp w := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma conj_zcSeq (N : ℕ) (u n : ℤ) :
    starRingEnd ℂ (zcSeq N u n) =
      Complex.exp (Complex.I * Real.pi * u * (n * (n + 1)) / N) := by
  rw [zcSeq_eq_exp, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_add, map_neg, Complex.conj_I, Complex.conj_ofReal,
    map_intCast, map_natCast, map_one]
  ring

private lemma coprime_natAbs_of_prime_not_dvd {N : ℕ} (hN : Nat.Prime N) {a : ℤ}
    (ha : ¬ (N : ℤ) ∣ a) : Nat.Coprime a.natAbs N :=
  (hN.coprime_iff_not_dvd.mpr (mt Int.ofNat_dvd_left.mpr ha)).symm

private lemma exists_mul_modEq_one {N : ℕ} (hN : Nat.Prime N) {u : ℤ}
    (hu : ¬ (N : ℤ) ∣ u) : ∃ uInv : ℤ, u * uInv ≡ 1 [ZMOD N] := by
  have hcop : Int.gcd u N = 1 := coprime_natAbs_of_prime_not_dvd hN hu
  have hg := Int.gcd_eq_gcd_ab u N
  rw [hcop, Int.ofNat_one] at hg
  refine ⟨Int.gcdA u N, Int.modEq_iff_dvd.mpr ⟨Int.gcdB u N, ?_⟩⟩
  linear_combination hg

private lemma gaussQuadSum_eq_genQuadGaussSum (N : ℕ) (b : ℤ) :
    gaussQuadSum N b = GaussSum.genQuadGaussSum b 0 (N : ℤ) := by
  rw [gaussQuadSum_def, GaussSum.genQuadGaussSum_def, Int.natAbs_natCast, Int.cast_natCast]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  push_cast
  ring

/-- The discrete Fourier transform `zcDFT N u` is periodic in the frequency index with period `N`.
-/
theorem zcDFT_periodic (N : ℕ) (hN : N ≠ 0) (u : ℤ) : Function.Periodic (zcDFT N u) N := by
  intro k
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [zcDFT_def, zcDFT_def]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  rw [← exp_add_int_mul_two_pi_mul_I (-2 * Complex.I * Real.pi * (k * n) / N) (-n)]
  congr 1
  push_cast
  field_simp [hN']
  ring

/-- Circular-shift reflection convention `X_u[-k] = X_u[N - k]` for the discrete Fourier transform
of period `N`. -/
theorem zcDFT_neg_eq_sub (N : ℕ) (hN : N ≠ 0) (u k : ℤ) :
    zcDFT N u (-k) = zcDFT N u (N - k) := by
  rw [sub_eq_add_neg, add_comm, zcDFT_periodic N hN u (-k)]

/-- Agreement between `zcDFT N u k` and Mathlib's `ZMod.dft` on `ZMod N`. -/
theorem zcDFT_eq_zmodDft (N : ℕ) (hN : N ≠ 0) (u k : ℤ) :
    zcDFT N u k =
      @ZMod.dft N ⟨hN⟩ ℂ _ _ (fun n : ZMod N => zcSeq N u n.val) (k : ZMod N) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [zcDFT_def, ZMod.dft_apply, (Equiv.sum_comp (ZMod.finEquiv (m + 1)).toEquiv
    (fun j : ZMod (m + 1) =>
      ZMod.stdAddChar (-(j * (k : ZMod (m + 1)))) • zcSeq (m + 1) u j.val)).symm]
  have hfin : ∀ x : Fin (m + 1), (ZMod.finEquiv (m + 1)).toEquiv x = ((x : ℕ) : ZMod (m + 1)) := by
    intro x
    apply ZMod.val_injective
    rw [ZMod.val_natCast_of_lt x.isLt]
    rfl
  have hsum :
      (∑ x : Fin (m + 1),
        ZMod.stdAddChar (-((ZMod.finEquiv (m + 1)).toEquiv x * (k : ZMod (m + 1)))) •
          zcSeq (m + 1) u ((ZMod.finEquiv (m + 1)).toEquiv x).val) =
      ∑ x : Fin (m + 1),
        ZMod.stdAddChar (-(((x : ℕ) : ZMod (m + 1)) * (k : ZMod (m + 1)))) •
          zcSeq (m + 1) u (x : ℕ) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hfin x, ZMod.val_natCast_of_lt x.isLt]
  rw [hsum, Fin.sum_univ_eq_sum_range (fun n : ℕ =>
    ZMod.stdAddChar (-((n : ZMod (m + 1)) * (k : ZMod (m + 1)))) • zcSeq (m + 1) u n)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_eq_mul, mul_comm]
  congr 1
  have hcast :
      -((n : ZMod (m + 1)) * (k : ZMod (m + 1))) =
        (((-(k * (n : ℤ)) : ℤ) : ZMod (m + 1))) := by
    push_cast
    ring
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- Inverse discrete Fourier transform reconstruction of a simplified Zadoff--Chu sequence
`zcSeq N u` of odd length `N`. -/
theorem zcIDFT_eq_zcSeq (N : ℕ) (hN : Odd N) (u n : ℤ) :
    (1 / (N : ℂ)) *
        ∑ k ∈ Finset.range N,
          zcDFT N u k * Complex.exp (2 * Complex.I * Real.pi * (n * k) / N) =
      zcSeq N u n := by
  have hN0 : N ≠ 0 := hN.pos.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hinner :
      (∑ k ∈ Finset.range N,
        zcDFT N u k * Complex.exp (2 * Complex.I * Real.pi * (n * k) / N)) =
      ∑ m ∈ Finset.range N,
        zcSeq N u m * (if (N : ℤ) ∣ (n - m : ℤ) then (N : ℂ) else 0) := by
    simp_rw [zcDFT_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← sum_range_exp_two_pi_mul_div N hN0 (n - m), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hinner]
  set r : ℕ := (n % (N : ℤ)).toNat
  have hr_nonneg : 0 ≤ n % (N : ℤ) := Int.emod_nonneg n (by positivity)
  have hr_eq : (r : ℤ) = n % (N : ℤ) := Int.toNat_of_nonneg hr_nonneg
  have hr_lt : r < N := by
    have hlt : n % (N : ℤ) < N := Int.emod_lt_of_pos n (by positivity)
    omega
  have hr_mem : r ∈ Finset.range N := Finset.mem_range.mpr hr_lt
  have hsum_single :
      (∑ m ∈ Finset.range N,
        zcSeq N u m * (if (N : ℤ) ∣ (n - m : ℤ) then (N : ℂ) else 0)) =
      zcSeq N u r * (N : ℂ) := by
    rw [Finset.sum_eq_single r]
    · have hdvd : (N : ℤ) ∣ (n - (r : ℤ)) := by
        rw [hr_eq]
        exact ⟨n / (N : ℤ), by linarith [Int.mul_ediv_add_emod n N]⟩
      simp [hdvd]
    · intro m hm hmr
      have hm_lt : m < N := Finset.mem_range.mp hm
      have hndvd : ¬ (N : ℤ) ∣ (n - (m : ℤ)) := by
        intro hdvd
        have hmod : (m : ℤ) % (N : ℤ) = n % (N : ℤ) :=
          Int.ModEq.eq (Int.modEq_iff_dvd.mpr hdvd)
        have hm_mod : (m : ℤ) % (N : ℤ) = m := Int.emod_eq_of_lt (by positivity) (by omega)
        rw [← hr_eq, hm_mod] at hmod
        exact hmr (Int.ofNat.inj hmod)
      simp [hndvd]
    · intro hmem
      exact False.elim (hmem hr_mem)
  rw [hsum_single]
  have hcancel : (1 / (N : ℂ)) * (zcSeq N u r * (N : ℂ)) = zcSeq N u r := by
    field_simp [hN']
  rw [hcancel]
  exact zcSeq_congr N hN u (by rw [hr_eq]; exact Int.mod_modEq n N)

/-- The DFT of a simplified Zadoff--Chu sequence of odd prime length `N` equals its zero-frequency
term multiplied by the conjugated, time-scaled Zadoff--Chu sequence `conj (x_u[u⁻¹ k])`. -/
theorem zcDFT_eq_zero_mul (N : ℕ) (hN_prime : Nat.Prime N) (hN_odd : Odd N) (u uInv : ℤ)
    (hinv : u * uInv ≡ 1 [ZMOD N]) (k : ℤ) :
    zcDFT N u k = zcDFT N u 0 * starRingEnd ℂ (zcSeq N u (uInv * k)) := by
  have hN : N ≠ 0 := hN_prime.ne_zero
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hinv
  have huu : u * uInv = 1 - (N : ℤ) * m := by linarith
  have hterm : ∀ x : ℤ,
      zcSeq N u x * Complex.exp (-2 * Complex.I * Real.pi * (k * x) / N) =
        Complex.exp (-Complex.I * Real.pi * u * (x * (x + 1) + 2 * uInv * k * x) / N) := by
    intro x
    rw [zcSeq_eq_exp, ← Complex.exp_add,
      ← exp_add_int_mul_two_pi_mul_I
        (-Complex.I * Real.pi * u * (x * (x + 1) + 2 * uInv * k * x) / N) (-(m * k * x))]
    congr 1
    have hpoly :
        -u * (x * (x + 1)) - 2 * (k * x) =
          -u * (x * (x + 1) + 2 * uInv * k * x) + 2 * (N : ℤ) * (-(m * k * x)) := by
      calc
        -u * (x * (x + 1)) - 2 * (k * x)
            = -u * (x * (x + 1)) - 2 * (u * uInv + (N : ℤ) * m) * (k * x) := by
                rw [huu]; ring
        _ = -u * (x * (x + 1) + 2 * uInv * k * x) + 2 * (N : ℤ) * (-(m * k * x)) := by ring
    have hpolyC :
        -(u : ℂ) * (x * (x + 1)) - 2 * (k * x) =
          -(u : ℂ) * (x * (x + 1) + 2 * uInv * k * x) + 2 * (N : ℂ) * (-(m * k * x)) := by
      exact_mod_cast hpoly
    have hbase :
        -Complex.I * Real.pi * u * (x * (x + 1)) / N +
            -2 * Complex.I * Real.pi * (k * x) / N =
          Complex.I * Real.pi * (-(u : ℂ) * (x * (x + 1)) - 2 * (k * x)) / N := by
      ring
    rw [hbase, hpolyC]
    push_cast
    field_simp [hN']
  let g : ℤ → ℂ := fun x => zcSeq N u x * Complex.exp (-2 * Complex.I * Real.pi * (k * x) / N)
  have hg_per : Function.Periodic g N := by
    intro x
    dsimp only [g]
    rw [periodic_zcSeq N hN_odd u x]
    congr 1
    rw [← exp_add_int_mul_two_pi_mul_I (-2 * Complex.I * Real.pi * (k * x) / N) (-k)]
    congr 1
    push_cast
    field_simp [hN']
    ring
  rw [zcDFT_def]
  change ∑ n ∈ Finset.range N, g n = zcDFT N u 0 * starRingEnd ℂ (zcSeq N u (uInv * k))
  rw [← sum_range_periodic_sub N hg_per (uInv * k), zcDFT_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  dsimp only [g]
  rw [hterm ((n : ℤ) - uInv * k), zcSeq_eq_exp, conj_zcSeq, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [hN']
  ring

/-- The DFT scaling property `X_u[k] = X_u[0] x_u^*[u⁻¹ k]` for natural root indices
`1 ≤ u ≤ N - 1`. -/
theorem zcDFT_eq_zero_mul_of_mem_Icc (N : ℕ) (hN_prime : Nat.Prime N) (hN_odd : Odd N) (u : ℕ)
    (hu₁ : 1 ≤ u) (hu₂ : u ≤ N - 1) (uInv : ℤ) (hinv : (u : ℤ) * uInv ≡ 1 [ZMOD N]) (k : ℤ) :
    zcDFT N u k = zcDFT N u 0 * starRingEnd ℂ (zcSeq N u (uInv * k)) := by
  have hlt : u - 1 < N := by omega
  have hu_eq : (((u - 1) % N : ℕ) : ℤ) + 1 = u := by
    rw [Nat.mod_eq_of_lt hlt]
    omega
  have hinv' : ((((u - 1) % N : ℕ) : ℤ) + 1) * uInv ≡ 1 [ZMOD N] := by
    rwa [hu_eq]
  have hmain :=
    zcDFT_eq_zero_mul N hN_prime hN_odd (((u - 1) % N : ℕ) + 1) uInv hinv' k
  rwa [hu_eq] at hmain

/-- Time-scaling modulation identity expressing `conj (x_u[u⁻¹ k])` in terms of `conj (x_{u⁻¹}[k])`
and a linear phase factor. -/
theorem conj_zcSeq_mul_inv_eq (N : ℕ) (hN_odd : Odd N) (u uInv : ℤ)
    (hinv : u * uInv ≡ 1 [ZMOD N]) (k : ℤ) :
    starRingEnd ℂ (zcSeq N u (uInv * k)) =
      starRingEnd ℂ (zcSeq N uInv k) *
        Complex.exp (-Complex.I * Real.pi * k * ((uInv - 1) * (N + 1)) / N) := by
  have hN : N ≠ 0 := hN_odd.pos.ne'
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hinv
  have huu : u * uInv = 1 - (N : ℤ) * m := by linarith
  have hk_even : ∃ a : ℤ, k * (k + 1) = 2 * a := by
    rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r * (r + r + 1), by ring⟩
    · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
  have hum_even : ∃ b : ℤ, (uInv - 1) * (1 + m) = 2 * b := by
    obtain ⟨s, hs⟩ := hN_odd
    have hNs : (N : ℤ) = 2 * s + 1 := by exact_mod_cast hs
    rcases Int.even_or_odd uInv with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · refine ⟨(r + r - 1) * (1 - u * r - m * s), ?_⟩
      have hu2r : u * (2 * r) = 1 - (2 * s + 1) * m := by
        rw [show (2 * r : ℤ) = r + r by ring, ← hNs]
        exact huu
      have h1m : 1 + m = 2 * (1 - u * r - m * s) := by
        calc
          1 + m = 2 - (1 - (2 * s + 1) * m) - 2 * m * s := by ring
          _ = 2 - u * (2 * r) - 2 * m * s := by rw [← hu2r]
          _ = 2 * (1 - u * r - m * s) := by ring
      rw [h1m]
      ring
    · exact ⟨r * (1 + m), by ring⟩
  obtain ⟨a, ha⟩ := hk_even
  obtain ⟨b, hb⟩ := hum_even
  rw [conj_zcSeq, conj_zcSeq, ← Complex.exp_add,
    ← exp_add_int_mul_two_pi_mul_I
      (Complex.I * Real.pi * uInv * (k * (k + 1)) / N +
        -Complex.I * Real.pi * k * ((uInv - 1) * (N + 1)) / N) (-m * uInv * a + k * b)]
  congr 1
  have hpoly :
      u * ((uInv * k) * (uInv * k + 1)) =
        uInv * (k * (k + 1)) - k * ((uInv - 1) * ((N : ℤ) + 1)) +
          2 * (N : ℤ) * (-m * uInv * a + k * b) := by
    calc
      u * ((uInv * k) * (uInv * k + 1))
          = (u * uInv) * uInv * k ^ 2 + (u * uInv) * k := by ring
      _ = (1 - (N : ℤ) * m) * uInv * k ^ 2 + (1 - (N : ℤ) * m) * k := by rw [huu]
      _ = uInv * (k * (k + 1)) - k * ((uInv - 1) * ((N : ℤ) + 1)) +
            (N : ℤ) * (-m * uInv * (k * (k + 1)) + k * ((uInv - 1) * (1 + m))) := by ring
      _ = uInv * (k * (k + 1)) - k * ((uInv - 1) * ((N : ℤ) + 1)) +
            (N : ℤ) * (-m * uInv * (2 * a) + k * (2 * b)) := by rw [ha, hb]
      _ = uInv * (k * (k + 1)) - k * ((uInv - 1) * ((N : ℤ) + 1)) +
            2 * (N : ℤ) * (-m * uInv * a + k * b) := by ring
  have hpolyC :
      (u : ℂ) * (((uInv : ℂ) * k) * ((uInv : ℂ) * k + 1)) =
        (uInv : ℂ) * (k * (k + 1)) - k * (((uInv : ℂ) - 1) * ((N : ℂ) + 1)) +
          2 * (N : ℂ) * (-(m : ℂ) * uInv * a + k * b) := by
    exact_mod_cast hpoly
  push_cast
  rw [show Complex.I * Real.pi * u * (((uInv : ℂ) * k) * ((uInv : ℂ) * k + 1)) / N =
      Complex.I * Real.pi * ((u : ℂ) * (((uInv : ℂ) * k) * ((uInv : ℂ) * k + 1))) / N by ring,
    hpolyC]
  field_simp [hN']
  ring

/-- Evaluation of the standard quadratic Gauss sum `gaussQuadSum N 1` for an odd prime `N`. -/
theorem gaussQuadSum_one_of_odd_prime (N : ℕ) (hN_prime : Nat.Prime N) (hN_odd : Odd N) :
    gaussQuadSum N 1 = if N % 4 = 1 then (Real.sqrt N : ℂ) else Complex.I * (Real.sqrt N : ℂ) := by
  have : Fact N.Prime := ⟨hN_prime⟩
  have hN2 : N ≠ 2 := by rintro rfl; exact absurd hN_odd (by decide)
  rw [gaussQuadSum_eq_genQuadGaussSum,
    GaussSum.genQuadGaussSum_zero_linear_of_odd hN_odd (by simp),
    TauCeti.kroneckerSym_eq_legendreSym 1 N hN2, legendreSym.at_one, Int.cast_one,
    mul_one, GaussSum.oddGaussSign_def]
  have hmod : (N : ℤ) % 4 = ((N % 4 : ℕ) : ℤ) := by omega
  rw [hmod]
  obtain ⟨r, rfl⟩ := hN_odd
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr
  · have h1 : (2 * r + 1) % 4 = 1 := by omega
    simp [h1]
  · have h3 : (2 * r + 1) % 4 = 3 := by omega
    simp [h3]

/-- Multiplicative evaluation of the quadratic Gauss sum `gaussQuadSum N b` in terms of the
Legendre symbol `(b / N)` and `gaussQuadSum N 1` for an odd prime `N` and `N ∤ b`. -/
theorem gaussQuadSum_eq_legendreSym_mul (N : ℕ) [Fact N.Prime] (hN_odd : Odd N) (b : ℤ)
    (hb : ¬ (N : ℤ) ∣ b) : gaussQuadSum N b = (legendreSym N b : ℂ) * gaussQuadSum N 1 := by
  have hN_prime : Nat.Prime N := Fact.out
  have hN2 : N ≠ 2 := by rintro rfl; exact absurd hN_odd (by decide)
  have hcop : Nat.Coprime b.natAbs N := coprime_natAbs_of_prime_not_dvd hN_prime hb
  rw [gaussQuadSum_eq_genQuadGaussSum N b,
    GaussSum.genQuadGaussSum_zero_linear_of_odd hN_odd hcop,
    TauCeti.kroneckerSym_eq_legendreSym b N hN2,
    gaussQuadSum_one_of_odd_prime N hN_prime hN_odd, GaussSum.oddGaussSign_def]
  have hmod : (N : ℤ) % 4 = ((N % 4 : ℕ) : ℤ) := by omega
  rw [hmod]
  obtain ⟨r, rfl⟩ := hN_odd
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr
  · have h1 : (2 * r + 1) % 4 = 1 := by omega
    rw [h1]
    simp [mul_comm]
  · have h3 : (2 * r + 1) % 4 = 3 := by omega
    rw [h3]
    simp
    ring

/-- Evaluation of the quadratic exponential sum `∑_{n=0}^{6} exp(-2πi n²/7) = -i √7`. -/
theorem sum_range_exp_neg_sq_seven :
    ∑ n ∈ Finset.range 7, Complex.exp (-2 * Complex.I * Real.pi * ((n : ℤ) ^ 2) / 7) =
      -Complex.I * (Real.sqrt 7 : ℂ) := by
  have h7_prime : Nat.Prime 7 := by decide
  have : Fact (Nat.Prime 7) := ⟨h7_prime⟩
  have h7_odd : Odd 7 := by decide
  have h7_ndvd : ¬ (7 : ℤ) ∣ (-1 : ℤ) := by decide
  have hsum :
      (∑ n ∈ Finset.range 7, Complex.exp (-2 * Complex.I * Real.pi * ((n : ℤ) ^ 2) / 7)) =
        gaussQuadSum 7 (-1) := by
    rw [gaussQuadSum_def]
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    push_cast
    ring
  rw [hsum, gaussQuadSum_eq_legendreSym_mul 7 h7_odd (-1) h7_ndvd,
    gaussQuadSum_one_of_odd_prime 7 h7_prime h7_odd,
    legendreSym.at_neg_one (by decide : 7 ≠ 2),
    ZMod.χ₄_nat_three_mod_four (by decide : 7 % 4 = 3)]
  simp [show (7 : ℕ) % 4 ≠ 1 by decide]

/-- Closed-form formula for the zero-frequency DFT coefficient `zcDFT N u 0` of a simplified
Zadoff--Chu sequence of odd prime length `N` when `N ∤ u`. -/
theorem zcDFT_zero_eq (N : ℕ) [Fact N.Prime] (hN_odd : Odd N) (u : ℤ) (hu : ¬ (N : ℤ) ∣ u) :
    zcDFT N u 0 =
      (legendreSym N (2 * u) : ℂ) * zcEta N * (Real.sqrt N : ℂ) *
        Complex.exp (2 * Complex.I * Real.pi * u * ((N + 1) / 2 : ℤ) ^ 3 / N) := by
  have hN_prime : Nat.Prime N := Fact.out
  have hN2 : N ≠ 2 := by rintro rfl; exact absurd hN_odd (by decide)
  have hN : N ≠ 0 := hN_prime.ne_zero
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  let α : ℤ := ((N + 1) / 2 : ℤ)
  have halpha : 2 * α = (N : ℤ) + 1 := by
    obtain ⟨r, hr⟩ := hN_odd
    dsimp only [α]
    omega
  have hterm : ∀ n : ℤ,
      zcSeq N u n =
        Complex.exp (2 * Complex.I * Real.pi * u * α ^ 3 / N) *
          Complex.exp (2 * Complex.I * Real.pi * (-u * α) * (n + α) ^ 2 / N) := by
    intro n
    have heven : ∃ t : ℤ, n * (n + (N : ℤ) + 2) = 2 * t := by
      obtain ⟨r, hr⟩ := hN_odd
      have hNr : (N : ℤ) = 2 * r + 1 := by exact_mod_cast hr
      rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · refine ⟨m * (m + m + 2 * r + 3), ?_⟩
        rw [hNr]
        ring
      · refine ⟨(2 * m + 1) * (m + r + 2), ?_⟩
        rw [hNr]
        ring
    obtain ⟨t, ht⟩ := heven
    rw [zcSeq_eq_exp, ← Complex.exp_add,
      ← exp_add_int_mul_two_pi_mul_I
        (2 * Complex.I * Real.pi * u * α ^ 3 / N +
          2 * Complex.I * Real.pi * (-u * α) * (n + α) ^ 2 / N) (u * t)]
    congr 1
    have hpoly :
        -u * (n * (n + 1)) =
          2 * u * α ^ 3 + 2 * (-u * α) * (n + α) ^ 2 + 2 * (N : ℤ) * (u * t) := by
      calc
        -u * (n * (n + 1))
            = -u * ((N : ℤ) + 1) * n ^ 2 - u * ((N : ℤ) + 1) ^ 2 * n +
                u * (N : ℤ) * (n * (n + (N : ℤ) + 2)) := by ring
        _ = -u * (2 * α) * n ^ 2 - u * (2 * α) ^ 2 * n +
              u * (N : ℤ) * (2 * t) := by rw [← halpha, ← ht]
        _ = 2 * u * α ^ 3 + 2 * (-u * α) * (n + α) ^ 2 + 2 * (N : ℤ) * (u * t) := by ring
    have hpolyC :
        -(u : ℂ) * (n * (n + 1)) =
          2 * u * α ^ 3 + 2 * (-u * α) * (n + α) ^ 2 + 2 * (N : ℂ) * (u * t) := by
      exact_mod_cast hpoly
    have hbase :
        -Complex.I * Real.pi * u * (n * (n + 1)) / N =
          Complex.I * Real.pi * (-(u : ℂ) * (n * (n + 1))) / N := by
      ring
    rw [hbase, hpolyC]
    push_cast
    field_simp [hN']
  let f : ℤ → ℂ := fun m => Complex.exp (2 * Complex.I * Real.pi * (-u * α) * m ^ 2 / N)
  have hf_per : Function.Periodic f N := by
    intro m
    dsimp only [f]
    rw [← exp_add_int_mul_two_pi_mul_I
      (2 * Complex.I * Real.pi * (-u * α) * m ^ 2 / N) (-u * α * (2 * m + N))]
    congr 1
    push_cast
    field_simp [hN']
    ring
  have hsum_eq : zcDFT N u 0 =
      Complex.exp (2 * Complex.I * Real.pi * u * α ^ 3 / N) * gaussQuadSum N (-u * α) := by
    rw [zcDFT_zero]
    have h1 :
        ∑ n ∈ Finset.range N, zcSeq N u n =
          ∑ n ∈ Finset.range N,
            Complex.exp (2 * Complex.I * Real.pi * u * α ^ 3 / N) * f ((n : ℤ) + α) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [f]
      push_cast
      exact hterm n
    rw [h1, ← Finset.mul_sum, sum_range_periodic_add N hf_per α, gaussQuadSum_def]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [f]
    push_cast
    ring
  have hndvd : ¬ (N : ℤ) ∣ (-u * α) := by
    have hp_int : Prime (N : ℤ) := Nat.prime_iff_prime_int.mp hN_prime
    intro hdvd
    rcases hp_int.dvd_or_dvd hdvd with hdu | hdα
    · exact hu (Int.dvd_neg.mp hdu)
    · have hd2α : (N : ℤ) ∣ 2 * α := dvd_mul_of_dvd_right hdα 2
      rw [halpha] at hd2α
      exact hp_int.not_dvd_one ((Int.dvd_add_right (dvd_refl (N : ℤ))).mp hd2α)
  rw [hsum_eq, gaussQuadSum_eq_legendreSym_mul N hN_odd (-u * α) hndvd]
  have h2_ndvd : ¬ (N : ℤ) ∣ 2 := by
    intro hdvd
    have hle : N ≤ 2 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp hdvd)
    have hge : 2 ≤ N := hN_prime.two_le
    exact hN2 (by omega)
  have h2_ne : ((2 : ℤ) : ZMod N) ≠ 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd 2 N).not.mpr h2_ndvd
  have hmod : 4 * (-u * α) ≡ (-1) * (2 * u) [ZMOD N] := by
    refine Int.modEq_iff_dvd.mpr ⟨2 * u, ?_⟩
    calc
      (-1) * (2 * u) - 4 * (-u * α) = 2 * u * (2 * α - 1) := by ring
      _ = 2 * u * (N : ℤ) := by rw [halpha]; ring
      _ = (N : ℤ) * (2 * u) := by ring
  have hleg_eq : legendreSym N (-u * α) = legendreSym N (-1) * legendreSym N (2 * u) := by
    have h1 : legendreSym N (4 * (-u * α)) = legendreSym N ((-1) * (2 * u)) := by
      rw [legendreSym.mod, (hmod : (4 * (-u * α)) % (N : ℤ) = ((-1) * (2 * u)) % (N : ℤ)),
        ← legendreSym.mod]
    have h4 : legendreSym N (4 * (-u * α)) = legendreSym N (-u * α) := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, legendreSym.mul, legendreSym.sq_one' N h2_ne, one_mul]
    have h1_rhs : legendreSym N ((-1) * (2 * u)) = legendreSym N (-1) * legendreSym N (2 * u) :=
      legendreSym.mul N (-1) (2 * u)
    rw [h4, h1_rhs] at h1
    exact h1
  rw [hleg_eq, gaussQuadSum_one_of_odd_prime N hN_prime hN_odd]
  obtain ⟨r, hr⟩ := hN_odd
  rcases Nat.mod_two_eq_zero_or_one r with hr2 | hr2
  · have h1 : N % 4 = 1 := by omega
    rw [legendreSym.at_neg_one hN2, ZMod.χ₄_nat_one_mod_four h1, zcEta_of_mod_four_eq_one h1]
    simp only [h1, ↓reduceIte, one_mul]
    ring
  · have h3 : N % 4 = 3 := by omega
    rw [legendreSym.at_neg_one hN2, ZMod.χ₄_nat_three_mod_four h3, zcEta_of_mod_four_eq_three h3]
    simp only [h3, show 3 ≠ 1 by decide, ↓reduceIte, Int.cast_mul, Int.cast_neg, Int.cast_one]
    ring

/-- Closed-form formula for the zero-frequency DFT coefficient `zcDFT N u 0` for natural root
indices `1 ≤ u ≤ N - 1`. -/
theorem zcDFT_zero_eq_of_mem_Icc (N : ℕ) [Fact N.Prime] (hN_odd : Odd N) (u : ℕ)
    (hu₁ : 1 ≤ u) (hu₂ : u ≤ N - 1) :
    zcDFT N u 0 =
      (legendreSym N (2 * u) : ℂ) * zcEta N * (Real.sqrt N : ℂ) *
        Complex.exp (2 * Complex.I * Real.pi * u * ((N + 1) / 2 : ℤ) ^ 3 / N) := by
  have hu_ndvd : ¬ (N : ℤ) ∣ (u : ℤ) := by
    intro hdvd
    have hle : N ≤ u := Nat.le_of_dvd hu₁ (Int.ofNat_dvd.mp hdvd)
    omega
  exact zcDFT_zero_eq N hN_odd u hu_ndvd

/-- Every coefficient of the DFT of a simplified Zadoff--Chu sequence of odd prime length `N`
with `N ∤ u` has constant modulus `√N`. -/
theorem norm_zcDFT (N : ℕ) [Fact N.Prime] (hN_odd : Odd N) (u : ℤ) (hu : ¬ (N : ℤ) ∣ u)
    (k : ℤ) : ‖zcDFT N u k‖ = Real.sqrt N := by
  have hN_prime : Nat.Prime N := Fact.out
  obtain ⟨uInv, hinv⟩ := exists_mul_modEq_one hN_prime hu
  rw [zcDFT_eq_zero_mul N hN_prime hN_odd u uInv hinv k, norm_mul, Complex.norm_conj,
    norm_zcSeq, mul_one, zcDFT_zero]
  simp_rw [zcSeq_def]
  have hcop : Nat.Coprime u.natAbs N := coprime_natAbs_of_prime_not_dvd hN_prime hu
  have hc : (1 : ℤ) ≡ (N : ℤ) [ZMOD 2] := by
    obtain ⟨r, rfl⟩ := hN_odd
    exact Int.modEq_iff_dvd.mpr ⟨r, by push_cast; ring⟩
  exact norm_sum_zcSeqFull N hN_prime.ne_zero u hcop hc 0

/-- Every coefficient of the DFT of a simplified Zadoff--Chu sequence of odd prime length `N`
for natural root index `1 ≤ u ≤ N - 1` has constant modulus `√N`. -/
theorem norm_zcDFT_of_mem_Icc (N : ℕ) [Fact N.Prime] (hN_odd : Odd N) (u : ℕ)
    (hu₁ : 1 ≤ u) (hu₂ : u ≤ N - 1) (k : ℤ) : ‖zcDFT N u k‖ = Real.sqrt N := by
  have hu_ndvd : ¬ (N : ℤ) ∣ (u : ℤ) := by
    intro hdvd
    have hle : N ≤ u := Nat.le_of_dvd hu₁ (Int.ofNat_dvd.mp hdvd)
    omega
  exact norm_zcDFT N hN_odd u hu_ndvd k

private lemma zcDFT_zero_eq_exp_of_mod_four_eq_three (N : ℕ) [Fact N.Prime] (hN3 : N % 4 = 3)
    (u : ℤ) (hu : ¬ (N : ℤ) ∣ u) :
    zcDFT N u 0 =
      (Real.sqrt N : ℂ) *
        Complex.exp (Complex.I * Real.pi *
          ((4 * u * ((N + 1) / 2 : ℤ) ^ 3 - legendreSym N (2 * u) * N : ℤ) : ℂ) / (2 * N)) := by
  have hN_prime : Nat.Prime N := Fact.out
  have hN_odd : Odd N := Nat.odd_iff.mpr (by omega)
  have hN : N ≠ 0 := hN_prime.ne_zero
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [zcDFT_zero_eq N hN_odd u hu, zcEta_of_mod_four_eq_three hN3]
  have h2u_ndvd : ¬ (N : ℤ) ∣ 2 * u := by
    have hp_int : Prime (N : ℤ) := Nat.prime_iff_prime_int.mp hN_prime
    intro hdvd
    rcases hp_int.dvd_or_dvd hdvd with hd2 | hdu
    · have hle : N ≤ 2 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp hd2)
      omega
    · exact hu hdu
  have h2u_ne : ((2 * u : ℤ) : ZMod N) ≠ 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * u) N).not.mpr h2u_ndvd
  have hphase :
      (legendreSym N (2 * u) : ℂ) * (-Complex.I) =
        Complex.exp (-Complex.I * Real.pi * (legendreSym N (2 * u) : ℂ) / 2) := by
    rcases legendreSym.eq_one_or_neg_one N h2u_ne with h1 | hm1
    · rw [h1, Int.cast_one, one_mul,
        show -Complex.I * Real.pi * (1 : ℂ) / 2 = -(Real.pi / 2 * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    · rw [hm1, Int.cast_neg, Int.cast_one,
        show -Complex.I * Real.pi * (-1 : ℂ) / 2 = Real.pi / 2 * Complex.I by ring,
        Complex.exp_pi_div_two_mul_I]
      ring
  rw [show (legendreSym N (2 * u) : ℂ) * (-Complex.I) * (Real.sqrt N : ℂ) *
      Complex.exp (2 * Complex.I * Real.pi * u * ((N + 1) / 2 : ℤ) ^ 3 / N) =
    (Real.sqrt N : ℂ) * (((legendreSym N (2 * u) : ℂ) * (-Complex.I)) *
      Complex.exp (2 * Complex.I * Real.pi * u * ((N + 1) / 2 : ℤ) ^ 3 / N)) by ring,
    hphase, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp [hN']
  ring

private lemma exp_pi_mul_emod_four_mul (N : ℕ) (hN : N ≠ 0) (A : ℤ) :
    Complex.exp (Complex.I * Real.pi * ((A % (4 * N) : ℤ) : ℂ) / (2 * N)) =
      Complex.exp (Complex.I * Real.pi * (A : ℂ) / (2 * N)) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (Int.mod_modEq A (4 * (N : ℤ)))
  have hdiv : A % (4 * (N : ℤ)) = A - 4 * (N : ℤ) * q := by linarith
  rw [← exp_add_int_mul_two_pi_mul_I (Complex.I * Real.pi * (A : ℂ) / (2 * N)) (-q)]
  congr 1
  rw [hdiv]
  push_cast
  field_simp [hN']
  ring

private lemma conj_zcSeq_mul_inv_eq_exp_of_odd_inv (N : ℕ) (hN : N ≠ 0) (u uInv : ℤ)
    (hodd_inv : Odd uInv) (hinv : u * uInv ≡ 1 [ZMOD N]) (k : ℤ) :
    starRingEnd ℂ (zcSeq N u (uInv * k)) =
      Complex.exp (Complex.I * Real.pi * ((2 * k * (uInv * k + 1) : ℤ) : ℂ) / (2 * N)) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hinv
  have huu : u * uInv = 1 - (N : ℤ) * m := by linarith
  have hk_even : ∃ t : ℤ, k * (uInv * k + 1) = 2 * t := by
    obtain ⟨r, rfl⟩ := hodd_inv
    rcases Int.even_or_odd k with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact ⟨s * ((2 * r + 1) * (s + s) + 1), by ring⟩
    · exact ⟨(2 * s + 1) * (2 * r * s + r + s + 1), by ring⟩
  obtain ⟨t, ht⟩ := hk_even
  rw [conj_zcSeq, ← exp_add_int_mul_two_pi_mul_I
    (Complex.I * Real.pi * ((2 * k * (uInv * k + 1) : ℤ) : ℂ) / (2 * N)) (-(m * t))]
  congr 1
  have hpoly :
      2 * u * ((uInv * k) * (uInv * k + 1)) =
        2 * k * (uInv * k + 1) + 4 * (N : ℤ) * (-(m * t)) := by
    calc
      2 * u * ((uInv * k) * (uInv * k + 1))
          = 2 * (u * uInv) * (k * (uInv * k + 1)) := by ring
      _ = 2 * (1 - (N : ℤ) * m) * (k * (uInv * k + 1)) := by rw [huu]
      _ = 2 * k * (uInv * k + 1) - 2 * (N : ℤ) * m * (k * (uInv * k + 1)) := by ring
      _ = 2 * k * (uInv * k + 1) - 2 * (N : ℤ) * m * (2 * t) := by rw [ht]
      _ = 2 * k * (uInv * k + 1) + 4 * (N : ℤ) * (-(m * t)) := by ring
  have hpolyC :
      2 * (u : ℂ) * (((uInv : ℂ) * k) * ((uInv : ℂ) * k + 1)) =
        2 * k * ((uInv : ℂ) * k + 1) + 4 * (N : ℂ) * (-((m : ℂ) * t)) := by
    exact_mod_cast hpoly
  push_cast
  rw [show Complex.I * Real.pi * u * (((uInv : ℂ) * k) * ((uInv : ℂ) * k + 1)) / N =
      Complex.I * Real.pi * (2 * (u : ℂ) * (((uInv : ℂ) * k) * ((uInv : ℂ) * k + 1))) /
        (2 * N) by field_simp [hN'],
    hpolyC]
  field_simp [hN']
  ring

private lemma conj_zcSeq_mul_inv_eq_exp (N : ℕ) (hN_odd : Odd N) (u uInv : ℤ)
    (hinv : u * uInv ≡ 1 [ZMOD N]) (k : ℤ) :
    starRingEnd ℂ (zcSeq N u (uInv * k)) =
      Complex.exp (Complex.I * Real.pi *
        ((2 * uInv * k * (k + 1) - 2 * k * (uInv - 1) * (N + 1) : ℤ) : ℂ) / (2 * N)) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_odd.pos.ne'
  rw [conj_zcSeq_mul_inv_eq N hN_odd u uInv hinv k, conj_zcSeq, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [hN']
  ring

private lemma zcDFT_zero_eq_exp_of_mod_four_eq_one (N : ℕ) [Fact N.Prime] (hN1 : N % 4 = 1)
    (u : ℤ) (hu : ¬ (N : ℤ) ∣ u) :
    zcDFT N u 0 =
      (Real.sqrt N : ℂ) *
        Complex.exp (Complex.I * Real.pi *
          ((4 * u * ((N + 1) / 2 : ℤ) ^ 3 + (1 - legendreSym N (2 * u)) * N : ℤ) : ℂ) /
          (2 * N)) := by
  have hN_prime : Nat.Prime N := Fact.out
  have hN_odd : Odd N := Nat.odd_iff.mpr (by omega)
  have hN : N ≠ 0 := hN_prime.ne_zero
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [zcDFT_zero_eq N hN_odd u hu, zcEta_of_mod_four_eq_one hN1, mul_one]
  have h2u_ndvd : ¬ (N : ℤ) ∣ 2 * u := by
    have hp_int : Prime (N : ℤ) := Nat.prime_iff_prime_int.mp hN_prime
    intro hdvd
    rcases hp_int.dvd_or_dvd hdvd with hd2 | hdu
    · have hle : N ≤ 2 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp hd2)
      have hge : 2 ≤ N := hN_prime.two_le
      omega
    · exact hu hdu
  have h2u_ne : ((2 * u : ℤ) : ZMod N) ≠ 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * u) N).not.mpr h2u_ndvd
  have hphase :
      (legendreSym N (2 * u) : ℂ) =
        Complex.exp (Complex.I * Real.pi * (1 - (legendreSym N (2 * u) : ℂ)) / 2) := by
    rcases legendreSym.eq_one_or_neg_one N h2u_ne with h1 | hm1
    · rw [h1]
      simp
    · rw [hm1]
      have hexp : Complex.I * Real.pi * (1 - ((-1 : ℤ) : ℂ)) / 2 = Real.pi * Complex.I := by
        push_cast
        ring
      rw [hexp, Complex.exp_pi_mul_I]
      norm_num
  rw [show (legendreSym N (2 * u) : ℂ) * (Real.sqrt N : ℂ) *
      Complex.exp (2 * Complex.I * Real.pi * u * ((N + 1) / 2 : ℤ) ^ 3 / N) =
    (Real.sqrt N : ℂ) * ((legendreSym N (2 * u) : ℂ) *
      Complex.exp (2 * Complex.I * Real.pi * u * ((N + 1) / 2 : ℤ) ^ 3 / N)) by ring,
    hphase, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp [hN']
  ring

private lemma zcDFT_eq_exp_mod_four_aux (N : ℕ) (hN_prime : Nat.Prime N) (hN_odd : Odd N)
    (u uInv : ℤ) (hinv : u * uInv ≡ 1 [ZMOD N]) (k A B C : ℤ)
    (h0 : zcDFT N u 0 = (Real.sqrt N : ℂ) * Complex.exp (Complex.I * Real.pi * A / (2 * N)))
    (hk : starRingEnd ℂ (zcSeq N u (uInv * k)) =
      Complex.exp (Complex.I * Real.pi * B / (2 * N)))
    (hC : C = A + B) :
    zcDFT N u k =
      (Real.sqrt N : ℂ) *
        Complex.exp (Complex.I * Real.pi * ((C % (4 * N) : ℤ) : ℂ) / (2 * N)) := by
  have hN : N ≠ 0 := hN_prime.ne_zero
  rw [exp_pi_mul_emod_four_mul N hN, zcDFT_eq_zero_mul N hN_prime hN_odd u uInv hinv k,
    h0, hk, mul_assoc, ← Complex.exp_add, hC]
  congr 2
  push_cast
  ring

/-- Single-exponential modular formula for `zcDFT N u k` when `N ≡ 3 (mod 4)` and the modular
inverse `uInv` of `u` modulo `N` is odd. -/
theorem zcDFT_eq_exp_mod_four_mul_of_odd_inv (N : ℕ) [Fact N.Prime] (hN3 : N % 4 = 3) (u : ℤ)
    (hu : ¬ (N : ℤ) ∣ u) (uInv : ℤ) (hodd_inv : Odd uInv) (hinv : u * uInv ≡ 1 [ZMOD N])
    (k : ℤ) :
    let χ : ℤ :=
      (4 * u * ((N + 1) / 2 : ℤ) ^ 3 - legendreSym N (2 * u) * N + 2 * k * (uInv * k + 1)) %
        (4 * N)
    zcDFT N u k = (Real.sqrt N : ℂ) * Complex.exp (Complex.I * Real.pi * χ / (2 * N)) := by
  have hN_prime : Nat.Prime N := Fact.out
  exact zcDFT_eq_exp_mod_four_aux N hN_prime (Nat.odd_iff.mpr (by omega)) u uInv hinv k
    (4 * u * ((N + 1) / 2 : ℤ) ^ 3 - legendreSym N (2 * u) * N)
    (2 * k * (uInv * k + 1))
    (4 * u * ((N + 1) / 2 : ℤ) ^ 3 - legendreSym N (2 * u) * N + 2 * k * (uInv * k + 1))
    (zcDFT_zero_eq_exp_of_mod_four_eq_three N hN3 u hu)
    (conj_zcSeq_mul_inv_eq_exp_of_odd_inv N hN_prime.ne_zero u uInv hodd_inv hinv k)
    (by ring)

/-- Single-exponential modular formula for `zcDFT N u k` when `N ≡ 3 (mod 4)` for any modular
inverse `uInv` of `u` modulo `N`. -/
theorem zcDFT_eq_exp_mod_four_mul (N : ℕ) [Fact N.Prime] (hN3 : N % 4 = 3) (u : ℤ)
    (hu : ¬ (N : ℤ) ∣ u) (uInv : ℤ) (hinv : u * uInv ≡ 1 [ZMOD N]) (k : ℤ) :
    let χ : ℤ :=
      (4 * u * ((N + 1) / 2 : ℤ) ^ 3 - legendreSym N (2 * u) * N +
          2 * uInv * k * (k + 1) - 2 * k * (uInv - 1) * (N + 1)) %
        (4 * N)
    zcDFT N u k = (Real.sqrt N : ℂ) * Complex.exp (Complex.I * Real.pi * χ / (2 * N)) := by
  have hN_odd : Odd N := Nat.odd_iff.mpr (by omega)
  exact zcDFT_eq_exp_mod_four_aux N Fact.out hN_odd u uInv hinv k
    (4 * u * ((N + 1) / 2 : ℤ) ^ 3 - legendreSym N (2 * u) * N)
    (2 * uInv * k * (k + 1) - 2 * k * (uInv - 1) * (N + 1))
    (4 * u * ((N + 1) / 2 : ℤ) ^ 3 - legendreSym N (2 * u) * N +
      2 * uInv * k * (k + 1) - 2 * k * (uInv - 1) * (N + 1))
    (zcDFT_zero_eq_exp_of_mod_four_eq_three N hN3 u hu)
    (conj_zcSeq_mul_inv_eq_exp N hN_odd u uInv hinv k)
    (by ring)

/-- Single-exponential modular formula for `zcDFT N u k` when `N ≡ 1 (mod 4)` and the modular
inverse `uInv` of `u` modulo `N` is odd. -/
theorem zcDFT_eq_exp_mod_four_one_of_odd_inv (N : ℕ) [Fact N.Prime] (hN1 : N % 4 = 1) (u : ℤ)
    (hu : ¬ (N : ℤ) ∣ u) (uInv : ℤ) (hodd_inv : Odd uInv) (hinv : u * uInv ≡ 1 [ZMOD N])
    (k : ℤ) :
    let χ : ℤ :=
      (4 * u * ((N + 1) / 2 : ℤ) ^ 3 + (1 - legendreSym N (2 * u)) * N +
          2 * k * (uInv * k + 1)) %
        (4 * N)
    zcDFT N u k = (Real.sqrt N : ℂ) * Complex.exp (Complex.I * Real.pi * χ / (2 * N)) := by
  have hN_prime : Nat.Prime N := Fact.out
  exact zcDFT_eq_exp_mod_four_aux N hN_prime (Nat.odd_iff.mpr (by omega)) u uInv hinv k
    (4 * u * ((N + 1) / 2 : ℤ) ^ 3 + (1 - legendreSym N (2 * u)) * N)
    (2 * k * (uInv * k + 1))
    (4 * u * ((N + 1) / 2 : ℤ) ^ 3 + (1 - legendreSym N (2 * u)) * N +
      2 * k * (uInv * k + 1))
    (zcDFT_zero_eq_exp_of_mod_four_eq_one N hN1 u hu)
    (conj_zcSeq_mul_inv_eq_exp_of_odd_inv N hN_prime.ne_zero u uInv hodd_inv hinv k)
    (by ring)

/-- Single-exponential modular formula for `zcDFT N u k` when `N ≡ 1 (mod 4)` for any modular
inverse `uInv` of `u` modulo `N`. -/
theorem zcDFT_eq_exp_mod_four_one (N : ℕ) [Fact N.Prime] (hN1 : N % 4 = 1) (u : ℤ)
    (hu : ¬ (N : ℤ) ∣ u) (uInv : ℤ) (hinv : u * uInv ≡ 1 [ZMOD N]) (k : ℤ) :
    let χ : ℤ :=
      (4 * u * ((N + 1) / 2 : ℤ) ^ 3 + (1 - legendreSym N (2 * u)) * N +
          2 * uInv * k * (k + 1) - 2 * k * (uInv - 1) * (N + 1)) %
        (4 * N)
    zcDFT N u k = (Real.sqrt N : ℂ) * Complex.exp (Complex.I * Real.pi * χ / (2 * N)) := by
  have hN_odd : Odd N := Nat.odd_iff.mpr (by omega)
  exact zcDFT_eq_exp_mod_four_aux N Fact.out hN_odd u uInv hinv k
    (4 * u * ((N + 1) / 2 : ℤ) ^ 3 + (1 - legendreSym N (2 * u)) * N)
    (2 * uInv * k * (k + 1) - 2 * k * (uInv - 1) * (N + 1))
    (4 * u * ((N + 1) / 2 : ℤ) ^ 3 + (1 - legendreSym N (2 * u)) * N +
      2 * uInv * k * (k + 1) - 2 * k * (uInv - 1) * (N + 1))
    (zcDFT_zero_eq_exp_of_mod_four_eq_one N hN1 u hu)
    (conj_zcSeq_mul_inv_eq_exp N hN_odd u uInv hinv k)
    (by ring)

end Papers.arxiv_2311_01035

end
