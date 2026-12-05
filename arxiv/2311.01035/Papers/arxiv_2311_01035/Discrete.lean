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

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Discrete Zadoff--Chu Sequences and Correlation Properties

This module formalizes the definition and discrete correlation properties of Zadoff--Chu (ZC)
sequences from Section 2 and Appendix A of Gregoratti, Arteaga, and Broquetas,
*"Mathematical Properties of the Zadoff--Chu Sequences"* (`arXiv:2311.01035v1`), in Lean with
standard axioms.

## Main declarations

- `zcSeqFull`, `zcSeqFull_def`: general Zadoff--Chu sequence
  `x_u[n] = exp(-i * pi * u * n * (n + c + 2 * q) / N)`
- `zcSeq`, `zcSeq_def`, `zcSeq_eq_exp`: simplified Zadoff--Chu sequence with `c = 1` and `q = 0`
- `zcCorr`, `zcCorr_def`: periodic correlation `R_{u,v}[tau]` between two Zadoff--Chu sequences
- `norm_zcSeqFull`, `norm_zcSeq`: unimodularity (constant unit modulus)
- `zcSeqFull_add_mul`, `periodic_zcSeqFull`, `zcSeqFull_congr`, `periodic_zcSeq`, `zcSeq_congr`:
  `N`-periodicity and residue invariance when `c ≡ N [ZMOD 2]` (or `Odd N`)
- `sum_range_periodic_add`, `sum_range_periodic_sub`: shift invariance of full-period sums
- `sum_range_exp_two_pi_mul_div`: discrete exponential orthogonality over `Finset.range N`
- `zcAutoCorr_eq_ite`, `zcAutoCorr_eq_ite_of_mem_Icc`: ideal periodic autocorrelation
- `zcCrossCorr_eq_mul_sum`, `norm_sq_sum_zcSeqFull`, `norm_sum_zcSeqFull`, `norm_zcCrossCorr`,
  `norm_zcCrossCorr_of_mem_Icc`: constant-magnitude periodic cross-correlation
  `‖R_{u,v}[tau]‖ = √N` when `gcd(|u - v|, N) = 1`
- `zcSeqFull_eq_shift_mul`: reduction of the phase offset `q` to a shift and constant rotation

## Source correspondence

- General ZC sequence definition and unimodularity: Section 2
- Periodicity (`zcSeqFull_add_mul`, `periodic_zcSeqFull`, `periodic_zcSeq`): Appendix A
- Ideal autocorrelation (`zcAutoCorr_eq_ite`): Appendix A
- Cross-correlation (`zcCrossCorr_eq_mul_sum`, `norm_zcCrossCorr`): Appendix A
- Phase-offset shift identity (`zcSeqFull_eq_shift_mul`): Appendix A

## Formalization Notes

- Section 2 and Appendix A (`claim:xcorr`): the displayed cross-correlation equality omits the
  complex modulus bars around the middle sum `∑_{n=0}^{N-1} x_u[n] x_v^*[n + tau]`; the modulus
  equals `√N` (`norm_zcCrossCorr`, `norm_zcCrossCorr_of_mem_Icc`), whereas the complex sum itself
  is generally non-real.
-/

@[expose] public section

namespace Papers.arxiv_2311_01035

/-- General Zadoff--Chu sequence of length `N`, root `u`, parity parameter `c`, and phase offset
`q` at integer index `n`. -/
noncomputable def zcSeqFull (N : ℕ) (u c q n : ℤ) : ℂ :=
  Complex.exp (-Complex.I * Real.pi * u * (n * (n + c + 2 * q)) / N)

/-- Unfolding lemma for `zcSeqFull`. -/
theorem zcSeqFull_def (N : ℕ) (u c q n : ℤ) :
    zcSeqFull N u c q n = Complex.exp (-Complex.I * Real.pi * u * (n * (n + c + 2 * q)) / N) :=
  rfl

/-- Simplified Zadoff--Chu sequence of odd length `N` and root `u` (setting `c = 1` and
`q = 0`). -/
noncomputable def zcSeq (N : ℕ) (u n : ℤ) : ℂ :=
  zcSeqFull N u 1 0 n

/-- Unfolding lemma for `zcSeq` in terms of `zcSeqFull`. -/
theorem zcSeq_def (N : ℕ) (u n : ℤ) : zcSeq N u n = zcSeqFull N u 1 0 n :=
  rfl

/-- Exponential formula for the simplified Zadoff--Chu sequence `zcSeq`. -/
theorem zcSeq_eq_exp (N : ℕ) (u n : ℤ) :
    zcSeq N u n = Complex.exp (-Complex.I * Real.pi * u * (n * (n + 1)) / N) := by
  rw [zcSeq_def, zcSeqFull_def]
  congr 1
  push_cast
  ring

/-- Periodic correlation at lag `tau` between Zadoff--Chu sequences of length `N` with roots
`u, v`, parity parameter `c`, and phase offsets `q₁, q₂`. -/
noncomputable def zcCorr (N : ℕ) (u v c q₁ q₂ τ : ℤ) : ℂ :=
  ∑ n ∈ Finset.range N, zcSeqFull N u c q₁ n * starRingEnd ℂ (zcSeqFull N v c q₂ (n + τ))

/-- Unfolding lemma for `zcCorr`. -/
theorem zcCorr_def (N : ℕ) (u v c q₁ q₂ τ : ℤ) :
    zcCorr N u v c q₁ q₂ τ =
      ∑ n ∈ Finset.range N, zcSeqFull N u c q₁ n * starRingEnd ℂ (zcSeqFull N v c q₂ (n + τ)) :=
  rfl

private lemma conj_zcSeqFull (N : ℕ) (v c q n : ℤ) :
    starRingEnd ℂ (zcSeqFull N v c q n) =
      Complex.exp (Complex.I * Real.pi * v * (n * (n + c + 2 * q)) / N) := by
  rw [zcSeqFull_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_add, map_neg, Complex.conj_I, Complex.conj_ofReal,
    map_intCast, map_natCast, map_ofNat]
  ring

private lemma exists_two_mul_of_modEq {c N : ℤ} (hc : c ≡ (N : ℤ) [ZMOD 2]) (k : ℤ) :
    ∃ t : ℤ, k * (c + k * N) = 2 * t := by
  obtain ⟨r, hr⟩ := Int.modEq_iff_dvd.mp hc
  have hc_eq : c = N - 2 * r := by linarith
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (c + (m + m) * N), by ring⟩
  · refine ⟨(2 * m + 1) * ((m + 1) * N - r), ?_⟩
    rw [hc_eq]
    ring

/-- Every term of a general Zadoff--Chu sequence has unit modulus. -/
@[simp]
theorem norm_zcSeqFull (N : ℕ) (u c q n : ℤ) : ‖zcSeqFull N u c q n‖ = 1 := by
  rw [zcSeqFull_def]
  have hexp :
      -Complex.I * Real.pi * u * (n * (n + c + 2 * q)) / N =
        ((-(Real.pi * u * (n * (n + c + 2 * q)) / N) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

/-- Every term of a simplified Zadoff--Chu sequence has unit modulus. -/
@[simp]
theorem norm_zcSeq (N : ℕ) (u n : ℤ) : ‖zcSeq N u n‖ = 1 := by
  rw [zcSeq_def, norm_zcSeqFull]

/-- Shifting the index of a general Zadoff--Chu sequence by an integer multiple `k * N` of `N`
leaves its value unchanged whenever `c ≡ N [ZMOD 2]`. -/
theorem zcSeqFull_add_mul (N : ℕ) (hN : N ≠ 0) (u : ℤ) {c : ℤ} (hc : c ≡ (N : ℤ) [ZMOD 2])
    (q n k : ℤ) : zcSeqFull N u c q (n + k * N) = zcSeqFull N u c q n := by
  rw [zcSeqFull_def, zcSeqFull_def]
  obtain ⟨t, ht⟩ := exists_two_mul_of_modEq hc k
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hpoly :
      (n + k * (N : ℤ)) * (n + k * (N : ℤ) + c + 2 * q) =
        n * (n + c + 2 * q) + (N : ℤ) * (2 * (k * (n + q) + t)) := by
    linear_combination (N : ℤ) * ht
  have hpolyC :
      ((n : ℂ) + k * N) * (n + k * N + c + 2 * q) =
        n * (n + c + 2 * q) + N * (2 * (k * (n + q) + t)) := by
    exact_mod_cast hpoly
  have hexp :
      -Complex.I * Real.pi * u * (((n : ℂ) + k * N) * (n + k * N + c + 2 * q)) / N =
        -Complex.I * Real.pi * u * (n * (n + c + 2 * q)) / N +
          ((-u * (k * (n + q) + t) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hpolyC]
    push_cast
    field_simp [hN']
    ring
  push_cast
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- A general Zadoff--Chu sequence is periodic with period `N` whenever `c ≡ N [ZMOD 2]`. -/
theorem periodic_zcSeqFull (N : ℕ) (hN : N ≠ 0) (u : ℤ) {c : ℤ} (hc : c ≡ (N : ℤ) [ZMOD 2])
    (q : ℤ) : Function.Periodic (zcSeqFull N u c q) N := by
  intro n
  simpa using zcSeqFull_add_mul N hN u hc q n 1

/-- Values of a general Zadoff--Chu sequence depend only on the residue of the index modulo `N`
when `c ≡ N [ZMOD 2]`. -/
theorem zcSeqFull_congr (N : ℕ) (hN : N ≠ 0) (u : ℤ) {c : ℤ} (hc : c ≡ (N : ℤ) [ZMOD 2]) (q : ℤ)
    {n₁ n₂ : ℤ} (hn : n₁ ≡ n₂ [ZMOD N]) : zcSeqFull N u c q n₁ = zcSeqFull N u c q n₂ := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hn
  have hn₂ : n₂ = n₁ + k * N := by linarith
  rw [hn₂, zcSeqFull_add_mul N hN u hc q n₁ k]

/-- A simplified Zadoff--Chu sequence of odd length `N` is periodic with period `N`. -/
theorem periodic_zcSeq (N : ℕ) (hN : Odd N) (u : ℤ) : Function.Periodic (zcSeq N u) N := by
  obtain ⟨m, rfl⟩ := hN
  have hne : 2 * m + 1 ≠ 0 := by omega
  have hc : (1 : ℤ) ≡ ((2 * m + 1 : ℕ) : ℤ) [ZMOD 2] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨m, by push_cast; ring⟩
  intro n
  simpa [zcSeq_def] using periodic_zcSeqFull (2 * m + 1) hne u hc 0 n

/-- Values of a simplified Zadoff--Chu sequence of odd length `N` depend only on the residue of
the index modulo `N`. -/
theorem zcSeq_congr (N : ℕ) (hN : Odd N) (u : ℤ) {n₁ n₂ : ℤ} (hn : n₁ ≡ n₂ [ZMOD N]) :
    zcSeq N u n₁ = zcSeq N u n₂ := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hn
  have hn₂ : n₂ = n₁ + k * N := by linarith
  rw [hn₂]
  simpa [mul_comm k (N : ℤ)] using (periodic_zcSeq N hN u).int_mul k n₁ |>.symm

private lemma sum_range_periodic_succ (N : ℕ) {f : ℤ → ℂ} (hf : Function.Periodic f N) :
    ∑ n ∈ Finset.range N, f (n + 1) = ∑ n ∈ Finset.range N, f n := by
  cases N with
  | zero => simp
  | succ M =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have h0 : f ((M : ℤ) + 1) = f 0 := by simpa using hf 0
    rw [h0]
    congr 1

/-- Summing an `N`-periodic function over `Finset.range N` is invariant under shifting the index
by any integer `shift`. -/
theorem sum_range_periodic_add (N : ℕ) {f : ℤ → ℂ} (hf : Function.Periodic f N) (shift : ℤ) :
    ∑ n ∈ Finset.range N, f (n + shift) = ∑ n ∈ Finset.range N, f n := by
  induction shift using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have hper : Function.Periodic (fun x : ℤ => f (x + i)) N := by
      intro x
      dsimp only
      have hx : x + (N : ℤ) + i = x + i + N := by ring
      rw [hx, hf]
    have h1 :
        ∑ n ∈ Finset.range N, f (n + (i + 1)) =
          ∑ n ∈ Finset.range N, f (n + 1 + i) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      congr 1
      ring
    exact h1.trans ((sum_range_periodic_succ N hper).trans ih)
  | pred i ih =>
    let g : ℤ → ℂ := fun x => f (x + (-↑i - 1))
    have hper : Function.Periodic g N := by
      intro x
      dsimp only [g]
      have hx : x + (N : ℤ) + (-↑i - 1) = x + (-↑i - 1) + N := by ring
      rw [hx, hf]
    have hlhs :
        ∑ n ∈ Finset.range N, g (n + 1) = ∑ n ∈ Finset.range N, f (n + -↑i) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [g]
      congr 1
      ring
    exact ((sum_range_periodic_succ N hper).symm.trans hlhs).trans ih

/-- Summing an `N`-periodic function over `Finset.range N` is invariant under subtracting any
integer `shift`. -/
theorem sum_range_periodic_sub (N : ℕ) {f : ℤ → ℂ} (hf : Function.Periodic f N) (shift : ℤ) :
    ∑ n ∈ Finset.range N, f (n - shift) = ∑ n ∈ Finset.range N, f n := by
  simpa [sub_eq_add_neg] using sum_range_periodic_add N hf (-shift)

/-- Orthogonality of discrete complex exponentials of period `N`: the sum of `exp(2πi m n / N)`
over `0 ≤ n < N` equals `N` if `N ∣ m` and `0` otherwise. -/
theorem sum_range_exp_two_pi_mul_div (N : ℕ) (hN : N ≠ 0) (m : ℤ) :
    (∑ n ∈ Finset.range N, Complex.exp (2 * Complex.I * Real.pi * (m * n) / N)) =
      if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  split_ifs with hm
  · obtain ⟨k, rfl⟩ := hm
    have hterm :
        ∀ n ∈ Finset.range N,
          Complex.exp (2 * Complex.I * Real.pi * (((N : ℤ) * k : ℤ) * n) / N) = 1 := by
      intro n _
      have hexp :
          2 * Complex.I * Real.pi * (((N : ℤ) * k : ℤ) * n) / N =
            ((k * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hN']
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_one]
  · set ζ : ℂ := Complex.exp (2 * Complex.I * Real.pi * m / N)
    have hpow :
        ∀ n ∈ Finset.range N,
          Complex.exp (2 * Complex.I * Real.pi * (m * n) / N) = ζ ^ n := by
      intro n _
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    rw [Finset.sum_congr rfl hpow]
    have hζN : ζ ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have hexp :
          (N : ℂ) * (2 * Complex.I * Real.pi * m / N) =
            (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN']
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have hζ1 : ζ ≠ 1 := by
      intro hEq
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hEq
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmC : (m : ℂ) = ((N * k : ℤ) : ℂ) := by
        have h1 :
            2 * Complex.I * Real.pi * (m : ℂ) / (N : ℂ) =
              (k : ℂ) * (2 * Real.pi * Complex.I) :=
          hk
        have h2 :
            (m : ℂ) / (N : ℂ) * (2 * Real.pi * Complex.I) =
              (k : ℂ) * (2 * Real.pi * Complex.I) := by
          linear_combination h1
        have h3 : (m : ℂ) / (N : ℂ) = (k : ℂ) := mul_right_cancel₀ h2pi h2
        push_cast
        exact ((div_eq_iff hN').mp h3).trans (mul_comm _ _)
      exact hm ⟨k, Int.cast_injective hmC⟩
    have hmul : (∑ n ∈ Finset.range N, ζ ^ n) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hζN, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ1)

/-- Ideal periodic autocorrelation of a general Zadoff--Chu sequence when `gcd(|u|, N) = 1`
and `c ≡ N [ZMOD 2]`. -/
theorem zcAutoCorr_eq_ite (N : ℕ) (hN : N ≠ 0) (u : ℤ) (hu : Nat.Coprime u.natAbs N)
    {c : ℤ} (hc : c ≡ (N : ℤ) [ZMOD 2]) (q τ : ℤ) :
    zcCorr N u u c q q τ = if (N : ℤ) ∣ τ then (N : ℂ) else 0 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [zcCorr_def]
  have hterm :
      ∀ n ∈ Finset.range N,
        zcSeqFull N u c q n * starRingEnd ℂ (zcSeqFull N u c q (n + τ)) =
          Complex.exp (Complex.I * Real.pi * u * (τ * (τ + c + 2 * q)) / N) *
            Complex.exp (2 * Complex.I * Real.pi * ((u * τ : ℤ) * n) / N) := by
    intro n _
    rw [zcSeqFull_def, conj_zcSeqFull, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_range_exp_two_pi_mul_div N hN (u * τ)]
  have hdvd : (N : ℤ) ∣ u * τ ↔ (N : ℤ) ∣ τ := by
    rw [Int.ofNat_dvd_left, Int.ofNat_dvd_left, Int.natAbs_mul]
    exact hu.symm.dvd_mul_left
  simp only [hdvd]
  split_ifs with hτ
  · obtain ⟨k, rfl⟩ := hτ
    obtain ⟨t, ht⟩ := exists_two_mul_of_modEq hc k
    have hpoly :
        ((N : ℤ) * k) * ((N : ℤ) * k + c + 2 * q) = (N : ℤ) * (2 * (k * q + t)) := by
      linear_combination (N : ℤ) * ht
    have hpolyC :
        ((N : ℂ) * k) * ((N : ℂ) * k + c + 2 * q) = (N : ℂ) * (2 * (k * q + t)) := by
      exact_mod_cast hpoly
    have hexp :
        Complex.I * Real.pi * u * (((N : ℂ) * k) * ((N : ℂ) * k + c + 2 * q)) / N =
          ((u * (k * q + t) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hpolyC]
      field_simp [hN']
      push_cast
      rfl
    push_cast
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  · simp

/-- Ideal periodic autocorrelation of a general Zadoff--Chu sequence for a natural root index
`1 ≤ u ≤ N - 1` coprime to `N`. -/
theorem zcAutoCorr_eq_ite_of_mem_Icc (N : ℕ) (hN : N ≠ 0) (u : ℕ) (hu₁ : 1 ≤ u)
    (hu₂ : u ≤ N - 1) (hcop : Nat.Coprime u N) {c : ℤ} (hc : c ≡ (N : ℤ) [ZMOD 2])
    (q τ : ℤ) : zcCorr N u u c q q τ = if (N : ℤ) ∣ τ then (N : ℂ) else 0 := by
  have hlt : u - 1 < N := by omega
  have hcop' : Nat.Coprime ((u - 1 : ℕ) + 1) N := by
    rwa [Nat.sub_add_cancel hu₁]
  have hcop_mod : Nat.Coprime (((u - 1) % N : ℕ) + 1) N := by
    simpa [Nat.mod_eq_of_lt hlt] using hcop'
  rw [Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hu₁] at hcop_mod
  exact zcAutoCorr_eq_ite N hN u (by simpa using hcop_mod) hc q τ

/-- Cross-correlation between two Zadoff--Chu sequences of roots `u, v` with `gcd(|u - v|, N) = 1`
factors as `conj (x_v[tau])` times the sum of a Zadoff--Chu sequence of root `u - v`. -/
theorem zcCrossCorr_eq_mul_sum (N : ℕ) (hN : N ≠ 0) (u v : ℤ)
    (huv : Nat.Coprime (u - v).natAbs N) {c : ℤ} (hc : c ≡ (N : ℤ) [ZMOD 2])
    (q₁ q₂ τ : ℤ) :
    ∃ q' : ℤ,
      zcCorr N u v c q₁ q₂ τ =
        starRingEnd ℂ (zcSeqFull N v c q₂ τ) *
          ∑ n ∈ Finset.range N, zcSeqFull N (u - v) c q' n := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  set w : ℤ := u - v
  set rhs : ℤ := u * q₁ - v * τ - v * q₂
  set ζ : ℤ := Int.gcdA w N
  set q' : ℤ := ζ * rhs
  set m : ℤ := Int.gcdB w N * rhs
  have hbez : (1 : ℤ) = w * ζ + (N : ℤ) * Int.gcdB w N := by
    have hg := Int.gcd_eq_gcd_ab w N
    have hgcd1 : Int.gcd w N = 1 := huv
    rw [hgcd1] at hg
    simpa [ζ] using hg
  have hrhs : rhs = w * q' + (N : ℤ) * m := by
    calc
      rhs = (1 : ℤ) * rhs := (one_mul rhs).symm
      _ = (w * ζ + (N : ℤ) * Int.gcdB w N) * rhs := by rw [hbez]
      _ = w * (ζ * rhs) + (N : ℤ) * (Int.gcdB w N * rhs) := by ring
  refine ⟨q', ?_⟩
  rw [← sum_range_periodic_add N (periodic_zcSeqFull N hN (u - v) hc q') 0]
  simp only [add_zero]
  rw [zcCorr_def, conj_zcSeqFull, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [zcSeqFull_def, conj_zcSeqFull, zcSeqFull_def, ← Complex.exp_add, ← Complex.exp_add]
  have hpoly :
      -u * (n * (n + c + 2 * q₁)) + v * ((n + τ) * (n + τ + c + 2 * q₂)) =
        v * (τ * (τ + c + 2 * q₂)) - w * (n * (n + c + 2 * q')) -
          2 * (N : ℤ) * (m * n) := by
    have h1 :
        -u * (n * (n + c + 2 * q₁)) + v * ((n + τ) * (n + τ + c + 2 * q₂)) =
          v * (τ * (τ + c + 2 * q₂)) - w * (n * (n + c)) - 2 * rhs * n := by
      dsimp [w, rhs]
      ring
    rw [h1, hrhs]
    ring
  have hpolyC :
      -(u : ℂ) * (n * (n + c + 2 * q₁)) + v * ((n + τ) * (n + τ + c + 2 * q₂)) =
        v * (τ * (τ + c + 2 * q₂)) - w * (n * (n + c + 2 * q')) -
          2 * (N : ℂ) * (m * n) := by
    exact_mod_cast hpoly
  have hexp :
      -Complex.I * Real.pi * u * (n * (n + c + 2 * q₁)) / N +
          Complex.I * Real.pi * v * ((n + τ) * (n + τ + c + 2 * q₂)) / N =
        Complex.I * Real.pi * v * (τ * (τ + c + 2 * q₂)) / N +
          -Complex.I * Real.pi * w * (n * (n + c + 2 * q')) / N +
          ((-m * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hbase :
        -Complex.I * Real.pi * u * (n * (n + c + 2 * q₁)) / N +
            Complex.I * Real.pi * v * ((n + τ) * (n + τ + c + 2 * q₂)) / N =
          Complex.I * Real.pi *
              (-(u : ℂ) * (n * (n + c + 2 * q₁)) + v * ((n + τ) * (n + τ + c + 2 * q₂))) /
            N := by
      ring
    rw [hbase, hpolyC]
    push_cast
    field_simp [hN']
    ring
  push_cast
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  dsimp [w]
  push_cast
  rfl

/-- The squared norm of the full-period sum of a Zadoff--Chu sequence with root `w` coprime to
`N` and `c ≡ N [ZMOD 2]` equals `N`. -/
theorem norm_sq_sum_zcSeqFull (N : ℕ) (hN : N ≠ 0) (w : ℤ) (hw : Nat.Coprime w.natAbs N)
    {c : ℤ} (hc : c ≡ (N : ℤ) [ZMOD 2]) (q : ℤ) :
    ‖∑ n ∈ Finset.range N, zcSeqFull N w c q n‖ ^ 2 = (N : ℝ) := by
  have hper_conj :
      Function.Periodic (fun k : ℤ => starRingEnd ℂ (zcSeqFull N w c q k)) N := by
    intro k
    dsimp only
    rw [periodic_zcSeqFull N hN w hc q k]
  have hsqC :
      ((‖∑ n ∈ Finset.range N, zcSeqFull N w c q n‖ ^ 2 : ℝ) : ℂ) = (N : ℂ) := by
    calc
      ((‖∑ n ∈ Finset.range N, zcSeqFull N w c q n‖ ^ 2 : ℝ) : ℂ)
          = (∑ n ∈ Finset.range N, zcSeqFull N w c q n) *
              starRingEnd ℂ (∑ k ∈ Finset.range N, zcSeqFull N w c q k) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
            zcSeqFull N w c q n * starRingEnd ℂ (zcSeqFull N w c q k) := by
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun n _ => Finset.mul_sum _ _ _
      _ = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
            zcSeqFull N w c q n * starRingEnd ℂ (zcSeqFull N w c q (k + n)) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            congr 1
            exact (sum_range_periodic_add N hper_conj n).symm
      _ = ∑ k ∈ Finset.range N, zcCorr N w w c q q k := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [zcCorr_def]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [add_comm (k : ℤ) (n : ℤ)]
      _ = ∑ k ∈ Finset.range N, if (N : ℤ) ∣ (k : ℤ) then (N : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun k _ => zcAutoCorr_eq_ite N hN w hw hc q k
      _ = (N : ℂ) := by
            have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr (Nat.pos_of_ne_zero hN)
            rw [Finset.sum_eq_single 0]
            · simp
            · intro k hk hkne
              have hklt : k < N := Finset.mem_range.mp hk
              have hndvd : ¬ (N : ℤ) ∣ (k : ℤ) := by
                intro hdvd
                have hdvdN : N ∣ k := Int.ofNat_dvd.mp hdvd
                have hle : N ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hkne) hdvdN
                omega
              simp [hndvd]
            · intro hmem
              exact False.elim (hmem h0)
  exact Complex.ofReal_injective (by simpa using hsqC)

/-- The norm of the full-period sum of a Zadoff--Chu sequence with root `w` coprime to `N` and
`c ≡ N [ZMOD 2]` equals `√N`. -/
theorem norm_sum_zcSeqFull (N : ℕ) (hN : N ≠ 0) (w : ℤ) (hw : Nat.Coprime w.natAbs N)
    {c : ℤ} (hc : c ≡ (N : ℤ) [ZMOD 2]) (q : ℤ) :
    ‖∑ n ∈ Finset.range N, zcSeqFull N w c q n‖ = Real.sqrt N := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_sum_zcSeqFull N hN w hw hc q]

/-- Constant-magnitude periodic cross-correlation: when `gcd(|u - v|, N) = 1` and
`c ≡ N [ZMOD 2]`, the magnitude of `zcCorr N u v c q₁ q₂ τ` equals `√N` for every lag `τ`. -/
theorem norm_zcCrossCorr (N : ℕ) (hN : N ≠ 0) (u v : ℤ) (huv : Nat.Coprime (u - v).natAbs N)
    {c : ℤ} (hc : c ≡ (N : ℤ) [ZMOD 2]) (q₁ q₂ τ : ℤ) :
    ‖zcCorr N u v c q₁ q₂ τ‖ = Real.sqrt N := by
  obtain ⟨q', hq'⟩ := zcCrossCorr_eq_mul_sum N hN u v huv hc q₁ q₂ τ
  rw [hq', norm_mul, Complex.norm_conj, norm_zcSeqFull, one_mul]
  exact norm_sum_zcSeqFull N hN (u - v) huv hc q'

/-- Constant-magnitude periodic cross-correlation for natural root indices `1 ≤ u, v ≤ N - 1`
with `gcd(|u - v|, N) = 1`. -/
theorem norm_zcCrossCorr_of_mem_Icc (N : ℕ) (hN : N ≠ 0) (u v : ℕ) (hu₁ : 1 ≤ u)
    (hu₂ : u ≤ N - 1) (hv₁ : 1 ≤ v) (hv₂ : v ≤ N - 1)
    (huv : Nat.Coprime ((u : ℤ) - v).natAbs N) {c : ℤ} (hc : c ≡ (N : ℤ) [ZMOD 2])
    (q₁ q₂ τ : ℤ) : ‖zcCorr N u v c q₁ q₂ τ‖ = Real.sqrt N := by
  have hult : u - 1 < N := by omega
  have hvlt : v - 1 < N := by omega
  have huv' : Nat.Coprime (((u - 1 : ℕ) : ℤ) - ((v - 1 : ℕ) : ℤ)).natAbs N := by
    rwa [Int.ofNat_sub hu₁, Int.ofNat_sub hv₁, sub_sub_sub_cancel_right]
  have huv_mod :
      Nat.Coprime ((((u - 1) % N : ℕ) : ℤ) - (((v - 1) % N : ℕ) : ℤ)).natAbs N := by
    simpa [Nat.mod_eq_of_lt hult, Nat.mod_eq_of_lt hvlt] using huv'
  rw [Nat.mod_eq_of_lt hult, Nat.mod_eq_of_lt hvlt,
    Int.ofNat_sub hu₁, Int.ofNat_sub hv₁, sub_sub_sub_cancel_right] at huv_mod
  exact norm_zcCrossCorr N hN u v huv_mod hc q₁ q₂ τ

/-- Changing the phase offset `q` of a general Zadoff--Chu sequence is equivalent to shifting the
index by `q` and multiplying by a constant unimodular phase factor. -/
theorem zcSeqFull_eq_shift_mul (N : ℕ) (u c q n : ℤ) :
    zcSeqFull N u c q n =
      zcSeqFull N u c 0 (n + q) * Complex.exp (Complex.I * Real.pi * u * (q * (q + c)) / N) := by
  rw [zcSeqFull_def, zcSeqFull_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end Papers.arxiv_2311_01035

end
