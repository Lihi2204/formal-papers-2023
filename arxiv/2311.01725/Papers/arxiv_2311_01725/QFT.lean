module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingsheng Ying, Zhicheng Zhang, "Quantum
   Recursive Programming with Quantum Case Statements", arXiv:2311.01725,
   https://arxiv.org/abs/2311.01725. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01725.QuantumArrays
public import Papers.arxiv_2311_01725.ControlledUnitary

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursive Quantum Fourier Transform (Section 5.3.2, Table 4, Example 5.2)

This module formalizes Section 5.3.2 of Ying and Zhang,
*Quantum Recursive Programming with Quantum Case Statements* (`arXiv:2311.01725`):

* **Quantum Fourier Transform `qftUnitary n : Gate n` (Equation (11))**:
  defined on `n`-qubit basis states via the big-endian bijection
  `qftBitEquiv n : (Fin n → Bool) ≃ Fin (2 ^ n)` and proved unitary via finite geometric series.
* **Equation (12)**: binary-fraction tensor factorization of `QFT(n) |j₁…jₙ⟩`
  (`qftUnitary_eq_binaryFrac_prod`, `qftUnitary_ket_eq_tensorProduct`).
* **Table 4 circuit decomposition**: single-qubit phase gates `phaseR l`, `swapGate`,
  `rotateUnitary`, `qftBodyUnitary`, `reverseUnitary`, recursive decompositions
  (`qftBodyUnitary_step`, `rotateUnitary_step`, `reverseUnitary_step`), and exact product
  identity `reverseUnitary * qftBodyUnitary = qftSectionUnitary`.

The recursive `RQC⁺⁺` program, verified counterexamples to literal Example 5.2, and repaired
operational correctness proof live in `QFTProgram.lean`.

## Main definitions

* `Papers.arxiv_2311_01725.qftBitEquiv`, `qftUnitary`, `qftSectionUnitary`: `n`-qubit QFT
  on `Fin n → Bool` and integer qubit sections `q[m:n]`.
* `Papers.arxiv_2311_01725.binaryFrac`, `phaseR`, `swapGate`, `rotateUnitary`,
  `qftBodyUnitary`, `reverseUnitary`: Table 4 building blocks.

## Main results

* `Papers.arxiv_2311_01725.qftUnitary_eq_binaryFrac_prod`, `qftUnitary_ket_eq_tensorProduct`:
  Equation (12) binary-fraction product formula.
* `Papers.arxiv_2311_01725.reverseUnitary_mul_qftBodyUnitary`, `qftBodyUnitary_step`,
  `rotateUnitary_step`, `reverseUnitary_step`: Table 4 recursive identities.
-/

public section

namespace Papers.arxiv_2311_01725

open scoped BigOperators Matrix Real
open Cslib.Quantum

private lemma qft_ite_true_of {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)

private lemma qft_ite_false_of {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬P) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)

private lemma star_exp_real_mul_I (r : ℝ) :
    star (Complex.exp ((r : ℂ) * Complex.I)) = Complex.exp ((-(r : ℂ)) * Complex.I) := by
  change starRingEnd ℂ (Complex.exp ((r : ℂ) * Complex.I)) = _
  rw [← Complex.exp_conj]
  simp

private lemma exp_real_mul_I_mul_star (r : ℝ) :
    Complex.exp ((r : ℂ) * Complex.I) * star (Complex.exp ((r : ℂ) * Complex.I)) = 1 := by
  rw [star_exp_real_mul_I, ← Complex.exp_add]
  have h : (r : ℂ) * Complex.I + -(r : ℂ) * Complex.I = 0 := by ring
  rw [h, Complex.exp_zero]

/-! ### Bit-Vector Encoding and `n`-Qubit Quantum Fourier Transform (Equation (11)) -/

/-- `bitsToNat` equals the big-endian weighted sum `∑_{l=0}^{n-1} b_l 2^{n-1-l}`. -/
theorem bitsToNat_eq_sum :
    ∀ {n : ℕ} (b : Fin n → Bool),
      bitsToNat b = ∑ l : Fin n, if b l then 2 ^ (n - 1 - l.1) else 0
  | 0, _ => by simp [bitsToNat_zero]
  | n + 1, b => by
      rw [bitsToNat_succ, Fin.sum_univ_succ, bitsToNat_eq_sum (fun j : Fin n ↦ b j.succ)]
      simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, Fin.val_succ]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hi : n - 1 - j.1 = n - (j.1 + 1) := by omega
      rw [hi]

/-- Right inverse of `natToBits`: for `m < 2 ^ n`, `bitsToNat (natToBits n m) = m`. -/
theorem bitsToNat_natToBits : ∀ (n m : ℕ), m < 2 ^ n → bitsToNat (natToBits n m) = m
  | 0, m, hm => by rw [bitsToNat_zero]; omega
  | n + 1, m, hm => by
      rw [bitsToNat_succ]
      have h0 : natToBits (n + 1) m 0 = Nat.testBit m n := by simp [natToBits_apply]
      have htail : (fun j : Fin n ↦ natToBits (n + 1) m j.succ) = natToBits n (m % 2 ^ n) := by
        funext j
        simp only [natToBits_apply, Fin.val_succ]
        have hi : n + 1 - 1 - (j.1 + 1) = n - 1 - j.1 := by omega
        rw [hi, Nat.testBit_mod_two_pow]
        have hlt : n - 1 - j.1 < n := by omega
        simp [hlt]
      rw [h0, htail, bitsToNat_natToBits n (m % 2 ^ n) (Nat.mod_lt m (Nat.two_pow_pos n))]
      have hdiv : m / 2 ^ n < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)]
        simpa [pow_succ, Nat.mul_comm] using hm
      have htb : Nat.testBit m n = decide (2 ^ n ≤ m) := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1 _, Nat.and_one_is_mod]
        by_cases hle : 2 ^ n ≤ m
        · have hd1 : m / 2 ^ n = 1 := by
            have hge : 1 ≤ m / 2 ^ n := (Nat.le_div_iff_mul_le (Nat.two_pow_pos n)).mpr (by omega)
            omega
          simp [hd1, hle]
        · have hd0 : m / 2 ^ n = 0 := Nat.div_eq_of_lt (by omega)
          simp [hd0, hle]
      rw [htb]
      by_cases hle : 2 ^ n ≤ m
      · have hmod : m % 2 ^ n = m - 2 ^ n := by
          have hdm := Nat.div_add_mod m (2 ^ n)
          have hd1 : m / 2 ^ n = 1 := by
            have hge : 1 ≤ m / 2 ^ n := (Nat.le_div_iff_mul_le (Nat.two_pow_pos n)).mpr (by omega)
            omega
          rw [hd1, mul_one] at hdm
          omega
        simp [hle, hmod]
      · have hmod : m % 2 ^ n = m := Nat.mod_eq_of_lt (by omega)
        simp [hle, hmod]

/-- Big-endian bijection between `n`-qubit basis bit-strings and `Fin (2 ^ n)`. -/
def qftBitEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun b := ⟨bitsToNat b, bitsToNat_lt b⟩
  invFun z := natToBits n z.1
  left_inv b := natToBits_bitsToNat b
  right_inv z := Fin.ext (bitsToNat_natToBits n z.1 z.2)

private noncomputable def qftMatrix (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun y x ↦
    Complex.exp (2 * Real.pi * Complex.I * (bitsToNat y : ℂ) * (bitsToNat x : ℂ) /
      ((2 ^ n : ℕ) : ℂ)) / Real.sqrt (2 ^ n : ℕ)

/-- The `n`-qubit Quantum Fourier Transform gate `QFT(n) : Gate n` (Section 5.3.2, Equation
(11)): `⟨y | QFT(n) | x⟩ = (1 / √(2^n)) e^{2πi · y · x / 2^n}`. -/
noncomputable def qftUnitary (n : ℕ) : Gate n := by
  let N : ℕ := 2 ^ n
  refine ⟨qftMatrix n, ?_⟩
  change qftMatrix n ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ z, qftMatrix n y z * star (qftMatrix n x z)) = if y = x then 1 else 0
  have hNpos : (0 : ℕ) < N := Nat.two_pow_pos n
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNpos)
  let d : ℤ := (bitsToNat y : ℤ) - (bitsToNat x : ℤ)
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ))
  have hsqrt_mul : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) = (N : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N), Complex.ofReal_natCast]
  have hterm : ∀ z : Fin n → Bool,
      qftMatrix n y z * star (qftMatrix n x z) = (N : ℂ)⁻¹ * ω ^ bitsToNat z := by
    intro z
    dsimp only [qftMatrix, ω]
    have hstar_x :
        star (Complex.exp (2 * Real.pi * Complex.I * (bitsToNat x : ℂ) * (bitsToNat z : ℂ) /
            (N : ℂ)) / ((Real.sqrt N : ℝ) : ℂ)) =
          Complex.exp (-(2 * Real.pi * Complex.I * (bitsToNat x : ℂ) * (bitsToNat z : ℂ) /
            (N : ℂ))) / ((Real.sqrt N : ℝ) : ℂ) := by
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
      congr 1
      have harg : 2 * Real.pi * Complex.I * (bitsToNat x : ℂ) * (bitsToNat z : ℂ) / (N : ℂ) =
          (((2 * Real.pi * (bitsToNat x : ℝ) * (bitsToNat z : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
            Complex.I := by push_cast; ring
      rw [harg, ← Complex.star_def, star_exp_real_mul_I]
      congr 1; push_cast; ring
    change Complex.exp (2 * Real.pi * Complex.I * (bitsToNat y : ℂ) * (bitsToNat z : ℂ) /
        (N : ℂ)) / ((Real.sqrt N : ℝ) : ℂ) *
      star (Complex.exp (2 * Real.pi * Complex.I * (bitsToNat x : ℂ) * (bitsToNat z : ℂ) /
        (N : ℂ)) / ((Real.sqrt N : ℝ) : ℂ)) = _
    rw [hstar_x, div_mul_div_comm, hsqrt_mul, ← Complex.exp_add, ← Complex.exp_nat_mul,
      div_eq_inv_mul]
    congr 2
    simp only [d, Int.cast_sub, Int.cast_natCast]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hreindex : (∑ z : Fin n → Bool, ω ^ bitsToNat z) = ∑ k ∈ Finset.range N, ω ^ k := by
    have h1 : (∑ z : Fin n → Bool, ω ^ bitsToNat z) = ∑ k : Fin N, ω ^ k.1 :=
      Fintype.sum_equiv (qftBitEquiv n) _ _ fun _ ↦ rfl
    rw [h1, Fin.sum_univ_eq_sum_range]
  rw [hreindex]
  by_cases hyx : y = x
  · subst hyx
    have hω1 : ω = 1 := by simp [ω, d]
    rw [qft_ite_true_of rfl, hω1]
    simp [hNne]
  · rw [qft_ite_false_of hyx]
    have hne_nat : bitsToNat y ≠ bitsToNat x := fun h ↦
      hyx (by simpa [natToBits_bitsToNat] using congr_arg (natToBits n) h)
    have hd_ne : d ≠ 0 := by dsimp [d]; omega
    have hy_lt : bitsToNat y < N := bitsToNat_lt y
    have hx_lt : bitsToNat x < N := bitsToNat_lt x
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
      have hmul : (2 * Real.pi * Complex.I) * ((d : ℂ) / (N : ℂ)) =
          (2 * Real.pi * Complex.I) * (k : ℂ) := by
        calc (2 * Real.pi * Complex.I) * ((d : ℂ) / (N : ℂ))
            = 2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring
      have hdiv : (d : ℂ) / (N : ℂ) = (k : ℂ) := mul_left_cancel₀ h2pi hmul
      have hd_eq_c : (d : ℂ) = ((k * (N : ℤ) : ℤ) : ℂ) := by
        rw [Int.cast_mul, Int.cast_natCast, ← hdiv, div_mul_cancel₀ _ hNne]
      have hd_eq : d = k * (N : ℤ) := Int.cast_inj.mp hd_eq_c
      have hNge : (1 : ℤ) ≤ (N : ℤ) := by omega
      rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
      · have hle : k * (N : ℤ) ≤ -1 * (N : ℤ) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        dsimp [d] at hd_eq; omega
      · rw [zero_mul] at hd_eq; exact hd_ne hd_eq
      · have hge : 1 * (N : ℤ) ≤ k * (N : ℤ) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        dsimp [d] at hd_eq; omega
    have hω_pow : ω ^ N = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ)) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hNne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hsum_zero : (∑ k ∈ Finset.range N, ω ^ k) = 0 := by
      have hg := geom_sum_mul ω N
      rw [hω_pow, sub_self] at hg
      exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hω_ne)
    rw [hsum_zero, mul_zero]

/-- Matrix entry evaluation of `qftUnitary n` (Equation (11)). -/
theorem qftUnitary_apply (n : ℕ) (y x : Fin n → Bool) :
    (qftUnitary n : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      Complex.exp (2 * Real.pi * Complex.I * (bitsToNat y : ℂ) * (bitsToNat x : ℂ) /
        ((2 ^ n : ℕ) : ℂ)) / Real.sqrt (2 ^ n : ℕ) := by
  rfl

/-! ### Equation (12): Binary-Fraction Tensor Factorization -/

/-- Binary fraction `0.b₁…bₘ = ∑_{l=1}^m b_l 2^{-l}` (Section 5.3.2, line 310). -/
noncomputable def binaryFrac {m : ℕ} (b : Fin m → Bool) : ℝ :=
  ∑ l : Fin m, (if b l then (1 : ℝ) else 0) / (2 : ℝ) ^ (l.1 + 1)

private lemma real_two_pow_mul_div (n a b : ℕ) (ha : a < n) (hb : b < n) :
    ((2 ^ (n - 1 - a) : ℕ) : ℝ) * ((2 ^ (n - 1 - b) : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) =
      if a + b < n - 1 then
        ((2 ^ (n - 2 - a - b) : ℕ) : ℝ)
      else
        (1 : ℝ) / (2 : ℝ) ^ (a + b - (n - 1) + 1) := by
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  by_cases h : a + b < n - 1
  · simp only [h, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_add]
    have hexp : (n - 1 - a) + (n - 1 - b) = (n - 2 - a - b) + n := by omega
    rw [hexp, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero n h2ne)]
  · simp only [h, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_add]
    have hexp : n = ((n - 1 - a) + (n - 1 - b)) + (a + b - (n - 1) + 1) := by omega
    conv_lhs => rhs; rw [hexp, pow_add]
    rw [div_mul_eq_div_div, div_self (pow_ne_zero _ h2ne)]

/-- Equation (12), entrywise form: the `(y, x)` entry of `QFT(n)` factors
as a product of binary-fraction phases `e^{2πi 0.x_{n-l+1}…x_n}` across the `n` output qubits. -/
theorem qftUnitary_eq_binaryFrac_prod (n : ℕ) (y x : Fin n → Bool) :
    (qftUnitary n : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      ((Real.sqrt (2 ^ n : ℕ) : ℝ) : ℂ)⁻¹ *
        ∏ l : Fin n,
          if y l then
            Complex.exp (2 * Real.pi * Complex.I *
              (binaryFrac (fun r : Fin (l.1 + 1) ↦ x ⟨n - 1 - l.1 + r.1, by omega⟩) : ℂ))
          else 1 := by
  rw [qftUnitary_apply, div_eq_inv_mul]
  congr 1
  have hprod :
      (∏ l : Fin n,
          if y l then
            Complex.exp (2 * Real.pi * Complex.I *
              (binaryFrac (fun r : Fin (l.1 + 1) ↦ x ⟨n - 1 - l.1 + r.1, by omega⟩) : ℂ))
          else 1) =
        Complex.exp (∑ l : Fin n,
          if y l then
            2 * Real.pi * Complex.I *
              (binaryFrac (fun r : Fin (l.1 + 1) ↦ x ⟨n - 1 - l.1 + r.1, by omega⟩) : ℂ)
          else 0) := by
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    cases y l <;> simp
  rw [hprod]
  let K : ℕ :=
    ∑ l : Fin n, if y l then
      ∑ s : Fin n, if x s ∧ l.1 + s.1 < n - 1 then 2 ^ (n - 2 - l.1 - s.1) else 0
    else 0
  have hreal_diff :
      ((bitsToNat y : ℝ) * (bitsToNat x : ℝ) / ((2 ^ n : ℕ) : ℝ)) =
        (∑ l : Fin n, if y l then
            binaryFrac (fun r : Fin (l.1 + 1) ↦ x ⟨n - 1 - l.1 + r.1, by omega⟩)
          else 0) + (K : ℝ) := by
    rw [bitsToNat_eq_sum y, bitsToNat_eq_sum x]
    push_cast [K]
    rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    cases hyl : y l
    · simp
    · simp only [↓reduceIte]
      rw [Finset.mul_sum, Finset.sum_div]
      have hterm :
          (∑ s : Fin n,
              (2 : ℝ) ^ (n - 1 - l.1) * (if x s then (2 : ℝ) ^ (n - 1 - s.1) else 0) /
                (2 : ℝ) ^ n) =
          (∑ s : Fin n,
              if x s then
                (if l.1 + s.1 < n - 1 then (2 : ℝ) ^ (n - 2 - l.1 - s.1)
                  else (1 : ℝ) / (2 : ℝ) ^ (l.1 + s.1 - (n - 1) + 1))
              else 0) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        cases hxs : x s
        · simp
        · simp only [↓reduceIte]
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using real_two_pow_mul_div n l.1 s.1 l.2 s.2
      rw [hterm]
      have hsplit :
          (∑ s : Fin n,
              if x s then
                (if l.1 + s.1 < n - 1 then (2 : ℝ) ^ (n - 2 - l.1 - s.1)
                  else (1 : ℝ) / (2 : ℝ) ^ (l.1 + s.1 - (n - 1) + 1))
              else 0) =
          (∑ s : Fin n,
              if x s ∧ ¬ (l.1 + s.1 < n - 1) then
                (1 : ℝ) / (2 : ℝ) ^ (l.1 + s.1 - (n - 1) + 1)
              else 0) +
          (∑ s : Fin n,
              if x s ∧ l.1 + s.1 < n - 1 then (2 : ℝ) ^ (n - 2 - l.1 - s.1) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        cases x s <;> by_cases hlt : l.1 + s.1 < n - 1 <;> simp [hlt]
      rw [hsplit]
      congr 1
      unfold binaryFrac
      have hfilt :
          (∑ s : Fin n,
              if x s ∧ ¬ (l.1 + s.1 < n - 1) then
                (1 : ℝ) / (2 : ℝ) ^ (l.1 + s.1 - (n - 1) + 1)
              else 0) =
          ∑ s ∈ Finset.univ.filter (fun s : Fin n ↦ ¬ (l.1 + s.1 < n - 1)),
            (if x s then (1 : ℝ) else 0) / (2 : ℝ) ^ (l.1 + s.1 - (n - 1) + 1) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        cases x s <;> by_cases hlt : l.1 + s.1 < n - 1 <;> simp [hlt]
      rw [hfilt]
      symm
      refine Finset.sum_nbij'
        (fun r : Fin (l.1 + 1) ↦ (⟨n - 1 - l.1 + r.1, by omega⟩ : Fin n))
        (fun s : Fin n ↦ if h : l.1 + s.1 < n - 1 then ⟨0, Nat.succ_pos _⟩
          else ⟨l.1 + s.1 - (n - 1), by omega⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro r _
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro s _; exact Finset.mem_univ _
      · intro r _
        have hnot : ¬ (l.1 + (n - 1 - l.1 + r.1) < n - 1) := by omega
        simp only [hnot, ↓reduceDIte]
        apply Fin.ext; dsimp; omega
      · intro s hs
        have hnot : ¬ (l.1 + s.1 < n - 1) := (Finset.mem_filter.mp hs).2
        simp only [hnot, ↓reduceDIte]
        apply Fin.ext; dsimp; omega
      · intro r _
        have hexp : l.1 + (n - 1 - l.1 + r.1) - (n - 1) + 1 = r.1 + 1 := by omega
        rw [hexp]
  have hcomplex_diff :
      (2 * Real.pi * Complex.I * (bitsToNat y : ℂ) * (bitsToNat x : ℂ) / ((2 ^ n : ℕ) : ℂ)) =
        (∑ l : Fin n, if y l then
            2 * Real.pi * Complex.I *
              (binaryFrac (fun r : Fin (l.1 + 1) ↦ x ⟨n - 1 - l.1 + r.1, by omega⟩) : ℂ)
          else 0) + (K : ℂ) * (2 * Real.pi * Complex.I) := by
    have hc := congr_arg (fun r : ℝ ↦ (2 * Real.pi * Complex.I) * (r : ℂ)) hreal_diff
    simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_sum] at hc
    rw [mul_add, Finset.mul_sum] at hc
    have h1 : 2 * Real.pi * Complex.I * (bitsToNat y : ℂ) * (bitsToNat x : ℂ) / ((2 ^ n : ℕ) : ℂ) =
        2 * Real.pi * Complex.I * ((bitsToNat y : ℂ) * (bitsToNat x : ℂ) / ((2 ^ n : ℕ) : ℂ)) := by
      ring
    rw [h1, hc]
    congr 1
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      cases y l <;> simp
    · ring
  rw [hcomplex_diff, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Equation (12), tensor-product form:
`QFT(n) |j₁, …, jₙ⟩ = ⨂_{l=1}^n (1/√2)(|0⟩ + e^{2πi 0.j_{n-l+1}…jₙ} |1⟩)`. -/
theorem qftUnitary_ket_eq_tensorProduct (n : ℕ) (j : Fin n → Bool) :
    unitaryEquiv (qftUnitary n) (ket j) =
      tensorProductState (fun l : Fin n ↦
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
          (ket false + Complex.exp (2 * Real.pi * Complex.I *
            (binaryFrac (fun r : Fin (l.1 + 1) ↦ j ⟨n - 1 - l.1 + r.1, by omega⟩) : ℂ)) •
              ket true)) := by
  ext y
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [tensorProductState_apply, qftUnitary_eq_binaryFrac_prod]
  have hsqrt : ((Real.sqrt (2 ^ n : ℕ) : ℝ) : ℂ)⁻¹ =
      ∏ _l : Fin n, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hr : ∀ k : ℕ, (Real.sqrt (2 ^ k : ℕ) : ℝ) = (Real.sqrt 2) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by positivity), ih, pow_succ]
    rw [hr n, Complex.ofReal_pow, inv_pow]
  rw [hsqrt, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  cases hyl : y l <;> simp [ket_apply]

/-! ### Table 4 Building Blocks: `phaseR`, `swapGate`, `rotate`, `qftBody`, `reverse` -/

/-- Single-qubit phase gate `R_l = diag(1, e^{2πi / 2^l})` (Section 5.3.2, line 312). -/
noncomputable def phaseR (l : ℕ) : Gate 1 := by
  let M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
    fun y x ↦ if y = x then
      if x 0 then Complex.exp (2 * Real.pi * Complex.I / ((2 ^ l : ℕ) : ℂ)) else 1
    else 0
  refine ⟨M, ?_⟩
  change M ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ z, M y z * star (M x z)) = if y = x then 1 else 0
  rw [Finset.sum_eq_single y]
  · by_cases hyx : y = x
    · subst hyx
      simp only [M, ↓reduceIte]
      cases hy0 : y 0
      · simp
      · simp only [↓reduceIte]
        have harg : (2 * Real.pi * Complex.I / ((2 ^ l : ℕ) : ℂ)) =
            (((2 * Real.pi / ((2 ^ l : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, exp_real_mul_I_mul_star]
    · simp [M, hyx, Ne.symm hyx]
  · intro z _ hzy
    simp [M, Ne.symm hzy]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Matrix entry evaluation of `phaseR l`. -/
theorem phaseR_apply (l : ℕ) (y x : Fin 1 → Bool) :
    (phaseR l : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y = x then
        if x 0 then Complex.exp (2 * Real.pi * Complex.I / ((2 ^ l : ℕ) : ℂ)) else 1
      else 0 := by
  rfl

/-- Two-qubit `SWAP` gate constructed via `Cslib.Quantum.Gate.ofInvolutive`. -/
noncomputable def swapGate : Gate 2 :=
  Gate.ofInvolutive (fun b i ↦ b (1 - i)) (by
    intro b; funext i; fin_cases i <;> rfl)

/-- Matrix entry evaluation of `swapGate`. -/
theorem swapGate_apply (y x : Fin 2 → Bool) :
    (swapGate : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y 0 = x 1 ∧ y 1 = x 0 then 1 else 0 := by
  unfold swapGate Gate.ofInvolutive
  rw [Gate.ofPerm_apply]
  change (if y = (fun i : Fin 2 ↦ x (1 - i)) then (1 : ℂ) else 0) = _
  have hiff : y = (fun i : Fin 2 ↦ x (1 - i)) ↔ y 0 = x 1 ∧ y 1 = x 0 := by
    constructor
    · intro h; subst h; simp
    · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> simpa using ‹_›
  by_cases h : y 0 = x 1 ∧ y 1 = x 0
  · rw [qft_ite_true_of (hiff.mpr h), qft_ite_true_of h]
  · rw [qft_ite_false_of (mt hiff.mp h), qft_ite_false_of h]

/-- Qubit-section indexing map `Fin ((n - m).toNat + 1) ↪ ℤ` enumerating `q[m], …, q[n]`. -/
@[expose] public def sectionEmb (m n : ℤ) : Fin ((n - m).toNat + 1) ↪ ℤ :=
  ⟨fun i ↦ m + (i.1 : ℤ), fun i j hij ↦ Fin.ext (by dsimp at hij; omega)⟩

/-- `regFinset (sectionEmb m n)` equals `Finset.Icc m n` when `m ≤ n`. -/
theorem regFinset_sectionEmb {m n : ℤ} (hmn : m ≤ n) :
    regFinset (sectionEmb m n) = Finset.Icc m n := by
  ext z
  rw [mem_regFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨i, rfl⟩
    change m ≤ m + (i.1 : ℤ) ∧ m + (i.1 : ℤ) ≤ n
    omega
  · rintro ⟨hmz, hzn⟩
    refine ⟨⟨(z - m).toNat, by omega⟩, ?_⟩
    change m + (((z - m).toNat : ℕ) : ℤ) = z
    omega

/-- `QFT` unitary acting on the integer qubit section `q[m:n] ⊆ X` (`m ≤ n`). -/
noncomputable def qftSectionUnitary (X : Finset ℤ) (m n : ℤ) (hmn : m ≤ n)
    (hsub : Finset.Icc m n ⊆ X) :
    Matrix.unitaryGroup (QConfig intQubitTyOf qubitBasisFam X) ℂ :=
  liftUnitary intQubitTyOf qubitBasisFam X (sectionEmb m n) (fun _ ↦ rfl)
    (by rw [regFinset_sectionEmb hmn]; exact hsub) (qftUnitary ((n - m).toNat + 1))

/-- Matrix entry evaluation of `qftSectionUnitary`. -/
theorem qftSectionUnitary_apply (X : Finset ℤ) (m n : ℤ) (hmn : m ≤ n)
    (hsub : Finset.Icc m n ⊆ X) (y x : QConfig intQubitTyOf qubitBasisFam X) :
    (qftSectionUnitary X m n hmn hsub : Matrix _ _ ℂ) y x =
      if ∀ q : X, q.1 ∉ Finset.Icc m n → y q = x q then
        (qftUnitary ((n - m).toNat + 1) : Matrix _ _ ℂ)
          (fun i : Fin ((n - m).toNat + 1) ↦
            y ⟨m + (i.1 : ℤ), hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩)
          (fun i : Fin ((n - m).toNat + 1) ↦
            x ⟨m + (i.1 : ℤ), hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩)
      else 0 := by
  unfold qftSectionUnitary
  rw [liftUnitary_apply]
  have hiff :
      (splitConfig intQubitTyOf qubitBasisFam X (sectionEmb m n) (fun _ ↦ rfl)
          (by rw [regFinset_sectionEmb hmn]; exact hsub) y).2 =
        (splitConfig intQubitTyOf qubitBasisFam X (sectionEmb m n) (fun _ ↦ rfl)
          (by rw [regFinset_sectionEmb hmn]; exact hsub) x).2 ↔
      ∀ q : X, q.1 ∉ Finset.Icc m n → y q = x q := by
    constructor
    · intro h ⟨q, hq⟩ hnot
      have hmem : q ∈ X \ regFinset (sectionEmb m n) := by
        rw [Finset.mem_sdiff, regFinset_sectionEmb hmn]; exact ⟨hq, hnot⟩
      have := congr_fun h ⟨q, hmem⟩
      simpa [splitConfig_apply_snd] using this
    · intro h
      funext ⟨q, hq⟩
      have hmem := Finset.mem_sdiff.mp hq
      rw [regFinset_sectionEmb hmn] at hmem
      simpa [splitConfig_apply_snd] using h ⟨q, hmem.1⟩ hmem.2
  have hy1 : (splitConfig intQubitTyOf qubitBasisFam X (sectionEmb m n) (fun _ ↦ rfl)
      (by rw [regFinset_sectionEmb hmn]; exact hsub) y).1 =
      fun i ↦ y ⟨m + (i.1 : ℤ), hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ := by
    funext i; rw [splitConfig_apply_fst]; rfl
  have hx1 : (splitConfig intQubitTyOf qubitBasisFam X (sectionEmb m n) (fun _ ↦ rfl)
      (by rw [regFinset_sectionEmb hmn]; exact hsub) x).1 =
      fun i ↦ x ⟨m + (i.1 : ℤ), hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ := by
    funext i; rw [splitConfig_apply_fst]; rfl
  rw [hy1, hx1]
  by_cases h : ∀ q : X, q.1 ∉ Finset.Icc m n → y q = x q
  · rw [qft_ite_true_of (hiff.mpr h), qft_ite_true_of h]
  · rw [qft_ite_false_of (mt hiff.mp h), qft_ite_false_of h]

/-- Qubit-index reversal involution on section `[m, n]`: `z ↦ m + n - z` for `m ≤ z ≤ n`,
and `z ↦ z` outside. -/
def revIdx (m n z : ℤ) : ℤ :=
  if m ≤ z ∧ z ≤ n then m + n - z else z

/-- `revIdx m n` is an involution. -/
theorem revIdx_involutive (m n z : ℤ) : revIdx m n (revIdx m n z) = z := by
  unfold revIdx
  by_cases h : m ≤ z ∧ z ≤ n
  · have h' : m ≤ m + n - z ∧ m + n - z ≤ n := by omega
    simp [h, h']
  · simp [h]

/-- `revIdx m n` preserves membership in `X` whenever `Finset.Icc m n ⊆ X`. -/
theorem revIdx_mem {X : Finset ℤ} {m n : ℤ} (hsub : Finset.Icc m n ⊆ X) {z : ℤ} (hz : z ∈ X) :
    revIdx m n z ∈ X := by
  unfold revIdx
  by_cases h : m ≤ z ∧ z ≤ n
  · simp only [h]
    exact hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · simpa [h] using hz

/-- Configuration-reversing involution on `QConfig X` reversing qubits `q[m:n]`. -/
def revConfig {X : Finset ℤ} (m n : ℤ) (hsub : Finset.Icc m n ⊆ X)
    (x : QConfig intQubitTyOf qubitBasisFam X) : QConfig intQubitTyOf qubitBasisFam X :=
  fun q ↦ x ⟨revIdx m n q.1, revIdx_mem hsub q.2⟩

/-- `revConfig` is an involution. -/
theorem revConfig_involutive {X : Finset ℤ} (m n : ℤ) (hsub : Finset.Icc m n ⊆ X)
    (x : QConfig intQubitTyOf qubitBasisFam X) :
    revConfig m n hsub (revConfig m n hsub x) = x := by
  funext ⟨q, hq⟩
  dsimp [revConfig]
  congr 1; apply Subtype.ext; exact revIdx_involutive m n q

/-- Unitary permutation operator `Reverse[q[m:n]]` reversing the order of qubits `q[m], …, q[n]`
(Table 4 and Example 5.2, lines 319 and 337). -/
noncomputable def reverseUnitary (X : Finset ℤ) (m n : ℤ) (hsub : Finset.Icc m n ⊆ X) :
    Matrix.unitaryGroup (QConfig intQubitTyOf qubitBasisFam X) ℂ := by
  let M : Matrix (QConfig intQubitTyOf qubitBasisFam X)
      (QConfig intQubitTyOf qubitBasisFam X) ℂ :=
    fun y x ↦ if y = revConfig m n hsub x then 1 else 0
  refine ⟨M, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ z, M y z * star (M x z)) = if y = x then 1 else 0
  rw [Finset.sum_eq_single (revConfig m n hsub y)]
  · dsimp only [M]
    rw [revConfig_involutive]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [hyx, Ne.symm hyx]
  · intro z _ hz
    have hne : y ≠ revConfig m n hsub z := by
      intro h; apply hz; rw [h, revConfig_involutive]
    simp [M, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Matrix entry evaluation of `reverseUnitary`. -/
theorem reverseUnitary_apply (X : Finset ℤ) (m n : ℤ) (hsub : Finset.Icc m n ⊆ X)
    (y x : QConfig intQubitTyOf qubitBasisFam X) :
    (reverseUnitary X m n hsub : Matrix _ _ ℂ) y x =
      if y = revConfig m n hsub x then 1 else 0 := by
  rfl

/-- Diagonal rotation unitary implementing `C(R_2)[q[m+1], q[m]]; …; C(R_{n-m+1})[q[n], q[m]]`
on section `q[m:n] ⊆ X`. -/
noncomputable def rotateUnitary (X : Finset ℤ) (m n : ℤ) (hmn : m ≤ n)
    (hsub : Finset.Icc m n ⊆ X) :
    Matrix.unitaryGroup (QConfig intQubitTyOf qubitBasisFam X) ℂ := by
  have hm : m ∈ X := hsub (Finset.mem_Icc.mpr ⟨le_rfl, hmn⟩)
  let phase (x : QConfig intQubitTyOf qubitBasisFam X) : ℂ :=
    ∏ k ∈ (Finset.Ioc m n).attach,
      if x ⟨m, hm⟩ && x ⟨k.1, hsub (Finset.Ioc_subset_Icc_self k.2)⟩ then
        Complex.exp (2 * Real.pi * Complex.I / ((2 ^ ((k.1 - m).toNat + 1) : ℕ) : ℂ))
      else 1
  let M : Matrix (QConfig intQubitTyOf qubitBasisFam X)
      (QConfig intQubitTyOf qubitBasisFam X) ℂ :=
    fun y x ↦ if y = x then phase x else 0
  refine ⟨M, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff]
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ z, M y z * star (M x z)) = if y = x then 1 else 0
  rw [Finset.sum_eq_single y]
  · by_cases hyx : y = x
    · subst hyx
      simp only [M, ↓reduceIte, phase]
      rw [star_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun k _ ↦ ?_
      cases y ⟨m, hm⟩ && y ⟨k.1, hsub (Finset.Ioc_subset_Icc_self k.2)⟩
      · simp
      · simp only [↓reduceIte]
        have harg : (2 * Real.pi * Complex.I / ((2 ^ ((k.1 - m).toNat + 1) : ℕ) : ℂ)) =
            (((2 * Real.pi / ((2 ^ ((k.1 - m).toNat + 1) : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, exp_real_mul_I_mul_star]
    · simp [M, hyx, Ne.symm hyx]
  · intro z _ hzy; simp [M, Ne.symm hzy]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Matrix entry evaluation of `rotateUnitary`. -/
theorem rotateUnitary_apply (X : Finset ℤ) (m n : ℤ) (hmn : m ≤ n)
    (hsub : Finset.Icc m n ⊆ X) (y x : QConfig intQubitTyOf qubitBasisFam X) :
    (rotateUnitary X m n hmn hsub : Matrix _ _ ℂ) y x =
      if y = x then
        ∏ k ∈ (Finset.Ioc m n).attach,
          if x ⟨m, hsub (Finset.mem_Icc.mpr ⟨le_rfl, hmn⟩)⟩ &&
              x ⟨k.1, hsub (Finset.Ioc_subset_Icc_self k.2)⟩ then
            Complex.exp (2 * Real.pi * Complex.I / ((2 ^ ((k.1 - m).toNat + 1) : ℕ) : ℂ))
          else 1
      else 0 := by
  rfl

/-- Unitary of the pre-reversal QFT body `QFTBody(m, n) = Reverse(m, n) * QFT(m, n)`:
matches lines 314–318 of Table 4 prior to the final `Reverse[q[m:n]]`. -/
noncomputable def qftBodyUnitary (X : Finset ℤ) (m n : ℤ) (hmn : m ≤ n)
    (hsub : Finset.Icc m n ⊆ X) :
    Matrix.unitaryGroup (QConfig intQubitTyOf qubitBasisFam X) ℂ :=
  reverseUnitary X m n hsub * qftSectionUnitary X m n hmn hsub

/-- `reverseUnitary` is self-inverse (`Reverse * Reverse = I`). -/
theorem reverseUnitary_mul_self (X : Finset ℤ) (m n : ℤ) (hsub : Finset.Icc m n ⊆ X) :
    reverseUnitary X m n hsub * reverseUnitary X m n hsub = 1 := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, Submonoid.coe_one, Matrix.one_apply]
  simp only [reverseUnitary_apply]
  rw [Finset.sum_eq_single (revConfig m n hsub y)]
  · rw [revConfig_involutive]
    have hiff : revConfig m n hsub y = revConfig m n hsub x ↔ y = x := by
      constructor
      · intro h
        have := congr_arg (revConfig m n hsub) h
        simpa [revConfig_involutive] using this
      · intro h; rw [h]
    by_cases hyx : y = x <;> simp [hiff, hyx]
  · intro z _ hz
    have hne : y ≠ revConfig m n hsub z := by
      intro h; apply hz; rw [h, revConfig_involutive]
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Table 4 top-level identity: `Reverse(m, n) * QFTBody(m, n) = QFT(m, n)`. -/
theorem reverseUnitary_mul_qftBodyUnitary (X : Finset ℤ) (m n : ℤ) (hmn : m ≤ n)
    (hsub : Finset.Icc m n ⊆ X) :
    reverseUnitary X m n hsub * qftBodyUnitary X m n hmn hsub =
      qftSectionUnitary X m n hmn hsub := by
  unfold qftBodyUnitary
  rw [← mul_assoc, reverseUnitary_mul_self, one_mul]

/-- Matrix entry evaluation of `qftBodyUnitary` in binary-fraction product form
(matching Table 4 lines 314–318 directly). -/
theorem qftBodyUnitary_apply (X : Finset ℤ) (m n : ℤ) (hmn : m ≤ n)
    (hsub : Finset.Icc m n ⊆ X) (y x : QConfig intQubitTyOf qubitBasisFam X) :
    (qftBodyUnitary X m n hmn hsub : Matrix _ _ ℂ) y x =
      if ∀ q : X, q.1 ∉ Finset.Icc m n → y q = x q then
        ((Real.sqrt (2 ^ ((n - m).toNat + 1) : ℕ) : ℝ) : ℂ)⁻¹ *
          ∏ l : Fin ((n - m).toNat + 1),
            if y ⟨m + (l.1 : ℤ), hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ then
              Complex.exp (2 * Real.pi * Complex.I *
                (binaryFrac (fun r : Fin ((n - m).toNat + 1 - l.1) ↦
                  x ⟨m + (l.1 : ℤ) + (r.1 : ℤ),
                    hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩) : ℂ))
            else 1
      else 0 := by
  unfold qftBodyUnitary
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  simp only [reverseUnitary_apply]
  rw [Finset.sum_eq_single (revConfig m n hsub y)]
  · rw [revConfig_involutive, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), one_mul,
      qftSectionUnitary_apply]
    have hout_iff :
        (∀ q : X, q.1 ∉ Finset.Icc m n → revConfig m n hsub y q = x q) ↔
          ∀ q : X, q.1 ∉ Finset.Icc m n → y q = x q := by
      refine forall₂_congr fun q hnot ↦ ?_
      have hrev : revIdx m n q.1 = q.1 := by
        unfold revIdx; rw [Finset.mem_Icc] at hnot; simp [hnot]
      have hqeq : (⟨revIdx m n q.1, revIdx_mem hsub q.2⟩ : X) = q := Subtype.ext hrev
      change y ⟨revIdx m n q.1, revIdx_mem hsub q.2⟩ = x q ↔ y q = x q
      rw [hqeq]
    by_cases hout : ∀ q : X, q.1 ∉ Finset.Icc m n → y q = x q
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h (hout_iff.mpr hout)).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hout).elim), qftUnitary_eq_binaryFrac_prod]
      congr 1
      let L := (n - m).toNat + 1
      let revFin : Fin L ≃ Fin L :=
        { toFun := fun l ↦ ⟨L - 1 - l.1, by omega⟩
          invFun := fun l ↦ ⟨L - 1 - l.1, by omega⟩
          left_inv := fun l ↦ Fin.ext (by dsimp; omega)
          right_inv := fun l ↦ Fin.ext (by dsimp; omega) }
      rw [← revFin.prod_comp]
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      have hyl :
          revConfig m n hsub y
            ⟨m + ((revFin l).1 : ℤ), hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ =
          y ⟨m + (l.1 : ℤ), hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ := by
        dsimp only [revConfig]
        apply congr_arg y
        apply Subtype.ext
        dsimp [revFin, revIdx, L]
        have hcond : m ≤ m + ((n - m).toNat - l.1 : ℕ) ∧ m + ((n - m).toNat - l.1 : ℕ) ≤ n := by
          omega
        rw [qft_ite_true_of hcond]
        omega
      rw [hyl]
      cases y ⟨m + (l.1 : ℤ), hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
      · simp
      · simp only [↓reduceIte]
        congr 3
        have hlen : (revFin l).1 + 1 = L - l.1 := by dsimp [revFin, L]; omega
        unfold binaryFrac
        refine Finset.sum_nbij'
          (fun r : Fin ((revFin l).1 + 1) ↦ (⟨r.1, by omega⟩ : Fin (L - l.1)))
          (fun r : Fin (L - l.1) ↦ (⟨r.1, by omega⟩ : Fin ((revFin l).1 + 1)))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) ?_
        intro r _
        dsimp only
        have hxeq :
            x ⟨m + (((L - 1 - (revFin l).1 + r.1 : ℕ) : ℤ)),
                hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ =
              x ⟨m + (l.1 : ℤ) + (r.1 : ℤ), hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ :=
          congr_arg x (Subtype.ext (by dsimp [revFin, L]; omega))
        congr 1
        exact if_congr (by rw [hxeq]) rfl rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hout (hout_iff.mp h)).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hout h).elim)]
  · intro z _ hz
    have hne : y ≠ revConfig m n hsub z := by
      intro h; apply hz; rw [h, revConfig_involutive]
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Base case (`m = n`): `qftBodyUnitary X n n` is `H[q[n]]`. -/
theorem qftBodyUnitary_base (X : Finset ℤ) (n : ℤ) (hsub : Finset.Icc n n ⊆ X) :
    qftBodyUnitary X n n le_rfl hsub =
      liftUnitary intQubitTyOf qubitBasisFam X (intReg1 n) (fun _ ↦ rfl)
        (regFinset_intReg1_subset (hsub (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩))) Gate.hadamard := by
  have hn : n ∈ X := hsub (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
  apply Subtype.ext
  ext y x
  rw [qftBodyUnitary_apply, liftUnitary_intReg1_apply, Gate.hadamard_apply]
  have hout_iff : (∀ q : X, q.1 ∉ Finset.Icc n n → y q = x q) ↔
      (∀ q : X, q.1 ≠ n → y q = x q) := by
    refine forall_congr' fun q ↦ ?_
    simp [le_antisymm_iff]
  by_cases hout : ∀ q : X, q.1 ≠ n → y q = x q
  · rw [qft_ite_true_of (hout_iff.mpr hout), qft_ite_true_of hout]
    have hsqrt2 : ((Real.sqrt (2 ^ ((n - n).toNat + 1) : ℕ) : ℝ) : ℂ)⁻¹ =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      simp
    rw [hsqrt2]
    have hprod1 :
        (∏ l : Fin ((n - n).toNat + 1),
          if y ⟨n + (l.1 : ℤ), hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ then
            Complex.exp (2 * Real.pi * Complex.I *
              (binaryFrac (fun r : Fin ((n - n).toNat + 1 - l.1) ↦
                x ⟨n + (l.1 : ℤ) + (r.1 : ℤ),
                  hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩) : ℂ))
          else 1) =
        if y ⟨n, hn⟩ then
          if x ⟨n, hn⟩ then (-1 : ℂ) else 1
        else 1 := by
      rw [Finset.prod_eq_single (⟨0, by omega⟩ : Fin ((n - n).toNat + 1))]
      · have hy0 : y ⟨n + ((⟨0, by omega⟩ : Fin ((n - n).toNat + 1)).1 : ℤ),
            hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ = y ⟨n, hn⟩ :=
          congr_arg y (Subtype.ext (by simp))
        rw [hy0]
        cases y ⟨n, hn⟩
        · rfl
        · simp only [↓reduceIte]
          have hbf : binaryFrac (fun r : Fin ((n - n).toNat + 1 - 0) ↦
              x ⟨n + (0 : ℕ) + (r.1 : ℤ),
                hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩) =
              if x ⟨n, hn⟩ then (1 / 2 : ℝ) else 0 := by
            unfold binaryFrac
            rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin ((n - n).toNat + 1 - 0))]
            · have hx0 : x ⟨n + (0 : ℕ) + (0 : ℕ),
                  hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ = x ⟨n, hn⟩ :=
                congr_arg x (Subtype.ext (by simp))
              dsimp only
              simp only [hx0]
              cases x ⟨n, hn⟩ <;> norm_num
            · intro r _ hr
              exfalso; apply hr; apply Fin.ext; have := r.2; simp at this; omega
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hbf]
          cases x ⟨n, hn⟩
          · simp
          · simp only [↓reduceIte]
            have h : 2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
              push_cast; ring
            rw [h, Complex.exp_pi_mul_I]
      · intro l _ hl
        exfalso; apply hl; apply Fin.ext; have := l.2; simp at this; omega
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hprod1]
    cases y ⟨n, hn⟩ <;> cases x ⟨n, hn⟩ <;> simp [mul_comm]
  · rw [qft_ite_false_of (mt hout_iff.mp hout), qft_ite_false_of hout]

/-- Recursive step (`m < n`) for `qftBodyUnitary` (Table 4):
`QFTBody(m, n) = QFTBody(m + 1, n) * Rotate(m, n) * H[q[m]]`. -/
theorem qftBodyUnitary_step (X : Finset ℤ) (m n : ℤ) (hmn : m < n)
    (hsub : Finset.Icc m n ⊆ X) :
    have hsub1 : Finset.Icc (m + 1) n ⊆ X :=
      Finset.Subset.trans (Finset.Icc_subset_Icc_left (by omega)) hsub
    qftBodyUnitary X m n (le_of_lt hmn) hsub =
      qftBodyUnitary X (m + 1) n (by omega) hsub1 *
        (rotateUnitary X m n (le_of_lt hmn) hsub *
          liftUnitary intQubitTyOf qubitBasisFam X (intReg1 m) (fun _ ↦ rfl)
            (regFinset_intReg1_subset (hsub (Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hmn⟩)))
            Gate.hadamard) := by
  intro hsub1
  have hm : m ∈ X := hsub (Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hmn⟩)
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, rotateUnitary_apply, liftUnitary_intReg1_apply, Gate.hadamard_apply]
  let z₀ : QConfig intQubitTyOf qubitBasisFam X := Function.update x ⟨m, hm⟩ (y ⟨m, hm⟩)
  have hinner : ∀ w : QConfig intQubitTyOf qubitBasisFam X,
      (∑ u : QConfig intQubitTyOf qubitBasisFam X,
        (if w = u then
            ∏ k ∈ (Finset.Ioc m n).attach,
              if u ⟨m, hm⟩ && u ⟨k.1, hsub (Finset.Ioc_subset_Icc_self k.2)⟩ then
                Complex.exp (2 * Real.pi * Complex.I / ((2 ^ ((k.1 - m).toNat + 1) : ℕ) : ℂ))
              else 1
          else 0) *
        (if ∀ q : X, q.1 ≠ m → u q = x q then
            (if u ⟨m, hm⟩ && x ⟨m, hm⟩ then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
          else 0)) =
      if ∀ q : X, q.1 ≠ m → w q = x q then
        (∏ k ∈ (Finset.Ioc m n).attach,
            if w ⟨m, hm⟩ && w ⟨k.1, hsub (Finset.Ioc_subset_Icc_self k.2)⟩ then
              Complex.exp (2 * Real.pi * Complex.I / ((2 ^ ((k.1 - m).toNat + 1) : ℕ) : ℂ))
            else 1) *
          ((if w ⟨m, hm⟩ && x ⟨m, hm⟩ then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
      else 0 := by
    intro w
    rw [Finset.sum_eq_single w]
    · by_cases hw : ∀ q : X, q.1 ≠ m → w q = x q
      · rw [qft_ite_true_of rfl, qft_ite_true_of hw, qft_ite_true_of hw]
      · rw [qft_ite_true_of rfl, qft_ite_false_of hw, qft_ite_false_of hw, mul_zero]
    · intro u _ huw; simp [Ne.symm huw]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsum_rew :
      (∑ w : QConfig intQubitTyOf qubitBasisFam X,
        (qftBodyUnitary X (m + 1) n (by omega) hsub1 : Matrix _ _ ℂ) y w *
          ∑ u : QConfig intQubitTyOf qubitBasisFam X,
            (if w = u then
                ∏ k ∈ (Finset.Ioc m n).attach,
                  if u ⟨m, hm⟩ && u ⟨k.1, hsub (Finset.Ioc_subset_Icc_self k.2)⟩ then
                    Complex.exp (2 * Real.pi * Complex.I / ((2 ^ ((k.1 - m).toNat + 1) : ℕ) : ℂ))
                  else 1
              else 0) *
            (if ∀ q : X, q.1 ≠ m → u q = x q then
                (if u ⟨m, hm⟩ && x ⟨m, hm⟩ then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
              else 0)) =
      ∑ w : QConfig intQubitTyOf qubitBasisFam X,
        (qftBodyUnitary X (m + 1) n (by omega) hsub1 : Matrix _ _ ℂ) y w *
          if ∀ q : X, q.1 ≠ m → w q = x q then
            (∏ k ∈ (Finset.Ioc m n).attach,
                if w ⟨m, hm⟩ && w ⟨k.1, hsub (Finset.Ioc_subset_Icc_self k.2)⟩ then
                  Complex.exp (2 * Real.pi * Complex.I / ((2 ^ ((k.1 - m).toNat + 1) : ℕ) : ℂ))
                else 1) *
              ((if w ⟨m, hm⟩ && x ⟨m, hm⟩ then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
          else 0 := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hinner w]
  rw [hsum_rew]
  rw [Finset.sum_eq_single z₀]
  · have hz₀_rest : ∀ q : X, q.1 ≠ m → z₀ q = x q := by
      intro q hqm
      have hne : q ≠ ⟨m, hm⟩ := fun h ↦ hqm (congr_arg Subtype.val h)
      simp [z₀, hne]
    have hz₀_m : z₀ ⟨m, hm⟩ = y ⟨m, hm⟩ := by simp [z₀]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hz₀_rest).elim), qftBodyUnitary_apply,
      qftBodyUnitary_apply]
    have hout_iff :
        (∀ q : X, q.1 ∉ Finset.Icc (m + 1) n → y q = z₀ q) ↔
          ∀ q : X, q.1 ∉ Finset.Icc m n → y q = x q := by
      constructor
      · intro h q hnot
        have hqm : q.1 ≠ m := fun hc ↦ hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hnot1 : q.1 ∉ Finset.Icc (m + 1) n := fun hc ↦
          hnot (Finset.Icc_subset_Icc_left (by omega) hc)
        exact (h q hnot1).trans (hz₀_rest q hqm)
      · intro h q hnot1
        by_cases hqm : q.1 = m
        · have hqe : q = ⟨m, hm⟩ := Subtype.ext hqm
          subst hqe; exact hz₀_m.symm
        · have hnot : q.1 ∉ Finset.Icc m n := by
            rw [Finset.mem_Icc] at hnot1 ⊢; omega
          exact (h q hnot).trans (hz₀_rest q hqm).symm
    by_cases hout : ∀ q : X, q.1 ∉ Finset.Icc m n → y q = x q
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hout).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h (hout_iff.mpr hout)).elim)]
      have hL : (n - m).toNat + 1 = ((n - (m + 1)).toNat + 1) + 1 := by omega
      have hsqrt :
          ((Real.sqrt (2 ^ ((n - m).toNat + 1) : ℕ) : ℝ) : ℂ)⁻¹ =
            ((Real.sqrt (2 ^ ((n - (m + 1)).toNat + 1) : ℕ) : ℝ) : ℂ)⁻¹ *
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
        rw [hL, pow_succ, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by positivity),
          Complex.ofReal_mul, mul_inv]
      let L1 := (n - (m + 1)).toNat + 1
      have hprod_split :
          (∏ l : Fin ((n - m).toNat + 1),
            if y ⟨m + (l.1 : ℤ), hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ then
              Complex.exp (2 * Real.pi * Complex.I *
                (binaryFrac (fun r : Fin ((n - m).toNat + 1 - l.1) ↦
                  x ⟨m + (l.1 : ℤ) + (r.1 : ℤ),
                    hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩) : ℂ))
            else 1) =
          (if y ⟨m, hm⟩ then
              Complex.exp (2 * Real.pi * Complex.I *
                (binaryFrac (fun r : Fin ((n - m).toNat + 1) ↦
                  x ⟨m + (r.1 : ℤ), hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩) : ℂ))
            else 1) *
          (∏ l : Fin L1,
            if y ⟨m + 1 + (l.1 : ℤ), hsub1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ then
              Complex.exp (2 * Real.pi * Complex.I *
                (binaryFrac (fun r : Fin (L1 - l.1) ↦
                  z₀ ⟨m + 1 + (l.1 : ℤ) + (r.1 : ℤ),
                    hsub1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩) : ℂ))
            else 1) := by
        have hcast :
            (∏ l : Fin ((n - m).toNat + 1),
              if y ⟨m + (l.1 : ℤ), hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ then
                Complex.exp (2 * Real.pi * Complex.I *
                  (binaryFrac (fun r : Fin ((n - m).toNat + 1 - l.1) ↦
                    x ⟨m + (l.1 : ℤ) + (r.1 : ℤ),
                      hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩) : ℂ))
              else 1) =
            (∏ l : Fin (L1 + 1),
              if y ⟨m + (l.1 : ℤ), hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ then
                Complex.exp (2 * Real.pi * Complex.I *
                  (binaryFrac (fun r : Fin (L1 + 1 - l.1) ↦
                    x ⟨m + (l.1 : ℤ) + (r.1 : ℤ),
                      hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩) : ℂ))
              else 1) := by
          refine Finset.prod_nbij'
            (fun l : Fin ((n - m).toNat + 1) ↦ (⟨l.1, by omega⟩ : Fin (L1 + 1)))
            (fun l : Fin (L1 + 1) ↦ (⟨l.1, by omega⟩ : Fin ((n - m).toNat + 1)))
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) ?_
          intro l _
          dsimp only
          cases y ⟨m + (l.1 : ℤ), hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
          · rfl
          · simp only [↓reduceIte]
            congr 3
            unfold binaryFrac
            refine Finset.sum_nbij'
              (fun r : Fin ((n - m).toNat + 1 - l.1) ↦ (⟨r.1, by omega⟩ : Fin (L1 + 1 - l.1)))
              (fun r : Fin (L1 + 1 - l.1) ↦ (⟨r.1, by omega⟩ : Fin ((n - m).toNat + 1 - l.1)))
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) ?_
            intro r _
            rfl
        rw [hcast, Fin.prod_univ_succ]
        congr 1
        · have hy0 : y ⟨m + ((0 : ℕ) : ℤ), hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ =
              y ⟨m, hm⟩ := congr_arg y (Subtype.ext (by simp))
          simp only [Fin.val_zero, Nat.sub_zero, hy0]
          cases y ⟨m, hm⟩
          · rfl
          · simp only [↓reduceIte]
            congr 3
            unfold binaryFrac
            refine Finset.sum_nbij'
              (fun r : Fin (L1 + 1) ↦ (⟨r.1, by omega⟩ : Fin ((n - m).toNat + 1)))
              (fun r : Fin ((n - m).toNat + 1) ↦ (⟨r.1, by omega⟩ : Fin (L1 + 1)))
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) ?_
            intro r _
            dsimp only
            have hxeq :
                x ⟨m + ((0 : ℕ) : ℤ) + (r.1 : ℤ),
                    hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ =
                  x ⟨m + (r.1 : ℤ), hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ :=
              congr_arg x (Subtype.ext (by simp))
            congr 1
            exact if_congr (by rw [hxeq]) rfl rfl
        · refine Finset.prod_congr rfl fun l _ ↦ ?_
          have h1 : m + ((l.succ.1 : ℤ)) = m + 1 + (l.1 : ℤ) := by simp; omega
          have hyeq : y ⟨m + (l.succ.1 : ℤ), hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ =
              y ⟨m + 1 + (l.1 : ℤ), hsub1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ := by
            congr 1; exact Subtype.ext h1
          rw [hyeq]
          cases y ⟨m + 1 + (l.1 : ℤ), hsub1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
          · rfl
          · simp only [↓reduceIte]
            congr 3
            have hsub_len : L1 + 1 - l.succ.1 = L1 - l.1 := by simp
            unfold binaryFrac
            refine Finset.sum_nbij'
              (fun r : Fin (L1 + 1 - l.succ.1) ↦ (⟨r.1, by omega⟩ : Fin (L1 - l.1)))
              (fun r : Fin (L1 - l.1) ↦ (⟨r.1, by omega⟩ : Fin (L1 + 1 - l.succ.1)))
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ Fin.ext rfl) ?_
            intro r _
            have hidx : m + (l.succ.1 : ℤ) + (r.1 : ℤ) = m + 1 + (l.1 : ℤ) + (r.1 : ℤ) := by
              simp; omega
            have hzx : z₀ ⟨m + 1 + (l.1 : ℤ) + (r.1 : ℤ),
                hsub1 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ =
                x ⟨m + (l.succ.1 : ℤ) + (r.1 : ℤ),
                  hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ := by
              rw [hz₀_rest _ (by dsimp only; omega)]
              congr 1; exact Subtype.ext hidx.symm
            dsimp only
            simp only [hzx]
      have hfirst_factor :
          (if y ⟨m, hm⟩ then
              Complex.exp (2 * Real.pi * Complex.I *
                (binaryFrac (fun r : Fin ((n - m).toNat + 1) ↦
                  x ⟨m + (r.1 : ℤ), hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩) : ℂ))
            else 1) =
          (∏ k ∈ (Finset.Ioc m n).attach,
              if z₀ ⟨m, hm⟩ && z₀ ⟨k.1, hsub (Finset.Ioc_subset_Icc_self k.2)⟩ then
                Complex.exp (2 * Real.pi * Complex.I / ((2 ^ ((k.1 - m).toNat + 1) : ℕ) : ℂ))
              else 1) *
            (if z₀ ⟨m, hm⟩ && x ⟨m, hm⟩ then (-1 : ℂ) else 1) := by
        rw [hz₀_m]
        cases hym : y ⟨m, hm⟩
        · simp
        · simp only [↓reduceIte, Bool.true_and]
          have hbf_split :
              binaryFrac (fun r : Fin ((n - m).toNat + 1) ↦
                  x ⟨m + (r.1 : ℤ), hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩) =
                (if x ⟨m, hm⟩ then (1 / 2 : ℝ) else 0) +
                ∑ r : Fin (n - m).toNat,
                  if x ⟨m + (r.1 : ℤ) + 1, hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ then
                    (1 : ℝ) / (2 : ℝ) ^ (r.1 + 2)
                  else 0 := by
            unfold binaryFrac
            have hsum_succ :
                (∑ r : Fin ((n - m).toNat + 1),
                  (if x ⟨m + (r.1 : ℤ), hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ then
                    (1 : ℝ) else 0) / (2 : ℝ) ^ (r.1 + 1)) =
                ((if x ⟨m, hm⟩ then (1 : ℝ) else 0) / (2 : ℝ) ^ 1) +
                ∑ r : Fin (n - m).toNat,
                  (if x ⟨m + (r.1 : ℤ) + 1, hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ then
                    (1 : ℝ) else 0) / (2 : ℝ) ^ (r.1 + 2) := by
              rw [Fin.sum_univ_succ]
              congr 1
              · have hx0 : x ⟨m + ((0 : ℕ) : ℤ), hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ =
                    x ⟨m, hm⟩ := congr_arg x (Subtype.ext (by simp))
                simp only [Fin.val_zero, hx0, zero_add]
              · refine Finset.sum_congr rfl fun r _ ↦ ?_
                have hidx : m + ((r.succ.1 : ℤ)) = m + (r.1 : ℤ) + 1 := by simp; omega
                have hxeq : x ⟨m + (r.succ.1 : ℤ), hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ =
                    x ⟨m + (r.1 : ℤ) + 1, hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ := by
                  congr 1; exact Subtype.ext hidx
                congr 1
                exact if_congr (by rw [hxeq]) rfl rfl
            rw [hsum_succ]
            congr 1
            · cases x ⟨m, hm⟩ <;> norm_num
            · refine Finset.sum_congr rfl fun r _ ↦ ?_
              cases x ⟨m + (r.1 : ℤ) + 1, hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ <;> simp
          rw [hbf_split, Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm]
          congr 1
          · rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
            symm
            refine Finset.prod_nbij'
              (fun k : {x // x ∈ Finset.Ioc m n} ↦ (⟨(k.1 - m).toNat - 1, by
                have := Finset.mem_Ioc.mp k.2; omega⟩ : Fin (n - m).toNat))
              (fun r : Fin (n - m).toNat ↦ (⟨m + (r.1 : ℤ) + 1,
                Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩ : {x // x ∈ Finset.Ioc m n}))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ ↦ Finset.mem_attach _ _)
              ?_ ?_ ?_
            · intro k _
              apply Subtype.ext; dsimp
              have := Finset.mem_Ioc.mp k.2; omega
            · intro r _
              apply Fin.ext; dsimp; omega
            · intro k _
              have hk := Finset.mem_Ioc.mp k.2
              have hzk : z₀ ⟨k.1, hsub (Finset.Ioc_subset_Icc_self k.2)⟩ =
                  x ⟨m + (((k.1 - m).toNat - 1 : ℕ) : ℤ) + 1,
                    hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩ := by
                rw [hz₀_rest _ (by dsimp only; omega)]
                congr 1; apply Subtype.ext; dsimp only; omega
              rw [hzk]
              cases x ⟨m + (((k.1 - m).toNat - 1 : ℕ) : ℤ) + 1,
                  hsub (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
              · simp
              · simp only [↓reduceIte]
                congr 1
                have hexp : (k.1 - m).toNat - 1 + 2 = (k.1 - m).toNat + 1 := by omega
                rw [hexp]; push_cast; ring
          · cases hxm : x ⟨m, hm⟩
            · simp
            · simp only [↓reduceIte]
              have h : 2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by
                push_cast; ring
              rw [h, Complex.exp_pi_mul_I]
      rw [hsqrt, hprod_split, hfirst_factor, Complex.ofReal_inv]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hout h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hout (hout_iff.mp h)).elim), zero_mul]
  · intro w _ hwz
    by_cases hw_rest : ∀ q : X, q.1 ≠ m → w q = x q
    · have hwm : w ⟨m, hm⟩ ≠ y ⟨m, hm⟩ := by
        intro heq
        apply hwz
        funext q
        by_cases hqm : q = ⟨m, hm⟩
        · subst hqm; simpa [z₀, Function.update] using heq
        · have hq1 : q.1 ≠ m := fun h ↦ hqm (Subtype.ext h)
          simpa [z₀, Function.update, hqm] using hw_rest q hq1
      rw [qftBodyUnitary_apply]
      have hnot : ¬ ∀ q : X, q.1 ∉ Finset.Icc (m + 1) n → y q = w q := by
        intro h
        exact hwm (h ⟨m, hm⟩ (by simp [Finset.mem_Icc])).symm
      rw [qft_ite_false_of hnot, zero_mul]
    · rw [qft_ite_false_of hw_rest, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Recursive step (`m < n`) for `rotateUnitary`:
`Rotate(m, n) = C(R_{n-m+1})[q[n], q[m]] * Rotate(m, n - 1)`. -/
theorem rotateUnitary_step (X : Finset ℤ) (m n : ℤ) (hmn : m < n)
    (hsub : Finset.Icc m n ⊆ X) :
    have hn : n ∈ X := hsub (Finset.mem_Icc.mpr ⟨le_of_lt hmn, le_rfl⟩)
    have hsub_prev : Finset.Icc m (n - 1) ⊆ X :=
      Finset.Subset.trans (Finset.Icc_subset_Icc_right (by omega)) hsub
    have hm' : m ∈ X \ regFinset (intReg1 n) := by
      rw [Finset.mem_sdiff, mem_regFinset_intReg1]
      exact ⟨hsub (Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hmn⟩), ne_of_lt hmn⟩
    rotateUnitary X m n (le_of_lt hmn) hsub =
      compMultiplexor1 X n hn 1
        (liftUnitary intQubitTyOf qubitBasisFam (X \ regFinset (intReg1 n)) (intReg1 m)
          (fun _ ↦ rfl) (regFinset_intReg1_subset hm') (phaseR ((n - m).toNat + 1))) *
      rotateUnitary X m (n - 1) (by omega) hsub_prev := by
  intro hn hsub_prev hm'
  have hm : m ∈ X := hsub (Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hmn⟩)
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  simp_rw [rotateUnitary_apply, compMultiplexor1_apply]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte]
    by_cases hyx : y = x
    · rcases hyx with rfl
      simp only [↓reduceIte]
      have hIoc : Finset.Ioc m n = insert n (Finset.Ioc m (n - 1)) := by
        ext z; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnotmem : n ∉ Finset.Ioc m (n - 1) := by simp [Finset.mem_Ioc]
      have hprod_eq :
          (∏ k ∈ (Finset.Ioc m n).attach,
              if y ⟨m, hm⟩ && y ⟨k.1, hsub (Finset.Ioc_subset_Icc_self k.2)⟩ then
                Complex.exp (2 * Real.pi * Complex.I / ((2 ^ ((k.1 - m).toNat + 1) : ℕ) : ℂ))
              else 1) =
          (if y ⟨m, hm⟩ && y ⟨n, hn⟩ then
              Complex.exp (2 * Real.pi * Complex.I / ((2 ^ ((n - m).toNat + 1) : ℕ) : ℂ))
            else 1) *
          (∏ k ∈ (Finset.Ioc m (n - 1)).attach,
              if y ⟨m, hm⟩ && y ⟨k.1, hsub_prev (Finset.Ioc_subset_Icc_self k.2)⟩ then
                Complex.exp (2 * Real.pi * Complex.I / ((2 ^ ((k.1 - m).toNat + 1) : ℕ) : ℂ))
              else 1) := by
        have h1 : ∀ (S : Finset ℤ) (hS : S ⊆ X),
            (∏ k ∈ S.attach,
                if y ⟨m, hm⟩ && y ⟨k.1, hS k.2⟩ then
                  Complex.exp (2 * Real.pi * Complex.I / ((2 ^ ((k.1 - m).toNat + 1) : ℕ) : ℂ))
                else 1) =
            ∏ k ∈ S,
              if h : k ∈ X then
                if y ⟨m, hm⟩ && y ⟨k, h⟩ then
                  Complex.exp (2 * Real.pi * Complex.I / ((2 ^ ((k - m).toNat + 1) : ℕ) : ℂ))
                else 1
              else 1 := by
          intro S hS
          rw [← Finset.prod_attach S]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          simp [hS k.2]
        rw [h1 (Finset.Ioc m n) (Finset.Subset.trans Finset.Ioc_subset_Icc_self hsub),
          h1 (Finset.Ioc m (n - 1)) (Finset.Subset.trans Finset.Ioc_subset_Icc_self hsub_prev),
          hIoc, Finset.prod_insert hnotmem]
        simp only [hn, ↓reduceDIte]
      rw [hprod_eq]
      congr 1
      cases hxn : y ⟨n, hn⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false]
        change (1 : ℂ) = (1 : Matrix _ _ ℂ) _ _
        simp
      · simp only [↓reduceIte, Bool.and_true]
        rw [liftUnitary_intReg1_apply, phaseR_apply]
        simp
    · rw [qft_ite_false_of hyx]
      by_cases hyn : y ⟨n, hn⟩ = x ⟨n, hn⟩
      · rw [qft_ite_true_of hyn]
        have hdiff_sub :
            (fun q : ↑(X \ regFinset (intReg1 n)) ↦ y ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩) ≠
              (fun q : ↑(X \ regFinset (intReg1 n)) ↦ x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩) := by
          intro heq
          apply hyx
          funext ⟨q, hq⟩
          by_cases hqn : q = n
          · subst hqn; exact hyn
          · have hmem : q ∈ X \ regFinset (intReg1 n) :=
              Finset.mem_sdiff.mpr ⟨hq, by rw [mem_regFinset_intReg1]; exact hqn⟩
            exact congr_fun heq ⟨q, hmem⟩
        cases hxn : x ⟨n, hn⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change (0 : ℂ) = (1 : Matrix _ _ ℂ) _ _ * _
          rw [Matrix.one_apply, qft_ite_false_of hdiff_sub, zero_mul]
        · simp only [↓reduceIte]
          rw [liftUnitary_intReg1_apply, phaseR_apply]
          by_cases hrest : ∀ q : ↑(X \ regFinset (intReg1 n)), q.1 ≠ m →
              y ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩ = x ⟨q.1, (Finset.mem_sdiff.mp q.2).1⟩
          · have hne_m : y ⟨m, hm⟩ ≠ x ⟨m, hm⟩ := by
              intro hm_eq
              apply hdiff_sub
              funext ⟨q, hq⟩
              by_cases hqm : q = m
              · subst hqm; exact hm_eq
              · exact hrest ⟨q, hq⟩ hqm
            have hfun_ne : (fun _ : Fin 1 ↦ y ⟨m, hm⟩) ≠ (fun _ ↦ x ⟨m, hm⟩) :=
              fun h ↦ hne_m (congr_fun h 0)
            rw [qft_ite_true_of hrest, qft_ite_false_of hfun_ne, zero_mul]
          · rw [qft_ite_false_of hrest, zero_mul]
      · rw [qft_ite_false_of hyn, zero_mul]
  · intro z _ hzx; simp [hzx]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Base case (`m ≥ n`): `reverseUnitary X m n = 1`. -/
theorem reverseUnitary_eq_one_of_le (X : Finset ℤ) (m n : ℤ) (hnm : n ≤ m)
    (hsub : Finset.Icc m n ⊆ X) :
    reverseUnitary X m n hsub = 1 := by
  apply Subtype.ext
  ext y x
  rw [reverseUnitary_apply, Submonoid.coe_one, Matrix.one_apply]
  have hrev : revConfig m n hsub x = x := by
    funext ⟨q, hq⟩
    dsimp [revConfig]
    apply congr_arg x
    apply Subtype.ext
    dsimp [revIdx]
    by_cases h : m ≤ q ∧ q ≤ n
    · have hqe : m + n - q = q := by omega
      rw [qft_ite_true_of h, hqe]
    · rw [qft_ite_false_of h]
  rw [hrev]

/-- Recursive step (`m < n`) for `reverseUnitary`:
`Reverse(m, n) = Reverse(m + 1, n - 1) * SWAP[q[m], q[n]]`. -/
theorem reverseUnitary_step (X : Finset ℤ) (m n : ℤ) (hmn : m < n)
    (hsub : Finset.Icc m n ⊆ X) :
    have hm : m ∈ X := hsub (Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hmn⟩)
    have hn : n ∈ X := hsub (Finset.mem_Icc.mpr ⟨le_of_lt hmn, le_rfl⟩)
    have hsub_in : Finset.Icc (m + 1) (n - 1) ⊆ X :=
      Finset.Subset.trans (Finset.Icc_subset_Icc (by omega) (by omega)) hsub
    reverseUnitary X m n hsub =
      reverseUnitary X (m + 1) (n - 1) hsub_in *
        liftUnitary intQubitTyOf qubitBasisFam X (intReg2 (ne_of_lt hmn)) (fun _ ↦ rfl)
          (regFinset_intReg2_subset (ne_of_lt hmn) hm hn) swapGate := by
  intro hm hn hsub_in
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  simp_rw [reverseUnitary_apply, liftUnitary_intReg2_apply, swapGate_apply]
  let z₀ : QConfig intQubitTyOf qubitBasisFam X :=
    Function.update (Function.update x ⟨m, hm⟩ (x ⟨n, hn⟩)) ⟨n, hn⟩ (x ⟨m, hm⟩)
  have hrev_eq : revConfig m n hsub x = revConfig (m + 1) (n - 1) hsub_in z₀ := by
    funext ⟨q, hq⟩
    have hmn_ne : (⟨m, hm⟩ : X) ≠ ⟨n, hn⟩ := fun h ↦ ne_of_lt hmn (congr_arg Subtype.val h)
    dsimp only [revConfig]
    by_cases hqm : q = m
    · have h1 : revIdx m n q = n := by
        dsimp [revIdx]; rw [hqm, qft_ite_true_of ⟨le_rfl, le_of_lt hmn⟩]; omega
      have h2 : revIdx (m + 1) (n - 1) q = m := by
        dsimp [revIdx]; rw [hqm, qft_ite_false_of (by omega)]
      have hl : (⟨revIdx m n q, revIdx_mem hsub hq⟩ : X) = ⟨n, hn⟩ := Subtype.ext h1
      have hr : (⟨revIdx (m + 1) (n - 1) q, revIdx_mem hsub_in hq⟩ : X) = ⟨m, hm⟩ :=
        Subtype.ext h2
      rw [hl, hr]
      simp [z₀, hmn_ne]
    · by_cases hqn : q = n
      · have h1 : revIdx m n q = m := by
          dsimp [revIdx]; rw [hqn, qft_ite_true_of ⟨le_of_lt hmn, le_rfl⟩]; omega
        have h2 : revIdx (m + 1) (n - 1) q = n := by
          dsimp [revIdx]; rw [hqn, qft_ite_false_of (by omega)]
        have hl : (⟨revIdx m n q, revIdx_mem hsub hq⟩ : X) = ⟨m, hm⟩ := Subtype.ext h1
        have hr : (⟨revIdx (m + 1) (n - 1) q, revIdx_mem hsub_in hq⟩ : X) = ⟨n, hn⟩ :=
          Subtype.ext h2
        rw [hl, hr]
        simp [z₀]
      · by_cases hin : m + 1 ≤ q ∧ q ≤ n - 1
        · have hout : m ≤ q ∧ q ≤ n := ⟨by omega, by omega⟩
          have h1 : revIdx m n q = m + n - q := by dsimp [revIdx]; rw [qft_ite_true_of hout]
          have h2 : revIdx (m + 1) (n - 1) q = m + n - q := by
            dsimp [revIdx]; rw [qft_ite_true_of hin]; omega
          have hne_m : (⟨revIdx (m + 1) (n - 1) q, revIdx_mem hsub_in hq⟩ : X) ≠ ⟨m, hm⟩ := by
            intro h; have := congr_arg Subtype.val h; dsimp at this; omega
          have hne_n : (⟨revIdx (m + 1) (n - 1) q, revIdx_mem hsub_in hq⟩ : X) ≠ ⟨n, hn⟩ := by
            intro h; have := congr_arg Subtype.val h; dsimp at this; omega
          simp only [z₀, Function.update, hne_m, hne_n, ↓reduceDIte]
          exact congr_arg x (Subtype.ext (h1.trans h2.symm))
        · have hout : ¬ (m ≤ q ∧ q ≤ n) := by omega
          have h1 : revIdx m n q = q := by dsimp [revIdx]; rw [qft_ite_false_of hout]
          have h2 : revIdx (m + 1) (n - 1) q = q := by dsimp [revIdx]; rw [qft_ite_false_of hin]
          have hne_m : (⟨revIdx (m + 1) (n - 1) q, revIdx_mem hsub_in hq⟩ : X) ≠ ⟨m, hm⟩ := by
            intro h; have := congr_arg Subtype.val h; dsimp at this; rw [h2] at this; exact hqm this
          have hne_n : (⟨revIdx (m + 1) (n - 1) q, revIdx_mem hsub_in hq⟩ : X) ≠ ⟨n, hn⟩ := by
            intro h; have := congr_arg Subtype.val h; dsimp at this; rw [h2] at this; exact hqn this
          simp only [z₀, Function.update, hne_m, hne_n, ↓reduceDIte]
          exact congr_arg x (Subtype.ext (h1.trans h2.symm))
  rw [Finset.sum_eq_single z₀]
  · have hmn_ne : (⟨m, hm⟩ : X) ≠ ⟨n, hn⟩ := fun h ↦ ne_of_lt hmn (congr_arg Subtype.val h)
    have hrest : ∀ q : X, q.1 ≠ m → q.1 ≠ n → z₀ q = x q := by
      intro q hqm hqn
      have hne_m : q ≠ ⟨m, hm⟩ := fun h ↦ hqm (congr_arg Subtype.val h)
      have hne_n : q ≠ ⟨n, hn⟩ := fun h ↦ hqn (congr_arg Subtype.val h)
      simp [z₀, hne_m, hne_n]
    have hzm : z₀ ⟨m, hm⟩ = x ⟨n, hn⟩ := by simp [z₀, hmn_ne]
    have hzn : z₀ ⟨n, hn⟩ = x ⟨m, hm⟩ := by simp [z₀]
    rw [qft_ite_true_of hrest, hrev_eq]
    simp [hzm, hzn]
  · intro z _ hzz₀
    by_cases hrest : ∀ q : X, q.1 ≠ m → q.1 ≠ n → z q = x q
    · have hnot : ¬ (z ⟨m, hm⟩ = x ⟨n, hn⟩ ∧ z ⟨n, hn⟩ = x ⟨m, hm⟩) := by
        rintro ⟨hm', hn'⟩
        apply hzz₀
        funext q
        have hmn_ne : (⟨m, hm⟩ : X) ≠ ⟨n, hn⟩ := fun h ↦ ne_of_lt hmn (congr_arg Subtype.val h)
        by_cases hqn : q = ⟨n, hn⟩
        · subst hqn; simpa [z₀] using hn'
        · by_cases hqm : q = ⟨m, hm⟩
          · subst hqm; simpa [z₀, hmn_ne] using hm'
          · simpa [z₀, hqm, hqn] using
              hrest q (fun h ↦ hqm (Subtype.ext h)) (fun h ↦ hqn (Subtype.ext h))
      rw [qft_ite_true_of hrest]
      simp [hnot]
    · rw [qft_ite_false_of hrest, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

end Papers.arxiv_2311_01725
