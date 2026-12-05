module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kohdai Kuroiwa, Yuya O. Nakagawa,
   "Averaging gate approximation error and performance of Unitary Coupled Cluster ansatz in
   Pre-FTQC Era", arXiv:2301.04150, https://arxiv.org/abs/2301.04150, DOI:
   https://doi.org/10.22331/q-2025-07-21-1800. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Subring.Defs
public import Papers.arxiv_2301_04150.Notation

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.Real.Irrational

/-!
# `T`-Count-Fixed Single-Qubit `R_z` Gate Synthesis Algorithm

Formalizes Section 5.2 (`\label{sec:algorithm}`, `main.tex:647-751`) of Kuroiwa and Nakagawa
(`arXiv:2301.04150`): Definitions 1–2, Problem 1, Eq.,
Algorithm 1, and the Remark on the initial error estimate `ε̃`.

## Main definitions

- `omega`: primitive eighth root of unity `ω = exp(i π / 4)` (`main.tex:654`).
- `ringZOmega`, `ringDyadic`, `ringDOmega`: the rings `ℤ[ω]`, `𝔻`, and `𝔻[ω]` (Definition 1,
  `main.tex:656-669`).
- `IsDenominatorExponent` and `leastDenominatorExponent`: denominator exponent and least
  denominator exponent of `t ∈ 𝔻[ω]` (Definition 2, `main.tex:671-675`).
- `tCountFromDenomExp`: exact `T`-count `2 k - 2` (or `0` when `k = 0`) (`main.tex:698`).
- `SynthPair` and `synthMatrix`: candidate pair `(t, u)` and unitary matrix `U(t, u)`
  (`main.tex:689-695`).
- `FeasiblePairs`, `candidateSet`, `doublingSteps`, `algorithm1Output`: Problem 1 feasible set
  and Algorithm 1 search procedure (`main.tex:678-686`, `708-730`).

## Main results

- `single_gate_error_sign_counterexample`: counterexample showing that with
  `R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})` and `U(t, u) = [[u, -t*], [t, u*]]`, the literal
  `-iθ/2` sign in Eq. (`\label{eq: def of single SK error}`, `main.tex:702`) fails at
  `θ = π/2, t = 0, u = star ω`.
- `l2_opNorm_synthMatrix_sub_rzGate` and `l2_opNorm_synthMatrix_sub_rzGate_neg`: sharp repaired
  operator-norm identity `‖U(t, u) - R_z(θ)‖ = √(2 (1 - Re(u e^{iθ/2})))` and the `-θ` identity.
- `feasiblePairs_nonempty` and `feasiblePairs_finite`: nonemptiness and finiteness of Problem 1's
  search space `FeasiblePairs N_T` (proved via irrationality of `√2` and parity descent).
- `algorithm1_global_optimal`: Algorithm 1 terminates for every initial estimate `ε̃ > 0`,
  satisfies the `T`-count budget `≤ N_T`, satisfies `< 2`, and returns a global minimum over
  `FeasiblePairs N_T` independent of `ε̃` (Remark "Error Estimate", `main.tex:732-738`).
-/

public section

namespace Papers.arxiv_2301_04150

open scoped Matrix Matrix.Norms.L2Operator

section RingsAndDenominatorExponent

/-- Primitive eighth root of unity `ω = exp(i π / 4)` (`main.tex:654`). -/
noncomputable def omega : ℂ :=
  Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))

/-- Cartesian form `ω = √2/2 + (√2/2) i`. -/
theorem omega_eq :
    omega = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  unfold omega
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- `ω² = i`. -/
theorem omega_sq : omega ^ 2 = Complex.I := by
  rw [omega_eq]
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  calc
    ((Real.sqrt 2 : ℂ) / 2 + (Real.sqrt 2 : ℂ) / 2 * Complex.I) ^ 2
      = ((Real.sqrt 2 : ℂ) ^ 2 / 4) * (1 + Complex.I ^ 2) +
          ((Real.sqrt 2 : ℂ) ^ 2 / 2) * Complex.I := by ring
    _ = Complex.I := by rw [hsq, hi]; ring

/-- Cartesian form `ω³ = -√2/2 + (√2/2) i`. -/
theorem omega_cube :
    omega ^ 3 = -((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [pow_succ, omega_sq, omega_eq]
  have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    Complex.I * (((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I)
      = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (Complex.I * Complex.I) +
          ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by ring
    _ = -((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
        rw [hi]; ring

/-- `ω⁴ = -1`. -/
theorem omega_pow_four : omega ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, omega_sq, Complex.I_sq]

/-- `star ω = -ω³`. -/
theorem star_omega : star omega = -(omega ^ 3) := by
  rw [omega_cube, omega_eq]
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- `ω * star ω = 1`. -/
theorem omega_mul_star : omega * star omega = 1 := by
  rw [star_omega, mul_neg, ← pow_succ', omega_pow_four, neg_neg]

/-- `√2 = ω - ω³` inside `ℂ`. -/
theorem sqrt_two_eq_omega_sub_cube : ((Real.sqrt 2 : ℝ) : ℂ) = omega - omega ^ 3 := by
  rw [omega_cube, omega_eq]
  push_cast
  ring

/-- Helper evaluating a 4-tuple of real coefficients `a ω³ + b ω² + c ω + d`. -/
private noncomputable def evalCoeff (a b c d : ℝ) : ℂ :=
  (a : ℂ) * omega ^ 3 + (b : ℂ) * omega ^ 2 + (c : ℂ) * omega + (d : ℂ)

private theorem evalCoeff_re (a b c d : ℝ) :
    (evalCoeff a b c d).re = (c - a) * (Real.sqrt 2 / 2) + d := by
  unfold evalCoeff
  rw [omega_cube, omega_sq, omega_eq]
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero]
  ring

private theorem evalCoeff_im (a b c d : ℝ) :
    (evalCoeff a b c d).im = (c + a) * (Real.sqrt 2 / 2) + b := by
  unfold evalCoeff
  rw [omega_cube, omega_sq, omega_eq]
  simp only [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, neg_zero]
  ring

private theorem evalCoeff_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    evalCoeff a₁ b₁ c₁ d₁ * evalCoeff a₂ b₂ c₂ d₂ =
      evalCoeff
        (a₁ * d₂ + b₁ * c₂ + c₁ * b₂ + d₁ * a₂)
        (b₁ * d₂ + c₁ * c₂ + d₁ * b₂ - a₁ * a₂)
        (c₁ * d₂ + d₁ * c₂ - a₁ * b₂ - b₁ * a₂)
        (d₁ * d₂ - a₁ * c₂ - b₁ * b₂ - c₁ * a₂) := by
  unfold evalCoeff
  have h4 : omega ^ 4 = -1 := omega_pow_four
  have h5 : omega ^ 5 = -omega := by rw [pow_succ, h4]; ring
  have h6 : omega ^ 6 = -omega ^ 2 := by
    rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, h4]; ring
  push_cast
  linear_combination
    ((a₁ : ℂ) * (a₂ : ℂ)) * h6 +
    ((a₁ : ℂ) * (b₂ : ℂ) + (b₁ : ℂ) * (a₂ : ℂ)) * h5 +
    ((a₁ : ℂ) * (c₂ : ℂ) + (b₁ : ℂ) * (b₂ : ℂ) + (c₁ : ℂ) * (a₂ : ℂ)) * h4

private theorem evalCoeff_star (a b c d : ℝ) :
    star (evalCoeff a b c d) = evalCoeff (-c) (-b) (-a) d := by
  unfold evalCoeff
  have hs1 : star omega = -(omega ^ 3) := star_omega
  have hs2 : star (omega ^ 2) = -(omega ^ 2) := by
    rw [omega_sq, Complex.star_def, Complex.conj_I]
  have hs3 : star (omega ^ 3) = -omega := by
    rw [star_pow, hs1, neg_pow, show (-1 : ℂ) ^ 3 = -1 by norm_num,
      show (omega ^ 3) ^ 3 = omega ^ 4 * omega ^ 4 * omega by ring, omega_pow_four]
    ring
  simp only [star_add, star_mul', hs1, hs2, hs3, Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

private theorem evalCoeff_mul_star_re (a b c d : ℝ) :
    (evalCoeff a b c d * star (evalCoeff a b c d)).re =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + ((c - a) * d + (c + a) * b) * Real.sqrt 2 := by
  have hnorm : (evalCoeff a b c d * star (evalCoeff a b c d)).re =
      (evalCoeff a b c d).re ^ 2 + (evalCoeff a b c d).im ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_apply]
    ring
  rw [hnorm, evalCoeff_re, evalCoeff_im]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith

private theorem rat_add_mul_sqrt_two_eq_zero {p q : ℚ}
    (h : (p : ℝ) + (q : ℝ) * Real.sqrt 2 = 0) : p = 0 ∧ q = 0 := by
  by_cases hq : q = 0
  · subst hq
    simp only [Rat.cast_zero, zero_mul, add_zero] at h
    exact ⟨Rat.cast_eq_zero.mp h, rfl⟩
  · exfalso
    have hqR : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
    have hsqrt : Real.sqrt 2 = ((-p / q : ℚ) : ℝ) := by
      push_cast
      field_simp [hqR]
      linarith
    exact irrational_sqrt_two ⟨-p / q, hsqrt.symm⟩

/-- The ring `ℤ[ω] = {a ω³ + b ω² + c ω + d | a, b, c, d ∈ ℤ}` (Definition 1,
`main.tex:656-660`). -/
noncomputable def ringZOmega : Subring ℂ where
  carrier := {z : ℂ | ∃ a b c d : ℤ, z = (a : ℂ) * omega ^ 3 + (b : ℂ) * omega ^ 2 +
    (c : ℂ) * omega + (d : ℂ)}
  mul_mem' := by
    rintro z₁ z₂ ⟨a₁, b₁, c₁, d₁, rfl⟩ ⟨a₂, b₂, c₂, d₂, rfl⟩
    refine ⟨a₁ * d₂ + b₁ * c₂ + c₁ * b₂ + d₁ * a₂,
      b₁ * d₂ + c₁ * c₂ + d₁ * b₂ - a₁ * a₂,
      c₁ * d₂ + d₁ * c₂ - a₁ * b₂ - b₁ * a₂,
      d₁ * d₂ - a₁ * c₂ - b₁ * b₂ - c₁ * a₂, ?_⟩
    have h := evalCoeff_mul (a₁ : ℝ) (b₁ : ℝ) (c₁ : ℝ) (d₁ : ℝ)
      (a₂ : ℝ) (b₂ : ℝ) (c₂ : ℝ) (d₂ : ℝ)
    simpa only [evalCoeff, Complex.ofReal_intCast, Int.cast_add, Int.cast_sub, Int.cast_mul,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] using h
  one_mem' := ⟨0, 0, 0, 1, by simp⟩
  add_mem' := by
    rintro z₁ z₂ ⟨a₁, b₁, c₁, d₁, rfl⟩ ⟨a₂, b₂, c₂, d₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, d₁ + d₂, ?_⟩
    push_cast
    ring
  zero_mem' := ⟨0, 0, 0, 0, by simp⟩
  neg_mem' := by
    rintro z ⟨a, b, c, d, rfl⟩
    refine ⟨-a, -b, -c, -d, ?_⟩
    push_cast
    ring

/-- Membership characterization of `ringZOmega`. -/
theorem mem_ringZOmega_iff {z : ℂ} :
    z ∈ ringZOmega ↔ ∃ a b c d : ℤ,
      z = (a : ℂ) * omega ^ 3 + (b : ℂ) * omega ^ 2 + (c : ℂ) * omega + (d : ℂ) :=
  Iff.rfl

/-- `ω ∈ ℤ[ω]`. -/
theorem omega_mem_ringZOmega : omega ∈ ringZOmega :=
  ⟨0, 0, 1, 0, by simp⟩

/-- `i ∈ ℤ[ω]`. -/
theorem I_mem_ringZOmega : Complex.I ∈ ringZOmega :=
  ⟨0, 1, 0, 0, by simp [omega_sq]⟩

/-- `√2 ∈ ℤ[ω]`. -/
theorem sqrt_two_mem_ringZOmega : ((Real.sqrt 2 : ℝ) : ℂ) ∈ ringZOmega :=
  ⟨-1, 0, 1, 0, by rw [sqrt_two_eq_omega_sub_cube]; push_cast; ring⟩

/-- `ℤ[ω]` is closed under complex conjugation. -/
theorem star_mem_ringZOmega {z : ℂ} (hz : z ∈ ringZOmega) : star z ∈ ringZOmega := by
  obtain ⟨a, b, c, d, rfl⟩ := hz
  refine ⟨-c, -b, -a, d, ?_⟩
  have h := evalCoeff_star (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ)
  simpa only [evalCoeff, Complex.ofReal_intCast, Int.cast_neg, Complex.ofReal_neg] using h

/-- The ring of dyadic rationals `𝔻 = {a / 2^k | a ∈ ℤ, k ∈ ℕ}` (Definition 1,
`main.tex:661-664`). -/
noncomputable def ringDyadic : Subring ℝ where
  carrier := {x : ℝ | ∃ (a : ℤ) (k : ℕ), x = (a : ℝ) / (2 : ℝ) ^ k}
  mul_mem' := by
    rintro x₁ x₂ ⟨a₁, k₁, rfl⟩ ⟨a₂, k₂, rfl⟩
    refine ⟨a₁ * a₂, k₁ + k₂, ?_⟩
    rw [Int.cast_mul, pow_add, div_mul_div_comm]
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro x₁ x₂ ⟨a₁, k₁, rfl⟩ ⟨a₂, k₂, rfl⟩
    refine ⟨a₁ * (2 : ℤ) ^ k₂ + a₂ * (2 : ℤ) ^ k₁, k₁ + k₂, ?_⟩
    have h1 : (2 : ℝ) ^ k₁ ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ k₂ ≠ 0 := by positivity
    push_cast
    rw [pow_add]
    field_simp [h1, h2]
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro x ⟨a, k, rfl⟩
    refine ⟨-a, k, ?_⟩
    push_cast
    ring

/-- Membership characterization of `ringDyadic`. -/
theorem mem_ringDyadic_iff {x : ℝ} :
    x ∈ ringDyadic ↔ ∃ (a : ℤ) (k : ℕ), x = (a : ℝ) / (2 : ℝ) ^ k :=
  Iff.rfl

/-- Every dyadic number is rational. -/
private theorem exists_rat_of_mem_ringDyadic {x : ℝ} (hx : x ∈ ringDyadic) :
    ∃ q : ℚ, x = (q : ℝ) := by
  obtain ⟨a, k, rfl⟩ := hx
  refine ⟨(a : ℚ) / (2 : ℚ) ^ k, ?_⟩
  push_cast
  rfl

/-- The ring `𝔻[ω] = {a ω³ + b ω² + c ω + d | a, b, c, d ∈ 𝔻}` (Definition 1,
`main.tex:665-668`). -/
noncomputable def ringDOmega : Subring ℂ where
  carrier := {z : ℂ | ∃ a b c d : ℝ, a ∈ ringDyadic ∧ b ∈ ringDyadic ∧ c ∈ ringDyadic ∧
    d ∈ ringDyadic ∧ z = (a : ℂ) * omega ^ 3 + (b : ℂ) * omega ^ 2 + (c : ℂ) * omega + (d : ℂ)}
  mul_mem' := by
    rintro z₁ z₂ ⟨a₁, b₁, c₁, d₁, ha₁, hb₁, hc₁, hd₁, rfl⟩ ⟨a₂, b₂, c₂, d₂, ha₂, hb₂, hc₂, hd₂, rfl⟩
    refine ⟨a₁ * d₂ + b₁ * c₂ + c₁ * b₂ + d₁ * a₂,
      b₁ * d₂ + c₁ * c₂ + d₁ * b₂ - a₁ * a₂,
      c₁ * d₂ + d₁ * c₂ - a₁ * b₂ - b₁ * a₂,
      d₁ * d₂ - a₁ * c₂ - b₁ * b₂ - c₁ * a₂, ?_, ?_, ?_, ?_, ?_⟩
    · exact ringDyadic.add_mem (ringDyadic.add_mem (ringDyadic.add_mem
        (ringDyadic.mul_mem ha₁ hd₂) (ringDyadic.mul_mem hb₁ hc₂))
        (ringDyadic.mul_mem hc₁ hb₂)) (ringDyadic.mul_mem hd₁ ha₂)
    · exact ringDyadic.sub_mem (ringDyadic.add_mem (ringDyadic.add_mem
        (ringDyadic.mul_mem hb₁ hd₂) (ringDyadic.mul_mem hc₁ hc₂))
        (ringDyadic.mul_mem hd₁ hb₂)) (ringDyadic.mul_mem ha₁ ha₂)
    · exact ringDyadic.sub_mem (ringDyadic.sub_mem (ringDyadic.add_mem
        (ringDyadic.mul_mem hc₁ hd₂) (ringDyadic.mul_mem hd₁ hc₂))
        (ringDyadic.mul_mem ha₁ hb₂)) (ringDyadic.mul_mem hb₁ ha₂)
    · exact ringDyadic.sub_mem (ringDyadic.sub_mem (ringDyadic.sub_mem
        (ringDyadic.mul_mem hd₁ hd₂) (ringDyadic.mul_mem ha₁ hc₂))
        (ringDyadic.mul_mem hb₁ hb₂)) (ringDyadic.mul_mem hc₁ ha₂)
    · exact evalCoeff_mul a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂
  one_mem' := ⟨0, 0, 0, 1, ringDyadic.zero_mem, ringDyadic.zero_mem, ringDyadic.zero_mem,
    ringDyadic.one_mem, by simp⟩
  add_mem' := by
    rintro z₁ z₂ ⟨a₁, b₁, c₁, d₁, ha₁, hb₁, hc₁, hd₁, rfl⟩ ⟨a₂, b₂, c₂, d₂, ha₂, hb₂, hc₂, hd₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, c₁ + c₂, d₁ + d₂,
      ringDyadic.add_mem ha₁ ha₂, ringDyadic.add_mem hb₁ hb₂,
      ringDyadic.add_mem hc₁ hc₂, ringDyadic.add_mem hd₁ hd₂, ?_⟩
    push_cast
    ring
  zero_mem' := ⟨0, 0, 0, 0, ringDyadic.zero_mem, ringDyadic.zero_mem, ringDyadic.zero_mem,
    ringDyadic.zero_mem, by simp⟩
  neg_mem' := by
    rintro z ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩
    refine ⟨-a, -b, -c, -d, ringDyadic.neg_mem ha, ringDyadic.neg_mem hb,
      ringDyadic.neg_mem hc, ringDyadic.neg_mem hd, ?_⟩
    push_cast
    ring

/-- Membership characterization of `ringDOmega`. -/
theorem mem_ringDOmega_iff {z : ℂ} :
    z ∈ ringDOmega ↔ ∃ a b c d : ℝ, a ∈ ringDyadic ∧ b ∈ ringDyadic ∧ c ∈ ringDyadic ∧
      d ∈ ringDyadic ∧ z = (a : ℂ) * omega ^ 3 + (b : ℂ) * omega ^ 2 + (c : ℂ) * omega + (d : ℂ) :=
  Iff.rfl

/-- `ℤ[ω] ⊆ 𝔻[ω]`. -/
theorem ringZOmega_le_ringDOmega : ringZOmega ≤ ringDOmega := by
  rintro z ⟨a, b, c, d, rfl⟩
  refine ⟨(a : ℝ), (b : ℝ), (c : ℝ), (d : ℝ),
    ⟨a, 0, by simp⟩, ⟨b, 0, by simp⟩, ⟨c, 0, by simp⟩, ⟨d, 0, by simp⟩, ?_⟩
  simp

/-- `𝔻[ω]` is closed under complex conjugation. -/
theorem star_mem_ringDOmega {z : ℂ} (hz : z ∈ ringDOmega) : star z ∈ ringDOmega := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩ := hz
  refine ⟨-c, -b, -a, d, ringDyadic.neg_mem hc, ringDyadic.neg_mem hb, ringDyadic.neg_mem ha, hd,
    ?_⟩
  exact evalCoeff_star a b c d

/-- `k` is a denominator exponent of `t ∈ 𝔻[ω]` if `√(2^k) t ∈ ℤ[ω]` (Definition 2,
`main.tex:671-673`). -/
def IsDenominatorExponent (t : ℂ) (k : ℕ) : Prop :=
  t ∈ ringDOmega ∧ ((Real.sqrt ((2 : ℝ) ^ k) : ℝ) : ℂ) * t ∈ ringZOmega

private theorem sqrt_two_pow_eq (k : ℕ) :
    ((Real.sqrt ((2 : ℝ) ^ k) : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) ^ k := by
  rw [← Complex.ofReal_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have h : ((2 : ℝ) ^ k) ^ ((1 : ℝ) / 2) = ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ k := by
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 2)) k,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  congr 1

/-- Every element of `𝔻[ω]` admits a denominator exponent. -/
theorem exists_isDenominatorExponent {t : ℂ} (ht : t ∈ ringDOmega) :
    ∃ k : ℕ, IsDenominatorExponent t k := by
  obtain ⟨a, b, c, d, ⟨na, ka, rfl⟩, ⟨nb, kb, rfl⟩, ⟨nc, kc, rfl⟩, ⟨nd, kd, rfl⟩, rfl⟩ := ht
  let m : ℕ := max (max ka kb) (max kc kd)
  have hka : ka ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hkb : kb ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hkc : kc ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hkd : kd ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hsqrt : Real.sqrt ((2 : ℝ) ^ (2 * m)) = (2 : ℝ) ^ m := by
    rw [pow_mul, show ((2 : ℝ) ^ 2) ^ m = ((2 : ℝ) ^ m) ^ 2 by rw [← pow_mul, ← pow_mul, mul_comm],
      Real.sqrt_sq (by positivity)]
  have hscale : ∀ (n : ℤ) (k : ℕ), k ≤ m →
      (((2 : ℝ) ^ m : ℝ) : ℂ) * (((n : ℝ) / (2 : ℝ) ^ k : ℝ) : ℂ) =
        ((n * (2 : ℤ) ^ (m - k) : ℤ) : ℂ) := by
    intro n k hk
    have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - k) * (2 : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hr : (2 : ℝ) ^ m * ((n : ℝ) / (2 : ℝ) ^ k) = (n : ℝ) * (2 : ℝ) ^ (m - k) := by
      rw [hpow]; field_simp [h2k]
    have hc := congrArg (fun r : ℝ => (r : ℂ)) hr
    simpa only [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hc
  refine ⟨2 * m, ⟨⟨_, _, _, _, ⟨na, ka, rfl⟩, ⟨nb, kb, rfl⟩, ⟨nc, kc, rfl⟩, ⟨nd, kd, rfl⟩, rfl⟩,
    ?_⟩⟩
  rw [hsqrt]
  refine ⟨na * (2 : ℤ) ^ (m - ka), nb * (2 : ℤ) ^ (m - kb), nc * (2 : ℤ) ^ (m - kc),
    nd * (2 : ℤ) ^ (m - kd), ?_⟩
  simp only [mul_add, ← mul_assoc]
  rw [hscale na ka hka, hscale nb kb hkb, hscale nc kc hkc, hscale nd kd hkd]

/-- Denominator exponents are upward-closed: if `k₁ ≤ k₂` and `k₁` is a denominator exponent of `t`,
then so is `k₂`. -/
theorem IsDenominatorExponent.mono {t : ℂ} {k₁ k₂ : ℕ} (h : IsDenominatorExponent t k₁)
    (hle : k₁ ≤ k₂) : IsDenominatorExponent t k₂ := by
  refine ⟨h.1, ?_⟩
  rw [sqrt_two_pow_eq k₂, ← Nat.sub_add_cancel hle, pow_add, mul_assoc, ← sqrt_two_pow_eq k₁]
  exact ringZOmega.mul_mem (ringZOmega.pow_mem sqrt_two_mem_ringZOmega _) h.2

/-- Least denominator exponent of `t ∈ 𝔻[ω]` (`0` outside `𝔻[ω]`) (Definition 2,
`main.tex:674`). -/
noncomputable def leastDenominatorExponent (t : ℂ) : ℕ := by
  classical
  exact if ht : t ∈ ringDOmega then Nat.find (exists_isDenominatorExponent ht) else 0

/-- `leastDenominatorExponent t` is a denominator exponent whenever `t ∈ 𝔻[ω]`. -/
theorem isDenominatorExponent_leastDenominatorExponent {t : ℂ} (ht : t ∈ ringDOmega) :
    IsDenominatorExponent t (leastDenominatorExponent t) := by
  classical
  simp only [leastDenominatorExponent, ht, ↓reduceDIte]
  exact Nat.find_spec (exists_isDenominatorExponent ht)

/-- `leastDenominatorExponent t ≤ k` for every denominator exponent `k` of `t`. -/
theorem leastDenominatorExponent_le {t : ℂ} {k : ℕ} (hk : IsDenominatorExponent t k) :
    leastDenominatorExponent t ≤ k := by
  classical
  simp only [leastDenominatorExponent, hk.1, ↓reduceDIte]
  exact Nat.find_min' (exists_isDenominatorExponent hk.1) hk

/-- Elements of `ℤ[ω]` have least denominator exponent `0`. -/
theorem leastDenominatorExponent_eq_zero_of_mem_ringZOmega {t : ℂ} (ht : t ∈ ringZOmega) :
    leastDenominatorExponent t = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact leastDenominatorExponent_le ⟨ringZOmega_le_ringDOmega ht, by simpa using ht⟩

/-- Exact `T`-count formula (`main.tex:698`): `2 k - 2` for least denominator exponent `k > 0`,
and `0` for `k = 0`. -/
def tCountFromDenomExp (k : ℕ) : ℕ :=
  if k = 0 then 0 else 2 * k - 2

/-- Any `u` with denominator exponent `⌊N_T / 2⌋ + 1` has `T`-count at most `N_T`
(`main.tex:684`, `698`). -/
theorem tCountFromDenomExp_le_of_isDenominatorExponent {u : ℂ} {N_T : ℕ}
    (hu : IsDenominatorExponent u (N_T / 2 + 1)) :
    tCountFromDenomExp (leastDenominatorExponent u) ≤ N_T := by
  have hle : leastDenominatorExponent u ≤ N_T / 2 + 1 := leastDenominatorExponent_le hu
  unfold tCountFromDenomExp
  split_ifs with h0
  · exact Nat.zero_le N_T
  · omega

end RingsAndDenominatorExponent

section SingleGateErrorAndRepair

/-- Candidate pair `(t, u)` for Clifford+`T` approximation of `R_z(θ)` (`main.tex:680`, `689`). -/
@[ext]
structure SynthPair where
  /-- Off-diagonal entry `t ∈ 𝔻[ω]`. -/
  t : ℂ
  /-- Diagonal entry `u ∈ 𝔻[ω]`. -/
  u : ℂ

/-- Synthesized `SU(2)` matrix `U(t, u) = [[u, -t*], [t, u*]]` (`main.tex:689-695`). -/
def synthMatrix (t u : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![u, -star t], ![t, star u]]

/-- `U(t, u)` is unitary whenever `t t* + u u* = 1`. -/
theorem synthMatrix_mem_unitaryGroup {t u : ℂ} (h : t * star t + u * star u = 1) :
    synthMatrix t u ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [synthMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_neg, star_star,
      ite_true, ite_false, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
  · linear_combination h
  · ring
  · ring
  · linear_combination h

/-- `U(t, u) ∈ SU(2)` whenever `t t* + u u* = 1`. -/
theorem synthMatrix_mem_specialUnitaryGroup {t u : ℂ} (h : t * star t + u * star u = 1) :
    synthMatrix t u ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine ⟨synthMatrix_mem_unitaryGroup h, ?_⟩
  change (synthMatrix t u).det = 1
  rw [synthMatrix, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination h

/-- Counterexample showing that the literal `-iθ/2` sign in
Eq. (`\label{eq: def of single SK error}`, `main.tex:702`) does not match
`R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})` (`main.tex:157`) and
`U(t, u) = [[u, -t*], [t, u*]]` (`main.tex:689`): at `θ = π/2`, `t = 0`, `u = star ω = e^{-iπ/4}`,
`U(t, u) = R_z(π/2)` has operator-norm error `0`, whereas `√(2 (1 - Re(u e^{-iθ/2}))) = √2 ≠ 0`. -/
theorem single_gate_error_sign_counterexample :
    let θ : ℝ := Real.pi / 2
    let t : ℂ := 0
    let u : ℂ := star omega
    t ∈ ringDOmega ∧
    u ∈ ringDOmega ∧
    t * star t + u * star u = 1 ∧
    IsDenominatorExponent u 1 ∧
    synthMatrix t u = rzGate θ ∧
    ‖synthMatrix t u - rzGate θ‖ = 0 ∧
    Real.sqrt (2 * (1 - (u * Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))).re)) =
      Real.sqrt 2 ∧
    Real.sqrt (2 * (1 - (u * Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))).re)) ≠ 0 := by
  have hu_Z : star omega ∈ ringZOmega := star_mem_ringZOmega omega_mem_ringZOmega
  have hu_D : star omega ∈ ringDOmega := ringZOmega_le_ringDOmega hu_Z
  have hu_norm : (0 : ℂ) * star 0 + star omega * star (star omega) = 1 := by
    rw [star_star, zero_mul, zero_add, mul_comm, omega_mul_star]
  have hu_exp0 : IsDenominatorExponent (star omega) 0 := ⟨hu_D, by simpa using hu_Z⟩
  have hu_exp : IsDenominatorExponent (star omega) 1 := hu_exp0.mono (Nat.zero_le 1)
  have hexp_eq : Complex.exp (-Complex.I * (((Real.pi / 2) / 2 : ℝ) : ℂ)) = star omega := by
    have h1 : Complex.exp (-Complex.I * (((Real.pi / 2) / 2 : ℝ) : ℂ)) =
        Complex.exp (-(Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) := by
      congr 1; push_cast; ring
    rw [h1, Complex.exp_neg, ← omega, inv_eq_of_mul_eq_one_right omega_mul_star]
  have hmat : synthMatrix 0 (star omega) = rzGate (Real.pi / 2) := by
    rw [rzGate_eq_diagonal]
    have h1 : Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 2 / 2))) = star omega := by
      simpa only [neg_mul, Complex.ofReal_div, Complex.ofReal_ofNat] using hexp_eq
    have h2 : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2 / 2)) = omega := by
      unfold omega; congr 1; push_cast; ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [synthMatrix, h1, h2]
  have hwrong_re :
      (star omega * Complex.exp (-Complex.I * (((Real.pi / 2) / 2 : ℝ) : ℂ))).re = 0 := by
    rw [hexp_eq, ← sq, ← star_pow, omega_sq, Complex.star_def, Complex.conj_I]
    simp
  refine ⟨ringDOmega.zero_mem, hu_D, hu_norm, hu_exp, hmat, by rw [hmat, sub_self, norm_zero], ?_,
    ?_⟩
  · rw [hwrong_re]; norm_num
  · rw [hwrong_re]
    norm_num

/-- Sharp repaired single-gate operator-norm identity (`\label{eq: def of single SK error}`,
`main.tex:702`): for `t t* + u u* = 1`,
`‖U(t, u) - R_z(θ)‖ = √(2 (1 - Re(u e^{iθ/2})))`. -/
theorem l2_opNorm_synthMatrix_sub_rzGate {t u : ℂ} (h : t * star t + u * star u = 1) (θ : ℝ) :
    ‖synthMatrix t u - rzGate θ‖ =
      Real.sqrt (2 * (1 - (u * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))).re)) := by
  set e : ℂ := Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))
  have he_star : star e = Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
    dsimp only [e]
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    rw [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]
  have he_mul : e * star e = 1 := by
    rw [he_star]
    dsimp only [e]
    rw [← Complex.exp_add]
    have h0 : -(Complex.I * ((θ / 2 : ℝ) : ℂ)) + Complex.I * ((θ / 2 : ℝ) : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hrz : rzGate θ = Matrix.diagonal ![e, star e] := by
    rw [rzGate_eq_diagonal, he_star]
  set A : Matrix (Fin 2) (Fin 2) ℂ := synthMatrix t u - rzGate θ
  set c : ℝ := 2 * (1 - (u * star e).re)
  have hAA : Aᴴ * A = (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hre : u * star e + star u * e = ((2 * (u * star e).re : ℝ) : ℂ) := by
      have hconj : star (u * star e) = star u * e := by
        rw [star_mul', star_star, mul_comm]
      rw [← hconj, Complex.star_def, Complex.add_conj]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [A, synthMatrix, hrz, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.sub_apply, Matrix.of_apply, Matrix.diagonal_apply, Matrix.smul_apply,
        Matrix.one_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_sub, star_neg,
        star_star, star_zero, smul_eq_mul, ite_true, ite_false, show (0 : Fin 2) ≠ 1 by decide,
        show (1 : Fin 2) ≠ 0 by decide]
    · dsimp only [c]
      push_cast at hre ⊢
      linear_combination h + he_mul - hre
    · ring
    · ring
    · dsimp only [c]
      push_cast at hre ⊢
      linear_combination h + he_mul - hre
  have hc_nonneg : 0 ≤ c := by
    have hle : (u * star e).re ≤ 1 := by
      calc
        (u * star e).re ≤ ‖u * star e‖ := Complex.re_le_norm _
        _ = ‖u‖ * ‖star e‖ := norm_mul _ _
        _ ≤ 1 * 1 := by
            have hu_sq : ‖u‖ ^ 2 ≤ 1 := by
              have hre' := congrArg Complex.re h
              simp only [Complex.add_re, Complex.one_re, Complex.star_def, Complex.mul_conj,
                Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hre'
              nlinarith [sq_nonneg ‖t‖]
            have he_sq : ‖star e‖ ^ 2 = 1 := by
              have hre' := congrArg Complex.re he_mul
              simp only [Complex.one_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
                Complex.normSq_eq_norm_sq] at hre'
              rw [norm_star]
              exact hre'
            have hu1 : ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
            have he1 : ‖star e‖ ≤ 1 := by nlinarith [norm_nonneg (star e)]
            exact mul_le_mul hu1 he1 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    dsimp only [c]
    linarith
  have hsq : ‖A‖ * ‖A‖ = c := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hAA]
    have hdiag : (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun _ => (c : ℂ)) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hdiag, Matrix.l2_opNorm_diagonal]
    simp [Complex.norm_real, Real.norm_of_nonneg hc_nonneg]
  have hnorm_eq : ‖A‖ = Real.sqrt c := by
    rw [← Real.sqrt_sq (norm_nonneg A), sq, hsq]
  simpa only [A, c, he_star] using hnorm_eq

/-- The literal `-iθ/2` RHS of `main.tex:702` equals the operator-norm distance to `R_z(-θ)`. -/
theorem l2_opNorm_synthMatrix_sub_rzGate_neg {t u : ℂ} (h : t * star t + u * star u = 1) (θ : ℝ) :
    ‖synthMatrix t u - rzGate (-θ)‖ =
      Real.sqrt (2 * (1 - (u * Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))).re)) := by
  rw [l2_opNorm_synthMatrix_sub_rzGate h (-θ)]
  have hexp : Complex.I * (((-θ) / 2 : ℝ) : ℂ) = -Complex.I * ((θ / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hexp]

/-- Equivalence between operator-norm error `≤ ε` and the cosine/real-part search constraint
`Re(u e^{iθ/2}) ≥ 1 - ε² / 2` (`main.tex:710`). -/
theorem l2_opNorm_synthMatrix_sub_rzGate_le_iff {t u : ℂ} (h : t * star t + u * star u = 1)
    (θ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖synthMatrix t u - rzGate θ‖ ≤ ε ↔
      1 - ε ^ 2 / 2 ≤ (u * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))).re := by
  rw [l2_opNorm_synthMatrix_sub_rzGate h θ, Real.sqrt_le_iff]
  constructor
  · intro ⟨_, hle⟩; linarith
  · intro hle; exact ⟨hε, by linarith⟩

end SingleGateErrorAndRepair

section Problem1AndAlgorithm1

/-- Problem 1 feasible set (`main.tex:678-686`): pairs `(t, u) ∈ 𝔻[ω]²` satisfying
`t t* + u u* = 1` and `IsDenominatorExponent u (⌊N_T / 2⌋ + 1)`. -/
def FeasiblePairs (N_T : ℕ) : Set SynthPair :=
  {p | p.t ∈ ringDOmega ∧ p.u ∈ ringDOmega ∧ p.t * star p.t + p.u * star p.u = 1 ∧
    IsDenominatorExponent p.u (N_T / 2 + 1)}

/-- For any `t, u ∈ 𝔻[ω]` with `t t* + u u* = 1`, if `u` has denominator exponent `k`, then `t`
also has denominator exponent `k`. -/
theorem isDenominatorExponent_of_norm_sum_one {t u : ℂ} {k : ℕ}
    (ht : t ∈ ringDOmega) (hu : IsDenominatorExponent u k)
    (hsum : t * star t + u * star u = 1) :
    IsDenominatorExponent t k := by
  obtain ⟨m, hm⟩ := exists_isDenominatorExponent ht
  suffices hstep : ∀ d : ℕ, IsDenominatorExponent t (k + d) → IsDenominatorExponent t k by
    rcases le_or_gt m k with hle | hgt
    · exact hm.mono hle
    · exact hstep (m - k) (by rwa [Nat.add_sub_of_le hgt.le])
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
      intro hsucc
      apply ih
      refine ⟨ht, ?_⟩
      obtain ⟨A₁, B₁, C₁, D₁, hT⟩ := hsucc.2
      rw [← Nat.add_assoc] at hT
      obtain ⟨A₂, B₂, C₂, D₂, hU⟩ := hu.2
      have hT_norm : (((Real.sqrt ((2 : ℝ) ^ (k + d + 1)) : ℝ) : ℂ) * t *
          star (((Real.sqrt ((2 : ℝ) ^ (k + d + 1)) : ℝ) : ℂ) * t)).re =
          ((A₁ ^ 2 + B₁ ^ 2 + C₁ ^ 2 + D₁ ^ 2 : ℤ) : ℝ) +
            (((C₁ - A₁) * D₁ + (C₁ + A₁) * B₁ : ℤ) : ℝ) * Real.sqrt 2 := by
        rw [hT]
        have h := evalCoeff_mul_star_re (A₁ : ℝ) (B₁ : ℝ) (C₁ : ℝ) (D₁ : ℝ)
        simpa only [evalCoeff, Complex.ofReal_intCast, Int.cast_add, Int.cast_sub, Int.cast_mul,
          Int.cast_pow] using h
      have hU_norm : (((Real.sqrt ((2 : ℝ) ^ k) : ℝ) : ℂ) * u *
          star (((Real.sqrt ((2 : ℝ) ^ k) : ℝ) : ℂ) * u)).re =
          ((A₂ ^ 2 + B₂ ^ 2 + C₂ ^ 2 + D₂ ^ 2 : ℤ) : ℝ) +
            (((C₂ - A₂) * D₂ + (C₂ + A₂) * B₂ : ℤ) : ℝ) * Real.sqrt 2 := by
        rw [hU]
        have h := evalCoeff_mul_star_re (A₂ : ℝ) (B₂ : ℝ) (C₂ : ℝ) (D₂ : ℝ)
        simpa only [evalCoeff, Complex.ofReal_intCast, Int.cast_add, Int.cast_sub, Int.cast_mul,
          Int.cast_pow] using h
      have hscale_re : ∀ (n : ℕ) (z : ℂ),
          (((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) * z *
            star (((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) * z)).re =
          (2 : ℝ) ^ n * (z * star z).re := by
        intro n z
        rw [star_mul, Complex.star_def, Complex.conj_ofReal]
        have h1 : ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) * z *
            ((starRingEnd ℂ) z * ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)) =
            (((2 : ℝ) ^ n : ℝ) : ℂ) * (z * (starRingEnd ℂ) z) := by
          have hsq : ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) =
              (((2 : ℝ) ^ n : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
          linear_combination (z * (starRingEnd ℂ) z) * hsq
        rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hre_sum : (t * star t).re + (u * star u).re = 1 := by
        have h := congrArg Complex.re hsum
        simpa using h
      rw [hscale_re] at hT_norm hU_norm
      have hcomb :
          (((A₁ ^ 2 + B₁ ^ 2 + C₁ ^ 2 + D₁ ^ 2 : ℤ) +
              (2 : ℤ) ^ (d + 1) * (A₂ ^ 2 + B₂ ^ 2 + C₂ ^ 2 + D₂ ^ 2) -
              (2 : ℤ) ^ (k + d + 1) : ℤ) : ℝ) +
          ((((C₁ - A₁) * D₁ + (C₁ + A₁) * B₁ : ℤ) +
              (2 : ℤ) ^ (d + 1) * ((C₂ - A₂) * D₂ + (C₂ + A₂) * B₂) : ℤ) : ℝ) * Real.sqrt 2 =
                0 := by
        have hpow : (2 : ℝ) ^ (k + d + 1) = (2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ k := by
          rw [← pow_add]; congr 1; omega
        push_cast at hT_norm hU_norm ⊢
        linear_combination -hT_norm - (2 : ℝ) ^ (d + 1) * hU_norm +
          (2 : ℝ) ^ (k + d + 1) * hre_sum - (u * star u).re * hpow
      have hrat := rat_add_mul_sqrt_two_eq_zero
        (p := ((A₁ ^ 2 + B₁ ^ 2 + C₁ ^ 2 + D₁ ^ 2 : ℤ) +
          (2 : ℤ) ^ (d + 1) * (A₂ ^ 2 + B₂ ^ 2 + C₂ ^ 2 + D₂ ^ 2) - (2 : ℤ) ^ (k + d + 1) : ℤ))
        (q := (((C₁ - A₁) * D₁ + (C₁ + A₁) * B₁ : ℤ) +
          (2 : ℤ) ^ (d + 1) * ((C₂ - A₂) * D₂ + (C₂ + A₂) * B₂) : ℤ))
        (by simpa using hcomb)
      have hp_int : A₁ ^ 2 + B₁ ^ 2 + C₁ ^ 2 + D₁ ^ 2 +
          (2 : ℤ) ^ (d + 1) * (A₂ ^ 2 + B₂ ^ 2 + C₂ ^ 2 + D₂ ^ 2) - (2 : ℤ) ^ (k + d + 1) = 0 := by
        exact_mod_cast hrat.1
      have hq_int : (C₁ - A₁) * D₁ + (C₁ + A₁) * B₁ +
          (2 : ℤ) ^ (d + 1) * ((C₂ - A₂) * D₂ + (C₂ + A₂) * B₂) = 0 := by
        exact_mod_cast hrat.2
      have heven1 : (A₁ ^ 2 + B₁ ^ 2 + C₁ ^ 2 + D₁ ^ 2) % 2 = 0 := by
        have h1 : A₁ ^ 2 + B₁ ^ 2 + C₁ ^ 2 + D₁ ^ 2 =
            2 * ((2 : ℤ) ^ (k + d) - (2 : ℤ) ^ d * (A₂ ^ 2 + B₂ ^ 2 + C₂ ^ 2 + D₂ ^ 2)) := by
          rw [pow_succ (2 : ℤ) d, pow_succ (2 : ℤ) (k + d)] at hp_int
          linarith
        omega
      have heven2 : ((C₁ - A₁) * D₁ + (C₁ + A₁) * B₁) % 2 = 0 := by
        have h1 : (C₁ - A₁) * D₁ + (C₁ + A₁) * B₁ =
            2 * (-((2 : ℤ) ^ d * ((C₂ - A₂) * D₂ + (C₂ + A₂) * B₂))) := by
          rw [pow_succ (2 : ℤ) d] at hq_int
          linarith
        omega
      have hparity : (A₁ + C₁) % 2 = 0 ∧ (B₁ + D₁) % 2 = 0 := by
        have hsq_mod : ∀ x : ℤ, x ^ 2 % 2 = x % 2 := fun x => by
          have : x % 2 = 0 ∨ x % 2 = 1 := Int.emod_two_eq_zero_or_one x
          rcases this with h | h <;> simp [sq, Int.mul_emod, h]
        have hAC : (A₁ + C₁) % 2 = 0 ∨ (A₁ + C₁) % 2 = 1 := Int.emod_two_eq_zero_or_one _
        have hBD : (B₁ + D₁) % 2 = 0 ∨ (B₁ + D₁) % 2 = 1 := Int.emod_two_eq_zero_or_one _
        have hsum_mod : (A₁ + B₁ + C₁ + D₁) % 2 = 0 := by
          have := hsq_mod A₁; have := hsq_mod B₁; have := hsq_mod C₁; have := hsq_mod D₁
          omega
        have hprod_mod : ((A₁ + C₁) * (B₁ + D₁)) % 2 = 0 := by
          rw [show (A₁ + C₁) * (B₁ + D₁) =
            ((C₁ - A₁) * D₁ + (C₁ + A₁) * B₁) + 2 * (A₁ * D₁) by ring]
          omega
        rcases hAC with h1 | h1 <;> rcases hBD with h2 | h2
        · exact ⟨h1, h2⟩
        · omega
        · omega
        · have : ((A₁ + C₁) * (B₁ + D₁)) % 2 = 1 := by
            rw [Int.mul_emod, h1, h2]
            norm_num
          omega
      refine ⟨(B₁ - D₁) / 2, (C₁ + A₁) / 2, (D₁ + B₁) / 2, (C₁ - A₁) / 2, ?_⟩
      have hdiv1 : 2 * ((B₁ - D₁) / 2) = B₁ - D₁ := by omega
      have hdiv2 : 2 * ((C₁ + A₁) / 2) = C₁ + A₁ := by omega
      have hdiv3 : 2 * ((D₁ + B₁) / 2) = D₁ + B₁ := by omega
      have hdiv4 : 2 * ((C₁ - A₁) / 2) = C₁ - A₁ := by omega
      have hsqrt_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
        intro h0
        have h0' : Real.sqrt 2 = 0 := Complex.ofReal_eq_zero.mp h0
        linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
      apply mul_left_cancel₀ hsqrt_ne
      have hL : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt ((2 : ℝ) ^ (k + d)) : ℝ) : ℂ) * t) =
          ((Real.sqrt ((2 : ℝ) ^ (k + d + 1)) : ℝ) : ℂ) * t := by
        rw [← mul_assoc, sqrt_two_pow_eq (k + d), sqrt_two_pow_eq (k + d + 1), pow_succ']
      rw [hL, hT, sqrt_two_eq_omega_sub_cube]
      have h4 : omega ^ 4 = -1 := omega_pow_four
      have h5 : omega ^ 5 = -omega := by rw [pow_succ, h4]; ring
      have h6 : omega ^ 6 = -omega ^ 2 := by
        rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, h4]; ring
      have hc1 : (2 : ℂ) * (((B₁ - D₁) / 2 : ℤ) : ℂ) = (B₁ : ℂ) - (D₁ : ℂ) := by
        exact_mod_cast hdiv1
      have hc2 : (2 : ℂ) * (((C₁ + A₁) / 2 : ℤ) : ℂ) = (C₁ : ℂ) + (A₁ : ℂ) := by
        exact_mod_cast hdiv2
      have hc3 : (2 : ℂ) * (((D₁ + B₁) / 2 : ℤ) : ℂ) = (D₁ : ℂ) + (B₁ : ℂ) := by
        exact_mod_cast hdiv3
      have hc4 : (2 : ℂ) * (((C₁ - A₁) / 2 : ℤ) : ℂ) = (C₁ : ℂ) - (A₁ : ℂ) := by
        exact_mod_cast hdiv4
      linear_combination
        -(omega ^ 3 / 2) * (hc2 - hc4) - (omega ^ 2 / 2) * (hc3 + hc1) -
        (omega / 2) * (hc4 + hc2) - (1 / 2) * (hc3 - hc1) +
        (((B₁ - D₁) / 2 : ℤ) : ℂ) * h6 +
        (((C₁ + A₁) / 2 : ℤ) : ℂ) * h5 +
        ((((D₁ + B₁) / 2 : ℤ) : ℂ) - (((B₁ - D₁) / 2 : ℤ) : ℂ)) * h4

/-- `FeasiblePairs N_T` is always nonempty (contains `(0, 1)`, `(0, -1)`, `(0, i)`, `(0, -i)`). -/
theorem feasiblePairs_nonempty (N_T : ℕ) : (FeasiblePairs N_T).Nonempty := by
  refine ⟨⟨0, 1⟩, ringDOmega.zero_mem, ringDOmega.one_mem, by simp, ?_⟩
  have h1 : IsDenominatorExponent 1 0 := ⟨ringDOmega.one_mem, by simp [ringZOmega.one_mem]⟩
  exact h1.mono (Nat.zero_le _)

/-- `FeasiblePairs N_T` is finite for every `T`-count budget `N_T`. -/
theorem feasiblePairs_finite (N_T : ℕ) : (FeasiblePairs N_T).Finite := by
  let k : ℕ := N_T / 2 + 1
  let M : ℤ := (2 : ℤ) ^ k
  let B : Finset ℤ := Finset.Icc (-M) M
  let box : Finset (((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ))) :=
    ((B ×ˢ B) ×ˢ (B ×ˢ B)) ×ˢ ((B ×ˢ B) ×ˢ (B ×ˢ B))
  let decode : (((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ))) → SynthPair := fun q =>
    let s : ℂ := ((Real.sqrt ((2 : ℝ) ^ k) : ℝ) : ℂ)⁻¹
    ⟨s * evalCoeff q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2,
     s * evalCoeff q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2⟩
  refine (box.finite_toSet.image decode).subset ?_
  intro p hp
  obtain ⟨htD, huD, hsum, huExp⟩ := hp
  have htExp : IsDenominatorExponent p.t k :=
    isDenominatorExponent_of_norm_sum_one htD huExp hsum
  obtain ⟨A₁, B₁, C₁, D₁, hT⟩ := htExp.2
  obtain ⟨A₂, B₂, C₂, D₂, hU⟩ := huExp.2
  have hscale_re : ∀ z : ℂ,
      (((Real.sqrt ((2 : ℝ) ^ k) : ℝ) : ℂ) * z *
        star (((Real.sqrt ((2 : ℝ) ^ k) : ℝ) : ℂ) * z)).re =
      (2 : ℝ) ^ k * (z * star z).re := by
    intro z
    rw [star_mul, Complex.star_def, Complex.conj_ofReal]
    have h1 : ((Real.sqrt ((2 : ℝ) ^ k) : ℝ) : ℂ) * z *
        ((starRingEnd ℂ) z * ((Real.sqrt ((2 : ℝ) ^ k) : ℝ) : ℂ)) =
        (((2 : ℝ) ^ k : ℝ) : ℂ) * (z * (starRingEnd ℂ) z) := by
      have hsq : ((Real.sqrt ((2 : ℝ) ^ k) : ℝ) : ℂ) * ((Real.sqrt ((2 : ℝ) ^ k) : ℝ) : ℂ) =
          (((2 : ℝ) ^ k : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      linear_combination (z * (starRingEnd ℂ) z) * hsq
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hT_norm : (2 : ℝ) ^ k * (p.t * star p.t).re =
      ((A₁ ^ 2 + B₁ ^ 2 + C₁ ^ 2 + D₁ ^ 2 : ℤ) : ℝ) +
        (((C₁ - A₁) * D₁ + (C₁ + A₁) * B₁ : ℤ) : ℝ) * Real.sqrt 2 := by
    rw [← hscale_re p.t, hT]
    have h := evalCoeff_mul_star_re (A₁ : ℝ) (B₁ : ℝ) (C₁ : ℝ) (D₁ : ℝ)
    simpa only [evalCoeff, Complex.ofReal_intCast, Int.cast_add, Int.cast_sub, Int.cast_mul,
      Int.cast_pow] using h
  have hU_norm : (2 : ℝ) ^ k * (p.u * star p.u).re =
      ((A₂ ^ 2 + B₂ ^ 2 + C₂ ^ 2 + D₂ ^ 2 : ℤ) : ℝ) +
        (((C₂ - A₂) * D₂ + (C₂ + A₂) * B₂ : ℤ) : ℝ) * Real.sqrt 2 := by
    rw [← hscale_re p.u, hU]
    have h := evalCoeff_mul_star_re (A₂ : ℝ) (B₂ : ℝ) (C₂ : ℝ) (D₂ : ℝ)
    simpa only [evalCoeff, Complex.ofReal_intCast, Int.cast_add, Int.cast_sub, Int.cast_mul,
      Int.cast_pow] using h
  have hre_sum : (p.t * star p.t).re + (p.u * star p.u).re = 1 := by
    have h := congrArg Complex.re hsum
    simpa using h
  have hcomb :
      ((((A₁ ^ 2 + B₁ ^ 2 + C₁ ^ 2 + D₁ ^ 2 : ℤ) +
          (A₂ ^ 2 + B₂ ^ 2 + C₂ ^ 2 + D₂ ^ 2) - M : ℤ) : ℚ) : ℝ) +
      (((((C₁ - A₁) * D₁ + (C₁ + A₁) * B₁ : ℤ) +
          ((C₂ - A₂) * D₂ + (C₂ + A₂) * B₂) : ℤ) : ℚ) : ℝ) * Real.sqrt 2 = 0 := by
    dsimp only [M]
    push_cast at hT_norm hU_norm ⊢
    linear_combination -hT_norm - hU_norm + (2 : ℝ) ^ k * hre_sum
  have hrat := rat_add_mul_sqrt_two_eq_zero hcomb
  have hsum_sq : A₁ ^ 2 + B₁ ^ 2 + C₁ ^ 2 + D₁ ^ 2 +
      (A₂ ^ 2 + B₂ ^ 2 + C₂ ^ 2 + D₂ ^ 2) = M := by
    have h1 : (A₁ ^ 2 + B₁ ^ 2 + C₁ ^ 2 + D₁ ^ 2 : ℤ) +
        (A₂ ^ 2 + B₂ ^ 2 + C₂ ^ 2 + D₂ ^ 2) - M = 0 := by exact_mod_cast hrat.1
    omega
  have hbound : ∀ x : ℤ, x ^ 2 ≤ M → x ∈ B := by
    intro x hx
    rw [Finset.mem_Icc]
    have hM0 : 0 ≤ M := by positivity
    constructor <;> nlinarith
  have hsq_le : ∀ x : ℤ, x ^ 2 ≤ A₁ ^ 2 + B₁ ^ 2 + C₁ ^ 2 + D₁ ^ 2 +
      (A₂ ^ 2 + B₂ ^ 2 + C₂ ^ 2 + D₂ ^ 2) → x ∈ B := fun x hx =>
    hbound x (hx.trans hsum_sq.le)
  have hmem : (((A₁, B₁), (C₁, D₁)), ((A₂, B₂), (C₂, D₂))) ∈ box := by
    simp only [box, Finset.mem_product]
    refine ⟨⟨⟨hsq_le A₁ (by nlinarith), hsq_le B₁ (by nlinarith)⟩,
      ⟨hsq_le C₁ (by nlinarith), hsq_le D₁ (by nlinarith)⟩⟩,
      ⟨⟨hsq_le A₂ (by nlinarith), hsq_le B₂ (by nlinarith)⟩,
      ⟨hsq_le C₂ (by nlinarith), hsq_le D₂ (by nlinarith)⟩⟩⟩
  refine ⟨(((A₁, B₁), (C₁, D₁)), ((A₂, B₂), (C₂, D₂))), hmem, ?_⟩
  have hs_ne : ((Real.sqrt ((2 : ℝ) ^ k) : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have h0' : Real.sqrt ((2 : ℝ) ^ k) = 0 := Complex.ofReal_eq_zero.mp h0
    linarith [Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
  ext
  · dsimp only [decode]
    have hT' : evalCoeff (A₁ : ℝ) (B₁ : ℝ) (C₁ : ℝ) (D₁ : ℝ) =
        ((Real.sqrt ((2 : ℝ) ^ k) : ℝ) : ℂ) * p.t := by
      simpa only [evalCoeff, Complex.ofReal_intCast] using hT.symm
    rw [hT', ← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
  · dsimp only [decode]
    have hU' : evalCoeff (A₂ : ℝ) (B₂ : ℝ) (C₂ : ℝ) (D₂ : ℝ) =
        ((Real.sqrt ((2 : ℝ) ^ k) : ℝ) : ℂ) * p.u := by
      simpa only [evalCoeff, Complex.ofReal_intCast] using hU.symm
    rw [hU', ← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]

/-- For every angle `θ` and `T`-count budget `N_T`, there exists a feasible pair with
operator-norm error strictly less than `2` (in fact `≤ √2 < 2`, achieved on `{±1, ±i}`). -/
theorem exists_feasiblePair_error_lt_two (θ : ℝ) (N_T : ℕ) :
    ∃ p ∈ FeasiblePairs N_T, ‖synthMatrix p.t p.u - rzGate θ‖ < 2 := by
  set z : ℂ := Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
  have hnorm : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.norm_exp_ofReal_mul_I (θ / 2)
    have hz : z = Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
      dsimp only [z]; congr 1; ring
    rw [hz]
    have hsq : ‖Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
    simpa [sq] using hsq
  have hpos : 0 < z.re ∨ 0 < -z.re ∨ 0 < z.im ∨ 0 < -z.im := by
    by_contra h
    push Not at h
    have hr : z.re = 0 := le_antisymm h.1 (by linarith [h.2.1])
    have hi : z.im = 0 := le_antisymm h.2.2.1 (by linarith [h.2.2.2])
    rw [hr, hi] at hnorm
    norm_num at hnorm
  have hmk : ∀ u : ℂ, u ∈ ringZOmega → u * star u = 1 → 0 < (u * z).re →
      ∃ p ∈ FeasiblePairs N_T, ‖synthMatrix p.t p.u - rzGate θ‖ < 2 := by
    intro u huZ hunorm hre
    have huD : u ∈ ringDOmega := ringZOmega_le_ringDOmega huZ
    have huExp0 : IsDenominatorExponent u 0 := ⟨huD, by simpa using huZ⟩
    have hpair : (⟨0, u⟩ : SynthPair) ∈ FeasiblePairs N_T :=
      ⟨ringDOmega.zero_mem, huD, by simpa using hunorm, huExp0.mono (Nat.zero_le _)⟩
    refine ⟨⟨0, u⟩, hpair, ?_⟩
    rw [l2_opNorm_synthMatrix_sub_rzGate (by simpa using hunorm) θ]
    have hlt : 2 * (1 - (u * z).re) < 4 := by linarith
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have hle : (u * z).re ≤ 1 := by
      calc
        (u * z).re ≤ ‖u * z‖ := Complex.re_le_norm _
        _ = ‖u‖ * ‖z‖ := norm_mul _ _
        _ = 1 := by
            have hu1 : ‖u‖ = 1 := by
              have h1 := congrArg Complex.re hunorm
              simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
                Complex.normSq_eq_norm_sq, Complex.one_re] at h1
              nlinarith [norm_nonneg u]
            have hz1 : ‖z‖ = 1 := by
              have hz : z = Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
                dsimp only [z]; congr 1; ring
              rw [hz, Complex.norm_exp_ofReal_mul_I]
            rw [hu1, hz1, mul_one]
    have hsqrt_lt : Real.sqrt (2 * (1 - (u * z).re)) < Real.sqrt 4 :=
      Real.sqrt_lt_sqrt (by linarith) hlt
    linarith [hsqrt_lt, h4]
  rcases hpos with h1 | h2 | h3 | h4
  · exact hmk 1 ringZOmega.one_mem (by simp) (by simpa using h1)
  · exact hmk (-1) (ringZOmega.neg_mem ringZOmega.one_mem) (by simp) (by simpa using h2)
  · exact hmk (-Complex.I) (ringZOmega.neg_mem I_mem_ringZOmega)
      (by simp [Complex.conj_I])
      (by simpa [Complex.mul_re] using h3)
  · exact hmk Complex.I I_mem_ringZOmega (by simp [Complex.conj_I])
      (by simpa [Complex.mul_re] using h4)

/-- Candidate set `𝕌_cand` of Algorithm 1 (`main.tex:710-711`) under the repaired `+iθ/2` sign:
feasible pairs `(t, u) ∈ FeasiblePairs N_T` satisfying `Re(u e^{iθ/2}) ≥ 1 - ε̃² / 2`. -/
def candidateSet (θ : ℝ) (N_T : ℕ) (ε_tilde : ℝ) : Set SynthPair :=
  {p ∈ FeasiblePairs N_T |
    1 - ε_tilde ^ 2 / 2 ≤ (p.u * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))).re}

/-- `candidateSet θ N_T ε_tilde` is finite. -/
theorem candidateSet_finite (θ : ℝ) (N_T : ℕ) (ε_tilde : ℝ) :
    (candidateSet θ N_T ε_tilde).Finite :=
  (feasiblePairs_finite N_T).subset (fun _ hp => hp.1)

/-- For `ε̃ ≥ 0`, membership in `candidateSet θ N_T ε̃` is equivalent to feasibility plus
`‖U(t, u) - R_z(θ)‖ ≤ ε̃`. -/
theorem mem_candidateSet_iff {θ : ℝ} {N_T : ℕ} {ε_tilde : ℝ} (hε : 0 ≤ ε_tilde) {p : SynthPair} :
    p ∈ candidateSet θ N_T ε_tilde ↔
      p ∈ FeasiblePairs N_T ∧ ‖synthMatrix p.t p.u - rzGate θ‖ ≤ ε_tilde := by
  constructor
  · rintro ⟨hp, hre⟩
    exact ⟨hp, (l2_opNorm_synthMatrix_sub_rzGate_le_iff hp.2.2.1 θ hε).mpr hre⟩
  · rintro ⟨hp, hle⟩
    exact ⟨hp, (l2_opNorm_synthMatrix_sub_rzGate_le_iff hp.2.2.1 θ hε).mp hle⟩

/-- Termination of Algorithm 1's error-estimate doubling loop (`ε̃ ← 2 ε̃`, `main.tex:712`):
for any initial `ε̃ > 0`, some power `2^m ε̃` yields a nonempty candidate set. -/
theorem exists_doubling_step_nonempty (θ : ℝ) (N_T : ℕ) {ε_tilde : ℝ} (hε : 0 < ε_tilde) :
    ∃ m : ℕ, (candidateSet θ N_T ((2 : ℝ) ^ m * ε_tilde)).Nonempty := by
  obtain ⟨p, hp, hlt⟩ := exists_feasiblePair_error_lt_two θ N_T
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε_tilde)
  have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m * ε_tilde := by
    have hpow : (m : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    have h1 : 2 < (m : ℝ) * ε_tilde := (div_lt_iff₀ hε).mp hm
    nlinarith
  refine ⟨m, p, (mem_candidateSet_iff (by positivity)).mpr ⟨hp, hlt.le.trans h2m⟩⟩

/-- Number of doubling iterations performed by Algorithm 1 (`main.tex:712`). -/
noncomputable def doublingSteps (θ : ℝ) (N_T : ℕ) {ε_tilde : ℝ} (hε : 0 < ε_tilde) : ℕ := by
  classical
  exact Nat.find (exists_doubling_step_nonempty θ N_T hε)

/-- Effective search radius `2^m ε̃` after the doubling loop terminates (`main.tex:712`). -/
noncomputable def finalEstimate (θ : ℝ) (N_T : ℕ) {ε_tilde : ℝ} (hε : 0 < ε_tilde) : ℝ :=
  (2 : ℝ) ^ (doublingSteps θ N_T hε) * ε_tilde

/-- Output pair `(t_tmp, u_tmp)` of Algorithm 1 (`\label{alg:ross}`, `main.tex:714-729`):
minimizes `‖U(t, u) - R_z(θ)‖` over the finite nonempty candidate set at `finalEstimate`. -/
noncomputable def algorithm1Output (θ : ℝ) (N_T : ℕ) {ε_tilde : ℝ} (hε : 0 < ε_tilde) :
    SynthPair := by
  classical
  have hfin := candidateSet_finite θ N_T (finalEstimate θ N_T hε)
  have hne : (candidateSet θ N_T (finalEstimate θ N_T hε)).Nonempty :=
    Nat.find_spec (exists_doubling_step_nonempty θ N_T hε)
  exact (hfin.toFinset.exists_min_image (fun p => ‖synthMatrix p.t p.u - rzGate θ‖)
    (by rwa [Set.Finite.toFinset_nonempty])).choose

/-- Correctness and optimality of Algorithm 1 (`\label{alg:ross}` and Remark "Error Estimate",
`main.tex:708-738`): for every angle `θ`, every `T`-count budget `N_T`, and every initial error
estimate `ε̃ > 0`, `algorithm1Output θ N_T hε` is feasible, satisfies the `T`-count budget `≤ N_T`,
passes the `< 2` threshold of step (i), and achieves the global minimum operator-norm error over
all of `FeasiblePairs N_T` (independently of `ε̃`). -/
theorem algorithm1_global_optimal (θ : ℝ) (N_T : ℕ) {ε_tilde : ℝ} (hε : 0 < ε_tilde) :
    let p := algorithm1Output θ N_T hε
    p ∈ FeasiblePairs N_T ∧
    tCountFromDenomExp (leastDenominatorExponent p.u) ≤ N_T ∧
    ‖synthMatrix p.t p.u - rzGate θ‖ < 2 ∧
    ∀ q ∈ FeasiblePairs N_T,
      ‖synthMatrix p.t p.u - rzGate θ‖ ≤ ‖synthMatrix q.t q.u - rzGate θ‖ := by
  classical
  set ε' : ℝ := finalEstimate θ N_T hε
  have hε'_pos : 0 < ε' := by
    dsimp only [ε', finalEstimate]
    positivity
  have hfin := candidateSet_finite θ N_T ε'
  have hne : (candidateSet θ N_T ε').Nonempty :=
    Nat.find_spec (exists_doubling_step_nonempty θ N_T hε)
  have hspec := (hfin.toFinset.exists_min_image (fun p => ‖synthMatrix p.t p.u - rzGate θ‖)
    (by rwa [Set.Finite.toFinset_nonempty])).choose_spec
  set p : SynthPair := algorithm1Output θ N_T hε
  have hp_cand : p ∈ candidateSet θ N_T ε' := hfin.mem_toFinset.mp hspec.1
  have hp_min : ∀ q ∈ candidateSet θ N_T ε',
      ‖synthMatrix p.t p.u - rzGate θ‖ ≤ ‖synthMatrix q.t q.u - rzGate θ‖ := fun q hq =>
    hspec.2 q (hfin.mem_toFinset.mpr hq)
  have hp_feas : p ∈ FeasiblePairs N_T := hp_cand.1
  have hp_le_eps : ‖synthMatrix p.t p.u - rzGate θ‖ ≤ ε' :=
    ((mem_candidateSet_iff hε'_pos.le).mp hp_cand).2
  have hglobal : ∀ q ∈ FeasiblePairs N_T,
      ‖synthMatrix p.t p.u - rzGate θ‖ ≤ ‖synthMatrix q.t q.u - rzGate θ‖ := by
    intro q hq
    by_cases hle : ‖synthMatrix q.t q.u - rzGate θ‖ ≤ ε'
    · exact hp_min q ((mem_candidateSet_iff hε'_pos.le).mpr ⟨hq, hle⟩)
    · push Not at hle
      exact hp_le_eps.trans hle.le
  obtain ⟨q₀, hq₀, hq₀_lt⟩ := exists_feasiblePair_error_lt_two θ N_T
  exact ⟨hp_feas, tCountFromDenomExp_le_of_isDenominatorExponent hp_feas.2.2.2,
    (hglobal q₀ hq₀).trans_lt hq₀_lt, hglobal⟩

/-- Existence of a global solution to Problem 1 (`main.tex:678-686`), maximizing
`Re(u e^{iθ/2})` over `FeasiblePairs N_T`. -/
theorem exists_optimal_feasiblePair (θ : ℝ) (N_T : ℕ) :
    ∃ p ∈ FeasiblePairs N_T,
      ∀ q ∈ FeasiblePairs N_T,
        (q.u * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))).re ≤
          (p.u * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))).re := by
  have hopt := algorithm1_global_optimal θ N_T (ε_tilde := 1) zero_lt_one
  refine ⟨algorithm1Output θ N_T zero_lt_one, hopt.1, fun q hq => ?_⟩
  have hle := hopt.2.2.2 q hq
  rw [l2_opNorm_synthMatrix_sub_rzGate hopt.1.2.2.1 θ,
    l2_opNorm_synthMatrix_sub_rzGate hq.2.2.1 θ] at hle
  have hsq := Real.sqrt_le_sqrt_iff (by
    have hq_le : (q.u * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))).re ≤ 1 := by
      calc
        (q.u * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))).re
          ≤ ‖q.u * Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))‖ := Complex.re_le_norm _
        _ = ‖q.u‖ * ‖Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))‖ := norm_mul _ _
        _ ≤ 1 * 1 := by
            have hu1 : ‖q.u‖ ≤ 1 := by
              have hre := congrArg Complex.re hq.2.2.1
              simp only [Complex.add_re, Complex.one_re, Complex.star_def, Complex.mul_conj,
                Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hre
              nlinarith [norm_nonneg q.u, sq_nonneg ‖q.t‖]
            have he1 : ‖Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))‖ = 1 := by
              rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
            rw [he1]
            exact mul_le_mul_of_nonneg_right hu1 zero_le_one
        _ = 1 := one_mul 1
    linarith) |>.mp hle
  linarith

end Problem1AndAlgorithm1

end Papers.arxiv_2301_04150
