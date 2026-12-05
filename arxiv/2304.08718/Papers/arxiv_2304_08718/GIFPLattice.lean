module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yansong Feng, Abderrahmane Nitaj, Yanbin
   Pan, "Generalized Implicit Factorization Problem", arXiv:2304.08718,
   https://arxiv.org/abs/2304.08718, DOI: https://doi.org/10.1007/978-3-031-53368-6_18. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08718.Coppersmith
public import Papers.arxiv_2304_08718.Exponents
public import Papers.arxiv_2304_08718.Lattice
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# GIFP Instance, Polynomial Reduction, and Lattice Construction (`arXiv:2304.08718`, Section 3)

Formalizes Section 3.1 (`main.tex:269-280`) and the lattice/polynomial construction of Section 3.2
(`main.tex:303-431`) of Feng, Nitaj, and Pan, *Generalized Implicit Factorization Problem*
(`arXiv:2304.08718`):

- **Definition (`GIFP(n, α, γ)`)** (`main.tex:275-277, 303-307, 347`): `GIFPInstance`,
  `IsFactorization`, and the symmetry swap `GIFPInstance.swap` reducing arbitrary bit positions
  `(b₁, b₂)` to `b₁ ≤ b₂`.
- **Algebraic reduction to the modular polynomial `f(x, y, z)`** (`main.tex:308-344`):
  `gifpPolyF`, `gifp_key_identity`, `gifp_f_eval`, `gifp_root_bounds`, and `gifpPoly_g`.
- **4-variable polynomials `G_{i,j}` and lower-triangular lattice matrix `B`** (`main.tex:345-431`):
  lexicographic index bijection `gifpEncode` / `gifpDecode`, distinct column monomials
  `gifpMonomial`, exact integer polynomials `gifpPolyG`, computable integer basis matrix
  `gifpBasisMatrix`, lower-triangularity (`gifpBasisMatrix_lowerTriangular`), linear independence
  (`gifpBasisMatrix_linearIndependent`), exact determinant formula (`gifpBasisMatrix_det`), and
  constructive extraction of integer polynomials `lllGifpPoly` from LLL-reduced lattice rows
  (`lllGifpPoly_eval_mod`, `lllGifpPoly_norm_eq`, `lllGifpPoly_support_card_le`).
-/

public section

namespace Papers.arxiv_2304_08718

open Cslib.Algorithms.LatticeReduction

/-! ### Definition of `GIFP(n, α, γ)` (`main.tex:275-277, 303-307`) -/

/-- A nontrivial factorization of two RSA moduli `N₁, N₂` (`main.tex:275-277`). -/
def IsFactorization (N₁ N₂ p₁' q₁' p₂' q₂' : ℕ) : Prop :=
  1 < p₁' ∧ 1 < q₁' ∧ p₁' * q₁' = N₁ ∧ 1 < p₂' ∧ 1 < q₂' ∧ p₂' * q₂' = N₂

/-- Characterization of `IsFactorization` by its six arithmetic conditions. -/
theorem isFactorization_iff (N₁ N₂ p₁' q₁' p₂' q₂' : ℕ) :
    IsFactorization N₁ N₂ p₁' q₁' p₂' q₂' ↔
      1 < p₁' ∧ 1 < q₁' ∧ p₁' * q₁' = N₁ ∧ 1 < p₂' ∧ 1 < q₂' ∧ p₂' * q₂' = N₂ := by
  rfl

/-- Swapping `(N₁, N₂)` in a nontrivial factorization yields a nontrivial factorization of
`(N₂, N₁)`. -/
theorem IsFactorization.symm {N₁ N₂ p₁' q₁' p₂' q₂' : ℕ}
    (h : IsFactorization N₁ N₂ p₁' q₁' p₂' q₂') :
    IsFactorization N₂ N₁ p₂' q₂' p₁' q₁' := by
  exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, h.1, h.2.1, h.2.2.1⟩

/-- An instance of the Generalized Implicit Factorization Problem `GIFP(n, α, γ)`
(`main.tex:275-277, 303-307, 347`): two `n`-bit odd coprime RSA moduli `N₁ = p₁ q₁` and
`N₂ = p₂ q₂`, where `q₁` and `q₂` are `a`-bit primes and `p₁, p₂` share `g` consecutive bits `M₀`
at positions `b₁` in `p₁` and `b₂` in `p₂` (not required to coincide). -/
@[ext]
structure GIFPInstance (n a g b₁ b₂ : ℕ) where
  /-- First prime factor of `N₁`. -/
  p₁ : ℕ
  /-- Second (`a`-bit) prime factor of `N₁`. -/
  q₁ : ℕ
  /-- First prime factor of `N₂`. -/
  p₂ : ℕ
  /-- Second (`a`-bit) prime factor of `N₂`. -/
  q₂ : ℕ
  /-- Shared `g`-bit block inside `p₁` and `p₂`. -/
  M₀ : ℕ
  /-- Lower `b₁` bits of `p₁` below the shared block. -/
  x₁ : ℕ
  /-- Upper bits of `p₁` above the shared block. -/
  x₂ : ℕ
  /-- Lower `b₂` bits of `p₂` below the shared block. -/
  x₃ : ℕ
  /-- Upper bits of `p₂` above the shared block. -/
  x₄ : ℕ
  /-- `p₁` is prime. -/
  hp₁ : Nat.Prime p₁
  /-- `q₁` is prime. -/
  hq₁ : Nat.Prime q₁
  /-- `p₂` is prime. -/
  hp₂ : Nat.Prime p₂
  /-- `q₂` is prime. -/
  hq₂ : Nat.Prime q₂
  /-- `N₁ = p₁ q₁` is odd (standard RSA). -/
  hodd₁ : Odd (p₁ * q₁)
  /-- `N₂ = p₂ q₂` is odd (standard RSA). -/
  hodd₂ : Odd (p₂ * q₂)
  /-- `gcd(N₁, N₂) = 1` (together with oddness, `gcd(N₂, 2 N₁) = 1`, `main.tex:347`). -/
  hcoprime : Nat.Coprime (p₁ * q₁) (p₂ * q₂)
  /-- Lower bound for `n`-bit modulus `N₁ = p₁ q₁`. -/
  hN₁_lo : 2 ^ (n - 1) ≤ p₁ * q₁
  /-- Upper bound for `n`-bit modulus `N₁ = p₁ q₁`. -/
  hN₁_hi : p₁ * q₁ < 2 ^ n
  /-- Lower bound for `n`-bit modulus `N₂ = p₂ q₂`. -/
  hN₂_lo : 2 ^ (n - 1) ≤ p₂ * q₂
  /-- Upper bound for `n`-bit modulus `N₂ = p₂ q₂`. -/
  hN₂_hi : p₂ * q₂ < 2 ^ n
  /-- Lower bound for `a`-bit prime `q₁`. -/
  hq₁_lo : 2 ^ (a - 1) ≤ q₁
  /-- Upper bound for `a`-bit prime `q₁`. -/
  hq₁_hi : q₁ < 2 ^ a
  /-- Lower bound for `a`-bit prime `q₂`. -/
  hq₂_lo : 2 ^ (a - 1) ≤ q₂
  /-- Upper bound for `a`-bit prime `q₂`. -/
  hq₂_hi : q₂ < 2 ^ a
  /-- Valid factor bit-length `a ≤ n`. -/
  ha_le : a ≤ n
  /-- `qᵢ` has positive bit-length (`1 ≤ a`). -/
  ha_pos : 1 ≤ a
  /-- Shared block `M₀` fits in `g` bits. -/
  hM₀ : M₀ < 2 ^ g
  /-- Lower bits `x₁` fit in `b₁` bits. -/
  hx₁ : x₁ < 2 ^ b₁
  /-- Lower bits `x₃` fit in `b₂` bits. -/
  hx₃ : x₃ < 2 ^ b₂
  /-- Shared block fits inside the `(n - a + 1)`-bit representation of `p₁`. -/
  hb₁_le : b₁ + g ≤ n - a + 1
  /-- Shared block fits inside the `(n - a + 1)`-bit representation of `p₂`. -/
  hb₂_le : b₂ + g ≤ n - a + 1
  /-- Bit decomposition of `p₁` (`main.tex:305`). -/
  hp₁_eq : p₁ = x₁ + M₀ * 2 ^ b₁ + x₂ * 2 ^ (b₁ + g)
  /-- Bit decomposition of `p₂` (`main.tex:305`). -/
  hp₂_eq : p₂ = x₃ + M₀ * 2 ^ b₂ + x₄ * 2 ^ (b₂ + g)

namespace GIFPInstance

variable {n a g b₁ b₂ : ℕ}

/-- First RSA modulus `N₁ = p₁ q₁`. -/
def N₁ (inst : GIFPInstance n a g b₁ b₂) : ℕ := inst.p₁ * inst.q₁

/-- Second RSA modulus `N₂ = p₂ q₂`. -/
def N₂ (inst : GIFPInstance n a g b₁ b₂) : ℕ := inst.p₂ * inst.q₂

/-- Upper bit-length `L = n - a + 1` of the prime factors `p₁, p₂`. -/
def primeBitBound (n a : ℕ) : ℕ := n - a + 1

/-- Symmetry swap exchanging `(N₁, p₁, q₁, b₁)` with `(N₂, p₂, q₂, b₂)` to enforce `b₁ ≤ b₂`
(`main.tex:303`). -/
def swap (inst : GIFPInstance n a g b₁ b₂) : GIFPInstance n a g b₂ b₁ where
  p₁ := inst.p₂
  q₁ := inst.q₂
  p₂ := inst.p₁
  q₂ := inst.q₁
  M₀ := inst.M₀
  x₁ := inst.x₃
  x₂ := inst.x₄
  x₃ := inst.x₁
  x₄ := inst.x₂
  hp₁ := inst.hp₂
  hq₁ := inst.hq₂
  hp₂ := inst.hp₁
  hq₂ := inst.hq₁
  hodd₁ := inst.hodd₂
  hodd₂ := inst.hodd₁
  hcoprime := inst.hcoprime.symm
  hN₁_lo := inst.hN₂_lo
  hN₁_hi := inst.hN₂_hi
  hN₂_lo := inst.hN₁_lo
  hN₂_hi := inst.hN₁_hi
  hq₁_lo := inst.hq₂_lo
  hq₁_hi := inst.hq₂_hi
  hq₂_lo := inst.hq₁_lo
  hq₂_hi := inst.hq₁_hi
  ha_le := inst.ha_le
  ha_pos := inst.ha_pos
  hM₀ := inst.hM₀
  hx₁ := inst.hx₃
  hx₃ := inst.hx₁
  hb₁_le := inst.hb₂_le
  hb₂_le := inst.hb₁_le
  hp₁_eq := inst.hp₂_eq
  hp₂_eq := inst.hp₁_eq

/-- `inst.swap.N₁ = inst.N₂`. -/
theorem swap_N₁ (inst : GIFPInstance n a g b₁ b₂) : inst.swap.N₁ = inst.N₂ := by
  simp [swap, N₁, N₂]

/-- `inst.swap.N₂ = inst.N₁`. -/
theorem swap_N₂ (inst : GIFPInstance n a g b₁ b₂) : inst.swap.N₂ = inst.N₁ := by
  simp [swap, N₁, N₂]

/-- Upper bound `N₁ < 2 ^ n`. -/
theorem N₁_lt (inst : GIFPInstance n a g b₁ b₂) : inst.N₁ < 2 ^ n := by
  exact inst.hN₁_hi

/-- Upper bound `N₂ < 2 ^ n`. -/
theorem N₂_lt (inst : GIFPInstance n a g b₁ b₂) : inst.N₂ < 2 ^ n := by
  exact inst.hN₂_hi

/-- Real cast `(inst.N₁ : ℝ) = (inst.p₁ : ℝ) * (inst.q₁ : ℝ)`. -/
theorem N₁_cast (inst : GIFPInstance n a g b₁ b₂) :
    (inst.N₁ : ℝ) = (inst.p₁ : ℝ) * (inst.q₁ : ℝ) := by
  rw [N₁, Nat.cast_mul]

/-- Exact quotient `inst.N₁ / inst.p₁ = inst.q₁`. -/
theorem N₁_div_p₁ (inst : GIFPInstance n a g b₁ b₂) : inst.N₁ / inst.p₁ = inst.q₁ := by
  exact Nat.mul_div_cancel_left _ inst.hp₁.pos

/-- Exact quotient `inst.N₂ / inst.q₂ = inst.p₂`. -/
theorem N₂_div_q₂ (inst : GIFPInstance n a g b₁ b₂) : inst.N₂ / inst.q₂ = inst.p₂ := by
  exact Nat.mul_div_cancel _ inst.hq₂.pos

/-- The true prime factors `(p₁, q₁, p₂, q₂)` form a valid `IsFactorization` of `(N₁, N₂)`. -/
theorem isFactorization_self (inst : GIFPInstance n a g b₁ b₂) :
    IsFactorization inst.N₁ inst.N₂ inst.p₁ inst.q₁ inst.p₂ inst.q₂ := by
  exact ⟨inst.hp₁.one_lt, inst.hq₁.one_lt, rfl, inst.hp₂.one_lt, inst.hq₂.one_lt, rfl⟩

/-- Coprimality `gcd(N₂, 2 N₁) = 1` (`main.tex:347`). -/
theorem coprime_N₂_two_mul_N₁ (inst : GIFPInstance n a g b₁ b₂) :
    Nat.Coprime inst.N₂ (2 * inst.N₁) :=
  Nat.Coprime.mul_right (Nat.coprime_two_right.mpr inst.hodd₂) inst.hcoprime.symm

/-- `N₁ > 0`. -/
theorem N₁_pos (inst : GIFPInstance n a g b₁ b₂) : 0 < inst.N₁ :=
  Nat.mul_pos inst.hp₁.pos inst.hq₁.pos

/-- `N₂ > 0`. -/
theorem N₂_pos (inst : GIFPInstance n a g b₁ b₂) : 0 < inst.N₂ :=
  Nat.mul_pos inst.hp₂.pos inst.hq₂.pos

/-- Upper bound `p₁ < 2^(n - a + 1)` deduced from `N₁ < 2^n` and `2^(a - 1) ≤ q₁`. -/
theorem p₁_lt (inst : GIFPInstance n a g b₁ b₂) : inst.p₁ < 2 ^ (n - a + 1) := by
  have h1 : inst.p₁ * 2 ^ (a - 1) < 2 ^ n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left inst.p₁ inst.hq₁_lo) inst.hN₁_hi
  have h2 : 2 ^ (n - a + 1) * 2 ^ (a - 1) = 2 ^ n := by
    rw [← pow_add]
    congr 1
    have := inst.ha_le
    have := inst.ha_pos
    omega
  rw [← h2] at h1
  exact lt_of_mul_lt_mul_right h1 (Nat.zero_le _)

/-- Upper bound `p₂ < 2^(n - a + 1)` deduced from `N₂ < 2^n` and `2^(a - 1) ≤ q₂`. -/
theorem p₂_lt (inst : GIFPInstance n a g b₁ b₂) : inst.p₂ < 2 ^ (n - a + 1) :=
  inst.swap.p₁_lt

/-- Upper bound `x₂ < 2^(n - a + 1 - b₁ - g)` on the upper unshared bits of `p₁`. -/
theorem x₂_lt (inst : GIFPInstance n a g b₁ b₂) : inst.x₂ < 2 ^ (n - a + 1 - b₁ - g) := by
  have h1 : inst.x₂ * 2 ^ (b₁ + g) < 2 ^ (n - a + 1) := by
    have hle : inst.x₂ * 2 ^ (b₁ + g) ≤ inst.p₁ := by
      rw [inst.hp₁_eq]; omega
    exact lt_of_le_of_lt hle inst.p₁_lt
  have h2 : 2 ^ (n - a + 1 - b₁ - g) * 2 ^ (b₁ + g) = 2 ^ (n - a + 1) := by
    rw [← pow_add]
    congr 1
    have := inst.hb₁_le
    omega
  rw [← h2] at h1
  exact lt_of_mul_lt_mul_right h1 (Nat.zero_le _)

/-- Upper bound `x₄ < 2^(n - a + 1 - b₂ - g)` on the upper unshared bits of `p₂`. -/
theorem x₄_lt (inst : GIFPInstance n a g b₁ b₂) : inst.x₄ < 2 ^ (n - a + 1 - b₂ - g) :=
  inst.swap.x₂_lt

/-- Lower bound `(2 : ℝ)^(n - a - 1) < p₁` deduced from `2^(n - 1) ≤ N₁ = p₁ q₁` and `q₁ < 2^a`. -/
theorem two_rpow_lt_p₁ (inst : GIFPInstance n a g b₁ b₂) (hn : 1 ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) - (a : ℝ) - 1) < (inst.p₁ : ℝ) := by
  have hlo : (2 : ℝ) ^ (n - 1) ≤ (inst.p₁ : ℝ) * (inst.q₁ : ℝ) := by
    exact_mod_cast inst.hN₁_lo
  have hhi : (inst.q₁ : ℝ) < (2 : ℝ) ^ a := by exact_mod_cast inst.hq₁_hi
  have hp1_pos : (0 : ℝ) < inst.p₁ := Nat.cast_pos.mpr inst.hp₁.pos
  have hmul : (2 : ℝ) ^ (n - 1) < (inst.p₁ : ℝ) * (2 : ℝ) ^ a :=
    lt_of_le_of_lt hlo (mul_lt_mul_of_pos_left hhi hp1_pos)
  have hpow : (2 : ℝ) ^ ((n : ℝ) - (a : ℝ) - 1) * (2 : ℝ) ^ (a : ℝ) = (2 : ℝ) ^ (n - 1) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast (2 : ℝ) (n - 1)]
    congr 1
    rw [Nat.cast_sub hn, Nat.cast_one]
    ring
  rw [← Real.rpow_natCast (2 : ℝ) a] at hmul
  have h2a : (0 : ℝ) < (2 : ℝ) ^ (a : ℝ) := by positivity
  rw [← hpow] at hmul
  exact lt_of_mul_lt_mul_right hmul h2a.le

/-- The secret integer root vector `(x₀, y₀, z₀, w₀) = (x₁ 2^{b₂ - b₁} - x₃, x₂ - x₄, q₂, p₂)`
(`main.tex:317, 345, 476`). -/
def rootVec (inst : GIFPInstance n a g b₁ b₂) : Fin 4 → ℤ :=
  ![(inst.x₁ : ℤ) * (2 : ℤ) ^ (b₂ - b₁) - (inst.x₃ : ℤ),
    (inst.x₂ : ℤ) - (inst.x₄ : ℤ),
    (inst.q₂ : ℤ),
    (inst.p₂ : ℤ)]

/-- Third coordinate `inst.rootVec 2 = (inst.q₂ : ℤ)`. -/
theorem rootVec_two (inst : GIFPInstance n a g b₁ b₂) : inst.rootVec 2 = (inst.q₂ : ℤ) := by
  simp [rootVec]

/-- Scaling bounds `(X, Y, Z, W) = (2^{b₂}, 2^{n - a + 1 - b₁ - g}, 2^a, 2^{n - a + 1})`
(`main.tex:343, 446`). -/
def bounds (n a g b₁ b₂ : ℕ) : Fin 4 → ℕ :=
  ![2 ^ b₂, 2 ^ (n - a + 1 - b₁ - g), 2 ^ a, 2 ^ (n - a + 1)]

/-- Every component of `bounds` is strictly positive. -/
theorem bounds_pos (n a g b₁ b₂ : ℕ) (i : Fin 4) : 0 < bounds n a g b₁ b₂ i := by
  fin_cases i <;> exact pow_pos (by norm_num) _

/-- Key algebraic identity eliminating the shared block `M₀` (`main.tex:308-312`):
`2^{b₂ - b₁} p₁ = p₂ + x₀ + y₀ 2^{b₂ + g}`. -/
theorem key_identity (inst : GIFPInstance n a g b₁ b₂) (hb : b₁ ≤ b₂) :
    (2 : ℤ) ^ (b₂ - b₁) * (inst.p₁ : ℤ) =
      (inst.p₂ : ℤ) + inst.rootVec 0 + inst.rootVec 1 * (2 : ℤ) ^ (b₂ + g) := by
  have hp1 : (inst.p₁ : ℤ) =
      (inst.x₁ : ℤ) + (inst.M₀ : ℤ) * (2 : ℤ) ^ b₁ + (inst.x₂ : ℤ) * (2 : ℤ) ^ (b₁ + g) := by
    exact_mod_cast inst.hp₁_eq
  have hp2 : (inst.p₂ : ℤ) =
      (inst.x₃ : ℤ) + (inst.M₀ : ℤ) * (2 : ℤ) ^ b₂ + (inst.x₄ : ℤ) * (2 : ℤ) ^ (b₂ + g) := by
    exact_mod_cast inst.hp₂_eq
  have he1 : (2 : ℤ) ^ (b₂ - b₁) * (2 : ℤ) ^ b₁ = (2 : ℤ) ^ b₂ := by
    rw [← pow_add, Nat.sub_add_cancel hb]
  have he2 : (2 : ℤ) ^ (b₂ - b₁) * (2 : ℤ) ^ (b₁ + g) = (2 : ℤ) ^ (b₂ + g) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [rootVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hp1, hp2]
  linear_combination (inst.M₀ : ℤ) * he1 + (inst.x₂ : ℤ) * he2

/-- Componentwise root bounds `|r₀ i| ≤ bounds i` (`main.tex:330-344`). -/
theorem root_bounds (inst : GIFPInstance n a g b₁ b₂) (hb : b₁ ≤ b₂) (i : Fin 4) :
    |inst.rootVec i| ≤ (bounds n a g b₁ b₂ i : ℤ) := by
  fin_cases i
  · change |(inst.x₁ : ℤ) * (2 : ℤ) ^ (b₂ - b₁) - (inst.x₃ : ℤ)| ≤ ((2 ^ b₂ : ℕ) : ℤ)
    push_cast
    have hx1 : (inst.x₁ : ℤ) * (2 : ℤ) ^ (b₂ - b₁) < (2 : ℤ) ^ b₂ := by
      have h1 : inst.x₁ * 2 ^ (b₂ - b₁) < 2 ^ b₂ := by
        calc
          inst.x₁ * 2 ^ (b₂ - b₁) < 2 ^ b₁ * 2 ^ (b₂ - b₁) :=
            Nat.mul_lt_mul_of_pos_right inst.hx₁ (pow_pos (by norm_num) _)
          _ = 2 ^ b₂ := by rw [← pow_add, Nat.add_sub_of_le hb]
      exact_mod_cast h1
    have hx3 : (inst.x₃ : ℤ) < (2 : ℤ) ^ b₂ := by exact_mod_cast inst.hx₃
    have hx1_0 : (0 : ℤ) ≤ (inst.x₁ : ℤ) * (2 : ℤ) ^ (b₂ - b₁) := by positivity
    have hx3_0 : (0 : ℤ) ≤ (inst.x₃ : ℤ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  · change |(inst.x₂ : ℤ) - (inst.x₄ : ℤ)| ≤ ((2 ^ (n - a + 1 - b₁ - g) : ℕ) : ℤ)
    push_cast
    have hx2 : (inst.x₂ : ℤ) < (2 : ℤ) ^ (n - a + 1 - b₁ - g) := by
      exact_mod_cast inst.x₂_lt
    have hx4 : (inst.x₄ : ℤ) < (2 : ℤ) ^ (n - a + 1 - b₁ - g) := by
      have hle : n - a + 1 - b₂ - g ≤ n - a + 1 - b₁ - g := by omega
      have h4 : inst.x₄ < 2 ^ (n - a + 1 - b₁ - g) :=
        lt_of_lt_of_le inst.x₄_lt (Nat.pow_le_pow_right (by norm_num) hle)
      exact_mod_cast h4
    have hx2_0 : (0 : ℤ) ≤ inst.x₂ := Nat.cast_nonneg _
    have hx4_0 : (0 : ℤ) ≤ inst.x₄ := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  · change |(inst.q₂ : ℤ)| ≤ ((2 ^ a : ℕ) : ℤ)
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast inst.hq₂_hi.le
  · change |(inst.p₂ : ℤ)| ≤ ((2 ^ (n - a + 1) : ℕ) : ℤ)
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast inst.p₂_lt.le

end GIFPInstance

/-- The modular polynomial `f(x, y, z) = x z + 2^{b₂ + g} y z + N₂` (`main.tex:317`), embedded in
`ℤ[x, y, z, w]` with variables `0 = x, 1 = y, 2 = z, 3 = w`. -/
noncomputable def gifpPolyF (N₂ C : ℕ) : MvPolynomial (Fin 4) ℤ :=
  MvPolynomial.X 0 * MvPolynomial.X 2 +
    MvPolynomial.C (C : ℤ) * MvPolynomial.X 1 * MvPolynomial.X 2 +
    MvPolynomial.C (N₂ : ℤ)

/-- Evaluation identity (`main.tex:315-317`): `f(x₀, y₀, z₀) = 2^{b₂ - b₁} p₁ q₂`. -/
theorem gifpPolyF_eval {n a g b₁ b₂ : ℕ} (inst : GIFPInstance n a g b₁ b₂) (hb : b₁ ≤ b₂) :
    MvPolynomial.eval inst.rootVec (gifpPolyF inst.N₂ (2 ^ (b₂ + g))) =
      (2 : ℤ) ^ (b₂ - b₁) * (inst.p₁ : ℤ) * (inst.q₂ : ℤ) := by
  have hk := inst.key_identity hb
  have hN2 : (inst.N₂ : ℤ) = (inst.p₂ : ℤ) * (inst.q₂ : ℤ) := by
    simp [GIFPInstance.N₂]
  have h0 : inst.rootVec 0 = (inst.x₁ : ℤ) * (2 : ℤ) ^ (b₂ - b₁) - (inst.x₃ : ℤ) := rfl
  have h1 : inst.rootVec 1 = (inst.x₂ : ℤ) - (inst.x₄ : ℤ) := rfl
  have h2 : inst.rootVec 2 = (inst.q₂ : ℤ) := rfl
  simp only [gifpPolyF, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, h0, h1, h2,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [hN2]
  rw [h0, h1] at hk
  linear_combination (inst.q₂ : ℤ) * hk.symm

/-- The 3-variable auxiliary polynomial family `g_{i,j}(x, y, z) = (y z)^j f^i M^{m - i} N₁^{t - i}`
(`main.tex:320`), embedded in `ℤ[x, y, z, w]`. -/
noncomputable def gifpPolySmallG (N₁ N₂ C M m t i j : ℕ) : MvPolynomial (Fin 4) ℤ :=
  (MvPolynomial.X 1 * MvPolynomial.X 2) ^ j * (gifpPolyF N₂ C) ^ i *
    MvPolynomial.C ((M : ℤ) ^ (m - i) * (N₁ : ℤ) ^ (t - i))

/-- Divisibility (`main.tex:323-328`): `M^m p₁^t ∣ g_{i,j}(x₀, y₀, z₀)` for `i ≤ m`. -/
theorem gifpPolySmallG_eval_mod {n a g b₁ b₂ : ℕ} (inst : GIFPInstance n a g b₁ b₂) (hb : b₁ ≤ b₂)
    {m t i j : ℕ} (hi : i ≤ m) :
    ((2 : ℤ) ^ (b₂ - b₁)) ^ m * (inst.p₁ : ℤ) ^ t ∣
      MvPolynomial.eval inst.rootVec (gifpPolySmallG inst.N₁ inst.N₂ (2 ^ (b₂ + g))
        (2 ^ (b₂ - b₁)) m t i j) := by
  simp only [gifpPolySmallG, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
    gifpPolyF_eval inst hb, Nat.cast_pow, Nat.cast_ofNat]
  have hN1 : (inst.N₁ : ℤ) = (inst.p₁ : ℤ) * (inst.q₁ : ℤ) := by simp [GIFPInstance.N₁]
  rw [hN1]
  have hm : ((2 : ℤ) ^ (b₂ - b₁)) ^ i * ((2 : ℤ) ^ (b₂ - b₁)) ^ (m - i) =
      ((2 : ℤ) ^ (b₂ - b₁)) ^ m := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  have hp : (inst.p₁ : ℤ) ^ t ∣ (inst.p₁ : ℤ) ^ (i + (t - i)) :=
    pow_dvd_pow _ (by omega)
  obtain ⟨r, hr⟩ := hp
  refine ⟨(inst.rootVec 1 * inst.rootVec 2) ^ j * (inst.q₂ : ℤ) ^ i * (inst.q₁ : ℤ) ^ (t - i) * r,
    ?_⟩
  have hpp : (inst.p₁ : ℤ) ^ i * (inst.p₁ : ℤ) ^ (t - i) = (inst.p₁ : ℤ) ^ t * r := by
    rw [← pow_add, hr]
  rw [mul_pow, mul_pow, mul_pow, mul_pow]
  calc
    inst.rootVec 1 ^ j * inst.rootVec 2 ^ j *
        (((2 : ℤ) ^ (b₂ - b₁)) ^ i * (inst.p₁ : ℤ) ^ i * (inst.q₂ : ℤ) ^ i) *
        (((2 : ℤ) ^ (b₂ - b₁)) ^ (m - i) * ((inst.p₁ : ℤ) ^ (t - i) * (inst.q₁ : ℤ) ^ (t - i)))
        = (((2 : ℤ) ^ (b₂ - b₁)) ^ i * ((2 : ℤ) ^ (b₂ - b₁)) ^ (m - i)) *
          ((inst.p₁ : ℤ) ^ i * (inst.p₁ : ℤ) ^ (t - i)) *
          (inst.rootVec 1 ^ j * inst.rootVec 2 ^ j * (inst.q₂ : ℤ) ^ i *
            (inst.q₁ : ℤ) ^ (t - i)) := by ring
    _ = ((2 : ℤ) ^ (b₂ - b₁)) ^ m * (inst.p₁ : ℤ) ^ t *
          (inst.rootVec 1 ^ j * inst.rootVec 2 ^ j * (inst.q₂ : ℤ) ^ i *
            (inst.q₁ : ℤ) ^ (t - i) * r) := by
          rw [hm, hpp]; ring

/-! ### Lexicographic Index Bijection for `0 ≤ i ≤ m, 0 ≤ j ≤ m - i` (`main.tex:354-355`) -/

/-- Row offset `∑_{r < i} (m - r + 1) = i * (2m + 3 - i) / 2` in the lexicographic ordering
of `{(i, j) | i + j ≤ m}`. -/
def gifpRowOffset (m i : ℕ) : ℕ :=
  i * (2 * m + 3 - i) / 2

private theorem two_mul_gifpRowOffset {m i : ℕ} (hi : i ≤ m + 1) :
    2 * gifpRowOffset m i = i * (2 * m + 3 - i) := by
  have h2 : 2 ∣ i * (2 * m + 3 - i) := by
    rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * m + 3 - (k + k)), by ring⟩
    · have hsub : 2 * m + 3 - (2 * k + 1) = 2 * (m + 1 - k) := by omega
      rw [hsub]
      exact ⟨(2 * k + 1) * (m + 1 - k), by ring⟩
  rw [gifpRowOffset]
  exact Nat.mul_div_cancel' h2

private theorem gifpRowOffset_succ {m i : ℕ} (hi : i ≤ m) :
    gifpRowOffset m (i + 1) = gifpRowOffset m i + (m - i + 1) := by
  have h1 := two_mul_gifpRowOffset (m := m) (i := i + 1) (by omega)
  have h2 := two_mul_gifpRowOffset (m := m) (i := i) (by omega)
  have h3 : (i + 1) * (2 * m + 3 - (i + 1)) = i * (2 * m + 3 - i) + 2 * (m - i + 1) := by
    zify [show i + 1 ≤ 2 * m + 3 by omega, show i ≤ 2 * m + 3 by omega, hi]
    ring
  omega

private theorem gifpRowOffset_end (m : ℕ) : gifpRowOffset m (m + 1) = gifpDim m := by
  have h1 := two_mul_gifpRowOffset (m := m) (i := m + 1) le_rfl
  have h2 := two_mul_gifpDim m
  have h3 : 2 * m + 3 - (m + 1) = m + 2 := by omega
  rw [h3] at h1
  omega

private theorem gifpRowOffset_mono {m i₁ i₂ : ℕ} (h12 : i₁ ≤ i₂) (h2 : i₂ ≤ m + 1) :
    gifpRowOffset m i₁ ≤ gifpRowOffset m i₂ := by
  induction i₂ with
  | zero =>
    have : i₁ = 0 := Nat.eq_zero_of_le_zero h12
    subst this; exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · have hk : i₁ ≤ k := Nat.lt_succ_iff.mp hlt
      rw [gifpRowOffset_succ (by omega)]
      exact (ih hk (by omega)).trans (Nat.le_add_right _ _)

/-- Lexicographic encoding of `(i, j)` (`i + j ≤ m`) into `0, ..., gifpDim m - 1`
(`main.tex:354-355`). -/
def gifpEncode (m i j : ℕ) : ℕ :=
  gifpRowOffset m i + j

/-- `gifpEncode m i j < gifpDim m` whenever `i + j ≤ m`. -/
theorem gifpEncode_lt {m i j : ℕ} (hij : i + j ≤ m) : gifpEncode m i j < gifpDim m := by
  rw [gifpEncode, ← gifpRowOffset_end m]
  have h1 : gifpRowOffset m i + j < gifpRowOffset m (i + 1) := by
    rw [gifpRowOffset_succ (by omega)]
    omega
  exact lt_of_lt_of_le h1 (gifpRowOffset_mono (by omega) le_rfl)

/-- Strict lexicographic monotonicity of `gifpEncode` (`main.tex:354-355`). -/
theorem gifpEncode_lt_iff {m i₁ j₁ i₂ j₂ : ℕ} (h1 : i₁ + j₁ ≤ m) (h2 : i₂ + j₂ ≤ m) :
    gifpEncode m i₁ j₁ < gifpEncode m i₂ j₂ ↔ i₁ < i₂ ∨ (i₁ = i₂ ∧ j₁ < j₂) := by
  constructor
  · intro hlt
    rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
    · exact Or.inl hi
    · exact Or.inr ⟨rfl, by simpa [gifpEncode] using hlt⟩
    · exfalso
      have hge : gifpRowOffset m (i₂ + 1) ≤ gifpRowOffset m i₁ :=
        gifpRowOffset_mono hi (by omega)
      have hstep : gifpRowOffset m i₂ + j₂ < gifpRowOffset m (i₂ + 1) := by
        rw [gifpRowOffset_succ (by omega)]; omega
      rw [gifpEncode, gifpEncode] at hlt
      omega
  · rintro (hi | ⟨rfl, hj⟩)
    · have hstep : gifpRowOffset m i₁ + j₁ < gifpRowOffset m (i₁ + 1) := by
        rw [gifpRowOffset_succ (by omega)]; omega
      have hle : gifpRowOffset m (i₁ + 1) ≤ gifpRowOffset m i₂ :=
        gifpRowOffset_mono hi (by omega)
      rw [gifpEncode, gifpEncode]
      omega
    · rw [gifpEncode, gifpEncode]; omega

/-- Recursive lexicographic decoder helper. -/
def gifpDecodeAux (m i rem : ℕ) : ℕ × ℕ :=
  if i ≤ m then
    if rem ≤ m - i then (i, rem)
    else gifpDecodeAux m (i + 1) (rem - (m - i + 1))
  else (0, 0)
termination_by m + 1 - i

/-- Lexicographic decoding from `Fin (gifpDim m)` back to `(i, j)` with `i + j ≤ m`. -/
def gifpDecode (m : ℕ) (r : Fin (gifpDim m)) : ℕ × ℕ :=
  gifpDecodeAux m 0 r.val

private theorem gifpDecodeAux_spec (m i rem : ℕ) (hi : i ≤ m)
    (hlt : gifpRowOffset m i + rem < gifpDim m) :
    let p := gifpDecodeAux m i rem
    p.1 + p.2 ≤ m ∧ gifpEncode m p.1 p.2 = gifpRowOffset m i + rem := by
  unfold gifpDecodeAux
  simp only [hi, ↓reduceIte]
  split_ifs with hrem
  · exact ⟨by omega, rfl⟩
  · have hi1 : i + 1 ≤ m := by
      by_contra hgt
      have him : i = m := by omega
      have h1 : gifpRowOffset m (m + 1) = gifpRowOffset m m + (m - m + 1) :=
        gifpRowOffset_succ le_rfl
      rw [gifpRowOffset_end] at h1
      rw [him] at hlt hrem
      omega
    have hlt' : gifpRowOffset m (i + 1) + (rem - (m - i + 1)) < gifpDim m := by
      rw [gifpRowOffset_succ hi]
      omega
    have ih := gifpDecodeAux_spec m (i + 1) (rem - (m - i + 1)) hi1 hlt'
    refine ⟨ih.1, ?_⟩
    rw [ih.2, gifpRowOffset_succ hi]
    omega
termination_by m + 1 - i

/-- Every decoded pair `(i, j) = gifpDecode m r` satisfies `i + j ≤ m`. -/
theorem gifpDecode_sum_le (m : ℕ) (r : Fin (gifpDim m)) :
    (gifpDecode m r).1 + (gifpDecode m r).2 ≤ m :=
  (gifpDecodeAux_spec m 0 r.val (Nat.zero_le m) (by simp [gifpRowOffset])).1

/-- `gifpEncode` is a left inverse to `gifpDecode`. -/
theorem gifpEncode_gifpDecode (m : ℕ) (r : Fin (gifpDim m)) :
    gifpEncode m (gifpDecode m r).1 (gifpDecode m r).2 = r.val := by
  have h := (gifpDecodeAux_spec m 0 r.val (Nat.zero_le m) (by simp [gifpRowOffset])).2
  simpa [gifpDecode, gifpRowOffset] using h

/-- `gifpDecode` is a left inverse to `gifpEncode`. -/
theorem gifpDecode_gifpEncode {m i j : ℕ} (hij : i + j ≤ m) :
    gifpDecode m ⟨gifpEncode m i j, gifpEncode_lt hij⟩ = (i, j) := by
  set p := gifpDecode m ⟨gifpEncode m i j, gifpEncode_lt hij⟩
  have hp_le : p.1 + p.2 ≤ m := gifpDecode_sum_le m _
  have hp_eq : gifpEncode m p.1 p.2 = gifpEncode m i j := gifpEncode_gifpDecode m _
  rcases lt_trichotomy p.1 i with hlt | heq | hgt
  · have : gifpEncode m p.1 p.2 < gifpEncode m i j :=
      (gifpEncode_lt_iff hp_le hij).mpr (Or.inl hlt)
    omega
  · have hj : p.2 = j := by
      rw [heq, gifpEncode, gifpEncode] at hp_eq
      omega
    exact Prod.ext heq hj
  · have : gifpEncode m i j < gifpEncode m p.1 p.2 :=
      (gifpEncode_lt_iff hij hp_le).mpr (Or.inl hgt)
    omega

/-- Strict order characterization on `Fin (gifpDim m)` via `gifpDecode`. -/
theorem fin_lt_iff_gifpDecode {m : ℕ} (r c : Fin (gifpDim m)) :
    r < c ↔ (gifpDecode m r).1 < (gifpDecode m c).1 ∨
      ((gifpDecode m r).1 = (gifpDecode m c).1 ∧ (gifpDecode m r).2 < (gifpDecode m c).2) := by
  rw [Fin.lt_def, ← gifpEncode_gifpDecode m r, ← gifpEncode_gifpDecode m c,
    gifpEncode_lt_iff (gifpDecode_sum_le m r) (gifpDecode_sum_le m c)]

/-- Re-indexing a sum over `Fin (gifpDim m)` as the double sum `∑_{i=0}^m ∑_{j=0}^{m-i}`. -/
theorem sum_fin_gifpDim {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → ℕ → M) :
    (∑ r : Fin (gifpDim m), f (gifpDecode m r).1 (gifpDecode m r).2) =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m - i + 1), f i j := by
  trans ∑ p ∈ (Finset.range (m + 1)).sigma (fun i => Finset.range (m - i + 1)), f p.1 p.2
  · refine Finset.sum_bij (fun r _ => (⟨(gifpDecode m r).1, (gifpDecode m r).2⟩ : Σ _ : ℕ, ℕ))
      ?_ ?_ ?_ (fun _ _ => rfl)
    · intro r _
      have hle := gifpDecode_sum_le m r
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
      dsimp only
      exact ⟨by omega, by omega⟩
    · intro r₁ _ r₂ _ h
      have h1 : (gifpDecode m r₁).1 = (gifpDecode m r₂).1 := congrArg Sigma.fst h
      have h2 : (gifpDecode m r₁).2 = (gifpDecode m r₂).2 := eq_of_heq (Sigma.mk.inj h).2
      apply Fin.ext
      rw [← gifpEncode_gifpDecode m r₁, ← gifpEncode_gifpDecode m r₂, h1, h2]
    · rintro ⟨i, j⟩ hp
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
      dsimp only at hp
      have hij : i + j ≤ m := by omega
      refine ⟨⟨gifpEncode m i j, gifpEncode_lt hij⟩, Finset.mem_univ _, ?_⟩
      rw [gifpDecode_gifpEncode hij]
  · exact Finset.sum_sigma _ _ (fun p : Σ _ : ℕ, ℕ => f p.1 p.2)

/-- Multiplicative re-indexing of a product over `Fin (gifpDim m)` as
`∏_{i=0}^m ∏_{j=0}^{m-i}`. -/
theorem prod_fin_gifpDim {M : Type*} [CommMonoid M] (m : ℕ) (f : ℕ → ℕ → M) :
    (∏ r : Fin (gifpDim m), f (gifpDecode m r).1 (gifpDecode m r).2) =
      ∏ i ∈ Finset.range (m + 1), ∏ j ∈ Finset.range (m - i + 1), f i j := by
  trans ∏ p ∈ (Finset.range (m + 1)).sigma (fun i => Finset.range (m - i + 1)), f p.1 p.2
  · refine Finset.prod_bij (fun r _ => (⟨(gifpDecode m r).1, (gifpDecode m r).2⟩ : Σ _ : ℕ, ℕ))
      ?_ ?_ ?_ (fun _ _ => rfl)
    · intro r _
      have hle := gifpDecode_sum_le m r
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
      dsimp only
      exact ⟨by omega, by omega⟩
    · intro r₁ _ r₂ _ h
      have h1 : (gifpDecode m r₁).1 = (gifpDecode m r₂).1 := congrArg Sigma.fst h
      have h2 : (gifpDecode m r₁).2 = (gifpDecode m r₂).2 := eq_of_heq (Sigma.mk.inj h).2
      apply Fin.ext
      rw [← gifpEncode_gifpDecode m r₁, ← gifpEncode_gifpDecode m r₂, h1, h2]
    · rintro ⟨i, j⟩ hp
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
      dsimp only at hp
      have hij : i + j ≤ m := by omega
      refine ⟨⟨gifpEncode m i j, gifpEncode_lt hij⟩, Finset.mem_univ _, ?_⟩
      rw [gifpDecode_gifpEncode hij]
  · exact Finset.prod_sigma _ _ (fun p : Σ _ : ℕ, ℕ => f p.1 p.2)

/-! ### Column Monomials, 4-Variable Polynomials `G_{i,j}`, and Lattice Matrix `B` -/

/-- The column monomial `x^i y^j z^{i + j - min(s, i + j)} w^{s - min(s, i + j)}`
(`main.tex:355`). -/
noncomputable def gifpMonomial (s i j : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![i, j, i + j - min s (i + j), s - min s (i + j)]

/-- Evaluation of `gifpMonomial s i j` at each coordinate. -/
theorem gifpMonomial_apply (s i j : ℕ) (k : Fin 4) :
    gifpMonomial s i j k = ![i, j, i + j - min s (i + j), s - min s (i + j)] k := by
  simp [gifpMonomial]

/-- Distinct pairs `(i, j)` yield distinct column monomials `gifpMonomial s i j`. -/
theorem gifpMonomial_injective (s : ℕ) {i₁ j₁ i₂ j₂ : ℕ}
    (h : gifpMonomial s i₁ j₁ = gifpMonomial s i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp only [gifpMonomial_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact ⟨h0, h1⟩

/-- The scaling factor `X^i Y^j Z^{i+j-min(s, i+j)} W^{s-min(s, i+j)}` attached to column
`(i, j)` (`main.tex:353, 394-405`). -/
def colScale (X Y Z W s i j : ℕ) : ℕ :=
  X ^ i * Y ^ j * Z ^ (i + j - min s (i + j)) * W ^ (s - min s (i + j))

/-- `colScale` is strictly positive whenever `X, Y, Z, W > 0`. -/
theorem colScale_pos {X Y Z W : ℕ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (hW : 0 < W)
    (s i j : ℕ) : 0 < colScale X Y Z W s i j := by
  rw [colScale]
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hX _) (pow_pos hY _)) (pow_pos hZ _))
    (pow_pos hW _)

/-- Evaluating the scaling product `∏ k, (![X, Y, Z, W] k)^{e k}` at `e = gifpMonomial s i j`
yields `colScale X Y Z W s i j`. -/
theorem prod_bounds_gifpMonomial (X Y Z W s i j : ℕ) :
    (∏ k : Fin 4, (![X, Y, Z, W] k : ℤ) ^ (gifpMonomial s i j k)) =
      (colScale X Y Z W s i j : ℤ) := by
  rw [Fin.prod_univ_four]
  simp [gifpMonomial_apply, colScale]

/-- Exact integer coefficient of monomial `gifpMonomial s i' j'` in `G_{i,j}(x, y, z, w)`
(`main.tex:349-355, Table 2`), obtained by replacing `z w ↦ N₂` in `(yz)^j w^s f^i M^{m-i} N₁^{t-i}`
and canceling the common factor `N₂^{min(s, i + j)}` exactly over `ℤ`. -/
def gifpPolyCoeff (N₁ N₂ C M m s t i j i' j' : ℕ) : ℤ :=
  if i' ≤ i ∧ j ≤ j' ∧ i' + j' ≤ i + j then
    ((Nat.choose i i' * Nat.choose (i - i') (j' - j) : ℕ) : ℤ) *
      (C : ℤ) ^ (j' - j) *
      (N₂ : ℤ) ^ ((i + j - i' - j') + min s (i' + j') - min s (i + j)) *
      (M : ℤ) ^ (m - i) *
      (N₁ : ℤ) ^ (t - i)
  else 0

/-- Diagonal coefficient of `G_{i,j}`: `gifpPolyCoeff ... i j i j = M^{m - i} N₁^{t - i}`. -/
theorem gifpPolyCoeff_diag (N₁ N₂ C M m s t i j : ℕ) :
    gifpPolyCoeff N₁ N₂ C M m s t i j i j = (M : ℤ) ^ (m - i) * (N₁ : ℤ) ^ (t - i) := by
  simp only [gifpPolyCoeff, le_refl, and_self, ↓reduceIte, Nat.choose_self, Nat.sub_self,
    mul_one, Nat.cast_one, one_mul, pow_zero]
  have h0 : i + j - i - j + min s (i + j) - min s (i + j) = 0 := by omega
  rw [h0, pow_zero, one_mul]

/-- Strictly upper-triangular entries of `G_{i,j}` vanish (`main.tex:413`). -/
theorem gifpPolyCoeff_eq_zero_of_lt (N₁ N₂ C M m s t i j i' j' : ℕ)
    (hlt : i < i' ∨ (i = i' ∧ j < j')) :
    gifpPolyCoeff N₁ N₂ C M m s t i j i' j' = 0 := by
  rw [gifpPolyCoeff, ite_eq_right_iff]
  intro h; omega

/-- The 4-variable integer polynomial `G_{i,j}(x, y, z, w) ∈ ℤ[x, y, z, w]` (`main.tex:349`). -/
noncomputable def gifpPolyG (N₁ N₂ C M m s t i j : ℕ) : MvPolynomial (Fin 4) ℤ :=
  ∑ c : Fin (gifpDim m),
    let q := gifpDecode m c
    MvPolynomial.monomial (gifpMonomial s q.1 q.2)
      (gifpPolyCoeff N₁ N₂ C M m s t i j q.1 q.2)

/-- Coefficient extraction for `gifpPolyG` at any column monomial `gifpMonomial s q.1 q.2`. -/
theorem coeff_gifpPolyG (N₁ N₂ C M m s t i j : ℕ) (c : Fin (gifpDim m)) :
    (gifpPolyG N₁ N₂ C M m s t i j).coeff
        (gifpMonomial s (gifpDecode m c).1 (gifpDecode m c).2) =
      gifpPolyCoeff N₁ N₂ C M m s t i j (gifpDecode m c).1 (gifpDecode m c).2 := by
  rw [gifpPolyG, MvPolynomial.coeff_sum, Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro heq
    have hpair := gifpMonomial_injective s heq
    have hdec : gifpDecode m c' = gifpDecode m c := Prod.ext hpair.1 hpair.2
    exact absurd
      (Fin.ext (by rw [← gifpEncode_gifpDecode m c', ← gifpEncode_gifpDecode m c, hdec])) hc'
  · intro hnot; exact absurd (Finset.mem_univ c) hnot

private theorem trinomial_expand {R : Type*} [CommRing R] (u v w : R) (i : ℕ) :
    (u + v + w) ^ i =
      ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (i - a + 1),
        ((Nat.choose i a * Nat.choose (i - a) b : ℕ) : R) * u ^ a * v ^ b * w ^ (i - a - b) := by
  rw [add_assoc, add_pow]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [add_pow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' : b ≤ i - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  push_cast
  ring

/-- Key evaluation relation linking `G_{i,j}` to `g_{i,j}` (`main.tex:347-350`): whenever
`r 2 * r 3 = N₂`, multiplying `G_{i,j}(r)` by `N₂^{min(s, i + j)}` yields
`(r 3)^s * g_{i,j}(r)`. -/
theorem gifpPolyG_mul_pow_eval (N₁ N₂ C M m s t i j : ℕ) (hij : i + j ≤ m)
    (r : Fin 4 → ℤ) (hzw : r 2 * r 3 = (N₂ : ℤ)) :
    (N₂ : ℤ) ^ min s (i + j) * MvPolynomial.eval r (gifpPolyG N₁ N₂ C M m s t i j) =
      (r 3) ^ s * MvPolynomial.eval r (gifpPolySmallG N₁ N₂ C M m t i j) := by
  rw [gifpPolyG, map_sum, Finset.mul_sum]
  have hterm : ∀ c : Fin (gifpDim m),
      (N₂ : ℤ) ^ min s (i + j) *
        MvPolynomial.eval r (MvPolynomial.monomial
          (gifpMonomial s (gifpDecode m c).1 (gifpDecode m c).2)
          (gifpPolyCoeff N₁ N₂ C M m s t i j (gifpDecode m c).1 (gifpDecode m c).2)) =
      if (gifpDecode m c).1 ≤ i ∧ j ≤ (gifpDecode m c).2 ∧
          (gifpDecode m c).1 + (gifpDecode m c).2 ≤ i + j then
        ((Nat.choose i (gifpDecode m c).1 *
            Nat.choose (i - (gifpDecode m c).1) ((gifpDecode m c).2 - j) : ℕ) : ℤ) *
          (r 0 * r 2) ^ (gifpDecode m c).1 *
          ((C : ℤ) * r 1 * r 2) ^ ((gifpDecode m c).2 - j) *
          (N₂ : ℤ) ^ (i - (gifpDecode m c).1 - ((gifpDecode m c).2 - j)) *
          ((r 1 * r 2) ^ j * (r 3) ^ s * ((M : ℤ) ^ (m - i) * (N₁ : ℤ) ^ (t - i)))
      else 0 := by
    intro c
    set i' := (gifpDecode m c).1
    set j' := (gifpDecode m c).2
    rw [MvPolynomial.eval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _)
      (fun k e => r k ^ e) (fun _ _ => pow_zero _), Fin.prod_univ_four]
    simp only [gifpMonomial_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, gifpPolyCoeff]
    split_ifs with hcond
    · rcases hcond with ⟨h1, h2, h3⟩
      have hmin_le : min s (i + j) ≤ (i + j - i' - j') + min s (i' + j') := by omega
      have hN2_exp : (N₂ : ℤ) ^ min s (i + j) *
          (N₂ : ℤ) ^ ((i + j - i' - j') + min s (i' + j') - min s (i + j)) =
          (N₂ : ℤ) ^ (i - i' - (j' - j)) * (r 2) ^ min s (i' + j') * (r 3) ^ min s (i' + j') := by
        rw [← pow_add, Nat.add_sub_of_le hmin_le,
          show i + j - i' - j' = i - i' - (j' - j) by omega, pow_add]
        calc
          (N₂ : ℤ) ^ (i - i' - (j' - j)) * (N₂ : ℤ) ^ min s (i' + j')
              = (N₂ : ℤ) ^ (i - i' - (j' - j)) * (r 2 * r 3) ^ min s (i' + j') := by rw [← hzw]
          _ = (N₂ : ℤ) ^ (i - i' - (j' - j)) * (r 2) ^ min s (i' + j') *
                (r 3) ^ min s (i' + j') := by rw [mul_pow, mul_assoc]
      have hz_exp : (r 2) ^ min s (i' + j') * (r 2) ^ (i' + j' - min s (i' + j')) =
          (r 2) ^ i' * (r 2) ^ (j' - j) * (r 2) ^ j := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.min_le_right _ _), ← pow_add, ← pow_add]
        congr 1; omega
      have hw_exp : (r 3) ^ min s (i' + j') * (r 3) ^ (s - min s (i' + j')) = (r 3) ^ s := by
        rw [← pow_add, Nat.add_sub_of_le (Nat.min_le_left _ _)]
      have hy_exp : (r 1) ^ j' = (r 1) ^ (j' - j) * (r 1) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel h2]
      calc
        (N₂ : ℤ) ^ min s (i + j) *
            (((Nat.choose i i' * Nat.choose (i - i') (j' - j) : ℕ) : ℤ) * (C : ℤ) ^ (j' - j) *
              (N₂ : ℤ) ^ (i + j - i' - j' + min s (i' + j') - min s (i + j)) *
              (M : ℤ) ^ (m - i) * (N₁ : ℤ) ^ (t - i) *
              (r 0 ^ i' * r 1 ^ j' * r 2 ^ (i' + j' - min s (i' + j')) *
                r 3 ^ (s - min s (i' + j'))))
            = ((Nat.choose i i' * Nat.choose (i - i') (j' - j) : ℕ) : ℤ) * (C : ℤ) ^ (j' - j) *
              ((N₂ : ℤ) ^ min s (i + j) *
                (N₂ : ℤ) ^ (i + j - i' - j' + min s (i' + j') - min s (i + j))) *
              (M : ℤ) ^ (m - i) * (N₁ : ℤ) ^ (t - i) *
              (r 0 ^ i' * r 1 ^ j' * r 2 ^ (i' + j' - min s (i' + j')) *
                r 3 ^ (s - min s (i' + j'))) := by ring
        _ = ((Nat.choose i i' * Nat.choose (i - i') (j' - j) : ℕ) : ℤ) * (C : ℤ) ^ (j' - j) *
              (N₂ : ℤ) ^ (i - i' - (j' - j)) * (M : ℤ) ^ (m - i) * (N₁ : ℤ) ^ (t - i) *
              r 0 ^ i' * r 1 ^ j' *
              (r 2 ^ min s (i' + j') * r 2 ^ (i' + j' - min s (i' + j'))) *
              (r 3 ^ min s (i' + j') * r 3 ^ (s - min s (i' + j'))) := by
            rw [hN2_exp]; ring
        _ = ((Nat.choose i i' * Nat.choose (i - i') (j' - j) : ℕ) : ℤ) *
              (r 0 * r 2) ^ i' * ((C : ℤ) * r 1 * r 2) ^ (j' - j) *
              (N₂ : ℤ) ^ (i - i' - (j' - j)) *
              ((r 1 * r 2) ^ j * r 3 ^ s * ((M : ℤ) ^ (m - i) * (N₁ : ℤ) ^ (t - i))) := by
            rw [hz_exp, hw_exp, hy_exp, mul_pow, mul_pow, mul_pow, mul_pow]; ring
    · simp
  rw [Finset.sum_congr rfl fun c _ => hterm c]
  rw [sum_fin_gifpDim m (fun i' j' =>
      if i' ≤ i ∧ j ≤ j' ∧ i' + j' ≤ i + j then
        ((Nat.choose i i' * Nat.choose (i - i') (j' - j) : ℕ) : ℤ) *
          (r 0 * r 2) ^ i' * ((C : ℤ) * r 1 * r 2) ^ (j' - j) *
          (N₂ : ℤ) ^ (i - i' - (j' - j)) *
          ((r 1 * r 2) ^ j * (r 3) ^ s * ((M : ℤ) ^ (m - i) * (N₁ : ℤ) ^ (t - i)))
      else 0)]
  -- Collapse the double sum over `0 ≤ i' ≤ m, 0 ≤ j' ≤ m - i'` to `0 ≤ a ≤ i, 0 ≤ b ≤ i - a`
  have houter : (∑ i' ∈ Finset.range (m + 1), ∑ j' ∈ Finset.range (m - i' + 1),
      if i' ≤ i ∧ j ≤ j' ∧ i' + j' ≤ i + j then
        ((Nat.choose i i' * Nat.choose (i - i') (j' - j) : ℕ) : ℤ) *
          (r 0 * r 2) ^ i' * ((C : ℤ) * r 1 * r 2) ^ (j' - j) *
          (N₂ : ℤ) ^ (i - i' - (j' - j)) *
          ((r 1 * r 2) ^ j * (r 3) ^ s * ((M : ℤ) ^ (m - i) * (N₁ : ℤ) ^ (t - i)))
      else 0) =
      (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (i - a + 1),
        ((Nat.choose i a * Nat.choose (i - a) b : ℕ) : ℤ) *
          (r 0 * r 2) ^ a * ((C : ℤ) * r 1 * r 2) ^ b * (N₂ : ℤ) ^ (i - a - b)) *
        ((r 1 * r 2) ^ j * (r 3) ^ s * ((M : ℤ) ^ (m - i) * (N₁ : ℤ) ^ (t - i))) := by
    rw [Finset.sum_mul]
    have hsub_i : Finset.range (i + 1) ⊆ Finset.range (m + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub_i]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have ha' : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [Finset.sum_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j' _ => j' - j) ?_ ?_ ?_ ?_
      · intro j' hj'
        have hcond := (Finset.mem_filter.mp hj').2
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ hEq
        have h1 := (Finset.mem_filter.mp hj₁).2
        have h2 := (Finset.mem_filter.mp hj₂).2
        omega
      · intro b hb
        have hb' : b ≤ i - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        refine ⟨b + j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          ⟨ha', by omega, by omega⟩⟩, by omega⟩
      · intro _ _; rfl
    · intro i' _ hnot
      have hgt : i < i' := by
        simp only [Finset.mem_range] at hnot; omega
      exact Finset.sum_eq_zero fun j' _ => ite_eq_right_iff.mpr fun h => by omega
  rw [houter, ← trinomial_expand]
  simp only [gifpPolySmallG, gifpPolyF, map_add, map_mul, map_pow, MvPolynomial.eval_X,
    MvPolynomial.eval_C]
  ring

/-- Divisibility for `G_{i,j}` (`main.tex:347-350`): `M^m p₁^t ∣ G_{i,j}(x₀, y₀, z₀, w₀)`
for every `i + j ≤ m`. -/
theorem gifpPolyG_eval_mod {n a g b₁ b₂ : ℕ} (inst : GIFPInstance n a g b₁ b₂) (hb : b₁ ≤ b₂)
    {m s t i j : ℕ} (hij : i + j ≤ m) :
    ((2 : ℤ) ^ (b₂ - b₁)) ^ m * (inst.p₁ : ℤ) ^ t ∣
      MvPolynomial.eval inst.rootVec (gifpPolyG inst.N₁ inst.N₂ (2 ^ (b₂ + g))
        (2 ^ (b₂ - b₁)) m s t i j) := by
  have hzw : inst.rootVec 2 * inst.rootVec 3 = (inst.N₂ : ℤ) := by
    simp [GIFPInstance.rootVec, GIFPInstance.N₂, mul_comm]
  have hmul := gifpPolyG_mul_pow_eval inst.N₁ inst.N₂ (2 ^ (b₂ + g)) (2 ^ (b₂ - b₁)) m s t i j
    hij inst.rootVec hzw
  have hdvd_g := gifpPolySmallG_eval_mod inst hb (m := m) (t := t) (i := i) (j := j) (by omega)
  have hdvd_prod : ((2 : ℤ) ^ (b₂ - b₁)) ^ m * (inst.p₁ : ℤ) ^ t ∣
      (inst.N₂ : ℤ) ^ min s (i + j) *
        MvPolynomial.eval inst.rootVec (gifpPolyG inst.N₁ inst.N₂ (2 ^ (b₂ + g))
          (2 ^ (b₂ - b₁)) m s t i j) := by
    rw [hmul]
    exact dvd_mul_of_dvd_right hdvd_g _
  have hcop_nat : Nat.Coprime (inst.N₂ ^ min s (i + j)) ((2 ^ (b₂ - b₁)) ^ m * inst.p₁ ^ t) := by
    have hcop := inst.coprime_N₂_two_mul_N₁
    have hcop2 : Nat.Coprime inst.N₂ 2 := hcop.coprime_dvd_right (dvd_mul_right 2 inst.N₁)
    have hcop_p1 : Nat.Coprime inst.N₂ inst.p₁ :=
      hcop.coprime_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right inst.p₁ inst.q₁) 2)
    exact ((hcop2.pow_right (b₂ - b₁)).pow_right m |>.mul_right (hcop_p1.pow_right t)).pow_left _
  have hcop_int : IsCoprime ((inst.N₂ : ℤ) ^ min s (i + j))
      (((2 : ℤ) ^ (b₂ - b₁)) ^ m * (inst.p₁ : ℤ) ^ t) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hnat : ((inst.N₂ ^ min s (i + j) : ℕ) : ℤ).gcd
        (((2 ^ (b₂ - b₁)) ^ m * inst.p₁ ^ t : ℕ) : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact hcop_nat
    simpa [Nat.cast_mul, Nat.cast_pow] using hnat
  exact hcop_int.symm.dvd_of_dvd_mul_left hdvd_prod

/-! ### The Computable Integer Lattice Basis Matrix `B` (`main.tex:353-431`) -/

/-- The computable `ω × ω` integer lattice basis matrix `B` (`ω = gifpDim m`, `main.tex:353-356`),
whose rows are the scaled coefficient vectors of `G_{i,j}(X x, Y y, Z z, W w)`. -/
def gifpBasisMatrix (N₁ N₂ C M X Y Z W m s t : ℕ) :
    Vector (Vector ℤ (gifpDim m)) (gifpDim m) :=
  Vector.ofFn fun r => Vector.ofFn fun c =>
    let p := gifpDecode m r
    let q := gifpDecode m c
    gifpPolyCoeff N₁ N₂ C M m s t p.1 p.2 q.1 q.2 * (colScale X Y Z W s q.1 q.2 : ℤ)

/-- Entry formula for `rows (gifpBasisMatrix ...)`. -/
theorem rows_gifpBasisMatrix (N₁ N₂ C M X Y Z W m s t : ℕ) (r c : Fin (gifpDim m)) :
    rows (gifpBasisMatrix N₁ N₂ C M X Y Z W m s t) r c =
      gifpPolyCoeff N₁ N₂ C M m s t (gifpDecode m r).1 (gifpDecode m r).2
        (gifpDecode m c).1 (gifpDecode m c).2 *
        (colScale X Y Z W s (gifpDecode m c).1 (gifpDecode m c).2 : ℤ) := by
  simp [rows_apply, gifpBasisMatrix]

/-- `gifpBasisMatrix` is lower triangular (`main.tex:413`): all entries above the diagonal
vanish. -/
theorem gifpBasisMatrix_lowerTriangular (N₁ N₂ C M X Y Z W m s t : ℕ)
    {r c : Fin (gifpDim m)} (hrc : r < c) :
    rows (gifpBasisMatrix N₁ N₂ C M X Y Z W m s t) r c = 0 := by
  rw [rows_gifpBasisMatrix, gifpPolyCoeff_eq_zero_of_lt _ _ _ _ _ _ _ _ _ _ _
    ((fin_lt_iff_gifpDecode r c).mp hrc), zero_mul]

/-- Exact diagonal entry formula (`main.tex:396-405, 419`). -/
theorem gifpBasisMatrix_diag (N₁ N₂ C M X Y Z W m s t : ℕ) (r : Fin (gifpDim m)) :
    rows (gifpBasisMatrix N₁ N₂ C M X Y Z W m s t) r r =
      (M : ℤ) ^ (m - (gifpDecode m r).1) * (N₁ : ℤ) ^ (t - (gifpDecode m r).1) *
        (colScale X Y Z W s (gifpDecode m r).1 (gifpDecode m r).2 : ℤ) := by
  rw [rows_gifpBasisMatrix, gifpPolyCoeff_diag]

/-- Every diagonal entry of `gifpBasisMatrix` is strictly positive when `N₁, M, X, Y, Z, W > 0`. -/
theorem gifpBasisMatrix_diag_pos {N₁ N₂ C M X Y Z W m s t : ℕ}
    (hN₁ : 0 < N₁) (hM : 0 < M) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (hW : 0 < W)
    (r : Fin (gifpDim m)) :
    0 < rows (gifpBasisMatrix N₁ N₂ C M X Y Z W m s t) r r := by
  rw [gifpBasisMatrix_diag]
  have h1 : (0 : ℤ) < (M : ℤ) ^ (m - (gifpDecode m r).1) := pow_pos (Int.natCast_pos.mpr hM) _
  have h2 : (0 : ℤ) < (N₁ : ℤ) ^ (t - (gifpDecode m r).1) := pow_pos (Int.natCast_pos.mpr hN₁) _
  have h3 : (0 : ℤ) < (colScale X Y Z W s (gifpDecode m r).1 (gifpDecode m r).2 : ℤ) :=
    Int.natCast_pos.mpr (colScale_pos hX hY hZ hW _ _ _)
  exact mul_pos (mul_pos h1 h2) h3

/-- The rows of `gifpBasisMatrix` are linearly independent over `ℝ`. -/
theorem gifpBasisMatrix_linearIndependent {N₁ N₂ C M X Y Z W m s t : ℕ}
    (hN₁ : 0 < N₁) (hM : 0 < M) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (hW : 0 < W) :
    LinearIndependent ℝ (realRows (gifpBasisMatrix N₁ N₂ C M X Y Z W m s t)) := by
  let B := gifpBasisMatrix N₁ N₂ C M X Y Z W m s t
  let A : Matrix (Fin (gifpDim m)) (Fin (gifpDim m)) ℝ :=
    Matrix.of fun r c => (rows B r c : ℝ)
  have hlt : A.IsLowerTriangular := by
    intro r c hrc
    have hrc' : r < c := OrderDual.toDual_lt_toDual.mp hrc
    simp only [A, Matrix.of_apply, B,
      gifpBasisMatrix_lowerTriangular _ _ _ _ _ _ _ _ _ _ _ hrc', Int.cast_zero]
  have hdet_pos : 0 < A.det := by
    rw [Matrix.det_of_isLowerTriangular A hlt]
    exact Finset.prod_pos fun r _ => by
      simp only [A, Matrix.of_apply]
      exact_mod_cast gifpBasisMatrix_diag_pos hN₁ hM hX hY hZ hW r
  have hrows : realRows B = fun r => WithLp.toLp 2 (A r) := by
    ext r c
    rw [realRows_apply, ratToEuclidean_apply]
    simp [A, rows_apply]
  rw [← Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ)]
  have hgram : Matrix.gram ℝ (realRows B) = A * A.transpose := by
    ext r c
    rw [hrows]
    simp [Matrix.gram_apply, Matrix.mul_apply, PiLp.inner_apply, mul_comm]
  rw [hgram, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero hdet_pos.ne' hdet_pos.ne'

/-- Exact determinant formula (`main.tex:419-431`):
`det(L) = X^{e_X} Y^{e_Y} Z^{e_Z} W^{e_W} M^{e_M} N₁^{e_N}`. -/
theorem gifpBasisMatrix_det {N₁ N₂ C M X Y Z W m s t : ℕ}
    (hN₁ : 0 < N₁) (hM : 0 < M) (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (hW : 0 < W) :
    latticeDet (realRows (gifpBasisMatrix N₁ N₂ C M X Y Z W m s t)) =
      (X : ℝ) ^ expX m * (Y : ℝ) ^ expY m * (Z : ℝ) ^ expZ m s * (W : ℝ) ^ expW m s *
        (M : ℝ) ^ expM m * (N₁ : ℝ) ^ expN m t := by
  let B := gifpBasisMatrix N₁ N₂ C M X Y Z W m s t
  let A : Matrix (Fin (gifpDim m)) (Fin (gifpDim m)) ℝ :=
    Matrix.of fun r c => (rows B r c : ℝ)
  have hlt : A.IsLowerTriangular := by
    intro r c hrc
    have hrc' : r < c := OrderDual.toDual_lt_toDual.mp hrc
    simp only [A, Matrix.of_apply, B,
      gifpBasisMatrix_lowerTriangular _ _ _ _ _ _ _ _ _ _ _ hrc', Int.cast_zero]
  have hrows : realRows B = fun r => WithLp.toLp 2 (A r) := by
    ext r c
    rw [realRows_apply, ratToEuclidean_apply]
    simp [A, rows_apply]
  have hdetA : A.det = ∏ r : Fin (gifpDim m), A r r := Matrix.det_of_isLowerTriangular A hlt
  have hdet_nonneg : 0 ≤ A.det := by
    rw [hdetA]
    exact Finset.prod_nonneg fun r _ => by
      simp only [A, Matrix.of_apply]
      exact_mod_cast (gifpBasisMatrix_diag_pos hN₁ hM hX hY hZ hW r).le
  rw [hrows, latticeDet_eq_abs_det A, abs_of_nonneg hdet_nonneg, hdetA]
  have hpt : ∀ r : Fin (gifpDim m), A r r =
      (X : ℝ) ^ (gifpDecode m r).1 * (Y : ℝ) ^ (gifpDecode m r).2 *
      (Z : ℝ) ^ ((gifpDecode m r).1 + (gifpDecode m r).2 -
        min s ((gifpDecode m r).1 + (gifpDecode m r).2)) *
      (W : ℝ) ^ (s - min s ((gifpDecode m r).1 + (gifpDecode m r).2)) *
      (M : ℝ) ^ (m - (gifpDecode m r).1) * (N₁ : ℝ) ^ (t - (gifpDecode m r).1) := by
    intro r
    simp only [A, Matrix.of_apply, B, gifpBasisMatrix_diag, colScale, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
    ring
  rw [Finset.prod_congr rfl fun r _ => hpt r]
  simp_rw [Finset.prod_mul_distrib]
  have hpX : (∏ r : Fin (gifpDim m), (X : ℝ) ^ (gifpDecode m r).1) = (X : ℝ) ^ expX m := by
    rw [Finset.prod_pow_eq_pow_sum, sum_fin_gifpDim m (fun i _ => i)]; rfl
  have hpY : (∏ r : Fin (gifpDim m), (Y : ℝ) ^ (gifpDecode m r).2) = (Y : ℝ) ^ expY m := by
    rw [Finset.prod_pow_eq_pow_sum, sum_fin_gifpDim m (fun _ j => j)]; rfl
  have hpZ : (∏ r : Fin (gifpDim m),
      (Z : ℝ) ^ ((gifpDecode m r).1 + (gifpDecode m r).2 -
        min s ((gifpDecode m r).1 + (gifpDecode m r).2))) = (Z : ℝ) ^ expZ m s := by
    rw [Finset.prod_pow_eq_pow_sum, sum_fin_gifpDim m (fun i j => i + j - min s (i + j))]; rfl
  have hpW : (∏ r : Fin (gifpDim m),
      (W : ℝ) ^ (s - min s ((gifpDecode m r).1 + (gifpDecode m r).2))) = (W : ℝ) ^ expW m s := by
    rw [Finset.prod_pow_eq_pow_sum, sum_fin_gifpDim m (fun i j => s - min s (i + j))]; rfl
  have hpM : (∏ r : Fin (gifpDim m), (M : ℝ) ^ (m - (gifpDecode m r).1)) = (M : ℝ) ^ expM m := by
    rw [Finset.prod_pow_eq_pow_sum, sum_fin_gifpDim m (fun i _ => m - i)]; rfl
  have hpN :
      (∏ r : Fin (gifpDim m), (N₁ : ℝ) ^ (t - (gifpDecode m r).1)) = (N₁ : ℝ) ^ expN m t := by
    rw [Finset.prod_pow_eq_pow_sum, sum_fin_gifpDim m (fun i _ => t - i)]; rfl
  rw [hpX, hpY, hpZ, hpW, hpM, hpN]

/-! ### Constructive Extraction of Reduced Polynomials from LLL Rows -/

/-- Extract the 4-variable integer polynomial corresponding to an integer lattice vector
`v : Fin (gifpDim m) → ℤ` by dividing each entry `v c` by the column scale `colScale X Y Z W s`. -/
noncomputable def rowToGifpPoly (X Y Z W m s : ℕ) (v : Fin (gifpDim m) → ℤ) :
    MvPolynomial (Fin 4) ℤ :=
  ∑ c : Fin (gifpDim m),
    let q := gifpDecode m c
    MvPolynomial.monomial (gifpMonomial s q.1 q.2) (v c / (colScale X Y Z W s q.1 q.2 : ℤ))

/-- The `r`-th integer polynomial obtained from the LLL-reduced basis of `gifpBasisMatrix`. -/
noncomputable def lllGifpPoly (N₁ N₂ C M X Y Z W m s t : ℕ) (r : Fin (gifpDim m)) :
    MvPolynomial (Fin 4) ℤ :=
  rowToGifpPoly X Y Z W m s (rows (lll (gifpBasisMatrix N₁ N₂ C M X Y Z W m s t)) r)

/-- Every vector in the `ℤ`-span of `gifpBasisMatrix` has `c`-th coordinate divisible by
`colScale X Y Z W s (gifpDecode m c).1 (gifpDecode m c).2`. -/
theorem colScale_dvd_of_mem_span {N₁ N₂ C M X Y Z W m s t : ℕ}
    {v : Fin (gifpDim m) → ℤ}
    (hv : v ∈ Submodule.span ℤ (Set.range (rows (gifpBasisMatrix N₁ N₂ C M X Y Z W m s t))))
    (c : Fin (gifpDim m)) :
    (colScale X Y Z W s (gifpDecode m c).1 (gifpDecode m c).2 : ℤ) ∣ v c := by
  obtain ⟨u, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hv
  rw [Finset.sum_apply]
  refine Finset.dvd_sum fun r _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, rows_gifpBasisMatrix]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

/-- Any `v` in the `ℤ`-span of `gifpBasisMatrix` decodes via `rowToGifpPoly` to the exact same
integer linear combination of the `gifpPolyG` polynomials. -/
theorem rowToGifpPoly_eq_sum_of_eq_sum {N₁ N₂ C M X Y Z W m s t : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (hW : 0 < W)
    {v : Fin (gifpDim m) → ℤ} {u : Fin (gifpDim m) → ℤ}
    (hv : v = ∑ r : Fin (gifpDim m), u r • rows (gifpBasisMatrix N₁ N₂ C M X Y Z W m s t) r) :
    rowToGifpPoly X Y Z W m s v =
      ∑ r : Fin (gifpDim m), MvPolynomial.C (u r) *
        gifpPolyG N₁ N₂ C M m s t (gifpDecode m r).1 (gifpDecode m r).2 := by
  rw [rowToGifpPoly]
  have hcol : ∀ c : Fin (gifpDim m),
      v c / (colScale X Y Z W s (gifpDecode m c).1 (gifpDecode m c).2 : ℤ) =
        ∑ r : Fin (gifpDim m),
          u r * gifpPolyCoeff N₁ N₂ C M m s t (gifpDecode m r).1 (gifpDecode m r).2
            (gifpDecode m c).1 (gifpDecode m c).2 := by
    intro c
    have hsc_ne : (colScale X Y Z W s (gifpDecode m c).1 (gifpDecode m c).2 : ℤ) ≠ 0 :=
      Int.natCast_ne_zero.mpr (colScale_pos hX hY hZ hW _ _ _).ne'
    have hvc : v c = (∑ r : Fin (gifpDim m),
        u r * gifpPolyCoeff N₁ N₂ C M m s t (gifpDecode m r).1 (gifpDecode m r).2
          (gifpDecode m c).1 (gifpDecode m c).2) *
        (colScale X Y Z W s (gifpDecode m c).1 (gifpDecode m c).2 : ℤ) := by
      rw [hv, Finset.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, rows_gifpBasisMatrix, mul_assoc]
    rw [hvc, Int.mul_ediv_cancel _ hsc_ne]
  simp_rw [hcol, gifpPolyG, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [MvPolynomial.C_mul_monomial]

/-- `rowToGifpPoly` has at most `gifpDim m` monomials. -/
theorem rowToGifpPoly_support_card_le (X Y Z W m s : ℕ) (v : Fin (gifpDim m) → ℤ) :
    (rowToGifpPoly X Y Z W m s v).support.card ≤ gifpDim m := by
  let S : Finset (Fin 4 →₀ ℕ) :=
    Finset.univ.image fun c : Fin (gifpDim m) =>
      gifpMonomial s (gifpDecode m c).1 (gifpDecode m c).2
  have hsub : (rowToGifpPoly X Y Z W m s v).support ⊆ S := by
    intro e he
    rw [MvPolynomial.mem_support_iff, rowToGifpPoly, MvPolynomial.coeff_sum] at he
    by_contra hnot
    apply he
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro hce
    exact absurd (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hce⟩) hnot
  calc
    (rowToGifpPoly X Y Z W m s v).support.card ≤ S.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (gifpDim m))).card := Finset.card_image_le
    _ = gifpDim m := Fintype.card_fin _

/-- Coefficient of `rowToGifpPoly` at column monomial `c`. -/
theorem coeff_rowToGifpPoly (X Y Z W m s : ℕ) (v : Fin (gifpDim m) → ℤ) (c : Fin (gifpDim m)) :
    (rowToGifpPoly X Y Z W m s v).coeff
        (gifpMonomial s (gifpDecode m c).1 (gifpDecode m c).2) =
      v c / (colScale X Y Z W s (gifpDecode m c).1 (gifpDecode m c).2 : ℤ) := by
  rw [rowToGifpPoly, MvPolynomial.coeff_sum, Finset.sum_eq_single c]
  · simp
  · intro c' _ hc'
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro heq
    have hpair := gifpMonomial_injective s heq
    have hdec : gifpDecode m c' = gifpDecode m c := Prod.ext hpair.1 hpair.2
    exact absurd
      (Fin.ext (by rw [← gifpEncode_gifpDecode m c', ← gifpEncode_gifpDecode m c, hdec])) hc'
  · intro hnot; exact absurd (Finset.mem_univ c) hnot

/-- The scaled polynomial norm of `rowToGifpPoly` equals the Euclidean norm `‖intToEuclidean v‖`
whenever every coordinate `v c` is divisible by its column scale. -/
theorem mvPolyNorm_scaleMvPoly_rowToGifpPoly {X Y Z W m s : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (hW : 0 < W)
    {v : Fin (gifpDim m) → ℤ}
    (hdvd : ∀ c : Fin (gifpDim m),
      (colScale X Y Z W s (gifpDecode m c).1 (gifpDecode m c).2 : ℤ) ∣ v c) :
    mvPolyNorm (scaleMvPoly ![X, Y, Z, W] (rowToGifpPoly X Y Z W m s v)) =
      ‖intToEuclidean v‖ := by
  let S : Finset (Fin 4 →₀ ℕ) :=
    Finset.univ.image fun c : Fin (gifpDim m) =>
      gifpMonomial s (gifpDecode m c).1 (gifpDecode m c).2
  have hpos : ∀ i : Fin 4, 0 < ![X, Y, Z, W] i := by
    intro i; fin_cases i <;> assumption
  have hsub : (scaleMvPoly ![X, Y, Z, W] (rowToGifpPoly X Y Z W m s v)).support ⊆ S := by
    rw [support_scaleMvPoly hpos]
    intro e he
    rw [MvPolynomial.mem_support_iff, rowToGifpPoly, MvPolynomial.coeff_sum] at he
    by_contra hnot
    apply he
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro hce
    exact absurd (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hce⟩) hnot
  rw [mvPolyNorm_eq_sqrt_sum_of_support_subset _ hsub]
  have hinj : Function.Injective fun c : Fin (gifpDim m) =>
      gifpMonomial s (gifpDecode m c).1 (gifpDecode m c).2 := by
    intro c₁ c₂ heq
    have hpair := gifpMonomial_injective s heq
    have hdec : gifpDecode m c₁ = gifpDecode m c₂ := Prod.ext hpair.1 hpair.2
    exact Fin.ext (by rw [← gifpEncode_gifpDecode m c₁, ← gifpEncode_gifpDecode m c₂, hdec])
  have hsum : (∑ e ∈ S,
      (((scaleMvPoly ![X, Y, Z, W] (rowToGifpPoly X Y Z W m s v)).coeff e : ℝ) ^ 2)) =
      ‖intToEuclidean v‖ ^ 2 := by
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h), norm_sq_intToEuclidean, dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [coeff_scaleMvPoly, coeff_rowToGifpPoly, prod_bounds_gifpMonomial,
      Int.ediv_mul_cancel (hdvd c), sq]
  rw [hsum, Real.sqrt_sq (norm_nonneg _)]

/-- Each LLL-reduced polynomial `lllGifpPoly ... r` has at most `gifpDim m` monomials. -/
theorem lllGifpPoly_support_card_le (N₁ N₂ C M X Y Z W m s t : ℕ) (r : Fin (gifpDim m)) :
    (lllGifpPoly N₁ N₂ C M X Y Z W m s t r).support.card ≤ gifpDim m :=
  rowToGifpPoly_support_card_le X Y Z W m s _

/-- Each LLL-reduced polynomial `lllGifpPoly ... r` has scaled Euclidean norm equal to the
Euclidean norm of the `r`-th LLL-reduced basis vector `realRows (lll B) r`. -/
theorem lllGifpPoly_norm_eq {N₁ N₂ C M X Y Z W m s t : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) (hW : 0 < W) (r : Fin (gifpDim m)) :
    mvPolyNorm (scaleMvPoly ![X, Y, Z, W] (lllGifpPoly N₁ N₂ C M X Y Z W m s t r)) =
      ‖realRows (lll (gifpBasisMatrix N₁ N₂ C M X Y Z W m s t)) r‖ := by
  let B := gifpBasisMatrix N₁ N₂ C M X Y Z W m s t
  have hmem : rows (lll B) r ∈ Submodule.span ℤ (Set.range (rows B)) := by
    rw [← span_lll B]
    exact Submodule.subset_span ⟨r, rfl⟩
  rw [lllGifpPoly, realRows_eq_intToEuclidean]
  exact mvPolyNorm_scaleMvPoly_rowToGifpPoly hX hY hZ hW (colScale_dvd_of_mem_span hmem)

/-- Each LLL-reduced polynomial `lllGifpPoly ... r` evaluates to a multiple of `M^m p₁^t` at the
secret root vector `inst.rootVec` (`main.tex:245, 347`). -/
theorem lllGifpPoly_eval_mod {n a g b₁ b₂ : ℕ} (inst : GIFPInstance n a g b₁ b₂) (hb : b₁ ≤ b₂)
    (m s t : ℕ) (r : Fin (gifpDim m)) :
    ((2 : ℤ) ^ (b₂ - b₁)) ^ m * (inst.p₁ : ℤ) ^ t ∣
      MvPolynomial.eval inst.rootVec
        (lllGifpPoly inst.N₁ inst.N₂ (2 ^ (b₂ + g)) (2 ^ (b₂ - b₁))
          (2 ^ b₂) (2 ^ (n - a + 1 - b₁ - g)) (2 ^ a) (2 ^ (n - a + 1)) m s t r) := by
  let B := gifpBasisMatrix inst.N₁ inst.N₂ (2 ^ (b₂ + g)) (2 ^ (b₂ - b₁))
    (2 ^ b₂) (2 ^ (n - a + 1 - b₁ - g)) (2 ^ a) (2 ^ (n - a + 1)) m s t
  have hmem : rows (lll B) r ∈ Submodule.span ℤ (Set.range (rows B)) := by
    rw [← span_lll B]
    exact Submodule.subset_span ⟨r, rfl⟩
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hmem
  have hpoly := rowToGifpPoly_eq_sum_of_eq_sum
    (pow_pos (by norm_num) b₂) (pow_pos (by norm_num) _)
    (pow_pos (by norm_num) a) (pow_pos (by norm_num) _) hu.symm
  rw [lllGifpPoly, hpoly, map_sum]
  refine Finset.dvd_sum fun k _ => ?_
  rw [map_mul, MvPolynomial.eval_C]
  exact dvd_mul_of_dvd_right (gifpPolyG_eval_mod inst hb (gifpDecode_sum_le m k)) _

/-- Each LLL-reduced polynomial `lllGifpPoly ... r` has scaled Euclidean norm (with respect to
`GIFPInstance.bounds n a g b₁ b₂`) equal to the Euclidean norm of the `r`-th LLL-reduced row. -/
theorem lllGifpPoly_norm_eq_bounds (N₁ N₂ n a g b₁ b₂ m s t : ℕ) (r : Fin (gifpDim m)) :
    mvPolyNorm (scaleMvPoly (GIFPInstance.bounds n a g b₁ b₂)
      (lllGifpPoly N₁ N₂ (2 ^ (b₂ + g)) (2 ^ (b₂ - b₁))
        (2 ^ b₂) (2 ^ (n - a + 1 - b₁ - g)) (2 ^ a) (2 ^ (n - a + 1)) m s t r)) =
      ‖realRows (lll (gifpBasisMatrix N₁ N₂ (2 ^ (b₂ + g)) (2 ^ (b₂ - b₁))
        (2 ^ b₂) (2 ^ (n - a + 1 - b₁ - g)) (2 ^ a) (2 ^ (n - a + 1)) m s t)) r‖ := by
  exact lllGifpPoly_norm_eq (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
    (pow_pos (by norm_num) _) (pow_pos (by norm_num) _) r

private theorem gifpPolyCoeff_natAbs_le {n N₁ N₂ C M m s t i j i' j' : ℕ}
    (hN₁ : N₁ ≤ 2 ^ n) (hN₂ : N₂ ≤ 2 ^ n) (hC : C ≤ 2 ^ (n + 1)) (hM : M ≤ 2 ^ (n + 1))
    (hi : i ≤ m) (ht : t ≤ m) :
    (gifpPolyCoeff N₁ N₂ C M m s t i j i' j').natAbs ≤ 2 ^ (5 * m * n + 6 * m) := by
  rw [gifpPolyCoeff]
  split_ifs with hcond
  · rcases hcond with ⟨h1, h2, h3⟩
    have hc1 : Nat.choose i i' ≤ 2 ^ m :=
      (Nat.choose_le_two_pow i i').trans (Nat.pow_le_pow_right (by norm_num) hi)
    have hc2 : Nat.choose (i - i') (j' - j) ≤ 2 ^ m :=
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hCp : C ^ (j' - j) ≤ 2 ^ ((n + 1) * m) := by
      calc
        C ^ (j' - j) ≤ (2 ^ (n + 1)) ^ (j' - j) := Nat.pow_le_pow_left hC _
        _ = 2 ^ ((n + 1) * (j' - j)) := (pow_mul 2 _ _).symm
        _ ≤ 2 ^ ((n + 1) * m) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
    have hN2p : N₂ ^ ((i + j - i' - j') + min s (i' + j') - min s (i + j)) ≤ 2 ^ (2 * m * n) := by
      have hexp : (i + j - i' - j') + min s (i' + j') - min s (i + j) ≤ 2 * m := by omega
      calc
        N₂ ^ _ ≤ (2 ^ n) ^ _ := Nat.pow_le_pow_left hN₂ _
        _ = 2 ^ (n * _) := (pow_mul 2 _ _).symm
        _ ≤ 2 ^ (2 * m * n) := by
          apply Nat.pow_le_pow_right (by norm_num)
          calc n * _ ≤ n * (2 * m) := Nat.mul_le_mul_left n hexp
            _ = 2 * m * n := by ring
    have hMp : M ^ (m - i) ≤ 2 ^ ((n + 1) * m) := by
      calc
        M ^ (m - i) ≤ (2 ^ (n + 1)) ^ (m - i) := Nat.pow_le_pow_left hM _
        _ = 2 ^ ((n + 1) * (m - i)) := (pow_mul 2 _ _).symm
        _ ≤ 2 ^ ((n + 1) * m) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
    have hN1p : N₁ ^ (t - i) ≤ 2 ^ (m * n) := by
      calc
        N₁ ^ (t - i) ≤ (2 ^ n) ^ (t - i) := Nat.pow_le_pow_left hN₁ _
        _ = 2 ^ (n * (t - i)) := (pow_mul 2 _ _).symm
        _ ≤ 2 ^ (m * n) := by
          apply Nat.pow_le_pow_right (by norm_num)
          calc n * (t - i) ≤ n * m := Nat.mul_le_mul_left n (by omega)
            _ = m * n := by ring
    simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
    calc
      Nat.choose i i' * Nat.choose (i - i') (j' - j) * C ^ (j' - j) *
          N₂ ^ ((i + j - i' - j') + min s (i' + j') - min s (i + j)) *
          M ^ (m - i) * N₁ ^ (t - i)
          ≤ 2 ^ m * 2 ^ m * 2 ^ ((n + 1) * m) * 2 ^ (2 * m * n) *
              2 ^ ((n + 1) * m) * 2 ^ (m * n) := by gcongr
      _ = 2 ^ (m + m + (n + 1) * m + 2 * m * n + (n + 1) * m + m * n) := by
            simp only [pow_add]
      _ ≤ 2 ^ (5 * m * n + 6 * m) := by
            apply Nat.pow_le_pow_right (by norm_num)
            nlinarith
  · simp

/-- Entrywise magnitude bound `|B_{r,c}| ≤ 2 ^ (8 * m * n + 9 * m)` on the GIFP lattice basis
matrix for any `GIFPInstance n a g b₁ b₂` with `s ≤ m` and `t ≤ m`. -/
theorem rows_gifpBasisMatrix_natAbs_le {n a g b₁ b₂ : ℕ} (inst : GIFPInstance n a g b₁ b₂)
    {m s t : ℕ} (hs : s ≤ m) (ht : t ≤ m) (r c : Fin (gifpDim m)) :
    (rows (gifpBasisMatrix inst.N₁ inst.N₂ (2 ^ (b₂ + g)) (2 ^ (b₂ - b₁))
      (2 ^ b₂) (2 ^ (n - a + 1 - b₁ - g)) (2 ^ a) (2 ^ (n - a + 1)) m s t) r c).natAbs ≤
      2 ^ (8 * m * n + 9 * m) := by
  rw [rows_gifpBasisMatrix, Int.natAbs_mul, Int.natAbs_natCast]
  have hN1 : inst.N₁ ≤ 2 ^ n := inst.hN₁_hi.le
  have hN2 : inst.N₂ ≤ 2 ^ n := inst.hN₂_hi.le
  have hC : 2 ^ (b₂ + g) ≤ 2 ^ (n + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by have := inst.hb₂_le; omega)
  have hM : 2 ^ (b₂ - b₁) ≤ 2 ^ (n + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by have := inst.hb₂_le; omega)
  have h1 := gifpPolyCoeff_natAbs_le (s := s) (i := (gifpDecode m r).1)
    (j := (gifpDecode m r).2) (i' := (gifpDecode m c).1) (j' := (gifpDecode m c).2)
    hN1 hN2 hC hM (by have := gifpDecode_sum_le m r; omega) ht
  have hq_le := gifpDecode_sum_le m c
  have hcol : colScale (2 ^ b₂) (2 ^ (n - a + 1 - b₁ - g)) (2 ^ a) (2 ^ (n - a + 1)) s
      (gifpDecode m c).1 (gifpDecode m c).2 ≤ 2 ^ (3 * m * n + 3 * m) := by
    rw [colScale]
    have hX : (2 ^ b₂) ^ (gifpDecode m c).1 ≤ 2 ^ ((n + 1) * (gifpDecode m c).1) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul_right _ (by have := inst.hb₂_le; omega))
    have hY : (2 ^ (n - a + 1 - b₁ - g)) ^ (gifpDecode m c).2 ≤
        2 ^ ((n + 1) * (gifpDecode m c).2) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
    have hZ : (2 ^ a) ^ ((gifpDecode m c).1 + (gifpDecode m c).2 -
          min s ((gifpDecode m c).1 + (gifpDecode m c).2)) ≤
        2 ^ ((n + 1) * m) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul (by have := inst.ha_le; omega) (by omega))
    have hW : (2 ^ (n - a + 1)) ^ (s - min s ((gifpDecode m c).1 + (gifpDecode m c).2)) ≤
        2 ^ ((n + 1) * m) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul (by omega) (by omega))
    calc
      (2 ^ b₂) ^ (gifpDecode m c).1 * (2 ^ (n - a + 1 - b₁ - g)) ^ (gifpDecode m c).2 *
          (2 ^ a) ^ ((gifpDecode m c).1 + (gifpDecode m c).2 -
            min s ((gifpDecode m c).1 + (gifpDecode m c).2)) *
          (2 ^ (n - a + 1)) ^ (s - min s ((gifpDecode m c).1 + (gifpDecode m c).2))
          ≤ 2 ^ ((n + 1) * (gifpDecode m c).1) * 2 ^ ((n + 1) * (gifpDecode m c).2) *
              2 ^ ((n + 1) * m) * 2 ^ ((n + 1) * m) := by gcongr
      _ = 2 ^ ((n + 1) * (gifpDecode m c).1 + (n + 1) * (gifpDecode m c).2 +
            (n + 1) * m + (n + 1) * m) := by simp only [pow_add]
      _ ≤ 2 ^ (3 * m * n + 3 * m) := by
            apply Nat.pow_le_pow_right (by norm_num)
            nlinarith
  calc
    (gifpPolyCoeff _ _ _ _ _ _ _ _ _ _ _).natAbs * colScale _ _ _ _ _ _ _
        ≤ 2 ^ (5 * m * n + 6 * m) * 2 ^ (3 * m * n + 3 * m) := Nat.mul_le_mul h1 hcol
    _ = 2 ^ (8 * m * n + 9 * m) := by rw [← pow_add]; congr 1; ring

end Papers.arxiv_2304_08718
