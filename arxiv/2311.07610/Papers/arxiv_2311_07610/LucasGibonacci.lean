module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak,
   and Taras Goy, "Fibonacci sums modulo 5", arXiv:2311.07610 (v1),
   https://arxiv.org/abs/2311.07610. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.LinearRecurrence.Horadam
public import PaperLib.Algebra.LinearRecurrence.Lucas
public import PaperLib.Data.Int.Lucas
public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Algebra.Field.NegOnePow
import Mathlib.Data.Int.Fib.Lemmas

/-!
# Section 1 Preliminaries: Integer-Indexed Lucas and Gibonacci Sequences

Lean 4 formalization (under standard Lean axioms) of the Section 1 integer-indexed Lucas and
Fibonacci preliminaries (lines 94–110 and Eq. (5)) and the Section 6 generalized
Fibonacci (gibonacci) sequence definition (lines 937–939) of Kunle Adegoke, Robert Frontczak,
and Taras Goy, *Fibonacci sums modulo 5* (`arXiv:2311.07610v1`).

Built on the canonical upstream carriers `Int.fib` (`Mathlib.Data.Int.Fib.Lemmas`), `Nat.lucas`
(`PaperLib.Data.Nat.Zeckendorf`), `Int.lucas` (`PaperLib.Data.Int.Lucas`),
`LinearRecurrence.lucasV` (`PaperLib.Algebra.LinearRecurrence.Lucas`), `LinearRecurrence.horadam`
(`PaperLib.Algebra.LinearRecurrence.Horadam`), `Real.goldenRatio`, and `Real.goldenConj`:
1. Proves parity-unit reflection (`Int.negOnePow`), division-ring cast reflection, backward
   recurrences `L_n = L_{n - 1} + L_{n - 2}` and `F_n = F_{n - 1} + F_{n - 2}`, `5 F_n = L_{n - 1} +
   L_{n + 1}`, real Binet forms, and the Section 2 identity Eq. (5)
   (`2α^r = L_r + F_r √5`, `2β^r = L_r - F_r √5`) on `Int.lucas` and `Int.fib`.
2. Extends `LinearRecurrence.horadam a b 1 1` to all integer indices `n : ℤ` in an arbitrary
   additive abelian group `M` via `Papers.arxiv_2311_07610.gibonacci a b n =
   Int.fib (n - 1) • a + Int.fib n • b`, proving bidirectional recurrence uniqueness, functoriality,
   compatibility with `LinearRecurrence.horadam` on `ℕ`, and specializations to `Int.fib` and
   `Int.lucas`.

## Main declarations (in namespace `Papers.arxiv_2311_07610`)

- `lucas_neg_eq_negOnePow`, `fib_neg_eq_negOnePow`, `cast_lucas_neg`, `cast_fib_neg`:
  negative-index parity-unit reflection in `ℤ` and any division ring.
- `lucas_eq_add_sub`, `fib_eq_add_sub`, `five_mul_fib_eq`: backward recurrences on `ℤ` and the
  dual companion identity `5 * F_n = L_{n - 1} + L_{n + 1}`.
- `lucasV_one_neg_one_eq_natLucas`, `coe_natLucas_eq`, `coe_lucas_eq`, `coe_fib_eq_div_sub`,
  `two_mul_goldenRatio_zpow`, `two_mul_goldenConj_zpow`: `V_n(1, -1) = L_n`, real Binet forms,
  and Eq. (5).
- `gibonacci`, `gibonacci_def`, `gibonacci_add_two`, `gibonacci_eq_add_sub`,
  `gibonacci_eq_of_rec`, `gibonacci_natCast_eq_horadam`, `map_gibonacci`, `gibonacci_ring_eq`,
  `gibonacci_zero_one`, `gibonacci_two_one`: integer-indexed gibonacci sequence in
  `[AddCommGroup M]`.
- `lucas_three`, `lucas_neg_three`, `lucas_neg_three_ne_lucas_three`,
  `gibonacci_three_seven_ne_fib`, `gibonacci_three_seven_ne_lucas`: concrete benchmark evaluations
  and non-tautology witnesses.

## Source correspondence

- `arXiv:2311.07610v1`:
  - Section 1 (lines 96–110): `Int.lucas` (`PaperLib.Data.Int.Lucas`), `lucas_neg_eq_negOnePow`,
    `fib_neg_eq_negOnePow`, `cast_lucas_neg`, `cast_fib_neg`, `lucas_eq_add_sub`,
    `fib_eq_add_sub`, `five_mul_fib_eq`, `lucasV_one_neg_one_eq_natLucas`, `coe_natLucas_eq`,
    `coe_lucas_eq`, `coe_fib_eq_div_sub`.
  - Section 2 (Eq. (5), lines 184–186): `two_mul_goldenRatio_zpow`,
    `two_mul_goldenConj_zpow`.
  - Section 6 (lines 937–939): `gibonacci`, `gibonacci_def`, `gibonacci_zero`, `gibonacci_one`,
    `gibonacci_add_two`, `gibonacci_eq_add_sub`, `gibonacci_eq_of_rec`,
    `gibonacci_natCast_eq_horadam`, `map_gibonacci`, `gibonacci_ring_eq`, `gibonacci_zero_one`,
    `gibonacci_two_one`.

## Formalization notes

No discrepancies in Section 1; the swapped initial pairs `(1, 0)` and `(1, 2)` in Section 6
(lines 938–939) are documented in `README.md#formalization-notes` and
`Papers/arxiv_2311_07610/GibonacciModFive.lean`.
-/

public section

namespace Papers.arxiv_2311_07610

/-! ### Parity-unit reflection and backward recurrences on `Int.lucas` and `Int.fib` -/

/-- Parity-unit reflection formula `L_{-n} = (-1)^n * L_n` in `ℤ` using `Int.negOnePow`. -/
theorem lucas_neg_eq_negOnePow (n : ℤ) : Int.lucas (-n) = n.negOnePow * Int.lucas n := by
  rw [Int.lucas_neg]
  by_cases hn : Even n
  · simp [hn, Int.negOnePow_even n hn]
  · have ho : Odd n := Int.not_even_iff_odd.mp hn
    simp [hn, Int.negOnePow_odd n ho]

/-- Parity-unit reflection formula `F_{-n} = (-1)^{n - 1} * F_n` in `ℤ` using `Int.negOnePow`. -/
theorem fib_neg_eq_negOnePow (n : ℤ) : Int.fib (-n) = (n - 1).negOnePow * Int.fib n := by
  rw [Int.fib_neg, Int.negOnePow_sub, Int.negOnePow_one]
  by_cases hn : Even n
  · simp [hn, Int.negOnePow_even n hn]
  · have ho : Odd n := Int.not_even_iff_odd.mp hn
    simp [hn, Int.negOnePow_odd n ho]

/-- In any division ring `K`, `(Int.lucas (-n) : K) = (-1 : K) ^ n * (Int.lucas n : K)`. -/
theorem cast_lucas_neg {K : Type*} [DivisionRing K] (n : ℤ) :
    (Int.lucas (-n) : K) = (-1 : K) ^ n * (Int.lucas n : K) := by
  rw [lucas_neg_eq_negOnePow, Int.cast_mul, ← Int.cast_negOnePow K n]

/-- In any division ring `K`, `(Int.fib (-n) : K) = (-1 : K) ^ (n - 1) * (Int.fib n : K)`. -/
theorem cast_fib_neg {K : Type*} [DivisionRing K] (n : ℤ) :
    (Int.fib (-n) : K) = (-1 : K) ^ (n - 1) * (Int.fib n : K) := by
  rw [fib_neg_eq_negOnePow, Int.cast_mul, ← Int.cast_negOnePow K (n - 1)]

/-- Backward second-order recurrence `L_n = L_{n - 1} + L_{n - 2}` for all `n : ℤ`. -/
theorem lucas_eq_add_sub (n : ℤ) : Int.lucas n = Int.lucas (n - 1) + Int.lucas (n - 2) := by
  have h := Int.lucas_add_two (n - 2)
  rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at h
  omega

/-- Backward second-order recurrence `F_n = F_{n - 1} + F_{n - 2}` for all `n : ℤ`. -/
theorem fib_eq_add_sub (n : ℤ) : Int.fib n = Int.fib (n - 1) + Int.fib (n - 2) := by
  have h := Int.fib_add_two (n - 2)
  rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at h
  omega

/-- Dual companion linear relation `5 * F_n = L_{n - 1} + L_{n + 1}` for all `n : ℤ`. -/
theorem five_mul_fib_eq (n : ℤ) : 5 * Int.fib n = Int.lucas (n - 1) + Int.lucas (n + 1) := by
  rw [Int.lucas_eq_fib_sub_one_add_fib_add_one (n - 1),
    Int.lucas_eq_fib_sub_one_add_fib_add_one (n + 1)]
  have h1 := fib_eq_add_sub n
  have h2 := Int.fib_add_two n
  have h3 : Int.fib (n + 1) = Int.fib (n - 1) + Int.fib n := by
    simpa [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] using
      Int.fib_add_two (n - 1)
  rw [show n - 1 - 1 = n - 2 by omega, show n - 1 + 1 = n by omega,
    show n + 1 - 1 = n by omega, show n + 1 + 1 = n + 2 by omega]
  omega

/-! ### Real Binet formulas and quadratic-field power decompositions -/

/-- At `(p, q) = (1, -1)`, the companion Lucas sequence `LinearRecurrence.lucasV 1 (-1)` over any
commutative ring `R` coincides with `Nat.lucas` cast into `R`. -/
theorem lucasV_one_neg_one_eq_natLucas {R : Type*} [CommRing R] (n : ℕ) :
    LinearRecurrence.lucasV (1 : R) (-1) n = (Nat.lucas n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [LinearRecurrence.lucasV_add_two, Nat.lucas_add_two, ih0, ih1]
    push_cast
    ring

/-- Real Binet power-sum formula `(Nat.lucas n : ℝ) = φ ^ n + ψ ^ n` for all `n : ℕ`. -/
theorem coe_natLucas_eq (n : ℕ) :
    (Nat.lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  have h := LinearRecurrence.lucasV_eq_add_pow Real.goldenRatio Real.goldenConj n
  rwa [Real.goldenRatio_add_goldenConj, Real.goldenRatio_mul_goldenConj,
    lucasV_one_neg_one_eq_natLucas] at h

/-- Integer-exponent real Binet formula `(Int.lucas n : ℝ) = φ ^ n + ψ ^ n` for all `n : ℤ`. -/
theorem coe_lucas_eq (n : ℤ) :
    (Int.lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using coe_natLucas_eq m
  · rw [Int.lucas_neg_natCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, coe_natLucas_eq, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast,
      ← inv_pow, ← inv_pow, Real.inv_goldenRatio, Real.inv_goldenConj,
      ← neg_one_mul Real.goldenConj, ← neg_one_mul Real.goldenRatio, mul_pow, mul_pow]
    ring

/-- Symmetric difference-quotient Binet formula `(Int.fib n : ℝ) = (φ ^ n - ψ ^ n) / (φ - ψ)` for
all `n : ℤ`. -/
theorem coe_fib_eq_div_sub (n : ℤ) :
    (Int.fib n : ℝ) =
      (Real.goldenRatio ^ n - Real.goldenConj ^ n) / (Real.goldenRatio - Real.goldenConj) := by
  rw [Real.goldenRatio_sub_goldenConj, Real.coe_intFib_eq]

/-- Quadratic-field power decomposition `2 * φ ^ n = L_n + F_n * √5` for all `n : ℤ`. -/
theorem two_mul_goldenRatio_zpow (n : ℤ) :
    2 * Real.goldenRatio ^ n = (Int.lucas n : ℝ) + (Int.fib n : ℝ) * Real.sqrt 5 := by
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  rw [coe_lucas_eq, Real.coe_intFib_eq, div_mul_cancel₀ _ h5]
  ring

/-- Quadratic-field conjugate power decomposition `2 * ψ ^ n = L_n - F_n * √5` for all `n : ℤ`. -/
theorem two_mul_goldenConj_zpow (n : ℤ) :
    2 * Real.goldenConj ^ n = (Int.lucas n : ℝ) - (Int.fib n : ℝ) * Real.sqrt 5 := by
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  rw [coe_lucas_eq, Real.coe_intFib_eq, div_mul_cancel₀ _ h5]
  ring

/-! ### Generalized Fibonacci (gibonacci) sequences in an additive abelian group -/

/-- The generalized Fibonacci (gibonacci) sequence `G_n(a, b) = F_{n - 1} • a + F_n • b` indexed by
`n : ℤ` in an additive abelian group `M`, satisfying `G_0(a, b) = a`, `G_1(a, b) = b`, and
`G_{n + 2}(a, b) = G_n(a, b) + G_{n + 1}(a, b)`. -/
@[expose]
def gibonacci {M : Type*} [AddCommGroup M] (a b : M) (n : ℤ) : M :=
  Int.fib (n - 1) • a + Int.fib n • b

/-- Defining linear-combination expansion of `gibonacci`. -/
theorem gibonacci_def {M : Type*} [AddCommGroup M] (a b : M) (n : ℤ) :
    gibonacci a b n = Int.fib (n - 1) • a + Int.fib n • b :=
  rfl

@[simp, grind =]
theorem gibonacci_zero {M : Type*} [AddCommGroup M] (a b : M) :
    gibonacci a b 0 = a := by
  simp [gibonacci_def]

@[simp, grind =]
theorem gibonacci_one {M : Type*} [AddCommGroup M] (a b : M) :
    gibonacci a b 1 = b := by
  simp [gibonacci_def]

/-- Forward second-order recurrence `G_{n + 2}(a, b) = G_n(a, b) + G_{n + 1}(a, b)` in any
additive abelian group `M`. -/
@[simp, grind =]
theorem gibonacci_add_two {M : Type*} [AddCommGroup M] (a b : M) (n : ℤ) :
    gibonacci a b (n + 2) = gibonacci a b n + gibonacci a b (n + 1) := by
  have h1 : Int.fib (n + 2 - 1) = Int.fib (n - 1) + Int.fib n := by
    simpa [show n - 1 + 2 = n + 2 - 1 by omega, show n - 1 + 1 = n by omega] using
      Int.fib_add_two (n - 1)
  have h2 := Int.fib_add_two n
  have h3 : Int.fib (n + 1 - 1) = Int.fib n := by simp
  rw [gibonacci_def, gibonacci_def, gibonacci_def, h1, h2, h3, add_smul, add_smul]
  abel

/-- Backward second-order recurrence `G_n(a, b) = G_{n - 1}(a, b) + G_{n - 2}(a, b)` in any
additive abelian group `M`. -/
theorem gibonacci_eq_add_sub {M : Type*} [AddCommGroup M] (a b : M) (n : ℤ) :
    gibonacci a b n = gibonacci a b (n - 1) + gibonacci a b (n - 2) := by
  have h := gibonacci_add_two a b (n - 2)
  rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at h
  rw [h, add_comm]

private theorem eq_zero_of_rec_zero {M : Type*} [AddCommGroup M] {d : ℤ → M}
    (h0 : d 0 = 0) (h1 : d 1 = 0) (hrec : ∀ n : ℤ, d (n + 2) = d n + d (n + 1)) :
    ∀ n : ℤ, d n = 0 := by
  have hpos : ∀ m : ℕ, d m = 0 := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero => exact h0
    | one => exact h1
    | more k ih0 ih1 =>
      have hk := hrec k
      rw [show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by omega,
        show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega, ih0, ih1, add_zero] at hk
      exact hk
  have hback : ∀ n : ℤ, d n = d (n + 2) - d (n + 1) := fun n ↦
    eq_sub_of_add_eq (hrec n).symm
  have hneg : ∀ m : ℕ, d (-m) = 0 := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero => simpa using h0
    | one =>
      have hm1 := hback (-1)
      simpa [h0, h1] using hm1
    | more k ih0 ih1 =>
      have hk := hback (-((k + 2 : ℕ) : ℤ))
      rw [show -((k + 2 : ℕ) : ℤ) + 2 = -(k : ℤ) by omega,
        show -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) by omega, ih0, ih1, sub_zero] at hk
      exact hk
  intro n
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact hpos m
  · exact hneg m

/-- Bidirectional uniqueness: any sequence `u : ℤ → M` in an additive abelian group `M` satisfying
`u 0 = a`, `u 1 = b`, and `u (n + 2) = u n + u (n + 1)` for all `n : ℤ` agrees with
`gibonacci a b`. -/
theorem gibonacci_eq_of_rec {M : Type*} [AddCommGroup M] {a b : M} {u : ℤ → M}
    (h0 : u 0 = a) (h1 : u 1 = b) (hrec : ∀ n : ℤ, u (n + 2) = u n + u (n + 1)) (n : ℤ) :
    gibonacci a b n = u n := by
  refine sub_eq_zero.mp (eq_zero_of_rec_zero (d := fun k ↦ gibonacci a b k - u k) ?_ ?_ ?_ n)
  · simp [h0]
  · simp [h1]
  · intro k
    rw [gibonacci_add_two, hrec]
    abel

/-- Over any ring `R` and nonnegative index `n : ℕ`, `gibonacci a b n` agrees with the Horadam
sequence `LinearRecurrence.horadam a b 1 1 n`. -/
theorem gibonacci_natCast_eq_horadam {R : Type*} [Ring R] (a b : R) (n : ℕ) :
    gibonacci a b n = LinearRecurrence.horadam a b 1 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [Nat.cast_add, Nat.cast_ofNat, gibonacci_add_two, ih0, ← Nat.cast_succ k, ih1,
      LinearRecurrence.horadam_add_two, one_mul, one_mul, add_comm]

/-- Functoriality of `gibonacci` under additive group homomorphisms. -/
theorem map_gibonacci {M N F : Type*} [AddCommGroup M] [AddCommGroup N] [FunLike F M N]
    [AddMonoidHomClass F M N] (f : F) (a b : M) (n : ℤ) :
    f (gibonacci a b n) = gibonacci (f a) (f b) n := by
  simp only [gibonacci_def, map_add, map_zsmul]

/-- In any ring `R`, `gibonacci a b n` equals
`(Int.fib (n - 1) : R) * a + (Int.fib n : R) * b`. -/
theorem gibonacci_ring_eq {R : Type*} [Ring R] (a b : R) (n : ℤ) :
    gibonacci a b n = (Int.fib (n - 1) : R) * a + (Int.fib n : R) * b := by
  simp only [gibonacci_def, zsmul_eq_mul]

/-- The gibonacci sequence on `ℤ` with initial values `(0, 1)` is `Int.fib`. -/
@[simp]
theorem gibonacci_zero_one (n : ℤ) : gibonacci (0 : ℤ) 1 n = Int.fib n :=
  gibonacci_eq_of_rec rfl rfl Int.fib_add_two n

/-- The gibonacci sequence on `ℤ` with initial values `(2, 1)` is `Int.lucas`. -/
@[simp]
theorem gibonacci_two_one (n : ℤ) : gibonacci (2 : ℤ) 1 n = Int.lucas n :=
  gibonacci_eq_of_rec Int.lucas_zero Int.lucas_one Int.lucas_add_two n

/-! ### Concrete benchmark evaluations and non-tautology witnesses -/

/-- Evaluation `Int.lucas 3 = 4`. -/
theorem lucas_three : Int.lucas 3 = 4 := by
  simpa using Int.lucas_add_two 1

/-- Odd negative-index evaluation `Int.lucas (-3) = -4`. -/
theorem lucas_neg_three : Int.lucas (-3) = -4 := by
  have h := Int.lucas_add_two (-3)
  simp at h
  omega

/-- Odd negative indices reverse sign: `Int.lucas (-3) = -4 ≠ 4 = Int.lucas 3`. -/
theorem lucas_neg_three_ne_lucas_three : Int.lucas (-3) ≠ Int.lucas 3 := by
  rw [lucas_neg_three, lucas_three]
  decide

/-- Non-Fibonacci witness: `gibonacci (3 : ℤ) 7` solves the bidirectional Fibonacci recurrence on
`ℤ` and is distinct from `Int.fib`. -/
theorem gibonacci_three_seven_ne_fib : gibonacci (3 : ℤ) 7 ≠ Int.fib := by
  intro h
  have h0 : gibonacci (3 : ℤ) 7 0 = Int.fib 0 := congrFun h 0
  simp at h0

/-- Non-Lucas witness: `gibonacci (3 : ℤ) 7` solves the bidirectional Fibonacci recurrence on `ℤ`
and is distinct from `Int.lucas`. -/
theorem gibonacci_three_seven_ne_lucas : gibonacci (3 : ℤ) 7 ≠ Int.lucas := by
  intro h
  have h0 : gibonacci (3 : ℤ) 7 0 = Int.lucas 0 := congrFun h 0
  simp at h0

/-- Explicit benchmark evaluations for `gibonacci (3 : ℤ) 7` across positive and negative
indices. -/
example :
    gibonacci (3 : ℤ) 7 (-1) = 4 ∧
      gibonacci (3 : ℤ) 7 0 = 3 ∧
      gibonacci (3 : ℤ) 7 1 = 7 ∧
      gibonacci (3 : ℤ) 7 2 = 10 := by
  have hf :
      Int.fib (-2) = -1 ∧ Int.fib (-1) = 1 ∧ Int.fib 0 = 0 ∧
        Int.fib 1 = 1 ∧ Int.fib 2 = 1 := by
    decide
  rcases hf with ⟨hfm2, hfm1, hf0, hf1, hf2⟩
  simp [gibonacci_def, hfm2, hfm1, hf0, hf1, hf2]

/-- Non-tautology witness for `gibonacci_eq_of_rec`: the affine sequence `n ↦ n + 3` matches
initial values `(3, 4)` at `n = 0, 1` yet fails the recurrence and differs from
`gibonacci (3 : ℤ) 4` at `n = 2`. -/
example :
    let u : ℤ → ℤ := fun n ↦ n + 3
    u 0 = 3 ∧ u 1 = 4 ∧ (∃ n : ℤ, u (n + 2) ≠ u n + u (n + 1)) ∧
      u 2 ≠ gibonacci (3 : ℤ) 4 2 := by
  have hg2 : gibonacci (3 : ℤ) 4 2 = 7 := by
    have hf1 : Int.fib 1 = 1 := Int.fib_one
    have hf2 : Int.fib 2 = 1 := by decide
    simp [gibonacci_def, hf1, hf2]
  refine ⟨rfl, rfl, ⟨0, by decide⟩, ?_⟩
  dsimp only
  omega

end Papers.arxiv_2311_07610
