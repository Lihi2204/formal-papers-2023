module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelo Saadeh, Pierre Senellart, Stéphane
   Bressan, "Confidential Truth Finding with Multi-Party Computation (Extended Version)",
   arXiv:2305.14727, https://arxiv.org/abs/2305.14727. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditioned Additions, 3-Estimates Recurrence, and MPC-Friendly Algebra

This module formalizes the algebraic foundations of
[Saadeh–Senellart–Bressan, *Confidential Truth Finding with Multi-Party Computation
(Extended Version)*, arXiv:2305.14727]:

- Section 2 (`main.tex:128-172`): ternary source views `v^{ij} ∈ {-1, 0, 1}` and the 3-Estimates
  truth-value, difficulty, and untrustworthiness update equations.
- Section 4.1 (`main.tex:274-330`): Newton–Raphson reciprocal iteration for `Π_inv`, the equality
  indicator `ℰ(z, κ)`, conditioned additions `S = ∑_{i : z^i = κ} t^i`, and the three degree-2
  polynomial expressions for `ℰ(z, κ)` over `{-1, 0, 1}` (together with exact fixed-point scaling
  over `ℤ`).
- Algorithm 1 (`main.tex:347-391`): the plain 3-Estimates iterative update expressed via the
  degree-2 indicator polynomials, proved identical to the filtered-sum Section 2 equations on
  ternary views.
- Section 4.2 (`main.tex:405-443`): the pre-computed linear normalization `h(x) = 0.5 x + 0.25`
  and the Cosine sign-free reciprocal identity `x · (x²)⁻¹ = x⁻¹` (with `x² > 0` for `x ≠ 0`)
  and termwise cubic sign preservation.

All theorems in this module are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_14727

open Filter Topology

/-! ### Ternary views, equality indicator, and degree-2 polynomials -/

/-- The three public comparison keys `κ ∈ {-1, 0, 1}` for conditioned additions
(`main.tex:298-330`). -/
inductive TernaryKey : Type
  /-- Negative vote `κ = -1`. -/
  | negOne
  /-- Abstention / undetermined vote `κ = 0`. -/
  | zero
  /-- Positive vote `κ = 1`. -/
  | one
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance for `TernaryKey`. -/
instance instFintypeTernaryKey : Fintype TernaryKey where
  elems := {.negOne, .zero, .one}
  complete k := by cases k <;> decide

/-- Embed a `TernaryKey` into any ring as `-1`, `0`, or `1`. -/
@[expose] def TernaryKey.toRing {R : Type*} [Ring R] : TernaryKey → R
  | .negOne => -1
  | .zero => 0
  | .one => 1

/-- Predicate stating that a ring element represents a ternary source answer in `{-1, 0, 1}`
(`main.tex:104, 129, 298`). -/
def IsTernary {R : Type*} [Ring R] (z : R) : Prop :=
  z = -1 ∨ z = 0 ∨ z = 1

/-- Every embedded `TernaryKey` satisfies `IsTernary`. -/
theorem isTernary_toRing {R : Type*} [Ring R] (κ : TernaryKey) : IsTernary (κ.toRing (R := R)) := by
  cases κ <;> simp [IsTernary, TernaryKey.toRing]

/-- Characterization of `IsTernary` as the image of `TernaryKey.toRing`. -/
theorem isTernary_iff_exists_key {R : Type*} [Ring R] (z : R) :
    IsTernary z ↔ ∃ κ : TernaryKey, z = κ.toRing := by
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨.negOne, rfl⟩
    · exact ⟨.zero, rfl⟩
    · exact ⟨.one, rfl⟩
  · rintro ⟨κ, rfl⟩
    exact isTernary_toRing κ

/-- The equality indicator `ℰ(z, κ)` returning `1` when `z = κ` and `0` otherwise
(`main.tex:304-309`). -/
noncomputable def eqIndicator {R : Type*} [Zero R] [One R] (z κ : R) : R :=
  @ite _ (z = κ) (Classical.propDecidable _) 1 0

/-- `eqIndicator z κ = 1` when `z = κ`. -/
@[simp] theorem eqIndicator_of_eq {R : Type*} [Zero R] [One R] {z κ : R} (h : z = κ) :
    eqIndicator z κ = 1 := by
  simp [eqIndicator, h]

/-- `eqIndicator z κ = 0` when `z ≠ κ`. -/
@[simp] theorem eqIndicator_of_ne {R : Type*} [Zero R] [One R] {z κ : R} (h : z ≠ κ) :
    eqIndicator z κ = 0 := by
  simp [eqIndicator, h]

/-- Conditioned addition `S = ∑_{i ∈ s : z i = κ} t i` (`main.tex:299`). -/
noncomputable def conditionedSum {ι R : Type*} [AddCommMonoid R] (s : Finset ι)
    (t z : ι → R) (κ : R) : R :=
  ∑ i ∈ s, @ite _ (z i = κ) (Classical.propDecidable _) (t i) 0

/-- When `R` has decidable equality, `conditionedSum` is the filtered `Finset.sum`
`∑ i ∈ s with z i = κ, t i`. -/
theorem conditionedSum_eq_filter {ι R : Type*} [AddCommMonoid R] [DecidableEq R]
    (s : Finset ι) (t z : ι → R) (κ : R) :
    conditionedSum s t z κ = ∑ i ∈ s with z i = κ, t i := by
  rw [conditionedSum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : z i = κ <;> simp [h]

/-- Naive indicator expression `S = ∑_{i ∈ s} ℰ(z i, κ) · t i` (`main.tex:311`). -/
theorem conditionedSum_eq_sum_eqIndicator {ι R : Type*} [Semiring R]
    (s : Finset ι) (t z : ι → R) (κ : R) :
    conditionedSum s t z κ = ∑ i ∈ s, eqIndicator (z i) κ * t i := by
  rw [conditionedSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : z i = κ <;> simp [eqIndicator, h]

/-- Degree-2 polynomial for `κ = -1`: `cHalf · (z² - z)` (`main.tex:315-323`). -/
@[expose] def condPolyNegOne {R : Type*} [Ring R] (cHalf z : R) : R :=
  cHalf * (z ^ 2 - z)

/-- Degree-2 polynomial for `κ = 0`: `1 - z²` (`main.tex:327-328`). -/
@[expose] def condPolyZero {R : Type*} [Ring R] (z : R) : R :=
  1 - z ^ 2

/-- Degree-2 polynomial for `κ = 1`: `cHalf · (z² + z)` (`main.tex:329-330`). -/
@[expose] def condPolyOne {R : Type*} [Ring R] (cHalf z : R) : R :=
  cHalf * (z ^ 2 + z)

/-- Unified degree-2 pseudo-equality polynomial parameterized by the public key `κ` and constant
`cHalf` representing `1/2` (`main.tex:314-330`). -/
@[expose] def condPoly {R : Type*} [Ring R] (cHalf : R) (κ : TernaryKey) (z : R) : R :=
  match κ with
  | .negOne => condPolyNegOne cHalf z
  | .zero => condPolyZero z
  | .one => condPolyOne cHalf z

/-- Expanded multiplication form of `condPoly cHalf .negOne z`. -/
theorem condPoly_negOne_eq_mul {R : Type*} [Ring R] (cHalf z : R) :
    condPoly cHalf .negOne z = cHalf * (z * z - z) := by
  simp [condPoly, condPolyNegOne, sq]

/-- Expanded multiplication form of `condPoly cHalf .zero z`. -/
theorem condPoly_zero_eq_mul {R : Type*} [Ring R] (cHalf z : R) :
    condPoly cHalf .zero z = 1 - z * z := by
  simp [condPoly, condPolyZero, sq]

/-- Expanded multiplication form of `condPoly cHalf .one z`. -/
theorem condPoly_one_eq_mul {R : Type*} [Ring R] (cHalf z : R) :
    condPoly cHalf .one z = cHalf * (z * z + z) := by
  simp [condPoly, condPolyOne, sq]

/-- In any nontrivial commutative ring where `2 * cHalf = 1`, we have `(-1 : R) ≠ 1`. -/
theorem neg_one_ne_one_of_two_mul {R : Type*} [CommRing R] [Nontrivial R] {cHalf : R}
    (h2 : 2 * cHalf = 1) : (-1 : R) ≠ 1 := by
  intro h
  have htwo : (2 : R) = 0 := by
    calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
      _ = -1 + 1 := by rw [h]
      _ = 0 := neg_add_cancel 1
  have h01 : (0 : R) = 1 := by
    calc (0 : R) = 0 * cHalf := (zero_mul cHalf).symm
      _ = 2 * cHalf := by rw [htwo]
      _ = 1 := h2
  exact zero_ne_one h01

/-- Exactness of `condPolyNegOne` on `{-1, 0, 1}` (`main.tex:317-325`). -/
theorem condPolyNegOne_eq_eqIndicator {R : Type*} [CommRing R] [Nontrivial R] {cHalf z : R}
    (h2 : 2 * cHalf = 1) (hz : IsTernary z) :
    condPolyNegOne cHalf z = eqIndicator z (-1) := by
  have h10 : (1 : R) ≠ 0 := one_ne_zero
  have hm10 : (-1 : R) ≠ 0 := neg_ne_zero.mpr h10
  have hm11 : (-1 : R) ≠ 1 := neg_one_ne_one_of_two_mul h2
  rcases hz with rfl | rfl | rfl
  · rw [eqIndicator_of_eq rfl, condPolyNegOne]
    have hcalc : (-1 : R) ^ 2 - (-1 : R) = 2 := by ring
    rw [hcalc, mul_comm, h2]
  · rw [eqIndicator_of_ne hm10.symm, condPolyNegOne]
    ring
  · rw [eqIndicator_of_ne hm11.symm, condPolyNegOne]
    ring

/-- Exactness of `condPolyZero` on `{-1, 0, 1}` (`main.tex:327-328`). -/
theorem condPolyZero_eq_eqIndicator {R : Type*} [CommRing R] [Nontrivial R] {z : R}
    (hz : IsTernary z) :
    condPolyZero z = eqIndicator z 0 := by
  have h10 : (1 : R) ≠ 0 := one_ne_zero
  have hm10 : (-1 : R) ≠ 0 := neg_ne_zero.mpr h10
  rcases hz with rfl | rfl | rfl
  · rw [eqIndicator_of_ne hm10, condPolyZero]
    ring
  · rw [eqIndicator_of_eq rfl, condPolyZero]
    ring
  · rw [eqIndicator_of_ne h10, condPolyZero]
    ring

/-- Exactness of `condPolyOne` on `{-1, 0, 1}` (`main.tex:329-330`). -/
theorem condPolyOne_eq_eqIndicator {R : Type*} [CommRing R] [Nontrivial R] {cHalf z : R}
    (h2 : 2 * cHalf = 1) (hz : IsTernary z) :
    condPolyOne cHalf z = eqIndicator z 1 := by
  have h10 : (1 : R) ≠ 0 := one_ne_zero
  have hm11 : (-1 : R) ≠ 1 := neg_one_ne_one_of_two_mul h2
  rcases hz with rfl | rfl | rfl
  · rw [eqIndicator_of_ne hm11, condPolyOne]
    ring
  · rw [eqIndicator_of_ne h10.symm, condPolyOne]
    ring
  · rw [eqIndicator_of_eq rfl, condPolyOne]
    have hcalc : (1 : R) ^ 2 + (1 : R) = 2 := by ring
    rw [hcalc, mul_comm, h2]

/-- Unified exactness of all three degree-2 polynomials on `{-1, 0, 1}` (`main.tex:314-330`). -/
theorem condPoly_eq_eqIndicator {R : Type*} [CommRing R] [Nontrivial R] {cHalf z : R}
    (h2 : 2 * cHalf = 1) (κ : TernaryKey) (hz : IsTernary z) :
    condPoly cHalf κ z = eqIndicator z κ.toRing := by
  cases κ with
  | negOne => exact condPolyNegOne_eq_eqIndicator h2 hz
  | zero => exact condPolyZero_eq_eqIndicator hz
  | one => exact condPolyOne_eq_eqIndicator h2 hz

/-- Conditioned addition identity: `∑ i ∈ s, condPoly cHalf κ (z i) * t i = conditionedSum s t z κ`
for ternary `z` (`main.tex:314-330`). -/
theorem sum_condPoly_mul_eq_conditionedSum {ι R : Type*} [CommRing R] [Nontrivial R]
    {cHalf : R} (h2 : 2 * cHalf = 1) (s : Finset ι) (t z : ι → R) (κ : TernaryKey)
    (hz : ∀ i ∈ s, IsTernary (z i)) :
    ∑ i ∈ s, condPoly cHalf κ (z i) * t i = conditionedSum s t z κ.toRing := by
  rw [conditionedSum_eq_sum_eqIndicator]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [condPoly_eq_eqIndicator h2 κ (hz i hi)]

/-- Partition of unity for the three degree-2 polynomials: `P_{-1}(z) + P_0(z) + P_1(z) = 1`. -/
theorem condPoly_partition_of_unity {R : Type*} [CommRing R] {cHalf : R}
    (h2 : 2 * cHalf = 1) (z : R) :
    condPoly cHalf .negOne z + condPoly cHalf .zero z + condPoly cHalf .one z = 1 := by
  simp only [condPoly, condPolyNegOne, condPolyZero, condPolyOne]
  have hsum : cHalf * (z ^ 2 - z) + (1 - z ^ 2) + cHalf * (z ^ 2 + z) =
      1 + (2 * cHalf - 1) * z ^ 2 := by ring
  rw [hsum, h2]
  ring

/-- The sum `σ + τ = P_1(z) + P_{-1}(z)` equals `z²`, which equals the nonzero-response indicator
on `{-1, 0, 1}` (`main.tex:360-368`). -/
theorem condPolyOne_add_condPolyNegOne {R : Type*} [CommRing R] {cHalf : R}
    (h2 : 2 * cHalf = 1) (z : R) :
    condPolyOne cHalf z + condPolyNegOne cHalf z = z ^ 2 := by
  simp only [condPolyOne, condPolyNegOne]
  have hsum : cHalf * (z ^ 2 + z) + cHalf * (z ^ 2 - z) = (2 * cHalf) * z ^ 2 := by ring
  rw [hsum, h2, one_mul]

/-- For ternary `z`, `σ + τ = P_1(z) + P_{-1}(z)` equals `1` if `z ≠ 0` and `0` if `z = 0`. -/
theorem condPolyOne_add_condPolyNegOne_eq_ite {R : Type*} [CommRing R] [Nontrivial R]
    {cHalf z : R} (h2 : 2 * cHalf = 1) (hz : IsTernary z) :
    condPolyOne cHalf z + condPolyNegOne cHalf z =
      @ite _ (z ≠ 0) (Classical.propDecidable _) 1 0 := by
  rw [condPolyOne_add_condPolyNegOne h2]
  have h10 : (1 : R) ≠ 0 := one_ne_zero
  have hm10 : (-1 : R) ≠ 0 := neg_ne_zero.mpr h10
  rcases hz with rfl | rfl | rfl <;> simp [h10, hm10]

/-- Real-number specialization of `sum_condPoly_mul_eq_conditionedSum` (`cHalf = 1 / 2`). -/
theorem sum_condPoly_mul_eq_conditionedSum_real {ι : Type*} (s : Finset ι)
    (t z : ι → ℝ) (κ : TernaryKey) (hz : ∀ i ∈ s, IsTernary (z i)) :
    ∑ i ∈ s, condPoly (1 / 2 : ℝ) κ (z i) * t i = conditionedSum s t z κ.toRing :=
  sum_condPoly_mul_eq_conditionedSum (by norm_num) s t z κ hz

/-! ### Odd `ZMod p` exact half and fixed-point exactness over `ℤ` -/

/-- Explicit multiplicative inverse of `2` in `ZMod p` for odd `p`: `((p + 1) / 2 : ZMod p)`. -/
@[expose] def halfZMod (p : ℕ) : ZMod p :=
  (((p + 1) / 2 : ℕ) : ZMod p)

/-- For every odd modulus `p`, `2 * halfZMod p = 1` in `ZMod p`. -/
theorem two_mul_halfZMod {p : ℕ} (hp : Odd p) : (2 : ZMod p) * halfZMod p = 1 := by
  rcases hp with ⟨k, rfl⟩
  have hnat : 2 * ((2 * k + 1 + 1) / 2) = (2 * k + 1) + 1 := by omega
  have hcast : ((2 * ((2 * k + 1 + 1) / 2) : ℕ) : ZMod (2 * k + 1)) =
      (((2 * k + 1) + 1 : ℕ) : ZMod (2 * k + 1)) := congrArg Nat.cast hnat
  simpa [halfZMod, Nat.cast_mul, Nat.cast_add, ZMod.natCast_self] using hcast

/-- For every odd modulus `p`, `2` is a unit in `ZMod p`. -/
theorem isUnit_two_zmod {p : ℕ} (hp : Odd p) : IsUnit (2 : ZMod p) :=
  ⟨⟨2, halfZMod p, two_mul_halfZMod hp, (mul_comm _ _).trans (two_mul_halfZMod hp)⟩, rfl⟩

/-- For every odd modulus `p`, `halfZMod p` is a unit in `ZMod p`. -/
theorem isUnit_halfZMod {p : ℕ} (hp : Odd p) : IsUnit (halfZMod p) :=
  ⟨⟨halfZMod p, 2, (mul_comm _ _).trans (two_mul_halfZMod hp), two_mul_halfZMod hp⟩, rfl⟩

/-- Exactness of `condPoly (halfZMod p)` over `ZMod p` for every odd modulus `p > 1`. -/
theorem condPoly_zmod_eq_eqIndicator {p : ℕ} [Fact (1 < p)] (hp : Odd p)
    (κ : TernaryKey) {z : ZMod p} (hz : IsTernary z) :
    condPoly (halfZMod p) κ z = eqIndicator z κ.toRing :=
  condPoly_eq_eqIndicator (two_mul_halfZMod hp) κ hz

/-- Exact fixed-point arithmetic over `ℤ` with scale `2 ^ f` (`f ≥ 1`, cf. `main.tex:211-213, 448`):
for ternary `z ∈ {-1, 0, 1}` encoded as `ẑ = z * 2^f`, fixed-point multiplication
`fpMul a b = (a * b) / 2^f` evaluates the three degree-2 polynomials with zero rounding error. -/
theorem fixedPoint_condPoly_exact {f : ℕ} (hf : 1 ≤ f) {z : ℤ} (hz : IsTernary z) :
    let S : ℤ := (2 : ℤ) ^ f
    let zHat : ℤ := z * S
    let zSqHat : ℤ := (zHat * zHat) / S
    let halfHat : ℤ := (2 : ℤ) ^ (f - 1)
    (((zSqHat - zHat) * halfHat) / S = eqIndicator z (-1) * S) ∧
    (S - zSqHat = eqIndicator z 0 * S) ∧
    (((zSqHat + zHat) * halfHat) / S = eqIndicator z 1 * S) := by
  dsimp only
  have hSpos : (0 : ℤ) < (2 : ℤ) ^ f := by positivity
  have hS : (2 : ℤ) ^ f = 2 * (2 : ℤ) ^ (f - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hf, pow_succ']
  have hSq : (z * (2 : ℤ) ^ f * (z * (2 : ℤ) ^ f)) / (2 : ℤ) ^ f = z ^ 2 * (2 : ℤ) ^ f := by
    have hmul : z * (2 : ℤ) ^ f * (z * (2 : ℤ) ^ f) = (z ^ 2 * (2 : ℤ) ^ f) * (2 : ℤ) ^ f := by
      ring
    rw [hmul, Int.mul_ediv_cancel _ (ne_of_gt hSpos)]
  rw [hSq]
  rcases hz with rfl | rfl | rfl
  · refine ⟨?_, ?_, ?_⟩
    · rw [eqIndicator_of_eq rfl, one_mul]
      have hnum : (((-1 : ℤ) ^ 2 * (2 : ℤ) ^ f - (-1 : ℤ) * (2 : ℤ) ^ f) * (2 : ℤ) ^ (f - 1)) =
          (2 : ℤ) ^ f * (2 : ℤ) ^ f := by
        rw [hS]; ring
      rw [hnum, Int.mul_ediv_cancel _ (ne_of_gt hSpos)]
    · rw [eqIndicator_of_ne (by decide)]
      ring
    · rw [eqIndicator_of_ne (by decide)]
      simp
  · refine ⟨?_, ?_, ?_⟩
    · rw [eqIndicator_of_ne (by decide)]
      simp
    · rw [eqIndicator_of_eq rfl]
      ring
    · rw [eqIndicator_of_ne (by decide)]
      simp
  · refine ⟨?_, ?_, ?_⟩
    · rw [eqIndicator_of_ne (by decide)]
      simp
    · rw [eqIndicator_of_ne (by decide)]
      ring
    · rw [eqIndicator_of_eq rfl, one_mul]
      have hnum : (((1 : ℤ) ^ 2 * (2 : ℤ) ^ f + (2 : ℤ) ^ f) * (2 : ℤ) ^ (f - 1)) =
          (2 : ℤ) ^ f * (2 : ℤ) ^ f := by
        rw [hS]; ring
      rw [hnum, Int.mul_ediv_cancel _ (ne_of_gt hSpos)]

/-! ### 3-Estimates Algorithm 1 recurrence and equivalence to Section 2 equations -/

/-- State `(y, δ, θ)` of the 3-Estimates algorithm on `n` sources and `k` queries
(`main.tex:149-172, 347-391`). -/
@[ext] structure ThreeEstimatesState (R : Type*) (n k : ℕ) where
  /-- Estimated truth value `y^j` for each query `j : Fin k`. -/
  truth : Fin k → R
  /-- Estimated difficulty score `δ^j` for each query `j : Fin k`. -/
  difficulty : Fin k → R
  /-- Estimated untrustworthiness `θ^i` for each source `i : Fin n`. -/
  untrust : Fin n → R

/-- One iteration of Algorithm 1 (`alg:3est`, `main.tex:364-386`) over a commutative ring `R`,
parameterized by an inverse map `invFn` (representing `Π_inv`), normalization maps
`normY`, `normDelta`, `normTheta`, and precomputed indicator matrices `σ^{ij}, τ^{ij}`. -/
@[expose] def threeEstimatesStep {R : Type*} [CommRing R] {n k : ℕ}
    (invFn : R → R)
    (normY : (Fin k → R) → Fin k → R)
    (normDelta : (Fin k → R) → Fin k → R)
    (normTheta : (Fin n → R) → Fin n → R)
    (σ τ : Fin n → Fin k → R)
    (st : ThreeEstimatesState R n k) : ThreeEstimatesState R n k :=
  let yRaw : Fin k → R := fun j =>
    let posViews := ∑ i : Fin n, σ i j * (1 - st.untrust i * st.difficulty j)
    let negViews := ∑ i : Fin n, τ i j * (st.untrust i * st.difficulty j)
    let nbViews := ∑ i : Fin n, (σ i j + τ i j)
    (posViews + negViews) * invFn nbViews
  let y := normY yRaw
  let deltaRaw : Fin k → R := fun j =>
    let posViews := ∑ i : Fin n, σ i j * (1 - y j) * invFn (st.untrust i)
    let negViews := ∑ i : Fin n, τ i j * y j * invFn (st.untrust i)
    let nbViews := ∑ i : Fin n, (σ i j + τ i j)
    (posViews + negViews) * invFn nbViews
  let delta := normDelta deltaRaw
  let thetaRaw : Fin n → R := fun i =>
    let posFacts := ∑ j : Fin k, σ i j * (1 - y j) * invFn (delta j)
    let negFacts := ∑ j : Fin k, τ i j * y j * invFn (delta j)
    let nbFacts := ∑ j : Fin k, (σ i j + τ i j)
    (posFacts + negFacts) * invFn nbFacts
  let theta := normTheta thetaRaw
  ⟨y, delta, theta⟩

/-- Full `T`-iteration run of Algorithm 1 (`alg:3est`, `main.tex:352-386`) from initial constants
`theta0` (0.4 in the paper) and `delta0` (0.1 in the paper) and degree-2 indicators
`σ^{ij} = condPolyOne cHalf (v^{ij})` and `τ^{ij} = condPolyNegOne cHalf (v^{ij})`. -/
@[expose] def threeEstimatesRun {R : Type*} [CommRing R] {n k : ℕ}
    (cHalf theta0 delta0 : R)
    (invFn : R → R)
    (normY : (Fin k → R) → Fin k → R)
    (normDelta : (Fin k → R) → Fin k → R)
    (normTheta : (Fin n → R) → Fin n → R)
    (T : ℕ) (v : Fin n → Fin k → R) : ThreeEstimatesState R n k :=
  let σ : Fin n → Fin k → R := fun i j => condPolyOne cHalf (v i j)
  let τ : Fin n → Fin k → R := fun i j => condPolyNegOne cHalf (v i j)
  let init : ThreeEstimatesState R n k :=
    ⟨fun _ => 0, fun _ => delta0, fun _ => theta0⟩
  (threeEstimatesStep invFn normY normDelta normTheta σ τ)^[T] init

/-- The Section 2 3-Estimates truth-value numerator
`∑_{i : v^{ij} = 1} (1 - δ^j θ^i) + ∑_{i : v^{ij} = -1} δ^j θ^i` (`main.tex:166-171`). -/
noncomputable def threeEstimatesTruthNum {R : Type*} [CommRing R] {n k : ℕ}
    (v : Fin n → Fin k → R) (δ : Fin k → R) (θ : Fin n → R) (j : Fin k) : R :=
  conditionedSum Finset.univ (fun i => 1 - δ j * θ i) (fun i => v i j) 1 +
    conditionedSum Finset.univ (fun i => δ j * θ i) (fun i => v i j) (-1)

/-- Number `λ^j` of responding sources on query `j` (`v^{ij} ∈ {-1, 1}`, `main.tex:164`). -/
noncomputable def respondingSourcesCount {R : Type*} [CommRing R] {n k : ℕ}
    (v : Fin n → Fin k → R) (j : Fin k) : R :=
  conditionedSum Finset.univ (fun _ => (1 : R)) (fun i => v i j) 1 +
    conditionedSum Finset.univ (fun _ => (1 : R)) (fun i => v i j) (-1)

/-- Equivalence of Algorithm 1's polynomial truth-value update (`main.tex:366-369`) with the
Section 2 filtered-sum 3-Estimates equation (`main.tex:166-171`) for ternary views. -/
theorem threeEstimatesStep_truth_eq_sec2 {R : Type*} [CommRing R] [Nontrivial R] {n k : ℕ}
    {cHalf : R} (h2 : 2 * cHalf = 1)
    (invFn : R → R)
    (normY : (Fin k → R) → Fin k → R)
    (normDelta : (Fin k → R) → Fin k → R)
    (normTheta : (Fin n → R) → Fin n → R)
    (v : Fin n → Fin k → R) (hv : ∀ i j, IsTernary (v i j))
    (st : ThreeEstimatesState R n k) :
    (threeEstimatesStep invFn normY normDelta normTheta
      (fun i j => condPolyOne cHalf (v i j))
      (fun i j => condPolyNegOne cHalf (v i j)) st).truth =
    normY (fun j =>
      threeEstimatesTruthNum v st.difficulty st.untrust j *
        invFn (respondingSourcesCount v j)) := by
  dsimp only [threeEstimatesStep]
  congr 1
  funext j
  have hpos :
      ∑ i : Fin n, condPolyOne cHalf (v i j) * (1 - st.untrust i * st.difficulty j) =
        conditionedSum Finset.univ (fun i => 1 - st.difficulty j * st.untrust i)
          (fun i => v i j) 1 := by
    have h1 := sum_condPoly_mul_eq_conditionedSum h2 Finset.univ
      (fun i => 1 - st.difficulty j * st.untrust i) (fun i => v i j) .one
      (fun i _ => hv i j)
    simpa [condPoly, TernaryKey.toRing, mul_comm] using h1
  have hneg :
      ∑ i : Fin n, condPolyNegOne cHalf (v i j) * (st.untrust i * st.difficulty j) =
        conditionedSum Finset.univ (fun i => st.difficulty j * st.untrust i)
          (fun i => v i j) (-1) := by
    have h1 := sum_condPoly_mul_eq_conditionedSum h2 Finset.univ
      (fun i => st.difficulty j * st.untrust i) (fun i => v i j) .negOne
      (fun i _ => hv i j)
    simpa [condPoly, TernaryKey.toRing, mul_comm] using h1
  have hnb :
      ∑ i : Fin n, (condPolyOne cHalf (v i j) + condPolyNegOne cHalf (v i j)) =
        respondingSourcesCount v j := by
    rw [Finset.sum_add_distrib, respondingSourcesCount]
    have h1 := sum_condPoly_mul_eq_conditionedSum h2 Finset.univ
      (fun _ => (1 : R)) (fun i => v i j) .one (fun i _ => hv i j)
    have h2' := sum_condPoly_mul_eq_conditionedSum h2 Finset.univ
      (fun _ => (1 : R)) (fun i => v i j) .negOne (fun i _ => hv i j)
    simp only [condPoly, TernaryKey.toRing, mul_one] at h1 h2'
    rw [h1, h2']
  rw [hpos, hneg, hnb, threeEstimatesTruthNum]

/-- Equivalence of Algorithm 1's difficulty and untrustworthiness updates (`main.tex:372-385`)
with their filtered-sum forms on ternary views. -/
theorem threeEstimatesStep_difficulty_and_untrust_eq_filtered
    {R : Type*} [CommRing R] [Nontrivial R] {n k : ℕ}
    {cHalf : R} (h2 : 2 * cHalf = 1)
    (invFn : R → R)
    (normY : (Fin k → R) → Fin k → R)
    (normDelta : (Fin k → R) → Fin k → R)
    (normTheta : (Fin n → R) → Fin n → R)
    (v : Fin n → Fin k → R) (hv : ∀ i j, IsTernary (v i j))
    (st : ThreeEstimatesState R n k) :
    let next := threeEstimatesStep invFn normY normDelta normTheta
      (fun i j => condPolyOne cHalf (v i j))
      (fun i j => condPolyNegOne cHalf (v i j)) st
    next.difficulty = normDelta (fun j =>
      (conditionedSum Finset.univ (fun i => (1 - next.truth j) * invFn (st.untrust i))
          (fun i => v i j) 1 +
        conditionedSum Finset.univ (fun i => next.truth j * invFn (st.untrust i))
          (fun i => v i j) (-1)) *
        invFn (respondingSourcesCount v j)) ∧
    next.untrust = normTheta (fun i =>
      (conditionedSum Finset.univ (fun j => (1 - next.truth j) * invFn (next.difficulty j))
          (fun j => v i j) 1 +
        conditionedSum Finset.univ (fun j => next.truth j * invFn (next.difficulty j))
          (fun j => v i j) (-1)) *
        invFn (conditionedSum Finset.univ (fun _ => (1 : R)) (fun j => v i j) 1 +
          conditionedSum Finset.univ (fun _ => (1 : R)) (fun j => v i j) (-1))) := by
  dsimp only [threeEstimatesStep]
  set y : Fin k → R := normY (fun j =>
    (∑ i : Fin n, condPolyOne cHalf (v i j) * (1 - st.untrust i * st.difficulty j) +
      ∑ i : Fin n, condPolyNegOne cHalf (v i j) * (st.untrust i * st.difficulty j)) *
      invFn (∑ i : Fin n, (condPolyOne cHalf (v i j) + condPolyNegOne cHalf (v i j))))
  set δ : Fin k → R := normDelta (fun j =>
    (∑ i : Fin n, condPolyOne cHalf (v i j) * (1 - y j) * invFn (st.untrust i) +
      ∑ i : Fin n, condPolyNegOne cHalf (v i j) * y j * invFn (st.untrust i)) *
      invFn (∑ i : Fin n, (condPolyOne cHalf (v i j) + condPolyNegOne cHalf (v i j))))
  constructor
  · dsimp only [δ]
    congr 1
    funext j
    have hpos :
        ∑ i : Fin n, condPolyOne cHalf (v i j) * (1 - y j) * invFn (st.untrust i) =
          conditionedSum Finset.univ (fun i => (1 - y j) * invFn (st.untrust i))
            (fun i => v i j) 1 := by
      have h1 := sum_condPoly_mul_eq_conditionedSum h2 Finset.univ
        (fun i => (1 - y j) * invFn (st.untrust i)) (fun i => v i j) .one
        (fun i _ => hv i j)
      simpa [condPoly, TernaryKey.toRing, mul_assoc] using h1
    have hneg :
        ∑ i : Fin n, condPolyNegOne cHalf (v i j) * y j * invFn (st.untrust i) =
          conditionedSum Finset.univ (fun i => y j * invFn (st.untrust i))
            (fun i => v i j) (-1) := by
      have h1 := sum_condPoly_mul_eq_conditionedSum h2 Finset.univ
        (fun i => y j * invFn (st.untrust i)) (fun i => v i j) .negOne
        (fun i _ => hv i j)
      simpa [condPoly, TernaryKey.toRing, mul_assoc] using h1
    have hnb :
        ∑ i : Fin n, (condPolyOne cHalf (v i j) + condPolyNegOne cHalf (v i j)) =
          respondingSourcesCount v j := by
      rw [Finset.sum_add_distrib, respondingSourcesCount]
      have h1 := sum_condPoly_mul_eq_conditionedSum h2 Finset.univ
        (fun _ => (1 : R)) (fun i => v i j) .one (fun i _ => hv i j)
      have h2' := sum_condPoly_mul_eq_conditionedSum h2 Finset.univ
        (fun _ => (1 : R)) (fun i => v i j) .negOne (fun i _ => hv i j)
      simp only [condPoly, TernaryKey.toRing, mul_one] at h1 h2'
      rw [h1, h2']
    rw [hpos, hneg, hnb]
  · congr 1
    funext i
    have hpos :
        ∑ j : Fin k, condPolyOne cHalf (v i j) * (1 - y j) * invFn (δ j) =
          conditionedSum Finset.univ (fun j => (1 - y j) * invFn (δ j))
            (fun j => v i j) 1 := by
      have h1 := sum_condPoly_mul_eq_conditionedSum h2 Finset.univ
        (fun j => (1 - y j) * invFn (δ j)) (fun j => v i j) .one
        (fun j _ => hv i j)
      simpa [condPoly, TernaryKey.toRing, mul_assoc] using h1
    have hneg :
        ∑ j : Fin k, condPolyNegOne cHalf (v i j) * y j * invFn (δ j) =
          conditionedSum Finset.univ (fun j => y j * invFn (δ j))
            (fun j => v i j) (-1) := by
      have h1 := sum_condPoly_mul_eq_conditionedSum h2 Finset.univ
        (fun j => y j * invFn (δ j)) (fun j => v i j) .negOne
        (fun j _ => hv i j)
      simpa [condPoly, TernaryKey.toRing, mul_assoc] using h1
    have hnb :
        ∑ j : Fin k, (condPolyOne cHalf (v i j) + condPolyNegOne cHalf (v i j)) =
          conditionedSum Finset.univ (fun _ => (1 : R)) (fun j => v i j) 1 +
            conditionedSum Finset.univ (fun _ => (1 : R)) (fun j => v i j) (-1) := by
      rw [Finset.sum_add_distrib]
      have h1 := sum_condPoly_mul_eq_conditionedSum h2 Finset.univ
        (fun _ => (1 : R)) (fun j => v i j) .one (fun j _ => hv i j)
      have h2' := sum_condPoly_mul_eq_conditionedSum h2 Finset.univ
        (fun _ => (1 : R)) (fun j => v i j) .negOne (fun j _ => hv i j)
      simp only [condPoly, TernaryKey.toRing, mul_one] at h1 h2'
      rw [h1, h2']
    rw [hpos, hneg, hnb]

/-! ### Newton–Raphson reciprocal iteration (`Π_inv`, Section 4.1) -/

/-- One Newton–Raphson reciprocal iteration `x ↦ x * (2 - a * x)` over any ring `R`
(cf. `main.tex:275-289`). -/
@[expose] def newtonInvStep {R : Type*} [Ring R] (a x : R) : R :=
  x * (2 - a * x)

/-- `r` iterations of the Newton–Raphson reciprocal recurrence from initial guess `x₀`. -/
@[expose] def newtonInvIter {R : Type*} [Ring R] (a x₀ : R) : ℕ → R
  | 0 => x₀
  | r + 1 => newtonInvStep a (newtonInvIter a x₀ r)

/-- Exact quadratic error identity for Newton–Raphson inversion:
`1 - a * newtonInvIter a x₀ r = (1 - a * x₀) ^ (2 ^ r)`. -/
theorem one_sub_mul_newtonInvIter {R : Type*} [CommRing R] (a x₀ : R) (r : ℕ) :
    1 - a * newtonInvIter a x₀ r = (1 - a * x₀) ^ (2 ^ r) := by
  induction r with
  | zero => simp [newtonInvIter]
  | succ r ih =>
    calc 1 - a * newtonInvIter a x₀ (r + 1)
        = (1 - a * newtonInvIter a x₀ r) ^ 2 := by
            simp only [newtonInvIter, newtonInvStep]
            ring
      _ = ((1 - a * x₀) ^ (2 ^ r)) ^ 2 := by rw [ih]
      _ = (1 - a * x₀) ^ (2 ^ (r + 1)) := by
            rw [← pow_mul, pow_succ]

/-- Quadratic convergence of Newton–Raphson inversion over `ℝ`: whenever `a ≠ 0` and
`|1 - a * x₀| < 1` (equivalently `0 < a * x₀ < 2`), `newtonInvIter a x₀ r → a⁻¹`. -/
theorem tendsto_newtonInvIter {a x₀ : ℝ} (ha : a ≠ 0) (h0 : |1 - a * x₀| < 1) :
    Tendsto (newtonInvIter a x₀) atTop (𝓝 a⁻¹) := by
  have h2pow : Tendsto (fun r : ℕ => 2 ^ r) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => le_trans hn Nat.lt_two_pow_self.le⟩
  have hpow : Tendsto (fun r : ℕ => (1 - a * x₀) ^ (2 ^ r)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h0).comp h2pow
  have hlim : Tendsto (fun r : ℕ => a⁻¹ * (1 - (1 - a * x₀) ^ (2 ^ r))) atTop (𝓝 (a⁻¹ * (1 - 0))) :=
    (tendsto_const_nhds.sub hpow).const_mul a⁻¹
  have heq : (fun r : ℕ => a⁻¹ * (1 - (1 - a * x₀) ^ (2 ^ r))) = newtonInvIter a x₀ := by
    funext r
    rw [← one_sub_mul_newtonInvIter a x₀ r]
    field_simp [ha]
    ring
  rw [heq] at hlim
  simpa using hlim

/-! ### Section 4.2: Linear normalization and Cosine sign-free reciprocal -/

/-- The pre-computed linear normalization `h(x) = 0.5 x + 0.25` from Section 4.2
(`main.tex:419-420`). -/
@[expose] noncomputable def linearNorm (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x + (1 / 4 : ℝ)

/-- `linearNorm` maps `[0, 1]` into `[1/4, 3/4] ⊆ (0, 1)`. -/
theorem linearNorm_mem_Icc_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    linearNorm x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ) := by
  constructor <;> dsimp [linearNorm] <;> linarith [hx.1, hx.2]

/-- Exact characterization of when `linearNorm x ∈ [0, 1]`: iff `x ∈ [-1/2, 3/2]`. -/
theorem linearNorm_mem_unitIcc_iff (x : ℝ) :
    linearNorm x ∈ Set.Icc (0 : ℝ) 1 ↔ x ∈ Set.Icc (-1 / 2 : ℝ) (3 / 2 : ℝ) := by
  constructor
  · rintro ⟨h1, h2⟩
    dsimp [linearNorm] at h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    dsimp [linearNorm]
    constructor <;> linarith

/-- Cosine sign-free reciprocal identity (`main.tex:431-433`): for every nonzero element `x` of a
field `F`, inverting `x²` and multiplying by `x` recovers `x⁻¹`. -/
theorem mul_sq_inv_eq_inv {F : Type*} [Field F] {x : F} (hx : x ≠ 0) :
    x * (x ^ 2)⁻¹ = x⁻¹ := by
  field_simp [hx]

/-- Over `ℝ`, for every `x ≠ 0`, `x² > 0` (so `Π_inv` on positive inputs applies) and
`x * (x²)⁻¹` equals `|x|⁻¹ * sign(x) = x⁻¹` (`main.tex:426-433`). -/
theorem cosine_signFree_inv_real {x : ℝ} (hx : x ≠ 0) :
    0 < x ^ 2 ∧ x * (x ^ 2)⁻¹ = (|x|)⁻¹ * (if 0 < x then (1 : ℝ) else -1) ∧
      x * (x ^ 2)⁻¹ = x⁻¹ := by
  refine ⟨sq_pos_of_ne_zero hx, ?_, mul_sq_inv_eq_inv hx⟩
  rw [mul_sq_inv_eq_inv hx]
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hnot : ¬ (0 < x) := not_lt.mpr (le_of_lt hneg)
    rw [ite_eq_right hnot, abs_of_neg hneg]
    field_simp [hx]
  · rw [ite_eq_left hpos, abs_of_pos hpos, mul_one]

/-- Termwise sign preservation for the Cosine cubic replacement `θ³ ↦ θ` (`main.tex:439-442`):
each individual factor `θ³` has the exact same sign as `θ`. -/
theorem cube_sign_eq_real (θ : ℝ) :
    (0 < θ ^ 3 ↔ 0 < θ) ∧ (θ ^ 3 < 0 ↔ θ < 0) := by
  have hcube : θ ^ 3 = θ ^ 2 * θ := by ring
  constructor
  · constructor
    · intro h
      by_contra hle
      push Not at hle
      have : θ ^ 3 ≤ 0 := by rw [hcube]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg θ) hle
      linarith
    · intro h
      exact pow_pos h 3
  · constructor
    · intro h
      by_contra hge
      push Not at hge
      have : 0 ≤ θ ^ 3 := by rw [hcube]; exact mul_nonneg (sq_nonneg θ) hge
      linarith
    · intro h
      rw [hcube]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (ne_of_lt h)) h

end Papers.arxiv_2305_14727
