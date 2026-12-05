module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Logarithm of
   multivector in real 3D Clifford algebras", arXiv:2305.09469,
   https://arxiv.org/abs/2305.09469. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09469.Basis3D
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Topology.Algebra.CliffordAlgebra.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Closed-Form `NormedSpace.exp` Identities and Canonical 3D Clifford Isomorphisms

Provides `CompleteSpace` for `Cl(p, q)`, closed-form `NormedSpace.exp` evaluations on idempotent
and quadratic-relation elements (`u^2 = -1`, `u^2 = 1`, `n^2 = 0`), and the explicit `ℝ`-algebra
isomorphisms `Cl(0,3) ≃ ℍ × ℍ`, `Cl(3,0) ≃ Cl(1,2)`, `Cl(3,0) ≃ M₂(ℂ)`, `Cl(1,2) ≃ M₂(ℂ)`,
and `Cl(2,1) ≃ M₂(ℝ) × M₂(ℝ)`.

## Main declarations

* `instCompleteSpaceRealClifford`: completeness of finite-dimensional real Clifford algebras.
* `exp_smul_of_sq_eq_neg_one`, `exp_smul_of_sq_eq_one`, `exp_of_sq_eq_zero`, `exp_idem_split`,
  `exp_idem_neg_sq`, `exp_idem_pos_sq`, `exp_idem_zero_sq`: closed-form `NormedSpace.exp` lemmas.
* `cl03EquivQuatProd`, `cl30EquivCl12`, `cl30EquivMatComplex`, `cl12EquivMatComplex`,
  `cl21EquivMatProd`: canonical `ℝ`-algebra isomorphisms.

## Source correspondence

Corresponds to Sections 3–5 of A. Acus and A. Dargys, `arXiv:2305.09469`.

## Formalization Notes

See `README.md#formalization-notes` for the `Cl(3,0) ≃ Cl(1,2)` sign table discrepancy in
Section 4 (`logarithm3D.tex:892-896`).
-/

public section

namespace Papers.arxiv_2305_09469

open CliffordAlgebra TauCeti
open scoped Quaternion

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-! ### `CompleteSpace` and Closed-Form `NormedSpace.exp` Lemmas -/

section ExpHelpers

/-- Every real Clifford algebra `Cl(p, q)` is complete as a finite-dimensional normed space. -/
noncomputable scoped instance instCompleteSpaceRealClifford (p q : ℕ) :
    CompleteSpace (CliffordAlgebra (realCliffordForm p q)) :=
  FiniteDimensional.completeSpace ℝ _

/-- Closed-form exponential for a generator `u` with `u * u = -1`. -/
theorem exp_smul_of_sq_eq_neg_one {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {u : A} (hu : u * u = -1) (θ : ℝ) :
    NormedSpace.exp (θ • u) = Real.cos θ • (1 : A) + Real.sin θ • u := by
  rw [NormedSpace.exp_eq_tsum ℚ]
  dsimp only
  have hpow : ∀ n : ℕ, u ^ (2 * n) = (-1 : ℝ) ^ n • (1 : A) ∧
      u ^ (2 * n + 1) = (-1 : ℝ) ^ n • u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        refine ⟨?_, ?_⟩
        · rw [Nat.mul_succ, pow_add, ih.1, pow_two, hu, smul_mul_assoc, one_mul,
            smul_neg, ← neg_smul, pow_succ]
          congr 1; ring
        · have hexp_idx : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by ring
          rw [hexp_idx, pow_add, ih.2, pow_two, hu, smul_mul_assoc, mul_neg, mul_one,
            smul_neg, ← neg_smul, pow_succ]
          congr 1; ring
  have hrat : ∀ (n : ℕ) (x : A),
      ((Nat.factorial n : ℚ)⁻¹) • x = ((Nat.factorial n : ℝ)⁻¹) • x := by
    intro n x
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    push_cast; rfl
  have heven : Summable fun n : ℕ ↦
      (θ ^ (2 * n) * (-1 : ℝ) ^ n / (Nat.factorial (2 * n) : ℝ)) • (1 : A) := by
    have hs : Summable fun n : ℕ ↦
        ((-1 : ℝ) ^ n * θ ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) :=
      (Real.hasSum_cos θ).summable
    exact (hs.smul_const (1 : A)).congr fun n ↦ by congr 1; ring
  have hodd : Summable fun n : ℕ ↦
      (θ ^ (2 * n + 1) * (-1 : ℝ) ^ n / (Nat.factorial (2 * n + 1) : ℝ)) • u := by
    have hs : Summable fun n : ℕ ↦
        ((-1 : ℝ) ^ n * θ ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ)) :=
      (Real.hasSum_sin θ).summable
    exact (hs.smul_const u).congr fun n ↦ by congr 1; ring
  have hcos : (∑' n : ℕ, (θ ^ (2 * n) * (-1 : ℝ) ^ n / (Nat.factorial (2 * n) : ℝ)) • (1 : A)) =
      Real.cos θ • (1 : A) := by
    have hs : Summable fun n : ℕ ↦
        (θ ^ (2 * n) * (-1 : ℝ) ^ n / (Nat.factorial (2 * n) : ℝ)) :=
      (Real.hasSum_cos θ).summable.congr fun n ↦ by ring
    rw [hs.tsum_smul_const (1 : A)]
    congr 1
    simpa [mul_comm] using (Real.hasSum_cos θ).tsum_eq
  have hsin : (∑' n : ℕ,
      (θ ^ (2 * n + 1) * (-1 : ℝ) ^ n / (Nat.factorial (2 * n + 1) : ℝ)) • u) =
      Real.sin θ • u := by
    have hs : Summable fun n : ℕ ↦
        (θ ^ (2 * n + 1) * (-1 : ℝ) ^ n / (Nat.factorial (2 * n + 1) : ℝ)) :=
      (Real.hasSum_sin θ).summable.congr fun n ↦ by ring
    rw [hs.tsum_smul_const u]
    congr 1
    simpa [mul_comm] using (Real.hasSum_sin θ).tsum_eq
  have h_even_sum : Summable fun k : ℕ ↦ ((Nat.factorial (2 * k) : ℚ)⁻¹) • (θ • u) ^ (2 * k) := by
    refine heven.congr fun k ↦ ?_
    simp only [hrat, smul_pow, (hpow k).1, smul_smul]; congr 1; ring
  have h_odd_sum : Summable fun k : ℕ ↦
      ((Nat.factorial (2 * k + 1) : ℚ)⁻¹) • (θ • u) ^ (2 * k + 1) := by
    refine hodd.congr fun k ↦ ?_
    simp only [hrat, smul_pow, (hpow k).2, smul_smul]; congr 1; ring
  have htsum_even :
      (∑' k : ℕ, ((Nat.factorial (2 * k) : ℚ)⁻¹) • (θ • u) ^ (2 * k)) = Real.cos θ • (1 : A) := by
    rw [← hcos]
    congr 1 with k
    simp only [hrat, smul_pow, (hpow k).1, smul_smul]; congr 1; ring
  have htsum_odd :
      (∑' k : ℕ, ((Nat.factorial (2 * k + 1) : ℚ)⁻¹) • (θ • u) ^ (2 * k + 1)) = Real.sin θ • u := by
    rw [← hsin]
    congr 1 with k
    simp only [hrat, smul_pow, (hpow k).2, smul_smul]; congr 1; ring
  exact ((h_even_sum.hasSum_iff.mpr htsum_even).even_add_odd
    (h_odd_sum.hasSum_iff.mpr htsum_odd)).tsum_eq

/-- Closed-form exponential for a unit idempotent split: if `p * p = p` and `p` commutes with
`x` and `y`, then `exp (p * x + (1 - p) * y) = p * exp x + (1 - p) * exp y`. -/
theorem exp_idem_split {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {p x y : A} (hp : p * p = p) (hpx : Commute p x) (hpy : Commute p y) :
    NormedSpace.exp (p * x + (1 - p) * y) =
      p * NormedSpace.exp x + (1 - p) * NormedSpace.exp y := by
  let q := 1 - p
  have hq : q * q = q := by
    change (1 - p) * (1 - p) = 1 - p
    simp only [sub_mul, mul_sub, one_mul, mul_one, hp]; abel
  have hpq : p * q = 0 := by
    change p * (1 - p) = 0
    rw [mul_sub, mul_one, hp, sub_self]
  have hqp : q * p = 0 := by
    change (1 - p) * p = 0
    rw [sub_mul, one_mul, hp, sub_self]
  have hqx : Commute q x := (Commute.one_left x).sub_left hpx
  have hqy : Commute q y := (Commute.one_left y).sub_left hpy
  have hcomm_xy : Commute (p * x) (q * y) := by
    rw [Commute, SemiconjBy]
    calc (p * x) * (q * y) = p * (x * q) * y := by noncomm_ring
      _ = p * (q * x) * y := by rw [hqx.eq]
      _ = (p * q) * (x * y) := by noncomm_ring
      _ = 0 := by rw [hpq, zero_mul]
      _ = (q * p) * (y * x) := by rw [hqp, zero_mul]
      _ = q * (p * y) * x := by noncomm_ring
      _ = (q * y) * (p * x) := by rw [hpy.eq]; noncomm_ring
  have hexp_mul_idem : ∀ {e z : A}, e * e = e → Commute e z →
      NormedSpace.exp (e * z) = (1 - e) + e * NormedSpace.exp z := by
    intro e z he hez
    have hpow : ∀ n : ℕ, (e * z) ^ (n + 1) = e * z ^ (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [pow_succ, ih]
          calc (e * z ^ (n + 1)) * (e * z) = e * (z ^ (n + 1) * e) * z := by noncomm_ring
            _ = e * (e * z ^ (n + 1)) * z := by rw [(hez.pow_right (n + 1)).eq]
            _ = (e * e) * (z ^ (n + 1) * z) := by noncomm_ring
            _ = e * z ^ (n + 2) := by rw [he, ← pow_succ]
    have hsum_ez : Summable fun n : ℕ ↦ ((Nat.factorial n : ℚ)⁻¹) • (e * z) ^ n := by
      simpa [NormedSpace.expSeries_apply_eq] using
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (e * z)).summable
    have hsum_z : Summable fun n : ℕ ↦ ((Nat.factorial n : ℚ)⁻¹) • z ^ n := by
      simpa [NormedSpace.expSeries_apply_eq] using
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) z).summable
    have ht1 := hsum_ez.tsum_eq_zero_add
    have ht2 := hsum_z.tsum_eq_zero_add
    have hcont : Continuous (fun w : A ↦ e * w) := continuous_const.mul continuous_id
    have hmul_sum : e * (∑' n : ℕ, ((Nat.factorial (n + 1) : ℚ)⁻¹) • z ^ (n + 1)) =
        ∑' n : ℕ, ((Nat.factorial (n + 1) : ℚ)⁻¹) • (e * z) ^ (n + 1) := by
      change (AddMonoidHom.mulLeft e)
          (∑' n : ℕ, ((Nat.factorial (n + 1) : ℚ)⁻¹) • z ^ (n + 1)) = _
      rw [((summable_nat_add_iff 1).mpr hsum_z).map_tsum (AddMonoidHom.mulLeft e) hcont]
      congr 1 with n
      simp only [AddMonoidHom.coe_mulLeft, mul_smul_comm, hpow]
    rw [NormedSpace.exp_eq_tsum ℚ]
    dsimp only
    rw [ht1, ← hmul_sum, ht2]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
    rw [mul_add, mul_one]
    abel
  rw [NormedSpace.exp_add_of_commute hcomm_xy]
  rw [hexp_mul_idem hp hpx, hexp_mul_idem hq hqy]
  have h1q : (1 - q) = p := by simp [q]
  rw [h1q]
  have hp_exp : Commute p (NormedSpace.exp x) := hpx.exp_right
  have h1 : q * (q * NormedSpace.exp y) = (q * q) * NormedSpace.exp y := (mul_assoc _ _ _).symm
  have h2 : (p * NormedSpace.exp x) * p = (p * p) * NormedSpace.exp x := by
    rw [mul_assoc, ← hp_exp.eq, ← mul_assoc]
  have h3 : (p * NormedSpace.exp x) * (q * NormedSpace.exp y) = 0 := by
    have hqx_exp : Commute q (NormedSpace.exp x) := hqx.exp_right
    calc (p * NormedSpace.exp x) * (q * NormedSpace.exp y)
        = p * (NormedSpace.exp x * q) * NormedSpace.exp y := by noncomm_ring
      _ = p * (q * NormedSpace.exp x) * NormedSpace.exp y := by rw [hqx_exp.eq]
      _ = (p * q) * (NormedSpace.exp x * NormedSpace.exp y) := by noncomm_ring
      _ = 0 := by rw [hpq, zero_mul]
  calc (q + p * NormedSpace.exp x) * (p + q * NormedSpace.exp y)
      = q * p + q * (q * NormedSpace.exp y) + (p * NormedSpace.exp x) * p +
          (p * NormedSpace.exp x) * (q * NormedSpace.exp y) := by noncomm_ring
    _ = p * NormedSpace.exp x + q * NormedSpace.exp y := by
          rw [hqp, h1, h2, h3, hq, hp, zero_add, add_zero, add_comm]

/-- Closed-form exponential for a generator `u` with `u * u = 1`. -/
theorem exp_smul_of_sq_eq_one {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {u : A} (hu : u * u = 1) (θ : ℝ) :
    NormedSpace.exp (θ • u) = Real.cosh θ • (1 : A) + Real.sinh θ • u := by
  let p : A := (2 : ℝ)⁻¹ • (1 + u)
  let q : A := (2 : ℝ)⁻¹ • (1 - u)
  have h1mp : 1 - p = q := by
    dsimp [p, q]
    rw [← one_smul ℝ (1 : A)]
    module
  have hp : p * p = p := by
    simp only [p, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hmul : (1 + u) * (1 + u) = (2 : ℝ) • (1 + u) := by
      calc (1 + u) * (1 + u) = 1 + u + u + u * u := by noncomm_ring
        _ = (2 : ℝ) • (1 + u) := by rw [hu, two_smul]; abel
    rw [hmul, smul_smul]; norm_num
  have hcomm : Commute p (θ • (1 : A)) ∧ Commute p ((-θ) • (1 : A)) := by
    constructor <;> exact (Commute.one_right p).smul_right _
  have hsplit : p * (θ • (1 : A)) + (1 - p) * ((-θ) • (1 : A)) = θ • u := by
    rw [h1mp]
    simp only [p, q, mul_smul_comm, mul_one, smul_smul]
    module
  rw [← hsplit, exp_idem_split hp hcomm.1 hcomm.2, h1mp,
    NormedSpace.exp_real_smul_one, NormedSpace.exp_real_smul_one]
  simp only [p, q, mul_smul_comm, mul_one, smul_smul]
  rw [Real.cosh_eq, Real.sinh_eq]
  module

/-- Closed-form exponential for a square-zero nilpotent element `n` (`n * n = 0`). -/
theorem exp_of_sq_eq_zero {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {n : A} (hn : n * n = 0) :
    NormedSpace.exp n = 1 + n := by
  have hpow : ∀ k : ℕ, n ^ (k + 2) = 0 := by
    intro k
    induction k with
    | zero => simpa [pow_two] using hn
    | succ k ih => rw [pow_succ, ih, zero_mul]
  rw [NormedSpace.exp_eq_tsum ℚ]
  dsimp only
  have hsum : Summable fun k : ℕ ↦ ((Nat.factorial k : ℚ)⁻¹) • n ^ k := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) n).summable
  rw [hsum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add]
  have hzero : (∑' k : ℕ, ((Nat.factorial (k + 2) : ℚ)⁻¹) • n ^ (k + 2)) = 0 := by simp [hpow]
  rw [hzero, add_zero]
  simp [one_smul, pow_one]

/-- Closed-form exponential for `r • p + θ • (p * u)` when `p^2 = p`, `u^2 = -1`, `Commute p u`. -/
theorem exp_idem_neg_sq {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {p u : A} (hp : p * p = p) (hpu : Commute p u) (hu : u * u = -1) (r θ : ℝ) :
    NormedSpace.exp (r • p + θ • (p * u)) =
      (1 - p) + (Real.exp r * Real.cos θ) • p + (Real.exp r * Real.sin θ) • (p * u) := by
  have hcomm : Commute p (r • (1 : A) + θ • u) :=
    ((Commute.one_right p).smul_right r).add_right (hpu.smul_right θ)
  have hcomm0 : Commute p (0 : A) := Commute.zero_right p
  have heq : p * (r • (1 : A) + θ • u) + (1 - p) * 0 = r • p + θ • (p * u) := by
    rw [mul_zero, add_zero, mul_add, mul_smul_comm, mul_one, mul_smul_comm]
  have hru : Commute (r • (1 : A)) (θ • u) := (Commute.one_left u).smul_left r |>.smul_right θ
  rw [← heq, exp_idem_split hp hcomm hcomm0, NormedSpace.exp_zero, mul_one,
    NormedSpace.exp_add_of_commute hru, NormedSpace.exp_real_smul_one,
    exp_smul_of_sq_eq_neg_one hu]
  simp only [mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul,
    mul_comm (Real.cos θ) (Real.exp r), mul_comm (Real.sin θ) (Real.exp r)]
  abel

/-- Closed-form exponential for `r • p + θ • (p * u)` when `p^2 = p`, `u^2 = 1`, `Commute p u`. -/
theorem exp_idem_pos_sq {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {p u : A} (hp : p * p = p) (hpu : Commute p u) (hu : u * u = 1) (r θ : ℝ) :
    NormedSpace.exp (r • p + θ • (p * u)) =
      (1 - p) + (Real.exp r * Real.cosh θ) • p + (Real.exp r * Real.sinh θ) • (p * u) := by
  have hcomm : Commute p (r • (1 : A) + θ • u) :=
    ((Commute.one_right p).smul_right r).add_right (hpu.smul_right θ)
  have hcomm0 : Commute p (0 : A) := Commute.zero_right p
  have heq : p * (r • (1 : A) + θ • u) + (1 - p) * 0 = r • p + θ • (p * u) := by
    rw [mul_zero, add_zero, mul_add, mul_smul_comm, mul_one, mul_smul_comm]
  have hru : Commute (r • (1 : A)) (θ • u) := (Commute.one_left u).smul_left r |>.smul_right θ
  rw [← heq, exp_idem_split hp hcomm hcomm0, NormedSpace.exp_zero, mul_one,
    NormedSpace.exp_add_of_commute hru, NormedSpace.exp_real_smul_one,
    exp_smul_of_sq_eq_one hu]
  simp only [mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul,
    mul_comm (Real.cosh θ) (Real.exp r), mul_comm (Real.sinh θ) (Real.exp r)]
  abel

/-- Closed-form exponential for `r • p + n` when `p^2 = p`, `p * n = n`, `n * p = n`, `n^2 = 0`. -/
theorem exp_idem_zero_sq {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {p n : A} (hp : p * p = p) (hpn : p * n = n) (hnp : n * p = n) (hn : n * n = 0) (r : ℝ) :
    NormedSpace.exp (r • p + n) = (1 - p) + Real.exp r • (p + n) := by
  have hcomm : Commute (r • p) n := by
    rw [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, hpn, hnp]
  have hexp_rp : NormedSpace.exp (r • p) = (1 - p) + Real.exp r • p := by
    have h1 : p * (r • (1 : A)) + (1 - p) * 0 = r • p := by
      rw [mul_zero, add_zero, mul_smul_comm, mul_one]
    rw [← h1, exp_idem_split hp ((Commute.one_right p).smul_right r) (Commute.zero_right p),
      NormedSpace.exp_zero, mul_one, NormedSpace.exp_real_smul_one, mul_smul_comm, mul_one]
    rw [add_comm]
  rw [NormedSpace.exp_add_of_commute hcomm, hexp_rp, exp_of_sq_eq_zero hn]
  have hqn : (1 - p) * n = 0 := by rw [sub_mul, one_mul, hpn, sub_self]
  calc ((1 - p) + Real.exp r • p) * (1 + n)
      = (1 - p) * 1 + (1 - p) * n + Real.exp r • p * 1 + (Real.exp r • p) * n := by
          rw [add_mul, mul_add, mul_add, ← add_assoc]
    _ = (1 - p) + Real.exp r • (p + n) := by
          rw [mul_one, mul_one, hqn, add_zero, smul_mul_assoc, hpn, smul_add]; abel

end ExpHelpers

/-! ### Canonical Algebra Isomorphisms for Real 3D Clifford Algebras -/

section CanonicalIsos

private noncomputable def cl03ToQuatProd :
    CliffordAlgebra (realCliffordForm 0 3) →ₐ[ℝ] ℍ[ℝ] × ℍ[ℝ] :=
  CliffordAlgebra.lift (realCliffordForm 0 3)
    ⟨{ toFun v := (⟨0, v 0, v 1, v 2⟩, ⟨0, v 0, v 1, -v 2⟩)
       map_add' u v := by ext <;> simp; ring
       map_smul' r v := by ext <;> simp },
     fun v ↦ by
      rw [realCliffordForm_apply, Fin.sum_univ_three]
      rw [realCliffordWeight_of_le (p := 0) (q := 3) (i := 0) (by decide),
        realCliffordWeight_of_le (p := 0) (q := 3) (i := 1) (by decide),
        realCliffordWeight_of_le (p := 0) (q := 3) (i := 2) (by decide)]
      rw [LinearMap.coe_mk, AddHom.coe_mk, Algebra.algebraMap_eq_smul_one]
      ext <;> simp <;> ring⟩

private theorem cl03ToQuatProd_surjective : Function.Surjective cl03ToQuatProd := by
  rintro ⟨q₁, q₂⟩
  have hpq03 : (0 : ℕ) + 3 = 3 := rfl
  have he1 : cl03ToQuatProd (e1 hpq03) = (⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩) := by
    rw [e1_def, basisVec_def, cl03ToQuatProd, CliffordAlgebra.lift_ι_apply]
    ext <;> simp
  have he2 : cl03ToQuatProd (e2 hpq03) = (⟨0, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩) := by
    rw [e2_def, basisVec_def, cl03ToQuatProd, CliffordAlgebra.lift_ι_apply]
    ext <;> simp
  have he3 : cl03ToQuatProd (e3 hpq03) = (⟨0, 0, 0, 1⟩, ⟨0, 0, 0, -1⟩) := by
    rw [e3_def, basisVec_def, cl03ToQuatProd, CliffordAlgebra.lift_ι_apply]
    ext <;> simp
  have he12 : cl03ToQuatProd (e12 hpq03) = (⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 1⟩) := by
    rw [e12_def, map_mul, he1, he2]; ext <;> simp
  have he13 : cl03ToQuatProd (e13 hpq03) = (⟨0, 0, -1, 0⟩, ⟨0, 0, 1, 0⟩) := by
    rw [e13_def, map_mul, he1, he3]; ext <;> simp
  have he23 : cl03ToQuatProd (e23 hpq03) = (⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩) := by
    rw [e23_def, map_mul, he2, he3]; ext <;> simp
  have hI : cl03ToQuatProd (volI hpq03) = (-1, 1) := by
    rw [volI_def, map_mul, map_mul, he1, he2, he3]; ext <;> simp
  refine ⟨((q₁.re + q₂.re) / 2) • 1 + ((q₂.re - q₁.re) / 2) • volI hpq03 +
    ((q₁.imI + q₂.imI) / 2) • e1 hpq03 + ((q₁.imI - q₂.imI) / 2) • e23 hpq03 +
    ((q₁.imJ + q₂.imJ) / 2) • e2 hpq03 + ((q₂.imJ - q₁.imJ) / 2) • e13 hpq03 +
    ((q₁.imK + q₂.imK) / 2) • e12 hpq03 + ((q₁.imK - q₂.imK) / 2) • e3 hpq03, ?_⟩
  simp only [map_add, map_smul, map_one, hI, he1, he2, he3, he12, he13, he23]
  ext <;> simp <;> ring

/-- Canonical `ℝ`-algebra isomorphism `Cl(0, 3) ≃ₐ[ℝ] ℍ[ℝ] × ℍ[ℝ]`. -/
noncomputable def cl03EquivQuatProd :
    CliffordAlgebra (realCliffordForm 0 3) ≃ₐ[ℝ] ℍ[ℝ] × ℍ[ℝ] :=
  have hquat : Module.finrank ℝ ℍ[ℝ] = 4 := by
    let e : ℍ[ℝ] ≃ₗ[ℝ] Fin 4 → ℝ :=
      { toFun q := ![q.re, q.imI, q.imJ, q.imK]
        invFun v := ⟨v 0, v 1, v 2, v 3⟩
        left_inv q := by ext <;> rfl
        right_inv v := by ext i; fin_cases i <;> rfl
        map_add' q₁ q₂ := by ext i; fin_cases i <;> rfl
        map_smul' r q := by ext i; fin_cases i <;> rfl }
    rw [e.finrank_eq, Module.finrank_fin_fun]
  have hfin : Module.finrank ℝ (CliffordAlgebra (realCliffordForm 0 3)) =
      Module.finrank ℝ (ℍ[ℝ] × ℍ[ℝ]) := by
    rw [finrank_cliffordAlgebra_realCliffordForm, Module.finrank_prod, hquat]
    norm_num
  AlgEquiv.ofBijective cl03ToQuatProd
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := cl03ToQuatProd.toLinearMap) hfin).2 cl03ToQuatProd_surjective,
      cl03ToQuatProd_surjective⟩

@[simp]
theorem cl03EquivQuatProd_e1 :
    cl03EquivQuatProd (e1 (p := 0) (q := 3) (by decide)) =
      (⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩) := by
  change cl03ToQuatProd (e1 (p := 0) (q := 3) (by decide)) = _
  rw [e1_def, basisVec_def, cl03ToQuatProd, CliffordAlgebra.lift_ι_apply]
  ext <;> simp

@[simp]
theorem cl03EquivQuatProd_e2 :
    cl03EquivQuatProd (e2 (p := 0) (q := 3) (by decide)) =
      (⟨0, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩) := by
  change cl03ToQuatProd (e2 (p := 0) (q := 3) (by decide)) = _
  rw [e2_def, basisVec_def, cl03ToQuatProd, CliffordAlgebra.lift_ι_apply]
  ext <;> simp

@[simp]
theorem cl03EquivQuatProd_e3 :
    cl03EquivQuatProd (e3 (p := 0) (q := 3) (by decide)) =
      (⟨0, 0, 0, 1⟩, ⟨0, 0, 0, -1⟩) := by
  change cl03ToQuatProd (e3 (p := 0) (q := 3) (by decide)) = _
  rw [e3_def, basisVec_def, cl03ToQuatProd, CliffordAlgebra.lift_ι_apply]
  ext <;> simp

@[simp]
theorem cl03EquivQuatProd_volI :
    cl03EquivQuatProd (volI (p := 0) (q := 3) (by decide)) = (-1, 1) := by
  rw [volI_def, map_mul, map_mul, cl03EquivQuatProd_e1, cl03EquivQuatProd_e2,
    cl03EquivQuatProd_e3]
  ext <;> simp

private noncomputable def cl30ToCl12 :
    CliffordAlgebra (realCliffordForm 3 0) →ₐ[ℝ] CliffordAlgebra (realCliffordForm 1 2) :=
  CliffordAlgebra.lift (realCliffordForm 3 0)
    ⟨{ toFun v :=
        v 0 • e1 (p := 1) (q := 2) (by decide) +
        v 1 • e12 (p := 1) (q := 2) (by decide) +
        v 2 • e13 (p := 1) (q := 2) (by decide)
       map_add' u v := by simp only [Pi.add_apply, add_smul]; abel
       map_smul' r v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
         smul_smul] },
     fun v ↦ by
      have hpq12 : (1 : ℕ) + 2 = 3 := by decide
      have hw0 : sigWeight 1 2 hpq12 0 = 1 := sigWeight_of_lt hpq12 (by decide)
      have hw1 : sigWeight 1 2 hpq12 1 = -1 := sigWeight_of_le hpq12 (by decide)
      have hw2 : sigWeight 1 2 hpq12 2 = -1 := sigWeight_of_le hpq12 (by decide)
      have h1_sq : e1 hpq12 * e1 hpq12 = 1 := by rw [e1_sq, hw0, map_one]
      have h12_sq : e12 hpq12 * e12 hpq12 = 1 := by rw [e12_sq, hw0, hw1]; simp
      have h13_sq : e13 hpq12 * e13 hpq12 = 1 := by rw [e13_sq, hw0, hw2]; simp
      have h1_12 : e1 hpq12 * e12 hpq12 + e12 hpq12 * e1 hpq12 = 0 := by
        rw [e1_mul_e12, e12_mul_e1, add_neg_cancel]
      have h1_13 : e1 hpq12 * e13 hpq12 + e13 hpq12 * e1 hpq12 = 0 := by
        rw [e1_mul_e13, e13_mul_e1, add_neg_cancel]
      have h12_13 : e12 hpq12 * e13 hpq12 + e13 hpq12 * e12 hpq12 = 0 := by
        rw [e12_mul_e13, e13_mul_e12, neg_add_cancel]
      have hform : realCliffordForm 3 0 v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
        rw [realCliffordForm_apply, Fin.sum_univ_three]
        rw [realCliffordWeight_of_lt (p := 3) (q := 0) (i := 0) (by decide),
          realCliffordWeight_of_lt (p := 3) (q := 0) (i := 1) (by decide),
          realCliffordWeight_of_lt (p := 3) (q := 0) (i := 2) (by decide)]
        ring
      rw [hform]
      calc (v 0 • e1 hpq12 + v 1 • e12 hpq12 + v 2 • e13 hpq12) *
            (v 0 • e1 hpq12 + v 1 • e12 hpq12 + v 2 • e13 hpq12)
          = (v 0 * v 0) • (e1 hpq12 * e1 hpq12) + (v 1 * v 1) • (e12 hpq12 * e12 hpq12) +
              (v 2 * v 2) • (e13 hpq12 * e13 hpq12) +
              (v 0 * v 1) • (e1 hpq12 * e12 hpq12 + e12 hpq12 * e1 hpq12) +
              (v 0 * v 2) • (e1 hpq12 * e13 hpq12 + e13 hpq12 * e1 hpq12) +
              (v 1 * v 2) • (e12 hpq12 * e13 hpq12 + e13 hpq12 * e12 hpq12) := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add,
              mul_comm (v 1) (v 0), mul_comm (v 2) (v 0), mul_comm (v 2) (v 1)]
            abel
        _ = algebraMap ℝ _ (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
            rw [h1_sq, h12_sq, h13_sq, h1_12, h1_13, h12_13, smul_zero, smul_zero, smul_zero]
            simp only [sq, add_zero, Algebra.smul_def, mul_one, ← map_add]⟩

private noncomputable def cl12ToCl30 :
    CliffordAlgebra (realCliffordForm 1 2) →ₐ[ℝ] CliffordAlgebra (realCliffordForm 3 0) :=
  CliffordAlgebra.lift (realCliffordForm 1 2)
    ⟨{ toFun v :=
        v 0 • e1 (p := 3) (q := 0) (by decide) +
        v 1 • e12 (p := 3) (q := 0) (by decide) +
        v 2 • e13 (p := 3) (q := 0) (by decide)
       map_add' u v := by simp only [Pi.add_apply, add_smul]; abel
       map_smul' r v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
         smul_smul] },
     fun v ↦ by
      have hpq30 : (3 : ℕ) + 0 = 3 := by decide
      have hw0 : sigWeight 3 0 hpq30 0 = 1 := sigWeight_of_lt hpq30 (by decide)
      have hw1 : sigWeight 3 0 hpq30 1 = 1 := sigWeight_of_lt hpq30 (by decide)
      have hw2 : sigWeight 3 0 hpq30 2 = 1 := sigWeight_of_lt hpq30 (by decide)
      have h1_sq : e1 hpq30 * e1 hpq30 = 1 := by rw [e1_sq, hw0, map_one]
      have h12_sq : e12 hpq30 * e12 hpq30 = -1 := by rw [e12_sq, hw0, hw1]; simp
      have h13_sq : e13 hpq30 * e13 hpq30 = -1 := by rw [e13_sq, hw0, hw2]; simp
      have h1_12 : e1 hpq30 * e12 hpq30 + e12 hpq30 * e1 hpq30 = 0 := by
        rw [e1_mul_e12, e12_mul_e1, add_neg_cancel]
      have h1_13 : e1 hpq30 * e13 hpq30 + e13 hpq30 * e1 hpq30 = 0 := by
        rw [e1_mul_e13, e13_mul_e1, add_neg_cancel]
      have h12_13 : e12 hpq30 * e13 hpq30 + e13 hpq30 * e12 hpq30 = 0 := by
        rw [e12_mul_e13, e13_mul_e12, neg_add_cancel]
      have hform : realCliffordForm 1 2 v = v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 := by
        rw [realCliffordForm_apply, Fin.sum_univ_three]
        rw [realCliffordWeight_of_lt (p := 1) (q := 2) (i := 0) (by decide),
          realCliffordWeight_of_le (p := 1) (q := 2) (i := 1) (by decide),
          realCliffordWeight_of_le (p := 1) (q := 2) (i := 2) (by decide)]
        ring
      rw [hform]
      calc (v 0 • e1 hpq30 + v 1 • e12 hpq30 + v 2 • e13 hpq30) *
            (v 0 • e1 hpq30 + v 1 • e12 hpq30 + v 2 • e13 hpq30)
          = (v 0 * v 0) • (e1 hpq30 * e1 hpq30) + (v 1 * v 1) • (e12 hpq30 * e12 hpq30) +
              (v 2 * v 2) • (e13 hpq30 * e13 hpq30) +
              (v 0 * v 1) • (e1 hpq30 * e12 hpq30 + e12 hpq30 * e1 hpq30) +
              (v 0 * v 2) • (e1 hpq30 * e13 hpq30 + e13 hpq30 * e1 hpq30) +
              (v 1 * v 2) • (e12 hpq30 * e13 hpq30 + e13 hpq30 * e12 hpq30) := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add,
              mul_comm (v 1) (v 0), mul_comm (v 2) (v 0), mul_comm (v 2) (v 1)]
            abel
        _ = algebraMap ℝ _ (v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2) := by
            rw [h1_sq, h12_sq, h13_sq, h1_12, h1_13, h12_13, smul_zero, smul_zero, smul_zero]
            simp only [sq, add_zero, Algebra.smul_def, mul_one, mul_neg_one, ← sub_eq_add_neg,
              ← map_sub]⟩

/-- Explicit `ℝ`-algebra isomorphism `Cl(3, 0) ≃ₐ[ℝ] Cl(1, 2)` sending `e₁ ↦ e₁`, `e₂ ↦ e₁₂`,
`e₃ ↦ e₁₃` (correcting the sign table mismatch in Section 4 of `arXiv:2305.09469`). -/
noncomputable def cl30EquivCl12 :
    CliffordAlgebra (realCliffordForm 3 0) ≃ₐ[ℝ] CliffordAlgebra (realCliffordForm 1 2) :=
  AlgEquiv.ofAlgHom cl30ToCl12 cl12ToCl30
    (CliffordAlgebra.hom_ext <| LinearMap.ext fun v ↦ by
      have hpq12 : (1 : ℕ) + 2 = 3 := by decide
      have hpq30 : (3 : ℕ) + 0 = 3 := by decide
      have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
        ext i; fin_cases i <;> simp
      have hw0_12 : sigWeight 1 2 hpq12 0 = 1 := sigWeight_of_lt hpq12 (by decide)
      have he1_id : (ι (realCliffordForm 1 2)) (Pi.single 0 1) = e1 hpq12 := by
        simp [e1_def, basisVec_def]
      have he2_id : (ι (realCliffordForm 1 2)) (Pi.single 1 1) = e2 hpq12 := by
        simp [e2_def, basisVec_def]
      have he3_id : (ι (realCliffordForm 1 2)) (Pi.single 2 1) = e3 hpq12 := by
        simp [e3_def, basisVec_def]
      have he1 : cl30ToCl12 (cl12ToCl30 (e1 hpq12)) = e1 hpq12 := by
        simp [cl12ToCl30, cl30ToCl12, e1_def, basisVec_def]
      have he2 : cl30ToCl12 (cl12ToCl30 (e2 hpq12)) = e2 hpq12 := by
        have h12 : cl12ToCl30 (e2 hpq12) = e1 hpq30 * e2 hpq30 := by
          simp [cl12ToCl30, e2_def, basisVec_def, e12_def]
        rw [h12, map_mul]
        have h30_1 : cl30ToCl12 (e1 hpq30) = e1 hpq12 := by
          simp [cl30ToCl12, e1_def, basisVec_def]
        have h30_2 : cl30ToCl12 (e2 hpq30) = e12 hpq12 := by
          simp [cl30ToCl12, e2_def, basisVec_def]
        rw [h30_1, h30_2, e1_mul_e12, hw0_12, one_smul]
      have he3 : cl30ToCl12 (cl12ToCl30 (e3 hpq12)) = e3 hpq12 := by
        have h13 : cl12ToCl30 (e3 hpq12) = e1 hpq30 * e3 hpq30 := by
          simp [cl12ToCl30, e3_def, basisVec_def, e13_def]
        rw [h13, map_mul]
        have h30_1 : cl30ToCl12 (e1 hpq30) = e1 hpq12 := by
          simp [cl30ToCl12, e1_def, basisVec_def]
        have h30_3 : cl30ToCl12 (e3 hpq30) = e13 hpq12 := by
          simp [cl30ToCl12, e3_def, basisVec_def]
        rw [h30_1, h30_3, e1_mul_e13, hw0_12, one_smul]
      change cl30ToCl12 (cl12ToCl30 (ι _ v)) = ι _ v
      conv_lhs => rw [hv]
      conv_rhs => rw [hv]
      simp only [map_add, map_smul, he1_id, he2_id, he3_id, he1, he2, he3])
    (CliffordAlgebra.hom_ext <| LinearMap.ext fun v ↦ by
      have hpq12 : (1 : ℕ) + 2 = 3 := by decide
      have hpq30 : (3 : ℕ) + 0 = 3 := by decide
      have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
        ext i; fin_cases i <;> simp
      have hw0_30 : sigWeight 3 0 hpq30 0 = 1 := sigWeight_of_lt hpq30 (by decide)
      have he1_id : (ι (realCliffordForm 3 0)) (Pi.single 0 1) = e1 hpq30 := by
        simp [e1_def, basisVec_def]
      have he2_id : (ι (realCliffordForm 3 0)) (Pi.single 1 1) = e2 hpq30 := by
        simp [e2_def, basisVec_def]
      have he3_id : (ι (realCliffordForm 3 0)) (Pi.single 2 1) = e3 hpq30 := by
        simp [e3_def, basisVec_def]
      have he1 : cl12ToCl30 (cl30ToCl12 (e1 hpq30)) = e1 hpq30 := by
        simp [cl12ToCl30, cl30ToCl12, e1_def, basisVec_def]
      have he2 : cl12ToCl30 (cl30ToCl12 (e2 hpq30)) = e2 hpq30 := by
        have h12 : cl30ToCl12 (e2 hpq30) = e1 hpq12 * e2 hpq12 := by
          simp [cl30ToCl12, e2_def, basisVec_def, e12_def]
        rw [h12, map_mul]
        have h12_1 : cl12ToCl30 (e1 hpq12) = e1 hpq30 := by
          simp [cl12ToCl30, e1_def, basisVec_def]
        have h12_2 : cl12ToCl30 (e2 hpq12) = e12 hpq30 := by
          simp [cl12ToCl30, e2_def, basisVec_def]
        rw [h12_1, h12_2, e1_mul_e12, hw0_30, one_smul]
      have he3 : cl12ToCl30 (cl30ToCl12 (e3 hpq30)) = e3 hpq30 := by
        have h13 : cl30ToCl12 (e3 hpq30) = e1 hpq12 * e3 hpq12 := by
          simp [cl30ToCl12, e3_def, basisVec_def, e13_def]
        rw [h13, map_mul]
        have h12_1 : cl12ToCl30 (e1 hpq12) = e1 hpq30 := by
          simp [cl12ToCl30, e1_def, basisVec_def]
        have h12_3 : cl12ToCl30 (e3 hpq12) = e13 hpq30 := by
          simp [cl12ToCl30, e3_def, basisVec_def]
        rw [h12_1, h12_3, e1_mul_e13, hw0_30, one_smul]
      change cl12ToCl30 (cl30ToCl12 (ι _ v)) = ι _ v
      conv_lhs => rw [hv]
      conv_rhs => rw [hv]
      simp only [map_add, map_smul, he1_id, he2_id, he3_id, he1, he2, he3])

@[simp]
theorem cl30EquivCl12_e1 :
    cl30EquivCl12 (e1 (p := 3) (q := 0) (by decide)) = e1 (p := 1) (q := 2) (by decide) := by
  simp [cl30EquivCl12, cl30ToCl12, e1_def, basisVec_def]

@[simp]
theorem cl30EquivCl12_e2 :
    cl30EquivCl12 (e2 (p := 3) (q := 0) (by decide)) = e12 (p := 1) (q := 2) (by decide) := by
  simp [cl30EquivCl12, cl30ToCl12, e2_def, basisVec_def]

@[simp]
theorem cl30EquivCl12_e3 :
    cl30EquivCl12 (e3 (p := 3) (q := 0) (by decide)) = e13 (p := 1) (q := 2) (by decide) := by
  simp [cl30EquivCl12, cl30ToCl12, e3_def, basisVec_def]

@[simp]
theorem cl30EquivCl12_volI :
    cl30EquivCl12 (volI (p := 3) (q := 0) (by decide)) =
      -(volI (p := 1) (q := 2) (by decide)) := by
  have hpq12 : (1 : ℕ) + 2 = 3 := by decide
  rw [volI_def, map_mul, map_mul, cl30EquivCl12_e1, cl30EquivCl12_e2, cl30EquivCl12_e3]
  rw [e1_mul_e12, sigWeight_of_lt hpq12 (by decide), one_smul, e2_mul_e13]

private def mat2 {α : Type*} (a b c d : α) : Matrix (Fin 2) (Fin 2) α :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

private theorem mat2_add {α : Type*} [Add α] (a b c d a' b' c' d' : α) :
    mat2 a b c d + mat2 a' b' c' d' = mat2 (a + a') (b + b') (c + c') (d + d') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]

private theorem mat2_smul {R α : Type*} [SMul R α] (r : R) (a b c d : α) :
    r • mat2 a b c d = mat2 (r • a) (r • b) (r • c) (r • d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]

private theorem mat2_mul {α : Type*} [Semiring α] (a b c d a' b' c' d' : α) :
    mat2 a b c d * mat2 a' b' c' d' =
      mat2 (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]

private theorem mat2_one {α : Type*} [Zero α] [One α] :
    (1 : Matrix (Fin 2) (Fin 2) α) = mat2 1 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]

private theorem mat2_ext {α : Type*} {M : Matrix (Fin 2) (Fin 2) α} :
    M = mat2 (M 0 0) (M 0 1) (M 1 0) (M 1 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]

private noncomputable def cl30ToMatComplex :
    CliffordAlgebra (realCliffordForm 3 0) →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  CliffordAlgebra.lift (realCliffordForm 3 0)
    ⟨{ toFun v := mat2 (v 2) (v 0 - v 1 * Complex.I) (v 0 + v 1 * Complex.I) (-v 2)
       map_add' u v := by
         rw [mat2_add]
         congr 1 <;> simp only [Pi.add_apply] <;> push_cast <;> ring
       map_smul' r v := by
         rw [mat2_smul]
         congr 1 <;> simp [Complex.real_smul] <;> ring },
     fun v ↦ by
      rw [realCliffordForm_apply, Fin.sum_univ_three]
      rw [realCliffordWeight_of_lt (p := 3) (q := 0) (i := 0) (by decide),
        realCliffordWeight_of_lt (p := 3) (q := 0) (i := 1) (by decide),
        realCliffordWeight_of_lt (p := 3) (q := 0) (i := 2) (by decide)]
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      rw [mat2_mul, Algebra.algebraMap_eq_smul_one, mat2_one, mat2_smul]
      ext i j
      fin_cases i <;> fin_cases j
      · simp [mat2, Complex.real_smul]; ring_nf; simp [Complex.I_sq]
      · simp [mat2]; ring
      · simp [mat2]; ring
      · simp [mat2, Complex.real_smul]; ring_nf; simp [Complex.I_sq]⟩

private theorem cl30ToMatComplex_surjective : Function.Surjective cl30ToMatComplex := by
  intro M
  let a00 := M 0 0
  let a01 := M 0 1
  let a10 := M 1 0
  let a11 := M 1 1
  have hpq30 : (3 : ℕ) + 0 = 3 := by decide
  have hc0 : Fin.cast hpq30.symm 0 = (0 : Fin (3 + 0)) := rfl
  have hc1 : Fin.cast hpq30.symm 1 = (1 : Fin (3 + 0)) := rfl
  have hc2 : Fin.cast hpq30.symm 2 = (2 : Fin (3 + 0)) := rfl
  have he1 : cl30ToMatComplex (e1 hpq30) = mat2 0 1 1 0 := by
    rw [e1_def, basisVec_def, hc0, cl30ToMatComplex, CliffordAlgebra.lift_ι_apply]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]
  have he2 : cl30ToMatComplex (e2 hpq30) = mat2 0 (-Complex.I) Complex.I 0 := by
    rw [e2_def, basisVec_def, hc1, cl30ToMatComplex, CliffordAlgebra.lift_ι_apply]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]
  have he3 : cl30ToMatComplex (e3 hpq30) = mat2 1 0 0 (-1) := by
    rw [e3_def, basisVec_def, hc2, cl30ToMatComplex, CliffordAlgebra.lift_ι_apply]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]
  have hI : cl30ToMatComplex (volI hpq30) = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [volI_def, map_mul, map_mul, he1, he2, he3, mat2_mul, mat2_mul, mat2_one, mat2_smul]
    simp
  let c := (a00 + a11) / 2
  let z := (a00 - a11) / 2
  let x := (a01 + a10) / 2
  let y := (a10 - a01) / (2 * Complex.I)
  have hI0 : (2 * Complex.I : ℂ) ≠ 0 := by simp
  have hM : M = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      x • mat2 0 1 1 0 + y • mat2 0 (-Complex.I) Complex.I 0 + z • mat2 1 0 0 (-1) := by
    conv_lhs => rw [mat2_ext (M := M)]
    rw [mat2_one, mat2_smul, mat2_smul, mat2_smul, mat2_smul, mat2_add, mat2_add, mat2_add]
    congr 1 <;> simp only [smul_eq_mul, c, x, y, z, a00, a01, a10, a11] <;>
      field_simp [hI0] <;> ring
  let liftC : ℂ → CliffordAlgebra (realCliffordForm 3 0) :=
    fun w ↦ algebraMap ℝ _ w.re + w.im • volI hpq30
  have h_liftC : ∀ w : ℂ, cl30ToMatComplex (liftC w) = w • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro w
    simp only [liftC, map_add, AlgHom.commutes, map_smul, hI]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul]
  refine ⟨liftC c + liftC x * e1 hpq30 + liftC y * e2 hpq30 + liftC z * e3 hpq30, ?_⟩
  simp only [map_add, map_mul, h_liftC, he1, he2, he3, smul_mul_assoc, one_mul]
  exact hM.symm

/-- Canonical `ℝ`-algebra isomorphism `Cl(3, 0) ≃ₐ[ℝ] M₂(ℂ)` via Pauli matrices. -/
noncomputable def cl30EquivMatComplex :
    CliffordAlgebra (realCliffordForm 3 0) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  have hfin : Module.finrank ℝ (CliffordAlgebra (realCliffordForm 3 0)) =
      Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [finrank_cliffordAlgebra_realCliffordForm, Module.finrank_matrix,
      Complex.finrank_real_complex]
    simp [Fintype.card_fin]
  AlgEquiv.ofBijective cl30ToMatComplex
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := cl30ToMatComplex.toLinearMap) hfin).2 cl30ToMatComplex_surjective,
      cl30ToMatComplex_surjective⟩

@[simp]
theorem cl30EquivMatComplex_e1 :
    cl30EquivMatComplex (e1 (p := 3) (q := 0) (by decide)) = !![(0 : ℂ), 1; 1, 0] := by
  change cl30ToMatComplex (e1 (p := 3) (q := 0) (by decide)) = _
  rw [e1_def, basisVec_def, show Fin.cast (by decide : (3 : ℕ) + 0 = 3).symm 0 = 0 from rfl,
    cl30ToMatComplex, CliffordAlgebra.lift_ι_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]

@[simp]
theorem cl30EquivMatComplex_e2 :
    cl30EquivMatComplex (e2 (p := 3) (q := 0) (by decide)) =
      !![(0 : ℂ), -Complex.I; Complex.I, 0] := by
  change cl30ToMatComplex (e2 (p := 3) (q := 0) (by decide)) = _
  rw [e2_def, basisVec_def, show Fin.cast (by decide : (3 : ℕ) + 0 = 3).symm 1 = 1 from rfl,
    cl30ToMatComplex, CliffordAlgebra.lift_ι_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]

@[simp]
theorem cl30EquivMatComplex_e3 :
    cl30EquivMatComplex (e3 (p := 3) (q := 0) (by decide)) = !![(1 : ℂ), 0; 0, -1] := by
  change cl30ToMatComplex (e3 (p := 3) (q := 0) (by decide)) = _
  rw [e3_def, basisVec_def, show Fin.cast (by decide : (3 : ℕ) + 0 = 3).symm 2 = 2 from rfl,
    cl30ToMatComplex, CliffordAlgebra.lift_ι_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]

@[simp]
theorem cl30EquivMatComplex_volI :
    cl30EquivMatComplex (volI (p := 3) (q := 0) (by decide)) =
      !![Complex.I, 0; 0, Complex.I] := by
  rw [volI_def, map_mul, map_mul, cl30EquivMatComplex_e1, cl30EquivMatComplex_e2,
    cl30EquivMatComplex_e3]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Canonical `ℝ`-algebra isomorphism `Cl(1, 2) ≃ₐ[ℝ] M₂(ℂ)`. -/
noncomputable def cl12EquivMatComplex :
    CliffordAlgebra (realCliffordForm 1 2) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  cl30EquivCl12.symm.trans cl30EquivMatComplex

theorem cl12EquivMatComplex_apply (x : CliffordAlgebra (realCliffordForm 1 2)) :
    cl12EquivMatComplex x = cl30EquivMatComplex (cl30EquivCl12.symm x) := (rfl)

private def cl21ToMatProd :
    CliffordAlgebra (realCliffordForm 2 1) →ₐ[ℝ]
      Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ :=
  CliffordAlgebra.lift (realCliffordForm 2 1)
    ⟨{ toFun v :=
        (mat2 (v 0) (v 1 - v 2) (v 1 + v 2) (-v 0),
         mat2 (v 0) (v 1 + v 2) (v 1 - v 2) (-v 0))
       map_add' u v := by
         ext <;> simp only [Prod.fst_add, Prod.snd_add, mat2_add, Pi.add_apply] <;> ring_nf
       map_smul' r v := by
         ext <;> simp only [Prod.smul_fst, Prod.smul_snd, mat2_smul, Pi.smul_apply,
           smul_eq_mul, RingHom.id_apply] <;> ring_nf },
     fun v ↦ by
      rw [realCliffordForm_apply, Fin.sum_univ_three]
      rw [realCliffordWeight_of_lt (p := 2) (q := 1) (i := 0) (by decide),
        realCliffordWeight_of_lt (p := 2) (q := 1) (i := 1) (by decide),
        realCliffordWeight_of_le (p := 2) (q := 1) (i := 2) (by decide)]
      rw [LinearMap.coe_mk, AddHom.coe_mk, Algebra.algebraMap_eq_smul_one]
      ext <;> simp only [Prod.fst_mul, Prod.snd_mul, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_one, Prod.snd_one, mat2_mul, mat2_one, mat2_smul, smul_eq_mul] <;>
        ring_nf⟩

private theorem cl21ToMatProd_surjective : Function.Surjective cl21ToMatProd := by
  rintro ⟨M, N⟩
  have hpq21 : (2 : ℕ) + 1 = 3 := by decide
  have hc0 : Fin.cast hpq21.symm 0 = (0 : Fin (2 + 1)) := rfl
  have hc1 : Fin.cast hpq21.symm 1 = (1 : Fin (2 + 1)) := rfl
  have hc2 : Fin.cast hpq21.symm 2 = (2 : Fin (2 + 1)) := rfl
  have he1 : cl21ToMatProd (e1 hpq21) = (mat2 1 0 0 (-1), mat2 1 0 0 (-1)) := by
    rw [e1_def, basisVec_def, hc0, cl21ToMatProd, CliffordAlgebra.lift_ι_apply]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [mat2]
  have he2 : cl21ToMatProd (e2 hpq21) = (mat2 0 1 1 0, mat2 0 1 1 0) := by
    rw [e2_def, basisVec_def, hc1, cl21ToMatProd, CliffordAlgebra.lift_ι_apply]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [mat2]
  have he3 : cl21ToMatProd (e3 hpq21) = (mat2 0 (-1) 1 0, mat2 0 1 (-1) 0) := by
    rw [e3_def, basisVec_def, hc2, cl21ToMatProd, CliffordAlgebra.lift_ι_apply]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [mat2]
  have hI : cl21ToMatProd (volI hpq21) = ((1 : Matrix (Fin 2) (Fin 2) ℝ), -1) := by
    rw [volI_def, map_mul, map_mul, he1, he2, he3]
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [mat2_one, mat2, Matrix.mul_apply, Fin.sum_univ_two]
  let p := (2 : ℝ)⁻¹ • (1 + volI hpq21)
  let q := (2 : ℝ)⁻¹ • (1 - volI hpq21)
  have hp : cl21ToMatProd p = ((1 : Matrix (Fin 2) (Fin 2) ℝ), 0) := by
    simp only [p, map_smul, map_add, map_one, hI]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hq : cl21ToMatProd q = (0, (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    simp only [q, map_smul, map_sub, map_one, hI]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  let liftFst : Matrix (Fin 2) (Fin 2) ℝ → CliffordAlgebra (realCliffordForm 2 1) :=
    fun A ↦ ((A 0 0 + A 1 1) / 2) • (1 : CliffordAlgebra (realCliffordForm 2 1)) +
      ((A 0 0 - A 1 1) / 2) • e1 hpq21 +
      ((A 0 1 + A 1 0) / 2) • e2 hpq21 +
      ((A 1 0 - A 0 1) / 2) • e3 hpq21
  let liftSnd : Matrix (Fin 2) (Fin 2) ℝ → CliffordAlgebra (realCliffordForm 2 1) :=
    fun A ↦ ((A 0 0 + A 1 1) / 2) • (1 : CliffordAlgebra (realCliffordForm 2 1)) +
      ((A 0 0 - A 1 1) / 2) • e1 hpq21 +
      ((A 0 1 + A 1 0) / 2) • e2 hpq21 +
      ((A 0 1 - A 1 0) / 2) • e3 hpq21
  have hfst : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, (cl21ToMatProd (liftFst A)).1 = A := by
    intro A
    simp only [liftFst, map_add, map_smul, map_one, he1, he2, he3, Prod.fst_add, Prod.smul_fst,
      Prod.fst_one]
    conv_rhs => rw [mat2_ext (M := A)]
    rw [mat2_one, mat2_smul, mat2_smul, mat2_smul, mat2_smul, mat2_add, mat2_add, mat2_add]
    congr 1 <;> simp only [smul_eq_mul] <;> ring
  have hsnd : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, (cl21ToMatProd (liftSnd A)).2 = A := by
    intro A
    simp only [liftSnd, map_add, map_smul, map_one, he1, he2, he3, Prod.snd_add, Prod.smul_snd,
      Prod.snd_one]
    conv_rhs => rw [mat2_ext (M := A)]
    rw [mat2_one, mat2_smul, mat2_smul, mat2_smul, mat2_smul, mat2_add, mat2_add, mat2_add]
    congr 1 <;> simp only [smul_eq_mul] <;> ring
  refine ⟨p * liftFst M + q * liftSnd N, ?_⟩
  simp only [map_add, map_mul, hp, hq]
  ext <;> simp [hfst M, hsnd N]

/-- Canonical `ℝ`-algebra isomorphism `Cl(2, 1) ≃ₐ[ℝ] M₂(ℝ) × M₂(ℝ)`. -/
noncomputable def cl21EquivMatProd :
    CliffordAlgebra (realCliffordForm 2 1) ≃ₐ[ℝ]
      Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ :=
  have hfin : Module.finrank ℝ (CliffordAlgebra (realCliffordForm 2 1)) =
      Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [finrank_cliffordAlgebra_realCliffordForm, Module.finrank_prod,
      Module.finrank_matrix, Module.finrank_self]
    simp [Fintype.card_fin]
  AlgEquiv.ofBijective cl21ToMatProd
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := cl21ToMatProd.toLinearMap) hfin).2 cl21ToMatProd_surjective,
      cl21ToMatProd_surjective⟩

@[simp]
theorem cl21EquivMatProd_e1 :
    cl21EquivMatProd (e1 (p := 2) (q := 1) (by decide)) =
      (!![(1 : ℝ), 0; 0, -1], !![(1 : ℝ), 0; 0, -1]) := by
  change cl21ToMatProd (e1 (p := 2) (q := 1) (by decide)) = _
  rw [e1_def, basisVec_def, show Fin.cast (by decide : (2 : ℕ) + 1 = 3).symm 0 = 0 from rfl,
    cl21ToMatProd, CliffordAlgebra.lift_ι_apply]
  ext <;> (rename_i i j; fin_cases i <;> fin_cases j <;> simp [mat2])

@[simp]
theorem cl21EquivMatProd_e2 :
    cl21EquivMatProd (e2 (p := 2) (q := 1) (by decide)) =
      (!![(0 : ℝ), 1; 1, 0], !![(0 : ℝ), 1; 1, 0]) := by
  change cl21ToMatProd (e2 (p := 2) (q := 1) (by decide)) = _
  rw [e2_def, basisVec_def, show Fin.cast (by decide : (2 : ℕ) + 1 = 3).symm 1 = 1 from rfl,
    cl21ToMatProd, CliffordAlgebra.lift_ι_apply]
  ext <;> (rename_i i j; fin_cases i <;> fin_cases j <;> simp [mat2])

@[simp]
theorem cl21EquivMatProd_e3 :
    cl21EquivMatProd (e3 (p := 2) (q := 1) (by decide)) =
      (!![(0 : ℝ), -1; 1, 0], !![(0 : ℝ), 1; -1, 0]) := by
  change cl21ToMatProd (e3 (p := 2) (q := 1) (by decide)) = _
  rw [e3_def, basisVec_def, show Fin.cast (by decide : (2 : ℕ) + 1 = 3).symm 2 = 2 from rfl,
    cl21ToMatProd, CliffordAlgebra.lift_ι_apply]
  ext <;> (rename_i i j; fin_cases i <;> fin_cases j <;> simp [mat2])

@[simp]
theorem cl21EquivMatProd_volI :
    cl21EquivMatProd (volI (p := 2) (q := 1) (by decide)) =
      ((1 : Matrix (Fin 2) (Fin 2) ℝ), -1) := by
  rw [volI_def, map_mul, map_mul, cl21EquivMatProd_e1, cl21EquivMatProd_e2,
    cl21EquivMatProd_e3]
  ext <;> (rename_i i j; fin_cases i <;> fin_cases j <;> simp)

end CanonicalIsos

end Papers.arxiv_2305_09469

end
