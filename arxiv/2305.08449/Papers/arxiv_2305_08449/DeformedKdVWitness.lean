module

public import PaperLib.RingTheory.Derivation.Ideal
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Papers.arxiv_2305_08449.DeformedKdV

import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Joint Non-Vacuity Witness for the Deformed KdV Hierarchy (`arXiv:2305.08449v1`, Section 4)

This module constructs an explicit, non-degenerate `(2+1)`-dimensional rational-function witness
over `A = RatFunc (RatFunc ℚ)` (with underlying coordinates `ξ = RatFunc.X` and
`s = RatFunc.C (RatFunc.X : RatFunc ℚ)`) for Example 1 of Casati and Zhang
(`arXiv:2305.08449v1`, Section 4).

Using the hodograph-adapted commuting derivations
`dy = (1 + ρ̄)⁻¹ • (∂_ξ + ∂_s)` and `dx = (1 + ρ̄)⁻¹ • (∂_ξ - ρ̄ ∂_s)`, together with
`dt_3 = 6 dx - (3/2) dy` and `dt_5 = 30 dx - 12 dy`, the rational solution `u = 1 - 2 / ξ^2` with
`ρ̄ = (1/2) (u_ξ)^2 - u^3`, `L̂ = dx + ρ̄ dy = ∂_ξ`, and Schrödinger eigenfunction `ψ = 1 / ξ`
(eigenvalue `λ = 1`) satisfies:
* pairwise commutativity of `dx, dy, dt_3, dt_5`;
* genuine `(2+1)`-dimensional non-degeneracy: `dx u ≠ 0`, `dy u ≠ 0`, `dt_3 u ≠ 0`,
  `dt_5 u ≠ 0`, `dy ψ ≠ 0`, `ρ̄ ≠ 0`, and implicit-function regularity
  `IsRegular (1 - L̂ u * dy u)`;
* both deformed KdV hierarchy equations `T̂_3 u = F̄_3` and `T̂_5 u = F̄_5`, whence
  `[L̂, T̂_3] = 0`, `[L̂, T̂_5] = 0`, and `[∂_{t_3}, ∂_{t_5}] u = 0` follow from
  `lie_deformedKdVSpatialDeriv_timeDeriv_eq_zero` and `lie_deformedKdV_all_n_noncircular`;
* the deformed Schrödinger Lax system `L̂^2 ψ + u ψ = ψ` and
  `dt_3 ψ = 4 L̂^3 ψ + 6 u L̂ ψ + 3 (L̂ u) ψ - J̄_3 dy ψ` of `deformedKdV_lax_compatibility`.

## Source correspondence

* Non-vacuity witness for deformed KdV implicit density Eq. (20), deformed KdV Eq. (22), Lax
  pair, and hierarchy commutativity (Section 4, Example 1, lines 353–414):
  `kdvHodographAlgebra`, `kdvHodographField`, `kdvHodographEigenfn`, `kdvHodographDensity`,
  `exists_deformedKdV_rational_hodograph_witness`.

## Formalization notes

* None; uses the repaired fifth-order KdV flux `kdvFlux5` in
  `Papers/arxiv_2305_08449/DeformedKdV.lean`.
-/

public section

namespace Papers.arxiv_2305_08449

open Derivation

section DeformedKdVWitness

/-- Iterated rational function field `ℚ(s)(ξ)` supporting the rational KdV hodograph witness. -/
abbrev kdvHodographAlgebra : Type :=
  RatFunc (RatFunc ℚ)

private noncomputable def xiA : kdvHodographAlgebra :=
  RatFunc.X

private noncomputable def sA : kdvHodographAlgebra :=
  RatFunc.C (RatFunc.X : RatFunc ℚ)

private theorem xiA_ne_zero : xiA ≠ 0 :=
  RatFunc.X_ne_zero

private noncomputable def restrictRatDerivation
    (d : Derivation (RatFunc ℚ) kdvHodographAlgebra kdvHodographAlgebra) :
    Derivation ℚ kdvHodographAlgebra kdvHodographAlgebra where
  toFun := d
  map_add' := d.map_add
  map_smul' r a := by
    rw [Algebra.smul_def, Algebra.smul_def, d.leibniz, smul_eq_mul, smul_eq_mul,
      show d (algebraMap ℚ kdvHodographAlgebra r) = 0 by
        rw [IsScalarTower.algebraMap_apply ℚ (RatFunc ℚ) kdvHodographAlgebra r]
        exact d.map_algebraMap _,
      mul_zero, add_zero, RingHom.id_apply]
  map_one_eq_zero' := d.map_one_eq_zero
  leibniz' := d.leibniz

private noncomputable def dxi : Derivation ℚ kdvHodographAlgebra kdvHodographAlgebra :=
  restrictRatDerivation
    ((Polynomial.derivative' :
        Derivation (RatFunc ℚ) (Polynomial (RatFunc ℚ)) (Polynomial (RatFunc ℚ))).localization
      (nonZeroDivisors (Polynomial (RatFunc ℚ))) kdvHodographAlgebra)

private noncomputable def ds0 : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ) :=
  (Polynomial.derivative' : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ)).localization
    (nonZeroDivisors (Polynomial ℚ)) (RatFunc ℚ)

private noncomputable def dsPolyFun (p : Polynomial (RatFunc ℚ)) : Polynomial (RatFunc ℚ) :=
  p.sum fun n a ↦ Polynomial.C (ds0 a) * Polynomial.X ^ n

private theorem dsPolyFun_monomial (n : ℕ) (a : RatFunc ℚ) :
    dsPolyFun (Polynomial.monomial n a) = Polynomial.C (ds0 a) * Polynomial.X ^ n := by
  unfold dsPolyFun
  exact Polynomial.sum_monomial_index a _ (by simp)

private theorem dsPolyFun_add (p q : Polynomial (RatFunc ℚ)) :
    dsPolyFun (p + q) = dsPolyFun p + dsPolyFun q := by
  unfold dsPolyFun
  refine Polynomial.sum_add_index p q _ (fun _ ↦ by simp) (fun _ b₁ b₂ ↦ ?_)
  simp only [map_add]
  ring

private theorem dsPolyFun_smul (r : ℚ) (p : Polynomial (RatFunc ℚ)) :
    dsPolyFun (r • p) = r • dsPolyFun p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [smul_add, dsPolyFun_add, dsPolyFun_add, smul_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.smul_monomial, dsPolyFun_monomial, dsPolyFun_monomial, ds0.map_smul,
      ← Polynomial.smul_C, smul_mul_assoc]

private theorem dsPolyFun_one : dsPolyFun 1 = 0 := by
  rw [← Polynomial.C_1, ← Polynomial.monomial_zero_left, dsPolyFun_monomial,
    Derivation.map_one_eq_zero, map_zero, zero_mul]

private theorem dsPolyFun_leibniz (p q : Polynomial (RatFunc ℚ)) :
    dsPolyFun (p * q) = p • dsPolyFun q + q • dsPolyFun p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [add_mul, dsPolyFun_add, dsPolyFun_add, hp₁, hp₂, add_smul, smul_add]
    abel
  | monomial n a =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      rw [mul_add, dsPolyFun_add, dsPolyFun_add, hq₁, hq₂, smul_add, add_smul]
      abel
    | monomial m b =>
      rw [Polynomial.monomial_mul_monomial, dsPolyFun_monomial, dsPolyFun_monomial,
        dsPolyFun_monomial, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul,
        map_mul, smul_eq_mul, smul_eq_mul, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial]
      ring

private noncomputable def dsPoly :
    Derivation ℚ (Polynomial (RatFunc ℚ)) (Polynomial (RatFunc ℚ)) where
  toFun := dsPolyFun
  map_add' := dsPolyFun_add
  map_smul' := dsPolyFun_smul
  map_one_eq_zero' := dsPolyFun_one
  leibniz' := dsPolyFun_leibniz

private theorem dsPoly_C (a : RatFunc ℚ) :
    dsPoly (Polynomial.C a) = Polynomial.C (ds0 a) := by
  change dsPolyFun (Polynomial.C a) = Polynomial.C (ds0 a)
  rw [← Polynomial.monomial_zero_left, dsPolyFun_monomial, pow_zero, mul_one]

private theorem dsPoly_X : dsPoly Polynomial.X = 0 := by
  change dsPolyFun Polynomial.X = 0
  rw [← Polynomial.monomial_one_one_eq_X, dsPolyFun_monomial, Derivation.map_one_eq_zero,
    map_zero, zero_mul]

private noncomputable def ds : Derivation ℚ kdvHodographAlgebra kdvHodographAlgebra :=
  dsPoly.localization (nonZeroDivisors (Polynomial (RatFunc ℚ))) kdvHodographAlgebra

private theorem dxi_xiA : dxi xiA = 1 := by
  change
    ((Polynomial.derivative' :
        Derivation (RatFunc ℚ) (Polynomial (RatFunc ℚ)) (Polynomial (RatFunc ℚ))).localization
      (nonZeroDivisors (Polynomial (RatFunc ℚ))) kdvHodographAlgebra) xiA = 1
  rw [xiA, ← RatFunc.algebraMap_X, Derivation.localization_algebraMap,
    Polynomial.derivative'_apply, Polynomial.derivative_X, map_one]

private theorem dxi_sA : dxi sA = 0 := by
  change
    ((Polynomial.derivative' :
        Derivation (RatFunc ℚ) (Polynomial (RatFunc ℚ)) (Polynomial (RatFunc ℚ))).localization
      (nonZeroDivisors (Polynomial (RatFunc ℚ))) kdvHodographAlgebra) sA = 0
  rw [sA, ← RatFunc.algebraMap_eq_C]
  exact Derivation.map_algebraMap _ _

private theorem ds_xiA : ds xiA = 0 := by
  rw [ds, xiA, ← RatFunc.algebraMap_X, Derivation.localization_algebraMap, dsPoly_X, map_zero]

private theorem ds_sA : ds sA = 1 := by
  rw [ds, sA, ← RatFunc.algebraMap_C, Derivation.localization_algebraMap, dsPoly_C, ds0,
    ← RatFunc.algebraMap_X, Derivation.localization_algebraMap, Polynomial.derivative'_apply,
    Polynomial.derivative_X, map_one, map_one, map_one]

private theorem derivation_eq_zero_of_apply_generators
    (D : Derivation ℚ kdvHodographAlgebra kdvHodographAlgebra)
    (hxi : D xiA = 0) (hs : D sA = 0) : D = 0 := by
  have hCpoly (q : Polynomial ℚ) :
      D (RatFunc.C (algebraMap (Polynomial ℚ) (RatFunc ℚ) q)) = 0 := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, add_zero]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.leibniz_pow]
      have hCa : D (RatFunc.C (algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C a))) = 0 := by
        have hEq : RatFunc.C (RatFunc.C a) = algebraMap ℚ kdvHodographAlgebra a := by
          rw [← Rat.num_div_den a, map_div₀, map_div₀, map_div₀, _root_.map_intCast,
            _root_.map_intCast, _root_.map_intCast, _root_.map_natCast, _root_.map_natCast,
            _root_.map_natCast]
        rw [RatFunc.algebraMap_C, hEq]
        exact Derivation.map_algebraMap D a
      have hX : D (RatFunc.C (algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X)) = 0 := by
        rw [RatFunc.algebraMap_X]
        exact hs
      rw [hCa, hX]
      simp only [mul_zero, smul_zero, add_zero]
  have hC (c : RatFunc ℚ) : D (RatFunc.C c) = 0 := by
    induction c using RatFunc.induction_on with
    | f p q hq =>
      set numC : kdvHodographAlgebra :=
        RatFunc.C (algebraMap (Polynomial ℚ) (RatFunc ℚ) p)
      set denC : kdvHodographAlgebra :=
        RatFunc.C (algebraMap (Polynomial ℚ) (RatFunc ℚ) q)
      have hdenC : denC ≠ 0 := by
        intro h0
        have hq0 : algebraMap (Polynomial ℚ) (RatFunc ℚ) q = 0 :=
          RatFunc.C_injective (by simpa [denC] using h0)
        exact RatFunc.algebraMap_ne_zero hq hq0
      have hmul :
          denC * RatFunc.C (algebraMap (Polynomial ℚ) (RatFunc ℚ) p /
            algebraMap (Polynomial ℚ) (RatFunc ℚ) q) = numC := by
        rw [map_div₀]
        exact mul_div_cancel₀ _ hdenC
      have hD := congrArg D hmul
      rw [Derivation.leibniz, smul_eq_mul, hCpoly q, hCpoly p, smul_zero, add_zero] at hD
      exact mul_eq_zero.mp hD |>.resolve_left hdenC
  have hpoly (p : Polynomial (RatFunc ℚ)) :
      D (algebraMap (Polynomial (RatFunc ℚ)) kdvHodographAlgebra p) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Derivation.leibniz, smul_eq_mul,
        smul_eq_mul, Derivation.leibniz_pow, RatFunc.algebraMap_C, hC a, RatFunc.algebraMap_X,
        ← xiA, hxi]
      simp only [mul_zero, smul_zero, add_zero]
  refine Derivation.ext fun x ↦ ?_
  induction x using RatFunc.induction_on with
  | f p q hq =>
    set numA : kdvHodographAlgebra :=
      algebraMap (Polynomial (RatFunc ℚ)) kdvHodographAlgebra p
    set denA : kdvHodographAlgebra :=
      algebraMap (Polynomial (RatFunc ℚ)) kdvHodographAlgebra q
    have hdenA : denA ≠ 0 := RatFunc.algebraMap_ne_zero hq
    have hmul : denA * (numA / denA) = numA := mul_div_cancel₀ _ hdenA
    have hD := congrArg D hmul
    rw [Derivation.leibniz, smul_eq_mul, hpoly q, hpoly p, smul_zero, add_zero] at hD
    exact mul_eq_zero.mp hD |>.resolve_left hdenA

private theorem dxi_ds_lie : ⁅dxi, ds⁆ = 0 := by
  refine derivation_eq_zero_of_apply_generators _ ?_ ?_
  · rw [Derivation.commutator_apply, ds_xiA, dxi_xiA, map_zero, Derivation.map_one_eq_zero,
      sub_self]
  · rw [Derivation.commutator_apply, ds_sA, dxi_sA, Derivation.map_one_eq_zero, map_zero,
      sub_self]

private theorem derivation_div_xi_pow (D : Derivation ℚ kdvHodographAlgebra kdvHodographAlgebra)
    (c : ℚ) (n : ℕ) :
    D (algebraMap ℚ kdvHodographAlgebra c / xiA ^ n) =
      -(algebraMap ℚ kdvHodographAlgebra (c * n) * D xiA / xiA ^ (n + 1)) := by
  have hxn : xiA ^ n ≠ 0 := pow_ne_zero n xiA_ne_zero
  have hmul :
      xiA ^ n * (algebraMap ℚ kdvHodographAlgebra c / xiA ^ n) =
        algebraMap ℚ kdvHodographAlgebra c :=
    mul_div_cancel₀ _ hxn
  have hD := congrArg D hmul
  rw [Derivation.leibniz, smul_eq_mul, Derivation.map_algebraMap, Derivation.leibniz_pow] at hD
  simp only [smul_eq_mul, nsmul_eq_mul] at hD
  have hmul' :
      xiA ^ n * D (algebraMap ℚ kdvHodographAlgebra c / xiA ^ n) =
        -(↑n * xiA ^ (n - 1) * D xiA * (algebraMap ℚ kdvHodographAlgebra c / xiA ^ n)) := by
    rw [eq_neg_of_add_eq_zero_left hD]
    ring
  cases n with
  | zero =>
    rw [pow_zero, one_mul, CharP.cast_eq_zero, zero_mul, mul_zero, add_zero] at hD
    rw [pow_zero, hD, Nat.cast_zero, mul_zero, map_zero, zero_mul, zero_div, neg_zero]
  | succ k =>
    have hstep :
        D (algebraMap ℚ kdvHodographAlgebra c / xiA ^ (k + 1)) =
          -(↑(k + 1) * xiA ^ k * D xiA * (algebraMap ℚ kdvHodographAlgebra c / xiA ^ (k + 1))) /
            xiA ^ (k + 1) :=
      (eq_div_iff (pow_ne_zero (k + 1) xiA_ne_zero)).mpr (by rw [mul_comm]; exact hmul')
    rw [hstep]
    have hxk : xiA ^ k ≠ 0 := pow_ne_zero k xiA_ne_zero
    have hxk1 : xiA ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) xiA_ne_zero
    have hxk2 : xiA ^ (k + 1 + 1) ≠ 0 := pow_ne_zero (k + 1 + 1) xiA_ne_zero
    field_simp [hxk, hxk1, hxk2, xiA_ne_zero]
    rw [map_mul, _root_.map_natCast]
    ring

/-- Rational KdV field `u = 1 - 2 / ξ^2` (`u_{t_3} = 6 u_ξ`, `u_{t_5} = 30 u_ξ`). -/
noncomputable def kdvHodographField : kdvHodographAlgebra :=
  1 - algebraMap ℚ kdvHodographAlgebra 2 / xiA ^ 2

/-- Rational Schrödinger eigenfunction `ψ = 1 / ξ` (eigenvalue `λ = 1`). -/
noncomputable def kdvHodographEigenfn : kdvHodographAlgebra :=
  1 / xiA

/-- Conserved density `ρ̄ = -1 + 6 / ξ^2 - 12 / ξ^4 + 16 / ξ^6` evaluated along
`u = 1 - 2 / ξ^2`. -/
noncomputable def kdvHodographDensity : kdvHodographAlgebra :=
  -1 + algebraMap ℚ kdvHodographAlgebra 6 / xiA ^ 2 -
    algebraMap ℚ kdvHodographAlgebra 12 / xiA ^ 4 +
    algebraMap ℚ kdvHodographAlgebra 16 / xiA ^ 6

private noncomputable def hodographDenom : kdvHodographAlgebra :=
  1 + kdvHodographDensity

private theorem hodographDenom_eq :
    hodographDenom = (6 * xiA ^ 4 - 12 * xiA ^ 2 + 16) / xiA ^ 6 := by
  unfold hodographDenom kdvHodographDensity
  have h1 : algebraMap ℚ kdvHodographAlgebra 6 = 6 := by simp
  have h2 : algebraMap ℚ kdvHodographAlgebra 12 = 12 := by simp
  have h3 : algebraMap ℚ kdvHodographAlgebra 16 = 16 := by simp
  rw [h1, h2, h3]
  field_simp [xiA_ne_zero]
  ring

private theorem hodographDenom_ne_zero : hodographDenom ≠ 0 := by
  rw [hodographDenom_eq]
  refine div_ne_zero ?_ (pow_ne_zero 6 xiA_ne_zero)
  intro h0
  have halg :
      algebraMap (Polynomial (RatFunc ℚ)) kdvHodographAlgebra
          (6 * Polynomial.X ^ 4 - 12 * Polynomial.X ^ 2 + 16) = 0 := by
    rw [map_add, map_sub, map_mul, map_mul, map_pow, map_pow, map_ofNat, map_ofNat, map_ofNat,
      RatFunc.algebraMap_X]
    exact h0
  have hp :
      (6 * Polynomial.X ^ 4 - 12 * Polynomial.X ^ 2 + 16 : Polynomial (RatFunc ℚ)) = 0 :=
    RatFunc.algebraMap_injective (RatFunc ℚ) (halg.trans (map_zero _).symm)
  have hev := congrArg (Polynomial.eval 1) hp
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_X] at hev
  norm_num at hev

private noncomputable def hodographDy : Derivation ℚ kdvHodographAlgebra kdvHodographAlgebra :=
  hodographDenom⁻¹ • (dxi + ds)

private noncomputable def hodographDx : Derivation ℚ kdvHodographAlgebra kdvHodographAlgebra :=
  hodographDenom⁻¹ • (dxi - kdvHodographDensity • ds)

private noncomputable def hodographDt3 : Derivation ℚ kdvHodographAlgebra kdvHodographAlgebra :=
  (6 : ℚ) • hodographDx - (3 / 2 : ℚ) • hodographDy

private noncomputable def hodographDt5 : Derivation ℚ kdvHodographAlgebra kdvHodographAlgebra :=
  (30 : ℚ) • hodographDx - (12 : ℚ) • hodographDy

private theorem hodographDx_add_density_smul_dy :
    deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity = dxi := by
  ext a
  rw [deformedKdVSpatialDeriv_apply, hodographDx, hodographDy, smul_apply, smul_apply,
    sub_apply, add_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hd : 1 + kdvHodographDensity = hodographDenom := rfl
  have hne := hodographDenom_ne_zero
  calc
    hodographDenom⁻¹ * (dxi a - kdvHodographDensity * ds a) +
        kdvHodographDensity * (hodographDenom⁻¹ * (dxi a + ds a)) =
      hodographDenom⁻¹ * ((1 + kdvHodographDensity) * dxi a) := by ring
    _ = (hodographDenom⁻¹ * hodographDenom) * dxi a := by rw [hd, mul_assoc]
    _ = dxi a := by rw [inv_mul_cancel₀ hne, one_mul]

private theorem dxi_kdvHodographField :
    dxi kdvHodographField = algebraMap ℚ kdvHodographAlgebra 4 / xiA ^ 3 := by
  unfold kdvHodographField
  rw [map_sub, Derivation.map_one_eq_zero, zero_sub, derivation_div_xi_pow, dxi_xiA]
  simp only [Nat.cast_ofNat, mul_one]
  norm_num

private theorem dxi_kdvHodographField_sq :
    dxi^[2] kdvHodographField = -(algebraMap ℚ kdvHodographAlgebra 12 / xiA ^ 4) := by
  rw [Function.iterate_succ_apply', Function.iterate_one, dxi_kdvHodographField,
    derivation_div_xi_pow, dxi_xiA]
  simp only [Nat.cast_ofNat, mul_one]
  norm_num

private theorem dxi_kdvHodographField_cube :
    dxi^[3] kdvHodographField = algebraMap ℚ kdvHodographAlgebra 48 / xiA ^ 5 := by
  rw [Function.iterate_succ_apply', dxi_kdvHodographField_sq, map_neg, derivation_div_xi_pow,
    dxi_xiA]
  simp only [Nat.cast_ofNat, mul_one]
  norm_num

private theorem dxi_kdvHodographField_four :
    dxi^[4] kdvHodographField = -(algebraMap ℚ kdvHodographAlgebra 240 / xiA ^ 6) := by
  rw [Function.iterate_succ_apply', dxi_kdvHodographField_cube, derivation_div_xi_pow, dxi_xiA]
  simp only [Nat.cast_ofNat, mul_one]
  norm_num

private theorem dxi_kdvHodographField_five :
    dxi^[5] kdvHodographField = algebraMap ℚ kdvHodographAlgebra 1440 / xiA ^ 7 := by
  rw [Function.iterate_succ_apply', dxi_kdvHodographField_four, map_neg, derivation_div_xi_pow,
    dxi_xiA]
  simp only [Nat.cast_ofNat, mul_one]
  norm_num

private theorem dxi_kdvHodographDensity :
    dxi kdvHodographDensity =
      -(algebraMap ℚ kdvHodographAlgebra 12 / xiA ^ 3) +
        algebraMap ℚ kdvHodographAlgebra 48 / xiA ^ 5 -
        algebraMap ℚ kdvHodographAlgebra 96 / xiA ^ 7 := by
  unfold kdvHodographDensity
  rw [map_add, map_sub, map_add, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_add,
    derivation_div_xi_pow, derivation_div_xi_pow, derivation_div_xi_pow, dxi_xiA]
  simp only [Nat.cast_ofNat, mul_one]
  norm_num
  ring

private theorem ds_kdvHodographDensity : ds kdvHodographDensity = 0 := by
  unfold kdvHodographDensity
  rw [map_add, map_sub, map_add, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_add,
    derivation_div_xi_pow, derivation_div_xi_pow, derivation_div_xi_pow, ds_xiA]
  simp

private theorem ds_hodographDenom : ds hodographDenom = 0 := by
  unfold hodographDenom
  rw [map_add, Derivation.map_one_eq_zero, zero_add, ds_kdvHodographDensity]

private theorem dxi_hodographDenom : dxi hodographDenom = dxi kdvHodographDensity := by
  unfold hodographDenom
  rw [map_add, Derivation.map_one_eq_zero, zero_add]

private theorem derivation_inv_hodographDenom
    (D : Derivation ℚ kdvHodographAlgebra kdvHodographAlgebra) :
    D hodographDenom⁻¹ = -(D hodographDenom / hodographDenom ^ 2) := by
  have hmul : hodographDenom * hodographDenom⁻¹ = 1 := mul_inv_cancel₀ hodographDenom_ne_zero
  have hD := congrArg D hmul
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at hD
  have hmul' : hodographDenom * D hodographDenom⁻¹ = -(D hodographDenom * hodographDenom⁻¹) := by
    rw [eq_neg_of_add_eq_zero_left hD]
    ring
  rw [← neg_div, eq_div_iff (pow_ne_zero 2 hodographDenom_ne_zero)]
  have hcalc :
      D hodographDenom⁻¹ * hodographDenom ^ 2 =
        (hodographDenom * D hodographDenom⁻¹) * hodographDenom := by ring
  rw [hcalc, hmul']
  field_simp [hodographDenom_ne_zero]

private theorem lie_hodographDx_dy : ⁅hodographDx, hodographDy⁆ = 0 := by
  refine derivation_eq_zero_of_apply_generators _ ?_ ?_
  · rw [Derivation.commutator_apply, hodographDx, hodographDy]
    have h1 : (hodographDenom⁻¹ • (dxi + ds)) xiA = hodographDenom⁻¹ := by
      rw [smul_apply, add_apply, dxi_xiA, ds_xiA, add_zero, smul_eq_mul, mul_one]
    have h2 : (hodographDenom⁻¹ • (dxi - kdvHodographDensity • ds)) xiA = hodographDenom⁻¹ := by
      rw [smul_apply, sub_apply, smul_apply, dxi_xiA, ds_xiA, smul_zero, sub_zero,
        smul_eq_mul, mul_one]
    rw [h1, h2]
    simp only [smul_apply, sub_apply, add_apply, smul_eq_mul, derivation_inv_hodographDenom,
      dxi_hodographDenom, ds_hodographDenom, zero_div]
    ring
  · rw [Derivation.commutator_apply, hodographDx, hodographDy]
    have h1 : (hodographDenom⁻¹ • (dxi + ds)) sA = hodographDenom⁻¹ := by
      rw [smul_apply, add_apply, dxi_sA, ds_sA, zero_add, smul_eq_mul, mul_one]
    have h2 :
        (hodographDenom⁻¹ • (dxi - kdvHodographDensity • ds)) sA =
          -(kdvHodographDensity * hodographDenom⁻¹) := by
      rw [smul_apply, sub_apply, smul_apply, dxi_sA, ds_sA, zero_sub, smul_eq_mul, smul_eq_mul,
        mul_one, mul_neg]
      ring
    rw [h1, h2]
    simp only [smul_apply, sub_apply, add_apply, smul_eq_mul, map_neg, Derivation.leibniz,
      derivation_inv_hodographDenom, dxi_hodographDenom, ds_hodographDenom, ds_kdvHodographDensity,
      zero_div, neg_zero, mul_zero, add_zero, sub_zero]
    have hd : 1 + kdvHodographDensity = hodographDenom := rfl
    have hne := hodographDenom_ne_zero
    field_simp [hne]
    rw [← hd]
    ring

private theorem lie_hodograph_comm :
    ⁅hodographDx, hodographDt3⁆ = 0 ∧
    ⁅hodographDx, hodographDt5⁆ = 0 ∧
    ⁅hodographDt3, hodographDy⁆ = 0 ∧
    ⁅hodographDt5, hodographDy⁆ = 0 ∧
    ⁅hodographDt3, hodographDt5⁆ = 0 := by
  have hxy := lie_hodographDx_dy
  have hyx : ⁅hodographDy, hodographDx⁆ = 0 := by rw [← lie_skew, hxy, neg_zero]
  have hxx : ⁅hodographDx, hodographDx⁆ = 0 := lie_self _
  have hyy : ⁅hodographDy, hodographDy⁆ = 0 := lie_self _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext a
    simp only [hodographDt3, lie_sub, lie_smul, hxx, hxy, smul_zero, sub_zero, zero_apply]
  · ext a
    simp only [hodographDt5, lie_sub, lie_smul, hxx, hxy, smul_zero, sub_zero, zero_apply]
  · ext a
    simp only [hodographDt3, sub_lie, smul_lie, hxy, hyy, smul_zero, sub_zero, zero_apply]
  · ext a
    simp only [hodographDt5, sub_lie, smul_lie, hxy, hyy, smul_zero, sub_zero, zero_apply]
  · ext a
    simp only [hodographDt3, hodographDt5, sub_lie, lie_sub, smul_lie, lie_smul, hxx, hxy, hyx,
      hyy, smul_zero, sub_zero, zero_apply]

private theorem kdvHodographDensity_spec :
    kdvHodographDensity =
      algebraMap ℚ kdvHodographAlgebra (1 / 2 : ℚ) *
          (deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity
            kdvHodographField) ^ 2 -
        kdvHodographField ^ 3 := by
  rw [hodographDx_add_density_smul_dy, dxi_kdvHodographField]
  unfold kdvHodographDensity kdvHodographField
  simp only [show algebraMap ℚ kdvHodographAlgebra (1 / 2 : ℚ) = (1 / 2 : kdvHodographAlgebra) by
    simp,
    show algebraMap ℚ kdvHodographAlgebra 2 = 2 by simp,
    show algebraMap ℚ kdvHodographAlgebra 4 = 4 by simp,
    show algebraMap ℚ kdvHodographAlgebra 6 = 6 by simp,
    show algebraMap ℚ kdvHodographAlgebra 12 = 12 by simp,
    show algebraMap ℚ kdvHodographAlgebra 16 = 16 by simp]
  field_simp [xiA_ne_zero]
  ring

private theorem deformJetPoly_kdvFlux3_hodograph :
    deformJetPoly (deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity)
        (fun _ : Unit ↦ kdvHodographField) kdvFlux3 =
      6 * kdvHodographDensity + algebraMap ℚ kdvHodographAlgebra (3 / 2 : ℚ) := by
  rw [hodographDx_add_density_smul_dy, kdvFlux3_def]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, deformJetPoly_C, deformJetPoly_X,
    Function.iterate_zero_apply, Function.iterate_one, dxi_kdvHodographField,
    dxi_kdvHodographField_sq, dxi_kdvHodographField_cube]
  unfold kdvHodographField kdvHodographDensity
  simp only [show algebraMap ℚ kdvHodographAlgebra (1 / 2 : ℚ) = 1 / 2 by simp,
    show algebraMap ℚ kdvHodographAlgebra (3 / 2 : ℚ) = 3 / 2 by simp,
    show algebraMap ℚ kdvHodographAlgebra (9 / 2 : ℚ) = 9 / 2 by simp,
    show algebraMap ℚ kdvHodographAlgebra 2 = 2 by simp,
    show algebraMap ℚ kdvHodographAlgebra 6 = 6 by simp,
    show algebraMap ℚ kdvHodographAlgebra 12 = 12 by simp,
    show algebraMap ℚ kdvHodographAlgebra 16 = 16 by simp]
  field_simp [xiA_ne_zero]
  ring

private theorem deformJetPoly_kdvFlux5_hodograph :
    deformJetPoly (deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity)
        (fun _ : Unit ↦ kdvHodographField) kdvFlux5 =
      30 * kdvHodographDensity + algebraMap ℚ kdvHodographAlgebra 12 := by
  rw [hodographDx_add_density_smul_dy, kdvFlux5_def]
  simp only [map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat, deformJetPoly_C,
    deformJetPoly_X, Function.iterate_zero_apply, Function.iterate_one, dxi_kdvHodographField,
    dxi_kdvHodographField_sq, dxi_kdvHodographField_cube, dxi_kdvHodographField_four,
    dxi_kdvHodographField_five]
  unfold kdvHodographField kdvHodographDensity
  simp only [show algebraMap ℚ kdvHodographAlgebra (1 / 2 : ℚ) = 1 / 2 by simp,
    show algebraMap ℚ kdvHodographAlgebra 2 = 2 by simp,
    show algebraMap ℚ kdvHodographAlgebra 6 = 6 by simp,
    show algebraMap ℚ kdvHodographAlgebra 12 = 12 by simp,
    show algebraMap ℚ kdvHodographAlgebra 16 = 16 by simp]
  field_simp [xiA_ne_zero]
  ring

private theorem deformedKdVTimeDeriv_flux3_eq :
    deformedKdVTimeDeriv hodographDt3 hodographDx hodographDy kdvHodographDensity
        kdvHodographField kdvFlux3 =
      (6 : ℚ) • dxi := by
  rw [deformedKdVTimeDeriv_def, deformJetPoly_kdvFlux3_hodograph]
  ext a
  simp only [add_apply, smul_apply, hodographDt3, sub_apply, smul_eq_mul]
  have h1 : hodographDx a + kdvHodographDensity * hodographDy a = dxi a := by
    rw [← deformedKdVSpatialDeriv_apply]
    exact Derivation.congr_fun hodographDx_add_density_smul_dy a
  rw [smul_apply, smul_apply, smul_apply, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
    ← h1]
  have hmap6 : algebraMap ℚ kdvHodographAlgebra 6 = 6 := map_ofNat _ 6
  rw [hmap6]
  ring

private theorem deformedKdVTimeDeriv_flux5_eq :
    deformedKdVTimeDeriv hodographDt5 hodographDx hodographDy kdvHodographDensity
        kdvHodographField kdvFlux5 =
      (30 : ℚ) • dxi := by
  rw [deformedKdVTimeDeriv_def, deformJetPoly_kdvFlux5_hodograph]
  ext a
  simp only [add_apply, smul_apply, hodographDt5, sub_apply, smul_eq_mul]
  have h1 : hodographDx a + kdvHodographDensity * hodographDy a = dxi a := by
    rw [← deformedKdVSpatialDeriv_apply]
    exact Derivation.congr_fun hodographDx_add_density_smul_dy a
  rw [smul_apply, smul_apply, smul_apply, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
    ← h1]
  have hmap30 : algebraMap ℚ kdvHodographAlgebra 30 = 30 := map_ofNat _ 30
  rw [hmap30]
  ring

private theorem dxi_kdvHodographEigenfn :
    dxi kdvHodographEigenfn = -(1 / xiA ^ 2) := by
  unfold kdvHodographEigenfn
  rw [← map_one (algebraMap ℚ kdvHodographAlgebra), ← pow_one xiA, derivation_div_xi_pow, dxi_xiA]
  simp only [Nat.cast_one, mul_one, map_one]
  norm_num

private theorem dxi_kdvHodographEigenfn_sq :
    dxi^[2] kdvHodographEigenfn = algebraMap ℚ kdvHodographAlgebra 2 / xiA ^ 3 := by
  rw [Function.iterate_succ_apply', Function.iterate_one, dxi_kdvHodographEigenfn, map_neg,
    ← map_one (algebraMap ℚ kdvHodographAlgebra), derivation_div_xi_pow, dxi_xiA]
  simp only [one_mul, Nat.cast_ofNat, mul_one]
  norm_num

private theorem dxi_kdvHodographEigenfn_cube :
    dxi^[3] kdvHodographEigenfn = -(algebraMap ℚ kdvHodographAlgebra 6 / xiA ^ 4) := by
  rw [Function.iterate_succ_apply', dxi_kdvHodographEigenfn_sq, derivation_div_xi_pow, dxi_xiA]
  simp only [Nat.cast_ofNat, mul_one]
  norm_num

/-- **Joint non-vacuity witness for the deformed KdV theory (`arXiv:2305.08449v1`, Section 4,
Example 1)**: exhibits commuting base derivations `(dt3, dt5, dx, dy)` on `ℚ(ξ, s)`, a
non-constant field `u = 1 - 2 / ξ^2` (`dx u ≠ 0`, `dy u ≠ 0`, `dt3 u ≠ 0`, `dt5 u ≠ 0`), an
implicit conserved density `rbar ≠ 0` solving `rbar = (1/2) (L̂ u)^2 - u^3` with regular Jacobian
`IsRegular (1 - L̂ u * dy u)`, and an eigenfunction `ψ = 1 / ξ` (`dy ψ ≠ 0`) simultaneously
satisfying:
1. the deformed KdV equation `T̂_3 u = F̄_3` and fifth-order flow `T̂_5 u = F̄_5`;
2. `[L̂, T̂_3] = 0` and `[L̂, T̂_5] = 0` (via `lie_deformedKdVSpatialDeriv_timeDeriv_eq_zero`);
3. the deformed Schrödinger Lax equations `L̂^2 ψ + u ψ = ψ`,
   `dt_3 ψ = 4 L̂^3 ψ + 6 u L̂ ψ + 3 (L̂ u) ψ - J̄_3 dy ψ`,
   `T̂_3(M̄) = [N̄, M̄]` (via `deformedKdV_laxEquation_of_eq`), and
   `T̂_3 (L̂^2 ψ + u ψ - ψ) = N̄ (L̂^2 ψ + u ψ - ψ)` (via `deformedKdV_lax_compatibility`);
4. the deformed hierarchy involution `[dt3, dt5] u = 0`
   (via `lie_deformedKdV_all_n_noncircular`). -/
theorem exists_deformedKdV_rational_hodograph_witness :
    ∃ (dt3 dt5 dx dy : Derivation ℚ kdvHodographAlgebra kdvHodographAlgebra)
      (rbar u ψ : kdvHodographAlgebra),
      ⁅dx, dt3⁆ = 0 ∧ ⁅dx, dt5⁆ = 0 ∧ ⁅dx, dy⁆ = 0 ∧
      ⁅dt3, dy⁆ = 0 ∧ ⁅dt5, dy⁆ = 0 ∧ ⁅dt3, dt5⁆ = 0 ∧
      rbar ≠ 0 ∧ dx u ≠ 0 ∧ dy u ≠ 0 ∧ dt3 u ≠ 0 ∧ dt5 u ≠ 0 ∧ dy ψ ≠ 0 ∧
      rbar = algebraMap ℚ kdvHodographAlgebra (1 / 2 : ℚ) *
          (deformedKdVSpatialDeriv dx dy rbar u) ^ 2 - u ^ 3 ∧
      IsRegular (1 - deformedKdVSpatialDeriv dx dy rbar u * dy u) ∧
      deformedKdVTimeDeriv dt3 dx dy rbar u kdvFlux3 u =
        deformJetPoly (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) (kdvFlow3 ()) ∧
      deformedKdVTimeDeriv dt5 dx dy rbar u kdvFlux5 u =
        deformJetPoly (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) (kdvFlow5 ()) ∧
      (deformedKdVSpatialDeriv dx dy rbar)^[2] ψ + u * ψ =
        algebraMap ℚ kdvHodographAlgebra 1 * ψ ∧
      dt3 ψ =
        4 * (deformedKdVSpatialDeriv dx dy rbar)^[3] ψ +
          6 * u * deformedKdVSpatialDeriv dx dy rbar ψ +
          3 * deformedKdVSpatialDeriv dx dy rbar u * ψ -
          deformJetPoly (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) kdvFlux3 * dy ψ ∧
      ⁅deformedKdVSpatialDeriv dx dy rbar,
        deformedKdVTimeDeriv dt3 dx dy rbar u kdvFlux3⁆ = 0 ∧
      ⁅deformedKdVSpatialDeriv dx dy rbar,
        deformedKdVTimeDeriv dt5 dx dy rbar u kdvFlux5⁆ = 0 ∧
      PseudoDifferential.oreMapDeriv (deformedKdVTimeDeriv dt3 dx dy rbar u kdvFlux3)
          (deformDiffOp (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) (kdvLaxM 1)) =
        ⁅deformDiffOp (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) kdvLaxN,
          deformDiffOp (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) (kdvLaxM 1)⁆ ∧
      deformedKdVTimeDeriv dt3 dx dy rbar u kdvFlux3
          ((deformedKdVSpatialDeriv dx dy rbar)^[2] ψ + u * ψ -
            algebraMap ℚ kdvHodographAlgebra 1 * ψ) =
        evalDiffOp (deformedKdVSpatialDeriv dx dy rbar)
          (deformDiffOp (deformedKdVSpatialDeriv dx dy rbar) (fun _ : Unit ↦ u) kdvLaxN)
          ((deformedKdVSpatialDeriv dx dy rbar)^[2] ψ + u * ψ -
            algebraMap ℚ kdvHodographAlgebra 1 * ψ) ∧
      ⁅dt3, dt5⁆ u = 0 := by
  have ⟨hxdt3, hxdt5, hdt3y, hdt5y, hdt35⟩ := lie_hodograph_comm
  have hxdy := lie_hodographDx_dy
  have hrbar : kdvHodographDensity =
      algebraMap ℚ kdvHodographAlgebra (1 / 2 : ℚ) *
          (deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity
            kdvHodographField) ^ 2 -
        kdvHodographField ^ 3 := kdvHodographDensity_spec
  have hT3u :
      deformedKdVTimeDeriv hodographDt3 hodographDx hodographDy kdvHodographDensity
          kdvHodographField kdvFlux3 kdvHodographField =
        deformJetPoly (deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity)
          (fun _ : Unit ↦ kdvHodographField) (kdvFlow3 ()) := by
    rw [deformedKdVTimeDeriv_flux3_eq, hodographDx_add_density_smul_dy, smul_apply,
      Algebra.smul_def]
    simp only [kdvFlow3_unit, map_add, map_mul, map_ofNat, deformJetPoly_X,
      Function.iterate_zero_apply, Function.iterate_one, dxi_kdvHodographField,
      dxi_kdvHodographField_cube]
    unfold kdvHodographField
    have h2 : algebraMap ℚ kdvHodographAlgebra 2 = 2 := map_ofNat _ 2
    rw [h2]
    field_simp [xiA_ne_zero]
    ring
  have hT5u :
      deformedKdVTimeDeriv hodographDt5 hodographDx hodographDy kdvHodographDensity
          kdvHodographField kdvFlux5 kdvHodographField =
        deformJetPoly (deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity)
          (fun _ : Unit ↦ kdvHodographField) (kdvFlow5 ()) := by
    rw [deformedKdVTimeDeriv_flux5_eq, hodographDx_add_density_smul_dy, smul_apply,
      Algebra.smul_def]
    simp only [kdvFlow5_unit, map_add, map_mul, map_pow, map_ofNat, deformJetPoly_X,
      Function.iterate_zero_apply, Function.iterate_one, dxi_kdvHodographField,
      dxi_kdvHodographField_sq, dxi_kdvHodographField_cube, dxi_kdvHodographField_five]
    unfold kdvHodographField
    have h2 : algebraMap ℚ kdvHodographAlgebra 2 = 2 := map_ofNat _ 2
    rw [h2]
    field_simp [xiA_ne_zero]
    ring
  have hreg_ne :
      1 - deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity kdvHodographField *
          hodographDy kdvHodographField ≠ 0 := by
    rw [hodographDx_add_density_smul_dy, dxi_kdvHodographField, hodographDy, smul_apply,
      add_apply, smul_eq_mul]
    have hds_u : ds kdvHodographField = 0 := by
      unfold kdvHodographField
      rw [map_sub, Derivation.map_one_eq_zero, zero_sub, derivation_div_xi_pow, ds_xiA]
      simp
    rw [hds_u, add_zero, dxi_kdvHodographField, hodographDenom_eq]
    have hden_ne : (6 * xiA ^ 4 - 12 * xiA ^ 2 + 16 : kdvHodographAlgebra) ≠ 0 := by
      intro h0
      have halg :
          algebraMap (Polynomial (RatFunc ℚ)) kdvHodographAlgebra
              (6 * Polynomial.X ^ 4 - 12 * Polynomial.X ^ 2 + 16) = 0 := by
        rw [map_add, map_sub, map_mul, map_mul, map_pow, map_pow, map_ofNat, map_ofNat, map_ofNat,
          RatFunc.algebraMap_X]
        exact h0
      have hp :
          (6 * Polynomial.X ^ 4 - 12 * Polynomial.X ^ 2 + 16 : Polynomial (RatFunc ℚ)) = 0 :=
        RatFunc.algebraMap_injective (RatFunc ℚ) (halg.trans (map_zero _).symm)
      have hev := congrArg (Polynomial.eval 1) hp
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_ofNat, Polynomial.eval_X] at hev
      norm_num at hev
    have hpoly_eq :
        1 - algebraMap ℚ kdvHodographAlgebra 4 / xiA ^ 3 *
            (((6 * xiA ^ 4 - 12 * xiA ^ 2 + 16) / xiA ^ 6)⁻¹ *
              (algebraMap ℚ kdvHodographAlgebra 4 / xiA ^ 3)) =
          (6 * xiA ^ 4 - 12 * xiA ^ 2) / (6 * xiA ^ 4 - 12 * xiA ^ 2 + 16) := by
      have h4 : algebraMap ℚ kdvHodographAlgebra 4 = 4 := map_ofNat _ 4
      rw [h4, inv_div]
      generalize hD : (6 * xiA ^ 4 - 12 * xiA ^ 2 + 16 : kdvHodographAlgebra) = D
      have hD_ne : D ≠ 0 := hD ▸ hden_ne
      calc
        1 - 4 / xiA ^ 3 * (xiA ^ 6 / D * (4 / xiA ^ 3)) = (D - 16) / D := by
          field_simp [xiA_ne_zero, hD_ne]
          ring
        _ = (6 * xiA ^ 4 - 12 * xiA ^ 2) / D := by
          rw [← hD]
          ring
    rw [hpoly_eq]
    refine div_ne_zero ?_ hden_ne
    intro h0
    have halg :
        algebraMap (Polynomial (RatFunc ℚ)) kdvHodographAlgebra
            (6 * Polynomial.X ^ 4 - 12 * Polynomial.X ^ 2) = 0 := by
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_ofNat, map_ofNat, RatFunc.algebraMap_X]
      exact h0
    have hp : (6 * Polynomial.X ^ 4 - 12 * Polynomial.X ^ 2 : Polynomial (RatFunc ℚ)) = 0 :=
      RatFunc.algebraMap_injective (RatFunc ℚ) (halg.trans (map_zero _).symm)
    have hev := congrArg (Polynomial.eval 2) hp
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_ofNat, Polynomial.eval_X] at hev
    norm_num at hev
  have hreg :
      IsRegular
        (1 - deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity
            kdvHodographField * hodographDy kdvHodographField) :=
    IsRegular.of_ne_zero hreg_ne
  have hLT3 :
      ⁅deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity,
        deformedKdVTimeDeriv hodographDt3 hodographDx hodographDy kdvHodographDensity
          kdvHodographField kdvFlux3⁆ = 0 :=
    lie_deformedKdVSpatialDeriv_timeDeriv_eq_zero hodographDt3 hodographDx hodographDy
      kdvHodographDensity kdvHodographField (kdvFlow3 ()) kdvFlux3
      hxdt3 hxdy hdt3y hrbar jetTotalDerivT_kdvFlow3_kdvDensity hT3u hreg
  have hLT5 :
      ⁅deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity,
        deformedKdVTimeDeriv hodographDt5 hodographDx hodographDy kdvHodographDensity
          kdvHodographField kdvFlux5⁆ = 0 :=
    lie_deformedKdVSpatialDeriv_timeDeriv_eq_zero hodographDt5 hodographDx hodographDy
      kdvHodographDensity kdvHodographField (kdvFlow5 ()) kdvFlux5
      hxdt5 hxdy hdt5y hrbar jetTotalDerivT_kdvFlow5_kdvDensity hT5u hreg
  have hspec :
      (deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity)^[2]
          kdvHodographEigenfn + kdvHodographField * kdvHodographEigenfn =
        algebraMap ℚ kdvHodographAlgebra 1 * kdvHodographEigenfn := by
    rw [hodographDx_add_density_smul_dy, dxi_kdvHodographEigenfn_sq]
    unfold kdvHodographField kdvHodographEigenfn
    simp only [map_one, one_mul, show algebraMap ℚ kdvHodographAlgebra 2 = 2 by simp]
    field_simp [xiA_ne_zero]
    ring
  have hpsi :
      hodographDt3 kdvHodographEigenfn =
        4 * (deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity)^[3]
            kdvHodographEigenfn +
          6 * kdvHodographField *
            deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity
              kdvHodographEigenfn +
          3 * deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity
              kdvHodographField * kdvHodographEigenfn -
          deformJetPoly (deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity)
              (fun _ : Unit ↦ kdvHodographField) kdvFlux3 *
            hodographDy kdvHodographEigenfn := by
    have hT3psi :
        deformedKdVTimeDeriv hodographDt3 hodographDx hodographDy kdvHodographDensity
            kdvHodographField kdvFlux3 kdvHodographEigenfn =
          6 * dxi kdvHodographEigenfn := by
      rw [deformedKdVTimeDeriv_flux3_eq, smul_apply, Algebra.smul_def]
      simp
    rw [deformedKdVTimeDeriv_apply] at hT3psi
    rw [eq_sub_of_add_eq hT3psi, hodographDx_add_density_smul_dy, dxi_kdvHodographEigenfn,
      dxi_kdvHodographEigenfn_cube, dxi_kdvHodographField]
    unfold kdvHodographField kdvHodographEigenfn
    have h2 : algebraMap ℚ kdvHodographAlgebra 2 = 2 := by simp
    have h4 : algebraMap ℚ kdvHodographAlgebra 4 = 4 := by simp
    have h6 : algebraMap ℚ kdvHodographAlgebra 6 = 6 := by simp
    rw [h2, h4, h6]
    field_simp [xiA_ne_zero]
    ring
  have hT3_eq :
      hodographDt3 kdvHodographField =
        deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity
            ((deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity)^[2]
              kdvHodographField + 3 * kdvHodographField ^ 2) -
          deformJetPoly (deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity)
            (fun _ : Unit ↦ kdvHodographField) kdvFlux3 *
            hodographDy kdvHodographField :=
    (deformedKdV_eq_iff hodographDt3 hodographDx hodographDy kdvHodographDensity
      kdvHodographField).mp (by
      simpa [kdvFlow3_eq_kdvJetFlow, deformJetPoly_kdvJetFlow_eq,
        IntegrablePDE.kdvHierarchyFlow_def, IntegrablePDE.kdvPotential_one] using hT3u)
  have hlaxEq :
      PseudoDifferential.oreMapDeriv
          (deformedKdVTimeDeriv hodographDt3 hodographDx hodographDy kdvHodographDensity
            kdvHodographField kdvFlux3)
          (deformDiffOp (deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity)
            (fun _ : Unit ↦ kdvHodographField) (kdvLaxM 1)) =
        ⁅deformDiffOp (deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity)
            (fun _ : Unit ↦ kdvHodographField) kdvLaxN,
          deformDiffOp (deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity)
            (fun _ : Unit ↦ kdvHodographField) (kdvLaxM 1)⁆ :=
    deformedKdV_laxEquation_of_eq hodographDt3 hodographDx hodographDy kdvHodographDensity
      kdvHodographField 1 hT3_eq
  have hcompat :
      deformedKdVTimeDeriv hodographDt3 hodographDx hodographDy kdvHodographDensity
          kdvHodographField kdvFlux3
          ((deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity)^[2]
              kdvHodographEigenfn +
            kdvHodographField * kdvHodographEigenfn -
            algebraMap ℚ kdvHodographAlgebra 1 * kdvHodographEigenfn) =
        evalDiffOp (deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity)
          (deformDiffOp (deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity)
            (fun _ : Unit ↦ kdvHodographField) kdvLaxN)
          ((deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity)^[2]
              kdvHodographEigenfn +
            kdvHodographField * kdvHodographEigenfn -
            algebraMap ℚ kdvHodographAlgebra 1 * kdvHodographEigenfn) :=
    deformedKdV_lax_compatibility hodographDt3 hodographDx hodographDy kdvHodographDensity
      kdvHodographField kdvHodographEigenfn 1 hLT3 hT3_eq hpsi
  have hcomm_u : ⁅hodographDt3, hodographDt5⁆ kdvHodographField = 0 := by
    have hT3u' :
        deformedKdVTimeDeriv hodographDt3 hodographDx hodographDy kdvHodographDensity
            kdvHodographField (IntegrablePDE.kdvJetFlux 1) kdvHodographField =
          deformJetPoly (deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity)
            (fun _ : Unit ↦ kdvHodographField) (IntegrablePDE.kdvJetFlow 1) := by
      rwa [← kdvFlux3_eq_kdvJetFlux, ← kdvFlow3_eq_kdvJetFlow]
    have hT5u' :
        deformedKdVTimeDeriv hodographDt5 hodographDx hodographDy kdvHodographDensity
            kdvHodographField (IntegrablePDE.kdvJetFlux 2) kdvHodographField =
          deformJetPoly (deformedKdVSpatialDeriv hodographDx hodographDy kdvHodographDensity)
            (fun _ : Unit ↦ kdvHodographField) (IntegrablePDE.kdvJetFlow 2) := by
      rwa [← kdvFlux5_eq_kdvJetFlux, ← kdvFlow5_eq_kdvJetFlow]
    exact lie_deformedKdV_all_n_noncircular hodographDt3 hodographDt5 hodographDx hodographDy
      kdvHodographDensity kdvHodographField 1 2 hxdt3 hxdt5 hxdy hdt3y hdt5y hrbar hreg hT3u' hT5u'
  have hds_u : ds kdvHodographField = 0 := by
    unfold kdvHodographField
    rw [map_sub, Derivation.map_one_eq_zero, zero_sub, derivation_div_xi_pow, ds_xiA]
    simp
  have hds_psi : ds kdvHodographEigenfn = 0 := by
    unfold kdvHodographEigenfn
    rw [← map_one (algebraMap ℚ kdvHodographAlgebra), ← pow_one xiA, derivation_div_xi_pow, ds_xiA]
    simp
  have hdy_u : hodographDy kdvHodographField ≠ 0 := by
    rw [hodographDy, smul_apply, add_apply, hds_u, add_zero, smul_eq_mul, dxi_kdvHodographField]
    refine mul_ne_zero (inv_ne_zero hodographDenom_ne_zero)
      (div_ne_zero (by norm_num) (pow_ne_zero 3 xiA_ne_zero))
  have hdx_u : hodographDx kdvHodographField ≠ 0 := by
    rw [hodographDx, smul_apply, sub_apply, smul_apply, hds_u, smul_zero, sub_zero, smul_eq_mul,
      dxi_kdvHodographField]
    refine mul_ne_zero (inv_ne_zero hodographDenom_ne_zero)
      (div_ne_zero (by norm_num) (pow_ne_zero 3 xiA_ne_zero))
  have hdt3_u : hodographDt3 kdvHodographField ≠ 0 := by
    rw [hodographDt3, sub_apply, smul_apply, smul_apply, hodographDx, hodographDy, smul_apply,
      smul_apply, sub_apply, add_apply, smul_apply, hds_u, smul_zero, sub_zero, add_zero,
      smul_eq_mul, dxi_kdvHodographField, Algebra.smul_def, Algebra.smul_def, ← sub_mul, ← map_sub]
    have hcoeff : algebraMap ℚ kdvHodographAlgebra (6 - 3 / 2 : ℚ) ≠ 0 :=
      (map_ne_zero_iff (algebraMap ℚ kdvHodographAlgebra)
        (RingHom.injective (algebraMap ℚ kdvHodographAlgebra))).mpr (by norm_num)
    exact mul_ne_zero hcoeff
      (mul_ne_zero (inv_ne_zero hodographDenom_ne_zero)
        (div_ne_zero (by norm_num) (pow_ne_zero 3 xiA_ne_zero)))
  have hdt5_u : hodographDt5 kdvHodographField ≠ 0 := by
    rw [hodographDt5, sub_apply, smul_apply, smul_apply, hodographDx, hodographDy, smul_apply,
      smul_apply, sub_apply, add_apply, smul_apply, hds_u, smul_zero, sub_zero, add_zero,
      smul_eq_mul, dxi_kdvHodographField, Algebra.smul_def, Algebra.smul_def, ← sub_mul, ← map_sub]
    have hcoeff : algebraMap ℚ kdvHodographAlgebra (30 - 12 : ℚ) ≠ 0 :=
      (map_ne_zero_iff (algebraMap ℚ kdvHodographAlgebra)
        (RingHom.injective (algebraMap ℚ kdvHodographAlgebra))).mpr (by norm_num)
    exact mul_ne_zero hcoeff
      (mul_ne_zero (inv_ne_zero hodographDenom_ne_zero)
        (div_ne_zero (by norm_num) (pow_ne_zero 3 xiA_ne_zero)))
  have hdy_psi : hodographDy kdvHodographEigenfn ≠ 0 := by
    rw [hodographDy, smul_apply, add_apply, hds_psi, add_zero, smul_eq_mul, dxi_kdvHodographEigenfn]
    refine mul_ne_zero (inv_ne_zero hodographDenom_ne_zero)
      (neg_ne_zero.mpr (div_ne_zero one_ne_zero (pow_ne_zero 2 xiA_ne_zero)))
  have hrbar_ne : kdvHodographDensity ≠ 0 := by
    have hrbar_eq :
        kdvHodographDensity =
          (-xiA ^ 6 + 6 * xiA ^ 4 - 12 * xiA ^ 2 + 16) / xiA ^ 6 := by
      unfold kdvHodographDensity
      have h6 : algebraMap ℚ kdvHodographAlgebra 6 = 6 := by simp
      have h12 : algebraMap ℚ kdvHodographAlgebra 12 = 12 := by simp
      have h16 : algebraMap ℚ kdvHodographAlgebra 16 = 16 := by simp
      rw [h6, h12, h16]
      field_simp [xiA_ne_zero]
    rw [hrbar_eq]
    refine div_ne_zero ?_ (pow_ne_zero 6 xiA_ne_zero)
    intro h0
    have halg :
        algebraMap (Polynomial (RatFunc ℚ)) kdvHodographAlgebra
            (-Polynomial.X ^ 6 + 6 * Polynomial.X ^ 4 - 12 * Polynomial.X ^ 2 + 16) = 0 := by
      rw [map_add, map_sub, map_add, map_neg, map_mul, map_mul, map_pow, map_pow,
        map_pow, map_ofNat, map_ofNat, map_ofNat, RatFunc.algebraMap_X]
      exact h0
    have hp :
        (-Polynomial.X ^ 6 + 6 * Polynomial.X ^ 4 - 12 * Polynomial.X ^ 2 + 16 :
          Polynomial (RatFunc ℚ)) = 0 :=
      RatFunc.algebraMap_injective (RatFunc ℚ) (halg.trans (map_zero _).symm)
    have hev := congrArg (Polynomial.eval 1) hp
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_X] at hev
    norm_num at hev
  exact ⟨hodographDt3, hodographDt5, hodographDx, hodographDy, kdvHodographDensity,
    kdvHodographField, kdvHodographEigenfn,
    hxdt3, hxdt5, hxdy, hdt3y, hdt5y, hdt35,
    hrbar_ne, hdx_u, hdy_u, hdt3_u, hdt5_u, hdy_psi,
    hrbar, hreg, hT3u, hT5u, hspec, hpsi, hLT3, hLT5, hlaxEq, hcompat, hcomm_u⟩

end DeformedKdVWitness

end Papers.arxiv_2305_08449
