module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yossef Musleh, Éric Schost, "Computing the
   Characteristic Polynomial of Endomorphisms of a finite Drinfeld Module using Crystalline
   Cohomology", arXiv:2302.08611, https://arxiv.org/abs/2302.08611. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08611.Complexity

import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FinCases

/-!
# Section 5.5 Worked Example and Joint Non-Vacuity Witnesses

This module provides concrete, fully verified instantiations of the main theorems of
Musleh–Schost (`theorem_cpoly`, `corollary_corpoly`, `theorem_mainresult`, `theorem_mainresult2`,
and `drinfeldCharpoly_frob_coeff_zero`):

1. **Section 5.5 worked example** (`main.tex:1217-1258`): `F = 𝔽₂`, `L = 𝔽₈ = 𝔽₂[t]/(t^3 + t + 1)`,
   `γ_x = t + 1`, `𝔭 = x^3 + x^2 + 1` (prime-field case `m = n = 3`), rank-4 Drinfeld module
   `φ_x = t τ^4 + (t^2 + t) τ^3 + τ^2 + t^2 τ + (t + 1)`. We verify the exact `4 × 4` Frobenius
   matrix (`main.tex:1242-1247`), its `W_1`-characteristic polynomial
   `Z^4 + (t + 1) Z^2 + (t + 1) Z` (`main.tex:1250`), the constant term `a_0 = x^3 + x^2 + 1`
   Frobenius characteristic polynomial `Z^4 + x Z^2 + x Z + x^3 + x^2 + 1` (`main.tex:1257`).
2. **General non-prime-field witness** (`m = 1 < 2 = n`): `F = 𝔽₂`, `L = 𝔽₄ = 𝔽₂[t]/(t^2 + t + 1)`,
   `γ_x = 0`, `𝔭 = x`, rank-2 Drinfeld module `φ_x = τ^2 + τ`, verifying `¬IsPrimeField`,
   `a_0 = x^2 = 𝔭^{n/m}`, and joint instantiation of all main theorems at `k = 3` with
   `BitCostModel.standard`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2302_08611

noncomputable section

section ZMod2Irreducibility

private theorem zmod2_irreducible_of_deg_two_or_three {p : (ZMod 2)[X]}
    (hmon : p.Monic) (hdeg : p.natDegree = 2 ∨ p.natDegree = 3)
    (h0 : p.eval 0 ≠ 0) (h1 : p.eval 1 ≠ 0) : Irreducible p := by
  have hp_ne : p ≠ 0 := hmon.ne_zero
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  · have ha_ne : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact hp_ne hab
    have hb_ne : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact hp_ne hab
    have hsum : a.natDegree + b.natDegree = p.natDegree := by
      rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab]
    have hdeg1_root : ∀ q : (ZMod 2)[X], q.natDegree = 1 → ∃ x : ZMod 2, q.eval x = 0 := by
      intro q hq
      have hq_eq : q = Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) := by
        ext k
        rcases k with _ | _ | k
        · simp
        · simp
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp
      have hc1 : q.coeff 1 ≠ 0 := by
        intro h
        have hlc : q.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, hq, h]
        exact Polynomial.leadingCoeff_ne_zero.mpr (fun hz => by rw [hz] at hq; simp at hq) hlc
      let r : ZMod 2 := -(q.coeff 0) * (q.coeff 1)⁻¹
      refine ⟨r, ?_⟩
      rw [hq_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r]
      rw [mul_comm (q.coeff 1), mul_assoc, inv_mul_cancel₀ hc1, mul_one, neg_add_cancel]
    by_cases ha0 : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
      have hc : a.coeff 0 ≠ 0 := fun h => ha_ne (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha0, h, map_zero])
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
    · by_cases hb0 : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
        have hc : b.coeff 0 ≠ 0 := fun h => hb_ne (by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb0, h, map_zero])
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
      · exfalso
        have hone : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
        rcases hone with ha1 | hb1
        · obtain ⟨x, hx⟩ := hdeg1_root a ha1
          have hpx : p.eval x = 0 := by rw [hab, Polynomial.eval_mul, hx, zero_mul]
          fin_cases x
          · exact h0 hpx
          · exact h1 hpx
        · obtain ⟨x, hx⟩ := hdeg1_root b hb1
          have hpx : p.eval x = 0 := by rw [hab, Polynomial.eval_mul, hx, mul_zero]
          fin_cases x
          · exact h0 hpx
          · exact h1 hpx

/-- The defining cubic `ℓ(t) = t^3 + t + 1 ∈ 𝔽₂[t]` of Section 5.5 (`main.tex:1219`). -/
def ell8 : (ZMod 2)[X] := Polynomial.X ^ 3 + Polynomial.X + 1

theorem ell8_natDegree : ell8.natDegree = 3 := by
  dsimp only [ell8]
  rw [add_assoc]
  have h1 : (Polynomial.X + 1 : (ZMod 2)[X]).natDegree <
      (Polynomial.X ^ 3 : (ZMod 2)[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by simp)
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]

theorem ell8_monic : ell8.Monic := by
  dsimp only [ell8]
  rw [add_assoc]
  have h1 : (Polynomial.X + 1 : (ZMod 2)[X]).natDegree <
      (Polynomial.X ^ 3 : (ZMod 2)[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by simp)
  exact (Polynomial.monic_X_pow 3).add_of_left (Polynomial.degree_lt_degree h1)

theorem ell8_irreducible : Irreducible ell8 := by
  refine zmod2_irreducible_of_deg_two_or_three ell8_monic (Or.inr ell8_natDegree) ?_ ?_
  · simp only [ell8, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]; decide
  · simp only [ell8, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]; decide

/-- The characteristic polynomial `𝔭(x) = x^3 + x^2 + 1 ∈ 𝔽₂[x]` of Section 5.5
(`main.tex:1221`). -/
def frakp8Poly : (ZMod 2)[X] := Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1

theorem frakp8Poly_natDegree : frakp8Poly.natDegree = 3 := by
  dsimp only [frakp8Poly]
  rw [add_assoc]
  have h1 : (Polynomial.X ^ 2 + 1 : (ZMod 2)[X]).natDegree <
      (Polynomial.X ^ 3 : (ZMod 2)[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by simp)
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]

theorem frakp8Poly_monic : frakp8Poly.Monic := by
  dsimp only [frakp8Poly]
  rw [add_assoc]
  have h1 : (Polynomial.X ^ 2 + 1 : (ZMod 2)[X]).natDegree <
      (Polynomial.X ^ 3 : (ZMod 2)[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by simp)
  exact (Polynomial.monic_X_pow 3).add_of_left (Polynomial.degree_lt_degree h1)

theorem frakp8Poly_irreducible : Irreducible frakp8Poly := by
  refine zmod2_irreducible_of_deg_two_or_three frakp8Poly_monic (Or.inr frakp8Poly_natDegree) ?_ ?_
  · simp only [frakp8Poly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]; decide
  · simp only [frakp8Poly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]; decide

/-- The irreducible quadratic `t^2 + t + 1 ∈ 𝔽₂[t]` defining `𝔽₄`. -/
def ell4 : (ZMod 2)[X] := Polynomial.X ^ 2 + Polynomial.X + 1

theorem ell4_natDegree : ell4.natDegree = 2 := by
  dsimp only [ell4]
  rw [add_assoc]
  have h1 : (Polynomial.X + 1 : (ZMod 2)[X]).natDegree <
      (Polynomial.X ^ 2 : (ZMod 2)[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by simp)
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]

theorem ell4_monic : ell4.Monic := by
  dsimp only [ell4]
  rw [add_assoc]
  have h1 : (Polynomial.X + 1 : (ZMod 2)[X]).natDegree <
      (Polynomial.X ^ 2 : (ZMod 2)[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by simp)
  exact (Polynomial.monic_X_pow 2).add_of_left (Polynomial.degree_lt_degree h1)

theorem ell4_irreducible : Irreducible ell4 := by
  refine zmod2_irreducible_of_deg_two_or_three ell4_monic (Or.inl ell4_natDegree) ?_ ?_
  · simp only [ell4, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]; decide
  · simp only [ell4, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one]; decide

end ZMod2Irreducibility

section Section55Example

/-- Concrete finite field `𝔽₈ = 𝔽₂[t]/(t^3 + t + 1)` of Section 5.5 (`main.tex:1219-1220`). -/
@[ext]
structure F8Field where
  /-- Underlying element of `AdjoinRoot ell8`. -/
  val : AdjoinRoot ell8

namespace F8Field

/-- Underlying equivalence `F8Field ≃ AdjoinRoot ell8`. -/
def equiv : F8Field ≃ AdjoinRoot ell8 where
  toFun := F8Field.val
  invFun := F8Field.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : Field F8Field :=
  let _instIrr : Fact (Irreducible ell8) := ⟨ell8_irreducible⟩
  F8Field.equiv.field

/-- Ring isomorphism `F8Field ≃+* AdjoinRoot ell8`. -/
def ringEquiv : F8Field ≃+* AdjoinRoot ell8 :=
  let _instIrr : Fact (Irreducible ell8) := ⟨ell8_irreducible⟩
  F8Field.equiv.ringEquiv

instance : Algebra (ZMod 2) F8Field :=
  (F8Field.ringEquiv.symm.toRingHom.comp (algebraMap (ZMod 2) (AdjoinRoot ell8))).toAlgebra

/-- `𝔽₂`-algebra isomorphism `F8Field ≃ₐ[ZMod 2] AdjoinRoot ell8`. -/
def algEquiv : F8Field ≃ₐ[ZMod 2] AdjoinRoot ell8 :=
  { F8Field.ringEquiv with
    commutes' := fun c => by
      change F8Field.ringEquiv
        (F8Field.ringEquiv.symm (algebraMap (ZMod 2) (AdjoinRoot ell8) c)) = _
      exact F8Field.ringEquiv.apply_symm_apply _ }

instance : FiniteDimensional (ZMod 2) F8Field :=
  Module.Finite.of_basis
    ((AdjoinRoot.powerBasisAux' ell8_monic).map F8Field.algEquiv.symm.toLinearEquiv)

theorem finrank_eq : Module.finrank (ZMod 2) F8Field = 3 := by
  let b := (AdjoinRoot.powerBasisAux' ell8_monic).map F8Field.algEquiv.symm.toLinearEquiv
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin, ell8_natDegree]

/-- The generator `t = X mod (X^3 + X + 1) ∈ F8Field`. -/
def t : F8Field := F8Field.algEquiv.symm (AdjoinRoot.root ell8)

theorem two_eq_zero : (2 : F8Field) = 0 := by
  have h : algebraMap (ZMod 2) F8Field (2 : ZMod 2) = 0 := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, map_zero]
  simpa only [map_ofNat] using h

theorem add_self (x : F8Field) : x + x = 0 := by
  have : x + x = (2 : F8Field) * x := by ring
  rw [this, two_eq_zero, zero_mul]

theorem neg_eq_self (x : F8Field) : -x = x := by
  have h := add_self x
  have h1 := congrArg (· + (-x)) h
  rw [zero_add, add_assoc, add_neg_cancel, add_zero] at h1
  exact h1.symm

theorem t_poly_zero : t ^ 3 + t + 1 = 0 := by
  apply F8Field.algEquiv.injective
  simp only [t, map_add, map_pow, map_one, map_zero, AlgEquiv.apply_symm_apply]
  have h : Polynomial.eval₂ (AdjoinRoot.of ell8) (AdjoinRoot.root ell8)
      (Polynomial.X ^ 3 + Polynomial.X + 1) = 0 := AdjoinRoot.eval₂_root ell8
  simpa only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_one] using h

theorem t_cube : t ^ 3 = t + 1 := by
  have h1 : t ^ 3 + (t + 1) = 0 := by rw [← add_assoc]; exact t_poly_zero
  have h2 := congrArg (· + (t + 1)) h1
  rw [zero_add, add_assoc, add_self, add_zero] at h2
  exact h2

theorem t_pow_four : t ^ 4 = t ^ 2 + t := by
  calc t ^ 4 = t * t ^ 3 := by ring
    _ = t * (t + 1) := by rw [t_cube]
    _ = t ^ 2 + t := by ring

theorem t_ne_zero : t ≠ 0 := by
  intro h0
  have h := t_cube
  rw [h0, zero_pow (by decide), zero_add] at h
  exact zero_ne_one h

theorem t_inv : t⁻¹ = t ^ 2 + 1 := by
  apply inv_eq_of_mul_eq_one_right
  calc t * (t ^ 2 + 1) = t ^ 3 + t := by ring
    _ = (t + 1) + t := by rw [t_cube]
    _ = (t + t) + 1 := by ring
    _ = 1 := by rw [add_self, zero_add]

theorem sq_add (x y : F8Field) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have : (x + y) ^ 2 = x ^ 2 + (x * y + x * y) + y ^ 2 := by ring
  rw [this, add_self, add_zero]

private theorem eq_of_witness {a b q r : F8Field}
    (h : a - b = q * (t ^ 3 + t + 1) + 2 * r) : a = b := by
  rw [t_poly_zero, two_eq_zero, mul_zero, zero_mul, add_zero] at h
  exact sub_eq_zero.mp h

private theorem poly_eq_of_witness {a b q r : F8Field[X]}
    (h : a - b = q * Polynomial.C (t ^ 3 + t + 1) + 2 * r) : a = b := by
  have h2 : (2 : F8Field[X]) = 0 := by
    rw [← Polynomial.C_ofNat, two_eq_zero, map_zero]
  rw [t_poly_zero, map_zero, h2, mul_zero, zero_mul, add_zero] at h
  exact sub_eq_zero.mp h

theorem frobZPow_one (x : F8Field) : frobZPow (ZMod 2) F8Field 1 x = x ^ 2 := by
  have h1 : (1 : ℤ) = ((1 : ℕ) : ℤ) := rfl
  rw [h1, frobZPow_natCast_apply, pow_one, ZMod.card]

theorem frobZPow_two (x : F8Field) : frobZPow (ZMod 2) F8Field 2 x = x ^ 4 := by
  have h2 : (2 : ℤ) = ((2 : ℕ) : ℤ) := rfl
  rw [h2, frobZPow_natCast_apply, ZMod.card]
  norm_num

theorem frobZPow_three (x : F8Field) : frobZPow (ZMod 2) F8Field 3 x = x := by
  have h3 : (3 : ℤ) = ((Module.finrank (ZMod 2) F8Field : ℕ) : ℤ) := by rw [finrank_eq]; rfl
  rw [h3, frobZPow_finrank_apply]

/-- Structure morphism `γ_x = t + 1` of Section 5.5 (`main.tex:1220`). -/
def gamma : (ZMod 2)[X] →ₐ[ZMod 2] F8Field :=
  Polynomial.aeval (t + 1)

theorem gamma_X : gamma Polynomial.X = t + 1 := by
  simp [gamma]

/-- Verification of `𝔭 = x^3 + x^2 + 1` (`main.tex:1221`). -/
theorem frakp_eq : frakp (ZMod 2) F8Field gamma = frakp8Poly := by
  have hmin : minpoly (ZMod 2) (gamma Polynomial.X) = frakp (ZMod 2) F8Field gamma :=
    (minpoly.eq_of_irreducible_of_monic (frakp_irreducible gamma)
      (by rw [← gamma_eq_aeval gamma]; exact frakp_aeval_zero gamma) (frakp_monic gamma)).symm
  rw [← hmin]
  refine (minpoly.eq_of_irreducible_of_monic frakp8Poly_irreducible ?_ frakp8Poly_monic).symm
  rw [gamma_X]
  simp only [frakp8Poly, map_add, map_pow, Polynomial.aeval_X, map_one]
  exact eq_of_witness (q := 1) (r := 2 * t ^ 2 + 2 * t + 1) (by ring)

/-- Section 5.5 is in the prime-field case (`m = n = 3`, `main.tex:1222`). -/
theorem isPrimeField : IsPrimeField (ZMod 2) F8Field gamma := by
  rw [isPrimeField_iff, frakp_eq, frakp8Poly_natDegree, finrank_eq]

private def phiCoeffs : Fin 4 → F8Field := ![t ^ 2, 1, t ^ 2 + t, t]

private theorem phiCoeffs_last : phiCoeffs ⟨4 - 1, by decide⟩ ≠ 0 := by
  simpa [phiCoeffs] using t_ne_zero

/-- Rank-4 Drinfeld module `φ_x = t τ^4 + (t^2 + t) τ^3 + τ^2 + t^2 τ + (t + 1)`
(`main.tex:1224-1225`). -/
def phi : DrinfeldModule (ZMod 2) F8Field gamma 4 :=
  DrinfeldModule.ofCoeffs gamma (r := 4) (by decide) phiCoeffs phiCoeffs_last

theorem phi_coeff_0 : phi.coeff 0 = t + 1 := phi.coeff_zero.trans gamma_X
theorem phi_coeff_1 : phi.coeff 1 = t ^ 2 := by
  simpa [phi, phiCoeffs] using
    DrinfeldModule.ofCoeffs_coeff_succ gamma (r := 4) (by decide) phiCoeffs phiCoeffs_last
      ⟨0, by decide⟩
theorem phi_coeff_2 : phi.coeff 2 = 1 := by
  simpa [phi, phiCoeffs] using
    DrinfeldModule.ofCoeffs_coeff_succ gamma (r := 4) (by decide) phiCoeffs phiCoeffs_last
      ⟨1, by decide⟩
theorem phi_coeff_3 : phi.coeff 3 = t ^ 2 + t := by
  simpa [phi, phiCoeffs] using
    DrinfeldModule.ofCoeffs_coeff_succ gamma (r := 4) (by decide) phiCoeffs phiCoeffs_last
      ⟨2, by decide⟩
theorem phi_coeff_4 : phi.coeff 4 = t := by
  simpa [phi, phiCoeffs] using
    DrinfeldModule.ofCoeffs_coeff_succ gamma (r := 4) (by decide) phiCoeffs phiCoeffs_last
      ⟨3, by decide⟩

private theorem lambda_0_eq : lambdaCoeff phi 0 = t ^ 2 := by
  rw [lambdaCoeff_eq, neg_eq_self, phi_coeff_0, phi_coeff_4, div_eq_mul_inv, t_inv]
  exact eq_of_witness (q := 1) (r := 0) (by ring)

private theorem lambda_1_eq : lambdaCoeff phi 1 = t := by
  rw [lambdaCoeff_eq, neg_eq_self, phi_coeff_1, phi_coeff_4, div_eq_mul_inv, t_inv]
  exact eq_of_witness (q := t) (r := -t) (by ring)

private theorem lambda_2_eq : lambdaCoeff phi 2 = t ^ 2 + 1 := by
  rw [lambdaCoeff_eq, neg_eq_self, phi_coeff_2, phi_coeff_4, div_eq_mul_inv, one_mul, t_inv]

private theorem lambda_3_eq : lambdaCoeff phi 3 = t + 1 := by
  rw [lambdaCoeff_eq, neg_eq_self, phi_coeff_3, phi_coeff_4, div_eq_mul_inv, t_inv]
  exact eq_of_witness (q := t + 1) (r := -t - 1) (by ring)

/-- The `4 × 4` Frobenius matrix over `W_1 ≃ 𝔽₈` from Section 5.5 (`main.tex:1242-1247`). -/
def frobMatPaper : Matrix (Fin 4) (Fin 4) F8Field :=
  !![1, t, t + 1, 1;
     t ^ 2 + 1, t ^ 2 + 1, t ^ 2 + t, 1;
     t ^ 2 + 1, t ^ 2 + t + 1, t ^ 2, t ^ 2;
     1, 0, 0, 0]

private theorem forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private theorem eval_companionMat_eq (s : ℤ) (a0 a1 a2 a3 : F8Field)
    (h0 : frobZPow (ZMod 2) F8Field s (lambdaCoeff phi 3) = a0)
    (h1 : frobZPow (ZMod 2) F8Field s (lambdaCoeff phi 2) = a1)
    (h2 : frobZPow (ZMod 2) F8Field s (lambdaCoeff phi 1) = a2)
    (h3 : frobZPow (ZMod 2) F8Field s (lambdaCoeff phi 0) +
        (frobZPow (ZMod 2) F8Field s (phi.coeff 4))⁻¹ * (t + 1) = a3) :
    (companionMat phi s).map (Polynomial.eval (t + 1)) =
      !![a0, a1, a2, a3;
         1, 0, 0, 0;
         0, 1, 0, 0;
         0, 0, 1, 0] := by
  apply Matrix.ext
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_
  · change ((companionMat phi s).map (Polynomial.eval (t + 1))) 0 0 = a0
    simpa only [Matrix.map_apply, companionMat_apply, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_zero, add_zero, Fin.val_zero, ↓reduceIte, Nat.reduceSub,
      Nat.reduceEqDiff] using h0
  · change ((companionMat phi s).map (Polynomial.eval (t + 1))) 0 1 = a1
    simpa only [Matrix.map_apply, companionMat_apply, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_zero, add_zero, Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.reduceSub,
      Nat.reduceEqDiff] using h1
  · change ((companionMat phi s).map (Polynomial.eval (t + 1))) 0 2 = a2
    simpa only [Matrix.map_apply, companionMat_apply, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_zero, add_zero, Fin.val_zero, Fin.val_two, ↓reduceIte, Nat.reduceSub,
      Nat.reduceEqDiff] using h2
  · change ((companionMat phi s).map (Polynomial.eval (t + 1))) 0 3 = a3
    have hval3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simpa only [Matrix.map_apply, companionMat_apply, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Fin.val_zero, hval3, ↓reduceIte,
      Nat.reduceSub] using h3
  · simp [companionMat_apply]
  · simp [companionMat_apply]
  · simp [companionMat_apply]
  · simp [companionMat_apply]
  · simp [companionMat_apply]
  · simp [companionMat_apply]
  · simp [companionMat_apply]
  · simp [companionMat_apply]
  · simp [companionMat_apply]
  · simp [companionMat_apply]
  · simp [companionMat_apply]
  · simp [companionMat_apply]

private def matA1 : Matrix (Fin 4) (Fin 4) F8Field :=
  !![t ^ 2 + 1, t ^ 2 + t + 1, t ^ 2, t ^ 2;
     1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0]

private def matA2 : Matrix (Fin 4) (Fin 4) F8Field :=
  !![t ^ 2 + t + 1, t + 1, t ^ 2 + t, t ^ 2 + t + 1;
     1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0]

private def matA3 : Matrix (Fin 4) (Fin 4) F8Field :=
  !![t + 1, t ^ 2 + 1, t, 0;
     1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0]

private def matA21 : Matrix (Fin 4) (Fin 4) F8Field :=
  !![t ^ 2 + 1, t ^ 2 + 1, t ^ 2 + t, 1;
     t ^ 2 + 1, t ^ 2 + t + 1, t ^ 2, t ^ 2;
     1, 0, 0, 0;
     0, 1, 0, 0]

private theorem eval_A1 :
    (companionMat phi 1).map (Polynomial.eval (t + 1)) = matA1 := by
  refine eval_companionMat_eq 1 _ _ _ _ ?_ ?_ ?_ ?_
  · rw [frobZPow_one, lambda_3_eq]
    exact eq_of_witness (q := 0) (r := t) (by ring)
  · rw [frobZPow_one, lambda_2_eq]
    exact eq_of_witness (q := t) (r := -t) (by ring)
  · rw [frobZPow_one, lambda_1_eq]
  · rw [frobZPow_one, frobZPow_one, lambda_0_eq, phi_coeff_4, ← inv_pow, t_inv]
    exact eq_of_witness (q := t ^ 2 + 2 * t + 1) (r := -t ^ 2 - t) (by ring)

private theorem eval_A2 :
    (companionMat phi 2).map (Polynomial.eval (t + 1)) = matA2 := by
  refine eval_companionMat_eq 2 _ _ _ _ ?_ ?_ ?_ ?_
  · rw [frobZPow_two, lambda_3_eq]
    exact eq_of_witness (q := t + 4) (r := 2 * t ^ 2 - t - 2) (by ring)
  · rw [frobZPow_two, lambda_2_eq]
    exact eq_of_witness (q := t ^ 5 + 3 * t ^ 3 - t ^ 2 + 3 * t - 2)
      (r := t ^ 2 - t + 1) (by ring)
  · rw [frobZPow_two, lambda_1_eq]
    exact eq_of_witness (q := t) (r := -t ^ 2 - t) (by ring)
  · rw [frobZPow_two, frobZPow_two, lambda_0_eq, phi_coeff_4, ← inv_pow, t_inv]
    exact eq_of_witness (q := t ^ 6 + 2 * t ^ 5 + 3 * t ^ 4 + t ^ 3 + t ^ 2 + 2 * t + 2)
      (r := -2 * t - 1) (by ring)

private theorem eval_A3 :
    (companionMat phi 3).map (Polynomial.eval (t + 1)) = matA3 := by
  refine eval_companionMat_eq 3 _ _ _ _ ?_ ?_ ?_ ?_
  · rw [frobZPow_three, lambda_3_eq]
  · rw [frobZPow_three, lambda_2_eq]
  · rw [frobZPow_three, lambda_1_eq]
  · rw [frobZPow_three, frobZPow_three, lambda_0_eq, phi_coeff_4, t_inv]
    exact eq_of_witness (q := 1) (r := t ^ 2) (by ring)

private theorem eval_map_mul (A B : Matrix (Fin 4) (Fin 4) F8Field[X]) :
    (A * B).map (Polynomial.eval (t + 1)) =
      A.map (Polynomial.eval (t + 1)) * B.map (Polynomial.eval (t + 1)) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply]
  change Polynomial.evalRingHom (t + 1) (∑ k, A i k * B k j) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact map_mul (Polynomial.evalRingHom (t + 1)) (A i k) (B k j)

/-- Exact verification of the Section 5.5 `4 × 4` Frobenius matrix (`main.tex:1235-1247`). -/
theorem eval_companionProd_eq_frobMatPaper :
    (companionProd phi 3).map (Polynomial.eval (t + 1)) = frobMatPaper := by
  have h1 : (companionProd phi 3).map (Polynomial.eval (t + 1)) =
      matA3 * (matA2 * matA1) := by
    rw [companionProd_succ, companionProd_succ, companionProd_succ, companionProd_zero,
      Matrix.mul_one, eval_map_mul, eval_map_mul]
    exact congrArg (· * _) eval_A3 |>.trans
      (congrArg (matA3 * ·) (congrArg₂ (· * ·) eval_A2 eval_A1))
  have h21 : matA2 * matA1 = matA21 := by
    apply Matrix.ext
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_
    · rw [Matrix.mul_apply, Fin.sum_univ_four]
      change (t ^ 2 + t + 1) * (t ^ 2 + 1) + (t + 1) * 1 + (t ^ 2 + t) * 0 +
          (t ^ 2 + t + 1) * 0 = t ^ 2 + 1
      exact eq_of_witness (q := t + 1) (r := 0) (by ring)
    · rw [Matrix.mul_apply, Fin.sum_univ_four]
      change (t ^ 2 + t + 1) * (t ^ 2 + t + 1) + (t + 1) * 0 + (t ^ 2 + t) * 1 +
          (t ^ 2 + t + 1) * 0 = t ^ 2 + 1
      exact eq_of_witness (q := t + 2) (r := t ^ 2 - 1) (by ring)
    · rw [Matrix.mul_apply, Fin.sum_univ_four]
      change (t ^ 2 + t + 1) * t ^ 2 + (t + 1) * 0 + (t ^ 2 + t) * 0 +
          (t ^ 2 + t + 1) * 1 = t ^ 2 + t
      exact eq_of_witness (q := t + 1) (r := -t) (by ring)
    · rw [Matrix.mul_apply, Fin.sum_univ_four]
      change (t ^ 2 + t + 1) * t ^ 2 + (t + 1) * 0 + (t ^ 2 + t) * 0 +
          (t ^ 2 + t + 1) * 0 = 1
      exact eq_of_witness (q := t + 1) (r := -t - 1) (by ring)
    all_goals
      rw [Matrix.mul_apply, Fin.sum_univ_four]
      simp [matA1, matA2, matA21]
  rw [h1, h21]
  apply Matrix.ext
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_
  · rw [Matrix.mul_apply, Fin.sum_univ_four]
    change (t + 1) * (t ^ 2 + 1) + (t ^ 2 + 1) * (t ^ 2 + 1) + t * 1 + 0 * 0 = 1
    exact eq_of_witness (q := t + 1) (r := t ^ 2) (by ring)
  · rw [Matrix.mul_apply, Fin.sum_univ_four]
    change (t + 1) * (t ^ 2 + 1) + (t ^ 2 + 1) * (t ^ 2 + t + 1) + t * 0 + 0 * 1 = t
    exact eq_of_witness (q := t + 2) (r := t ^ 2 - t) (by ring)
  · rw [Matrix.mul_apply, Fin.sum_univ_four]
    change (t + 1) * (t ^ 2 + t) + (t ^ 2 + 1) * t ^ 2 + t * 0 + 0 * 0 = t + 1
    exact eq_of_witness (q := t + 1) (r := t ^ 2 - t - 1) (by ring)
  · rw [Matrix.mul_apply, Fin.sum_univ_four]
    change (t + 1) * 1 + (t ^ 2 + 1) * t ^ 2 + t * 0 + 0 * 0 = 1
    exact eq_of_witness (q := t) (r := 0) (by ring)
  all_goals
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp [matA3, matA21, frobMatPaper]

private theorem det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
        A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 +
        A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 +
        A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 +
        A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hval3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Matrix.submatrix_apply, Matrix.det_fin_three, Fin.val_zero, Fin.val_one,
    Fin.val_two, hval3, pow_zero, pow_one]
  change 1 * A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
      A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) +
    (-1) * A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 +
      A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
    (-1) ^ 2 * A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 +
      A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) +
    (-1) ^ 3 * A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 +
      A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) = _
  ring

/-- Exact verification of the `W_1`-characteristic polynomial `Z^4 + (t + 1) Z^2 + (t + 1) Z`
(`main.tex:1250`). -/
theorem charpoly_frobMatPaper :
    frobMatPaper.charpoly =
      Polynomial.X ^ 4 + Polynomial.C (t + 1) * Polynomial.X ^ 2 +
        Polynomial.C (t + 1) * Polynomial.X := by
  rw [Matrix.charpoly, det_fin_four]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte]
  change (Polynomial.X - Polynomial.C 1) *
      ((Polynomial.X - Polynomial.C (t ^ 2 + 1)) * (Polynomial.X - Polynomial.C (t ^ 2)) *
        (Polynomial.X - Polynomial.C 0) -
      (Polynomial.X - Polynomial.C (t ^ 2 + 1)) * (0 - Polynomial.C (t ^ 2)) *
        (0 - Polynomial.C 0) -
      (0 - Polynomial.C (t ^ 2 + t)) * (0 - Polynomial.C (t ^ 2 + t + 1)) *
        (Polynomial.X - Polynomial.C 0) +
      (0 - Polynomial.C (t ^ 2 + t)) * (0 - Polynomial.C (t ^ 2)) * (0 - Polynomial.C 0) +
      (0 - Polynomial.C 1) * (0 - Polynomial.C (t ^ 2 + t + 1)) * (0 - Polynomial.C 0) -
      (0 - Polynomial.C 1) * (Polynomial.X - Polynomial.C (t ^ 2)) * (0 - Polynomial.C 0)) -
    (0 - Polynomial.C t) *
      ((0 - Polynomial.C (t ^ 2 + 1)) * (Polynomial.X - Polynomial.C (t ^ 2)) *
        (Polynomial.X - Polynomial.C 0) -
      (0 - Polynomial.C (t ^ 2 + 1)) * (0 - Polynomial.C (t ^ 2)) * (0 - Polynomial.C 0) -
      (0 - Polynomial.C (t ^ 2 + t)) * (0 - Polynomial.C (t ^ 2 + 1)) *
        (Polynomial.X - Polynomial.C 0) +
      (0 - Polynomial.C (t ^ 2 + t)) * (0 - Polynomial.C (t ^ 2)) * (0 - Polynomial.C 1) +
      (0 - Polynomial.C 1) * (0 - Polynomial.C (t ^ 2 + 1)) * (0 - Polynomial.C 0) -
      (0 - Polynomial.C 1) * (Polynomial.X - Polynomial.C (t ^ 2)) * (0 - Polynomial.C 1)) +
    (0 - Polynomial.C (t + 1)) *
      ((0 - Polynomial.C (t ^ 2 + 1)) * (0 - Polynomial.C (t ^ 2 + t + 1)) *
        (Polynomial.X - Polynomial.C 0) -
      (0 - Polynomial.C (t ^ 2 + 1)) * (0 - Polynomial.C (t ^ 2)) * (0 - Polynomial.C 0) -
      (Polynomial.X - Polynomial.C (t ^ 2 + 1)) * (0 - Polynomial.C (t ^ 2 + 1)) *
        (Polynomial.X - Polynomial.C 0) +
      (Polynomial.X - Polynomial.C (t ^ 2 + 1)) * (0 - Polynomial.C (t ^ 2)) *
        (0 - Polynomial.C 1) +
      (0 - Polynomial.C 1) * (0 - Polynomial.C (t ^ 2 + 1)) * (0 - Polynomial.C 0) -
      (0 - Polynomial.C 1) * (0 - Polynomial.C (t ^ 2 + t + 1)) * (0 - Polynomial.C 1)) -
    (0 - Polynomial.C 1) *
      ((0 - Polynomial.C (t ^ 2 + 1)) * (0 - Polynomial.C (t ^ 2 + t + 1)) *
        (0 - Polynomial.C 0) -
      (0 - Polynomial.C (t ^ 2 + 1)) * (Polynomial.X - Polynomial.C (t ^ 2)) *
        (0 - Polynomial.C 0) -
      (Polynomial.X - Polynomial.C (t ^ 2 + 1)) * (0 - Polynomial.C (t ^ 2 + 1)) *
        (0 - Polynomial.C 0) +
      (Polynomial.X - Polynomial.C (t ^ 2 + 1)) * (Polynomial.X - Polynomial.C (t ^ 2)) *
        (0 - Polynomial.C 1) +
      (0 - Polynomial.C (t ^ 2 + t)) * (0 - Polynomial.C (t ^ 2 + 1)) * (0 - Polynomial.C 0) -
      (0 - Polynomial.C (t ^ 2 + t)) * (0 - Polynomial.C (t ^ 2 + t + 1)) *
        (0 - Polynomial.C 1)) = _
  refine poly_eq_of_witness
    (q := (-4 : F8Field[X]) * Polynomial.X ^ 2 + (-2 * Polynomial.C t) * Polynomial.X + 3)
    (r := (-(Polynomial.C t) ^ 2 - 1) * Polynomial.X ^ 3 + Polynomial.X ^ 2 +
      (Polynomial.C t) ^ 2 * Polynomial.X + (-2 * Polynomial.C t - 2))
    ?_
  simp only [map_zero, map_one, map_add, map_pow]
  ring

/-- Norm `N_{𝔽₈/𝔽₂}(t) = 1` (`main.tex:1251-1252`). -/
theorem norm_t : Algebra.norm (ZMod 2) t = 1 := by
  have hne : Algebra.norm (ZMod 2) t ≠ 0 := by
    intro h0
    have hmul : Algebra.norm (ZMod 2) t * Algebra.norm (ZMod 2) t⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ t_ne_zero, map_one]
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  generalize Algebra.norm (ZMod 2) t = y at hne ⊢
  fin_cases y
  · exact absurd rfl hne
  · rfl

/-- Full verification of the Section 5.5 Frobenius characteristic polynomial
`Z^4 + x Z^2 + x Z + x^3 + x^2 + 1` (`main.tex:1257`). -/
theorem drinfeldCharpoly_frob :
    drinfeldCharpoly phi (frobEnd phi) =
      Polynomial.X ^ 4 + Polynomial.C Polynomial.X * Polynomial.X ^ 2 +
        Polynomial.C Polynomial.X * Polynomial.X + Polynomial.C frakp8Poly := by
  let P := drinfeldCharpoly phi (frobEnd phi)
  let Q : (ZMod 2)[X][X] :=
    Polynomial.X ^ 4 + Polynomial.C Polynomial.X * Polynomial.X ^ 2 +
      Polynomial.C Polynomial.X * Polynomial.X + Polynomial.C frakp8Poly
  have hmap : P.map gamma.toRingHom = frobMatPaper.charpoly := by
    have h1 : P.map (embedAtoLPoly (ZMod 2) F8Field).toRingHom =
        (companionProd phi 3).charpoly := by
      dsimp only [P]
      rw [drinfeldCharpoly_eq_crysCharpolyA, map_crysCharpolyA, ← finrank_eq,
        charpoly_companionProd_finrank]
    have h2 := congrArg (Polynomial.mapRingHom (Polynomial.evalRingHom (t + 1))) h1
    have hcomp : (Polynomial.evalRingHom (t + 1)).comp
        (embedAtoLPoly (ZMod 2) F8Field).toRingHom = gamma.toRingHom := by
      apply Polynomial.ringHom_ext
      · intro c; simp [embedAtoLPoly_C, gamma]
      · simp [embedAtoLPoly_X, gamma]
    rw [Polynomial.coe_mapRingHom, Polynomial.map_map, hcomp] at h2
    rw [h2, Matrix.charpoly, Matrix.charpoly, ← eval_companionProd_eq_frobMatPaper]
    change (Polynomial.mapRingHom (Polynomial.evalRingHom (t + 1)))
        (companionProd phi 3).charmatrix.det =
      ((companionProd phi 3).map (Polynomial.eval (t + 1))).charmatrix.det
    rw [RingHom.map_det]
    congr 1
    apply Matrix.ext
    intro i j
    by_cases hij : i = j <;> simp [hij]
  rw [charpoly_frobMatPaper] at hmap
  have hP_deg : P.natDegree = 4 := drinfeldCharpoly_natDegree phi (frobEnd phi)
  have hP_mon : P.Monic := drinfeldCharpoly_monic phi (frobEnd phi)
  have hcoeff_eq : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → (Q.coeff i).natDegree < 3 →
      gamma (Q.coeff i) = (frobMatPaper.charpoly).coeff i → P.coeff i = Q.coeff i := by
    intro i hi1 hi3 hQdeg hQg
    have hPg : gamma (P.coeff i) = gamma (Q.coeff i) := by
      rw [hQg, charpoly_frobMatPaper, ← hmap, Polynomial.coeff_map]; rfl
    have hker : P.coeff i - Q.coeff i ∈ RingHom.ker gamma.toRingHom := by
      rw [RingHom.mem_ker, map_sub]; exact sub_eq_zero.mpr hPg
    rw [ker_gamma_eq_span_frakp, frakp_eq, Ideal.mem_span_singleton] at hker
    obtain ⟨c, hc⟩ := hker
    have hPdeg : (P.coeff i).natDegree < 3 := by
      have hpink := natDegree_coeff_drinfeldCharpoly_le phi (frobEnd phi) i
      rw [frobEnd_val, skewNatDegree_tau_pow, finrank_eq] at hpink
      change ((drinfeldCharpoly phi (frobEnd phi)).coeff i).natDegree < 3
      omega
    have hdiff_deg : (P.coeff i - Q.coeff i).natDegree < 3 :=
      lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hPdeg hQdeg)
    have hc0 : c = 0 := by
      by_contra hne
      have hdeg := congrArg Polynomial.natDegree hc
      rw [frakp8Poly_monic.natDegree_mul' hne, frakp8Poly_natDegree] at hdeg
      omega
    rw [hc0, mul_zero] at hc
    exact sub_eq_zero.mp hc
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  rcases i with _ | _ | _ | _ | _ | k
  · -- `i = 0`
    have hc0 := drinfeldCharpoly_frob_coeff_zero_primeField phi isPrimeField
    rw [finrank_eq, phi_coeff_4, norm_t, frakp_eq] at hc0
    have hneg1 : (-1 : ZMod 2) = 1 := by decide
    have h1 : (-1 : ZMod 2) ^ (3 * (4 + 1) + 4) * (1 : ZMod 2)⁻¹ = 1 := by
      rw [hneg1, one_pow, inv_one, mul_one]
    rw [h1, Polynomial.C_1, one_mul] at hc0
    simpa [P, Q] using hc0
  · -- `i = 1`
    refine hcoeff_eq 1 le_rfl (by decide) ?_ ?_
    · simp [Q]
    · rw [charpoly_frobMatPaper]
      simp [Q, gamma_X, -map_add]
  · -- `i = 2`
    refine hcoeff_eq 2 (by decide) (by decide) ?_ ?_
    · simp [Q]
    · rw [charpoly_frobMatPaper]
      simp [Q, gamma_X, -map_add]
  · -- `i = 3`
    refine hcoeff_eq 3 (by decide) le_rfl ?_ ?_
    · simp [Q]
    · rw [charpoly_frobMatPaper]
      simp [Q, -map_add]
  · -- `i = 4`
    have h4 : P.coeff 4 = 1 := by rw [← hP_deg]; exact hP_mon.leadingCoeff
    simpa [Q] using h4
  · -- `i ≥ 5`
    have hP0 : P.coeff (k + 5) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hQ0 : Q.coeff (k + 5) = 0 := by
      have hQd : Q.natDegree ≤ 4 := by
        dsimp only [Q]
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
          exact le_trans (Polynomial.natDegree_mul_le) (by simp)
        · exact le_trans (Polynomial.natDegree_mul_le) (by simp)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hP0, hQ0]

/-- Joint non-vacuity witness instantiating **Theorem 3**, **Corollary 1**, **Theorem 1**
(prime-field case), and **Theorem 2** (with `BitCostModel.standard`) on the rank-4 Section 5.5
Drinfeld module `F8Field.phi`. -/
theorem main_theorems_witness :
    (drinfeldCharpoly phi (frobEnd phi)).map (iotaW gamma).toRingHom =
      charpolyW phi (frobEnd phi) ∧
    (drinfeldCharpoly phi (frobEnd phi)).map (thetaK gamma 1).toRingHom =
      mapPolyLinear (chiK gamma 1 le_rfl) (charpolyWk phi 1 (frobEnd phi)) ∧
    (frobCharpolyPrimeProg phi).eval (honestOracle gamma 4) =
      drinfeldCharpoly phi (frobEnd phi) ∧
    (endoCharpolyRecurrenceProg BitCostModel.standard.omega phi (frobEnd phi)).eval
      (honestOracle gamma 4) = drinfeldCharpoly phi (frobEnd phi) ∧
    (endoCharpolyDivisionProg phi (frobEnd phi)).eval (honestOracle gamma 4) =
      drinfeldCharpoly phi (frobEnd phi) := by
  have h1 := theorem_mainresult phi BitCostModel.standard
  have h2 := theorem_mainresult2 phi (frobEnd phi) BitCostModel.standard
  exact ⟨theorem_cpoly phi (frobEnd phi),
    corollary_corpoly phi (frobEnd phi) 1 le_rfl,
    (h1.1 isPrimeField).1,
    h2.1.1,
    h2.2.1⟩

end F8Field

end Section55Example

section NonPrimeFieldWitness

/-- Concrete finite field `𝔽₄ = 𝔽₂[t]/(t^2 + t + 1)` for a non-prime-field (`m = 1 < 2 = n`)
joint non-vacuity witness. -/
@[ext]
structure F4Field where
  /-- Underlying element of `AdjoinRoot ell4`. -/
  val : AdjoinRoot ell4

namespace F4Field

/-- Underlying equivalence `F4Field ≃ AdjoinRoot ell4`. -/
def equiv : F4Field ≃ AdjoinRoot ell4 where
  toFun := F4Field.val
  invFun := F4Field.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : Field F4Field :=
  let _instIrr : Fact (Irreducible ell4) := ⟨ell4_irreducible⟩
  F4Field.equiv.field

/-- Ring isomorphism `F4Field ≃+* AdjoinRoot ell4`. -/
def ringEquiv : F4Field ≃+* AdjoinRoot ell4 :=
  let _instIrr : Fact (Irreducible ell4) := ⟨ell4_irreducible⟩
  F4Field.equiv.ringEquiv

instance : Algebra (ZMod 2) F4Field :=
  (F4Field.ringEquiv.symm.toRingHom.comp (algebraMap (ZMod 2) (AdjoinRoot ell4))).toAlgebra

/-- `𝔽₂`-algebra isomorphism `F4Field ≃ₐ[ZMod 2] AdjoinRoot ell4`. -/
def algEquiv : F4Field ≃ₐ[ZMod 2] AdjoinRoot ell4 :=
  { F4Field.ringEquiv with
    commutes' := fun c => by
      change F4Field.ringEquiv
        (F4Field.ringEquiv.symm (algebraMap (ZMod 2) (AdjoinRoot ell4) c)) = _
      exact F4Field.ringEquiv.apply_symm_apply _ }

instance : FiniteDimensional (ZMod 2) F4Field :=
  Module.Finite.of_basis
    ((AdjoinRoot.powerBasisAux' ell4_monic).map F4Field.algEquiv.symm.toLinearEquiv)

theorem finrank_eq : Module.finrank (ZMod 2) F4Field = 2 := by
  let b := (AdjoinRoot.powerBasisAux' ell4_monic).map F4Field.algEquiv.symm.toLinearEquiv
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin, ell4_natDegree]

/-- Structure morphism `γ_x = 0` over `𝔽₄`, giving `𝔭 = x` (`m = 1 < 2 = n`). -/
def gamma : (ZMod 2)[X] →ₐ[ZMod 2] F4Field :=
  Polynomial.aeval 0

theorem frakp_eq : frakp (ZMod 2) F4Field gamma = Polynomial.X := by
  have hmin : minpoly (ZMod 2) (gamma Polynomial.X) = frakp (ZMod 2) F4Field gamma :=
    (minpoly.eq_of_irreducible_of_monic (frakp_irreducible gamma)
      (by rw [← gamma_eq_aeval gamma]; exact frakp_aeval_zero gamma) (frakp_monic gamma)).symm
  rw [← hmin]
  refine (minpoly.eq_of_irreducible_of_monic Polynomial.irreducible_X ?_ Polynomial.monic_X).symm
  simp [gamma]

/-- Non-prime-field witness: `m = deg(x) = 1 < 2 = [𝔽₄ : 𝔽₂]`. -/
theorem not_isPrimeField : ¬IsPrimeField (ZMod 2) F4Field gamma := by
  rw [isPrimeField_iff, frakp_eq, Polynomial.natDegree_X, finrank_eq]
  decide

private def phiCoeffs : Fin 2 → F4Field := ![1, 1]

private theorem phiCoeffs_last : phiCoeffs ⟨2 - 1, by decide⟩ ≠ 0 := by
  simp [phiCoeffs]

/-- Concrete rank-2 Drinfeld module `φ_x = τ^2 + τ` over `(𝔽₄, γ_x = 0)`. -/
def phi : DrinfeldModule (ZMod 2) F4Field gamma 2 :=
  DrinfeldModule.ofCoeffs gamma (r := 2) (by decide) phiCoeffs phiCoeffs_last

theorem phi_coeff_2 : phi.coeff 2 = 1 := by
  simpa [phi, phiCoeffs] using
    DrinfeldModule.ofCoeffs_coeff_succ gamma (r := 2) (by decide) phiCoeffs phiCoeffs_last
      ⟨1, by decide⟩

/-- Non-prime-field Garai–Papikian constant-term witness: `a_0 = 𝔭^{n/m} = x^2`. -/
theorem frob_coeff_zero :
    (drinfeldCharpoly phi (frobEnd phi)).coeff 0 = Polynomial.X ^ 2 := by
  have hc0 := drinfeldCharpoly_frob_coeff_zero phi
  rw [finrank_eq, frakp_eq, Polynomial.natDegree_X, phi_coeff_2, map_one] at hc0
  have hneg1 : (-1 : ZMod 2) = 1 := by decide
  have h1 : (-1 : ZMod 2) ^ (2 * (2 + 1) + 2) * (1 : ZMod 2)⁻¹ = 1 := by
    rw [hneg1, one_pow, inv_one, mul_one]
  rw [h1, Polynomial.C_1, one_mul] at hc0
  exact hc0

/-- Joint non-vacuity witness for the general (`m < n`) regime: instantiates **Theorem 3**,
**Corollary 1** (at `k = 3`), **Theorem 1** (general case), and **Theorem 2** with
`BitCostModel.standard` on `(𝔽₄, γ_x = 0, φ_x = τ^2 + τ)`. -/
theorem main_theorems_witness :
    ¬IsPrimeField (ZMod 2) F4Field gamma ∧
    (drinfeldCharpoly phi (frobEnd phi)).map (iotaW gamma).toRingHom =
      charpolyW phi (frobEnd phi) ∧
    (drinfeldCharpoly phi (frobEnd phi)).map (thetaK gamma 3).toRingHom =
      mapPolyLinear (chiK gamma 3 (by decide)) (charpolyWk phi 3 (frobEnd phi)) ∧
    (frobCharpolyGeneralProg phi).eval (honestOracle gamma 2) =
      drinfeldCharpoly phi (frobEnd phi) ∧
    (endoCharpolyRecurrenceProg BitCostModel.standard.omega phi (frobEnd phi)).eval
      (honestOracle gamma 2) = drinfeldCharpoly phi (frobEnd phi) ∧
    (endoCharpolyDivisionProg phi (frobEnd phi)).eval (honestOracle gamma 2) =
      drinfeldCharpoly phi (frobEnd phi) := by
  have h1 := theorem_mainresult phi BitCostModel.standard
  have h2 := theorem_mainresult2 phi (frobEnd phi) BitCostModel.standard
  exact ⟨not_isPrimeField,
    theorem_cpoly phi (frobEnd phi),
    corollary_corpoly phi (frobEnd phi) 3 (by decide),
    h1.2.1,
    h2.1.1,
    h2.2.1⟩

end F4Field

end NonPrimeFieldWitness

end

end Papers.arxiv_2302_08611
