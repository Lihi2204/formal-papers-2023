module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slawomir Klimek, Matt McBride, Kaoru Sakai,
   "Implementations of Derivations on the Quantum Annulus", arXiv:2301.08655v1,
   https://arxiv.org/abs/2301.08655v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2301_08655.DerivationImplementation
public import Papers.arxiv_2301_08655.QuantumAnnulus

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Covariant Derivations on the Quantum Annulus

Formalizes Section 3.2 of *Implementations of Derivations on the Quantum Annulus*
(`arXiv:2301.08655`): rotation automorphisms `rotAut`, covariant commutator derivations `covDeriv`,
classification of covariant derivations (`eq_covDeriv_of_isCovariantDerivation`), and linear
growth bounds (`exists_norm_derivSeq_le`, `exists_pos_const_le_norm_derivSeq`).

## Main declarations

* `Papers.«arxiv-2301.08655».rotDiag`, `rotAut`, `isometry_rotAut`, `rotAut_mem_laurent`
* `Papers.«arxiv-2301.08655».fourierCoeff`, `fourierCoeff_rotAut`, `isConvergentSeq_fourierCoeff`
* `Papers.«arxiv-2301.08655».covDeriv`, `shiftBetaOp`, `covDeriv_apply_c00`,
  `isStarSubalgebraDerivation_covDeriv`, `rotAut_covDeriv`
* `Papers.«arxiv-2301.08655».IsCovariantDerivation`, `eq_covDeriv_of_isCovariantDerivation`
* `Papers.«arxiv-2301.08655».exists_norm_derivSeq_le`, `exists_pos_const_le_norm_derivSeq_tail`,
  `exists_pos_const_le_norm_derivSeq`

## Source correspondence

* `Implem_Der_Annulus.tex` (Section 3.2, lines 240–258):
  * `[KMR]` Proposition 3.2, `ρ_θ`, and `\label{delta_cov}` (lines 240–250):
    `rotAut`, `covDeriv`, `IsCovariantDerivation`, `eq_covDeriv_of_isCovariantDerivation`.
  * Growth bounds `\label{beta_bound}` (lines 255–258): `exists_norm_derivSeq_le`,
    `exists_pos_const_le_norm_derivSeq_tail`, `exists_pos_const_le_norm_derivSeq`.

## Formalization notes

None in this module; see `README.md#formalization-notes` for Section 3–4 items.
-/

public section

open Complex ContinuousLinearMap Filter Topology
open scoped BigOperators InnerProductSpace ComplexStarModule

namespace Papers.arxiv_2301_08655

section RotationAutomorphisms

private lemma norm_exp_I_mul (θ : ℝ) (l : ℤ) :
    ‖Complex.exp (Complex.I * (θ : ℂ) * (l : ℂ))‖ = 1 := by
  rw [show Complex.I * (θ : ℂ) * (l : ℂ) = ((θ * l : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _
/-- The diagonal unitary rotation operator `e^{iθL}` on `ℓ²(ℤ, ℂ)`. -/
noncomputable def rotDiag (θ : ℝ) : L2Z →L[ℂ] L2Z :=
  diagOp (fun l : ℤ ↦ Complex.exp (Complex.I * (θ : ℂ) * (l : ℂ)))
    ⟨1, fun l ↦ (norm_exp_I_mul θ l).le⟩
/-- Definitional formula for `rotDiag`. -/
theorem rotDiag_def (θ : ℝ) :
    ∃ hb : ∃ C : ℝ, ∀ l : ℤ, ‖Complex.exp (Complex.I * (θ : ℂ) * (l : ℂ))‖ ≤ C,
      rotDiag θ = diagOp (fun l : ℤ ↦ Complex.exp (Complex.I * (θ : ℂ) * (l : ℂ))) hb :=
  ⟨⟨1, fun l ↦ (norm_exp_I_mul θ l).le⟩, rfl⟩
/-- Coordinate evaluation `(rotDiag θ ψ) l = e^{iθl} * ψ l`. -/
@[simp] theorem rotDiag_apply (θ : ℝ) (ψ : L2Z) (l : ℤ) :
    rotDiag θ ψ l = Complex.exp (Complex.I * (θ : ℂ) * (l : ℂ)) * ψ l := by
  obtain ⟨_, h⟩ := rotDiag_def θ; rw [h, diagOp_apply]
/-- Action of `rotDiag θ` on a canonical basis vector `E_l`. -/
@[simp] theorem rotDiag_basisE (θ : ℝ) (l : ℤ) :
    rotDiag θ (basisE l) = Complex.exp (Complex.I * (θ : ℂ) * (l : ℂ)) • basisE l := by
  obtain ⟨_, h⟩ := rotDiag_def θ; rw [h, diagOp_basisE]
/-- `rotDiag 0 = 1`. -/
@[simp] theorem rotDiag_zero : rotDiag 0 = 1 := by ext ψ l; simp
/-- Group law `rotDiag (θ₁ + θ₂) = rotDiag θ₁ * rotDiag θ₂`. -/
theorem rotDiag_add (θ₁ θ₂ : ℝ) : rotDiag (θ₁ + θ₂) = rotDiag θ₁ * rotDiag θ₂ := by
  ext ψ l; simp only [rotDiag_apply, mul_apply_eq_comp, ofReal_add, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring
/-- Adjoint/star of `rotDiag θ` is `rotDiag (-θ)`. -/
@[simp] theorem rotDiag_star (θ : ℝ) : star (rotDiag θ) = rotDiag (-θ) := by
  obtain ⟨_, h⟩ := rotDiag_def θ; obtain ⟨_, hneg⟩ := rotDiag_def (-θ)
  rw [h, hneg, diagOp_star]; refine diagOp_congr fun l ↦ ?_
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [mul_assoc]
/-- `rotDiag θ * rotDiag (-θ) = 1`. -/
@[simp] theorem rotDiag_mul_neg (θ : ℝ) : rotDiag θ * rotDiag (-θ) = 1 := by
  rw [← rotDiag_add, add_neg_cancel, rotDiag_zero]
/-- `rotDiag (-θ) * rotDiag θ = 1`. -/
@[simp] theorem rotDiag_neg_mul (θ : ℝ) : rotDiag (-θ) * rotDiag θ = 1 := by
  rw [← rotDiag_add, neg_add_cancel, rotDiag_zero]
/-- Unitarity of `rotDiag θ`: `rotDiag θ * star (rotDiag θ) = 1`. -/
theorem rotDiag_mul_star (θ : ℝ) : rotDiag θ * star (rotDiag θ) = 1 := by simp
/-- Unitarity of `rotDiag θ`: `star (rotDiag θ) * rotDiag θ = 1`. -/
theorem star_mul_rotDiag (θ : ℝ) : star (rotDiag θ) * rotDiag θ = 1 := by simp
/-- Commutation relation `e^{iθL} V^n = e^{iθn} V^n e^{iθL}`. -/
theorem rotDiag_mul_shiftPow (θ : ℝ) (n : ℤ) : rotDiag θ * shiftPow n =
    Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ)) • (shiftPow n * rotDiag θ) := by
  ext ψ k; simp only [mul_apply_eq_comp, rotDiag_apply, shiftPow_apply, smul_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, Int.cast_sub, ← mul_assoc, ← Complex.exp_add]; congr 2; ring
/-- `rotDiag θ` commutes with every bounded diagonal operator `a(L)`. -/
theorem rotDiag_mul_diagOp (θ : ℝ) (a : ℤ → ℂ) (ha : ∃ C : ℝ, ∀ l : ℤ, ‖a l‖ ≤ C) :
    rotDiag θ * diagOp a ha = diagOp a ha * rotDiag θ := by
  ext ψ l; simp only [mul_apply_eq_comp, rotDiag_apply, diagOp_apply]; ring
/-- Operator norm bound `‖rotDiag θ‖ ≤ 1`. -/
theorem norm_rotDiag_le (θ : ℝ) : ‖rotDiag θ‖ ≤ 1 :=
  (rotDiag_def θ).choose_spec ▸ norm_diagOp_le _ zero_le_one fun l ↦ (norm_exp_I_mul θ l).le

private noncomputable def rotConj (θ : ℝ) (T : L2Z →L[ℂ] L2Z) : L2Z →L[ℂ] L2Z :=
  rotDiag θ * T * rotDiag (-θ)
private lemma rotConj_mem_laurent (θ : ℝ) (x : laurentAnnulusSubalg) :
    rotConj θ ((x : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) ∈
      quantumAnnulusAlg.subtype '' (laurentAnnulusSubalg : Set quantumAnnulusAlg) := by
  obtain ⟨s, hconst, _, hx_eq⟩ := laurentAnnulus_fourier_decomp x
  let f : ℤ → quantumAnnulusAlg := fun n ↦ Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ)) •
    (shiftPowAnnulus n * diagAnnulus (hconst n).isConvergentSeq)
  refine ⟨∑ n ∈ s, f n, laurentAnnulusSubalg.sum_mem fun n _ ↦
    laurentAnnulusSubalg.smul_mem (shiftPow_mul_diagAnnulus_mem_laurent n (hconst n)) _, ?_⟩
  rw [hx_eq, rotConj, Finset.mul_sum, Finset.sum_mul, map_sum]
  exact (Finset.sum_congr rfl fun n _ ↦ by
    rw [← mul_assoc (rotDiag θ), rotDiag_mul_shiftPow, smul_mul_assoc, smul_mul_assoc,
      mul_assoc (shiftPow n), rotDiag_mul_diagOp, ← mul_assoc (shiftPow n),
      mul_assoc (shiftPow n * diagOp _ _), rotDiag_mul_neg, mul_one]; simp [f]).symm
private lemma rotConj_mem_qa (θ : ℝ) (x : quantumAnnulusAlg) :
    rotConj θ (x : L2Z →L[ℂ] L2Z) ∈ quantumAnnulusAlg :=
  (dense_laurentAnnulusSubalg.closure_eq ▸ closure_minimal (fun y hy ↦ by
      obtain ⟨z, _, hz⟩ := rotConj_mem_laurent θ ⟨y, hy⟩
      exact show rotConj θ (y : L2Z →L[ℂ] L2Z) ∈ quantumAnnulusAlg from hz ▸ z.2)
    (isClosed_quantumAnnulusAlg.preimage <| by
      change Continuous fun y : quantumAnnulusAlg ↦
        rotDiag θ * (y : L2Z →L[ℂ] L2Z) * rotDiag (-θ); fun_prop)) (Set.mem_univ x)

/-- The rotation `⋆`-automorphism `ρ_θ(a) = e^{iθL} a e^{-iθL}` on `A`. -/
noncomputable def rotAut (θ : ℝ) : quantumAnnulusAlg ≃⋆ₐ[ℂ] quantumAnnulusAlg where
  toFun x := ⟨rotConj θ (x : L2Z →L[ℂ] L2Z), rotConj_mem_qa θ x⟩
  invFun x := ⟨rotConj (-θ) (x : L2Z →L[ℂ] L2Z), rotConj_mem_qa (-θ) x⟩
  left_inv _ := Subtype.ext <| by
    simp only [rotConj, neg_neg, mul_assoc, rotDiag_neg_mul, mul_one]
    rw [← mul_assoc, rotDiag_neg_mul, one_mul]
  right_inv _ := Subtype.ext <| by
    simp only [rotConj, neg_neg, mul_assoc, rotDiag_mul_neg, mul_one]
    rw [← mul_assoc, rotDiag_mul_neg, one_mul]
  map_mul' _ _ := Subtype.ext <| by
    simp only [MulMemClass.coe_mul, rotConj, mul_assoc]
    rw [← mul_assoc (rotDiag (-θ)), rotDiag_neg_mul, one_mul]
  map_add' _ _ := Subtype.ext (by simp only [AddMemClass.coe_add, rotConj, mul_add, add_mul])
  map_smul' _ _ := Subtype.ext (by simp only [SetLike.val_smul, rotConj, mul_smul_comm,
    smul_mul_assoc])
  map_star' _ := Subtype.ext (by simp only [StarMemClass.coe_star, rotConj, star_mul,
    rotDiag_star, neg_neg, mul_assoc])
/-- Underlying operator of `rotAut θ x`. -/
@[simp] theorem rotAut_coe (θ : ℝ) (x : quantumAnnulusAlg) :
    ((rotAut θ x : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) =
      rotDiag θ * (x : L2Z →L[ℂ] L2Z) * rotDiag (-θ) := by rfl
/-- Rotation invariance of diagonal elements: `ρ_θ(a(L)) = a(L)`. -/
@[simp] theorem rotAut_diagAnnulus (θ : ℝ) {a : ℤ → ℂ} (ha : IsConvergentSeq a) :
    rotAut θ (diagAnnulus ha) = diagAnnulus ha := Subtype.ext <| by
  rw [rotAut_coe, diagAnnulus_coe, rotDiag_mul_diagOp, mul_assoc, rotDiag_mul_neg, mul_one]
/-- Action of `ρ_θ` on shift powers: `ρ_θ(V^n) = e^{iθn} V^n`. -/
@[simp] theorem rotAut_shiftPow (θ : ℝ) (n : ℤ) : rotAut θ (shiftPowAnnulus n) =
    Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ)) • shiftPowAnnulus n := Subtype.ext <| by
  rw [rotAut_coe, SetLike.val_smul, shiftPowAnnulus_coe]
  simp only [rotDiag_mul_shiftPow, smul_mul_assoc, mul_assoc, rotDiag_mul_neg, mul_one]
/-- `rotAut 0` acts as the identity on `quantumAnnulusAlg`. -/
@[simp] theorem rotAut_zero (x : quantumAnnulusAlg) : rotAut 0 x = x := Subtype.ext (by simp)
/-- Group composition law `rotAut (θ₁ + θ₂) x = rotAut θ₁ (rotAut θ₂ x)`. -/
theorem rotAut_add (θ₁ θ₂ : ℝ) (x : quantumAnnulusAlg) :
    rotAut (θ₁ + θ₂) x = rotAut θ₁ (rotAut θ₂ x) := Subtype.ext <| by
  simp only [rotAut_coe, rotDiag_add, show -(θ₁ + θ₂) = -θ₂ + -θ₁ by ring, mul_assoc]
/-- The dense Laurent `⋆`-subalgebra `𝒜` is invariant under `rotAut θ`. -/
theorem rotAut_mem_laurent (θ : ℝ) {x : quantumAnnulusAlg}
    (hx : x ∈ laurentAnnulusSubalg) : rotAut θ x ∈ laurentAnnulusSubalg := by
  obtain ⟨z, hz_mem, hz⟩ := rotConj_mem_laurent θ ⟨x, hx⟩
  exact (Subtype.ext hz.symm : rotAut θ x = z) ▸ hz_mem
/-- `rotAut θ` preserves operator norms: `‖rotAut θ x‖ = ‖x‖`. -/
theorem norm_rotAut (θ : ℝ) (x : quantumAnnulusAlg) : ‖rotAut θ x‖ = ‖x‖ := by
  have hle (φ : ℝ) (y : quantumAnnulusAlg) : ‖rotAut φ y‖ ≤ ‖y‖ :=
    ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ((opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_rotDiag_le φ))) (norm_nonneg _))).trans
        (mul_le_of_le_one_right (norm_nonneg _) (norm_rotDiag_le (-φ)))
  exact le_antisymm (hle θ x) (by simpa [← rotAut_add] using hle (-θ) (rotAut θ x))
/-- Every `rotAut θ` is an isometry of `quantumAnnulusAlg`. -/
theorem isometry_rotAut (θ : ℝ) : Isometry (rotAut θ) :=
  AddMonoidHomClass.isometry_of_norm (rotAut θ) (norm_rotAut θ)

end RotationAutomorphisms

section FourierCoefficients

/-- The `n`-th Fourier coefficient `T_n(l) = ⟪E_{l + n}, T E_l⟫` of `T ∈ B(ℓ²(ℤ, ℂ))`. -/
noncomputable def fourierCoeff (T : L2Z →L[ℂ] L2Z) (n l : ℤ) : ℂ :=
  ⟪basisE (l + n), T (basisE l)⟫_ℂ
/-- Definitional formula for `fourierCoeff`. -/
theorem fourierCoeff_def (T : L2Z →L[ℂ] L2Z) (n l : ℤ) :
    fourierCoeff T n l = ⟪basisE (l + n), T (basisE l)⟫_ℂ := by rfl
/-- Evaluation formula for `fourierCoeff`. -/
@[simp] theorem fourierCoeff_apply (T : L2Z →L[ℂ] L2Z) (n l : ℤ) :
    fourierCoeff T n l = ⟪basisE (l + n), T (basisE l)⟫_ℂ := by rfl
/-- Additivity of `fourierCoeff` in the operator. -/
theorem fourierCoeff_add (T S : L2Z →L[ℂ] L2Z) (n l : ℤ) :
    fourierCoeff (T + S) n l = fourierCoeff T n l + fourierCoeff S n l := by simp [inner_add_right]
/-- Scalar homogeneity of `fourierCoeff` in the operator. -/
theorem fourierCoeff_smul (c : ℂ) (T : L2Z →L[ℂ] L2Z) (n l : ℤ) :
    fourierCoeff (c • T) n l = c * fourierCoeff T n l := by simp [inner_smul_right]
/-- Subtracting operators subtracts their Fourier coefficients. -/
theorem fourierCoeff_sub (T S : L2Z →L[ℂ] L2Z) (n l : ℤ) :
    fourierCoeff (T - S) n l = fourierCoeff T n l - fourierCoeff S n l := by simp [inner_sub_right]
/-- Uniform bound on Fourier coefficient differences: `‖T_n(l) - S_n(l)‖ ≤ ‖T - S‖`. -/
theorem norm_fourierCoeff_sub_le (T S : L2Z →L[ℂ] L2Z) (n l : ℤ) :
    ‖fourierCoeff T n l - fourierCoeff S n l‖ ≤ ‖T - S‖ := by
  rw [← fourierCoeff_sub, fourierCoeff_apply]; refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_basisE, one_mul]; exact ((T - S).le_opNorm _).trans_eq (by rw [norm_basisE, mul_one])
/-- Fourier coefficient of `V^k a(L)` is `a(l)` when `n = k` and `0` otherwise. -/
theorem fourierCoeff_shiftPow_mul_diagOp (k : ℤ) (a : ℤ → ℂ)
    (ha : ∃ C : ℝ, ∀ l : ℤ, ‖a l‖ ≤ C) (n l : ℤ) :
    fourierCoeff (shiftPow k * diagOp a ha) n l = if n = k then a l else 0 := by
  rw [fourierCoeff_apply, mul_apply_eq_comp, diagOp_basisE, map_smul, shiftPow_basisE,
    inner_smul_right, inner_basisE]
  by_cases h : n = k <;> [(subst h; simp); simp [h, show l + n ≠ l + k by omega]]
/-- Fourier coefficients of finite sums `∑ k ∈ s, V^k a_k(L)`. -/
theorem fourierCoeff_sum (s : Finset ℤ) (a : ℤ → ℤ → ℂ)
    (ha : ∀ k : ℤ, ∃ C : ℝ, ∀ l : ℤ, ‖a k l‖ ≤ C) (n l : ℤ) :
    fourierCoeff (∑ k ∈ s, shiftPow k * diagOp (a k) (ha k)) n l =
      if n ∈ s then a n l else 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | @cons k s hks ih =>
    rw [Finset.sum_cons, fourierCoeff_add, fourierCoeff_shiftPow_mul_diagOp, ih]
    by_cases hnk : n = k <;> simp [hnk, hks]
/-- On `𝒜`, `fourierCoeff` agrees with `opFourierCoeff`. -/
theorem fourierCoeff_eq_opFourierCoeff_laurent (x : laurentAnnulusSubalg) (n l : ℤ) :
    fourierCoeff ((x : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) n l =
      opFourierCoeff ((x : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) n l := by
  obtain ⟨s, _, _, hx_eq⟩ := laurentAnnulus_fourier_decomp x
  rw [hx_eq, fourierCoeff_sum, opFourierCoeff_sum]
/-- Action of `rotAut θ` on Fourier coefficients: `(ρ_θ(x))_n(l) = e^{iθn} x_n(l)`. -/
theorem fourierCoeff_rotAut (θ : ℝ) (x : quantumAnnulusAlg) (n l : ℤ) :
    fourierCoeff ((rotAut θ x : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) n l =
      Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ)) * fourierCoeff (x : L2Z →L[ℂ] L2Z) n l := by
  rw [fourierCoeff_apply, rotAut_coe, mul_apply_eq_comp, mul_apply_eq_comp, rotDiag_basisE,
    map_smul, map_smul, inner_smul_right, ← adjoint_inner_left, ← star_eq_adjoint, rotDiag_star,
    rotDiag_basisE, inner_smul_left, fourierCoeff_apply, ← Complex.exp_conj,
    show (starRingEnd ℂ) (Complex.I * ((-θ : ℝ) : ℂ) * ((l + n : ℤ) : ℂ)) =
      Complex.I * (θ : ℂ) * ((l + n : ℤ) : ℂ) by simp only [ofReal_neg, map_mul, map_neg,
        Complex.conj_I, Complex.conj_ofReal, map_intCast]; ring, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma fourierCoeff_mul_diagOp (T : L2Z →L[ℂ] L2Z) (a : ℤ → ℂ)
    (ha : ∃ C : ℝ, ∀ l : ℤ, ‖a l‖ ≤ C) (n k : ℤ) :
    fourierCoeff (T * diagOp a ha) n k = a k * fourierCoeff T n k := by
  rw [fourierCoeff_apply, mul_apply_eq_comp, diagOp_basisE, map_smul, inner_smul_right]; rfl
private lemma fourierCoeff_diagOp_mul (a : ℤ → ℂ) (ha : ∃ C : ℝ, ∀ l : ℤ, ‖a l‖ ≤ C)
    (T : L2Z →L[ℂ] L2Z) (n k : ℤ) :
    fourierCoeff (diagOp a ha * T) n k = a (k + n) * fourierCoeff T n k := by
  rw [fourierCoeff_apply, mul_apply_eq_comp, ← adjoint_inner_left, ← star_eq_adjoint,
    diagOp_star, diagOp_basisE, inner_smul_left, starRingEnd_apply, star_star]; rfl
private lemma fourierCoeff_mul_shiftPow (T : L2Z →L[ℂ] L2Z) (m n k : ℤ) :
    fourierCoeff (T * shiftPow m) n k = fourierCoeff T (n - m) (k + m) := by
  rw [fourierCoeff_apply, mul_apply_eq_comp, shiftPow_basisE, fourierCoeff_apply,
    show k + m + (n - m) = k + n by ring]
private lemma fourierCoeff_shiftPow_mul (m : ℤ) (T : L2Z →L[ℂ] L2Z) (n k : ℤ) :
    fourierCoeff (shiftPow m * T) n k = fourierCoeff T (n - m) k := by
  rw [fourierCoeff_apply, mul_apply_eq_comp, ← adjoint_inner_left, shiftPow_adjoint,
    shiftPow_basisE, fourierCoeff_apply, show k + n + -m = k + (n - m) by ring]
private lemma tendsto_of_uniform_approx {f : ℤ → ℂ} {F : Filter ℤ} [F.NeBot]
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ g : ℤ → ℂ, (∃ L : ℂ, Tendsto g F (𝓝 L)) ∧
      ∀ l : ℤ, ‖f l - g l‖ ≤ ε) : ∃ L : ℂ, Tendsto f F (𝓝 L) := by
  refine CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩)
  obtain ⟨g, ⟨L, hL⟩, hfg⟩ := happrox (ε / 4) (by linarith)
  refine ⟨f '' {l : ℤ | ‖g l - L‖ < ε / 4}, mem_map.mpr (by
    filter_upwards [(Metric.tendsto_nhds.mp hL) (ε / 4) (by linarith)] with x hx
    exact ⟨x, by simpa [dist_eq_norm] using hx, rfl⟩), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; rw [dist_eq_norm]
  have h1 : ‖g x - L‖ < ε / 4 := hx; have h2 : ‖g y - L‖ < ε / 4 := hy
  have h3 := norm_sub_le_norm_sub_add_norm_sub L (g y) (f y)
  rw [norm_sub_rev L (g y), norm_sub_rev (g y) (f y)] at h3
  linarith [norm_sub_le_norm_sub_add_norm_sub (f x) (g x) (f y),
    norm_sub_le_norm_sub_add_norm_sub (g x) L (f y), hfg x, hfg y]

/-- Every Fourier coefficient sequence of an element `x ∈ A` belongs to `c(ℤ)`. -/
theorem isConvergentSeq_fourierCoeff (x : quantumAnnulusAlg) (n : ℤ) :
    IsConvergentSeq (fourierCoeff (x : L2Z →L[ℂ] L2Z) n) := by
  have hlim (F : Filter ℤ) [F.NeBot] (hF : ∀ y : laurentAnnulusSubalg,
      ∃ L, Tendsto (opFourierCoeff (y : L2Z →L[ℂ] L2Z) n) F (𝓝 L)) :
      ∃ L, Tendsto (fourierCoeff (x : L2Z →L[ℂ] L2Z) n) F (𝓝 L) :=
    tendsto_of_uniform_approx fun ε hε ↦ by
      obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp (dense_laurentAnnulusSubalg x) ε hε
      exact ⟨_, hF ⟨y, hy⟩, fun l ↦ (fourierCoeff_eq_opFourierCoeff_laurent ⟨y, hy⟩ n l) ▸
        (norm_fourierCoeff_sub_le (x : L2Z →L[ℂ] L2Z) y n l).trans
          (by simpa [dist_eq_norm] using hd.le)⟩
  have hc (y : laurentAnnulusSubalg) := (isConvergentSeq_def _).mp
    ((laurentAnnulus_fourier_decomp y).choose_spec.choose n).isConvergentSeq
  exact (isConvergentSeq_def _).mpr ⟨hlim _ fun y ↦ (hc y).1, hlim _ fun y ↦ (hc y).2⟩

private lemma eq_shiftPow_mul_diagOp_of_fourierCoeff (T : L2Z →L[ℂ] L2Z) (k : ℤ)
    (ha : ∃ C : ℝ, ∀ l : ℤ, ‖fourierCoeff T k l‖ ≤ C)
    (hvanish : ∀ m : ℤ, m ≠ k → fourierCoeff T m = 0) :
    T = shiftPow k * diagOp (fourierCoeff T k) ha := by
  refine ext_basisE fun l ↦ hilbertBasisL2Z.repr.injective ?_; ext j
  have h1 := fourierCoeff_shiftPow_mul_diagOp k (fourierCoeff T k) ha (j - l) l
  simp only [hilbertBasisL2Z.repr_apply_apply, hilbertBasisL2Z_apply, fourierCoeff_apply,
    add_sub_cancel] at h1 ⊢
  rw [h1]; split_ifs with h
  · rw [← h, add_sub_cancel]
  · simpa [fourierCoeff_apply, add_sub_cancel] using congrFun (hvanish (j - l) h) l

end FourierCoefficients

section CovariantDerivation

/-- If `{β(l + 1) - β(l)} ∈ c(ℤ)`, then `{β(l + n) - β(l)} ∈ c(ℤ)` for every `n : ℤ`. -/
theorem isConvergentSeq_derivDiff {β : ℤ → ℂ}
    (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l)) (n : ℤ) :
    IsConvergentSeq (fun l ↦ β (l + n) - β l) := by
  induction n using Int.induction_on with
  | zero => simpa using isConvergentSeq_const 0
  | succ k ih => convert (hβ.shift k).add ih using 1; ext l; ring_nf
  | pred k ih => convert ih.sub (hβ.shift (-(k : ℤ) - 1)) using 1; ext l; ring_nf

/-- For `a ∈ c₀₀⁺⁺(ℤ)` and `{β(l + 1) - β(l)} ∈ c(ℤ)`, the commutator coefficient
`l ↦ β(l + n) a(l) - a(l + 1) β(l)` belongs to `c(ℤ)`. -/
theorem isConvergentSeq_covDerivCoeff {β : ℤ → ℂ}
    (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l)) (n : ℤ) {a : ℤ → ℂ}
    (ha : IsEventuallyConst a) :
    IsConvergentSeq (fun l ↦ β (l + n) * a l - a (l + 1) * β l) := by
  obtain ⟨l₀, cp, cn, hp, hn⟩ := (isEventuallyConst_def a).mp ha
  obtain ⟨⟨Lp, hLp⟩, ⟨Ln, hLn⟩⟩ := (isConvergentSeq_def _).mp (isConvergentSeq_derivDiff hβ n)
  exact (isConvergentSeq_def _).mpr ⟨⟨cp * Lp, (tendsto_const_nhds.mul hLp).congr'
    (by filter_upwards [eventually_ge_atTop (l₀ : ℤ)] with l hl
        rw [hp l hl, hp (l + 1) (by omega)]; ring)⟩, ⟨cn * Ln, (tendsto_const_nhds.mul hLn).congr'
    (by filter_upwards [eventually_le_atBot (-((l₀ : ℤ) + 1))] with l hl
        rw [hn l (by omega), hn (l + 1) (by omega)]; ring)⟩⟩

private noncomputable def covDerivTerm (β : ℤ → ℂ)
    (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l)) (n : ℤ) {a : ℤ → ℂ}
    (ha : IsEventuallyConst a) : quantumAnnulusAlg :=
  shiftPowAnnulus (n + 1) * diagAnnulus (isConvergentSeq_covDerivCoeff hβ n ha)
private noncomputable def covDerivFun (β : ℤ → ℂ)
    (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l)) (x : laurentAnnulusSubalg) :
    quantumAnnulusAlg :=
  ∑ n ∈ (laurentAnnulus_fourier_decomp x).choose,
    covDerivTerm β hβ n ((laurentAnnulus_fourier_decomp x).choose_spec.choose n)
private lemma laurent_coeff_const (x : laurentAnnulusSubalg) (n : ℤ) :
    IsEventuallyConst (opFourierCoeff (x : L2Z →L[ℂ] L2Z) n) :=
  (laurentAnnulus_fourier_decomp x).choose_spec.choose n
private lemma qa_coe_zero : ((0 : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) = 0 := rfl
private lemma qa_coe_add (x y : quantumAnnulusAlg) :
    ((x + y : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) = (x : L2Z →L[ℂ] L2Z) + (y : L2Z →L[ℂ] L2Z) := rfl
private lemma qa_coe_sub (x y : quantumAnnulusAlg) :
    ((x - y : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) = (x : L2Z →L[ℂ] L2Z) - (y : L2Z →L[ℂ] L2Z) := rfl
private lemma qa_coe_mul (x y : quantumAnnulusAlg) :
    ((x * y : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) = (x : L2Z →L[ℂ] L2Z) * (y : L2Z →L[ℂ] L2Z) := rfl
private lemma qa_coe_smul (c : ℂ) (x : quantumAnnulusAlg) :
    ((c • x : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) = c • (x : L2Z →L[ℂ] L2Z) := rfl
private lemma qa_coe_sum (s : Finset ℤ) (f : ℤ → quantumAnnulusAlg) :
    ((∑ n ∈ s, f n : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) = ∑ n ∈ s, (f n : L2Z →L[ℂ] L2Z) :=
  map_sum quantumAnnulusAlg.subtype f s
private lemma covDerivFun_eq_sum (β : ℤ → ℂ) (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l))
    (x : laurentAnnulusSubalg) (s : Finset ℤ)
    (hs : ∀ n : ℤ, n ∉ s → opFourierCoeff (x : L2Z →L[ℂ] L2Z) n = 0)
    (hconst : ∀ n : ℤ, IsEventuallyConst (opFourierCoeff (x : L2Z →L[ℂ] L2Z) n)) :
    covDerivFun β hβ x = ∑ n ∈ s, covDerivTerm β hβ n (hconst n) :=
  (Finset.sum_subset Finset.subset_union_left fun n _ hns₀ ↦ Subtype.ext <| by
    ext ψ l; simp [covDerivTerm, (laurentAnnulus_fourier_decomp x).choose_spec.choose_spec.1 n
      hns₀]).trans (Finset.sum_subset Finset.subset_union_right fun n _ hns ↦ Subtype.ext <| by
      ext ψ l; simp [covDerivTerm, hs n hns]).symm

/-- The covariant commutator derivation `δ_β : 𝒜 →ₗ[ℂ] A`, defined on finite Laurent sums
`∑ V^n a_n(L)` by `∑ V^{n+1} (β(L + n) a_n(L) - a_n(L + 1) β(L))`. -/
noncomputable def covDeriv (β : ℤ → ℂ) (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l)) :
    laurentAnnulusSubalg →ₗ[ℂ] quantumAnnulusAlg where
  toFun := covDerivFun β hβ
  map_add' x y := by
    obtain ⟨sx, hcx, hsx, _⟩ := laurentAnnulus_fourier_decomp x
    obtain ⟨sy, hcy, hsy, _⟩ := laurentAnnulus_fourier_decomp y
    have hadd (n l : ℤ) : opFourierCoeff ((x + y : laurentAnnulusSubalg) : L2Z →L[ℂ] L2Z) n l =
        opFourierCoeff (x : L2Z →L[ℂ] L2Z) n l + opFourierCoeff (y : L2Z →L[ℂ] L2Z) n l := by
      simp only [← fourierCoeff_eq_opFourierCoeff_laurent]; exact fourierCoeff_add _ _ n l
    rw [covDerivFun_eq_sum β hβ (x + y) (sx ∪ sy) (fun n hn ↦ funext fun l ↦ by
        rw [hadd, hsx n (mt (Finset.mem_union_left _) hn), hsy n (mt (Finset.mem_union_right _) hn),
          Pi.zero_apply, add_zero]) (laurent_coeff_const _),
      covDerivFun_eq_sum β hβ x (sx ∪ sy) (fun n hn ↦ hsx n (mt (Finset.mem_union_left _) hn)) hcx,
      covDerivFun_eq_sum β hβ y (sx ∪ sy) (fun n hn ↦ hsy n (mt (Finset.mem_union_right _) hn)) hcy,
      ← Finset.sum_add_distrib]
    refine Subtype.ext <| (qa_coe_sum _ _).trans <| (Finset.sum_congr rfl fun n _ ↦ ?_).trans
      (qa_coe_sum _ _).symm
    rw [qa_coe_add]; ext ψ k; simp only [covDerivTerm, qa_coe_mul, shiftPowAnnulus_coe,
      diagAnnulus_coe, add_apply, mul_apply_eq_comp, shiftPow_apply, diagOp_apply, lp.coeFn_add,
      Pi.add_apply, hadd n]; ring
  map_smul' c x := by
    obtain ⟨sx, hcx, hsx, _⟩ := laurentAnnulus_fourier_decomp x
    have hsm (n l : ℤ) : opFourierCoeff ((c • x : laurentAnnulusSubalg) : L2Z →L[ℂ] L2Z) n l =
        c * opFourierCoeff (x : L2Z →L[ℂ] L2Z) n l := by
      simp only [← fourierCoeff_eq_opFourierCoeff_laurent]; exact fourierCoeff_smul c _ n l
    rw [covDerivFun_eq_sum β hβ (c • x) sx (fun n hn ↦ funext fun l ↦ by
        rw [hsm, hsx n hn, Pi.zero_apply, mul_zero]) (laurent_coeff_const _),
      covDerivFun_eq_sum β hβ x sx hsx hcx, RingHom.id_apply, Finset.smul_sum]
    refine Subtype.ext <| (qa_coe_sum _ _).trans <| (Finset.sum_congr rfl fun n _ ↦ ?_).trans
      (qa_coe_sum _ _).symm
    rw [qa_coe_smul]; ext ψ k; simp only [covDerivTerm, qa_coe_mul, shiftPowAnnulus_coe,
      diagAnnulus_coe, smul_apply, mul_apply_eq_comp, shiftPow_apply, diagOp_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, hsm n]; ring

/-- Fourier-sum representation of `covDeriv β hβ x` independent of the supporting finset `s`. -/
theorem covDeriv_eq_sum (β : ℤ → ℂ) (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l))
    (x : laurentAnnulusSubalg) (s : Finset ℤ)
    (hs : ∀ n : ℤ, n ∉ s → opFourierCoeff (x : L2Z →L[ℂ] L2Z) n = 0)
    (hconst : ∀ n : ℤ, IsEventuallyConst (opFourierCoeff (x : L2Z →L[ℂ] L2Z) n)) :
    covDeriv β hβ x = ∑ n ∈ s, shiftPowAnnulus (n + 1) *
      diagAnnulus (isConvergentSeq_covDerivCoeff hβ n (hconst n)) :=
  covDerivFun_eq_sum β hβ x s hs hconst

/-- Action of `covDeriv β hβ` on a monomial `V^n a(L)` with `a ∈ c₀₀⁺⁺(ℤ)`. -/
@[simp] theorem covDeriv_shiftPow_mul_diagAnnulus (β : ℤ → ℂ)
    (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l)) (n : ℤ) {a : ℤ → ℂ}
    (ha : IsEventuallyConst a) :
    covDeriv β hβ ⟨shiftPowAnnulus n * diagAnnulus ha.isConvergentSeq,
      shiftPow_mul_diagAnnulus_mem_laurent n ha⟩ =
      shiftPowAnnulus (n + 1) * diagAnnulus (isConvergentSeq_covDerivCoeff hβ n ha) := by
  rw [covDeriv_eq_sum β hβ _ {n} (fun m hm ↦ funext fun l ↦ by
      rw [Finset.mem_singleton] at hm; simp [hm]) (laurent_coeff_const _),
    Finset.sum_singleton]
  refine Subtype.ext ?_; simp only [qa_coe_mul, shiftPowAnnulus_coe, diagAnnulus_coe]
  exact congrArg (shiftPow (n + 1) * ·) (diagOp_congr fun l ↦ by simp)

private lemma memℓp_of_isEventuallyZero {f : ℤ → ℂ} (hf : IsEventuallyZero f) : Memℓp f 2 := by
  obtain ⟨l₀, hl₀⟩ := (isEventuallyZero_def f).mp hf
  let v : L2Z := ∑ k ∈ Finset.Icc (-(l₀ : ℤ)) (l₀ : ℤ), lp.single 2 k (f k)
  rw [show f = fun l ↦ v l by
    ext l; simp only [v, lp.coeFn_sum, Finset.sum_apply, lp.single_apply, Pi.single_apply]
    by_cases hl : l ∈ Finset.Icc (-(l₀ : ℤ)) (l₀ : ℤ)
    · rw [Finset.sum_eq_single l (fun k _ hkl ↦ by simp [hkl.symm]) (fun h ↦ (h hl).elim)]; simp
    · rw [hl₀ l (by rw [Finset.mem_Icc] at hl; rw [le_abs]; omega), Finset.sum_eq_zero]
      intro k hk; simp [show l ≠ k by rintro rfl; exact hl hk]]
  exact lp.memℓp v
private lemma shift_isEventuallyZero_of_c00 (β : ℤ → ℂ) (ψ : c00Submodule) :
    IsEventuallyZero (fun k ↦ β (k - 1) * (ψ : L2Z) (k - 1)) := by
  obtain ⟨l₀, hl₀⟩ := (isEventuallyZero_def _).mp ((mem_c00Submodule_iff _).mp ψ.2)
  exact (isEventuallyZero_def _).mpr ⟨l₀ + 1, fun k hk ↦ by
    rw [hl₀ (k - 1) (by rw [le_abs] at hk ⊢; omega), mul_zero]⟩

/-- The densely defined operator `V β(L)` restricted to `c₀₀(ℤ) ⊆ ℓ²(ℤ, ℂ)`. -/
noncomputable def shiftBetaOp (β : ℤ → ℂ) : c00Submodule →ₗ[ℂ] L2Z where
  toFun ψ := ⟨fun k ↦ β (k - 1) * (ψ : L2Z) (k - 1),
    memℓp_of_isEventuallyZero (shift_isEventuallyZero_of_c00 β ψ)⟩
  map_add' _ _ := by ext k; simp only [Submodule.coe_add, lp.coeFn_add, Pi.add_apply]; ring
  map_smul' _ _ := by
    ext k; simp only [SetLike.val_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
/-- Coordinate evaluation of `shiftBetaOp β`. -/
@[simp] theorem shiftBetaOp_apply (β : ℤ → ℂ) (ψ : c00Submodule) (k : ℤ) :
    shiftBetaOp β ψ k = β (k - 1) * (ψ : L2Z) (k - 1) := by rfl
/-- `shiftBetaOp β` maps `c₀₀(ℤ)` into `c₀₀(ℤ)`. -/
theorem shiftBetaOp_mem_c00Submodule (β : ℤ → ℂ) (ψ : c00Submodule) :
    shiftBetaOp β ψ ∈ c00Submodule :=
  (mem_c00Submodule_iff _).mpr (shift_isEventuallyZero_of_c00 β ψ)
/-- Action of `shiftBetaOp β` on a basis vector `E_l`. -/
@[simp] theorem shiftBetaOp_basisE (β : ℤ → ℂ) (l : ℤ) :
    shiftBetaOp β ⟨basisE l, basisE_mem_c00Submodule l⟩ = β l • basisE (l + 1) := by
  ext k; simp only [shiftBetaOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisE_apply]
  by_cases h : l + 1 = k <;> [(subst h; simp); simp [h, show l ≠ k - 1 by omega]]

/-- Commutator formula `δ_β(x) ψ = V β(L) (x ψ) - x (V β(L) ψ)` on `c₀₀(ℤ)`. -/
theorem covDeriv_apply_c00 (β : ℤ → ℂ) (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l))
    (x : laurentAnnulusSubalg) (ψ : c00Submodule) :
    ((covDeriv β hβ x : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) (ψ : L2Z) =
      shiftBetaOp β ⟨((x : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) (ψ : L2Z),
        laurentAnnulus_mem_c00Submodule x ψ.2⟩ -
        ((x : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) (shiftBetaOp β ψ) := by
  obtain ⟨s, hconst, hs, hx_eq⟩ := laurentAnnulus_fourier_decomp x
  rw [covDeriv_eq_sum β hβ x s hs hconst]
  let S := ∑ n ∈ s, shiftPowAnnulus (n + 1) *
    diagAnnulus (isConvergentSeq_covDerivCoeff hβ n (hconst n))
  have hop : quantumAnnulusAlg.subtype S = ∑ n ∈ s, shiftPow (n + 1) *
      diagOp _ (isConvergentSeq_covDerivCoeff hβ n (hconst n)).bounded :=
    (map_sum _ _ _).trans <| Finset.sum_congr rfl fun n _ ↦ by
      change ((shiftPowAnnulus (n + 1) * diagAnnulus _ : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) = _
      rw [qa_coe_mul, shiftPowAnnulus_coe, diagAnnulus_coe]
  ext k; change (quantumAnnulusAlg.subtype S (ψ : L2Z)) k =
    β (k - 1) * ((x : L2Z →L[ℂ] L2Z) (ψ : L2Z) (k - 1)) -
      ((x : L2Z →L[ℂ] L2Z) (shiftBetaOp β ψ)) k
  rw [hop, sum_apply, lp.coeFn_sum, Finset.sum_apply,
    congrArg (fun T : L2Z →L[ℂ] L2Z ↦ T (ψ : L2Z) (k - 1)) hx_eq,
    congrArg (fun T : L2Z →L[ℂ] L2Z ↦ T (shiftBetaOp β ψ) k) hx_eq, sum_apply, sum_apply,
    lp.coeFn_sum, lp.coeFn_sum, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [mul_apply_eq_comp, shiftPow_apply, diagOp_apply, shiftBetaOp_apply]
  rw [show k - (n + 1) + n = k - 1 by ring, show k - (n + 1) + 1 = k - n by ring,
    show k - 1 - n = k - (n + 1) by ring, show k - n - 1 = k - (n + 1) by ring]; ring

/-- `covDeriv β hβ` is a `ℂ`-linear derivation `𝒜 → A`. -/
theorem isStarSubalgebraDerivation_covDeriv (β : ℤ → ℂ)
    (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l)) :
    IsStarSubalgebraDerivation laurentAnnulusSubalg (covDeriv β hβ) := by
  rw [isStarSubalgebraDerivation_def]; intro x y; apply Subtype.ext; refine ext_basisE fun l ↦ ?_
  have hxy := covDeriv_apply_c00 β hβ (x * y) ⟨basisE l, basisE_mem_c00Submodule l⟩
  have hx := covDeriv_apply_c00 β hβ x ⟨((y : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) (basisE l),
    laurentAnnulus_mem_c00Submodule y (basisE_mem_c00Submodule l)⟩
  have hy := covDeriv_apply_c00 β hβ y ⟨basisE l, basisE_mem_c00Submodule l⟩
  simp only [AddMemClass.coe_add, MulMemClass.coe_mul, add_apply, mul_apply_eq_comp] at hxy hx hy ⊢
  rw [hxy, hx, hy, map_sub]; abel

/-- Rotation covariance of `covDeriv β hβ`: `ρ_θ(δ_β(x)) = e^{iθ} δ_β(ρ_θ(x))`. -/
theorem rotAut_covDeriv (β : ℤ → ℂ) (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l))
    (θ : ℝ) (x : laurentAnnulusSubalg) :
    rotAut θ (covDeriv β hβ x) = Complex.exp (Complex.I * (θ : ℂ)) •
      covDeriv β hβ ⟨rotAut θ (x : quantumAnnulusAlg), rotAut_mem_laurent θ x.2⟩ := by
  let rx : laurentAnnulusSubalg := ⟨rotAut θ (x : quantumAnnulusAlg), rotAut_mem_laurent θ x.2⟩
  have hrc (n l : ℤ) : opFourierCoeff (rx : L2Z →L[ℂ] L2Z) n l =
      Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ)) * opFourierCoeff (x : L2Z →L[ℂ] L2Z) n l := by
    simp only [← fourierCoeff_eq_opFourierCoeff_laurent]; exact fourierCoeff_rotAut θ _ n l
  obtain ⟨s, hconst, hs, _⟩ := laurentAnnulus_fourier_decomp x
  rw [covDeriv_eq_sum β hβ x s hs hconst, covDeriv_eq_sum β hβ rx s (fun n hn ↦ funext fun l ↦ by
      rw [hrc n l, hs n hn, Pi.zero_apply, mul_zero]) (laurent_coeff_const rx), map_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ Subtype.ext <| by
    rw [map_mul, rotAut_shiftPow, rotAut_diagAnnulus, smul_mul_assoc, qa_coe_smul, qa_coe_smul]
    ext ψ l; simp only [qa_coe_mul, shiftPowAnnulus_coe, diagAnnulus_coe, smul_apply,
      mul_apply_eq_comp, shiftPow_apply, diagOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      hrc n]
    rw [show Complex.exp (Complex.I * (θ : ℂ) * ((n + 1 : ℤ) : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ) * (n : ℂ)) from
        (congrArg Complex.exp (by push_cast; ring)).trans (Complex.exp_add _ _)]; ring

end CovariantDerivation

section CovariantCharacterization

/-- A `ℂ`-linear derivation `δ : 𝒜 → A` is **covariant** with respect to `ρ_θ` if
`ρ_θ(δ(x)) = e^{iθ} δ(ρ_θ(x))` for all `θ : ℝ` and `x ∈ 𝒜`. -/
def IsCovariantDerivation (δ : laurentAnnulusSubalg →ₗ[ℂ] quantumAnnulusAlg) : Prop :=
  IsStarSubalgebraDerivation laurentAnnulusSubalg δ ∧
    ∀ (θ : ℝ) (x : laurentAnnulusSubalg), rotAut θ (δ x) =
      Complex.exp (Complex.I * (θ : ℂ)) •
        δ ⟨rotAut θ (x : quantumAnnulusAlg), rotAut_mem_laurent θ x.2⟩
/-- Definitional characterization of `IsCovariantDerivation`. -/
theorem isCovariantDerivation_def (δ : laurentAnnulusSubalg →ₗ[ℂ] quantumAnnulusAlg) :
    IsCovariantDerivation δ ↔
      IsStarSubalgebraDerivation laurentAnnulusSubalg δ ∧
        ∀ (θ : ℝ) (x : laurentAnnulusSubalg), rotAut θ (δ x) =
          Complex.exp (Complex.I * (θ : ℂ)) •
            δ ⟨rotAut θ (x : quantumAnnulusAlg), rotAut_mem_laurent θ x.2⟩ := by rfl
/-- Every covariant commutator derivation `covDeriv β hβ` satisfies `IsCovariantDerivation`. -/
theorem isCovariantDerivation_covDeriv (β : ℤ → ℂ)
    (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l)) :
    IsCovariantDerivation (covDeriv β hβ) :=
  ⟨isStarSubalgebraDerivation_covDeriv β hβ, rotAut_covDeriv β hβ⟩

private lemma isDeriv_mul_coe {δ : laurentAnnulusSubalg →ₗ[ℂ] quantumAnnulusAlg}
    (hδ : IsStarSubalgebraDerivation laurentAnnulusSubalg δ) (a b : laurentAnnulusSubalg) :
    (δ (a * b) : L2Z →L[ℂ] L2Z) = (δ a : L2Z →L[ℂ] L2Z) * (b : L2Z →L[ℂ] L2Z) +
      (a : L2Z →L[ℂ] L2Z) * (δ b : L2Z →L[ℂ] L2Z) := by
  simpa [qa_coe_add, qa_coe_mul] using congrArg (fun T : quantumAnnulusAlg ↦ (T : L2Z →L[ℂ] L2Z))
    ((isStarSubalgebraDerivation_def laurentAnnulusSubalg δ).mp hδ a b)
private noncomputable def shiftPowLaurent (n : ℤ) : laurentAnnulusSubalg := ⟨shiftPowAnnulus n, by
  simpa [show diagAnnulus (isEventuallyConst_const (1 : ℂ)).isConvergentSeq = 1 from
    Subtype.ext (by ext ψ l; simp)] using
    shiftPow_mul_diagAnnulus_mem_laurent n (isEventuallyConst_const 1)⟩
private lemma shiftPowLaurent_coe (n : ℤ) :
    (shiftPowLaurent n : quantumAnnulusAlg) = shiftPowAnnulus n := rfl
private lemma shiftPowLaurent_add (m n : ℤ) :
    shiftPowLaurent (m + n) = shiftPowLaurent m * shiftPowLaurent n :=
  Subtype.ext (by simp [shiftPowLaurent_coe])
private noncomputable def diagLaurent {a : ℤ → ℂ} (ha : IsEventuallyConst a) :
    laurentAnnulusSubalg := ⟨diagAnnulus ha.isConvergentSeq, by
  simpa [shiftPowAnnulus_zero, one_mul] using shiftPow_mul_diagAnnulus_mem_laurent 0 ha⟩
private lemma diagLaurent_coe {a : ℤ → ℂ} (ha : IsEventuallyConst a) :
    (diagLaurent ha : quantumAnnulusAlg) = diagAnnulus ha.isConvergentSeq := rfl
private lemma delta_eq_shift_mul_diag_of_rot
    {δ : laurentAnnulusSubalg →ₗ[ℂ] quantumAnnulusAlg} (hδ : IsCovariantDerivation δ)
    (x : laurentAnnulusSubalg) (k : ℤ)
    (hx : ∀ θ : ℝ, (⟨rotAut θ (x : quantumAnnulusAlg), rotAut_mem_laurent θ x.2⟩ :
      laurentAnnulusSubalg) = Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) • x) :
    (δ x : L2Z →L[ℂ] L2Z) = shiftPow (k + 1) *
      diagOp (fourierCoeff (δ x : L2Z →L[ℂ] L2Z) (k + 1))
        (isConvergentSeq_fourierCoeff (δ x) (k + 1)).bounded := by
  refine eq_shiftPow_mul_diagOp_of_fourierCoeff _ (k + 1) _ fun m hm ↦ funext fun l ↦ ?_
  let θ : ℝ := Real.pi / ((m - (k + 1) : ℤ) : ℝ)
  have hfc := congrArg (fun T : quantumAnnulusAlg ↦ fourierCoeff (T : L2Z →L[ℂ] L2Z) m l) <|
    (((isCovariantDerivation_def δ).mp hδ).2 θ x).trans (congrArg
      (Complex.exp (Complex.I * (θ : ℂ)) • ·) ((congrArg δ (hx θ)).trans (δ.map_smul _ x)))
  rw [fourierCoeff_rotAut, qa_coe_smul, fourierCoeff_smul, qa_coe_smul, fourierCoeff_smul] at hfc
  have hθ : (θ : ℂ) * ((m - (k + 1) : ℤ) : ℂ) = Real.pi := by
    simp only [θ, Complex.ofReal_div, Complex.ofReal_intCast]
    exact div_mul_cancel₀ _ (by exact_mod_cast sub_ne_zero.mpr hm)
  have hpi : Complex.I * (θ : ℂ) * (m : ℂ) =
      Complex.I * (θ : ℂ) * ((k + 1 : ℤ) : ℂ) + Real.pi * Complex.I := by
    rw [show Complex.I * (θ : ℂ) * (m : ℂ) = Complex.I * (θ : ℂ) * ((k + 1 : ℤ) : ℂ) +
      Complex.I * ((θ : ℂ) * ((m - (k + 1) : ℤ) : ℂ)) by push_cast; ring, hθ]; ring
  generalize fourierCoeff (δ x : L2Z →L[ℂ] L2Z) m l = c at hfc ⊢
  rw [hpi, Complex.exp_add, Complex.exp_pi_mul_I] at hfc
  have he : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ) * ((k + 1 : ℤ) : ℂ)) :=
    (Complex.exp_add _ _).symm.trans (congrArg Complex.exp (by push_cast; ring))
  rw [← mul_assoc, he, mul_assoc] at hfc
  exact (mul_eq_zero.mp ((show (2 : ℂ) * c = c - (-1) * c by ring).trans (sub_eq_zero.mpr
    (mul_left_cancel₀ (Complex.exp_ne_zero _) hfc).symm))).resolve_left (by norm_num)
private lemma delta_diag_eq_shift_mul_diag {δ : laurentAnnulusSubalg →ₗ[ℂ] quantumAnnulusAlg}
    (hδ : IsCovariantDerivation δ) {a : ℤ → ℂ} (ha : IsEventuallyConst a) :
    (δ (diagLaurent ha) : L2Z →L[ℂ] L2Z) = shiftPow 1 *
      diagOp (fourierCoeff (δ (diagLaurent ha) : L2Z →L[ℂ] L2Z) 1)
        (isConvergentSeq_fourierCoeff (δ (diagLaurent ha)) 1).bounded := by
  simpa using delta_eq_shift_mul_diag_of_rot hδ (diagLaurent ha) 0 fun θ ↦ Subtype.ext <| by
    dsimp only; rw [SetLike.val_smul, diagLaurent_coe, rotAut_diagAnnulus]; simp
private def antiderivSeq (η : ℤ → ℂ) : ℤ → ℂ
  | Int.ofNat n => ∑ k ∈ Finset.range n, η (k : ℤ)
  | Int.negSucc n => -∑ k ∈ Finset.range (n + 1), η (-(k + 1 : ℤ))
private lemma antiderivSeq_diff (η : ℤ → ℂ) (l : ℤ) :
    antiderivSeq η (l + 1) - antiderivSeq η l = η l := by
  rcases l with n | (_ | m)
  · change antiderivSeq η (Int.ofNat (n + 1)) - antiderivSeq η (Int.ofNat n) = η (n : ℤ)
    simp only [antiderivSeq, Finset.sum_range_succ]; ring
  · change antiderivSeq η (Int.ofNat 0) - antiderivSeq η (Int.negSucc 0) = η (Int.negSucc 0)
    simp [antiderivSeq]
  · rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m by omega]
    simp only [antiderivSeq, Finset.sum_range_succ]; push_cast
    rw [show -((m : ℤ) + 1 + 1) = Int.negSucc (m + 1) by omega]; ring
private def eSeq (l k : ℤ) : ℂ := if k = l then 1 else 0
private def chiPos (l : ℤ) : ℂ := if 0 ≤ l then 1 else 0
private def chiNeg (l : ℤ) : ℂ := if l < 0 then 1 else 0
private lemma isEventuallyZero_eSeq (l : ℤ) : IsEventuallyZero (eSeq l) :=
  (isEventuallyZero_def _).mpr ⟨l.natAbs + 1, fun k hk ↦ by
    simp [eSeq, show k ≠ l by rw [le_abs] at hk; omega]⟩
private lemma isEventuallyConst_chiPos : IsEventuallyConst chiPos :=
  (isEventuallyConst_def _).mpr ⟨1, 1, 0, fun l hl ↦ by simp [chiPos, show 0 ≤ l by omega],
    fun l hl ↦ by simp [chiPos, show ¬ 0 ≤ l by omega]⟩
private lemma isEventuallyConst_chiNeg : IsEventuallyConst chiNeg :=
  (isEventuallyConst_def _).mpr ⟨1, 0, 1, fun l hl ↦ by simp [chiNeg, show ¬ l < 0 by omega],
    fun l hl ↦ by simp [chiNeg, show l < 0 by omega]⟩
private lemma deriv_one_eq_zero {δ : laurentAnnulusSubalg →ₗ[ℂ] quantumAnnulusAlg}
    (hδ : IsStarSubalgebraDerivation laurentAnnulusSubalg δ) : δ 1 = 0 := by
  have h := (isStarSubalgebraDerivation_def laurentAnnulusSubalg δ).mp hδ 1 1
  simp only [mul_one, OneMemClass.coe_one, one_mul] at h; exact left_eq_add.mp h
private lemma isDeriv_mul_zero_right {δ : laurentAnnulusSubalg →ₗ[ℂ] quantumAnnulusAlg}
    (hδ : IsStarSubalgebraDerivation laurentAnnulusSubalg δ) (a b : laurentAnnulusSubalg)
    (hb : δ b = 0) :
    (δ (a * b) : L2Z →L[ℂ] L2Z) = (δ a : L2Z →L[ℂ] L2Z) * (b : L2Z →L[ℂ] L2Z) :=
  (isDeriv_mul_coe hδ a b).trans (by rw [hb, qa_coe_zero, mul_zero, add_zero])
private lemma isDeriv_mul_zero_left {δ : laurentAnnulusSubalg →ₗ[ℂ] quantumAnnulusAlg}
    (hδ : IsStarSubalgebraDerivation laurentAnnulusSubalg δ) (a b : laurentAnnulusSubalg)
    (ha : δ a = 0) :
    (δ (a * b) : L2Z →L[ℂ] L2Z) = (a : L2Z →L[ℂ] L2Z) * (δ b : L2Z →L[ℂ] L2Z) :=
  (isDeriv_mul_coe hδ a b).trans (by rw [ha, qa_coe_zero, zero_mul, zero_add])
private lemma deriv_shiftPow_neg_one {δ : laurentAnnulusSubalg →ₗ[ℂ] quantumAnnulusAlg}
    (hδ : IsStarSubalgebraDerivation laurentAnnulusSubalg δ)
    (hV : δ (shiftPowLaurent 1) = 0) : δ (shiftPowLaurent (-1)) = 0 := by
  have h := (isStarSubalgebraDerivation_def _ _).mp hδ (shiftPowLaurent (-1)) (shiftPowLaurent 1)
  rw [← shiftPowLaurent_add, neg_add_cancel, show shiftPowLaurent 0 = 1 from
    Subtype.ext shiftPowAnnulus_zero, deriv_one_eq_zero hδ, hV, mul_zero, add_zero,
    shiftPowLaurent_coe] at h
  have hc := congrArg (fun T : quantumAnnulusAlg ↦ (T : L2Z →L[ℂ] L2Z) * shiftPow (-1)) h.symm
  simp only [qa_coe_mul, shiftPowAnnulus_coe, qa_coe_zero, zero_mul, mul_assoc, ← shiftPow_add,
    add_neg_cancel, shiftPow_zero, mul_one] at hc; exact Subtype.ext hc
private lemma deriv_shiftPow_eq_zero {δ : laurentAnnulusSubalg →ₗ[ℂ] quantumAnnulusAlg}
    (hδ : IsStarSubalgebraDerivation laurentAnnulusSubalg δ)
    (hV : δ (shiftPowLaurent 1) = 0) (n : ℤ) : δ (shiftPowLaurent n) = 0 := by
  have hpow (u : ℤ) (hu : δ (shiftPowLaurent u) = 0) (k : ℕ) :
      δ (shiftPowLaurent ((k : ℤ) * u)) = 0 := by
    induction k with
    | zero => simpa [show shiftPowLaurent 0 = 1 from Subtype.ext shiftPowAnnulus_zero] using
        deriv_one_eq_zero hδ
    | succ m ih =>
      rw [show ((m + 1 : ℕ) : ℤ) * u = (m : ℤ) * u + u by push_cast; ring, shiftPowLaurent_add,
        (isStarSubalgebraDerivation_def _ _).mp hδ _ _]
      exact (congrArg₂ (· * _ + _ * ·) ih hu).trans (by rw [zero_mul, mul_zero, add_zero])
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa using hpow 1 hV k
  · rw [show -(k : ℤ) = (k : ℤ) * (-1) by ring]; exact hpow (-1) (deriv_shiftPow_neg_one hδ hV) k
private lemma sub_covDeriv_isCovariant {δ : laurentAnnulusSubalg →ₗ[ℂ] quantumAnnulusAlg}
    (hδ : IsCovariantDerivation δ) (β : ℤ → ℂ)
    (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l)) :
    IsCovariantDerivation (δ - covDeriv β hβ) := by
  refine (isCovariantDerivation_def _).mpr ⟨(isStarSubalgebraDerivation_def _ _).mpr fun a b ↦ ?_,
    fun θ x ↦ ?_⟩
  · have ha := (isStarSubalgebraDerivation_def _ _).mp ((isCovariantDerivation_def δ).mp hδ).1 a b
    have hb := (isStarSubalgebraDerivation_def _ _).mp
      (isStarSubalgebraDerivation_covDeriv β hβ) a b
    simp only [LinearMap.sub_apply, ha, hb]; noncomm_ring
  · rw [LinearMap.sub_apply, map_sub]
    exact (congrArg₂ (· - ·) (((isCovariantDerivation_def δ).mp hδ).2 θ x)
      (rotAut_covDeriv β hβ θ x)).trans (smul_sub _ _ _).symm
private noncomputable def eElem (l : ℤ) : laurentAnnulusSubalg :=
  diagLaurent (isEventuallyZero_eSeq l).isEventuallyConst
private lemma eElem_coe (l : ℤ) : ((eElem l : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) =
    diagOp (eSeq l) (isEventuallyZero_eSeq l).isEventuallyConst.isConvergentSeq.bounded := by
  rw [eElem, diagLaurent_coe, diagAnnulus_coe]
private lemma eElem_fourier_prod {δ' : laurentAnnulusSubalg →ₗ[ℂ] quantumAnnulusAlg}
    (hδ' : IsCovariantDerivation δ') (l m k : ℤ) :
    eSeq m k * fourierCoeff (δ' (eElem l) : L2Z →L[ℂ] L2Z) 1 k +
        eSeq l (k + 1) * fourierCoeff (δ' (eElem m) : L2Z →L[ℂ] L2Z) 1 k =
      if l = m then fourierCoeff (δ' (eElem l) : L2Z →L[ℂ] L2Z) 1 k else 0 := by
  have hmul_e : eElem l * eElem m = if l = m then eElem l else 0 := Subtype.ext <| Subtype.ext <| by
    ext ψ j; by_cases hlm : l = m
    · subst hlm; simp only [↓reduceIte, MulMemClass.coe_mul, eElem_coe, mul_apply_eq_comp,
        diagOp_apply, eSeq]; by_cases hj : j = l <;> simp [hj]
    · simp only [hlm, ↓reduceIte, ZeroMemClass.coe_zero, MulMemClass.coe_mul, eElem_coe,
        mul_apply_eq_comp, diagOp_apply, zero_apply, eSeq]; by_cases hj : j = l <;> simp [hj, hlm]
  have hL := (congrArg (fun T ↦ fourierCoeff ((δ' (eElem l) : L2Z →L[ℂ] L2Z) * T) 1 k)
    (eElem_coe m)).trans (fourierCoeff_mul_diagOp _ _ _ 1 k)
  have hR := (congrArg (fun T ↦ fourierCoeff (T * (δ' (eElem m) : L2Z →L[ℂ] L2Z)) 1 k)
    (eElem_coe l)).trans (fourierCoeff_diagOp_mul _ _ _ 1 k)
  have heq := (congrArg₂ (· + ·) hL hR).symm.trans ((fourierCoeff_add _ _ 1 k).symm.trans
    (congrArg (fun T : L2Z →L[ℂ] L2Z ↦ fourierCoeff T 1 k)
      (isDeriv_mul_coe ((isCovariantDerivation_def δ').mp hδ').1 (eElem l) (eElem m))).symm)
  rw [heq, hmul_e]; split_ifs with hlm
  · rfl
  · rw [map_zero, qa_coe_zero, fourierCoeff_apply, zero_apply, inner_zero_right]
private lemma eElem_fourier_shift {δ' : laurentAnnulusSubalg →ₗ[ℂ] quantumAnnulusAlg}
    (hδ' : IsCovariantDerivation δ') (hV' : δ' (shiftPowLaurent 1) = 0) (l k : ℤ) :
    fourierCoeff (δ' (eElem l) : L2Z →L[ℂ] L2Z) 1 (k + 1) =
      fourierCoeff (δ' (eElem (l - 1)) : L2Z →L[ℂ] L2Z) 1 k := by
  have hshift_e : eElem l * shiftPowLaurent 1 = shiftPowLaurent 1 * eElem (l - 1) :=
    Subtype.ext <| Subtype.ext <| by
      ext ψ j; simp only [MulMemClass.coe_mul, eElem_coe, shiftPowLaurent_coe, shiftPowAnnulus_coe,
        mul_apply_eq_comp, diagOp_apply, shiftPow_apply, eSeq]
      by_cases h1 : j = l <;> by_cases h2 : j - 1 = l - 1 <;> simp [h1, h2]; omega
  have hder := ((isCovariantDerivation_def δ').mp hδ').1
  have h1 := congrArg (fun T : L2Z →L[ℂ] L2Z ↦ fourierCoeff T 2 k)
    (isDeriv_mul_zero_right hder (eElem l) (shiftPowLaurent 1) hV')
  have h2 := congrArg (fun T : L2Z →L[ℂ] L2Z ↦ fourierCoeff T 2 k)
    (isDeriv_mul_zero_left hder (shiftPowLaurent 1) (eElem (l - 1)) hV')
  have hL := (congrArg (fun S ↦ fourierCoeff ((δ' (eElem l) : L2Z →L[ℂ] L2Z) * S) 2 k)
    (shiftPowAnnulus_coe 1)).trans (fourierCoeff_mul_shiftPow _ 1 2 k)
  have hR := (congrArg (fun S ↦ fourierCoeff (S * (δ' (eElem (l - 1)) : L2Z →L[ℂ] L2Z)) 2 k)
    (shiftPowAnnulus_coe 1)).trans (fourierCoeff_shiftPow_mul 1 _ 2 k)
  have hc := congrArg (fun y : laurentAnnulusSubalg ↦ fourierCoeff (δ' y : L2Z →L[ℂ] L2Z) 2 k)
    hshift_e
  rw [show (2 : ℤ) - 1 = 1 by norm_num] at hL hR
  exact hL.symm.trans (h1.symm.trans (hc.trans (h2.trans hR)))
private lemma delta_eElem_formula {δ' : laurentAnnulusSubalg →ₗ[ℂ] quantumAnnulusAlg}
    (hδ' : IsCovariantDerivation δ') (hV' : δ' (shiftPowLaurent 1) = 0) :
    ∃ C₁ : ℂ, ∀ l k : ℤ, fourierCoeff (δ' (eElem l) : L2Z →L[ℂ] L2Z) 1 k =
      if k = l then C₁ else if k = l - 1 then -C₁ else 0 := by
  let C₁ : ℂ := fourierCoeff (δ' (eElem 0) : L2Z →L[ℂ] L2Z) 1 0
  have hd_diag (l : ℤ) : fourierCoeff (δ' (eElem l) : L2Z →L[ℂ] L2Z) 1 l = C₁ := by
    induction l using Int.induction_on with
    | zero => rfl
    | succ m ih =>
      exact (eElem_fourier_shift hδ' hV' ((m : ℤ) + 1) m).trans
        ((congrArg (fun i ↦ fourierCoeff (δ' (eElem i) : L2Z →L[ℂ] L2Z) 1 m) (by ring)).trans ih)
    | pred m ih =>
      exact (eElem_fourier_shift hδ' hV' (-(m : ℤ)) (-(m : ℤ) - 1)).symm.trans
        ((congrArg (fourierCoeff _ 1) (by ring)).trans ih)
  refine ⟨C₁, fun l k ↦ ?_⟩; by_cases h1 : k = l
  · simp only [h1, ↓reduceIte]; exact hd_diag l
  · by_cases h2 : k = l - 1
    · subst h2; simp only [show l - 1 ≠ l by omega, ↓reduceIte]
      have h := eElem_fourier_prod hδ' l (l - 1) (l - 1)
      simp only [eSeq, ↓reduceIte, sub_add_cancel, one_mul, show l ≠ l - 1 by omega] at h
      exact (eq_neg_of_add_eq_zero_left h).trans (congrArg (-·) (hd_diag (l - 1)))
    · simp only [h1, h2, ↓reduceIte]; have h := eElem_fourier_prod hδ' l l k
      simp only [eSeq, h1, ↓reduceIte, show k + 1 ≠ l by omega, zero_mul, add_zero] at h
      exact h.symm
private lemma delta_chiP_comm {δ'' : laurentAnnulusSubalg →ₗ[ℂ] quantumAnnulusAlg}
    (hδ'' : IsStarSubalgebraDerivation laurentAnnulusSubalg δ'')
    (hV : ∀ n : ℤ, δ'' (shiftPowLaurent n) = 0) (he : ∀ l : ℤ, δ'' (eElem l) = 0) :
    (δ'' (diagLaurent isEventuallyConst_chiPos) : L2Z →L[ℂ] L2Z) * shiftPow 1 =
      shiftPow 1 * (δ'' (diagLaurent isEventuallyConst_chiPos) : L2Z →L[ℂ] L2Z) := by
  have hchiP : diagLaurent isEventuallyConst_chiPos * shiftPowLaurent 1 =
      shiftPowLaurent 1 * diagLaurent isEventuallyConst_chiPos +
        shiftPowLaurent 1 * eElem (-1) := Subtype.ext <| Subtype.ext <| by
    rw [AddMemClass.coe_add, qa_coe_add]; ext ψ k
    simp only [MulMemClass.coe_mul, diagLaurent_coe, diagAnnulus_coe, shiftPowLaurent_coe,
      shiftPowAnnulus_coe, eElem_coe, add_apply, lp.coeFn_add, Pi.add_apply, mul_apply_eq_comp,
      shiftPow_apply, diagOp_apply, chiPos, eSeq]
    split_ifs with h1 h2 h3 <;> first | (exfalso; omega) | ring
  have h3 := ((isStarSubalgebraDerivation_def _ _).mp hδ'' (shiftPowLaurent 1) (eElem (-1))).trans
    ((congrArg₂ (· * _ + _ * ·) (hV 1) (he (-1))).trans (by rw [zero_mul, mul_zero, add_zero]))
  have h1 := (isDeriv_mul_zero_right hδ'' _ (shiftPowLaurent 1) (hV 1)).symm.trans <|
    congrArg (fun T : quantumAnnulusAlg ↦ (T : L2Z →L[ℂ] L2Z)) <| (congrArg δ'' hchiP).trans <|
      (map_add δ'' _ _).trans ((congrArg (_ + ·) h3).trans (add_zero _))
  have h2 := isDeriv_mul_zero_left hδ'' (shiftPowLaurent 1)
    (diagLaurent isEventuallyConst_chiPos) (hV 1)
  have hs1 : ((shiftPowLaurent 1 : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) = shiftPow 1 :=
    (congrArg (fun T : quantumAnnulusAlg ↦ (T : L2Z →L[ℂ] L2Z)) (shiftPowLaurent_coe 1)).trans
      (shiftPowAnnulus_coe 1)
  rw [hs1] at h1 h2; exact h1.trans h2
private lemma delta_chiP_chiN_eq_zero {δ'' : laurentAnnulusSubalg →ₗ[ℂ] quantumAnnulusAlg}
    (hδ'' : IsCovariantDerivation δ'') (hV : ∀ n : ℤ, δ'' (shiftPowLaurent n) = 0)
    (he : ∀ l : ℤ, δ'' (eElem l) = 0) :
    δ'' (diagLaurent isEventuallyConst_chiPos) = 0 ∧
      δ'' (diagLaurent isEventuallyConst_chiNeg) = 0 := by
  let chiP := diagLaurent isEventuallyConst_chiPos
  let opP : L2Z →L[ℂ] L2Z := (δ'' chiP : L2Z →L[ℂ] L2Z)
  have hcomm := delta_chiP_comm ((isCovariantDerivation_def δ'').mp hδ'').1 hV he
  have hc_const (k : ℤ) : fourierCoeff opP 1 (k + 1) = fourierCoeff opP 1 k := by
    have h1 := fourierCoeff_mul_shiftPow opP 1 2 k; have h2 := fourierCoeff_shiftPow_mul 1 opP 2 k
    rw [show (2 : ℤ) - 1 = 1 by norm_num] at h1 h2
    exact h1.symm.trans ((congrArg (fourierCoeff · 2 k) hcomm).trans h2)
  have hc_all (k : ℤ) : fourierCoeff opP 1 k = fourierCoeff opP 1 0 := by
    induction k using Int.induction_on with
    | zero => rfl | succ m ih => exact (hc_const m).trans ih
    | pred m ih => exact (hc_const (-m - 1)).symm.trans (by ring_nf; exact ih)
  have hc_zero : fourierCoeff opP 1 0 = 0 := by
    have hchiP_coe : ((chiP : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) =
        diagOp chiPos isEventuallyConst_chiPos.isConvergentSeq.bounded := by
      dsimp only [chiP]; rw [diagLaurent_coe, diagAnnulus_coe]
    have hsq : chiP * chiP = chiP := Subtype.ext <| Subtype.ext <| by
      ext ψ k; simp only [MulMemClass.coe_mul, hchiP_coe, mul_apply_eq_comp, diagOp_apply, chiPos]
      by_cases hk : 0 ≤ k <;> simp [hk]
    have hL := (congrArg (fun T ↦ fourierCoeff (opP * T) 1 0) hchiP_coe).trans
      (fourierCoeff_mul_diagOp _ _ _ 1 0)
    have hR := (congrArg (fun T ↦ fourierCoeff (T * opP) 1 0) hchiP_coe).trans
      (fourierCoeff_diagOp_mul _ _ _ 1 0)
    have hder_sq := ((congrArg (fun x ↦ fourierCoeff (δ'' x : L2Z →L[ℂ] L2Z) 1 0) hsq).symm.trans
      (congrArg (fun T ↦ fourierCoeff T 1 0) (isDeriv_mul_coe ((isCovariantDerivation_def
        δ'').mp hδ'').1 chiP chiP))).trans (fourierCoeff_add _ _ 1 0)
    change fourierCoeff opP 1 0 =
      fourierCoeff (opP * ((chiP : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z)) 1 0 +
      fourierCoeff (((chiP : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) * opP) 1 0 at hder_sq
    rw [hL, hR] at hder_sq
    simp only [chiPos, le_refl, zero_le_one, ↓reduceIte, zero_add, one_mul] at hder_sq
    exact left_eq_add.mp hder_sq
  have hfc0 (j : ℤ) : fourierCoeff (δ'' (diagLaurent isEventuallyConst_chiPos) :
      L2Z →L[ℂ] L2Z) 1 j = 0 := (hc_all j).trans hc_zero
  have hP : δ'' chiP = 0 := Subtype.ext <| by
    rw [qa_coe_zero, delta_diag_eq_shift_mul_diag hδ'']; ext ψ k; simp only [zero_apply,
      lp.coeFn_zero, Pi.zero_apply, mul_apply_eq_comp, shiftPow_apply, diagOp_apply, hfc0, zero_mul]
  have hsum : chiP + diagLaurent isEventuallyConst_chiNeg = 1 := Subtype.ext <| Subtype.ext <| by
    ext ψ k; simp only [chiP, AddMemClass.coe_add, OneMemClass.coe_one, diagLaurent_coe,
      diagAnnulus_coe, add_apply]
    by_cases hk : 0 ≤ k <;> simp [chiPos, chiNeg, hk, show ¬ 0 ≤ k → k < 0 by omega]
  exact ⟨hP, ((zero_add _).symm.trans (congrArg (· + _) hP.symm)).trans
    ((δ''.map_add _ _).symm.trans ((congrArg δ'' hsum).trans
      (deriv_one_eq_zero ((isCovariantDerivation_def δ'').mp hδ'').1)))⟩
private lemma laurent_coe_sum (s : Finset ℤ) (f : ℤ → laurentAnnulusSubalg) :
    (((∑ n ∈ s, f n : laurentAnnulusSubalg) : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) =
      ∑ n ∈ s, ((f n : quantumAnnulusAlg) : L2Z →L[ℂ] L2Z) :=
  map_sum (quantumAnnulusAlg.subtype.comp laurentAnnulusSubalg.subtype) f s
private lemma deriv_diagLaurent_eq_zero {δ'' : laurentAnnulusSubalg →ₗ[ℂ] quantumAnnulusAlg}
    (he : ∀ l : ℤ, δ'' (eElem l) = 0) (hP : δ'' (diagLaurent isEventuallyConst_chiPos) = 0)
    (hN : δ'' (diagLaurent isEventuallyConst_chiNeg) = 0) {a : ℤ → ℂ}
    (ha : IsEventuallyConst a) : δ'' (diagLaurent ha) = 0 := by
  obtain ⟨l₀, cp, cn, hp, hn⟩ := (isEventuallyConst_def a).mp ha
  let a₀ : ℤ → ℂ := fun l ↦ a l - cp * chiPos l - cn * chiNeg l
  have hk₀ : ∀ l : ℤ, ((l₀ + 1 : ℕ) : ℤ) ≤ |l| → a₀ l = 0 := fun l hl ↦ by
    by_cases h0 : 0 ≤ l <;> [simp [a₀, chiPos, chiNeg, h0, hp l (by rw [le_abs] at hl; omega),
      show ¬ l < 0 by omega]; simp [a₀, chiPos, chiNeg, h0, hn l (by rw [le_abs] at hl; omega),
      show l < 0 by omega]]
  have ha₀_sum : diagLaurent ((isEventuallyZero_def a₀).mpr ⟨l₀ + 1, hk₀⟩).isEventuallyConst =
      ∑ l ∈ Finset.Icc (-((l₀ + 1 : ℕ) : ℤ)) ((l₀ + 1 : ℕ) : ℤ), a₀ l • eElem l :=
    Subtype.ext <| Subtype.ext <| by
      rw [laurent_coe_sum]; ext ψ k
      simp only [diagLaurent_coe, diagAnnulus_coe, SetLike.val_smul, sum_apply, lp.coeFn_sum,
        Finset.sum_apply, diagOp_apply, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        eElem_coe, eSeq]
      by_cases hk : k ∈ Finset.Icc (-((l₀ + 1 : ℕ) : ℤ)) ((l₀ + 1 : ℕ) : ℤ)
      · rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [hlk.symm]) (fun h ↦ (h hk).elim)]; simp
      · rw [hk₀ k (by rw [Finset.mem_Icc] at hk; rw [le_abs]; omega), zero_mul, Finset.sum_eq_zero]
        intro l hl; simp [show k ≠ l by rw [Finset.mem_Icc] at hk hl; omega]
  have ha_eq : diagLaurent ha =
      diagLaurent ((isEventuallyZero_def a₀).mpr ⟨l₀ + 1, hk₀⟩).isEventuallyConst +
        cp • diagLaurent isEventuallyConst_chiPos +
        cn • diagLaurent isEventuallyConst_chiNeg := Subtype.ext <| Subtype.ext <| by
    simp only [AddMemClass.coe_add, SetLike.val_smul]; ext ψ k
    simp only [diagLaurent_coe, diagAnnulus_coe, add_apply, smul_apply, diagOp_apply,
      lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a₀]; ring
  have hsum0 : δ'' (diagLaurent ((isEventuallyZero_def a₀).mpr ⟨l₀ + 1, hk₀⟩).isEventuallyConst) =
      0 := by
    rw [ha₀_sum, map_sum]; exact Finset.sum_eq_zero fun l _ ↦ by rw [map_smul, he l, smul_zero]
  simp only [ha_eq, map_add, map_smul, hsum0, hP, hN, smul_zero, add_zero]
private lemma deriv_eq_zero_of_vanish_gens {δ'' : laurentAnnulusSubalg →ₗ[ℂ] quantumAnnulusAlg}
    (hδ'' : IsStarSubalgebraDerivation laurentAnnulusSubalg δ'')
    (hV : ∀ n : ℤ, δ'' (shiftPowLaurent n) = 0) (he : ∀ l : ℤ, δ'' (eElem l) = 0)
    (hP : δ'' (diagLaurent isEventuallyConst_chiPos) = 0)
    (hN : δ'' (diagLaurent isEventuallyConst_chiNeg) = 0) : δ'' = 0 := by
  refine LinearMap.ext fun x ↦ ?_; obtain ⟨s, hconst, _, hx_eq⟩ := laurentAnnulus_fourier_decomp x
  have hx_sum : x = ∑ n ∈ s, shiftPowLaurent n * diagLaurent (hconst n) :=
    Subtype.ext <| Subtype.ext <| (laurent_coe_sum s _).symm ▸ hx_eq.trans
      (Finset.sum_congr rfl fun n _ ↦ by simp [shiftPowLaurent_coe, diagLaurent_coe])
  rw [hx_sum, map_sum, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun n _ ↦ ((isStarSubalgebraDerivation_def _ _).mp hδ''
    (shiftPowLaurent n) (diagLaurent (hconst n))).trans ((congrArg₂ (fun u v ↦ u * _ + _ * v)
      (hV n) (deriv_diagLaurent_eq_zero he hP hN (hconst n))).trans
        (by rw [zero_mul, mul_zero, add_zero]))
private lemma covDeriv_mul_diagLaurent (β : ℤ → ℂ)
    (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l)) (n : ℤ) {a : ℤ → ℂ}
    (ha : IsEventuallyConst a) :
    (covDeriv β hβ (shiftPowLaurent n * diagLaurent ha) : L2Z →L[ℂ] L2Z) =
      shiftPow (n + 1) * diagOp _ (isConvergentSeq_covDerivCoeff hβ n ha).bounded := by
  have h : shiftPowLaurent n * diagLaurent ha = ⟨shiftPowAnnulus n *
      diagAnnulus ha.isConvergentSeq, shiftPow_mul_diagAnnulus_mem_laurent n ha⟩ := rfl
  rw [h, covDeriv_shiftPow_mul_diagAnnulus β hβ n ha, qa_coe_mul, shiftPowAnnulus_coe,
    diagAnnulus_coe]
private lemma covDeriv_shiftPow1_vanish
    {δ : laurentAnnulusSubalg →ₗ[ℂ] quantumAnnulusAlg} (hδ : IsCovariantDerivation δ)
    (g : ℤ → ℂ) (hg : IsConvergentSeq (fun l ↦ g (l + 1) - g l))
    (hdiff : ∀ l, g (l + 1) - g l = fourierCoeff (δ (shiftPowLaurent 1) : L2Z →L[ℂ] L2Z) 2 l) :
    (δ - covDeriv g hg) (shiftPowLaurent 1) = 0 := Subtype.ext <| by
  have hδV : (δ (shiftPowLaurent 1) : L2Z →L[ℂ] L2Z) = shiftPow 2 *
      diagOp _ (isConvergentSeq_fourierCoeff (δ (shiftPowLaurent 1)) 2).bounded := by
    simpa using delta_eq_shift_mul_diag_of_rot hδ (shiftPowLaurent 1) 1 fun θ ↦ Subtype.ext <| by
      dsimp only; rw [SetLike.val_smul, shiftPowLaurent_coe]; exact rotAut_shiftPow θ 1
  have hV1 : shiftPowLaurent 1 = shiftPowLaurent 1 * diagLaurent (isEventuallyConst_const 1) :=
    Subtype.ext <| Subtype.ext <| by ext ψ l; simp [shiftPowLaurent_coe, diagLaurent_coe]
  have hcov := (congrArg (fun x ↦ (covDeriv g hg x : L2Z →L[ℂ] L2Z)) hV1).trans
    (covDeriv_mul_diagLaurent g hg 1 (isEventuallyConst_const 1))
  rw [show (1 + 1 : ℤ) = 2 by norm_num] at hcov
  rw [LinearMap.sub_apply, qa_coe_sub, qa_coe_zero, sub_eq_zero]
  exact hδV.trans (hcov.trans (congrArg (shiftPow 2 * ·)
    (diagOp_congr fun l ↦ by rw [← hdiff l]; ring))).symm
private lemma covDeriv_eElem_eq (β : ℤ → ℂ)
    (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l)) (l : ℤ) :
    (covDeriv β hβ (eElem l) : L2Z →L[ℂ] L2Z) = shiftPow 1 *
      diagOp (fun k ↦ β (k + 0) * eSeq l k - eSeq l (k + 1) * β k)
        (isConvergentSeq_covDerivCoeff hβ 0
          (isEventuallyZero_eSeq l).isEventuallyConst).bounded := by
  have hD : eElem l = shiftPowLaurent 0 * diagLaurent (isEventuallyZero_eSeq l).isEventuallyConst :=
    Subtype.ext (by simp [eElem, shiftPowLaurent_coe, shiftPowAnnulus_zero])
  simpa [zero_add] using (congrArg (fun x ↦ (covDeriv β hβ x : L2Z →L[ℂ] L2Z)) hD).trans
    (covDeriv_mul_diagLaurent β hβ 0 (isEventuallyZero_eSeq l).isEventuallyConst)
private lemma covDeriv_eElem_vanish
    {δ : laurentAnnulusSubalg →ₗ[ℂ] quantumAnnulusAlg} {β₀ β : ℤ → ℂ}
    (hβ₀ : IsConvergentSeq (fun l ↦ β₀ (l + 1) - β₀ l))
    (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l))
    (hδ'_cov : IsCovariantDerivation (δ - covDeriv β₀ hβ₀)) (C₁ : ℂ) (h_eq : ∀ l, β l = β₀ l + C₁)
    (hd : ∀ l k : ℤ, fourierCoeff ((δ - covDeriv β₀ hβ₀) (eElem l) : L2Z →L[ℂ] L2Z) 1 k =
      if k = l then C₁ else if k = l - 1 then -C₁ else 0) (l : ℤ) :
    (δ - covDeriv β hβ) (eElem l) = 0 := Subtype.ext <| by
  have h1 := ((qa_coe_sub (δ (eElem l)) (covDeriv β₀ hβ₀ (eElem l))).symm.trans (congrArg
    (fun T : quantumAnnulusAlg ↦ (T : L2Z →L[ℂ] L2Z)) (LinearMap.sub_apply _ _ _).symm)).trans
      (delta_diag_eq_shift_mul_diag hδ'_cov (isEventuallyZero_eSeq l).isEventuallyConst)
  have h_diag : diagOp (fun k ↦ β (k + 0) * eSeq l k - eSeq l (k + 1) * β k)
      (isConvergentSeq_covDerivCoeff hβ 0 (isEventuallyZero_eSeq l).isEventuallyConst).bounded -
      diagOp (fun k ↦ β₀ (k + 0) * eSeq l k - eSeq l (k + 1) * β₀ k)
        (isConvergentSeq_covDerivCoeff hβ₀ 0 (isEventuallyZero_eSeq l).isEventuallyConst).bounded =
      diagOp (fourierCoeff ((δ - covDeriv β₀ hβ₀) (eElem l) : L2Z →L[ℂ] L2Z) 1)
        (isConvergentSeq_fourierCoeff _ 1).bounded := by
    ext ψ k; simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply, diagOp_apply, hd l, h_eq, eSeq,
      add_zero]
    rcases eq_or_ne k l with rfl | h1 <;> [simp only [↓reduceIte, show k + 1 ≠ k by omega];
      (rcases eq_or_ne k (l - 1) with rfl | h2 <;> [simp only [h1, ↓reduceIte, sub_add_cancel];
        simp only [h1, h2, ↓reduceIte, show k + 1 ≠ l by omega]])] <;> ring
  have h_cov := ((congrArg₂ (· - ·) (covDeriv_eElem_eq β hβ l)
    (covDeriv_eElem_eq β₀ hβ₀ l)).trans (mul_sub (shiftPow 1) _ _).symm).trans
    (congrArg (shiftPow 1 * ·) h_diag)
  rw [LinearMap.sub_apply, qa_coe_sub, qa_coe_zero, sub_eq_zero]
  exact sub_left_inj.mp (h1.trans h_cov.symm)

/-- Classification of covariant derivations: every `ℂ`-linear derivation `δ : 𝒜 → A` covariant under
`rotAut` is of the form `covDeriv β hβ` for some `β : ℤ → ℂ` with `{β(l + 1) - β(l)} ∈ c(ℤ)`. -/
theorem eq_covDeriv_of_isCovariantDerivation
    {δ : laurentAnnulusSubalg →ₗ[ℂ] quantumAnnulusAlg} (hδ : IsCovariantDerivation δ) :
    ∃ (β : ℤ → ℂ) (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l)), δ = covDeriv β hβ := by
  let η : ℤ → ℂ := fourierCoeff (δ (shiftPowLaurent 1) : L2Z →L[ℂ] L2Z) 2
  let β₀ : ℤ → ℂ := antiderivSeq η
  have hβ₀ : IsConvergentSeq (fun l ↦ β₀ (l + 1) - β₀ l) :=
    (show (fun l ↦ β₀ (l + 1) - β₀ l) = η from funext (antiderivSeq_diff η)) ▸
      isConvergentSeq_fourierCoeff (δ (shiftPowLaurent 1)) 2
  have hδ'_cov := sub_covDeriv_isCovariant hδ β₀ hβ₀
  obtain ⟨C₁, hd⟩ := delta_eElem_formula hδ'_cov
    (covDeriv_shiftPow1_vanish hδ β₀ hβ₀ (antiderivSeq_diff η))
  let β : ℤ → ℂ := fun l ↦ β₀ l + C₁
  have hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l) :=
    (show (fun l ↦ β (l + 1) - β l) = fun l ↦ β₀ (l + 1) - β₀ l from
      funext fun l ↦ by dsimp [β]; ring) ▸ hβ₀
  refine ⟨β, hβ, ?_⟩
  have hδ''_cov := sub_covDeriv_isCovariant hδ β hβ
  have hδ''_V := deriv_shiftPow_eq_zero ((isCovariantDerivation_def _).mp hδ''_cov).1
    (covDeriv_shiftPow1_vanish hδ β hβ fun l ↦ by
      dsimp [β]; rw [show β₀ (l + 1) + C₁ - (β₀ l + C₁) = β₀ (l + 1) - β₀ l by ring]
      exact antiderivSeq_diff η l)
  have hδ''_e := covDeriv_eElem_vanish hβ₀ hβ hδ'_cov C₁ (fun _ ↦ rfl) hd
  obtain ⟨hP, hN⟩ := delta_chiP_chiN_eq_zero hδ''_cov hδ''_V hδ''_e
  exact sub_eq_zero.mp (deriv_eq_zero_of_vanish_gens
    ((isCovariantDerivation_def _).mp hδ''_cov).1 hδ''_V hδ''_e hP hN)

end CovariantCharacterization

section GrowthBounds

private lemma norm_nat_le_of_diff_bounded {β : ℤ → ℂ} {B : ℝ}
    (hB : ∀ k : ℤ, ‖β (k + 1) - β k‖ ≤ B) (n : ℕ) :
    ‖β (n : ℤ)‖ ≤ (max ‖β 0‖ B + 1) * ((n : ℝ) + 1) := by
  induction n with
  | zero => simpa using (le_max_left ‖β 0‖ B).trans (by linarith)
  | succ m ih =>
    have h1 := norm_add_le (β (m : ℤ)) (β ((m : ℤ) + 1) - β (m : ℤ)); rw [add_sub_cancel] at h1
    have h2 := (hB m).trans ((le_max_right ‖β 0‖ B).trans (lt_add_one _).le); push_cast; linarith

/-- Linear upper growth bound: if `{β(l + 1) - β(l)} ∈ c(ℤ)`, then `‖β l‖ ≤ c₂ * (|l| + 1)` for
some `c₂ > 0`. -/
theorem exists_norm_derivSeq_le {β : ℤ → ℂ}
    (hβ : IsConvergentSeq (fun l ↦ β (l + 1) - β l)) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ l : ℤ, ‖β l‖ ≤ c₂ * ((|l| : ℝ) + 1) := by
  obtain ⟨B, hB⟩ := hβ.bounded; let B₀ : ℝ := max B 0
  have hB₀ (k : ℤ) : ‖β (k + 1) - β k‖ ≤ B₀ := (hB k).trans (le_max_left B 0)
  refine ⟨max ‖β 0‖ B₀ + 1, by have := le_max_right B 0; positivity, fun l ↦ ?_⟩
  rcases Int.eq_nat_or_neg l with ⟨n, rfl | rfl⟩
  · simpa [abs_of_nonneg (Int.natCast_nonneg n)] using norm_nat_le_of_diff_bounded hB₀ n
  · simpa [abs_neg, abs_of_nonneg (Int.natCast_nonneg n)] using norm_nat_le_of_diff_bounded
      (β := fun k ↦ β (-k)) (fun k ↦ by
        rw [← show -(k + 1 : ℤ) + 1 = -k by ring, norm_sub_rev]; exact hB₀ (-(k + 1))) n

private lemma exists_pos_tail_le_norm {β : ℤ → ℂ} {L : ℂ} (hL : L ≠ 0)
    (htop : Tendsto (fun l ↦ β (l + 1) - β l) atTop (𝓝 L)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ l : ℤ, (N : ℤ) ≤ l → c * ((l : ℝ) + 1) ≤ ‖β l‖ := by
  have hnormL : 0 < ‖L‖ := norm_pos_iff.mpr hL
  obtain ⟨Npos, hNpos⟩ :=
    eventually_atTop.mp ((Metric.tendsto_nhds.mp htop) (‖L‖ / 2) (half_pos hnormL))
  let A : ℤ := max Npos 0; obtain ⟨K, hK⟩ := exists_nat_gt (2 * (A : ℝ) + 4 * ‖β A‖ / ‖L‖ + 1)
  refine ⟨‖L‖ / 4, by positivity, A.natAbs + K, fun l hl ↦ ?_⟩
  let n : ℕ := (l - A).toNat; have hn : (n : ℤ) = l - A := Int.toNat_of_nonneg (by omega)
  have ht := Finset.sum_range_sub (fun k : ℕ ↦ β (A + k)) n
  simp only [Nat.cast_add, Nat.cast_zero, add_zero, hn, add_sub_cancel, ← add_assoc] at ht
  have hsum : (n : ℂ) * L = (β l - β A) -
      ∑ k ∈ Finset.range n, ((β (A + k + 1) - β (A + k)) - L) := by
    simp only [← ht, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have herr : ‖∑ k ∈ Finset.range n, ((β (A + k + 1) - β (A + k)) - L)‖ ≤ (n : ℝ) * (‖L‖ / 2) :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun k _ ↦ by
      simpa [dist_eq_norm, add_assoc] using (hNpos (A + k) (by omega)).le).trans_eq <| by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have htri : (n : ℝ) * ‖L‖ ≤ ‖β l‖ + ‖β A‖ + (n : ℝ) * (‖L‖ / 2) := by
    have h1 := (congrArg norm hsum).symm ▸ norm_sub_le (β l - β A) _
    rw [norm_mul, Complex.norm_natCast] at h1; linarith [norm_sub_le (β l) (β A)]
  have h1 : 2 * (‖L‖ * (A : ℝ)) + ‖L‖ + 4 * ‖β A‖ ≤ ‖L‖ * l :=
    (show 2 * (‖L‖ * (A : ℝ)) + ‖L‖ + 4 * ‖β A‖ = ‖L‖ * (2 * (A : ℝ) + 4 * ‖β A‖ / ‖L‖ + 1) by
      field_simp [hnormL.ne']; ring).trans_le (mul_le_mul_of_nonneg_left
        (hK.le.trans (by exact_mod_cast (by omega : (K : ℤ) ≤ l))) hnormL.le)
  have h2 : (n : ℝ) * ‖L‖ = ‖L‖ * l - ‖L‖ * A := by
    rw [show (n : ℝ) = l - A by exact_mod_cast hn]; ring
  linarith [show (n : ℝ) * (‖L‖ / 2) = (n : ℝ) * ‖L‖ / 2 by ring,
    show ‖L‖ / 4 * ((l : ℝ) + 1) = (‖L‖ * l + ‖L‖) / 4 by ring]

/-- Tail linear lower growth bound: if `β(l + 1) - β(l)` converges to nonzero limits
`betaPos, betaNeg ≠ 0` at `±∞`, then `c₁ * (|l| + 1) ≤ ‖β l‖` for all sufficiently large `|l|`,
without assuming `β l ≠ 0` everywhere. -/
theorem exists_pos_const_le_norm_derivSeq_tail {β : ℤ → ℂ} {betaPos betaNeg : ℂ}
    (hpos : Tendsto (fun l ↦ β (l + 1) - β l) atTop (𝓝 betaPos))
    (hneg : Tendsto (fun l ↦ β (l + 1) - β l) atBot (𝓝 betaNeg))
    (hβpos : betaPos ≠ 0) (hβneg : betaNeg ≠ 0) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ L₀ : ℕ, ∀ l : ℤ, (L₀ : ℤ) ≤ |l| → c₁ * ((|l| : ℝ) + 1) ≤ ‖β l‖ := by
  obtain ⟨c₁, hc₁, N₁, htail₁⟩ := exists_pos_tail_le_norm hβpos hpos
  have hcomp : Tendsto (fun l : ℤ ↦ -l - 1) atTop atBot :=
    tendsto_atTop_atBot.mpr fun b ↦ ⟨-b - 1, fun l hl ↦ by omega⟩
  have hneg' : Tendsto (fun l ↦ β (-(l + 1)) - β (-l)) atTop (𝓝 (-betaNeg)) :=
    (hneg.comp hcomp).neg.congr fun l ↦ by dsimp only [Function.comp_apply]; rw [show
      (-l - 1 : ℤ) + 1 = -l by ring, show -(l + 1 : ℤ) = -l - 1 by ring]; ring
  obtain ⟨c₂, hc₂, N₂, htail₂⟩ :=
    exists_pos_tail_le_norm (β := fun l ↦ β (-l)) (neg_ne_zero.mpr hβneg) hneg'
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max N₁ N₂, fun l hl ↦ ?_⟩
  rcases le_total 0 l with hl0 | hl0
  · rw [show (|l| : ℝ) = (l : ℝ) by exact_mod_cast abs_of_nonneg hl0]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (htail₁ l (by have := abs_of_nonneg hl0; omega))
  · have h2 := htail₂ (-l) (by have := abs_of_nonpos hl0; omega); simp only [Int.cast_neg,
      neg_neg] at h2; rw [show (|l| : ℝ) = (-l : ℝ) by exact_mod_cast abs_of_nonpos hl0]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (by exact_mod_cast (by omega : (0 : ℤ) ≤ -l + 1))).trans h2

/-- Global linear lower growth bound: if `β(l + 1) - β(l)` converges to nonzero limits
`betaPos, betaNeg ≠ 0` at `±∞` and `β l ≠ 0` for all `l : ℤ`, then `c₁ * (|l| + 1) ≤ ‖β l‖`
for all `l : ℤ` and some `c₁ > 0`. -/
theorem exists_pos_const_le_norm_derivSeq {β : ℤ → ℂ} {betaPos betaNeg : ℂ}
    (hpos : Tendsto (fun l ↦ β (l + 1) - β l) atTop (𝓝 betaPos))
    (hneg : Tendsto (fun l ↦ β (l + 1) - β l) atBot (𝓝 betaNeg))
    (hβpos : betaPos ≠ 0) (hβneg : betaNeg ≠ 0) (hne : ∀ l : ℤ, β l ≠ 0) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ l : ℤ, c₁ * ((|l| : ℝ) + 1) ≤ ‖β l‖ := by
  obtain ⟨c_tail, hc_tail, L₀, htail⟩ :=
    exists_pos_const_le_norm_derivSeq_tail hpos hneg hβpos hβneg
  let box : Finset ℤ := Finset.Icc (-(L₀ : ℤ)) (L₀ : ℤ)
  have hc_box : 0 < box.inf' (Finset.nonempty_Icc.mpr (by omega)) fun l ↦ ‖β l‖ / ((|l| : ℝ) + 1) :=
    (Finset.lt_inf'_iff _).mpr fun l _ ↦ div_pos (norm_pos_iff.mpr (hne l)) (by positivity)
  refine ⟨min c_tail _, lt_min hc_tail hc_box, fun l ↦ ?_⟩
  by_cases hl : (L₀ : ℤ) ≤ |l|
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (htail l hl)
  · exact (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans <| Finset.inf'_le _ <|
      Finset.mem_Icc.mpr (by have := abs_lt.mp (not_le.mp hl); omega))

end GrowthBounds

end Papers.arxiv_2301_08655
