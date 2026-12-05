module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Fisher, Mengzhen Liu, "Minimisation of
   2-coverings of genus 2 Jacobians", arXiv:2309.06220, https://arxiv.org/abs/2309.06220, DOI:
   https://doi.org/10.1007/s00229-024-01602-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2309_06220.IsotropicNormalForms
public import Papers.arxiv_2309_06220.Models
public import Papers.arxiv_2309_06220.Valuation

import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Statement and Structural Properties of the Minimisation Algorithm

Integral and minimal models, integral coordinate changes, modular reduction, the candidate
transformation subalgorithm, and the iterative 6-step minimisation algorithm with soundness,
covariance, and column-descent completeness, proved under standard Lean axioms from Tom Fisher and
Mengzhen Liu, *Minimisation of 2-coverings of genus 2 Jacobians* (`arXiv:2309.06220`, Sections 2,
3, and 5). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2309_06220

open scoped Matrix Polynomial

/-! ### 1. Integral and Minimal Models -/

section IntegralAndMinimalModels

variable (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]

/-- A model `(lam, H)` for `y^2 = f(x)` is integral over `𝒪` if `IsModel f lam H` and
`0 ≤ valQuad 𝒪 H`. -/
def IsIntegralModel (f : Polynomial K) (lam : Kˣ) (H : QuadraticForm K (Fin 6 → K)) : Prop :=
  IsModel f lam H ∧ 0 ≤ valQuad 𝒪 H

/-- Definitional unfolding of `IsIntegralModel`. -/
theorem isIntegralModel_def (f : Polynomial K) (lam : Kˣ) (H : QuadraticForm K (Fin 6 → K)) :
    IsIntegralModel 𝒪 f lam H ↔ IsModel f lam H ∧ 0 ≤ valQuad 𝒪 H := by rfl

/-- Simplification characterization of `IsIntegralModel`. -/
@[simp] theorem isIntegralModel_iff (f : Polynomial K) (lam : Kˣ)
    (H : QuadraticForm K (Fin 6 → K)) :
    IsIntegralModel 𝒪 f lam H ↔ IsModel f lam H ∧ 0 ≤ valQuad 𝒪 H := by rfl

/-- An integral model `(lam, H)` is minimal if `valK 𝒪 lam.1` is minimal among all `K`-equivalent
integral models. -/
def IsMinimalModel (f : Polynomial K) (lam : Kˣ) (H : QuadraticForm K (Fin 6 → K)) : Prop :=
  IsIntegralModel 𝒪 f lam H ∧ ∀ (lam' : Kˣ) (H' : QuadraticForm K (Fin 6 → K)),
    KEquiv (lam, H) (lam', H') → IsIntegralModel 𝒪 f lam' H' → valK 𝒪 lam.1 ≤ valK 𝒪 lam'.1

/-- Definitional unfolding of `IsMinimalModel`. -/
theorem isMinimalModel_def (f : Polynomial K) (lam : Kˣ) (H : QuadraticForm K (Fin 6 → K)) :
    IsMinimalModel 𝒪 f lam H ↔ IsIntegralModel 𝒪 f lam H ∧
      ∀ (lam' : Kˣ) (H' : QuadraticForm K (Fin 6 → K)),
        KEquiv (lam, H) (lam', H') → IsIntegralModel 𝒪 f lam' H' →
          valK 𝒪 lam.1 ≤ valK 𝒪 lam'.1 := by rfl

/-- Simplification characterization of `IsMinimalModel`. -/
@[simp] theorem isMinimalModel_iff (f : Polynomial K) (lam : Kˣ)
    (H : QuadraticForm K (Fin 6 → K)) :
    IsMinimalModel 𝒪 f lam H ↔ IsIntegralModel 𝒪 f lam H ∧
      ∀ (lam' : Kˣ) (H' : QuadraticForm K (Fin 6 → K)),
        KEquiv (lam, H) (lam', H') → IsIntegralModel 𝒪 f lam' H' →
          valK 𝒪 lam.1 ≤ valK 𝒪 lam'.1 := by rfl

/-- Every model `(lam, H)` is `K`-equivalent via scalar scaling `(π^N, 1)` to an integral model. -/
theorem exists_kEquiv_integralModel {f : Polynomial K} {lam : Kˣ}
    {H : QuadraticForm K (Fin 6 → K)} (hm : IsModel f lam H) :
    ∃ (lam' : Kˣ) (H' : QuadraticForm K (Fin 6 → K)),
      KEquiv (lam, H) (lam', H') ∧ IsIntegralModel 𝒪 f lam' H' := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  have hpi_ne : algebraMap 𝒪 K π ≠ 0 :=
    (map_ne_zero_iff (algebraMap 𝒪 K) (IsFractionRing.injective 𝒪 K)).mpr hπ.ne_zero
  cases hv : valQuad 𝒪 H with
  | top =>
    exact ⟨lam, H, KEquiv.refl _, hm, by rw [hv]; exact le_top⟩
  | coe m =>
    let N : ℕ := (-m).toNat
    let c : Kˣ := Units.mk0 ((algebraMap 𝒪 K π) ^ N) (pow_ne_zero N hpi_ne)
    refine ⟨c * lam, c.1 • H, (kEquiv_def _ _).mpr ⟨(c, 1), by simp [modelAct_def]⟩, ?_, ?_⟩
    · have hm' : IsModel f (lam, H).1 (lam, H).2 := hm
      simpa [modelAct_def] using hm'.modelAct (c, (1 : Matrix.ProjGenLinGroup (Fin 4) K))
    · rw [valQuad_nonneg_iff]
      intro i j
      have hij : (m : WithTop ℤ) ≤ valK 𝒪 (coeffUpper H i j) := by
        rw [← hv]; exact (valQuad_ge_iff 𝒪 H _).mp le_rfl i j
      rw [coeffUpper_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, valK_mul]
      have hc : valK 𝒪 c.1 = (N : WithTop ℤ) := by
        simp [c, valK_pow, valK_algebraMap_pi 𝒪 hπ]
      rw [hc]
      cases hcij : valK 𝒪 (coeffUpper H i j) with
      | top => simp
      | coe a =>
        rw [hcij, WithTop.coe_le_coe] at hij
        rw [← WithTop.coe_natCast, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]
        dsimp [N]; omega

/-- Coefficient valuation bound `valK (f.coeff 6) ≤ valK (f.coeff i) + (6 - i) • valK lam` for any
integral model `(lam, H)`. -/
theorem valK_coeff_bound_of_isIntegralModel {f : Polynomial K} {lam : Kˣ}
    {H : QuadraticForm K (Fin 6 → K)} (hm : IsIntegralModel 𝒪 f lam H) (i : Fin 6) :
    valK 𝒪 (f.coeff 6) ≤ valK 𝒪 (f.coeff i) + (6 - (i : ℕ)) • valK 𝒪 lam.1 := by
  rcases hm with ⟨hm_mod, hH⟩
  rcases (isModel_iff f lam H).mp hm_mod with ⟨hc6, hdet⟩
  have hle := le_valK_coeff_det_lam_bG_sub_bH 𝒪 lam H hH i
  rw [← modelDetPoly_def, hdet, show (-Polynomial.C (lam.1 ^ 6 * (f.coeff 6)⁻¹) * f).coeff i =
      -(lam.1 ^ 6 * (f.coeff 6)⁻¹) * f.coeff i by
    rw [← Polynomial.C_neg, Polynomial.coeff_C_mul],
    valK_mul, valK_neg, valK_mul, valK_pow, valK_inv] at hle
  let m : ℤ := Valuation.ord ((IsDiscreteValuationRing.maximalIdeal 𝒪).valuation K) lam.1
  have hlam : valK 𝒪 lam.1 = (m : WithTop ℤ) := valK_of_ne_zero 𝒪 lam.ne_zero
  change (((i : ℤ) * m : ℤ) : WithTop ℤ) ≤ _ at hle
  have hc6_ne : valK 𝒪 (f.coeff 6) ≠ ⊤ := (valK_ne_top_iff 𝒪).mpr hc6
  cases h6 : valK 𝒪 (f.coeff 6) with
  | top => exact False.elim (hc6_ne h6)
  | coe v6 =>
    rw [hlam, h6] at hle; rw [hlam]
    cases hfi : valK 𝒪 (f.coeff i) with
    | top => simp
    | coe vi =>
      rw [hfi] at hle
      rw [← WithTop.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat,
        ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, ← WithTop.coe_add,
        WithTop.coe_le_coe] at hle
      rw [← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_add, WithTop.coe_le_coe]
      have hi6 : (i : ℕ) ≤ 6 := i.isLt.le
      have hcast : ((6 - (i : ℕ) : ℕ) : ℤ) = 6 - (i : ℤ) := Int.ofNat_sub hi6
      rw [hcast]; linarith

/-- A separable polynomial of degree `6` has at least one nonzero coefficient of index `< 6`. -/
theorem exists_coeff_lt_six_ne_zero_of_separable {f : Polynomial K} (hdeg : f.natDegree = 6)
    (hsep : f.Separable) : ∃ i : Fin 6, f.coeff i ≠ 0 := by
  by_contra! h0
  have hf : f = Polynomial.C (f.coeff 6) * Polynomial.X ^ 6 := by
    ext n
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hn6 : n < 6
    · simp [hn6.ne, h0 ⟨n, hn6⟩]
    · by_cases heq : n = 6
      · subst heq; simp
      · simp [heq, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < n)]
  have hdvd : Polynomial.X ^ 2 ∣ f := by
    rw [hf]
    exact ⟨Polynomial.C (f.coeff 6) * Polynomial.X ^ 4, by ring⟩
  have hunit := hsep.squarefree Polynomial.X (by simpa [sq] using hdvd)
  exact Polynomial.not_isUnit_X hunit

/-- If `f` has degree `6` and is separable, `valK 𝒪 lam.1` is uniformly bounded below across all
integral models `(lam, H)` of `f`. -/
theorem exists_valK_lam_lower_bound {f : Polynomial K} (hdeg : f.natDegree = 6)
    (hsep : f.Separable) :
    ∃ B : ℤ, ∀ (lam : Kˣ) (H : QuadraticForm K (Fin 6 → K)),
      IsIntegralModel 𝒪 f lam H → (B : WithTop ℤ) ≤ valK 𝒪 lam.1 := by
  obtain ⟨i, hi⟩ := exists_coeff_lt_six_ne_zero_of_separable hdeg hsep
  have hc6 : f.coeff 6 ≠ 0 := by
    rw [← hdeg, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_ne_zero]
    rintro rfl; simp at hdeg
  cases hv6 : valK 𝒪 (f.coeff 6) with
  | top => exact False.elim (((valK_ne_top_iff 𝒪).mpr hc6) hv6)
  | coe v6 =>
    cases hvi : valK 𝒪 (f.coeff i) with
    | top => exact False.elim (((valK_ne_top_iff 𝒪).mpr hi) hvi)
    | coe vi =>
      refine ⟨-|v6 - vi|, fun lam H hm ↦ ?_⟩
      have hbd := valK_coeff_bound_of_isIntegralModel 𝒪 hm i
      rw [hv6, hvi] at hbd
      cases hlam : valK 𝒪 lam.1 with
      | top => exact le_top
      | coe vl =>
        rw [hlam, ← WithTop.coe_nsmul, nsmul_eq_mul, ← WithTop.coe_add, WithTop.coe_le_coe] at hbd
        rw [WithTop.coe_le_coe]
        have hi_lt : (i : ℕ) < 6 := i.isLt
        have hk_ge : (1 : ℤ) ≤ ((6 - (i : ℕ) : ℕ) : ℤ) := by omega
        by_cases hvl : 0 ≤ vl
        · have : 0 ≤ |v6 - vi| := abs_nonneg _
          linarith
        · have : -|v6 - vi| ≤ v6 - vi := neg_abs_le _
          nlinarith

/-- Every model of a separable degree-`6` polynomial is `K`-equivalent to a minimal model. -/
theorem exists_kEquiv_minimalModel {f : Polynomial K} {lam : Kˣ}
    {H : QuadraticForm K (Fin 6 → K)} (hm : IsModel f lam H) (hsep : f.Separable) :
    ∃ (lam' : Kˣ) (H' : QuadraticForm K (Fin 6 → K)),
      KEquiv (lam, H) (lam', H') ∧ IsMinimalModel 𝒪 f lam' H' := by
  classical
  obtain ⟨B, hB⟩ := exists_valK_lam_lower_bound 𝒪 hm.natDegree_eq_six hsep
  obtain ⟨lam₀, H₀, heq₀, hint₀⟩ := exists_kEquiv_integralModel 𝒪 hm
  let P : ℤ → Prop := fun z ↦ ∃ (lam' : Kˣ) (H' : QuadraticForm K (Fin 6 → K)),
    KEquiv (lam, H) (lam', H') ∧ IsIntegralModel 𝒪 f lam' H' ∧ valK 𝒪 lam'.1 = (z : WithTop ℤ)
  have hinh : ∃ z : ℤ, P z := by
    cases hv : valK 𝒪 lam₀.1 with
    | top => exact False.elim (((valK_ne_top_iff 𝒪).mpr lam₀.ne_zero) hv)
    | coe z₀ => exact ⟨z₀, lam₀, H₀, heq₀, hint₀, hv⟩
  have hbdd : ∀ z : ℤ, P z → B ≤ z := by
    rintro z ⟨lam', H', _, hint', hv⟩
    exact WithTop.coe_le_coe.mp (hv ▸ hB lam' H' hint')
  obtain ⟨z_min, ⟨lam_min, H_min, heq_min, hint_min, hv_min⟩, hleast⟩ :=
    Int.leastOfBdd B hbdd hinh
  refine ⟨lam_min, H_min, heq_min, hint_min, fun lam' H' heq' hint' ↦ ?_⟩
  cases hv' : valK 𝒪 lam'.1 with
  | top => exact le_top
  | coe z' =>
    rw [hv_min, WithTop.coe_le_coe]
    exact hleast z' ⟨lam', H', heq_min.trans heq', hint', hv'⟩

/-- If `valK 𝒪 (f.coeff 6) = 0` and `valK 𝒪 f.discr = 0`, every integral model `(lam, H)` has
`0 ≤ valK 𝒪 lam.1`. -/
theorem valK_lam_nonneg_of_good_reduction {f : Polynomial K} {lam : Kˣ}
    {H : QuadraticForm K (Fin 6 → K)} (hm : IsIntegralModel 𝒪 f lam H)
    (hf6 : valK 𝒪 (f.coeff 6) = 0) (hdiscr : valK 𝒪 f.discr = 0) :
    0 ≤ valK 𝒪 lam.1 := by
  by_contra hlt
  have hlt' : valK 𝒪 lam.1 < 0 := lt_of_not_ge hlt
  rcases hm with ⟨hm_mod, hH⟩
  rcases (isModel_iff f lam H).mp hm_mod with ⟨_, hdet⟩
  have hpos := valK_discr_pos_of_det_eq_neg_scaled_of_valK_neg 𝒪 lam hlt' H hH f
    hm_mod.natDegree_eq_six hf6 (modelDetPoly_def lam H ▸ hdet)
  rw [hdiscr] at hpos
  exact lt_irrefl 0 hpos

end IntegralAndMinimalModels

/-! ### 2. Integral Coordinate Action, Modular Reduction, and Minimisability -/

section IntegralActionAndReduction

/-- Right action of `GL (Fin 4) R` on quadratic forms over any commutative ring `R`, sending
`(H, U)` to `(det U)⁻¹ • H ∘ ∧^2 U`. -/
noncomputable def quadGLOAct {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R))
    (U : GL (Fin 4) R) : QuadraticForm R (Fin 6 → R) :=
  ((U.det⁻¹ : Rˣ) : R) • H.comp (wedge2 U.1).mulVecLin

/-- Definitional unfolding of `quadGLOAct`. -/
theorem quadGLOAct_def {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R))
    (U : GL (Fin 4) R) :
    quadGLOAct H U = ((U.det⁻¹ : Rˣ) : R) • H.comp (wedge2 U.1).mulVecLin := by rfl

/-- Pointwise evaluation of `quadGLOAct`. -/
@[simp] theorem quadGLOAct_apply {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R))
    (U : GL (Fin 4) R) (z : Fin 6 → R) :
    quadGLOAct H U z = ((U.det⁻¹ : Rˣ) : R) * H (wedge2 U.1 *ᵥ z) := by rfl

/-- The identity matrix acts trivially under `quadGLOAct`. -/
@[simp] theorem quadGLOAct_one {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R)) :
    quadGLOAct H 1 = H := by
  ext z; simp [quadGLOAct_apply]

/-- `quadGLOAct` is a right group action of `GL (Fin 4) R`. -/
theorem quadGLOAct_mul {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R))
    (U V : GL (Fin 4) R) :
    quadGLOAct (quadGLOAct H U) V = quadGLOAct H (U * V) := by
  ext z
  simp only [quadGLOAct_apply, map_mul, mul_inv_rev, Units.val_mul, wedge2_mul,
    Matrix.mulVec_mulVec]
  ring

/-- Base change of `quadGLOAct` along any ring homomorphism `φ : R →+* S`. -/
theorem mapQuad_quadGLOAct {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (H : QuadraticForm R (Fin 6 → R)) (U : GL (Fin 4) R) :
    mapQuad φ (quadGLOAct H U) = quadGLOAct (mapQuad φ H) (Matrix.GeneralLinearGroup.map φ U) := by
  rw [quadGLOAct_def, quadGLOAct_def, mapQuad_smul, mapQuad_comp_mulVecLin, map_wedge2]
  let d : Sˣ := (Matrix.GeneralLinearGroup.map φ U).det
  have hmul : (d : S) * φ ((U.det⁻¹ : Rˣ) : R) = 1 := by
    have hd : (d : S) = φ (U.det : R) := by simp [d, RingHom.map_det]
    rw [hd, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hdet : φ ((U.det⁻¹ : Rˣ) : R) = ((d⁻¹ : Sˣ) : S) := by
    calc φ ((U.det⁻¹ : Rˣ) : R)
        = ((d⁻¹ * d : Sˣ) : S) * φ ((U.det⁻¹ : Rˣ) : R) := by rw [inv_mul_cancel, Units.val_one,
            one_mul]
      _ = ((d⁻¹ : Sˣ) : S) * ((d : S) * φ ((U.det⁻¹ : Rˣ) : R)) := by
            rw [Units.val_mul, mul_assoc]
      _ = ((d⁻¹ : Sˣ) : S) := by rw [hmul, mul_one]
  rw [hdet]; rfl

/-- Base change of `quadGLOAct` to the fraction field `K` agrees with `quadPGLAct`. -/
theorem mapQuad_algebraMap_quadGLOAct (𝒪 : Type*) [CommRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K]
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (U : GL (Fin 4) 𝒪) :
    mapQuad (algebraMap 𝒪 K) (quadGLOAct H U) =
      quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
        (Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U)) := by
  rw [mapQuad_quadGLOAct, quadPGLAct_mk, quadGLOAct_def]
  rw [← Matrix.GeneralLinearGroup.val_det_apply, Units.val_inv_eq_inv_val]

/-- The inverse-transpose automorphism `U ↦ U⁻ᵀ` of `GL (Fin 4) R`. -/
def glInvTranspose {R : Type*} [CommRing R] (U : GL (Fin 4) R) : GL (Fin 4) R :=
  (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 4) U⁻¹).unop

/-- Definitional unfolding of `glInvTranspose`. -/
theorem glInvTranspose_def {R : Type*} [CommRing R] (U : GL (Fin 4) R) :
    glInvTranspose U = (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 4) U⁻¹).unop := by rfl

/-- Underlying matrix of `glInvTranspose U`. -/
@[simp] theorem coe_glInvTranspose {R : Type*} [CommRing R] (U : GL (Fin 4) R) :
    (glInvTranspose U).1 = (↑U⁻¹ : Matrix (Fin 4) (Fin 4) R)ᵀ :=
  Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv (Fin 4) U⁻¹

/-- `glInvTranspose` is an involution. -/
@[simp] theorem glInvTranspose_glInvTranspose {R : Type*} [CommRing R] (U : GL (Fin 4) R) :
    glInvTranspose (glInvTranspose U) = U := by
  apply Units.ext
  have hinv : (glInvTranspose U)⁻¹ = (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 4) U).unop :=
    by simp [glInvTranspose_def]
  rw [coe_glInvTranspose, hinv, Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv,
    Matrix.transpose_transpose]

/-- `glInvTranspose` is a group homomorphism. -/
theorem glInvTranspose_mul {R : Type*} [CommRing R] (U V : GL (Fin 4) R) :
    glInvTranspose (U * V) = glInvTranspose U * glInvTranspose V := by
  apply Units.ext
  simp [coe_glInvTranspose, mul_inv_rev, Matrix.transpose_mul]

/-- `glInvTranspose` commutes with `Matrix.GeneralLinearGroup.map`. -/
theorem map_glInvTranspose {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (U : GL (Fin 4) R) :
    Matrix.GeneralLinearGroup.map φ (glInvTranspose U) =
      glInvTranspose (Matrix.GeneralLinearGroup.map φ U) := by
  apply Units.ext; ext i j
  change φ ((glInvTranspose U).1 i j) = _
  rw [coe_glInvTranspose, coe_glInvTranspose, ← map_inv]
  rfl

/-- Duality compatibility for `quadGLOAct`: `dualQuad (quadGLOAct H U) = quadGLOAct (dualQuad H)
(glInvTranspose U)`. -/
theorem dualQuad_quadGLOAct {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R))
    (U : GL (Fin 4) R) :
    dualQuad (quadGLOAct H U) = quadGLOAct (dualQuad H) (glInvTranspose U) := by
  rw [quadGLOAct_def, dualQuad_unitDet_inv_smul_comp_wedge2, quadGLOAct_def, coe_glInvTranspose]
  have hdet_unit : (glInvTranspose U).det = U.det⁻¹ := by
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.val_det_apply, coe_glInvTranspose, Matrix.det_transpose,
      ← Matrix.GeneralLinearGroup.val_det_apply, map_inv]
  rw [hdet_unit, inv_inv, Matrix.GeneralLinearGroup.val_det_apply]

/-- The inverse-transpose group homomorphism `GL₄(R) →* GL₄(R)`. -/
def glInvTransposeHom (R : Type*) [CommRing R] : GL (Fin 4) R →* GL (Fin 4) R where
  toFun := glInvTranspose
  map_one' := by apply Units.ext; simp [coe_glInvTranspose]
  map_mul' := glInvTranspose_mul

/-- The projective inverse-transpose automorphism `PGL₄(R) →* PGL₄(R)`. -/
def pglInvTransposeHom (R : Type*) [CommRing R] :
    Matrix.ProjGenLinGroup (Fin 4) R →* Matrix.ProjGenLinGroup (Fin 4) R :=
  Matrix.ProjGenLinGroup.lift (Matrix.ProjGenLinGroup.mk.comp (glInvTransposeHom R)) <| by
    ext u
    simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.one_apply]
    have hsc : glInvTransposeHom R (Matrix.GeneralLinearGroup.scalar (Fin 4) u) =
        Matrix.GeneralLinearGroup.scalar (Fin 4) u⁻¹ := by
      apply Units.ext
      change (glInvTranspose (Matrix.GeneralLinearGroup.scalar (Fin 4) u)).1 = _
      rw [coe_glInvTranspose, ← map_inv, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.scalar_apply, Matrix.diagonal_transpose]
    rw [hsc, Matrix.ProjGenLinGroup.mk_scalar]

/-- Projective inverse-transpose map on `PGL₄(R)`. -/
def pglInvTranspose {R : Type*} [CommRing R] (P : Matrix.ProjGenLinGroup (Fin 4) R) :
    Matrix.ProjGenLinGroup (Fin 4) R :=
  pglInvTransposeHom R P

/-- Definitional unfolding of `pglInvTranspose`. -/
theorem pglInvTranspose_def {R : Type*} [CommRing R] (P : Matrix.ProjGenLinGroup (Fin 4) R) :
    pglInvTranspose P = pglInvTransposeHom R P := by rfl

/-- Evaluation of `pglInvTranspose` on `mk U`. -/
@[simp] theorem pglInvTranspose_mk {R : Type*} [CommRing R] (U : GL (Fin 4) R) :
    pglInvTranspose (Matrix.ProjGenLinGroup.mk U) =
      Matrix.ProjGenLinGroup.mk (glInvTranspose U) := by
  rw [pglInvTranspose_def, pglInvTransposeHom, Matrix.ProjGenLinGroup.lift_mk]; rfl

/-- `pglInvTranspose` preserves `1`. -/
@[simp] theorem pglInvTranspose_one {R : Type*} [CommRing R] :
    pglInvTranspose (1 : Matrix.ProjGenLinGroup (Fin 4) R) = 1 :=
  (pglInvTransposeHom R).map_one

/-- `pglInvTranspose` preserves multiplication. -/
theorem pglInvTranspose_mul {R : Type*} [CommRing R] (P Q : Matrix.ProjGenLinGroup (Fin 4) R) :
    pglInvTranspose (P * Q) = pglInvTranspose P * pglInvTranspose Q :=
  (pglInvTransposeHom R).map_mul P Q

/-- `pglInvTranspose` is an involution. -/
@[simp] theorem pglInvTranspose_pglInvTranspose {R : Type*} [CommRing R]
    (P : Matrix.ProjGenLinGroup (Fin 4) R) :
    pglInvTranspose (pglInvTranspose P) = P := by
  induction P using Matrix.ProjGenLinGroup.induction_on with
  | mk U => simp

/-- Duality compatibility for `quadPGLAct` over any field `K`. -/
theorem dualQuad_quadPGLAct {K : Type*} [Field K] (H : QuadraticForm K (Fin 6 → K))
    (P : Matrix.ProjGenLinGroup (Fin 4) K) :
    dualQuad (quadPGLAct H P) = quadPGLAct (dualQuad H) (pglInvTranspose P) := by
  induction P using Matrix.ProjGenLinGroup.induction_on with
  | mk U =>
    rw [pglInvTranspose_mk, quadPGLAct_mk, quadPGLAct_mk, dualQuad_det_inv_smul_comp_wedge2,
      coe_glInvTranspose]

/-- Base change of `dualQuad` along any ring homomorphism `φ`. -/
theorem mapQuad_dualQuad {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (H : QuadraticForm R (Fin 6 → R)) :
    mapQuad φ (dualQuad H) = dualQuad (mapQuad φ H) := by
  rw [dualQuad_def, dualQuad_def, mapQuad_comp_mulVecLin, map_bG]

/-- Reduction of an integral `6`-variable quadratic form modulo the maximal ideal of `𝒪`. -/
noncomputable def redQuad (𝒪 : Type*) [CommRing 𝒪] [IsLocalRing 𝒪]
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    QuadraticForm (IsLocalRing.ResidueField 𝒪) (Fin 6 → IsLocalRing.ResidueField 𝒪) :=
  mapQuad (IsLocalRing.residue 𝒪) H

/-- Definitional unfolding of `redQuad`. -/
theorem redQuad_def (𝒪 : Type*) [CommRing 𝒪] [IsLocalRing 𝒪]
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    redQuad 𝒪 H = mapQuad (IsLocalRing.residue 𝒪) H := by rfl

/-- Upper-triangular coefficients of `redQuad 𝒪 H`. -/
@[simp] theorem coeffUpper_redQuad (𝒪 : Type*) [CommRing 𝒪] [IsLocalRing 𝒪]
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (i j : Fin 6) :
    coeffUpper (redQuad 𝒪 H) i j = IsLocalRing.residue 𝒪 (coeffUpper H i j) :=
  coeffUpper_mapQuad (IsLocalRing.residue 𝒪) H i j

/-- `redQuad` commutes with `quadGLOAct`. -/
theorem redQuad_quadGLOAct (𝒪 : Type*) [CommRing 𝒪] [IsLocalRing 𝒪]
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (U : GL (Fin 4) 𝒪) :
    redQuad 𝒪 (quadGLOAct H U) =
      quadGLOAct (redQuad 𝒪 H) (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U) :=
  mapQuad_quadGLOAct (IsLocalRing.residue 𝒪) H U

/-- `redQuad` commutes with `dualQuad`. -/
theorem redQuad_dualQuad (𝒪 : Type*) [CommRing 𝒪] [IsLocalRing 𝒪]
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    redQuad 𝒪 (dualQuad H) = dualQuad (redQuad 𝒪 H) :=
  mapQuad_dualQuad (IsLocalRing.residue 𝒪) H

/-- `rankQuad (redQuad 𝒪 H)` is invariant under `quadGLOAct`. -/
@[simp] theorem rankQuad_redQuad_quadGLOAct (𝒪 : Type*) [CommRing 𝒪] [IsLocalRing 𝒪]
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (U : GL (Fin 4) 𝒪) :
    rankQuad (redQuad 𝒪 (quadGLOAct H U)) = rankQuad (redQuad 𝒪 H) := by
  rw [redQuad_quadGLOAct, quadGLOAct_def, Units.val_inv_eq_inv_val,
    Matrix.GeneralLinearGroup.val_det_apply]
  exact rankQuad_det_inv_smul_wedge2 _ _

/-- `rankQuad (redQuad 𝒪 H)` is invariant under `dualQuad`. -/
@[simp] theorem rankQuad_redQuad_dualQuad (𝒪 : Type*) [CommRing 𝒪] [IsLocalRing 𝒪]
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    rankQuad (redQuad 𝒪 (dualQuad H)) = rankQuad (redQuad 𝒪 H) := by
  rw [redQuad_dualQuad, rankQuad_dualQuad]

/-- Base change of quadratic forms along `algebraMap 𝒪 K` is injective. -/
theorem mapQuad_algebraMap_injective (𝒪 K : Type*) [CommRing 𝒪] [Field K] [Algebra 𝒪 K]
    [IsFractionRing 𝒪 K] :
    Function.Injective (mapQuad (algebraMap 𝒪 K) :
      QuadraticForm 𝒪 (Fin 6 → 𝒪) → QuadraticForm K (Fin 6 → K)) := by
  intro H₁ H₂ h
  rw [quad_ext_iff_coeffUpper_eq] at h ⊢
  ext i j
  exact IsFractionRing.injective 𝒪 K (by
    simpa only [coeffUpper_mapQuad] using congrFun (congrFun h i) j)

section DvrLiftAndMinimisability

variable (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]

/-- `redQuad 𝒪 H = 0` if and only if `0 < valQuad 𝒪 (mapQuad (algebraMap 𝒪 K) H)`. -/
theorem redQuad_eq_zero_iff_valQuad_pos (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    redQuad 𝒪 H = 0 ↔ 0 < valQuad 𝒪 (mapQuad (algebraMap 𝒪 K) H) :=
  (valQuad_mapQuad_pos_iff_residue_eq_zero 𝒪 H).symm

/-- `rankQuad Q = 0` if and only if `Q = 0`. -/
theorem rankQuad_eq_zero_iff_eq_zero {k : Type*} [Field k] (Q : QuadraticForm k (Fin 6 → k)) :
    rankQuad Q = 0 ↔ Q = 0 := by
  constructor
  · intro hr
    have hdim : Module.finrank k (kerQuad Q) = 6 := by
      have := finrank_kerQuad_add_rankQuad_eq_six Q; omega
    have htop : kerQuad Q = ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [hdim, Module.finrank_fin_fun])
    ext z
    have hz : z ∈ kerQuad Q := by rw [htop]; trivial
    exact ((mem_kerQuad_iff Q z).mp hz).1
  · rintro rfl
    have htop : kerQuad (0 : QuadraticForm k (Fin 6 → k)) = ⊤ := by
      ext z; simp [LinearMap.ext_iff, QuadraticMap.polar]
    rw [rankQuad_def, htop, finrank_top, Module.finrank_fin_fun]

/-- `rankQuad (redQuad 𝒪 H) = 0` iff `0 < valQuad 𝒪 (mapQuad (algebraMap 𝒪 K) H)`. -/
theorem rankQuad_redQuad_eq_zero_iff_valQuad_pos (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    rankQuad (redQuad 𝒪 H) = 0 ↔ 0 < valQuad 𝒪 (mapQuad (algebraMap 𝒪 K) H) := by
  rw [rankQuad_eq_zero_iff_eq_zero, redQuad_eq_zero_iff_valQuad_pos 𝒪 (K := K)]

/-- Valuation of `quadPGLAct` is invariant under right multiplication by `GL₄(𝒪)`. -/
theorem valQuad_quadPGLAct_mul_glO (H : QuadraticForm K (Fin 6 → K))
    (P : Matrix.ProjGenLinGroup (Fin 4) K) (U : GL (Fin 4) 𝒪) :
    valQuad 𝒪 (quadPGLAct H
      (P * Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U))) =
      valQuad 𝒪 (quadPGLAct H P) := by
  rw [← quadPGLAct_mul, quadPGLAct_mk]
  exact valQuad_glO_act 𝒪 U (quadPGLAct H P)

/-- An integral quadratic form `H` over `𝒪` is minimisable over `K` if there exists `P ∈ PGL₄(K)`
such that `0 < valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P)`. -/
def IsMinimisable (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) : Prop :=
  ∃ P : Matrix.ProjGenLinGroup (Fin 4) K,
    0 < valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P)

/-- Definitional unfolding of `IsMinimisable`. -/
theorem isMinimisable_def (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    IsMinimisable 𝒪 (K := K) H ↔ ∃ P : Matrix.ProjGenLinGroup (Fin 4) K,
      0 < valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P) := by rfl

/-- Equivalence characterization of `IsMinimisable`. -/
theorem isMinimisable_iff (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    IsMinimisable 𝒪 (K := K) H ↔ ∃ P : Matrix.ProjGenLinGroup (Fin 4) K,
      0 < valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P) := by rfl

/-- Equivalence of `IsMinimisable` with existence of `P : GL (Fin 4) K`. -/
theorem isMinimisable_iff_exists_gl (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    IsMinimisable 𝒪 (K := K) H ↔ ∃ P : GL (Fin 4) K,
      0 < valQuad 𝒪 ((P.1.det)⁻¹ • (mapQuad (algebraMap 𝒪 K) H).comp (wedge2 P.1).mulVecLin) := by
  rw [isMinimisable_iff]
  constructor
  · rintro ⟨P, hP⟩
    induction P using Matrix.ProjGenLinGroup.induction_on with
    | mk P => exact ⟨P, by simpa [quadPGLAct_mk] using hP⟩
  · rintro ⟨P, hP⟩
    exact ⟨Matrix.ProjGenLinGroup.mk P, by simpa [quadPGLAct_mk] using hP⟩

/-- `IsMinimisable` is invariant under integral coordinate changes `quadGLOAct H U`. -/
@[simp] theorem isMinimisable_quadGLOAct_iff (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (U : GL (Fin 4) 𝒪) :
    IsMinimisable 𝒪 (K := K) (quadGLOAct H U) ↔ IsMinimisable 𝒪 (K := K) H := by
  let P_U := Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U)
  constructor
  · rintro ⟨P, hP⟩
    rw [mapQuad_algebraMap_quadGLOAct, quadPGLAct_mul] at hP
    exact ⟨P_U * P, hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨P_U⁻¹ * P, ?_⟩
    rw [mapQuad_algebraMap_quadGLOAct, quadPGLAct_mul, mul_inv_cancel_left]
    exact hP

private theorem isMinimisable_dualQuad_imp {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    (h : IsMinimisable 𝒪 (K := K) H) : IsMinimisable 𝒪 (K := K) (dualQuad H) := by
  rcases h with ⟨P, hP⟩
  refine ⟨pglInvTranspose P, ?_⟩
  rw [mapQuad_dualQuad, ← dualQuad_quadPGLAct, valQuad_dualQuad]
  exact hP

/-- `IsMinimisable` is invariant under passing to `dualQuad H`. -/
@[simp] theorem isMinimisable_dualQuad_iff (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    IsMinimisable 𝒪 (K := K) (dualQuad H) ↔ IsMinimisable 𝒪 (K := K) H :=
  ⟨fun h ↦ by simpa using isMinimisable_dualQuad_imp 𝒪 (K := K) h, isMinimisable_dualQuad_imp 𝒪⟩

/-- Unique integral quadratic form lifting `quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P` when its
valuation is nonnegative. -/
noncomputable def liftIntegralAct (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (P : Matrix.ProjGenLinGroup (Fin 4) K)
    (hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P)) :
    QuadraticForm 𝒪 (Fin 6 → 𝒪) :=
  Classical.choose ((exists_integral_lift_of_valQuad_nonneg 𝒪).mp hP)

/-- Definitional unfolding of `liftIntegralAct`. -/
theorem liftIntegralAct_def (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (P : Matrix.ProjGenLinGroup (Fin 4) K)
    (hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P)) :
    liftIntegralAct 𝒪 H P hP =
      Classical.choose ((exists_integral_lift_of_valQuad_nonneg 𝒪).mp hP) := by rfl

/-- Characteristic base-change property of `liftIntegralAct`. -/
@[simp] theorem mapQuad_algebraMap_liftIntegralAct (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (P : Matrix.ProjGenLinGroup (Fin 4) K)
    (hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P)) :
    mapQuad (algebraMap 𝒪 K) (liftIntegralAct 𝒪 H P hP) =
      quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P :=
  Classical.choose_spec ((exists_integral_lift_of_valQuad_nonneg 𝒪).mp hP)

/-- Uniqueness characterization of `liftIntegralAct`. -/
theorem liftIntegralAct_eq_iff (H H' : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (P : Matrix.ProjGenLinGroup (Fin 4) K)
    (hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P)) :
    liftIntegralAct 𝒪 H P hP = H' ↔
      mapQuad (algebraMap 𝒪 K) H' = quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P :=
  ⟨fun h ↦ h ▸ mapQuad_algebraMap_liftIntegralAct 𝒪 H P hP,
    fun h ↦ mapQuad_algebraMap_injective 𝒪 K
      ((mapQuad_algebraMap_liftIntegralAct 𝒪 H P hP).trans h.symm)⟩

/-- Right `GL₄(𝒪)` compatibility of `liftIntegralAct`. -/
theorem liftIntegralAct_mul_glO (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (P : Matrix.ProjGenLinGroup (Fin 4) K) (U : GL (Fin 4) 𝒪)
    (hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P))
    (hPU : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (P * Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U)))) :
    liftIntegralAct 𝒪 H
        (P * Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U)) hPU =
      quadGLOAct (liftIntegralAct 𝒪 H P hP) U := by
  rw [liftIntegralAct_eq_iff, mapQuad_algebraMap_quadGLOAct, mapQuad_algebraMap_liftIntegralAct,
    quadPGLAct_mul]

/-- Left `GL₄(𝒪)` compatibility of `liftIntegralAct`. -/
theorem liftIntegralAct_quadGLOAct (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (U : GL (Fin 4) 𝒪)
    (P : Matrix.ProjGenLinGroup (Fin 4) K)
    (hUP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) (quadGLOAct H U)) P))
    (hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U) * P))) :
    liftIntegralAct 𝒪 (quadGLOAct H U) P hUP =
      liftIntegralAct 𝒪 H
        (Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U) * P) hP := by
  rw [liftIntegralAct_eq_iff, mapQuad_algebraMap_liftIntegralAct, mapQuad_algebraMap_quadGLOAct,
    quadPGLAct_mul]

/-- Duality compatibility of `liftIntegralAct`. -/
theorem dualQuad_liftIntegralAct (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (P : Matrix.ProjGenLinGroup (Fin 4) K)
    (hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P))
    (hP' : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) (dualQuad H))
      (pglInvTranspose P))) :
    dualQuad (liftIntegralAct 𝒪 H P hP) =
      liftIntegralAct 𝒪 (dualQuad H) (pglInvTranspose P) hP' := by
  apply mapQuad_algebraMap_injective 𝒪 K
  rw [mapQuad_dualQuad, mapQuad_algebraMap_liftIntegralAct, mapQuad_algebraMap_liftIntegralAct,
    mapQuad_dualQuad, dualQuad_quadPGLAct]

end DvrLiftAndMinimisability

end IntegralActionAndReduction

end Papers.arxiv_2309_06220
