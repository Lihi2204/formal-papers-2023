module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Néstor Jara, "Groupoid morphisms as an
   algebraic structure for nonautonomous dynamics", arXiv:2306.17655,
   https://arxiv.org/abs/2306.17655. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NonautonomousDichotomy.LinearPropagator
public import PaperLib.Topology.Homeomorph.CompactOpen
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2306_17655.DifferentiableCotranslation
public import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Linear and Nonlinear ODE Flow Cotranslations

Realizations of additive and multiplicative cotranslations via linear ODE propagators, scalar
exponential shifts, and globally Lipschitz nonlinear ODE homeomorphism flows, formalizing
Examples 3.6 and 3.13 of Néstor Jara, *Groupoid morphisms as an algebraic structure for
nonautonomous dynamics* (`arXiv:2306.17655`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2306_17655`:
* **Linear ODE propagators & shifts (Example 3.13)**: `expNegScalarHom`, `odeCotranslation`,
  `isAddCotranslation_odeCotranslation`, `isAssociatedEvolutionOperator_linearODEEvol`,
  `odeCotranslation_regularity`, `continuous_uncurry_odeCotranslation`,
  `differentiable_uncurry_odeCotranslation`, `infinitesimalGenerator_odeCotranslation`,
  `isODESolution_odeCotranslation_apply`, `isAddCotranslation_mul_expNegScalarHom`,
  `odeCotranslation_mul_expNegScalarHom`, `isODESolution_shifted_odeCotranslation_apply`,
  `shearCLM`, `shearGenerator`, `continuous_shearGenerator`, `shearEvol`,
  `linearODEEvol_shearGenerator_eq`, `odeCotranslation_shearGenerator_apply`,
  `not_isAutonomousCotranslation_odeCotranslation_shearGenerator`,
  `shifted_shearGenerator_cotranslation_and_nonautonomous`.
* **Nonlinear ODE flows (Example 3.6, )**: `flowHomeomorph`,
  `flowHomeomorphCotranslation`, `isCotranslation_flowHomeomorphCotranslation`,
  `continuous_flowHomeomorphCotranslation`,
  `continuous_flowHomeomorphCotranslation_forwardCompactOpen`, `nonautonomousProductField`,
  `nonautonomousFlowSol`, `hasDerivAt_nonautonomousFlowSol`, `eq_nonautonomousFlowSol`,
  `continuous_nonautonomousFlowSol`, `nonlinearODECotranslation`,
  `isCotranslation_nonlinearODECotranslation`, `continuous_nonlinearODECotranslation`,
  `nonlinearShearField`, `lipschitzWith_nonlinearShearField`, `nonlinearShearField_not_linear`,
  `nonlinearShearCotranslation`, `nonlinearShearCotranslation_props`.

## Source correspondence

Corresponds to `main.tex`:
* Example 3.6 (, `lines 344–351`): `flowHomeomorph`,
  `flowHomeomorphCotranslation`, `isCotranslation_flowHomeomorphCotranslation`,
  `continuous_flowHomeomorphCotranslation`, `nonlinearODECotranslation`,
  `nonlinearShearCotranslation`, `nonlinearShearCotranslation_props`.
* Example 3.13 (`lines 448–456`): `odeCotranslation`, `expNegScalarHom`,
  `odeCotranslation_mul_expNegScalarHom`, `shearGenerator`, `shearEvol`,
  `shifted_shearGenerator_cotranslation_and_nonautonomous`.

## Formalization Notes

None (minor typographical order in Example 3.13 line 451 `Φ(r, t + r)` vs. `Φ(t + r, r)` is
adjusted silently in `odeCotranslation`).
-/

@[expose] public section

namespace Papers.arxiv_2306_17655

open Filter Function Topology
open Dynamics (IsLinearODEEvol linearODEEvol isLinearODEEvol_linearODEEvol)
open scoped NNReal

/-! ### 1. Linear ODE Cotranslations, Shifts, and Planar Shear Witness (Example 3.13) -/
section LinearODEExamples
section ExpHom
/-- Exponential scalar group homomorphism `γ(t) = exp (-lam * t) • Id` into `(E →L[ℝ] E)ˣ`
(Example 3.13). -/
noncomputable def expNegScalarHom (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam : ℝ) : Multiplicative ℝ →* (E →L[ℝ] E)ˣ where
  toFun t :=
    { val := Real.exp (-lam * t.toAdd) • ContinuousLinearMap.id ℝ E
      inv := Real.exp (lam * t.toAdd) • ContinuousLinearMap.id ℝ E
      val_inv := by
        rw [smul_mul_smul_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul,
          ← ContinuousLinearMap.one_def, mul_one]
      inv_val := by
        rw [smul_mul_smul_comm, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul,
          ← ContinuousLinearMap.one_def, mul_one] }
  map_one' := Units.ext (by simp [ContinuousLinearMap.one_def])
  map_mul' x y := Units.ext (by
    simp only [toAdd_mul, mul_add, neg_mul, Real.exp_add, Units.val_mul,
      smul_mul_smul_comm, ← ContinuousLinearMap.one_def, mul_one])
/-- Definitional equality for `expNegScalarHom`. -/
lemma expNegScalarHom_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam : ℝ) (t : Multiplicative ℝ) :
    ((expNegScalarHom E lam t : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) =
      Real.exp (-lam * t.toAdd) • ContinuousLinearMap.id ℝ E := rfl
/-- Evaluation of `expNegScalarHom` in `E →L[ℝ] E`. -/
@[simp, grind =] lemma coe_expNegScalarHom (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (lam : ℝ) (t : Multiplicative ℝ) :
    ((expNegScalarHom E lam t : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) =
      Real.exp (-lam * t.toAdd) • ContinuousLinearMap.id ℝ E := rfl

end ExpHom
section GeneralRealBanach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
/-- Unit-valued cotranslation `Z(r, t) = linearODEEvol A (t + r) r` associated to a continuous
linear nonautonomous ODE `x'(t) = A(t) x(t)` (Example 3.13). -/
noncomputable def odeCotranslation (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (r t : ℝ) :
    (E →L[ℝ] E)ˣ where
  val := linearODEEvol A (t + r) r
  inv := linearODEEvol A r (t + r)
  val_inv := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def]
    exact (isLinearODEEvol_linearODEEvol hA).comp_symm hA (t + r) r
  inv_val := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def]
    exact (isLinearODEEvol_linearODEEvol hA).comp_symm hA r (t + r)
/-- Definitional equality for `odeCotranslation`. -/
lemma odeCotranslation_def (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (r t : ℝ) :
    ((odeCotranslation A hA r t : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) =
      linearODEEvol A (t + r) r := rfl
/-- Evaluation of `odeCotranslation` in `E →L[ℝ] E`. -/
@[simp, grind =] lemma coe_odeCotranslation (A : ℝ → E →L[ℝ] E) (hA : Continuous A) (r t : ℝ) :
    ((odeCotranslation A hA r t : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) =
      linearODEEvol A (t + r) r := rfl
/-- Evaluation of the inverse of `odeCotranslation` in `E →L[ℝ] E`. -/
@[simp, grind =] lemma coe_inv_odeCotranslation (A : ℝ → E →L[ℝ] E) (hA : Continuous A)
    (r t : ℝ) :
    (((odeCotranslation A hA r t)⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) =
      linearODEEvol A r (t + r) := rfl
/-- `odeCotranslation A hA` is an additive-domain cotranslation. -/
theorem isAddCotranslation_odeCotranslation (A : ℝ → E →L[ℝ] E) (hA : Continuous A) :
    IsAddCotranslation (odeCotranslation A hA) := fun r h k ↦ by
  ext1; simp only [Units.val_mul, coe_odeCotranslation, ContinuousLinearMap.mul_def]
  rw [add_assoc k h r]
  exact ((isLinearODEEvol_linearODEEvol hA).comp hA (k + (h + r)) (h + r) r).symm
/-- `linearODEEvol A` is an associated evolution operator for `x'(t) = A(t) x(t)`. -/
theorem isAssociatedEvolutionOperator_linearODEEvol {A : ℝ → E →L[ℝ] E} (hA : Continuous A) :
    IsAssociatedEvolutionOperator (linearODEEvol A) (fun t ↦ (A t).toLinearMap) := by
  have hev := isLinearODEEvol_linearODEEvol hA
  have hcont_op : Continuous (fun p : ℝ × ℝ ↦ linearODEEvol A p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ ↦ linearODEEvol A p.1 p.2) =
        fun p : ℝ × ℝ ↦ linearODEEvol A p.1 0 * linearODEEvol A 0 p.2 := by
      funext ⟨t, s⟩; rw [ContinuousLinearMap.mul_def]; exact (hev.comp hA t 0 s).symm
    rw [heq]
    have hc1 := continuous_iff_continuousAt.mpr fun t ↦ (hev.hasDerivAt_fst t 0).continuousAt
    have hc2 := continuous_iff_continuousAt.mpr fun s ↦ (hev.hasDerivAt_snd hA 0 s).continuousAt
    exact (hc1.comp continuous_fst).mul (hc2.comp continuous_snd)
  refine ⟨⟨fun r ↦ ?_, fun r t s ↦ ?_, fun x ↦ ?_⟩, fun r t ↦ ⟨?_, ?_⟩⟩
  · rw [ContinuousLinearMap.one_def]; exact hev.diag r
  · rw [ContinuousLinearMap.mul_def]; exact hev.comp hA r t s
  · exact (ContinuousLinearMap.apply ℝ E x).continuous.comp hcont_op
  · exact ⟨(A r).comp (linearODEEvol A r t), hev.hasDerivAt_fst r t, rfl⟩
  · exact ⟨-((linearODEEvol A r t).comp (A t)), hev.hasDerivAt_snd hA r t, rfl⟩
/-- `odeCotranslation A hA` is jointly Fréchet-differentiable and continuous, and has
infinitesimal generator `A`. -/
theorem odeCotranslation_regularity (A : ℝ → E →L[ℝ] E) (hA : Continuous A) :
    Continuous (Function.uncurry (cotranslationCLM (odeCotranslation A hA))) ∧
      Differentiable ℝ (Function.uncurry (cotranslationCLM (odeCotranslation A hA))) ∧
      ∀ t : ℝ, infinitesimalGenerator (odeCotranslation A hA) t = A t := by
  have hreg := cotranslationOfEvolution_regularity (isAssociatedEvolutionOperator_linearODEEvol hA)
  refine ⟨hreg.2.1, hreg.2.2.1, fun t ↦ ?_⟩
  ext x; exact DFunLike.congr_fun (hreg.2.2.2 t) x
/-- Joint continuity of `odeCotranslation A hA`. -/
theorem continuous_uncurry_odeCotranslation (A : ℝ → E →L[ℝ] E) (hA : Continuous A) :
    Continuous (Function.uncurry (cotranslationCLM (odeCotranslation A hA))) :=
  (odeCotranslation_regularity A hA).1
/-- Joint Fréchet differentiability of `odeCotranslation A hA`. -/
theorem differentiable_uncurry_odeCotranslation (A : ℝ → E →L[ℝ] E) (hA : Continuous A) :
    Differentiable ℝ (Function.uncurry (cotranslationCLM (odeCotranslation A hA))) :=
  (odeCotranslation_regularity A hA).2.1
/-- The infinitesimal generator of `odeCotranslation A hA` is `A`. -/
@[grind =] theorem infinitesimalGenerator_odeCotranslation (A : ℝ → E →L[ℝ] E)
    (hA : Continuous A) (t : ℝ) : infinitesimalGenerator (odeCotranslation A hA) t = A t :=
  (odeCotranslation_regularity A hA).2.2 t
/-- Orbit `t ↦ (odeCotranslation A hA r (t - r) : E →L[ℝ] E) ξ` solves `x'(t) = A(t) x(t)` with
`x(r) = ξ` (Example 3.13). -/
theorem isODESolution_odeCotranslation_apply (A : ℝ → E →L[ℝ] E) (hA : Continuous A)
    (r : ℝ) (ξ : E) :
    ((odeCotranslation A hA r (r - r) : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) ξ = ξ ∧
      IsODESolution (fun t ↦ (A t).toLinearMap)
        (fun t ↦ ((odeCotranslation A hA r (t - r) : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) ξ) := by
  have hev := isLinearODEEvol_linearODEEvol hA
  refine ⟨by simp [hev.diag r], fun t ↦ ?_⟩
  simpa [sub_add_cancel] using (hev.hasDerivAt_fst t r).clm_apply (hasDerivAt_const t ξ)
/-- Multiplying `odeCotranslation A hA` by `expNegScalarHom E lam` yields an additive cotranslation
via `IsAddCotranslation.mul_commuting_hom` (Proposition 3.12 and Example 3.13). -/
theorem isAddCotranslation_mul_expNegScalarHom (A : ℝ → E →L[ℝ] E) (hA : Continuous A)
    (lam : ℝ) :
    IsAddCotranslation (fun r t ↦
      odeCotranslation A hA r t * expNegScalarHom E lam (Multiplicative.ofAdd t)) := by
  refine (isAddCotranslation_odeCotranslation A hA).mul_commuting_hom
    (expNegScalarHom E lam) fun r t k ↦ ?_
  ext1
  simp only [Units.val_mul, coe_expNegScalarHom, toAdd_ofAdd, ← ContinuousLinearMap.one_def,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
/-- Exponential scalar shift of `odeCotranslation A hA` equals `odeCotranslation` of the shifted
generator `t ↦ A t - lam • Id` (Example 3.13). -/
theorem odeCotranslation_mul_expNegScalarHom (A : ℝ → E →L[ℝ] E) (hA : Continuous A)
    (lam r t : ℝ) :
    odeCotranslation A hA r t * expNegScalarHom E lam (Multiplicative.ofAdd t) =
      odeCotranslation (fun τ ↦ A τ - lam • ContinuousLinearMap.id ℝ E)
        (hA.sub continuous_const) r t := by
  let T : ℝ → ℝ → E →L[ℝ] E := fun τ s ↦
    linearODEEvol A τ s * (Real.exp (-lam * (τ - s)) • ContinuousLinearMap.id ℝ E)
  have hT : IsLinearODEEvol (fun τ ↦ A τ - lam • ContinuousLinearMap.id ℝ E) T := by
    refine ⟨fun s ↦ ?_, fun τ s ↦ ?_⟩
    · simp only [T, sub_self, mul_zero, Real.exp_zero, one_smul, ← ContinuousLinearMap.one_def,
        mul_one]
      exact (isLinearODEEvol_linearODEEvol hA).diag s
    · have hd1 := (isLinearODEEvol_linearODEEvol hA).hasDerivAt_fst τ s
      have hd_exp : HasDerivAt (fun u ↦ Real.exp (-lam * (u - s)))
          (-lam * Real.exp (-lam * (τ - s))) τ := by
        have hlin : HasDerivAt (fun u ↦ -lam * (u - s)) (-lam) τ := by
          simpa using ((hasDerivAt_id τ).sub_const s).const_mul (-lam)
        simpa [mul_comm] using hlin.exp
      refine (hd1.mul (hd_exp.smul_const (ContinuousLinearMap.id ℝ E))).congr_deriv ?_
      change (A τ).comp (linearODEEvol A τ s) *
          (Real.exp (-lam * (τ - s)) • ContinuousLinearMap.id ℝ E) +
          linearODEEvol A τ s * ((-lam * Real.exp (-lam * (τ - s))) •
            ContinuousLinearMap.id ℝ E) =
          (A τ - lam • ContinuousLinearMap.id ℝ E).comp (T τ s)
      simp only [T, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.one_def,
        mul_smul_comm, smul_mul_assoc, mul_one, sub_mul, one_mul, smul_sub, smul_smul]
      rw [mul_comm (-lam), neg_mul, neg_smul, ← sub_eq_add_neg, mul_comm lam]
  have hTeq := hT.eq_linearODEEvol (hA.sub continuous_const)
  have hval : T (t + r) r =
      linearODEEvol (fun τ ↦ A τ - lam • ContinuousLinearMap.id ℝ E) (t + r) r :=
    congrFun (congrFun hTeq (t + r)) r
  ext1
  rw [Units.val_mul, coe_odeCotranslation, coe_expNegScalarHom, toAdd_ofAdd, coe_odeCotranslation,
    ← hval]
  simp [T, add_sub_cancel_right]
/-- Every shifted orbit `t ↦ exp (-lam * (t - r)) • odeCotranslation A hA r (t - r) ξ` solves the
shifted ODE `x'(t) = (A(t) - lam • Id) x(t)` with `x(r) = ξ` (Example 3.13). -/
theorem isODESolution_shifted_odeCotranslation_apply (A : ℝ → E →L[ℝ] E) (hA : Continuous A)
    (lam r : ℝ) (ξ : E) :
    let W := fun u v ↦
      odeCotranslation A hA u v * expNegScalarHom E lam (Multiplicative.ofAdd v)
    ((W r (r - r) : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) ξ = ξ ∧
      IsODESolution (fun t ↦ (A t - lam • ContinuousLinearMap.id ℝ E).toLinearMap)
        (fun t ↦ ((W r (t - r) : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) ξ) := by
  have hshift : (fun u v ↦
      odeCotranslation A hA u v * expNegScalarHom E lam (Multiplicative.ofAdd v)) =
      odeCotranslation (fun τ ↦ A τ - lam • ContinuousLinearMap.id ℝ E)
        (hA.sub continuous_const) :=
    funext₂ (odeCotranslation_mul_expNegScalarHom A hA lam)
  rw [hshift]; exact isODESolution_odeCotranslation_apply _ (hA.sub continuous_const) r ξ

end GeneralRealBanach

section EuclideanWitness
/-- Nilpotent planar shear operator `(x₀, x₁) ↦ (a * x₁, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def shearCLM (a : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  a • (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
/-- Definitional equality for `shearCLM`. -/
lemma shearCLM_def (a : ℝ) : shearCLM a =
    a • (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := rfl
/-- Evaluation of `shearCLM a x` at coordinate `i : Fin 2`. -/
@[simp, grind =] lemma shearCLM_apply (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    shearCLM a x i = if i = 0 then a * x 1 else 0 := by
  fin_cases i <;> simp [shearCLM_def, EuclideanSpace.single]
/-- Composition of two planar shears vanishes: `shearCLM a * shearCLM b = 0`. -/
@[simp] lemma shearCLM_mul_shearCLM (a b : ℝ) : shearCLM a * shearCLM b = 0 := by
  ext x i; fin_cases i <;> simp [ContinuousLinearMap.mul_def]
/-- Time-dependent planar shear generator `A(t)(x₀, x₁) = (t * x₁, 0)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def shearGenerator (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := shearCLM t
/-- `shearGenerator` is continuous. -/
theorem continuous_shearGenerator : Continuous shearGenerator :=
  continuous_id.smul continuous_const
/-- Closed-form propagator `T(t, s) = Id + shearCLM ((t^2 - s^2) / 2)` for `x'(t) =
shearGenerator t x(t)`. -/
noncomputable def shearEvol (t s : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + shearCLM ((t ^ 2 - s ^ 2) / 2)
/-- `shearEvol` is the linear ODE propagator of `shearGenerator`, and hence coincides with
`linearODEEvol shearGenerator`. -/
theorem linearODEEvol_shearGenerator_eq : linearODEEvol shearGenerator = shearEvol := by
  have hT : IsLinearODEEvol shearGenerator shearEvol := by
    refine ⟨fun t ↦ by simp [shearEvol, shearCLM_def], fun t s ↦ ?_⟩
    have hpoly : HasDerivAt (fun τ : ℝ ↦ (τ ^ 2 - s ^ 2) / 2) t t := by
      simpa using (((hasDerivAt_pow 2 t).sub_const (s ^ 2)).div_const 2)
    have hshear : HasDerivAt (fun τ : ℝ ↦ shearCLM ((τ ^ 2 - s ^ 2) / 2)) (shearCLM t) t := by
      simpa [shearCLM_def] using hpoly.smul_const
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
    have hd := (hasDerivAt_const t (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))).add hshear
    refine hd.congr_deriv ?_
    simp [shearEvol, shearGenerator, zero_add, ← ContinuousLinearMap.mul_def, mul_add,
      ← ContinuousLinearMap.one_def, mul_one]
  exact (hT.eq_linearODEEvol continuous_shearGenerator).symm
/-- Closed-form formula for the cotranslation of `x'(t) = shearGenerator t x(t)`. -/
theorem odeCotranslation_shearGenerator_apply (r t : ℝ) :
    ((odeCotranslation shearGenerator continuous_shearGenerator r t :
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        shearCLM (((t + r) ^ 2 - r ^ 2) / 2) := by
  rw [coe_odeCotranslation, linearODEEvol_shearGenerator_eq, shearEvol]
/-- Non-autonomy witness: the cotranslation of `x'(t) = shearGenerator t x(t)` is not
autonomous. -/
theorem not_isAutonomousCotranslation_odeCotranslation_shearGenerator :
    ¬ IsAutonomousCotranslation (odeCotranslation shearGenerator continuous_shearGenerator) := by
  intro hauto
  have h01 := congrArg (fun u : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ ↦
    (u : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0) (hauto 0 1 1)
  simp only [odeCotranslation_shearGenerator_apply, add_apply,
    ContinuousLinearMap.id_apply, PiLp.add_apply, shearCLM_apply] at h01
  norm_num [EuclideanSpace.single] at h01
/-- Concrete shifted non-autonomous ODE witness on `EuclideanSpace ℝ (Fin 2)` (Example 3.13):
multiplying by `expNegScalarHom _ lam` preserves `IsAddCotranslation`, recovers `odeCotranslation`
of `shearGenerator t - lam • Id`, has infinitesimal generator `shearGenerator t - lam • Id`, and
remains non-autonomous. -/
theorem shifted_shearGenerator_cotranslation_and_nonautonomous (lam : ℝ) :
    let W : ℝ → ℝ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ := fun r t ↦
      odeCotranslation shearGenerator continuous_shearGenerator r t *
        expNegScalarHom (EuclideanSpace ℝ (Fin 2)) lam (Multiplicative.ofAdd t)
    IsAddCotranslation W ∧
      W = odeCotranslation (fun t ↦ shearGenerator t -
        lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (continuous_shearGenerator.sub continuous_const) ∧
      (∀ t : ℝ, infinitesimalGenerator W t = shearGenerator t -
        lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ IsAutonomousCotranslation W := by
  intro W
  have hW_eq : W = odeCotranslation (fun t ↦ shearGenerator t -
      lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (continuous_shearGenerator.sub continuous_const) :=
    funext₂ (odeCotranslation_mul_expNegScalarHom shearGenerator continuous_shearGenerator lam)
  refine ⟨isAddCotranslation_mul_expNegScalarHom shearGenerator continuous_shearGenerator lam,
    hW_eq, fun t ↦ ?_, fun hauto ↦ ?_⟩
  · rw [hW_eq, infinitesimalGenerator_odeCotranslation]
  · have h01 := congrArg (fun u : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ ↦
      (u : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0) (hauto 0 1 1)
    simp only [W, Units.val_mul, odeCotranslation_shearGenerator_apply, coe_expNegScalarHom,
      toAdd_ofAdd, mul_apply_eq_comp, smul_apply, ContinuousLinearMap.id_apply, add_apply,
      PiLp.add_apply, PiLp.smul_apply, shearCLM_apply] at h01
    simp only [EuclideanSpace.single] at h01
    have hexp_ne : Real.exp (-lam * 1) ≠ 0 := (Real.exp_pos _).ne'
    have hmul := mul_right_cancel₀ hexp_ne (by simpa [mul_comm (Real.exp _)] using h01)
    norm_num at hmul

end EuclideanWitness
end LinearODEExamples

/-! ### 2. General Nonlinear ODE Flow Cotranslations (Example 3.6) -/
section NonlinearODEFlows

section NonlinearFlowAbstract
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (F : ℝ → E → E) (sol : ℝ → E → ℝ → E) (hinit : ∀ r ξ, sol r ξ r = ξ)
  (hode : ∀ r ξ t, HasDerivAt (sol r ξ) (F t (sol r ξ t)) t)
  (huniq : ∀ r ξ (y : ℝ → E), y r = ξ → (∀ t, HasDerivAt y (F t (y t)) t) → ∀ t, y t = sol r ξ t)
  (hcont : Continuous (fun p : (ℝ × ℝ) × E ↦ sol p.1.1 p.2 p.1.2))
/-- Flow homeomorphism `ξ ↦ sol r ξ (t + r)` with inverse `ξ ↦ sol (t + r) ξ r` induced by a
globally unique continuous solution family `sol` of `x'(t) = F(t, x(t))` (Example 3.6,
). -/
def flowHomeomorph (r t : ℝ) : E ≃ₜ E where
  toFun ξ := sol r ξ (t + r)
  invFun ξ := sol (t + r) ξ r
  left_inv ξ := (huniq (t + r) (sol r ξ (t + r)) (sol r ξ) rfl (hode r ξ) r).symm.trans
    (hinit r ξ)
  right_inv ξ := (huniq r (sol (t + r) ξ r) (sol (t + r) ξ) rfl (hode (t + r) ξ)
    (t + r)).symm.trans (hinit (t + r) ξ)
  continuous_toFun := hcont.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id)
  continuous_invFun := hcont.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id)
/-- Evaluation of `flowHomeomorph`. -/
@[simp, grind =] lemma flowHomeomorph_apply (r t : ℝ) (ξ : E) :
    flowHomeomorph F sol hinit hode huniq hcont r t ξ = sol r ξ (t + r) := rfl
/-- Inverse evaluation of `flowHomeomorph`. -/
@[simp, grind =] lemma flowHomeomorph_symm_apply (r t : ℝ) (ξ : E) :
    (flowHomeomorph F sol hinit hode huniq hcont r t).symm ξ = sol (t + r) ξ r := rfl
/-- Multiplicative-group homeomorphism cotranslation `Z(r, t) = flowHomeomorph F sol ... r t`
associated to a globally unique continuous ODE flow (Example 3.6, ). -/
def flowHomeomorphCotranslation (r t : Multiplicative ℝ) : E ≃ₜ E :=
  flowHomeomorph F sol hinit hode huniq hcont r.toAdd t.toAdd
/-- Evaluation of `flowHomeomorphCotranslation`. -/
@[simp, grind =] lemma flowHomeomorphCotranslation_apply (r t : Multiplicative ℝ) (ξ : E) :
    flowHomeomorphCotranslation F sol hinit hode huniq hcont r t ξ =
      sol r.toAdd ξ (t.toAdd + r.toAdd) := rfl
/-- Inverse evaluation of `flowHomeomorphCotranslation`. -/
@[simp, grind =] lemma flowHomeomorphCotranslation_symm_apply (r t : Multiplicative ℝ) (ξ : E) :
    (flowHomeomorphCotranslation F sol hinit hode huniq hcont r t).symm ξ =
      sol (t.toAdd + r.toAdd) ξ r.toAdd := rfl
/-- `flowHomeomorphCotranslation` is a cotranslation `Multiplicative ℝ → Multiplicative ℝ
→ (E ≃ₜ E)` (Example 3.6, ). -/
theorem isCotranslation_flowHomeomorphCotranslation :
    IsCotranslation (flowHomeomorphCotranslation F sol hinit hode huniq hcont) := by
  intro r s t; ext ξ
  simp only [Homeomorph.mul_apply, flowHomeomorphCotranslation_apply, toAdd_mul]
  rw [add_assoc t.toAdd s.toAdd r.toAdd]
  exact huniq (s.toAdd + r.toAdd) (sol r.toAdd ξ (s.toAdd + r.toAdd))
    (sol r.toAdd ξ) rfl (hode r.toAdd ξ) (t.toAdd + (s.toAdd + r.toAdd))
/-- Continuity of `Function.uncurry (flowHomeomorphCotranslation ...)` into the bilateral
compact-open topology on `E ≃ₜ E` (Example 3.6, ). -/
theorem continuous_flowHomeomorphCotranslation :
    Continuous (Function.uncurry (flowHomeomorphCotranslation F sol hinit hode huniq hcont)) := by
  rw [Homeomorph.isInducing_bilateralEmbedding.continuous_iff]
  refine Continuous.prodMk (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  · have hc₁ : Continuous (fun q : (Multiplicative ℝ × Multiplicative ℝ) × E ↦
        ((q.1.1.toAdd, q.1.2.toAdd + q.1.1.toAdd), q.2)) :=
      ((continuous_toAdd.comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_toAdd.comp (continuous_snd.comp continuous_fst)).add
          (continuous_toAdd.comp (continuous_fst.comp continuous_fst)))).prodMk continuous_snd
    simpa only [Function.uncurry_def, Function.comp_def, Homeomorph.bilateralEmbedding_fst,
      Homeomorph.toContinuousMap_apply, flowHomeomorphCotranslation_apply] using hcont.comp hc₁
  · have hc₂ : Continuous (fun q : (Multiplicative ℝ × Multiplicative ℝ) × E ↦
        ((q.1.2.toAdd + q.1.1.toAdd, q.1.1.toAdd), q.2)) :=
      (((continuous_toAdd.comp (continuous_snd.comp continuous_fst)).add
        (continuous_toAdd.comp (continuous_fst.comp continuous_fst))).prodMk
        (continuous_toAdd.comp (continuous_fst.comp continuous_fst))).prodMk continuous_snd
    simpa only [Function.uncurry_def, Function.comp_def, Homeomorph.bilateralEmbedding_snd,
      Homeomorph.toContinuousMap_apply, flowHomeomorphCotranslation_symm_apply] using
      hcont.comp hc₂
/-- Continuity of `Function.uncurry (flowHomeomorphCotranslation ...)` into the forward
compact-open space `Homeomorph.WithForwardCompactOpen E E`. -/
theorem continuous_flowHomeomorphCotranslation_forwardCompactOpen :
    Continuous (fun p : Multiplicative ℝ × Multiplicative ℝ ↦
      (WithTopology.toTopology Homeomorph.forwardCompactOpen
        (Function.uncurry (flowHomeomorphCotranslation F sol hinit hode huniq hcont) p) :
        Homeomorph.WithForwardCompactOpen E E)) :=
  Homeomorph.continuous_toWithForwardCompactOpen.comp
    (continuous_flowHomeomorphCotranslation F sol hinit hode huniq hcont)

end NonlinearFlowAbstract

section ProductField
/-- Autonomous suspended product vector field `(τ, x) ↦ (1, F(τ, x))` on `ℝ × E`. -/
def nonautonomousProductField {E : Type*} (F : ℝ × E → E) (p : ℝ × E) : ℝ × E := (1, F p)
/-- If `F : ℝ × E → E` is `K`-Lipschitz, then `nonautonomousProductField F` is `K`-Lipschitz. -/
lemma lipschitzWith_nonautonomousProductField {E : Type*} [PseudoMetricSpace E] {K : ℝ≥0}
    {F : ℝ × E → E} (hF : LipschitzWith K F) :
    LipschitzWith K (nonautonomousProductField F) :=
  LipschitzWith.of_dist_le_mul fun p₁ p₂ ↦ by
    change max (dist (1 : ℝ) 1) (dist (F p₁) (F p₂)) ≤ (K : ℝ) * dist p₁ p₂
    rw [dist_self, max_eq_right dist_nonneg]
    exact hF.dist_le_mul p₁ p₂
end ProductField

section LipschitzODEFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
/-- Constructive global solution `t ↦ x_{r, ξ}(t)` of `x'(t) = F(t, x(t))` with `x(r) = ξ` via
`ODE.globalSolution` applied to `nonautonomousProductField F`. -/
noncomputable def nonautonomousFlowSol {K : ℝ≥0} (F : ℝ × E → E) (hF : LipschitzWith K F)
    (r : ℝ) (ξ : E) (t : ℝ) : E :=
  (ODE.globalSolution (nonautonomousProductField F)
    (lipschitzWith_nonautonomousProductField hF) (r, ξ) (t - r)).2
private lemma nonautonomousFlowSol_fst {K : ℝ≥0} (F : ℝ × E → E) (hF : LipschitzWith K F)
    (r : ℝ) (ξ : E) (s : ℝ) :
    (ODE.globalSolution (nonautonomousProductField F)
      (lipschitzWith_nonautonomousProductField hF) (r, ξ) s).1 = r + s := by
  have hu_deriv : ∀ τ : ℝ, HasDerivAt (fun x : ℝ ↦
      (ODE.globalSolution (nonautonomousProductField F)
        (lipschitzWith_nonautonomousProductField hF) (r, ξ) x).1 - (r + x)) 0 τ := fun τ ↦ by
    have hd := (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt τ
      (ODE.hasDerivAt_globalSolution (nonautonomousProductField F)
        (lipschitzWith_nonautonomousProductField hF) (r, ξ) τ)
    convert hd.sub ((hasDerivAt_id τ).const_add r) using 1
    · rfl
    · simp [nonautonomousProductField]
  have hu_const := is_const_of_deriv_eq_zero (fun τ ↦ (hu_deriv τ).differentiableAt)
    (fun τ ↦ (hu_deriv τ).deriv) s 0
  have hu0 : (ODE.globalSolution (nonautonomousProductField F)
      (lipschitzWith_nonautonomousProductField hF) (r, ξ) 0).1 - (r + 0) = 0 := by simp
  linarith [hu_const.trans hu0]
/-- Initial condition `nonautonomousFlowSol F hF r ξ r = ξ`. -/
@[simp, grind =] theorem nonautonomousFlowSol_self {K : ℝ≥0} (F : ℝ × E → E)
    (hF : LipschitzWith K F) (r : ℝ) (ξ : E) :
    nonautonomousFlowSol F hF r ξ r = ξ := by simp [nonautonomousFlowSol]
/-- Differential equation `HasDerivAt (nonautonomousFlowSol F hF r ξ) (F (t, ...)) t`. -/
theorem hasDerivAt_nonautonomousFlowSol {K : ℝ≥0} (F : ℝ × E → E) (hF : LipschitzWith K F)
    (r : ℝ) (ξ : E) (t : ℝ) :
    HasDerivAt (nonautonomousFlowSol F hF r ξ) (F (t, nonautonomousFlowSol F hF r ξ t)) t := by
  have hd_prod := (ODE.hasDerivAt_globalSolution (nonautonomousProductField F)
    (lipschitzWith_nonautonomousProductField hF) (r, ξ) (t - r)).scomp_of_eq t
    ((hasDerivAt_id t).sub_const r) rfl
  convert (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t hd_prod using 1
  · rfl
  · simp only [nonautonomousFlowSol, nonautonomousProductField, one_smul,
      ContinuousLinearMap.coe_snd']
    congr 1; exact Prod.ext ((nonautonomousFlowSol_fst F hF r ξ (t - r)).trans
      (add_sub_cancel _ _)).symm rfl
/-- Global uniqueness for solutions of `y'(t) = F (t, y t)` with `y r = ξ`. -/
theorem eq_nonautonomousFlowSol {K : ℝ≥0} (F : ℝ × E → E) (hF : LipschitzWith K F)
    (r : ℝ) (ξ : E) {y : ℝ → E} (hy0 : y r = ξ) (hy : ∀ t, HasDerivAt y (F (t, y t)) t)
    (t : ℝ) : y t = nonautonomousFlowSol F hF r ξ t := by
  let Y : ℝ → ℝ × E := fun s ↦ (r + s, y (r + s))
  have hY : ∀ s, HasDerivAt Y (nonautonomousProductField F (Y s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun τ ↦ r + τ) 1 s := by
      convert (hasDerivAt_id s).const_add r using 1; rfl
    have h2 : HasDerivAt (fun τ ↦ y (r + τ)) (F (r + s, y (r + s))) s := by
      simpa [Function.comp_def, one_smul] using
        (hy (r + s)).scomp_of_eq s ((hasDerivAt_id s).const_add r) rfl
    exact h1.prodMk h2
  have hYeq := ODE.eq_globalSolution (nonautonomousProductField F)
    (lipschitzWith_nonautonomousProductField hF) hY
  have hY0 : Y 0 = (r, ξ) := by simp [Y, hy0]
  have hpt := congrArg (fun γ : ℝ → ℝ × E ↦ (γ (t - r)).2) hYeq
  simpa [Y, hY0, nonautonomousFlowSol, add_sub_cancel] using hpt
/-- Joint continuity of `nonautonomousFlowSol F hF` in `(r, t, ξ)`. -/
theorem continuous_nonautonomousFlowSol {K : ℝ≥0} (F : ℝ × E → E) (hF : LipschitzWith K F) :
    Continuous (fun p : (ℝ × ℝ) × E ↦ nonautonomousFlowSol F hF p.1.1 p.2 p.1.2) := by
  have hc := ODE.continuous_globalSolution (nonautonomousProductField F)
    (lipschitzWith_nonautonomousProductField hF)
  have harg : Continuous (fun p : (ℝ × ℝ) × E ↦ ((p.1.2 - p.1.1), (p.1.1, p.2))) :=
    ((continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  exact continuous_snd.comp (hc.comp harg)
/-- Constructive homeomorphism cotranslation `Multiplicative ℝ → Multiplicative ℝ → (E ≃ₜ E)`
associated to a globally Lipschitz ODE `x'(t) = F(t, x(t))` (Example 3.6, ). -/
noncomputable def nonlinearODECotranslation {K : ℝ≥0} (F : ℝ × E → E) (hF : LipschitzWith K F) :
    Multiplicative ℝ → Multiplicative ℝ → (E ≃ₜ E) :=
  flowHomeomorphCotranslation (fun t x ↦ F (t, x)) (nonautonomousFlowSol F hF)
    (nonautonomousFlowSol_self F hF) (hasDerivAt_nonautonomousFlowSol F hF)
    (fun r ξ _ hy0 hy t ↦ eq_nonautonomousFlowSol F hF r ξ hy0 hy t)
    (continuous_nonautonomousFlowSol F hF)
/-- Evaluation of `nonlinearODECotranslation`. -/
@[simp, grind =] lemma nonlinearODECotranslation_apply {K : ℝ≥0} (F : ℝ × E → E)
    (hF : LipschitzWith K F) (r t : Multiplicative ℝ) (ξ : E) :
    nonlinearODECotranslation F hF r t ξ =
      nonautonomousFlowSol F hF r.toAdd ξ (t.toAdd + r.toAdd) := rfl
/-- Inverse evaluation of `nonlinearODECotranslation`. -/
@[simp, grind =] lemma nonlinearODECotranslation_symm_apply {K : ℝ≥0} (F : ℝ × E → E)
    (hF : LipschitzWith K F) (r t : Multiplicative ℝ) (ξ : E) :
    (nonlinearODECotranslation F hF r t).symm ξ =
      nonautonomousFlowSol F hF (t.toAdd + r.toAdd) ξ r.toAdd := rfl
/-- `nonlinearODECotranslation F hF` satisfies `IsCotranslation` (Example 3.6). -/
theorem isCotranslation_nonlinearODECotranslation {K : ℝ≥0} (F : ℝ × E → E)
    (hF : LipschitzWith K F) : IsCotranslation (nonlinearODECotranslation F hF) :=
  isCotranslation_flowHomeomorphCotranslation _ _ _ _ _ _
/-- Joint continuity of `nonlinearODECotranslation F hF` into `E ≃ₜ E` (bilateral
compact-open topology). -/
theorem continuous_nonlinearODECotranslation {K : ℝ≥0} (F : ℝ × E → E)
    (hF : LipschitzWith K F) :
    Continuous (Function.uncurry (nonlinearODECotranslation F hF)) :=
  continuous_flowHomeomorphCotranslation _ _ _ _ _ _
/-- Joint continuity of `nonlinearODECotranslation F hF` into
`Homeomorph.WithForwardCompactOpen E E`. -/
theorem continuous_nonlinearODECotranslation_forwardCompactOpen {K : ℝ≥0} (F : ℝ × E → E)
    (hF : LipschitzWith K F) :
    Continuous (fun p : Multiplicative ℝ × Multiplicative ℝ ↦
      (WithTopology.toTopology Homeomorph.forwardCompactOpen
        (Function.uncurry (nonlinearODECotranslation F hF) p) :
        Homeomorph.WithForwardCompactOpen E E)) :=
  continuous_flowHomeomorphCotranslation_forwardCompactOpen _ _ _ _ _ _
/-- Orbit `t ↦ nonlinearODECotranslation F hF (.ofAdd r) (.ofAdd (t - r)) ξ` solves
`x'(t) = F(t, x(t))` with `x(r) = ξ`. -/
theorem hasDerivAt_nonlinearODECotranslation {K : ℝ≥0} (F : ℝ × E → E) (hF : LipschitzWith K F)
    (r : ℝ) (ξ : E) (t : ℝ) :
    HasDerivAt (fun τ ↦ nonlinearODECotranslation F hF (.ofAdd r) (.ofAdd (τ - r)) ξ)
      (F (t, nonlinearODECotranslation F hF (.ofAdd r) (.ofAdd (t - r)) ξ)) t := by
  simpa [sub_add_cancel] using hasDerivAt_nonautonomousFlowSol F hF r ξ t

end LipschitzODEFlow

section NonlinearEuclideanWitness
/-- Concrete nonlinear nonautonomous vector field
`F(t, x) = (cos t * sin (x 1)) • e₀` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def nonlinearShearField (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (Real.cos p.1 * Real.sin (p.2 1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
/-- `nonlinearShearField` is globally `2`-Lipschitz on `ℝ × EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_nonlinearShearField : LipschitzWith 2 nonlinearShearField := by
  refine LipschitzWith.of_dist_le_mul fun ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ ↦ ?_
  rw [dist_eq_norm, nonlinearShearField, nonlinearShearField, ← sub_smul, norm_smul,
    Real.norm_eq_abs]
  have he0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    simp [EuclideanSpace.single]
  rw [he0, mul_one]
  have halg : Real.cos t₁ * Real.sin (x₁ 1) - Real.cos t₂ * Real.sin (x₂ 1) =
      (Real.cos t₁ - Real.cos t₂) * Real.sin (x₁ 1) +
        Real.cos t₂ * (Real.sin (x₁ 1) - Real.sin (x₂ 1)) := by ring
  rw [halg]
  have h1 : |(Real.cos t₁ - Real.cos t₂) * Real.sin (x₁ 1)| ≤ |t₁ - t₂| := by
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_cos_sub_cos_le t₁ t₂) (Real.abs_sin_le_one _)
      (abs_nonneg _) (abs_nonneg _)).trans_eq (mul_one _)
  have h2 : |Real.cos t₂ * (Real.sin (x₁ 1) - Real.sin (x₂ 1))| ≤ |x₁ 1 - x₂ 1| := by
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_sub_sin_le (x₁ 1) (x₂ 1))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have ht : |t₁ - t₂| ≤ dist (t₁, x₁) (t₂, x₂) :=
    (Real.dist_eq t₁ t₂).symm ▸ le_max_left (dist t₁ t₂) (dist x₁ x₂)
  have hx : |x₁ 1 - x₂ 1| ≤ dist (t₁, x₁) (t₂, x₂) := by
    have hc : |x₁ 1 - x₂ 1| ≤ ‖x₁ - x₂‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x₁ - x₂) 1
    exact hc.trans ((dist_eq_norm x₁ x₂).symm ▸ le_max_right (dist t₁ t₂) (dist x₁ x₂))
  have hsum := (abs_add_le _ _).trans (add_le_add h1 h2)
  rw [NNReal.coe_ofNat]; linarith
/-- `nonlinearShearField (0, ·)` is genuinely nonlinear on `EuclideanSpace ℝ (Fin 2)`. -/
theorem nonlinearShearField_not_linear :
    ¬ ∃ L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ x, nonlinearShearField (0, x) = L x := by
  rintro ⟨L, hL⟩
  let ξ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (Real.pi / 2)
  have h1 : nonlinearShearField (0, (2 : ℝ) • ξ) = 0 := by
    rw [nonlinearShearField]
    simp [ξ, EuclideanSpace.single, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]
  have h2 : (L ((2 : ℝ) • ξ)) 0 = 2 := by
    rw [L.map_smul, ← hL ξ]
    simp [nonlinearShearField, ξ, EuclideanSpace.single]
  have h0 : (2 : ℝ) = 0 := by
    rw [← h2]
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ((hL ((2 : ℝ) • ξ)).symm.trans h1)
  norm_num at h0
/-- Continuous homeomorphism cotranslation generated by `nonlinearShearField`. -/
noncomputable def nonlinearShearCotranslation :
    Multiplicative ℝ → Multiplicative ℝ →
      (EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)) :=
  nonlinearODECotranslation nonlinearShearField lipschitzWith_nonlinearShearField
/-- Concrete witness (Example 3.6): `nonlinearShearCotranslation` is a continuous, genuinely
non-autonomous cotranslation into `EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)`. -/
theorem nonlinearShearCotranslation_props :
    IsCotranslation nonlinearShearCotranslation ∧
      Continuous (Function.uncurry nonlinearShearCotranslation) ∧
      ¬ IsAutonomousCotranslation nonlinearShearCotranslation := by
  refine ⟨isCotranslation_nonlinearODECotranslation _ _,
    continuous_nonlinearODECotranslation _ _, fun hauto ↦ ?_⟩
  let ξ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (Real.pi / 2)
  have heq : (fun t : ℝ ↦ nonlinearShearCotranslation (.ofAdd 0) (.ofAdd t) ξ) =
      fun t : ℝ ↦ nonlinearShearCotranslation (.ofAdd (Real.pi / 2)) (.ofAdd t) ξ := funext fun t ↦
    congrArg (fun h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) ↦ h ξ)
      (hauto (.ofAdd 0) (.ofAdd t) (.ofAdd (Real.pi / 2)))
  have hd₁ : HasDerivAt (fun t : ℝ ↦ nonlinearShearCotranslation (.ofAdd 0) (.ofAdd t) ξ)
      (nonlinearShearField (0, ξ)) 0 := by
    simpa [nonlinearShearCotranslation] using hasDerivAt_nonlinearODECotranslation
      nonlinearShearField lipschitzWith_nonlinearShearField 0 ξ 0
  have hd₂ : HasDerivAt
      (fun t : ℝ ↦ nonlinearShearCotranslation (.ofAdd (Real.pi / 2)) (.ofAdd t) ξ)
      (nonlinearShearField (Real.pi / 2, ξ)) 0 := by
    have h := hasDerivAt_nonlinearODECotranslation nonlinearShearField
      lipschitzWith_nonlinearShearField (Real.pi / 2) ξ (Real.pi / 2)
    have hs := h.scomp_of_eq 0 ((hasDerivAt_id 0).add_const (Real.pi / 2)) (zero_add _).symm
    convert hs using 1
    · ext t; simp [nonlinearShearCotranslation, add_comm]
    · simp
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hd₁.unique (heq ▸ hd₂))
  simp [nonlinearShearField, ξ, EuclideanSpace.single] at h0

end NonlinearEuclideanWitness
end NonlinearODEFlows
end Papers.arxiv_2306_17655
