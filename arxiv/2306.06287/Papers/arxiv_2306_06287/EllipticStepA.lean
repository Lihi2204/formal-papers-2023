module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guosheng Fu, Stanley Osher, Will Pazner,
   Wuchen Li, "Generalized optimal transport and mean field control problems for
   reaction-diffusion systems with high-order finite element computation", arXiv:2306.06287,
   https://arxiv.org/abs/2306.06287v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06287.NodalDuality

import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite-Element `(k + 1)`-Point Evaluation Cores and Gauss–Seidel Step A (§3.1–§3.2)

Shared `(k + 1)`-point Gauss–Legendre evaluation isometries on `V_h^k` and `[V_h^k]_0^d`,
Gram/Lax–Milgram unique solvability for positive-definite discrete bilinear forms, and sequential
Gauss–Seidel Step A splitting for Algorithms 1 and 2 of `arXiv:2306.06287v1`, verified under
standard Lean axioms.

## Main declarations

* **Finite-element evaluation injections**: `evalSpaceTimeFEMGL`, `injective_evalSpaceTimeFEMGL`,
  `evalNormalZeroFEMGL`, `injective_evalNormalZeroFEMGL`, `existsUnique_of_core_isometry`.
* **Gauss–Seidel Step A splitting**: `IsAlg2GaussSeidelFst`, `IsAlg2GaussSeidelSnd`,
  `alg2GaussSeidelStepA`, `isAlg2StepA_iff_isAlg2GaussSeidel`,
  `existsUnique_isAlg2GaussSeidelFst`, `existsUnique_isAlg2GaussSeidelSnd`,
  `alg2GaussSeidelStepA_eq_self_iff_isAlg2StepA`.

## Source correspondence

* `arXiv:2306.06287v1`, Section 3.1 (`alg:1`, Step A1–A2) and Section 3.2 (`eqn-Phi`–`eqn-sigma1`,
  `alg:2`, Step A).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_06287

open MeasureTheory TopologicalSpace FiniteElement Quadrature Set TauCeti AugmentedLagrangian
open scoped NNReal InnerProductSpace

/-! ### Private Core-Pullback Wrapper -/

private structure CoreVec {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (f : V →ₗ[ℝ] W) (hf : Function.Injective f) where
  val : V

private lemma CoreVec.ext {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {f : V →ₗ[ℝ] W} {hf : Function.Injective f}
    {x y : CoreVec f hf} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance instZeroCoreVec {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {f : V →ₗ[ℝ] W} {hf : Function.Injective f} : Zero (CoreVec f hf) := ⟨⟨0⟩⟩

private instance instAddCoreVec {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {f : V →ₗ[ℝ] W} {hf : Function.Injective f} : Add (CoreVec f hf) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

private instance instNegCoreVec {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {f : V →ₗ[ℝ] W} {hf : Function.Injective f} : Neg (CoreVec f hf) := ⟨fun x ↦ ⟨-x.val⟩⟩

private instance instSubCoreVec {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {f : V →ₗ[ℝ] W} {hf : Function.Injective f} : Sub (CoreVec f hf) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

private instance instSMulCoreVec {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {f : V →ₗ[ℝ] W} {hf : Function.Injective f} : SMul ℝ (CoreVec f hf) := ⟨fun c x ↦ ⟨c • x.val⟩⟩

private instance instAddCommGroupCoreVec {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {f : V →ₗ[ℝ] W} {hf : Function.Injective f} : AddCommGroup (CoreVec f hf) where
  add_assoc _ _ _ := CoreVec.ext (add_assoc _ _ _)
  zero_add _ := CoreVec.ext (zero_add _)
  add_zero _ := CoreVec.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := CoreVec.ext (neg_add_cancel _)
  add_comm _ _ := CoreVec.ext (add_comm _ _)
  sub_eq_add_neg _ _ := CoreVec.ext (sub_eq_add_neg _ _)

private instance instModuleCoreVec {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {f : V →ₗ[ℝ] W} {hf : Function.Injective f} : Module ℝ (CoreVec f hf) where
  one_smul _ := CoreVec.ext (one_smul _ _)
  mul_smul _ _ _ := CoreVec.ext (mul_smul _ _ _)
  smul_zero _ := CoreVec.ext (smul_zero _)
  smul_add _ _ _ := CoreVec.ext (smul_add _ _ _)
  add_smul _ _ _ := CoreVec.ext (add_smul _ _ _)
  zero_smul _ := CoreVec.ext (zero_smul _ _)

@[implicit_reducible]
private def coreVecCore {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (f : V →ₗ[ℝ] W) (hf : Function.Injective f) :
    InnerProductSpace.Core ℝ (CoreVec f hf) where
  inner x y := ⟪f x.val, f y.val⟫_ℝ
  conj_inner_symm _ _ := by simp only [starRingEnd_apply, star_trivial, real_inner_comm]
  re_inner_nonneg _ := by simp
  add_left x y z := by
    change ⟪f (x.val + y.val), f z.val⟫_ℝ = ⟪f x.val, f z.val⟫_ℝ + ⟪f y.val, f z.val⟫_ℝ
    rw [map_add, inner_add_left]
  smul_left x y c := by
    change ⟪f (c • x.val), f y.val⟫_ℝ = starRingEnd ℝ c * ⟪f x.val, f y.val⟫_ℝ
    rw [map_smul, real_inner_smul_left, starRingEnd_apply, star_trivial]
  definite x hx := CoreVec.ext (hf (by
    change f x.val = f 0
    rw [map_zero]; exact inner_self_eq_zero.mp hx))

private instance instNormedAddCommGroupCoreVec {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {f : V →ₗ[ℝ] W} {hf : Function.Injective f} :
    NormedAddCommGroup (CoreVec f hf) := (coreVecCore f hf).toNormedAddCommGroup

private instance instInnerProductSpaceCoreVec {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {f : V →ₗ[ℝ] W} {hf : Function.Injective f} :
    InnerProductSpace ℝ (CoreVec f hf) := InnerProductSpace.ofCore (coreVecCore f hf).toCore

private instance instFiniteDimensionalCoreVec {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {f : V →ₗ[ℝ] W} {hf : Function.Injective f} :
    FiniteDimensional ℝ (CoreVec f hf) :=
  FiniteDimensional.of_injective
    { toFun := fun x : CoreVec f hf ↦ f x.val
      map_add' := fun _ _ ↦ map_add f _ _
      map_smul' := fun _ _ ↦ map_smul f _ _ }
    fun _ _ h ↦ CoreVec.ext (hf h)

private instance instCompleteSpaceCoreVec {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {f : V →ₗ[ℝ] W} {hf : Function.Injective f} :
    CompleteSpace (CoreVec f hf) := FiniteDimensional.completeSpace ℝ (CoreVec f hf)

/-! ### Finite-Element `(k + 1)`-Point Evaluation Isometries and Unique Elliptic Solvability -/

/-- `(k + 1)`-point space-time Gauss–Legendre evaluation on `V_h^k`. -/
def evalSpaceTimeFEMGL {d : ℕ} {T : ℝ} {N_T N_s k : ℕ} :
    SpaceTimeFEMFun d T N_T N_s k →ₗ[ℝ] EuclideanSpace ℝ (STNodeIdx d N_T N_s (k + 1)) where
  toFun u := WithLp.toLp 2 (fun idx ↦ u (spaceTimeGLNode T N_T N_s (k + 1) idx))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Injectivity of `(k + 1)`-point Gauss–Legendre evaluation on `V_h^k`. -/
theorem injective_evalSpaceTimeFEMGL {T : ℝ} (hT : 0 < T) {d N_T N_s k : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    Function.Injective
      (evalSpaceTimeFEMGL (d := d) (T := T) (N_T := N_T) (N_s := N_s) (k := k)) := by
  rw [injective_iff_map_eq_zero]; intro u hu
  have h0 : ∀ idx, u.toFun (spaceTimeGLNode T N_T N_s (k + 1) idx) = 0 := fun idx ↦
    congrFun (congrArg WithLp.ofLp hu) idx
  choose p_u hp_mem hp_eq using u.cell_mem_coordPoly
  have hp_sq : ∀ j α, (fun x ↦ (p_u j α x) ^ 2) ∈
      coordPolySubmodule (fun _ : Fin (d + 1) ↦ 2 * (k + 1) - 1) := fun j α ↦ by
    simpa only [sq] using coordPolySubmodule_mono (fun _ ↦ by dsimp; omega)
      (mul_mem_coordPolySubmodule (hp_mem j α) (hp_mem j α))
  have hquad := (spaceTimeGLQuad_eq_integral_of_piecewise_coordPoly hT hNT hNs
    (Nat.le_add_left 1 k) (fun j α x ↦ (p_u j α x) ^ 2) hp_sq
    (fun j α x hx ↦ by
      have hux : u.toFun x = p_u j α x := hp_eq j α hx; change (u.toFun x) ^ 2 = _; rw [hux])).2
  have hsum0 : spaceTimeGLQuad T N_T N_s (k + 1) (fun p ↦ (u.toFun p) ^ 2) = 0 :=
    Finset.sum_eq_zero fun idx _ ↦ by simp [h0 idx]
  rw [hsum0] at hquad; exact u.eq_zero_of_integral_sq_eq_zero hquad.symm

/-- Componentwise `(k + 1)`-point space-time Gauss–Legendre evaluation on `[V_h^k]_0^d`. -/
def evalNormalZeroFEMGL {d : ℕ} {T : ℝ} {N_T N_s k : ℕ} :
    SpaceTimeNormalZeroFEMFun d T N_T N_s k →ₗ[ℝ]
      PiLp 2 (fun _ : Fin d ↦ EuclideanSpace ℝ (STNodeIdx d N_T N_s (k + 1))) where
  toFun σ := WithLp.toLp 2 (fun r ↦ evalSpaceTimeFEMGL (σ.comp r))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Injectivity of `(k + 1)`-point Gauss–Legendre evaluation on `[V_h^k]_0^d`. -/
theorem injective_evalNormalZeroFEMGL {T : ℝ} (hT : 0 < T) {d N_T N_s k : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) :
    Function.Injective
      (evalNormalZeroFEMGL (d := d) (T := T) (N_T := N_T) (N_s := N_s) (k := k)) := by
  intro σ τ h; ext r p
  have hr : evalSpaceTimeFEMGL (σ.comp r) = evalSpaceTimeFEMGL (τ.comp r) :=
    congrFun (congrArg WithLp.ofLp h) r
  rw [injective_evalSpaceTimeFEMGL hT hNT hNs hr]

/-- Finite-dimensional Gram/Lax–Milgram unique solvability for any positive-definite bilinear form
`B(u, v) = ⟪Λ u, Λ v⟫` on a vector space `V` admitting an injective linear map into a
finite-dimensional real inner product space `W`. -/
theorem existsUnique_of_core_isometry {V W H₂ : Type*}
    [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (f : V →ₗ[ℝ] W) (hf : Function.Injective f)
    (Λ : V →ₗ[ℝ] H₂) (B : V → V → ℝ)
    (hinner : ∀ u v, ⟪Λ u, Λ v⟫_ℝ = B u v) (hpos : ∀ {u}, u ≠ 0 → 0 < B u u)
    (rhs : V →ₗ[ℝ] ℝ) : ∃! u : V, ∀ v : V, B u v = rhs v := by
  let Λ' : CoreVec f hf →ₗ[ℝ] H₂ :=
    { toFun := fun x ↦ Λ x.val, map_add' := fun _ _ ↦ map_add Λ _ _,
      map_smul' := fun _ _ ↦ map_smul Λ _ _ }
  let rhs' : CoreVec f hf →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ rhs x.val, map_add' := fun _ _ ↦ map_add rhs _ _,
      map_smul' := fun _ _ ↦ map_smul rhs _ _ }
  have hinj : Function.Injective Λ' := by
    rw [injective_iff_map_eq_zero]; intro x hx; by_contra hne
    have hval : x.val ≠ 0 := fun hv ↦ hne (CoreVec.ext hv)
    have h0 : ⟪Λ x.val, Λ x.val⟫_ℝ = 0 := by
      rw [← inner_zero_left (Λ x.val)]; exact congrArg (⟪·, Λ x.val⟫_ℝ) hx
    rw [hinner] at h0; exact (hpos hval).ne' h0
  obtain ⟨K, hKpos, hKanti⟩ := LinearMap.injective_iff_antilipschitz Λ' |>.mp hinj
  have hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : CoreVec f hf, c * ‖x‖ ≤ ‖Λ' x‖ := by
    refine ⟨(K : ℝ)⁻¹, inv_pos.mpr (NNReal.coe_pos.mpr hKpos), fun x ↦ ?_⟩
    have hd := hKanti.le_mul_dist x 0
    rw [dist_zero_right, map_zero, dist_zero_right] at hd
    rw [inv_mul_le_iff₀ (NNReal.coe_pos.mpr hKpos)]; exact hd
  obtain ⟨x, hx_eq, hx_uniq⟩ :=
    existsUnique_isAlg2StepA (Λ := Λ'.toContinuousLinearMap) rhs'.toContinuousLinearMap zero_lt_one
      hcoerc 0 0
  refine ⟨x.val, fun v ↦ ?_, fun u' hu' ↦ congrArg CoreVec.val (hx_uniq ⟨u'⟩ fun w ↦ ?_)⟩
  · have h1 := hx_eq ⟨v⟩
    simp only [one_mul, smul_zero, sub_self, inner_zero_left, mul_zero, zero_add] at h1
    change ⟪Λ x.val, Λ v⟫_ℝ = rhs v at h1
    rwa [hinner] at h1
  · simp only [one_mul, smul_zero, sub_self, inner_zero_left, mul_zero, zero_add]
    change ⟪Λ u', Λ w.val⟫_ℝ = rhs w.val
    rw [hinner]; exact hu' w.val

/-! ### Sequential Gauss–Seidel Step A Splitting (`alg:1` & `alg:2`) -/

section GaussSeidelStepA
variable {A B H₂ : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- First diagonal subproblem of sequential Gauss–Seidel Step A on `A × B` with fixed `b`. -/
def IsAlg2GaussSeidelFst (Λ₁ : A →L[ℝ] H₂) (Λ₂ : B →L[ℝ] H₂) (ℓ : StrongDual ℝ (A × B))
    (r : ℝ) (u uStar : H₂) (b : B) (aNext : A) : Prop :=
  ∀ α : A, r * ⟪Λ₁ aNext + Λ₂ b, Λ₁ α⟫_ℝ = r * ⟪uStar - r⁻¹ • u, Λ₁ α⟫_ℝ + ℓ (α, 0)

/-- Definitional unfolding of `IsAlg2GaussSeidelFst`. -/
theorem isAlg2GaussSeidelFst_def (Λ₁ : A →L[ℝ] H₂) (Λ₂ : B →L[ℝ] H₂) (ℓ : StrongDual ℝ (A × B))
    (r : ℝ) (u uStar : H₂) (b : B) (aNext : A) :
    IsAlg2GaussSeidelFst Λ₁ Λ₂ ℓ r u uStar b aNext =
      (∀ α : A, r * ⟪Λ₁ aNext + Λ₂ b, Λ₁ α⟫_ℝ = r * ⟪uStar - r⁻¹ • u, Λ₁ α⟫_ℝ + ℓ (α, 0)) := rfl

@[simp, grind =] theorem isAlg2GaussSeidelFst_iff {Λ₁ : A →L[ℝ] H₂} {Λ₂ : B →L[ℝ] H₂}
    {ℓ : StrongDual ℝ (A × B)} {r : ℝ} {u uStar : H₂} {b : B} {aNext : A} :
    IsAlg2GaussSeidelFst Λ₁ Λ₂ ℓ r u uStar b aNext ↔
      IsAlg2StepA Λ₁ (ℓ.comp (ContinuousLinearMap.inl ℝ A B)) r u (uStar - Λ₂ b) aNext := by
  refine forall_congr' fun α ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    inner_add_left, inner_sub_left]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Second diagonal subproblem of sequential Gauss–Seidel Step A on `A × B` with updated
`aNext`. -/
def IsAlg2GaussSeidelSnd (Λ₁ : A →L[ℝ] H₂) (Λ₂ : B →L[ℝ] H₂) (ℓ : StrongDual ℝ (A × B))
    (r : ℝ) (u uStar : H₂) (aNext : A) (bNext : B) : Prop :=
  ∀ β : B, r * ⟪Λ₁ aNext + Λ₂ bNext, Λ₂ β⟫_ℝ = r * ⟪uStar - r⁻¹ • u, Λ₂ β⟫_ℝ + ℓ (0, β)

/-- Definitional unfolding of `IsAlg2GaussSeidelSnd`. -/
theorem isAlg2GaussSeidelSnd_def (Λ₁ : A →L[ℝ] H₂) (Λ₂ : B →L[ℝ] H₂) (ℓ : StrongDual ℝ (A × B))
    (r : ℝ) (u uStar : H₂) (aNext : A) (bNext : B) :
    IsAlg2GaussSeidelSnd Λ₁ Λ₂ ℓ r u uStar aNext bNext =
      (∀ β : B, r * ⟪Λ₁ aNext + Λ₂ bNext, Λ₂ β⟫_ℝ = r * ⟪uStar - r⁻¹ • u, Λ₂ β⟫_ℝ + ℓ (0, β)) :=
  rfl

@[simp, grind =] theorem isAlg2GaussSeidelSnd_iff {Λ₁ : A →L[ℝ] H₂} {Λ₂ : B →L[ℝ] H₂}
    {ℓ : StrongDual ℝ (A × B)} {r : ℝ} {u uStar : H₂} {aNext : A} {bNext : B} :
    IsAlg2GaussSeidelSnd Λ₁ Λ₂ ℓ r u uStar aNext bNext ↔
      IsAlg2StepA Λ₂ (ℓ.comp (ContinuousLinearMap.inr ℝ A B)) r u (uStar - Λ₁ aNext) bNext := by
  refine forall_congr' fun β ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    inner_add_left, inner_sub_left]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Sequential Gauss–Seidel Step A sweep on `A × B`, updating `a` then `b`. -/
def alg2GaussSeidelStepA (Λ₁ : A →L[ℝ] H₂) (Λ₂ : B →L[ℝ] H₂) (ℓ : StrongDual ℝ (A × B))
    (r : ℝ) (u uStar : H₂) (p : A × B) : A × B :=
  let aNext := alg2StepA Λ₁ (ℓ.comp (ContinuousLinearMap.inl ℝ A B)) r u (uStar - Λ₂ p.2)
  (aNext, alg2StepA Λ₂ (ℓ.comp (ContinuousLinearMap.inr ℝ A B)) r u (uStar - Λ₁ aNext))

@[simp, grind =] theorem alg2GaussSeidelStepA_fst (Λ₁ : A →L[ℝ] H₂) (Λ₂ : B →L[ℝ] H₂)
    (ℓ : StrongDual ℝ (A × B)) (r : ℝ) (u uStar : H₂) (p : A × B) :
    (alg2GaussSeidelStepA Λ₁ Λ₂ ℓ r u uStar p).1 =
      alg2StepA Λ₁ (ℓ.comp (ContinuousLinearMap.inl ℝ A B)) r u (uStar - Λ₂ p.2) := rfl

/-- Second coordinate formula for `alg2GaussSeidelStepA`. -/
theorem alg2GaussSeidelStepA_snd (Λ₁ : A →L[ℝ] H₂) (Λ₂ : B →L[ℝ] H₂)
    (ℓ : StrongDual ℝ (A × B)) (r : ℝ) (u uStar : H₂) (p : A × B) :
    (alg2GaussSeidelStepA Λ₁ Λ₂ ℓ r u uStar p).2 =
      alg2StepA Λ₂ (ℓ.comp (ContinuousLinearMap.inr ℝ A B)) r u
        (uStar - Λ₁ (alg2GaussSeidelStepA Λ₁ Λ₂ ℓ r u uStar p).1) := rfl

/-- Joint Step A variational equivalence on `A × B`. -/
theorem isAlg2StepA_iff_isAlg2GaussSeidel (Λ₁ : A →L[ℝ] H₂) (Λ₂ : B →L[ℝ] H₂)
    (ℓ : StrongDual ℝ (A × B)) (r : ℝ) (u uStar : H₂) (p : A × B) :
    IsAlg2StepA (Λ₁.coprod Λ₂) ℓ r u uStar p ↔
      IsAlg2GaussSeidelFst Λ₁ Λ₂ ℓ r u uStar p.2 p.1 ∧
        IsAlg2GaussSeidelSnd Λ₁ Λ₂ ℓ r u uStar p.1 p.2 := by
  constructor
  · intro h; refine ⟨fun α ↦ ?_, fun β ↦ ?_⟩
    · simpa only [ContinuousLinearMap.coprod_apply, map_zero, add_zero] using h (α, 0)
    · simpa only [ContinuousLinearMap.coprod_apply, map_zero, zero_add] using h (0, β)
  · rintro ⟨hfst, hsnd⟩ ψ
    have hℓ : ℓ ψ = ℓ (ψ.1, 0) + ℓ (0, ψ.2) := by rw [← map_add]; congr 1; ext <;> simp
    rw [show (Λ₁.coprod Λ₂) p = Λ₁ p.1 + Λ₂ p.2 from rfl,
      show (Λ₁.coprod Λ₂) ψ = Λ₁ ψ.1 + Λ₂ ψ.2 from rfl,
      inner_add_right, inner_add_right, mul_add, mul_add, hfst ψ.1, hsnd ψ.2, hℓ]; ring

/-- Unique solvability of the first Gauss–Seidel Step A diagonal subproblem. -/
theorem existsUnique_isAlg2GaussSeidelFst [CompleteSpace A] {Λ₁ : A →L[ℝ] H₂} (Λ₂ : B →L[ℝ] H₂)
    (ℓ : StrongDual ℝ (A × B)) {r : ℝ} (hr : 0 < r)
    (hc₁ : ∃ c : ℝ, 0 < c ∧ ∀ a : A, c * ‖a‖ ≤ ‖Λ₁ a‖) (u uStar : H₂) (b : B) :
    ∃! aNext : A, IsAlg2GaussSeidelFst Λ₁ Λ₂ ℓ r u uStar b aNext := by
  simp_rw [isAlg2GaussSeidelFst_iff]
  exact existsUnique_isAlg2StepA (ℓ.comp (ContinuousLinearMap.inl ℝ A B)) hr hc₁ u (uStar - Λ₂ b)

/-- Unique solvability of the second Gauss–Seidel Step A diagonal subproblem. -/
theorem existsUnique_isAlg2GaussSeidelSnd [CompleteSpace B] (Λ₁ : A →L[ℝ] H₂) {Λ₂ : B →L[ℝ] H₂}
    (ℓ : StrongDual ℝ (A × B)) {r : ℝ} (hr : 0 < r)
    (hc₂ : ∃ c : ℝ, 0 < c ∧ ∀ b : B, c * ‖b‖ ≤ ‖Λ₂ b‖) (u uStar : H₂) (aNext : A) :
    ∃! bNext : B, IsAlg2GaussSeidelSnd Λ₁ Λ₂ ℓ r u uStar aNext bNext := by
  simp_rw [isAlg2GaussSeidelSnd_iff]
  exact existsUnique_isAlg2StepA (ℓ.comp (ContinuousLinearMap.inr ℝ A B)) hr hc₂ u
    (uStar - Λ₁ aNext)

/-- Fixed points of `alg2GaussSeidelStepA` coincide with solutions of the joint Step A equation. -/
theorem alg2GaussSeidelStepA_eq_self_iff_isAlg2StepA [CompleteSpace A] [CompleteSpace B]
    {Λ₁ : A →L[ℝ] H₂} {Λ₂ : B →L[ℝ] H₂} (ℓ : StrongDual ℝ (A × B)) {r : ℝ} (hr : 0 < r)
    (hc₁ : ∃ c : ℝ, 0 < c ∧ ∀ a : A, c * ‖a‖ ≤ ‖Λ₁ a‖)
    (hc₂ : ∃ c : ℝ, 0 < c ∧ ∀ b : B, c * ‖b‖ ≤ ‖Λ₂ b‖) (u uStar : H₂) (p : A × B) :
    alg2GaussSeidelStepA Λ₁ Λ₂ ℓ r u uStar p = p ↔
      IsAlg2StepA (Λ₁.coprod Λ₂) ℓ r u uStar p := by
  rw [Prod.ext_iff, alg2GaussSeidelStepA_fst, alg2GaussSeidelStepA_snd, alg2GaussSeidelStepA_fst,
    isAlg2StepA_iff_isAlg2GaussSeidel, eq_comm (a := alg2StepA Λ₁ _ r u _),
    eq_alg2StepA_iff (ℓ.comp (ContinuousLinearMap.inl ℝ A B)) hr hc₁, ← isAlg2GaussSeidelFst_iff]
  have hfix : ∀ (hfst : IsAlg2GaussSeidelFst Λ₁ Λ₂ ℓ r u uStar p.2 p.1),
      alg2StepA Λ₁ (ℓ.comp (ContinuousLinearMap.inl ℝ A B)) r u (uStar - Λ₂ p.2) = p.1 :=
    fun hfst ↦ ((eq_alg2StepA_iff (ℓ.comp (ContinuousLinearMap.inl ℝ A B)) hr hc₁ u
      (uStar - Λ₂ p.2) p.1).2 (isAlg2GaussSeidelFst_iff.1 hfst)).symm
  constructor
  · rintro ⟨hfst, hsnd⟩
    rw [hfix hfst, eq_comm, eq_alg2StepA_iff (ℓ.comp (ContinuousLinearMap.inr ℝ A B)) hr hc₂,
      ← isAlg2GaussSeidelSnd_iff] at hsnd; exact ⟨hfst, hsnd⟩
  · rintro ⟨hfst, hsnd⟩; refine ⟨hfst, ?_⟩
    rw [hfix hfst, eq_comm, eq_alg2StepA_iff (ℓ.comp (ContinuousLinearMap.inr ℝ A B)) hr hc₂,
      ← isAlg2GaussSeidelSnd_iff]; exact hsnd

end GaussSeidelStepA

end Papers.arxiv_2306_06287

end

end
