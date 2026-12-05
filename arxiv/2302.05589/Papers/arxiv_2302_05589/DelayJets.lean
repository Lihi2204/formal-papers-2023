module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir A. Dorodnitsyn, Roman V. Kozlov,
   Sergey V. Meleshko, "Lagrangian formalism and Noether-type theorems for second-order delay
   ODEs", arXiv:2302.05589 (arXiv:2302.05589v1), https://arxiv.org/abs/2302.05589v1, DOI:
   https://doi.org/10.1088/1751-8121/ace5f6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.JetBundle.OdeSymmetry

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Planar Point Prolongations, Two-Delay DODEs, and the Method of Steps

Planar point vector fields, prolongations, Lie brackets, second-order two-delay ordinary
differential equations (DODEs) with constant delay `τ`, and the method of steps across `[t_n,
t_{n+1}]`, bridged to `PointVectorField 1` in
`PaperLib.Geometry.Manifold.JetBundle.OdeSymmetry`.

## Main declarations

- **Planar point vector fields and prolongations**: `PlanarVectorField`,
  `PlanarVectorField.toPointVectorField`, `planarPartialT`, `planarPartialU`,
  `planarTotalDeriv1`, `planarTotalDeriv2`, `hasDerivAt_comp_planarCurve`,
  `PlanarVectorField.prolong1`, `PlanarVectorField.prolong2`,
  `PlanarVectorField.actionPlanar`, `PlanarVectorField.lieBracket`.
- **Two-delay second-order DODEs and method of steps**: `twoDelayJet2`,
  `IsTwoDelayDodeSolutionOn`, `dodePartialAmm`, `dodePartialVmm`, `dodePartialUmm`,
  `IsGenuineTwoDelayDode`, `stepInterval`, `AgreesUpToJet2On`, `reducedStepRhs`,
  `isTwoDelayDodeSolutionOn_Ioo_iff_reduced`, `isTwoDelayDodeSolutionOn_Icc_iff_reduced`,
  `isTwoDelayDodeSolutionOn_stepInterval_iff_reduced`.

## Source correspondence

All results are proved under standard Lean axioms. Read against
`main.tex` (`arXiv:2302.05589v1`):

- `\label{DODE1}`: `twoDelayJet2`, `IsTwoDelayDodeSolutionOn`.
- `\label{FDODE}`: `dodePartialUmm`, `dodePartialVmm`, `dodePartialAmm`, `IsGenuineTwoDelayDode`.
- `\label{initialvalues}`: `AgreesUpToJet2On`, `agreesUpToJet2On_Icc_of_differentiableAt`.
- `\label{DODE2}`: `reducedStepRhs`, `isTwoDelayDodeSolutionOn_Ioo_iff_reduced`,
  `isTwoDelayDodeSolutionOn_Icc_iff_reduced`.
- `\label{intervals}`: `stepInterval`, `isTwoDelayDodeSolutionOn_stepInterval_iff_reduced`.
- `\label{operator1}`: `PlanarVectorField`, `PlanarVectorField.toPointVectorField`.
- `\label{operator2}`: `PlanarVectorField.prolong1`, `PlanarVectorField.prolong2`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Manifold Set Topology

namespace Papers.arxiv_2302_05589

/-! ### Private calculus and linear-equivalence helpers -/
section PrivateHelpers

private theorem fderiv_const_mul_field {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : E → ℝ) (z : E) : fderiv ℝ (fun p ↦ c * f p) z = c • fderiv ℝ f z := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hf : DifferentiableAt ℝ f z
    · exact (hf.hasFDerivAt.const_mul c).fderiv
    · have hcf : ¬ DifferentiableAt ℝ (fun p ↦ c * f p) z := fun h ↦
        hf ((funext fun p ↦ by field_simp : (fun p ↦ c⁻¹ * (c * f p)) = f) ▸ h.const_mul c⁻¹)
      rw [fderiv_zero_of_not_differentiableAt hcf, fderiv_zero_of_not_differentiableAt hf,
        smul_zero]

private theorem fderiv_comp_cle {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (g : F → ℝ) (x : E) :
    fderiv ℝ (fun y ↦ g (e y)) x = (fderiv ℝ g (e x)).comp (e : E →L[ℝ] F) := by
  by_cases hg : DifferentiableAt ℝ g (e x)
  · exact (hg.hasFDerivAt.comp x e.hasFDerivAt).fderiv
  · have hge : ¬ DifferentiableAt ℝ (fun y ↦ g (e y)) x := fun h ↦
      hg (by
        have hc : DifferentiableAt ℝ ((fun y ↦ g (e y)) ∘ e.symm) (e x) :=
          DifferentiableAt.comp (e x) (by simpa using h) e.symm.differentiableAt
        simpa [Function.comp_def] using hc)
    rw [fderiv_zero_of_not_differentiableAt hge, fderiv_zero_of_not_differentiableAt hg]
    ext; simp

private def fin1ToRealCLE : (Fin 1 → ℝ) ≃L[ℝ] ℝ where
  toLinearEquiv := LinearEquiv.funUnique (Fin 1) ℝ ℝ
  continuous_toFun := continuous_apply 0
  continuous_invFun := continuous_pi fun _ ↦ continuous_id

private def baseFin1CLE : (ℝ × (Fin 1 → ℝ)) ≃L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr fin1ToRealCLE

private def jet1Fin1CLE : (ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ)) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (fin1ToRealCLE.prodCongr fin1ToRealCLE)

private theorem deriv_slice_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {γ : ℝ → E} {q e : E} {s : ℝ} (hF : DifferentiableAt ℝ F q)
    (hγ : HasDerivAt γ e s) (hq : γ s = q) :
    deriv (fun r ↦ F (γ r)) s = fderiv ℝ F q e :=
  (hF.hasFDerivAt.comp_hasDerivAt_of_eq s hγ hq.symm).deriv

end PrivateHelpers

/-! ### 1. Planar point vector fields and bridge to `OdeSymmetry` -/

/-- A planar point vector field `X = ξ(t, u) ∂_t + η(t, u) ∂_u` on `ℝ × ℝ`. -/
@[ext] structure PlanarVectorField where
  /-- Infinitesimal generator component `ξ(t, u)` along the time variable `t : ℝ`. -/
  xi : ℝ → ℝ → ℝ
  /-- Infinitesimal generator component `η(t, u)` along the state variable `u : ℝ`. -/
  eta : ℝ → ℝ → ℝ

namespace PlanarVectorField

/-- Zero planar point vector field. -/
instance instZero : Zero PlanarVectorField := ⟨⟨0, 0⟩⟩

/-- Pointwise addition of planar point vector fields. -/
instance instAdd : Add PlanarVectorField := ⟨fun X Y ↦ ⟨X.xi + Y.xi, X.eta + Y.eta⟩⟩

/-- Pointwise negation of planar point vector fields. -/
instance instNeg : Neg PlanarVectorField := ⟨fun X ↦ ⟨-X.xi, -X.eta⟩⟩

/-- Pointwise subtraction of planar point vector fields. -/
instance instSub : Sub PlanarVectorField := ⟨fun X Y ↦ ⟨X.xi - Y.xi, X.eta - Y.eta⟩⟩

/-- Pointwise scalar multiplication of planar point vector fields over `ℝ`. -/
instance instSMul : SMul ℝ PlanarVectorField := ⟨fun c X ↦ ⟨c • X.xi, c • X.eta⟩⟩

section AlgebraicSimp
variable (c : ℝ) (X Y : PlanarVectorField) (t u : ℝ)

@[simp] lemma zero_xi : (0 : PlanarVectorField).xi t u = 0 := rfl
@[simp] lemma zero_eta : (0 : PlanarVectorField).eta t u = 0 := rfl
@[simp] lemma add_xi : (X + Y).xi t u = X.xi t u + Y.xi t u := rfl
@[simp] lemma add_eta : (X + Y).eta t u = X.eta t u + Y.eta t u := rfl
@[simp] lemma neg_xi : (-X).xi t u = -X.xi t u := rfl
@[simp] lemma neg_eta : (-X).eta t u = -X.eta t u := rfl
@[simp] lemma sub_xi : (X - Y).xi t u = X.xi t u - Y.xi t u := rfl
@[simp] lemma sub_eta : (X - Y).eta t u = X.eta t u - Y.eta t u := rfl
@[simp] lemma smul_xi : (c • X).xi t u = c * X.xi t u := rfl
@[simp] lemma smul_eta : (c • X).eta t u = c * X.eta t u := rfl

end AlgebraicSimp

/-- Pointwise additive commutative group structure on `PlanarVectorField`. -/
instance instAddCommGroup : AddCommGroup PlanarVectorField where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

/-- Pointwise `ℝ`-module structure on `PlanarVectorField`. -/
instance instModule : Module ℝ PlanarVectorField where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

@[simp] lemma sum_xi {ι : Type*} (s : Finset ι) (f : ι → PlanarVectorField) (t u : ℝ) :
    (∑ i ∈ s, f i).xi t u = ∑ i ∈ s, (f i).xi t u := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => simp [Finset.sum_cons, ih]

@[simp] lemma sum_eta {ι : Type*} (s : Finset ι) (f : ι → PlanarVectorField) (t u : ℝ) :
    (∑ i ∈ s, f i).eta t u = ∑ i ∈ s, (f i).eta t u := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => simp [Finset.sum_cons, ih]

/-- Time-translation generator `∂_t`. -/
def paramTrans : PlanarVectorField := ⟨fun _ _ ↦ 1, fun _ _ ↦ 0⟩

/-- Time-scaling generator `t ∂_t`. -/
def paramScale : PlanarVectorField := ⟨fun t _ ↦ t, fun _ _ ↦ 0⟩

/-- State-translation generator `∂_u`. -/
def stateTrans : PlanarVectorField := ⟨fun _ _ ↦ 0, fun _ _ ↦ 1⟩

/-- State-scaling generator `u ∂_u`. -/
def stateScale : PlanarVectorField := ⟨fun _ _ ↦ 0, fun _ u ↦ u⟩

/-- Evolutionary (vertical) generator `f(t, u) ∂_u` with vanishing time component `ξ = 0`. -/
def vertical (f : ℝ → ℝ → ℝ) : PlanarVectorField := ⟨fun _ _ ↦ 0, f⟩

/-- Purely temporal generator `g(t) ∂_t` with vanishing state component `η = 0`. -/
def temporal (g : ℝ → ℝ) : PlanarVectorField := ⟨fun t _ ↦ g t, fun _ _ ↦ 0⟩

section GeneratorSimp
variable (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (t u : ℝ)

lemma paramTrans_def : paramTrans = ⟨fun _ _ ↦ 1, fun _ _ ↦ 0⟩ := rfl
lemma paramScale_def : paramScale = ⟨fun s _ ↦ s, fun _ _ ↦ 0⟩ := rfl
lemma stateTrans_def : stateTrans = ⟨fun _ _ ↦ 0, fun _ _ ↦ 1⟩ := rfl
lemma stateScale_def : stateScale = ⟨fun _ _ ↦ 0, fun _ w ↦ w⟩ := rfl
lemma vertical_def : vertical f = ⟨fun _ _ ↦ 0, f⟩ := rfl
lemma temporal_def : temporal g = ⟨fun s _ ↦ g s, fun _ _ ↦ 0⟩ := rfl

@[simp] lemma paramTrans_xi : paramTrans.xi t u = 1 := rfl
@[simp] lemma paramTrans_eta : paramTrans.eta t u = 0 := rfl
@[simp] lemma paramScale_xi : paramScale.xi t u = t := rfl
@[simp] lemma paramScale_eta : paramScale.eta t u = 0 := rfl
@[simp] lemma stateTrans_xi : stateTrans.xi t u = 0 := rfl
@[simp] lemma stateTrans_eta : stateTrans.eta t u = 1 := rfl
@[simp] lemma stateScale_xi : stateScale.xi t u = 0 := rfl
@[simp] lemma stateScale_eta : stateScale.eta t u = u := rfl
@[simp] lemma vertical_xi : (vertical f).xi t u = 0 := rfl
@[simp] lemma vertical_eta : (vertical f).eta t u = f t u := rfl
@[simp] lemma temporal_xi : (temporal g).xi t u = g t := rfl
@[simp] lemma temporal_eta : (temporal g).eta t u = 0 := rfl

end GeneratorSimp

/-- Canonical `ℝ`-linear equivalence identifying `PlanarVectorField` with `PointVectorField 1`. -/
def toPointVectorField : PlanarVectorField ≃ₗ[ℝ] PointVectorField 1 where
  toFun X := ⟨fun s x ↦ X.xi s (x 0), fun s x _ ↦ X.eta s (x 0)⟩
  invFun Y := ⟨fun t u ↦ Y.xi t (fun _ ↦ u), fun t u ↦ Y.eta t (fun _ ↦ u) 0⟩
  left_inv X := by ext <;> rfl
  right_inv Y := by
    ext s x i
    · have hx : (fun _ : Fin 1 ↦ x 0) = x := funext fun j ↦ by rw [Fin.eq_zero j]
      simp [hx]
    · rw [Fin.eq_zero i]
      have hx : (fun _ : Fin 1 ↦ x 0) = x := funext fun j ↦ by rw [Fin.eq_zero j]
      simp [hx]
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl

@[simp] lemma toPointVectorField_apply_xi (X : PlanarVectorField) (s : ℝ) (x : Fin 1 → ℝ) :
    (toPointVectorField X).xi s x = X.xi s (x 0) := rfl

@[simp] lemma toPointVectorField_apply_eta (X : PlanarVectorField) (s : ℝ) (x : Fin 1 → ℝ)
    (i : Fin 1) : (toPointVectorField X).eta s x i = X.eta s (x 0) := rfl

@[simp] lemma toPointVectorField_symm_apply_xi (Y : PointVectorField 1) (t u : ℝ) :
    (toPointVectorField.symm Y).xi t u = Y.xi t (fun _ ↦ u) := rfl

@[simp] lemma toPointVectorField_symm_apply_eta (Y : PointVectorField 1) (t u : ℝ) :
    (toPointVectorField.symm Y).eta t u = Y.eta t (fun _ ↦ u) 0 := rfl

@[simp] lemma toPointVectorField_paramTrans :
    toPointVectorField paramTrans = PointVectorField.paramTrans 1 := by
  ext s x i <;> simp

@[simp] lemma toPointVectorField_paramScale :
    toPointVectorField paramScale = PointVectorField.paramScale 1 := by
  ext s x i <;> simp

@[simp] lemma toPointVectorField_stateTrans :
    toPointVectorField stateTrans = PointVectorField.coordBasis 0 := by
  ext s x i
  · simp
  · rw [Fin.eq_zero i]; simp

end PlanarVectorField

/-! ### Planar partial derivatives, total derivatives, prolongations, and Lie bracket -/

/-- Partial derivative `∂_t F(t, u)` of a planar function `F : ℝ × ℝ → ℝ`. -/
noncomputable def planarPartialT (F : ℝ × ℝ → ℝ) (t u : ℝ) : ℝ :=
  deriv (fun s ↦ F (s, u)) t

/-- Partial derivative `∂_u F(t, u)` of a planar function `F : ℝ × ℝ → ℝ`. -/
noncomputable def planarPartialU (F : ℝ × ℝ → ℝ) (t u : ℝ) : ℝ :=
  deriv (fun w ↦ F (t, w)) u

/-- First-order planar total derivative `D F(t, u, v) = dF_{(t, u)}(1, v)`. -/
noncomputable def planarTotalDeriv1 (F : ℝ × ℝ → ℝ) (t u v : ℝ) : ℝ :=
  fderiv ℝ F (t, u) (1, v)

/-- Second-order planar total derivative `D H(t, u, v, a) = dH_{(t, u, v)}(1, v, a)`. -/
noncomputable def planarTotalDeriv2 (H : ℝ × ℝ × ℝ → ℝ) (t u v a : ℝ) : ℝ :=
  fderiv ℝ H (t, u, v) (1, v, a)

section PlanarCalculus
variable (c : ℝ) (F G : ℝ × ℝ → ℝ) (H : ℝ × ℝ × ℝ → ℝ) (t u v a : ℝ)

lemma planarPartialT_def : planarPartialT F t u = deriv (fun s ↦ F (s, u)) t := rfl
lemma planarPartialU_def : planarPartialU F t u = deriv (fun w ↦ F (t, w)) u := rfl
lemma planarTotalDeriv1_def : planarTotalDeriv1 F t u v = fderiv ℝ F (t, u) (1, v) := rfl
lemma planarTotalDeriv2_def : planarTotalDeriv2 H t u v a = fderiv ℝ H (t, u, v) (1, v, a) := rfl

@[simp] lemma planarPartialT_zero : planarPartialT 0 t u = 0 := by simp [planarPartialT_def]
@[simp] lemma planarPartialT_const : planarPartialT (fun _ ↦ c) t u = 0 := by
  simp [planarPartialT_def]
@[simp] lemma planarPartialT_neg :
    planarPartialT (fun p ↦ -F p) t u = -planarPartialT F t u := deriv.neg
@[simp] lemma planarPartialT_smul :
    planarPartialT (fun p ↦ c * F p) t u = c * planarPartialT F t u := deriv_const_mul_field c

@[simp] lemma planarPartialU_zero : planarPartialU 0 t u = 0 := by simp [planarPartialU_def]
@[simp] lemma planarPartialU_const : planarPartialU (fun _ ↦ c) t u = 0 := by
  simp [planarPartialU_def]
@[simp] lemma planarPartialU_neg :
    planarPartialU (fun p ↦ -F p) t u = -planarPartialU F t u := deriv.neg
@[simp] lemma planarPartialU_smul :
    planarPartialU (fun p ↦ c * F p) t u = c * planarPartialU F t u := deriv_const_mul_field c

@[simp] lemma planarTotalDeriv1_zero : planarTotalDeriv1 0 t u v = 0 := by
  simp [planarTotalDeriv1_def]
@[simp] lemma planarTotalDeriv1_const : planarTotalDeriv1 (fun _ ↦ c) t u v = 0 := by
  simp [planarTotalDeriv1_def]
@[simp] lemma planarTotalDeriv1_smul :
    planarTotalDeriv1 (fun p ↦ c * F p) t u v = c * planarTotalDeriv1 F t u v := by
  simp [planarTotalDeriv1_def, fderiv_const_mul_field]

@[simp] lemma planarTotalDeriv2_zero : planarTotalDeriv2 0 t u v a = 0 := by
  simp [planarTotalDeriv2_def]
@[simp] lemma planarTotalDeriv2_const : planarTotalDeriv2 (fun _ ↦ c) t u v a = 0 := by
  simp [planarTotalDeriv2_def]
@[simp] lemma planarTotalDeriv2_smul :
    planarTotalDeriv2 (fun q ↦ c * H q) t u v a = c * planarTotalDeriv2 H t u v a := by
  simp [planarTotalDeriv2_def, fderiv_const_mul_field]

/-- Unconditional bridge from `planarTotalDeriv1` to `OdeSymmetry.totalDeriv1` on `m = 1`. -/
theorem planarTotalDeriv1_eq_totalDeriv1 :
    planarTotalDeriv1 F t u v =
      totalDeriv1 (fun p : ℝ × (Fin 1 → ℝ) ↦ F (p.1, p.2 0)) t (fun _ ↦ u) (fun _ ↦ v) := by
  rw [planarTotalDeriv1_def, totalDeriv1_def]
  have h := fderiv_comp_cle baseFin1CLE F (t, fun _ ↦ u)
  exact (congrArg (· (1, fun _ ↦ v)) h).symm

/-- Unconditional bridge from `planarTotalDeriv2` to `OdeSymmetry.totalDeriv2` on `m = 1`. -/
theorem planarTotalDeriv2_eq_totalDeriv2 :
    planarTotalDeriv2 H t u v a =
      totalDeriv2 (fun q : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ H (q.1, q.2.1 0, q.2.2 0))
        t (fun _ ↦ u) (fun _ ↦ v) (fun _ ↦ a) := by
  rw [planarTotalDeriv2_def, totalDeriv2_def]
  have h := fderiv_comp_cle jet1Fin1CLE H (t, (fun _ ↦ u), (fun _ ↦ v))
  exact (congrArg (· (1, (fun _ ↦ v), (fun _ ↦ a))) h).symm

end PlanarCalculus

section PlanarFDeriv
variable {F G : ℝ × ℝ → ℝ} {t u v : ℝ}

lemma planarPartialT_eq_fderiv (hF : DifferentiableAt ℝ F (t, u)) :
    planarPartialT F t u = fderiv ℝ F (t, u) (1, 0) :=
  deriv_slice_eq_fderiv hF ((hasDerivAt_id t).prodMk (hasDerivAt_const t u)) rfl

lemma planarPartialU_eq_fderiv (hF : DifferentiableAt ℝ F (t, u)) :
    planarPartialU F t u = fderiv ℝ F (t, u) (0, 1) :=
  deriv_slice_eq_fderiv hF ((hasDerivAt_const u t).prodMk (hasDerivAt_id u)) rfl

/-- Coordinate expansion of the Fréchet derivative of `F : ℝ × ℝ → ℝ`. -/
theorem fderiv_planar_eq (hF : DifferentiableAt ℝ F (t, u)) (δt δu : ℝ) :
    fderiv ℝ F (t, u) (δt, δu) = planarPartialT F t u * δt + planarPartialU F t u * δu := by
  have hd : (δt, δu) = δt • ((1 : ℝ), (0 : ℝ)) + δu • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hd]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    planarPartialT_eq_fderiv hF, planarPartialU_eq_fderiv hF]
  ring

/-- Coordinate expansion `D(F)(t, u, v) = F_t(t, u) + v F_u(t, u)` for differentiable `F`. -/
theorem planarTotalDeriv1_eq (hF : DifferentiableAt ℝ F (t, u)) :
    planarTotalDeriv1 F t u v = planarPartialT F t u + v * planarPartialU F t u := by
  rw [planarTotalDeriv1_def, fderiv_planar_eq hF]; ring

lemma planarTotalDeriv1_add (hF : DifferentiableAt ℝ F (t, u))
    (hG : DifferentiableAt ℝ G (t, u)) :
    planarTotalDeriv1 (fun p ↦ F p + G p) t u v =
      planarTotalDeriv1 F t u v + planarTotalDeriv1 G t u v := by
  rw [planarTotalDeriv1_def, fderiv_fun_add hF hG, add_apply]; rfl

lemma planarTotalDeriv1_sub (hF : DifferentiableAt ℝ F (t, u))
    (hG : DifferentiableAt ℝ G (t, u)) :
    planarTotalDeriv1 (fun p ↦ F p - G p) t u v =
      planarTotalDeriv1 F t u v - planarTotalDeriv1 G t u v := by
  rw [planarTotalDeriv1_def, fderiv_fun_sub hF hG, sub_apply]; rfl

/-- Chain rule differentiating `s ↦ F (s, γ s)` along a differentiable curve `γ : ℝ → ℝ`. -/
theorem hasDerivAt_comp_planarCurve {γ : ℝ → ℝ} (hF : DifferentiableAt ℝ F (t, γ t))
    (hγ : DifferentiableAt ℝ γ t) :
    HasDerivAt (fun s ↦ F (s, γ s)) (planarTotalDeriv1 F t (γ t) (deriv γ t)) t := by
  have hc : HasDerivAt (fun s : ℝ ↦ (s, γ s)) (1, deriv γ t) t :=
    (hasDerivAt_id t).prodMk hγ.hasDerivAt
  simpa [Function.comp_def, planarTotalDeriv1_def] using hF.hasFDerivAt.comp_hasDerivAt t hc

end PlanarFDeriv

namespace PlanarVectorField

/-- First prolongation coefficient `η^{[1]}(t, u, v) = D(η)(t, u, v) - v D(ξ)(t, u, v)`. -/
noncomputable def prolong1 (X : PlanarVectorField) (t u v : ℝ) : ℝ :=
  planarTotalDeriv1 (fun p ↦ X.eta p.1 p.2) t u v -
    v * planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t u v

/-- Second prolongation coefficient `η^{[2]}(t, u, v, a) = D(η^{[1]})(t, u, v, a) - a D(ξ)`. -/
noncomputable def prolong2 (X : PlanarVectorField) (t u v a : ℝ) : ℝ :=
  planarTotalDeriv2 (fun q ↦ X.prolong1 q.1 q.2.1 q.2.2) t u v a -
    a * planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t u v

/-- Directional derivative `X(F)(t, u) = dF_{(t, u)}(ξ(t, u), η(t, u))` on planar functions. -/
noncomputable def actionPlanar (X : PlanarVectorField) (F : ℝ × ℝ → ℝ) (t u : ℝ) : ℝ :=
  fderiv ℝ F (t, u) (X.xi t u, X.eta t u)

/-- Lie bracket `[X, Y]` of two planar point vector fields. -/
noncomputable def lieBracket (X Y : PlanarVectorField) : PlanarVectorField where
  xi t u := X.actionPlanar (fun p ↦ Y.xi p.1 p.2) t u -
    Y.actionPlanar (fun p ↦ X.xi p.1 p.2) t u
  eta t u := X.actionPlanar (fun p ↦ Y.eta p.1 p.2) t u -
    Y.actionPlanar (fun p ↦ X.eta p.1 p.2) t u

section ProlongAndBracketAPI
variable (c : ℝ) (X Y : PlanarVectorField) (F : ℝ × ℝ → ℝ) (t u v a : ℝ)

lemma prolong1_def : X.prolong1 t u v = planarTotalDeriv1 (fun p ↦ X.eta p.1 p.2) t u v -
    v * planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t u v := rfl

lemma prolong2_def : X.prolong2 t u v a =
    planarTotalDeriv2 (fun q ↦ X.prolong1 q.1 q.2.1 q.2.2) t u v a -
      a * planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t u v := rfl

lemma actionPlanar_def : X.actionPlanar F t u = fderiv ℝ F (t, u) (X.xi t u, X.eta t u) := rfl

@[simp] lemma lieBracket_xi : (X.lieBracket Y).xi t u =
    X.actionPlanar (fun p ↦ Y.xi p.1 p.2) t u - Y.actionPlanar (fun p ↦ X.xi p.1 p.2) t u := rfl

@[simp] lemma lieBracket_eta : (X.lieBracket Y).eta t u =
    X.actionPlanar (fun p ↦ Y.eta p.1 p.2) t u - Y.actionPlanar (fun p ↦ X.eta p.1 p.2) t u := rfl

/-- Exact bridge from `PlanarVectorField.prolong1` to `PointVectorField.prolong1Coeff`. -/
theorem prolong1_eq_prolong1Coeff :
    X.prolong1 t u v =
      (toPointVectorField X).prolong1Coeff t (fun _ ↦ u) (fun _ ↦ v) 0 := by
  rw [prolong1_def, PointVectorField.prolong1Coeff_def,
    planarTotalDeriv1_eq_totalDeriv1, planarTotalDeriv1_eq_totalDeriv1]
  rfl

/-- Exact bridge from `PlanarVectorField.prolong2` to `PointVectorField.prolong2Coeff`. -/
theorem prolong2_eq_prolong2Coeff :
    X.prolong2 t u v a =
      (toPointVectorField X).prolong2Coeff t (fun _ ↦ u) (fun _ ↦ v) (fun _ ↦ a) 0 := by
  rw [prolong2_def, PointVectorField.prolong2Coeff_def,
    planarTotalDeriv2_eq_totalDeriv2, planarTotalDeriv1_eq_totalDeriv1]
  have hfn : (fun q : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ X.prolong1 q.1 (q.2.1 0) (q.2.2 0)) =
      fun q ↦ (toPointVectorField X).prolong1Coeff q.1 q.2.1 q.2.2 0 := by
    ext q
    rw [prolong1_eq_prolong1Coeff]
    have h1 : (fun _ : Fin 1 ↦ q.2.1 0) = q.2.1 := by ext i; rw [Fin.eq_zero i]
    have h2 : (fun _ : Fin 1 ↦ q.2.2 0) = q.2.2 := by ext i; rw [Fin.eq_zero i]
    rw [h1, h2]
  rw [hfn]; rfl

/-- Exact bridge from `PlanarVectorField.actionPlanar` to `PointVectorField.actionBase`. -/
theorem actionPlanar_eq_actionBase :
    X.actionPlanar F t u =
      (toPointVectorField X).actionBase (fun p ↦ F (p.1, p.2 0)) t (fun _ ↦ u) := by
  rw [actionPlanar_def, PointVectorField.actionBase_def]
  have h := fderiv_comp_cle baseFin1CLE F (t, fun _ ↦ u)
  exact (congrArg (· (X.xi t u, fun _ ↦ X.eta t u)) h).symm

/-- `toPointVectorField` intertwines `lieBracket` on `PlanarVectorField` and `PointVectorField
1`. -/
theorem toPointVectorField_lieBracket :
    toPointVectorField (X.lieBracket Y) =
      (toPointVectorField X).lieBracket (toPointVectorField Y) := by
  ext s x i
  · have hx : (fun _ : Fin 1 ↦ x 0) = x := by ext j; rw [Fin.eq_zero j]
    simp only [toPointVectorField_apply_xi, lieBracket_xi, PointVectorField.lieBracket_xi,
      actionPlanar_eq_actionBase, hx]
  · rw [Fin.eq_zero i]
    have hx : (fun _ : Fin 1 ↦ x 0) = x := by ext j; rw [Fin.eq_zero j]
    simp only [toPointVectorField_apply_eta, lieBracket_eta, PointVectorField.lieBracket_eta,
      actionPlanar_eq_actionBase, hx]

/-- Skew-symmetry of the planar Lie bracket: `[X, Y] = -[Y, X]`. -/
theorem lieBracket_skew : X.lieBracket Y = -(Y.lieBracket X) := by
  ext t u <;> simp [neg_sub]

/-- Self-commutation of any planar point vector field: `[X, X] = 0`. -/
@[simp] theorem lieBracket_self : X.lieBracket X = 0 := by
  ext t u <;> simp

@[simp] lemma prolong1_zero : (0 : PlanarVectorField).prolong1 t u v = 0 := by
  rw [prolong1_eq_prolong1Coeff, map_zero, PointVectorField.prolong1Coeff_zero]

@[simp] lemma prolong1_smul : (c • X).prolong1 t u v = c * X.prolong1 t u v := by
  rw [prolong1_eq_prolong1Coeff, map_smul, PointVectorField.prolong1Coeff_smul,
    ← prolong1_eq_prolong1Coeff]

@[simp] lemma prolong1_paramTrans : paramTrans.prolong1 t u v = 0 := by
  rw [prolong1_eq_prolong1Coeff, toPointVectorField_paramTrans,
    PointVectorField.prolong1Coeff_paramTrans]

@[simp] lemma prolong1_paramScale : paramScale.prolong1 t u v = -v := by
  rw [prolong1_eq_prolong1Coeff, toPointVectorField_paramScale,
    PointVectorField.prolong1Coeff_paramScale]

@[simp] lemma prolong1_stateTrans : stateTrans.prolong1 t u v = 0 := by
  rw [prolong1_eq_prolong1Coeff, toPointVectorField_stateTrans,
    PointVectorField.prolong1Coeff_coordBasis]

@[simp] lemma prolong1_stateScale : stateScale.prolong1 t u v = v := by
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (t, u) :=
    hasFDerivAt_snd
  simp [prolong1_def, planarTotalDeriv1_def, hsnd.fderiv]

@[simp] lemma prolong2_zero : (0 : PlanarVectorField).prolong2 t u v a = 0 := by
  rw [prolong2_eq_prolong2Coeff, map_zero, PointVectorField.prolong2Coeff_zero]

@[simp] lemma prolong2_smul : (c • X).prolong2 t u v a = c * X.prolong2 t u v a := by
  rw [prolong2_eq_prolong2Coeff, map_smul, PointVectorField.prolong2Coeff_smul,
    ← prolong2_eq_prolong2Coeff]

@[simp] lemma prolong2_paramTrans : paramTrans.prolong2 t u v a = 0 := by
  rw [prolong2_eq_prolong2Coeff, toPointVectorField_paramTrans,
    PointVectorField.prolong2Coeff_paramTrans]

@[simp] lemma prolong2_paramScale : paramScale.prolong2 t u v a = -2 * a := by
  rw [prolong2_eq_prolong2Coeff, toPointVectorField_paramScale,
    PointVectorField.prolong2Coeff_paramScale]

@[simp] lemma prolong2_stateTrans : stateTrans.prolong2 t u v a = 0 := by
  rw [prolong2_eq_prolong2Coeff, toPointVectorField_stateTrans,
    PointVectorField.prolong2Coeff_coordBasis]

@[simp] lemma prolong2_stateScale : stateScale.prolong2 t u v a = a := by
  have hv : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (t, u, v) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  simp [prolong2_def, planarTotalDeriv2_def, hv.fderiv]

/-- Coordinate expansion of `actionPlanar` for differentiable `F`. -/
theorem actionPlanar_eq {F : ℝ × ℝ → ℝ} (hF : DifferentiableAt ℝ F (t, u)) :
    X.actionPlanar F t u =
      X.xi t u * planarPartialT F t u + X.eta t u * planarPartialU F t u := by
  rw [actionPlanar_def, fderiv_planar_eq hF]; ring

/-- Coordinate expansion of `prolong1` for differentiable `ξ` and `η`. -/
theorem prolong1_eq (hxi : DifferentiableAt ℝ (fun p ↦ X.xi p.1 p.2) (t, u))
    (heta : DifferentiableAt ℝ (fun p ↦ X.eta p.1 p.2) (t, u)) :
    X.prolong1 t u v = planarPartialT (fun p ↦ X.eta p.1 p.2) t u +
      v * (planarPartialU (fun p ↦ X.eta p.1 p.2) t u -
        planarPartialT (fun p ↦ X.xi p.1 p.2) t u) -
      v ^ 2 * planarPartialU (fun p ↦ X.xi p.1 p.2) t u := by
  rw [prolong1_def, planarTotalDeriv1_eq heta, planarTotalDeriv1_eq hxi]; ring

end ProlongAndBracketAPI

end PlanarVectorField

/-! ### 2. Two-delay DODEs and the method of steps (`\label{DODE1}`–`\label{intervals}`) -/

/-- Second-order two-delay jet `(u''^{--}, u''^-, u'^-, u', u'^{--}, u^-, u, u^{--}, t, t^-,
t^{--})` matching the 11-slot argument order of `F`. -/
noncomputable def twoDelayJet2 (u : ℝ → ℝ) (τ t : ℝ) :
    ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (deriv (deriv u) (t - 2 * τ), deriv (deriv u) (t - τ),
   deriv u (t - τ), deriv u t, deriv u (t - 2 * τ),
   u (t - τ), u t, u (t - 2 * τ),
   t, t - τ, t - 2 * τ)

lemma twoDelayJet2_def (u : ℝ → ℝ) (τ t : ℝ) :
    twoDelayJet2 u τ t =
      (deriv (deriv u) (t - 2 * τ), deriv (deriv u) (t - τ),
       deriv u (t - τ), deriv u t, deriv u (t - 2 * τ),
       u (t - τ), u t, u (t - 2 * τ),
       t, t - τ, t - 2 * τ) := rfl

/-- Solution predicate for the second-order two-delay DODE `u''(t) = F(twoDelayJet2 u τ t)` on
`I`. -/
def IsTwoDelayDodeSolutionOn
    (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (τ : ℝ) (I : Set ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, deriv (deriv u) t = F (twoDelayJet2 u τ t)

@[simp, grind =] lemma isTwoDelayDodeSolutionOn_iff
    (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (τ : ℝ) (I : Set ℝ) (u : ℝ → ℝ) :
    IsTwoDelayDodeSolutionOn F τ I u ↔ ∀ t ∈ I, deriv (deriv u) t = F (twoDelayJet2 u τ t) :=
  Iff.rfl

/-- Partial derivative `∂F / ∂u''^{--}` with respect to the first (`amm`) slot of `F`. -/
noncomputable def dodePartialAmm
    (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let (amm, am, vm, v, vmm, um, u, umm, t, tm, tmm) := z
  deriv (fun s ↦ F (s, am, vm, v, vmm, um, u, umm, t, tm, tmm)) amm

/-- Partial derivative `∂F / ∂u'^{--}` with respect to the fifth (`vmm`) slot of `F`. -/
noncomputable def dodePartialVmm
    (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let (amm, am, vm, v, vmm, um, u, umm, t, tm, tmm) := z
  deriv (fun s ↦ F (amm, am, vm, v, s, um, u, umm, t, tm, tmm)) vmm

/-- Partial derivative `∂F / ∂u^{--}` with respect to the eighth (`umm`) slot of `F`. -/
noncomputable def dodePartialUmm
    (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let (amm, am, vm, v, vmm, um, u, umm, t, tm, tmm) := z
  deriv (fun s ↦ F (amm, am, vm, v, vmm, um, u, s, t, tm, tmm)) umm

lemma dodePartialAmm_def (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (amm am vm v vmm um u umm t tm tmm : ℝ) :
    dodePartialAmm F (amm, am, vm, v, vmm, um, u, umm, t, tm, tmm) =
      deriv (fun s ↦ F (s, am, vm, v, vmm, um, u, umm, t, tm, tmm)) amm := rfl

lemma dodePartialVmm_def (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (amm am vm v vmm um u umm t tm tmm : ℝ) :
    dodePartialVmm F (amm, am, vm, v, vmm, um, u, umm, t, tm, tmm) =
      deriv (fun s ↦ F (amm, am, vm, v, s, um, u, umm, t, tm, tmm)) vmm := rfl

lemma dodePartialUmm_def (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (amm am vm v vmm um u umm t tm tmm : ℝ) :
    dodePartialUmm F (amm, am, vm, v, vmm, um, u, umm, t, tm, tmm) =
      deriv (fun s ↦ F (amm, am, vm, v, vmm, um, u, s, t, tm, tmm)) umm := rfl

/-- Genuine two-delay nondegeneracy condition `(∂F/∂u^{--})² + (∂F/∂u'^{--})² + (∂F/∂u''^{--})²
≢ 0`. -/
def IsGenuineTwoDelayDode
    (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) : Prop :=
  ∃ z, dodePartialUmm F z ^ 2 + dodePartialVmm F z ^ 2 + dodePartialAmm F z ^ 2 ≠ 0

lemma isGenuineTwoDelayDode_def
    (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) :
    IsGenuineTwoDelayDode F ↔
      ∃ z, dodePartialUmm F z ^ 2 + dodePartialVmm F z ^ 2 + dodePartialAmm F z ^ 2 ≠ 0 :=
  Iff.rfl

/-- Characterization of `IsGenuineTwoDelayDode` via nonvanishing of at least one `--` partial. -/
theorem isGenuineTwoDelayDode_iff
    (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) :
    IsGenuineTwoDelayDode F ↔
      ∃ z, dodePartialUmm F z ≠ 0 ∨ dodePartialVmm F z ≠ 0 ∨ dodePartialAmm F z ≠ 0 := by
  rw [isGenuineTwoDelayDode_def]
  refine exists_congr fun z ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hc
    exact h (by simp [hc.1, hc.2.1, hc.2.2])
  · rcases h with h1 | h2 | h3
    · positivity
    · positivity
    · positivity

/-- Method-of-steps interval `[t₀ + n τ, t₀ + (n + 1) τ]`. -/
def stepInterval (t₀ τ : ℝ) (n : ℤ) : Set ℝ :=
  Icc (t₀ + n * τ) (t₀ + (n + 1) * τ)

lemma stepInterval_def (t₀ τ : ℝ) (n : ℤ) :
    stepInterval t₀ τ n = Icc (t₀ + n * τ) (t₀ + (n + 1) * τ) := rfl

@[simp, grind =] lemma mem_stepInterval_iff {t₀ τ : ℝ} {n : ℤ} {t : ℝ} :
    t ∈ stepInterval t₀ τ n ↔ t₀ + n * τ ≤ t ∧ t ≤ t₀ + (n + 1) * τ := Iff.rfl

@[simp] lemma stepInterval_zero (t₀ τ : ℝ) :
    stepInterval t₀ τ 0 = Icc t₀ (t₀ + τ) := by
  simp [stepInterval_def]

/-- Union of two consecutive step intervals `[t_n, t_{n+1}] ∪ [t_{n+1}, t_{n+2}]` for `0 ≤ τ`. -/
theorem stepInterval_union_succ {t₀ τ : ℝ} (hτ : 0 ≤ τ) (n : ℤ) :
    stepInterval t₀ τ n ∪ stepInterval t₀ τ (n + 1) =
      Icc (t₀ + n * τ) (t₀ + (n + 2) * τ) := by
  have h1 : t₀ + n * τ ≤ t₀ + (n + 1) * τ := by linarith
  have h2 : t₀ + (n + 1) * τ ≤ t₀ + ((n + 1 : ℤ) + 1) * τ := by push_cast; linarith
  simpa [stepInterval_def, add_assoc, one_add_one_eq_two] using Icc_union_Icc_eq_Icc h1 h2

/-- Second-jet agreement of two curves `u` and `φ` on a set `I`. -/
def AgreesUpToJet2On (I : Set ℝ) (u φ : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, u t = φ t ∧ deriv u t = deriv φ t ∧ deriv (deriv u) t = deriv (deriv φ) t

@[simp, grind =] lemma agreesUpToJet2On_iff (I : Set ℝ) (u φ : ℝ → ℝ) :
    AgreesUpToJet2On I u φ ↔
      ∀ t ∈ I, u t = φ t ∧ deriv u t = deriv φ t ∧ deriv (deriv u) t = deriv (deriv φ) t :=
  Iff.rfl

/-- Reduced ordinary second-order ODE right-hand side obtained by substituting known history `φ`
into the `--` and `-` delay slots of `F`. -/
noncomputable def reducedStepRhs
    (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (φ : ℝ → ℝ) (τ : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  let (t, u_val, v_val) := q
  F (deriv (deriv φ) (t - 2 * τ), deriv (deriv φ) (t - τ),
     deriv φ (t - τ), v_val, deriv φ (t - 2 * τ),
     φ (t - τ), u_val, φ (t - 2 * τ),
     t, t - τ, t - 2 * τ)

lemma reducedStepRhs_def
    (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (φ : ℝ → ℝ) (τ t u_val v_val : ℝ) :
    reducedStepRhs F φ τ (t, u_val, v_val) =
      F (deriv (deriv φ) (t - 2 * τ), deriv (deriv φ) (t - τ),
         deriv φ (t - τ), v_val, deriv φ (t - 2 * τ),
         φ (t - τ), u_val, φ (t - 2 * τ),
         t, t - τ, t - 2 * τ) := rfl

/-- If `u` and `φ` agree on `[a, b]`, their relative derivatives `derivWithin` agree on `[a,
b]`, and their two-sided first and second derivatives agree on the interior `(a, b)`. -/
theorem agreesUpToJet2On_Ioo_of_eq_on_Icc {a b : ℝ} {u φ : ℝ → ℝ}
    (heq : ∀ t ∈ Icc a b, u t = φ t) :
    (∀ t ∈ Icc a b, derivWithin u (Icc a b) t = derivWithin φ (Icc a b) t) ∧
      AgreesUpToJet2On (Ioo a b) u φ := by
  refine ⟨fun t ht ↦ Filter.EventuallyEq.derivWithin_eq
    (eventually_nhdsWithin_of_forall heq) (heq t ht), ?_⟩
  have hd1 : ∀ s ∈ Ioo a b, deriv u s = deriv φ s := fun s hs ↦
    Filter.EventuallyEq.deriv_eq (eventually_of_mem (Icc_mem_nhds hs.1 hs.2) heq)
  intro t ht
  refine ⟨heq t (Ioo_subset_Icc_self ht), hd1 t ht, ?_⟩
  exact Filter.EventuallyEq.deriv_eq (eventually_of_mem (isOpen_Ioo.mem_nhds ht) hd1)

/-- If `u` and `φ` agree on `[a, b]` (`a < b`) and both `u, φ` and `deriv u, deriv φ` are
differentiable at every point of `[a, b]`, then `u` and `φ` agree up to second derivatives on
all of `[a, b]` including endpoints. -/
theorem agreesUpToJet2On_Icc_of_differentiableAt {a b : ℝ} (hab : a < b) {u φ : ℝ → ℝ}
    (heq : ∀ t ∈ Icc a b, u t = φ t)
    (hu : ∀ t ∈ Icc a b, DifferentiableAt ℝ u t)
    (hφ : ∀ t ∈ Icc a b, DifferentiableAt ℝ φ t)
    (hu' : ∀ t ∈ Icc a b, DifferentiableAt ℝ (deriv u) t)
    (hφ' : ∀ t ∈ Icc a b, DifferentiableAt ℝ (deriv φ) t) :
    AgreesUpToJet2On (Icc a b) u φ := by
  have hu_diff := uniqueDiffOn_Icc hab
  have hd1 : ∀ t ∈ Icc a b, deriv u t = deriv φ t := fun t ht ↦ by
    have h1 := ((hu t ht).hasDerivAt.hasDerivWithinAt (s := Icc a b)).congr
      (fun s hs ↦ (heq s hs).symm) (heq t ht).symm
    exact (UniqueDiffWithinAt.eq_deriv (Icc a b) (hu_diff t ht)
      (hφ t ht).hasDerivAt.hasDerivWithinAt h1).symm
  intro t ht
  refine ⟨heq t ht, hd1 t ht, ?_⟩
  have h2 := ((hu' t ht).hasDerivAt.hasDerivWithinAt (s := Icc a b)).congr
    (fun s hs ↦ (hd1 s hs).symm) (hd1 t ht).symm
  exact (UniqueDiffWithinAt.eq_deriv (Icc a b) (hu_diff t ht)
    (hφ' t ht).hasDerivAt.hasDerivWithinAt h2).symm

/-- **Method of steps on the open first step `(t₀, t₀ + τ)`.** For `0 < τ`, whenever `u` agrees
with `φ` on `[t₀ - 2 τ, t₀]`, `u` solves the two-delay DODE on `(t₀, t₀ + τ)` with `deriv u t₀ =
deriv φ t₀` if and only if `u` solves the reduced ordinary second-order reduced ODE on `(t₀, t₀
+ τ)` with initial data `u t₀ = φ t₀` and `deriv u t₀ = deriv φ t₀`. -/
theorem isTwoDelayDodeSolutionOn_Ioo_iff_reduced
    {F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ}
    {φ u : ℝ → ℝ} {t₀ τ : ℝ} (hτ : 0 < τ)
    (hhist : ∀ s ∈ Icc (t₀ - 2 * τ) t₀, u s = φ s) :
    (deriv u t₀ = deriv φ t₀ ∧ IsTwoDelayDodeSolutionOn F τ (Ioo t₀ (t₀ + τ)) u) ↔
      (u t₀ = φ t₀ ∧ deriv u t₀ = deriv φ t₀ ∧
        ∀ t ∈ Ioo t₀ (t₀ + τ),
          deriv (deriv u) t = reducedStepRhs F φ τ (t, u t, deriv u t)) := by
  have hjet := (agreesUpToJet2On_Ioo_of_eq_on_Icc hhist).2
  have ht0 : u t₀ = φ t₀ := hhist t₀ ⟨by linarith, le_rfl⟩
  have hred : ∀ t ∈ Ioo t₀ (t₀ + τ),
      F (twoDelayJet2 u τ t) = reducedStepRhs F φ τ (t, u t, deriv u t) := fun t ht ↦ by
    have hm1 := hjet (t - τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hm2 := hjet (t - 2 * τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [twoDelayJet2_def, reducedStepRhs_def, hm1.1, hm1.2.1, hm1.2.2,
      hm2.1, hm2.2.1, hm2.2.2]
  exact ⟨fun ⟨hd0, hsol⟩ ↦ ⟨ht0, hd0, fun t ht ↦ (hsol t ht).trans (hred t ht)⟩,
    fun ⟨_, hd0, hode⟩ ↦ ⟨hd0, fun t ht ↦ (hode t ht).trans (hred t ht).symm⟩⟩

/-- **Method of steps across the `n`-th closed step interval.** For `0 < τ` and any `n : ℤ`, if
`u` agrees up to second derivatives with prior two-step data `φ` on `[t₀ + (n - 2) τ, t₀ + n
τ]`, then `u` solves the two-delay DODE on `stepInterval t₀ τ n` if and only if `u` solves the
reduced ordinary second-order ODE `u''(t) = reducedStepRhs F φ τ (t, u t, deriv u t)` on
`stepInterval t₀ τ n` with initial values `u (t₀ + n * τ) = φ (t₀ + n * τ)` and `deriv u (t₀ + n
* τ) = deriv φ (t₀ + n * τ)`. -/
theorem isTwoDelayDodeSolutionOn_stepInterval_iff_reduced
    {F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ}
    {φ u : ℝ → ℝ} {t₀ τ : ℝ} (hτ : 0 < τ) (n : ℤ)
    (hhist : AgreesUpToJet2On (Icc (t₀ + (n - 2 : ℤ) * τ) (t₀ + n * τ)) u φ) :
    IsTwoDelayDodeSolutionOn F τ (stepInterval t₀ τ n) u ↔
      (u (t₀ + n * τ) = φ (t₀ + n * τ) ∧
        deriv u (t₀ + n * τ) = deriv φ (t₀ + n * τ) ∧
        ∀ t ∈ stepInterval t₀ τ n,
          deriv (deriv u) t = reducedStepRhs F φ τ (t, u t, deriv u t)) := by
  have htn := hhist (t₀ + n * τ) ⟨by push_cast; linarith, le_rfl⟩
  have hred : ∀ t ∈ stepInterval t₀ τ n,
      F (twoDelayJet2 u τ t) = reducedStepRhs F φ τ (t, u t, deriv u t) := fun t ht ↦ by
    rcases ht with ⟨ht1, ht2⟩
    have hm1 := hhist (t - τ) ⟨by push_cast at ht1 ⊢; linarith, by linarith⟩
    have hm2 := hhist (t - 2 * τ) ⟨by push_cast at ht1 ⊢; linarith, by linarith⟩
    simp only [twoDelayJet2_def, reducedStepRhs_def, hm1.1, hm1.2.1, hm1.2.2,
      hm2.1, hm2.2.1, hm2.2.2]
  exact ⟨fun hsol ↦ ⟨htn.1, htn.2.1, fun t ht ↦ (hsol t ht).trans (hred t ht)⟩,
    fun ⟨_, _, hode⟩ t ht ↦ (hode t ht).trans (hred t ht).symm⟩

/-- **Method of steps on the closed first step `[t₀, t₀ + τ]`.** Specialization of
`isTwoDelayDodeSolutionOn_stepInterval_iff_reduced` at `n = 0`. -/
theorem isTwoDelayDodeSolutionOn_Icc_iff_reduced
    {F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ}
    {φ u : ℝ → ℝ} {t₀ τ : ℝ} (hτ : 0 < τ)
    (hhist : AgreesUpToJet2On (Icc (t₀ - 2 * τ) t₀) u φ) :
    IsTwoDelayDodeSolutionOn F τ (Icc t₀ (t₀ + τ)) u ↔
      (u t₀ = φ t₀ ∧ deriv u t₀ = deriv φ t₀ ∧
        ∀ t ∈ Icc t₀ (t₀ + τ),
          deriv (deriv u) t = reducedStepRhs F φ τ (t, u t, deriv u t)) := by
  have h0 := isTwoDelayDodeSolutionOn_stepInterval_iff_reduced (F := F) hτ 0
    (by simpa [sub_eq_add_neg, mul_comm] using hhist)
  simpa using h0

end Papers.arxiv_2302_05589
