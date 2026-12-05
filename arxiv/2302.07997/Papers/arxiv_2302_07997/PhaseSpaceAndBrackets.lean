module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Escalante, Victor Alberto
   Zavala-Perez, "Analysis of linearized Weyl gravity via the Hamilton-Jacobi method",
   arXiv:2302.07997 (v1), https://arxiv.org/abs/2302.07997. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_07997/README.md.
-/

public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.Geometry.Symplectic.Cotangent.Basic
public import Papers.arxiv_2302_07997.SpatialFields

/-!
# Symplectic Form, Cotangent Bridge, and Canonical Poisson Brackets (`eq12`–`eq16`)

This module endows `PhaseSpace = FieldConfig3 × FieldConfig3` with its canonical
`TauCeti.SymplecticForm`, establishes compatibility with the spatial integral of the pointwise
cotangent symplectic form `TauCeti.cotangentSymplecticForm` on `VelConfig`, defines the variational
gradient bracket `poissonBracketGrad` and smeared canonical coordinate/momentum gradients, and
proves the canonical Poisson bracket relations (`eq12`–`eq16`).

## Main declarations

- `Papers.arxiv_2302_07997.phaseSpaceSymplecticForm`, `hamVecField`, `evalGrad`: canonical
  symplectic form, Hamiltonian vector field, and gradient evaluation on `PhaseSpace`.
- `Papers.arxiv_2302_07997.velToCotangent`, `phaseSpaceSymplecticForm_eq_integral_cotangent`:
  pointwise cotangent bundle identification and spatial integral compatibility.
- `Papers.arxiv_2302_07997.poissonBracketGrad`, `gradK`–`gradUpsilon`: variational Poisson
  bracket and smeared variable gradients.
- `Papers.arxiv_2302_07997.poissonBracket_K_Pi`, `poissonBracket_h_pi`,
  `poissonBracket_h0_pi0`, `poissonBracket_h00_pi00`, `poissonBracket_lam_upsilon`: canonical
  Poisson brackets (`eq12`–`eq16`).

## Source correspondence

`main.tex` (`arXiv:2302.07997v1`), Section 2 (lines 105–130):
- `\label{eq12}`–`\label{eq16}`: `poissonBracket_K_Pi`, `poissonBracket_h_pi`,
  `poissonBracket_h0_pi0`, `poissonBracket_h00_pi00`, `poissonBracket_lam_upsilon`.

## Formalization Notes

None.
-/

noncomputable section

namespace Papers.arxiv_2302_07997

open InnerProductSpace MeasureTheory SchwartzMap
open scoped LineDeriv SchwartzMap

public section

/-! ### 1. Symplectic Form, Hamiltonian Vector Field, and Cotangent Bridge -/

private def phaseSpaceBilin : LinearMap.BilinForm ℝ PhaseSpace :=
  LinearMap.mk₂ ℝ
    (fun z₁ z₂ ↦ l2InnerFieldConfig3 z₁.1 z₂.2 - l2InnerFieldConfig3 z₁.2 z₂.1)
    (fun z₁ z₂ w ↦ by
      simp only [Prod.fst_add, Prod.snd_add, l2InnerFieldConfig3_add_left]; ring)
    (fun c z₁ z₂ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, l2InnerFieldConfig3_smul_left]; ring)
    (fun z w₁ w₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, l2InnerFieldConfig3_add_right]; ring)
    (fun c z w ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, l2InnerFieldConfig3_smul_right]; ring)

/-- Canonical `TauCeti.SymplecticForm` on `PhaseSpace`. -/
def phaseSpaceSymplecticForm : TauCeti.SymplecticForm PhaseSpace where
  toBilinForm := phaseSpaceBilin
  isAlt z := by
    change l2InnerFieldConfig3 z.1 z.2 - l2InnerFieldConfig3 z.2 z.1 = 0
    rw [l2InnerFieldConfig3_comm z.2 z.1, sub_self]
  nondegenerate := by
    have hsep : ∀ z₁ : PhaseSpace, (∀ z₂, phaseSpaceBilin z₁ z₂ = 0) → z₁ = 0 := by
      intro z₁ hz
      have h0 := hz (-z₁.2, z₁.1)
      change l2InnerFieldConfig3 z₁.1 z₁.1 - l2InnerFieldConfig3 z₁.2 (-z₁.2) = 0 at h0
      rw [l2InnerFieldConfig3_neg_right, sub_neg_eq_add] at h0
      have h1 := l2InnerFieldConfig3_self_nonneg z₁.1
      have h2 := l2InnerFieldConfig3_self_nonneg z₁.2
      exact Prod.ext ((l2InnerFieldConfig3_self_eq_zero_iff z₁.1).mp (by linarith))
        ((l2InnerFieldConfig3_self_eq_zero_iff z₁.2).mp (by linarith))
    refine ⟨hsep, fun z₂ hz ↦ hsep z₂ fun z₁ ↦ ?_⟩
    have := hz z₁
    change l2InnerFieldConfig3 z₁.1 z₂.2 - l2InnerFieldConfig3 z₁.2 z₂.1 = 0 at this
    change l2InnerFieldConfig3 z₂.1 z₁.2 - l2InnerFieldConfig3 z₂.2 z₁.1 = 0
    rw [l2InnerFieldConfig3_comm z₂.1 z₁.2, l2InnerFieldConfig3_comm z₂.2 z₁.1]
    linarith

lemma phaseSpaceSymplecticForm_def (z₁ z₂ : PhaseSpace) :
    phaseSpaceSymplecticForm z₁ z₂ =
      l2InnerFieldConfig3 z₁.1 z₂.2 - l2InnerFieldConfig3 z₁.2 z₂.1 := by rfl

@[simp]
theorem phaseSpaceSymplecticForm_apply (z₁ z₂ : PhaseSpace) :
    phaseSpaceSymplecticForm z₁ z₂ =
      l2InnerFieldConfig3 z₁.1 z₂.2 - l2InnerFieldConfig3 z₁.2 z₂.1 := by rfl

/-- Hamiltonian vector field `X_F = (δF/δ𝒫, -δF/δ𝒬)` of a gradient `gF : PhaseSpace`. -/
def hamVecField (gF : PhaseSpace) : PhaseSpace := (gF.2, -gF.1)

lemma hamVecField_def (gF : PhaseSpace) : hamVecField gF = (gF.2, -gF.1) := by rfl

@[simp] theorem hamVecField_fst (gF : PhaseSpace) : (hamVecField gF).1 = gF.2 := by rfl
@[simp] theorem hamVecField_snd (gF : PhaseSpace) : (hamVecField gF).2 = -gF.1 := by rfl

/-- Linear functional evaluation `⟨gF, z⟩_{L²} = ⟨gF.1, z.1⟩ + ⟨gF.2, z.2⟩`. -/
def evalGrad (gF z : PhaseSpace) : ℝ :=
  l2InnerFieldConfig3 gF.1 z.1 + l2InnerFieldConfig3 gF.2 z.2

lemma evalGrad_def (gF z : PhaseSpace) :
    evalGrad gF z = l2InnerFieldConfig3 gF.1 z.1 + l2InnerFieldConfig3 gF.2 z.2 := by rfl

theorem evalGrad_comm (gF z : PhaseSpace) : evalGrad gF z = evalGrad z gF := by
  simp only [evalGrad_def, l2InnerFieldConfig3_comm]

theorem evalGrad_add_left (gF₁ gF₂ z : PhaseSpace) :
    evalGrad (gF₁ + gF₂) z = evalGrad gF₁ z + evalGrad gF₂ z := by
  simp only [evalGrad_def, Prod.fst_add, Prod.snd_add, l2InnerFieldConfig3_add_left]; ring

theorem evalGrad_smul_left (c : ℝ) (gF z : PhaseSpace) :
    evalGrad (c • gF) z = c * evalGrad gF z := by
  simp only [evalGrad_def, Prod.smul_fst, Prod.smul_snd, l2InnerFieldConfig3_smul_left]; ring

theorem phaseSpaceSymplecticForm_hamVecField (gF v : PhaseSpace) :
    phaseSpaceSymplecticForm (hamVecField gF) v = evalGrad gF v := by
  simp [phaseSpaceSymplecticForm_apply, evalGrad_def, l2InnerFieldConfig3_neg_left, add_comm]

/-- Canonical identification `VelConfig × VelConfig →ₗ[ℝ] VelConfig × Module.Dual ℝ VelConfig`
from pointwise velocities/momenta to the cotangent bundle `T* VelConfig`. -/
def velToCotangent : VelConfig × VelConfig →ₗ[ℝ] VelConfig × Module.Dual ℝ VelConfig where
  toFun qp := (qp.1, (InnerProductSpace.toDual ℝ VelConfig qp.2).toLinearMap)
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

lemma velToCotangent_def (qp : VelConfig × VelConfig) :
    velToCotangent qp =
      (qp.1, (InnerProductSpace.toDual ℝ VelConfig qp.2).toLinearMap) := by rfl

@[simp]
theorem velToCotangent_apply (qp : VelConfig × VelConfig) :
    velToCotangent qp =
      (qp.1, (InnerProductSpace.toDual ℝ VelConfig qp.2).toLinearMap) := by rfl

private lemma integrable_sum3 {ι : Type*} (s : Finset ι) (F : ι → Space3 → ℝ)
    (h : ∀ i ∈ s, Integrable (F i)) :
    Integrable (fun x ↦ ∑ i ∈ s, F i x) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha' : Integrable (F a) := h a (Finset.mem_cons_self a s)
    have hs' : Integrable (fun x ↦ ∑ i ∈ s, F i x) :=
      ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi)
    have hfun : (fun x ↦ ∑ i ∈ Finset.cons a s ha, F i x) =
        F a + fun x ↦ ∑ i ∈ s, F i x := by
      ext x; simp [Finset.sum_cons]
    rw [hfun]
    exact ha'.add hs'

private lemma integrable_inner_sym (A B : SymTensor3Field) :
    Integrable (fun x : Space3 ↦ ⟪A.eval x, B.eval x⟫_ℝ) := by
  have hfun : (fun x : Space3 ↦ ⟪A.eval x, B.eval x⟫_ℝ) =
      fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, schwartzMul3 (A.entry i j) (B.entry i j) x := by
    ext x; simp [SymTensor3.inner_def]
  rw [hfun]
  exact integrable_sum3 _ _ fun i _ ↦ integrable_sum3 _ _ fun j _ ↦
    (schwartzMul3 (A.entry i j) (B.entry i j)).integrable

private lemma integrable_inner_fieldConfig3 (A B : FieldConfig3) :
    Integrable (fun x : Space3 ↦ ⟪A.eval x, B.eval x⟫_ℝ) := by
  have hfun : (fun x : Space3 ↦ ⟪A.eval x, B.eval x⟫_ℝ) = fun x ↦
      ⟪A.k.eval x, B.k.eval x⟫_ℝ + ⟪A.h.eval x, B.h.eval x⟫_ℝ +
        (∑ i : Fin 3, schwartzMul3 (A.h0 i) (B.h0 i) x) +
        schwartzMul3 A.h00 B.h00 x + ⟪A.lam.eval x, B.lam.eval x⟫_ℝ := by
    ext x
    simp only [VelConfig.inner_def, FieldConfig3.eval_k, FieldConfig3.eval_h, FieldConfig3.eval_h00,
      FieldConfig3.eval_lam, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      FieldConfig3.eval_h0, schwartzMul3_apply]
    congr 1; congr 1; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hfun]
  exact ((((integrable_inner_sym A.k B.k).add (integrable_inner_sym A.h B.h)).add
    (integrable_sum3 _ _ fun i _ ↦ (schwartzMul3 (A.h0 i) (B.h0 i)).integrable)).add
    (schwartzMul3 A.h00 B.h00).integrable).add (integrable_inner_sym A.lam B.lam)

theorem integral_inner_fieldConfig3_eval (A B : FieldConfig3) :
    (∫ x : Space3, ⟪A.eval x, B.eval x⟫_ℝ) = l2InnerFieldConfig3 A B := by
  have hsym (U V : SymTensor3Field) :
      (∫ x : Space3, ⟪U.eval x, V.eval x⟫_ℝ) = l2InnerSym3 U V := by
    have hf : (fun x : Space3 ↦ ⟪U.eval x, V.eval x⟫_ℝ) =
        fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, schwartzMul3 (U.entry i j) (V.entry i j) x := by
      ext x; simp [SymTensor3.inner_def]
    rw [hf, MeasureTheory.integral_finsetSum _ fun i _ ↦
      integrable_sum3 _ _ fun j _ ↦ (schwartzMul3 _ _).integrable, l2InnerSym3_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (schwartzMul3 _ _).integrable]
    simp only [l2Inner3_def, schwartzMul3_apply]
  have hh0 : (∫ x : Space3, ⟪(A.eval x).h0, (B.eval x).h0⟫_ℝ) =
      ∑ i : Fin 3, l2Inner3 (A.h0 i) (B.h0 i) := by
    have hf : (fun x : Space3 ↦ ⟪(A.eval x).h0, (B.eval x).h0⟫_ℝ) =
        fun x ↦ ∑ i : Fin 3, schwartzMul3 (A.h0 i) (B.h0 i) x := by
      ext x
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, FieldConfig3.eval_h0,
        schwartzMul3_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hf, MeasureTheory.integral_finsetSum _ fun i _ ↦ (schwartzMul3 _ _).integrable]
    simp only [l2Inner3_def, schwartzMul3_apply]
  have ih0 : Integrable (fun x : Space3 ↦ ⟪(A.eval x).h0, (B.eval x).h0⟫_ℝ) := by
    have hf : (fun x : Space3 ↦ ⟪(A.eval x).h0, (B.eval x).h0⟫_ℝ) =
        fun x ↦ ∑ i : Fin 3, schwartzMul3 (A.h0 i) (B.h0 i) x := by
      ext x
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, FieldConfig3.eval_h0,
        schwartzMul3_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hf]; exact integrable_sum3 _ _ fun i _ ↦ (schwartzMul3 _ _).integrable
  have ik : Integrable (fun x : Space3 ↦ ⟪A.k.eval x, B.k.eval x⟫_ℝ) :=
    integrable_inner_sym A.k B.k
  have ih : Integrable (fun x : Space3 ↦ ⟪A.h.eval x, B.h.eval x⟫_ℝ) :=
    integrable_inner_sym A.h B.h
  have ih00 : Integrable (fun x : Space3 ↦ A.h00 x * B.h00 x) := by
    have hfun : (fun x : Space3 ↦ A.h00 x * B.h00 x) = ⇑(schwartzMul3 A.h00 B.h00) := by
      ext x; simp
    rw [hfun]
    exact (schwartzMul3 A.h00 B.h00).integrable
  have ilam : Integrable (fun x : Space3 ↦ ⟪A.lam.eval x, B.lam.eval x⟫_ℝ) :=
    integrable_inner_sym A.lam B.lam
  have hadd1 : (∫ x : Space3, ⟪A.eval x, B.eval x⟫_ℝ) =
      (∫ x : Space3, ⟪A.k.eval x, B.k.eval x⟫_ℝ + ⟪A.h.eval x, B.h.eval x⟫_ℝ +
        ⟪(A.eval x).h0, (B.eval x).h0⟫_ℝ + A.h00 x * B.h00 x) +
        ∫ x : Space3, ⟪A.lam.eval x, B.lam.eval x⟫_ℝ := by
    simp_rw [VelConfig.inner_def, FieldConfig3.eval_k, FieldConfig3.eval_h,
      FieldConfig3.eval_h00, FieldConfig3.eval_lam]
    exact integral_add (((ik.add ih).add ih0).add ih00) ilam
  have hadd2 : (∫ x : Space3, ⟪A.k.eval x, B.k.eval x⟫_ℝ + ⟪A.h.eval x, B.h.eval x⟫_ℝ +
        ⟪(A.eval x).h0, (B.eval x).h0⟫_ℝ + A.h00 x * B.h00 x) =
      (∫ x : Space3, ⟪A.k.eval x, B.k.eval x⟫_ℝ + ⟪A.h.eval x, B.h.eval x⟫_ℝ +
        ⟪(A.eval x).h0, (B.eval x).h0⟫_ℝ) + ∫ x : Space3, A.h00 x * B.h00 x :=
    integral_add ((ik.add ih).add ih0) ih00
  have hadd3 : (∫ x : Space3, ⟪A.k.eval x, B.k.eval x⟫_ℝ + ⟪A.h.eval x, B.h.eval x⟫_ℝ +
        ⟪(A.eval x).h0, (B.eval x).h0⟫_ℝ) =
      (∫ x : Space3, ⟪A.k.eval x, B.k.eval x⟫_ℝ + ⟪A.h.eval x, B.h.eval x⟫_ℝ) +
        ∫ x : Space3, ⟪(A.eval x).h0, (B.eval x).h0⟫_ℝ :=
    integral_add (ik.add ih) ih0
  have hadd4 : (∫ x : Space3, ⟪A.k.eval x, B.k.eval x⟫_ℝ + ⟪A.h.eval x, B.h.eval x⟫_ℝ) =
      (∫ x : Space3, ⟪A.k.eval x, B.k.eval x⟫_ℝ) + ∫ x : Space3, ⟪A.h.eval x, B.h.eval x⟫_ℝ :=
    integral_add ik ih
  rw [hadd1, hadd2, hadd3, hadd4, hsym, hsym, hh0, hsym, l2InnerFieldConfig3_def, l2Inner3_def]

/-- Compatibility between `phaseSpaceSymplecticForm` and the spatial integral of
`TauCeti.cotangentSymplecticForm` on `VelConfig`. -/
theorem phaseSpaceSymplecticForm_eq_integral_cotangent (z₁ z₂ : PhaseSpace) :
    phaseSpaceSymplecticForm z₁ z₂ =
      ∫ x : Space3, TauCeti.cotangentSymplecticForm
        (velToCotangent (z₁.1.eval x, z₁.2.eval x))
        (velToCotangent (z₂.1.eval x, z₂.2.eval x)) := by
  have hint : (fun x : Space3 ↦ TauCeti.cotangentSymplecticForm
      (velToCotangent (z₁.1.eval x, z₁.2.eval x))
      (velToCotangent (z₂.1.eval x, z₂.2.eval x))) =
      fun x ↦ ⟪z₁.1.eval x, z₂.2.eval x⟫_ℝ - ⟪z₁.2.eval x, z₂.1.eval x⟫_ℝ := by
    ext x
    simp only [TauCeti.cotangentSymplecticForm_apply, velToCotangent_apply,
      ContinuousLinearMap.coe_coe, InnerProductSpace.toDual_apply_apply]
    rw [real_inner_comm (z₂.2.eval x) (z₁.1.eval x)]
  rw [hint, integral_sub (integrable_inner_fieldConfig3 z₁.1 z₂.2)
    (integrable_inner_fieldConfig3 z₁.2 z₂.1), integral_inner_fieldConfig3_eval,
    integral_inner_fieldConfig3_eval, phaseSpaceSymplecticForm_apply]

/-! ### 2. Variational Poisson Brackets (`eq12`–`eq16`) -/

/-- Canonical Poisson bracket `{F, G}` evaluated on variational gradients `gF, gG : PhaseSpace`. -/
def poissonBracketGrad (gF gG : PhaseSpace) : ℝ :=
  l2InnerFieldConfig3 gF.1 gG.2 - l2InnerFieldConfig3 gF.2 gG.1

lemma poissonBracketGrad_def (gF gG : PhaseSpace) :
    poissonBracketGrad gF gG =
      l2InnerFieldConfig3 gF.1 gG.2 - l2InnerFieldConfig3 gF.2 gG.1 := by rfl

theorem poissonBracketGrad_eq_symplectic (gF gG : PhaseSpace) :
    poissonBracketGrad gF gG =
      phaseSpaceSymplecticForm (hamVecField gF) (hamVecField gG) := by
  simp only [phaseSpaceSymplecticForm_apply, hamVecField_fst, hamVecField_snd,
    l2InnerFieldConfig3_neg_right, l2InnerFieldConfig3_neg_left, poissonBracketGrad_def]
  ring

theorem poissonBracketGrad_antisymm (gF gG : PhaseSpace) :
    poissonBracketGrad gG gF = -poissonBracketGrad gF gG := by
  simp only [poissonBracketGrad_def, l2InnerFieldConfig3_comm]; ring

@[simp] theorem poissonBracketGrad_self (gF : PhaseSpace) : poissonBracketGrad gF gF = 0 := by
  simp [poissonBracketGrad_def, l2InnerFieldConfig3_comm]

@[simp] theorem poissonBracketGrad_zero_left (gG : PhaseSpace) :
    poissonBracketGrad 0 gG = 0 := by simp [poissonBracketGrad_def]
@[simp] theorem poissonBracketGrad_zero_right (gF : PhaseSpace) :
    poissonBracketGrad gF 0 = 0 := by simp [poissonBracketGrad_def]

theorem poissonBracketGrad_add_left (gF₁ gF₂ gG : PhaseSpace) :
    poissonBracketGrad (gF₁ + gF₂) gG =
      poissonBracketGrad gF₁ gG + poissonBracketGrad gF₂ gG := by
  simp only [poissonBracketGrad_def, Prod.fst_add, Prod.snd_add, l2InnerFieldConfig3_add_left]; ring

theorem poissonBracketGrad_add_right (gF gG₁ gG₂ : PhaseSpace) :
    poissonBracketGrad gF (gG₁ + gG₂) =
      poissonBracketGrad gF gG₁ + poissonBracketGrad gF gG₂ := by
  rw [poissonBracketGrad_antisymm, poissonBracketGrad_add_left,
    poissonBracketGrad_antisymm gF gG₁, poissonBracketGrad_antisymm gF gG₂]; ring

theorem poissonBracketGrad_smul_left (c : ℝ) (gF gG : PhaseSpace) :
    poissonBracketGrad (c • gF) gG = c * poissonBracketGrad gF gG := by
  simp only [poissonBracketGrad_def, Prod.smul_fst, Prod.smul_snd,
    l2InnerFieldConfig3_smul_left]; ring

theorem poissonBracketGrad_smul_right (c : ℝ) (gF gG : PhaseSpace) :
    poissonBracketGrad gF (c • gG) = c * poissonBracketGrad gF gG := by
  rw [poissonBracketGrad_antisymm, poissonBracketGrad_smul_left,
    poissonBracketGrad_antisymm gF gG]; ring

theorem poissonBracketGrad_neg_left (gF gG : PhaseSpace) :
    poissonBracketGrad (-gF) gG = -poissonBracketGrad gF gG := by
  rw [← neg_one_smul ℝ gF, poissonBracketGrad_smul_left]; ring

theorem poissonBracketGrad_neg_right (gF gG : PhaseSpace) :
    poissonBracketGrad gF (-gG) = -poissonBracketGrad gF gG := by
  rw [← neg_one_smul ℝ gG, poissonBracketGrad_smul_right]; ring

theorem poissonBracketGrad_sub_left (gF₁ gF₂ gG : PhaseSpace) :
    poissonBracketGrad (gF₁ - gF₂) gG =
      poissonBracketGrad gF₁ gG - poissonBracketGrad gF₂ gG := by
  simp only [sub_eq_add_neg, poissonBracketGrad_add_left, poissonBracketGrad_neg_left]

theorem poissonBracketGrad_sub_right (gF gG₁ gG₂ : PhaseSpace) :
    poissonBracketGrad gF (gG₁ - gG₂) =
      poissonBracketGrad gF gG₁ - poissonBracketGrad gF gG₂ := by
  simp only [sub_eq_add_neg, poissonBracketGrad_add_right, poissonBracketGrad_neg_right]

/-- Variational gradient of smeared `K_{ij}[φ] = ∫ K_{ij}(x) φ(x) d³x`. -/
def gradK (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) : PhaseSpace :=
  (⟨SymTensor3Field.symBasis i j φ, 0, 0, 0, 0⟩, 0)

/-- Variational gradient of smeared `h_{ij}[φ] = ∫ h_{ij}(x) φ(x) d³x`. -/
def gradH (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) : PhaseSpace :=
  (⟨0, SymTensor3Field.symBasis i j φ, 0, 0, 0⟩, 0)

/-- Variational gradient of smeared `h_{0i}[φ] = ∫ h_{0i}(x) φ(x) d³x`. -/
def gradH0 (i : Fin 3) (φ : 𝓢(Space3, ℝ)) : PhaseSpace :=
  (⟨0, 0, fun r ↦ if r = i then φ else 0, 0, 0⟩, 0)

/-- Variational gradient of smeared `h_{00}[φ] = ∫ h_{00}(x) φ(x) d³x`. -/
def gradH00 (φ : 𝓢(Space3, ℝ)) : PhaseSpace := (⟨0, 0, 0, φ, 0⟩, 0)

/-- Variational gradient of smeared `λ^{ij}[φ] = ∫ λ^{ij}(x) φ(x) d³x`. -/
def gradLam (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) : PhaseSpace :=
  (⟨0, 0, 0, 0, SymTensor3Field.symBasis i j φ⟩, 0)

/-- Variational gradient of smeared `Π^{ij}[ψ] = ∫ Π^{ij}(x) ψ(x) d³x`. -/
def gradPiK (i j : Fin 3) (ψ : 𝓢(Space3, ℝ)) : PhaseSpace :=
  (0, ⟨SymTensor3Field.symBasis i j ψ, 0, 0, 0, 0⟩)

/-- Variational gradient of smeared `π^{ij}[ψ] = ∫ π^{ij}(x) ψ(x) d³x`. -/
def gradPiH (i j : Fin 3) (ψ : 𝓢(Space3, ℝ)) : PhaseSpace :=
  (0, ⟨0, SymTensor3Field.symBasis i j ψ, 0, 0, 0⟩)

/-- Variational gradient of smeared `π^{0i}[ψ] = ∫ π^{0i}(x) ψ(x) d³x`. -/
def gradPiH0 (i : Fin 3) (ψ : 𝓢(Space3, ℝ)) : PhaseSpace :=
  (0, ⟨0, 0, fun r ↦ if r = i then ψ else 0, 0, 0⟩)

/-- Variational gradient of smeared `π^{00}[ψ] = ∫ π^{00}(x) ψ(x) d³x`. -/
def gradPiH00 (ψ : 𝓢(Space3, ℝ)) : PhaseSpace := (0, ⟨0, 0, 0, ψ, 0⟩)

/-- Variational gradient of smeared `Υ_{ij}[ψ] = ∫ Υ_{ij}(x) ψ(x) d³x`. -/
def gradUpsilon (i j : Fin 3) (ψ : 𝓢(Space3, ℝ)) : PhaseSpace :=
  (0, ⟨0, 0, 0, 0, SymTensor3Field.symBasis i j ψ⟩)

lemma gradK_def (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    gradK i j φ = (⟨SymTensor3Field.symBasis i j φ, 0, 0, 0, 0⟩, 0) := by rfl
lemma gradH_def (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    gradH i j φ = (⟨0, SymTensor3Field.symBasis i j φ, 0, 0, 0⟩, 0) := by rfl
lemma gradH0_def (i : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    gradH0 i φ = (⟨0, 0, fun r ↦ if r = i then φ else 0, 0, 0⟩, 0) := by rfl
lemma gradH00_def (φ : 𝓢(Space3, ℝ)) : gradH00 φ = (⟨0, 0, 0, φ, 0⟩, 0) := by rfl
lemma gradLam_def (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    gradLam i j φ = (⟨0, 0, 0, 0, SymTensor3Field.symBasis i j φ⟩, 0) := by rfl
lemma gradPiK_def (i j : Fin 3) (ψ : 𝓢(Space3, ℝ)) :
    gradPiK i j ψ = (0, ⟨SymTensor3Field.symBasis i j ψ, 0, 0, 0, 0⟩) := by rfl
lemma gradPiH_def (i j : Fin 3) (ψ : 𝓢(Space3, ℝ)) :
    gradPiH i j ψ = (0, ⟨0, SymTensor3Field.symBasis i j ψ, 0, 0, 0⟩) := by rfl
lemma gradPiH0_def (i : Fin 3) (ψ : 𝓢(Space3, ℝ)) :
    gradPiH0 i ψ = (0, ⟨0, 0, fun r ↦ if r = i then ψ else 0, 0, 0⟩) := by rfl
lemma gradPiH00_def (ψ : 𝓢(Space3, ℝ)) : gradPiH00 ψ = (0, ⟨0, 0, 0, ψ, 0⟩) := by rfl
lemma gradUpsilon_def (i j : Fin 3) (ψ : 𝓢(Space3, ℝ)) :
    gradUpsilon i j ψ = (0, ⟨0, 0, 0, 0, SymTensor3Field.symBasis i j ψ⟩) := by rfl

@[simp] theorem evalGrad_gradK (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    evalGrad (gradK i j φ) z = l2Inner3 φ (z.1.k.entry i j) := by
  simp [evalGrad_def, gradK_def, l2InnerFieldConfig3_def, l2InnerSym3_symBasis_left]

@[simp] theorem evalGrad_gradH (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    evalGrad (gradH i j φ) z = l2Inner3 φ (z.1.h.entry i j) := by
  simp [evalGrad_def, gradH_def, l2InnerFieldConfig3_def, l2InnerSym3_symBasis_left]

@[simp] theorem evalGrad_gradH0 (i : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    evalGrad (gradH0 i φ) z = l2Inner3 φ (z.1.h0 i) := by
  simp only [evalGrad_def, gradH0_def, l2InnerFieldConfig3_def, l2InnerSym3_zero_left,
    l2Inner3_zero_left, zero_add, add_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ hr; simp [hr]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i))

@[simp] theorem evalGrad_gradH00 (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    evalGrad (gradH00 φ) z = l2Inner3 φ z.1.h00 := by
  simp [evalGrad_def, gradH00_def, l2InnerFieldConfig3_def]

@[simp] theorem evalGrad_gradLam (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    evalGrad (gradLam i j φ) z = l2Inner3 φ (z.1.lam.entry i j) := by
  simp [evalGrad_def, gradLam_def, l2InnerFieldConfig3_def, l2InnerSym3_symBasis_left]

@[simp] theorem evalGrad_gradPiK (i j : Fin 3) (ψ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    evalGrad (gradPiK i j ψ) z = l2Inner3 ψ (z.2.k.entry i j) := by
  simp [evalGrad_def, gradPiK_def, l2InnerFieldConfig3_def, l2InnerSym3_symBasis_left]

@[simp] theorem evalGrad_gradPiH (i j : Fin 3) (ψ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    evalGrad (gradPiH i j ψ) z = l2Inner3 ψ (z.2.h.entry i j) := by
  simp [evalGrad_def, gradPiH_def, l2InnerFieldConfig3_def, l2InnerSym3_symBasis_left]

@[simp] theorem evalGrad_gradPiH0 (i : Fin 3) (ψ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    evalGrad (gradPiH0 i ψ) z = l2Inner3 ψ (z.2.h0 i) := by
  simp only [evalGrad_def, gradPiH0_def, l2InnerFieldConfig3_def, FieldConfig3.zero_k,
    FieldConfig3.zero_h, FieldConfig3.zero_h0, FieldConfig3.zero_h00, FieldConfig3.zero_lam,
    Pi.zero_apply, l2InnerSym3_zero_left, l2Inner3_zero_left, Finset.sum_const_zero, add_zero,
    zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ hr; simp [hr]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i))

@[simp] theorem evalGrad_gradPiH00 (ψ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    evalGrad (gradPiH00 ψ) z = l2Inner3 ψ z.2.h00 := by
  simp [evalGrad_def, gradPiH00_def, l2InnerFieldConfig3_def]

@[simp] theorem evalGrad_gradUpsilon (i j : Fin 3) (ψ : 𝓢(Space3, ℝ)) (z : PhaseSpace) :
    evalGrad (gradUpsilon i j ψ) z = l2Inner3 ψ (z.2.lam.entry i j) := by
  simp [evalGrad_def, gradUpsilon_def, l2InnerFieldConfig3_def, l2InnerSym3_symBasis_left]

/-- Canonical Poisson bracket `{K_{ij}(x), Π^{ab}(y)}` (`eq12`). -/
theorem poissonBracket_K_Pi (i j a b : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradK i j φ) (gradPiK a b ψ) =
      (1 / 2 : ℝ) * ((if i = a then (1 : ℝ) else 0) * (if j = b then 1 else 0) +
        (if j = a then 1 else 0) * (if i = b then 1 else 0)) * l2Inner3 φ ψ := by
  simp [poissonBracketGrad_def, gradK_def, gradPiK_def, l2InnerFieldConfig3_def,
    l2InnerSym3_symBasis_symBasis]

/-- Canonical Poisson bracket `{h_{ij}(x), π^{ab}(y)}` (`eq13`). -/
theorem poissonBracket_h_pi (i j a b : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradH i j φ) (gradPiH a b ψ) =
      (1 / 2 : ℝ) * ((if i = a then (1 : ℝ) else 0) * (if j = b then 1 else 0) +
        (if j = a then 1 else 0) * (if i = b then 1 else 0)) * l2Inner3 φ ψ := by
  simp [poissonBracketGrad_def, gradH_def, gradPiH_def, l2InnerFieldConfig3_def,
    l2InnerSym3_symBasis_symBasis]

/-- Canonical Poisson bracket `{h_{0i}(x), π^{0a}(y)}` (`eq14`). -/
theorem poissonBracket_h0_pi0 (i a : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradH0 i φ) (gradPiH0 a ψ) =
      (if i = a then (1 : ℝ) else 0) * l2Inner3 φ ψ := by
  simp only [poissonBracketGrad_def, gradH0_def, gradPiH0_def, l2InnerFieldConfig3_def,
    FieldConfig3.zero_k, FieldConfig3.zero_h, FieldConfig3.zero_h0, FieldConfig3.zero_h00,
    FieldConfig3.zero_lam, Pi.zero_apply, l2InnerSym3_zero_right, l2Inner3_zero_right,
    Finset.sum_const_zero, add_zero, zero_add, sub_zero]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = a <;> simp [h]
  · intro r _ hr; simp [hr]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i))

/-- Canonical Poisson bracket `{h_{00}(x), π^{00}(y)}` (`eq15`). -/
theorem poissonBracket_h00_pi00 (φ ψ : 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradH00 φ) (gradPiH00 ψ) = l2Inner3 φ ψ := by
  simp [poissonBracketGrad_def, gradH00_def, gradPiH00_def, l2InnerFieldConfig3_def]

/-- Canonical Poisson bracket `{λ^{ij}(x), Υ_{ab}(y)}` (`eq16`). -/
theorem poissonBracket_lam_upsilon (i j a b : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    poissonBracketGrad (gradLam i j φ) (gradUpsilon a b ψ) =
      (1 / 2 : ℝ) * ((if i = a then (1 : ℝ) else 0) * (if j = b then 1 else 0) +
        (if j = a then 1 else 0) * (if i = b then 1 else 0)) * l2Inner3 φ ψ := by
  simp [poissonBracketGrad_def, gradLam_def, gradUpsilon_def, l2InnerFieldConfig3_def,
    l2InnerSym3_symBasis_symBasis]

theorem poissonBracketGrad_q_q (Q₁ Q₂ : FieldConfig3) :
    poissonBracketGrad (Q₁, 0) (Q₂, 0) = 0 := by simp [poissonBracketGrad_def]

theorem poissonBracketGrad_p_p (P₁ P₂ : FieldConfig3) :
    poissonBracketGrad (0, P₁) (0, P₂) = 0 := by simp [poissonBracketGrad_def]

end

end Papers.arxiv_2302_07997

end
