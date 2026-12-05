module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. Pan-Collantes, C. Muriel, A. Ruiz, J.
   L. Romero, "$\mathcal{C}^{\infty}$-structures in the integration of involutive
   distributions", arXiv:2305.07509, https://arxiv.org/abs/2305.07509, DOI:
   https://doi.org/10.1088/1402-4896/ace403. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07509.RelativeFactors

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.Distribution.VectorBundle
import TauCeti.Geometry.Manifold.VectorField.Related
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Four-Dimensional Distribution Integration Example (Example 3.1)

Formalizes Section 3.4 Example 3.1 (`\label{ex_distribucion}`, lines 874--1071) of Pan-Collantes,
Muriel, Ruiz, and Romero (`arXiv:2305.07509v1`, *Phys. Scr.* **98** (2023) 085222):
- Involutive distribution $\mathcal{Z} = \mathcal{S}(\{Z_1, Z_2\})$ and primal
  $\mathcal{C}^{\infty}$-structure $\langle X_1, X_2 \rangle$ with frame
  determinant $\Delta = -x_2$ on $U = \{x \in \mathbb{R}^4 : x_2 \neq 0\}$.
- $\mathcal{Z}$-related dual 1-forms $\langle \omega_1, \omega_2 \rangle$, contractions, and
  differential closure.
- First integral $I_2$ with $dI_2 = \mu_2 \omega_2$, level-set parametrization
  $\iota_2(C_2)$, pullback 1-form $\widetilde{\omega}_1$, second first
  integral $I_1$ with $dI_1 = \widetilde{\mu}_1 \widetilde{\omega}_1$, second parametrization
  $\iota_1(C_1, C_2)$, and the 2-dimensional
  integral manifold immersion $\iota_2 \circ \iota_1$.

## Source correspondence

- `01_estilo_Arxiv_original.tex` (`arXiv:2305.07509v1`):
  - Section 3.4, Example 3.1 (`\label{ex_distribucion}`, lines 874--1071).

## Formalization Notes

None in Section 3.4 Example 3.1. (For Erratum 2 in Section 5 Example 5.1, see
`Papers/arxiv_2305_07509/FourDimSolvableExample.lean`.)
-/

@[expose] public section

open Bundle Filter Manifold VectorField TauCeti
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2305_07509

section CoordinateHelpers

/-- Smooth real-valued function on `Fin n → ℝ` built from a `ContDiff` witness. -/
def mkSmoothFun {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; ℝ⟯ :=
  ⟨f, contMDiff_iff_contDiff.mpr hf⟩

/-- Smooth real-valued function on an open subset `U : TopologicalSpace.Opens (Fin n → ℝ)`. -/
def mkOpensFun {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiffOn ℝ ∞ f U) : C^∞⟮𝓘(ℝ, Fin n → ℝ), U; ℝ⟯ :=
  ⟨fun x ↦ f x.1, (contMDiffOn_iff_contDiffOn.mpr hf).comp_contMDiff
    (contMDiff_subtype_val (I := 𝓘(ℝ, Fin n → ℝ)) (n := ∞)) (fun x ↦ x.2)⟩

/-- Smooth vector field on `Fin n → ℝ` built from a `ContDiff` vector-valued map. -/
def mkSmoothVF {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : ContDiff ℝ ∞ F) :
    SmoothVF 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) where
  toFun := F
  contMDiff_toFun := contMDiff_vectorSpace_iff_contDiff.mpr hF

/-- Smooth vector field on an open subset `U : TopologicalSpace.Opens (Fin n → ℝ)`. -/
def mkOpensVF {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ))
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : ContDiffOn ℝ ∞ F U) :
    SmoothVF 𝓘(ℝ, Fin n → ℝ) U where
  toFun x := F x.1
  contMDiff_toFun x₀ := by
    rw [Bundle.contMDiffAt_totalSpace_iff]; refine ⟨contMDiffAt_id, ?_⟩
    have hcoord : (fun x : U ↦ (trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀
        (TotalSpace.mk' (Fin n → ℝ) x (F x.1))).2) =ᶠ[𝓝 x₀] fun x : U ↦ F x.1 := by
      filter_upwards [
        (trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x₀),
        Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
          (I := 𝓘(ℝ, Fin n → ℝ)) x₀] with y hy htriv
      rw [TangentBundle.trivializationAt_apply]
      have hy' : y ∈ (chartAt (Fin n → ℝ) x₀).source := by simpa using hy
      have h1 := htriv (F y.1)
      rw [TangentBundle.symmL_trivializationAt_eq_core hy',
        TangentBundle.symmL_trivializationAt_eq_core (by simp),
        Manifold.tangentSpaceOpenEquiv_apply, TangentBundle.coordChange_model_space] at h1
      exact h1
    exact (((contMDiffOn_iff_contDiffOn.mpr hF).comp_contMDiff
      (contMDiff_subtype_val (I := 𝓘(ℝ, Fin n → ℝ)) (n := ∞)) (fun x ↦ x.2))
      x₀).congr_of_eventuallyEq hcoord

/-- Evaluation of `mkOpensFun` on a point of `U`. -/
@[simp] theorem mkOpensFun_apply {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiffOn ℝ ∞ f U) (x : U) :
    mkOpensFun U f hf x = f x.1 := rfl

/-- Evaluation of `mkOpensVF` on a point of `U`. -/
@[simp] theorem mkOpensVF_apply {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ))
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : ContDiffOn ℝ ∞ F U) (x : U) :
    (mkOpensVF U F hF x : Fin n → ℝ) = F x.1 := rfl

/-- Evaluation of `mkSmoothVF` at a point of `Fin n → ℝ`. -/
@[simp] theorem mkSmoothVF_apply {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (hF : ContDiff ℝ ∞ F) (x : Fin n → ℝ) :
    (mkSmoothVF F hF x : Fin n → ℝ) = F x := rfl

/-- Standard coordinate 1-form $dx_i$ on `Fin n → ℝ`. -/
def coordOneForm {n : ℕ} (i : Fin n) : SmoothForm 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ) ℝ 1 :=
  SmoothForm.const (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin n → ℝ) ℝ (0 : Fin 1)
    ((Pi.basisFun ℝ (Fin n)).coord i).toContinuousLinearMap)

/-- Restriction of the coordinate 1-form $dx_i$ to an open subset `U`. -/
def coordOneFormOpens {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ)) (i : Fin n) :
    SmoothForm 𝓘(ℝ, Fin n → ℝ) U ℝ 1 :=
  SmoothForm.mpullback (I := 𝓘(ℝ, Fin n → ℝ)) (I' := 𝓘(ℝ, Fin n → ℝ))
    (Subtype.val : U → Fin n → ℝ)
    (contMDiff_subtype_val (I := 𝓘(ℝ, Fin n → ℝ)) (n := ∞)) (coordOneForm i)

/-- Exposed unfolding lemma for `partialFrame`. -/
theorem partialFrame_apply_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {r m : ℕ} (Z : Fin r → SmoothVF I M) (X : Fin m → SmoothVF I M)
    (k : Fin (m + 1)) (i : Fin (r + k.1)) :
    partialFrame Z X k i =
      Fin.append Z (fun j : Fin k.1 ↦ X ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_lt_succ k.2)⟩) i := rfl

/-- Exposed unfolding lemma for `tailForms`. -/
theorem tailForms_apply_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {m : ℕ} (eta : Fin m → SmoothForm I M ℝ 1) (k : Fin (m + 1))
    (j : Fin (m - k.1)) : tailForms eta k j = eta ⟨k.1 + j.1, by omega⟩ := rfl

private theorem vecCons_one_comp {α β : Type*} (f : α → β) (v : α) :
    (fun i : Fin 1 ↦ f ((![v] : Fin 1 → α) i)) = ![f v] := by ext i; fin_cases i; rfl

@[simp] theorem coordOneForm_apply {n : ℕ} (i : Fin n) (x : Fin n → ℝ)
    (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) : (coordOneForm i).1 x ![v] = v i := by
  rw [coordOneForm, SmoothForm.const_apply]; rfl

@[simp] theorem coordOneFormOpens_apply {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ))
    (i : Fin n) (x : U) (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    (coordOneFormOpens U i).1 x ![v] = v i := by
  rw [coordOneFormOpens, SmoothForm.mpullback_apply, vecCons_one_comp,
    Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    Manifold.tangentSpaceOpenEquiv_apply]
  exact coordOneForm_apply i x.1 v

private theorem smul_smoothForm_apply {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (alpha : SmoothForm I M ℝ k) (x : M) (v : Fin k → TangentSpace I x) :
    (f • alpha).1 x v = f x * alpha.1 x v := SmoothForm.smul_contMDiffMap_apply f alpha x v

theorem mlieBracket_mkSmoothVF_apply {n : ℕ}
    (V W : SmoothVF 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)) (x : Fin n → ℝ) :
    mlieBracket 𝓘(ℝ, Fin n → ℝ) V W x = fderiv ℝ (⇑W) x (V x) - fderiv ℝ (⇑V) x (W x) := by
  rw [congrFun (VectorField.mlieBracket_eq_lieBracket (𝕜 := ℝ) (V := ⇑V) (W := ⇑W)) x]; rfl

theorem mvfderiv_comp_subtype_val_apply {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : TopologicalSpace.Opens (Fin n → ℝ))
    {g : (Fin n → ℝ) → F} {x : U} (hg : DifferentiableAt ℝ g x.1)
    (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    mvfderiv 𝓘(ℝ, Fin n → ℝ) (g ∘ (Subtype.val : U → Fin n → ℝ)) x v = fderiv ℝ g x.1 v := by
  have hsub :=
    ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin n → ℝ)) (n := ∞)) x).mdifferentiableAt (by simp)
  rw [mvfderiv_comp_apply x hg.mdifferentiableAt hsub, Manifold.mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, mvfderiv_eq_fderiv_apply, Manifold.tangentSpaceOpenEquiv_apply]

theorem mlieBracket_mkOpensVF_apply {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ))
    {F₁ F₂ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF₁ : ContDiffOn ℝ ∞ F₁ U) (hF₂ : ContDiffOn ℝ ∞ F₂ U) (x : U) :
    mlieBracket 𝓘(ℝ, Fin n → ℝ) (mkOpensVF U F₁ hF₁) (mkOpensVF U F₂ hF₂) x =
      fderiv ℝ F₂ x.1 (F₁ x.1) - fderiv ℝ F₁ x.1 (F₂ x.1) := by
  let V := mkOpensVF U F₁ hF₁; let W := mkOpensVF U F₂ hF₂
  have hsub_cont : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ (Subtype.val : U → Fin n → ℝ) :=
    contMDiff_subtype_val (I := 𝓘(ℝ, Fin n → ℝ)) (n := ∞)
  have h := mvfderiv_mlieBracket (I := 𝓘(ℝ, Fin n → ℝ))
    (f := (Subtype.val : U → Fin n → ℝ)) (V := fun y : U ↦ V y) (W := fun y : U ↦ W y)
    (hsub_cont x) (by simp)
    (V.contMDiff.mdifferentiableAt (by simp)) (W.contMDiff.mdifferentiableAt (by simp))
  have hW_eq : (fun y : U ↦ mvfderiv 𝓘(ℝ, Fin n → ℝ) (Subtype.val : U → Fin n → ℝ) y (W y)) =
      F₂ ∘ (Subtype.val : U → Fin n → ℝ) :=
    funext fun y ↦ by rw [Manifold.mvfderiv_subtype_val_apply]; rfl
  have hV_eq : (fun y : U ↦ mvfderiv 𝓘(ℝ, Fin n → ℝ) (Subtype.val : U → Fin n → ℝ) y (V y)) =
      F₁ ∘ (Subtype.val : U → Fin n → ℝ) :=
    funext fun y ↦ by rw [Manifold.mvfderiv_subtype_val_apply]; rfl
  rw [Manifold.mvfderiv_subtype_val_apply, hW_eq, hV_eq,
    mvfderiv_comp_subtype_val_apply U
      ((hF₂.differentiableOn (by simp) x.1 x.2).differentiableAt (U.isOpen.mem_nhds x.2)),
    mvfderiv_comp_subtype_val_apply U
      ((hF₁.differentiableOn (by simp) x.1 x.2).differentiableAt (U.isOpen.mem_nhds x.2))] at h
  exact h

private theorem hasDerivAt_coord_line {n : ℕ} (x v : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ (x + t • v) i) (v i) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)

theorem hasDerivAt_B_line (x v : Fin 4 → ℝ) :
    HasDerivAt (fun t : ℝ ↦ (x + t • v) 1 - (x + t • v) 2 * (x + t • v) 3)
      (v 1 - v 2 * x 3 - x 2 * v 3) 0 := by
  refine ((hasDerivAt_coord_line x v 1).fun_sub
    ((hasDerivAt_coord_line x v 2).fun_mul (hasDerivAt_coord_line x v 3))).congr_deriv ?_
  simp only [zero_smul, add_zero]; ring

theorem fderiv_scalar_apply_of_hasDerivAt {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {x v : Fin n → ℝ} (hf : DifferentiableAt ℝ f x) (d : ℝ)
    (h : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) d 0) : fderiv ℝ f x v = d := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  exact (hf0.comp_hasDerivAt 0 hline).unique h

theorem fderiv_vec_apply_of_hasDerivAt {n m : ℕ} (F : (Fin n → ℝ) → (Fin m → ℝ))
    {x v : Fin n → ℝ} (hF : DifferentiableAt ℝ F x) (w : Fin m → ℝ)
    (h : ∀ i : Fin m, HasDerivAt (fun t : ℝ ↦ F (x + t • v) i) (w i) 0) :
    fderiv ℝ F x v = w := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hF0 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hF.hasFDerivAt
  have hpi : HasDerivAt (fun t : ℝ ↦ F (x + t • v)) w 0 :=
    hasDerivAt_iff_hasFDerivAt.mpr (hasFDerivAt_pi.mpr fun i ↦ (h i).hasFDerivAt)
  exact (hF0.comp_hasDerivAt 0 hline).unique hpi

theorem mvfderiv_opens_apply_of_hasDerivAt {n : ℕ}
    (U : TopologicalSpace.Opens (Fin n → ℝ)) {f : (Fin n → ℝ) → ℝ} {x : U}
    (hf : DifferentiableAt ℝ f x.1) (v : Fin n → ℝ) (d : ℝ)
    (h : HasDerivAt (fun t : ℝ ↦ f (x.1 + t • v)) d 0) :
    mvfderiv 𝓘(ℝ, Fin n → ℝ) (fun y : U ↦ f y.1) x (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) = d := by
  let vₜ : TangentSpace 𝓘(ℝ, Fin n → ℝ) x := v
  change mvfderiv 𝓘(ℝ, Fin n → ℝ) (f ∘ (Subtype.val : U → Fin n → ℝ)) x vₜ = d
  rw [mvfderiv_comp_subtype_val_apply U hf]
  exact fderiv_scalar_apply_of_hasDerivAt hf d h

theorem mextDeriv_opens_oneForm_apply {n : ℕ} (U : TopologicalSpace.Opens (Fin n → ℝ))
    (eta : SmoothForm 𝓘(ℝ, Fin n → ℝ) U ℝ 1) (x : U) (v w : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    mextDeriv eta.1 x ![v, w] =
      mvfderiv 𝓘(ℝ, Fin n → ℝ) (fun y : U ↦ eta.1 y ![w]) x v -
        mvfderiv 𝓘(ℝ, Fin n → ℝ) (fun y : U ↦ eta.1 y ![v]) x w := by
  let v₀ : Fin n → ℝ := v; let w₀ : Fin n → ℝ := w
  let V : SmoothVF 𝓘(ℝ, Fin n → ℝ) U := mkOpensVF U (fun _ ↦ v₀) contDiffOn_const
  let W : SmoothVF 𝓘(ℝ, Fin n → ℝ) U := mkOpensVF U (fun _ ↦ w₀) contDiffOn_const
  have h := mextDeriv_oneForm_apply_pair eta V W x
  have hbr : mlieBracket 𝓘(ℝ, Fin n → ℝ) V W x = 0 := by
    rw [mlieBracket_mkOpensVF_apply, fderiv_const_apply, fderiv_const_apply,
      zero_apply, zero_apply, sub_self]; rfl
  have hV : V x = v := by change v₀ = v; rfl
  have hW : W x = w := by change w₀ = w; rfl
  rw [hV, hW, hbr, oneForm_apply_zero eta x, sub_zero] at h; exact h

end CoordinateHelpers

section Example3_1

/-! ### Vector fields and open domain for Example 3.1 -/

/-- Coordinate expression of $Z_1 = (x_2 - x_3 x_4)\partial_{x_2} - x_3 \partial_{x_3} +
x_4 \partial_{x_4}$. -/
def Z1_fun (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![0, x 1 - x 2 * x 3, -x 2, x 3]

/-- Coordinate expression of $Z_2 = \partial_{x_1} - x_3^2 \partial_{x_3} +
(2 x_3 x_4 - x_2)\partial_{x_4}$. -/
def Z2_fun (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![1, 0, -(x 2 ^ 2), 2 * x 2 * x 3 - x 1]

/-- Coordinate expression of $X_1 = x_4 \partial_{x_2} + \partial_{x_3}$. -/
def X1_fun (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![0, x 3, 1, 0]

/-- Coordinate expression of $X_2 = \partial_{x_4}$. -/
def X2_fun (_ : Fin 4 → ℝ) : Fin 4 → ℝ := ![0, 0, 0, 1]

@[simp] theorem Z1_fun_apply (x : Fin 4 → ℝ) :
    Z1_fun x = ![0, x 1 - x 2 * x 3, -x 2, x 3] := rfl

@[simp] theorem Z2_fun_apply (x : Fin 4 → ℝ) :
    Z2_fun x = ![1, 0, -(x 2 ^ 2), 2 * x 2 * x 3 - x 1] := rfl

@[simp] theorem X1_fun_apply (x : Fin 4 → ℝ) : X1_fun x = ![0, x 3, 1, 0] := rfl

@[simp] theorem X2_fun_apply (x : Fin 4 → ℝ) : X2_fun x = ![0, 0, 0, 1] := rfl

theorem contDiff_Z1_fun : ContDiff ℝ ∞ Z1_fun := by
  rw [contDiff_pi]; intro i; fin_cases i <;> dsimp [Z1_fun] <;> fun_prop

theorem contDiff_Z2_fun : ContDiff ℝ ∞ Z2_fun := by
  rw [contDiff_pi]; intro i; fin_cases i <;> dsimp [Z2_fun] <;> fun_prop

theorem contDiff_X1_fun : ContDiff ℝ ∞ X1_fun := by
  rw [contDiff_pi]; intro i; fin_cases i <;> dsimp [X1_fun] <;> fun_prop

theorem contDiff_X2_fun : ContDiff ℝ ∞ X2_fun := by
  rw [contDiff_pi]; intro i; fin_cases i <;> dsimp [X2_fun] <;> fun_prop

/-- Smooth vector field $Z_1$ on $\mathbb{R}^4$. -/
def Z1_ex1 : SmoothVF 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) := mkSmoothVF Z1_fun contDiff_Z1_fun

/-- Smooth vector field $Z_2$ on $\mathbb{R}^4$. -/
def Z2_ex1 : SmoothVF 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) := mkSmoothVF Z2_fun contDiff_Z2_fun

/-- Smooth vector field $X_1$ on $\mathbb{R}^4$. -/
def X1_ex1 : SmoothVF 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) := mkSmoothVF X1_fun contDiff_X1_fun

/-- Smooth vector field $X_2$ on $\mathbb{R}^4$. -/
def X2_ex1 : SmoothVF 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) := mkSmoothVF X2_fun contDiff_X2_fun

/-- Generators $\langle Z_1, Z_2 \rangle$ of the distribution $\mathcal{Z}$. -/
def Z_ex1 : Fin 2 → SmoothVF 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) := ![Z1_ex1, Z2_ex1]

/-- Generators $\langle X_1, X_2 \rangle$. -/
def X_ex1 : Fin 2 → SmoothVF 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) := ![X1_ex1, X2_ex1]

/-- Open domain $U = \{x \in \mathbb{R}^4 : x_2 \neq 0\}$. -/
def openDomainU : TopologicalSpace.Opens (Fin 4 → ℝ) where
  carrier := {x : Fin 4 → ℝ | x 1 ≠ 0}
  is_open' := isOpen_ne.preimage (continuous_apply 1)

theorem openDomainU_mem_iff (x : Fin 4 → ℝ) : x ∈ openDomainU ↔ x 1 ≠ 0 := Iff.rfl

/-- Restriction of $\langle Z_1, Z_2 \rangle$ to an open subset `W : Opens (Fin 4 → ℝ)`. -/
def Z_ex1_on (W : TopologicalSpace.Opens (Fin 4 → ℝ)) :
    Fin 2 → SmoothVF 𝓘(ℝ, Fin 4 → ℝ) W :=
  ![mkOpensVF W Z1_fun contDiff_Z1_fun.contDiffOn, mkOpensVF W Z2_fun contDiff_Z2_fun.contDiffOn]

/-- Restriction of $\langle X_1, X_2 \rangle$ to an open subset `W : Opens (Fin 4 → ℝ)`. -/
def X_ex1_on (W : TopologicalSpace.Opens (Fin 4 → ℝ)) :
    Fin 2 → SmoothVF 𝓘(ℝ, Fin 4 → ℝ) W :=
  ![mkOpensVF W X1_fun contDiff_X1_fun.contDiffOn, mkOpensVF W X2_fun contDiff_X2_fun.contDiffOn]

@[simp] theorem Z_ex1_on_zero (W : TopologicalSpace.Opens (Fin 4 → ℝ)) :
    Z_ex1_on W 0 = mkOpensVF W Z1_fun contDiff_Z1_fun.contDiffOn := rfl

@[simp] theorem Z_ex1_on_one (W : TopologicalSpace.Opens (Fin 4 → ℝ)) :
    Z_ex1_on W 1 = mkOpensVF W Z2_fun contDiff_Z2_fun.contDiffOn := rfl

@[simp] theorem X_ex1_on_zero (W : TopologicalSpace.Opens (Fin 4 → ℝ)) :
    X_ex1_on W 0 = mkOpensVF W X1_fun contDiff_X1_fun.contDiffOn := rfl

@[simp] theorem X_ex1_on_one (W : TopologicalSpace.Opens (Fin 4 → ℝ)) :
    X_ex1_on W 1 = mkOpensVF W X2_fun contDiff_X2_fun.contDiffOn := rfl

@[simp] theorem Z1_ex1_val (x : Fin 4 → ℝ) :
    (Z1_ex1 x : Fin 4 → ℝ) = Z1_fun x := rfl

@[simp] theorem Z2_ex1_val (x : Fin 4 → ℝ) :
    (Z2_ex1 x : Fin 4 → ℝ) = Z2_fun x := rfl

@[simp] theorem X1_ex1_val (x : Fin 4 → ℝ) :
    (X1_ex1 x : Fin 4 → ℝ) = X1_fun x := rfl

@[simp] theorem X2_ex1_val (x : Fin 4 → ℝ) :
    (X2_ex1 x : Fin 4 → ℝ) = X2_fun x := rfl

/-! ### Directional derivatives and Lie brackets -/

theorem fderiv_Z1_fun (x v : Fin 4 → ℝ) :
    fderiv ℝ Z1_fun x v = ![0, v 1 - v 2 * x 3 - x 2 * v 3, -v 2, v 3] := by
  refine fderiv_vec_apply_of_hasDerivAt Z1_fun ((contDiff_Z1_fun.differentiable (by simp)) x) _ ?_
  intro i; fin_cases i <;> dsimp [Z1_fun]
  · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · exact hasDerivAt_B_line x v
  · exact (hasDerivAt_coord_line x v 2).neg
  · exact hasDerivAt_coord_line x v 3

theorem fderiv_Z2_fun (x v : Fin 4 → ℝ) :
    fderiv ℝ Z2_fun x v = ![0, 0, -2 * x 2 * v 2, 2 * v 2 * x 3 + 2 * x 2 * v 3 - v 1] := by
  refine fderiv_vec_apply_of_hasDerivAt Z2_fun ((contDiff_Z2_fun.differentiable (by simp)) x) _ ?_
  intro i; have h1 := hasDerivAt_coord_line x v 1
  have h2 := hasDerivAt_coord_line x v 2; have h3 := hasDerivAt_coord_line x v 3
  fin_cases i <;> dsimp [Z2_fun]
  · exact hasDerivAt_const (0 : ℝ) (1 : ℝ)
  · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · exact ((h2.pow 2).neg).congr_deriv (by simp only [zero_smul, add_zero]; ring)
  · exact (((h2.const_mul 2).fun_mul h3).fun_sub h1).congr_deriv
      (by simp only [zero_smul, add_zero])

theorem fderiv_X1_fun (x v : Fin 4 → ℝ) : fderiv ℝ X1_fun x v = ![0, v 3, 0, 0] := by
  refine fderiv_vec_apply_of_hasDerivAt X1_fun ((contDiff_X1_fun.differentiable (by simp)) x) _ ?_
  intro i; fin_cases i <;> dsimp [X1_fun]
  · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · exact hasDerivAt_coord_line x v 3
  · exact hasDerivAt_const (0 : ℝ) (1 : ℝ)
  · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)

theorem fderiv_X2_fun (x v : Fin 4 → ℝ) : fderiv ℝ X2_fun x v = 0 := by
  have h : X2_fun = fun _ ↦ (![0, 0, 0, 1] : Fin 4 → ℝ) := rfl
  rw [h, fderiv_const_apply]; change (0 : Fin 4 → ℝ) = 0; rfl

/-- Commutation relation $[Z_1, Z_2] = -x_3 Z_1$ showing $\mathcal{Z} = \mathcal{S}(\{Z_1, Z_2\})$
is involutive. -/
theorem mlieBracket_Z1_Z2_ex1 (x : Fin 4 → ℝ) :
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) Z1_ex1 Z2_ex1 x = -x 2 • Z1_ex1 x := by
  rw [mlieBracket_mkSmoothVF_apply]
  change fderiv ℝ Z2_fun x (Z1_fun x) - fderiv ℝ Z1_fun x (Z2_fun x) = -x 2 • Z1_fun x
  rw [fderiv_Z2_fun, fderiv_Z1_fun]; funext i
  fin_cases i <;> simp [Z1_fun, Z2_fun] <;> ring

/-- Commutation relation $[X_1, Z_1] = -X_1$. -/
theorem mlieBracket_X1_Z1_ex1 (x : Fin 4 → ℝ) :
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) X1_ex1 Z1_ex1 x = -X1_ex1 x := by
  rw [mlieBracket_mkSmoothVF_apply]
  change fderiv ℝ Z1_fun x (X1_fun x) - fderiv ℝ X1_fun x (Z1_fun x) = -X1_fun x
  rw [fderiv_Z1_fun, fderiv_X1_fun]; funext i
  fin_cases i <;> simp [Z1_fun, X1_fun]

/-- Commutation relation $[X_1, Z_2] = Z_1 - x_3 X_1$. -/
theorem mlieBracket_X1_Z2_ex1 (x : Fin 4 → ℝ) :
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) X1_ex1 Z2_ex1 x = Z1_ex1 x - x 2 • X1_ex1 x := by
  rw [mlieBracket_mkSmoothVF_apply]
  change fderiv ℝ Z2_fun x (X1_fun x) - fderiv ℝ X1_fun x (Z2_fun x) = Z1_fun x - x 2 • X1_fun x
  rw [fderiv_Z2_fun, fderiv_X1_fun]; funext i
  fin_cases i <;> simp [Z1_fun, Z2_fun, X1_fun] <;> ring

/-- Involutivity of the distribution $\mathcal{Z} = \mathcal{S}(\{Z_1, Z_2\})$ on any open subset
`W : Opens (Fin 4 → ℝ)` with `W ≤ openDomainU`. -/
theorem isInvolutiveDistribution_Z_ex1_on {W : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (hW : W ≤ openDomainU) :
    TauCeti.IsInvolutiveDistribution 𝓘(ℝ, Fin 4 → ℝ) (spanDistribution (Z_ex1_on W)) := by
  have hli : ∀ x : W, LinearIndependent ℝ (fun i : Fin 2 ↦ Z_ex1_on W i x) := by
    intro x; rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_two] at hc
    have hx1 : x.1 1 ≠ 0 := hW x.2
    have h0 : c 1 = 0 := by
      have hev := congrFun hc 0
      change c 0 * 0 + c 1 * 1 = 0 at hev; linarith
    have h2 : c 0 * (-x.1 2) = 0 := by
      have hev := congrFun hc 2
      change c 0 * (-x.1 2) + c 1 * (-(x.1 2 ^ 2)) = 0 at hev
      rw [h0] at hev; linarith
    have h1 : c 0 * (x.1 1 - x.1 2 * x.1 3) = 0 := by
      have hev := congrFun hc 1
      change c 0 * (x.1 1 - x.1 2 * x.1 3) + c 1 * 0 = 0 at hev; linarith
    have hc0 : c 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination h1 - x.1 3 * h2 : c 0 * x.1 1 = 0)).resolve_right hx1
    intro i; fin_cases i <;> assumption
  have hframe : IsDistributionFrameOn 𝓘(ℝ, Fin 4 → ℝ) ∞ (spanDistribution (Z_ex1_on W))
      (fun i x ↦ Z_ex1_on W i x) Set.univ :=
    { contMDiffOn := fun i ↦ (Z_ex1_on W i).contMDiff.contMDiffOn
      linearIndependent := fun _ ↦ hli _
      span_eq := fun _ ↦ rfl }
  have hZ1Z2 : ∀ x : W, mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (Z_ex1_on W 0) (Z_ex1_on W 1) x =
      -x.1 2 • Z_ex1_on W 0 x := fun x ↦ by
    rw [Z_ex1_on_zero, Z_ex1_on_one, mlieBracket_mkOpensVF_apply]
    exact (mlieBracket_mkSmoothVF_apply Z1_ex1 Z2_ex1 x.1).symm.trans (mlieBracket_Z1_Z2_ex1 x.1)
  have hbr_mem : ∀ i j : Fin 2, ∀ x : W,
      mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (Z_ex1_on W i) (Z_ex1_on W j) x ∈
        spanDistribution (Z_ex1_on W) x := by
    intro i j x; fin_cases i <;> fin_cases j
    · rw [mlieBracket_self]; exact Submodule.zero_mem _
    · change mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (Z_ex1_on W 0) (Z_ex1_on W 1) x ∈ _
      rw [hZ1Z2 x]; exact Submodule.smul_mem _ _ (generator_mem_spanDistribution _ 0 x)
    · change mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (Z_ex1_on W 1) (Z_ex1_on W 0) x ∈ _
      rw [mlieBracket_swap, Pi.neg_apply, hZ1Z2 x]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (generator_mem_spanDistribution _ 0 x))
    · rw [mlieBracket_self]; exact Submodule.zero_mem _
  rw [TauCeti.isInvolutiveDistribution_iff]
  intro U hU V Wv hV hWv hVU hWU x hx
  obtain ⟨cV, hcV, hVcV⟩ := hframe.exists_mdifferentiableAt_coeff (by simp) Filter.univ_mem
    ((hV x hx).mdifferentiableAt (hU.mem_nhds hx)) (Filter.eventually_of_mem (hU.mem_nhds hx) hVU)
  obtain ⟨cW, hcW, hWcW⟩ := hframe.exists_mdifferentiableAt_coeff (by simp) Filter.univ_mem
    ((hWv x hx).mdifferentiableAt (hU.mem_nhds hx)) (Filter.eventually_of_mem (hU.mem_nhds hx) hWU)
  have hV_ev : V =ᶠ[𝓝 x] ∑ i : Fin 2, cV i • fun y : W ↦ Z_ex1_on W i y := hVcV
  have hW_ev : Wv =ᶠ[𝓝 x] ∑ j : Fin 2, cW j • fun y : W ↦ Z_ex1_on W j y := hWcW
  rw [hV_ev.mlieBracket_vectorField_eq hW_ev]
  refine TauCeti.mlieBracket_sum_smul_mem (s := Finset.univ)
    (fun i _ ↦ (Z_ex1_on W i).contMDiff.mdifferentiableAt (by simp))
    (fun i _ ↦ generator_mem_spanDistribution (Z_ex1_on W) i x)
    (fun i _ j _ ↦ hbr_mem i j x) (fun i _ ↦ hcV i) (fun j _ ↦ hcW j)

/-! ### Frame determinant and $\mathcal{C}^{\infty}$-structure -/

/-- Standard volume 4-form $dx_1 \wedge dx_2 \wedge dx_3 \wedge dx_4$ on an open subset
`W : Opens (Fin 4 → ℝ)`. -/
def volumeForm4 (W : TopologicalSpace.Opens (Fin 4 → ℝ)) :
    SmoothForm 𝓘(ℝ, Fin 4 → ℝ) W ℝ (2 + 2) :=
  SmoothForm.mpullback (I := 𝓘(ℝ, Fin 4 → ℝ)) (I' := 𝓘(ℝ, Fin 4 → ℝ))
    (Subtype.val : W → Fin 4 → ℝ) (contMDiff_subtype_val (I := 𝓘(ℝ, Fin 4 → ℝ)) (n := ∞))
    (SmoothForm.const
      (ContinuousAlternatingMap.basisForm (Pi.basisFun ℝ (Fin 4))
        ⟨⟨id, Function.injective_id⟩, Iff.rfl⟩))

/-- Frame determinant $\Delta = \det(Z_1, Z_2, X_1, X_2) = -x_2$. -/
theorem det_frame_ex1 (x : Fin 4 → ℝ) :
    Matrix.det (Matrix.of (fun i j : Fin 4 ↦
      Fin.append ![Z1_fun, Z2_fun] ![X1_fun, X2_fun] j x i)) = -x 1 := by
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    ![![0, 1, 0, 0], ![x 1 - x 2 * x 3, 0, x 3, 0],
      ![-x 2, -(x 2 ^ 2), 1, 0], ![x 3, 2 * x 2 * x 3 - x 1, 0, 1]]
  have hM : Matrix.of (fun i j : Fin 4 ↦
      Fin.append ![Z1_fun, Z2_fun] ![X1_fun, X2_fun] j x i) = M := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hM, Matrix.det_fin_four]
  simp only [M, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Pointwise linear independence of $\{Z_1, Z_2, X_1, X_2\}$ on any open subset
`W ≤ openDomainU`. -/
theorem linearIndependent_frame_ex1_on {W : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (hW : W ≤ openDomainU) (x : W) :
    LinearIndependent ℝ (fun j : Fin (2 + 2) ↦ Fin.append (Z_ex1_on W) (X_ex1_on W) j x) := by
  rw [Fintype.linearIndependent_iff]; intro c hsum; rw [Fin.sum_univ_four] at hsum
  have hx1 : x.1 1 ≠ 0 := hW x.2
  have hsum_vec : c 0 • Z1_fun x.1 + c 1 • Z2_fun x.1 + c 2 • X1_fun x.1 + c 3 • X2_fun x.1 = 0 :=
    hsum
  have h0 : c 1 = 0 := by
    have hev := congrFun hsum_vec 0
    change c 0 * 0 + c 1 * 1 + c 2 * 0 + c 3 * 0 = 0 at hev; linarith
  have h2 : -c 0 * x.1 2 + c 2 = 0 := by
    have hev := congrFun hsum_vec 2
    change c 0 * (-x.1 2) + c 1 * (-(x.1 2 ^ 2)) + c 2 * 1 + c 3 * 0 = 0 at hev
    rw [h0] at hev; linarith
  have h1 : c 0 * (x.1 1 - x.1 2 * x.1 3) + c 2 * x.1 3 = 0 := by
    have hev := congrFun hsum_vec 1
    change c 0 * (x.1 1 - x.1 2 * x.1 3) + c 1 * 0 + c 2 * x.1 3 + c 3 * 0 = 0 at hev
    rw [h0] at hev; linarith
  have hc0 : c 0 = 0 :=
    (mul_eq_zero.mp (by linear_combination h1 - x.1 3 * h2 : c 0 * x.1 1 = 0)).resolve_right hx1
  have hc2 : c 2 = 0 := by linear_combination h2 + x.1 2 * hc0
  have hc3 : c 3 = 0 := by
    have hev := congrFun hsum_vec 3
    change c 0 * x.1 3 + c 1 * (2 * x.1 2 * x.1 3 - x.1 1) + c 2 * 0 + c 3 * 1 = 0 at hev
    rw [h0, hc0, hc2] at hev; linarith
  intro i; fin_cases i <;> assumption

/-- Non-vanishing of `frameDet` on `W ≤ openDomainU`. -/
theorem frameDet_ne_zero_ex1 {W : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (hW : W ≤ openDomainU) (x : W) :
    frameDet (volumeForm4 W) (Z_ex1_on W) (X_ex1_on W) x ≠ 0 := by
  refine frameDet_ne_zero (by simp) (fun y h0 ↦ ?_) (linearIndependent_frame_ex1_on hW) x
  let e : Fin (2 + 2) → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y := fun i ↦ Pi.basisFun ℝ (Fin 4) i
  have hev := congrArg (fun φ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y [⋀^Fin (2 + 2)]→L[ℝ] ℝ ↦ φ e) h0
  rw [volumeForm4, SmoothForm.mpullback_apply, SmoothForm.const_apply] at hev
  have hcomp : (fun i : Fin (2 + 2) ↦
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := Fin 4 → ℝ) y.1
        (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (Subtype.val : W → Fin 4 → ℝ) y (e i))) =
      fun i : Fin (2 + 2) ↦ Pi.basisFun ℝ (Fin 4)
        ((⟨⟨id, Function.injective_id⟩, Iff.rfl⟩ : Fin 4 ↪o Fin 4) i) := by
    ext i; rw [Manifold.mfderiv_subtype_val (U := W), ContinuousLinearEquiv.coe_coe,
      Manifold.tangentSpaceOpenEquiv_apply]; rfl
  rw [hcomp, ContinuousAlternatingMap.basisForm_apply_basisTuple] at hev; exact one_ne_zero hev

/-- $\langle X_1, X_2 \rangle$ is a $\mathcal{C}^{\infty}$-structure for $\mathcal{Z}$ on any
open subset `W ≤ openDomainU`. -/
theorem isCInfStructure_ex1_on {W : TopologicalSpace.Opens (Fin 4 → ℝ)} (hW : W ≤ openDomainU) :
    IsCInfStructure (Z_ex1_on W) (X_ex1_on W) := by
  have hli := linearIndependent_frame_ex1_on hW
  have hX1Z1 : ∀ x : W, mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (X_ex1_on W 0) (Z_ex1_on W 0) x =
      -X_ex1_on W 0 x := fun x ↦ by
    rw [X_ex1_on_zero, Z_ex1_on_zero, mlieBracket_mkOpensVF_apply]
    exact (mlieBracket_mkSmoothVF_apply X1_ex1 Z1_ex1 x.1).symm.trans (mlieBracket_X1_Z1_ex1 x.1)
  have hX1Z2 : ∀ x : W, mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (X_ex1_on W 0) (Z_ex1_on W 1) x =
      Z_ex1_on W 0 x - x.1 2 • X_ex1_on W 0 x := fun x ↦ by
    rw [X_ex1_on_zero, Z_ex1_on_one, mlieBracket_mkOpensVF_apply]
    exact (mlieBracket_mkSmoothVF_apply X1_ex1 Z2_ex1 x.1).symm.trans (mlieBracket_X1_Z2_ex1 x.1)
  intro k
  match k with
  | 0 =>
    constructor
    · intro x
      change LinearIndependent ℝ (Fin.snoc (fun a : Fin 2 ↦
          partialFrame (Z_ex1_on W) (X_ex1_on W) 0 a x) (X_ex1_on W 0 x))
      rw [Fintype.linearIndependent_iff]; intro c hsum; rw [Fin.sum_univ_three] at hsum
      have hfull := Fintype.linearIndependent_iff.mp (hli x) ![c 0, c 1, c 2, 0] (by
        rw [Fin.sum_univ_four]
        change c 0 • (Fin.append (Z_ex1_on W) (X_ex1_on W) 0) x +
          c 1 • (Fin.append (Z_ex1_on W) (X_ex1_on W) 1) x +
          c 2 • (Fin.append (Z_ex1_on W) (X_ex1_on W) 2) x +
          (0 : ℝ) • (Fin.append (Z_ex1_on W) (X_ex1_on W) 3) x = 0
        rw [zero_smul, add_zero]
        exact hsum)
      intro i; fin_cases i <;> [exact hfull 0; exact hfull 1; exact hfull 2]
    · intro j; fin_cases j
      · refine ⟨-1, ![0, 0], fun x ↦ ?_⟩
        change mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (X_ex1_on W 0) (Z_ex1_on W 0) x =
          (-1 : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), W; ℝ⟯) x • X_ex1_on W 0 x +
            ∑ l : Fin 2, (![0, 0] l : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), W; ℝ⟯) x •
              partialFrame (Z_ex1_on W) (X_ex1_on W) (0 : Fin 2).castSucc l x
        rw [Fin.sum_univ_two, hX1Z1]; simp only [ContMDiffMap.coe_neg, ContMDiffMap.coe_one,
          Pi.neg_apply, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          ContMDiffMap.coe_zero, Pi.zero_apply, zero_smul, add_zero, neg_one_smul]
      · refine ⟨mkOpensFun W (fun x ↦ -x 2) (contDiff_apply ℝ _ 2).neg.contDiffOn, ![1, 0],
          fun x ↦ ?_⟩
        change mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (X_ex1_on W 0) (Z_ex1_on W 1) x =
          mkOpensFun W (fun x ↦ -x 2) _ x • X_ex1_on W 0 x +
            ∑ l : Fin 2, (![1, 0] l : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), W; ℝ⟯) x •
              partialFrame (Z_ex1_on W) (X_ex1_on W) (0 : Fin 2).castSucc l x
        rw [Fin.sum_univ_two, hX1Z2]
        have hp0 : partialFrame (Z_ex1_on W) (X_ex1_on W) (0 : Fin 2).castSucc 0 x =
            Z_ex1_on W 0 x := rfl
        rw [hp0]
        simp only [mkOpensFun_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          ContMDiffMap.coe_one, ContMDiffMap.coe_zero, Pi.one_apply, Pi.zero_apply, one_smul,
          zero_smul, add_zero]
        rw [sub_eq_add_neg, add_comm, neg_smul]
  | 1 =>
    refine isCInfSymmetry_corank_one (by simp) fun x ↦ ?_
    have h4 : (Fin.snoc (α := fun _ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x)
        (fun a : Fin 3 ↦ partialFrame (Z_ex1_on W) (X_ex1_on W) (1 : Fin 2).castSucc a x)
        (X_ex1_on W 1 x)) = fun j : Fin 4 ↦ Fin.append (Z_ex1_on W) (X_ex1_on W) j x := by
      funext j; fin_cases j <;> rfl
    change LinearIndependent ℝ
      (Fin.snoc (α := fun _ ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x)
        (fun a : Fin 3 ↦ partialFrame (Z_ex1_on W) (X_ex1_on W) (1 : Fin 2).castSucc a x)
        (X_ex1_on W 1 x))
    rw [h4]
    exact hli x

/-- $\langle X_1, X_2 \rangle$ is a $\mathcal{C}^{\infty}$-structure for $\mathcal{Z}$ on
$U = \{x \in \mathbb{R}^4 : x_2 \neq 0\}$. -/
theorem isCInfStructure_ex1 : IsCInfStructure (Z_ex1_on openDomainU) (X_ex1_on openDomainU) :=
  isCInfStructure_ex1_on le_rfl

/-! ### Contracted 1-forms $\omega_1, \omega_2$ and $\mathcal{Z}$-relatedness -/

/-- Contracted 1-form $\omega_1 = x_3^2(x_2 - x_3 x_4) dx_1 + x_3 dx_2 + (x_2 - x_3 x_4) dx_3$. -/
def omega1_ex1 : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 1 :=
  mkSmoothFun (fun x : Fin 4 → ℝ ↦ x 2 ^ 2 * (x 1 - x 2 * x 3)) (by fun_prop) • coordOneForm 0 +
    mkSmoothFun (fun x : Fin 4 → ℝ ↦ x 2) (by fun_prop) • coordOneForm 1 +
    mkSmoothFun (fun x : Fin 4 → ℝ ↦ x 1 - x 2 * x 3) (by fun_prop) • coordOneForm 2

/-- Contracted 1-form $\omega_2 = -(x_2 - x_3 x_4)^2 dx_1 + x_4 dx_2 - x_4^2 dx_3 - x_2 dx_4$. -/
def omega2_ex1 : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 1 :=
  mkSmoothFun (fun x : Fin 4 → ℝ ↦ -((x 1 - x 2 * x 3) ^ 2)) (by fun_prop) • coordOneForm 0 +
    mkSmoothFun (fun x : Fin 4 → ℝ ↦ x 3) (by fun_prop) • coordOneForm 1 +
    mkSmoothFun (fun x : Fin 4 → ℝ ↦ -(x 3 ^ 2)) (by fun_prop) • coordOneForm 2 +
    mkSmoothFun (fun x : Fin 4 → ℝ ↦ -x 1) (by fun_prop) • coordOneForm 3

/-- Restriction of $\omega_1$ to an open subset `W : Opens (Fin 4 → ℝ)`. -/
def omega1_ex1_on (W : TopologicalSpace.Opens (Fin 4 → ℝ)) :
    SmoothForm 𝓘(ℝ, Fin 4 → ℝ) W ℝ 1 :=
  SmoothForm.mpullback (I := 𝓘(ℝ, Fin 4 → ℝ)) (I' := 𝓘(ℝ, Fin 4 → ℝ))
    (Subtype.val : W → Fin 4 → ℝ) (contMDiff_subtype_val (I := 𝓘(ℝ, Fin 4 → ℝ)) (n := ∞)) omega1_ex1

/-- Restriction of $\omega_2$ to an open subset `W : Opens (Fin 4 → ℝ)`. -/
def omega2_ex1_on (W : TopologicalSpace.Opens (Fin 4 → ℝ)) :
    SmoothForm 𝓘(ℝ, Fin 4 → ℝ) W ℝ 1 :=
  SmoothForm.mpullback (I := 𝓘(ℝ, Fin 4 → ℝ)) (I' := 𝓘(ℝ, Fin 4 → ℝ))
    (Subtype.val : W → Fin 4 → ℝ) (contMDiff_subtype_val (I := 𝓘(ℝ, Fin 4 → ℝ)) (n := ∞)) omega2_ex1

@[simp] theorem omega1_ex1_apply (x : Fin 4 → ℝ) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    omega1_ex1.1 x ![v] =
      x 2 ^ 2 * (x 1 - x 2 * x 3) * v 0 + x 2 * v 1 + (x 1 - x 2 * x 3) * v 2 := by
  simp only [omega1_ex1, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, smul_smoothForm_apply, coordOneForm_apply]; rfl

@[simp] theorem omega2_ex1_apply (x : Fin 4 → ℝ) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    omega2_ex1.1 x ![v] =
      -(x 1 - x 2 * x 3) ^ 2 * v 0 + x 3 * v 1 - x 3 ^ 2 * v 2 - x 1 * v 3 := by
  simp only [omega2_ex1, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, smul_smoothForm_apply, coordOneForm_apply]
  change -(x 1 - x 2 * x 3) ^ 2 * v 0 + x 3 * v 1 + -(x 3 ^ 2) * v 2 + -x 1 * v 3 = _; ring

@[simp] theorem omega1_ex1_on_apply (W : TopologicalSpace.Opens (Fin 4 → ℝ))
    (x : W) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (omega1_ex1_on W).1 x ![v] =
      x.1 2 ^ 2 * (x.1 1 - x.1 2 * x.1 3) * v 0 + x.1 2 * v 1 + (x.1 1 - x.1 2 * x.1 3) * v 2 := by
  rw [omega1_ex1_on, SmoothForm.mpullback_apply, vecCons_one_comp, Manifold.mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, Manifold.tangentSpaceOpenEquiv_apply]
  exact omega1_ex1_apply x.1 v

@[simp] theorem omega2_ex1_on_apply (W : TopologicalSpace.Opens (Fin 4 → ℝ))
    (x : W) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (omega2_ex1_on W).1 x ![v] =
      -(x.1 1 - x.1 2 * x.1 3) ^ 2 * v 0 + x.1 3 * v 1 - x.1 3 ^ 2 * v 2 - x.1 1 * v 3 := by
  rw [omega2_ex1_on, SmoothForm.mpullback_apply, vecCons_one_comp, Manifold.mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, Manifold.tangentSpaceOpenEquiv_apply]
  exact omega2_ex1_apply x.1 v

/-- All eight interior product contractions of $\omega_1, \omega_2$ with $Z_1, Z_2, X_1, X_2$. -/
theorem contractions_ex1 (x : Fin 4 → ℝ) :
    contractOneForm Z1_ex1 omega1_ex1 x = 0 ∧ contractOneForm Z2_ex1 omega1_ex1 x = 0 ∧
    contractOneForm Z1_ex1 omega2_ex1 x = 0 ∧ contractOneForm Z2_ex1 omega2_ex1 x = 0 ∧
    contractOneForm X1_ex1 omega1_ex1 x = x 1 ∧ contractOneForm X2_ex1 omega1_ex1 x = 0 ∧
    contractOneForm X1_ex1 omega2_ex1 x = 0 ∧ contractOneForm X2_ex1 omega2_ex1 x = -x 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contractOneForm_apply, omega1_ex1_apply]
    change x 2 ^ 2 * (x 1 - x 2 * x 3) * 0 + x 2 * (x 1 - x 2 * x 3) +
      (x 1 - x 2 * x 3) * (-x 2) = 0; ring
  · rw [contractOneForm_apply, omega1_ex1_apply]
    change x 2 ^ 2 * (x 1 - x 2 * x 3) * 1 + x 2 * 0 +
      (x 1 - x 2 * x 3) * (-(x 2 ^ 2)) = 0; ring
  · rw [contractOneForm_apply, omega2_ex1_apply]
    change -(x 1 - x 2 * x 3) ^ 2 * 0 + x 3 * (x 1 - x 2 * x 3) -
      x 3 ^ 2 * (-x 2) - x 1 * x 3 = 0; ring
  · rw [contractOneForm_apply, omega2_ex1_apply]
    change -(x 1 - x 2 * x 3) ^ 2 * 1 + x 3 * 0 - x 3 ^ 2 * (-(x 2 ^ 2)) -
      x 1 * (2 * x 2 * x 3 - x 1) = 0; ring
  · rw [contractOneForm_apply, omega1_ex1_apply]
    change x 2 ^ 2 * (x 1 - x 2 * x 3) * 0 + x 2 * x 3 +
      (x 1 - x 2 * x 3) * 1 = x 1; ring
  · rw [contractOneForm_apply, omega1_ex1_apply]
    change x 2 ^ 2 * (x 1 - x 2 * x 3) * 0 + x 2 * 0 + (x 1 - x 2 * x 3) * 0 = 0; ring
  · rw [contractOneForm_apply, omega2_ex1_apply]
    change -(x 1 - x 2 * x 3) ^ 2 * 0 + x 3 * x 3 - x 3 ^ 2 * 1 - x 1 * 0 = 0; ring
  · rw [contractOneForm_apply, omega2_ex1_apply]
    change -(x 1 - x 2 * x 3) ^ 2 * 0 + x 3 * 0 - x 3 ^ 2 * 0 - x 1 * 1 = -x 1; ring

/-- Exterior derivative $d\omega_2 = \theta_{22} \wedge \omega_2$ on `W ≤ openDomainU`
(Frobenius integrability of $\omega_2$). -/
theorem mextDeriv_omega2_ex1_on {W : TopologicalSpace.Opens (Fin 4 → ℝ)} (hW : W ≤ openDomainU) :
    ∃ theta22 : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) W ℝ 1,
      ∀ x : W, mextDeriv (omega2_ex1_on W).1 x =
        RoughForm.wedge theta22.1 (omega2_ex1_on W).1 x := by
  have hx1_ne : ∀ x : W, x.1 1 ≠ 0 := fun x ↦ hW x.2
  let theta22 : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) W ℝ 1 :=
    mkOpensFun W (fun x : Fin 4 → ℝ ↦ 2 * x 2 * (x 1 - x 2 * x 3) * (x 1)⁻¹)
      (by fun_prop (disch := intro _ hx; exact hW hx)) • coordOneFormOpens W 0 +
    mkOpensFun W (fun x : Fin 4 → ℝ ↦ 2 * (x 1)⁻¹)
      (by fun_prop (disch := intro _ hx; exact hW hx)) • coordOneFormOpens W 1 +
    mkOpensFun W (fun x : Fin 4 → ℝ ↦ -2 * x 3 * (x 1)⁻¹)
      (by fun_prop (disch := intro _ hx; exact hW hx)) • coordOneFormOpens W 2
  refine ⟨theta22, fun x ↦ ?_⟩; ext vw
  have hvw : vw = ![vw 0, vw 1] := by ext i; fin_cases i <;> rfl
  rw [hvw, mextDeriv_opens_oneForm_apply]
  have hfderiv : ∀ (u w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x),
      mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y : W ↦ (omega2_ex1_on W).1 y ![w]) x u =
        -2 * (x.1 1 - x.1 2 * x.1 3) * (u 1 - u 2 * x.1 3 - x.1 2 * u 3) * w 0 +
          u 3 * w 1 - 2 * x.1 3 * u 3 * w 2 - u 1 * w 3 := by
    intro u w; let w₀ : Fin 4 → ℝ := w; let u₀ : Fin 4 → ℝ := u
    have hdiff : Differentiable ℝ (fun y : Fin 4 → ℝ ↦ -(y 1 - y 2 * y 3) ^ 2 * w₀ 0 +
        y 3 * w₀ 1 - y 3 ^ 2 * w₀ 2 - y 1 * w₀ 3) := by fun_prop
    have hcongr : (fun y : W ↦ (omega2_ex1_on W).1 y ![w]) = fun y : W ↦
        -(y.1 1 - y.1 2 * y.1 3) ^ 2 * w₀ 0 + y.1 3 * w₀ 1 - y.1 3 ^ 2 * w₀ 2 - y.1 1 * w₀ 3 := by
      funext y; exact omega2_ex1_on_apply W y w
    rw [hcongr]; refine mvfderiv_opens_apply_of_hasDerivAt W (hdiff x.1) u₀ _ ?_
    have h1 := hasDerivAt_coord_line x.1 u₀ 1
    have h3 := hasDerivAt_coord_line x.1 u₀ 3; have hB := hasDerivAt_B_line x.1 u₀
    refine ((((((hB.pow 2).neg).mul_const (w₀ 0)).fun_add (h3.mul_const (w₀ 1))).fun_sub
      ((h3.pow 2).mul_const (w₀ 2))).fun_sub (h1.mul_const (w₀ 3))).congr_deriv ?_
    simp only [zero_smul, add_zero]; ring
  rw [hfderiv (vw 0) (vw 1), hfderiv (vw 1) (vw 0)]
  simp only [theta22, SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    RoughForm.wedge_apply_one_one, smul_smoothForm_apply, coordOneFormOpens_apply,
    omega2_ex1_on_apply, mkOpensFun_apply]
  have hx1 : x.1 1 ≠ 0 := hx1_ne x; field_simp [hx1]; ring

/-- Exterior derivative $d\omega_1 = \theta_{11} \wedge \omega_1 + \theta_{12} \wedge \omega_2$
on `W ≤ openDomainU` (differential closure of $\langle \omega_1, \omega_2 \rangle$). -/
theorem mextDeriv_omega1_ex1_on {W : TopologicalSpace.Opens (Fin 4 → ℝ)} (hW : W ≤ openDomainU) :
    ∃ theta11 theta12 : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) W ℝ 1,
      ∀ x : W, mextDeriv (omega1_ex1_on W).1 x =
        RoughForm.wedge theta11.1 (omega1_ex1_on W).1 x +
          RoughForm.wedge theta12.1 (omega2_ex1_on W).1 x := by
  have hx1_ne : ∀ x : W, x.1 1 ≠ 0 := fun x ↦ hW x.2
  let theta11 : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) W ℝ 1 :=
    mkOpensFun W (fun x : Fin 4 → ℝ ↦ -(x 2 * (x 1 - x 2 * x 3)) * (x 1)⁻¹)
      (by fun_prop (disch := intro _ hx; exact hW hx)) • coordOneFormOpens W 0 +
    mkOpensFun W (fun x : Fin 4 → ℝ ↦ x 3 * (x 1)⁻¹)
      (by fun_prop (disch := intro _ hx; exact hW hx)) • coordOneFormOpens W 2
  let theta12 : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) W ℝ 1 :=
    mkOpensFun W (fun x : Fin 4 → ℝ ↦ -(x 2 ^ 3) * (x 1)⁻¹)
      (by fun_prop (disch := intro _ hx; exact hW hx)) • coordOneFormOpens W 0 +
    mkOpensFun W (fun x : Fin 4 → ℝ ↦ -x 2 * (x 1)⁻¹)
      (by fun_prop (disch := intro _ hx; exact hW hx)) • coordOneFormOpens W 2
  refine ⟨theta11, theta12, fun x ↦ ?_⟩; ext vw
  have hvw : vw = ![vw 0, vw 1] := by ext i; fin_cases i <;> rfl
  rw [hvw, mextDeriv_opens_oneForm_apply]
  have hfderiv : ∀ (u w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x),
      mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y : W ↦ (omega1_ex1_on W).1 y ![w]) x u =
        (2 * x.1 2 * u 2 * (x.1 1 - x.1 2 * x.1 3) +
          x.1 2 ^ 2 * (u 1 - u 2 * x.1 3 - x.1 2 * u 3)) * w 0 +
          u 2 * w 1 + (u 1 - u 2 * x.1 3 - x.1 2 * u 3) * w 2 := by
    intro u w; let w₀ : Fin 4 → ℝ := w; let u₀ : Fin 4 → ℝ := u
    have hdiff : Differentiable ℝ (fun y : Fin 4 → ℝ ↦ y 2 ^ 2 * (y 1 - y 2 * y 3) * w₀ 0 +
        y 2 * w₀ 1 + (y 1 - y 2 * y 3) * w₀ 2) := by fun_prop
    have hcongr : (fun y : W ↦ (omega1_ex1_on W).1 y ![w]) = fun y : W ↦
        y.1 2 ^ 2 * (y.1 1 - y.1 2 * y.1 3) * w₀ 0 + y.1 2 * w₀ 1 +
          (y.1 1 - y.1 2 * y.1 3) * w₀ 2 := by funext y; exact omega1_ex1_on_apply W y w
    rw [hcongr]; refine mvfderiv_opens_apply_of_hasDerivAt W (hdiff x.1) u₀ _ ?_
    have h2 := hasDerivAt_coord_line x.1 u₀ 2; have hB := hasDerivAt_B_line x.1 u₀
    refine (((((h2.pow 2).fun_mul hB).mul_const (w₀ 0)).fun_add (h2.mul_const (w₀ 1))).fun_add
      (hB.mul_const (w₀ 2))).congr_deriv ?_
    simp only [zero_smul, add_zero, Pi.pow_apply]; ring
  rw [hfderiv (vw 0) (vw 1), hfderiv (vw 1) (vw 0)]
  simp only [theta11, theta12, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, RoughForm.wedge_apply_one_one, smul_smoothForm_apply,
    coordOneFormOpens_apply, omega1_ex1_on_apply, omega2_ex1_on_apply, mkOpensFun_apply]
  have hx1 : x.1 1 ≠ 0 := hx1_ne x; field_simp [hx1]; ring

/-- $\langle X_1, X_2 \rangle$ and $\langle \omega_1, \omega_2 \rangle$ are $\mathcal{Z}$-related
on any open subset `W ≤ openDomainU` (Example 3.1, Step 1). -/
theorem areZRelated_ex1_on {W : TopologicalSpace.Opens (Fin 4 → ℝ)} (hW : W ≤ openDomainU) :
    AreZRelated (Z_ex1_on W) (X_ex1_on W) ![omega1_ex1_on W, omega2_ex1_on W] := by
  let eta : Fin 2 → SmoothForm 𝓘(ℝ, Fin 4 → ℝ) W ℝ 1 := ![omega1_ex1_on W, omega2_ex1_on W]
  have hx1_ne : ∀ x : W, x.1 1 ≠ 0 := fun x ↦ hW x.2
  have h1X1 : ∀ x : W, (omega1_ex1_on W).1 x ![X_ex1_on W 0 x] = x.1 1 := fun x ↦ by
    rw [omega1_ex1_on_apply]
    change x.1 2 ^ 2 * (x.1 1 - x.1 2 * x.1 3) * 0 + x.1 2 * x.1 3 +
      (x.1 1 - x.1 2 * x.1 3) * 1 = x.1 1; ring
  have h1X2 : ∀ x : W, (omega1_ex1_on W).1 x ![X_ex1_on W 1 x] = 0 := fun x ↦ by
    rw [omega1_ex1_on_apply]
    change x.1 2 ^ 2 * (x.1 1 - x.1 2 * x.1 3) * 0 + x.1 2 * 0 +
      (x.1 1 - x.1 2 * x.1 3) * 0 = 0; ring
  have h2X1 : ∀ x : W, (omega2_ex1_on W).1 x ![X_ex1_on W 0 x] = 0 := fun x ↦ by
    rw [omega2_ex1_on_apply]
    change -(x.1 1 - x.1 2 * x.1 3) ^ 2 * 0 + x.1 3 * x.1 3 - x.1 3 ^ 2 * 1 - x.1 1 * 0 = 0; ring
  have h2X2 : ∀ x : W, (omega2_ex1_on W).1 x ![X_ex1_on W 1 x] = -x.1 1 := fun x ↦ by
    rw [omega2_ex1_on_apply]
    change -(x.1 1 - x.1 2 * x.1 3) ^ 2 * 0 + x.1 3 * 0 - x.1 3 ^ 2 * 0 - x.1 1 * 1 = -x.1 1; ring
  have hZ1_w1 : ∀ x : W, (omega1_ex1_on W).1 x ![Z_ex1_on W 0 x] = 0 := fun x ↦ by
    rw [omega1_ex1_on_apply]
    change x.1 2 ^ 2 * (x.1 1 - x.1 2 * x.1 3) * 0 + x.1 2 * (x.1 1 - x.1 2 * x.1 3) +
      (x.1 1 - x.1 2 * x.1 3) * (-x.1 2) = 0; ring
  have hZ2_w1 : ∀ x : W, (omega1_ex1_on W).1 x ![Z_ex1_on W 1 x] = 0 := fun x ↦ by
    rw [omega1_ex1_on_apply]
    change x.1 2 ^ 2 * (x.1 1 - x.1 2 * x.1 3) * 1 + x.1 2 * 0 +
      (x.1 1 - x.1 2 * x.1 3) * (-(x.1 2 ^ 2)) = 0; ring
  have hZ1_w2 : ∀ x : W, (omega2_ex1_on W).1 x ![Z_ex1_on W 0 x] = 0 := fun x ↦ by
    rw [omega2_ex1_on_apply]
    change -(x.1 1 - x.1 2 * x.1 3) ^ 2 * 0 + x.1 3 * (x.1 1 - x.1 2 * x.1 3) -
      x.1 3 ^ 2 * (-x.1 2) - x.1 1 * x.1 3 = 0; ring
  have hZ2_w2 : ∀ x : W, (omega2_ex1_on W).1 x ![Z_ex1_on W 1 x] = 0 := fun x ↦ by
    rw [omega2_ex1_on_apply]
    change -(x.1 1 - x.1 2 * x.1 3) ^ 2 * 1 + x.1 3 * 0 - x.1 3 ^ 2 * (-(x.1 2 ^ 2)) -
      x.1 1 * (2 * x.1 2 * x.1 3 - x.1 1) = 0; ring
  have hchar_le : ∀ (k : Fin 2) (x : W), characteristicDistribution (tailForms eta k.castSucc) x ≤
      spanDistribution (partialFrame (Z_ex1_on W) (X_ex1_on W) k.castSucc) x := by
    intro k x v hv; rw [mem_characteristicDistribution_iff] at hv
    have hli := linearIndependent_frame_ex1_on hW x
    have htop : Submodule.span ℝ (Set.range (fun j : Fin 4 ↦
        Fin.append (Z_ex1_on W) (X_ex1_on W) j x)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq; rw [finrank_span_eq_card hli, Fintype.card_fin]
      exact (Module.finrank_fin_fun ℝ).symm
    let bas : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) := Module.Basis.mk hli htop.ge
    let c := bas.repr v
    have hv_sum : v = c 0 • Z_ex1_on W 0 x + c 1 • Z_ex1_on W 1 x +
        c 2 • X_ex1_on W 0 x + c 3 • X_ex1_on W 1 x := by
      have hs := bas.sum_repr v; rw [Fin.sum_univ_four] at hs
      have hb0 : bas 0 = Z_ex1_on W 0 x := Module.Basis.mk_apply _ _ 0
      have hb1 : bas 1 = Z_ex1_on W 1 x := Module.Basis.mk_apply _ _ 1
      have hb2 : bas 2 = X_ex1_on W 0 x := Module.Basis.mk_apply _ _ 2
      have hb3 : bas 3 = X_ex1_on W 1 x := Module.Basis.mk_apply _ _ 3
      rw [hb0, hb1, hb2, hb3] at hs; exact hs.symm
    have heval2 : (omega2_ex1_on W).1 x ![v] = -c 3 * x.1 1 := by
      rw [hv_sum, oneForm_apply_add, oneForm_apply_add, oneForm_apply_add, oneForm_apply_smul,
        oneForm_apply_smul, oneForm_apply_smul, oneForm_apply_smul, hZ1_w2 x, hZ2_w2 x,
        h2X1 x, h2X2 x]; ring
    have hc3 : c 3 = 0 := by
      have h0 : (omega2_ex1_on W).1 x ![v] = 0 := by
        fin_cases k
        · have h := hv ⟨1, by decide⟩; rw [tailForms_apply_def] at h; exact h
        · have h := hv ⟨0, by decide⟩; rw [tailForms_apply_def] at h; exact h
      rw [heval2] at h0; exact neg_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (hx1_ne x))
    fin_cases k
    · have heval1 : (omega1_ex1_on W).1 x ![v] = c 2 * x.1 1 := by
        rw [hv_sum, oneForm_apply_add, oneForm_apply_add, oneForm_apply_add, oneForm_apply_smul,
          oneForm_apply_smul, oneForm_apply_smul, oneForm_apply_smul, hZ1_w1 x, hZ2_w1 x,
          h1X1 x, h1X2 x]; ring
      have hc2 : c 2 = 0 := by
        have h0 : (omega1_ex1_on W).1 x ![v] = 0 := by
          have h := hv ⟨0, by decide⟩; rw [tailForms_apply_def] at h; exact h
        rw [heval1] at h0; exact (mul_eq_zero.mp h0).resolve_right (hx1_ne x)
      rw [hv_sum, hc2, hc3, zero_smul, zero_smul, add_zero, add_zero]
      have h0 : Z_ex1_on W 0 x = partialFrame (Z_ex1_on W) (X_ex1_on W) (0 : Fin 2).castSucc 0 x :=
        rfl
      have h1 : Z_ex1_on W 1 x = partialFrame (Z_ex1_on W) (X_ex1_on W) (0 : Fin 2).castSucc 1 x :=
        rfl
      rw [h0, h1]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (generator_mem_spanDistribution _ 0 x))
        (Submodule.smul_mem _ _ (generator_mem_spanDistribution _ 1 x))
    · rw [hv_sum, hc3, zero_smul, add_zero]
      have h0 : Z_ex1_on W 0 x = partialFrame (Z_ex1_on W) (X_ex1_on W) (1 : Fin 2).castSucc 0 x :=
        rfl
      have h1 : Z_ex1_on W 1 x = partialFrame (Z_ex1_on W) (X_ex1_on W) (1 : Fin 2).castSucc 1 x :=
        rfl
      have h2 : X_ex1_on W 0 x = partialFrame (Z_ex1_on W) (X_ex1_on W) (1 : Fin 2).castSucc 2 x :=
        rfl
      rw [h0, h1, h2]; exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (generator_mem_spanDistribution _ 0 x))
        (Submodule.smul_mem _ _ (generator_mem_spanDistribution _ 1 x)))
        (Submodule.smul_mem _ _ (generator_mem_spanDistribution _ 2 x))
  have hchar_eq : ∀ (k : Fin 2) (x : W), characteristicDistribution (tailForms eta k.castSucc) x =
      spanDistribution (partialFrame (Z_ex1_on W) (X_ex1_on W) k.castSucc) x := by
    intro k x; refine le_antisymm (hchar_le k x)
      (spanDistribution_le_characteristicDistribution _ _ ?_ x)
    intro j; rw [mem_annihilatorForms_iff]; intro a y
    fin_cases k
    · fin_cases j <;> fin_cases a
      · exact hZ1_w1 y
      · exact hZ2_w1 y
      · exact hZ1_w2 y
      · exact hZ2_w2 y
    · fin_cases j; fin_cases a
      · exact hZ1_w2 y
      · exact hZ2_w2 y
      · exact h2X1 y
  refine ⟨isCInfStructure_ex1_on hW, ⟨fun x ↦ ?_, by simpa using hchar_eq 0, fun k i ↦ ?_⟩,
    hchar_eq⟩
  · rw [Fintype.linearIndependent_iff]; intro c hsum; rw [Fin.sum_univ_two] at hsum
    have h0 : c 0 * x.1 1 = 0 := by
      have hev := congrArg (fun φ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x [⋀^Fin 1]→L[ℝ] ℝ ↦
        φ ![X_ex1_on W 0 x]) hsum
      simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.coe_zero, Pi.zero_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, h1X1 x, h2X1 x, mul_zero, add_zero] at hev
      exact hev
    have h1 : c 1 * (-x.1 1) = 0 := by
      have hev := congrArg (fun φ : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x [⋀^Fin 1]→L[ℝ] ℝ ↦
        φ ![X_ex1_on W 1 x]) hsum
      simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.coe_zero, Pi.zero_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, h1X2 x, h2X2 x, mul_zero, zero_add] at hev
      exact hev
    intro j; fin_cases j
    · exact (mul_eq_zero.mp h0).resolve_right (hx1_ne x)
    · exact (mul_eq_zero.mp h1).resolve_right (neg_ne_zero.mpr (hx1_ne x))
  · obtain ⟨theta11, theta12, htheta1⟩ := mextDeriv_omega1_ex1_on hW
    obtain ⟨theta22, htheta22⟩ := mextDeriv_omega2_ex1_on hW
    fin_cases k
    · fin_cases i
      · refine ⟨![theta11, theta12], fun x ↦ ?_⟩
        change mextDeriv (omega1_ex1_on W).1 x = ∑ j : Fin 2,
          RoughForm.wedge ((![theta11,
            theta12] : Fin 2 → _) j).1 (tailForms eta (0 : Fin 2).castSucc j).1 x
        rw [Fin.sum_univ_two]; exact htheta1 x
      · refine ⟨![0, theta22], fun x ↦ ?_⟩
        change mextDeriv (omega2_ex1_on W).1 x = ∑ j : Fin 2,
          RoughForm.wedge ((![0,
            theta22] : Fin 2 → _) j).1 (tailForms eta (0 : Fin 2).castSucc j).1 x
        rw [Fin.sum_univ_two]
        change mextDeriv (omega2_ex1_on W).1 x =
          RoughForm.wedge (0 : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) W ℝ 1).1 (omega1_ex1_on W).1 x +
            RoughForm.wedge theta22.1 (omega2_ex1_on W).1 x
        have hz : RoughForm.wedge (0 : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) W ℝ 1).1
            (omega1_ex1_on W).1 x = 0 := by ext vw; simp
        rw [hz, zero_add]; exact htheta22 x
    · fin_cases i; refine ⟨![theta22], fun x ↦ ?_⟩
      change mextDeriv (omega2_ex1_on W).1 x = ∑ j : Fin 1,
        RoughForm.wedge ((![theta22] : Fin 1 → _) j).1 (tailForms eta (1 : Fin 2).castSucc j).1 x
      rw [Fin.sum_univ_one]; exact htheta22 x

/-- $\langle X_1, X_2 \rangle$ and $\langle \omega_1, \omega_2 \rangle$ are $\mathcal{Z}$-related
on $U = \{x \in \mathbb{R}^4 : x_2 \neq 0\}$ (Example 3.1). -/
theorem areZRelated_ex1 :
    AreZRelated (Z_ex1_on openDomainU) (X_ex1_on openDomainU)
      ![omega1_ex1_on openDomainU, omega2_ex1_on openDomainU] :=
  areZRelated_ex1_on le_rfl

/-! ### First integral $I_2$ and pullback reduction -/

/-- Open domain $U_2 = \{x \in \mathbb{R}^4 : x_2 \neq 0,\, x_2 - x_3 x_4 \neq 0\}$ on which
$I_2$ and $\mu_2$ are smooth. -/
def openDomainU2 : TopologicalSpace.Opens (Fin 4 → ℝ) where
  carrier := {x : Fin 4 → ℝ | x 1 ≠ 0 ∧ x 1 - x 2 * x 3 ≠ 0}
  is_open' := (isOpen_ne.preimage (continuous_apply 1)).inter
    (isOpen_ne.preimage ((continuous_apply 1).sub ((continuous_apply 2).mul (continuous_apply 3))))

theorem openDomainU2_mem_iff (x : Fin 4 → ℝ) :
    x ∈ openDomainU2 ↔ x 1 ≠ 0 ∧ x 1 - x 2 * x 3 ≠ 0 := Iff.rfl

/-- Inclusion $U_2 \le U$. -/
theorem openDomainU2_le_openDomainU : openDomainU2 ≤ openDomainU := fun _ hx ↦ hx.1

/-- Coordinate expression of the first integral $I_2$. -/
def I2_fun (x : Fin 4 → ℝ) : ℝ := x 0 + x 3 / (x 1 - x 2 * x 3)

/-- Coordinate expression of the integrating factor $\mu_2$. -/
def mu2_fun (x : Fin 4 → ℝ) : ℝ := -((x 1 - x 2 * x 3) ^ 2)⁻¹

theorem contDiffOn_I2_fun {W : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (hW : W ≤ openDomainU2) : ContDiffOn ℝ ∞ I2_fun W := by
  unfold I2_fun; fun_prop (disch := intro _ hx; exact (hW hx).2)

theorem contDiffOn_mu2_fun {W : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (hW : W ≤ openDomainU2) : ContDiffOn ℝ ∞ mu2_fun W := by
  unfold mu2_fun; fun_prop (disch := intro _ hx; exact pow_ne_zero 2 (hW hx).2)

/-- First integral $I_2(x) = x_1 + \frac{x_4}{x_2 - x_3 x_4}$. -/
def I2_ex1 : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), openDomainU2; ℝ⟯ :=
  mkOpensFun openDomainU2 I2_fun (contDiffOn_I2_fun le_rfl)

/-- Integrating factor $\mu_2(x) = -(x_2 - x_3 x_4)^{-2}$. -/
def mu2_ex1 : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), openDomainU2; ℝ⟯ :=
  mkOpensFun openDomainU2 mu2_fun (contDiffOn_mu2_fun le_rfl)

@[simp] theorem mu2_ex1_apply (x : openDomainU2) :
    mu2_ex1 x = -((x.1 1 - x.1 2 * x.1 3) ^ 2)⁻¹ := rfl

/-- $dI_2 = \mu_2 \, \omega_2$ on $U_2$. -/
theorem mextDeriv_I2_ex1 :
    mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 0 (SmoothForm.ofFunction I2_ex1) =
      mu2_ex1 • omega2_ex1_on openDomainU2 := by
  ext x vw; have hvw : vw = ![vw 0] := by ext i; fin_cases i; rfl
  rw [hvw, mextDerivₗ_apply, SmoothForm.coe_ofFunction, TauCeti.mextDeriv_ofFunction_apply,
    smul_smoothForm_apply, omega2_ex1_on_apply]
  let v₀ : Fin 4 → ℝ := vw 0
  have hB : x.1 1 - x.1 2 * x.1 3 ≠ 0 := x.2.2
  have hdiff : DifferentiableAt ℝ I2_fun x.1 :=
    ((contDiffOn_I2_fun le_rfl).differentiableOn (by simp) x.1 x.2).differentiableAt
      (openDomainU2.isOpen.mem_nhds x.2)
  have hderiv : mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, ℝ) I2_ex1 x (vw 0) =
      (v₀ 0 * (x.1 1 - x.1 2 * x.1 3) ^ 2 + v₀ 3 * (x.1 1 - x.1 2 * x.1 3) -
        x.1 3 * (v₀ 1 - v₀ 2 * x.1 3 - x.1 2 * v₀ 3)) / (x.1 1 - x.1 2 * x.1 3) ^ 2 := by
    refine mvfderiv_opens_apply_of_hasDerivAt openDomainU2 hdiff v₀ _ ?_
    have h0 := hasDerivAt_coord_line x.1 v₀ 0; have h3 := hasDerivAt_coord_line x.1 v₀ 3
    have hB_line := hasDerivAt_B_line x.1 v₀
    have hB0 : (x.1 + (0 : ℝ) • v₀) 1 - (x.1 + (0 : ℝ) • v₀) 2 * (x.1 + (0 : ℝ) • v₀) 3 ≠ 0 := by
      simpa using hB
    change HasDerivAt ((fun t : ℝ ↦ (x.1 + t • v₀) 0) +
      (fun t : ℝ ↦ (x.1 + t • v₀) 3) /
        (fun t : ℝ ↦ (x.1 + t • v₀) 1 - (x.1 + t • v₀) 2 * (x.1 + t • v₀) 3)) _ 0
    refine (h0.fun_add (h3.fun_div hB_line hB0)).congr_deriv ?_
    simp only [zero_smul, add_zero]; field_simp [hB]; ring
  rw [hderiv]; change (v₀ 0 * (x.1 1 - x.1 2 * x.1 3) ^ 2 + v₀ 3 * (x.1 1 - x.1 2 * x.1 3) -
      x.1 3 * (v₀ 1 - v₀ 2 * x.1 3 - x.1 2 * v₀ 3)) / (x.1 1 - x.1 2 * x.1 3) ^ 2 =
    -((x.1 1 - x.1 2 * x.1 3) ^ 2)⁻¹ * (-(x.1 1 - x.1 2 * x.1 3) ^ 2 * v₀ 0 + x.1 3 * v₀ 1 -
      x.1 3 ^ 2 * v₀ 2 - x.1 1 * v₀ 3)
  field_simp [hB]; ring

/-- $I_2$ is annihilated by $Z_1, Z_2, X_1$: $Z_1(I_2) = 0$, $Z_2(I_2) = 0$, $X_1(I_2) = 0$. -/
theorem vfDeriv_I2_ex1 (x : openDomainU2) :
    vfDeriv (Z_ex1_on openDomainU2 0) I2_ex1 x = 0 ∧
    vfDeriv (Z_ex1_on openDomainU2 1) I2_ex1 x = 0 ∧
    vfDeriv (X_ex1_on openDomainU2 0) I2_ex1 x = 0 := by
  have hd := congrArg (fun α : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) openDomainU2 ℝ 1 ↦ α.1 x) mextDeriv_I2_ex1
  have h0 : (omega2_ex1_on openDomainU2).1 x ![Z_ex1_on openDomainU2 0 x] = 0 := by
    rw [omega2_ex1_on_apply]
    change -(x.1 1 - x.1 2 * x.1 3) ^ 2 * 0 + x.1 3 * (x.1 1 - x.1 2 * x.1 3) -
      x.1 3 ^ 2 * (-x.1 2) - x.1 1 * x.1 3 = 0; ring
  have h1 : (omega2_ex1_on openDomainU2).1 x ![Z_ex1_on openDomainU2 1 x] = 0 := by
    rw [omega2_ex1_on_apply]
    change -(x.1 1 - x.1 2 * x.1 3) ^ 2 * 1 + x.1 3 * 0 - x.1 3 ^ 2 * (-(x.1 2 ^ 2)) -
      x.1 1 * (2 * x.1 2 * x.1 3 - x.1 1) = 0; ring
  have h2 : (omega2_ex1_on openDomainU2).1 x ![X_ex1_on openDomainU2 0 x] = 0 := by
    rw [omega2_ex1_on_apply]
    change -(x.1 1 - x.1 2 * x.1 3) ^ 2 * 0 + x.1 3 * x.1 3 - x.1 3 ^ 2 * 1 - x.1 1 * 0 = 0; ring
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (fun φ ↦ φ ![Z_ex1_on openDomainU2 0 x]) hd
    rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction, TauCeti.mextDeriv_ofFunction_apply,
      smul_smoothForm_apply, h0, mul_zero] at h; rw [vfDeriv_apply]; exact h
  · have h := congrArg (fun φ ↦ φ ![Z_ex1_on openDomainU2 1 x]) hd
    rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction, TauCeti.mextDeriv_ofFunction_apply,
      smul_smoothForm_apply, h1, mul_zero] at h; rw [vfDeriv_apply]; exact h
  · have h := congrArg (fun φ ↦ φ ![X_ex1_on openDomainU2 0 x]) hd
    rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction, TauCeti.mextDeriv_ofFunction_apply,
      smul_smoothForm_apply, h2, mul_zero] at h; rw [vfDeriv_apply]; exact h

/-- Domain $N_1(C_2) = \{(x_1, x_2, x_3) \in \mathbb{R}^3 : 1 + x_3(C_2 - x_1) \neq 0\}$ of the
level-set parametrization $\iota_2(C_2)$. -/
def openDomainN1 (C2 : ℝ) : TopologicalSpace.Opens (Fin 3 → ℝ) where
  carrier := {y : Fin 3 → ℝ | 1 + y 2 * (C2 - y 0) ≠ 0}
  is_open' := isOpen_ne.preimage
    (continuous_const.add ((continuous_apply 2).mul (continuous_const.sub (continuous_apply 0))))

/-- Coordinate expression of $\iota_2(C_2)(x_1, x_2, x_3) =
(x_1, x_2, x_3, x_2(C_2 - x_1)/(1 + x_3(C_2 - x_1)))$. -/
def iota2_fun (C2 : ℝ) (y : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![y 0, y 1, y 2, y 1 * (C2 - y 0) / (1 + y 2 * (C2 - y 0))]

theorem contDiffOn_iota2_fun (C2 : ℝ) : ContDiffOn ℝ ∞ (iota2_fun C2) (openDomainN1 C2) := by
  rw [contDiffOn_pi]; intro i
  fin_cases i <;> dsimp [iota2_fun] <;> fun_prop (disch := intro _ hy; exact hy)

/-- Level-set immersion $\iota_2(C_2) : N_1(C_2) \to \mathbb{R}^4$. -/
def iota2_ex1 (C2 : ℝ) (y : openDomainN1 C2) : Fin 4 → ℝ := iota2_fun C2 y.1

/-- Smoothness of $\iota_2(C_2)$. -/
theorem contMDiff_iota2_ex1 (C2 : ℝ) :
    ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ (iota2_ex1 C2) :=
  (contMDiffOn_iff_contDiffOn.mpr (contDiffOn_iota2_fun C2)).comp_contMDiff
    (contMDiff_subtype_val (I := 𝓘(ℝ, Fin 3 → ℝ)) (n := ∞)) (fun y ↦ y.2)

/-- For $y_2 \neq 0$, $\iota_2(C_2)(y) \in U_2$ and $I_2(\iota_2(C_2)(y)) = C_2$. -/
theorem iota2_ex1_mem_U2_and_I2 (C2 : ℝ) (y : openDomainN1 C2) (hy1 : y.1 1 ≠ 0) :
    ∃ hU2 : iota2_ex1 C2 y ∈ openDomainU2, I2_ex1 ⟨iota2_ex1 C2 y, hU2⟩ = C2 := by
  have hD : 1 + y.1 2 * (C2 - y.1 0) ≠ 0 := y.2
  have heq : y.1 1 - y.1 2 * (y.1 1 * (C2 - y.1 0) / (1 + y.1 2 * (C2 - y.1 0))) =
      y.1 1 / (1 + y.1 2 * (C2 - y.1 0)) := by field_simp [hD]; ring
  have hB : iota2_ex1 C2 y 1 - iota2_ex1 C2 y 2 * iota2_ex1 C2 y 3 ≠ 0 := by
    change y.1 1 - y.1 2 * (y.1 1 * (C2 - y.1 0) / (1 + y.1 2 * (C2 - y.1 0))) ≠ 0
    rw [heq]; exact div_ne_zero hy1 hD
  refine ⟨show iota2_ex1 C2 y ∈ openDomainU2 from ⟨hy1, hB⟩, ?_⟩
  change y.1 0 + (y.1 1 * (C2 - y.1 0) / (1 + y.1 2 * (C2 - y.1 0))) /
    (y.1 1 - y.1 2 * (y.1 1 * (C2 - y.1 0) / (1 + y.1 2 * (C2 - y.1 0)))) = C2
  rw [heq, div_div_div_cancel_right₀ hD, mul_div_cancel_left₀ _ hy1, add_sub_cancel]

private theorem fderiv_iota2_fun (C2 : ℝ) {y : Fin 3 → ℝ} (hy : y ∈ openDomainN1 C2)
    (v : Fin 3 → ℝ) :
    fderiv ℝ (iota2_fun C2) y v = ![v 0, v 1, v 2,
      ((v 1 * (C2 - y 0) - y 1 * v 0) * (1 + y 2 * (C2 - y 0)) -
        y 1 * (C2 - y 0) * (v 2 * (C2 - y 0) - y 2 * v 0)) / (1 + y 2 * (C2 - y 0)) ^ 2] := by
  have hdiff : DifferentiableAt ℝ (iota2_fun C2) y :=
    ((contDiffOn_iota2_fun C2).differentiableOn (by simp) y hy).differentiableAt
      ((openDomainN1 C2).isOpen.mem_nhds hy)
  refine fderiv_vec_apply_of_hasDerivAt (iota2_fun C2) hdiff _ ?_; intro i
  have h0 := hasDerivAt_coord_line y v 0
  have h1 := hasDerivAt_coord_line y v 1; have h2 := hasDerivAt_coord_line y v 2
  fin_cases i <;> dsimp [iota2_fun]
  · exact h0
  · exact h1
  · exact h2
  · have hN : HasDerivAt (fun t : ℝ ↦ (y + t • v) 1 * (C2 - (y + t • v) 0))
        (v 1 * (C2 - y 0) - y 1 * v 0) 0 := by
      refine (h1.fun_mul ((hasDerivAt_const (0 : ℝ) C2).fun_sub h0)).congr_deriv ?_
      simp only [zero_smul, add_zero]; ring
    have hD_line : HasDerivAt (fun t : ℝ ↦ 1 + (y + t • v) 2 * (C2 - (y + t • v) 0))
        (v 2 * (C2 - y 0) - y 2 * v 0) 0 := by
      refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
        (h2.fun_mul ((hasDerivAt_const (0 : ℝ) C2).fun_sub h0))).congr_deriv ?_
      simp only [zero_smul, add_zero]; ring
    have hD0 : 1 + (y + (0 : ℝ) • v) 2 * (C2 - (y + (0 : ℝ) • v) 0) ≠ 0 := by
      simp only [zero_smul, add_zero]; exact hy
    exact (hN.fun_div hD_line hD0).congr_deriv (by simp only [zero_smul, add_zero])

private theorem mfderiv_iota2_ex1_apply (C2 : ℝ) (y : openDomainN1 C2)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (iota2_ex1 C2) y v =
      fderiv ℝ (iota2_fun C2) y.1 v := by
  have hdiff : DifferentiableAt ℝ (iota2_fun C2) y.1 :=
    ((contDiffOn_iota2_fun C2).differentiableOn (by simp) y.1 y.2).differentiableAt
      ((openDomainN1 C2).isOpen.mem_nhds y.2)
  exact mvfderiv_comp_subtype_val_apply (openDomainN1 C2) hdiff v

/-- Pullback of $\omega_2$ along $\iota_2(C_2)$ vanishes: $\iota_2(C_2)^* \omega_2 = 0$. -/
theorem mpullback_iota2_omega2 (C2 : ℝ) :
    SmoothForm.mpullback (iota2_ex1 C2) (contMDiff_iota2_ex1 C2) omega2_ex1 = 0 := by
  ext y vw; have hvw : vw = ![vw 0] := by ext i; fin_cases i; rfl
  rw [hvw]
  change (SmoothForm.mpullback (iota2_ex1 C2) (contMDiff_iota2_ex1 C2) omega2_ex1).1 y ![vw 0] = 0
  rw [SmoothForm.mpullback_apply, vecCons_one_comp, omega2_ex1_apply, mfderiv_iota2_ex1_apply,
    fderiv_iota2_fun C2 y.2 (vw 0)]
  change -(y.1 1 - y.1 2 * (y.1 1 * (C2 - y.1 0) / (1 + y.1 2 * (C2 - y.1 0)))) ^ 2 * vw 0 0 +
      (y.1 1 * (C2 - y.1 0) / (1 + y.1 2 * (C2 - y.1 0))) * vw 0 1 -
      (y.1 1 * (C2 - y.1 0) / (1 + y.1 2 * (C2 - y.1 0))) ^ 2 * vw 0 2 -
      y.1 1 * (((vw 0 1 * (C2 - y.1 0) - y.1 1 * vw 0 0) * (1 + y.1 2 * (C2 - y.1 0)) -
        y.1 1 * (C2 - y.1 0) * (vw 0 2 * (C2 - y.1 0) - y.1 2 * vw 0 0)) /
        (1 + y.1 2 * (C2 - y.1 0)) ^ 2) = 0
  have hD : 1 + y.1 2 * (C2 - y.1 0) ≠ 0 := y.2
  have hD' : 1 + C2 * y.1 2 - y.1 0 * y.1 2 ≠ 0 := by convert hD using 1; ring
  field_simp [hD, hD']; ring

/-- Reduced 1-form $\widetilde{\omega}_1 = \frac{x_2 x_3^2}{1 + x_3(C_2 - x_1)} dx_1 + x_3 dx_2 +
\frac{x_2}{1 + x_3(C_2 - x_1)} dx_3$ on $N_1(C_2)$. -/
def omega1Tilde_ex1 (C2 : ℝ) : SmoothForm 𝓘(ℝ, Fin 3 → ℝ) (openDomainN1 C2) ℝ 1 :=
  mkOpensFun (openDomainN1 C2) (fun y : Fin 3 → ℝ ↦ y 1 * y 2 ^ 2 / (1 + y 2 * (C2 - y 0)))
    (by fun_prop (disch := intro _ hy; exact hy)) • coordOneFormOpens (openDomainN1 C2) 0 +
  mkOpensFun (openDomainN1 C2) (fun y : Fin 3 → ℝ ↦ y 2) (by fun_prop) •
    coordOneFormOpens (openDomainN1 C2) 1 +
  mkOpensFun (openDomainN1 C2) (fun y : Fin 3 → ℝ ↦ y 1 / (1 + y 2 * (C2 - y 0)))
    (by fun_prop (disch := intro _ hy; exact hy)) • coordOneFormOpens (openDomainN1 C2) 2

@[simp] theorem omega1Tilde_ex1_apply (C2 : ℝ) (y : openDomainN1 C2)
    (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) y) :
    (omega1Tilde_ex1 C2).1 y ![v] = y.1 1 * y.1 2 ^ 2 / (1 + y.1 2 * (C2 - y.1 0)) * v 0 +
      y.1 2 * v 1 + y.1 1 / (1 + y.1 2 * (C2 - y.1 0)) * v 2 := by
  simp only [omega1Tilde_ex1, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, smul_smoothForm_apply, coordOneFormOpens_apply]; rfl

/-- Pullback of $\omega_1$ along $\iota_2(C_2)$ equals $\widetilde{\omega}_1$. -/
theorem mpullback_iota2_omega1 (C2 : ℝ) :
    SmoothForm.mpullback (iota2_ex1 C2) (contMDiff_iota2_ex1 C2) omega1_ex1 =
      omega1Tilde_ex1 C2 := by
  ext y vw; have hvw : vw = ![vw 0] := by ext i; fin_cases i; rfl
  rw [hvw]
  change (SmoothForm.mpullback (iota2_ex1 C2) (contMDiff_iota2_ex1 C2) omega1_ex1).1 y ![vw 0] =
    (omega1Tilde_ex1 C2).1 y ![vw 0]
  rw [SmoothForm.mpullback_apply, vecCons_one_comp, omega1_ex1_apply, omega1Tilde_ex1_apply,
    mfderiv_iota2_ex1_apply, fderiv_iota2_fun C2 y.2 (vw 0)]
  change y.1 2 ^ 2 * (y.1 1 - y.1 2 * (y.1 1 * (C2 - y.1 0) / (1 + y.1 2 * (C2 - y.1 0)))) *
      vw 0 0 + y.1 2 * vw 0 1 +
      (y.1 1 - y.1 2 * (y.1 1 * (C2 - y.1 0) / (1 + y.1 2 * (C2 - y.1 0)))) * vw 0 2 =
    y.1 1 * y.1 2 ^ 2 / (1 + y.1 2 * (C2 - y.1 0)) * vw 0 0 + y.1 2 * vw 0 1 +
      y.1 1 / (1 + y.1 2 * (C2 - y.1 0)) * vw 0 2
  have hD : 1 + y.1 2 * (C2 - y.1 0) ≠ 0 := y.2
  have hD' : 1 + C2 * y.1 2 - y.1 0 * y.1 2 ≠ 0 := by convert hD using 1; ring
  field_simp [hD, hD']; ring

/-! ### Second first integral $I_1$ and composite integral manifold -/

/-- Open domain $U_1(C_2) = \{(x_1, x_2, x_3) \in \mathbb{R}^3 : 1 + x_3(C_2 - x_1) \neq 0,\,
x_2 x_3 \neq 0\}$ on which $I_1$ and $\widetilde{\mu}_1$ are smooth. -/
def openDomainU1 (C2 : ℝ) : TopologicalSpace.Opens (Fin 3 → ℝ) where
  carrier := {y : Fin 3 → ℝ | 1 + y 2 * (C2 - y 0) ≠ 0 ∧ y 1 * y 2 ≠ 0}
  is_open' := (openDomainN1 C2).isOpen.inter
    (isOpen_ne.preimage ((continuous_apply 1).mul (continuous_apply 2)))

/-- Inclusion $U_1(C_2) \le N_1(C_2)$. -/
theorem openDomainU1_le_openDomainN1 (C2 : ℝ) : openDomainU1 C2 ≤ openDomainN1 C2 :=
  fun _ hy ↦ hy.1

/-- Coordinate expression of $I_1$. -/
def I1_fun (C2 : ℝ) (y : Fin 3 → ℝ) : ℝ := (1 + y 2 * (C2 - y 0)) / (y 1 * y 2)

/-- Coordinate expression of $\widetilde{\mu}_1$. -/
def mu1Tilde_fun (C2 : ℝ) (y : Fin 3 → ℝ) : ℝ := -(1 + (C2 - y 0) * y 2) / (y 1 ^ 2 * y 2 ^ 2)

theorem contDiffOn_I1_fun (C2 : ℝ) : ContDiffOn ℝ ∞ (I1_fun C2) (openDomainU1 C2) := by
  unfold I1_fun; fun_prop (disch := intro _ hy; exact hy.2)

theorem contDiffOn_mu1Tilde_fun (C2 : ℝ) :
    ContDiffOn ℝ ∞ (mu1Tilde_fun C2) (openDomainU1 C2) := by
  unfold mu1Tilde_fun
  have hne : ∀ y ∈ openDomainU1 C2, y 1 ^ 2 * y 2 ^ 2 ≠ 0 := fun _ hy ↦
    mul_ne_zero (pow_ne_zero 2 (left_ne_zero_of_mul hy.2)) (pow_ne_zero 2 (right_ne_zero_of_mul
      hy.2))
  fun_prop (disch := intro y hy; exact hne y hy)

/-- First integral $I_1(x_1, x_2, x_3) = \frac{1 + x_3(C_2 - x_1)}{x_2 x_3}$. -/
def I1_ex1 (C2 : ℝ) : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), openDomainU1 C2; ℝ⟯ :=
  mkOpensFun (openDomainU1 C2) (I1_fun C2) (contDiffOn_I1_fun C2)

/-- Integrating factor $\widetilde{\mu}_1 = -\frac{1 + (C_2 - x_1) x_3}{x_2^2 x_3^2}$. -/
def mu1Tilde_ex1 (C2 : ℝ) : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), openDomainU1 C2; ℝ⟯ :=
  mkOpensFun (openDomainU1 C2) (mu1Tilde_fun C2) (contDiffOn_mu1Tilde_fun C2)

/-- $dI_1 = \widetilde{\mu}_1 \, \widetilde{\omega}_1$ on $U_1(C_2)$. -/
theorem mextDeriv_I1_ex1 (C2 : ℝ) :
    mextDerivₗ 𝓘(ℝ, Fin 3 → ℝ) 0 (SmoothForm.ofFunction (I1_ex1 C2)) =
      mu1Tilde_ex1 C2 •
        SmoothForm.mpullback (TopologicalSpace.Opens.inclusion (openDomainU1_le_openDomainN1 C2))
          (contMDiff_inclusion (openDomainU1_le_openDomainN1 C2)) (omega1Tilde_ex1 C2) := by
  ext y vw; have hvw : vw = ![vw 0] := by ext i; fin_cases i; rfl
  rw [hvw, mextDerivₗ_apply, SmoothForm.coe_ofFunction, TauCeti.mextDeriv_ofFunction_apply,
    smul_smoothForm_apply, SmoothForm.mpullback_apply, vecCons_one_comp]
  simp only [Manifold.mfderiv_inclusion_apply]
  let v₀ : Fin 3 → ℝ := vw 0
  have hD : 1 + y.1 2 * (C2 - y.1 0) ≠ 0 := y.2.1; have hprod : y.1 1 * y.1 2 ≠ 0 := y.2.2
  have hdiff : DifferentiableAt ℝ (I1_fun C2) y.1 :=
    ((contDiffOn_I1_fun C2).differentiableOn (by simp) y.1 y.2).differentiableAt
      ((openDomainU1 C2).isOpen.mem_nhds y.2)
  have hderiv : mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (I1_ex1 C2) y (vw 0) =
      ((v₀ 2 * (C2 - y.1 0) - y.1 2 * v₀ 0) * (y.1 1 * y.1 2) -
        (1 + y.1 2 * (C2 - y.1 0)) * (v₀ 1 * y.1 2 + y.1 1 * v₀ 2)) /
        (y.1 1 * y.1 2) ^ 2 := by
    refine mvfderiv_opens_apply_of_hasDerivAt (openDomainU1 C2) hdiff v₀ _ ?_
    have h0 := hasDerivAt_coord_line y.1 v₀ 0
    have h1 := hasDerivAt_coord_line y.1 v₀ 1; have h2 := hasDerivAt_coord_line y.1 v₀ 2
    have hnum : HasDerivAt (fun t : ℝ ↦ 1 + (y.1 + t • v₀) 2 * (C2 - (y.1 + t • v₀) 0))
        (v₀ 2 * (C2 - y.1 0) - y.1 2 * v₀ 0) 0 := by
      refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
        (h2.fun_mul ((hasDerivAt_const (0 : ℝ) C2).fun_sub h0))).congr_deriv ?_
      simp only [zero_smul, add_zero]; ring
    have hden : HasDerivAt (fun t : ℝ ↦ (y.1 + t • v₀) 1 * (y.1 + t • v₀) 2)
        (v₀ 1 * y.1 2 + y.1 1 * v₀ 2) 0 := by
      refine (h1.fun_mul h2).congr_deriv ?_; simp only [zero_smul, add_zero]
    have hden0 : (y.1 + (0 : ℝ) • v₀) 1 * (y.1 + (0 : ℝ) • v₀) 2 ≠ 0 := by simpa using hprod
    change HasDerivAt ((fun t : ℝ ↦ 1 + (y.1 + t • v₀) 2 * (C2 - (y.1 + t • v₀) 0)) /
      (fun t : ℝ ↦ (y.1 + t • v₀) 1 * (y.1 + t • v₀) 2)) _ 0
    exact (hnum.fun_div hden hden0).congr_deriv (by simp only [zero_smul, add_zero])
  let v' : TangentSpace 𝓘(ℝ, Fin 3 → ℝ)
      (TopologicalSpace.Opens.inclusion (openDomainU1_le_openDomainN1 C2) y) := v₀
  have hω := omega1Tilde_ex1_apply C2
    (TopologicalSpace.Opens.inclusion (openDomainU1_le_openDomainN1 C2) y) v'
  change mvfderiv 𝓘(ℝ, Fin 3 → ℝ) (I1_ex1 C2) y (vw 0) =
    mu1Tilde_ex1 C2 y * (omega1Tilde_ex1 C2).1
      (TopologicalSpace.Opens.inclusion (openDomainU1_le_openDomainN1 C2) y) ![v']
  rw [hderiv, hω]
  have hinc : (TopologicalSpace.Opens.inclusion (openDomainU1_le_openDomainN1 C2) y).1 = y.1 := rfl
  have hmu : mu1Tilde_ex1 C2 y = -(1 + (C2 - y.1 0) * y.1 2) / (y.1 1 ^ 2 * y.1 2 ^ 2) := rfl
  rw [hinc, hmu]
  have hcomm : 1 + (C2 - y.1 0) * y.1 2 = 1 + y.1 2 * (C2 - y.1 0) := by ring
  change ((v₀ 2 * (C2 - y.1 0) - y.1 2 * v₀ 0) * (y.1 1 * y.1 2) -
      (1 + y.1 2 * (C2 - y.1 0)) * (v₀ 1 * y.1 2 + y.1 1 * v₀ 2)) / (y.1 1 * y.1 2) ^ 2 =
    -(1 + (C2 - y.1 0) * y.1 2) / (y.1 1 ^ 2 * y.1 2 ^ 2) *
      (y.1 1 * y.1 2 ^ 2 / (1 + y.1 2 * (C2 - y.1 0)) * v₀ 0 + y.1 2 * v₀ 1 +
        y.1 1 / (1 + y.1 2 * (C2 - y.1 0)) * v₀ 2)
  rw [hcomm]
  set D := 1 + y.1 2 * (C2 - y.1 0)
  have hD_set : D ≠ 0 := hD
  have ht1 : -D / (y.1 1 ^ 2 * y.1 2 ^ 2) * (y.1 1 * y.1 2 ^ 2 / D * v₀ 0) =
      -(y.1 1 * y.1 2 ^ 2 * v₀ 0) / (y.1 1 ^ 2 * y.1 2 ^ 2) := by
    calc -D / (y.1 1 ^ 2 * y.1 2 ^ 2) * (y.1 1 * y.1 2 ^ 2 / D * v₀ 0)
        = -(D * (y.1 1 * y.1 2 ^ 2 / D)) * v₀ 0 / (y.1 1 ^ 2 * y.1 2 ^ 2) := by ring
      _ = -(y.1 1 * y.1 2 ^ 2 * v₀ 0) / (y.1 1 ^ 2 * y.1 2 ^ 2) := by
          rw [mul_div_cancel₀ _ hD_set]; ring
  have ht3 : -D / (y.1 1 ^ 2 * y.1 2 ^ 2) * (y.1 1 / D * v₀ 2) =
      -(y.1 1 * v₀ 2) / (y.1 1 ^ 2 * y.1 2 ^ 2) := by
    calc -D / (y.1 1 ^ 2 * y.1 2 ^ 2) * (y.1 1 / D * v₀ 2)
        = -(D * (y.1 1 / D)) * v₀ 2 / (y.1 1 ^ 2 * y.1 2 ^ 2) := by ring
      _ = -(y.1 1 * v₀ 2) / (y.1 1 ^ 2 * y.1 2 ^ 2) := by
          rw [mul_div_cancel₀ _ hD_set]; ring
  calc ((v₀ 2 * (C2 - y.1 0) - y.1 2 * v₀ 0) * (y.1 1 * y.1 2) -
          D * (v₀ 1 * y.1 2 + y.1 1 * v₀ 2)) / (y.1 1 * y.1 2) ^ 2
      = -(y.1 1 * y.1 2 ^ 2 * v₀ 0) / (y.1 1 ^ 2 * y.1 2 ^ 2) +
          (-D / (y.1 1 ^ 2 * y.1 2 ^ 2) * (y.1 2 * v₀ 1)) +
          -(y.1 1 * v₀ 2) / (y.1 1 ^ 2 * y.1 2 ^ 2) := by ring
    _ = -D / (y.1 1 ^ 2 * y.1 2 ^ 2) *
          (y.1 1 * y.1 2 ^ 2 / D * v₀ 0 + y.1 2 * v₀ 1 + y.1 1 / D * v₀ 2) := by
        rw [← ht1, ← ht3]; ring

/-- Domain $N_0(C_1, C_2) = \{(x_1, x_2) \in \mathbb{R}^2 : x_1 + C_1 x_2 - C_2 \neq 0\}$ of
$\iota_1(C_1, C_2)$. -/
def openDomainN0 (C1 C2 : ℝ) : TopologicalSpace.Opens (Fin 2 → ℝ) where
  carrier := {z : Fin 2 → ℝ | z 0 + C1 * z 1 - C2 ≠ 0}
  is_open' := isOpen_ne.preimage
    (((continuous_apply 0).add (continuous_const.mul (continuous_apply 1))).sub continuous_const)

/-- Subdomain $N_0^+(C_1, C_2) = N_0(C_1, C_2) \cap \{x_2 \neq 0\}$ on which
$\iota_1(C_1, C_2)$ lands in $U_1(C_2) \le N_1(C_2)$ when $C_1 \neq 0$. -/
def openDomainN0Pos (C1 C2 : ℝ) : TopologicalSpace.Opens (Fin 2 → ℝ) where
  carrier := {z : Fin 2 → ℝ | z 0 + C1 * z 1 - C2 ≠ 0 ∧ z 1 ≠ 0}
  is_open' := (openDomainN0 C1 C2).isOpen.inter (isOpen_ne.preimage (continuous_apply 1))

/-- Coordinate expression of $\iota_1(C_1, C_2)(x_1, x_2) =
(x_1, x_2, (x_1 + C_1 x_2 - C_2)^{-1})$. -/
def iota1_fun (C1 C2 : ℝ) (z : Fin 2 → ℝ) : Fin 3 → ℝ := ![z 0, z 1, (z 0 + C1 * z 1 - C2)⁻¹]

theorem contDiffOn_iota1_fun (C1 C2 : ℝ) :
    ContDiffOn ℝ ∞ (iota1_fun C1 C2) (openDomainN0 C1 C2) := by
  rw [contDiffOn_pi]; intro i
  fin_cases i <;> dsimp [iota1_fun] <;> fun_prop (disch := intro _ hz; exact hz)

/-- Level-set immersion $\iota_1(C_1, C_2) : N_0(C_1, C_2) \to \mathbb{R}^3$. -/
def iota1_ex1 (C1 C2 : ℝ) (z : openDomainN0 C1 C2) : Fin 3 → ℝ := iota1_fun C1 C2 z.1

/-- Smoothness of $\iota_1(C_1, C_2)$. -/
theorem contMDiff_iota1_ex1 (C1 C2 : ℝ) :
    ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ (iota1_ex1 C1 C2) :=
  (contMDiffOn_iff_contDiffOn.mpr (contDiffOn_iota1_fun C1 C2)).comp_contMDiff
    (contMDiff_subtype_val (I := 𝓘(ℝ, Fin 2 → ℝ)) (n := ∞)) (fun z ↦ z.2)

/-- For $C_1 \neq 0$ and $z \in N_0^+(C_1, C_2)$, $\iota_1(C_1, C_2)(z) \in U_1(C_2)$ and
$I_1(\iota_1(C_1, C_2)(z)) = C_1$. -/
theorem iota1_ex1_mem_U1_and_I1 {C1 : ℝ} (hC1 : C1 ≠ 0) (C2 : ℝ) (z : openDomainN0Pos C1 C2) :
    ∃ hzU1 : iota1_fun C1 C2 z.1 ∈ openDomainU1 C2,
      I1_ex1 C2 ⟨iota1_fun C1 C2 z.1, hzU1⟩ = C1 := by
  have hS : z.1 0 + C1 * z.1 1 - C2 ≠ 0 := z.2.1; have hz1 : z.1 1 ≠ 0 := z.2.2
  have hD : 1 + (z.1 0 + C1 * z.1 1 - C2)⁻¹ * (C2 - z.1 0) ≠ 0 := by
    have heq : 1 + (z.1 0 + C1 * z.1 1 - C2)⁻¹ * (C2 - z.1 0) =
        C1 * z.1 1 / (z.1 0 + C1 * z.1 1 - C2) := by field_simp [hS]; ring
    rw [heq]; exact div_ne_zero (mul_ne_zero hC1 hz1) hS
  refine ⟨show iota1_fun C1 C2 z.1 ∈ openDomainU1 C2 from
    ⟨hD, mul_ne_zero hz1 (inv_ne_zero hS)⟩, ?_⟩
  change (1 + (z.1 0 + C1 * z.1 1 - C2)⁻¹ * (C2 - z.1 0)) /
    (z.1 1 * (z.1 0 + C1 * z.1 1 - C2)⁻¹) = C1; field_simp [hS, hz1]; ring

/-- Co-domain-restricted map $\iota_1 : N_0^+(C_1, C_2) \to N_1(C_2)$ for $C_1 \neq 0$. -/
def iota1_ex1_to_N1 {C1 : ℝ} (hC1 : C1 ≠ 0) (C2 : ℝ) (z : openDomainN0Pos C1 C2) :
    openDomainN1 C2 :=
  ⟨iota1_fun C1 C2 z.1, (iota1_ex1_mem_U1_and_I1 hC1 C2 z).1.1⟩

/-- Smoothness of $\iota_1 : N_0^+(C_1, C_2) \to N_1(C_2)$. -/
theorem contMDiff_iota1_ex1_to_N1 {C1 : ℝ} (hC1 : C1 ≠ 0) (C2 : ℝ) :
    ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ (iota1_ex1_to_N1 hC1 C2) :=
  (ContMDiff.subtypeVal_comp_iff (openDomainN1 C2) (iota1_ex1_to_N1 hC1 C2)).mp
    ((contMDiffOn_iff_contDiffOn.mpr (contDiffOn_iota1_fun C1 C2)).comp_contMDiff
      (contMDiff_subtype_val (I := 𝓘(ℝ, Fin 2 → ℝ)) (n := ∞)) (fun z ↦ z.2.1))

/-- Explicit formula $(\iota_2 \circ \iota_1)(x_1, x_2) = (x_1, x_2,
(x_1 + C_1 x_2 - C_2)^{-1}, (C_2 - x_1)(x_1 + C_1 x_2 - C_2)/C_1)$ (Example 3.1, Step 6). -/
theorem iota2_comp_iota1_apply {C1 : ℝ} (hC1 : C1 ≠ 0) (C2 : ℝ) (z : openDomainN0Pos C1 C2) :
    iota2_ex1 C2 (iota1_ex1_to_N1 hC1 C2 z) =
      ![z.1 0, z.1 1, (z.1 0 + C1 * z.1 1 - C2)⁻¹,
        (C2 - z.1 0) * (z.1 0 + C1 * z.1 1 - C2) / C1] := by
  have hS : z.1 0 + C1 * z.1 1 - C2 ≠ 0 := z.2.1
  have hz1 : z.1 1 ≠ 0 := z.2.2
  have hD : 1 + (z.1 0 + C1 * z.1 1 - C2)⁻¹ * (C2 - z.1 0) =
      C1 * z.1 1 / (z.1 0 + C1 * z.1 1 - C2) := by field_simp [hS]; ring
  funext i; fin_cases i
  · rfl
  · rfl
  · rfl
  · change z.1 1 * (C2 - z.1 0) / (1 + (z.1 0 + C1 * z.1 1 - C2)⁻¹ * (C2 - z.1 0)) =
      (C2 - z.1 0) * (z.1 0 + C1 * z.1 1 - C2) / C1
    rw [hD]; field_simp [hS, hC1, hz1]

private theorem fderiv_iota1_fun {C1 C2 : ℝ} {z : Fin 2 → ℝ} (hz : z ∈ openDomainN0 C1 C2)
    (v : Fin 2 → ℝ) :
    fderiv ℝ (iota1_fun C1 C2) z v = ![v 0, v 1, -(v 0 + C1 * v 1) / (z 0 + C1 * z 1 - C2) ^ 2] :=
    by
  have hdiff : DifferentiableAt ℝ (iota1_fun C1 C2) z :=
    ((contDiffOn_iota1_fun C1 C2).differentiableOn (by simp) z hz).differentiableAt
      ((openDomainN0 C1 C2).isOpen.mem_nhds hz)
  refine fderiv_vec_apply_of_hasDerivAt (iota1_fun C1 C2) hdiff _ ?_; intro i
  have h0 := hasDerivAt_coord_line z v 0; have h1 := hasDerivAt_coord_line z v 1
  fin_cases i <;> dsimp [iota1_fun]
  · exact h0
  · exact h1
  · have hS : HasDerivAt (fun t : ℝ ↦ (z + t • v) 0 + C1 * (z + t • v) 1 - C2)
        (v 0 + C1 * v 1) 0 :=
      ((h0.fun_add (h1.const_mul C1)).fun_sub (hasDerivAt_const (0 : ℝ) C2)).congr_deriv
        (by ring)
    have hS0 : (z + (0 : ℝ) • v) 0 + C1 * (z + (0 : ℝ) • v) 1 - C2 ≠ 0 := by
      simp only [zero_smul, add_zero]; exact hz
    exact (hS.inv hS0).congr_deriv (by simp only [zero_smul, add_zero])

/-- Pullback of $\widetilde{\omega}_1$ along $\iota_1$ vanishes: $\iota_1^*\widetilde{\omega}_1 =
0$. -/
theorem mpullback_iota1_omega1Tilde {C1 : ℝ} (hC1 : C1 ≠ 0) (C2 : ℝ) :
    SmoothForm.mpullback (iota1_ex1_to_N1 hC1 C2) (contMDiff_iota1_ex1_to_N1 hC1 C2)
      (omega1Tilde_ex1 C2) = 0 := by
  ext z vw; have hvw : vw = ![vw 0] := by ext i; fin_cases i; rfl
  rw [hvw]
  change (SmoothForm.mpullback (iota1_ex1_to_N1 hC1 C2) (contMDiff_iota1_ex1_to_N1 hC1 C2)
    (omega1Tilde_ex1 C2)).1 z ![vw 0] = 0
  rw [SmoothForm.mpullback_apply, vecCons_one_comp, omega1Tilde_ex1_apply]
  have hmf : (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (iota1_ex1_to_N1 hC1 C2) z (vw 0) :
      Fin 3 → ℝ) = fderiv ℝ (iota1_fun C1 C2) z.1 (vw 0) := by
    have hcomp : (Subtype.val : openDomainN1 C2 → Fin 3 → ℝ) ∘ iota1_ex1_to_N1 hC1 C2 =
        iota1_fun C1 C2 ∘ (Subtype.val : openDomainN0Pos C1 C2 → Fin 2 → ℝ) := rfl
    have hdiff : DifferentiableAt ℝ (iota1_fun C1 C2) z.1 :=
      ((contDiffOn_iota1_fun C1 C2).differentiableOn (by simp) z.1 z.2.1).differentiableAt
        ((openDomainN0 C1 C2).isOpen.mem_nhds z.2.1)
    have hsub2 :=
      ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin 2 → ℝ)) (n := ∞)) z).mdifferentiableAt (by simp)
    have hsub3 := ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin 3 → ℝ)) (n := ∞))
      (iota1_ex1_to_N1 hC1 C2 z)).mdifferentiableAt (by simp)
    have h1 := congrArg (fun g : openDomainN0Pos C1 C2 → Fin 3 → ℝ ↦
      mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) g z (vw 0)) hcomp
    rw [mfderiv_comp_apply z hsub3 ((contMDiff_iota1_ex1_to_N1 hC1 C2).mdifferentiableAt (by simp)),
      mfderiv_comp_apply z hdiff.mdifferentiableAt hsub2, Manifold.mfderiv_subtype_val,
      Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
      Manifold.tangentSpaceOpenEquiv_apply, Manifold.tangentSpaceOpenEquiv_apply] at h1
    let v₀ : Fin 2 → ℝ := vw 0
    have h1' : (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (iota1_ex1_to_N1 hC1 C2) z (vw 0) :
        Fin 3 → ℝ) = mvfderiv 𝓘(ℝ, Fin 2 → ℝ) (iota1_fun C1 C2) z.1 v₀ := h1
    exact h1'.trans (mvfderiv_eq_fderiv_apply (iota1_fun C1 C2) z.1 v₀)
  have h0_eq : (iota1_ex1_to_N1 hC1 C2 z).1 0 = z.1 0 := rfl
  have h1_eq : (iota1_ex1_to_N1 hC1 C2 z).1 1 = z.1 1 := rfl
  have h2_eq : (iota1_ex1_to_N1 hC1 C2 z).1 2 = (z.1 0 + C1 * z.1 1 - C2)⁻¹ := rfl
  have hmv : ∀ i : Fin 3, (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
      (iota1_ex1_to_N1 hC1 C2) z (vw 0)) i = fderiv ℝ (iota1_fun C1 C2) z.1 (vw 0) i :=
    fun i ↦ congrFun hmf i
  rw [h0_eq, h1_eq, h2_eq]
  simp only [hmv, fderiv_iota1_fun z.2.1 (vw 0), Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hS : z.1 0 + C1 * z.1 1 - C2 ≠ 0 := z.2.1
  have hz1 : z.1 1 ≠ 0 := z.2.2
  have hD_simp : 1 + (z.1 0 + C1 * z.1 1 - C2)⁻¹ * (C2 - z.1 0) =
      C1 * z.1 1 / (z.1 0 + C1 * z.1 1 - C2) := by field_simp [hS]; ring
  rw [hD_simp]
  field_simp [hS, hC1, hz1]; ring

/-- $(\iota_2 \circ \iota_1)^* \omega_1 = 0$ and $(\iota_2 \circ \iota_1)^* \omega_2 = 0$: the
immersion $\iota_2 \circ \iota_1$ parametrizes a 2-dimensional integral manifold of $\mathcal{Z}$
(Example 3.1, Step 6). -/
theorem mpullback_iota2_comp_iota1_omega1_omega2 {C1 : ℝ} (hC1 : C1 ≠ 0) (C2 : ℝ) :
    SmoothForm.mpullback (iota2_ex1 C2 ∘ iota1_ex1_to_N1 hC1 C2)
        ((contMDiff_iota2_ex1 C2).comp (contMDiff_iota1_ex1_to_N1 hC1 C2)) omega1_ex1 = 0 ∧
      SmoothForm.mpullback (iota2_ex1 C2 ∘ iota1_ex1_to_N1 hC1 C2)
        ((contMDiff_iota2_ex1 C2).comp (contMDiff_iota1_ex1_to_N1 hC1 C2)) omega2_ex1 = 0 := by
  have hcomp_pull : ∀ α : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 1,
      SmoothForm.mpullback (iota2_ex1 C2 ∘ iota1_ex1_to_N1 hC1 C2)
        ((contMDiff_iota2_ex1 C2).comp (contMDiff_iota1_ex1_to_N1 hC1 C2)) α =
      SmoothForm.mpullback (iota1_ex1_to_N1 hC1 C2) (contMDiff_iota1_ex1_to_N1 hC1 C2)
        (SmoothForm.mpullback (iota2_ex1 C2) (contMDiff_iota2_ex1 C2) α) := by
    intro α; ext z vw; simp only [SmoothForm.mpullback_apply, Function.comp_apply,
      mfderiv_comp_apply z ((contMDiff_iota2_ex1 C2).mdifferentiableAt (by simp))
        ((contMDiff_iota1_ex1_to_N1 hC1 C2).mdifferentiableAt (by simp))]
  refine ⟨?_, ?_⟩
  · rw [hcomp_pull, mpullback_iota2_omega1, mpullback_iota1_omega1Tilde]
  · rw [hcomp_pull, mpullback_iota2_omega2, map_zero]

end Example3_1

end Papers.arxiv_2305_07509
