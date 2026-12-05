module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Giorgi, Federico Zullo, "Nonlinear
   and nonlocal models of heat conduction in continuum thermodynamics", arXiv:2312.09892 (v1),
   https://arxiv.org/abs/2312.09892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09892.BurgersModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Spatial Rate Formulations, Objective Vector Rates, and Pullback Identities

Formalization of Section 5.5 (`main.tex:1430-1454`) of Claudio Giorgi and Federico Zullo's
*Nonlinear and nonlocal models of heat conduction in continuum thermodynamics*
(`arXiv:2312.09892v1`), verified under standard Lean axioms:

* Truesdell convective vector rate $\overset{\square}{\mathbf{q}} = \dot{\mathbf{q}} - \mathbf{L}
  \mathbf{q} + (\nabla \cdot \mathbf{v}) \mathbf{q}$ (`main.tex:1439`), its iterated second-order
  rate $\overset{\square\square}{\mathbf{q}}$, and its exact equivalence with the curl-divergence
  form $\partial_t \mathbf{q} + \nabla \times (\mathbf{q} \times \mathbf{v}) + (\nabla \cdot
  \mathbf{q}) \mathbf{v}$;
* Cotter--Rivlin vector rate $(\nabla \theta)^{\triangle} = (\nabla \theta)^{\cdot} + \mathbf{L}^T
  \nabla \theta$ (`main.tex:1441`);
* Jacobi determinant rate $\dot{J} = J (\nabla \cdot \mathbf{v})$, inverse deformation gradient
  rate $(\mathbf{F}^{-1})^{\cdot} = -\mathbf{F}^{-1} \mathbf{L}$, first and second Piola
  pullback rate identities $(J \mathbf{F}^{-1} \hat{\mathbf{q}})^{\cdot} = J \mathbf{F}^{-1}
  \overset{\square}{\mathbf{q}}$ and $(J \mathbf{F}^{-1} \hat{\mathbf{q}})^{\cdot\cdot} = J
  \mathbf{F}^{-1} \overset{\square\square}{\mathbf{q}}$, and gradient pullback rate identity
  $(\mathbf{F}^T \nabla \theta)^{\cdot} = \mathbf{F}^T (\nabla \theta)^{\triangle}$
  (`main.tex:1443`);
* Spatial viscosity tensors $\boldsymbol{\mu}_s = J^{-1} \mathbf{F} \boldsymbol{\mu} \mathbf{F}^T$,
  $\boldsymbol{\nu}_s = J^{-1} \mathbf{F} \boldsymbol{\nu} \mathbf{F}^T$, left Cauchy--Green
  (Finger) tensor $\mathbf{B} = \mathbf{F} \mathbf{F}^T$, and exact equivalence between the
  material Burgers equation (`\eqref{JCL}`) and the spatial Burgers equation
  (`\eqref{Burgers_spatial}`);
* Euclidean frame-indifference (objectivity) of the Truesdell and Cotter--Rivlin rates under
  arbitrary time-dependent proper orthogonal observer rotations $\mathbf{Q}(t) \in \mathrm{SO}(3)$
  (`main.tex:1452`).

## Main declarations

* `Papers.«arxiv-2312.09892».truesdellRate`,
  `Papers.«arxiv-2312.09892».truesdellRateCurl`,
  `Papers.«arxiv-2312.09892».truesdellRateCurl_eq_truesdellRate`,
  `Papers.«arxiv-2312.09892».truesdellRate2`,
  `Papers.«arxiv-2312.09892».cotterRivlinRate`.
* `Papers.«arxiv-2312.09892».deriv_det_eq_det_mul_trace`,
  `Papers.«arxiv-2312.09892».deriv_nonsing_inv_eq`,
  `Papers.«arxiv-2312.09892».deriv_piolaPullback_eq_truesdellRate`,
  `Papers.«arxiv-2312.09892».deriv2_piolaPullback_eq_truesdellRate2`,
  `Papers.«arxiv-2312.09892».deriv_pullback_grad_eq_cotterRivlinRate`.
* `Papers.«arxiv-2312.09892».spatialViscosityTensor`,
  `Papers.«arxiv-2312.09892».fingerTensor`,
  `Papers.«arxiv-2312.09892».spatialViscosityTensor_iso`,
  `Papers.«arxiv-2312.09892».IsSpatialAnisotropicBurgersConductor`,
  `Papers.«arxiv-2312.09892».burgers_material_iff_spatial`.
* `Papers.«arxiv-2312.09892».truesdellRate_objective`,
  `Papers.«arxiv-2312.09892».truesdellRate2_objective`,
  `Papers.«arxiv-2312.09892».cotterRivlinRate_objective`.

## Source correspondence

* `main.tex` (`arXiv:2312.09892v1`):
  * Section 5.5 (`main.tex:1430-1454`): Truesdell and Cotter--Rivlin vector rates, pullback rate
    identities, `\eqref{Burgers_spatial}`, spatial viscosity and Finger tensors, and objectivity.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2312_09892

open MeasureTheory
open scoped ContDiff InnerProductSpace Matrix

/-! ### Coordinate Time-Derivative and Determinant Helpers -/

private lemma hasDerivAt_vec3_coords {u : ℝ → Vec3} {u' : Vec3} {t : ℝ}
    (hu : ∀ i : Fin 3, HasDerivAt (fun s ↦ u s i) (u' i) t) : HasDerivAt u u' t := by
  have hfn : u = fun s ↦ ∑ i : Fin 3, u s i • EuclideanSpace.single i (1 : ℝ) := by
    ext s j; simp [Pi.single_apply]
  have hu' : u' = ∑ i : Fin 3, u' i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  rw [hfn, hu']
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
    (A := fun i s ↦ u s i • EuclideanSpace.single i (1 : ℝ))
    fun i _ ↦ (hu i).smul_const (EuclideanSpace.single i (1 : ℝ))
  convert hsum using 1; ext s j; simp

private lemma differentiableAt_vec3_coords_iff {u : ℝ → Vec3} {t : ℝ} :
    DifferentiableAt ℝ u t ↔ ∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ u s i) t :=
  ⟨fun hu i ↦ ((hasFDerivAt_coord3 i (u t)).comp_hasDerivAt t hu.hasDerivAt).differentiableAt,
   fun h ↦ (hasDerivAt_vec3_coords (u' := WithLp.toLp 2 fun i ↦ deriv (fun s ↦ u s i) t)
     fun i ↦ (h i).hasDerivAt).differentiableAt⟩

private lemma deriv_vec3_coord {u : ℝ → Vec3} {t : ℝ} (hu : DifferentiableAt ℝ u t) (i : Fin 3) :
    deriv u t i = deriv (fun s ↦ u s i) t :=
  (((hasFDerivAt_coord3 i (u t)).comp_hasDerivAt t hu.hasDerivAt).deriv).symm

private lemma det3_expanded (M : Mat3) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
      M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
      M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) := by
  rw [Matrix.det_fin_three]; ring

private lemma continuousAt_det3 {F : ℝ → Mat3} {t : ℝ}
    (hF : ∀ i j : Fin 3, ContinuousAt (fun s ↦ F s i j) t) :
    ContinuousAt (fun s ↦ (F s).det) t := by
  have hfn : (fun s ↦ (F s).det) = fun s ↦
      F s 0 0 * (F s 1 1 * F s 2 2 - F s 1 2 * F s 2 1) -
      F s 0 1 * (F s 1 0 * F s 2 2 - F s 1 2 * F s 2 0) +
      F s 0 2 * (F s 1 0 * F s 2 1 - F s 1 1 * F s 2 0) := funext fun s ↦ det3_expanded (F s)
  rw [hfn]
  exact (((hF 0 0).mul (((hF 1 1).mul (hF 2 2)).sub ((hF 1 2).mul (hF 2 1)))).sub
    ((hF 0 1).mul (((hF 1 0).mul (hF 2 2)).sub ((hF 1 2).mul (hF 2 0))))).add
    ((hF 0 2).mul (((hF 1 0).mul (hF 2 1)).sub ((hF 1 1).mul (hF 2 0))))

private lemma differentiableAt_det3 {F : ℝ → Mat3} {t : ℝ}
    (hF : ∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ F s i j) t) :
    DifferentiableAt ℝ (fun s ↦ (F s).det) t := by
  have hfn : (fun s ↦ (F s).det) = fun s ↦
      F s 0 0 * (F s 1 1 * F s 2 2 - F s 1 2 * F s 2 1) -
      F s 0 1 * (F s 1 0 * F s 2 2 - F s 1 2 * F s 2 0) +
      F s 0 2 * (F s 1 0 * F s 2 1 - F s 1 1 * F s 2 0) := funext fun s ↦ det3_expanded (F s)
  rw [hfn]
  exact (((hF 0 0).mul (((hF 1 1).mul (hF 2 2)).sub ((hF 1 2).mul (hF 2 1)))).sub
    ((hF 0 1).mul (((hF 1 0).mul (hF 2 2)).sub ((hF 1 2).mul (hF 2 0))))).add
    ((hF 0 2).mul (((hF 1 0).mul (hF 2 1)).sub ((hF 1 1).mul (hF 2 0))))

/-! ### Truesdell and Cotter--Rivlin Objective Spatial Rates (`main.tex:1438-1441`) -/

/-- **Truesdell vector rate** (velocity-gradient form, `main.tex:1439`):
$\overset{\square}{\mathbf{q}} = \dot{\mathbf{q}} - \mathbf{L} \mathbf{q} +
(\nabla \cdot \mathbf{v}) \mathbf{q}$, where $\mathbf{L} = \nabla \mathbf{v}$. -/
noncomputable def truesdellRate (v q : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) : Vec3 :=
  materialTimeDeriv v q x t -
    matAct (vecGrad3 (fun y ↦ v y t) x) (q x t) +
    divVec3 (fun y ↦ v y t) x • q x t

lemma truesdellRate_def (v q : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) :
    truesdellRate v q x t =
      materialTimeDeriv v q x t -
        matAct (vecGrad3 (fun y ↦ v y t) x) (q x t) +
        divVec3 (fun y ↦ v y t) x • q x t := by rfl

@[simp, grind =]
lemma truesdellRate_apply (v q : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) (i : Fin 3) :
    truesdellRate v q x t i =
      materialTimeDeriv v q x t i -
        matAct (vecGrad3 (fun y ↦ v y t) x) (q x t) i +
        divVec3 (fun y ↦ v y t) x * q x t i := by
  simp [truesdellRate_def]

/-- **Truesdell vector rate** (curl-divergence convective form, `main.tex:1439`):
$\partial_t \mathbf{q} + \nabla \times (\mathbf{q} \times \mathbf{v}) +
(\nabla \cdot \mathbf{q}) \mathbf{v}$. -/
noncomputable def truesdellRateCurl (v q : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) : Vec3 :=
  deriv (fun s ↦ q x s) t +
    curlVec3 (fun y ↦ crossVec3 (q y t) (v y t)) x +
    divVec3 (fun y ↦ q y t) x • v x t

lemma truesdellRateCurl_def (v q : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) :
    truesdellRateCurl v q x t =
      deriv (fun s ↦ q x s) t +
        curlVec3 (fun y ↦ crossVec3 (q y t) (v y t)) x +
        divVec3 (fun y ↦ q y t) x • v x t := by rfl

@[simp, grind =]
lemma truesdellRateCurl_apply (v q : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) (i : Fin 3) :
    truesdellRateCurl v q x t i =
      deriv (fun s ↦ q x s) t i +
        curlVec3 (fun y ↦ crossVec3 (q y t) (v y t)) x i +
        divVec3 (fun y ↦ q y t) x * v x t i := by
  simp [truesdellRateCurl_def]

/-- **Vector-calculus identity for the Truesdell vector rate** (`main.tex:1439`): for spatially
differentiable vector fields $\mathbf{q}$ and $\mathbf{v}$,
$\partial_t \mathbf{q} + \nabla \times (\mathbf{q} \times \mathbf{v}) + (\nabla \cdot \mathbf{q})
\mathbf{v} = \dot{\mathbf{q}} - \mathbf{L} \mathbf{q} + (\nabla \cdot \mathbf{v}) \mathbf{q}$. -/
theorem truesdellRateCurl_eq_truesdellRate
    {v q : Vec3 → ℝ → Vec3} {x : Vec3} {t : ℝ}
    (hv : DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hq : DifferentiableAt ℝ (fun y ↦ q y t) x) :
    truesdellRateCurl v q x t = truesdellRate v q x t := by
  have hvi : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ v y t i) x := fun i ↦
    DifferentiableAt.comp (g := fun u : Vec3 ↦ u i) (f := fun y ↦ v y t) x
      (differentiableAt_coord3 i (v x t)) hv
  have hqi : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ q y t i) x := fun i ↦
    DifferentiableAt.comp (g := fun u : Vec3 ↦ u i) (f := fun y ↦ q y t) x
      (differentiableAt_coord3 i (q x t)) hq
  have hconv : ∀ i : Fin 3,
      fderiv ℝ (fun y ↦ q y t) x (v x t) i =
        ∑ k : Fin 3, partialScalar3 k (fun y ↦ q y t i) x * v x t k := by
    intro i
    have hcomp : HasFDerivAt (fun y ↦ q y t i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (fun y ↦ q y t) x)) x :=
      HasFDerivAt.comp (g := fun u : Vec3 ↦ u i) (f := fun y ↦ q y t) x
        (hasFDerivAt_coord3 i (q x t)) hq.hasFDerivAt
    have hev : (EuclideanSpace.proj (𝕜 := ℝ) i) (fderiv ℝ (fun y ↦ q y t) x (v x t)) =
        fderiv ℝ (fun y ↦ q y t i) x (v x t) := by
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    simpa [EuclideanSpace.proj] using hev.trans (fderiv_eq_sum_partialScalar3 _ x (v x t))
  have hcurl_diff : ∀ j a b c d : Fin 3,
      partialScalar3 j (fun y ↦ q y t a * v y t b - q y t c * v y t d) x =
        (partialScalar3 j (fun y ↦ q y t a) x * v x t b +
          q x t a * partialScalar3 j (fun y ↦ v y t b) x) -
        (partialScalar3 j (fun y ↦ q y t c) x * v x t d +
          q x t c * partialScalar3 j (fun y ↦ v y t d) x) := by
    intro j a b c d
    rw [partialScalar3_sub j (f := fun y ↦ q y t a * v y t b) (g := fun y ↦ q y t c * v y t d)
        ((hqi a).mul (hvi b)) ((hqi c).mul (hvi d)),
      partialScalar3_mul j (hqi a) (hvi b), partialScalar3_mul j (hqi c) (hvi d)]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, truesdellRateCurl_apply, truesdellRate_apply, materialTimeDeriv_def,
      PiLp.add_apply, curlVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two,
      divVec3_apply, matAct_apply, vecGrad3_apply, Fin.sum_univ_three, hconv, hcurl_diff]
    ring
  · simp only [Fin.mk_one, truesdellRateCurl_apply, truesdellRate_apply, materialTimeDeriv_def,
      PiLp.add_apply, curlVec3_apply_one, crossVec3_apply_zero, crossVec3_apply_two,
      divVec3_apply, matAct_apply, vecGrad3_apply, Fin.sum_univ_three, hconv, hcurl_diff]
    ring
  · simp only [Fin.reduceFinMk, truesdellRateCurl_apply, truesdellRate_apply, materialTimeDeriv_def,
      PiLp.add_apply, curlVec3_apply_two, crossVec3_apply_zero, crossVec3_apply_one,
      divVec3_apply, matAct_apply, vecGrad3_apply, Fin.sum_univ_three, hconv, hcurl_diff]
    ring

/-- **Iterated (second) Truesdell vector rate** $\overset{\square\square}{\mathbf{q}}$
(`main.tex:1443`). -/
noncomputable def truesdellRate2 (v q : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) : Vec3 :=
  truesdellRate v (truesdellRate v q) x t

lemma truesdellRate2_def (v q : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) :
    truesdellRate2 v q x t = truesdellRate v (truesdellRate v q) x t := by rfl

/-- **Cotter--Rivlin vector rate** $\mathbf{g}^{\triangle} = \dot{\mathbf{g}} + \mathbf{L}^T
\mathbf{g}$ (`main.tex:1441`). -/
noncomputable def cotterRivlinRate (v g : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) : Vec3 :=
  materialTimeDeriv v g x t +
    matAct (vecGrad3 (fun y ↦ v y t) x)ᵀ (g x t)

lemma cotterRivlinRate_def (v g : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) :
    cotterRivlinRate v g x t =
      materialTimeDeriv v g x t +
        matAct (vecGrad3 (fun y ↦ v y t) x)ᵀ (g x t) := by rfl

@[simp, grind =]
lemma cotterRivlinRate_apply (v g : Vec3 → ℝ → Vec3) (x : Vec3) (t : ℝ) (i : Fin 3) :
    cotterRivlinRate v g x t i =
      materialTimeDeriv v g x t i +
        matAct (vecGrad3 (fun y ↦ v y t) x)ᵀ (g x t) i := by
  simp [cotterRivlinRate_def]

/-! ### Jacobi Determinant Rate, Inverse Gradient Rate, and Pullback Identities (`main.tex:1443`) -/

/-- **Jacobi's determinant derivative formula** on $3 \times 3$ matrices: for a differentiable
matrix curve $\mathbf{F}(s)$ with $\det \mathbf{F}(t) \neq 0$,
$(\det \mathbf{F})^{\cdot}(t) = \det \mathbf{F}(t)\,\mathrm{tr}(\dot{\mathbf{F}}(t)
\mathbf{F}(t)^{-1})$. -/
theorem deriv_det_eq_det_mul_trace
    {F : ℝ → Mat3} {t : ℝ}
    (hF : ∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ F s i j) t)
    (hJ : (F t).det ≠ 0) :
    let Fdot : Mat3 := Matrix.of fun i j ↦ deriv (fun s ↦ F s i j) t;
    deriv (fun s ↦ (F s).det) t = (F t).det * (Fdot * (F t)⁻¹).trace := by
  intro Fdot
  have hdet_fn : (fun s ↦ (F s).det) = fun s ↦
      F s 0 0 * (F s 1 1 * F s 2 2 - F s 1 2 * F s 2 1) -
      F s 0 1 * (F s 1 0 * F s 2 2 - F s 1 2 * F s 2 0) +
      F s 0 2 * (F s 1 0 * F s 2 1 - F s 1 1 * F s 2 0) := funext fun s ↦ det3_expanded (F s)
  have hd_term : ∀ a b c d e f : Fin 3,
      HasDerivAt (fun s ↦ F s a b * (F s c d * F s e f - F s c f * F s e d))
        (Fdot a b * (F t c d * F t e f - F t c f * F t e d) +
          F t a b * ((Fdot c d * F t e f + F t c d * Fdot e f) -
            (Fdot c f * F t e d + F t c f * Fdot e d))) t := fun a b c d e f ↦
    (hF a b).hasDerivAt.mul
      (((hF c d).hasDerivAt.mul (hF e f).hasDerivAt).sub
        ((hF c f).hasDerivAt.mul (hF e d).hasDerivAt))
  have hd_full := ((hd_term 0 0 1 1 2 2).sub (hd_term 0 1 1 0 2 2)).add (hd_term 0 2 1 0 2 1)
  have hd_val : deriv (fun s ↦ (F s).det) t =
      (Fdot 0 0 * (F t 1 1 * F t 2 2 - F t 1 2 * F t 2 1) +
        F t 0 0 * ((Fdot 1 1 * F t 2 2 + F t 1 1 * Fdot 2 2) -
          (Fdot 1 2 * F t 2 1 + F t 1 2 * Fdot 2 1))) -
      (Fdot 0 1 * (F t 1 0 * F t 2 2 - F t 1 2 * F t 2 0) +
        F t 0 1 * ((Fdot 1 0 * F t 2 2 + F t 1 0 * Fdot 2 2) -
          (Fdot 1 2 * F t 2 0 + F t 1 2 * Fdot 2 0))) +
      (Fdot 0 2 * (F t 1 0 * F t 2 1 - F t 1 1 * F t 2 0) +
        F t 0 2 * ((Fdot 1 0 * F t 2 1 + F t 1 0 * Fdot 2 1) -
          (Fdot 1 1 * F t 2 0 + F t 1 1 * Fdot 2 0))) := by
    rw [hdet_fn]; convert hd_full.deriv using 2
  have hadj_mul : (F t).adjugate = (F t).det • (F t)⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hJ, one_smul]
  have hrhs : (F t).det * ((F t)⁻¹ * Fdot).trace = ((F t).adjugate * Fdot).trace := by
    rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, ← hadj_mul]
  rw [hd_val, Matrix.trace_mul_comm Fdot (F t)⁻¹, hrhs]
  simp only [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.adjugate_fin_three, Fdot, Matrix.of_apply, Fin.succ_zero_eq_one,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  ring

/-- **Time derivative of the inverse matrix** $(\mathbf{F}^{-1})^{\cdot} =
-\mathbf{F}^{-1} \dot{\mathbf{F}} \mathbf{F}^{-1}$ for a differentiable curve $\mathbf{F}(s)$
with $\det \mathbf{F}(t) \neq 0$. -/
theorem deriv_nonsing_inv_eq
    {F : ℝ → Mat3} {t : ℝ}
    (hF : ∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ F s i j) t)
    (hJ : (F t).det ≠ 0) :
    let Fdot : Mat3 := Matrix.of fun i j ↦ deriv (fun s ↦ F s i j) t;
    (∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ (F s)⁻¹ i j) t) ∧
    ∀ i j : Fin 3,
      deriv (fun s ↦ (F s)⁻¹ i j) t = (-((F t)⁻¹ * Fdot * (F t)⁻¹)) i j := by
  intro Fdot
  have hdet_cont : ContinuousAt (fun s ↦ (F s).det) t :=
    continuousAt_det3 fun i j ↦ (hF i j).continuousAt
  have hdet_ne : ∀ᶠ s in nhds t, (F s).det ≠ 0 := hdet_cont.eventually_ne hJ
  have hinv_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ (F s)⁻¹ i j) t := by
    intro i j
    have hev : (fun s ↦ (F s)⁻¹ i j) =ᶠ[nhds t] fun s ↦ (F s).det⁻¹ * (F s).adjugate i j := by
      filter_upwards [hdet_ne] with s hs
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [hev.differentiableAt_iff]
    have hadj_diff : DifferentiableAt ℝ (fun s ↦ (F s).adjugate i j) t := by
      have hadj_eq : (fun s ↦ (F s).adjugate i j) =
          fun s ↦ (Matrix.of ![![F s 1 1 * F s 2 2 - F s 1 2 * F s 2 1,
            -(F s 0 1 * F s 2 2) + F s 0 2 * F s 2 1,
            F s 0 1 * F s 1 2 - F s 0 2 * F s 1 1],
           ![-(F s 1 0 * F s 2 2) + F s 1 2 * F s 2 0,
            F s 0 0 * F s 2 2 - F s 0 2 * F s 2 0,
            -(F s 0 0 * F s 1 2) + F s 0 2 * F s 1 0],
           ![F s 1 0 * F s 2 1 - F s 1 1 * F s 2 0,
            -(F s 0 0 * F s 2 1) + F s 0 1 * F s 2 0,
            F s 0 0 * F s 1 1 - F s 0 1 * F s 1 0]]) i j :=
        funext fun s ↦ congrFun₂ (Matrix.adjugate_fin_three (F s)) i j
      rw [hadj_eq]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
      all_goals
        first
        | exact ((hF _ _).mul (hF _ _)).sub ((hF _ _).mul (hF _ _))
        | exact (((hF _ _).mul (hF _ _)).neg).add ((hF _ _).mul (hF _ _))
    exact ((differentiableAt_det3 hF).inv hJ).mul hadj_diff
  refine ⟨hinv_diff, fun i j ↦ ?_⟩
  have hprod_eq : ∀ a k : Fin 3,
      (fun s ↦ ∑ m : Fin 3, F s a m * (F s)⁻¹ m k) =ᶠ[nhds t] fun _ ↦ (1 : Mat3) a k := by
    intro a k
    filter_upwards [hdet_ne] with s hs
    simpa [Matrix.mul_apply] using congrFun₂ (Matrix.mul_nonsing_inv (F s) hs.isUnit) a k
  have hprod_deriv : ∀ a k : Fin 3,
      ∑ m : Fin 3, (Fdot a m * (F t)⁻¹ m k + F t a m * deriv (fun s ↦ (F s)⁻¹ m k) t) = 0 := by
    intro a k
    have hs := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
      (A := fun m s ↦ F s a m * (F s)⁻¹ m k)
      fun m _ ↦ (hF a m).hasDerivAt.mul (hinv_diff m k).hasDerivAt
    have h0 : deriv (fun s ↦ ∑ m : Fin 3, F s a m * (F s)⁻¹ m k) t = 0 := by
      rw [(hprod_eq a k).deriv_eq, deriv_const]
    have hval : deriv (fun s ↦ ∑ m : Fin 3, F s a m * (F s)⁻¹ m k) t =
        ∑ m : Fin 3, (Fdot a m * (F t)⁻¹ m k + F t a m * deriv (fun s ↦ (F s)⁻¹ m k) t) := by
      have hs' : deriv (fun s ↦ ∑ m : Fin 3, F s a m * (F s)⁻¹ m k) t =
          ∑ m : Fin 3, (deriv (fun s ↦ F s a m) t * (F t)⁻¹ m k +
            F t a m * deriv (fun s ↦ (F s)⁻¹ m k) t) := by
        convert hs.deriv using 2; ext s; simp
      rw [hs']
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [Fdot]
    linarith
  let Dinv : Mat3 := Matrix.of fun m k ↦ deriv (fun s ↦ (F s)⁻¹ m k) t
  have hmat : F t * Dinv = -(Fdot * (F t)⁻¹) := by
    ext a k
    have h := hprod_deriv a k
    simp only [Matrix.mul_apply, Dinv, Matrix.of_apply, Matrix.neg_apply, Finset.sum_add_distrib]
      at h ⊢
    linarith
  have hsol : Dinv = -((F t)⁻¹ * Fdot * (F t)⁻¹) := by
    calc Dinv = ((F t)⁻¹ * F t) * Dinv := by
          rw [Matrix.nonsing_inv_mul (F t) hJ.isUnit, one_mul]
      _ = (F t)⁻¹ * (F t * Dinv) := by rw [mul_assoc]
      _ = (F t)⁻¹ * (-(Fdot * (F t)⁻¹)) := by rw [hmat]
      _ = -((F t)⁻¹ * Fdot * (F t)⁻¹) := by rw [Matrix.mul_neg, mul_assoc]
  exact congrFun₂ hsol i j

private lemma differentiableAt_F_entries
    {χ : Vec3 → ℝ → Vec3} {X : Vec3} {t : ℝ}
    (hχ_C2 : ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ χ p.1 p.2) (X, t)) :
    ∀ i K : Fin 3, DifferentiableAt ℝ (fun s ↦ vecGrad3 (fun Y ↦ χ Y s) X i K) t := by
  intro i K
  have hχi_C2 : ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ χ p.1 p.2 i) (X, t) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp (X, t) hχ_C2
  let Gi : Vec3 × ℝ → ℝ := fun p ↦ χ p.1 p.2 i
  let eK : Vec3 × ℝ := (EuclideanSpace.single K 1, 0)
  have hopen : ∀ᶠ p in nhds (X, t), DifferentiableAt ℝ Gi p :=
    (hχi_C2.eventually (by simp)).mp
      (Filter.Eventually.of_forall fun p hp ↦ hp.differentiableAt (by simp))
  have ht : ∀ᶠ s in nhds t, DifferentiableAt ℝ Gi (X, s) :=
    (continuousAt_const.prodMk continuousAt_id).eventually hopen
  have hev : (fun s ↦ vecGrad3 (fun Y ↦ χ Y s) X i K) =ᶠ[nhds t] fun s ↦ fderiv ℝ Gi (X, s) eK := by
    filter_upwards [ht] with s hs
    have h1 : HasFDerivAt (Gi ∘ fun Y : Vec3 ↦ (Y, s))
        ((fderiv ℝ Gi (X, s)).comp (ContinuousLinearMap.inl ℝ Vec3 ℝ)) X :=
      HasFDerivAt.comp X hs.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) X s)
    rw [vecGrad3_apply, partialScalar3_def]
    change fderiv ℝ (Gi ∘ fun Y : Vec3 ↦ (Y, s)) X (EuclideanSpace.single K 1) = _
    rw [h1.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  have hd : HasDerivAt (fun s ↦ fderiv ℝ Gi (X, s) eK)
      (fderiv ℝ (fderiv ℝ Gi) (X, t) (0, 1) eK) t :=
    (hχi_C2.hasFDerivAt_fderiv_apply le_rfl eK).comp_hasDerivAt t
      ((hasDerivAt_const t X).prodMk (hasDerivAt_id t))
  exact (hd.congr_of_eventuallyEq hev).differentiableAt

/-- **First Piola pullback rate identity** (`main.tex:1443`):
$(J \mathbf{F}^{-1} \hat{\mathbf{q}})^{\cdot} = J \mathbf{F}^{-1} \overset{\square}{\mathbf{q}}$,
where $\hat{\mathbf{q}}(\mathbf{X}, s) = \mathbf{q}(\boldsymbol{\chi}(\mathbf{X}, s), s)$. -/
theorem deriv_piolaPullback_eq_truesdellRate
    {χ v q : Vec3 → ℝ → Vec3} {X : Vec3} {t : ℝ}
    (hχ_C2 : ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ χ p.1 p.2) (X, t))
    (hv_diff : DifferentiableAt ℝ (fun x ↦ v x t) (χ X t))
    (hv_eq : ∀ Y, v (χ Y t) t = deriv (fun s ↦ χ Y s) t)
    (hq_diff : DifferentiableAt ℝ (fun p : Vec3 × ℝ ↦ q p.1 p.2) (χ X t, t))
    (hJ : 0 < (vecGrad3 (fun Y ↦ χ Y t) X).det) :
    let F := fun s ↦ vecGrad3 (fun Y ↦ χ Y s) X;
    deriv (fun s ↦ piolaPullback (F s) (q (χ X s) s)) t =
      piolaPullback (F t) (truesdellRate v q (χ X t) t) := by
  intro F
  have hJne : (F t).det ≠ 0 := ne_of_gt hJ
  have hC1 : DifferentiableAt ℝ (fun p : Vec3 × ℝ ↦ χ p.1 p.2) (X, t) :=
    hχ_C2.differentiableAt (by simp)
  have hχ_t : DifferentiableAt ℝ (fun s ↦ χ X s) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ (X, s)) (0, 1) t :=
      (hasDerivAt_const t X).prodMk (hasDerivAt_id t)
    exact (HasFDerivAt.comp_hasDerivAt t hC1.hasFDerivAt hp).differentiableAt
  have hq_comp_diff : DifferentiableAt ℝ (fun s ↦ q (χ X s) s) t :=
    DifferentiableAt.comp (g := fun p : Vec3 × ℝ ↦ q p.1 p.2) (f := fun s : ℝ ↦ (χ X s, s)) t
      hq_diff (hχ_t.prodMk differentiableAt_id)
  have hq_dot : deriv (fun s ↦ q (χ X s) s) t = materialTimeDeriv v q (χ X t) t :=
    materialTimeDeriv_comp_motion hq_diff hχ_t (hv_eq X)
  have hF_diff : ∀ i K : Fin 3, DifferentiableAt ℝ (fun s ↦ F s i K) t :=
    differentiableAt_F_entries hχ_C2
  let Fdot : Mat3 := Matrix.of fun i K ↦ deriv (fun s ↦ F s i K) t
  let L : Mat3 := vecGrad3 (fun x ↦ v x t) (χ X t)
  have hL : L = Fdot * (F t)⁻¹ := velocity_gradient_eq hχ_C2 hv_diff hv_eq hJ
  have hJ_diff : DifferentiableAt ℝ (fun s ↦ (F s).det) t := differentiableAt_det3 hF_diff
  have hJ_deriv : deriv (fun s ↦ (F s).det) t = (F t).det * divVec3 (fun x ↦ v x t) (χ X t) := by
    rw [deriv_det_eq_det_mul_trace hF_diff hJne, ← hL, trace_vecGrad3_eq_divVec3]
  rcases deriv_nonsing_inv_eq hF_diff hJne with ⟨hFinv_diff, hFinv_deriv⟩
  have hFinv_L : ∀ i j : Fin 3, deriv (fun s ↦ (F s)⁻¹ i j) t = (-((F t)⁻¹ * L)) i j := fun i j ↦ by
    rw [hFinv_deriv i j, hL, mul_assoc]
  have hcoord_diff : ∀ i : Fin 3,
      DifferentiableAt ℝ (fun s ↦ piolaPullback (F s) (q (χ X s) s) i) t := fun i ↦ by
    have hfn : (fun s ↦ piolaPullback (F s) (q (χ X s) s) i) =
        fun s ↦ (F s).det * ∑ j : Fin 3, (F s)⁻¹ i j * q (χ X s) s j :=
      funext fun s ↦ piolaPullback_apply (F s) (q (χ X s) s) i
    rw [hfn]
    exact hJ_diff.mul (DifferentiableAt.fun_sum fun j _ ↦
      (hFinv_diff i j).mul (differentiableAt_vec3_coords_iff.mp hq_comp_diff j))
  ext i
  rw [deriv_vec3_coord (differentiableAt_vec3_coords_iff.mpr hcoord_diff) i]
  have hfn : (fun s ↦ piolaPullback (F s) (q (χ X s) s) i) =
      fun s ↦ (F s).det * ∑ j : Fin 3, (F s)⁻¹ i j * q (χ X s) s j :=
    funext fun s ↦ piolaPullback_apply (F s) (q (χ X s) s) i
  have hsum_d : HasDerivAt (fun s ↦ ∑ j : Fin 3, (F s)⁻¹ i j * q (χ X s) s j)
      (∑ j : Fin 3, (deriv (fun s ↦ (F s)⁻¹ i j) t * q (χ X t) t j +
        (F t)⁻¹ i j * deriv (fun s ↦ q (χ X s) s j) t)) t := by
    have hs := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
      (A := fun j s ↦ (F s)⁻¹ i j * q (χ X s) s j)
      fun j _ ↦ (hFinv_diff i j).hasDerivAt.mul
        (differentiableAt_vec3_coords_iff.mp hq_comp_diff j).hasDerivAt
    convert hs using 1; ext s; simp
  have hfull_val : deriv (fun s ↦ (F s).det * ∑ j : Fin 3, (F s)⁻¹ i j * q (χ X s) s j) t =
      deriv (fun s ↦ (F s).det) t * ∑ j : Fin 3, (F t)⁻¹ i j * q (χ X t) t j +
        (F t).det * ∑ j : Fin 3, (deriv (fun s ↦ (F s)⁻¹ i j) t * q (χ X t) t j +
          (F t)⁻¹ i j * deriv (fun s ↦ q (χ X s) s j) t) := by
    convert (hJ_diff.hasDerivAt.mul hsum_d).deriv using 2
  rw [hfn, hfull_val, hJ_deriv, piolaPullback_apply]
  have hq_c : ∀ j : Fin 3, deriv (fun s ↦ q (χ X s) s j) t = materialTimeDeriv v q (χ X t) t j :=
    fun j ↦ by rw [← deriv_vec3_coord hq_comp_diff j, hq_dot]
  simp_rw [hFinv_L, hq_c, truesdellRate_apply, Matrix.neg_apply, Matrix.mul_apply, matAct_apply,
    Fin.sum_univ_three]
  dsimp only [L]; ring

/-- **Second Piola pullback rate identity** (`main.tex:1443`):
$(J \mathbf{F}^{-1} \hat{\mathbf{q}})^{\cdot\cdot} = J \mathbf{F}^{-1}
\overset{\square\square}{\mathbf{q}}$ when the kinematic and regularity assumptions hold on a
neighborhood of $t$. -/
theorem deriv2_piolaPullback_eq_truesdellRate2
    {χ v q : Vec3 → ℝ → Vec3} {X : Vec3} {t : ℝ}
    (hχ_C2 : ∀ᶠ s in nhds t, ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ χ p.1 p.2) (X, s))
    (hv_diff : ∀ᶠ s in nhds t, DifferentiableAt ℝ (fun x ↦ v x s) (χ X s))
    (hv_eq : ∀ᶠ s in nhds t, ∀ Y, v (χ Y s) s = deriv (fun u ↦ χ Y u) s)
    (hq_diff : ∀ᶠ s in nhds t, DifferentiableAt ℝ (fun p : Vec3 × ℝ ↦ q p.1 p.2) (χ X s, s))
    (hq1_diff : DifferentiableAt ℝ (fun p : Vec3 × ℝ ↦ truesdellRate v q p.1 p.2) (χ X t, t))
    (hJ : 0 < (vecGrad3 (fun Y ↦ χ Y t) X).det) :
    let F := fun s ↦ vecGrad3 (fun Y ↦ χ Y s) X;
    deriv (deriv (fun s ↦ piolaPullback (F s) (q (χ X s) s))) t =
      piolaPullback (F t) (truesdellRate2 v q (χ X t) t) := by
  intro F
  have hJ_cont : ContinuousAt (fun s ↦ (F s).det) t :=
    continuousAt_det3 fun i K ↦ (differentiableAt_F_entries hχ_C2.self_of_nhds i K).continuousAt
  have hJ_pos : ∀ᶠ s in nhds t, 0 < (F s).det := hJ_cont.eventually (lt_mem_nhds hJ)
  have hev : deriv (fun s ↦ piolaPullback (F s) (q (χ X s) s)) =ᶠ[nhds t]
      fun s ↦ piolaPullback (F s) (truesdellRate v q (χ X s) s) := by
    filter_upwards [hχ_C2, hv_diff, hv_eq, hq_diff, hJ_pos] with s h1 h2 h3 h4 h5
    exact deriv_piolaPullback_eq_truesdellRate h1 h2 h3 h4 h5
  rw [hev.deriv_eq]
  exact deriv_piolaPullback_eq_truesdellRate hχ_C2.self_of_nhds hv_diff.self_of_nhds
    hv_eq.self_of_nhds hq1_diff hJ

/-- **Cotter--Rivlin pullback rate identity** (`main.tex:1443`):
$(\mathbf{F}^T \hat{\mathbf{g}})^{\cdot} = \mathbf{F}^T \mathbf{g}^{\triangle}$ for any vector
field $\mathbf{g}$, and in particular $(\nabla_{\mathrm{R}} \hat{\theta})^{\cdot} =
\mathbf{F}^T (\nabla \theta)^{\triangle}$. -/
theorem deriv_pullback_grad_eq_cotterRivlinRate
    {χ v g : Vec3 → ℝ → Vec3} {X : Vec3} {t : ℝ}
    (hχ_C2 : ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ χ p.1 p.2) (X, t))
    (hv_diff : DifferentiableAt ℝ (fun x ↦ v x t) (χ X t))
    (hv_eq : ∀ Y, v (χ Y t) t = deriv (fun s ↦ χ Y s) t)
    (hg_diff : DifferentiableAt ℝ (fun p : Vec3 × ℝ ↦ g p.1 p.2) (χ X t, t))
    (hJ : 0 < (vecGrad3 (fun Y ↦ χ Y t) X).det) :
    let F := fun s ↦ vecGrad3 (fun Y ↦ χ Y s) X;
    deriv (fun s ↦ matAct (F s)ᵀ (g (χ X s) s)) t =
      matAct (F t)ᵀ (cotterRivlinRate v g (χ X t) t) := by
  intro F
  have hC1 : DifferentiableAt ℝ (fun p : Vec3 × ℝ ↦ χ p.1 p.2) (X, t) :=
    hχ_C2.differentiableAt (by simp)
  have hχ_t : DifferentiableAt ℝ (fun s ↦ χ X s) t := by
    have hp : HasDerivAt (fun s : ℝ ↦ (X, s)) (0, 1) t :=
      (hasDerivAt_const t X).prodMk (hasDerivAt_id t)
    exact (HasFDerivAt.comp_hasDerivAt t hC1.hasFDerivAt hp).differentiableAt
  have hg_comp_diff : DifferentiableAt ℝ (fun s ↦ g (χ X s) s) t :=
    DifferentiableAt.comp (g := fun p : Vec3 × ℝ ↦ g p.1 p.2) (f := fun s : ℝ ↦ (χ X s, s)) t
      hg_diff (hχ_t.prodMk differentiableAt_id)
  have hg_dot : deriv (fun s ↦ g (χ X s) s) t = materialTimeDeriv v g (χ X t) t :=
    materialTimeDeriv_comp_motion hg_diff hχ_t (hv_eq X)
  have hF_diff : ∀ i K : Fin 3, DifferentiableAt ℝ (fun s ↦ F s i K) t :=
    differentiableAt_F_entries hχ_C2
  let Fdot : Mat3 := Matrix.of fun i K ↦ deriv (fun s ↦ F s i K) t
  let L : Mat3 := vecGrad3 (fun x ↦ v x t) (χ X t)
  have hL : L = Fdot * (F t)⁻¹ := velocity_gradient_eq hχ_C2 hv_diff hv_eq hJ
  have hFdot : Fdot = L * F t := by
    rw [hL, mul_assoc, Matrix.nonsing_inv_mul (F t) (ne_of_gt hJ).isUnit, mul_one]
  have hcoord_diff : ∀ K : Fin 3,
      DifferentiableAt ℝ (fun s ↦ matAct (F s)ᵀ (g (χ X s) s) K) t := fun K ↦ by
    have hfn : (fun s ↦ matAct (F s)ᵀ (g (χ X s) s) K) =
        fun s ↦ ∑ i : Fin 3, F s i K * g (χ X s) s i := by
      ext s; simp [matAct_apply, Matrix.transpose_apply]
    rw [hfn]
    exact DifferentiableAt.fun_sum fun i _ ↦
      (hF_diff i K).mul (differentiableAt_vec3_coords_iff.mp hg_comp_diff i)
  ext K
  rw [deriv_vec3_coord (differentiableAt_vec3_coords_iff.mpr hcoord_diff) K]
  have hfn : (fun s ↦ matAct (F s)ᵀ (g (χ X s) s) K) =
      fun s ↦ ∑ i : Fin 3, F s i K * g (χ X s) s i := by
    ext s; simp [matAct_apply, Matrix.transpose_apply]
  have hsum_d : deriv (fun s ↦ ∑ i : Fin 3, F s i K * g (χ X s) s i) t =
      ∑ i : Fin 3, (Fdot i K * g (χ X t) t i + F t i K * deriv (fun s ↦ g (χ X s) s i) t) := by
    have hs := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
      (A := fun i s ↦ F s i K * g (χ X s) s i)
      fun i _ ↦ (hF_diff i K).hasDerivAt.mul
        (differentiableAt_vec3_coords_iff.mp hg_comp_diff i).hasDerivAt
    have hs' : deriv (fun s ↦ ∑ i : Fin 3, F s i K * g (χ X s) s i) t =
        ∑ i : Fin 3, (deriv (fun s ↦ F s i K) t * g (χ X t) t i +
          F t i K * deriv (fun s ↦ g (χ X s) s i) t) := by
      convert hs.deriv using 2
      ext s; simp
    rw [hs']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fdot]
  have hg_c : ∀ i : Fin 3, deriv (fun s ↦ g (χ X s) s i) t = materialTimeDeriv v g (χ X t) t i :=
    fun i ↦ by rw [← deriv_vec3_coord hg_comp_diff i, hg_dot]
  rw [hfn, hsum_d]
  simp_rw [hg_c, hFdot]
  simp only [matAct_apply, Matrix.transpose_apply, Matrix.mul_apply, cotterRivlinRate_apply,
    Fin.sum_univ_three]
  dsimp only [L]; ring

/-! ### Spatial Viscosity Tensors, Finger Tensor, and Spatial Burgers Equation -/

/-- Spatial pushforward viscosity tensor $\boldsymbol{\mu}_s = J^{-1} \mathbf{F}
\boldsymbol{\mu} \mathbf{F}^T$ (`main.tex:1449`). -/
noncomputable def spatialViscosityTensor (F μ : Mat3) : Mat3 :=
  (F.det)⁻¹ • (F * μ * Fᵀ)

lemma spatialViscosityTensor_def (F μ : Mat3) :
    spatialViscosityTensor F μ = (F.det)⁻¹ • (F * μ * Fᵀ) := by rfl

/-- Left Cauchy--Green (Finger) deformation tensor $\mathbf{B} = \mathbf{F} \mathbf{F}^T$
(`main.tex:1451`). -/
def fingerTensor (F : Mat3) : Mat3 :=
  F * Fᵀ

lemma fingerTensor_def (F : Mat3) : fingerTensor F = F * Fᵀ := by rfl

/-- Isotropic specialization $\boldsymbol{\mu}_s = J^{-1} \mu \mathbf{B}$ (`main.tex:1451`). -/
theorem spatialViscosityTensor_iso (F : Mat3) (μ : ℝ) :
    spatialViscosityTensor F (μ • (1 : Mat3)) = ((F.det)⁻¹ * μ) • fingerTensor F := by
  rw [spatialViscosityTensor_def, fingerTensor_def, Matrix.mul_smul, Matrix.smul_mul,
    mul_one, smul_smul]

/-- Spatial anisotropic Burgers-type rate constitutive relation (`\eqref{Burgers_spatial}`):
$\lambda \overset{\square\square}{\mathbf{q}} + \tau \overset{\square}{\mathbf{q}} + \mathbf{q}
= -\boldsymbol{\mu}_s \nabla \theta - \tau \boldsymbol{\nu}_s (\nabla \theta)^{\triangle}$. -/
def IsSpatialAnisotropicBurgersConductor (lam τ : ℝ) (μs νs : Mat3)
    (q q_truesdell q_truesdell2 gradθ gradθ_cotterRivlin : Vec3) : Prop :=
  lam • q_truesdell2 + τ • q_truesdell + q =
    -matAct μs gradθ - τ • matAct νs gradθ_cotterRivlin

lemma isSpatialAnisotropicBurgersConductor_def (lam τ : ℝ) (μs νs : Mat3)
    (q q_truesdell q_truesdell2 gradθ gradθ_cotterRivlin : Vec3) :
    IsSpatialAnisotropicBurgersConductor lam τ μs νs q q_truesdell q_truesdell2
        gradθ gradθ_cotterRivlin =
      (lam • q_truesdell2 + τ • q_truesdell + q =
        -matAct μs gradθ - τ • matAct νs gradθ_cotterRivlin) := by rfl

@[simp, grind =]
lemma isSpatialAnisotropicBurgersConductor_iff {lam τ : ℝ} {μs νs : Mat3}
    {q q_truesdell q_truesdell2 gradθ gradθ_cotterRivlin : Vec3} :
    IsSpatialAnisotropicBurgersConductor lam τ μs νs q q_truesdell q_truesdell2
        gradθ gradθ_cotterRivlin ↔
      lam • q_truesdell2 + τ • q_truesdell + q =
        -matAct μs gradθ - τ • matAct νs gradθ_cotterRivlin := by rfl

/-- **Equivalence of material and spatial Burgers constitutive laws** (`\eqref{JCL}` ↔
`\eqref{Burgers_spatial}`, `main.tex:1443-1448`): when $J = \det \mathbf{F} > 0$, pulling back
$\mathbf{q}_{\mathrm{R}} = J \mathbf{F}^{-1} \mathbf{q}$, $\dot{\mathbf{q}}_{\mathrm{R}} = J
\mathbf{F}^{-1} \overset{\square}{\mathbf{q}}$, $\ddot{\mathbf{q}}_{\mathrm{R}} = J \mathbf{F}^{-1}
\overset{\square\square}{\mathbf{q}}$, $\nabla_{\mathrm{R}} \hat{\theta} = \mathbf{F}^T \nabla
\theta$, and $\nabla_{\mathrm{R}} \dot{\hat{\theta}} = \mathbf{F}^T (\nabla \theta)^{\triangle}$
makes the material Burgers equation equivalent to the spatial Burgers equation with
$\boldsymbol{\mu}_s = J^{-1} \mathbf{F} \boldsymbol{\mu} \mathbf{F}^T$ and
$\boldsymbol{\nu}_s = J^{-1} \mathbf{F} \boldsymbol{\nu} \mathbf{F}^T$. -/
theorem burgers_material_iff_spatial
    {lam τ : ℝ} {μ ν : Mat3} {F : Mat3} (hJ : 0 < F.det)
    (q q_truesdell q_truesdell2 gradθ gradθ_cotterRivlin : Vec3) :
    IsAnisotropicBurgersConductor lam τ μ ν
        (piolaPullback F q) (piolaPullback F q_truesdell) (piolaPullback F q_truesdell2)
        (matAct Fᵀ gradθ) (matAct Fᵀ gradθ_cotterRivlin) ↔
      IsSpatialAnisotropicBurgersConductor lam τ
        (spatialViscosityTensor F μ) (spatialViscosityTensor F ν)
        q q_truesdell q_truesdell2 gradθ gradθ_cotterRivlin := by
  have hJne : F.det ≠ 0 := ne_of_gt hJ
  have hFFinv : F * F⁻¹ = 1 := Matrix.mul_nonsing_inv F hJne.isUnit
  have hFinvF : F⁻¹ * F = 1 := Matrix.nonsing_inv_mul F hJne.isUnit
  have hlhs :
      lam • piolaPullback F q_truesdell2 + τ • piolaPullback F q_truesdell +
          piolaPullback F q =
        F.det • matAct F⁻¹ (lam • q_truesdell2 + τ • q_truesdell + q) := by
    simp only [piolaPullback_def, smul_smul, matAct_add_right, matAct_smul_right]; module
  have hrhs :
      -matAct μ (matAct Fᵀ gradθ) - τ • matAct ν (matAct Fᵀ gradθ_cotterRivlin) =
        F.det • matAct F⁻¹
          (-matAct (spatialViscosityTensor F μ) gradθ -
            τ • matAct (spatialViscosityTensor F ν) gradθ_cotterRivlin) := by
    simp only [spatialViscosityTensor_def, matAct_smul_left, matAct_smul_right,
      matAct_neg_right, matAct_sub_right, ← matAct_mul]
    have h1 : F⁻¹ * (F * μ * Fᵀ) = μ * Fᵀ := by
      calc F⁻¹ * (F * μ * Fᵀ) = ((F⁻¹ * F) * μ) * Fᵀ := by simp only [mul_assoc]
        _ = μ * Fᵀ := by rw [hFinvF, one_mul]
    have h2 : F⁻¹ * (F * ν * Fᵀ) = ν * Fᵀ := by
      calc F⁻¹ * (F * ν * Fᵀ) = ((F⁻¹ * F) * ν) * Fᵀ := by simp only [mul_assoc]
        _ = ν * Fᵀ := by rw [hFinvF, one_mul]
    rw [h1, h2]; ext i
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hJne]
  rw [isAnisotropicBurgersConductor_iff, isSpatialAnisotropicBurgersConductor_iff, hlhs, hrhs]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hmul := congrArg (fun u : Vec3 ↦ (F.det)⁻¹ • matAct F u) h
  simp only [matAct_smul_right, smul_smul, inv_mul_cancel₀ hJne, one_smul,
    ← matAct_mul, hFFinv, matAct_one] at hmul
  exact hmul

/-! ### Euclidean Frame-Indifference (Objectivity) (`main.tex:1452`) -/

private lemma orthog_transpose_mul_self {Q : Mat3} (hQ : Q * Qᵀ = 1) : Qᵀ * Q = 1 := by
  have hdet : Q.det ≠ 0 := by
    intro h0
    have hd := congrArg Matrix.det hQ
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
    exact zero_ne_one hd
  have hinv : Q⁻¹ = Qᵀ := Matrix.inv_eq_right_inv hQ
  rw [← hinv, Matrix.nonsing_inv_mul Q hdet.isUnit]

private lemma deriv_orthog_mul_transpose_skew
    {Q : ℝ → Mat3} {t : ℝ}
    (hQ_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ Q s i j) t)
    (hQ_orth : ∀ᶠ s in nhds t, Q s * (Q s)ᵀ = 1) :
    let Qdot : Mat3 := Matrix.of fun i j ↦ deriv (fun s ↦ Q s i j) t;
    let Ω : Mat3 := Qdot * (Q t)ᵀ;
    Ωᵀ = -Ω ∧ Ω.trace = 0 := by
  intro Qdot Ω
  have hskew : Ωᵀ = -Ω := by
    ext i j
    have hprod : (fun s ↦ ∑ k : Fin 3, Q s i k * Q s j k) =ᶠ[nhds t] fun _ ↦ (1 : Mat3) i j := by
      filter_upwards [hQ_orth] with s hs
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun₂ hs i j
    have hs := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
      (A := fun k s ↦ Q s i k * Q s j k)
      fun k _ ↦ (hQ_diff i k).hasDerivAt.mul (hQ_diff j k).hasDerivAt
    have hd0 : deriv (fun s ↦ ∑ k : Fin 3, Q s i k * Q s j k) t = 0 := by
      rw [hprod.deriv_eq, deriv_const]
    have hval : deriv (fun s ↦ ∑ k : Fin 3, Q s i k * Q s j k) t =
        ∑ k : Fin 3, (Qdot i k * Q t j k + Q t i k * Qdot j k) := by
      have hs' : deriv (fun s ↦ ∑ k : Fin 3, Q s i k * Q s j k) t =
          ∑ k : Fin 3, (deriv (fun s ↦ Q s i k) t * Q t j k +
            Q t i k * deriv (fun s ↦ Q s j k) t) := by
        convert hs.deriv using 2; ext s; simp
      rw [hs']
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Qdot]
    have hsum0 : ∑ k : Fin 3, (Qdot i k * Q t j k + Q t i k * Qdot j k) = 0 := by linarith
    simp only [Ω, Qdot, Matrix.transpose_apply, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.of_apply, Finset.sum_add_distrib] at hsum0 ⊢
    have hcomm : ∑ k : Fin 3, Q t i k * deriv (fun s ↦ Q s j k) t =
        ∑ k : Fin 3, deriv (fun s ↦ Q s j k) t * Q t i k :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hcomm] at hsum0
    linarith
  have htr : Ω.trace = 0 := by
    have h1 := congrArg Matrix.trace hskew
    rw [Matrix.trace_transpose, Matrix.trace_neg] at h1
    linarith
  exact ⟨hskew, htr⟩

/-- **Euclidean frame-indifference (objectivity) of the Truesdell vector rate** (`main.tex:1452`):
under a time-dependent orthogonal observer transformation $\mathbf{x}^* = \mathbf{c}(t) +
\mathbf{Q}(t) \mathbf{x}$ with $\mathbf{Q}(t) \mathbf{Q}(t)^T = \mathbf{1}$ (in particular
$\mathbf{Q}(t) \in \mathrm{SO}(3)$), where $\mathbf{q}^* = \mathbf{Q}\mathbf{q}$,
$\dot{\mathbf{q}}^* = \dot{\mathbf{Q}}\mathbf{q} + \mathbf{Q}\dot{\mathbf{q}}$, and
$\mathbf{L}^* = \dot{\mathbf{Q}}\mathbf{Q}^T + \mathbf{Q}\mathbf{L}\mathbf{Q}^T$, the Truesdell
rate transforms objectively as $\overset{\square}{\mathbf{q}^*} = \mathbf{Q}
\overset{\square}{\mathbf{q}}$. -/
theorem truesdellRate_objective
    {Q : ℝ → Mat3} {v v_star q q_star : Vec3 → ℝ → Vec3} {x x_star : Vec3} {t : ℝ}
    (hQ_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ Q s i j) t)
    (hQ_orth : ∀ᶠ s in nhds t, Q s * (Q s)ᵀ = 1)
    (hq_obj : q_star x_star t = matAct (Q t) (q x t))
    (hq_dot_obj :
      materialTimeDeriv v_star q_star x_star t =
        matAct (Matrix.of fun i j ↦ deriv (fun s ↦ Q s i j) t) (q x t) +
          matAct (Q t) (materialTimeDeriv v q x t))
    (hL_obj :
      vecGrad3 (fun y ↦ v_star y t) x_star =
        (Matrix.of fun i j ↦ deriv (fun s ↦ Q s i j) t) * (Q t)ᵀ +
          Q t * vecGrad3 (fun y ↦ v y t) x * (Q t)ᵀ) :
    truesdellRate v_star q_star x_star t = matAct (Q t) (truesdellRate v q x t) := by
  let Qdot : Mat3 := Matrix.of fun i j ↦ deriv (fun s ↦ Q s i j) t
  let L : Mat3 := vecGrad3 (fun y ↦ v y t) x
  have hleft : (Q t)ᵀ * Q t = 1 := orthog_transpose_mul_self hQ_orth.self_of_nhds
  rcases deriv_orthog_mul_transpose_skew hQ_diff hQ_orth with ⟨_, hΩ_tr⟩
  have hdiv_inv : divVec3 (fun y ↦ v_star y t) x_star = divVec3 (fun y ↦ v y t) x := by
    rw [← trace_vecGrad3_eq_divVec3, ← trace_vecGrad3_eq_divVec3, hL_obj, Matrix.trace_add]
    have htr2 : (Q t * L * (Q t)ᵀ).trace = L.trace := by
      calc (Q t * L * (Q t)ᵀ).trace = ((Q t)ᵀ * (Q t * L)).trace :=
            Matrix.trace_mul_comm (Q t * L) (Q t)ᵀ
        _ = ((Q t)ᵀ * Q t * L).trace := by simp only [mul_assoc]
        _ = L.trace := by rw [hleft, one_mul]
    dsimp only [Qdot, L] at hΩ_tr htr2
    rw [hΩ_tr, htr2, zero_add]
  rw [truesdellRate_def, truesdellRate_def, hq_dot_obj, hL_obj, hq_obj, hdiv_inv]
  have hLq :
      matAct (Qdot * (Q t)ᵀ + Q t * L * (Q t)ᵀ) (matAct (Q t) (q x t)) =
        matAct Qdot (q x t) + matAct (Q t) (matAct L (q x t)) := by
    rw [matAct_add_left, ← matAct_mul, ← matAct_mul]
    have hm1 : Qdot * (Q t)ᵀ * Q t = Qdot := by rw [mul_assoc, hleft, mul_one]
    have hm2 : Q t * L * (Q t)ᵀ * Q t = Q t * L := by
      calc Q t * L * (Q t)ᵀ * Q t = Q t * L * ((Q t)ᵀ * Q t) := by simp only [mul_assoc]
        _ = Q t * L := by rw [hleft, mul_one]
    rw [hm1, hm2, matAct_mul]
  dsimp only [Qdot, L] at hLq
  rw [hLq, matAct_add_right, matAct_sub_right, matAct_smul_right]
  abel

private lemma deriv_matAct_vec3
    {Q : ℝ → Mat3} {u : ℝ → Vec3} {t : ℝ}
    (hQ : ∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ Q s i j) t)
    (hu : DifferentiableAt ℝ u t) :
    deriv (fun s ↦ matAct (Q s) (u s)) t =
      matAct (Matrix.of fun i j ↦ deriv (fun s ↦ Q s i j) t) (u t) +
        matAct (Q t) (deriv u t) := by
  have hu_c : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ u s j) t :=
    differentiableAt_vec3_coords_iff.mp hu
  have hprod_c : ∀ i : Fin 3,
      DifferentiableAt ℝ (fun s ↦ matAct (Q s) (u s) i) t := fun i ↦ by
    have hfn : (fun s ↦ matAct (Q s) (u s) i) = fun s ↦ ∑ j : Fin 3, Q s i j * u s j := by
      ext s; simp [matAct_apply]
    rw [hfn]
    exact DifferentiableAt.fun_sum fun j _ ↦ (hQ i j).mul (hu_c j)
  ext i
  rw [deriv_vec3_coord (differentiableAt_vec3_coords_iff.mpr hprod_c) i]
  have hsum : HasDerivAt (fun s ↦ ∑ j : Fin 3, Q s i j * u s j)
      (∑ j : Fin 3, (deriv (fun s ↦ Q s i j) t * u t j + Q t i j * deriv (fun s ↦ u s j) t)) t := by
    have hs := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
      (A := fun j s ↦ Q s i j * u s j)
      fun j _ ↦ (hQ i j).hasDerivAt.mul (hu_c j).hasDerivAt
    convert hs using 1; ext s; simp
  have hfn : (fun s ↦ matAct (Q s) (u s) i) = fun s ↦ ∑ j : Fin 3, Q s i j * u s j := by
    ext s; simp [matAct_apply]
  rw [hfn, hsum.deriv, PiLp.add_apply, matAct_apply, matAct_apply, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by simp)
    (Finset.sum_congr rfl fun j _ ↦ by rw [deriv_vec3_coord hu j])

/-- **Euclidean frame-indifference (objectivity) of the second Truesdell vector rate**
(`main.tex:1452`): along motions $\boldsymbol{\chi}$ and $\boldsymbol{\chi}^*$ satisfying
neighborhood objectivity of $\mathbf{q}$ and $\mathbf{L}$,
$\overset{\square\square}{\mathbf{q}^*} = \mathbf{Q}\,\overset{\square\square}{\mathbf{q}}$. -/
theorem truesdellRate2_objective
    {Q : ℝ → Mat3} {v v_star q q_star : Vec3 → ℝ → Vec3} {χ χ_star : ℝ → Vec3} {t : ℝ}
    (hQ_diff : ∀ᶠ s in nhds t, ∀ i j : Fin 3, DifferentiableAt ℝ (fun u ↦ Q u i j) s)
    (hQ_orth : ∀ᶠ s in nhds t, Q s * (Q s)ᵀ = 1)
    (hχ_diff : ∀ᶠ s in nhds t, DifferentiableAt ℝ χ s)
    (hχ_star_diff : ∀ᶠ s in nhds t, DifferentiableAt ℝ χ_star s)
    (hχ_v : ∀ᶠ s in nhds t, v (χ s) s = deriv χ s)
    (hχ_star_v : ∀ᶠ s in nhds t, v_star (χ_star s) s = deriv χ_star s)
    (hq_diff : ∀ᶠ s in nhds t, DifferentiableAt ℝ (fun p : Vec3 × ℝ ↦ q p.1 p.2) (χ s, s))
    (hq_star_diff : ∀ᶠ s in nhds t,
      DifferentiableAt ℝ (fun p : Vec3 × ℝ ↦ q_star p.1 p.2) (χ_star s, s))
    (hq1_diff : DifferentiableAt ℝ (fun p : Vec3 × ℝ ↦ truesdellRate v q p.1 p.2) (χ t, t))
    (hq1_star_diff : DifferentiableAt ℝ
      (fun p : Vec3 × ℝ ↦ truesdellRate v_star q_star p.1 p.2) (χ_star t, t))
    (hq_obj : ∀ᶠ s in nhds t, q_star (χ_star s) s = matAct (Q s) (q (χ s) s))
    (hL_obj : ∀ᶠ s in nhds t,
      vecGrad3 (fun y ↦ v_star y s) (χ_star s) =
        (Matrix.of fun i j ↦ deriv (fun u ↦ Q u i j) s) * (Q s)ᵀ +
          Q s * vecGrad3 (fun y ↦ v y s) (χ s) * (Q s)ᵀ) :
    truesdellRate2 v_star q_star (χ_star t) t = matAct (Q t) (truesdellRate2 v q (χ t) t) := by
  have hQ_orth_ev : ∀ᶠ s in nhds t, ∀ᶠ u in nhds s, Q u * (Q u)ᵀ = 1 :=
    (eventually_eventually_nhds).2 hQ_orth
  have hq_comp_diff : ∀ᶠ s in nhds t, DifferentiableAt ℝ (fun u ↦ q (χ u) u) s := by
    have h1 := (eventually_eventually_nhds).2 hq_diff
    have h2 := (eventually_eventually_nhds).2 hχ_diff
    filter_upwards [h1, h2] with s hqs hχs
    let G : Vec3 × ℝ → Vec3 := fun p ↦ q p.1 p.2
    have hG : DifferentiableAt ℝ G (χ s, s) := hqs.self_of_nhds
    have hγ : DifferentiableAt ℝ (fun u : ℝ ↦ (χ u, u)) s :=
      hχs.self_of_nhds.prodMk differentiableAt_id
    have hcomp : HasFDerivAt (G ∘ fun u : ℝ ↦ (χ u, u))
        ((fderiv ℝ G (χ s, s)).comp (fderiv ℝ (fun u : ℝ ↦ (χ u, u)) s)) s :=
      HasFDerivAt.comp (f := fun u : ℝ ↦ (χ u, u)) s hG.hasFDerivAt hγ.hasFDerivAt
    exact hcomp.differentiableAt
  have hq_obj_ev : ∀ᶠ s in nhds t, ∀ᶠ u in nhds s, q_star (χ_star u) u = matAct (Q u) (q (χ u) u) :=
    (eventually_eventually_nhds).2 hq_obj
  have hq1_obj_ev : ∀ᶠ s in nhds t,
      truesdellRate v_star q_star (χ_star s) s = matAct (Q s) (truesdellRate v q (χ s) s) := by
    filter_upwards [hQ_diff, hQ_orth_ev, hχ_diff, hχ_star_diff, hχ_v, hχ_star_v,
      hq_diff, hq_star_diff, hq_comp_diff, hq_obj_ev, hL_obj] with
      s hQs hQos hχs hχss hvs hvss hqds hqdss hqcs hqobjs hLs
    have hq_dot_s :
        materialTimeDeriv v_star q_star (χ_star s) s =
          matAct (Matrix.of fun i j ↦ deriv (fun u ↦ Q u i j) s) (q (χ s) s) +
            matAct (Q s) (materialTimeDeriv v q (χ s) s) := by
      have hm1 : deriv (fun u ↦ q (χ u) u) s = materialTimeDeriv v q (χ s) s :=
        materialTimeDeriv_comp_motion (χ := fun _ ↦ χ) (X := 0) hqds hχs hvs
      have hm2 : deriv (fun u ↦ q_star (χ_star u) u) s =
          materialTimeDeriv v_star q_star (χ_star s) s :=
        materialTimeDeriv_comp_motion (χ := fun _ ↦ χ_star) (X := 0) hqdss hχss hvss
      rw [← hm2, Filter.EventuallyEq.deriv_eq hqobjs, deriv_matAct_vec3 hQs hqcs, hm1]
    exact truesdellRate_objective hQs hQos hqobjs.self_of_nhds hq_dot_s hLs
  have hq1_comp_diff : DifferentiableAt ℝ (fun u ↦ truesdellRate v q (χ u) u) t := by
    let G1 : Vec3 × ℝ → Vec3 := fun p ↦ truesdellRate v q p.1 p.2
    have hG1 : DifferentiableAt ℝ G1 (χ t, t) := hq1_diff
    have hγ : DifferentiableAt ℝ (fun u : ℝ ↦ (χ u, u)) t :=
      hχ_diff.self_of_nhds.prodMk differentiableAt_id
    have hcomp : HasFDerivAt (G1 ∘ fun u : ℝ ↦ (χ u, u))
        ((fderiv ℝ G1 (χ t, t)).comp (fderiv ℝ (fun u : ℝ ↦ (χ u, u)) t)) t :=
      HasFDerivAt.comp (f := fun u : ℝ ↦ (χ u, u)) t hG1.hasFDerivAt hγ.hasFDerivAt
    exact hcomp.differentiableAt
  have hq1_dot_t :
      materialTimeDeriv v_star (truesdellRate v_star q_star) (χ_star t) t =
        matAct (Matrix.of fun i j ↦ deriv (fun u ↦ Q u i j) t) (truesdellRate v q (χ t) t) +
          matAct (Q t) (materialTimeDeriv v (truesdellRate v q) (χ t) t) := by
    have hm1 : deriv (fun u ↦ truesdellRate v q (χ u) u) t =
        materialTimeDeriv v (truesdellRate v q) (χ t) t :=
      materialTimeDeriv_comp_motion (χ := fun _ ↦ χ) (X := 0) hq1_diff hχ_diff.self_of_nhds
        hχ_v.self_of_nhds
    have hm2 : deriv (fun u ↦ truesdellRate v_star q_star (χ_star u) u) t =
        materialTimeDeriv v_star (truesdellRate v_star q_star) (χ_star t) t :=
      materialTimeDeriv_comp_motion (χ := fun _ ↦ χ_star) (X := 0) hq1_star_diff
        hχ_star_diff.self_of_nhds hχ_star_v.self_of_nhds
    rw [← hm2, Filter.EventuallyEq.deriv_eq hq1_obj_ev,
      deriv_matAct_vec3 hQ_diff.self_of_nhds hq1_comp_diff, hm1]
  exact truesdellRate_objective hQ_diff.self_of_nhds hQ_orth hq1_obj_ev.self_of_nhds
    hq1_dot_t hL_obj.self_of_nhds

/-- **Euclidean frame-indifference (objectivity) of the Cotter--Rivlin vector rate**
(`main.tex:1452`): under a time-dependent orthogonal observer transformation $\mathbf{x}^* =
\mathbf{c}(t) + \mathbf{Q}(t) \mathbf{x}$ with $\mathbf{Q}(t) \mathbf{Q}(t)^T = \mathbf{1}$,
where $\mathbf{g}^* = \mathbf{Q}\mathbf{g}$, $\dot{\mathbf{g}}^* = \dot{\mathbf{Q}}\mathbf{g} +
\mathbf{Q}\dot{\mathbf{g}}$, and $\mathbf{L}^* = \dot{\mathbf{Q}}\mathbf{Q}^T + \mathbf{Q}
\mathbf{L}\mathbf{Q}^T$, the Cotter--Rivlin rate transforms objectively as
$(\mathbf{g}^*)^{\triangle} = \mathbf{Q} \mathbf{g}^{\triangle}$. -/
theorem cotterRivlinRate_objective
    {Q : ℝ → Mat3} {v v_star g g_star : Vec3 → ℝ → Vec3} {x x_star : Vec3} {t : ℝ}
    (hQ_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun s ↦ Q s i j) t)
    (hQ_orth : ∀ᶠ s in nhds t, Q s * (Q s)ᵀ = 1)
    (hg_obj : g_star x_star t = matAct (Q t) (g x t))
    (hg_dot_obj :
      materialTimeDeriv v_star g_star x_star t =
        matAct (Matrix.of fun i j ↦ deriv (fun s ↦ Q s i j) t) (g x t) +
          matAct (Q t) (materialTimeDeriv v g x t))
    (hL_obj :
      vecGrad3 (fun y ↦ v_star y t) x_star =
        (Matrix.of fun i j ↦ deriv (fun s ↦ Q s i j) t) * (Q t)ᵀ +
          Q t * vecGrad3 (fun y ↦ v y t) x * (Q t)ᵀ) :
    cotterRivlinRate v_star g_star x_star t = matAct (Q t) (cotterRivlinRate v g x t) := by
  let Qdot : Mat3 := Matrix.of fun i j ↦ deriv (fun s ↦ Q s i j) t
  let L : Mat3 := vecGrad3 (fun y ↦ v y t) x
  have hleft : (Q t)ᵀ * Q t = 1 := orthog_transpose_mul_self hQ_orth.self_of_nhds
  rcases deriv_orthog_mul_transpose_skew hQ_diff hQ_orth with ⟨hΩ_skew, _⟩
  have hLT :
      (vecGrad3 (fun y ↦ v_star y t) x_star)ᵀ =
        -(Qdot * (Q t)ᵀ) + Q t * Lᵀ * (Q t)ᵀ := by
    rw [hL_obj, Matrix.transpose_add, hΩ_skew, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, mul_assoc]
  rw [cotterRivlinRate_def, cotterRivlinRate_def, hg_dot_obj, hLT, hg_obj]
  have hLTg :
      matAct (-(Qdot * (Q t)ᵀ) + Q t * Lᵀ * (Q t)ᵀ) (matAct (Q t) (g x t)) =
        -matAct Qdot (g x t) + matAct (Q t) (matAct Lᵀ (g x t)) := by
    rw [matAct_add_left, ← matAct_mul, ← matAct_mul]
    have hm1 : -(Qdot * (Q t)ᵀ) * Q t = -Qdot := by
      rw [Matrix.neg_mul, mul_assoc, hleft, mul_one]
    have hm2 : Q t * Lᵀ * (Q t)ᵀ * Q t = Q t * Lᵀ := by
      calc Q t * Lᵀ * (Q t)ᵀ * Q t = Q t * Lᵀ * ((Q t)ᵀ * Q t) := by simp only [mul_assoc]
        _ = Q t * Lᵀ := by rw [hleft, mul_one]
    rw [hm1, hm2, matAct_mul]
    ext i; simp
  dsimp only [Qdot, L] at hLTg
  rw [hLTg, matAct_add_right]
  abel

/-- **Non-degenerate witness** for `burgers_material_iff_spatial`,
`IsSpatialAnisotropicBurgersConductor`, and `IsAnisotropicBurgersConductor` using a non-identity
anisotropic deformation gradient $\mathbf{F} = \mathrm{diag}(1, 2, 1)$ ($\det \mathbf{F} = 2 > 0$)
and nonzero heat flux and temperature gradient. -/
theorem nonvacuity_spatial_burgers :
    let F : Mat3 := Matrix.diagonal ![1, 2, 1]
    let μ : Mat3 := Matrix.diagonal ![2, 3, 4]
    let ν : Mat3 := Matrix.diagonal ![1, 1, 1]
    let lam : ℝ := 1
    let τ : ℝ := 2
    let q : Vec3 := EuclideanSpace.single 0 1
    let q_truesdell : Vec3 := EuclideanSpace.single 1 1
    let gradθ : Vec3 := EuclideanSpace.single 0 1
    let gradθ_cotterRivlin : Vec3 := EuclideanSpace.single 1 1
    let q_truesdell2 : Vec3 :=
      -matAct (spatialViscosityTensor F μ) gradθ -
        τ • matAct (spatialViscosityTensor F ν) gradθ_cotterRivlin -
        τ • q_truesdell - q
    0 < F.det ∧ q ≠ 0 ∧ gradθ ≠ 0 ∧
      IsSpatialAnisotropicBurgersConductor lam τ
        (spatialViscosityTensor F μ) (spatialViscosityTensor F ν)
        q q_truesdell q_truesdell2 gradθ gradθ_cotterRivlin ∧
      IsAnisotropicBurgersConductor lam τ μ ν
        (piolaPullback F q) (piolaPullback F q_truesdell) (piolaPullback F q_truesdell2)
        (matAct Fᵀ gradθ) (matAct Fᵀ gradθ_cotterRivlin) := by
  intro F μ ν lam τ q q_truesdell gradθ gradθ_cotterRivlin q_truesdell2
  have hFdet : 0 < F.det := by
    dsimp only [F]
    rw [Matrix.det_diagonal]
    norm_num [Fin.prod_univ_three]
  have hq0 : q ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : Vec3 ↦ v 0) h0
    simp [q] at h1
  have hspat : IsSpatialAnisotropicBurgersConductor lam τ
      (spatialViscosityTensor F μ) (spatialViscosityTensor F ν)
      q q_truesdell q_truesdell2 gradθ gradθ_cotterRivlin := by
    rw [isSpatialAnisotropicBurgersConductor_iff]
    dsimp only [q_truesdell2, lam]
    rw [one_smul]
    abel
  have hmat := (burgers_material_iff_spatial hFdet q q_truesdell q_truesdell2
    gradθ gradθ_cotterRivlin).mpr hspat
  exact ⟨hFdet, hq0, hq0, hspat, hmat⟩

end Papers.arxiv_2312_09892
