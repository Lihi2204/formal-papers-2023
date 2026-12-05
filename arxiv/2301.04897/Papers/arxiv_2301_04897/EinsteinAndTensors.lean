module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Faizuddin Ahmed, Biswa
   Ranjan Datta, "Geometrical Properties of a Point-like Global Monopole Spacetime",
   arXiv:2301.04897 (v1), https://arxiv.org/abs/2301.04897v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04897.Spacetime
public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature
public import PaperLib.Geometry.PseudoRiemannian.Pseudosymmetry
public import PaperLib.Geometry.PseudoRiemannian.RecurrentCurvature

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Point-Like Global Monopole Spacetime: Einstein Conditions, Curvature Tensors, and Errata

Splitting bilinear forms `pgmBilin0` and `pgmBilin1`, covariant derivatives of `Ric`, `Rm`, `C`,
`W`, `K`, and `P`, algebraic Kulkarni–Nomizu formulas and coordinate components, generalized
Einstein properties (`Ein(2)`, `2`-quasi-Einstein, orthogonal GQE, Roter type), Mantica–Molinari
compatibility, Chaki pseudosymmetry, Tamássy–Binh weak symmetry, Venzi `R`-space, recurrent
curvature `2`-forms, semisymmetry, and formal refutations with sharp repairs for compiled errata
in `arXiv:2301.04897v1` under the Section 2 `I_R` convention (`main.tex` ll. 120, 128).
-/

public section

namespace Papers.arxiv_2301_04897

open Bundle CovariantDerivative LinearMap LinearMap.BilinForm Manifold Set TauCeti.Manifold
open LinearMap (BilinForm)
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

/-! ### 1. Splitting Bilinear Forms and First-Order Covariant Derivatives -/

private lemma mvfderiv_pgmR_apply (x : pgmOpen) (d : TangentSpace 𝓘(ℝ, PgmModel) x) :
    mvfderiv 𝓘(ℝ, PgmModel) pgmR x d = pgmCoordForm 1 x d := by
  conv_lhs => rw [eq_sum_pgmCoordForm_smul x d]
  simp only [map_sum, map_smul, mvfderiv_pgmR, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma mvfderiv_pgmTheta_apply (x : pgmOpen) (d : TangentSpace 𝓘(ℝ, PgmModel) x) :
    mvfderiv 𝓘(ℝ, PgmModel) pgmTheta x d = pgmCoordForm 2 x d := by
  conv_lhs => rw [eq_sum_pgmCoordForm_smul x d]
  simp only [map_sum, map_smul, mvfderiv_pgmTheta, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma mvfderiv_pgmR_fun {f : ℝ → ℝ} {f' : ℝ} (x : pgmOpen)
    (hf : HasDerivAt f f' (pgmR x)) (d : TangentSpace 𝓘(ℝ, PgmModel) x) :
    mvfderiv 𝓘(ℝ, PgmModel) (fun y ↦ f (pgmR y)) x d = pgmCoordForm 1 x d * f' := by
  rw [mvfderiv_apply_eq_mfderiv_apply, show (fun y ↦ f (pgmR y)) = f ∘ pgmR from rfl,
    mfderiv_comp x hf.differentiableAt.mdifferentiableAt
      ((contMDiff_pgmR x).mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    ← mvfderiv_apply_eq_mfderiv_apply (f := f), mvfderiv_eq_fderiv, hf.hasFDerivAt.fderiv]
  have hmv : mfderiv 𝓘(ℝ, PgmModel) 𝓘(ℝ) pgmR x d =
      (NormedSpace.fromTangentSpace (pgmR x)).symm (mvfderiv 𝓘(ℝ, PgmModel) pgmR x d) := by
    apply (NormedSpace.fromTangentSpace (pgmR x)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, ← mvfderiv_apply_eq_mfderiv_apply]; rfl
  rw [hmv, ← mvfderiv_pgmR_apply]; rfl

private lemma mvfderiv_pgmTheta_fun {f : ℝ → ℝ} {f' : ℝ} (x : pgmOpen)
    (hf : HasDerivAt f f' (pgmTheta x)) (d : TangentSpace 𝓘(ℝ, PgmModel) x) :
    mvfderiv 𝓘(ℝ, PgmModel) (fun y ↦ f (pgmTheta y)) x d = pgmCoordForm 2 x d * f' := by
  rw [mvfderiv_apply_eq_mfderiv_apply, show (fun y ↦ f (pgmTheta y)) = f ∘ pgmTheta from rfl,
    mfderiv_comp x hf.differentiableAt.mdifferentiableAt
      ((contMDiff_pgmTheta x).mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    ← mvfderiv_apply_eq_mfderiv_apply (f := f), mvfderiv_eq_fderiv, hf.hasFDerivAt.fderiv]
  have hmv : mfderiv 𝓘(ℝ, PgmModel) 𝓘(ℝ) pgmTheta x d =
      (NormedSpace.fromTangentSpace (pgmTheta x)).symm
        (mvfderiv 𝓘(ℝ, PgmModel) pgmTheta x d) := by
    apply (NormedSpace.fromTangentSpace (pgmTheta x)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, ← mvfderiv_apply_eq_mfderiv_apply]; rfl
  rw [hmv, ← mvfderiv_pgmTheta_apply]; rfl

private lemma mdifferentiableAt_pgmLam (α : ℝ) (x : pgmOpen) :
    MDifferentiableAt 𝓘(ℝ, PgmModel) 𝓘(ℝ) (fun y : pgmOpen ↦ (1 - α ^ 2) / pgmR y ^ 2) x :=
  mdifferentiableAt_const.div ((contMDiff_pgmR.pow 2 x).mdifferentiableAt (by simp))
    (pow_ne_zero 2 (pgmR_ne_zero x))

private lemma mvfderiv_pgmLam (α : ℝ) (x : pgmOpen) (d : TangentSpace 𝓘(ℝ, PgmModel) x) :
    mvfderiv 𝓘(ℝ, PgmModel) (fun y : pgmOpen ↦ (1 - α ^ 2) / pgmR y ^ 2) x d =
      -(2 / pgmR x) * pgmCoordForm 1 x d * ((1 - α ^ 2) / pgmR x ^ 2) := by
  have hfun : (fun y : pgmOpen ↦ (1 - α ^ 2) / pgmR y ^ 2) =
      fun y ↦ (1 - α ^ 2) * (fun z : ℝ ↦ z ^ 2)⁻¹ (pgmR y) :=
    funext fun y ↦ div_eq_mul_inv _ _
  have hd := ((hasDerivAt_pow 2 (pgmR x)).inv (pow_ne_zero 2 (pgmR_ne_zero x))).const_mul
    (1 - α ^ 2)
  rw [hfun, mvfderiv_pgmR_fun x hd d]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [pgmR_ne_zero x]

/-- Radial-temporal part `g₀(u, v) = g(pgmProj0 u, pgmProj0 v)` of `pgmMetric`. -/
def pgmBilin0 (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    BilinForm ℝ (TangentSpace 𝓘(ℝ, PgmModel) x) :=
  (pgmMetric α hα x).toBilinForm.compl₁₂ (pgmProj0 x) (pgmProj0 x)

theorem pgmBilin0_def (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    pgmBilin0 α hα x = (pgmMetric α hα x).toBilinForm.compl₁₂ (pgmProj0 x) (pgmProj0 x) := by rfl

@[simp, grind =] theorem pgmBilin0_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmBilin0 α hα x u v = pgmMetric α hα x (pgmProj0 x u) (pgmProj0 x v) := by rfl

theorem pgmBilin0_eq_coord (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmBilin0 α hα x u v = -(pgmCoordForm 0 x u * pgmCoordForm 0 x v) +
      (1 / α ^ 2) * (pgmCoordForm 1 x u * pgmCoordForm 1 x v) := by
  simp [pgmProj0_apply]; ring

theorem pgmBilin0_isSymm (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) : (pgmBilin0 α hα x).IsSymm :=
  ⟨fun u v ↦ by rw [pgmBilin0_eq_coord, pgmBilin0_eq_coord]; ring⟩

/-- Spherical part `g₁(u, v) = g(pgmProj1 u, pgmProj1 v)` of `pgmMetric`. -/
def pgmBilin1 (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    BilinForm ℝ (TangentSpace 𝓘(ℝ, PgmModel) x) :=
  (pgmMetric α hα x).toBilinForm.compl₁₂ (pgmProj1 x) (pgmProj1 x)

theorem pgmBilin1_def (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    pgmBilin1 α hα x = (pgmMetric α hα x).toBilinForm.compl₁₂ (pgmProj1 x) (pgmProj1 x) := by rfl

@[simp, grind =] theorem pgmBilin1_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmBilin1 α hα x u v = pgmMetric α hα x (pgmProj1 x u) (pgmProj1 x v) := by rfl

theorem pgmBilin1_eq_coord (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmBilin1 α hα x u v = pgmR x ^ 2 * (pgmCoordForm 2 x u * pgmCoordForm 2 x v) +
      (pgmR x ^ 2 * Real.sin (pgmTheta x) ^ 2) * (pgmCoordForm 3 x u * pgmCoordForm 3 x v) := by
  simp [pgmProj1_apply]; ring

theorem pgmBilin1_isSymm (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) : (pgmBilin1 α hα x).IsSymm :=
  ⟨fun u v ↦ by rw [pgmBilin1_eq_coord, pgmBilin1_eq_coord]; ring⟩

/-- Orthogonal splitting `g = g₀ + g₁` on `pgmOpen`. -/
theorem pgmBilin0_add_pgmBilin1 (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    pgmBilin0 α hα x + pgmBilin1 α hα x = (pgmMetric α hα x).toBilinForm := by
  ext u v; rw [LinearMap.add_apply, LinearMap.add_apply, pgmBilin0_eq_coord, pgmBilin1_eq_coord,
    ContinuousLinearMap.toBilinForm_apply, pgmMetric_apply]; ring

/-- Continuous bilinear form version of `pgmBilin1` for covariant tensor differentiation. -/
def pgmBilin1CLM (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    TangentSpace 𝓘(ℝ, PgmModel) x →L[ℝ] TangentSpace 𝓘(ℝ, PgmModel) x →L[ℝ] ℝ :=
  (pgmBilin1 α hα x).toContinuousBilinearMap

theorem pgmBilin1CLM_def (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    pgmBilin1CLM α hα x = (pgmBilin1 α hα x).toContinuousBilinearMap := by rfl

@[simp, grind =] theorem pgmBilin1CLM_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (u v : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmBilin1CLM α hα x u v = pgmBilin1 α hα x u v := by rfl

theorem mdifferentiableAt_pgmCoordForm_apply (i : Fin 4)
    {σ : Π y : pgmOpen, TangentSpace 𝓘(ℝ, PgmModel) y} {x : pgmOpen}
    (hσ : MDiffAt (T% σ) x) : MDiffAt (fun y ↦ pgmCoordForm i y (σ y)) x := by
  let g := pgmMetric 1 one_ne_zero
  have hvec := (contMDiff_pgmCoordVec i x).mdifferentiableAt (by simp)
  have hg := g.mdifferentiableAt_apply hvec hσ
  have h1 := ((contMDiff_pgmR.pow 2) x).mdifferentiableAt (by simp)
  have h2 := (((Real.contDiff_sin.contMDiff.comp contMDiff_pgmTheta).pow 2) x).mdifferentiableAt
    (by simp)
  fin_cases i
  · have hfn : (fun y ↦ pgmCoordForm 0 y (σ y)) = fun y ↦ -(g y (pgmCoordVec 0 y) (σ y)) :=
      funext fun y ↦ by simp [g]
    exact hfn ▸ hg.neg
  · have hfn : (fun y ↦ pgmCoordForm 1 y (σ y)) = fun y ↦ g y (pgmCoordVec 1 y) (σ y) :=
      funext fun y ↦ by simp [g]
    exact hfn ▸ hg
  · have hfn : (fun y ↦ pgmCoordForm 2 y (σ y)) =
        fun y ↦ g y (pgmCoordVec 2 y) (σ y) / pgmR y ^ 2 :=
      funext fun y ↦ by simp [g, mul_div_cancel_left₀ _ (pow_ne_zero 2 (pgmR_ne_zero y))]
    exact hfn ▸ hg.div h1 (pow_ne_zero 2 (pgmR_ne_zero x))
  · have hfn : (fun y ↦ pgmCoordForm 3 y (σ y)) =
        fun y ↦ g y (pgmCoordVec 3 y) (σ y) / (pgmR y ^ 2 * Real.sin (pgmTheta y) ^ 2) :=
      funext fun y ↦ by
        have hne := mul_ne_zero (pow_ne_zero 2 (pgmR_ne_zero y))
          (pow_ne_zero 2 (sin_pgmTheta_ne_zero y))
        simp [g, mul_div_cancel_left₀ _ hne]
    exact hfn ▸ hg.div (h1.mul h2)
      (mul_ne_zero (pow_ne_zero 2 (pgmR_ne_zero x)) (pow_ne_zero 2 (sin_pgmTheta_ne_zero x)))

theorem mdifferentiableAt_pgmBilin1_apply (α : ℝ) (hα : α ≠ 0)
    {σ τ : Π y : pgmOpen, TangentSpace 𝓘(ℝ, PgmModel) y} {x : pgmOpen}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ pgmBilin1 α hα y (σ y) (τ y)) x := by
  have hfn : (fun y ↦ pgmBilin1 α hα y (σ y) (τ y)) =
      fun y ↦ pgmR y ^ 2 * (pgmCoordForm 2 y (σ y) * pgmCoordForm 2 y (τ y)) +
        (pgmR y ^ 2 * Real.sin (pgmTheta y) ^ 2) *
          (pgmCoordForm 3 y (σ y) * pgmCoordForm 3 y (τ y)) :=
    funext fun y ↦ pgmBilin1_eq_coord α hα y _ _
  have h1 := ((contMDiff_pgmR.pow 2) x).mdifferentiableAt (by simp)
  have h2 := (((Real.contDiff_sin.contMDiff.comp contMDiff_pgmTheta).pow 2) x).mdifferentiableAt
    (by simp)
  exact hfn ▸ (h1.mul ((mdifferentiableAt_pgmCoordForm_apply 2 hσ).mul
    (mdifferentiableAt_pgmCoordForm_apply 2 hτ))).add
    ((h1.mul h2).mul ((mdifferentiableAt_pgmCoordForm_apply 3 hσ).mul
      (mdifferentiableAt_pgmCoordForm_apply 3 hτ)))

private lemma derivBilinearTensor_pgmBilin1CLM_coord (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (i j k : Fin 4) :
    (pgmMetric α hα).leviCivitaConnection.derivBilinearTensor (pgmBilin1CLM α hα) x
        (pgmCoordVec i x) (pgmCoordVec j x) (pgmCoordVec k x) =
      -(pgmCoordForm 1 x (pgmCoordVec i x) *
          pgmBilin1 α hα x (pgmCoordVec k x) (pgmCoordVec j x) +
        pgmCoordForm 1 x (pgmCoordVec j x) *
          pgmBilin1 α hα x (pgmCoordVec i x) (pgmCoordVec k x)) / pgmR x := by
  let cov := (pgmMetric α hα).leviCivitaConnection
  rw [cov.derivBilinearTensor_apply (b := pgmBilin1CLM α hα)
    (fun _ _ h₁ h₂ ↦ by simpa [pgmBilin1CLM_apply] using
      mdifferentiableAt_pgmBilin1_apply α hα h₁ h₂)
    ((contMDiff_pgmCoordVec i x).mdifferentiableAt (by simp))
    ((contMDiff_pgmCoordVec j x).mdifferentiableAt (by simp)) (pgmCoordVec k x)]
  simp only [pgmBilin1CLM_apply, cov, leviCivitaConnection_pgmCoordVec, map_sum, map_smul,
    _root_.sum_apply, _root_.smul_apply, smul_eq_mul, pgmChristoffel_def]
  have hr2 : mvfderiv 𝓘(ℝ, PgmModel) (fun z : pgmOpen ↦ pgmR z ^ 2) x (pgmCoordVec k x) =
      if k = 1 then 2 * pgmR x else 0 := by
    rw [mvfderiv_pgmR_fun x (hasDerivAt_pow 2 (pgmR x)), pgmCoordForm_pgmCoordVec]
    fin_cases k <;> simp
  have hs2 : mvfderiv 𝓘(ℝ, PgmModel)
      (fun z : pgmOpen ↦ pgmR z ^ 2 * Real.sin (pgmTheta z) ^ 2) x (pgmCoordVec k x) =
      if k = 1 then 2 * pgmR x * Real.sin (pgmTheta x) ^ 2
      else if k = 2 then 2 * pgmR x ^ 2 * Real.sin (pgmTheta x) * Real.cos (pgmTheta x) else 0 := by
    have h1 : MDiffAt (fun z : pgmOpen ↦ pgmR z ^ 2) x :=
      ((contMDiff_pgmR.pow 2) x).mdifferentiableAt (by simp)
    have h2 : MDiffAt (fun z : pgmOpen ↦ Real.sin (pgmTheta z) ^ 2) x :=
      (((Real.contDiff_sin.contMDiff.comp contMDiff_pgmTheta).pow 2) x).mdifferentiableAt
        (by simp)
    have hsin : mvfderiv 𝓘(ℝ, PgmModel) (fun z : pgmOpen ↦ Real.sin (pgmTheta z) ^ 2) x
        (pgmCoordVec k x) = if k = 2 then 2 * Real.sin (pgmTheta x) * Real.cos (pgmTheta x)
        else 0 := by
      have hd : HasDerivAt (fun θ ↦ Real.sin θ ^ 2)
          (2 * Real.sin (pgmTheta x) * Real.cos (pgmTheta x)) (pgmTheta x) := by
        convert (Real.hasDerivAt_sin (pgmTheta x)).pow 2 using 1; ring
      rw [mvfderiv_pgmTheta_fun x hd, pgmCoordForm_pgmCoordVec]
      fin_cases k <;> simp
    rw [show (fun z : pgmOpen ↦ pgmR z ^ 2 * Real.sin (pgmTheta z) ^ 2) =
        (fun z ↦ pgmR z ^ 2) * (fun z ↦ Real.sin (pgmTheta z) ^ 2) from rfl,
      mvfderiv_mul h1 h2, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, hr2, hsin,
      smul_eq_mul, smul_eq_mul]
    fin_cases k <;> simp <;> ring
  have hdg1 : mvfderiv 𝓘(ℝ, PgmModel)
      (fun y ↦ pgmBilin1 α hα y (pgmCoordVec i y) (pgmCoordVec j y)) x (pgmCoordVec k x) =
      if i = 2 ∧ j = 2 then (if k = 1 then 2 * pgmR x else 0)
      else if i = 3 ∧ j = 3 then
        (if k = 1 then 2 * pgmR x * Real.sin (pgmTheta x) ^ 2
         else if k = 2 then 2 * pgmR x ^ 2 * Real.sin (pgmTheta x) * Real.cos (pgmTheta x)
         else 0)
      else 0 := by
    have hfn : (fun y ↦ pgmBilin1 α hα y (pgmCoordVec i y) (pgmCoordVec j y)) =
        fun y ↦ if i = 2 ∧ j = 2 then pgmR y ^ 2
          else if i = 3 ∧ j = 3 then pgmR y ^ 2 * Real.sin (pgmTheta y) ^ 2 else 0 := by
      funext y; fin_cases i <;> fin_cases j <;> simp
    rw [hfn]; fin_cases i <;> fin_cases j <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      simp only [Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, mvfderiv_const,
        _root_.zero_apply, hr2, hs2]
  rw [hdg1, Fin.sum_univ_four, Fin.sum_univ_four]
  have hr := pgmR_ne_zero x; have hs := sin_pgmTheta_ne_zero x
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    simp only [Fin.reduceEq, and_self, and_false, false_and, or_self, or_false, false_or,
      ↓reduceIte, pgmBilin1_eq_coord, pgmCoordForm_pgmCoordVec, pgmCot_def] <;>
    (field_simp [hr, hs]; ring)

theorem derivBilinearTensor_pgmBilin1CLM_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (u v d : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).leviCivitaConnection.derivBilinearTensor (pgmBilin1CLM α hα) x u v d =
      -(pgmCoordForm 1 x u * pgmBilin1 α hα x d v +
        pgmCoordForm 1 x v * pgmBilin1 α hα x u d) / pgmR x := by
  have hcoord := derivBilinearTensor_pgmBilin1CLM_coord α hα x
  have h1 (a : TangentSpace 𝓘(ℝ, PgmModel) x) :
      ∑ i : Fin 4, pgmCoordForm i x a * pgmCoordForm 1 x (pgmCoordVec i x) =
        pgmCoordForm 1 x a := by
    conv_rhs => rw [eq_sum_pgmCoordForm_smul x a]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hB (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
      ∑ i : Fin 4, ∑ j : Fin 4, pgmCoordForm i x a * pgmCoordForm j x b *
          pgmBilin1 α hα x (pgmCoordVec i x) (pgmCoordVec j x) =
        pgmBilin1 α hα x a b := by
    conv_rhs => rw [eq_sum_pgmCoordForm_smul x a, eq_sum_pgmCoordForm_smul x b]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  conv_lhs =>
    rw [eq_sum_pgmCoordForm_smul x u, eq_sum_pgmCoordForm_smul x v, eq_sum_pgmCoordForm_smul x d]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  simp_rw [hcoord]
  simp only [neg_div, add_div, mul_neg, mul_add, Finset.mul_sum, Finset.sum_neg_distrib,
    Finset.sum_add_distrib]
  have hs₁ : (∑ x_1 : Fin 4, ∑ x_2 : Fin 4, ∑ x_3 : Fin 4,
      pgmCoordForm x_1 x d * (pgmCoordForm x_2 x v * (pgmCoordForm x_3 x u *
        (pgmCoordForm 1 x (pgmCoordVec x_3 x) *
          pgmBilin1 α hα x (pgmCoordVec x_1 x) (pgmCoordVec x_2 x) / pgmR x)))) =
      pgmCoordForm 1 x u * pgmBilin1 α hα x d v / pgmR x := by
    calc (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, pgmCoordForm i x d * (pgmCoordForm j x v *
            (pgmCoordForm k x u * (pgmCoordForm 1 x (pgmCoordVec k x) *
              pgmBilin1 α hα x (pgmCoordVec i x) (pgmCoordVec j x) / pgmR x))))
        = ∑ i : Fin 4, ∑ j : Fin 4, (∑ k : Fin 4, pgmCoordForm k x u *
            pgmCoordForm 1 x (pgmCoordVec k x)) * (pgmCoordForm i x d * pgmCoordForm j x v *
              pgmBilin1 α hα x (pgmCoordVec i x) (pgmCoordVec j x)) / pgmR x := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      _ = pgmCoordForm 1 x u * (∑ i : Fin 4, ∑ j : Fin 4, pgmCoordForm i x d *
            pgmCoordForm j x v * pgmBilin1 α hα x (pgmCoordVec i x) (pgmCoordVec j x)) /
            pgmR x := by
          simp_rw [h1 u, ← Finset.sum_div, ← Finset.mul_sum]
      _ = _ := by rw [hB d v]
  have hs₂ : (∑ x_1 : Fin 4, ∑ x_2 : Fin 4, ∑ x_3 : Fin 4,
      pgmCoordForm x_1 x d * (pgmCoordForm x_2 x v * (pgmCoordForm x_3 x u *
        (pgmCoordForm 1 x (pgmCoordVec x_2 x) *
          pgmBilin1 α hα x (pgmCoordVec x_3 x) (pgmCoordVec x_1 x) / pgmR x)))) =
      pgmCoordForm 1 x v * pgmBilin1 α hα x u d / pgmR x := by
    rw [Finset.sum_comm]
    calc (∑ j : Fin 4, ∑ i : Fin 4, ∑ k : Fin 4, pgmCoordForm i x d * (pgmCoordForm j x v *
            (pgmCoordForm k x u * (pgmCoordForm 1 x (pgmCoordVec j x) *
              pgmBilin1 α hα x (pgmCoordVec k x) (pgmCoordVec i x) / pgmR x))))
        = ∑ j : Fin 4, (pgmCoordForm j x v * pgmCoordForm 1 x (pgmCoordVec j x)) *
            (∑ k : Fin 4, ∑ i : Fin 4, pgmCoordForm k x u * pgmCoordForm i x d *
              pgmBilin1 α hα x (pgmCoordVec k x) (pgmCoordVec i x)) / pgmR x := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]; simp_rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = (∑ j : Fin 4, pgmCoordForm j x v * pgmCoordForm 1 x (pgmCoordVec j x)) *
            (∑ k : Fin 4, ∑ i : Fin 4, pgmCoordForm k x u * pgmCoordForm i x d *
              pgmBilin1 α hα x (pgmCoordVec k x) (pgmCoordVec i x)) / pgmR x := by
          rw [← Finset.sum_div, ← Finset.sum_mul]
      _ = _ := by rw [h1 v, hB u d]
  rw [hs₁, hs₂]

theorem ricciTensor_pgmMetric_eq (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα).leviCivitaConnection.ricciTensor x =
      ((1 - α ^ 2) / pgmR x ^ 2) • pgmBilin1 α hα x := by
  ext u v; rw [ricciTensor_pgmMetric_apply]; simp [pgmBilin1_apply]

theorem derivRicciTensor_pgmMetric_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (u v d : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).leviCivitaConnection.derivRicciTensor x u v d =
      -2 / pgmR x * pgmCoordForm 1 x d *
          (pgmMetric α hα).leviCivitaConnection.ricciTensor x u v -
        (pgmCoordForm 1 x u * (pgmMetric α hα).leviCivitaConnection.ricciTensor x d v +
          pgmCoordForm 1 x v * (pgmMetric α hα).leviCivitaConnection.ricciTensor x u d) /
          pgmR x := by
  let cov := (pgmMetric α hα).leviCivitaConnection
  let σ : Π y : pgmOpen, TangentSpace 𝓘(ℝ, PgmModel) y := FiberBundle.extend PgmModel u
  let τ : Π y : pgmOpen, TangentSpace 𝓘(ℝ, PgmModel) y := FiberBundle.extend PgmModel v
  have hσ : MDiffAt (T% σ) x := FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, PgmModel) PgmModel u
  have hτ : MDiffAt (T% τ) x := FiberBundle.mdifferentiableAt_extend 𝓘(ℝ, PgmModel) PgmModel v
  have hB : MDifferentiableAt 𝓘(ℝ, PgmModel) 𝓘(ℝ)
      (fun y ↦ pgmBilin1 α hα y (σ y) (τ y)) x :=
    mdifferentiableAt_pgmBilin1_apply α hα hσ hτ
  have hfun : (fun y ↦ cov.ricciTensor y (σ y) (τ y)) =
      (fun y ↦ (1 - α ^ 2) / pgmR y ^ 2) * fun y ↦ pgmBilin1 α hα y (σ y) (τ y) :=
    funext fun y ↦ by rw [show cov.ricciTensor y = _ from ricciTensor_pgmMetric_eq α hα y]; rfl
  have hd := cov.derivRicciTensor_apply hσ hτ d
  have hdb := cov.derivBilinearTensor_apply (b := pgmBilin1CLM α hα)
    (fun _ _ h₁ h₂ ↦ by simpa [pgmBilin1CLM_apply] using
      mdifferentiableAt_pgmBilin1_apply α hα h₁ h₂) hσ hτ d
  rw [derivBilinearTensor_pgmBilin1CLM_apply] at hdb
  change _ = mvfderiv 𝓘(ℝ, PgmModel) (fun y ↦ pgmBilin1 α hα y (σ y) (τ y)) x d -
    pgmBilin1 α hα x (cov σ x d) (τ x) - pgmBilin1 α hα x (σ x) (cov τ x d) at hdb
  rw [hfun, mvfderiv_mul (mdifferentiableAt_pgmLam α x) hB] at hd
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, mvfderiv_pgmLam,
    σ, τ, FiberBundle.extend_apply_self] at hd hdb ⊢
  have hr (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
      cov.ricciTensor x a b = ((1 - α ^ 2) / pgmR x ^ 2) * pgmBilin1 α hα x a b := by
    rw [show cov.ricciTensor x = _ from ricciTensor_pgmMetric_eq α hα x]; rfl
  rw [hd, hr (cov (FiberBundle.extend PgmModel u) x d) v,
    hr u (cov (FiberBundle.extend PgmModel v) x d), hr u v, hr d v, hr u d]
  linear_combination ((1 - α ^ 2) / pgmR x ^ 2) * (-hdb)

/-- Proposition 3.2(i) / Theorem 3.1(ix): PGM spacetime is Chaki pseudo-Ricci-symmetric
for `Φ = {0, -1/r, 0, 0}`. -/
theorem isChakiPseudoRicciSymmetricWith_pgmMetric (α : ℝ) (hα : α ≠ 0) :
    (pgmMetric α hα).leviCivitaConnection.IsChakiPseudoRicciSymmetricWith
      (fun x ↦ -(pgmR x)⁻¹ • pgmCoordForm 1 x) := by
  rw [isChakiPseudoRicciSymmetricWith_iff]; intro x d u v
  rw [derivRicciTensor_pgmMetric_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Proposition 3.2(i) / Theorem 3.1(vii): PGM spacetime has recurrent Ricci `1`-forms
for `ϑ = {0, -1/r, 0, 0}`. -/
theorem isRecurrentOneForm02With_ricci_pgmMetric (α : ℝ) (hα : α ≠ 0) :
    (pgmMetric α hα).leviCivitaConnection.IsRecurrentOneForm02With
      (fun y ↦ ((pgmMetric α hα).leviCivitaConnection.ricciTensor y).toContinuousBilinearMap)
      (fun x ↦ -(pgmR x)⁻¹ • pgmCoordForm 1 x) :=
  (isChakiPseudoRicciSymmetricWith_pgmMetric α hα).isRecurrentOneForm02With
    ((pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm)

theorem riemannTensor_pgmMetric_eq_kulkarniNomizu (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x =
      (((1 - α ^ 2) / pgmR x ^ 2) / 2) •
        kulkarniNomizu (pgmBilin1 α hα x) (pgmBilin1 α hα x) := by
  ext u₁ u₂ u₃ u₄
  rw [riemannTensor_pgmMetric_apply]
  change _ = (((1 - α ^ 2) / pgmR x ^ 2) / 2) *
    kulkarniNomizu (pgmBilin1 α hα x) (pgmBilin1 α hα x) u₁ u₂ u₃ u₄
  rw [kulkarniNomizu_apply]
  simp only [pgmBilin1_apply, pgmMetric_pgmProj1_pgmProj1]
  ring

theorem derivFourTensor_riemannTensor_pgmMetric_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (d u₁ u₂ u₃ u₄ : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).leviCivitaConnection.derivFourTensor
        ((pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection)
        x d u₁ u₂ u₃ u₄ =
      (-2 / pgmR x) * pgmCoordForm 1 x d *
          (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x u₁ u₂ u₃ u₄ -
        (pgmCoordForm 1 x u₁ *
            (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x d u₂ u₃ u₄ +
          pgmCoordForm 1 x u₂ *
            (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x u₁ d u₃ u₄ +
          pgmCoordForm 1 x u₃ *
            (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x u₁ u₂ d u₄ +
          pgmCoordForm 1 x u₄ *
            (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x u₁ u₂ u₃ d) /
          pgmR x := by
  let cov := (pgmMetric α hα).leviCivitaConnection
  have hB : ∀ ⦃σ τ : Π y : pgmOpen, TangentSpace 𝓘(ℝ, PgmModel) y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ pgmBilin1 α hα y (σ y) (τ y)) x :=
    fun _ _ h₁ h₂ ↦ mdifferentiableAt_pgmBilin1_apply α hα h₁ h₂
  have hK : ∀ ⦃τ₁ τ₂ τ₃ τ₄ : Π y : pgmOpen, TangentSpace 𝓘(ℝ, PgmModel) y⦄,
      MDiffAt (T% τ₁) x → MDiffAt (T% τ₂) x → MDiffAt (T% τ₃) x → MDiffAt (T% τ₄) x →
      MDiffAt (fun y ↦ kulkarniNomizu (pgmBilin1 α hα y) (pgmBilin1 α hα y)
        (τ₁ y) (τ₂ y) (τ₃ y) (τ₄ y)) x := by
    intro _ _ _ _ h₁ h₂ h₃ h₄; simp only [kulkarniNomizu_apply]
    exact ((((hB h₁ h₄).mul (hB h₂ h₃)).add ((hB h₂ h₃).mul (hB h₁ h₄))).sub
      ((hB h₁ h₃).mul (hB h₂ h₄))).sub ((hB h₂ h₄).mul (hB h₁ h₃))
  have hfn : (fun y : pgmOpen ↦ ((1 - α ^ 2) / pgmR y ^ 2) / 2) =
      (fun y : pgmOpen ↦ (1 - α ^ 2) / pgmR y ^ 2) * (fun _ : pgmOpen ↦ (2 : ℝ)⁻¹) :=
    funext fun y ↦ by rw [Pi.mul_apply, div_eq_mul_inv]
  have hc : MDifferentiableAt 𝓘(ℝ, PgmModel) 𝓘(ℝ) (fun _ : pgmOpen ↦ (2 : ℝ)⁻¹) x :=
    mdifferentiableAt_const
  have hf : MDifferentiableAt 𝓘(ℝ, PgmModel) 𝓘(ℝ)
      (fun y : pgmOpen ↦ ((1 - α ^ 2) / pgmR y ^ 2) / 2) x :=
    hfn ▸ (mdifferentiableAt_pgmLam α x).mul hc
  have hmvf : mvfderiv 𝓘(ℝ, PgmModel) (fun y : pgmOpen ↦ ((1 - α ^ 2) / pgmR y ^ 2) / 2) x d =
      (-(2 / pgmR x) * pgmCoordForm 1 x d * ((1 - α ^ 2) / pgmR x ^ 2)) / 2 := by
    rw [hfn, mvfderiv_mul (mdifferentiableAt_pgmLam α x) mdifferentiableAt_const]
    simp only [mvfderiv_const, _root_.add_apply, _root_.smul_apply, _root_.zero_apply, smul_eq_mul,
      mvfderiv_pgmLam]
    ring
  have hrm_fn : (fun y ↦ (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection y) =
      fun y ↦ (((1 - α ^ 2) / pgmR y ^ 2) / 2) •
        kulkarniNomizu (pgmBilin1 α hα y) (pgmBilin1 α hα y) :=
    funext (riemannTensor_pgmMetric_eq_kulkarniNomizu α hα)
  have hd0 : cov.derivFourTensor
        (fun y ↦ (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection y) x d =
      cov.derivFourTensor (fun y ↦ (((1 - α ^ 2) / pgmR y ^ 2) / 2) •
          kulkarniNomizu (pgmBilin1 α hα y) (pgmBilin1 α hα y)) x d :=
    congrArg (fun Z ↦ cov.derivFourTensor Z x d) hrm_fn
  have hd1 := cov.derivFourTensor_smul_fun hf hK d
  have hd2 := cov.derivFourTensor_kulkarniNomizu hB hB d
  have hB_eq : (fun y ↦ (pgmBilin1 α hα y).toContinuousBilinearMap) = pgmBilin1CLM α hα :=
    funext fun y ↦ (pgmBilin1CLM_def α hα y).symm
  have hdb (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
      cov.derivBilinForm (fun y ↦ (pgmBilin1 α hα y).toContinuousBilinearMap) x d a b =
        -(pgmCoordForm 1 x a * pgmBilin1 α hα x d b +
          pgmCoordForm 1 x b * pgmBilin1 α hα x a d) / pgmR x :=
    (congr($(congrArg (fun B ↦ cov.derivBilinForm B x d) hB_eq) a b)).trans
      (by
        rw [CovariantDerivative.derivBilinForm_apply]
        exact derivBilinearTensor_pgmBilin1CLM_apply α hα x a b d)
  have hd0' := congr($(hd0) u₁ u₂ u₃ u₄)
  have hd1' := congr($(hd1) u₁ u₂ u₃ u₄)
  have hd2' := congr($(hd2) u₁ u₂ u₃ u₄)
  rw [hd0'.trans hd1']
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hd2', kulkarniNomizu_apply,
    hdb, hmvf, riemannTensor_pgmMetric_eq_kulkarniNomizu]
  have hr := pgmR_ne_zero x
  field_simp [hr]; ring

/-- Proposition 3.2(iv) / Theorem 3.1(viii): PGM spacetime is Chaki pseudosymmetric
for `Φ = {0, -1/r, 0, 0}`. -/
theorem isChakiPseudosymmetric04With_riemann_pgmMetric (α : ℝ) (hα : α ≠ 0) :
    (pgmMetric α hα).leviCivitaConnection.IsChakiPseudosymmetric04With
      ((pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection)
      (fun x ↦ -(pgmR x)⁻¹ • pgmCoordForm 1 x) := by
  rw [isChakiPseudosymmetric04With_iff]; intro x d u₁ u₂ u₃ u₄
  rw [derivFourTensor_riemannTensor_pgmMetric_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Corollary after Theorem 3.1 (`main.tex:654`): PGM spacetime is weakly symmetric in the sense
of Tamássy and Binh for `Π = {0, -2/r, 0, 0}` and `Φ = Ψ = {0, -1/r, 0, 0}`. -/
theorem isWeaklySymmetric04With_riemann_pgmMetric (α : ℝ) (hα : α ≠ 0) :
    (pgmMetric α hα).leviCivitaConnection.IsWeaklySymmetric04With
      ((pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection)
      (fun x ↦ (-2 / pgmR x) • pgmCoordForm 1 x)
      (fun x ↦ -(pgmR x)⁻¹ • pgmCoordForm 1 x)
      (fun x ↦ -(pgmR x)⁻¹ • pgmCoordForm 1 x) := by
  have h := (isChakiPseudosymmetric04With_riemann_pgmMetric α hα).isWeaklySymmetric04With
  convert h using 2
  ext u; simp only [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul]; ring

/-! ### 2. Conformal, Concircular, Conharmonic, and Projective Tensors and Derivatives -/

private lemma finrank_tangentSpace_pgm (x : pgmOpen) :
    Module.finrank ℝ (TangentSpace 𝓘(ℝ, PgmModel) x) = 4 := by
  rw [Module.finrank_eq_card_basis (pgmCoordBasis x), Fintype.card_fin]

private lemma finrank_pgmModel : Module.finrank ℝ PgmModel = 4 := by
  rw [Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, Fintype.card_fin]

private lemma pgmMetric_eq_add_bilin (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (a b : TangentSpace 𝓘(ℝ, PgmModel) x) :
    pgmMetric α hα x a b = pgmBilin0 α hα x a b + pgmBilin1 α hα x a b := by
  simpa [ContinuousLinearMap.toBilinForm_apply, LinearMap.add_apply] using
    LinearMap.congr_fun₂ (pgmBilin0_add_pgmBilin1 α hα x).symm a b

theorem schoutenTensor_pgmMetric (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα).schoutenTensor (pgmMetric α hα).leviCivitaConnection x =
      ((1 - α ^ 2) / (6 * pgmR x ^ 2)) • (2 • pgmBilin1 α hα x - pgmBilin0 α hα x) := by
  ext u v
  rw [ContMDiffNondegenerateMetric.schoutenTensor_apply, finrank_tangentSpace_pgm,
    scalarCurvature_pgmMetric, ricciTensor_pgmMetric_eq, pgmMetric_eq_add_bilin α hα x u v]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  have hr := pgmR_ne_zero x
  field_simp [hr]; ring

theorem weylTensor_pgmMetric (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα).weylTensor (pgmMetric α hα).leviCivitaConnection x =
      ((1 - α ^ 2) / (6 * pgmR x ^ 2)) •
        (kulkarniNomizu (pgmBilin1 α hα x) (pgmBilin1 α hα x) +
          kulkarniNomizu (pgmBilin0 α hα x) (pgmBilin0 α hα x) -
          kulkarniNomizu (pgmBilin0 α hα x) (pgmBilin1 α hα x)) := by
  ext u₁ u₂ u₃ u₄
  simp only [ContMDiffNondegenerateMetric.weylTensor_apply,
    riemannTensor_pgmMetric_eq_kulkarniNomizu, schoutenTensor_pgmMetric,
    ← pgmBilin0_add_pgmBilin1 α hα x, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, kulkarniNomizu_apply]
  ring

theorem concircularTensor_pgmMetric (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα).concircularTensor (pgmMetric α hα).leviCivitaConnection x =
      ((1 - α ^ 2) / (12 * pgmR x ^ 2)) •
        ((5 : ℝ) • kulkarniNomizu (pgmBilin1 α hα x) (pgmBilin1 α hα x) -
          kulkarniNomizu (pgmBilin0 α hα x) (pgmBilin0 α hα x) -
          (2 : ℝ) • kulkarniNomizu (pgmBilin0 α hα x) (pgmBilin1 α hα x)) := by
  ext u₁ u₂ u₃ u₄
  simp only [ContMDiffNondegenerateMetric.concircularTensor_apply,
    riemannTensor_pgmMetric_eq_kulkarniNomizu, scalarCurvature_pgmMetric, finrank_tangentSpace_pgm,
    ← pgmBilin0_add_pgmBilin1 α hα x, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, smul_eq_mul, kulkarniNomizu_apply]
  ring

theorem conharmonicTensor_pgmMetric (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα).conharmonicTensor (pgmMetric α hα).leviCivitaConnection x =
      -((1 - α ^ 2) / (2 * pgmR x ^ 2)) •
        kulkarniNomizu (pgmBilin0 α hα x) (pgmBilin1 α hα x) := by
  ext u₁ u₂ u₃ u₄
  simp only [ContMDiffNondegenerateMetric.conharmonicTensor_apply,
    riemannTensor_pgmMetric_eq_kulkarniNomizu, ricciTensor_pgmMetric_eq, finrank_tangentSpace_pgm,
    ← pgmBilin0_add_pgmBilin1 α hα x, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
    kulkarniNomizu_apply]
  ring

theorem projectiveTensor_pgmMetric_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (u₁ u₂ u₃ u₄ : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).projectiveTensor (pgmMetric α hα).leviCivitaConnection x u₁ u₂ u₃ u₄ =
      ((1 - α ^ 2) / (3 * pgmR x ^ 2)) *
        (2 * (pgmBilin1 α hα x u₂ u₃ * pgmBilin1 α hα x u₁ u₄ -
            pgmBilin1 α hα x u₁ u₃ * pgmBilin1 α hα x u₂ u₄) -
          (pgmBilin1 α hα x u₂ u₃ * pgmBilin0 α hα x u₁ u₄ -
            pgmBilin1 α hα x u₁ u₃ * pgmBilin0 α hα x u₂ u₄)) := by
  simp only [ContMDiffNondegenerateMetric.projectiveTensor_apply, finrank_pgmModel,
    riemannTensor_pgmMetric_eq_kulkarniNomizu, ricciTensor_pgmMetric_eq, pgmMetric_eq_add_bilin,
    LinearMap.smul_apply, smul_eq_mul, kulkarniNomizu_apply]
  ring

theorem derivSchoutenTensor_pgmMetric_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (u v d : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).derivSchoutenTensor (pgmMetric α hα).leviCivitaConnection x u v d =
      (-2 / pgmR x) * pgmCoordForm 1 x d *
          (pgmMetric α hα).schoutenTensor (pgmMetric α hα).leviCivitaConnection x u v -
        ((1 - α ^ 2) / (2 * pgmR x ^ 3)) *
          (pgmCoordForm 1 x u * pgmBilin1 α hα x d v +
            pgmCoordForm 1 x v * pgmBilin1 α hα x u d) := by
  have hsc : (pgmMetric α hα).scalarCurvature (pgmMetric α hα).leviCivitaConnection =
      fun y ↦ 2 * ((1 - α ^ 2) / pgmR y ^ 2) := funext fun y ↦ by
    rw [scalarCurvature_pgmMetric]; ring
  have hmv := congrArg (fun f ↦ mvfderiv 𝓘(ℝ, PgmModel) f x d) hsc
  rw [show (fun y : pgmOpen ↦ 2 * ((1 - α ^ 2) / pgmR y ^ 2)) =
        (fun _ ↦ (2 : ℝ)) * fun y ↦ (1 - α ^ 2) / pgmR y ^ 2 from rfl,
    mvfderiv_mul mdifferentiableAt_const (mdifferentiableAt_pgmLam α x)] at hmv
  simp only [mvfderiv_const, _root_.add_apply, _root_.smul_apply, _root_.zero_apply, smul_eq_mul,
    mvfderiv_pgmLam] at hmv
  rw [(pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
        |>.derivSchoutenTensor_eq x u v d,
    finrank_pgmModel, hmv, derivRicciTensor_pgmMetric_apply, schoutenTensor_pgmMetric,
    pgmMetric_eq_add_bilin α hα x u v]
  simp only [ricciTensor_pgmMetric_eq, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]
  have hr := pgmR_ne_zero x
  field_simp [hr]; ring

theorem derivFourTensor_weylTensor_pgmMetric_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (d u₁ u₂ u₃ u₄ : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).leviCivitaConnection.derivFourTensor
        ((pgmMetric α hα).weylTensor (pgmMetric α hα).leviCivitaConnection) x d u₁ u₂ u₃ u₄ =
      (-2 / pgmR x) * pgmCoordForm 1 x d *
          (pgmMetric α hα).weylTensor (pgmMetric α hα).leviCivitaConnection x u₁ u₂ u₃ u₄ -
        (pgmCoordForm 1 x u₁ *
            (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x d u₂ u₃ u₄ +
          pgmCoordForm 1 x u₂ *
            (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x u₁ d u₃ u₄ +
          pgmCoordForm 1 x u₃ *
            (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x u₁ u₂ d u₄ +
          pgmCoordForm 1 x u₄ *
            (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x u₁ u₂ u₃ d) /
          pgmR x +
        ((1 - α ^ 2) / (2 * pgmR x ^ 3)) *
          ((pgmCoordForm 1 x u₁ * pgmBilin1 α hα x d u₄ +
              pgmCoordForm 1 x u₄ * pgmBilin1 α hα x u₁ d) * pgmMetric α hα x u₂ u₃ +
            (pgmCoordForm 1 x u₂ * pgmBilin1 α hα x d u₃ +
              pgmCoordForm 1 x u₃ * pgmBilin1 α hα x u₂ d) * pgmMetric α hα x u₁ u₄ -
            (pgmCoordForm 1 x u₁ * pgmBilin1 α hα x d u₃ +
              pgmCoordForm 1 x u₃ * pgmBilin1 α hα x u₁ d) * pgmMetric α hα x u₂ u₄ -
            (pgmCoordForm 1 x u₂ * pgmBilin1 α hα x d u₄ +
              pgmCoordForm 1 x u₄ * pgmBilin1 α hα x u₂ d) * pgmMetric α hα x u₁ u₃) := by
  have hd4 := (pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection
    |>.derivFourTensor_weylTensor_apply x d u₁ u₂ u₃ u₄
  rw [← (pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    |>.derivFourTensor_riemannTensor x d u₁ u₂ u₃ u₄] at hd4
  have hrm := derivFourTensor_riemannTensor_pgmMetric_apply α hα x d u₁ u₂ u₃ u₄
  have hs₁₄ := derivSchoutenTensor_pgmMetric_apply α hα x u₁ u₄ d
  have hs₂₃ := derivSchoutenTensor_pgmMetric_apply α hα x u₂ u₃ d
  have hs₁₃ := derivSchoutenTensor_pgmMetric_apply α hα x u₁ u₃ d
  have hs₂₄ := derivSchoutenTensor_pgmMetric_apply α hα x u₂ u₄ d
  have hw := ContMDiffNondegenerateMetric.weylTensor_apply (pgmMetric α hα)
    (pgmMetric α hα).leviCivitaConnection x u₁ u₂ u₃ u₄
  simp only [kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply] at hw
  linear_combination hd4 + hrm -
    pgmMetric α hα x u₂ u₃ * hs₁₄ - pgmMetric α hα x u₁ u₄ * hs₂₃ +
    pgmMetric α hα x u₂ u₄ * hs₁₃ + pgmMetric α hα x u₁ u₃ * hs₂₄ -
    ((-2 / pgmR x) * pgmCoordForm 1 x d) * hw

theorem derivFourTensor_concircularTensor_pgmMetric_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (d u₁ u₂ u₃ u₄ : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).leviCivitaConnection.derivFourTensor
        ((pgmMetric α hα).concircularTensor (pgmMetric α hα).leviCivitaConnection)
        x d u₁ u₂ u₃ u₄ =
      (-2 / pgmR x) * pgmCoordForm 1 x d *
          (pgmMetric α hα).concircularTensor (pgmMetric α hα).leviCivitaConnection
            x u₁ u₂ u₃ u₄ -
        (pgmCoordForm 1 x u₁ *
            (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x d u₂ u₃ u₄ +
          pgmCoordForm 1 x u₂ *
            (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x u₁ d u₃ u₄ +
          pgmCoordForm 1 x u₃ *
            (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x u₁ u₂ d u₄ +
          pgmCoordForm 1 x u₄ *
            (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x u₁ u₂ u₃ d) /
          pgmR x := by
  have hsc : (pgmMetric α hα).scalarCurvature (pgmMetric α hα).leviCivitaConnection =
      fun y ↦ 2 * ((1 - α ^ 2) / pgmR y ^ 2) := funext fun y ↦ by
    rw [scalarCurvature_pgmMetric]; ring
  have hmv : mvfderiv 𝓘(ℝ, PgmModel)
      ((pgmMetric α hα).scalarCurvature (pgmMetric α hα).leviCivitaConnection) x d =
      (-2 / pgmR x) * pgmCoordForm 1 x d *
        (pgmMetric α hα).scalarCurvature (pgmMetric α hα).leviCivitaConnection x := by
    have h0 := congrArg (fun f ↦ mvfderiv 𝓘(ℝ, PgmModel) f x d) hsc
    rw [show (fun y : pgmOpen ↦ 2 * ((1 - α ^ 2) / pgmR y ^ 2)) =
          (fun _ ↦ (2 : ℝ)) * fun y ↦ (1 - α ^ 2) / pgmR y ^ 2 from rfl,
      mvfderiv_mul mdifferentiableAt_const (mdifferentiableAt_pgmLam α x)] at h0
    simp only [mvfderiv_const, _root_.add_apply, _root_.smul_apply, _root_.zero_apply, smul_eq_mul,
      mvfderiv_pgmLam] at h0
    rw [h0, scalarCurvature_pgmMetric]; ring
  have hd4 := (pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection
    |>.derivFourTensor_concircularTensor_apply x d u₁ u₂ u₃ u₄
  rw [← (pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    |>.derivFourTensor_riemannTensor x d u₁ u₂ u₃ u₄] at hd4
  have hrm := derivFourTensor_riemannTensor_pgmMetric_apply α hα x d u₁ u₂ u₃ u₄
  have hc := ContMDiffNondegenerateMetric.concircularTensor_apply (pgmMetric α hα)
    (pgmMetric α hα).leviCivitaConnection x u₁ u₂ u₃ u₄
  let kgg := kulkarniNomizu (pgmMetric α hα x).toBilinForm (pgmMetric α hα x).toBilinForm
    u₁ u₂ u₃ u₄
  let denom : ℝ := 2 * (Module.finrank ℝ (TangentSpace 𝓘(ℝ, PgmModel) x) : ℝ) *
    ((Module.finrank ℝ (TangentSpace 𝓘(ℝ, PgmModel) x) : ℝ) - 1)
  change _ = _ - _ * kgg at hd4 hc
  change _ = _ - (_ / denom) * kgg at hd4 hc
  linear_combination hd4 + hrm - (kgg / denom) * hmv -
    ((-2 / pgmR x) * pgmCoordForm 1 x d) * hc

private lemma derivRicciTensor_pgmMetric_apply_bilin1 (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (u v d : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).leviCivitaConnection.derivRicciTensor x u v d =
      -2 / pgmR x * pgmCoordForm 1 x d *
          (pgmMetric α hα).leviCivitaConnection.ricciTensor x u v -
        (pgmCoordForm 1 x u * (((1 - α ^ 2) / pgmR x ^ 2) * pgmBilin1 α hα x d v) +
          pgmCoordForm 1 x v * (((1 - α ^ 2) / pgmR x ^ 2) * pgmBilin1 α hα x u d)) /
          pgmR x := by
  have hr (p q : TangentSpace 𝓘(ℝ, PgmModel) x) :
      (pgmMetric α hα).leviCivitaConnection.ricciTensor x p q =
        ((1 - α ^ 2) / pgmR x ^ 2) * pgmBilin1 α hα x p q := by
    simp only [ricciTensor_pgmMetric_eq, LinearMap.smul_apply, smul_eq_mul]
  have hd := derivRicciTensor_pgmMetric_apply α hα x u v d
  have hdv := hr d v
  have hud := hr u d
  linear_combination hd - (pgmCoordForm 1 x u / pgmR x) * hdv -
    (pgmCoordForm 1 x v / pgmR x) * hud

private lemma derivFourTensor_conharmonic_alg
    {dK dRm dRmCov K0 Rm0 remR dr14 dr23 dr13 dr24 r14 r23 r13 r24 g23 g14 g24 g13 : ℝ}
    {invDim c1 c2 c3 c4 bd4 b1d bd3 b2d dx r a : ℝ} (hr : r ≠ 0) (hinv : invDim = 2⁻¹)
    (hrmCov : dRm = dRmCov)
    (hd4 : dK = dRmCov - invDim * (dr14 * g23 + dr23 * g14 - dr13 * g24 - dr24 * g13))
    (hrm : dRm = (-2 / r) * dx * Rm0 - remR / r)
    (h14 : dr14 = -2 / r * dx * r14 -
      (c1 * (((1 - a) / r ^ 2) * bd4) + c4 * (((1 - a) / r ^ 2) * b1d)) / r)
    (h23 : dr23 = -2 / r * dx * r23 -
      (c2 * (((1 - a) / r ^ 2) * bd3) + c3 * (((1 - a) / r ^ 2) * b2d)) / r)
    (h13 : dr13 = -2 / r * dx * r13 -
      (c1 * (((1 - a) / r ^ 2) * bd3) + c3 * (((1 - a) / r ^ 2) * b1d)) / r)
    (h24 : dr24 = -2 / r * dx * r24 -
      (c2 * (((1 - a) / r ^ 2) * bd4) + c4 * (((1 - a) / r ^ 2) * b2d)) / r)
    (hk : K0 = Rm0 - invDim * (r14 * g23 + r23 * g14 - r13 * g24 - r24 * g13)) :
    dK = (-2 / r) * dx * K0 - remR / r + ((1 - a) / (2 * r ^ 3)) *
      ((c1 * bd4 + c4 * b1d) * g23 + (c2 * bd3 + c3 * b2d) * g14 -
        (c1 * bd3 + c3 * b1d) * g24 - (c2 * bd4 + c4 * b2d) * g13) := by
  rw [hd4, ← hrmCov, hrm, h14, h23, h13, h24, hk, hinv]; field_simp [hr]; ring

theorem derivFourTensor_conharmonicTensor_pgmMetric_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (d u₁ u₂ u₃ u₄ : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).leviCivitaConnection.derivFourTensor
        ((pgmMetric α hα).conharmonicTensor (pgmMetric α hα).leviCivitaConnection)
        x d u₁ u₂ u₃ u₄ =
      (-2 / pgmR x) * pgmCoordForm 1 x d *
          (pgmMetric α hα).conharmonicTensor (pgmMetric α hα).leviCivitaConnection
            x u₁ u₂ u₃ u₄ -
        (pgmCoordForm 1 x u₁ *
            (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x d u₂ u₃ u₄ +
          pgmCoordForm 1 x u₂ *
            (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x u₁ d u₃ u₄ +
          pgmCoordForm 1 x u₃ *
            (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x u₁ u₂ d u₄ +
          pgmCoordForm 1 x u₄ *
            (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x u₁ u₂ u₃ d) /
          pgmR x +
        ((1 - α ^ 2) / (2 * pgmR x ^ 3)) *
          ((pgmCoordForm 1 x u₁ * pgmBilin1 α hα x d u₄ +
              pgmCoordForm 1 x u₄ * pgmBilin1 α hα x u₁ d) * pgmMetric α hα x u₂ u₃ +
            (pgmCoordForm 1 x u₂ * pgmBilin1 α hα x d u₃ +
              pgmCoordForm 1 x u₃ * pgmBilin1 α hα x u₂ d) * pgmMetric α hα x u₁ u₄ -
            (pgmCoordForm 1 x u₁ * pgmBilin1 α hα x d u₃ +
              pgmCoordForm 1 x u₃ * pgmBilin1 α hα x u₁ d) * pgmMetric α hα x u₂ u₄ -
            (pgmCoordForm 1 x u₂ * pgmBilin1 α hα x d u₄ +
              pgmCoordForm 1 x u₄ * pgmBilin1 α hα x u₂ d) * pgmMetric α hα x u₁ u₃) := by
  have hlc := (pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection
  have hinv : ((Module.finrank ℝ (TangentSpace 𝓘(ℝ, PgmModel) x) : ℝ) - 2)⁻¹ = 2⁻¹ := by
    rw [finrank_tangentSpace_pgm]; norm_num
  have hrmCov := hlc.isMetricCompatible.derivFourTensor_riemannTensor x d u₁ u₂ u₃ u₄
  have hd4 := hlc.derivFourTensor_conharmonicTensor_apply x d u₁ u₂ u₃ u₄
  have hrm := derivFourTensor_riemannTensor_pgmMetric_apply α hα x d u₁ u₂ u₃ u₄
  have h14 := derivRicciTensor_pgmMetric_apply_bilin1 α hα x u₁ u₄ d
  have h23 := derivRicciTensor_pgmMetric_apply_bilin1 α hα x u₂ u₃ d
  have h13 := derivRicciTensor_pgmMetric_apply_bilin1 α hα x u₁ u₃ d
  have h24 := derivRicciTensor_pgmMetric_apply_bilin1 α hα x u₂ u₄ d
  have hk := ContMDiffNondegenerateMetric.conharmonicTensor_apply (pgmMetric α hα)
    (pgmMetric α hα).leviCivitaConnection x u₁ u₂ u₃ u₄
  simp only [kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply] at hk
  exact derivFourTensor_conharmonic_alg (pgmR_ne_zero x) hinv hrmCov hd4 hrm h14 h23 h13 h24 hk

theorem derivFourTensor_projectiveTensor_pgmMetric_apply (α : ℝ) (hα : α ≠ 0) (x : pgmOpen)
    (d u₁ u₂ u₃ u₄ : TangentSpace 𝓘(ℝ, PgmModel) x) :
    (pgmMetric α hα).leviCivitaConnection.derivFourTensor
        ((pgmMetric α hα).projectiveTensor (pgmMetric α hα).leviCivitaConnection)
        x d u₁ u₂ u₃ u₄ =
      (pgmMetric α hα).leviCivitaConnection.derivFourTensor
          ((pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection)
          x d u₁ u₂ u₃ u₄ -
        (1 / 3 : ℝ) *
          ((pgmMetric α hα).leviCivitaConnection.derivRicciTensor x u₂ u₃ d *
              pgmMetric α hα x u₁ u₄ -
            (pgmMetric α hα).leviCivitaConnection.derivRicciTensor x u₁ u₃ d *
              pgmMetric α hα x u₂ u₄) := by
  rw [(pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection
        |>.derivFourTensor_projectiveTensor_apply x d u₁ u₂ u₃ u₄,
    finrank_pgmModel,
    ← ((pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
        |>.derivFourTensor_riemannTensor x d u₁ u₂ u₃ u₄)]
  norm_num

/-- Coordinate components of `∇Rm` matching `main.tex:344-345` (`V¹`) under `I_R`. -/
theorem derivFourTensor_riemannTensor_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let cov := (pgmMetric α hα).leviCivitaConnection
    let rm := (pgmMetric α hα).riemannTensor cov
    let e := fun i ↦ pgmCoordVec i x
    cov.derivFourTensor rm x (e 3) (e 1) (e 2) (e 2) (e 3) =
        -(1 - α ^ 2) * pgmR x * Real.sin (pgmTheta x) ^ 2 ∧
      cov.derivFourTensor rm x (e 2) (e 1) (e 3) (e 2) (e 3) =
        (1 - α ^ 2) * pgmR x * Real.sin (pgmTheta x) ^ 2 ∧
      cov.derivFourTensor rm x (e 1) (e 2) (e 3) (e 2) (e 3) =
        2 * (1 - α ^ 2) * pgmR x * Real.sin (pgmTheta x) ^ 2 := by
  have hr := pgmR_ne_zero x
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [derivFourTensor_riemannTensor_pgmMetric_apply, riemannTensor_pgmMetric_apply,
      pgmProj1_apply, pgmCoordForm_pgmCoordVec, pgmMetric_apply, Fin.reduceEq, ↓reduceIte,
      one_smul, zero_smul, add_zero, zero_add, map_zero, _root_.zero_apply]
    field_simp [hr]; ring

/-- Coordinate components of `∇Ric` matching `main.tex:347-348` (`V²`) under `I_R`. -/
theorem derivRicciTensor_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let cov := (pgmMetric α hα).leviCivitaConnection
    let e := fun i ↦ pgmCoordVec i x
    cov.derivRicciTensor x (e 1) (e 2) (e 2) = -(1 - α ^ 2) / pgmR x ∧
      cov.derivRicciTensor x (e 1) (e 3) (e 3) =
        -(1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2 / pgmR x ∧
      cov.derivRicciTensor x (e 2) (e 2) (e 1) = -2 * (1 - α ^ 2) / pgmR x ∧
      cov.derivRicciTensor x (e 3) (e 3) (e 1) =
        -2 * (1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2 / pgmR x := by
  have hr := pgmR_ne_zero x
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [derivRicciTensor_pgmMetric_apply, ricciTensor_pgmMetric_apply, pgmProj1_apply,
      pgmCoordForm_pgmCoordVec, pgmMetric_apply, Fin.reduceEq, ↓reduceIte, one_smul, zero_smul,
      add_zero, zero_add, map_zero, _root_.zero_apply]
    field_simp [hr]; ring

/-- Coordinate components of `C` matching `main.tex:353-355` under `I_R`. -/
theorem weylTensor_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let C := (pgmMetric α hα).weylTensor (pgmMetric α hα).leviCivitaConnection x
    let e := fun i ↦ pgmCoordVec i x
    C (e 0) (e 1) (e 0) (e 1) = (1 - α ^ 2) / (3 * pgmR x ^ 2 * α ^ 2) ∧
      C (e 0) (e 2) (e 0) (e 2) = -(1 - α ^ 2) / 6 ∧
      C (e 0) (e 3) (e 0) (e 3) = -(1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2 / 6 ∧
      C (e 1) (e 2) (e 1) (e 2) = (1 - α ^ 2) / (6 * α ^ 2) ∧
      C (e 1) (e 3) (e 1) (e 3) = (1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2 / (6 * α ^ 2) ∧
      C (e 2) (e 3) (e 2) (e 3) = -(1 - α ^ 2) * pgmR x ^ 2 * Real.sin (pgmTheta x) ^ 2 / 3 := by
  have hr := pgmR_ne_zero x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [weylTensor_pgmMetric, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      smul_eq_mul, kulkarniNomizu_apply, pgmBilin0_eq_coord, pgmBilin1_eq_coord,
      pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte]
    field_simp [hα, hr]; ring

/-- Coordinate components of `P` matching `main.tex:360-361` under `I_R`. -/
theorem projectiveTensor_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let P := (pgmMetric α hα).projectiveTensor (pgmMetric α hα).leviCivitaConnection x
    let e := fun i ↦ pgmCoordVec i x
    P (e 0) (e 2) (e 2) (e 0) = (1 - α ^ 2) / 3 ∧
      P (e 0) (e 3) (e 3) (e 0) = (1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2 / 3 ∧
      P (e 1) (e 2) (e 2) (e 1) = -(1 - α ^ 2) / (3 * α ^ 2) ∧
      P (e 1) (e 3) (e 3) (e 1) = -(1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2 / (3 * α ^ 2) ∧
      P (e 2) (e 3) (e 2) (e 3) =
        -2 * pgmR x ^ 2 * (1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2 / 3 := by
  have hr := pgmR_ne_zero x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [projectiveTensor_pgmMetric_apply, pgmBilin0_eq_coord, pgmBilin1_eq_coord,
      pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte]
    field_simp [hα, hr]; ring

/-- Coordinate components of `W` matching `main.tex:451-453` under `I_R`. -/
theorem concircularTensor_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let W := (pgmMetric α hα).concircularTensor (pgmMetric α hα).leviCivitaConnection x
    let e := fun i ↦ pgmCoordVec i x
    W (e 0) (e 1) (e 0) (e 1) = -(1 - α ^ 2) / (6 * pgmR x ^ 2 * α ^ 2) ∧
      W (e 0) (e 2) (e 0) (e 2) = -(1 - α ^ 2) / 6 ∧
      W (e 0) (e 3) (e 0) (e 3) = -(1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2 / 6 ∧
      W (e 1) (e 2) (e 1) (e 2) = (1 - α ^ 2) / (6 * α ^ 2) ∧
      W (e 1) (e 3) (e 1) (e 3) = (1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2 / (6 * α ^ 2) ∧
      W (e 2) (e 3) (e 2) (e 3) =
        -5 * pgmR x ^ 2 * (1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2 / 6 := by
  have hr := pgmR_ne_zero x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [concircularTensor_pgmMetric, LinearMap.smul_apply, LinearMap.sub_apply,
      smul_eq_mul, kulkarniNomizu_apply, pgmBilin0_eq_coord, pgmBilin1_eq_coord,
      pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte]
    field_simp [hα, hr]; ring

/-- Coordinate components of `K` matching `main.tex:505-506` under `I_R`. -/
theorem conharmonicTensor_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let K := (pgmMetric α hα).conharmonicTensor (pgmMetric α hα).leviCivitaConnection x
    let e := fun i ↦ pgmCoordVec i x
    K (e 0) (e 1) (e 0) (e 1) = 0 ∧
      K (e 2) (e 3) (e 2) (e 3) = 0 ∧
      K (e 0) (e 2) (e 0) (e 2) = -(1 - α ^ 2) / 2 ∧
      K (e 0) (e 3) (e 0) (e 3) = -(1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2 / 2 ∧
      K (e 1) (e 2) (e 1) (e 2) = (1 - α ^ 2) / (2 * α ^ 2) ∧
      K (e 1) (e 3) (e 1) (e 3) = (1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2 / (2 * α ^ 2) := by
  have hr := pgmR_ne_zero x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [conharmonicTensor_pgmMetric, LinearMap.smul_apply, smul_eq_mul, kulkarniNomizu_apply,
      pgmBilin0_eq_coord, pgmBilin1_eq_coord, pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte]
    field_simp [hα, hr]; ring

/-- Coordinate components of `∇C` matching `main.tex:367-374` (`V³`) under `I_R`. -/
theorem derivFourTensor_weylTensor_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let cov := (pgmMetric α hα).leviCivitaConnection
    let C := (pgmMetric α hα).weylTensor cov
    let e := fun i ↦ pgmCoordVec i x
    cov.derivFourTensor C x (e 1) (e 0) (e 1) (e 0) (e 1) =
        -2 * (1 - α ^ 2) / (3 * pgmR x ^ 3 * α ^ 2) ∧
      cov.derivFourTensor C x (e 2) (e 0) (e 1) (e 0) (e 2) = (1 - α ^ 2) / (2 * pgmR x) ∧
      cov.derivFourTensor C x (e 3) (e 0) (e 1) (e 0) (e 3) =
        (1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2 / (2 * pgmR x) ∧
      cov.derivFourTensor C x (e 1) (e 0) (e 2) (e 0) (e 2) = (1 - α ^ 2) / (3 * pgmR x) ∧
      cov.derivFourTensor C x (e 1) (e 0) (e 3) (e 0) (e 3) =
        (1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2 / (3 * pgmR x) ∧
      cov.derivFourTensor C x (e 1) (e 1) (e 2) (e 1) (e 2) =
        -(1 - α ^ 2) / (3 * pgmR x * α ^ 2) ∧
      cov.derivFourTensor C x (e 1) (e 1) (e 3) (e 1) (e 3) =
        -(1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2 / (3 * pgmR x * α ^ 2) ∧
      cov.derivFourTensor C x (e 3) (e 1) (e 2) (e 2) (e 3) =
        -(1 - α ^ 2) * pgmR x * Real.sin (pgmTheta x) ^ 2 / 2 ∧
      cov.derivFourTensor C x (e 2) (e 1) (e 3) (e 2) (e 3) =
        (1 - α ^ 2) * pgmR x * Real.sin (pgmTheta x) ^ 2 / 2 ∧
      cov.derivFourTensor C x (e 1) (e 2) (e 3) (e 2) (e 3) =
        2 * (1 - α ^ 2) * pgmR x * Real.sin (pgmTheta x) ^ 2 / 3 := by
  have hr := pgmR_ne_zero x
  have hC := weylTensor_pgmCoordVec α hα x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [derivFourTensor_weylTensor_pgmMetric_apply, hC, riemannTensor_pgmMetric_apply,
      pgmProj1_apply, pgmBilin1_eq_coord, pgmMetric_apply, pgmCoordForm_pgmCoordVec, Fin.reduceEq,
      ↓reduceIte, one_smul, zero_smul, add_zero, zero_add, map_zero, _root_.zero_apply]
    field_simp [hα, hr]; ring

/-- Coordinate components of `∇W` matching `main.tex:459-466` (`V⁴`) under `I_R`. -/
theorem derivFourTensor_concircularTensor_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let cov := (pgmMetric α hα).leviCivitaConnection
    let W := (pgmMetric α hα).concircularTensor cov
    let e := fun i ↦ pgmCoordVec i x
    cov.derivFourTensor W x (e 1) (e 0) (e 1) (e 0) (e 1) =
        (1 - α ^ 2) / (3 * pgmR x ^ 3 * α ^ 2) ∧
      cov.derivFourTensor W x (e 1) (e 0) (e 2) (e 0) (e 2) = (1 - α ^ 2) / (3 * pgmR x) ∧
      cov.derivFourTensor W x (e 1) (e 0) (e 3) (e 0) (e 3) =
        (1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2 / (3 * pgmR x) ∧
      cov.derivFourTensor W x (e 1) (e 1) (e 2) (e 1) (e 2) =
        -(1 - α ^ 2) / (3 * pgmR x * α ^ 2) ∧
      cov.derivFourTensor W x (e 1) (e 1) (e 3) (e 1) (e 3) =
        -(1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2 / (3 * pgmR x * α ^ 2) ∧
      cov.derivFourTensor W x (e 3) (e 1) (e 2) (e 2) (e 3) =
        -(1 - α ^ 2) * pgmR x * Real.sin (pgmTheta x) ^ 2 ∧
      cov.derivFourTensor W x (e 2) (e 1) (e 3) (e 2) (e 3) =
        (1 - α ^ 2) * pgmR x * Real.sin (pgmTheta x) ^ 2 ∧
      cov.derivFourTensor W x (e 1) (e 2) (e 3) (e 2) (e 3) =
        5 * (1 - α ^ 2) * pgmR x * Real.sin (pgmTheta x) ^ 2 / 3 := by
  have hr := pgmR_ne_zero x
  have hW := concircularTensor_pgmCoordVec α hα x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [derivFourTensor_concircularTensor_pgmMetric_apply, hW, riemannTensor_pgmMetric_apply,
      pgmProj1_apply, pgmMetric_apply, pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte,
      one_smul, zero_smul, add_zero, zero_add, map_zero, _root_.zero_apply]
    field_simp [hα, hr]; ring

/-- Coordinate components of `∇K` matching `main.tex:511-516` (`V⁵`) under `I_R`, with
`V⁵_{2323,2} = (α² - 1) / (r α²)` correcting `main.tex:513`. -/
theorem derivFourTensor_conharmonicTensor_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    let cov := (pgmMetric α hα).leviCivitaConnection
    let K := (pgmMetric α hα).conharmonicTensor cov
    let e := fun i ↦ pgmCoordVec i x
    cov.derivFourTensor K x (e 2) (e 0) (e 1) (e 0) (e 2) = (1 - α ^ 2) / (2 * pgmR x) ∧
      cov.derivFourTensor K x (e 3) (e 0) (e 1) (e 0) (e 3) =
        (1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2 / (2 * pgmR x) ∧
      cov.derivFourTensor K x (e 1) (e 0) (e 2) (e 0) (e 2) = (1 - α ^ 2) / pgmR x ∧
      cov.derivFourTensor K x (e 1) (e 0) (e 3) (e 0) (e 3) =
        (1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2 / pgmR x ∧
      cov.derivFourTensor K x (e 1) (e 1) (e 2) (e 1) (e 2) =
        (α ^ 2 - 1) / (pgmR x * α ^ 2) ∧
      cov.derivFourTensor K x (e 3) (e 1) (e 2) (e 2) (e 3) =
        -(1 - α ^ 2) * pgmR x * Real.sin (pgmTheta x) ^ 2 / 2 ∧
      cov.derivFourTensor K x (e 2) (e 1) (e 3) (e 2) (e 3) =
        (1 - α ^ 2) * pgmR x * Real.sin (pgmTheta x) ^ 2 / 2 ∧
      cov.derivFourTensor K x (e 1) (e 1) (e 3) (e 1) (e 3) =
        -(1 - α ^ 2) * Real.sin (pgmTheta x) ^ 2 / (pgmR x * α ^ 2) := by
  have hr := pgmR_ne_zero x
  have hK := conharmonicTensor_pgmCoordVec α hα x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [derivFourTensor_conharmonicTensor_pgmMetric_apply, hK, riemannTensor_pgmMetric_apply,
      pgmProj1_apply, pgmBilin1_eq_coord, pgmMetric_apply, pgmCoordForm_pgmCoordVec, Fin.reduceEq,
      ↓reduceIte, one_smul, zero_smul, add_zero, zero_add, map_zero, _root_.zero_apply]
    field_simp [hα, hr]; ring

/-- Refutation of `main.tex:513`: for `α ≠ 0` (and in particular `α² ≠ 1`), `V⁵_{2323,2}` equals
`(α² - 1) / (r α²)`, which differs from both `-(1 + 1 / α²) / r` and `(1 + 1 / α²) / r`. -/
theorem derivFourTensor_conharmonicTensor_2323_2_ne_paper_display {α : ℝ} (hα : α ≠ 0)
    (x : pgmOpen) :
    let cov := (pgmMetric α hα).leviCivitaConnection
    let val := cov.derivFourTensor ((pgmMetric α hα).conharmonicTensor cov) x
      (pgmCoordVec 1 x) (pgmCoordVec 1 x) (pgmCoordVec 2 x) (pgmCoordVec 1 x) (pgmCoordVec 2 x)
    val = (α ^ 2 - 1) / (pgmR x * α ^ 2) ∧
      val ≠ -(1 + 1 / α ^ 2) / pgmR x ∧
      val ≠ (1 + 1 / α ^ 2) / pgmR x := by
  have hv := (derivFourTensor_conharmonicTensor_pgmCoordVec α hα x).2.2.2.2.1
  have hr := pgmR_ne_zero x
  refine ⟨hv, ?_, ?_⟩
  · intro h; rw [hv] at h
    have h1 : α ^ 2 - 1 = -(α ^ 2 + 1) := by
      have hm := congrArg (· * (pgmR x * α ^ 2)) h
      field_simp [hα, hr] at hm; linarith
    have ha : 0 < α ^ 2 := sq_pos_of_ne_zero hα
    linarith
  · intro h; rw [hv] at h
    have h1 : α ^ 2 - 1 = α ^ 2 + 1 := by
      have hm := congrArg (· * (pgmR x * α ^ 2)) h
      field_simp [hα, hr] at hm; linarith
    linarith

end
end Papers.arxiv_2301_04897

