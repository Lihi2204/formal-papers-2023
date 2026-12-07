module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Faizuddin Ahmed, Biswa
   Ranjan Datta, "Geometrical Properties of a Point-like Global Monopole Spacetime",
   arXiv:2301.04897 (v2), https://arxiv.org/abs/2301.04897v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04897.Spacetime
public import PaperLib.Geometry.PseudoRiemannian.CurvatureInheritance

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Motions, Curvature Collineations, and Curvature Inheritance of PGM Spacetime

Formalizes `(0, 4)` generalized curvature inheritance (Def. 2.13), Killing/non-Killing coordinate
symmetries, `(1, 3)` and Ricci collineations, non-inheritance along `∂_θ`, `(0, 4)` curvature
inheritance along `∂_r`, `∂_θ`, and `lam ∂_r + mu ∂_θ`, and `(1, 3)` vs `(0, 4)` inequivalence.

## Main declarations
- `(0, 4)` defs: `IsGeneralizedCurvatureInheritance04`, `IsCurvatureInheritance04`,
  `IsCurvatureCollineation04`.
- Motions: `isKillingField_{pgmT,pgmPhi,linear_comb_pgmT_pgmPhi}`,
  `not_isKillingField_{pgmR,pgmTheta,linear_comb_pgmR_pgmTheta}`.
- `(1, 3)` & Ricci: `curvatureTensor_pgmCoordVec_two_three_two_ne_eq51`,
  `isCurvatureCollineation13_pgmR`, `isRicciCollineation_pgmR`,
  `lieDeriv02_ricci_pgmTheta_three_three_ne_eq53`, `not_exists_is{Curvature,Ricci}Inheritance*`.
- `(0, 4)` & Thm 5.1/Rem 5.3: `lieDerivRiemann04_{pgmR,pgmTheta,linear_comb_pgmR_pgmTheta}`,
  `isCurvatureInheritance04_*`, `not_isCurvatureCollineation04_pgmR`, `pgmSymmetryProperties`,
  `curvatureInheritance_13_vs_04_inequivalent`.

## Source correspondence & errata
`main.tex` (`arXiv:2301.04897v2`): Def. 2.13 (,
ll. 279–283) and Sect. 5 (ll. 752–868). Sect. 2 (l. 120) matches Eq. (5.1) (`R̃^3_{434}`) and
Eq. (5.2), whereas: (1) Eq. (5.1) prints `R̃^3_{334}` for `R̃^4_{334}`; (2) Eq. (5.3) prints
`-(1 - α²) sin(2θ)` for `+(1 - α²) sin(2θ) = tr(£_{∂_θ} R̃)`; (3) Eq. (5.4) and the `(0, 4)`
displays (ll. 807–835) use `-I_R`.
-/

public section

namespace Papers.arxiv_2301_04897

open CovariantDerivative LinearMap.BilinForm Manifold Set TauCeti.Manifold VectorField
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

/-! ### 1. `(0, 4)` Generalized Curvature Inheritance, Inheritance, and Collineations -/

section Inheritance04

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section ExplicitMetricCov

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- Generalized `(0, 4)` curvature inheritance along `V` with scalar factors `(f, f₁, f₂, f₃)`:
`𝓛_V R = f • R + f₁ • (g ∧ g) + f₂ • (g ∧ Ric) + f₃ • (Ric ∧ Ric)`. -/
def IsGeneralizedCurvatureInheritance04
    (V : Π x : M, TangentSpace I x) (f f₁ f₂ f₃ : M → ℝ) : Prop :=
  ∀ x : M, g.lieDerivRiemann04 cov V x = f x • g.riemannTensor cov x +
    f₁ x • kulkarniNomizu (g x).toBilinForm (g x).toBilinForm +
    f₂ x • kulkarniNomizu (g x).toBilinForm (cov.ricciTensor x) +
    f₃ x • kulkarniNomizu (cov.ricciTensor x) (cov.ricciTensor x)
theorem isGeneralizedCurvatureInheritance04_def
    (V : Π x : M, TangentSpace I x) (f f₁ f₂ f₃ : M → ℝ) :
    IsGeneralizedCurvatureInheritance04 g cov V f f₁ f₂ f₃ ↔
      ∀ x : M, g.lieDerivRiemann04 cov V x = f x • g.riemannTensor cov x +
        f₁ x • kulkarniNomizu (g x).toBilinForm (g x).toBilinForm +
        f₂ x • kulkarniNomizu (g x).toBilinForm (cov.ricciTensor x) +
        f₃ x • kulkarniNomizu (cov.ricciTensor x) (cov.ricciTensor x) := Iff.rfl
@[simp, grind =] theorem isGeneralizedCurvatureInheritance04_iff
    (V : Π x : M, TangentSpace I x) (f f₁ f₂ f₃ : M → ℝ) :
    IsGeneralizedCurvatureInheritance04 g cov V f f₁ f₂ f₃ ↔
      ∀ x : M, g.lieDerivRiemann04 cov V x = f x • g.riemannTensor cov x +
        f₁ x • kulkarniNomizu (g x).toBilinForm (g x).toBilinForm +
        f₂ x • kulkarniNomizu (g x).toBilinForm (cov.ricciTensor x) +
        f₃ x • kulkarniNomizu (cov.ricciTensor x) (cov.ricciTensor x) := Iff.rfl

/-- `(0, 4)` curvature inheritance along `V` with scalar factor `f`: `𝓛_V R = f • R`. -/
def IsCurvatureInheritance04 (V : Π x : M, TangentSpace I x) (f : M → ℝ) : Prop :=
  ∀ x : M, g.lieDerivRiemann04 cov V x = f x • g.riemannTensor cov x
theorem isCurvatureInheritance04_def (V : Π x : M, TangentSpace I x) (f : M → ℝ) :
    IsCurvatureInheritance04 g cov V f ↔
      ∀ x : M, g.lieDerivRiemann04 cov V x = f x • g.riemannTensor cov x := Iff.rfl
@[simp, grind =] theorem isCurvatureInheritance04_iff
    (V : Π x : M, TangentSpace I x) (f : M → ℝ) :
    IsCurvatureInheritance04 g cov V f ↔
      ∀ x : M, g.lieDerivRiemann04 cov V x = f x • g.riemannTensor cov x := Iff.rfl

/-- `(0, 4)` curvature collineation along `V`: `𝓛_V R = 0` everywhere on `M`. -/
def IsCurvatureCollineation04 (V : Π x : M, TangentSpace I x) : Prop :=
  ∀ x : M, g.lieDerivRiemann04 cov V x = 0
theorem isCurvatureCollineation04_def (V : Π x : M, TangentSpace I x) :
    IsCurvatureCollineation04 g cov V ↔ ∀ x : M, g.lieDerivRiemann04 cov V x = 0 := Iff.rfl
@[simp, grind =] theorem isCurvatureCollineation04_iff (V : Π x : M, TangentSpace I x) :
    IsCurvatureCollineation04 g cov V ↔ ∀ x : M, g.lieDerivRiemann04 cov V x = 0 := Iff.rfl

/-- `(0, 4)` curvature collineations match `(0, 4)` curvature inheritances of factor `0`. -/
theorem isCurvatureCollineation04_iff_isCurvatureInheritance04_zero
    (V : Π x : M, TangentSpace I x) :
    IsCurvatureCollineation04 g cov V ↔ IsCurvatureInheritance04 g cov V 0 := by
  simp [isCurvatureCollineation04_iff, isCurvatureInheritance04_iff]

end ExplicitMetricCov

/-- Every `(0, 4)` curvature inheritance is a generalized `(0, 4)` curvature inheritance with
vanishing Kulkarni–Nomizu coefficients `f₁ = f₂ = f₃ = 0`. -/
theorem IsCurvatureInheritance04.isGeneralizedCurvatureInheritance04
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    (h : IsCurvatureInheritance04 g cov V f) :
    IsGeneralizedCurvatureInheritance04 g cov V f 0 0 0 := by
  rw [isGeneralizedCurvatureInheritance04_iff]; intro x
  simp [(isCurvatureInheritance04_iff g cov V f).mp h x]

end Inheritance04

/-! ### 2. Coordinate Derivative Helpers, Killing Vector Fields, and Non-Killing Witnesses -/

private lemma mdiffAt_pgmCoordVec (i : Fin 4) (x : pgmOpen) : MDiffAt (T% (pgmCoordVec i)) x :=
  (contMDiff_pgmCoordVec i x).mdifferentiableAt (by simp)
private lemma mdiffAt_const_smul_pgmCoordVec (c : ℝ) (i : Fin 4) (x : pgmOpen) :
    MDiffAt (T% (c • pgmCoordVec i)) x :=
  (mdifferentiableAt_const (I := 𝓘(ℝ, PgmModel)) (c := c)).smul_section (mdiffAt_pgmCoordVec i x)
private lemma mvfderiv_comp_scalar {g : pgmOpen → ℝ} (hg : ContMDiff 𝓘(ℝ, PgmModel) 𝓘(ℝ) ∞ g)
    (f : ℝ → ℝ) {f' : ℝ} (x : pgmOpen) (hf : HasDerivAt f f' (g x))
    (u : TangentSpace 𝓘(ℝ, PgmModel) x) :
    mvfderiv 𝓘(ℝ, PgmModel) (fun y ↦ f (g y)) x u = mvfderiv 𝓘(ℝ, PgmModel) g x u * f' := by
  rw [mvfderiv_apply_eq_mfderiv_apply, show (fun y ↦ f (g y)) = f ∘ g from rfl,
    mfderiv_comp x hf.differentiableAt.mdifferentiableAt ((hg x).mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, ← mvfderiv_apply_eq_mfderiv_apply (f := f),
    mvfderiv_eq_fderiv, hf.hasFDerivAt.fderiv]
  have hmv : mfderiv 𝓘(ℝ, PgmModel) 𝓘(ℝ) g x u =
      (NormedSpace.fromTangentSpace (g x)).symm (mvfderiv 𝓘(ℝ, PgmModel) g x u) := by
    apply (NormedSpace.fromTangentSpace (g x)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, ← mvfderiv_apply_eq_mfderiv_apply]; rfl
  rw [hmv]; rfl
private lemma mvfderiv_pgmR_sq (c : Fin 4) (x : pgmOpen) :
    mvfderiv 𝓘(ℝ, PgmModel) (fun y ↦ pgmR y ^ 2) x (pgmCoordVec c x) =
      if c = 1 then 2 * pgmR x else 0 := by
  rw [mvfderiv_comp_scalar contMDiff_pgmR (· ^ 2) x (by simpa using hasDerivAt_pow 2 (pgmR x)),
    mvfderiv_pgmR]; split_ifs <;> ring
private lemma mvfderiv_sin_pgmTheta_sq (c : Fin 4) (x : pgmOpen) :
    mvfderiv 𝓘(ℝ, PgmModel) (fun y ↦ Real.sin (pgmTheta y) ^ 2) x (pgmCoordVec c x) =
      if c = 2 then Real.sin (2 * pgmTheta x) else 0 := by
  rw [mvfderiv_comp_scalar contMDiff_pgmTheta (fun θ ↦ Real.sin θ ^ 2) x
    ((Real.hasDerivAt_sin (pgmTheta x)).pow 2), mvfderiv_pgmTheta, Real.sin_two_mul]
  split_ifs <;> ring
private lemma mvfderiv_pgmR_sq_mul_sin_sq (c : Fin 4) (x : pgmOpen) :
    mvfderiv 𝓘(ℝ, PgmModel) (fun y ↦ pgmR y ^ 2 * Real.sin (pgmTheta y) ^ 2) x
        (pgmCoordVec c x) =
      if c = 1 then 2 * pgmR x * Real.sin (pgmTheta x) ^ 2
      else if c = 2 then pgmR x ^ 2 * Real.sin (2 * pgmTheta x) else 0 := by
  have hf1 : MDiffAt (fun y : pgmOpen ↦ pgmR y ^ 2) x :=
    ((contMDiff_pgmR.pow 2) x).mdifferentiableAt (by simp)
  have hf2 : MDiffAt (fun y : pgmOpen ↦ Real.sin (pgmTheta y) ^ 2) x :=
    (((Real.contDiff_sin.contMDiff.comp contMDiff_pgmTheta).pow 2) x).mdifferentiableAt (by simp)
  rw [show (fun y ↦ pgmR y ^ 2 * Real.sin (pgmTheta y) ^ 2) =
      (fun y ↦ pgmR y ^ 2) * (fun y ↦ Real.sin (pgmTheta y) ^ 2) from rfl,
    mvfderiv_mul hf1 hf2, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    mvfderiv_pgmR_sq, mvfderiv_sin_pgmTheta_sq, smul_eq_mul, smul_eq_mul]
  fin_cases c <;> simp; ring
private lemma lieDerivMetric_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (k i j : Fin 4) (x : pgmOpen) :
    (pgmMetric α hα).lieDerivMetric (pgmMetric α hα).leviCivitaConnection (pgmCoordVec k) x
        (pgmCoordVec i x) (pgmCoordVec j x) =
      if i = 2 ∧ j = 2 then (if k = 1 then 2 * pgmR x else 0)
      else if i = 3 ∧ j = 3 then
        (if k = 1 then 2 * pgmR x * Real.sin (pgmTheta x) ^ 2
         else if k = 2 then pgmR x ^ 2 * Real.sin (2 * pgmTheta x) else 0)
      else 0 := by
  rw [(pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.lieDerivMetric_eq_mvfderiv
    (mdiffAt_pgmCoordVec k x) (mdiffAt_pgmCoordVec i x) (mdiffAt_pgmCoordVec j x)]
  simp only [mlieBracket_pgmCoordVec, Pi.zero_apply, map_zero, _root_.zero_apply, sub_zero]
  by_cases hij : i = j
  · subst hij; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceEq, and_self, ↓reduceIte]
    · rw [show (fun y ↦ pgmMetric α hα y (pgmCoordVec 0 y) (pgmCoordVec 0 y)) = fun _ ↦ -1 from
        funext fun y ↦ by simp only [pgmMetric_pgmCoordVec, ↓reduceIte]; rfl,
        mvfderiv_const]; rfl
    · rw [show (fun y ↦ pgmMetric α hα y (pgmCoordVec 1 y) (pgmCoordVec 1 y)) =
        fun _ ↦ 1 / α ^ 2 from funext fun y ↦ by
        simp only [pgmMetric_pgmCoordVec, ↓reduceIte]; rfl, mvfderiv_const]; rfl
    · rw [show (fun y ↦ pgmMetric α hα y (pgmCoordVec 2 y) (pgmCoordVec 2 y)) =
        fun y ↦ pgmR y ^ 2 from funext fun y ↦ by
        simp only [pgmMetric_pgmCoordVec, ↓reduceIte]; rfl, mvfderiv_pgmR_sq]
    · rw [show (fun y ↦ pgmMetric α hα y (pgmCoordVec 3 y) (pgmCoordVec 3 y)) =
        fun y ↦ pgmR y ^ 2 * Real.sin (pgmTheta y) ^ 2 from funext fun y ↦ by
        simp only [pgmMetric_pgmCoordVec, ↓reduceIte]; rfl, mvfderiv_pgmR_sq_mul_sin_sq]
  · rw [show (fun y ↦ pgmMetric α hα y (pgmCoordVec i y) (pgmCoordVec j y)) = fun _ ↦ 0 from
      funext fun y ↦ by simp only [pgmMetric_pgmCoordVec, hij, ↓reduceIte],
      mvfderiv_const, _root_.zero_apply]; fin_cases i <;> fin_cases j <;> simp at hij ⊢
private lemma isKillingField_pgmT_or_Phi (α : ℝ) (hα : α ≠ 0) {k : Fin 4} (hk : k = 0 ∨ k = 3) :
    (pgmMetric α hα).IsKillingField (pgmMetric α hα).leviCivitaConnection (pgmCoordVec k) := by
  rw [ContMDiffNondegenerateMetric.isKillingField_iff]; intro x
  apply (pgmCoordBasis x).ext; intro i; apply (pgmCoordBasis x).ext; intro j
  rcases hk with rfl | rfl <;> simp only [pgmCoordBasis_apply, lieDerivMetric_pgmCoordVec,
    Fin.reduceEq, ↓reduceIte, ite_self, LinearMap.zero_apply]

/-- The temporal field `∂_t = pgmCoordVec 0` is a Killing field of `pgmMetric α hα`. -/
theorem isKillingField_pgmT (α : ℝ) (hα : α ≠ 0) :
    (pgmMetric α hα).IsKillingField (pgmMetric α hα).leviCivitaConnection (pgmCoordVec 0) :=
  isKillingField_pgmT_or_Phi α hα (Or.inl rfl)

/-- The azimuthal field `∂_φ = pgmCoordVec 3` is a Killing field of `pgmMetric α hα`. -/
theorem isKillingField_pgmPhi (α : ℝ) (hα : α ≠ 0) :
    (pgmMetric α hα).IsKillingField (pgmMetric α hα).leviCivitaConnection (pgmCoordVec 3) :=
  isKillingField_pgmT_or_Phi α hα (Or.inr rfl)

/-- Every constant linear combination `c₁ • ∂_t + c₂ • ∂_φ` is a Killing field. -/
theorem isKillingField_linear_comb_pgmT_pgmPhi (α : ℝ) (hα : α ≠ 0) (c₁ c₂ : ℝ) :
    (pgmMetric α hα).IsKillingField (pgmMetric α hα).leviCivitaConnection
      (c₁ • pgmCoordVec 0 + c₂ • pgmCoordVec 3) :=
  (isKillingField_pgmT α hα).linear_comb (isKillingField_pgmPhi α hα)
    (fun x ↦ mdiffAt_pgmCoordVec 0 x) (fun x ↦ mdiffAt_pgmCoordVec 3 x) c₁ c₂

/-- The radial field `∂_r = pgmCoordVec 1` is not a Killing field of `pgmMetric α hα`. -/
theorem not_isKillingField_pgmR (α : ℝ) (hα : α ≠ 0) :
    ¬ (pgmMetric α hα).IsKillingField (pgmMetric α hα).leviCivitaConnection (pgmCoordVec 1) := by
  intro hK
  have hK0 := (ContMDiffNondegenerateMetric.isKillingField_iff _ _ _).mp hK pgmEquatorialPt
  have h0 := congr($(hK0) (pgmCoordVec 2 pgmEquatorialPt) (pgmCoordVec 2 pgmEquatorialPt))
  simp only [lieDerivMetric_pgmCoordVec, ↓reduceIte, pgmR_equatorialPt, mul_one,
    LinearMap.zero_apply] at h0; norm_num at h0

/-- The polar field `∂_θ = pgmCoordVec 2` is not a Killing field of `pgmMetric α hα`. -/
theorem not_isKillingField_pgmTheta (α : ℝ) (hα : α ≠ 0) :
    ¬ (pgmMetric α hα).IsKillingField (pgmMetric α hα).leviCivitaConnection (pgmCoordVec 2) := by
  intro hK
  have h0 := congr($((ContMDiffNondegenerateMetric.isKillingField_iff _ _ _).mp hK pgmMidLatPt)
    (pgmCoordVec 3 pgmMidLatPt) (pgmCoordVec 3 pgmMidLatPt))
  simp only [lieDerivMetric_pgmCoordVec, Fin.reduceEq, and_self, ↓reduceIte, pgmR_midLatPt,
    one_pow, sin_two_mul_pgmTheta_midLatPt, mul_one, LinearMap.zero_apply] at h0; norm_num at h0

/-- No nontrivial constant linear combination `c₁ • ∂_r + c₂ • ∂_θ` is a Killing field. -/
theorem not_isKillingField_linear_comb_pgmR_pgmTheta (α : ℝ) (hα : α ≠ 0) {c₁ c₂ : ℝ}
    (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    ¬ (pgmMetric α hα).IsKillingField (pgmMetric α hα).leviCivitaConnection
      (c₁ • pgmCoordVec 1 + c₂ • pgmCoordVec 2) := by
  intro hK
  have hL := (ContMDiffNondegenerateMetric.isKillingField_iff _ _ _).mp hK pgmMidLatPt
  have hadd := (pgmMetric α hα).lieDerivMetric_add (pgmMetric α hα).leviCivitaConnection
    (mdiffAt_const_smul_pgmCoordVec c₁ 1 pgmMidLatPt)
    (mdiffAt_const_smul_pgmCoordVec c₂ 2 pgmMidLatPt)
  rw [(pgmMetric α hα).lieDerivMetric_smul_const _ c₁ (mdiffAt_pgmCoordVec 1 pgmMidLatPt),
    (pgmMetric α hα).lieDerivMetric_smul_const _ c₂ (mdiffAt_pgmCoordVec 2 pgmMidLatPt)] at hadd
  have h22 := congr($(hL) (pgmCoordVec 2 pgmMidLatPt) (pgmCoordVec 2 pgmMidLatPt))
  have h33 := congr($(hL) (pgmCoordVec 3 pgmMidLatPt) (pgmCoordVec 3 pgmMidLatPt))
  rw [hadd] at h22 h33
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
    lieDerivMetric_pgmCoordVec, and_self, Fin.reduceEq, ↓reduceIte, pgmR_midLatPt, mul_one,
    mul_zero, add_zero] at h22
  have hc1 : c₁ = 0 := by linarith
  simp only [hc1, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, zero_mul, zero_add,
    LinearMap.zero_apply, lieDerivMetric_pgmCoordVec, Fin.reduceEq, and_self, ↓reduceIte,
    pgmR_midLatPt, one_pow, sin_two_mul_pgmTheta_midLatPt, mul_one] at h33
  exact hc.elim (fun h ↦ h hc1) (fun h ↦ h h33)

/-! ### 3. `(1, 3)` Curvature & Ricci Collineations and Non-Inheritance along `∂_θ` -/

/-- For `α ≠ 0` and `α² ≠ 1`, `R̃(∂_θ, ∂_φ) ∂_θ` has `0` along `∂_θ` (rather than `-(1 - α²)`)
and `-(1 - α²)` along `∂_φ`, pinpointing the upper-index typo `R̃^3_{334}` for `R̃^4_{334}`. -/
theorem curvatureTensor_pgmCoordVec_two_three_two_ne_eq51 {α : ℝ} (hα : α ≠ 0)
    (hα1 : α ^ 2 ≠ 1) (x : pgmOpen) :
    pgmCoordForm 2 x ((pgmMetric α hα).leviCivitaConnection.curvatureTensor x
        (pgmCoordVec 2 x) (pgmCoordVec 3 x) (pgmCoordVec 2 x)) = 0 ∧
      pgmCoordForm 2 x ((pgmMetric α hα).leviCivitaConnection.curvatureTensor x
        (pgmCoordVec 2 x) (pgmCoordVec 3 x) (pgmCoordVec 2 x)) ≠ -(1 - α ^ 2) ∧
      pgmCoordForm 3 x ((pgmMetric α hα).leviCivitaConnection.curvatureTensor x
        (pgmCoordVec 2 x) (pgmCoordVec 3 x) (pgmCoordVec 2 x)) = -(1 - α ^ 2) := by
  rw [curvatureTensor_pgmCoordVec_two_three_two]; refine ⟨by simp, ?_, by simp⟩
  simp only [map_smul, pgmCoordForm_pgmCoordVec, Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_zero]
  intro h; exact hα1 (by linarith)

private lemma pgmProj1_coord_eq_zero {a : Fin 4} (ha2 : a ≠ 2) (ha3 : a ≠ 3) (x : pgmOpen) :
    pgmProj1 x (pgmCoordVec a x) = 0 := by
  simp [pgmProj1_apply, pgmCoordForm_pgmCoordVec, ha2.symm, ha3.symm]
private lemma pgmMetric_pgmProj1_coord_eq_zero (x : pgmOpen)
    {u : TangentSpace 𝓘(ℝ, PgmModel) x} {c : Fin 4} (hc2 : c ≠ 2) (hc3 : c ≠ 3)
    (α : ℝ) (hα : α ≠ 0) : pgmMetric α hα x (pgmProj1 x u) (pgmCoordVec c x) = 0 := by
  rw [pgmMetric_pgmProj1_comm, pgmProj1_coord_eq_zero hc2 hc3, map_zero]
private lemma curvatureOperator_pgmCoordVec (α : ℝ) (hα : α ≠ 0) (a b c : Fin 4) :
    (pgmMetric α hα).leviCivitaConnection.curvatureOperator
        (pgmCoordVec a) (pgmCoordVec b) (pgmCoordVec c) =
      if a = 2 ∧ b = 3 ∧ c = 3 then
        (fun y : pgmOpen ↦ (1 - α ^ 2) * Real.sin (pgmTheta y) ^ 2) • pgmCoordVec 2
      else if a = 3 ∧ b = 2 ∧ c = 3 then
        (fun y : pgmOpen ↦ (-(1 - α ^ 2)) * Real.sin (pgmTheta y) ^ 2) • pgmCoordVec 2
      else if a = 2 ∧ b = 3 ∧ c = 2 then (fun _ : pgmOpen ↦ -(1 - α ^ 2)) • pgmCoordVec 3
      else if a = 3 ∧ b = 2 ∧ c = 2 then (fun _ : pgmOpen ↦ 1 - α ^ 2) • pgmCoordVec 3
      else 0 := by
  funext y
  rw [← (pgmMetric α hα).leviCivitaConnection.curvatureTensor_apply y
    (contMDiff_pgmCoordVec a) (contMDiff_pgmCoordVec b) (contMDiff_pgmCoordVec c)]
  by_cases ha : a = 2 ∨ a = 3
  · by_cases hb : b = 2 ∨ b = 3
    · by_cases hc : c = 2 ∨ c = 3
      · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
          first
            | (simp [CovariantDerivative.curvatureTensor_self]; done)
            | (rw [curvatureTensor_pgmCoordVec_two_three_two]; simp)
            | (rw [curvatureTensor_pgmCoordVec_two_three_three]; simp)
            | (rw [CovariantDerivative.curvatureTensor_antisymm, LinearMap.neg_apply,
                curvatureTensor_pgmCoordVec_two_three_two]
               simp only [Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte, and_false, and_true,
                 Pi.smul_apply']
               rw [← neg_smul]; congr 1; ring)
            | (rw [CovariantDerivative.curvatureTensor_antisymm, LinearMap.neg_apply,
                curvatureTensor_pgmCoordVec_two_three_three]
               simp only [Fin.isValue, Fin.reduceEq, and_true, and_self, ↓reduceIte,
                 Pi.smul_apply']
               rw [← neg_smul]; congr 1; ring)
      · obtain ⟨hc2, hc3⟩ := not_or.mp hc
        rw [curvatureTensor_pgmMetric_eq, LinearMap.smul_apply,
          LinearMap.BilinForm.wedgeEndo_apply, ContinuousLinearMap.toBilinForm_apply,
          ContinuousLinearMap.toBilinForm_apply, pgmMetric_pgmProj1_coord_eq_zero y hc2 hc3,
          pgmMetric_pgmProj1_coord_eq_zero y hc2 hc3, zero_smul, zero_smul, sub_self, smul_zero]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hc2, hc3]
    · obtain ⟨hb2, hb3⟩ := not_or.mp hb
      rw [curvatureTensor_pgmMetric_eq, LinearMap.smul_apply, LinearMap.BilinForm.wedgeEndo_apply,
        ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        pgmProj1_coord_eq_zero hb2 hb3, map_zero, _root_.zero_apply, zero_smul, smul_zero,
        sub_zero, smul_zero]; rcases ha with rfl | rfl <;> simp [hb2, hb3]
  · obtain ⟨ha2, ha3⟩ := not_or.mp ha
    rw [curvatureTensor_pgmMetric_eq, LinearMap.smul_apply, LinearMap.BilinForm.wedgeEndo_apply,
      ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      pgmProj1_coord_eq_zero ha2 ha3, map_zero, _root_.zero_apply, zero_smul, smul_zero, zero_sub,
      neg_zero, smul_zero]; simp [ha2, ha3]
private lemma mlieBracket_pgmCoordVec_smul_sin_sq (s : ℝ) (k : Fin 4) (x : pgmOpen) :
    mlieBracket 𝓘(ℝ, PgmModel) (pgmCoordVec k)
        ((fun y : pgmOpen ↦ s * Real.sin (pgmTheta y) ^ 2) • pgmCoordVec 2) x =
      (if k = 2 then s * Real.sin (2 * pgmTheta x) else 0) • pgmCoordVec 2 x := by
  have hf : MDifferentiableAt 𝓘(ℝ, PgmModel) 𝓘(ℝ)
      (fun y : pgmOpen ↦ s * Real.sin (pgmTheta y) ^ 2) x :=
    ((contMDiff_const.mul ((Real.contDiff_sin.contMDiff.comp contMDiff_pgmTheta).pow 2))
      x).mdifferentiableAt (by simp)
  rw [VectorField.mlieBracket_smul_right hf (mdiffAt_pgmCoordVec 2 x), mlieBracket_pgmCoordVec,
    Pi.zero_apply, smul_zero, add_zero,
    show (fun y : pgmOpen ↦ s * Real.sin (pgmTheta y) ^ 2) =
      s • (fun y : pgmOpen ↦ Real.sin (pgmTheta y) ^ 2) from rfl,
    TauCeti.mvfderiv_const_smul_field, smul_apply, mvfderiv_sin_pgmTheta_sq, smul_eq_mul]
  split_ifs <;> simp [mul_zero]
private lemma mlieBracket_const_smul_pgmCoordVec (c : ℝ) (k i : Fin 4) (x : pgmOpen) :
    mlieBracket 𝓘(ℝ, PgmModel) (pgmCoordVec k) ((fun _ : pgmOpen ↦ c) • pgmCoordVec i) x =
      0 := by
  rw [show ((fun _ : pgmOpen ↦ c) • pgmCoordVec i) = c • pgmCoordVec i from rfl,
    VectorField.mlieBracket_const_smul_right (mdiffAt_pgmCoordVec i x),
    mlieBracket_pgmCoordVec, Pi.zero_apply, smul_zero]
private lemma lieDeriv13Curvature_pgmCoordVec_eval (α : ℝ) (hα : α ≠ 0) (k a b c : Fin 4)
    (x : pgmOpen) :
    (pgmMetric α hα).leviCivitaConnection.lieDeriv13Curvature (pgmCoordVec k) x
        (pgmCoordVec a x) (pgmCoordVec b x) (pgmCoordVec c x) =
      if k = 2 then
        (if a = 2 ∧ b = 3 ∧ c = 3 then
          ((1 - α ^ 2) * Real.sin (2 * pgmTheta x)) • pgmCoordVec 2 x
        else if a = 3 ∧ b = 2 ∧ c = 3 then
          -((1 - α ^ 2) * Real.sin (2 * pgmTheta x)) • pgmCoordVec 2 x
        else 0)
      else 0 := by
  rw [(pgmMetric α hα).leviCivitaConnection.lieDeriv13Curvature_eq_mlieBracket
      (pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.torsion
      (contMDiff_pgmCoordVec k) (contMDiff_pgmCoordVec a) (contMDiff_pgmCoordVec b)
      (contMDiff_pgmCoordVec c) x]
  simp only [mlieBracket_pgmCoordVec, Pi.zero_apply, map_zero, LinearMap.zero_apply, sub_zero]
  rw [curvatureOperator_pgmCoordVec]
  by_cases h1 : a = 2 ∧ b = 3 ∧ c = 3
  · simp only [ite_eq_left h1, mlieBracket_pgmCoordVec_smul_sin_sq]
    split_ifs <;> first | rfl | exact zero_smul ℝ _
  · by_cases h2 : a = 3 ∧ b = 2 ∧ c = 3
    · simp only [ite_eq_right h1, ite_eq_left h2, mlieBracket_pgmCoordVec_smul_sin_sq]
      split_ifs <;> first | (rw [neg_mul, neg_smul]) | exact zero_smul ℝ _
    · simp only [ite_eq_right h1, ite_eq_right h2, ite_self]
      split_ifs <;> first | exact mlieBracket_const_smul_pgmCoordVec _ _ 3 x | simp

/-- The `(1, 3)` curvature Lie derivative along `∂_r = pgmCoordVec 1` vanishes identically. -/
theorem lieDeriv13Curvature_pgmR_eq_zero (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα).leviCivitaConnection.lieDeriv13Curvature (pgmCoordVec 1) x = 0 := by
  apply (pgmCoordBasis x).ext; intro a; apply (pgmCoordBasis x).ext; intro b
  apply (pgmCoordBasis x).ext; intro c
  simp only [pgmCoordBasis_apply, lieDeriv13Curvature_pgmCoordVec_eval, Fin.reduceEq, ↓reduceIte,
    LinearMap.zero_apply]

/-- The radial field `∂_r = pgmCoordVec 1` is a `(1, 3)` curvature collineation. -/
theorem isCurvatureCollineation13_pgmR (α : ℝ) (hα : α ≠ 0) :
    (pgmMetric α hα).leviCivitaConnection.IsCurvatureCollineation13 (pgmCoordVec 1) :=
  (CovariantDerivative.isCurvatureCollineation13_iff _ _).mpr
    (lieDeriv13Curvature_pgmR_eq_zero α hα)

/-- By Duggal's contraction theorem, `∂_r = pgmCoordVec 1` is a Ricci collineation. -/
theorem isRicciCollineation_pgmR (α : ℝ) (hα : α ≠ 0) :
    (pgmMetric α hα).leviCivitaConnection.IsRicciCollineation (pgmCoordVec 1) :=
  (isCurvatureCollineation13_pgmR α hα).isRicciCollineation

/-- Along `∂_θ = pgmCoordVec 2`, `(𝓛_{∂_θ} R̃)(∂_θ, ∂_φ) ∂_φ = (1 - α²) sin(2θ) ∂_θ`. -/
theorem lieDeriv13Curvature_pgmTheta_two_three_three (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα).leviCivitaConnection.lieDeriv13Curvature (pgmCoordVec 2) x
        (pgmCoordVec 2 x) (pgmCoordVec 3 x) (pgmCoordVec 3 x) =
      ((1 - α ^ 2) * Real.sin (2 * pgmTheta x)) • pgmCoordVec 2 x := by
  simp only [lieDeriv13Curvature_pgmCoordVec_eval, ↓reduceIte, and_self]

/-- Along `∂_θ = pgmCoordVec 2`, `(𝓛_{∂_θ} R̃)(∂_φ, ∂_θ) ∂_φ = -(1 - α²) sin(2θ) ∂_θ`. -/
theorem lieDeriv13Curvature_pgmTheta_three_two_three (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα).leviCivitaConnection.lieDeriv13Curvature (pgmCoordVec 2) x
        (pgmCoordVec 3 x) (pgmCoordVec 2 x) (pgmCoordVec 3 x) =
      -((1 - α ^ 2) * Real.sin (2 * pgmTheta x)) • pgmCoordVec 2 x := by
  simp only [lieDeriv13Curvature_pgmCoordVec_eval, ↓reduceIte, Fin.reduceEq, and_self, false_and]

/-- Along `∂_θ = pgmCoordVec 2`, `(𝓛_{∂_θ} R̃)(∂_θ, ∂_φ) ∂_θ = 0`. -/
theorem lieDeriv13Curvature_pgmTheta_two_three_two (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα).leviCivitaConnection.lieDeriv13Curvature (pgmCoordVec 2) x
        (pgmCoordVec 2 x) (pgmCoordVec 3 x) (pgmCoordVec 2 x) = 0 := by
  simp only [lieDeriv13Curvature_pgmCoordVec_eval, ↓reduceIte, Fin.reduceEq, and_false]
private lemma lieDeriv02_ricci_pgmTheta_coord (α : ℝ) (hα : α ≠ 0) (i j : Fin 4) (x : pgmOpen) :
    (pgmMetric α hα).leviCivitaConnection.lieDeriv02 (pgmCoordVec 2)
        (fun y ↦ ((pgmMetric α hα).leviCivitaConnection.ricciTensor y).toContinuousBilinearMap)
        x (pgmCoordVec i x) (pgmCoordVec j x) =
      if i = 3 ∧ j = 3 then (1 - α ^ 2) * Real.sin (2 * pgmTheta x) else 0 := by
  rw [← (pgmMetric α hα).leviCivitaConnection.trace_lieDeriv13Curvature (pgmCoordVec 2) x,
    LinearMap.trace_eq_matrix_trace ℝ (pgmCoordBasis x), Matrix.trace, Fin.sum_univ_four]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.flip_apply,
    pgmCoordBasis_apply, pgmCoordBasis_repr_apply, lieDeriv13Curvature_pgmCoordVec_eval,
    ↓reduceIte]
  fin_cases i <;> fin_cases j <;> simp [pgmCoordForm_pgmCoordVec, Fin.reduceEq]

/-- Along `∂_θ = pgmCoordVec 2`, `(𝓛_{∂_θ} S)(∂_φ, ∂_φ) = (1 - α²) sin(2θ)`. -/
theorem lieDeriv02_ricci_pgmTheta_three_three (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα).leviCivitaConnection.lieDeriv02 (pgmCoordVec 2)
        (fun y ↦ ((pgmMetric α hα).leviCivitaConnection.ricciTensor y).toContinuousBilinearMap)
        x (pgmCoordVec 3 x) (pgmCoordVec 3 x) = (1 - α ^ 2) * Real.sin (2 * pgmTheta x) := by
  simp only [lieDeriv02_ricci_pgmTheta_coord, and_self, ↓reduceIte]

/-- At `pgmMidLatPt` (`α² ≠ 1`), `(𝓛_{∂_θ} S)(∂_φ, ∂_φ) ≠ -(1 - α²) sin(2θ)`. -/
theorem lieDeriv02_ricci_pgmTheta_three_three_ne_eq53 {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    (pgmMetric α hα).leviCivitaConnection.lieDeriv02 (pgmCoordVec 2)
        (fun y ↦ ((pgmMetric α hα).leviCivitaConnection.ricciTensor y).toContinuousBilinearMap)
        pgmMidLatPt (pgmCoordVec 3 pgmMidLatPt) (pgmCoordVec 3 pgmMidLatPt) ≠
      -(1 - α ^ 2) * Real.sin (2 * pgmTheta pgmMidLatPt) := by
  rw [lieDeriv02_ricci_pgmTheta_three_three, sin_two_mul_pgmTheta_midLatPt]
  intro heq; exact hα1 (by linarith)

/-- For `α² ≠ 1`, `∂_θ = pgmCoordVec 2` admits no `(1, 3)` curvature inheritance factor `f`. -/
theorem not_exists_isCurvatureInheritance13_pgmTheta {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    ¬ ∃ f, (pgmMetric α hα).leviCivitaConnection.IsCurvatureInheritance13 (pgmCoordVec 2) f := by
  rintro ⟨f, hf⟩
  have hL := ((pgmMetric α hα).leviCivitaConnection.isCurvatureInheritance13_iff _ f).mp
    hf pgmMidLatPt
  have h1c := congrArg (pgmCoordForm 3 pgmMidLatPt) (congr($(hL)
    (pgmCoordVec 2 pgmMidLatPt) (pgmCoordVec 3 pgmMidLatPt) (pgmCoordVec 2 pgmMidLatPt)))
  rw [lieDeriv13Curvature_pgmTheta_two_three_two, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, curvatureTensor_pgmCoordVec_two_three_two] at h1c
  simp only [map_zero, map_smul, pgmCoordForm_pgmCoordVec, ↓reduceIte, smul_eq_mul,
    mul_one] at h1c
  have hf0 : f pgmMidLatPt = 0 := (mul_eq_zero.mp (by linarith :
    f pgmMidLatPt * (1 - α ^ 2) = 0)).resolve_right (sub_ne_zero.mpr hα1.symm)
  have h2c := congrArg (pgmCoordForm 2 pgmMidLatPt) (congr($(hL)
    (pgmCoordVec 2 pgmMidLatPt) (pgmCoordVec 3 pgmMidLatPt) (pgmCoordVec 3 pgmMidLatPt)))
  rw [lieDeriv13Curvature_pgmTheta_two_three_three, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, hf0, zero_smul] at h2c
  simp only [map_smul, pgmCoordForm_pgmCoordVec, ↓reduceIte, smul_eq_mul, mul_one, map_zero,
    sin_two_mul_pgmTheta_midLatPt] at h2c; exact hα1 (by linarith)

/-- For `α² ≠ 1`, `∂_θ = pgmCoordVec 2` is not a `(1, 3)` curvature collineation. -/
theorem not_isCurvatureCollineation13_pgmTheta {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    ¬ (pgmMetric α hα).leviCivitaConnection.IsCurvatureCollineation13 (pgmCoordVec 2) := fun hCC ↦
  not_exists_isCurvatureInheritance13_pgmTheta hα hα1
    ⟨0, (CovariantDerivative.isCurvatureCollineation13_iff_isCurvatureInheritance13_zero _ _).mp
      hCC⟩

/-- For `α² ≠ 1`, `∂_θ = pgmCoordVec 2` admits no Ricci inheritance factor `f`. -/
theorem not_exists_isRicciInheritance_pgmTheta {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    ¬ ∃ f, (pgmMetric α hα).leviCivitaConnection.IsRicciInheritance (pgmCoordVec 2) f := by
  rintro ⟨f, hf⟩
  have hL := ((pgmMetric α hα).leviCivitaConnection.isRicciInheritance_iff _ f).mp hf pgmMidLatPt
  have h22 := congr($(hL) (pgmCoordVec 2 pgmMidLatPt) (pgmCoordVec 2 pgmMidLatPt))
  simp only [lieDeriv02_ricci_pgmTheta_coord, Fin.reduceEq, and_self, ↓reduceIte,
    LinearMap.smul_apply, ricciTensor_pgmCoordVec_two_two, smul_eq_mul] at h22
  have hf0 : f pgmMidLatPt = 0 :=
    (mul_eq_zero.mp h22.symm).resolve_right (sub_ne_zero.mpr hα1.symm)
  have h33 := congr($(hL) (pgmCoordVec 3 pgmMidLatPt) (pgmCoordVec 3 pgmMidLatPt))
  simp only [lieDeriv02_ricci_pgmTheta_three_three, sin_two_mul_pgmTheta_midLatPt, mul_one,
    hf0, zero_smul, LinearMap.zero_apply] at h33; exact hα1 (by linarith)

/-- For `α² ≠ 1`, `∂_θ = pgmCoordVec 2` is not a Ricci collineation. -/
theorem not_isRicciCollineation_pgmTheta {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    ¬ (pgmMetric α hα).leviCivitaConnection.IsRicciCollineation (pgmCoordVec 2) := fun hRC ↦
  not_exists_isRicciInheritance_pgmTheta hα hα1
    ⟨0, (CovariantDerivative.isRicciCollineation_iff_isRicciInheritance_zero _ _).mp hRC⟩

/-! ### 4. `(0, 4)` Curvature Inheritance, Symmetries, and `(1, 3)` vs `(0, 4)` Inequivalence -/

private def pgmRiemCoeff (a b c d : Fin 4) : ℝ :=
  if (a = 2 ∧ b = 3 ∧ c = 2 ∧ d = 3) ∨ (a = 3 ∧ b = 2 ∧ c = 3 ∧ d = 2) then 1
  else if (a = 2 ∧ b = 3 ∧ c = 3 ∧ d = 2) ∨ (a = 3 ∧ b = 2 ∧ c = 2 ∧ d = 3) then -1
  else 0
private lemma riemannTensor_pgmCoordVec_eq_coeff (α : ℝ) (hα : α ≠ 0) (a b c d : Fin 4)
    (y : pgmOpen) :
    (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection y
        (pgmCoordVec a y) (pgmCoordVec b y) (pgmCoordVec c y) (pgmCoordVec d y) =
      pgmRiemCoeff a b c d * (-(1 - α ^ 2) * pgmR y ^ 2 * Real.sin (pgmTheta y) ^ 2) := by
  rw [ContMDiffNondegenerateMetric.riemannTensor_apply,
    (pgmMetric α hα).leviCivitaConnection.curvatureTensor_apply y
      (contMDiff_pgmCoordVec a) (contMDiff_pgmCoordVec b) (contMDiff_pgmCoordVec c),
    curvatureOperator_pgmCoordVec]
  split_ifs with h1 h2 h3 h4
  · obtain ⟨rfl, rfl, rfl⟩ := h1; simp only [pgmRiemCoeff]; fin_cases d <;> simp; ring
  · obtain ⟨rfl, rfl, rfl⟩ := h2; simp only [pgmRiemCoeff]; fin_cases d <;> simp; ring
  · obtain ⟨rfl, rfl, rfl⟩ := h3; simp only [pgmRiemCoeff]; fin_cases d <;> simp; ring
  · obtain ⟨rfl, rfl, rfl⟩ := h4; simp only [pgmRiemCoeff]; fin_cases d <;> simp; ring
  · have hc1 : ¬((a = 2 ∧ b = 3 ∧ c = 2 ∧ d = 3) ∨ (a = 3 ∧ b = 2 ∧ c = 3 ∧ d = 2)) := by tauto
    have hc2 : ¬((a = 2 ∧ b = 3 ∧ c = 3 ∧ d = 2) ∨ (a = 3 ∧ b = 2 ∧ c = 2 ∧ d = 3)) := by tauto
    simp only [Pi.zero_apply, map_zero, _root_.zero_apply, pgmRiemCoeff, hc1, hc2, ↓reduceIte,
      zero_mul]
private lemma lieDerivRiemann04_pgmCoordVec_coord (α : ℝ) (hα : α ≠ 0) (k a b c d : Fin 4)
    (x : pgmOpen) :
    (pgmMetric α hα).lieDerivRiemann04 (pgmMetric α hα).leviCivitaConnection
        (pgmCoordVec k) x (pgmCoordVec a x) (pgmCoordVec b x) (pgmCoordVec c x)
        (pgmCoordVec d x) =
      pgmRiemCoeff a b c d * (-(1 - α ^ 2)) * mvfderiv 𝓘(ℝ, PgmModel)
        (fun y : pgmOpen ↦ pgmR y ^ 2 * Real.sin (pgmTheta y) ^ 2) x (pgmCoordVec k x) := by
  rw [(pgmMetric α hα).isLeviCivitaConnection_leviCivitaConnection.lieDerivRiemann04_eq_mvfderiv
    (contMDiff_pgmCoordVec k) (contMDiff_pgmCoordVec a) (contMDiff_pgmCoordVec b)
    (contMDiff_pgmCoordVec c) (contMDiff_pgmCoordVec d) x]
  simp only [mlieBracket_pgmCoordVec, Pi.zero_apply, map_zero, LinearMap.zero_apply, sub_zero]
  rw [show (fun y ↦ (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection y
      (pgmCoordVec a y) (pgmCoordVec b y) (pgmCoordVec c y) (pgmCoordVec d y)) =
      (pgmRiemCoeff a b c d * -(1 - α ^ 2)) •
        (fun y : pgmOpen ↦ pgmR y ^ 2 * Real.sin (pgmTheta y) ^ 2) from
      funext fun y ↦ by rw [riemannTensor_pgmCoordVec_eq_coeff]; simp [Pi.smul_apply]; ring,
    TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul]

/-- Along `∂_r = pgmCoordVec 1`, `𝓛_{∂_r} R = (2 / r) • R`. -/
theorem lieDerivRiemann04_pgmR (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα).lieDerivRiemann04 (pgmMetric α hα).leviCivitaConnection (pgmCoordVec 1) x =
      (2 / pgmR x) • (pgmMetric α hα).riemannTensor
        (pgmMetric α hα).leviCivitaConnection x := by
  apply (pgmCoordBasis x).ext; intro a; apply (pgmCoordBasis x).ext; intro b
  apply (pgmCoordBasis x).ext; intro c; apply (pgmCoordBasis x).ext; intro d
  simp only [pgmCoordBasis_apply, lieDerivRiemann04_pgmCoordVec_coord,
    mvfderiv_pgmR_sq_mul_sin_sq, ↓reduceIte, LinearMap.smul_apply,
    riemannTensor_pgmCoordVec_eq_coeff, smul_eq_mul]; field_simp [pgmR_ne_zero x]

/-- Along `∂_r = pgmCoordVec 1`, `(𝓛_{∂_r} R)(∂_θ, ∂_φ, ∂_θ, ∂_φ) = -2 (1 - α²) r sin² θ`. -/
theorem lieDerivRiemann04_pgmR_two_three (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα).lieDerivRiemann04 (pgmMetric α hα).leviCivitaConnection (pgmCoordVec 1) x
        (pgmCoordVec 2 x) (pgmCoordVec 3 x) (pgmCoordVec 2 x) (pgmCoordVec 3 x) =
      -2 * (1 - α ^ 2) * pgmR x * Real.sin (pgmTheta x) ^ 2 := by
  rw [lieDerivRiemann04_pgmR, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul, riemannTensor_pgmCoordVec_two_three]
  field_simp [pgmR_ne_zero x]

/-- The radial field `∂_r = pgmCoordVec 1` generates `(0, 4)` curvature inheritance `2 / r`. -/
theorem isCurvatureInheritance04_pgmR (α : ℝ) (hα : α ≠ 0) :
    IsCurvatureInheritance04 (pgmMetric α hα) (pgmMetric α hα).leviCivitaConnection
      (pgmCoordVec 1) (fun x ↦ 2 / pgmR x) :=
  (isCurvatureInheritance04_iff _ _ _ _).mpr (lieDerivRiemann04_pgmR α hα)

/-- The radial field `∂_r` has generalized `(0, 4)` inheritance `(2 / r, 0, 0, 0)`. -/
theorem isGeneralizedCurvatureInheritance04_pgmR (α : ℝ) (hα : α ≠ 0) :
    IsGeneralizedCurvatureInheritance04 (pgmMetric α hα) (pgmMetric α hα).leviCivitaConnection
      (pgmCoordVec 1) (fun x ↦ 2 / pgmR x) 0 0 0 :=
  (isCurvatureInheritance04_pgmR α hα).isGeneralizedCurvatureInheritance04

/-- For `α² ≠ 1`, `∂_r = pgmCoordVec 1` is not a `(0, 4)` curvature collineation. -/
theorem not_isCurvatureCollineation04_pgmR {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    ¬ IsCurvatureCollineation04 (pgmMetric α hα) (pgmMetric α hα).leviCivitaConnection
      (pgmCoordVec 1) := by
  intro hCC
  have h0 := congr($((isCurvatureCollineation04_iff _ _ _).mp hCC pgmEquatorialPt)
    (pgmCoordVec 2 pgmEquatorialPt) (pgmCoordVec 3 pgmEquatorialPt)
    (pgmCoordVec 2 pgmEquatorialPt) (pgmCoordVec 3 pgmEquatorialPt))
  rw [lieDerivRiemann04_pgmR_two_three, pgmR_equatorialPt, sin_pgmTheta_equatorialPt] at h0
  simp only [LinearMap.zero_apply] at h0; exact hα1 (by linarith)

/-- Along `∂_θ = pgmCoordVec 2`, `𝓛_{∂_θ} R = (2 cot θ) • R`. -/
theorem lieDerivRiemann04_pgmTheta (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα).lieDerivRiemann04 (pgmMetric α hα).leviCivitaConnection (pgmCoordVec 2) x =
      (2 * pgmCot x) • (pgmMetric α hα).riemannTensor
        (pgmMetric α hα).leviCivitaConnection x := by
  apply (pgmCoordBasis x).ext; intro a; apply (pgmCoordBasis x).ext; intro b
  apply (pgmCoordBasis x).ext; intro c; apply (pgmCoordBasis x).ext; intro d
  simp only [pgmCoordBasis_apply, lieDerivRiemann04_pgmCoordVec_coord,
    mvfderiv_pgmR_sq_mul_sin_sq, Fin.reduceEq, ↓reduceIte, LinearMap.smul_apply,
    riemannTensor_pgmCoordVec_eq_coeff, smul_eq_mul, pgmCot_def, Real.sin_two_mul]
  field_simp [sin_pgmTheta_ne_zero x]

/-- Along `∂_θ = pgmCoordVec 2`, `(𝓛_{∂_θ} R)(∂_θ, ∂_φ, ∂_θ, ∂_φ) = -(1 - α²) r² sin(2θ)`. -/
theorem lieDerivRiemann04_pgmTheta_two_three (α : ℝ) (hα : α ≠ 0) (x : pgmOpen) :
    (pgmMetric α hα).lieDerivRiemann04 (pgmMetric α hα).leviCivitaConnection (pgmCoordVec 2) x
        (pgmCoordVec 2 x) (pgmCoordVec 3 x) (pgmCoordVec 2 x) (pgmCoordVec 3 x) =
      -(1 - α ^ 2) * pgmR x ^ 2 * Real.sin (2 * pgmTheta x) := by
  rw [lieDerivRiemann04_pgmTheta, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, riemannTensor_pgmCoordVec_two_three,
    pgmCot_def, Real.sin_two_mul]; field_simp [sin_pgmTheta_ne_zero x]

/-- The polar field `∂_θ = pgmCoordVec 2` generates `(0, 4)` curvature inheritance `2 cot θ`. -/
theorem isCurvatureInheritance04_pgmTheta (α : ℝ) (hα : α ≠ 0) :
    IsCurvatureInheritance04 (pgmMetric α hα) (pgmMetric α hα).leviCivitaConnection
      (pgmCoordVec 2) (fun x ↦ 2 * pgmCot x) :=
  (isCurvatureInheritance04_iff _ _ _ _).mpr (lieDerivRiemann04_pgmTheta α hα)

/-- The polar field `∂_θ` has generalized `(0, 4)` inheritance `(2 cot θ, 0, 0, 0)`. -/
theorem isGeneralizedCurvatureInheritance04_pgmTheta (α : ℝ) (hα : α ≠ 0) :
    IsGeneralizedCurvatureInheritance04 (pgmMetric α hα) (pgmMetric α hα).leviCivitaConnection
      (pgmCoordVec 2) (fun x ↦ 2 * pgmCot x) 0 0 0 :=
  (isCurvatureInheritance04_pgmTheta α hα).isGeneralizedCurvatureInheritance04

/-- For `V = lam • ∂_r + mu • ∂_θ`, `𝓛_V R = (2 (lam + mu r cot θ) / r) • R`. -/
theorem lieDerivRiemann04_linear_comb_pgmR_pgmTheta (α : ℝ) (hα : α ≠ 0) (lam mu : ℝ)
    (x : pgmOpen) :
    (pgmMetric α hα).lieDerivRiemann04 (pgmMetric α hα).leviCivitaConnection
        (lam • pgmCoordVec 1 + mu • pgmCoordVec 2) x =
      (2 * (lam + mu * pgmR x * pgmCot x) / pgmR x) •
        (pgmMetric α hα).riemannTensor (pgmMetric α hα).leviCivitaConnection x := by
  rw [(pgmMetric α hα).lieDerivRiemann04_add _ (mdiffAt_const_smul_pgmCoordVec lam 1 x)
      (mdiffAt_const_smul_pgmCoordVec mu 2 x),
    (pgmMetric α hα).lieDerivRiemann04_smul_const _ lam (mdiffAt_pgmCoordVec 1 x),
    (pgmMetric α hα).lieDerivRiemann04_smul_const _ mu (mdiffAt_pgmCoordVec 2 x),
    lieDerivRiemann04_pgmR, lieDerivRiemann04_pgmTheta, smul_smul, smul_smul, ← add_smul]
  congr 1; field_simp [pgmR_ne_zero x]

/-- Component value `(𝓛_V R)(∂_θ, ∂_φ, ∂_θ, ∂_φ)` for `V = lam • ∂_r + mu • ∂_θ`. -/
theorem lieDerivRiemann04_linear_comb_pgmR_pgmTheta_two_three (α : ℝ) (hα : α ≠ 0)
    (lam mu : ℝ) (x : pgmOpen) :
    (pgmMetric α hα).lieDerivRiemann04 (pgmMetric α hα).leviCivitaConnection
        (lam • pgmCoordVec 1 + mu • pgmCoordVec 2) x
        (pgmCoordVec 2 x) (pgmCoordVec 3 x) (pgmCoordVec 2 x) (pgmCoordVec 3 x) =
      -2 * (1 - α ^ 2) * pgmR x * Real.sin (pgmTheta x) *
        (mu * pgmR x * Real.cos (pgmTheta x) + lam * Real.sin (pgmTheta x)) := by
  rw [lieDerivRiemann04_linear_comb_pgmR_pgmTheta, LinearMap.smul_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, riemannTensor_pgmCoordVec_two_three,
    pgmCot_def]; field_simp [pgmR_ne_zero x, sin_pgmTheta_ne_zero x]; ring

/-- `lam • ∂_r + mu • ∂_θ` generates `(0, 4)` curvature inheritance `2 (lam + mu r cot θ) / r`. -/
theorem isCurvatureInheritance04_linear_comb_pgmR_pgmTheta (α : ℝ) (hα : α ≠ 0) (lam mu : ℝ) :
    IsCurvatureInheritance04 (pgmMetric α hα) (pgmMetric α hα).leviCivitaConnection
      (lam • pgmCoordVec 1 + mu • pgmCoordVec 2)
      (fun x ↦ 2 * (lam + mu * pgmR x * pgmCot x) / pgmR x) :=
  (isCurvatureInheritance04_iff _ _ _ _).mpr
    (lieDerivRiemann04_linear_comb_pgmR_pgmTheta α hα lam mu)

/-- Generalized `(0, 4)` inheritance `(2(lam + mu r cot θ)/r, 0, 0, 0)` for `lam ∂_r + mu ∂_θ`. -/
theorem isGeneralizedCurvatureInheritance04_linear_comb_pgmR_pgmTheta (α : ℝ) (hα : α ≠ 0)
    (lam mu : ℝ) :
    IsGeneralizedCurvatureInheritance04 (pgmMetric α hα) (pgmMetric α hα).leviCivitaConnection
      (lam • pgmCoordVec 1 + mu • pgmCoordVec 2)
      (fun x ↦ 2 * (lam + mu * pgmR x * pgmCot x) / pgmR x) 0 0 0 :=
  IsCurvatureInheritance04.isGeneralizedCurvatureInheritance04
    (isCurvatureInheritance04_linear_comb_pgmR_pgmTheta α hα lam mu)

/-- Summary of Killing motions, `(1, 3)` collineations, and `(0, 4)` curvature inheritances. -/
theorem pgmSymmetryProperties (α : ℝ) (hα : α ≠ 0) (lam mu : ℝ) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    g.IsKillingField cov (pgmCoordVec 0) ∧ g.IsKillingField cov (pgmCoordVec 3) ∧
      g.IsKillingField cov (lam • pgmCoordVec 0 + mu • pgmCoordVec 3) ∧
      cov.IsCurvatureCollineation13 (pgmCoordVec 1) ∧ cov.IsRicciCollineation (pgmCoordVec 1) ∧
      IsCurvatureInheritance04 g cov (pgmCoordVec 1) (fun x ↦ 2 / pgmR x) ∧
      IsCurvatureInheritance04 g cov (pgmCoordVec 2) (fun x ↦ 2 * pgmCot x) ∧
      IsCurvatureInheritance04 g cov (lam • pgmCoordVec 1 + mu • pgmCoordVec 2)
        (fun x ↦ 2 * (lam + mu * pgmR x * pgmCot x) / pgmR x) :=
  ⟨isKillingField_pgmT α hα, isKillingField_pgmPhi α hα,
    isKillingField_linear_comb_pgmT_pgmPhi α hα lam mu, isCurvatureCollineation13_pgmR α hα,
    isRicciCollineation_pgmR α hα, isCurvatureInheritance04_pgmR α hα,
    isCurvatureInheritance04_pgmTheta α hα,
    isCurvatureInheritance04_linear_comb_pgmR_pgmTheta α hα lam mu⟩

/-- Inequivalence of `(1, 3)` and `(0, 4)` curvature inheritance/collineation for `α² ≠ 1`:
`∂_r` is `(1, 3)` CC and `(0, 4)` CI (¬`(0, 4)` CC); `∂_θ` is `(0, 4)` CI, no `(1, 3)`/Ricci. -/
theorem curvatureInheritance_13_vs_04_inequivalent {α : ℝ} (hα : α ≠ 0) (hα1 : α ^ 2 ≠ 1) :
    let g := pgmMetric α hα
    let cov := g.leviCivitaConnection
    (cov.IsCurvatureCollineation13 (pgmCoordVec 1) ∧
      cov.IsCurvatureInheritance13 (pgmCoordVec 1) 0 ∧ cov.IsRicciCollineation (pgmCoordVec 1) ∧
      IsCurvatureInheritance04 g cov (pgmCoordVec 1) (fun x ↦ 2 / pgmR x) ∧
      ¬ IsCurvatureCollineation04 g cov (pgmCoordVec 1)) ∧
    (IsCurvatureInheritance04 g cov (pgmCoordVec 2) (fun x ↦ 2 * pgmCot x) ∧
      ¬ cov.IsCurvatureCollineation13 (pgmCoordVec 2) ∧
      (¬ ∃ f, cov.IsCurvatureInheritance13 (pgmCoordVec 2) f) ∧
      ¬ cov.IsRicciCollineation (pgmCoordVec 2) ∧
      (¬ ∃ f, cov.IsRicciInheritance (pgmCoordVec 2) f)) :=
  ⟨⟨isCurvatureCollineation13_pgmR α hα,
      (CovariantDerivative.isCurvatureCollineation13_iff_isCurvatureInheritance13_zero _ _).mp
        (isCurvatureCollineation13_pgmR α hα), isRicciCollineation_pgmR α hα,
      isCurvatureInheritance04_pgmR α hα, not_isCurvatureCollineation04_pgmR hα hα1⟩,
    ⟨isCurvatureInheritance04_pgmTheta α hα, not_isCurvatureCollineation13_pgmTheta hα hα1,
      not_exists_isCurvatureInheritance13_pgmTheta hα hα1,
      not_isRicciCollineation_pgmTheta hα hα1, not_exists_isRicciInheritance_pgmTheta hα hα1⟩⟩

end
end Papers.arxiv_2301_04897
