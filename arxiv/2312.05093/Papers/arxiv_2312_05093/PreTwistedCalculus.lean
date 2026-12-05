module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Homero G. Díaz-Marín, Elifalet
   López-González, Osvaldo Osuna, "Potentials for solenoidal fields using the three-dimensional
   ${\varphi}$-harmonic cyclic algebra", arXiv:2312.05093, https://arxiv.org/abs/2312.05093.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Homero G. Díaz-Marín, Elifalet López-González, Osvaldo Osuna.
Title: "Potentials for solenoidal fields using the three-dimensional φ-harmonic cyclic algebra",
arXiv:2312.05093 (v1), https://arxiv.org/abs/2312.05093.
Copyright © 2023 Homero G. Díaz-Marín, Elifalet López-González, Osvaldo Osuna.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties of any kind (see Section 5, Disclaimer of Warranties, of CC BY 4.0).
Adaptation notice: This Lean 4 formalization is an AI-generated mathematical adaptation of the
source preprint; changes were made to express definitions, statements, and proofs in Lean 4.
Non-endorsement notice: Nothing in this adaptation constitutes or implies endorsement by the
original authors or licensors.
-/

public import PaperLib.Analysis.Calculus.CurvilinearCoordinate.Pullback
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Three-Dimensional Vector Calculus and Pre-Twisted `φ𝔸`-Differentiability

Three-dimensional Euclidean vector calculus (gradient, divergence, curl, solenoidal/lamellar
fields, coordinate Laplacian bridge, and Poincaré harmonic scalar potential on convex open sets)
and pre-twisted `φ𝔸`-differentiability, higher-order `φ𝔸`-derivatives, `φ𝔸`-function families, and
pre-twisted Cauchy–Riemann equations from Homero G. Díaz-Marín, Elifalet López-González, and
Osvaldo Osuna, *"Potentials for solenoidal fields using the three-dimensional φ-harmonic cyclic
algebra"* (`arXiv:2312.05093v1`). Algebraic rules avoid `[NormedCommRing A]` so 3D algebras
equipped with the Euclidean `L²` norm apply directly.

## Main declarations

* `Papers.arxiv_2312_05093.Euclid3`, `Papers.arxiv_2312_05093.vecPartialDeriv`,
  `Papers.arxiv_2312_05093.directionalDeriv`, `Papers.arxiv_2312_05093.grad3D`,
  `Papers.arxiv_2312_05093.curl3D`, `Papers.arxiv_2312_05093.IsSolenoidalLamellarOn`.
* `Papers.arxiv_2312_05093.laplacian_eq_sum_vecPartialDeriv`,
  `Papers.arxiv_2312_05093.laplacian_euclid3_apply`, `Papers.arxiv_2312_05093.curl3D_grad3D`,
  `Papers.arxiv_2312_05093.divergence_grad3D`, `Papers.arxiv_2312_05093.poincarePotential`,
  `Papers.arxiv_2312_05093.grad3D_poincarePotential`,
  `Papers.arxiv_2312_05093.harmonicOnNhd_poincarePotential`,
  `Papers.arxiv_2312_05093.laplacian_poincarePotential_eq_zero`.
* `Papers.arxiv_2312_05093.HasPreTwistedDerivAt`,
  `Papers.arxiv_2312_05093.HasPreTwistedDerivOn`,
  `Papers.arxiv_2312_05093.IsPreTwistedDiffOn`,
  `Papers.arxiv_2312_05093.HasIteratedPreTwistedDerivOn`,
  `Papers.arxiv_2312_05093.preTwistedPoly`, `Papers.arxiv_2312_05093.preTwistedRat`,
  `Papers.arxiv_2312_05093.expA`, `Papers.arxiv_2312_05093.cosA`,
  `Papers.arxiv_2312_05093.sinA`, `Papers.arxiv_2312_05093.coshA`,
  `Papers.arxiv_2312_05093.sinhA`, `Papers.arxiv_2312_05093.preTwistedExp`,
  `Papers.arxiv_2312_05093.preTwistedCos`, `Papers.arxiv_2312_05093.preTwistedSin`,
  `Papers.arxiv_2312_05093.preTwistedCosh`, `Papers.arxiv_2312_05093.preTwistedSinh`,
  `Papers.arxiv_2312_05093.exists_preTwisted_chain_rule_counterexample`.
* `Papers.arxiv_2312_05093.SatisfiesPreTwistedCR`,
  `Papers.arxiv_2312_05093.exists_hasPreTwistedDerivAt_iff_satisfiesPreTwistedCR`,
  `Papers.arxiv_2312_05093.vecPartialDeriv_one_one_of_const_fderiv`,
  `Papers.arxiv_2312_05093.second_vecPartialDeriv_system_of_const_fderiv`,
  `Papers.arxiv_2312_05093.laplacian_eq_zero_of_sum_sq_eq_zero`.

## Source correspondence & errata

* `main.tex` (`arXiv:2312.05093v1`): Introduction
  `\eqref{eq:harmonic-vf}`–`\eqref{eq:solenoid-vf}`, `\eqref{pde1}`, Remark `\label{rmk:22}`;
  Subsection 1.2 `\label{solutions}`, `\eqref{dif:pre:algs}`, `\eqref{Apolynomial:function}`,
  `\eqref{Pret-CR-EQs}`, `\eqref{fpd:x:y:z}`, `\eqref{sp:xx:xy:yy:lineal}` (lines 840–920).
* Erratum in `\eqref{sp:xx:xy:yy:lineal}` (lines 914–915): prints `\varphi_x^2` in `\mathbf F_{yy}`
  instead of `\varphi_y^2`; repaired in `vecPartialDeriv_one_one_of_const_fderiv`,
  `second_vecPartialDeriv_system_of_const_fderiv`, and `vecPartialDeriv_one_one_of_affine`.
* Formalization note (lines 865–882, 895–898): polynomial/rational products and power-series
  families (`exp`, `cos`, `sin`, `cosh`, `sinh`) use `[FiniteDimensional ℝ A]`, and the converse of
  `\eqref{Pret-CR-EQs}` holds whenever `1 ∈ Set.range (fderiv ℝ φ q)`.
-/

public section

open Asymptotics Filter InnerProductSpace Interval Laplacian MeasureTheory PaperLib Topology
open scoped ContDiff ENNReal RealInnerProductSpace

namespace Papers.arxiv_2312_05093

/-! ### Three-dimensional Euclidean vector calculus -/

/-- Three-dimensional Euclidean coordinate space `ℝ³ = EuclideanSpace ℝ (Fin 3)`. -/
abbrev Euclid3 := EuclideanSpace ℝ (Fin 3)

section VectorDerivatives

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- First-order partial derivative `∂_i F(q)` along the `i`-th standard basis vector. -/
noncomputable def vecPartialDeriv (i : Fin 3) (F : Euclid3 → E) (q : Euclid3) : E :=
  TauCeti.coordinateDeriv [i] F q

theorem vecPartialDeriv_def (i : Fin 3) (F : Euclid3 → E) (q : Euclid3) :
    vecPartialDeriv i F q = TauCeti.coordinateDeriv [i] F q := (rfl)

/-- Directional derivative `D_v F(q) = dF_q(v)` of `F : Euclid3 → E` along `v : Euclid3`. -/
noncomputable def directionalDeriv (v : Euclid3) (F : Euclid3 → E) (q : Euclid3) : E :=
  fderiv ℝ F q v

theorem directionalDeriv_def (v : Euclid3) (F : Euclid3 → E) (q : Euclid3) :
    directionalDeriv v F q = fderiv ℝ F q v := (rfl)

theorem vecPartialDeriv_eq_fderiv (i : Fin 3) (F : Euclid3 → E) (q : Euclid3) :
    vecPartialDeriv i F q = fderiv ℝ F q (EuclideanSpace.single i 1) := by
  rw [vecPartialDeriv_def, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

@[simp, grind =] theorem directionalDeriv_single (i : Fin 3) (F : Euclid3 → E) (q : Euclid3) :
    directionalDeriv (EuclideanSpace.single i 1) F q = vecPartialDeriv i F q :=
  (vecPartialDeriv_eq_fderiv i F q).symm

theorem vecPartialDeriv_real_eq_partialDeriv (i : Fin 3) (Φ : Euclid3 → ℝ) (q : Euclid3) :
    vecPartialDeriv i Φ q = Curvilinear.partialDeriv i Φ q := by
  rw [vecPartialDeriv_eq_fderiv, Curvilinear.partialDeriv_eq_fderiv]

@[simp] theorem vecPartialDeriv_const (i : Fin 3) (c : E) (q : Euclid3) :
    vecPartialDeriv i (fun _ ↦ c) q = 0 := by simp [vecPartialDeriv_eq_fderiv]

@[simp] theorem directionalDeriv_const (v : Euclid3) (c : E) (q : Euclid3) :
    directionalDeriv v (fun _ ↦ c) q = 0 := by simp [directionalDeriv_def]

@[simp] theorem vecPartialDeriv_neg (i : Fin 3) (F : Euclid3 → E) (q : Euclid3) :
    vecPartialDeriv i (fun p ↦ -F p) q = -vecPartialDeriv i F q := by
  simp [vecPartialDeriv_eq_fderiv]

@[simp] theorem directionalDeriv_neg (v : Euclid3) (F : Euclid3 → E) (q : Euclid3) :
    directionalDeriv v (fun p ↦ -F p) q = -directionalDeriv v F q := by simp [directionalDeriv_def]

@[simp] theorem vecPartialDeriv_const_smul (i : Fin 3) (c : ℝ) (F : Euclid3 → E) (q : Euclid3) :
    vecPartialDeriv i (fun p ↦ c • F p) q = c • vecPartialDeriv i F q :=
  congrFun (TauCeti.coordinateDeriv_const_smul [i] F c) q

@[simp] theorem directionalDeriv_const_smul (v : Euclid3) (c : ℝ) (F : Euclid3 → E) (q : Euclid3) :
    directionalDeriv v (fun p ↦ c • F p) q = c • directionalDeriv v F q := by
  rw [directionalDeriv_def, directionalDeriv_def]; change fderiv ℝ (c • F) q v = _
  simp only [fderiv_const_smul_field, Pi.smul_apply, smul_apply]

theorem vecPartialDeriv_add {F G : Euclid3 → E} {q : Euclid3}
    (hF : DifferentiableAt ℝ F q) (hG : DifferentiableAt ℝ G q) (i : Fin 3) :
    vecPartialDeriv i (fun p ↦ F p + G p) q = vecPartialDeriv i F q + vecPartialDeriv i G q := by
  simp [vecPartialDeriv_eq_fderiv, fderiv_fun_add hF hG]

theorem vecPartialDeriv_sub {F G : Euclid3 → E} {q : Euclid3}
    (hF : DifferentiableAt ℝ F q) (hG : DifferentiableAt ℝ G q) (i : Fin 3) :
    vecPartialDeriv i (fun p ↦ F p - G p) q = vecPartialDeriv i F q - vecPartialDeriv i G q := by
  simp [vecPartialDeriv_eq_fderiv, fderiv_fun_sub hF hG]

theorem directionalDeriv_add {F G : Euclid3 → E} {q : Euclid3}
    (hF : DifferentiableAt ℝ F q) (hG : DifferentiableAt ℝ G q) (v : Euclid3) :
    directionalDeriv v (fun p ↦ F p + G p) q = directionalDeriv v F q + directionalDeriv v G q := by
  simp [directionalDeriv_def, fderiv_fun_add hF hG]

theorem directionalDeriv_sub {F G : Euclid3 → E} {q : Euclid3}
    (hF : DifferentiableAt ℝ F q) (hG : DifferentiableAt ℝ G q) (v : Euclid3) :
    directionalDeriv v (fun p ↦ F p - G p) q = directionalDeriv v F q - directionalDeriv v G q := by
  simp [directionalDeriv_def, fderiv_fun_sub hF hG]

@[simp] theorem vecPartialDeriv_clm_apply (i : Fin 3) (L : Euclid3 →L[ℝ] E) (q : Euclid3) :
    vecPartialDeriv i L q = L (EuclideanSpace.single i 1) := by simp [vecPartialDeriv_eq_fderiv]

@[simp] theorem directionalDeriv_clm_apply (v : Euclid3) (L : Euclid3 →L[ℝ] E) (q : Euclid3) :
    directionalDeriv v L q = L v := by simp [directionalDeriv_def]

theorem vecPartialDeriv_clm_comp (L : E →L[ℝ] F) {G : Euclid3 → E} {q : Euclid3}
    (hG : DifferentiableAt ℝ G q) (i : Fin 3) :
    vecPartialDeriv i (fun p ↦ L (G p)) q = L (vecPartialDeriv i G q) := by
  simpa [vecPartialDeriv_eq_fderiv, Function.comp_def] using
    congrArg (· (EuclideanSpace.single i 1)) (L.hasFDerivAt.comp q hG.hasFDerivAt).fderiv

theorem directionalDeriv_clm_comp (L : E →L[ℝ] F) {G : Euclid3 → E} {q : Euclid3}
    (hG : DifferentiableAt ℝ G q) (v : Euclid3) :
    directionalDeriv v (fun p ↦ L (G p)) q = L (directionalDeriv v G q) := by
  simpa [directionalDeriv_def, Function.comp_def] using
    congrArg (· v) (L.hasFDerivAt.comp q hG.hasFDerivAt).fderiv

theorem vecPartialDeriv_congr_eventuallyEq {F G : Euclid3 → E} {q : Euclid3}
    (h : F =ᶠ[𝓝 q] G) (i : Fin 3) : vecPartialDeriv i F q = vecPartialDeriv i G q := by
  rw [vecPartialDeriv_eq_fderiv, vecPartialDeriv_eq_fderiv, h.fderiv_eq]

theorem fderiv_apply_eq_sum_vecPartialDeriv (F : Euclid3 → E) (q v : Euclid3) :
    fderiv ℝ F q v = ∑ i : Fin 3, v i • vecPartialDeriv i F q := by
  rw [(fderiv ℝ F q).apply_eq_sum_single v]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [vecPartialDeriv_eq_fderiv]

theorem vecPartialDeriv_euclid3_apply {V : Euclid3 → Euclid3} {q : Euclid3}
    (hV : DifferentiableAt ℝ V q) (i j : Fin 3) :
    (vecPartialDeriv i V q) j = Curvilinear.partialDeriv i (fun p ↦ V p j) q := by
  simpa [vecPartialDeriv_real_eq_partialDeriv] using
    (vecPartialDeriv_clm_comp (EuclideanSpace.proj j) hV i).symm

end VectorDerivatives

/-! ### Gradient, curl, solenoidal/lamellar fields, and coordinate Laplacian bridge -/

/-- Three-dimensional Euclidean gradient `∇Φ(q) = (∂₀Φ(q), ∂₁Φ(q), ∂₂Φ(q))` in `Euclid3`. -/
noncomputable def grad3D (Φ : Euclid3 → ℝ) (q : Euclid3) : Euclid3 :=
  WithLp.toLp 2 fun i : Fin 3 ↦ Curvilinear.partialDeriv i Φ q

theorem grad3D_def (Φ : Euclid3 → ℝ) (q : Euclid3) :
    grad3D Φ q = WithLp.toLp 2 fun i : Fin 3 ↦ Curvilinear.partialDeriv i Φ q := (rfl)

@[simp, grind =] theorem grad3D_apply (Φ : Euclid3 → ℝ) (q : Euclid3) (i : Fin 3) :
    grad3D Φ q i = Curvilinear.partialDeriv i Φ q := (rfl)

/-- Three-dimensional Euclidean curl `curl V(q)` on `Euclid3`. -/
noncomputable def curl3D (V : Euclid3 → Euclid3) (q : Euclid3) : Euclid3 :=
  WithLp.toLp 2
    ![Curvilinear.partialDeriv 1 (fun p ↦ V p 2) q - Curvilinear.partialDeriv 2 (fun p ↦ V p 1) q,
      Curvilinear.partialDeriv 2 (fun p ↦ V p 0) q - Curvilinear.partialDeriv 0 (fun p ↦ V p 2) q,
      Curvilinear.partialDeriv 0 (fun p ↦ V p 1) q - Curvilinear.partialDeriv 1 (fun p ↦ V p 0) q]

theorem curl3D_def (V : Euclid3 → Euclid3) (q : Euclid3) :
    curl3D V q = WithLp.toLp 2
      ![Curvilinear.partialDeriv 1 (fun p ↦ V p 2) q - Curvilinear.partialDeriv 2 (fun p ↦ V p 1) q,
        Curvilinear.partialDeriv 2 (fun p ↦ V p 0) q - Curvilinear.partialDeriv 0 (fun p ↦ V p 2) q,
        Curvilinear.partialDeriv 0 (fun p ↦ V p 1) q -
          Curvilinear.partialDeriv 1 (fun p ↦ V p 0) q] := (rfl)

@[simp, grind =] theorem curl3D_apply_zero (V : Euclid3 → Euclid3) (q : Euclid3) :
    curl3D V q 0 = Curvilinear.partialDeriv 1 (fun p ↦ V p 2) q -
      Curvilinear.partialDeriv 2 (fun p ↦ V p 1) q := (rfl)

@[simp, grind =] theorem curl3D_apply_one (V : Euclid3 → Euclid3) (q : Euclid3) :
    curl3D V q 1 = Curvilinear.partialDeriv 2 (fun p ↦ V p 0) q -
      Curvilinear.partialDeriv 0 (fun p ↦ V p 2) q := (rfl)

@[simp, grind =] theorem curl3D_apply_two (V : Euclid3 → Euclid3) (q : Euclid3) :
    curl3D V q 2 = Curvilinear.partialDeriv 0 (fun p ↦ V p 1) q -
      Curvilinear.partialDeriv 1 (fun p ↦ V p 0) q := (rfl)

/-- Solenoidal and lamellar (incompressible and irrotational) vector fields on `U`. -/
def IsSolenoidalLamellarOn (V : Euclid3 → Euclid3) (U : Set Euclid3) : Prop :=
  DifferentiableOn ℝ V U ∧
    ∀ q ∈ U, Curvilinear.divergence (fun i p ↦ V p i) q = 0 ∧ curl3D V q = 0

@[simp, grind =] theorem isSolenoidalLamellarOn_iff (V : Euclid3 → Euclid3) (U : Set Euclid3) :
    IsSolenoidalLamellarOn V U ↔ DifferentiableOn ℝ V U ∧
      ∀ q ∈ U, Curvilinear.divergence (fun i p ↦ V p i) q = 0 ∧ curl3D V q = 0 := Iff.rfl

/-- On `Euclid3`, `Laplacian.laplacian F q` of any `C²` map equals `∂₀²F(q) + ∂₁²F(q) + ∂₂²F(q)`. -/
theorem laplacian_eq_sum_vecPartialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Euclid3 → E} {q : Euclid3} (hF : ContDiffAt ℝ 2 F q) :
    Laplacian.laplacian F q = vecPartialDeriv 0 (vecPartialDeriv 0 F) q +
      vecPartialDeriv 1 (vecPartialDeriv 1 F) q + vecPartialDeriv 2 (vecPartialDeriv 2 F) q := by
  have hfd := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hfd,
    Fin.sum_univ_three]
  have hterm : ∀ i : Fin 3,
      fderiv ℝ (fun p ↦ fderiv ℝ F p (EuclideanSpace.basisFun (Fin 3) ℝ i)) q
        (EuclideanSpace.basisFun (Fin 3) ℝ i) = vecPartialDeriv i (vecPartialDeriv i F) q :=
    fun i ↦ by
      rw [EuclideanSpace.basisFun_apply, vecPartialDeriv_eq_fderiv]
      congr 2 with p; exact (vecPartialDeriv_eq_fderiv i F p).symm
  rw [hterm 0, hterm 1, hterm 2]

/-- The `i`-th coordinate of `Laplacian.laplacian V q` equals `Laplacian.laplacian (V · i) q`. -/
theorem laplacian_euclid3_apply {V : Euclid3 → Euclid3} {q : Euclid3}
    (hV : ContDiffAt ℝ 2 V q) (i : Fin 3) :
    (Laplacian.laplacian V q) i = Laplacian.laplacian (fun p ↦ V p i) q :=
  (hV.laplacian_CLM_comp_left (l := EuclideanSpace.proj i)).symm

/-- Every `C²` scalar potential `Φ : Euclid3 → ℝ` has `curl3D (grad3D Φ) q = 0`. -/
theorem curl3D_grad3D {Φ : Euclid3 → ℝ} {q : Euclid3} (hΦ : ContDiffAt ℝ 2 Φ q) :
    curl3D (grad3D Φ) q = 0 := by
  ext k; fin_cases k
  · exact sub_eq_zero.mpr (Curvilinear.partialDeriv_comm hΦ 1 2)
  · exact sub_eq_zero.mpr (Curvilinear.partialDeriv_comm hΦ 2 0)
  · exact sub_eq_zero.mpr (Curvilinear.partialDeriv_comm hΦ 0 1)

/-- For a `C²` scalar field `Φ`, the divergence of `grad3D Φ` equals `Laplacian.laplacian Φ q`. -/
theorem divergence_grad3D {Φ : Euclid3 → ℝ} {q : Euclid3} (hΦ : ContDiffAt ℝ 2 Φ q) :
    Curvilinear.divergence (fun i p ↦ grad3D Φ p i) q = Laplacian.laplacian Φ q := by
  rw [Curvilinear.divergence_def, Fin.sum_univ_three, laplacian_eq_sum_vecPartialDeriv hΦ]
  have hfun : ∀ i : Fin 3, (fun p ↦ grad3D Φ p i) = vecPartialDeriv i Φ := fun i ↦ by
    funext p; rw [grad3D_apply, vecPartialDeriv_real_eq_partialDeriv]
  rw [hfun 0, hfun 1, hfun 2]; simp only [vecPartialDeriv_real_eq_partialDeriv]

/-! ### Poincaré harmonic scalar potential on convex open domains -/

/-- Radial Poincaré line-integral scalar potential anchored at `q₀ : Euclid3`. -/
noncomputable def poincarePotential (V : Euclid3 → Euclid3) (q₀ q : Euclid3) : ℝ :=
  ∫ t in (0 : ℝ)..1, ⟪V (q₀ + t • (q - q₀)), q - q₀⟫_ℝ

theorem poincarePotential_def (V : Euclid3 → Euclid3) (q₀ q : Euclid3) :
    poincarePotential V q₀ q = ∫ t in (0 : ℝ)..1, ⟪V (q₀ + t • (q - q₀)), q - q₀⟫_ℝ := (rfl)

@[simp, grind =] theorem poincarePotential_self (V : Euclid3 → Euclid3) (q₀ : Euclid3) :
    poincarePotential V q₀ q₀ = 0 := by simp [poincarePotential_def]

private lemma curl3D_eq_zero_partialDeriv_comm {V : Euclid3 → Euclid3} {q : Euclid3}
    (hcurl : curl3D V q = 0) (i j : Fin 3) :
    Curvilinear.partialDeriv i (fun p ↦ V p j) q =
      Curvilinear.partialDeriv j (fun p ↦ V p i) q := by
  have h0 := congrArg (· 0) hcurl; have h1 := congrArg (· 1) hcurl; have h2 := congrArg (· 2) hcurl
  simp only [curl3D_apply_zero, curl3D_apply_one, curl3D_apply_two, PiLp.zero_apply] at h0 h1 h2
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- Vanishing curl at `q` makes `fderiv ℝ V q` self-adjoint for the Euclidean inner product. -/
theorem inner_fderiv_comm_of_curl3D_eq_zero {V : Euclid3 → Euclid3} {q : Euclid3}
    (hV : DifferentiableAt ℝ V q) (hcurl : curl3D V q = 0) (u v : Euclid3) :
    ⟪fderiv ℝ V q u, v⟫_ℝ = ⟪fderiv ℝ V q v, u⟫_ℝ := by
  have expand : ∀ a b : Euclid3, ⟪fderiv ℝ V q a, b⟫_ℝ =
      ∑ j : Fin 3, ∑ i : Fin 3, a i * b j * Curvilinear.partialDeriv i (fun p ↦ V p j) q := by
    intro a b; rw [EuclideanSpace.inner_eq_star_dotProduct, fderiv_apply_eq_sum_vecPartialDeriv]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hproj : (∑ i : Fin 3, a i • vecPartialDeriv i V q) j =
        ∑ i : Fin 3, (a i • vecPartialDeriv i V q) j := by
      change (EuclideanSpace.proj j) (∑ i : Fin 3, a i • vecPartialDeriv i V q) = _
      rw [map_sum]; rfl
    rw [hproj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul, vecPartialDeriv_euclid3_apply hV i j]; ring
  rw [expand u v, expand v u, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [curl3D_eq_zero_partialDeriv_comm hcurl i j]; ring

private lemma segment_mem_of_convex {U : Set Euclid3} (hU : Convex ℝ U) {q₀ p : Euclid3}
    (hq₀ : q₀ ∈ U) (hp : p ∈ U) {t : ℝ} (ht : t ∈ [[(0 : ℝ), 1]]) : q₀ + t • (p - q₀) ∈ U := by
  rw [Set.uIcc_of_le zero_le_one] at ht
  have heq : q₀ + t • (p - q₀) = (1 - t) • q₀ + t • p := by rw [sub_smul, one_smul, smul_sub]; abel
  rw [heq]; exact hU hq₀ hp (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private lemma contDiffOn_poincareIntegrand {n : ℕ∞} {V : Euclid3 → Euclid3} {U : Set Euclid3}
    (hU_conv : Convex ℝ U) {q₀ : Euclid3} (hq₀ : q₀ ∈ U) (hV : ContDiffOn ℝ n V U) :
    ContDiffOn ℝ n (Function.uncurry fun p (t : ℝ) ↦ ⟪V (q₀ + t • (p - q₀)), p - q₀⟫_ℝ)
      (U ×ˢ [[(0 : ℝ), 1]]) := by
  let γ : Euclid3 × ℝ → Euclid3 := fun pt ↦ q₀ + pt.2 • (pt.1 - q₀)
  have hγ : ContDiff ℝ n γ :=
    contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))
  have hmaps : Set.MapsTo γ (U ×ˢ [[(0 : ℝ), 1]]) U :=
    fun pt (hpt : pt ∈ U ×ˢ [[(0 : ℝ), 1]]) ↦ segment_mem_of_convex hU_conv hq₀ hpt.1 hpt.2
  exact (hV.comp hγ.contDiffOn hmaps).inner ℝ (contDiff_fst.sub contDiff_const).contDiffOn

private lemma fderiv_poincareSlice_apply {V : Euclid3 → Euclid3} {q₀ q : Euclid3} {t : ℝ}
    (hVt : DifferentiableAt ℝ V (q₀ + t • (q - q₀))) (w : Euclid3) :
    fderiv ℝ (fun p : Euclid3 ↦ ⟪V (q₀ + t • (p - q₀)), p - q₀⟫_ℝ) q w =
      ⟪V (q₀ + t • (q - q₀)), w⟫_ℝ + t * ⟪fderiv ℝ V (q₀ + t • (q - q₀)) w, q - q₀⟫_ℝ := by
  have hγ : HasFDerivAt (fun p : Euclid3 ↦ q₀ + t • (p - q₀))
      (t • ContinuousLinearMap.id ℝ Euclid3) q := by
    simpa using ((hasFDerivAt_id q).sub_const q₀).const_smul t |>.const_add q₀
  have hinner := (hVt.hasFDerivAt.comp q hγ).inner ℝ ((hasFDerivAt_id q).sub_const q₀)
  simpa [Function.comp_def, inner_smul_left] using congrArg (· w) hinner.fderiv

/-- **Poincaré gradient potential theorem on convex open domains**: if `U ⊆ ℝ³` is open and convex,
`q₀ ∈ U`, and `V : Euclid3 → Euclid3` is `C¹` on `U` with `curl3D V = 0` on `U`, then
`grad3D (poincarePotential V q₀) q = V q` for every `q ∈ U`. -/
theorem grad3D_poincarePotential {V : Euclid3 → Euclid3} {U : Set Euclid3}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {q₀ : Euclid3} (hq₀ : q₀ ∈ U)
    (hV : ContDiffOn ℝ 1 V U) (hcurl : ∀ p ∈ U, curl3D V p = 0) {q : Euclid3} (hq : q ∈ U) :
    grad3D (poincarePotential V q₀) q = V q := by
  let f : Euclid3 → ℝ → ℝ := fun p t ↦ ⟪V (q₀ + t • (p - q₀)), p - q₀⟫_ℝ
  have hmain := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (hU_open.mem_nhds hq) (contDiffOn_poincareIntegrand (n := 1) hU_conv hq₀ hV)
  have hγt_cont : Continuous fun t : ℝ ↦ q₀ + t • (q - q₀) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hγt_maps : Set.MapsTo (fun t : ℝ ↦ q₀ + t • (q - q₀)) [[(0 : ℝ), 1]] U :=
    fun t ht ↦ segment_mem_of_convex hU_conv hq₀ hq ht
  have hdV_cont := (hV.fderiv_of_isOpen hU_open (m := 0) (by norm_num)).continuousOn
  have hcoord_cont : ∀ j : Fin 3, ContinuousOn
      (fun t : ℝ ↦ fderiv ℝ (fun p ↦ f p t) q (EuclideanSpace.single j 1)) [[(0 : ℝ), 1]] := by
    intro j; let ej := EuclideanSpace.single j (1 : ℝ)
    have hc1 : ContinuousOn (fun t : ℝ ↦ ⟪V (q₀ + t • (q - q₀)), ej⟫_ℝ) [[(0 : ℝ), 1]] :=
      (hV.continuousOn.comp hγt_cont.continuousOn hγt_maps).inner continuousOn_const
    have hc2 : ContinuousOn
        (fun t : ℝ ↦ t * ⟪fderiv ℝ V (q₀ + t • (q - q₀)) ej, q - q₀⟫_ℝ) [[(0 : ℝ), 1]] :=
      continuousOn_id.mul
        (((hdV_cont.comp hγt_cont.continuousOn hγt_maps).clm_apply continuousOn_const).inner
          continuousOn_const)
    exact (hc1.add hc2).congr fun t ht ↦ fderiv_poincareSlice_apply
      ((hV.differentiableOn one_ne_zero _ (hγt_maps ht)).differentiableAt
        (hU_open.mem_nhds (hγt_maps ht))) ej
  have hf'_cont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (fun p ↦ f p t) q) [[(0 : ℝ), 1]] := by
    let hp := fun j : Fin 3 ↦ (hcoord_cont j).smul
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ))
        [[(0 : ℝ), 1]])
    refine ((hp 0).add (hp 1) |>.add (hp 2)).congr fun t _ ↦ ?_
    ext u; rw [(fderiv ℝ (fun p ↦ f p t) q).apply_eq_sum_single u, Fin.sum_univ_three]
    have hrhs : ∀ j : Fin 3,
        (((fun t : ℝ ↦ fderiv ℝ (fun p ↦ f p t) q (EuclideanSpace.single j 1)) •
          fun _ : ℝ ↦ (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ)) t) u =
          fderiv ℝ (fun p ↦ f p t) q (EuclideanSpace.single j 1) * u j := fun _ ↦ rfl
    simp only [Pi.add_apply, add_apply, hrhs]; ring
  ext i; let ei := EuclideanSpace.single i (1 : ℝ)
  have hpoinc : poincarePotential V q₀ = fun p ↦ ∫ t in (0 : ℝ)..1, f p t :=
    funext fun p ↦ poincarePotential_def V q₀ p
  rw [grad3D_apply, Curvilinear.partialDeriv_eq_fderiv, hpoinc, hmain.fderiv]
  change (ContinuousLinearMap.apply ℝ ℝ ei)
    (∫ t in (0 : ℝ)..1, fderiv ℝ (fun x ↦ f x t) q) = V q i
  rw [← (ContinuousLinearMap.apply ℝ ℝ ei).intervalIntegral_comp_comm
    (μ := volume) hf'_cont.intervalIntegrable]
  let g : ℝ → ℝ := fun t ↦ t * ⟪V (q₀ + t • (q - q₀)), ei⟫_ℝ
  have hg_deriv : ∀ t ∈ [[(0 : ℝ), 1]], HasDerivAt g (fderiv ℝ (fun p ↦ f p t) q ei) t := by
    intro t ht
    have hVdiff := (hV.differentiableOn one_ne_zero _ (hγt_maps ht)).differentiableAt
      (hU_open.mem_nhds (hγt_maps ht))
    have hγt : HasDerivAt (fun s : ℝ ↦ q₀ + s • (q - q₀)) (q - q₀) t := by
      simpa using ((hasDerivAt_id t).smul_const (q - q₀)).const_add q₀
    have hVt : HasDerivAt (fun s : ℝ ↦ ⟪V (q₀ + s • (q - q₀)), ei⟫_ℝ)
        ⟪fderiv ℝ V (q₀ + t • (q - q₀)) (q - q₀), ei⟫_ℝ t := by
      simpa using (hVdiff.hasFDerivAt.comp_hasDerivAt t hγt).inner ℝ (hasDerivAt_const t ei)
    refine ((hasDerivAt_id t).fun_mul hVt).congr_deriv ?_
    rw [fderiv_poincareSlice_apply hVdiff ei,
      inner_fderiv_comm_of_curl3D_eq_zero hVdiff (hcurl _ (hγt_maps ht)) ei (q - q₀), one_mul]
    rfl
  change ∫ t in (0 : ℝ)..1, fderiv ℝ (fun p ↦ f p t) q ei = V q i
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv (hcoord_cont i).intervalIntegrable]
  simp [g, ei, EuclideanSpace.inner_single_right]

/-- On a convex open set `U`, if `V : Euclid3 → Euclid3` is `C²` with `div V = 0` and `curl V = 0`
on `U`, then `Laplacian.laplacian (poincarePotential V q₀) q = 0` for every `q ∈ U`. -/
theorem laplacian_poincarePotential_eq_zero {V : Euclid3 → Euclid3} {U : Set Euclid3}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {q₀ : Euclid3} (hq₀ : q₀ ∈ U)
    (hV : ContDiffOn ℝ 2 V U) (hdiv : ∀ p ∈ U, Curvilinear.divergence (fun i r ↦ V r i) p = 0)
    (hcurl : ∀ p ∈ U, curl3D V p = 0) {q : Euclid3} (hq : q ∈ U) :
    Laplacian.laplacian (poincarePotential V q₀) q = 0 := by
  have hΦ2 : ContDiffAt ℝ 2 (poincarePotential V q₀) q :=
    ((contDiffOn_poincareIntegrand (n := 2) hU_conv hq₀ hV).parametric_intervalIntegral
      (μ := volume) hU_open).contDiffAt (hU_open.mem_nhds hq)
  rw [← divergence_grad3D hΦ2]
  have heq : ∀ i : Fin 3,
      (fun r ↦ grad3D (poincarePotential V q₀) r i) =ᶠ[𝓝 q] fun r ↦ V r i := fun i ↦ by
    filter_upwards [hU_open.mem_nhds hq] with r hr
    rw [grad3D_poincarePotential hU_open hU_conv hq₀ (hV.of_le (by norm_num)) hcurl hr]
  rw [Curvilinear.divergence_congr_eventuallyEq heq]; exact hdiv q hq

/-- **Poincaré harmonic scalar potential theorem**: on a convex open set `U ⊆ Euclid3` anchored at
`q₀ ∈ U`, every `C²` solenoidal/lamellar vector field `V` admits the harmonic scalar potential
`poincarePotential V q₀` satisfying `InnerProductSpace.HarmonicOnNhd (poincarePotential V q₀) U`. -/
theorem harmonicOnNhd_poincarePotential {V : Euclid3 → Euclid3} {U : Set Euclid3}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {q₀ : Euclid3} (hq₀ : q₀ ∈ U)
    (hV : ContDiffOn ℝ 2 V U) (hdiv : ∀ p ∈ U, Curvilinear.divergence (fun i r ↦ V r i) p = 0)
    (hcurl : ∀ p ∈ U, curl3D V p = 0) :
    InnerProductSpace.HarmonicOnNhd (poincarePotential V q₀) U := fun q hq ↦
  ⟨((contDiffOn_poincareIntegrand (n := 2) hU_conv hq₀ hV).parametric_intervalIntegral
      hU_open).contDiffAt (hU_open.mem_nhds hq), by
    filter_upwards [hU_open.mem_nhds hq] with p hp
    exact laplacian_poincarePotential_eq_zero hU_open hU_conv hq₀ hV hdiv hcurl hp⟩

/-! ### Pre-twisted `φ𝔸`-differentiability and higher-order derivatives -/

section PreTwistedDefs
variable {A : Type*} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A] [Mul A]

/-- Pointwise pre-twisted `φ𝔸`-differentiability: `dF_q(v) = F' * dφ_q(v)` for all `v : Euclid3`. -/
def HasPreTwistedDerivAt (φ F : Euclid3 → A) (F' : A) (q : Euclid3) : Prop :=
  DifferentiableAt ℝ φ q ∧ DifferentiableAt ℝ F q ∧
    ∀ v : Euclid3, fderiv ℝ F q v = F' * fderiv ℝ φ q v

@[simp, grind =] theorem hasPreTwistedDerivAt_iff (φ F : Euclid3 → A) (F' : A) (q : Euclid3) :
    HasPreTwistedDerivAt φ F F' q ↔ DifferentiableAt ℝ φ q ∧ DifferentiableAt ℝ F q ∧
      ∀ v : Euclid3, fderiv ℝ F q v = F' * fderiv ℝ φ q v := Iff.rfl

/-- `F` has pre-twisted `φ𝔸`-derivative field `F'` on `U`. -/
def HasPreTwistedDerivOn (φ F F' : Euclid3 → A) (U : Set Euclid3) : Prop :=
  ∀ q ∈ U, HasPreTwistedDerivAt φ F (F' q) q

@[simp, grind =] theorem hasPreTwistedDerivOn_iff (φ F F' : Euclid3 → A) (U : Set Euclid3) :
    HasPreTwistedDerivOn φ F F' U ↔ ∀ q ∈ U, HasPreTwistedDerivAt φ F (F' q) q := Iff.rfl

/-- `F` is pre-twisted `φ𝔸`-differentiable on `U`. -/
def IsPreTwistedDiffOn (φ F : Euclid3 → A) (U : Set Euclid3) : Prop :=
  ∃ F' : Euclid3 → A, HasPreTwistedDerivOn φ F F' U

@[simp, grind =] theorem isPreTwistedDiffOn_iff (φ F : Euclid3 → A) (U : Set Euclid3) :
    IsPreTwistedDiffOn φ F U ↔ ∃ F' : Euclid3 → A, HasPreTwistedDerivOn φ F F' U := Iff.rfl

/-- Iterated `n`-th order pre-twisted `φ𝔸`-derivative relation on `U`. -/
def HasIteratedPreTwistedDerivOn :
    ℕ → (Euclid3 → A) → (Euclid3 → A) → (Euclid3 → A) → Set Euclid3 → Prop
  | 0, _, F, G, U => ∀ q ∈ U, F q = G q
  | n + 1, φ, F, G, U =>
    ∃ F₁ : Euclid3 → A, HasPreTwistedDerivOn φ F F₁ U ∧ HasIteratedPreTwistedDerivOn n φ F₁ G U

@[simp, grind =] theorem hasIteratedPreTwistedDerivOn_zero
    (φ F G : Euclid3 → A) (U : Set Euclid3) :
    HasIteratedPreTwistedDerivOn 0 φ F G U ↔ ∀ q ∈ U, F q = G q := Iff.rfl

@[simp, grind =] theorem hasIteratedPreTwistedDerivOn_succ
    (n : ℕ) (φ F G : Euclid3 → A) (U : Set Euclid3) :
    HasIteratedPreTwistedDerivOn (n + 1) φ F G U ↔ ∃ F₁ : Euclid3 → A,
      HasPreTwistedDerivOn φ F F₁ U ∧ HasIteratedPreTwistedDerivOn n φ F₁ G U := Iff.rfl

private lemma hasIteratedPreTwistedDerivOn_of_seq {φ : Euclid3 → A} {U : Set Euclid3}
    (seq : ℕ → Euclid3 → A) (hstep : ∀ k, HasPreTwistedDerivOn φ (seq k) (seq (k + 1)) U)
    (n : ℕ) : HasIteratedPreTwistedDerivOn n φ (seq 0) (seq n) U := by
  induction n generalizing seq with
  | zero => exact fun _ _ ↦ rfl
  | succ n ih => exact ⟨seq 1, hstep 0, ih (fun k ↦ seq (k + 1)) fun k ↦ hstep (k + 1)⟩
end PreTwistedDefs

/-! ### Algebraic differentiation rules and `φ𝔸`-function families -/

section PolyRatDefs
/-- A `φ𝔸`-polynomial function `P(q) = ∑ k, c_k * (φ q)^k`, defined as `Polynomial.aeval (φ q) c`.
-/
noncomputable def preTwistedPoly {A : Type*} [CommSemiring A]
    (c : Polynomial A) (φ : Euclid3 → A) (q : Euclid3) : A := Polynomial.aeval (φ q) c

theorem preTwistedPoly_def {A : Type*} [CommSemiring A]
    (c : Polynomial A) (φ : Euclid3 → A) (q : Euclid3) :
    preTwistedPoly c φ q = Polynomial.aeval (φ q) c := (rfl)

@[simp, grind =] theorem preTwistedPoly_C {A : Type*} [CommSemiring A]
    (a : A) (φ : Euclid3 → A) (q : Euclid3) : preTwistedPoly (Polynomial.C a) φ q = a := by
  simp [preTwistedPoly_def]

@[simp, grind =] theorem preTwistedPoly_X {A : Type*} [CommSemiring A]
    (φ : Euclid3 → A) (q : Euclid3) : preTwistedPoly Polynomial.X φ q = φ q := by
  simp [preTwistedPoly_def]

/-- `φ𝔸`-rational function `(P / Q)(q) = P(q) * Ring.inverse (Q(q))`. -/
noncomputable def preTwistedRat {A : Type*} [CommRing A]
    (P Q : Polynomial A) (φ : Euclid3 → A) (q : Euclid3) : A :=
  preTwistedPoly P φ q * Ring.inverse (preTwistedPoly Q φ q)

theorem preTwistedRat_def {A : Type*} [CommRing A]
    (P Q : Polynomial A) (φ : Euclid3 → A) (q : Euclid3) :
    preTwistedRat P Q φ q = preTwistedPoly P φ q * Ring.inverse (preTwistedPoly Q φ q) := (rfl)

/-- On `hu : IsUnit (preTwistedPoly Q φ q)`, `preTwistedRat` equals `P(q) * ↑hu.unit⁻¹`. -/
theorem preTwistedRat_eq_mul_unit_inv {A : Type*} [CommRing A] {P Q : Polynomial A}
    {φ : Euclid3 → A} {q : Euclid3} (hu : IsUnit (preTwistedPoly Q φ q)) :
    preTwistedRat P Q φ q = preTwistedPoly P φ q * ↑hu.unit⁻¹ := by
  rw [preTwistedRat_def]; congr 1; conv_lhs => rw [← hu.unit_spec]
  exact Ring.inverse_unit hu.unit
end PolyRatDefs

section LinearAlgebraRules
/-- The twisting map `φ` itself has `φ𝔸`-derivative `1` wherever `φ` is `ℝ`-differentiable. -/
theorem hasPreTwistedDerivAt_self {A : Type*} [CommRing A] [Algebra ℝ A] [TopologicalSpace A]
    {φ : Euclid3 → A} {q : Euclid3} (hφ : DifferentiableAt ℝ φ q) :
    HasPreTwistedDerivAt φ φ 1 q := ⟨hφ, hφ, fun _ ↦ by simp⟩

variable {A : Type*} [CommRing A] [Algebra ℝ A] [TopologicalSpace A] [IsTopologicalAddGroup A]

private lemma hasFDerivAt_neg_tvs {F : Euclid3 → A} {f' : Euclid3 →L[ℝ] A} {q : Euclid3}
    (hF : HasFDerivAt F f' q) : HasFDerivAt (fun p ↦ -F p) (-f') q :=
  .of_isLittleOTVS <| hF.isLittleOTVS.neg_left.congr_left fun _ ↦ by
    simp only [Pi.neg_apply, neg_apply]; abel

variable [ContinuousSMul ℝ A]

private lemma hasFDerivAt_add_tvs {F G : Euclid3 → A} {f' g' : Euclid3 →L[ℝ] A} {q : Euclid3}
    (hF : HasFDerivAt F f' q) (hG : HasFDerivAt G g' q) :
    HasFDerivAt (fun p ↦ F p + G p) (f' + g') q :=
  .of_isLittleOTVS <| (hF.isLittleOTVS.add hG.isLittleOTVS).congr_left fun _ ↦ by
    simp only [Pi.add_apply, add_apply]; abel

omit [IsTopologicalAddGroup A] [ContinuousSMul ℝ A] in
private lemma hasFDerivAt_tvs_clm_comp {B : Type*} [AddCommGroup B] [Module ℝ B]
    [TopologicalSpace B] (T : A →L[ℝ] B) {G : Euclid3 → A} {q : Euclid3}
    (hG : DifferentiableAt ℝ G q) :
    HasFDerivAt (fun p ↦ T (G p)) (T.comp (fderiv ℝ G q)) q :=
  .of_isLittleOTVS <| (T.isBigOTVS_comp.trans_isLittleOTVS hG.hasFDerivAt.isLittleOTVS).congr_left
    fun _ ↦ by simp [map_sub]

variable [T2Space A]

/-- Constant maps have `φ𝔸`-derivative `0` wherever `φ` is `ℝ`-differentiable. -/
theorem hasPreTwistedDerivAt_const {φ : Euclid3 → A} {q : Euclid3}
    (hφ : DifferentiableAt ℝ φ q) (c : A) : HasPreTwistedDerivAt φ (fun _ ↦ c) 0 q :=
  ⟨hφ, differentiableAt_const c, fun _ ↦ by rw [(hasFDerivAt_const c q).fderiv]; simp⟩

/-- Sum rule for pre-twisted `φ𝔸`-derivatives. -/
theorem HasPreTwistedDerivAt.add {φ F G : Euclid3 → A} {F' G' : A} {q : Euclid3}
    (hF : HasPreTwistedDerivAt φ F F' q) (hG : HasPreTwistedDerivAt φ G G' q) :
    HasPreTwistedDerivAt φ (fun p ↦ F p + G p) (F' + G') q := by
  have hsum := hasFDerivAt_add_tvs hF.2.1.hasFDerivAt hG.2.1.hasFDerivAt
  exact ⟨hF.1, hsum.differentiableAt, fun v ↦ by
    rw [hsum.fderiv, add_apply, hF.2.2 v, hG.2.2 v, add_mul]⟩

/-- Negation rule for pre-twisted `φ𝔸`-derivatives. -/
theorem HasPreTwistedDerivAt.neg {φ F : Euclid3 → A} {F' : A} {q : Euclid3}
    (hF : HasPreTwistedDerivAt φ F F' q) : HasPreTwistedDerivAt φ (fun p ↦ -F p) (-F') q := by
  have hneg := hasFDerivAt_neg_tvs hF.2.1.hasFDerivAt
  exact ⟨hF.1, hneg.differentiableAt, fun v ↦ by
    rw [hneg.fderiv, neg_apply, hF.2.2 v, neg_mul]⟩

/-- Difference rule for pre-twisted `φ𝔸`-derivatives. -/
theorem HasPreTwistedDerivAt.sub {φ F G : Euclid3 → A} {F' G' : A} {q : Euclid3}
    (hF : HasPreTwistedDerivAt φ F F' q) (hG : HasPreTwistedDerivAt φ G G' q) :
    HasPreTwistedDerivAt φ (fun p ↦ F p - G p) (F' - G') q := by
  simpa [sub_eq_add_neg] using hF.add hG.neg

/-- `ℝ`-scalar multiplication rule for pre-twisted `φ𝔸`-derivatives. -/
theorem HasPreTwistedDerivAt.const_smul {φ F : Euclid3 → A} {F' : A} {q : Euclid3}
    (c : ℝ) (hF : HasPreTwistedDerivAt φ F F' q) :
    HasPreTwistedDerivAt φ (fun p ↦ c • F p) (c • F') q := by
  have hsm := hasFDerivAt_tvs_clm_comp (c • ContinuousLinearMap.id ℝ A) hF.2.1
  have hfun : (fun p ↦ c • F p) = fun p ↦ (c • ContinuousLinearMap.id ℝ A) (F p) := rfl
  rw [hfun]
  exact ⟨hF.1, hsm.differentiableAt, fun v ↦ by
    rw [hsm.fderiv, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      hF.2.2 v, smul_mul_assoc]⟩
end LinearAlgebraRules

section FiniteDimAlgebraCalculus
variable {A : Type*} [CommRing A] [Algebra ℝ A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [ContinuousSMul ℝ A] [T2Space A] [FiniteDimensional ℝ A]

variable (A) in
private noncomputable abbrev EuclidA := EuclideanSpace ℝ (Fin (Module.finrank ℝ A))

private noncomputable def finCLE : A ≃L[ℝ] EuclidA A :=
  ((Module.finBasis ℝ A).equivFun.trans
    (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ A) → ℝ)).symm).toContinuousLinearEquiv
private noncomputable def finToCLM : A →L[ℝ] EuclidA A := (finCLE (A := A)).toContinuousLinearMap
private noncomputable def finSymmCLM : EuclidA A →L[ℝ] A :=
  (finCLE (A := A)).symm.toContinuousLinearMap

private noncomputable def leftMulOpCLM : A →L[ℝ] EuclidA A →L[ℝ] EuclidA A :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ finToCLM.comp ((LinearMap.toContinuousLinearMap (Algebra.lmul ℝ A a)).comp
        finSymmCLM)
      map_add' := fun a b ↦ by ext x; simp [finToCLM, finSymmCLM, map_add]
      map_smul' := fun r a ↦ by ext x; simp [finToCLM, finSymmCLM, map_smul] }

private noncomputable def ev1Op : (EuclidA A →L[ℝ] EuclidA A) →L[ℝ] A :=
  finSymmCLM.comp (ContinuousLinearMap.apply ℝ (EuclidA A) (finCLE 1))

private lemma ev1Op_apply (T : EuclidA A →L[ℝ] EuclidA A) :
    ev1Op T = (finCLE (A := A)).symm (T (finCLE 1)) := rfl

private lemma leftMulOpCLM_apply (a b : A) : leftMulOpCLM a (finCLE b) = finCLE (a * b) := by
  simp [leftMulOpCLM, finToCLM, finSymmCLM]

private lemma leftMulOpCLM_one : leftMulOpCLM (1 : A) = 1 := by
  ext x; obtain ⟨b, rfl⟩ := (finCLE (A := A)).surjective x; simp [leftMulOpCLM_apply]

private lemma leftMulOpCLM_mul (a b : A) :
    leftMulOpCLM (a * b) = leftMulOpCLM a * leftMulOpCLM b := by
  ext x; obtain ⟨c, rfl⟩ := (finCLE (A := A)).surjective x
  simp [ContinuousLinearMap.mul_def, leftMulOpCLM_apply, mul_assoc]

private lemma commute_leftMulOpCLM (a b : A) : Commute (leftMulOpCLM a) (leftMulOpCLM b) := by
  rw [Commute, SemiconjBy, ← leftMulOpCLM_mul, ← leftMulOpCLM_mul, mul_comm]

private lemma leftMulOpCLM_pow_one (a : A) (n : ℕ) :
    (leftMulOpCLM a ^ n) (finCLE 1) = finCLE (a ^ n) := by
  induction n with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      leftMulOpCLM_apply, pow_succ']

/-- Leibniz product rule for pre-twisted `φ𝔸`-derivatives. -/
theorem HasPreTwistedDerivAt.mul {φ F G : Euclid3 → A} {F' G' : A} {q : Euclid3}
    (hF : HasPreTwistedDerivAt φ F F' q) (hG : HasPreTwistedDerivAt φ G G' q) :
    HasPreTwistedDerivAt φ (fun p ↦ F p * G p) (F' * G q + F q * G') q := by
  have hchain := finSymmCLM.hasFDerivAt.comp q
    ((hasFDerivAt_tvs_clm_comp leftMulOpCLM hF.2.1).clm_apply
      (hasFDerivAt_tvs_clm_comp finToCLM hG.2.1))
  have hfun : (fun p ↦ F p * G p) =
      (finSymmCLM ∘ fun p ↦ leftMulOpCLM (F p) (finToCLM (G p))) := funext fun p ↦ by
    change F p * G p = (finCLE (A := A)).symm (leftMulOpCLM (F p) (finCLE (G p)))
    rw [leftMulOpCLM_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [hfun]; refine ⟨hF.1, hchain.differentiableAt, fun v ↦ ?_⟩
  rw [hchain.fderiv, ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply]
  change (finCLE (A := A)).symm (leftMulOpCLM (F q) (finCLE (fderiv ℝ G q v)) +
    leftMulOpCLM (fderiv ℝ F q v) (finCLE (G q))) = (F' * G q + F q * G') * fderiv ℝ φ q v
  rw [leftMulOpCLM_apply, leftMulOpCLM_apply, map_add, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply, hF.2.2 v, hG.2.2 v]; ring

/-- Left multiplication by a constant `c : A` preserves pre-twisted `φ𝔸`-differentiability. -/
theorem HasPreTwistedDerivAt.const_mul {φ F : Euclid3 → A} {F' : A} {q : Euclid3}
    (c : A) (hF : HasPreTwistedDerivAt φ F F' q) :
    HasPreTwistedDerivAt φ (fun p ↦ c * F p) (c * F') q := by
  simpa using (hasPreTwistedDerivAt_const hF.1 c).mul hF

/-- Power rule for `(φ q) ^ m`: its `φ𝔸`-derivative is `(m : A) * (φ q) ^ (m - 1)`. -/
theorem hasPreTwistedDerivAt_pow_self {φ : Euclid3 → A} {q : Euclid3}
    (hφ : DifferentiableAt ℝ φ q) (m : ℕ) :
    HasPreTwistedDerivAt φ (fun p ↦ φ p ^ m) ((m : A) * φ q ^ (m - 1)) q := by
  induction m with
  | zero => simpa using hasPreTwistedDerivAt_const hφ (1 : A)
  | succ m ih =>
    cases m with
    | zero => simpa using hasPreTwistedDerivAt_self hφ
    | succ k =>
      have hstep := ih.mul (hasPreTwistedDerivAt_self hφ)
      have hfun : (fun p ↦ φ p ^ (k + 1 + 1)) = fun p ↦ φ p ^ (k + 1) * φ p :=
        funext fun p ↦ pow_succ (φ p) (k + 1)
      rw [hfun]
      exact ⟨hstep.1, hstep.2.1, fun v ↦ by rw [hstep.2.2 v]; push_cast; simp only [pow_succ]; ring⟩

/-- Pointwise `φ𝔸`-derivative of `preTwistedPoly c φ`. -/
theorem hasPreTwistedDerivAt_preTwistedPoly (c : Polynomial A) {φ : Euclid3 → A} {q : Euclid3}
    (hφ : DifferentiableAt ℝ φ q) :
    HasPreTwistedDerivAt φ (preTwistedPoly c φ)
      (preTwistedPoly (Polynomial.derivative c) φ q) q := by
  induction c using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    have hfun : preTwistedPoly (p₁ + p₂) φ =
        fun p ↦ preTwistedPoly p₁ φ p + preTwistedPoly p₂ φ p :=
      funext fun p ↦ by simp [preTwistedPoly_def]
    rw [hfun, Polynomial.derivative_add, preTwistedPoly_def, map_add, ← preTwistedPoly_def,
      ← preTwistedPoly_def]; exact ih₁.add ih₂
  | monomial m a =>
    have hfun : preTwistedPoly (Polynomial.monomial m a) φ = fun p ↦ a * φ p ^ m := by
      funext p; simp [preTwistedPoly_def, Polynomial.aeval_monomial]
    rw [hfun, Polynomial.derivative_monomial, preTwistedPoly_def, Polynomial.aeval_monomial]
    have hpow := (hasPreTwistedDerivAt_pow_self hφ m).const_mul a
    exact ⟨hpow.1, hpow.2.1, fun v ↦ by
      rw [hpow.2.2 v]; simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring⟩

/-- First-order `φ𝔸`-derivative of `preTwistedPoly c φ` on `U`. -/
theorem hasPreTwistedDerivOn_preTwistedPoly (c : Polynomial A) {φ : Euclid3 → A}
    {U : Set Euclid3} (hφ : ∀ q ∈ U, DifferentiableAt ℝ φ q) :
    HasPreTwistedDerivOn φ (preTwistedPoly c φ)
      (preTwistedPoly (Polynomial.derivative c) φ) U :=
  fun q hq ↦ hasPreTwistedDerivAt_preTwistedPoly c (hφ q hq)

/-- Every `φ𝔸`-polynomial has `n`-th order `φ𝔸`-derivative
`preTwistedPoly (Polynomial.derivative^[n] c) φ` for all `n : ℕ`. -/
theorem hasIteratedPreTwistedDerivOn_preTwistedPoly (n : ℕ) (c : Polynomial A) {φ : Euclid3 → A}
    {U : Set Euclid3} (hφ : ∀ q ∈ U, DifferentiableAt ℝ φ q) :
    HasIteratedPreTwistedDerivOn n φ (preTwistedPoly c φ)
      (preTwistedPoly (Polynomial.derivative^[n] c) φ) U :=
  hasIteratedPreTwistedDerivOn_of_seq (fun k ↦ preTwistedPoly (Polynomial.derivative^[k] c) φ)
    (fun k ↦ by simpa [Function.iterate_succ_apply'] using
      hasPreTwistedDerivOn_preTwistedPoly (Polynomial.derivative^[k] c) hφ) n

private noncomputable def leftMulOpUnit (u : Aˣ) : (EuclidA A →L[ℝ] EuclidA A)ˣ where
  val := leftMulOpCLM (u : A)
  inv := leftMulOpCLM (↑u⁻¹ : A)
  val_inv := by rw [← leftMulOpCLM_mul, Units.mul_inv, leftMulOpCLM_one]
  inv_val := by rw [← leftMulOpCLM_mul, Units.inv_mul, leftMulOpCLM_one]

private lemma ringInverse_eq_ev1Op (a : A) :
    Ring.inverse a = ev1Op (Ring.inverse (leftMulOpCLM a)) := by
  rw [ev1Op_apply]
  by_cases ha : IsUnit a
  · rcases ha with ⟨u, rfl⟩
    have hL : leftMulOpCLM (u : A) = (leftMulOpUnit u : EuclidA A →L[ℝ] EuclidA A) := rfl
    rw [Ring.inverse_unit, hL, Ring.inverse_unit]
    change (↑u⁻¹ : A) = (finCLE (A := A)).symm (leftMulOpCLM (↑u⁻¹ : A) (finCLE 1))
    rw [leftMulOpCLM_apply, mul_one, ContinuousLinearEquiv.symm_apply_apply]
  · have hLa : ¬IsUnit (leftMulOpCLM a) := by
      rintro ⟨U, hU⟩; apply ha
      refine isUnit_iff_exists_inv.mpr
        ⟨(finCLE (A := A)).symm ((U⁻¹ : (EuclidA A →L[ℝ] EuclidA A)ˣ).val (finCLE 1)), ?_⟩
      have h1 := congrArg (· (finCLE 1)) (Units.mul_inv U)
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, one_apply_eq_self, hU] at h1
      obtain ⟨b, hb⟩ := (finCLE (A := A)).surjective ((U⁻¹).val (finCLE 1))
      rw [← hb, leftMulOpCLM_apply] at h1; simpa [← hb] using (finCLE (A := A)).injective h1
    rw [Ring.inverse_non_unit _ ha, Ring.inverse_non_unit _ hLa]; simp

omit [T2Space A] [FiniteDimensional ℝ A] in
private lemma hasFDerivAt_inv_clm_comp {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] (L : A →L[ℝ] B) (ev : B →L[ℝ] A) {Q : Euclid3 → A} {q : Euclid3}
    (hQ : DifferentiableAt ℝ Q q) (U : Bˣ) (hUQ : (U : B) = L (Q q)) :
    HasFDerivAt (ev ∘ Ring.inverse ∘ fun p ↦ L (Q p))
      (ev.comp ((-ContinuousLinearMap.mulLeftRight ℝ B ↑U⁻¹ ↑U⁻¹).comp
        (L.comp (fderiv ℝ Q q)))) q :=
  ev.hasFDerivAt.comp q ((hUQ ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) U).comp q
    (hasFDerivAt_tvs_clm_comp L hQ))

/-- Unit-inversion rule for pre-twisted `φ𝔸`-derivatives on `IsUnit (Q q)`. -/
theorem HasPreTwistedDerivAt.ringInverse {φ Q : Euclid3 → A} {Q' : A} {q : Euclid3}
    (hQ : HasPreTwistedDerivAt φ Q Q' q) (hu : IsUnit (Q q)) :
    HasPreTwistedDerivAt φ (fun p ↦ Ring.inverse (Q p)) (-(Ring.inverse (Q q) ^ 2 * Q')) q := by
  rcases hu with ⟨u, hQu⟩
  have hUinv : ((leftMulOpUnit u)⁻¹ : (EuclidA A →L[ℝ] EuclidA A)ˣ).val = leftMulOpCLM (↑u⁻¹ : A) :=
    rfl
  have hchain := hasFDerivAt_inv_clm_comp leftMulOpCLM ev1Op hQ.2.1 (leftMulOpUnit u)
    (by change leftMulOpCLM (u : A) = leftMulOpCLM (Q q); rw [hQu])
  have hfun : (fun p ↦ Ring.inverse (Q p)) = (ev1Op ∘ Ring.inverse ∘ fun p ↦ leftMulOpCLM (Q p)) :=
    funext fun p ↦ ringInverse_eq_ev1Op (Q p)
  rw [hfun]; refine ⟨hQ.1, hchain.differentiableAt, fun v ↦ ?_⟩
  rw [hchain.fderiv, ← hQu, Ring.inverse_unit, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, neg_apply, map_neg,
    ev1Op_apply, ContinuousLinearMap.mulLeftRight_apply, hUinv, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    leftMulOpCLM_apply, mul_one, leftMulOpCLM_apply, leftMulOpCLM_apply,
    ContinuousLinearEquiv.symm_apply_apply, hQ.2.2 v]; ring

/-- Quotient rule for pre-twisted `φ𝔸`-derivatives on `{q | IsUnit (Q q)}`. -/
theorem HasPreTwistedDerivAt.mul_ringInverse {φ P Q : Euclid3 → A} {P' Q' : A} {q : Euclid3}
    (hP : HasPreTwistedDerivAt φ P P' q) (hQ : HasPreTwistedDerivAt φ Q Q' q)
    (hu : IsUnit (Q q)) :
    HasPreTwistedDerivAt φ (fun p ↦ P p * Ring.inverse (Q p))
      ((P' * Q q - P q * Q') * Ring.inverse (Q q) ^ 2) q := by
  have hprod := hP.mul (hQ.ringInverse hu)
  refine ⟨hprod.1, hprod.2.1, fun v ↦ ?_⟩
  rw [hprod.2.2 v]; rcases hu with ⟨u, hu_eq⟩
  have hmul : Q q * Ring.inverse (Q q) = 1 := by rw [← hu_eq, Ring.inverse_unit, Units.mul_inv]
  calc (P' * Ring.inverse (Q q) + P q * -(Ring.inverse (Q q) ^ 2 * Q')) * fderiv ℝ φ q v
      = (P' * (Q q * Ring.inverse (Q q)) * Ring.inverse (Q q) -
          P q * Q' * Ring.inverse (Q q) ^ 2) * fderiv ℝ φ q v := by rw [hmul, mul_one]; ring
    _ = (P' * Q q - P q * Q') * Ring.inverse (Q q) ^ 2 * fderiv ℝ φ q v := by ring

/-- First-order `φ𝔸`-derivative of a `φ𝔸`-rational function on `Q⁻¹(Aˣ)`. -/
theorem hasPreTwistedDerivOn_preTwistedRat (P Q : Polynomial A) {φ : Euclid3 → A}
    {U : Set Euclid3} (hφ : ∀ q ∈ U, DifferentiableAt ℝ φ q)
    (hQ : ∀ q ∈ U, IsUnit (preTwistedPoly Q φ q)) :
    HasPreTwistedDerivOn φ (preTwistedRat P Q φ)
      (preTwistedRat (Polynomial.derivative P * Q - P * Polynomial.derivative Q) (Q ^ 2) φ) U := by
  intro q hq
  have hquot := (hasPreTwistedDerivAt_preTwistedPoly P (hφ q hq)).mul_ringInverse
    (hasPreTwistedDerivAt_preTwistedPoly Q (hφ q hq)) (hQ q hq)
  have hfun : preTwistedRat P Q φ =
      fun p ↦ preTwistedPoly P φ p * Ring.inverse (preTwistedPoly Q φ p) :=
    funext fun p ↦ preTwistedRat_def P Q φ p
  rw [hfun]; refine ⟨hquot.1, hquot.2.1, fun v ↦ ?_⟩
  rw [hquot.2.2 v, preTwistedRat_def]; rcases hQ q hq with ⟨u, hu⟩
  have hQ2 : preTwistedPoly (Q ^ 2) φ q = (u : A) ^ 2 := by
    rw [preTwistedPoly_def, map_pow, ← preTwistedPoly_def, ← hu]
  have hinv_sq : Ring.inverse ((u : A) ^ 2) = Ring.inverse (u : A) ^ 2 := by
    have hu2 : ((u ^ 2 : Aˣ) : A) = (u : A) ^ 2 := Units.val_pow_eq_pow_val u 2
    have hpow_inv : ((u ^ 2)⁻¹ : Aˣ) = (u⁻¹) ^ 2 := by rw [sq, mul_inv_rev, sq]
    rw [← hu2, Ring.inverse_unit, Ring.inverse_unit, hpow_inv, Units.val_pow_eq_pow_val]
  have hnum : preTwistedPoly (Polynomial.derivative P * Q - P * Polynomial.derivative Q) φ q =
      preTwistedPoly (Polynomial.derivative P) φ q * preTwistedPoly Q φ q -
        preTwistedPoly P φ q * preTwistedPoly (Polynomial.derivative Q) φ q := by
    simp [preTwistedPoly_def]
  rw [hnum, hQ2, hinv_sq, ← hu]

/-- Every `φ𝔸`-rational function admits `n`-th order `φ𝔸`-derivatives for all `n : ℕ` on `Q⁻¹(Aˣ)`.
-/
theorem exists_hasIteratedPreTwistedDerivOn_preTwistedRat (n : ℕ) (P Q : Polynomial A)
    {φ : Euclid3 → A} {U : Set Euclid3} (hφ : ∀ q ∈ U, DifferentiableAt ℝ φ q)
    (hQ : ∀ q ∈ U, IsUnit (preTwistedPoly Q φ q)) :
    ∃ G : Euclid3 → A, HasIteratedPreTwistedDerivOn n φ (preTwistedRat P Q φ) G U := by
  induction n generalizing P Q with
  | zero => exact ⟨preTwistedRat P Q φ, fun _ _ ↦ rfl⟩
  | succ n ih =>
    have hQ₁ : ∀ q ∈ U, IsUnit (preTwistedPoly (Q ^ 2) φ q) := fun q hq ↦ by
      rw [preTwistedPoly_def, map_pow, ← preTwistedPoly_def]; exact (hQ q hq).pow 2
    obtain ⟨G, hG⟩ := ih (Polynomial.derivative P * Q - P * Polynomial.derivative Q) (Q ^ 2) hQ₁
    exact ⟨G, _, hasPreTwistedDerivOn_preTwistedRat P Q hφ hQ, hG⟩

/-! #### Exponential, trigonometric, and hyperbolic `φ𝔸`-functions -/

omit [FiniteDimensional ℝ A] in
private lemma hasPreTwistedDerivAt_of_exp_clm {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] (L : A →L[ℝ] B) (hcomm : ∀ a b : A, Commute (L a) (L b))
    (ev : B →L[ℝ] A) {φ F : Euclid3 → A} {C : A} {q : Euclid3} (hφ : DifferentiableAt ℝ φ q)
    (hF : F = (ev ∘ fun p ↦ NormedSpace.exp (L (φ p))))
    (hval : ∀ d : A, ev (L d * NormedSpace.exp (L (φ q))) = C * d) :
    HasPreTwistedDerivAt φ F C q := by
  have hLφ := (hasFDerivAt_tvs_clm_comp L hφ).sub_const (L (φ q))
  have hexp0 : HasFDerivAt (NormedSpace.exp : B → B) (1 : B →L[ℝ] B) (L (φ q) - L (φ q)) := by
    rw [sub_self]; exact hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := B)
  have hmul := (ContinuousLinearMap.mul ℝ B (NormedSpace.exp (L (φ q)))).hasFDerivAt.comp q
    (hexp0.comp q hLφ)
  have hexp : HasFDerivAt (fun p ↦ NormedSpace.exp (L (φ p)))
      ((ContinuousLinearMap.mul ℝ B (NormedSpace.exp (L (φ q)))).comp (L.comp (fderiv ℝ φ q))) q :=
    hmul.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
      simp only [Function.comp_apply, ContinuousLinearMap.mul_apply']
      have hadd : L (φ p) = L (φ q) + (L (φ p) - L (φ q)) := by abel
      have hrad : ∀ x : B, x ∈ Metric.eball (0 : B) (NormedSpace.expSeries ℝ B).radius :=
        fun x ↦ (NormedSpace.expSeries_radius_eq_top ℝ B).symm ▸ edist_lt_top x 0
      conv_lhs => rw [hadd]
      rw [← map_sub, NormedSpace.exp_add_of_commute_of_mem_ball (hcomm (φ q) (φ p - φ q))
        (hrad _) (hrad _), map_sub]) |>.congr_fderiv (by ext; simp)
  have hchain := ev.hasFDerivAt.comp q hexp
  rw [hF]; refine ⟨hφ, hchain.differentiableAt, fun v ↦ ?_⟩
  rw [hchain.fderiv]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
  rw [(hcomm (φ q) (fderiv ℝ φ q v)).exp_left.eq, hval]

/-- Algebra exponential `expA a` on a finite-dimensional commutative `ℝ`-algebra `A`. -/
noncomputable def expA (a : A) : A := ev1Op (NormedSpace.exp (leftMulOpCLM a))

private lemma expA_eq_ev1Op (a : A) : expA a = ev1Op (NormedSpace.exp (leftMulOpCLM a)) := rfl

@[simp, grind =] theorem expA_zero : expA (0 : A) = 1 := by
  rw [expA_eq_ev1Op, ev1Op_apply, map_zero, NormedSpace.exp_zero, one_apply_eq_self,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Power-series `HasSum` expansion `∑' k, (k! : ℝ)⁻¹ • a ^ k = expA a`. -/
theorem hasSum_expA (a : A) : HasSum (fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹) • a ^ k) (expA a) := by
  refine (ev1Op.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (leftMulOpCLM a))).congr_fun
    fun k ↦ ?_
  rw [ev1Op_apply, smul_apply, leftMulOpCLM_pow_one, map_smul,
    ContinuousLinearEquiv.symm_apply_apply]

/-- `expA a` equals the convergent exponential power series `∑' k : ℕ, (k! : ℝ)⁻¹ • a ^ k`. -/
theorem expA_eq_tsum (a : A) : expA a = ∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹) • a ^ k :=
  (hasSum_expA a).tsum_eq.symm

private noncomputable def rotGenRaw (a : A) :
    (EuclidA A × EuclidA A) →L[ℝ] EuclidA A × EuclidA A :=
  (-((leftMulOpCLM a).comp (ContinuousLinearMap.snd ℝ _ _))).prod
    ((leftMulOpCLM a).comp (ContinuousLinearMap.fst ℝ _ _))

private noncomputable def rotGenOpCLM :
    A →L[ℝ] (EuclidA A × EuclidA A) →L[ℝ] EuclidA A × EuclidA A :=
  LinearMap.toContinuousLinearMap
    { toFun := rotGenRaw
      map_add' := fun a b ↦ ContinuousLinearMap.ext fun xy ↦
        Prod.ext (by simp [rotGenRaw, map_add]; abel) (by simp [rotGenRaw, map_add])
      map_smul' := fun r a ↦ ContinuousLinearMap.ext fun xy ↦
        Prod.ext (by simp [rotGenRaw, map_smul]) (by simp [rotGenRaw, map_smul]) }

private lemma rotGenOpCLM_apply (a : A) (xy : EuclidA A × EuclidA A) :
    rotGenOpCLM a xy = (-leftMulOpCLM a xy.2, leftMulOpCLM a xy.1) := rfl

private lemma commute_rotGenOpCLM (a b : A) : Commute (rotGenOpCLM a) (rotGenOpCLM b) := by
  refine ContinuousLinearMap.ext fun xy ↦ ?_
  have hc1 := congrArg (· xy.1) (commute_leftMulOpCLM a b).eq
  have hc2 := congrArg (· xy.2) (commute_leftMulOpCLM a b).eq
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at hc1 hc2 ⊢
  simp only [rotGenOpCLM_apply, map_neg, hc1, hc2]

private noncomputable def evRotOp (pr : EuclidA A × EuclidA A →L[ℝ] EuclidA A) :
    ((EuclidA A × EuclidA A) →L[ℝ] EuclidA A × EuclidA A) →L[ℝ] A :=
  finSymmCLM.comp (pr.comp (ContinuousLinearMap.apply ℝ (EuclidA A × EuclidA A) (finCLE 1, 0)))

private lemma evRotOp_apply (pr : EuclidA A × EuclidA A →L[ℝ] EuclidA A)
    (T : (EuclidA A × EuclidA A) →L[ℝ] EuclidA A × EuclidA A) :
    evRotOp pr T = (finCLE (A := A)).symm (pr (T (finCLE 1, 0))) := rfl

/-- Algebra cosine `cosA a` on `A`. -/
noncomputable def cosA (a : A) : A :=
  evRotOp (ContinuousLinearMap.fst ℝ (EuclidA A) (EuclidA A)) (NormedSpace.exp (rotGenOpCLM a))

/-- Algebra sine `sinA a` on `A`. -/
noncomputable def sinA (a : A) : A :=
  evRotOp (ContinuousLinearMap.snd ℝ (EuclidA A) (EuclidA A)) (NormedSpace.exp (rotGenOpCLM a))

@[simp, grind =] theorem cosA_zero : cosA (0 : A) = 1 := by
  change evRotOp _ (NormedSpace.exp (rotGenOpCLM 0)) = 1
  rw [evRotOp_apply, map_zero, NormedSpace.exp_zero, one_apply_eq_self,
    ContinuousLinearMap.coe_fst', ContinuousLinearEquiv.symm_apply_apply]

@[simp, grind =] theorem sinA_zero : sinA (0 : A) = 0 := by
  change evRotOp _ (NormedSpace.exp (rotGenOpCLM 0)) = 0
  rw [evRotOp_apply, map_zero, NormedSpace.exp_zero, one_apply_eq_self,
    ContinuousLinearMap.coe_snd', map_zero]

/-- Hyperbolic cosine `coshA a = 2⁻¹ • (expA a + expA (-a))` on `A`. -/
noncomputable def coshA (a : A) : A := (2⁻¹ : ℝ) • (expA a + expA (-a))

/-- Hyperbolic sine `sinhA a = 2⁻¹ • (expA a - expA (-a))` on `A`. -/
noncomputable def sinhA (a : A) : A := (2⁻¹ : ℝ) • (expA a - expA (-a))

theorem coshA_def (a : A) : coshA a = (2⁻¹ : ℝ) • (expA a + expA (-a)) := (rfl)
theorem sinhA_def (a : A) : sinhA a = (2⁻¹ : ℝ) • (expA a - expA (-a)) := (rfl)

/-- Pre-twisted `φ𝔸`-exponential function `preTwistedExp φ q = expA (φ q)`. -/
noncomputable abbrev preTwistedExp (φ : Euclid3 → A) (q : Euclid3) : A := expA (φ q)
/-- Pre-twisted `φ𝔸`-cosine function `preTwistedCos φ q = cosA (φ q)`. -/
noncomputable abbrev preTwistedCos (φ : Euclid3 → A) (q : Euclid3) : A := cosA (φ q)
/-- Pre-twisted `φ𝔸`-sine function `preTwistedSin φ q = sinA (φ q)`. -/
noncomputable abbrev preTwistedSin (φ : Euclid3 → A) (q : Euclid3) : A := sinA (φ q)
/-- Pre-twisted `φ𝔸`-hyperbolic cosine function `preTwistedCosh φ q = coshA (φ q)`. -/
noncomputable abbrev preTwistedCosh (φ : Euclid3 → A) (q : Euclid3) : A := coshA (φ q)
/-- Pre-twisted `φ𝔸`-hyperbolic sine function `preTwistedSinh φ q = sinhA (φ q)`. -/
noncomputable abbrev preTwistedSinh (φ : Euclid3 → A) (q : Euclid3) : A := sinhA (φ q)

/-- Pointwise `φ𝔸`-derivative of `preTwistedExp φ`: its `φ𝔸`-derivative is `preTwistedExp φ q`. -/
theorem hasPreTwistedDerivAt_exp {φ : Euclid3 → A} {q : Euclid3} (hφ : DifferentiableAt ℝ φ q) :
    HasPreTwistedDerivAt φ (preTwistedExp φ) (preTwistedExp φ q) q := by
  refine hasPreTwistedDerivAt_of_exp_clm leftMulOpCLM commute_leftMulOpCLM ev1Op hφ rfl fun d ↦ ?_
  rw [ev1Op_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hw : (NormedSpace.exp (leftMulOpCLM (φ q))) (finCLE 1) = finCLE (expA (φ q)) := by
    rw [expA_eq_ev1Op, ev1Op_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [hw, leftMulOpCLM_apply, ContinuousLinearEquiv.symm_apply_apply, mul_comm]

private lemma hasPreTwistedDerivAt_exp_neg {φ : Euclid3 → A} {q : Euclid3}
    (hφ : DifferentiableAt ℝ φ q) :
    HasPreTwistedDerivAt φ (fun p ↦ expA (-φ p)) (-expA (-φ q)) q := by
  have hn := (hasPreTwistedDerivAt_self hφ).neg
  have he := hasPreTwistedDerivAt_exp hn.2.1
  exact ⟨hφ, he.2.1, fun v ↦ by rw [he.2.2 v, hn.2.2 v]; ring⟩

/-- Pointwise `φ𝔸`-derivative of `preTwistedCosh φ`: its `φ𝔸`-derivative is `preTwistedSinh φ q`. -/
theorem hasPreTwistedDerivAt_cosh {φ : Euclid3 → A} {q : Euclid3} (hφ : DifferentiableAt ℝ φ q) :
    HasPreTwistedDerivAt φ (preTwistedCosh φ) (preTwistedSinh φ q) q := by
  have h := ((hasPreTwistedDerivAt_exp hφ).add (hasPreTwistedDerivAt_exp_neg hφ)).const_smul 2⁻¹
  change HasPreTwistedDerivAt φ (fun p ↦ coshA (φ p)) (sinhA (φ q)) q
  have hfun : (fun p ↦ coshA (φ p)) = fun p ↦ (2⁻¹ : ℝ) • (expA (φ p) + expA (-φ p)) :=
    funext fun p ↦ coshA_def (φ p)
  rw [hfun, sinhA_def, sub_eq_add_neg]; exact h

/-- Pointwise `φ𝔸`-derivative of `preTwistedSinh φ`: its `φ𝔸`-derivative is `preTwistedCosh φ q`. -/
theorem hasPreTwistedDerivAt_sinh {φ : Euclid3 → A} {q : Euclid3} (hφ : DifferentiableAt ℝ φ q) :
    HasPreTwistedDerivAt φ (preTwistedSinh φ) (preTwistedCosh φ q) q := by
  have h := ((hasPreTwistedDerivAt_exp hφ).sub (hasPreTwistedDerivAt_exp_neg hφ)).const_smul 2⁻¹
  change HasPreTwistedDerivAt φ (fun p ↦ sinhA (φ p)) (coshA (φ q)) q
  have hfun : (fun p ↦ sinhA (φ p)) = fun p ↦ (2⁻¹ : ℝ) • (expA (φ p) - expA (-φ p)) :=
    funext fun p ↦ sinhA_def (φ p)
  rw [hfun, coshA_def, ← sub_neg_eq_add]; exact h

/-- Pointwise `φ𝔸`-derivative of `preTwistedCos φ`: its `φ𝔸`-derivative is `-preTwistedSin φ q`. -/
theorem hasPreTwistedDerivAt_cos {φ : Euclid3 → A} {q : Euclid3} (hφ : DifferentiableAt ℝ φ q) :
    HasPreTwistedDerivAt φ (preTwistedCos φ) (-preTwistedSin φ q) q := by
  refine hasPreTwistedDerivAt_of_exp_clm rotGenOpCLM commute_rotGenOpCLM _ hφ rfl fun d ↦ ?_
  rw [evRotOp_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    rotGenOpCLM_apply, ContinuousLinearMap.coe_fst']
  have hz2 : ((NormedSpace.exp (rotGenOpCLM (φ q))) (finCLE 1, 0)).2 = finCLE (sinA (φ q)) := by
    change _ = finCLE (evRotOp _ _)
    rw [evRotOp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.apply_symm_apply]
  rw [hz2, map_neg, leftMulOpCLM_apply, ContinuousLinearEquiv.symm_apply_apply, mul_comm, neg_mul]

/-- Pointwise `φ𝔸`-derivative of `preTwistedSin φ`: its `φ𝔸`-derivative is `preTwistedCos φ q`. -/
theorem hasPreTwistedDerivAt_sin {φ : Euclid3 → A} {q : Euclid3} (hφ : DifferentiableAt ℝ φ q) :
    HasPreTwistedDerivAt φ (preTwistedSin φ) (preTwistedCos φ q) q := by
  refine hasPreTwistedDerivAt_of_exp_clm rotGenOpCLM commute_rotGenOpCLM _ hφ rfl fun d ↦ ?_
  rw [evRotOp_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    rotGenOpCLM_apply, ContinuousLinearMap.coe_snd']
  have hz1 : ((NormedSpace.exp (rotGenOpCLM (φ q))) (finCLE 1, 0)).1 = finCLE (cosA (φ q)) := by
    change _ = finCLE (evRotOp _ _)
    rw [evRotOp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearEquiv.apply_symm_apply]
  rw [hz1, leftMulOpCLM_apply, ContinuousLinearEquiv.symm_apply_apply, mul_comm]

/-- `preTwistedExp φ` has `n`-th order pre-twisted `φ𝔸`-derivative `preTwistedExp φ` for all `n`. -/
theorem hasIteratedPreTwistedDerivOn_exp (n : ℕ) {φ : Euclid3 → A} {U : Set Euclid3}
    (hφ : ∀ q ∈ U, DifferentiableAt ℝ φ q) :
    HasIteratedPreTwistedDerivOn n φ (preTwistedExp φ) (preTwistedExp φ) U :=
  hasIteratedPreTwistedDerivOn_of_seq (fun _ ↦ preTwistedExp φ)
    (fun _ q hq ↦ hasPreTwistedDerivAt_exp (hφ q hq)) n

private lemma exists_hasIteratedPreTwistedDerivOn_trig_aux (n : ℕ) {φ : Euclid3 → A}
    {U : Set Euclid3} (hφ : ∀ q ∈ U, DifferentiableAt ℝ φ q) :
    (∃ G, HasIteratedPreTwistedDerivOn n φ (preTwistedCos φ) G U) ∧
      (∃ G, HasIteratedPreTwistedDerivOn n φ (preTwistedSin φ) G U) ∧
      (∃ G, HasIteratedPreTwistedDerivOn n φ (fun q ↦ -preTwistedCos φ q) G U) ∧
      (∃ G, HasIteratedPreTwistedDerivOn n φ (fun q ↦ -preTwistedSin φ q) G U) := by
  induction n with
  | zero => exact ⟨⟨_, fun _ _ ↦ rfl⟩, ⟨_, fun _ _ ↦ rfl⟩, ⟨_, fun _ _ ↦ rfl⟩, ⟨_, fun _ _ ↦ rfl⟩⟩
  | succ n ih =>
    rcases ih with ⟨⟨Gc, hGc⟩, ⟨Gs, hGs⟩, ⟨Gnc, hGnc⟩, ⟨Gns, hGns⟩⟩
    exact ⟨⟨Gns, _, fun q hq ↦ hasPreTwistedDerivAt_cos (hφ q hq), hGns⟩,
      ⟨Gc, _, fun q hq ↦ hasPreTwistedDerivAt_sin (hφ q hq), hGc⟩,
      ⟨Gs, _, fun q hq ↦ by simpa using (hasPreTwistedDerivAt_cos (hφ q hq)).neg, hGs⟩,
      ⟨Gnc, _, fun q hq ↦ (hasPreTwistedDerivAt_sin (hφ q hq)).neg, hGnc⟩⟩

/-- `preTwistedCos φ` admits `n`-th order pre-twisted `φ𝔸`-derivatives for all `n : ℕ`. -/
theorem exists_hasIteratedPreTwistedDerivOn_cos (n : ℕ) {φ : Euclid3 → A} {U : Set Euclid3}
    (hφ : ∀ q ∈ U, DifferentiableAt ℝ φ q) :
    ∃ G : Euclid3 → A, HasIteratedPreTwistedDerivOn n φ (preTwistedCos φ) G U :=
  (exists_hasIteratedPreTwistedDerivOn_trig_aux n hφ).1

/-- `preTwistedSin φ` admits `n`-th order pre-twisted `φ𝔸`-derivatives for all `n : ℕ`. -/
theorem exists_hasIteratedPreTwistedDerivOn_sin (n : ℕ) {φ : Euclid3 → A} {U : Set Euclid3}
    (hφ : ∀ q ∈ U, DifferentiableAt ℝ φ q) :
    ∃ G : Euclid3 → A, HasIteratedPreTwistedDerivOn n φ (preTwistedSin φ) G U :=
  (exists_hasIteratedPreTwistedDerivOn_trig_aux n hφ).2.1

private lemma exists_hasIteratedPreTwistedDerivOn_hyp_aux (n : ℕ) {φ : Euclid3 → A}
    {U : Set Euclid3} (hφ : ∀ q ∈ U, DifferentiableAt ℝ φ q) :
    (∃ G, HasIteratedPreTwistedDerivOn n φ (preTwistedCosh φ) G U) ∧
      (∃ G, HasIteratedPreTwistedDerivOn n φ (preTwistedSinh φ) G U) := by
  induction n with
  | zero => exact ⟨⟨_, fun _ _ ↦ rfl⟩, ⟨_, fun _ _ ↦ rfl⟩⟩
  | succ n ih =>
    rcases ih with ⟨⟨Gch, hGch⟩, ⟨Gsh, hGsh⟩⟩
    exact ⟨⟨Gsh, _, fun q hq ↦ hasPreTwistedDerivAt_cosh (hφ q hq), hGsh⟩,
      ⟨Gch, _, fun q hq ↦ hasPreTwistedDerivAt_sinh (hφ q hq), hGch⟩⟩

/-- `preTwistedCosh φ` admits `n`-th order pre-twisted `φ𝔸`-derivatives for all `n : ℕ`. -/
theorem exists_hasIteratedPreTwistedDerivOn_cosh (n : ℕ) {φ : Euclid3 → A} {U : Set Euclid3}
    (hφ : ∀ q ∈ U, DifferentiableAt ℝ φ q) :
    ∃ G : Euclid3 → A, HasIteratedPreTwistedDerivOn n φ (preTwistedCosh φ) G U :=
  (exists_hasIteratedPreTwistedDerivOn_hyp_aux n hφ).1

/-- `preTwistedSinh φ` admits `n`-th order pre-twisted `φ𝔸`-derivatives for all `n : ℕ`. -/
theorem exists_hasIteratedPreTwistedDerivOn_sinh (n : ℕ) {φ : Euclid3 → A} {U : Set Euclid3}
    (hφ : ∀ q ∈ U, DifferentiableAt ℝ φ q) :
    ∃ G : Euclid3 → A, HasIteratedPreTwistedDerivOn n φ (preTwistedSinh φ) G U :=
  (exists_hasIteratedPreTwistedDerivOn_hyp_aux n hφ).2
end FiniteDimAlgebraCalculus

/-! ### Failure of the naive chain rule for pre-twisted `φ𝔸`-differentiability -/

/-- Concrete witness confirming that pre-twisted `φ𝔸`-differentiability does not satisfy the naive
chain rule when `φ ≠ id`: on `A = Fin 3 → ℝ`, there exists a linear isomorphism `φ` such that
`F = φ` has `φ𝔸`-derivative `1` everywhere, yet `q ↦ F (WithLp.toLp 2 (φ q))` is not
`φ𝔸`-differentiable at `0`. -/
theorem exists_preTwisted_chain_rule_counterexample :
    ∃ (φ F : Euclid3 → Fin 3 → ℝ), Function.Bijective φ ∧
      HasPreTwistedDerivOn φ F (fun _ ↦ 1) Set.univ ∧
      ¬∃ C : Fin 3 → ℝ, HasPreTwistedDerivAt φ (fun q ↦ F (WithLp.toLp 2 (φ q))) C 0 := by
  let L : Euclid3 →L[ℝ] Fin 3 → ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ ![q 0 + q 1, q 0 - q 1, q 2]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r q ↦ by ext i; fin_cases i <;> simp <;> ring }
  refine ⟨L, L, ⟨fun p q hpq ↦ ?_, fun y ↦ ?_⟩,
    fun _ _ ↦ hasPreTwistedDerivAt_self L.differentiableAt, ?_⟩
  · have h0 := congrFun hpq 0; have h1 := congrFun hpq 1; have h2 := congrFun hpq 2
    simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h0 h1 h2
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  · refine ⟨WithLp.toLp 2 ![(y 0 + y 1) / 2, (y 0 - y 1) / 2, y 2], ?_⟩
    ext i; fin_cases i <;> simp [L] <;> ring
  · rintro ⟨C, _, _, hC⟩
    let toLpCLM : (Fin 3 → ℝ) →L[ℝ] Euclid3 :=
      LinearMap.toContinuousLinearMap (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
    have hcomp_eq : (fun q ↦ L (WithLp.toLp 2 (L q))) = L.comp (toLpCLM.comp L) := rfl
    have he0 := hC (EuclideanSpace.single 0 1); have he1 := hC (EuclideanSpace.single 1 1)
    rw [hcomp_eq, ContinuousLinearMap.fderiv, L.fderiv] at he0 he1
    have h00 := congrFun he0 0; have h10 := congrFun he1 0
    simp [L, toLpCLM] at h00 h10; linarith

/-! ### Pre-twisted Cauchy–Riemann equations and second partial derivatives -/

section PreTwistedCR
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CommMonoid A]

/-- The pre-twisted Cauchy–Riemann system at `q : Euclid3`. -/
def SatisfiesPreTwistedCR (φ F : Euclid3 → A) (q : Euclid3) : Prop :=
  vecPartialDeriv 1 φ q * vecPartialDeriv 0 F q = vecPartialDeriv 0 φ q * vecPartialDeriv 1 F q ∧
    vecPartialDeriv 2 φ q * vecPartialDeriv 0 F q = vecPartialDeriv 0 φ q * vecPartialDeriv 2 F q ∧
    vecPartialDeriv 2 φ q * vecPartialDeriv 1 F q = vecPartialDeriv 1 φ q * vecPartialDeriv 2 F q

@[simp, grind =] theorem satisfiesPreTwistedCR_iff (φ F : Euclid3 → A) (q : Euclid3) :
    SatisfiesPreTwistedCR φ F q ↔
      vecPartialDeriv 1 φ q * vecPartialDeriv 0 F q =
          vecPartialDeriv 0 φ q * vecPartialDeriv 1 F q ∧
        vecPartialDeriv 2 φ q * vecPartialDeriv 0 F q =
          vecPartialDeriv 0 φ q * vecPartialDeriv 2 F q ∧
        vecPartialDeriv 2 φ q * vecPartialDeriv 1 F q =
          vecPartialDeriv 1 φ q * vecPartialDeriv 2 F q := Iff.rfl

/-- First-order partial derivative formula `∂_i F(q) = F' * ∂_i φ(q)`. -/
theorem HasPreTwistedDerivAt.vecPartialDeriv_eq {φ F : Euclid3 → A} {F' : A} {q : Euclid3}
    (h : HasPreTwistedDerivAt φ F F' q) (i : Fin 3) :
    vecPartialDeriv i F q = F' * vecPartialDeriv i φ q := by
  rw [vecPartialDeriv_eq_fderiv, vecPartialDeriv_eq_fderiv, h.2.2 (EuclideanSpace.single i 1)]

/-- Necessity of the pre-twisted Cauchy–Riemann equations. -/
theorem HasPreTwistedDerivAt.satisfiesPreTwistedCR {φ F : Euclid3 → A} {F' : A} {q : Euclid3}
    (h : HasPreTwistedDerivAt φ F F' q) : SatisfiesPreTwistedCR φ F q := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [h.vecPartialDeriv_eq, h.vecPartialDeriv_eq] <;> ac_rfl

private lemma satisfiesPreTwistedCR_comm_all {φ F : Euclid3 → A} {q : Euclid3}
    (hcr : SatisfiesPreTwistedCR φ F q) (i j : Fin 3) :
    vecPartialDeriv j F q * vecPartialDeriv i φ q =
      vecPartialDeriv i F q * vecPartialDeriv j φ q := by
  rcases hcr with ⟨h01, h02, h12⟩
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [mul_comm (vecPartialDeriv 1 F q), ← h01, mul_comm]
  · rw [mul_comm (vecPartialDeriv 2 F q), ← h02, mul_comm]
  · rw [mul_comm (vecPartialDeriv 0 F q), h01, mul_comm]
  · rw [mul_comm (vecPartialDeriv 2 F q), ← h12, mul_comm]
  · rw [mul_comm (vecPartialDeriv 0 F q), h02, mul_comm]
  · rw [mul_comm (vecPartialDeriv 1 F q), h12, mul_comm]

variable [LeftDistribClass A] [IsScalarTower ℝ A A]

omit [NormedSpace ℝ A] [IsScalarTower ℝ A A] in
private lemma right_distrib_alg (a b c : A) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
omit [LeftDistribClass A] in
private lemma mul_smul_comm_alg (r : ℝ) (a b : A) : a * (r • b) = r • (a * b) := by
  rw [mul_comm, smul_mul_assoc, mul_comm b a]
omit [NormedSpace ℝ A] [IsScalarTower ℝ A A] in
private lemma sum3_mul_sum3 (f g : Fin 3 → A) :
    (∑ i : Fin 3, f i) * (∑ j : Fin 3, g j) = ∑ i : Fin 3, ∑ j : Fin 3, f i * g j := by
  simp only [Fin.sum_univ_three, right_distrib_alg, left_distrib]; abel

/-- **Pre-twisted Cauchy–Riemann equivalence theorem**: if `φ` and `F` are `ℝ`-differentiable at
`q` and `1 ∈ Set.range (fderiv ℝ φ q)`, then `(∃ F', HasPreTwistedDerivAt φ F F' q)` iff
`SatisfiesPreTwistedCR φ F q`. -/
theorem exists_hasPreTwistedDerivAt_iff_satisfiesPreTwistedCR {φ F : Euclid3 → A} {q : Euclid3}
    (hφ : DifferentiableAt ℝ φ q) (hF : DifferentiableAt ℝ F q)
    (h1 : (1 : A) ∈ Set.range (fderiv ℝ φ q)) :
    (∃ F' : A, HasPreTwistedDerivAt φ F F' q) ↔ SatisfiesPreTwistedCR φ F q := by
  refine ⟨fun ⟨F', h⟩ ↦ h.satisfiesPreTwistedCR, fun hcr ↦ ?_⟩
  rcases h1 with ⟨u, hu⟩; refine ⟨fderiv ℝ F q u, hφ, hF, fun v ↦ ?_⟩
  have h1_sum : ∑ j : Fin 3, u j • vecPartialDeriv j φ q = 1 := by
    rw [← fderiv_apply_eq_sum_vecPartialDeriv φ q u, hu]
  calc fderiv ℝ F q v
      = (∑ i : Fin 3, v i • vecPartialDeriv i F q) *
          (∑ j : Fin 3, u j • vecPartialDeriv j φ q) := by
        rw [h1_sum, mul_one, fderiv_apply_eq_sum_vecPartialDeriv]
    _ = ∑ i : Fin 3, ∑ j : Fin 3,
          (v i * u j) • (vecPartialDeriv i F q * vecPartialDeriv j φ q) := by
        rw [sum3_mul_sum3]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          by rw [smul_mul_assoc, mul_smul_comm_alg, smul_smul]
    _ = ∑ j : Fin 3, ∑ i : Fin 3,
          (u j * v i) • (vecPartialDeriv j F q * vecPartialDeriv i φ q) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
          by rw [mul_comm (u j) (v i), satisfiesPreTwistedCR_comm_all hcr i j]
    _ = (∑ j : Fin 3, u j • vecPartialDeriv j F q) *
          (∑ i : Fin 3, v i • vecPartialDeriv i φ q) := by
        rw [sum3_mul_sum3]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
          by rw [smul_mul_assoc, mul_smul_comm_alg, smul_smul]
    _ = fderiv ℝ F q u * fderiv ℝ φ q v := by
        rw [← fderiv_apply_eq_sum_vecPartialDeriv, ← fderiv_apply_eq_sum_vecPartialDeriv]

section SecondPartials
variable [ContinuousMul A]

/-- **Second-order partial derivative formula** (`\eqref{sp:xx:xy:yy:lineal}`) for `φ` with
constant Fréchet derivative on an open set `U`. -/
theorem vecPartialDeriv_vecPartialDeriv_eq_of_const_fderiv
    {φ F F' : Euclid3 → A} {F'' : A} {U : Set Euclid3} {q : Euclid3}
    (hU : IsOpen U) (hq : q ∈ U) (hφ_const : ∀ p ∈ U, fderiv ℝ φ p = fderiv ℝ φ q)
    (hF' : HasPreTwistedDerivOn φ F F' U) (hF'' : HasPreTwistedDerivAt φ F' F'' q) (i j : Fin 3) :
    vecPartialDeriv i (vecPartialDeriv j F) q =
      F'' * vecPartialDeriv i φ q * vecPartialDeriv j φ q := by
  let cj : A := vecPartialDeriv j φ q
  let mulR : A →L[ℝ] A :=
    { toFun := fun a ↦ a * cj, map_add' := fun a b ↦ right_distrib_alg a b cj,
      map_smul' := fun r a ↦ smul_mul_assoc r a cj, cont := continuous_id.mul continuous_const }
  have heq : vecPartialDeriv j F =ᶠ[𝓝 q] fun p ↦ mulR (F' p) := by
    filter_upwards [hU.mem_nhds hq] with p hp
    change vecPartialDeriv j F p = F' p * vecPartialDeriv j φ q
    rw [(hF' p hp).vecPartialDeriv_eq j, vecPartialDeriv_eq_fderiv, vecPartialDeriv_eq_fderiv,
      hφ_const p hp]
  rw [vecPartialDeriv_congr_eventuallyEq heq i, vecPartialDeriv_clm_comp mulR hF''.2.1 i,
    hF''.vecPartialDeriv_eq i]; rfl

/-- Repaired diagonal `(1, 1)` second partial derivative formula `F_{yy} = F'' * φ_y ^ 2`. -/
theorem vecPartialDeriv_one_one_of_const_fderiv {φ F F' : Euclid3 → A} {F'' : A}
    {U : Set Euclid3} {q : Euclid3} (hU : IsOpen U) (hq : q ∈ U)
    (hφ_const : ∀ p ∈ U, fderiv ℝ φ p = fderiv ℝ φ q)
    (hF' : HasPreTwistedDerivOn φ F F' U) (hF'' : HasPreTwistedDerivAt φ F' F'' q) :
    vecPartialDeriv 1 (vecPartialDeriv 1 F) q = F'' * vecPartialDeriv 1 φ q ^ 2 := by
  rw [vecPartialDeriv_vecPartialDeriv_eq_of_const_fderiv hU hq hφ_const hF' hF'' 1 1, sq, mul_assoc]

/-- All six second-order partial derivative identities of `\eqref{sp:xx:xy:yy:lineal}` (with the
repaired `F_{yy} = F'' * φ_y ^ 2` entry). -/
theorem second_vecPartialDeriv_system_of_const_fderiv {φ F F' : Euclid3 → A} {F'' : A}
    {U : Set Euclid3} {q : Euclid3} (hU : IsOpen U) (hq : q ∈ U)
    (hφ_const : ∀ p ∈ U, fderiv ℝ φ p = fderiv ℝ φ q)
    (hF' : HasPreTwistedDerivOn φ F F' U) (hF'' : HasPreTwistedDerivAt φ F' F'' q) :
    vecPartialDeriv 0 (vecPartialDeriv 0 F) q = F'' * vecPartialDeriv 0 φ q ^ 2 ∧
      vecPartialDeriv 1 (vecPartialDeriv 1 F) q = F'' * vecPartialDeriv 1 φ q ^ 2 ∧
      vecPartialDeriv 2 (vecPartialDeriv 2 F) q = F'' * vecPartialDeriv 2 φ q ^ 2 ∧
      vecPartialDeriv 0 (vecPartialDeriv 1 F) q =
        F'' * vecPartialDeriv 0 φ q * vecPartialDeriv 1 φ q ∧
      vecPartialDeriv 0 (vecPartialDeriv 2 F) q =
        F'' * vecPartialDeriv 0 φ q * vecPartialDeriv 2 φ q ∧
      vecPartialDeriv 1 (vecPartialDeriv 2 F) q =
        F'' * vecPartialDeriv 1 φ q * vecPartialDeriv 2 φ q := by
  have h := vecPartialDeriv_vecPartialDeriv_eq_of_const_fderiv hU hq hφ_const hF' hF''
  exact ⟨by rw [h 0 0, sq, mul_assoc], by rw [h 1 1, sq, mul_assoc], by rw [h 2 2, sq, mul_assoc],
    h 0 1, h 0 2, h 1 2⟩

omit [CommMonoid A] [LeftDistribClass A] [IsScalarTower ℝ A A] [ContinuousMul A] in
private lemma const_fderiv_of_affine (L : Euclid3 →ₗ[ℝ] A) (k : A) (p q : Euclid3) :
    fderiv ℝ (fun r ↦ L r + k) p = fderiv ℝ (fun r ↦ L r + k) q := by
  let Lc : Euclid3 →L[ℝ] A := LinearMap.toContinuousLinearMap L
  have hfun : (fun r ↦ L r + k) = fun r ↦ Lc r + k := rfl
  rw [hfun, (Lc.hasFDerivAt.add_const k).fderiv, (Lc.hasFDerivAt.add_const k).fderiv]

/-- Specialization of `vecPartialDeriv_vecPartialDeriv_eq_of_const_fderiv` to `φ r = L r + k`. -/
theorem vecPartialDeriv_vecPartialDeriv_eq_of_affine
    (L : Euclid3 →ₗ[ℝ] A) (k : A) {F F' : Euclid3 → A} {F'' : A} {U : Set Euclid3} {q : Euclid3}
    (hU : IsOpen U) (hq : q ∈ U) (hF' : HasPreTwistedDerivOn (fun r ↦ L r + k) F F' U)
    (hF'' : HasPreTwistedDerivAt (fun r ↦ L r + k) F' F'' q) (i j : Fin 3) :
    vecPartialDeriv i (vecPartialDeriv j F) q =
      F'' * vecPartialDeriv i (fun r ↦ L r + k) q * vecPartialDeriv j (fun r ↦ L r + k) q :=
  vecPartialDeriv_vecPartialDeriv_eq_of_const_fderiv hU hq
    (fun p _ ↦ const_fderiv_of_affine L k p q) hF' hF'' i j

/-- Repaired `(1, 1)` affine second-derivative identity `F_{yy} = F'' * φ_y ^ 2`. -/
theorem vecPartialDeriv_one_one_of_affine
    (L : Euclid3 →ₗ[ℝ] A) (k : A) {F F' : Euclid3 → A} {F'' : A} {U : Set Euclid3} {q : Euclid3}
    (hU : IsOpen U) (hq : q ∈ U) (hF' : HasPreTwistedDerivOn (fun r ↦ L r + k) F F' U)
    (hF'' : HasPreTwistedDerivAt (fun r ↦ L r + k) F' F'' q) :
    vecPartialDeriv 1 (vecPartialDeriv 1 F) q =
      F'' * vecPartialDeriv 1 (fun r ↦ L r + k) q ^ 2 :=
  vecPartialDeriv_one_one_of_const_fderiv hU hq
    (fun p _ ↦ const_fderiv_of_affine L k p q) hF' hF''

/-- **General `φ`-harmonicity theorem**: if `φ` has constant Fréchet derivative on an open set `U`,
`φ_x(q)^2 + φ_y(q)^2 + φ_z(q)^2 = 0`, and `F` is `C²` at `q ∈ U` with
`HasPreTwistedDerivOn φ F F' U` and `HasPreTwistedDerivAt φ F' F'' q`, then `ΔF(q) = 0`. -/
theorem laplacian_eq_zero_of_sum_sq_eq_zero
    {φ F F' : Euclid3 → A} {F'' : A} {U : Set Euclid3} {q : Euclid3}
    (hU : IsOpen U) (hq : q ∈ U) (hφ_const : ∀ p ∈ U, fderiv ℝ φ p = fderiv ℝ φ q)
    (hφ_harm :
      vecPartialDeriv 0 φ q ^ 2 + vecPartialDeriv 1 φ q ^ 2 + vecPartialDeriv 2 φ q ^ 2 = 0)
    (hF2 : ContDiffAt ℝ 2 F q)
    (hF' : HasPreTwistedDerivOn φ F F' U) (hF'' : HasPreTwistedDerivAt φ F' F'' q) :
    Laplacian.laplacian F q = 0 := by
  have h := second_vecPartialDeriv_system_of_const_fderiv hU hq hφ_const hF' hF''
  have hm0 : F'' * 0 = 0 := by
    calc F'' * 0 = ((0 : ℝ) • (1 : A)) * F'' := by rw [zero_smul, mul_comm]
      _ = 0 := by rw [smul_mul_assoc, one_mul, zero_smul]
  rw [laplacian_eq_sum_vecPartialDeriv hF2, h.1, h.2.1, h.2.2.1, ← left_distrib, ← left_distrib,
    hφ_harm, hm0]
end SecondPartials
end PreTwistedCR

end Papers.arxiv_2312_05093
