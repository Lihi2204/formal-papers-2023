module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praveen Dennis Xavier, "Towards a dual
   formulation of quantum gravity via metric-curvature bijections", arXiv:2309.09391 (v1),
   https://arxiv.org/abs/2309.09391v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09391.CartanRadial
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Commutator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Constructions.UnitInterval

/-!
# Vielbein Coframes, Dual Frames, and Induced Metrics

Formalizes the vielbein coframe/dual-frame setup, coordinate matrices, metric construction
`\eqref{me}`, and coframe contraction identities from Section 4.1
of `arXiv:2309.09391v1`.

## Main declarations

* `Papers.arxiv_2309_09391.E` and `Papers.arxiv_2309_09391.SmoothMatrixOn`: Euclidean
  coordinate spaces and entrywise `C^∞` matrix fields.
* `Papers.arxiv_2309_09391.vielbeinCLM`, `Papers.arxiv_2309_09391.vielbeinOfCLM`,
  `Papers.arxiv_2309_09391.vielbeinForm`, `Papers.arxiv_2309_09391.vielbeinMatrix`:
  vielbein linear operators, scalar coframe 1-forms, and coordinate matrices.
* `Papers.arxiv_2309_09391.IsInvertibleVielbein` and `Papers.arxiv_2309_09391.dualVec`:
  invertibility and dual frame vectors `e_a` satisfying `e^a(e_b) = δ^a_b`.
* `Papers.arxiv_2309_09391.metricFromVielbein` and
  `Papers.arxiv_2309_09391.metricFromVielbein_posDef`: the induced Riemannian metric
  `g_{μν} = e^a_μ e^a_ν` (`\eqref{me}`).
* `Papers.arxiv_2309_09391.sum_wedge_vielbeinForm_curryLeft_dualVec`: the coframe contraction
  identity `∑ b, e^b ∧ ι_{e_b} η = (p + 1) • η`.

## Source correspondence

* `main.tex` (`arXiv:2309.09391v1`), Section 4.1 (`\label{gr}`,
  lines 358–382) and Section 7 (`\eqref{me}`, line 548).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_09391

open ContinuousAlternatingMap Filter MeasureTheory Set TauCeti
open scoped RealInnerProductSpace Topology unitInterval

section CoordinatesAndIntegrals

/-- The `d`-dimensional Euclidean coordinate space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Ray membership on a set star-convex at `0`. -/
theorem mem_starConvex_ray {F : Type*} [AddCommGroup F] [Module ℝ F] {U : Set F}
    (hs : StarConvex ℝ (0 : F) U) {x : F} (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • x ∈ U := by
  simpa only [AffineMap.lineMap_apply_module', sub_zero, smul_zero, add_zero] using
    hs.segment_subset hx (lineMap_mem_segment ℝ (0 : F) x ht)

/-- Postcomposing a `C^n` alternating form field by a continuous linear map preserves `C^n`. -/
theorem contDiffOn_compCLM {d k : ℕ} {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {n : WithTop ℕ∞} {U : Set (E d)} {α : E d → E d [⋀^Fin k]→L[ℝ] F}
    (hα : ContDiffOn ℝ n α U) :
    ContDiffOn ℝ n (fun x ↦ L.compContinuousAlternatingMap (α x)) U :=
  ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (E d) F G (Fin k)
    L).contDiff.comp_contDiffOn hα).congr fun _ _ ↦ rfl

/-- Standard orthonormal basis expansion on `E d`. -/
theorem eq_sum_basisFun {d : ℕ} (v : E d) :
    v = ∑ i : Fin d, v i • EuclideanSpace.basisFun (Fin d) ℝ i := by
  simpa only [EuclideanSpace.basisFun_inner] using
    ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' v).symm

/-- A matrix-valued field on `U ⊆ E d` is smooth (`C^∞`) when its induced Euclidean operator
field is `C^∞` on `U`. -/
def SmoothMatrixOn {d : ℕ} (g : E d → Matrix (Fin d) (Fin d) ℝ) (U : Set (E d)) : Prop :=
  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g x)) U

theorem smoothMatrixOn_def {d : ℕ} (g : E d → Matrix (Fin d) (Fin d) ℝ) (U : Set (E d)) :
    SmoothMatrixOn g U =
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g x)) U :=
  (rfl)

@[simp]
theorem smoothMatrixOn_iff {d : ℕ} (g : E d → Matrix (Fin d) (Fin d) ℝ) (U : Set (E d)) :
    SmoothMatrixOn g U ↔
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g x)) U :=
  Iff.rfl

private def basisRankOne {d : ℕ} (μ ν : Fin d) : E d →L[ℝ] E d :=
  (EuclideanSpace.proj ν).smulRight (EuclideanSpace.basisFun (Fin d) ℝ μ)

private lemma toEuclideanCLM_eq_sum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A =
      ∑ μ : Fin d, ∑ ν : Fin d, A μ ν • basisRankOne μ ν := by
  ext v a
  simp only [Matrix.toEuclideanCLM_apply_apply, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul,
    basisRankOne, ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj,
    EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- A matrix field is `C^∞` on `U` if and only if each matrix entry is `C^∞` on `U`. -/
theorem smoothMatrixOn_iff_entrywise {d : ℕ} {g : E d → Matrix (Fin d) (Fin d) ℝ}
    {U : Set (E d)} :
    SmoothMatrixOn g U ↔
      ∀ μ ν, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x ↦ g x μ ν) U := by
  rw [smoothMatrixOn_def]
  refine ⟨fun hg μ ν ↦ ?_, fun hg ↦ ?_⟩
  · let L : (E d →L[ℝ] E d) →L[ℝ] ℝ :=
      (EuclideanSpace.proj μ).comp
        (ContinuousLinearMap.apply ℝ (E d) (EuclideanSpace.basisFun (Fin d) ℝ ν))
    have heq : (fun x ↦ g x μ ν) = fun x ↦ L (Matrix.toEuclideanCLM (𝕜 := ℝ) (g x)) := by
      ext x
      simp [L, EuclideanSpace.basisFun_apply]
    rw [heq]
    exact L.contDiff.comp_contDiffOn hg
  · have heq : (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (g x)) =
        fun x ↦ ∑ μ : Fin d, ∑ ν : Fin d, g x μ ν • basisRankOne μ ν :=
      funext fun x ↦ toEuclideanCLM_eq_sum (g x)
    rw [heq]
    exact ContDiffOn.sum fun μ _ ↦ ContDiffOn.sum fun ν _ ↦ (hg μ ν).smul contDiffOn_const

/-- Smoothness (`C^n`) of a parametric interval integral over `[0, 1]`. -/
theorem contDiffOn_intervalIntegral_unit {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {W : Set (E d × ℝ)} (hW : IsOpen W) {U : Set (E d)}
    (hUW : U ×ˢ Icc (0 : ℝ) 1 ⊆ W) {F : E d × ℝ → G} {n : ℕ∞}
    (hF : ContDiffOn ℝ n F W) :
    ContDiffOn ℝ n (fun x ↦ ∫ t in (0 : ℝ)..1, F (x, t)) U := by
  have h1 : Integrable (fun _ : I ↦ (1 : ℝ)) volume := integrable_const (1 : ℝ)
  refine (contDiffOn_integral_smul_of_contDiffOn (μ := (volume : Measure I)) h1
    continuous_subtype_val hW hF fun x hx y ↦ hUW ⟨hx, y.2⟩).congr fun x _ ↦ ?_
  simp only [one_smul, intervalIntegral_eq_integral_unitInterval]

/-- Differentiation under a parametric interval integral over `[0, 1]`. -/
theorem hasFDerivAt_intervalIntegral_unit {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {W : Set (E d × ℝ)} (hW : IsOpen W) {x₀ : E d}
    (hx₀ : ∀ t : I, (x₀, (t : ℝ)) ∈ W) {F : E d × ℝ → G} (hF : ContDiffOn ℝ 1 F W) :
    HasFDerivAt (fun x ↦ ∫ t in (0 : ℝ)..1, F (x, t))
      (∫ t in (0 : ℝ)..1, fderiv ℝ (fun x ↦ F (x, t)) x₀) x₀ := by
  have h1 : Integrable (fun _ : I ↦ (1 : ℝ)) volume := integrable_const (1 : ℝ)
  have hd := hasFDerivAt_integral_smul_of_contDiffOn (μ := (volume : Measure I)) h1
    continuous_subtype_val hW hF hx₀
  have hfn : (fun x ↦ ∫ y : I, (1 : ℝ) • F (x, (y : ℝ))) =
      fun x ↦ ∫ t in (0 : ℝ)..1, F (x, t) := by
    ext x; simp only [one_smul, intervalIntegral_eq_integral_unitInterval]
  have hfdrv : (∫ y : I, (1 : ℝ) • fderiv ℝ (fun x ↦ F (x, (y : ℝ))) x₀) =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fun x ↦ F (x, t)) x₀ := by
    simp only [one_smul, intervalIntegral_eq_integral_unitInterval]
  simpa only [hfn, hfdrv] using hd

end CoordinatesAndIntegrals

section VielbeinFormalism

/-- The continuous linear operator `E d →L[ℝ] E d` corresponding to a vielbein 1-form at `x`. -/
def vielbeinCLM {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (x : E d) : E d →L[ℝ] E d :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := E d) (F := E d) (0 : Fin 1)).symm (e x)

theorem vielbeinCLM_def {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (x : E d) :
    vielbeinCLM e x = (ofSubsingletonLIE (𝕜 := ℝ) (E := E d) (F := E d) (0 : Fin 1)).symm (e x) :=
  (rfl)

@[simp]
theorem vielbeinCLM_apply {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (x v : E d) :
    vielbeinCLM e x v = e x ![v] := by
  rw [vielbeinCLM_def]
  change (ofSubsingleton ℝ (E d) (E d) (0 : Fin 1)).symm (e x) v = e x ![v]
  rw [ofSubsingleton_symm_apply_apply]
  congr 1; ext i; fin_cases i; rfl

theorem contDiffOn_vielbeinCLM {d : ℕ} {n : WithTop ℕ∞}
    {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} {U : Set (E d)} (he : ContDiffOn ℝ n e U) :
    ContDiffOn ℝ n (vielbeinCLM e) U := by
  let L :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := E d) (F := E d) (0 : Fin 1)).symm.toContinuousLinearEquiv
  exact L.contDiff.comp_contDiffOn he

/-- The vielbein 1-form associated to a field of linear operators `E d →L[ℝ] E d`. -/
def vielbeinOfCLM {d : ℕ} (T : E d → (E d →L[ℝ] E d)) (x : E d) :
    E d [⋀^Fin 1]→L[ℝ] E d :=
  ofSubsingleton ℝ (E d) (E d) 0 (T x)

theorem vielbeinOfCLM_def {d : ℕ} (T : E d → (E d →L[ℝ] E d)) (x : E d) :
    vielbeinOfCLM T x = ofSubsingleton ℝ (E d) (E d) 0 (T x) :=
  (rfl)

@[simp]
theorem vielbeinOfCLM_apply {d : ℕ} (T : E d → (E d →L[ℝ] E d)) (x : E d)
    (v : Fin 1 → E d) :
    vielbeinOfCLM T x v = T x (v 0) :=
  (rfl)

@[simp]
theorem vielbeinCLM_vielbeinOfCLM {d : ℕ} (T : E d → (E d →L[ℝ] E d)) (x : E d) :
    vielbeinCLM (vielbeinOfCLM T) x = T x := by
  ext v; simp

@[simp]
theorem vielbeinOfCLM_vielbeinCLM {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (x : E d) :
    vielbeinOfCLM (vielbeinCLM e) x = e x := by
  ext v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [vielbeinOfCLM_apply, vielbeinCLM_apply, ← hv]

theorem contDiffOn_vielbeinOfCLM {d : ℕ} {n : WithTop ℕ∞}
    {T : E d → (E d →L[ℝ] E d)} {U : Set (E d)} (hT : ContDiffOn ℝ n T U) :
    ContDiffOn ℝ n (vielbeinOfCLM T) U := by
  let L := (ofSubsingletonLIE (𝕜 := ℝ) (E := E d) (F := E d) (0 : Fin 1)).toContinuousLinearEquiv
  exact L.contDiff.comp_contDiffOn hT

/-- The `a`-th scalar coframe 1-form `e^a` of a vielbein `e`. -/
def vielbeinForm {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (a : Fin d) (x : E d) :
    E d [⋀^Fin 1]→L[ℝ] ℝ :=
  (EuclideanSpace.proj a).compContinuousAlternatingMap (e x)

theorem vielbeinForm_def {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (a : Fin d) (x : E d) :
    vielbeinForm e a x = (EuclideanSpace.proj a).compContinuousAlternatingMap (e x) :=
  (rfl)

@[simp]
theorem vielbeinForm_apply {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (a : Fin d) (x : E d)
    (v : Fin 1 → E d) :
    vielbeinForm e a x v = (e x v) a :=
  (rfl)

theorem contDiffOn_vielbeinForm {d : ℕ} {n : WithTop ℕ∞}
    {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} {U : Set (E d)} (he : ContDiffOn ℝ n e U)
    (a : Fin d) :
    ContDiffOn ℝ n (vielbeinForm e a) U :=
  (contDiffOn_compCLM (EuclideanSpace.proj a) he).congr fun _ _ ↦ rfl

theorem extDeriv_vielbeinForm {d : ℕ} {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} {x : E d}
    (he : DifferentiableAt ℝ e x) (a : Fin d) :
    extDeriv (vielbeinForm e a) x =
      (EuclideanSpace.proj a).compContinuousAlternatingMap (extDeriv e x) :=
  (EuclideanSpace.proj (𝕜 := ℝ) a).extDeriv_compContinuousAlternatingMap he

/-- The vielbein coordinate matrix `e^a_μ(x)`. -/
def vielbeinMatrix {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (x : E d) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a μ ↦ (e x ![EuclideanSpace.basisFun (Fin d) ℝ μ]) a

theorem vielbeinMatrix_def {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (x : E d) :
    vielbeinMatrix e x = Matrix.of fun a μ ↦ (e x ![EuclideanSpace.basisFun (Fin d) ℝ μ]) a :=
  (rfl)

@[simp]
theorem vielbeinMatrix_apply {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (x : E d)
    (a μ : Fin d) :
    vielbeinMatrix e x a μ = (e x ![EuclideanSpace.basisFun (Fin d) ℝ μ]) a :=
  (rfl)

theorem toEuclideanCLM_vielbeinMatrix {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d)
    (x : E d) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (vielbeinMatrix e x) = vielbeinCLM e x := by
  ext v a
  conv_rhs => rw [eq_sum_basisFun v]
  simp only [Matrix.toEuclideanCLM_apply_apply, _root_.map_sum, _root_.map_smul,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    vielbeinCLM_apply, vielbeinMatrix_apply]
  refine Finset.sum_congr rfl fun μ _ ↦ mul_comm _ _

/-- Invertibility of a vielbein `e` on `U` (`det e(x) ≠ 0`). -/
def IsInvertibleVielbein {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (U : Set (E d)) : Prop :=
  ∀ x ∈ U, IsUnit (vielbeinCLM e x)

theorem isInvertibleVielbein_def {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (U : Set (E d)) :
    IsInvertibleVielbein e U = (∀ x ∈ U, IsUnit (vielbeinCLM e x)) :=
  (rfl)

@[simp]
theorem isInvertibleVielbein_iff {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (U : Set (E d)) :
    IsInvertibleVielbein e U ↔ ∀ x ∈ U, IsUnit (vielbeinCLM e x) :=
  Iff.rfl

theorem isUnit_vielbeinMatrix_iff {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (x : E d) :
    IsUnit (vielbeinMatrix e x) ↔ IsUnit (vielbeinCLM e x) := by
  rw [← toEuclideanCLM_vielbeinMatrix]
  exact ⟨fun h ↦ h.map (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)),
    fun h ↦ by simpa using h.map (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm⟩

theorem isInvertibleVielbein_iff_matrix {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d)
    (U : Set (E d)) :
    IsInvertibleVielbein e U ↔ ∀ x ∈ U, IsUnit (vielbeinMatrix e x) :=
  (isInvertibleVielbein_iff e U).trans
    (forall₂_congr fun x _ ↦ (isUnit_vielbeinMatrix_iff e x).symm)

/-- The dual frame vectors `e_a(x)` defined via the inverse operator `e(x)⁻¹`. -/
def dualVec {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (x : E d) (a : Fin d) : E d :=
  Ring.inverse (vielbeinCLM e x) (EuclideanSpace.basisFun (Fin d) ℝ a)

theorem dualVec_def {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (x : E d) (a : Fin d) :
    dualVec e x a = Ring.inverse (vielbeinCLM e x) (EuclideanSpace.basisFun (Fin d) ℝ a) :=
  (rfl)

theorem contDiffOn_ringInverse_vielbeinCLM {d : ℕ} {n : WithTop ℕ∞}
    {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} {U : Set (E d)} (he : ContDiffOn ℝ n e U)
    (hinv : IsInvertibleVielbein e U) :
    ContDiffOn ℝ n (fun x ↦ Ring.inverse (vielbeinCLM e x)) U := by
  intro x hx
  obtain ⟨u, hu⟩ := hinv x hx
  have hinvAt : ContDiffAt ℝ n (Ring.inverse : (E d →L[ℝ] E d) → (E d →L[ℝ] E d))
      (vielbeinCLM e x) := by
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  exact hinvAt.comp_contDiffWithinAt x (contDiffOn_vielbeinCLM he x hx)

theorem contDiffOn_dualVec {d : ℕ} {n : WithTop ℕ∞}
    {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} {U : Set (E d)} (he : ContDiffOn ℝ n e U)
    (hinv : IsInvertibleVielbein e U) (a : Fin d) :
    ContDiffOn ℝ n (fun x ↦ dualVec e x a) U :=
  (contDiffOn_ringInverse_vielbeinCLM he hinv).clm_apply contDiffOn_const

theorem vielbeinCLM_dualVec {d : ℕ} {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} {x : E d}
    (he : IsUnit (vielbeinCLM e x)) (a : Fin d) :
    vielbeinCLM e x (dualVec e x a) = EuclideanSpace.basisFun (Fin d) ℝ a := by
  rw [dualVec_def]
  change (vielbeinCLM e x * Ring.inverse (vielbeinCLM e x))
    (EuclideanSpace.basisFun (Fin d) ℝ a) = _
  rw [Ring.mul_inverse_cancel _ he]
  rfl

/-- Orthonormality of coframe and dual frame: `e^a(e_b) = δ^a_b` (`main.tex:364`). -/
theorem vielbeinForm_dualVec {d : ℕ} {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} {x : E d}
    (he : IsUnit (vielbeinCLM e x)) (a b : Fin d) :
    vielbeinForm e a x ![dualVec e x b] = if a = b then 1 else 0 := by
  rw [vielbeinForm_apply, ← vielbeinCLM_apply, vielbeinCLM_dualVec he b,
    EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply]

/-- Frame completeness expansion: `v = ∑ b, e^b(v) • e_b`. -/
theorem eq_sum_vielbeinForm_smul_dualVec {d : ℕ} {e : E d → E d [⋀^Fin 1]→L[ℝ] E d}
    {x : E d} (he : IsUnit (vielbeinCLM e x)) (v : E d) :
    v = ∑ b : Fin d, vielbeinForm e b x ![v] • dualVec e x b := by
  have h1 : v = Ring.inverse (vielbeinCLM e x) (vielbeinCLM e x v) := by
    change v = (Ring.inverse (vielbeinCLM e x) * vielbeinCLM e x) v
    rw [Ring.inverse_mul_cancel _ he]
    rfl
  conv_lhs => rw [h1, eq_sum_basisFun (vielbeinCLM e x v)]
  simp only [_root_.map_sum, _root_.map_smul, dualVec_def, vielbeinForm_apply, vielbeinCLM_apply]

/-- Matrix inverse identity `e^a_μ e_a^ν = δ^ν_μ` (`main.tex:369`). -/
theorem vielbeinMatrix_mul_dual {d : ℕ} {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} {x : E d}
    (he : IsUnit (vielbeinCLM e x)) (μ ν : Fin d) :
    ∑ a : Fin d, vielbeinMatrix e x a μ * dualVec e x a ν = if μ = ν then 1 else 0 := by
  have h := congrArg (fun u : E d ↦ u ν)
    (eq_sum_vielbeinForm_smul_dualVec he (EuclideanSpace.basisFun (Fin d) ℝ μ))
  simp only [EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    vielbeinForm_apply] at h
  rw [eq_comm] at h
  simpa only [eq_comm, vielbeinMatrix_apply, EuclideanSpace.basisFun_apply] using h

/-- Dual matrix inverse identity `e_a^μ e^b_μ = δ^b_a`. -/
theorem dual_mul_vielbeinMatrix {d : ℕ} {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} {x : E d}
    (he : IsUnit (vielbeinCLM e x)) (a b : Fin d) :
    ∑ μ : Fin d, dualVec e x a μ * vielbeinMatrix e x b μ = if a = b then 1 else 0 := by
  have h := congrArg (fun u : E d ↦ u b) (vielbeinCLM_dualVec he a)
  conv_lhs at h => rw [eq_sum_basisFun (dualVec e x a)]
  simp only [_root_.map_sum, _root_.map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vielbeinCLM_apply,
    EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply] at h
  simpa only [eq_comm, vielbeinMatrix_apply, EuclideanSpace.basisFun_apply] using h

/-- The Euclidean Riemannian metric `g_{μν} = e^a_μ e^a_ν` induced by a vielbein
(`\eqref{me}`). -/
def metricFromVielbein {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (x : E d) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.transpose (vielbeinMatrix e x) * vielbeinMatrix e x

theorem metricFromVielbein_def {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (x : E d) :
    metricFromVielbein e x = Matrix.transpose (vielbeinMatrix e x) * vielbeinMatrix e x :=
  (rfl)

theorem metricFromVielbein_apply {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d) (x : E d)
    (μ ν : Fin d) :
    metricFromVielbein e x μ ν =
      ∑ a : Fin d, vielbeinMatrix e x a μ * vielbeinMatrix e x a ν := by
  rw [metricFromVielbein_def, Matrix.mul_apply]
  simp [Matrix.transpose_apply]

theorem toEuclideanCLM_metricFromVielbein {d : ℕ} (e : E d → E d [⋀^Fin 1]→L[ℝ] E d)
    (x : E d) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (metricFromVielbein e x) =
      (vielbeinCLM e x).adjoint ∘L vielbeinCLM e x := by
  rw [metricFromVielbein_def, ← Matrix.conjTranspose_eq_transpose_of_trivial, map_mul,
    ← Matrix.adjoint_toEuclideanCLM, toEuclideanCLM_vielbeinMatrix]
  rfl

/-- An invertible vielbein induces a positive definite metric tensor. -/
theorem metricFromVielbein_posDef {d : ℕ} {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} {x : E d}
    (he : IsUnit (vielbeinCLM e x)) :
    (metricFromVielbein e x).PosDef := by
  have hmat : IsUnit (vielbeinMatrix e x) := (isUnit_vielbeinMatrix_iff e x).mpr he
  have hinj : Function.Injective (vielbeinMatrix e x).mulVec :=
    Matrix.mulVec_injective_of_isUnit hmat
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · simp [Matrix.IsHermitian, metricFromVielbein_def]
  · have hAv : (vielbeinMatrix e x).mulVec v ≠ 0 := fun h0 ↦
      hv (hinj (h0.trans (Matrix.mulVec_zero _).symm))
    have hdot : star v ⬝ᵥ ((metricFromVielbein e x).mulVec v) =
        ((vielbeinMatrix e x).mulVec v) ⬝ᵥ ((vielbeinMatrix e x).mulVec v) := by
      rw [star_trivial, metricFromVielbein_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    rw [hdot]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hAv
    exact lt_of_lt_of_le (mul_self_pos.mpr hi)
      (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i))

/-- Orthonormality of the dual frame with respect to the induced metric (`main.tex:363`). -/
theorem metricFromVielbein_dualVec {d : ℕ} {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} {x : E d}
    (he : IsUnit (vielbeinCLM e x)) (a b : Fin d) :
    ⟪dualVec e x a, Matrix.toEuclideanCLM (𝕜 := ℝ) (metricFromVielbein e x)
      (dualVec e x b)⟫ = if a = b then 1 else 0 := by
  rw [toEuclideanCLM_metricFromVielbein, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, vielbeinCLM_dualVec he a,
    vielbeinCLM_dualVec he b, EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply,
    PiLp.ofLp_single, Pi.single_apply, eq_comm]

/-- Coframe contraction identity (`main.tex:382`): `∑ b, e^b ∧ ι_{e_b} η = (p + 1) • η`. -/
theorem sum_wedge_vielbeinForm_curryLeft_dualVec {d : ℕ}
    {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} {x : E d} (he : IsUnit (vielbeinCLM e x))
    {p : ℕ} (η : E d [⋀^Fin (p + 1)]→L[ℝ] ℝ) (v : Fin (1 + p) → E d) :
    (∑ b : Fin d, wedge (vielbeinForm e b x) (η.curryLeft (dualVec e x b))) v =
      (p + 1 : ℕ) • η (v ∘ Fin.cast (Nat.add_comm p 1)) := by
  classical
  simp only [ContinuousAlternatingMap.sum_apply, wedge_def, pairedWedge_apply,
    Nat.factorial_one, Nat.cast_one, one_mul, Units.smul_def, zsmul_eq_mul,
    ContinuousLinearMap.mul_apply', smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hρ (ρ : Equiv.Perm (Fin (1 + p))) :
      ∑ b : Fin d, ((p.factorial : ℝ)⁻¹ * (((Equiv.Perm.sign ρ : ℤ) : ℝ) *
        (vielbeinForm e b x (fun i ↦ v (ρ (Fin.castAdd p i))) *
          η.curryLeft (dualVec e x b) (fun j ↦ v (ρ (Fin.natAdd 1 j)))))) =
      (p.factorial : ℝ)⁻¹ * η (v ∘ Fin.cast (Nat.add_comm p 1)) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hexp : ∑ b : Fin d, vielbeinForm e b x (fun i ↦ v (ρ (Fin.castAdd p i))) *
          η.curryLeft (dualVec e x b) (fun j ↦ v (ρ (Fin.natAdd 1 j))) =
        η.curryLeft (v (ρ 0)) (fun j ↦ v (ρ (Fin.natAdd 1 j))) := by
      have hconst : (fun i : Fin 1 ↦ v (ρ (Fin.castAdd p i))) = ![v (ρ 0)] := by
        funext i; fin_cases i; rfl
      simp_rw [hconst, ← smul_eq_mul, ← ContinuousAlternatingMap.smul_apply,
        ← _root_.map_smul, ← ContinuousAlternatingMap.sum_apply, ← _root_.map_sum,
        ← eq_sum_vielbeinForm_smul_dualVec he]
    rw [hexp, ContinuousAlternatingMap.curryLeft_apply_apply]
    let c : Fin (p + 1) ≃ Fin (1 + p) := finCongr (Nat.add_comm p 1)
    let τ : Equiv.Perm (Fin (p + 1)) := c.symm.permCongr ρ
    have hvec : Matrix.vecCons (v (ρ 0)) (fun j : Fin p ↦ v (ρ (Fin.natAdd 1 j))) =
        (v ∘ Fin.cast (Nat.add_comm p 1)) ∘ τ := by
      funext i
      induction i using Fin.cases with
      | zero =>
        simp only [τ, c, Function.comp_apply, Equiv.permCongr_apply, finCongr_symm,
          finCongr_apply, Matrix.vecCons, Fin.cons_zero]
        rfl
      | succ j =>
        simp only [τ, c, Function.comp_apply, Equiv.permCongr_apply, finCongr_symm,
          finCongr_apply, Matrix.vecCons, Fin.cons_succ]
        refine congrArg v (congrArg ρ (Fin.ext ?_))
        simp [Nat.add_comm]
    have hperm := η.toAlternatingMap.map_perm (v ∘ Fin.cast (Nat.add_comm p 1)) τ
    simp only [ContinuousAlternatingMap.coe_toAlternatingMap, Units.smul_def,
      zsmul_eq_mul] at hperm
    have hsign_eq : Equiv.Perm.sign τ = Equiv.Perm.sign ρ := Equiv.Perm.sign_permCongr c.symm ρ
    rw [hvec, hperm, hsign_eq]
    have hsign : ((Equiv.Perm.sign ρ : ℤ) : ℝ) * ((Equiv.Perm.sign ρ : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    rw [← mul_assoc ((Equiv.Perm.sign ρ : ℤ) : ℝ), hsign, one_mul]
  simp only [hρ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  rw [show (1 + p).factorial = (p + 1) * p.factorial by rw [Nat.add_comm, Nat.factorial_succ]]
  push_cast
  have hfac : (p.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hfac]

/-- Coframe contraction for 2-forms (`main.tex:382`, `p = 2`). -/
theorem sum_wedge_vielbeinForm_curryLeft_dualVec_two {d : ℕ}
    {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} {x : E d} (he : IsUnit (vielbeinCLM e x))
    (η : E d [⋀^Fin 2]→L[ℝ] ℝ) :
    ∑ b : Fin d, wedge (vielbeinForm e b x) (η.curryLeft (dualVec e x b)) = (2 : ℝ) • η := by
  ext v
  have h := sum_wedge_vielbeinForm_curryLeft_dualVec he (p := 1) η v
  have hv : v ∘ Fin.cast (Nat.add_comm 1 1) = v := funext fun i ↦ by fin_cases i <;> rfl
  rw [hv] at h
  simpa [nsmul_eq_mul] using h

/-- Expanding any scalar 1-form in the coframe `{e^b}`. -/
theorem eq_sum_apply_dualVec_smul_vielbeinForm {d : ℕ}
    {e : E d → E d [⋀^Fin 1]→L[ℝ] E d} {x : E d} (he : IsUnit (vielbeinCLM e x))
    (α : E d [⋀^Fin 1]→L[ℝ] ℝ) :
    α = ∑ b : Fin d, α ![dualVec e x b] • vielbeinForm e b x := by
  ext v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv]
  have h0 : v 0 = ∑ b : Fin d, vielbeinForm e b x ![v 0] • dualVec e x b :=
    eq_sum_vielbeinForm_smul_dualVec he (v 0)
  have halg : α ![v 0] = ∑ b : Fin d, vielbeinForm e b x ![v 0] * α ![dualVec e x b] := by
    let L := (ofSubsingletonLIE (𝕜 := ℝ) (E := E d) (F := ℝ) (0 : Fin 1)).symm α
    have hL : ∀ u : E d, α ![u] = L u := fun u ↦ by
      have hu : ![u] = fun _ : Fin 1 ↦ u := funext fun i ↦ by fin_cases i; rfl
      simp [L, ofSubsingleton_symm_apply_apply, hu]
    conv_lhs => rw [hL, h0, _root_.map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [_root_.map_smul, smul_eq_mul, hL]
  rw [halg]
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, mul_comm]

end VielbeinFormalism

end Papers.arxiv_2309_09391
