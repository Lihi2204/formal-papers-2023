module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Blessing, J. D. Mireles James,
   "Weighted Birkhoff Averages and the Parameterization Method", arXiv:2306.16597 (v1),
   https://arxiv.org/abs/2306.16597, DOI: https://doi.org/10.1137/23m1579546. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Billiard.CollisionDifferential
public import PaperLib.Dynamics.Circle.MapLift
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Star
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Area-Preserving Planar Maps, Signed Enclosed Loop Area, and Circle Parameterizations

Formalization under standard Lean axioms of the planar area-preservation and enclosed-area
foundations for *Weighted Birkhoff Averages and the Parameterization Method*
(`invCirclesSubmission.tex`, `arXiv:2306.16597v1`, Sections 2.3 and
2.4.1):

- **Area-preserving planar maps**: `IsAreaPreservingOn`, `IsAreaPreserving`, composition and iterate
  closure (`IsAreaPreserving.comp`, `IsAreaPreserving.iterate`, `IsAreaPreservingOn.comp`,
  `IsAreaPreservingOn.iterate`), and coordinate determinant identities (`linearMap_det_planar_eq`,
  `det_fderiv_planar_eq`, `planarDet_linearMap_apply`).
- **Signed enclosed area functionals ($A_1, A_2, A_3$) and Stokes radial-homotopy invariance**:
  `signedLoopArea` ($A_1$), `shiftedLoopArea` ($A_2$), `mappedLoopArea` ($A_3$), reparameterization
  invariance $A_2(K) = A_1(K)$ (`shiftedLoopArea_eq_signedLoopArea`), quadratic scaling
  $A_1(c \cdot K) = c^2 A_1(K)$ (`signedLoopArea_smul`, `mappedLoopArea_eq_sq_mul_shiftedLoopArea`),
  and radial-homotopy enclosed-area preservation $A_3(K) = A_1(K)$ on star-convex open domains
  (`mappedLoopArea_eq_signedLoopArea_of_starConvex`) and globally on $\mathbb{R}^2$
  (`IsAreaPreserving.mappedLoopArea_eq_signedLoopArea`).
- **Circle parameterizations and rigid planar rotations**: `circleParam`, `circleParamHomeomorph`,
  `unitCircleParam`, `signedLoopArea_unitCircleParam`, `planarRotation`, and
  `isAreaPreserving_planarRotation`.

## Main declarations

- `Papers.«arxiv-2306.16597».IsAreaPreservingOn`, `Papers.«arxiv-2306.16597».IsAreaPreserving`,
  `Papers.«arxiv-2306.16597».linearMap_det_planar_eq`,
  `Papers.«arxiv-2306.16597».det_fderiv_planar_eq`,
  `Papers.«arxiv-2306.16597».planarDet_linearMap_apply`.
- `Papers.«arxiv-2306.16597».signedLoopArea`, `Papers.«arxiv-2306.16597».shiftedLoopArea`,
  `Papers.«arxiv-2306.16597».mappedLoopArea`,
  `Papers.«arxiv-2306.16597».shiftedLoopArea_eq_signedLoopArea`,
  `Papers.«arxiv-2306.16597».signedLoopArea_smul`,
  `Papers.«arxiv-2306.16597».mappedLoopArea_eq_sq_mul_shiftedLoopArea`,
  `Papers.«arxiv-2306.16597».mappedLoopArea_eq_signedLoopArea_of_starConvex`,
  `Papers.«arxiv-2306.16597».IsAreaPreserving.mappedLoopArea_eq_signedLoopArea`.
- `Papers.«arxiv-2306.16597».circleParam`, `Papers.«arxiv-2306.16597».circleParamHomeomorph`,
  `Papers.«arxiv-2306.16597».unitCircleParam`,
  `Papers.«arxiv-2306.16597».signedLoopArea_unitCircleParam`,
  `Papers.«arxiv-2306.16597».planarRotation`,
  `Papers.«arxiv-2306.16597».isAreaPreserving_planarRotation`.

## Source correspondence

Corresponds to `invCirclesSubmission.tex`, Sections 2.3 and 2.4.1
(`\label{sec:rotNumMaps}`, `\label{sec:parmMethodInvCirc}`, `\label{lem:unfolding}`, lines
627–656 and 1107–1155).

## Formalization notes

See `Papers.«arxiv-2306.16597».ParameterizationUnfolding` and `README.md#formalization-notes`
for the statement discrepancies in Lemma 2.3 (`\label{lem:unfolding}`) concerning quadratic scaling
$(1 + \beta_*)^2$ and star-convexity of $\Omega$.
-/

@[expose] public section

namespace Papers.arxiv_2306_16597

open Dynamics Filter Function MeasureTheory Set
open scoped ContDiff Topology

/-! ### Area-preserving planar maps -/

section AreaPreserving

/-- A planar map $F : \mathbb{R}^2 \to \mathbb{R}^2$ is area-preserving on $\Omega$ if $F$ is
$C^2$ on $\Omega$ and $\det(\mathrm{d}F_z) = 1$ at every $z \in \Omega$. -/
def IsAreaPreservingOn (F : ℝ × ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ 2 F Ω ∧ ∀ z ∈ Ω, LinearMap.det (fderiv ℝ F z).toLinearMap = 1

/-- Definitional formula for `IsAreaPreservingOn`. -/
lemma isAreaPreservingOn_def (F : ℝ × ℝ → ℝ × ℝ) (Ω : Set (ℝ × ℝ)) :
    IsAreaPreservingOn F Ω =
      (ContDiffOn ℝ 2 F Ω ∧ ∀ z ∈ Ω, LinearMap.det (fderiv ℝ F z).toLinearMap = 1) := rfl

@[simp, grind =]
lemma isAreaPreservingOn_iff {F : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)} :
    IsAreaPreservingOn F Ω ↔
      ContDiffOn ℝ 2 F Ω ∧ ∀ z ∈ Ω, LinearMap.det (fderiv ℝ F z).toLinearMap = 1 := Iff.rfl

/-- A planar map $F : \mathbb{R}^2 \to \mathbb{R}^2$ is globally area-preserving if $F$ is $C^2$
on $\mathbb{R}^2$ and $\det(\mathrm{d}F_z) = 1$ for all $z \in \mathbb{R}^2$. -/
def IsAreaPreserving (F : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ContDiff ℝ 2 F ∧ ∀ z : ℝ × ℝ, LinearMap.det (fderiv ℝ F z).toLinearMap = 1

/-- Definitional formula for `IsAreaPreserving`. -/
lemma isAreaPreserving_def (F : ℝ × ℝ → ℝ × ℝ) :
    IsAreaPreserving F =
      (ContDiff ℝ 2 F ∧ ∀ z : ℝ × ℝ, LinearMap.det (fderiv ℝ F z).toLinearMap = 1) := rfl

@[simp, grind =]
lemma isAreaPreserving_iff {F : ℝ × ℝ → ℝ × ℝ} :
    IsAreaPreserving F ↔
      ContDiff ℝ 2 F ∧ ∀ z : ℝ × ℝ, LinearMap.det (fderiv ℝ F z).toLinearMap = 1 := Iff.rfl

/-- Every globally area-preserving planar map is area-preserving on any subset $\Omega$. -/
theorem IsAreaPreserving.isAreaPreservingOn {F : ℝ × ℝ → ℝ × ℝ} (hF : IsAreaPreserving F)
    (Ω : Set (ℝ × ℝ)) : IsAreaPreservingOn F Ω := ⟨hF.1.contDiffOn, fun z _ ↦ hF.2 z⟩

/-- Area preservation on `Set.univ` is equivalent to `IsAreaPreserving`. -/
theorem isAreaPreservingOn_univ {F : ℝ × ℝ → ℝ × ℝ} :
    IsAreaPreservingOn F univ ↔ IsAreaPreserving F := by simp [contDiffOn_univ]

/-- The identity map on $\mathbb{R}^2$ is area-preserving. -/
theorem isAreaPreserving_id : IsAreaPreserving (id : ℝ × ℝ → ℝ × ℝ) :=
  ⟨contDiff_id, fun z ↦ by simp⟩

/-- Composition of globally area-preserving planar maps is area-preserving. -/
theorem IsAreaPreserving.comp {F G : ℝ × ℝ → ℝ × ℝ} (hF : IsAreaPreserving F)
    (hG : IsAreaPreserving G) : IsAreaPreserving (F ∘ G) := by
  refine ⟨hF.1.comp hG.1, fun z ↦ ?_⟩
  have hcomp : fderiv ℝ (F ∘ G) z = (fderiv ℝ F (G z)).comp (fderiv ℝ G z) :=
    fderiv_comp z (hF.1.differentiable two_ne_zero (G z)) (hG.1.differentiable two_ne_zero z)
  rw [hcomp, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hF.2 (G z), hG.2 z, mul_one]

/-- Iterates $F^{[d]}$ of a globally area-preserving planar map are area-preserving. -/
theorem IsAreaPreserving.iterate {F : ℝ × ℝ → ℝ × ℝ} (hF : IsAreaPreserving F) (d : ℕ) :
    IsAreaPreserving (F^[d]) := by
  induction d with
  | zero => exact isAreaPreserving_id
  | succ d ih => rw [Function.iterate_succ']; exact hF.comp ih

/-- Composition of planar maps that are area-preserving on open sets is area-preserving. -/
theorem IsAreaPreservingOn.comp {F G : ℝ × ℝ → ℝ × ℝ} {Ω₁ Ω₂ : Set (ℝ × ℝ)}
    (hF : IsAreaPreservingOn F Ω₂) (hG : IsAreaPreservingOn G Ω₁)
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (hmaps : MapsTo G Ω₁ Ω₂) :
    IsAreaPreservingOn (F ∘ G) Ω₁ := by
  refine ⟨hF.1.comp hG.1 hmaps, fun z hz ↦ ?_⟩
  have hdG : DifferentiableAt ℝ G z :=
    ((hG.1 z hz).contDiffAt (hΩ₁.mem_nhds hz)).differentiableAt two_ne_zero
  have hdF : DifferentiableAt ℝ F (G z) :=
    ((hF.1 (G z) (hmaps hz)).contDiffAt (hΩ₂.mem_nhds (hmaps hz))).differentiableAt two_ne_zero
  rw [fderiv_comp z hdF hdG, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    hF.2 (G z) (hmaps hz), hG.2 z hz, mul_one]

/-- Iterates $F^{[d]}$ preserve area on any $F$-invariant open set $\Omega$. -/
theorem IsAreaPreservingOn.iterate {F : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)}
    (hF : IsAreaPreservingOn F Ω) (hΩ : IsOpen Ω) (hmaps : MapsTo F Ω Ω) (d : ℕ) :
    IsAreaPreservingOn (F^[d]) Ω := by
  induction d with
  | zero => exact isAreaPreserving_id.isAreaPreservingOn Ω
  | succ d ih => rw [Function.iterate_succ']; exact hF.comp ih hΩ hΩ (hmaps.iterate d)

private noncomputable def planarStdBasis : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
  Module.Basis.ofEquivFun
    { toFun u := ![u.1, u.2]
      map_add' u v := by ext i; fin_cases i <;> simp
      map_smul' c u := by ext i; fin_cases i <;> simp
      invFun f := (f 0, f 1)
      left_inv u := by ext <;> simp
      right_inv f := by ext i; fin_cases i <;> simp }

/-- Coordinate formula equating `LinearMap.det L` on $\mathbb{R}^2$ with
`Dynamics.planarDet (L (1, 0)) (L (0, 1))`. -/
theorem linearMap_det_planar_eq (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) :
    LinearMap.det L = planarDet (L (1, 0)) (L (0, 1)) := by
  rw [← LinearMap.det_toMatrix planarStdBasis L, Matrix.det_fin_two]
  have hb0 : planarStdBasis 0 = ((1 : ℝ), (0 : ℝ)) := by
    simp [planarStdBasis, Module.Basis.ofEquivFun]
  have hb1 : planarStdBasis 1 = ((0 : ℝ), (1 : ℝ)) := by
    simp [planarStdBasis, Module.Basis.ofEquivFun]
  have hr0 (v : ℝ × ℝ) : planarStdBasis.repr v 0 = v.1 := rfl
  have hr1 (v : ℝ × ℝ) : planarStdBasis.repr v 1 = v.2 := rfl
  simp only [LinearMap.toMatrix_apply, hb0, hb1, hr0, hr1, planarDet_apply]; ring

/-- Coordinate formula for the Jacobian determinant $\det(\mathrm{d}F_z)$ on $\mathbb{R}^2$. -/
theorem det_fderiv_planar_eq (F : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) :
    LinearMap.det (fderiv ℝ F z).toLinearMap =
      planarDet (fderiv ℝ F z (1, 0)) (fderiv ℝ F z (0, 1)) :=
  linearMap_det_planar_eq (fderiv ℝ F z).toLinearMap

/-- Alternating pullback identity $\det_2(L u, L v) = (\det L) \det_2(u, v)$ on $\mathbb{R}^2$. -/
theorem planarDet_linearMap_apply (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (u v : ℝ × ℝ) :
    planarDet (L u) (L v) = LinearMap.det L * planarDet u v := by
  have hu : L u = u.1 • L (1, 0) + u.2 • L (0, 1) := by
    conv_lhs =>
      rw [show u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
    rw [map_add, map_smul, map_smul]
  have hv : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
    conv_lhs =>
      rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
    rw [map_add, map_smul, map_smul]
  rw [hu, hv, linearMap_det_planar_eq]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add, planarDet_apply]
  ring

end AreaPreserving

/-! ### Signed enclosed area functionals and Stokes radial-homotopy invariance -/

section SignedLoopArea

/-- Signed enclosed area functional $A_1(K) = \frac{1}{2} \int_0^1 \det_2(K(\theta), K'(\theta))
\,\mathrm{d}\theta$ of a parameterized planar loop $K : \mathbb{R} \to \mathbb{R}^2$. -/
noncomputable def signedLoopArea (K : ℝ → ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..1, planarDet (K θ) (deriv K θ)

/-- Definitional formula for `signedLoopArea`. -/
lemma signedLoopArea_def (K : ℝ → ℝ × ℝ) :
    signedLoopArea K = (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..1, planarDet (K θ) (deriv K θ) := rfl

/-- Phase-shifted signed enclosed area functional $A_2(K) = A_1(\theta \mapsto K(\theta + \rho))$.
-/
noncomputable def shiftedLoopArea (ρ : ℝ) (K : ℝ → ℝ × ℝ) : ℝ :=
  signedLoopArea (fun θ ↦ K (θ + ρ))

/-- Definitional formula for `shiftedLoopArea`. -/
lemma shiftedLoopArea_def (ρ : ℝ) (K : ℝ → ℝ × ℝ) :
    shiftedLoopArea ρ K = signedLoopArea (fun θ ↦ K (θ + ρ)) := rfl

/-- Mapped signed enclosed area functional $A_3(K) = A_1(F \circ K)$. -/
noncomputable def mappedLoopArea (F : ℝ × ℝ → ℝ × ℝ) (K : ℝ → ℝ × ℝ) : ℝ :=
  signedLoopArea (F ∘ K)

/-- Definitional formula for `mappedLoopArea`. -/
lemma mappedLoopArea_def (F : ℝ × ℝ → ℝ × ℝ) (K : ℝ → ℝ × ℝ) :
    mappedLoopArea F K = signedLoopArea (F ∘ K) := rfl

/-- Reparameterization invariance $A_2(K) = A_1(K)$ for $1$-periodic $C^1$ planar loops. -/
theorem shiftedLoopArea_eq_signedLoopArea {K : ℝ → ℝ × ℝ} (hper : Periodic K 1)
    (hK : ContDiff ℝ 1 K) (ρ : ℝ) : shiftedLoopArea ρ K = signedLoopArea K := by
  rw [shiftedLoopArea_def, signedLoopArea_def, signedLoopArea_def]; congr 1
  have hderiv (θ : ℝ) : deriv (fun s ↦ K (s + ρ)) θ = deriv K (θ + ρ) :=
    ((hK.differentiable one_ne_zero (θ + ρ)).hasDerivAt.comp_add_const θ ρ).deriv
  simp_rw [hderiv]
  have hper_int : Periodic (fun θ : ℝ ↦ planarDet (K θ) (deriv K θ)) 1 := fun θ ↦ by
    have hd : deriv K (θ + 1) = deriv K θ := by
      have h1 : deriv (fun s ↦ K (s + 1)) θ = deriv K (θ + 1) :=
        ((hK.differentiable one_ne_zero (θ + 1)).hasDerivAt.comp_add_const θ 1).deriv
      rw [show (fun s ↦ K (s + 1)) = K from funext hper] at h1; exact h1.symm
    dsimp only; rw [hper θ, hd]
  rw [intervalIntegral.integral_comp_add_right fun θ ↦ planarDet (K θ) (deriv K θ)]
  simpa only [add_comm (1 : ℝ) ρ, zero_add] using hper_int.intervalIntegral_add_eq ρ 0

/-- Quadratic homogeneity $A_1(c \cdot K) = c^2 A_1(K)$ of `signedLoopArea` for $C^1$ curves. -/
theorem signedLoopArea_smul {K : ℝ → ℝ × ℝ} (hK : ContDiff ℝ 1 K) (c : ℝ) :
    signedLoopArea (fun θ ↦ c • K θ) = c ^ 2 * signedLoopArea K := by
  rw [signedLoopArea_def, signedLoopArea_def]
  have hterm (θ : ℝ) :
      planarDet (c • K θ) (deriv (fun s ↦ c • K s) θ) = c ^ 2 * planarDet (K θ) (deriv K θ) := by
    have hd : deriv (fun s ↦ c • K s) θ = c • deriv K θ :=
      (((hK.differentiable one_ne_zero θ).hasDerivAt).const_smul c).deriv
    rw [hd]; simp only [planarDet_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  simp_rw [hterm, intervalIntegral.integral_const_mul]; ring

/-- Quadratic scaling $A_3(K) = (1 + \beta)^2 A_2(K)$ whenever $F(K(\theta)) = (1 + \beta)
K(\theta + \rho)$ for a $C^1$ curve $K$. -/
theorem mappedLoopArea_eq_sq_mul_shiftedLoopArea {F : ℝ × ℝ → ℝ × ℝ} {K : ℝ → ℝ × ℝ}
    {ρ β : ℝ} (hK : ContDiff ℝ 1 K) (hconj : ∀ θ : ℝ, F (K θ) = (1 + β) • K (θ + ρ)) :
    mappedLoopArea F K = (1 + β) ^ 2 * shiftedLoopArea ρ K := by
  rw [mappedLoopArea_def, shiftedLoopArea_def, show F ∘ K = fun θ ↦ (1 + β) • K (θ + ρ) from
    funext hconj]
  exact signedLoopArea_smul (hK.comp (contDiff_id.add contDiff_const)) (1 + β)

private lemma hasDerivAt_planarDet {u v : ℝ → ℝ × ℝ} {u' v' : ℝ × ℝ} {x : ℝ}
    (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun s ↦ planarDet (u s) (v s)) (planarDet u' (v x) + planarDet (u x) v') x := by
  have hu1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hu
  have hu2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hu
  have hv1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hv
  have hv2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x hv
  refine ((hu1.mul hv2).sub (hu2.mul hv1)).congr_deriv ?_
  change u'.1 * (v x).2 + (u x).1 * v'.2 - (u'.2 * (v x).1 + (u x).2 * v'.1) =
    planarDet u' (v x) + planarDet (u x) v'
  simp only [planarDet_apply]
  ring

private lemma contDiff_planarDet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → ℝ × ℝ} {n : ℕ∞ω} (hu : ContDiff ℝ n u) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (fun x ↦ planarDet (u x) (v x)) := (hu.fst.mul hv.snd).sub (hu.snd.mul hv.fst)

private lemma contDiffAt_planarDet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → ℝ × ℝ} {n : ℕ∞ω} {x : E} (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x) :
    ContDiffAt ℝ n (fun y ↦ planarDet (u y) (v y)) x := (hu.fst.mul hv.snd).sub (hu.snd.mul hv.fst)

private lemma integral_planarDet_sub_const {γ : ℝ → ℝ × ℝ} (hper : Periodic γ 1)
    (hγ : ContDiffOn ℝ 1 γ (Icc 0 1)) (c : ℝ × ℝ) :
    (∫ θ in (0 : ℝ)..1, planarDet (γ θ - c) (deriv γ θ)) =
      ∫ θ in (0 : ℝ)..1, planarDet (γ θ) (deriv γ θ) := by
  have hγ_at : ∀ θ ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ 1 γ θ := fun θ hθ ↦
    (hγ θ ⟨hθ.1.le, hθ.2.le⟩).contDiffAt (Icc_mem_nhds hθ.1 hθ.2)
  have hsplit (θ : ℝ) :
      planarDet (γ θ - c) (deriv γ θ) = planarDet (γ θ) (deriv γ θ) - planarDet c (deriv γ θ) := by
    simp only [planarDet_apply, Prod.fst_sub, Prod.snd_sub]; ring
  let Lc : (ℝ × ℝ) →L[ℝ] ℝ :=
    c.1 • ContinuousLinearMap.snd ℝ ℝ ℝ - c.2 • ContinuousLinearMap.fst ℝ ℝ ℝ
  have hLc_apply (v : ℝ × ℝ) : Lc v = planarDet c v := by simp [Lc, planarDet_apply]
  have hzero : ∫ θ in (0 : ℝ)..1, planarDet c (deriv γ θ) = 0 := by
    have hae : EqOn (fun θ ↦ planarDet c (deriv γ θ)) (deriv (Lc ∘ γ)) (Ioo (0 : ℝ) 1) := by
      intro θ hθ
      have hd : DifferentiableAt ℝ γ θ := (hγ_at θ hθ).differentiableAt one_ne_zero
      change planarDet c (deriv γ θ) = deriv (Lc ∘ γ) θ
      rw [← hLc_apply, (Lc.hasFDerivAt.comp_hasDerivAt θ hd.hasDerivAt).deriv]
    rw [intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc,
      setIntegral_congr_fun measurableSet_Ioo hae, restrict_Ioo_eq_restrict_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_deriv_of_contDiffOn_Icc (Lc.contDiff.comp_contDiffOn hγ)
        zero_le_one]
    have h10 : γ 1 = γ 0 := by simpa using hper 0
    simp [Function.comp_apply, h10]
  have hwd : ContDiffOn ℝ 0 (derivWithin γ (Icc 0 1)) (Icc 0 1) :=
    hγ.derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hint_main : IntervalIntegrable (fun θ ↦ planarDet (γ θ) (deriv γ θ)) volume 0 1 := by
    have hcont_w : ContinuousOn (fun θ ↦ (γ θ).1 * (derivWithin γ (Icc 0 1) θ).2 -
        (γ θ).2 * (derivWithin γ (Icc 0 1) θ).1) (Icc 0 1) :=
      (hγ.continuousOn.fst.mul hwd.continuousOn.snd).sub
        (hγ.continuousOn.snd.mul hwd.continuousOn.fst)
    refine (hcont_w.intervalIntegrable_of_Icc zero_le_one).congr_ae ?_
    rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with θ hθ
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hθ.1 hθ.2)]; rfl
  have hint_c : IntervalIntegrable (fun θ ↦ planarDet c (deriv γ θ)) volume 0 1 := by
    have hcont_w : ContinuousOn (fun θ ↦ c.1 * (derivWithin γ (Icc 0 1) θ).2 -
        c.2 * (derivWithin γ (Icc 0 1) θ).1) (Icc 0 1) :=
      (continuousOn_const.mul hwd.continuousOn.snd).sub
        (continuousOn_const.mul hwd.continuousOn.fst)
    refine (hcont_w.intervalIntegrable_of_Icc zero_le_one).congr_ae ?_
    rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with θ hθ
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hθ.1 hθ.2)]; rfl
  simp_rw [hsplit]; rw [intervalIntegral.integral_sub hint_main hint_c, hzero, sub_zero]

/-- **Enclosed-area invariance on star-convex open domains**: if $\Omega \subseteq \mathbb{R}^2$ is
open and star-convex at $p_0$, $F$ is area-preserving on $\Omega$, and $K : \mathbb{R} \to \Omega$
is a $1$-periodic $C^2$ curve, then $A_3(K) = A_1(K)$. -/
theorem mappedLoopArea_eq_signedLoopArea_of_starConvex
    {F : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ} {K : ℝ → ℝ × ℝ}
    (hΩ : IsOpen Ω) (hstar : StarConvex ℝ p₀ Ω) (hF : IsAreaPreservingOn F Ω)
    (hper : Periodic K 1) (hK : ContDiff ℝ 2 K) (hK_mem : ∀ θ : ℝ, K θ ∈ Ω) :
    mappedLoopArea F K = signedLoopArea K := by
  let H : ℝ × ℝ → ℝ × ℝ := fun q ↦ p₀ + q.1 • (K q.2 - p₀)
  have hH_cd : ContDiff ℝ 2 H :=
    contDiff_const.add (contDiff_fst.smul ((hK.comp contDiff_snd).sub contDiff_const))
  let U : Set (ℝ × ℝ) := H ⁻¹' Ω
  have hmem_U : ∀ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (θ : ℝ), (t, θ) ∈ U := by
    intro t ht θ
    change H (t, θ) ∈ Ω
    rw [show H (t, θ) = (1 - t) • p₀ + t • K θ by ext <;> simp [H] <;> ring]
    exact hstar (hK_mem θ) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let G : ℝ × ℝ → ℝ × ℝ := fun q ↦ F (H q) - F p₀
  have hF_cd : ∀ z ∈ Ω, ContDiffAt ℝ 2 F z := fun z hz ↦ (hF.1 z hz).contDiffAt (hΩ.mem_nhds hz)
  have hG_cd : ∀ q ∈ U, ContDiffAt ℝ 2 G q := fun q hq ↦
    ((hF_cd (H q) hq).comp q hH_cd.contDiffAt).sub contDiffAt_const
  let Gt : ℝ × ℝ → ℝ × ℝ := fun q ↦ fderiv ℝ G q (1, 0)
  let Gθ : ℝ × ℝ → ℝ × ℝ := fun q ↦ fderiv ℝ G q (0, 1)
  have hGt_cd : ∀ q ∈ U, ContDiffAt ℝ 1 Gt q := fun q hq ↦
    (ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp q
      ((hG_cd q hq).fderiv_right le_rfl)
  have hGθ_cd : ∀ q ∈ U, ContDiffAt ℝ 1 Gθ q := fun q hq ↦
    (ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.comp q
      ((hG_cd q hq).fderiv_right le_rfl)
  let φ₁ : ℝ → ℝ → ℝ := fun θ t ↦ planarDet (G (t, θ)) (Gθ (t, θ))
  let φ₂ : ℝ → ℝ → ℝ := fun t θ ↦ planarDet (G (t, θ)) (Gt (t, θ))
  have hφ₁_deriv : ∀ q ∈ U, HasDerivAt (φ₁ q.2)
      (planarDet (Gt q) (Gθ q) + planarDet (G q) (fderiv ℝ (fderiv ℝ G) q (1, 0) (0, 1))) q.1 := by
    intro q hq
    have hin : HasDerivAt (fun t' : ℝ ↦ (t', q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    have hdG : HasDerivAt (fun t' ↦ G (t', q.2)) (Gt q) q.1 :=
      (((hG_cd q hq).differentiableAt two_ne_zero).hasFDerivAt).comp_hasDerivAt q.1 hin
    have hdG2 : DifferentiableAt ℝ (fderiv ℝ G) q :=
      ((hG_cd q hq).fderiv_right le_rfl).differentiableAt one_ne_zero
    have hdGθ : HasDerivAt (fun t' ↦ Gθ (t', q.2))
        (fderiv ℝ (fderiv ℝ G) q (1, 0) (0, 1)) q.1 := by
      have hstep := ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp q
        hdG2.hasFDerivAt).comp_hasDerivAt q.1 hin
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.comp_apply] using hstep
    exact hasDerivAt_planarDet hdG hdGθ
  have hφ₂_deriv : ∀ q ∈ U, HasDerivAt (φ₂ q.1)
      (planarDet (Gθ q) (Gt q) + planarDet (G q) (fderiv ℝ (fderiv ℝ G) q (0, 1) (1, 0))) q.2 := by
    intro q hq
    have hin : HasDerivAt (fun s : ℝ ↦ (q.1, s)) ((0 : ℝ), (1 : ℝ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    have hdG : HasDerivAt (fun s ↦ G (q.1, s)) (Gθ q) q.2 :=
      (((hG_cd q hq).differentiableAt two_ne_zero).hasFDerivAt).comp_hasDerivAt q.2 hin
    have hdG2 : DifferentiableAt ℝ (fderiv ℝ G) q :=
      ((hG_cd q hq).fderiv_right le_rfl).differentiableAt one_ne_zero
    have hdGt : HasDerivAt (fun s ↦ Gt (q.1, s))
        (fderiv ℝ (fderiv ℝ G) q (0, 1) (1, 0)) q.2 := by
      have hstep := ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp q
        hdG2.hasFDerivAt).comp_hasDerivAt q.2 hin
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.comp_apply] using hstep
    exact hasDerivAt_planarDet hdG hdGt
  have hdet_GtGθ : ∀ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (θ : ℝ),
      planarDet (Gt (t, θ)) (Gθ (t, θ)) = t * planarDet (K θ - p₀) (deriv K θ) := by
    intro t ht θ; have hq : (t, θ) ∈ U := hmem_U ht θ
    have hdF : DifferentiableAt ℝ F (H (t, θ)) := (hF_cd _ hq).differentiableAt two_ne_zero
    have hdK : HasDerivAt K (deriv K θ) θ := (hK.differentiable two_ne_zero θ).hasDerivAt
    have hdHt : HasDerivAt (fun t' : ℝ ↦ H (t', θ)) (K θ - p₀) t := by
      have hsm : HasDerivAt (fun t' : ℝ ↦ t' • (K θ - p₀)) ((1 : ℝ) • (K θ - p₀)) t :=
        (hasDerivAt_id t).smul_const (K θ - p₀)
      rw [one_smul] at hsm; exact hsm.const_add p₀
    have hdHθ : HasDerivAt (fun s : ℝ ↦ H (t, s)) (t • deriv K θ) θ :=
      ((hdK.sub_const p₀).const_smul t).const_add p₀
    have hGt_eq : Gt (t, θ) = fderiv ℝ F (H (t, θ)) (K θ - p₀) := by
      have hin : HasDerivAt (fun t' : ℝ ↦ (t', θ)) ((1 : ℝ), (0 : ℝ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t θ)
      have h1 := (((hG_cd (t, θ) hq).differentiableAt two_ne_zero).hasFDerivAt).comp_hasDerivAt t
        hin
      exact h1.unique ((hdF.hasFDerivAt.comp_hasDerivAt t hdHt).sub_const (F p₀))
    have hGθ_eq : Gθ (t, θ) = fderiv ℝ F (H (t, θ)) (t • deriv K θ) := by
      have hin : HasDerivAt (fun s : ℝ ↦ (t, s)) ((0 : ℝ), (1 : ℝ)) θ :=
        (hasDerivAt_const θ t).prodMk (hasDerivAt_id θ)
      have h1 := (((hG_cd (t, θ) hq).differentiableAt two_ne_zero).hasFDerivAt).comp_hasDerivAt θ
        hin
      exact h1.unique ((hdF.hasFDerivAt.comp_hasDerivAt θ hdHθ).sub_const (F p₀))
    rw [hGt_eq, hGθ_eq]
    have hpull := planarDet_linearMap_apply (fderiv ℝ F (H (t, θ))).toLinearMap
      (K θ - p₀) (t • deriv K θ)
    simp only [ContinuousLinearMap.coe_coe] at hpull
    rw [hpull, hF.2 (H (t, θ)) hq, one_mul]
    simp only [planarDet_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have hschwarz : ∀ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (θ : ℝ),
      deriv (φ₁ θ) t = deriv (φ₂ t) θ + 2 * t * planarDet (K θ - p₀) (deriv K θ) := by
    intro t ht θ; have hq : (t, θ) ∈ U := hmem_U ht θ
    have hsymm : fderiv ℝ (fderiv ℝ G) (t, θ) (1, 0) (0, 1) =
        fderiv ℝ (fderiv ℝ G) (t, θ) (0, 1) (1, 0) :=
      ((hG_cd (t, θ) hq).isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
    rw [(hφ₁_deriv (t, θ) hq).deriv, (hφ₂_deriv (t, θ) hq).deriv, hsymm,
      planarDet_swap (Gθ (t, θ)) (Gt (t, θ)), hdet_GtGθ ht θ]; ring
  let A : ℝ → ℝ → ℝ := fun t θ ↦ deriv (φ₁ θ) t
  have hA_cont : ContinuousOn A.uncurry (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    let Aexp : ℝ × ℝ → ℝ := fun q ↦
      planarDet (Gt q) (Gθ q) + planarDet (G q) (fderiv ℝ (fderiv ℝ G) q (1, 0) (0, 1))
    refine ContinuousOn.congr (f := Aexp) (fun q ⟨ht, _⟩ ↦ by
      have hq : q ∈ U := hmem_U ht q.2
      have hcG2 : ContinuousAt (fun z ↦ fderiv ℝ (fderiv ℝ G) z (1, 0) (0, 1)) q :=
        (((ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0 : ℝ), (1 : ℝ))).continuous.comp
          (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ × ℝ)
            ((1 : ℝ), (0 : ℝ))).continuous).continuousAt).comp
          (((hG_cd q hq).fderiv_right le_rfl).continuousAt_fderiv one_ne_zero)
      exact ((((hGt_cd q hq).continuousAt.fst.mul (hGθ_cd q hq).continuousAt.snd).sub
        ((hGt_cd q hq).continuousAt.snd.mul (hGθ_cd q hq).continuousAt.fst)).add
        (((hG_cd q hq).continuousAt.fst.mul hcG2.snd).sub
          ((hG_cd q hq).continuousAt.snd.mul hcG2.fst))).continuousWithinAt)
      fun q ⟨ht, _⟩ ↦ (hφ₁_deriv q (hmem_U ht q.2)).deriv
  have hswap : (∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, A t θ) =
      ∫ θ in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, A t θ :=
    intervalIntegral_intervalIntegral_swap
      ((hA_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)
          (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)))
  have hint_t : ∀ θ : ℝ, (∫ t in (0 : ℝ)..1, A t θ) =
      planarDet (F (K θ) - F p₀) (deriv (F ∘ K) θ) := fun θ ↦ by
    have hcd1 : ContDiffOn ℝ 1 (φ₁ θ) (Icc 0 1) := fun t ht ↦
      (contDiffAt_planarDet (((hG_cd (t, θ) (hmem_U ht θ)).of_le one_le_two).comp t
        (contDiffAt_id.prodMk contDiffAt_const))
        ((hGθ_cd (t, θ) (hmem_U ht θ)).comp t
          (contDiffAt_id.prodMk contDiffAt_const))).contDiffWithinAt
    rw [intervalIntegral.integral_deriv_of_contDiffOn_Icc hcd1 zero_le_one]
    have h0 : φ₁ θ 0 = 0 := by simp [φ₁, G, H]
    have hd1 : Gθ (1, θ) = deriv (F ∘ K) θ := by
      have hin : HasDerivAt (fun s : ℝ ↦ ((1 : ℝ), s)) ((0 : ℝ), (1 : ℝ)) θ :=
        (hasDerivAt_const θ (1 : ℝ)).prodMk (hasDerivAt_id θ)
      have ha : HasDerivAt (fun s ↦ G (1, s)) (Gθ (1, θ)) θ :=
        (((hG_cd (1, θ) (hmem_U ⟨zero_le_one, le_rfl⟩ θ)).differentiableAt
          two_ne_zero).hasFDerivAt).comp_hasDerivAt θ hin
      have hGs : (fun s ↦ G (1, s)) = fun s ↦ (F ∘ K) s - F p₀ := by ext s <;> simp [G, H]
      rw [← ha.deriv, hGs, deriv_sub_const]
    have h1 : φ₁ θ 1 = planarDet (F (K θ) - F p₀) (deriv (F ∘ K) θ) := by
      have hG1 : G (1, θ) = F (K θ) - F p₀ := by simp [G, H]
      simp [φ₁, hG1, hd1]
    rw [h1, h0, sub_zero]
  have hint_θ : ∀ t ∈ Icc (0 : ℝ) 1, (∫ θ in (0 : ℝ)..1, A t θ) =
      (2 * t) * ∫ θ in (0 : ℝ)..1, planarDet (K θ - p₀) (deriv K θ) := fun t ht ↦ by
    have hcd2 : ContDiffOn ℝ 1 (φ₂ t) (Icc 0 1) := fun θ _ ↦
      (contDiffAt_planarDet (((hG_cd (t, θ) (hmem_U ht θ)).of_le one_le_two).comp θ
        (contDiffAt_const.prodMk contDiffAt_id))
        ((hGt_cd (t, θ) (hmem_U ht θ)).comp θ
          (contDiffAt_const.prodMk contDiffAt_id))).contDiffWithinAt
    have hφ₂_int : IntervalIntegrable (deriv (φ₂ t)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one (fun θ _ ↦ ?_)
      have hq : (t, θ) ∈ U := hmem_U ht θ
      have hcG := (hG_cd (t, θ) hq).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
      have hcGt := (hGt_cd (t, θ) hq).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
      have hcGθ := (hGθ_cd (t, θ) hq).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
      have hcG2 : ContinuousAt (fun s ↦ fderiv ℝ (fderiv ℝ G) (t, s) (0, 1) (1, 0)) θ :=
        (((ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((1 : ℝ), (0 : ℝ))).continuous.comp
          (ContinuousLinearMap.apply ℝ ((ℝ × ℝ) →L[ℝ] ℝ × ℝ)
            ((0 : ℝ), (1 : ℝ))).continuous).continuousAt.comp
          (((hG_cd (t, θ) hq).fderiv_right le_rfl).continuousAt_fderiv one_ne_zero)).comp
          (continuousAt_const.prodMk continuousAt_id)
      have heq : (fun s ↦ deriv (φ₂ t) s) =ᶠ[𝓝 θ] fun s ↦
          planarDet (Gθ (t, s)) (Gt (t, s)) +
            planarDet (G (t, s)) (fderiv ℝ (fderiv ℝ G) (t, s) (0, 1) (1, 0)) :=
        Eventually.of_forall fun s ↦ (hφ₂_deriv (t, s) (hmem_U ht s)).deriv
      exact (((hcGθ.fst.mul hcGt.snd).sub (hcGθ.snd.mul hcGt.fst)).add
        ((hcG.fst.mul hcG2.snd).sub (hcG.snd.mul hcG2.fst))).congr heq.symm |>.continuousWithinAt
    have hK_cont : Continuous fun θ ↦ planarDet (K θ - p₀) (deriv K θ) :=
      (contDiff_planarDet ((hK.of_le one_le_two).sub contDiff_const)
        (((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp hK).2.2)).continuous
    have hrew : (fun θ ↦ A t θ) =
        fun θ ↦ deriv (φ₂ t) θ + 2 * t * planarDet (K θ - p₀) (deriv K θ) :=
      funext (hschwarz ht)
    rw [show (∫ θ in (0 : ℝ)..1, A t θ) =
        ∫ θ in (0 : ℝ)..1, deriv (φ₂ t) θ + 2 * t * planarDet (K θ - p₀) (deriv K θ) from
      by rw [hrew]]
    have hK_int : IntervalIntegrable (fun θ ↦ 2 * t * planarDet (K θ - p₀) (deriv K θ))
        volume 0 1 :=
      (continuous_const.mul hK_cont).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hφ₂_int hK_int,
      intervalIntegral.integral_deriv_of_contDiffOn_Icc hcd2 zero_le_one]
    have hper_φ₂ : φ₂ t 1 = φ₂ t 0 := by
      have hK10 : K 1 = K 0 := by simpa using hper 0
      have hG10 : ∀ s : ℝ, G (s, 1) = G (s, 0) := fun s ↦ by simp [G, H, hK10]
      have hin1 : HasDerivAt (fun s : ℝ ↦ (s, (1 : ℝ))) ((1 : ℝ), (0 : ℝ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t (1 : ℝ))
      have hin0 : HasDerivAt (fun s : ℝ ↦ (s, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
      have hGt1 : Gt (t, 1) = deriv (fun s ↦ G (s, 1)) t :=
        ((((hG_cd (t, 1) (hmem_U ht 1)).differentiableAt two_ne_zero).hasFDerivAt).comp_hasDerivAt
          t hin1).deriv.symm
      have hGt0 : Gt (t, 0) = deriv (fun s ↦ G (s, 0)) t :=
        ((((hG_cd (t, 0) (hmem_U ht 0)).differentiableAt two_ne_zero).hasFDerivAt).comp_hasDerivAt
          t hin0).deriv.symm
      change planarDet (G (t, 1)) (Gt (t, 1)) = planarDet (G (t, 0)) (Gt (t, 0))
      rw [hG10 t, hGt1, hGt0, show (fun s ↦ G (s, 1)) = fun s ↦ G (s, 0) from funext hG10]
    rw [hper_φ₂, sub_self, zero_add, intervalIntegral.integral_const_mul]
  have hlhs : (∫ θ in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, A t θ) =
      ∫ θ in (0 : ℝ)..1, planarDet ((F ∘ K) θ) (deriv (F ∘ K) θ) := by
    simp_rw [hint_t]
    exact integral_planarDet_sub_const (hper.comp F) (fun θ _ ↦
      (((hF_cd (K θ) (hK_mem θ)).of_le one_le_two).comp θ
        (hK.of_le one_le_two).contDiffAt).contDiffWithinAt) (F p₀)
  have hrhs : (∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..1, A t θ) =
      ∫ θ in (0 : ℝ)..1, planarDet (K θ) (deriv K θ) := by
    have hcongr : EqOn (fun t ↦ ∫ θ in (0 : ℝ)..1, A t θ)
        (fun t ↦ (2 * t) * ∫ θ in (0 : ℝ)..1, planarDet (K θ - p₀) (deriv K θ))
        (uIcc (0 : ℝ) 1) := fun t ht ↦ hint_θ t (by rwa [uIcc_of_le zero_le_one] at ht)
    rw [intervalIntegral.integral_congr hcongr]
    have hmul_const : (∫ t in (0 : ℝ)..1,
        (2 * t) * ∫ θ in (0 : ℝ)..1, planarDet (K θ - p₀) (deriv K θ)) =
        (∫ t in (0 : ℝ)..1, 2 * t) * ∫ θ in (0 : ℝ)..1, planarDet (K θ - p₀) (deriv K θ) :=
      intervalIntegral.integral_mul_const _ _
    rw [hmul_const]
    have hint_2t : (∫ t in (0 : ℝ)..1, 2 * t) = 1 := by
      have hd := fun t (_ : t ∈ uIcc (0 : ℝ) 1) ↦ (hasDerivAt_id' t).mul (hasDerivAt_id' t)
      have h2t : (∫ t in (0 : ℝ)..1, 2 * t) = ∫ t in (0 : ℝ)..1, (1 * t + t * 1) :=
        intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [h2t, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_const.mul continuous_id).add
          (continuous_id.mul continuous_const)).intervalIntegrable 0 1)]
      simp
    rw [hint_2t, one_mul]
    exact integral_planarDet_sub_const hper (hK.of_le one_le_two).contDiffOn p₀
  rw [mappedLoopArea_def, signedLoopArea_def, signedLoopArea_def, ← hlhs, ← hswap, hrhs]

/-- **Global enclosed-area invariance**: if $F : \mathbb{R}^2 \to \mathbb{R}^2$ is area-preserving
and $K : \mathbb{R} \to \mathbb{R}^2$ is a $1$-periodic $C^2$ curve, then $A_3(K) = A_1(K)$. -/
theorem IsAreaPreserving.mappedLoopArea_eq_signedLoopArea
    {F : ℝ × ℝ → ℝ × ℝ} {K : ℝ → ℝ × ℝ} (hF : IsAreaPreserving F)
    (hper : Periodic K 1) (hK : ContDiff ℝ 2 K) : mappedLoopArea F K = signedLoopArea K :=
  mappedLoopArea_eq_signedLoopArea_of_starConvex isOpen_univ (starConvex_univ (0 : ℝ × ℝ))
    (hF.isAreaPreservingOn univ) hper hK fun _ ↦ mem_univ _

end SignedLoopArea

/-! ### Circle parameterizations and rigid planar rotations -/

section CircleParam

/-- Descended circle parameterization `UnitAddCircle → ℝ × ℝ` of a $1$-periodic planar curve $K$
(and $0$ if $K$ is not $1$-periodic). -/
noncomputable def circleParam (K : ℝ → ℝ × ℝ) : UnitAddCircle → ℝ × ℝ :=
  @dite _ (Periodic K 1) (Classical.propDecidable _) (fun hper ↦ hper.lift) (fun _ ↦ 0)

lemma circleParam_def (K : ℝ → ℝ × ℝ) :
    circleParam K = @dite _ (Periodic K 1) (Classical.propDecidable _)
      (fun hper ↦ hper.lift) (fun _ ↦ 0) := rfl

/-- Evaluation of `circleParam` on real representatives for a $1$-periodic curve $K$. -/
theorem circleParam_coe {K : ℝ → ℝ × ℝ} (hper : Periodic K 1) (θ : ℝ) :
    circleParam K (θ : UnitAddCircle) = K θ := by
  classical
  rw [circleParam_def, dite_eq_left hper]
  exact hper.lift_coe θ

/-- For a $1$-periodic curve $K$, the image of `circleParam K` equals `Set.range K`. -/
theorem range_circleParam {K : ℝ → ℝ × ℝ} (hper : Periodic K 1) :
    range (circleParam K) = range K := by
  ext y
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨θ, hθ⟩ ↦ ⟨(θ : UnitAddCircle), by rw [circleParam_coe hper, hθ]⟩⟩
  induction z using QuotientAddGroup.induction_on with | H θ =>
  exact ⟨θ, by rwa [circleParam_coe hper] at hz⟩

/-- If $K$ is $1$-periodic and continuous, then `circleParam K` is continuous on `UnitAddCircle`. -/
theorem continuous_circleParam {K : ℝ → ℝ × ℝ} (hper : Periodic K 1) (hcont : Continuous K) :
    Continuous (circleParam K) := by
  classical
  rw [circleParam_def, dite_eq_left hper]
  exact continuous_coinduced_dom.mpr hcont

/-- Homeomorphism `UnitAddCircle ≃ₜ Set.range K` induced by an injective continuous $1$-periodic
planar curve $K$. -/
noncomputable def circleParamHomeomorph {K : ℝ → ℝ × ℝ}
    (hper : Periodic K 1) (hcont : Continuous K) (hinj : Injective (circleParam K)) :
    UnitAddCircle ≃ₜ range K :=
  Continuous.homeoOfEquivCompactToT2
    (f := (Equiv.ofInjective (circleParam K) hinj).trans (Set.equivOfEq (range_circleParam hper)))
    ((continuous_circleParam hper hcont).subtype_mk fun z ↦ by
      rw [← range_circleParam hper]; exact mem_range_self z)

@[simp, grind =]
lemma coe_circleParamHomeomorph_apply {K : ℝ → ℝ × ℝ}
    (hper : Periodic K 1) (hcont : Continuous K) (hinj : Injective (circleParam K))
    (z : UnitAddCircle) :
    ((circleParamHomeomorph hper hcont hinj z : range K) : ℝ × ℝ) = circleParam K z := rfl

/-- Standard $1$-periodic unit-circle parameterization $\theta \mapsto (\cos(2\pi\theta),
\sin(2\pi\theta))$. -/
noncomputable def unitCircleParam (θ : ℝ) : ℝ × ℝ :=
  (Real.cos (2 * Real.pi * θ), Real.sin (2 * Real.pi * θ))

lemma unitCircleParam_def (θ : ℝ) :
    unitCircleParam θ = (Real.cos (2 * Real.pi * θ), Real.sin (2 * Real.pi * θ)) := rfl

@[simp, grind =]
lemma unitCircleParam_apply (θ : ℝ) :
    unitCircleParam θ = (Real.cos (2 * Real.pi * θ), Real.sin (2 * Real.pi * θ)) := rfl

/-- `unitCircleParam` is $1$-periodic. -/
theorem periodic_unitCircleParam : Periodic unitCircleParam 1 := fun θ ↦ by
  ext <;> simp only [unitCircleParam_apply, mul_add, mul_one]
  · exact Real.cos_add_two_pi (2 * Real.pi * θ)
  · exact Real.sin_add_two_pi (2 * Real.pi * θ)

/-- `unitCircleParam` is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_unitCircleParam {n : ℕ∞ω} : ContDiff ℝ n unitCircleParam :=
  (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).prodMk
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

/-- The descended circle map `circleParam unitCircleParam` is injective on `UnitAddCircle`. -/
theorem injective_circleParam_unitCircleParam : Injective (circleParam unitCircleParam) := by
  intro z₁ z₂ h12
  induction z₁ using QuotientAddGroup.induction_on with | H θ₁ =>
  induction z₂ using QuotientAddGroup.induction_on with | H θ₂ =>
  rw [circleParam_coe periodic_unitCircleParam, circleParam_coe periodic_unitCircleParam,
    unitCircleParam_apply, unitCircleParam_apply, Prod.mk.injEq] at h12
  have hexp : Complex.exp (2 * Real.pi * θ₁ * Complex.I) =
      Complex.exp (2 * Real.pi * θ₂ * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    exact_mod_cast congrArg₂ (fun a b : ℂ ↦ a + b * Complex.I)
      (congrArg Complex.ofReal h12.1) (congrArg Complex.ofReal h12.2)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hsub : θ₁ - θ₂ = k := by
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hmul : (2 * Real.pi * Complex.I : ℂ) * ((θ₁ - θ₂ : ℝ) : ℂ) =
        (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by push_cast; linear_combination hk
    exact_mod_cast Complex.ofReal_inj.mp (mul_left_cancel₀ h2pi hmul)
  exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub θ₁ θ₂).mpr ⟨k, hsub⟩

/-- Derivative of a scaled unit-circle parameterization $\theta \mapsto c(\cos(2\pi\theta),
\sin(2\pi\theta))$. -/
lemma hasDerivAt_circle_scaled (c θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (c * Real.cos (2 * Real.pi * s), c * Real.sin (2 * Real.pi * s)))
      (-2 * Real.pi * c * Real.sin (2 * Real.pi * θ),
        2 * Real.pi * c * Real.cos (2 * Real.pi * θ)) θ := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 * Real.pi)
  have h1 := ((Real.hasDerivAt_cos (2 * Real.pi * θ)).comp θ hlin).const_mul c
  have h2 := ((Real.hasDerivAt_sin (2 * Real.pi * θ)).comp θ hlin).const_mul c
  have h1' : HasDerivAt (fun s ↦ c * Real.cos (2 * Real.pi * s))
      (-2 * Real.pi * c * Real.sin (2 * Real.pi * θ)) θ := h1.congr_deriv (by ring)
  have h2' : HasDerivAt (fun s ↦ c * Real.sin (2 * Real.pi * s))
      (2 * Real.pi * c * Real.cos (2 * Real.pi * θ)) θ := h2.congr_deriv (by ring)
  exact h1'.prodMk h2'

/-- The unit circle parameterized counterclockwise by `unitCircleParam` encloses signed area $\pi$.
-/
theorem signedLoopArea_unitCircleParam : signedLoopArea unitCircleParam = Real.pi := by
  rw [signedLoopArea_def]
  have hterm (θ : ℝ) : planarDet (unitCircleParam θ) (deriv unitCircleParam θ) = 2 * Real.pi := by
    have hd : HasDerivAt unitCircleParam
        (-2 * Real.pi * Real.sin (2 * Real.pi * θ),
          2 * Real.pi * Real.cos (2 * Real.pi * θ)) θ := by
      have h0 := hasDerivAt_circle_scaled 1 θ
      refine h0.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp [unitCircleParam_apply]) |>.congr_deriv ?_
      ext <;> ring
    rw [hd.deriv, unitCircleParam_apply, planarDet_apply]
    linear_combination 2 * Real.pi * Real.cos_sq_add_sin_sq (2 * Real.pi * θ)
  simp_rw [hterm]; rw [intervalIntegral.integral_const]; simp only [sub_zero, smul_eq_mul]; ring

/-- Rigid planar rotation $(x, y) \mapsto (x \cos\alpha - y \sin\alpha,
x \sin\alpha + y \cos\alpha)$ by angle $\alpha \in \mathbb{R}$. -/
noncomputable def planarRotation (α : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * Real.cos α - z.2 * Real.sin α, z.1 * Real.sin α + z.2 * Real.cos α)

lemma planarRotation_def (α : ℝ) (z : ℝ × ℝ) :
    planarRotation α z =
      (z.1 * Real.cos α - z.2 * Real.sin α, z.1 * Real.sin α + z.2 * Real.cos α) := rfl

@[simp, grind =]
lemma planarRotation_apply (α : ℝ) (z : ℝ × ℝ) :
    planarRotation α z =
      (z.1 * Real.cos α - z.2 * Real.sin α, z.1 * Real.sin α + z.2 * Real.cos α) := rfl

private noncomputable def planarRotationCLM (α : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := planarRotation α
      map_add' u v := by ext <;> simp <;> ring
      map_smul' c u := by ext <;> simp <;> ring }

/-- Every rigid rotation `planarRotation α` is $C^\infty$, bijective, and area-preserving. -/
theorem isAreaPreserving_planarRotation (α : ℝ) :
    ContDiff ℝ ∞ (planarRotation α) ∧ Bijective (planarRotation α) ∧
      IsAreaPreserving (planarRotation α) := by
  have heq : planarRotation α = planarRotationCLM α := rfl
  have hcd : ContDiff ℝ ∞ (planarRotation α) := heq ▸ (planarRotationCLM α).contDiff
  have hinv_l (z : ℝ × ℝ) : planarRotation (-α) (planarRotation α z) = z := by
    ext <;> simp only [planarRotation_apply, Real.cos_neg, Real.sin_neg]
    · linear_combination z.1 * Real.cos_sq_add_sin_sq α
    · linear_combination z.2 * Real.cos_sq_add_sin_sq α
  have hinv_r (z : ℝ × ℝ) : planarRotation α (planarRotation (-α) z) = z := by
    ext <;> simp only [planarRotation_apply, Real.cos_neg, Real.sin_neg]
    · linear_combination z.1 * Real.cos_sq_add_sin_sq α
    · linear_combination z.2 * Real.cos_sq_add_sin_sq α
  refine ⟨hcd, (Function.bijective_iff_has_inverse).mpr ⟨planarRotation (-α), hinv_l, hinv_r⟩,
    hcd.of_le (by simp), fun z ↦ ?_⟩
  rw [det_fderiv_planar_eq, heq, (planarRotationCLM α).fderiv]
  change planarDet (planarRotation α (1, 0)) (planarRotation α (0, 1)) = 1
  simp only [planarRotation_apply, planarDet_apply]
  linear_combination Real.cos_sq_add_sin_sq α

end CircleParam

end Papers.arxiv_2306_16597
