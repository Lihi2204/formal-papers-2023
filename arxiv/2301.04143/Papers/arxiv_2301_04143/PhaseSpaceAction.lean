module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex S. Arvanitakis, "Topological defects
   as lagrangian correspondences", arXiv:2301.04143 (v3), https://arxiv.org/abs/2301.04143v3, DOI:
   https://doi.org/10.1103/PhysRevD.107.066016. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Symplectic.Manifold.TwistedProd
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Phase-Space Action, Type 1 Canonical Transformations, and Dirac Quantization

This module formalizes Section 1 and the Dirac quantization condition of Section 2 of
`arXiv:2301.04143v3` (`arXivV3.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_04143.phaseSpaceAction`: the Hamiltonian phase-space action
  `∫ t in T_I..T_F, (p t * deriv x t - h (x t) (p t))` on `T^* ℝ`.
* `Papers.arxiv_2301_04143.worldlineIntegrand`, `Papers.arxiv_2301_04143.worldlineAction`:
  the general worldline action `∫ t in T_I..T_F, (θ (γ t) (γ' t) - h (γ t))` on a manifold `M`,
  identified with `phaseSpaceAction` on `CotangentBundle 𝓘(ℝ) ℝ` via `liouvilleForm`.
* `Papers.arxiv_2301_04143.phaseSpaceAction_sub_eq_of_eq_add_deriv`,
  `Papers.arxiv_2301_04143.hasDerivAt_phaseSpaceAction_iff_of_eq_add_deriv`, and
  `Papers.arxiv_2301_04143.phaseSpaceAction_sub_eq_of_type1`: generating-function boundary
  difference, fixed-endpoint variational equivalence, and type 1 canonical transformation identity.
* `Papers.arxiv_2301_04143.IsDiracQuantized`: Dirac quantization condition for smooth two-forms
  on closed oriented test surfaces, together with preservation under `SmoothTwoForm.twistedProd`.

## Source correspondence

* `eq:phasespaceaction` (`arXivV3.tex:72-75`): `phaseSpaceAction`,
  `worldlineAction_liouvilleForm_eq_phaseSpaceAction`.
* Generating function boundary difference & variational equivalence (`arXivV3.tex:78-83`):
  `phaseSpaceAction_sub_eq_of_eq_add_deriv`, `hasDerivAt_phaseSpaceAction_iff_of_eq_add_deriv`.
* `eq:type1cantransf` (`arXivV3.tex:86`): `type1_integrand_identity`,
  `phaseSpaceAction_sub_eq_of_type1`.
* `eq:quantizationcondition` (`arXivV3.tex:98-102`) & Sec. 4 (`arXivV3.tex:189`):
  `IsDiracQuantized`, `IsDiracQuantized.twistedProd`, `IsDiracQuantized.neg_twistedProd`.

## Formalization Notes

None.
-/

public noncomputable section

open Bundle Filter MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2301_04143

private lemma singleton_vec_eq_const {α : Type*} (v : α) :
    (fun _ : Fin 1 ↦ v) = ![v] :=
  funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl

/-! ### 1. Canonical Phase-Space Action and Type 1 Generating Functions -/

section PhaseSpaceAction

/-- The integrand `p t * deriv x t - h (x t) (p t)` of the canonical phase-space action on
`T^* ℝ`. -/
def phaseSpaceIntegrand (x p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  p t * deriv x t - h (x t) (p t)

/-- Unapplied defining equation for `phaseSpaceIntegrand`. -/
theorem phaseSpaceIntegrand_def (x p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) :
    phaseSpaceIntegrand x p h = fun t ↦ p t * deriv x t - h (x t) (p t) := (rfl)

/-- Evaluation of `phaseSpaceIntegrand` at a time `t`. -/
@[simp]
theorem phaseSpaceIntegrand_apply (x p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (t : ℝ) :
    phaseSpaceIntegrand x p h t = p t * deriv x t - h (x t) (p t) := (rfl)

/-- The canonical phase-space action `∫ t in T_I..T_F, (p t * deriv x t - h (x t) (p t))`
on `T^* ℝ`. -/
def phaseSpaceAction (x p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (T_I T_F : ℝ) : ℝ :=
  ∫ t in T_I..T_F, (p t * deriv x t - h (x t) (p t))

/-- Defining equation for `phaseSpaceAction`. -/
theorem phaseSpaceAction_def (x p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (T_I T_F : ℝ) :
    phaseSpaceAction x p h T_I T_F = ∫ t in T_I..T_F, (p t * deriv x t - h (x t) (p t)) :=
  (rfl)

/-- The worldline integrand `θ (γ t) (γ' t) - h (γ t)` for a smooth `1`-form `θ` and
Hamiltonian `h` on a manifold `M`. -/
def worldlineIntegrand {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (θ : TauCeti.SmoothForm I M ℝ 1) (h : M → ℝ) (γ : ℝ → M)
    (t : ℝ) : ℝ :=
  θ.1 (γ t) ![TauCeti.Manifold.curveVelocity I γ t] - h (γ t)

/-- Unapplied defining equation for `worldlineIntegrand`. -/
theorem worldlineIntegrand_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (θ : TauCeti.SmoothForm I M ℝ 1) (h : M → ℝ) (γ : ℝ → M) :
    worldlineIntegrand θ h γ =
      fun t ↦ θ.1 (γ t) ![TauCeti.Manifold.curveVelocity I γ t] - h (γ t) := (rfl)

/-- Evaluation of `worldlineIntegrand` at a time `t`. -/
@[simp]
theorem worldlineIntegrand_apply {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (θ : TauCeti.SmoothForm I M ℝ 1) (h : M → ℝ) (γ : ℝ → M) (t : ℝ) :
    worldlineIntegrand θ h γ t = θ.1 (γ t) ![TauCeti.Manifold.curveVelocity I γ t] - h (γ t) :=
  (rfl)

/-- The worldline action `∫ t in T_I..T_F, worldlineIntegrand θ h γ t` on a manifold `M`. -/
def worldlineAction {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (θ : TauCeti.SmoothForm I M ℝ 1) (h : M → ℝ) (γ : ℝ → M)
    (T_I T_F : ℝ) : ℝ :=
  ∫ t in T_I..T_F, worldlineIntegrand θ h γ t

/-- Defining equation for `worldlineAction`. -/
theorem worldlineAction_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (θ : TauCeti.SmoothForm I M ℝ 1) (h : M → ℝ) (γ : ℝ → M)
    (T_I T_F : ℝ) :
    worldlineAction θ h γ T_I T_F = ∫ t in T_I..T_F, worldlineIntegrand θ h γ t := (rfl)

/-- A `1`-form paired with a `C¹` curve minus a continuous Hamiltonian along the curve is interval
integrable on any interval. -/
theorem intervalIntegrable_worldlineIntegrand {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (θ : TauCeti.SmoothForm I M ℝ 1) {h : M → ℝ}
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) {a b : ℝ}
    (hh : ContinuousOn (fun t ↦ h (γ t)) (uIcc a b)) :
    IntervalIntegrable (worldlineIntegrand θ h γ) volume a b := by
  have h1 := ((θ.isSmoothForm.of_le (by simp)).intervalIntegrable_apply_curveVelocity hγ a b)
    |>.congr fun t _ ↦ by rw [singleton_vec_eq_const]
  exact (h1.sub hh.intervalIntegrable).congr fun t _ ↦ (worldlineIntegrand_apply θ h γ t).symm

/-- Additivity of `worldlineAction` over adjacent intervals. -/
theorem worldlineAction_add_adjacent {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (θ : TauCeti.SmoothForm I M ℝ 1) {h : M → ℝ} {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (hh : Continuous h) (a b c : ℝ) :
    worldlineAction θ h γ a b + worldlineAction θ h γ b c = worldlineAction θ h γ a c := by
  have hi := fun a' b' ↦ intervalIntegrable_worldlineIntegrand θ hγ
    (hh.comp hγ.continuous).continuousOn (a := a') (b := b')
  rw [worldlineAction_def, worldlineAction_def, worldlineAction_def]
  exact intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b c)

/-- `worldlineAction` equals `TauCeti.pathIntegral θ.1 γ a b - ∫ t in a..b, h (γ t)` when `γ`
is `C¹` and `h ∘ γ` is continuous on `[[a, b]]`. -/
theorem worldlineAction_eq_pathIntegral_sub {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (θ : TauCeti.SmoothForm I M ℝ 1) {h : M → ℝ}
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) {a b : ℝ}
    (hh : ContinuousOn (fun t ↦ h (γ t)) (uIcc a b)) :
    worldlineAction θ h γ a b = TauCeti.pathIntegral θ.1 γ a b - ∫ t in a..b, h (γ t) := by
  have h1 := ((θ.isSmoothForm.of_le (by simp)).intervalIntegrable_apply_curveVelocity hγ a b)
    |>.congr fun t _ ↦ by rw [singleton_vec_eq_const]
  rw [worldlineAction_def, TauCeti.pathIntegral_def]
  simp_rw [worldlineIntegrand_apply]
  rw [intervalIntegral.integral_sub h1 hh.intervalIntegrable]
  exact congrArg (· - _)
    (intervalIntegral.integral_congr fun t _ ↦ by rw [singleton_vec_eq_const])

/-- Lift a trajectory `(x, p) : ℝ → ℝ × ℝ` to a curve in `CotangentBundle 𝓘(ℝ) ℝ`. -/
def realCotangentLift (x p : ℝ → ℝ) (t : ℝ) : TauCeti.CotangentBundle 𝓘(ℝ) ℝ :=
  Bundle.TotalSpace.mk' (ℝ →L[ℝ] ℝ) (x t)
    (p t • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) (x t)))

/-- Defining equation for `realCotangentLift`. -/
theorem realCotangentLift_def (x p : ℝ → ℝ) :
    realCotangentLift x p = fun t ↦ Bundle.TotalSpace.mk' (ℝ →L[ℝ] ℝ) (x t)
      (p t • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) (x t))) := (rfl)

/-- The base projection of `realCotangentLift x p t` is `x t`. -/
@[simp]
theorem realCotangentLift_proj (x p : ℝ → ℝ) (t : ℝ) :
    (realCotangentLift x p t).proj = x t := (rfl)

/-- The covector of `realCotangentLift x p t` evaluates on `v` as `p t • v`. -/
@[simp]
theorem realCotangentLift_snd_apply (x p : ℝ → ℝ) (t : ℝ) (v : TangentSpace 𝓘(ℝ) (x t)) :
    (realCotangentLift x p t).2 v = p t • v := by rw [realCotangentLift_def]; rfl

/-- Lift a Hamiltonian `h : ℝ → ℝ → ℝ` to a function on `CotangentBundle 𝓘(ℝ) ℝ`. -/
def realCotangentHamiltonian (h : ℝ → ℝ → ℝ) (z : TauCeti.CotangentBundle 𝓘(ℝ) ℝ) : ℝ :=
  h z.proj (z.2 (1 : ℝ))

/-- Unapplied defining equation for `realCotangentHamiltonian`. -/
theorem realCotangentHamiltonian_def (h : ℝ → ℝ → ℝ) :
    realCotangentHamiltonian h = fun z ↦ h z.proj (z.2 (1 : ℝ)) := (rfl)

/-- Evaluation of `realCotangentHamiltonian`. -/
@[simp]
theorem realCotangentHamiltonian_apply (h : ℝ → ℝ → ℝ) (z : TauCeti.CotangentBundle 𝓘(ℝ) ℝ) :
    realCotangentHamiltonian h z = h z.proj (z.2 (1 : ℝ)) := (rfl)

/-- Along `realCotangentLift x p`, `realCotangentHamiltonian h` recovers `h (x t) (p t)`. -/
theorem realCotangentHamiltonian_realCotangentLift (h : ℝ → ℝ → ℝ) (x p : ℝ → ℝ) (t : ℝ) :
    realCotangentHamiltonian h (realCotangentLift x p t) = h (x t) (p t) := by
  rw [realCotangentHamiltonian_apply, realCotangentLift_proj]
  change h (x t) ((p t • ContinuousLinearMap.id ℝ ℝ) (1 : ℝ)) = h (x t) (p t); simp

/-- Differentiability of `realCotangentLift x p` at `t` from differentiability of `x` and `p`. -/
theorem mdifferentiableAt_realCotangentLift {x p : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hp : DifferentiableAt ℝ p t) :
    MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (realCotangentLift x p) t := by
  rw [realCotangentLift_def, mdifferentiableAt_hom_bundle]
  refine ⟨hx.mdifferentiableAt, ?_⟩
  have hcoord : (fun s ↦ ContinuousLinearMap.inCoordinates ℝ (TangentSpace 𝓘(ℝ)) ℝ
      (Bundle.Trivial ℝ ℝ) (x t) (x s) (x t) (x s)
      (p s • ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ) (x s)))) =
      fun s ↦ p s • ContinuousLinearMap.id ℝ ℝ := by
    funext s; ext
    simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, TangentBundle.symmL_model_space,
      ContinuousLinearMap.id_comp]
    change (p s • ContinuousLinearMap.id ℝ ℝ) ((1 : ℝ →L[ℝ] ℝ) 1) =
      (p s • ContinuousLinearMap.id ℝ ℝ) 1; simp
  rw [hcoord]; exact (hp.smul_const (ContinuousLinearMap.id ℝ ℝ)).mdifferentiableAt

/-- Evaluating the Liouville `1`-form of `CotangentBundle 𝓘(ℝ) ℝ` along `realCotangentLift x p`
yields `p t * deriv x t`. -/
theorem liouvilleForm_realCotangentLift {x p : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hp : DifferentiableAt ℝ p t) :
    (TauCeti.CotangentBundle.liouvilleForm 𝓘(ℝ) ℝ).1 (realCotangentLift x p t)
      ![TauCeti.Manifold.curveVelocity (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (realCotangentLift x p) t] =
      p t * deriv x t := by
  rw [TauCeti.CotangentBundle.liouvilleForm_apply, Matrix.cons_val_zero]
  have hvel := TauCeti.Manifold.curveVelocityWithin_map (s := Set.univ)
    ((contMDiff_proj (n := ∞) _).mdifferentiableAt (by simp))
    uniqueDiffWithinAt_univ (mdifferentiableAt_realCotangentLift hx hp).mdifferentiableWithinAt
  simp only [TauCeti.Manifold.curveVelocityWithin_univ] at hvel
  change (realCotangentLift x p t).2 (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ)
    (π (ℝ →L[ℝ] ℝ) (fun q : ℝ ↦ TangentSpace 𝓘(ℝ) q →L[ℝ] ℝ)) (realCotangentLift x p t)
    (TauCeti.Manifold.curveVelocity (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ))
      (realCotangentLift x p) t)) = p t * deriv x t
  rw [← hvel, show (π (ℝ →L[ℝ] ℝ) (fun q : ℝ ↦ TangentSpace 𝓘(ℝ) q →L[ℝ] ℝ)) ∘
      realCotangentLift x p = x from funext fun s ↦ realCotangentLift_proj x p s,
    TauCeti.Manifold.curveVelocity_eq_deriv]
  change (p t • ContinuousLinearMap.id ℝ ℝ) (deriv x t) = p t * deriv x t; simp

/-- Along `realCotangentLift x p`, the worldline integrand of `liouvilleForm` equals the
canonical phase-space integrand `p t * deriv x t - h (x t) (p t)`. -/
theorem worldlineIntegrand_liouvilleForm_eq {x p : ℝ → ℝ} (h : ℝ → ℝ → ℝ) {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hp : DifferentiableAt ℝ p t) :
    worldlineIntegrand (TauCeti.CotangentBundle.liouvilleForm 𝓘(ℝ) ℝ)
      (realCotangentHamiltonian h) (realCotangentLift x p) t =
      p t * deriv x t - h (x t) (p t) := by
  rw [worldlineIntegrand_apply, liouvilleForm_realCotangentLift hx hp,
    realCotangentHamiltonian_realCotangentLift]

/-- On `CotangentBundle 𝓘(ℝ) ℝ`, `worldlineAction` for `liouvilleForm` and
`realCotangentHamiltonian h` along `realCotangentLift x p` agrees with `phaseSpaceAction`. -/
theorem worldlineAction_liouvilleForm_eq_phaseSpaceAction {x p : ℝ → ℝ} (h : ℝ → ℝ → ℝ)
    {T_I T_F : ℝ} (hx : ∀ t ∈ uIcc T_I T_F, DifferentiableAt ℝ x t)
    (hp : ∀ t ∈ uIcc T_I T_F, DifferentiableAt ℝ p t) :
    worldlineAction (TauCeti.CotangentBundle.liouvilleForm 𝓘(ℝ) ℝ)
      (realCotangentHamiltonian h) (realCotangentLift x p) T_I T_F =
      phaseSpaceAction x p h T_I T_F := by
  rw [worldlineAction_def, phaseSpaceAction_def]
  exact intervalIntegral.integral_congr fun t ht ↦
    worldlineIntegrand_liouvilleForm_eq h (hx t ht) (hp t ht)

/-- **Generating function boundary difference (`arXiv:2301.04143`, eq. (2))**:
if `p \dot x - h = p_2 \dot x_2 - h_2 + dF/dt` on `[T_I, T_F]` for `C¹` curves `x, x_2` and a
`C¹` generating function `F`, then the difference of actions equals the boundary difference
`F (x T_F, x_2 T_F) - F (x T_I, x_2 T_I)`. -/
theorem phaseSpaceAction_sub_eq_of_eq_add_deriv {x p x₂ p₂ : ℝ → ℝ} {h h₂ : ℝ → ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {T_I T_F : ℝ} (hx : ContDiff ℝ 1 x) (hx₂ : ContDiff ℝ 1 x₂)
    (hF : ContDiff ℝ 1 F)
    (hint₂ : IntervalIntegrable (fun t ↦ p₂ t * deriv x₂ t - h₂ (x₂ t) (p₂ t)) volume T_I T_F)
    (h_eq : ∀ t ∈ uIcc T_I T_F,
      p t * deriv x t - h (x t) (p t) =
        p₂ t * deriv x₂ t - h₂ (x₂ t) (p₂ t) + deriv (fun s ↦ F (x s, x₂ s)) t) :
    phaseSpaceAction x p h T_I T_F - phaseSpaceAction x₂ p₂ h₂ T_I T_F =
      F (x T_F, x₂ T_F) - F (x T_I, x₂ T_I) := by
  have hcomp : ContDiff ℝ 1 (fun s ↦ F (x s, x₂ s)) := hF.comp (hx.prodMk hx₂)
  have hintF : IntervalIntegrable (fun t ↦ deriv (fun s ↦ F (x s, x₂ s)) t) volume T_I T_F :=
    hcomp.continuous_deriv_one.intervalIntegrable T_I T_F
  rw [phaseSpaceAction_def, phaseSpaceAction_def, intervalIntegral.integral_congr h_eq,
    intervalIntegral.integral_add hint₂ hintF, add_sub_cancel_left]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ (hcomp.differentiable one_ne_zero t).hasDerivAt) hintF

/-- **Fixed-endpoint variational equivalence**: if a family of trajectories `(x ε, p ε)` and
`(x₂ ε, p₂ ε)` related by `p \dot x - h = p_2 \dot x_2 - h_2 + dF/dt` fixes all initial and final
positions `x ε T_I, x ε T_F, x₂ ε T_I, x₂ ε T_F` independently of the variational parameter `ε`,
then both phase-space actions have identical first variation in `ε` (hence identical stationary
trajectories / equations of motion). -/
theorem hasDerivAt_phaseSpaceAction_iff_of_eq_add_deriv
    {x p x₂ p₂ : ℝ → ℝ → ℝ} {h h₂ : ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ}
    {T_I T_F x_I x_F y_I y_F ε₀ v : ℝ} (hF : ContDiff ℝ 1 F)
    (hx : ∀ ε, ContDiff ℝ 1 (x ε)) (hx₂ : ∀ ε, ContDiff ℝ 1 (x₂ ε))
    (hint₂ : ∀ ε,
      IntervalIntegrable (fun t ↦ p₂ ε t * deriv (x₂ ε) t - h₂ (x₂ ε t) (p₂ ε t)) volume T_I T_F)
    (h_eq : ∀ ε, ∀ t ∈ uIcc T_I T_F,
      p ε t * deriv (x ε) t - h (x ε t) (p ε t) =
        p₂ ε t * deriv (x₂ ε) t - h₂ (x₂ ε t) (p₂ ε t) + deriv (fun s ↦ F (x ε s, x₂ ε s)) t)
    (hI : ∀ ε, x ε T_I = x_I) (hF_end : ∀ ε, x ε T_F = x_F)
    (hI₂ : ∀ ε, x₂ ε T_I = y_I) (hF₂ : ∀ ε, x₂ ε T_F = y_F) :
    HasDerivAt (fun ε ↦ phaseSpaceAction (x ε) (p ε) h T_I T_F) v ε₀ ↔
      HasDerivAt (fun ε ↦ phaseSpaceAction (x₂ ε) (p₂ ε) h₂ T_I T_F) v ε₀ := by
  have hdiff : (fun ε ↦ phaseSpaceAction (x ε) (p ε) h T_I T_F) =
      fun ε ↦ phaseSpaceAction (x₂ ε) (p₂ ε) h₂ T_I T_F + (F (x_F, y_F) - F (x_I, y_I)) := by
    funext ε
    have hsub := phaseSpaceAction_sub_eq_of_eq_add_deriv (hx ε) (hx₂ ε) hF (hint₂ ε) (h_eq ε)
    rw [hI ε, hF_end ε, hI₂ ε, hF₂ ε] at hsub
    linarith
  rw [hdiff]
  constructor
  · intro h1; simpa using h1.sub_const (F (x_F, y_F) - F (x_I, y_I))
  · intro h2; exact h2.add_const (F (x_F, y_F) - F (x_I, y_I))

/-- Pointwise integrand identity for a type 1 generating function `F (x, x₂)`
(`arXiv:2301.04143`, `eq:type1cantransf`). -/
theorem type1_integrand_identity {x p x₂ p₂ : ℝ → ℝ} {h h₂ : ℝ → ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {t : ℝ} (hF : DifferentiableAt ℝ F (x t, x₂ t))
    (hx : DifferentiableAt ℝ x t) (hx₂ : DifferentiableAt ℝ x₂ t)
    (hp : p t = deriv (fun u ↦ F (u, x₂ t)) (x t))
    (hp₂ : p₂ t = -deriv (fun v ↦ F (x t, v)) (x₂ t))
    (hh : h₂ (x₂ t) (p₂ t) = h (x t) (p t)) :
    p t * deriv x t - h (x t) (p t) =
      p₂ t * deriv x₂ t - h₂ (x₂ t) (p₂ t) + deriv (fun s ↦ F (x s, x₂ s)) t := by
  have h1 : HasDerivAt (fun u ↦ F (u, x₂ t)) (fderiv ℝ F (x t, x₂ t) (1, 0)) (x t) :=
    hF.hasFDerivAt.comp_hasDerivAt (x t)
      ((hasDerivAt_id (x t)).prodMk (hasDerivAt_const (x t) (x₂ t)))
  have h2 : HasDerivAt (fun v ↦ F (x t, v)) (fderiv ℝ F (x t, x₂ t) (0, 1)) (x₂ t) :=
    hF.hasFDerivAt.comp_hasDerivAt (x₂ t)
      ((hasDerivAt_const (x₂ t) (x t)).prodMk (hasDerivAt_id (x₂ t)))
  have h12 : HasDerivAt (fun s ↦ F (x s, x₂ s))
      (fderiv ℝ F (x t, x₂ t) (deriv x t, deriv x₂ t)) t :=
    hF.hasFDerivAt.comp_hasDerivAt t (hx.hasDerivAt.prodMk hx₂.hasDerivAt)
  have hderiv : deriv (fun s ↦ F (x s, x₂ s)) t =
      deriv (fun u ↦ F (u, x₂ t)) (x t) * deriv x t +
        deriv (fun v ↦ F (x t, v)) (x₂ t) * deriv x₂ t := by
    rw [h12.deriv, h1.deriv, h2.deriv, show (deriv x t, deriv x₂ t) =
      deriv x t • ((1 : ℝ), (0 : ℝ)) + deriv x₂ t • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [hderiv, ← hp, show deriv (fun v ↦ F (x t, v)) (x₂ t) = -p₂ t by linarith, hh]; ring

/-- **Type 1 canonical transformation action identity (`eq:type1cantransf`)**:
along `C¹` curves satisfying `p = ∂F/∂x`, `p₂ = -∂F/∂x₂`, and `h₂ = h`, the phase-space actions
differ by the boundary values of `F`. -/
theorem phaseSpaceAction_sub_eq_of_type1 {x p x₂ p₂ : ℝ → ℝ} {h h₂ : ℝ → ℝ → ℝ}
    {F : ℝ × ℝ → ℝ} {T_I T_F : ℝ} (hF : ContDiff ℝ 1 F) (hx : ContDiff ℝ 1 x)
    (hx₂ : ContDiff ℝ 1 x₂)
    (hh₂ : ContinuousOn (fun t ↦ h₂ (x₂ t) (p₂ t)) (uIcc T_I T_F))
    (hp : ∀ t ∈ uIcc T_I T_F, p t = deriv (fun u ↦ F (u, x₂ t)) (x t))
    (hp₂ : ∀ t ∈ uIcc T_I T_F, p₂ t = -deriv (fun v ↦ F (x t, v)) (x₂ t))
    (hh : ∀ t ∈ uIcc T_I T_F, h₂ (x₂ t) (p₂ t) = h (x t) (p t)) :
    phaseSpaceAction x p h T_I T_F - phaseSpaceAction x₂ p₂ h₂ T_I T_F =
      F (x T_F, x₂ T_F) - F (x T_I, x₂ T_I) := by
  have hp₂_cont : ContinuousOn p₂ (uIcc T_I T_F) := by
    refine (((((hF.continuous_fderiv one_ne_zero).comp
      (hx.continuous.prodMk hx₂.continuous)).clm_apply
      (continuous_const (y := ((0 : ℝ), (1 : ℝ))))).neg).continuousOn).congr fun t ht ↦ ?_
    have h2 : HasDerivAt (fun v ↦ F (x t, v)) (fderiv ℝ F (x t, x₂ t) (0, 1)) (x₂ t) :=
      (hF.differentiable one_ne_zero (x t, x₂ t)).hasFDerivAt.comp_hasDerivAt (x₂ t)
        ((hasDerivAt_const (x₂ t) (x t)).prodMk (hasDerivAt_id (x₂ t)))
    rw [hp₂ t ht, h2.deriv]; rfl
  refine phaseSpaceAction_sub_eq_of_eq_add_deriv hx hx₂ hF
    ((hp₂_cont.mul hx₂.continuous_deriv_one.continuousOn).sub hh₂).intervalIntegrable
    fun t ht ↦ type1_integrand_identity (hF.differentiable one_ne_zero _)
      (hx.differentiable one_ne_zero t) (hx₂.differentiable one_ne_zero t)
      (hp t ht) (hp₂ t ht) (hh t ht)

end PhaseSpaceAction

/-! ### 2. Dirac Quantization Condition and Twisted Products -/

section DiracQuantization

/-- **Dirac quantization condition (`eq:quantizationcondition`)**: a smooth two-form `σ` on `M`
satisfies Dirac quantization if its pullback along every smooth map `ι : S → M` from a compact
boundaryless Hausdorff oriented smooth surface `(S, J, o)` has integral in `2πℤ`. -/
def IsDiracQuantized {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (σ : TauCeti.SmoothTwoForm I M) : Prop :=
  ∀ {ES HS S : Type} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
    [TopologicalSpace HS] {JS : ModelWithCorners ℝ ES HS} [TopologicalSpace S]
    [ChartedSpace HS S] [IsManifold JS ∞ S] [CompactSpace S] [BoundarylessManifold JS S]
    [T2Space S] (o : TauCeti.Manifold.Orientation JS S (Fin 2)) (ι : S → M)
    (hι : ContMDiff JS I ∞ ι),
    ∃ k : ℤ, TauCeti.integralTopForm o (TauCeti.SmoothForm.mpullback ι hι σ).1 =
      (k : ℝ) * (2 * Real.pi)

/-- Defining equivalence for `IsDiracQuantized`. -/
theorem isDiracQuantized_def {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (σ : TauCeti.SmoothTwoForm I M) :
    IsDiracQuantized σ ↔
      ∀ {ES HS S : Type} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
        [TopologicalSpace HS] {JS : ModelWithCorners ℝ ES HS} [TopologicalSpace S]
        [ChartedSpace HS S] [IsManifold JS ∞ S] [CompactSpace S] [BoundarylessManifold JS S]
        [T2Space S] (o : TauCeti.Manifold.Orientation JS S (Fin 2)) (ι : S → M)
        (hι : ContMDiff JS I ∞ ι),
        ∃ k : ℤ, TauCeti.integralTopForm o (TauCeti.SmoothForm.mpullback ι hι σ).1 =
          (k : ℝ) * (2 * Real.pi) := (Iff.rfl)

/-- The zero smooth two-form is Dirac quantized. -/
theorem isDiracQuantized_zero {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] :
    IsDiracQuantized (0 : TauCeti.SmoothTwoForm I M) := by
  rw [isDiracQuantized_def]; intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ o ι hι; exact ⟨0, by simp⟩

/-- Exact smooth two-forms satisfy the Dirac quantization condition (with integer `0`) by Stokes'
theorem on boundaryless compact surfaces. -/
theorem isDiracQuantized_mextDerivₗ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (θ : TauCeti.SmoothForm I M ℝ 1) :
    IsDiracQuantized (TauCeti.mextDerivₗ I 1 θ) := by
  rw [isDiracQuantized_def]; intro ES _ _ _ _ _ _ _ _ _ _ _ _ _ o ι hι; refine ⟨0, ?_⟩
  rw [← TauCeti.SmoothForm.mextDerivₗ_mpullback ι hι 1 θ, TauCeti.mextDerivₗ_apply]
  have hθ : TauCeti.IsSmoothForm _ 1 (TauCeti.SmoothForm.mpullback ι hι θ).1 :=
    (TauCeti.SmoothForm.isSmoothForm _).of_le (by simp)
  simpa using TauCeti.integralTopForm_mextDeriv_eq_zero o hθ (isClosed_tsupport _).isCompact

/-- Negation preserves the Dirac quantization condition. -/
theorem IsDiracQuantized.neg {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {σ : TauCeti.SmoothTwoForm I M} (hσ : IsDiracQuantized σ) :
    IsDiracQuantized (-σ) := by
  rw [isDiracQuantized_def]; intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ o ι hι
  obtain ⟨k, hk⟩ := hσ o ι hι; refine ⟨-k, ?_⟩
  rw [map_neg, NegMemClass.coe_neg, ← neg_one_smul ℝ (TauCeti.SmoothForm.mpullback ι hι σ).1,
    TauCeti.integralTopForm_smul, hk]
  push_cast; ring

/-- The canonical symplectic form on any cotangent bundle satisfies the Dirac quantization
condition. -/
theorem isDiracQuantized_cotangentSymplecticForm {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] :
    IsDiracQuantized (TauCeti.CotangentBundle.symplecticForm I M) := by
  rw [TauCeti.CotangentBundle.symplecticForm_eq_neg_mextDerivₗ]
  exact IsDiracQuantized.neg
    (isDiracQuantized_mextDerivₗ (TauCeti.CotangentBundle.liouvilleForm I M))

/-- A two-form is Dirac quantized iff its negative is. -/
@[simp]
theorem isDiracQuantized_neg_iff {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {σ : TauCeti.SmoothTwoForm I M} :
    IsDiracQuantized (-σ) ↔ IsDiracQuantized σ :=
  ⟨fun h ↦ neg_neg σ ▸ h.neg, IsDiracQuantized.neg⟩

/-- Addition preserves the Dirac quantization condition. -/
theorem IsDiracQuantized.add {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {σ τ : TauCeti.SmoothTwoForm I M} (hσ : IsDiracQuantized σ)
    (hτ : IsDiracQuantized τ) :
    IsDiracQuantized (σ + τ) := by
  rw [isDiracQuantized_def]; intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ o ι hι
  obtain ⟨k₁, hk₁⟩ := hσ o ι hι; obtain ⟨k₂, hk₂⟩ := hτ o ι hι; refine ⟨k₁ + k₂, ?_⟩
  rw [map_add, Submodule.coe_add, TauCeti.integralTopForm_add_of_compactSpace o
    ((TauCeti.SmoothForm.isSmoothForm _).of_le (by simp))
    ((TauCeti.SmoothForm.isSmoothForm _).of_le (by simp)), hk₁, hk₂]
  push_cast; ring

/-- Subtraction preserves the Dirac quantization condition. -/
theorem IsDiracQuantized.sub {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {σ τ : TauCeti.SmoothTwoForm I M} (hσ : IsDiracQuantized σ)
    (hτ : IsDiracQuantized τ) :
    IsDiracQuantized (σ - τ) :=
  sub_eq_add_neg σ τ ▸ hσ.add hτ.neg

/-- Smooth pullback preserves the Dirac quantization condition. -/
theorem IsDiracQuantized.mpullback {E H M E' H' M' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' ∞ M'] {σ : TauCeti.SmoothTwoForm I' M'}
    (hσ : IsDiracQuantized σ) (f : M → M') (hf : ContMDiff I I' ∞ f) :
    IsDiracQuantized (TauCeti.SmoothForm.mpullback f hf σ) := by
  rw [isDiracQuantized_def]; intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ o ι hι
  rw [TauCeti.SmoothForm.mpullback_mpullback]; exact hσ o (f ∘ ι) (hf.comp hι)

/-- **Twisted-product preservation (`arXiv:2301.04143`, Sec. 4)**:
if `ω₁` and `ω₂` satisfy Dirac quantization, then the twisted product form `ω₁.twistedProd ω₂`
(i.e. `pr₁^* ω₁ - pr₂^* ω₂`) satisfies Dirac quantization. -/
theorem IsDiracQuantized.twistedProd {E₁ H₁ M₁ E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁]
    [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂]
    [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] {ω₁ : TauCeti.SmoothTwoForm I₁ M₁}
    {ω₂ : TauCeti.SmoothTwoForm I₂ M₂} (h₁ : IsDiracQuantized ω₁) (h₂ : IsDiracQuantized ω₂) :
    IsDiracQuantized (ω₁.twistedProd ω₂) := by
  rw [TauCeti.SmoothTwoForm.twistedProd_def]
  exact IsDiracQuantized.sub (h₁.mpullback Prod.fst contMDiff_fst)
    (h₂.mpullback Prod.snd contMDiff_snd)

/-- The negated twisted product `-(ω₁.twistedProd ω₂)` satisfies Dirac quantization whenever
`ω₁` and `ω₂` do. -/
theorem IsDiracQuantized.neg_twistedProd {E₁ H₁ M₁ E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁]
    [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂]
    [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] {ω₁ : TauCeti.SmoothTwoForm I₁ M₁}
    {ω₂ : TauCeti.SmoothTwoForm I₂ M₂} (h₁ : IsDiracQuantized ω₁) (h₂ : IsDiracQuantized ω₂) :
    IsDiracQuantized (-(ω₁.twistedProd ω₂)) :=
  IsDiracQuantized.neg (h₁.twistedProd h₂)

/-- `pr₂^* ω₂ - pr₁^* ω₁` satisfies Dirac quantization whenever `ω₁` and `ω₂` do. -/
theorem IsDiracQuantized.mpullback_snd_sub_mpullback_fst {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [IsManifold I₁ ∞ M₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [IsManifold I₂ ∞ M₂] {ω₁ : TauCeti.SmoothTwoForm I₁ M₁}
    {ω₂ : TauCeti.SmoothTwoForm I₂ M₂} (h₁ : IsDiracQuantized ω₁) (h₂ : IsDiracQuantized ω₂) :
    IsDiracQuantized
      (TauCeti.SmoothForm.mpullback Prod.snd contMDiff_snd ω₂ -
        TauCeti.SmoothForm.mpullback Prod.fst contMDiff_fst ω₁) :=
  IsDiracQuantized.sub (h₂.mpullback Prod.snd contMDiff_snd)
    (h₁.mpullback Prod.fst contMDiff_fst)

end DiracQuantization

end Papers.arxiv_2301_04143
