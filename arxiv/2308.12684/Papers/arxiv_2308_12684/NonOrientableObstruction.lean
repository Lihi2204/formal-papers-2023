module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Raffaelli, "Total torsion of
   three-dimensional lines of curvature", arXiv:2308.12684, https://arxiv.org/abs/2308.12684,
   DOI: https://doi.org/10.1007/s10711-023-00833-8. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12684.NonOrientableCounterexample
public import TauCeti.Geometry.Manifold.Orientation.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Basis
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates
import TauCeti.Topology.VectorBundle.Orientation.Basic
import TauCeti.Topology.VectorBundle.Pullback

/-!
# Obstructions and One-Sided Realization Along the Non-Orientable 4-Manifold Helix

This module completes the analysis of the closed helix `helix4` constructed in
`Papers.arxiv_2308_12684.NonOrientableCounterexample` inside the flat non-orientable $4$-manifold
`NonOrientableFlatFourManifold` ($M_4$).

Specifically, `helix4` is a closed $2$-periodic three-dimensional curve in $M_4$ with constant
curvature $\sqrt{3}\pi$, constant torsion $\tau \equiv \pi$, $2$-periodic torsion witness
`helix4TorsionWitness`, and total torsion $\int_0^2 \tau(t)\,dt = 2\pi$, whose parallel fourth
frame vector `helix4FourthAxis` reverses sign after one period. We prove:

1. **Obstruction for Theorem 1.3 and rotated-normal realizations**: no
   orientable smooth $3$-manifold $S$ admits a smooth hypersurface immersion $\sigma : S \to M_4$
   realizing `helix4` as a closed ($2$-periodic lift) well-positioned line of curvature.
2. **General periodic-normal and two-sided obstructions**: no orientable smooth $3$-manifold $S$
   admits an immersed hypersurface along `helix4` with $2$-periodic lift and $2$-periodic unit
   normal along `helix4`; in particular, no two-sided `OrientedHypersurface` $\sigma : S \to M_4$
   with orientable $S$ admits a closed $2$-periodic lift of `helix4`.
3. **Positive one-sided realization for Theorem 1.8**: choosing the
   anti-periodic parallel normal `helix4FourthAxis` (which has vanishing shape operator along
   `helix4`) produces an orientable mapping-torus hypersurface realizing `helix4` as a closed
   line of curvature.

## Main declarations

* `not_exists_orientable_hypersurface_wellPositioned_lineOfCurvature_helix4`: no orientable
  immersed hypersurface contains `helix4` as a closed well-positioned line of curvature.
* `not_exists_orientedHypersurface_wellPositioned_lineOfCurvature_helix4`: specialization to
  `OrientedHypersurface`.
* `helix4_counterexample_summary`: joint summary combining all geometric hypotheses of `helix4`
  with non-orientability of $M_4$ and the well-positioned orientable-hypersurface obstruction.
* `exists_orientable_hypersurface_lineOfCurvature_helix4`: explicit one-sided orientable
  mapping-torus hypersurface realizing `helix4` as a closed line of curvature with normal
  `helix4FourthAxis` and vanishing shape operator along `helix4`.
* `not_exists_immersedHypersurface_periodic_normal_helix4`: no orientable immersed hypersurface
  admits a $2$-periodic lift of `helix4` together with a $2$-periodic unit normal along `helix4`.
* `not_exists_orientedHypersurface_closed_helix4`: no two-sided `OrientedHypersurface` with
  orientable domain admits a $2$-periodic lift of `helix4`.

## Source correspondence

* `\label{mainCOR}` (`arXiv:2308.12684`, Theorem 1.3): sharp counterexample showing that the
  closed-curve converse for well-positioned lines of curvature requires ambient orientability
  when $\dim M \ge 4$ (`not_exists_orientable_hypersurface_wellPositioned_lineOfCurvature_helix4`,
  `helix4_counterexample_summary`).
* `\label{mainTHM}` (`arXiv:2308.12684`, Theorem 1.8): rotated-normal and two-sided /
  periodic-normal realizations along `helix4` are obstructed on orientable hypersurfaces
  (`not_exists_immersedHypersurface_periodic_normal_helix4`,
  `not_exists_orientedHypersurface_closed_helix4`), whereas the one-sided orientable realization
  with anti-periodic unit normal `helix4FourthAxis` exists
  (`exists_orientable_hypersurface_lineOfCurvature_helix4`), all under standard Lean axioms only.
-/

public section

open Bundle CovariantDerivative Filter Function Module Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

namespace Papers.arxiv_2308_12684

/-! ### Part 1: Auxiliary lemmas on `tangentSpaceCast`, orientations, and determinant continuity -/

section Helpers

private lemma tangentSpaceCast_self_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (x : M) (v : TangentSpace I x) :
    tangentSpaceCast I x x v = v :=
  eq_of_heq (TauCeti.heq_tangentSpaceCast rfl v)

private lemma tangentSpaceCast_trans_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {x y z : M} (hxy : x = y) (hyz : y = z) (v : TangentSpace I x) :
    tangentSpaceCast I y z (tangentSpaceCast I x y v) = tangentSpaceCast I x z v := by
  subst hxy
  subst hyz
  rw [tangentSpaceCast_self_eq, tangentSpaceCast_self_eq]

private lemma tangentSpaceCast_congr_arg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {γ : ℝ → M} (X : ∀ t : ℝ, TangentSpace I (γ t)) {a b c : ℝ} (hab : a = b) :
    tangentSpaceCast I (γ a) (γ c) (X a) = tangentSpaceCast I (γ b) (γ c) (X b) := by
  subst hab
  rfl

private lemma mfderiv_tangentSpaceCast_eq
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (f : S → M) {x y : S} (hxy : x = y) (u : TangentSpace IS x) :
    tangentSpaceCast I (f x) (f y) (mfderiv IS I f x u) =
      mfderiv IS I f y (tangentSpaceCast IS x y u) := by
  subst hxy
  rw [tangentSpaceCast_self_eq, tangentSpaceCast_self_eq]

private lemma trivialization_tangentSpaceCast_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (e : Trivialization E (Bundle.TotalSpace.proj : TangentBundle I M → M)) [e.IsLinear ℝ]
    {x y : M} (hxy : x = y) (v : TangentSpace I x) :
    e.continuousLinearMapAt ℝ y (tangentSpaceCast I x y v) =
      e.continuousLinearMapAt ℝ x v := by
  subst hxy
  rw [tangentSpaceCast_self_eq]

private lemma map_tangentSpaceCast_orientationAt
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS 1 S]
    {ι : Type*} [Fintype ι] {x y : S} (hxy : x = y)
    (o : TauCeti.Manifold.Orientation IS S ι) :
    _root_.Orientation.map ι (tangentSpaceCast IS x y).toLinearEquiv (o.orientationAt x) =
      o.orientationAt y := by
  subst hxy
  have hid : (tangentSpaceCast IS x x).toLinearEquiv = LinearEquiv.refl ℝ (TangentSpace IS x) := by
    ext v
    exact tangentSpaceCast_self_eq x v
  rw [hid, _root_.Orientation.map_refl]
  rfl

private lemma continuousAt_matrix_det {α : Type*} [TopologicalSpace α] {a : α}
    {n : Type*} [Fintype n] [DecidableEq n] {M : α → Matrix n n ℝ}
    (hM : ∀ i j, ContinuousAt (fun t ↦ M t i j) a) :
    ContinuousAt (fun t ↦ (M t).det) a := by
  have hfun : (fun t ↦ (M t).det) =
      fun t ↦ ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℝ) * ∏ i : n, M t (σ i) i := by
    funext t
    rw [Matrix.det_apply]
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  have hsum : ∀ (s : Finset (Equiv.Perm n)) (f : Equiv.Perm n → α → ℝ),
      (∀ σ ∈ s, ContinuousAt (f σ) a) → ContinuousAt (fun t ↦ ∑ σ ∈ s, f σ t) a := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro _ _; simpa using continuousAt_const
    | cons x s hx ih =>
      intro f hf
      have h1 := hf x (Finset.mem_cons_self x s)
      have h2 := ih f fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
      simpa only [Finset.sum_cons] using h1.fun_add h2
  have hprod : ∀ (s : Finset n) (f : n → α → ℝ),
      (∀ i ∈ s, ContinuousAt (f i) a) → ContinuousAt (fun t ↦ ∏ i ∈ s, f i t) a := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro _ _; simpa using continuousAt_const
    | cons x s hx ih =>
      intro f hf
      have h1 := hf x (Finset.mem_cons_self x s)
      have h2 := ih f fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
      simpa only [Finset.prod_cons] using h1.fun_mul h2
  exact hsum Finset.univ (fun σ t ↦ (Equiv.Perm.sign σ : ℝ) * ∏ i : n, M t (σ i) i)
    fun σ _ ↦ continuousAt_const.fun_mul
      (hprod Finset.univ (fun i t ↦ M t (σ i) i) fun i _ ↦ hM (σ i) i)

private lemma basis_toMatrix_comp_linearMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (β : Module.Basis ι ℝ V) (B : V →ₗ[ℝ] V) (u : ι → V) :
    β.toMatrix (fun j ↦ B (u j)) = LinearMap.toMatrix β β B * β.toMatrix u := by
  ext i j
  rw [Module.Basis.toMatrix_apply, Matrix.mul_apply]
  have hrepr : β.repr (B (u j)) i =
      ∑ k : ι, LinearMap.toMatrix β β B i k * β.repr (u j) k := by
    have hu : u j = ∑ k : ι, β.repr (u j) k • β k := (β.sum_repr (u j)).symm
    change Finsupp.lapply (R := ℝ) i (β.repr (B (u j))) = _
    conv_lhs => rw [hu]
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_smul, map_smul, smul_eq_mul]
    change β.repr (u j) k * β.repr (B (β k)) i = _
    rw [LinearMap.toMatrix_apply, mul_comm]
  simpa only [Module.Basis.toMatrix_apply] using hrepr

private lemma geodesicTorsionVec_eq_zero_of_eq
    {γ₁ γ₂ : ℝ → NonOrientableFlatFourManifold} (hγ : γ₁ = γ₂)
    {N₁ : ∀ t, TangentSpace I4 (γ₁ t)} {N₂ : ∀ t, TangentSpace I4 (γ₂ t)}
    (hN : ∀ t, N₂ t = tangentSpaceCast I4 (γ₁ t) (γ₂ t) (N₁ t))
    (h0 : ∀ t, geodesicTorsionVec I4 γ₁ N₁ t = 0) (t : ℝ) :
    geodesicTorsionVec I4 γ₂ N₂ t = 0 := by
  subst hγ
  have hNeq : N₂ = N₁ := funext fun s ↦ by rw [hN s, tangentSpaceCast_self_eq]
  rw [hNeq]
  exact h0 t

private abbrev curveInContinuousMap
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {γ : ℝ → M}
    (σ : ImmersedHypersurfaceAlong IS S I M γ) : C(ℝ, S) :=
  ⟨σ.curveIn, σ.contMDiff_curveIn.continuous⟩

/-- A smooth moving basis of `TangentSpace IS (σ.curveIn t)` pulled back from a smooth frame along
`γ` via `mfderiv σ` induces a `VectorBundleOrientation` on `σ.curveIn *ᵖ TangentSpace IS`. -/
private lemma exists_pullbackFrameOrientation
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {γ : ℝ → M}
    (σ : ImmersedHypersurfaceAlong IS S I M γ)
    (hdimS : Module.finrank ℝ FS = 3)
    (v : Fin 3 → ∀ t : ℝ, TangentSpace I (γ t))
    (hv_smooth : ∀ i : Fin 3, IsSmoothSectionAlong I γ (v i))
    (b : ∀ t : ℝ, Module.Basis (Fin 3) ℝ (TangentSpace IS (σ.curveIn t)))
    (hb_push : ∀ (t : ℝ) (i : Fin 3),
      tangentSpaceCast I (σ.toFun (σ.curveIn t)) (γ t)
        (mfderiv IS I σ.toFun (σ.curveIn t) (b t i)) = v i t) :
    ∃ o : VectorBundleOrientation FS
      ((⇑(curveInContinuousMap σ)) *ᵖ (TangentSpace IS : S → Type _)) (Fin 3),
      ∀ t : ℝ, o t = (b t).orientation := by
  let γ_S : C(ℝ, S) := curveInContinuousMap σ
  have hcardFS : Fintype.card (Fin 3) = Module.finrank ℝ FS := by
    rw [hdimS, Fintype.card_fin]
  let ePull : ℝ → Trivialization FS (Bundle.TotalSpace.proj :
      Bundle.TotalSpace FS ((⇑γ_S) *ᵖ (TangentSpace IS : S → Type _)) → ℝ) :=
    fun t₀ ↦ (trivializationAt FS (TangentSpace IS) (σ.curveIn t₀)).pullback γ_S
  have hePull_mem : ∀ t₀ : ℝ, t₀ ∈ (ePull t₀).baseSet := fun t₀ ↦ by
    simp [ePull, γ_S]
  have hev : ∀ t₀ : ℝ, ∀ᶠ t in 𝓝 t₀, ∀ ht : t ∈ (ePull t₀).baseSet,
      (ePull t₀).mapOrientation (Fin 3) ht (b t).orientation =
        (ePull t₀).mapOrientation (Fin 3) (hePull_mem t₀) (b t₀).orientation := by
    intro t₀
    have : IsManifold IS ((0 : ℕ∞ω) + 1) S := .of_le (n := ∞) (by simp)
    have : IsManifold I ((0 : ℕ∞ω) + 1) M := .of_le (n := ∞) (by simp)
    let p₀ : S := σ.curveIn t₀
    let eS := trivializationAt FS (TangentSpace IS) p₀
    let eM := trivializationAt E (TangentSpace I) (σ.toFun p₀)
    have hp₀S : p₀ ∈ eS.baseSet := FiberBundle.mem_baseSet_trivializationAt' p₀
    have hp₀M : σ.toFun p₀ ∈ eM.baseSet := FiberBundle.mem_baseSet_trivializationAt' (σ.toFun p₀)
    have hcomp_t : ∀ t, σ.toFun (σ.curveIn t) = γ t := fun t ↦ congrFun σ.comp_curveIn t
    let A : ℝ → FS →L[ℝ] E :=
      fun t ↦ inTangentCoordinates IS I id σ.toFun (mfderiv IS I σ.toFun) p₀ (σ.curveIn t)
    have hA_cont : ContinuousAt A t₀ := by
      have hmf := (σ.contMDiff_toFun p₀).mfderiv_inTangentCoordinates (m := 0) (by simp)
        (mem_chart_source HS p₀) (mem_chart_source H (σ.toFun p₀))
      exact hmf.continuousAt.comp σ.contMDiff_curveIn.continuous.continuousAt
    have hA0_inj : Function.Injective (A t₀) := by
      intro x₁ x₂ hx
      have hA0 (x : FS) : A t₀ x =
          eM.continuousLinearMapAt ℝ (σ.toFun p₀)
            (mfderiv IS I σ.toFun p₀ (eS.symmL ℝ p₀ x)) := rfl
      rw [hA0 x₁, hA0 x₂] at hx
      have h1 : mfderiv IS I σ.toFun p₀ (eS.symmL ℝ p₀ x₁) =
          mfderiv IS I σ.toFun p₀ (eS.symmL ℝ p₀ x₂) := by
        have h' := congrArg (eM.symmL ℝ (σ.toFun p₀)) hx
        rwa [eM.symmL_continuousLinearMapAt hp₀M, eM.symmL_continuousLinearMapAt hp₀M] at h'
      have h2 := σ.injective_mfderiv p₀ h1
      have h3 := congrArg (eS.continuousLinearMapAt ℝ p₀) h2
      rwa [eS.continuousLinearMapAt_symmL hp₀S, eS.continuousLinearMapAt_symmL hp₀S] at h3
    obtain ⟨P₀_lin, hP₀_lin⟩ :=
      (A t₀).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hA0_inj)
    let P₀ : E →L[ℝ] FS := P₀_lin.toContinuousLinearMap
    let B : ℝ → FS →L[ℝ] FS := fun t ↦ P₀.comp (A t)
    have hB_cont : ContinuousAt B t₀ :=
      (ContinuousLinearMap.compL ℝ FS E FS P₀).continuous.continuousAt.comp hA_cont
    have hB0 : B t₀ = ContinuousLinearMap.id ℝ FS := by
      ext x
      exact LinearMap.congr_fun hP₀_lin x
    let β₀ : Module.Basis (Fin 3) ℝ FS := (b t₀).map (eS.linearEquivAt ℝ p₀ hp₀S)
    have hdetB_cont : ContinuousAt (fun t ↦ LinearMap.det (B t : FS →ₗ[ℝ] FS)) t₀ := by
      have hmat : ∀ i j, ContinuousAt (fun t ↦ LinearMap.toMatrix β₀ β₀ (B t : FS →ₗ[ℝ] FS) i j)
          t₀ := fun i j ↦ by
        have hrepr_cont : Continuous (fun v : FS ↦ β₀.repr v i) :=
          (β₀.coord i).toContinuousLinearMap.continuous
        have heval : ContinuousAt (fun t ↦ B t (β₀ j)) t₀ :=
          ((ContinuousLinearMap.apply ℝ FS (β₀ j)).continuous.continuousAt).comp hB_cont
        have hcomp_eq : (fun t ↦ LinearMap.toMatrix β₀ β₀ (B t : FS →ₗ[ℝ] FS) i j) =
            fun t ↦ β₀.repr (B t (β₀ j)) i :=
          funext fun t ↦ LinearMap.toMatrix_apply β₀ β₀ (B t : FS →ₗ[ℝ] FS) i j
        rw [hcomp_eq]
        exact hrepr_cont.continuousAt.comp heval
      have hdet_eq : (fun t ↦ LinearMap.det (B t : FS →ₗ[ℝ] FS)) =
          fun t ↦ (LinearMap.toMatrix β₀ β₀ (B t : FS →ₗ[ℝ] FS)).det :=
        funext fun t ↦ (LinearMap.det_toMatrix β₀ (B t : FS →ₗ[ℝ] FS)).symm
      rw [hdet_eq]
      exact continuousAt_matrix_det hmat
    have hdetB_pos : ∀ᶠ t in 𝓝 t₀, 0 < LinearMap.det (B t : FS →ₗ[ℝ] FS) := by
      have h0 : (0 : ℝ) < LinearMap.det (B t₀ : FS →ₗ[ℝ] FS) := by
        rw [hB0]
        simp
      exact hdetB_cont.eventually (Ioi_mem_nhds h0)
    let w : Fin 3 → ℝ → E := fun i t ↦ eM.continuousLinearMapAt ℝ (γ t) (v i t)
    have hw_cont : ∀ i : Fin 3, ContinuousAt (w i) t₀ := fun i ↦ by
      have hs := (isSmoothSectionAlong_def γ (v i)).mp (hv_smooth i) t₀
      have hpt : ∀ {q₁ q₂ : M} (_ : q₁ = q₂) (x : M) (u : TangentSpace I x),
          (trivializationAt E (TangentSpace I) q₁).continuousLinearMapAt ℝ x u =
            (trivializationAt E (TangentSpace I) q₂).continuousLinearMapAt ℝ x u := by
        rintro q _ rfl _ _; rfl
      have hpair := (Bundle.contMDiffAt_totalSpace_iff).mp hs
      have hbase_mem : ∀ᶠ t in 𝓝 t₀, γ t ∈ (trivializationAt E (TangentSpace I) (γ t₀)).baseSet :=
        hpair.1.continuousAt.preimage_mem_nhds
          ((trivializationAt E (TangentSpace I) (γ t₀)).open_baseSet.mem_nhds
            (FiberBundle.mem_baseSet_trivializationAt' (γ t₀)))
      refine hpair.2.continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [hbase_mem] with t ht
      change (trivializationAt E (TangentSpace I) (σ.toFun p₀)).continuousLinearMapAt ℝ (γ t)
          (v i t) = ((trivializationAt E (TangentSpace I) (γ t₀)) ⟨γ t, v i t⟩).2
      rw [hpt (hcomp_t t₀), Trivialization.continuousLinearMapAt_apply,
        Trivialization.coe_linearMapAt_of_mem _ ht]
    let c : ℝ → Fin 3 → FS := fun t i ↦ P₀ (w i t)
    have hdetC_cont : ContinuousAt (fun t ↦ (β₀.toMatrix (c t)).det) t₀ := by
      refine continuousAt_matrix_det fun i j ↦ ?_
      have hrepr_cont : Continuous (fun v : FS ↦ β₀.repr v i) :=
        (β₀.coord i).toContinuousLinearMap.continuous
      have hcj : ContinuousAt (fun t ↦ c t j) t₀ := P₀.continuous.continuousAt.comp (hw_cont j)
      have hcomp_eq : (fun t ↦ β₀.toMatrix (c t) i j) = fun t ↦ β₀.repr (c t j) i :=
        funext fun t ↦ Module.Basis.toMatrix_apply β₀ (c t) i j
      rw [hcomp_eq]
      exact hrepr_cont.continuousAt.comp hcj
    have hA_apply : ∀ {t : ℝ} (htS : σ.curveIn t ∈ eS.baseSet)
        (htM : σ.toFun (σ.curveIn t) ∈ eM.baseSet) (i : Fin 3),
        A t (eS.linearEquivAt ℝ (σ.curveIn t) htS (b t i)) = w i t := by
      intro t htS _ i
      have h1 : A t (eS.linearEquivAt ℝ (σ.curveIn t) htS (b t i)) =
          eM.continuousLinearMapAt ℝ (σ.toFun (σ.curveIn t))
            (mfderiv IS I σ.toFun (σ.curveIn t) (b t i)) := by
        change eM.continuousLinearMapAt ℝ (σ.toFun (σ.curveIn t))
            (mfderiv IS I σ.toFun (σ.curveIn t)
              (eS.symmL ℝ (σ.curveIn t) (eS.linearEquivAt ℝ (σ.curveIn t) htS (b t i)))) = _
        have heq : eS.linearEquivAt ℝ (σ.curveIn t) htS (b t i) =
            eS.continuousLinearMapAt ℝ (σ.curveIn t) (b t i) := by
          rw [Trivialization.continuousLinearMapAt_apply,
            Trivialization.coe_linearMapAt_of_mem _ htS, Trivialization.linearEquivAt_apply]
        rw [heq, eS.symmL_continuousLinearMapAt htS]
      rw [h1, ← trivialization_tangentSpaceCast_eq eM (hcomp_t t), hb_push t i]
    have hc0 : c t₀ = ⇑β₀ := by
      funext i
      have hAi := hA_apply hp₀S hp₀M i
      change P₀ (w i t₀) = eS.linearEquivAt ℝ p₀ hp₀S (b t₀ i)
      rw [← hAi]
      exact LinearMap.congr_fun hP₀_lin (eS.linearEquivAt ℝ p₀ hp₀S (b t₀ i))
    have hdetC_pos : ∀ᶠ t in 𝓝 t₀, 0 < (β₀.toMatrix (c t)).det := by
      have h0 : (0 : ℝ) < (β₀.toMatrix (c t₀)).det := by
        rw [hc0, Module.Basis.toMatrix_self, Matrix.det_one]
        norm_num
      exact hdetC_cont.eventually (Ioi_mem_nhds h0)
    have hnhdsS : ∀ᶠ t in 𝓝 t₀, σ.curveIn t ∈ eS.baseSet :=
      σ.contMDiff_curveIn.continuous.continuousAt.preimage_mem_nhds (eS.open_baseSet.mem_nhds hp₀S)
    have hnhdsM : ∀ᶠ t in 𝓝 t₀, σ.toFun (σ.curveIn t) ∈ eM.baseSet :=
      (σ.contMDiff_toFun.continuous.comp
        σ.contMDiff_curveIn.continuous).continuousAt.preimage_mem_nhds
        (eM.open_baseSet.mem_nhds hp₀M)
    filter_upwards [hdetB_pos, hdetC_pos, hnhdsS, hnhdsM] with t hdetB hdetC htS htM ht
    have hmap_t :
        (ePull t₀).mapOrientation (Fin 3) ht (b t).orientation =
          ((b t).map (eS.linearEquivAt ℝ (σ.curveIn t) htS)).orientation := by
      refine (Trivialization.mapOrientation_pullback eS γ_S ht (b t).orientation).trans ?_
      rw [Trivialization.mapOrientation_apply, ← Module.Basis.orientation_map]
      rfl
    have hmap_0 : (ePull t₀).mapOrientation (Fin 3) (hePull_mem t₀) (b t₀).orientation =
        β₀.orientation := by
      refine (Trivialization.mapOrientation_pullback eS γ_S (hePull_mem t₀)
        (b t₀).orientation).trans ?_
      rw [Trivialization.mapOrientation_apply, ← Module.Basis.orientation_map]
      rfl
    rw [hmap_t, hmap_0, eq_comm, Module.Basis.orientation_eq_iff_det_pos]
    let βt : Module.Basis (Fin 3) ℝ FS := (b t).map (eS.linearEquivAt ℝ (σ.curveIn t) htS)
    have hc_eq : c t = fun j ↦ (B t : FS →ₗ[ℝ] FS) (βt j) := by
      funext j
      change P₀ (w j t) = P₀ (A t (eS.linearEquivAt ℝ (σ.curveIn t) htS (b t j)))
      rw [hA_apply htS htM j]
    have hmul : (β₀.toMatrix (c t)).det =
        LinearMap.det (B t : FS →ₗ[ℝ] FS) * β₀.det βt := by
      rw [hc_eq, basis_toMatrix_comp_linearMap β₀ (B t : FS →ₗ[ℝ] FS) βt, Matrix.det_mul,
        LinearMap.det_toMatrix β₀]
      rfl
    exact pos_of_mul_pos_right (hmul ▸ hdetC) hdetB.le
  let oVec : ∀ t : ℝ, _root_.Orientation ℝ ((⇑γ_S *ᵖ (TangentSpace IS)) t) (Fin 3) :=
    fun t ↦ (b t).orientation
  exact ⟨VectorBundleOrientation.ofEventually hcardFS oVec ePull hePull_mem hev,
    fun t ↦ congrFun (VectorBundleOrientation.coe_ofEventually hcardFS oVec ePull
      hePull_mem hev) t⟩

/-- A smooth moving basis of `TangentSpace I (γ t)` along a smooth curve `γ : ℝ → M` induces a
`VectorBundleOrientation` on `γ *ᵖ TangentSpace I`. -/
private lemma exists_ambientFrameOrientation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : Fintype.card ι = Module.finrank ℝ E)
    (w : ∀ t : ℝ, Module.Basis ι ℝ (TangentSpace I (γ t)))
    (hw_smooth : ∀ i : ι, IsSmoothSectionAlong I γ (fun t ↦ w t i)) :
    ∃ o : VectorBundleOrientation E
      ((⇑(⟨γ, hγ.continuous⟩ : C(ℝ, M))) *ᵖ (TangentSpace I : M → Type _)) ι,
      ∀ t : ℝ, o t = (w t).orientation := by
  let γC : C(ℝ, M) := ⟨γ, hγ.continuous⟩
  let ePull : ℝ → Trivialization E (Bundle.TotalSpace.proj :
      Bundle.TotalSpace E ((⇑γC) *ᵖ (TangentSpace I : M → Type _)) → ℝ) :=
    fun t₀ ↦ (trivializationAt E (TangentSpace I) (γ t₀)).pullback γC
  have hePull_mem : ∀ t₀ : ℝ, t₀ ∈ (ePull t₀).baseSet := fun t₀ ↦ by
    simp [ePull, γC]
  have hev : ∀ t₀ : ℝ, ∀ᶠ t in 𝓝 t₀, ∀ ht : t ∈ (ePull t₀).baseSet,
      (ePull t₀).mapOrientation ι ht (w t).orientation =
        (ePull t₀).mapOrientation ι (hePull_mem t₀) (w t₀).orientation := by
    intro t₀
    have : IsManifold I ((0 : ℕ∞ω) + 1) M := .of_le (n := ∞) (by simp)
    let eM := trivializationAt E (TangentSpace I) (γ t₀)
    have hp₀M : γ t₀ ∈ eM.baseSet := FiberBundle.mem_baseSet_trivializationAt' (γ t₀)
    let β₀ : Module.Basis ι ℝ E := (w t₀).map (eM.linearEquivAt ℝ (γ t₀) hp₀M)
    let c : ℝ → ι → E := fun t i ↦ eM.continuousLinearMapAt ℝ (γ t) (w t i)
    have hc_cont : ∀ i : ι, ContinuousAt (fun t ↦ c t i) t₀ := fun i ↦ by
      have hs := (isSmoothSectionAlong_def γ (fun t ↦ w t i)).mp (hw_smooth i) t₀
      have hpair := (Bundle.contMDiffAt_totalSpace_iff).mp hs
      have hbase_mem : ∀ᶠ t in 𝓝 t₀, γ t ∈ eM.baseSet :=
        hpair.1.continuousAt.preimage_mem_nhds (eM.open_baseSet.mem_nhds hp₀M)
      refine hpair.2.continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [hbase_mem] with t ht
      change eM.continuousLinearMapAt ℝ (γ t) (w t i) = (eM ⟨γ t, w t i⟩).2
      rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ ht]
    have hdetC_cont : ContinuousAt (fun t ↦ (β₀.toMatrix (c t)).det) t₀ := by
      refine continuousAt_matrix_det fun i j ↦ ?_
      have hrepr_cont : Continuous (fun v : E ↦ β₀.repr v i) :=
        (β₀.coord i).toContinuousLinearMap.continuous
      have hcomp_eq : (fun t ↦ β₀.toMatrix (c t) i j) = fun t ↦ β₀.repr (c t j) i :=
        funext fun t ↦ Module.Basis.toMatrix_apply β₀ (c t) i j
      rw [hcomp_eq]
      exact hrepr_cont.continuousAt.comp (hc_cont j)
    have hc0 : c t₀ = ⇑β₀ := funext fun i ↦ by
      change eM.continuousLinearMapAt ℝ (γ t₀) (w t₀ i) =
        eM.linearEquivAt ℝ (γ t₀) hp₀M (w t₀ i)
      rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hp₀M,
        Trivialization.linearEquivAt_apply]
    have hdetC_pos : ∀ᶠ t in 𝓝 t₀, 0 < (β₀.toMatrix (c t)).det := by
      have h0 : (0 : ℝ) < (β₀.toMatrix (c t₀)).det := by
        rw [hc0, Module.Basis.toMatrix_self, Matrix.det_one]
        norm_num
      exact hdetC_cont.eventually (Ioi_mem_nhds h0)
    have hnhdsM : ∀ᶠ t in 𝓝 t₀, γ t ∈ eM.baseSet :=
      hγ.continuous.continuousAt.preimage_mem_nhds (eM.open_baseSet.mem_nhds hp₀M)
    filter_upwards [hdetC_pos, hnhdsM] with t hdetC htM ht
    have hmap_t :
        (ePull t₀).mapOrientation ι ht (w t).orientation =
          ((w t).map (eM.linearEquivAt ℝ (γ t) htM)).orientation := by
      refine (Trivialization.mapOrientation_pullback eM γC ht (w t).orientation).trans ?_
      rw [Trivialization.mapOrientation_apply, ← Module.Basis.orientation_map]
      rfl
    have hmap_0 :
        (ePull t₀).mapOrientation ι (hePull_mem t₀) (w t₀).orientation = β₀.orientation := by
      refine (Trivialization.mapOrientation_pullback eM γC (hePull_mem t₀)
        (w t₀).orientation).trans ?_
      rw [Trivialization.mapOrientation_apply, ← Module.Basis.orientation_map]
      rfl
    rw [hmap_t, hmap_0, eq_comm, Module.Basis.orientation_eq_iff_det_pos]
    let βt : Module.Basis ι ℝ E := (w t).map (eM.linearEquivAt ℝ (γ t) htM)
    have hc_eq : c t = ⇑βt := funext fun i ↦ by
      change eM.continuousLinearMapAt ℝ (γ t) (w t i) = eM.linearEquivAt ℝ (γ t) htM (w t i)
      rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ htM,
        Trivialization.linearEquivAt_apply]
    rwa [Module.Basis.det_apply, ← hc_eq]
  have : IsManifold I ((0 : ℕ∞ω) + 1) M := .of_le (n := ∞) (by simp)
  let oVec : ∀ t : ℝ, _root_.Orientation ℝ ((⇑γC *ᵖ (TangentSpace I)) t) ι :=
    fun t ↦ (w t).orientation
  exact ⟨VectorBundleOrientation.ofEventually hcard oVec ePull hePull_mem hev,
    fun t ↦ congrFun (VectorBundleOrientation.coe_ofEventually hcard oVec ePull
      hePull_mem hev) t⟩

private def tangentPushAlong
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    (σ : ImmersedHypersurfaceAlong IS S I4 NonOrientableFlatFourManifold helix4) (t : ℝ) :
    TangentSpace IS (σ.curveIn t) →ₗ[ℝ] TangentSpace I4 (helix4 t) :=
  (tangentSpaceCast I4 (σ.toFun (σ.curveIn t)) (helix4 t)).toLinearMap.comp
    (mfderiv IS I4 σ.toFun (σ.curveIn t)).toLinearMap

private lemma tangentPushAlong_injective
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    (σ : ImmersedHypersurfaceAlong IS S I4 NonOrientableFlatFourManifold helix4) (t : ℝ) :
    Function.Injective (tangentPushAlong σ t) :=
  (tangentSpaceCast I4 (σ.toFun (σ.curveIn t)) (helix4 t)).injective.comp
    (σ.injective_mfderiv (σ.curveIn t))

private lemma tangentPushAlong_range
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    (σ : ImmersedHypersurfaceAlong IS S I4 NonOrientableFlatFourManifold helix4) (t : ℝ) :
    LinearMap.range (tangentPushAlong σ t) =
      (Submodule.span ℝ {σ.unitNormalAlong t})ᗮ := by
  have hdimS : Module.finrank ℝ FS = 3 := by
    have h := σ.finrank_add_one
    rw [finrank_nonOrientableFlatFourModel] at h
    omega
  have hle : LinearMap.range (tangentPushAlong σ t) ≤
      (Submodule.span ℝ {σ.unitNormalAlong t})ᗮ := by
    rintro w ⟨u, rfl⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact σ.inner_unitNormalAlong_mfderiv t u
  have hTS : Module.finrank ℝ (TangentSpace IS (σ.curveIn t)) = 3 := by
    have e := (trivializationAt FS (TangentSpace IS) (σ.curveIn t)).linearEquivAt ℝ
      (σ.curveIn t) (FiberBundle.mem_baseSet_trivializationAt' _)
    rw [e.finrank_eq, hdimS]
  have hTM : Module.finrank ℝ (TangentSpace I4 (helix4 t)) = 4 := by
    have e := (trivializationAt (ℝ × F3) (TangentSpace I4) (helix4 t)).linearEquivAt ℝ
      (helix4 t) (FiberBundle.mem_baseSet_trivializationAt' _)
    rw [e.finrank_eq, finrank_nonOrientableFlatFourModel]
  have hfinM : FiniteDimensional ℝ (TangentSpace I4 (helix4 t)) :=
    ((trivializationAt (ℝ × F3) (TangentSpace I4) (helix4 t)).linearEquivAt ℝ
      (helix4 t) (FiberBundle.mem_baseSet_trivializationAt' _)).symm.finiteDimensional
  have hspan_dim : Module.finrank ℝ (Submodule.span ℝ {σ.unitNormalAlong t}) = 1 :=
    finrank_span_singleton fun h0 ↦ by
      have h1 := σ.norm_unitNormalAlong t
      rw [h0, norm_zero] at h1
      norm_num at h1
  have horth_dim : Module.finrank ℝ (Submodule.span ℝ {σ.unitNormalAlong t})ᗮ = 3 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ {σ.unitNormalAlong t})
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle
    (by rw [LinearMap.finrank_range_of_inj (tangentPushAlong_injective σ t), hTS, horth_dim])

private lemma tangentPushAlong_cast
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    (σ : ImmersedHypersurfaceAlong IS S I4 NonOrientableFlatFourManifold helix4)
    (hper : Function.Periodic σ.curveIn 2) (u : TangentSpace IS (σ.curveIn 2)) :
    tangentPushAlong σ 0 (tangentSpaceCast IS (σ.curveIn 2) (σ.curveIn 0) u) =
      tangentSpaceCast I4 (helix4 2) (helix4 0) (tangentPushAlong σ 2 u) := by
  have h02 : σ.curveIn 2 = σ.curveIn 0 := by simpa using hper 0
  have hcomp0 : σ.toFun (σ.curveIn 0) = helix4 0 := congrFun σ.comp_curveIn 0
  have hcomp2 : σ.toFun (σ.curveIn 2) = helix4 2 := congrFun σ.comp_curveIn 2
  have hhelix02 : helix4 2 = helix4 0 := by simpa using periodic_helix4 0
  have hσ02 : σ.toFun (σ.curveIn 2) = σ.toFun (σ.curveIn 0) := congrArg σ.toFun h02
  calc tangentPushAlong σ 0 (tangentSpaceCast IS (σ.curveIn 2) (σ.curveIn 0) u)
      = tangentSpaceCast I4 (σ.toFun (σ.curveIn 0)) (helix4 0)
          (mfderiv IS I4 σ.toFun (σ.curveIn 0)
            (tangentSpaceCast IS (σ.curveIn 2) (σ.curveIn 0) u)) := rfl
    _ = tangentSpaceCast I4 (σ.toFun (σ.curveIn 0)) (helix4 0)
          (tangentSpaceCast I4 (σ.toFun (σ.curveIn 2)) (σ.toFun (σ.curveIn 0))
            (mfderiv IS I4 σ.toFun (σ.curveIn 2) u)) := by
          rw [← mfderiv_tangentSpaceCast_eq σ.toFun h02 u]
    _ = tangentSpaceCast I4 (σ.toFun (σ.curveIn 2)) (helix4 0)
          (mfderiv IS I4 σ.toFun (σ.curveIn 2) u) :=
          tangentSpaceCast_trans_eq hσ02 hcomp0 _
    _ = tangentSpaceCast I4 (helix4 2) (helix4 0)
          (tangentSpaceCast I4 (σ.toFun (σ.curveIn 2)) (helix4 2)
            (mfderiv IS I4 σ.toFun (σ.curveIn 2) u)) :=
          (tangentSpaceCast_trans_eq hcomp2 hhelix02 _).symm
    _ = tangentSpaceCast I4 (helix4 2) (helix4 0) (tangentPushAlong σ 2 u) := rfl

private lemma exists_pullbackBasis_of_frame
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    [Orientable IS S]
    (σ : ImmersedHypersurfaceAlong IS S I4 NonOrientableFlatFourManifold helix4)
    (hper : Function.Periodic σ.curveIn 2)
    (v : Fin 3 → ∀ t : ℝ, TangentSpace I4 (helix4 t))
    (hv_smooth : ∀ i : Fin 3, IsSmoothSectionAlong I4 helix4 (v i))
    (hv_orth : ∀ t : ℝ, Orthonormal ℝ (fun i : Fin 3 ↦ v i t))
    (hv_perp : ∀ (t : ℝ) (i : Fin 3), ⟪σ.unitNormalAlong t, v i t⟫_ℝ = 0) :
    ∃ b : ∀ t : ℝ, Module.Basis (Fin 3) ℝ (TangentSpace IS (σ.curveIn t)),
      (∀ (t : ℝ) (i : Fin 3), tangentPushAlong σ t (b t i) = v i t) ∧
      ((b 2).map (tangentSpaceCast IS (σ.curveIn 2) (σ.curveIn 0)).toLinearEquiv).orientation =
        (b 0).orientation := by
  classical
  have hdimS : Module.finrank ℝ FS = 3 := by
    have h := σ.finrank_add_one
    rw [finrank_nonOrientableFlatFourModel] at h
    omega
  have hv_mem_range : ∀ (t : ℝ) (i : Fin 3),
      v i t ∈ LinearMap.range (tangentPushAlong σ t) := fun t i ↦ by
    rw [tangentPushAlong_range σ t, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hv_perp t i
  let bVec : ∀ t : ℝ, Fin 3 → TangentSpace IS (σ.curveIn t) :=
    fun t i ↦ (hv_mem_range t i).choose
  have hL_bVec : ∀ (t : ℝ) (i : Fin 3), tangentPushAlong σ t (bVec t i) = v i t :=
    fun t i ↦ (hv_mem_range t i).choose_spec
  have hbVec_li : ∀ t : ℝ, LinearIndependent ℝ (bVec t) := fun t ↦ by
    have hcomp : ⇑(tangentPushAlong σ t) ∘ bVec t = fun i ↦ v i t := funext (hL_bVec t)
    exact LinearIndependent.of_comp (tangentPushAlong σ t)
      (hcomp ▸ (hv_orth t).linearIndependent)
  have hcard_finrank : ∀ t : ℝ,
      Fintype.card (Fin 3) = Module.finrank ℝ (TangentSpace IS (σ.curveIn t)) := fun t ↦ by
    have e := (trivializationAt FS (TangentSpace IS) (σ.curveIn t)).linearEquivAt ℝ
      (σ.curveIn t) (FiberBundle.mem_baseSet_trivializationAt' _)
    rw [e.finrank_eq, hdimS, Fintype.card_fin]
  let b : ∀ t : ℝ, Module.Basis (Fin 3) ℝ (TangentSpace IS (σ.curveIn t)) :=
    fun t ↦ basisOfLinearIndependentOfCardEqFinrank (hbVec_li t) (hcard_finrank t)
  have hb_apply : ∀ (t : ℝ) (i : Fin 3), b t i = bVec t i := fun t i ↦ by simp [b]
  have hb_push : ∀ (t : ℝ) (i : Fin 3), tangentPushAlong σ t (b t i) = v i t := fun t i ↦ by
    rw [hb_apply t i]
    exact hL_bVec t i
  obtain ⟨oFrame, hoFrame_apply⟩ := exists_pullbackFrameOrientation σ hdimS v hv_smooth b
    (fun t i ↦ hb_push t i)
  let γ_S : C(ℝ, S) := curveInContinuousMap σ
  have hcardFS : Fintype.card (Fin 3) = Module.finrank ℝ FS := by rw [hdimS, Fintype.card_fin]
  obtain ⟨oS⟩ := ‹Orientable IS S›.nonempty_orientation
  let oS3 : TauCeti.Manifold.Orientation IS S (Fin 3) := oS.reindex (finCongr hdimS)
  let oS_pull : VectorBundleOrientation FS
      ((⇑γ_S) *ᵖ (TangentSpace IS : S → Type _)) (Fin 3) :=
    oS3.toVectorBundleOrientation.pullback γ_S
  have h02 : σ.curveIn 2 = σ.curveIn 0 := by simpa using hper 0
  let castS : TangentSpace IS (σ.curveIn 2) ≃ₗ[ℝ] TangentSpace IS (σ.curveIn 0) :=
    (tangentSpaceCast IS (σ.curveIn 2) (σ.curveIn 0)).toLinearEquiv
  have horient_eq : ((b 2).map castS).orientation = (b 0).orientation := by
    have hoS_pull_apply (t : ℝ) : oS_pull t = oS3.orientationAt (σ.curveIn t) := by
      change oS3.toVectorBundleOrientation.pullback γ_S t = oS3.orientationAt (σ.curveIn t)
      rw [VectorBundleOrientation.pullback_apply,
        TauCeti.Manifold.Orientation.toVectorBundleOrientation_apply]
      rfl
    rw [Module.Basis.orientation_map]
    rcases VectorBundleOrientation.eq_or_eq_neg hcardFS oFrame oS_pull with h | h
    · have h2 : (b 2).orientation = oS3.orientationAt (σ.curveIn 2) := by
        have h' := congr($h 2)
        rwa [hoFrame_apply 2, hoS_pull_apply 2] at h'
      have h0 : (b 0).orientation = oS3.orientationAt (σ.curveIn 0) := by
        have h' := congr($h 0)
        rwa [hoFrame_apply 0, hoS_pull_apply 0] at h'
      rw [h2, h0]
      exact map_tangentSpaceCast_orientationAt h02 oS3
    · have h2 : (b 2).orientation = -oS3.orientationAt (σ.curveIn 2) := by
        have h' := congr($h 2)
        rwa [hoFrame_apply 2, VectorBundleOrientation.neg_apply, hoS_pull_apply 2] at h'
      have h0 : (b 0).orientation = -oS3.orientationAt (σ.curveIn 0) := by
        have h' := congr($h 0)
        rwa [hoFrame_apply 0, VectorBundleOrientation.neg_apply, hoS_pull_apply 0] at h'
      rw [h2, h0, _root_.Orientation.map_neg, map_tangentSpaceCast_orientationAt h02 oS3]
  exact ⟨b, hb_push, horient_eq⟩

private def toImmersedHypersurfaceAlongHelix4
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    (σ : OrientedHypersurface IS S I4 NonOrientableFlatFourManifold)
    {γ_S : ℝ → S} (hγ_S : ContMDiff 𝓘(ℝ, ℝ) IS ∞ γ_S)
    (hcomp : σ.toFun ∘ γ_S = helix4) :
    ImmersedHypersurfaceAlong IS S I4 NonOrientableFlatFourManifold helix4 where
  toFun := σ.toFun
  contMDiff_toFun := σ.contMDiff_toFun
  injective_mfderiv := σ.injective_mfderiv
  finrank_add_one := σ.finrank_add_one
  curveIn := γ_S
  contMDiff_curveIn := hγ_S
  comp_curveIn := hcomp
  unitNormalAlong t :=
    tangentSpaceCast I4 (σ.toFun (γ_S t)) (helix4 t) (σ.unitNormal (γ_S t))
  smooth_unitNormalAlong := by
    rw [isSmoothSectionAlong_def]
    have hEq : (fun t ↦ TotalSpace.mk' (ℝ × F3) (helix4 t)
        (tangentSpaceCast I4 (σ.toFun (γ_S t)) (helix4 t) (σ.unitNormal (γ_S t)))) =
        fun t ↦ TotalSpace.mk' (ℝ × F3) (σ.toFun (γ_S t)) (σ.unitNormal (γ_S t)) :=
      funext fun t ↦ TotalSpace.ext (congrFun hcomp.symm t)
        (TauCeti.heq_tangentSpaceCast (congrFun hcomp t) _)
    rw [hEq]
    exact σ.contMDiff_unitNormal.comp hγ_S
  norm_unitNormalAlong t := by
    have h : ∀ {p q : NonOrientableFlatFourManifold} (_ : p = q)
        (u : TangentSpace I4 p), ‖tangentSpaceCast I4 p q u‖ = ‖u‖ := by
      rintro p _ rfl u; rw [tangentSpaceCast_self_eq]
    have hct : σ.toFun (γ_S t) = helix4 t := congrFun hcomp t
    exact (h hct _).trans (σ.norm_unitNormal (γ_S t))
  inner_unitNormalAlong_mfderiv t v := by
    have h : ∀ {p q : NonOrientableFlatFourManifold} (_ : p = q)
        (u w : TangentSpace I4 p),
        ⟪tangentSpaceCast I4 p q u, tangentSpaceCast I4 p q w⟫_ℝ = ⟪u, w⟫_ℝ := by
      rintro p _ rfl u w; rw [tangentSpaceCast_self_eq, tangentSpaceCast_self_eq]
    have hct : σ.toFun (γ_S t) = helix4 t := congrFun hcomp t
    exact (h hct _ _).trans (σ.inner_unitNormal_mfderiv (γ_S t) v)

end Helpers

/-! ### Part 2: Angle differential equation and moving frame along `helix4` -/

section HelixFrame

/-- The orthonormal $2$-frame $(W, A_4)$ of the horizontal distribution $\mathcal{H}(P)$ along
`helix4`, indexed by `Fin (Module.finrank ℝ (ℝ × F3) - 2)`. -/
private def helix4HorFrame :
    Fin (Module.finrank ℝ (ℝ × F3) - 2) → ∀ t : ℝ, TangentSpace I4 (helix4 t) :=
  fun j t ↦ if j.val = 0 then helix4TorsionWitness t else helix4FourthAxis t

private lemma helix4HorFrame_properties :
    (∀ j, IsSmoothSectionAlong I4 helix4 (helix4HorFrame j)) ∧
    (∀ t, Orthonormal ℝ (fun j ↦ helix4HorFrame j t)) ∧
    (∀ t j,
      helix4HorFrame j t ∈ horDistribution I4 helix4 (frenetPrincipalNormal I4 helix4) t) := by
  obtain ⟨hWs, hW1, hWH, _⟩ :=
    (isTorsionDefiningWith_def helix4 _ helix4TorsionWitness).mp
      isFrenetCurveWith_helix4.isTorsionDefiningWith
  have hdim : Module.finrank ℝ (ℝ × F3) - 2 = 2 := by
    rw [finrank_nonOrientableFlatFourModel]
  refine ⟨fun j ↦ ?_, fun t ↦ ?_, fun t j ↦ ?_⟩
  · by_cases hj : j.val = 0
    · have heq : helix4HorFrame j = helix4TorsionWitness :=
        funext fun t ↦ by simp [helix4HorFrame, hj]
      rw [heq]
      exact hWs
    · have heq : helix4HorFrame j = helix4FourthAxis :=
        funext fun t ↦ by simp [helix4HorFrame, hj]
      rw [heq]
      exact isSmoothSectionAlong_helix4FourthAxis
  · rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · have hij : i = j := Fin.ext (hi.trans hj.symm)
      simp only [helix4HorFrame, hj, ↓reduceIte, hij, real_inner_self_eq_norm_sq, hW1 t, one_pow]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [helix4HorFrame, hi, hj, ↓reduceIte, hij,
        inner_helix4TorsionWitness_helix4FourthAxis t]
    · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp only [helix4HorFrame, hi, hj, ↓reduceIte, hij]
      rw [real_inner_comm]
      exact inner_helix4TorsionWitness_helix4FourthAxis t
    · have hi1 : i.val = 1 := by omega
      have hj1 : j.val = 1 := by omega
      have hij : i = j := Fin.ext (hi1.trans hj1.symm)
      simp only [helix4HorFrame, hj, ↓reduceIte, hij, real_inner_self_eq_norm_sq,
        norm_helix4FourthAxis t, one_pow]
  · by_cases hj : j.val = 0
    · simpa only [helix4HorFrame, hj, ↓reduceIte] using hWH t
    · simp only [helix4HorFrame, hj, ↓reduceIte]
      exact (mem_horDistribution_iff).mpr
        ⟨inner_curveVelocity_helix4FourthAxis t, inner_frenetPrincipalNormal_helix4FourthAxis t⟩

/-- For any well-positioned line-of-curvature hypersurface along `helix4`, the smooth rotation
angle $\varphi$ expressing $N_S = -\sin\varphi\,W + \cos\varphi\,P$ satisfies
$\varphi'(t) = -\pi$, hence $\varphi(2) = \varphi(0) - 2\pi$. -/
private lemma exists_angle_helix4_lineOfCurvature
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    (σ : ImmersedHypersurfaceAlong IS S I4 NonOrientableFlatFourManifold helix4)
    (hwp : IsWellPositioned I4 helix4 σ.unitNormalAlong helix4TorsionWitness)
    (hloc : IsLineOfCurvature σ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
      (∀ t : ℝ, σ.unitNormalAlong t =
        rotatedNormal I4 (frenetPrincipalNormal I4 helix4) helix4TorsionWitness φ t) ∧
      φ 2 = φ 0 - 2 * Real.pi := by
  obtain ⟨φ, hφ, hN_eq⟩ :=
    (isWellPositioned_iff_exists_rotatedNormal isFrenetCurveWith_helix4
      σ.isUnitNormalAlong).mp hwp
  have hTg0 : ∀ t : ℝ, geodesicTorsionVec I4 helix4 σ.unitNormalAlong t = 0 :=
    (isLineOfCurvature_iff_geodesicTorsionVec_eq_zero isUnitSpeedCurve_helix4 σ).mp hloc
  obtain ⟨hHs, hHo, hHH⟩ := helix4HorFrame_properties
  have hP := hasNonvanishingCurvature_helix4.isUnitNormalAlong_frenetPrincipalNormal
  have hm : 3 ≤ Module.finrank ℝ (ℝ × F3) := by
    rw [finrank_nonOrientableFlatFourModel]
    norm_num
  have hH0_eq : helix4HorFrame ⟨0, by omega⟩ = helix4TorsionWitness := by
    funext t
    simp [helix4HorFrame]
  have hNfun : σ.unitNormalAlong =
      rotatedNormal I4 (frenetPrincipalNormal I4 helix4) (helix4HorFrame ⟨0, by omega⟩) φ := by
    funext t
    rw [hH0_eq]
    exact hN_eq t
  obtain ⟨_, hHφo, _⟩ := rotatedFrame_properties hP hHs hHo hHH hφ hm
  have hderiv : ∀ t : ℝ, deriv φ t = -Real.pi := fun t ↦ by
    have hrot := (frameRotation_curvatureVecs isUnitSpeedCurve_helix4 hP hHs hHo hHH hφ hm t).2.2
    rw [← hNfun, hTg0 t] at hrot
    let j₀ : Fin (Module.finrank ℝ (ℝ × F3) - 2) := ⟨0, by omega⟩
    let Hφ := rotatedFrame I4 helix4HorFrame (frenetPrincipalNormal I4 helix4) φ hm
    have hinner := congrArg (fun w ↦ ⟪w, Hφ j₀ t⟫_ℝ) hrot
    simp only [inner_zero_left, inner_add_left, real_inner_smul_left, sum_inner] at hinner
    have hself : ⟪Hφ j₀ t, Hφ j₀ t⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, (hHφo t).1 j₀, one_pow]
    have hsum0 : ∑ j ∈ Finset.univ.erase j₀,
        (⟪geodesicTorsionVec I4 helix4 (frenetPrincipalNormal I4 helix4) t,
            helix4HorFrame j t⟫_ℝ * Real.cos (φ t) -
          ⟪alongCurve (leviCivitaConnection I4 NonOrientableFlatFourManifold) helix4
            (helix4HorFrame j) t, helix4HorFrame j₀ t⟫_ℝ * Real.sin (φ t)) *
        ⟪Hφ j t, Hφ j₀ t⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [(hHφo t).2 (Finset.ne_of_mem_erase hj), mul_zero]
    rw [hself, mul_one, hsum0, add_zero] at hinner
    have hτ : ⟪geodesicTorsionVec I4 helix4 (frenetPrincipalNormal I4 helix4) t,
        helix4HorFrame j₀ t⟫_ℝ = Real.pi := by
      rw [hH0_eq]
      simpa only [frenetCurveTorsion_def, geodesicTorsion_def] using frenetCurveTorsion_helix4 t
    rw [hτ] at hinner
    linarith
  have h2 : φ 2 + Real.pi * 2 = φ 0 + Real.pi * 0 :=
    is_const_of_deriv_eq_zero (f := fun s : ℝ ↦ φ s + Real.pi * s)
      ((hφ.differentiable (by simp)).add (differentiable_id.const_mul Real.pi))
      (fun s ↦ by
        have hd1 : HasDerivAt φ (-Real.pi) s := by
          rw [← hderiv s]
          exact (hφ.differentiable (by simp) s).hasDerivAt
        have hd2 : HasDerivAt (fun r : ℝ ↦ Real.pi * r) Real.pi s := by
          simpa using (hasDerivAt_id s).const_mul Real.pi
        have hd : HasDerivAt (fun r : ℝ ↦ φ r + Real.pi * r) (-Real.pi + Real.pi) s :=
          hd1.add hd2
        rw [hd.deriv]
        ring) 2 0
  exact ⟨φ, hφ, hN_eq, by linarith⟩

end HelixFrame

/-! ### Part 3: Obstructions and one-sided realization along `helix4` -/

section Obstruction

/-- **Obstruction to a well-positioned orientable hypersurface along `helix4`**: no orientable
smooth manifold $S$ admits a smooth hypersurface immersion $\sigma : S \to M_4$ containing `helix4`
as a closed ($2$-periodic lift) well-positioned line of curvature.

This shows that the closed-curve converse of Theorem 1.3 and rotated-normal /
co-oriented realizations in Theorem 1.8 require ambient orientability when
$\dim M \ge 4$ (whereas a one-sided orientable realization still exists; see
`exists_orientable_hypersurface_lineOfCurvature_helix4`). -/
theorem not_exists_orientable_hypersurface_wellPositioned_lineOfCurvature_helix4
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    [Orientable IS S]
    (σ : ImmersedHypersurfaceAlong IS S I4 NonOrientableFlatFourManifold helix4)
    (hper : Function.Periodic σ.curveIn 2)
    (hwp : IsWellPositioned I4 helix4 σ.unitNormalAlong helix4TorsionWitness)
    (hloc : IsLineOfCurvature σ) :
    False := by
  classical
  -- Step 1: Extract the smooth rotation angle φ with φ 2 = φ 0 - 2π.
  obtain ⟨φ, hφ, hN_eq, hφ2⟩ := exists_angle_helix4_lineOfCurvature σ hwp hloc
  have hcos2 : Real.cos (φ 2) = Real.cos (φ 0) := by rw [hφ2, Real.cos_sub_two_pi]
  have hsin2 : Real.sin (φ 2) = Real.sin (φ 0) := by rw [hφ2, Real.sin_sub_two_pi]
  -- Step 2: Build the smooth orthonormal 3-frame v = (E, v₁, A₄) in N_S^⊥ along helix4.
  obtain ⟨hHs, hHo, hHH⟩ := helix4HorFrame_properties
  have hP := hasNonvanishingCurvature_helix4.isUnitNormalAlong_frenetPrincipalNormal
  have hm : 3 ≤ Module.finrank ℝ (ℝ × F3) := by rw [finrank_nonOrientableFlatFourModel]; norm_num
  have hdim4 : Module.finrank ℝ (ℝ × F3) - 2 = 2 := by rw [finrank_nonOrientableFlatFourModel]
  have hH0_eq : helix4HorFrame ⟨0, by omega⟩ = helix4TorsionWitness := by
    funext t; simp [helix4HorFrame]
  have hNfun : σ.unitNormalAlong =
      rotatedNormal I4 (frenetPrincipalNormal I4 helix4) (helix4HorFrame ⟨0, by omega⟩) φ := by
    funext t; rw [hH0_eq]; exact hN_eq t
  let j₀ : Fin (Module.finrank ℝ (ℝ × F3) - 2) := ⟨0, by omega⟩
  let j₁ : Fin (Module.finrank ℝ (ℝ × F3) - 2) := ⟨1, by omega⟩
  let Hφ := rotatedFrame I4 helix4HorFrame (frenetPrincipalNormal I4 helix4) φ hm
  obtain ⟨hHφs, hHφo, hHφH⟩ := rotatedFrame_properties hP hHs hHo hHH hφ hm
  have hHφ0 : ∀ t, Hφ j₀ t =
      rotatedAxis I4 helix4TorsionWitness (frenetPrincipalNormal I4 helix4) φ t := fun t ↦ by
    change rotatedFrame I4 helix4HorFrame (frenetPrincipalNormal I4 helix4) φ hm ⟨0, by omega⟩ t = _
    rw [rotatedFrame_zero, hH0_eq]
  have hHφ1 : ∀ t, Hφ j₁ t = helix4FourthAxis t := fun t ↦ by
    have hne : j₁ ≠ j₀ := fun h ↦ by have := congrArg Fin.val h; simp [j₀, j₁] at this
    change rotatedFrame I4 helix4HorFrame (frenetPrincipalNormal I4 helix4) φ hm j₁ t = _
    rw [rotatedFrame_of_ne helix4HorFrame (frenetPrincipalNormal I4 helix4) φ hm hne t]
    simp [helix4HorFrame, j₁]
  let v : Fin 3 → ∀ t : ℝ, TangentSpace I4 (helix4 t) :=
    ![curveVelocity I4 helix4, Hφ j₀, Hφ j₁]
  have hv_smooth : ∀ i : Fin 3, IsSmoothSectionAlong I4 helix4 (v i) := fun i ↦ by
    fin_cases i
    · exact isSmoothSectionAlong_curveVelocity isUnitSpeedCurve_helix4.contMDiff
    · exact hHφs j₀
    · exact hHφs j₁
  have hv_orth : ∀ t : ℝ, Orthonormal ℝ (fun i : Fin 3 ↦ v i t) := fun t ↦ by
    have h0_mem := (mem_horDistribution_iff).mp (hHφH t j₀)
    have h1_mem := (mem_horDistribution_iff).mp (hHφH t j₁)
    have hjne : j₀ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; simp [j₀, j₁] at this
    rw [orthonormal_iff_ite]
    intro i k
    fin_cases i <;> fin_cases k
    · change ⟪curveVelocity I4 helix4 t, curveVelocity I4 helix4 t⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, isUnitSpeedCurve_helix4.norm_curveVelocity t, one_pow]
    · change ⟪curveVelocity I4 helix4 t, Hφ j₀ t⟫_ℝ = 0; exact h0_mem.1
    · change ⟪curveVelocity I4 helix4 t, Hφ j₁ t⟫_ℝ = 0; exact h1_mem.1
    · change ⟪Hφ j₀ t, curveVelocity I4 helix4 t⟫_ℝ = 0; rw [real_inner_comm]; exact h0_mem.1
    · change ⟪Hφ j₀ t, Hφ j₀ t⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, (hHφo t).1 j₀, one_pow]
    · change ⟪Hφ j₀ t, Hφ j₁ t⟫_ℝ = 0; exact (hHφo t).2 hjne
    · change ⟪Hφ j₁ t, curveVelocity I4 helix4 t⟫_ℝ = 0; rw [real_inner_comm]; exact h1_mem.1
    · change ⟪Hφ j₁ t, Hφ j₀ t⟫_ℝ = 0; exact (hHφo t).2 hjne.symm
    · change ⟪Hφ j₁ t, Hφ j₁ t⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, (hHφo t).1 j₁, one_pow]
  have hv_perp : ∀ (t : ℝ) (i : Fin 3), ⟪σ.unitNormalAlong t, v i t⟫_ℝ = 0 := fun t i ↦ by
    have h0_mem := (mem_horDistribution_iff).mp (hHφH t j₀)
    have h1_mem := (mem_horDistribution_iff).mp (hHφH t j₁)
    fin_cases i
    · exact σ.isUnitNormalAlong.inner_curveVelocity t
    · rw [hNfun]; exact h0_mem.2
    · rw [hNfun]; exact h1_mem.2
  -- Step 3: Pull v back to a moving basis b on S and deduce orientation reversal after period 2.
  obtain ⟨b, hb_push, horient_eq⟩ :=
    exists_pullbackBasis_of_frame σ hper v hv_smooth hv_orth hv_perp
  let castS : TangentSpace IS (σ.curveIn 2) ≃ₗ[ℝ] TangentSpace IS (σ.curveIn 0) :=
    (tangentSpaceCast IS (σ.curveIn 2) (σ.curveIn 0)).toLinearEquiv
  have h2eq : (2 : ℝ) = 0 + 2 := (zero_add (2 : ℝ)).symm
  have hv0_per : tangentSpaceCast I4 (helix4 2) (helix4 0) (v 0 2) = v 0 0 := by
    have hperE := isPeriodicAlong_curveVelocity isUnitSpeedCurve_helix4.contMDiff periodic_helix4
    change tangentSpaceCast I4 (helix4 2) (helix4 0) (curveVelocity I4 helix4 2) =
      curveVelocity I4 helix4 0
    rw [tangentSpaceCast_congr_arg (curveVelocity I4 helix4) h2eq]
    exact hperE.tangentSpaceCast_eq 0
  have hv1_per : tangentSpaceCast I4 (helix4 2) (helix4 0) (v 1 2) = v 1 0 := by
    have hperP := hasNonvanishingCurvature_helix4.isPeriodicAlong_frenetPrincipalNormal
      periodic_helix4
    have hP20 : tangentSpaceCast I4 (helix4 2) (helix4 0) (frenetPrincipalNormal I4 helix4 2) =
        frenetPrincipalNormal I4 helix4 0 := by
      rw [tangentSpaceCast_congr_arg (frenetPrincipalNormal I4 helix4) h2eq]
      exact hperP.tangentSpaceCast_eq 0
    have hW20 : tangentSpaceCast I4 (helix4 2) (helix4 0) (helix4TorsionWitness 2) =
        helix4TorsionWitness 0 := by
      rw [tangentSpaceCast_congr_arg helix4TorsionWitness h2eq]
      exact isPeriodicAlong_helix4TorsionWitness.tangentSpaceCast_eq 0
    change tangentSpaceCast I4 (helix4 2) (helix4 0) (Hφ j₀ 2) = Hφ j₀ 0
    rw [hHφ0 2, hHφ0 0, rotatedAxis_def, rotatedAxis_def, map_add, map_smul, map_smul,
      hcos2, hsin2, hW20, hP20]
  have hv2_anti : tangentSpaceCast I4 (helix4 2) (helix4 0) (v 2 2) = -v 2 0 := by
    change tangentSpaceCast I4 (helix4 2) (helix4 0) (Hφ j₁ 2) = -(Hφ j₁ 0)
    rw [hHφ1 2, hHφ1 0, tangentSpaceCast_congr_arg helix4FourthAxis h2eq]
    exact helix4FourthAxis_add_two 0
  have hcast_eq : (b 2).map castS =
      (b 0).unitsSMul (Function.update (1 : Fin 3 → ℝˣ) (2 : Fin 3) (-1)) := by
    ext i
    apply tangentPushAlong_injective σ 0
    rw [Module.Basis.map_apply, Module.Basis.unitsSMul_apply]
    change tangentPushAlong σ 0 (tangentSpaceCast IS (σ.curveIn 2) (σ.curveIn 0) (b 2 i)) = _
    rw [tangentPushAlong_cast σ hper (b 2 i), hb_push 2 i]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Pi.one_apply, one_smul, hv0_per, hb_push 0 0]
    · simp only [Fin.mk_one, Fin.isValue, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
        Pi.one_apply, one_smul, hv1_per, hb_push 0 1]
    · dsimp only
      change tangentSpaceCast I4 (helix4 2) (helix4 0) (v 2 2) =
        tangentPushAlong σ 0 (Function.update (1 : Fin 3 → ℝˣ) (2 : Fin 3) (-1) (2 : Fin 3) •
          b 0 2)
      rw [Function.update_self, Units.smul_def, Units.val_neg, Units.val_one,
        neg_smul, one_smul, map_neg, hv2_anti, hb_push 0 2]
  have horient_neg : ((b 2).map castS).orientation = -(b 0).orientation := by
    rw [hcast_eq, Module.Basis.orientation_neg_single]
  exact Module.Ray.ne_neg_self (b 0).orientation (horient_eq.symm.trans horient_neg)

/-- Specialization of `not_exists_orientable_hypersurface_wellPositioned_lineOfCurvature_helix4`
to an `OrientedHypersurface` $\sigma : S \to M_4$ with orientable domain $S$. -/
theorem not_exists_orientedHypersurface_wellPositioned_lineOfCurvature_helix4
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    [Orientable IS S]
    (σ : OrientedHypersurface IS S I4 NonOrientableFlatFourManifold)
    {γ_S : ℝ → S} (hγ_S : ContMDiff 𝓘(ℝ, ℝ) IS ∞ γ_S)
    (hper : Function.Periodic γ_S 2)
    (hcomp : σ.toFun ∘ γ_S = helix4)
    (hwp : IsWellPositioned I4 helix4
      (fun t ↦ tangentSpaceCast I4 (σ.toFun (γ_S t)) (helix4 t) (σ.unitNormal (γ_S t)))
      helix4TorsionWitness)
    (hloc : IsLineOfCurvature (σ.alongCurve γ_S hγ_S)) :
    False := by
  let σ' := toImmersedHypersurfaceAlongHelix4 σ hγ_S hcomp
  have hγ_us : IsUnitSpeedCurve I4 (σ.toFun ∘ γ_S) := hcomp.symm ▸ isUnitSpeedCurve_helix4
  have hTg0 : ∀ t : ℝ,
      geodesicTorsionVec I4 (σ.toFun ∘ γ_S) (σ.alongCurve γ_S hγ_S).unitNormalAlong t = 0 :=
    (isLineOfCurvature_iff_geodesicTorsionVec_eq_zero hγ_us (σ.alongCurve γ_S hγ_S)).mp hloc
  have hloc' : IsLineOfCurvature σ' :=
    (isLineOfCurvature_iff_geodesicTorsionVec_eq_zero isUnitSpeedCurve_helix4 σ').mpr fun t ↦
      geodesicTorsionVec_eq_zero_of_eq hcomp
        (fun s ↦ by simp [σ', toImmersedHypersurfaceAlongHelix4]) hTg0 t
  exact not_exists_orientable_hypersurface_wellPositioned_lineOfCurvature_helix4 σ' hper hwp hloc'

/-- **Joint summary of the non-orientable $4$-manifold counterexample**:
`NonOrientableFlatFourManifold` ($M_4$) is a flat non-orientable $4$-manifold containing the closed
$2$-periodic three-dimensional helix `helix4` with $2$-periodic torsion witness
`helix4TorsionWitness` and total torsion $\int_0^2 \tau(t)\,dt = 2\pi$, yet no orientable smooth
hypersurface realizes `helix4` as a closed well-positioned line of curvature. -/
theorem helix4_counterexample_summary.{u} :
    Module.finrank ℝ (ℝ × F3) = 4 ∧
    ¬ Orientable I4 NonOrientableFlatFourManifold ∧
    Function.Periodic helix4 2 ∧
    IsUnitSpeedCurve I4 helix4 ∧
    HasNonvanishingCurvature I4 helix4 ∧
    IsThreeDimensionalCurveWith I4 helix4 helix4TorsionWitness ∧
    IsPeriodicAlong I4 helix4 2 helix4TorsionWitness ∧
    (∫ t in (0 : ℝ)..2, frenetCurveTorsion I4 helix4 helix4TorsionWitness t =
      2 * (1 : ℝ) * Real.pi) ∧
    (∀ {FS : Type u} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
        {HS : Type u} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
        {S : Type u} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
        [Orientable IS S]
        (σ : ImmersedHypersurfaceAlong IS S I4 NonOrientableFlatFourManifold helix4),
        Function.Periodic σ.curveIn 2 →
        IsWellPositioned I4 helix4 σ.unitNormalAlong helix4TorsionWitness →
        IsLineOfCurvature σ → False) :=
  ⟨finrank_nonOrientableFlatFourModel,
    not_orientable_nonOrientableFlatFourManifold,
    periodic_helix4,
    isUnitSpeedCurve_helix4,
    hasNonvanishingCurvature_helix4,
    isThreeDimensionalCurveWith_helix4,
    isPeriodicAlong_helix4TorsionWitness,
    totalTorsion_helix4,
    fun σ hper hwp hloc ↦
      not_exists_orientable_hypersurface_wellPositioned_lineOfCurvature_helix4 σ hper hwp hloc⟩

/-- **Positive one-sided Theorem 1.8 witness on `helix4`**: choosing the
anti-periodic parallel normal `helix4FourthAxis` along `helix4` (with `2`-periodic horizontal frame
`(P, W)`) yields an orientable open neighborhood `Ω` in the trivial mapping torus on which the
normal exponential tube descends to an immersed hypersurface `σ` realizing `helix4` as a closed
line of curvature with vanishing shape operator `shapeOpCurveVelocity σ t = 0`. -/
theorem exists_orientable_hypersurface_lineOfCurvature_helix4 :
    let k := Module.finrank ℝ (ℝ × F3) - 2
    let φ : EuclideanSpace ℝ (Fin k) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin k)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin k))⟯ EuclideanSpace ℝ (Fin k) :=
      (LinearIsometryEquiv.refl ℝ
        (EuclideanSpace ℝ (Fin k))).toContinuousLinearEquiv.toDiffeomorph
    ∃ (Ω : TopologicalSpace.Opens (SmoothMappingTorus φ)),
      Orientable (tubeModel k) Ω ∧
      ∃ σ : ImmersedHypersurfaceAlong (tubeModel k) Ω I4 NonOrientableFlatFourManifold helix4,
        Function.Periodic σ.curveIn 2 ∧
        σ.unitNormalAlong = helix4FourthAxis ∧
        (∀ t : ℝ, shapeOpCurveVelocity σ t = 0) ∧
        IsLineOfCurvature σ := by
  have hN4 : IsUnitNormalAlong I4 helix4 helix4FourthAxis :=
    (isUnitNormalAlong_def helix4 helix4FourthAxis).mpr
      ⟨isSmoothSectionAlong_helix4FourthAxis, norm_helix4FourthAxis, fun t ↦ by
        rw [real_inner_comm]
        exact inner_curveVelocity_helix4FourthAxis t⟩
  have hP := hasNonvanishingCurvature_helix4.isUnitNormalAlong_frenetPrincipalNormal
  obtain ⟨hWs, hW1, hWH, _⟩ :=
    (isTorsionDefiningWith_def helix4 _ helix4TorsionWitness).mp
      isFrenetCurveWith_helix4.isTorsionDefiningWith
  have hdim : Module.finrank ℝ (ℝ × F3) - 2 = 2 := by
    rw [finrank_nonOrientableFlatFourModel]
  let V : Fin (Module.finrank ℝ (ℝ × F3) - 2) → ∀ t : ℝ, TangentSpace I4 (helix4 t) :=
    fun j t ↦ if j.val = 0 then frenetPrincipalNormal I4 helix4 t else helix4TorsionWitness t
  have hVs : ∀ j, IsSmoothSectionAlong I4 helix4 (V j) := fun j ↦ by
    by_cases hj : j.val = 0
    · have heq : V j = frenetPrincipalNormal I4 helix4 :=
        funext fun t ↦ by simp [V, hj]
      rw [heq]
      exact hP.smooth
    · have heq : V j = helix4TorsionWitness :=
        funext fun t ↦ by simp [V, hj]
      rw [heq]
      exact hWs
  have hVo : ∀ t, Orthonormal ℝ (fun j ↦ V j t) := fun t ↦ by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · have hij : i = j := Fin.ext (hi.trans hj.symm)
      simp only [V, hj, ↓reduceIte, hij, real_inner_self_eq_norm_sq, hP.norm_eq_one t, one_pow]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [V, hi, hj, ↓reduceIte, hij, ((mem_horDistribution_iff).mp (hWH t)).2]
    · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp only [V, hi, hj, ↓reduceIte, hij]
      rw [real_inner_comm]
      exact ((mem_horDistribution_iff).mp (hWH t)).2
    · have hi1 : i.val = 1 := by omega
      have hj1 : j.val = 1 := by omega
      have hij : i = j := Fin.ext (hi1.trans hj1.symm)
      simp only [V, hj, ↓reduceIte, hij, real_inner_self_eq_norm_sq, hW1 t, one_pow]
  have hVH : ∀ t j, V j t ∈ horDistribution I4 helix4 helix4FourthAxis t := fun t j ↦ by
    rw [mem_horDistribution_iff]
    by_cases hj : j.val = 0
    · simp only [V, hj, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [real_inner_comm]
        exact hP.inner_curveVelocity t
      · rw [real_inner_comm]
        exact inner_frenetPrincipalNormal_helix4FourthAxis t
    · simp only [V, hj, ↓reduceIte]
      refine ⟨((mem_horDistribution_iff).mp (hWH t)).1, ?_⟩
      rw [real_inner_comm]
      exact inner_helix4TorsionWitness_helix4FourthAxis t
  have hm : 2 ≤ Module.finrank ℝ (ℝ × F3) := by
    rw [finrank_nonOrientableFlatFourModel]
    norm_num
  let Φ := LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ (ℝ × F3) - 2)))
  have hVp (j : Fin (Module.finrank ℝ (ℝ × F3) - 2)) (t : ℝ) :
      tangentSpaceCast I4 (helix4 (t + 2)) (helix4 t) (V j (t + 2)) = V j t := by
    by_cases hj : j.val = 0
    · simp only [V, hj, ↓reduceIte]
      exact (hasNonvanishingCurvature_helix4.isPeriodicAlong_frenetPrincipalNormal
        periodic_helix4).tangentSpaceCast_eq t
    · simp only [V, hj, ↓reduceIte]
      exact isPeriodicAlong_helix4TorsionWitness.tangentSpaceCast_eq t
  have hV_hol (t : ℝ) (u : EuclideanSpace ℝ (Fin (Module.finrank ℝ (ℝ × F3) - 2))) :
      tangentSpaceCast I4 (helix4 (t + 2)) (helix4 t) (∑ j, u j • V j (t + 2)) =
        ∑ j, (Φ u) j • V j t := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hVp j t]
    rfl
  obtain ⟨Ω, hΩ, σ, hper, hN_eq⟩ := exists_closed_mappingTorus_hypersurface
    (by norm_num : (0 : ℝ) < 2) isUnitSpeedCurve_helix4 periodic_helix4
    hN4 hVs hVo hVH hm Φ LinearMap.det_id hV_hol
  have hshape (t : ℝ) : shapeOpCurveVelocity σ t = 0 := by
    rw [shapeOpCurveVelocity_def, hN_eq, tangentialProj_def, alongCurve_helix4FourthAxis t,
      map_zero, neg_zero]
  refine ⟨Ω, hΩ, σ, hper, hN_eq, hshape, ?_⟩
  rw [isLineOfCurvature_def]
  intro t
  exact ⟨0, by rw [hshape t, zero_smul]⟩

/-- **General periodic-normal obstruction along `helix4`**: no orientable smooth $3$-manifold $S$
admits an immersed hypersurface along `helix4` with $2$-periodic lift `σ.curveIn` and $2$-periodic
unit normal `σ.unitNormalAlong`. -/
theorem not_exists_immersedHypersurface_periodic_normal_helix4
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    [Orientable IS S]
    (σ : ImmersedHypersurfaceAlong IS S I4 NonOrientableFlatFourManifold helix4)
    (hper : Function.Periodic σ.curveIn 2)
    (hNp : IsPeriodicAlong I4 helix4 2 σ.unitNormalAlong) :
    False := by
  classical
  let U1 : Fin 1 → ∀ t : ℝ, TangentSpace I4 (helix4 t) := ![σ.unitNormalAlong]
  have hU1s : ∀ i : Fin 1, IsSmoothSectionAlong I4 helix4 (U1 i) := fun i ↦ by
    fin_cases i
    exact σ.smooth_unitNormalAlong
  have hU1o : ∀ t : ℝ, Orthonormal ℝ (fun i : Fin 1 ↦ U1 i t) := fun t ↦ by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i
    fin_cases j
    simp [U1, σ.norm_unitNormalAlong t]
  have hdim_U1 : Module.finrank ℝ (orthoComplSpan U1 0) = Module.finrank ℝ (ℝ × F3) - 1 :=
    (isDistributionAlong_orthoComplSpan isUnitSpeedCurve_helix4.contMDiff hU1s hU1o).finrank_eq 0
  let b₀ : OrthonormalBasis (Fin (Module.finrank ℝ (ℝ × F3) - 1)) ℝ (orthoComplSpan U1 0) :=
    (stdOrthonormalBasis ℝ (orthoComplSpan U1 0)).reindex (finCongr hdim_U1)
  obtain ⟨vRaw, hvRaw_s, hvRaw_o, _, hvRaw_p⟩ :=
    exists_parallel_orthonormalFrame_orthoComplSpan
      isUnitSpeedCurve_helix4.contMDiff hU1s hU1o 0 b₀
  let e3 : Fin 3 ≃ Fin (Module.finrank ℝ (ℝ × F3) - 1) :=
    finCongr (by rw [finrank_nonOrientableFlatFourModel])
  let v : Fin 3 → ∀ t : ℝ, TangentSpace I4 (helix4 t) := fun i ↦ vRaw (e3 i)
  have hv_smooth : ∀ i : Fin 3, IsSmoothSectionAlong I4 helix4 (v i) := fun i ↦ hvRaw_s (e3 i)
  have hv_orth : ∀ t : ℝ, Orthonormal ℝ (fun i : Fin 3 ↦ v i t) :=
    fun t ↦ (hvRaw_o t).comp e3 e3.injective
  have hv_perp : ∀ (t : ℝ) (i : Fin 3), ⟪σ.unitNormalAlong t, v i t⟫_ℝ = 0 := fun t i ↦ by
    have hmem := ((isParallelInDistribution_def (orthoComplSpan U1) (vRaw (e3 i))).mp
      (hvRaw_p (e3 i))).1 t
    simpa [U1] using (mem_orthoComplSpan_iff U1).mp hmem 0
  obtain ⟨b, hb_push, horientS_eq⟩ :=
    exists_pullbackBasis_of_frame σ hper v hv_smooth hv_orth hv_perp
  let castS : TangentSpace IS (σ.curveIn 2) ≃ₗ[ℝ] TangentSpace IS (σ.curveIn 0) :=
    (tangentSpaceCast IS (σ.curveIn 2) (σ.curveIn 0)).toLinearEquiv
  have hdetS_pos : 0 < (b 0).det ((b 2).map castS) :=
    (Module.Basis.orientation_eq_iff_det_pos (b 0) ((b 2).map castS)).mp horientS_eq.symm
  let A_vec : ∀ t : ℝ, Fin 4 → TangentSpace I4 (helix4 t) :=
    fun t ↦ ![σ.unitNormalAlong t, v 0 t, v 1 t, v 2 t]
  have hA_smooth : ∀ j : Fin 4, IsSmoothSectionAlong I4 helix4 (fun t ↦ A_vec t j) := fun j ↦ by
    fin_cases j
    · exact σ.smooth_unitNormalAlong
    · exact hv_smooth 0
    · exact hv_smooth 1
    · exact hv_smooth 2
  have hA_orth (t : ℝ) : Orthonormal ℝ (A_vec t) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · change ⟪σ.unitNormalAlong t, σ.unitNormalAlong t⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, σ.norm_unitNormalAlong t, one_pow]
    · exact hv_perp t 0
    · exact hv_perp t 1
    · exact hv_perp t 2
    · change ⟪v 0 t, σ.unitNormalAlong t⟫_ℝ = 0
      rw [real_inner_comm]; exact hv_perp t 0
    · change ⟪v 0 t, v 0 t⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, (hv_orth t).1 0, one_pow]
    · exact (hv_orth t).2 (by decide)
    · exact (hv_orth t).2 (by decide)
    · change ⟪v 1 t, σ.unitNormalAlong t⟫_ℝ = 0
      rw [real_inner_comm]; exact hv_perp t 1
    · exact (hv_orth t).2 (by decide)
    · change ⟪v 1 t, v 1 t⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, (hv_orth t).1 1, one_pow]
    · exact (hv_orth t).2 (by decide)
    · change ⟪v 2 t, σ.unitNormalAlong t⟫_ℝ = 0
      rw [real_inner_comm]; exact hv_perp t 2
    · exact (hv_orth t).2 (by decide)
    · exact (hv_orth t).2 (by decide)
    · change ⟪v 2 t, v 2 t⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, (hv_orth t).1 2, one_pow]
  have hcard4 (t : ℝ) :
      Fintype.card (Fin 4) = Module.finrank ℝ (TangentSpace I4 (helix4 t)) := by
    rw [Fintype.card_fin, TauCeti.finrank_tangentSpace (I := I4),
      finrank_nonOrientableFlatFourModel]
  let A : ∀ t : ℝ, Module.Basis (Fin 4) ℝ (TangentSpace I4 (helix4 t)) :=
    fun t ↦ basisOfLinearIndependentOfCardEqFinrank (hA_orth t).linearIndependent (hcard4 t)
  have hA_apply (t : ℝ) (j : Fin 4) : A t j = A_vec t j := by simp [A]
  have hP := hasNonvanishingCurvature_helix4.isUnitNormalAlong_frenetPrincipalNormal
  obtain ⟨hWs, hW1, hWH, _⟩ :=
    (isTorsionDefiningWith_def helix4 _ helix4TorsionWitness).mp
      isFrenetCurveWith_helix4.isTorsionDefiningWith
  let u_vec : ∀ t : ℝ, Fin 4 → TangentSpace I4 (helix4 t) := fun t ↦
    ![curveVelocity I4 helix4 t, frenetPrincipalNormal I4 helix4 t,
      helix4TorsionWitness t, helix4FourthAxis t]
  have hu_smooth : ∀ j : Fin 4, IsSmoothSectionAlong I4 helix4 (fun t ↦ u_vec t j) := fun j ↦ by
    fin_cases j
    · exact isSmoothSectionAlong_curveVelocity isUnitSpeedCurve_helix4.contMDiff
    · exact hP.smooth
    · exact hWs
    · exact isSmoothSectionAlong_helix4FourthAxis
  have hu_orth (t : ℝ) : Orthonormal ℝ (u_vec t) := by
    have hEW : ⟪curveVelocity I4 helix4 t, helix4TorsionWitness t⟫_ℝ = 0 :=
      ((mem_horDistribution_iff).mp (hWH t)).1
    have hPW : ⟪frenetPrincipalNormal I4 helix4 t, helix4TorsionWitness t⟫_ℝ = 0 :=
      ((mem_horDistribution_iff).mp (hWH t)).2
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · change ⟪curveVelocity I4 helix4 t, curveVelocity I4 helix4 t⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, isUnitSpeedCurve_helix4.norm_curveVelocity t, one_pow]
    · change ⟪curveVelocity I4 helix4 t, frenetPrincipalNormal I4 helix4 t⟫_ℝ = 0
      rw [real_inner_comm]; exact hP.inner_curveVelocity t
    · exact hEW
    · exact inner_curveVelocity_helix4FourthAxis t
    · exact hP.inner_curveVelocity t
    · change ⟪frenetPrincipalNormal I4 helix4 t, frenetPrincipalNormal I4 helix4 t⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, hP.norm_eq_one t, one_pow]
    · exact hPW
    · exact inner_frenetPrincipalNormal_helix4FourthAxis t
    · change ⟪helix4TorsionWitness t, curveVelocity I4 helix4 t⟫_ℝ = 0
      rw [real_inner_comm]; exact hEW
    · change ⟪helix4TorsionWitness t, frenetPrincipalNormal I4 helix4 t⟫_ℝ = 0
      rw [real_inner_comm]; exact hPW
    · change ⟪helix4TorsionWitness t, helix4TorsionWitness t⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, hW1 t, one_pow]
    · exact inner_helix4TorsionWitness_helix4FourthAxis t
    · change ⟪helix4FourthAxis t, curveVelocity I4 helix4 t⟫_ℝ = 0
      rw [real_inner_comm]; exact inner_curveVelocity_helix4FourthAxis t
    · change ⟪helix4FourthAxis t, frenetPrincipalNormal I4 helix4 t⟫_ℝ = 0
      rw [real_inner_comm]; exact inner_frenetPrincipalNormal_helix4FourthAxis t
    · change ⟪helix4FourthAxis t, helix4TorsionWitness t⟫_ℝ = 0
      rw [real_inner_comm]; exact inner_helix4TorsionWitness_helix4FourthAxis t
    · change ⟪helix4FourthAxis t, helix4FourthAxis t⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, norm_helix4FourthAxis t, one_pow]
  let u : ∀ t : ℝ, Module.Basis (Fin 4) ℝ (TangentSpace I4 (helix4 t)) :=
    fun t ↦ basisOfLinearIndependentOfCardEqFinrank (hu_orth t).linearIndependent (hcard4 t)
  have hu_apply (t : ℝ) (j : Fin 4) : u t j = u_vec t j := by simp [u]
  have hcard_m4 : Fintype.card (Fin 4) = Module.finrank ℝ (ℝ × F3) := by
    rw [Fintype.card_fin, finrank_nonOrientableFlatFourModel]
  obtain ⟨oA, hoA_apply⟩ := exists_ambientFrameOrientation isUnitSpeedCurve_helix4.contMDiff
    hcard_m4 A (fun j ↦ by simpa only [hA_apply] using hA_smooth j)
  obtain ⟨ou, hou_apply⟩ := exists_ambientFrameOrientation isUnitSpeedCurve_helix4.contMDiff
    hcard_m4 u (fun j ↦ by simpa only [hu_apply] using hu_smooth j)
  let castM : TangentSpace I4 (helix4 2) ≃ₗ[ℝ] TangentSpace I4 (helix4 0) :=
    (tangentSpaceCast I4 (helix4 2) (helix4 0)).toLinearEquiv
  have horientA_eq : ((A 2).map castM).orientation = (A 0).orientation := by
    let T_S : TangentSpace IS (σ.curveIn 0) ≃ₗ[ℝ] TangentSpace IS (σ.curveIn 0) :=
      (b 0).equiv ((b 2).map castS) (Equiv.refl _)
    let T_M : TangentSpace I4 (helix4 0) ≃ₗ[ℝ] TangentSpace I4 (helix4 0) :=
      (A 0).equiv ((A 2).map castM) (Equiv.refl _)
    let bProd : Module.Basis (Fin 1 ⊕ Fin 3) ℝ (ℝ × TangentSpace IS (σ.curveIn 0)) :=
      (Module.Basis.singleton (Fin 1) ℝ).prod (b 0)
    let eProd : (ℝ × TangentSpace IS (σ.curveIn 0)) ≃ₗ[ℝ] TangentSpace I4 (helix4 0) :=
      bProd.equiv (A 0) finSumFinEquiv
    have heProd_inl : eProd (1, 0) = A 0 0 := by
      have h0 : ((1 : ℝ), (0 : TangentSpace IS (σ.curveIn 0))) = bProd (Sum.inl 0) := by
        simp [bProd, Module.Basis.prod_apply]
      rw [h0]
      change bProd.equiv (A 0) finSumFinEquiv (bProd (Sum.inl 0)) = A 0 0
      rw [Module.Basis.equiv_apply]
      rfl
    have heProd_inr (y : TangentSpace IS (σ.curveIn 0)) :
        eProd (0, y) = tangentPushAlong σ 0 y := by
      let fL : TangentSpace IS (σ.curveIn 0) →ₗ[ℝ] TangentSpace I4 (helix4 0) :=
        eProd.toLinearMap.comp (LinearMap.inr ℝ ℝ (TangentSpace IS (σ.curveIn 0)))
      change fL y = tangentPushAlong σ 0 y
      refine LinearMap.congr_fun ((b 0).ext fun i ↦ ?_) y
      have h0 : ((0 : ℝ), b 0 i) = bProd (Sum.inr i) := by
        simp [bProd, Module.Basis.prod_apply]
      change eProd (0, b 0 i) = tangentPushAlong σ 0 (b 0 i)
      rw [h0]
      change bProd.equiv (A 0) finSumFinEquiv (bProd (Sum.inr i)) = tangentPushAlong σ 0 (b 0 i)
      rw [Module.Basis.equiv_apply, hb_push 0 i, hA_apply]
      fin_cases i <;> rfl
    have h2eq : (2 : ℝ) = 0 + 2 := (zero_add (2 : ℝ)).symm
    have hN20 : castM (σ.unitNormalAlong 2) = σ.unitNormalAlong 0 := by
      change tangentSpaceCast I4 (helix4 2) (helix4 0) (σ.unitNormalAlong 2) = σ.unitNormalAlong 0
      rw [tangentSpaceCast_congr_arg σ.unitNormalAlong h2eq]
      exact hNp.tangentSpaceCast_eq 0
    have hconj : T_M.toLinearMap =
        eProd.toLinearMap ∘ₗ (LinearMap.id.prodMap T_S.toLinearMap) ∘ₗ eProd.symm.toLinearMap := by
      apply (A 0).ext
      intro j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · have hsymm : eProd.symm (A 0 0) = (1, 0) := by
          apply eProd.injective
          rw [eProd.apply_symm_apply, heProd_inl]
        have hLHS : T_M (A 0 0) = castM (A 2 0) := by simp [T_M]
        have hT0 : T_S (0 : TangentSpace IS (σ.curveIn 0)) = 0 := map_zero T_S
        rw [LinearMap.comp_apply, LinearMap.comp_apply]
        change T_M (A 0 0) = eProd ((LinearMap.id.prodMap T_S.toLinearMap) (eProd.symm (A 0 0)))
        rw [hsymm, LinearMap.prodMap_apply, LinearMap.id_apply]
        change T_M (A 0 0) = eProd (1, T_S 0)
        rw [hT0, heProd_inl, hLHS, hA_apply 2 0, hA_apply 0 0]
        simpa [A_vec] using hN20
      · have hAi0 : A 0 i.succ = v i 0 := by
          rw [hA_apply 0 i.succ]
          fin_cases i <;> rfl
        have hAi2 : A 2 i.succ = v i 2 := by
          rw [hA_apply 2 i.succ]
          fin_cases i <;> rfl
        have hsymm : eProd.symm (A 0 i.succ) = (0, b 0 i) := by
          apply eProd.injective
          rw [eProd.apply_symm_apply, heProd_inr, hb_push 0 i, hAi0]
        have hTS : T_S (b 0 i) = tangentSpaceCast IS (σ.curveIn 2) (σ.curveIn 0) (b 2 i) := by
          simp [T_S, castS]
        have hTM : T_M (A 0 i.succ) = castM (A 2 i.succ) := by simp [T_M]
        rw [LinearMap.comp_apply, LinearMap.comp_apply]
        change T_M (A 0 i.succ) =
          eProd ((LinearMap.id.prodMap T_S.toLinearMap) (eProd.symm (A 0 i.succ)))
        rw [hsymm, LinearMap.prodMap_apply, LinearMap.id_apply]
        change T_M (A 0 i.succ) = eProd (0, T_S (b 0 i))
        rw [heProd_inr, hTS, tangentPushAlong_cast σ hper (b 2 i), hb_push 2 i, hTM, hAi2]
        rfl
    have hfinS : FiniteDimensional ℝ (TangentSpace IS (σ.curveIn 0)) :=
      ((trivializationAt FS (TangentSpace IS) (σ.curveIn 0)).linearEquivAt ℝ
        (σ.curveIn 0) (FiberBundle.mem_baseSet_trivializationAt' _)).symm.finiteDimensional
    have hdetS : LinearMap.det T_S.toLinearMap = (b 0).det ((b 2).map castS) := by
      rw [← LinearMap.det_toMatrix (b 0), Module.Basis.det_apply]
      congr 1
      ext i j
      rw [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
      simp [T_S]
    have hdetM : LinearMap.det T_M.toLinearMap = (A 0).det ((A 2).map castM) := by
      rw [← LinearMap.det_toMatrix (A 0), Module.Basis.det_apply]
      congr 1
      ext i j
      rw [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
      simp [T_M]
    have hdetM_pos : 0 < (A 0).det ((A 2).map castM) := by
      rw [← hdetM, hconj, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul,
        hdetS]
      exact hdetS_pos
    exact ((Module.Basis.orientation_eq_iff_det_pos (A 0) ((A 2).map castM)).mpr hdetM_pos).symm
  have horientu_neg : ((u 2).map castM).orientation = -(u 0).orientation := by
    have h2eq : (2 : ℝ) = 0 + 2 := (zero_add (2 : ℝ)).symm
    have hE20 : castM (u 2 0) = u 0 0 := by
      rw [hu_apply 2 0, hu_apply 0 0]
      change tangentSpaceCast I4 (helix4 2) (helix4 0) (curveVelocity I4 helix4 2) =
        curveVelocity I4 helix4 0
      rw [tangentSpaceCast_congr_arg (curveVelocity I4 helix4) h2eq]
      exact (isPeriodicAlong_curveVelocity isUnitSpeedCurve_helix4.contMDiff
        periodic_helix4).tangentSpaceCast_eq 0
    have hP20 : castM (u 2 1) = u 0 1 := by
      rw [hu_apply 2 1, hu_apply 0 1]
      change tangentSpaceCast I4 (helix4 2) (helix4 0) (frenetPrincipalNormal I4 helix4 2) =
        frenetPrincipalNormal I4 helix4 0
      rw [tangentSpaceCast_congr_arg (frenetPrincipalNormal I4 helix4) h2eq]
      exact (hasNonvanishingCurvature_helix4.isPeriodicAlong_frenetPrincipalNormal
        periodic_helix4).tangentSpaceCast_eq 0
    have hW20 : castM (u 2 2) = u 0 2 := by
      rw [hu_apply 2 2, hu_apply 0 2]
      change tangentSpaceCast I4 (helix4 2) (helix4 0) (helix4TorsionWitness 2) =
        helix4TorsionWitness 0
      rw [tangentSpaceCast_congr_arg helix4TorsionWitness h2eq]
      exact isPeriodicAlong_helix4TorsionWitness.tangentSpaceCast_eq 0
    have hA20 : castM (u 2 3) = -u 0 3 := by
      rw [hu_apply 2 3, hu_apply 0 3]
      change tangentSpaceCast I4 (helix4 2) (helix4 0) (helix4FourthAxis 2) =
        -helix4FourthAxis 0
      rw [tangentSpaceCast_congr_arg helix4FourthAxis h2eq]
      exact helix4FourthAxis_add_two 0
    have hcast_eq : (u 2).map castM =
        (u 0).unitsSMul (Function.update (1 : Fin 4 → ℝˣ) (3 : Fin 4) (-1)) := by
      ext j
      rw [Module.Basis.map_apply, Module.Basis.unitsSMul_apply]
      fin_cases j
      · simp [hE20]
      · simp [hP20]
      · simp [hW20]
      · simp [hA20]
    rw [hcast_eq, Module.Basis.orientation_neg_single]
  rcases VectorBundleOrientation.eq_or_eq_neg hcard_m4 ou oA with h | h
  · have h2 : (u 2).orientation = (A 2).orientation := by
      have h' := congr($h 2)
      rwa [hou_apply 2, hoA_apply 2] at h'
    have h0 : (u 0).orientation = (A 0).orientation := by
      have h' := congr($h 0)
      rwa [hou_apply 0, hoA_apply 0] at h'
    have hmap : ((u 2).map castM).orientation = (u 0).orientation := by
      rw [Module.Basis.orientation_map, h2, ← Module.Basis.orientation_map, horientA_eq, h0]
    exact Module.Ray.ne_neg_self (u 0).orientation (hmap.symm.trans horientu_neg)
  · have h2 : (u 2).orientation = -(A 2).orientation := by
      have h' := congr($h 2)
      rwa [hou_apply 2, VectorBundleOrientation.neg_apply, hoA_apply 2] at h'
    have h0 : (u 0).orientation = -(A 0).orientation := by
      have h' := congr($h 0)
      rwa [hou_apply 0, VectorBundleOrientation.neg_apply, hoA_apply 0] at h'
    have hmap : ((u 2).map castM).orientation = (u 0).orientation := by
      rw [Module.Basis.orientation_map, h2, _root_.Orientation.map_neg,
        ← Module.Basis.orientation_map, horientA_eq, h0]
    exact Module.Ray.ne_neg_self (u 0).orientation (hmap.symm.trans horientu_neg)

/-- **Two-sided orientable-hypersurface obstruction along `helix4`**: no two-sided
`OrientedHypersurface` $\sigma : S \to M_4$ with orientable domain $S$ admits a $2$-periodic smooth
lift $\gamma_S : \mathbb{R} \to S$ of `helix4`. -/
theorem not_exists_orientedHypersurface_closed_helix4
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    [Orientable IS S]
    (σ : OrientedHypersurface IS S I4 NonOrientableFlatFourManifold)
    {γ_S : ℝ → S} (hγ_S : ContMDiff 𝓘(ℝ, ℝ) IS ∞ γ_S)
    (hper : Function.Periodic γ_S 2)
    (hcomp : σ.toFun ∘ γ_S = helix4) :
    False := by
  let σ' := toImmersedHypersurfaceAlongHelix4 σ hγ_S hcomp
  have hNp : IsPeriodicAlong I4 helix4 2 σ'.unitNormalAlong := by
    rw [isPeriodicAlong_def]
    intro t
    have hEq (s : ℝ) : TotalSpace.mk' (ℝ × F3) (helix4 s) (σ'.unitNormalAlong s) =
        TotalSpace.mk' (ℝ × F3) (σ.toFun (γ_S s)) (σ.unitNormal (γ_S s)) :=
      TotalSpace.ext (congrFun hcomp.symm s)
        (TauCeti.heq_tangentSpaceCast (congrFun hcomp s) _)
    dsimp only
    rw [hEq (t + 2), hEq t, hper t]
  exact not_exists_immersedHypersurface_periodic_normal_helix4 σ' hper hNp

end Obstruction

end Papers.arxiv_2308_12684
