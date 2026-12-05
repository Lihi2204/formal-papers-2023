/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mehraj Ahmad Lone and Prince Majeed, "Warped product Quasi Bi-slant Submanifolds of Kaehler
Manifolds", arXiv:2309.07603 (staged 2023-09-14), https://arxiv.org/abs/2309.07603. Original
paper copyright (c) 2023 Mehraj Ahmad Lone and Prince Majeed, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4 (including statement corrections and explicit
counterexamples documented in README.md#formalization-notes); no endorsement by the original authors
is implied. See
Papers/arxiv_2309_07603/README.md. -/

public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Kahler
public import PaperLib.Geometry.Riemannian.BiharmonicMap
public import TauCeti.Geometry.Manifold.Immersion.Differential

import TauCeti.Geometry.Manifold.Riemannian.Adjoint

/-!
# Preliminaries on Submanifolds of Almost Hermitian and Kähler Manifolds

Riemannian and Hermitian submanifold apparatus corresponding to Section 2 of *Warped product Quasi
Bi-slant Submanifolds of Kaehler Manifolds* (`arXiv:2309.07603`, staged 2023-09-14):

1. Kähler pullback covariant-derivative commutation (`\bar\nabla_X (JW) = J(\bar\nabla_X W)`),
   section-linearity and metric-compatibility laws for `pullbackCovDeriv` and `normalCovDeriv`, and
   Gauss/Weingarten inner-product identities (Equations (2.4)–(2.6)).
2. Canonical tangential and normal decomposition operators `\phi`, `\omega`, `B`, `C` of the
   ambient almost complex structure `J` along an immersion `\varphi : M \to \bar M`, together with
   skew-adjointness `⟪\phi X, Y⟫ = -⟪X, \phi Y⟫` (repaired Equation (2.9)), `J^2 = -I` component
   identities, and smoothness on differentiable sections.

## Main declarations

* `Papers.arxiv_2309_07603.pullbackCovDeriv_apply_J`: covariant commutation of `J` on Kähler
  manifolds.
* `Papers.arxiv_2309_07603.inner_pullbackCovDeriv_mfderiv_normal_eq_sff`,
  `Papers.arxiv_2309_07603.inner_pullbackCovDeriv_normal_eq_normalCovDeriv`: Gauss and Weingarten
  inner-product pairing formulas (Equations (2.4)–(2.6)).
* `Papers.arxiv_2309_07603.tanAlmostComplex`, `Papers.arxiv_2309_07603.norAlmostComplex`,
  `Papers.arxiv_2309_07603.norTanAlmostComplex`, `Papers.arxiv_2309_07603.norNorAlmostComplex`:
  tangential and normal parts of `J` (`\phi, \omega, B, C`, Equations (2.7)–(2.8)).
* `Papers.arxiv_2309_07603.inner_tanAlmostComplex_left`: skew-adjointness of `\phi` (repaired
  Equation (2.9)).

## Source correspondence

* `quasi_bislant.tex`, Section 2 (`\label{2.1}`–`\label{2.9}`).

## Formalization Notes

* Equation (2.9) writes `g(TX, Y) = g(X, TY)` using an undefined symbol `T` in place of `\phi`
  and asserts self-adjointness instead of skew-adjointness `g(\phi X, Y) = -g(X, \phi Y)`. The
  correct skew-adjointness identity is proved in `inner_tanAlmostComplex_left`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TauCeti
open PaperLib.Geometry.Riemannian TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2309_07603

/-! ### 1. Kähler pullback covariant calculus and Gauss/Weingarten inner-product laws -/

section PullbackCalculus

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ F (fun y : N ↦ TangentSpace I' y)]

omit [FiniteDimensional ℝ F] [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ F (fun y : N ↦ TangentSpace I' y)] in
private lemma mdifferentiableAt_pb_sec (φ : C^∞⟮I, M; I', N⟯)
    {σ : Π z : N, TangentSpace I' z} {x : M}
    (hφ : MDifferentiableAt I I' φ x) (hσ : MDiffAt (T% σ) (φ x)) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y
        (σ (φ y))) x := by
  let s : Π y : M, ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y := fun y ↦ σ (φ y)
  rw [mdifferentiableAt_section (IB := I) (F := F)
    (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) (s := s)]
  exact ((mdifferentiableAt_section (IB := I') (F := F) (s := σ)).mp hσ).comp x hφ

private lemma leviCivita_apply_J_of_isKahler {J : TauCeti.SmoothAlmostComplexStructure I' N}
    (hK : J.IsKahlerStructure) {U : Π y : N, TangentSpace I' y} {z : N}
    (hU : MDiffAt (T% U) z) (v : TangentSpace I' z) :
    leviCivitaConnection I' N (fun y ↦ J y (U y)) z v =
      J z (leviCivitaConnection I' N U z v) := by
  have hh := (leviCivitaConnection I' N).hom_apply (leviCivitaConnection I' N)
    (J.toEndomorphism.contMDiff.mdifferentiableAt (x := z) (by simp)) hU v
  rw [hK.leviCivita_hom_eq_zero z v (U z)] at hh
  exact sub_eq_zero.mp hh.symm

/-- For a smooth map `φ : M → N` into a Kähler manifold `(N, J, g)`, the pullback Levi-Civita
connection commutes with `J`: `∇̄_u (J W) = J (∇̄_u W)` for every differentiable section `W`. -/
theorem pullbackCovDeriv_apply_J {φ : C^∞⟮I, M; I', N⟯}
    {J : TauCeti.SmoothAlmostComplexStructure I' N} (hK : J.IsKahlerStructure) {x : M}
    {W : Π y : M, TangentSpace I' (φ y)}
    (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (W y)) x)
    (u : TangentSpace I x) :
    pullbackCovDeriv I I' φ (fun y ↦ J (φ y) (W y)) x u =
      J (φ x) (pullbackCovDeriv I I' φ W x u) := by
  let _ : ContMDiffVectorBundle ∞ F ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) I :=
    ContMDiffVectorBundle.pullback F (TangentSpace I' : N → Type _) I φ
  let _ : ContMDiffVectorBundle 1 F ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  let _ : IsManifold I' (1 + 1) N := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle 1 F (TangentSpace I' : N → Type _) I' :=
    TangentBundle.contMDiffVectorBundle
  let cov := (leviCivitaConnection I' N).pullback I φ
  let e := trivializationAt F (TangentSpace I' : N → Type _) (φ x)
  have hxN : φ x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (φ x)
  let b := Module.finBasis ℝ F
  let Ff (i : Fin (Module.finrank ℝ F)) : Π z : N, TangentSpace I' z := e.localFrame b i
  let c (i : Fin (Module.finrank ℝ F)) (y : M) : ℝ :=
    (b.coord i).toContinuousLinearMap (e ⟨φ y, W y⟩).2
  have hFf_diff (i) : MDiffAt (T% (Ff i)) (φ x) :=
    ((e.contMDiffOn_localFrame_baseSet 1 b i).contMDiffAt
      (e.open_baseSet.mem_nhds hxN)).mdifferentiableAt (by simp)
  let fr (i : Fin (Module.finrank ℝ F)) :
      Π y : M, ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y := fun y ↦ Ff i (φ y)
  let Jfr (i : Fin (Module.finrank ℝ F)) :
      Π y : M, ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y := fun y ↦ J (φ y) (Ff i (φ y))
  have hFf_pb_diff (i) : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (fr i y))
      x :=
    mdifferentiableAt_pb_sec φ (φ.contMDiff.mdifferentiable (by simp) x) (hFf_diff i)
  have hJFf_pb_diff (i) : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (Jfr i y))
      x :=
    mdifferentiableAt_pb_sec φ (φ.contMDiff.mdifferentiable (by simp) x)
      (J.mdifferentiableAt_apply (hFf_diff i))
  have hc_diff (i) : MDiffAt (c i) x := by
    have hWsec := (mdifferentiableAt_section (IB := I) (F := F)
      (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) (s := W)).mp hW
    have htriv : (fun y ↦ (e ⟨φ y, W y⟩).2) =ᶠ[𝓝 x]
        fun y ↦ ((e.pullback (φ : C(M, N))) ⟨y, W y⟩).2 :=
      Filter.EventuallyEq.rfl
    exact ((b.coord i).toContinuousLinearMap.differentiableAt.mdifferentiableAt).comp x
      (hWsec.congr_of_eventuallyEq htriv)
  have hnear : ∀ᶠ y in 𝓝 x, φ y ∈ e.baseSet :=
    (φ.contMDiff x).continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hxN)
  have hexp : ∀ᶠ y in 𝓝 x, W y = ∑ i, c i y • Ff i (φ y) := by
    filter_upwards [hnear] with y hy
    refine (b.eq_sum_repr_continuousLinearMapAt_smul_localFrame hy (W y)).trans
      (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [e.continuousLinearMapAt_apply_of_mem (R := ℝ) hy]
    rfl
  have hexp_J : ∀ᶠ y in 𝓝 x, J (φ y) (W y) = ∑ i, c i y • J (φ y) (Ff i (φ y)) := by
    filter_upwards [hexp] with y hy
    rw [hy]
    change J.toEndomorphism (φ y) (∑ i, c i y • Ff i (φ y)) =
      ∑ i, c i y • J.toEndomorphism (φ y) (Ff i (φ y))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  let S_W : Π y : M, ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y := ∑ i, c i • fr i
  let S_JW : Π y : M, ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y := ∑ i, c i • Jfr i
  have hSum_diff : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (S_W y))
      x := by
    simpa [S_W, Finset.sum_apply] using MDifferentiableAt.sum_section
      (t := fun i ↦ c i • fr i) (s := Finset.univ) fun i _ ↦
        (hc_diff i).smul_section (hFf_pb_diff i)
  have hJ_sum_diff : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (S_JW y))
      x := by
    simpa [S_JW, Finset.sum_apply] using MDifferentiableAt.sum_section
      (t := fun i ↦ c i • Jfr i) (s := Finset.univ) fun i _ ↦
        (hc_diff i).smul_section (hJFf_pb_diff i)
  have hexp' : (W : Π y : M, ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y) =ᶠ[𝓝 x] S_W :=
    hexp.mono fun y hy ↦ hy.trans <| by
      dsimp only [S_W, fr]
      rw [Finset.sum_apply]
      rfl
  have hexp_J' : (fun y ↦ (J (φ y) (W y) :
      ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y)) =ᶠ[𝓝 x] S_JW :=
    hexp_J.mono fun y hy ↦ hy.trans <| by
      dsimp only [S_JW, Jfr]
      rw [Finset.sum_apply]
      rfl
  have hJW_diff : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y
        (J (φ y) (W y))) x :=
    hJ_sum_diff.congr_of_eventuallyEq
      (hexp_J'.mono fun y hy ↦ congrArg (TotalSpace.mk' F y) hy)
  have hcov_W : pullbackCovDeriv I I' φ W x u =
      ∑ i, (mvfderiv I (c i) x u • Ff i (φ x) +
        c i x • pullbackCovDeriv I I' φ (fun y ↦ Ff i (φ y)) x u) := by
    rw [pullbackCovDeriv_def]
    change (cov (W : Π y : M, ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y) x u :
        TangentSpace I' (φ x)) = _
    rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hW hSum_diff Filter.univ_mem hexp']
    dsimp only [S_W]
    rw [TauCeti.Manifold.covariantDerivative_sum cov.isCovariantDerivativeOnUniv (Set.mem_univ x)
        (fun i _ ↦ (hc_diff i).smul_section (hFf_pb_diff i))]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cov.isCovariantDerivativeOnUniv.leibniz (hFf_pb_diff i) (hc_diff i)]
    rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    dsimp only [fr]
    rw [← pullbackCovDeriv_def φ (fun y ↦ Ff i (φ y)) x u]
    exact add_comm _ _
  have hcov_JW : pullbackCovDeriv I I' φ (fun y ↦ J (φ y) (W y)) x u =
      ∑ i, (mvfderiv I (c i) x u • J (φ x) (Ff i (φ x)) +
        c i x • pullbackCovDeriv I I' φ (fun y ↦ J (φ y) (Ff i (φ y))) x u) := by
    rw [pullbackCovDeriv_def]
    change (cov (fun y ↦ (J (φ y) (W y) :
        ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y)) x u :
        TangentSpace I' (φ x)) = _
    rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        hJW_diff hJ_sum_diff Filter.univ_mem hexp_J']
    dsimp only [S_JW]
    rw [TauCeti.Manifold.covariantDerivative_sum cov.isCovariantDerivativeOnUniv (Set.mem_univ x)
        (fun i _ ↦ (hc_diff i).smul_section (hJFf_pb_diff i))]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cov.isCovariantDerivativeOnUniv.leibniz (hJFf_pb_diff i) (hc_diff i)]
    rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    dsimp only [Jfr]
    rw [← pullbackCovDeriv_def φ (fun y ↦ J (φ y) (Ff i (φ y))) x u]
    exact add_comm _ _
  rw [hcov_JW, hcov_W]
  change _ = J.toEndomorphism (φ x) (∑ i, _)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_add, map_smul, map_smul]
  congr 2
  have hφd := φ.contMDiff.mdifferentiable (by simp) x
  have hp1 := pullback_comp_apply (leviCivitaConnection I' N) φ hφd
    (J.mdifferentiableAt_apply (hFf_diff i)) u
  have hp2 := pullback_comp_apply (leviCivitaConnection I' N) φ hφd (hFf_diff i) u
  rw [pullbackCovDeriv_def, pullbackCovDeriv_def]
  change (cov (fun y ↦ J (φ y) (Ff i (φ y))) x u : TangentSpace I' (φ x)) =
    J (φ x) (cov (fun y ↦ Ff i (φ y)) x u : TangentSpace I' (φ x))
  exact hp1.trans ((leviCivita_apply_J_of_isKahler hK (hFf_diff i) _).trans
    (congrArg (J (φ x)) hp2.symm))

/-- Additivity of `pullbackCovDeriv` in the section argument. -/
theorem pullbackCovDeriv_add_sec {φ : C^∞⟮I, M; I', N⟯} {x : M}
    {V W : Π y : M, TangentSpace I' (φ y)}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (V y)) x)
    (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (W y)) x)
    (u : TangentSpace I x) :
    pullbackCovDeriv I I' φ (V + W) x u =
      pullbackCovDeriv I I' φ V x u + pullbackCovDeriv I I' φ W x u := by
  let _ : ContMDiffVectorBundle 1 F ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  rw [pullbackCovDeriv_def, pullbackCovDeriv_def, pullbackCovDeriv_def]
  exact congrArg (fun L ↦ L u)
    (((leviCivitaConnection I' N).pullback I φ).isCovariantDerivativeOnUniv.add hV hW)

/-- Negation of `pullbackCovDeriv` in the section argument. -/
theorem pullbackCovDeriv_neg_sec {φ : C^∞⟮I, M; I', N⟯} {x : M}
    {V : Π y : M, TangentSpace I' (φ y)}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (V y)) x)
    (u : TangentSpace I x) :
    pullbackCovDeriv I I' φ (-V) x u = -pullbackCovDeriv I I' φ V x u := by
  let _ : ContMDiffVectorBundle 1 F ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  rw [pullbackCovDeriv_def, pullbackCovDeriv_def]
  exact congrArg (fun L ↦ L u)
    (((leviCivitaConnection I' N).pullback I φ).isCovariantDerivativeOnUniv.neg hV)

/-- Subtraction of `pullbackCovDeriv` in the section argument. -/
theorem pullbackCovDeriv_sub_sec {φ : C^∞⟮I, M; I', N⟯} {x : M}
    {V W : Π y : M, TangentSpace I' (φ y)}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (V y)) x)
    (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (W y)) x)
    (u : TangentSpace I x) :
    pullbackCovDeriv I I' φ (V - W) x u =
      pullbackCovDeriv I I' φ V x u - pullbackCovDeriv I I' φ W x u := by
  let _ : ContMDiffVectorBundle 1 F ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  rw [pullbackCovDeriv_def, pullbackCovDeriv_def, pullbackCovDeriv_def]
  exact congrArg (fun L ↦ L u)
    (((leviCivitaConnection I' N).pullback I φ).isCovariantDerivativeOnUniv.sub hV hW)

/-- Constant scalar multiplication for `pullbackCovDeriv` in the section argument. -/
theorem pullbackCovDeriv_const_smul_sec {φ : C^∞⟮I, M; I', N⟯} {x : M}
    (c : ℝ) {V : Π y : M, TangentSpace I' (φ y)}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (V y)) x)
    (u : TangentSpace I x) :
    pullbackCovDeriv I I' φ (fun y ↦ c • V y) x u = c • pullbackCovDeriv I I' φ V x u := by
  let _ : ContMDiffVectorBundle 1 F ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  rw [pullbackCovDeriv_def, pullbackCovDeriv_def]
  exact congrArg (fun L ↦ L u)
    (((leviCivitaConnection I' N).pullback I φ).isCovariantDerivativeOnUniv.smul_const c hV)

/-- Congruence of `pullbackCovDeriv` on locally agreeing differentiable sections. -/
theorem pullbackCovDeriv_congr_of_eventuallyEq {φ : C^∞⟮I, M; I', N⟯} {x : M}
    {V W : Π y : M, TangentSpace I' (φ y)}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (V y)) x)
    (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (W y)) x)
    (hVW : V =ᶠ[𝓝 x] W) (u : TangentSpace I x) :
    pullbackCovDeriv I I' φ V x u = pullbackCovDeriv I I' φ W x u := by
  let _ : ContMDiffVectorBundle 1 F ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  rw [pullbackCovDeriv_def, pullbackCovDeriv_def]
  exact congrArg (fun L ↦ L u)
    (((leviCivitaConnection I' N).pullback I φ).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hV hW Filter.univ_mem hVW)

/-- Metric compatibility of `pullbackCovDeriv`: `u ⟪V, W⟫ = ⟪∇̄_u V, W⟫ + ⟪V, ∇̄_u W⟫`. -/
theorem mvfderiv_inner_pullback_eq {φ : C^∞⟮I, M; I', N⟯} {x : M}
    {V W : Π y : M, TangentSpace I' (φ y)}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (V y)) x)
    (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (W y)) x)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ inner ℝ (V y) (W y)) x u =
      inner ℝ (pullbackCovDeriv I I' φ V x u) (W x) +
        inner ℝ (V x) (pullbackCovDeriv I I' φ W x u) := by
  let _ : ContMDiffVectorBundle 1 F ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 F ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hm := (isMetricCompatible_leviCivitaConnection I').pullback φ
    (φ.contMDiff.mdifferentiable (by simp))
  rw [pullbackCovDeriv_def, pullbackCovDeriv_def]
  exact hm.mvfderiv_inner_eq (fun _ ↦ u) hV hW

section FiniteDimBase

variable [FiniteDimensional ℝ E]

/-- Additivity of `normalCovDeriv` in the section argument. -/
theorem normalCovDeriv_add_sec {φ : C^∞⟮I, M; I', N⟯} {x : M}
    {V W : Π y : M, TangentSpace I' (φ y)}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (V y)) x)
    (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (W y)) x)
    (u : TangentSpace I x) :
    normalCovDeriv I I' φ (V + W) x u =
      normalCovDeriv I I' φ V x u + normalCovDeriv I I' φ W x u := by
  rw [normalCovDeriv_def, normalCovDeriv_def, normalCovDeriv_def,
    pullbackCovDeriv_add_sec hV hW u, map_add]

/-- Subtraction of `normalCovDeriv` in the section argument. -/
theorem normalCovDeriv_sub_sec {φ : C^∞⟮I, M; I', N⟯} {x : M}
    {V W : Π y : M, TangentSpace I' (φ y)}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (V y)) x)
    (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (W y)) x)
    (u : TangentSpace I x) :
    normalCovDeriv I I' φ (V - W) x u =
      normalCovDeriv I I' φ V x u - normalCovDeriv I I' φ W x u := by
  rw [normalCovDeriv_def, normalCovDeriv_def, normalCovDeriv_def,
    pullbackCovDeriv_sub_sec hV hW u, map_sub]

/-- Constant scalar multiplication for `normalCovDeriv` in the section argument. -/
theorem normalCovDeriv_const_smul_sec {φ : C^∞⟮I, M; I', N⟯} {x : M}
    (c : ℝ) {V : Π y : M, TangentSpace I' (φ y)}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (V y)) x)
    (u : TangentSpace I x) :
    normalCovDeriv I I' φ (fun y ↦ c • V y) x u = c • normalCovDeriv I I' φ V x u := by
  rw [normalCovDeriv_def, normalCovDeriv_def, pullbackCovDeriv_const_smul_sec c hV u, map_smul]

section RiemannianBase

variable [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Metric compatibility of the normal connection `∇^⊥` on smooth normal sections along an
isometric immersion. -/
theorem mvfderiv_inner_normal_eq [I.Boundaryless] [T2Space M]
    {φ : C^∞⟮I, M; I', N⟯} (hφ : IsIsometricImmersion I I' ∞ φ) {x : M}
    {V W : Π y : M, TangentSpace I' (φ y)}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (V y)) x)
    (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (W y)) x)
    (hVn : ∀ᶠ y in 𝓝 x, V y ∈ (LinearMap.range (mfderiv I I' φ y).toLinearMap)ᗮ)
    (hWn : ∀ᶠ y in 𝓝 x, W y ∈ (LinearMap.range (mfderiv I I' φ y).toLinearMap)ᗮ)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ inner ℝ (V y) (W y)) x u =
      inner ℝ (normalCovDeriv I I' φ V x u) (W x) +
        inner ℝ (V x) (normalCovDeriv I I' φ W x u) := by
  have h1 : inner ℝ (mfderiv I I' φ x (immersionShapeOperator I I' φ x (V x) u)) (W x) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) hWn.self_of_nhds
  have h2 : inner ℝ (V x) (mfderiv I I' φ x (immersionShapeOperator I I' φ x (W x) u)) = 0 :=
    Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ _) hVn.self_of_nhds
  rw [mvfderiv_inner_pullback_eq hV hW u,
    pullback_leviCivitaConnection_normal_eq_weingarten hφ hV hVn u,
    pullback_leviCivitaConnection_normal_eq_weingarten hφ hW hWn u,
    inner_add_left, inner_neg_left, inner_add_right, inner_neg_right, h1, h2]
  ring

/-- Pairing `∇̄_u (dφ(V))` with `dφ(w)` recovers `⟪∇_u V, w⟫` (Gauss formula, Eq. (2.4)). -/
theorem inner_pullbackCovDeriv_mfderiv_eq_inner_leviCivita [I.Boundaryless] [T2Space M]
    {φ : C^∞⟮I, M; I', N⟯} (hφ : IsIsometricImmersion I I' 2 φ) {x : M}
    {V : Π y : M, TangentSpace I y} (hV : MDiffAt (T% V) x)
    (u w : TangentSpace I x) :
    inner ℝ (pullbackCovDeriv I I' φ (fun y ↦ mfderiv I I' φ y (V y)) x u) (mfderiv I I' φ x w) =
      inner ℝ (leviCivitaConnection I M V x u) w := by
  rw [pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm hφ hV u,
    inner_add_left, inner_manifoldSecondFundamentalForm_mfderiv_eq_zero, add_zero,
    hφ.inner_mfderiv x]

/-- Pairing `∇̄_u (dφ(V))` with a normal vector `ν` recovers `⟪σ(u, V x), ν⟫ = ⟪A_ν u, V x⟫`
(Equations (2.4) and (2.6)). -/
theorem inner_pullbackCovDeriv_mfderiv_normal_eq_sff [I.Boundaryless] [T2Space M]
    {φ : C^∞⟮I, M; I', N⟯} (hφ : IsIsometricImmersion I I' 2 φ) {x : M}
    {V : Π y : M, TangentSpace I y} (hV : MDiffAt (T% V) x)
    (u : TangentSpace I x) {ν : TangentSpace I' (φ x)}
    (hν : ν ∈ (LinearMap.range (mfderiv I I' φ x).toLinearMap)ᗮ) :
    inner ℝ (pullbackCovDeriv I I' φ (fun y ↦ mfderiv I I' φ y (V y)) x u) ν =
      inner ℝ (manifoldSecondFundamentalForm I I' φ x u (V x)) ν := by
  have h0 : inner ℝ (mfderiv I I' φ x ((leviCivitaConnection I M V x) u)) ν = 0 :=
    Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) hν
  rw [pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm hφ hV u,
    inner_add_left, h0, zero_add]

/-- Pairing `∇̄_u V` of a normal section `V` with `dφ(w)` equals `-⟪A_V u, w⟫` (Weingarten formula,
Eq. (2.5)). -/
theorem inner_pullbackCovDeriv_mfderiv_normal_eq [I.Boundaryless] [T2Space M]
    {φ : C^∞⟮I, M; I', N⟯} (hφ : IsIsometricImmersion I I' ∞ φ) {x : M}
    {V : Π y : M, TangentSpace I' (φ y)}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (V y)) x)
    (hVn : ∀ᶠ y in 𝓝 x, V y ∈ (LinearMap.range (mfderiv I I' φ y).toLinearMap)ᗮ)
    (u w : TangentSpace I x) :
    inner ℝ (pullbackCovDeriv I I' φ V x u) (mfderiv I I' φ x w) =
      -inner ℝ (immersionShapeOperator I I' φ x (V x) u) w := by
  rw [pullback_leviCivitaConnection_normal_eq_weingarten hφ hV hVn u, inner_add_left,
    inner_neg_left, hφ.inner_mfderiv x,
    inner_normalCovDeriv_mfderiv_eq_zero, add_zero]

/-- Pairing `∇̄_u V` of a normal section `V` with a normal vector `η` equals `⟪∇^⊥_u V, η⟫`
(Weingarten formula, Eq. (2.5)). -/
theorem inner_pullbackCovDeriv_normal_eq_normalCovDeriv [I.Boundaryless] [T2Space M]
    {φ : C^∞⟮I, M; I', N⟯} (hφ : IsIsometricImmersion I I' ∞ φ) {x : M}
    {V : Π y : M, TangentSpace I' (φ y)}
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (V y)) x)
    (hVn : ∀ᶠ y in 𝓝 x, V y ∈ (LinearMap.range (mfderiv I I' φ y).toLinearMap)ᗮ)
    (u : TangentSpace I x) {η : TangentSpace I' (φ x)}
    (hη : η ∈ (LinearMap.range (mfderiv I I' φ x).toLinearMap)ᗮ) :
    inner ℝ (pullbackCovDeriv I I' φ V x u) η =
      inner ℝ (normalCovDeriv I I' φ V x u) η := by
  have h0 : inner ℝ (mfderiv I I' φ x ((immersionShapeOperator I I' φ x (V x)) u)) η = 0 :=
    Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) hη
  rw [pullback_leviCivitaConnection_normal_eq_weingarten hφ hV hVn u, inner_add_left,
    inner_neg_left, h0, neg_zero, zero_add]

end RiemannianBase

end FiniteDimBase

end PullbackCalculus

/-! ### 2. Tangential and normal components of `J` (`\phi, \omega, B, C`) -/

section SubmanifoldAlmostComplex

section Defs
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]

variable (I I') in
/-- Normal component `\omega_x : T_x M \to T_{\varphi(x)} N` of `J` on an immersion
`\varphi : M \to N`, defined as `(d\varphi_x(T_x M))^\perp`-projection of
`J_{\varphi(x)} \circ d\varphi_x`. -/
def norAlmostComplex (φ : M → N) (J : TauCeti.SmoothAlmostComplexStructure I' N) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I' (φ x) :=
  (LinearMap.range (mfderiv I I' φ x).toLinearMap)ᗮ.starProjection.comp
    ((J.toEndomorphism (φ x)).comp (mfderiv I I' φ x))

variable (I I') in
/-- Normal component `C_x : T_{\varphi(x)} N \to T_{\varphi(x)} N` of `J` acting on vectors at
`\varphi(x)`, defined as `(d\varphi_x(T_x M))^\perp`-projection of `J_{\varphi(x)}`. -/
def norNorAlmostComplex (φ : M → N) (J : TauCeti.SmoothAlmostComplexStructure I' N) (x : M) :
    TangentSpace I' (φ x) →L[ℝ] TangentSpace I' (φ x) :=
  (LinearMap.range (mfderiv I I' φ x).toLinearMap)ᗮ.starProjection.comp (J.toEndomorphism (φ x))

theorem norAlmostComplex_def (φ : M → N) (J : TauCeti.SmoothAlmostComplexStructure I' N) (x : M) :
    norAlmostComplex I I' φ J x =
      (LinearMap.range (mfderiv I I' φ x).toLinearMap)ᗮ.starProjection.comp
        ((J.toEndomorphism (φ x)).comp (mfderiv I I' φ x)) := by rfl

theorem norNorAlmostComplex_def (φ : M → N) (J : TauCeti.SmoothAlmostComplexStructure I' N)
    (x : M) :
    norNorAlmostComplex I I' φ J x =
      (LinearMap.range (mfderiv I I' φ x).toLinearMap)ᗮ.starProjection.comp
        (J.toEndomorphism (φ x)) := by rfl

/-- `ω_x v` always lies in the normal space `(range (dφ_x))^\perp`. -/
theorem norAlmostComplex_mem_orthogonal (φ : M → N)
    (J : TauCeti.SmoothAlmostComplexStructure I' N) (x : M) (v : TangentSpace I x) :
    norAlmostComplex I I' φ J x v ∈ (LinearMap.range (mfderiv I I' φ x).toLinearMap)ᗮ := by
  rw [norAlmostComplex_def]
  exact Submodule.starProjection_apply_mem _ _

/-- Every normal vector `ω_x v` is orthogonal to `dφ_x w`. -/
@[simp]
theorem inner_norAlmostComplex_mfderiv_eq_zero (φ : M → N)
    (J : TauCeti.SmoothAlmostComplexStructure I' N) (x : M) (v w : TangentSpace I x) :
    inner ℝ (norAlmostComplex I I' φ J x v) (mfderiv I I' φ x w) = 0 := by
  rw [real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ w)
    (norAlmostComplex_mem_orthogonal φ J x v)

/-- `C_x ν` lies in the normal space `(range (dφ_x))^\perp`. -/
theorem norNorAlmostComplex_mem_orthogonal (φ : M → N)
    (J : TauCeti.SmoothAlmostComplexStructure I' N) (x : M) (ν : TangentSpace I' (φ x)) :
    norNorAlmostComplex I I' φ J x ν ∈ (LinearMap.range (mfderiv I I' φ x).toLinearMap)ᗮ := by
  rw [norNorAlmostComplex_def]
  exact Submodule.starProjection_apply_mem _ _

/-- Skew-adjointness of `C_x` on normal vectors. -/
theorem inner_norNorAlmostComplex_left (φ : M → N) {J : TauCeti.SmoothAlmostComplexStructure I' N}
    (hJ : J.IsRiemannianHermitian) (x : M) {ν₁ ν₂ : TangentSpace I' (φ x)}
    (hν₁ : ν₁ ∈ (LinearMap.range (mfderiv I I' φ x).toLinearMap)ᗮ)
    (hν₂ : ν₂ ∈ (LinearMap.range (mfderiv I I' φ x).toLinearMap)ᗮ) :
    inner ℝ (norNorAlmostComplex I I' φ J x ν₁) ν₂ =
      -inner ℝ ν₁ (norNorAlmostComplex I I' φ J x ν₂) := by
  rw [norNorAlmostComplex_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hν₂]
  calc inner ℝ (J.toEndomorphism (φ x) ν₁) ν₂
      = -inner ℝ ν₁ (J.toEndomorphism (φ x) ν₂) := hJ.inner_apply_left (φ x) ν₁ ν₂
    _ = -inner ℝ ((LinearMap.range (mfderiv I I' φ x).toLinearMap)ᗮ.starProjection ν₁)
          (J.toEndomorphism (φ x) ν₂) := by
        rw [Submodule.starProjection_eq_self_iff.mpr hν₁]
    _ = -inner ℝ ν₁ ((LinearMap.range (mfderiv I I' φ x).toLinearMap)ᗮ.starProjection
          (J.toEndomorphism (φ x) ν₂)) := by
        rw [Submodule.inner_starProjection_left_eq_right]

variable [FiniteDimensional ℝ F] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I I') in
/-- Tangential component `\phi_x : T_x M \to T_x M` of `J` on an immersion `\varphi : M \to N`,
defined as `d\varphi_x^* \circ J_{\varphi(x)} \circ d\varphi_x`. -/
def tanAlmostComplex (φ : M → N) (J : TauCeti.SmoothAlmostComplexStructure I' N) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  (mfderiv I I' φ x).adjoint.comp ((J.toEndomorphism (φ x)).comp (mfderiv I I' φ x))

variable (I I') in
/-- Tangential component `B_x : T_{\varphi(x)} N \to T_x M` of `J` acting on vectors at
`\varphi(x)`, defined as `d\varphi_x^* \circ J_{\varphi(x)}`. -/
def norTanAlmostComplex (φ : M → N) (J : TauCeti.SmoothAlmostComplexStructure I' N) (x : M) :
    TangentSpace I' (φ x) →L[ℝ] TangentSpace I x :=
  (mfderiv I I' φ x).adjoint.comp (J.toEndomorphism (φ x))

theorem tanAlmostComplex_def (φ : M → N) (J : TauCeti.SmoothAlmostComplexStructure I' N) (x : M) :
    tanAlmostComplex I I' φ J x =
      (mfderiv I I' φ x).adjoint.comp ((J.toEndomorphism (φ x)).comp (mfderiv I I' φ x)) := by
  rfl

theorem norTanAlmostComplex_def (φ : M → N) (J : TauCeti.SmoothAlmostComplexStructure I' N)
    (x : M) :
    norTanAlmostComplex I I' φ J x = (mfderiv I I' φ x).adjoint.comp (J.toEndomorphism (φ x)) := by
  rfl

/-- For an isometric immersion `φ`, `(dφ_x)^* (dφ_x v) = v`. -/
theorem mfderiv_adjoint_mfderiv {r : ℕ∞ω} {φ : M → N} (hφ : IsIsometricImmersion I I' r φ)
    (x : M) (v : TangentSpace I x) :
    (mfderiv I I' φ x).adjoint (mfderiv I I' φ x v) = v := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, hφ.inner_mfderiv]

/-- For an isometric immersion `φ`, `dφ_x ((dφ_x)^* w)` is the orthogonal projection of `w` onto
`range(dφ_x)`. -/
theorem mfderiv_comp_adjoint {r : ℕ∞ω} {φ : M → N} (hφ : IsIsometricImmersion I I' r φ)
    (x : M) (w : TangentSpace I' (φ x)) :
    mfderiv I I' φ x ((mfderiv I I' φ x).adjoint w) =
      (LinearMap.range (mfderiv I I' φ x).toLinearMap).starProjection w := by
  refine (Submodule.eq_starProjection_of_mem_orthogonal
    (K := LinearMap.range (mfderiv I I' φ x).toLinearMap)
    (LinearMap.mem_range_self _ _) ?_).symm
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨v, rfl⟩
  change inner ℝ (mfderiv I I' φ x v) (w - mfderiv I I' φ x ((mfderiv I I' φ x).adjoint w)) = 0
  rw [inner_sub_right, hφ.inner_mfderiv x, ContinuousLinearMap.adjoint_inner_right, sub_self]

/-- For an isometric immersion `φ`, `(range (dφ_x))ᗮ.starProjection w = w - dφ_x ((dφ_x)^* w)`. -/
theorem starProjection_orthogonal_eq_sub_mfderiv_adjoint {r : ℕ∞ω} {φ : M → N}
    (hφ : IsIsometricImmersion I I' r φ) (x : M) (w : TangentSpace I' (φ x)) :
    (LinearMap.range (mfderiv I I' φ x).toLinearMap)ᗮ.starProjection w =
      w - mfderiv I I' φ x ((mfderiv I I' φ x).adjoint w) := by
  rw [mfderiv_comp_adjoint hφ x w, Submodule.starProjection_orthogonal_val]

/-- **Equation (2.7)**: `J(dφ_x v) = dφ_x(φ_x v) + ω_x v` for an isometric immersion `φ`. -/
theorem mfderiv_tanAlmostComplex_add_norAlmostComplex {r : ℕ∞ω} {φ : M → N}
    (hφ : IsIsometricImmersion I I' r φ) (J : TauCeti.SmoothAlmostComplexStructure I' N) (x : M)
    (v : TangentSpace I x) :
    mfderiv I I' φ x (tanAlmostComplex I I' φ J x v) + norAlmostComplex I I' φ J x v =
      J (φ x) (mfderiv I I' φ x v) := by
  rw [tanAlmostComplex_def, norAlmostComplex_def]
  simp only [ContinuousLinearMap.comp_apply]
  rw [mfderiv_comp_adjoint hφ]
  let K := LinearMap.range (mfderiv I I' φ x).toLinearMap
  exact K.starProjection_add_starProjection_orthogonal _

/-- `⟪φ_x u, v⟫ = ⟪J(dφ_x u), dφ_x v⟫`. -/
theorem inner_tanAlmostComplex_eq_inner_J (φ : M → N)
    (J : TauCeti.SmoothAlmostComplexStructure I' N) (x : M) (u v : TangentSpace I x) :
    inner ℝ (tanAlmostComplex I I' φ J x u) v =
      inner ℝ (J (φ x) (mfderiv I I' φ x u)) (mfderiv I I' φ x v) := by
  rw [tanAlmostComplex_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left]

/-- For an isometric immersion `φ`, `⟪dφ_x (φ_x u), dφ_x v⟫ = ⟪φ_x u, v⟫`. -/
theorem inner_mfderiv_tanAlmostComplex_eq {r : ℕ∞ω} {φ : M → N}
    (hφ : IsIsometricImmersion I I' r φ) (J : TauCeti.SmoothAlmostComplexStructure I' N) (x : M)
    (u v : TangentSpace I x) :
    inner ℝ (mfderiv I I' φ x (tanAlmostComplex I I' φ J x u)) (mfderiv I I' φ x v) =
      inner ℝ (tanAlmostComplex I I' φ J x u) v :=
  hφ.inner_mfderiv x _ _

/-- **Equation (2.8)**: `J(ν) = dφ_x(B_x ν) + C_x ν` for an isometric immersion `φ`. -/
theorem mfderiv_norTanAlmostComplex_add_norNorAlmostComplex {r : ℕ∞ω} {φ : M → N}
    (hφ : IsIsometricImmersion I I' r φ) (J : TauCeti.SmoothAlmostComplexStructure I' N) (x : M)
    (ν : TangentSpace I' (φ x)) :
    mfderiv I I' φ x (norTanAlmostComplex I I' φ J x ν) + norNorAlmostComplex I I' φ J x ν =
      J (φ x) ν := by
  rw [norTanAlmostComplex_def, norNorAlmostComplex_def]
  simp only [ContinuousLinearMap.comp_apply]
  rw [mfderiv_comp_adjoint hφ]
  let K := LinearMap.range (mfderiv I I' φ x).toLinearMap
  exact K.starProjection_add_starProjection_orthogonal _

/-- **Repaired Equation (2.9)**: `\phi_x` is skew-adjoint, `⟪\phi_x u, v⟫ = -⟪u, \phi_x v⟫`. -/
theorem inner_tanAlmostComplex_left (φ : M → N) {J : TauCeti.SmoothAlmostComplexStructure I' N}
    (hJ : J.IsRiemannianHermitian) (x : M) (u v : TangentSpace I x) :
    inner ℝ (tanAlmostComplex I I' φ J x u) v =
      -inner ℝ u (tanAlmostComplex I I' φ J x v) := by
  calc inner ℝ (tanAlmostComplex I I' φ J x u) v
      = inner ℝ (J (φ x) (mfderiv I I' φ x u)) (mfderiv I I' φ x v) :=
        inner_tanAlmostComplex_eq_inner_J φ J x u v
    _ = -inner ℝ (mfderiv I I' φ x u) (J (φ x) (mfderiv I I' φ x v)) :=
        hJ.inner_apply_left (φ x) (mfderiv I I' φ x u) (mfderiv I I' φ x v)
    _ = -inner ℝ (J (φ x) (mfderiv I I' φ x v)) (mfderiv I I' φ x u) := by
        rw [real_inner_comm]
    _ = -inner ℝ (tanAlmostComplex I I' φ J x v) u := by
        rw [← inner_tanAlmostComplex_eq_inner_J]
    _ = -inner ℝ u (tanAlmostComplex I I' φ J x v) := by
        rw [real_inner_comm]

/-- Symmetric skew-adjointness form of `\phi_x`: `⟪u, \phi_x v⟫ = -⟪\phi_x u, v⟫`. -/
theorem inner_tanAlmostComplex_right (φ : M → N) {J : TauCeti.SmoothAlmostComplexStructure I' N}
    (hJ : J.IsRiemannianHermitian) (x : M) (u v : TangentSpace I x) :
    inner ℝ u (tanAlmostComplex I I' φ J x v) =
      -inner ℝ (tanAlmostComplex I I' φ J x u) v := by
  linarith [inner_tanAlmostComplex_left φ hJ x u v]

/-- Pairing `ω_x u` with a normal vector `ν` gives `-⟪u, B_x ν⟫`. -/
theorem inner_norAlmostComplex_eq_neg_inner_norTanAlmostComplex (φ : M → N)
    {J : TauCeti.SmoothAlmostComplexStructure I' N} (hJ : J.IsRiemannianHermitian) (x : M)
    (u : TangentSpace I x) {ν : TangentSpace I' (φ x)}
    (hν : ν ∈ (LinearMap.range (mfderiv I I' φ x).toLinearMap)ᗮ) :
    inner ℝ (norAlmostComplex I I' φ J x u) ν =
      -inner ℝ u (norTanAlmostComplex I I' φ J x ν) := by
  rw [norAlmostComplex_def, norTanAlmostComplex_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hν,
    ContinuousLinearMap.adjoint_inner_right]
  exact hJ.inner_apply_left (φ x) (mfderiv I I' φ x u) ν

/-- Tangential identity from `J² = -I`: `\phi² u + B(\omega u) = -u`. -/
theorem tanAlmostComplex_sq_add_norTanAlmostComplex_norAlmostComplex {r : ℕ∞ω} {φ : M → N}
    (hφ : IsIsometricImmersion I I' r φ) (J : TauCeti.SmoothAlmostComplexStructure I' N) (x : M)
    (u : TangentSpace I x) :
    tanAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x u) +
        norTanAlmostComplex I I' φ J x (norAlmostComplex I I' φ J x u) =
      -u := by
  have h1 := congrArg (fun v ↦ J (φ x) v) (mfderiv_tanAlmostComplex_add_norAlmostComplex hφ J x u)
  have hmap : J (φ x) (mfderiv I I' φ x (tanAlmostComplex I I' φ J x u) +
      norAlmostComplex I I' φ J x u) =
      J (φ x) (mfderiv I I' φ x (tanAlmostComplex I I' φ J x u)) +
      J (φ x) (norAlmostComplex I I' φ J x u) :=
    (J.toEndomorphism (φ x)).map_add _ _
  rw [hmap, J.apply_apply] at h1
  have hadj := congrArg (mfderiv I I' φ x).adjoint h1
  rw [map_add, map_neg, mfderiv_adjoint_mfderiv hφ] at hadj
  exact hadj

/-- Normal identity from `J² = -I`: `\omega(\phi u) + C(\omega u) = 0`. -/
theorem norAlmostComplex_tanAlmostComplex_add_norNorAlmostComplex_norAlmostComplex
    {r : ℕ∞ω} {φ : M → N} (hφ : IsIsometricImmersion I I' r φ)
    (J : TauCeti.SmoothAlmostComplexStructure I' N) (x : M) (u : TangentSpace I x) :
    norAlmostComplex I I' φ J x (tanAlmostComplex I I' φ J x u) +
        norNorAlmostComplex I I' φ J x (norAlmostComplex I I' φ J x u) =
      0 := by
  have h1 := congrArg (fun v ↦ J (φ x) v) (mfderiv_tanAlmostComplex_add_norAlmostComplex hφ J x u)
  have hmap : J (φ x) (mfderiv I I' φ x (tanAlmostComplex I I' φ J x u) +
      norAlmostComplex I I' φ J x u) =
      J (φ x) (mfderiv I I' φ x (tanAlmostComplex I I' φ J x u)) +
      J (φ x) (norAlmostComplex I I' φ J x u) :=
    (J.toEndomorphism (φ x)).map_add _ _
  rw [hmap, J.apply_apply] at h1
  have hproj := congrArg (LinearMap.range (mfderiv I I' φ x).toLinearMap)ᗮ.starProjection h1
  have hz : (LinearMap.range (mfderiv I I' φ x).toLinearMap)ᗮ.starProjection
      (mfderiv I I' φ x u) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self _ _)
  rw [map_add, map_neg, hz, neg_zero] at hproj
  exact hproj

end Defs

section RegularityMap

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- Pushing forward a `C^n` vector field `W` along a `C^∞` map `φ` gives a `C^n` section
`y ↦ dφ_y (W y)` of `φ^* TN`. -/
theorem contMDiffAt_mfderiv_apply {n : ℕ∞}
    {φ : C^∞⟮I, M; I', N⟯} {x : M} {W : Π y : M, TangentSpace I y}
    (hW : CMDiffAt (n : ℕ∞ω) (T% W) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, F)) (n : ℕ∞ω)
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y
        (mfderiv I I' φ y (W y))) x := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have hle : (n : ℕ∞ω) + 1 ≤ ∞ := by
    rw [← WithTop.coe_one, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr le_top
  have hn_le : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have htan : ContMDiffAt I I'.tangent (n : ℕ∞ω)
      (fun y ↦ tangentMap I I' φ (W y : TangentBundle I M)) x :=
    ((φ.contMDiff.contMDiffAt).contMDiffAt_tangentMap (m := (n : ℕ∞ω)) hle).comp x hW
  exact (Bundle.Pullback.contMDiffAt_iff φ (φ.contMDiff.contMDiffAt.of_le hn_le)).mpr
    ⟨contMDiffAt_id, htan⟩

/-- Pushing forward a differentiable vector field `W` along a `C^∞` map `φ` yields a
differentiable section `y ↦ dφ_y (W y)` of `φ^* TN`. -/
theorem mdifferentiableAt_mfderiv_apply {φ : C^∞⟮I, M; I', N⟯} {x : M}
    {W : Π y : M, TangentSpace I y} (hW : MDiffAt (T% W) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y
        (mfderiv I I' φ y (W y))) x := by
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  have htan : MDifferentiableAt I I'.tangent
      (fun y ↦ tangentMap I I' φ (W y : TangentBundle I M)) x :=
    (((φ.contMDiff.contMDiffAt).contMDiffAt_tangentMap (m := (1 : ℕ∞))
      (by norm_num)).mdifferentiableAt (by simp)).comp x hW
  let s : Π y : M, ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y :=
    fun y ↦ mfderiv I I' φ y (W y)
  rw [mdifferentiableAt_section (IB := I) (F := F)
    (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) (s := s)]
  exact ((mdifferentiableAt_totalSpace I'
    (fun y ↦ tangentMap I I' φ (W y : TangentBundle I M))).mp htan).2

variable
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I' ∞ F (fun y : N ↦ TangentSpace I' y)]

/-- Regularity of `y ↦ B_y (W y)` for a `C^n` section `W` of `φ^* TN`. -/
theorem contMDiffAt_norTanAlmostComplex_apply {n : ℕ∞}
    {φ : C^∞⟮I, M; I', N⟯} (J : TauCeti.SmoothAlmostComplexStructure I' N) {x : M}
    {W : Π y : M, TangentSpace I' (φ y)}
    (hW : ContMDiffAt I (I.prod 𝓘(ℝ, F)) (n : ℕ∞ω)
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (W y)) x) :
    CMDiffAt (n : ℕ∞ω) (T% (fun y ↦ norTanAlmostComplex I I' φ J y (W y))) x := by
  have hn_le : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hn1_le : (n : ℕ∞ω) + 1 ≤ ∞ := by
    rw [← WithTop.coe_one, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr le_top
  have : IsManifold I ((n : ℕ∞ω) + 1) M := IsManifold.of_le hn1_le
  have : IsContMDiffRiemannianBundle I (n : ℕ∞ω) E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le hn_le
  have : IsContMDiffRiemannianBundle I' (n : ℕ∞ω) F (fun z : N ↦ TangentSpace I' z) :=
    IsContMDiffRiemannianBundle.of_le hn_le
  have hW_tot : ContMDiffAt I (I'.prod 𝓘(ℝ, F)) (n : ℕ∞ω)
      (fun y ↦ TotalSpace.mk' F (φ y) (W y)) x :=
    ((Bundle.Pullback.contMDiffAt_iff φ (φ.contMDiff.contMDiffAt.of_le hn_le)).mp hW).2
  have hJW : ContMDiffAt I (I'.prod 𝓘(ℝ, F)) (n : ℕ∞ω)
      (fun y ↦ TotalSpace.mk' F (φ y) (J (φ y) (W y))) x :=
    ((J.toEndomorphism.contMDiff.of_le hn_le).comp
      (φ.contMDiff.of_le hn_le) x).clm_bundle_apply hW_tot
  exact (φ.contMDiff.contMDiffAt.of_le hn1_le).mfderiv_adjoint_apply hJW

/-- Regularity of `y ↦ φ_y (V y)` for a `C^n` vector field `V` on `M`. -/
theorem contMDiffAt_tanAlmostComplex_apply {n : ℕ∞}
    {φ : C^∞⟮I, M; I', N⟯} (J : TauCeti.SmoothAlmostComplexStructure I' N) {x : M}
    {V : Π y : M, TangentSpace I y} (hV : CMDiffAt (n : ℕ∞ω) (T% V) x) :
    CMDiffAt (n : ℕ∞ω) (T% (fun y ↦ tanAlmostComplex I I' φ J y (V y))) x :=
  contMDiffAt_norTanAlmostComplex_apply J (contMDiffAt_mfderiv_apply (φ := φ) hV)

/-- Regularity of `y ↦ C_y (W y)` for a `C^n` section `W` of `φ^* TN` along an isometric
immersion `φ`. -/
theorem contMDiffAt_norNorAlmostComplex_apply {n : ℕ∞}
    {φ : C^∞⟮I, M; I', N⟯} (hφ : IsIsometricImmersion I I' ∞ φ)
    (J : TauCeti.SmoothAlmostComplexStructure I' N) {x : M}
    {W : Π y : M, TangentSpace I' (φ y)}
    (hW : ContMDiffAt I (I.prod 𝓘(ℝ, F)) (n : ℕ∞ω)
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y (W y)) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, F)) (n : ℕ∞ω)
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y
        (norNorAlmostComplex I I' φ J y (W y))) x := by
  have hn_le : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hW_tot : ContMDiffAt I (I'.prod 𝓘(ℝ, F)) (n : ℕ∞ω)
      (fun y ↦ TotalSpace.mk' F (φ y) (W y)) x :=
    ((Bundle.Pullback.contMDiffAt_iff φ (φ.contMDiff.contMDiffAt.of_le hn_le)).mp hW).2
  have hJW_tot : ContMDiffAt I (I'.prod 𝓘(ℝ, F)) (n : ℕ∞ω)
      (fun y ↦ TotalSpace.mk' F (φ y) (J (φ y) (W y))) x :=
    ((J.toEndomorphism.contMDiff.of_le hn_le).comp
      (φ.contMDiff.of_le hn_le) x).clm_bundle_apply hW_tot
  have hJW : ContMDiffAt I (I.prod 𝓘(ℝ, F)) (n : ℕ∞ω)
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y
        (J (φ y) (W y))) x :=
    (Bundle.Pullback.contMDiffAt_iff φ (φ.contMDiff.contMDiffAt.of_le hn_le)).mpr
      ⟨contMDiffAt_id, hJW_tot⟩
  have hdφB : ContMDiffAt I (I.prod 𝓘(ℝ, F)) (n : ℕ∞ω)
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y
        (mfderiv I I' φ y (norTanAlmostComplex I I' φ J y (W y)))) x :=
    contMDiffAt_mfderiv_apply (φ := φ) (contMDiffAt_norTanAlmostComplex_apply J hW)
  refine (hJW.sub_section hdφB).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  apply congrArg (TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y)
  exact eq_sub_of_add_eq' (mfderiv_norTanAlmostComplex_add_norNorAlmostComplex hφ J y (W y))

/-- Regularity of `y ↦ ω_y (V y)` for a `C^n` vector field `V` on `M` along an isometric
immersion `φ`. -/
theorem contMDiffAt_norAlmostComplex_apply {n : ℕ∞}
    {φ : C^∞⟮I, M; I', N⟯} (hφ : IsIsometricImmersion I I' ∞ φ)
    (J : TauCeti.SmoothAlmostComplexStructure I' N) {x : M}
    {V : Π y : M, TangentSpace I y} (hV : CMDiffAt (n : ℕ∞ω) (T% V) x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, F)) (n : ℕ∞ω)
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y
        (norAlmostComplex I I' φ J y (V y))) x :=
  contMDiffAt_norNorAlmostComplex_apply hφ J (contMDiffAt_mfderiv_apply (φ := φ) hV)

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I' ∞ F (fun y : N ↦ TangentSpace I' y)] in
/-- Differentiability of `y ↦ ω_y (V y)` for a differentiable vector field `V` on `M` along an
isometric immersion `φ` whose tangential part `y ↦ φ_y (V y)` is also differentiable at `x`. -/
theorem mdifferentiableAt_norAlmostComplex_apply
    {φ : C^∞⟮I, M; I', N⟯} (hφ : IsIsometricImmersion I I' ∞ φ)
    (J : TauCeti.SmoothAlmostComplexStructure I' N) {x : M}
    {V : Π y : M, TangentSpace I y} (hV : MDiffAt (T% V) x)
    (hφV : MDiffAt (T% (fun y ↦ tanAlmostComplex I I' φ J y (V y))) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y
        (norAlmostComplex I I' φ J y (V y))) x := by
  have hdφV := mdifferentiableAt_mfderiv_apply (φ := φ) hV
  have hdφφV := mdifferentiableAt_mfderiv_apply (φ := φ) hφV
  have hJ_tot : MDifferentiableAt I (I'.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (φ y) (J (φ y) (mfderiv I I' φ y (V y)))) x := by
    have hV_tot : MDifferentiableAt I (I'.prod 𝓘(ℝ, F))
        (fun y ↦ TotalSpace.mk' F (φ y) (mfderiv I I' φ y (V y))) x := by
      have hsec := (mdifferentiableAt_section (IB := I) (F := F)
        (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _))
        (s := fun y ↦ mfderiv I I' φ y (V y))).mp hdφV
      exact (mdifferentiableAt_totalSpace I' _).mpr
        ⟨(φ.contMDiff x).mdifferentiableAt (by simp), hsec⟩
    have hJm : MDifferentiableAt I (I'.prod 𝓘(ℝ, F →L[ℝ] F))
        (fun y ↦ TotalSpace.mk' (F →L[ℝ] F)
          (E := fun z : N ↦ TangentSpace I' z →L[ℝ] TangentSpace I' z)
          (φ y) (J.toEndomorphism (φ y))) x :=
      ((J.toEndomorphism.contMDiff.comp φ.contMDiff) x).mdifferentiableAt (by simp)
    exact hJm.clm_bundle_apply hV_tot
  have hJ_pb : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y
        (J (φ y) (mfderiv I I' φ y (V y)))) x := by
    rw [mdifferentiableAt_section (IB := I) (F := F)
      (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _))
      (s := fun y ↦ J (φ y) (mfderiv I I' φ y (V y)))]
    exact ((mdifferentiableAt_totalSpace I' _).mp hJ_tot).2
  have hsub : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y
        (J (φ y) (mfderiv I I' φ y (V y)) -
          mfderiv I I' φ y (tanAlmostComplex I I' φ J y (V y)))) x := by
    let s₁ : Π y : M, ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y :=
      fun y ↦ J (φ y) (mfderiv I I' φ y (V y))
    let s₂ : Π y : M, ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y :=
      fun y ↦ mfderiv I I' φ y (tanAlmostComplex I I' φ J y (V y))
    let e := trivializationAt F ((φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) x
    have h1 := (mdifferentiableAt_section (IB := I) (F := F)
      (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) (s := s₁)).mp hJ_pb
    have h2 := (mdifferentiableAt_section (IB := I) (F := F)
      (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) (s := s₂)).mp hdφφV
    have hsub' : MDiffAt (fun b ↦ (e ⟨b, s₁ b - s₂ b⟩).2) x := by
      refine (h1.sub h2).congr_of_eventuallyEq ?_
      filter_upwards
        [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)] with y hy
      exact (e.linear ℝ hy).map_sub (s₁ y) (s₂ y)
    exact (mdifferentiableAt_section (IB := I) (F := F)
      (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) (s := fun y ↦ s₁ y - s₂ y)).mpr hsub'
  refine hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  apply congrArg (TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace I' : N → Type _)) y)
  exact eq_sub_of_add_eq' (mfderiv_tanAlmostComplex_add_norAlmostComplex hφ J y (V y))

end RegularityMap

end SubmanifoldAlmostComplex

end Papers.arxiv_2309_07603

end
