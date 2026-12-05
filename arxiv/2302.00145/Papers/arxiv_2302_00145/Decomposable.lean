module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Cavalheiro, Alexandre Santana, João
   Cossich, Victor Ayala, "Controllability of discrete-time linear systems on solvable Lie
   groups", arXiv:2302.00145, https://arxiv.org/abs/2302.00145. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00145.SolvableQuotient

import TauCeti.Algebra.Lie.Solvable.Derived
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Exponential.ProductChart

/-!
# Dynamical Decomposition of Connected Solvable Lie Groups

This module formalizes `Proposition decomposable` (`main.tex:222-239`) of Cavalheiro, Santana,
Cossich, and Ayala, *Controllability of discrete-time linear systems on solvable Lie groups*
(`arXiv:2302.00145v6`):

* Local open-neighborhood product inclusion `G⁺⁰ G⁻ ∈ 𝓝 1` via the inverse function theorem
  (`centerUnstable_mul_stable_mem_nhds_one`);
* Global dynamical decompositions `G = G⁺⁰ G⁻` (`decomposable_centerUnstable_mul_stable`) and
  `G = G⁻⁰ G⁺` (`decomposable_centerStable_mul_unstable`) for any continuous automorphism
  `φ : G ≃ₜ* G` of a connected finite-dimensional solvable real Lie group `G`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2302_00145

open Filter
open scoped ContDiff Manifold Pointwise Topology

universe u

section DynamicalDecomposition

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private theorem centerUnstable_mul_stable_mem_nhds_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] (φ : G ≃ₜ* G) :
    (centerUnstableSubgroup I φ : Set G) * (stableSubgroup I φ : Set G) ∈ 𝓝 (1 : G) := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
  let ξ := lieAut I φ
  let u := ξ.unstableSubalgebra.toSubmodule
  let c := ξ.centerSubalgebra.toSubmodule
  let s := ξ.stableSubalgebra.toSubmodule
  have hucs : IsCompl (u ⊔ c) s := by
    have h1 := LieEquiv.isCompl_centerUnstable_stable ξ
    rw [(LieEquiv.centerUnstableSubalgebra_eq_sup ξ).1] at h1; exact h1
  have huc_disj : Disjoint u c := (LieEquiv.centerUnstableSubalgebra_eq_sup ξ).2
  let eG := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I) (G := G)
  let sumLin : ((u × c) × s) →ₗ[ℝ] LeftInvariantDerivation I G :=
    { toFun := fun w ↦ (w.1.1 : _) + (w.1.2 : _) + (w.2 : _)
      map_add' := fun a b ↦ by simp; abel
      map_smul' := fun r a ↦ by simp [smul_add] }
  have hsum_bij : Function.Bijective sumLin := by
    have hinj : Function.Injective sumLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨⟨x, y⟩, z⟩ hw
      rw [LinearMap.mem_ker] at hw
      dsimp only [sumLin, LinearMap.coe_mk, AddHom.coe_mk] at hw
      have hz0 : (z : LeftInvariantDerivation I G) = 0 := by
        have hmem1 : (x : LeftInvariantDerivation I G) + (y : LeftInvariantDerivation I G) ∈
            u ⊔ c := Submodule.add_mem_sup x.2 y.2
        have hmem2 : (x : LeftInvariantDerivation I G) + (y : LeftInvariantDerivation I G) ∈
            s := by
          rw [eq_neg_of_add_eq_zero_left hw]; exact s.neg_mem z.2
        have hbot : (x : LeftInvariantDerivation I G) + (y : LeftInvariantDerivation I G) = 0 :=
          (Submodule.mem_bot ℝ).mp (hucs.disjoint.le_bot ⟨hmem1, hmem2⟩)
        rw [hbot, zero_add] at hw; exact hw
      have hxy : (x : LeftInvariantDerivation I G) + (y : LeftInvariantDerivation I G) = 0 := by
        simpa [hz0] using hw
      have hx0 : (x : LeftInvariantDerivation I G) = 0 :=
        (Submodule.mem_bot ℝ).mp (huc_disj.le_bot
          ⟨x.2, by rw [eq_neg_of_add_eq_zero_left hxy]; exact c.neg_mem y.2⟩)
      have hy0 : (y : LeftInvariantDerivation I G) = 0 := by simpa [hx0] using hxy
      exact Prod.ext (Prod.ext (Subtype.ext hx0) (Subtype.ext hy0)) (Subtype.ext hz0)
    refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj⟩
    have h1 := Submodule.finrank_add_eq_of_isCompl hucs
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq u c
    rw [huc_disj.eq_bot, finrank_bot, add_zero] at h2
    simp only [Module.finrank_prod]; omega
  let eLin : ((u × c) × s) ≃L[ℝ] E :=
    ((LinearEquiv.ofBijective sumLin hsum_bij).trans eG.toLinearEquiv).toContinuousLinearEquiv
  let L1 : E →L[ℝ] (u × c) :=
    (ContinuousLinearMap.fst ℝ (u × c) s).comp eLin.symm.toContinuousLinearMap
  let L2 : E →L[ℝ] (s × (⊥ : Submodule ℝ (LeftInvariantDerivation I G))) :=
    ((ContinuousLinearMap.snd ℝ (u × c) s).comp eLin.symm.toContinuousLinearMap).prod
      (0 : E →L[ℝ] (⊥ : Submodule ℝ (LeftInvariantDerivation I G)))
  let f1 : E → G := fun e ↦ Submodule.lieExpMulLieExp (I := I) (G := G) u c (L1 e)
  let f2 : E → G := fun e ↦
    Submodule.lieExpMulLieExp (I := I) (G := G) s (⊥ : Submodule ℝ (LeftInvariantDerivation I G))
      (L2 e)
  let f : E → G := fun e ↦ f1 e * f2 e
  have hf1_0 : f1 0 = 1 := by simp [f1, L1]
  have hf2_0 : f2 0 = 1 := by simp [f2, L2]
  have hf_zero : f 0 = 1 := by simp [f, hf1_0, hf2_0]
  have hf1_smooth : ContMDiff 𝓘(ℝ, E) I ∞ f1 :=
    (Submodule.contMDiff_lieExpMulLieExp (I := I) (G := G) u c).comp L1.contDiff.contMDiff
  have hf2_smooth : ContMDiff 𝓘(ℝ, E) I ∞ f2 :=
    (Submodule.contMDiff_lieExpMulLieExp (I := I) (G := G) s _).comp L2.contDiff.contMDiff
  have hf_smooth : ContMDiff 𝓘(ℝ, E) I ∞ f := hf1_smooth.mul hf2_smooth
  let eDeriv : TangentSpace 𝓘(ℝ, E) (0 : E) ≃L[ℝ] TangentSpace I (f 0) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E)).trans
      ((groupLieAlgebraEquivModelVectorSpace (I := I) (G := G)).symm.toContinuousLinearEquiv.trans
        (tangentSpaceCast I (1 : G) (f 0)))
  have hmf : HasMFDerivAt 𝓘(ℝ, E) I f (0 : E)
      (eDeriv : TangentSpace 𝓘(ℝ, E) (0 : E) →L[ℝ] TangentSpace I (f 0)) := by
    refine (hf_smooth.mdifferentiableAt (x := (0 : E)) (by simp)).hasMFDerivAt.congr_mfderiv ?_
    apply ContinuousLinearMap.ext; intro v; rw [ContinuousLinearEquiv.coe_coe]
    let e₀ : E := NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E) v
    have h1_chain := mfderiv_comp (0 : E)
      ((Submodule.contMDiff_lieExpMulLieExp (I := I) (G := G) u c).mdifferentiableAt
        (x := L1 0) (by simp))
      (L1.contDiff.contMDiff.mdifferentiableAt (x := (0 : E)) (n := ∞) (by simp))
    have h2_chain := mfderiv_comp (0 : E)
      ((Submodule.contMDiff_lieExpMulLieExp (I := I) (G := G) s _).mdifferentiableAt
        (x := L2 0) (by simp))
      (L2.contDiff.contMDiff.mdifferentiableAt (x := (0 : E)) (n := ∞) (by simp))
    have hL1_apply : NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : u × c)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, u × c) L1 (0 : E) v) = L1 e₀ := by
      rw [(L1.hasMFDerivAt (x := (0 : E))).mfderiv]
      exact (NormedSpace.fromTangentSpace_apply (0 : u × c) _).trans
        (congrArg L1 (NormedSpace.fromTangentSpace_apply (0 : E) v).symm)
    have hL2_apply : NormedSpace.fromTangentSpace (𝕜 := ℝ)
        (0 : s × (⊥ : Submodule ℝ (LeftInvariantDerivation I G)))
        (mfderiv 𝓘(ℝ, E)
          𝓘(ℝ, s × (⊥ : Submodule ℝ (LeftInvariantDerivation I G))) L2 (0 : E) v) =
        L2 e₀ := by
      rw [(L2.hasMFDerivAt (x := (0 : E))).mfderiv]
      exact (NormedSpace.fromTangentSpace_apply
          (0 : s × (⊥ : Submodule ℝ (LeftInvariantDerivation I G))) _).trans
        (congrArg L2 (NormedSpace.fromTangentSpace_apply (0 : E) v).symm)
    have h1_coord : groupLieAlgebraEquivModelVectorSpace (I := I) (G := G)
        ((tangentSpaceCast I (1 : G) (f1 0)).symm (mfderiv 𝓘(ℝ, E) I f1 (0 : E) v)) =
        eG (((L1 e₀).1 : LeftInvariantDerivation I G) +
          ((L1 e₀).2 : LeftInvariantDerivation I G)) := by
      have h0 : L1 0 = 0 := map_zero L1
      have hc := DFunLike.congr_fun h1_chain v
      change mfderiv 𝓘(ℝ, E) I f1 (0 : E) v =
        mfderiv 𝓘(ℝ, u × c) I (Submodule.lieExpMulLieExp (I := I) (G := G) u c) (L1 0)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, u × c) L1 (0 : E) v) at hc
      rw [hc]
      have hsub :=
        Submodule.groupLieAlgebraEquivModelVectorSpace_mfderiv_lieExpMulLieExp_zero_apply
          (I := I) (G := G) u c (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, u × c) L1 (0 : E) v)
      rw [hL1_apply] at hsub
      have hcast_eq : ∀ (x : u × c) (_ : x = 0) (w : TangentSpace 𝓘(ℝ, u × c) x),
          (tangentSpaceCast I (1 : G) (Submodule.lieExpMulLieExp (I := I) (G := G) u c x)).symm
            (mfderiv 𝓘(ℝ, u × c) I (Submodule.lieExpMulLieExp (I := I) (G := G) u c) x w) =
          (tangentSpaceCast I (1 : G) (Submodule.lieExpMulLieExp (I := I) (G := G) u c 0)).symm
            (mfderiv 𝓘(ℝ, u × c) I (Submodule.lieExpMulLieExp (I := I) (G := G) u c) 0 w) := by
        rintro x rfl w; rfl
      rw [show f1 0 = Submodule.lieExpMulLieExp (I := I) (G := G) u c (L1 0) from rfl,
        hcast_eq (L1 0) h0 _]
      exact hsub
    have h2_coord : groupLieAlgebraEquivModelVectorSpace (I := I) (G := G)
        ((tangentSpaceCast I (1 : G) (f2 0)).symm (mfderiv 𝓘(ℝ, E) I f2 (0 : E) v)) =
        eG ((L2 e₀).1 : LeftInvariantDerivation I G) := by
      have h0 : L2 0 = 0 := map_zero L2
      have hc := DFunLike.congr_fun h2_chain v
      change mfderiv 𝓘(ℝ, E) I f2 (0 : E) v =
        mfderiv 𝓘(ℝ, s × (⊥ : Submodule ℝ (LeftInvariantDerivation I G))) I
          (Submodule.lieExpMulLieExp (I := I) (G := G) s _) (L2 0)
          (mfderiv 𝓘(ℝ, E)
            𝓘(ℝ, s × (⊥ : Submodule ℝ (LeftInvariantDerivation I G))) L2 (0 : E) v) at hc
      rw [hc]
      have hsub :=
        Submodule.groupLieAlgebraEquivModelVectorSpace_mfderiv_lieExpMulLieExp_zero_apply
          (I := I) (G := G) s (⊥ : Submodule ℝ (LeftInvariantDerivation I G))
          (mfderiv 𝓘(ℝ, E)
            𝓘(ℝ, s × (⊥ : Submodule ℝ (LeftInvariantDerivation I G))) L2 (0 : E) v)
      have hL2_snd : ((L2 e₀).2 : LeftInvariantDerivation I G) = 0 :=
        (Submodule.mem_bot ℝ).mp (L2 e₀).2.2
      rw [hL2_apply, hL2_snd, add_zero] at hsub
      have hcast_eq : ∀ (x : s × (⊥ : Submodule ℝ (LeftInvariantDerivation I G))) (_ : x = 0)
          (w : TangentSpace 𝓘(ℝ, s × (⊥ : Submodule ℝ (LeftInvariantDerivation I G))) x),
          (tangentSpaceCast I (1 : G)
            (Submodule.lieExpMulLieExp (I := I) (G := G) s
              (⊥ : Submodule ℝ (LeftInvariantDerivation I G)) x)).symm
            (mfderiv 𝓘(ℝ, s × (⊥ : Submodule ℝ (LeftInvariantDerivation I G))) I
              (Submodule.lieExpMulLieExp (I := I) (G := G) s
                (⊥ : Submodule ℝ (LeftInvariantDerivation I G))) x w) =
          (tangentSpaceCast I (1 : G)
            (Submodule.lieExpMulLieExp (I := I) (G := G) s
              (⊥ : Submodule ℝ (LeftInvariantDerivation I G)) 0)).symm
            (mfderiv 𝓘(ℝ, s × (⊥ : Submodule ℝ (LeftInvariantDerivation I G))) I
              (Submodule.lieExpMulLieExp (I := I) (G := G) s
                (⊥ : Submodule ℝ (LeftInvariantDerivation I G))) 0 w) := by
        rintro x rfl w; rfl
      rw [show f2 0 = Submodule.lieExpMulLieExp (I := I) (G := G) s
          (⊥ : Submodule ℝ (LeftInvariantDerivation I G)) (L2 0) from rfl,
        hcast_eq (L2 0) h0 _]
      exact hsub
    have hmul_chain := mfderiv_comp (0 : E)
      ((contMDiff_mul I ∞).mdifferentiableAt (x := (f1 0, f2 0)) (by simp))
      ((hf1_smooth.mdifferentiableAt (x := (0 : E)) (by simp)).prodMk
        (hf2_smooth.mdifferentiableAt (x := (0 : E)) (by simp)))
    have hp_eq : mfderiv 𝓘(ℝ, E) (I.prod I) (fun w ↦ (f1 w, f2 w)) (0 : E) v =
        (mfderiv 𝓘(ℝ, E) I f1 (0 : E) v, mfderiv 𝓘(ℝ, E) I f2 (0 : E) v) := by
      rw [mfderiv_prodMk (hf1_smooth.mdifferentiableAt (x := (0 : E)) (by simp))
        (hf2_smooth.mdifferentiableAt (x := (0 : E)) (by simp))]; rfl
    have hmul_val : (tangentSpaceCast I (1 : G) (f 0)).symm (mfderiv 𝓘(ℝ, E) I f (0 : E) v) =
        (tangentSpaceCast I (1 : G) (f1 0)).symm (mfderiv 𝓘(ℝ, E) I f1 (0 : E) v) +
        (tangentSpaceCast I (1 : G) (f2 0)).symm (mfderiv 𝓘(ℝ, E) I f2 (0 : E) v) := by
      have hc := DFunLike.congr_fun hmul_chain v
      change mfderiv 𝓘(ℝ, E) I f (0 : E) v =
        mfderiv (I.prod I) I (fun q : G × G ↦ q.1 * q.2) (f1 0, f2 0)
          (mfderiv 𝓘(ℝ, E) (I.prod I) (fun w ↦ (f1 w, f2 w)) (0 : E) v) at hc
      rw [hc, hp_eq]
      have hcast_helper : ∀ (a b c₀ : G) (ha : a = 1) (hb : b = 1) (hc₀ : c₀ = 1)
          (u₁ : TangentSpace I a) (u₂ : TangentSpace I b),
          (tangentSpaceCast I (1 : G) c₀).symm
            (mfderiv (I.prod I) I (fun q : G × G ↦ q.1 * q.2) (a, b) (u₁, u₂)) =
          (tangentSpaceCast I (1 : G) a).symm u₁ + (tangentSpaceCast I (1 : G) b).symm u₂ := by
        intro a b c₀ ha hb hc₀ u₁ u₂; subst ha hb hc₀
        exact (congrArg (tangentSpaceCast I (1 : G) 1).symm
          (mfderiv_mul_apply_one (I := I) (G := G) u₁ u₂)).trans (map_add _ u₁ u₂)
      exact hcast_helper (f1 0) (f2 0) (f 0) hf1_0 hf2_0 hf_zero _ _
    apply (tangentSpaceCast I (1 : G) (f 0)).symm.injective
    apply (groupLieAlgebraEquivModelVectorSpace (I := I) (G := G)).injective
    rw [hmul_val, map_add, h1_coord, h2_coord, ← map_add]
    have hsum_eq : eG (((L1 e₀).1 : LeftInvariantDerivation I G) +
        ((L1 e₀).2 : LeftInvariantDerivation I G) +
        ((L2 e₀).1 : LeftInvariantDerivation I G)) = e₀ := by
      change eLin (((L1 e₀).1, (L1 e₀).2), (L2 e₀).1) = e₀
      exact eLin.apply_symm_apply e₀
    rw [hsum_eq]; dsimp only [eDeriv, ContinuousLinearEquiv.trans_apply]
    change e₀ = groupLieAlgebraEquivModelVectorSpace
      ((groupLieAlgebraEquivModelVectorSpace (I := I) (G := G)).symm e₀)
    exact ((groupLieAlgebraEquivModelVectorSpace (I := I) (G := G)).apply_symm_apply e₀).symm
  have hloc := TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq (s := Set.univ) (e := eDeriv)
    hf_smooth.contMDiffOn isOpen_univ (Set.mem_univ (0 : E))
    (BoundarylessManifold.isInteriorPoint : 𝓘(ℝ, E).IsInteriorPoint (0 : E))
    (by simp) hmf.mfderiv.symm
  have hsrc : (1 : G) ∈ hloc.localInverse.source := by
    have h := hloc.localInverse_mem_source; rwa [hf_zero] at h
  refine Filter.mem_of_superset (hloc.localInverse_open_source.mem_nhds hsrc) ?_
  intro x hx
  rw [← hloc.localInverse_right_inv hx]; dsimp only [f, f1, f2]
  have hL2_0 : ((L2 (hloc.localInverse x)).2 : LeftInvariantDerivation I G) = 0 :=
    (L2 (hloc.localInverse x)).2.property
  rw [Submodule.lieExpMulLieExp_apply, Submodule.lieExpMulLieExp_apply,
    hL2_0, lieExp_zero, mul_one, stableSubgroup_def, centerUnstableSubgroup_def,
    unstableSubgroup_def, centerSubgroup_def]
  refine Set.mul_mem_mul ?_
    (Subgroup.subset_closure ⟨_, (L2 (hloc.localInverse x)).1.property, rfl⟩)
  exact Subgroup.mul_mem _
    (Subgroup.mem_sup_left
      (Subgroup.subset_closure ⟨_, (L1 (hloc.localInverse x)).1.property, rfl⟩))
    (Subgroup.mem_sup_right
      (Subgroup.subset_closure ⟨_, (L1 (hloc.localInverse x)).2.property, rfl⟩))

private theorem decomposable_sameUniv :
    ∀ (d : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
      {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
      [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
      [LieAlgebra.IsSolvable (LeftInvariantDerivation I G)],
      Module.finrank ℝ E = d → ∀ (φ : G ≃ₜ* G),
      (Set.univ : Set G) = (centerUnstableSubgroup I φ : Set G) * (stableSubgroup I φ : Set G) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro E _ _ _ H _ I _ G _ _ _ _ _ _ _ hdim φ
    have : FiniteDimensional ℝ (LeftInvariantDerivation I G) := finDim_lieAlg I
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    let 𝔤 := LeftInvariantDerivation I G
    let ξ := lieAut I φ
    have hnhds :
        (centerUnstableSubgroup I φ : Set G) * (stableSubgroup I φ : Set G) ∈ 𝓝 (1 : G) :=
      centerUnstable_mul_stable_mem_nhds_one I φ
    by_cases hder1 : LieAlgebra.derivedSeries ℝ 𝔤 1 = ⊥
    · have hcomm : ∀ X Y : 𝔤, ⁅X, Y⁆ = 0 := by
        intro X Y
        have hmem : ⁅X, Y⁆ ∈ LieAlgebra.derivedSeries ℝ 𝔤 1 := by
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
            LieAlgebra.derivedSeriesOfIdeal_zero]
          exact LieSubmodule.lie_mem_lie (LieSubalgebra.mem_top X) (LieSubalgebra.mem_top Y)
        rwa [hder1, LieSubmodule.mem_bot] at hmem
      have hmul_comm : ∀ X Y : 𝔤, lieExp (I := I) X * lieExp (I := I) Y =
          lieExp (I := I) Y * lieExp (I := I) X := fun X Y ↦ by
        rw [← TauCeti.Lie.lieExp_add_of_lie_eq_zero (hcomm X Y), add_comm,
          TauCeti.Lie.lieExp_add_of_lie_eq_zero (hcomm Y X)]
      have hcomm_gen :
          ∀ a ∈ centerUnstableSubgroup I φ, ∀ b ∈ stableSubgroup I φ, Commute a b := by
        have hclosure : ∀ (S₁ S₂ : Set 𝔤),
            ∀ a ∈ Subgroup.closure (lieExp (I := I) '' S₁),
            ∀ b ∈ Subgroup.closure (lieExp (I := I) '' S₂), Commute a b := by
          intro S₁ S₂ a ha b hb
          induction ha using Subgroup.closure_induction with
          | mem _ hx =>
            obtain ⟨X, _, rfl⟩ := hx
            induction hb using Subgroup.closure_induction with
            | mem _ hy => obtain ⟨Y, _, rfl⟩ := hy; exact hmul_comm X Y
            | one => exact Commute.one_right _
            | mul _ _ _ _ ihx ihy => exact ihx.mul_right ihy
            | inv _ _ ihx => exact ihx.inv_right
          | one => exact Commute.one_left _
          | mul _ _ _ _ ihx ihy => exact ihx.mul_left ihy
          | inv _ _ ihx => exact ihx.inv_left
        intro a ha b hb
        have ha' : a ∈ (centerUnstableSubgroup I φ : Set G) := ha
        rw [centerUnstableSubgroup_eq_mul] at ha'
        obtain ⟨x, hx, y, hy, rfl⟩ := ha'
        rw [unstableSubgroup_def] at hx
        rw [centerSubgroup_def] at hy; rw [stableSubgroup_def] at hb
        exact (hclosure _ _ x hx b hb).mul_left (hclosure _ _ y hy b hb)
      let P : Subgroup G :=
        { carrier := (centerUnstableSubgroup I φ : Set G) * (stableSubgroup I φ : Set G)
          one_mem' := ⟨1, (centerUnstableSubgroup I φ).one_mem, 1, (stableSubgroup I φ).one_mem,
            mul_one 1⟩
          mul_mem' := by
            intro x y hx hy
            obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := hx
            obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := hy
            refine ⟨a₁ * a₂, (centerUnstableSubgroup I φ).mul_mem ha₁ ha₂,
              b₁ * b₂, (stableSubgroup I φ).mul_mem hb₁ hb₂, ?_⟩
            have hc := (hcomm_gen a₂ ha₂ b₁ hb₁).symm.eq
            calc a₁ * a₂ * (b₁ * b₂) = a₁ * (a₂ * b₁) * b₂ := by group
              _ = a₁ * (b₁ * a₂) * b₂ := by rw [hc]
              _ = a₁ * b₁ * (a₂ * b₂) := by group
          inv_mem' := by
            intro x hx
            obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := hx
            refine ⟨a₁⁻¹, (centerUnstableSubgroup I φ).inv_mem ha₁,
              b₁⁻¹, (stableSubgroup I φ).inv_mem hb₁, ?_⟩
            have hc := (hcomm_gen a₁ ha₁ b₁ hb₁).inv_inv.eq
            calc a₁⁻¹ * b₁⁻¹ = b₁⁻¹ * a₁⁻¹ := hc
              _ = (a₁ * b₁)⁻¹ := (mul_inv_rev a₁ b₁).symm }
      have hP_top : P = ⊤ :=
        (Subgroup.closure_eq P).symm.trans (Subgroup.closure_eq_top_of_mem_nhds_one hnhds)
      ext g; simp only [Set.mem_univ, true_iff]; change g ∈ P; rw [hP_top]; trivial
    · obtain ⟨l, hl⟩ := LieAlgebra.IsSolvable.solvable (R := ℝ) (L := 𝔤)
      have hex : ∃ m : ℕ, LieAlgebra.derivedSeries ℝ 𝔤 (m + 1) = ⊥ := ⟨l, by
        have hle : LieAlgebra.derivedSeries ℝ 𝔤 (l + 1) ≤ LieAlgebra.derivedSeries ℝ 𝔤 l := by
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeries_def]
          exact LieAlgebra.derivedSeriesOfIdeal_antitone ⊤ (Nat.le_succ l)
        rw [hl] at hle; exact le_bot_iff.mp hle⟩
      classical
      let k := Nat.find hex
      have hk_bot : LieAlgebra.derivedSeries ℝ 𝔤 (k + 1) = ⊥ := Nat.find_spec hex
      have hk_ne : LieAlgebra.derivedSeries ℝ 𝔤 k ≠ ⊥ := by
        cases h0 : k with
        | zero =>
          intro hbot
          have h1 : LieAlgebra.derivedSeries ℝ 𝔤 1 ≤ LieAlgebra.derivedSeries ℝ 𝔤 0 := by
            rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeries_def]
            exact LieAlgebra.derivedSeriesOfIdeal_antitone ⊤ zero_le_one
          rw [hbot] at h1; exact hder1 (le_bot_iff.mp h1)
        | succ m => exact Nat.find_min hex (by omega)
      let 𝔡 : LieIdeal ℝ 𝔤 := LieAlgebra.derivedSeries ℝ 𝔤 k
      let N₀ : Subgroup G := Subgroup.closure (lieExp (I := I) '' (𝔡 : Set 𝔤))
      let K : Subgroup G := N₀.topologicalClosure
      have hK_closed : IsClosed (K : Set G) := isClosed_closure
      have h𝔡_abel : ∀ X ∈ 𝔡, ∀ Y ∈ 𝔡, ⁅X, Y⁆ = 0 := by
        intro X hX Y hY
        have hmem : ⁅X, Y⁆ ∈ LieAlgebra.derivedSeries ℝ 𝔤 (k + 1) := by
          rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
          exact LieSubmodule.lie_mem_lie hX hY
        rwa [hk_bot, LieSubmodule.mem_bot] at hmem
      have hN₀_comm : ∀ a ∈ N₀, ∀ b ∈ N₀, Commute a b := by
        intro a ha
        induction ha using Subgroup.closure_induction with
        | mem _ hx =>
          obtain ⟨X, hX, rfl⟩ := hx; intro b hb
          induction hb using Subgroup.closure_induction with
          | mem _ hy =>
            obtain ⟨Y, hY, rfl⟩ := hy
            exact TauCeti.Lie.commute_lieExp_of_lie_eq_zero (h𝔡_abel X hX Y hY)
          | one => exact Commute.one_right _
          | mul _ _ _ _ ihx ihy => exact ihx.mul_right ihy
          | inv _ _ ihx => exact ihx.inv_right
        | one => intro _ _; exact Commute.one_left _
        | mul _ _ _ _ ihx ihy => intro b hb; exact (ihx b hb).mul_left (ihy b hb)
        | inv _ _ ihx => intro b hb; exact (ihx b hb).inv_left
      have hK_comm : IsMulCommutative K := ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (by
        have hcl1 : ∀ y ∈ N₀, (K : Set G) ⊆ {x : G | x * y = y * x} := fun y hy ↦
          closure_minimal (fun x hx ↦ hN₀_comm x hx y hy)
            (isClosed_eq (continuous_mul_const y) (continuous_const_mul y))
        have hcl2 : (K : Set G) ⊆ {y : G | a * y = y * a} :=
          closure_minimal (fun y hy ↦ hcl1 y hy ha)
            (isClosed_eq (continuous_const_mul a) (continuous_mul_const a))
        exact hcl2 hb)⟩⟩
      have hN₀_norm : N₀.Normal := by
        have hconj_exp : ∀ (Z : 𝔤) (x : G), x ∈ N₀ →
            lieExp (I := I) Z * x * (lieExp (I := I) Z)⁻¹ ∈ N₀ := by
          intro Z x hx
          induction hx using Subgroup.closure_induction with
          | mem _ hy =>
            obtain ⟨Y, hY, rfl⟩ := hy
            rw [TauCeti.Lie.conj_lieExp (I := I)]
            refine Subgroup.subset_closure
              ⟨TauCeti.Lie.Ad (I := I) (lieExp (I := I) Z) Y, ?_, rfl⟩
            exact Ad_lieExp_mem_of_forall_lie_mem I (fun X hX ↦ 𝔡.lie_mem hX) hY
          | one => simp
          | mul a b _ _ iha ihb =>
            have hid : lieExp (I := I) Z * (a * b) * (lieExp (I := I) Z)⁻¹ =
                (lieExp (I := I) Z * a * (lieExp (I := I) Z)⁻¹) *
                  (lieExp (I := I) Z * b * (lieExp (I := I) Z)⁻¹) := by group
            rw [hid]; exact N₀.mul_mem iha ihb
          | inv a _ iha =>
            have hid : lieExp (I := I) Z * a⁻¹ * (lieExp (I := I) Z)⁻¹ =
                (lieExp (I := I) Z * a * (lieExp (I := I) Z)⁻¹)⁻¹ := by group
            rw [hid]; exact N₀.inv_mem iha
        have htop_gen : Subgroup.closure (Set.range (lieExp (I := I) (G := G))) = ⊤ :=
          TauCeti.closure_range_lieExp_eq_top (I := I) (G := G)
        have hconj_both : ∀ g ∈ Subgroup.closure (Set.range (lieExp (I := I) (G := G))),
            ∀ n ∈ N₀, g * n * g⁻¹ ∈ N₀ ∧ g⁻¹ * n * g ∈ N₀ := by
          intro g hg
          induction hg using Subgroup.closure_induction with
          | mem _ hZ =>
            obtain ⟨Z, rfl⟩ := hZ; intro n hn
            refine ⟨hconj_exp Z n hn, ?_⟩
            have hneg := hconj_exp (-Z) n hn; rwa [lieExp_neg, inv_inv] at hneg
          | one => intro n hn; simpa using hn
          | mul a b _ _ iha ihb =>
            intro n hn; refine ⟨?_, ?_⟩
            · have hid : (a * b) * n * (a * b)⁻¹ = a * (b * n * b⁻¹) * a⁻¹ := by group
              rw [hid]; exact (iha _ (ihb n hn).1).1
            · have hid : (a * b)⁻¹ * n * (a * b) = b⁻¹ * (a⁻¹ * n * a) * b := by group
              rw [hid]; exact (ihb _ (iha n hn).2).2
          | inv a _ iha =>
            intro n hn; refine ⟨?_, ?_⟩
            · have hid : a⁻¹ * n * (a⁻¹)⁻¹ = a⁻¹ * n * a := by group
              rw [hid]; exact (iha n hn).2
            · have hid : (a⁻¹)⁻¹ * n * a⁻¹ = a * n * a⁻¹ := by group
              rw [hid]; exact (iha n hn).1
        refine ⟨fun n hn g ↦ ?_⟩
        have hg_mem : g ∈ Subgroup.closure (Set.range (lieExp (I := I) (G := G))) := by
          rw [htop_gen]; trivial
        exact (hconj_both g hg_mem n hn).1
      have hK_norm : K.Normal := by
        refine ⟨fun n hn g ↦ ?_⟩
        have hcont : Continuous (fun x : G ↦ g * x * g⁻¹) :=
          (continuous_const.mul continuous_id).mul continuous_const
        have himg : (fun x : G ↦ g * x * g⁻¹) '' (N₀ : Set G) ⊆ (N₀ : Set G) := by
          rintro _ ⟨x, hx, rfl⟩; exact hN₀_norm.conj_mem x hx g
        exact closure_mono himg (image_closure_subset_closure_image hcont ⟨n, hn, rfl⟩)
      have hK_conn : IsConnected (K : Set G) :=
        (isConnected_closure_image_lieExp I 𝔡.toSubmodule).closure
      have h𝔡_inv : ∀ X ∈ 𝔡, ξ X ∈ 𝔡 := fun X hX ↦ lieEquiv_mem_derivedSeries ξ k hX
      have h𝔡_inv_symm : ∀ X ∈ 𝔡, ξ.symm X ∈ 𝔡 :=
        fun X hX ↦ lieEquiv_symm_mem_of_mapsTo ξ 𝔡.toSubmodule h𝔡_inv hX
      have hN₀_map : N₀.map φ.toMonoidHom = N₀ := by
        rw [MonoidHom.map_closure]; congr 1; ext g
        simp only [Set.mem_image, SetLike.mem_coe]
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
          exact ⟨ξ X, h𝔡_inv X hX, (map_lieExp_lieAut I φ X).symm⟩
        · rintro ⟨X, hX, rfl⟩
          refine ⟨lieExp (I := I) (ξ.symm X), ⟨ξ.symm X, h𝔡_inv_symm X hX, rfl⟩, ?_⟩
          change φ (lieExp (I := I) (ξ.symm X)) = lieExp (I := I) X
          rw [map_lieExp_lieAut I φ, ξ.apply_symm_apply]
      have hK_map : K.map φ.toMonoidHom = K := by
        ext g
        change g ∈ (φ.toHomeomorph '' closure (N₀ : Set G)) ↔ g ∈ closure (N₀ : Set G)
        rw [Homeomorph.image_closure φ.toHomeomorph]
        have himg_eq : (φ.toHomeomorph '' (N₀ : Set G)) = (N₀ : Set G) := by
          ext x; change x ∈ N₀.map φ.toMonoidHom ↔ x ∈ N₀; rw [hN₀_map]
        rw [himg_eq]
      have hK_sub : (K : Set G) ⊆
          (centerUnstableSubgroup I φ : Set G) * (stableSubgroup I φ : Set G) := by
        let 𝔩 := TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K
        have h𝔩_inv : ∀ Y ∈ 𝔩, ξ Y ∈ 𝔩 := by
          intro Y hY
          rw [TauCeti.Lie.mem_lieSubalgebraOfSubgroup hK_closed] at hY ⊢; intro t
          have hmem : φ (lieExp (I := I) (t • Y)) ∈ K.map φ.toMonoidHom :=
            Subgroup.mem_map_of_mem _ (hY t)
          rw [hK_map, map_lieExp_lieAut I φ, map_smul] at hmem; exact hmem
        have h𝔩_inv_symm : ∀ Y ∈ 𝔩, ξ.symm Y ∈ 𝔩 :=
          fun Y hY ↦ lieEquiv_symm_mem_of_mapsTo ξ 𝔩.toSubmodule h𝔩_inv hY
        let ξ𝔩 : 𝔩 ≃ₗ⁅ℝ⁆ 𝔩 :=
          { toFun := fun Y ↦ ⟨ξ Y.1, h𝔩_inv Y.1 Y.2⟩
            invFun := fun Y ↦ ⟨ξ.symm Y.1, h𝔩_inv_symm Y.1 Y.2⟩
            left_inv := fun Y ↦ Subtype.ext (ξ.symm_apply_apply Y.1)
            right_inv := fun Y ↦ Subtype.ext (ξ.apply_symm_apply Y.1)
            map_add' := fun a b ↦ Subtype.ext (map_add ξ a.1 b.1)
            map_smul' := fun r a ↦ Subtype.ext (map_smul ξ r a.1)
            map_lie' := fun {a b} ↦ Subtype.ext (LieEquiv.map_lie ξ a.1 b.1) }
        intro z hz
        rw [← TauCeti.Lie.image_lieExp_lieSubalgebraOfSubgroup_of_isPreconnected
          (I := I) hK_closed hK_conn.isPreconnected] at hz
        obtain ⟨X, hX, rfl⟩ := hz
        have hsplit : (⟨X, hX⟩ : 𝔩) ∈
            (ξ𝔩.unstableSubalgebra : Submodule ℝ 𝔩) ⊔
              (ξ𝔩.centerSubalgebra : Submodule ℝ 𝔩) ⊔
              (ξ𝔩.stableSubalgebra : Submodule ℝ 𝔩) := by
          rw [LieEquiv.iSup_unstable_center_stable ξ𝔩]; trivial
        rw [Submodule.mem_sup] at hsplit; obtain ⟨uc, huc, s₀, hs₀, hsum1⟩ := hsplit
        rw [Submodule.mem_sup] at huc; obtain ⟨u₀, hu₀, c₀, hc₀, hsum2⟩ := huc
        have hXeq : X = (u₀ : 𝔤) + (c₀ : 𝔤) + (s₀ : 𝔤) :=
          (congrArg Subtype.val (hsum2 ▸ hsum1)).symm
        have hu_amb : (u₀ : 𝔤) ∈ ξ.unstableSubalgebra := by
          have hm : 𝔩.incl u₀ ∈ ξ𝔩.unstableSubalgebra.map 𝔩.incl := ⟨u₀, hu₀, rfl⟩
          rw [LieEquiv.map_incl_unstableSubalgebra_eq ξ 𝔩 ξ𝔩 (fun _ ↦ rfl)] at hm; exact hm.2
        have hc_amb : (c₀ : 𝔤) ∈ ξ.centerSubalgebra := by
          have hm : 𝔩.incl c₀ ∈ ξ𝔩.centerSubalgebra.map 𝔩.incl := ⟨c₀, hc₀, rfl⟩
          rw [LieEquiv.map_incl_centerSubalgebra_eq ξ 𝔩 ξ𝔩 (fun _ ↦ rfl)] at hm; exact hm.2
        have hs_amb : (s₀ : 𝔤) ∈ ξ.stableSubalgebra := by
          have hm : 𝔩.incl s₀ ∈ ξ𝔩.stableSubalgebra.map 𝔩.incl := ⟨s₀, hs₀, rfl⟩
          rw [LieEquiv.map_incl_stableSubalgebra_eq ξ 𝔩 ξ𝔩 (fun _ ↦ rfl)] at hm; exact hm.2
        have hcomm1 : ⁅(u₀ : 𝔤), (c₀ : 𝔤)⁆ = 0 :=
          TauCeti.Lie.lie_eq_zero_of_mem_lieSubalgebraOfSubgroup u₀.2 c₀.2
        have hcomm2 : ⁅(u₀ : 𝔤) + (c₀ : 𝔤), (s₀ : 𝔤)⁆ = 0 :=
          TauCeti.Lie.lie_eq_zero_of_mem_lieSubalgebraOfSubgroup (𝔩.add_mem u₀.2 c₀.2) s₀.2
        rw [hXeq, TauCeti.Lie.lieExp_add_of_lie_eq_zero hcomm2,
          TauCeti.Lie.lieExp_add_of_lie_eq_zero hcomm1,
          stableSubgroup_def, centerUnstableSubgroup_def,
          unstableSubgroup_def, centerSubgroup_def]
        refine Set.mul_mem_mul ?_ (Subgroup.subset_closure ⟨_, hs_amb, rfl⟩)
        exact Subgroup.mul_mem _
          (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨_, hu_amb, rfl⟩))
          (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨_, hc_amb, rfl⟩))
      obtain ⟨Q, hQ1, hQ2, hQ3, csQ, hLieQ, hT2Q, hfin⟩ :=
        exists_quotient_lieGroup_data I K hK_closed
      let _ := hQ1; let _ := hQ2; let _ := hQ3; let _ := csQ; let _ := hLieQ; let _ := hT2Q
      have hpos_K :
          1 ≤ Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K) := by
        have hex0 : ∃ X : 𝔤, X ∈ 𝔡 ∧ X ≠ 0 := by
          by_contra hall; push Not at hall; apply hk_ne
          ext X; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · rw [LieSubmodule.mem_bot]; exact hall X h
          · rw [LieSubmodule.mem_bot] at h; subst h; exact 𝔡.zero_mem
        obtain ⟨X₀, hX₀, hX₀_ne⟩ := hex0
        have hX₀_K : X₀ ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K := by
          rw [TauCeti.Lie.mem_lieSubalgebraOfSubgroup hK_closed]; intro t
          exact subset_closure (Subgroup.subset_closure ⟨t • X₀, 𝔡.smul_mem t hX₀, rfl⟩)
        by_contra hlt0
        have hfr0 : Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K) = 0 := by
          omega
        have : Subsingleton (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K) :=
          Module.finrank_zero_iff.mp hfr0
        exact hX₀_ne (congrArg Subtype.val (Subsingleton.elim
          (⟨X₀, hX₀_K⟩ : TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) K) 0))
      have hlt_d : Module.finrank ℝ Q < d := by omega
      let π : G →ₜ* G ⧸ K :=
        { toMonoidHom := QuotientGroup.mk' K
          continuous_toFun := continuous_quot_mk }
      have hπ_surj : Function.Surjective π := QuotientGroup.mk_surjective
      have hconnQ : ConnectedSpace (G ⧸ K) := Quotient.instConnectedSpace
      let φQ_mul := QuotientGroup.congr K K φ.toMulEquiv hK_map
      have hq_map : Topology.IsQuotientMap (QuotientGroup.mk : G → G ⧸ K) :=
        QuotientGroup.isOpenMap_coe.isQuotientMap continuous_quot_mk QuotientGroup.mk_surjective
      let φQ : (G ⧸ K) ≃ₜ* (G ⧸ K) :=
        { toMulEquiv := φQ_mul
          continuous_toFun := hq_map.continuous_iff.mpr (continuous_quot_mk.comp φ.continuous)
          continuous_invFun := hq_map.continuous_iff.mpr
            (continuous_quot_mk.comp φ.symm.continuous) }
      have hcomm_π : ∀ g : G, π (φ g) = φQ (π g) := fun _ ↦ rfl
      have hsolvQ : LieAlgebra.IsSolvable (LeftInvariantDerivation 𝓘(ℝ, Q) (G ⧸ K)) :=
        (surjective_lieMap_of_surjective I 𝓘(ℝ, Q) π hπ_surj).lieAlgebra_isSolvable
      have hih := ih (Module.finrank ℝ Q) hlt_d
        (E := Q) (H := Q) (I := 𝓘(ℝ, Q)) (G := G ⧸ K) rfl φQ
      have hmap_cu := map_centerUnstableSubgroup_eq I 𝓘(ℝ, Q) φ φQ π hπ_surj hcomm_π
      have hmap_st := map_stableSubgroup_eq I 𝓘(ℝ, Q) φ φQ π hπ_surj hcomm_π
      ext g; simp only [Set.mem_univ, true_iff]
      have hπg : π g ∈ (Set.univ : Set (G ⧸ K)) := trivial
      rw [hih, ← hmap_cu, ← hmap_st] at hπg
      obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hprod_q⟩ := hπg
      dsimp only at hprod_q
      have hquot_eq : (QuotientGroup.mk (a * b) : G ⧸ K) = QuotientGroup.mk g := by
        rw [QuotientGroup.mk_mul]; exact hprod_q
      have hmemK : (a * b)⁻¹ * g ∈ K := QuotientGroup.eq.mp hquot_eq
      set z := (a * b)⁻¹ * g
      have hg_eq : g = a * (b * z * b⁻¹) * b := by dsimp only [z]; group
      obtain ⟨a', ha', b', hb', hz'_eq⟩ := hK_sub (hK_norm.conj_mem z hmemK b)
      dsimp only at hz'_eq
      rw [hg_eq, ← hz'_eq]
      refine ⟨a * a', (centerUnstableSubgroup I φ).mul_mem ha ha',
        b' * b, (stableSubgroup I φ).mul_mem hb' hb, by group⟩

/-- `Proposition decomposable` (`main.tex:222-239`), first decomposition: every connected
solvable Lie group `G` with continuous automorphism `φ : G ≃ₜ* G` satisfies `G = G⁺⁰ G⁻`. -/
theorem decomposable_centerUnstable_mul_stable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    [LieAlgebra.IsSolvable (LeftInvariantDerivation I G)] (φ : G ≃ₜ* G) :
    (Set.univ : Set G) = (centerUnstableSubgroup I φ : Set G) * (stableSubgroup I φ : Set G) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨Q, hQ1, hQ2, hQ3, csQ, hLieQ, hT2Q, _⟩ :=
    exists_quotient_lieGroup_data I (⊥ : Subgroup G) isClosed_singleton
  let _ := hQ1; let _ := hQ2; let _ := hQ3; let _ := csQ; let _ := hLieQ; let _ := hT2Q
  have : IsTopologicalGroup (G ⧸ (⊥ : Subgroup G)) := topologicalGroup_of_lieGroup 𝓘(ℝ, Q) ∞
  let π : G →ₜ* G ⧸ (⊥ : Subgroup G) :=
    { toMonoidHom := QuotientGroup.mk' ⊥
      continuous_toFun := continuous_quot_mk }
  have hπ_surj : Function.Surjective π := QuotientGroup.mk_surjective
  have hπ_inj : Function.Injective π := fun a b hab ↦
    eq_of_inv_mul_eq_one (Subgroup.mem_bot.mp (QuotientGroup.eq.mp hab))
  have hconnQ : ConnectedSpace (G ⧸ (⊥ : Subgroup G)) := Quotient.instConnectedSpace
  have hbot_map : (⊥ : Subgroup G).map φ.toMonoidHom = ⊥ := Subgroup.map_bot _
  let φQ_mul := QuotientGroup.congr (⊥ : Subgroup G) (⊥ : Subgroup G) φ.toMulEquiv hbot_map
  have hq_map : Topology.IsQuotientMap (QuotientGroup.mk : G → G ⧸ (⊥ : Subgroup G)) :=
    QuotientGroup.isOpenMap_coe.isQuotientMap continuous_quot_mk QuotientGroup.mk_surjective
  let φQ : (G ⧸ (⊥ : Subgroup G)) ≃ₜ* (G ⧸ (⊥ : Subgroup G)) :=
    { toMulEquiv := φQ_mul
      continuous_toFun := hq_map.continuous_iff.mpr (continuous_quot_mk.comp φ.continuous)
      continuous_invFun := hq_map.continuous_iff.mpr
        (continuous_quot_mk.comp φ.symm.continuous) }
  have hcomm_π : ∀ g : G, π (φ g) = φQ (π g) := fun _ ↦ rfl
  have hsolvQ :
      LieAlgebra.IsSolvable (LeftInvariantDerivation 𝓘(ℝ, Q) (G ⧸ (⊥ : Subgroup G))) :=
    (surjective_lieMap_of_surjective I 𝓘(ℝ, Q) π hπ_surj).lieAlgebra_isSolvable
  have hQ_eq := decomposable_sameUniv (Module.finrank ℝ Q) 𝓘(ℝ, Q) rfl φQ
  have hmap_cu := map_centerUnstableSubgroup_eq I 𝓘(ℝ, Q) φ φQ π hπ_surj hcomm_π
  have hmap_st := map_stableSubgroup_eq I 𝓘(ℝ, Q) φ φQ π hπ_surj hcomm_π
  ext g; simp only [Set.mem_univ, true_iff]
  have hπg : π g ∈ (Set.univ : Set (G ⧸ (⊥ : Subgroup G))) := trivial
  rw [hQ_eq, ← hmap_cu, ← hmap_st] at hπg
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hprod⟩ := hπg
  dsimp only at hprod
  have hmk : π (a * b) = π g := by rw [map_mul]; exact hprod
  rw [← hπ_inj hmk]
  exact Set.mul_mem_mul ha hb

/-- `Proposition decomposable` (`main.tex:222-239`), second decomposition: every connected
solvable Lie group `G` with continuous automorphism `φ : G ≃ₜ* G` satisfies `G = G⁻⁰ G⁺`. -/
theorem decomposable_centerStable_mul_unstable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    [LieAlgebra.IsSolvable (LeftInvariantDerivation I G)] (φ : G ≃ₜ* G) :
    (Set.univ : Set G) =
      (centerStableSubgroup I φ : Set G) * (unstableSubgroup I φ : Set G) := by
  have h := decomposable_centerUnstable_mul_stable I φ.symm
  simpa only [centerUnstableSubgroup_symm, unstableSubgroup_symm, centerStableSubgroup_symm,
    stableSubgroup_symm] using h

end DynamicalDecomposition

end Papers.arxiv_2302_00145
