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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2302_00145.Nilpotent
public import TauCeti.Geometry.Manifold.Instances.HeisenbergGroup

import Mathlib.Algebra.Lie.Engel
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Concrete Examples: Euclidean Systems and 3-Dimensional Heisenberg Group

This module formalizes `Example Example2` (`main.tex:347-363, 469-474`) and `Example heisenberg`
(`main.tex:1087-1108`) of Cavalheiro, Santana, Cossich, and Ayala, *Controllability of
discrete-time linear systems on solvable Lie groups* (`arXiv:2302.00145v6`):

* `euclideanLinearSystem`: the discrete-time linear system `x_{k+1} = A x_k + B u_k` on
  `EuclideanSpace ℝ (Fin d)`, its closed-form trajectory `euclideanLinearSystem_traj_apply`, and
  its reversed system `euclideanLinearSystem_reverse_f_apply`;
* `Heisenberg3` and `heisenbergExampleSystem`: the 3-dimensional real Heisenberg Lie group and
  polynomial linear system (`main.tex:1087-1108`), with nilpotency of its Lie algebra and
  `heisenbergExampleSystem_centerSubgroup_eq_top`, together with the Case-2 refutations
  `heisenbergExampleSystem_not_isOpen_reachable` and `heisenbergExampleSystem_not_isControllable`;
* `heisenbergRepairedSystem`: the sharp repair changing `- u^2 / 3` to `+ u^2 / 3`, proving openness
  of `ℛ(1)` and `𝒞(1)` and global controllability via `Theorem controlnilpotent`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2302_00145

open Filter Module.End
open scoped ContDiff Manifold Pointwise TensorProduct Topology

/-! ### 1. Euclidean Linear Control Systems (`Example Example2`) -/

section EuclideanSystem

variable {d m : ℕ}

local instance instConnectedSpaceMultEuclid :
    ConnectedSpace (Multiplicative (EuclideanSpace ℝ (Fin d))) :=
  Multiplicative.ofAdd.surjective.connectedSpace continuous_ofAdd

/-- The drift automorphism `x ↦ A x` on `Multiplicative (EuclideanSpace ℝ (Fin d))` induced by
`A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)`. -/
noncomputable def euclideanDriftAut
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Multiplicative (EuclideanSpace ℝ (Fin d)) ≃ₜ*
      Multiplicative (EuclideanSpace ℝ (Fin d)) where
  toFun x := Multiplicative.ofAdd (A x.toAdd)
  invFun x := Multiplicative.ofAdd (A.symm x.toAdd)
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by simp [map_add]
  continuous_toFun :=
    continuous_ofAdd.comp
      (A.toLinearMap.continuous_of_finiteDimensional.comp continuous_toAdd)
  continuous_invFun :=
    continuous_ofAdd.comp
      (A.symm.toLinearMap.continuous_of_finiteDimensional.comp continuous_toAdd)

@[simp]
theorem euclideanDriftAut_apply
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : Multiplicative (EuclideanSpace ℝ (Fin d))) :
    euclideanDriftAut A x = Multiplicative.ofAdd (A x.toAdd) := by rfl

@[simp]
theorem euclideanDriftAut_symm_apply
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : Multiplicative (EuclideanSpace ℝ (Fin d))) :
    (euclideanDriftAut A).symm x = Multiplicative.ofAdd (A.symm x.toAdd) := by rfl

/-- `Example Example2` (`main.tex:347-363`): the Euclidean linear control system
`x_{k+1} = A x_k + B u_k`, `u_k ∈ U`, viewed on `Multiplicative (EuclideanSpace ℝ (Fin d))`. -/
noncomputable def euclideanLinearSystem
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_comp : IsCompact U) (hU_nhds : U ∈ 𝓝 0) :
    LinearControlSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (Multiplicative (EuclideanSpace ℝ (Fin d))) U where
  isCompact_U := hU_comp
  nhds_zero_U := hU_nhds
  f₀ := euclideanDriftAut A
  f := fun x u ↦ Multiplicative.ofAdd (A x.toAdd + B u)
  f_zero := fun x ↦ by simp
  transl := fun u _ x ↦ by
    simp only [euclideanDriftAut_apply, toAdd_one, map_zero, zero_add]
    rw [← ofAdd_add, add_comm]
  continuousOn_f_one :=
    (continuous_ofAdd.comp
      (continuous_const.add B.continuous_of_finiteDimensional)).continuousOn

@[simp]
theorem euclideanLinearSystem_f_apply
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_comp : IsCompact U) (hU_nhds : U ∈ 𝓝 0)
    (x : Multiplicative (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin m)) :
    (euclideanLinearSystem A B hU_comp hU_nhds).f x u =
      Multiplicative.ofAdd (A x.toAdd + B u) := by rfl

@[simp]
theorem euclideanLinearSystem_f₀
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_comp : IsCompact U) (hU_nhds : U ∈ 𝓝 0) :
    (euclideanLinearSystem A B hU_comp hU_nhds).f₀ = euclideanDriftAut A := by
  simp [euclideanLinearSystem]

/-- Closed-form trajectory `φ(k, x, u) = A^k x + ∑_{j=0}^{k-1} A^{k-1-j} B u_j` of
`euclideanLinearSystem` (`Example Example2`, `main.tex:359-362`). -/
theorem euclideanLinearSystem_traj_apply
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_comp : IsCompact U) (hU_nhds : U ∈ 𝓝 0)
    (k : ℕ) (x : Multiplicative (EuclideanSpace ℝ (Fin d))) (u : ControlSeq U) :
    (euclideanLinearSystem A B hU_comp hU_nhds).traj k x u =
      Multiplicative.ofAdd ((A.toLinearMap ^ k) x.toAdd +
        ∑ j ∈ Finset.range k, (A.toLinearMap ^ (k - 1 - j)) (B (u j).1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [LinearControlSystem.traj_succ, ih, euclideanLinearSystem_f_apply, toAdd_ofAdd]
    congr 1
    have hlin : (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = A.toLinearMap := rfl
    rw [hlin, map_add, map_sum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
      pow_zero, one_apply_eq_self, ← mul_apply_eq_comp, ← pow_succ', add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < k := Finset.mem_range.mp hj
    rw [← mul_apply_eq_comp, ← pow_succ', show k - 1 - j + 1 = k - j by omega]

/-- Reversed system `x_{k+1} = A⁻¹ x_k - A⁻¹ B u_k` of `euclideanLinearSystem`
(`main.tex:469-474`). -/
theorem euclideanLinearSystem_reverse_f_apply
    (A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_comp : IsCompact U) (hU_nhds : U ∈ 𝓝 0)
    (x : Multiplicative (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin m)) :
    (euclideanLinearSystem A B hU_comp hU_nhds).reverse.f x u =
      Multiplicative.ofAdd (A.symm x.toAdd - A.symm (B u)) := by
  rw [LinearControlSystem.reverse_f_apply, euclideanLinearSystem_f₀, euclideanLinearSystem_f_apply]
  have hf1 : Multiplicative.ofAdd (A (1 : Multiplicative (EuclideanSpace ℝ (Fin d))).toAdd + B u) =
      Multiplicative.ofAdd (B u) := by
    simp
  rw [hf1, euclideanDriftAut_symm_apply, toAdd_mul, toAdd_inv, toAdd_ofAdd, map_add, map_neg,
    neg_add_eq_sub]

end EuclideanSystem

/-! ### 2. The 3-Dimensional Heisenberg Group and Example (`Example heisenberg`) -/

section HeisenbergExample

/-- The 3-dimensional real Heisenberg Lie group `ℍ` (`main.tex:1088-1096`), realized via
canonical `TauCeti.HeisenbergGroup ℝ` where `p.z` is the central coordinate `x₁`, `p.x` is `x₂`,
and `p.y` is `x₃`, so `(p * q).z = p.z + q.z + p.x * q.y`. -/
abbrev Heisenberg3 := TauCeti.HeisenbergGroup ℝ

local instance instConnectedSpaceHeisenberg3 : ConnectedSpace Heisenberg3 :=
  TauCeti.HeisenbergGroup.homeomorphProd.symm.surjective.connectedSpace
    TauCeti.HeisenbergGroup.homeomorphProd.symm.continuous

local instance instSimplyConnectedSpaceHeisenberg3 : SimplyConnectedSpace Heisenberg3 := by
  have : SimplyConnectedSpace (Set.univ : Set (ℝ × ℝ × ℝ)) :=
    (convex_univ.isSimplyConnected Set.univ_nonempty).simplyConnectedSpace
  exact (TauCeti.HeisenbergGroup.homeomorphProd.trans
    (Homeomorph.Set.univ (ℝ × ℝ × ℝ)).symm).toHomotopyEquiv.simplyConnectedSpace

private def h3ProdHomeo : Heisenberg3 ≃ₜ ℝ × ℝ × ℝ where
  toFun p := (p.z, p.x, p.y)
  invFun q := ⟨q.2.1, q.2.2, q.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    TauCeti.HeisenbergGroup.continuous_z.prodMk
      (TauCeti.HeisenbergGroup.continuous_x.prodMk TauCeti.HeisenbergGroup.continuous_y)
  continuous_invFun := TauCeti.HeisenbergGroup.continuous_iff.mpr
    ⟨continuous_fst.comp continuous_snd, continuous_snd.comp continuous_snd, continuous_fst⟩

@[simp]
private theorem h3ProdHomeo_apply (p : Heisenberg3) : h3ProdHomeo p = (p.z, p.x, p.y) := rfl

private def heisenbergCoord₁ : C^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), Heisenberg3; ℝ⟯ :=
  ⟨TauCeti.HeisenbergGroup.z, TauCeti.HeisenbergGroup.contMDiff_z⟩

private def heisenbergCoord₂ : C^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), Heisenberg3; ℝ⟯ :=
  ⟨TauCeti.HeisenbergGroup.x, TauCeti.HeisenbergGroup.contMDiff_x⟩

private def heisenbergCoord₃ : C^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), Heisenberg3; ℝ⟯ :=
  ⟨TauCeti.HeisenbergGroup.y, TauCeti.HeisenbergGroup.contMDiff_y⟩

private theorem heisenberg_left_invariant_eval
    (X : LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ × ℝ) Heisenberg3) (p : Heisenberg3)
    (f : C^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), Heisenberg3; ℝ⟯) :
    X f p = X (f.comp ⟨fun g ↦ p * g, contMDiff_const.mul contMDiff_id⟩) 1 := by
  have hinv := congrArg (fun d ↦ d f) (LeftInvariantDerivation.left_invariant' p X)
  rw [hfdifferential_apply] at hinv; exact hinv.symm

private theorem heisenberg_derivation_coords
    (X : LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ × ℝ) Heisenberg3) (p : Heisenberg3) :
    X heisenbergCoord₁ p = X heisenbergCoord₁ 1 + p.x * X heisenbergCoord₃ 1 ∧
      X heisenbergCoord₂ p = X heisenbergCoord₂ 1 ∧
      X heisenbergCoord₃ p = X heisenbergCoord₃ 1 := by
  have hX1 : (X (1 : C^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), Heisenberg3; ℝ⟯)) 1 = 0 := by
    change (X.toDerivation 1) 1 = 0; rw [Derivation.map_one_eq_zero]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [heisenberg_left_invariant_eval]
    have heq : (heisenbergCoord₁.comp ⟨fun g ↦ p * g, contMDiff_const.mul contMDiff_id⟩) =
        p.z • (1 : C^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), Heisenberg3; ℝ⟯) + heisenbergCoord₁ +
          p.x • heisenbergCoord₃ := by
      ext g; change p.z + g.z + p.x * g.y = p.z * 1 + g.z + p.x * g.y; ring
    rw [heq, map_add, map_add, map_smul, map_smul]
    change p.z * (X (1 : C^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), Heisenberg3; ℝ⟯)) 1 +
      X heisenbergCoord₁ 1 + p.x * X heisenbergCoord₃ 1 = _
    rw [hX1]; ring
  · rw [heisenberg_left_invariant_eval]
    have heq : (heisenbergCoord₂.comp ⟨fun g ↦ p * g, contMDiff_const.mul contMDiff_id⟩) =
        p.x • (1 : C^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), Heisenberg3; ℝ⟯) + heisenbergCoord₂ := by
      ext g; change p.x + g.x = p.x * 1 + g.x; ring
    rw [heq, map_add, map_smul]
    change p.x * (X (1 : C^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), Heisenberg3; ℝ⟯)) 1 +
      X heisenbergCoord₂ 1 = _
    rw [hX1]; ring
  · rw [heisenberg_left_invariant_eval]
    have heq : (heisenbergCoord₃.comp ⟨fun g ↦ p * g, contMDiff_const.mul contMDiff_id⟩) =
        p.y • (1 : C^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), Heisenberg3; ℝ⟯) + heisenbergCoord₃ := by
      ext g; change p.y + g.y = p.y * 1 + g.y; ring
    rw [heq, map_add, map_smul]
    change p.y * (X (1 : C^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), Heisenberg3; ℝ⟯)) 1 +
      X heisenbergCoord₃ 1 = _
    rw [hX1]; ring

private theorem heisenberg_derivation_ext
    {X Y : LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ × ℝ) Heisenberg3}
    (h1 : X heisenbergCoord₁ 1 = Y heisenbergCoord₁ 1)
    (h2 : X heisenbergCoord₂ 1 = Y heisenbergCoord₂ 1)
    (h3 : X heisenbergCoord₃ 1 = Y heisenbergCoord₃ 1) : X = Y := by
  let I3 := 𝓘(ℝ, ℝ × ℝ × ℝ)
  let e3 := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I3) (G := Heisenberg3)
  apply e3.injective
  have heval : ∀ (Z : LeftInvariantDerivation I3 Heisenberg3) (f : C^∞⟮I3, Heisenberg3; ℝ⟯),
      Z f 1 = fderiv ℝ (f ∘ TauCeti.HeisenbergGroup.homeomorphProd.symm)
        (0, 0, 0) (e3 Z) := by
    intro Z f
    have hpt : tangentToPointDerivation (I := I3) (1 : Heisenberg3)
          (leftInvariantDerivationEquivGroupLieAlgebra
            (BoundarylessManifold.isInteriorPoint (I := I3)) Z) =
        LeftInvariantDerivation.evalAt (I := I3) (1 : Heisenberg3) Z := by
      rw [leftInvariantDerivationEquivGroupLieAlgebra_apply]
      exact tangentToPointDerivation_pointDerivationEquivTangentSpace
        (I := I3) (1 : Heisenberg3) BoundarylessManifold.isInteriorPoint _
    have hzf : Z f 1 =
        mfderiv I3 𝓘(ℝ, ℝ) f (1 : Heisenberg3) (e3 Z) := by
      have h0 := congrArg (fun d ↦ d f) hpt
      rw [tangentToPointDerivation_apply] at h0
      have he3Z : (e3 Z : ℝ × ℝ × ℝ) =
          leftInvariantDerivationEquivGroupLieAlgebra
            (BoundarylessManifold.isInteriorPoint (I := I3)) Z :=
        leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply Z
      rw [he3Z]
      exact h0.symm
    have hmd : MDifferentiableAt I3 𝓘(ℝ, ℝ) (f : Heisenberg3 → ℝ) (1 : Heisenberg3) :=
      f.contMDiff.mdifferentiableAt (by simp)
    have hchart : (extChartAt 𝓘(ℝ, ℝ) (f (1 : Heisenberg3))) ∘ (f : Heisenberg3 → ℝ) ∘
        (extChartAt I3 (1 : Heisenberg3)).symm =
        f ∘ TauCeti.HeisenbergGroup.homeomorphProd.symm := by
      funext w; simp [I3]
    have hpt0 : (extChartAt I3 (1 : Heisenberg3)) (1 : Heisenberg3) = (0, 0, 0) := by
      simp [I3]
    rw [hzf, hmd.mfderiv_eq_fderiv_extChartAt_conj (y := f (1 : Heisenberg3)) rfl, hchart, hpt0]
    rfl
  have hd2 : ∀ W, W heisenbergCoord₂ 1 = (e3 W).1 := fun W ↦ by
    rw [heval, show (heisenbergCoord₂ ∘ TauCeti.HeisenbergGroup.homeomorphProd.symm) =
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) : ℝ × ℝ × ℝ → ℝ) from by
          ext w; simp [heisenbergCoord₂],
      ContinuousLinearMap.fderiv]; rfl
  have hd3 : ∀ W, W heisenbergCoord₃ 1 = (e3 W).2.1 := fun W ↦ by
    rw [heval, show (heisenbergCoord₃ ∘ TauCeti.HeisenbergGroup.homeomorphProd.symm) =
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) :
          ℝ × ℝ × ℝ → ℝ) from by ext w; simp [heisenbergCoord₃],
      ContinuousLinearMap.fderiv]; rfl
  have hd1 : ∀ W, W heisenbergCoord₁ 1 = (e3 W).2.2 := fun W ↦ by
    rw [heval, show (heisenbergCoord₁ ∘ TauCeti.HeisenbergGroup.homeomorphProd.symm) =
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) :
          ℝ × ℝ × ℝ → ℝ) from by ext w; simp [heisenbergCoord₁],
      ContinuousLinearMap.fderiv]; rfl
  exact Prod.ext (by linarith [hd2 X, hd2 Y])
    (Prod.ext (by linarith [hd3 X, hd3 Y]) (by linarith [hd1 X, hd1 Y]))

/-- The Lie algebra of `Heisenberg3` is 2-step nilpotent (`[[X, Y], Z] = 0`). -/
local instance instIsNilpotentLeftInvariantDerivationHeisenberg3 :
    LieRing.IsNilpotent (LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ × ℝ) Heisenberg3) := by
  let I3 := 𝓘(ℝ, ℝ × ℝ × ℝ)
  have hbracket : ∀ X Y : LeftInvariantDerivation I3 Heisenberg3,
      ⁅X, Y⁆ heisenbergCoord₂ 1 = 0 ∧ ⁅X, Y⁆ heisenbergCoord₃ 1 = 0 := by
    intro X Y
    have hX1 : (X (1 : C^∞⟮I3, Heisenberg3; ℝ⟯)) 1 = 0 := by
      change (X.toDerivation 1) 1 = 0; rw [Derivation.map_one_eq_zero]; rfl
    have hY1 : (Y (1 : C^∞⟮I3, Heisenberg3; ℝ⟯)) 1 = 0 := by
      change (Y.toDerivation 1) 1 = 0; rw [Derivation.map_one_eq_zero]; rfl
    have hYf₂ : Y heisenbergCoord₂ = (Y heisenbergCoord₂ 1) • (1 : C^∞⟮I3, Heisenberg3; ℝ⟯) :=
      DFunLike.ext _ _ fun p ↦ by
        change (Y heisenbergCoord₂) p = (Y heisenbergCoord₂) 1 * 1
        linarith [(heisenberg_derivation_coords Y p).2.1]
    have hXf₂ : X heisenbergCoord₂ = (X heisenbergCoord₂ 1) • (1 : C^∞⟮I3, Heisenberg3; ℝ⟯) :=
      DFunLike.ext _ _ fun p ↦ by
        change (X heisenbergCoord₂) p = (X heisenbergCoord₂) 1 * 1
        linarith [(heisenberg_derivation_coords X p).2.1]
    have hYf₃ : Y heisenbergCoord₃ = (Y heisenbergCoord₃ 1) • (1 : C^∞⟮I3, Heisenberg3; ℝ⟯) :=
      DFunLike.ext _ _ fun p ↦ by
        change (Y heisenbergCoord₃) p = (Y heisenbergCoord₃) 1 * 1
        linarith [(heisenberg_derivation_coords Y p).2.2]
    have hXf₃ : X heisenbergCoord₃ = (X heisenbergCoord₃ 1) • (1 : C^∞⟮I3, Heisenberg3; ℝ⟯) :=
      DFunLike.ext _ _ fun p ↦ by
        change (X heisenbergCoord₃) p = (X heisenbergCoord₃) 1 * 1
        linarith [(heisenberg_derivation_coords X p).2.2]
    refine ⟨?_, ?_⟩
    · change X (Y heisenbergCoord₂) 1 - Y (X heisenbergCoord₂) 1 = 0
      rw [hYf₂, hXf₂, map_smul, map_smul]
      change (Y heisenbergCoord₂ 1) * (X (1 : C^∞⟮I3, Heisenberg3; ℝ⟯)) 1 -
        (X heisenbergCoord₂ 1) * (Y (1 : C^∞⟮I3, Heisenberg3; ℝ⟯)) 1 = 0
      rw [hX1, hY1]; ring
    · change X (Y heisenbergCoord₃) 1 - Y (X heisenbergCoord₃) 1 = 0
      rw [hYf₃, hXf₃, map_smul, map_smul]
      change (Y heisenbergCoord₃ 1) * (X (1 : C^∞⟮I3, Heisenberg3; ℝ⟯)) 1 -
        (X heisenbergCoord₃ 1) * (Y (1 : C^∞⟮I3, Heisenberg3; ℝ⟯)) 1 = 0
      rw [hX1, hY1]; ring
  have h2step : ∀ X Y Z : LeftInvariantDerivation I3 Heisenberg3, ⁅⁅X, Y⁆, Z⁆ = 0 := by
    intro X Y Z
    refine heisenberg_derivation_ext ?_ (hbracket ⁅X, Y⁆ Z).1 (hbracket ⁅X, Y⁆ Z).2
    have hZ1 : (Z (1 : C^∞⟮I3, Heisenberg3; ℝ⟯)) 1 = 0 := by
      change (Z.toDerivation 1) 1 = 0; rw [Derivation.map_one_eq_zero]; rfl
    have hXY1 : (⁅X, Y⁆ (1 : C^∞⟮I3, Heisenberg3; ℝ⟯)) 1 = 0 := by
      change (⁅X, Y⁆.toDerivation 1) 1 = 0; rw [Derivation.map_one_eq_zero]; rfl
    have hZf₁ : Z heisenbergCoord₁ = (Z heisenbergCoord₁ 1) • (1 : C^∞⟮I3, Heisenberg3; ℝ⟯) +
        (Z heisenbergCoord₃ 1) • heisenbergCoord₂ :=
      DFunLike.ext _ _ fun p ↦ by
        change (Z heisenbergCoord₁) p = (Z heisenbergCoord₁) 1 * 1 + (Z heisenbergCoord₃) 1 * p.x
        linarith [(heisenberg_derivation_coords Z p).1]
    have hXYf₁ : ⁅X, Y⁆ heisenbergCoord₁ =
        (⁅X, Y⁆ heisenbergCoord₁ 1) • (1 : C^∞⟮I3, Heisenberg3; ℝ⟯) :=
      DFunLike.ext _ _ fun p ↦ by
        change (⁅X, Y⁆ heisenbergCoord₁) p = (⁅X, Y⁆ heisenbergCoord₁) 1 * 1
        rw [(heisenberg_derivation_coords ⁅X, Y⁆ p).1, (hbracket X Y).2, mul_zero, add_zero,
          mul_one]
    change ⁅X, Y⁆ (Z heisenbergCoord₁) 1 - Z (⁅X, Y⁆ heisenbergCoord₁) 1 = 0
    rw [hZf₁, hXYf₁, map_add, map_smul, map_smul, map_smul]
    change ((Z heisenbergCoord₁ 1) * (⁅X, Y⁆ (1 : C^∞⟮I3, Heisenberg3; ℝ⟯)) 1 +
      (Z heisenbergCoord₃ 1) * (⁅X, Y⁆ heisenbergCoord₂ 1)) -
      (⁅X, Y⁆ heisenbergCoord₁ 1) * (Z (1 : C^∞⟮I3, Heisenberg3; ℝ⟯)) 1 = 0
    rw [hZ1, hXY1, (hbracket X Y).1]; ring
  have hfin : FiniteDimensional ℝ (LeftInvariantDerivation I3 Heisenberg3) :=
    Module.Finite.equiv (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
      (I := I3) (G := Heisenberg3)).toLinearEquiv.symm
  rw [LieAlgebra.isNilpotent_iff_forall (R := ℝ)]
  refine fun X ↦ ⟨2, ?_⟩; ext Y
  rw [pow_two, mul_apply_eq_comp, LieAlgebra.ad_apply, LieAlgebra.ad_apply,
    ← lie_skew X ⁅X, Y⁆, h2step, neg_zero]; rfl

/-- The drift automorphism `f₀` of `Example heisenberg` (`main.tex:1098-1100`). -/
noncomputable def heisenbergExampleDriftAut : Heisenberg3 ≃ₜ* Heisenberg3 where
  toFun p := ⟨p.x, p.x + p.y, p.z + p.x + p.x ^ 2 / 2⟩
  invFun q := ⟨q.x, -q.x + q.y, q.z - q.x - q.x ^ 2 / 2⟩
  left_inv p := by ext <;> dsimp <;> ring
  right_inv q := by ext <;> dsimp <;> ring
  map_mul' p q := by ext <;> dsimp <;> ring
  continuous_toFun := TauCeti.HeisenbergGroup.continuous_iff.mpr
    ⟨TauCeti.HeisenbergGroup.continuous_x,
      TauCeti.HeisenbergGroup.continuous_x.add TauCeti.HeisenbergGroup.continuous_y,
      (TauCeti.HeisenbergGroup.continuous_z.add TauCeti.HeisenbergGroup.continuous_x).add
        ((TauCeti.HeisenbergGroup.continuous_x.pow 2).div_const 2)⟩
  continuous_invFun := TauCeti.HeisenbergGroup.continuous_iff.mpr
    ⟨TauCeti.HeisenbergGroup.continuous_x,
      TauCeti.HeisenbergGroup.continuous_x.neg.add TauCeti.HeisenbergGroup.continuous_y,
      (TauCeti.HeisenbergGroup.continuous_z.sub TauCeti.HeisenbergGroup.continuous_x).sub
        ((TauCeti.HeisenbergGroup.continuous_x.pow 2).div_const 2)⟩

@[simp] theorem heisenbergExampleDriftAut_apply (p : Heisenberg3) :
    heisenbergExampleDriftAut p = ⟨p.x, p.x + p.y, p.z + p.x + p.x ^ 2 / 2⟩ := by
  ext <;> rfl

@[simp] theorem heisenbergExampleDriftAut_symm_apply (q : Heisenberg3) :
    heisenbergExampleDriftAut.symm q = ⟨q.x, -q.x + q.y, q.z - q.x - q.x ^ 2 / 2⟩ := by
  ext <;> rfl

/-- The transition map `f(p, u)` of `Example heisenberg` (`main.tex:1098-1100`). -/
noncomputable def heisenbergExampleMap (p : Heisenberg3) (u : ℝ) : Heisenberg3 :=
  ⟨p.x + u, p.x + p.y - u / 2,
    p.z + p.x + p.x ^ 2 / 2 + u * p.x + u * p.y - u / 2 - u ^ 2 / 3⟩

/-- `Example heisenberg` (`main.tex:1097-1105`): the polynomial discrete-time linear control
system on `Heisenberg3` with control range `U = [-r, r]` (`0 < r`). -/
noncomputable def heisenbergExampleSystem (r : ℝ) (hr : 0 < r) :
    LinearControlSystem 𝓘(ℝ, ℝ × ℝ × ℝ) Heisenberg3 (Set.Icc (-r) r) where
  isCompact_U := isCompact_Icc
  nhds_zero_U := Icc_mem_nhds (by linarith) hr
  f₀ := heisenbergExampleDriftAut
  f := heisenbergExampleMap
  f_zero p := by
    simp only [heisenbergExampleMap, heisenbergExampleDriftAut_apply]; ext <;> dsimp <;> ring
  transl u _ p := by
    simp only [heisenbergExampleMap, heisenbergExampleDriftAut_apply]; ext <;> dsimp <;> ring
  continuousOn_f_one := by
    refine (TauCeti.HeisenbergGroup.continuous_iff.mpr ⟨?_, ?_, ?_⟩).continuousOn <;>
      · dsimp [heisenbergExampleMap]; fun_prop

/-- Formula for the reversed system `f̃_u(p) = f_u⁻¹(1) * f₀⁻¹(p)` of `heisenbergExampleSystem`
(`main.tex:1106`). -/
theorem heisenbergExampleSystem_reverse_f_apply (r : ℝ) (hr : 0 < r)
    (p : Heisenberg3) (u : ℝ) :
    (heisenbergExampleSystem r hr).reverse.f p u =
      ⟨p.x - u, -p.x + p.y + 3 * u / 2,
        p.z - p.x - p.x ^ 2 / 2 + u * p.x - u * p.y + 3 * u / 2 - 2 * u ^ 2 / 3⟩ := by
  rw [LinearControlSystem.reverse_f_apply]
  change heisenbergExampleDriftAut.symm ((heisenbergExampleMap 1 u)⁻¹ * p) = _
  rw [heisenbergExampleDriftAut_symm_apply]; ext <;> dsimp [heisenbergExampleMap] <;> ring

/-- The drift differential `df₀` of `heisenbergExampleSystem` is unipotent (`(df₀ - 1)^2 = 0`),
so `1` is its unique eigenvalue and `G⁰ = ⊤` (`main.tex:1107`). -/
theorem heisenbergExampleSystem_centerSubgroup_eq_top (r : ℝ) (hr : 0 < r) :
    centerSubgroup 𝓘(ℝ, ℝ × ℝ × ℝ) (heisenbergExampleSystem r hr).f₀ = ⊤ := by
  let I3 := 𝓘(ℝ, ℝ × ℝ × ℝ)
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I3 Heisenberg3) :=
    Module.Finite.equiv (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
      (I := I3) (G := Heisenberg3)).toLinearEquiv.symm
  let e3 := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := I3) (G := Heisenberg3)
  let ξ := lieAut I3 heisenbergExampleDriftAut
  let φ := (continuousMulEquivToHom heisenbergExampleDriftAut).toContMDiffMonoidMorphism I3 I3
  let gℝ : (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun w ↦ (w.1, w.1 + w.2.1, w.2.2 + w.1 + w.1 ^ 2 / 2)
  have hg_fderiv : HasFDerivAt gℝ
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) +
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
            (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))))
      (0, 0, 0) := by
    let p₁ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
    let p₂ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    let p₃ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have hsq : HasFDerivAt (fun w : ℝ × ℝ × ℝ ↦ w.1 ^ 2 / 2)
        ((0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ)) (0, 0, 0) := by
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (2 * (0 : ℝ) ^ 1 / 2) (p₁ (0, 0, 0)) :=
        (hasDerivAt_pow 2 (0 : ℝ)).div_const 2
      simpa [p₁, Function.comp_def] using hd.comp_hasFDerivAt (0, 0, 0) p₁.hasFDerivAt
    have h3 : HasFDerivAt (fun w : ℝ × ℝ × ℝ ↦ w.2.2 + w.1 + w.1 ^ 2 / 2)
        (p₃ + p₁ + 0) (0, 0, 0) :=
      (p₃.hasFDerivAt.add p₁.hasFDerivAt).add hsq
    simpa [gℝ, p₁, p₂, p₃] using
      p₁.hasFDerivAt.prodMk ((p₁.hasFDerivAt.add p₂.hasFDerivAt).prodMk h3)
  have hξ_e3 : ∀ X : LeftInvariantDerivation I3 Heisenberg3,
      e3 (ξ X) = ((e3 X).1, (e3 X).1 + (e3 X).2.1, (e3 X).2.2 + (e3 X).1) := by
    intro X
    have h1 := leftInvariantDerivationLinearIsometryEquivModelVectorSpace_lieMap
      (I := I3) (I' := I3) φ X
    have hφ_coe : (φ : Heisenberg3 → Heisenberg3) = heisenbergExampleDriftAut := funext fun p ↦ by
      rw [ContinuousMonoidHom.coe_toContMDiffMonoidMorphism, continuousMulEquivToHom_apply]
    have h1' : e3 (ξ X) =
        mfderiv I3 I3 (φ : Heisenberg3 → Heisenberg3) (1 : Heisenberg3) (e3 X) := by
      dsimp only [e3, ξ]
      rw [lieAut_apply, ContinuousMonoidHom.lieMap_def, h1]
    have hmd : MDifferentiableAt I3 I3 (φ : Heisenberg3 → Heisenberg3) (1 : Heisenberg3) :=
      φ.contMDiff_toFun.mdifferentiableAt (by simp)
    have hchart : (extChartAt I3 (1 : Heisenberg3)) ∘ (φ : Heisenberg3 → Heisenberg3) ∘
        (extChartAt I3 (1 : Heisenberg3)).symm = gℝ := by
      funext w; simp [I3, hφ_coe, gℝ]
    have hpt0 : (extChartAt I3 (1 : Heisenberg3)) (1 : Heisenberg3) = (0, 0, 0) := by
      simp [I3]
    have hL := (hmd.mfderiv_eq_fderiv_extChartAt_conj
      (y := (1 : Heisenberg3)) (by rw [hφ_coe, map_one])).trans
      (by rw [hchart, hpt0]; exact hg_fderiv.fderiv)
    have hL' : (mfderiv I3 I3 (φ : Heisenberg3 → Heisenberg3) (1 : Heisenberg3)) (e3 X) =
        ((e3 X).1, (e3 X).1 + (e3 X).2.1, (e3 X).2.2 + (e3 X).1) := by
      have h0 := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) ↦ L (e3 X)) hL
      refine h0.trans ?_
      simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    exact h1'.trans hL'
  have hunip : ∀ X : LeftInvariantDerivation I3 Heisenberg3, ξ (ξ X) - (2 : ℝ) • ξ X + X = 0 := by
    intro X; apply e3.injective
    simp only [map_add, map_sub, map_smul, map_zero, hξ_e3]
    ext <;> dsimp <;> ring
  let Vℂ := ℂ ⊗[ℝ] LeftInvariantDerivation I3 Heisenberg3
  let ξℂ : Module.End ℂ Vℂ :=
    ((LieEquiv.complexifiedMap ξ : Vℂ →ₗ⁅ℂ⁆ Vℂ) : Module.End ℂ Vℂ)
  have hunipℂ : (ξℂ - 1) ^ 2 = 0 := by
    refine LinearMap.ext fun v ↦ ?_
    induction v using TensorProduct.inductionOn with
    | tmul c X =>
      have hξ_tmul : ξℂ (c ⊗ₜ[ℝ] X) = c ⊗ₜ[ℝ] ξ X := LieEquiv.complexifiedMap_tmul ξ c X
      have h1 : (ξℂ - (1 : Module.End ℂ Vℂ)) (c ⊗ₜ[ℝ] X) = c ⊗ₜ[ℝ] (ξ X - X) := by
        rw [LinearMap.sub_apply, hξ_tmul, one_apply_eq_self, TensorProduct.tmul_sub]
      have h2 : ((ξℂ - (1 : Module.End ℂ Vℂ)) ^ 2) (c ⊗ₜ[ℝ] X) =
          c ⊗ₜ[ℝ] (ξ (ξ X) - (2 : ℝ) • ξ X + X) := by
        have hξ_tmul2 : ξℂ (c ⊗ₜ[ℝ] (ξ X - X)) = c ⊗ₜ[ℝ] (ξ (ξ X) - ξ X) := by
          change ξ.complexifiedMap (c ⊗ₜ[ℝ] (ξ X - X)) = _
          rw [LieEquiv.complexifiedMap_tmul, map_sub]
        rw [pow_two, mul_apply_eq_comp, h1, LinearMap.sub_apply, one_apply_eq_self, hξ_tmul2,
          two_smul]
        simp only [TensorProduct.tmul_sub, TensorProduct.tmul_add]
        abel
      rw [h2, hunip X, TensorProduct.tmul_zero, LinearMap.zero_apply]
    | add x y ihx ihy => simp [map_add, ihx, ihy]
  have hker_eq_bot : ∀ α : ℂ, α ≠ 1 → Module.End.maxGenEigenspace ξℂ α = ⊥ := by
    intro α hα; rw [eq_bot_iff]; intro v hv
    rw [Module.End.mem_maxGenEigenspace] at hv; obtain ⟨k, hk⟩ := hv
    have hinj : Function.Injective (ξℂ - α • (1 : Module.End ℂ Vℂ)) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro w hw
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self] at hw
      have hw1 : (ξℂ - (1 : Module.End ℂ Vℂ)) w = (α - 1) • w := by
        rw [LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero.mp hw, sub_smul, one_smul]
      have hw2 : ((ξℂ - (1 : Module.End ℂ Vℂ)) ^ 2) w = ((α - 1) ^ 2) • w := by
        rw [pow_two, mul_apply_eq_comp, hw1, map_smul, hw1, smul_smul, ← pow_two]
      rw [hunipℂ, LinearMap.zero_apply] at hw2
      exact (smul_eq_zero.mp hw2.symm).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hα))
    have hpow_inj : Function.Injective ((ξℂ - α • (1 : Module.End ℂ Vℂ)) ^ k) := by
      clear hk v
      induction k with
      | zero => exact Function.injective_id
      | succ k ih =>
        intro x y hxy
        simp only [pow_succ, mul_apply_eq_comp] at hxy
        exact hinj (ih hxy)
    rw [Submodule.mem_bot]; exact hpow_inj (hk.trans (map_zero _).symm)
  have hunst_bot : ξ.unstableSubalgebra = ⊥ := by
    rw [eq_bot_iff]; intro X hX; rw [LieEquiv.unstableSubalgebra_def] at hX
    have hsup : (⨆ α : {α : ℂ // 1 < ‖α‖}, Module.End.maxGenEigenspace ξℂ α.1) = ⊥ :=
      iSup_eq_bot.mpr fun ⟨α, hα⟩ ↦ hker_eq_bot α (fun h ↦ by simp [h] at hα)
    change (1 : ℂ) ⊗ₜ[ℝ] X ∈ ⨆ α : {α : ℂ // 1 < ‖α‖}, Module.End.maxGenEigenspace ξℂ α.1 at hX
    rw [hsup, Submodule.mem_bot] at hX
    simpa only [TauCeti.realPart_one_tmul, map_zero, LieSubalgebra.mem_bot] using
      congrArg (TauCeti.realPart (LeftInvariantDerivation I3 Heisenberg3)) hX
  have hstab_bot : ξ.stableSubalgebra = ⊥ := by
    rw [eq_bot_iff]; intro X hX; rw [LieEquiv.stableSubalgebra_def] at hX
    have hsup : (⨆ α : {α : ℂ // ‖α‖ < 1}, Module.End.maxGenEigenspace ξℂ α.1) = ⊥ :=
      iSup_eq_bot.mpr fun ⟨α, hα⟩ ↦ hker_eq_bot α (fun h ↦ by simp [h] at hα)
    change (1 : ℂ) ⊗ₜ[ℝ] X ∈ ⨆ α : {α : ℂ // ‖α‖ < 1}, Module.End.maxGenEigenspace ξℂ α.1 at hX
    rw [hsup, Submodule.mem_bot] at hX
    simpa only [TauCeti.realPart_one_tmul, map_zero, LieSubalgebra.mem_bot] using
      congrArg (TauCeti.realPart (LeftInvariantDerivation I3 Heisenberg3)) hX
  have hcent_top : ξ.centerSubalgebra = ⊤ := by
    have hall := ξ.iSup_unstable_center_stable
    rw [hunst_bot, hstab_bot] at hall
    simp only [LieSubalgebra.bot_toSubmodule, bot_sup_eq, sup_bot_eq] at hall
    ext X; simp only [LieSubalgebra.mem_top, iff_true]
    rw [← LieSubalgebra.mem_toSubmodule, hall]; trivial
  ext g; simp only [Subgroup.mem_top, iff_true]
  obtain ⟨X, rfl⟩ := (lieExp_bijective_of_nilpotent I3 (G := Heisenberg3)).surjective g
  rw [centerSubgroup_def]
  refine Subgroup.subset_closure ⟨X, ?_, rfl⟩
  change X ∈ ξ.centerSubalgebra; rw [hcent_top]; trivial

/-- Lyapunov polynomial `V(x₁, x₂, x₃) = x₁ - x₃ - x₂ x₃ - x₂² / 4` witnessing non-controllability
of `heisenbergExampleSystem` (`main.tex:1098-1108`). -/
noncomputable def heisenbergLyapunov (p : Heisenberg3) : ℝ :=
  p.z - p.y - p.x * p.y - p.x ^ 2 / 4

private theorem heisenbergLyapunov_one : heisenbergLyapunov 1 = 0 := by
  simp [heisenbergLyapunov]

private theorem heisenbergExampleMap_lyapunov_step (p : Heisenberg3) (u : ℝ) :
    heisenbergLyapunov (heisenbergExampleMap p u) =
      heisenbergLyapunov p - p.x ^ 2 / 2 - u ^ 2 / 12 := by
  simp only [heisenbergLyapunov, heisenbergExampleMap]; ring

private theorem heisenbergExampleSystem_lyapunov_traj (r : ℝ) (hr : 0 < r)
    (k : ℕ) (u : ControlSeq (Set.Icc (-r) r)) :
    heisenbergLyapunov ((heisenbergExampleSystem r hr).traj k 1 u) ≤ 0 := by
  induction k with
  | zero => simp [heisenbergLyapunov_one]
  | succ k ih =>
    rw [LinearControlSystem.traj_succ]
    change heisenbergLyapunov
      (heisenbergExampleMap ((heisenbergExampleSystem r hr).traj k 1 u) (u k).1) ≤ 0
    rw [heisenbergExampleMap_lyapunov_step]
    nlinarith [sq_nonneg ((heisenbergExampleSystem r hr).traj k 1 u).x, sq_nonneg (u k).1]

/-- Reachable points of `heisenbergExampleSystem` satisfy `V(p) ≤ 0`. -/
theorem heisenbergExampleSystem_reachable_one_subset (r : ℝ) (hr : 0 < r) :
    (heisenbergExampleSystem r hr).reachable 1 ⊆ {p : Heisenberg3 | heisenbergLyapunov p ≤ 0} := by
  intro p hp
  rw [LinearControlSystem.reachable_def, DiscreteControlSystem.mem_reachable_iff] at hp
  obtain ⟨k, _, hkp⟩ := hp
  rw [DiscreteControlSystem.mem_reachableAt_iff] at hkp
  obtain ⟨u, rfl⟩ := hkp
  rw [← (heisenbergExampleSystem r hr).traj_def]
  exact heisenbergExampleSystem_lyapunov_traj r hr k u

/-- Case-2 refutation of `Example heisenberg` (`main.tex:1087-1108`): for every `r > 0` and
`U = [-r, r]`, the reachable set `ℛ(1)` of `heisenbergExampleSystem r hr` fails to be open
because `⟨0, 0, ε⟩ ∉ ℛ(1)` for all `ε > 0`. -/
theorem heisenbergExampleSystem_not_isOpen_reachable (r : ℝ) (hr : 0 < r) :
    ¬ IsOpen ((heisenbergExampleSystem r hr).reachable 1) := by
  intro hopen
  have hnhds : {p : Heisenberg3 | heisenbergLyapunov p ≤ 0} ∈ 𝓝 (1 : Heisenberg3) :=
    Filter.mem_of_superset (hopen.mem_nhds (heisenbergExampleSystem r hr).one_mem_reachable)
      (heisenbergExampleSystem_reachable_one_subset r hr)
  have hcont : Continuous fun t : ℝ ↦ (⟨0, 0, t⟩ : Heisenberg3) :=
    TauCeti.HeisenbergGroup.continuous_iff.mpr
      ⟨continuous_const, continuous_const, continuous_id⟩
  have h0 : (fun t : ℝ ↦ (⟨0, 0, t⟩ : Heisenberg3)) 0 = (1 : Heisenberg3) := rfl
  have hev : ∀ᶠ t : ℝ in 𝓝 0, t ≤ 0 := by
    filter_upwards [(hcont.continuousAt.preimage_mem_nhds (h0 ▸ hnhds))] with t ht
    simpa [heisenbergLyapunov] using ht
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hev
  have hpt : ε / 2 ≤ 0 := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hε).le]; linarith)
  linarith

/-- Case-2 refutation of `Example heisenberg` (`main.tex:1087-1108`): for every `r > 0` and
`U = [-r, r]`, `heisenbergExampleSystem r hr` is not controllable (`⟨0, 0, 1⟩ ∉ ℛ(1)`). -/
theorem heisenbergExampleSystem_not_isControllable (r : ℝ) (hr : 0 < r) :
    ¬ (heisenbergExampleSystem r hr).IsControllable := by
  intro hctrl
  rw [LinearControlSystem.isControllable_def, DiscreteControlSystem.isControllable_def] at hctrl
  have hmem : (⟨0, 0, 1⟩ : Heisenberg3) ∈ (heisenbergExampleSystem r hr).reachable 1 := by
    rw [LinearControlSystem.reachable_def, hctrl 1]; trivial
  have hV := heisenbergExampleSystem_reachable_one_subset r hr hmem
  norm_num [heisenbergLyapunov] at hV

/-- Joint standing-hypothesis witness for `Example heisenberg` (`main.tex:1087-1108`) with
`U = [-1, 1]`: all standing hypotheses of `Theorem controlnilpotent` hold on `Heisenberg3`, yet
`ℛ(1)` is not open and the system is not controllable. -/
theorem heisenbergExampleSystem_valid :
    let U : Set ℝ := Set.Icc (-1 : ℝ) 1
    let sys := heisenbergExampleSystem 1 zero_lt_one
    IsCompact U ∧ IsConnected U ∧ Convex ℝ U ∧ U ∈ 𝓝 (0 : ℝ) ∧
      ConnectedSpace Heisenberg3 ∧ SimplyConnectedSpace Heisenberg3 ∧
      LieRing.IsNilpotent (LeftInvariantDerivation 𝓘(ℝ, ℝ × ℝ × ℝ) Heisenberg3) ∧
      centerSubgroup 𝓘(ℝ, ℝ × ℝ × ℝ) sys.f₀ = ⊤ ∧
      ¬ IsOpen (sys.reachable 1) ∧ ¬ sys.IsControllable :=
  ⟨isCompact_Icc, isConnected_Icc (by norm_num), convex_Icc (-1) 1,
    Icc_mem_nhds (by norm_num) (by norm_num), inferInstance, inferInstance, inferInstance,
    heisenbergExampleSystem_centerSubgroup_eq_top 1 zero_lt_one,
    heisenbergExampleSystem_not_isOpen_reachable 1 zero_lt_one,
    heisenbergExampleSystem_not_isControllable 1 zero_lt_one⟩

/-- Sharp repair of `Example heisenberg` (`main.tex:1098-1100`): replacing `- u² / 3` by
`+ u² / 3` in the central coordinate yields a controllable polynomial linear control system on
`Heisenberg3`. -/
noncomputable def heisenbergRepairedMap (p : Heisenberg3) (u : ℝ) : Heisenberg3 :=
  ⟨p.x + u, p.x + p.y - u / 2,
    p.z + p.x + p.x ^ 2 / 2 + u * p.x + u * p.y - u / 2 + u ^ 2 / 3⟩

/-- Repaired linear control system on `Heisenberg3` with `U = [-r, r]` (`0 < r`). -/
noncomputable def heisenbergRepairedSystem (r : ℝ) (hr : 0 < r) :
    LinearControlSystem 𝓘(ℝ, ℝ × ℝ × ℝ) Heisenberg3 (Set.Icc (-r) r) where
  isCompact_U := isCompact_Icc
  nhds_zero_U := Icc_mem_nhds (by linarith) hr
  f₀ := heisenbergExampleDriftAut
  f := heisenbergRepairedMap
  f_zero p := by
    simp only [heisenbergRepairedMap, heisenbergExampleDriftAut_apply]; ext <;> dsimp <;> ring
  transl u _ p := by
    simp only [heisenbergRepairedMap, heisenbergExampleDriftAut_apply]; ext <;> dsimp <;> ring
  continuousOn_f_one := by
    refine (TauCeti.HeisenbergGroup.continuous_iff.mpr ⟨?_, ?_, ?_⟩).continuousOn <;>
      · dsimp [heisenbergRepairedMap]; fun_prop

/-- Formula for the reversed system `f̃_u(p) = f_u⁻¹(1) * f₀⁻¹(p)` of
`heisenbergRepairedSystem`. -/
theorem heisenbergRepairedSystem_reverse_f_apply (r : ℝ) (hr : 0 < r)
    (p : Heisenberg3) (u : ℝ) :
    (heisenbergRepairedSystem r hr).reverse.f p u =
      ⟨p.x - u, -p.x + p.y + 3 * u / 2,
        p.z - p.x - p.x ^ 2 / 2 + u * p.x - u * p.y + 3 * u / 2 - 4 * u ^ 2 / 3⟩ := by
  rw [LinearControlSystem.reverse_f_apply]
  change heisenbergExampleDriftAut.symm ((heisenbergRepairedMap 1 u)⁻¹ * p) = _
  rw [heisenbergExampleDriftAut_symm_apply]; ext <;> dsimp [heisenbergRepairedMap] <;> ring

/-- The drift differential `df₀` of `heisenbergRepairedSystem` is unipotent, so `G⁰ = ⊤`. -/
theorem heisenbergRepairedSystem_centerSubgroup_eq_top (r : ℝ) (hr : 0 < r) :
    centerSubgroup 𝓘(ℝ, ℝ × ℝ × ℝ) (heisenbergRepairedSystem r hr).f₀ = ⊤ :=
  heisenbergExampleSystem_centerSubgroup_eq_top r hr

private noncomputable def heisenbergRepairedFwdEquiv (c : ℝ) (hc : c ≠ 0) :
    (Fin 3 → ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun h ↦
        (h 0 * (11 / 2 - 7 * c / 3) + h 1 * (5 / 2 - 17 * c / 6) + h 2 * (-1 / 2 - 7 * c / 6),
         h 0 + h 1 + h 2, h 0 * (11 / 2) + h 1 * (5 / 2) + h 2 * (-1 / 2))
      invFun := fun y ↦
        let s := 1 / (13 * c)
        ![s * (6 * (y.1 - y.2.2) + c * (26 / 3 * y.2.1 + 10 / 3 * y.2.2)),
          s * (-12 * (y.1 - y.2.2) + c * (-91 / 6 * y.2.1 - 7 / 3 * y.2.2)),
          s * (6 * (y.1 - y.2.2) + c * (39 / 2 * y.2.1 - y.2.2))]
      left_inv := fun h ↦ by ext i; fin_cases i <;> dsimp <;> field_simp <;> ring
      right_inv := fun y ↦ by ext <;> dsimp <;> field_simp <;> ring
      map_add' := fun h k ↦ by ext <;> dsimp <;> ring
      map_smul' := fun a h ↦ by ext <;> dsimp <;> ring }

private noncomputable def heisenbergRepairedRevEquiv (c : ℝ) (hc : c ≠ 0) :
    (Fin 3 → ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun h ↦
        (h 0 * (15 / 2 + 7 * c / 6) + h 1 * (9 / 2 + 17 * c / 6) + h 2 * (3 / 2 + 7 * c / 3),
         -h 0 - h 1 - h 2, h 0 * (15 / 2) + h 1 * (9 / 2) + h 2 * (3 / 2))
      invFun := fun y ↦
        let s := 1 / (13 * c)
        ![s * (-6 * (y.1 - y.2.2) + c * (-25 / 2 * y.2.1 + y.2.2)),
          s * (12 * (y.1 - y.2.2) + c * (63 / 2 * y.2.1 + 7 / 3 * y.2.2)),
          s * (-6 * (y.1 - y.2.2) + c * (-32 * y.2.1 - 10 / 3 * y.2.2))]
      left_inv := fun h ↦ by ext i; fin_cases i <;> dsimp <;> field_simp <;> ring
      right_inv := fun y ↦ by ext <;> dsimp <;> field_simp <;> ring
      map_add' := fun h k ↦ by ext <;> dsimp <;> ring
      map_smul' := fun a h ↦ by ext <;> dsimp <;> ring }

private noncomputable def heisenbergPolyStep
    (a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃ : ℝ) (z : (ℝ × ℝ × ℝ) × ℝ) : ℝ × ℝ × ℝ :=
  (z.1.1 + a₁ * z.1.2.1 + b₁ * z.1.2.1 ^ 2 + c₁ * z.2 * z.1.2.1 + d₁ * z.2 * z.1.2.2 +
     e₁ * z.2 + f₁ * z.2 ^ 2,
   z.1.2.1 + g₂ * z.2,
   h₃ * z.1.2.1 + z.1.2.2 + i₃ * z.2)

private noncomputable def heisenbergStepCLM
    (a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃ : ℝ) (z : ℝ × ℝ × ℝ) (u : ℝ) :
    ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  let p₁ : ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ)
  let p₂ : ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ)
  let p₃ : ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ)
  let pu : ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) ℝ
  (p₁ + (a₁ + 2 * b₁ * z.2.1 + c₁ * u) • p₂ + (d₁ * u) • p₃ +
      (c₁ * z.2.1 + d₁ * z.2.2 + e₁ + 2 * f₁ * u) • pu).prod
    ((p₂ + g₂ • pu).prod (h₃ • p₂ + p₃ + i₃ • pu))

@[simp]
private theorem heisenbergStepCLM_apply
    (a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃ : ℝ) (z : ℝ × ℝ × ℝ) (u : ℝ) (d : (ℝ × ℝ × ℝ) × ℝ) :
    heisenbergStepCLM a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃ z u d =
      (d.1.1 + (a₁ + 2 * b₁ * z.2.1 + c₁ * u) * d.1.2.1 + d₁ * u * d.1.2.2 +
        (c₁ * z.2.1 + d₁ * z.2.2 + e₁ + 2 * f₁ * u) * d.2,
       d.1.2.1 + g₂ * d.2,
       h₃ * d.1.2.1 + d.1.2.2 + i₃ * d.2) := by
  simp only [heisenbergStepCLM, ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]

private theorem heisenbergPolyStep_hasFDerivAt (a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃ : ℝ)
    (z : ℝ × ℝ × ℝ) (u : ℝ) :
    HasFDerivAt (heisenbergPolyStep a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃)
      (heisenbergStepCLM a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃ z u) (z, u) := by
  let p₁ : ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ)
  let p₂ : ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ)
  let p₃ : ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ)
  let pu : ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) ℝ
  have h1 := p₁.hasFDerivAt (x := (z, u))
  have h2 := p₂.hasFDerivAt (x := (z, u))
  have h3 := p₃.hasFDerivAt (x := (z, u))
  have hu := pu.hasFDerivAt (x := (z, u))
  have h2sq : HasFDerivAt (fun w : (ℝ × ℝ × ℝ) × ℝ ↦ w.1.2.1 ^ 2)
      ((2 * z.2.1) • p₂) (z, u) := by
    have hd := (hasDerivAt_pow 2 (p₂ (z, u))).comp_hasFDerivAt (z, u) h2
    simpa [p₂, Function.comp_def] using hd
  have husq : HasFDerivAt (fun w : (ℝ × ℝ × ℝ) × ℝ ↦ w.2 ^ 2)
      ((2 * u) • pu) (z, u) := by
    have hd := (hasDerivAt_pow 2 (pu (z, u))).comp_hasFDerivAt (z, u) hu
    simpa [pu, Function.comp_def] using hd
  have hc1 : HasFDerivAt
      (fun w : (ℝ × ℝ × ℝ) × ℝ ↦ w.1.1 + a₁ * w.1.2.1 + b₁ * w.1.2.1 ^ 2 +
        c₁ * w.2 * w.1.2.1 + d₁ * w.2 * w.1.2.2 + e₁ * w.2 + f₁ * w.2 ^ 2)
      ((a₁ + 2 * b₁ * z.2.1 + c₁ * u) • p₂ + (d₁ * u) • p₃ +
        (c₁ * z.2.1 + d₁ * z.2.2 + e₁ + 2 * f₁ * u) • pu + p₁) (z, u) := by
    have hmul1 : HasFDerivAt (fun w : (ℝ × ℝ × ℝ) × ℝ ↦ c₁ * w.2 * w.1.2.1)
        ((c₁ * u) • p₂ + (c₁ * z.2.1) • pu) (z, u) := by
      have hm := (hu.const_mul c₁).mul h2
      have hdm : ((c₁ * pu (z, u)) • p₂ + p₂ (z, u) • (c₁ • pu)) =
          (c₁ * u) • p₂ + (c₁ * z.2.1) • pu := by
        apply ContinuousLinearMap.ext; intro v
        simp [p₂, pu, smul_eq_mul]; ring
      rw [← hdm]
      exact hm
    have hmul2 : HasFDerivAt (fun w : (ℝ × ℝ × ℝ) × ℝ ↦ d₁ * w.2 * w.1.2.2)
        ((d₁ * u) • p₃ + (d₁ * z.2.2) • pu) (z, u) := by
      have hm := (hu.const_mul d₁).mul h3
      have hdm : ((d₁ * pu (z, u)) • p₃ + p₃ (z, u) • (d₁ • pu)) =
          (d₁ * u) • p₃ + (d₁ * z.2.2) • pu := by
        apply ContinuousLinearMap.ext; intro v
        simp [p₃, pu, smul_eq_mul]; ring
      rw [← hdm]
      exact hm
    have hsum := (((((h1.add (h2.const_mul a₁)).add (h2sq.const_mul b₁)).add hmul1).add
      hmul2).add (hu.const_mul e₁)).add (husq.const_mul f₁)
    have hlin : p₁ + a₁ • p₂ + b₁ • ((2 * z.2.1) • p₂) + ((c₁ * u) • p₂ + (c₁ * z.2.1) • pu) +
        ((d₁ * u) • p₃ + (d₁ * z.2.2) • pu) + e₁ • pu + f₁ • ((2 * u) • pu) =
        (a₁ + 2 * b₁ * z.2.1 + c₁ * u) • p₂ + (d₁ * u) • p₃ +
          (c₁ * z.2.1 + d₁ * z.2.2 + e₁ + 2 * f₁ * u) • pu + p₁ := by
      apply ContinuousLinearMap.ext; intro v; simp [smul_eq_mul]; ring
    rw [← hlin]
    exact hsum
  have hc2 := h2.add (hu.const_mul g₂)
  have hc3 := ((h2.const_mul h₃).add h3).add (hu.const_mul i₃)
  have hprod := hc1.prodMk (hc2.prodMk hc3)
  have heq : (((a₁ + 2 * b₁ * z.2.1 + c₁ * u) • p₂ + (d₁ * u) • p₃ +
        (c₁ * z.2.1 + d₁ * z.2.2 + e₁ + 2 * f₁ * u) • pu + p₁).prod
      ((p₂ + g₂ • pu).prod (h₃ • p₂ + p₃ + i₃ • pu))) =
      heisenbergStepCLM a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃ z u := by
    apply ContinuousLinearMap.ext; intro v
    simp only [heisenbergStepCLM_apply, ContinuousLinearMap.prod_apply, add_apply, smul_apply, p₁,
      p₂, p₃, pu, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ext <;> ring
  rw [← heq]
  exact hprod

private theorem heisenbergPolyStep_contDiff (a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃ : ℝ) :
    ContDiff ℝ ∞ (heisenbergPolyStep a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃) := by
  have hx₁ : ContDiff ℝ ∞ (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ z.1.1) := contDiff_fst.comp contDiff_fst
  have hx₂ : ContDiff ℝ ∞ (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ z.1.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have hx₃ : ContDiff ℝ ∞ (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ z.1.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  have hu : ContDiff ℝ ∞ (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ z.2) := contDiff_snd
  unfold heisenbergPolyStep
  exact ((((((hx₁.add (contDiff_const.mul hx₂)).add (contDiff_const.mul (hx₂.pow 2))).add
    ((contDiff_const.mul hu).mul hx₂)).add ((contDiff_const.mul hu).mul hx₃)).add
    (contDiff_const.mul hu)).add (contDiff_const.mul (hu.pow 2))).prodMk
    ((hx₂.add (contDiff_const.mul hu)).prodMk
      (((contDiff_const.mul hx₂).add hx₃).add (contDiff_const.mul hu)))

private theorem heisenberg_sevenStep_open (r : ℝ)
    (sys' : LinearControlSystem 𝓘(ℝ, ℝ × ℝ × ℝ) Heisenberg3 (Set.Icc (-r) r))
    (a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃ : ℝ)
    (hstep_eq : ∀ p : Heisenberg3, ∀ u : ℝ,
      h3ProdHomeo (sys'.f p u) =
        heisenbergPolyStep a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃ (h3ProdHomeo p, u))
    (q₁ q₂ q₄ q₅ : ℝ) (w₀ : Fin 3 → ℝ)
    (hq₁ : q₁ ∈ Set.Ioo (-r) r) (hq₂ : q₂ ∈ Set.Ioo (-r) r)
    (hq₄ : q₄ ∈ Set.Ioo (-r) r) (hq₅ : q₅ ∈ Set.Ioo (-r) r)
    (hw₀ : ∀ i : Fin 3, w₀ i ∈ Set.Ioo (-r) r)
    (L : (Fin 3 → ℝ) ≃L[ℝ] ℝ × ℝ × ℝ)
    (hzero : let step := heisenbergPolyStep a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃
      let s₁ := step (((0 : ℝ), (0 : ℝ), (0 : ℝ)), w₀ 0)
      let s₂ := step (s₁, q₁)
      let s₃ := step (s₂, q₂)
      let s₄ := step (s₃, w₀ 1)
      let s₅ := step (s₄, q₄)
      let s₆ := step (s₅, q₅)
      step (s₆, w₀ 2) = (0, 0, 0))
    (hlin : let step := heisenbergPolyStep a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃
      let dstep := heisenbergStepCLM a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃
      let s₁ := step (((0 : ℝ), (0 : ℝ), (0 : ℝ)), w₀ 0)
      let s₂ := step (s₁, q₁)
      let s₃ := step (s₂, q₂)
      let s₄ := step (s₃, w₀ 1)
      let s₅ := step (s₄, q₄)
      let s₆ := step (s₅, q₅)
      let p₀ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
      let p₁ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
      let p₂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
      let D₁ := (dstep (0, 0, 0) (w₀ 0)).comp ((0 : (Fin 3 → ℝ) →L[ℝ] ℝ × ℝ × ℝ).prod p₀)
      let D₂ := (dstep s₁ q₁).comp (D₁.prod 0)
      let D₃ := (dstep s₂ q₂).comp (D₂.prod 0)
      let D₄ := (dstep s₃ (w₀ 1)).comp (D₃.prod p₁)
      let D₅ := (dstep s₄ q₄).comp (D₄.prod 0)
      let D₆ := (dstep s₅ q₅).comp (D₅.prod 0)
      let D₇ := (dstep s₆ (w₀ 2)).comp (D₆.prod p₂)
      D₇ = (L : (Fin 3 → ℝ) →L[ℝ] ℝ × ℝ × ℝ)) :
    (1 : Heisenberg3) ∈ interior (sys'.reachable 1) := by
  let step := heisenbergPolyStep a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃
  let dstep := heisenbergStepCLM a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃
  let p₀ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let p₁ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  let p₂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  let s₁ := step (((0 : ℝ), (0 : ℝ), (0 : ℝ)), w₀ 0)
  let s₂ := step (s₁, q₁)
  let s₃ := step (s₂, q₂)
  let s₄ := step (s₃, w₀ 1)
  let s₅ := step (s₄, q₄)
  let s₆ := step (s₅, q₅)
  let ctrl : (Fin 3 → ℝ) → Fin 7 → ℝ := fun v i ↦ match i with
    | 0 => v 0 | 1 => q₁ | 2 => q₂ | 3 => v 1 | 4 => q₄ | 5 => q₅ | 6 => v 2
  let F : (Fin 3 → ℝ) → ℝ × ℝ × ℝ := fun v ↦
    step (step (step (step (step (step (step ((0, 0, 0), v 0), q₁), q₂), v 1), q₄), q₅), v 2)
  have hF_eq : (fun v : Fin 3 → ℝ ↦
      h3ProdHomeo (sys'.toDiscreteControlSystem.finTraj 7 1 (ctrl v))) = F := by
    funext v
    simp only [DiscreteControlSystem.finTraj_succ, DiscreteControlSystem.finTraj_zero,
      Fin.init_def, sys'.toDiscreteControlSystem_f, hstep_eq]
    rfl
  have hcd := heisenbergPolyStep_contDiff a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃
  have hF_diff : ContDiff ℝ ∞ F :=
    hcd.comp ((hcd.comp ((hcd.comp ((hcd.comp ((hcd.comp ((hcd.comp
      ((hcd.comp (contDiff_const.prodMk p₀.contDiff)).prodMk contDiff_const)).prodMk
      contDiff_const)).prodMk p₁.contDiff)).prodMk contDiff_const)).prodMk
      contDiff_const)).prodMk p₂.contDiff)
  have hd₁ := (heisenbergPolyStep_hasFDerivAt a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃
    ((0 : ℝ), (0 : ℝ), (0 : ℝ)) (w₀ 0)).comp w₀
    ((hasFDerivAt_const ((0 : ℝ), (0 : ℝ), (0 : ℝ)) w₀).prodMk (p₀.hasFDerivAt (x := w₀)))
  have hd₂ := (heisenbergPolyStep_hasFDerivAt a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃ s₁ q₁).comp
    w₀ (hd₁.prodMk (hasFDerivAt_const q₁ w₀))
  have hd₃ := (heisenbergPolyStep_hasFDerivAt a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃ s₂ q₂).comp
    w₀ (hd₂.prodMk (hasFDerivAt_const q₂ w₀))
  have hd₄ := (heisenbergPolyStep_hasFDerivAt a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃ s₃ (w₀ 1)).comp
    w₀ (hd₃.prodMk (p₁.hasFDerivAt (x := w₀)))
  have hd₅ := (heisenbergPolyStep_hasFDerivAt a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃ s₄ q₄).comp
    w₀ (hd₄.prodMk (hasFDerivAt_const q₄ w₀))
  have hd₆ := (heisenbergPolyStep_hasFDerivAt a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃ s₅ q₅).comp
    w₀ (hd₅.prodMk (hasFDerivAt_const q₅ w₀))
  have hd₇ := (heisenbergPolyStep_hasFDerivAt a₁ b₁ c₁ d₁ e₁ f₁ g₂ h₃ i₃ s₆ (w₀ 2)).comp
    w₀ (hd₆.prodMk (p₂.hasFDerivAt (x := w₀)))
  have hF_fderiv : HasFDerivAt F (L : (Fin 3 → ℝ) →L[ℝ] ℝ × ℝ × ℝ) w₀ := by
    rw [← hlin]; exact hd₇
  have hstrict : HasStrictFDerivAt F (L : (Fin 3 → ℝ) →L[ℝ] ℝ × ℝ × ℝ) w₀ := by
    have hs := hF_diff.hasStrictFDerivAt (by simp) (x := w₀)
    rwa [← hF_fderiv.unique hs.hasFDerivAt] at hs
  let φ := hstrict.toOpenPartialHomeomorph F
  let W : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Ioo (-r) r)
  have hopen_img : IsOpen (φ '' (φ.source ∩ W)) :=
    φ.isOpen_image_of_subset_source
      (φ.open_source.inter (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo))
      Set.inter_subset_left
  refine interior_maximal ?_ (hopen_img.preimage h3ProdHomeo.continuous)
    ⟨w₀, ⟨hstrict.mem_toOpenPartialHomeomorph_source, fun i _ ↦ hw₀ i⟩, hzero⟩
  rintro p ⟨v, ⟨_, hvW⟩, hvp⟩
  rw [sys'.reachable_def, DiscreteControlSystem.mem_reachable_iff]
  refine ⟨7, by omega, (DiscreteControlSystem.mem_reachableAt_iff
    sys'.toDiscreteControlSystem).mpr ?_⟩
  have hctrl_in : ∀ i : Fin 7, ctrl v i ∈ Set.Icc (-r) r := fun i ↦ by
    fin_cases i
    · exact Set.Ioo_subset_Icc_self (hvW 0 trivial)
    · exact Set.Ioo_subset_Icc_self hq₁
    · exact Set.Ioo_subset_Icc_self hq₂
    · exact Set.Ioo_subset_Icc_self (hvW 1 trivial)
    · exact Set.Ioo_subset_Icc_self hq₄
    · exact Set.Ioo_subset_Icc_self hq₅
    · exact Set.Ioo_subset_Icc_self (hvW 2 trivial)
  let vSeq : ControlSeq (Set.Icc (-r) r) := fun j ↦
    if hj : j < 7 then ⟨ctrl v ⟨j, hj⟩, hctrl_in ⟨j, hj⟩⟩ else ⟨0, sys'.zero_mem_U⟩
  refine ⟨vSeq, ?_⟩
  have hp_eq : p = sys'.toDiscreteControlSystem.finTraj 7 1 (ctrl v) :=
    h3ProdHomeo.injective (hvp.symm.trans (congrFun hF_eq.symm v))
  rw [hp_eq]
  exact (sys'.toDiscreteControlSystem.finTraj_eq_traj 7 1 (ctrl v) vSeq fun i ↦ by
    simp [vSeq, i.isLt]).symm

/-- Openness of `ℛ(1)` and `𝒞(1)` for the repaired system `heisenbergRepairedSystem`. -/
theorem heisenbergRepairedSystem_isOpen_reachable_and_controllable (r : ℝ) (hr : 0 < r) :
    IsOpen ((heisenbergRepairedSystem r hr).reachable 1) ∧
      IsOpen ((heisenbergRepairedSystem r hr).controllable 1) := by
  let sys := heisenbergRepairedSystem r hr
  let c : ℝ := r / 4
  have hc_def : c = r / 4 := rfl
  have hc_ne : c ≠ 0 := by rw [hc_def]; linarith
  have h1_in : c ∈ Set.Ioo (-r) r := ⟨by rw [hc_def]; linarith, by rw [hc_def]; linarith⟩
  have hm1_in : -c ∈ Set.Ioo (-r) r := ⟨by rw [hc_def]; linarith, by rw [hc_def]; linarith⟩
  have h2_in : 2 * c ∈ Set.Ioo (-r) r := ⟨by rw [hc_def]; linarith, by rw [hc_def]; linarith⟩
  have hm2_in : -(2 * c) ∈ Set.Ioo (-r) r :=
    ⟨by rw [hc_def]; linarith, by rw [hc_def]; linarith⟩
  have h0_in : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith, hr⟩
  have hfwd_1 : (1 : Heisenberg3) ∈ interior (sys.reachable 1) := by
    refine heisenberg_sevenStep_open r sys 1 (1 / 2) 1 1 (-1 / 2) (1 / 3) 1 1 (-1 / 2)
      (fun p u ↦ by ext <;> simp [sys, heisenbergRepairedSystem, heisenbergRepairedMap,
        heisenbergPolyStep, h3ProdHomeo_apply] <;> ring)
      0 (2 * c) c (-c) ![-2 * c, c, -c] h0_in h2_in h1_in hm1_in
      (fun i ↦ by fin_cases i <;> [simpa using hm2_in; exact h1_in; exact hm1_in])
      (heisenbergRepairedFwdEquiv c hc_ne) ?_ ?_
    · dsimp; ext <;> simp [heisenbergPolyStep] <;> ring
    · apply ContinuousLinearMap.ext; intro h
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        zero_apply, heisenbergStepCLM_apply, ContinuousLinearMap.proj_apply,
        heisenbergPolyStep]
      change _ = (heisenbergRepairedFwdEquiv c hc_ne) h
      ext <;> dsimp [heisenbergRepairedFwdEquiv] <;> ring
  have hrev_1 : (1 : Heisenberg3) ∈ interior (sys.reverse.reachable 1) := by
    refine heisenberg_sevenStep_open r sys.reverse (-1) (-1 / 2) 1 (-1) (3 / 2) (-4 / 3)
      (-1) (-1) (3 / 2)
      (fun p u ↦ by
        rw [show sys.reverse.f p u = (heisenbergRepairedSystem r hr).reverse.f p u from rfl,
          heisenbergRepairedSystem_reverse_f_apply]
        ext <;> simp [heisenbergPolyStep, h3ProdHomeo_apply] <;> ring)
      (-c) c (2 * c) 0 ![-c, c, -2 * c] hm1_in h1_in h2_in h0_in
      (fun i ↦ by fin_cases i <;> [exact hm1_in; exact h1_in; simpa using hm2_in])
      (heisenbergRepairedRevEquiv c hc_ne) ?_ ?_
    · dsimp; ext <;> simp [heisenbergPolyStep] <;> ring
    · apply ContinuousLinearMap.ext; intro h
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        zero_apply, heisenbergStepCLM_apply, ContinuousLinearMap.proj_apply,
        heisenbergPolyStep]
      change _ = (heisenbergRepairedRevEquiv c hc_ne) h
      ext <;> dsimp [heisenbergRepairedRevEquiv] <;> ring
  refine ⟨(sys.one_mem_interior_reachable_iff_isOpen).mp hfwd_1, ?_⟩
  rw [← sys.reverse_reachable_one]
  exact (sys.reverse.one_mem_interior_reachable_iff_isOpen).mp hrev_1

/-- Sharp repair of `Example heisenberg` (`main.tex:1087-1108`): for every `r > 0`,
`heisenbergRepairedSystem r hr` is globally controllable on `Heisenberg3` via
`Theorem controlnilpotent`. -/
theorem heisenbergRepairedSystem_isControllable (r : ℝ) (hr : 0 < r) :
    (heisenbergRepairedSystem r hr).IsControllable := by
  have hopen := heisenbergRepairedSystem_isOpen_reachable_and_controllable r hr
  refine ((heisenbergRepairedSystem r
    hr).isControllable_iff_isOpen_centerSubgroup_eq_top_of_nilpotent).mpr
    ⟨hopen.1, hopen.2, heisenbergRepairedSystem_centerSubgroup_eq_top r hr⟩

end HeisenbergExample

end Papers.arxiv_2302_00145
