module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "A continuous field of Roe
   algebras", arXiv:2312.09363 (2025-03-05 revision), https://arxiv.org/abs/2312.09363. Original
   paper copyright (c) 2023-2025 V. Manuilov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2312_09363.DiscretizationIsometry
public import Papers.arxiv_2312_09363.RoeAlgebras

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Basic.Denumerable
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Discretization Maps, Roe Algebra Ranges, Homotopy, and Unitary Equivalence

This module formalizes Section 4 (Part 2, lines 404–419) of V. Manuilov, *A continuous field of
Roe algebras*, `arXiv:2312.09363` (2025-03-05 revision): the raw conjugation maps
`α^{D, φ}(T) = U_D T U_D^*` and `β^{D, φ}(S) = U_D^* S U_D`, complete positivity of `β^{D, φ}`,
Lemma 4.2 establishing `α^{D, φ}(C^*_u(D)) ⊆ C^*_k(X) ⊆ C^*(X)` and
`β^{D, φ}(C^*(X)) ⊆ C^*_u(D)`, the bundled $C^*$-algebra maps (`alphaSpakulaHom`, `alphaHom`,
`betaCLM`, and their canonical versions), and independence of the Delone partition of unity via
operator-norm continuous convex homotopies and intertwining unitaries on `L²(X, μ)`.

## Main declarations

* `alphaRaw`, `betaRaw`, `alphaRawCLM`, `betaRawCLM`, `betaRaw_nonneg`,
  `betaRaw_completelyPositive`: raw conjugation maps on bounded operators, isometry and
  contraction bounds, retraction identities, and complete positivity.
* `alphaRaw_mem_spakulaRoeSubalgebra`, `alphaRaw_mem_roeL2Subalgebra`,
  `discretizationProj_mem_spakulaRoeSubalgebra`, `discretizationProj_mem_roeL2Subalgebra`,
  `betaRaw_mem_uniformRoeSubalgebra`: range inclusions into `C^*_k(X)`, `C^*(X)`, and `C^*_u(D)`.
* `alphaSpakulaHom`, `alphaHom`, `betaCLM`, `canonicalAlphaSpakulaHom`, `canonicalAlphaHom`,
  `canonicalBetaCLM`: bundled isometric non-unital `*`-homomorphisms and contractive completely
  positive compression maps.
* `convexCombPou`, `isDelonePartitionOfUnity_convexCombPou`,
  `continuous_alphaRaw_convexCombPou`, `continuous_betaRaw_convexCombPou`,
  `continuous_alphaSpakulaHom_convexCombPou`, `continuous_alphaHom_convexCombPou`,
  `continuous_betaCLM_convexCombPou`: convex path of Delone partitions of unity and operator-norm
  continuity of the induced homotopies.
* `exists_unitary_intertwining_discretizationIsometry`: unitary equivalence intertwining any two
  Delone partitions of unity over a proper metric measure space without isolated points.

## Source correspondence

* `\label{S4}` map definitions (line 404) — `alphaRaw`, `betaRaw`, `alphaRawCLM`, `betaRawCLM`,
  `betaRaw_nonneg`, `betaRaw_completelyPositive`.
* `\label{S4}` Lemma 4.2 (lines 406–416) — `alphaRaw_mem_spakulaRoeSubalgebra`,
  `alphaRaw_mem_roeL2Subalgebra`, `betaRaw_mem_uniformRoeSubalgebra`, `alphaSpakulaHom`,
  `alphaHom`, `betaCLM`, `betaCLM_completelyPositive`.
* `\label{S4}` partition-of-unity independence remark (line 418) — `convexCombPou`,
  `isDelonePartitionOfUnity_convexCombPou`, `continuous_alphaRaw_convexCombPou`,
  `continuous_alphaHom_convexCombPou`, `continuous_betaCLM_convexCombPou`,
  `exists_unitary_intertwining_discretizationIsometry`.

## Formalization Notes

* None in this module.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ComplexOrder ENNReal InnerProductSpace NNReal Topology ZeroAtInfty
open PaperLib (ell2Basis inner_ell2Basis_left inner_ell2Basis_of_ne ell2Basis_apply_self
  ell2Basis_apply_of_ne norm_ell2Basis)

open Metric
namespace Papers.arxiv_2312_09363

/-! ### Raw Discretization Maps `alphaRaw` and `betaRaw` -/

section RawMaps

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
variable {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
variable {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)

/-- Raw discretization embedding `α^{D, φ}(T) = U_D T U_D^*` mapping bounded operators on
`ℓ²(D, ℂ)` to bounded operators on `L²(X, μ)`. -/
noncomputable def alphaRaw (T : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (discretizationIsometry hμ hD hφ).toContinuousLinearMap.comp
    (T.comp (discretizationIsometry hμ hD hφ).toContinuousLinearMap.adjoint)

lemma alphaRaw_def (T : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) :
    alphaRaw hμ hD hφ T = (discretizationIsometry hμ hD hφ).toContinuousLinearMap.comp
      (T.comp (discretizationIsometry hμ hD hφ).toContinuousLinearMap.adjoint) := rfl

/-- Raw compression map `β^{D, φ}(S) = U_D^* S U_D` mapping bounded operators on `L²(X, μ)` to
bounded operators on `ℓ²(D, ℂ)`. -/
noncomputable def betaRaw (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2 :=
  (discretizationIsometry hμ hD hφ).toContinuousLinearMap.adjoint.comp
    (S.comp (discretizationIsometry hμ hD hφ).toContinuousLinearMap)

lemma betaRaw_def (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    betaRaw hμ hD hφ S = (discretizationIsometry hμ hD hφ).toContinuousLinearMap.adjoint.comp
      (S.comp (discretizationIsometry hμ hD hφ).toContinuousLinearMap) := rfl

@[simp]
theorem alphaRaw_apply (T : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) (f : Lp ℂ 2 μ) :
    alphaRaw hμ hD hφ T f = discretizationIsometry hμ hD hφ
      (T ((discretizationIsometry hμ hD hφ).toContinuousLinearMap.adjoint f)) := rfl

@[simp]
theorem betaRaw_apply (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (ξ : lp (fun _ : D ↦ ℂ) 2) :
    betaRaw hμ hD hφ S ξ = (discretizationIsometry hμ hD hφ).toContinuousLinearMap.adjoint
      (S (discretizationIsometry hμ hD hφ ξ)) := rfl

@[simp]
theorem alphaRaw_zero :
    alphaRaw hμ hD hφ (0 : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) = 0 := by
  simp [alphaRaw_def]

theorem alphaRaw_add (T₁ T₂ : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) :
    alphaRaw hμ hD hφ (T₁ + T₂) = alphaRaw hμ hD hφ T₁ + alphaRaw hμ hD hφ T₂ := by
  simp [alphaRaw_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

theorem alphaRaw_smul (c : ℂ) (T : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) :
    alphaRaw hμ hD hφ (c • T) = c • alphaRaw hμ hD hφ T := by
  simp [alphaRaw_def, ContinuousLinearMap.smul_comp]

/-- Multiplicativity of `alphaRaw`: `α^{D, φ}(T₁ T₂) = α^{D, φ}(T₁) α^{D, φ}(T₂)`. -/
theorem alphaRaw_mul (T₁ T₂ : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) :
    alphaRaw hμ hD hφ (T₁ * T₂) = alphaRaw hμ hD hφ T₁ * alphaRaw hμ hD hφ T₂ := by
  let U := (discretizationIsometry hμ hD hφ).toContinuousLinearMap
  change U.comp ((T₁.comp T₂).comp U.adjoint) =
    (U.comp (T₁.comp U.adjoint)).comp (U.comp (T₂.comp U.adjoint))
  calc U.comp ((T₁.comp T₂).comp U.adjoint)
    _ = U.comp (T₁.comp ((U.adjoint.comp U).comp (T₂.comp U.adjoint))) := by
        rw [adjoint_comp_discretizationIsometry]; ext; rfl
    _ = (U.comp (T₁.comp U.adjoint)).comp (U.comp (T₂.comp U.adjoint)) := by ext; rfl

/-- Star preservation of `alphaRaw`: `α^{D, φ}(T^*) = (α^{D, φ}(T))^*`. -/
theorem alphaRaw_star (T : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) :
    alphaRaw hμ hD hφ (star T) = star (alphaRaw hμ hD hφ T) := by
  simp only [alphaRaw_def, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

/-- Action of `alphaRaw` on the identity operator: `α^{D, φ}(1) = P_D`. -/
@[simp]
theorem alphaRaw_one :
    alphaRaw hμ hD hφ (1 : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) =
      discretizationProj hμ hD hφ := by ext f; rfl

@[simp]
theorem betaRaw_zero : betaRaw hμ hD hφ (0 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = 0 := by
  simp [betaRaw_def]

theorem betaRaw_add (S₁ S₂ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    betaRaw hμ hD hφ (S₁ + S₂) = betaRaw hμ hD hφ S₁ + betaRaw hμ hD hφ S₂ := by
  simp [betaRaw_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

theorem betaRaw_smul (c : ℂ) (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    betaRaw hμ hD hφ (c • S) = c • betaRaw hμ hD hφ S := by
  simp [betaRaw_def, ContinuousLinearMap.smul_comp]

/-- Star preservation of `betaRaw`: `β^{D, φ}(S^*) = (β^{D, φ}(S))^*`. -/
theorem betaRaw_star (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    betaRaw hμ hD hφ (star S) = star (betaRaw hμ hD hφ S) := by
  simp only [betaRaw_def, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

/-- Unitality of `betaRaw`: `β^{D, φ}(1) = 1`. -/
@[simp]
theorem betaRaw_one : betaRaw hμ hD hφ (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = 1 :=
  ContinuousLinearMap.ext fun ξ ↦
    DFunLike.congr_fun (adjoint_comp_discretizationIsometry hμ hD hφ) ξ

/-- Left-inverse retraction identity `β^{D, φ}(α^{D, φ}(T)) = T`. -/
@[simp]
theorem betaRaw_alphaRaw (T : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) :
    betaRaw hμ hD hφ (alphaRaw hμ hD hφ T) = T := by
  let U := (discretizationIsometry hμ hD hφ).toContinuousLinearMap
  calc betaRaw hμ hD hφ (alphaRaw hμ hD hφ T)
    _ = (U.adjoint.comp U).comp (T.comp (U.adjoint.comp U)) := by ext; rfl
    _ = T := by
        rw [adjoint_comp_discretizationIsometry, ContinuousLinearMap.id_comp,
          ContinuousLinearMap.comp_id]

/-- Projection compression identity `α^{D, φ}(β^{D, φ}(S)) = P_D S P_D`. -/
theorem alphaRaw_betaRaw (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    alphaRaw hμ hD hφ (betaRaw hμ hD hφ S) =
      (discretizationProj hμ hD hφ).comp (S.comp (discretizationProj hμ hD hφ)) := by ext; rfl

private lemma norm_adjoint_discretizationIsometry_le :
    ‖(discretizationIsometry hμ hD hφ).toContinuousLinearMap.adjoint‖ ≤ 1 := by
  rw [LinearIsometryEquiv.norm_map]
  exact (discretizationIsometry hμ hD hφ).norm_toContinuousLinearMap_le

/-- Contractive operator-norm bound `‖β^{D, φ}(S)‖ ≤ ‖S‖`. -/
theorem norm_betaRaw_le (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : ‖betaRaw hμ hD hφ S‖ ≤ ‖S‖ := by
  rw [betaRaw_def]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_of_le_one_left (norm_nonneg _) (norm_adjoint_discretizationIsometry_le hμ hD hφ)).trans
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg S)
          (discretizationIsometry hμ hD hφ).norm_toContinuousLinearMap_le))

/-- Isometric operator-norm identity `‖α^{D, φ}(T)‖ = ‖T‖`. -/
theorem norm_alphaRaw (T : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) :
    ‖alphaRaw hμ hD hφ T‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · rw [alphaRaw_def]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_of_le_one_left (norm_nonneg _)
        (discretizationIsometry hμ hD hφ).norm_toContinuousLinearMap_le).trans
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_of_le_one_right (norm_nonneg T)
            (norm_adjoint_discretizationIsometry_le hμ hD hφ)))
  · calc ‖T‖ = ‖betaRaw hμ hD hφ (alphaRaw hμ hD hφ T)‖ := by rw [betaRaw_alphaRaw]
      _ ≤ ‖alphaRaw hμ hD hφ T‖ := norm_betaRaw_le hμ hD hφ _

/-- `alphaRaw` bundled as a continuous linear map between operator spaces. -/
noncomputable def alphaRawCLM :
    (lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) →L[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  LinearMap.mkContinuous
    { toFun := alphaRaw hμ hD hφ, map_add' := alphaRaw_add hμ hD hφ,
      map_smul' := alphaRaw_smul hμ hD hφ }
    1 fun T ↦ by rw [one_mul]; exact (norm_alphaRaw hμ hD hφ T).le

@[simp]
theorem alphaRawCLM_apply (T : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) :
    alphaRawCLM hμ hD hφ T = alphaRaw hμ hD hφ T := rfl

theorem norm_alphaRawCLM_le : ‖alphaRawCLM hμ hD hφ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `betaRaw` bundled as a contractive continuous linear map between operator spaces. -/
noncomputable def betaRawCLM :
    (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) →L[ℂ] (lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) :=
  LinearMap.mkContinuous
    { toFun := betaRaw hμ hD hφ, map_add' := betaRaw_add hμ hD hφ,
      map_smul' := betaRaw_smul hμ hD hφ }
    1 fun S ↦ by rw [one_mul]; exact norm_betaRaw_le hμ hD hφ S

@[simp]
theorem betaRawCLM_apply (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    betaRawCLM hμ hD hφ S = betaRaw hμ hD hφ S := rfl

theorem norm_betaRawCLM_le : ‖betaRawCLM hμ hD hφ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Positivity of `betaRaw` in the Loewner operator order: `0 ≤ S → 0 ≤ β^{D, φ}(S)`. -/
theorem betaRaw_nonneg {S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hS : 0 ≤ S) : 0 ≤ betaRaw hμ hD hφ S := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def'] at hS ⊢
  refine ⟨?_, fun ξ ↦ ?_⟩
  · change star (betaRaw hμ hD hφ S) = betaRaw hμ hD hφ S
    rw [← betaRaw_star, hS.1.star_eq]
  · change 0 ≤ RCLike.re ⟪betaRaw hμ hD hφ S ξ, ξ⟫_ℂ
    rw [betaRaw_apply, ContinuousLinearMap.adjoint_inner_left]
    exact hS.2 (discretizationIsometry hμ hD hφ ξ)

/-- Complete positivity of `betaRaw`: for every matrix size `m : ℕ`, positive operator matrices
`A : Fin m → Fin m → B(L²(X, μ))` are mapped entrywise to positive operator matrices on
`ℓ²(D, ℂ)`. -/
theorem betaRaw_completelyPositive (m : ℕ)
    (A : Fin m → Fin m → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ))
    (hA : ∀ v : Fin m → Lp ℂ 2 μ, 0 ≤ ∑ i, ∑ j, ⟪v i, A i j (v j)⟫_ℂ)
    (w : Fin m → lp (fun _ : D ↦ ℂ) 2) :
    0 ≤ ∑ i, ∑ j, ⟪w i, betaRaw hμ hD hφ (A i j) (w j)⟫_ℂ := by
  have heq : (∑ i, ∑ j, ⟪w i, betaRaw hμ hD hφ (A i j) (w j)⟫_ℂ) =
      ∑ i, ∑ j, ⟪discretizationIsometry hμ hD hφ (w i),
        A i j (discretizationIsometry hμ hD hφ (w j))⟫_ℂ :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [betaRaw_apply, ContinuousLinearMap.adjoint_inner_right]; rfl
  rw [heq]; exact hA fun i ↦ discretizationIsometry hμ hD hφ (w i)

end RawMaps

/-! ### Range Theorems into `C^*_k(X)`, `C^*(X)`, and `C^*_u(D)` -/

section RangeTheorems

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma lp_single_eq_smul_ell2Basis {Y : Type*} [DecidableEq Y] (y : Y) (c : ℂ) :
    lp.single 2 y c = c • ell2Basis Y y := by
  ext w; by_cases hw : w = y
  · subst hw; simp
  · simp [ell2Basis_apply_of_ne hw, lp.single_apply, Pi.single_eq_of_ne hw]

private lemma mulC0Hom_delonePouL2_eq_zero_of_disjoint {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X} {φ : D → X → ℝ}
    (hφ : IsDelonePartitionOfUnity r R D φ) {f : C₀(X, ℂ)} {u : D}
    (hdisj : Disjoint (tsupport f) (Metric.ball u.1 (2 * R))) :
    mulC0Hom μ f (delonePouL2 hμ hφ u) = 0 := Lp.ext <| by
  filter_upwards [coeFn_mulC0CLM μ f (delonePouL2 hμ hφ u), coeFn_delonePouL2 hμ hφ u,
    Lp.coeFn_zero ℂ 2 μ] with x hmul hphi hzero
  rw [mulC0Hom_apply, hmul, hphi, hzero, Pi.zero_apply]
  by_cases hx : x ∈ Metric.ball u.1 (2 * R)
  · simp [image_eq_zero_of_notMem_tsupport (Set.disjoint_right.mp hdisj hx)]
  · simp [hφ.apply_eq_zero_of_notMem_ball hx]

omit [MeasurableSpace X] [BorelSpace X] in
private lemma tsupport_star_C0_eq (f : C₀(X, ℂ)) : tsupport (star f : C₀(X, ℂ)) = tsupport f := by
  unfold tsupport; congr 1; ext x; simp

private lemma synthesis_conj_hasPropagationLEL2 {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R M : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    {B : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2} (hB : B.HasUniformPropagationLE M) :
    HasPropagationLEL2 μ (M + 4 * R)
      ((synthesisCLM hμ hD hφ).comp (B.comp (synthesisCLM hμ hD hφ).adjoint)) := by
  classical
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  let V := synthesisCLM hμ hD hφ
  rw [hasPropagationLEL2_iff]; intro f g hsep
  refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
  rw [zero_apply, inner_zero_right]
  let a : lp (fun _ : D ↦ ℂ) 2 := V.adjoint (mulC0Hom μ (star f) ξ)
  let b : lp (fun _ : D ↦ ℂ) 2 := V.adjoint (mulC0Hom μ g η)
  have hinner_eq : ⟪ξ, ((mulC0Hom μ f).comp ((V.comp (B.comp V.adjoint)).comp (mulC0Hom μ g))) η⟫_ℂ
      = ⟪a, B b⟫_ℂ := by
    simp only [ContinuousLinearMap.comp_apply, a, b]
    rw [← ContinuousLinearMap.adjoint_inner_left (mulC0Hom μ f),
      ← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← ContinuousLinearMap.adjoint_inner_left V]
  have hhit : ∀ (h : C₀(X, ℂ)) (ζ : Lp ℂ 2 μ) (w : D),
      V.adjoint (mulC0Hom μ h ζ) w ≠ 0 → ∃ z ∈ tsupport h, z ∈ Metric.ball w.1 (2 * R) := by
    intro h ζ w hne; by_contra hnot
    have hdisj : Disjoint (tsupport (star h : C₀(X, ℂ))) (Metric.ball w.1 (2 * R)) := by
      rw [tsupport_star_C0_eq]; exact Set.disjoint_left.mpr fun z hzh hzb ↦ hnot ⟨z, hzh, hzb⟩
    apply hne
    rw [synthesisCLM_adjoint_apply, ← ContinuousLinearMap.adjoint_inner_left (mulC0Hom μ h),
      ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
      mulC0Hom_delonePouL2_eq_zero_of_disjoint hμ hφ hdisj, inner_zero_left]
  rw [hinner_eq, lp.inner_eq_tsum]
  have hzero : ∀ u : D, (B b) u * (starRingEnd ℂ) (a u) = 0 := fun u ↦ by
    by_cases hau : a u = 0
    · simp [hau]
    · obtain ⟨x, hxf', hxu⟩ := hhit (star f) ξ u hau
      have hxf : x ∈ tsupport f := tsupport_star_C0_eq f ▸ hxf'
      have hBbu : (B b) u = 0 := by
        rw [← inner_ell2Basis_left]
        let L : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] ℂ := (innerSL ℂ (ell2Basis D u)).comp B
        have hsum := (lp.hasSum_single (by norm_num) b).map L L.continuous
        have hfun : (L ∘ fun v : D ↦ lp.single 2 v (b v)) = 0 := by
          ext v; rw [Function.comp_apply, lp_single_eq_smul_ell2Basis, map_smul, Pi.zero_apply]
          change b v * ⟪ell2Basis D u, B (ell2Basis D v)⟫_ℂ = 0
          by_cases hbv : b v = 0
          · simp [hbv]
          · obtain ⟨y, hyg, hyv⟩ := hhit g η v hbv
            have hdist : M < dist u v := by
              rw [Subtype.dist_eq]
              have htri := dist_triangle4 x u.1 v.1 y; rw [dist_comm v.1 y] at htri
              linarith [hsep x hxf y hyg, Metric.mem_ball.mp hxu, Metric.mem_ball.mp hyv]
            rw [hB.inner_eq_zero hdist, mul_zero]
        rw [hfun] at hsum; exact hsum.unique hasSum_zero
      simp [hBbu]
  simp [hzero]

private lemma rank_mulC0Hom_comp_synthesisCLM_le {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R ρ : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) {N : ℕ}
    (hN : ∀ x : X, (D ∩ Metric.ball x (ρ + 2 * R + 1)).Finite ∧
      (D ∩ Metric.ball x (ρ + 2 * R + 1)).ncard ≤ N)
    {f : C₀(X, ℂ)} (hbdd : Bornology.IsBounded (tsupport f))
    (hdiam : Metric.diam (tsupport f) ≤ ρ) :
    ((mulC0Hom μ f).comp (synthesisCLM hμ hD hφ)).rank ≤ N := by
  classical
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  let L := (mulC0Hom μ f).comp (synthesisCLM hμ hD hφ)
  rcases (tsupport f).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · have hf0 : f = 0 := DFunLike.ext _ _ fun x ↦ by
      by_contra hx; exact Set.eq_empty_iff_forall_notMem.mp hemp x (subset_tsupport f hx)
    change Module.rank ℂ (LinearMap.range L.toLinearMap) ≤ N
    rw [show L = 0 by simp [L, hf0]]; simp
  · let S_hit : Set D := {u : D | u.1 ∈ Metric.ball x₀ (ρ + 2 * R + 1)}
    have himg : (Subtype.val : D → X) '' S_hit ⊆ D ∩ Metric.ball x₀ (ρ + 2 * R + 1) := by
      rintro _ ⟨u, hu, rfl⟩; exact ⟨u.2, hu⟩
    have hS_fin : S_hit.Finite :=
      ((hN x₀).1.subset himg).of_finite_image Subtype.val_injective.injOn
    let F_hit : Finset D := hS_fin.toFinset
    have hF_card : F_hit.card ≤ N := by
      rw [← Set.ncard_eq_toFinset_card _ hS_fin,
        ← Set.ncard_image_of_injective S_hit Subtype.val_injective]
      exact (Set.ncard_le_ncard himg (hN x₀).1).trans (hN x₀).2
    have hL_zero : ∀ u : D, u ∉ F_hit → L (ell2Basis D u) = 0 := fun u hu ↦ by
      have hu_not : u.1 ∉ Metric.ball x₀ (ρ + 2 * R + 1) :=
        fun hm ↦ hu (hS_fin.mem_toFinset.mpr hm)
      have hdisj : Disjoint (tsupport f) (Metric.ball u.1 (2 * R)) :=
        Set.disjoint_left.mpr fun x hxf hxb ↦ hu_not <| Metric.mem_ball.mpr <| by
          have h1 : dist x x₀ ≤ ρ := (Metric.dist_le_diam_of_mem hbdd hxf hx₀).trans hdiam
          have htri := dist_triangle u.1 x x₀; rw [dist_comm u.1 x] at htri
          linarith [Metric.mem_ball.mp hxb]
      change mulC0Hom μ f (synthesisCLM hμ hD hφ (ell2Basis D u)) = 0
      rw [synthesisCLM_ell2Basis]; exact mulC0Hom_delonePouL2_eq_zero_of_disjoint hμ hφ hdisj
    have hrange_le : LinearMap.range L.toLinearMap ≤
        Submodule.span ℂ ((F_hit.image fun u ↦ L (ell2Basis D u) : Finset (Lp ℂ 2 μ)) :
          Set (Lp ℂ 2 μ)) := by
      rintro _ ⟨ξ, rfl⟩
      have hsum := (lp.hasSum_single (by norm_num) ξ).map L L.continuous
      have hfin_sum : HasSum (L ∘ fun u : D ↦ lp.single 2 u (ξ u))
          (∑ u ∈ F_hit, ξ u • L (ell2Basis D u)) := by
        have hrew : (∑ u ∈ F_hit, (L ∘ fun u : D ↦ lp.single 2 u (ξ u)) u) =
            ∑ u ∈ F_hit, ξ u • L (ell2Basis D u) := Finset.sum_congr rfl fun u _ ↦ by
          rw [Function.comp_apply, lp_single_eq_smul_ell2Basis, map_smul]
        rw [← hrew]
        exact hasSum_sum_of_ne_finset_zero fun u hu ↦ by
          rw [Function.comp_apply, lp_single_eq_smul_ell2Basis, map_smul, hL_zero u hu, smul_zero]
      change L ξ ∈ _; rw [hsum.unique hfin_sum]
      exact Submodule.sum_mem _ fun u hu ↦ Submodule.smul_mem _ _ <|
        Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu))
    change Module.rank ℂ (LinearMap.range L.toLinearMap) ≤ (N : Cardinal)
    exact (Submodule.rank_mono hrange_le).trans <| (rank_span_le _).trans <| by
      rw [Finset.coe_sort_coe, Cardinal.mk_coe_finset]
      exact_mod_cast Finset.card_image_le.trans hF_card

private lemma synthesis_conj_isUniformlyLocallyCompactL2 {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    (B : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) :
    IsUniformlyLocallyCompactL2 μ
      ((synthesisCLM hμ hD hφ).comp (B.comp (synthesisCLM hμ hD hφ).adjoint)) := by
  let V := synthesisCLM hμ hD hφ
  rw [isUniformlyLocallyCompactL2_iff]; intro ρ hρ; rw [isUniformlyApproximable_iff]; intro ε hε
  obtain ⟨N, hN⟩ := hμ.exists_inter_ball_ncard_le hD.1 hD.2.2.1 (ρ + 2 * R + 1)
    (by linarith [hD.2.1])
  refine ⟨N, ?_⟩
  rintro A ⟨f, hbdd, hdiam, _, hA | hA⟩
  · refine ⟨A, ?_, by simpa using hε⟩
    rw [hA, show (mulC0Hom μ f).comp (V.comp (B.comp V.adjoint)) =
        ((mulC0Hom μ f).comp V).comp (B.comp V.adjoint) by ext; rfl]
    exact (LinearMap.rank_comp_le_left _ _).trans
      (rank_mulC0Hom_comp_synthesisCLM_le hμ hD hφ hN hbdd hdiam)
  · refine ⟨A, ?_, by simpa using hε⟩
    rw [← ContinuousLinearMap.rank_adjoint_le_iff]
    have hadj : A.adjoint = ((mulC0Hom μ (star f)).comp V).comp (B.adjoint.comp V.adjoint) := by
      rw [hA, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
        ← ContinuousLinearMap.star_eq_adjoint, ← map_star]; ext; rfl
    rw [hadj]
    exact (LinearMap.rank_comp_le_left _ _).trans
      (rank_mulC0Hom_comp_synthesisCLM_le hμ hD hφ hN
        (by rwa [tsupport_star_C0_eq]) (by rwa [tsupport_star_C0_eq]))

/-- Over a proper Borel metric measure space of bounded geometry, `alphaRaw` maps the uniform Roe
algebra `C^*_u(D)` into Špakula's uniformly locally compact Roe algebra `C^*_k(X)`. -/
theorem alphaRaw_mem_spakulaRoeSubalgebra [ProperSpace X] {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    {T : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2}
    (hT : T ∈ Metric.uniformRoeSubalgebra D) :
    alphaRaw hμ hD hφ T ∈ spakulaRoeSubalgebra μ := by
  have hspec := gramOperatorSqrt_and_inv_spec hμ hD hφ
  have hinv_sa : (gramOperatorInvSqrt hμ hD hφ).adjoint = gramOperatorInvSqrt hμ hD hφ := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact hspec.2.2.2.1
  let V := synthesisCLM hμ hD hφ; let Ginv := gramOperatorInvSqrt hμ hD hφ
  let Φ : (lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
    fun B ↦ V.comp (B.comp V.adjoint)
  have hrew : alphaRaw hμ hD hφ T = Φ (Ginv * T * Ginv) := by
    rw [alphaRaw_def, toContinuousLinearMap_discretizationIsometry,
      ContinuousLinearMap.adjoint_comp, hinv_sa]; ext; rfl
  have hΦ_cont : Continuous Φ :=
    (ContinuousLinearMap.compL ℂ (Lp ℂ 2 μ) (lp (fun _ : D ↦ ℂ) 2) (Lp ℂ 2 μ) V).continuous.comp
      ((ContinuousLinearMap.compL ℂ (Lp ℂ 2 μ) (lp (fun _ : D ↦ ℂ) 2)
        (lp (fun _ : D ↦ ℂ) 2)).flip V.adjoint).continuous
  have hsub : (Metric.algebraicUniformRoeAlgebra D :
        Set (lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2)) ⊆
      Φ ⁻¹' (spakulaRoeSubalgebra μ : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) := fun B hB ↦ by
    obtain ⟨M, hM⟩ := Metric.mem_algebraicUniformRoeAlgebra_iff.mp hB
    rw [Set.mem_preimage, SetLike.mem_coe, spakulaRoeSubalgebra_def]
    refine NonUnitalStarSubalgebra.le_topologicalClosure (algebraicSpakulaRoeSubalgebra μ) ?_
    exact (mem_algebraicSpakulaRoeSubalgebra_iff μ _).mpr
      ⟨(hasFinitePropagationL2_iff μ _).mpr ⟨M + 4 * R, by linarith [hM.nonneg, hD.2.1],
          synthesis_conj_hasPropagationLEL2 hμ hD hφ hM⟩,
        synthesis_conj_isUniformlyLocallyCompactL2 hμ hD hφ B⟩
  rw [hrew]
  exact closure_minimal hsub ((instIsClosedSpakulaRoeSubalgebra μ).preimage hΦ_cont)
    (mul_mem (mul_mem hspec.2.1 hT) hspec.2.1)

/-- Over a proper Borel metric measure space of bounded geometry, `alphaRaw` maps `C^*_u(D)` into
the Roe algebra `C^*(X, L²(X, μ))`. -/
theorem alphaRaw_mem_roeL2Subalgebra [ProperSpace X] {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    {T : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2}
    (hT : T ∈ Metric.uniformRoeSubalgebra D) :
    alphaRaw hμ hD hφ T ∈ roeL2Subalgebra μ :=
  spakulaRoeSubalgebra_le_roeL2Subalgebra μ (alphaRaw_mem_spakulaRoeSubalgebra hμ hD hφ hT)

/-- The discretization projection `P_D` belongs to `spakulaRoeSubalgebra μ`. -/
theorem discretizationProj_mem_spakulaRoeSubalgebra [ProperSpace X] {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    discretizationProj hμ hD hφ ∈ spakulaRoeSubalgebra μ := by
  rw [← alphaRaw_one hμ hD hφ]; exact alphaRaw_mem_spakulaRoeSubalgebra hμ hD hφ (one_mem _)

/-- The discretization projection `P_D` belongs to `roeL2Subalgebra μ`. -/
theorem discretizationProj_mem_roeL2Subalgebra [ProperSpace X] {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    discretizationProj hμ hD hφ ∈ roeL2Subalgebra μ :=
  spakulaRoeSubalgebra_le_roeL2Subalgebra μ (discretizationProj_mem_spakulaRoeSubalgebra hμ hD hφ)

omit [MeasurableSpace X] [BorelSpace X] in
private noncomputable def ballCutoffC0 [ProperSpace X] (z : X) {r₁ r₂ : ℝ} (hr : r₁ < r₂) :
    C₀(X, ℂ) where
  toFun x := ((max 0 (min 1 ((r₂ - dist x z) / (r₂ - r₁))) : ℝ) : ℂ)
  continuous_toFun := Complex.continuous_ofReal.comp <|
    continuous_const.max <| continuous_const.min <|
      (continuous_const.sub (continuous_id.dist continuous_const)).div_const (r₂ - r₁)
  zero_at_infty' := tendsto_nhds_of_eventually_eq <| Filter.mem_cocompact.mpr
    ⟨Metric.closedBall z r₂, isCompact_closedBall z r₂, fun x hx ↦ by
      have hgt : r₂ < dist x z := not_le.mp (by simpa [Metric.mem_closedBall] using hx)
      have hneg : (r₂ - dist x z) / (r₂ - r₁) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      change ((max (0 : ℝ) (min 1 ((r₂ - dist x z) / (r₂ - r₁))) : ℝ) : ℂ) = 0
      rw [max_eq_left ((min_le_right _ _).trans hneg), Complex.ofReal_zero]⟩

omit [MeasurableSpace X] [BorelSpace X] in
private lemma ballCutoffC0_eq_one_of_dist_le [ProperSpace X] (z : X) {r₁ r₂ : ℝ} (hr : r₁ < r₂)
    {x : X} (hx : dist x z ≤ r₁) : ballCutoffC0 z hr x = 1 := by
  have hge : 1 ≤ (r₂ - dist x z) / (r₂ - r₁) :=
    (one_le_div (by linarith : 0 < r₂ - r₁)).mpr (by linarith)
  change ((max (0 : ℝ) (min 1 ((r₂ - dist x z) / (r₂ - r₁))) : ℝ) : ℂ) = 1
  rw [min_eq_left hge, max_eq_right zero_le_one, Complex.ofReal_one]

omit [MeasurableSpace X] [BorelSpace X] in
private lemma tsupport_ballCutoffC0_subset [ProperSpace X] (z : X) {r₁ r₂ : ℝ} (hr : r₁ < r₂) :
    tsupport (ballCutoffC0 z hr) ⊆ Metric.closedBall z r₂ :=
  closure_minimal (fun x hx ↦ by
    by_contra hnot
    have hgt : r₂ < dist x z := not_le.mp (by simpa [Metric.mem_closedBall] using hnot)
    have hneg : (r₂ - dist x z) / (r₂ - r₁) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    apply hx; change ((max (0 : ℝ) (min 1 ((r₂ - dist x z) / (r₂ - r₁))) : ℝ) : ℂ) = 0
    rw [max_eq_left ((min_le_right _ _).trans hneg), Complex.ofReal_zero])
    Metric.isClosed_closedBall

private lemma mulC0Hom_ballCutoffC0_delonePouL2 [ProperSpace X] {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X} {φ : D → X → ℝ}
    (hφ : IsDelonePartitionOfUnity r R D φ) (u : D) :
    mulC0Hom μ (ballCutoffC0 u.1 (by linarith : 2 * R < 2 * R + 1 / 2)) (delonePouL2 hμ hφ u) =
      delonePouL2 hμ hφ u := Lp.ext <| by
  filter_upwards [coeFn_mulC0CLM μ (ballCutoffC0 u.1 (by linarith : 2 * R < 2 * R + 1 / 2))
      (delonePouL2 hμ hφ u), coeFn_delonePouL2 hμ hφ u] with x hmul hphi
  rw [mulC0Hom_apply, hmul, hphi]
  by_cases hx : x ∈ Metric.ball u.1 (2 * R)
  · rw [ballCutoffC0_eq_one_of_dist_le u.1 _ (Metric.mem_ball.mp hx).le, one_mul]
  · simp [hφ.apply_eq_zero_of_notMem_ball hx]

/-- Over a proper Borel metric measure space of bounded geometry, `betaRaw` maps the Roe algebra
`C^*(X, L²(X, μ))` into the uniform Roe algebra `C^*_u(D)`. -/
theorem betaRaw_mem_uniformRoeSubalgebra [ProperSpace X] {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    {S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hS : S ∈ roeL2Subalgebra μ) :
    betaRaw hμ hD hφ S ∈ Metric.uniformRoeSubalgebra D := by
  have hspec := gramOperatorSqrt_and_inv_spec hμ hD hφ
  have hinv_sa : (gramOperatorInvSqrt hμ hD hφ).adjoint = gramOperatorInvSqrt hμ hD hφ := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact hspec.2.2.2.1
  let V := synthesisCLM hμ hD hφ; let Ginv := gramOperatorInvSqrt hμ hD hφ
  let Ψ : (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) → (lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) :=
    fun A ↦ V.adjoint.comp (A.comp V)
  have hrew : betaRaw hμ hD hφ S = Ginv * Ψ S * Ginv := by
    rw [betaRaw_def, toContinuousLinearMap_discretizationIsometry,
      ContinuousLinearMap.adjoint_comp, hinv_sa]; ext; rfl
  have hΨ_cont : Continuous Ψ :=
    (ContinuousLinearMap.compL ℂ (lp (fun _ : D ↦ ℂ) 2) (Lp ℂ 2 μ)
      (lp (fun _ : D ↦ ℂ) 2) V.adjoint).continuous.comp
      ((ContinuousLinearMap.compL ℂ (lp (fun _ : D ↦ ℂ) 2) (Lp ℂ 2 μ)
        (Lp ℂ 2 μ)).flip V).continuous
  have hsub : (algebraicRoeL2Subalgebra μ : Set (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) ⊆
      Ψ ⁻¹' (Metric.uniformRoeSubalgebra D :
        Set (lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2)) := fun A hA ↦ by
    obtain ⟨M, hM_nonneg, hA_prop⟩ :=
      (hasFinitePropagationL2_iff μ A).mp ((mem_algebraicRoeL2Subalgebra_iff μ A).mp hA).1
    refine ContinuousLinearMap.HasUniformPropagationLE.mem_uniformRoeSubalgebra
      (R := M + 4 * R + 1) ⟨by linarith [hD.2.1], fun u v huv ↦ ?_⟩
    change ⟪ell2Basis D u, V.adjoint (A (V (ell2Basis D v)))⟫_ℂ = 0
    rw [ContinuousLinearMap.adjoint_inner_right, synthesisCLM_ell2Basis, synthesisCLM_ell2Basis]
    let χu : C₀(X, ℂ) := ballCutoffC0 u.1 (by linarith : 2 * R < 2 * R + 1 / 2)
    let χv : C₀(X, ℂ) := ballCutoffC0 v.1 (by linarith : 2 * R < 2 * R + 1 / 2)
    have hsep : ∀ x ∈ tsupport χu, ∀ y ∈ tsupport χv, M < dist x y := fun x hx y hy ↦ by
      have hx' := Metric.mem_closedBall.mp (tsupport_ballCutoffC0_subset u.1 _ hx)
      have hy' := Metric.mem_closedBall.mp (tsupport_ballCutoffC0_subset v.1 _ hy)
      have htri := dist_triangle4 u.1 x y v.1; rw [dist_comm u.1 x] at htri
      rw [Subtype.dist_eq] at huv; linarith
    have hstar_u : star χu = χu := by ext x; exact Complex.conj_ofReal _
    calc ⟪delonePouL2 hμ hφ u, A (delonePouL2 hμ hφ v)⟫_ℂ
      _ = ⟪mulC0Hom μ χu (delonePouL2 hμ hφ u), A (mulC0Hom μ χv (delonePouL2 hμ hφ v))⟫_ℂ := by
          rw [mulC0Hom_ballCutoffC0_delonePouL2, mulC0Hom_ballCutoffC0_delonePouL2]
      _ = ⟪delonePouL2 hμ hφ u,
            ((mulC0Hom μ (star χu)).comp (A.comp (mulC0Hom μ χv))) (delonePouL2 hμ hφ v)⟫_ℂ := by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            ← ContinuousLinearMap.adjoint_inner_right (mulC0Hom μ χu),
            ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
      _ = 0 := by rw [hstar_u, (hasPropagationLEL2_iff μ M A).mp hA_prop χu χv hsep,
          zero_apply, inner_zero_right]
  rw [roeL2Subalgebra_def] at hS
  rw [hrew]
  exact mul_mem (mul_mem hspec.2.1
    (closure_minimal hsub ((Metric.instIsClosedUniformRoeSubalgebra D).preimage hΨ_cont) hS))
    hspec.2.1

end RangeTheorems

/-! ### Bundled $C^*$-Algebra Discretization Maps -/

section BundledMaps

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
variable {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
variable {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)

/-- Isometric non-unital `*`-homomorphism `α^{D, φ} : C^*_u(D) →⋆ₙₐ[ℂ] C^*_k(X)` into Špakula's
Roe algebra. -/
noncomputable def alphaSpakulaHom : Metric.UniformRoeAlgebra D →⋆ₙₐ[ℂ] SpakulaRoeAlgebra μ where
  toFun T := ⟨alphaRaw hμ hD hφ T.1, alphaRaw_mem_spakulaRoeSubalgebra hμ hD hφ T.2⟩
  map_smul' c T := Subtype.ext (alphaRaw_smul hμ hD hφ c T.1)
  map_zero' := Subtype.ext (alphaRaw_zero hμ hD hφ)
  map_add' T₁ T₂ := Subtype.ext (alphaRaw_add hμ hD hφ T₁.1 T₂.1)
  map_mul' T₁ T₂ := Subtype.ext (alphaRaw_mul hμ hD hφ T₁.1 T₂.1)
  map_star' T := Subtype.ext (alphaRaw_star hμ hD hφ T.1)

@[simp]
theorem coe_alphaSpakulaHom (T : Metric.UniformRoeAlgebra D) :
    (alphaSpakulaHom hμ hD hφ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = alphaRaw hμ hD hφ T := rfl

theorem norm_alphaSpakulaHom (T : Metric.UniformRoeAlgebra D) :
    ‖alphaSpakulaHom hμ hD hφ T‖ = ‖T‖ := norm_alphaRaw hμ hD hφ T.1

/-- `alphaSpakulaHom` is an isometric embedding of `C^*_u(D)` into `C^*_k(X)`. -/
theorem isometry_alphaSpakulaHom : Isometry (alphaSpakulaHom hμ hD hφ) :=
  AddMonoidHomClass.isometry_of_norm (alphaSpakulaHom hμ hD hφ) (norm_alphaSpakulaHom hμ hD hφ)

/-- Isometric non-unital `*`-homomorphism `α^{D, φ} : C^*_u(D) →⋆ₙₐ[ℂ] C^*(X, L²(X, μ))` into the
Roe algebra. -/
noncomputable def alphaHom : Metric.UniformRoeAlgebra D →⋆ₙₐ[ℂ] RoeL2Algebra μ where
  toFun T := ⟨alphaRaw hμ hD hφ T.1, alphaRaw_mem_roeL2Subalgebra hμ hD hφ T.2⟩
  map_smul' c T := Subtype.ext (alphaRaw_smul hμ hD hφ c T.1)
  map_zero' := Subtype.ext (alphaRaw_zero hμ hD hφ)
  map_add' T₁ T₂ := Subtype.ext (alphaRaw_add hμ hD hφ T₁.1 T₂.1)
  map_mul' T₁ T₂ := Subtype.ext (alphaRaw_mul hμ hD hφ T₁.1 T₂.1)
  map_star' T := Subtype.ext (alphaRaw_star hμ hD hφ T.1)

@[simp]
theorem coe_alphaHom (T : Metric.UniformRoeAlgebra D) :
    (alphaHom hμ hD hφ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = alphaRaw hμ hD hφ T := rfl

theorem norm_alphaHom (T : Metric.UniformRoeAlgebra D) :
    ‖alphaHom hμ hD hφ T‖ = ‖T‖ := norm_alphaRaw hμ hD hφ T.1

/-- `alphaHom` is an isometric embedding of `C^*_u(D)` into `C^*(X, L²(X, μ))`. -/
theorem isometry_alphaHom : Isometry (alphaHom hμ hD hφ) :=
  AddMonoidHomClass.isometry_of_norm (alphaHom hμ hD hφ) (norm_alphaHom hμ hD hφ)

/-- Contractive completely positive compression map `β^{D, φ} : C^*(X, L²(X, μ)) →L[ℂ] C^*_u(D)`.
-/
noncomputable def betaCLM : RoeL2Algebra μ →L[ℂ] Metric.UniformRoeAlgebra D :=
  LinearMap.mkContinuous
    { toFun := fun S ↦ ⟨betaRaw hμ hD hφ S.1, betaRaw_mem_uniformRoeSubalgebra hμ hD hφ S.2⟩
      map_add' := fun S₁ S₂ ↦ Subtype.ext (betaRaw_add hμ hD hφ S₁.1 S₂.1)
      map_smul' := fun c S ↦ Subtype.ext (betaRaw_smul hμ hD hφ c S.1) }
    1 fun S ↦ by rw [one_mul]; exact norm_betaRaw_le hμ hD hφ S.1

@[simp]
theorem coe_betaCLM (S : RoeL2Algebra μ) :
    (betaCLM hμ hD hφ S : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) = betaRaw hμ hD hφ S :=
  rfl

theorem norm_betaCLM_le : ‖betaCLM hμ hD hφ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `betaCLM` preserves the involution: `β^{D, φ}(S^*) = (β^{D, φ}(S))^*`. -/
theorem betaCLM_star (S : RoeL2Algebra μ) :
    betaCLM hμ hD hφ (star S) = star (betaCLM hμ hD hφ S) :=
  Subtype.ext (betaRaw_star hμ hD hφ S.1)

/-- `betaCLM` is positive in the $C^*$-algebra order: `0 ≤ S → 0 ≤ β^{D, φ}(S)`. -/
theorem betaCLM_nonneg {S : RoeL2Algebra μ} (hS : 0 ≤ S) : 0 ≤ betaCLM hμ hD hφ S :=
  betaRaw_nonneg hμ hD hφ hS

/-- Left-inverse retraction identity `β^{D, φ}(α^{D, φ}(T)) = T` on `C^*_u(D)`. -/
@[simp]
theorem betaCLM_alphaHom (T : Metric.UniformRoeAlgebra D) :
    betaCLM hμ hD hφ (alphaHom hμ hD hφ T) = T :=
  Subtype.ext (betaRaw_alphaRaw hμ hD hφ T.1)

/-- Compression identity `α^{D, φ}(β^{D, φ}(S)) = α^{D, φ}(1) S α^{D, φ}(1)` in `C^*(X)`. -/
theorem alphaHom_betaCLM (S : RoeL2Algebra μ) :
    alphaHom hμ hD hφ (betaCLM hμ hD hφ S) =
      alphaHom hμ hD hφ 1 * S * alphaHom hμ hD hφ 1 :=
  Subtype.ext <| by
    change alphaRaw hμ hD hφ (betaRaw hμ hD hφ S.1) =
      (alphaRaw hμ hD hφ 1).comp (S.1.comp (alphaRaw hμ hD hφ 1))
    rw [alphaRaw_betaRaw, alphaRaw_one]

/-- Underlying operator identity `α^{D, φ}(β^{D, φ}(S)) = P_D S P_D` on `L²(X, μ)`. -/
theorem coe_alphaHom_betaCLM (S : RoeL2Algebra μ) :
    (alphaHom hμ hD hφ (betaCLM hμ hD hφ S) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) =
      (discretizationProj hμ hD hφ).comp ((S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ).comp
        (discretizationProj hμ hD hφ)) :=
  alphaRaw_betaRaw hμ hD hφ S.1

/-- Complete positivity of `betaCLM : C^*(X, L²(X, μ)) →L[ℂ] C^*_u(D)`. -/
theorem betaCLM_completelyPositive (m : ℕ) (A : Fin m → Fin m → RoeL2Algebra μ)
    (hA : ∀ v : Fin m → Lp ℂ 2 μ,
      0 ≤ ∑ i, ∑ j, ⟪v i, (A i j : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (v j)⟫_ℂ)
    (w : Fin m → lp (fun _ : D ↦ ℂ) 2) :
    0 ≤ ∑ i, ∑ j, ⟪w i,
      (betaCLM hμ hD hφ (A i j) : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) (w j)⟫_ℂ :=
  betaRaw_completelyPositive hμ hD hφ m (fun i j ↦ (A i j : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) hA w

end BundledMaps

section CanonicalBundledMaps

variable {X : Type*} [MetricSpace X] [ProperSpace X] [Nonempty X] [PerfectSpace X]
  [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
variable {D : Set X} (hD : IsDeloneSet D)

/-- Canonical discretization embedding `α^D : C^*_u(D) →⋆ₙₐ[ℂ] C^*_k(X)` via `canonicalDelonePou`.
-/
noncomputable def canonicalAlphaSpakulaHom :
    Metric.UniformRoeAlgebra D →⋆ₙₐ[ℂ] SpakulaRoeAlgebra μ :=
  alphaSpakulaHom hμ hD.isDeloneWith_canonical (canonicalDelonePou_spec hμ hD)

lemma canonicalAlphaSpakulaHom_def :
    canonicalAlphaSpakulaHom hμ hD =
      alphaSpakulaHom hμ hD.isDeloneWith_canonical (canonicalDelonePou_spec hμ hD) := rfl

/-- Canonical discretization embedding `α^D : C^*_u(D) →⋆ₙₐ[ℂ] C^*(X, L²(X, μ))` via
`canonicalDelonePou`. -/
noncomputable def canonicalAlphaHom : Metric.UniformRoeAlgebra D →⋆ₙₐ[ℂ] RoeL2Algebra μ :=
  alphaHom hμ hD.isDeloneWith_canonical (canonicalDelonePou_spec hμ hD)

lemma canonicalAlphaHom_def :
    canonicalAlphaHom hμ hD =
      alphaHom hμ hD.isDeloneWith_canonical (canonicalDelonePou_spec hμ hD) := rfl

/-- Canonical completely positive compression map `β^D : C^*(X, L²(X, μ)) →L[ℂ] C^*_u(D)` via
`canonicalDelonePou`. -/
noncomputable def canonicalBetaCLM : RoeL2Algebra μ →L[ℂ] Metric.UniformRoeAlgebra D :=
  betaCLM hμ hD.isDeloneWith_canonical (canonicalDelonePou_spec hμ hD)

lemma canonicalBetaCLM_def :
    canonicalBetaCLM hμ hD =
      betaCLM hμ hD.isDeloneWith_canonical (canonicalDelonePou_spec hμ hD) := rfl

end CanonicalBundledMaps

/-! ### Partition-of-Unity Independence: Convex Homotopy -/

section ConvexCombDef

variable {X : Type*}

/-- Convex combination `(1 - t) φ + t φ'` of two families of real-valued functions indexed by
`D`, parameterized by `t ∈ [0, 1]`. -/
def convexCombPou {D : Set X} (t : Set.Icc (0 : ℝ) 1) (φ φ' : D → X → ℝ) : D → X → ℝ :=
  fun u x ↦ (1 - t.1) * φ u x + t.1 * φ' u x

lemma convexCombPou_def {D : Set X} (t : Set.Icc (0 : ℝ) 1) (φ φ' : D → X → ℝ) :
    convexCombPou t φ φ' = fun u x ↦ (1 - t.1) * φ u x + t.1 * φ' u x := rfl

@[simp]
lemma convexCombPou_apply {D : Set X} (t : Set.Icc (0 : ℝ) 1) (φ φ' : D → X → ℝ) (u : D) (x : X) :
    convexCombPou t φ φ' u x = (1 - t.1) * φ u x + t.1 * φ' u x := rfl

@[simp]
lemma convexCombPou_zero {D : Set X} (φ φ' : D → X → ℝ) :
    convexCombPou ⟨0, by norm_num, by norm_num⟩ φ φ' = φ := by ext u x; simp

@[simp]
lemma convexCombPou_one {D : Set X} (φ φ' : D → X → ℝ) :
    convexCombPou ⟨1, by norm_num, by norm_num⟩ φ φ' = φ' := by ext u x; simp

end ConvexCombDef

section ConvexHomotopy

variable {X : Type*} [MetricSpace X]

/-- Any convex combination of two `(r, R)`-Delone partitions of unity is again an `(r, R)`-Delone
partition of unity. -/
theorem isDelonePartitionOfUnity_convexCombPou {r R : ℝ} {D : Set X} {φ φ' : D → X → ℝ}
    (hφ : IsDelonePartitionOfUnity r R D φ) (hφ' : IsDelonePartitionOfUnity r R D φ')
    (t : Set.Icc (0 : ℝ) 1) :
    IsDelonePartitionOfUnity r R D (convexCombPou t φ φ') := by
  have ht0 : 0 ≤ t.1 := t.2.1; have ht1 : t.1 ≤ 1 := t.2.2
  refine ⟨fun u x ↦ ⟨?_, ?_⟩, fun u ↦ ?_, fun u x hx ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (by linarith) (hφ.nonneg u x))
      (mul_nonneg ht0 (hφ'.nonneg u x))
  · dsimp only [convexCombPou]; nlinarith [hφ.le_one u x, hφ'.le_one u x]
  · have hsupp : Function.support (convexCombPou t φ φ' u) ⊆
        Function.support (φ u) ∪ Function.support (φ' u) := fun x hx ↦ by
      by_contra hnot
      rw [Set.mem_union, Function.mem_support, Function.mem_support, not_or, not_not, not_not]
        at hnot
      exact hx (by simp [hnot.1, hnot.2])
    exact (closure_mono hsupp).trans <|
      closure_union.subset.trans (Set.union_subset (hφ.tsupport_subset u) (hφ'.tsupport_subset u))
  · simp [hφ.eq_one_on_ball u hx, hφ'.eq_one_on_ball u hx]
  · refine ((hφ.finite_support_eval x).union (hφ'.finite_support_eval x)).subset fun u hu ↦ ?_
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    exact hu (by simp [hnot.1, hnot.2])
  · rw [show (fun u : D ↦ convexCombPou t φ φ' u x) =
        fun u : D ↦ (1 - t.1) * φ u x + t.1 * φ' u x from rfl,
      ((hφ.summable_eval x).mul_left _).tsum_add ((hφ'.summable_eval x).mul_left _),
      tsum_mul_left, tsum_mul_left, hφ.tsum_eq_one x, hφ'.tsum_eq_one x]; ring
  · obtain ⟨L, hL_pos, hLip⟩ := hφ.2.2.2.2.2
    obtain ⟨L', _, hLip'⟩ := hφ'.2.2.2.2.2
    refine ⟨max L L', lt_of_lt_of_le hL_pos (by exact_mod_cast le_max_left L L'), fun u ↦ ?_⟩
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, convexCombPou_apply, convexCombPou_apply]
    have h1 := (hLip u).dist_le_mul x y; have h2 := (hLip' u).dist_le_mul x y
    rw [Real.dist_eq] at h1 h2
    have hmax1 : (L : ℝ) ≤ (max L L' : ℝ≥0) := by exact_mod_cast le_max_left L L'
    have hmax2 : (L' : ℝ) ≤ (max L L' : ℝ≥0) := by exact_mod_cast le_max_right L L'
    calc |(1 - t.1) * φ u x + t.1 * φ' u x - ((1 - t.1) * φ u y + t.1 * φ' u y)|
      _ = |(1 - t.1) * (φ u x - φ u y) + t.1 * (φ' u x - φ' u y)| := by ring_nf
      _ ≤ (1 - t.1) * |φ u x - φ u y| + t.1 * |φ' u x - φ' u y| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
      _ ≤ (1 - t.1) * ((max L L' : ℝ≥0) * dist x y) + t.1 * ((max L L' : ℝ≥0) * dist x y) :=
          add_le_add (mul_le_mul_of_nonneg_left
              (h1.trans (mul_le_mul_of_nonneg_right hmax1 dist_nonneg)) (by linarith))
            (mul_le_mul_of_nonneg_left
              (h2.trans (mul_le_mul_of_nonneg_right hmax2 dist_nonneg)) ht0)
      _ = (max L L' : ℝ≥0) * dist x y := by ring

variable [MeasurableSpace X] [BorelSpace X]

private lemma synthesisCLM_convexCombPou {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D) {φ φ' : D → X → ℝ}
    (hφ : IsDelonePartitionOfUnity r R D φ) (hφ' : IsDelonePartitionOfUnity r R D φ')
    (t : Set.Icc (0 : ℝ) 1) :
    synthesisCLM hμ hD (isDelonePartitionOfUnity_convexCombPou hφ hφ' t) =
      ((1 - t.1 : ℝ) : ℂ) • synthesisCLM hμ hD hφ + ((t.1 : ℝ) : ℂ) • synthesisCLM hμ hD hφ' := by
  classical
  refine ContinuousLinearMap.ext fun ξ ↦ Lp.ext ?_
  filter_upwards [coeFn_synthesisCLM hμ hD (isDelonePartitionOfUnity_convexCombPou hφ hφ' t) ξ,
    Lp.coeFn_add (((1 - t.1 : ℝ) : ℂ) • synthesisCLM hμ hD hφ ξ)
      (((t.1 : ℝ) : ℂ) • synthesisCLM hμ hD hφ' ξ),
    Lp.coeFn_smul ((1 - t.1 : ℝ) : ℂ) (synthesisCLM hμ hD hφ ξ),
    Lp.coeFn_smul ((t.1 : ℝ) : ℂ) (synthesisCLM hμ hD hφ' ξ),
    coeFn_synthesisCLM hμ hD hφ ξ, coeFn_synthesisCLM hμ hD hφ' ξ]
    with x ht_syn hadd hsm1 hsm2 h1 h2
  simp only [add_apply, smul_apply]
  rw [ht_syn, hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, h1, h2]
  let S : Finset D := (hφ.finite_support_eval x).toFinset ∪ (hφ'.finite_support_eval x).toFinset
  have hzero_l : ∀ u ∉ S, φ u x = 0 := fun u hu ↦ by
    by_contra hne
    exact hu (Finset.mem_union_left _ ((hφ.finite_support_eval x).mem_toFinset.mpr hne))
  have hzero_r : ∀ u ∉ S, φ' u x = 0 := fun u hu ↦ by
    by_contra hne
    exact hu (Finset.mem_union_right _ ((hφ'.finite_support_eval x).mem_toFinset.mpr hne))
  have hst : (∑' u : D, ξ u * (convexCombPou t φ φ' u x : ℂ)) =
      ∑ u ∈ S, ξ u * (convexCombPou t φ φ' u x : ℂ) :=
    tsum_eq_sum fun u hu ↦ by simp [convexCombPou_apply, hzero_l u hu, hzero_r u hu]
  have hs1 : (∑' u : D, ξ u * (φ u x : ℂ)) = ∑ u ∈ S, ξ u * (φ u x : ℂ) :=
    tsum_eq_sum fun u hu ↦ by simp [hzero_l u hu]
  have hs2 : (∑' u : D, ξ u * (φ' u x : ℂ)) = ∑ u ∈ S, ξ u * (φ' u x : ℂ) :=
    tsum_eq_sum fun u hu ↦ by simp [hzero_r u hu]
  rw [hst, hs1, hs2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [convexCombPou_apply]; push_cast; ring

private lemma continuous_invSqrt_of_coercive {T H : Type*} [TopologicalSpace T]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G S S_inv : T → H →L[ℂ] H} {c M : ℝ} (hc : 0 < c)
    (hG_cont : Continuous G) (hG_sa : ∀ t, IsSelfAdjoint (G t))
    (hG_coer : ∀ t ξ, c * ‖ξ‖ ^ 2 ≤ RCLike.re ⟪ξ, G t ξ⟫_ℂ)
    (hG_norm : ∀ t, ‖G t‖ ≤ M) (hS_pos : ∀ t, (S t).IsPositive)
    (hS_sq : ∀ t, (S t).comp (S t) = G t) (hS_inv : ∀ t, (S_inv t).comp (S t) = 1) :
    Continuous S_inv := by
  have hspec_sub : ∀ t, spectrum ℝ (G t) ⊆ Set.Icc c M := fun t x hx ↦ by
    have hlo_op : (c : ℂ) • (1 : H →L[ℂ] H) ≤ G t :=
      (ContinuousLinearMap.smul_one_le_iff_isSelfAdjoint_and_re_inner_ge (G t) c).mpr
        ⟨hG_sa t, hG_coer t⟩
    have halg_eq : algebraMap ℝ (H →L[ℂ] H) c = (c : ℂ) • (1 : H →L[ℂ] H) := by
      rw [IsScalarTower.algebraMap_apply ℝ ℂ (H →L[ℂ] H), Algebra.algebraMap_eq_smul_one,
        Complex.coe_algebraMap]
    have hx_sub : x - c ∈ spectrum ℝ (G t - algebraMap ℝ (H →L[ℂ] H) c) := by
      rw [spectrum.mem_iff] at hx ⊢
      rwa [show algebraMap ℝ (H →L[ℂ] H) (x - c) - (G t - algebraMap ℝ (H →L[ℂ] H) c) =
          algebraMap ℝ (H →L[ℂ] H) x - G t by rw [map_sub]; abel]
    have hcx : c ≤ x := sub_nonneg.mp
      (spectrum_nonneg_of_nonneg (sub_nonneg.mpr (halg_eq ▸ hlo_op)) hx_sub)
    have hone : ‖(1 : H →L[ℂ] H)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
    have hx_abs : |x| ≤ ‖G t‖ := by
      simpa [Real.norm_eq_abs] using
        (spectrum.norm_le_norm_mul_of_mem hx).trans (mul_le_of_le_one_right (norm_nonneg _) hone)
    exact ⟨hcx, (le_abs_self x).trans (hx_abs.trans (hG_norm t))⟩
  have hS_inv_eq : S_inv = fun t ↦ cfc (fun x : ℝ ↦ (Real.sqrt x)⁻¹) (G t) := funext fun t ↦ by
    have hG_nonneg : 0 ≤ G t := ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_and_isUnit_of_coercive (hG_sa t) hc (hG_coer t)).1
    have hS_nonneg : 0 ≤ S t := ContinuousLinearMap.nonneg_iff_isPositive.mpr (hS_pos t)
    have hsqrt_eq : S t = cfc Real.sqrt (G t) := by
      have h1 : S t = CFC.sqrt (G t) :=
        ((CFC.sqrt_eq_iff (G t) (S t) hG_nonneg hS_nonneg).mpr (hS_sq t)).symm
      rw [h1, CFC.sqrt_eq_real_sqrt (G t) hG_nonneg, cfcₙ_eq_cfc]
    have hcont_inv : ContinuousOn (fun x : ℝ ↦ (Real.sqrt x)⁻¹) (spectrum ℝ (G t)) :=
      Real.continuous_sqrt.continuousOn.inv₀ fun x hx ↦
        (Real.sqrt_pos.mpr (hc.trans_le (hspec_sub t hx).1)).ne'
    have hmul_one : cfc Real.sqrt (G t) * cfc (fun x : ℝ ↦ (Real.sqrt x)⁻¹) (G t) = 1 := by
      rw [← cfc_mul Real.sqrt (fun x : ℝ ↦ (Real.sqrt x)⁻¹) (G t)
        Real.continuous_sqrt.continuousOn hcont_inv]
      calc cfc (fun x : ℝ ↦ Real.sqrt x * (Real.sqrt x)⁻¹) (G t)
        _ = cfc (fun _ : ℝ ↦ (1 : ℝ)) (G t) := cfc_congr fun x hx ↦
            mul_inv_cancel₀ (Real.sqrt_pos.mpr (hc.trans_le (hspec_sub t hx).1)).ne'
        _ = 1 := by rw [cfc_const (1 : ℝ) (G t), map_one]
    calc S_inv t
      _ = S_inv t * (S t * cfc (fun x : ℝ ↦ (Real.sqrt x)⁻¹) (G t)) := by
          rw [hsqrt_eq, hmul_one, mul_one]
      _ = (S_inv t * S t) * cfc (fun x : ℝ ↦ (Real.sqrt x)⁻¹) (G t) := (mul_assoc _ _ _).symm
      _ = cfc (fun x : ℝ ↦ (Real.sqrt x)⁻¹) (G t) := by
          change ((S_inv t).comp (S t)) * _ = _; rw [hS_inv t, one_mul]
  rw [hS_inv_eq]
  exact Continuous.cfc' isCompact_Icc (fun x : ℝ ↦ (Real.sqrt x)⁻¹) hG_cont hspec_sub
    (Real.continuous_sqrt.continuousOn.inv₀ fun x hx ↦
      (Real.sqrt_pos.mpr (hc.trans_le hx.1)).ne') hG_sa

private lemma continuous_discretizationIsometry_convexCombPou {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ φ' : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    (hφ' : IsDelonePartitionOfUnity r R D φ') :
    Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦
      (discretizationIsometry hμ hD (isDelonePartitionOfUnity_convexCombPou hφ hφ' t)
        ).toContinuousLinearMap) := by
  let V : Set.Icc (0 : ℝ) 1 → lp (fun _ : D ↦ ℂ) 2 →L[ℂ] Lp ℂ 2 μ :=
    fun t ↦ synthesisCLM hμ hD (isDelonePartitionOfUnity_convexCombPou hφ hφ' t)
  have hV_cont : Continuous V := by
    have hrew : V = fun t : Set.Icc (0 : ℝ) 1 ↦
        ((1 - t.1 : ℝ) : ℂ) • synthesisCLM hμ hD hφ +
          ((t.1 : ℝ) : ℂ) • synthesisCLM hμ hD hφ' :=
      funext (synthesisCLM_convexCombPou hμ hD hφ hφ')
    rw [hrew]
    exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).smul
        continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const)
  let G : Set.Icc (0 : ℝ) 1 → lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2 :=
    fun t ↦ gramOperator hμ hD (isDelonePartitionOfUnity_convexCombPou hφ hφ' t)
  have hG_cont : Continuous G := by
    rw [show G = fun t ↦ (V t).adjoint.comp (V t) from
      funext fun t ↦ (adjoint_comp_synthesisCLM_eq_gramOperator hμ hD _).symm]
    exact (ContinuousLinearMap.compL ℂ (lp (fun _ : D ↦ ℂ) 2) (Lp ℂ 2 μ)
      (lp (fun _ : D ↦ ℂ) 2)).continuous₂.comp
        (((ContinuousLinearMap.adjoint : _ ≃ₗᵢ⋆[ℂ] _).continuous.comp hV_cont).prodMk hV_cont)
  obtain ⟨c, hc, _, _, hc_bounds⟩ := hμ (r / 6) (by linarith [hD.1])
  set M : ℝ := max c ((‖synthesisCLM hμ hD hφ‖ + ‖synthesisCLM hμ hD hφ'‖) ^ 2 + 1)
  have hG_norm : ∀ t : Set.Icc (0 : ℝ) 1, ‖G t‖ ≤ M := fun t ↦ by
    have hVt_le : ‖V t‖ ≤ ‖synthesisCLM hμ hD hφ‖ + ‖synthesisCLM hμ hD hφ'‖ := by
      dsimp only [V]; rw [synthesisCLM_convexCombPou hμ hD hφ hφ' t]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith [t.2.2])]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [t.2.1])
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
        exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
    rw [show G t = (V t).adjoint.comp (V t) from
      (adjoint_comp_synthesisCLM_eq_gramOperator hμ hD _).symm]
    have h1 : ‖(V t).adjoint.comp (V t)‖ ≤ ‖V t‖ ^ 2 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq <| by
        rw [LinearIsometryEquiv.norm_map, sq]
    exact h1.trans <| (pow_le_pow_left₀ (norm_nonneg _) hVt_le 2).trans <|
      (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  have hGinv_cont : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦
      gramOperatorInvSqrt hμ hD (isDelonePartitionOfUnity_convexCombPou hφ hφ' t)) :=
    continuous_invSqrt_of_coercive hc hG_cont (fun t ↦ isSelfAdjoint_gramOperator hμ hD _)
      (fun t ↦ gramOperator_coercive_of_measure_ball_ge hμ hD _ hc fun y ↦ (hc_bounds y).1)
      hG_norm (fun t ↦ (gramOperatorSqrt_and_inv_spec hμ hD _).2.2.2.2.1)
      (fun t ↦ (gramOperatorSqrt_and_inv_spec hμ hD _).2.2.2.2.2.2.1)
      (fun t ↦ (gramOperatorSqrt_and_inv_spec hμ hD _).2.2.2.2.2.2.2.2)
  rw [show (fun t : Set.Icc (0 : ℝ) 1 ↦
      (discretizationIsometry hμ hD (isDelonePartitionOfUnity_convexCombPou hφ hφ' t)
        ).toContinuousLinearMap) =
      fun t ↦ (V t).comp
        (gramOperatorInvSqrt hμ hD (isDelonePartitionOfUnity_convexCombPou hφ hφ' t)) from
    funext fun _ ↦ toContinuousLinearMap_discretizationIsometry hμ hD _]
  exact (ContinuousLinearMap.compL ℂ (lp (fun _ : D ↦ ℂ) 2) (lp (fun _ : D ↦ ℂ) 2)
    (Lp ℂ 2 μ)).continuous₂.comp (hV_cont.prodMk hGinv_cont)

/-- Operator-norm continuity of the convex homotopy `t ↦ α^{D, φ_t}(T)` on `B(L²(X, μ))`. -/
theorem continuous_alphaRaw_convexCombPou {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D) {φ φ' : D → X → ℝ}
    (hφ : IsDelonePartitionOfUnity r R D φ) (hφ' : IsDelonePartitionOfUnity r R D φ')
    (T : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2) :
    Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦
      alphaRaw hμ hD (isDelonePartitionOfUnity_convexCombPou hφ hφ' t) T) := by
  have hU := continuous_discretizationIsometry_convexCombPou hμ hD hφ hφ'
  have hTU := (ContinuousLinearMap.compL ℂ (Lp ℂ 2 μ) (lp (fun _ : D ↦ ℂ) 2)
      (lp (fun _ : D ↦ ℂ) 2) T).continuous.comp
    ((ContinuousLinearMap.adjoint : _ ≃ₗᵢ⋆[ℂ] _).continuous.comp hU)
  exact (ContinuousLinearMap.compL ℂ (Lp ℂ 2 μ) (lp (fun _ : D ↦ ℂ) 2)
    (Lp ℂ 2 μ)).continuous₂.comp (hU.prodMk hTU)

/-- Operator-norm continuity of the convex homotopy `t ↦ β^{D, φ_t}(S)` on `B(ℓ²(D, ℂ))`. -/
theorem continuous_betaRaw_convexCombPou {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ)
    {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D) {φ φ' : D → X → ℝ}
    (hφ : IsDelonePartitionOfUnity r R D φ) (hφ' : IsDelonePartitionOfUnity r R D φ')
    (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦
      betaRaw hμ hD (isDelonePartitionOfUnity_convexCombPou hφ hφ' t) S) := by
  have hU := continuous_discretizationIsometry_convexCombPou hμ hD hφ hφ'
  have hU_adj := (ContinuousLinearMap.adjoint : _ ≃ₗᵢ⋆[ℂ] _).continuous.comp hU
  have hSU := (ContinuousLinearMap.compL ℂ (lp (fun _ : D ↦ ℂ) 2) (Lp ℂ 2 μ)
    (Lp ℂ 2 μ) S).continuous.comp hU
  exact (ContinuousLinearMap.compL ℂ (lp (fun _ : D ↦ ℂ) 2) (Lp ℂ 2 μ)
    (lp (fun _ : D ↦ ℂ) 2)).continuous₂.comp (hU_adj.prodMk hSU)

/-- Operator-norm continuity of the convex homotopy `t ↦ α^{D, φ_t}(T)` in `C^*_k(X)`. -/
theorem continuous_alphaSpakulaHom_convexCombPou [ProperSpace X] {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ φ' : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    (hφ' : IsDelonePartitionOfUnity r R D φ') (T : Metric.UniformRoeAlgebra D) :
    Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦
      alphaSpakulaHom hμ hD (isDelonePartitionOfUnity_convexCombPou hφ hφ' t) T) :=
  (continuous_alphaRaw_convexCombPou hμ hD hφ hφ' T.1).subtype_mk _

/-- Operator-norm continuity of the convex homotopy `t ↦ α^{D, φ_t}(T)` in `C^*(X)`. -/
theorem continuous_alphaHom_convexCombPou [ProperSpace X] {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ φ' : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    (hφ' : IsDelonePartitionOfUnity r R D φ') (T : Metric.UniformRoeAlgebra D) :
    Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦
      alphaHom hμ hD (isDelonePartitionOfUnity_convexCombPou hφ hφ' t) T) :=
  (continuous_alphaRaw_convexCombPou hμ hD hφ hφ' T.1).subtype_mk _

/-- Operator-norm continuity of the convex homotopy `t ↦ β^{D, φ_t}(S)` in `C^*_u(D)`. -/
theorem continuous_betaCLM_convexCombPou [ProperSpace X] {μ : Measure X}
    (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D)
    {φ φ' : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ)
    (hφ' : IsDelonePartitionOfUnity r R D φ') (S : RoeL2Algebra μ) :
    Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦
      betaCLM hμ hD (isDelonePartitionOfUnity_convexCombPou hφ hφ' t) S) :=
  (continuous_betaRaw_convexCombPou hμ hD hφ hφ' S.1).subtype_mk _

end ConvexHomotopy

/-! ### Partition-of-Unity Independence: Unitary Equivalence -/

section UnitaryEquivalence

private lemma countable_of_orthonormal_secondCountable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [SecondCountableTopology H] {w : Set H}
    (hw : Orthonormal ℂ ((↑) : w → H)) : Countable w := by
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense H
  have hex : ∀ x : w, ∃ y : s, dist (y : H) (x : H) < 1 / 2 := fun x ↦ by
    obtain ⟨y, hyb, hys⟩ := hs_dense.inter_open_nonempty (Metric.ball (x : H) (1 / 2))
      Metric.isOpen_ball ⟨(x : H), Metric.mem_ball_self (by norm_num)⟩
    exact ⟨⟨y, hys⟩, Metric.mem_ball.mp hyb⟩
  choose g hg using hex
  have hginj : Function.Injective g := fun x₁ x₂ hge ↦ by
    by_contra hne
    have hdist_sq : dist (x₁ : H) (x₂ : H) ^ 2 = 2 := by
      rw [dist_eq_norm, ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sub_left, inner_sub_right,
        inner_sub_right, hw.2 hne, hw.2 (Ne.symm hne)]
      have h1 : ⟪(x₁ : H), (x₁ : H)⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hw.1 x₁]; simp
      have h2 : ⟪(x₂ : H), (x₂ : H)⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hw.1 x₂]; simp
      rw [h1, h2]; norm_num
    have hlt1 : dist (x₁ : H) (x₂ : H) < 1 := by
      have htri := dist_triangle (x₁ : H) (g x₁ : H) (x₂ : H)
      rw [dist_comm (x₁ : H) (g x₁ : H)] at htri
      have h1 := hg x₁; have h2 := hg x₂; rw [hge] at h1 htri; linarith
    nlinarith [dist_nonneg (x := (x₁ : H)) (y := (x₂ : H))]
  have : Countable s := hs_count.to_subtype
  exact hginj.countable

private lemma nonempty_linearIsometryEquiv_of_separable_infinite {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [SecondCountableTopology H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] [SecondCountableTopology H₂]
    (h1 : ¬ FiniteDimensional ℂ H₁) (h2 : ¬ FiniteDimensional ℂ H₂) :
    Nonempty (H₁ ≃ₗᵢ[ℂ] H₂) := by
  obtain ⟨w₁, b₁, hb₁_coe⟩ := exists_hilbertBasis ℂ H₁
  obtain ⟨w₂, b₂, hb₂_coe⟩ := exists_hilbertBasis ℂ H₂
  have : Countable w₁ := countable_of_orthonormal_secondCountable (hb₁_coe ▸ b₁.orthonormal)
  have : Countable w₂ := countable_of_orthonormal_secondCountable (hb₂_coe ▸ b₂.orthonormal)
  have : Infinite w₁ := not_finite_iff_infinite.mp fun _ ↦
    have := Fintype.ofFinite w₁
    h1 (LinearEquiv.finiteDimensional b₁.toOrthonormalBasis.toBasis.equivFun.symm)
  have : Infinite w₂ := not_finite_iff_infinite.mp fun _ ↦
    have := Fintype.ofFinite w₂
    h2 (LinearEquiv.finiteDimensional b₂.toOrthonormalBasis.toBasis.equivFun.symm)
  have : Encodable w₁ := Encodable.ofCountable w₁
  have : Encodable w₂ := Encodable.ofCountable w₂
  have : Denumerable w₁ := Denumerable.ofEncodableOfInfinite w₁
  have : Denumerable w₂ := Denumerable.ofEncodableOfInfinite w₂
  let e : w₁ ≃ w₂ := (Denumerable.eqv w₁).trans (Denumerable.eqv w₂).symm
  let b₂' : HilbertBasis w₁ ℂ H₂ := HilbertBasis.mk (b₂.orthonormal.comp e e.injective) <| by
    rw [Set.range_comp, e.range_eq_univ, Set.image_univ, b₂.dense_span]
  exact ⟨b₁.repr.trans b₂'.repr.symm⟩

private lemma secondCountable_Lp_of_proper {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ) :
    SecondCountableTopology (Lp ℂ 2 μ) := by
  have : IsLocallyFiniteMeasure μ := hμ.isLocallyFiniteMeasure
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : MeasurableSpace.CountablyGenerated X := by
    obtain ⟨b, hb_count, _, hb_basis⟩ := TopologicalSpace.exists_countable_basis X
    exact ⟨b, hb_count, by
      rw [BorelSpace.measurable_eq (α := X),
        borel_eq_generateFrom_of_subbasis hb_basis.eq_generateFrom]⟩
  have : MeasureTheory.IsSeparable μ := MeasureTheory.isSeparable_of_sigmaFinite μ
  infer_instance

private lemma not_finiteDimensional_orthogonal_range_discretizationProj {X : Type*}
    [MetricSpace X] [PerfectSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X}
    (hD : IsDeloneWith r R D) {φ : D → X → ℝ} (hφ : IsDelonePartitionOfUnity r R D φ) :
    ¬ FiniteDimensional ℂ
      ((LinearMap.range (discretizationProj hμ hD hφ).toLinearMap)ᗮ : Submodule ℂ (Lp ℂ 2 μ)) := by
  have : μ.IsOpenPosMeasure := hμ.isOpenPosMeasure
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨u₀_val, hu₀D, _⟩ := hD.2.2.2 x₀
  let u₀ : D := ⟨u₀_val, hu₀D⟩; let B : Set X := Metric.ball u₀.1 (r / 6)
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_fin : μ B ≠ ⊤ := hμ.measure_ball_ne_top u₀.1 (r / 6)
  have hnot_fd_B : ¬ FiniteDimensional ℂ (Lp ℂ 2 (μ.restrict B)) :=
    CellL2.not_finiteDimensional_restrict_of_isOpen_of_perfectSpace μ Metric.isOpen_ball
      ⟨u₀.1, Metric.mem_ball_self (by linarith [hD.1])⟩ hB_fin
  have : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hB_fin.lt_top⟩
  let oneB : Lp ℂ 2 (μ.restrict B) := (memLp_const (1 : ℂ)).toLp (fun _ : X ↦ (1 : ℂ))
  let L : Lp ℂ 2 (μ.restrict B) →ₗ[ℂ] ℂ := (innerSL ℂ oneB).toLinearMap
  let Z : Submodule ℂ (Lp ℂ 2 (μ.restrict B)) := LinearMap.ker L
  have hnot_fd_Z : ¬ FiniteDimensional ℂ Z := fun _ ↦ by
    have : FiniteDimensional ℂ (Lp ℂ 2 (μ.restrict B) ⧸ Z) :=
      LinearEquiv.finiteDimensional (LinearMap.quotKerEquivRange L).symm
    exact hnot_fd_B (Module.Finite.of_submodule_quotient Z)
  have hZ_sub : ∀ g : Z, CellL2.zeroExtendLI ℂ μ hB_meas g.1 ∈
      (LinearMap.range (discretizationProj hμ hD hφ).toLinearMap)ᗮ := fun g ↦ by
    rw [Submodule.mem_orthogonal]; intro h hh
    rw [(range_discretizationProj_eq_range_synthesisCLM hμ hD hφ).1] at hh
    obtain ⟨ξ, rfl⟩ := hh
    rw [← inner_conj_symm, CellL2.inner_zeroExtendLI_eq ℂ μ hB_meas]
    have hres_eq : CellL2.restrictCLM ℂ μ B (synthesisCLM hμ hD hφ ξ) = ξ u₀ • oneB := Lp.ext <| by
      filter_upwards [CellL2.coeFn_restrictCLM ℂ μ (U := B) (synthesisCLM hμ hD hφ ξ),
        ae_restrict_of_ae (coeFn_synthesisCLM hμ hD hφ ξ), Lp.coeFn_smul (ξ u₀) oneB,
        (memLp_const (1 : ℂ)).coeFn_toLp, self_mem_ae_restrict hB_meas]
        with x hres hsyn hsm hone hxB
      rw [hres, hsyn, hsm, Pi.smul_apply, smul_eq_mul, hone, mul_one, tsum_eq_single u₀]
      · rw [hφ.eq_one_on_ball u₀ hxB, Complex.ofReal_one, mul_one]
      · intro v hvu; rw [hφ.eq_zero_on_ball_of_ne hvu hxB, Complex.ofReal_zero, mul_zero]
    simp only [ContinuousLinearMap.coe_coe]
    have hLg : ⟪oneB, g.1⟫_ℂ = 0 := g.2
    rw [hres_eq, inner_smul_right, ← inner_conj_symm, hLg, map_zero, mul_zero, map_zero]
  intro _
  let emb : Z →ₗ[ℂ]
      ((LinearMap.range (discretizationProj hμ hD hφ).toLinearMap)ᗮ : Submodule ℂ (Lp ℂ 2 μ)) :=
    { toFun := fun g ↦ ⟨CellL2.zeroExtendLI ℂ μ hB_meas g.1, hZ_sub g⟩
      map_add' := fun g₁ g₂ ↦ Subtype.ext (map_add _ g₁.1 g₂.1)
      map_smul' := fun c g ↦ Subtype.ext (map_smul _ c g.1) }
  exact hnot_fd_Z (FiniteDimensional.of_injective emb fun g₁ g₂ heq ↦
    Subtype.ext ((CellL2.zeroExtendLI ℂ μ hB_meas).injective (congrArg Subtype.val heq)))

private lemma add_orthogonalProjectionOnto_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    (f : H) : (K.orthogonalProjectionOnto f : H) + (Kᗮ.orthogonalProjectionOnto f : H) = f := by
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.orthogonalProjectionOnto_orthogonal,
    add_comm, sub_add_cancel]

private noncomputable def orthogonalDirectSumLIE {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {K₁ K₂ : Submodule ℂ H}
    [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection]
    (W₀ : K₁ ≃ₗᵢ[ℂ] K₂) (W₁ : K₁ᗮ ≃ₗᵢ[ℂ] K₂ᗮ) : H ≃ₗᵢ[ℂ] H :=
  { toLinearEquiv := LinearEquiv.ofLinearMap
      { toFun := fun f ↦
          (W₀ (K₁.orthogonalProjectionOnto f) : H) + (W₁ (K₁ᗮ.orthogonalProjectionOnto f) : H)
        map_add' := fun f g ↦ by simp only [map_add, Submodule.coe_add]; abel
        map_smul' := fun c f ↦ by
          simp only [map_smul, Submodule.coe_smul, RingHom.id_apply, smul_add] }
      { toFun := fun g ↦
          (W₀.symm (K₂.orthogonalProjectionOnto g) : H) +
            (W₁.symm (K₂ᗮ.orthogonalProjectionOnto g) : H)
        map_add' := fun f g ↦ by simp only [map_add, Submodule.coe_add]; abel
        map_smul' := fun c f ↦ by
          simp only [map_smul, Submodule.coe_smul, RingHom.id_apply, smul_add] }
      (LinearMap.ext fun g ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
        have h1 : K₁.orthogonalProjectionOnto ((W₀.symm (K₂.orthogonalProjectionOnto g) : H) +
            (W₁.symm (K₂ᗮ.orthogonalProjectionOnto g) : H)) =
            W₀.symm (K₂.orthogonalProjectionOnto g) := by
          rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
            Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
              (W₁.symm (K₂ᗮ.orthogonalProjectionOnto g)).2, add_zero]
        have h2 : K₁ᗮ.orthogonalProjectionOnto ((W₀.symm (K₂.orthogonalProjectionOnto g) : H) +
            (W₁.symm (K₂ᗮ.orthogonalProjectionOnto g) : H)) =
            W₁.symm (K₂ᗮ.orthogonalProjectionOnto g) := by
          rw [map_add, Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
              (W₀.symm (K₂.orthogonalProjectionOnto g)).2,
            Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, zero_add]
        rw [h1, h2, W₀.apply_symm_apply, W₁.apply_symm_apply]
        exact add_orthogonalProjectionOnto_eq K₂ g)
      (LinearMap.ext fun f ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
        have h1 : K₂.orthogonalProjectionOnto ((W₀ (K₁.orthogonalProjectionOnto f) : H) +
            (W₁ (K₁ᗮ.orthogonalProjectionOnto f) : H)) =
            W₀ (K₁.orthogonalProjectionOnto f) := by
          rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
            Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
              (W₁ (K₁ᗮ.orthogonalProjectionOnto f)).2, add_zero]
        have h2 : K₂ᗮ.orthogonalProjectionOnto ((W₀ (K₁.orthogonalProjectionOnto f) : H) +
            (W₁ (K₁ᗮ.orthogonalProjectionOnto f) : H)) =
            W₁ (K₁ᗮ.orthogonalProjectionOnto f) := by
          rw [map_add, Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
              (W₀ (K₁.orthogonalProjectionOnto f)).2,
            Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, zero_add]
        rw [h1, h2, W₀.symm_apply_apply, W₁.symm_apply_apply]
        exact add_orthogonalProjectionOnto_eq K₁ f)
    norm_map' := fun f ↦ by
      change ‖(W₀ (K₁.orthogonalProjectionOnto f) : H) +
        (W₁ (K₁ᗮ.orthogonalProjectionOnto f) : H)‖ = ‖f‖
      have horth_out : ⟪(W₀ (K₁.orthogonalProjectionOnto f) : H),
          (W₁ (K₁ᗮ.orthogonalProjectionOnto f) : H)⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal K₂ _).mp (W₁ (K₁ᗮ.orthogonalProjectionOnto f)).2 _
          (W₀ (K₁.orthogonalProjectionOnto f)).2
      have horth_in : ⟪(K₁.orthogonalProjectionOnto f : H),
          (K₁ᗮ.orthogonalProjectionOnto f : H)⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal K₁ _).mp (K₁ᗮ.orthogonalProjectionOnto f).2 _
          (K₁.orthogonalProjectionOnto f).2
      have hsq : ‖(W₀ (K₁.orthogonalProjectionOnto f) : H) +
          (W₁ (K₁ᗮ.orthogonalProjectionOnto f) : H)‖ ^ 2 = ‖f‖ ^ 2 := by
        simp only [sq]
        rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_out,
          show ‖(W₀ (K₁.orthogonalProjectionOnto f) : H)‖ = ‖(K₁.orthogonalProjectionOnto f : H)‖
            from W₀.norm_map _,
          show ‖(W₁ (K₁ᗮ.orthogonalProjectionOnto f) : H)‖ = ‖(K₁ᗮ.orthogonalProjectionOnto f : H)‖
            from W₁.norm_map _,
          ← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_in,
          add_orthogonalProjectionOnto_eq K₁ f]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- Unitary equivalence of discretization isometries and maps across any two `(r, R)`-Delone
partitions of unity over a proper Borel metric measure space of bounded geometry without isolated
points. -/
theorem exists_unitary_intertwining_discretizationIsometry {X : Type*} [MetricSpace X]
    [ProperSpace X] [PerfectSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} (hμ : HasBoundedGeometryMeasure μ) {r R : ℝ} {D : Set X}
    (hD : IsDeloneWith r R D) {φ φ' : D → X → ℝ}
    (hφ : IsDelonePartitionOfUnity r R D φ) (hφ' : IsDelonePartitionOfUnity r R D φ') :
    ∃ W : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ,
      W.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (discretizationIsometry hμ hD hφ).toContinuousLinearMap =
          (discretizationIsometry hμ hD hφ').toContinuousLinearMap ∧
        (∀ T : lp (fun _ : D ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2,
          W.conjStarAlgEquiv (alphaRaw hμ hD hφ T) = alphaRaw hμ hD hφ' T) ∧
        (∀ S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
          betaRaw hμ hD hφ' (W.conjStarAlgEquiv S) = betaRaw hμ hD hφ S) := by
  rcases isEmpty_or_nonempty X with hX | _
  · refine ⟨LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ), ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · exact ContinuousLinearMap.ext fun _ ↦ Lp.ext (Eventually.of_forall fun x ↦ hX.elim x)
    · exact ContinuousLinearMap.ext fun _ ↦ Lp.ext (Eventually.of_forall fun x ↦ hX.elim x)
    · exact ContinuousLinearMap.ext fun _ ↦ lp.ext <| funext fun u ↦ hX.elim u.1
  · let U := discretizationIsometry hμ hD hφ
    let U' := discretizationIsometry hμ hD hφ'
    let K₁ : Submodule ℂ (Lp ℂ 2 μ) := LinearMap.range U.toLinearMap
    let K₂ : Submodule ℂ (Lp ℂ 2 μ) := LinearMap.range U'.toLinearMap
    have hK₁_eq : LinearMap.range (discretizationProj hμ hD hφ).toLinearMap = K₁ :=
      (range_discretizationProj_eq_range_synthesisCLM hμ hD hφ).2
    have hK₂_eq : LinearMap.range (discretizationProj hμ hD hφ').toLinearMap = K₂ :=
      (range_discretizationProj_eq_range_synthesisCLM hμ hD hφ').2
    have : CompleteSpace K₁ := IsComplete.completeSpace_coe <|
      (show (K₁ : Set (Lp ℂ 2 μ)) = U '' Set.univ by ext; simp [K₁]) ▸
        (LinearIsometry.isComplete_image_iff U).mpr isComplete_univ
    have : CompleteSpace K₂ := IsComplete.completeSpace_coe <|
      (show (K₂ : Set (Lp ℂ 2 μ)) = U' '' Set.univ by ext; simp [K₂]) ▸
        (LinearIsometry.isComplete_image_iff U').mpr isComplete_univ
    have : SecondCountableTopology (Lp ℂ 2 μ) := secondCountable_Lp_of_proper hμ
    obtain ⟨W₁⟩ := nonempty_linearIsometryEquiv_of_separable_infinite
      (hK₁_eq ▸ not_finiteDimensional_orthogonal_range_discretizationProj hμ hD hφ)
      (hK₂_eq ▸ not_finiteDimensional_orthogonal_range_discretizationProj hμ hD hφ')
    let W₀ : K₁ ≃ₗᵢ[ℂ] K₂ := U.equivRange.symm.trans U'.equivRange
    let W : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ := orthogonalDirectSumLIE W₀ W₁
    let W_clm := W.toContinuousLinearEquiv.toContinuousLinearMap
    let W_symm := W.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hWU : W_clm.comp U.toContinuousLinearMap = U'.toContinuousLinearMap :=
      ContinuousLinearMap.ext fun ξ ↦ by
        have hmem : U ξ ∈ K₁ := ⟨ξ, rfl⟩
        change (W₀ (K₁.orthogonalProjectionOnto (U ξ)) : Lp ℂ 2 μ) +
            (W₁ (K₁ᗮ.orthogonalProjectionOnto (U ξ)) : Lp ℂ 2 μ) = U' ξ
        rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨U ξ, hmem⟩,
          Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hmem, map_zero,
          Submodule.coe_zero, add_zero]
        change (U'.equivRange (U.equivRange.symm (U.equivRange ξ)) : Lp ℂ 2 μ) = U' ξ
        rw [LinearIsometryEquiv.symm_apply_apply]; rfl
    have hW_adj : W_clm.adjoint = W_symm :=
      ((ContinuousLinearMap.eq_adjoint_iff W_symm W_clm).mpr fun x y ↦ by
        change ⟪W.symm x, y⟫_ℂ = ⟪x, W y⟫_ℂ
        conv_rhs => rw [← W.apply_symm_apply x]
        exact (W.inner_map_map (W.symm x) y).symm).symm
    have hUadj_Wsymm : U.toContinuousLinearMap.adjoint.comp W_symm =
        U'.toContinuousLinearMap.adjoint := by
      have h1 := congrArg ContinuousLinearMap.adjoint hWU
      rwa [ContinuousLinearMap.adjoint_comp, hW_adj] at h1
    refine ⟨W, hWU, fun T ↦ ?_, fun S ↦ ?_⟩
    · rw [LinearIsometryEquiv.conjStarAlgEquiv_apply, alphaRaw_def, alphaRaw_def]
      calc W_clm.comp ((U.toContinuousLinearMap.comp
              (T.comp U.toContinuousLinearMap.adjoint)).comp W_symm)
        _ = (W_clm.comp U.toContinuousLinearMap).comp
              (T.comp (U.toContinuousLinearMap.adjoint.comp W_symm)) := by ext; rfl
        _ = U'.toContinuousLinearMap.comp (T.comp U'.toContinuousLinearMap.adjoint) := by
            rw [hWU, hUadj_Wsymm]
    · rw [LinearIsometryEquiv.conjStarAlgEquiv_apply, betaRaw_def, betaRaw_def]
      have hWsymm_U' : W_symm.comp U'.toContinuousLinearMap = U.toContinuousLinearMap :=
        ContinuousLinearMap.ext fun ξ ↦ by
          have hWU_app : W (U ξ) = U' ξ := DFunLike.congr_fun hWU ξ
          change W.symm (U' ξ) = U ξ
          rw [← hWU_app]; exact W.symm_apply_apply (U ξ)
      have hU'adj_W : U'.toContinuousLinearMap.adjoint.comp W_clm =
          U.toContinuousLinearMap.adjoint := by
        rw [← hUadj_Wsymm]
        exact ContinuousLinearMap.ext fun f ↦
          congrArg U.toContinuousLinearMap.adjoint (W.symm_apply_apply f)
      calc U'.toContinuousLinearMap.adjoint.comp
            ((W_clm.comp (S.comp W_symm)).comp U'.toContinuousLinearMap)
        _ = (U'.toContinuousLinearMap.adjoint.comp W_clm).comp
              (S.comp (W_symm.comp U'.toContinuousLinearMap)) := by ext; rfl
        _ = U.toContinuousLinearMap.adjoint.comp (S.comp U.toContinuousLinearMap) := by
            rw [hU'adj_W, hWsymm_U']

end UnitaryEquivalence

end Papers.arxiv_2312_09363
