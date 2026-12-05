module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hamza El-Kebir, Richard Berlin, Joseph Bentsman, and Melkior Ornik, "Viability under Degraded
Control Authority", arXiv:2310.15132 (v1), https://arxiv.org/abs/2310.15132v1. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2310_15132.Defs
public import Papers.arxiv_2310_15132.GaugeApproximation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Identifiability and Reconstruction of N-Mode Affine Control Authority Degradation Maps

This module formalizes the identifiability, clustering, and closed-form reconstruction theory for
internally acting `N`-mode affine conditional control authority degradation maps (c-CDMs) from
`arXiv:2310.15132v1` under standard Lean axioms:

- **Zero-input drift recovery and finite-dimensional full-column-rank characterization**:
  `ControlAffineDynamics.nominalVel_zero`, `recoverDegradedInput_of_nominalZero`, and the full
  equivalence `isLeftInvertibleControlOp_iff_finrank`.
- **Column synthesis, Gram operator invertibility, and affine CDM reconstruction**:
  `colSynthesisOp`, `colSynthesisEquiv`, `gramOp`, `gramEquiv`, closed-form linear reconstruction
  `reconstructAffineLinearPart`, uniqueness and quadratic-program optimality
  `reconstructAffineLinearPart_unique_minimizer`, offset `reconstructAffineOffset`, affine map
  `reconstructAffineMap`, exact recovery `reconstructAffineMap_eq_true_affine`, and affine-to-linear
  difference independence `affineIndependent_cons_iff_linearIndependent_sub`.
- **Cluster-centered star-shaped approximations, `< δ`-chain clustering, and main soundness**:
  `isStarShapedWithMGF_vadd_neg`, `outerApproxSetAt`, `innerApproxSetAt`, `approxNModeCdm`,
  `IsDeltaChainConnected`, `cluster_mode_bijection`, `recoveredGraphCluster`, main
  identifiability theorem `reconstructNModeAffineCdm_sound`, and constant/deadzone/saturation mode
  recovery `reconstructConstantMode_sound`.
- **Counterexamples to literal formulas, shared origin, and Hausdorff clustering**:
  `thm1_literal_offset_formula_false`, `thm1_linearIndependent_not_affineInvertible`,
  `thm1_hausdorff_cluster_not_unique`, and `thm1_shared_origin_disjoint_vacuous`.

## Main declarations

- `Papers.arxiv_2310_15132.ControlAffineDynamics.nominalVel_zero`,
  `Papers.arxiv_2310_15132.recoverDegradedInput_of_nominalZero`,
  `Papers.arxiv_2310_15132.isLeftInvertibleControlOp_iff_finrank`
- `Papers.arxiv_2310_15132.colSynthesisOp`,
  `Papers.arxiv_2310_15132.colSynthesisEquiv`,
  `Papers.arxiv_2310_15132.gramOp`,
  `Papers.arxiv_2310_15132.gramEquiv`
- `Papers.arxiv_2310_15132.reconstructAffineLinearPart`,
  `Papers.arxiv_2310_15132.reconstructAffineLinearPart_unique_minimizer`,
  `Papers.arxiv_2310_15132.reconstructAffineOffset`,
  `Papers.arxiv_2310_15132.reconstructAffineMap`,
  `Papers.arxiv_2310_15132.reconstructAffineMap_eq_true_affine`,
  `Papers.arxiv_2310_15132.affineIndependent_cons_iff_linearIndependent_sub`
- `Papers.arxiv_2310_15132.isStarShapedWithMGF_vadd_neg`,
  `Papers.arxiv_2310_15132.outerApproxSetAt`,
  `Papers.arxiv_2310_15132.innerApproxSetAt`,
  `Papers.arxiv_2310_15132.outerApproxSetAt_superset`,
  `Papers.arxiv_2310_15132.innerApproxSetAt_subset`
- `Papers.arxiv_2310_15132.approxNModeCdm`,
  `Papers.arxiv_2310_15132.IsDeltaChainConnected`,
  `Papers.arxiv_2310_15132.cluster_mode_bijection`,
  `Papers.arxiv_2310_15132.recoveredGraphCluster`,
  `Papers.arxiv_2310_15132.reconstructNModeAffineCdm_sound`,
  `Papers.arxiv_2310_15132.reconstructConstantMode_sound`
- `Papers.arxiv_2310_15132.thm1_literal_offset_formula_false`,
  `Papers.arxiv_2310_15132.thm1_linearIndependent_not_affineInvertible`,
  `Papers.arxiv_2310_15132.thm1_hausdorff_cluster_not_unique`,
  `Papers.arxiv_2310_15132.thm1_shared_origin_disjoint_vacuous`

## Source correspondence

- Assumption 1(iii) (`assump:inf-dim affine control degradation`, `root.tex:577-584` in
  `arXiv:2310.15132v1`) and Remark 1 (`remark:fin-dim affine control degradation`,
  `root.tex:586-592`): `ControlAffineDynamics.nominalVel_zero`,
  `recoverDegradedInput_of_nominalZero`, `isLeftInvertibleControlOp_iff_finrank`
- Theorem 1 (`thm:N-mode fin-dim aff c-CDM`, `root.tex:685-722`), Equation (10)
  (`eq:guaranteed approx of N-mode c-CDM`, `root.tex:691-697`), Equation (11) (`eq:lin CDM`,
  `root.tex:703-705`), and Equation (12) (`eq:aff CDM`, `root.tex:707-709`):
  `colSynthesisOp`, `gramOp`, `gramEquiv`, `reconstructAffineLinearPart`,
  `reconstructAffineLinearPart_unique_minimizer`, `reconstructAffineOffset`,
  `reconstructAffineMap`, `outerApproxSetAt`, `innerApproxSetAt`, `approxNModeCdm`,
  `IsDeltaChainConnected`, `cluster_mode_bijection`, `reconstructNModeAffineCdm_sound`
- Remark 2 (`root.tex:724-726`): `reconstructConstantMode_sound`

## Formalization Notes

- Assumption 3 (`root.tex:617-623`) imposes a common star center `\varsigma = 0` on every
  region, which cannot hold jointly with pairwise disjointness for `N >= 2`
  (`thm1_shared_origin_disjoint_vacuous`); `reconstructNModeAffineCdm_sound` assigns per-cluster
  star centers `\varsigma k`.
- Theorem 1 (`root.tex:698-706`) subtracts the output anchor `v_i` instead of the input anchor
  `u[j]` in `\vec{u}` and `\Delta\vec{u}`; `thm1_literal_offset_formula_false` refutes the literal
  formula on `ℝ`.
- Theorem 1 (`root.tex:686-688, 717`) assumes linear independence of `m` inputs rather than affine
  independence of `m + 1` inputs; `thm1_linearIndependent_not_affineInvertible` exhibits linearly
  independent inputs in `EuclideanSpace ℝ (Fin 2)` whose difference Gram operator is singular.
- Theorem 1 (`root.tex:611, 688`) uses pairwise Hausdorff distance `\ge \delta` between mode graphs
  and clusters; `thm1_hausdorff_cluster_not_unique` shows Hausdorff-separated clusters can mix
  modes, repaired by pairwise point separation and `< \delta`-chain-connected clustering. See
  `README.md#formalization-notes`.
-/

public section

open Metric Set Function
open scoped RealInnerProductSpace Pointwise

namespace Papers.arxiv_2310_15132

/-! ### Zero-input drift recovery and finite-dimensional left-invertibility -/

section ControlRank

section

variable {X U : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- At zero control input `u = 0`, nominal state velocity equals the drift `sys.drift x`. -/
@[simp]
theorem ControlAffineDynamics.nominalVel_zero (sys : ControlAffineDynamics X U) (x : X) :
    sys.nominalVel x 0 = sys.drift x := by
  rw [ControlAffineDynamics.nominalVel_def, map_zero, add_zero]

/-- Exact recovery of degraded control input `P u` from degraded state velocity `x_dot` and known
zero-input nominal velocity `x_dot₀ = sys.nominalVel x 0`. -/
theorem recoverDegradedInput_of_nominalZero (sys : ControlAffineDynamics X U)
    (hg : IsLeftInvertibleControlOp sys.controlMap) {P : U → U} {x x_dot x_dot₀ : X} {u : U}
    (hvel₀ : x_dot₀ = sys.nominalVel x 0) (hvel : x_dot = sys.degradedVel 1 P x u) :
    leftInverseOp sys.controlMap hg x (x_dot - x_dot₀) = P u := by
  rw [hvel₀, ControlAffineDynamics.nominalVel_zero]
  exact recoverDegradedInput sys hg hvel

end

/-- When both state space `X` and input space `U` are finite-dimensional over `ℝ`, closed-range
injectivity `IsLeftInvertibleControlOp g` is equivalent to non-overactuation
`finrank ℝ U ≤ finrank ℝ X` together with full column rank `finrank ℝ (g x).range = finrank ℝ U`
for every `x : X`. -/
theorem isLeftInvertibleControlOp_iff_finrank {X U : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    (g : X → (U →L[ℝ] X)) :
    IsLeftInvertibleControlOp g ↔
      ∀ x : X, Module.finrank ℝ U ≤ Module.finrank ℝ X ∧
        Module.finrank ℝ (g x).range = Module.finrank ℝ U := by
  refine ⟨fun hg ↦ (finDim_closedRange_and_rank_of_injective g hg.injective).2, fun hrank ↦ ?_⟩
  refine (finDim_closedRange_and_rank_of_injective g fun x ↦ ?_).1
  have hrn := LinearMap.finrank_range_add_finrank_ker (g x : U →ₗ[ℝ] X)
  have hrange : Module.finrank ℝ (LinearMap.range (g x : U →ₗ[ℝ] X)) = Module.finrank ℝ U :=
    (hrank x).2
  have hker0 : Module.finrank ℝ (LinearMap.ker (g x : U →ₗ[ℝ] X)) = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)

end ControlRank

/-! ### Column synthesis operator, Gram operator, and affine CDM reconstruction -/

section AffineReconstruction

/-- Affine independence of `Fin.cons u₀ u : Fin (m + 1) → V` over `ℝ` is equivalent to linear
independence of the anchor-shifted differences `fun j : Fin m ↦ u j - u₀`. -/
theorem affineIndependent_cons_iff_linearIndependent_sub {V : Type*}
    [AddCommGroup V] [Module ℝ V] {m : ℕ} (u₀ : V) (u : Fin m → V) :
    AffineIndependent ℝ (Fin.cons u₀ u : Fin (m + 1) → V) ↔
      LinearIndependent ℝ (fun j : Fin m ↦ u j - u₀) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (Fin.cons u₀ u) (0 : Fin (m + 1))]
  let e : Fin m ≃ {i : Fin (m + 1) // i ≠ 0} :=
    { toFun := fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩
      invFun := fun i ↦ i.1.pred i.2
      left_inv := fun j ↦ Fin.pred_succ j
      right_inv := fun i ↦ Subtype.ext (Fin.succ_pred i.1 i.2) }
  rw [← linearIndependent_equiv e]
  rfl

section ColSynthesis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Continuous linear synthesis operator sending coordinate vector `c : EuclideanSpace ℝ (Fin m)`
to `∑ j : Fin m, c j • d j`. -/
noncomputable def colSynthesisOp {m : ℕ} (d : Fin m → V) : EuclideanSpace ℝ (Fin m) →L[ℝ] V :=
  ∑ j : Fin m, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (d j)

/-- Pointwise expansion of `colSynthesisOp`. -/
theorem colSynthesisOp_def {m : ℕ} (d : Fin m → V) (c : EuclideanSpace ℝ (Fin m)) :
    colSynthesisOp d c = ∑ j : Fin m, c j • d j := by
  simp [colSynthesisOp]

/-- `colSynthesisOp d` maps the `j`-th standard basis vector to `d j`. -/
@[simp]
theorem colSynthesisOp_single {m : ℕ} (d : Fin m → V) (j : Fin m) :
    colSynthesisOp d (EuclideanSpace.single j 1) = d j := by
  rw [colSynthesisOp_def, Finset.sum_eq_single j]
  · simp [EuclideanSpace.single]
  · intro i _ hij
    simp [EuclideanSpace.single, hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

end ColSynthesis

private noncomputable def adjointEquivOfCLE {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    (e : E₁ ≃L[ℝ] E₂) : E₂ ≃L[ℝ] E₁ :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.adjoint (e : E₁ →L[ℝ] E₂))
    (ContinuousLinearMap.adjoint (e.symm : E₂ →L[ℝ] E₁))
    (fun y ↦ by
      have hid : (e : E₁ →L[ℝ] E₂) ∘L (e.symm : E₂ →L[ℝ] E₁) = ContinuousLinearMap.id ℝ E₂ := by
        ext z
        simp
      have hcomp :
          ContinuousLinearMap.adjoint (e.symm : E₂ →L[ℝ] E₁) ∘L
            ContinuousLinearMap.adjoint (e : E₁ →L[ℝ] E₂) = ContinuousLinearMap.id ℝ E₂ := by
        rw [← ContinuousLinearMap.adjoint_comp, hid, ContinuousLinearMap.adjoint_id]
      exact DFunLike.congr_fun hcomp y)
    (fun x ↦ by
      have hid : (e.symm : E₂ →L[ℝ] E₁) ∘L (e : E₁ →L[ℝ] E₂) = ContinuousLinearMap.id ℝ E₁ := by
        ext z
        simp
      have hcomp :
          ContinuousLinearMap.adjoint (e : E₁ →L[ℝ] E₂) ∘L
            ContinuousLinearMap.adjoint (e.symm : E₂ →L[ℝ] E₁) = ContinuousLinearMap.id ℝ E₁ := by
        rw [← ContinuousLinearMap.adjoint_comp, hid, ContinuousLinearMap.adjoint_id]
      exact DFunLike.congr_fun hcomp x)

section Gram

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Frame/Gram operator `colSynthesisOp d ∘L (colSynthesisOp d)† : U →L[ℝ] U` representing
`u uᵀ`. -/
noncomputable def gramOp {m : ℕ} (d : Fin m → U) : U →L[ℝ] U :=
  colSynthesisOp d ∘L ContinuousLinearMap.adjoint (colSynthesisOp d)

/-- Definitional unfolding of `gramOp`. -/
theorem gramOp_def {m : ℕ} (d : Fin m → U) :
    gramOp d = colSynthesisOp d ∘L ContinuousLinearMap.adjoint (colSynthesisOp d) := by
  rfl

end Gram

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

/-- When `d : Fin m → U` is linearly independent and `finrank ℝ U = m`, `colSynthesisOp d`
upgrades to a continuous linear equivalence `EuclideanSpace ℝ (Fin m) ≃L[ℝ] U`. -/
noncomputable def colSynthesisEquiv {m : ℕ} {d : Fin m → U} (hlin : LinearIndependent ℝ d)
    (hdim : Module.finrank ℝ U = m) : EuclideanSpace ℝ (Fin m) ≃L[ℝ] U := by
  have hinj : Function.Injective (colSynthesisOp d : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] U) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, colSynthesisOp_def] at hc
    ext j
    exact Fintype.linearIndependent_iff.mp hlin c hc j
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = Module.finrank ℝ U := by
    rw [finrank_euclideanSpace_fin, hdim]
  have hsurj : Function.Surjective (colSynthesisOp d : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] U) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  exact (LinearEquiv.ofBijective (colSynthesisOp d : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] U)
    ⟨hinj, hsurj⟩).toContinuousLinearEquiv

/-- Underlying continuous linear map of `colSynthesisEquiv` is `colSynthesisOp d`. -/
@[simp]
theorem colSynthesisEquiv_toContinuousLinearMap {m : ℕ} {d : Fin m → U}
    (hlin : LinearIndependent ℝ d) (hdim : Module.finrank ℝ U = m) :
    (colSynthesisEquiv hlin hdim : EuclideanSpace ℝ (Fin m) →L[ℝ] U) = colSynthesisOp d := by
  ext c
  rfl

/-- Evaluation of `colSynthesisEquiv` agrees with `colSynthesisOp d`. -/
@[simp]
theorem colSynthesisEquiv_apply {m : ℕ} {d : Fin m → U}
    (hlin : LinearIndependent ℝ d) (hdim : Module.finrank ℝ U = m)
    (c : EuclideanSpace ℝ (Fin m)) :
    colSynthesisEquiv hlin hdim c = colSynthesisOp d c := by
  rfl

/-- Inverse of `colSynthesisEquiv` sends column `d j` to `EuclideanSpace.single j 1`. -/
@[simp]
theorem colSynthesisEquiv_symm_apply_col {m : ℕ} {d : Fin m → U}
    (hlin : LinearIndependent ℝ d) (hdim : Module.finrank ℝ U = m) (j : Fin m) :
    (colSynthesisEquiv hlin hdim).symm (d j) = EuclideanSpace.single j 1 := by
  apply (colSynthesisEquiv hlin hdim).injective
  simp

/-- Invertible Gram continuous linear equivalence `U ≃L[ℝ] U` when `d` is a basis of `U`. -/
noncomputable def gramEquiv {m : ℕ} {d : Fin m → U} (hlin : LinearIndependent ℝ d)
    (hdim : Module.finrank ℝ U = m) : U ≃L[ℝ] U :=
  (adjointEquivOfCLE (colSynthesisEquiv hlin hdim)).trans (colSynthesisEquiv hlin hdim)

/-- Underlying continuous linear map of `gramEquiv` is `gramOp d`. -/
@[simp]
theorem gramEquiv_toContinuousLinearMap {m : ℕ} {d : Fin m → U}
    (hlin : LinearIndependent ℝ d) (hdim : Module.finrank ℝ U = m) :
    (gramEquiv hlin hdim : U →L[ℝ] U) = gramOp d := by
  ext x
  rfl

/-- Pointwise evaluation of `gramEquiv` agrees with `gramOp d`. -/
@[simp]
theorem gramEquiv_apply {m : ℕ} {d : Fin m → U}
    (hlin : LinearIndependent ℝ d) (hdim : Module.finrank ℝ U = m) (x : U) :
    gramEquiv hlin hdim x = gramOp d x := by
  rfl

/-- Closed-form reconstruction `Y D† (D D†)⁻¹ : U →L[ℝ] U` of the linear part of an affine CDM
from input difference columns `d` and output difference columns `y`. -/
noncomputable def reconstructAffineLinearPart {m : ℕ} (d y : Fin m → U)
    (hlin : LinearIndependent ℝ d) (hdim : Module.finrank ℝ U = m) : U →L[ℝ] U :=
  colSynthesisOp y ∘L ContinuousLinearMap.adjoint (colSynthesisOp d) ∘L
    (gramEquiv hlin hdim).symm.toContinuousLinearMap

/-- Definitional unfolding of `reconstructAffineLinearPart`. -/
theorem reconstructAffineLinearPart_def {m : ℕ} (d y : Fin m → U)
    (hlin : LinearIndependent ℝ d) (hdim : Module.finrank ℝ U = m) :
    reconstructAffineLinearPart d y hlin hdim =
      colSynthesisOp y ∘L ContinuousLinearMap.adjoint (colSynthesisOp d) ∘L
        (gramEquiv hlin hdim).symm.toContinuousLinearMap := by
  rfl

/-- Operator simplification `Y D† (D D†)⁻¹ = Y D⁻¹`. -/
theorem reconstructAffineLinearPart_eq_comp_symm {m : ℕ} (d y : Fin m → U)
    (hlin : LinearIndependent ℝ d) (hdim : Module.finrank ℝ U = m) :
    reconstructAffineLinearPart d y hlin hdim =
      colSynthesisOp y ∘L (colSynthesisEquiv hlin hdim).symm.toContinuousLinearMap := by
  let E := colSynthesisEquiv hlin hdim
  let E_adj := adjointEquivOfCLE E
  have hsymm :
      (gramEquiv hlin hdim).symm.toContinuousLinearMap =
        E_adj.symm.toContinuousLinearMap ∘L E.symm.toContinuousLinearMap := by
    ext x
    rfl
  have hadj : ContinuousLinearMap.adjoint (colSynthesisOp d) = E_adj.toContinuousLinearMap := by
    ext x
    rfl
  rw [reconstructAffineLinearPart_def, hsymm, hadj]
  ext x
  simp [E, E_adj]

/-- Reconstructed linear operator maps each input difference column `d j` to `y j`. -/
@[simp]
theorem reconstructAffineLinearPart_apply_col {m : ℕ} (d y : Fin m → U)
    (hlin : LinearIndependent ℝ d) (hdim : Module.finrank ℝ U = m) (j : Fin m) :
    reconstructAffineLinearPart d y hlin hdim (d j) = y j := by
  rw [reconstructAffineLinearPart_eq_comp_symm, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, colSynthesisEquiv_symm_apply_col, colSynthesisOp_single]

/-- `reconstructAffineLinearPart d y hlin hdim` is the unique continuous linear operator mapping
`d j` to `y j` for every `j : Fin m`. -/
theorem reconstructAffineLinearPart_unique {m : ℕ} (d y : Fin m → U)
    (hlin : LinearIndependent ℝ d) (hdim : Module.finrank ℝ U = m) (P : U →L[ℝ] U) :
    (∀ j : Fin m, P (d j) = y j) ↔ P = reconstructAffineLinearPart d y hlin hdim := by
  refine ⟨fun hP ↦ ?_, fun hEq j ↦ hEq ▸ reconstructAffineLinearPart_apply_col d y hlin hdim j⟩
  ext z
  set c := (colSynthesisEquiv hlin hdim).symm z
  have hz : z = colSynthesisOp d c := by
    rw [← colSynthesisEquiv_apply hlin hdim c]
    exact ((colSynthesisEquiv hlin hdim).apply_symm_apply z).symm
  rw [hz, colSynthesisOp_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, hP j, reconstructAffineLinearPart_apply_col]

/-- Least-squares optimality: `reconstructAffineLinearPart d y hlin hdim` is the unique zero-error
minimizer of the quadratic objective `P ↦ ∑ j : Fin m, ‖P (d j) - y j‖ ^ 2`. -/
theorem reconstructAffineLinearPart_unique_minimizer {m : ℕ} (d y : Fin m → U)
    (hlin : LinearIndependent ℝ d) (hdim : Module.finrank ℝ U = m) (P : U →L[ℝ] U) :
    (∑ j : Fin m, ‖P (d j) - y j‖ ^ 2 = 0 ↔ P = reconstructAffineLinearPart d y hlin hdim) ∧
      ∀ P' : U →L[ℝ] U,
        ∑ j : Fin m, ‖reconstructAffineLinearPart d y hlin hdim (d j) - y j‖ ^ 2 ≤
          ∑ j : Fin m, ‖P' (d j) - y j‖ ^ 2 := by
  refine ⟨?_, fun P' ↦ ?_⟩
  · rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
      ← reconstructAffineLinearPart_unique d y hlin hdim P]
    refine ⟨fun h j ↦
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h j (Finset.mem_univ j)))),
      fun h j _ ↦ by simp [h j]⟩
  · simp only [reconstructAffineLinearPart_apply_col, sub_self, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end AffineReconstruction

section AffineOffset

/-- Reconstructed affine translation offset `v₀ - P_lin u₀` from anchor pair `(u₀, v₀)`. -/
def reconstructAffineOffset {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u₀ v₀ : V) (P_lin : V →L[ℝ] V) : V :=
  v₀ - P_lin u₀

/-- Unapplied definitional equality for `reconstructAffineOffset`. -/
theorem reconstructAffineOffset_def (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    reconstructAffineOffset (V := V) = fun u₀ v₀ P_lin ↦ v₀ - P_lin u₀ := by
  rfl

/-- Pointwise evaluation of `reconstructAffineOffset`. -/
@[simp]
theorem reconstructAffineOffset_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u₀ v₀ : V) (P_lin : V →L[ℝ] V) :
    reconstructAffineOffset u₀ v₀ P_lin = v₀ - P_lin u₀ := by
  rfl

end AffineOffset

section AffineMap

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

/-- Closed-form reconstructed affine CDM `z ↦ p_rec + P_rec z` from anchor `(u₀, v₀)` and `m`
sample pairs `(u j, w j)` with linearly independent input differences `u j - u₀`. -/
noncomputable def reconstructAffineMap {m : ℕ} (u₀ v₀ : U) (u w : Fin m → U)
    (hlin : LinearIndependent ℝ (fun j ↦ u j - u₀)) (hdim : Module.finrank ℝ U = m)
    (z : U) : U :=
  let P_lin := reconstructAffineLinearPart (fun j ↦ u j - u₀) (fun j ↦ w j - v₀) hlin hdim
  reconstructAffineOffset u₀ v₀ P_lin + P_lin z

/-- Definitional unfolding of `reconstructAffineMap`. -/
theorem reconstructAffineMap_def {m : ℕ} (u₀ v₀ : U) (u w : Fin m → U)
    (hlin : LinearIndependent ℝ (fun j ↦ u j - u₀)) (hdim : Module.finrank ℝ U = m)
    (z : U) :
    reconstructAffineMap u₀ v₀ u w hlin hdim z =
      let P_lin := reconstructAffineLinearPart (fun j ↦ u j - u₀) (fun j ↦ w j - v₀) hlin hdim
      reconstructAffineOffset u₀ v₀ P_lin + P_lin z := by
  rfl

/-- `reconstructAffineMap` interpolates `(u₀, v₀)` at the anchor input `u₀`. -/
@[simp]
theorem reconstructAffineMap_anchor {m : ℕ} (u₀ v₀ : U) (u w : Fin m → U)
    (hlin : LinearIndependent ℝ (fun j ↦ u j - u₀)) (hdim : Module.finrank ℝ U = m) :
    reconstructAffineMap u₀ v₀ u w hlin hdim u₀ = v₀ := by
  rw [reconstructAffineMap_def]
  dsimp only
  rw [reconstructAffineOffset_apply, sub_add_cancel]

/-- `reconstructAffineMap` interpolates `(u j, w j)` at every sample input `u j`. -/
@[simp]
theorem reconstructAffineMap_sample {m : ℕ} (u₀ v₀ : U) (u w : Fin m → U)
    (hlin : LinearIndependent ℝ (fun j ↦ u j - u₀)) (hdim : Module.finrank ℝ U = m) (j : Fin m) :
    reconstructAffineMap u₀ v₀ u w hlin hdim (u j) = w j := by
  rw [reconstructAffineMap_def]
  dsimp only
  set P_lin := reconstructAffineLinearPart (fun i ↦ u i - u₀) (fun i ↦ w i - v₀) hlin hdim
  have hj : P_lin (u j - u₀) = w j - v₀ :=
    reconstructAffineLinearPart_apply_col (fun i ↦ u i - u₀) (fun i ↦ w i - v₀) hlin hdim j
  have split_u : P_lin (u j) = P_lin u₀ + P_lin (u j - u₀) := by
    rw [← map_add, add_sub_cancel]
  rw [reconstructAffineOffset_apply, split_u, hj]
  abel

/-- Exact identification of an unknown affine map `z ↦ p + P_true z` from `m + 1` observations
`(u₀, v₀)` and `(u j, w j)`. -/
theorem reconstructAffineMap_eq_true_affine {m : ℕ} {u₀ v₀ p : U} {u w : Fin m → U}
    (P_true : U →L[ℝ] U)
    (hlin : LinearIndependent ℝ (fun j ↦ u j - u₀)) (hdim : Module.finrank ℝ U = m)
    (hv₀ : v₀ = p + P_true u₀) (hw : ∀ j : Fin m, w j = p + P_true (u j)) :
    let P_rec := reconstructAffineLinearPart (fun j ↦ u j - u₀) (fun j ↦ w j - v₀) hlin hdim
    P_rec = P_true ∧
      reconstructAffineOffset u₀ v₀ P_rec = p ∧
      ∀ z : U, reconstructAffineMap u₀ v₀ u w hlin hdim z = p + P_true z := by
  intro P_rec
  have hP_eq : P_true = P_rec := by
    refine (reconstructAffineLinearPart_unique _ _ hlin hdim P_true).mp fun j ↦ ?_
    rw [map_sub, hw j, hv₀]
    abel
  have hP : P_rec = P_true := hP_eq.symm
  have hp : reconstructAffineOffset u₀ v₀ P_rec = p := by
    rw [reconstructAffineOffset_apply, hP, hv₀, add_sub_cancel_right]
  refine ⟨hP, hp, fun z ↦ ?_⟩
  rw [reconstructAffineMap_def]
  change reconstructAffineOffset u₀ v₀ P_rec + P_rec z = p + P_true z
  rw [hp, hP]

end AffineMap

/-! ### Conditional approximation, `< δ`-chain clustering, and `N`-mode identifiability -/

section NModeIdentifiability

/-- Guaranteed three-branch approximation of an `N`-mode conditional CDM: returns `some u` outside
`⋃ k, U_outer k`, `some (∑ k, if u ∈ U_inner k then Q k u else 0)` inside `⋃ k, U_inner k`, and
`none` (inconclusive) on `(⋃ k, U_outer k) \ (⋃ k, U_inner k)`. -/
noncomputable def approxNModeCdm {V : Type*} [AddCommMonoid V] (N : ℕ)
    (U_inner U_outer : Fin N → Set V) (Q : Fin N → (V → V)) (u : V) : Option V := by
  classical
  exact
    if u ∉ ⋃ k : Fin N, U_outer k then some u
    else if u ∈ ⋃ k : Fin N, U_inner k then
      some (∑ k : Fin N, if u ∈ U_inner k then Q k u else 0)
    else none

/-- Definitional unfolding of `approxNModeCdm`. -/
theorem approxNModeCdm_def {V : Type*} [AddCommMonoid V] (N : ℕ)
    (U_inner U_outer : Fin N → Set V) (Q : Fin N → (V → V)) (u : V) :
    approxNModeCdm N U_inner U_outer Q u = by
      classical
      exact
        if u ∉ ⋃ k : Fin N, U_outer k then some u
        else if u ∈ ⋃ k : Fin N, U_inner k then
          some (∑ k : Fin N, if u ∈ U_inner k then Q k u else 0)
        else none := by
  rfl

/-- Outside the outer approximation union `⋃ k, U_outer k`, `approxNModeCdm` returns `some u`. -/
theorem approxNModeCdm_of_notMem_outer {V : Type*} [AddCommMonoid V] {N : ℕ}
    {U_inner U_outer : Fin N → Set V} (Q : Fin N → (V → V)) {u : V}
    (hu : u ∉ ⋃ k : Fin N, U_outer k) :
    approxNModeCdm N U_inner U_outer Q u = some u := by
  classical
  simp [approxNModeCdm_def, hu]

/-- Inside `U_inner k` (when `U_inner k ⊆ U_outer k` and `U_inner` is pairwise disjoint),
`approxNModeCdm` evaluates to `some (Q k u)`. -/
theorem approxNModeCdm_of_mem_inner {V : Type*} [AddCommMonoid V] {N : ℕ}
    {U_inner U_outer : Fin N → Set V} (Q : Fin N → (V → V)) {k : Fin N} {u : V}
    (hsub : U_inner k ⊆ U_outer k) (hdisj : Pairwise (Disjoint on U_inner))
    (hu : u ∈ U_inner k) :
    approxNModeCdm N U_inner U_outer Q u = some (Q k u) := by
  classical
  have hout : u ∈ ⋃ i : Fin N, U_outer i := mem_iUnion.mpr ⟨k, hsub hu⟩
  have hin : u ∈ ⋃ i : Fin N, U_inner i := mem_iUnion.mpr ⟨k, hu⟩
  rw [approxNModeCdm_def, ite_eq_right (not_not.mpr hout), ite_eq_left hin]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp [hu]
  · intro i _ hik
    have hnot : u ∉ U_inner i := (hdisj hik.symm).notMem_of_mem_left hu
    simp [hnot]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- `approxNModeCdm` returns `none` if and only if `u` lies in the uncertain annulus
`(⋃ k, U_outer k) \ (⋃ k, U_inner k)`. -/
@[simp]
theorem approxNModeCdm_eq_none_iff {V : Type*} [AddCommMonoid V] {N : ℕ}
    {U_inner U_outer : Fin N → Set V} {Q : Fin N → (V → V)} {u : V} :
    approxNModeCdm N U_inner U_outer Q u = none ↔
      u ∈ ⋃ k : Fin N, U_outer k ∧ u ∉ ⋃ k : Fin N, U_inner k := by
  classical
  rw [approxNModeCdm_def]
  by_cases h_out : u ∈ ⋃ k : Fin N, U_outer k
  · by_cases h_in : u ∈ ⋃ k : Fin N, U_inner k
    · simp [h_out, h_in]
    · simp [h_out, h_in]
  · simp [h_out]

/-- A subset `C` of a pseudometric space is `< δ`-chain-connected when it is nonempty and any two
points in `C` are joined by a finite chain in `C` with step distances strictly below `δ`. -/
def IsDeltaChainConnected {M : Type*} [PseudoMetricSpace M] (δ : ℝ) (C : Set M) : Prop :=
  C.Nonempty ∧ ∀ a ∈ C, ∀ b ∈ C,
    Relation.ReflTransGen (fun x y ↦ x ∈ C ∧ y ∈ C ∧ dist x y < δ) a b

/-- Definitional unfolding of `IsDeltaChainConnected`. -/
theorem isDeltaChainConnected_def {M : Type*} [PseudoMetricSpace M] (δ : ℝ) (C : Set M) :
    IsDeltaChainConnected δ C ↔
      C.Nonempty ∧ ∀ a ∈ C, ∀ b ∈ C,
        Relation.ReflTransGen (fun x y ↦ x ∈ C ∧ y ∈ C ∧ dist x y < δ) a b := by
  rfl

/-- Any nonempty set of diameter strictly below `δ` is `< δ`-chain-connected in one step. -/
theorem isDeltaChainConnected_of_forall_dist_lt {M : Type*} [PseudoMetricSpace M] {δ : ℝ}
    {C : Set M} (hC : C.Nonempty) (hdist : ∀ a ∈ C, ∀ b ∈ C, dist a b < δ) :
    IsDeltaChainConnected δ C :=
  ⟨hC, fun a ha b hb ↦ Relation.ReflTransGen.single ⟨ha, hb, hdist a ha b hb⟩⟩

/-- Unique cluster-to-mode assignment: if `N` sets `G i` are pairwise point-separated by `δ > 0`,
each cluster `C k ⊆ ⋃ i, G i` is `< δ`-chain-connected, and every `G i` is visited by at least one
cluster point, then there exists a unique permutation `σ : Equiv.Perm (Fin N)` with
`∀ k, C k ⊆ G (σ k)`. -/
theorem cluster_mode_bijection {M : Type*} [PseudoMetricSpace M] {N : ℕ} {δ : ℝ}
    {G C : Fin N → Set M} (hδ : 0 < δ)
    (hsep : ∀ i j : Fin N, i ≠ j → ∀ a ∈ G i, ∀ b ∈ G j, δ ≤ dist a b)
    (hsub : ∀ k : Fin N, C k ⊆ ⋃ i : Fin N, G i)
    (hchain : ∀ k : Fin N, IsDeltaChainConnected δ (C k))
    (hvisit : ∀ i : Fin N, ∃ k : Fin N, ∃ z ∈ C k, z ∈ G i) :
    ∃! σ : Equiv.Perm (Fin N), ∀ k : Fin N, C k ⊆ G (σ k) := by
  classical
  have hG_disj : ∀ {i j : Fin N} {z : M}, z ∈ G i → z ∈ G j → i = j := by
    intro i j z hzi hzj
    by_contra hij
    have hle := hsep i j hij z hzi z hzj
    rw [dist_self] at hle
    linarith
  have hex_mode : ∀ k : Fin N, ∃ i : Fin N, C k ⊆ G i := by
    intro k
    obtain ⟨hCne, hconn⟩ := isDeltaChainConnected_def δ (C k) |>.mp (hchain k)
    obtain ⟨a₀, ha₀⟩ := hCne
    obtain ⟨i, ha₀G⟩ := mem_iUnion.mp (hsub k ha₀)
    refine ⟨i, ?_⟩
    have hstep : ∀ b,
        Relation.ReflTransGen (fun x y ↦ x ∈ C k ∧ y ∈ C k ∧ dist x y < δ) a₀ b → b ∈ G i := by
      intro b hrel
      induction hrel with
      | refl => exact ha₀G
      | @tail x y _ hxy ih =>
        obtain ⟨_, hyC, hd⟩ := hxy
        obtain ⟨j, hyG⟩ := mem_iUnion.mp (hsub k hyC)
        have hij : i = j := by
          by_contra hne
          exact not_le_of_gt hd (hsep i j hne x ih y hyG)
        exact hij ▸ hyG
    exact fun b hb ↦ hstep b (hconn a₀ ha₀ b hb)
  let f : Fin N → Fin N := fun k ↦ (hex_mode k).choose
  have hf_sub : ∀ k : Fin N, C k ⊆ G (f k) := fun k ↦ (hex_mode k).choose_spec
  have hf_uniq : ∀ (k i : Fin N), C k ⊆ G i → i = f k := by
    intro k i hi
    obtain ⟨a₀, ha₀⟩ := (isDeltaChainConnected_def δ (C k) |>.mp (hchain k)).1
    exact hG_disj (hi ha₀) (hf_sub k ha₀)
  have hf_surj : Function.Surjective f := by
    intro i
    obtain ⟨k, z, hzC, hzG⟩ := hvisit i
    exact ⟨k, (hG_disj hzG (hf_sub k hzC)).symm⟩
  let σ : Equiv.Perm (Fin N) := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hf_surj)
  refine ⟨σ, fun k ↦ hf_sub k, fun σ' hσ' ↦ ?_⟩
  apply Equiv.ext
  intro k
  exact hf_uniq k (σ' k) (hσ' k)

/-- Graph `{(u, cdm.affineMap i u) | u ∈ cdm.region i} ⊆ U × U` of mode `i`. -/
def NModeAffineCdm.modeGraph {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {N : ℕ} (cdm : NModeAffineCdm U N) (i : Fin N) : Set (U × U) :=
  Set.image (fun u ↦ (u, cdm.affineMap i u)) (cdm.region i)

/-- Definitional unfolding of `NModeAffineCdm.modeGraph`. -/
theorem NModeAffineCdm.modeGraph_def {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {N : ℕ} (cdm : NModeAffineCdm U N) (i : Fin N) :
    cdm.modeGraph i = Set.image (fun u ↦ (u, cdm.affineMap i u)) (cdm.region i) := by
  rfl

/-- Membership characterization for `NModeAffineCdm.modeGraph`. -/
@[simp]
theorem NModeAffineCdm.mem_modeGraph_iff {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {N : ℕ} {cdm : NModeAffineCdm U N} {i : Fin N} {p : U × U} :
    p ∈ cdm.modeGraph i ↔ ∃ u ∈ cdm.region i, (u, cdm.affineMap i u) = p := by
  simp [NModeAffineCdm.modeGraph_def]

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Translating a compact star-shaped set `K` centered at `ς` with MGF `ϱ` by `-ς` yields a
compact star-shaped set `(-ς) +ᵥ K` centered at `0` with the same MGF `ϱ`. -/
theorem isStarShapedWithMGF_vadd_neg {K : Set E} {ς : E} {ϱ : E → ℝ}
    (hK : IsStarShapedWithMGF K ς ϱ) :
    IsStarShapedWithMGF ((-ς) +ᵥ K) 0 ϱ := by
  have hpre : (-ς) +ᵥ K = (fun y : E ↦ ς + y) ⁻¹' K := by
    ext y
    simp only [mem_vadd_set, vadd_eq_add, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ (eq_add_of_neg_add_eq hxy) ▸ hx,
      fun h ↦ ⟨ς + y, h, by abel⟩⟩
  refine ⟨hpre ▸ hK.1.preimage (continuous_const.add continuous_id), hK.isCompact.vadd (-ς),
    ⟨ς, hK.center_mem, neg_add_cancel ς⟩, fun l hl ↦ hK.nonneg hl, ?_⟩
  ext y
  rw [hpre, Set.mem_preimage, hK.2.2.2.2, mem_starSegmentUnion_iff, mem_starSegmentUnion_iff]
  refine exists_congr fun l ↦ and_congr_right fun _ ↦ ?_
  simp only [segment_eq_image, Set.mem_image]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  have hlhs : (1 - t) • ς + t • (ς + ϱ l • l) = ς + (t * ϱ l) • l := by
    simp only [smul_add, smul_smul]
    module
  have hrhs : (1 - t) • (0 : E) + t • (0 + ϱ l • l) = (t * ϱ l) • l := by
    simp [smul_smul]
  rw [hlhs, hrhs]
  exact ⟨fun h ↦ add_left_cancel h, fun h ↦ congrArg (ς + ·) h⟩

/-- Outer star-shaped approximation set centered at `ς` determined by exterior sample finset
`S_out` and Lipschitz constant `L`. -/
noncomputable def outerApproxSetAt (ς : E) (L : ℝ) (S_out : Finset E) : Set E :=
  (fun y ↦ ς + y) '' outerApproxSet L (S_out.map (Equiv.subRight ς).toEmbedding)

/-- Definitional unfolding of `outerApproxSetAt`. -/
theorem outerApproxSetAt_def (ς : E) (L : ℝ) (S_out : Finset E) :
    outerApproxSetAt ς L S_out =
      (fun y ↦ ς + y) '' outerApproxSet L (S_out.map (Equiv.subRight ς).toEmbedding) := by
  rfl

/-- Membership characterization for `outerApproxSetAt`. -/
@[simp]
theorem mem_outerApproxSetAt_iff {ς : E} {L : ℝ} {S_out : Finset E} {x : E} :
    x ∈ outerApproxSetAt ς L S_out ↔
      x - ς ∈ outerApproxSet L (S_out.map (Equiv.subRight ς).toEmbedding) := by
  rw [outerApproxSetAt_def]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy, fun h ↦ ⟨x - ς, h, add_sub_cancel ς x⟩⟩

/-- At star center `ς = 0`, `outerApproxSetAt` coincides with `outerApproxSet`. -/
@[simp]
theorem outerApproxSetAt_zero (L : ℝ) (S_out : Finset E) :
    outerApproxSetAt (0 : E) L S_out = outerApproxSet L S_out := by
  have hmap : S_out.map (Equiv.subRight (0 : E)).toEmbedding = S_out := by
    ext u
    simp
  rw [outerApproxSetAt_def, hmap]
  simp

/-- Inner star-shaped approximation set centered at `ς` determined by interior sample finset
`S_in` and Lipschitz constant `L`. -/
noncomputable def innerApproxSetAt (ς : E) (L : ℝ) (S_in : Finset E) : Set E :=
  (fun y ↦ ς + y) '' innerApproxSet L (S_in.map (Equiv.subRight ς).toEmbedding)

/-- Definitional unfolding of `innerApproxSetAt`. -/
theorem innerApproxSetAt_def (ς : E) (L : ℝ) (S_in : Finset E) :
    innerApproxSetAt ς L S_in =
      (fun y ↦ ς + y) '' innerApproxSet L (S_in.map (Equiv.subRight ς).toEmbedding) := by
  rfl

/-- Membership characterization for `innerApproxSetAt`. -/
@[simp]
theorem mem_innerApproxSetAt_iff {ς : E} {L : ℝ} {S_in : Finset E} {x : E} :
    x ∈ innerApproxSetAt ς L S_in ↔
      x - ς ∈ innerApproxSet L (S_in.map (Equiv.subRight ς).toEmbedding) := by
  rw [innerApproxSetAt_def]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy, fun h ↦ ⟨x - ς, h, add_sub_cancel ς x⟩⟩

/-- At star center `ς = 0`, `innerApproxSetAt` coincides with `innerApproxSet`. -/
@[simp]
theorem innerApproxSetAt_zero (L : ℝ) (S_in : Finset E) :
    innerApproxSetAt (0 : E) L S_in = innerApproxSet L S_in := by
  have hmap : S_in.map (Equiv.subRight (0 : E)).toEmbedding = S_in := by
    ext u
    simp
  rw [innerApproxSetAt_def, hmap]
  simp

/-- Whenever `S_out ⊆ Uᶜ` and `U` is compact star-shaped at `ς` with `L`-Lipschitz MGF `ϱ`,
`outerApproxSetAt ς L S_out` contains `U`. -/
theorem outerApproxSetAt_superset [Nontrivial E] {U : Set E} {ς : E} {ϱ : E → ℝ} {L : ℝ}
    (hU : IsStarShapedWithMGF U ς ϱ) (hLip : HasLipRadialMGF ϱ L)
    {S_out : Finset E} (hS : ∀ u ∈ S_out, u ∉ U) :
    U ⊆ outerApproxSetAt ς L S_out := by
  intro x hx
  rw [mem_outerApproxSetAt_iff]
  have hsub : (-ς) +ᵥ U ⊆ outerApproxSet L (S_out.map (Equiv.subRight ς).toEmbedding) := by
    refine outerApproxSet_superset (isStarShapedWithMGF_vadd_neg hU) hLip ?_
    intro w hw hw_mem
    rcases Finset.mem_map.mp hw with ⟨u, hu, rfl⟩
    rcases hw_mem with ⟨u', hu', hu_eq⟩
    change -ς + u' = u - ς at hu_eq
    have hu'_eq : u' = u := by
      have h := congrArg (ς + ·) hu_eq
      simpa [add_neg_cancel_left, add_sub_cancel] using h
    exact hS u hu (hu'_eq ▸ hu')
  exact hsub ⟨x, hx, by simp [neg_add_eq_sub]⟩

/-- Whenever `S_in ⊆ U \ {ς}` and `U` is compact star-shaped at `ς` with `L`-Lipschitz MGF `ϱ`,
`innerApproxSetAt ς L S_in` is contained in `U`. -/
theorem innerApproxSetAt_subset [Nontrivial E] {U : Set E} {ς : E} {ϱ : E → ℝ} {L : ℝ}
    (hU : IsStarShapedWithMGF U ς ϱ) (hLip : HasLipRadialMGF ϱ L)
    {S_in : Finset E} (hS : ∀ u ∈ S_in, u ∈ U ∧ u ≠ ς) :
    innerApproxSetAt ς L S_in ⊆ U := by
  intro x hx
  rw [mem_innerApproxSetAt_iff] at hx
  have hsub : innerApproxSet L (S_in.map (Equiv.subRight ς).toEmbedding) ⊆ (-ς) +ᵥ U := by
    refine innerApproxSet_subset (isStarShapedWithMGF_vadd_neg hU) hLip ?_
    intro w hw
    rcases Finset.mem_map.mp hw with ⟨u, hu, rfl⟩
    obtain ⟨huU, huς⟩ := hS u hu
    exact ⟨⟨u, huU, by simp [neg_add_eq_sub]⟩, sub_ne_zero.mpr huς⟩
  obtain ⟨y, hyU, hy_eq⟩ := hsub hx
  change -ς + y = x - ς at hy_eq
  have hyx : y = x := by
    have h := congrArg (ς + ·) hy_eq
    simpa [add_neg_cancel_left, add_sub_cancel] using h
  exact hyx ▸ hyU

end

/-- Input-output pairs `(u, g(x)† (v_dot - f(x))) ∈ U × U` recovered via the Moore–Penrose left
inverse from a set of state-input-velocity triples `(x, u, v_dot)`. -/
noncomputable def recoveredGraphCluster {X U : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (sys : ControlAffineDynamics X U) (hg : IsLeftInvertibleControlOp sys.controlMap)
    (obs : Set (X × U × X)) : Set (U × U) :=
  Set.image
    (fun o : X × U × X ↦ (o.2.1, leftInverseOp sys.controlMap hg o.1 (o.2.2 - sys.drift o.1)))
    obs

/-- Definitional unfolding of `recoveredGraphCluster`. -/
theorem recoveredGraphCluster_def {X U : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (sys : ControlAffineDynamics X U) (hg : IsLeftInvertibleControlOp sys.controlMap)
    (obs : Set (X × U × X)) :
    recoveredGraphCluster sys hg obs =
      Set.image
        (fun o : X × U × X ↦
          (o.2.1, leftInverseOp sys.controlMap hg o.1 (o.2.2 - sys.drift o.1)))
        obs := by
  rfl

/-- Membership characterization for `recoveredGraphCluster`. -/
@[simp]
theorem mem_recoveredGraphCluster_iff {X U : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    {sys : ControlAffineDynamics X U} {hg : IsLeftInvertibleControlOp sys.controlMap}
    {obs : Set (X × U × X)} {p : U × U} :
    p ∈ recoveredGraphCluster sys hg obs ↔
      ∃ o ∈ obs,
        (o.2.1, leftInverseOp sys.controlMap hg o.1 (o.2.2 - sys.drift o.1)) = p := by
  simp [recoveredGraphCluster_def]

/-- Soundness of `N`-mode affine c-CDM reconstruction: on a (possibly infinite-dimensional) state
Hilbert space `X` and `m`-dimensional input Hilbert space `U`, given Moore–Penrose left
invertibility of `sys.controlMap`, pairwise `cdm.sep`-point-separated mode graphs, star-shaped
active regions centered at per-cluster centers `ς k` with `L`-Lipschitz MGFs,
`< cdm.sep`-chain-connected degraded observation clusters visiting every mode with `m + 1` affinely
independent inputs per cluster, interior sample finsets `S_in k` with `u ≠ ς k`, and exterior
sample finset `S_out`, there exists a permutation `σ : Equiv.Perm (Fin N)` such that:
1. every cluster's reconstructed linear part, offset, and affine map equal `cdm.linearPart (σ k)`,
   `cdm.offset (σ k)`, and `cdm.affineMap (σ k)`;
2. `innerApproxSetAt (ς k) L (S_in k) ⊆ cdm.region (σ k) ⊆ outerApproxSetAt (ς k) L S_out` for
   every `k`; and
3. whenever `approxNModeCdm` returns `some y`, `y = cdm.eval u`. -/
theorem reconstructNModeAffineCdm_sound
    {X U : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] [Nontrivial U]
    {N m : ℕ}
    (sys : ControlAffineDynamics X U)
    (hg : IsLeftInvertibleControlOp sys.controlMap)
    (hdim : Module.finrank ℝ U = m)
    (cdm : NModeAffineCdm U N)
    (ς : Fin N → U)
    {ϱ : Fin N → (U → ℝ)} {L : ℝ}
    {obs : Fin N → Set (X × U × X)}
    (hsep_pt : ∀ i j : Fin N, i ≠ j →
      ∀ a ∈ cdm.modeGraph i, ∀ b ∈ cdm.modeGraph j, cdm.sep ≤ dist a b)
    (hstar : ∀ k i : Fin N, (∃ o ∈ obs k, o.2.1 ∈ cdm.region i) →
      IsStarShapedWithMGF (cdm.region i) (ς k) (ϱ i))
    (hLip : ∀ i : Fin N, HasLipRadialMGF (ϱ i) L)
    (hobs_vel : ∀ k : Fin N, ∀ o ∈ obs k, o.2.2 = sys.degradedVel 1 cdm.eval o.1 o.2.1)
    (hobs_active : ∀ k : Fin N, ∀ o ∈ obs k, ∃ i : Fin N, o.2.1 ∈ cdm.region i)
    (hchain : ∀ k : Fin N, IsDeltaChainConnected cdm.sep (recoveredGraphCluster sys hg (obs k)))
    (hvisit : ∀ i : Fin N, ∃ k : Fin N, ∃ o ∈ obs k, o.2.1 ∈ cdm.region i)
    {x₀ : Fin N → X} {u₀ : Fin N → U} {v_dot₀ : Fin N → X}
    {x_s : Fin N → Fin m → X} {u_s : Fin N → Fin m → U} {v_dot_s : Fin N → Fin m → X}
    (ho₀ : ∀ k : Fin N, (x₀ k, u₀ k, v_dot₀ k) ∈ obs k)
    (hos : ∀ k : Fin N, ∀ j : Fin m, (x_s k j, u_s k j, v_dot_s k j) ∈ obs k)
    (haff : ∀ k : Fin N, AffineIndependent ℝ (Fin.cons (u₀ k) (u_s k)))
    {S_in : Fin N → Finset U} {S_out : Finset U}
    (hS_in : ∀ k : Fin N, ∀ u ∈ S_in k,
      u ≠ ς k ∧ ∃ y, (u, y) ∈ recoveredGraphCluster sys hg (obs k))
    (hS_out : ∀ u ∈ S_out, ∀ i : Fin N, u ∉ cdm.region i) :
    let hlin : ∀ k : Fin N, LinearIndependent ℝ (fun j ↦ u_s k j - u₀ k) :=
      fun k ↦ (affineIndependent_cons_iff_linearIndependent_sub (u₀ k) (u_s k)).mp (haff k)
    let v₀ : Fin N → U :=
      fun k ↦ leftInverseOp sys.controlMap hg (x₀ k) (v_dot₀ k - sys.drift (x₀ k))
    let w_s : Fin N → Fin m → U :=
      fun k j ↦ leftInverseOp sys.controlMap hg (x_s k j) (v_dot_s k j - sys.drift (x_s k j))
    let P_rec : Fin N → (U →L[ℝ] U) :=
      fun k ↦ reconstructAffineLinearPart (fun j ↦ u_s k j - u₀ k) (fun j ↦ w_s k j - v₀ k)
        (hlin k) hdim
    let p_rec : Fin N → U := fun k ↦ reconstructAffineOffset (u₀ k) (v₀ k) (P_rec k)
    let Q_tilde : Fin N → (U → U) :=
      fun k ↦ reconstructAffineMap (u₀ k) (v₀ k) (u_s k) (w_s k) (hlin k) hdim
    ∃ σ : Equiv.Perm (Fin N),
      (∀ k : Fin N, P_rec k = cdm.linearPart (σ k) ∧ p_rec k = cdm.offset (σ k) ∧
        Q_tilde k = cdm.affineMap (σ k)) ∧
      (∀ k : Fin N,
        innerApproxSetAt (ς k) L (S_in k) ⊆ cdm.region (σ k) ∧
          cdm.region (σ k) ⊆ outerApproxSetAt (ς k) L S_out) ∧
      (∀ u y : U,
        approxNModeCdm N (fun k ↦ innerApproxSetAt (ς k) L (S_in k))
          (fun k ↦ outerApproxSetAt (ς k) L S_out) Q_tilde u = some y → y = cdm.eval u) := by
  intro hlin v₀ w_s P_rec p_rec Q_tilde
  set C : Fin N → Set (U × U) := fun k ↦ recoveredGraphCluster sys hg (obs k)
  have hC_sub : ∀ k : Fin N, C k ⊆ ⋃ i : Fin N, cdm.modeGraph i := by
    intro k p hp
    obtain ⟨o, ho, rfl⟩ := mem_recoveredGraphCluster_iff.mp hp
    obtain ⟨i, hi⟩ := hobs_active k o ho
    have hrec := recoverDegradedInput sys hg (hobs_vel k o ho)
    rw [cdm.eval_of_mem hi] at hrec
    exact mem_iUnion.mpr ⟨i, cdm.mem_modeGraph_iff.mpr ⟨o.2.1, hi, Prod.ext rfl hrec.symm⟩⟩
  have hC_visit : ∀ i : Fin N, ∃ k : Fin N, ∃ z ∈ C k, z ∈ cdm.modeGraph i := by
    intro i
    obtain ⟨k, o, ho, hi⟩ := hvisit i
    have hrec := recoverDegradedInput sys hg (hobs_vel k o ho)
    rw [cdm.eval_of_mem hi] at hrec
    exact ⟨k, (o.2.1, leftInverseOp sys.controlMap hg o.1 (o.2.2 - sys.drift o.1)),
      mem_recoveredGraphCluster_iff.mpr ⟨o, ho, rfl⟩,
      cdm.mem_modeGraph_iff.mpr ⟨o.2.1, hi, Prod.ext rfl hrec.symm⟩⟩
  obtain ⟨σ, hσ, -⟩ :=
    cluster_mode_bijection cdm.sep_pos hsep_pt hC_sub hchain hC_visit
  have hpart1 : ∀ k : Fin N,
      P_rec k = cdm.linearPart (σ k) ∧ p_rec k = cdm.offset (σ k) ∧
        Q_tilde k = cdm.affineMap (σ k) := by
    intro k
    have hv₀_mem : (u₀ k, v₀ k) ∈ cdm.modeGraph (σ k) :=
      hσ k (mem_recoveredGraphCluster_iff.mpr ⟨(x₀ k, u₀ k, v_dot₀ k), ho₀ k, rfl⟩)
    obtain ⟨u₀', -, hu₀_eq⟩ := cdm.mem_modeGraph_iff.mp hv₀_mem
    have hv₀_aff : v₀ k = cdm.offset (σ k) + cdm.linearPart (σ k) (u₀ k) := by
      have h1 : u₀' = u₀ k := congrArg Prod.fst hu₀_eq
      have h2 : cdm.affineMap (σ k) u₀' = v₀ k := congrArg Prod.snd hu₀_eq
      rw [← h2, h1, cdm.affineMap_def]
    have hws_aff : ∀ j : Fin m, w_s k j = cdm.offset (σ k) + cdm.linearPart (σ k) (u_s k j) := by
      intro j
      have hmem : (u_s k j, w_s k j) ∈ cdm.modeGraph (σ k) :=
        hσ k (mem_recoveredGraphCluster_iff.mpr ⟨(x_s k j, u_s k j, v_dot_s k j), hos k j, rfl⟩)
      obtain ⟨u', -, hu_eq⟩ := cdm.mem_modeGraph_iff.mp hmem
      have h1 : u' = u_s k j := congrArg Prod.fst hu_eq
      have h2 : cdm.affineMap (σ k) u' = w_s k j := congrArg Prod.snd hu_eq
      rw [← h2, h1, cdm.affineMap_def]
    obtain ⟨hP, hp, hQ⟩ :=
      reconstructAffineMap_eq_true_affine (cdm.linearPart (σ k)) (hlin k) hdim hv₀_aff hws_aff
    refine ⟨hP, hp, funext fun z ↦ ?_⟩
    dsimp [Q_tilde]
    rw [hQ z, cdm.affineMap_def]
  have hpart2 : ∀ k : Fin N,
      innerApproxSetAt (ς k) L (S_in k) ⊆ cdm.region (σ k) ∧
        cdm.region (σ k) ⊆ outerApproxSetAt (ς k) L S_out := by
    intro k
    have hv₀_mem : (u₀ k, v₀ k) ∈ cdm.modeGraph (σ k) :=
      hσ k (mem_recoveredGraphCluster_iff.mpr ⟨(x₀ k, u₀ k, v_dot₀ k), ho₀ k, rfl⟩)
    obtain ⟨u₀', hu₀_reg, hu₀_eq⟩ := cdm.mem_modeGraph_iff.mp hv₀_mem
    have hu₀_eq' : u₀' = u₀ k := congrArg Prod.fst hu₀_eq
    have hu₀_in : u₀ k ∈ cdm.region (σ k) := hu₀_eq' ▸ hu₀_reg
    have hstar_k : IsStarShapedWithMGF (cdm.region (σ k)) (ς k) (ϱ (σ k)) :=
      hstar k (σ k) ⟨(x₀ k, u₀ k, v_dot₀ k), ho₀ k, hu₀_in⟩
    refine ⟨innerApproxSetAt_subset hstar_k (hLip (σ k)) fun u hu ↦ ?_,
      outerApproxSetAt_superset hstar_k (hLip (σ k)) fun u hu ↦ hS_out u hu (σ k)⟩
    obtain ⟨huς, y, hyC⟩ := hS_in k u hu
    obtain ⟨u', hu'_reg, hu_eq⟩ := cdm.mem_modeGraph_iff.mp (hσ k hyC)
    have hu_eq' : u' = u := congrArg Prod.fst hu_eq
    exact ⟨hu_eq' ▸ hu'_reg, huς⟩
  refine ⟨σ, hpart1, hpart2, fun u y happrox ↦ ?_⟩
  classical
  by_cases hout : u ∈ ⋃ k : Fin N, outerApproxSetAt (ς k) L S_out
  · by_cases hin : u ∈ ⋃ k : Fin N, innerApproxSetAt (ς k) L (S_in k)
    · obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp hin
      have hdisj_in :
          Pairwise (Disjoint on fun k : Fin N ↦ innerApproxSetAt (ς k) L (S_in k)) := by
        intro k₁ k₂ hne
        exact (cdm.pairwise_disjoint (σ.injective.ne hne)).mono (hpart2 k₁).1 (hpart2 k₂).1
      have hsub_k₀ : innerApproxSetAt (ς k₀) L (S_in k₀) ⊆ outerApproxSetAt (ς k₀) L S_out :=
        (hpart2 k₀).1.trans (hpart2 k₀).2
      rw [approxNModeCdm_of_mem_inner Q_tilde hsub_k₀ hdisj_in hk₀] at happrox
      have hy_eq : Q_tilde k₀ u = y := Option.some.inj happrox
      rw [← hy_eq, (hpart1 k₀).2.2, cdm.eval_of_mem ((hpart2 k₀).1 hk₀)]
    · have hnone :
          approxNModeCdm N (fun k ↦ innerApproxSetAt (ς k) L (S_in k))
            (fun k ↦ outerApproxSetAt (ς k) L S_out) Q_tilde u = none :=
        approxNModeCdm_eq_none_iff.mpr ⟨hout, hin⟩
      rw [hnone] at happrox
      cases happrox
  · rw [approxNModeCdm_of_notMem_outer Q_tilde hout] at happrox
    have hy_eq : u = y := Option.some.inj happrox
    have hnot_reg : ∀ i : Fin N, u ∉ cdm.region i := by
      intro i hui
      let k := σ.symm i
      have hk_reg : u ∈ cdm.region (σ k) := by simpa [k] using hui
      exact hout (mem_iUnion.mpr ⟨k, (hpart2 k).2 hk_reg⟩)
    rw [← hy_eq, cdm.eval_of_forall_notMem hnot_reg]

/-- Constant/saturation/deadzone mode recovery: when `P` maps `u₀` and every sample `u_s j` to a
constant vector `p` (`P_true = 0`), Moore–Penrose + closed-form affine reconstruction recovers
`P_rec = 0`, `reconstructAffineOffset = p`, and `reconstructAffineMap = fun _ ↦ p`. -/
theorem reconstructConstantMode_sound
    {X U : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    {m : ℕ} (sys : ControlAffineDynamics X U)
    (hg : IsLeftInvertibleControlOp sys.controlMap)
    (hdim : Module.finrank ℝ U = m)
    {P : U → U} {p : U}
    {x₀ : X} {u₀ : U} {v_dot₀ : X}
    {x_s : Fin m → X} {u_s : Fin m → U} {v_dot_s : Fin m → X}
    (haff : AffineIndependent ℝ (Fin.cons u₀ u_s))
    (hvel₀ : v_dot₀ = sys.degradedVel 1 P x₀ u₀)
    (hvel_s : ∀ j : Fin m, v_dot_s j = sys.degradedVel 1 P (x_s j) (u_s j))
    (hp₀ : P u₀ = p) (hp_s : ∀ j : Fin m, P (u_s j) = p) :
    let hlin := (affineIndependent_cons_iff_linearIndependent_sub u₀ u_s).mp haff
    let v₀ := leftInverseOp sys.controlMap hg x₀ (v_dot₀ - sys.drift x₀)
    let w_s := fun j ↦ leftInverseOp sys.controlMap hg (x_s j) (v_dot_s j - sys.drift (x_s j))
    let P_rec := reconstructAffineLinearPart (fun j ↦ u_s j - u₀) (fun j ↦ w_s j - v₀) hlin hdim
    P_rec = 0 ∧
      reconstructAffineOffset u₀ v₀ P_rec = p ∧
      ∀ z : U, reconstructAffineMap u₀ v₀ u_s w_s hlin hdim z = p := by
  intro hlin v₀ w_s P_rec
  have hv₀ : v₀ = p + (0 : U →L[ℝ] U) u₀ := by
    dsimp [v₀]
    rw [recoverDegradedInput sys hg hvel₀, hp₀, zero_apply, add_zero]
  have hws : ∀ j : Fin m, w_s j = p + (0 : U →L[ℝ] U) (u_s j) := by
    intro j
    dsimp [w_s]
    rw [recoverDegradedInput sys hg (hvel_s j), hp_s j, zero_apply, add_zero]
  obtain ⟨hP, hp, hQ⟩ := reconstructAffineMap_eq_true_affine (0 : U →L[ℝ] U) hlin hdim hv₀ hws
  exact ⟨hP, hp, fun z ↦ by simpa using hQ z⟩

end NModeIdentifiability

/-! ### Counterexamples to literal difference, linear independence, and Hausdorff clustering -/

section Counterexamples

/-- Counterexample showing that subtracting the anchor output `v = Q u₀` instead of the anchor
input `u₀` in the affine reconstruction difference formulas fails on `ℝ` for the constant CDM
`Q u = 1` at `u₀ = 0, u₁ = 2`, yielding `P_lit = -1 ≠ 0` and `p_lit + P_lit * u₁ = -1 ≠ Q u₁`. -/
theorem thm1_literal_offset_formula_false :
    let Q : ℝ → ℝ := fun _ ↦ 1
    let u₀ : ℝ := 0
    let u₁ : ℝ := 2
    let v : ℝ := Q u₀
    let w : ℝ := Q u₁
    let u_lit : ℝ := u₁ - v
    let Δu_lit : ℝ := w - u₁ - v
    let y_lit : ℝ := u_lit + Δu_lit
    let P_lit : ℝ := y_lit * u_lit / (u_lit * u_lit)
    let p_lit : ℝ := v - P_lit * u₀
    u₀ ≠ u₁ ∧ u_lit ≠ 0 ∧ P_lit = -1 ∧ P_lit ≠ 0 ∧ p_lit + P_lit * u₁ = -1 ∧
      p_lit + P_lit * u₁ ≠ Q u₁ := by
  norm_num

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` showing that linear independence of `m` sample
inputs `u = ![(1, 0), (0, 1)]` plus a distinct anchor `u₀ = (1/2, 1/2)` in `closedBall 0 1` does
not imply linear independence of `u j - u₀`, invertibility of `gramOp (fun j ↦ u j - u₀)`, or
uniqueness of an interpolating affine map. -/
theorem thm1_linearIndependent_not_affineInvertible :
    let E := EuclideanSpace ℝ (Fin 2)
    let u : Fin 2 → E := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    let u₀ : E := WithLp.toLp 2 ![1 / 2, 1 / 2]
    LinearIndependent ℝ u ∧
      u₀ ≠ u 0 ∧ u₀ ≠ u 1 ∧
      u₀ ∈ closedBall (0 : E) 1 ∧ (∀ j : Fin 2, u j ∈ closedBall (0 : E) 1) ∧
      ¬ LinearIndependent ℝ (fun j : Fin 2 ↦ u j - u₀) ∧
      ¬ Function.Injective (gramOp (fun j : Fin 2 ↦ u j - u₀)) ∧
      ∃ (p₁ p₂ : E) (P₁ P₂ : E →L[ℝ] E),
        (fun z ↦ p₁ + P₁ z) ≠ (fun z ↦ p₂ + P₂ z) ∧
        p₁ + P₁ u₀ = p₂ + P₂ u₀ ∧
        ∀ j : Fin 2, p₁ + P₁ (u j) = p₂ + P₂ (u j) := by
  intro E u u₀
  have hlin_u : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hc0 : (∑ i : Fin 2, c i • u i) 0 = 0 := by rw [hc]; rfl
    have hc1 : (∑ i : Fin 2, c i • u i) 1 = 0 := by rw [hc]; rfl
    rw [Fin.sum_univ_two] at hc0 hc1
    change c 0 * 1 + c 1 * 0 = 0 at hc0
    change c 0 * 0 + c 1 * 1 = 0 at hc1
    fin_cases j
    · change c 0 = 0
      linarith
    · change c 1 = 0
      linarith
  have hu₀_ne0 : u₀ ≠ u 0 := by
    intro h
    have h0 : u₀ 0 = (u 0) 0 := congrArg (fun x : E ↦ x 0) h
    change (1 / 2 : ℝ) = 1 at h0
    norm_num at h0
  have hu₀_ne1 : u₀ ≠ u 1 := by
    intro h
    have h0 : u₀ 0 = (u 1) 0 := congrArg (fun x : E ↦ x 0) h
    change (1 / 2 : ℝ) = 0 at h0
    norm_num at h0
  have hu₀_ball : u₀ ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    change Real.sqrt (‖(1 / 2 : ℝ)‖ ^ 2 + ‖(1 / 2 : ℝ)‖ ^ 2) ≤ 1
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by norm_num⟩
  have hu_ball : ∀ j : Fin 2, u j ∈ closedBall (0 : E) 1 := by
    intro j
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    fin_cases j
    · change Real.sqrt (‖(1 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2) ≤ 1
      simp
    · change Real.sqrt (‖(0 : ℝ)‖ ^ 2 + ‖(1 : ℝ)‖ ^ 2) ≤ 1
      simp
  have hnot_lin : ¬ LinearIndependent ℝ (fun j : Fin 2 ↦ u j - u₀) := by
    intro hlin
    have hsum : ∑ j : Fin 2, (1 : ℝ) • (u j - u₀) = 0 := by
      ext i
      rw [Fin.sum_univ_two]
      fin_cases i
      · change 1 * (1 - 1 / 2) + 1 * (0 - 1 / 2) = (0 : ℝ)
        norm_num
      · change 1 * (0 - 1 / 2) + 1 * (1 - 1 / 2) = (0 : ℝ)
        norm_num
    have h0 := Fintype.linearIndependent_iff.mp hlin (fun _ ↦ 1) hsum 0
    norm_num at h0
  have hnot_inj : ¬ Function.Injective (gramOp (fun j : Fin 2 ↦ u j - u₀)) := by
    intro hinj
    set d : Fin 2 → E := fun j ↦ u j - u₀
    set v : E := WithLp.toLp 2 ![1, 1]
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h0 : v 0 = 0 := congrArg (fun x : E ↦ x 0) hv0
      change (1 : ℝ) = 0 at h0
      norm_num at h0
    have hadj_zero : ContinuousLinearMap.adjoint (colSynthesisOp d) v = 0 := by
      apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
      rw [ContinuousLinearMap.adjoint_inner_left, colSynthesisOp_def, inner_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [inner_smul_right]
      have hdj : ⟪v, d j⟫ = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        fin_cases j
        · change (1 - 1 / 2 : ℝ) * 1 + (0 - 1 / 2) * 1 = 0
          norm_num
        · change (0 - 1 / 2 : ℝ) * 1 + (1 - 1 / 2) * 1 = 0
          norm_num
      rw [hdj, mul_zero]
    have hg0 : gramOp d v = gramOp d 0 := by
      rw [map_zero, gramOp_def, ContinuousLinearMap.comp_apply, hadj_zero, map_zero]
    exact hv_ne (hinj hg0)
  refine ⟨hlin_u, hu₀_ne0, hu₀_ne1, hu₀_ball, hu_ball, hnot_lin, hnot_inj, ?_⟩
  let P₂ : E →L[ℝ] E := colSynthesisOp (fun _ : Fin 2 ↦ u 0)
  refine ⟨0, -(u 0), 0, P₂, ?_, ?_, ?_⟩
  · intro hfun
    have h0 := congrFun hfun 0
    have h0_coord : ((0 : E) + (0 : E →L[ℝ] E) 0) 0 = (-(u 0) + P₂ 0) 0 :=
      congrArg (fun x : E ↦ x 0) h0
    simp only [map_zero, add_zero] at h0_coord
    change (0 : ℝ) = -1 at h0_coord
    norm_num at h0_coord
  · rw [show P₂ u₀ = u₀ 0 • u 0 + u₀ 1 • u 0 by rw [colSynthesisOp_def, Fin.sum_univ_two]]
    have hu₀0 : u₀ 0 = 1 / 2 := rfl
    have hu₀1 : u₀ 1 = 1 / 2 := rfl
    rw [hu₀0, hu₀1, ← add_smul]
    norm_num
  · intro j
    rw [show P₂ (u j) = (u j) 0 • u 0 + (u j) 1 • u 0 by
      rw [colSynthesisOp_def, Fin.sum_univ_two]]
    fin_cases j
    · simp only [Fin.zero_eta]
      have h0 : (u 0) 0 = 1 := rfl
      have h1 : (u 0) 1 = 0 := rfl
      rw [h0, h1]
      simp
    · simp only [Fin.mk_one]
      have h0 : (u 1) 0 = 0 := rfl
      have h1 : (u 1) 1 = 1 := rfl
      rw [h0, h1]
      simp

private lemma five_le_hausdorffDist_of_pt {A B : Set (ℝ × ℝ)}
    (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A)
    (hBbdd : Bornology.IsBounded B) {b : ℝ × ℝ} (hb : b ∈ B)
    (hdist : ∀ a ∈ A, (5 : ℝ) ≤ dist b a) :
    (5 : ℝ) ≤ Metric.hausdorffDist A B := by
  have hBne : B.Nonempty := ⟨b, hb⟩
  have hne_top : Metric.hausdorffEDist B A ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hBne hAne hBbdd hAbdd
  have hinf : (5 : ℝ) ≤ Metric.infDist b A := (Metric.le_infDist hAne).mpr hdist
  rw [Metric.hausdorffDist_comm]
  exact hinf.trans (Metric.infDist_le_hausdorffDist_of_mem hb hne_top)

private lemma real_fin1_linearIndependent {f : Fin 1 → ℝ} (hf : f 0 ≠ 0) :
    LinearIndependent ℝ f := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_eq_mul,
    mul_eq_zero] at hg
  exact hg.resolve_right hf

/-- Counterexample showing that clustering degraded observations solely by pairwise Hausdorff
distance `≥ cdm.sep` does not uniquely separate modes: for a 2-mode constant `NModeAffineCdm ℝ 2`
with `region 0 = Icc (-10) (-1)`, `offset 0 = 0`, `region 1 = Icc 1 10`, `offset 1 = 1`, and
`sep = 5`, the mixed clusters `C₀ = {(-10, 0), (1, 1)}` and `C₁ = {(-1, 0), (10, 1)}` lie in
`⋃ i, cdm.modeGraph i`, satisfy `cdm.sep ≤ Metric.hausdorffDist C₀ C₁`, and have affinely
independent inputs and linearly independent sample/difference inputs, yet the affine map
reconstructed on `C₀` equals neither `cdm.affineMap 0` nor `cdm.affineMap 1`. -/
theorem thm1_hausdorff_cluster_not_unique :
    let C₀ : Set (ℝ × ℝ) := {(-10, 0), (1, 1)}
    let C₁ : Set (ℝ × ℝ) := {(-1, 0), (10, 1)}
    let u₀_0 : ℝ := -10
    let u_s0 : Fin 1 → ℝ := fun _ ↦ 1
    let u₀_1 : ℝ := -1
    let u_s1 : Fin 1 → ℝ := fun _ ↦ 10
    ∃ (cdm : NModeAffineCdm ℝ 2)
      (hlin₀ : LinearIndependent ℝ (fun j : Fin 1 ↦ u_s0 j - u₀_0)),
      cdm.region 0 = Icc (-10) (-1) ∧ cdm.offset 0 = 0 ∧ cdm.linearPart 0 = 0 ∧
      cdm.region 1 = Icc 1 10 ∧ cdm.offset 1 = 1 ∧ cdm.linearPart 1 = 0 ∧ cdm.sep = 5 ∧
      C₀ ⊆ ⋃ i : Fin 2, cdm.modeGraph i ∧
      C₁ ⊆ ⋃ i : Fin 2, cdm.modeGraph i ∧
      cdm.sep ≤ Metric.hausdorffDist C₀ C₁ ∧
      AffineIndependent ℝ (Fin.cons u₀_0 u_s0) ∧
      AffineIndependent ℝ (Fin.cons u₀_1 u_s1) ∧
      LinearIndependent ℝ u_s0 ∧ LinearIndependent ℝ u_s1 ∧
      LinearIndependent ℝ (fun j : Fin 1 ↦ u_s1 j - u₀_1) ∧
      reconstructAffineMap u₀_0 0 u_s0 (fun _ ↦ 1) hlin₀ (Module.finrank_self ℝ) ≠
        cdm.affineMap 0 ∧
      reconstructAffineMap u₀_0 0 u_s0 (fun _ ↦ 1) hlin₀ (Module.finrank_self ℝ) ≠
        cdm.affineMap 1 := by
  intro C₀ C₁ u₀_0 u_s0 u₀_1 u_s1
  let G₀ : Set (ℝ × ℝ) := Set.image (fun u : ℝ ↦ (u, (0 : ℝ))) (Icc (-10 : ℝ) (-1))
  let G₁ : Set (ℝ × ℝ) := Set.image (fun u : ℝ ↦ (u, (1 : ℝ))) (Icc (1 : ℝ) 10)
  have hG₀_ne : G₀.Nonempty := ⟨(-1, 0), -1, ⟨by norm_num, le_rfl⟩, rfl⟩
  have hG₀_bdd : Bornology.IsBounded G₀ :=
    (isCompact_Icc.image (continuous_id.prodMk continuous_const)).isBounded
  have hG₁_bdd : Bornology.IsBounded G₁ :=
    (isCompact_Icc.image (continuous_id.prodMk continuous_const)).isBounded
  have hG_sep : (5 : ℝ) ≤ Metric.hausdorffDist G₀ G₁ := by
    refine five_le_hausdorffDist_of_pt hG₀_ne hG₀_bdd hG₁_bdd
      (b := (10, 1)) ⟨10, ⟨by norm_num, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have hd : |(10 : ℝ) - u| ≤ dist ((10 : ℝ), (1 : ℝ)) (u, (0 : ℝ)) := by
      simp [Prod.dist_eq, Real.dist_eq]
    have h11 : (5 : ℝ) ≤ |(10 : ℝ) - u| := by
      rw [abs_of_nonneg (by linarith [hu.2])]
      linarith [hu.2]
    exact h11.trans hd
  let cdm : NModeAffineCdm ℝ 2 :=
    { region := ![Icc (-10 : ℝ) (-1), Icc (1 : ℝ) 10]
      offset := ![0, 1]
      linearPart := ![0, 0]
      sep := 5
      sep_pos := by norm_num
      convex_region := fun i ↦ by fin_cases i <;> exact convex_Icc _ _
      pairwise_disjoint := fun i j hij ↦ by
        dsimp only [Function.onFun]
        rw [Set.disjoint_iff]
        rintro x ⟨hxi, hxj⟩
        fin_cases i <;> fin_cases j
        · exact hij rfl
        · change x ∈ Icc (-10 : ℝ) (-1) at hxi
          change x ∈ Icc (1 : ℝ) 10 at hxj
          linarith [hxi.2, hxj.1]
        · change x ∈ Icc (1 : ℝ) 10 at hxi
          change x ∈ Icc (-10 : ℝ) (-1) at hxj
          linarith [hxi.1, hxj.2]
        · exact hij rfl
      hausdorff_sep := fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · simpa [G₀, G₁] using hG_sep
        · rw [Metric.hausdorffDist_comm]
          simpa [G₀, G₁] using hG_sep
        · exact absurd rfl hij }
  have hlin₀ : LinearIndependent ℝ (fun j : Fin 1 ↦ u_s0 j - u₀_0) :=
    real_fin1_linearIndependent (by norm_num [u_s0, u₀_0])
  have hlin₁ : LinearIndependent ℝ (fun j : Fin 1 ↦ u_s1 j - u₀_1) :=
    real_fin1_linearIndependent (by norm_num [u_s1, u₀_1])
  have hlin_s0 : LinearIndependent ℝ u_s0 :=
    real_fin1_linearIndependent (by norm_num [u_s0])
  have hlin_s1 : LinearIndependent ℝ u_s1 :=
    real_fin1_linearIndependent (by norm_num [u_s1])
  have haff₀ : AffineIndependent ℝ (Fin.cons u₀_0 u_s0) :=
    (affineIndependent_cons_iff_linearIndependent_sub u₀_0 u_s0).mpr hlin₀
  have haff₁ : AffineIndependent ℝ (Fin.cons u₀_1 u_s1) :=
    (affineIndependent_cons_iff_linearIndependent_sub u₀_1 u_s1).mpr hlin₁
  have hC₀_sub : C₀ ⊆ ⋃ i : Fin 2, cdm.modeGraph i := by
    rintro p (rfl | rfl)
    · exact mem_iUnion.mpr ⟨0, cdm.mem_modeGraph_iff.mpr
        ⟨-10, ⟨le_rfl, by norm_num⟩, by simp [cdm, NModeAffineCdm.affineMap_def]⟩⟩
    · exact mem_iUnion.mpr ⟨1, cdm.mem_modeGraph_iff.mpr
        ⟨1, ⟨le_rfl, by norm_num⟩, by simp [cdm, NModeAffineCdm.affineMap_def]⟩⟩
  have hC₁_sub : C₁ ⊆ ⋃ i : Fin 2, cdm.modeGraph i := by
    rintro p (rfl | rfl)
    · exact mem_iUnion.mpr ⟨0, cdm.mem_modeGraph_iff.mpr
        ⟨-1, ⟨by norm_num, le_rfl⟩, by simp [cdm, NModeAffineCdm.affineMap_def]⟩⟩
    · exact mem_iUnion.mpr ⟨1, cdm.mem_modeGraph_iff.mpr
        ⟨10, ⟨by norm_num, le_rfl⟩, by simp [cdm, NModeAffineCdm.affineMap_def]⟩⟩
  have hC_sep : cdm.sep ≤ Metric.hausdorffDist C₀ C₁ := by
    have hC₀_ne : C₀.Nonempty := ⟨(-10, 0), Or.inl rfl⟩
    have hC₀_bdd : Bornology.IsBounded C₀ :=
      ((Set.finite_singleton _).insert _).isBounded
    have hC₁_bdd : Bornology.IsBounded C₁ :=
      ((Set.finite_singleton _).insert _).isBounded
    change (5 : ℝ) ≤ Metric.hausdorffDist C₀ C₁
    refine five_le_hausdorffDist_of_pt hC₀_ne hC₀_bdd hC₁_bdd (b := (10, 1)) (Or.inr rfl) ?_
    rintro a (rfl | rfl)
    · simp [Prod.dist_eq, Real.dist_eq]
      norm_num
    · simp [Prod.dist_eq, Real.dist_eq]
      norm_num
  refine ⟨cdm, hlin₀, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hC₀_sub, hC₁_sub, hC_sep,
    haff₀, haff₁, hlin_s0, hlin_s1, hlin₁, ?_, ?_⟩
  · intro hEq
    have h1 := congrFun hEq (u_s0 0)
    rw [reconstructAffineMap_sample (j := 0)] at h1
    have hrhs : cdm.affineMap 0 (u_s0 0) = 0 := by simp [cdm, NModeAffineCdm.affineMap_def]
    rw [hrhs] at h1
    norm_num at h1
  · intro hEq
    have h0 := congrFun hEq u₀_0
    rw [reconstructAffineMap_anchor] at h0
    have hrhs : cdm.affineMap 1 u₀_0 = 1 := by simp [cdm, NModeAffineCdm.affineMap_def]
    rw [hrhs] at h0
    norm_num at h0

/-- Incompatibility of a shared star center `ς` across `N ≥ 2` pairwise disjoint active regions:
no `NModeAffineCdm U N` with `2 ≤ N` can satisfy `IsStarShapedWithMGF (cdm.region i) ς (ϱ i)` for
every `i : Fin N`, since `ς ∈ cdm.region i` for every `i` contradicts `cdm.pairwise_disjoint`. -/
theorem thm1_shared_origin_disjoint_vacuous {U : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] {N : ℕ} (hN : 2 ≤ N)
    (cdm : NModeAffineCdm U N) (ς : U) (ϱ : Fin N → (U → ℝ)) :
    ¬ (∀ i : Fin N, IsStarShapedWithMGF (cdm.region i) ς (ϱ i)) := by
  intro hstar
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    exact absurd (congrArg Fin.val h) (by norm_num [i₀, i₁])
  exact (cdm.pairwise_disjoint hne).notMem_of_mem_left (hstar i₀).center_mem (hstar i₁).center_mem

end Counterexamples

end Papers.arxiv_2310_15132
