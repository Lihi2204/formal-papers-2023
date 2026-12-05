module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jau-Uei Chen, Shinhoo Kang, Tan Bui-Thanh,
   John N. Shadid, "Unified $hp$-HDG Frameworks for Friedrichs' PDE systems", arXiv:2304.03690,
   https://arxiv.org/abs/2304.03690v1, DOI: https://doi.org/10.1016/j.camwa.2023.12.009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03690.OneFieldHDGWellPosed

import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Discrete Adjoint One-Field $hp$-HDG Formulation, Boundary Switching, and Well-Posedness

This module formalizes the discrete adjoint formulation for one-field Friedrichs' PDE systems on
split-sided mortar meshes (`arXiv:2304.03690v1`, Appendix A), proved under standard Lean axioms.

## Main declarations

* `oneFieldLocalAdjointBilin`, `oneFieldAdjointBilin`, and `oneField_lagrangian_first_order`:
  local and global discrete adjoint bilinear forms defined via `.flip` of the primal forms,
  together with Lagrangian first-order optimality.
* `oneFieldAdjointCellLHS`, `oneFieldAdjointIntJump`, `oneFieldAdjointBdryFlux`, and
  `oneFieldPrimalBilin_eq_ibp`: exact cellwise Gauss--Green integration-by-parts decomposition of
  `oneFieldPrimalBilin` onto the adjoint volume and skeleton operators.
* `oneFieldAdjointBilin_iff_equations`: equivalence between the global discrete adjoint variational
  problem and the elementwise local, interior-jump, and boundary adjoint equations.
* `oneFieldAdjointDirichletVec`, `oneFieldAdjointBdryFunctional`,
  `oneField_adjoint_bdry_switching`, and `oneField_adjoint_advection_switching`: adjoint boundary
  data cutoff, repaired boundary output functional, and inflow/outflow boundary switching.
* `exists_not_oneFieldAdjoint_local_literal`, `exists_not_oneFieldAdjoint_global_literal`, and
  `exists_not_oneFieldAdjoint_bc_output_literal`: counterexamples on `hpNonconMesh` refuting the
  literal printed signs in `eq:Fds_one_ad_hdg_local`, `eq:Fds_one_ad_hdg_global`, and
  `eq:Fds_one_bc_output`.
* `oneField_adjoint_local_wellPosed`, `oneField_adjoint_local_wellPosed_abs`,
  `oneField_adjoint_local_wellPosed_of_trace`, `oneField_adjoint_global_wellPosed`, and
  `oneField_adjoint_global_wellPosed_of_admissibleBdry`: local and global adjoint existence,
  uniqueness, and nondegeneracy (`lem:Fds_one_ad_hp_localCon`, `theo:Fds_one_ad_hp_globalCon`).

## Source correspondence

Corresponds to `arXiv:2304.03690v1`, Appendix A (`sec:adjoint_hdg`, lines 1--54):
`eq:Fds_one_ad_hdg` (`eq:Fds_one_ad_hdg_local`, `eq:Fds_one_ad_hdg_global`), `eq:Fds_one_bc_output`,
`eq:Fds_one_ad_Dirichlet`, `lem:Fds_one_ad_hp_localCon`, and `theo:Fds_one_ad_hp_globalCon`.

## Formalization Notes

* In `AppendixA.tex`, `eq:Fds_one_ad_hdg_local` (line 18) prints a minus sign in front of the
  volume derivative pairing $-\sum_k (\psi_h, \partial_k (A_k \delta z_h))_{\mathcal{T}_h}$ instead
  of $+\sum_k (\psi_h, \partial_k (A_k \delta z_h))_{\mathcal{T}_h}$ (`oneFieldAdjointCellLHS`);
  `exists_not_oneFieldAdjoint_local_literal` refutes the literal form on `hpNonconMesh`.
* In `AppendixA.tex`, `eq:Fds_one_ad_hdg_global` (lines 24--27) prints
  $\langle \llbracket \dots \rrbracket, \delta \widehat{z}_h \rangle_{\mathcal{E}_h} =
  -\langle \frac{1}{2}(-A + M)^T \widehat{\psi}_h, \delta \widehat{z}_h \rangle -
  \delta \mathcal{J} / \delta \widehat{z}_h$, reversing the relative sign compared to the exact IBP
  identity (`oneFieldPrimalBilin_eq_ibp`); `exists_not_oneFieldAdjoint_global_literal` refutes the
  literal form on `hpNonconMesh`.
* In `AppendixA.tex`, `eq:Fds_one_bc_output` (line 33) prints
  $\mathcal{J}[\mathscr{Z}_h] = -\langle \frac{1}{2}(-A - M)^T \widehat{z}_h, \boldsymbol{g}
  \rangle_{\mathcal{E}_h^\partial}$ with a minus sign instead of a plus sign;
  `exists_not_oneFieldAdjoint_bc_output_literal` shows the literal functional gives $\psi = -1$
  rather than $\psi = 1$ for constant 1-field advection with unit outflow data on `hpNonconMesh`.
-/

public section

noncomputable section

open MeasureTheory Module Set TauCeti Matrix
open scoped Matrix.Norms.Elementwise MatrixOrder Topology

namespace Papers.arxiv_2304_03690

/-! ### 1. Discrete Adjoint Bilinear Forms and Lagrangian Optimality -/

section AdjointBilin

variable {d m : ℕ} {Cell IntMortar BdryMortar : Type*}

/-- Local discrete adjoint bilinear form on cell `K` (`oneFieldLocalBilin.flip`). -/
def oneFieldLocalAdjointBilin [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (stab : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin m) (Fin m) ℝ) (K : Cell) (hK : (M.cell K).openSet ⊆ sys.Ω)
    (hA_cont : ∀ k, ContinuousOn (sys.A k) (M.cell K).closedSet)
    (hstab_cont : ∀ f, ContinuousOn (stab K f) (M.cell K).closedSet) :
    LinearMap.BilinForm ℝ (PolyVec d (M.cellDeg K) m) :=
  (oneFieldLocalBilin M sys stab K hK hA_cont hstab_cont).flip

/-- Definitional equation for `oneFieldLocalAdjointBilin`. -/
theorem oneFieldLocalAdjointBilin_def [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (stab : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin m) (Fin m) ℝ) (K : Cell) (hK : (M.cell K).openSet ⊆ sys.Ω)
    (hA_cont : ∀ k, ContinuousOn (sys.A k) (M.cell K).closedSet)
    (hstab_cont : ∀ f, ContinuousOn (stab K f) (M.cell K).closedSet) :
    oneFieldLocalAdjointBilin M sys stab K hK hA_cont hstab_cont =
      (oneFieldLocalBilin M sys stab K hK hA_cont hstab_cont).flip := by rfl

@[simp] theorem oneFieldLocalAdjointBilin_apply [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (stab : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin m) (Fin m) ℝ) (K : Cell) (hK : (M.cell K).openSet ⊆ sys.Ω)
    (hA_cont : ∀ k, ContinuousOn (sys.A k) (M.cell K).closedSet)
    (hstab_cont : ∀ f, ContinuousOn (stab K f) (M.cell K).closedSet)
    (ψ δz : PolyVec d (M.cellDeg K) m) :
    oneFieldLocalAdjointBilin M sys stab K hK hA_cont hstab_cont ψ δz =
      oneFieldLocalLHS M sys stab K δz 0 ψ := by
  rw [oneFieldLocalAdjointBilin_def, LinearMap.BilinForm.flip_apply, oneFieldLocalBilin_apply]

/-- Symmetry relation linking `oneFieldLocalAdjointBilin ψ δz` and `oneFieldLocalBilin δz ψ`. -/
theorem oneFieldLocalAdjointBilin_eq_primal [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (stab : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin m) (Fin m) ℝ) (K : Cell) (hK : (M.cell K).openSet ⊆ sys.Ω)
    (hA_cont : ∀ k, ContinuousOn (sys.A k) (M.cell K).closedSet)
    (hstab_cont : ∀ f, ContinuousOn (stab K f) (M.cell K).closedSet)
    (ψ δz : PolyVec d (M.cellDeg K) m) :
    oneFieldLocalAdjointBilin M sys stab K hK hA_cont hstab_cont ψ δz =
      oneFieldLocalBilin M sys stab K hK hA_cont hstab_cont δz ψ := by rfl

/-- Global discrete adjoint bilinear form on `oneFieldPrimalSpace M m`
(`oneFieldPrimalBilin.flip`). -/
def oneFieldAdjointBilin [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (hM_cont : ∀ e, ContinuousOn (M_bdry e) (M.cell (M.bdryCell e)).closedSet) :
    LinearMap.BilinForm ℝ (oneFieldPrimalSpace M m) :=
  (oneFieldPrimalBilin M sys M_bdry hC1 hM_cont).flip

/-- Definitional equation for `oneFieldAdjointBilin`. -/
theorem oneFieldAdjointBilin_def [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (hM_cont : ∀ e, ContinuousOn (M_bdry e) (M.cell (M.bdryCell e)).closedSet) :
    oneFieldAdjointBilin M sys M_bdry hC1 hM_cont =
      (oneFieldPrimalBilin M sys M_bdry hC1 hM_cont).flip := by rfl

@[simp] theorem oneFieldAdjointBilin_apply [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (hM_cont : ∀ e, ContinuousOn (M_bdry e) (M.cell (M.bdryCell e)).closedSet)
    (ψ δz : oneFieldPrimalSpace M m) :
    oneFieldAdjointBilin M sys M_bdry hC1 hM_cont ψ δz =
      (∑ K : Cell, oneFieldLocalLHS M sys (oneFieldAbsStab M sys) K (δz.1 K) δz.2 (ψ.1 K)) -
        (∑ e : IntMortar, oneFieldIntFluxJump M sys δz.1 δz.2 e (ψ.2 (Sum.inl e))) -
        (∑ e : BdryMortar, oneFieldBdryFlux M sys δz.1 δz.2 e (ψ.2 (Sum.inr e))) +
        ∑ e : BdryMortar, M.mortarL2Inner (Sum.inr e) (fun x ↦ ((1 / 2 : ℝ) •
          (normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) + M_bdry e x.1)) *ᵥ
          (δz.2 (Sum.inr e)).1 x) (ψ.2 (Sum.inr e)).1 := by
  rw [oneFieldAdjointBilin_def, LinearMap.BilinForm.flip_apply, oneFieldPrimalBilin_apply]

/-- Symmetry relation linking `oneFieldAdjointBilin ψ δz` and `oneFieldPrimalBilin δz ψ`. -/
theorem oneFieldAdjointBilin_eq_primal [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (hM_cont : ∀ e, ContinuousOn (M_bdry e) (M.cell (M.bdryCell e)).closedSet)
    (ψ δz : oneFieldPrimalSpace M m) :
    oneFieldAdjointBilin M sys M_bdry hC1 hM_cont ψ δz =
      oneFieldPrimalBilin M sys M_bdry hC1 hM_cont δz ψ := by rfl

/-- **Lagrangian first-order optimality** for the discrete adjoint formulation: defining
`L z ψ := J z + (oneFieldPrimalBilin ... z ψ - rhs ψ)`, stationarity with respect to primal
perturbations `δz` and multiplier perturbations `δψ` is equivalent to the discrete adjoint
equation `oneFieldAdjointBilin ... ψ δz = -J δz` and the primal constraint
`oneFieldPrimalBilin ... z δψ = rhs δψ`. -/
theorem oneField_lagrangian_first_order [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (hM_cont : ∀ e, ContinuousOn (M_bdry e) (M.cell (M.bdryCell e)).closedSet)
    (J rhs : Module.Dual ℝ (oneFieldPrimalSpace M m)) (z ψ : oneFieldPrimalSpace M m) :
    let L : oneFieldPrimalSpace M m → oneFieldPrimalSpace M m → ℝ :=
      fun u w ↦ J u + (oneFieldPrimalBilin M sys M_bdry hC1 hM_cont u w - rhs w)
    ((∀ δz : oneFieldPrimalSpace M m, L (z + δz) ψ - L z ψ = 0) ∧
      (∀ δψ : oneFieldPrimalSpace M m, L z (ψ + δψ) - L z ψ = 0)) ↔
      (∀ δz : oneFieldPrimalSpace M m,
        oneFieldAdjointBilin M sys M_bdry hC1 hM_cont ψ δz = -J δz) ∧
      (∀ δψ : oneFieldPrimalSpace M m,
        oneFieldPrimalBilin M sys M_bdry hC1 hM_cont z δψ = rhs δψ) := by
  intro L
  refine ⟨fun ⟨hz, hψ⟩ ↦ ⟨fun δz ↦ ?_, fun δψ ↦ ?_⟩, fun ⟨hz, hψ⟩ ↦ ⟨fun δz ↦ ?_, fun δψ ↦ ?_⟩⟩
  · have h := hz δz; simp only [L, map_add, LinearMap.add_apply] at h
    rw [oneFieldAdjointBilin_eq_primal]; linarith
  · have h := hψ δψ; simp only [L, map_add] at h; linarith
  · have h := hz δz; rw [oneFieldAdjointBilin_eq_primal] at h
    simp only [L, map_add, LinearMap.add_apply] at *; linarith
  · have h := hψ δψ; simp only [L, map_add]; linarith

end AdjointBilin

/-! ### 2. Exact Integration-by-Parts Decomposition -/

section ExactIBP

variable {d m : ℕ} {Cell IntMortar BdryMortar : Type*}

/-- Repaired element-level adjoint left-hand side on cell `K` (`eq:Fds_one_ad_hdg_local` with `+`
on the volume derivative sum `∑ k, (ψ_K, ∂_k(A_k δz_K))_K`). -/
def oneFieldAdjointCellLHS [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m)) (K : Cell)
    (ψ : VolumeSpace M m) (ψHat : TraceProductSpace M m) (δzK : PolyVec d (M.cellDeg K) m) : ℝ :=
  ∑ k : Fin d, cellL2Inner (M.cell K) (evalPolyVec (ψ K))
      (partialDeriv k (fun x ↦ sys.A k x *ᵥ evalPolyVec δzK x)) +
    cellL2Inner (M.cell K) (fun x ↦ (sys.G x)ᵀ *ᵥ evalPolyVec (ψ K) x) (evalPolyVec δzK) +
    cellFacetSumMortars M K
      (fun f e ↦ M.mortarL2Inner (Sum.inl e) (fun x ↦ -(normalFluxOp (fun k ↦ sys.A k x.1)
        ((M.cell K).normal f) *ᵥ (ψHat (Sum.inl e)).1 x) + oneFieldAbsStab M sys K f x.1 *ᵥ
        (evalPolyVec (ψ K) x.1 - (ψHat (Sum.inl e)).1 x)) (fun x ↦ evalPolyVec δzK x.1))
      (fun f e ↦ M.mortarL2Inner (Sum.inr e) (fun x ↦ -(normalFluxOp (fun k ↦ sys.A k x.1)
        ((M.cell K).normal f) *ᵥ (ψHat (Sum.inr e)).1 x) + oneFieldAbsStab M sys K f x.1 *ᵥ
        (evalPolyVec (ψ K) x.1 - (ψHat (Sum.inr e)).1 x)) (fun x ↦ evalPolyVec δzK x.1))

/-- Definitional equation for `oneFieldAdjointCellLHS`. -/
theorem oneFieldAdjointCellLHS_def [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m)) (K : Cell)
    (ψ : VolumeSpace M m) (ψHat : TraceProductSpace M m) (δzK : PolyVec d (M.cellDeg K) m) :
    oneFieldAdjointCellLHS M sys K ψ ψHat δzK =
      ∑ k : Fin d, cellL2Inner (M.cell K) (evalPolyVec (ψ K))
          (partialDeriv k (fun x ↦ sys.A k x *ᵥ evalPolyVec δzK x)) +
        cellL2Inner (M.cell K) (fun x ↦ (sys.G x)ᵀ *ᵥ evalPolyVec (ψ K) x) (evalPolyVec δzK) +
        cellFacetSumMortars M K
          (fun f e ↦ M.mortarL2Inner (Sum.inl e) (fun x ↦ -(normalFluxOp (fun k ↦ sys.A k x.1)
            ((M.cell K).normal f) *ᵥ (ψHat (Sum.inl e)).1 x) + oneFieldAbsStab M sys K f x.1 *ᵥ
            (evalPolyVec (ψ K) x.1 - (ψHat (Sum.inl e)).1 x)) (fun x ↦ evalPolyVec δzK x.1))
          (fun f e ↦ M.mortarL2Inner (Sum.inr e) (fun x ↦ -(normalFluxOp (fun k ↦ sys.A k x.1)
            ((M.cell K).normal f) *ᵥ (ψHat (Sum.inr e)).1 x) + oneFieldAbsStab M sys K f x.1 *ᵥ
            (evalPolyVec (ψ K) x.1 - (ψHat (Sum.inr e)).1 x)) (fun x ↦ evalPolyVec δzK x.1)) := by
  rfl

/-- Interior mortar adjoint flux-jump pairing `⟨⟦-A_n ψ̂ + |A_n|(ψ - ψ̂)⟧, δẑ⟩_e`. -/
def oneFieldAdjointIntJump (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : OneFieldFriedrichs d (Fin m)) (ψ : VolumeSpace M m) (ψHat : TraceProductSpace M m)
    (e : IntMortar) (δzHat : TraceProductSpace M m) : ℝ :=
  M.mortarL2Inner (Sum.inl e) (fun x ↦ (-(normalFluxOp (fun k ↦ sys.A k x.1)
      ((M.cell (M.intLeftCell e)).normal (M.intLeftFacet e)) *ᵥ (ψHat (Sum.inl e)).1 x) +
      oneFieldAbsStab M sys (M.intLeftCell e) (M.intLeftFacet e) x.1 *ᵥ
      (evalPolyVec (ψ (M.intLeftCell e)) x.1 - (ψHat (Sum.inl e)).1 x)) +
    (-(normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell (M.intRightCell e)).normal (M.intRightFacet e))
      *ᵥ (ψHat (Sum.inl e)).1 x) + oneFieldAbsStab M sys (M.intRightCell e) (M.intRightFacet e)
      x.1 *ᵥ (evalPolyVec (ψ (M.intRightCell e)) x.1 - (ψHat (Sum.inl e)).1 x)))
    (δzHat (Sum.inl e)).1

/-- Definitional equation for `oneFieldAdjointIntJump`. -/
theorem oneFieldAdjointIntJump_def (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : OneFieldFriedrichs d (Fin m)) (ψ : VolumeSpace M m) (ψHat : TraceProductSpace M m)
    (e : IntMortar) (δzHat : TraceProductSpace M m) :
    oneFieldAdjointIntJump M sys ψ ψHat e δzHat =
      M.mortarL2Inner (Sum.inl e) (fun x ↦ (-(normalFluxOp (fun k ↦ sys.A k x.1)
          ((M.cell (M.intLeftCell e)).normal (M.intLeftFacet e)) *ᵥ (ψHat (Sum.inl e)).1 x) +
          oneFieldAbsStab M sys (M.intLeftCell e) (M.intLeftFacet e) x.1 *ᵥ
          (evalPolyVec (ψ (M.intLeftCell e)) x.1 - (ψHat (Sum.inl e)).1 x)) +
        (-(normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell (M.intRightCell e)).normal
          (M.intRightFacet e)) *ᵥ (ψHat (Sum.inl e)).1 x) + oneFieldAbsStab M sys
          (M.intRightCell e) (M.intRightFacet e) x.1 *ᵥ
          (evalPolyVec (ψ (M.intRightCell e)) x.1 - (ψHat (Sum.inl e)).1 x)))
        (δzHat (Sum.inl e)).1 := by rfl

/-- Boundary mortar adjoint flux pairing `⟨-A_n ψ̂ + |A_n|(ψ - ψ̂), δẑ⟩_e`. -/
def oneFieldAdjointBdryFlux (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : OneFieldFriedrichs d (Fin m)) (ψ : VolumeSpace M m) (ψHat : TraceProductSpace M m)
    (e : BdryMortar) (δzHat : TraceProductSpace M m) : ℝ :=
  M.mortarL2Inner (Sum.inr e) (fun x ↦ -(normalFluxOp (fun k ↦ sys.A k x.1)
      (M.mortarNormal (Sum.inr e)) *ᵥ (ψHat (Sum.inr e)).1 x) + oneFieldAbsStab M sys
      (M.bdryCell e) (M.bdryFacet e) x.1 *ᵥ (evalPolyVec (ψ (M.bdryCell e)) x.1 -
      (ψHat (Sum.inr e)).1 x)) (δzHat (Sum.inr e)).1

/-- Definitional equation for `oneFieldAdjointBdryFlux`. -/
theorem oneFieldAdjointBdryFlux_def (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : OneFieldFriedrichs d (Fin m)) (ψ : VolumeSpace M m) (ψHat : TraceProductSpace M m)
    (e : BdryMortar) (δzHat : TraceProductSpace M m) :
    oneFieldAdjointBdryFlux M sys ψ ψHat e δzHat =
      M.mortarL2Inner (Sum.inr e) (fun x ↦ -(normalFluxOp (fun k ↦ sys.A k x.1)
          (M.mortarNormal (Sum.inr e)) *ᵥ (ψHat (Sum.inr e)).1 x) + oneFieldAbsStab M sys
          (M.bdryCell e) (M.bdryFacet e) x.1 *ᵥ (evalPolyVec (ψ (M.bdryCell e)) x.1 -
          (ψHat (Sum.inr e)).1 x)) (δzHat (Sum.inr e)).1 := by rfl

private lemma oneFieldAdjointCellLHS_zero_right [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (K : Cell) (ψ : VolumeSpace M m) (ψHat : TraceProductSpace M m) :
    oneFieldAdjointCellLHS M sys K ψ ψHat 0 = 0 := by
  have hpd : ∀ k : Fin d,
      partialDeriv k (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : Fin m → ℝ)) = 0 :=
    fun k ↦ by ext x j; simp [partialDeriv_def]
  rw [oneFieldAdjointCellLHS_def]
  simp only [evalPolyVec_zero, Pi.zero_apply, Matrix.mulVec_zero, hpd, cellL2Inner_zero_right,
    Finset.sum_const_zero, cellFacetSumMortars_def, zero_add]
  exact Finset.sum_eq_zero fun f _ ↦ by
    simp only [show (fun _ ↦ (0 : Fin m → ℝ)) = 0 from rfl, M.mortarL2Inner_zero_right,
      Finset.sum_const_zero, add_zero]

private lemma oneFieldAdjointIntJump_zero_right (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : OneFieldFriedrichs d (Fin m)) (ψ : VolumeSpace M m) (ψHat : TraceProductSpace M m)
    (e : IntMortar) : oneFieldAdjointIntJump M sys ψ ψHat e 0 = 0 := by
  rw [oneFieldAdjointIntJump_def, Pi.zero_apply, Submodule.coe_zero, M.mortarL2Inner_zero_right]

private lemma oneFieldAdjointBdryFlux_zero_right (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : OneFieldFriedrichs d (Fin m)) (ψ : VolumeSpace M m) (ψHat : TraceProductSpace M m)
    (e : BdryMortar) : oneFieldAdjointBdryFlux M sys ψ ψHat e 0 = 0 := by
  rw [oneFieldAdjointBdryFlux_def, Pi.zero_apply, Submodule.coe_zero, M.mortarL2Inner_zero_right]

private lemma transpose_normalFlux_on_cell {M : MortarMesh d Cell IntMortar BdryMortar}
    {sys : OneFieldFriedrichs d (Fin m)} (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (K : Cell) (f : Fin (M.cell K).numFacets) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (M.cell K).closedSet) :
    (normalFluxOp (fun k ↦ sys.A k x) ((M.cell K).normal f))ᵀ =
      normalFluxOp (fun k ↦ sys.A k x) ((M.cell K).normal f) := by
  have hh := isHermitian_normalFluxOp (fun k ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact continuousOn_hermitian_of_ae (M.cell K) (hC1.cell_subset K)
      (hC1.continuousOn_comp K k) (sys.A_symm k) x hx) ((M.cell K).normal f)
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hh

private lemma transpose_absStab_eq (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : OneFieldFriedrichs d (Fin m)) (K : Cell) (f : Fin (M.cell K).numFacets)
    (x : EuclideanSpace ℝ (Fin d)) :
    (oneFieldAbsStab M sys K f x)ᵀ = oneFieldAbsStab M sys K f x := by
  exact (Matrix.conjTranspose_eq_transpose_of_trivial _).symm.trans (nonneg_iff_posSemidef.mp
    (by rw [oneFieldAbsStab_def]; exact CFC.abs_nonneg _)).isHermitian.eq

private lemma transpose_mulVec_dot {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₂) ℝ)
    (u : Fin m₂ → ℝ) (v : Fin m₁ → ℝ) : (A *ᵥ u) ⬝ᵥ v = (Aᵀ *ᵥ v) ⬝ᵥ u := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma symm_mulVec_dot {A : Matrix (Fin m) (Fin m) ℝ} (hA : Aᵀ = A)
    (u v : Fin m → ℝ) : (A *ᵥ u) ⬝ᵥ v = (A *ᵥ v) ⬝ᵥ u := by rw [transpose_mulVec_dot, hA]

private lemma adjoint_godunov_ptwise {An Tn : Matrix (Fin m) (Fin m) ℝ}
    (hAn : Anᵀ = An) (hTn : Tnᵀ = Tn) (z zHat w wHat : Fin m → ℝ) :
    -(An *ᵥ z) ⬝ᵥ w + oneFieldGodunovFlux An Tn z zHat ⬝ᵥ w -
        oneFieldGodunovFlux An Tn z zHat ⬝ᵥ wHat =
      (-(An *ᵥ wHat) + Tn *ᵥ (w - wHat)) ⬝ᵥ z -
        (-(An *ᵥ wHat) + Tn *ᵥ (w - wHat)) ⬝ᵥ zHat - (An *ᵥ wHat) ⬝ᵥ zHat := by
  have h1 := symm_mulVec_dot hAn z wHat; have h2 := symm_mulVec_dot hTn z w
  have h3 := symm_mulVec_dot hTn zHat w; have h4 := symm_mulVec_dot hTn z wHat
  have h5 := symm_mulVec_dot hTn zHat wHat
  simp only [oneFieldGodunovFlux_def, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
    neg_dotProduct]; linarith [h1, h2, h3, h4, h5]

private lemma partialDeriv_matMul_evalPolyVec_eq {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ r c, ContDiffOn ℝ 1 (fun x ↦ A x r c) U) {deg : ℕ} (u : PolyVec d deg m)
    (k : Fin d) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) :
    partialDeriv k (fun y ↦ A y *ᵥ evalPolyVec u y) x =
      partialDerivMat k A x *ᵥ evalPolyVec u x + A x *ᵥ partialDeriv k (evalPolyVec u) x := by
  have hAd : ∀ r c, DifferentiableAt ℝ (fun y ↦ A y r c) x := fun r c ↦
    ((hA r c).differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
  have hud : ∀ c, DifferentiableAt ℝ (fun y ↦ evalPolyVec u y c) x := fun c ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) c).differentiable.comp
      ((contDiff_evalPolyVec (n := 1) u).differentiable one_ne_zero)).differentiableAt
  have hfd : DifferentiableAt ℝ (fun y ↦ A y *ᵥ evalPolyVec u y) x :=
    differentiableAt_pi.mpr fun r ↦ by
      change DifferentiableAt ℝ (fun y ↦ ∑ c : Fin m, A y r c * evalPolyVec u y c) x
      exact DifferentiableAt.fun_sum fun c _ ↦ (hAd r c).mul (hud c)
  ext r
  have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) r).hasFDerivAt.comp
    x hfd.hasFDerivAt
  have hs : HasFDerivAt (fun y ↦ ∑ c, A y r c * evalPolyVec u y c)
      (∑ c, (A x r c • fderiv ℝ (fun y ↦ evalPolyVec u y c) x +
        evalPolyVec u x c • fderiv ℝ (fun y ↦ A y r c) x)) x :=
    HasFDerivAt.fun_sum fun c _ ↦ (hAd r c).hasFDerivAt.mul (hud c).hasFDerivAt
  have hc : fderiv ℝ (fun y ↦ A y *ᵥ evalPolyVec u y) x (EuclideanSpace.single k 1) r =
      ∑ c, (fderiv ℝ (fun y ↦ A y r c) x (EuclideanSpace.single k 1) * evalPolyVec u x c +
        A x r c * fderiv ℝ (fun y ↦ evalPolyVec u y c) x (EuclideanSpace.single k 1)) := by
    change ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) r)
      (fderiv ℝ (fun y ↦ A y *ᵥ evalPolyVec u y) x (EuclideanSpace.single k 1))) = _
    rw [← ContinuousLinearMap.comp_apply, ← hp.fderiv]
    change fderiv ℝ (fun y ↦ ∑ c, A y r c * evalPolyVec u y c) x (EuclideanSpace.single k 1) = _
    rw [hs.fderiv]
    simp only [FunLike.coe_sum, add_apply, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]; exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [partialDeriv_def, hc, Pi.add_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [partialDeriv_evalPolyVec, ← evalPolyVec_pderivPolyVec k u x c]
  dsimp only [partialDerivMat_def, partialDeriv_def]

private lemma adjoint_flux_mortar_integrable {M : MortarMesh d Cell IntMortar BdryMortar}
    {sys : OneFieldFriedrichs d (Fin m)} (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (K : Cell) (f : Fin (M.cell K).numFacets) (e : IntMortar ⊕ BdryMortar)
    (hsub : M.mortarGeom e ⊆ (M.cell K).facet f)
    (ψK : PolyVec d (M.cellDeg K) m) (ψHat : M.TraceSpace e m)
    {v : EuclideanSpace ℝ (Fin d) → Fin m → ℝ} (hv : ContinuousOn v (M.cell K).closedSet) :
    Integrable (fun x : M.mortarGeom e ↦ (-(normalFluxOp (fun k ↦ sys.A k x.1)
        ((M.cell K).normal f) *ᵥ ψHat.1 x) + oneFieldAbsStab M sys K f x.1 *ᵥ
        (evalPolyVec ψK x.1 - ψHat.1 x)) ⬝ᵥ v x.1) (μHE[d - 1].comap Subtype.val) := by
  obtain ⟨pψ, hpψ⟩ := (M.mem_traceSpace_iff).1 ψHat.2
  have hc : ContinuousOn (fun x ↦ -(normalFluxOp (fun k ↦ sys.A k x) ((M.cell K).normal f) *ᵥ
        evalPolyVec pψ x) + oneFieldAbsStab M sys K f x *ᵥ
        (evalPolyVec ψK x - evalPolyVec pψ x)) (M.cell K).closedSet :=
    (contOn_matMul (hC1.continuousOn_normalFlux K f) (contOn_evalPolyVec _ pψ)).neg.add
      (contOn_matMul (continuousOn_oneFieldAbsStab hC1 K f)
        ((contOn_evalPolyVec _ ψK).sub (contOn_evalPolyVec _ pψ)))
  exact (int_mortar_dot_cont M e K f hsub hc hv).congr (ae_of_all _ fun x ↦ by dsimp; rw [hpψ x])

private lemma adjoint_flux_mortar_integrable_trace {M : MortarMesh d Cell IntMortar BdryMortar}
    {sys : OneFieldFriedrichs d (Fin m)} (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (K : Cell) (f : Fin (M.cell K).numFacets) (e : IntMortar ⊕ BdryMortar)
    (hsub : M.mortarGeom e ⊆ (M.cell K).facet f)
    (ψK : PolyVec d (M.cellDeg K) m) (ψHat δzHat : M.TraceSpace e m) :
    Integrable (fun x : M.mortarGeom e ↦ (-(normalFluxOp (fun k ↦ sys.A k x.1)
        ((M.cell K).normal f) *ᵥ ψHat.1 x) + oneFieldAbsStab M sys K f x.1 *ᵥ
        (evalPolyVec ψK x.1 - ψHat.1 x)) ⬝ᵥ δzHat.1 x) (μHE[d - 1].comap Subtype.val) := by
  obtain ⟨pδ, hpδ⟩ := (M.mem_traceSpace_iff).1 δzHat.2
  exact (adjoint_flux_mortar_integrable hC1 K f e hsub ψK ψHat (contOn_evalPolyVec _ pδ)).congr
    (ae_of_all _ fun x ↦ by dsimp; rw [hpδ x])

private lemma mortarL2Inner_sub3 {M : MortarMesh d Cell IntMortar BdryMortar}
    {e : IntMortar ⊕ BdryMortar} {u₁ v₁ u₂ v₂ u₃ v₃ : M.mortarGeom e → Fin m → ℝ}
    (h₁ : Integrable (fun x ↦ u₁ x ⬝ᵥ v₁ x) (μHE[d - 1].comap Subtype.val))
    (h₂ : Integrable (fun x ↦ u₂ x ⬝ᵥ v₂ x) (μHE[d - 1].comap Subtype.val))
    (h₃ : Integrable (fun x ↦ u₃ x ⬝ᵥ v₃ x) (μHE[d - 1].comap Subtype.val)) :
    M.mortarL2Inner e u₁ v₁ - M.mortarL2Inner e u₂ v₂ - M.mortarL2Inner e u₃ v₃ =
      ∫ x : M.mortarGeom e, (u₁ x ⬝ᵥ v₁ x - u₂ x ⬝ᵥ v₂ x - u₃ x ⬝ᵥ v₃ x)
        ∂(μHE[d - 1].comap Subtype.val) := by
  have h₁₂ : Integrable (fun x ↦ u₁ x ⬝ᵥ v₁ x - u₂ x ⬝ᵥ v₂ x) _ := h₁.sub h₂
  simp only [MortarMesh.mortarL2Inner_def]; rw [← integral_sub h₁ h₂, ← integral_sub h₁₂ h₃]

private lemma oneField_cell_vol_ibp [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : OneFieldFriedrichs d (Fin m)}
    (hC1 : IsCellwiseC1On M sys.Ω sys.A) (K : Cell) (δzK ψK : PolyVec d (M.cellDeg K) m) :
    -∑ k : Fin d, cellL2Inner (M.cell K)
        (fun x ↦ sys.A k x *ᵥ evalPolyVec δzK x) (partialDeriv k (evalPolyVec ψK)) =
      ∑ k : Fin d, cellL2Inner (M.cell K) (evalPolyVec ψK)
        (partialDeriv k (fun x ↦ sys.A k x *ᵥ evalPolyVec δzK x)) -
      cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e) (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1)
          ((M.cell K).normal f) *ᵥ evalPolyVec δzK x.1) (fun x ↦ evalPolyVec ψK x.1))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e) (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1)
          ((M.cell K).normal f) *ᵥ evalPolyVec δzK x.1) (fun x ↦ evalPolyVec ψK x.1)) := by
  obtain ⟨U, hU, hKU, hA_U⟩ := (isCellwiseC1On_iff M sys.Ω sys.A).1 hC1 |>.2 K
  have hibp_k : ∀ k : Fin d,
      cellL2Inner (M.cell K) (fun x ↦ sys.A k x *ᵥ evalPolyVec δzK x)
          (partialDeriv k (evalPolyVec ψK)) + cellL2Inner (M.cell K) (evalPolyVec ψK)
          (partialDeriv k (fun x ↦ sys.A k x *ᵥ evalPolyVec δzK x)) =
        ∑ f : Fin (M.cell K).numFacets, (M.cell K).normal f k * ∫ x in (M.cell K).facet f,
          (sys.A k x *ᵥ evalPolyVec δzK x) ⬝ᵥ evalPolyVec ψK x ∂μHE[d - 1] := fun k ↦ by
    have hmat := cell_ibp_matrix (M.cell K) hU hKU (hA_U k)
      (contDiff_evalPolyVec (n := 1) δzK).contDiffOn (contDiff_evalPolyVec (n := 1) ψK).contDiffOn k
    have hpm : ContinuousOn (partialDerivMat k (sys.A k)) (M.cell K).closedSet :=
      continuousOn_pi.2 fun r ↦ continuousOn_pi.2 fun c ↦
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).continuous.comp_continuousOn
          (((hA_U k r c).continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr
            fun x hx ↦ (fderivWithin_of_isOpen hU hx).symm)).mono hKU
    have hint₁ := (M.cell K).integrableOn_openSet_of_continuousOn <|
      contOn_dot (contOn_matMul hpm (contOn_evalPolyVec _ δzK)) (contOn_evalPolyVec _ ψK)
    have hpd : ContinuousOn (fun x ↦ sys.A k x *ᵥ partialDeriv k (evalPolyVec δzK) x)
        (M.cell K).closedSet := by
      simp_rw [partialDeriv_evalPolyVec]
      exact contOn_matMul (hC1.continuousOn_comp K k) (contOn_evalPolyVec _ _)
    have hint₂ := (M.cell K).integrableOn_openSet_of_continuousOn
      (contOn_dot hpd (contOn_evalPolyVec _ ψK))
    have hcomb : cellL2Inner (M.cell K) (fun x ↦ partialDerivMat k (sys.A k) x *ᵥ
          evalPolyVec δzK x) (evalPolyVec ψK) + cellL2Inner (M.cell K) (fun x ↦ sys.A k x *ᵥ
          partialDeriv k (evalPolyVec δzK) x) (evalPolyVec ψK) = cellL2Inner (M.cell K)
          (evalPolyVec ψK) (partialDeriv k (fun x ↦ sys.A k x *ᵥ evalPolyVec δzK x)) := by
      rw [cellL2Inner_def, cellL2Inner_def, ← integral_add hint₁ hint₂,
        cellL2Inner_comm (M.cell K) (evalPolyVec ψK), cellL2Inner_def]
      refine setIntegral_congr_fun (M.cell K).isOpen_openSet.measurableSet fun x hx ↦ ?_
      rw [partialDeriv_matMul_evalPolyVec_eq hU (hA_U k) δzK k
        (hKU ((M.cell K).openSet_subset_closedSet hx)), add_dotProduct]
    linarith [hmat, hcomb]
  have hsum := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦ hibp_k k
  rw [Finset.sum_add_distrib, Finset.sum_comm] at hsum
  have hfac : ∀ f : Fin (M.cell K).numFacets,
      (∑ k : Fin d, (M.cell K).normal f k * ∫ x in (M.cell K).facet f,
          (sys.A k x *ᵥ evalPolyVec δzK x) ⬝ᵥ evalPolyVec ψK x ∂μHE[d - 1]) =
        ∫ x in (M.cell K).facet f, (normalFluxOp (fun k ↦ sys.A k x) ((M.cell K).normal f) *ᵥ
          evalPolyVec δzK x) ⬝ᵥ evalPolyVec ψK x ∂μHE[d - 1] := fun f ↦ by
    have hint_f : ∀ k : Fin d, IntegrableOn (fun x ↦ (M.cell K).normal f k *
        ((sys.A k x *ᵥ evalPolyVec δzK x) ⬝ᵥ evalPolyVec ψK x)) ((M.cell K).facet f) μHE[d - 1] :=
      fun k ↦ ((M.cell K).integrableOn_facet_of_continuousOn (contOn_dot
        (contOn_matMul (hC1.continuousOn_comp K k) (contOn_evalPolyVec _ δzK))
        (contOn_evalPolyVec _ ψK)) f).const_mul _
    simp_rw [← integral_const_mul]; rw [← integral_finsetSum _ fun k _ ↦ hint_f k]
    refine setIntegral_congr_fun ((M.cell K).measurableSet_facet f) fun x _ ↦ ?_
    simp [normalFluxOp_def, Matrix.sum_mulVec, Matrix.smul_mulVec, sum_dotProduct,
      smul_dotProduct, smul_eq_mul]
  simp_rw [hfac] at hsum
  rw [cell_facet_l2Inner_eq_sum_mortars M K (hC1.continuousOn_normalFlux K) δzK ψK] at hsum
  linarith [hsum]

private lemma oneField_cell_adjoint_ibp [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : OneFieldFriedrichs d (Fin m)}
    (hC1 : IsCellwiseC1On M sys.Ω sys.A) (K : Cell) (δzK : PolyVec d (M.cellDeg K) m)
    (δzHat : TraceProductSpace M m) (ψ : VolumeSpace M m) (ψHat : TraceProductSpace M m) :
    oneFieldLocalLHS M sys (oneFieldAbsStab M sys) K δzK δzHat (ψ K) - cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e) (fun x ↦ oneFieldGodunovFlux (normalFluxOp
          (fun k ↦ sys.A k x.1) ((M.cell K).normal f)) (oneFieldAbsStab M sys K f x.1)
          (evalPolyVec δzK x.1) ((δzHat (Sum.inl e)).1 x)) (ψHat (Sum.inl e)).1)
        (fun f e ↦ M.mortarL2Inner (Sum.inr e) (fun x ↦ oneFieldGodunovFlux (normalFluxOp
          (fun k ↦ sys.A k x.1) ((M.cell K).normal f)) (oneFieldAbsStab M sys K f x.1)
          (evalPolyVec δzK x.1) ((δzHat (Sum.inr e)).1 x)) (ψHat (Sum.inr e)).1) =
    oneFieldAdjointCellLHS M sys K ψ ψHat δzK - cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e) (fun x ↦ -(normalFluxOp (fun k ↦ sys.A k x.1)
          ((M.cell K).normal f) *ᵥ (ψHat (Sum.inl e)).1 x) + oneFieldAbsStab M sys K f x.1 *ᵥ
          (evalPolyVec (ψ K) x.1 - (ψHat (Sum.inl e)).1 x)) (δzHat (Sum.inl e)).1)
        (fun f e ↦ M.mortarL2Inner (Sum.inr e) (fun x ↦ -(normalFluxOp (fun k ↦ sys.A k x.1)
          ((M.cell K).normal f) *ᵥ (ψHat (Sum.inr e)).1 x) + oneFieldAbsStab M sys K f x.1 *ᵥ
          (evalPolyVec (ψ K) x.1 - (ψHat (Sum.inr e)).1 x)) (δzHat (Sum.inr e)).1) -
      cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e) (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1)
          ((M.cell K).normal f) *ᵥ (ψHat (Sum.inl e)).1 x) (δzHat (Sum.inl e)).1)
        (fun f e ↦ M.mortarL2Inner (Sum.inr e) (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1)
          ((M.cell K).normal f) *ᵥ (ψHat (Sum.inr e)).1 x) (δzHat (Sum.inr e)).1) := by
  have hvol_ibp := oneField_cell_vol_ibp hC1 K δzK (ψ K)
  have hG_eq : cellL2Inner (M.cell K) (fun x ↦ sys.G x *ᵥ evalPolyVec δzK x) (evalPolyVec (ψ K)) =
      cellL2Inner (M.cell K) (fun x ↦ (sys.G x)ᵀ *ᵥ evalPolyVec (ψ K) x) (evalPolyVec δzK) := by
    rw [cellL2Inner_def, cellL2Inner_def]
    exact setIntegral_congr_fun (M.cell K).isOpen_openSet.measurableSet fun x _ ↦
      transpose_mulVec_dot (sys.G x) (evalPolyVec δzK x) (evalPolyVec (ψ K) x)
  let An f x := normalFluxOp (fun k ↦ sys.A k x) ((M.cell K).normal f)
  let C (G : Fin (M.cell K).numFacets → IntMortar ⊕ BdryMortar → ℝ) :=
    cellFacetSumMortars M K (fun f e ↦ G f (Sum.inl e)) (fun f e ↦ G f (Sum.inr e))
  let L₁ f (e : IntMortar ⊕ BdryMortar) :=
    M.mortarL2Inner e (fun x ↦ An f x.1 *ᵥ evalPolyVec δzK x.1) (fun x ↦ evalPolyVec (ψ K) x.1)
  let L₂ f (e : IntMortar ⊕ BdryMortar) := M.mortarL2Inner e (fun x ↦ oneFieldGodunovFlux
    (An f x.1) (oneFieldAbsStab M sys K f x.1) (evalPolyVec δzK x.1) ((δzHat e).1 x))
    (fun x ↦ evalPolyVec (ψ K) x.1)
  let L₃ f (e : IntMortar ⊕ BdryMortar) := M.mortarL2Inner e (fun x ↦ oneFieldGodunovFlux
    (An f x.1) (oneFieldAbsStab M sys K f x.1) (evalPolyVec δzK x.1) ((δzHat e).1 x)) (ψHat e).1
  let R₁ f (e : IntMortar ⊕ BdryMortar) := M.mortarL2Inner e (fun x ↦ -(An f x.1 *ᵥ (ψHat e).1 x) +
    oneFieldAbsStab M sys K f x.1 *ᵥ (evalPolyVec (ψ K) x.1 - (ψHat e).1 x))
    (fun x ↦ evalPolyVec δzK x.1)
  let R₂ f (e : IntMortar ⊕ BdryMortar) := M.mortarL2Inner e (fun x ↦ -(An f x.1 *ᵥ (ψHat e).1 x) +
    oneFieldAbsStab M sys K f x.1 *ᵥ (evalPolyVec (ψ K) x.1 - (ψHat e).1 x)) (δzHat e).1
  let R₃ f (e : IntMortar ⊕ BdryMortar) :=
    M.mortarL2Inner e (fun x ↦ An f x.1 *ᵥ (ψHat e).1 x) (δzHat e).1
  have hcomb : C L₂ - C L₃ - C L₁ = C R₁ - C R₂ - C R₃ := by
    simp only [C]; rw [← cellFacetSumMortars_sub, ← cellFacetSumMortars_sub,
      ← cellFacetSumMortars_sub, ← cellFacetSumMortars_sub]
    refine cellFacetSumMortars_eq_of_mortar M K (fun f e ↦ L₂ f e - L₃ f e - L₁ f e)
      (fun f e ↦ R₁ f e - R₂ f e - R₃ f e) fun f e hsub ↦ ?_
    have hAn := hC1.continuousOn_normalFlux K f; have hSt := continuousOn_oneFieldAbsStab hC1 K f
    have hψK := contOn_evalPolyVec (M.cell K).closedSet (ψ K)
    have hδzK := contOn_evalPolyVec (M.cell K).closedSet δzK
    dsimp only [L₁, L₂, L₃, R₁, R₂, R₃, An]
    rw [mortarL2Inner_sub3 (int_mortar_godunov M e K f hsub hAn hSt δzK (δzHat e) hψK)
        (int_mortar_godunov_trace M e K f hsub hAn hSt δzK (δzHat e) (ψHat e))
        (int_mortar_dot_cont M e K f hsub (contOn_matMul hAn hδzK) hψK),
      mortarL2Inner_sub3 (adjoint_flux_mortar_integrable hC1 K f e hsub (ψ K) (ψHat e) hδzK)
        (adjoint_flux_mortar_integrable_trace hC1 K f e hsub (ψ K) (ψHat e) (δzHat e))
        (int_mortar_matMul_trace M e K f hsub hAn (ψHat e) (δzHat e))]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    have hpt := adjoint_godunov_ptwise
      (transpose_normalFlux_on_cell hC1 K f ((M.cell K).facet_subset_closedSet f (hsub x.2)))
      (transpose_absStab_eq M sys K f x.1) (evalPolyVec δzK x.1) ((δzHat e).1 x)
      (evalPolyVec (ψ K) x.1) ((ψHat e).1 x)
    simp only [neg_dotProduct] at hpt; linarith [hpt]
  have hL2 : oneFieldLocalTracePairing M sys (oneFieldAbsStab M sys) K δzK δzHat (ψ K) = C L₂ :=
    oneFieldLocalTracePairing_def _ _ _ _ _ _ _
  dsimp only [C, L₁, L₃, R₂, R₃, An] at hcomb hL2
  simp only [oneFieldLocalLHS_def, oneFieldAdjointCellLHS_def]
  linarith [hvol_ibp, hG_eq, hcomb, hL2]

/-- **Exact integration-by-parts decomposition** of the primal one-field HDG bilinear form:
`oneFieldPrimalBilin M sys M_bdry hC1 hM_cont (δz, δzHat) (ψ, ψHat)` equals the sum of the
repaired elementwise adjoint equations minus the interior mortar adjoint jump and boundary adjoint
flux, plus the boundary adjoint pairing `⟨(1 / 2)(-A_n + M_bdry)ᵀ ψ̂, δẑ⟩_{E_h^∂}`. -/
theorem oneFieldPrimalBilin_eq_ibp [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (hM_cont : ∀ e, ContinuousOn (M_bdry e) (M.cell (M.bdryCell e)).closedSet)
    (δz ψ : VolumeSpace M m) (δzHat ψHat : TraceProductSpace M m) :
    oneFieldPrimalBilin M sys M_bdry hC1 hM_cont (δz, δzHat) (ψ, ψHat) =
      (∑ K : Cell, oneFieldAdjointCellLHS M sys K ψ ψHat (δz K)) -
        (∑ e : IntMortar, oneFieldAdjointIntJump M sys ψ ψHat e δzHat) -
        (∑ e : BdryMortar, oneFieldAdjointBdryFlux M sys ψ ψHat e δzHat) +
        ∑ e : BdryMortar, M.mortarL2Inner (Sum.inr e) (fun x ↦ ((1 / 2 : ℝ) •
          (-normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) + M_bdry e x.1))ᵀ *ᵥ
          (ψHat (Sum.inr e)).1 x) (δzHat (Sum.inr e)).1 := by
  let godCell K f (e : IntMortar ⊕ BdryMortar) := M.mortarL2Inner e (fun x ↦ oneFieldGodunovFlux
    (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f)) (oneFieldAbsStab M sys K f x.1)
    (evalPolyVec (δz K) x.1) ((δzHat e).1 x)) (ψHat e).1
  let adjCell K f (e : IntMortar ⊕ BdryMortar) := M.mortarL2Inner e (fun x ↦ -(normalFluxOp
    (fun k ↦ sys.A k x.1) ((M.cell K).normal f) *ᵥ (ψHat e).1 x) + oneFieldAbsStab M sys K f x.1
    *ᵥ (evalPolyVec (ψ K) x.1 - (ψHat e).1 x)) (δzHat e).1
  let anCell K f (e : IntMortar ⊕ BdryMortar) := M.mortarL2Inner e (fun x ↦
    normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) *ᵥ (ψHat e).1 x) (δzHat e).1
  have hFlux_regroup :
      (∑ e : IntMortar, oneFieldIntFluxJump M sys δz δzHat e (ψHat (Sum.inl e))) +
      (∑ e : BdryMortar, oneFieldBdryFlux M sys δz δzHat e (ψHat (Sum.inr e))) =
      ∑ K : Cell, cellFacetSumMortars M K
        (fun f e ↦ godCell K f (Sum.inl e)) (fun f e ↦ godCell K f (Sum.inr e)) := by
    simp_rw [oneFieldIntFluxJump_def, oneFieldBdryFlux_def]
    rw [sum_cellFacetSumMortars_eq]; congr 1
    refine Finset.sum_congr rfl fun e _ ↦ mortarL2Inner_add_left_of_int M (Sum.inl e)
      (int_mortar_godunov_trace M (Sum.inl e) _ _ (M.intGeom_subset_left e)
        (hC1.continuousOn_normalFlux _ _) (continuousOn_oneFieldAbsStab hC1 _ _) _ _ _)
      (int_mortar_godunov_trace M (Sum.inl e) _ _ (M.intGeom_subset_right e)
        (hC1.continuousOn_normalFlux _ _) (continuousOn_oneFieldAbsStab hC1 _ _) _ _ _)
  have hAdj_regroup :
      ∑ K : Cell, cellFacetSumMortars M K
        (fun f e ↦ adjCell K f (Sum.inl e)) (fun f e ↦ adjCell K f (Sum.inr e)) =
      (∑ e : IntMortar, oneFieldAdjointIntJump M sys ψ ψHat e δzHat) +
      (∑ e : BdryMortar, oneFieldAdjointBdryFlux M sys ψ ψHat e δzHat) := by
    rw [sum_cellFacetSumMortars_eq]
    simp_rw [oneFieldAdjointIntJump_def, oneFieldAdjointBdryFlux_def]; congr 1
    refine Finset.sum_congr rfl fun e _ ↦ (mortarL2Inner_add_left_of_int M (Sum.inl e)
      (adjoint_flux_mortar_integrable_trace hC1 _ _ (Sum.inl e) (M.intGeom_subset_left e) _ _ _)
      (adjoint_flux_mortar_integrable_trace hC1 _ _ (Sum.inl e) (M.intGeom_subset_right e)
        _ _ _)).symm
  have hAn_hat :
      ∑ K : Cell, cellFacetSumMortars M K
        (fun f e ↦ anCell K f (Sum.inl e)) (fun f e ↦ anCell K f (Sum.inr e)) =
      ∑ e : BdryMortar, M.mortarL2Inner (Sum.inr e) (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1)
        (M.mortarNormal (Sum.inr e)) *ᵥ (ψHat (Sum.inr e)).1 x) (δzHat (Sum.inr e)).1 := by
    rw [sum_cellFacetSumMortars_eq]
    have h0 : ∀ e : IntMortar, anCell (M.intLeftCell e) (M.intLeftFacet e) (Sum.inl e) +
        anCell (M.intRightCell e) (M.intRightFacet e) (Sum.inl e) = 0 := fun e ↦ by
      have hneg : (fun x : M.mortarGeom (Sum.inl e) ↦ normalFluxOp (fun k ↦ sys.A k x.1)
            ((M.cell (M.intRightCell e)).normal (M.intRightFacet e)) *ᵥ (ψHat (Sum.inl e)).1 x) =
          -(fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1)
            ((M.cell (M.intLeftCell e)).normal (M.intLeftFacet e)) *ᵥ (ψHat (Sum.inl e)).1 x) :=
        funext fun x ↦ by
          change normalFluxOp _ _ *ᵥ _ = -(normalFluxOp _ _ *ᵥ _)
          rw [M.intNormal_opp e, WithLp.ofLp_neg, normalFluxOp_neg, Matrix.neg_mulVec]
      dsimp only [anCell]; rw [hneg, mortarL2Inner_neg_left, add_neg_cancel]
    rw [Finset.sum_congr rfl fun e _ ↦ h0 e, Finset.sum_const_zero, zero_add]; rfl
  have hBdry :
      -(∑ e : BdryMortar, M.mortarL2Inner (Sum.inr e) (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1)
          (M.mortarNormal (Sum.inr e)) *ᵥ (ψHat (Sum.inr e)).1 x) (δzHat (Sum.inr e)).1) +
        ∑ e : BdryMortar, M.mortarL2Inner (Sum.inr e) (fun x ↦ ((1 / 2 : ℝ) •
            (normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) +
              M_bdry e x.1)) *ᵥ (δzHat (Sum.inr e)).1 x) (ψHat (Sum.inr e)).1 =
      ∑ e : BdryMortar, M.mortarL2Inner (Sum.inr e) (fun x ↦ ((1 / 2 : ℝ) •
          (-normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) +
            M_bdry e x.1))ᵀ *ᵥ (ψHat (Sum.inr e)).1 x) (δzHat (Sum.inr e)).1 := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hi₁ : Integrable (fun x : M.mortarGeom (Sum.inr e) ↦ -(normalFluxOp (fun k ↦ sys.A k x.1)
        (M.mortarNormal (Sum.inr e)) *ᵥ (ψHat (Sum.inr e)).1 x ⬝ᵥ (δzHat (Sum.inr e)).1 x))
        (μHE[d - 1].comap Subtype.val) :=
      (int_mortar_matMul_trace M (Sum.inr e) (M.bdryCell e) (M.bdryFacet e)
        (M.bdryGeom_subset e) (hC1.continuousOn_normalFlux _ _) (ψHat (Sum.inr e))
        (δzHat (Sum.inr e))).neg
    have hc : ContinuousOn (fun x ↦ (1 / 2 : ℝ) •
        (normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal (Sum.inr e)) + M_bdry e x))
        (M.cell (M.bdryCell e)).closedSet :=
      ((hC1.continuousOn_normalFlux _ _).add (hM_cont e)).const_smul (1 / 2 : ℝ)
    have hi₂ := int_mortar_matMul_trace M (Sum.inr e) (M.bdryCell e) (M.bdryFacet e)
      (M.bdryGeom_subset e) hc (δzHat (Sum.inr e)) (ψHat (Sum.inr e))
    rw [MortarMesh.mortarL2Inner_def, MortarMesh.mortarL2Inner_def, MortarMesh.mortarL2Inner_def,
      ← integral_neg, ← integral_add hi₁ hi₂]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    have hAn_sym : (normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)))ᵀ =
        normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) :=
      transpose_normalFlux_on_cell hC1 (M.bdryCell e) (M.bdryFacet e)
        ((M.cell (M.bdryCell e)).facet_subset_closedSet (M.bdryFacet e) (M.bdryGeom_subset e x.2))
    conv_lhs => rhs; rw [transpose_mulVec_dot]
    simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_neg, hAn_sym,
      Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec, smul_dotProduct, add_dotProduct,
      neg_dotProduct, smul_eq_mul]; ring
  have hcell_sum := Finset.sum_congr rfl fun K (_ : K ∈ Finset.univ) ↦
    oneField_cell_adjoint_ibp hC1 K (δz K) δzHat ψ ψHat
  simp only [Finset.sum_sub_distrib] at hcell_sum
  rw [oneFieldPrimalBilin_apply]
  linarith [hcell_sum, hFlux_regroup, hAdj_regroup, hAn_hat, hBdry]

end ExactIBP

/-! ### 3. Adjoint Variational Equivalence and Source Discrepancy Counterexamples -/

section VariationalAndErrata

variable {d m : ℕ} {Cell IntMortar BdryMortar : Type*}

private lemma traceSingle_ne [DecidableEq IntMortar] [DecidableEq BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {s₁ s₂ : IntMortar ⊕ BdryMortar}
    (h : s₂ ≠ s₁) (u : M.TraceSpace s₁ m) :
    (Pi.single s₁ u : TraceProductSpace M m) s₂ = 0 :=
  Pi.single_eq_of_ne (M := fun s ↦ M.TraceSpace s m) h u

/-- **Adjoint variational equivalence** (`eq:Fds_one_ad_hdg`):
`oneFieldPrimalBilin M sys M_bdry hC1 hM_cont δz (ψ, ψHat) = rhs δz` for all `δz` if and only
if the elementwise local adjoint equation (`oneFieldAdjointCellLHS`), the interior adjoint flux-jump
equation (`oneFieldAdjointIntJump`), and the boundary adjoint flux equation
(`oneFieldAdjointBdryFlux` with `⟨(1 / 2)(-A_n + M_bdry)ᵀ ψ̂, δẑ⟩_{E_h^∂}`) hold (`rhs` encodes
`(-δJ/δz, -δJ/δẑ)`). -/
theorem oneFieldAdjointBilin_iff_equations [Fintype Cell] [Fintype IntMortar]
    [Fintype BdryMortar] [DecidableEq Cell] [DecidableEq IntMortar] [DecidableEq BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (hM_cont : ∀ e, ContinuousOn (M_bdry e) (M.cell (M.bdryCell e)).closedSet)
    (rhs : Module.Dual ℝ (oneFieldPrimalSpace M m))
    (ψ : VolumeSpace M m) (ψHat : TraceProductSpace M m) :
    (∀ δz : oneFieldPrimalSpace M m,
      oneFieldPrimalBilin M sys M_bdry hC1 hM_cont δz (ψ, ψHat) = rhs δz) ↔
      (∀ (K : Cell) (δzK : PolyVec d (M.cellDeg K) m),
        oneFieldAdjointCellLHS M sys K ψ ψHat δzK = rhs (Pi.single K δzK, 0)) ∧
      (∀ (e : IntMortar) (δzHat : M.TraceSpace (Sum.inl e) m),
        oneFieldAdjointIntJump M sys ψ ψHat e (Pi.single (Sum.inl e) δzHat) =
          -rhs (0, Pi.single (Sum.inl e) δzHat)) ∧
      (∀ (e : BdryMortar) (δzHat : M.TraceSpace (Sum.inr e) m),
        oneFieldAdjointBdryFlux M sys ψ ψHat e (Pi.single (Sum.inr e) δzHat) =
          M.mortarL2Inner (Sum.inr e) (fun x ↦ ((1 / 2 : ℝ) •
              (-normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) +
                M_bdry e x.1))ᵀ *ᵥ (ψHat (Sum.inr e)).1 x) δzHat.1 -
            rhs (0, Pi.single (Sum.inr e) δzHat)) := by
  constructor
  · intro h; refine ⟨?_, ?_, ?_⟩
    · intro K δzK
      have hδ := h (Pi.single K δzK, 0); rw [oneFieldPrimalBilin_eq_ibp] at hδ
      simp only [Pi.zero_apply, oneFieldAdjointIntJump_zero_right,
        oneFieldAdjointBdryFlux_zero_right, Submodule.coe_zero, M.mortarL2Inner_zero_right,
        Finset.sum_const_zero, sub_zero, add_zero] at hδ
      rwa [Finset.sum_eq_single K (fun _ _ hne ↦ by
        rw [Pi.single_eq_of_ne hne, oneFieldAdjointCellLHS_zero_right]) (by simp),
        Pi.single_eq_same] at hδ
    · intro e δzHat
      have hδ := h (0, Pi.single (Sum.inl e) δzHat); rw [oneFieldPrimalBilin_eq_ibp] at hδ
      have hB : ∀ e' : BdryMortar, (Pi.single (Sum.inl e) δzHat : TraceProductSpace M m)
          (Sum.inr e') = 0 := fun _ ↦ traceSingle_ne (by simp) δzHat
      simp only [Pi.zero_apply, oneFieldAdjointCellLHS_zero_right, hB, oneFieldAdjointBdryFlux_def,
        Submodule.coe_zero, M.mortarL2Inner_zero_right, Finset.sum_const_zero, zero_sub, sub_zero,
        add_zero] at hδ
      rw [Finset.sum_eq_single e (fun _ _ hne ↦ by
        rw [oneFieldAdjointIntJump_def, traceSingle_ne (mt Sum.inl.inj hne) δzHat,
          Submodule.coe_zero, M.mortarL2Inner_zero_right]) (by simp)] at hδ; linarith
    · intro e δzHat
      have hδ := h (0, Pi.single (Sum.inr e) δzHat); rw [oneFieldPrimalBilin_eq_ibp] at hδ
      have hI : ∀ e' : IntMortar, (Pi.single (Sum.inr e) δzHat : TraceProductSpace M m)
          (Sum.inl e') = 0 := fun _ ↦ traceSingle_ne (by simp) δzHat
      simp only [Pi.zero_apply, oneFieldAdjointCellLHS_zero_right, hI, oneFieldAdjointIntJump_def,
        Submodule.coe_zero, M.mortarL2Inner_zero_right, Finset.sum_const_zero, sub_zero,
        zero_sub] at hδ
      rw [Finset.sum_eq_single e (fun _ _ hne ↦ by
          rw [oneFieldAdjointBdryFlux_def, traceSingle_ne (mt Sum.inr.inj hne) δzHat,
            Submodule.coe_zero, M.mortarL2Inner_zero_right]) (by simp),
        Finset.sum_eq_single e (fun _ _ hne ↦ by
          rw [traceSingle_ne (mt Sum.inr.inj hne) δzHat, Submodule.coe_zero,
            M.mortarL2Inner_zero_right]) (by simp), Pi.single_eq_same] at hδ; linarith
  · rintro ⟨hloc, hint, hbdry⟩ ⟨δz, δzHat⟩
    rw [oneFieldPrimalBilin_eq_ibp]
    have hint' : ∀ e : IntMortar, oneFieldAdjointIntJump M sys ψ ψHat e δzHat =
        -rhs (0, Pi.single (Sum.inl e) (δzHat (Sum.inl e))) := fun e ↦ by
      simpa only [oneFieldAdjointIntJump_def, Pi.single_eq_same] using hint e (δzHat (Sum.inl e))
    have hbdry' : ∀ e : BdryMortar, oneFieldAdjointBdryFlux M sys ψ ψHat e δzHat =
        M.mortarL2Inner (Sum.inr e) (fun x ↦ ((1 / 2 : ℝ) • (-normalFluxOp (fun k ↦ sys.A k x.1)
          (M.mortarNormal (Sum.inr e)) + M_bdry e x.1))ᵀ *ᵥ (ψHat (Sum.inr e)).1 x)
          (δzHat (Sum.inr e)).1 - rhs (0, Pi.single (Sum.inr e) (δzHat (Sum.inr e))) :=
      fun e ↦ by
        simpa only [oneFieldAdjointBdryFlux_def, Pi.single_eq_same] using
          hbdry e (δzHat (Sum.inr e))
    have hsplit : (δz, δzHat) =
        (∑ K : Cell, (Pi.single K (δz K), (0 : TraceProductSpace M m))) +
        (∑ e : IntMortar, ((0 : VolumeSpace M m), Pi.single (Sum.inl e) (δzHat (Sum.inl e)))) +
        (∑ e : BdryMortar, ((0 : VolumeSpace M m), Pi.single (Sum.inr e) (δzHat (Sum.inr e)))) := by
      refine Prod.ext (funext fun K ↦ ?_) (funext fun s ↦ ?_) <;>
        simp only [Prod.fst_add, Prod.fst_sum, Prod.snd_add, Prod.snd_sum, Pi.add_apply,
          Pi.zero_apply, Finset.sum_apply, Finset.sum_const_zero, add_zero, zero_add]
      · rw [Finset.sum_eq_single K (fun _ _ h ↦ Pi.single_eq_of_ne
          (M := fun K'' ↦ PolyVec d (M.cellDeg K'') m) h.symm _) (by simp), Pi.single_eq_same]
      · rcases s with e | e
        · rw [Finset.sum_eq_single e (fun _ _ h ↦ traceSingle_ne (mt Sum.inl.inj h.symm) _)
            (by simp), Pi.single_eq_same, Finset.sum_eq_zero fun _ _ ↦ traceSingle_ne (by simp) _,
            add_zero]
        · rw [Finset.sum_eq_zero fun _ _ ↦ traceSingle_ne (by simp) _, zero_add,
            Finset.sum_eq_single e (fun _ _ h ↦ traceSingle_ne (mt Sum.inr.inj h.symm) _) (by simp),
            Pi.single_eq_same]
    have hrhs : rhs (δz, δzHat) = (∑ K : Cell, rhs (Pi.single K (δz K), 0)) +
        (∑ e : IntMortar, rhs (0, Pi.single (Sum.inl e) (δzHat (Sum.inl e)))) +
        (∑ e : BdryMortar, rhs (0, Pi.single (Sum.inr e) (δzHat (Sum.inr e)))) := by
      nth_rw 1 [hsplit]; simp only [map_add, map_sum]
    rw [Finset.sum_congr rfl fun K _ ↦ hloc K (δz K), Finset.sum_congr rfl fun e _ ↦ hint' e,
      Finset.sum_congr rfl fun e _ ↦ hbdry' e, Finset.sum_neg_distrib, Finset.sum_sub_distrib, hrhs]
    ring

/-- Literal printed element-level adjoint left-hand side (`eq:Fds_one_ad_hdg_local`, line 18) with
a minus sign before the volume derivative sum. -/
def oneFieldAdjointCellLHSLiteral [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m)) (K : Cell)
    (ψ : VolumeSpace M m) (ψHat : TraceProductSpace M m) (δzK : PolyVec d (M.cellDeg K) m) : ℝ :=
  -∑ k : Fin d, cellL2Inner (M.cell K) (evalPolyVec (ψ K))
      (partialDeriv k (fun x ↦ sys.A k x *ᵥ evalPolyVec δzK x)) +
    cellL2Inner (M.cell K) (fun x ↦ (sys.G x)ᵀ *ᵥ evalPolyVec (ψ K) x) (evalPolyVec δzK) +
    cellFacetSumMortars M K
      (fun f e ↦ M.mortarL2Inner (Sum.inl e) (fun x ↦ -(normalFluxOp (fun k ↦ sys.A k x.1)
        ((M.cell K).normal f) *ᵥ (ψHat (Sum.inl e)).1 x) + oneFieldAbsStab M sys K f x.1 *ᵥ
        (evalPolyVec (ψ K) x.1 - (ψHat (Sum.inl e)).1 x)) (fun x ↦ evalPolyVec δzK x.1))
      (fun f e ↦ M.mortarL2Inner (Sum.inr e) (fun x ↦ -(normalFluxOp (fun k ↦ sys.A k x.1)
        ((M.cell K).normal f) *ᵥ (ψHat (Sum.inr e)).1 x) + oneFieldAbsStab M sys K f x.1 *ᵥ
        (evalPolyVec (ψ K) x.1 - (ψHat (Sum.inr e)).1 x)) (fun x ↦ evalPolyVec δzK x.1))

/-- Definitional equation for `oneFieldAdjointCellLHSLiteral`. -/
theorem oneFieldAdjointCellLHSLiteral_def [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m)) (K : Cell)
    (ψ : VolumeSpace M m) (ψHat : TraceProductSpace M m) (δzK : PolyVec d (M.cellDeg K) m) :
    oneFieldAdjointCellLHSLiteral M sys K ψ ψHat δzK =
      -∑ k : Fin d, cellL2Inner (M.cell K) (evalPolyVec (ψ K))
          (partialDeriv k (fun x ↦ sys.A k x *ᵥ evalPolyVec δzK x)) +
        cellL2Inner (M.cell K) (fun x ↦ (sys.G x)ᵀ *ᵥ evalPolyVec (ψ K) x) (evalPolyVec δzK) +
        cellFacetSumMortars M K
          (fun f e ↦ M.mortarL2Inner (Sum.inl e) (fun x ↦ -(normalFluxOp (fun k ↦ sys.A k x.1)
            ((M.cell K).normal f) *ᵥ (ψHat (Sum.inl e)).1 x) + oneFieldAbsStab M sys K f x.1 *ᵥ
            (evalPolyVec (ψ K) x.1 - (ψHat (Sum.inl e)).1 x)) (fun x ↦ evalPolyVec δzK x.1))
          (fun f e ↦ M.mortarL2Inner (Sum.inr e) (fun x ↦ -(normalFluxOp (fun k ↦ sys.A k x.1)
            ((M.cell K).normal f) *ᵥ (ψHat (Sum.inr e)).1 x) + oneFieldAbsStab M sys K f x.1 *ᵥ
            (evalPolyVec (ψ K) x.1 - (ψHat (Sum.inr e)).1 x)) (fun x ↦ evalPolyVec δzK x.1)) := by
  rfl

private def hpAdvectionSys : OneFieldFriedrichs 2 (Fin 1) :=
  advectionOneFieldSystem Set.univ (fun _ ↦ ![1, 0]) aestronglyMeasurable_const
    ⟨‖(![1, 0] : Fin 2 → ℝ)‖, ae_of_all _ fun _ ↦ le_rfl⟩ ⟨0, ae_of_all _ fun x ↦ by
      simp [show vecDiv (fun (_ : EuclideanSpace ℝ (Fin 2)) ↦ (![1, 0] : Fin 2 → ℝ)) x = 0 by
        simp [vecDiv_def]]⟩

private lemma hpNonconMesh_cellDeg0 : hpNonconMesh.cellDeg 0 = 2 := rfl
private lemma hpAdvectionSys_G (x : EuclideanSpace ℝ (Fin 2)) : hpAdvectionSys.G x = 0 := rfl
private lemma hpAdvectionSys_A0 (x : EuclideanSpace ℝ (Fin 2)) :
    hpAdvectionSys.A 0 x = (1 : Matrix (Fin 1) (Fin 1) ℝ) := one_smul _ _
private lemma hpAdvectionSys_A1 (x : EuclideanSpace ℝ (Fin 2)) : hpAdvectionSys.A 1 x = 0 :=
  zero_smul _ _

private lemma isCellwiseC1On_hpAdvectionSys :
    IsCellwiseC1On hpNonconMesh hpAdvectionSys.Ω hpAdvectionSys.A :=
  (isCellwiseC1On_iff hpNonconMesh hpAdvectionSys.Ω hpAdvectionSys.A).2
    ⟨fun _ _ _ ↦ trivial, fun _ ↦ ⟨Set.univ, isOpen_univ, Set.subset_univ _,
      fun _ _ _ ↦ contDiffOn_const⟩⟩

/-- Counterexample showing that the literal sign in `eq:Fds_one_ad_hdg_local`
(`oneFieldAdjointCellLHSLiteral`) differs from the exact adjoint local form `oneFieldLocalLHS`
on cell `K = 0` of `hpNonconMesh` for constant 1-field advection `β = (1, 0)` with `δz_K = x₀`
and `ψ_K = 1`. -/
theorem exists_not_oneFieldAdjoint_local_literal :
    ∃ (sys : OneFieldFriedrichs 2 (Fin 1)) (K : Fin 3)
      (ψ : VolumeSpace hpNonconMesh 1) (ψHat : TraceProductSpace hpNonconMesh 1)
      (δzK : PolyVec 2 (hpNonconMesh.cellDeg K) 1),
      oneFieldLocalLHS hpNonconMesh sys (oneFieldAbsStab hpNonconMesh sys) K δzK 0 (ψ K) ≠
        oneFieldAdjointCellLHSLiteral hpNonconMesh sys K ψ ψHat δzK := by
  let ones : Fin 1 → ℝ := fun _ ↦ 1
  let ψ : VolumeSpace hpNonconMesh 1 := fun K ↦ constPolyVec 2 (hpNonconMesh.cellDeg K) ones
  let hx0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ∈
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ (hpNonconMesh.cellDeg 0) :=
    (MvPolynomial.mem_restrictTotalDegree _ _ _).2 <| by
      rw [MvPolynomial.totalDegree_X, hpNonconMesh_cellDeg0]; omega
  let δzK : PolyVec 2 (hpNonconMesh.cellDeg 0) 1 := fun _ ↦ ⟨MvPolynomial.X 0, hx0⟩
  refine ⟨hpAdvectionSys, 0, ψ, 0, δzK, fun hlit ↦ ?_⟩
  have hibp := oneField_cell_adjoint_ibp isCellwiseC1On_hpAdvectionSys 0 δzK 0 ψ 0
  have hz : ∀ (e : Fin 3 ⊕ Fin 7), ((0 : TraceProductSpace hpNonconMesh 1) e).1 = 0 := fun _ ↦ rfl
  simp only [cellFacetSumMortars_def, hz, hpNonconMesh.mortarL2Inner_zero_right,
    Finset.sum_const_zero, add_zero, sub_zero] at hibp
  have hdiff : oneFieldAdjointCellLHS hpNonconMesh hpAdvectionSys 0 ψ 0 δzK -
      oneFieldAdjointCellLHSLiteral hpNonconMesh hpAdvectionSys 0 ψ 0 δzK =
      2 * ∑ k : Fin 2, cellL2Inner (hpNonconMesh.cell 0) (evalPolyVec (ψ 0))
        (partialDeriv k (fun x ↦ hpAdvectionSys.A k x *ᵥ evalPolyVec δzK x)) := by
    rw [oneFieldAdjointCellLHS_def, oneFieldAdjointCellLHSLiteral_def]; ring
  have hpd0 : partialDeriv 0 (fun x ↦ hpAdvectionSys.A 0 x *ᵥ evalPolyVec δzK x) =
      evalPolyVec (ψ 0) := by
    rw [show (fun x ↦ hpAdvectionSys.A 0 x *ᵥ evalPolyVec δzK x) = evalPolyVec δzK from by
      ext x i; simp [hpAdvectionSys_A0]]
    ext x i; rw [partialDeriv_evalPolyVec]
    simp [δzK, ψ, evalPolyVec_apply, pderivPolyVec_def, constPolyVec_def, polyEval_def, ones]
  have hpd1 : partialDeriv 1 (fun x ↦ hpAdvectionSys.A 1 x *ᵥ evalPolyVec δzK x) = 0 := by
    rw [show (fun x ↦ hpAdvectionSys.A 1 x *ᵥ evalPolyVec δzK x) = 0 from by
      ext x i; simp [hpAdvectionSys_A1]]
    ext x i; simp [partialDeriv_def]
  have hsum_eq : ∑ k : Fin 2, cellL2Inner (hpNonconMesh.cell 0) (evalPolyVec (ψ 0))
        (partialDeriv k (fun x ↦ hpAdvectionSys.A k x *ᵥ evalPolyVec δzK x)) =
      cellL2Inner (hpNonconMesh.cell 0) (evalPolyVec (ψ 0)) (evalPolyVec (ψ 0)) := by
    rw [Fin.sum_univ_two, hpd0, hpd1, cellL2Inner_zero_right, add_zero]
  have hc0 : cellL2Inner (hpNonconMesh.cell 0) (evalPolyVec (ψ 0)) (evalPolyVec (ψ 0)) = 0 := by
    linarith [hlit, hibp, hdiff, hsum_eq]
  have h1 := congrFun (congrArg (fun p ↦ evalPolyVec p 0)
    ((cellL2Inner_self_eq_zero_iff (hpNonconMesh.cell 0) (ψ 0)).mp hc0)) 0
  rw [evalPolyVec_constPolyVec] at h1; simp [ones] at h1

/-- Literal printed global adjoint equation `eq:Fds_one_ad_hdg_global` (`AppendixA.tex`,
lines 24--27) with a minus sign before the boundary pairing. -/
def oneFieldAdjointGlobalLiteral [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (ψ : VolumeSpace M m) (ψHat : TraceProductSpace M m)
    (dJHat : Module.Dual ℝ (TraceProductSpace M m)) (δzHat : TraceProductSpace M m) : Prop :=
  (∑ e : IntMortar, oneFieldAdjointIntJump M sys ψ ψHat e δzHat) +
    (∑ e : BdryMortar, oneFieldAdjointBdryFlux M sys ψ ψHat e δzHat) =
    -(∑ e : BdryMortar, M.mortarL2Inner (Sum.inr e) (fun x ↦ ((1 / 2 : ℝ) • (-normalFluxOp
      (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) + M_bdry e x.1))ᵀ *ᵥ
      (ψHat (Sum.inr e)).1 x) (δzHat (Sum.inr e)).1) - dJHat δzHat

/-- Definitional iff for `oneFieldAdjointGlobalLiteral`. -/
theorem oneFieldAdjointGlobalLiteral_def [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (ψ : VolumeSpace M m) (ψHat : TraceProductSpace M m)
    (dJHat : Module.Dual ℝ (TraceProductSpace M m)) (δzHat : TraceProductSpace M m) :
    oneFieldAdjointGlobalLiteral M sys M_bdry ψ ψHat dJHat δzHat ↔
      (∑ e : IntMortar, oneFieldAdjointIntJump M sys ψ ψHat e δzHat) +
        (∑ e : BdryMortar, oneFieldAdjointBdryFlux M sys ψ ψHat e δzHat) =
        -(∑ e : BdryMortar, M.mortarL2Inner (Sum.inr e) (fun x ↦ ((1 / 2 : ℝ) • (-normalFluxOp
          (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) + M_bdry e x.1))ᵀ *ᵥ
          (ψHat (Sum.inr e)).1 x) (δzHat (Sum.inr e)).1) - dJHat δzHat := Iff.rfl

/-- Adjoint Dirichlet data cutoff `g` (`eq:Fds_one_ad_Dirichlet`): equals `gD` where
`A_n + M_bdry ≠ 0` and `0` elsewhere. -/
def oneFieldAdjointDirichletVec {d m : ℕ}
    (A_n M_bdry : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (gD : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin m → ℝ := by
  classical exact if A_n x + M_bdry x ≠ 0 then gD x else 0

/-- Definitional equation for `oneFieldAdjointDirichletVec`. -/
theorem oneFieldAdjointDirichletVec_def {d m : ℕ}
    (A_n M_bdry : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (gD : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    oneFieldAdjointDirichletVec A_n M_bdry gD x = by
      classical exact if A_n x + M_bdry x ≠ 0 then gD x else 0 := by rfl

@[simp] theorem oneFieldAdjointDirichletVec_zero {d m : ℕ}
    (A_n M_bdry : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : oneFieldAdjointDirichletVec A_n M_bdry 0 x = 0 := by
  classical simp [oneFieldAdjointDirichletVec_def]

/-- Repaired boundary output functional term (`eq:Fds_one_bc_output` with `+` sign):
`+⟨(1 / 2)(-A_n - M_bdry)ᵀ δẑ, g⟩_{E_h^∂}`. -/
def oneFieldAdjointBdryFunctional [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (δzHat : TraceProductSpace M m) : ℝ :=
  ∑ e : BdryMortar, M.mortarL2Inner (Sum.inr e) (fun x ↦ ((1 / 2 : ℝ) •
      (-normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) -
        M_bdry e x.1))ᵀ *ᵥ (δzHat (Sum.inr e)).1 x) (fun x ↦ g x.1)

/-- Definitional equation for `oneFieldAdjointBdryFunctional`. -/
theorem oneFieldAdjointBdryFunctional_def [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (δzHat : TraceProductSpace M m) :
    oneFieldAdjointBdryFunctional M sys M_bdry g δzHat =
      ∑ e : BdryMortar, M.mortarL2Inner (Sum.inr e) (fun x ↦ ((1 / 2 : ℝ) •
          (-normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) -
            M_bdry e x.1))ᵀ *ᵥ (δzHat (Sum.inr e)).1 x) (fun x ↦ g x.1) := by rfl

@[simp] theorem oneFieldAdjointBdryFunctional_zero [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (δzHat : TraceProductSpace M m) :
    oneFieldAdjointBdryFunctional M sys M_bdry 0 δzHat = 0 := by
  rw [oneFieldAdjointBdryFunctional_def]
  exact Finset.sum_eq_zero fun e _ ↦ M.mortarL2Inner_zero_right (Sum.inr e) _

/-- Evaluating `oneFieldAdjointBdryFunctional` with the cutoff `oneFieldAdjointDirichletVec`
coincides with evaluating it directly against `gD`. -/
theorem oneFieldAdjointBdryFunctional_eq_dirichletVec [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (gD : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (δzHat : TraceProductSpace M m) :
    ∑ e : BdryMortar, M.mortarL2Inner (Sum.inr e) (fun x ↦ ((1 / 2 : ℝ) •
        (-normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) -
          M_bdry e x.1))ᵀ *ᵥ (δzHat (Sum.inr e)).1 x)
      (fun x ↦ oneFieldAdjointDirichletVec
        (fun y ↦ normalFluxOp (fun k ↦ sys.A k y) (M.mortarNormal (Sum.inr e)))
        (M_bdry e) gD x.1) =
      oneFieldAdjointBdryFunctional M sys M_bdry gD δzHat := by
  rw [oneFieldAdjointBdryFunctional_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [MortarMesh.mortarL2Inner_def, MortarMesh.mortarL2Inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  classical dsimp only; rw [oneFieldAdjointDirichletVec_def]
  by_cases h : normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) + M_bdry e x.1 = 0
  · have hneg : -normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) -
        M_bdry e x.1 = 0 := by
      calc _ = -(normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) +
            M_bdry e x.1) := by abel
        _ = 0 := by rw [h, neg_zero]
    simp [h, hneg]
  · simp [h]

/-- Literal printed boundary output functional term (`eq:Fds_one_bc_output`, line 33) with a minus
sign `-⟨(1 / 2)(-A_n - M_bdry)ᵀ δẑ, g⟩_{E_h^∂}`. -/
def oneFieldAdjointBdryFunctionalLiteral [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (δzHat : TraceProductSpace M m) : ℝ :=
  -oneFieldAdjointBdryFunctional M sys M_bdry g δzHat

/-- Definitional equation for `oneFieldAdjointBdryFunctionalLiteral`. -/
theorem oneFieldAdjointBdryFunctionalLiteral_def [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (δzHat : TraceProductSpace M m) :
    oneFieldAdjointBdryFunctionalLiteral M sys M_bdry g δzHat =
      -oneFieldAdjointBdryFunctional M sys M_bdry g δzHat := by rfl

private lemma int_mortar_dot_trace_aux {M : MortarMesh d Cell IntMortar BdryMortar}
    (e : IntMortar ⊕ BdryMortar) {φ : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hφ : IntegrableOn φ (M.mortarGeom e) μHE[d - 1]) (w : M.TraceSpace e m) :
    Integrable (fun x : M.mortarGeom e ↦ φ x.1 ⬝ᵥ w.1 x) (μHE[d - 1].comap Subtype.val) := by
  obtain ⟨pw, hpw⟩ := (M.mem_traceSpace_iff).1 w.2
  have hw := (contDiff_evalPolyVec (n := 0) pw).continuous
  let K := M.cell (M.mortarCell e)
  obtain ⟨C, hC⟩ := K.isCompact_closedSet.exists_bound_of_continuousOn hw.continuousOn
  have heq : (fun x : M.mortarGeom e ↦ φ x.1 ⬝ᵥ w.1 x) =
      (fun x ↦ φ x ⬝ᵥ evalPolyVec pw x) ∘ Subtype.val := by ext x; simp [hpw x]
  rw [heq, ← integrableOn_iff_comap_subtypeVal (M.mortarGeom_measurable e)]
  refine integrable_finsetSum Finset.univ fun i _ ↦ Integrable.mul_bdd (c := C)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).integrable_comp hφ)
    ((continuous_apply i).comp hw).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (M.mortarGeom_measurable e)] with x hx
  exact (norm_le_pi_norm (evalPolyVec pw x) i).trans
    (hC x (K.facet_subset_closedSet (M.mortarFacet e) (M.mortarGeom_subset e hx)))

/-- Bundled `Module.Dual ℝ (TraceProductSpace M m)` for `oneFieldAdjointBdryFunctional`. -/
def oneFieldAdjointBdryFunctionalDual [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (hg_int : ∀ e : BdryMortar, IntegrableOn (fun x ↦ ((1 / 2 : ℝ) •
        (-normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal (Sum.inr e)) -
          M_bdry e x)) *ᵥ g x) (M.bdryGeom e) μHE[d - 1]) :
    Module.Dual ℝ (TraceProductSpace M m) where
  toFun := oneFieldAdjointBdryFunctional M sys M_bdry g
  map_add' u₁ u₂ := by
    simp only [oneFieldAdjointBdryFunctional_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    let F x := (1 / 2 : ℝ) •
      (-normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal (Sum.inr e)) - M_bdry e x)
    have hint : ∀ v : M.TraceSpace (Sum.inr e) m, Integrable (fun x : M.mortarGeom (Sum.inr e) ↦
        ((F x.1)ᵀ *ᵥ v.1 x) ⬝ᵥ g x.1) (μHE[d - 1].comap Subtype.val) := fun v ↦ by
      rw [show (fun x : M.mortarGeom (Sum.inr e) ↦ ((F x.1)ᵀ *ᵥ v.1 x) ⬝ᵥ g x.1) =
          fun x ↦ (F x.1 *ᵥ g x.1) ⬝ᵥ v.1 x from
        funext fun x ↦ by rw [transpose_mulVec_dot, Matrix.transpose_transpose]]
      exact int_mortar_dot_trace_aux (Sum.inr e) (hg_int e) v
    simp only [MortarMesh.mortarL2Inner_def, Pi.add_apply, Submodule.coe_add, Matrix.mulVec_add,
      add_dotProduct]
    exact integral_add (hint (u₁ (Sum.inr e))) (hint (u₂ (Sum.inr e)))
  map_smul' c u := by
    simp only [oneFieldAdjointBdryFunctional_def, MortarMesh.mortarL2Inner_def, Pi.smul_apply,
      Submodule.coe_smul, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul, integral_const_mul,
      ← Finset.mul_sum, RingHom.id_apply]

/-- **Adjoint boundary inflow/outflow switching** (`eq:Fds_one_ad_Dirichlet`): for Hermitian
`A_n` and `M_bdry = CFC.abs A_n`, the outflow operator `A_n + |A_n|` and the inflow operator
`-A_n + |A_n|` annihilate each other in both orders, and `CFC.abs A_n` satisfies
`IsAdmissibleBdryOp`. -/
theorem oneField_adjoint_bdry_switching {m : ℕ} {A_n : Matrix (Fin m) (Fin m) ℝ}
    (hA : A_n.IsHermitian) :
    (A_n + CFC.abs A_n) * (-A_n + CFC.abs A_n) = 0 ∧
      (-A_n + CFC.abs A_n) * (A_n + CFC.abs A_n) = 0 ∧
      (∀ w : Fin m → ℝ, (A_n + CFC.abs A_n) *ᵥ ((-A_n + CFC.abs A_n) *ᵥ w) = 0) ∧
      (∀ w : Fin m → ℝ, (-A_n + CFC.abs A_n) *ᵥ ((A_n + CFC.abs A_n) *ᵥ w) = 0) ∧
      IsAdmissibleBdryOp A_n (CFC.abs A_n) := by
  let U : Matrix (Fin m) (Fin m) ℝ := (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  let lam : Fin m → ℝ := hA.eigenvalues
  let M₀ : Matrix (Fin m) (Fin m) ℝ := U * Matrix.diagonal (fun i ↦ |lam i|) * Uᴴ
  have hU_conj_U : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.prop
  have hM₀_psd : M₀.PosSemidef :=
    (Matrix.PosSemidef.diagonal fun i ↦ abs_nonneg (lam i)).mul_mul_conjTranspose_same U
  have hA_eq : A_n = U * Matrix.diagonal lam * Uᴴ := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using hA.spectral_theorem
  have hdiag : ∀ d₁ d₂ : Fin m → ℝ, (U * Matrix.diagonal d₁ * Uᴴ) *
      (U * Matrix.diagonal d₂ * Uᴴ) = U * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) * Uᴴ :=
    fun d₁ d₂ ↦ by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ, hU_conj_U, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal d₁), Matrix.diagonal_mul_diagonal]
  have hM₀_sq : M₀ * M₀ = A_nᴴ * A_n := by
    rw [hA.eq, hdiag _ _, show (fun i ↦ |lam i| * |lam i|) = fun i ↦ lam i * lam i from
      funext fun i ↦ abs_mul_abs_self (lam i)]
    conv_rhs => rw [hA_eq, hdiag lam lam]
  have habs : CFC.abs A_n = M₀ := by convert cfc_abs_eq_of_posSemidef_sq hM₀_psd hM₀_sq
  have hplus : A_n + CFC.abs A_n = U * Matrix.diagonal (fun i ↦ lam i + |lam i|) * Uᴴ := by
    rw [habs, hA_eq]; simp only [M₀, ← Matrix.mul_add, ← Matrix.add_mul, Matrix.diagonal_add]
  have hminus : -A_n + CFC.abs A_n = U * Matrix.diagonal (fun i ↦ -lam i + |lam i|) * Uᴴ := by
    rw [habs, hA_eq, ← Matrix.neg_mul, ← Matrix.mul_neg]
    simp only [M₀, ← Matrix.mul_add, ← Matrix.add_mul]
    congr 2; ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]
  have hzero : ∀ i, (lam i + |lam i|) * (-lam i + |lam i|) = 0 := fun i ↦ by
    rw [show (lam i + |lam i|) * (-lam i + |lam i|) = |lam i| * |lam i| - lam i * lam i by ring,
      abs_mul_abs_self, sub_self]
  have h12 : (A_n + CFC.abs A_n) * (-A_n + CFC.abs A_n) = 0 := by
    rw [hplus, hminus, hdiag, funext hzero, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]
  have h21 : (-A_n + CFC.abs A_n) * (A_n + CFC.abs A_n) = 0 := by
    rw [hminus, hplus, hdiag, funext fun i ↦ (mul_comm _ _).trans (hzero i), Matrix.diagonal_zero,
      Matrix.mul_zero, Matrix.zero_mul]
  refine ⟨h12, h21, fun w ↦ by rw [Matrix.mulVec_mulVec, h12, Matrix.zero_mulVec],
    fun w ↦ by rw [Matrix.mulVec_mulVec, h21, Matrix.zero_mulVec],
    by convert isAdmissibleBdryOp_cfc_abs hA⟩

/-- For scalar advection `A_n = β_n • 1` (`m = 1`), `CFC.abs A_n = |β_n| • 1`; outflow (`0 < β_n`)
selects `A_n + M_bdry ≠ 0` (`oneFieldAdjointDirichletVec`), whereas inflow (`β_n < 0`) selects
`A_n - M_bdry ≠ 0` and `-A_n + M_bdry ≠ 0`. -/
theorem oneField_adjoint_advection_switching (β_n : ℝ) :
    let A_n : Matrix (Fin 1) (Fin 1) ℝ := β_n • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let M_bdry : Matrix (Fin 1) (Fin 1) ℝ := |β_n| • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    CFC.abs A_n = M_bdry ∧ (A_n + M_bdry ≠ 0 ↔ 0 < β_n) ∧
      (A_n - M_bdry ≠ 0 ↔ β_n < 0) ∧ (-A_n + M_bdry ≠ 0 ↔ β_n < 0) := by
  intro A_n M_bdry
  have hsq : M_bdry * M_bdry = A_nᴴ * A_n := by
    ext i j; fin_cases i; fin_cases j; simp [A_n, M_bdry, abs_mul_abs_self]
  have habs : CFC.abs A_n = M_bdry := by
    convert cfc_abs_eq_of_posSemidef_sq (Matrix.PosSemidef.one.smul (abs_nonneg β_n)) hsq
  have hentry : ∀ c : ℝ, (c • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 0) ↔ c ≠ 0 := fun c ↦
    ⟨fun hc h0 ↦ hc (by rw [h0, zero_smul]),
     fun hc h0 ↦ hc (by simpa using congrFun (congrFun h0 0) 0)⟩
  have h3 : A_n - M_bdry ≠ 0 ↔ β_n < 0 := by
    rw [show A_n - M_bdry = (β_n - |β_n|) • 1 by simp [A_n, M_bdry, sub_smul], hentry]
    exact ⟨fun h ↦ lt_of_not_ge fun hge ↦ h (by rw [abs_of_nonneg hge, sub_self]),
      fun h ↦ by rw [abs_of_neg h]; linarith⟩
  refine ⟨habs, ?_, h3, ?_⟩
  · rw [show A_n + M_bdry = (β_n + |β_n|) • 1 by simp [A_n, M_bdry, add_smul], hentry]
    exact ⟨fun h ↦ lt_of_not_ge fun hle ↦ h (by rw [abs_of_nonpos hle, add_neg_cancel]),
      fun h ↦ by rw [abs_of_pos h]; linarith⟩
  · rwa [show -A_n + M_bdry = -(A_n - M_bdry) by abel, neg_ne_zero]

private def hpAdvectionM_bdry (e : Fin 7) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 1) (Fin 1) ℝ :=
  CFC.abs (normalFluxOp (fun k ↦ hpAdvectionSys.A k x) (hpNonconMesh.mortarNormal (Sum.inr e)))

private lemma hpAdvectionM_bdry_cont (e : Fin 7) :
    ContinuousOn (hpAdvectionM_bdry e) (hpNonconMesh.cell (hpNonconMesh.bdryCell e)).closedSet :=
  isCellwiseC1On_hpAdvectionSys.continuousOn_absNormalFlux
    (hpNonconMesh.bdryCell e) (hpNonconMesh.bdryFacet e)

private def hpAdvectionConstVol : VolumeSpace hpNonconMesh 1 :=
  fun K ↦ constPolyVec 2 (hpNonconMesh.cellDeg K) (fun _ ↦ 1)

private def hpAdvectionConstTrace : TraceProductSpace hpNonconMesh 1 :=
  fun e ↦ ⟨fun _ _ ↦ 1, (hpNonconMesh.mem_traceSpace_iff).2
    ⟨constPolyVec 2 (hpNonconMesh.mortarDeg e) (fun _ ↦ 1), fun _ ↦ by simp⟩⟩

private lemma hpAdvection_flux_e1 (x : EuclideanSpace ℝ (Fin 2)) :
    normalFluxOp (fun k ↦ hpAdvectionSys.A k x) (hpNonconMesh.mortarNormal (Sum.inr 1)) =
      -(1 : Matrix (Fin 1) (Fin 1) ℝ) ∧ hpAdvectionM_bdry 1 x = 1 := by
  have hAn : normalFluxOp (fun k ↦ hpAdvectionSys.A k x) (hpNonconMesh.mortarNormal (Sum.inr 1)) =
      -(1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [show hpNonconMesh.mortarNormal (Sum.inr (1 : Fin 7)) =
        TauCeti.polyhedronBoxNormal (ι := Fin 2) (Sum.inr 0) from
      PolyhedralCell.normal_box_facetIndex ![0, 0] ![1, 1] (by intro i; fin_cases i <;> norm_num)
        (Sum.inr 0), TauCeti.polyhedronBoxNormal_inr, normalFluxOp_def, Fin.sum_univ_two]
    ext i j; fin_cases i; fin_cases j; simp [hpAdvectionSys_A0, hpAdvectionSys_A1]
  exact ⟨hAn, by simp [hpAdvectionM_bdry, hAn]⟩

private lemma hpAdvection_flux_e3 (x : EuclideanSpace ℝ (Fin 2)) :
    normalFluxOp (fun k ↦ hpAdvectionSys.A k x) (hpNonconMesh.mortarNormal (Sum.inr 3)) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧ hpAdvectionM_bdry 3 x = 1 := by
  have hAn : normalFluxOp (fun k ↦ hpAdvectionSys.A k x) (hpNonconMesh.mortarNormal (Sum.inr 3)) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [show hpNonconMesh.mortarNormal (Sum.inr (3 : Fin 7)) =
        TauCeti.polyhedronBoxNormal (ι := Fin 2) (Sum.inl 0) from
      PolyhedralCell.normal_box_facetIndex ![1, 0] ![2, 1 / 2]
        (by intro i; fin_cases i <;> norm_num) (Sum.inl 0), TauCeti.polyhedronBoxNormal_inl,
      normalFluxOp_def, Fin.sum_univ_two]
    ext i j; fin_cases i; fin_cases j; simp [hpAdvectionSys_A0, hpAdvectionSys_A1]
  exact ⟨hAn, by simp [hpAdvectionM_bdry, hAn]⟩

private lemma hpAdvection_const_sol (δz : oneFieldPrimalSpace hpNonconMesh 1) :
    oneFieldAdjointBilin hpNonconMesh hpAdvectionSys hpAdvectionM_bdry
        isCellwiseC1On_hpAdvectionSys hpAdvectionM_bdry_cont
        (hpAdvectionConstVol, hpAdvectionConstTrace) δz =
      -oneFieldAdjointBdryFunctional hpNonconMesh hpAdvectionSys hpAdvectionM_bdry
        (fun _ _ ↦ 1) δz.2 := by
  rw [oneFieldAdjointBilin_eq_primal, oneFieldPrimalBilin_apply]
  let gTerm K f (e : Fin 3 ⊕ Fin 7) := hpNonconMesh.mortarL2Inner e (fun x ↦ oneFieldGodunovFlux
    (normalFluxOp (fun k ↦ hpAdvectionSys.A k x.1) ((hpNonconMesh.cell K).normal f))
    (oneFieldAbsStab hpNonconMesh hpAdvectionSys K f x.1) (evalPolyVec (δz.1 K) x.1)
    ((δz.2 e).1 x)) (fun _ _ ↦ 1)
  have hK : ∀ K : Fin 3, oneFieldLocalLHS hpNonconMesh hpAdvectionSys (oneFieldAbsStab hpNonconMesh
        hpAdvectionSys) K (δz.1 K) δz.2 (hpAdvectionConstVol K) =
      cellFacetSumMortars hpNonconMesh K (fun f e ↦ gTerm K f (Sum.inl e))
        (fun f e ↦ gTerm K f (Sum.inr e)) := fun K ↦ by
    have hpd : ∀ k : Fin 2, partialDeriv k (evalPolyVec (hpAdvectionConstVol K)) = 0 :=
      fun k ↦ by ext x j; simp [hpAdvectionConstVol, partialDeriv_evalPolyVec]
    have hG0 : (fun x ↦ hpAdvectionSys.G x *ᵥ evalPolyVec (δz.1 K) x) = 0 := by
      ext x i; simp [hpAdvectionSys_G]
    have hev : evalPolyVec (hpAdvectionConstVol K) = fun _ _ ↦ 1 :=
      funext fun x ↦ evalPolyVec_constPolyVec 2 (hpNonconMesh.cellDeg K) (fun _ ↦ 1) x
    simp_rw [oneFieldLocalLHS_def, oneFieldLocalTracePairing_def, hpd, hG0, hev,
      cellL2Inner_zero_left, cellL2Inner_zero_right, Finset.sum_const_zero, neg_zero, zero_add]
    rfl
  have hg := fun e K f hsub ↦ int_mortar_godunov_trace hpNonconMesh (Sum.inl e) K f hsub
    (isCellwiseC1On_hpAdvectionSys.continuousOn_normalFlux K f)
    (continuousOn_oneFieldAbsStab isCellwiseC1On_hpAdvectionSys K f) (δz.1 K) (δz.2 (Sum.inl e))
    (hpAdvectionConstTrace (Sum.inl e))
  have hsum : ∑ K : Fin 3, oneFieldLocalLHS hpNonconMesh hpAdvectionSys (oneFieldAbsStab
        hpNonconMesh hpAdvectionSys) K (δz.1 K) δz.2 (hpAdvectionConstVol K) =
      (∑ e : Fin 3, oneFieldIntFluxJump hpNonconMesh hpAdvectionSys δz.1 δz.2 e
        (hpAdvectionConstTrace (Sum.inl e))) + ∑ e : Fin 7, oneFieldBdryFlux hpNonconMesh
        hpAdvectionSys δz.1 δz.2 e (hpAdvectionConstTrace (Sum.inr e)) := by
    simp_rw [oneFieldIntFluxJump_def, oneFieldBdryFlux_def]
    rw [Finset.sum_congr rfl fun K _ ↦ hK K, sum_cellFacetSumMortars_eq]; congr 1
    refine Finset.sum_congr rfl fun e _ ↦ (mortarL2Inner_add_left_of_int hpNonconMesh (Sum.inl e)
      (hg e _ _ (hpNonconMesh.intGeom_subset_left e))
      (hg e _ _ (hpNonconMesh.intGeom_subset_right e))).symm
  rw [show ∀ a b c d : ℝ, a - b - c + d = (a - (b + c)) + d from fun _ _ _ _ ↦ by ring,
    ← hsum, sub_self, zero_add, oneFieldAdjointBdryFunctional_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [← mortarL2Inner_neg_left]; congr 1
  ext x i; fin_cases i
  simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.transpose_apply, normalFluxOp_apply, smul_eq_mul, Fin.zero_eta]; ring

private lemma hpAdvection_bdryFunctional_single (e₀ : Fin 7) :
    oneFieldAdjointBdryFunctional hpNonconMesh hpAdvectionSys hpAdvectionM_bdry (fun _ _ ↦ 1)
      (Pi.single (Sum.inr e₀) (hpAdvectionConstTrace (Sum.inr e₀))) =
      hpNonconMesh.mortarL2Inner (Sum.inr e₀) (fun x ↦ ((1 / 2 : ℝ) •
        (-normalFluxOp (fun k ↦ hpAdvectionSys.A k x.1) (hpNonconMesh.mortarNormal (Sum.inr e₀)) -
          hpAdvectionM_bdry e₀ x.1))ᵀ *ᵥ (hpAdvectionConstTrace (Sum.inr e₀)).1 x)
        (fun _ _ ↦ 1) := by
  rw [oneFieldAdjointBdryFunctional_def, Finset.sum_eq_single e₀ (fun e _ hne ↦ by
    have hz := traceSingle_ne (M := hpNonconMesh) (mt Sum.inr.inj hne)
      (hpAdvectionConstTrace (Sum.inr e₀))
    simp_rw [hz, Submodule.coe_zero, Pi.zero_apply, Matrix.mulVec_zero]
    exact hpNonconMesh.mortarL2Inner_zero_left _ _) (by simp), Pi.single_eq_same]

/-- Counterexample showing that the literal sign in `eq:Fds_one_ad_hdg_global`
(`oneFieldAdjointGlobalLiteral`) fails on the inflow edge `e = 1` of `hpNonconMesh` for constant
1-field advection `β = (1, 0)` with `M_bdry = |A_n|` and unit constant adjoint solution `(1, 1)`
solving the true discrete adjoint equation. -/
theorem exists_not_oneFieldAdjoint_global_literal :
    ∃ (sys : OneFieldFriedrichs 2 (Fin 1))
      (M_bdry : Fin 7 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ)
      (hC1 : IsCellwiseC1On hpNonconMesh sys.Ω sys.A)
      (hM_cont : ∀ e, ContinuousOn (M_bdry e)
        (hpNonconMesh.cell (hpNonconMesh.bdryCell e)).closedSet)
      (ψ : VolumeSpace hpNonconMesh 1) (ψHat : TraceProductSpace hpNonconMesh 1)
      (dJHat : Module.Dual ℝ (TraceProductSpace hpNonconMesh 1))
      (δzHat : TraceProductSpace hpNonconMesh 1),
      (∀ δz : oneFieldPrimalSpace hpNonconMesh 1,
        oneFieldAdjointBilin hpNonconMesh sys M_bdry hC1 hM_cont (ψ, ψHat) δz = -dJHat δz.2) ∧
      ¬ oneFieldAdjointGlobalLiteral hpNonconMesh sys M_bdry ψ ψHat dJHat δzHat := by
  have hg_int : ∀ e : Fin 7, IntegrableOn (fun x ↦ ((1 / 2 : ℝ) • (-normalFluxOp
        (fun k ↦ hpAdvectionSys.A k x) (hpNonconMesh.mortarNormal (Sum.inr e)) -
        hpAdvectionM_bdry e x)) *ᵥ (fun _ ↦ (1 : ℝ))) (hpNonconMesh.bdryGeom e) μHE[2 - 1] := by
    intro e
    have hA : ∀ y k, hpAdvectionSys.A k y = hpAdvectionSys.A k 0 := fun y k ↦ by
      fin_cases k <;> simp [hpAdvectionSys_A0, hpAdvectionSys_A1]
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((1 / 2 : ℝ) • (-normalFluxOp
          (fun k ↦ hpAdvectionSys.A k x) (hpNonconMesh.mortarNormal (Sum.inr e)) -
          hpAdvectionM_bdry e x)) *ᵥ (fun _ ↦ (1 : ℝ))) = fun _ ↦ ((1 / 2 : ℝ) •
            (-normalFluxOp (fun k ↦ hpAdvectionSys.A k 0)
              (hpNonconMesh.mortarNormal (Sum.inr e)) - hpAdvectionM_bdry e 0)) *ᵥ
            (fun _ ↦ (1 : ℝ)) from funext fun y ↦ by
          simp only [hpAdvectionM_bdry, funext (hA y)]]
    exact ((hpNonconMesh.cell _).integrableOn_facet_of_continuousOn continuousOn_const
      (hpNonconMesh.bdryFacet e)).mono_set (hpNonconMesh.bdryGeom_subset e)
  let ones : Fin 1 → ℝ := fun _ ↦ 1
  let dJHat := oneFieldAdjointBdryFunctionalDual hpNonconMesh hpAdvectionSys hpAdvectionM_bdry
    (fun _ ↦ ones) hg_int
  let δzHat : TraceProductSpace hpNonconMesh 1 :=
    Pi.single (Sum.inr (1 : Fin 7)) (hpAdvectionConstTrace (Sum.inr 1))
  refine ⟨hpAdvectionSys, hpAdvectionM_bdry, isCellwiseC1On_hpAdvectionSys,
    hpAdvectionM_bdry_cont, hpAdvectionConstVol, hpAdvectionConstTrace, dJHat, δzHat,
    hpAdvection_const_sol, fun hlit ↦ ?_⟩
  rw [oneFieldAdjointGlobalLiteral_def] at hlit
  have hdJ : dJHat δzHat = 0 := by
    change oneFieldAdjointBdryFunctional hpNonconMesh hpAdvectionSys hpAdvectionM_bdry
      (fun _ _ ↦ 1) δzHat = 0
    rw [hpAdvection_bdryFunctional_single 1, show (fun x : hpNonconMesh.mortarGeom (Sum.inr 1) ↦
        ((1 / 2 : ℝ) • (-normalFluxOp (fun k ↦ hpAdvectionSys.A k x.1)
          (hpNonconMesh.mortarNormal (Sum.inr 1)) - hpAdvectionM_bdry 1 x.1))ᵀ *ᵥ
          (hpAdvectionConstTrace (Sum.inr 1)).1 x) = 0 from by
      ext x i; fin_cases i; obtain ⟨hAn, hM⟩ := hpAdvection_flux_e1 x.1; simp [hAn, hM],
      hpNonconMesh.mortarL2Inner_zero_left]
  have h1L : oneFieldAdjointBdryFlux hpNonconMesh hpAdvectionSys hpAdvectionConstVol
      hpAdvectionConstTrace 1 δzHat = hpNonconMesh.mortarL2Inner (Sum.inr 1) (fun _ ↦ ones)
      (fun _ ↦ ones) := by
    rw [oneFieldAdjointBdryFlux_def]; dsimp only [δzHat]; rw [Pi.single_eq_same]
    congr 1; ext x i; fin_cases i; obtain ⟨hAn, _⟩ := hpAdvection_flux_e1 x.1
    simp [hpAdvectionConstVol, hpAdvectionConstTrace, ones, hAn, Matrix.mulVec, dotProduct]
  have h1R : hpNonconMesh.mortarL2Inner (Sum.inr 1) (fun x ↦ ((1 / 2 : ℝ) •
        (-normalFluxOp (fun k ↦ hpAdvectionSys.A k x.1) (hpNonconMesh.mortarNormal (Sum.inr 1)) +
          hpAdvectionM_bdry 1 x.1))ᵀ *ᵥ (hpAdvectionConstTrace (Sum.inr 1)).1 x)
      (δzHat (Sum.inr 1)).1 = hpNonconMesh.mortarL2Inner (Sum.inr 1) (fun _ ↦ ones)
      (fun _ ↦ ones) := by
    dsimp only [δzHat]; rw [Pi.single_eq_same]; congr 1; ext x i; fin_cases i
    obtain ⟨hAn, hM⟩ := hpAdvection_flux_e1 x.1
    simp [hpAdvectionConstTrace, ones, hAn, hM, Matrix.mulVec, dotProduct]; norm_num
  rw [Finset.sum_eq_zero (fun e _ ↦ by
      dsimp only [δzHat]; rw [oneFieldAdjointIntJump_def, traceSingle_ne (M := hpNonconMesh)
        (by simp) _, Submodule.coe_zero, hpNonconMesh.mortarL2Inner_zero_right]),
    Finset.sum_eq_single 1 (fun e _ hne ↦ by
      dsimp only [δzHat]; rw [oneFieldAdjointBdryFlux_def, traceSingle_ne (M := hpNonconMesh)
        (mt Sum.inr.inj hne) _, Submodule.coe_zero, hpNonconMesh.mortarL2Inner_zero_right])
      (by simp),
    Finset.sum_eq_single 1 (fun e _ hne ↦ by
      dsimp only [δzHat]; rw [traceSingle_ne (M := hpNonconMesh) (mt Sum.inr.inj hne) _,
        Submodule.coe_zero, hpNonconMesh.mortarL2Inner_zero_right]) (by simp),
    h1L, h1R, hdJ] at hlit
  have hz : hpNonconMesh.mortarL2Inner (Sum.inr (1 : Fin 7)) (fun _ ↦ ones) (fun _ ↦ ones) = 0 :=
    by linarith
  have h0 := congrFun (constPolyVec_eq_zero_of_mortarL2Inner_eq_zero hpNonconMesh (Sum.inr 1) hz) 0
  simp [ones] at h0

/-- Counterexample showing that the literal sign in `eq:Fds_one_bc_output`
(`oneFieldAdjointBdryFunctionalLiteral`) negates the adjoint solution (`ψ = -1` instead of `ψ = 1`)
for constant 1-field advection `β = (1, 0)` with `g = 1` on `hpNonconMesh`. -/
theorem exists_not_oneFieldAdjoint_bc_output_literal :
    ∃ (sys : OneFieldFriedrichs 2 (Fin 1))
      (M_bdry : Fin 7 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ)
      (hC1 : IsCellwiseC1On hpNonconMesh sys.Ω sys.A)
      (hM_cont : ∀ e, ContinuousOn (M_bdry e)
        (hpNonconMesh.cell (hpNonconMesh.bdryCell e)).closedSet)
      (g : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ)
      (ψRep ψLit : VolumeSpace hpNonconMesh 1)
      (ψHatRep ψHatLit : TraceProductSpace hpNonconMesh 1),
      (∀ δz : oneFieldPrimalSpace hpNonconMesh 1,
        oneFieldAdjointBilin hpNonconMesh sys M_bdry hC1 hM_cont (ψRep, ψHatRep) δz =
          -oneFieldAdjointBdryFunctional hpNonconMesh sys M_bdry g δz.2) ∧
      (∀ δz : oneFieldPrimalSpace hpNonconMesh 1,
        oneFieldAdjointBilin hpNonconMesh sys M_bdry hC1 hM_cont (ψLit, ψHatLit) δz =
          -oneFieldAdjointBdryFunctionalLiteral hpNonconMesh sys M_bdry g δz.2) ∧
      ¬ (∀ δz : oneFieldPrimalSpace hpNonconMesh 1,
        oneFieldAdjointBilin hpNonconMesh sys M_bdry hC1 hM_cont (ψRep, ψHatRep) δz =
          -oneFieldAdjointBdryFunctionalLiteral hpNonconMesh sys M_bdry g δz.2) ∧
      ψLit ≠ ψRep := by
  let ones : Fin 1 → ℝ := fun _ ↦ 1
  refine ⟨hpAdvectionSys, hpAdvectionM_bdry, isCellwiseC1On_hpAdvectionSys,
    hpAdvectionM_bdry_cont, fun _ ↦ ones, hpAdvectionConstVol, -hpAdvectionConstVol,
    hpAdvectionConstTrace, -hpAdvectionConstTrace, hpAdvection_const_sol, fun δz ↦ ?_,
    fun hlit ↦ ?_, fun hne ↦ ?_⟩
  · change oneFieldAdjointBilin hpNonconMesh hpAdvectionSys hpAdvectionM_bdry
      isCellwiseC1On_hpAdvectionSys hpAdvectionM_bdry_cont
      (-(hpAdvectionConstVol, hpAdvectionConstTrace)) δz = _
    rw [map_neg, LinearMap.neg_apply, hpAdvection_const_sol,
      oneFieldAdjointBdryFunctionalLiteral_def, neg_neg]
  · let δzHat : TraceProductSpace hpNonconMesh 1 :=
      Pi.single (Sum.inr (3 : Fin 7)) (hpAdvectionConstTrace (Sum.inr 3))
    have h1 := hlit (0, δzHat); have h2 := hpAdvection_const_sol (0, δzHat)
    rw [oneFieldAdjointBdryFunctionalLiteral_def] at h1
    have h3 : oneFieldAdjointBdryFunctional hpNonconMesh hpAdvectionSys hpAdvectionM_bdry
        (fun _ _ ↦ 1) δzHat =
        -hpNonconMesh.mortarL2Inner (Sum.inr 3) (fun _ ↦ ones) (fun _ ↦ ones) := by
      rw [hpAdvection_bdryFunctional_single 3, ← mortarL2Inner_neg_left]; congr 1
      ext x i; fin_cases i; obtain ⟨hAn, hM⟩ := hpAdvection_flux_e3 x.1
      change _ = (-1 : ℝ)
      simp [hpAdvectionConstTrace, hAn, hM, Matrix.mulVec, dotProduct]; norm_num
    have hz : hpNonconMesh.mortarL2Inner (Sum.inr (3 : Fin 7)) (fun _ ↦ ones) (fun _ ↦ ones) = 0 :=
      by linarith
    simpa [ones] using
      congrFun (constPolyVec_eq_zero_of_mortarL2Inner_eq_zero hpNonconMesh (Sum.inr 3) hz) 0
  · have h0 := congrArg (fun u : VolumeSpace hpNonconMesh 1 ↦ evalPolyVec (u 0) 0 0) hne
    rw [Pi.neg_apply, evalPolyVec_neg, Pi.neg_apply, hpAdvectionConstVol,
      evalPolyVec_constPolyVec] at h0
    dsimp only [Pi.neg_apply] at h0; linarith

end VariationalAndErrata

/-! ### 4. Adjoint Local and Global Well-Posedness -/

section AdjointWellPosedness

variable {d m : ℕ} {Cell IntMortar BdryMortar : Type*}

/-- **Local adjoint bilinear well-posedness**: under `IsCellwiseC1On`, full coercivity `(A.4)`,
and `IsQuadNonneg ((1 / 2) • A_n + stab)`, `oneFieldLocalAdjointBilin` is nondegenerate and admits
a unique solution for every right-hand side functional. -/
theorem oneField_adjoint_local_wellPosed [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : OneFieldFriedrichs d (Fin m)}
    (stab : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin m) (Fin m) ℝ) (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (hcoerc : IsFullyCoercive sys) (K : Cell)
    (hstab_cont : ∀ f, ContinuousOn (stab K f) (M.cell K).closedSet)
    (hstab_nn : ∀ f, ∀ x ∈ (M.cell K).closedSet, IsQuadNonneg
      ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x) ((M.cell K).normal f) + stab K f x)) :
    let B_ad := oneFieldLocalAdjointBilin M sys stab K (hC1.cell_subset K)
      (hC1.continuousOn_comp K) hstab_cont
    B_ad.Nondegenerate ∧ (∀ rhs : Module.Dual ℝ (PolyVec d (M.cellDeg K) m),
      ∃! ψ : PolyVec d (M.cellDeg K) m, ∀ δz : PolyVec d (M.cellDeg K) m, B_ad ψ δz = rhs δz) :=
  let hwp := oneField_local_wellPosed stab hC1 hcoerc K hstab_cont hstab_nn
  ⟨hwp.1.flip, hwp.2.2⟩

/-- Specialization of `oneField_adjoint_local_wellPosed` to `stab = oneFieldAbsStab M sys`. -/
theorem oneField_adjoint_local_wellPosed_abs [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : OneFieldFriedrichs d (Fin m)}
    (hC1 : IsCellwiseC1On M sys.Ω sys.A) (hcoerc : IsFullyCoercive sys) (K : Cell) :
    let B_ad := oneFieldLocalAdjointBilin M sys (oneFieldAbsStab M sys) K (hC1.cell_subset K)
      (hC1.continuousOn_comp K) (continuousOn_oneFieldAbsStab hC1 K)
    B_ad.Nondegenerate ∧ (∀ rhs : Module.Dual ℝ (PolyVec d (M.cellDeg K) m),
      ∃! ψ : PolyVec d (M.cellDeg K) m, ∀ δz : PolyVec d (M.cellDeg K) m, B_ad ψ δz = rhs δz) :=
  let hwp := oneField_local_wellPosed_abs hC1 hcoerc K; ⟨hwp.1.flip, hwp.2.2⟩

/-- **Local adjoint solver well-posedness for prescribed trace** (`lem:Fds_one_ad_hp_localCon`):
under `IsCellwiseC1On` and full coercivity `(A.4)`, for every adjoint trace `ψHat` and local
functional `rhs`, there exists a unique `ψK` solving the elementwise local adjoint equation
`oneFieldAdjointCellLHS M sys K (Pi.single K ψK) ψHat δzK = rhs δzK`. -/
theorem oneField_adjoint_local_wellPosed_of_trace [Fintype IntMortar] [Fintype BdryMortar]
    [DecidableEq Cell] {M : MortarMesh d Cell IntMortar BdryMortar}
    {sys : OneFieldFriedrichs d (Fin m)} (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (hcoerc : IsFullyCoercive sys) (K : Cell) (ψHat : TraceProductSpace M m)
    (rhs : Module.Dual ℝ (PolyVec d (M.cellDeg K) m)) :
    ∃! ψK : PolyVec d (M.cellDeg K) m,
      ∀ δzK : PolyVec d (M.cellDeg K) m,
        oneFieldAdjointCellLHS M sys K (Pi.single K ψK) ψHat δzK = rhs δzK := by
  let gFlux f (e : IntMortar ⊕ BdryMortar) (u : PolyVec d (M.cellDeg K) m) :=
    M.mortarL2Inner e (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1)
      ((M.cell K).normal f)) (oneFieldAbsStab M sys K f x.1) (evalPolyVec u x.1) 0) (ψHat e).1
  let rhsTrace : Module.Dual ℝ (PolyVec d (M.cellDeg K) m) :=
    { toFun := fun u ↦ cellFacetSumMortars M K (fun f e ↦ gFlux f (Sum.inl e) u)
        (fun f e ↦ gFlux f (Sum.inr e) u)
      map_add' := fun u₁ u₂ ↦ by
        rw [← cellFacetSumMortars_add]
        refine cellFacetSumMortars_eq_of_mortar M K (fun f e ↦ gFlux f e (u₁ + u₂))
          (fun f e ↦ gFlux f e u₁ + gFlux f e u₂) fun f e hsub ↦ ?_
        have hi := fun u ↦ int_mortar_godunov_trace M e K f hsub (hC1.continuousOn_normalFlux K f)
          (continuousOn_oneFieldAbsStab hC1 K f) u 0 (ψHat e)
        dsimp only [gFlux]; simp only [MortarMesh.mortarL2Inner_def]
        rw [← integral_add (by simpa using hi u₁) (by simpa using hi u₂)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        have ha := oneFieldGodunovFlux_add (normalFluxOp (fun k ↦ sys.A k x.1)
          ((M.cell K).normal f)) (oneFieldAbsStab M sys K f x.1)
          (evalPolyVec u₁ x.1) (evalPolyVec u₂ x.1) 0 0
        rw [add_zero] at ha; simp only [evalPolyVec_add, Pi.add_apply, ha, add_dotProduct]
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, smul_eq_mul, cellFacetSumMortars_smul]
        refine cellFacetSumMortars_eq_of_mortar M K (fun f e ↦ gFlux f e (c • u))
          (fun f e ↦ c * gFlux f e u) fun f e _ ↦ ?_
        dsimp only [gFlux]; simp only [MortarMesh.mortarL2Inner_def, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        have hs := oneFieldGodunovFlux_smul (normalFluxOp (fun k ↦ sys.A k x.1)
          ((M.cell K).normal f)) (oneFieldAbsStab M sys K f x.1) c (evalPolyVec u x.1) 0
        rw [smul_zero] at hs
        simp only [evalPolyVec_smul, Pi.smul_apply, hs, smul_dotProduct, smul_eq_mul] }
  have hrel : ∀ ψK δzK : PolyVec d (M.cellDeg K) m,
      oneFieldAdjointCellLHS M sys K (Pi.single K ψK) ψHat δzK =
        oneFieldLocalBilin M sys (oneFieldAbsStab M sys) K (hC1.cell_subset K)
          (hC1.continuousOn_comp K) (continuousOn_oneFieldAbsStab hC1 K) δzK ψK -
          rhsTrace δzK := fun ψK δzK ↦ by
    have hibp := oneField_cell_adjoint_ibp hC1 K δzK 0 (Pi.single K ψK) ψHat
    simp only [Pi.single_eq_same, cellFacetSumMortars_def, Pi.zero_apply, Submodule.coe_zero,
      M.mortarL2Inner_zero_right, Finset.sum_const_zero, add_zero, sub_zero] at hibp
    rw [oneFieldLocalBilin_apply]; dsimp only [rhsTrace, gFlux, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [cellFacetSumMortars_def] at hibp ⊢; linarith [hibp]
  obtain ⟨ψK₀, hψK₀, huniq⟩ := (oneField_local_wellPosed_abs hC1 hcoerc K).2.2 (rhs + rhsTrace)
  exact ⟨ψK₀, fun δzK ↦ by
      have := hψK₀ δzK; simp only [LinearMap.add_apply] at this; linarith [hrel ψK₀ δzK],
    fun ψK hψK ↦ huniq ψK fun δzK ↦ by
      simp only [LinearMap.add_apply]; linarith [hrel ψK δzK, hψK δzK]⟩

/-- **Well-posedness of the global adjoint one-field $hp$-HDG scheme**
(`theo:Fds_one_ad_hp_globalCon`): under `IsCellwiseC1On`, full coercivity `(A.4)`, boundary
quadratic nonnegativity `(M1)`, and `Null(A_n) = {0}` on every mortar, `oneFieldAdjointBilin`
is nondegenerate and admits a unique solution `(ψ, ψ̂)` for every right-hand side functional
`rhs`. -/
theorem oneField_adjoint_global_wellPosed [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : OneFieldFriedrichs d (Fin m)}
    {M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hC1 : IsCellwiseC1On M sys.Ω sys.A) (hcoerc : IsFullyCoercive sys)
    (hM_cont : ∀ e, ContinuousOn (M_bdry e) (M.cell (M.bdryCell e)).closedSet)
    (hM_nn : ∀ e : BdryMortar, ∀ x ∈ M.bdryGeom e, IsQuadNonneg (M_bdry e x))
    (hker_An : ∀ e : IntMortar ⊕ BdryMortar, ∀ x ∈ M.mortarGeom e, ∀ v : Fin m → ℝ,
      normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal e) *ᵥ v = 0 → v = 0) :
    let B_ad := oneFieldAdjointBilin M sys M_bdry hC1 hM_cont
    B_ad.Nondegenerate ∧ (∀ rhs : Module.Dual ℝ (oneFieldPrimalSpace M m),
      ∃! ψ : oneFieldPrimalSpace M m,
        ∀ δz : oneFieldPrimalSpace M m, B_ad ψ δz = rhs δz) := by
  have := finiteDimensional_oneFieldPrimalSpace M (m := m)
  have hwp := oneField_global_wellPosed hC1 hcoerc hM_cont hM_nn hker_An
  exact ⟨(bilinForm_nondegenerate_of_separatingLeft fun z hz ↦
    (hwp.1 0).unique hz fun w ↦ LinearMap.BilinForm.zero_left w).flip, hwp.2⟩

/-- Specialization of `oneField_adjoint_global_wellPosed` when `M_bdry` satisfies
`IsAdmissibleBdryOp` (`(M1)–(M2)`). -/
theorem oneField_adjoint_global_wellPosed_of_admissibleBdry [Fintype Cell] [Fintype IntMortar]
    [Fintype BdryMortar] {M : MortarMesh d Cell IntMortar BdryMortar}
    {sys : OneFieldFriedrichs d (Fin m)}
    {M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hC1 : IsCellwiseC1On M sys.Ω sys.A) (hcoerc : IsFullyCoercive sys)
    (hM_cont : ∀ e, ContinuousOn (M_bdry e) (M.cell (M.bdryCell e)).closedSet)
    (hAdm : ∀ e : BdryMortar, ∀ x ∈ M.bdryGeom e, IsAdmissibleBdryOp
      (normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal (Sum.inr e))) (M_bdry e x))
    (hker_An : ∀ e : IntMortar ⊕ BdryMortar, ∀ x ∈ M.mortarGeom e, ∀ v : Fin m → ℝ,
      normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal e) *ᵥ v = 0 → v = 0) :
    let B_ad := oneFieldAdjointBilin M sys M_bdry hC1 hM_cont
    B_ad.Nondegenerate ∧ (∀ rhs : Module.Dual ℝ (oneFieldPrimalSpace M m),
      ∃! ψ : oneFieldPrimalSpace M m,
        ∀ δz : oneFieldPrimalSpace M m, B_ad ψ δz = rhs δz) :=
  oneField_adjoint_global_wellPosed hC1 hcoerc hM_cont (fun e x hx ↦ (hAdm e x hx).1) hker_An

end AdjointWellPosedness

end Papers.arxiv_2304_03690
