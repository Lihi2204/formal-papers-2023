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

public import Papers.arxiv_2304_03690.DiscreteSpaces

import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# One-Field $hp$-HDG Formulation: Numerical Flux, Boundary Conditions, and Primal System

This module formalizes the discrete spaces, Godunov numerical flux, boundary condition
equivalence, and global variational formulation for the $hp$-nonconforming hybridized
discontinuous Galerkin (HDG) method for one-field Friedrichs' PDE systems (`arXiv:2304.03690v1`),
proved under standard Lean axioms.

## Main declarations

* `oneFieldGodunovFlux`, `oneFieldAbsStab`: one-field Godunov upwind numerical flux
  $A_n z + T (z - \widehat{z})$ and the standard choice $T = |A_n|$.
* `oneFieldDirichletVec`, `oneFieldBdryData`, `oneField_bdry_combined_of_inflow_outflow`,
  `oneFieldBdryCombinedLiteral`, and `exists_not_oneField_bdry_combined_literal`: inflow/outflow
  boundary equivalence and counterexample to the literal printed sign in `eq:Fds_one_hdg_bc`.
* `oneFieldPrimalSpace`, `oneFieldLocalTracePairing`, `oneFieldLocalLHS`, `oneFieldLocalBilin`,
  `oneFieldIntFluxJump`, `oneFieldBdryFlux`, `oneFieldPrimalBilin`, `oneFieldPrimalRhs`, and
  `oneFieldPrimalBilin_iff_equations`: discrete variational formulation and equivalence with the
  elementwise local, interior-skeleton, and boundary equations.

## Source correspondence

Corresponds to `arXiv:2304.03690v1`, Section 3.3.1 (`sec:Fds_one`): `eq:Fds_one_hdg_flux`,
`eq:Fds_one_hp_local`, `eq:Fds_one_hp_global`, `eq:Fds_one_Dirichlet`,
`eq:Fds_one_hdg_bc1`--`eq:Fds_one_hdg_bc`, and `eq:Fds_one_hp_hdg`.

## Formalization Notes

* In `3_hp-HDG_formulation.tex` (`arXiv:2304.03690v1`), `eq:Fds_one_hdg_bc` writes the boundary
  data term with a minus sign,
  $-\langle \frac{1}{2}(A - M)g, \widehat{w}_h \rangle_{\mathcal{E}_h^\partial}
  + \langle \frac{1}{2}(A + M)\widehat{z}_h, \widehat{w}_h \rangle_{\mathcal{E}_h^\partial}$,
  and carries that sign into `eq:Fds_one_hp_hdg_global`. Combining `eq:Fds_one_hdg_bc1` and
  `eq:Fds_one_hdg_bc2` via $A = \frac{1}{2}(A + M) + \frac{1}{2}(A - M)$ instead yields
  $+\langle \frac{1}{2}(A - M)g, \widehat{w}_h \rangle + \langle \frac{1}{2}(A + M)\widehat{z}_h,
  \widehat{w}_h \rangle$ (so `oneFieldPrimalRhs` has
  $-\langle \frac{1}{2}(A - M)g, \widehat{w}_h \rangle$). The literal minus sign fails on inflow
  (`exists_not_oneField_bdry_combined_literal`); we formalize the repaired sign in
  `oneField_bdry_combined_of_inflow_outflow` and `oneFieldPrimalRhs`.
-/

public section

noncomputable section

open MeasureTheory Module Set TauCeti Matrix
open scoped Matrix.Norms.Elementwise MatrixOrder Topology

namespace Papers.arxiv_2304_03690

/-! ### 1. Mortar and Cell Integrability Helpers -/

section Helpers

variable {d m : ℕ} {Cell IntMortar BdryMortar : Type*}

lemma contOn_evalPolyVec {deg : ℕ} (s : Set (EuclideanSpace ℝ (Fin d)))
    (u : PolyVec d deg m) : ContinuousOn (evalPolyVec u) s :=
  (contDiff_evalPolyVec (n := 0) u).continuous.continuousOn

lemma contOn_matMul {s : Set (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hA : ContinuousOn A s) (hu : ContinuousOn u s) :
    ContinuousOn (fun x ↦ A x *ᵥ u x) s :=
  continuousOn_pi.2 fun i ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
    ((continuousOn_pi.1 ((continuousOn_pi.1 hA) i) j).mul (continuousOn_pi.1 hu j))

lemma contOn_dot {s : Set (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) :
    ContinuousOn (fun x ↦ u x ⬝ᵥ v x) s :=
  continuousOn_finsetSum Finset.univ fun i _ ↦
    (continuousOn_pi.1 hu i).mul (continuousOn_pi.1 hv i)

private lemma int_mortar_cont (M : MortarMesh d Cell IntMortar BdryMortar)
    (e : IntMortar ⊕ BdryMortar) (K : Cell) (f : Fin (M.cell K).numFacets)
    (hsub : M.mortarGeom e ⊆ (M.cell K).facet f)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContinuousOn φ (M.cell K).closedSet) :
    Integrable (fun x : M.mortarGeom e ↦ φ x.1) (μHE[d - 1].comap Subtype.val) := by
  change Integrable (φ ∘ Subtype.val) (μHE[d - 1].comap Subtype.val)
  rw [← integrableOn_iff_comap_subtypeVal (M.mortarGeom_measurable e)]
  exact ((M.cell K).integrableOn_facet_of_continuousOn hφ f).mono_set hsub

lemma int_mortar_dot_cont (M : MortarMesh d Cell IntMortar BdryMortar)
    (e : IntMortar ⊕ BdryMortar) (K : Cell) (f : Fin (M.cell K).numFacets)
    (hsub : M.mortarGeom e ⊆ (M.cell K).facet f)
    {u v : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hu : ContinuousOn u (M.cell K).closedSet) (hv : ContinuousOn v (M.cell K).closedSet) :
    Integrable (fun x : M.mortarGeom e ↦ u x.1 ⬝ᵥ v x.1) (μHE[d - 1].comap Subtype.val) :=
  int_mortar_cont M e K f hsub (contOn_dot hu hv)

lemma int_mortar_matMul_trace (M : MortarMesh d Cell IntMortar BdryMortar)
    (e : IntMortar ⊕ BdryMortar) (K : Cell) (f : Fin (M.cell K).numFacets)
    (hsub : M.mortarGeom e ⊆ (M.cell K).facet f)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hA : ContinuousOn A (M.cell K).closedSet) (u v : M.TraceSpace e m) :
    Integrable (fun x : M.mortarGeom e ↦ (A x.1 *ᵥ u.1 x) ⬝ᵥ v.1 x)
      (μHE[d - 1].comap Subtype.val) := by
  obtain ⟨pu, hpu⟩ := (M.mem_traceSpace_iff).1 u.2
  obtain ⟨pv, hpv⟩ := (M.mem_traceSpace_iff).1 v.2
  have h := int_mortar_dot_cont M e K f hsub
    (contOn_matMul hA (contOn_evalPolyVec _ pu)) (contOn_evalPolyVec _ pv)
  exact h.congr (ae_of_all _ fun x ↦ by dsimp only; rw [hpu x, hpv x])

lemma int_mortar_matMul_trace_cont (M : MortarMesh d Cell IntMortar BdryMortar)
    (e : IntMortar ⊕ BdryMortar) (K : Cell) (f : Fin (M.cell K).numFacets)
    (hsub : M.mortarGeom e ⊆ (M.cell K).facet f)
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hA : ContinuousOn A (M.cell K).closedSet) (u : M.TraceSpace e m)
    {ψ : EuclideanSpace ℝ (Fin d) → Fin m → ℝ} (hψ : ContinuousOn ψ (M.cell K).closedSet) :
    Integrable (fun x : M.mortarGeom e ↦ (A x.1 *ᵥ u.1 x) ⬝ᵥ ψ x.1)
      (μHE[d - 1].comap Subtype.val) := by
  obtain ⟨pu, hpu⟩ := (M.mem_traceSpace_iff).1 u.2
  have h := int_mortar_dot_cont M e K f hsub (contOn_matMul hA (contOn_evalPolyVec _ pu)) hψ
  exact h.congr (ae_of_all _ fun x ↦ by dsimp only; rw [hpu x])

private lemma int_cell_dot_poly (K : PolyhedralCell d)
    {φ : EuclideanSpace ℝ (Fin d) → Fin m → ℝ} (hφ : IntegrableOn φ K.openSet)
    {deg : ℕ} (w : PolyVec d deg m) :
    IntegrableOn (fun x ↦ φ x ⬝ᵥ evalPolyVec w x) K.openSet := by
  have hw := (contDiff_evalPolyVec (n := 0) w).continuous
  obtain ⟨C, hC⟩ := K.isCompact_closedSet.exists_bound_of_continuousOn hw.continuousOn
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hφi := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).integrable_comp hφ
  have hwi : AEStronglyMeasurable (fun x ↦ evalPolyVec w x i) (volume.restrict K.openSet) :=
    ((continuous_apply i).comp hw).aestronglyMeasurable
  have hbd : ∀ᵐ x ∂volume.restrict K.openSet, ‖evalPolyVec w x i‖ ≤ C := by
    filter_upwards [ae_restrict_mem K.isOpen_openSet.measurableSet] with x hx
    exact (norm_le_pi_norm (evalPolyVec w x) i).trans (hC x (K.openSet_subset_closedSet hx))
  exact Integrable.mul_bdd hφi hwi hbd

private lemma int_mortar_dot_trace (M : MortarMesh d Cell IntMortar BdryMortar)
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
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hφi := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).integrable_comp hφ
  have hwi : AEStronglyMeasurable (fun x ↦ evalPolyVec pw x i)
      (μHE[d - 1].restrict (M.mortarGeom e)) :=
    ((continuous_apply i).comp hw).aestronglyMeasurable
  have hbd : ∀ᵐ x ∂μHE[d - 1].restrict (M.mortarGeom e), ‖evalPolyVec pw x i‖ ≤ C := by
    filter_upwards [ae_restrict_mem (M.mortarGeom_measurable e)] with x hx
    exact (norm_le_pi_norm (evalPolyVec pw x) i).trans
      (hC x (K.facet_subset_closedSet (M.mortarFacet e) (M.mortarGeom_subset e hx)))
  exact Integrable.mul_bdd hφi hwi hbd

lemma mortarL2Inner_add_left_of_int (M : MortarMesh d Cell IntMortar BdryMortar)
    (e : IntMortar ⊕ BdryMortar) {u₁ u₂ v : M.mortarGeom e → Fin m → ℝ}
    (h₁ : Integrable (fun x ↦ u₁ x ⬝ᵥ v x) (μHE[d - 1].comap Subtype.val))
    (h₂ : Integrable (fun x ↦ u₂ x ⬝ᵥ v x) (μHE[d - 1].comap Subtype.val)) :
    M.mortarL2Inner e (u₁ + u₂) v = M.mortarL2Inner e u₁ v + M.mortarL2Inner e u₂ v := by
  simp only [MortarMesh.mortarL2Inner_def, Pi.add_apply, add_dotProduct]
  exact integral_add h₁ h₂

lemma mortarL2Inner_add_right_of_int (M : MortarMesh d Cell IntMortar BdryMortar)
    (e : IntMortar ⊕ BdryMortar) {u v₁ v₂ : M.mortarGeom e → Fin m → ℝ}
    (h₁ : Integrable (fun x ↦ u x ⬝ᵥ v₁ x) (μHE[d - 1].comap Subtype.val))
    (h₂ : Integrable (fun x ↦ u x ⬝ᵥ v₂ x) (μHE[d - 1].comap Subtype.val)) :
    M.mortarL2Inner e u (v₁ + v₂) = M.mortarL2Inner e u v₁ + M.mortarL2Inner e u v₂ := by
  simp only [MortarMesh.mortarL2Inner_def, Pi.add_apply, dotProduct_add]
  exact integral_add h₁ h₂

lemma cellFacetSumMortars_congr [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (K : Cell)
    {g₁ g₂ : Fin (M.cell K).numFacets → IntMortar → ℝ}
    {h₁ h₂ : Fin (M.cell K).numFacets → BdryMortar → ℝ}
    (hg : ∀ f, ∀ e ∈ M.facetIntMortars K f, g₁ f e = g₂ f e)
    (hh : ∀ f, ∀ e ∈ M.facetBdryMortars K f, h₁ f e = h₂ f e) :
    cellFacetSumMortars M K g₁ h₁ = cellFacetSumMortars M K g₂ h₂ := by
  rw [cellFacetSumMortars_def, cellFacetSumMortars_def]
  exact Finset.sum_congr rfl fun f _ ↦ congrArg₂ (· + ·)
    (Finset.sum_congr rfl (hg f)) (Finset.sum_congr rfl (hh f))

lemma cellFacetSumMortars_add [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (K : Cell)
    (g₁ g₂ : Fin (M.cell K).numFacets → IntMortar → ℝ)
    (h₁ h₂ : Fin (M.cell K).numFacets → BdryMortar → ℝ) :
    cellFacetSumMortars M K (fun f e ↦ g₁ f e + g₂ f e) (fun f e ↦ h₁ f e + h₂ f e) =
      cellFacetSumMortars M K g₁ h₁ + cellFacetSumMortars M K g₂ h₂ := by
  simp only [cellFacetSumMortars_def, Finset.sum_add_distrib]
  ring

lemma cellFacetSumMortars_sub [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (K : Cell)
    (g₁ g₂ : Fin (M.cell K).numFacets → IntMortar → ℝ)
    (h₁ h₂ : Fin (M.cell K).numFacets → BdryMortar → ℝ) :
    cellFacetSumMortars M K (fun f e ↦ g₁ f e - g₂ f e) (fun f e ↦ h₁ f e - h₂ f e) =
      cellFacetSumMortars M K g₁ h₁ - cellFacetSumMortars M K g₂ h₂ := by
  simp only [cellFacetSumMortars_def, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

lemma cellFacetSumMortars_smul [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (K : Cell) (c : ℝ)
    (g : Fin (M.cell K).numFacets → IntMortar → ℝ)
    (h : Fin (M.cell K).numFacets → BdryMortar → ℝ) :
    c * cellFacetSumMortars M K g h =
      cellFacetSumMortars M K (fun f e ↦ c * g f e) (fun f e ↦ c * h f e) := by
  simp only [cellFacetSumMortars_def, Finset.mul_sum, mul_add]

lemma cellFacetSumMortars_eq_of_mortar [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (K : Cell)
    (F₁ F₂ : Fin (M.cell K).numFacets → IntMortar ⊕ BdryMortar → ℝ)
    (hF : ∀ (f : Fin (M.cell K).numFacets) (e : IntMortar ⊕ BdryMortar),
      M.mortarGeom e ⊆ (M.cell K).facet f → F₁ f e = F₂ f e) :
    cellFacetSumMortars M K (fun f e ↦ F₁ f (Sum.inl e)) (fun f e ↦ F₁ f (Sum.inr e)) =
      cellFacetSumMortars M K (fun f e ↦ F₂ f (Sum.inl e)) (fun f e ↦ F₂ f (Sum.inr e)) :=
  cellFacetSumMortars_congr M K
    (fun f e he ↦ hF f (Sum.inl e) (M.intGeom_subset_of_mem_facetIntMortars he))
    (fun f e he ↦ hF f (Sum.inr e) (M.bdryGeom_subset_of_mem_facetBdryMortars he))

end Helpers

/-! ### 2. Godunov Numerical Flux and Boundary Condition Equivalence -/

section FluxAndBdry

/-- One-field upwind HDG numerical flux `A_n z + stab * (z - zHat)` (`eq:Fds_one_hdg_flux`). -/
def oneFieldGodunovFlux {m : ℕ} (A_n stab : Matrix (Fin m) (Fin m) ℝ)
    (z zHat : Fin m → ℝ) : Fin m → ℝ :=
  A_n *ᵥ z + stab *ᵥ (z - zHat)

/-- Definitional equation for `oneFieldGodunovFlux`. -/
theorem oneFieldGodunovFlux_def {m : ℕ} (A_n stab : Matrix (Fin m) (Fin m) ℝ)
    (z zHat : Fin m → ℝ) :
    oneFieldGodunovFlux A_n stab z zHat = A_n *ᵥ z + stab *ᵥ (z - zHat) := by
  rfl

@[simp]
theorem oneFieldGodunovFlux_apply {m : ℕ} (A_n stab : Matrix (Fin m) (Fin m) ℝ)
    (z zHat : Fin m → ℝ) (i : Fin m) :
    oneFieldGodunovFlux A_n stab z zHat i = (A_n *ᵥ z) i + (stab *ᵥ (z - zHat)) i := by
  rw [oneFieldGodunovFlux_def, Pi.add_apply]

theorem oneFieldGodunovFlux_zero {m : ℕ} (A_n stab : Matrix (Fin m) (Fin m) ℝ) :
    oneFieldGodunovFlux A_n stab 0 0 = 0 := by
  simp [oneFieldGodunovFlux_def]

@[simp]
theorem oneFieldGodunovFlux_add {m : ℕ} (A_n stab : Matrix (Fin m) (Fin m) ℝ)
    (z₁ z₂ zHat₁ zHat₂ : Fin m → ℝ) :
    oneFieldGodunovFlux A_n stab (z₁ + z₂) (zHat₁ + zHat₂) =
      oneFieldGodunovFlux A_n stab z₁ zHat₁ + oneFieldGodunovFlux A_n stab z₂ zHat₂ := by
  simp only [oneFieldGodunovFlux_def, Matrix.mulVec_add, add_sub_add_comm]; abel

@[simp]
theorem oneFieldGodunovFlux_smul {m : ℕ} (A_n stab : Matrix (Fin m) (Fin m) ℝ)
    (c : ℝ) (z zHat : Fin m → ℝ) :
    oneFieldGodunovFlux A_n stab (c • z) (c • zHat) =
      c • oneFieldGodunovFlux A_n stab z zHat := by
  simp only [oneFieldGodunovFlux_def, ← smul_sub, Matrix.mulVec_smul, smul_add]

@[simp]
theorem oneFieldGodunovFlux_diag {m : ℕ} (A_n stab : Matrix (Fin m) (Fin m) ℝ) (z : Fin m → ℝ) :
    oneFieldGodunovFlux A_n stab z z = A_n *ᵥ z := by
  simp [oneFieldGodunovFlux_def]

@[simp]
theorem oneFieldGodunovFlux_zero_trace {m : ℕ} (A_n stab : Matrix (Fin m) (Fin m) ℝ)
    (z : Fin m → ℝ) : oneFieldGodunovFlux A_n stab z 0 = (A_n + stab) *ᵥ z := by
  simp [oneFieldGodunovFlux_def, Matrix.add_mulVec]

/-- Standard absolute-value Godunov stabilization `|A_n|` on cell `K`, facet `f`. -/
def oneFieldAbsStab {d m : ℕ} {Cell IntMortar BdryMortar : Type*}
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (K : Cell) (f : Fin (M.cell K).numFacets) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin m) (Fin m) ℝ :=
  CFC.abs (normalFluxOp (fun k ↦ sys.A k x) ((M.cell K).normal f))

/-- Definitional equation for `oneFieldAbsStab`. -/
theorem oneFieldAbsStab_def {d m : ℕ} {Cell IntMortar BdryMortar : Type*}
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (K : Cell) (f : Fin (M.cell K).numFacets) (x : EuclideanSpace ℝ (Fin d)) :
    oneFieldAbsStab M sys K f x =
      CFC.abs (normalFluxOp (fun k ↦ sys.A k x) ((M.cell K).normal f)) := by
  rfl

theorem continuousOn_oneFieldAbsStab {d m : ℕ} {Cell IntMortar BdryMortar : Type*}
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : OneFieldFriedrichs d (Fin m)}
    (hC1 : IsCellwiseC1On M sys.Ω sys.A) (K : Cell) (f : Fin (M.cell K).numFacets) :
    ContinuousOn (oneFieldAbsStab M sys K f) (M.cell K).closedSet := by
  rw [show oneFieldAbsStab M sys K f = fun x ↦
    CFC.abs (normalFluxOp (fun k ↦ sys.A k x) ((M.cell K).normal f)) from
    funext (oneFieldAbsStab_def M sys K f)]
  exact hC1.continuousOn_absNormalFlux K f

/-- Boundary data cutoff `g` (`eq:Fds_one_Dirichlet`): equals `gD` where `A_n - M_bdry ≠ 0`
and `0` elsewhere. -/
def oneFieldDirichletVec {d m : ℕ}
    (A_n M_bdry : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (gD : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Fin m → ℝ := by
  classical
  exact if A_n x - M_bdry x ≠ 0 then gD x else 0

/-- Definitional equation for `oneFieldDirichletVec`. -/
theorem oneFieldDirichletVec_def {d m : ℕ}
    (A_n M_bdry : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (gD : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    oneFieldDirichletVec A_n M_bdry gD x = by
      classical
      exact if A_n x - M_bdry x ≠ 0 then gD x else 0 := by
  rfl

/-- Effective boundary data vector `(A_n - M_bdry) *ᵥ g` using `oneFieldDirichletVec`. -/
def oneFieldBdryData {d m : ℕ}
    (A_n M_bdry : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (gD : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Fin m → ℝ :=
  (A_n x - M_bdry x) *ᵥ oneFieldDirichletVec A_n M_bdry gD x

/-- Definitional equation for `oneFieldBdryData`. -/
theorem oneFieldBdryData_def {d m : ℕ}
    (A_n M_bdry : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (gD : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    oneFieldBdryData A_n M_bdry gD x =
      (A_n x - M_bdry x) *ᵥ oneFieldDirichletVec A_n M_bdry gD x := by
  rfl

@[simp]
theorem oneFieldBdryData_eq_mulVec {d m : ℕ}
    (A_n M_bdry : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (gD : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    oneFieldBdryData A_n M_bdry gD x = (A_n x - M_bdry x) *ᵥ gD x := by
  classical
  rw [oneFieldBdryData_def, oneFieldDirichletVec_def]
  by_cases h : A_n x - M_bdry x = 0 <;> simp [h]

/-- **Repaired boundary condition equivalence** (`eq:Fds_one_hdg_bc` from `eq:Fds_one_hdg_bc1`
and `eq:Fds_one_hdg_bc2`): combining the inflow boundary condition
`⟨(A_n - M_bdry) ẑ, ŵ⟩_e = ⟨(A_n - M_bdry) g, ŵ⟩_e` and outflow flux consistency
`⟨flux, ŵ⟩_e = ⟨A_n ẑ, ŵ⟩_e` via `A_n = (1 / 2)(A_n - M_bdry) + (1 / 2)(A_n + M_bdry)` yields
`⟨flux, ŵ⟩_e = ⟨(1 / 2)(A_n - M_bdry) g, ŵ⟩_e + ⟨(1 / 2)(A_n + M_bdry) ẑ, ŵ⟩_e`. -/
theorem oneField_bdry_combined_of_inflow_outflow {d m : ℕ} {Cell IntMortar BdryMortar : Type*}
    (M : MortarMesh d Cell IntMortar BdryMortar) (e : BdryMortar)
    (A_n M_bdry : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hAn_cont : ContinuousOn A_n (M.cell (M.bdryCell e)).closedSet)
    (hM_cont : ContinuousOn M_bdry (M.cell (M.bdryCell e)).closedSet)
    (flux : M.mortarGeom (Sum.inr e) → Fin m → ℝ)
    (zHat wHat : M.TraceSpace (Sum.inr e) m)
    (g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (hbc1 : M.mortarL2Inner (Sum.inr e)
        (fun x ↦ (A_n x.1 - M_bdry x.1) *ᵥ zHat.1 x) wHat.1 =
      M.mortarL2Inner (Sum.inr e) (fun x ↦ (A_n x.1 - M_bdry x.1) *ᵥ g x.1) wHat.1)
    (hbc2 : M.mortarL2Inner (Sum.inr e) flux wHat.1 =
      M.mortarL2Inner (Sum.inr e) (fun x ↦ A_n x.1 *ᵥ zHat.1 x) wHat.1) :
    M.mortarL2Inner (Sum.inr e) flux wHat.1 =
      M.mortarL2Inner (Sum.inr e)
        (fun x ↦ ((1 / 2 : ℝ) • (A_n x.1 - M_bdry x.1)) *ᵥ g x.1) wHat.1 +
      M.mortarL2Inner (Sum.inr e)
        (fun x ↦ ((1 / 2 : ℝ) • (A_n x.1 + M_bdry x.1)) *ᵥ zHat.1 x) wHat.1 := by
  have hsub := int_mortar_matMul_trace M (Sum.inr e) (M.bdryCell e) (M.bdryFacet e)
    (M.bdryGeom_subset e) (A := fun x ↦ A_n x - M_bdry x) (hAn_cont.sub hM_cont) zHat wHat
  have hadd := int_mortar_matMul_trace M (Sum.inr e) (M.bdryCell e) (M.bdryFacet e)
    (M.bdryGeom_subset e) (A := fun x ↦ A_n x + M_bdry x) (hAn_cont.add hM_cont) zHat wHat
  have hsplit : (fun x : M.mortarGeom (Sum.inr e) ↦ A_n x.1 *ᵥ zHat.1 x) =
      (1 / 2 : ℝ) • ((fun x ↦ (A_n x.1 - M_bdry x.1) *ᵥ zHat.1 x) +
        (fun x ↦ (A_n x.1 + M_bdry x.1) *ᵥ zHat.1 x)) := by
    ext x i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.sub_mulVec, Matrix.add_mulVec,
      Pi.sub_apply]
    ring
  rw [hbc2, hsplit, M.mortarL2Inner_smul_left,
    mortarL2Inner_add_left_of_int M (Sum.inr e) hsub hadd, hbc1, mul_add]
  have hscale : ∀ (B : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
      (u : M.mortarGeom (Sum.inr e) → Fin m → ℝ),
      (1 / 2 : ℝ) * M.mortarL2Inner (Sum.inr e) (fun x ↦ B x.1 *ᵥ u x) wHat.1 =
        M.mortarL2Inner (Sum.inr e) (fun x ↦ ((1 / 2 : ℝ) • B x.1) *ᵥ u x) wHat.1 := fun B u ↦ by
    rw [← M.mortarL2Inner_smul_left]; congr 1; funext x
    exact (Matrix.smul_mulVec (1 / 2 : ℝ) (B x.1) (u x)).symm
  rw [hscale (fun y ↦ A_n y - M_bdry y) (fun x ↦ g x.1),
    hscale (fun y ↦ A_n y + M_bdry y) zHat.1]

/-- Literal printed boundary equation `eq:Fds_one_hdg_bc` (`3_hp-HDG_formulation.tex`, line 345)
with `-⟨(1 / 2)(A_n - M_bdry) g, ŵ⟩` on the right-hand side. -/
def oneFieldBdryCombinedLiteral {d m : ℕ} {Cell IntMortar BdryMortar : Type*}
    (M : MortarMesh d Cell IntMortar BdryMortar) (e : BdryMortar)
    (A_n M_bdry : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (flux : M.mortarGeom (Sum.inr e) → Fin m → ℝ)
    (zHat wHat : M.TraceSpace (Sum.inr e) m)
    (g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) : Prop :=
  M.mortarL2Inner (Sum.inr e) flux wHat.1 =
    -M.mortarL2Inner (Sum.inr e)
      (fun x ↦ ((1 / 2 : ℝ) • (A_n x.1 - M_bdry x.1)) *ᵥ g x.1) wHat.1 +
    M.mortarL2Inner (Sum.inr e)
      (fun x ↦ ((1 / 2 : ℝ) • (A_n x.1 + M_bdry x.1)) *ᵥ zHat.1 x) wHat.1

/-- Definitional iff for `oneFieldBdryCombinedLiteral`. -/
theorem oneFieldBdryCombinedLiteral_def {d m : ℕ} {Cell IntMortar BdryMortar : Type*}
    (M : MortarMesh d Cell IntMortar BdryMortar) (e : BdryMortar)
    (A_n M_bdry : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (flux : M.mortarGeom (Sum.inr e) → Fin m → ℝ)
    (zHat wHat : M.TraceSpace (Sum.inr e) m)
    (g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) :
    oneFieldBdryCombinedLiteral M e A_n M_bdry flux zHat wHat g ↔
      M.mortarL2Inner (Sum.inr e) flux wHat.1 =
        -M.mortarL2Inner (Sum.inr e)
          (fun x ↦ ((1 / 2 : ℝ) • (A_n x.1 - M_bdry x.1)) *ᵥ g x.1) wHat.1 +
        M.mortarL2Inner (Sum.inr e)
          (fun x ↦ ((1 / 2 : ℝ) • (A_n x.1 + M_bdry x.1)) *ᵥ zHat.1 x) wHat.1 :=
  Iff.rfl

/-- Counterexample showing that the literal sign in `eq:Fds_one_hdg_bc`
(`oneFieldBdryCombinedLiteral`) fails on the inflow edge `e = 1` of `hpNonconMesh` for constant
1-field advection `β = (1, 0)` with `M_bdry = |A_n|` and `z = ẑ = g = 1`, even though both
`eq:Fds_one_hdg_bc1` and `eq:Fds_one_hdg_bc2` hold. -/
theorem exists_not_oneField_bdry_combined_literal :
    ∃ (sys : OneFieldFriedrichs 2 (Fin 1)) (e : Fin 7)
      (z : VolumeSpace hpNonconMesh 1) (zHat wHat : hpNonconMesh.TraceSpace (Sum.inr e) 1)
      (g : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ),
      let A_n := fun x ↦ normalFluxOp (fun k ↦ sys.A k x) (hpNonconMesh.mortarNormal (Sum.inr e))
      let M_bdry := fun x ↦ CFC.abs (A_n x)
      let flux := fun x : hpNonconMesh.mortarGeom (Sum.inr e) ↦
        oneFieldGodunovFlux (A_n x.1) (M_bdry x.1)
          (evalPolyVec (z (hpNonconMesh.bdryCell e)) x.1) (zHat.1 x)
      (hpNonconMesh.mortarL2Inner (Sum.inr e)
        (fun x ↦ (A_n x.1 - M_bdry x.1) *ᵥ zHat.1 x) wHat.1 =
      hpNonconMesh.mortarL2Inner (Sum.inr e)
        (fun x ↦ (A_n x.1 - M_bdry x.1) *ᵥ g x.1) wHat.1) ∧
      (hpNonconMesh.mortarL2Inner (Sum.inr e) flux wHat.1 =
      hpNonconMesh.mortarL2Inner (Sum.inr e) (fun x ↦ A_n x.1 *ᵥ zHat.1 x) wHat.1) ∧
      ¬ oneFieldBdryCombinedLiteral hpNonconMesh e A_n M_bdry flux zHat wHat g := by
  let β₀ : Fin 2 → ℝ := ![1, 0]
  let sys := advectionOneFieldSystem Set.univ (fun _ ↦ β₀) aestronglyMeasurable_const
    ⟨‖β₀‖, ae_of_all _ fun _ ↦ le_rfl⟩
    ⟨0, ae_of_all _ fun x ↦ by
      have hv : vecDiv (fun (_ : EuclideanSpace ℝ (Fin 2)) ↦ β₀) x = 0 := by simp [vecDiv_def]
      simp [hv]⟩
  let ones : Fin 1 → ℝ := fun _ ↦ 1
  let wConst : hpNonconMesh.TraceSpace (Sum.inr (1 : Fin 7)) 1 :=
    ⟨fun _ ↦ ones, (hpNonconMesh.mem_traceSpace_iff).2
      ⟨constPolyVec 2 (hpNonconMesh.mortarDeg (Sum.inr (1 : Fin 7))) ones, fun _ ↦ by simp⟩⟩
  let zVol : VolumeSpace hpNonconMesh 1 := fun K ↦ constPolyVec 2 (hpNonconMesh.cellDeg K) ones
  refine ⟨sys, 1, zVol, wConst, wConst, fun _ ↦ ones, rfl, by simp [zVol, wConst], fun hlit ↦ ?_⟩
  rw [oneFieldBdryCombinedLiteral_def] at hlit
  have hnorm : hpNonconMesh.mortarNormal (Sum.inr (1 : Fin 7)) =
      -EuclideanSpace.single (0 : Fin 2) 1 := by
    have hbox : hpNonconMesh.mortarNormal (Sum.inr (1 : Fin 7)) =
        TauCeti.polyhedronBoxNormal (ι := Fin 2) (Sum.inr 0) :=
      PolyhedralCell.normal_box_facetIndex ![0, 0] ![1, 1]
        (by intro i; fin_cases i <;> norm_num) (Sum.inr 0)
    rw [hbox, TauCeti.polyhedronBoxNormal_inr]
  have hsysA : ∀ (x : EuclideanSpace ℝ (Fin 2)) (k : Fin 2),
      sys.A k x = (β₀ k) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun _ _ ↦ rfl
  have hAn : ∀ x, normalFluxOp (fun k ↦ sys.A k x) (hpNonconMesh.mortarNormal (Sum.inr 1)) =
      -(1 : Matrix (Fin 1) (Fin 1) ℝ) := fun x ↦ by
    rw [hnorm, normalFluxOp_def, Fin.sum_univ_two, hsysA x 0, hsysA x 1]
    ext i j; fin_cases i; fin_cases j; simp [β₀]
  have hneg : hpNonconMesh.mortarL2Inner (Sum.inr (1 : Fin 7))
      (fun _ ↦ -ones) (fun _ ↦ ones) =
      -hpNonconMesh.mortarL2Inner (Sum.inr (1 : Fin 7)) (fun _ ↦ ones) (fun _ ↦ ones) :=
    mortarL2Inner_neg_left hpNonconMesh (Sum.inr (1 : Fin 7)) (fun _ ↦ ones) (fun _ ↦ ones)
  have hwC : wConst.1 = fun _ ↦ ones := rfl
  have h1 : (fun x : hpNonconMesh.mortarGeom (Sum.inr (1 : Fin 7)) ↦
      oneFieldGodunovFlux
        (normalFluxOp (fun k ↦ sys.A k x.1) (hpNonconMesh.mortarNormal (Sum.inr 1)))
        (CFC.abs (normalFluxOp (fun k ↦ sys.A k x.1) (hpNonconMesh.mortarNormal (Sum.inr 1))))
        (evalPolyVec (zVol (hpNonconMesh.bdryCell 1)) x.1) (wConst.1 x)) = fun _ ↦ -ones := by
    ext x i; fin_cases i; simp [zVol, wConst, hAn, ones, Matrix.mulVec, dotProduct]
  have h2 : (fun x : hpNonconMesh.mortarGeom (Sum.inr (1 : Fin 7)) ↦
      ((1 / 2 : ℝ) • (normalFluxOp (fun k ↦ sys.A k x.1) (hpNonconMesh.mortarNormal (Sum.inr 1)) -
        CFC.abs (normalFluxOp (fun k ↦ sys.A k x.1)
          (hpNonconMesh.mortarNormal (Sum.inr 1))))) *ᵥ ones) = fun _ ↦ -ones := by
    ext x i; fin_cases i; simp [hAn, ones, Matrix.mulVec, dotProduct]; norm_num
  have h3 : (fun x : hpNonconMesh.mortarGeom (Sum.inr (1 : Fin 7)) ↦
      ((1 / 2 : ℝ) • (normalFluxOp (fun k ↦ sys.A k x.1) (hpNonconMesh.mortarNormal (Sum.inr 1)) +
        CFC.abs (normalFluxOp (fun k ↦ sys.A k x.1)
          (hpNonconMesh.mortarNormal (Sum.inr 1))))) *ᵥ wConst.1 x) = 0 := by
    ext x i; simp [hAn]
  rw [h1, h2, h3, hwC, hneg, hpNonconMesh.mortarL2Inner_zero_left, neg_neg, add_zero] at hlit
  have hz :
      hpNonconMesh.mortarL2Inner (Sum.inr (1 : Fin 7)) (fun _ ↦ ones) (fun _ ↦ ones) = 0 := by
    linarith
  have := congrFun (constPolyVec_eq_zero_of_mortarL2Inner_eq_zero hpNonconMesh (Sum.inr 1) hz) 0
  simp [ones] at this

end FluxAndBdry

/-! ### 3. One-Field Primal Space, Bilinear Form, and System Equivalence -/

section PrimalSystem

variable {d m : ℕ} {Cell IntMortar BdryMortar : Type*}

/-- Global discrete primal space `W_h × Ŵ_h` for the one-field $hp$-HDG scheme. -/
abbrev oneFieldPrimalSpace (M : MortarMesh d Cell IntMortar BdryMortar) (m : ℕ) : Type _ :=
  VolumeSpace M m × TraceProductSpace M m

/-- `oneFieldPrimalSpace M m` is finite-dimensional over `ℝ` when the mesh index types are
finite. -/
theorem finiteDimensional_oneFieldPrimalSpace [Finite Cell] [Finite IntMortar] [Finite BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) :
    FiniteDimensional ℝ (oneFieldPrimalSpace M m) := by
  have := finiteDimensional_volumeSpace M m
  have := finiteDimensional_traceProductSpace M m
  infer_instance

private lemma partialDeriv_evalPolyVec_add {deg : ℕ} (k : Fin d) (w₁ w₂ : PolyVec d deg m) :
    partialDeriv k (evalPolyVec (w₁ + w₂)) =
      partialDeriv k (evalPolyVec w₁) + partialDeriv k (evalPolyVec w₂) := by
  ext x j
  rw [Pi.add_apply, partialDeriv_evalPolyVec, partialDeriv_evalPolyVec, partialDeriv_evalPolyVec]
  simp [pderivPolyVec_def]

private lemma partialDeriv_evalPolyVec_smul {deg : ℕ} (k : Fin d) (c : ℝ) (w : PolyVec d deg m) :
    partialDeriv k (evalPolyVec (c • w)) = c • partialDeriv k (evalPolyVec w) := by
  ext x j
  rw [Pi.smul_apply, partialDeriv_evalPolyVec, partialDeriv_evalPolyVec]
  simp [pderivPolyVec_def]

private lemma int_cell_matMul_pderiv {K : PolyhedralCell d}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hA : ContinuousOn A K.closedSet) {deg : ℕ} (z w : PolyVec d deg m) (k : Fin d) :
    IntegrableOn (fun x ↦ (A x *ᵥ evalPolyVec z x) ⬝ᵥ partialDeriv k (evalPolyVec w) x)
      K.openSet := by
  rw [show (fun x ↦ (A x *ᵥ evalPolyVec z x) ⬝ᵥ partialDeriv k (evalPolyVec w) x) =
      fun x ↦ (A x *ᵥ evalPolyVec z x) ⬝ᵥ evalPolyVec (pderivPolyVec k w) x from by
    ext x; simp [partialDeriv_evalPolyVec]]
  exact K.integrableOn_openSet_of_continuousOn <|
    contOn_dot (contOn_matMul hA (contOn_evalPolyVec _ z))
      (contOn_evalPolyVec _ (pderivPolyVec k w))

lemma int_mortar_godunov (M : MortarMesh d Cell IntMortar BdryMortar)
    (e : IntMortar ⊕ BdryMortar) (K : Cell) (f : Fin (M.cell K).numFacets)
    (hsub : M.mortarGeom e ⊆ (M.cell K).facet f)
    {A_n stab : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hAn : ContinuousOn A_n (M.cell K).closedSet) (hstab : ContinuousOn stab (M.cell K).closedSet)
    (zK : PolyVec d (M.cellDeg K) m) (zHat : M.TraceSpace e m)
    {ψ : EuclideanSpace ℝ (Fin d) → Fin m → ℝ} (hψ : ContinuousOn ψ (M.cell K).closedSet) :
    Integrable (fun x : M.mortarGeom e ↦
        oneFieldGodunovFlux (A_n x.1) (stab x.1) (evalPolyVec zK x.1) (zHat.1 x) ⬝ᵥ ψ x.1)
      (μHE[d - 1].comap Subtype.val) := by
  obtain ⟨pz, hpz⟩ := (M.mem_traceSpace_iff).1 zHat.2
  have h := int_mortar_dot_cont M e K f hsub
    ((contOn_matMul hAn (contOn_evalPolyVec _ zK)).add
      (contOn_matMul hstab ((contOn_evalPolyVec _ zK).sub (contOn_evalPolyVec _ pz)))) hψ
  exact h.congr (ae_of_all _ fun x ↦ by simp [oneFieldGodunovFlux_def, hpz x])

lemma int_mortar_godunov_trace (M : MortarMesh d Cell IntMortar BdryMortar)
    (e : IntMortar ⊕ BdryMortar) (K : Cell) (f : Fin (M.cell K).numFacets)
    (hsub : M.mortarGeom e ⊆ (M.cell K).facet f)
    {A_n stab : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hAn : ContinuousOn A_n (M.cell K).closedSet) (hstab : ContinuousOn stab (M.cell K).closedSet)
    (zK : PolyVec d (M.cellDeg K) m) (zHat wHat : M.TraceSpace e m) :
    Integrable (fun x : M.mortarGeom e ↦
        oneFieldGodunovFlux (A_n x.1) (stab x.1) (evalPolyVec zK x.1) (zHat.1 x) ⬝ᵥ wHat.1 x)
      (μHE[d - 1].comap Subtype.val) := by
  obtain ⟨pw, hpw⟩ := (M.mem_traceSpace_iff).1 wHat.2
  exact (int_mortar_godunov M e K f hsub hAn hstab zK zHat (contOn_evalPolyVec _ pw)).congr
    (ae_of_all _ fun x ↦ by dsimp only; rw [hpw x])

private lemma contOn_normalFlux_of_comp {K : PolyhedralCell d}
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ k, ContinuousOn (A k) K.closedSet) (f : Fin K.numFacets) :
    ContinuousOn (fun x ↦ normalFluxOp (fun k ↦ A k x) (K.normal f)) K.closedSet := by
  simp only [normalFluxOp_def]
  exact continuousOn_finsetSum Finset.univ fun k _ ↦ (hA k).const_smul ((K.normal f) k)

/-- Cell-boundary numerical-flux pairing on `∂K` (`⟨A_n z_K + stab (z_K - ẑ), w_K⟩_{∂K}`)
expressed over split-sided mortars via `cellFacetSumMortars`. -/
def oneFieldLocalTracePairing [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (stab : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin m) (Fin m) ℝ)
    (K : Cell) (zK : PolyVec d (M.cellDeg K) m) (zHat : TraceProductSpace M m)
    (wK : PolyVec d (M.cellDeg K) m) : ℝ :=
  cellFacetSumMortars M K
    (fun f e ↦ M.mortarL2Inner (Sum.inl e)
      (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
        (stab K f x.1) (evalPolyVec zK x.1) ((zHat (Sum.inl e)).1 x))
      (fun x ↦ evalPolyVec wK x.1))
    (fun f e ↦ M.mortarL2Inner (Sum.inr e)
      (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
        (stab K f x.1) (evalPolyVec zK x.1) ((zHat (Sum.inr e)).1 x))
      (fun x ↦ evalPolyVec wK x.1))

/-- Definitional equation for `oneFieldLocalTracePairing`. -/
theorem oneFieldLocalTracePairing_def [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (stab : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin m) (Fin m) ℝ)
    (K : Cell) (zK : PolyVec d (M.cellDeg K) m) (zHat : TraceProductSpace M m)
    (wK : PolyVec d (M.cellDeg K) m) :
    oneFieldLocalTracePairing M sys stab K zK zHat wK =
      cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
            (stab K f x.1) (evalPolyVec zK x.1) ((zHat (Sum.inl e)).1 x))
          (fun x ↦ evalPolyVec wK x.1))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
            (stab K f x.1) (evalPolyVec zK x.1) ((zHat (Sum.inr e)).1 x))
          (fun x ↦ evalPolyVec wK x.1)) := by
  rfl

/-- Element-level local left-hand side (`eq:Fds_one_hp_local`) on cell `K`. -/
def oneFieldLocalLHS [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (stab : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin m) (Fin m) ℝ)
    (K : Cell) (zK : PolyVec d (M.cellDeg K) m) (zHat : TraceProductSpace M m)
    (wK : PolyVec d (M.cellDeg K) m) : ℝ :=
  -∑ k : Fin d, cellL2Inner (M.cell K)
      (fun x ↦ sys.A k x *ᵥ evalPolyVec zK x) (partialDeriv k (evalPolyVec wK)) +
    cellL2Inner (M.cell K) (fun x ↦ sys.G x *ᵥ evalPolyVec zK x) (evalPolyVec wK) +
    oneFieldLocalTracePairing M sys stab K zK zHat wK

/-- Definitional equation for `oneFieldLocalLHS`. -/
theorem oneFieldLocalLHS_def [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (stab : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin m) (Fin m) ℝ)
    (K : Cell) (zK : PolyVec d (M.cellDeg K) m) (zHat : TraceProductSpace M m)
    (wK : PolyVec d (M.cellDeg K) m) :
    oneFieldLocalLHS M sys stab K zK zHat wK =
      -∑ k : Fin d, cellL2Inner (M.cell K)
          (fun x ↦ sys.A k x *ᵥ evalPolyVec zK x) (partialDeriv k (evalPolyVec wK)) +
        cellL2Inner (M.cell K) (fun x ↦ sys.G x *ᵥ evalPolyVec zK x) (evalPolyVec wK) +
        oneFieldLocalTracePairing M sys stab K zK zHat wK := by
  rfl

private lemma oneFieldLocalLHS_add_left [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : OneFieldFriedrichs d (Fin m)}
    {stab : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin m) (Fin m) ℝ}
    {K : Cell} (hK : (M.cell K).openSet ⊆ sys.Ω)
    (hA_cont : ∀ k, ContinuousOn (sys.A k) (M.cell K).closedSet)
    (hstab_cont : ∀ f, ContinuousOn (stab K f) (M.cell K).closedSet)
    (z₁ z₂ : PolyVec d (M.cellDeg K) m) (zHat₁ zHat₂ : TraceProductSpace M m)
    (wK : PolyVec d (M.cellDeg K) m) :
    oneFieldLocalLHS M sys stab K (z₁ + z₂) (zHat₁ + zHat₂) wK =
      oneFieldLocalLHS M sys stab K z₁ zHat₁ wK + oneFieldLocalLHS M sys stab K z₂ zHat₂ wK := by
  have h1 : ∀ k, cellL2Inner (M.cell K) (fun x ↦ sys.A k x *ᵥ evalPolyVec (z₁ + z₂) x)
        (partialDeriv k (evalPolyVec wK)) =
      cellL2Inner (M.cell K) (fun x ↦ sys.A k x *ᵥ evalPolyVec z₁ x)
        (partialDeriv k (evalPolyVec wK)) +
      cellL2Inner (M.cell K) (fun x ↦ sys.A k x *ᵥ evalPolyVec z₂ x)
        (partialDeriv k (evalPolyVec wK)) := fun k ↦ by
    simp only [cellL2Inner_def, evalPolyVec_add, Pi.add_apply, Matrix.mulVec_add, add_dotProduct]
    exact integral_add (int_cell_matMul_pderiv (hA_cont k) z₁ wK k)
      (int_cell_matMul_pderiv (hA_cont k) z₂ wK k)
  have h2 : cellL2Inner (M.cell K) (fun x ↦ sys.G x *ᵥ evalPolyVec (z₁ + z₂) x) (evalPolyVec wK) =
      cellL2Inner (M.cell K) (fun x ↦ sys.G x *ᵥ evalPolyVec z₁ x) (evalPolyVec wK) +
      cellL2Inner (M.cell K) (fun x ↦ sys.G x *ᵥ evalPolyVec z₂ x) (evalPolyVec wK) := by
    simp only [cellL2Inner_def, evalPolyVec_add, Pi.add_apply, Matrix.mulVec_add, add_dotProduct]
    exact integral_add (integrableOn_matMul_evalPolyVec (M.cell K) hK sys.G_meas sys.G_bdd z₁ wK)
      (integrableOn_matMul_evalPolyVec (M.cell K) hK sys.G_meas sys.G_bdd z₂ wK)
  have h3 : oneFieldLocalTracePairing M sys stab K (z₁ + z₂) (zHat₁ + zHat₂) wK =
      oneFieldLocalTracePairing M sys stab K z₁ zHat₁ wK +
        oneFieldLocalTracePairing M sys stab K z₂ zHat₂ wK := by
    rw [oneFieldLocalTracePairing_def, oneFieldLocalTracePairing_def, oneFieldLocalTracePairing_def,
      ← cellFacetSumMortars_add]
    refine cellFacetSumMortars_eq_of_mortar M K
      (fun f (e : IntMortar ⊕ BdryMortar) ↦ M.mortarL2Inner e
        (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
          (stab K f x.1) (evalPolyVec (z₁ + z₂) x.1) (((zHat₁ + zHat₂) e).1 x))
        (fun x ↦ evalPolyVec wK x.1))
      (fun f (e : IntMortar ⊕ BdryMortar) ↦
        M.mortarL2Inner e
          (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
            (stab K f x.1) (evalPolyVec z₁ x.1) ((zHat₁ e).1 x))
          (fun x ↦ evalPolyVec wK x.1) +
        M.mortarL2Inner e
          (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
            (stab K f x.1) (evalPolyVec z₂ x.1) ((zHat₂ e).1 x))
          (fun x ↦ evalPolyVec wK x.1))
      fun f e hsub ↦ ?_
    simp only [MortarMesh.mortarL2Inner_def, evalPolyVec_add, Pi.add_apply, Submodule.coe_add,
      oneFieldGodunovFlux_add, add_dotProduct]
    exact integral_add
      (int_mortar_godunov M e K f hsub (contOn_normalFlux_of_comp hA_cont f) (hstab_cont f)
        z₁ (zHat₁ e) (contOn_evalPolyVec _ wK))
      (int_mortar_godunov M e K f hsub (contOn_normalFlux_of_comp hA_cont f) (hstab_cont f)
        z₂ (zHat₂ e) (contOn_evalPolyVec _ wK))
  simp only [oneFieldLocalLHS_def, h2, h3]
  rw [Finset.sum_congr rfl fun k _ ↦ h1 k, Finset.sum_add_distrib]
  ring

private lemma oneFieldLocalLHS_smul_left [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (stab : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin m) (Fin m) ℝ)
    (K : Cell) (c : ℝ) (zK : PolyVec d (M.cellDeg K) m) (zHat : TraceProductSpace M m)
    (wK : PolyVec d (M.cellDeg K) m) :
    oneFieldLocalLHS M sys stab K (c • zK) (c • zHat) wK =
      c * oneFieldLocalLHS M sys stab K zK zHat wK := by
  simp only [oneFieldLocalLHS_def, oneFieldLocalTracePairing_def, cellFacetSumMortars_def,
    cellL2Inner_def, MortarMesh.mortarL2Inner_def, evalPolyVec_smul, Pi.smul_apply,
    Submodule.coe_smul, Matrix.mulVec_smul, oneFieldGodunovFlux_smul, smul_dotProduct,
    smul_eq_mul, integral_const_mul, ← Finset.mul_sum, ← mul_add]
  ring

private lemma oneFieldLocalLHS_add_right [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : OneFieldFriedrichs d (Fin m)}
    {stab : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin m) (Fin m) ℝ}
    {K : Cell} (hK : (M.cell K).openSet ⊆ sys.Ω)
    (hA_cont : ∀ k, ContinuousOn (sys.A k) (M.cell K).closedSet)
    (hstab_cont : ∀ f, ContinuousOn (stab K f) (M.cell K).closedSet)
    (zK : PolyVec d (M.cellDeg K) m) (zHat : TraceProductSpace M m)
    (w₁ w₂ : PolyVec d (M.cellDeg K) m) :
    oneFieldLocalLHS M sys stab K zK zHat (w₁ + w₂) =
      oneFieldLocalLHS M sys stab K zK zHat w₁ + oneFieldLocalLHS M sys stab K zK zHat w₂ := by
  have h1 : ∀ k, cellL2Inner (M.cell K) (fun x ↦ sys.A k x *ᵥ evalPolyVec zK x)
        (partialDeriv k (evalPolyVec (w₁ + w₂))) =
      cellL2Inner (M.cell K) (fun x ↦ sys.A k x *ᵥ evalPolyVec zK x)
        (partialDeriv k (evalPolyVec w₁)) +
      cellL2Inner (M.cell K) (fun x ↦ sys.A k x *ᵥ evalPolyVec zK x)
        (partialDeriv k (evalPolyVec w₂)) := fun k ↦ by
    simp only [cellL2Inner_def, partialDeriv_evalPolyVec_add, Pi.add_apply, dotProduct_add]
    exact integral_add (int_cell_matMul_pderiv (hA_cont k) zK w₁ k)
      (int_cell_matMul_pderiv (hA_cont k) zK w₂ k)
  have h2 : cellL2Inner (M.cell K) (fun x ↦ sys.G x *ᵥ evalPolyVec zK x) (evalPolyVec (w₁ + w₂)) =
      cellL2Inner (M.cell K) (fun x ↦ sys.G x *ᵥ evalPolyVec zK x) (evalPolyVec w₁) +
      cellL2Inner (M.cell K) (fun x ↦ sys.G x *ᵥ evalPolyVec zK x) (evalPolyVec w₂) := by
    simp only [cellL2Inner_def, evalPolyVec_add, Pi.add_apply, dotProduct_add]
    exact integral_add (integrableOn_matMul_evalPolyVec (M.cell K) hK sys.G_meas sys.G_bdd zK w₁)
      (integrableOn_matMul_evalPolyVec (M.cell K) hK sys.G_meas sys.G_bdd zK w₂)
  have h3 : oneFieldLocalTracePairing M sys stab K zK zHat (w₁ + w₂) =
      oneFieldLocalTracePairing M sys stab K zK zHat w₁ +
        oneFieldLocalTracePairing M sys stab K zK zHat w₂ := by
    rw [oneFieldLocalTracePairing_def, oneFieldLocalTracePairing_def, oneFieldLocalTracePairing_def,
      ← cellFacetSumMortars_add]
    refine cellFacetSumMortars_eq_of_mortar M K
      (fun f (e : IntMortar ⊕ BdryMortar) ↦ M.mortarL2Inner e
        (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
          (stab K f x.1) (evalPolyVec zK x.1) ((zHat e).1 x))
        (fun x ↦ evalPolyVec (w₁ + w₂) x.1))
      (fun f (e : IntMortar ⊕ BdryMortar) ↦
        M.mortarL2Inner e
          (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
            (stab K f x.1) (evalPolyVec zK x.1) ((zHat e).1 x))
          (fun x ↦ evalPolyVec w₁ x.1) +
        M.mortarL2Inner e
          (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
            (stab K f x.1) (evalPolyVec zK x.1) ((zHat e).1 x))
          (fun x ↦ evalPolyVec w₂ x.1))
      fun f e hsub ↦ ?_
    simp only [MortarMesh.mortarL2Inner_def, evalPolyVec_add, Pi.add_apply, dotProduct_add]
    exact integral_add
      (int_mortar_godunov M e K f hsub (contOn_normalFlux_of_comp hA_cont f) (hstab_cont f)
        zK (zHat e) (contOn_evalPolyVec _ w₁))
      (int_mortar_godunov M e K f hsub (contOn_normalFlux_of_comp hA_cont f) (hstab_cont f)
        zK (zHat e) (contOn_evalPolyVec _ w₂))
  simp only [oneFieldLocalLHS_def, h2, h3]
  rw [Finset.sum_congr rfl fun k _ ↦ h1 k, Finset.sum_add_distrib]
  ring

private lemma oneFieldLocalLHS_smul_right [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (stab : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin m) (Fin m) ℝ)
    (K : Cell) (zK : PolyVec d (M.cellDeg K) m) (zHat : TraceProductSpace M m)
    (c : ℝ) (wK : PolyVec d (M.cellDeg K) m) :
    oneFieldLocalLHS M sys stab K zK zHat (c • wK) =
      c * oneFieldLocalLHS M sys stab K zK zHat wK := by
  simp only [oneFieldLocalLHS_def, oneFieldLocalTracePairing_def, cellFacetSumMortars_def,
    cellL2Inner_def, MortarMesh.mortarL2Inner_def]
  simp_rw [partialDeriv_evalPolyVec_smul]
  simp only [evalPolyVec_smul, Pi.smul_apply, dotProduct_smul, smul_eq_mul, integral_const_mul,
    ← Finset.mul_sum, ← mul_add]
  ring

@[simp]
private lemma oneFieldLocalLHS_zero_right [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (stab : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin m) (Fin m) ℝ)
    (K : Cell) (zK : PolyVec d (M.cellDeg K) m) (zHat : TraceProductSpace M m) :
    oneFieldLocalLHS M sys stab K zK zHat 0 = 0 := by
  simpa using oneFieldLocalLHS_smul_right M sys stab K zK zHat 0 0

/-- Cell-level local bilinear form on `PolyVec d (M.cellDeg K) m` (homogeneous trace `ẑ = 0`).
-/
def oneFieldLocalBilin [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (stab : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin m) (Fin m) ℝ)
    (K : Cell) (hK : (M.cell K).openSet ⊆ sys.Ω)
    (hA_cont : ∀ k, ContinuousOn (sys.A k) (M.cell K).closedSet)
    (hstab_cont : ∀ f, ContinuousOn (stab K f) (M.cell K).closedSet) :
    LinearMap.BilinForm ℝ (PolyVec d (M.cellDeg K) m) where
  toFun zK :=
    { toFun := fun wK ↦ oneFieldLocalLHS M sys stab K zK 0 wK
      map_add' := fun w₁ w₂ ↦ oneFieldLocalLHS_add_right hK hA_cont hstab_cont zK 0 w₁ w₂
      map_smul' := fun c w ↦ oneFieldLocalLHS_smul_right M sys stab K zK 0 c w }
  map_add' z₁ z₂ := LinearMap.ext fun wK ↦ by
    simpa using oneFieldLocalLHS_add_left hK hA_cont hstab_cont z₁ z₂ 0 0 wK
  map_smul' c z := LinearMap.ext fun wK ↦ by
    simpa using oneFieldLocalLHS_smul_left M sys stab K c z 0 wK

@[simp]
theorem oneFieldLocalBilin_apply [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (stab : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin m) (Fin m) ℝ)
    (K : Cell) (hK : (M.cell K).openSet ⊆ sys.Ω)
    (hA_cont : ∀ k, ContinuousOn (sys.A k) (M.cell K).closedSet)
    (hstab_cont : ∀ f, ContinuousOn (stab K f) (M.cell K).closedSet)
    (zK wK : PolyVec d (M.cellDeg K) m) :
    oneFieldLocalBilin M sys stab K hK hA_cont hstab_cont zK wK =
      oneFieldLocalLHS M sys stab K zK 0 wK := by
  rfl

/-- Interior mortar numerical-flux jump pairing `⟨⟦F⟧_e, ŵ_e⟩_e` (`eq:Fds_one_hp_global`). -/
def oneFieldIntFluxJump (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : OneFieldFriedrichs d (Fin m))
    (z : VolumeSpace M m) (zHat : TraceProductSpace M m) (e : IntMortar)
    (wHat : M.TraceSpace (Sum.inl e) m) : ℝ :=
  M.mortarL2Inner (Sum.inl e)
    (fun x ↦
      oneFieldGodunovFlux
        (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell (M.intLeftCell e)).normal (M.intLeftFacet e)))
        (oneFieldAbsStab M sys (M.intLeftCell e) (M.intLeftFacet e) x.1)
        (evalPolyVec (z (M.intLeftCell e)) x.1) ((zHat (Sum.inl e)).1 x) +
      oneFieldGodunovFlux
        (normalFluxOp (fun k ↦ sys.A k x.1)
          ((M.cell (M.intRightCell e)).normal (M.intRightFacet e)))
        (oneFieldAbsStab M sys (M.intRightCell e) (M.intRightFacet e) x.1)
        (evalPolyVec (z (M.intRightCell e)) x.1) ((zHat (Sum.inl e)).1 x))
    wHat.1

/-- Definitional equation for `oneFieldIntFluxJump`. -/
theorem oneFieldIntFluxJump_def (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : OneFieldFriedrichs d (Fin m))
    (z : VolumeSpace M m) (zHat : TraceProductSpace M m) (e : IntMortar)
    (wHat : M.TraceSpace (Sum.inl e) m) :
    oneFieldIntFluxJump M sys z zHat e wHat =
      M.mortarL2Inner (Sum.inl e)
        (fun x ↦
          oneFieldGodunovFlux
            (normalFluxOp (fun k ↦ sys.A k x.1)
              ((M.cell (M.intLeftCell e)).normal (M.intLeftFacet e)))
            (oneFieldAbsStab M sys (M.intLeftCell e) (M.intLeftFacet e) x.1)
            (evalPolyVec (z (M.intLeftCell e)) x.1) ((zHat (Sum.inl e)).1 x) +
          oneFieldGodunovFlux
            (normalFluxOp (fun k ↦ sys.A k x.1)
              ((M.cell (M.intRightCell e)).normal (M.intRightFacet e)))
            (oneFieldAbsStab M sys (M.intRightCell e) (M.intRightFacet e) x.1)
            (evalPolyVec (z (M.intRightCell e)) x.1) ((zHat (Sum.inl e)).1 x))
        wHat.1 := by
  rfl

/-- Boundary mortar numerical-flux pairing `⟨F_e, ŵ_e⟩_e` (`eq:Fds_one_hdg_bc`). -/
def oneFieldBdryFlux (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : OneFieldFriedrichs d (Fin m))
    (z : VolumeSpace M m) (zHat : TraceProductSpace M m) (e : BdryMortar)
    (wHat : M.TraceSpace (Sum.inr e) m) : ℝ :=
  M.mortarL2Inner (Sum.inr e)
    (fun x ↦ oneFieldGodunovFlux
      (normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)))
      (oneFieldAbsStab M sys (M.bdryCell e) (M.bdryFacet e) x.1)
      (evalPolyVec (z (M.bdryCell e)) x.1) ((zHat (Sum.inr e)).1 x))
    wHat.1

/-- Definitional equation for `oneFieldBdryFlux`. -/
theorem oneFieldBdryFlux_def (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : OneFieldFriedrichs d (Fin m))
    (z : VolumeSpace M m) (zHat : TraceProductSpace M m) (e : BdryMortar)
    (wHat : M.TraceSpace (Sum.inr e) m) :
    oneFieldBdryFlux M sys z zHat e wHat =
      M.mortarL2Inner (Sum.inr e)
        (fun x ↦ oneFieldGodunovFlux
          (normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)))
          (oneFieldAbsStab M sys (M.bdryCell e) (M.bdryFacet e) x.1)
          (evalPolyVec (z (M.bdryCell e)) x.1) ((zHat (Sum.inr e)).1 x))
        wHat.1 := by
  rfl

private lemma int_intFluxJump {M : MortarMesh d Cell IntMortar BdryMortar}
    {sys : OneFieldFriedrichs d (Fin m)} (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (z : VolumeSpace M m) (zHat : TraceProductSpace M m) (e : IntMortar)
    (wHat : M.TraceSpace (Sum.inl e) m) :
    Integrable (fun x : M.mortarGeom (Sum.inl e) ↦
      (oneFieldGodunovFlux
        (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell (M.intLeftCell e)).normal (M.intLeftFacet e)))
        (oneFieldAbsStab M sys (M.intLeftCell e) (M.intLeftFacet e) x.1)
        (evalPolyVec (z (M.intLeftCell e)) x.1) ((zHat (Sum.inl e)).1 x) +
      oneFieldGodunovFlux
        (normalFluxOp (fun k ↦ sys.A k x.1)
          ((M.cell (M.intRightCell e)).normal (M.intRightFacet e)))
        (oneFieldAbsStab M sys (M.intRightCell e) (M.intRightFacet e) x.1)
        (evalPolyVec (z (M.intRightCell e)) x.1) ((zHat (Sum.inl e)).1 x)) ⬝ᵥ wHat.1 x)
      (μHE[d - 1].comap Subtype.val) := by
  have hL := int_mortar_godunov_trace M (Sum.inl e) (M.intLeftCell e) (M.intLeftFacet e)
    (M.intGeom_subset_left e) (hC1.continuousOn_normalFlux (M.intLeftCell e) (M.intLeftFacet e))
    (continuousOn_oneFieldAbsStab hC1 (M.intLeftCell e) (M.intLeftFacet e))
    (z (M.intLeftCell e)) (zHat (Sum.inl e)) wHat
  have hR := int_mortar_godunov_trace M (Sum.inl e) (M.intRightCell e) (M.intRightFacet e)
    (M.intGeom_subset_right e) (hC1.continuousOn_normalFlux (M.intRightCell e) (M.intRightFacet e))
    (continuousOn_oneFieldAbsStab hC1 (M.intRightCell e) (M.intRightFacet e))
    (z (M.intRightCell e)) (zHat (Sum.inl e)) wHat
  exact (hL.add hR).congr (ae_of_all _ fun _ ↦ (add_dotProduct _ _ _).symm)

private lemma oneFieldIntFluxJump_add_left {M : MortarMesh d Cell IntMortar BdryMortar}
    {sys : OneFieldFriedrichs d (Fin m)} (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (z₁ z₂ : VolumeSpace M m) (zHat₁ zHat₂ : TraceProductSpace M m) (e : IntMortar)
    (wHat : M.TraceSpace (Sum.inl e) m) :
    oneFieldIntFluxJump M sys (z₁ + z₂) (zHat₁ + zHat₂) e wHat =
      oneFieldIntFluxJump M sys z₁ zHat₁ e wHat + oneFieldIntFluxJump M sys z₂ zHat₂ e wHat := by
  have h1 := int_intFluxJump hC1 z₁ zHat₁ e wHat
  have h2 := int_intFluxJump hC1 z₂ zHat₂ e wHat
  rw [oneFieldIntFluxJump_def, oneFieldIntFluxJump_def, oneFieldIntFluxJump_def,
    ← mortarL2Inner_add_left_of_int M (Sum.inl e) h1 h2]
  congr 1; ext x i
  simp only [Pi.add_apply, evalPolyVec_add, Submodule.coe_add, oneFieldGodunovFlux_add]
  ring

private lemma oneFieldIntFluxJump_add_right {M : MortarMesh d Cell IntMortar BdryMortar}
    {sys : OneFieldFriedrichs d (Fin m)} (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (z : VolumeSpace M m) (zHat : TraceProductSpace M m) (e : IntMortar)
    (w₁ w₂ : M.TraceSpace (Sum.inl e) m) :
    oneFieldIntFluxJump M sys z zHat e (w₁ + w₂) =
      oneFieldIntFluxJump M sys z zHat e w₁ + oneFieldIntFluxJump M sys z zHat e w₂ :=
  mortarL2Inner_add_right_of_int M (Sum.inl e)
    (int_intFluxJump hC1 z zHat e w₁) (int_intFluxJump hC1 z zHat e w₂)

private lemma oneFieldBdryFlux_add_left {M : MortarMesh d Cell IntMortar BdryMortar}
    {sys : OneFieldFriedrichs d (Fin m)} (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (z₁ z₂ : VolumeSpace M m) (zHat₁ zHat₂ : TraceProductSpace M m) (e : BdryMortar)
    (wHat : M.TraceSpace (Sum.inr e) m) :
    oneFieldBdryFlux M sys (z₁ + z₂) (zHat₁ + zHat₂) e wHat =
      oneFieldBdryFlux M sys z₁ zHat₁ e wHat + oneFieldBdryFlux M sys z₂ zHat₂ e wHat := by
  have h1 := int_mortar_godunov_trace M (Sum.inr e) (M.bdryCell e) (M.bdryFacet e)
    (M.bdryGeom_subset e) (hC1.continuousOn_normalFlux (M.bdryCell e) (M.bdryFacet e))
    (continuousOn_oneFieldAbsStab hC1 (M.bdryCell e) (M.bdryFacet e))
    (z₁ (M.bdryCell e)) (zHat₁ (Sum.inr e)) wHat
  have h2 := int_mortar_godunov_trace M (Sum.inr e) (M.bdryCell e) (M.bdryFacet e)
    (M.bdryGeom_subset e) (hC1.continuousOn_normalFlux (M.bdryCell e) (M.bdryFacet e))
    (continuousOn_oneFieldAbsStab hC1 (M.bdryCell e) (M.bdryFacet e))
    (z₂ (M.bdryCell e)) (zHat₂ (Sum.inr e)) wHat
  simp only [oneFieldBdryFlux_def, MortarMesh.mortarL2Inner_def, Pi.add_apply, evalPolyVec_add,
    Submodule.coe_add, oneFieldGodunovFlux_add, add_dotProduct]
  exact integral_add h1 h2

private lemma oneFieldBdryFlux_add_right {M : MortarMesh d Cell IntMortar BdryMortar}
    {sys : OneFieldFriedrichs d (Fin m)} (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (z : VolumeSpace M m) (zHat : TraceProductSpace M m) (e : BdryMortar)
    (w₁ w₂ : M.TraceSpace (Sum.inr e) m) :
    oneFieldBdryFlux M sys z zHat e (w₁ + w₂) =
      oneFieldBdryFlux M sys z zHat e w₁ + oneFieldBdryFlux M sys z zHat e w₂ :=
  mortarL2Inner_add_right_of_int M (Sum.inr e)
    (int_mortar_godunov_trace M (Sum.inr e) (M.bdryCell e) (M.bdryFacet e)
      (M.bdryGeom_subset e) (hC1.continuousOn_normalFlux (M.bdryCell e) (M.bdryFacet e))
      (continuousOn_oneFieldAbsStab hC1 (M.bdryCell e) (M.bdryFacet e))
      (z (M.bdryCell e)) (zHat (Sum.inr e)) w₁)
    (int_mortar_godunov_trace M (Sum.inr e) (M.bdryCell e) (M.bdryFacet e)
      (M.bdryGeom_subset e) (hC1.continuousOn_normalFlux (M.bdryCell e) (M.bdryFacet e))
      (continuousOn_oneFieldAbsStab hC1 (M.bdryCell e) (M.bdryFacet e))
      (z (M.bdryCell e)) (zHat (Sum.inr e)) w₂)

@[simp]
private lemma oneFieldIntFluxJump_zero_right (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : OneFieldFriedrichs d (Fin m)) (z : VolumeSpace M m) (zHat : TraceProductSpace M m)
    (e : IntMortar) : oneFieldIntFluxJump M sys z zHat e 0 = 0 :=
  M.mortarL2Inner_zero_right (Sum.inl e) _

@[simp]
private lemma oneFieldBdryFlux_zero_right (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys : OneFieldFriedrichs d (Fin m)) (z : VolumeSpace M m) (zHat : TraceProductSpace M m)
    (e : BdryMortar) : oneFieldBdryFlux M sys z zHat e 0 = 0 :=
  M.mortarL2Inner_zero_right (Sum.inr e) _

/-- Underlying scalar pairing for the complete one-field $hp$-HDG system (`eq:Fds_one_hp_hdg`,
repaired boundary sign). -/
def oneFieldPrimalBilinFun [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (z w : oneFieldPrimalSpace M m) : ℝ :=
  (∑ K : Cell, oneFieldLocalLHS M sys (oneFieldAbsStab M sys) K (z.1 K) z.2 (w.1 K)) -
    (∑ e : IntMortar, oneFieldIntFluxJump M sys z.1 z.2 e (w.2 (Sum.inl e))) -
    (∑ e : BdryMortar, oneFieldBdryFlux M sys z.1 z.2 e (w.2 (Sum.inr e))) +
    ∑ e : BdryMortar, M.mortarL2Inner (Sum.inr e)
      (fun x ↦ ((1 / 2 : ℝ) •
        (normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) +
          M_bdry e x.1)) *ᵥ (z.2 (Sum.inr e)).1 x)
      (w.2 (Sum.inr e)).1

/-- Complete one-field $hp$-HDG global bilinear form (`LinearMap.BilinForm`) on
`oneFieldPrimalSpace M m`. -/
def oneFieldPrimalBilin [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (hM_cont : ∀ e, ContinuousOn (M_bdry e) (M.cell (M.bdryCell e)).closedSet) :
    LinearMap.BilinForm ℝ (oneFieldPrimalSpace M m) where
  toFun z :=
    { toFun := fun w ↦ oneFieldPrimalBilinFun M sys M_bdry z w
      map_add' := fun w₁ w₂ ↦ by
        simp only [oneFieldPrimalBilinFun, Prod.fst_add, Prod.snd_add, Pi.add_apply]
        have h1 : ∀ K, oneFieldLocalLHS M sys (oneFieldAbsStab M sys) K (z.1 K) z.2
            (w₁.1 K + w₂.1 K) = _ := fun K ↦
          oneFieldLocalLHS_add_right (hC1.cell_subset K) (hC1.continuousOn_comp K)
            (continuousOn_oneFieldAbsStab hC1 K) (z.1 K) z.2 (w₁.1 K) (w₂.1 K)
        have h4 : ∀ e, M.mortarL2Inner (Sum.inr e)
            (fun x ↦ ((1 / 2 : ℝ) •
              (normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) +
                M_bdry e x.1)) *ᵥ (z.2 (Sum.inr e)).1 x)
            ((w₁.2 (Sum.inr e) + w₂.2 (Sum.inr e)).1) = _ := fun e ↦ by
          have hc : ContinuousOn (fun x ↦ (1 / 2 : ℝ) •
              (normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal (Sum.inr e)) + M_bdry e x))
              (M.cell (M.bdryCell e)).closedSet :=
            ((hC1.continuousOn_normalFlux (M.bdryCell e) (M.bdryFacet e)).add
              (hM_cont e)).const_smul (1 / 2 : ℝ)
          exact mortarL2Inner_add_right_of_int M (Sum.inr e)
            (int_mortar_matMul_trace M (Sum.inr e) (M.bdryCell e) (M.bdryFacet e)
              (M.bdryGeom_subset e) hc (z.2 (Sum.inr e)) (w₁.2 (Sum.inr e)))
            (int_mortar_matMul_trace M (Sum.inr e) (M.bdryCell e) (M.bdryFacet e)
              (M.bdryGeom_subset e) hc (z.2 (Sum.inr e)) (w₂.2 (Sum.inr e)))
        simp_rw [h1, oneFieldIntFluxJump_add_right hC1, oneFieldBdryFlux_add_right hC1, h4,
          Finset.sum_add_distrib]
        ring
      map_smul' := fun c w ↦ by
        simp only [oneFieldPrimalBilinFun, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          oneFieldLocalLHS_smul_right, oneFieldIntFluxJump_def, oneFieldBdryFlux_def,
          Submodule.coe_smul, mortarL2Inner_smul_right, ← Finset.mul_sum, RingHom.id_apply,
          smul_eq_mul]
        ring }
  map_add' z₁ z₂ := LinearMap.ext fun w ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, oneFieldPrimalBilinFun,
      Prod.fst_add, Prod.snd_add, Pi.add_apply]
    have h1 : ∀ K, oneFieldLocalLHS M sys (oneFieldAbsStab M sys) K (z₁.1 K + z₂.1 K)
        (z₁.2 + z₂.2) (w.1 K) = _ := fun K ↦
      oneFieldLocalLHS_add_left (hC1.cell_subset K) (hC1.continuousOn_comp K)
        (continuousOn_oneFieldAbsStab hC1 K) (z₁.1 K) (z₂.1 K) z₁.2 z₂.2 (w.1 K)
    have h4 : ∀ e, M.mortarL2Inner (Sum.inr e)
        (fun x ↦ ((1 / 2 : ℝ) •
          (normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) +
            M_bdry e x.1)) *ᵥ ((z₁.2 (Sum.inr e) + z₂.2 (Sum.inr e)).1 x))
        (w.2 (Sum.inr e)).1 = _ := fun e ↦ by
      have hc : ContinuousOn (fun x ↦ (1 / 2 : ℝ) •
          (normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal (Sum.inr e)) + M_bdry e x))
          (M.cell (M.bdryCell e)).closedSet :=
        ((hC1.continuousOn_normalFlux (M.bdryCell e) (M.bdryFacet e)).add
          (hM_cont e)).const_smul (1 / 2 : ℝ)
      simp only [Submodule.coe_add, Pi.add_apply, Matrix.mulVec_add]
      exact mortarL2Inner_add_left_of_int M (Sum.inr e)
        (int_mortar_matMul_trace M (Sum.inr e) (M.bdryCell e) (M.bdryFacet e)
          (M.bdryGeom_subset e) hc (z₁.2 (Sum.inr e)) (w.2 (Sum.inr e)))
        (int_mortar_matMul_trace M (Sum.inr e) (M.bdryCell e) (M.bdryFacet e)
          (M.bdryGeom_subset e) hc (z₂.2 (Sum.inr e)) (w.2 (Sum.inr e)))
    simp_rw [h1, oneFieldIntFluxJump_add_left hC1, oneFieldBdryFlux_add_left hC1, h4,
      Finset.sum_add_distrib]
    ring
  map_smul' c z := LinearMap.ext fun w ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, oneFieldPrimalBilinFun, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      oneFieldLocalLHS_smul_left, oneFieldIntFluxJump_def, oneFieldBdryFlux_def,
      MortarMesh.mortarL2Inner_def, evalPolyVec_smul, Submodule.coe_smul, oneFieldGodunovFlux_smul,
      ← smul_add, Matrix.mulVec_smul, smul_dotProduct, integral_const_mul, ← Finset.mul_sum]
    ring

/-- Definitional equation for `oneFieldPrimalBilin`. -/
theorem oneFieldPrimalBilin_def [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (hM_cont : ∀ e, ContinuousOn (M_bdry e) (M.cell (M.bdryCell e)).closedSet)
    (z w : oneFieldPrimalSpace M m) :
    oneFieldPrimalBilin M sys M_bdry hC1 hM_cont z w = oneFieldPrimalBilinFun M sys M_bdry z w := by
  rfl

@[simp]
theorem oneFieldPrimalBilin_apply [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (hM_cont : ∀ e, ContinuousOn (M_bdry e) (M.cell (M.bdryCell e)).closedSet)
    (z w : oneFieldPrimalSpace M m) :
    oneFieldPrimalBilin M sys M_bdry hC1 hM_cont z w =
      (∑ K : Cell, oneFieldLocalLHS M sys (oneFieldAbsStab M sys) K (z.1 K) z.2 (w.1 K)) -
        (∑ e : IntMortar, oneFieldIntFluxJump M sys z.1 z.2 e (w.2 (Sum.inl e))) -
        (∑ e : BdryMortar, oneFieldBdryFlux M sys z.1 z.2 e (w.2 (Sum.inr e))) +
        ∑ e : BdryMortar, M.mortarL2Inner (Sum.inr e)
          (fun x ↦ ((1 / 2 : ℝ) •
            (normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) +
              M_bdry e x.1)) *ᵥ (z.2 (Sum.inr e)).1 x)
          (w.2 (Sum.inr e)).1 := by
  rfl

/-- Underlying scalar functional for the one-field $hp$-HDG right-hand side
(`(f, w)_{T_h} - ⟨(1 / 2)(A_n - M_bdry) g, ŵ⟩_{E_h^∂}`, repaired boundary sign). -/
def oneFieldPrimalRhsFun [Fintype Cell] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (f : Cell → EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) (w : oneFieldPrimalSpace M m) : ℝ :=
  meshL2Inner M f (fun K ↦ evalPolyVec (w.1 K)) -
    ∑ e : BdryMortar, M.mortarL2Inner (Sum.inr e)
      (fun x ↦ ((1 / 2 : ℝ) •
        (normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) -
          M_bdry e x.1)) *ᵥ g x.1)
      (w.2 (Sum.inr e)).1

/-- Complete one-field $hp$-HDG right-hand side functional (`Module.Dual`). -/
def oneFieldPrimalRhs [Fintype Cell] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (f : Cell → EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (hf_int : ∀ K : Cell, IntegrableOn (f K) (M.cell K).openSet)
    (g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (hg_int : ∀ e : BdryMortar, IntegrableOn
      (fun x ↦ ((1 / 2 : ℝ) •
        (normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal (Sum.inr e)) -
          M_bdry e x)) *ᵥ g x)
      (M.bdryGeom e) μHE[d - 1]) :
    Module.Dual ℝ (oneFieldPrimalSpace M m) where
  toFun := oneFieldPrimalRhsFun M sys M_bdry f g
  map_add' w₁ w₂ := by
    simp only [oneFieldPrimalRhsFun, meshL2Inner_def, cellL2Inner_def, Prod.fst_add, Prod.snd_add,
      Pi.add_apply, evalPolyVec_add, Submodule.coe_add]
    have h1 : ∀ K, ∫ x in (M.cell K).openSet, f K x ⬝ᵥ (evalPolyVec (w₁.1 K) x +
          evalPolyVec (w₂.1 K) x) = _ := fun K ↦ by
      simp only [dotProduct_add]
      exact integral_add (int_cell_dot_poly (M.cell K) (hf_int K) (w₁.1 K))
        (int_cell_dot_poly (M.cell K) (hf_int K) (w₂.1 K))
    have h2 : ∀ e, M.mortarL2Inner (Sum.inr e)
        (fun x ↦ ((1 / 2 : ℝ) • (normalFluxOp (fun k ↦ sys.A k x.1)
          (M.mortarNormal (Sum.inr e)) - M_bdry e x.1)) *ᵥ g x.1)
        ((w₁.2 (Sum.inr e)).1 + (w₂.2 (Sum.inr e)).1) = _ := fun e ↦
      mortarL2Inner_add_right_of_int M (Sum.inr e)
        (int_mortar_dot_trace M (Sum.inr e) (hg_int e) (w₁.2 (Sum.inr e)))
        (int_mortar_dot_trace M (Sum.inr e) (hg_int e) (w₂.2 (Sum.inr e)))
    simp_rw [h1, h2, Finset.sum_add_distrib]
    ring
  map_smul' c w := by
    simp only [oneFieldPrimalRhsFun, meshL2Inner_def, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      evalPolyVec_smul, Submodule.coe_smul, cellL2Inner_smul_right, mortarL2Inner_smul_right,
      ← Finset.mul_sum, RingHom.id_apply, smul_eq_mul]
    ring

/-- Definitional equation for `oneFieldPrimalRhs`. -/
theorem oneFieldPrimalRhs_def [Fintype Cell] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (f : Cell → EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (hf_int : ∀ K : Cell, IntegrableOn (f K) (M.cell K).openSet)
    (g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (hg_int : ∀ e : BdryMortar, IntegrableOn
      (fun x ↦ ((1 / 2 : ℝ) •
        (normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal (Sum.inr e)) -
          M_bdry e x)) *ᵥ g x)
      (M.bdryGeom e) μHE[d - 1])
    (w : oneFieldPrimalSpace M m) :
    oneFieldPrimalRhs M sys M_bdry f hf_int g hg_int w =
      oneFieldPrimalRhsFun M sys M_bdry f g w := by
  rfl

@[simp]
theorem oneFieldPrimalRhs_apply [Fintype Cell] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (f : Cell → EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (hf_int : ∀ K : Cell, IntegrableOn (f K) (M.cell K).openSet)
    (g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (hg_int : ∀ e : BdryMortar, IntegrableOn
      (fun x ↦ ((1 / 2 : ℝ) •
        (normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal (Sum.inr e)) -
          M_bdry e x)) *ᵥ g x)
      (M.bdryGeom e) μHE[d - 1])
    (w : oneFieldPrimalSpace M m) :
    oneFieldPrimalRhs M sys M_bdry f hf_int g hg_int w =
      meshL2Inner M f (fun K ↦ evalPolyVec (w.1 K)) -
        ∑ e : BdryMortar, M.mortarL2Inner (Sum.inr e)
          (fun x ↦ ((1 / 2 : ℝ) •
            (normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) -
              M_bdry e x.1)) *ᵥ g x.1)
          (w.2 (Sum.inr e)).1 := by
  rfl

/-- **Variational equivalence** (`eq:Fds_one_hp_hdg`): `(z, ẑ)` solves the global bilinear form
`oneFieldPrimalBilin (z, ẑ) w = oneFieldPrimalRhs w` for all `w` if and only if the elementwise
local equation (`eq:Fds_one_hp_local`), interior flux continuity (`eq:Fds_one_hp_global`), and
repaired boundary condition (`eq:Fds_one_hdg_bc`) hold. -/
theorem oneFieldPrimalBilin_iff_equations [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (hM_cont : ∀ e, ContinuousOn (M_bdry e) (M.cell (M.bdryCell e)).closedSet)
    (f : Cell → EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (hf_int : ∀ K : Cell, IntegrableOn (f K) (M.cell K).openSet)
    (g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (hg_int : ∀ e : BdryMortar, IntegrableOn
      (fun x ↦ ((1 / 2 : ℝ) •
        (normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal (Sum.inr e)) -
          M_bdry e x)) *ᵥ g x)
      (M.bdryGeom e) μHE[d - 1])
    (z : VolumeSpace M m) (zHat : TraceProductSpace M m) :
    (∀ w : oneFieldPrimalSpace M m,
      oneFieldPrimalBilin M sys M_bdry hC1 hM_cont (z, zHat) w =
        oneFieldPrimalRhs M sys M_bdry f hf_int g hg_int w) ↔
      (∀ (K : Cell) (wK : PolyVec d (M.cellDeg K) m),
        oneFieldLocalLHS M sys (oneFieldAbsStab M sys) K (z K) zHat wK =
          cellL2Inner (M.cell K) (f K) (evalPolyVec wK)) ∧
      (∀ (e : IntMortar) (wHat : M.TraceSpace (Sum.inl e) m),
        oneFieldIntFluxJump M sys z zHat e wHat = 0) ∧
      (∀ (e : BdryMortar) (wHat : M.TraceSpace (Sum.inr e) m),
        oneFieldBdryFlux M sys z zHat e wHat =
          M.mortarL2Inner (Sum.inr e)
            (fun x ↦ ((1 / 2 : ℝ) •
              (normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) -
                M_bdry e x.1)) *ᵥ g x.1)
            wHat.1 +
          M.mortarL2Inner (Sum.inr e)
            (fun x ↦ ((1 / 2 : ℝ) •
              (normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) +
                M_bdry e x.1)) *ᵥ (zHat (Sum.inr e)).1 x)
            wHat.1) := by
  constructor
  · intro h; refine ⟨?_, ?_, ?_⟩
    · intro K wK; classical
      have hw := h (Pi.single K wK, 0)
      simp only [oneFieldPrimalBilin_apply, oneFieldPrimalRhs_apply, meshL2Inner_def, Pi.zero_apply,
        Submodule.coe_zero, oneFieldIntFluxJump_zero_right, oneFieldBdryFlux_zero_right,
        M.mortarL2Inner_zero_right, Finset.sum_const_zero, sub_zero, add_zero] at hw
      rw [Finset.sum_eq_single K (fun _ _ hne ↦ by simp [Pi.single_eq_of_ne hne]) (by simp),
        Finset.sum_eq_single K (fun _ _ hne ↦ by simp [Pi.single_eq_of_ne hne]) (by simp)] at hw
      simpa [Pi.single_eq_same] using hw
    · intro e wHat; classical
      have hw := h (0, Pi.single (Sum.inl e) wHat)
      have hB : ∀ e', (Pi.single (Sum.inl e) wHat : TraceProductSpace M m) (Sum.inr e') = 0 :=
        fun _ ↦ Pi.single_eq_of_ne (M := fun s ↦ M.TraceSpace s m) (by simp) wHat
      simp only [oneFieldPrimalBilin_apply, oneFieldPrimalRhs_apply, meshL2Inner_def, Pi.zero_apply,
        oneFieldLocalLHS_zero_right, evalPolyVec_zero, cellL2Inner_zero_right, hB,
        Submodule.coe_zero, oneFieldBdryFlux_zero_right, M.mortarL2Inner_zero_right,
        Finset.sum_const_zero, zero_sub, sub_zero, add_zero, neg_eq_zero] at hw
      rw [Finset.sum_eq_single e
        (fun e' _ hne ↦ by
          rw [Pi.single_eq_of_ne (M := fun s ↦ M.TraceSpace s m) (fun h ↦ hne (Sum.inl.inj h)) wHat,
            oneFieldIntFluxJump_zero_right]) (by simp)] at hw
      simpa [Pi.single_eq_same] using hw
    · intro e wHat; classical
      have hw := h (0, Pi.single (Sum.inr e) wHat)
      have hI : ∀ e', (Pi.single (Sum.inr e) wHat : TraceProductSpace M m) (Sum.inl e') = 0 :=
        fun _ ↦ Pi.single_eq_of_ne (M := fun s ↦ M.TraceSpace s m) (by simp) wHat
      simp only [oneFieldPrimalBilin_apply, oneFieldPrimalRhs_apply, meshL2Inner_def, Pi.zero_apply,
        oneFieldLocalLHS_zero_right, evalPolyVec_zero, cellL2Inner_zero_right, hI,
        oneFieldIntFluxJump_zero_right, Finset.sum_const_zero, zero_sub, sub_zero] at hw
      rw [Finset.sum_eq_single e
          (fun e' _ hne ↦ by
            rw [Pi.single_eq_of_ne (M := fun s ↦ M.TraceSpace s m)
              (fun h ↦ hne (Sum.inr.inj h)) wHat, oneFieldBdryFlux_zero_right]) (by simp),
        Finset.sum_eq_single e
          (fun e' _ hne ↦ by
            rw [Pi.single_eq_of_ne (M := fun s ↦ M.TraceSpace s m)
              (fun h ↦ hne (Sum.inr.inj h)) wHat, Submodule.coe_zero, M.mortarL2Inner_zero_right])
          (by simp),
        Finset.sum_eq_single e
          (fun e' _ hne ↦ by
            rw [Pi.single_eq_of_ne (M := fun s ↦ M.TraceSpace s m)
              (fun h ↦ hne (Sum.inr.inj h)) wHat, Submodule.coe_zero, M.mortarL2Inner_zero_right])
          (by simp)]
        at hw
      simp only [Pi.single_eq_same] at hw
      linarith
  · rintro ⟨hloc, hint, hbdry⟩ w
    simp only [oneFieldPrimalBilin_apply, oneFieldPrimalRhs_apply, meshL2Inner_def]
    rw [Finset.sum_congr rfl fun K _ ↦ hloc K (w.1 K),
      Finset.sum_congr rfl fun e _ ↦ hint e (w.2 (Sum.inl e)),
      Finset.sum_congr rfl fun e _ ↦ hbdry e (w.2 (Sum.inr e))]
    simp only [Finset.sum_const_zero, sub_zero, Finset.sum_add_distrib]
    ring

end PrimalSystem

end Papers.arxiv_2304_03690
