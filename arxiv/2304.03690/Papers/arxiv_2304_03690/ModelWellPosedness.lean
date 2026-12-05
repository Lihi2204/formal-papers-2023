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

public import Papers.arxiv_2304_03690.TwoFieldHDGWellPosed
public import Papers.arxiv_2304_03690.OneFieldHDGWellPosed
public import Papers.arxiv_2304_03690.AdjointOneField
public import Papers.arxiv_2304_03690.ModelSystemsData
public import Papers.arxiv_2304_03690.HpAdaptation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Model PDE Well-Posedness, Output Functionals, and Benchmark Witnesses (Section 5)

Formalizes Section 5 (`5_Numerical_Results.tex`, lines 13--510) of `arXiv:2304.03690v1` under
standard Lean axioms:

1. **Elliptic PDEs (Subsection 5.1)**: `ellipticTwoField_local_wellPosed`,
   `ellipticTwoField_global_wellPosed`, and concrete witnesses `(E.1)` (`e1Mesh`, `e1OutputDual`,
   `e1PrimalRhs`, `e1_elliptic_wellPosed`), `(E.2)` (`e2OutputDual`, `e2PrimalRhs`,
   `e2_elliptic_wellPosed`), and `(E.3)` (`batterySideOfBox`, `batteryMesh`, `batteryRobinFun`,
   `batteryOutputDual`, `batteryPrimalRhs`, `battery_elliptic_wellPosed`).
2. **Hyperbolic PDEs (Subsection 5.2)**: `isCellwiseC1On_advectionVarTransformed`,
   `advectionTransformed_local_wellPosed`, `advectionTransformed_global_wellPosed`,
   `hpNonconAdvection_wellPosed`, and `(HP.1)` (`hp1UnitSquareMesh`, `hp1OutputDual`,
   `hp1PrimalRhs`, `hp1_advection_wellPosed`).
3. **Mixed Convection-Diffusion (Subsection 5.3)**: `convDiffStab` (`convDiffStab_eq_stabParamF1`,
   `convDiffStab_zero_eq_stabParamF2`), `posDef_half_add_convDiffStab`,
   `convDiffTwoField_local_wellPosed`, `convDiffTwoField_global_wellPosed`,
   `convDiffBdryOp_isAdmissible`, `(HB.1)` (`hb1Kind`, `hb1Mesh`, `hb1RobinFun`, `hb1OutputDual`,
   `hb1PrimalRhs`, `hb1_erikssonJohnson_wellPosed`), and the `(HB.1)` boundary-label swap erratum
   (`exists_not_M1_hb1_literal_bc_swap`).

## Source correspondence

Corresponds to `arXiv:2304.03690v1`, Section 5 (`5_Numerical_Results.tex`, lines 13--510):
Subsections 5.1 (`eq:e1_*`, `eq:e2_*`, `eq:e3_*`, `tab:e3_*`), 5.2 (`eq:hp1_*`), 5.3 (`eq:hb1_*`).

## Formalization Notes

* In `5_Numerical_Results.tex`, line 502 swaps `(HB.1)` labels (`Γ_in = Γ_D`, `Γ_out = Γ_R`,
  `Γ_0 = Γ_N`) while line 237 sets `ρ = -(β · n)` on `Γ_R`, yielding `ρ = -1` and
  `(1 / 2) C_n + ρ I = (-1 / 2) I` on `OutBnd = {x = 1}`, violating `(M.1)`
  (`exists_not_M1_hb1_literal_bc_swap`). Assigning `OutBnd` to `.dirichlet` and `InBnd` to `.robin`
  (`ρ = 1`) restores `(M.1)` (`hb1_erikssonJohnson_wellPosed`).
-/

public section

noncomputable section

open MeasureTheory Module Set TauCeti
open scoped MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2304_03690

open Matrix

/-! ### 0. Shared Regularity, Connectivity, and Output Functional Helpers -/

section SharedHelpers

private lemma reachesBdry_mono {d : ℕ} {Cell IntMortar BdryMortar : Type*}
    {M : MortarMesh d Cell IntMortar BdryMortar} {S T : Set BdryMortar} (hST : S ⊆ T)
    {K : Cell} (hK : M.ReachesBdry S K) : M.ReachesBdry T K := by
  induction hK with
  | bdry e he => exact MortarMesh.ReachesBdry.bdry e (hST he)
  | step_left e _ ih => exact MortarMesh.ReachesBdry.step_left e ih
  | step_right e _ ih => exact MortarMesh.ReachesBdry.step_right e ih

private lemma dotProduct_self_eq_zero_of_zero {m : ℕ} {v : Fin m → ℝ}
    (hv : v ⬝ᵥ ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ v) = 0) : v = 0 := by
  rw [Matrix.one_mulVec] at hv; exact dotProduct_self_eq_zero.mp hv

private lemma isQuadNonneg_smul_one {m : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    IsQuadNonneg (c • (1 : Matrix (Fin m) (Fin m) ℝ)) :=
  IsQuadNonneg.of_posSemidef (Matrix.PosSemidef.one.smul hc)

private lemma posDef_smul_one_eq_zero {m : ℕ} {c : ℝ} (hc : 0 < c) {v : Fin m → ℝ}
    (hv : v ⬝ᵥ ((c • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ v) = 0) : v = 0 := by
  by_contra hne
  have hlt := (Matrix.posDef_iff_dotProduct_mulVec.mp (Matrix.PosDef.one.smul hc)).2 hne
  simp only [star_trivial] at hlt; linarith

private lemma isHermitian_smul_one {c : ℝ} : (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHermitian := by
  ext i j; fin_cases i; fin_cases j; simp

private lemma smul_one_mulVec_eq_zero {c : ℝ} (hc : c ≠ 0) {v : Fin 1 → ℝ}
    (hv : (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ v = 0) : v = 0 := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hv
  ext j; fin_cases j; exact (mul_eq_zero.mp (congrFun hv 0)).resolve_left hc

private lemma coord_measurable (k : Fin 2) :
    Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x k) := (PiLp.continuous_apply 2 _ k).measurable

private lemma continuous_cos2pi_prod : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
    Real.cos (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1)) :=
  (Real.continuous_cos.comp (continuous_const.mul (PiLp.continuous_apply 2 _ 0))).mul
    (Real.continuous_cos.comp (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))

private lemma integrableOn_bdry_of_measurable_bound {d m : ℕ} {Cell IntMortar BdryMortar : Type*}
    (M : MortarMesh d Cell IntMortar BdryMortar) (e : BdryMortar)
    {g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ} (hmeas : Measurable g) {C : ℝ}
    (hbdd : ∀ x ∈ M.bdryGeom e, ‖g x‖ ≤ C) : IntegrableOn g (M.bdryGeom e) μHE[d - 1] :=
  IntegrableOn.of_bound (M.mortarGeom_measure_lt_top (Sum.inr e)) hmeas.aestronglyMeasurable C
    ((ae_restrict_iff' (M.mortarGeom_measurable (Sum.inr e))).2 (ae_of_all _ hbdd))

private lemma sum_fin2_cases (e : Fin 2 ⊕ Fin 2) :
    e = Sum.inl 0 ∨ e = Sum.inl 1 ∨ e = Sum.inr 0 ∨ e = Sum.inr 1 := by
  rcases e with k | k <;> fin_cases k <;> simp

/-- Constant `B k x = canonicalBasisColVec d k` satisfies `IsCellwiseC1On`. -/
theorem isCellwiseC1On_canonicalBasisColVec {d : ℕ} {Cell IntMortar BdryMortar : Type*}
    (M : MortarMesh d Cell IntMortar BdryMortar) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hsub : ∀ K : Cell, (M.cell K).openSet ⊆ Ω) :
    IsCellwiseC1On M Ω (fun k _ ↦ canonicalBasisColVec d k) :=
  (isCellwiseC1On_iff M Ω _).2 ⟨hsub, fun _ ↦ ⟨Set.univ, isOpen_univ, Set.subset_univ _,
    fun _ _ _ ↦ contDiffOn_const⟩⟩

/-- Constant zero matrix field satisfies `IsCellwiseC1On`. -/
theorem isCellwiseC1On_zero {d m n : ℕ} {Cell IntMortar BdryMortar : Type*}
    (M : MortarMesh d Cell IntMortar BdryMortar) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hsub : ∀ K : Cell, (M.cell K).openSet ⊆ Ω) :
    IsCellwiseC1On M Ω (0 : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℝ) :=
  (isCellwiseC1On_iff M Ω _).2 ⟨hsub, fun _ ↦ ⟨Set.univ, isOpen_univ, Set.subset_univ _,
    fun _ _ _ ↦ contDiffOn_const⟩⟩

/-- Componentwise strict inequality `![0, 0] < ![1, 1]` defining the unit square `[0, 1]²`. -/
theorem unitSquare_hab' : ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i < (![1, 1] : Fin 2 → ℝ) i :=
  fun i ↦ by fin_cases i <;> norm_num

private lemma hpCell1_hab : ∀ i : Fin 2, (![1, 0] : Fin 2 → ℝ) i < (![2, 1 / 2] : Fin 2 → ℝ) i :=
  fun i ↦ by fin_cases i <;> norm_num
private lemma hpCell2_hab : ∀ i : Fin 2, (![1, 1 / 2] : Fin 2 → ℝ) i < (![2, 1] : Fin 2 → ℝ) i :=
  fun i ↦ by fin_cases i <;> norm_num

/-- Every cell of `hpNonconMesh` lies inside `(0, 2) × (0, 1)`. -/
theorem hpNonconMesh_subset_rect (K : Fin 3) :
    (hpNonconMesh.cell K).openSet ⊆
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 1} := by
  fin_cases K <;> first
    | change (PolyhedralCell.box ![0, 0] ![1, 1] unitSquare_hab').openSet ⊆ _
    | change (PolyhedralCell.box ![1, 0] ![2, 1 / 2] hpCell1_hab).openSet ⊆ _
    | change (PolyhedralCell.box ![1, 1 / 2] ![2, 1] hpCell2_hab).openSet ⊆ _
  all_goals
    rw [PolyhedralCell.openSet_box, TauCeti.coe_polyhedronBox]; intro x hx
    simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hx; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma unitSquareBox_openSet (K : Fin 1) (kind : Fin 2 ⊕ Fin 2 → BdryKind) :
    ((boxOneCellMesh ![0, 0] ![1, 1] unitSquare_hab' 2 kind).cell K).openSet =
      unitSquareCell.openSet := by
  rw [boxOneCellMesh_cell, openSet_unitSquareCell, PolyhedralCell.openSet_box,
    TauCeti.coe_polyhedronBox]; ext x; simp [Fin.forall_fin_two]; tauto

private lemma unitBoxMesh_mortarNormal_eq (kind : Fin 2 ⊕ Fin 2 → BdryKind) (s : Fin 2 ⊕ Fin 2) :
    (boxOneCellMesh ![0, 0] ![1, 1] unitSquare_hab' 2 kind).mortarNormal (Sum.inr s) =
      unitSquareCell.normal (unitSquareFacet s) := by
  change (PolyhedralCell.box ![0, 0] ![1, 1] unitSquare_hab').normal
      (Fin.cast rfl (PolyhedralCell.boxFacetIndex s)) = _
  rw [PolyhedralCell.normal_box_facetIndex, normal_unitSquareCell]

private lemma hpNonconMesh_normal_eq (e : Fin 3 ⊕ Fin 7) :
    ∃ s : Fin 2 ⊕ Fin 2, hpNonconMesh.mortarNormal e = TauCeti.polyhedronBoxNormal s := by
  rcases e with e | e <;> fin_cases e <;>
    exact ⟨_, PolyhedralCell.normal_box_facetIndex _ _ unitSquare_hab' _⟩

private lemma twoFieldNormalC_zero_eq {d mSigma mU : ℕ} {sys : TwoFieldFriedrichs d mSigma mU}
    (hC : sys.C = 0) (n : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    twoFieldNormalC sys n x = 0 := by
  change normalFluxOp (fun k ↦ sys.C k x) n = 0; simp [hC, normalFluxOp_def]

private def bdryFluxTrace {Cell IntMortar BdryMortar : Type*}
    (M : MortarMesh 2 Cell IntMortar BdryMortar) (z : twoFieldPrimalSpace M 2 1)
    (e : BdryMortar) (x : M.mortarGeom (Sum.inr e)) : Fin 1 → ℝ :=
  (fun _ ↦ (M.mortarNormal (Sum.inr e) : Fin 2 → ℝ) ⬝ᵥ evalPolyVec (z.1 (M.bdryCell e)) x.1) +
    evalPolyVec (z.2.1 (M.bdryCell e)) x.1 + (z.2.2 (Sum.inr e)).1 x

private def twoFieldBdryOutputDual {Cell IntMortar BdryMortar : Type*}
    (M : MortarMesh 2 Cell IntMortar BdryMortar) (S : Finset BdryMortar)
    (w : EuclideanSpace ℝ (Fin 2) → ℝ) (hw : Continuous w) :
    Module.Dual ℝ (twoFieldPrimalSpace M 2 1) where
  toFun z := -∑ e ∈ S, M.mortarL2Inner (Sum.inr e) (bdryFluxTrace M z e) (fun x _ ↦ w x.1)
  map_add' z₁ z₂ := by
    have hint (e) (z : twoFieldPrimalSpace M 2 1) : Integrable (fun x : M.mortarGeom (Sum.inr e) ↦
        bdryFluxTrace M z e x ⬝ᵥ (fun _ ↦ w x.1)) (μHE[2 - 1].comap Subtype.val) := by
      obtain ⟨pu, hpu⟩ := (M.mem_traceSpace_iff).1 (z.2.2 (Sum.inr e)).2
      have hc {d₀ m} (p : PolyVec 2 d₀ m) : Continuous (evalPolyVec p) :=
        (contDiff_evalPolyVec (n := 0) p).continuous
      have hφ : Continuous fun y ↦ ((fun _ : Fin 1 ↦ (M.mortarNormal (Sum.inr e) : Fin 2 → ℝ) ⬝ᵥ
          evalPolyVec (z.1 (M.bdryCell e)) y) + evalPolyVec (z.2.1 (M.bdryCell e)) y +
          evalPolyVec pu y) ⬝ᵥ (fun _ ↦ w y) :=
        (((continuous_pi fun _ ↦ continuous_const.dotProduct (hc _)).add (hc _)).add
          (hc _)).dotProduct (continuous_pi fun _ ↦ hw)
      exact ((integrableOn_iff_comap_subtypeVal (M.mortarGeom_measurable (Sum.inr e))).1 <|
        ((M.cell (M.bdryCell e)).integrableOn_facet_of_continuousOn hφ.continuousOn
          (M.bdryFacet e)).mono_set (M.bdryGeom_subset e)).congr (ae_of_all _ fun x ↦ by
        simp only [Function.comp_apply, bdryFluxTrace, hpu x])
    rw [← neg_add, ← Finset.sum_add_distrib]; congr 1
    exact Finset.sum_congr rfl fun e _ ↦ by
      simp only [MortarMesh.mortarL2Inner_def]; rw [← integral_add (hint e z₁) (hint e z₂)]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        simp only [bdryFluxTrace, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Prod.fst_add,
          Prod.snd_add, Pi.add_apply, evalPolyVec_add, Submodule.coe_add]; ring)
  map_smul' c z := by
    rw [RingHom.id_apply, smul_eq_mul, mul_neg, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun e _ ↦ by
      simp only [MortarMesh.mortarL2Inner_def, bdryFluxTrace, Prod.smul_fst, Prod.smul_snd,
        Pi.smul_apply, evalPolyVec_smul, dotProduct_smul, Submodule.coe_smul, smul_eq_mul,
        ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        simp only [dotProduct, Fin.sum_univ_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)

end SharedHelpers

/-! ### 1. Elliptic PDE Well-Posedness and `(E.1)`--`(E.3)` (Subsection 5.1) -/

section Subsection51

/-- **Local well-posedness for mixed elliptic systems** (Subsection 5.1, lines 102--122). -/
theorem ellipticTwoField_local_wellPosed {d : ℕ} {Cell IntMortar BdryMortar : Type*}
    [Fintype IntMortar] [Fintype BdryMortar] (M : MortarMesh d Cell IntMortar BdryMortar)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {κ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hκ_meas : AEStronglyMeasurable κ (volume.restrict Ω))
    (hκ_symm : ∀ᵐ x ∂volume.restrict Ω, (κ x).IsHermitian)
    (hκ_bounds : ∃ c₀ > 0, ∃ c₁ > 0, ∀ᵐ x ∂volume.restrict Ω, ∀ v : Fin d → ℝ,
      c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (κ x *ᵥ v) ∧ v ⬝ᵥ (κ x *ᵥ v) ≤ c₁ * (v ⬝ᵥ v))
    (hK_sub : ∀ J : Cell, (M.cell J).openSet ⊆ Ω) (K : Cell)
    (hMortar : ∃ f : Fin (M.cell K).numFacets,
      (M.facetIntMortars K f).Nonempty ∨ (M.facetBdryMortars K f).Nonempty) :
    let sys := ellipticTwoFieldSystem Ω κ hκ_meas hκ_symm hκ_bounds
    let T : ∀ J : Cell, Fin (M.cell J).numFacets → EuclideanSpace ℝ (Fin d) →
        Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 1
    let hB := isCellwiseC1On_canonicalBasisColVec M Ω hK_sub
    let hC := isCellwiseC1On_zero M Ω hK_sub
    let B := twoFieldLocalBilin M sys T K hB hC (fun _ ↦ continuousOn_const)
    B.Nondegenerate ∧
      (∀ uHat (rhsS : Module.Dual ℝ (PolyVec d (M.cellDeg K) d))
          (rhsU : Module.Dual ℝ (PolyVec d (M.cellDeg K) 1)),
        ∃! sol : PolyVec d (M.cellDeg K) d × PolyVec d (M.cellDeg K) 1,
          (∀ wσ, twoFieldCellLocal1 M sys K sol.1 sol.2 uHat wσ = rhsS wσ) ∧
          (∀ wu, twoFieldCellLocal2 M sys T K sol.1 sol.2 uHat wu = rhsU wu)) ∧
      (∀ rhs : Module.Dual ℝ (PolyVec d (M.cellDeg K) d × PolyVec d (M.cellDeg K) 1),
        ∃! ψ, ∀ δz, B δz ψ = rhs δz) := by
  intro sys T hB hC B
  have hCn := twoFieldNormalC_zero_eq (sys := sys) rfl
  refine twoField_partial_local_wellPosed M sys T hB hC
    (ellipticTwoFieldSystem_isPartiallyCoercive _ _ _ _ _)
    (ellipticTwoFieldSystem_hasConstantBAndZeroOffDiagG _ _ _ _ _)
    (jointlyInjectiveCol_canonicalBasisColVec d) K (fun _ ↦ continuousOn_const)
    (fun _ _ _ ↦ by rw [hCn, smul_zero, zero_add]; exact IsQuadNonneg.of_posSemidef .one)
    (fun _ _ _ v hv ↦ by
      rw [hCn, smul_zero, zero_add] at hv; exact dotProduct_self_eq_zero_of_zero hv) hMortar

/-- **Global well-posedness for mixed elliptic systems** (Subsection 5.1, lines 102--122). -/
theorem ellipticTwoField_global_wellPosed {d : ℕ} {Cell IntMortar BdryMortar : Type*}
    [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {κ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hκ_meas : AEStronglyMeasurable κ (volume.restrict Ω))
    (hκ_symm : ∀ᵐ x ∂volume.restrict Ω, (κ x).IsHermitian)
    (hκ_bounds : ∃ c₀ > 0, ∃ c₁ > 0, ∀ᵐ x ∂volume.restrict Ω, ∀ v : Fin d → ℝ,
      c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (κ x *ᵥ v) ∧ v ⬝ᵥ (κ x *ᵥ v) ≤ c₁ * (v ⬝ᵥ v))
    (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ) (hK_sub : ∀ K : Cell, (M.cell K).openSet ⊆ Ω)
    (hρ_cont : ∀ e, M.bdryKind e ≠ .dirichlet →
      ContinuousOn (ρ e) (M.cell (M.bdryCell e)).closedSet)
    (hρ_nn : ∀ e, M.bdryKind e ≠ .dirichlet → ∀ x ∈ M.bdryGeom e, 0 ≤ ρ e x)
    (hconn : M.IsConnectedToBdry {e : BdryMortar |
      M.bdryKind e = .dirichlet ∨ ∀ x ∈ M.bdryGeom e, 0 < ρ e x}) :
    let sys := ellipticTwoFieldSystem Ω κ hκ_meas hκ_symm hκ_bounds
    let T : ∀ J : Cell, Fin (M.cell J).numFacets → EuclideanSpace ℝ (Fin d) →
        Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 1
    let hB := isCellwiseC1On_canonicalBasisColVec M Ω hK_sub
    let hC := isCellwiseC1On_zero M Ω hK_sub
    let B := twoFieldPrimalBilin M sys T ρ hB hC (fun _ _ ↦ continuousOn_const) hρ_cont
    (∀ rhs : Module.Dual ℝ (twoFieldPrimalSpace M d 1), ∃! sol, ∀ test, B sol test = rhs test) ∧
    (∀ rhs : Module.Dual ℝ (twoFieldPrimalSpace M d 1), ∃! ψ, ∀ δz, B δz ψ = rhs δz) := by
  intro sys T hB hC B
  have hCn := twoFieldNormalC_zero_eq (sys := sys) rfl
  refine twoField_partial_global_wellPosed M sys T ρ hB hC
    (ellipticTwoFieldSystem_isPartiallyCoercive _ _ _ _ _)
    (ellipticTwoFieldSystem_hasConstantBAndZeroOffDiagG _ _ _ _ _)
    (jointlyInjectiveCol_canonicalBasisColVec d) (fun _ _ ↦ continuousOn_const) hρ_cont
    (fun _ _ _ _ ↦ by rw [hCn, smul_zero, zero_add]; exact IsQuadNonneg.of_posSemidef .one)
    (fun _ _ _ _ v hv ↦ by
      rw [hCn, smul_zero, zero_add] at hv; exact dotProduct_self_eq_zero_of_zero hv)
    (fun e he x hx ↦ by
      rw [hCn, smul_zero, zero_add]; exact isQuadNonneg_smul_one (hρ_nn e he x hx))
    (fun K ↦ reachesBdry_mono (fun e he ↦ Or.elim he Or.inl fun hpos ↦ Or.inr fun x hx v hv ↦ by
      rw [hCn, smul_zero, zero_add] at hv; exact posDef_smul_one_eq_zero (hpos x hx) hv) (hconn K))

/-- Unit-square mortar mesh on `(0, 1)²` with `p = 2` and Dirichlet BCs (`(E.1)` and `(E.2)`). -/
def e1Mesh : MortarMesh 2 (Fin 1) Empty (Fin 2 ⊕ Fin 2) :=
  boxOneCellMesh ![0, 0] ![1, 1] unitSquare_hab' 2 (fun _ ↦ .dirichlet)

/-- Every cell of `e1Mesh` lies inside the open unit square `(0, 1)²`. -/
theorem e1Mesh_subset_domain (K : Fin 1) : (e1Mesh.cell K).openSet ⊆ unitSquareCell.openSet := by
  rw [e1Mesh, unitSquareBox_openSet]

/-- `e1ExactSol` vanishes identically on all four outer boundary edges of `e1Mesh`. -/
theorem e1ExactSol_bdry_eq_zero (e : Fin 2 ⊕ Fin 2) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ e1Mesh.bdryGeom e) : e1ExactSol x = 0 := by
  refine e1ExactSol_eq_zero_of_bdry ?_
  rcases sum_fin2_cases e with rfl | rfl | rfl | rfl <;>
    simp only [e1Mesh, boxOneCellMesh_bdryGeom, Set.mem_ofPred_eq, Matrix.cons_val_zero] at hx <;>
    tauto

/-- Boundary output functional `J(Z_h) = -⟨σ_h · n + u_h + û_h, 1⟩_{∂Ω_left ∪ ∂Ω_bottom}`
for `(E.1)` (`eq:e1_output`) on the left (`Sum.inr 0`) and bottom (`Sum.inr 1`) mortars. -/
def e1OutputDual : Module.Dual ℝ (twoFieldPrimalSpace e1Mesh 2 1) :=
  twoFieldBdryOutputDual e1Mesh {Sum.inr 0, Sum.inr 1} (fun _ ↦ 1) continuous_const

theorem e1OutputDual_def (z : twoFieldPrimalSpace e1Mesh 2 1) :
    e1OutputDual z = -∑ e ∈ ({Sum.inr 0, Sum.inr 1} : Finset (Fin 2 ⊕ Fin 2)),
      e1Mesh.mortarL2Inner (Sum.inr e) (fun x ↦
        (fun _ : Fin 1 ↦ (e1Mesh.mortarNormal (Sum.inr e) : Fin 2 → ℝ) ⬝ᵥ
          evalPolyVec (z.1 (e1Mesh.bdryCell e)) x.1) + evalPolyVec (z.2.1 (e1Mesh.bdryCell e))
          x.1 + (z.2.2 (Sum.inr e)).1 x) (fun _ _ ↦ 1) := by rfl

private lemma e1_bdryData_integrable (e : Fin 2 ⊕ Fin 2) :
    IntegrableOn (fun x (_ : Fin 1) ↦ e1ExactSol x) (e1Mesh.bdryGeom e) μHE[1] :=
  integrableOn_zero.congr_fun (fun _ hx ↦ funext fun _ ↦ (e1ExactSol_bdry_eq_zero e hx).symm)
    (e1Mesh.mortarGeom_measurable (Sum.inr e))

/-- Primal right-hand side functional for `(E.1)` on `e1Mesh`. -/
def e1PrimalRhs : Module.Dual ℝ (twoFieldPrimalSpace e1Mesh 2 1) :=
  twoFieldPrimalRhs e1Mesh 0 0 (fun x _ ↦ e1ExactSol x) 0 (fun _ ↦ integrableOn_zero)
    (fun _ ↦ integrableOn_zero) (fun e _ ↦ e1_bdryData_integrable e) (fun _ _ ↦ integrableOn_zero)

@[simp] theorem e1PrimalRhs_apply (w : twoFieldPrimalSpace e1Mesh 2 1) :
    e1PrimalRhs w = twoFieldPrimalRhsFun e1Mesh 0 0 (fun x _ ↦ e1ExactSol x) 0 w :=
  twoFieldPrimalRhs_apply _ _ _ _ _ _ _ _ _ w

/-- **Concrete well-posedness for `(E.1)`** (Subsection 5.1, lines 293--308) on `(0, 1)²`. -/
theorem e1_elliptic_wellPosed :
    let Ω := unitSquareCell.openSet
    let sys := ellipticTwoFieldSystem Ω (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      aestronglyMeasurable_const (ae_of_all _ fun _ ↦ Matrix.isHermitian_one)
      ⟨1, one_pos, 1, one_pos, ae_of_all _ fun _ _ ↦ ⟨by simp, by simp⟩⟩
    let T : ∀ J : Fin 1, Fin (e1Mesh.cell J).numFacets → EuclideanSpace ℝ (Fin 2) →
        Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 1
    let ρ : Fin 2 ⊕ Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let hB := isCellwiseC1On_canonicalBasisColVec e1Mesh Ω e1Mesh_subset_domain
    let hC := isCellwiseC1On_zero e1Mesh Ω e1Mesh_subset_domain
    let B := twoFieldPrimalBilin e1Mesh sys T ρ hB hC
      (fun _ _ ↦ continuousOn_const) (fun _ _ ↦ continuousOn_const)
    (∀ K : Fin 1, (e1Mesh.cell K).openSet ⊆ sys.Ω) ∧
    (∃! sol, ∀ test, B sol test = e1PrimalRhs test) ∧ (∃! ψ, ∀ δz, B δz ψ = -e1OutputDual δz) := by
  intro Ω sys T ρ hB hC B
  have ⟨hp, ha⟩ := ellipticTwoField_global_wellPosed e1Mesh aestronglyMeasurable_const
    (ae_of_all _ fun _ ↦ Matrix.isHermitian_one) ⟨1, one_pos, 1, one_pos, ae_of_all _ fun _ _ ↦
      ⟨by simp, by simp⟩⟩ ρ e1Mesh_subset_domain (fun _ _ ↦ continuousOn_const)
    (fun _ _ _ _ ↦ le_rfl)
    (isConnectedToBdry_boxOneCellMesh _ _ _ _ _ (e₀ := Sum.inr 0) (Or.inl rfl))
  exact ⟨e1Mesh_subset_domain, hp e1PrimalRhs, ha (-e1OutputDual)⟩

/-- On the right (`x = 1`) and bottom (`y = 0`) boundaries of `e1Mesh`, `e2DirichletData = 1`. -/
theorem e2DirichletData_bdry_one (e : Fin 2 ⊕ Fin 2) (he : e = Sum.inl 0 ∨ e = Sum.inr 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ e1Mesh.bdryGeom e) : e2DirichletData x = 1 := by
  rcases he with rfl | rfl <;> simp only [e1Mesh, boxOneCellMesh_bdryGeom, Set.mem_ofPred_eq] at hx
  · exact e2DirichletData_eq_one (Or.inl hx.1)
  · exact e2DirichletData_eq_one (Or.inr hx.1)

/-- On the left (`x = 0`, `y ≠ 0`) and top (`y = 1`, `x ≠ 1`) boundaries of `e1Mesh`,
`e2DirichletData = 0`. -/
theorem e2DirichletData_bdry_zero (e : Fin 2 ⊕ Fin 2) (he : e = Sum.inr 0 ∨ e = Sum.inl 1)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ e1Mesh.bdryGeom e)
    (hc0 : x 1 ≠ 0) (hc1 : x 0 ≠ 1) : e2DirichletData x = 0 := by
  rcases he with rfl | rfl <;>
    simp only [e1Mesh, boxOneCellMesh_bdryGeom, Set.mem_ofPred_eq] at hx
  · simp [e2DirichletData_apply, hx.1, hc0]
  · simp [e2DirichletData_apply, hx.1, hc1]

/-- Boundary output functional `J(Z_h) = -⟨σ_h · n + u_h + û_h, cos(2π x) cos(2π y)⟩_{∂Ω}`
for `(E.2)` (`eq:e2_output`) over all boundary mortars of `e1Mesh` (`[0, 1]²`). -/
def e2OutputDual : Module.Dual ℝ (twoFieldPrimalSpace e1Mesh 2 1) :=
  twoFieldBdryOutputDual e1Mesh Finset.univ
    (fun x ↦ Real.cos (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1)) continuous_cos2pi_prod

theorem e2OutputDual_def (z : twoFieldPrimalSpace e1Mesh 2 1) :
    e2OutputDual z = -∑ e : Fin 2 ⊕ Fin 2, e1Mesh.mortarL2Inner (Sum.inr e) (fun x ↦
      (fun _ : Fin 1 ↦ (e1Mesh.mortarNormal (Sum.inr e) : Fin 2 → ℝ) ⬝ᵥ
        evalPolyVec (z.1 (e1Mesh.bdryCell e)) x.1) + evalPolyVec (z.2.1 (e1Mesh.bdryCell e)) x.1 +
        (z.2.2 (Sum.inr e)).1 x)
      (fun x _ ↦ Real.cos (2 * Real.pi * x.1 0) * Real.cos (2 * Real.pi * x.1 1)) := by rfl

private lemma e2_bdryData_integrable (e : Fin 2 ⊕ Fin 2) :
    IntegrableOn (fun x (_ : Fin 1) ↦ e2DirichletData x) (e1Mesh.bdryGeom e) μHE[1] :=
  integrableOn_bdry_of_measurable_bound e1Mesh e (measurable_pi_iff.2 fun _ ↦ by
    rw [e2DirichletData_def]
    exact Measurable.ite (((coord_measurable 0) (measurableSet_singleton 1)).union
      ((coord_measurable 1) (measurableSet_singleton 0))) measurable_const measurable_const)
    (C := 1) fun x _ ↦ (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by
      simp only [e2DirichletData_apply]; split_ifs <;> norm_num

/-- Primal right-hand side functional for `(E.2)` on `e1Mesh` (`(0, 1)²`). -/
def e2PrimalRhs : Module.Dual ℝ (twoFieldPrimalSpace e1Mesh 2 1) :=
  twoFieldPrimalRhs e1Mesh 0 0 (fun x _ ↦ e2DirichletData x) 0 (fun _ ↦ integrableOn_zero)
    (fun _ ↦ integrableOn_zero) (fun e _ ↦ e2_bdryData_integrable e) (fun _ _ ↦ integrableOn_zero)

@[simp] theorem e2PrimalRhs_apply (w : twoFieldPrimalSpace e1Mesh 2 1) :
    e2PrimalRhs w = twoFieldPrimalRhsFun e1Mesh 0 0 (fun x _ ↦ e2DirichletData x) 0 w :=
  twoFieldPrimalRhs_apply _ _ _ _ _ _ _ _ _ w

/-- **Concrete well-posedness for `(E.2)`** (Subsection 5.1, lines 325--341) on `(0, 1)²`. -/
theorem e2_elliptic_wellPosed :
    let Ω := unitSquareCell.openSet
    let sys := ellipticTwoFieldSystem Ω (fun _ ↦ e2DiffTensor) aestronglyMeasurable_const
      (ae_of_all _ fun _ ↦ posDef_e2DiffTensor.isHermitian) ⟨1, one_pos, 1000, by norm_num,
        ae_of_all _ fun _ v ↦ by
          rw [e2DiffTensor_def]; exact anisoDiffTensor_quad_bounds (by norm_num) (Real.pi / 4) v⟩
    let T : ∀ J : Fin 1, Fin (e1Mesh.cell J).numFacets → EuclideanSpace ℝ (Fin 2) →
        Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 1
    let ρ : Fin 2 ⊕ Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    let hB := isCellwiseC1On_canonicalBasisColVec e1Mesh Ω e1Mesh_subset_domain
    let hC := isCellwiseC1On_zero e1Mesh Ω e1Mesh_subset_domain
    let B := twoFieldPrimalBilin e1Mesh sys T ρ hB hC
      (fun _ _ ↦ continuousOn_const) (fun _ _ ↦ continuousOn_const)
    (∀ K : Fin 1, (e1Mesh.cell K).openSet ⊆ sys.Ω) ∧
    (∃! sol, ∀ test, B sol test = e2PrimalRhs test) ∧ (∃! ψ, ∀ δz, B δz ψ = -e2OutputDual δz) := by
  intro Ω sys T ρ hB hC B
  have ⟨hp, ha⟩ := ellipticTwoField_global_wellPosed e1Mesh aestronglyMeasurable_const
    (ae_of_all _ fun _ ↦ posDef_e2DiffTensor.isHermitian) ⟨1, one_pos, 1000, by norm_num,
      ae_of_all _ fun _ v ↦ by
        rw [e2DiffTensor_def]; exact anisoDiffTensor_quad_bounds (by norm_num) (Real.pi / 4) v⟩
    ρ e1Mesh_subset_domain (fun _ _ ↦ continuousOn_const) (fun _ _ _ _ ↦ le_rfl)
    (isConnectedToBdry_boxOneCellMesh _ _ _ _ _ (e₀ := Sum.inr 0) (Or.inl rfl))
  exact ⟨e1Mesh_subset_domain, hp e2PrimalRhs, ha (-e2OutputDual)⟩

/-- Maps the four sides of `boxOneCellMesh` to the outer boundary labels of `(E.3)`. -/
def batterySideOfBox : Fin 2 ⊕ Fin 2 → BatterySide
  | Sum.inr 0 => .left | Sum.inl 1 => .up | Sum.inl 0 => .right | Sum.inr 1 => .bottom

@[simp] theorem batterySideOfBox_inr_zero : batterySideOfBox (Sum.inr 0) = .left := by rfl
@[simp] theorem batterySideOfBox_inl_one : batterySideOfBox (Sum.inl 1) = .up := by rfl
@[simp] theorem batterySideOfBox_inl_zero : batterySideOfBox (Sum.inl 0) = .right := by rfl
@[simp] theorem batterySideOfBox_inr_one : batterySideOfBox (Sum.inr 1) = .bottom := by rfl

private lemma batteryBox_hab' :
    ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i < (![84 / 10, 24] : Fin 2 → ℝ) i := fun i ↦ by
  fin_cases i <;> norm_num

/-- Initial one-cell rectangular mortar mesh on `[0, 8.4] × [0, 24]` with degree `2` for `(E.3)`. -/
def batteryMesh : MortarMesh 2 (Fin 1) Empty (Fin 2 ⊕ Fin 2) :=
  boxOneCellMesh ![0, 0] ![84 / 10, 24] batteryBox_hab' 2
    (fun s ↦ batteryBdryKind (batterySideOfBox s))

private lemma batteryMesh_cell_openSet (K : Fin 1) :
    (batteryMesh.cell K).openSet = batteryDomain := by
  rw [batteryMesh, boxOneCellMesh_cell, PolyhedralCell.openSet_box, TauCeti.coe_polyhedronBox,
    batteryDomain_def]; ext x; simp [Fin.forall_fin_two]; tauto

/-- Cell subset containment for `batteryMesh` inside `batteryEllipticSystem.Ω`. -/
theorem batteryMesh_subset_domain (K : Fin 1) :
    (batteryMesh.cell K).openSet ⊆ batteryEllipticSystem.Ω := by
  rw [batteryMesh_cell_openSet, batteryEllipticSystem_Ω]

/-- Cellwise `C¹` regularity for `batteryEllipticSystem.B` on `batteryMesh`. -/
theorem isCellwiseC1On_battery_B :
    IsCellwiseC1On batteryMesh batteryEllipticSystem.Ω batteryEllipticSystem.B := by
  rw [show batteryEllipticSystem.B = fun k _ ↦ canonicalBasisColVec 2 k from
    funext₂ batteryEllipticSystem_B]
  exact isCellwiseC1On_canonicalBasisColVec batteryMesh _ batteryMesh_subset_domain

/-- Cellwise `C¹` regularity for `batteryEllipticSystem.C` on `batteryMesh`. -/
theorem isCellwiseC1On_battery_C :
    IsCellwiseC1On batteryMesh batteryEllipticSystem.Ω batteryEllipticSystem.C := by
  rw [batteryEllipticSystem_C]; exact isCellwiseC1On_zero batteryMesh _ batteryMesh_subset_domain

/-- Spatially constant per-side Robin coefficient `c_R` on `batteryMesh`. -/
def batteryRobinFun : Fin 2 ⊕ Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun s _ ↦ batteryRobinCoeff (batterySideOfBox s)

@[simp] theorem batteryRobinFun_apply (s : Fin 2 ⊕ Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    batteryRobinFun s x = batteryRobinCoeff (batterySideOfBox s) := by rfl

/-- Continuity of `batteryRobinFun e` on `(batteryMesh.cell (batteryMesh.bdryCell e)).closedSet`. -/
theorem continuousOn_batteryRobinFun (e : Fin 2 ⊕ Fin 2) :
    ContinuousOn (batteryRobinFun e) (batteryMesh.cell (batteryMesh.bdryCell e)).closedSet :=
  continuousOn_const

/-- Boundary output functional `J(Z_h) = -⟨σ_h · n + u_h + û_h, 1⟩_{∂Ω_left}` for `(E.3)`
(`eq:e3_output`) on `Sum.inr 0` of `batteryMesh`. -/
def batteryOutputDual : Module.Dual ℝ (twoFieldPrimalSpace batteryMesh 2 1) :=
  twoFieldBdryOutputDual batteryMesh {Sum.inr 0} (fun _ ↦ 1) continuous_const

theorem batteryOutputDual_def (z : twoFieldPrimalSpace batteryMesh 2 1) :
    batteryOutputDual z = -batteryMesh.mortarL2Inner (Sum.inr (Sum.inr 0)) (fun x ↦
      (fun _ : Fin 1 ↦ (batteryMesh.mortarNormal (Sum.inr (Sum.inr 0)) : Fin 2 → ℝ) ⬝ᵥ
        evalPolyVec (z.1 (batteryMesh.bdryCell (Sum.inr 0))) x.1) + evalPolyVec (z.2.1
        (batteryMesh.bdryCell (Sum.inr 0))) x.1 + (z.2.2 (Sum.inr (Sum.inr 0))).1 x) (fun _ _ ↦
      1) := by
  change -∑ e ∈ ({Sum.inr 0} : Finset (Fin 2 ⊕ Fin 2)),
    batteryMesh.mortarL2Inner (Sum.inr e) (bdryFluxTrace batteryMesh z e) (fun _ _ ↦ 1) = _
  rw [Finset.sum_singleton]; rfl

private lemma batteryForcing_integrable (K : Fin 1) :
    IntegrableOn batteryForcing (batteryMesh.cell K).openSet :=
  IntegrableOn.of_bound ((measure_mono (batteryMesh.cell K).openSet_subset_closedSet).trans_lt
      (batteryMesh.cell K).isCompact_closedSet.measure_lt_top)
    (by rw [batteryMesh_cell_openSet]; exact aestronglyMeasurable_batteryForcing) 1
    (ae_of_all _ fun x ↦ (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by
      simp only [batteryForcing_apply, Real.norm_eq_abs]
      generalize batteryMaterial x = m; fin_cases m <;> norm_num [batteryForcingVal_def])

/-- Boundary Neumann/Robin data `-g` on the outer sides of the `(E.3)` battery mesh. -/
def batteryNRData (x : EuclideanSpace ℝ (Fin 2)) : Fin 1 → ℝ := fun _ ↦
  if x 0 = 0 then -batteryBdryVal .left else if x 0 = 84 / 10 then -batteryBdryVal .right
  else if x 1 = 24 then -batteryBdryVal .up else if x 1 = 0 then -batteryBdryVal .bottom else 0

private lemma batteryNRData_integrable (e : Fin 2 ⊕ Fin 2) :
    IntegrableOn batteryNRData (batteryMesh.bdryGeom e) μHE[1] :=
  integrableOn_bdry_of_measurable_bound batteryMesh e (measurable_pi_iff.2 fun _ ↦
    Measurable.ite (coord_measurable 0 (measurableSet_singleton 0)) measurable_const
      (Measurable.ite (coord_measurable 0 (measurableSet_singleton (84 / 10))) measurable_const
        (Measurable.ite (coord_measurable 1 (measurableSet_singleton 24)) measurable_const
          (Measurable.ite (coord_measurable 1 (measurableSet_singleton 0))
            measurable_const measurable_const)))) (C := 3) fun x _ ↦
    (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun _ ↦ by
      dsimp only [batteryNRData]; split_ifs <;> norm_num [batteryBdryVal_left,
        batteryBdryVal_right, batteryBdryVal_up, batteryBdryVal_bottom]

/-- Primal right-hand side functional for the five-material battery benchmark `(E.3)`. -/
def batteryPrimalRhs : Module.Dual ℝ (twoFieldPrimalSpace batteryMesh 2 1) :=
  twoFieldPrimalRhs batteryMesh 0 batteryForcing 0 batteryNRData (fun _ ↦ integrableOn_zero)
    batteryForcing_integrable (fun _ _ ↦ integrableOn_zero) (fun e _ ↦ batteryNRData_integrable e)

@[simp] theorem batteryPrimalRhs_apply (w : twoFieldPrimalSpace batteryMesh 2 1) :
    batteryPrimalRhs w = twoFieldPrimalRhsFun batteryMesh 0 batteryForcing 0 batteryNRData w :=
  twoFieldPrimalRhs_apply _ _ _ _ _ _ _ _ _ w

/-- **Concrete well-posedness for `(E.3)` battery model** (Subsection 5.1, lines 355--433). -/
theorem battery_elliptic_wellPosed :
    let T : ∀ J : Fin 1, Fin (batteryMesh.cell J).numFacets → EuclideanSpace ℝ (Fin 2) →
        Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 1
    let hB := isCellwiseC1On_battery_B
    let hC := isCellwiseC1On_battery_C
    let B := twoFieldPrimalBilin batteryMesh batteryEllipticSystem T batteryRobinFun hB hC
      (fun _ _ ↦ continuousOn_const) (fun e _ ↦ continuousOn_batteryRobinFun e)
    (∀ K : Fin 1, (batteryMesh.cell K).openSet ⊆ batteryEllipticSystem.Ω) ∧
    (∀ s : Fin 2 ⊕ Fin 2, batteryMesh.bdryKind s ≠ .dirichlet) ∧
    (∀ s : Fin 2 ⊕ Fin 2, ∀ x ∈ batteryMesh.bdryGeom s, 0 ≤ batteryRobinFun s x) ∧
    batteryMesh.IsConnectedToBdry {s : Fin 2 ⊕ Fin 2 |
      batteryMesh.bdryKind s = .dirichlet ∨ ∀ x ∈ batteryMesh.bdryGeom s, 0 < batteryRobinFun s x} ∧
    (∃! sol, ∀ test, B sol test = batteryPrimalRhs test) ∧
    (∃! ψ, ∀ δz, B δz ψ = -batteryOutputDual δz) := by
  intro T hB hC B
  have hnoDir : ∀ s, batteryMesh.bdryKind s ≠ .dirichlet := fun s ↦ by
    rcases sum_fin2_cases s with rfl | rfl | rfl | rfl <;> simp [batteryMesh, batterySideOfBox]
  have hρ_nn : ∀ s, ∀ x ∈ batteryMesh.bdryGeom s, 0 ≤ batteryRobinFun s x :=
    fun s _ _ ↦ batteryRobinCoeff_nonneg (batterySideOfBox s)
  have hconn : batteryMesh.IsConnectedToBdry {s | batteryMesh.bdryKind s = .dirichlet ∨
      ∀ x ∈ batteryMesh.bdryGeom s, 0 < batteryRobinFun s x} :=
    isConnectedToBdry_boxOneCellMesh _ _ _ _ _ (e₀ := Sum.inl 0)
      (Or.inr fun _ _ ↦ by simp [batteryRobinFun, batterySideOfBox])
  have hCn := twoFieldNormalC_zero_eq batteryEllipticSystem_C
  have hB_inj : JointlyInjectiveCol (fun k ↦ batteryEllipticSystem.B k 0) :=
    (show (fun k ↦ batteryEllipticSystem.B k 0) = fun k ↦ canonicalBasisColVec 2 k from
      funext fun k ↦ batteryEllipticSystem_B k 0) ▸ jointlyInjectiveCol_canonicalBasisColVec 2
  have ⟨hp, ha⟩ := twoField_partial_global_wellPosed batteryMesh batteryEllipticSystem T
    batteryRobinFun hB hC batteryEllipticSystem_isPartiallyCoercive
    batteryEllipticSystem_hasConstantBAndZeroOffDiagG hB_inj (fun _ _ ↦ continuousOn_const)
    (fun e _ ↦ continuousOn_batteryRobinFun e)
    (fun _ _ _ _ ↦ by rw [hCn, smul_zero, zero_add]; exact IsQuadNonneg.of_posSemidef .one)
    (fun _ _ _ _ v hv ↦ by
      rw [hCn, smul_zero, zero_add] at hv; exact dotProduct_self_eq_zero_of_zero hv)
    (fun s _ x hx ↦ by
      rw [hCn, smul_zero, zero_add]; exact isQuadNonneg_smul_one (hρ_nn s x hx))
    (fun K ↦ reachesBdry_mono (fun s hs ↦ Or.elim hs Or.inl fun hpos ↦ Or.inr fun x hx v hv ↦ by
      rw [hCn, smul_zero, zero_add] at hv; exact posDef_smul_one_eq_zero (hpos x hx) hv) (hconn K))
  exact ⟨batteryMesh_subset_domain, hnoDir, hρ_nn, hconn, hp batteryPrimalRhs,
    ha (-batteryOutputDual)⟩

end Subsection51

/-! ### 2. Hyperbolic PDE Well-Posedness and `(HP.1)` (Subsection 5.2) -/

section Subsection52

private lemma contDiff_advectionExpWeight {d : ℕ} (η : Fin d → ℝ) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : ContDiff ℝ 1 (advectionExpWeight η γ x₀) := by
  rw [funext (advectionExpWeight_def η γ x₀)]
  exact (contDiff_const.mul (ContDiff.sum fun j _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) j :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.sub contDiff_const).mul contDiff_const)).exp

private lemma oneFieldAbsStab_admissible {d : ℕ} {Cell IntMortar BdryMortar : Type*}
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin 1))
    (e : BdryMortar) (x : EuclideanSpace ℝ (Fin d))
    (hHerm : (normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal (Sum.inr e))).IsHermitian) :
    IsAdmissibleBdryOp (normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal (Sum.inr e)))
      (oneFieldAbsStab M sys (M.bdryCell e) (M.bdryFacet e) x) := by
  have heq : (M.cell (M.bdryCell e)).normal (M.bdryFacet e) = M.mortarNormal (Sum.inr e) := rfl
  rw [oneFieldAbsStab_def, heq]; exact isAdmissibleBdryOp_cfc_abs hHerm

/-- Cellwise `C¹` regularity for `advectionVarTransformedOneFieldSystem`. -/
theorem isCellwiseC1On_advectionVarTransformed {d : ℕ} {Cell IntMortar BdryMortar : Type*}
    (M : MortarMesh d Cell IntMortar BdryMortar) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded Ω) (η : Fin d → ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (hβ_meas : AEStronglyMeasurable β (volume.restrict Ω))
    (hβ_bdd : ∃ C, ∀ᵐ x ∂volume.restrict Ω, ‖β x‖ ≤ C)
    (hdivβ_bdd : ∃ C, ∀ᵐ x ∂volume.restrict Ω, |vecDiv β x| ≤ C)
    (hβ_diff : ∀ᵐ x ∂volume.restrict Ω, ∀ k, DifferentiableAt ℝ (fun y ↦ β y k) x)
    (hK_sub : ∀ K : Cell, (M.cell K).openSet ⊆ Ω)
    (hβ_c1 : ∀ K : Cell, ∃ U : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U ∧ (M.cell K).closedSet ⊆ U ∧ ∀ k : Fin d, ContDiffOn ℝ 1 (fun y ↦ β y k) U) :
    IsCellwiseC1On M
      (advectionVarTransformedOneFieldSystem Ω hΩ η γ x₀ β hβ_meas hβ_bdd hdivβ_bdd hβ_diff).Ω
      (advectionVarTransformedOneFieldSystem Ω hΩ η γ x₀ β hβ_meas hβ_bdd hdivβ_bdd hβ_diff).A := by
  rw [advectionVarTransformedOneFieldSystem_Ω]
  refine (isCellwiseC1On_iff _ _ _).2 ⟨hK_sub, fun K ↦ ?_⟩
  obtain ⟨U, hU, hKU, hβU⟩ := hβ_c1 K
  refine ⟨U, hU, hKU, fun k r c ↦ ?_⟩; fin_cases r; fin_cases c
  simpa [advectionVarTransformedOneFieldSystem_A] using
    (contDiff_advectionExpWeight η γ x₀).contDiffOn.mul (hβU k)

/-- **Local well-posedness for transformed variable-speed linear advection** (Subsection 5.2,
lines 155--186). -/
theorem advectionTransformed_local_wellPosed {d : ℕ} {Cell IntMortar BdryMortar : Type*}
    [Fintype IntMortar] [Fintype BdryMortar] (M : MortarMesh d Cell IntMortar BdryMortar)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : Bornology.IsBounded Ω) (η : Fin d → ℝ) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (hβ_meas : AEStronglyMeasurable β (volume.restrict Ω))
    (hβ_bdd : ∃ C, ∀ᵐ x ∂volume.restrict Ω, ‖β x‖ ≤ C)
    (hdivβ_bdd : ∃ C, ∀ᵐ x ∂volume.restrict Ω, |vecDiv β x| ≤ C)
    (hβ_diff : ∀ᵐ x ∂volume.restrict Ω, ∀ k, DifferentiableAt ℝ (fun y ↦ β y k) x)
    (hγ : γ < 0) (hdivβ_nn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ vecDiv β x)
    (hβ_dir : ∃ c₀ > 0, ∀ᵐ x ∂volume.restrict Ω, c₀ ≤ β x ⬝ᵥ η)
    (hK_sub : ∀ K : Cell, (M.cell K).openSet ⊆ Ω)
    (hβ_c1 : ∀ K : Cell, ∃ U : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U ∧ (M.cell K).closedSet ⊆ U ∧ ∀ k : Fin d, ContDiffOn ℝ 1 (fun y ↦ β y k) U)
    (K : Cell) :
    let sys := advectionVarTransformedOneFieldSystem Ω hΩ η γ x₀ β hβ_meas hβ_bdd hdivβ_bdd hβ_diff
    let hC1 := isCellwiseC1On_advectionVarTransformed M Ω hΩ η γ x₀ β hβ_meas hβ_bdd hdivβ_bdd
      hβ_diff hK_sub hβ_c1
    let B := oneFieldLocalBilin M sys (oneFieldAbsStab M sys) K (hC1.cell_subset K)
      (hC1.continuousOn_comp K) (continuousOn_oneFieldAbsStab hC1 K)
    B.Nondegenerate ∧
      (∀ (zHat : TraceProductSpace M 1) (rhs : Module.Dual ℝ (PolyVec d (M.cellDeg K) 1)),
        ∃! zK : PolyVec d (M.cellDeg K) 1,
          ∀ wK : PolyVec d (M.cellDeg K) 1,
            oneFieldLocalLHS M sys (oneFieldAbsStab M sys) K zK zHat wK = rhs wK) ∧
      (∀ rhs : Module.Dual ℝ (PolyVec d (M.cellDeg K) 1),
        ∃! ψ : PolyVec d (M.cellDeg K) 1, ∀ δz : PolyVec d (M.cellDeg K) 1, B δz ψ = rhs δz) :=
  oneField_local_wellPosed_abs (isCellwiseC1On_advectionVarTransformed M Ω hΩ η γ x₀ β hβ_meas
    hβ_bdd hdivβ_bdd hβ_diff hK_sub hβ_c1) (advectionVarTransformedOneFieldSystem_isFullyCoercive
    Ω hΩ η γ x₀ β hβ_meas hβ_bdd hdivβ_bdd hβ_diff hγ hdivβ_nn hβ_dir) K

private lemma advectionTransformed_normalFluxOp_eq {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded Ω) (η : Fin d → ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (hβ_meas : AEStronglyMeasurable β (volume.restrict Ω))
    (hβ_bdd : ∃ C, ∀ᵐ x ∂volume.restrict Ω, ‖β x‖ ≤ C)
    (hdivβ_bdd : ∃ C, ∀ᵐ x ∂volume.restrict Ω, |vecDiv β x| ≤ C)
    (hβ_diff : ∀ᵐ x ∂volume.restrict Ω, ∀ k, DifferentiableAt ℝ (fun y ↦ β y k) x)
    (n : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    normalFluxOp (fun k ↦ (advectionVarTransformedOneFieldSystem
        Ω hΩ η γ x₀ β hβ_meas hβ_bdd hdivβ_bdd hβ_diff).A k x) n =
      (advectionExpWeight η γ x₀ x * (β x ⬝ᵥ n)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j
  simp only [normalFluxOp_apply, advectionVarTransformedOneFieldSystem_A, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, dotProduct, mul_one]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Global well-posedness for transformed variable-speed linear advection** (Subsection 5.2,
lines 155--186). -/
theorem advectionTransformed_global_wellPosed {d : ℕ} {Cell IntMortar BdryMortar : Type*}
    [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded Ω) (η : Fin d → ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (hβ_meas : AEStronglyMeasurable β (volume.restrict Ω))
    (hβ_bdd : ∃ C, ∀ᵐ x ∂volume.restrict Ω, ‖β x‖ ≤ C)
    (hdivβ_bdd : ∃ C, ∀ᵐ x ∂volume.restrict Ω, |vecDiv β x| ≤ C)
    (hβ_diff : ∀ᵐ x ∂volume.restrict Ω, ∀ k, DifferentiableAt ℝ (fun y ↦ β y k) x)
    (hγ : γ < 0) (hdivβ_nn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ vecDiv β x)
    (hβ_dir : ∃ c₀ > 0, ∀ᵐ x ∂volume.restrict Ω, c₀ ≤ β x ⬝ᵥ η)
    (hK_sub : ∀ K : Cell, (M.cell K).openSet ⊆ Ω)
    (hβ_c1 : ∀ K : Cell, ∃ U : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U ∧ (M.cell K).closedSet ⊆ U ∧ ∀ k : Fin d, ContDiffOn ℝ 1 (fun y ↦ β y k) U)
    (hβ_n_ne : ∀ e : IntMortar ⊕ BdryMortar, ∀ x ∈ M.mortarGeom e,
      β x ⬝ᵥ (M.mortarNormal e : Fin d → ℝ) ≠ 0) :
    let sys := advectionVarTransformedOneFieldSystem Ω hΩ η γ x₀ β hβ_meas hβ_bdd hdivβ_bdd hβ_diff
    let hC1 := isCellwiseC1On_advectionVarTransformed M Ω hΩ η γ x₀ β hβ_meas hβ_bdd hdivβ_bdd
      hβ_diff hK_sub hβ_c1
    let M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun e x ↦ oneFieldAbsStab M sys (M.bdryCell e) (M.bdryFacet e) x
    let hM_cont : ∀ e, ContinuousOn (M_bdry e) (M.cell (M.bdryCell e)).closedSet :=
      fun e ↦ continuousOn_oneFieldAbsStab hC1 (M.bdryCell e) (M.bdryFacet e)
    let B := oneFieldPrimalBilin M sys M_bdry hC1 hM_cont
    let B_ad := oneFieldAdjointBilin M sys M_bdry hC1 hM_cont
    (∀ e : BdryMortar, ∀ x ∈ M.bdryGeom e, IsAdmissibleBdryOp
      (normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal (Sum.inr e))) (M_bdry e x)) ∧
    (∀ e : IntMortar ⊕ BdryMortar, ∀ x ∈ M.mortarGeom e, ∀ v : Fin 1 → ℝ,
      normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal e) *ᵥ v = 0 → v = 0) ∧
    (∀ rhs : Module.Dual ℝ (oneFieldPrimalSpace M 1),
      ∃! sol : oneFieldPrimalSpace M 1, ∀ test : oneFieldPrimalSpace M 1, B sol test = rhs test) ∧
    (B_ad.Nondegenerate ∧ ∀ rhs : Module.Dual ℝ (oneFieldPrimalSpace M 1),
      ∃! ψ : oneFieldPrimalSpace M 1, ∀ δz : oneFieldPrimalSpace M 1, B_ad ψ δz = rhs δz) := by
  intro sys hC1 M_bdry hM_cont B B_ad
  have hAdm : ∀ e : BdryMortar, ∀ x ∈ M.bdryGeom e, IsAdmissibleBdryOp
      (normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal (Sum.inr e))) (M_bdry e x) :=
    fun e x _ ↦ oneFieldAbsStab_admissible M sys e x
      (by rw [advectionTransformed_normalFluxOp_eq]; exact isHermitian_smul_one)
  have hker : ∀ e, ∀ x ∈ M.mortarGeom e, ∀ v : Fin 1 → ℝ,
      normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal e) *ᵥ v = 0 → v = 0 := fun e x hx v hv ↦ by
    rw [advectionTransformed_normalFluxOp_eq] at hv
    exact smul_one_mulVec_eq_zero (mul_ne_zero (by rw [advectionExpWeight_def]; exact
      (Real.exp_pos _).ne') (hβ_n_ne e x hx)) hv
  have hcoerc := advectionVarTransformedOneFieldSystem_isFullyCoercive Ω hΩ η γ x₀ β hβ_meas
    hβ_bdd hdivβ_bdd hβ_diff hγ hdivβ_nn hβ_dir
  exact ⟨hAdm, hker, (oneField_global_wellPosed_of_admissibleBdry hC1 hcoerc hM_cont hAdm hker).1,
    oneField_adjoint_global_wellPosed_of_admissibleBdry hC1 hcoerc hM_cont hAdm hker⟩

/-- Boundedness of the rectangular domain `(0, 2) × (0, 1)`. -/
theorem hpNonconRect_bounded : Bornology.IsBounded
    {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 1} := by
  have hab : ∀ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i < (![2, 1] : Fin 2 → ℝ) i :=
    fun i ↦ by fin_cases i <;> norm_num
  rw [show {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 1} =
      (PolyhedralCell.box ![0, 0] ![2, 1] hab).openSet by
    rw [PolyhedralCell.openSet_box, TauCeti.coe_polyhedronBox]
    ext x; simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; tauto]
  exact (PolyhedralCell.box ![0, 0] ![2, 1] hab).bounded

/-- **Concrete $hp$-nonconforming constant-velocity advection witness** (Subsection 5.2). -/
theorem hpNonconAdvection_wellPosed :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 1}
    let β : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun _ ↦ ![1, 1]
    let sys := advectionVarTransformedOneFieldSystem Ω hpNonconRect_bounded ![1, 1] (-1) 0 β
      aestronglyMeasurable_const
      ⟨2, ae_of_all _ fun _ ↦ (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun k ↦ by
        fin_cases k <;> norm_num [β]⟩
      ⟨0, ae_of_all _ fun _ ↦ by simp [vecDiv_def, β]⟩
      (ae_of_all _ fun _ _ ↦ differentiableAt_const _)
    let hC1 := isCellwiseC1On_advectionVarTransformed hpNonconMesh Ω hpNonconRect_bounded
      ![1, 1] (-1) 0 β _ _ _ _ hpNonconMesh_subset_rect
      (fun _ ↦ ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun _ ↦ contDiffOn_const⟩)
    let M_bdry : Fin 7 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun e x ↦ oneFieldAbsStab hpNonconMesh sys (hpNonconMesh.bdryCell e)
        (hpNonconMesh.bdryFacet e) x
    let hM_cont : ∀ e, ContinuousOn (M_bdry e)
        (hpNonconMesh.cell (hpNonconMesh.bdryCell e)).closedSet :=
      fun e ↦ continuousOn_oneFieldAbsStab hC1 (hpNonconMesh.bdryCell e)
        (hpNonconMesh.bdryFacet e)
    let B := oneFieldPrimalBilin hpNonconMesh sys M_bdry hC1 hM_cont
    let B_ad := oneFieldAdjointBilin hpNonconMesh sys M_bdry hC1 hM_cont
    (∀ e : Fin 3 ⊕ Fin 7, ∀ x ∈ hpNonconMesh.mortarGeom e,
      β x ⬝ᵥ (hpNonconMesh.mortarNormal e : Fin 2 → ℝ) ≠ 0) ∧
    (∀ rhs : Module.Dual ℝ (oneFieldPrimalSpace hpNonconMesh 1),
      ∃! sol : oneFieldPrimalSpace hpNonconMesh 1, ∀ test, B sol test = rhs test) ∧
    (B_ad.Nondegenerate ∧ ∀ rhs : Module.Dual ℝ (oneFieldPrimalSpace hpNonconMesh 1),
      ∃! ψ : oneFieldPrimalSpace hpNonconMesh 1, ∀ δz, B_ad ψ δz = rhs δz) := by
  intro Ω β sys hC1 M_bdry hM_cont B B_ad
  have hβ_n : ∀ e : Fin 3 ⊕ Fin 7, ∀ x ∈ hpNonconMesh.mortarGeom e,
      β x ⬝ᵥ (hpNonconMesh.mortarNormal e : Fin 2 → ℝ) ≠ 0 := fun e _ _ ↦ by
    obtain ⟨s, hs⟩ := hpNonconMesh_normal_eq e; rw [hs]
    rcases sum_fin2_cases s with rfl | rfl | rfl | rfl <;>
      simp [β, TauCeti.polyhedronBoxNormal_inl, TauCeti.polyhedronBoxNormal_inr, dotProduct,
        PiLp.single_apply]
  have hwp := advectionTransformed_global_wellPosed hpNonconMesh Ω hpNonconRect_bounded
    ![1, 1] (-1) 0 β aestronglyMeasurable_const ⟨2, ae_of_all _ fun _ ↦
      (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun k ↦ by fin_cases k <;> norm_num [β]⟩
    ⟨0, ae_of_all _ fun _ ↦ by simp [vecDiv_def, β]⟩ (ae_of_all _ fun _ _ ↦
      differentiableAt_const _) (by norm_num : (-1 : ℝ) < 0)
    (ae_of_all _ fun _ ↦ by rw [vecDiv_def]; simp [β])
    ⟨2, by norm_num, ae_of_all _ fun _ ↦ by simp [β, dotProduct, Fin.sum_univ_two]; norm_num⟩
    hpNonconMesh_subset_rect
    (fun _ ↦ ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun _ ↦ contDiffOn_const⟩) hβ_n
  exact ⟨hβ_n, hwp.2.2.1, hwp.2.2.2⟩

/-- Initial one-cell unit-square mortar mesh `(0, 1)²`, degree `2`, Dirichlet BCs (`HP.1`). -/
def hp1UnitSquareMesh : MortarMesh 2 (Fin 1) Empty (Fin 2 ⊕ Fin 2) :=
  boxOneCellMesh ![0, 0] ![1, 1] unitSquare_hab' 2 (fun _ ↦ .dirichlet)

/-- Every cell of `hp1UnitSquareMesh` lies inside `(hp1TransformedSystem γ x₀).Ω`. -/
theorem hp1UnitSquareMesh_subset_domain (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (K : Fin 1) :
    (hp1UnitSquareMesh.cell K).openSet ⊆ (hp1TransformedSystem γ x₀).Ω := by
  rw [hp1TransformedSystem_Ω, hp1UnitSquareMesh, unitSquareBox_openSet]

/-- Cellwise `C¹` regularity of `hp1Velocity` on `hp1UnitSquareMesh`. -/
theorem hp1Velocity_c1 (K : Fin 1) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧ (hp1UnitSquareMesh.cell K).closedSet ⊆ U ∧
      ∀ k : Fin 2, ContDiffOn ℝ 1 (fun y ↦ hp1Velocity y k) U := by
  refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun k ↦ ?_⟩; fin_cases k
  · change ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ hp1Velocity y 0) Set.univ
    rw [funext hp1Velocity_apply_zero]; exact (contDiff_const.add
      ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).sin)).contDiffOn
  · change ContDiffOn ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ hp1Velocity y 1) Set.univ
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ hp1Velocity y 1) = fun _ ↦ (2 : ℝ) from
      funext hp1Velocity_apply_one]; exact contDiffOn_const

/-- Cellwise `C¹` regularity for `hp1TransformedSystem γ x₀` on `hp1UnitSquareMesh`. -/
theorem isCellwiseC1On_hp1TransformedSystem (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    IsCellwiseC1On hp1UnitSquareMesh (hp1TransformedSystem γ x₀).Ω
      (hp1TransformedSystem γ x₀).A := by
  refine (isCellwiseC1On_iff _ _ _).2 ⟨hp1UnitSquareMesh_subset_domain γ x₀, fun K ↦ ?_⟩
  obtain ⟨U, hU, hKU, hβU⟩ := hp1Velocity_c1 K
  refine ⟨U, hU, hKU, fun k r c ↦ ?_⟩; fin_cases r; fin_cases c
  simpa [hp1TransformedSystem_A] using
    (contDiff_advectionExpWeight ![0, 1] γ x₀).contDiffOn.mul (hβU k)

/-- Adjoint boundary output functional for `(HP.1)` (`eq:hp1_output`) on `hp1UnitSquareMesh`. -/
def hp1OutputDual : Module.Dual ℝ (TraceProductSpace hp1UnitSquareMesh 1) :=
  let sys := hp1TransformedSystem (-1) 0
  let hC1 := isCellwiseC1On_hp1TransformedSystem (-1) 0
  let M_bdry : Fin 2 ⊕ Fin 2 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun e x ↦ oneFieldAbsStab hp1UnitSquareMesh sys
      (hp1UnitSquareMesh.bdryCell e) (hp1UnitSquareMesh.bdryFacet e) x
  { toFun := oneFieldAdjointBdryFunctional hp1UnitSquareMesh sys M_bdry
      (fun x _ ↦ Real.cos (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1))
    map_add' := fun u₁ u₂ ↦ by
      simp only [oneFieldAdjointBdryFunctional_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hF : ContinuousOn (fun x ↦ ((1 / 2 : ℝ) • (-normalFluxOp (fun k ↦ sys.A k x)
          (hp1UnitSquareMesh.mortarNormal (Sum.inr e)) - M_bdry e x))ᵀ)
          (hp1UnitSquareMesh.cell (hp1UnitSquareMesh.bdryCell e)).closedSet :=
        continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ continuousOn_pi.1
          ((continuousOn_pi.1 (((hC1.continuousOn_normalFlux _ _).neg.sub
            (continuousOn_oneFieldAbsStab hC1 _ _)).const_smul (1 / 2 : ℝ))) j) i
      have hint (v) := int_mortar_matMul_trace_cont hp1UnitSquareMesh (Sum.inr e)
        (hp1UnitSquareMesh.bdryCell e) (hp1UnitSquareMesh.bdryFacet e)
        (hp1UnitSquareMesh.bdryGeom_subset e) hF v
        (continuous_pi fun _ ↦ continuous_cos2pi_prod).continuousOn
      simp only [MortarMesh.mortarL2Inner_def, Pi.add_apply, Submodule.coe_add, Matrix.mulVec_add,
        add_dotProduct]
      exact integral_add (hint (u₁ (Sum.inr e))) (hint (u₂ (Sum.inr e)))
    map_smul' := fun c u ↦ by
      simp only [oneFieldAdjointBdryFunctional_def, MortarMesh.mortarL2Inner_def, Pi.smul_apply,
        Submodule.coe_smul, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul, integral_const_mul,
        ← Finset.mul_sum, RingHom.id_apply] }

theorem hp1OutputDual_def (δzHat : TraceProductSpace hp1UnitSquareMesh 1) :
    hp1OutputDual δzHat = oneFieldAdjointBdryFunctional hp1UnitSquareMesh
      (hp1TransformedSystem (-1) 0)
      (fun e x ↦ oneFieldAbsStab hp1UnitSquareMesh (hp1TransformedSystem (-1) 0)
        (hp1UnitSquareMesh.bdryCell e) (hp1UnitSquareMesh.bdryFacet e) x)
      (fun x _ ↦ Real.cos (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * x 1)) δzHat := by rfl

private lemma cfc_abs_smul_one_fin_one (a : ℝ) :
    CFC.abs (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = |a| • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  cfc_abs_eq_of_posSemidef_sq (Matrix.PosSemidef.one.smul (abs_nonneg a)) (by
    ext i j; fin_cases i; fin_cases j; simp [abs_mul_abs_self])

private lemma hp1_normalFluxOp_eq (e : Fin 2 ⊕ Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    normalFluxOp (fun k ↦ (hp1TransformedSystem (-1) 0).A k x)
        (hp1UnitSquareMesh.mortarNormal (Sum.inr e)) =
      (advectionExpWeight ![0, 1] (-1) 0 x *
        (hp1Velocity x ⬝ᵥ (hp1UnitSquareMesh.mortarNormal (Sum.inr e) : Fin 2 → ℝ))) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j
  simp only [normalFluxOp_apply, hp1TransformedSystem_A, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, dotProduct]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma hp1_primalRhs_integrand_eq (e : Fin 2 ⊕ Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ((1 / 2 : ℝ) •
      (normalFluxOp (fun k ↦ (hp1TransformedSystem (-1) 0).A k x)
          (hp1UnitSquareMesh.mortarNormal (Sum.inr e)) -
        oneFieldAbsStab hp1UnitSquareMesh (hp1TransformedSystem (-1) 0)
          (hp1UnitSquareMesh.bdryCell e) (hp1UnitSquareMesh.bdryFacet e) x)) *ᵥ
        (fun _ : Fin 1 ↦ (advectionExpWeight ![0, 1] (-1) 0 x)⁻¹ * hp1InflowData x) =
      fun _ : Fin 1 ↦ (1 / 2 : ℝ) *
        (hp1Velocity x ⬝ᵥ (hp1UnitSquareMesh.mortarNormal (Sum.inr e) : Fin 2 → ℝ) -
          |hp1Velocity x ⬝ᵥ (hp1UnitSquareMesh.mortarNormal (Sum.inr e) : Fin 2 → ℝ)|) *
        hp1InflowData x := by
  let χ := advectionExpWeight ![0, 1] (-1) 0 x
  let βn := hp1Velocity x ⬝ᵥ (hp1UnitSquareMesh.mortarNormal (Sum.inr e) : Fin 2 → ℝ)
  have hχ_pos : 0 < χ := by
    rw [show χ = Real.exp _ from advectionExpWeight_def _ _ _ _]; exact Real.exp_pos _
  have hStab : oneFieldAbsStab hp1UnitSquareMesh (hp1TransformedSystem (-1) 0)
      (hp1UnitSquareMesh.bdryCell e) (hp1UnitSquareMesh.bdryFacet e) x =
      (χ * |βn|) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [oneFieldAbsStab_def]
    change CFC.abs (normalFluxOp (fun k ↦ (hp1TransformedSystem (-1) 0).A k x)
      (hp1UnitSquareMesh.mortarNormal (Sum.inr e))) = _
    rw [hp1_normalFluxOp_eq e x, cfc_abs_smul_one_fin_one, abs_mul, abs_of_pos hχ_pos]
  rw [hp1_normalFluxOp_eq e x, hStab]; ext i; fin_cases i
  simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]
  linear_combination (1 / 2 : ℝ) * (βn - |βn|) * hp1InflowData x * (mul_inv_cancel₀ hχ_pos.ne')

private lemma hp1_primalRhs_integrable (e : Fin 2 ⊕ Fin 2) :
    IntegrableOn (fun x ↦ ((1 / 2 : ℝ) •
      (normalFluxOp (fun k ↦ (hp1TransformedSystem (-1) 0).A k x)
          (hp1UnitSquareMesh.mortarNormal (Sum.inr e)) -
        oneFieldAbsStab hp1UnitSquareMesh (hp1TransformedSystem (-1) 0)
          (hp1UnitSquareMesh.bdryCell e) (hp1UnitSquareMesh.bdryFacet e) x)) *ᵥ
        (fun _ : Fin 1 ↦ (advectionExpWeight ![0, 1] (-1) 0 x)⁻¹ * hp1InflowData x))
      (hp1UnitSquareMesh.bdryGeom e) μHE[1] := by
  simp_rw [hp1_primalRhs_integrand_eq e]
  have hβ_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      hp1Velocity x ⬝ᵥ (hp1UnitSquareMesh.mortarNormal (Sum.inr e) : Fin 2 → ℝ)) := by
    simp only [dotProduct, Fin.sum_univ_two, hp1Velocity_apply_zero, hp1Velocity_apply_one]
    exact ((measurable_const.add (Real.continuous_sin.measurable.comp
      (measurable_const.mul (coord_measurable 1)))).mul measurable_const).add measurable_const
  have hg_meas : Measurable hp1InflowData := by
    rw [hp1InflowData_def]
    exact Measurable.ite (coord_measurable 0 (measurableSet_singleton 0)) measurable_const
      (Measurable.ite (measurableSet_le (coord_measurable 0) measurable_const)
        ((Real.continuous_sin.measurable.comp (measurable_const.mul
          (coord_measurable 0))).pow_const 6) measurable_const)
  refine integrableOn_bdry_of_measurable_bound hp1UnitSquareMesh e (measurable_pi_iff.2 fun _ ↦
    (measurable_const.mul (hβ_meas.sub (continuous_abs.measurable.comp hβ_meas))).mul hg_meas)
    (C := 4) fun x _ ↦ (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun _ ↦ ?_
  let n : EuclideanSpace ℝ (Fin 2) := hp1UnitSquareMesh.mortarNormal (Sum.inr e)
  have hni (i) : |n i| ≤ 1 :=
    ((Real.norm_eq_abs (n i)).symm.trans_le (PiLp.norm_apply_le n i)).trans
      ((hp1UnitSquareMesh.cell (hp1UnitSquareMesh.bdryCell e)).unit_normal _).le
  have h0 : |hp1Velocity x 0| ≤ 2 := by
    rw [hp1Velocity_apply_zero]; exact (abs_add_le _ _).trans (by
      linarith [abs_one (α := ℝ), Real.abs_sin_le_one (Real.pi * x 1)])
  have hβ : |hp1Velocity x ⬝ᵥ (n : Fin 2 → ℝ)| ≤ 4 := by
    rw [dotProduct, Fin.sum_univ_two]; refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, hp1Velocity_apply_one, show |(2 : ℝ)| = 2 by norm_num]
    nlinarith [hni 0, hni 1, h0, abs_nonneg (hp1Velocity x 0), abs_nonneg (n 0), abs_nonneg (n 1)]
  have hg : |hp1InflowData x| ≤ 1 := by
    rw [hp1InflowData_apply]; split_ifs <;> norm_num
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hd : abs (hp1Velocity x ⬝ᵥ (n : Fin 2 → ℝ) - |hp1Velocity x ⬝ᵥ (n : Fin 2 → ℝ)|) ≤ 8 :=
    (abs_sub _ _).trans (by rw [abs_abs]; linarith)
  nlinarith [abs_nonneg (hp1InflowData x)]

/-- Primal right-hand side functional for `(HP.1)` (`eq:LinAdv_Tran`, `eq:hp1_bc`). -/
def hp1PrimalRhs : Module.Dual ℝ (oneFieldPrimalSpace hp1UnitSquareMesh 1) :=
  let sys := hp1TransformedSystem (-1) 0
  let M_bdry : Fin 2 ⊕ Fin 2 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun e x ↦ oneFieldAbsStab hp1UnitSquareMesh sys
      (hp1UnitSquareMesh.bdryCell e) (hp1UnitSquareMesh.bdryFacet e) x
  oneFieldPrimalRhs hp1UnitSquareMesh sys M_bdry 0 (fun _ ↦ integrableOn_zero)
    (fun x _ ↦ (advectionExpWeight ![0, 1] (-1) 0 x)⁻¹ * hp1InflowData x)
    hp1_primalRhs_integrable

@[simp] theorem hp1PrimalRhs_apply (w : oneFieldPrimalSpace hp1UnitSquareMesh 1) :
    hp1PrimalRhs w = oneFieldPrimalRhsFun hp1UnitSquareMesh (hp1TransformedSystem (-1) 0)
      (fun e x ↦ oneFieldAbsStab hp1UnitSquareMesh (hp1TransformedSystem (-1) 0)
        (hp1UnitSquareMesh.bdryCell e) (hp1UnitSquareMesh.bdryFacet e) x)
      0 (fun x _ ↦ (advectionExpWeight ![0, 1] (-1) 0 x)⁻¹ * hp1InflowData x) w :=
  oneFieldPrimalRhs_def _ _ _ _ _ _ _ w

/-- **Concrete well-posedness for `(HP.1)`** (Subsection 5.2, lines 155--186, 438--454). -/
theorem hp1_advection_wellPosed :
    let sys := hp1TransformedSystem (-1) 0
    let hC1 := isCellwiseC1On_hp1TransformedSystem (-1) 0
    let M_bdry : Fin 2 ⊕ Fin 2 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun e x ↦ oneFieldAbsStab hp1UnitSquareMesh sys
        (hp1UnitSquareMesh.bdryCell e) (hp1UnitSquareMesh.bdryFacet e) x
    let hM_cont : ∀ e, ContinuousOn (M_bdry e)
        (hp1UnitSquareMesh.cell (hp1UnitSquareMesh.bdryCell e)).closedSet :=
      fun e ↦ continuousOn_oneFieldAbsStab hC1
        (hp1UnitSquareMesh.bdryCell e) (hp1UnitSquareMesh.bdryFacet e)
    let B := oneFieldPrimalBilin hp1UnitSquareMesh sys M_bdry hC1 hM_cont
    let B_ad := oneFieldAdjointBilin hp1UnitSquareMesh sys M_bdry hC1 hM_cont
    (∀ K : Fin 1, (hp1UnitSquareMesh.cell K).openSet ⊆ sys.Ω) ∧
    (∀ e : Empty ⊕ (Fin 2 ⊕ Fin 2), ∀ x ∈ hp1UnitSquareMesh.mortarGeom e,
      hp1Velocity x ⬝ᵥ (hp1UnitSquareMesh.mortarNormal e : Fin 2 → ℝ) ≠ 0) ∧
    (∀ e : Fin 2 ⊕ Fin 2, ∀ x ∈ hp1UnitSquareMesh.bdryGeom e, IsAdmissibleBdryOp
      (normalFluxOp (fun k ↦ sys.A k x) (hp1UnitSquareMesh.mortarNormal (Sum.inr e)))
      (M_bdry e x)) ∧
    (∃! sol : oneFieldPrimalSpace hp1UnitSquareMesh 1, ∀ test, B sol test = hp1PrimalRhs test) ∧
    (B_ad.Nondegenerate ∧ ∃! ψ : oneFieldPrimalSpace hp1UnitSquareMesh 1,
      ∀ δz, B_ad ψ δz = -hp1OutputDual δz.2) := by
  intro sys hC1 M_bdry hM_cont B B_ad
  have hβ_n : ∀ e : Empty ⊕ (Fin 2 ⊕ Fin 2), ∀ x ∈ hp1UnitSquareMesh.mortarGeom e,
      hp1Velocity x ⬝ᵥ (hp1UnitSquareMesh.mortarNormal e : Fin 2 → ℝ) ≠ 0 := by
    rintro (e | e) x hx; · exact Empty.elim e
    rw [show hp1UnitSquareMesh.mortarNormal (Sum.inr e) =
        unitSquareCell.normal (unitSquareFacet e) from unitBoxMesh_mortarNormal_eq _ e,
      normal_unitSquareCell]
    change x ∈ hp1UnitSquareMesh.bdryGeom e at hx
    rw [hp1UnitSquareMesh, boxOneCellMesh_bdryGeom] at hx
    have hsin (h0 : 0 ≤ x 1) (h1 : x 1 ≤ 1) : 0 ≤ Real.sin (Real.pi * x 1) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h0) (by nlinarith [Real.pi_pos])
    rcases sum_fin2_cases e with rfl | rfl | rfl | rfl
    · simp only [Set.mem_ofPred_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx
      simp only [TauCeti.polyhedronBoxNormal_inl, PiLp.ofLp_single, dotProduct_single,
        hp1Velocity_apply_zero, mul_one, Fin.isValue, ne_eq]
      linarith [hsin hx.2.1 hx.2.2]
    · simp [TauCeti.polyhedronBoxNormal_inl, dotProduct, PiLp.single_apply]
    · simp only [Set.mem_ofPred_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx
      simp only [TauCeti.polyhedronBoxNormal_inr, WithLp.ofLp_neg, PiLp.ofLp_single,
        dotProduct_neg, dotProduct_single, hp1Velocity_apply_zero, mul_one, Fin.isValue, ne_eq]
      linarith [hsin hx.2.1 hx.2.2]
    · simp [TauCeti.polyhedronBoxNormal_inr, dotProduct, PiLp.single_apply]
  have hAdm : ∀ e : Fin 2 ⊕ Fin 2, ∀ x ∈ hp1UnitSquareMesh.bdryGeom e, IsAdmissibleBdryOp
      (normalFluxOp (fun k ↦ sys.A k x) (hp1UnitSquareMesh.mortarNormal (Sum.inr e)))
      (M_bdry e x) := fun e x _ ↦ oneFieldAbsStab_admissible hp1UnitSquareMesh sys e x
    (by rw [hp1_normalFluxOp_eq]; exact isHermitian_smul_one)
  have hker : ∀ e : Empty ⊕ (Fin 2 ⊕ Fin 2), ∀ x ∈ hp1UnitSquareMesh.mortarGeom e, ∀ v : Fin 1 → ℝ,
      normalFluxOp (fun k ↦ sys.A k x) (hp1UnitSquareMesh.mortarNormal e) *ᵥ v = 0 → v = 0 := by
    rintro (e | e) x hx v hv; · exact Empty.elim e
    rw [hp1_normalFluxOp_eq] at hv
    exact smul_one_mulVec_eq_zero (mul_ne_zero (by rw [advectionExpWeight_def]; exact
      (Real.exp_pos _).ne') (hβ_n (Sum.inr e) x hx)) hv
  have hcoerc := hp1TransformedSystem_isFullyCoercive (by norm_num : (-1 : ℝ) < 0) 0
  have hadj := oneField_adjoint_global_wellPosed_of_admissibleBdry hC1 hcoerc hM_cont hAdm hker
  exact ⟨hp1UnitSquareMesh_subset_domain (-1) 0, hβ_n, hAdm,
    (oneField_global_wellPosed_of_admissibleBdry hC1 hcoerc hM_cont hAdm hker).1 hp1PrimalRhs,
    hadj.1, hadj.2 ((-hp1OutputDual).comp (LinearMap.snd ℝ (VolumeSpace hp1UnitSquareMesh 1)
      (TraceProductSpace hp1UnitSquareMesh 1)))⟩

end Subsection52

/-! ### 3. Mixed Convection-Diffusion Well-Posedness and `(HB.1)` (Subsection 5.3) -/

section Subsection53

/-- Continuous convection-diffusion reduced HDG stabilization parameter
`τ = (1 / 2) (√(βn² + 4) - βn) • 1` unifying `(F.1)` (`βn ≠ 0`) and `(F.2)` (`βn = 0`). -/
def convDiffStab (βn : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  ((1 / 2 : ℝ) * (Real.sqrt (βn ^ 2 + 4) - βn)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

theorem convDiffStab_def (βn : ℝ) : convDiffStab βn =
    ((1 / 2 : ℝ) * (Real.sqrt (βn ^ 2 + 4) - βn)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

/-- When `βn ≠ 0` on a unit normal `n ⬝ᵥ n = 1`, `convDiffStab βn` equals `stabParamF1`. -/
theorem convDiffStab_eq_stabParamF1 {d : ℕ} {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) {βn : ℝ}
    (hβ : βn ≠ 0) :
    convDiffStab βn = stabParamF1 (Matrix.replicateCol (Fin 1) n)
      (CFC.abs (convDiffBoundaryOp n βn)).toBlocks₂₂ (convDiffPhi βn) (convDiffPsi βn) := by
  rw [convDiffStab_def, stabParamF1_convDiff hn hβ]

/-- At `βn = 0` (`n ⬝ᵥ n = 1`), `(F.2)` holds (`toBlocks₁₂ = 0`) and `convDiffStab 0 = 1`. -/
theorem convDiffStab_zero_eq_stabParamF2 {d : ℕ} {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) :
    (CFC.abs (convDiffBoundaryOp n 0)).toBlocks₁₂ = 0 ∧
      convDiffStab 0 = stabParamF2 (CFC.abs (convDiffBoundaryOp n 0)).toBlocks₂₂ ∧
      convDiffStab 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [cfc_abs_convDiffBoundaryOp hn 0, Matrix.fromBlocks_smul, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₂, stabParamF2_def, convDiffStab_def, show Real.sqrt
      ((0 : ℝ) ^ 2 + 4) = 2 by rw [show (0 : ℝ) ^ 2 + 4 = 2 ^ 2 by norm_num]; simp]
  simp only [zero_smul, zero_pow (by norm_num : 2 ≠ 0), zero_add, sub_zero, smul_smul]; norm_num

/-- Exact sum `(1 / 2) • (βn • 1) + convDiffStab βn = ((1 / 2) * √(βn² + 4)) • 1`. -/
theorem half_add_convDiffStab (βn : ℝ) :
    (1 / 2 : ℝ) • (βn • (1 : Matrix (Fin 1) (Fin 1) ℝ)) + convDiffStab βn =
      ((1 / 2 : ℝ) * Real.sqrt (βn ^ 2 + 4)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [convDiffStab_def, smul_smul, ← add_smul]; congr 1; ring

/-- Unconditional positivity `(1 / 2) C_n + convDiffStab βn > 0` for every `βn : ℝ`. -/
theorem posDef_half_add_convDiffStab (βn : ℝ) :
    ((1 / 2 : ℝ) • (βn • (1 : Matrix (Fin 1) (Fin 1) ℝ)) + convDiffStab βn).PosDef := by
  rw [half_add_convDiffStab]; exact Matrix.PosDef.one.smul (by positivity)

private lemma isQuadNonneg_half_add_convDiffStab (βn : ℝ) :
    IsQuadNonneg ((1 / 2 : ℝ) • (βn • (1 : Matrix (Fin 1) (Fin 1) ℝ)) + convDiffStab βn) :=
  IsQuadNonneg.of_posSemidef (posDef_half_add_convDiffStab βn).posSemidef

private lemma eq_zero_of_half_add_convDiffStab (βn : ℝ) {v : Fin 1 → ℝ}
    (hv : v ⬝ᵥ (((1 / 2 : ℝ) • (βn • (1 : Matrix (Fin 1) (Fin 1) ℝ)) +
      convDiffStab βn) *ᵥ v) = 0) : v = 0 := by
  by_contra hne
  have hlt := (Matrix.posDef_iff_dotProduct_mulVec.mp (posDef_half_add_convDiffStab βn)).2 hne
  simp only [star_trivial] at hlt; linarith

/-- Cellwise `C¹` regularity for the `C` flux block of `convDiffTwoFieldSystem`. -/
theorem isCellwiseC1On_convDiff_C {d : ℕ} {Cell IntMortar BdryMortar : Type*}
    (M : MortarMesh d Cell IntMortar BdryMortar) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (κ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hκ_meas : AEStronglyMeasurable κ (volume.restrict Ω))
    (hκ_symm : ∀ᵐ x ∂volume.restrict Ω, (κ x).IsHermitian)
    (hκ_bounds : ∃ c₀ > 0, ∃ c₁ > 0, ∀ᵐ x ∂volume.restrict Ω, ∀ v : Fin d → ℝ,
      c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (κ x *ᵥ v) ∧ v ⬝ᵥ (κ x *ᵥ v) ≤ c₁ * (v ⬝ᵥ v))
    (β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (hβ_meas : AEStronglyMeasurable β (volume.restrict Ω))
    (hβ_bdd : ∃ C, ∀ᵐ x ∂volume.restrict Ω, ‖β x‖ ≤ C)
    (hdivβ_bdd : ∃ C, ∀ᵐ x ∂volume.restrict Ω, |vecDiv β x| ≤ C)
    (hK_sub : ∀ K : Cell, (M.cell K).openSet ⊆ Ω)
    (hβ_c1 : ∀ K : Cell, ∃ U : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U ∧ (M.cell K).closedSet ⊆ U ∧ ∀ k : Fin d, ContDiffOn ℝ 1 (fun y ↦ β y k) U) :
    IsCellwiseC1On M (convDiffTwoFieldSystem Ω κ hκ_meas hκ_symm hκ_bounds β hβ_meas
        hβ_bdd hdivβ_bdd).Ω
      (convDiffTwoFieldSystem Ω κ hκ_meas hκ_symm hκ_bounds β hβ_meas hβ_bdd hdivβ_bdd).C := by
  refine (isCellwiseC1On_iff _ _ _).2 ⟨hK_sub, fun K ↦ ?_⟩
  obtain ⟨U, hU, hKU, hβU⟩ := hβ_c1 K
  refine ⟨U, hU, hKU, fun k r c ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ : r = 0 ∧ c = 0 := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  rw [show (fun y ↦ (convDiffTwoFieldSystem Ω κ hκ_meas hκ_symm hκ_bounds β hβ_meas hβ_bdd
      hdivβ_bdd).C k y 0 0) = fun y ↦ β y k from funext fun y ↦ by
    change ((β y k) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = _; simp]; exact hβU k

/-- Continuity of `x ↦ convDiffStab (β x ⬝ᵥ (M.cell K).normal f)` on `(M.cell K).closedSet`. -/
theorem continuousOn_convDiffStab {d : ℕ} {Cell IntMortar BdryMortar : Type*}
    (M : MortarMesh d Cell IntMortar BdryMortar) {β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    (hβ_c1 : ∀ K : Cell, ∃ U : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U ∧ (M.cell K).closedSet ⊆ U ∧ ∀ k : Fin d, ContDiffOn ℝ 1 (fun y ↦ β y k) U)
    (K : Cell) (f : Fin (M.cell K).numFacets) :
    ContinuousOn (fun x ↦ convDiffStab (β x ⬝ᵥ ((M.cell K).normal f : Fin d → ℝ)))
      (M.cell K).closedSet := by
  obtain ⟨U, _, hKU, hβU⟩ := hβ_c1 K
  have hβn : ContinuousOn (fun x ↦ β x ⬝ᵥ ((M.cell K).normal f : Fin d → ℝ))
      (M.cell K).closedSet := continuousOn_finsetSum Finset.univ fun k _ ↦
    ((hβU k).continuousOn.mono hKU).mul continuousOn_const
  simp_rw [convDiffStab_def]
  exact (continuousOn_const.mul ((Real.continuous_sqrt.comp_continuousOn
    ((hβn.pow 2).add continuousOn_const)).sub hβn)).smul continuousOn_const

private lemma twoFieldNormalC_smul_one {d : ℕ} {sys : TwoFieldFriedrichs d d 1}
    {v n : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hC : ∀ k, sys.C k x = (v k) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :
    twoFieldNormalC sys n x = (v ⬝ᵥ n) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  change normalFluxOp (fun k ↦ sys.C k x) n = _
  simp only [hC]; ext i j; fin_cases i; fin_cases j
  simp only [normalFluxOp_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    dotProduct]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- **Local well-posedness for mixed convection-diffusion** (Subsection 5.3, lines 243--272). -/
theorem convDiffTwoField_local_wellPosed {d : ℕ} {Cell IntMortar BdryMortar : Type*}
    [Fintype IntMortar] [Fintype BdryMortar] (M : MortarMesh d Cell IntMortar BdryMortar)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {κ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hκ_meas : AEStronglyMeasurable κ (volume.restrict Ω))
    (hκ_symm : ∀ᵐ x ∂volume.restrict Ω, (κ x).IsHermitian)
    (hκ_bounds : ∃ c₀ > 0, ∃ c₁ > 0, ∀ᵐ x ∂volume.restrict Ω, ∀ v : Fin d → ℝ,
      c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (κ x *ᵥ v) ∧ v ⬝ᵥ (κ x *ᵥ v) ≤ c₁ * (v ⬝ᵥ v))
    {β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    (hβ_meas : AEStronglyMeasurable β (volume.restrict Ω))
    (hβ_bdd : ∃ C, ∀ᵐ x ∂volume.restrict Ω, ‖β x‖ ≤ C)
    (hdivβ_bdd : ∃ C, ∀ᵐ x ∂volume.restrict Ω, |vecDiv β x| ≤ C)
    (hdivβ_nn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ vecDiv β x)
    (hK_sub : ∀ J : Cell, (M.cell J).openSet ⊆ Ω)
    (hβ_c1 : ∀ K : Cell, ∃ U : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U ∧ (M.cell K).closedSet ⊆ U ∧ ∀ k : Fin d, ContDiffOn ℝ 1 (fun y ↦ β y k) U)
    (K : Cell) (hMortar : ∃ f : Fin (M.cell K).numFacets,
      (M.facetIntMortars K f).Nonempty ∨ (M.facetBdryMortars K f).Nonempty) :
    let sys := convDiffTwoFieldSystem Ω κ hκ_meas hκ_symm hκ_bounds β hβ_meas hβ_bdd hdivβ_bdd
    let T : ∀ J : Cell, Fin (M.cell J).numFacets → EuclideanSpace ℝ (Fin d) →
        Matrix (Fin 1) (Fin 1) ℝ :=
      fun J f x ↦ convDiffStab (β x ⬝ᵥ ((M.cell J).normal f : Fin d → ℝ))
    let hB := isCellwiseC1On_canonicalBasisColVec M Ω hK_sub
    let hC := isCellwiseC1On_convDiff_C M Ω κ hκ_meas hκ_symm hκ_bounds β hβ_meas hβ_bdd hdivβ_bdd
      hK_sub hβ_c1
    let B := twoFieldLocalBilin M sys T K hB hC (continuousOn_convDiffStab M hβ_c1 K)
    B.Nondegenerate ∧
      (∀ uHat (rhsS : Module.Dual ℝ (PolyVec d (M.cellDeg K) d))
          (rhsU : Module.Dual ℝ (PolyVec d (M.cellDeg K) 1)),
        ∃! sol : PolyVec d (M.cellDeg K) d × PolyVec d (M.cellDeg K) 1,
          (∀ wσ, twoFieldCellLocal1 M sys K sol.1 sol.2 uHat wσ = rhsS wσ) ∧
          (∀ wu, twoFieldCellLocal2 M sys T K sol.1 sol.2 uHat wu = rhsU wu)) ∧
      (∀ rhs : Module.Dual ℝ (PolyVec d (M.cellDeg K) d × PolyVec d (M.cellDeg K) 1),
        ∃! ψ, ∀ δz, B δz ψ = rhs δz) := by
  intro sys T hB hC B
  refine twoField_partial_local_wellPosed M sys T hB hC
    (convDiffTwoFieldSystem_isPartiallyCoercive _ _ _ _ _ _ _ _ _ hdivβ_nn)
    (convDiffTwoFieldSystem_hasConstantBAndZeroOffDiagG _ _ _ _ _ _ _ _ _)
    (jointlyInjectiveCol_canonicalBasisColVec d) K (continuousOn_convDiffStab M hβ_c1 K)
    (fun _ _ _ ↦ by
      rw [twoFieldNormalC_smul_one fun _ ↦ rfl]; exact isQuadNonneg_half_add_convDiffStab _)
    (fun _ _ _ _ hv ↦ by
      rw [twoFieldNormalC_smul_one fun _ ↦ rfl] at hv
      exact eq_zero_of_half_add_convDiffStab _ hv) hMortar

/-- **Global well-posedness for mixed convection-diffusion** (Subsection 5.3, lines 243--272). -/
theorem convDiffTwoField_global_wellPosed {d : ℕ} {Cell IntMortar BdryMortar : Type*}
    [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {κ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hκ_meas : AEStronglyMeasurable κ (volume.restrict Ω))
    (hκ_symm : ∀ᵐ x ∂volume.restrict Ω, (κ x).IsHermitian)
    (hκ_bounds : ∃ c₀ > 0, ∃ c₁ > 0, ∀ᵐ x ∂volume.restrict Ω, ∀ v : Fin d → ℝ,
      c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (κ x *ᵥ v) ∧ v ⬝ᵥ (κ x *ᵥ v) ≤ c₁ * (v ⬝ᵥ v))
    {β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    (hβ_meas : AEStronglyMeasurable β (volume.restrict Ω))
    (hβ_bdd : ∃ C, ∀ᵐ x ∂volume.restrict Ω, ‖β x‖ ≤ C)
    (hdivβ_bdd : ∃ C, ∀ᵐ x ∂volume.restrict Ω, |vecDiv β x| ≤ C)
    (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ)
    (hdivβ_nn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ vecDiv β x)
    (hK_sub : ∀ K : Cell, (M.cell K).openSet ⊆ Ω)
    (hβ_c1 : ∀ K : Cell, ∃ U : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U ∧ (M.cell K).closedSet ⊆ U ∧ ∀ k : Fin d, ContDiffOn ℝ 1 (fun y ↦ β y k) U)
    (hρ_cont : ∀ e, M.bdryKind e ≠ .dirichlet →
      ContinuousOn (ρ e) (M.cell (M.bdryCell e)).closedSet)
    (hM1 : ∀ e : BdryMortar, M.bdryKind e ≠ .dirichlet → ∀ x ∈ M.bdryGeom e,
      0 ≤ 2 * ρ e x + β x ⬝ᵥ (M.mortarNormal (Sum.inr e) : Fin d → ℝ))
    (hconn : M.IsConnectedToBdry {e : BdryMortar | M.bdryKind e = .dirichlet ∨
      ∀ x ∈ M.bdryGeom e, 0 < 2 * ρ e x + β x ⬝ᵥ (M.mortarNormal (Sum.inr e) : Fin d → ℝ)}) :
    let sys := convDiffTwoFieldSystem Ω κ hκ_meas hκ_symm hκ_bounds β hβ_meas hβ_bdd hdivβ_bdd
    let T : ∀ J : Cell, Fin (M.cell J).numFacets → EuclideanSpace ℝ (Fin d) →
        Matrix (Fin 1) (Fin 1) ℝ :=
      fun J f x ↦ convDiffStab (β x ⬝ᵥ ((M.cell J).normal f : Fin d → ℝ))
    let hB := isCellwiseC1On_canonicalBasisColVec M Ω hK_sub
    let hC := isCellwiseC1On_convDiff_C M Ω κ hκ_meas hκ_symm hκ_bounds β hβ_meas hβ_bdd hdivβ_bdd
      hK_sub hβ_c1
    let B := twoFieldPrimalBilin M sys T ρ hB hC (continuousOn_convDiffStab M hβ_c1) hρ_cont
    (∀ rhs : Module.Dual ℝ (twoFieldPrimalSpace M d 1), ∃! sol, ∀ test, B sol test = rhs test) ∧
    (∀ rhs : Module.Dual ℝ (twoFieldPrimalSpace M d 1), ∃! ψ, ∀ δz, B δz ψ = rhs δz) := by
  intro sys T hB hC B
  have hM_eq : ∀ e x, (1 / 2 : ℝ) • twoFieldNormalC sys (M.mortarNormal (Sum.inr e)) x +
      ρ e x • (1 : Matrix (Fin 1) (Fin 1) ℝ) = ((1 / 2 : ℝ) * (2 * ρ e x +
        β x ⬝ᵥ (M.mortarNormal (Sum.inr e) : Fin d → ℝ))) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    fun e x ↦ by rw [twoFieldNormalC_smul_one fun _ ↦ rfl, smul_smul, ← add_smul]; congr 1; ring
  refine twoField_partial_global_wellPosed M sys T ρ hB hC
    (convDiffTwoFieldSystem_isPartiallyCoercive _ _ _ _ _ _ _ _ _ hdivβ_nn)
    (convDiffTwoFieldSystem_hasConstantBAndZeroOffDiagG _ _ _ _ _ _ _ _ _)
    (jointlyInjectiveCol_canonicalBasisColVec d) (continuousOn_convDiffStab M hβ_c1) hρ_cont
    (fun _ _ _ _ ↦ by
      rw [twoFieldNormalC_smul_one fun _ ↦ rfl]; exact isQuadNonneg_half_add_convDiffStab _)
    (fun _ _ _ _ v hv ↦ by
      rw [twoFieldNormalC_smul_one fun _ ↦ rfl] at hv
      exact eq_zero_of_half_add_convDiffStab _ hv)
    (fun e he x hx ↦ by
      rw [hM_eq]; exact isQuadNonneg_smul_one (mul_nonneg (by norm_num) (hM1 e he x hx)))
    (fun K ↦ reachesBdry_mono (fun e he ↦ Or.elim he Or.inl fun hpos ↦ Or.inr fun x hx v hv ↦ by
      rw [hM_eq] at hv
      exact posDef_smul_one_eq_zero (mul_pos (by norm_num) (hpos x hx)) hv) (hconn K))

/-- Boundary admissibility `(M.1)–(M.2)` (`eq:FdsMBnd_mixed`, line 237) for convection-diffusion. -/
theorem convDiffBdryOp_isAdmissible {d : ℕ} {α ρ βn : ℝ} (hα : α = 1 ∨ α = -1)
    (hM : 0 ≤ 2 * ρ + βn) {n : Fin d → ℝ} (hn : n ≠ 0) :
    IsAdmissibleBdryOp (convDiffBoundaryOp n βn)
      (twoFieldBdryOp α (Matrix.replicateCol (Fin 1) n)
        ((2 * ρ + βn) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) :=
  convDiffTwoFieldSystem_isAdmissibleBdryOp hα hM hn

/-- Three-regime specialization of `convDiffBdryOp_isAdmissible` (`eq:FdsMBnd_mixed`, line 237). -/
theorem convDiffBdryOp_isAdmissible_cases {d : ℕ} {n : Fin d → ℝ} (hn : n ≠ 0) (βn : ℝ) :
    (0 ≤ βn → IsAdmissibleBdryOp (convDiffBoundaryOp n βn)
      (twoFieldBdryOp 1 (Matrix.replicateCol (Fin 1) n)
        ((2 * (1 / 2 : ℝ) + βn) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))) ∧
    (βn = 0 → IsAdmissibleBdryOp (convDiffBoundaryOp n βn)
      (twoFieldBdryOp (-1) (Matrix.replicateCol (Fin 1) n)
        ((2 * (0 : ℝ) + βn) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))) ∧
    (βn < 0 → IsAdmissibleBdryOp (convDiffBoundaryOp n βn)
      (twoFieldBdryOp (-1) (Matrix.replicateCol (Fin 1) n)
        ((2 * (-βn) + βn) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))) :=
  ⟨fun h ↦ convDiffBdryOp_isAdmissible (Or.inl rfl) (by linarith) hn,
   fun h ↦ convDiffBdryOp_isAdmissible (Or.inr rfl) (by linarith) hn,
   fun h ↦ convDiffBdryOp_isAdmissible (Or.inr rfl) (by linarith) hn⟩

/-- Repaired boundary kinds for `(HB.1)` Eriksson--Johnson. -/
def hb1Kind : Fin 2 ⊕ Fin 2 → BdryKind
  | Sum.inl 0 => .dirichlet | Sum.inr 0 => .robin | Sum.inl 1 => .neumann | Sum.inr 1 => .neumann

@[simp] theorem hb1Kind_inl_zero : hb1Kind (Sum.inl 0) = .dirichlet := by rfl
@[simp] theorem hb1Kind_inr_zero : hb1Kind (Sum.inr 0) = .robin := by rfl
@[simp] theorem hb1Kind_inl_one : hb1Kind (Sum.inl 1) = .neumann := by rfl
@[simp] theorem hb1Kind_inr_one : hb1Kind (Sum.inr 1) = .neumann := by rfl

/-- Initial one-cell unit-square mesh for `(HB.1)` Eriksson--Johnson (`deg = 2`, `hb1Kind`). -/
def hb1Mesh : MortarMesh 2 (Fin 1) Empty (Fin 2 ⊕ Fin 2) :=
  boxOneCellMesh ![0, 0] ![1, 1] unitSquare_hab' 2 hb1Kind

/-- Every cell of `hb1Mesh` lies inside `(hb1ConvDiffSystem ε hε).Ω`. -/
theorem hb1Mesh_subset_domain (ε : ℝ) (hε : 0 < ε) (K : Fin 1) :
    (hb1Mesh.cell K).openSet ⊆ (hb1ConvDiffSystem ε hε).Ω := by
  rw [hb1ConvDiffSystem_Ω, hb1Mesh, unitSquareBox_openSet]

/-- Cellwise `C¹` regularity for the `B` flux block of `hb1ConvDiffSystem ε hε` on `hb1Mesh`. -/
theorem isCellwiseC1On_hb1ConvDiff_B (ε : ℝ) (hε : 0 < ε) :
    IsCellwiseC1On hb1Mesh (hb1ConvDiffSystem ε hε).Ω (hb1ConvDiffSystem ε hε).B := by
  rw [show (hb1ConvDiffSystem ε hε).B = fun k _ ↦ canonicalBasisColVec 2 k from
    funext₂ (hb1ConvDiffSystem_B ε hε)]
  exact isCellwiseC1On_canonicalBasisColVec hb1Mesh _ (hb1Mesh_subset_domain ε hε)

/-- Cellwise `C¹` regularity for the `C` flux block of `hb1ConvDiffSystem ε hε` on `hb1Mesh`. -/
theorem isCellwiseC1On_hb1ConvDiff_C (ε : ℝ) (hε : 0 < ε) :
    IsCellwiseC1On hb1Mesh (hb1ConvDiffSystem ε hε).Ω (hb1ConvDiffSystem ε hε).C :=
  (isCellwiseC1On_iff _ _ _).2 ⟨hb1Mesh_subset_domain ε hε, fun _ ↦
    ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun k r c ↦ by
      obtain ⟨rfl, rfl⟩ : r = 0 ∧ c = 0 := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      rw [show (fun y ↦ (hb1ConvDiffSystem ε hε).C k y 0 0) = fun _ ↦ hb1VelocityAligned 0 k from
        funext fun y ↦ by simp [hb1ConvDiffSystem_C]]; exact contDiffOn_const⟩⟩

/-- Continuity of `convDiffStab (hb1VelocityAligned x ⬝ᵥ (hb1Mesh.cell K).normal f)`. -/
theorem continuousOn_hb1Stab (K : Fin 1) (f : Fin (hb1Mesh.cell K).numFacets) :
    ContinuousOn
      (fun x ↦ convDiffStab (hb1VelocityAligned x ⬝ᵥ ((hb1Mesh.cell K).normal f : Fin 2 → ℝ)))
      (hb1Mesh.cell K).closedSet :=
  continuousOn_convDiffStab (β := hb1VelocityAligned) hb1Mesh
    (fun _ ↦ ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun k ↦ by
      rw [show (fun y ↦ hb1VelocityAligned y k) = fun _ ↦ ![1, 0] k from
        funext fun y ↦ congrFun (hb1VelocityAligned_apply y) k]; exact contDiffOn_const⟩) K f

/-- Robin/Neumann coefficient `ρ` on `hb1Mesh`: `1` on inflow `{x = 0}` and `0` on `{y = 0, 1}`. -/
def hb1RobinFun : Fin 2 ⊕ Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ
  | Sum.inr 0 => fun _ ↦ 1 | _ => fun _ ↦ 0

@[simp] theorem hb1RobinFun_inr_zero (x : EuclideanSpace ℝ (Fin 2)) :
    hb1RobinFun (Sum.inr 0) x = 1 := by rfl
@[simp] theorem hb1RobinFun_inl_one (x : EuclideanSpace ℝ (Fin 2)) :
    hb1RobinFun (Sum.inl 1) x = 0 := by rfl
@[simp] theorem hb1RobinFun_inr_one (x : EuclideanSpace ℝ (Fin 2)) :
    hb1RobinFun (Sum.inr 1) x = 0 := by rfl

/-- Continuity of `hb1RobinFun e` on `(hb1Mesh.cell (hb1Mesh.bdryCell e)).closedSet`. -/
theorem continuousOn_hb1RobinFun (e : Fin 2 ⊕ Fin 2) :
    ContinuousOn (hb1RobinFun e) (hb1Mesh.cell (hb1Mesh.bdryCell e)).closedSet := by
  rcases sum_fin2_cases e with rfl | rfl | rfl | rfl <;> exact continuousOn_const

/-- Outflow boundary trace output functional `J(Z_h) = ⟨û_h, 1⟩_{∂Ω_right}` for `(HB.1)`. -/
def hb1OutputDual : Module.Dual ℝ (twoFieldPrimalSpace hb1Mesh 2 1) where
  toFun z := hb1Mesh.mortarL2Inner (Sum.inr (Sum.inl 0)) (z.2.2 (Sum.inr (Sum.inl 0))).1
    (fun _ _ ↦ 1)
  map_add' z₁ z₂ := hb1Mesh.mortarL2Inner_add_left (Sum.inr (Sum.inl 0))
    (z₁.2.2 (Sum.inr (Sum.inl 0))).2 (z₂.2.2 (Sum.inr (Sum.inl 0))).2
    ((hb1Mesh.mem_traceSpace_iff).2
      ⟨constPolyVec 2 (hb1Mesh.mortarDeg (Sum.inr (Sum.inl 0))) (fun _ ↦ 1), fun _ ↦ by simp⟩)
  map_smul' c z := hb1Mesh.mortarL2Inner_smul_left (Sum.inr (Sum.inl 0)) c _ _

theorem hb1OutputDual_def (z : twoFieldPrimalSpace hb1Mesh 2 1) :
    hb1OutputDual z = hb1Mesh.mortarL2Inner (Sum.inr (Sum.inl 0))
      (z.2.2 (Sum.inr (Sum.inl 0))).1 (fun _ _ ↦ 1) := by rfl

/-- Restriction of inflow data `gIn` to the open inflow segment `{x = 0, 0 < y < 1}`. -/
def hb1InflowIndicator (gIn : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ) :
    EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ :=
  Set.indicator {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ 0 < x 1 ∧ x 1 < 1} gIn

private lemma hb1InflowIndicator_integrable (gIn : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ)
    (hgIn : IntegrableOn gIn (hb1Mesh.bdryGeom (Sum.inr 0)) μHE[1])
    (e : Fin 2 ⊕ Fin 2) (he : hb1Mesh.bdryKind e ≠ .dirichlet) :
    IntegrableOn (hb1InflowIndicator gIn) (hb1Mesh.bdryGeom e) μHE[1] := by
  have hS : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ 0 < x 1 ∧ x 1 < 1} :=
    (coord_measurable 0 (measurableSet_singleton 0)).inter
      ((measurableSet_lt measurable_const (coord_measurable 1)).inter
        (measurableSet_lt (coord_measurable 1) measurable_const))
  rcases sum_fin2_cases e with rfl | rfl | rfl | rfl <;> first
    | exact absurd rfl he | exact hgIn.indicator hS
    | exact integrableOn_zero.congr_fun (fun x hx ↦ (Set.indicator_of_notMem (fun h ↦ by
        simp only [hb1Mesh, boxOneCellMesh_bdryGeom, Set.mem_ofPred_eq, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx
        linarith [hx.1, h.2.1, h.2.2]) gIn).symm) (hb1Mesh.mortarGeom_measurable (Sum.inr _))

/-- Primal right-hand side functional for `(HB.1)` Eriksson--Johnson on `hb1Mesh`. -/
def hb1PrimalRhs (gIn : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ)
    (hgIn : IntegrableOn gIn (hb1Mesh.bdryGeom (Sum.inr 0)) μHE[1]) :
    Module.Dual ℝ (twoFieldPrimalSpace hb1Mesh 2 1) :=
  twoFieldPrimalRhs hb1Mesh 0 0 0 (hb1InflowIndicator gIn)
    (fun _ ↦ integrableOn_zero) (fun _ ↦ integrableOn_zero)
    (fun _ _ ↦ integrableOn_zero) (hb1InflowIndicator_integrable gIn hgIn)

@[simp] theorem hb1PrimalRhs_apply (gIn : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ)
    (hgIn : IntegrableOn gIn (hb1Mesh.bdryGeom (Sum.inr 0)) μHE[1])
    (w : twoFieldPrimalSpace hb1Mesh 2 1) :
    hb1PrimalRhs gIn hgIn w =
      twoFieldPrimalRhsFun hb1Mesh 0 0 0 (hb1InflowIndicator gIn) w :=
  twoFieldPrimalRhs_apply _ _ _ _ _ _ _ _ _ w

private lemma hb1ConvDiffSystem_normalC_eq (ε : ℝ) (hε : 0 < ε) (n : Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    twoFieldNormalC (hb1ConvDiffSystem ε hε) n x =
      (hb1VelocityAligned x ⬝ᵥ n) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j
  simp only [normalFluxOp_apply, hb1ConvDiffSystem_C, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, dotProduct]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- **Concrete well-posedness for `(HB.1)` Eriksson--Johnson** (Subsection 5.3, lines 243--272,
467--510) for every `ε > 0` and integrable inflow data `gIn`. -/
theorem hb1_erikssonJohnson_wellPosed (ε : ℝ) (hε : 0 < ε)
    (gIn : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ)
    (hgIn : IntegrableOn gIn (hb1Mesh.bdryGeom (Sum.inr 0)) μHE[1]) :
    let sys := hb1ConvDiffSystem ε hε
    let T : ∀ J : Fin 1, Fin (hb1Mesh.cell J).numFacets → EuclideanSpace ℝ (Fin 2) →
        Matrix (Fin 1) (Fin 1) ℝ :=
      fun J f x ↦ convDiffStab (hb1VelocityAligned x ⬝ᵥ ((hb1Mesh.cell J).normal f : Fin 2 → ℝ))
    let hB := isCellwiseC1On_hb1ConvDiff_B ε hε
    let hC := isCellwiseC1On_hb1ConvDiff_C ε hε
    let B := twoFieldPrimalBilin hb1Mesh sys T hb1RobinFun hB hC continuousOn_hb1Stab
      (fun e _ ↦ continuousOn_hb1RobinFun e)
    (∀ K : Fin 1, (hb1Mesh.cell K).openSet ⊆ sys.Ω) ∧
    (∀ e : Fin 2 ⊕ Fin 2, hb1Mesh.bdryKind e ≠ .dirichlet → ∀ x ∈ hb1Mesh.bdryGeom e,
      0 ≤ 2 * hb1RobinFun e x + hb1VelocityAligned x ⬝ᵥ (hb1Mesh.mortarNormal (Sum.inr e) :
        Fin 2 → ℝ)) ∧
    (∀ e : Fin 2 ⊕ Fin 2, ∀ x ∈ hb1Mesh.bdryGeom e,
      let n : Fin 2 → ℝ := hb1Mesh.mortarNormal (Sum.inr e)
      let Bn : Matrix (Fin 2) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) n
      let βn : ℝ := hb1VelocityAligned x ⬝ᵥ n
      if hb1Mesh.bdryKind e = .dirichlet then
        IsAdmissibleBdryOp (convDiffBoundaryOp n βn)
          (twoFieldBdryOp 1 Bn ((2 * (1 / 2 : ℝ) + βn) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
      else
        IsAdmissibleBdryOp (convDiffBoundaryOp n βn)
          (twoFieldBdryOp (-1) Bn ((2 * hb1RobinFun e x + βn) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))) ∧
    hb1Mesh.IsConnectedToBdry {e : Fin 2 ⊕ Fin 2 | hb1Mesh.bdryKind e = .dirichlet ∨
      ∀ x ∈ hb1Mesh.bdryGeom e,
        0 < 2 * hb1RobinFun e x + hb1VelocityAligned x ⬝ᵥ (hb1Mesh.mortarNormal (Sum.inr e) :
          Fin 2 → ℝ)} ∧
    (∃! sol, ∀ test, B sol test = hb1PrimalRhs gIn hgIn test) ∧
    (∃! ψ, ∀ δz, B δz ψ = -hb1OutputDual δz) := by
  intro sys T hB hC B
  have hnorm : ∀ s, hb1Mesh.mortarNormal (Sum.inr s) = unitSquareCell.normal (unitSquareFacet s) :=
    unitBoxMesh_mortarNormal_eq hb1Kind
  have hM1 : ∀ e, hb1Mesh.bdryKind e ≠ .dirichlet → ∀ x ∈ hb1Mesh.bdryGeom e,
      0 ≤ 2 * hb1RobinFun e x + hb1VelocityAligned x ⬝ᵥ (hb1Mesh.mortarNormal (Sum.inr e) :
        Fin 2 → ℝ) := fun e he x _ ↦ by
    rw [hnorm]; obtain ⟨hIn, _, hBot, hTop⟩ := hb1VelocityAligned_dot_normal x
    rcases sum_fin2_cases e with rfl | rfl | rfl | rfl
    · exact absurd rfl he
    · rw [hb1RobinFun_inl_one, hTop]; norm_num
    · rw [hb1RobinFun_inr_zero, hIn]; norm_num
    · rw [hb1RobinFun_inr_one, hBot]; norm_num
  have hconn : hb1Mesh.IsConnectedToBdry {e : Fin 2 ⊕ Fin 2 | hb1Mesh.bdryKind e = .dirichlet ∨
      ∀ x ∈ hb1Mesh.bdryGeom e, 0 < 2 * hb1RobinFun e x +
        hb1VelocityAligned x ⬝ᵥ (hb1Mesh.mortarNormal (Sum.inr e) : Fin 2 → ℝ)} :=
    isConnectedToBdry_boxOneCellMesh _ _ _ _ _ (e₀ := Sum.inl 0) (Or.inl rfl)
  have hB_inj : JointlyInjectiveCol (fun k ↦ sys.B k 0) :=
    (show (fun k ↦ sys.B k 0) = fun k ↦ canonicalBasisColVec 2 k from
      funext fun k ↦ hb1ConvDiffSystem_B ε hε k 0) ▸ jointlyInjectiveCol_canonicalBasisColVec 2
  have hM_eq : ∀ e x, (1 / 2 : ℝ) • twoFieldNormalC sys (hb1Mesh.mortarNormal (Sum.inr e)) x +
      hb1RobinFun e x • (1 : Matrix (Fin 1) (Fin 1) ℝ) = ((1 / 2 : ℝ) * (2 * hb1RobinFun e x +
        hb1VelocityAligned x ⬝ᵥ (hb1Mesh.mortarNormal (Sum.inr e) : Fin 2 → ℝ))) •
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun e x ↦ by
    rw [hb1ConvDiffSystem_normalC_eq, smul_smul, ← add_smul]; congr 1; ring
  have ⟨hp, ha⟩ := twoField_partial_global_wellPosed hb1Mesh sys T hb1RobinFun hB hC
    (hb1ConvDiffSystem_isPartiallyCoercive ε hε)
    (hb1ConvDiffSystem_hasConstantBAndZeroOffDiagG ε hε)
    hB_inj continuousOn_hb1Stab (fun e _ ↦ continuousOn_hb1RobinFun e)
    (fun _ _ _ _ ↦ by rw [hb1ConvDiffSystem_normalC_eq]; exact isQuadNonneg_half_add_convDiffStab _)
    (fun _ _ _ _ v hv ↦ by
      rw [hb1ConvDiffSystem_normalC_eq] at hv; exact eq_zero_of_half_add_convDiffStab _ hv)
    (fun e he x hx ↦ by
      rw [hM_eq]; exact isQuadNonneg_smul_one (mul_nonneg (by norm_num) (hM1 e he x hx)))
    (fun K ↦ reachesBdry_mono (fun e he ↦ Or.elim he Or.inl fun hpos ↦ Or.inr fun x hx v hv ↦ by
      rw [hM_eq] at hv; exact posDef_smul_one_eq_zero (mul_pos (by norm_num) (hpos x hx)) hv)
      (hconn K))
  refine ⟨hb1Mesh_subset_domain ε hε, hM1, fun e x _ ↦ ?_, hconn,
    hp (hb1PrimalRhs gIn hgIn), ha (-hb1OutputDual)⟩
  rw [hnorm]
  have hn_ne : (unitSquareCell.normal (unitSquareFacet e) : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
    have h1 := unitSquareCell.unit_normal (unitSquareFacet e)
    rw [show unitSquareCell.normal (unitSquareFacet e) = 0 from PiLp.ext (congrFun h0),
      norm_zero] at h1; norm_num at h1
  obtain ⟨hIn, hOut, hBot, hTop⟩ := hb1VelocityAligned_dot_normal x
  rcases sum_fin2_cases e with rfl | rfl | rfl | rfl
  · simp only [show hb1Mesh.bdryKind (Sum.inl 0) = .dirichlet from rfl, ↓reduceIte]
    exact convDiffBdryOp_isAdmissible (Or.inl rfl) (by rw [hOut]; norm_num) hn_ne
  · simp only [show hb1Mesh.bdryKind (Sum.inl 1) ≠ .dirichlet from BdryKind.noConfusion,
      ↓reduceIte, hb1RobinFun_inl_one]
    exact convDiffBdryOp_isAdmissible (Or.inr rfl) (by rw [hTop]; norm_num) hn_ne
  · simp only [show hb1Mesh.bdryKind (Sum.inr 0) ≠ .dirichlet from BdryKind.noConfusion,
      ↓reduceIte, hb1RobinFun_inr_zero]
    exact convDiffBdryOp_isAdmissible (Or.inr rfl) (by rw [hIn]; norm_num) hn_ne
  · simp only [show hb1Mesh.bdryKind (Sum.inr 1) ≠ .dirichlet from BdryKind.noConfusion,
      ↓reduceIte, hb1RobinFun_inr_one]
    exact convDiffBdryOp_isAdmissible (Or.inr rfl) (by rw [hBot]; norm_num) hn_ne

/-- **Erratum counterexample for the `(HB.1)` boundary-label swap** (`5_Numerical_Results.tex`,
line 502): `OutBnd {x = 1}` assigned to `.robin` with `ρ = -(β · n) = -1` violates `(M.1)`. -/
theorem exists_not_M1_hb1_literal_bc_swap (ε : ℝ) (hε : 0 < ε) :
    let kindLit : Fin 2 ⊕ Fin 2 → BdryKind
      | Sum.inr 0 => .dirichlet | Sum.inl 0 => .robin | _ => .neumann
    let M := boxOneCellMesh ![0, 0] ![1, 1] unitSquare_hab' 2 kindLit
    let sys := hb1ConvDiffSystem ε hε
    let ρLit : Fin 2 ⊕ Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun e x ↦
      if M.bdryKind e = .dirichlet then 1 / 2 else if M.bdryKind e = .neumann then 0
      else -(hb1VelocityAligned x ⬝ᵥ (M.mortarNormal (Sum.inr e) : Fin 2 → ℝ))
    M.bdryKind (Sum.inl 0) = .robin ∧ (M.bdryGeom (Sum.inl 0)).Nonempty ∧
      ∀ x ∈ M.bdryGeom (Sum.inl 0),
        hb1VelocityAligned x ⬝ᵥ (M.mortarNormal (Sum.inr (Sum.inl 0)) : Fin 2 → ℝ) = 1 ∧
        ρLit (Sum.inl 0) x = -1 ∧ 2 * ρLit (Sum.inl 0) x +
          hb1VelocityAligned x ⬝ᵥ (M.mortarNormal (Sum.inr (Sum.inl 0)) : Fin 2 → ℝ) = -1 ∧
        (1 / 2 : ℝ) • twoFieldNormalC sys (M.mortarNormal (Sum.inr (Sum.inl 0))) x +
          ρLit (Sum.inl 0) x • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
          (-1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
        ¬ IsQuadNonneg ((1 / 2 : ℝ) • twoFieldNormalC sys (M.mortarNormal (Sum.inr (Sum.inl 0))) x +
          ρLit (Sum.inl 0) x • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  intro kindLit M sys ρLit
  refine ⟨rfl, M.mortarGeom_nonempty (Sum.inr (Sum.inl 0)), fun x _ ↦ ?_⟩
  have hdot : hb1VelocityAligned x ⬝ᵥ (M.mortarNormal (Sum.inr (Sum.inl 0)) : Fin 2 → ℝ) = 1 := by
    rw [unitBoxMesh_mortarNormal_eq kindLit (Sum.inl 0)]
    exact (hb1VelocityAligned_dot_normal x).2.1
  have hρ : ρLit (Sum.inl 0) x = -1 := by
    simp only [ρLit, show M.bdryKind (Sum.inl 0) ≠ .dirichlet from BdryKind.noConfusion,
      ↓reduceIte, show M.bdryKind (Sum.inl 0) ≠ .neumann from BdryKind.noConfusion, hdot]
  have hmat : (1 / 2 : ℝ) • twoFieldNormalC sys (M.mortarNormal (Sum.inr (Sum.inl 0))) x +
      ρLit (Sum.inl 0) x • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      (-1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hb1ConvDiffSystem_normalC_eq, hdot, one_smul, hρ, ← add_smul]; congr 1; norm_num
  refine ⟨hdot, hρ, by linarith, hmat, fun hnn ↦ ?_⟩
  have hq := hnn (fun _ ↦ 1)
  rw [hmat, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hq
  simp only [dotProduct, Fin.sum_univ_one, mul_one] at hq; linarith

end Subsection53
end Papers.arxiv_2304_03690
end
