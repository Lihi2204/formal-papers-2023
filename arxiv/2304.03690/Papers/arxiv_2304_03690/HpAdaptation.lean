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

public import Papers.arxiv_2304_03690.AdjointOneField
public import Papers.arxiv_2304_03690.AdjointTwoField

/-!
# $hp$-Adaptation Error Indicators, Dual-Weighted Residuals, and Refinement Algorithm

This module formalizes Section 4 (`sec:strategy_hp`, lines 1--207) and the discrete adjoint sign
convention of Appendix A (`sec:adjoint_hdg`, lines 21, 27, 63, 70, 75) of `arXiv:2304.03690`:
difference jumps `mortarDiffJump` and `facetMeasure`; Dolejší (`eq:local_error_est_doleji`) and
global (`eq:global_error_est`) error indicators; one-field (`eq:res_Fds_one`), two-field
(`eq:res_Fds_two`), and unified residuals together with `adjointLocalErrorIndicator`
(`eq:local_error_est_adjoint`); exact bilinear residual bridges and linear DWR identities
(`eq:output_error`); and `localRegularityIndicator` (`eq:local_reg_est`) with `hpAdaptTag`
(`alg:hp_algm`). Counterexamples refuting the literal printed expressions in `eq:res_Fds_one` and
`eq:res_Fds_two` are formalized in `HpAdaptationErrata`.

## Formalization Notes

* In `eq:res_Fds_one` (`4_Strategy_of_hp-adaptation.tex`, lines 66--72), the one-field boundary
  residual carries the reversed sign on `½(A_n - M) g` from `eq:Fds_one_hp_hdg_global` and uses
  the opposite relative sign on skeleton terms compared to `oneFieldPrimalBilin -
  oneFieldPrimalRhs`. `oneFieldTraceResidual` matches `oneFieldPrimalBilin - oneFieldPrimalRhs`
  while `oneFieldTraceResidualLiteral` records the literal text
  (`not_dwr_exact_identity_oneFieldResidualLiteral` in `HpAdaptationErrata`).
* In `eq:res_Fds_two` (`4_Strategy_of_hp-adaptation.tex`, lines 106--112), the Dirichlet trace term
  prints `+\langle C_n \hat{u}_h, \hat{v}_h \rangle_{e \cap \Gamma_D}` instead of
  `\langle \hat{u}_h, \hat{v}_h \rangle_{e \cap \Gamma_D}`, omits the `g_D`/`g_{N,R}` boundary-data
  terms, and uses the opposite sign on interior/Neumann-Robin skeleton terms relative to
  `twoFieldPrimalBilin - twoFieldPrimalRhs`. `twoFieldTraceResidual` matches
  `twoFieldPrimalBilin - twoFieldPrimalRhs` while `twoFieldTraceResidualLiteral` records the
  literal text (`not_dwr_exact_identity_twoFieldResidualLiteral` in `HpAdaptationErrata`).
-/

public section

noncomputable section

open MeasureTheory Module Set TauCeti
open scoped Matrix.Norms.Elementwise MatrixOrder

namespace Papers.arxiv_2304_03690

open Matrix

/-! ### 1. Difference Jumps and Facet Measure -/

section JumpsAndMeasure

variable {d m : ℕ} {Cell IntMortar BdryMortar : Type*}
  (M : MortarMesh d Cell IntMortar BdryMortar)

/-- Difference jump `⟦q_h⟧`: `q_h⁻ - q_h⁺` on interior mortars and `q_h` on boundary mortars
(distinct from the sum-convention flux jump `f⁻ + f⁺`). -/
def mortarDiffJump (q : VolumeSpace M m) (e : IntMortar ⊕ BdryMortar) :
    M.mortarGeom e → Fin m → ℝ :=
  match e with
  | Sum.inl e => fun x ↦
      evalPolyVec (q (M.intLeftCell e)) x.1 - evalPolyVec (q (M.intRightCell e)) x.1
  | Sum.inr e => fun x ↦ evalPolyVec (q (M.bdryCell e)) x.1

/-- Definitional equation for `mortarDiffJump` on an interior mortar. -/
theorem mortarDiffJump_inl_def (q : VolumeSpace M m) (e : IntMortar) :
    mortarDiffJump M q (Sum.inl e) = fun x ↦
      evalPolyVec (q (M.intLeftCell e)) x.1 - evalPolyVec (q (M.intRightCell e)) x.1 := by rfl

/-- Definitional equation for `mortarDiffJump` on a boundary mortar. -/
theorem mortarDiffJump_inr_def (q : VolumeSpace M m) (e : BdryMortar) :
    mortarDiffJump M q (Sum.inr e) = fun x ↦ evalPolyVec (q (M.bdryCell e)) x.1 := by rfl

@[simp, grind =] theorem mortarDiffJump_inl_apply (q : VolumeSpace M m) (e : IntMortar)
    (x : M.mortarGeom (Sum.inl e)) : mortarDiffJump M q (Sum.inl e) x =
      evalPolyVec (q (M.intLeftCell e)) x.1 - evalPolyVec (q (M.intRightCell e)) x.1 := by rfl

@[simp, grind =] theorem mortarDiffJump_inr_apply (q : VolumeSpace M m) (e : BdryMortar)
    (x : M.mortarGeom (Sum.inr e)) :
    mortarDiffJump M q (Sum.inr e) x = evalPolyVec (q (M.bdryCell e)) x.1 := by rfl

/-- `mortarDiffJump` packaged in `M.TraceSpace e m`. -/
def mortarDiffJumpTrace (q : VolumeSpace M m) (e : IntMortar ⊕ BdryMortar) : M.TraceSpace e m :=
  match e with
  | Sum.inl e =>
    M.restrictToMortarLM (M.intLeftCell e) (Sum.inl e) (M.cellDeg_left_le_mortarDeg e) m
      (q (M.intLeftCell e)) -
    M.restrictToMortarLM (M.intRightCell e) (Sum.inl e) (M.cellDeg_right_le_mortarDeg e) m
      (q (M.intRightCell e))
  | Sum.inr e =>
    M.restrictToMortarLM (M.bdryCell e) (Sum.inr e) (M.cellDeg_bdry_le_mortarDeg e) m
      (q (M.bdryCell e))

@[simp] theorem coe_mortarDiffJumpTrace (q : VolumeSpace M m) (e : IntMortar ⊕ BdryMortar) :
    (mortarDiffJumpTrace M q e).1 = mortarDiffJump M q e := by cases e <;> rfl

/-- `mortarDiffJump M q e` belongs to `M.TraceSpace e m`. -/
theorem mortarDiffJump_mem_traceSpace (q : VolumeSpace M m) (e : IntMortar ⊕ BdryMortar) :
    mortarDiffJump M q e ∈ M.TraceSpace e m := by
  rw [← coe_mortarDiffJumpTrace]; exact (mortarDiffJumpTrace M q e).2

/-- On an interior mortar, `⟨⟦q⟧, ⟦q⟧⟩_e = 0` iff `q⁻ = q⁺` pointwise on `M.intGeom e`. -/
theorem mortarDiffJump_eq_zero_iff (q : VolumeSpace M m) (e : IntMortar) :
    M.mortarL2Inner (Sum.inl e) (mortarDiffJump M q (Sum.inl e))
        (mortarDiffJump M q (Sum.inl e)) = 0 ↔
      ∀ x ∈ M.intGeom e,
        evalPolyVec (q (M.intLeftCell e)) x = evalPolyVec (q (M.intRightCell e)) x := by
  have h := M.mortarL2Inner_self_eq_zero_iff (Sum.inl e) (mortarDiffJumpTrace M q (Sum.inl e))
  rw [coe_mortarDiffJumpTrace, Subtype.ext_iff, coe_mortarDiffJumpTrace, Submodule.coe_zero] at h
  exact h.trans ⟨fun h0 x hx ↦ sub_eq_zero.mp (congrFun h0 (⟨x, hx⟩ : M.mortarGeom (Sum.inl e))),
    fun h0 ↦ funext fun x ↦ funext fun j ↦ sub_eq_zero.mpr (congrFun (h0 x.1 x.2) j)⟩

/-- On a boundary mortar, `⟨q, q⟩_e = 0` iff `q = 0` pointwise on `M.bdryGeom e`. -/
theorem mortarDiffJump_inr_eq_zero_iff (q : VolumeSpace M m) (e : BdryMortar) :
    M.mortarL2Inner (Sum.inr e) (mortarDiffJump M q (Sum.inr e))
        (mortarDiffJump M q (Sum.inr e)) = 0 ↔
      ∀ x ∈ M.bdryGeom e, evalPolyVec (q (M.bdryCell e)) x = 0 := by
  have h := M.mortarL2Inner_self_eq_zero_iff (Sum.inr e) (mortarDiffJumpTrace M q (Sum.inr e))
  rw [coe_mortarDiffJumpTrace, Subtype.ext_iff, coe_mortarDiffJumpTrace, Submodule.coe_zero] at h
  exact h.trans ⟨fun h0 x hx ↦ congrFun h0 (⟨x, hx⟩ : M.mortarGeom (Sum.inr e)),
    fun h0 ↦ funext fun x ↦ funext fun j ↦ congrFun (h0 x.1 x.2) j⟩

/-- `(d - 1)`-dimensional Euclidean Hausdorff measure `|F|` of facet `f` of cell `K`. -/
def facetMeasure (K : Cell) (f : Fin (M.cell K).numFacets) : ℝ :=
  μHE[d - 1].real ((M.cell K).facet f)

/-- Definitional equation for `facetMeasure`. -/
theorem facetMeasure_def (K : Cell) (f : Fin (M.cell K).numFacets) :
    facetMeasure M K f = μHE[d - 1].real ((M.cell K).facet f) := by rfl

/-- Every facet measure is nonnegative. -/
theorem facetMeasure_nonneg (K : Cell) (f : Fin (M.cell K).numFacets) :
    0 ≤ facetMeasure M K f := MeasureTheory.measureReal_nonneg

/-- Any facet containing an interior mortar has strictly positive `facetMeasure`. -/
theorem facetMeasure_pos_of_mem_int [Fintype IntMortar] {K : Cell} {f : Fin (M.cell K).numFacets}
    {e : IntMortar} (he : e ∈ M.facetIntMortars K f) : 0 < facetMeasure M K f :=
  ENNReal.toReal_pos (lt_of_lt_of_le (M.mortarGeom_measure_pos (Sum.inl e))
    (measure_mono (M.intGeom_subset_of_mem_facetIntMortars he))).ne'
    ((M.cell K).facet_measure_lt_top f).ne

/-- Any facet containing a boundary mortar has strictly positive `facetMeasure`. -/
theorem facetMeasure_pos_of_mem_bdry [Fintype BdryMortar] {K : Cell} {f : Fin (M.cell K).numFacets}
    {e : BdryMortar} (he : e ∈ M.facetBdryMortars K f) : 0 < facetMeasure M K f :=
  ENNReal.toReal_pos (lt_of_lt_of_le (M.mortarGeom_measure_pos (Sum.inr e))
    (measure_mono (M.bdryGeom_subset_of_mem_facetBdryMortars he))).ne'
    ((M.cell K).facet_measure_lt_top f).ne

end JumpsAndMeasure

/-! ### 2. Dolejší Local Error Indicator and Global Error Indicator -/

section DolejiAndGlobalIndicators

variable {d m : ℕ} {Cell IntMortar BdryMortar : Type*}
  (M : MortarMesh d Cell IntMortar BdryMortar) (q : VolumeSpace M m)
  (gD : ∀ e : BdryMortar, M.mortarGeom (Sum.inr e) → Fin m → ℝ)

private lemma cellFacetSumMortars_eq_zero_iff [Fintype IntMortar] [Fintype BdryMortar] (K : Cell)
    {gInt : Fin (M.cell K).numFacets → IntMortar → ℝ}
    {gBdry : Fin (M.cell K).numFacets → BdryMortar → ℝ}
    (hInt : ∀ f e, 0 ≤ gInt f e) (hBdry : ∀ f e, 0 ≤ gBdry f e) :
    cellFacetSumMortars M K gInt gBdry = 0 ↔
      (∀ f, ∀ e ∈ M.facetIntMortars K f, gInt f e = 0) ∧
      (∀ f, ∀ e ∈ M.facetBdryMortars K f, gBdry f e = 0) := by
  rw [cellFacetSumMortars_def, Finset.sum_eq_zero_iff_of_nonneg fun f _ ↦ add_nonneg
    (Finset.sum_nonneg fun e _ ↦ hInt f e) (Finset.sum_nonneg fun e _ ↦ hBdry f e)]
  simp only [Finset.mem_univ, forall_const]
  simp_rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun e _ ↦ hInt _ e)
    (Finset.sum_nonneg fun e _ ↦ hBdry _ e),
    Finset.sum_eq_zero_iff_of_nonneg (fun e _ ↦ hInt _ e),
    Finset.sum_eq_zero_iff_of_nonneg (fun e _ ↦ hBdry _ e), forall_and]

/-- Dolejší local error indicator `E^{\mathrm{Doleji}}_{h,K}` measuring facet-scaled `L²` jump
discrepancies across interior, non-Dirichlet boundary, and Dirichlet boundary mortars. -/
def dolejiLocalErrorIndicator [Fintype IntMortar] [Fintype BdryMortar] (K : Cell) : ℝ :=
  Real.sqrt <| cellFacetSumMortars M K
    (fun f e ↦ (1 / facetMeasure M K f) *
      M.mortarL2Inner (Sum.inl e) (mortarDiffJump M q (Sum.inl e))
        (mortarDiffJump M q (Sum.inl e)))
    (fun f e ↦ (1 / facetMeasure M K f) *
      if M.bdryKind e = .dirichlet then
        M.mortarL2Inner (Sum.inr e) (mortarDiffJump M q (Sum.inr e) - gD e)
          (mortarDiffJump M q (Sum.inr e) - gD e)
      else M.mortarL2Inner (Sum.inr e) (mortarDiffJump M q (Sum.inr e))
        (mortarDiffJump M q (Sum.inr e)))

/-- Definitional equation for `dolejiLocalErrorIndicator`. -/
theorem dolejiLocalErrorIndicator_def [Fintype IntMortar] [Fintype BdryMortar] (K : Cell) :
    dolejiLocalErrorIndicator M q gD K = Real.sqrt (cellFacetSumMortars M K
      (fun f e ↦ (1 / facetMeasure M K f) *
        M.mortarL2Inner (Sum.inl e) (mortarDiffJump M q (Sum.inl e))
          (mortarDiffJump M q (Sum.inl e)))
      (fun f e ↦ (1 / facetMeasure M K f) *
        if M.bdryKind e = .dirichlet then
          M.mortarL2Inner (Sum.inr e) (mortarDiffJump M q (Sum.inr e) - gD e)
            (mortarDiffJump M q (Sum.inr e) - gD e)
        else M.mortarL2Inner (Sum.inr e) (mortarDiffJump M q (Sum.inr e))
          (mortarDiffJump M q (Sum.inr e)))) := by rfl

/-- `dolejiLocalErrorIndicator` is always nonnegative. -/
theorem dolejiLocalErrorIndicator_nonneg [Fintype IntMortar] [Fintype BdryMortar] (K : Cell) :
    0 ≤ dolejiLocalErrorIndicator M q gD K := Real.sqrt_nonneg _

/-- `dolejiLocalErrorIndicator M q gD K = 0` iff all interior-jump, non-Dirichlet boundary, and
Dirichlet boundary discrepancy terms on `K` vanish. -/
theorem dolejiLocalErrorIndicator_eq_zero_iff [Fintype IntMortar] [Fintype BdryMortar] (K : Cell) :
    dolejiLocalErrorIndicator M q gD K = 0 ↔
      (∀ f, ∀ e ∈ M.facetIntMortars K f, ∀ x ∈ M.intGeom e,
        evalPolyVec (q (M.intLeftCell e)) x = evalPolyVec (q (M.intRightCell e)) x) ∧
      (∀ f, ∀ e ∈ M.facetBdryMortars K f,
        if M.bdryKind e = .dirichlet then
          M.mortarL2Inner (Sum.inr e) (mortarDiffJump M q (Sum.inr e) - gD e)
            (mortarDiffJump M q (Sum.inr e) - gD e) = 0
        else ∀ x ∈ M.bdryGeom e, evalPolyVec (q (M.bdryCell e)) x = 0) := by
  have hint_nn : ∀ f e, 0 ≤ (1 / facetMeasure M K f) * M.mortarL2Inner (Sum.inl e)
      (mortarDiffJump M q (Sum.inl e)) (mortarDiffJump M q (Sum.inl e)) := fun f e ↦
    mul_nonneg (one_div_nonneg.mpr (facetMeasure_nonneg M K f)) (M.mortarL2Inner_self_nonneg _ _)
  have hbdry_nn : ∀ f e, 0 ≤ (1 / facetMeasure M K f) *
      if M.bdryKind e = .dirichlet then
        M.mortarL2Inner (Sum.inr e) (mortarDiffJump M q (Sum.inr e) - gD e)
          (mortarDiffJump M q (Sum.inr e) - gD e)
      else M.mortarL2Inner (Sum.inr e) (mortarDiffJump M q (Sum.inr e))
        (mortarDiffJump M q (Sum.inr e)) := fun f e ↦ by
    refine mul_nonneg (one_div_nonneg.mpr (facetMeasure_nonneg M K f)) ?_
    split_ifs <;> exact M.mortarL2Inner_self_nonneg _ _
  rw [dolejiLocalErrorIndicator_def, Real.sqrt_eq_zero (by
      rw [cellFacetSumMortars_def]
      exact Finset.sum_nonneg fun f _ ↦ add_nonneg
        (Finset.sum_nonneg fun e _ ↦ hint_nn f e) (Finset.sum_nonneg fun e _ ↦ hbdry_nn f e)),
    cellFacetSumMortars_eq_zero_iff M K hint_nn hbdry_nn]
  refine and_congr
    (forall_congr' fun f ↦ forall₂_congr fun e he ↦ by
      rw [mul_eq_zero, or_iff_right (one_div_ne_zero (facetMeasure_pos_of_mem_int M he).ne'),
        mortarDiffJump_eq_zero_iff])
    (forall_congr' fun f ↦ forall₂_congr fun e he ↦ by
      rw [mul_eq_zero, or_iff_right (one_div_ne_zero (facetMeasure_pos_of_mem_bdry M he).ne')]
      split_ifs <;> [exact Iff.rfl; exact mortarDiffJump_inr_eq_zero_iff M q e])

/-- Global error indicator `E_H := (∑_K E_{H,K}^2)^{1/2}`. -/
def globalErrorIndicator [Fintype Cell] (η : Cell → ℝ) : ℝ := Real.sqrt (∑ K : Cell, η K ^ 2)

/-- Definitional equation for `globalErrorIndicator`. -/
theorem globalErrorIndicator_def [Fintype Cell] (η : Cell → ℝ) :
    globalErrorIndicator η = Real.sqrt (∑ K : Cell, η K ^ 2) := by rfl

/-- `globalErrorIndicator` is always nonnegative. -/
theorem globalErrorIndicator_nonneg [Fintype Cell] (η : Cell → ℝ) :
    0 ≤ globalErrorIndicator η := Real.sqrt_nonneg _

/-- `globalErrorIndicator η = 0` iff every local error indicator vanishes. -/
theorem globalErrorIndicator_eq_zero_iff [Fintype Cell] (η : Cell → ℝ) :
    globalErrorIndicator η = 0 ↔ ∀ K : Cell, η K = 0 := by
  rw [globalErrorIndicator_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun K _ ↦ sq_nonneg (η K)),
    Finset.sum_eq_zero_iff_of_nonneg fun K _ ↦ sq_nonneg (η K)]
  simp only [Finset.mem_univ, sq_eq_zero_iff, forall_const]

/-- Each local indicator magnitude is bounded by `globalErrorIndicator`. -/
theorem abs_le_globalErrorIndicator [Fintype Cell] (η : Cell → ℝ) (K : Cell) :
    |η K| ≤ globalErrorIndicator η := by
  rw [globalErrorIndicator_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun J _ ↦ sq_nonneg (η J)) (Finset.mem_univ K))

/-- Nonnegative local indicators satisfy `η K ≤ globalErrorIndicator η`. -/
theorem le_globalErrorIndicator [Fintype Cell] {η : Cell → ℝ} {K : Cell} (hK : 0 ≤ η K) :
    η K ≤ globalErrorIndicator η := by
  simpa [abs_of_nonneg hK] using abs_le_globalErrorIndicator η K

end DolejiAndGlobalIndicators

/-! ### 3. Discrete Residuals and Adjoint Local Error Indicator -/

section DiscreteResiduals

variable {d m mSigma mU : ℕ} {Cell IntMortar BdryMortar : Type*}
  (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
  (T : (K : Cell) → Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
    Matrix (Fin m) (Fin m) ℝ)
  (M_b : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
  (f g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
  (sys₂ : TwoFieldFriedrichs d mSigma mU)
  (T₂ : (K : Cell) → Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
    Matrix (Fin mU) (Fin mU) ℝ)
  (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ)
  (fSigma : EuclideanSpace ℝ (Fin d) → Fin mSigma → ℝ)
  (fU gD gNR : EuclideanSpace ℝ (Fin d) → Fin mU → ℝ)

/-- One-sided numerical flux trace `A_n z_h + τ(z_h - ẑ_h)` on facet `(K, fac)`. -/
def oneFieldFacetFlux (z : VolumeSpace M m) (K : Cell) (fac : Fin (M.cell K).numFacets)
    (zHatVal : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin m → ℝ :=
  normalFluxOp (fun k ↦ sys.A k x) ((M.cell K).normal fac) *ᵥ evalPolyVec (z K) x +
    T K fac x *ᵥ (evalPolyVec (z K) x - zHatVal)

/-- Definitional equation for `oneFieldFacetFlux`. -/
theorem oneFieldFacetFlux_def (z : VolumeSpace M m) (K : Cell) (fac : Fin (M.cell K).numFacets)
    (zHatVal : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    oneFieldFacetFlux M sys T z K fac zHatVal x =
      normalFluxOp (fun k ↦ sys.A k x) ((M.cell K).normal fac) *ᵥ evalPolyVec (z K) x +
        T K fac x *ᵥ (evalPolyVec (z K) x - zHatVal) := by rfl

/-- One-field cell residual `R^z_{h,K}`. -/
def oneFieldLocalResidual [Fintype IntMortar] [Fintype BdryMortar] (z : VolumeSpace M m)
    (zHat : TraceProductSpace M m) (w : VolumeSpace M m) (K : Cell) : ℝ :=
  -∑ k : Fin d, cellL2Inner (M.cell K)
      (fun x ↦ sys.A k x *ᵥ evalPolyVec (z K) x) (evalPolyVec (pderivPolyVec k (w K))) +
    cellL2Inner (M.cell K) (fun x ↦ sys.G x *ᵥ evalPolyVec (z K) x) (evalPolyVec (w K)) +
    cellFacetSumMortars M K
      (fun fac e ↦ M.mortarL2Inner (Sum.inl e)
        (fun x ↦ oneFieldFacetFlux M sys T z K fac ((zHat (Sum.inl e)).1 x) x.1)
        (fun x ↦ evalPolyVec (w K) x.1))
      (fun fac e ↦ M.mortarL2Inner (Sum.inr e)
        (fun x ↦ oneFieldFacetFlux M sys T z K fac ((zHat (Sum.inr e)).1 x) x.1)
        (fun x ↦ evalPolyVec (w K) x.1)) -
    cellL2Inner (M.cell K) f (evalPolyVec (w K))

/-- Definitional equation for `oneFieldLocalResidual`. -/
theorem oneFieldLocalResidual_def [Fintype IntMortar] [Fintype BdryMortar] (z : VolumeSpace M m)
    (zHat : TraceProductSpace M m) (w : VolumeSpace M m) (K : Cell) :
    oneFieldLocalResidual M sys T f z zHat w K =
      -∑ k : Fin d, cellL2Inner (M.cell K)
          (fun x ↦ sys.A k x *ᵥ evalPolyVec (z K) x) (evalPolyVec (pderivPolyVec k (w K))) +
        cellL2Inner (M.cell K) (fun x ↦ sys.G x *ᵥ evalPolyVec (z K) x) (evalPolyVec (w K)) +
        cellFacetSumMortars M K
          (fun fac e ↦ M.mortarL2Inner (Sum.inl e)
            (fun x ↦ oneFieldFacetFlux M sys T z K fac ((zHat (Sum.inl e)).1 x) x.1)
            (fun x ↦ evalPolyVec (w K) x.1))
          (fun fac e ↦ M.mortarL2Inner (Sum.inr e)
            (fun x ↦ oneFieldFacetFlux M sys T z K fac ((zHat (Sum.inr e)).1 x) x.1)
            (fun x ↦ evalPolyVec (w K) x.1)) -
        cellL2Inner (M.cell K) f (evalPolyVec (w K)) := by rfl

/-- `oneFieldLocalResidual` equals `oneFieldLocalLHS` minus the cell forcing pairing `(f, w_K)`. -/
theorem oneFieldLocalResidual_eq_localLHS_sub [Fintype IntMortar] [Fintype BdryMortar]
    (z : VolumeSpace M m) (zHat : TraceProductSpace M m) (w : VolumeSpace M m) (K : Cell) :
    oneFieldLocalResidual M sys T f z zHat w K =
      oneFieldLocalLHS M sys T K (z K) zHat (w K) -
        cellL2Inner (M.cell K) f (evalPolyVec (w K)) := by
  have hpd : ∀ (k : Fin d) (p : PolyVec d (M.cellDeg K) m),
      partialDeriv k (evalPolyVec p) = evalPolyVec (pderivPolyVec k p) :=
    fun k p ↦ funext fun x ↦ partialDeriv_evalPolyVec k p x
  simp only [oneFieldLocalResidual_def, oneFieldLocalLHS_def, oneFieldLocalTracePairing_def,
    oneFieldFacetFlux_def, oneFieldGodunovFlux_def, hpd]

/-- Repaired one-field mortar trace residual `R^{\hat{z}}_{h,e}` aligned with
`oneFieldPrimalBilin - oneFieldPrimalRhs` (reversing the skeleton sign to `-` and restoring
`+⟨½(A_n - M_b)g, ŵ_h⟩`). -/
def oneFieldTraceResidual (z : VolumeSpace M m) (zHat wHat : TraceProductSpace M m)
    (e : IntMortar ⊕ BdryMortar) : ℝ :=
  match e with
  | Sum.inl e => -M.mortarL2Inner (Sum.inl e) (fun x ↦
      oneFieldFacetFlux M sys T z (M.intLeftCell e) (M.intLeftFacet e)
        ((zHat (Sum.inl e)).1 x) x.1 +
      oneFieldFacetFlux M sys T z (M.intRightCell e) (M.intRightFacet e)
        ((zHat (Sum.inl e)).1 x) x.1) (wHat (Sum.inl e)).1
  | Sum.inr e =>
    let K := M.bdryCell e; let fac := M.bdryFacet e; let wHatE := (wHat (Sum.inr e)).1;
    let An := fun x ↦ normalFluxOp (fun k ↦ sys.A k x) ((M.cell K).normal fac);
    -M.mortarL2Inner (Sum.inr e)
      (fun x ↦ oneFieldFacetFlux M sys T z K fac ((zHat (Sum.inr e)).1 x) x.1) wHatE +
    M.mortarL2Inner (Sum.inr e)
      (fun x ↦ ((1 / 2 : ℝ) • (An x.1 + M_b e x.1)) *ᵥ (zHat (Sum.inr e)).1 x) wHatE +
    M.mortarL2Inner (Sum.inr e)
      (fun x ↦ ((1 / 2 : ℝ) • (An x.1 - M_b e x.1)) *ᵥ g x.1) wHatE

/-- Definitional equation for `oneFieldTraceResidual` on interior mortars. -/
theorem oneFieldTraceResidual_inl_def (z : VolumeSpace M m) (zHat wHat : TraceProductSpace M m)
    (e : IntMortar) :
    oneFieldTraceResidual M sys T M_b g z zHat wHat (Sum.inl e) =
      -M.mortarL2Inner (Sum.inl e) (fun x ↦
        oneFieldFacetFlux M sys T z (M.intLeftCell e) (M.intLeftFacet e)
          ((zHat (Sum.inl e)).1 x) x.1 +
        oneFieldFacetFlux M sys T z (M.intRightCell e) (M.intRightFacet e)
          ((zHat (Sum.inl e)).1 x) x.1) (wHat (Sum.inl e)).1 := by rfl

/-- Definitional equation for `oneFieldTraceResidual` on boundary mortars. -/
theorem oneFieldTraceResidual_inr_def (z : VolumeSpace M m) (zHat wHat : TraceProductSpace M m)
    (e : BdryMortar) :
    oneFieldTraceResidual M sys T M_b g z zHat wHat (Sum.inr e) =
      let K := M.bdryCell e; let fac := M.bdryFacet e; let wHatE := (wHat (Sum.inr e)).1;
      let An := fun x ↦ normalFluxOp (fun k ↦ sys.A k x) ((M.cell K).normal fac);
      -M.mortarL2Inner (Sum.inr e)
        (fun x ↦ oneFieldFacetFlux M sys T z K fac ((zHat (Sum.inr e)).1 x) x.1) wHatE +
      M.mortarL2Inner (Sum.inr e)
        (fun x ↦ ((1 / 2 : ℝ) • (An x.1 + M_b e x.1)) *ᵥ (zHat (Sum.inr e)).1 x) wHatE +
      M.mortarL2Inner (Sum.inr e)
        (fun x ↦ ((1 / 2 : ℝ) • (An x.1 - M_b e x.1)) *ᵥ g x.1) wHatE := by rfl

/-- Literal printed one-field mortar trace residual (`4_Strategy_of_hp-adaptation.tex`,
lines 66--71). -/
def oneFieldTraceResidualLiteral (z : VolumeSpace M m) (zHat wHat : TraceProductSpace M m)
    (e : IntMortar ⊕ BdryMortar) : ℝ :=
  match e with
  | Sum.inl e => M.mortarL2Inner (Sum.inl e) (fun x ↦
      oneFieldFacetFlux M sys T z (M.intLeftCell e) (M.intLeftFacet e)
        ((zHat (Sum.inl e)).1 x) x.1 +
      oneFieldFacetFlux M sys T z (M.intRightCell e) (M.intRightFacet e)
        ((zHat (Sum.inl e)).1 x) x.1) (wHat (Sum.inl e)).1
  | Sum.inr e =>
    let K := M.bdryCell e; let fac := M.bdryFacet e; let wHatE := (wHat (Sum.inr e)).1;
    let An := fun x ↦ normalFluxOp (fun k ↦ sys.A k x) ((M.cell K).normal fac);
    M.mortarL2Inner (Sum.inr e)
      (fun x ↦ oneFieldFacetFlux M sys T z K fac ((zHat (Sum.inr e)).1 x) x.1) wHatE +
    M.mortarL2Inner (Sum.inr e)
      (fun x ↦ ((1 / 2 : ℝ) • (An x.1 - M_b e x.1)) *ᵥ g x.1) wHatE -
    M.mortarL2Inner (Sum.inr e)
      (fun x ↦ ((1 / 2 : ℝ) • (An x.1 + M_b e x.1)) *ᵥ (zHat (Sum.inr e)).1 x) wHatE

/-- Definitional equation for `oneFieldTraceResidualLiteral` on interior mortars. -/
theorem oneFieldTraceResidualLiteral_inl_def (z : VolumeSpace M m)
    (zHat wHat : TraceProductSpace M m) (e : IntMortar) :
    oneFieldTraceResidualLiteral M sys T M_b g z zHat wHat (Sum.inl e) =
      M.mortarL2Inner (Sum.inl e) (fun x ↦
        oneFieldFacetFlux M sys T z (M.intLeftCell e) (M.intLeftFacet e)
          ((zHat (Sum.inl e)).1 x) x.1 +
        oneFieldFacetFlux M sys T z (M.intRightCell e) (M.intRightFacet e)
          ((zHat (Sum.inl e)).1 x) x.1) (wHat (Sum.inl e)).1 := by rfl

/-- Definitional equation for `oneFieldTraceResidualLiteral` on boundary mortars. -/
theorem oneFieldTraceResidualLiteral_inr_def (z : VolumeSpace M m)
    (zHat wHat : TraceProductSpace M m) (e : BdryMortar) :
    oneFieldTraceResidualLiteral M sys T M_b g z zHat wHat (Sum.inr e) =
      let K := M.bdryCell e; let fac := M.bdryFacet e; let wHatE := (wHat (Sum.inr e)).1;
      let An := fun x ↦ normalFluxOp (fun k ↦ sys.A k x) ((M.cell K).normal fac);
      M.mortarL2Inner (Sum.inr e)
        (fun x ↦ oneFieldFacetFlux M sys T z K fac ((zHat (Sum.inr e)).1 x) x.1) wHatE +
      M.mortarL2Inner (Sum.inr e)
        (fun x ↦ ((1 / 2 : ℝ) • (An x.1 - M_b e x.1)) *ᵥ g x.1) wHatE -
      M.mortarL2Inner (Sum.inr e)
        (fun x ↦ ((1 / 2 : ℝ) • (An x.1 + M_b e x.1)) *ᵥ (zHat (Sum.inr e)).1 x) wHatE := by rfl

/-- Full repaired one-field HDG residual `R^{\mathrm{one}}_h`. -/
def oneFieldResidual [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (z w : VolumeSpace M m) (zHat wHat : TraceProductSpace M m) : ℝ :=
  ∑ K : Cell, oneFieldLocalResidual M sys T f z zHat w K +
    ∑ e : IntMortar ⊕ BdryMortar, oneFieldTraceResidual M sys T M_b g z zHat wHat e

/-- Definitional equation for `oneFieldResidual`. -/
theorem oneFieldResidual_def [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (z w : VolumeSpace M m) (zHat wHat : TraceProductSpace M m) :
    oneFieldResidual M sys T M_b f g z w zHat wHat =
      ∑ K : Cell, oneFieldLocalResidual M sys T f z zHat w K +
        ∑ e : IntMortar ⊕ BdryMortar, oneFieldTraceResidual M sys T M_b g z zHat wHat e := by rfl

/-- Literal one-field HDG residual (`4_Strategy_of_hp-adaptation.tex`, lines 46--72). -/
def oneFieldResidualLiteral [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (z w : VolumeSpace M m) (zHat wHat : TraceProductSpace M m) : ℝ :=
  ∑ K : Cell, oneFieldLocalResidual M sys T f z zHat w K +
    ∑ e : IntMortar ⊕ BdryMortar, oneFieldTraceResidualLiteral M sys T M_b g z zHat wHat e

/-- Definitional equation for `oneFieldResidualLiteral`. -/
theorem oneFieldResidualLiteral_def [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (z w : VolumeSpace M m) (zHat wHat : TraceProductSpace M m) :
    oneFieldResidualLiteral M sys T M_b f g z w zHat wHat =
      ∑ K : Cell, oneFieldLocalResidual M sys T f z zHat w K +
        ∑ e : IntMortar ⊕ BdryMortar, oneFieldTraceResidualLiteral M sys T M_b g z zHat wHat e := by
  rfl

/-- Two-field auxiliary cell residual `R^{\sigma}_{h,K}`. -/
def twoFieldAuxLocalResidual [Fintype IntMortar] [Fintype BdryMortar]
    (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU) (uHat : TraceProductSpace M mU)
    (s : VolumeSpace M mSigma) (K : Cell) : ℝ :=
  -∑ k : Fin d, cellL2Inner (M.cell K)
      (fun x ↦ sys₂.B k x *ᵥ evalPolyVec (u K) x) (evalPolyVec (pderivPolyVec k (s K))) +
    cellL2Inner (M.cell K)
      (fun x ↦ sys₂.Gss x *ᵥ evalPolyVec (σ K) x + sys₂.Gsu x *ᵥ evalPolyVec (u K) x)
      (evalPolyVec (s K)) +
    cellFacetSumMortars M K
      (fun fac e ↦ M.mortarL2Inner (Sum.inl e)
        (fun x ↦ normalFluxOp (fun k ↦ sys₂.B k x.1) ((M.cell K).normal fac) *ᵥ
          (uHat (Sum.inl e)).1 x) (fun x ↦ evalPolyVec (s K) x.1))
      (fun fac e ↦ M.mortarL2Inner (Sum.inr e)
        (fun x ↦ normalFluxOp (fun k ↦ sys₂.B k x.1) ((M.cell K).normal fac) *ᵥ
          (uHat (Sum.inr e)).1 x) (fun x ↦ evalPolyVec (s K) x.1)) -
    cellL2Inner (M.cell K) fSigma (evalPolyVec (s K))

/-- Definitional equation for `twoFieldAuxLocalResidual`. -/
theorem twoFieldAuxLocalResidual_def [Fintype IntMortar] [Fintype BdryMortar]
    (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU) (uHat : TraceProductSpace M mU)
    (s : VolumeSpace M mSigma) (K : Cell) :
    twoFieldAuxLocalResidual M sys₂ fSigma σ u uHat s K =
      -∑ k : Fin d, cellL2Inner (M.cell K)
          (fun x ↦ sys₂.B k x *ᵥ evalPolyVec (u K) x) (evalPolyVec (pderivPolyVec k (s K))) +
        cellL2Inner (M.cell K)
          (fun x ↦ sys₂.Gss x *ᵥ evalPolyVec (σ K) x + sys₂.Gsu x *ᵥ evalPolyVec (u K) x)
          (evalPolyVec (s K)) +
        cellFacetSumMortars M K
          (fun fac e ↦ M.mortarL2Inner (Sum.inl e)
            (fun x ↦ normalFluxOp (fun k ↦ sys₂.B k x.1) ((M.cell K).normal fac) *ᵥ
              (uHat (Sum.inl e)).1 x) (fun x ↦ evalPolyVec (s K) x.1))
          (fun fac e ↦ M.mortarL2Inner (Sum.inr e)
            (fun x ↦ normalFluxOp (fun k ↦ sys₂.B k x.1) ((M.cell K).normal fac) *ᵥ
              (uHat (Sum.inr e)).1 x) (fun x ↦ evalPolyVec (s K) x.1)) -
        cellL2Inner (M.cell K) fSigma (evalPolyVec (s K)) := by rfl

/-- `twoFieldAuxLocalResidual` equals `twoFieldCellLocal1` minus `(fSigma, s_K)_K`. -/
theorem twoFieldAuxLocalResidual_eq [Fintype IntMortar] [Fintype BdryMortar]
    (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU) (uHat : TraceProductSpace M mU)
    (s : VolumeSpace M mSigma) (K : Cell) :
    twoFieldAuxLocalResidual M sys₂ fSigma σ u uHat s K =
      twoFieldCellLocal1 M sys₂ K (σ K) (u K) uHat (s K) -
        cellL2Inner (M.cell K) fSigma (evalPolyVec (s K)) := by
  have hpd : ∀ (k : Fin d) (p : PolyVec d (M.cellDeg K) mSigma),
      partialDeriv k (evalPolyVec p) = evalPolyVec (pderivPolyVec k p) :=
    fun k p ↦ funext fun x ↦ partialDeriv_evalPolyVec k p x
  simp only [twoFieldAuxLocalResidual_def, twoFieldCellLocal1_def, twoFieldNormalB_def, hpd]

/-- Pointwise one-sided reduced HDG normal flux `Bᵀ σ_h + C u_h + τ(u_h - û_h)` on `(K, fac)`. -/
def twoFieldFacetFlux (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU)
    (K : Cell) (fac : Fin (M.cell K).numFacets) (uHatVal : Fin mU → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin mU → ℝ :=
  (normalFluxOp (fun k ↦ sys₂.B k x) ((M.cell K).normal fac))ᵀ *ᵥ evalPolyVec (σ K) x +
    normalFluxOp (fun k ↦ sys₂.C k x) ((M.cell K).normal fac) *ᵥ evalPolyVec (u K) x +
    T₂ K fac x *ᵥ (evalPolyVec (u K) x - uHatVal)

/-- Definitional equation for `twoFieldFacetFlux`. -/
theorem twoFieldFacetFlux_def (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU)
    (K : Cell) (fac : Fin (M.cell K).numFacets) (uHatVal : Fin mU → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    twoFieldFacetFlux M sys₂ T₂ σ u K fac uHatVal x =
      (normalFluxOp (fun k ↦ sys₂.B k x) ((M.cell K).normal fac))ᵀ *ᵥ evalPolyVec (σ K) x +
        normalFluxOp (fun k ↦ sys₂.C k x) ((M.cell K).normal fac) *ᵥ evalPolyVec (u K) x +
        T₂ K fac x *ᵥ (evalPolyVec (u K) x - uHatVal) := by rfl

/-- Two-field solution cell residual `R^u_{h,K}`. -/
def twoFieldSolLocalResidual [Fintype IntMortar] [Fintype BdryMortar]
    (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU) (uHat : TraceProductSpace M mU)
    (v : VolumeSpace M mU) (K : Cell) : ℝ :=
  -∑ k : Fin d, cellL2Inner (M.cell K)
      (fun x ↦ (sys₂.B k x)ᵀ *ᵥ evalPolyVec (σ K) x + sys₂.C k x *ᵥ evalPolyVec (u K) x)
      (evalPolyVec (pderivPolyVec k (v K))) +
    cellL2Inner (M.cell K)
      (fun x ↦ sys₂.Gus x *ᵥ evalPolyVec (σ K) x + sys₂.Guu x *ᵥ evalPolyVec (u K) x)
      (evalPolyVec (v K)) +
    cellFacetSumMortars M K
      (fun fac e ↦ M.mortarL2Inner (Sum.inl e)
        (fun x ↦ twoFieldFacetFlux M sys₂ T₂ σ u K fac ((uHat (Sum.inl e)).1 x) x.1)
        (fun x ↦ evalPolyVec (v K) x.1))
      (fun fac e ↦ M.mortarL2Inner (Sum.inr e)
        (fun x ↦ twoFieldFacetFlux M sys₂ T₂ σ u K fac ((uHat (Sum.inr e)).1 x) x.1)
        (fun x ↦ evalPolyVec (v K) x.1)) -
    cellL2Inner (M.cell K) fU (evalPolyVec (v K))

/-- Definitional equation for `twoFieldSolLocalResidual`. -/
theorem twoFieldSolLocalResidual_def [Fintype IntMortar] [Fintype BdryMortar]
    (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU) (uHat : TraceProductSpace M mU)
    (v : VolumeSpace M mU) (K : Cell) :
    twoFieldSolLocalResidual M sys₂ T₂ fU σ u uHat v K =
      -∑ k : Fin d, cellL2Inner (M.cell K)
          (fun x ↦ (sys₂.B k x)ᵀ *ᵥ evalPolyVec (σ K) x + sys₂.C k x *ᵥ evalPolyVec (u K) x)
          (evalPolyVec (pderivPolyVec k (v K))) +
        cellL2Inner (M.cell K)
          (fun x ↦ sys₂.Gus x *ᵥ evalPolyVec (σ K) x + sys₂.Guu x *ᵥ evalPolyVec (u K) x)
          (evalPolyVec (v K)) +
        cellFacetSumMortars M K
          (fun fac e ↦ M.mortarL2Inner (Sum.inl e)
            (fun x ↦ twoFieldFacetFlux M sys₂ T₂ σ u K fac ((uHat (Sum.inl e)).1 x) x.1)
            (fun x ↦ evalPolyVec (v K) x.1))
          (fun fac e ↦ M.mortarL2Inner (Sum.inr e)
            (fun x ↦ twoFieldFacetFlux M sys₂ T₂ σ u K fac ((uHat (Sum.inr e)).1 x) x.1)
            (fun x ↦ evalPolyVec (v K) x.1)) -
        cellL2Inner (M.cell K) fU (evalPolyVec (v K)) := by rfl

/-- `twoFieldSolLocalResidual` equals `twoFieldCellLocal2` minus `(fU, v_K)_K`. -/
theorem twoFieldSolLocalResidual_eq [Fintype IntMortar] [Fintype BdryMortar]
    (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU) (uHat : TraceProductSpace M mU)
    (v : VolumeSpace M mU) (K : Cell) :
    twoFieldSolLocalResidual M sys₂ T₂ fU σ u uHat v K =
      twoFieldCellLocal2 M sys₂ T₂ K (σ K) (u K) uHat (v K) -
        cellL2Inner (M.cell K) fU (evalPolyVec (v K)) := by
  have hpd : ∀ (k : Fin d) (p : PolyVec d (M.cellDeg K) mU),
      partialDeriv k (evalPolyVec p) = evalPolyVec (pderivPolyVec k p) :=
    fun k p ↦ funext fun x ↦ partialDeriv_evalPolyVec k p x
  simp only [twoFieldSolLocalResidual_def, twoFieldCellLocal2_def, twoFieldFacetFlux_def,
    twoFieldHDGFluxU_def, twoFieldNormalB_def, twoFieldNormalC_def, hpd]

/-- Repaired two-field mortar trace residual `R^{\hat{u}}_{h,e}` aligned with
`twoFieldPrimalBilin - twoFieldPrimalRhs`: uses `-` on interior flux jumps and
Neumann/Robin boundary terms, `⟨û_h, v̂_h⟩_e` on Dirichlet mortars, and boundary data
`g_D`, `g_{N,R}`. -/
def twoFieldTraceResidual (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU)
    (uHat vHat : TraceProductSpace M mU) (e : IntMortar ⊕ BdryMortar) : ℝ :=
  match e with
  | Sum.inl e => -M.mortarL2Inner (Sum.inl e) (fun x ↦
      twoFieldFacetFlux M sys₂ T₂ σ u (M.intLeftCell e) (M.intLeftFacet e)
        ((uHat (Sum.inl e)).1 x) x.1 +
      twoFieldFacetFlux M sys₂ T₂ σ u (M.intRightCell e) (M.intRightFacet e)
        ((uHat (Sum.inl e)).1 x) x.1) (vHat (Sum.inl e)).1
  | Sum.inr e =>
    if M.bdryKind e = .dirichlet then
      M.mortarL2Inner (Sum.inr e) (uHat (Sum.inr e)).1 (vHat (Sum.inr e)).1 -
        M.mortarL2Inner (Sum.inr e) (fun x ↦ gD x.1) (vHat (Sum.inr e)).1
    else
      let K := M.bdryCell e; let fac := M.bdryFacet e;
      -M.mortarL2Inner (Sum.inr e) (fun x ↦
        twoFieldFacetFlux M sys₂ T₂ σ u K fac ((uHat (Sum.inr e)).1 x) x.1 -
        (ρ e x.1 • (1 : Matrix (Fin mU) (Fin mU) ℝ) +
          normalFluxOp (fun k ↦ sys₂.C k x.1) ((M.cell K).normal fac)) *ᵥ
          (uHat (Sum.inr e)).1 x) (vHat (Sum.inr e)).1 +
      M.mortarL2Inner (Sum.inr e) (fun x ↦ gNR x.1) (vHat (Sum.inr e)).1

/-- Definitional equation for `twoFieldTraceResidual` on interior mortars. -/
theorem twoFieldTraceResidual_inl_def (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU)
    (uHat vHat : TraceProductSpace M mU) (e : IntMortar) :
    twoFieldTraceResidual M sys₂ T₂ ρ gD gNR σ u uHat vHat (Sum.inl e) =
      -M.mortarL2Inner (Sum.inl e) (fun x ↦
        twoFieldFacetFlux M sys₂ T₂ σ u (M.intLeftCell e) (M.intLeftFacet e)
          ((uHat (Sum.inl e)).1 x) x.1 +
        twoFieldFacetFlux M sys₂ T₂ σ u (M.intRightCell e) (M.intRightFacet e)
          ((uHat (Sum.inl e)).1 x) x.1) (vHat (Sum.inl e)).1 := by rfl

/-- Definitional equation for `twoFieldTraceResidual` on boundary mortars. -/
theorem twoFieldTraceResidual_inr_def (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU)
    (uHat vHat : TraceProductSpace M mU) (e : BdryMortar) :
    twoFieldTraceResidual M sys₂ T₂ ρ gD gNR σ u uHat vHat (Sum.inr e) =
      if M.bdryKind e = .dirichlet then
        M.mortarL2Inner (Sum.inr e) (uHat (Sum.inr e)).1 (vHat (Sum.inr e)).1 -
          M.mortarL2Inner (Sum.inr e) (fun x ↦ gD x.1) (vHat (Sum.inr e)).1
      else
        let K := M.bdryCell e; let fac := M.bdryFacet e;
        -M.mortarL2Inner (Sum.inr e) (fun x ↦
          twoFieldFacetFlux M sys₂ T₂ σ u K fac ((uHat (Sum.inr e)).1 x) x.1 -
          (ρ e x.1 • (1 : Matrix (Fin mU) (Fin mU) ℝ) +
            normalFluxOp (fun k ↦ sys₂.C k x.1) ((M.cell K).normal fac)) *ᵥ
            (uHat (Sum.inr e)).1 x) (vHat (Sum.inr e)).1 +
        M.mortarL2Inner (Sum.inr e) (fun x ↦ gNR x.1) (vHat (Sum.inr e)).1 := by rfl

/-- Literal printed two-field mortar trace residual (`4_Strategy_of_hp-adaptation.tex`,
lines 106--111): uses `+` on interior/Neumann-Robin skeleton terms, `+⟨C_n û_h, v̂_h⟩_e` on
Dirichlet mortars, and omits `g_D`, `g_{N,R}`. -/
def twoFieldTraceResidualLiteral (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU)
    (uHat vHat : TraceProductSpace M mU) (e : IntMortar ⊕ BdryMortar) : ℝ :=
  match e with
  | Sum.inl e => M.mortarL2Inner (Sum.inl e) (fun x ↦
      twoFieldFacetFlux M sys₂ T₂ σ u (M.intLeftCell e) (M.intLeftFacet e)
        ((uHat (Sum.inl e)).1 x) x.1 +
      twoFieldFacetFlux M sys₂ T₂ σ u (M.intRightCell e) (M.intRightFacet e)
        ((uHat (Sum.inl e)).1 x) x.1) (vHat (Sum.inl e)).1
  | Sum.inr e =>
    if M.bdryKind e = .dirichlet then
      M.mortarL2Inner (Sum.inr e)
        (fun x ↦ normalFluxOp (fun k ↦ sys₂.C k x.1)
          ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) *ᵥ (uHat (Sum.inr e)).1 x)
        (vHat (Sum.inr e)).1
    else
      let K := M.bdryCell e; let fac := M.bdryFacet e;
      M.mortarL2Inner (Sum.inr e) (fun x ↦
        twoFieldFacetFlux M sys₂ T₂ σ u K fac ((uHat (Sum.inr e)).1 x) x.1 -
        (ρ e x.1 • (1 : Matrix (Fin mU) (Fin mU) ℝ) +
          normalFluxOp (fun k ↦ sys₂.C k x.1) ((M.cell K).normal fac)) *ᵥ
          (uHat (Sum.inr e)).1 x) (vHat (Sum.inr e)).1

/-- Definitional equation for `twoFieldTraceResidualLiteral` on interior mortars. -/
theorem twoFieldTraceResidualLiteral_inl_def (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU)
    (uHat vHat : TraceProductSpace M mU) (e : IntMortar) :
    twoFieldTraceResidualLiteral M sys₂ T₂ ρ σ u uHat vHat (Sum.inl e) =
      M.mortarL2Inner (Sum.inl e) (fun x ↦
        twoFieldFacetFlux M sys₂ T₂ σ u (M.intLeftCell e) (M.intLeftFacet e)
          ((uHat (Sum.inl e)).1 x) x.1 +
        twoFieldFacetFlux M sys₂ T₂ σ u (M.intRightCell e) (M.intRightFacet e)
          ((uHat (Sum.inl e)).1 x) x.1) (vHat (Sum.inl e)).1 := by rfl

/-- Definitional equation for `twoFieldTraceResidualLiteral` on boundary mortars. -/
theorem twoFieldTraceResidualLiteral_inr_def (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU)
    (uHat vHat : TraceProductSpace M mU) (e : BdryMortar) :
    twoFieldTraceResidualLiteral M sys₂ T₂ ρ σ u uHat vHat (Sum.inr e) =
      if M.bdryKind e = .dirichlet then
        M.mortarL2Inner (Sum.inr e)
          (fun x ↦ normalFluxOp (fun k ↦ sys₂.C k x.1)
            ((M.cell (M.bdryCell e)).normal (M.bdryFacet e)) *ᵥ (uHat (Sum.inr e)).1 x)
          (vHat (Sum.inr e)).1
      else
        let K := M.bdryCell e; let fac := M.bdryFacet e;
        M.mortarL2Inner (Sum.inr e) (fun x ↦
          twoFieldFacetFlux M sys₂ T₂ σ u K fac ((uHat (Sum.inr e)).1 x) x.1 -
          (ρ e x.1 • (1 : Matrix (Fin mU) (Fin mU) ℝ) +
            normalFluxOp (fun k ↦ sys₂.C k x.1) ((M.cell K).normal fac)) *ᵥ
            (uHat (Sum.inr e)).1 x) (vHat (Sum.inr e)).1 := by rfl

/-- Full repaired two-field HDG residual `R^{\mathrm{two}}_h`. -/
def twoFieldResidual [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU) (uHat : TraceProductSpace M mU)
    (s : VolumeSpace M mSigma) (v : VolumeSpace M mU) (vHat : TraceProductSpace M mU) : ℝ :=
  ∑ K : Cell, twoFieldAuxLocalResidual M sys₂ fSigma σ u uHat s K +
    ∑ K : Cell, twoFieldSolLocalResidual M sys₂ T₂ fU σ u uHat v K +
    ∑ e : IntMortar ⊕ BdryMortar, twoFieldTraceResidual M sys₂ T₂ ρ gD gNR σ u uHat vHat e

/-- Definitional equation for `twoFieldResidual`. -/
theorem twoFieldResidual_def [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU) (uHat : TraceProductSpace M mU)
    (s : VolumeSpace M mSigma) (v : VolumeSpace M mU) (vHat : TraceProductSpace M mU) :
    twoFieldResidual M sys₂ T₂ ρ fSigma fU gD gNR σ u uHat s v vHat =
      ∑ K : Cell, twoFieldAuxLocalResidual M sys₂ fSigma σ u uHat s K +
        ∑ K : Cell, twoFieldSolLocalResidual M sys₂ T₂ fU σ u uHat v K +
        ∑ e : IntMortar ⊕ BdryMortar,
          twoFieldTraceResidual M sys₂ T₂ ρ gD gNR σ u uHat vHat e := by rfl

/-- Literal printed two-field HDG residual (`4_Strategy_of_hp-adaptation.tex`, lines 77--112). -/
def twoFieldResidualLiteral [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU) (uHat : TraceProductSpace M mU)
    (s : VolumeSpace M mSigma) (v : VolumeSpace M mU) (vHat : TraceProductSpace M mU) : ℝ :=
  ∑ K : Cell, twoFieldAuxLocalResidual M sys₂ fSigma σ u uHat s K +
    ∑ K : Cell, twoFieldSolLocalResidual M sys₂ T₂ fU σ u uHat v K +
    ∑ e : IntMortar ⊕ BdryMortar, twoFieldTraceResidualLiteral M sys₂ T₂ ρ σ u uHat vHat e

/-- Definitional equation for `twoFieldResidualLiteral`. -/
theorem twoFieldResidualLiteral_def [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (σ : VolumeSpace M mSigma) (u : VolumeSpace M mU) (uHat : TraceProductSpace M mU)
    (s : VolumeSpace M mSigma) (v : VolumeSpace M mU) (vHat : TraceProductSpace M mU) :
    twoFieldResidualLiteral M sys₂ T₂ ρ fSigma fU σ u uHat s v vHat =
      ∑ K : Cell, twoFieldAuxLocalResidual M sys₂ fSigma σ u uHat s K +
        ∑ K : Cell, twoFieldSolLocalResidual M sys₂ T₂ fU σ u uHat v K +
        ∑ e : IntMortar ⊕ BdryMortar,
          twoFieldTraceResidualLiteral M sys₂ T₂ ρ σ u uHat vHat e := by rfl

end DiscreteResiduals

section UnifiedAndAdjoint

variable {Cell V V₁ V₂ : Type*}

/-- Unified global residual `R_h[Z_h; W_h]` covering one-field and two-field systems. -/
def unifiedResidual (resOne : V₁ → V₁ → ℝ) (resTwo : V₂ → V₂ → ℝ) :
    (V₁ × V₁) ⊕ (V₂ × V₂) → ℝ
  | Sum.inl (z, w) => resOne z w
  | Sum.inr (z, w) => resTwo z w

@[simp] theorem unifiedResidual_inl (resOne : V₁ → V₁ → ℝ) (resTwo : V₂ → V₂ → ℝ) (z w : V₁) :
    unifiedResidual resOne resTwo (Sum.inl (z, w)) = resOne z w := by rfl

@[simp] theorem unifiedResidual_inr (resOne : V₁ → V₁ → ℝ) (resTwo : V₂ → V₂ → ℝ) (z w : V₂) :
    unifiedResidual resOne resTwo (Sum.inr (z, w)) = resTwo z w := by rfl

/-- Unified localized cell residual `R_{h,K}[Z_h; W_h]`. -/
def unifiedLocalResidual (resOneLocal : Cell → V₁ → V₁ → ℝ)
    (resTwoAuxLocal resTwoSolLocal : Cell → V₂ → V₂ → ℝ) (K : Cell) :
    (V₁ × V₁) ⊕ (V₂ × V₂) → ℝ
  | Sum.inl (z, w) => resOneLocal K z w
  | Sum.inr (z, w) => resTwoAuxLocal K z w + resTwoSolLocal K z w

@[simp] theorem unifiedLocalResidual_inl (resOneLocal : Cell → V₁ → V₁ → ℝ)
    (resTwoAuxLocal resTwoSolLocal : Cell → V₂ → V₂ → ℝ) (K : Cell) (z w : V₁) :
    unifiedLocalResidual resOneLocal resTwoAuxLocal resTwoSolLocal K (Sum.inl (z, w)) =
      resOneLocal K z w := by rfl

@[simp] theorem unifiedLocalResidual_inr (resOneLocal : Cell → V₁ → V₁ → ℝ)
    (resTwoAuxLocal resTwoSolLocal : Cell → V₂ → V₂ → ℝ) (K : Cell) (z w : V₂) :
    unifiedLocalResidual resOneLocal resTwoAuxLocal resTwoSolLocal K (Sum.inr (z, w)) =
      resTwoAuxLocal K z w + resTwoSolLocal K z w := by rfl

/-- Adjoint-based local error indicator `E^{\mathrm{adjoint}}_{H,K} := |R_{h,K}[Z_H^h; \psi_h]|`. -/
def adjointLocalErrorIndicator (resLocal : Cell → V → V → ℝ) (z_Hh ψ_h : V) (K : Cell) : ℝ :=
  |resLocal K z_Hh ψ_h|

/-- Definitional equation for `adjointLocalErrorIndicator`. -/
theorem adjointLocalErrorIndicator_def (resLocal : Cell → V → V → ℝ) (z_Hh ψ_h : V) (K : Cell) :
    adjointLocalErrorIndicator resLocal z_Hh ψ_h K = |resLocal K z_Hh ψ_h| := by rfl

/-- `adjointLocalErrorIndicator` is always nonnegative. -/
theorem adjointLocalErrorIndicator_nonneg (resLocal : Cell → V → V → ℝ) (z_Hh ψ_h : V)
    (K : Cell) : 0 ≤ adjointLocalErrorIndicator resLocal z_Hh ψ_h K := abs_nonneg _

end UnifiedAndAdjoint

/-! ### 4. Exact Linear Dual-Weighted Residual (DWR) Identity -/

section ExactDWR

section AbstractDWR

variable {V V_H : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V_H] [Module ℝ V_H]

/-- Abstract residual `R_h(z, w) := B z w - rhs w`. -/
def bilinResidual (B : LinearMap.BilinForm ℝ V) (rhs : Module.Dual ℝ V) (z w : V) : ℝ :=
  B z w - rhs w

/-- Definitional equation for `bilinResidual`. -/
theorem bilinResidual_def (B : LinearMap.BilinForm ℝ V) (rhs : Module.Dual ℝ V) (z w : V) :
    bilinResidual B rhs z w = B z w - rhs w := by rfl

/-- Any primal solution `z_h` satisfying `∀ w, B z_h w = rhs w` has vanishing residual. -/
theorem res_eq_zero_of_sol (B : LinearMap.BilinForm ℝ V) (rhs : Module.Dual ℝ V) {z_h : V}
    (hPrimal : ∀ w : V, B z_h w = rhs w) (w : V) : bilinResidual B rhs z_h w = 0 := by
  rw [bilinResidual_def, hPrimal w, sub_self]

/-- **Exact Linear DWR Identity**: for linear primal `B z_h w = rhs w`, linear `J : V →ₗ[ℝ] ℝ`,
and adjoint `ψ_h` satisfying `∀ δz, B δz ψ_h = -J δz`,
`J z_Hh - J z_h = -bilinResidual B rhs z_Hh ψ_h`. -/
theorem dwr_exact_identity (B : LinearMap.BilinForm ℝ V) (rhs : Module.Dual ℝ V) (J : V →ₗ[ℝ] ℝ)
    {z_h z_Hh ψ_h : V} (hPrimal : ∀ w : V, B z_h w = rhs w)
    (hAdjoint : ∀ δz : V, B δz ψ_h = -J δz) :
    J z_Hh - J z_h = -bilinResidual B rhs z_Hh ψ_h := by
  rw [← map_sub J z_Hh z_h, ← neg_eq_iff_eq_neg.mpr (hAdjoint (z_Hh - z_h)),
    LinearMap.BilinForm.sub_left, hPrimal ψ_h, bilinResidual_def]

/-- Exact linear DWR identity composed with a linear coarse-to-fine injection `I_Hh`. -/
theorem dwr_exact_identity_inject (B : LinearMap.BilinForm ℝ V) (rhs : Module.Dual ℝ V)
    (J : V →ₗ[ℝ] ℝ) (I_Hh : V_H →ₗ[ℝ] V) (J_H : V_H →ₗ[ℝ] ℝ) (hJ : ∀ x : V_H, J_H x = J (I_Hh x))
    {z_h ψ_h : V} (z_H : V_H) (hPrimal : ∀ w : V, B z_h w = rhs w)
    (hAdjoint : ∀ δz : V, B δz ψ_h = -J δz) :
    J_H z_H - J z_h = -bilinResidual B rhs (I_Hh z_H) ψ_h := by
  rw [hJ z_H]; exact dwr_exact_identity B rhs J hPrimal hAdjoint

/-- Sign-convention variant of `dwr_exact_identity` when `∀ δz, B δz ψ_h = J δz`. -/
theorem dwr_exact_identity_pos_adj (B : LinearMap.BilinForm ℝ V) (rhs : Module.Dual ℝ V)
    (J : V →ₗ[ℝ] ℝ) {z_h z_Hh ψ_h : V} (hPrimal : ∀ w : V, B z_h w = rhs w)
    (hAdjoint : ∀ δz : V, B δz ψ_h = J δz) :
    J z_Hh - J z_h = bilinResidual B rhs z_Hh ψ_h := by
  rw [← map_sub J z_Hh z_h, ← hAdjoint (z_Hh - z_h), LinearMap.BilinForm.sub_left,
    hPrimal ψ_h, bilinResidual_def]

/-- Output error bound by the sum of `adjointLocalErrorIndicator` plus the trace remainder. -/
theorem abs_dwr_error_le_sum_adjointLocalErrorIndicator {Cell : Type*} [Fintype Cell]
    (B : LinearMap.BilinForm ℝ V) (rhs : Module.Dual ℝ V) (J : V →ₗ[ℝ] ℝ)
    (resLocal : Cell → V → V → ℝ) (traceRem : ℝ) {z_h z_Hh ψ_h : V}
    (hPrimal : ∀ w : V, B z_h w = rhs w) (hAdjoint : ∀ δz : V, B δz ψ_h = -J δz)
    (hdecomp : bilinResidual B rhs z_Hh ψ_h = ∑ K : Cell, resLocal K z_Hh ψ_h + traceRem) :
    |J z_Hh - J z_h| ≤
      ∑ K : Cell, adjointLocalErrorIndicator resLocal z_Hh ψ_h K + |traceRem| := by
  rw [dwr_exact_identity B rhs J hPrimal hAdjoint, abs_neg, hdecomp]
  exact (abs_add_le _ _).trans (add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _)

end AbstractDWR

section ConcreteHDGDWR

private lemma sum_ite_dirichlet {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (a b c d : α → ℝ) :
    (∑ e : α, if p e then a e - b e else -c e + d e) =
      (-(∑ e : α, if p e then 0 else c e) + (∑ e : α, if p e then a e else 0)) -
      (-(∑ e : α, if p e then 0 else d e) + (∑ e : α, if p e then b e else 0)) := by
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases h : p e <;> simp [h]

variable {d m mSigma mU : ℕ} {Cell IntMortar BdryMortar : Type*}

/-- **Exact bilinear residual bridge** linking `oneFieldResidual` to `bilinResidual` on
`oneFieldPrimalBilin` and `oneFieldPrimalRhs`. -/
theorem oneFieldResidual_eq_bilinResidual [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_b : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (hM_cont : ∀ e, ContinuousOn (M_b e) (M.cell (M.bdryCell e)).closedSet)
    (hf_int : ∀ K : Cell, IntegrableOn f (M.cell K).openSet)
    (hg_int : ∀ e : BdryMortar, IntegrableOn
      (fun x ↦ ((1 / 2 : ℝ) •
        (normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal (Sum.inr e)) - M_b e x)) *ᵥ g x)
      (M.bdryGeom e) μHE[d - 1])
    (z w : oneFieldPrimalSpace M m) :
    oneFieldResidual M sys (oneFieldAbsStab M sys) M_b f g z.1 w.1 z.2 w.2 =
      bilinResidual (oneFieldPrimalBilin M sys M_b hC1 hM_cont)
        (oneFieldPrimalRhs M sys M_b (fun _ ↦ f) hf_int g hg_int) z w := by
  rw [oneFieldResidual_def, bilinResidual_def, oneFieldPrimalBilin_apply, oneFieldPrimalRhs_apply]
  simp only [oneFieldLocalResidual_eq_localLHS_sub, Finset.sum_sub_distrib, Fintype.sum_sum_type,
    oneFieldTraceResidual_inl_def, oneFieldTraceResidual_inr_def, oneFieldIntFluxJump_def,
    oneFieldBdryFlux_def, oneFieldFacetFlux_def, oneFieldGodunovFlux_def, meshL2Inner_def,
    Finset.sum_neg_distrib, Finset.sum_add_distrib]
  have hnorm : ∀ e : BdryMortar,
      (M.cell (M.bdryCell e)).normal (M.bdryFacet e) = M.mortarNormal (Sum.inr e) := fun _ ↦ rfl
  simp only [hnorm]
  ring

/-- Exact primal one-field HDG solutions have zero `oneFieldResidual` for every test `w`. -/
theorem oneFieldResidual_eq_zero_of_sol [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_b : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (hM_cont : ∀ e, ContinuousOn (M_b e) (M.cell (M.bdryCell e)).closedSet)
    (hf_int : ∀ K : Cell, IntegrableOn f (M.cell K).openSet)
    (hg_int : ∀ e : BdryMortar, IntegrableOn
      (fun x ↦ ((1 / 2 : ℝ) •
        (normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal (Sum.inr e)) - M_b e x)) *ᵥ g x)
      (M.bdryGeom e) μHE[d - 1])
    {z_h : oneFieldPrimalSpace M m}
    (hPrimal : ∀ w, oneFieldPrimalBilin M sys M_b hC1 hM_cont z_h w =
      oneFieldPrimalRhs M sys M_b (fun _ ↦ f) hf_int g hg_int w)
    (w : oneFieldPrimalSpace M m) :
    oneFieldResidual M sys (oneFieldAbsStab M sys) M_b f g z_h.1 w.1 z_h.2 w.2 = 0 := by
  rw [oneFieldResidual_eq_bilinResidual]; exact res_eq_zero_of_sol _ _ hPrimal w

/-- **Concrete One-Field DWR Identity** (`eq:output_error`) instantiated against
`oneFieldPrimalBilin` and `oneFieldAdjointBilin`. -/
theorem oneField_dwr_exact_identity [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_b : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (hM_cont : ∀ e, ContinuousOn (M_b e) (M.cell (M.bdryCell e)).closedSet)
    (hf_int : ∀ K : Cell, IntegrableOn f (M.cell K).openSet)
    (hg_int : ∀ e : BdryMortar, IntegrableOn
      (fun x ↦ ((1 / 2 : ℝ) •
        (normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal (Sum.inr e)) - M_b e x)) *ᵥ g x)
      (M.bdryGeom e) μHE[d - 1])
    (J : Module.Dual ℝ (oneFieldPrimalSpace M m)) {z_h z_Hh ψ_h : oneFieldPrimalSpace M m}
    (hPrimal : ∀ w, oneFieldPrimalBilin M sys M_b hC1 hM_cont z_h w =
      oneFieldPrimalRhs M sys M_b (fun _ ↦ f) hf_int g hg_int w)
    (hAdjoint : ∀ δz, oneFieldAdjointBilin M sys M_b hC1 hM_cont ψ_h δz = -J δz) :
    J z_Hh - J z_h =
      -oneFieldResidual M sys (oneFieldAbsStab M sys) M_b f g z_Hh.1 ψ_h.1 z_Hh.2 ψ_h.2 := by
  rw [oneFieldResidual_eq_bilinResidual M sys M_b f g hC1 hM_cont hf_int hg_int z_Hh ψ_h]
  exact dwr_exact_identity (oneFieldPrimalBilin M sys M_b hC1 hM_cont)
    (oneFieldPrimalRhs M sys M_b (fun _ ↦ f) hf_int g hg_int) J hPrimal
    fun δz ↦ by rw [← oneFieldAdjointBilin_eq_primal]; exact hAdjoint δz

/-- Concrete one-field adjoint local error bound (`eq:local_error_est_adjoint`). -/
theorem oneField_abs_dwr_error_le_sum_adjointLocalErrorIndicator
    [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys : OneFieldFriedrichs d (Fin m))
    (M_b : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ)
    (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (hM_cont : ∀ e, ContinuousOn (M_b e) (M.cell (M.bdryCell e)).closedSet)
    (hf_int : ∀ K : Cell, IntegrableOn f (M.cell K).openSet)
    (hg_int : ∀ e : BdryMortar, IntegrableOn
      (fun x ↦ ((1 / 2 : ℝ) •
        (normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal (Sum.inr e)) - M_b e x)) *ᵥ g x)
      (M.bdryGeom e) μHE[d - 1])
    (J : Module.Dual ℝ (oneFieldPrimalSpace M m)) {z_h z_Hh ψ_h : oneFieldPrimalSpace M m}
    (hPrimal : ∀ w, oneFieldPrimalBilin M sys M_b hC1 hM_cont z_h w =
      oneFieldPrimalRhs M sys M_b (fun _ ↦ f) hf_int g hg_int w)
    (hAdjoint : ∀ δz, oneFieldAdjointBilin M sys M_b hC1 hM_cont ψ_h δz = -J δz) :
    |J z_Hh - J z_h| ≤
      ∑ K : Cell, adjointLocalErrorIndicator
        (fun K a b ↦ oneFieldLocalResidual M sys (oneFieldAbsStab M sys) f a.1 a.2 b.1 K)
        z_Hh ψ_h K +
      |∑ e : IntMortar ⊕ BdryMortar,
        oneFieldTraceResidual M sys (oneFieldAbsStab M sys) M_b g z_Hh.1 z_Hh.2 ψ_h.2 e| :=
  abs_dwr_error_le_sum_adjointLocalErrorIndicator
    (oneFieldPrimalBilin M sys M_b hC1 hM_cont)
    (oneFieldPrimalRhs M sys M_b (fun _ ↦ f) hf_int g hg_int) J
    (fun K a b ↦ oneFieldLocalResidual M sys (oneFieldAbsStab M sys) f a.1 a.2 b.1 K)
    (∑ e : IntMortar ⊕ BdryMortar,
      oneFieldTraceResidual M sys (oneFieldAbsStab M sys) M_b g z_Hh.1 z_Hh.2 ψ_h.2 e)
    hPrimal (fun δz ↦ by rw [← oneFieldAdjointBilin_eq_primal]; exact hAdjoint δz)
    (by
      rw [← oneFieldResidual_eq_bilinResidual M sys M_b f g hC1 hM_cont hf_int hg_int z_Hh ψ_h,
        oneFieldResidual_def])

/-- **Exact bridge (`twoFieldResidual` vs `twoFieldPrimalBilinFun - twoFieldPrimalRhsFun`)**. -/
theorem twoFieldResidual_eq_primalBilinFun_sub [Fintype Cell] [Fintype IntMortar]
    [Fintype BdryMortar] (M : MortarMesh d Cell IntMortar BdryMortar)
    (sys₂ : TwoFieldFriedrichs d mSigma mU)
    (T₂ : (K : Cell) → Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ)
    (fSigma : EuclideanSpace ℝ (Fin d) → Fin mSigma → ℝ)
    (fU gD gNR : EuclideanSpace ℝ (Fin d) → Fin mU → ℝ)
    (z w : twoFieldPrimalSpace M mSigma mU) :
    twoFieldResidual M sys₂ T₂ ρ fSigma fU gD gNR z.1 z.2.1 z.2.2 w.1 w.2.1 w.2.2 =
      twoFieldPrimalBilinFun M sys₂ T₂ ρ z w - twoFieldPrimalRhsFun M fSigma fU gD gNR w := by
  rw [twoFieldResidual_def, twoFieldPrimalBilinFun_def, twoFieldPrimalRhsFun_def]
  simp_rw [twoFieldAuxLocalResidual_eq, twoFieldSolLocalResidual_eq, Finset.sum_sub_distrib]
  rw [Fintype.sum_sum_type]
  have htr_inl : (∑ e : IntMortar, twoFieldTraceResidual M sys₂ T₂ ρ gD gNR z.1 z.2.1 z.2.2
      (w.2.2) (Sum.inl e)) =
      -∑ e : IntMortar, twoFieldIntJumpTerm M sys₂ T₂ z.1 z.2.1 z.2.2 e (w.2.2 (Sum.inl e)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [twoFieldTraceResidual_inl_def, twoFieldIntJumpTerm_def, twoFieldFacetFlux_def,
      twoFieldHDGFluxU_def, twoFieldNormalB_def, twoFieldNormalC_def]
  have hnr : ∀ e : BdryMortar,
      M.mortarL2Inner (Sum.inr e) (fun x ↦
        twoFieldFacetFlux M sys₂ T₂ z.1 z.2.1 (M.bdryCell e) (M.bdryFacet e)
          ((z.2.2 (Sum.inr e)).1 x) x.1 -
        (ρ e x.1 • (1 : Matrix (Fin mU) (Fin mU) ℝ) +
          normalFluxOp (fun k ↦ sys₂.C k x.1) ((M.cell (M.bdryCell e)).normal (M.bdryFacet e))) *ᵥ
          (z.2.2 (Sum.inr e)).1 x) (w.2.2 (Sum.inr e)).1 =
      twoFieldNRBdryTerm M sys₂ T₂ ρ z.1 z.2.1 z.2.2 e (w.2.2 (Sum.inr e)) := fun e ↦ by
    simp only [twoFieldNRBdryTerm_def, twoFieldFacetFlux_def, twoFieldHDGFluxU_def,
      twoFieldNormalB_def, twoFieldNormalC_def]
  have htr_inr : (∑ e : BdryMortar, twoFieldTraceResidual M sys₂ T₂ ρ gD gNR z.1 z.2.1 z.2.2
      (w.2.2) (Sum.inr e)) =
      (-(∑ e : BdryMortar, if M.bdryKind e = .dirichlet then 0 else
        twoFieldNRBdryTerm M sys₂ T₂ ρ z.1 z.2.1 z.2.2 e (w.2.2 (Sum.inr e))) +
       (∑ e : BdryMortar, if M.bdryKind e = .dirichlet then
         M.mortarL2Inner (Sum.inr e) (z.2.2 (Sum.inr e)).1 (w.2.2 (Sum.inr e)).1 else 0)) -
      (-(∑ e : BdryMortar, if M.bdryKind e = .dirichlet then 0 else
        M.mortarL2Inner (Sum.inr e) (fun x ↦ gNR x.1) (w.2.2 (Sum.inr e)).1) +
       (∑ e : BdryMortar, if M.bdryKind e = .dirichlet then
         M.mortarL2Inner (Sum.inr e) (fun x ↦ gD x.1) (w.2.2 (Sum.inr e)).1 else 0)) := by
    simp_rw [twoFieldTraceResidual_inr_def, hnr]
    exact sum_ite_dirichlet (fun e ↦ M.bdryKind e = .dirichlet) _ _ _ _
  rw [htr_inl, htr_inr]; ring

/-- **Exact bilinear residual bridge** linking `twoFieldResidual` to `bilinResidual` on
`twoFieldPrimalBilin` and `twoFieldPrimalRhs`. -/
theorem twoFieldResidual_eq_bilinResidual [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys₂ : TwoFieldFriedrichs d mSigma mU)
    (T₂ : (K : Cell) → Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ)
    (fSigma : EuclideanSpace ℝ (Fin d) → Fin mSigma → ℝ)
    (fU gD gNR : EuclideanSpace ℝ (Fin d) → Fin mU → ℝ)
    (hB : IsCellwiseC1On M sys₂.Ω sys₂.B) (hC : IsCellwiseC1On M sys₂.Ω sys₂.C)
    (hT : ∀ K f, ContinuousOn (T₂ K f) (M.cell K).closedSet)
    (hρ : ∀ e, M.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (M.cell (M.bdryCell e)).closedSet)
    (hfσ : ∀ K : Cell, IntegrableOn fSigma (M.cell K).openSet)
    (hfU : ∀ K : Cell, IntegrableOn fU (M.cell K).openSet)
    (hgD : ∀ e : BdryMortar, M.bdryKind e = .dirichlet → IntegrableOn gD (M.bdryGeom e) μHE[d - 1])
    (hgNR : ∀ e : BdryMortar, M.bdryKind e ≠ .dirichlet →
      IntegrableOn gNR (M.bdryGeom e) μHE[d - 1])
    (z w : twoFieldPrimalSpace M mSigma mU) :
    twoFieldResidual M sys₂ T₂ ρ fSigma fU gD gNR z.1 z.2.1 z.2.2 w.1 w.2.1 w.2.2 =
      bilinResidual (twoFieldPrimalBilin M sys₂ T₂ ρ hB hC hT hρ)
        (twoFieldPrimalRhs M fSigma fU gD gNR hfσ hfU hgD hgNR) z w := by
  rw [bilinResidual_def, twoFieldPrimalBilin_apply, twoFieldPrimalRhs_apply]
  exact twoFieldResidual_eq_primalBilinFun_sub M sys₂ T₂ ρ fSigma fU gD gNR z w

/-- Exact primal two-field HDG solutions have zero `twoFieldResidual` for every test `w`. -/
theorem twoFieldResidual_eq_zero_of_sol [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys₂ : TwoFieldFriedrichs d mSigma mU)
    (T₂ : (K : Cell) → Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ)
    (fSigma : EuclideanSpace ℝ (Fin d) → Fin mSigma → ℝ)
    (fU gD gNR : EuclideanSpace ℝ (Fin d) → Fin mU → ℝ)
    (hB : IsCellwiseC1On M sys₂.Ω sys₂.B) (hC : IsCellwiseC1On M sys₂.Ω sys₂.C)
    (hT : ∀ K f, ContinuousOn (T₂ K f) (M.cell K).closedSet)
    (hρ : ∀ e, M.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (M.cell (M.bdryCell e)).closedSet)
    (hfσ : ∀ K : Cell, IntegrableOn fSigma (M.cell K).openSet)
    (hfU : ∀ K : Cell, IntegrableOn fU (M.cell K).openSet)
    (hgD : ∀ e : BdryMortar, M.bdryKind e = .dirichlet → IntegrableOn gD (M.bdryGeom e) μHE[d - 1])
    (hgNR : ∀ e : BdryMortar, M.bdryKind e ≠ .dirichlet →
      IntegrableOn gNR (M.bdryGeom e) μHE[d - 1])
    {z_h : twoFieldPrimalSpace M mSigma mU}
    (hPrimal : ∀ w, twoFieldPrimalBilin M sys₂ T₂ ρ hB hC hT hρ z_h w =
      twoFieldPrimalRhs M fSigma fU gD gNR hfσ hfU hgD hgNR w)
    (w : twoFieldPrimalSpace M mSigma mU) :
    twoFieldResidual M sys₂ T₂ ρ fSigma fU gD gNR z_h.1 z_h.2.1 z_h.2.2 w.1 w.2.1 w.2.2 = 0 := by
  rw [twoFieldResidual_eq_bilinResidual]; exact res_eq_zero_of_sol _ _ hPrimal w

/-- **Concrete Two-Field DWR Identity** (`eq:output_error`) instantiated against
`twoFieldPrimalBilin` and `twoFieldAdjointBilin`. -/
theorem twoField_dwr_exact_identity [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys₂ : TwoFieldFriedrichs d mSigma mU)
    (T₂ : (K : Cell) → Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ)
    (fSigma : EuclideanSpace ℝ (Fin d) → Fin mSigma → ℝ)
    (fU gD gNR : EuclideanSpace ℝ (Fin d) → Fin mU → ℝ)
    (hB : IsCellwiseC1On M sys₂.Ω sys₂.B) (hC : IsCellwiseC1On M sys₂.Ω sys₂.C)
    (hT : ∀ K f, ContinuousOn (T₂ K f) (M.cell K).closedSet)
    (hρ : ∀ e, M.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (M.cell (M.bdryCell e)).closedSet)
    (hfσ : ∀ K : Cell, IntegrableOn fSigma (M.cell K).openSet)
    (hfU : ∀ K : Cell, IntegrableOn fU (M.cell K).openSet)
    (hgD : ∀ e : BdryMortar, M.bdryKind e = .dirichlet → IntegrableOn gD (M.bdryGeom e) μHE[d - 1])
    (hgNR : ∀ e : BdryMortar, M.bdryKind e ≠ .dirichlet →
      IntegrableOn gNR (M.bdryGeom e) μHE[d - 1])
    (J : Module.Dual ℝ (twoFieldPrimalSpace M mSigma mU))
    {z_h z_Hh ψ_h : twoFieldPrimalSpace M mSigma mU}
    (hPrimal : ∀ w, twoFieldPrimalBilin M sys₂ T₂ ρ hB hC hT hρ z_h w =
      twoFieldPrimalRhs M fSigma fU gD gNR hfσ hfU hgD hgNR w)
    (hAdjoint : ∀ δz, twoFieldAdjointBilin M sys₂ T₂ ρ hB hC hT hρ ψ_h δz = -J δz) :
    J z_Hh - J z_h = -twoFieldResidual M sys₂ T₂ ρ fSigma fU gD gNR
      z_Hh.1 z_Hh.2.1 z_Hh.2.2 ψ_h.1 ψ_h.2.1 ψ_h.2.2 := by
  rw [twoFieldResidual_eq_bilinResidual M sys₂ T₂ ρ fSigma fU gD gNR hB hC hT hρ hfσ hfU hgD hgNR
    z_Hh ψ_h]
  exact dwr_exact_identity (twoFieldPrimalBilin M sys₂ T₂ ρ hB hC hT hρ)
    (twoFieldPrimalRhs M fSigma fU gD gNR hfσ hfU hgD hgNR) J hPrimal
    fun δz ↦ by rw [← twoFieldAdjointBilin_eq_primal]; exact hAdjoint δz

/-- Concrete two-field adjoint local error bound (`eq:local_error_est_adjoint`). -/
theorem twoField_abs_dwr_error_le_sum_adjointLocalErrorIndicator
    [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (sys₂ : TwoFieldFriedrichs d mSigma mU)
    (T₂ : (K : Cell) → Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin mU) (Fin mU) ℝ)
    (ρ : BdryMortar → EuclideanSpace ℝ (Fin d) → ℝ)
    (fSigma : EuclideanSpace ℝ (Fin d) → Fin mSigma → ℝ)
    (fU gD gNR : EuclideanSpace ℝ (Fin d) → Fin mU → ℝ)
    (hB : IsCellwiseC1On M sys₂.Ω sys₂.B) (hC : IsCellwiseC1On M sys₂.Ω sys₂.C)
    (hT : ∀ K f, ContinuousOn (T₂ K f) (M.cell K).closedSet)
    (hρ : ∀ e, M.bdryKind e ≠ .dirichlet → ContinuousOn (ρ e) (M.cell (M.bdryCell e)).closedSet)
    (hfσ : ∀ K : Cell, IntegrableOn fSigma (M.cell K).openSet)
    (hfU : ∀ K : Cell, IntegrableOn fU (M.cell K).openSet)
    (hgD : ∀ e : BdryMortar, M.bdryKind e = .dirichlet → IntegrableOn gD (M.bdryGeom e) μHE[d - 1])
    (hgNR : ∀ e : BdryMortar, M.bdryKind e ≠ .dirichlet →
      IntegrableOn gNR (M.bdryGeom e) μHE[d - 1])
    (J : Module.Dual ℝ (twoFieldPrimalSpace M mSigma mU))
    {z_h z_Hh ψ_h : twoFieldPrimalSpace M mSigma mU}
    (hPrimal : ∀ w, twoFieldPrimalBilin M sys₂ T₂ ρ hB hC hT hρ z_h w =
      twoFieldPrimalRhs M fSigma fU gD gNR hfσ hfU hgD hgNR w)
    (hAdjoint : ∀ δz, twoFieldAdjointBilin M sys₂ T₂ ρ hB hC hT hρ ψ_h δz = -J δz) :
    |J z_Hh - J z_h| ≤
      ∑ K : Cell, adjointLocalErrorIndicator
        (fun K a b ↦ twoFieldAuxLocalResidual M sys₂ fSigma a.1 a.2.1 a.2.2 b.1 K +
          twoFieldSolLocalResidual M sys₂ T₂ fU a.1 a.2.1 a.2.2 b.2.1 K)
        z_Hh ψ_h K +
      |∑ e : IntMortar ⊕ BdryMortar,
        twoFieldTraceResidual M sys₂ T₂ ρ gD gNR z_Hh.1 z_Hh.2.1 z_Hh.2.2 ψ_h.2.2 e| :=
  abs_dwr_error_le_sum_adjointLocalErrorIndicator
    (twoFieldPrimalBilin M sys₂ T₂ ρ hB hC hT hρ)
    (twoFieldPrimalRhs M fSigma fU gD gNR hfσ hfU hgD hgNR) J
    (fun K a b ↦ twoFieldAuxLocalResidual M sys₂ fSigma a.1 a.2.1 a.2.2 b.1 K +
      twoFieldSolLocalResidual M sys₂ T₂ fU a.1 a.2.1 a.2.2 b.2.1 K)
    (∑ e : IntMortar ⊕ BdryMortar,
      twoFieldTraceResidual M sys₂ T₂ ρ gD gNR z_Hh.1 z_Hh.2.1 z_Hh.2.2 ψ_h.2.2 e)
    hPrimal (fun δz ↦ by rw [← twoFieldAdjointBilin_eq_primal]; exact hAdjoint δz)
    (by
      rw [← twoFieldResidual_eq_bilinResidual M sys₂ T₂ ρ fSigma fU gD gNR hB hC hT hρ hfσ hfU
        hgD hgNR z_Hh ψ_h, twoFieldResidual_def, Finset.sum_add_distrib])

end ConcreteHDGDWR

end ExactDWR

/-! ### 5. Local Regularity Indicator and $hp$-Adaptation Algorithm -/

section RegularityAndAlgorithm

variable {d m : ℕ} {Cell IntMortar BdryMortar : Type*}
  (M : MortarMesh d Cell IntMortar BdryMortar) (q : VolumeSpace M m)

/-- Local regularity indicator `G_K(q_h)`:
`(∑_{F ∈ ∂K} ∑_{e ∈ F \ ∂Ω} ⟨⟦q_h⟧, ⟦q_h⟧⟩_e) / (|K| h_K^{2 p_K - 3})`, using `zpow` so `p_K = 0, 1`
incur no `ℕ` subtraction truncation. -/
def localRegularityIndicator [Fintype IntMortar] (K : Cell) : ℝ :=
  (∑ f : Fin (M.cell K).numFacets, ∑ e ∈ M.facetIntMortars K f,
    M.mortarL2Inner (Sum.inl e) (mortarDiffJump M q (Sum.inl e))
      (mortarDiffJump M q (Sum.inl e))) /
    (volume.real (M.cell K).openSet * (M.cell K).diam ^ ((2 : ℤ) * (M.cellDeg K : ℤ) - 3))

/-- Definitional equation for `localRegularityIndicator`. -/
theorem localRegularityIndicator_def [Fintype IntMortar] (K : Cell) :
    localRegularityIndicator M q K =
      (∑ f : Fin (M.cell K).numFacets, ∑ e ∈ M.facetIntMortars K f,
        M.mortarL2Inner (Sum.inl e) (mortarDiffJump M q (Sum.inl e))
          (mortarDiffJump M q (Sum.inl e))) /
        (volume.real (M.cell K).openSet * (M.cell K).diam ^ ((2 : ℤ) * (M.cellDeg K : ℤ) - 3)) := by
  rfl

/-- Every polyhedral cell has strictly positive volume `0 < volume.real K.openSet`. -/
theorem volume_real_openSet_pos (K : PolyhedralCell d) : 0 < volume.real K.openSet :=
  ENNReal.toReal_pos K.measure_openSet_pos.ne'
    ((measure_mono K.openSet_subset_closedSet).trans_lt K.isCompact_closedSet.measure_lt_top).ne

/-- In dimension `d ≥ 1`, the denominator `|K| h_K^{2 p_K - 3}` is strictly positive. -/
theorem localRegularityIndicator_denom_pos (hd : 1 ≤ d) (K : Cell) :
    0 < volume.real (M.cell K).openSet * (M.cell K).diam ^ ((2 : ℤ) * (M.cellDeg K : ℤ) - 3) :=
  mul_pos (volume_real_openSet_pos (M.cell K)) (zpow_pos ((M.cell K).diam_pos hd) _)

/-- `localRegularityIndicator` is always nonnegative. -/
theorem localRegularityIndicator_nonneg [Fintype IntMortar] (K : Cell) :
    0 ≤ localRegularityIndicator M q K :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    M.mortarL2Inner_self_nonneg _ _)
    (mul_nonneg MeasureTheory.measureReal_nonneg (zpow_nonneg Metric.diam_nonneg _))

/-- For `d ≥ 1`, `localRegularityIndicator M q K = 0` iff `q` has zero jump across every interior
mortar incident to `K`. -/
theorem localRegularityIndicator_eq_zero_iff [Fintype IntMortar] (hd : 1 ≤ d) (K : Cell) :
    localRegularityIndicator M q K = 0 ↔
      ∀ f, ∀ e ∈ M.facetIntMortars K f, ∀ x ∈ M.intGeom e,
        evalPolyVec (q (M.intLeftCell e)) x = evalPolyVec (q (M.intRightCell e)) x := by
  rw [localRegularityIndicator_def, div_eq_zero_iff,
    or_iff_left (localRegularityIndicator_denom_pos M hd K).ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      M.mortarL2Inner_self_nonneg _ _]
  simp only [Finset.mem_univ, forall_const]
  exact forall_congr' fun f ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ M.mortarL2Inner_self_nonneg _ _).trans
      (forall₂_congr fun e _ ↦ mortarDiffJump_eq_zero_iff M q e)

/-- Element-wise $hp$-adaptation decision. -/
inductive AdaptAction where
  /-- Do not modify element `K`. -/ | none
  /-- Enrich polynomial degree (`p_K ← p_K + 1`). -/ | pRefine
  /-- Subdivide element `K` ($h$-refinement). -/ | hRefine
  /-- Subdivide element `K` and decrease polynomial degree (`p_K ← p_K - 1`). -/ | hRefinePCoarsen
  deriving DecidableEq, Repr

/-- Element-wise marking and $hp$-adaptation tagging rule. -/
def hpAdaptTag (ω : ℝ) (η reg : Cell → ℝ) (maxη hK : ℝ) (K : Cell) : AdaptAction :=
  if η K < ω * maxη then .none else if reg K ≤ hK ^ (-2 : ℤ) then .pRefine
  else if reg K ≤ hK ^ (-4 : ℤ) then .hRefine else .hRefinePCoarsen

/-- Definitional equation for `hpAdaptTag`. -/
theorem hpAdaptTag_def (ω : ℝ) (η reg : Cell → ℝ) (maxη hK : ℝ) (K : Cell) :
    hpAdaptTag ω η reg maxη hK K =
      if η K < ω * maxη then .none else if reg K ≤ hK ^ (-2 : ℤ) then .pRefine
      else if reg K ≤ hK ^ (-4 : ℤ) then .hRefine else .hRefinePCoarsen := by rfl

/-- Element `K` is tagged for modification iff `η K ≥ ω * maxη`. -/
theorem hpAdaptTag_ne_none_iff (ω : ℝ) (η reg : Cell → ℝ) (maxη hK : ℝ) (K : Cell) :
    hpAdaptTag ω η reg maxη hK K ≠ .none ↔ ω * maxη ≤ η K := by
  rw [hpAdaptTag_def]; split_ifs with hlt h1 h2 <;> simp_all [not_lt, not_le]

/-- Characterization of `.pRefine` tagging (`G_K ≤ h_K^{-2}` on marked cells). -/
theorem hpAdaptTag_eq_pRefine_iff (ω : ℝ) (η reg : Cell → ℝ) (maxη hK : ℝ) (K : Cell) :
    hpAdaptTag ω η reg maxη hK K = .pRefine ↔ ω * maxη ≤ η K ∧ reg K ≤ hK ^ (-2 : ℤ) := by
  rw [hpAdaptTag_def]; split_ifs with hlt hle1 hle2 <;> simp_all [not_lt, not_le]

/-- Characterization of `.hRefine` tagging (`h_K^{-2} < G_K ≤ h_K^{-4}` on marked cells). -/
theorem hpAdaptTag_eq_hRefine_iff (ω : ℝ) (η reg : Cell → ℝ) (maxη hK : ℝ) (K : Cell) :
    hpAdaptTag ω η reg maxη hK K = .hRefine ↔
      ω * maxη ≤ η K ∧ hK ^ (-2 : ℤ) < reg K ∧ reg K ≤ hK ^ (-4 : ℤ) := by
  rw [hpAdaptTag_def]; split_ifs with hlt hle1 hle2 <;> simp_all [not_lt, not_le]

/-- Global refinement at `ω = 0`: every cell with nonnegative indicator is marked. -/
theorem hpAdaptTag_omega_zero {η : Cell → ℝ} (hη : ∀ K, 0 ≤ η K)
    (reg : Cell → ℝ) (maxη hK : ℝ) (K : Cell) : hpAdaptTag 0 η reg maxη hK K ≠ .none := by
  rw [hpAdaptTag_ne_none_iff, zero_mul]; exact hη K

/-- Maximal-indicator refinement at `ω = 1`: a cell is marked iff `η K = maxη`. -/
theorem hpAdaptTag_omega_one {η : Cell → ℝ} {maxη : ℝ} (hmax : ∀ K, η K ≤ maxη)
    (reg : Cell → ℝ) (hK : ℝ) (K : Cell) :
    hpAdaptTag 1 η reg maxη hK K ≠ .none ↔ η K = maxη := by
  rw [hpAdaptTag_ne_none_iff, one_mul]
  exact ⟨fun hle ↦ le_antisymm (hmax K) hle, fun heq ↦ heq.ge⟩

/-- Unique-element refinement at `ω = 1` when `η` attains its maximum at a unique cell. -/
theorem hpAdaptTag_omega_one_unique {η : Cell → ℝ} {maxη : ℝ} (hmax : ∀ K, η K ≤ maxη)
    (huniq : ∃! K₀ : Cell, η K₀ = maxη) (reg h : Cell → ℝ) :
    ∃! K₀ : Cell, hpAdaptTag 1 η reg maxη (h K₀) K₀ ≠ .none := by
  simpa only [hpAdaptTag_omega_one hmax] using huniq

/-- Loop continuation condition of the $hp$-adaptation cycle. -/
def hpAdaptContinue [Fintype Cell] [Nonempty Cell] (ω : ℝ) (η : Cell → ℝ)
    (cycle maxCycle : ℕ) : Prop :=
  ω * globalErrorIndicator η ≤ Finset.univ.sup' Finset.univ_nonempty η ∨ cycle ≤ maxCycle

end RegularityAndAlgorithm

end Papers.arxiv_2304_03690

end
