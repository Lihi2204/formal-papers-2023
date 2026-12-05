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

public import Papers.arxiv_2304_03690.HpAdaptation

/-!
# Literal Section 4 Residual Errata Witnesses (`arXiv:2304.03690`)

This module formalizes counterexamples on `hpNonconMesh` refuting the literal printed expressions
in Section 4 (`4_Strategy_of_hp-adaptation.tex`, `eq:res_Fds_one` and `eq:res_Fds_two`) against
the actual primal and adjoint HDG bilinear forms (`oneFieldPrimalBilin`, `oneFieldAdjointBilin`,
`twoFieldPrimalBilin`, `twoFieldAdjointBilin`):
* `not_dwr_exact_identity_oneFieldResidualLiteral`: demonstrates that `oneFieldResidualLiteral` is
  nonzero on an exact primal solution with inflow datum `g = 1` (due to the reversed sign on
  `½(A_n - M_b)g`) and breaks the exact DWR identity (`eq:output_error`).
* `not_dwr_exact_identity_twoFieldResidualLiteral`: demonstrates that `twoFieldResidualLiteral`
  breaks the exact DWR identity both under non-homogeneous Dirichlet data `g_D = 1` (omitted
  boundary-data terms) and under homogeneous data `g_D = 0` (literal `+⟨C_n û_h, v̂_h⟩` Dirichlet
  trace and reversed interior-skeleton sign).
-/

public section

noncomputable section

open MeasureTheory Module Set TauCeti
open scoped Matrix.Norms.Elementwise MatrixOrder

namespace Papers.arxiv_2304_03690

open Matrix

section LiteralErrata

private def resAdvSys : OneFieldFriedrichs 2 (Fin 1) :=
  advectionOneFieldSystem Set.univ (fun _ ↦ ![1, 0]) aestronglyMeasurable_const
    ⟨‖(![1, 0] : Fin 2 → ℝ)‖, ae_of_all _ fun _ ↦ le_rfl⟩ ⟨0, ae_of_all _ fun x ↦ by
      simp [show vecDiv (fun (_ : EuclideanSpace ℝ (Fin 2)) ↦ (![1, 0] : Fin 2 → ℝ)) x = 0 by
        simp [vecDiv_def]]⟩

private lemma resAdvSys_G (x : EuclideanSpace ℝ (Fin 2)) : resAdvSys.G x = 0 := rfl
private lemma resAdvSys_A0 (x : EuclideanSpace ℝ (Fin 2)) :
    resAdvSys.A 0 x = (1 : Matrix (Fin 1) (Fin 1) ℝ) := one_smul _ _
private lemma resAdvSys_A1 (x : EuclideanSpace ℝ (Fin 2)) : resAdvSys.A 1 x = 0 :=
  zero_smul _ _

private lemma isCellwiseC1On_resAdvSys :
    IsCellwiseC1On hpNonconMesh resAdvSys.Ω resAdvSys.A :=
  (isCellwiseC1On_iff hpNonconMesh resAdvSys.Ω resAdvSys.A).2
    ⟨fun _ _ _ ↦ trivial, fun _ ↦ ⟨Set.univ, isOpen_univ, Set.subset_univ _,
      fun _ _ _ ↦ contDiffOn_const⟩⟩

private def resAdvM (e : Fin 7) (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 1) (Fin 1) ℝ :=
  CFC.abs (normalFluxOp (fun k ↦ resAdvSys.A k x) (hpNonconMesh.mortarNormal (Sum.inr e)))

private lemma resAdvM_cont (e : Fin 7) :
    ContinuousOn (resAdvM e) (hpNonconMesh.cell (hpNonconMesh.bdryCell e)).closedSet :=
  isCellwiseC1On_resAdvSys.continuousOn_absNormalFlux
    (hpNonconMesh.bdryCell e) (hpNonconMesh.bdryFacet e)

private def resAdvConstVol : VolumeSpace hpNonconMesh 1 :=
  fun K ↦ constPolyVec 2 (hpNonconMesh.cellDeg K) (fun _ ↦ 1)

private def resAdvConstTrace : TraceProductSpace hpNonconMesh 1 :=
  constTraceSpace hpNonconMesh (fun _ ↦ 1)

private lemma resAdv_flux_e1 (x : EuclideanSpace ℝ (Fin 2)) :
    normalFluxOp (fun k ↦ resAdvSys.A k x) (hpNonconMesh.mortarNormal (Sum.inr 1)) =
      -(1 : Matrix (Fin 1) (Fin 1) ℝ) ∧ resAdvM 1 x = 1 := by
  have hAn : normalFluxOp (fun k ↦ resAdvSys.A k x) (hpNonconMesh.mortarNormal (Sum.inr 1)) =
      -(1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [show hpNonconMesh.mortarNormal (Sum.inr (1 : Fin 7)) =
        TauCeti.polyhedronBoxNormal (ι := Fin 2) (Sum.inr 0) from
      PolyhedralCell.normal_box_facetIndex ![0, 0] ![1, 1] (by intro i; fin_cases i <;> norm_num)
        (Sum.inr 0), TauCeti.polyhedronBoxNormal_inr, normalFluxOp_def, Fin.sum_univ_two]
    ext i j; fin_cases i; fin_cases j; simp [resAdvSys_A0, resAdvSys_A1]
  exact ⟨hAn, by simp [resAdvM, hAn]⟩

private lemma resAdv_flux_e3 (x : EuclideanSpace ℝ (Fin 2)) :
    normalFluxOp (fun k ↦ resAdvSys.A k x) (hpNonconMesh.mortarNormal (Sum.inr 3)) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧ resAdvM 3 x = 1 := by
  have hAn : normalFluxOp (fun k ↦ resAdvSys.A k x) (hpNonconMesh.mortarNormal (Sum.inr 3)) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [show hpNonconMesh.mortarNormal (Sum.inr (3 : Fin 7)) =
        TauCeti.polyhedronBoxNormal (ι := Fin 2) (Sum.inl 0) from
      PolyhedralCell.normal_box_facetIndex ![1, 0] ![2, 1 / 2]
        (by intro i; fin_cases i <;> norm_num) (Sum.inl 0), TauCeti.polyhedronBoxNormal_inl,
      normalFluxOp_def, Fin.sum_univ_two]
    ext i j; fin_cases i; fin_cases j; simp [resAdvSys_A0, resAdvSys_A1]
  exact ⟨hAn, by simp [resAdvM, hAn]⟩

private lemma resAdv_const_primal
    (hf_int : ∀ K : Fin 3, IntegrableOn (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : Fin 1) ↦ (0 : ℝ))
      (hpNonconMesh.cell K).openSet)
    (hg_int : ∀ e : Fin 7, IntegrableOn (fun x ↦ ((1 / 2 : ℝ) •
        (normalFluxOp (fun k ↦ resAdvSys.A k x) (hpNonconMesh.mortarNormal (Sum.inr e)) -
          resAdvM e x)) *ᵥ (fun _ ↦ (1 : ℝ))) (hpNonconMesh.bdryGeom e) μHE[1])
    (w : oneFieldPrimalSpace hpNonconMesh 1) :
    oneFieldPrimalBilin hpNonconMesh resAdvSys resAdvM isCellwiseC1On_resAdvSys resAdvM_cont
        (resAdvConstVol, resAdvConstTrace) w =
      oneFieldPrimalRhs hpNonconMesh resAdvSys resAdvM (fun _ _ _ ↦ 0) hf_int (fun _ _ ↦ 1)
        hg_int w := by
  refine (oneFieldPrimalBilin_iff_equations hpNonconMesh resAdvSys resAdvM isCellwiseC1On_resAdvSys
    resAdvM_cont (fun _ _ _ ↦ 0) hf_int (fun _ _ ↦ 1) hg_int
    resAdvConstVol resAdvConstTrace).2 ⟨?_, ?_, ?_⟩ w
  · intro K wK
    have hev : evalPolyVec (resAdvConstVol K) = fun _ _ ↦ (1 : ℝ) :=
      funext fun x ↦ evalPolyVec_constPolyVec 2 (hpNonconMesh.cellDeg K) (fun _ ↦ 1) x
    have hc1 : ContDiffOn ℝ 1 (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : Fin 1) ↦ (1 : ℝ))
        Set.univ := contDiffOn_const
    have hcross := cell_ibp_const_cross (hpNonconMesh.cell K) isOpen_univ (Set.subset_univ _)
      (fun k ↦ resAdvSys.A k 0) (contDiff_evalPolyVec (n := 1) wK).contDiffOn hc1
    have hA : ∀ k x, resAdvSys.A k x = resAdvSys.A k 0 := fun k _ ↦ by
      fin_cases k <;> simp [resAdvSys_A0, resAdvSys_A1]
    have hpd_c : ∀ k : Fin 2, partialDeriv k (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : Fin 1) ↦
        (1 : ℝ)) = 0 := fun k ↦ by ext _ _; simp [partialDeriv_def]
    simp_rw [hpd_c, cellL2Inner_zero_right, Finset.sum_const_zero, add_zero] at hcross
    have hmort := cell_facet_l2Inner_eq_sum_mortars hpNonconMesh K
      (isCellwiseC1On_resAdvSys.continuousOn_normalFlux K) (resAdvConstVol K) wK
    have hfl : ∀ f x,
        oneFieldGodunovFlux (normalFluxOp (fun k ↦ resAdvSys.A k x)
          ((hpNonconMesh.cell K).normal f)) (oneFieldAbsStab hpNonconMesh resAdvSys K f x)
          (evalPolyVec (resAdvConstVol K) x) (fun _ ↦ 1) =
        normalFluxOp (fun k ↦ resAdvSys.A k x) ((hpNonconMesh.cell K).normal f) *ᵥ
          evalPolyVec (resAdvConstVol K) x := fun f x ↦ by
      simp [hev]
    have hvol : ∑ k : Fin 2, cellL2Inner (hpNonconMesh.cell K)
        (fun x ↦ resAdvSys.A k x *ᵥ evalPolyVec (resAdvConstVol K) x) (partialDeriv k
          (evalPolyVec wK)) =
        oneFieldLocalTracePairing hpNonconMesh resAdvSys (oneFieldAbsStab hpNonconMesh resAdvSys)
          K (resAdvConstVol K) resAdvConstTrace wK := by
      rw [oneFieldLocalTracePairing_def]
      simp_rw [resAdvConstTrace, constTraceSpace_coe, hfl, ← hmort]
      rw [show (∑ k : Fin 2, cellL2Inner (hpNonconMesh.cell K) (fun x ↦ resAdvSys.A k x *ᵥ
          evalPolyVec (resAdvConstVol K) x) (partialDeriv k (evalPolyVec wK))) =
          ∑ k : Fin 2, cellL2Inner (hpNonconMesh.cell K)
            (fun _ ↦ resAdvSys.A k 0 *ᵥ fun _ ↦ 1) (partialDeriv k (evalPolyVec wK)) from
          Finset.sum_congr rfl fun k _ ↦ by simp [hA k, hev]]
      rw [hcross]
      refine Finset.sum_congr rfl fun f _ ↦
        setIntegral_congr_fun ((hpNonconMesh.cell K).measurableSet_facet f) fun x _ ↦ ?_
      simp [normalFluxOp_def, hA, hev]
    simp only [oneFieldLocalLHS_def, resAdvSys_G, Matrix.zero_mulVec,
      show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : Fin 1 → ℝ)) = 0 from rfl,
      cellL2Inner_zero_left, add_zero, hvol, neg_add_cancel]
    rw [show (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : Fin 1) ↦ (0 : ℝ)) = 0 from rfl,
      cellL2Inner_zero_left]
  · intro e wHat
    rw [oneFieldIntFluxJump_def]
    have hsum0 : (fun x : hpNonconMesh.mortarGeom (Sum.inl e) ↦
        oneFieldGodunovFlux (normalFluxOp (fun k ↦ resAdvSys.A k x.1)
          ((hpNonconMesh.cell (hpNonconMesh.intLeftCell e)).normal
            (hpNonconMesh.intLeftFacet e)))
          (oneFieldAbsStab hpNonconMesh resAdvSys (hpNonconMesh.intLeftCell e)
            (hpNonconMesh.intLeftFacet e) x.1)
          (evalPolyVec (resAdvConstVol (hpNonconMesh.intLeftCell e)) x.1)
          ((resAdvConstTrace (Sum.inl e)).1 x) +
        oneFieldGodunovFlux (normalFluxOp (fun k ↦ resAdvSys.A k x.1)
          ((hpNonconMesh.cell (hpNonconMesh.intRightCell e)).normal
            (hpNonconMesh.intRightFacet e)))
          (oneFieldAbsStab hpNonconMesh resAdvSys (hpNonconMesh.intRightCell e)
            (hpNonconMesh.intRightFacet e) x.1)
          (evalPolyVec (resAdvConstVol (hpNonconMesh.intRightCell e)) x.1)
          ((resAdvConstTrace (Sum.inl e)).1 x)) = 0 := by
      ext x i
      have hevL : evalPolyVec (resAdvConstVol (hpNonconMesh.intLeftCell e)) x.1 = fun _ ↦ 1 :=
        evalPolyVec_constPolyVec _ _ _ _
      have hevR : evalPolyVec (resAdvConstVol (hpNonconMesh.intRightCell e)) x.1 = fun _ ↦ 1 :=
        evalPolyVec_constPolyVec _ _ _ _
      have hopp := hpNonconMesh.intNormal_opp e
      simp only [resAdvConstTrace, constTraceSpace_coe, hevL, hevR, oneFieldGodunovFlux_diag,
        Pi.add_apply, Pi.zero_apply, normalFluxOp_def]
      rw [hopp]
      simp [Matrix.mulVec, dotProduct]
    rw [hsum0, hpNonconMesh.mortarL2Inner_zero_left]
  · intro e wHat
    rw [oneFieldBdryFlux_def]
    have hcAn := isCellwiseC1On_resAdvSys.continuousOn_normalFlux
      (hpNonconMesh.bdryCell e) (hpNonconMesh.bdryFacet e)
    have hnorm : (hpNonconMesh.cell (hpNonconMesh.bdryCell e)).normal (hpNonconMesh.bdryFacet e) =
        hpNonconMesh.mortarNormal (Sum.inr e) := rfl
    have hcM := resAdvM_cont e
    have hc1 : ContinuousOn (fun x ↦ (1 / 2 : ℝ) • (normalFluxOp (fun k ↦ resAdvSys.A k x)
        (hpNonconMesh.mortarNormal (Sum.inr e)) - resAdvM e x))
        (hpNonconMesh.cell (hpNonconMesh.bdryCell e)).closedSet :=
      ((hnorm ▸ hcAn).sub hcM).const_smul (1 / 2 : ℝ)
    have hc2 : ContinuousOn (fun x ↦ (1 / 2 : ℝ) • (normalFluxOp (fun k ↦ resAdvSys.A k x)
        (hpNonconMesh.mortarNormal (Sum.inr e)) + resAdvM e x))
        (hpNonconMesh.cell (hpNonconMesh.bdryCell e)).closedSet :=
      ((hnorm ▸ hcAn).add hcM).const_smul (1 / 2 : ℝ)
    have h1 := int_mortar_matMul_trace hpNonconMesh (Sum.inr e) (hpNonconMesh.bdryCell e)
      (hpNonconMesh.bdryFacet e) (hpNonconMesh.bdryGeom_subset e) hc1
      (resAdvConstTrace (Sum.inr e)) wHat
    have h2 := int_mortar_matMul_trace hpNonconMesh (Sum.inr e) (hpNonconMesh.bdryCell e)
      (hpNonconMesh.bdryFacet e) (hpNonconMesh.bdryGeom_subset e) hc2
      (resAdvConstTrace (Sum.inr e)) wHat
    have hsplit : (fun x : hpNonconMesh.mortarGeom (Sum.inr e) ↦
        oneFieldGodunovFlux (normalFluxOp (fun k ↦ resAdvSys.A k x.1)
          (hpNonconMesh.mortarNormal (Sum.inr e)))
          (oneFieldAbsStab hpNonconMesh resAdvSys (hpNonconMesh.bdryCell e)
            (hpNonconMesh.bdryFacet e) x.1)
          (evalPolyVec (resAdvConstVol (hpNonconMesh.bdryCell e)) x.1)
          ((resAdvConstTrace (Sum.inr e)).1 x) ⬝ᵥ wHat.1 x) =
        fun x ↦
          (((1 / 2 : ℝ) • (normalFluxOp (fun k ↦ resAdvSys.A k x.1)
            (hpNonconMesh.mortarNormal (Sum.inr e)) - resAdvM e x.1)) *ᵥ
            (resAdvConstTrace (Sum.inr e)).1 x) ⬝ᵥ wHat.1 x +
          (((1 / 2 : ℝ) • (normalFluxOp (fun k ↦ resAdvSys.A k x.1)
            (hpNonconMesh.mortarNormal (Sum.inr e)) + resAdvM e x.1)) *ᵥ
            (resAdvConstTrace (Sum.inr e)).1 x) ⬝ᵥ wHat.1 x := by
      ext x
      have hev : evalPolyVec (resAdvConstVol (hpNonconMesh.bdryCell e)) x.1 = fun _ ↦ 1 :=
        evalPolyVec_constPolyVec _ _ _ _
      simp only [resAdvConstTrace, constTraceSpace_coe, hev, oneFieldGodunovFlux_diag, dotProduct,
        Fin.sum_univ_one, Matrix.mulVec, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        smul_eq_mul]
      ring
    simp only [MortarMesh.mortarL2Inner_def]
    rw [hsplit, integral_add h1 h2]
    simp [resAdvConstTrace, constTraceSpace_coe]

private lemma resAdv_const_adjoint (δz : oneFieldPrimalSpace hpNonconMesh 1) :
    oneFieldAdjointBilin hpNonconMesh resAdvSys resAdvM isCellwiseC1On_resAdvSys resAdvM_cont
        (resAdvConstVol, resAdvConstTrace) δz =
      -oneFieldAdjointBdryFunctional hpNonconMesh resAdvSys resAdvM (fun _ _ ↦ 1) δz.2 := by
  rw [oneFieldAdjointBilin_eq_primal, oneFieldPrimalBilin_apply]
  have hK : ∀ K : Fin 3, oneFieldLocalLHS hpNonconMesh resAdvSys (oneFieldAbsStab hpNonconMesh
        resAdvSys) K (δz.1 K) δz.2 (resAdvConstVol K) =
      cellFacetSumMortars hpNonconMesh K
        (fun f e ↦ hpNonconMesh.mortarL2Inner (Sum.inl e) (fun x ↦ oneFieldGodunovFlux
          (normalFluxOp (fun k ↦ resAdvSys.A k x.1) ((hpNonconMesh.cell K).normal f))
          (oneFieldAbsStab hpNonconMesh resAdvSys K f x.1) (evalPolyVec (δz.1 K) x.1)
          ((δz.2 (Sum.inl e)).1 x)) (fun _ _ ↦ 1))
        (fun f e ↦ hpNonconMesh.mortarL2Inner (Sum.inr e) (fun x ↦ oneFieldGodunovFlux
          (normalFluxOp (fun k ↦ resAdvSys.A k x.1) ((hpNonconMesh.cell K).normal f))
          (oneFieldAbsStab hpNonconMesh resAdvSys K f x.1) (evalPolyVec (δz.1 K) x.1)
          ((δz.2 (Sum.inr e)).1 x)) (fun _ _ ↦ 1)) := fun K ↦ by
    have hpd : ∀ k : Fin 2, partialDeriv k (evalPolyVec (resAdvConstVol K)) = 0 := fun k ↦ by
      ext x j; simp [resAdvConstVol, partialDeriv_evalPolyVec]
    have hG0 : (fun x ↦ resAdvSys.G x *ᵥ evalPolyVec (δz.1 K) x) = 0 := by
      ext x i; simp [resAdvSys_G]
    have hev : evalPolyVec (resAdvConstVol K) = fun _ _ ↦ 1 :=
      funext fun x ↦ evalPolyVec_constPolyVec 2 (hpNonconMesh.cellDeg K) (fun _ ↦ 1) x
    simp_rw [oneFieldLocalLHS_def, oneFieldLocalTracePairing_def, hpd, hG0, hev,
      cellL2Inner_zero_left, cellL2Inner_zero_right, Finset.sum_const_zero, neg_zero, zero_add]
  have hg := fun e K f hsub ↦ int_mortar_godunov_trace hpNonconMesh (Sum.inl e) K f hsub
    (isCellwiseC1On_resAdvSys.continuousOn_normalFlux K f)
    (continuousOn_oneFieldAbsStab isCellwiseC1On_resAdvSys K f) (δz.1 K) (δz.2 (Sum.inl e))
    (resAdvConstTrace (Sum.inl e))
  have hsum : ∑ K : Fin 3, oneFieldLocalLHS hpNonconMesh resAdvSys (oneFieldAbsStab hpNonconMesh
        resAdvSys) K (δz.1 K) δz.2 (resAdvConstVol K) =
      (∑ e : Fin 3, oneFieldIntFluxJump hpNonconMesh resAdvSys δz.1 δz.2 e
        (resAdvConstTrace (Sum.inl e))) + ∑ e : Fin 7, oneFieldBdryFlux hpNonconMesh
        resAdvSys δz.1 δz.2 e (resAdvConstTrace (Sum.inr e)) := by
    simp_rw [oneFieldIntFluxJump_def, oneFieldBdryFlux_def, resAdvConstTrace, constTraceSpace_coe]
    rw [Finset.sum_congr rfl fun K _ ↦ hK K, sum_cellFacetSumMortars_eq]; congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have h1 := hg e _ _ (hpNonconMesh.intGeom_subset_left e)
    have h2 := hg e _ _ (hpNonconMesh.intGeom_subset_right e)
    simp only [resAdvConstTrace, constTraceSpace_coe] at h1 h2
    simp only [MortarMesh.mortarL2Inner_def]
    rw [← integral_add h1 h2]
    refine integral_congr_ae (ae_of_all _ fun _ ↦ (add_dotProduct _ _ _).symm)
  rw [show ∀ a b c d : ℝ, a - b - c + d = (a - (b + c)) + d from fun _ _ _ _ ↦ by ring,
    ← hsum, sub_self, zero_add, oneFieldAdjointBdryFunctional_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← mortarL2Inner_neg_left]; dsimp only; rw [resAdvConstTrace, constTraceSpace_coe]; congr 1
  ext x i; fin_cases i
  simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two,
    Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.transpose_apply, normalFluxOp_apply, smul_eq_mul, Fin.zero_eta]
  ring

private def resAdvBdryDual : Module.Dual ℝ (TraceProductSpace hpNonconMesh 1) where
  toFun := oneFieldAdjointBdryFunctional hpNonconMesh resAdvSys resAdvM (fun _ _ ↦ 1)
  map_add' u₁ u₂ := by
    simp only [oneFieldAdjointBdryFunctional_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    let F x := (1 / 2 : ℝ) •
      (-normalFluxOp (fun k ↦ resAdvSys.A k x) (hpNonconMesh.mortarNormal (Sum.inr e)) -
        resAdvM e x)
    have hcAn := isCellwiseC1On_resAdvSys.continuousOn_normalFlux
      (hpNonconMesh.bdryCell e) (hpNonconMesh.bdryFacet e)
    have hnorm : (hpNonconMesh.cell (hpNonconMesh.bdryCell e)).normal (hpNonconMesh.bdryFacet e) =
        hpNonconMesh.mortarNormal (Sum.inr e) := rfl
    have hcF : ContinuousOn F (hpNonconMesh.cell (hpNonconMesh.bdryCell e)).closedSet :=
      ((hnorm ▸ hcAn).neg.sub (resAdvM_cont e)).const_smul (1 / 2 : ℝ)
    have hint : ∀ v : hpNonconMesh.TraceSpace (Sum.inr e) 1,
        Integrable (fun x : hpNonconMesh.mortarGeom (Sum.inr e) ↦
          ((F x.1)ᵀ *ᵥ v.1 x) ⬝ᵥ (fun _ ↦ 1)) (μHE[1].comap Subtype.val) := fun v ↦ by
      rw [show (fun x : hpNonconMesh.mortarGeom (Sum.inr e) ↦
            ((F x.1)ᵀ *ᵥ v.1 x) ⬝ᵥ (fun _ ↦ 1)) =
          fun x ↦ (F x.1 *ᵥ (resAdvConstTrace (Sum.inr e)).1 x) ⬝ᵥ v.1 x from
        funext fun x ↦ by
          simp [dotProduct, Matrix.mulVec, resAdvConstTrace, constTraceSpace_coe]]
      exact int_mortar_matMul_trace hpNonconMesh (Sum.inr e) (hpNonconMesh.bdryCell e)
        (hpNonconMesh.bdryFacet e) (hpNonconMesh.bdryGeom_subset e) hcF
        (resAdvConstTrace (Sum.inr e)) v
    simp only [MortarMesh.mortarL2Inner_def, Pi.add_apply, Submodule.coe_add, Matrix.mulVec_add,
      add_dotProduct]
    exact integral_add (hint (u₁ (Sum.inr e))) (hint (u₂ (Sum.inr e)))
  map_smul' c u := by
    simp only [oneFieldAdjointBdryFunctional_def, MortarMesh.mortarL2Inner_def, Pi.smul_apply,
      Submodule.coe_smul, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul, integral_const_mul,
      ← Finset.mul_sum, RingHom.id_apply]

/-- Counterexample refuting the literal one-field residual `eq:res_Fds_one`
(`oneFieldResidualLiteral`) on `hpNonconMesh` against `oneFieldPrimalBilin`,
`oneFieldPrimalRhs`, and `oneFieldAdjointBilin`:
1. `oneFieldResidualLiteral` is nonzero on the exact primal solution `(1, 1)` when tested on the
   inflow mortar `e = 1` with `g = 1` (due to the wrong sign on `½(A_n - M_b)g`).
2. `oneFieldResidualLiteral` violates the exact DWR identity (`eq:output_error`), whereas
   `oneFieldResidual` satisfies both primal vanishing and the exact DWR identity. -/
theorem not_dwr_exact_identity_oneFieldResidualLiteral :
    ∃ (sys : OneFieldFriedrichs 2 (Fin 1))
      (M_b : Fin 7 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ)
      (f g : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ)
      (hC1 : IsCellwiseC1On hpNonconMesh sys.Ω sys.A)
      (hM_cont : ∀ e, ContinuousOn (M_b e) (hpNonconMesh.cell (hpNonconMesh.bdryCell e)).closedSet)
      (hf_int : ∀ K : Fin 3, IntegrableOn f (hpNonconMesh.cell K).openSet)
      (hg_int : ∀ e : Fin 7, IntegrableOn
        (fun x ↦ ((1 / 2 : ℝ) •
          (normalFluxOp (fun k ↦ sys.A k x) (hpNonconMesh.mortarNormal (Sum.inr e)) -
            M_b e x)) *ᵥ g x)
        (hpNonconMesh.bdryGeom e) μHE[1])
      (J : Module.Dual ℝ (oneFieldPrimalSpace hpNonconMesh 1))
      (z_h z_Hh ψ_h w_inflow : oneFieldPrimalSpace hpNonconMesh 1),
      (∀ w, oneFieldPrimalBilin hpNonconMesh sys M_b hC1 hM_cont z_h w =
        oneFieldPrimalRhs hpNonconMesh sys M_b (fun _ ↦ f) hf_int g hg_int w) ∧
      (∀ δz, oneFieldAdjointBilin hpNonconMesh sys M_b hC1 hM_cont ψ_h δz = -J δz) ∧
      oneFieldResidual hpNonconMesh sys (oneFieldAbsStab hpNonconMesh sys) M_b f g
        z_h.1 w_inflow.1 z_h.2 w_inflow.2 = 0 ∧
      oneFieldResidualLiteral hpNonconMesh sys (oneFieldAbsStab hpNonconMesh sys) M_b f g
        z_h.1 w_inflow.1 z_h.2 w_inflow.2 ≠ 0 ∧
      J z_Hh - J z_h = -oneFieldResidual hpNonconMesh sys (oneFieldAbsStab hpNonconMesh sys)
        M_b f g z_Hh.1 ψ_h.1 z_Hh.2 ψ_h.2 ∧
      J z_Hh - J z_h ≠ -oneFieldResidualLiteral hpNonconMesh sys (oneFieldAbsStab hpNonconMesh sys)
        M_b f g z_Hh.1 ψ_h.1 z_Hh.2 ψ_h.2 := by
  let ones : Fin 1 → ℝ := fun _ ↦ 1
  let gConst : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ := fun _ ↦ ones
  have hf_int : ∀ K : Fin 3, IntegrableOn (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : Fin 1) ↦ (0 : ℝ))
      (hpNonconMesh.cell K).openSet := fun _ ↦ integrableOn_zero
  have hg_int : ∀ e : Fin 7, IntegrableOn (fun x ↦ ((1 / 2 : ℝ) • (normalFluxOp
      (fun k ↦ resAdvSys.A k x) (hpNonconMesh.mortarNormal (Sum.inr e)) - resAdvM e x)) *ᵥ
      gConst x) (hpNonconMesh.bdryGeom e) μHE[1] := fun e ↦ by
    have hcAn := isCellwiseC1On_resAdvSys.continuousOn_normalFlux
      (hpNonconMesh.bdryCell e) (hpNonconMesh.bdryFacet e)
    have hnorm : (hpNonconMesh.cell (hpNonconMesh.bdryCell e)).normal (hpNonconMesh.bdryFacet e) =
        hpNonconMesh.mortarNormal (Sum.inr e) := rfl
    have hc : ContinuousOn (fun x ↦ ((1 / 2 : ℝ) • (normalFluxOp (fun k ↦ resAdvSys.A k x)
        (hpNonconMesh.mortarNormal (Sum.inr e)) - resAdvM e x)) *ᵥ gConst x)
        (hpNonconMesh.cell (hpNonconMesh.bdryCell e)).closedSet :=
      contOn_matMul (((hnorm ▸ hcAn).sub (resAdvM_cont e)).const_smul (1 / 2 : ℝ))
        continuousOn_const
    exact ((hpNonconMesh.cell (hpNonconMesh.bdryCell e)).integrableOn_facet_of_continuousOn hc
      (hpNonconMesh.bdryFacet e)).mono_set (hpNonconMesh.bdryGeom_subset e)
  let J : Module.Dual ℝ (oneFieldPrimalSpace hpNonconMesh 1) :=
    resAdvBdryDual.comp
      (LinearMap.snd ℝ (VolumeSpace hpNonconMesh 1) (TraceProductSpace hpNonconMesh 1))
  let z_h : oneFieldPrimalSpace hpNonconMesh 1 := (resAdvConstVol, resAdvConstTrace)
  let ψ_h : oneFieldPrimalSpace hpNonconMesh 1 := (resAdvConstVol, resAdvConstTrace)
  let w_inflow : oneFieldPrimalSpace hpNonconMesh 1 :=
    (0, Pi.single (Sum.inr (1 : Fin 7)) (resAdvConstTrace (Sum.inr 1)))
  let z_Hh : oneFieldPrimalSpace hpNonconMesh 1 :=
    (0, Pi.single (Sum.inr (3 : Fin 7)) (resAdvConstTrace (Sum.inr 3)))
  have hprimal : ∀ w, oneFieldPrimalBilin hpNonconMesh resAdvSys resAdvM isCellwiseC1On_resAdvSys
      resAdvM_cont z_h w = oneFieldPrimalRhs hpNonconMesh resAdvSys resAdvM (fun _ _ _ ↦ 0) hf_int
      gConst hg_int w := resAdv_const_primal hf_int hg_int
  have hadj : ∀ δz, oneFieldAdjointBilin hpNonconMesh resAdvSys resAdvM isCellwiseC1On_resAdvSys
      resAdvM_cont ψ_h δz = -J δz := fun δz ↦ resAdv_const_adjoint δz
  refine ⟨resAdvSys, resAdvM, 0, gConst, isCellwiseC1On_resAdvSys, resAdvM_cont, hf_int,
    hg_int, J, z_h, z_Hh, ψ_h, w_inflow, hprimal, hadj,
    oneFieldResidual_eq_zero_of_sol hpNonconMesh resAdvSys resAdvM 0 gConst
      isCellwiseC1On_resAdvSys resAdvM_cont hf_int hg_int hprimal w_inflow,
    ?_,
    oneField_dwr_exact_identity hpNonconMesh resAdvSys resAdvM 0 gConst
      isCellwiseC1On_resAdvSys resAdvM_cont hf_int hg_int J hprimal hadj,
    ?_⟩
  · intro hlit
    rw [oneFieldResidualLiteral_def] at hlit
    have hloc : ∀ K, oneFieldLocalResidual hpNonconMesh resAdvSys
        (oneFieldAbsStab hpNonconMesh resAdvSys) 0 z_h.1 z_h.2 w_inflow.1 K = 0 := fun K ↦ by
      have hzK : w_inflow.1 K = 0 := rfl
      have hpd0 : ∀ k : Fin 2, evalPolyVec (pderivPolyVec k
          (0 : PolyVec 2 (hpNonconMesh.cellDeg K) 1)) = 0 := fun k ↦ by
        ext _ _; rw [← partialDeriv_evalPolyVec]; simp [partialDeriv_def]
      simp only [oneFieldLocalResidual_def, hzK, hpd0, evalPolyVec_zero, Pi.zero_apply,
        cellL2Inner_zero_right, Finset.sum_const_zero, neg_zero,
        cellFacetSumMortars_def,
        show (fun _ : hpNonconMesh.mortarGeom _ ↦ (0 : Fin 1 → ℝ)) = 0 from rfl,
        hpNonconMesh.mortarL2Inner_zero_right, add_zero, sub_zero]
    have hinl : ∀ e : Fin 3, oneFieldTraceResidualLiteral hpNonconMesh resAdvSys
        (oneFieldAbsStab hpNonconMesh resAdvSys) resAdvM gConst z_h.1 z_h.2 w_inflow.2
        (Sum.inl e) = 0 := fun e ↦ by
      rw [oneFieldTraceResidualLiteral_inl_def]
      have hz : w_inflow.2 (Sum.inl e) = 0 := by
        dsimp only [w_inflow]
        exact Pi.single_eq_of_ne (M := fun s ↦ hpNonconMesh.TraceSpace s 1) (by simp) _
      rw [hz, Submodule.coe_zero, hpNonconMesh.mortarL2Inner_zero_right]
    have he1 : oneFieldTraceResidualLiteral hpNonconMesh resAdvSys
        (oneFieldAbsStab hpNonconMesh resAdvSys) resAdvM gConst z_h.1 z_h.2 w_inflow.2
        (Sum.inr 1) =
        -2 * hpNonconMesh.mortarL2Inner (Sum.inr 1) (fun _ ↦ ones) (fun _ ↦ ones) := by
      rw [oneFieldTraceResidualLiteral_inr_def]
      dsimp only [w_inflow]; rw [Pi.single_eq_same]
      have hff : (fun x : hpNonconMesh.mortarGeom (Sum.inr (1 : Fin 7)) ↦
          oneFieldFacetFlux hpNonconMesh resAdvSys (oneFieldAbsStab hpNonconMesh resAdvSys)
            z_h.1 (hpNonconMesh.bdryCell 1) (hpNonconMesh.bdryFacet 1)
            ((z_h.2 (Sum.inr 1)).1 x) x.1) = -(fun _ ↦ ones) := by
        ext x i; fin_cases i
        obtain ⟨hAn, _⟩ := resAdv_flux_e1 x.1
        have hev : evalPolyVec (z_h.1 (hpNonconMesh.bdryCell 1)) x.1 = ones :=
          evalPolyVec_constPolyVec _ _ _ _
        simp only [oneFieldFacetFlux_def, Pi.neg_apply, hev]
        change (normalFluxOp (fun k ↦ resAdvSys.A k x.1)
          (hpNonconMesh.mortarNormal (Sum.inr 1)) *ᵥ ones + _) 0 = _
        simp [z_h, resAdvConstTrace, constTraceSpace_coe, hAn, ones, Matrix.mulVec, dotProduct]
      have hg1 : (fun x : hpNonconMesh.mortarGeom (Sum.inr (1 : Fin 7)) ↦
          ((1 / 2 : ℝ) • (normalFluxOp (fun k ↦ resAdvSys.A k x.1)
            ((hpNonconMesh.cell (hpNonconMesh.bdryCell 1)).normal (hpNonconMesh.bdryFacet 1)) -
            resAdvM 1 x.1)) *ᵥ gConst x.1) = -(fun _ ↦ ones) := by
        ext x i; fin_cases i
        obtain ⟨hAn, hM⟩ := resAdv_flux_e1 x.1
        simp only [Pi.neg_apply, gConst]
        change (((1 / 2 : ℝ) • (normalFluxOp (fun k ↦ resAdvSys.A k x.1)
          (hpNonconMesh.mortarNormal (Sum.inr 1)) - resAdvM 1 x.1)) *ᵥ ones) 0 = _
        simp [hAn, hM, ones, Matrix.mulVec, dotProduct]; norm_num
      have hz1 : (fun x : hpNonconMesh.mortarGeom (Sum.inr (1 : Fin 7)) ↦
          ((1 / 2 : ℝ) • (normalFluxOp (fun k ↦ resAdvSys.A k x.1)
            ((hpNonconMesh.cell (hpNonconMesh.bdryCell 1)).normal (hpNonconMesh.bdryFacet 1)) +
            resAdvM 1 x.1)) *ᵥ (z_h.2 (Sum.inr 1)).1 x) = 0 := by
        ext x i; fin_cases i
        obtain ⟨hAn, hM⟩ := resAdv_flux_e1 x.1
        change (((1 / 2 : ℝ) • (normalFluxOp (fun k ↦ resAdvSys.A k x.1)
          (hpNonconMesh.mortarNormal (Sum.inr 1)) + resAdvM 1 x.1)) *ᵥ _) 0 = _
        simp [hAn, hM]
      rw [hff, hg1, hz1, hpNonconMesh.mortarL2Inner_zero_left]
      have hneg := mortarL2Inner_neg_left hpNonconMesh (Sum.inr (1 : Fin 7))
        (fun _ ↦ ones) (fun _ ↦ ones)
      have hw1 : (resAdvConstTrace (Sum.inr 1)).1 = fun _ ↦ ones := constTraceSpace_coe _ _ _
      rw [hw1, hneg]; ring
    have hne1 : ∀ e : Fin 7, e ≠ 1 → oneFieldTraceResidualLiteral hpNonconMesh resAdvSys
        (oneFieldAbsStab hpNonconMesh resAdvSys) resAdvM gConst z_h.1 z_h.2 w_inflow.2
        (Sum.inr e) = 0 := fun e hne ↦ by
      rw [oneFieldTraceResidualLiteral_inr_def]
      have hz : w_inflow.2 (Sum.inr e) = 0 := by
        dsimp only [w_inflow]
        exact Pi.single_eq_of_ne (M := fun s ↦ hpNonconMesh.TraceSpace s 1) (mt Sum.inr.inj hne) _
      rw [hz, Submodule.coe_zero]; dsimp only
      rw [hpNonconMesh.mortarL2Inner_zero_right, hpNonconMesh.mortarL2Inner_zero_right,
        hpNonconMesh.mortarL2Inner_zero_right, add_zero, sub_zero]
    rw [Finset.sum_eq_zero fun K _ ↦ hloc K, zero_add, Fintype.sum_sum_type,
      Finset.sum_eq_zero fun e _ ↦ hinl e, zero_add,
      Finset.sum_eq_single (1 : Fin 7) (fun e _ hne ↦ hne1 e hne) (by simp), he1] at hlit
    have hz : hpNonconMesh.mortarL2Inner (Sum.inr (1 : Fin 7)) (fun _ ↦ ones) (fun _ ↦ ones) =
        0 := by linarith
    have h0 :=
      congrFun (constPolyVec_eq_zero_of_mortarL2Inner_eq_zero hpNonconMesh (Sum.inr 1) hz) 0
    simp [ones] at h0
  · intro hlit
    have hex := oneField_dwr_exact_identity hpNonconMesh resAdvSys resAdvM 0 gConst
      isCellwiseC1On_resAdvSys resAdvM_cont hf_int hg_int J hprimal hadj
      (z_Hh := z_Hh) (ψ_h := ψ_h)
    have hdiff : oneFieldResidual hpNonconMesh resAdvSys (oneFieldAbsStab hpNonconMesh resAdvSys)
        resAdvM 0 gConst z_Hh.1 ψ_h.1 z_Hh.2 ψ_h.2 =
        oneFieldResidualLiteral hpNonconMesh resAdvSys (oneFieldAbsStab hpNonconMesh resAdvSys)
          resAdvM 0 gConst z_Hh.1 ψ_h.1 z_Hh.2 ψ_h.2 := by linarith
    rw [oneFieldResidual_def, oneFieldResidualLiteral_def, Fintype.sum_sum_type,
      Fintype.sum_sum_type] at hdiff
    have hinl : ∀ e : Fin 3, oneFieldTraceResidual hpNonconMesh resAdvSys
          (oneFieldAbsStab hpNonconMesh resAdvSys) resAdvM gConst z_Hh.1 z_Hh.2 ψ_h.2
          (Sum.inl e) = 0 ∧
        oneFieldTraceResidualLiteral hpNonconMesh resAdvSys
          (oneFieldAbsStab hpNonconMesh resAdvSys) resAdvM gConst z_Hh.1 z_Hh.2 ψ_h.2
          (Sum.inl e) = 0 := fun e ↦ by
      have hz0 : z_Hh.2 (Sum.inl e) = 0 := by
        dsimp only [z_Hh]
        exact Pi.single_eq_of_ne (M := fun s ↦ hpNonconMesh.TraceSpace s 1) (by simp) _
      have hfl0 : ∀ (K : Fin 3) (f : Fin (hpNonconMesh.cell K).numFacets)
          (x : hpNonconMesh.mortarGeom (Sum.inl e)),
          oneFieldFacetFlux hpNonconMesh resAdvSys (oneFieldAbsStab hpNonconMesh resAdvSys)
            z_Hh.1 K f ((z_Hh.2 (Sum.inl e)).1 x) x.1 = 0 := fun K f x ↦ by
        have hz1 : z_Hh.1 = 0 := rfl
        rw [oneFieldFacetFlux_def, hz1, hz0]; simp
      simp only [oneFieldTraceResidual_inl_def, oneFieldTraceResidualLiteral_inl_def, hfl0,
        add_zero, show (fun _ : hpNonconMesh.mortarGeom (Sum.inl e) ↦ (0 : Fin 1 → ℝ)) = 0 from rfl,
        hpNonconMesh.mortarL2Inner_zero_left, neg_zero, and_self]
    have hne3 : ∀ e : Fin 7, e ≠ 3 →
        oneFieldTraceResidual hpNonconMesh resAdvSys (oneFieldAbsStab hpNonconMesh resAdvSys)
          resAdvM gConst z_Hh.1 z_Hh.2 ψ_h.2 (Sum.inr e) =
        oneFieldTraceResidualLiteral hpNonconMesh resAdvSys
          (oneFieldAbsStab hpNonconMesh resAdvSys) resAdvM gConst z_Hh.1 z_Hh.2 ψ_h.2
          (Sum.inr e) := fun e hne ↦ by
      have hz0 : z_Hh.2 (Sum.inr e) = 0 := by
        dsimp only [z_Hh]
        exact Pi.single_eq_of_ne (M := fun s ↦ hpNonconMesh.TraceSpace s 1) (mt Sum.inr.inj hne) _
      have hff0 : (fun x : hpNonconMesh.mortarGeom (Sum.inr e) ↦
          oneFieldFacetFlux hpNonconMesh resAdvSys (oneFieldAbsStab hpNonconMesh resAdvSys)
            z_Hh.1 (hpNonconMesh.bdryCell e) (hpNonconMesh.bdryFacet e)
            ((z_Hh.2 (Sum.inr e)).1 x) x.1) = 0 := by
        have hz1 : z_Hh.1 = 0 := rfl
        ext x i; rw [oneFieldFacetFlux_def, hz1, hz0]; simp
      rw [oneFieldTraceResidual_inr_def, oneFieldTraceResidualLiteral_inr_def]
      dsimp only
      rw [hff0, hz0]
      simp only [Submodule.coe_zero, Pi.zero_apply, Matrix.mulVec_zero,
        show (fun _ : hpNonconMesh.mortarGeom (Sum.inr e) ↦ (0 : Fin 1 → ℝ)) = 0 from rfl,
        hpNonconMesh.mortarL2Inner_zero_left, neg_zero, zero_add, sub_zero]
    have he3 :
        oneFieldTraceResidual hpNonconMesh resAdvSys (oneFieldAbsStab hpNonconMesh resAdvSys)
          resAdvM gConst z_Hh.1 z_Hh.2 ψ_h.2 (Sum.inr 3) =
          2 * hpNonconMesh.mortarL2Inner (Sum.inr 3) (fun _ ↦ ones) (fun _ ↦ ones) ∧
        oneFieldTraceResidualLiteral hpNonconMesh resAdvSys
          (oneFieldAbsStab hpNonconMesh resAdvSys) resAdvM gConst z_Hh.1 z_Hh.2 ψ_h.2
          (Sum.inr 3) =
          -2 * hpNonconMesh.mortarL2Inner (Sum.inr 3) (fun _ ↦ ones) (fun _ ↦ ones) := by
      have hff : (fun x : hpNonconMesh.mortarGeom (Sum.inr (3 : Fin 7)) ↦
          oneFieldFacetFlux hpNonconMesh resAdvSys (oneFieldAbsStab hpNonconMesh resAdvSys)
            z_Hh.1 (hpNonconMesh.bdryCell 3) (hpNonconMesh.bdryFacet 3)
            ((z_Hh.2 (Sum.inr 3)).1 x) x.1) = -(fun _ ↦ ones) := by
        ext x i; fin_cases i
        obtain ⟨hAn, _⟩ := resAdv_flux_e3 x.1
        simp only [oneFieldFacetFlux_def, Pi.neg_apply]
        change (normalFluxOp (fun k ↦ resAdvSys.A k x.1)
          (hpNonconMesh.mortarNormal (Sum.inr 3)) *ᵥ evalPolyVec (z_Hh.1 (hpNonconMesh.bdryCell 3))
          x.1 + oneFieldAbsStab hpNonconMesh resAdvSys (hpNonconMesh.bdryCell 3)
          (hpNonconMesh.bdryFacet 3) x.1 *ᵥ _) 0 = _
        have hT : oneFieldAbsStab hpNonconMesh resAdvSys (hpNonconMesh.bdryCell 3)
            (hpNonconMesh.bdryFacet 3) x.1 = 1 := by
          rw [oneFieldAbsStab_def]
          change CFC.abs (normalFluxOp (fun k ↦ resAdvSys.A k x.1)
            (hpNonconMesh.mortarNormal (Sum.inr 3))) = 1
          simp [hAn]
        dsimp only [z_Hh]; rw [Pi.single_eq_same]
        simp [hAn, hT, resAdvConstTrace, constTraceSpace_coe, ones]
      have hz3 : (fun x : hpNonconMesh.mortarGeom (Sum.inr (3 : Fin 7)) ↦
          ((1 / 2 : ℝ) • (normalFluxOp (fun k ↦ resAdvSys.A k x.1)
            ((hpNonconMesh.cell (hpNonconMesh.bdryCell 3)).normal (hpNonconMesh.bdryFacet 3)) +
            resAdvM 3 x.1)) *ᵥ (z_Hh.2 (Sum.inr 3)).1 x) = fun _ ↦ ones := by
        ext x i; fin_cases i
        obtain ⟨hAn, hM⟩ := resAdv_flux_e3 x.1
        change (((1 / 2 : ℝ) • (normalFluxOp (fun k ↦ resAdvSys.A k x.1)
          (hpNonconMesh.mortarNormal (Sum.inr 3)) + resAdvM 3 x.1)) *ᵥ
          (z_Hh.2 (Sum.inr 3)).1 x) 0 = _
        dsimp only [z_Hh]; rw [Pi.single_eq_same]
        simp [hAn, hM, resAdvConstTrace, constTraceSpace_coe, ones, Matrix.mulVec, dotProduct]
        norm_num
      have hg3 : (fun x : hpNonconMesh.mortarGeom (Sum.inr (3 : Fin 7)) ↦
          ((1 / 2 : ℝ) • (normalFluxOp (fun k ↦ resAdvSys.A k x.1)
            ((hpNonconMesh.cell (hpNonconMesh.bdryCell 3)).normal (hpNonconMesh.bdryFacet 3)) -
            resAdvM 3 x.1)) *ᵥ gConst x.1) = 0 := by
        ext x i; fin_cases i
        obtain ⟨hAn, hM⟩ := resAdv_flux_e3 x.1
        simp only [gConst]
        change (((1 / 2 : ℝ) • (normalFluxOp (fun k ↦ resAdvSys.A k x.1)
          (hpNonconMesh.mortarNormal (Sum.inr 3)) - resAdvM 3 x.1)) *ᵥ ones) 0 = _
        simp [hAn, hM]
      have hψ3 : (ψ_h.2 (Sum.inr 3)).1 = fun _ ↦ ones := constTraceSpace_coe _ _ _
      have hneg := mortarL2Inner_neg_left hpNonconMesh (Sum.inr (3 : Fin 7))
        (fun _ ↦ ones) (fun _ ↦ ones)
      rw [oneFieldTraceResidual_inr_def, oneFieldTraceResidualLiteral_inr_def]
      simp only [hff, hz3, hg3, hψ3, hpNonconMesh.mortarL2Inner_zero_left, hneg]
      constructor <;> ring
    have hsum_eq :
        (∑ e : Fin 7, oneFieldTraceResidual hpNonconMesh resAdvSys
          (oneFieldAbsStab hpNonconMesh resAdvSys) resAdvM gConst z_Hh.1 z_Hh.2 ψ_h.2
          (Sum.inr e)) =
        ∑ e : Fin 7, oneFieldTraceResidualLiteral hpNonconMesh resAdvSys
          (oneFieldAbsStab hpNonconMesh resAdvSys) resAdvM gConst z_Hh.1 z_Hh.2 ψ_h.2
          (Sum.inr e) := by
      simp only [Finset.sum_congr rfl fun e _ ↦ (hinl e).1, Finset.sum_congr rfl fun e _ ↦
        (hinl e).2, Finset.sum_const_zero, zero_add] at hdiff
      linarith
    have hsub0 : (∑ e : Fin 7, (oneFieldTraceResidual hpNonconMesh resAdvSys
          (oneFieldAbsStab hpNonconMesh resAdvSys) resAdvM gConst z_Hh.1 z_Hh.2 ψ_h.2
          (Sum.inr e) -
        oneFieldTraceResidualLiteral hpNonconMesh resAdvSys
          (oneFieldAbsStab hpNonconMesh resAdvSys) resAdvM gConst z_Hh.1 z_Hh.2 ψ_h.2
          (Sum.inr e))) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    rw [Finset.sum_eq_single (3 : Fin 7) (fun e _ hne ↦ by rw [hne3 e hne, sub_self]) (by simp),
      he3.1, he3.2] at hsub0
    have hz : hpNonconMesh.mortarL2Inner (Sum.inr (3 : Fin 7)) (fun _ ↦ ones) (fun _ ↦ ones) =
        0 := by linarith
    have h0 :=
      congrFun (constPolyVec_eq_zero_of_mortarL2Inner_eq_zero hpNonconMesh (Sum.inr 3) hz) 0
    simp [ones] at h0

private lemma cell_facet_l2Inner_rect_mortars {d : ℕ} {Cell IntMortar BdryMortar : Type*}
    [Fintype IntMortar] [Fintype BdryMortar]
    (M : MortarMesh d Cell IntMortar BdryMortar) (K : Cell) {m₁ m₂ : ℕ}
    {F : Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) → Matrix (Fin m₁) (Fin m₂) ℝ}
    (hF : ∀ f, ContinuousOn (F f) (M.cell K).closedSet) (u : PolyVec d (M.cellDeg K) m₂)
    (w : PolyVec d (M.cellDeg K) m₁) :
    ∑ f : Fin (M.cell K).numFacets,
        ∫ x in (M.cell K).facet f, (F f x *ᵥ evalPolyVec u x) ⬝ᵥ evalPolyVec w x ∂μHE[d - 1] =
      cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ F f x.1 *ᵥ evalPolyVec u x.1) (fun x ↦ evalPolyVec w x.1))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ F f x.1 *ᵥ evalPolyVec u x.1) (fun x ↦ evalPolyVec w x.1)) := by
  have hcont_dot : ∀ f, ContinuousOn
      (fun x ↦ (F f x *ᵥ evalPolyVec u x) ⬝ᵥ evalPolyVec w x) (M.cell K).closedSet := fun f ↦ by
    have hmul : ContinuousOn (fun x ↦ F f x *ᵥ evalPolyVec u x) (M.cell K).closedSet :=
      continuousOn_pi.2 fun i ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
        ((continuousOn_pi.1 ((continuousOn_pi.1 (hF f)) i) j).mul
          (continuousOn_pi.1 (contDiff_evalPolyVec (n := 0) u).continuous.continuousOn j))
    exact continuousOn_finsetSum Finset.univ fun i _ ↦
      ((continuousOn_pi.1 hmul i).mul
        (continuousOn_pi.1 (contDiff_evalPolyVec (n := 0) w).continuous.continuousOn i))
  rw [cell_facet_integral_eq_sum_mortars M K fun f ↦
    (M.cell K).integrableOn_facet_of_continuousOn (hcont_dot f) f]
  simp only [cellFacetSumMortars_def]
  exact Finset.sum_congr rfl fun f _ ↦ congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun e _ ↦ (M.mortarL2Inner_restrict (Sum.inl e) _ _).symm)
    (Finset.sum_congr rfl fun e _ ↦ (M.mortarL2Inner_restrict (Sum.inr e) _ _).symm)

/-- Counterexample on `hpNonconMesh` refuting the literal two-field residual `eq:res_Fds_two`
(`twoFieldResidualLiteral`) against `twoFieldPrimalBilin`, `twoFieldPrimalRhs`, and
`twoFieldAdjointBilin`:
1. With non-homogeneous Dirichlet datum `g_D = 1` and exact primal solution `(0, 1, 1)`, omitting
   `g_D` breaks the exact DWR identity (`eq:output_error`).
2. Even with homogeneous data `g_D = 0, g_{N,R} = 0`, the literal `+⟨C_n û_h, v̂_h⟩` Dirichlet
   term and reversed interior-skeleton sign violate the exact DWR identity, whereas
   `twoFieldResidual` satisfies it in both cases. -/
theorem not_dwr_exact_identity_twoFieldResidualLiteral :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 0 ∧ x 0 < 2 ∧ 0 < x 1 ∧ x 1 < 1}
    let sys := ellipticTwoFieldSystem Ω (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      aestronglyMeasurable_const (ae_of_all _ fun _ ↦ Matrix.isHermitian_one)
      ⟨1, one_pos, 1, one_pos, ae_of_all _ fun _ _ ↦ ⟨by simp, by simp⟩⟩
    let T : (K : Fin 3) → Fin (hpNonconMesh.cell K).numFacets → EuclideanSpace ℝ (Fin 2) →
        Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 1
    let ρ : Fin 7 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
    ∃ (hB : IsCellwiseC1On hpNonconMesh sys.Ω sys.B)
      (hC : IsCellwiseC1On hpNonconMesh sys.Ω sys.C)
      (hT : ∀ K f, ContinuousOn (T K f) (hpNonconMesh.cell K).closedSet)
      (hρ : ∀ e, hpNonconMesh.bdryKind e ≠ .dirichlet →
        ContinuousOn (ρ e) (hpNonconMesh.cell (hpNonconMesh.bdryCell e)).closedSet)
      (gD : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ)
      (hgD : ∀ e : Fin 7, hpNonconMesh.bdryKind e = .dirichlet →
        IntegrableOn gD (hpNonconMesh.bdryGeom e) μHE[1])
      (hgD0 : ∀ e : Fin 7, hpNonconMesh.bdryKind e = .dirichlet →
        IntegrableOn (0 : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ) (hpNonconMesh.bdryGeom e) μHE[1])
      (J₁ J₂ : Module.Dual ℝ (twoFieldPrimalSpace hpNonconMesh 2 1))
      (z_h₁ z_Hh₁ ψ_h₁ z_h₂ z_Hh₂ ψ_h₂ : twoFieldPrimalSpace hpNonconMesh 2 1),
      (∀ w, twoFieldPrimalBilin hpNonconMesh sys T ρ hB hC hT hρ z_h₁ w =
        twoFieldPrimalRhs hpNonconMesh 0 0 gD 0 (fun _ ↦ integrableOn_zero)
          (fun _ ↦ integrableOn_zero) hgD (fun _ _ ↦ integrableOn_zero) w) ∧
      (∀ δz, twoFieldAdjointBilin hpNonconMesh sys T ρ hB hC hT hρ ψ_h₁ δz = -J₁ δz) ∧
      J₁ z_Hh₁ - J₁ z_h₁ = -twoFieldResidual hpNonconMesh sys T ρ 0 0 gD 0
        z_Hh₁.1 z_Hh₁.2.1 z_Hh₁.2.2 ψ_h₁.1 ψ_h₁.2.1 ψ_h₁.2.2 ∧
      J₁ z_Hh₁ - J₁ z_h₁ ≠ -twoFieldResidualLiteral hpNonconMesh sys T ρ 0 0
        z_Hh₁.1 z_Hh₁.2.1 z_Hh₁.2.2 ψ_h₁.1 ψ_h₁.2.1 ψ_h₁.2.2 ∧
      (∀ w, twoFieldPrimalBilin hpNonconMesh sys T ρ hB hC hT hρ z_h₂ w =
        twoFieldPrimalRhs hpNonconMesh 0 0 0 0 (fun _ ↦ integrableOn_zero)
          (fun _ ↦ integrableOn_zero) hgD0 (fun _ _ ↦ integrableOn_zero) w) ∧
      (∀ δz, twoFieldAdjointBilin hpNonconMesh sys T ρ hB hC hT hρ ψ_h₂ δz = -J₂ δz) ∧
      J₂ z_Hh₂ - J₂ z_h₂ = -twoFieldResidual hpNonconMesh sys T ρ 0 0 0 0
        z_Hh₂.1 z_Hh₂.2.1 z_Hh₂.2.2 ψ_h₂.1 ψ_h₂.2.1 ψ_h₂.2.2 ∧
      J₂ z_Hh₂ - J₂ z_h₂ ≠ -twoFieldResidualLiteral hpNonconMesh sys T ρ 0 0
        z_Hh₂.1 z_Hh₂.2.1 z_Hh₂.2.2 ψ_h₂.1 ψ_h₂.2.1 ψ_h₂.2.2 := by
  intro Ω sys T ρ
  have hB : IsCellwiseC1On hpNonconMesh sys.Ω sys.B :=
    (isCellwiseC1On_iff hpNonconMesh sys.Ω sys.B).2 ⟨fun K x hx ↦ by
      have hsub : ∀ i : Fin 3, hpNonconMesh.cell i = match i with
          | 0 => PolyhedralCell.box ![0, 0] ![1, 1] (by intro j; fin_cases j <;> norm_num)
          | 1 => PolyhedralCell.box ![1, 0] ![2, 1 / 2] (by intro j; fin_cases j <;> norm_num)
          | 2 => PolyhedralCell.box ![1, 1 / 2] ![2, 1] (by intro j; fin_cases j <;> norm_num) :=
        fun i ↦ by fin_cases i <;> rfl
      fin_cases K <;>
        (rw [hsub, PolyhedralCell.openSet_box] at hx
         simp only [TauCeti.coe_polyhedronBox, Set.mem_ofPred_eq, Fin.forall_fin_two,
           Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx
         exact ⟨by linarith [hx.1.1], by linarith [hx.1.2], by linarith [hx.2.1],
           by linarith [hx.2.2]⟩),
      fun _ ↦ ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun _ _ _ ↦ contDiffOn_const⟩⟩
  have hC : IsCellwiseC1On hpNonconMesh sys.Ω sys.C :=
    (isCellwiseC1On_iff hpNonconMesh sys.Ω sys.C).2
      ⟨fun K ↦ hB.cell_subset K, fun _ ↦ ⟨Set.univ, isOpen_univ, Set.subset_univ _,
        fun _ _ _ ↦ contDiffOn_const⟩⟩
  have hT : ∀ K f, ContinuousOn (T K f) (hpNonconMesh.cell K).closedSet :=
    fun _ _ ↦ continuousOn_const
  have hρ : ∀ e, hpNonconMesh.bdryKind e ≠ .dirichlet →
      ContinuousOn (ρ e) (hpNonconMesh.cell (hpNonconMesh.bdryCell e)).closedSet :=
    fun _ _ ↦ continuousOn_const
  let gD : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ := fun _ _ ↦ 1
  have hgD : ∀ e : Fin 7, hpNonconMesh.bdryKind e = .dirichlet →
      IntegrableOn gD (hpNonconMesh.bdryGeom e) μHE[1] := fun e _ ↦
    ((hpNonconMesh.cell (hpNonconMesh.bdryCell e)).integrableOn_facet_of_continuousOn
      continuousOn_const (hpNonconMesh.bdryFacet e)).mono_set (hpNonconMesh.bdryGeom_subset e)
  have hgD0 : ∀ e : Fin 7, hpNonconMesh.bdryKind e = .dirichlet →
      IntegrableOn (0 : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ) (hpNonconMesh.bdryGeom e) μHE[1] :=
    fun _ _ ↦ integrableOn_zero
  let u1 : VolumeSpace hpNonconMesh 1 := fun K ↦ constPolyVec 2 (hpNonconMesh.cellDeg K) ![1]
  let uHat1 : TraceProductSpace hpNonconMesh 1 := constTraceSpace hpNonconMesh ![1]
  let z_h₁ : twoFieldPrimalSpace hpNonconMesh 2 1 := (0, u1, uHat1)
  let ψ_h₁ : twoFieldPrimalSpace hpNonconMesh 2 1 := (0, u1, uHat1)
  let J₁ : Module.Dual ℝ (twoFieldPrimalSpace hpNonconMesh 2 1) :=
    -(twoFieldAdjointBilin hpNonconMesh sys T ρ hB hC hT hρ ψ_h₁)
  let eTrace : TraceProductSpace hpNonconMesh 1 :=
    Pi.single (Sum.inl (0 : Fin 3)) (uHat1 (Sum.inl 0)) +
      Pi.single (Sum.inr (0 : Fin 7)) (uHat1 (Sum.inr 0))
  let ψ_h₂ : twoFieldPrimalSpace hpNonconMesh 2 1 := (0, 0, eTrace)
  let J₂ : Module.Dual ℝ (twoFieldPrimalSpace hpNonconMesh 2 1) :=
    -(twoFieldAdjointBilin hpNonconMesh sys T ρ hB hC hT hρ ψ_h₂)
  have hB_sys : ∀ k x, sys.B k x = canonicalBasisColVec 2 k := fun _ _ ↦ rfl
  have hC_sys : ∀ k x, sys.C k x = 0 := fun _ _ ↦ rfl
  have hCn0 : ∀ n x, twoFieldNormalC sys n x = 0 := fun n x ↦ by
    rw [twoFieldNormalC_def, normalFluxOp_def]; simp [hC_sys]
  have hGsu : sys.Gsu = 0 := rfl
  have hGuu : sys.Guu = 0 := rfl
  have hprimal₁ : ∀ w, twoFieldPrimalBilin hpNonconMesh sys T ρ hB hC hT hρ z_h₁ w =
      twoFieldPrimalRhs hpNonconMesh 0 0 gD 0 (fun _ ↦ integrableOn_zero)
        (fun _ ↦ integrableOn_zero) hgD (fun _ _ ↦ integrableOn_zero) w := fun w ↦ by
    rw [twoFieldPrimalBilin_apply, twoFieldPrimalRhs_apply]
    refine (twoFieldPrimalBilin_iff_equations hpNonconMesh sys T ρ 0 0 gD 0 0 u1 uHat1).2
      ⟨?_, ?_, ?_, ?_, ?_⟩ w
    · intro K wσ
      have hu_ev : evalPolyVec (u1 K) = fun _ ↦ ![1] :=
        funext fun x ↦ evalPolyVec_constPolyVec _ _ _ x
      have hcross := cell_ibp_const_cross (hpNonconMesh.cell K) isOpen_univ (Set.subset_univ _)
        (fun k ↦ canonicalBasisColVec 2 k) (contDiff_evalPolyVec (n := 1) wσ).contDiffOn
        (contDiff_evalPolyVec (n := 1) (u1 K)).contDiffOn
      have hpd0 : ∀ k : Fin 2, partialDeriv k (evalPolyVec (u1 K)) = 0 := fun k ↦ by
        rw [hu_ev]; ext _ _; simp [partialDeriv_def]
      simp only [hpd0, cellL2Inner_zero_right, Finset.sum_const_zero, add_zero] at hcross
      have hmort := cell_facet_l2Inner_rect_mortars hpNonconMesh K
        (hB.continuousOn_normalFlux K) (u1 K) wσ
      conv_lhs at hmort => simp only [normalFluxOp_def, hB_sys]
      conv_rhs at hmort => simp only [hB_sys, hu_ev]
      rw [twoFieldCellLocal1_def]
      simp only [uHat1, constTraceSpace_coe, twoFieldNormalB_def, hB_sys, ← hmort, ← hcross,
        hGsu, Pi.zero_apply, evalPolyVec_zero, Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero,
        cellL2Inner_zero_left]
      rw [show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : Fin 2 → ℝ)) = 0 from rfl,
        cellL2Inner_zero_left]
      ring
    · intro K wu
      have hu_ev : evalPolyVec (u1 K) = fun _ ↦ ![1] :=
        funext fun x ↦ evalPolyVec_constPolyVec _ _ _ x
      have hfl : ∀ f x, twoFieldFacetFluxU hpNonconMesh sys T K f 0 (u1 K) ![1] x = 0 :=
        fun f x ↦ by simp [twoFieldHDGFluxU_def, hu_ev, hCn0, T]
      rw [twoFieldCellLocal2_def]
      simp only [Pi.zero_apply, evalPolyVec_zero, Matrix.zero_mulVec, Matrix.mulVec_zero,
        hC_sys, hGuu,
        show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : Fin 1 → ℝ)) = 0 from rfl,
        cellL2Inner_zero_left, Finset.sum_const_zero, neg_zero, zero_add,
        cellFacetSumMortars_def, uHat1, constTraceSpace_coe, hfl,
        show (fun _ : hpNonconMesh.mortarGeom _ ↦ (0 : Fin 1 → ℝ)) = 0 from rfl,
        hpNonconMesh.mortarL2Inner_zero_left]
    · intro e wHat
      have hfl : ∀ K f x, twoFieldFacetFluxU hpNonconMesh sys T K f 0 (u1 K) ![1] x = 0 :=
        fun K f x ↦ by
          have hu_ev : evalPolyVec (u1 K) = fun _ ↦ ![1] :=
            funext fun x ↦ evalPolyVec_constPolyVec _ _ _ x
          simp [twoFieldHDGFluxU_def, hu_ev, hCn0, T]
      rw [twoFieldIntJumpTerm_def]
      simp only [Pi.zero_apply, uHat1, constTraceSpace_coe, hfl, add_zero,
        show (fun _ : hpNonconMesh.mortarGeom (Sum.inl e) ↦ (0 : Fin 1 → ℝ)) = 0 from rfl,
        hpNonconMesh.mortarL2Inner_zero_left]
    · exact fun e he ↦ absurd rfl he
    · refine fun e _ wHat ↦ ?_
      simp only [uHat1, constTraceSpace_coe]
      exact congrArg (fun f ↦ hpNonconMesh.mortarL2Inner (Sum.inr e) f wHat.1)
        (funext fun _ ↦ funext fun i ↦ by fin_cases i; rfl)
  have hadj₁ : ∀ δz, twoFieldAdjointBilin hpNonconMesh sys T ρ hB hC hT hρ ψ_h₁ δz = -J₁ δz :=
    fun δz ↦ by simp [J₁]
  have hadj₂ : ∀ δz, twoFieldAdjointBilin hpNonconMesh sys T ρ hB hC hT hρ ψ_h₂ δz = -J₂ δz :=
    fun δz ↦ by simp [J₂]
  have hprimal₂ : ∀ w, twoFieldPrimalBilin hpNonconMesh sys T ρ hB hC hT hρ 0 w =
      twoFieldPrimalRhs hpNonconMesh 0 0 0 0 (fun _ ↦ integrableOn_zero)
        (fun _ ↦ integrableOn_zero) hgD0 (fun _ _ ↦ integrableOn_zero) w := fun w ↦ by
    simp [twoFieldPrimalRhsFun_zero]
  refine ⟨hB, hC, hT, hρ, gD, hgD, hgD0, J₁, J₂, z_h₁, 0, ψ_h₁, 0, ψ_h₂, ψ_h₂, hprimal₁, hadj₁,
    twoField_dwr_exact_identity hpNonconMesh sys T ρ 0 0 gD 0 hB hC hT hρ
      (fun _ ↦ integrableOn_zero) (fun _ ↦ integrableOn_zero) hgD (fun _ _ ↦ integrableOn_zero)
      J₁ hprimal₁ hadj₁,
    ?_,
    hprimal₂, hadj₂,
    twoField_dwr_exact_identity hpNonconMesh sys T ρ 0 0 0 0 hB hC hT hρ
      (fun _ ↦ integrableOn_zero) (fun _ ↦ integrableOn_zero) hgD0 (fun _ _ ↦ integrableOn_zero)
      J₂ hprimal₂ hadj₂,
    ?_⟩
  · intro hlit₁
    have hex₁ := twoField_dwr_exact_identity hpNonconMesh sys T ρ 0 0 gD 0 hB hC hT hρ
      (fun _ ↦ integrableOn_zero) (fun _ ↦ integrableOn_zero) hgD (fun _ _ ↦ integrableOn_zero)
      J₁ hprimal₁ hadj₁ (z_Hh := 0) (ψ_h := ψ_h₁)
    have hlit0 : twoFieldResidualLiteral hpNonconMesh sys T ρ 0 0 0 0 0
        ψ_h₁.1 ψ_h₁.2.1 ψ_h₁.2.2 = 0 := by
      have h1 : ∀ K, twoFieldAuxLocalResidual hpNonconMesh sys 0 0 0 0 ψ_h₁.1 K = 0 := fun K ↦ by
        simp only [twoFieldAuxLocalResidual_eq, twoFieldCellLocal1_def, Pi.zero_apply,
          evalPolyVec_zero, Matrix.mulVec_zero, add_zero, Submodule.coe_zero,
          show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : Fin 2 → ℝ)) = 0 from rfl,
          cellL2Inner_zero_left, Finset.sum_const_zero, neg_zero,
          cellFacetSumMortars_def,
          show (fun _ : hpNonconMesh.mortarGeom _ ↦ (0 : Fin 2 → ℝ)) = 0 from rfl,
          hpNonconMesh.mortarL2Inner_zero_left, sub_zero]
      have h2 : ∀ K, twoFieldSolLocalResidual hpNonconMesh sys T 0 0 0 0 ψ_h₁.2.1 K = 0 :=
        fun K ↦ by
          simp only [twoFieldSolLocalResidual_eq, twoFieldCellLocal2_def, twoFieldHDGFluxU_def,
            Pi.zero_apply, evalPolyVec_zero, Submodule.coe_zero, sub_self, Matrix.mulVec_zero,
            add_zero, show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : Fin 1 → ℝ)) = 0 from rfl,
            cellL2Inner_zero_left, Finset.sum_const_zero, neg_zero,
            cellFacetSumMortars_def,
            show (fun _ : hpNonconMesh.mortarGeom _ ↦ (0 : Fin 1 → ℝ)) = 0 from rfl,
            hpNonconMesh.mortarL2Inner_zero_left]
      have h3 : ∀ e : Fin 3 ⊕ Fin 7,
          twoFieldTraceResidualLiteral hpNonconMesh sys T ρ 0 0 0 ψ_h₁.2.2 e = 0 := fun e ↦ by
        rcases e with e | e
        · simp only [twoFieldTraceResidualLiteral_inl_def, twoFieldFacetFlux_def,
            hCn0, Pi.zero_apply, evalPolyVec_zero, Submodule.coe_zero,
            sub_self, Matrix.mulVec_zero, add_zero,
            show (fun _ : hpNonconMesh.mortarGeom (Sum.inl e) ↦ (0 : Fin 1 → ℝ)) = 0 from rfl,
            hpNonconMesh.mortarL2Inner_zero_left]
        · have hkind : hpNonconMesh.bdryKind e = .dirichlet := rfl
          simp only [twoFieldTraceResidualLiteral_inr_def, hkind, ↓reduceIte, Pi.zero_apply,
            Submodule.coe_zero, Matrix.mulVec_zero,
            show (fun _ : hpNonconMesh.mortarGeom (Sum.inr e) ↦ (0 : Fin 1 → ℝ)) = 0 from rfl,
            hpNonconMesh.mortarL2Inner_zero_left]
      simp [twoFieldResidualLiteral_def, h1, h2, h3]
    have hrep : twoFieldResidual hpNonconMesh sys T ρ 0 0 gD 0 0 0 0 ψ_h₁.1 ψ_h₁.2.1 ψ_h₁.2.2 =
        -∑ e : Fin 7, hpNonconMesh.mortarL2Inner (Sum.inr e) (fun _ ↦ ![1]) (fun _ ↦ ![1]) := by
      have h1 : ∀ K, twoFieldAuxLocalResidual hpNonconMesh sys 0 0 0 0 ψ_h₁.1 K = 0 := fun K ↦ by
        simp only [twoFieldAuxLocalResidual_eq, twoFieldCellLocal1_def, Pi.zero_apply,
          evalPolyVec_zero, Matrix.mulVec_zero, add_zero, Submodule.coe_zero,
          show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : Fin 2 → ℝ)) = 0 from rfl,
          cellL2Inner_zero_left, Finset.sum_const_zero, neg_zero,
          cellFacetSumMortars_def,
          show (fun _ : hpNonconMesh.mortarGeom _ ↦ (0 : Fin 2 → ℝ)) = 0 from rfl,
          hpNonconMesh.mortarL2Inner_zero_left, sub_zero]
      have h2 : ∀ K, twoFieldSolLocalResidual hpNonconMesh sys T 0 0 0 0 ψ_h₁.2.1 K = 0 :=
        fun K ↦ by
          simp only [twoFieldSolLocalResidual_eq, twoFieldCellLocal2_def, twoFieldHDGFluxU_def,
            Pi.zero_apply, evalPolyVec_zero, Submodule.coe_zero, sub_self, Matrix.mulVec_zero,
            add_zero, show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : Fin 1 → ℝ)) = 0 from rfl,
            cellL2Inner_zero_left, Finset.sum_const_zero, neg_zero,
            cellFacetSumMortars_def,
            show (fun _ : hpNonconMesh.mortarGeom _ ↦ (0 : Fin 1 → ℝ)) = 0 from rfl,
            hpNonconMesh.mortarL2Inner_zero_left]
      have hinl : ∀ e : Fin 3, twoFieldTraceResidual hpNonconMesh sys T ρ gD 0 0 0 0
          ψ_h₁.2.2 (Sum.inl e) = 0 := fun e ↦ by
        simp only [twoFieldTraceResidual_inl_def, twoFieldFacetFlux_def,
          hCn0, Pi.zero_apply, evalPolyVec_zero, Submodule.coe_zero, sub_self, Matrix.mulVec_zero,
          add_zero,
          show (fun _ : hpNonconMesh.mortarGeom (Sum.inl e) ↦ (0 : Fin 1 → ℝ)) = 0 from rfl,
          hpNonconMesh.mortarL2Inner_zero_left, neg_zero]
      have hinr : ∀ e : Fin 7, twoFieldTraceResidual hpNonconMesh sys T ρ gD 0 0 0 0
          ψ_h₁.2.2 (Sum.inr e) =
          -hpNonconMesh.mortarL2Inner (Sum.inr e) (fun _ ↦ ![1]) (fun _ ↦ ![1]) := fun e ↦ by
        have hkind : hpNonconMesh.bdryKind e = .dirichlet := rfl
        have hψ : (ψ_h₁.2.2 (Sum.inr e)).1 = fun _ ↦ ![1] := constTraceSpace_coe _ _ _
        have hg : (fun x : hpNonconMesh.mortarGeom (Sum.inr e) ↦ gD x.1) = fun _ ↦ ![1] :=
          funext fun _ ↦ funext fun i ↦ by fin_cases i; rfl
        simp only [twoFieldTraceResidual_inr_def, hkind, ↓reduceIte, Pi.zero_apply,
          Submodule.coe_zero, hpNonconMesh.mortarL2Inner_zero_left, zero_sub, hψ, hg]
      rw [twoFieldResidual_def, Finset.sum_eq_zero fun K _ ↦ h1 K,
        Finset.sum_eq_zero fun K _ ↦ h2 K, zero_add, zero_add, Fintype.sum_sum_type,
        Finset.sum_eq_zero fun e _ ↦ hinl e, zero_add, Finset.sum_congr rfl fun e _ ↦ hinr e,
        Finset.sum_neg_distrib]
    have hsum0 : ∑ e : Fin 7,
        hpNonconMesh.mortarL2Inner (Sum.inr e) (fun _ ↦ ![1]) (fun _ ↦ ![1]) = 0 := by
      simp only [Prod.fst_zero, Prod.snd_zero, hlit0, neg_zero, hrep, neg_neg] at hlit₁ hex₁
      linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
      hpNonconMesh.mortarL2Inner_self_nonneg (Sum.inr e) (fun _ ↦ ![1])).1 hsum0 (0 : Fin 7)
      (Finset.mem_univ 0)
    have hc := congrFun (constPolyVec_eq_zero_of_mortarL2Inner_eq_zero hpNonconMesh (Sum.inr 0) h0)
      0
    norm_num at hc
  · intro hlit₂
    have hex₂ := twoField_dwr_exact_identity hpNonconMesh sys T ρ 0 0 0 0 hB hC hT hρ
      (fun _ ↦ integrableOn_zero) (fun _ ↦ integrableOn_zero) hgD0 (fun _ _ ↦ integrableOn_zero)
      J₂ hprimal₂ hadj₂ (z_Hh := ψ_h₂) (ψ_h := ψ_h₂)
    have hloc1 : ∀ K, twoFieldAuxLocalResidual hpNonconMesh sys 0 ψ_h₂.1 ψ_h₂.2.1 ψ_h₂.2.2
        ψ_h₂.1 K = 0 := fun K ↦ by
      rw [twoFieldAuxLocalResidual_eq]; simp [ψ_h₂]
    have hloc2 : ∀ K, twoFieldSolLocalResidual hpNonconMesh sys T 0 ψ_h₂.1 ψ_h₂.2.1 ψ_h₂.2.2
        ψ_h₂.2.1 K = 0 := fun K ↦ by
      rw [twoFieldSolLocalResidual_eq]; simp [ψ_h₂]
    have he_inl0 : (ψ_h₂.2.2 (Sum.inl (0 : Fin 3))).1 = fun _ ↦ ![1] := by
      dsimp only [ψ_h₂, eTrace]
      rw [Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (by simp : (Sum.inl (0 : Fin 3) : Fin 3 ⊕ Fin 7) ≠ Sum.inr 0),
        add_zero]
      exact constTraceSpace_coe hpNonconMesh ![1] (Sum.inl 0)
    have he_inr0 : (ψ_h₂.2.2 (Sum.inr (0 : Fin 7))).1 = fun _ ↦ ![1] := by
      dsimp only [ψ_h₂, eTrace]
      rw [Pi.add_apply,
        Pi.single_eq_of_ne (by simp : (Sum.inr (0 : Fin 7) : Fin 3 ⊕ Fin 7) ≠ Sum.inl 0),
        Pi.single_eq_same, zero_add]
      exact constTraceSpace_coe hpNonconMesh ![1] (Sum.inr 0)
    have he_inl_ne : ∀ e : Fin 3, e ≠ 0 → ψ_h₂.2.2 (Sum.inl e) = 0 := fun e hne ↦ by
      have h1 : (Sum.inl e : Fin 3 ⊕ Fin 7) ≠ Sum.inl 0 := fun h ↦ hne (Sum.inl.inj h)
      dsimp only [ψ_h₂, eTrace]
      rw [Pi.add_apply, Pi.single_eq_of_ne h1,
        Pi.single_eq_of_ne (by simp : (Sum.inl e : Fin 3 ⊕ Fin 7) ≠ Sum.inr 0), add_zero]
    have he_inr_ne : ∀ e : Fin 7, e ≠ 0 → ψ_h₂.2.2 (Sum.inr e) = 0 := fun e hne ↦ by
      have h2 : (Sum.inr e : Fin 3 ⊕ Fin 7) ≠ Sum.inr 0 := fun h ↦ hne (Sum.inr.inj h)
      dsimp only [ψ_h₂, eTrace]
      rw [Pi.add_apply,
        Pi.single_eq_of_ne (by simp : (Sum.inr e : Fin 3 ⊕ Fin 7) ≠ Sum.inl 0),
        Pi.single_eq_of_ne h2, zero_add]
    have hfl_inl0 : (fun x : hpNonconMesh.mortarGeom (Sum.inl (0 : Fin 3)) ↦
        twoFieldFacetFlux hpNonconMesh sys T ψ_h₂.1 ψ_h₂.2.1 (hpNonconMesh.intLeftCell 0)
          (hpNonconMesh.intLeftFacet 0) ((ψ_h₂.2.2 (Sum.inl 0)).1 x) x.1 +
        twoFieldFacetFlux hpNonconMesh sys T ψ_h₂.1 ψ_h₂.2.1 (hpNonconMesh.intRightCell 0)
          (hpNonconMesh.intRightFacet 0) ((ψ_h₂.2.2 (Sum.inl 0)).1 x) x.1) =
        fun _ ↦ -![2] := by
      ext x i; fin_cases i
      simp only [twoFieldFacetFlux_def, he_inl0]
      simp [ψ_h₂, hCn0, T]; norm_num
    have hrep : twoFieldResidual hpNonconMesh sys T ρ 0 0 0 0
          ψ_h₂.1 ψ_h₂.2.1 ψ_h₂.2.2 ψ_h₂.1 ψ_h₂.2.1 ψ_h₂.2.2 =
        2 * hpNonconMesh.mortarL2Inner (Sum.inl 0) (fun _ ↦ ![1]) (fun _ ↦ ![1]) +
          hpNonconMesh.mortarL2Inner (Sum.inr 0) (fun _ ↦ ![1]) (fun _ ↦ ![1]) := by
      rw [twoFieldResidual_def, Finset.sum_eq_zero fun K _ ↦ hloc1 K,
        Finset.sum_eq_zero fun K _ ↦ hloc2 K, zero_add, zero_add, Fintype.sum_sum_type,
        Finset.sum_eq_single (0 : Fin 3) (fun e _ hne ↦ by
          rw [twoFieldTraceResidual_inl_def, he_inl_ne e hne, Submodule.coe_zero,
            hpNonconMesh.mortarL2Inner_zero_right, neg_zero]) (by simp),
        Finset.sum_eq_single (0 : Fin 7) (fun e _ hne ↦ by
          have hkind : hpNonconMesh.bdryKind e = .dirichlet := rfl
          simp only [twoFieldTraceResidual_inr_def, hkind, ↓reduceIte, he_inr_ne e hne,
            Submodule.coe_zero, hpNonconMesh.mortarL2Inner_zero_right, sub_zero]) (by simp)]
      have hkind : hpNonconMesh.bdryKind 0 = .dirichlet := rfl
      rw [twoFieldTraceResidual_inl_def, twoFieldTraceResidual_inr_def, hfl_inl0, he_inl0, he_inr0]
      simp only [hkind, ↓reduceIte,
        show (fun x : hpNonconMesh.mortarGeom (Sum.inr (0 : Fin 7)) ↦
          (0 : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ) x.1) = 0 from rfl,
        hpNonconMesh.mortarL2Inner_zero_left, sub_zero,
        show (fun _ : hpNonconMesh.mortarGeom (Sum.inl (0 : Fin 3)) ↦ (-![2] : Fin 1 → ℝ)) =
          (-2 : ℝ) • fun _ ↦ ![1] from by ext _ i; fin_cases i; norm_num,
        hpNonconMesh.mortarL2Inner_smul_left]
      ring
    have hlit_val : twoFieldResidualLiteral hpNonconMesh sys T ρ 0 0
          ψ_h₂.1 ψ_h₂.2.1 ψ_h₂.2.2 ψ_h₂.1 ψ_h₂.2.1 ψ_h₂.2.2 =
        -2 * hpNonconMesh.mortarL2Inner (Sum.inl 0) (fun _ ↦ ![1]) (fun _ ↦ ![1]) := by
      rw [twoFieldResidualLiteral_def, Finset.sum_eq_zero fun K _ ↦ hloc1 K,
        Finset.sum_eq_zero fun K _ ↦ hloc2 K, zero_add, zero_add, Fintype.sum_sum_type,
        Finset.sum_eq_single (0 : Fin 3) (fun e _ hne ↦ by
          rw [twoFieldTraceResidualLiteral_inl_def, he_inl_ne e hne, Submodule.coe_zero,
            hpNonconMesh.mortarL2Inner_zero_right]) (by simp),
        Finset.sum_eq_zero fun e _ ↦ by
          have hkind : hpNonconMesh.bdryKind e = .dirichlet := rfl
          simp only [twoFieldTraceResidualLiteral_inr_def, hkind, ↓reduceIte, normalFluxOp_def,
            hC_sys, smul_zero, Finset.sum_const_zero, Matrix.zero_mulVec]
          exact hpNonconMesh.mortarL2Inner_zero_left _ _,
        add_zero, twoFieldTraceResidualLiteral_inl_def, hfl_inl0, he_inl0,
        show (fun _ : hpNonconMesh.mortarGeom (Sum.inl (0 : Fin 3)) ↦ (-![2] : Fin 1 → ℝ)) =
          (-2 : ℝ) • fun _ ↦ ![1] from by ext _ i; fin_cases i; norm_num,
        hpNonconMesh.mortarL2Inner_smul_left]
    have hsum0 : 4 * hpNonconMesh.mortarL2Inner (Sum.inl 0) (fun _ ↦ ![1]) (fun _ ↦ ![1]) +
        hpNonconMesh.mortarL2Inner (Sum.inr 0) (fun _ ↦ ![1]) (fun _ ↦ ![1]) = 0 := by
      linarith
    have hnn1 := hpNonconMesh.mortarL2Inner_self_nonneg (Sum.inl (0 : Fin 3)) (fun _ ↦ ![1])
    have hnn2 := hpNonconMesh.mortarL2Inner_self_nonneg (Sum.inr (0 : Fin 7)) (fun _ ↦ ![1])
    have h0 : hpNonconMesh.mortarL2Inner (Sum.inl (0 : Fin 3)) (fun _ ↦ ![1]) (fun _ ↦ ![1]) =
        0 := by linarith
    have hc := congrFun (constPolyVec_eq_zero_of_mortarL2Inner_eq_zero hpNonconMesh (Sum.inl 0) h0)
      0
    norm_num at hc

end LiteralErrata

end Papers.arxiv_2304_03690

end
