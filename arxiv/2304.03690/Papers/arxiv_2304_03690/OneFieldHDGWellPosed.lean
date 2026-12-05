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

public import Papers.arxiv_2304_03690.OneFieldHDGBasic

import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# One-Field $hp$-HDG Conservation Laws, Energy Identities, and Well-Posedness

This module establishes local and global discrete conservation laws, exact elementwise and global
energy identities, and finite-dimensional primal and adjoint well-posedness for the one-field
$hp$-nonconforming HDG scheme (`arXiv:2304.03690v1`), proved under standard Lean axioms.

## Main declarations

* `oneField_local_conservation` and `oneField_local_conservation_flux`: local elementwise
  discrete conservation laws (`lem:Fds_one_local_consrv`).
* `oneField_global_conservation` and `oneField_global_conservation_zero`: global discrete
  conservation laws (`lem:Fds_one_global_consrv`, with the repaired boundary-data sign from
  `OneFieldHDGBasic`).
* `oneField_local_energy_eq`, `oneField_local_wellPosed`, and `oneField_local_wellPosed_abs`:
  cellwise energy identity and nondegeneracy/unique solvability of the local solver
  (`lem:Fds_one_hp_localCon`).
* `oneField_global_energy_eq`, `oneField_global_wellPosed`, and
  `oneField_global_wellPosed_of_admissibleBdry`: global energy identity (`eq:Fds_one_hp_globalCon1`)
  and primal/adjoint existence and uniqueness (`theo:Fds_one_hp_globalCon`).

## Source correspondence

Corresponds to `arXiv:2304.03690v1`, Section 3.3.1 (`sec:Fds_one`): `lem:Fds_one_local_consrv`,
`lem:Fds_one_global_consrv`, `lem:Fds_one_hp_localCon`, `theo:Fds_one_hp_globalCon`, and
`eq:Fds_one_hp_globalCon1`.
-/

public section

noncomputable section

open MeasureTheory Module Set TauCeti Matrix
open scoped Matrix.Norms.Elementwise MatrixOrder Topology

namespace Papers.arxiv_2304_03690

/-! ### 1. Local and Global Conservation Laws -/

section Conservation

variable {d m : ℕ} {Cell IntMortar BdryMortar : Type*}

/-- **Local conservation** (`lem:Fds_one_local_consrv`): testing the local equation on cell `K`
with a constant polynomial `constPolyVec d (M.cellDeg K) v` eliminates the spatial derivative
term and yields `(G z_K, v)_K + ⟨F, v⟩_{∂K} = (f_K, v)_K`. -/
theorem oneField_local_conservation [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : OneFieldFriedrichs d (Fin m)}
    {stab : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin m) (Fin m) ℝ}
    {K : Cell} {zK : PolyVec d (M.cellDeg K) m} {zHat : TraceProductSpace M m}
    {f : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hloc : ∀ wK : PolyVec d (M.cellDeg K) m,
      oneFieldLocalLHS M sys stab K zK zHat wK = cellL2Inner (M.cell K) f (evalPolyVec wK))
    (v : Fin m → ℝ) :
    cellL2Inner (M.cell K) (fun x ↦ sys.G x *ᵥ evalPolyVec zK x) (fun _ ↦ v) +
      oneFieldLocalTracePairing M sys stab K zK zHat (constPolyVec d (M.cellDeg K) v) =
      cellL2Inner (M.cell K) f (fun _ ↦ v) := by
  have h := hloc (constPolyVec d (M.cellDeg K) v)
  have hpd : ∀ k : Fin d, partialDeriv k (evalPolyVec (constPolyVec d (M.cellDeg K) v)) = 0 :=
    fun k ↦ by ext x j; simp [partialDeriv_evalPolyVec]
  have hev : evalPolyVec (constPolyVec d (M.cellDeg K) v) = fun _ ↦ v :=
    funext fun x ↦ evalPolyVec_constPolyVec d (M.cellDeg K) v x
  simp_rw [oneFieldLocalLHS_def, hpd, hev] at h
  simpa only [cellL2Inner_zero_right, Finset.sum_const_zero, neg_zero, zero_add] using h

/-- When `sys.G = 0` and `f = 0`, the total numerical flux leaving cell `K` vanishes. -/
theorem oneField_local_conservation_flux [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : OneFieldFriedrichs d (Fin m)}
    {stab : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin m) (Fin m) ℝ}
    {K : Cell} {zK : PolyVec d (M.cellDeg K) m} {zHat : TraceProductSpace M m}
    (hG : sys.G = 0)
    (hloc : ∀ wK : PolyVec d (M.cellDeg K) m,
      oneFieldLocalLHS M sys stab K zK zHat wK = cellL2Inner (M.cell K) 0 (evalPolyVec wK))
    (v : Fin m → ℝ) :
    oneFieldLocalTracePairing M sys stab K zK zHat (constPolyVec d (M.cellDeg K) v) = 0 := by
  have h := oneField_local_conservation hloc v
  have hG0 : (fun x ↦ sys.G x *ᵥ evalPolyVec zK x) = 0 := by ext x i; simp [hG]
  simpa only [hG0, cellL2Inner_zero_left, zero_add] using h

/-- **Global conservation** (`lem:Fds_one_global_consrv`, repaired boundary sign): testing the
global system against constant `(v, v|_{E_h})` cancels all interior mortar jumps and yields
`(G z, v)_{T_h} + ⟨(1 / 2)(A_n + M_bdry) ẑ, v⟩_{E_h^∂} =
(f, v)_{T_h} - ⟨(1 / 2)(A_n - M_bdry) g, v⟩_{E_h^∂}`. -/
theorem oneField_global_conservation [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : OneFieldFriedrichs d (Fin m)}
    {M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (hM_cont : ∀ e, ContinuousOn (M_bdry e) (M.cell (M.bdryCell e)).closedSet)
    {f : Cell → EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hf_int : ∀ K : Cell, IntegrableOn (f K) (M.cell K).openSet)
    {g : EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    (hg_int : ∀ e : BdryMortar, IntegrableOn
      (fun x ↦ ((1 / 2 : ℝ) •
        (normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal (Sum.inr e)) -
          M_bdry e x)) *ᵥ g x)
      (M.bdryGeom e) μHE[d - 1])
    {z : VolumeSpace M m} {zHat : TraceProductSpace M m}
    (hsol : ∀ w : oneFieldPrimalSpace M m,
      oneFieldPrimalBilin M sys M_bdry hC1 hM_cont (z, zHat) w =
        oneFieldPrimalRhs M sys M_bdry f hf_int g hg_int w)
    (v : Fin m → ℝ) :
    meshL2Inner M (fun K x ↦ sys.G x *ᵥ evalPolyVec (z K) x) (fun _ _ ↦ v) +
      ∑ e : BdryMortar, M.mortarL2Inner (Sum.inr e)
        (fun x ↦ ((1 / 2 : ℝ) •
          (normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) +
            M_bdry e x.1)) *ᵥ (zHat (Sum.inr e)).1 x)
        (fun _ ↦ v) =
      meshL2Inner M f (fun _ _ ↦ v) -
        ∑ e : BdryMortar, M.mortarL2Inner (Sum.inr e)
          (fun x ↦ ((1 / 2 : ℝ) •
            (normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) -
              M_bdry e x.1)) *ᵥ g x.1)
          (fun _ ↦ v) := by
  let wC : VolumeSpace M m := fun K ↦ constPolyVec d (M.cellDeg K) v
  let wHatC : TraceProductSpace M m := fun e ↦
    ⟨fun _ ↦ v, (M.mem_traceSpace_iff).2 ⟨constPolyVec d (M.mortarDeg e) v, fun _ ↦ by simp⟩⟩
  have h := hsol (wC, wHatC)
  have hK : ∀ K : Cell, oneFieldLocalLHS M sys (oneFieldAbsStab M sys) K (z K) zHat (wC K) =
      cellL2Inner (M.cell K) (fun x ↦ sys.G x *ᵥ evalPolyVec (z K) x) (fun _ ↦ v) +
      cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
            (oneFieldAbsStab M sys K f x.1) (evalPolyVec (z K) x.1) ((zHat (Sum.inl e)).1 x))
          (fun _ ↦ v))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
            (oneFieldAbsStab M sys K f x.1) (evalPolyVec (z K) x.1) ((zHat (Sum.inr e)).1 x))
          (fun _ ↦ v)) := fun K ↦ by
    have hpd : ∀ k : Fin d, partialDeriv k (evalPolyVec (wC K)) = 0 :=
      fun k ↦ by ext x j; simp [wC, partialDeriv_evalPolyVec]
    have hev : evalPolyVec (wC K) = fun _ ↦ v :=
      funext fun x ↦ evalPolyVec_constPolyVec d (M.cellDeg K) v x
    simp_rw [oneFieldLocalLHS_def, oneFieldLocalTracePairing_def, hpd, hev]
    simp only [cellL2Inner_zero_right, Finset.sum_const_zero, neg_zero, zero_add]
  have hloc : (∑ K : Cell, oneFieldLocalLHS M sys (oneFieldAbsStab M sys) K (z K) zHat (wC K)) =
      meshL2Inner M (fun K x ↦ sys.G x *ᵥ evalPolyVec (z K) x) (fun _ _ ↦ v) +
      (∑ e : IntMortar, oneFieldIntFluxJump M sys z zHat e (wHatC (Sum.inl e))) +
      (∑ e : BdryMortar, oneFieldBdryFlux M sys z zHat e (wHatC (Sum.inr e))) := by
    simp_rw [oneFieldIntFluxJump_def, oneFieldBdryFlux_def]
    rw [Finset.sum_congr rfl fun K _ ↦ hK K, Finset.sum_add_distrib, ← meshL2Inner_def,
      sum_cellFacetSumMortars_eq, ← add_assoc]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun e _ ↦ (mortarL2Inner_add_left_of_int M (Sum.inl e)
      (int_mortar_godunov_trace M (Sum.inl e) (M.intLeftCell e) (M.intLeftFacet e)
        (M.intGeom_subset_left e) (hC1.continuousOn_normalFlux (M.intLeftCell e) (M.intLeftFacet e))
        (continuousOn_oneFieldAbsStab hC1 (M.intLeftCell e) (M.intLeftFacet e))
        (z (M.intLeftCell e)) (zHat (Sum.inl e)) (wHatC (Sum.inl e)))
      (int_mortar_godunov_trace M (Sum.inl e) (M.intRightCell e) (M.intRightFacet e)
        (M.intGeom_subset_right e)
        (hC1.continuousOn_normalFlux (M.intRightCell e) (M.intRightFacet e))
        (continuousOn_oneFieldAbsStab hC1 (M.intRightCell e) (M.intRightFacet e))
        (z (M.intRightCell e)) (zHat (Sum.inl e)) (wHatC (Sum.inl e)))).symm
  simp only [oneFieldPrimalBilin_apply, oneFieldPrimalRhs_apply] at h
  rw [hloc, show (fun K ↦ evalPolyVec (wC K)) = fun _ _ ↦ v from
    funext fun K ↦ funext fun x ↦ evalPolyVec_constPolyVec d (M.cellDeg K) v x] at h
  have : ∀ a b c d e : ℝ, a + b + c - b - c + d = e → a + d = e := fun _ _ _ _ _ h ↦ by linarith
  exact this _ _ _ _ _ h

/-- Specialization of `oneField_global_conservation` when `sys.G = 0`, `f = 0`, and `g = 0`. -/
theorem oneField_global_conservation_zero [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : OneFieldFriedrichs d (Fin m)}
    {M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (hM_cont : ∀ e, ContinuousOn (M_bdry e) (M.cell (M.bdryCell e)).closedSet)
    (hG : sys.G = 0)
    {z : VolumeSpace M m} {zHat : TraceProductSpace M m}
    (hsol : ∀ w : oneFieldPrimalSpace M m,
      oneFieldPrimalBilin M sys M_bdry hC1 hM_cont (z, zHat) w =
        oneFieldPrimalRhs M sys M_bdry 0 (fun _ ↦ integrableOn_zero) 0
          (fun _ ↦ by simp) w)
    (v : Fin m → ℝ) :
    ∑ e : BdryMortar, M.mortarL2Inner (Sum.inr e)
      (fun x ↦ ((1 / 2 : ℝ) •
        (normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) +
          M_bdry e x.1)) *ᵥ (zHat (Sum.inr e)).1 x)
      (fun _ ↦ v) = 0 := by
  have h := oneField_global_conservation (f := 0) (g := 0) hC1 hM_cont
    (fun _ ↦ integrableOn_zero) (fun _ ↦ by simp) hsol v
  have hG0 : (fun K x ↦ sys.G x *ᵥ evalPolyVec (z K) x) = 0 := by ext K x i; simp [hG]
  have hg0 : ∀ e : BdryMortar, (fun x : M.mortarGeom (Sum.inr e) ↦
      ((1 / 2 : ℝ) • (normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) -
        M_bdry e x.1)) *ᵥ (0 : EuclideanSpace ℝ (Fin d) → Fin m → ℝ) x.1) = 0 :=
    fun _ ↦ by ext x i; simp
  simpa only [hG0, hg0, meshL2Inner_zero_left, M.mortarL2Inner_zero_left, Finset.sum_const_zero,
    zero_add, sub_zero] using h

end Conservation

/-! ### 2. Energy Identities and Local/Global Well-Posedness -/

section WellPosedness

variable {d m : ℕ} {Cell IntMortar BdryMortar : Type*}

private lemma matMul_dot_self_eq_half_add_transpose (G : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    (G *ᵥ v) ⬝ᵥ v = (1 / 2 : ℝ) * (((G + Gᵀ) *ᵥ v) ⬝ᵥ v) := by
  have ht : (Gᵀ *ᵥ v) ⬝ᵥ v = (G *ᵥ v) ⬝ᵥ v := by
    rw [dotProduct_comm (Gᵀ *ᵥ v) v, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, dotProduct_comm]
  rw [Matrix.add_mulVec, add_dotProduct, ht]; ring

private lemma isHermitian_normalFlux_on_cell {M : MortarMesh d Cell IntMortar BdryMortar}
    {sys : OneFieldFriedrichs d (Fin m)} (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (K : Cell) (f : Fin (M.cell K).numFacets) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (M.cell K).closedSet) :
    (normalFluxOp (fun k ↦ sys.A k x) ((M.cell K).normal f)).IsHermitian :=
  isHermitian_normalFluxOp (fun k ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact continuousOn_hermitian_of_ae (M.cell K) (hC1.cell_subset K)
      (hC1.continuousOn_comp K k) (sys.A_symm k) x hx) _

private lemma oneField_cell_ibp_and_G_eq [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : OneFieldFriedrichs d (Fin m)}
    (hC1 : IsCellwiseC1On M sys.Ω sys.A) (K : Cell) (zK : PolyVec d (M.cellDeg K) m) :
    -∑ k : Fin d, cellL2Inner (M.cell K)
        (fun x ↦ sys.A k x *ᵥ evalPolyVec zK x) (partialDeriv k (evalPolyVec zK)) +
      cellL2Inner (M.cell K) (fun x ↦ sys.G x *ᵥ evalPolyVec zK x) (evalPolyVec zK) =
      (1 / 2 : ℝ) * cellL2Inner (M.cell K)
        (fun x ↦ (sys.G x + (sys.G x)ᵀ + matDiv sys.A x) *ᵥ evalPolyVec zK x)
        (evalPolyVec zK) -
        (1 / 2 : ℝ) * cellFacetSumMortars M K
          (fun f e ↦ M.mortarL2Inner (Sum.inl e)
            (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) *ᵥ
              evalPolyVec zK x.1)
            (fun x ↦ evalPolyVec zK x.1))
          (fun f e ↦ M.mortarL2Inner (Sum.inr e)
            (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) *ᵥ
              evalPolyVec zK x.1)
            (fun x ↦ evalPolyVec zK x.1)) := by
  obtain ⟨U, hU, hKU, hA_U⟩ := (isCellwiseC1On_iff M sys.Ω sys.A).1 hC1 |>.2 K
  let A_sym : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ :=
    fun k x ↦ (1 / 2 : ℝ) • (sys.A k x + (sys.A k x)ᵀ)
  have hSymm : ∀ k x, (A_sym k x)ᵀ = A_sym k x := fun k x ↦ by
    ext r c; simp [A_sym, Matrix.transpose_apply]; ring
  have hA_sym_U : ∀ k r c, ContDiffOn ℝ 1 (fun x ↦ A_sym k x r c) U := fun k r c ↦ by
    change ContDiffOn ℝ 1 (fun x ↦ (1 / 2 : ℝ) * (sys.A k x r c + sys.A k x c r)) U
    exact ((hA_U k r c).add (hA_U k c r)).const_smul (1 / 2 : ℝ)
  have hA_eq : ∀ k, ∀ x ∈ (M.cell K).closedSet, A_sym k x = sys.A k x := fun k x hx ↦ by
    have hs := continuousOn_hermitian_of_ae (M.cell K) (hC1.cell_subset K)
      (hC1.continuousOn_comp K k) (sys.A_symm k) x hx
    ext r c
    have hrc := congrFun (congrFun hs r) c
    simp only [A_sym, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    rw [Matrix.transpose_apply] at hrc; linarith
  have hibp := cell_ibp_symm_self (M.cell K) hU hKU hA_sym_U hSymm
    ((contDiff_evalPolyVec (n := 1) zK).contDiffOn)
  have hLHS : ∑ k, cellL2Inner (M.cell K) (fun x ↦ A_sym k x *ᵥ evalPolyVec zK x)
        (partialDeriv k (evalPolyVec zK)) =
      ∑ k, cellL2Inner (M.cell K) (fun x ↦ sys.A k x *ᵥ evalPolyVec zK x)
        (partialDeriv k (evalPolyVec zK)) :=
    Finset.sum_congr rfl fun k _ ↦ setIntegral_congr_fun (M.cell K).isOpen_openSet.measurableSet
      fun x hx ↦ by dsimp only; rw [hA_eq k x ((M.cell K).openSet_subset_closedSet hx)]
  have hdiv_int : ∀ k : Fin d, IntegrableOn
      (fun x ↦ (partialDerivMat k (A_sym k) x *ᵥ evalPolyVec zK x) ⬝ᵥ evalPolyVec zK x)
      (M.cell K).openSet := fun k ↦ by
    have hc : ContinuousOn (partialDerivMat k (A_sym k)) (M.cell K).closedSet :=
      continuousOn_pi.2 fun r ↦ continuousOn_pi.2 fun c ↦
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).continuous.comp_continuousOn
          (((hA_sym_U k r c).continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr
            fun x hx ↦ (fderivWithin_of_isOpen hU hx).symm)).mono hKU
    exact (M.cell K).integrableOn_openSet_of_continuousOn <|
      contOn_dot (contOn_matMul hc (contOn_evalPolyVec _ zK)) (contOn_evalPolyVec _ zK)
  have hdiv : ∑ k, cellL2Inner (M.cell K)
        (fun x ↦ partialDerivMat k (A_sym k) x *ᵥ evalPolyVec zK x) (evalPolyVec zK) =
      cellL2Inner (M.cell K) (fun x ↦ matDiv sys.A x *ᵥ evalPolyVec zK x) (evalPolyVec zK) := by
    rw [cellL2Inner_def, show ∑ k, cellL2Inner (M.cell K)
        (fun x ↦ partialDerivMat k (A_sym k) x *ᵥ evalPolyVec zK x) (evalPolyVec zK) =
        ∫ x in (M.cell K).openSet, ∑ k,
          (partialDerivMat k (A_sym k) x *ᵥ evalPolyVec zK x) ⬝ᵥ evalPolyVec zK x from
      (integral_finsetSum _ fun k _ ↦ hdiv_int k).symm]
    refine setIntegral_congr_fun (M.cell K).isOpen_openSet.measurableSet fun x hx ↦ ?_
    rw [← sum_dotProduct, ← Matrix.sum_mulVec, matDiv_def]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext r c
    have hev : (fun y ↦ A_sym k y r c) =ᶠ[𝓝 x] (fun y ↦ sys.A k y r c) :=
      Filter.eventually_of_mem ((M.cell K).isOpen_openSet.mem_nhds hx) fun y hy ↦
        congrFun (congrFun (hA_eq k y ((M.cell K).openSet_subset_closedSet hy)) r) c
    simp only [partialDerivMat_def, partialDeriv_def, matPartialDeriv_apply, hev.fderiv_eq]
  have hfac : ∑ i : Fin (M.cell K).numFacets, ∫ x in (M.cell K).facet i,
        ((∑ k : Fin d, (M.cell K).normal i k • A_sym k x) *ᵥ evalPolyVec zK x) ⬝ᵥ
          evalPolyVec zK x ∂μHE[d - 1] =
      cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) *ᵥ evalPolyVec zK x.1)
          (fun x ↦ evalPolyVec zK x.1))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) *ᵥ evalPolyVec zK x.1)
          (fun x ↦ evalPolyVec zK x.1)) := by
    rw [← cell_facet_l2Inner_eq_sum_mortars M K (hC1.continuousOn_normalFlux K) zK zK]
    refine Finset.sum_congr rfl fun f _ ↦ setIntegral_congr_fun ((M.cell K).measurableSet_facet f)
      fun x hx ↦ by
        rw [normalFluxOp_def]; congr 2
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [hA_eq k x ((M.cell K).facet_subset_closedSet f hx)]
  have hG_eq : cellL2Inner (M.cell K) (fun x ↦ sys.G x *ᵥ evalPolyVec zK x) (evalPolyVec zK) =
      (1 / 2 : ℝ) * cellL2Inner (M.cell K)
        (fun x ↦ (sys.G x + (sys.G x)ᵀ) *ᵥ evalPolyVec zK x) (evalPolyVec zK) := by
    rw [cellL2Inner_def, cellL2Inner_def, ← integral_const_mul]
    exact setIntegral_congr_fun (M.cell K).isOpen_openSet.measurableSet fun x _ ↦
      matMul_dot_self_eq_half_add_transpose (sys.G x) (evalPolyVec zK x)
  have hGt_m : AEStronglyMeasurable (fun x ↦ (sys.G x)ᵀ) (volume.restrict sys.Ω) :=
    (continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j) :
      Continuous (Matrix.transpose : Matrix (Fin m) (Fin m) ℝ →
        Matrix (Fin m) (Fin m) ℝ)).comp_aestronglyMeasurable sys.G_meas
  obtain ⟨CG, hCG⟩ := sys.G_bdd
  have hGt_b : ∃ C, ∀ᵐ x ∂volume.restrict sys.Ω, ‖sys.G x + (sys.G x)ᵀ‖ ≤ C :=
    ⟨CG + CG, by
      filter_upwards [hCG] with x hx
      have hGt : ‖(sys.G x)ᵀ‖ ≤ CG := by simpa only [Matrix.norm_transpose] using hx
      exact (norm_add_le _ _).trans (add_le_add hx hGt)⟩
  have hcomb : cellL2Inner (M.cell K) (fun x ↦ (sys.G x + (sys.G x)ᵀ) *ᵥ evalPolyVec zK x)
        (evalPolyVec zK) +
      cellL2Inner (M.cell K) (fun x ↦ matDiv sys.A x *ᵥ evalPolyVec zK x) (evalPolyVec zK) =
      cellL2Inner (M.cell K) (fun x ↦ (sys.G x + (sys.G x)ᵀ + matDiv sys.A x) *ᵥ evalPolyVec zK x)
        (evalPolyVec zK) := by
    rw [cellL2Inner_def, cellL2Inner_def, cellL2Inner_def,
      ← integral_add
        (integrableOn_matMul_evalPolyVec (M.cell K) (hC1.cell_subset K)
          (M := fun x ↦ sys.G x + (sys.G x)ᵀ) (sys.G_meas.add hGt_m) hGt_b zK zK)
        (integrableOn_matMul_evalPolyVec (M.cell K) (hC1.cell_subset K)
          sys.divA_meas sys.divA_bdd zK zK)]
    exact setIntegral_congr_fun (M.cell K).isOpen_openSet.measurableSet fun x _ ↦ by
      simp only [Matrix.add_mulVec, add_dotProduct]
  rw [hLHS, hdiv, hfac] at hibp
  rw [hibp, hG_eq]
  linarith [hcomb]

/-- **Local energy identity** (`eq:Fds_one_hp_localCon1`): when `ẑ = 0` and `w = z`, the cell
local bilinear form equals `(1 / 2)((G + Gᵀ + div A) z_K, z_K)_K +
⟨((1 / 2) A_n + stab) z_K, z_K⟩_{∂K}`. -/
theorem oneField_local_energy_eq [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : OneFieldFriedrichs d (Fin m)}
    (stab : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin m) (Fin m) ℝ)
    (hC1 : IsCellwiseC1On M sys.Ω sys.A) (K : Cell)
    (hstab_cont : ∀ f, ContinuousOn (stab K f) (M.cell K).closedSet)
    (zK : PolyVec d (M.cellDeg K) m) :
    oneFieldLocalLHS M sys stab K zK 0 zK =
      (1 / 2 : ℝ) * cellL2Inner (M.cell K)
        (fun x ↦ (sys.G x + (sys.G x)ᵀ + matDiv sys.A x) *ᵥ evalPolyVec zK x)
        (evalPolyVec zK) +
        cellFacetSumMortars M K
          (fun f e ↦ M.mortarL2Inner (Sum.inl e)
            (fun x ↦ ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) +
              stab K f x.1) *ᵥ evalPolyVec zK x.1)
            (fun x ↦ evalPolyVec zK x.1))
          (fun f e ↦ M.mortarL2Inner (Sum.inr e)
            (fun x ↦ ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) +
              stab K f x.1) *ᵥ evalPolyVec zK x.1)
            (fun x ↦ evalPolyVec zK x.1)) := by
  rw [oneFieldLocalLHS_def, oneField_cell_ibp_and_G_eq hC1 K zK, oneFieldLocalTracePairing_def]
  have htr : cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
            (stab K f x.1) (evalPolyVec zK x.1) (0 : Fin m → ℝ))
          (fun x ↦ evalPolyVec zK x.1))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
            (stab K f x.1) (evalPolyVec zK x.1) (0 : Fin m → ℝ))
          (fun x ↦ evalPolyVec zK x.1)) -
      (1 / 2 : ℝ) * cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) *ᵥ evalPolyVec zK x.1)
          (fun x ↦ evalPolyVec zK x.1))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) *ᵥ evalPolyVec zK x.1)
          (fun x ↦ evalPolyVec zK x.1)) =
      cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) +
            stab K f x.1) *ᵥ evalPolyVec zK x.1)
          (fun x ↦ evalPolyVec zK x.1))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) +
            stab K f x.1) *ᵥ evalPolyVec zK x.1)
          (fun x ↦ evalPolyVec zK x.1)) := by
    rw [cellFacetSumMortars_smul, ← cellFacetSumMortars_sub]
    refine cellFacetSumMortars_eq_of_mortar M K
      (fun f (e : IntMortar ⊕ BdryMortar) ↦
        M.mortarL2Inner e
          (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
            (stab K f x.1) (evalPolyVec zK x.1) (0 : Fin m → ℝ))
          (fun x ↦ evalPolyVec zK x.1) -
        (1 / 2 : ℝ) * M.mortarL2Inner e
          (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) *ᵥ evalPolyVec zK x.1)
          (fun x ↦ evalPolyVec zK x.1))
      (fun f (e : IntMortar ⊕ BdryMortar) ↦ M.mortarL2Inner e
        (fun x ↦ ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) +
          stab K f x.1) *ᵥ evalPolyVec zK x.1)
        (fun x ↦ evalPolyVec zK x.1))
      fun f e hsub ↦ ?_
    have hi₁ := int_mortar_dot_cont M e K f hsub
      (contOn_matMul (hC1.continuousOn_normalFlux K f) (contOn_evalPolyVec _ zK))
      (contOn_evalPolyVec _ zK)
    have hi₂ := int_mortar_dot_cont M e K f hsub
      (contOn_matMul (hstab_cont f) (contOn_evalPolyVec _ zK)) (contOn_evalPolyVec _ zK)
    simp only [oneFieldGodunovFlux_zero_trace, Matrix.add_mulVec, Matrix.smul_mulVec,
      MortarMesh.mortarL2Inner_def, add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [integral_add hi₁ hi₂, integral_add (hi₁.const_mul _) hi₂, integral_const_mul]
    ring
  have hz0 : ∀ e : IntMortar ⊕ BdryMortar, ∀ x : M.mortarGeom e,
      ((0 : TraceProductSpace M m) e).1 x = 0 := fun _ _ ↦ rfl
  simp only [hz0]
  linarith [htr]

/-- **Well-posedness of the local solver** (`lem:Fds_one_hp_localCon`): under `IsCellwiseC1On`,
full coercivity `(A.4)`, and `IsQuadNonneg ((1 / 2) • A_n + stab)`, the local bilinear form
`oneFieldLocalBilin` on cell `K` is nondegenerate and yields a unique solution `z_K` for every
trace `ẑ` and right-hand side `rhs`. -/
theorem oneField_local_wellPosed [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : OneFieldFriedrichs d (Fin m)}
    (stab : ∀ K : Cell, Fin (M.cell K).numFacets → EuclideanSpace ℝ (Fin d) →
      Matrix (Fin m) (Fin m) ℝ)
    (hC1 : IsCellwiseC1On M sys.Ω sys.A) (hcoerc : IsFullyCoercive sys) (K : Cell)
    (hstab_cont : ∀ f, ContinuousOn (stab K f) (M.cell K).closedSet)
    (hstab_nn : ∀ f, ∀ x ∈ (M.cell K).closedSet, IsQuadNonneg
      ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x) ((M.cell K).normal f) + stab K f x)) :
    let B := oneFieldLocalBilin M sys stab K (hC1.cell_subset K) (hC1.continuousOn_comp K)
      hstab_cont
    B.Nondegenerate ∧
      (∀ (zHat : TraceProductSpace M m) (rhs : Module.Dual ℝ (PolyVec d (M.cellDeg K) m)),
        ∃! zK : PolyVec d (M.cellDeg K) m,
          ∀ wK : PolyVec d (M.cellDeg K) m, oneFieldLocalLHS M sys stab K zK zHat wK = rhs wK) ∧
      (∀ rhs : Module.Dual ℝ (PolyVec d (M.cellDeg K) m),
        ∃! ψ : PolyVec d (M.cellDeg K) m, ∀ δz : PolyVec d (M.cellDeg K) m, B δz ψ = rhs δz) := by
  have := finiteDimensional_polyVec d (M.cellDeg K) m
  let B := oneFieldLocalBilin M sys stab K (hC1.cell_subset K) (hC1.continuousOn_comp K) hstab_cont
  have hker : ∀ zK : PolyVec d (M.cellDeg K) m, (∀ wK, B zK wK = 0) → zK = 0 := by
    intro zK hzK
    have heq := hzK zK
    simp only [B, oneFieldLocalBilin_apply] at heq
    rw [oneField_local_energy_eq stab hC1 K hstab_cont zK] at heq
    have hbdry_nn : 0 ≤ cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) +
            stab K f x.1) *ᵥ evalPolyVec zK x.1) (fun x ↦ evalPolyVec zK x.1))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) +
            stab K f x.1) *ᵥ evalPolyVec zK x.1) (fun x ↦ evalPolyVec zK x.1)) := by
      rw [cellFacetSumMortars_def]
      exact Finset.sum_nonneg fun f _ ↦ add_nonneg
        (Finset.sum_nonneg fun e he ↦ integral_nonneg fun x ↦ by
          dsimp only; rw [dotProduct_comm]
          exact hstab_nn f x.1 ((M.cell K).facet_subset_closedSet f
            (M.intGeom_subset_of_mem_facetIntMortars he x.2)) _)
        (Finset.sum_nonneg fun e he ↦ integral_nonneg fun x ↦ by
          dsimp only; rw [dotProduct_comm]
          exact hstab_nn f x.1 ((M.cell K).facet_subset_closedSet f
            (M.bdryGeom_subset_of_mem_facetBdryMortars he x.2)) _)
    obtain ⟨μ₀, hμ₀, hlow⟩ := hcoerc
    have hlow_K : ∀ᵐ x ∂volume.restrict (M.cell K).openSet, ∀ v : Fin m → ℝ,
        2 * μ₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((sys.G x + (sys.G x)ᵀ + matDiv sys.A x) *ᵥ v) :=
      hlow.filter_mono (ae_mono (Measure.restrict_mono (hC1.cell_subset K) le_rfl))
    have hGt_m : AEStronglyMeasurable (fun x ↦ (sys.G x)ᵀ) (volume.restrict sys.Ω) :=
      (continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j) :
        Continuous (Matrix.transpose : Matrix (Fin m) (Fin m) ℝ →
          Matrix (Fin m) (Fin m) ℝ)).comp_aestronglyMeasurable sys.G_meas
    obtain ⟨CG, hCG⟩ := sys.G_bdd; obtain ⟨CA, hCA⟩ := sys.divA_bdd
    have hint : IntegrableOn (fun x ↦
        ((sys.G x + (sys.G x)ᵀ + matDiv sys.A x) *ᵥ evalPolyVec zK x) ⬝ᵥ evalPolyVec zK x)
        (M.cell K).openSet :=
      integrableOn_matMul_evalPolyVec (M.cell K) (hC1.cell_subset K)
        ((sys.G_meas.add hGt_m).add sys.divA_meas)
        ⟨CG + CG + CA, by
          filter_upwards [hCG, hCA] with x hxG hxA
          have hGt : ‖(sys.G x)ᵀ‖ ≤ CG := by simpa only [Matrix.norm_transpose] using hxG
          exact (norm_add_le _ _).trans
            (add_le_add ((norm_add_le _ _).trans (add_le_add hxG hGt)) hxA)⟩ zK zK
    exact eq_zero_on_cell_of_ae_lowerBound (M.cell K) (by linarith) hlow_K zK hint (by linarith)
  have hwp := existsUnique_primal_and_adjoint_of_ker_eq_zero hker
  refine ⟨bilinForm_nondegenerate_of_separatingLeft hker, ?_, hwp.2⟩
  intro zHat rhs
  let rhsT : Module.Dual ℝ (PolyVec d (M.cellDeg K) m) :=
    { toFun := fun wK ↦ cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ stab K f x.1 *ᵥ (zHat (Sum.inl e)).1 x) (fun x ↦ evalPolyVec wK x.1))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ stab K f x.1 *ᵥ (zHat (Sum.inr e)).1 x) (fun x ↦ evalPolyVec wK x.1))
      map_add' := fun w₁ w₂ ↦ by
        rw [← cellFacetSumMortars_add]
        refine cellFacetSumMortars_eq_of_mortar M K
          (fun f (e : IntMortar ⊕ BdryMortar) ↦ M.mortarL2Inner e
            (fun x ↦ stab K f x.1 *ᵥ (zHat e).1 x) (fun x ↦ evalPolyVec (w₁ + w₂) x.1))
          (fun f (e : IntMortar ⊕ BdryMortar) ↦
            M.mortarL2Inner e (fun x ↦ stab K f x.1 *ᵥ (zHat e).1 x) (fun x ↦ evalPolyVec w₁ x.1) +
            M.mortarL2Inner e (fun x ↦ stab K f x.1 *ᵥ (zHat e).1 x) (fun x ↦ evalPolyVec w₂ x.1))
          fun f e hsub ↦ ?_
        simp only [MortarMesh.mortarL2Inner_def, evalPolyVec_add, Pi.add_apply, dotProduct_add]
        exact integral_add
          (int_mortar_matMul_trace_cont M e K f hsub (hstab_cont f) (zHat e)
            (contOn_evalPolyVec _ w₁))
          (int_mortar_matMul_trace_cont M e K f hsub (hstab_cont f) (zHat e)
            (contOn_evalPolyVec _ w₂))
      map_smul' := fun c w ↦ by
        simp only [cellFacetSumMortars_def, MortarMesh.mortarL2Inner_def, evalPolyVec_smul,
          Pi.smul_apply, dotProduct_smul, RingHom.id_apply, smul_eq_mul, integral_const_mul,
          ← Finset.mul_sum, ← mul_add] }
  have hsplit : ∀ zK wK, oneFieldLocalLHS M sys stab K zK zHat wK = B zK wK - rhsT wK := by
    intro zK wK
    have htr : oneFieldLocalTracePairing M sys stab K zK zHat wK =
        oneFieldLocalTracePairing M sys stab K zK 0 wK - rhsT wK := by
      rw [oneFieldLocalTracePairing_def, oneFieldLocalTracePairing_def]
      dsimp only [rhsT, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← cellFacetSumMortars_sub]
      refine cellFacetSumMortars_eq_of_mortar M K
        (fun f (e : IntMortar ⊕ BdryMortar) ↦ M.mortarL2Inner e
          (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
            (stab K f x.1) (evalPolyVec zK x.1) ((zHat e).1 x))
          (fun x ↦ evalPolyVec wK x.1))
        (fun f (e : IntMortar ⊕ BdryMortar) ↦
          M.mortarL2Inner e
            (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
              (stab K f x.1) (evalPolyVec zK x.1) (((0 : TraceProductSpace M m) e).1 x))
            (fun x ↦ evalPolyVec wK x.1) -
          M.mortarL2Inner e
            (fun x ↦ stab K f x.1 *ᵥ (zHat e).1 x) (fun x ↦ evalPolyVec wK x.1))
        fun f e hsub ↦ ?_
      have h0 := int_mortar_godunov M e K f hsub (hC1.continuousOn_normalFlux K f) (hstab_cont f)
        zK 0 (contOn_evalPolyVec _ wK)
      have ht := int_mortar_matMul_trace_cont M e K f hsub (hstab_cont f) (zHat e)
        (contOn_evalPolyVec _ wK)
      rw [MortarMesh.mortarL2Inner_def, MortarMesh.mortarL2Inner_def,
        MortarMesh.mortarL2Inner_def]
      simp_rw [Pi.zero_apply]
      rw [← integral_sub h0 ht]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [oneFieldGodunovFlux_def, Submodule.coe_zero, Pi.zero_apply, sub_zero,
        Matrix.mulVec_sub, ← add_sub_assoc, sub_dotProduct]
    simp only [B, oneFieldLocalBilin_apply, oneFieldLocalLHS_def]
    linarith [htr]
  obtain ⟨zK₀, hzK₀, huniq⟩ := hwp.1 (rhs + rhsT)
  refine ⟨zK₀, fun wK ↦ ?_, fun zK hzK ↦ huniq zK fun wK ↦ ?_⟩
  · have := hzK₀ wK; simp only [LinearMap.add_apply] at this; linarith [hsplit zK₀ wK]
  · simp only [LinearMap.add_apply]; linarith [hsplit zK wK, hzK wK]

/-- Specialization of `oneField_local_wellPosed` to `stab = oneFieldAbsStab M sys`. -/
theorem oneField_local_wellPosed_abs [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : OneFieldFriedrichs d (Fin m)}
    (hC1 : IsCellwiseC1On M sys.Ω sys.A) (hcoerc : IsFullyCoercive sys) (K : Cell) :
    let B := oneFieldLocalBilin M sys (oneFieldAbsStab M sys) K (hC1.cell_subset K)
      (hC1.continuousOn_comp K) (continuousOn_oneFieldAbsStab hC1 K)
    B.Nondegenerate ∧
      (∀ (zHat : TraceProductSpace M m) (rhs : Module.Dual ℝ (PolyVec d (M.cellDeg K) m)),
        ∃! zK : PolyVec d (M.cellDeg K) m, ∀ wK : PolyVec d (M.cellDeg K) m,
          oneFieldLocalLHS M sys (oneFieldAbsStab M sys) K zK zHat wK = rhs wK) ∧
      (∀ rhs : Module.Dual ℝ (PolyVec d (M.cellDeg K) m),
        ∃! ψ : PolyVec d (M.cellDeg K) m, ∀ δz : PolyVec d (M.cellDeg K) m, B δz ψ = rhs δz) :=
  oneField_local_wellPosed (oneFieldAbsStab M sys) hC1 hcoerc K
    (continuousOn_oneFieldAbsStab hC1 K) fun f x hx ↦
    IsQuadNonneg.of_posSemidef <| by
      simpa only [oneFieldAbsStab_def] using
        posSemidef_half_add_abs (isHermitian_normalFlux_on_cell hC1 K f hx)

private lemma godunov_energy_ptwise {A_n T_n : Matrix (Fin m) (Fin m) ℝ}
    (hSymm : A_nᵀ = A_n) (v vHat : Fin m → ℝ) :
    -(1 / 2 : ℝ) * ((A_n *ᵥ v) ⬝ᵥ v) + (oneFieldGodunovFlux A_n T_n v vHat) ⬝ᵥ (v - vHat) =
      (((1 / 2 : ℝ) • A_n + T_n) *ᵥ (v - vHat)) ⬝ᵥ (v - vHat) -
        (1 / 2 : ℝ) * ((A_n *ᵥ vHat) ⬝ᵥ vHat) := by
  have hsym : (A_n *ᵥ vHat) ⬝ᵥ v = (A_n *ᵥ v) ⬝ᵥ vHat := by
    rw [dotProduct_comm (A_n *ᵥ vHat) v, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hSymm, dotProduct_comm]
  simp only [oneFieldGodunovFlux_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub,
    add_dotProduct, sub_dotProduct, dotProduct_sub, smul_dotProduct, smul_eq_mul]
  linarith

/-- **Global energy identity** (`eq:Fds_one_hp_globalCon1`): for every `(z, ẑ)` in
`oneFieldPrimalSpace M m`, `oneFieldPrimalBilin (z, ẑ) (z, ẑ)` equals
`(1 / 2)((G + Gᵀ + div A) z, z)_{T_h} + (1 / 2) ∑_{e : Bdry} ⟨M_bdry ẑ_e, ẑ_e⟩_e +
∑_{K, f, e ⊂ f} ⟨((1 / 2) A_n + |A_n|)(z_K - ẑ_e), z_K - ẑ_e⟩_e`. -/
theorem oneField_global_energy_eq [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : OneFieldFriedrichs d (Fin m)}
    {M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hC1 : IsCellwiseC1On M sys.Ω sys.A)
    (hM_cont : ∀ e, ContinuousOn (M_bdry e) (M.cell (M.bdryCell e)).closedSet)
    (z : VolumeSpace M m) (zHat : TraceProductSpace M m) :
    oneFieldPrimalBilin M sys M_bdry hC1 hM_cont (z, zHat) (z, zHat) =
      (1 / 2 : ℝ) * meshL2Inner M
        (fun K x ↦ (sys.G x + (sys.G x)ᵀ + matDiv sys.A x) *ᵥ evalPolyVec (z K) x)
        (fun K ↦ evalPolyVec (z K)) +
      (1 / 2 : ℝ) * ∑ e : BdryMortar,
        M.mortarL2Inner (Sum.inr e) (fun x ↦ M_bdry e x.1 *ᵥ (zHat (Sum.inr e)).1 x)
          (zHat (Sum.inr e)).1 +
      ∑ K : Cell, cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) +
            oneFieldAbsStab M sys K f x.1) *ᵥ
              (evalPolyVec (z K) x.1 - (zHat (Sum.inl e)).1 x))
          (fun x ↦ evalPolyVec (z K) x.1 - (zHat (Sum.inl e)).1 x))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) +
            oneFieldAbsStab M sys K f x.1) *ᵥ
              (evalPolyVec (z K) x.1 - (zHat (Sum.inr e)).1 x))
          (fun x ↦ evalPolyVec (z K) x.1 - (zHat (Sum.inr e)).1 x)) := by
  have hibp_sum : (∑ K : Cell,
      (-∑ k : Fin d, cellL2Inner (M.cell K)
        (fun x ↦ sys.A k x *ᵥ evalPolyVec (z K) x) (partialDeriv k (evalPolyVec (z K))) +
      cellL2Inner (M.cell K) (fun x ↦ sys.G x *ᵥ evalPolyVec (z K) x) (evalPolyVec (z K)))) =
      (1 / 2 : ℝ) * meshL2Inner M
        (fun K x ↦ (sys.G x + (sys.G x)ᵀ + matDiv sys.A x) *ᵥ evalPolyVec (z K) x)
        (fun K ↦ evalPolyVec (z K)) -
      (1 / 2 : ℝ) * ∑ K : Cell, cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) *ᵥ
            evalPolyVec (z K) x.1)
          (fun x ↦ evalPolyVec (z K) x.1))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) *ᵥ
            evalPolyVec (z K) x.1)
          (fun x ↦ evalPolyVec (z K) x.1)) := by
    rw [Finset.sum_congr rfl fun K _ ↦ oneField_cell_ibp_and_G_eq hC1 K (z K),
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, meshL2Inner_def]
  have hFlux_regroup :
      (∑ e : IntMortar, oneFieldIntFluxJump M sys z zHat e (zHat (Sum.inl e))) +
      (∑ e : BdryMortar, oneFieldBdryFlux M sys z zHat e (zHat (Sum.inr e))) =
      ∑ K : Cell, cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
            (oneFieldAbsStab M sys K f x.1) (evalPolyVec (z K) x.1) ((zHat (Sum.inl e)).1 x))
          (zHat (Sum.inl e)).1)
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
            (oneFieldAbsStab M sys K f x.1) (evalPolyVec (z K) x.1) ((zHat (Sum.inr e)).1 x))
          (zHat (Sum.inr e)).1) := by
    simp_rw [oneFieldIntFluxJump_def, oneFieldBdryFlux_def]
    rw [sum_cellFacetSumMortars_eq]; congr 1
    refine Finset.sum_congr rfl fun e _ ↦ mortarL2Inner_add_left_of_int M (Sum.inl e)
      (int_mortar_godunov_trace M (Sum.inl e) (M.intLeftCell e) (M.intLeftFacet e)
        (M.intGeom_subset_left e) (hC1.continuousOn_normalFlux (M.intLeftCell e) (M.intLeftFacet e))
        (continuousOn_oneFieldAbsStab hC1 (M.intLeftCell e) (M.intLeftFacet e))
        (z (M.intLeftCell e)) (zHat (Sum.inl e)) (zHat (Sum.inl e)))
      (int_mortar_godunov_trace M (Sum.inl e) (M.intRightCell e) (M.intRightFacet e)
        (M.intGeom_subset_right e)
        (hC1.continuousOn_normalFlux (M.intRightCell e) (M.intRightFacet e))
        (continuousOn_oneFieldAbsStab hC1 (M.intRightCell e) (M.intRightFacet e))
        (z (M.intRightCell e)) (zHat (Sum.inl e)) (zHat (Sum.inl e)))
  have hAn_hat : ∑ K : Cell, cellFacetSumMortars M K
      (fun f e ↦ M.mortarL2Inner (Sum.inl e)
        (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) *ᵥ (zHat (Sum.inl e)).1 x)
        (zHat (Sum.inl e)).1)
      (fun f e ↦ M.mortarL2Inner (Sum.inr e)
        (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) *ᵥ (zHat (Sum.inr e)).1 x)
        (zHat (Sum.inr e)).1) =
      ∑ e : BdryMortar, M.mortarL2Inner (Sum.inr e)
        (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) *ᵥ
          (zHat (Sum.inr e)).1 x) (zHat (Sum.inr e)).1 := by
    rw [sum_cellFacetSumMortars_eq]
    have h0 : ∀ e : IntMortar, M.mortarL2Inner (Sum.inl e)
          (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1)
            ((M.cell (M.intLeftCell e)).normal (M.intLeftFacet e)) *ᵥ (zHat (Sum.inl e)).1 x)
          (zHat (Sum.inl e)).1 +
        M.mortarL2Inner (Sum.inl e)
          (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1)
            ((M.cell (M.intRightCell e)).normal (M.intRightFacet e)) *ᵥ (zHat (Sum.inl e)).1 x)
          (zHat (Sum.inl e)).1 = 0 := fun e ↦ by
      have hneg : (fun x : M.mortarGeom (Sum.inl e) ↦ normalFluxOp (fun k ↦ sys.A k x.1)
            ((M.cell (M.intRightCell e)).normal (M.intRightFacet e)) *ᵥ (zHat (Sum.inl e)).1 x) =
          -(fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1)
            ((M.cell (M.intLeftCell e)).normal (M.intLeftFacet e)) *ᵥ (zHat (Sum.inl e)).1 x) := by
        funext x
        change normalFluxOp _ _ *ᵥ _ = -(normalFluxOp _ _ *ᵥ _)
        rw [M.intNormal_opp e, WithLp.ofLp_neg, normalFluxOp_neg, Matrix.neg_mulVec]
      rw [hneg, mortarL2Inner_neg_left, add_neg_cancel]
    rw [Finset.sum_congr rfl fun e _ ↦ h0 e, Finset.sum_const_zero, zero_add]; rfl
  have hBdry : -(1 / 2 : ℝ) * ∑ e : BdryMortar, M.mortarL2Inner (Sum.inr e)
        (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) *ᵥ
          (zHat (Sum.inr e)).1 x) (zHat (Sum.inr e)).1 +
      ∑ e : BdryMortar, M.mortarL2Inner (Sum.inr e)
        (fun x ↦ ((1 / 2 : ℝ) •
          (normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) + M_bdry e x.1)) *ᵥ
          (zHat (Sum.inr e)).1 x) (zHat (Sum.inr e)).1 =
      (1 / 2 : ℝ) * ∑ e : BdryMortar, M.mortarL2Inner (Sum.inr e)
        (fun x ↦ M_bdry e x.1 *ᵥ (zHat (Sum.inr e)).1 x) (zHat (Sum.inr e)).1 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hi₁ := int_mortar_matMul_trace M (Sum.inr e) (M.bdryCell e) (M.bdryFacet e)
      (M.bdryGeom_subset e)
      (A := fun x ↦ (1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal (Sum.inr e)))
      ((hC1.continuousOn_normalFlux (M.bdryCell e) (M.bdryFacet e)).const_smul (1 / 2 : ℝ))
      (zHat (Sum.inr e)) (zHat (Sum.inr e))
    have hi₂ := int_mortar_matMul_trace M (Sum.inr e) (M.bdryCell e) (M.bdryFacet e)
      (M.bdryGeom_subset e) (A := fun x ↦ (1 / 2 : ℝ) • M_bdry e x)
      ((hM_cont e).const_smul (1 / 2 : ℝ))
      (zHat (Sum.inr e)) (zHat (Sum.inr e))
    have hs : M.mortarL2Inner (Sum.inr e)
        (fun x ↦ ((1 / 2 : ℝ) • (normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) +
          M_bdry e x.1)) *ᵥ (zHat (Sum.inr e)).1 x) (zHat (Sum.inr e)).1 =
        (1 / 2 : ℝ) * M.mortarL2Inner (Sum.inr e)
          (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1) (M.mortarNormal (Sum.inr e)) *ᵥ
            (zHat (Sum.inr e)).1 x) (zHat (Sum.inr e)).1 +
        (1 / 2 : ℝ) * M.mortarL2Inner (Sum.inr e)
          (fun x ↦ M_bdry e x.1 *ᵥ (zHat (Sum.inr e)).1 x) (zHat (Sum.inr e)).1 := by
      rw [MortarMesh.mortarL2Inner_def,
        show (fun x : M.mortarGeom (Sum.inr e) ↦ (((1 / 2 : ℝ) • (normalFluxOp (fun k ↦ sys.A k x.1)
          (M.mortarNormal (Sum.inr e)) + M_bdry e x.1)) *ᵥ (zHat (Sum.inr e)).1 x) ⬝ᵥ
          (zHat (Sum.inr e)).1 x) =
          fun x ↦ (((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x.1)
            (M.mortarNormal (Sum.inr e))) *ᵥ (zHat (Sum.inr e)).1 x) ⬝ᵥ (zHat (Sum.inr e)).1 x +
            (((1 / 2 : ℝ) • M_bdry e x.1) *ᵥ (zHat (Sum.inr e)).1 x) ⬝ᵥ (zHat (Sum.inr e)).1 x
          from by ext x; simp only [smul_add, Matrix.add_mulVec, add_dotProduct],
        integral_add hi₁ hi₂]
      simp only [Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul, integral_const_mul,
        MortarMesh.mortarL2Inner_def]
    linarith [hs]
  have hfacet : ∀ K : Cell,
      oneFieldLocalTracePairing M sys (oneFieldAbsStab M sys) K (z K) zHat (z K) -
      cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
            (oneFieldAbsStab M sys K f x.1) (evalPolyVec (z K) x.1) ((zHat (Sum.inl e)).1 x))
          (zHat (Sum.inl e)).1)
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
            (oneFieldAbsStab M sys K f x.1) (evalPolyVec (z K) x.1) ((zHat (Sum.inr e)).1 x))
          (zHat (Sum.inr e)).1) -
      (1 / 2 : ℝ) * cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) *ᵥ
            evalPolyVec (z K) x.1)
          (fun x ↦ evalPolyVec (z K) x.1))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) *ᵥ
            evalPolyVec (z K) x.1)
          (fun x ↦ evalPolyVec (z K) x.1)) =
      cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) +
            oneFieldAbsStab M sys K f x.1) *ᵥ (evalPolyVec (z K) x.1 - (zHat (Sum.inl e)).1 x))
          (fun x ↦ evalPolyVec (z K) x.1 - (zHat (Sum.inl e)).1 x))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) +
            oneFieldAbsStab M sys K f x.1) *ᵥ (evalPolyVec (z K) x.1 - (zHat (Sum.inr e)).1 x))
          (fun x ↦ evalPolyVec (z K) x.1 - (zHat (Sum.inr e)).1 x)) -
      (1 / 2 : ℝ) * cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) *ᵥ
            (zHat (Sum.inl e)).1 x)
          (zHat (Sum.inl e)).1)
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) *ᵥ
            (zHat (Sum.inr e)).1 x)
          (zHat (Sum.inr e)).1) := fun K ↦ by
    rw [oneFieldLocalTracePairing_def, cellFacetSumMortars_smul, cellFacetSumMortars_smul,
      ← cellFacetSumMortars_sub, ← cellFacetSumMortars_sub, ← cellFacetSumMortars_sub]
    refine cellFacetSumMortars_eq_of_mortar M K
      (fun f (e : IntMortar ⊕ BdryMortar) ↦
        M.mortarL2Inner e
          (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
            (oneFieldAbsStab M sys K f x.1) (evalPolyVec (z K) x.1) ((zHat e).1 x))
          (fun x ↦ evalPolyVec (z K) x.1) -
        M.mortarL2Inner e
          (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
            (oneFieldAbsStab M sys K f x.1) (evalPolyVec (z K) x.1) ((zHat e).1 x))
          (zHat e).1 -
        (1 / 2 : ℝ) * M.mortarL2Inner e
          (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) *ᵥ
            evalPolyVec (z K) x.1)
          (fun x ↦ evalPolyVec (z K) x.1))
      (fun f (e : IntMortar ⊕ BdryMortar) ↦
        M.mortarL2Inner e
          (fun x ↦ ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) +
            oneFieldAbsStab M sys K f x.1) *ᵥ (evalPolyVec (z K) x.1 - (zHat e).1 x))
          (fun x ↦ evalPolyVec (z K) x.1 - (zHat e).1 x) -
        (1 / 2 : ℝ) * M.mortarL2Inner e
          (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) *ᵥ (zHat e).1 x)
          (zHat e).1)
      fun f e hsub ↦ ?_
    have hzK := contOn_evalPolyVec (M.cell K).closedSet (z K)
    have hAn := hC1.continuousOn_normalFlux K f
    have hSt := continuousOn_oneFieldAbsStab hC1 K f
    have hi₁ := int_mortar_dot_cont M e K f hsub (contOn_matMul hAn hzK) hzK
    have hi₂ := int_mortar_godunov M e K f hsub hAn hSt (z K) (zHat e) hzK
    have hi₃ := int_mortar_godunov_trace M e K f hsub hAn hSt (z K) (zHat e) (zHat e)
    have hi₂₃ : Integrable (fun x : M.mortarGeom e ↦
        oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
          (oneFieldAbsStab M sys K f x.1) (evalPolyVec (z K) x.1) ((zHat e).1 x) ⬝ᵥ
          evalPolyVec (z K) x.1 -
        oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
          (oneFieldAbsStab M sys K f x.1) (evalPolyVec (z K) x.1) ((zHat e).1 x) ⬝ᵥ
          (zHat e).1 x) (μHE[d - 1].comap Subtype.val) := hi₂.sub hi₃
    obtain ⟨pz, hpz⟩ := (M.mem_traceSpace_iff).1 (zHat e).2
    have hdiff := hzK.sub (contOn_evalPolyVec _ pz)
    have hi₄ : Integrable (fun x : M.mortarGeom e ↦
        (((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) +
          oneFieldAbsStab M sys K f x.1) *ᵥ (evalPolyVec (z K) x.1 - (zHat e).1 x)) ⬝ᵥ
          (evalPolyVec (z K) x.1 - (zHat e).1 x)) (μHE[d - 1].comap Subtype.val) :=
      (int_mortar_dot_cont M e K f hsub
        (contOn_matMul ((hAn.const_smul (1 / 2 : ℝ)).add hSt) hdiff) hdiff).congr
        (ae_of_all _ fun x ↦ by
          dsimp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]; rw [hpz x])
    have hi₅ := int_mortar_matMul_trace M e K f hsub hAn (zHat e) (zHat e)
    simp only [MortarMesh.mortarL2Inner_def, ← integral_const_mul]
    rw [← integral_sub hi₂ hi₃, ← integral_sub hi₂₃ (hi₁.const_mul (1 / 2 : ℝ)),
      ← integral_sub hi₄ (hi₅.const_mul (1 / 2 : ℝ))]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hsym : (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))ᵀ =
        normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) := by
      simpa [Matrix.IsHermitian] using
        isHermitian_normalFlux_on_cell hC1 K f ((M.cell K).facet_subset_closedSet f (hsub x.2))
    have hpt := godunov_energy_ptwise (T_n := oneFieldAbsStab M sys K f x.1) hsym
      (evalPolyVec (z K) x.1) ((zHat e).1 x)
    simp only [dotProduct_sub] at hpt ⊢
    linarith
  have hfacet_sum :
      (∑ K : Cell, oneFieldLocalTracePairing M sys (oneFieldAbsStab M sys) K (z K) zHat (z K)) -
      (∑ K : Cell, cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
            (oneFieldAbsStab M sys K f x.1) (evalPolyVec (z K) x.1) ((zHat (Sum.inl e)).1 x))
          (zHat (Sum.inl e)).1)
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ oneFieldGodunovFlux (normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f))
            (oneFieldAbsStab M sys K f x.1) (evalPolyVec (z K) x.1) ((zHat (Sum.inr e)).1 x))
          (zHat (Sum.inr e)).1)) -
      (1 / 2 : ℝ) * ∑ K : Cell, cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) *ᵥ
            evalPolyVec (z K) x.1)
          (fun x ↦ evalPolyVec (z K) x.1))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) *ᵥ
            evalPolyVec (z K) x.1)
          (fun x ↦ evalPolyVec (z K) x.1)) =
      (∑ K : Cell, cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) +
            oneFieldAbsStab M sys K f x.1) *ᵥ (evalPolyVec (z K) x.1 - (zHat (Sum.inl e)).1 x))
          (fun x ↦ evalPolyVec (z K) x.1 - (zHat (Sum.inl e)).1 x))
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) +
            oneFieldAbsStab M sys K f x.1) *ᵥ (evalPolyVec (z K) x.1 - (zHat (Sum.inr e)).1 x))
          (fun x ↦ evalPolyVec (z K) x.1 - (zHat (Sum.inr e)).1 x))) -
      (1 / 2 : ℝ) * ∑ K : Cell, cellFacetSumMortars M K
        (fun f e ↦ M.mortarL2Inner (Sum.inl e)
          (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) *ᵥ
            (zHat (Sum.inl e)).1 x)
          (zHat (Sum.inl e)).1)
        (fun f e ↦ M.mortarL2Inner (Sum.inr e)
          (fun x ↦ normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) *ᵥ
            (zHat (Sum.inr e)).1 x)
          (zHat (Sum.inr e)).1) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun K _ ↦ hfacet K
  rw [oneFieldPrimalBilin_apply]
  have hsum_loc : (∑ K : Cell, oneFieldLocalLHS M sys (oneFieldAbsStab M sys) K (z K) zHat (z K)) =
      (∑ K : Cell, (-∑ k : Fin d, cellL2Inner (M.cell K)
          (fun x ↦ sys.A k x *ᵥ evalPolyVec (z K) x) (partialDeriv k (evalPolyVec (z K))) +
        cellL2Inner (M.cell K) (fun x ↦ sys.G x *ᵥ evalPolyVec (z K) x) (evalPolyVec (z K)))) +
      ∑ K : Cell, oneFieldLocalTracePairing M sys (oneFieldAbsStab M sys) K (z K) zHat (z K) := by
    simp only [oneFieldLocalLHS_def, Finset.sum_add_distrib]
  rw [hsum_loc, hibp_sum]
  linarith [hFlux_regroup, hfacet_sum, hAn_hat, hBdry]

/-- **Well-posedness of the global one-field $hp$-HDG scheme** (`theo:Fds_one_hp_globalCon`):
under `IsCellwiseC1On`, full coercivity `(A.4)`, boundary quadratic nonnegativity `(M1)`, and
`Null(A_n) = {0}` on every mortar, both the primal problem and the adjoint problem admit unique
solutions for every right-hand side functional. -/
theorem oneField_global_wellPosed [Fintype Cell] [Fintype IntMortar] [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : OneFieldFriedrichs d (Fin m)}
    {M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hC1 : IsCellwiseC1On M sys.Ω sys.A) (hcoerc : IsFullyCoercive sys)
    (hM_cont : ∀ e, ContinuousOn (M_bdry e) (M.cell (M.bdryCell e)).closedSet)
    (hM_nn : ∀ e : BdryMortar, ∀ x ∈ M.bdryGeom e, IsQuadNonneg (M_bdry e x))
    (hker_An : ∀ e : IntMortar ⊕ BdryMortar, ∀ x ∈ M.mortarGeom e, ∀ v : Fin m → ℝ,
      normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal e) *ᵥ v = 0 → v = 0) :
    (∀ rhs : Module.Dual ℝ (oneFieldPrimalSpace M m),
      ∃! sol : oneFieldPrimalSpace M m, ∀ test : oneFieldPrimalSpace M m,
        oneFieldPrimalBilin M sys M_bdry hC1 hM_cont sol test = rhs test) ∧
      (∀ rhs : Module.Dual ℝ (oneFieldPrimalSpace M m),
        ∃! ψ : oneFieldPrimalSpace M m, ∀ δz : oneFieldPrimalSpace M m,
          oneFieldPrimalBilin M sys M_bdry hC1 hM_cont δz ψ = rhs δz) := by
  have := finiteDimensional_oneFieldPrimalSpace M (m := m)
  refine existsUnique_primal_and_adjoint_of_ker_eq_zero fun ⟨z, zHat⟩ hsol ↦ ?_
  have heq := hsol (z, zHat)
  rw [oneField_global_energy_eq hC1 hM_cont z zHat] at heq
  have hpsd : ∀ K f, ∀ x ∈ (M.cell K).closedSet,
      ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x) ((M.cell K).normal f) +
        oneFieldAbsStab M sys K f x).PosSemidef := fun K f x hx ↦ by
    simpa only [oneFieldAbsStab_def] using
      posSemidef_half_add_abs (isHermitian_normalFlux_on_cell hC1 K f hx)
  obtain ⟨μ₀, hμ₀, hlow⟩ := hcoerc
  have hco := oneField_coercivity_integral hC1.cell_subset hlow z
  have hmn := meshL2Inner_self_nonneg M (fun K ↦ evalPolyVec (z K))
  have hbdry_nn : 0 ≤ (1 / 2 : ℝ) * ∑ e : BdryMortar, M.mortarL2Inner (Sum.inr e)
      (fun x ↦ M_bdry e x.1 *ᵥ (zHat (Sum.inr e)).1 x) (zHat (Sum.inr e)).1 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ ↦ integral_nonneg fun x ↦ by
      dsimp only; rw [dotProduct_comm]; exact hM_nn e x.1 x.2 _)
  have hjmp_term_nn : ∀ K f,
      (∀ e ∈ M.facetIntMortars K f, 0 ≤ M.mortarL2Inner (Sum.inl e)
        (fun x ↦ ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) +
           oneFieldAbsStab M sys K f x.1) *ᵥ (evalPolyVec (z K) x.1 - (zHat (Sum.inl e)).1 x))
        (fun x ↦ evalPolyVec (z K) x.1 - (zHat (Sum.inl e)).1 x)) ∧
      (∀ e ∈ M.facetBdryMortars K f, 0 ≤ M.mortarL2Inner (Sum.inr e)
        (fun x ↦ ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) +
          oneFieldAbsStab M sys K f x.1) *ᵥ (evalPolyVec (z K) x.1 - (zHat (Sum.inr e)).1 x))
        (fun x ↦ evalPolyVec (z K) x.1 - (zHat (Sum.inr e)).1 x)) := fun K f ↦
    ⟨fun e he ↦ integral_nonneg fun x ↦ by
      dsimp only; rw [dotProduct_comm]
      exact IsQuadNonneg.of_posSemidef (hpsd K f x.1 ((M.cell K).facet_subset_closedSet f
        (M.intGeom_subset_of_mem_facetIntMortars he x.2))) _,
    fun e he ↦ integral_nonneg fun x ↦ by
      dsimp only; rw [dotProduct_comm]
      exact IsQuadNonneg.of_posSemidef (hpsd K f x.1 ((M.cell K).facet_subset_closedSet f
        (M.bdryGeom_subset_of_mem_facetBdryMortars he x.2))) _⟩
  have hjmp_nn : 0 ≤ ∑ K : Cell, cellFacetSumMortars M K
      (fun f e ↦ M.mortarL2Inner (Sum.inl e)
        (fun x ↦ ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) +
          oneFieldAbsStab M sys K f x.1) *ᵥ (evalPolyVec (z K) x.1 - (zHat (Sum.inl e)).1 x))
        (fun x ↦ evalPolyVec (z K) x.1 - (zHat (Sum.inl e)).1 x))
      (fun f e ↦ M.mortarL2Inner (Sum.inr e)
        (fun x ↦ ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) +
          oneFieldAbsStab M sys K f x.1) *ᵥ (evalPolyVec (z K) x.1 - (zHat (Sum.inr e)).1 x))
        (fun x ↦ evalPolyVec (z K) x.1 - (zHat (Sum.inr e)).1 x)) :=
    Finset.sum_nonneg fun K _ ↦ by
      rw [cellFacetSumMortars_def]
      exact Finset.sum_nonneg fun f _ ↦ add_nonneg
        (Finset.sum_nonneg (hjmp_term_nn K f).1) (Finset.sum_nonneg (hjmp_term_nn K f).2)
  have hz0 : z = 0 := (meshL2Inner_evalPolyVec_self_eq_zero_iff M z).mp (by nlinarith)
  have hjmp0 : ∑ K : Cell, cellFacetSumMortars M K
      (fun f e ↦ M.mortarL2Inner (Sum.inl e)
        (fun x ↦ ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) +
          oneFieldAbsStab M sys K f x.1) *ᵥ (evalPolyVec (z K) x.1 - (zHat (Sum.inl e)).1 x))
        (fun x ↦ evalPolyVec (z K) x.1 - (zHat (Sum.inl e)).1 x))
      (fun f e ↦ M.mortarL2Inner (Sum.inr e)
        (fun x ↦ ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) +
          oneFieldAbsStab M sys K f x.1) *ᵥ (evalPolyVec (z K) x.1 - (zHat (Sum.inr e)).1 x))
        (fun x ↦ evalPolyVec (z K) x.1 - (zHat (Sum.inr e)).1 x)) = 0 := by
    nlinarith [hjmp_nn, hbdry_nn, hco, hmn, hμ₀, heq]
  have hcell_0 : ∀ K f,
      (∀ e ∈ M.facetIntMortars K f, M.mortarL2Inner (Sum.inl e)
        (fun x ↦ ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) +
          oneFieldAbsStab M sys K f x.1) *ᵥ (evalPolyVec (z K) x.1 - (zHat (Sum.inl e)).1 x))
        (fun x ↦ evalPolyVec (z K) x.1 - (zHat (Sum.inl e)).1 x) = 0) ∧
      (∀ e ∈ M.facetBdryMortars K f, M.mortarL2Inner (Sum.inr e)
        (fun x ↦ ((1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x.1) ((M.cell K).normal f) +
          oneFieldAbsStab M sys K f x.1) *ᵥ (evalPolyVec (z K) x.1 - (zHat (Sum.inr e)).1 x))
        (fun x ↦ evalPolyVec (z K) x.1 - (zHat (Sum.inr e)).1 x) = 0) := by
    have hK0 := (Finset.sum_eq_zero_iff_of_nonneg fun K _ ↦ by
      rw [cellFacetSumMortars_def]
      exact Finset.sum_nonneg fun f _ ↦ add_nonneg
        (Finset.sum_nonneg (hjmp_term_nn K f).1)
        (Finset.sum_nonneg (hjmp_term_nn K f).2)).1 hjmp0
    intro K f
    have hK0' := hK0 K (Finset.mem_univ K)
    rw [cellFacetSumMortars_def] at hK0'
    have hf0 := (Finset.sum_eq_zero_iff_of_nonneg fun f' _ ↦ add_nonneg
      (Finset.sum_nonneg (hjmp_term_nn K f').1)
      (Finset.sum_nonneg (hjmp_term_nn K f').2)).1 hK0' f (Finset.mem_univ f)
    have hadd0 := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg (hjmp_term_nn K f).1)
      (Finset.sum_nonneg (hjmp_term_nn K f).2)).1 hf0
    exact ⟨(Finset.sum_eq_zero_iff_of_nonneg (hjmp_term_nn K f).1).1 hadd0.1,
      (Finset.sum_eq_zero_iff_of_nonneg (hjmp_term_nn K f).2).1 hadd0.2⟩
  have hzHat0 : zHat = 0 := by
    ext e_sum : 1
    let K := M.mortarCell e_sum; let f := M.mortarFacet e_sum
    let P : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ := fun x ↦
      (1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x) ((M.cell K).normal f) +
        oneFieldAbsStab M sys K f x
    have hP_pos : ∀ x ∈ M.mortarGeom e_sum, ∀ v : Fin m → ℝ, v ⬝ᵥ (P x *ᵥ v) = 0 → v = 0 := by
      intro x hx v hv
      have hmn_eq : M.mortarNormal e_sum = (M.cell K).normal f := rfl
      have hpd : (P x).PosDef := by
        rw [show P x = (1 / 2 : ℝ) • normalFluxOp (fun k ↦ sys.A k x) ((M.cell K).normal f) +
          CFC.abs (normalFluxOp (fun k ↦ sys.A k x) ((M.cell K).normal f)) from by
          simp only [P, oneFieldAbsStab_def]]
        exact posDef_half_add_abs_of_ker_eq_bot
          (isHermitian_normalFlux_on_cell hC1 K f
            ((M.cell K).facet_subset_closedSet f (M.mortarGeom_subset e_sum hx)))
          (hmn_eq ▸ hker_An e_sum x hx)
      by_contra hne
      have hlt := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hne
      simp only [star_trivial] at hlt; linarith
    have hzero : M.mortarL2Inner e_sum (fun x ↦ P x.1 *ᵥ (zHat e_sum).1 x) (zHat e_sum).1 = 0 := by
      have hm : M.mortarL2Inner e_sum (fun x ↦ P x.1 *ᵥ -(zHat e_sum).1 x) (-(zHat e_sum).1) =
          M.mortarL2Inner e_sum (fun x ↦ P x.1 *ᵥ (zHat e_sum).1 x) (zHat e_sum).1 := by
        rw [show (fun x : M.mortarGeom e_sum ↦ P x.1 *ᵥ -(zHat e_sum).1 x) =
            -(fun x ↦ P x.1 *ᵥ (zHat e_sum).1 x) from by ext x i; simp [Matrix.mulVec_neg],
          mortarL2Inner_neg_left, mortarL2Inner_neg_right, neg_neg]
      rw [← hm]
      cases e_sum with
      | inl e =>
          have h := (hcell_0 (M.intLeftCell e) (M.intLeftFacet e)).1 e
            (M.mem_facetIntMortars_left e)
          simp only [hz0, Pi.zero_apply, evalPolyVec_zero, zero_sub] at h
          exact h
      | inr e =>
          have h := (hcell_0 (M.bdryCell e) (M.bdryFacet e)).2 e
            (M.mem_facetBdryMortars_self e)
          simp only [hz0, Pi.zero_apply, evalPolyVec_zero, zero_sub] at h
          exact h
    exact eq_zero_on_mortar_of_continuous_quadPos M e_sum P (M.cell K).isCompact_closedSet
      ((M.mortarGeom_subset e_sum).trans ((M.cell K).facet_subset_closedSet f))
      (((hC1.continuousOn_normalFlux K f).const_smul (1 / 2 : ℝ)).add
        (continuousOn_oneFieldAbsStab hC1 K f))
      (fun x hx ↦ IsQuadNonneg.of_posSemidef (hpsd K f x ((M.cell K).facet_subset_closedSet f
        (M.mortarGeom_subset e_sum hx))))
      hP_pos (zHat e_sum) hzero
  exact Prod.ext hz0 hzHat0

/-- Specialization of `oneField_global_wellPosed` when `M_bdry` satisfies `IsAdmissibleBdryOp`
(`(M1)–(M2)`). -/
theorem oneField_global_wellPosed_of_admissibleBdry [Fintype Cell] [Fintype IntMortar]
    [Fintype BdryMortar]
    {M : MortarMesh d Cell IntMortar BdryMortar} {sys : OneFieldFriedrichs d (Fin m)}
    {M_bdry : BdryMortar → EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin m) ℝ}
    (hC1 : IsCellwiseC1On M sys.Ω sys.A) (hcoerc : IsFullyCoercive sys)
    (hM_cont : ∀ e, ContinuousOn (M_bdry e) (M.cell (M.bdryCell e)).closedSet)
    (hAdm : ∀ e : BdryMortar, ∀ x ∈ M.bdryGeom e,
      IsAdmissibleBdryOp (normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal (Sum.inr e)))
        (M_bdry e x))
    (hker_An : ∀ e : IntMortar ⊕ BdryMortar, ∀ x ∈ M.mortarGeom e, ∀ v : Fin m → ℝ,
      normalFluxOp (fun k ↦ sys.A k x) (M.mortarNormal e) *ᵥ v = 0 → v = 0) :
    (∀ rhs : Module.Dual ℝ (oneFieldPrimalSpace M m),
      ∃! sol : oneFieldPrimalSpace M m, ∀ test : oneFieldPrimalSpace M m,
        oneFieldPrimalBilin M sys M_bdry hC1 hM_cont sol test = rhs test) ∧
      (∀ rhs : Module.Dual ℝ (oneFieldPrimalSpace M m),
        ∃! ψ : oneFieldPrimalSpace M m, ∀ δz : oneFieldPrimalSpace M m,
          oneFieldPrimalBilin M sys M_bdry hC1 hM_cont δz ψ = rhs δz) :=
  oneField_global_wellPosed hC1 hcoerc hM_cont (fun e x hx ↦ (hAdm e x hx).1) hker_An

end WellPosedness

end Papers.arxiv_2304_03690
