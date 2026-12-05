/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Migorski, JC. Yao, SD. Zeng, "A class of
   elliptic quasi-variational-hemivariational inequalities with applications", arXiv:2309.04609,
   https://arxiv.org/abs/2309.04609, DOI: https://doi.org/10.1016/j.cam.2022.114871. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import Papers.arxiv_2309_04609.QuasiVariational

import PaperLib.Analysis.PolyhedralSteklovRegularity.TraceCompactness
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier

/-!
# Applications to Interior and Boundary-Interior Semipermeability Models

Formalization under standard Lean axioms of Section 5 of *A Class of
Elliptic Quasi--Variational--Hemivariational Inequalities with Applications*
(`main.tex`, `arXiv:2309.04609v1`):

1. **Mixed-Dirichlet Hilbert space `SemipermeabilitySpace`**:
   the closed subspace `V = {v ∈ H¹(Ω) | v = 0 on Γ₁}` equipped with the gradient inner product
   `⟪u, v⟫_V = ⟪∇u, ∇v⟫_{L²(Ω; ℝ^d)}`, completeness via the scalar mixed-Dirichlet Poincaré
   inequality, compact interior embedding `semiInclL : V →L[ℝ] L²(Ω)`, and compact boundary trace
   `semiTraceL : V →L[ℝ] L²(∂Ω, σ_∂)`.
2. **Nonlinear divergence-form elliptic operator `semiEllipticOp`**:
   boundedness, `α_a`-strong monotonicity, hemicontinuity, and pseudomonotonicity under
   `(\ref{functiona})`.
3. **Convex integral functionals**:
   convexity and norm-continuity of `w ↦ ∫_Γ k(x, w(x)) dμ` on `L²(μ)`.
   Clarke nonsmooth integral functionals, `Theorem 3`,
   `Example` (lines 1672–1688), and `Theorem 4` are formalized in
   `Papers.arxiv_2309_04609.SemipermeabilityModels`.

## Main declarations

* `Papers.arxiv_2309_04609.SemipermeabilitySpace`, `Papers.arxiv_2309_04609.semiToW1pL`,
  `Papers.arxiv_2309_04609.semiInclL`, `Papers.arxiv_2309_04609.semiTraceL`,
  `Papers.arxiv_2309_04609.isCompactOperator_semiInclL`,
  `Papers.arxiv_2309_04609.isCompactOperator_semiTraceL`.
* `Papers.arxiv_2309_04609.semiEllipticOp`,
  `Papers.arxiv_2309_04609.semiEllipticOp_isStronglyMonotoneDualOp`,
  `Papers.arxiv_2309_04609.semiEllipticOp_isPseudomonotoneDualOp`.
* `Papers.arxiv_2309_04609.convIntegralFunctional`,
  `Papers.arxiv_2309_04609.convexOn_convIntegralFunctional`,
  `Papers.arxiv_2309_04609.continuous_convIntegralFunctional`.

## Source correspondence

* `main.tex` (`arXiv:2309.04609v1`), Section 5 (`\label{section5}`, `(\ref{functiona})`,
  `(\ref{functiong})`, lines 1375–1514).

## Formalization Notes

* In `arXiv:2309.04609v1` (`main.tex`, Section 5, line 1595), the
  strong monotonicity constant of `A` is written as the growth constant `m_a`;
  `semiEllipticOp_isStronglyMonotoneDualOp` uses the strong monotonicity constant `α_a > 0` from
  `(\ref{functiona})(d)` (line 1461), matching `(\ref{semi_smallness})`
  (`README.md#formalization-notes` §3).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal InnerProductSpace Distributions

namespace Papers.arxiv_2309_04609

/-! ### Section 1: Mixed-Dirichlet Hilbert Space `V` and Compact Embeddings -/

section MixedSpace

/-- The mixed-Dirichlet Sobolev space `V = {v ∈ H¹(Ω) | v = 0 on Γ₁}` (`\label{spaceV}`,
line 1421) on a connected bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`) with `σ_∂(Γ₁) > 0`. -/
@[ext]
structure SemipermeabilitySpace {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ₁ : Set (EuclideanSpace ℝ (Fin d)))
    (hΓ₁ : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁) where
  /-- Underlying `H¹(Ω)` Sobolev element. -/
  toW1p : TauCeti.W1p volume Ω 2
  /-- Vanishing trace on the Dirichlet part `Γ₁`. -/
  mem_sub : toW1p ∈ TauCeti.PDE.scalarMixedDirichletSubmodule hd hΩ Γ₁

variable {d : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
  {hΓ₁ : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁}

instance instAddCommGroupSemipermeabilitySpace :
    AddCommGroup (SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁) :=
  fast_instance%
    { zero := ⟨0, Submodule.zero_mem _⟩
      add := fun u v ↦ ⟨u.toW1p + v.toW1p, Submodule.add_mem _ u.mem_sub v.mem_sub⟩
      neg := fun u ↦ ⟨-u.toW1p, Submodule.neg_mem _ u.mem_sub⟩
      sub := fun u v ↦ ⟨u.toW1p - v.toW1p, Submodule.sub_mem _ u.mem_sub v.mem_sub⟩
      nsmul := fun n u ↦ ⟨n • u.toW1p, nsmul_mem u.mem_sub n⟩
      zsmul := fun z u ↦ ⟨z • u.toW1p, zsmul_mem u.mem_sub z⟩
      add_assoc := fun u v w ↦ SemipermeabilitySpace.ext (add_assoc u.toW1p v.toW1p w.toW1p)
      zero_add := fun u ↦ SemipermeabilitySpace.ext (zero_add u.toW1p)
      add_zero := fun u ↦ SemipermeabilitySpace.ext (add_zero u.toW1p)
      nsmul_zero := fun u ↦ SemipermeabilitySpace.ext (zero_nsmul u.toW1p)
      nsmul_succ := fun n u ↦ SemipermeabilitySpace.ext (succ_nsmul u.toW1p n)
      zsmul_zero' := fun u ↦ SemipermeabilitySpace.ext (zero_zsmul u.toW1p)
      zsmul_succ' := fun n u ↦ SemipermeabilitySpace.ext (by
        change ((n + 1 : ℕ) : ℤ) • u.toW1p = (n : ℤ) • u.toW1p + u.toW1p
        push_cast
        rw [add_zsmul, one_zsmul])
      zsmul_neg' := fun n u ↦ SemipermeabilitySpace.ext (by
        change Int.negSucc n • u.toW1p = -(((n + 1 : ℕ) : ℤ) • u.toW1p)
        rw [Int.negSucc_eq, neg_zsmul]
        push_cast
        rfl)
      neg_add_cancel := fun u ↦ SemipermeabilitySpace.ext (neg_add_cancel u.toW1p)
      add_comm := fun u v ↦ SemipermeabilitySpace.ext (add_comm u.toW1p v.toW1p)
      sub_eq_add_neg := fun u v ↦ SemipermeabilitySpace.ext (sub_eq_add_neg u.toW1p v.toW1p) }

instance instModuleSemipermeabilitySpace :
    Module ℝ (SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁) :=
  fast_instance%
    { smul := fun c u ↦ ⟨c • u.toW1p, Submodule.smul_mem _ c u.mem_sub⟩
      one_smul := fun u ↦ SemipermeabilitySpace.ext (one_smul ℝ u.toW1p)
      mul_smul := fun a b u ↦ SemipermeabilitySpace.ext (mul_smul a b u.toW1p)
      smul_zero := fun a ↦ SemipermeabilitySpace.ext (smul_zero a)
      smul_add := fun a u v ↦ SemipermeabilitySpace.ext (smul_add a u.toW1p v.toW1p)
      add_smul := fun a b u ↦ SemipermeabilitySpace.ext (add_smul a b u.toW1p)
      zero_smul := fun u ↦ SemipermeabilitySpace.ext (zero_smul ℝ u.toW1p) }

/-- Real inner product space core on `SemipermeabilitySpace` induced by the `L²(Ω; ℝ^d)` gradient
inner product. -/
abbrev semiInnerCore :
    InnerProductSpace.Core ℝ (SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁) where
  inner u v := ⟪TauCeti.W1p.gradient u.toW1p, TauCeti.W1p.gradient v.toW1p⟫_ℝ
  conj_inner_symm u v := by simp [real_inner_comm]
  re_inner_nonneg u := by simp
  add_left u v w := by
    change ⟪TauCeti.W1p.gradient (u.toW1p + v.toW1p), TauCeti.W1p.gradient w.toW1p⟫_ℝ = _
    simp [inner_add_left]
  smul_left u v c := by
    simp only [RCLike.conj_to_real]
    change ⟪TauCeti.W1p.gradient (c • u.toW1p), TauCeti.W1p.gradient v.toW1p⟫_ℝ = _
    rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply, real_inner_smul_left]
  definite u hu := by
    obtain ⟨C, hC, hpoinc⟩ := TauCeti.PDE.exists_poincare_scalarMixedDirichlet hd hΩ hconn hΓ₁
    have hgrad0 : ‖TauCeti.W1p.gradient u.toW1p‖ ^ 2 = 0 := by
      simpa [real_inner_self_eq_norm_sq] using hu
    have hle : C * ‖u.toW1p‖ ^ 2 ≤ 0 := (hpoinc u.toW1p u.mem_sub).trans_eq hgrad0
    have hnonneg : 0 ≤ C * ‖u.toW1p‖ ^ 2 := mul_nonneg hC.le (sq_nonneg _)
    have hsq0 : ‖u.toW1p‖ ^ 2 = 0 :=
      (mul_eq_zero.1 (le_antisymm hle hnonneg)).resolve_left hC.ne'
    have hw0 : u.toW1p = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
    exact SemipermeabilitySpace.ext hw0

instance instNormedAddCommGroupSemipermeabilitySpace :
    NormedAddCommGroup (SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := semiInnerCore)

instance instInnerProductSpaceSemipermeabilitySpace :
    InnerProductSpace ℝ (SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁) :=
  fast_instance% InnerProductSpace.ofCore semiInnerCore.toCore

@[simp]
theorem inner_semipermeabilitySpace_eq (u v : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁) :
    ⟪u, v⟫_ℝ = ⟪TauCeti.W1p.gradient u.toW1p, TauCeti.W1p.gradient v.toW1p⟫_ℝ := by rfl

@[simp]
theorem norm_semipermeabilitySpace_eq (u : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁) :
    ‖u‖ = ‖TauCeti.W1p.gradient u.toW1p‖ := by
  refine (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg (TauCeti.W1p.gradient u.toW1p))).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_semipermeabilitySpace_eq]

/-- Bounded linear inclusion `V →L[ℝ] H¹(Ω)` via the scalar mixed-Dirichlet Poincaré inequality. -/
def semiToW1pL :
    SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁ →L[ℝ] TauCeti.W1p volume Ω 2 :=
  let hP := TauCeti.PDE.exists_poincare_scalarMixedDirichlet hd hΩ hconn hΓ₁
  LinearMap.mkContinuous
    { toFun := fun u : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁ ↦ u.toW1p
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (1 / Real.sqrt hP.choose) fun u ↦ by
      obtain ⟨hC, hpoinc⟩ := hP.choose_spec
      have hsq : ‖u.toW1p‖ ^ 2 ≤ ((1 / Real.sqrt hP.choose) * ‖u‖) ^ 2 := by
        rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hC.le, norm_semipermeabilitySpace_eq,
          inv_mul_eq_div, le_div_iff₀ hC, mul_comm]
        exact hpoinc u.toW1p u.mem_sub
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

@[simp]
theorem semiToW1pL_apply (u : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁) :
    semiToW1pL u = u.toW1p := by rfl

instance instCompleteSpaceSemipermeabilitySpace :
    CompleteSpace (SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy_w : CauchySeq fun n ↦ (u n).toW1p :=
    (semiToW1pL (hd := hd) (hΩ := hΩ) (hconn := hconn)
      (Γ₁ := Γ₁) (hΓ₁ := hΓ₁)).uniformContinuous.comp_cauchySeq hu
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy_w
  have hw_mem : w ∈ TauCeti.PDE.scalarMixedDirichletSubmodule hd hΩ Γ₁ :=
    (TauCeti.PDE.isClosed_scalarMixedDirichletSubmodule hd hΩ Γ₁).isSeqClosed
      (fun n ↦ (u n).mem_sub) hw
  refine ⟨⟨w, hw_mem⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hgrad_lim : Tendsto (fun n ↦ ‖TauCeti.W1p.gradient ((u n).toW1p - w)‖) atTop (𝓝 0) := by
    have hcont : Continuous (fun z : TauCeti.W1p volume Ω 2 ↦ ‖TauCeti.W1p.gradientL (z - w)‖) :=
      (TauCeti.W1p.gradientL.continuous.comp (continuous_id.sub (continuous_const (y := w)))).norm
    exact (by simpa only [Function.comp_def, TauCeti.W1p.gradientL_apply, sub_self, map_zero,
      norm_zero] using (hcont.tendsto w).comp hw :
      Tendsto (fun n ↦ ‖TauCeti.W1p.gradient ((u n).toW1p - w)‖) atTop (𝓝 0))
  have hw_eq : ∀ n : ℕ, (u n - ⟨w, hw_mem⟩).toW1p = (u n).toW1p - w := fun _ ↦ rfl
  simpa only [norm_semipermeabilitySpace_eq, hw_eq] using hgrad_lim

/-- Compact canonical embedding `i : V →L[ℝ] L²(Ω)` (`line 1429`). -/
def semiInclL :
    SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁ →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (TauCeti.W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).comp semiToW1pL

theorem isCompactOperator_semiInclL :
    IsCompactOperator
      (semiInclL (hd := hd) (hΩ := hΩ) (hconn := hconn) (Γ₁ := Γ₁) (hΓ₁ := hΓ₁)) :=
  (TauCeti.PDE.isCompactOperator_w1pValueL_of_isBoundedLipschitzDomain hd hΩ).comp_clm _

/-- Compact boundary trace operator `γ : V →L[ℝ] L²(∂Ω, σ_∂)` (`line 1428`). -/
def semiTraceL :
    SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁ →L[ℝ]
      Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (TauCeti.PDE.frontierTraceEuclidL hd hΩ).comp semiToW1pL

theorem isCompactOperator_semiTraceL :
    IsCompactOperator
      (semiTraceL (hd := hd) (hΩ := hΩ) (hconn := hconn) (Γ₁ := Γ₁) (hΓ₁ := hΓ₁)) := by
  have htr : IsCompactOperator (TauCeti.PDE.frontierTraceEuclidL hd hΩ) := by
    let e_lin := TauCeti.PDE.euclideanSplitEquiv hd
    let e := e_lin.toAffineIsometryEquiv
    let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
      ⟨e_lin '' (Ω : Set (EuclideanSpace ℝ (Fin d))), e_lin.toHomeomorph.isOpenMap _ Ω.isOpen⟩
    have hpre_lin : (Ω : Set (EuclideanSpace ℝ (Fin d))) = e_lin ⁻¹' (Ω' : Set _) :=
      (e_lin.injective.preimage_image _).symm
    have hpre : (Ω : Set (EuclideanSpace ℝ (Fin d))) = e ⁻¹' (Ω' : Set _) := hpre_lin
    have hpre' : (Ω' : Set _) = e.symm ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      e.toEquiv.image_eq_preimage_symm _
    have hmp : MeasurePreserving e_lin
        (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
        ((μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
          Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
          (frontier (Ω' : Set _))) := by
      have hmp_all : MeasurePreserving e_lin
          (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
          (μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
            Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := by
        refine ⟨e_lin.continuous.measurable, ?_⟩
        ext s hs
        rw [Measure.map_apply e_lin.continuous.measurable hs, finrank_euclideanSpace_fin]
        have hpre_s : e_lin ⁻¹' s = e_lin.symm '' s := by
          ext x
          exact ⟨fun hx ↦ ⟨e_lin x, hx, e_lin.symm_apply_apply x⟩,
            fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, Set.mem_preimage, e_lin.apply_symm_apply]; exact hy⟩
        rw [hpre_s]; exact e_lin.symm.isometry.euclideanHausdorffMeasure_image s
      have hfr : e_lin ⁻¹' frontier (Ω' : Set _) =
          frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
        change e_lin.toHomeomorph ⁻¹' frontier (e_lin.toHomeomorph '' (Ω : Set _)) = _
        rw [← e_lin.toHomeomorph.image_frontier]
        exact e_lin.injective.preimage_image _
      rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ← hfr]
      exact hmp_all.restrict_preimage isClosed_frontier.measurableSet
    have hmp_vol : MeasurePreserving e
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (volume.restrict (Ω' : Set _)) := by
      have h1 := (TauCeti.PDE.measurePreserving_euclideanSplitEquiv hd).restrict_preimage
        Ω'.isOpen.measurableSet
      rw [← hpre_lin] at h1
      exact h1
    let hmp_symm := MeasurePreserving.symm e_lin.toHomeomorph.toMeasurableEquiv hmp
    obtain ⟨cLip, hLip', hBdd'⟩ :=
      TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
    let backSymmL := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ
      e_lin.toHomeomorph.toMeasurableEquiv.symm hmp_symm).toContinuousLinearMap
    let backL := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ
      e_lin.toHomeomorph.toMeasurableEquiv hmp).toContinuousLinearMap
    let pullFwdL := TauCeti.W1p.compAffineIsometryEquivL (p := 2) e hpre
    let pullBackL := TauCeti.W1p.compAffineIsometryEquivL (p := 2) e.symm hpre'
    let T := backSymmL.comp ((TauCeti.PDE.frontierTraceEuclidL hd hΩ).comp pullFwdL)
    have hT_eq : T = TauCeti.W1p.frontierTrace (Ω := Ω') (p := 2) (by simp) hLip' hBdd' := by
      refine TauCeti.W1p.eq_frontierTrace (by simp) hLip' hBdd' T fun φ ↦ ?_
      let u := pullFwdL
        (TauCeti.W1p.restrictL (le_top : Ω' ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ))
      have hu_ae : TauCeti.W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ φ (e x) :=
        (TauCeti.W1p.value_compAffineIsometryEquivL_ae e hpre _).trans
          (hmp_vol.quasiMeasurePreserving.ae
            (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ))
      have htr_ae := TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ
        (φ.continuous.comp e.continuous).continuousOn hu_ae
      filter_upwards [Lp.coeFn_compMeasurePreserving
          (TauCeti.PDE.frontierTraceEuclidL hd hΩ u) hmp_symm,
        hmp_symm.quasiMeasurePreserving.ae htr_ae] with y hy1 hy2
      change (Lp.compMeasurePreserving e_lin.toHomeomorph.toMeasurableEquiv.symm hmp_symm
        (TauCeti.PDE.frontierTraceEuclidL hd hΩ u)) y = φ y
      rw [hy1, Function.comp_apply, hy2]
      exact congrArg φ (e_lin.apply_symm_apply y)
    have hT_cpt : IsCompactOperator T := by
      rw [hT_eq]; exact TauCeti.W1p.isCompactOperator_frontierTrace hLip' hBdd'
    have htr_eq : TauCeti.PDE.frontierTraceEuclidL hd hΩ = backL.comp (T.comp pullBackL) := by
      ext v : 1
      have hv_id : pullFwdL (pullBackL v) = v := by
        refine TauCeti.W1p.ext_value (Lp.ext ?_)
        filter_upwards [TauCeti.W1p.value_compAffineIsometryEquivL_ae e hpre (pullBackL v),
          hmp_vol.quasiMeasurePreserving.ae
            (TauCeti.W1p.value_compAffineIsometryEquivL_ae e.symm hpre' v)] with x hx1 hx2
        rw [hx1, hx2]
        exact congrArg (TauCeti.W1p.value v) (e.symm_apply_apply x)
      dsimp only [T, ContinuousLinearMap.comp_apply]
      rw [hv_id]
      symm
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_compMeasurePreserving
          (backSymmL (TauCeti.PDE.frontierTraceEuclidL hd hΩ v)) hmp,
        hmp.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving
          (TauCeti.PDE.frontierTraceEuclidL hd hΩ v) hmp_symm)] with x hx1 hx2
      change (Lp.compMeasurePreserving e_lin hmp
        (backSymmL (TauCeti.PDE.frontierTraceEuclidL hd hΩ v))) x = _
      rw [hx1, Function.comp_apply]
      change (Lp.compMeasurePreserving e_lin.toHomeomorph.toMeasurableEquiv.symm hmp_symm
        (TauCeti.PDE.frontierTraceEuclidL hd hΩ v)) (e_lin x) = _
      rw [hx2, Function.comp_apply]
      exact congrArg (TauCeti.PDE.frontierTraceEuclidL hd hΩ v) (e_lin.symm_apply_apply x)
    rw [htr_eq]
    exact (hT_cpt.comp_clm pullBackL).clm_comp backL
  exact htr.comp_clm _

end MixedSpace

/-! ### Section 2: Carathéodory Measurability and Nonlinear Elliptic Operator `A` -/

section CaratheodoryAndEllipticOp

lemma aestronglyMeasurable_caratheodory {α E F : Type*} [MeasurableSpace α]
    [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SeparableSpace E] [Nonempty E]
    [MeasurableSingletonClass E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] [PseudoMetrizableSpace F]
    [SecondCountableTopology F]
    {μ : Measure α} {f : α → E → F}
    (hf_meas : ∀ ξ : E, Measurable (fun x ↦ f x ξ))
    (hf_cont : ∀ᵐ x ∂μ, Continuous (f x))
    {g : α → E} (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x ↦ f x (g x)) μ := by
  by_cases hα : Nonempty α
  · classical
    let g₀ : α → E := hg.mk g
    have hg₀_sm : StronglyMeasurable g₀ := hg.stronglyMeasurable_mk
    let s : ℕ → SimpleFunc α E :=
      SimpleFunc.approxOn g₀ hg₀_sm.measurable Set.univ (Classical.arbitrary E) trivial
    have hs_lim : ∀ x : α, Tendsto (fun n ↦ s n x) atTop (𝓝 (g₀ x)) := fun x ↦
      SimpleFunc.tendsto_approxOn hg₀_sm.measurable (mem_univ (Classical.arbitrary E)) (by simp)
    have hcomp_sm' : ∀ n : ℕ, StronglyMeasurable (fun x ↦ f x (s n x)) := fun n ↦ by
      have hrec : ∀ (S : Finset E) (t : α → E), Measurable t → (∀ x, t x ∈ S) →
          StronglyMeasurable (fun x ↦ f x (t x)) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro t _ ht; exact (Finset.notMem_empty _ (ht (Classical.arbitrary α))).elim
        | @insert ξ S' hξ ih =>
          intro t ht_meas ht_mem
          by_cases hS' : S'.Nonempty
          · obtain ⟨ξ₀, hξ₀⟩ := hS'
            let t' : α → E := fun x ↦ if t x = ξ then ξ₀ else t x
            have ht'_meas : Measurable t' :=
              Measurable.ite (ht_meas (measurableSet_singleton ξ)) measurable_const ht_meas
            have ht'_mem : ∀ x, t' x ∈ S' := fun x ↦ by
              dsimp only [t']; split_ifs with h
              · exact hξ₀
              · exact (Finset.mem_insert.1 (ht_mem x)).resolve_left h
            have heq_piece : (fun x ↦ f x (t x)) =
                (t ⁻¹' {ξ}).piecewise (fun x ↦ f x ξ) (fun x ↦ f x (t' x)) := by
              ext x; by_cases hx : t x = ξ <;> simp [Set.piecewise, hx, t']
            rw [heq_piece]
            exact StronglyMeasurable.piecewise (ht_meas (measurableSet_singleton ξ))
              (hf_meas ξ).stronglyMeasurable (ih t' ht'_meas ht'_mem)
          · rw [Finset.not_nonempty_iff_eq_empty] at hS'
            have hconst : (fun x ↦ f x (t x)) = fun x ↦ f x ξ := by
              ext x
              have hx : t x = ξ := by simpa [hS'] using ht_mem x
              exact congrArg (f x) hx
            rw [hconst]; exact (hf_meas ξ).stronglyMeasurable
      exact hrec (s n).range (s n) (s n).measurable fun x ↦ SimpleFunc.mem_range_self (s n) x
    have hlim_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f x (s n x)) atTop (𝓝 (f x (g x))) := by
      filter_upwards [hf_cont, hg.ae_eq_mk] with x hx_cont hx_eq
      rw [hx_eq]
      exact (hx_cont.tendsto (g₀ x)).comp (hs_lim x)
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (hcomp_sm' n).aestronglyMeasurable) hlim_ae
  · have : IsEmpty α := not_nonempty_iff.1 hα
    rw [Measure.eq_zero_of_isEmpty μ]
    exact aestronglyMeasurable_zero_measure _

lemma abs_integral_mul_le_L2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  have heq : ∫ x, f x * g x ∂μ = ⟪hf.toLp f, hg.toLp g⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [heq]
  exact abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)

lemma norm_toLp_const_L2 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (c : ℝ) :
    ‖(memLp_const c (p := 2) (μ := μ)).toLp (fun _ ↦ c)‖ = |c| * Real.sqrt (μ.real Set.univ) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have heq : ∫ x, ⟪(memLp_const c (p := 2) (μ := μ)).toLp (fun _ ↦ c) x,
      (memLp_const c (p := 2) (μ := μ)).toLp (fun _ ↦ c) x⟫_ℝ ∂μ =
      ∫ _ : α, c ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const c (p := 2) (μ := μ)).coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  rw [heq, integral_const, smul_eq_mul, mul_pow, sq_abs, Real.sq_sqrt measureReal_nonneg, mul_comm]

lemma norm_toLp_le_of_ae_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hle : ∀ᵐ x ∂μ, |f x| ≤ g x) :
    ‖hf.toLp f‖ ≤ ‖hg.toLp g‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial, ← sq]
  refine integral_mono_ae ((Lp.memLp (hf.toLp f)).integrable_sq)
    ((Lp.memLp (hg.toLp g)).integrable_sq) ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp, hle] with x hx1 hx2 hx3
  rw [hx1, hx2]
  have h1 : f x ^ 2 = |f x| ^ 2 := (sq_abs (f x)).symm
  rw [h1]
  exact pow_le_pow_left₀ (abs_nonneg _) hx3 2

private lemma integrable_inner_L2 {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ :=
  (hf.norm.integrable_mul hg.norm).mono (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _)

variable {d : ℕ} {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  {hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d)))}
  {Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
  {hΓ₁ : 0 < TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ₁}

/-- Nonlinear divergence-form elliptic operator `A : V → V^*` (`\label{semiA1}`, line 1559):
`⟨A u, v⟩ = ∫_Ω a(x, ∇u(x)) · ∇v(x) dx`. -/
def semiEllipticOp
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha_meas : ∀ ξ : EuclideanSpace ℝ (Fin d), Measurable (fun x ↦ a x ξ))
    (ha_cont : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), Continuous (a x))
    {m_a : ℝ} (hm_a : 0 < m_a)
    (ha_growth : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ ξ, ‖a x ξ‖ ≤ m_a * (1 + ‖ξ‖))
    (u : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁) :
    StrongDual ℝ (SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁) :=
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have : Fact (volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :=
    ⟨(MeasureTheory.isBoundedLipschitzDomain_iff.1 hΩ).1.measure_lt_top⟩
  have hmem_a : MemLp (fun x ↦ a x (TauCeti.W1p.gradient u.toW1p x)) 2 μ := by
    refine MemLp.mono'
      ((memLp_const m_a).add ((Lp.memLp (TauCeti.W1p.gradient u.toW1p)).norm.const_mul m_a))
      (aestronglyMeasurable_caratheodory ha_meas ha_cont (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [ha_growth] with x hx
    calc ‖a x (TauCeti.W1p.gradient u.toW1p x)‖
        ≤ m_a * (1 + ‖TauCeti.W1p.gradient u.toW1p x‖) := hx _
      _ = m_a + m_a * ‖TauCeti.W1p.gradient u.toW1p x‖ := by ring
  LinearMap.mkContinuous
    { toFun := fun (v : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁) ↦
        ∫ x, ⟪a x (TauCeti.W1p.gradient u.toW1p x), TauCeti.W1p.gradient v.toW1p x⟫_ℝ ∂μ
      map_add' := fun v w ↦ by
        have hint_v : Integrable (fun x ↦
            ⟪a x (TauCeti.W1p.gradient u.toW1p x), TauCeti.W1p.gradient v.toW1p x⟫_ℝ) μ :=
          integrable_inner_L2 hmem_a (Lp.memLp _)
        have hint_w : Integrable (fun x ↦
            ⟪a x (TauCeti.W1p.gradient u.toW1p x), TauCeti.W1p.gradient w.toW1p x⟫_ℝ) μ :=
          integrable_inner_L2 hmem_a (Lp.memLp _)
        rw [← integral_add hint_v hint_w]
        refine integral_congr_ae ?_
        have hadd : (TauCeti.W1p.gradient (v + w).toW1p :
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[μ]
            fun x ↦ TauCeti.W1p.gradient v.toW1p x + TauCeti.W1p.gradient w.toW1p x := by
          have heq : TauCeti.W1p.gradient (v + w).toW1p =
              TauCeti.W1p.gradient v.toW1p + TauCeti.W1p.gradient w.toW1p :=
            TauCeti.W1p.gradient_add _ _
          rw [heq]; exact Lp.coeFn_add _ _
        filter_upwards [hadd] with x hx
        change ⟪a x (TauCeti.W1p.gradient u.toW1p x), TauCeti.W1p.gradient (v + w).toW1p x⟫_ℝ = _
        rw [hx, inner_add_right]
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        have hsm : (TauCeti.W1p.gradient (c • v).toW1p :
            EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[μ]
            fun x ↦ c • TauCeti.W1p.gradient v.toW1p x := by
          have heq : TauCeti.W1p.gradient (c • v).toW1p = c • TauCeti.W1p.gradient v.toW1p := by
            rw [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply]
            exact map_smul TauCeti.W1p.gradientL c v.toW1p
          rw [heq]; exact Lp.coeFn_smul _ _
        filter_upwards [hsm] with x hx
        change ⟪a x (TauCeti.W1p.gradient u.toW1p x), TauCeti.W1p.gradient (c • v).toW1p x⟫_ℝ = _
        rw [hx, real_inner_smul_right] }
    (m_a * (Real.sqrt (μ.real Set.univ) + ‖u‖)) fun v ↦ by
      have hdom : MemLp (fun x ↦ m_a + m_a * ‖TauCeti.W1p.gradient u.toW1p x‖) 2 μ :=
        (memLp_const m_a).add ((Lp.memLp (TauCeti.W1p.gradient u.toW1p)).norm.const_mul m_a)
      have hnorm_dom : ‖hdom.toLp (fun x ↦ m_a + m_a * ‖TauCeti.W1p.gradient u.toW1p x‖)‖ ≤
          m_a * (Real.sqrt (μ.real Set.univ) + ‖u‖) := by
        have heq_lp : hdom.toLp (fun x ↦ m_a + m_a * ‖TauCeti.W1p.gradient u.toW1p x‖) =
            (memLp_const m_a).toLp (fun _ ↦ m_a) +
              m_a • (Lp.memLp (TauCeti.W1p.gradient u.toW1p)).norm.toLp
                (fun x ↦ ‖TauCeti.W1p.gradient u.toW1p x‖) := by
          refine Lp.ext ?_
          filter_upwards [hdom.coeFn_toLp, (memLp_const m_a).coeFn_toLp,
            Lp.coeFn_add ((memLp_const m_a).toLp (fun _ ↦ m_a))
              (m_a • (Lp.memLp (TauCeti.W1p.gradient u.toW1p)).norm.toLp
                (fun x ↦ ‖TauCeti.W1p.gradient u.toW1p x‖)),
            Lp.coeFn_smul m_a ((Lp.memLp (TauCeti.W1p.gradient u.toW1p)).norm.toLp
              (fun x ↦ ‖TauCeti.W1p.gradient u.toW1p x‖)),
            (Lp.memLp (TauCeti.W1p.gradient u.toW1p)).norm.coeFn_toLp] with y hy1 hy2 hy3 hy4 hy5
          rw [hy1, hy3, Pi.add_apply, hy2, hy4, Pi.smul_apply, smul_eq_mul, hy5]
        have hnorm_grad :
            ‖(Lp.memLp (TauCeti.W1p.gradient u.toW1p)).norm.toLp
              (fun x ↦ ‖TauCeti.W1p.gradient u.toW1p x‖)‖ = ‖u‖ := by
          rw [norm_semipermeabilitySpace_eq]
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            L2.inner_def, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(Lp.memLp (TauCeti.W1p.gradient u.toW1p)).norm.coeFn_toLp] with x hx
          rw [hx, RCLike.inner_apply, conj_trivial, real_inner_self_eq_norm_sq, sq]
        rw [heq_lp]
        calc ‖(memLp_const m_a).toLp (fun _ ↦ m_a) +
                m_a • (Lp.memLp (TauCeti.W1p.gradient u.toW1p)).norm.toLp
                  (fun x ↦ ‖TauCeti.W1p.gradient u.toW1p x‖)‖
            ≤ ‖(memLp_const m_a).toLp (fun _ ↦ m_a)‖ +
                ‖m_a • (Lp.memLp (TauCeti.W1p.gradient u.toW1p)).norm.toLp
                  (fun x ↦ ‖TauCeti.W1p.gradient u.toW1p x‖)‖ := norm_add_le _ _
          _ = m_a * Real.sqrt (μ.real Set.univ) + m_a * ‖u‖ := by
              rw [norm_toLp_const_L2, abs_of_pos hm_a, norm_smul, Real.norm_of_nonneg hm_a.le,
                hnorm_grad]
          _ = m_a * (Real.sqrt (μ.real Set.univ) + ‖u‖) := by ring
      have hnorm_v :
          ‖(Lp.memLp (TauCeti.W1p.gradient v.toW1p)).norm.toLp
            (fun x ↦ ‖TauCeti.W1p.gradient v.toW1p x‖)‖ = ‖v‖ := by
        rw [norm_semipermeabilitySpace_eq]
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(Lp.memLp (TauCeti.W1p.gradient v.toW1p)).norm.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, real_inner_self_eq_norm_sq, sq]
      calc ‖∫ x, ⟪a x (TauCeti.W1p.gradient u.toW1p x), TauCeti.W1p.gradient v.toW1p x⟫_ℝ ∂μ‖
          ≤ ∫ x, ‖⟪a x (TauCeti.W1p.gradient u.toW1p x), TauCeti.W1p.gradient v.toW1p x⟫_ℝ‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x, (m_a + m_a * ‖TauCeti.W1p.gradient u.toW1p x‖) *
              ‖TauCeti.W1p.gradient v.toW1p x‖ ∂μ := by
            refine integral_mono_ae (integrable_inner_L2 hmem_a (Lp.memLp _)).norm
              (MemLp.integrable_mul hdom (Lp.memLp _).norm) ?_
            filter_upwards [ha_growth] with x hx
            calc ‖⟪a x (TauCeti.W1p.gradient u.toW1p x), TauCeti.W1p.gradient v.toW1p x⟫_ℝ‖
                ≤ ‖a x (TauCeti.W1p.gradient u.toW1p x)‖ * ‖TauCeti.W1p.gradient v.toW1p x‖ :=
                  norm_inner_le_norm _ _
              _ ≤ (m_a + m_a * ‖TauCeti.W1p.gradient u.toW1p x‖) *
                    ‖TauCeti.W1p.gradient v.toW1p x‖ := by
                  have h1 : ‖a x (TauCeti.W1p.gradient u.toW1p x)‖ ≤
                      m_a + m_a * ‖TauCeti.W1p.gradient u.toW1p x‖ := by
                    linarith [hx (TauCeti.W1p.gradient u.toW1p x)]
                  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ ≤ |∫ x, (m_a + m_a * ‖TauCeti.W1p.gradient u.toW1p x‖) *
              ‖TauCeti.W1p.gradient v.toW1p x‖ ∂μ| := le_abs_self _
        _ ≤ ‖hdom.toLp (fun x ↦ m_a + m_a * ‖TauCeti.W1p.gradient u.toW1p x‖)‖ *
              ‖(Lp.memLp (TauCeti.W1p.gradient v.toW1p)).norm.toLp
                (fun x ↦ ‖TauCeti.W1p.gradient v.toW1p x‖)‖ :=
            abs_integral_mul_le_L2 hdom (Lp.memLp _).norm
        _ ≤ m_a * (Real.sqrt (μ.real Set.univ) + ‖u‖) * ‖v‖ := by
            rw [hnorm_v]
            exact mul_le_mul_of_nonneg_right hnorm_dom (norm_nonneg v)

theorem semiEllipticOp_apply
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha_meas : ∀ ξ : EuclideanSpace ℝ (Fin d), Measurable (fun x ↦ a x ξ))
    (ha_cont : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), Continuous (a x))
    {m_a : ℝ} (hm_a : 0 < m_a)
    (ha_growth : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ ξ, ‖a x ξ‖ ≤ m_a * (1 + ‖ξ‖))
    (u v : SemipermeabilitySpace hd hΩ hconn Γ₁ hΓ₁) :
    semiEllipticOp a ha_meas ha_cont hm_a ha_growth u v =
      ∫ x, ⟪a x (TauCeti.W1p.gradient u.toW1p x), TauCeti.W1p.gradient v.toW1p x⟫_ℝ
        ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by rfl

theorem semiEllipticOp_isStronglyMonotoneDualOp
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha_meas : ∀ ξ : EuclideanSpace ℝ (Fin d), Measurable (fun x ↦ a x ξ))
    (ha_cont : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), Continuous (a x))
    {m_a : ℝ} (hm_a : 0 < m_a)
    (ha_growth : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ ξ, ‖a x ξ‖ ≤ m_a * (1 + ‖ξ‖))
    {α_a : ℝ}
    (ha_mono : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ ξ₁ ξ₂, α_a * ‖ξ₁ - ξ₂‖ ^ 2 ≤ ⟪a x ξ₁ - a x ξ₂, ξ₁ - ξ₂⟫_ℝ) :
    Variational.IsStronglyMonotoneDualOp α_a
      (semiEllipticOp (hd := hd) (hΩ := hΩ) (hconn := hconn) (Γ₁ := Γ₁) (hΓ₁ := hΓ₁)
        a ha_meas ha_cont hm_a ha_growth) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have : Fact (volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :=
    ⟨(MeasureTheory.isBoundedLipschitzDomain_iff.1 hΩ).1.measure_lt_top⟩
  refine Variational.isStronglyMonotoneDualOp_iff.2 fun u v ↦ ?_
  have hmem_u : MemLp (fun x ↦ a x (TauCeti.W1p.gradient u.toW1p x)) 2 μ := by
    refine MemLp.mono'
      ((memLp_const m_a).add ((Lp.memLp (TauCeti.W1p.gradient u.toW1p)).norm.const_mul m_a))
      (aestronglyMeasurable_caratheodory ha_meas ha_cont (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [ha_growth] with x hx
    calc ‖a x (TauCeti.W1p.gradient u.toW1p x)‖
        ≤ m_a * (1 + ‖TauCeti.W1p.gradient u.toW1p x‖) := hx _
      _ = m_a + m_a * ‖TauCeti.W1p.gradient u.toW1p x‖ := by ring
  have hmem_v : MemLp (fun x ↦ a x (TauCeti.W1p.gradient v.toW1p x)) 2 μ := by
    refine MemLp.mono'
      ((memLp_const m_a).add ((Lp.memLp (TauCeti.W1p.gradient v.toW1p)).norm.const_mul m_a))
      (aestronglyMeasurable_caratheodory ha_meas ha_cont (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [ha_growth] with x hx
    calc ‖a x (TauCeti.W1p.gradient v.toW1p x)‖
        ≤ m_a * (1 + ‖TauCeti.W1p.gradient v.toW1p x‖) := hx _
      _ = m_a + m_a * ‖TauCeti.W1p.gradient v.toW1p x‖ := by ring
  have hgrad_sub : (TauCeti.W1p.gradient (u - v).toW1p :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[μ]
      fun x ↦ TauCeti.W1p.gradient u.toW1p x - TauCeti.W1p.gradient v.toW1p x := by
    have hsub : (u - v).toW1p = u.toW1p - v.toW1p := rfl
    rw [hsub, TauCeti.W1p.gradient_sub u.toW1p v.toW1p]
    exact Lp.coeFn_sub _ _
  have hnorm_sq : α_a * ‖u - v‖ ^ 2 =
      ∫ x, α_a * ‖TauCeti.W1p.gradient u.toW1p x - TauCeti.W1p.gradient v.toW1p x‖ ^ 2 ∂μ := by
    rw [norm_semipermeabilitySpace_eq, ← real_inner_self_eq_norm_sq, L2.inner_def,
      integral_const_mul]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hgrad_sub] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  rw [hnorm_sq, sub_apply, semiEllipticOp_apply, semiEllipticOp_apply,
    ← integral_sub (integrable_inner_L2 hmem_u (Lp.memLp _))
      (integrable_inner_L2 hmem_v (Lp.memLp _))]
  simp_rw [← inner_sub_left]
  refine integral_mono_ae
    ((((Lp.memLp (TauCeti.W1p.gradient u.toW1p - TauCeti.W1p.gradient v.toW1p)).norm).integrable_sq
      |>.const_mul α_a).congr ?_)
    (integrable_inner_L2 (hmem_u.sub hmem_v) (Lp.memLp _)) ?_
  · filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient u.toW1p) (TauCeti.W1p.gradient v.toW1p)]
      with x hx
    change α_a * ‖(TauCeti.W1p.gradient u.toW1p - TauCeti.W1p.gradient v.toW1p) x‖ ^ 2 =
      α_a * ‖TauCeti.W1p.gradient u.toW1p x - TauCeti.W1p.gradient v.toW1p x‖ ^ 2
    rw [hx, Pi.sub_apply]
  · filter_upwards [ha_mono, hgrad_sub] with x hx1 hx2
    change α_a * ‖TauCeti.W1p.gradient u.toW1p x - TauCeti.W1p.gradient v.toW1p x‖ ^ 2 ≤
      ⟪a x (TauCeti.W1p.gradient u.toW1p x) - a x (TauCeti.W1p.gradient v.toW1p x),
        TauCeti.W1p.gradient (u - v).toW1p x⟫_ℝ
    rw [hx2]
    exact hx1 _ _

theorem semiEllipticOp_isPseudomonotoneDualOp
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha_meas : ∀ ξ : EuclideanSpace ℝ (Fin d), Measurable (fun x ↦ a x ξ))
    (ha_cont : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))), Continuous (a x))
    {m_a : ℝ} (hm_a : 0 < m_a)
    (ha_growth : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ ξ, ‖a x ξ‖ ≤ m_a * (1 + ‖ξ‖))
    {α_a : ℝ} (hα_a : 0 < α_a)
    (ha_mono : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ∀ ξ₁ ξ₂, α_a * ‖ξ₁ - ξ₂‖ ^ 2 ≤ ⟪a x ξ₁ - a x ξ₂, ξ₁ - ξ₂⟫_ℝ) :
    Variational.IsPseudomonotoneDualOp
      (semiEllipticOp (hd := hd) (hΩ := hΩ) (hconn := hconn) (Γ₁ := Γ₁) (hΓ₁ := hΓ₁)
        a ha_meas ha_cont hm_a ha_growth) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have : Fact (volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤) :=
    ⟨(MeasureTheory.isBoundedLipschitzDomain_iff.1 hΩ).1.measure_lt_top⟩
  let A := semiEllipticOp (hd := hd) (hΩ := hΩ) (hconn := hconn) (Γ₁ := Γ₁) (hΓ₁ := hΓ₁)
    a ha_meas ha_cont hm_a ha_growth
  have hsm := semiEllipticOp_isStronglyMonotoneDualOp
    (hd := hd) (hΩ := hΩ) (hconn := hconn) (Γ₁ := Γ₁) (hΓ₁ := hΓ₁)
    a ha_meas ha_cont hm_a ha_growth ha_mono
  have hmono : Variational.IsMonotoneDualOp A := hsm.isMonotoneDualOp hα_a.le
  have hbdd : Variational.IsBoundedDualOp A := by
    refine Variational.isBoundedDualOp_iff.2 fun S hS ↦ ?_
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hS
    refine isBounded_iff_forall_norm_le.2 ⟨m_a * (Real.sqrt (μ.real Set.univ) + max R 0), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hu_le : ‖u‖ ≤ max R 0 := (hR u hu).trans (le_max_left R 0)
    have h1 : m_a * (Real.sqrt (μ.real Set.univ) + ‖u‖) ≤
        m_a * (Real.sqrt (μ.real Set.univ) + max R 0) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hu_le) hm_a.le
    have hu_op : ‖A u‖ ≤ m_a * (Real.sqrt (μ.real Set.univ) + ‖u‖) := by
      dsimp only [A, semiEllipticOp]
      exact LinearMap.mkContinuous_norm_le _ (by positivity) _
    calc ‖A u v‖
        ≤ ‖A u‖ * ‖v‖ := (A u).le_opNorm v
      _ ≤ m_a * (Real.sqrt (μ.real Set.univ) + ‖u‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right hu_op (norm_nonneg v)
      _ ≤ m_a * (Real.sqrt (μ.real Set.univ) + max R 0) * ‖v‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
  have hhemi : Variational.IsHemicontinuousDualOp A := by
    refine Variational.isHemicontinuousDualOp_iff.2 fun u v w ↦ ?_
    rw [continuous_iff_seqContinuous]
    intro t t₀ ht_lim
    let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦
      ⟪a x (TauCeti.W1p.gradient (u + t n • v).toW1p x), TauCeti.W1p.gradient w.toW1p x⟫_ℝ
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      ⟪a x (TauCeti.W1p.gradient (u + t₀ • v).toW1p x), TauCeti.W1p.gradient w.toW1p x⟫_ℝ
    have hgrad_n : ∀ n : ℕ, (TauCeti.W1p.gradient (u + t n • v).toW1p :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[μ]
        fun x ↦ TauCeti.W1p.gradient u.toW1p x + t n • TauCeti.W1p.gradient v.toW1p x := fun n ↦ by
      have heq : TauCeti.W1p.gradient (u + t n • v).toW1p =
          TauCeti.W1p.gradient u.toW1p + t n • TauCeti.W1p.gradient v.toW1p := by
        have hto : (u + t n • v).toW1p = u.toW1p + t n • v.toW1p := rfl
        have hsm : TauCeti.W1p.gradient (t n • v.toW1p) = t n • TauCeti.W1p.gradient v.toW1p := by
          rw [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply]
          exact map_smul TauCeti.W1p.gradientL (t n) v.toW1p
        rw [hto, TauCeti.W1p.gradient_add u.toW1p (t n • v.toW1p), hsm]
      rw [heq]
      filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient u.toW1p)
          (t n • TauCeti.W1p.gradient v.toW1p),
        Lp.coeFn_smul (t n) (TauCeti.W1p.gradient v.toW1p)] with x hx1 hx2
      rw [hx1, Pi.add_apply, hx2, Pi.smul_apply]
    have hgrad_0 : (TauCeti.W1p.gradient (u + t₀ • v).toW1p :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[μ]
        fun x ↦ TauCeti.W1p.gradient u.toW1p x + t₀ • TauCeti.W1p.gradient v.toW1p x := by
      have heq : TauCeti.W1p.gradient (u + t₀ • v).toW1p =
          TauCeti.W1p.gradient u.toW1p + t₀ • TauCeti.W1p.gradient v.toW1p := by
        have hto : (u + t₀ • v).toW1p = u.toW1p + t₀ • v.toW1p := rfl
        have hsm : TauCeti.W1p.gradient (t₀ • v.toW1p) = t₀ • TauCeti.W1p.gradient v.toW1p := by
          rw [← TauCeti.W1p.gradientL_apply, ← TauCeti.W1p.gradientL_apply]
          exact map_smul TauCeti.W1p.gradientL t₀ v.toW1p
        rw [hto, TauCeti.W1p.gradient_add u.toW1p (t₀ • v.toW1p), hsm]
      rw [heq]
      filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient u.toW1p)
          (t₀ • TauCeti.W1p.gradient v.toW1p),
        Lp.coeFn_smul t₀ (TauCeti.W1p.gradient v.toW1p)] with x hx1 hx2
      rw [hx1, Pi.add_apply, hx2, Pi.smul_apply]
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 ht_lim.cauchySeq.isBounded_range
    set B' : ℝ := max B 0
    let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      (m_a * (1 + ‖TauCeti.W1p.gradient u.toW1p x‖ + B' * ‖TauCeti.W1p.gradient v.toW1p x‖)) *
        ‖TauCeti.W1p.gradient w.toW1p x‖
    have hbound_int : Integrable bound μ := by
      have h1 : MemLp (fun x ↦ m_a * (1 + ‖TauCeti.W1p.gradient u.toW1p x‖ +
          B' * ‖TauCeti.W1p.gradient v.toW1p x‖)) 2 μ :=
        (((memLp_const 1).add (Lp.memLp (TauCeti.W1p.gradient u.toW1p)).norm).add
          ((Lp.memLp (TauCeti.W1p.gradient v.toW1p)).norm.const_mul B')).const_mul m_a
      exact MemLp.integrable_mul h1 (Lp.memLp _).norm
    have hF_meas : ∀ n, AEStronglyMeasurable (F n) μ := fun n ↦ by
      have hm : MemLp (fun x ↦ a x (TauCeti.W1p.gradient (u + t n • v).toW1p x)) 2 μ := by
        refine MemLp.mono' ((memLp_const m_a).add
            ((Lp.memLp (TauCeti.W1p.gradient (u + t n • v).toW1p)).norm.const_mul m_a))
          (aestronglyMeasurable_caratheodory ha_meas ha_cont (Lp.aestronglyMeasurable _)) ?_
        filter_upwards [ha_growth] with x hx
        calc ‖a x (TauCeti.W1p.gradient (u + t n • v).toW1p x)‖
            ≤ m_a * (1 + ‖TauCeti.W1p.gradient (u + t n • v).toW1p x‖) := hx _
          _ = m_a + m_a * ‖TauCeti.W1p.gradient (u + t n • v).toW1p x‖ := by ring
      exact (integrable_inner_L2 hm (Lp.memLp _)).aestronglyMeasurable
    have hF_bound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bound x := fun n ↦ by
      filter_upwards [ha_growth, hgrad_n n] with x hx1 hx2
      have htn : |t n| ≤ B' := by
        dsimp only [B']
        simpa [Real.norm_eq_abs] using (hB (t n) (mem_range_self n)).trans (le_max_left B 0)
      have hnorm_sum : ‖TauCeti.W1p.gradient (u + t n • v).toW1p x‖ ≤
          ‖TauCeti.W1p.gradient u.toW1p x‖ + B' * ‖TauCeti.W1p.gradient v.toW1p x‖ := by
        rw [hx2]
        calc ‖TauCeti.W1p.gradient u.toW1p x + t n • TauCeti.W1p.gradient v.toW1p x‖
            ≤ ‖TauCeti.W1p.gradient u.toW1p x‖ + ‖t n • TauCeti.W1p.gradient v.toW1p x‖ :=
              norm_add_le _ _
          _ = ‖TauCeti.W1p.gradient u.toW1p x‖ + |t n| * ‖TauCeti.W1p.gradient v.toW1p x‖ := by
              rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖TauCeti.W1p.gradient u.toW1p x‖ + B' * ‖TauCeti.W1p.gradient v.toW1p x‖ := by
              gcongr
      calc ‖F n x‖ ≤ ‖a x (TauCeti.W1p.gradient (u + t n • v).toW1p x)‖ *
              ‖TauCeti.W1p.gradient w.toW1p x‖ := norm_inner_le_norm _ _
        _ ≤ bound x := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact (hx1 _).trans (mul_le_mul_of_nonneg_left (by linarith) hm_a.le)
    have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)) := by
      have h_all : ∀ᵐ x ∂μ, Continuous (a x) ∧
          (∀ n, TauCeti.W1p.gradient (u + t n • v).toW1p x =
            TauCeti.W1p.gradient u.toW1p x + t n • TauCeti.W1p.gradient v.toW1p x) ∧
          TauCeti.W1p.gradient (u + t₀ • v).toW1p x =
            TauCeti.W1p.gradient u.toW1p x + t₀ • TauCeti.W1p.gradient v.toW1p x :=
        ha_cont.and ((ae_all_iff.2 hgrad_n).and hgrad_0)
      filter_upwards [h_all] with x ⟨hx_cont, hxn, hx0⟩
      dsimp only [F, f]
      simp only [hxn, hx0]
      have harg : Tendsto (fun n ↦ TauCeti.W1p.gradient u.toW1p x +
          t n • TauCeti.W1p.gradient v.toW1p x) atTop
          (𝓝 (TauCeti.W1p.gradient u.toW1p x + t₀ • TauCeti.W1p.gradient v.toW1p x)) :=
        tendsto_const_nhds.add (ht_lim.smul tendsto_const_nhds)
      exact ((hx_cont.tendsto _).comp harg).inner tendsto_const_nhds
    exact tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  exact hmono.isPseudomonotoneDualOp hhemi hbdd

end CaratheodoryAndEllipticOp

/-! ### Section 3: Convex and Clarke Nonsmooth Integral Functionals -/

section IntegralFunctionals

/-- Convex integral functional `Ψ(w) = ∫_Γ k(x, w(x)) dμ` (`\label{semiB1}`, line 1564, and
line 1800). -/
def convIntegralFunctional {α : Type*} [MeasurableSpace α] (μ : Measure α) (Γ : Set α)
    (k : α → ℝ → ℝ) (w : Lp ℝ 2 μ) : ℝ :=
  ∫ x, k x (w x) ∂(μ.restrict Γ)

theorem convexOn_convIntegralFunctional {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (Γ : Set α) {k : α → ℝ → ℝ}
    (hk_conv : ∀ᵐ x ∂(μ.restrict Γ), ConvexOn ℝ Set.univ (k x))
    (hk_int : ∀ w : Lp ℝ 2 μ, Integrable (fun x ↦ k x (w x)) (μ.restrict Γ)) :
    ConvexOn ℝ Set.univ (convIntegralFunctional μ Γ k) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [convIntegralFunctional, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hk_int u).const_mul a) ((hk_int v).const_mul b)]
  refine integral_mono_ae (hk_int (a • u + b • v))
    (((hk_int u).const_mul a).add ((hk_int v).const_mul b)) ?_
  filter_upwards [hk_conv, ae_restrict_of_ae (Lp.coeFn_add (a • u) (b • v)),
    ae_restrict_of_ae (Lp.coeFn_smul a u), ae_restrict_of_ae (Lp.coeFn_smul b v)] with
    x hxc hx1 hx2 hx3
  rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul, hx3, Pi.smul_apply, smul_eq_mul]
  simpa only [smul_eq_mul] using hxc.2 (mem_univ (u x)) (mem_univ (v x)) ha hb hab

/-- Riesz–Fischer dominated a.e.-convergent subsequence extraction in `L²(μ)`. -/
lemma exists_subseq_ae_tendsto_and_dominated_L2 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : ℕ → Lp ℝ 2 μ} {w : Lp ℝ 2 μ} (hu : Tendsto u atTop (𝓝 w)) :
    ∃ (ι : ℕ → ℕ) (S : Lp ℝ 2 μ), StrictMono ι ∧
      ∀ᵐ x ∂μ, (∀ k : ℕ, |u (ι k) x| ≤ S x) ∧ Tendsto (fun k ↦ u (ι k) x) atTop (𝓝 (w x)) := by
  have hex : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N, ‖u n - w‖ ≤ (1 / 2 : ℝ) ^ m := fun m ↦ by
    have hlim : Tendsto (fun n ↦ ‖u n - w‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.1 (by simpa using hu.sub_const w)
    have hev := hlim.eventually (Metric.closedBall_mem_nhds 0
      (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m))
    refine eventually_atTop.1 (hev.mono fun n hn ↦ ?_)
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg (u n - w))] using hn
  let φ : ℕ → ℕ := Nat.rec (hex 0).choose fun m prev ↦ max (prev + 1) (hex (m + 1)).choose
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hφ_norm : ∀ m : ℕ, ‖u (φ m) - w‖ ≤ (1 / 2 : ℝ) ^ m := by
    intro m; cases m with
    | zero => exact (hex 0).choose_spec _ le_rfl
    | succ m => exact (hex (m + 1)).choose_spec _ (le_max_right _ _)
  let v : ℕ → Lp ℝ 2 μ := fun m ↦ u (φ m)
  have hv_lim : Tendsto v atTop (𝓝 w) := hu.comp hφ_mono.tendsto_atTop
  have hsum_norm : Summable (fun m : ℕ ↦ ‖v m - w‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hφ_norm
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  let dLp : ℕ → Lp ℝ 2 μ := fun m ↦
    (Lp.memLp (v m - w)).norm.toLp (fun x ↦ ‖(v m - w) x‖)
  have hdLp_norm : ∀ m : ℕ, ‖dLp m‖ = ‖v m - w‖ := fun m ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp (v m - w)).norm.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, real_inner_self_eq_norm_sq, sq]
  have hdLp_sum : Summable dLp :=
    Summable.of_norm_bounded hsum_norm fun m ↦ (hdLp_norm m).le
  let SLp : Lp ℝ 2 μ := (Lp.memLp w).norm.toLp (fun x ↦ ‖w x‖) + ∑' m : ℕ, dLp m
  have hpart_lim : Tendsto (fun N : ℕ ↦
      (Lp.memLp w).norm.toLp (fun x ↦ ‖w x‖) + ∑ m ∈ Finset.range N, dLp m) atTop (𝓝 SLp) :=
    tendsto_const_nhds.add hdLp_sum.hasSum.tendsto_sum_nat
  obtain ⟨ψ, hψ, hS_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hpart_lim).exists_seq_tendsto_ae
  obtain ⟨χ, hχ, hv_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hv_lim.comp hψ.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨fun k ↦ φ (ψ (χ k)), SLp, hφ_mono.comp (hψ.comp hχ), ?_⟩
  have h1 : ∀ᵐ x ∂μ, ∀ m : ℕ, ‖(v m - w) x‖ ≤ dLp m x := ae_all_iff.2 fun m ↦ by
    filter_upwards [(Lp.memLp (v m - w)).norm.coeFn_toLp] with x hx; rw [hx]
  have h2 : ∀ᵐ x ∂μ, ∀ N : ℕ,
      ((Lp.memLp w).norm.toLp (fun y ↦ ‖w y‖) + ∑ m ∈ Finset.range N, dLp m) x =
        |w x| + ∑ m ∈ Finset.range N, dLp m x := ae_all_iff.2 fun N ↦ by
    filter_upwards [(Lp.memLp w).norm.coeFn_toLp,
      Lp.coeFn_add ((Lp.memLp w).norm.toLp (fun y ↦ ‖w y‖)) (∑ m ∈ Finset.range N, dLp m),
      Lp.coeFn_fun_finsetSum (Finset.range N) dLp] with x hx1 hx2 hx3
    rw [hx2, Pi.add_apply, hx1, Real.norm_eq_abs, hx3]
  have h3 : ∀ᵐ x ∂μ, ∀ m : ℕ, (v m - w) x = v m x - w x := ae_all_iff.2 fun m ↦
    Lp.coeFn_sub (v m) w
  have hS_sub := hS_ae.mono fun x hx ↦ hx.comp hχ.tendsto_atTop
  filter_upwards [h1, h2, hS_sub, h3, hv_ae] with x hx1 hx2 hxS hx3 hxv
  have hlim_eq : Tendsto (fun N : ℕ ↦ |w x| + ∑ m ∈ Finset.range (ψ (χ N)), dLp m x)
      atTop (𝓝 (SLp x)) := by
    have hxS' : Tendsto (fun N : ℕ ↦
        ((Lp.memLp w).norm.toLp (fun y ↦ ‖w y‖) + ∑ m ∈ Finset.range (ψ (χ N)), dLp m) x)
        atTop (𝓝 (SLp x)) := hxS
    simpa only [hx2] using hxS'
  refine ⟨fun k ↦ ?_, hxv⟩
  have hterm : |v (ψ (χ k)) x| ≤ |w x| + ∑ m ∈ Finset.range (ψ (χ k) + 1), dLp m x := by
    have hdiff : |v (ψ (χ k)) x| ≤ |w x| + |v (ψ (χ k)) x - w x| := by
      simpa [sub_eq_add_neg] using abs_add_le (w x) (v (ψ (χ k)) x - w x)
    have hmem_s : ψ (χ k) ∈ Finset.range (ψ (χ k) + 1) := Finset.mem_range.2 (Nat.lt_succ_self _)
    have hle_sum : dLp (ψ (χ k)) x ≤ ∑ m ∈ Finset.range (ψ (χ k) + 1), dLp m x :=
      Finset.single_le_sum (f := fun m ↦ dLp m x)
        (fun m _ ↦ le_trans (norm_nonneg _) (hx1 m)) hmem_s
    have habs_d : |v (ψ (χ k)) x - w x| ≤ dLp (ψ (χ k)) x := by
      rw [← hx3 _, ← Real.norm_eq_abs]; exact hx1 _
    linarith
  have htail : |w x| + ∑ m ∈ Finset.range (ψ (χ k) + 1), dLp m x ≤ SLp x := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim_eq
      (Filter.Eventually.mono (eventually_ge_atTop (k + 1)) fun N (hN : k + 1 ≤ N) ↦ ?_)
    have hleN : ψ (χ k) + 1 ≤ ψ (χ N) := by
      have hlt : ψ (χ k) < ψ (χ N) := (hψ.comp hχ) (Nat.lt_of_succ_le hN)
      omega
    dsimp only
    gcongr
    intro m _ _
    exact le_trans (norm_nonneg _) (hx1 _)
  exact hterm.trans htail

private lemma convex_abs_interval_bound {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {S z : ℝ} (hz : |z| ≤ S) :
    |f z| ≤ |f S| + |f (-S)| + 2 * |f 0| := by
  have hS : 0 ≤ S := (abs_nonneg z).trans hz
  have hupper : ∀ y : ℝ, |y| ≤ S → f y ≤ |f S| + |f (-S)| := fun y hy ↦ by
    rcases hS.eq_or_lt with rfl | hS_pos
    · have hy0 : y = 0 := abs_nonpos_iff.1 hy
      rw [hy0, neg_zero]
      linarith [le_abs_self (f 0), abs_nonneg (f 0)]
    · set a : ℝ := (S + y) / (2 * S)
      set b : ℝ := (S - y) / (2 * S)
      have ha : 0 ≤ a := div_nonneg (by linarith [(abs_le.1 hy).1]) (by positivity)
      have hb : 0 ≤ b := div_nonneg (by linarith [(abs_le.1 hy).2]) (by positivity)
      have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
      have hcomb : a * S + b * (-S) = y := by dsimp [a, b]; field_simp; ring
      have hcv := hf.2 (mem_univ S) (mem_univ (-S)) ha hb hab
      simp only [smul_eq_mul, hcomb] at hcv
      have ha1 : a ≤ 1 := by dsimp [a]; rw [div_le_one (by positivity)]; linarith [(abs_le.1 hy).2]
      have hb1 : b ≤ 1 := by dsimp [b]; rw [div_le_one (by positivity)]; linarith [(abs_le.1 hy).1]
      calc f y ≤ a * f S + b * f (-S) := hcv
        _ ≤ a * |f S| + b * |f (-S)| := add_le_add
            (mul_le_mul_of_nonneg_left (le_abs_self _) ha)
            (mul_le_mul_of_nonneg_left (le_abs_self _) hb)
        _ ≤ 1 * |f S| + 1 * |f (-S)| := add_le_add
            (mul_le_mul_of_nonneg_right ha1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hb1 (abs_nonneg _))
        _ = |f S| + |f (-S)| := by ring
  have hmid := hf.2 (mem_univ z) (mem_univ (-z))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hz0 : (1 / 2 : ℝ) * z + (1 / 2 : ℝ) * (-z) = 0 := by ring
  rw [hz0] at hmid
  have hneg_le : |(-z)| ≤ S := by simpa [abs_neg] using hz
  have h1 : f z ≤ |f S| + |f (-S)| + 2 * |f 0| := by
    linarith [hupper z hz, abs_nonneg (f 0)]
  have h2 : -(|f S| + |f (-S)| + 2 * |f 0|) ≤ f z := by
    linarith [hmid, hupper (-z) hneg_le, neg_abs_le (f 0)]
  exact abs_le.2 ⟨h2, h1⟩

/-- Norm-continuity of `w ↦ ∫_Γ k(x, w(x)) dμ` on `L²(μ)` under `(\ref{functiong})` /
`(\ref{functionps})`. -/
theorem continuous_convIntegralFunctional {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {Γ : Set α} {k : α → ℝ → ℝ}
    (hk_meas : ∀ r : ℝ, Measurable (fun x ↦ k x r))
    (hk_cont : ∀ᵐ x ∂(μ.restrict Γ), Continuous (k x))
    (hk_conv : ∀ᵐ x ∂(μ.restrict Γ), ConvexOn ℝ Set.univ (k x))
    (hk_int : ∀ w : Lp ℝ 2 μ, Integrable (fun x ↦ k x (w x)) (μ.restrict Γ)) :
    Continuous (convIntegralFunctional μ Γ k) := by
  rw [continuous_iff_seqContinuous]
  intro u w hu_lim
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ι, SLp, hι_mono, hι_ae⟩ := exists_subseq_ae_tendsto_and_dominated_L2
    (hu_lim.comp hns)
  refine ⟨ι, ?_⟩
  let bound : α → ℝ := fun x ↦ |k x (SLp x)| + |k x ((-SLp) x)| + 2 * |k x 0|
  have hbound_int : Integrable bound (μ.restrict Γ) := by
    refine ((hk_int SLp).norm.add (hk_int (-SLp)).norm).add
      (((hk_int 0).norm.const_mul 2).congr ?_)
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 μ)] with x hx
    change 2 * ‖k x ((0 : Lp ℝ 2 μ) x)‖ = 2 * |k x 0|
    rw [hx, Pi.zero_apply, Real.norm_eq_abs]
  have hF_meas : ∀ r : ℕ, AEStronglyMeasurable (fun x ↦ k x (u (ns (ι r)) x)) (μ.restrict Γ) :=
    fun r ↦ aestronglyMeasurable_caratheodory hk_meas hk_cont
      ((Lp.aestronglyMeasurable _).mono_measure Measure.restrict_le_self)
  have hF_bound : ∀ r : ℕ, ∀ᵐ x ∂(μ.restrict Γ), ‖k x (u (ns (ι r)) x)‖ ≤ bound x := fun r ↦ by
    filter_upwards [hk_conv, ae_restrict_of_ae hι_ae,
      ae_restrict_of_ae (Lp.coeFn_neg SLp)] with x hx_cv ⟨hx_le, _⟩ hx_neg
    dsimp only [bound]
    rw [hx_neg, Pi.neg_apply, Real.norm_eq_abs]
    exact convex_abs_interval_bound hx_cv (hx_le r)
  have hF_lim : ∀ᵐ x ∂(μ.restrict Γ),
      Tendsto (fun r ↦ k x (u (ns (ι r)) x)) atTop (𝓝 (k x (w x))) := by
    filter_upwards [hk_cont, ae_restrict_of_ae hι_ae] with x hx_c ⟨_, hx_lim⟩
    exact (hx_c.tendsto (w x)).comp hx_lim
  exact tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim

end IntegralFunctionals

end Papers.arxiv_2309_04609
