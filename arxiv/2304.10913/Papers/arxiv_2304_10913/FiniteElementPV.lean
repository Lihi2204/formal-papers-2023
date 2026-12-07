module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth L. Mansfield, "On discrete
   analogues of potential vorticity for variational shallow water systems", arXiv:2304.10913,
   https://arxiv.org/abs/2304.10913v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10913.FiniteElementPVDefs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# 2D Space-Time Finite Element Potential Vorticity Identities

Formalization of the space-time and semi-discrete Finite Element potential vorticity identities
from Section 3 of Elizabeth L. Mansfield, *On discrete analogues of potential vorticity for
variational shallow water systems* (`arXiv:2304.10913v1`, `PotVortPrePr-FEMv2.tex` lines
513–542), proved unconditionally under standard Lean axioms:

1. **Space-Time Finite Element Potential Vorticity Identity (`\label{mainFEPV}`, lines 513–521)**:
   2D conforming simplicial mesh × time slab `[t_n, t_{n+1}]` weak Noether balance with repaired
   spatial facet jump density `L - Δ ∂L/∂Δ`.
2. **Integral Mean Value Theorem and Continuum Limit (`\label{mainFEPV2}`, lines 524–542)**:
   Mean-value identity `exists_intervalIntegral_eq_mul_of_continuousOn` on `[t_n, t_{n+1}]` and
   continuum time-step limit `t_{n+1} → t_n⁺` yielding the semi-discrete Finite Element potential
   vorticity identity `fe_relabelling_pv_continuum_limit`.

## Main declarations

* `Papers.arxiv_2304_10913.relabelling_noether_pointwise`,
  `Papers.arxiv_2304_10913.setIntegral_simplex_ham_div`,
  `Papers.arxiv_2304_10913.continuous_facetJump_sum`,
  `Papers.arxiv_2304_10913.continuous_fePVResidualIntegrand_embed2DT`,
  `Papers.arxiv_2304_10913.fe_relabelling_pv_identity`.
* `Papers.arxiv_2304_10913.exists_intervalIntegral_eq_mul_of_continuousOn`,
  `Papers.arxiv_2304_10913.tendsto_inv_mul_intervalIntegral_of_continuous`,
  `Papers.arxiv_2304_10913.hasDerivAt_setIntegral_compact_embed2DT`,
  `Papers.arxiv_2304_10913.fe_relabelling_pv_continuum_limit`.

## Source correspondence

* `PotVortPrePr-FEMv2.tex`:
  * Lines 513–521: `relabelling_noether_pointwise`,
    `setIntegral_simplex_ham_div`, `fe_relabelling_pv_identity`.
  * Lines 524–542: `exists_intervalIntegral_eq_mul_of_continuousOn`,
    `fe_relabelling_pv_continuum_limit`.

## Formalization Notes

* Lines 519, 541 (`PotVortPrePr-FEMv2.tex`): the spatial facet jump integrand writes
  `[[L + Δ ∂L/∂Δ]]`; repaired to `[[L - Δ ∂L/∂Δ]]` via `reducedHamDensity`.
-/

public section

namespace Papers.arxiv_2304_10913

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal RealInnerProductSpace Topology

/-! ### 1. 2D Conforming Spatial Mesh × Time Slab & FE PV Identity -/

section FiniteElementPVSlab

lemma relabelling_noether_pointwise {L_red : RedLagSpace → ℝ} {x y : ℝ × ℝ × ℝ → ℝ}
    {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hL : ContDiff ℝ 2 L_red) (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hφ : ContDiff ℝ 2 φ) :
    fePVResidualIntegrand L_red x y φ p +
      pdT (fePVMomentumIntegrand L_red x y φ) p +
      (pdA (fun q ↦ reducedHamDensity L_red x y q * labelPartialB φ (q.1, q.2.1)) p -
       pdB (fun q ↦ reducedHamDensity L_red x y q * labelPartialA φ (q.1, q.2.1)) p) = 0 := by
  let ξa : ℝ × ℝ × ℝ → ℝ := fun q ↦ labelPartialB φ (q.1, q.2.1)
  let ξb : ℝ × ℝ × ℝ → ℝ := fun q ↦ -labelPartialA φ (q.1, q.2.1)
  have hpAB : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hξa_c1 : ContDiff ℝ 1 ξa := (contDiff_labelPartialB hφ).comp hpAB
  have hξb_c1 : ContDiff ℝ 1 ξb := ((contDiff_labelPartialA hφ).comp hpAB).neg
  have hL_d : ∀ q, DifferentiableAt ℝ L_red (redJet x y q) :=
    fun q ↦ hL.differentiable (by decide) _
  have hcrit := relabelling_noetherCrit3D_eq_zero (hL_d p)
    (relabelling_infinitesimals_divergence_free hφ.contDiffAt)
    (pdT_of_indep ((contDiff_labelPartialB hφ).differentiable one_ne_zero) p)
    (pdT_of_indep ((contDiff_labelPartialA hφ).neg.differentiable one_ne_zero) p)
  have hL_lift_c2 : ContDiff ℝ 2 (reducedLagrangianLift L_red) := by
    rw [funext (reducedLagrangianLift_def L_red)]
    exact hL.comp (by fun_prop : ContDiff ℝ 2 fun u : Jet3DSpace ↦
      (u.2.1.1, u.2.1.2, u.2.2.1.1 * u.2.2.2.2.1 - u.2.2.1.2.1 * u.2.2.2.1,
        u.2.2.1.2.2, u.2.2.2.2.2))
  have hpΔ_c1 := (contDiff_redPartialDelta hL (n := 1)).comp (contDiff_redJet hx hy (n := 1))
  have hpxt_c1 := (contDiff_redPartialXt hL (n := 1)).comp (contDiff_redJet hx hy (n := 1))
  have hpyt_c1 := (contDiff_redPartialYt hL (n := 1)).comp (contDiff_redJet hx hy (n := 1))
  obtain ⟨hxa_eq, hxb_eq, hxt_eq, hya_eq, hyb_eq, hyt_eq⟩ := swPartials_reducedLagrangianLift hL_d
  have h0_diff : DifferentiableAt ℝ (0 : ℝ × ℝ × ℝ → ℝ) p := differentiableAt_const (0 : ℝ)
  have hid := noether_identity_3D
    (hL_lift_c2.differentiable (by decide) (jet3D x y p)) hx.contDiffAt hy.contDiffAt
    (hξa_c1.differentiable one_ne_zero p) (hξb_c1.differentiable one_ne_zero p)
    h0_diff h0_diff h0_diff
    (hxa_eq ▸ ((contDiff_pdB hy).mul hpΔ_c1).differentiable one_ne_zero p)
    (hxb_eq ▸ ((contDiff_pdA hy).neg.mul hpΔ_c1).differentiable one_ne_zero p)
    (hxt_eq ▸ hpxt_c1.differentiable one_ne_zero p)
    (hya_eq ▸ ((contDiff_pdB hx).neg.mul hpΔ_c1).differentiable one_ne_zero p)
    (hyb_eq ▸ ((contDiff_pdA hx).mul hpΔ_c1).differentiable one_ne_zero p)
    (hyt_eq ▸ hpyt_c1.differentiable one_ne_zero p)
  have hfluxA : flux3DA (reducedLagrangianLift L_red) ξa ξb 0 0 0 x y =
      fun q ↦ reducedHamDensity L_red x y q * labelPartialB φ (q.1, q.2.1) := by
    ext q; obtain ⟨_, _, _, _, _, hxa, _, _, hya, _, _⟩ := reduced_lagrangian_partials (hL_d q)
    simp only [flux3DA_def, char3DX_def, char3DY_def, reducedHamDensity_def, jacDelta_def,
      reducedLagrangianLift_jet3D, hxa, hya, ξa, ξb, Pi.zero_apply]; ring
  have hfluxB : flux3DB (reducedLagrangianLift L_red) ξa ξb 0 0 0 x y =
      fun q ↦ -(reducedHamDensity L_red x y q * labelPartialA φ (q.1, q.2.1)) := by
    ext q; obtain ⟨_, _, _, _, _, _, hxb, _, _, hyb, _⟩ := reduced_lagrangian_partials (hL_d q)
    simp only [flux3DB_def, char3DX_def, char3DY_def, reducedHamDensity_def, jacDelta_def,
      reducedLagrangianLift_jet3D, hxb, hyb, ξa, ξb, Pi.zero_apply]; ring
  have hfluxT : flux3DT (reducedLagrangianLift L_red) ξa ξb 0 0 0 x y =
      fePVMomentumIntegrand L_red x y φ := by
    ext q; obtain ⟨_, _, _, _, _, _, _, hxt, _, _, hyt⟩ := reduced_lagrangian_partials (hL_d q)
    simp only [flux3DT_def, char3DX_def, char3DY_def, fePVMomentumIntegrand_def,
      hxt, hyt, ξa, ξb, Pi.zero_apply]; ring
  have hB_diff :=
    ((contDiff_reducedHamDensity hL hx hy).mul ((contDiff_labelPartialA hφ).comp hpAB)
      |>.differentiable one_ne_zero p)
  have hpdB_neg :
      pdB (fun q ↦ -(reducedHamDensity L_red x y q * labelPartialA φ (q.1, q.2.1))) p =
        -pdB (fun q ↦ reducedHamDensity L_red x y q * labelPartialA φ (q.1, q.2.1)) p := by
    rw [pdB_def, pdB_def,
      show (fun q ↦ -(reducedHamDensity L_red x y q * labelPartialA φ (q.1, q.2.1))) =
        -(fun q ↦ reducedHamDensity L_red x y q *
          (labelPartialA φ ∘ fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1)) q) from rfl,
      hB_diff.hasFDerivAt.neg.fderiv]
    simp
  rw [hcrit, hfluxA, hfluxB, hfluxT, hpdB_neg] at hid
  have hEL_eq : eulerLagrange3DX (reducedLagrangianLift L_red) x y p * char3DX ξa ξb 0 0 x p +
      eulerLagrange3DY (reducedLagrangianLift L_red) x y p * char3DY ξa ξb 0 0 y p =
      fePVResidualIntegrand L_red x y φ p := by
    simp only [char3DX_def, char3DY_def, fePVResidualIntegrand_def, ξa, ξb, Pi.zero_apply]; ring
  linarith

lemma setIntegral_simplex_ham_div
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    {L_red : RedLagSpace → ℝ} {x y : ℝ × ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ} (t : ℝ)
    (hL : ContDiff ℝ 2 L_red) (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hφ : ContDiff ℝ 2 φ) :
    ∫ z in T.closedInterior,
        (pdA (fun q ↦ reducedHamDensity L_red x y q * labelPartialB φ (q.1, q.2.1))
          (embed2DT z t) -
         pdB (fun q ↦ reducedHamDensity L_red x y q * labelPartialA φ (q.1, q.2.1))
          (embed2DT z t)) =
      ∑ i : Fin 3,
        ∫ z in FiniteElement.simplexFace T i,
          reducedHamDensity L_red x y (embed2DT z t) *
            ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫ ∂μHE[1] := by
  have hpAB : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hFA_c1 := (contDiff_reducedHamDensity hL hx hy).mul ((contDiff_labelPartialB hφ).comp hpAB)
  have hFB_c1 := (contDiff_reducedHamDensity hL hx hy).mul ((contDiff_labelPartialA hφ).comp hpAB)
  let g₁ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ reducedHamDensity L_red x y (embed2DT z t) * labelPartialB φ (z 0, z 1)
  let g₂ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ reducedHamDensity L_red x y (embed2DT z t) * labelPartialA φ (z 0, z 1)
  have hg₁_eq : g₁ = fun z ↦
      (fun q ↦ reducedHamDensity L_red x y q * labelPartialB φ (q.1, q.2.1)) (embed2DT z t) :=
    funext fun z ↦ by simp [g₁, embed2DT_def]
  have hg₂_eq : g₂ = fun z ↦
      (fun q ↦ reducedHamDensity L_red x y q * labelPartialA φ (q.1, q.2.1)) (embed2DT z t) :=
    funext fun z ↦ by simp [g₂, embed2DT_def]
  have hg₁_c1 : ContDiff ℝ 1 g₁ := hg₁_eq ▸ contDiff_comp_embed2DT_space hFA_c1 t
  have hg₂_c1 : ContDiff ℝ 1 g₂ := hg₂_eq ▸ contDiff_comp_embed2DT_space hFB_c1 t
  have hgg₁ := FiniteElement.setIntegral_simplex_closedInterior_fderiv_apply T hg₁_c1
    (EuclideanSpace.single 0 1)
  have hgg₂ := FiniteElement.setIntegral_simplex_closedInterior_fderiv_apply T hg₂_c1
    (EuclideanSpace.single 1 1)
  have hfd₁ : (fun z ↦ fderiv ℝ g₁ z (EuclideanSpace.single 0 1)) =
      fun z ↦ pdA (fun q ↦ reducedHamDensity L_red x y q * labelPartialB φ (q.1, q.2.1))
        (embed2DT z t) := funext fun z ↦ by
    simpa [hg₁_eq] using fderiv_comp_embed2DT_single (hFA_c1.differentiable one_ne_zero _) 0
  have hfd₂ : (fun z ↦ fderiv ℝ g₂ z (EuclideanSpace.single 1 1)) =
      fun z ↦ pdB (fun q ↦ reducedHamDensity L_red x y q * labelPartialA φ (q.1, q.2.1))
        (embed2DT z t) := funext fun z ↦ by
    simpa [hg₂_eq] using fderiv_comp_embed2DT_single (hFB_c1.differentiable one_ne_zero _) 1
  have hint₁ : IntegrableOn
      (fun z ↦ pdA (fun q ↦ reducedHamDensity L_red x y q * labelPartialB φ (q.1, q.2.1))
        (embed2DT z t)) T.closedInterior volume :=
    integrableOn_closedInterior_of_continuous T
      (contDiff_comp_embed2DT_space (contDiff_pdA hFA_c1) t).continuous
  have hint₂ : IntegrableOn
      (fun z ↦ pdB (fun q ↦ reducedHamDensity L_red x y q * labelPartialA φ (q.1, q.2.1))
        (embed2DT z t)) T.closedInterior volume :=
    integrableOn_closedInterior_of_continuous T
      (contDiff_comp_embed2DT_space (contDiff_pdB hFB_c1) t).continuous
  rw [integral_sub hint₁ hint₂, ← hfd₁, ← hfd₂, hgg₁, hgg₂, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hface_int₁ := integrableOn_simplexFace_of_continuous T i hg₁_c1.continuous
  have hface_int₂ := integrableOn_simplexFace_of_continuous T i hg₂_c1.continuous
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub
    (hface_int₁.const_mul _) (hface_int₂.const_mul _)]
  refine setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace T i) fun z _ ↦ ?_
  simp only [g₁, g₂, EuclideanSpace.inner_single_left, one_mul, RCLike.conj_to_real,
    inner_relabellingTangent2D]; ring

lemma continuous_facetJump_sum
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {L_red : RedLagSpace → ℝ}
    {X Y : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ × ℝ × ℝ → ℝ}
    {φ : ℝ × ℝ → ℝ} (hL : ContDiff ℝ 2 L_red)
    (hX : ∀ T ∈ mesh, ContDiff ℝ 2 (X T)) (hY : ∀ T ∈ mesh, ContDiff ℝ 2 (Y T))
    (hφ : ContDiff ℝ 2 φ) {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2} (hT : T ∈ mesh) :
    Continuous (fun t ↦ ∑ i : Fin 3, ∫ z in FiniteElement.simplexFace T i,
      orientedFacetJump hmesh (fun S ↦ reducedHamDensity L_red (X S) (Y S)) T i z t *
        ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫ ∂μHE[1]) := by
  have htan_cont := continuous_relabellingTangent2D hφ
  refine continuous_finset_sum Finset.univ fun i _ ↦ ?_
  have : IsFiniteMeasure ((μHE[1]).restrict (FiniteElement.simplexFace T i)) :=
    ⟨by simp [FiniteElement.euclideanHausdorffMeasure_simplexFace_lt_top T i]⟩
  refine continuous_setIntegral_compact (FiniteElement.isCompact_simplexFace T i) ?_
  by_cases hp : (T, i) ∈ FiniteElement.interiorMeshFacets Ω mesh
  · have hq1 : (hmesh.interiorPartner (T, i)).1 ∈ mesh :=
      (FiniteElement.mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hp).1).1
    simp_rw [orientedFacetJump_def, hp, ite_true]
    exact (((contDiff_comp_embed2DT_uncurry
      (contDiff_reducedHamDensity hL (hX T hT) (hY T hT))).continuous.sub
      (contDiff_comp_embed2DT_uncurry
        (contDiff_reducedHamDensity hL (hX _ hq1) (hY _ hq1))).continuous).div_const 2).mul
      ((htan_cont.comp continuous_snd).inner continuous_const)
  · simp_rw [orientedFacetJump_def, hp, ite_false]
    exact (contDiff_comp_embed2DT_uncurry
      (contDiff_reducedHamDensity hL (hX T hT) (hY T hT))).continuous.mul
      ((htan_cont.comp continuous_snd).inner continuous_const)

lemma continuous_fePVResidualIntegrand_embed2DT
    {L_red : RedLagSpace → ℝ} {x y : ℝ × ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ}
    (hL : ContDiff ℝ 2 L_red) (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hφ : ContDiff ℝ 2 φ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      fePVResidualIntegrand L_red x y φ (embed2DT p.2 p.1)) := by
  simp_rw [embed2DT_def]
  exact (continuous_fePVResidualIntegrand hL hx hy hφ).comp
    (((EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp continuous_snd).prodMk
      (((EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp continuous_snd).prodMk continuous_fst))

/-- **Repaired Space-Time Finite Element Potential Vorticity Identity** (`\label{mainFEPV}`,
L513–521): on any 2D conforming simplicial triangulation `mesh` of `Ω ⊆ EuclideanSpace ℝ (Fin 2)`
and time slab `[t_n, t_{n+1}]`, the sum over all mesh elements `T ∈ mesh` of the space-time
Euler–Lagrange residual integral, the temporal slab momentum difference, and the oriented spatial
facet jump integral of `L - Δ ∂L/∂Δ` vanishes identically for any smooth `φ` and piecewise smooth
`(X, Y)`. -/
theorem fe_relabelling_pv_identity
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {L_red : RedLagSpace → ℝ}
    {X Y : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ × ℝ × ℝ → ℝ}
    {φ : ℝ × ℝ → ℝ} {t_n t_np1 : ℝ}
    (hL : ContDiff ℝ 2 L_red)
    (hX : ∀ T ∈ mesh, ContDiff ℝ 2 (X T)) (hY : ∀ T ∈ mesh, ContDiff ℝ 2 (Y T))
    (hφ : ContDiff ℝ 2 φ) :
    ∑ T ∈ mesh,
      ((∫ t in t_n..t_np1, ∫ z in T.closedInterior,
          fePVResidualIntegrand L_red (X T) (Y T) φ (embed2DT z t)) +
       ((∫ z in T.closedInterior,
          fePVMomentumIntegrand L_red (X T) (Y T) φ (embed2DT z t_np1)) -
        (∫ z in T.closedInterior,
          fePVMomentumIntegrand L_red (X T) (Y T) φ (embed2DT z t_n))) +
       (∫ t in t_n..t_np1, ∑ i : Fin 3,
         ∫ z in FiniteElement.simplexFace T i,
           orientedFacetJump hmesh (fun S ↦ reducedHamDensity L_red (X S) (Y S)) T i z t *
             ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫
             ∂μHE[1])) = 0 := by
  have hpAB : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have htan_cont := continuous_relabellingTangent2D hφ
  have hfacet_swap :
      ∑ T ∈ mesh, (∫ t in t_n..t_np1, ∑ i : Fin 3,
        ∫ z in FiniteElement.simplexFace T i,
          orientedFacetJump hmesh (fun S ↦ reducedHamDensity L_red (X S) (Y S)) T i z t *
            ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫ ∂μHE[1]) =
      ∑ T ∈ mesh, (∫ t in t_n..t_np1, ∑ i : Fin 3,
        ∫ z in FiniteElement.simplexFace T i,
          reducedHamDensity L_red (X T) (Y T) (embed2DT z t) *
            ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫ ∂μHE[1]) := by
    rw [← intervalIntegral_finset_sum mesh fun T hT ↦
        (continuous_facetJump_sum hmesh hL hX hY hφ hT).intervalIntegrable t_n t_np1,
      ← intervalIntegral_finset_sum mesh fun T hT ↦ Continuous.intervalIntegrable
        (continuous_finset_sum Finset.univ fun i _ ↦ by
          have : IsFiniteMeasure ((μHE[1]).restrict (FiniteElement.simplexFace T i)) :=
            ⟨by simp [FiniteElement.euclideanHausdorffMeasure_simplexFace_lt_top T i]⟩
          exact continuous_setIntegral_compact (FiniteElement.isCompact_simplexFace T i)
            ((contDiff_comp_embed2DT_uncurry
              (contDiff_reducedHamDensity hL (hX T hT) (hY T hT))).continuous.mul
              ((htan_cont.comp continuous_snd).inner continuous_const))) t_n t_np1]
    exact intervalIntegral.integral_congr fun t _ ↦ sum_facet_orientedFacetJump_eq hmesh t
      (fun S hS ↦ (contDiff_comp_embed2DT_space
        (contDiff_reducedHamDensity hL (hX S hS) (hY S hS)) t).continuous) htan_cont
  simp only [Finset.sum_add_distrib]
  rw [hfacet_swap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  have : IsFiniteMeasure (volume.restrict T.closedInterior) :=
    ⟨by simp [(FiniteElement.isCompact_closedInterior T).measure_lt_top]⟩
  have hM_c1 := contDiff_fePVMomentumIntegrand hL (hX T hT) (hY T hT) hφ (n := 1)
  have hM_sub :
      (∫ z in T.closedInterior, fePVMomentumIntegrand L_red (X T) (Y T) φ (embed2DT z t_np1)) -
        (∫ z in T.closedInterior, fePVMomentumIntegrand L_red (X T) (Y T) φ (embed2DT z t_n)) =
      ∫ t in t_n..t_np1, ∫ z in T.closedInterior,
        pdT (fePVMomentumIntegrand L_red (X T) (Y T) φ) (embed2DT z t) := by
    rw [← integral_sub
      (integrableOn_closedInterior_of_continuous T
        (contDiff_comp_embed2DT_space hM_c1 t_np1).continuous)
      (integrableOn_closedInterior_of_continuous T
        (contDiff_comp_embed2DT_space hM_c1 t_n).continuous)]
    have hftc : ∀ z ∈ T.closedInterior,
        fePVMomentumIntegrand L_red (X T) (Y T) φ (embed2DT z t_np1) -
          fePVMomentumIntegrand L_red (X T) (Y T) φ (embed2DT z t_n) =
        ∫ t in t_n..t_np1, pdT (fePVMomentumIntegrand L_red (X T) (Y T) φ) (embed2DT z t) := by
      intro z _
      have hdeq : (deriv fun s ↦ fePVMomentumIntegrand L_red (X T) (Y T) φ (embed2DT z s)) =
          fun t ↦ pdT (fePVMomentumIntegrand L_red (X T) (Y T) φ) (embed2DT z t) :=
        funext fun t ↦ deriv_comp_embed2DT (hM_c1.differentiable one_ne_zero _)
      have hcont_d : Continuous
          (deriv fun s ↦ fePVMomentumIntegrand L_red (X T) (Y T) φ (embed2DT z s)) := by
        rw [hdeq]
        exact (contDiff_comp_embed2DT_uncurry (contDiff_pdT hM_c1)).continuous.comp
          (continuous_id.prodMk continuous_const)
      rw [← intervalIntegral.integral_deriv_eq_sub
        (fun t _ ↦
          (hasDerivAt_comp_embed2DT (hM_c1.differentiable one_ne_zero _)).differentiableAt)
        (hcont_d.intervalIntegrable t_n t_np1), hdeq]
    rw [setIntegral_congr_fun (FiniteElement.isCompact_closedInterior T).measurableSet hftc]
    have hprod_int : Integrable (Function.uncurry fun t z ↦
        pdT (fePVMomentumIntegrand L_red (X T) (Y T) φ) (embed2DT z t))
        ((volume.restrict (uIoc t_n t_np1)).prod (volume.restrict T.closedInterior)) := by
      have hio : IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          pdT (fePVMomentumIntegrand L_red (X T) (Y T) φ) (embed2DT p.2 p.1))
          (uIoc t_n t_np1 ×ˢ T.closedInterior) (volume.prod volume) :=
        ((contDiff_comp_embed2DT_uncurry
          (contDiff_pdT hM_c1)).continuous.continuousOn.integrableOn_compact
          (isCompact_uIcc.prod (FiniteElement.isCompact_closedInterior T))).mono_set
          (Set.prod_mono uIoc_subset_uIcc Subset.rfl)
      rwa [IntegrableOn, ← Measure.prod_restrict] at hio
    exact (MeasureTheory.intervalIntegral_integral_swap hprod_int).symm
  rw [hM_sub, intervalIntegral.integral_congr fun t _ ↦
    (setIntegral_simplex_ham_div T t hL (hX T hT) (hY T hT) hφ).symm]
  have hFA_c1 := (contDiff_reducedHamDensity hL (hX T hT) (hY T hT)).mul
    ((contDiff_labelPartialB hφ).comp hpAB)
  have hFB_c1 := (contDiff_reducedHamDensity hL (hX T hT) (hY T hT)).mul
    ((contDiff_labelPartialA hφ).comp hpAB)
  have hgRes_c := continuous_fePVResidualIntegrand_embed2DT hL (hX T hT) (hY T hT) hφ
  have hgMom_c := (contDiff_comp_embed2DT_uncurry (contDiff_pdT hM_c1)).continuous
  have hgFac_c := (contDiff_comp_embed2DT_uncurry (contDiff_pdA hFA_c1)).continuous.sub
    (contDiff_comp_embed2DT_uncurry (contDiff_pdB hFB_c1)).continuous
  have hi1 := (continuous_setIntegral_compact (μ := volume)
    (FiniteElement.isCompact_closedInterior T) (g := fun t z ↦
      fePVResidualIntegrand L_red (X T) (Y T) φ (embed2DT z t)) hgRes_c).intervalIntegrable
      (μ := volume) t_n t_np1
  have hi2 := (continuous_setIntegral_compact (μ := volume)
    (FiniteElement.isCompact_closedInterior T) (g := fun t z ↦
      pdT (fePVMomentumIntegrand L_red (X T) (Y T) φ) (embed2DT z t)) hgMom_c).intervalIntegrable
      (μ := volume) t_n t_np1
  have hi3 := (continuous_setIntegral_compact (μ := volume)
    (FiniteElement.isCompact_closedInterior T) (g := fun t z ↦
      pdA (fun q ↦ reducedHamDensity L_red (X T) (Y T) q * labelPartialB φ (q.1, q.2.1))
        (embed2DT z t) -
      pdB (fun q ↦ reducedHamDensity L_red (X T) (Y T) q * labelPartialA φ (q.1, q.2.1))
        (embed2DT z t)) hgFac_c).intervalIntegrable (μ := volume) t_n t_np1
  rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_add (hi1.add hi2) hi3]
  refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans intervalIntegral.integral_zero
  have hz1 : IntegrableOn (fun z ↦
      fePVResidualIntegrand L_red (X T) (Y T) φ (embed2DT z t)) T.closedInterior volume :=
    integrableOn_closedInterior_of_continuous T
      (hgRes_c.comp ((continuous_const (y := t)).prodMk continuous_id))
  have hz2 : IntegrableOn (fun z ↦
      pdT (fePVMomentumIntegrand L_red (X T) (Y T) φ) (embed2DT z t))
      T.closedInterior volume :=
    integrableOn_closedInterior_of_continuous T
      (hgMom_c.comp ((continuous_const (y := t)).prodMk continuous_id))
  have hz12 : IntegrableOn (fun z ↦
      fePVResidualIntegrand L_red (X T) (Y T) φ (embed2DT z t) +
      pdT (fePVMomentumIntegrand L_red (X T) (Y T) φ) (embed2DT z t)) T.closedInterior volume :=
    hz1.add hz2
  have hz3 : IntegrableOn (fun z ↦
      pdA (fun q ↦ reducedHamDensity L_red (X T) (Y T) q * labelPartialB φ (q.1, q.2.1))
        (embed2DT z t) -
      pdB (fun q ↦ reducedHamDensity L_red (X T) (Y T) q * labelPartialA φ (q.1, q.2.1))
        (embed2DT z t)) T.closedInterior volume :=
    integrableOn_closedInterior_of_continuous T
      (hgFac_c.comp ((continuous_const (y := t)).prodMk continuous_id))
  rw [← integral_add hz1 hz2, ← integral_add hz12 hz3]
  exact setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦
    relabelling_noether_pointwise hL (hX T hT) (hY T hT) hφ

end FiniteElementPVSlab

/-! ### 2. Integral Mean Value Theorem & Continuum Limit (`\label{mainFEPV2}`, L524–542) -/

section ContinuumLimit

/-- **Integral Mean Value Theorem on a Time Slab** (L526–528):
for `t_n < t_{n+1}` and `F : ℝ → ℝ` continuous on `[t_n, t_{n+1}]`, there exists
`τ ∈ (t_n, t_{n+1})` such that `∫ t in t_n..t_{n+1}, F t = (t_np1 - t_n) * F τ`. -/
theorem exists_intervalIntegral_eq_mul_of_continuousOn {F : ℝ → ℝ} {t_n t_np1 : ℝ}
    (ht : t_n < t_np1) (hF : ContinuousOn F (Set.Icc t_n t_np1)) :
    ∃ τ ∈ Set.Ioo t_n t_np1, ∫ t in t_n..t_np1, F t = (t_np1 - t_n) * F τ := by
  let G : ℝ → ℝ := fun t ↦ ∫ s in t_n..t, F s
  have hG_cont : ContinuousOn G (Set.Icc t_n t_np1) :=
    (intervalIntegral.continuousOn_primitive_Icc hF.integrableOn_Icc).congr fun x hx ↦ by
      change ∫ s in t_n..x, F s = ∫ s in Set.Icc t_n x, F s
      rw [intervalIntegral.integral_of_le hx.1, MeasureTheory.integral_Icc_eq_integral_Ioc]
  obtain ⟨τ, hτ, hslope⟩ := exists_hasDerivAt_eq_slope G F ht hG_cont fun τ hτ ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hF.mono (Set.Icc_subset_Icc_right hτ.2.le)).intervalIntegrable_of_Icc hτ.1.le)
      ((hF.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ hτ)
      (hF.continuousAt (Filter.mem_of_superset (Ioo_mem_nhds hτ.1 hτ.2) Set.Ioo_subset_Icc_self))
  refine ⟨τ, hτ, ?_⟩
  change G t_np1 = (t_np1 - t_n) * F τ
  rw [hslope, show G t_n = 0 from intervalIntegral.integral_same, sub_zero,
    mul_div_cancel₀ _ (sub_ne_zero.mpr ht.ne')]

lemma tendsto_inv_mul_intervalIntegral_of_continuous {F : ℝ → ℝ}
    (hF : Continuous F) (t_n : ℝ) :
    Tendsto (fun t ↦ (t - t_n)⁻¹ * ∫ s in t_n..t, F s) (𝓝[>] t_n) (𝓝 (F t_n)) := by
  have h_ex : ∀ t, ∃ τ, t_n < t →
      τ ∈ Set.Ioo t_n t ∧ (t - t_n)⁻¹ * ∫ s in t_n..t, F s = F τ := fun t ↦ by
    by_cases ht : t_n < t
    · obtain ⟨τ, hτ, heq⟩ := exists_intervalIntegral_eq_mul_of_continuousOn ht hF.continuousOn
      exact ⟨τ, fun _ ↦
        ⟨hτ, by rw [heq, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr ht.ne'), one_mul]⟩⟩
    · exact ⟨t_n, fun h ↦ absurd h ht⟩
  choose τ hτ_spec using h_ex
  have hτ_mem : ∀ᶠ t in 𝓝[>] t_n, τ t ∈ Set.Ioo t_n t := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t_n < t); exact (hτ_spec t ht).1
  refine (hF.continuousAt.tendsto.comp (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds continuousWithinAt_id
    (hτ_mem.mono fun _ h ↦ h.1.le) (hτ_mem.mono fun _ h ↦ h.2.le))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t_n < t); exact (hτ_spec t ht).2.symm

lemma hasDerivAt_setIntegral_compact_embed2DT
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ z in K, g (embed2DT z t))
      (∫ z in K, pdT g (embed2DT z t₀)) t₀ := by
  let f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t z ↦ g (embed2DT z t)
  have hd := (hasFDerivAt_integral_of_contDiffOn (μ := volume.restrict K) (f := f) (x₀ := t₀)
    univ_mem hK (by simp only [Measure.restrict_apply_self, ne_eq]; exact hK.measure_lt_top.ne)
    Subset.rfl (contDiff_comp_embed2DT_uncurry hg).contDiffOn).hasDerivAt
  rw [Measure.restrict_restrict_of_subset Subset.rfl] at hd
  refine hd.congr_deriv ?_
  rw [ContinuousLinearMap.integral_apply]
  · refine setIntegral_congr_fun hK.measurableSet fun z _ ↦ ?_
    have h1 :=
      (hasDerivAt_comp_embed2DT (hg.differentiable one_ne_zero (embed2DT z t₀))).hasFDerivAt
    change (fderiv ℝ (fun s ↦ f s z) t₀) 1 = pdT g (embed2DT z t₀)
    rw [h1.fderiv]; simp
  · have heq : (fun z ↦ fderiv ℝ (fun s ↦ f s z) t₀) =
        fun z ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (pdT g (embed2DT z t₀)) := by
      refine funext fun z ↦ ContinuousLinearMap.ext fun u ↦ ?_
      have h1 :=
        (hasDerivAt_comp_embed2DT (hg.differentiable one_ne_zero (embed2DT z t₀))).hasFDerivAt
      change (fderiv ℝ (fun s ↦ f s z) t₀) u = _
      rw [h1.fderiv]; simp
    rw [heq]
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp (contDiff_comp_embed2DT_space
      (contDiff_pdT hg) t₀).continuous).continuousOn.integrableOn_compact hK

/-- **Semi-Discrete Finite Element Potential Vorticity Identity** (`\label{mainFEPV2}`,
L531–542): dividing `fe_relabelling_pv_identity` on `[t_n, t_{n+1}]` by `t_{n+1} - t_n` and
taking the continuum time-step limit `t_{n+1} → t_n⁺` via
`exists_intervalIntegral_eq_mul_of_continuousOn` yields the semi-discrete FE potential vorticity
identity at time `t_n`. -/
theorem fe_relabelling_pv_continuum_limit
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {L_red : RedLagSpace → ℝ}
    {X Y : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ × ℝ × ℝ → ℝ}
    {φ : ℝ × ℝ → ℝ} (t_n : ℝ)
    (hL : ContDiff ℝ 2 L_red)
    (hX : ∀ T ∈ mesh, ContDiff ℝ 2 (X T))
    (hY : ∀ T ∈ mesh, ContDiff ℝ 2 (Y T))
    (hφ : ContDiff ℝ 2 φ) :
    ∑ T ∈ mesh,
      ((∫ z in T.closedInterior,
          fePVResidualIntegrand L_red (X T) (Y T) φ (embed2DT z t_n)) +
       deriv (fun t ↦ ∫ z in T.closedInterior,
          fePVMomentumIntegrand L_red (X T) (Y T) φ (embed2DT z t)) t_n +
       (∑ i : Fin 3,
         ∫ z in FiniteElement.simplexFace T i,
           orientedFacetJump hmesh (fun S ↦ reducedHamDensity L_red (X S) (Y S)) T i z t_n *
             ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫
             ∂μHE[1])) = 0 := by
  let R : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ → ℝ :=
    fun T t ↦ ∫ z in T.closedInterior, fePVResidualIntegrand L_red (X T) (Y T) φ (embed2DT z t)
  let M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ → ℝ :=
    fun T t ↦ ∫ z in T.closedInterior, fePVMomentumIntegrand L_red (X T) (Y T) φ (embed2DT z t)
  let F : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ → ℝ :=
    fun T t ↦ ∑ i : Fin 3, ∫ z in FiniteElement.simplexFace T i,
      orientedFacetJump hmesh (fun S ↦ reducedHamDensity L_red (X S) (Y S)) T i z t *
        ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫ ∂μHE[1]
  have hR_cont : ∀ T ∈ mesh, Continuous (R T) := fun T hT ↦ by
    have : IsFiniteMeasure (volume.restrict T.closedInterior) :=
      ⟨by simp [(FiniteElement.isCompact_closedInterior T).measure_lt_top]⟩
    exact continuous_setIntegral_compact (FiniteElement.isCompact_closedInterior T)
      (continuous_fePVResidualIntegrand_embed2DT hL (hX T hT) (hY T hT) hφ)
  have hlim_M : ∀ T ∈ mesh,
      Tendsto (fun t ↦ (t - t_n)⁻¹ * (M T t - M T t_n)) (𝓝[>] t_n) (𝓝 (deriv (M T) t_n)) := by
    intro T hT
    have hd := (hasDerivAt_setIntegral_compact_embed2DT (FiniteElement.isCompact_closedInterior T)
      (contDiff_fePVMomentumIntegrand hL (hX T hT) (hY T hT) hφ (n := 1)) t_n).differentiableAt
    refine ((hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
      (nhdsWithin_mono t_n (fun _ hx ↦ ne_of_gt hx))).congr fun t ↦ ?_
    rw [slope_def_field, div_eq_inv_mul]
  have hlim_sum := tendsto_finset_sum_nhds mesh fun T hT ↦
    ((tendsto_inv_mul_intervalIntegral_of_continuous (hR_cont T hT) t_n).add (hlim_M T hT)).add
      (tendsto_inv_mul_intervalIntegral_of_continuous
        (continuous_facetJump_sum hmesh hL hX hY hφ hT) t_n)
  have hzero : (fun t ↦ ∑ T ∈ mesh,
      (((t - t_n)⁻¹ * ∫ s in t_n..t, R T s) +
       (t - t_n)⁻¹ * (M T t - M T t_n) +
       ((t - t_n)⁻¹ * ∫ s in t_n..t, F T s))) = fun _ ↦ (0 : ℝ) := by
    ext t
    have hmul : (t - t_n)⁻¹ * ∑ T ∈ mesh,
        ((∫ s in t_n..t, R T s) + (M T t - M T t_n) + (∫ s in t_n..t, F T s)) = 0 := by
      rw [fe_relabelling_pv_identity hmesh (t_n := t_n) (t_np1 := t) hL hX hY hφ, mul_zero]
    simp only [Finset.mul_sum, mul_add] at hmul; exact hmul
  rw [hzero] at hlim_sum
  exact tendsto_nhds_unique hlim_sum tendsto_const_nhds

end ContinuumLimit

end Papers.arxiv_2304_10913
