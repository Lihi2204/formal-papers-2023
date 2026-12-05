module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth L. Mansfield, "On discrete
   analogues of potential vorticity for variational shallow water systems", arXiv:2304.10913,
   https://arxiv.org/abs/2304.10913v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10913.FiniteElementPVEquiv
public import Papers.arxiv_2304_10913.SemiGeostrophicPV

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Extended 4-Field Finite Element PV Definitions and Local Calculus Helpers

Definitions, local simplex divergence / parametric derivative tools, regularity propagation, and
pointwise relabelling Noether identity supporting Section 3 (line 546) of Elizabeth L. Mansfield,
*On discrete analogues of potential vorticity for variational shallow water systems*
(`arXiv:2304.10913v2`, `PotVortPrePr-FEMv2.tex`), proved unconditionally under standard Lean
axioms:

1. **Local Simplex Divergence & Parametric Time Derivatives**:
   `setIntegral_simplex_closedInterior_fderiv_apply_of_contDiffAt` (via smooth bump cutoffs
   from `TauCeti.Analysis.Calculus.BumpFunction.Cutoff`),
   `hasDerivAt_setIntegral_compact_embed2DT_of_contDiffAt`, `continuousOn_setIntegral_compact`,
   and `tendsto_inv_mul_intervalIntegral_of_continuousOn`.
2. **4-Field Finite Element Integrands (`\label{mainFEPV}`–`\label{mainFEPV2}`, line 546)**:
   `extHamDensity`, `feExtPVResidualIntegrand`, `feExtPVMomentumIntegrand`.
3. **Pointwise Relabelling Noether Identity**:
   `relabelling_ext_noether_pointwise`, derived directly from `ext_smooth_linear_momentum_a`,
   `ext_smooth_linear_momentum_b`, and `relabelling_infinitesimals_divergence_free`.

## Main declarations

* `Papers.arxiv_2304_10913.setIntegral_simplex_closedInterior_fderiv_apply_of_contDiffAt`,
  `Papers.arxiv_2304_10913.hasDerivAt_setIntegral_compact_embed2DT_of_contDiffAt`,
  `Papers.arxiv_2304_10913.continuousOn_setIntegral_compact`.
* `Papers.arxiv_2304_10913.extHamDensity`,
  `Papers.arxiv_2304_10913.feExtPVResidualIntegrand`,
  `Papers.arxiv_2304_10913.feExtPVMomentumIntegrand`,
  `Papers.arxiv_2304_10913.relabelling_ext_noether_pointwise`.

## Source correspondence

* `PotVortPrePr-FEMv2.tex`:
  * Section 3, line 546 (extending `\label{mainFEPV}`–`\label{mainFEPV2}` to 4-field systems):
    `extHamDensity`, `feExtPVResidualIntegrand`, `feExtPVMomentumIntegrand`,
    `relabelling_ext_noether_pointwise`.
-/

public section

namespace Papers.arxiv_2304_10913

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal RealInnerProductSpace Topology

/-! ### 1. Local Simplex Divergence and Parametric Differentiation -/

section LocalCalculus

/-- Local divergence identity on `T.closedInterior` when `g` is `C^1` on a neighborhood of
`T.closedInterior` (constructed via a compactly supported `C^∞` cutoff). -/
lemma setIntegral_simplex_closedInterior_fderiv_apply_of_contDiffAt
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ∀ z ∈ T.closedInterior, ContDiffAt ℝ 1 g z)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ∫ z in T.closedInterior, fderiv ℝ g z v =
      ∑ i : Fin 3, ⟪v, FiniteElement.simplexOutwardNormal T i⟫ *
        ∫ z in FiniteElement.simplexFace T i, g z ∂μHE[1] := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {z | ContDiffAt ℝ 1 g z}
  have hU : IsOpen U :=
    isOpen_iff_mem_nhds.mpr fun z (hz : ContDiffAt ℝ 1 g z) ↦ hz.eventually (by decide)
  obtain ⟨ψ, hψ_c, _, hψ_one, _, hψ_supp⟩ :=
    (FiniteElement.isCompact_closedInterior T).exists_contDiff_cutoff hU hg
  have hg_on : ContDiffOn ℝ 1 g U := fun _ hz ↦ hz.contDiffWithinAt
  have hψ_on : ContDiffOn ℝ 1 ψ U := (hψ_c.of_le (by norm_cast)).contDiffOn
  have hgtilde_c1 : ContDiff ℝ 1 (fun z ↦ ψ z * g z) := by
    simpa only [smul_eq_mul] using hg_on.contDiff_smul_of_tsupport_subset hU hψ_on hψ_supp
  have hdiv := FiniteElement.setIntegral_simplex_closedInterior_fderiv_apply T hgtilde_c1 v
  have hψ_ev : ∀ z ∈ T.closedInterior, (fun w ↦ ψ w * g w) =ᶠ[𝓝 z] g := fun z hz ↦ by
    have h1 : ψ ⁻¹' {1} ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp (hψ_one hz)
    filter_upwards [h1] with w hw
    simp [Set.mem_preimage, Set.mem_singleton_iff] at hw
    simp [hw]
  have hL_eq : (∫ z in T.closedInterior, fderiv ℝ (fun w ↦ ψ w * g w) z v) =
      ∫ z in T.closedInterior, fderiv ℝ g z v :=
    setIntegral_congr_fun (FiniteElement.isCompact_closedInterior T).measurableSet fun z hz ↦ by
      rw [(hψ_ev z hz).fderiv_eq]
  have hR_eq : ∀ i : Fin 3,
      (∫ z in FiniteElement.simplexFace T i, ψ z * g z ∂μHE[1]) =
      ∫ z in FiniteElement.simplexFace T i, g z ∂μHE[1] := fun i ↦
    setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace T i) fun z hz ↦ by
      have hzT : z ∈ T.closedInterior :=
        (FiniteElement.isCompact_closedInterior T).isClosed.frontier_subset
          (FiniteElement.frontier_closedInterior_eq_iUnion_simplexFace T ▸
            Set.mem_iUnion_of_mem i hz)
      exact (hψ_ev z hzT).eq_of_nhds
  rw [← hL_eq, hdiv]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hR_eq i]

/-- Local Leibniz differentiation under the integral over a compact set `K` when `g` is `C^1` on
`embed2DT K t₀`. -/
lemma hasDerivAt_setIntegral_compact_embed2DT_of_contDiffAt
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    {g : ℝ × ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hg : ∀ z ∈ K, ContDiffAt ℝ 1 g (embed2DT z t₀)) :
    HasDerivAt (fun t ↦ ∫ z in K, g (embed2DT z t))
      (∫ z in K, pdT g (embed2DT z t₀)) t₀ := by
  let emb : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × ℝ × ℝ := fun p ↦ embed2DT p.2 p.1
  have hemb_c : ContDiff ℝ ∞ emb := by
    simp only [emb, embed2DT_def]
    exact (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp
        contDiff_snd).prodMk
      (((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp
        contDiff_snd).prodMk contDiff_fst))
  let U : Set (ℝ × ℝ × ℝ) := {q | ContDiffAt ℝ 1 g q}
  have hU : IsOpen U :=
    isOpen_iff_mem_nhds.mpr fun q (hq : ContDiffAt ℝ 1 g q) ↦ hq.eventually (by decide)
  have hS : IsOpen (emb ⁻¹' U) := hU.preimage hemb_c.continuous
  have hsub : ({t₀} : Set ℝ) ×ˢ K ⊆ emb ⁻¹' U := by
    intro ⟨t, z⟩ ⟨ht, hz⟩
    dsimp only at ht hz
    rw [Set.mem_singleton_iff.mp ht]
    exact hg z hz
  obtain ⟨u, v, hu_open, _, ht₀u, hKv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hK hS hsub
  have hu_mem : u ∈ 𝓝 t₀ := hu_open.mem_nhds (ht₀u rfl)
  have hF_on : ContDiffOn ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ g (embed2DT p.2 p.1))
      (u ×ˢ K) := fun p hp ↦ by
    have hgp : ContDiffAt ℝ 1 g (emb p) := huv ⟨hp.1, hKv hp.2⟩
    exact (hgp.comp p (hemb_c.of_le (by decide)).contDiffAt).contDiffWithinAt
  let f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t z ↦ g (embed2DT z t)
  have hd := (hasFDerivAt_integral_of_contDiffOn (μ := volume.restrict K) (f := f) (x₀ := t₀)
    hu_mem hK (by simp only [Measure.restrict_apply_self, ne_eq]; exact hK.measure_lt_top.ne)
    Subset.rfl hF_on).hasDerivAt
  rw [Measure.restrict_restrict_of_subset Subset.rfl] at hd
  refine hd.congr_deriv ?_
  have hcont_pdT : ContinuousOn (fun z ↦ pdT g (embed2DT z t₀)) K := by
    intro z hz
    have hfd_c : ContinuousAt (fderiv ℝ g) (embed2DT z t₀) :=
      ((hg z hz).fderiv_right (m := (0 : WithTop ℕ∞)) le_rfl).continuousAt
    have hemb_z : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ embed2DT w t₀) := by
      simp_rw [embed2DT_def]
      exact (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.prodMk
        ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.prodMk
          continuous_const)
    have hcomp : ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ pdT g (embed2DT w t₀)) z := by
      simp_rw [pdT_def]
      exact (ContinuousLinearMap.apply ℝ ℝ (0, 0, 1)).continuous.continuousAt.comp
        (ContinuousAt.comp (g := fderiv ℝ g) (f := fun w ↦ embed2DT w t₀)
          hfd_c hemb_z.continuousAt)
    exact hcomp.continuousWithinAt
  have hcont_fd : ContinuousOn (fun z ↦
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (pdT g (embed2DT z t₀))) K :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ
      (ContinuousLinearMap.id ℝ ℝ)).continuous.comp_continuousOn hcont_pdT
  have hint_fd : Integrable (fun z ↦ fderiv ℝ (fun s ↦ f s z) t₀) (volume.restrict K) := by
    refine IntegrableOn.congr_fun (hcont_fd.integrableOn_compact hK) ?_ hK.measurableSet
    intro z hz
    refine ContinuousLinearMap.ext fun u ↦ ?_
    have h1 := (hasDerivAt_comp_embed2DT ((hg z hz).differentiableAt one_ne_zero)).hasFDerivAt
    have heq : fderiv ℝ (fun s ↦ f s z) t₀ u =
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (pdT g (embed2DT z t₀))) u := by
      change (fderiv ℝ (fun s ↦ g (embed2DT z s)) t₀) u = _
      rw [h1.fderiv]; simp
    exact heq.symm
  rw [ContinuousLinearMap.integral_apply hint_fd]
  refine setIntegral_congr_fun hK.measurableSet fun z hz ↦ ?_
  have h1 := (hasDerivAt_comp_embed2DT ((hg z hz).differentiableAt one_ne_zero)).hasFDerivAt
  change (fderiv ℝ (fun s ↦ f s z) t₀) 1 = pdT g (embed2DT z t₀)
  rw [h1.fderiv]; simp

/-- Continuity on a compact time set `s` of parametric integrals over a compact spatial set `K`. -/
lemma continuousOn_setIntegral_compact
    {s : Set ℝ} (hs : IsCompact s)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsFiniteMeasure (μ.restrict K)]
    {g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ g p.1 p.2) (s ×ˢ K)) :
    ContinuousOn (fun t ↦ ∫ z in K, g t z ∂μ) s := by
  obtain ⟨M, hM⟩ := (hs.prod hK).exists_bound_of_continuousOn hg
  have hμK : μ K ≠ ⊤ := by
    have h1 := (measure_lt_top (μ.restrict K) univ).ne
    rwa [Measure.restrict_apply_univ] at h1
  refine MeasureTheory.continuousOn_of_dominated (μ := μ.restrict K) (bound := fun _ ↦ max M 0)
    (fun t ht ↦ ((hg.comp (continuousOn_const.prodMk continuousOn_id)
      (fun z hz ↦ ⟨ht, hz⟩) : ContinuousOn (g t) K).aestronglyMeasurable hK.measurableSet))
    (fun t ht ↦ by
      rw [ae_restrict_iff' hK.measurableSet]
      exact Eventually.of_forall fun z hz ↦ (hM (t, z) ⟨ht, hz⟩).trans (le_max_left M 0))
    (integrableOn_const hμK)
    (by
      rw [ae_restrict_iff' hK.measurableSet]
      exact Eventually.of_forall fun z hz ↦
        hg.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, hz⟩)

/-- Right-sided continuum limit of `(t - t_n)⁻¹ ∫_{t_n}^t F(s) ds` for `F` continuous on
`[t_n, t_n + δ]`. -/
lemma tendsto_inv_mul_intervalIntegral_of_continuousOn {F : ℝ → ℝ} {t_n δ : ℝ}
    (hδ : 0 < δ) (hF : ContinuousOn F (Set.Icc t_n (t_n + δ))) :
    Tendsto (fun t ↦ (t - t_n)⁻¹ * ∫ s in t_n..t, F s) (𝓝[>] t_n) (𝓝 (F t_n)) := by
  have hIoo : Set.Ioo t_n (t_n + δ) ∈ 𝓝[>] t_n := Ioo_mem_nhdsGT (lt_add_of_pos_right t_n hδ)
  have h_ex : ∀ t, ∃ τ, t ∈ Set.Ioo t_n (t_n + δ) →
      τ ∈ Set.Ioo t_n t ∧ (t - t_n)⁻¹ * ∫ s in t_n..t, F s = F τ := fun t ↦ by
    by_cases ht : t ∈ Set.Ioo t_n (t_n + δ)
    · obtain ⟨τ, hτ, heq⟩ := exists_intervalIntegral_eq_mul_of_continuousOn ht.1
        (hF.mono (Set.Icc_subset_Icc_right ht.2.le))
      exact ⟨τ, fun _ ↦
        ⟨hτ, by rw [heq, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr ht.1.ne'), one_mul]⟩⟩
    · exact ⟨t_n, fun h ↦ absurd h ht⟩
  choose τ hτ_spec using h_ex
  have hτ_mem : ∀ᶠ t in 𝓝[>] t_n, τ t ∈ Set.Ioo t_n t :=
    Filter.Eventually.mono hIoo fun t ht ↦ (hτ_spec t ht).1
  have hτ_icc : ∀ᶠ t in 𝓝[>] t_n, τ t ∈ Set.Icc t_n (t_n + δ) :=
    Filter.Eventually.mono hIoo fun t ht ↦
      ⟨(hτ_spec t ht).1.1.le, (hτ_spec t ht).1.2.le.trans ht.2.le⟩
  have hτ_tend : Tendsto τ (𝓝[>] t_n) (𝓝[Set.Icc t_n (t_n + δ)] t_n) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds continuousWithinAt_id
        (hτ_mem.mono fun _ h ↦ h.1.le) (hτ_mem.mono fun _ h ↦ h.2.le)) hτ_icc
  refine ((hF t_n ⟨le_rfl, le_add_of_nonneg_right hδ.le⟩).tendsto.comp hτ_tend).congr' ?_
  exact Filter.Eventually.mono hIoo fun t ht ↦ (hτ_spec t ht).2.symm

end LocalCalculus

/-! ### 2. Extended 4-Field Finite Element Integrands & Pointwise Identity -/

section ExtendedFEPVDefs

/-- Repaired Hamiltonian density `H_ext = L_ext - Δ ∂L_ext/∂Δ` for extended 4-field reduced
Lagrangians. -/
noncomputable def extHamDensity (L_ext : ExtRedLagSpace → ℝ)
    (x y u v : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  L_ext (extRedJet x y u v q) - jacDelta x y q * extRedPartialDelta L_ext (extRedJet x y u v q)

lemma extHamDensity_def (L_ext : ExtRedLagSpace → ℝ)
    (x y u v : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    extHamDensity L_ext x y u v q =
      L_ext (extRedJet x y u v q) -
        jacDelta x y q * extRedPartialDelta L_ext (extRedJet x y u v q) := by rfl

/-- Elementwise 4-field Euler–Lagrange residual integrand in the extended FE PV identity
(Section 3, line 546):
`(φ_a x_b - φ_b x_a) E^x + (φ_a y_b - φ_b y_a) E^y + (φ_a u_b - φ_b u_a) E^u +`
`(φ_a v_b - φ_b v_a) E^v`. -/
noncomputable def feExtPVResidualIntegrand (L_ext : ExtRedLagSpace → ℝ)
    (x y u v : ℝ × ℝ × ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  (labelPartialA φ (q.1, q.2.1) * pdB x q - labelPartialB φ (q.1, q.2.1) * pdA x q) *
      eulerLagrange3D4X (extRedLagrangianLift L_ext) x y u v q +
    (labelPartialA φ (q.1, q.2.1) * pdB y q - labelPartialB φ (q.1, q.2.1) * pdA y q) *
      eulerLagrange3D4Y (extRedLagrangianLift L_ext) x y u v q +
    (labelPartialA φ (q.1, q.2.1) * pdB u q - labelPartialB φ (q.1, q.2.1) * pdA u q) *
      eulerLagrange3D4U (extRedLagrangianLift L_ext) x y u v q +
    (labelPartialA φ (q.1, q.2.1) * pdB v q - labelPartialB φ (q.1, q.2.1) * pdA v q) *
      eulerLagrange3D4V (extRedLagrangianLift L_ext) x y u v q

lemma feExtPVResidualIntegrand_def (L_ext : ExtRedLagSpace → ℝ)
    (x y u v : ℝ × ℝ × ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    feExtPVResidualIntegrand L_ext x y u v φ q =
      (labelPartialA φ (q.1, q.2.1) * pdB x q - labelPartialB φ (q.1, q.2.1) * pdA x q) *
          eulerLagrange3D4X (extRedLagrangianLift L_ext) x y u v q +
        (labelPartialA φ (q.1, q.2.1) * pdB y q - labelPartialB φ (q.1, q.2.1) * pdA y q) *
          eulerLagrange3D4Y (extRedLagrangianLift L_ext) x y u v q +
        (labelPartialA φ (q.1, q.2.1) * pdB u q - labelPartialB φ (q.1, q.2.1) * pdA u q) *
          eulerLagrange3D4U (extRedLagrangianLift L_ext) x y u v q +
        (labelPartialA φ (q.1, q.2.1) * pdB v q - labelPartialB φ (q.1, q.2.1) * pdA v q) *
          eulerLagrange3D4V (extRedLagrangianLift L_ext) x y u v q := by rfl

/-- Elementwise 4-field momentum integrand in the extended FE PV identity (Section 3, line 546):
`(φ_a x_b - φ_b x_a) L_{x_t} + (φ_a y_b - φ_b y_a) L_{y_t} + (φ_a u_b - φ_b u_a) L_{u_t} +`
`(φ_a v_b - φ_b v_a) L_{v_t}`. -/
noncomputable def feExtPVMomentumIntegrand (L_ext : ExtRedLagSpace → ℝ)
    (x y u v : ℝ × ℝ × ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  (labelPartialA φ (q.1, q.2.1) * pdB x q - labelPartialB φ (q.1, q.2.1) * pdA x q) *
      extRedPartialXt L_ext (extRedJet x y u v q) +
    (labelPartialA φ (q.1, q.2.1) * pdB y q - labelPartialB φ (q.1, q.2.1) * pdA y q) *
      extRedPartialYt L_ext (extRedJet x y u v q) +
    (labelPartialA φ (q.1, q.2.1) * pdB u q - labelPartialB φ (q.1, q.2.1) * pdA u q) *
      extRedPartialUt L_ext (extRedJet x y u v q) +
    (labelPartialA φ (q.1, q.2.1) * pdB v q - labelPartialB φ (q.1, q.2.1) * pdA v q) *
      extRedPartialVt L_ext (extRedJet x y u v q)

lemma feExtPVMomentumIntegrand_def (L_ext : ExtRedLagSpace → ℝ)
    (x y u v : ℝ × ℝ × ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    feExtPVMomentumIntegrand L_ext x y u v φ q =
      (labelPartialA φ (q.1, q.2.1) * pdB x q - labelPartialB φ (q.1, q.2.1) * pdA x q) *
          extRedPartialXt L_ext (extRedJet x y u v q) +
        (labelPartialA φ (q.1, q.2.1) * pdB y q - labelPartialB φ (q.1, q.2.1) * pdA y q) *
          extRedPartialYt L_ext (extRedJet x y u v q) +
        (labelPartialA φ (q.1, q.2.1) * pdB u q - labelPartialB φ (q.1, q.2.1) * pdA u q) *
          extRedPartialUt L_ext (extRedJet x y u v q) +
        (labelPartialA φ (q.1, q.2.1) * pdB v q - labelPartialB φ (q.1, q.2.1) * pdA v q) *
          extRedPartialVt L_ext (extRedJet x y u v q) := by rfl

end ExtendedFEPVDefs

section ExtendedCalculusHelpers

lemma contDiffAt_jacDelta_ext {n : ℕ} {x y : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ (n + 1 : ℕ) x p) (hy : ContDiffAt ℝ (n + 1 : ℕ) y p) :
    ContDiffAt ℝ n (jacDelta x y) p := by
  rw [show jacDelta x y = fun q ↦ dirDeriv3D x (1, 0, 0) q * dirDeriv3D y (0, 1, 0) q -
      dirDeriv3D x (0, 1, 0) q * dirDeriv3D y (1, 0, 0) q from
    funext fun q ↦ by simp only [jacDelta_def, pdA_def, pdB_def, dirDeriv3D_def]]
  exact ((contDiffAt_dirDeriv3D (1, 0, 0) hx).mul (contDiffAt_dirDeriv3D (0, 1, 0) hy)).sub
    ((contDiffAt_dirDeriv3D (0, 1, 0) hx).mul (contDiffAt_dirDeriv3D (1, 0, 0) hy))

lemma contDiffAt_extRedPartial_jet {n : ℕ} {L_ext : ExtRedLagSpace → ℝ}
    {x y u v : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hL : ContDiffAt ℝ (n + 1 : ℕ) L_ext (extRedJet x y u v p))
    (hx : ContDiffAt ℝ (n + 1 : ℕ) x p) (hy : ContDiffAt ℝ (n + 1 : ℕ) y p)
    (hu : ContDiffAt ℝ (n + 1 : ℕ) u p) (hv : ContDiffAt ℝ (n + 1 : ℕ) v p)
    (w : ExtRedLagSpace) :
    ContDiffAt ℝ n (fun q ↦ fderiv ℝ L_ext (extRedJet x y u v q) w) p :=
  (contDiffAt_extRedPartial hL w).comp p (contDiffAt_extRedJet hx hy hu hv)

lemma contDiffAt_extHamDensity {n : ℕ} {L_ext : ExtRedLagSpace → ℝ}
    {x y u v : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hL : ContDiffAt ℝ (n + 1 : ℕ) L_ext (extRedJet x y u v p))
    (hx : ContDiffAt ℝ (n + 1 : ℕ) x p) (hy : ContDiffAt ℝ (n + 1 : ℕ) y p)
    (hu : ContDiffAt ℝ (n + 1 : ℕ) u p) (hv : ContDiffAt ℝ (n + 1 : ℕ) v p) :
    ContDiffAt ℝ n (extHamDensity L_ext x y u v) p := by
  have hle : (n : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ n
  rw [funext (extHamDensity_def L_ext x y u v)]
  exact ((hL.of_le hle).comp p (contDiffAt_extRedJet hx hy hu hv)).sub
    ((contDiffAt_jacDelta_ext hx hy).mul
      (by simpa only [extRedPartialDelta_def] using
        contDiffAt_extRedPartial_jet hL hx hy hu hv (0, 0, 1, 0, 0, 0, 0, 0, 0)))

lemma contDiffAt_feExtPVMomentumIntegrand {n : ℕ} {L_ext : ExtRedLagSpace → ℝ}
    {x y u v : ℝ × ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hL : ContDiffAt ℝ (n + 1 : ℕ) L_ext (extRedJet x y u v p))
    (hx : ContDiffAt ℝ (n + 1 : ℕ) x p) (hy : ContDiffAt ℝ (n + 1 : ℕ) y p)
    (hu : ContDiffAt ℝ (n + 1 : ℕ) u p) (hv : ContDiffAt ℝ (n + 1 : ℕ) v p)
    (hφ : ContDiffAt ℝ (n + 1 : ℕ) φ (p.1, p.2.1)) :
    ContDiffAt ℝ n (feExtPVMomentumIntegrand L_ext x y u v φ) p := by
  have hpAB : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1)) p := by fun_prop
  have hφa : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ labelPartialA φ (q.1, q.2.1)) p := by
    simp_rw [labelPartialA_def]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).contDiff.contDiffAt.comp (p.1, p.2.1)
      (hφ.fderiv_right (m := (n : WithTop ℕ∞)) le_rfl)).comp p hpAB
  have hφb : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ ↦ labelPartialB φ (q.1, q.2.1)) p := by
    simp_rw [labelPartialB_def]
    exact ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.contDiffAt.comp (p.1, p.2.1)
      (hφ.fderiv_right (m := (n : WithTop ℕ∞)) le_rfl)).comp p hpAB
  have hw : ∀ f, ContDiffAt ℝ (n + 1 : ℕ) f p →
      ContDiffAt ℝ n (fun q ↦ labelPartialA φ (q.1, q.2.1) * pdB f q -
        labelPartialB φ (q.1, q.2.1) * pdA f q) p := fun f hf ↦ by
    have hfa : ContDiffAt ℝ n (pdA f) p := by
      rw [show pdA f = dirDeriv3D f (1, 0, 0) from
        funext fun q ↦ by simp only [pdA_def, dirDeriv3D_def]]
      exact contDiffAt_dirDeriv3D (1, 0, 0) hf
    have hfb : ContDiffAt ℝ n (pdB f) p := by
      rw [show pdB f = dirDeriv3D f (0, 1, 0) from
        funext fun q ↦ by simp only [pdB_def, dirDeriv3D_def]]
      exact contDiffAt_dirDeriv3D (0, 1, 0) hf
    exact (hφa.mul hfb).sub (hφb.mul hfa)
  rw [funext (feExtPVMomentumIntegrand_def L_ext x y u v φ)]
  have hxt : ContDiffAt ℝ n (fun q ↦ extRedPartialXt L_ext (extRedJet x y u v q)) p := by
    simpa only [extRedPartialXt_def] using
      contDiffAt_extRedPartial_jet hL hx hy hu hv (0, 0, 0, 1, 0, 0, 0, 0, 0)
  have hyt : ContDiffAt ℝ n (fun q ↦ extRedPartialYt L_ext (extRedJet x y u v q)) p := by
    simpa only [extRedPartialYt_def] using
      contDiffAt_extRedPartial_jet hL hx hy hu hv (0, 0, 0, 0, 1, 0, 0, 0, 0)
  have hut : ContDiffAt ℝ n (fun q ↦ extRedPartialUt L_ext (extRedJet x y u v q)) p := by
    simpa only [extRedPartialUt_def] using
      contDiffAt_extRedPartial_jet hL hx hy hu hv (0, 0, 0, 0, 0, 0, 0, 1, 0)
  have hvt : ContDiffAt ℝ n (fun q ↦ extRedPartialVt L_ext (extRedJet x y u v q)) p := by
    simpa only [extRedPartialVt_def] using
      contDiffAt_extRedPartial_jet hL hx hy hu hv (0, 0, 0, 0, 0, 0, 0, 0, 1)
  exact (((((hw x hx).mul hxt).add ((hw y hy).mul hyt)).add ((hw u hu).mul hut)).add
    ((hw v hv).mul hvt))

lemma continuousAt_feExtPVResidualIntegrand {L_ext : ExtRedLagSpace → ℝ}
    {x y u v : ℝ × ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hL : ContDiffAt ℝ 2 L_ext (extRedJet x y u v p))
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hφ : ContDiff ℝ 2 φ) :
    ContinuousAt (feExtPVResidualIntegrand L_ext x y u v φ) p := by
  have hx2 : ContDiffAt ℝ 2 x p := hx.contDiffAt
  have hy2 : ContDiffAt ℝ 2 y p := hy.contDiffAt
  have hu2 : ContDiffAt ℝ 2 u p := hu.contDiffAt
  have hv2 : ContDiffAt ℝ 2 v p := hv.contDiffAt
  have hL_nhds : {r | ContDiffAt ℝ 1 L_ext r} ∈ 𝓝 (extRedJet x y u v p) :=
    (hL.of_le (by decide)).eventually (by decide)
  have hL_ev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 1 L_ext (extRedJet x y u v q) :=
    (contDiffAt_extRedJet (n := 1) hx2 hy2 hu2 hv2).continuousAt.tendsto hL_nhds
  have hEL_ev : ∀ᶠ q in 𝓝 p,
      eulerLagrange3D4X (extRedLagrangianLift L_ext) x y u v q =
        extRedPartialX L_ext (extRedJet x y u v q) -
          pdA (fun r ↦ pdB y r * extRedPartialDelta L_ext (extRedJet x y u v r)) q -
          pdB (fun r ↦ -pdA y r * extRedPartialDelta L_ext (extRedJet x y u v r)) q -
          pdT (fun r ↦ extRedPartialXt L_ext (extRedJet x y u v r)) q ∧
      eulerLagrange3D4Y (extRedLagrangianLift L_ext) x y u v q =
        extRedPartialY L_ext (extRedJet x y u v q) -
          pdA (fun r ↦ -pdB x r * extRedPartialDelta L_ext (extRedJet x y u v r)) q -
          pdB (fun r ↦ pdA x r * extRedPartialDelta L_ext (extRedJet x y u v r)) q -
          pdT (fun r ↦ extRedPartialYt L_ext (extRedJet x y u v r)) q ∧
      eulerLagrange3D4U (extRedLagrangianLift L_ext) x y u v q =
        extRedPartialU L_ext (extRedJet x y u v q) -
          pdT (fun r ↦ extRedPartialUt L_ext (extRedJet x y u v r)) q ∧
      eulerLagrange3D4V (extRedLagrangianLift L_ext) x y u v q =
        extRedPartialV L_ext (extRedJet x y u v q) -
          pdT (fun r ↦ extRedPartialVt L_ext (extRedJet x y u v r)) q := by
    filter_upwards [hL_ev] with q hLq
    exact extRed_el_identities hLq (hx.contDiffAt (x := q)) (hy.contDiffAt (x := q))
      (hu.contDiffAt (x := q)) (hv.contDiffAt (x := q))
  have hpX : ContDiffAt ℝ 1 (fun q ↦ extRedPartialX L_ext (extRedJet x y u v q)) p := by
    simpa only [extRedPartialX_def, Nat.cast_one] using
      contDiffAt_extRedPartial_jet hL hx2 hy2 hu2 hv2 (1, 0, 0, 0, 0, 0, 0, 0, 0)
  have hpY : ContDiffAt ℝ 1 (fun q ↦ extRedPartialY L_ext (extRedJet x y u v q)) p := by
    simpa only [extRedPartialY_def, Nat.cast_one] using
      contDiffAt_extRedPartial_jet hL hx2 hy2 hu2 hv2 (0, 1, 0, 0, 0, 0, 0, 0, 0)
  have hpΔ : ContDiffAt ℝ 1 (fun q ↦ extRedPartialDelta L_ext (extRedJet x y u v q)) p := by
    simpa only [extRedPartialDelta_def, Nat.cast_one] using
      contDiffAt_extRedPartial_jet hL hx2 hy2 hu2 hv2 (0, 0, 1, 0, 0, 0, 0, 0, 0)
  have hpXt : ContDiffAt ℝ 1 (fun q ↦ extRedPartialXt L_ext (extRedJet x y u v q)) p := by
    simpa only [extRedPartialXt_def, Nat.cast_one] using
      contDiffAt_extRedPartial_jet hL hx2 hy2 hu2 hv2 (0, 0, 0, 1, 0, 0, 0, 0, 0)
  have hpYt : ContDiffAt ℝ 1 (fun q ↦ extRedPartialYt L_ext (extRedJet x y u v q)) p := by
    simpa only [extRedPartialYt_def, Nat.cast_one] using
      contDiffAt_extRedPartial_jet hL hx2 hy2 hu2 hv2 (0, 0, 0, 0, 1, 0, 0, 0, 0)
  have hpU : ContDiffAt ℝ 1 (fun q ↦ extRedPartialU L_ext (extRedJet x y u v q)) p := by
    simpa only [extRedPartialU_def, Nat.cast_one] using
      contDiffAt_extRedPartial_jet hL hx2 hy2 hu2 hv2 (0, 0, 0, 0, 0, 1, 0, 0, 0)
  have hpV : ContDiffAt ℝ 1 (fun q ↦ extRedPartialV L_ext (extRedJet x y u v q)) p := by
    simpa only [extRedPartialV_def, Nat.cast_one] using
      contDiffAt_extRedPartial_jet hL hx2 hy2 hu2 hv2 (0, 0, 0, 0, 0, 0, 1, 0, 0)
  have hpUt : ContDiffAt ℝ 1 (fun q ↦ extRedPartialUt L_ext (extRedJet x y u v q)) p := by
    simpa only [extRedPartialUt_def, Nat.cast_one] using
      contDiffAt_extRedPartial_jet hL hx2 hy2 hu2 hv2 (0, 0, 0, 0, 0, 0, 0, 1, 0)
  have hpVt : ContDiffAt ℝ 1 (fun q ↦ extRedPartialVt L_ext (extRedJet x y u v q)) p := by
    simpa only [extRedPartialVt_def, Nat.cast_one] using
      contDiffAt_extRedPartial_jet hL hx2 hy2 hu2 hv2 (0, 0, 0, 0, 0, 0, 0, 0, 1)
  have hc_pdA : ∀ {f : ℝ × ℝ × ℝ → ℝ}, ContDiffAt ℝ 1 f p → ContinuousAt (pdA f) p :=
    fun {f} hf ↦ by
      rw [show pdA f = fun q ↦ fderiv ℝ f q (1, 0, 0) from funext (pdA_def f)]
      exact (ContinuousLinearMap.apply ℝ ℝ (1, 0, 0)).continuous.continuousAt.comp
        (hf.fderiv_right (m := (0 : WithTop ℕ∞)) (by norm_num)).continuousAt
  have hc_pdB : ∀ {f : ℝ × ℝ × ℝ → ℝ}, ContDiffAt ℝ 1 f p → ContinuousAt (pdB f) p :=
    fun {f} hf ↦ by
      rw [show pdB f = fun q ↦ fderiv ℝ f q (0, 1, 0) from funext (pdB_def f)]
      exact (ContinuousLinearMap.apply ℝ ℝ (0, 1, 0)).continuous.continuousAt.comp
        (hf.fderiv_right (m := (0 : WithTop ℕ∞)) (by norm_num)).continuousAt
  have hc_pdT : ∀ {f : ℝ × ℝ × ℝ → ℝ}, ContDiffAt ℝ 1 f p → ContinuousAt (pdT f) p :=
    fun {f} hf ↦ by
      rw [show pdT f = fun q ↦ fderiv ℝ f q (0, 0, 1) from funext (pdT_def f)]
      exact (ContinuousLinearMap.apply ℝ ℝ (0, 0, 1)).continuous.continuousAt.comp
        (hf.fderiv_right (m := (0 : WithTop ℕ∞)) (by norm_num)).continuousAt
  have hcELx : ContinuousAt (eulerLagrange3D4X (extRedLagrangianLift L_ext) x y u v) p := by
    refine ContinuousAt.congr ?_ (hEL_ev.mono fun _ h ↦ h.1.symm)
    exact (((hpX.continuousAt.sub
      (hc_pdA ((contDiff_pdB hy).contDiffAt.mul hpΔ))).sub
      (hc_pdB ((contDiff_pdA hy).contDiffAt.neg.mul hpΔ))).sub (hc_pdT hpXt))
  have hcELy : ContinuousAt (eulerLagrange3D4Y (extRedLagrangianLift L_ext) x y u v) p := by
    refine ContinuousAt.congr ?_ (hEL_ev.mono fun _ h ↦ h.2.1.symm)
    exact (((hpY.continuousAt.sub
      (hc_pdA ((contDiff_pdB hx).contDiffAt.neg.mul hpΔ))).sub
      (hc_pdB ((contDiff_pdA hx).contDiffAt.mul hpΔ))).sub (hc_pdT hpYt))
  have hcELu : ContinuousAt (eulerLagrange3D4U (extRedLagrangianLift L_ext) x y u v) p :=
    ContinuousAt.congr (hpU.continuousAt.sub (hc_pdT hpUt))
      (hEL_ev.mono fun _ h ↦ h.2.2.1.symm)
  have hcELv : ContinuousAt (eulerLagrange3D4V (extRedLagrangianLift L_ext) x y u v) p :=
    ContinuousAt.congr (hpV.continuousAt.sub (hc_pdT hpVt))
      (hEL_ev.mono fun _ h ↦ h.2.2.2.symm)
  have hpAB : Continuous (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hφa : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ labelPartialA φ (q.1, q.2.1)) p :=
    ((contDiff_labelPartialA hφ (n := 1)).continuous.comp hpAB).continuousAt
  have hφb : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ labelPartialB φ (q.1, q.2.1)) p :=
    ((contDiff_labelPartialB hφ (n := 1)).continuous.comp hpAB).continuousAt
  have hw : ∀ f, ContDiff ℝ 2 f →
      ContinuousAt (fun q ↦ labelPartialA φ (q.1, q.2.1) * pdB f q -
        labelPartialB φ (q.1, q.2.1) * pdA f q) p := fun f hf ↦
    (hφa.mul ((contDiff_pdB hf (n := 1)).continuous.continuousAt (x := p))).sub
      (hφb.mul ((contDiff_pdA hf (n := 1)).continuous.continuousAt (x := p)))
  rw [funext (feExtPVResidualIntegrand_def L_ext x y u v φ)]
  exact ((((hw x hx).mul hcELx).add ((hw y hy).mul hcELy)).add ((hw u hu).mul hcELu)).add
    ((hw v hv).mul hcELv)

/-- **Pointwise 4-Field Relabelling Noether Identity** (Section 3, line 546):
combining `ext_smooth_linear_momentum_a`, `ext_smooth_linear_momentum_b`, and
`relabelling_infinitesimals_divergence_free` proves the exact pointwise conservation balance. -/
lemma relabelling_ext_noether_pointwise {L_ext : ExtRedLagSpace → ℝ}
    {x y u v : ℝ × ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hL : ContDiffAt ℝ 2 L_ext (extRedJet x y u v p))
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p)
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p)
    (hφ : ContDiff ℝ 2 φ) :
    feExtPVResidualIntegrand L_ext x y u v φ p +
      pdT (feExtPVMomentumIntegrand L_ext x y u v φ) p +
      (pdA (fun q ↦ extHamDensity L_ext x y u v q * labelPartialB φ (q.1, q.2.1)) p -
       pdB (fun q ↦ extHamDensity L_ext x y u v q * labelPartialA φ (q.1, q.2.1)) p) = 0 := by
  have hpΔ : DifferentiableAt ℝ (fun q ↦ extRedPartialDelta L_ext (extRedJet x y u v q)) p := by
    simp_rw [extRedPartialDelta_def]
    exact (contDiffAt_extRedPartial_jet hL hx hy hu hv
      (0, 0, 1, 0, 0, 0, 0, 0, 0)).differentiableAt one_ne_zero
  have hpxt : DifferentiableAt ℝ (fun q ↦ extRedPartialXt L_ext (extRedJet x y u v q)) p := by
    simp_rw [extRedPartialXt_def]
    exact (contDiffAt_extRedPartial_jet hL hx hy hu hv
      (0, 0, 0, 1, 0, 0, 0, 0, 0)).differentiableAt one_ne_zero
  have hpyt : DifferentiableAt ℝ (fun q ↦ extRedPartialYt L_ext (extRedJet x y u v q)) p := by
    simp_rw [extRedPartialYt_def]
    exact (contDiffAt_extRedPartial_jet hL hx hy hu hv
      (0, 0, 0, 0, 1, 0, 0, 0, 0)).differentiableAt one_ne_zero
  have hput : DifferentiableAt ℝ (fun q ↦ extRedPartialUt L_ext (extRedJet x y u v q)) p := by
    simp_rw [extRedPartialUt_def]
    exact (contDiffAt_extRedPartial_jet hL hx hy hu hv
      (0, 0, 0, 0, 0, 0, 0, 1, 0)).differentiableAt one_ne_zero
  have hpvt : DifferentiableAt ℝ (fun q ↦ extRedPartialVt L_ext (extRedJet x y u v q)) p := by
    simp_rw [extRedPartialVt_def]
    exact (contDiffAt_extRedPartial_jet hL hx hy hu hv
      (0, 0, 0, 0, 0, 0, 0, 0, 1)).differentiableAt one_ne_zero
  have hmomA := ext_smooth_linear_momentum_a (hL.of_le (by decide)) hx hy hu hv
    hpΔ hpxt hpyt hput hpvt
  have hmomB := ext_smooth_linear_momentum_b (hL.of_le (by decide)) hx hy hu hv
    hpΔ hpxt hpyt hput hpvt
  let H : ℝ × ℝ × ℝ → ℝ := extHamDensity L_ext x y u v
  let Ma : ℝ × ℝ × ℝ → ℝ := fun q ↦
    pdA x q * extRedPartialXt L_ext (extRedJet x y u v q) +
      pdA y q * extRedPartialYt L_ext (extRedJet x y u v q) +
      pdA u q * extRedPartialUt L_ext (extRedJet x y u v q) +
      pdA v q * extRedPartialVt L_ext (extRedJet x y u v q)
  let Mb : ℝ × ℝ × ℝ → ℝ := fun q ↦
    pdB x q * extRedPartialXt L_ext (extRedJet x y u v q) +
      pdB y q * extRedPartialYt L_ext (extRedJet x y u v q) +
      pdB u q * extRedPartialUt L_ext (extRedJet x y u v q) +
      pdB v q * extRedPartialVt L_ext (extRedJet x y u v q)
  let φa : ℝ × ℝ × ℝ → ℝ := fun q ↦ labelPartialA φ (q.1, q.2.1)
  let φb : ℝ × ℝ × ℝ → ℝ := fun q ↦ labelPartialB φ (q.1, q.2.1)
  have hpAB : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hφa_d : DifferentiableAt ℝ φa p :=
    ((contDiff_labelPartialA hφ).comp hpAB).differentiable one_ne_zero p
  have hφb_d : DifferentiableAt ℝ φb p :=
    ((contDiff_labelPartialB hφ).comp hpAB).differentiable one_ne_zero p
  have hH_d : DifferentiableAt ℝ H p :=
    (contDiffAt_extHamDensity hL hx hy hu hv).differentiableAt one_ne_zero
  have hMa_d : DifferentiableAt ℝ Ma p := by
    refine (((((diffAt_dirDeriv3D (1, 0, 0) hx).mul hpxt).add
      ((diffAt_dirDeriv3D (1, 0, 0) hy).mul hpyt)).add
      ((diffAt_dirDeriv3D (1, 0, 0) hu).mul hput)).add
      ((diffAt_dirDeriv3D (1, 0, 0) hv).mul hpvt)).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by
        simp only [Ma, pdA_def, dirDeriv3D_def, Pi.add_apply, Pi.mul_apply])
  have hMb_d : DifferentiableAt ℝ Mb p := by
    refine (((((diffAt_dirDeriv3D (0, 1, 0) hx).mul hpxt).add
      ((diffAt_dirDeriv3D (0, 1, 0) hy).mul hpyt)).add
      ((diffAt_dirDeriv3D (0, 1, 0) hu).mul hput)).add
      ((diffAt_dirDeriv3D (0, 1, 0) hv).mul hpvt)).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by
        simp only [Mb, pdB_def, dirDeriv3D_def, Pi.add_apply, Pi.mul_apply])
  have hprodA : pdA (fun q ↦ H q * φb q) p = pdA H p * φb p + H p * pdA φb p := by
    rw [pdA_def, show (fun q ↦ H q * φb q) = H * φb from rfl,
      (hH_d.hasFDerivAt.mul hφb_d.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ← pdA_def]; ring
  have hprodB : pdB (fun q ↦ H q * φa q) p = pdB H p * φa p + H p * pdB φa p := by
    rw [pdB_def, show (fun q ↦ H q * φa q) = H * φa from rfl,
      (hH_d.hasFDerivAt.mul hφa_d.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ← pdB_def]; ring
  have hdiv0 : pdA φb p - pdB φa p = 0 := by
    have hdiv := relabelling_infinitesimals_divergence_free (p := p) hφ.contDiffAt
    have hneg : pdB (fun q ↦ -φa q) p = -pdB φa p := by
      rw [pdB_def, show (fun q ↦ -φa q) = -φa from rfl, hφa_d.hasFDerivAt.neg.fderiv]
      simp only [neg_apply, pdB_def]
    simpa [φa, φb, hneg, sub_eq_add_neg] using hdiv
  have hmom_eq : feExtPVMomentumIntegrand L_ext x y u v φ = fun q ↦ φa q * Mb q - φb q * Ma q :=
    funext fun q ↦ by simp only [feExtPVMomentumIntegrand_def, φa, φb, Ma, Mb]; ring
  have hφat : pdT φa p = 0 :=
    pdT_of_indep ((contDiff_labelPartialA hφ).differentiable one_ne_zero) p
  have hφbt : pdT φb p = 0 :=
    pdT_of_indep ((contDiff_labelPartialB hφ).differentiable one_ne_zero) p
  have hmomT : pdT (feExtPVMomentumIntegrand L_ext x y u v φ) p =
      φa p * pdT Mb p - φb p * pdT Ma p := by
    rw [hmom_eq, pdT_def, show (fun q ↦ φa q * Mb q - φb q * Ma q) = φa * Mb - φb * Ma from rfl,
      ((hφa_d.hasFDerivAt.mul hMb_d.hasFDerivAt).sub
        (hφb_d.hasFDerivAt.mul hMa_d.hasFDerivAt)).fderiv]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, ← pdT_def, hφat, hφbt]
    ring
  have hres_eq : feExtPVResidualIntegrand L_ext x y u v φ p =
      φa p * (pdB x p * eulerLagrange3D4X (extRedLagrangianLift L_ext) x y u v p +
        pdB y p * eulerLagrange3D4Y (extRedLagrangianLift L_ext) x y u v p +
        pdB u p * eulerLagrange3D4U (extRedLagrangianLift L_ext) x y u v p +
        pdB v p * eulerLagrange3D4V (extRedLagrangianLift L_ext) x y u v p) -
      φb p * (pdA x p * eulerLagrange3D4X (extRedLagrangianLift L_ext) x y u v p +
        pdA y p * eulerLagrange3D4Y (extRedLagrangianLift L_ext) x y u v p +
        pdA u p * eulerLagrange3D4U (extRedLagrangianLift L_ext) x y u v p +
        pdA v p * eulerLagrange3D4V (extRedLagrangianLift L_ext) x y u v p) := by
    simp only [feExtPVResidualIntegrand_def, φa, φb]; ring
  dsimp only at hmomA hmomB
  have hH_eq : (fun q ↦ L_ext (extRedJet x y u v q) -
      jacDelta x y q * extRedPartialDelta L_ext (extRedJet x y u v q)) = H :=
    (funext (extHamDensity_def L_ext x y u v)).symm
  rw [hH_eq] at hmomA hmomB
  linear_combination hres_eq + φa p * hmomB - φb p * hmomA + hmomT + hprodA - hprodB +
    H p * hdiv0

end ExtendedCalculusHelpers

end Papers.arxiv_2304_10913
