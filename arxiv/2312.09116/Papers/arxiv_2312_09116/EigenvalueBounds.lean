module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chong-Son Dröge and Anna Weller,
   "Numerical Computation of Non-Equilateral Quantum Graph Spectra",
   arXiv:2312.09116 (v1), https://arxiv.org/abs/2312.09116v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_09116.EquilateralApproximation

import PaperLib.Analysis.MetricGraph.SchrodingerStability
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables

/-!
# Edge-Length Eigenvalue Monotonicity, Floor/Ceil Sandwich, and Newton–Trace Initialization

This module formalizes the spectral approximation theory and algorithmic initialization criteria of
Sections 4 and 5 of Chong-Son Dröge and Anna Weller, "Numerical Computation of Non-Equilateral
Quantum Graph Spectra" (`arXiv:2312.09116v1`):

1. **Edge-length scaling and Courant–Fischer monotonicity (`main.tex` lines 501–508 &
   624–626)**: constructs
   the linear change-of-variables equivalence `withEdgeLenFormDomainEquiv` between $H^1(\Gamma)$
   and $H^1(\widetilde{\Gamma})$ for a combinatorial multigraph equipped with two positive
   edge-length assignments $\boldsymbol{\ell}, \tilde{\boldsymbol{\ell}}$, proves the two-sided
   Rayleigh scaling bound `schrodingerEigval_withEdgeLen_sandwich` ($\alpha^2 \lambda_k(\Gamma) \le
   \lambda_k(\widetilde{\Gamma}) \le \beta^2 \lambda_k(\Gamma)$ when $\alpha \le \ell_e /
   \tilde{\ell}_e \le \beta$), and deduces monotone eigenvalue decrease under edge lengthening
   (`schrodingerEigval_withEdgeLen_le`).
2. **Equilateral floor/ceil eigenvalue sandwich and convergence (`main.tex` lines 506–508 &
   624–626)**: combines edge-length monotonicity with subdivision invariance
   (`schrodingerEigval_subdivideEdges_eq`) to prove that for every $k \in \mathbb{N}$ and every
   mesh size $0 < h \le \min_e \ell_e$,
   $$\lambda_k(\widetilde{\Gamma}_{\mathrm{ce}, h}) \le \lambda_k(\Gamma) \le
     \lambda_k(\widetilde{\Gamma}_{\mathrm{fl}, h}),$$
   and proves convergence $\lambda_k(\widetilde{\Gamma}_{\mathrm{fl}, h}) \to \lambda_k(\Gamma)$
   and $\lambda_k(\widetilde{\Gamma}_{\mathrm{ce}, h}) \to \lambda_k(\Gamma)$ as $h \to 0^+$
   (including along Algorithm 1's dyadic sequence $h_J = 2^{-J}$).
3. **Newton–trace initial guess `\eqref{eq:lambda_start}`, nested-iteration shift
   `\eqref{eq:ext_lapl_system}`, and quality criterion (`main.tex` lines 650–657 & 714–745)**:
   defines `newtonInitGuess`, `nestedIterationShift`, and `passesFloorCeilQualityCriterion`,
   proves bracket localization and convergence of `newtonInitGuess`, establishes the half-angle
   nested-iteration shift identity $1 - \cos(\sqrt{\lambda_h}\,h/2) = 1 - \sqrt{(1 +
   \cos(\sqrt{\lambda_h}\,h))/2}$, and proves strict bracket separation under the quality
   criterion $\lambda_q(\widetilde{\Gamma}_{\mathrm{fl}, h}) >
   \lambda_q(\widetilde{\Gamma}_{\mathrm{ce}, h})$.
4. **Joint intended-domain witness**: exhibits the non-equilateral metric graph `fig1bPathGraph`
   with irrational edge-length ratio $\ell_1 / \ell_0 = 2.8 / \sqrt{2}$, verifying simultaneously
   the irrationality obstruction, equilateral floor and ceil approximations at $h = 0.5$, the
   Courant–Fischer eigenvalue sandwich, and `newtonInitGuess` localization.

## Main declarations

- **Edge-length scaling and monotonicity**: `withEdgeLenFormDomainEquiv`,
  `schrodingerEigval_withEdgeLen_sandwich`, `schrodingerEigval_withEdgeLen_le`.
- **Floor/ceil eigenvalue sandwich and convergence**: `schrodingerEigval_le_floorApproxGraph`,
  `ceilApproxGraph_schrodingerEigval_le`, `floor_ceil_schrodingerEigval_sandwich`,
  `tendsto_floorApproxGraph_schrodingerEigval`, `tendsto_ceilApproxGraph_schrodingerEigval`,
  `tendsto_floorApproxGraph_schrodingerEigval_dyadic`,
  `tendsto_ceilApproxGraph_schrodingerEigval_dyadic`.
- **Newton–trace initial guess, nested iteration, and quality criterion**: `newtonInitGuess`,
  `newtonInitGuess_def`, `newtonInitGuess_mem_Icc`, `abs_newtonInitGuess_sub_le`,
  `tendsto_newtonInitGuess_dyadic`, `nestedIterationShift`, `nestedIterationShift_def`,
  `nestedIterationShift_eq_one_sub_sqrt`, `passesFloorCeilQualityCriterion`,
  `passesFloorCeilQualityCriterion_def`, `newtonInitGuess_mem_Ioo_of_quality`.
- **Joint intended-domain witness**: `fig1b_joint_spectral_approximation_witness`.

## Source correspondence

`main.tex` (`arXiv:2312.09116v1`, Sections 4 and 5):
- Lines 501–508 & 624–626 (eigenvalue monotonicity under edge lengthening):
  `withEdgeLenFormDomainEquiv`, `schrodingerEigval_withEdgeLen_sandwich`,
  `schrodingerEigval_withEdgeLen_le`.
- Lines 506–508, 611–612, 624–626 (floor/ceil eigenvalue bounds and convergence as $h \to 0^+$):
  `schrodingerEigval_le_floorApproxGraph`, `ceilApproxGraph_schrodingerEigval_le`,
  `floor_ceil_schrodingerEigval_sandwich`, `tendsto_floorApproxGraph_schrodingerEigval`,
  `tendsto_ceilApproxGraph_schrodingerEigval`,
  `tendsto_floorApproxGraph_schrodingerEigval_dyadic`,
  `tendsto_ceilApproxGraph_schrodingerEigval_dyadic`.
- Equation `\eqref{eq:lambda_start}` (lines 652–657): `newtonInitGuess`,
  `newtonInitGuess_mem_Icc`, `abs_newtonInitGuess_sub_le`, `tendsto_newtonInitGuess_dyadic`.
- Equation `\eqref{eq:ext_lapl_system}` and nested iteration shift (lines 714–726):
  `nestedIterationShift`, `nestedIterationShift_eq_one_sub_sqrt`.
- Line 744 (floor/ceil quality criterion): `passesFloorCeilQualityCriterion`,
  `newtonInitGuess_mem_Ioo_of_quality`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_09116

open Filter MeasureTheory MetricGraph Set Topology
open scoped ENNReal InnerProductSpace

section EigenvalueBounds

/-! ### 1. Edge-Length Scaling and Courant–Fischer Monotonicity -/

private lemma integral_Ioo_comp_mul_left {r ℓ₂ : ℝ} (hr : 0 < r) (hℓ₂ : 0 < ℓ₂) (f : ℝ → ℝ) :
    ∫ t in Ioo 0 ℓ₂, f (r * t) = r⁻¹ * ∫ s in Ioo 0 (r * ℓ₂), f s := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hℓ₂.le,
    intervalIntegral.integral_comp_mul_left f hr.ne', mul_zero,
    intervalIntegral.integral_of_le (mul_pos hr hℓ₂).le, integral_Ioc_eq_integral_Ioo,
    smul_eq_mul]

private lemma fderiv_mul_left_eq_toSpanSingleton (r x : ℝ) :
    fderiv ℝ (fun t : ℝ ↦ r * t) x = ContinuousLinearMap.toSpanSingleton ℝ r := by
  have hfn : (fun t : ℝ ↦ r * t) = (ContinuousLinearMap.toSpanSingleton ℝ r : ℝ → ℝ) := by
    ext t; simp [mul_comm]
  rw [hfn]; exact (ContinuousLinearMap.toSpanSingleton ℝ r).hasFDerivAt.fderiv

private lemma norm_toSpanSingleton_real {r : ℝ} (hr : 0 < r) :
    ‖ContinuousLinearMap.toSpanSingleton ℝ r‖ ≤ r := by
  refine ContinuousLinearMap.opNorm_le_bound _ hr.le fun x ↦ ?_
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs,
    abs_mul, abs_of_pos hr, mul_comm, Real.norm_eq_abs]

private lemma adjoint_toSpanSingleton_real (r : ℝ) :
    (ContinuousLinearMap.toSpanSingleton ℝ r).adjoint =
      ContinuousLinearMap.toSpanSingleton ℝ r := by
  ext
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, RCLike.inner_apply,
    conj_trivial]
  ring

private noncomputable abbrev scaleEdgeH1 {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (ℓ' : BEdge → ℝ) (hℓ' : ∀ e, 0 < ℓ' e)
    (e : BEdge) (u : G.EdgeH1 e) :
    TauCeti.W1p volume ⟨Ioo 0 (ℓ' e), isOpen_Ioo⟩ 2 :=
  let r := G.edgeLen e / ℓ' e
  have hr : 0 < r := div_pos (G.edgeLen_pos e) (hℓ' e)
  TauCeti.W1p.compL (fun t : ℝ ↦ r * t) (by simp)
    ((differentiable_id.const_mul r).differentiableOn)
    ((mul_right_injective₀ hr.ne').injOn)
    (fun t ht ↦ show r * t ∈ Ioo 0 (G.edgeLen e) from by
      have ht' : t ∈ Ioo 0 (ℓ' e) := ht
      exact ⟨mul_pos hr ht'.1, by
        have hlt : r * t < r * ℓ' e := mul_lt_mul_of_pos_left ht'.2 hr
        rwa [div_mul_cancel₀ _ (hℓ' e).ne'] at hlt⟩)
    (L := r)
    (fun x _ ↦ by rw [fderiv_mul_left_eq_toSpanSingleton]; exact norm_toSpanSingleton_real hr)
    hr
    (fun x _ ↦ by
      rw [fderiv_mul_left_eq_toSpanSingleton, ContinuousLinearMap.det_toSpanSingleton,
        abs_of_pos hr])
    u

private lemma scaleEdgeH1_value_ae {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (ℓ' : BEdge → ℝ) (hℓ' : ∀ e, 0 < ℓ' e)
    (e : BEdge) (u : G.EdgeH1 e) :
    TauCeti.W1p.value (scaleEdgeH1 G ℓ' hℓ' e u) =ᵐ[
      volume.restrict (Ioo 0 (ℓ' e))]
      fun t ↦ TauCeti.W1p.value u ((G.edgeLen e / ℓ' e) * t) :=
  TauCeti.W1p.value_compL_ae _ _ _ _ _ _ _ _ u

private lemma scaleEdgeH1_gradient_ae {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (ℓ' : BEdge → ℝ) (hℓ' : ∀ e, 0 < ℓ' e)
    (e : BEdge) (u : G.EdgeH1 e) :
    TauCeti.W1p.gradient (scaleEdgeH1 G ℓ' hℓ' e u) =ᵐ[
      volume.restrict (Ioo 0 (ℓ' e))]
      fun t ↦ (G.edgeLen e / ℓ' e) * TauCeti.W1p.gradient u ((G.edgeLen e / ℓ' e) * t) := by
  let r := G.edgeLen e / ℓ' e
  have hr : 0 < r := div_pos (G.edgeLen_pos e) (hℓ' e)
  have hgrad := TauCeti.W1p.gradient_compL_ae
    (U := ⟨Ioo 0 (ℓ' e), isOpen_Ioo⟩) (V := ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩)
    (fun t : ℝ ↦ r * t) (by simp)
    ((differentiable_id.const_mul r).differentiableOn)
    ((mul_right_injective₀ hr.ne').injOn)
    (fun t ht ↦ show r * t ∈ Ioo 0 (G.edgeLen e) from by
      have ht' : t ∈ Ioo 0 (ℓ' e) := ht
      exact ⟨mul_pos hr ht'.1, by
        have hlt : r * t < r * ℓ' e := mul_lt_mul_of_pos_left ht'.2 hr
        rwa [div_mul_cancel₀ _ (hℓ' e).ne'] at hlt⟩)
    (fun x _ ↦ (fderiv_mul_left_eq_toSpanSingleton r x).symm ▸ norm_toSpanSingleton_real hr)
    hr
    (fun x _ ↦ by
      rw [fderiv_mul_left_eq_toSpanSingleton, ContinuousLinearMap.det_toSpanSingleton,
        abs_of_pos hr])
    u
  dsimp only [r] at hgrad
  filter_upwards [hgrad] with t ht
  rw [ht, fderiv_mul_left_eq_toSpanSingleton, adjoint_toSpanSingleton_real,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]

private lemma scaleEdgeH1_rep {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (ℓ' : BEdge → ℝ) (hℓ' : ∀ e, 0 < ℓ' e)
    (e : BEdge) (u : G.EdgeH1 e) (t : ℝ) (ht : t ∈ Icc 0 (ℓ' e)) :
    TauCeti.W1p.intervalRepresentativeL (hℓ' e) (scaleEdgeH1 G ℓ' hℓ' e u) ⟨t, ht⟩ =
      TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos e) u
        ⟨(G.edgeLen e / ℓ' e) * t, by
          have hr : 0 < G.edgeLen e / ℓ' e := div_pos (G.edgeLen_pos e) (hℓ' e)
          have hmul : (G.edgeLen e / ℓ' e) * ℓ' e = G.edgeLen e :=
            div_mul_cancel₀ _ (hℓ' e).ne'
          exact ⟨mul_nonneg hr.le ht.1, by
            calc (G.edgeLen e / ℓ' e) * t ≤ (G.edgeLen e / ℓ' e) * ℓ' e :=
                  mul_le_mul_of_nonneg_left ht.2 hr.le
              _ = G.edgeLen e := hmul⟩⟩ := by
  set r := G.edgeLen e / ℓ' e
  have hr : 0 < r := div_pos (G.edgeLen_pos e) (hℓ' e)
  have hmul : r * ℓ' e = G.edgeLen e := div_mul_cancel₀ _ (hℓ' e).ne'
  have hmaps : ∀ x ∈ Icc 0 (ℓ' e), r * x ∈ Icc 0 (G.edgeLen e) := fun x hx ↦
    ⟨mul_nonneg hr.le hx.1, by
      calc r * x ≤ r * ℓ' e := mul_le_mul_of_nonneg_left hx.2 hr.le
        _ = G.edgeLen e := hmul⟩
  let w : C(Icc 0 (ℓ' e), ℝ) :=
    ⟨fun x ↦ TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos e) u ⟨r * x.1, hmaps x.1 x.2⟩,
      (TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos e) u).continuous.comp
        ((continuous_const.mul continuous_subtype_val).subtype_mk fun x ↦ hmaps x.1 x.2)⟩
  have hw : TauCeti.W1p.intervalRepresentativeL (hℓ' e) (scaleEdgeH1 G ℓ' hℓ' e u) = w := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    have hae_u : ∀ᵐ s ∂volume, s ∈ Ioo 0 (G.edgeLen e) →
        TauCeti.W1p.value u s =
          (TauCeti.W1p.intervalRepresentativeL (G.edgeLen_pos e) u)
            (projIcc 0 (G.edgeLen e) (G.edgeLen_nonneg e) s) :=
      (ae_restrict_iff' measurableSet_Ioo).mp
        (TauCeti.W1p.value_ae_eq_intervalRepresentativeL (G.edgeLen_pos e) u)
    have hae_ru := ae_restrict_of_ae (s := Ioo 0 (ℓ' e))
      ((Measure.quasiMeasurePreserving_smul (μ := volume) hr.ne').ae hae_u)
    filter_upwards [scaleEdgeH1_value_ae G ℓ' hℓ' e u, hae_ru,
      ae_restrict_mem measurableSet_Ioo] with x ht1 ht2 htmem
    have hxIcc : x ∈ Icc 0 (ℓ' e) := Ioo_subset_Icc_self htmem
    have hrxIoo : r * x ∈ Ioo 0 (G.edgeLen e) := ⟨mul_pos hr htmem.1, by
      have hlt : r * x < r * ℓ' e := mul_lt_mul_of_pos_left htmem.2 hr
      rwa [hmul] at hlt⟩
    have ht2' := ht2 (by simpa only [smul_eq_mul] using hrxIoo)
    simp only [smul_eq_mul] at ht2'
    rw [ht1, show G.edgeLen e / ℓ' e * x = r * x from rfl, ht2',
      projIcc_of_mem (hℓ' e).le hxIcc,
      projIcc_of_mem (G.edgeLen_nonneg e) (hmaps x hxIcc)]; rfl
  exact congrArg (fun f : C(Icc 0 (ℓ' e), ℝ) ↦ f ⟨t, ht⟩) hw

private lemma scaleEdgeH1_roundtrip {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (ℓ' : BEdge → ℝ) (hℓ' : ∀ e, 0 < ℓ' e)
    (e : BEdge) (u : G.EdgeH1 e) :
    scaleEdgeH1 (withEdgeLen G ℓ' hℓ') (G.edgeLen) (G.edgeLen_pos) e
      (scaleEdgeH1 G ℓ' hℓ' e u) = u := by
  let r := G.edgeLen e / ℓ' e
  have hr : 0 < r := div_pos (G.edgeLen_pos e) (hℓ' e)
  have hinv : (withEdgeLen G ℓ' hℓ').edgeLen e / G.edgeLen e = r⁻¹ := by
    rw [withEdgeLen_edgeLen, inv_div]
  exact TauCeti.W1p.compL_compL_of_leftInvOn
    (Φ := fun s : ℝ ↦ ((withEdgeLen G ℓ' hℓ').edgeLen e / G.edgeLen e) * s)
    (Ψ := fun t : ℝ ↦ r * t)
    (hp := by simp)
    (hΦ := (differentiable_id.const_mul _).differentiableOn)
    (hinj := (mul_right_injective₀
      (div_pos (hℓ' e) (G.edgeLen_pos e)).ne').injOn)
    (hmaps := fun s hs ↦ show ((withEdgeLen G ℓ' hℓ').edgeLen e / G.edgeLen e) * s ∈
        Ioo 0 ((withEdgeLen G ℓ' hℓ').edgeLen e) from by
      have hs' : s ∈ Ioo 0 (G.edgeLen e) := hs
      exact ⟨mul_pos (div_pos (hℓ' e) (G.edgeLen_pos e)) hs'.1, by
        have hlt : ((withEdgeLen G ℓ' hℓ').edgeLen e / G.edgeLen e) * s <
            ((withEdgeLen G ℓ' hℓ').edgeLen e / G.edgeLen e) * G.edgeLen e :=
          mul_lt_mul_of_pos_left hs'.2 (div_pos (hℓ' e) (G.edgeLen_pos e))
        rwa [div_mul_cancel₀ _ (G.edgeLen_pos e).ne'] at hlt⟩)
    (hL := fun y _ ↦
      (fderiv_mul_left_eq_toSpanSingleton _ y).symm ▸
        norm_toSpanSingleton_real (div_pos (hℓ' e) (G.edgeLen_pos e)))
    (hc := div_pos (hℓ' e) (G.edgeLen_pos e))
    (hdet := fun y _ ↦ by
      rw [fderiv_mul_left_eq_toSpanSingleton, ContinuousLinearMap.det_toSpanSingleton,
        withEdgeLen_edgeLen, abs_of_pos (div_pos (hℓ' e) (G.edgeLen_pos e))])
    (hΨ := (differentiable_id.const_mul r).differentiableOn)
    (hΨinj := (mul_right_injective₀ hr.ne').injOn)
    (hΨmaps := fun t ht ↦ show r * t ∈ Ioo 0 (G.edgeLen e) from by
      have ht' : t ∈ Ioo 0 ((withEdgeLen G ℓ' hℓ').edgeLen e) := ht
      exact ⟨mul_pos hr ht'.1, by
        have hlt : r * t < r * ℓ' e := mul_lt_mul_of_pos_left ht'.2 hr
        rwa [div_mul_cancel₀ _ (hℓ' e).ne'] at hlt⟩)
    (hΨL := fun y _ ↦
      (fderiv_mul_left_eq_toSpanSingleton r y).symm ▸ norm_toSpanSingleton_real hr)
    (hc' := hr)
    (hΨdet := fun y _ ↦ by
      rw [fderiv_mul_left_eq_toSpanSingleton, ContinuousLinearMap.det_toSpanSingleton,
        abs_of_pos hr])
    (hΨΦ := fun s _ ↦ by
      dsimp only; rw [hinv, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul])
    u

private noncomputable def scaleFormDomain {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (ℓ' : BEdge → ℝ) (hℓ' : ∀ e, 0 < ℓ' e)
    (u : G.FormDomain ∅) : (withEdgeLen G ℓ' hℓ').FormDomain ∅ :=
  let f : (withEdgeLen G ℓ' hℓ').GraphH1 :=
    WithLp.toLp 2 (fun e ↦ scaleEdgeH1 G ℓ' hℓ' e (u.1 e))
  ⟨f, by
    rw [mem_formDomainSubmodule_iff]
    refine ⟨fun v h₁ h₂ ↦ ?_, fun _ hv ↦ hv.elim⟩
    have htr (h : (withEdgeLen G ℓ' hℓ').IncidHalfEdge v) :
        (withEdgeLen G ℓ' hℓ').halfEdgeTraceL h f = FormDomain.vertexVal u v := by
      cases h with
      | outEdge e he =>
        have he' : G.src e = v := he
        rw [halfEdgeTraceL_outEdge, edgeH1RepMap_def]
        exact (scaleEdgeH1_rep G ℓ' hℓ' e (u.1 e) 0 (left_mem_Icc.mpr (hℓ' e).le)).trans
          (by simpa [FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply, edgeH1RepMap_def,
            projIcc_left (G.edgeLen_nonneg e), he'] using FormDomain.edgeRep_at_zero u e)
      | inEdge e he =>
        have he' : G.tgt e = v := he
        rw [halfEdgeTraceL_inEdge, edgeH1RepMap_def]
        exact (scaleEdgeH1_rep G ℓ' hℓ' e (u.1 e) (ℓ' e) (right_mem_Icc.mpr (hℓ' e).le)).trans
          (by simpa [div_mul_cancel₀ _ (hℓ' e).ne', FormDomain.edgeRep_def,
            FormDomain.edgeRepMap_apply, edgeH1RepMap_def,
            projIcc_right (G.edgeLen_nonneg e), he'] using FormDomain.edgeRep_at_edgeLen u e)
      | ray r _ => exact r.elim
    rw [htr h₁, htr h₂]⟩

/-- Linear equivalence `G.FormDomain ∅ ≃ₗ[ℝ] (withEdgeLen G ℓ' hℓ').FormDomain ∅` induced by the
edgewise affine rescaling $t \mapsto (\ell_e / \ell'_e)\,t$. -/
noncomputable def withEdgeLenFormDomainEquiv {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (ℓ' : BEdge → ℝ) (hℓ' : ∀ e, 0 < ℓ' e) :
    G.FormDomain ∅ ≃ₗ[ℝ] (withEdgeLen G ℓ' hℓ').FormDomain ∅ where
  toFun := scaleFormDomain G ℓ' hℓ'
  invFun := scaleFormDomain (withEdgeLen G ℓ' hℓ') G.edgeLen G.edgeLen_pos
  map_add' u w := Subtype.ext (PiLp.ext fun e ↦
    (TauCeti.W1p.compL _ _ _ _ _ _ _ _).map_add (u.1 e) (w.1 e))
  map_smul' c u := Subtype.ext (PiLp.ext fun e ↦
    (TauCeti.W1p.compL _ _ _ _ _ _ _ _).map_smul c (u.1 e))
  left_inv u := Subtype.ext (PiLp.ext fun e ↦ scaleEdgeH1_roundtrip G ℓ' hℓ' e (u.1 e))
  right_inv w :=
    Subtype.ext (PiLp.ext fun e ↦ scaleEdgeH1_roundtrip (withEdgeLen G ℓ' hℓ') G.edgeLen
      G.edgeLen_pos e (w.1 e))

private lemma scaleFormDomain_edge_norm_sq {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (ℓ' : BEdge → ℝ) (hℓ' : ∀ e, 0 < ℓ' e)
    (u : G.FormDomain ∅) (e : BEdge) :
    ∫ t in Ioo 0 ((withEdgeLen G ℓ' hℓ').edgeLen e),
      (FormDomain.toL2 (withEdgeLenFormDomainEquiv G ℓ' hℓ' u) e t) ^ 2 =
    (ℓ' e / G.edgeLen e) * ∫ s in Ioo 0 (G.edgeLen e), (FormDomain.toL2 u e s) ^ 2 := by
  set r := G.edgeLen e / ℓ' e
  have hr : 0 < r := div_pos (G.edgeLen_pos e) (hℓ' e)
  have hae : (fun t ↦ (FormDomain.toL2 (withEdgeLenFormDomainEquiv G ℓ' hℓ' u) e t) ^ 2) =ᵐ[
      volume.restrict (Ioo 0 ((withEdgeLen G ℓ' hℓ').edgeLen e))]
      fun t ↦ (FormDomain.toL2 u e (r * t)) ^ 2 := by
    filter_upwards [scaleEdgeH1_value_ae G ℓ' hℓ' e (u.1 e)] with t ht
    rw [FormDomain.toL2_apply, FormDomain.toL2_apply]
    exact congrArg (· ^ 2) ht
  rw [integral_congr_ae hae,
    integral_Ioo_comp_mul_left hr ((withEdgeLen G ℓ' hℓ').edgeLen_pos e)
      (fun s ↦ (FormDomain.toL2 u e s) ^ 2),
    withEdgeLen_edgeLen, div_mul_cancel₀ _ (hℓ' e).ne', inv_div]

private lemma scaleFormDomain_edge_deriv_norm_sq {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (ℓ' : BEdge → ℝ) (hℓ' : ∀ e, 0 < ℓ' e)
    (u : G.FormDomain ∅) (e : BEdge) :
    ∫ t in Ioo 0 ((withEdgeLen G ℓ' hℓ').edgeLen e),
      (FormDomain.toDerivL2 (withEdgeLenFormDomainEquiv G ℓ' hℓ' u) e t) ^ 2 =
    (G.edgeLen e / ℓ' e) * ∫ s in Ioo 0 (G.edgeLen e), (FormDomain.toDerivL2 u e s) ^ 2 := by
  set r := G.edgeLen e / ℓ' e
  have hr : 0 < r := div_pos (G.edgeLen_pos e) (hℓ' e)
  have hae : (fun t ↦ (FormDomain.toDerivL2 (withEdgeLenFormDomainEquiv G ℓ' hℓ' u) e t) ^ 2) =ᵐ[
      volume.restrict (Ioo 0 ((withEdgeLen G ℓ' hℓ').edgeLen e))]
      fun t ↦ r ^ 2 * (FormDomain.toDerivL2 u e (r * t)) ^ 2 := by
    filter_upwards [scaleEdgeH1_gradient_ae G ℓ' hℓ' e (u.1 e)] with t ht
    rw [FormDomain.toDerivL2_apply, FormDomain.toDerivL2_apply]
    change (TauCeti.W1p.gradient (scaleEdgeH1 G ℓ' hℓ' e (u.1 e)) t) ^ 2 = _
    rw [ht]
    ring
  rw [integral_congr_ae hae, integral_const_mul,
    integral_Ioo_comp_mul_left hr ((withEdgeLen G ℓ' hℓ').edgeLen_pos e)
      (fun s ↦ (FormDomain.toDerivL2 u e s) ^ 2),
    withEdgeLen_edgeLen, div_mul_cancel₀ _ (hℓ' e).ne']
  field_simp [hr.ne']

private lemma norm_toL2_sq_eq_sum_integral {V BEdge : Type*} [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (u : G.FormDomain ∅) :
    ‖FormDomain.toL2 u‖ ^ 2 =
      ∑ e : BEdge, ∫ s in Ioo 0 (G.edgeLen e), (FormDomain.toL2 u e s) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, G.inner_graphL2_eq_sum]
  refine Finset.sum_congr rfl fun e _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  ring

private lemma schrodingerForm_self_eq_sum_integral {V BEdge : Type*} [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (u : G.FormDomain ∅) :
    G.schrodingerForm ∅ 0 0 u u =
      ∑ e : BEdge, ∫ s in Ioo 0 (G.edgeLen e), (FormDomain.toDerivL2 u e s) ^ 2 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [schrodingerForm_apply]
  have hpot : ∑ e : BEdge, ∫ x in Ioo 0 (G.edgeLen e),
      ((0 : G.GraphL2) e : ℝ → ℝ) x * FormDomain.edgeRep u e x * FormDomain.edgeRep u e x = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hz : (fun x ↦ ((0 : G.GraphL2) e : ℝ → ℝ) x *
        FormDomain.edgeRep u e x * FormDomain.edgeRep u e x) =ᵐ[
          volume.restrict (Ioo 0 (G.edgeLen e))] fun _ ↦ 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))] with x hx
      change ((0 : Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen e)))) : ℝ → ℝ) x * _ * _ = 0
      rw [hx, Pi.zero_apply, zero_mul, zero_mul]
    rw [integral_congr_ae hz, integral_zero]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, hpot]
  rw [G.inner_graphL2_eq_sum]
  refine Finset.sum_congr rfl fun e _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  ring

private lemma schrodingerEigval_le_mul_of_rayleigh_le {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    [Finite V₁] [Finite V₂] [Fintype BEdge₁] [Fintype BEdge₂] [Nonempty BEdge₁]
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
    (T : G₁.FormDomain ∅ ≃ₗ[ℝ] G₂.FormDomain ∅) {C : ℝ} (hC : 0 < C)
    (hray : ∀ u : G₁.FormDomain ∅,
      G₂.schrodingerForm ∅ 0 0 (T u) (T u) / ‖FormDomain.toL2 (T u)‖ ^ 2 ≤
        C * (G₁.schrodingerForm ∅ 0 0 u u / ‖FormDomain.toL2 u‖ ^ 2))
    (k : ℕ) :
    G₂.schrodingerEigval ∅ 0 0 k ≤ C * G₁.schrodingerEigval ∅ 0 0 k := by
  rw [schrodingerEigval_def, schrodingerEigval_def]
  have hnonempty : { r : ℝ | ∃ E : Submodule ℝ (G₁.FormDomain ∅), Module.finrank ℝ E = k + 1 ∧
      r = sSup { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
        s = G₁.schrodingerForm ∅ 0 0 u u / ‖FormDomain.toL2 u‖ ^ 2 } }.Nonempty := by
    obtain ⟨basis, eigvec, -, -, hJ, -⟩ := G₁.exists_schrodinger_eigenbasis ∅ 0 0
    let v : Fin (k + 1) → G₁.FormDomain ∅ := fun j ↦ eigvec j.1
    have horth : Orthonormal ℝ (fun j : Fin (k + 1) ↦ FormDomain.toL2 (v j)) := by
      rw [orthonormal_iff_ite]; intro i j
      rw [show v i = eigvec i.1 from rfl, show v j = eigvec j.1 from rfl, hJ, hJ,
        orthonormal_iff_ite.mp basis.orthonormal i.1 j.1]
      simp [Fin.ext_iff]
    have hlin : LinearIndependent ℝ v :=
      horth.linearIndependent.of_comp (FormDomain.toL2 (G := G₁) (D := ∅)).toLinearMap
    exact ⟨_, Submodule.span ℝ (Set.range v),
      by rw [finrank_span_eq_card hlin, Fintype.card_fin], rfl⟩
  have hbdd : BddBelow { r : ℝ | ∃ E : Submodule ℝ (G₂.FormDomain ∅), Module.finrank ℝ E = k + 1 ∧
      r = sSup { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
        s = G₂.schrodingerForm ∅ 0 0 u u / ‖FormDomain.toL2 u‖ ^ 2 } } := by
    refine ⟨0, ?_⟩
    rintro _ ⟨E, hfinE, rfl⟩
    have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
    have hne : E ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfinE; omega
    obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hnum : 0 ≤ G₂.schrodingerForm ∅ 0 0 u₀ u₀ := by
      rw [schrodingerForm_self_eq_sum_integral]
      exact Finset.sum_nonneg fun e _ ↦ integral_nonneg fun s ↦ sq_nonneg _
    exact (div_nonneg hnum (MetricGraph.norm_toL2_sq_pos hu₀_ne).le).trans
      (le_csSup (MetricGraph.bddAbove_rayleigh_on_finiteDimensional E)
        ⟨u₀, hu₀_mem, hu₀_ne, rfl⟩)
  refine (div_le_iff₀' hC).mp (le_csInf hnonempty ?_)
  rintro _ ⟨E, hfinE, rfl⟩
  refine (div_le_iff₀' hC).mpr ?_
  let E₂ : Submodule ℝ (G₂.FormDomain ∅) := E.map T.toLinearMap
  have hfinE₂ : Module.finrank ℝ E₂ = k + 1 := by
    rw [← (E.equivMapOfInjective T.toLinearMap T.injective).finrank_eq, hfinE]
  refine (csInf_le hbdd ⟨E₂, hfinE₂, rfl⟩).trans ?_
  have hne : E ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfinE; omega
  obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hTu₀_ne : T u₀ ≠ 0 := fun h0 ↦ hu₀_ne (T.injective (h0.trans (map_zero T).symm))
  have hnonempty₁ : { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
      s = G₁.schrodingerForm ∅ 0 0 u u / ‖FormDomain.toL2 u‖ ^ 2 }.Nonempty :=
    ⟨_, u₀, hu₀_mem, hu₀_ne, rfl⟩
  have hnonempty₂ : { s : ℝ | ∃ v ∈ E₂, v ≠ 0 ∧
      s = G₂.schrodingerForm ∅ 0 0 v v / ‖FormDomain.toL2 v‖ ^ 2 }.Nonempty :=
    ⟨_, T u₀, Submodule.mem_map_of_mem hu₀_mem, hTu₀_ne, rfl⟩
  have hbdd₁ : BddAbove { s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
      s = G₁.schrodingerForm ∅ 0 0 u u / ‖FormDomain.toL2 u‖ ^ 2 } := by
    have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
    exact MetricGraph.bddAbove_rayleigh_on_finiteDimensional E
  refine csSup_le hnonempty₂ ?_
  rintro _ ⟨v, hvE₂, hv_ne, rfl⟩
  obtain ⟨u, huE, rfl⟩ := Submodule.mem_map.mp hvE₂
  have hu_ne : u ≠ 0 := fun h0 ↦ hv_ne (by rw [h0, map_zero])
  exact (hray u).trans
    (mul_le_mul_of_nonneg_left (le_csSup hbdd₁ ⟨u, huE, hu_ne, rfl⟩) hC.le)

/-- **Two-sided edge-length spectral scaling bound**: if two positive edge-length vectors
$\boldsymbol{\ell}, \boldsymbol{\ell}'$ on the same combinatorial multigraph satisfy
$0 < \alpha \le \ell_e / \ell'_e \le \beta$ for all edges $e$, then every Courant-Fischer
eigenvalue satisfies
$$\alpha^2 \lambda_k(\Gamma) \le \lambda_k(\Gamma') \le \beta^2 \lambda_k(\Gamma).$$ -/
private lemma schrodingerEigval_withEdgeLen_upper {V BEdge : Type*}
    [Finite V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (ℓ' : BEdge → ℝ) (hℓ' : ∀ e, 0 < ℓ' e)
    {β : ℝ} (hβ : 0 < β) (hhigh : ∀ e : BEdge, G.edgeLen e / ℓ' e ≤ β) (k : ℕ) :
    (withEdgeLen G ℓ' hℓ').schrodingerEigval ∅ 0 0 k ≤
      β ^ 2 * G.schrodingerEigval ∅ 0 0 k := by
  let T := withEdgeLenFormDomainEquiv G ℓ' hℓ'
  refine schrodingerEigval_le_mul_of_rayleigh_le T (sq_pos_of_pos hβ) (fun u ↦ ?_) k
  by_cases hu0 : u = 0
  · subst hu0
    rw [T.map_zero, ((withEdgeLen G ℓ' hℓ').schrodingerForm ∅ 0 0).map_zero,
      zero_apply, (G.schrodingerForm ∅ 0 0).map_zero,
      zero_apply, zero_div, zero_div, mul_zero]
  · rw [schrodingerForm_self_eq_sum_integral, schrodingerForm_self_eq_sum_integral,
      norm_toL2_sq_eq_sum_integral, norm_toL2_sq_eq_sum_integral]
    have hnum_le : ∑ e : BEdge, ∫ t in Ioo 0 ((withEdgeLen G ℓ' hℓ').edgeLen e),
        (FormDomain.toDerivL2 (T u) e t) ^ 2 ≤
        β * ∑ e : BEdge, ∫ s in Ioo 0 (G.edgeLen e), (FormDomain.toDerivL2 u e s) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      rw [scaleFormDomain_edge_deriv_norm_sq]
      exact mul_le_mul_of_nonneg_right (hhigh e)
        (integral_nonneg fun s ↦ sq_nonneg _)
    have hden_ge : β⁻¹ * ∑ e : BEdge, ∫ s in Ioo 0 (G.edgeLen e), (FormDomain.toL2 u e s) ^ 2 ≤
        ∑ e : BEdge, ∫ t in Ioo 0 ((withEdgeLen G ℓ' hℓ').edgeLen e),
          (FormDomain.toL2 (T u) e t) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      rw [scaleFormDomain_edge_norm_sq]
      have hinv : β⁻¹ ≤ ℓ' e / G.edgeLen e := by
        rw [← inv_div]; exact inv_anti₀ (div_pos (G.edgeLen_pos e) (hℓ' e)) (hhigh e)
      exact mul_le_mul_of_nonneg_right hinv (integral_nonneg fun s ↦ sq_nonneg _)
    have hden1 : 0 < ∑ e : BEdge, ∫ s in Ioo 0 (G.edgeLen e), (FormDomain.toL2 u e s) ^ 2 := by
      rw [← norm_toL2_sq_eq_sum_integral]
      exact MetricGraph.norm_toL2_sq_pos hu0
    have hnum1 : 0 ≤ ∑ e : BEdge, ∫ s in Ioo 0 (G.edgeLen e), (FormDomain.toDerivL2 u e s) ^ 2 :=
      Finset.sum_nonneg fun e _ ↦ integral_nonneg fun s ↦ sq_nonneg _
    calc (∑ e : BEdge, ∫ t in Ioo 0 ((withEdgeLen G ℓ' hℓ').edgeLen e),
            (FormDomain.toDerivL2 (T u) e t) ^ 2) /
          (∑ e : BEdge, ∫ t in Ioo 0 ((withEdgeLen G ℓ' hℓ').edgeLen e),
            (FormDomain.toL2 (T u) e t) ^ 2)
        ≤ (β * ∑ e : BEdge, ∫ s in Ioo 0 (G.edgeLen e), (FormDomain.toDerivL2 u e s) ^ 2) /
            (β⁻¹ * ∑ e : BEdge, ∫ s in Ioo 0 (G.edgeLen e), (FormDomain.toL2 u e s) ^ 2) :=
          div_le_div₀ (mul_nonneg hβ.le hnum1) hnum_le (mul_pos (inv_pos.mpr hβ) hden1) hden_ge
      _ = β ^ 2 * ((∑ e : BEdge, ∫ s in Ioo 0 (G.edgeLen e), (FormDomain.toDerivL2 u e s) ^ 2) /
            (∑ e : BEdge, ∫ s in Ioo 0 (G.edgeLen e), (FormDomain.toL2 u e s) ^ 2)) := by
          rw [div_mul_eq_div_div, div_inv_eq_mul]; ring

/-- **Two-sided edge-length spectral scaling bound**: if two positive edge-length vectors
$\boldsymbol{\ell}, \boldsymbol{\ell}'$ on the same combinatorial multigraph satisfy
$0 < \alpha \le \ell_e / \ell'_e \le \beta$ for all edges $e$, then every Courant-Fischer
eigenvalue satisfies
$$\alpha^2 \lambda_k(\Gamma) \le \lambda_k(\Gamma') \le \beta^2 \lambda_k(\Gamma).$$ -/
theorem schrodingerEigval_withEdgeLen_sandwich {V BEdge : Type*}
    [Finite V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (ℓ' : BEdge → ℝ) (hℓ' : ∀ e, 0 < ℓ' e)
    {α β : ℝ} (hα : 0 < α)
    (hlow : ∀ e : BEdge, α ≤ G.edgeLen e / ℓ' e)
    (hhigh : ∀ e : BEdge, G.edgeLen e / ℓ' e ≤ β) (k : ℕ) :
    α ^ 2 * G.schrodingerEigval ∅ 0 0 k ≤
      (withEdgeLen G ℓ' hℓ').schrodingerEigval ∅ 0 0 k ∧
    (withEdgeLen G ℓ' hℓ').schrodingerEigval ∅ 0 0 k ≤
      β ^ 2 * G.schrodingerEigval ∅ 0 0 k := by
  have hβ : 0 < β := hα.trans_le ((hlow (Classical.arbitrary BEdge)).trans
    (hhigh (Classical.arbitrary BEdge)))
  refine ⟨?_, schrodingerEigval_withEdgeLen_upper G ℓ' hℓ' hβ hhigh k⟩
  have hlow' : ∀ e : BEdge, (withEdgeLen G ℓ' hℓ').edgeLen e / G.edgeLen e ≤ α⁻¹ := fun e ↦ by
    rw [withEdgeLen_edgeLen, ← inv_div]; exact inv_anti₀ hα (hlow e)
  have hinv_bound := schrodingerEigval_withEdgeLen_upper (withEdgeLen G ℓ' hℓ') G.edgeLen
    G.edgeLen_pos (inv_pos.mpr hα) hlow' k
  have hwith : withEdgeLen (withEdgeLen G ℓ' hℓ') G.edgeLen G.edgeLen_pos = G := by
    cases G; rfl
  rw [hwith] at hinv_bound
  have hmul := mul_le_mul_of_nonneg_left hinv_bound (sq_nonneg α)
  rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hα.ne', one_pow, one_mul] at hmul

/-- **Eigenvalue monotonicity under edge lengthening** (`main.tex` lines 501–508 & 624–626): if
every edge of $\Gamma'$ is at least as long as the corresponding edge of $\Gamma$
($\ell_e \le \ell'_e$), then $\lambda_k(\Gamma') \le \lambda_k(\Gamma)$ for every
$k \in \mathbb{N}$. -/
theorem schrodingerEigval_withEdgeLen_le {V BEdge : Type*}
    [Finite V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (ℓ' : BEdge → ℝ) (hℓ' : ∀ e, 0 < ℓ' e)
    (hle : ∀ e : BEdge, G.edgeLen e ≤ ℓ' e) (k : ℕ) :
    (withEdgeLen G ℓ' hℓ').schrodingerEigval ∅ 0 0 k ≤ G.schrodingerEigval ∅ 0 0 k := by
  let α : ℝ := Finset.univ.inf' Finset.univ_nonempty fun e : BEdge ↦ G.edgeLen e / ℓ' e
  have hα : 0 < α := (Finset.lt_inf'_iff _).mpr fun e _ ↦ div_pos (G.edgeLen_pos e) (hℓ' e)
  have hlow : ∀ e : BEdge, α ≤ G.edgeLen e / ℓ' e := fun e ↦ Finset.inf'_le _ (Finset.mem_univ e)
  have hhigh : ∀ e : BEdge, G.edgeLen e / ℓ' e ≤ 1 := fun e ↦ (div_le_one (hℓ' e)).mpr (hle e)
  have h := (schrodingerEigval_withEdgeLen_sandwich G ℓ' hℓ' hα hlow hhigh k).2
  simpa only [one_pow, one_mul] using h

/-! ### 2. Equilateral Floor/Ceil Eigenvalue Sandwich and Convergence -/

/-- **Floor approximation upper bound** (`main.tex` lines 506 & 625): for every $k \in \mathbb{N}$
and $0 < h \le \min_e \ell_e$, $\lambda_k(\Gamma) \le
\lambda_k(\widetilde{\Gamma}_{\mathrm{fl}, h})$. -/
theorem schrodingerEigval_le_floorApproxGraph {V BEdge : Type*}
    [Finite V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (h : ℝ) (hh : 0 < h)
    (hle : ∀ e : BEdge, h ≤ G.edgeLen e) (k : ℕ) :
    G.schrodingerEigval ∅ 0 0 k ≤ (floorApproxGraph G h hh hle).schrodingerEigval ∅ 0 0 k := by
  let N := floorSubdivPNat G h hh hle
  let Gfl := withEdgeLen G (floorApproxLen G h) fun e ↦ mul_pos hh (Nat.cast_pos.mpr (N e).pos)
  have hsub : (floorApproxGraph G h hh hle).schrodingerEigval ∅ 0 0 k =
      Gfl.schrodingerEigval ∅ 0 0 k :=
    schrodingerEigval_subdivideEdges_eq Gfl N k
  rw [hsub]
  have hle' : ∀ e : BEdge, Gfl.edgeLen e ≤ G.edgeLen e :=
    (isEquilateralFloorApprox_def G (floorApproxLen G h)).mp
      (isEquilateralFloorApprox_floorApproxLen G hh)
  have hmono := schrodingerEigval_withEdgeLen_le Gfl G.edgeLen G.edgeLen_pos hle' k
  have hwith : withEdgeLen Gfl G.edgeLen G.edgeLen_pos = G := by
    cases G; rfl
  rwa [hwith] at hmono

/-- **Ceil approximation lower bound** (`main.tex` lines 506 & 625): for every $k \in \mathbb{N}$
and $h > 0$, $\lambda_k(\widetilde{\Gamma}_{\mathrm{ce}, h}) \le \lambda_k(\Gamma)$. -/
theorem ceilApproxGraph_schrodingerEigval_le {V BEdge : Type*}
    [Finite V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (h : ℝ) (hh : 0 < h) (k : ℕ) :
    (ceilApproxGraph G h hh).schrodingerEigval ∅ 0 0 k ≤ G.schrodingerEigval ∅ 0 0 k := by
  let N := ceilSubdivPNat G h hh
  let Gce := withEdgeLen G (ceilApproxLen G h) fun e ↦ mul_pos hh (Nat.cast_pos.mpr (N e).pos)
  have hsub : (ceilApproxGraph G h hh).schrodingerEigval ∅ 0 0 k =
      Gce.schrodingerEigval ∅ 0 0 k :=
    schrodingerEigval_subdivideEdges_eq Gce N k
  rw [hsub]
  exact schrodingerEigval_withEdgeLen_le G (ceilApproxLen G h)
    (fun e ↦ mul_pos hh (Nat.cast_pos.mpr (N e).pos))
    ((isEquilateralCeilApprox_def G (ceilApproxLen G h)).mp
      (isEquilateralCeilApprox_ceilApproxLen G hh)) k

/-- **Equilateral floor/ceil eigenvalue sandwich** (`main.tex` lines 506 & 625): for every
$k \in \mathbb{N}$ and $0 < h \le \min_e \ell_e$,
$$\lambda_k(\widetilde{\Gamma}_{\mathrm{ce}, h}) \le \lambda_k(\Gamma) \le
  \lambda_k(\widetilde{\Gamma}_{\mathrm{fl}, h}).$$ -/
theorem floor_ceil_schrodingerEigval_sandwich {V BEdge : Type*}
    [Finite V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (h : ℝ) (hh : 0 < h)
    (hle : ∀ e : BEdge, h ≤ G.edgeLen e) (k : ℕ) :
    (ceilApproxGraph G h hh).schrodingerEigval ∅ 0 0 k ≤ G.schrodingerEigval ∅ 0 0 k ∧
    G.schrodingerEigval ∅ 0 0 k ≤ (floorApproxGraph G h hh hle).schrodingerEigval ∅ 0 0 k :=
  ⟨ceilApproxGraph_schrodingerEigval_le G h hh k,
    schrodingerEigval_le_floorApproxGraph G h hh hle k⟩

/-- **Convergence of ceil-approximation eigenvalues as $h \to 0^+$** (`main.tex` lines 507, 612,
626): for every $k \in \mathbb{N}$, $\lambda_k(\widetilde{\Gamma}_{\mathrm{ce}, h}) \to
\lambda_k(\Gamma)$ as $h \to 0^+$. -/
theorem tendsto_ceilApproxGraph_schrodingerEigval {V BEdge : Type*}
    [Finite V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (k : ℕ) :
    Tendsto (fun p : {h : ℝ // 0 < h} ↦
      (ceilApproxGraph G p.1 p.2).schrodingerEigval ∅ 0 0 k)
      (comap Subtype.val (nhdsWithin 0 (Ioi 0)))
      (nhds (G.schrodingerEigval ∅ 0 0 k)) := by
  let ℓmin : ℝ := Finset.univ.inf' Finset.univ_nonempty G.edgeLen
  have hℓmin : 0 < ℓmin := (Finset.lt_inf'_iff _).mpr fun e _ ↦ G.edgeLen_pos e
  have hbound : ∀ p : {h : ℝ // 0 < h},
      (ℓmin / (ℓmin + p.1)) ^ 2 * G.schrodingerEigval ∅ 0 0 k ≤
        (ceilApproxGraph G p.1 p.2).schrodingerEigval ∅ 0 0 k := by
    intro p
    let N := ceilSubdivPNat G p.1 p.2
    let Gce := withEdgeLen G (ceilApproxLen G p.1) fun e ↦
      mul_pos p.2 (Nat.cast_pos.mpr (N e).pos)
    rw [show (ceilApproxGraph G p.1 p.2).schrodingerEigval ∅ 0 0 k =
      Gce.schrodingerEigval ∅ 0 0 k from schrodingerEigval_subdivideEdges_eq Gce N k]
    refine (schrodingerEigval_withEdgeLen_sandwich G (ceilApproxLen G p.1)
      (fun e ↦ mul_pos p.2 (Nat.cast_pos.mpr (N e).pos))
      (β := 1) (div_pos hℓmin (add_pos hℓmin p.2)) (fun e ↦ ?_) (fun e ↦ ?_) k).1
    · have hce_lt : ceilApproxLen G p.1 e ≤ G.edgeLen e + p.1 := by
        have hlt := Nat.ceil_lt_add_one (div_nonneg (G.edgeLen_pos e).le p.2.le)
        have hmul : (Nat.ceil (G.edgeLen e / p.1) : ℝ) * p.1 < G.edgeLen e + p.1 := by
          have h1 := mul_lt_mul_of_pos_right hlt p.2
          rwa [add_mul, div_mul_cancel₀ _ p.2.ne', one_mul] at h1
        change p.1 * (Nat.ceil (G.edgeLen e / p.1) : ℝ) ≤ G.edgeLen e + p.1
        linarith
      have hℓmin_le : ℓmin ≤ G.edgeLen e := Finset.inf'_le _ (Finset.mem_univ e)
      have h1 : ℓmin * (G.edgeLen e + p.1) ≤ G.edgeLen e * (ℓmin + p.1) := by nlinarith [p.2]
      calc ℓmin / (ℓmin + p.1) ≤ G.edgeLen e / (G.edgeLen e + p.1) :=
            (div_le_div_iff₀ (add_pos hℓmin p.2) (add_pos (G.edgeLen_pos e) p.2)).mpr h1
        _ ≤ G.edgeLen e / ceilApproxLen G p.1 e :=
            div_le_div_of_nonneg_left (G.edgeLen_pos e).le
              (mul_pos p.2 (Nat.cast_pos.mpr (N e).pos)) hce_lt
    · exact (div_le_one (mul_pos p.2 (Nat.cast_pos.mpr (N e).pos))).mpr
        ((isEquilateralCeilApprox_def G (ceilApproxLen G p.1)).mp
          (isEquilateralCeilApprox_ceilApproxLen G p.2) e)
  have hlim_low : Tendsto (fun p : {h : ℝ // 0 < h} ↦
      (ℓmin / (ℓmin + p.1)) ^ 2 * G.schrodingerEigval ∅ 0 0 k)
      (comap Subtype.val (nhdsWithin 0 (Ioi 0)))
      (nhds (G.schrodingerEigval ∅ 0 0 k)) := by
    have hval : Tendsto (fun p : {h : ℝ // 0 < h} ↦ p.1)
        (comap Subtype.val (nhdsWithin 0 (Ioi 0))) (nhds 0) :=
      tendsto_nhds_of_tendsto_nhdsWithin tendsto_comap
    have hratio : Tendsto (fun p : {h : ℝ // 0 < h} ↦ (ℓmin / (ℓmin + p.1)) ^ 2 *
        G.schrodingerEigval ∅ 0 0 k)
        (comap Subtype.val (nhdsWithin 0 (Ioi 0)))
        (nhds ((ℓmin / (ℓmin + 0)) ^ 2 * G.schrodingerEigval ∅ 0 0 k)) :=
      ((tendsto_const_nhds.div (tendsto_const_nhds.add hval) (by linarith)).pow 2).mul_const _
    simpa [div_self hℓmin.ne'] using hratio
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_low tendsto_const_nhds
    hbound (fun p ↦ ceilApproxGraph_schrodingerEigval_le G p.1 p.2 k)

/-- **Convergence of Algorithm 1 dyadic ceil approximations** (`main.tex` lines 523 & 611): for
$h_J = 2^{-J}$, $\lambda_k(\widetilde{\Gamma}_{\mathrm{ce}, 2^{-J}}) \to \lambda_k(\Gamma)$ as
$J \to \infty$. -/
theorem tendsto_ceilApproxGraph_schrodingerEigval_dyadic {V BEdge : Type*}
    [Finite V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (k : ℕ) :
    Tendsto (fun J : ℕ ↦
      (ceilApproxGraph G ((2 : ℝ)⁻¹ ^ J) (pow_pos (by norm_num) J)).schrodingerEigval ∅ 0 0 k)
      atTop (nhds (G.schrodingerEigval ∅ 0 0 k)) := by
  have hpow : Tendsto (fun J : ℕ ↦ (⟨(2 : ℝ)⁻¹ ^ J, pow_pos (by norm_num) J⟩ : {h : ℝ // 0 < h}))
      atTop (comap Subtype.val (nhdsWithin 0 (Ioi 0))) := by
    rw [tendsto_comap_iff, tendsto_nhdsWithin_iff]
    exact ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall fun J ↦ pow_pos (by norm_num) J⟩
  exact (tendsto_ceilApproxGraph_schrodingerEigval G k).comp hpow

/-- **Convergence of floor-approximation eigenvalues as $h \to 0^+$** (`main.tex` lines 507, 612,
626): for every $k \in \mathbb{N}$ and $h \in (0, \min_e \ell_e]$,
$\lambda_k(\widetilde{\Gamma}_{\mathrm{fl}, h}) \to \lambda_k(\Gamma)$ as $h \to 0^+$. -/
theorem tendsto_floorApproxGraph_schrodingerEigval {V BEdge : Type*}
    [Finite V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (k : ℕ) :
    Tendsto (fun p : {h : ℝ // 0 < h ∧ ∀ e : BEdge, h ≤ G.edgeLen e} ↦
      (floorApproxGraph G p.1 p.2.1 p.2.2).schrodingerEigval ∅ 0 0 k)
      (comap Subtype.val (nhdsWithin 0 (Ioi 0)))
      (nhds (G.schrodingerEigval ∅ 0 0 k)) := by
  let ℓmin : ℝ := Finset.univ.inf' Finset.univ_nonempty G.edgeLen
  have hℓmin : 0 < ℓmin := (Finset.lt_inf'_iff _).mpr fun e _ ↦ G.edgeLen_pos e
  have hbound : ∀ p : {h : ℝ // 0 < h ∧ ∀ e : BEdge, h ≤ G.edgeLen e},
      p.1 < ℓmin →
      (floorApproxGraph G p.1 p.2.1 p.2.2).schrodingerEigval ∅ 0 0 k ≤
        (ℓmin / (ℓmin - p.1)) ^ 2 * G.schrodingerEigval ∅ 0 0 k := by
    intro p hp_lt
    let N := floorSubdivPNat G p.1 p.2.1 p.2.2
    let Gfl := withEdgeLen G (floorApproxLen G p.1) fun e ↦
      mul_pos p.2.1 (Nat.cast_pos.mpr (N e).pos)
    rw [show (floorApproxGraph G p.1 p.2.1 p.2.2).schrodingerEigval ∅ 0 0 k =
      Gfl.schrodingerEigval ∅ 0 0 k from schrodingerEigval_subdivideEdges_eq Gfl N k]
    refine (schrodingerEigval_withEdgeLen_sandwich G (floorApproxLen G p.1)
      (fun e ↦ mul_pos p.2.1 (Nat.cast_pos.mpr (N e).pos))
      (α := 1) zero_lt_one (fun e ↦ (one_le_div (mul_pos p.2.1 (Nat.cast_pos.mpr (N e).pos))).mpr
        ((isEquilateralFloorApprox_def G (floorApproxLen G p.1)).mp
          (isEquilateralFloorApprox_floorApproxLen G p.2.1) e)) (fun e ↦ ?_) k).2
    have hfl_gt : G.edgeLen e - p.1 < floorApproxLen G p.1 e := by
      have hlt : G.edgeLen e < ((floorSubdivCount G p.1 e : ℝ) + 1) * p.1 :=
        (div_lt_iff₀ p.2.1).mp (Nat.lt_floor_add_one (G.edgeLen e / p.1))
      change G.edgeLen e - p.1 < p.1 * (floorSubdivCount G p.1 e : ℝ)
      linarith
    have hℓmin_le : ℓmin ≤ G.edgeLen e := Finset.inf'_le _ (Finset.mem_univ e)
    have hp_edge : p.1 < G.edgeLen e := lt_of_lt_of_le hp_lt hℓmin_le
    have h1 : G.edgeLen e * (ℓmin - p.1) ≤ ℓmin * (G.edgeLen e - p.1) := by nlinarith [p.2.1]
    calc G.edgeLen e / floorApproxLen G p.1 e
        ≤ G.edgeLen e / (G.edgeLen e - p.1) :=
          div_le_div_of_nonneg_left (G.edgeLen_pos e).le (sub_pos.mpr hp_edge) hfl_gt.le
      _ ≤ ℓmin / (ℓmin - p.1) :=
          (div_le_div_iff₀ (sub_pos.mpr hp_edge) (sub_pos.mpr hp_lt)).mpr h1
  have hev : ∀ᶠ p : {h : ℝ // 0 < h ∧ ∀ e : BEdge, h ≤ G.edgeLen e} in
      comap Subtype.val (nhdsWithin 0 (Ioi 0)), p.1 < ℓmin := by
    have hval : Tendsto (fun p : {h : ℝ // 0 < h ∧ ∀ e : BEdge, h ≤ G.edgeLen e} ↦ p.1)
        (comap Subtype.val (nhdsWithin 0 (Ioi 0))) (nhds 0) :=
      tendsto_nhds_of_tendsto_nhdsWithin tendsto_comap
    exact hval.eventually (gt_mem_nhds hℓmin)
  have hlim_high : Tendsto (fun p : {h : ℝ // 0 < h ∧ ∀ e : BEdge, h ≤ G.edgeLen e} ↦
      (ℓmin / (ℓmin - p.1)) ^ 2 * G.schrodingerEigval ∅ 0 0 k)
      (comap Subtype.val (nhdsWithin 0 (Ioi 0)))
      (nhds (G.schrodingerEigval ∅ 0 0 k)) := by
    have hval : Tendsto (fun p : {h : ℝ // 0 < h ∧ ∀ e : BEdge, h ≤ G.edgeLen e} ↦ p.1)
        (comap Subtype.val (nhdsWithin 0 (Ioi 0))) (nhds 0) :=
      tendsto_nhds_of_tendsto_nhdsWithin tendsto_comap
    have hratio : Tendsto (fun p : {h : ℝ // 0 < h ∧ ∀ e : BEdge, h ≤ G.edgeLen e} ↦
        (ℓmin / (ℓmin - p.1)) ^ 2 * G.schrodingerEigval ∅ 0 0 k)
        (comap Subtype.val (nhdsWithin 0 (Ioi 0)))
        (nhds ((ℓmin / (ℓmin - 0)) ^ 2 * G.schrodingerEigval ∅ 0 0 k)) :=
      ((tendsto_const_nhds.div (tendsto_const_nhds.sub hval) (by linarith)).pow 2).mul_const _
    simpa [div_self hℓmin.ne'] using hratio
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_high
    (Eventually.of_forall fun p ↦ schrodingerEigval_le_floorApproxGraph G p.1 p.2.1 p.2.2 k)
    (hev.mono fun p hp ↦ hbound p hp)

/-- **Convergence of Algorithm 1 dyadic floor approximations** (`main.tex` lines 522 & 611): for
$h_J = 2^{-J}$ sufficiently small ($2^{-J} \le \min_e \ell_e$),
$\lambda_k(\widetilde{\Gamma}_{\mathrm{fl}, 2^{-J}}) \to \lambda_k(\Gamma)$ as $J \to \infty$. -/
theorem tendsto_floorApproxGraph_schrodingerEigval_dyadic {V BEdge : Type*}
    [Finite V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (k : ℕ) :
    ∃ J₀ : ℕ,
      (∀ J ≥ J₀, ∀ e : BEdge, (2 : ℝ)⁻¹ ^ J ≤ G.edgeLen e) ∧
      ∀ (J : ℕ) (hle : ∀ e : BEdge, (2 : ℝ)⁻¹ ^ J ≤ G.edgeLen e),
        Tendsto (fun n : ℕ ↦
          (floorApproxGraph G ((2 : ℝ)⁻¹ ^ (J + n)) (pow_pos (by norm_num) (J + n))
            (fun e ↦ (pow_le_pow_of_le_one (by norm_num) (by norm_num)
              (Nat.le_add_right J n)).trans (hle e))).schrodingerEigval ∅ 0 0 k)
          atTop (nhds (G.schrodingerEigval ∅ 0 0 k)) := by
  let ℓmin : ℝ := Finset.univ.inf' Finset.univ_nonempty G.edgeLen
  have hℓmin : 0 < ℓmin := (Finset.lt_inf'_iff _).mpr fun e _ ↦ G.edgeLen_pos e
  have hpow : Tendsto (fun J : ℕ ↦ (2 : ℝ)⁻¹ ^ J) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (hpow.eventually (ge_mem_nhds hℓmin))
  refine ⟨J₀, fun J hJ e ↦ (hJ₀ J hJ).trans (Finset.inf'_le _ (Finset.mem_univ e)),
    fun J hle ↦ ?_⟩
  let f : ℕ → {h : ℝ // 0 < h ∧ ∀ e : BEdge, h ≤ G.edgeLen e} := fun n ↦
    ⟨(2 : ℝ)⁻¹ ^ (J + n), pow_pos (by norm_num) (J + n),
      fun e ↦ (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.le_add_right J n)).trans (hle e)⟩
  have hf : Tendsto f atTop (comap Subtype.val (nhdsWithin 0 (Ioi 0))) := by
    rw [tendsto_comap_iff, tendsto_nhdsWithin_iff]
    exact ⟨hpow.comp (by simpa [Nat.add_comm] using tendsto_add_atTop_nat J),
      Eventually.of_forall fun n ↦ pow_pos (by norm_num) (J + n)⟩
  exact (tendsto_floorApproxGraph_schrodingerEigval G k).comp hf

/-! ### 3. Newton-Trace Initial Guess, Nested Iteration Shift, and Quality Criterion -/

/-- Newton-trace initial eigenvalue guess `\eqref{eq:lambda_start}` (`main.tex` lines 652-657
& 730): the arithmetic mean of the $k$-th floor and ceil approximation eigenvalues,
$$\lambda_k^{\mathrm{init}} := \frac{\lambda_k(\widetilde{\Gamma}_{\mathrm{fl}, h}) +
  \lambda_k(\widetilde{\Gamma}_{\mathrm{ce}, h})}{2}.$$ -/
@[expose] noncomputable def newtonInitGuess {V BEdge : Type*}
    [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (h : ℝ) (hh : 0 < h)
    (hle : ∀ e : BEdge, h ≤ G.edgeLen e) (k : ℕ) : ℝ :=
  ((floorApproxGraph G h hh hle).schrodingerEigval ∅ 0 0 k +
    (ceilApproxGraph G h hh).schrodingerEigval ∅ 0 0 k) / 2

/-- Definitional expansion of `newtonInitGuess`. -/
theorem newtonInitGuess_def {V BEdge : Type*}
    [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (h : ℝ) (hh : 0 < h)
    (hle : ∀ e : BEdge, h ≤ G.edgeLen e) (k : ℕ) :
    newtonInitGuess G h hh hle k =
      ((floorApproxGraph G h hh hle).schrodingerEigval ∅ 0 0 k +
        (ceilApproxGraph G h hh).schrodingerEigval ∅ 0 0 k) / 2 := rfl

/-- `newtonInitGuess` lies in the closed sandwich interval between
$\lambda_k(\widetilde{\Gamma}_{\mathrm{ce}, h})$ and
$\lambda_k(\widetilde{\Gamma}_{\mathrm{fl}, h})$. -/
theorem newtonInitGuess_mem_Icc {V BEdge : Type*}
    [Finite V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (h : ℝ) (hh : 0 < h)
    (hle : ∀ e : BEdge, h ≤ G.edgeLen e) (k : ℕ) :
    newtonInitGuess G h hh hle k ∈
      Icc ((ceilApproxGraph G h hh).schrodingerEigval ∅ 0 0 k)
        ((floorApproxGraph G h hh hle).schrodingerEigval ∅ 0 0 k) := by
  obtain ⟨hce, hfl⟩ := floor_ceil_schrodingerEigval_sandwich G h hh hle k
  rw [newtonInitGuess_def, mem_Icc]
  exact ⟨by linarith, by linarith⟩

/-- Half-width error bound for `newtonInitGuess`:
$$|\lambda_k^{\mathrm{init}} - \lambda_k(\Gamma)| \le
  \frac{\lambda_k(\widetilde{\Gamma}_{\mathrm{fl}, h}) -
    \lambda_k(\widetilde{\Gamma}_{\mathrm{ce}, h})}{2}.$$ -/
theorem abs_newtonInitGuess_sub_le {V BEdge : Type*}
    [Finite V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (h : ℝ) (hh : 0 < h)
    (hle : ∀ e : BEdge, h ≤ G.edgeLen e) (k : ℕ) :
    |newtonInitGuess G h hh hle k - G.schrodingerEigval ∅ 0 0 k| ≤
      ((floorApproxGraph G h hh hle).schrodingerEigval ∅ 0 0 k -
        (ceilApproxGraph G h hh).schrodingerEigval ∅ 0 0 k) / 2 := by
  obtain ⟨hce, hfl⟩ := floor_ceil_schrodingerEigval_sandwich G h hh hle k
  rw [newtonInitGuess_def, abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- Dyadic convergence of `newtonInitGuess` (`main.tex` lines 657 & 699): for $h_J = 2^{-J}$,
$\lambda_k^{\mathrm{init}}(2^{-J}) \to \lambda_k(\Gamma)$ as $J \to \infty$. -/
theorem tendsto_newtonInitGuess_dyadic {V BEdge : Type*}
    [Finite V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (k : ℕ) :
    ∃ J₀ : ℕ,
      (∀ J ≥ J₀, ∀ e : BEdge, (2 : ℝ)⁻¹ ^ J ≤ G.edgeLen e) ∧
      ∀ (J : ℕ) (hle : ∀ e : BEdge, (2 : ℝ)⁻¹ ^ J ≤ G.edgeLen e),
        Tendsto (fun n : ℕ ↦
          newtonInitGuess G ((2 : ℝ)⁻¹ ^ (J + n)) (pow_pos (by norm_num) (J + n))
            (fun e ↦ (pow_le_pow_of_le_one (by norm_num) (by norm_num)
              (Nat.le_add_right J n)).trans (hle e)) k)
          atTop (nhds (G.schrodingerEigval ∅ 0 0 k)) := by
  obtain ⟨J₀, hJ₀, hfl⟩ := tendsto_floorApproxGraph_schrodingerEigval_dyadic G k
  refine ⟨J₀, hJ₀, fun J hle ↦ ?_⟩
  have hce : Tendsto (fun n : ℕ ↦
      (ceilApproxGraph G ((2 : ℝ)⁻¹ ^ (J + n))
        (pow_pos (by norm_num) (J + n))).schrodingerEigval ∅ 0 0 k)
      atTop (nhds (G.schrodingerEigval ∅ 0 0 k)) :=
    (tendsto_ceilApproxGraph_schrodingerEigval_dyadic G k).comp
      (by simpa [Nat.add_comm] using tendsto_add_atTop_nat J)
  have hmean := ((hfl J hle).add hce).div_const 2
  rw [show (G.schrodingerEigval ∅ 0 0 k + G.schrodingerEigval ∅ 0 0 k) / 2 =
    G.schrodingerEigval ∅ 0 0 k by ring] at hmean
  exact hmean

/-- Nested-iteration spectral shift for refining from mesh $h$ to $h / 2$
(`main.tex` line 722):
$$\sigma(\lambda_h, h) := 1 - \cos\left(\sqrt{\lambda_h}\,\frac{h}{2}\right).$$ -/
@[expose] noncomputable def nestedIterationShift (lam_h h : ℝ) : ℝ :=
  1 - Real.cos (Real.sqrt lam_h * (h / 2))

/-- Definitional expansion of `nestedIterationShift`. -/
theorem nestedIterationShift_def (lam_h h : ℝ) :
    nestedIterationShift lam_h h = 1 - Real.cos (Real.sqrt lam_h * (h / 2)) := rfl

/-- Half-angle relation expressing `nestedIterationShift lam_h h` directly in terms of the
normalized Laplacian eigenvalue $\mu_h = 1 - \cos(\sqrt{\lambda_h}\,h)$ at level $h$ when
$\lambda_h \ge 0$, $h > 0$, and $\sqrt{\lambda_h}\,h \in [0, \pi]$. -/
theorem nestedIterationShift_eq_one_sub_sqrt {lam_h h : ℝ} (hlam : 0 ≤ lam_h) (hh : 0 < h)
    (hangle : Real.sqrt lam_h * h ≤ Real.pi) :
    nestedIterationShift lam_h h =
      1 - Real.sqrt ((1 + Real.cos (Real.sqrt lam_h * h)) / 2) := by
  rw [nestedIterationShift_def]
  have hsqrt_nonneg : 0 ≤ Real.sqrt lam_h := by
    rw [← Real.sqrt_zero]; exact Real.sqrt_le_sqrt hlam
  have hhalf_nonneg : 0 ≤ Real.sqrt lam_h * (h / 2) := mul_nonneg hsqrt_nonneg (half_pos hh).le
  have hhalf_le : Real.sqrt lam_h * (h / 2) ≤ Real.pi / 2 := by linarith
  have hcos_nonneg : 0 ≤ Real.cos (Real.sqrt lam_h * (h / 2)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhalf_le⟩
  have hdouble : Real.sqrt lam_h * h = 2 * (Real.sqrt lam_h * (h / 2)) := by ring
  rw [hdouble, Real.cos_two_mul,
    show (1 + (2 * Real.cos (Real.sqrt lam_h * (h / 2)) ^ 2 - 1)) / 2 =
      Real.cos (Real.sqrt lam_h * (h / 2)) ^ 2 by ring,
    Real.sqrt_sq hcos_nonneg]

/-- Floor/ceil approximation quality criterion (`main.tex` line 744):
$\lambda_q(\widetilde{\Gamma}_{\mathrm{fl}, h}) >
\lambda_q(\widetilde{\Gamma}_{\mathrm{ce}, h})$. -/
def passesFloorCeilQualityCriterion {V BEdge : Type*}
    [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (h : ℝ) (hh : 0 < h)
    (hle : ∀ e : BEdge, h ≤ G.edgeLen e) (q : ℕ) : Prop :=
  (ceilApproxGraph G h hh).schrodingerEigval ∅ 0 0 q <
    (floorApproxGraph G h hh hle).schrodingerEigval ∅ 0 0 q

/-- Definitional expansion of `passesFloorCeilQualityCriterion`. -/
theorem passesFloorCeilQualityCriterion_def {V BEdge : Type*}
    [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (h : ℝ) (hh : 0 < h)
    (hle : ∀ e : BEdge, h ≤ G.edgeLen e) (q : ℕ) :
    passesFloorCeilQualityCriterion G h hh hle q ↔
      (ceilApproxGraph G h hh).schrodingerEigval ∅ 0 0 q <
        (floorApproxGraph G h hh hle).schrodingerEigval ∅ 0 0 q := Iff.rfl

/-- Whenever `passesFloorCeilQualityCriterion` holds at mode `q`, `newtonInitGuess` lies strictly
inside the open floor/ceil bracket between
$\lambda_q(\widetilde{\Gamma}_{\mathrm{ce}, h})$ and
$\lambda_q(\widetilde{\Gamma}_{\mathrm{fl}, h})$. -/
theorem newtonInitGuess_mem_Ioo_of_quality {V BEdge : Type*}
    [Finite V] [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (h : ℝ) (hh : 0 < h)
    (hle : ∀ e : BEdge, h ≤ G.edgeLen e) (q : ℕ)
    (hqual : passesFloorCeilQualityCriterion G h hh hle q) :
    newtonInitGuess G h hh hle q ∈
      Ioo ((ceilApproxGraph G h hh).schrodingerEigval ∅ 0 0 q)
        ((floorApproxGraph G h hh hle).schrodingerEigval ∅ 0 0 q) := by
  rw [passesFloorCeilQualityCriterion_def] at hqual
  rw [newtonInitGuess_def, mem_Ioo]
  exact ⟨by linarith, by linarith⟩

/-! ### 4. Joint Intended-Domain Witness -/

/-- **Joint intended-domain witness**: on the non-equilateral 3-vertex path graph `fig1bPathGraph`
with irrational edge-length ratio $\ell_1 / \ell_0 = 2.8 / \sqrt{2}$, no exact equilateral
subdivision exists, yet at step $h = 0.5$ both `floorApproxGraph` and `ceilApproxGraph` are
equilateral with edge length $0.5$, enclose every Courant–Fischer eigenvalue
$\lambda_k(\widetilde{\Gamma}_{\mathrm{ce}, 0.5}) \le \lambda_k(\Gamma) \le
\lambda_k(\widetilde{\Gamma}_{\mathrm{fl}, 0.5})$, and localize `newtonInitGuess` inside the
bracket. -/
theorem fig1b_joint_spectral_approximation_witness :
    let h : ℝ := 0.5
    have hh : 0 < h := by norm_num
    have hle : ∀ e : Fin 2, h ≤ fig1bPathGraph.edgeLen e := fun e ↦ by
      fin_cases e
      · change (0.5 : ℝ) ≤ Real.sqrt 2
        calc (0.5 : ℝ) = Real.sqrt ((0.5 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
      · change (0.5 : ℝ) ≤ 2.8; norm_num
    (∀ (N : Fin 2 → ℕ+) (h' : ℝ), ¬ IsEquilateral (subdivideEdges fig1bPathGraph N) h') ∧
      IsEquilateral (floorApproxGraph fig1bPathGraph h hh hle) h ∧
      IsEquilateral (ceilApproxGraph fig1bPathGraph h hh) h ∧
      (∀ k : ℕ,
        (ceilApproxGraph fig1bPathGraph h hh).schrodingerEigval ∅ 0 0 k ≤
          fig1bPathGraph.schrodingerEigval ∅ 0 0 k ∧
        fig1bPathGraph.schrodingerEigval ∅ 0 0 k ≤
          (floorApproxGraph fig1bPathGraph h hh hle).schrodingerEigval ∅ 0 0 k) ∧
      (∀ k : ℕ,
        newtonInitGuess fig1bPathGraph h hh hle k ∈
          Icc ((ceilApproxGraph fig1bPathGraph h hh).schrodingerEigval ∅ 0 0 k)
            ((floorApproxGraph fig1bPathGraph h hh hle).schrodingerEigval ∅ 0 0 k)) := by
  intro h hh hle
  have hirr : Irrational (fig1bPathGraph.edgeLen 1 / fig1bPathGraph.edgeLen 0) := by
    change Irrational ((2.8 : ℝ) / Real.sqrt 2)
    have heq : (2.8 : ℝ) / Real.sqrt 2 = ((7 : ℚ) / 5 : ℚ) * Real.sqrt 2 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      push_cast; field_simp [hne]; linarith [hsq]
    rw [heq]
    exact (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 2)).ratCast_mul (by norm_num)
  exact ⟨fun N h' ↦ not_exists_equilateral_subdivision_of_irrational_ratio fig1bPathGraph hirr N h',
    isEquilateral_floorApproxGraph fig1bPathGraph h hh hle,
    isEquilateral_ceilApproxGraph fig1bPathGraph h hh,
    fun k ↦ floor_ceil_schrodingerEigval_sandwich fig1bPathGraph h hh hle k,
    fun k ↦ newtonInitGuess_mem_Icc fig1bPathGraph h hh hle k⟩

end EigenvalueBounds

end Papers.arxiv_2312_09116
