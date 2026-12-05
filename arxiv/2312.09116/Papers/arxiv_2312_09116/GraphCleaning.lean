module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chong-Son Dröge and Anna Weller,
   "Numerical Computation of Non-Equilateral Quantum Graph Spectra",
   arXiv:2312.09116 (v1), https://arxiv.org/abs/2312.09116v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.MetricGraph.Gluing
public import PaperLib.Analysis.MetricGraph.SchrodingerDomain
public import PaperLib.Analysis.MetricGraph.SchrodingerStability
public import Papers.arxiv_2312_09116.QuantumGraphNEP

import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Quadratic-Form Spectral Transfer and Combinatorial Metric-Graph Isomorphism Invariance

This module establishes the quadratic-form and combinatorial-isomorphism invariance infrastructure
underlying Section 4 (`\label{sec:equil_approximations}`, Theorem 4 `\label{th:evals_cleaned}`) of
Chong-Son Dröge and Anna Weller, "Numerical Computation of Non-Equilateral Quantum Graph Spectra"
(`arXiv:2312.09116v1`):

1. **Quadratic-form spectral transfer (`isNKEigenvalue_iff_of_formEquiv`,
   `schrodingerEigval_eq_of_formEquiv`)**: any linear equivalence between `FormDomain ∅` spaces
   preserving the `GraphL2` inner product and the Dirichlet bilinear form `schrodingerForm ∅ 0 0`
   preserves both `IsNKEigenvalue` and every Courant–Fischer variational eigenvalue
   `schrodingerEigval ∅ 0 0 k`.
2. **Combinatorial metric-graph isomorphism invariance (`combIsoFormDomainEquiv`,
   `combIso_isNKEigenvalue_iff`, `combIso_schrodingerEigval_eq`)**: constructs the induced linear
   equivalence on `FormDomain ∅` along any `φ : G₁.CombIso G₂` (reflecting edge coordinates
   `x ↦ ℓ_e - x` when `φ` reverses edge orientation), proving invariance of both
   `IsNKEigenvalue` and `schrodingerEigval ∅ 0 0 k`.

## Main declarations

- `isNKEigenvalue_iff_of_formEquiv`, `schrodingerEigval_eq_of_formEquiv`
- `combIsoFormDomainEquiv`, `combIso_isNKEigenvalue_iff`, `combIso_schrodingerEigval_eq`

## Source correspondence

`main.tex` (`arXiv:2312.09116v1`, Section 4, lines 373–390):
- Theorem 4 (`\label{th:evals_cleaned}`, lines 380–389): `isNKEigenvalue_iff_of_formEquiv`,
  `schrodingerEigval_eq_of_formEquiv`, `combIsoFormDomainEquiv`, `combIso_isNKEigenvalue_iff`,
  `combIso_schrodingerEigval_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_09116

open Filter MeasureTheory MetricGraph Set SimpleGraph TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Topology

private lemma edgeH1_ext {V BEdge : Type*} {G : MetricGraph V BEdge Empty} {e : BEdge}
    {u v : G.EdgeH1 e}
    (h : TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo 0 (G.edgeLen e))] TauCeti.W1p.value v) :
    u = v :=
  TauCeti.W1p.ext_value (Lp.ext h)

private lemma edgeH1RepMap_congr {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    (u : G.GraphH1) {e₁ e₂ : BEdge} (he : e₁ = e₂) (x₁ x₂ : ℝ)
    (hx₁ : x₁ ∈ Icc 0 (G.edgeLen e₁)) (hx₂ : x₂ ∈ Icc 0 (G.edgeLen e₂)) (hx : x₁ = x₂) :
    G.edgeH1RepMap e₁ (u e₁) ⟨x₁, hx₁⟩ = G.edgeH1RepMap e₂ (u e₂) ⟨x₂, hx₂⟩ := by
  subst he; subst hx; rfl

/-! ### 1. Form-Equivalence Spectral Transfer -/

section NKEigenvalue

/-- Any linear equivalence `G₁.FormDomain ∅ ≃ₗ[ℝ] G₂.FormDomain ∅` preserving both the `GraphL2`
inner product and the Dirichlet form `schrodingerForm ∅ 0 0` preserves `IsNKEigenvalue`. -/
theorem isNKEigenvalue_iff_of_formEquiv {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    [Finite V₁] [Finite V₂] [Fintype BEdge₁] [Fintype BEdge₂]
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
    (e : G₁.FormDomain ∅ ≃ₗ[ℝ] G₂.FormDomain ∅)
    (hinner : ∀ u w : G₁.FormDomain ∅,
      ⟪FormDomain.toL2 (e u), FormDomain.toL2 (e w)⟫_ℝ = ⟪FormDomain.toL2 u, FormDomain.toL2 w⟫_ℝ)
    (hform : ∀ u w : G₁.FormDomain ∅,
      G₂.schrodingerForm ∅ 0 0 (e u) (e w) = G₁.schrodingerForm ∅ 0 0 u w)
    (lam : ℝ) : IsNKEigenvalue G₁ lam ↔ IsNKEigenvalue G₂ lam := by
  rw [isNKEigenvalue_iff_exists_formDomain, isNKEigenvalue_iff_exists_formDomain]
  constructor
  · rintro ⟨u, hu0, hu⟩
    refine ⟨e u, (map_ne_zero_iff e e.injective).mpr hu0, fun w ↦ ?_⟩
    have hw : e (e.symm w) = w := e.apply_symm_apply w
    rw [← hw, hform, hinner, hu]
  · rintro ⟨v, hv0, hv⟩
    refine ⟨e.symm v, (map_ne_zero_iff e.symm e.symm.injective).mpr hv0, fun w ↦ ?_⟩
    have hv' : e (e.symm v) = v := e.apply_symm_apply v
    rw [← hform, ← hinner, hv']; exact hv (e w)

private lemma rayleighSet_le {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    [Finite V₁] [Finite V₂] [Fintype BEdge₁] [Fintype BEdge₂]
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
    (e : G₁.FormDomain ∅ ≃ₗ[ℝ] G₂.FormDomain ∅)
    (hray : ∀ u : G₁.FormDomain ∅,
      G₂.schrodingerForm ∅ 0 0 (e u) (e u) / ‖FormDomain.toL2 (e u)‖ ^ 2 =
        G₁.schrodingerForm ∅ 0 0 u u / ‖FormDomain.toL2 u‖ ^ 2)
    (k : ℕ) :
    {r : ℝ | ∃ E : Submodule ℝ (G₁.FormDomain ∅), Module.finrank ℝ E = k + 1 ∧
      r = sSup {s : ℝ | ∃ u ∈ E, u ≠ 0 ∧
        s = G₁.schrodingerForm ∅ 0 0 u u / ‖FormDomain.toL2 u‖ ^ 2}} ⊆
    {r : ℝ | ∃ F : Submodule ℝ (G₂.FormDomain ∅), Module.finrank ℝ F = k + 1 ∧
      r = sSup {s : ℝ | ∃ v ∈ F, v ≠ 0 ∧
        s = G₂.schrodingerForm ∅ 0 0 v v / ‖FormDomain.toL2 v‖ ^ 2}} := by
  rintro r ⟨E, hfinE, rfl⟩
  refine ⟨E.map e.toLinearMap,
    by rwa [← (E.equivMapOfInjective e.toLinearMap e.injective).finrank_eq], ?_⟩
  congr 1; ext s; constructor
  · rintro ⟨u, huE, hu0, hs⟩
    exact ⟨e u, Submodule.mem_map_of_mem huE,
      (map_ne_zero_iff e e.injective).mpr hu0, hs.trans (hray u).symm⟩
  · rintro ⟨v, hvE, hv0, hs⟩
    obtain ⟨u, huE, rfl⟩ := Submodule.mem_map.mp hvE
    exact ⟨u, huE, fun h0 ↦ hv0 (by rw [h0, map_zero]), hs.trans (hray u)⟩

/-- Any linear equivalence `G₁.FormDomain ∅ ≃ₗ[ℝ] G₂.FormDomain ∅` preserving both the `GraphL2`
inner product and the Dirichlet form `schrodingerForm ∅ 0 0` preserves every Courant–Fischer
variational eigenvalue `schrodingerEigval ∅ 0 0 k`. -/
theorem schrodingerEigval_eq_of_formEquiv {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    [Finite V₁] [Finite V₂] [Fintype BEdge₁] [Fintype BEdge₂]
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
    (e : G₁.FormDomain ∅ ≃ₗ[ℝ] G₂.FormDomain ∅)
    (hinner : ∀ u w : G₁.FormDomain ∅,
      ⟪FormDomain.toL2 (e u), FormDomain.toL2 (e w)⟫_ℝ = ⟪FormDomain.toL2 u, FormDomain.toL2 w⟫_ℝ)
    (hform : ∀ u w : G₁.FormDomain ∅,
      G₂.schrodingerForm ∅ 0 0 (e u) (e w) = G₁.schrodingerForm ∅ 0 0 u w)
    (k : ℕ) : G₁.schrodingerEigval ∅ 0 0 k = G₂.schrodingerEigval ∅ 0 0 k := by
  have hray (u : G₁.FormDomain ∅) :
      G₂.schrodingerForm ∅ 0 0 (e u) (e u) / ‖FormDomain.toL2 (e u)‖ ^ 2 =
        G₁.schrodingerForm ∅ 0 0 u u / ‖FormDomain.toL2 u‖ ^ 2 := by
    rw [hform u u, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner]
  have hray_symm (v : G₂.FormDomain ∅) :
      G₁.schrodingerForm ∅ 0 0 (e.symm v) (e.symm v) / ‖FormDomain.toL2 (e.symm v)‖ ^ 2 =
        G₂.schrodingerForm ∅ 0 0 v v / ‖FormDomain.toL2 v‖ ^ 2 := by
    have hv : e (e.symm v) = v := e.apply_symm_apply v
    rw [← hray (e.symm v), hv]
  rw [schrodingerEigval_def, schrodingerEigval_def]
  exact congrArg sInf (Set.Subset.antisymm (rayleighSet_le e hray k)
    (rayleighSet_le e.symm hray_symm k))

end NKEigenvalue

/-! ### 2. Combinatorial Isomorphism Invariance -/

section CombIsoInvariance

private noncomputable def edgeCoordMap (ℓ : ℝ) (rev : Bool) : ℝ ≃ᵃⁱ[ℝ] ℝ :=
  if rev then AffineIsometryEquiv.pointReflection ℝ (ℓ / 2) else AffineIsometryEquiv.refl ℝ ℝ

private lemma edgeCoordMap_apply_false (ℓ x : ℝ) : edgeCoordMap ℓ false x = x := rfl

private lemma edgeCoordMap_apply_true (ℓ x : ℝ) : edgeCoordMap ℓ true x = ℓ - x := by
  simp [edgeCoordMap, AffineIsometryEquiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]; ring

private lemma edgeCoordMap_preimage {ℓ₁ ℓ₂ : ℝ} (hlen : ℓ₂ = ℓ₁) (rev : Bool) :
    (Ioo 0 ℓ₂ : Set ℝ) = edgeCoordMap ℓ₁ rev ⁻¹' Ioo 0 ℓ₁ := by
  cases rev
  · ext x; simp [edgeCoordMap_apply_false, hlen]
  · ext x; simp only [mem_Ioo, mem_preimage, edgeCoordMap_apply_true, hlen]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private noncomputable def transportEdgeH1 {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
    (e₁ : BEdge₁) (e₂ : BEdge₂) (hlen : G₂.edgeLen e₂ = G₁.edgeLen e₁) (rev : Bool) :
    G₁.EdgeH1 e₁ →L[ℝ] G₂.EdgeH1 e₂ :=
  TauCeti.W1p.compAffineIsometryEquivL
    (edgeCoordMap (G₁.edgeLen e₁) rev) (edgeCoordMap_preimage hlen rev)

private lemma transportEdgeH1_rep {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
    (e₁ : BEdge₁) (e₂ : BEdge₂) (hlen : G₂.edgeLen e₂ = G₁.edgeLen e₁) (rev : Bool)
    (u : G₁.EdgeH1 e₁) (x : ℝ) (hx : x ∈ Icc 0 (G₂.edgeLen e₂)) :
    G₂.edgeH1RepMap e₂ (transportEdgeH1 e₁ e₂ hlen rev u) ⟨x, hx⟩ =
      G₁.edgeH1RepMap e₁ u ⟨edgeCoordMap (G₁.edgeLen e₁) rev x, by
        cases rev
        · simpa [edgeCoordMap_apply_false, hlen] using hx
        · simp only [edgeCoordMap_apply_true, mem_Icc] at hx ⊢; constructor <;> linarith⟩ := by
  have hmaps : ∀ t ∈ Icc 0 (G₂.edgeLen e₂),
      edgeCoordMap (G₁.edgeLen e₁) rev t ∈ Icc 0 (G₁.edgeLen e₁) := by
    intro t ht; cases rev
    · simpa [edgeCoordMap_apply_false, hlen] using ht
    · simp only [edgeCoordMap_apply_true, mem_Icc] at ht ⊢; constructor <;> linarith
  let w : C(Icc 0 (G₂.edgeLen e₂), ℝ) :=
    ⟨fun t ↦ G₁.edgeH1RepMap e₁ u ⟨edgeCoordMap (G₁.edgeLen e₁) rev t.1, hmaps t.1 t.2⟩,
      (G₁.edgeH1RepMap e₁ u).continuous.comp
        (((edgeCoordMap (G₁.edgeLen e₁) rev).continuous.comp continuous_subtype_val).subtype_mk
          fun t ↦ hmaps t.1 t.2)⟩
  have hw : G₂.edgeH1RepMap e₂ (transportEdgeH1 e₁ e₂ hlen rev u) = w := by
    rw [edgeH1RepMap_def, TauCeti.W1p.intervalRepresentativeL_eq_iff]
    have hmp : MeasurePreserving (edgeCoordMap (G₁.edgeLen e₁) rev)
        (volume.restrict (Ioo 0 (G₂.edgeLen e₂))) (volume.restrict (Ioo 0 (G₁.edgeLen e₁))) :=
      (edgeCoordMap_preimage hlen rev) ▸
        ((edgeCoordMap (G₁.edgeLen e₁) rev).measurePreserving :
          MeasurePreserving _ volume volume).restrict_preimage measurableSet_Ioo
    have hval : TauCeti.W1p.value (transportEdgeH1 e₁ e₂ hlen rev u) =ᵐ[
        volume.restrict (Ioo 0 (G₂.edgeLen e₂))]
        fun t ↦ TauCeti.W1p.value u (edgeCoordMap (G₁.edgeLen e₁) rev t) :=
      TauCeti.W1p.value_compAffineIsometryEquivL_ae
        (U := ⟨Ioo 0 (G₂.edgeLen e₂), isOpen_Ioo⟩) (V := ⟨Ioo 0 (G₁.edgeLen e₁), isOpen_Ioo⟩)
        (edgeCoordMap (G₁.edgeLen e₁) rev) (edgeCoordMap_preimage hlen rev) u
    filter_upwards [hval,
      hmp.quasiMeasurePreserving.ae
        (TauCeti.W1p.value_ae_eq_intervalRepresentativeL (G₁.edgeLen_pos e₁) u),
      ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 htmem
    have htIcc : t ∈ Icc 0 (G₂.edgeLen e₂) := Ioo_subset_Icc_self htmem
    rw [ht1, ht2, projIcc_of_mem (G₂.edgeLen_nonneg e₂) htIcc,
      projIcc_of_mem (G₁.edgeLen_nonneg e₁) (hmaps t htIcc)]; rfl
  exact congrArg (fun f : C(Icc 0 (G₂.edgeLen e₂), ℝ) ↦ f ⟨x, hx⟩) hw

private noncomputable def combIsoRev {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
    (φ : G₁.CombIso G₂) (e₁ : BEdge₁) : Bool := by
  classical
  exact decide ¬ (G₂.src (φ.bEdgeEquiv e₁) = φ.vEquiv (G₁.src e₁) ∧
    G₂.tgt (φ.bEdgeEquiv e₁) = φ.vEquiv (G₁.tgt e₁))

private noncomputable def combIsoGraphH1Fun {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
    (φ : G₁.CombIso G₂) (u : G₁.GraphH1) : G₂.GraphH1 :=
  WithLp.toLp 2 fun e₂ ↦
    transportEdgeH1 (φ.bEdgeEquiv.symm e₂) e₂
      ((congrArg G₂.edgeLen (φ.bEdgeEquiv.apply_symm_apply e₂)).symm.trans
        (φ.edgeLen_eq (φ.bEdgeEquiv.symm e₂)))
      (combIsoRev φ (φ.bEdgeEquiv.symm e₂)) (u (φ.bEdgeEquiv.symm e₂))

private lemma combIso_halfEdgeTraceL_eq {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
    (φ : G₁.CombIso G₂) (u : G₁.GraphH1) (v₁ : V₁) (h₁ : G₁.IncidHalfEdge v₁) :
    G₂.halfEdgeTraceL (φ.incidHalfEdgeEquiv v₁ h₁) (combIsoGraphH1Fun φ u) =
      G₁.halfEdgeTraceL h₁ u := by
  classical
  cases h₁ with
  | outEdge e₁ _ =>
    have hsym : φ.bEdgeEquiv.symm (φ.bEdgeEquiv e₁) = e₁ := φ.bEdgeEquiv.symm_apply_apply e₁
    rw [CombIso.incidHalfEdgeEquiv_outEdge]; split_ifs with hc
    · rw [halfEdgeTraceL_outEdge, halfEdgeTraceL_outEdge]
      simp only [combIsoGraphH1Fun, WithLp.ofLp_toLp]; rw [transportEdgeH1_rep]
      have hrev : combIsoRev φ e₁ = false := by simp [combIsoRev, hc]
      refine edgeH1RepMap_congr u hsym _ _ _ _ ?_
      simp [hsym, hrev, edgeCoordMap_apply_false]
    · rw [halfEdgeTraceL_inEdge, halfEdgeTraceL_outEdge]
      simp only [combIsoGraphH1Fun, WithLp.ofLp_toLp]; rw [transportEdgeH1_rep]
      have hrev : combIsoRev φ e₁ = true := by simp [combIsoRev, hc]
      refine edgeH1RepMap_congr u hsym _ _ _ _ ?_
      simp [hsym, hrev, edgeCoordMap_apply_true, φ.edgeLen_eq e₁]
  | inEdge e₁ _ =>
    have hsym : φ.bEdgeEquiv.symm (φ.bEdgeEquiv e₁) = e₁ := φ.bEdgeEquiv.symm_apply_apply e₁
    rw [CombIso.incidHalfEdgeEquiv_inEdge]; split_ifs with hc
    · rw [halfEdgeTraceL_inEdge, halfEdgeTraceL_inEdge]
      simp only [combIsoGraphH1Fun, WithLp.ofLp_toLp]; rw [transportEdgeH1_rep]
      have hrev : combIsoRev φ e₁ = false := by simp [combIsoRev, hc]
      refine edgeH1RepMap_congr u hsym _ _ _ _ ?_
      simp [hsym, hrev, edgeCoordMap_apply_false, φ.edgeLen_eq e₁]
    · rw [halfEdgeTraceL_outEdge, halfEdgeTraceL_inEdge]
      simp only [combIsoGraphH1Fun, WithLp.ofLp_toLp]; rw [transportEdgeH1_rep]
      have hrev : combIsoRev φ e₁ = true := by simp [combIsoRev, hc]
      refine edgeH1RepMap_congr u hsym _ _ _ _ ?_
      simp [hsym, hrev, edgeCoordMap_apply_true]
  | ray r _ => exact r.elim

private lemma combIsoGraphH1Fun_symm_left_inv {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
    (φ : G₁.CombIso G₂) (u : G₁.GraphH1) :
    combIsoGraphH1Fun φ.symm (combIsoGraphH1Fun φ u) = u := by
  classical
  ext e₁
  simp only [combIsoGraphH1Fun, WithLp.ofLp_toLp]
  let e₂ := φ.symm.bEdgeEquiv.symm e₁
  let e₁' := φ.bEdgeEquiv.symm e₂
  have hlen₂ : G₁.edgeLen e₁ = G₂.edgeLen e₂ :=
    (congrArg G₁.edgeLen (φ.symm.bEdgeEquiv.apply_symm_apply e₁)).symm.trans
      (φ.symm.edgeLen_eq e₂)
  have hlen₁ : G₂.edgeLen e₂ = G₁.edgeLen e₁' :=
    (congrArg G₂.edgeLen (φ.bEdgeEquiv.apply_symm_apply e₂)).symm.trans
      (φ.edgeLen_eq e₁')
  have h1 := TauCeti.W1p.value_compAffineIsometryEquivL_ae
    (U := ⟨Ioo 0 (G₁.edgeLen e₁), isOpen_Ioo⟩)
    (edgeCoordMap (G₂.edgeLen e₂) (combIsoRev φ.symm e₂))
    (edgeCoordMap_preimage hlen₂ (combIsoRev φ.symm e₂))
    (transportEdgeH1 e₁' e₂ hlen₁ (combIsoRev φ e₁') (u e₁'))
  have hmp : MeasurePreserving
      (edgeCoordMap (G₂.edgeLen e₂) (combIsoRev φ.symm e₂))
      (volume.restrict (Ioo 0 (G₁.edgeLen e₁)))
      (volume.restrict (Ioo 0 (G₂.edgeLen e₂))) :=
    (edgeCoordMap_preimage hlen₂ (combIsoRev φ.symm e₂)) ▸
      ((edgeCoordMap _ _).measurePreserving :
        MeasurePreserving _ volume volume).restrict_preimage measurableSet_Ioo
  have h2 := hmp.quasiMeasurePreserving.ae
    (TauCeti.W1p.value_compAffineIsometryEquivL_ae
      (U := ⟨Ioo 0 (G₂.edgeLen e₂), isOpen_Ioo⟩)
      (edgeCoordMap (G₁.edgeLen e₁') (combIsoRev φ e₁'))
      (edgeCoordMap_preimage hlen₁ (combIsoRev φ e₁'))
      (u e₁'))
  filter_upwards [h1, h2] with x hx1 hx2
  refine hx1.trans (hx2.trans ?_)
  have he_eq : e₂ = φ.bEdgeEquiv e₁ := rfl
  have hback : e₁' = e₁ := φ.bEdgeEquiv.symm_apply_apply e₁
  have hcongr_val : ∀ (e' : BEdge₁), e' = e₁ →
      TauCeti.W1p.value (u.1 e')
        ((edgeCoordMap (G₁.edgeLen e') (combIsoRev φ e'))
          ((edgeCoordMap (G₂.edgeLen e₂) (combIsoRev φ.symm e₂)) x)) =
      TauCeti.W1p.value (u.1 e₁)
        ((edgeCoordMap (G₁.edgeLen e₁) (combIsoRev φ e₁))
          ((edgeCoordMap (G₂.edgeLen e₂) (combIsoRev φ.symm e₂)) x)) := by
    rintro _ rfl; rfl
  rw [hcongr_val e₁' hback]
  congr 1
  by_cases hc : G₂.src (φ.bEdgeEquiv e₁) = φ.vEquiv (G₁.src e₁) ∧
      G₂.tgt (φ.bEdgeEquiv e₁) = φ.vEquiv (G₁.tgt e₁)
  · have hc' : G₁.src (φ.symm.bEdgeEquiv (φ.bEdgeEquiv e₁)) =
        φ.symm.vEquiv (G₂.src (φ.bEdgeEquiv e₁)) ∧
        G₁.tgt (φ.symm.bEdgeEquiv (φ.bEdgeEquiv e₁)) =
        φ.symm.vEquiv (G₂.tgt (φ.bEdgeEquiv e₁)) := by
      simpa [Equiv.eq_symm_apply] using ⟨hc.1.symm, hc.2.symm⟩
    have hr1 : combIsoRev φ e₁ = false := by simp [combIsoRev, hc]
    have hr2 : combIsoRev φ.symm e₂ = false := by
      rw [he_eq, combIsoRev, decide_eq_false]; exact not_not_intro hc'
    rw [hr1, hr2, edgeCoordMap_apply_false, edgeCoordMap_apply_false]
  · have hc' : ¬ (G₁.src (φ.symm.bEdgeEquiv (φ.bEdgeEquiv e₁)) =
        φ.symm.vEquiv (G₂.src (φ.bEdgeEquiv e₁)) ∧
        G₁.tgt (φ.symm.bEdgeEquiv (φ.bEdgeEquiv e₁)) =
        φ.symm.vEquiv (G₂.tgt (φ.bEdgeEquiv e₁))) := by
      rw [CombIso.symm_bEdgeEquiv, φ.bEdgeEquiv.symm_apply_apply]
      exact fun h ↦ hc ⟨φ.vEquiv.symm_apply_eq.mp h.1.symm, φ.vEquiv.symm_apply_eq.mp h.2.symm⟩
    have hr1 : combIsoRev φ e₁ = true := by simp [combIsoRev, hc]
    have hr2 : combIsoRev φ.symm e₂ = true := by
      rw [he_eq, combIsoRev, decide_eq_true]; exact hc'
    rw [hr1, hr2, edgeCoordMap_apply_true, edgeCoordMap_apply_true, he_eq, φ.edgeLen_eq e₁]; ring

/-- Linear equivalence `G₁.FormDomain ∅ ≃ₗ[ℝ] G₂.FormDomain ∅` induced by a combinatorial
metric-graph isomorphism `φ : G₁.CombIso G₂`. -/
noncomputable def combIsoFormDomainEquiv {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
    (φ : G₁.CombIso G₂) : G₁.FormDomain ∅ ≃ₗ[ℝ] G₂.FormDomain ∅ where
  toFun u := ⟨combIsoGraphH1Fun φ u.1, by
    rw [mem_formDomainSubmodule_iff]
    refine ⟨fun v₂ h₁ h₂ ↦ ?_, fun _ hv ↦ hv.elim⟩
    obtain ⟨v₁, rfl⟩ := φ.vEquiv.surjective v₂
    let h₁' := (φ.incidHalfEdgeEquiv v₁).symm h₁
    let h₂' := (φ.incidHalfEdgeEquiv v₁).symm h₂
    have htr1 := combIso_halfEdgeTraceL_eq φ u.1 v₁ h₁'
    have htr2 := combIso_halfEdgeTraceL_eq φ u.1 v₁ h₂'
    rw [(φ.incidHalfEdgeEquiv v₁).apply_symm_apply] at htr1 htr2
    rw [htr1, htr2]; exact (mem_formDomainSubmodule_iff.mp u.2).1 v₁ h₁' h₂'⟩
  invFun v := ⟨combIsoGraphH1Fun φ.symm v.1, by
    rw [mem_formDomainSubmodule_iff]
    refine ⟨fun v₁ h₁ h₂ ↦ ?_, fun _ hv ↦ hv.elim⟩
    obtain ⟨v₂, rfl⟩ := φ.symm.vEquiv.surjective v₁
    let h₁' := (φ.symm.incidHalfEdgeEquiv v₂).symm h₁
    let h₂' := (φ.symm.incidHalfEdgeEquiv v₂).symm h₂
    have htr1 := combIso_halfEdgeTraceL_eq φ.symm v.1 v₂ h₁'
    have htr2 := combIso_halfEdgeTraceL_eq φ.symm v.1 v₂ h₂'
    rw [(φ.symm.incidHalfEdgeEquiv v₂).apply_symm_apply] at htr1 htr2
    rw [htr1, htr2]; exact (mem_formDomainSubmodule_iff.mp v.2).1 v₂ h₁' h₂'⟩
  map_add' _ _ := Subtype.ext (by ext; simp [combIsoGraphH1Fun, map_add])
  map_smul' _ _ := Subtype.ext (by ext; simp [combIsoGraphH1Fun, map_smul])
  left_inv u := Subtype.ext (combIsoGraphH1Fun_symm_left_inv φ u.1)
  right_inv v := Subtype.ext (by
    simpa only [CombIso.symm_symm] using combIsoGraphH1Fun_symm_left_inv φ.symm v.1)

private lemma combIso_sum_integral_eq {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    [Fintype BEdge₁] [Fintype BEdge₂]
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
    (φ : G₁.CombIso G₂) (f₁ g₁ : BEdge₁ → ℝ → ℝ) (f₂ g₂ : BEdge₂ → ℝ → ℝ)
    (hf : ∀ e₁, f₂ (φ.bEdgeEquiv e₁) =ᵐ[volume.restrict (Ioo 0 (G₂.edgeLen (φ.bEdgeEquiv e₁)))]
      fun x ↦ f₁ e₁ (edgeCoordMap (G₁.edgeLen e₁) (combIsoRev φ e₁) x))
    (hg : ∀ e₁, g₂ (φ.bEdgeEquiv e₁) =ᵐ[volume.restrict (Ioo 0 (G₂.edgeLen (φ.bEdgeEquiv e₁)))]
      fun x ↦ g₁ e₁ (edgeCoordMap (G₁.edgeLen e₁) (combIsoRev φ e₁) x)) :
    (∑ e₂ : BEdge₂, ∫ x in Ioo 0 (G₂.edgeLen e₂), f₂ e₂ x * g₂ e₂ x) =
      ∑ e₁ : BEdge₁, ∫ x in Ioo 0 (G₁.edgeLen e₁), f₁ e₁ x * g₁ e₁ x := by
  rw [← Equiv.sum_comp φ.bEdgeEquiv]
  refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
  have hmp : MeasurePreserving (edgeCoordMap (G₁.edgeLen e₁) (combIsoRev φ e₁))
      (volume.restrict (Ioo 0 (G₂.edgeLen (φ.bEdgeEquiv e₁))))
      (volume.restrict (Ioo 0 (G₁.edgeLen e₁))) :=
    (edgeCoordMap_preimage (φ.edgeLen_eq e₁) (combIsoRev φ e₁)) ▸
      ((edgeCoordMap _ _).measurePreserving :
        MeasurePreserving _ volume volume).restrict_preimage measurableSet_Ioo
  have hmul : (fun x ↦ f₂ (φ.bEdgeEquiv e₁) x * g₂ (φ.bEdgeEquiv e₁) x) =ᵐ[
      volume.restrict (Ioo 0 (G₂.edgeLen (φ.bEdgeEquiv e₁)))]
      fun x ↦ f₁ e₁ (edgeCoordMap (G₁.edgeLen e₁) (combIsoRev φ e₁) x) *
        g₁ e₁ (edgeCoordMap (G₁.edgeLen e₁) (combIsoRev φ e₁) x) :=
    (hf e₁).mul (hg e₁)
  rw [integral_congr_ae hmul]
  exact hmp.integral_comp (edgeCoordMap _ _).toHomeomorph.measurableEmbedding
    (fun y ↦ f₁ e₁ y * g₁ e₁ y)

private lemma combIso_toL2_ae {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
    (φ : G₁.CombIso G₂) (u : G₁.FormDomain ∅) (e₁ : BEdge₁) :
    FormDomain.toL2 (combIsoFormDomainEquiv φ u) (φ.bEdgeEquiv e₁) =ᵐ[
      volume.restrict (Ioo 0 (G₂.edgeLen (φ.bEdgeEquiv e₁)))]
      fun x ↦ FormDomain.toL2 u e₁ (edgeCoordMap (G₁.edgeLen e₁) (combIsoRev φ e₁) x) := by
  let e₁' := φ.bEdgeEquiv.symm (φ.bEdgeEquiv e₁)
  have hsym : e₁' = e₁ := φ.bEdgeEquiv.symm_apply_apply e₁
  have hlen : G₂.edgeLen (φ.bEdgeEquiv e₁) = G₁.edgeLen e₁' :=
    (congrArg G₂.edgeLen (φ.bEdgeEquiv.apply_symm_apply (φ.bEdgeEquiv e₁))).symm.trans
      (φ.edgeLen_eq e₁')
  filter_upwards [TauCeti.W1p.value_compAffineIsometryEquivL_ae
    (U := ⟨Ioo 0 (G₂.edgeLen (φ.bEdgeEquiv e₁)), isOpen_Ioo⟩)
    (edgeCoordMap (G₁.edgeLen e₁') (combIsoRev φ e₁'))
    (edgeCoordMap_preimage hlen (combIsoRev φ e₁')) (u.1 e₁')] with x hx
  simp only [FormDomain.toL2_apply, combIsoFormDomainEquiv, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, combIsoGraphH1Fun, transportEdgeH1]
  rw [hx]
  have hcongr : ∀ (e' : BEdge₁), e' = e₁ →
      TauCeti.W1p.value (u.1 e') ((edgeCoordMap (G₁.edgeLen e') (combIsoRev φ e')) x) =
        TauCeti.W1p.value (u.1 e₁) ((edgeCoordMap (G₁.edgeLen e₁) (combIsoRev φ e₁)) x) := by
    rintro _ rfl; rfl
  exact hcongr e₁' hsym

private lemma combIso_toDerivL2_ae {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
    (φ : G₁.CombIso G₂) (u : G₁.FormDomain ∅) (e₁ : BEdge₁) :
    FormDomain.toDerivL2 (combIsoFormDomainEquiv φ u) (φ.bEdgeEquiv e₁) =ᵐ[
      volume.restrict (Ioo 0 (G₂.edgeLen (φ.bEdgeEquiv e₁)))]
      fun x ↦ (if combIsoRev φ e₁ then (-1 : ℝ) else 1) *
        FormDomain.toDerivL2 u e₁ (edgeCoordMap (G₁.edgeLen e₁) (combIsoRev φ e₁) x) := by
  let e₁' := φ.bEdgeEquiv.symm (φ.bEdgeEquiv e₁)
  have hsym : e₁' = e₁ := φ.bEdgeEquiv.symm_apply_apply e₁
  have hlen : G₂.edgeLen (φ.bEdgeEquiv e₁) = G₁.edgeLen e₁' :=
    (congrArg G₂.edgeLen (φ.bEdgeEquiv.apply_symm_apply (φ.bEdgeEquiv e₁))).symm.trans
      (φ.edgeLen_eq e₁')
  filter_upwards [TauCeti.W1p.gradient_compAffineIsometryEquivL_ae
    (U := ⟨Ioo 0 (G₂.edgeLen (φ.bEdgeEquiv e₁)), isOpen_Ioo⟩)
    (edgeCoordMap (G₁.edgeLen e₁') (combIsoRev φ e₁'))
    (edgeCoordMap_preimage hlen (combIsoRev φ e₁')) (u.1 e₁')] with x hx
  simp only [FormDomain.toDerivL2_apply, combIsoFormDomainEquiv, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, combIsoGraphH1Fun, transportEdgeH1]
  rw [hx]
  have hcongr : ∀ (e' : BEdge₁), e' = e₁ →
      (edgeCoordMap (G₁.edgeLen e') (combIsoRev φ e')).linearIsometryEquiv.symm
        (TauCeti.W1p.gradient (u.1 e') ((edgeCoordMap (G₁.edgeLen e') (combIsoRev φ e')) x)) =
      (edgeCoordMap (G₁.edgeLen e₁) (combIsoRev φ e₁)).linearIsometryEquiv.symm
        (TauCeti.W1p.gradient (u.1 e₁) ((edgeCoordMap (G₁.edgeLen e₁) (combIsoRev φ e₁)) x)) := by
    rintro _ rfl; rfl
  rw [hcongr e₁' hsym]
  cases combIsoRev φ e₁
  · simp [edgeCoordMap]
    rfl
  · simp only [edgeCoordMap, ↓reduceIte, neg_one_mul]
    rw [LinearIsometryEquiv.symm_apply_eq]
    change _ = (AffineEquiv.pointReflection ℝ _).toAffineMap.linear (-_)
    rw [← sub_zero (-_), ← vsub_eq_sub, AffineMap.linear_apply_vsub]
    simp [Equiv.pointReflection_apply]; ring

private lemma combIso_inner_toL2_eq {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    [Fintype BEdge₁] [Fintype BEdge₂]
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
    (φ : G₁.CombIso G₂) (u w : G₁.FormDomain ∅) :
    ⟪FormDomain.toL2 (combIsoFormDomainEquiv φ u),
        FormDomain.toL2 (combIsoFormDomainEquiv φ w)⟫_ℝ =
      ⟪FormDomain.toL2 u, FormDomain.toL2 w⟫_ℝ := by
  rw [G₂.inner_graphL2_eq_sum, G₁.inner_graphL2_eq_sum]
  exact combIso_sum_integral_eq φ (fun e x ↦ FormDomain.toL2 u e x)
    (fun e x ↦ FormDomain.toL2 w e x) (fun e x ↦ FormDomain.toL2 (combIsoFormDomainEquiv φ u) e x)
    (fun e x ↦ FormDomain.toL2 (combIsoFormDomainEquiv φ w) e x)
    (combIso_toL2_ae φ u) (combIso_toL2_ae φ w)

private lemma combIso_schrodingerForm_eq {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    [Finite V₁] [Finite V₂] [Fintype BEdge₁] [Fintype BEdge₂]
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
    (φ : G₁.CombIso G₂) (u w : G₁.FormDomain ∅) :
    G₂.schrodingerForm ∅ 0 0 (combIsoFormDomainEquiv φ u) (combIsoFormDomainEquiv φ w) =
      G₁.schrodingerForm ∅ 0 0 u w := by
  let _ := Fintype.ofFinite V₁; let _ := Fintype.ofFinite V₂
  simp only [schrodingerForm_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  have hpot2 : ∑ e : BEdge₂, ∫ x in Ioo 0 (G₂.edgeLen e),
      ((0 : G₂.GraphL2) e : ℝ → ℝ) x *
        FormDomain.edgeRep (combIsoFormDomainEquiv φ u) e x *
        FormDomain.edgeRep (combIsoFormDomainEquiv φ w) e x = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hz : (fun x ↦ ((0 : G₂.GraphL2) e : ℝ → ℝ) x *
        FormDomain.edgeRep (combIsoFormDomainEquiv φ u) e x *
        FormDomain.edgeRep (combIsoFormDomainEquiv φ w) e x) =ᵐ[
          volume.restrict (Ioo 0 (G₂.edgeLen e))] fun _ ↦ 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G₂.edgeLen e)))] with x hx
      change ((0 : Lp ℝ 2 (volume.restrict (Ioo 0 (G₂.edgeLen e)))) : ℝ → ℝ) x * _ * _ = 0
      rw [hx, Pi.zero_apply, zero_mul, zero_mul]
    rw [integral_congr_ae hz, integral_zero]
  have hpot1 : ∑ e : BEdge₁, ∫ x in Ioo 0 (G₁.edgeLen e),
      ((0 : G₁.GraphL2) e : ℝ → ℝ) x * FormDomain.edgeRep u e x * FormDomain.edgeRep w e x = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hz : (fun x ↦ ((0 : G₁.GraphL2) e : ℝ → ℝ) x *
        FormDomain.edgeRep u e x * FormDomain.edgeRep w e x) =ᵐ[
          volume.restrict (Ioo 0 (G₁.edgeLen e))] fun _ ↦ 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G₁.edgeLen e)))] with x hx
      change ((0 : Lp ℝ 2 (volume.restrict (Ioo 0 (G₁.edgeLen e)))) : ℝ → ℝ) x * _ * _ = 0
      rw [hx, Pi.zero_apply, zero_mul, zero_mul]
    rw [integral_congr_ae hz, integral_zero]
  rw [hpot2, hpot1, add_zero, add_zero, G₂.inner_graphL2_eq_sum, G₁.inner_graphL2_eq_sum]
  exact combIso_sum_integral_eq φ
    (fun e x ↦ (if combIsoRev φ e then (-1 : ℝ) else 1) * FormDomain.toDerivL2 u e x)
    (fun e x ↦ (if combIsoRev φ e then (-1 : ℝ) else 1) * FormDomain.toDerivL2 w e x)
    (fun e x ↦ FormDomain.toDerivL2 (combIsoFormDomainEquiv φ u) e x)
    (fun e x ↦ FormDomain.toDerivL2 (combIsoFormDomainEquiv φ w) e x)
    (combIso_toDerivL2_ae φ u) (combIso_toDerivL2_ae φ w) |>.trans
    (Finset.sum_congr rfl fun e _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      cases combIsoRev φ e <;> simp))

/-- Combinatorial metric-graph isomorphisms preserve Neumann–Kirchhoff eigenvalues. -/
theorem combIso_isNKEigenvalue_iff {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    [Finite V₁] [Finite V₂] [Fintype BEdge₁] [Fintype BEdge₂]
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
    (φ : G₁.CombIso G₂) (lam : ℝ) : IsNKEigenvalue G₁ lam ↔ IsNKEigenvalue G₂ lam :=
  isNKEigenvalue_iff_of_formEquiv (combIsoFormDomainEquiv φ)
    (combIso_inner_toL2_eq φ) (combIso_schrodingerForm_eq φ) lam

/-- Combinatorial metric-graph isomorphisms preserve every Courant–Fischer variational
eigenvalue `schrodingerEigval ∅ 0 0 k`. -/
theorem combIso_schrodingerEigval_eq {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    [Finite V₁] [Finite V₂] [Fintype BEdge₁] [Fintype BEdge₂]
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
    (φ : G₁.CombIso G₂) (k : ℕ) : G₁.schrodingerEigval ∅ 0 0 k = G₂.schrodingerEigval ∅ 0 0 k :=
  schrodingerEigval_eq_of_formEquiv (combIsoFormDomainEquiv φ)
    (combIso_inner_toL2_eq φ) (combIso_schrodingerForm_eq φ) k

end CombIsoInvariance

end Papers.arxiv_2312_09116
