module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chong-Son Dröge and Anna Weller,
   "Numerical Computation of Non-Equilateral Quantum Graph Spectra",
   arXiv:2312.09116 (v1), https://arxiv.org/abs/2312.09116v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.MetricGraph.SchrodingerStability
public import Papers.arxiv_2312_09116.GraphCleaning

import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.Translation
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Single-Step Edge Subdivision and Degree-2 Vertex Cleaning (Definition 1 & Theorem 4)

This module formalizes Definition 1 and Theorem 4 from Section 4
(`\label{sec:equil_approximations}`, lines 373–390) of Chong-Son Dröge and Anna Weller,
"Numerical Computation of Non-Equilateral Quantum Graph Spectra" (`arXiv:2312.09116v1`):

1. **Single-step edge subdivision (`subdivideEdgeFormDomainEquiv`,
   `isNKEigenvalue_subdivideEdge_iff`, `schrodingerEigval_subdivideEdge_eq`)**: glues `H¹(0, t₀)`
   and `H¹(0, ℓ_{e₀} - t₀)` functions matching at the inserted degree-2 vertex `none` into
   `H¹(0, ℓ_{e₀})`, preserving both the `GraphL2` inner product and the Dirichlet bilinear form
   `schrodingerForm ∅ 0 0`.
2. **Degree-2 vertex cleaning (`suppressDegreeTwoVertex`,
   `isNKEigenvalue_suppress_degree_two_iff`, `schrodingerEigval_suppress_degree_two_eq`)**:
   eliminates a vertex `v` of degree `2` incident solely to two distinct edges `e₁ = (v₁, v)` and
   `e₂ = (v, v₂)` and merges them into a single edge of length `ℓ₁ + ℓ₂`, proving spectral
   equality with the uncleaned metric graph.

## Main declarations

- `subdivideEdgeFormDomainEquiv`, `isNKEigenvalue_subdivideEdge_iff`,
  `schrodingerEigval_subdivideEdge_eq`
- `suppressDegreeTwoVertex`, `isNKEigenvalue_suppress_degree_two_iff`,
  `schrodingerEigval_suppress_degree_two_eq`

## Source correspondence

`main.tex` (`arXiv:2312.09116v1`, Section 4, lines 373–390):
- Definition 1 (lines 373–375): `suppressDegreeTwoVertex`.
- Theorem 4 (`\label{th:evals_cleaned}`, lines 380–389): `subdivideEdgeFormDomainEquiv`,
  `isNKEigenvalue_subdivideEdge_iff`, `schrodingerEigval_subdivideEdge_eq`,
  `isNKEigenvalue_suppress_degree_two_iff`, `schrodingerEigval_suppress_degree_two_eq`.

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

private lemma mp_add_right_Ioo (t₀ ℓ : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ x + t₀) (volume.restrict (Ioo 0 (ℓ - t₀)))
      (volume.restrict (Ioo t₀ ℓ)) := by
  have hpre : (Ioo 0 (ℓ - t₀) : Set ℝ) = (fun x : ℝ ↦ x + t₀) ⁻¹' Ioo t₀ ℓ := by
    ext x; simp only [mem_Ioo, mem_preimage]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hpre]; exact (measurePreserving_add_right volume t₀).restrict_preimage measurableSet_Ioo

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

private lemma transportEdgeH1_roundtrip {V₁ BEdge₁ V₂ BEdge₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Empty} {G₂ : MetricGraph V₂ BEdge₂ Empty}
    (e₁ : BEdge₁) (e₂ : BEdge₂) (hlen : G₂.edgeLen e₂ = G₁.edgeLen e₁) (u : G₁.EdgeH1 e₁) :
    transportEdgeH1 e₂ e₁ hlen.symm false (transportEdgeH1 e₁ e₂ hlen false u) = u := by
  refine edgeH1_ext ?_
  have h1 : TauCeti.W1p.value (transportEdgeH1 e₂ e₁ hlen.symm false
      (transportEdgeH1 e₁ e₂ hlen false u)) =ᵐ[volume.restrict (Ioo 0 (G₁.edgeLen e₁))]
      fun x ↦ TauCeti.W1p.value (transportEdgeH1 e₁ e₂ hlen false u)
        (edgeCoordMap (G₂.edgeLen e₂) false x) :=
    TauCeti.W1p.value_compAffineIsometryEquivL_ae
      (U := ⟨Ioo 0 (G₁.edgeLen e₁), isOpen_Ioo⟩) (V := ⟨Ioo 0 (G₂.edgeLen e₂), isOpen_Ioo⟩)
      (edgeCoordMap (G₂.edgeLen e₂) false) (edgeCoordMap_preimage hlen.symm false) _
  have h2 : TauCeti.W1p.value (transportEdgeH1 e₁ e₂ hlen false u) =ᵐ[
      volume.restrict (Ioo 0 (G₂.edgeLen e₂))]
      fun x ↦ TauCeti.W1p.value u (edgeCoordMap (G₁.edgeLen e₁) false x) :=
    TauCeti.W1p.value_compAffineIsometryEquivL_ae
      (U := ⟨Ioo 0 (G₂.edgeLen e₂), isOpen_Ioo⟩) (V := ⟨Ioo 0 (G₁.edgeLen e₁), isOpen_Ioo⟩)
      (edgeCoordMap (G₁.edgeLen e₁) false) (edgeCoordMap_preimage hlen false) u
  have hmp : MeasurePreserving (edgeCoordMap (G₂.edgeLen e₂) false)
      (volume.restrict (Ioo 0 (G₁.edgeLen e₁))) (volume.restrict (Ioo 0 (G₂.edgeLen e₂))) :=
    (edgeCoordMap_preimage hlen.symm false) ▸
      ((edgeCoordMap (G₂.edgeLen e₂) false).measurePreserving :
        MeasurePreserving _ volume volume).restrict_preimage measurableSet_Ioo
  filter_upwards [h1, hmp.quasiMeasurePreserving.ae h2] with x hx1 hx2
  rw [hx1, hx2]; rfl

/-! ### 1. Single-Step Edge Subdivision & Degree-2 Vertex Cleaning (Theorem 4) -/

section SubdivideEdgeInvariance

private noncomputable def gluedEdgeFun {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    {e₀ : BEdge} {t₀ : ℝ} {ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀)}
    (w : (G.subdivideEdge e₀ t₀ ht₀).FormDomain ∅) (x : ℝ) : ℝ :=
  if x ≤ t₀ then FormDomain.edgeRep w (.inr false) x
  else FormDomain.edgeRep w (.inr true) (x - t₀)

private noncomputable def gluedEdgeDeriv {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    {e₀ : BEdge} {t₀ : ℝ} {ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀)}
    (w : (G.subdivideEdge e₀ t₀ ht₀).FormDomain ∅) (x : ℝ) : ℝ :=
  if x ≤ t₀ then FormDomain.toDerivL2 w (.inr false) x
  else FormDomain.toDerivL2 w (.inr true) (x - t₀)

private lemma gluedEdgeFun_continuous {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    {e₀ : BEdge} {t₀ : ℝ} {ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀)}
    (w : (G.subdivideEdge e₀ t₀ ht₀).FormDomain ∅) : Continuous (gluedEdgeFun w) := by
  refine Continuous.if_le (FormDomain.continuous_edgeRep w (.inr false))
    ((FormDomain.continuous_edgeRep w (.inr true)).comp (continuous_id.sub continuous_const))
    continuous_id continuous_const fun x hx ↦ ?_
  subst hx; simp only [sub_self, FormDomain.edgeRep_at_zero]
  have h1 := FormDomain.edgeRep_at_edgeLen w (.inr false)
  rwa [subdivideEdge_edgeLen_inr_false, subdivideEdge_tgt_inr_false] at h1

private lemma gluedEdgeFun_memLp {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    {e₀ : BEdge} {t₀ : ℝ} {ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀)}
    (w : (G.subdivideEdge e₀ t₀ ht₀).FormDomain ∅) :
    MemLp (gluedEdgeFun w) 2 (volume.restrict (Ioo 0 (G.edgeLen e₀))) :=
  (gluedEdgeFun_continuous w).continuousOn.memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

private lemma mp_sub_right_Ioo (t₀ ℓ : ℝ) :
    MeasurePreserving (fun x ↦ x - t₀)
      (volume.restrict (Ioo t₀ ℓ)) (volume.restrict (Ioo 0 (ℓ - t₀))) := by
  have h := (measurePreserving_add_right volume (-t₀)).restrict_preimage
    (s := Ioo 0 (ℓ - t₀)) measurableSet_Ioo
  have hpre : (fun x : ℝ ↦ x + -t₀) ⁻¹' Ioo 0 (ℓ - t₀) = Ioo t₀ ℓ := by
    ext x; simp only [mem_preimage, mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hpre] at h; simpa only [sub_eq_add_neg] using h

private lemma gluedEdgeDeriv_memLp {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    {e₀ : BEdge} {t₀ : ℝ} {ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀)}
    (w : (G.subdivideEdge e₀ t₀ ht₀).FormDomain ∅) :
    MemLp (gluedEdgeDeriv w) 2 (volume.restrict (Ioo 0 (G.edgeLen e₀))) := by
  have hL0 : MemLp (FormDomain.toDerivL2 w (.inr false)) 2 (volume.restrict (Ioo 0 t₀)) := by
    convert Lp.memLp (FormDomain.toDerivL2 w (.inr false))
    exact (subdivideEdge_edgeLen_inr_false G e₀ t₀ ht₀).symm
  have hL : MemLp ((Ioo 0 t₀).indicator (FormDomain.toDerivL2 w (.inr false))) 2
      (volume.restrict (Ioo 0 (G.edgeLen e₀))) :=
    ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 hL0).restrict _
  have hR0 : MemLp (fun x ↦ FormDomain.toDerivL2 w (.inr true) (x - t₀)) 2
      (volume.restrict (Ioo t₀ (G.edgeLen e₀))) := by
    have hR_raw : MemLp (FormDomain.toDerivL2 w (.inr true)) 2
        (volume.restrict (Ioo 0 (G.edgeLen e₀ - t₀))) := by
      convert Lp.memLp (FormDomain.toDerivL2 w (.inr true))
      exact (subdivideEdge_edgeLen_inr_true G e₀ t₀ ht₀).symm
    exact hR_raw.comp_measurePreserving (mp_sub_right_Ioo t₀ (G.edgeLen e₀))
  have hR : MemLp ((Ioo t₀ (G.edgeLen e₀)).indicator
      (fun x ↦ FormDomain.toDerivL2 w (.inr true) (x - t₀))) 2
      (volume.restrict (Ioo 0 (G.edgeLen e₀))) :=
    ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 hR0).restrict _
  refine (hL.add hR).ae_eq ?_
  have hne : ∀ᵐ x ∂volume.restrict (Ioo 0 (G.edgeLen e₀)), x ≠ t₀ := by
    rw [ae_iff]; simp only [Classical.not_not, Set.ofPred_eq_eq_singleton]
    rw [Measure.restrict_apply (measurableSet_singleton t₀)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton t₀)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hne] with x hx hxt
  simp only [Pi.add_apply, gluedEdgeDeriv]
  by_cases hle : x ≤ t₀
  · have hlt : x < t₀ := lt_of_le_of_ne hle hxt
    have hn : x ∉ Ioo t₀ (G.edgeLen e₀) := fun h ↦ not_lt_of_ge hle h.1
    rw [indicator_of_mem (⟨hx.1, hlt⟩ : x ∈ Ioo 0 t₀), indicator_of_notMem hn]
    simp [hle]
  · have hgt : t₀ < x := lt_of_not_ge hle
    have hn : x ∉ Ioo 0 t₀ := fun h ↦ hle h.2.le
    rw [indicator_of_notMem hn, indicator_of_mem (⟨hgt, hx.2⟩ : x ∈ Ioo t₀ (G.edgeLen e₀))]
    simp [hle]

private lemma gluedEdge_hasWeakLineDerivOn {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    {e₀ : BEdge} {t₀ : ℝ} {ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀)}
    (w : (G.subdivideEdge e₀ t₀ ht₀).FormDomain ∅) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 (G.edgeLen e₀), isOpen_Ioo⟩
      (gluedEdgeFun w) (gluedEdgeDeriv w) 1 := by
  let Ω : Opens ℝ := ⟨Ioo 0 (G.edgeLen e₀), isOpen_Ioo⟩
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    (gluedEdgeFun_continuous w).continuousOn.locallyIntegrableOn measurableSet_Ioo,
    IntegrableOn.locallyIntegrableOn ((gluedEdgeDeriv_memLp w).integrable one_le_two),
    fun φ ↦ ?_⟩
  let ℓ := G.edgeLen e₀
  have hφ1 : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  have hφ0 : ∀ x ∉ Ioo 0 ℓ, (φ : ℝ → ℝ) x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)
  have hφ'0 : ∀ x ∉ Ioo 0 ℓ, deriv (φ : ℝ → ℝ) x = 0 := fun x hx ↦
    Function.notMem_support.1 fun h ↦ hx (φ.tsupport_subset (support_deriv_subset h))
  have hL_int : ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • gluedEdgeFun w x =
      ∫ x in (0 : ℝ)..ℓ, deriv (φ : ℝ → ℝ) x * gluedEdgeFun w x := by
    have hld : (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 • gluedEdgeFun w x) =
        fun x ↦ deriv (φ : ℝ → ℝ) x * gluedEdgeFun w x := funext fun x ↦ by
      rw [((hφ1.differentiable one_ne_zero x).lineDeriv_eq_fderiv), fderiv_apply_one_eq_deriv,
        smul_eq_mul]
    rw [hld, intervalIntegral.integral_eq_integral_of_support_subset (fun x hx ↦
      Ioo_subset_Ioc_self (not_not.1 fun h ↦ hx (by simp [hφ'0 x h])))]
  have hR_int : ∫ x, (φ : ℝ → ℝ) x • gluedEdgeDeriv w x =
      ∫ x in (0 : ℝ)..ℓ, (φ : ℝ → ℝ) x * gluedEdgeDeriv w x := by
    simp only [smul_eq_mul]
    rw [intervalIntegral.integral_eq_integral_of_support_subset (fun x hx ↦
      Ioo_subset_Ioc_self (not_not.1 fun h ↦ hx (by simp [hφ0 x h])))]
  have h_ibp_left : ∫ x in (0 : ℝ)..t₀, deriv (φ : ℝ → ℝ) x * gluedEdgeFun w x =
      (φ : ℝ → ℝ) t₀ * FormDomain.edgeRep w (.inr false) t₀ -
        ∫ x in (0 : ℝ)..t₀, (φ : ℝ → ℝ) x * gluedEdgeDeriv w x := by
    have hweakL : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 t₀, isOpen_Ioo⟩
        (TauCeti.W1p.value (w.1 (.inr false))) (FormDomain.toDerivL2 w (.inr false)) 1 := by
      simpa using (TauCeti.W1p.hasWeakFDerivOn (w.1 (.inr false))).hasWeakLineDerivOn (1 : ℝ)
    have haeL : TauCeti.W1p.value (w.1 (.inr false)) =ᵐ[volume.restrict (Ioo 0 t₀)]
        FormDomain.edgeRep w (.inr false) := by
      rw [← FormDomain.toL2_apply]
      convert FormDomain.toL2_ae_eq_edgeRep w (.inr false)
      exact (subdivideEdge_edgeLen_inr_false G e₀ t₀ ht₀).symm
    have hibp := hweakL.integral_deriv_smul_eq_sub
      ((Lp.memLp (FormDomain.toDerivL2 w (.inr false))).integrable one_le_two)
      (FormDomain.continuousOn_edgeRep w (.inr false)) haeL ht₀.1.le hφ1
    have hc1 : ∫ x in (0 : ℝ)..t₀, deriv (φ : ℝ → ℝ) x * gluedEdgeFun w x =
        ∫ x in (0 : ℝ)..t₀, deriv (φ : ℝ → ℝ) x • FormDomain.edgeRep w (.inr false) x :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le ht₀.1.le] at hx; simp [gluedEdgeFun, hx.2, smul_eq_mul]
    have hc2 : ∫ x in (0 : ℝ)..t₀, (φ : ℝ → ℝ) x * gluedEdgeDeriv w x =
        ∫ x in (0 : ℝ)..t₀, (φ : ℝ → ℝ) x • FormDomain.toDerivL2 w (.inr false) x :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le ht₀.1.le] at hx; simp [gluedEdgeDeriv, hx.2, smul_eq_mul]
    rw [hc1, hc2, hibp, hφ0 0 (by simp), zero_smul, sub_zero, smul_eq_mul]
  have h_ibp_right : ∫ x in t₀..ℓ, deriv (φ : ℝ → ℝ) x * gluedEdgeFun w x =
      -(φ : ℝ → ℝ) t₀ * FormDomain.edgeRep w (.inr true) 0 -
        ∫ x in t₀..ℓ, (φ : ℝ → ℝ) x * gluedEdgeDeriv w x := by
    have hlenR : 0 < ℓ - t₀ := sub_pos.mpr ht₀.2
    let ψ : ℝ → ℝ := fun s ↦ (φ : ℝ → ℝ) (t₀ + s)
    have hψ1 : ContDiff ℝ 1 ψ := hφ1.comp (contDiff_const.add contDiff_id)
    have hψ_deriv : ∀ s, deriv ψ s = deriv (φ : ℝ → ℝ) (t₀ + s) := fun s ↦ by
      simpa [ψ, Function.comp_def] using
        (((hφ1.differentiable one_ne_zero) (t₀ + s)).hasDerivAt.comp s
          ((hasDerivAt_id s).const_add t₀)).deriv
    have hweakR : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 (ℓ - t₀), isOpen_Ioo⟩
        (TauCeti.W1p.value (w.1 (.inr true))) (FormDomain.toDerivL2 w (.inr true)) 1 := by
      simpa using (TauCeti.W1p.hasWeakFDerivOn (w.1 (.inr true))).hasWeakLineDerivOn (1 : ℝ)
    have haeR : TauCeti.W1p.value (w.1 (.inr true)) =ᵐ[volume.restrict (Ioo 0 (ℓ - t₀))]
        FormDomain.edgeRep w (.inr true) := by
      rw [← FormDomain.toL2_apply]
      convert FormDomain.toL2_ae_eq_edgeRep w (.inr true)
      exact (subdivideEdge_edgeLen_inr_true G e₀ t₀ ht₀).symm
    have hibp := hweakR.integral_deriv_smul_eq_sub
      ((Lp.memLp (FormDomain.toDerivL2 w (.inr true))).integrable one_le_two)
      (FormDomain.continuousOn_edgeRep w (.inr true)) haeR hlenR.le hψ1
    have hshift1 : ∫ x in t₀..ℓ, deriv (φ : ℝ → ℝ) x * gluedEdgeFun w x =
        ∫ s in (0 : ℝ)..(ℓ - t₀), deriv ψ s • FormDomain.edgeRep w (.inr true) s := by
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun x ↦ deriv (φ : ℝ → ℝ) x * gluedEdgeFun w x) t₀ (a := 0) (b := ℓ - t₀)
      simp only [add_zero, add_sub_cancel] at hcomp
      rw [← hcomp, intervalIntegral.integral_of_le hlenR.le,
        intervalIntegral.integral_of_le hlenR.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hgt : ¬ t₀ + s ≤ t₀ := by linarith [(mem_Ioc.mp hs).1]
      simp [gluedEdgeFun, hgt, hψ_deriv, smul_eq_mul]
    have hshift2 : ∫ x in t₀..ℓ, (φ : ℝ → ℝ) x * gluedEdgeDeriv w x =
        ∫ s in (0 : ℝ)..(ℓ - t₀), ψ s • FormDomain.toDerivL2 w (.inr true) s := by
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun x ↦ (φ : ℝ → ℝ) x * gluedEdgeDeriv w x) t₀ (a := 0) (b := ℓ - t₀)
      simp only [add_zero, add_sub_cancel] at hcomp
      rw [← hcomp, intervalIntegral.integral_of_le hlenR.le,
        intervalIntegral.integral_of_le hlenR.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hgt : ¬ t₀ + s ≤ t₀ := by linarith [(mem_Ioc.mp hs).1]
      simp [gluedEdgeDeriv, hgt, ψ, smul_eq_mul]
    rw [hshift1, hshift2, hibp]
    have hψ_end : ψ (ℓ - t₀) = 0 := by dsimp only [ψ]; rw [add_sub_cancel]; exact hφ0 ℓ (by simp)
    simp only [ψ, add_zero, hψ_end, smul_eq_mul]; ring
  have hmatch : FormDomain.edgeRep w (.inr false) t₀ = FormDomain.edgeRep w (.inr true) 0 := by
    have h1 := FormDomain.edgeRep_at_edgeLen w (.inr false)
    rw [subdivideEdge_edgeLen_inr_false, subdivideEdge_tgt_inr_false] at h1
    have h2 := FormDomain.edgeRep_at_zero w (.inr true)
    rw [subdivideEdge_src_inr_true] at h2; exact h1.trans h2.symm
  have hsplit1 : ∫ x in (0 : ℝ)..ℓ, deriv (φ : ℝ → ℝ) x * gluedEdgeFun w x =
      (∫ x in (0 : ℝ)..t₀, deriv (φ : ℝ → ℝ) x * gluedEdgeFun w x) +
        ∫ x in t₀..ℓ, deriv (φ : ℝ → ℝ) x * gluedEdgeFun w x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (((hφ1.continuous_deriv le_rfl).mul (gluedEdgeFun_continuous w)).intervalIntegrable 0 t₀)
      (((hφ1.continuous_deriv le_rfl).mul
        (gluedEdgeFun_continuous w)).intervalIntegrable t₀ ℓ)).symm
  have hsplit2 : ∫ x in (0 : ℝ)..ℓ, (φ : ℝ → ℝ) x * gluedEdgeDeriv w x =
      (∫ x in (0 : ℝ)..t₀, (φ : ℝ → ℝ) x * gluedEdgeDeriv w x) +
        ∫ x in t₀..ℓ, (φ : ℝ → ℝ) x * gluedEdgeDeriv w x := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := ℓ)).exists_bound_of_continuousOn
      φ.continuous.continuousOn
    have hii : IntervalIntegrable (fun x ↦ (φ : ℝ → ℝ) x * gluedEdgeDeriv w x) volume 0 ℓ :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (G.edgeLen_pos e₀).le).2
        (((gluedEdgeDeriv_memLp w).integrable one_le_two).bdd_mul
          φ.continuous.aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
            by simpa [mul_comm] using hC x (Ioo_subset_Icc_self hx)))
    have ht0_mem : t₀ ∈ uIcc 0 ℓ := Icc_subset_uIcc ⟨ht₀.1.le, ht₀.2.le⟩
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hii.mono_set (uIcc_subset_uIcc_left ht0_mem))
      (hii.mono_set (uIcc_subset_uIcc_right ht0_mem))).symm
  rw [hL_int, hR_int, hsplit1, hsplit2, h_ibp_left, h_ibp_right, hmatch]; ring

private noncomputable def glueEdgeH1 {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    {e₀ : BEdge} {t₀ : ℝ} {ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀)}
    (w : (G.subdivideEdge e₀ t₀ ht₀).FormDomain ∅) : G.EdgeH1 e₀ := by
  have hweak := ((gluedEdge_hasWeakLineDerivOn w).congr_ae
    (gluedEdgeFun_memLp w).coeFn_toLp.symm).congr_ae_deriv
      (gluedEdgeDeriv_memLp w).coeFn_toLp.symm
  refine TauCeti.W1p.mk ((gluedEdgeFun_memLp w).toLp _) ((gluedEdgeDeriv_memLp w).toLp _)
    (TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_)
  have hv := hweak.smul_direction v
  simp only [smul_eq_mul, mul_one] at hv
  exact hv.congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ by simp [Pi.smul_apply, smul_eq_mul])

private lemma glueEdgeH1_rep {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    {e₀ : BEdge} {t₀ : ℝ} {ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀)}
    (w : (G.subdivideEdge e₀ t₀ ht₀).FormDomain ∅) (x : ℝ) (hx : x ∈ Icc 0 (G.edgeLen e₀)) :
    G.edgeH1RepMap e₀ (glueEdgeH1 w) ⟨x, hx⟩ = gluedEdgeFun w x := by
  let fMap : C(Icc 0 (G.edgeLen e₀), ℝ) :=
    ⟨fun t ↦ gluedEdgeFun w t.1, (gluedEdgeFun_continuous w).continuousOn.comp_continuous
      continuous_subtype_val fun _ ↦ Subtype.property _⟩
  have hf : G.edgeH1RepMap e₀ (glueEdgeH1 w) = fMap := by
    rw [edgeH1RepMap_def, TauCeti.W1p.intervalRepresentativeL_eq_iff]
    filter_upwards [(gluedEdgeFun_memLp w).coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with t ht htmem
    have htIcc : t ∈ Icc 0 (G.edgeLen e₀) := Ioo_subset_Icc_self htmem
    simpa [glueEdgeH1, TauCeti.W1p.value_mk, fMap, projIcc_of_mem (G.edgeLen_nonneg e₀) htIcc]
      using ht
  exact congrArg (fun g : C(Icc 0 (G.edgeLen e₀), ℝ) ↦ g ⟨x, hx⟩) hf

private lemma subdivideEdge_left_subset {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    (e₀ : BEdge) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀)) :
    Ioo 0 ((G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inr false)) ⊆ Ioo 0 (G.edgeLen e₀) := by
  rw [subdivideEdge_edgeLen_inr_false]; exact Ioo_subset_Ioo_right ht₀.2.le

private lemma subdivideEdge_right_mapsTo {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    (e₀ : BEdge) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀)) :
    MapsTo (· + t₀) (Ioo 0 ((G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inr true)))
      (Ioo 0 (G.edgeLen e₀)) := by
  rw [subdivideEdge_edgeLen_inr_true]
  exact fun s hs ↦ ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩

private noncomputable def splitEdgeH1Left {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    (e₀ : BEdge) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀)) (u : G.EdgeH1 e₀) :
    (G.subdivideEdge e₀ t₀ ht₀).EdgeH1 (.inr false) :=
  TauCeti.W1p.restrictL (subdivideEdge_left_subset e₀ ht₀) u

private noncomputable def splitEdgeH1Right {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    (e₀ : BEdge) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀)) (u : G.EdgeH1 e₀) :
    (G.subdivideEdge e₀ t₀ ht₀).EdgeH1 (.inr true) :=
  TauCeti.W1p.translate (subdivideEdge_right_mapsTo e₀ ht₀) u

private lemma splitEdgeH1Left_rep {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    (e₀ : BEdge) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀)) (u : G.EdgeH1 e₀)
    (s : ℝ) (hs : s ∈ Icc 0 ((G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inr false))) :
    (G.subdivideEdge e₀ t₀ ht₀).edgeH1RepMap (.inr false) (splitEdgeH1Left e₀ ht₀ u) ⟨s, hs⟩ =
      G.edgeH1RepMap e₀ u ⟨s, hs.1, hs.2.trans ht₀.2.le⟩ := by
  let wMap : C(Icc 0 ((G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inr false)), ℝ) :=
    ⟨fun t ↦ G.edgeH1RepMap e₀ u ⟨t.1, t.2.1, t.2.2.trans ht₀.2.le⟩,
      (G.edgeH1RepMap e₀ u).continuous.comp
        (continuous_subtype_val.subtype_mk fun t ↦ ⟨t.2.1, t.2.2.trans ht₀.2.le⟩)⟩
  have hw : (G.subdivideEdge e₀ t₀ ht₀).edgeH1RepMap (.inr false) (splitEdgeH1Left e₀ ht₀ u) =
      wMap := by
    rw [edgeH1RepMap_def, TauCeti.W1p.intervalRepresentativeL_eq_iff]
    have hvalL : TauCeti.W1p.value (splitEdgeH1Left e₀ ht₀ u) =ᵐ[
        volume.restrict (Ioo 0 ((G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inr false)))]
        TauCeti.W1p.value u :=
      TauCeti.W1p.value_restrictL_ae (subdivideEdge_left_subset e₀ ht₀) u
    filter_upwards [hvalL,
      ae_restrict_of_ae_restrict_of_subset (subdivideEdge_left_subset e₀ ht₀)
        (TauCeti.W1p.value_ae_eq_intervalRepresentativeL (G.edgeLen_pos e₀) u),
      ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 htmem
    have htIcc : t ∈ Icc 0 ((G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inr false)) :=
      Ioo_subset_Icc_self htmem
    have h1 : projIcc 0 ((G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inr false))
        ((G.subdivideEdge e₀ t₀ ht₀).edgeLen_nonneg (.inr false)) t = ⟨t, htIcc⟩ :=
      projIcc_of_mem _ htIcc
    have h2 : projIcc 0 (G.edgeLen e₀) (G.edgeLen_nonneg e₀) t =
        ⟨t, ⟨htIcc.1, htIcc.2.trans ht₀.2.le⟩⟩ :=
      projIcc_of_mem _ ⟨htIcc.1, htIcc.2.trans ht₀.2.le⟩
    rw [ht1, ht2, h1, h2]; rfl
  exact congrArg
    (fun g : C(Icc 0 ((G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inr false)), ℝ) ↦ g ⟨s, hs⟩) hw

private lemma splitEdgeH1Right_rep {V BEdge : Type*} {G : MetricGraph V BEdge Empty}
    (e₀ : BEdge) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀)) (u : G.EdgeH1 e₀)
    (s : ℝ) (hs : s ∈ Icc 0 ((G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inr true))) :
    (G.subdivideEdge e₀ t₀ ht₀).edgeH1RepMap (.inr true) (splitEdgeH1Right e₀ ht₀ u) ⟨s, hs⟩ =
      G.edgeH1RepMap e₀ u ⟨s + t₀, by linarith [ht₀.1, hs.1],
        by have h2 := hs.2; rw [subdivideEdge_edgeLen_inr_true] at h2; linarith⟩ := by
  have hlenR : 0 < G.edgeLen e₀ - t₀ := sub_pos.mpr ht₀.2
  have hmaps : ∀ t ∈ Icc 0 ((G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inr true)),
      t + t₀ ∈ Icc 0 (G.edgeLen e₀) := fun t ht ↦ by
    have h2 := ht.2; rw [subdivideEdge_edgeLen_inr_true] at h2
    exact ⟨by linarith [ht₀.1, ht.1], by linarith⟩
  let wMap : C(Icc 0 ((G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inr true)), ℝ) :=
    ⟨fun t ↦ G.edgeH1RepMap e₀ u ⟨t.1 + t₀, hmaps t.1 t.2⟩,
      (G.edgeH1RepMap e₀ u).continuous.comp
        ((continuous_subtype_val.add continuous_const).subtype_mk fun t ↦ hmaps t.1 t.2)⟩
  have hw : (G.subdivideEdge e₀ t₀ ht₀).edgeH1RepMap (.inr true) (splitEdgeH1Right e₀ ht₀ u) =
      wMap := by
    rw [edgeH1RepMap_def, TauCeti.W1p.intervalRepresentativeL_eq_iff]
    have hmp : MeasurePreserving (· + t₀)
        (volume.restrict (Ioo 0 ((G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inr true))))
        (volume.restrict (Ioo t₀ (G.edgeLen e₀))) := by
      rw [subdivideEdge_edgeLen_inr_true]; exact mp_add_right_Ioo t₀ (G.edgeLen e₀)
    have hae := hmp.quasiMeasurePreserving.ae
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left ht₀.1.le)
        (TauCeti.W1p.value_ae_eq_intervalRepresentativeL (G.edgeLen_pos e₀) u))
    have hvalR : TauCeti.W1p.value (splitEdgeH1Right e₀ ht₀ u) =ᵐ[
        volume.restrict (Ioo 0 ((G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inr true)))]
        fun x ↦ TauCeti.W1p.value u (x + t₀) :=
      TauCeti.W1p.value_translate_ae (subdivideEdge_right_mapsTo e₀ ht₀) u
    filter_upwards [hvalR, hae, ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 htmem
    have htIcc : t ∈ Icc 0 ((G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inr true)) :=
      Ioo_subset_Icc_self htmem
    have h1 : projIcc 0 ((G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inr true))
        ((G.subdivideEdge e₀ t₀ ht₀).edgeLen_nonneg (.inr true)) t = ⟨t, htIcc⟩ :=
      projIcc_of_mem _ htIcc
    have h2 : projIcc 0 (G.edgeLen e₀) (G.edgeLen_nonneg e₀) (t + t₀) =
        ⟨t + t₀, hmaps t htIcc⟩ :=
      projIcc_of_mem _ (hmaps t htIcc)
    rw [ht1, ht2, h1, h2]; rfl
  exact congrArg
    (fun g : C(Icc 0 ((G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inr true)), ℝ) ↦ g ⟨s, hs⟩) hw

private noncomputable def transportSubdivideInl {V BEdge : Type*} {e₀ : BEdge}
    {Gs : MetricGraph (Option V) (SubdivideEdgeIdx e₀) Empty}
    {G : MetricGraph V BEdge Empty} (hlen : ∀ x, Gs.edgeLen (.inl x) = G.edgeLen x.1)
    (x : {e : BEdge // e ≠ e₀}) (u : Gs.EdgeH1 (.inl x)) : G.EdgeH1 x.1 :=
  transportEdgeH1 (G₁ := Gs) (G₂ := G) (.inl x) x.1 (hlen x).symm false u

private lemma transportSubdivideInl_value_ae {V BEdge : Type*} {e₀ : BEdge}
    {Gs : MetricGraph (Option V) (SubdivideEdgeIdx e₀) Empty}
    {G : MetricGraph V BEdge Empty} (hlen : ∀ x, Gs.edgeLen (.inl x) = G.edgeLen x.1)
    (x : {e : BEdge // e ≠ e₀}) (u : Gs.EdgeH1 (.inl x)) :
    TauCeti.W1p.value (transportSubdivideInl hlen x u) =ᵐ[
      volume.restrict (Ioo 0 (G.edgeLen x.1))]
      fun t ↦ TauCeti.W1p.value u (edgeCoordMap (Gs.edgeLen (.inl x)) false t) :=
  TauCeti.W1p.value_compAffineIsometryEquivL_ae
    (U := ⟨Ioo 0 (G.edgeLen x.1), isOpen_Ioo⟩)
    (V := ⟨Ioo 0 (Gs.edgeLen (.inl x)), isOpen_Ioo⟩)
    (edgeCoordMap (Gs.edgeLen (.inl x)) false) (edgeCoordMap_preimage (hlen x).symm false) u

private lemma transportSubdivideInl_gradient_ae {V BEdge : Type*} {e₀ : BEdge}
    {Gs : MetricGraph (Option V) (SubdivideEdgeIdx e₀) Empty}
    {G : MetricGraph V BEdge Empty} (hlen : ∀ x, Gs.edgeLen (.inl x) = G.edgeLen x.1)
    (x : {e : BEdge // e ≠ e₀}) (u : Gs.EdgeH1 (.inl x)) :
    TauCeti.W1p.gradient (transportSubdivideInl hlen x u) =ᵐ[
      volume.restrict (Ioo 0 (G.edgeLen x.1))]
      fun t ↦ (edgeCoordMap (Gs.edgeLen (.inl x)) false).linearIsometryEquiv.symm
        (TauCeti.W1p.gradient u (edgeCoordMap (Gs.edgeLen (.inl x)) false t)) :=
  TauCeti.W1p.gradient_compAffineIsometryEquivL_ae
    (U := ⟨Ioo 0 (G.edgeLen x.1), isOpen_Ioo⟩)
    (V := ⟨Ioo 0 (Gs.edgeLen (.inl x)), isOpen_Ioo⟩)
    (edgeCoordMap (Gs.edgeLen (.inl x)) false) (edgeCoordMap_preimage (hlen x).symm false) u

private noncomputable def transportFromSubdivideInl {V BEdge : Type*} {e₀ : BEdge}
    {G : MetricGraph V BEdge Empty}
    {Gs : MetricGraph (Option V) (SubdivideEdgeIdx e₀) Empty}
    (hlen : ∀ x, Gs.edgeLen (.inl x) = G.edgeLen x.1)
    (x : {e : BEdge // e ≠ e₀}) (u : G.EdgeH1 x.1) : Gs.EdgeH1 (.inl x) :=
  transportEdgeH1 (G₁ := G) (G₂ := Gs) x.1 (.inl x) (hlen x) false u

private noncomputable def subdivideEdgeToH1Fun {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀))
    (w : (G.subdivideEdge e₀ t₀ ht₀).FormDomain ∅) (e : BEdge) : G.EdgeH1 e := by
  classical
  exact if he : e = e₀ then
    transportEdgeH1 e₀ e (congrArg G.edgeLen he) false (glueEdgeH1 w)
  else
    transportSubdivideInl (subdivideEdge_edgeLen_inl G e₀ t₀ ht₀) ⟨e, he⟩ (w.1 (.inl ⟨e, he⟩))

private noncomputable def subdivideEdgeFromH1Fun {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀))
    (u : G.FormDomain ∅) : ∀ e' : SubdivideEdgeIdx e₀, (G.subdivideEdge e₀ t₀ ht₀).EdgeH1 e'
  | .inl e => transportFromSubdivideInl (subdivideEdge_edgeLen_inl G e₀ t₀ ht₀) e (u.1 e.1)
  | .inr false => splitEdgeH1Left e₀ ht₀ (u.1 e₀)
  | .inr true => splitEdgeH1Right e₀ ht₀ (u.1 e₀)

private noncomputable def subdivideEdgeToFormDomain {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀))
    (w : (G.subdivideEdge e₀ t₀ ht₀).FormDomain ∅) : G.FormDomain ∅ :=
  ⟨WithLp.toLp 2 (subdivideEdgeToH1Fun G e₀ t₀ ht₀ w), by
    classical
    rw [mem_formDomainSubmodule_iff]
    refine ⟨fun v h₁ h₂ ↦ ?_, fun _ hv ↦ hv.elim⟩
    have htr (h : G.IncidHalfEdge v) :
        G.halfEdgeTraceL h (WithLp.toLp 2 (subdivideEdgeToH1Fun G e₀ t₀ ht₀ w)) =
          FormDomain.vertexVal w (some v) := by
      cases h with
      | outEdge e he =>
        rw [halfEdgeTraceL_outEdge]; simp only [subdivideEdgeToH1Fun]
        by_cases he0 : e = e₀
        · subst he0; simp only [↓reduceDIte]; rw [transportEdgeH1_rep, glueEdgeH1_rep]
          simp [edgeCoordMap_apply_false, gluedEdgeFun, ht₀.1.le, FormDomain.edgeRep_at_zero, he]
        · rw [dite_eq_right he0]; dsimp only [transportSubdivideInl]; rw [transportEdgeH1_rep]
          have h1 := FormDomain.edgeRep_at_zero w (.inl ⟨e, he0⟩)
          rw [FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply, subdivideEdge_src_inl, he] at h1
          simpa [edgeCoordMap_apply_false, projIcc_left (G.edgeLen_nonneg e)] using h1
      | inEdge e he =>
        rw [halfEdgeTraceL_inEdge]; simp only [subdivideEdgeToH1Fun]
        by_cases he0 : e = e₀
        · subst he0; simp only [↓reduceDIte]; rw [transportEdgeH1_rep, glueEdgeH1_rep]
          simp only [edgeCoordMap_apply_false, gluedEdgeFun, not_le.mpr ht₀.2, ↓reduceIte]
          have h1 := FormDomain.edgeRep_at_edgeLen w (.inr true)
          rwa [subdivideEdge_edgeLen_inr_true, subdivideEdge_tgt_inr_true, he] at h1
        · rw [dite_eq_right he0]; dsimp only [transportSubdivideInl]; rw [transportEdgeH1_rep]
          have h1 := FormDomain.edgeRep_at_edgeLen w (.inl ⟨e, he0⟩)
          rw [FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply, subdivideEdge_tgt_inl, he] at h1
          simpa [edgeCoordMap_apply_false, subdivideEdge_edgeLen_inl,
            projIcc_right (G.edgeLen_nonneg e)] using h1
      | ray r _ => exact r.elim
    rw [htr h₁, htr h₂]⟩

private noncomputable def subdivideEdgeFromFormDomain {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀))
    (u : G.FormDomain ∅) : (G.subdivideEdge e₀ t₀ ht₀).FormDomain ∅ :=
  ⟨WithLp.toLp 2 (subdivideEdgeFromH1Fun G e₀ t₀ ht₀ u), by
    rw [mem_formDomainSubmodule_iff]
    refine ⟨fun x h₁ h₂ ↦ ?_, fun _ hv ↦ hv.elim⟩
    have htr : ∀ (y : Option V) (h : (G.subdivideEdge e₀ t₀ ht₀).IncidHalfEdge y),
        (G.subdivideEdge e₀ t₀ ht₀).halfEdgeTraceL h
          (WithLp.toLp 2 (subdivideEdgeFromH1Fun G e₀ t₀ ht₀ u)) =
        (match y with
          | none => FormDomain.edgeRep u e₀ t₀
          | some v => FormDomain.vertexVal u v) := by
      intro y h; cases h with
      | outEdge e' he' =>
        rw [halfEdgeTraceL_outEdge]; simp only [subdivideEdgeFromH1Fun]
        rcases e' with e | (false | true)
        · rw [subdivideEdge_src_inl] at he'; subst he'
          dsimp only [transportFromSubdivideInl]; rw [transportEdgeH1_rep]
          simpa [edgeCoordMap_apply_false, FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply,
            projIcc_left (G.edgeLen_nonneg e.1)] using FormDomain.edgeRep_at_zero u e.1
        · rw [subdivideEdge_src_inr_false] at he'; subst he'; rw [splitEdgeH1Left_rep]
          simpa [FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply,
            projIcc_left (G.edgeLen_nonneg e₀)] using FormDomain.edgeRep_at_zero u e₀
        · rw [subdivideEdge_src_inr_true] at he'; subst he'; rw [splitEdgeH1Right_rep]
          simp [FormDomain.edgeRep_def, projIcc_of_mem (G.edgeLen_nonneg e₀) ⟨ht₀.1.le, ht₀.2.le⟩]
      | inEdge e' he' =>
        rw [halfEdgeTraceL_inEdge]; simp only [subdivideEdgeFromH1Fun]
        rcases e' with e | (false | true)
        · rw [subdivideEdge_tgt_inl] at he'; subst he'
          dsimp only [transportFromSubdivideInl]; rw [transportEdgeH1_rep]
          simpa [edgeCoordMap_apply_false, FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply,
            projIcc_right (G.edgeLen_nonneg e.1)] using FormDomain.edgeRep_at_edgeLen u e.1
        · rw [subdivideEdge_tgt_inr_false] at he'; subst he'; rw [splitEdgeH1Left_rep]
          simp [FormDomain.edgeRep_def, projIcc_of_mem (G.edgeLen_nonneg e₀) ⟨ht₀.1.le, ht₀.2.le⟩]
        · rw [subdivideEdge_tgt_inr_true] at he'; subst he'; rw [splitEdgeH1Right_rep]
          have hsum : (G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inr true) + t₀ = G.edgeLen e₀ :=
            sub_add_cancel _ _
          simpa [hsum, FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply,
            projIcc_right (G.edgeLen_nonneg e₀)] using FormDomain.edgeRep_at_edgeLen u e₀
      | ray r _ => exact r.elim
    cases x <;> rw [htr _ h₁, htr _ h₂]⟩

private lemma subdivideEdge_left_inv {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀))
    (w : (G.subdivideEdge e₀ t₀ ht₀).FormDomain ∅) :
    subdivideEdgeFromFormDomain G e₀ t₀ ht₀ (subdivideEdgeToFormDomain G e₀ t₀ ht₀ w) = w := by
  classical
  refine Subtype.ext (PiLp.ext fun e' ↦ ?_)
  rcases e' with e | (false | true)
  · simp only [subdivideEdgeFromFormDomain, subdivideEdgeToFormDomain, subdivideEdgeFromH1Fun,
      subdivideEdgeToH1Fun, WithLp.ofLp_toLp, dite_eq_right e.2]
    dsimp only [transportSubdivideInl, transportFromSubdivideInl]
    convert transportEdgeH1_roundtrip (.inl e) e.1
      (subdivideEdge_edgeLen_inl G e₀ t₀ ht₀ e).symm (w.1 (.inl e))
  · refine edgeH1_ext ?_
    simp only [subdivideEdgeFromFormDomain, subdivideEdgeToFormDomain, subdivideEdgeFromH1Fun,
      subdivideEdgeToH1Fun, WithLp.ofLp_toLp, ↓reduceDIte]
    have hsub := subdivideEdge_left_subset e₀ ht₀
    have hval1 : TauCeti.W1p.value (splitEdgeH1Left e₀ ht₀
        (transportEdgeH1 e₀ e₀ rfl false (glueEdgeH1 w))) =ᵐ[
        volume.restrict (Ioo 0 ((G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inr false)))]
        TauCeti.W1p.value (transportEdgeH1 e₀ e₀ rfl false (glueEdgeH1 w)) :=
      TauCeti.W1p.value_restrictL_ae hsub _
    have hval2 : TauCeti.W1p.value (transportEdgeH1 e₀ e₀ rfl false (glueEdgeH1 w)) =ᵐ[
        volume.restrict (Ioo 0 (G.edgeLen e₀))] TauCeti.W1p.value (glueEdgeH1 w) :=
      TauCeti.W1p.value_compAffineIsometryEquivL_ae
        (U := ⟨Ioo 0 (G.edgeLen e₀), isOpen_Ioo⟩) (V := ⟨Ioo 0 (G.edgeLen e₀), isOpen_Ioo⟩)
        (edgeCoordMap (G.edgeLen e₀) false) (edgeCoordMap_preimage rfl false) _
    filter_upwards [hval1, ae_restrict_of_ae_restrict_of_subset hsub hval2,
      ae_restrict_of_ae_restrict_of_subset hsub (gluedEdgeFun_memLp w).coeFn_toLp,
      FormDomain.toL2_ae_eq_edgeRep w (.inr false),
      ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hx3 hx4 hxmem
    rw [hx1, hx2]; dsimp only [glueEdgeH1]; rw [TauCeti.W1p.value_mk, hx3]
    have hle : x ≤ t₀ := by
      have h2 := hxmem.2; rw [subdivideEdge_edgeLen_inr_false] at h2; exact h2.le
    simp only [gluedEdgeFun, hle, ↓reduceIte]
    rw [FormDomain.toL2_apply] at hx4; exact hx4.symm
  · refine edgeH1_ext ?_
    simp only [subdivideEdgeFromFormDomain, subdivideEdgeToFormDomain, subdivideEdgeFromH1Fun,
      subdivideEdgeToH1Fun, WithLp.ofLp_toLp, ↓reduceDIte]
    have hmp : MeasurePreserving (· + t₀)
        (volume.restrict (Ioo 0 ((G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inr true))))
        (volume.restrict (Ioo t₀ (G.edgeLen e₀))) := by
      rw [subdivideEdge_edgeLen_inr_true]; exact mp_add_right_Ioo t₀ (G.edgeLen e₀)
    have hval1 : TauCeti.W1p.value (splitEdgeH1Right e₀ ht₀
        (transportEdgeH1 e₀ e₀ rfl false (glueEdgeH1 w))) =ᵐ[
        volume.restrict (Ioo 0 ((G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inr true)))]
        fun x ↦ TauCeti.W1p.value (transportEdgeH1 e₀ e₀ rfl false (glueEdgeH1 w)) (x + t₀) :=
      TauCeti.W1p.value_translate_ae (subdivideEdge_right_mapsTo e₀ ht₀) _
    have hval2 : TauCeti.W1p.value (transportEdgeH1 e₀ e₀ rfl false (glueEdgeH1 w)) =ᵐ[
        volume.restrict (Ioo 0 (G.edgeLen e₀))] TauCeti.W1p.value (glueEdgeH1 w) :=
      TauCeti.W1p.value_compAffineIsometryEquivL_ae
        (U := ⟨Ioo 0 (G.edgeLen e₀), isOpen_Ioo⟩) (V := ⟨Ioo 0 (G.edgeLen e₀), isOpen_Ioo⟩)
        (edgeCoordMap (G.edgeLen e₀) false) (edgeCoordMap_preimage rfl false) _
    filter_upwards [hval1,
      hmp.quasiMeasurePreserving.ae
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left ht₀.1.le) hval2),
      hmp.quasiMeasurePreserving.ae
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left ht₀.1.le)
          (gluedEdgeFun_memLp w).coeFn_toLp),
      FormDomain.toL2_ae_eq_edgeRep w (.inr true),
      ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hx3 hx4 hxmem
    rw [hx1, hx2]; dsimp only [glueEdgeH1]; rw [TauCeti.W1p.value_mk, hx3]
    have hgt : ¬ x + t₀ ≤ t₀ := by linarith [hxmem.1]
    simp only [gluedEdgeFun, hgt, ↓reduceIte, add_sub_cancel_right]
    rw [FormDomain.toL2_apply] at hx4; exact hx4.symm

private lemma subdivideEdge_right_inv {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀))
    (u : G.FormDomain ∅) :
    subdivideEdgeToFormDomain G e₀ t₀ ht₀ (subdivideEdgeFromFormDomain G e₀ t₀ ht₀ u) = u := by
  classical
  refine Subtype.ext (PiLp.ext fun e ↦ ?_)
  simp only [subdivideEdgeToFormDomain, subdivideEdgeFromFormDomain, subdivideEdgeToH1Fun,
    WithLp.ofLp_toLp]
  by_cases he : e = e₀
  · subst he; simp only [↓reduceDIte]; refine edgeH1_ext ?_
    let w := subdivideEdgeFromFormDomain G e t₀ ht₀ u
    have hval : TauCeti.W1p.value (transportEdgeH1 e e rfl false (glueEdgeH1 w)) =ᵐ[
        volume.restrict (Ioo 0 (G.edgeLen e))] TauCeti.W1p.value (glueEdgeH1 w) :=
      TauCeti.W1p.value_compAffineIsometryEquivL_ae
        (U := ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩) (V := ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩)
        (edgeCoordMap (G.edgeLen e) false) (edgeCoordMap_preimage rfl false) _
    filter_upwards [hval, (gluedEdgeFun_memLp w).coeFn_toLp,
      FormDomain.toL2_ae_eq_edgeRep u e,
      ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hx3 hxmem
    change TauCeti.W1p.value (transportEdgeH1 e e rfl false (glueEdgeH1 w)) x = _
    rw [hx1]; dsimp only [glueEdgeH1]; rw [TauCeti.W1p.value_mk, hx2]
    rw [FormDomain.toL2_apply] at hx3; rw [hx3]; dsimp only [gluedEdgeFun]
    split_ifs with hle
    · rw [FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply]
      dsimp only [w, subdivideEdgeFromFormDomain, subdivideEdgeFromH1Fun, WithLp.ofLp_toLp]
      rw [splitEdgeH1Left_rep]
      simp [projIcc_of_mem ht₀.1.le (⟨hxmem.1.le, hle⟩ :
        x ∈ Icc 0 ((G.subdivideEdge e t₀ ht₀).edgeLen (.inr false))),
        FormDomain.edgeRep_def, projIcc_of_mem (G.edgeLen_nonneg e) (Ioo_subset_Icc_self hxmem)]
    · rw [FormDomain.edgeRep_def, FormDomain.edgeRepMap_apply]
      dsimp only [w, subdivideEdgeFromFormDomain, subdivideEdgeFromH1Fun, WithLp.ofLp_toLp]
      rw [splitEdgeH1Right_rep]
      have hxR : x - t₀ ∈ Icc 0 ((G.subdivideEdge e t₀ ht₀).edgeLen (.inr true)) := by
        rw [subdivideEdge_edgeLen_inr_true]
        exact ⟨by linarith [not_le.mp hle], by linarith [hxmem.2]⟩
      simp [projIcc_of_mem (sub_pos.mpr ht₀.2).le hxR,
        FormDomain.edgeRep_def, projIcc_of_mem (G.edgeLen_nonneg e) (Ioo_subset_Icc_self hxmem)]
  · rw [dite_eq_right he]
    dsimp only [subdivideEdgeFromH1Fun, transportSubdivideInl, transportFromSubdivideInl]
    convert transportEdgeH1_roundtrip e (.inl ⟨e, he⟩)
      (subdivideEdge_edgeLen_inl G e₀ t₀ ht₀ ⟨e, he⟩) (u.1 e)

/-- Linear equivalence `(G.subdivideEdge e₀ t₀ ht₀).FormDomain ∅ ≃ₗ[ℝ] G.FormDomain ∅`
identifying $H^1(\tilde{\Gamma})$ with $H^1(\Gamma)$ by gluing the two $H^1$ edge pieces meeting
at the inserted degree-2 vertex `none`. -/
noncomputable def subdivideEdgeFormDomainEquiv {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (e₀ : BEdge) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀)) :
    (G.subdivideEdge e₀ t₀ ht₀).FormDomain ∅ ≃ₗ[ℝ] G.FormDomain ∅ where
  toFun := subdivideEdgeToFormDomain G e₀ t₀ ht₀
  invFun := subdivideEdgeFromFormDomain G e₀ t₀ ht₀
  map_add' w₁ w₂ := Subtype.ext (PiLp.ext fun e ↦ by
    classical
    simp only [subdivideEdgeToFormDomain, Submodule.coe_add, PiLp.add_apply, WithLp.ofLp_toLp,
      subdivideEdgeToH1Fun]
    by_cases he : e = e₀
    · subst he; simp only [↓reduceDIte]; refine edgeH1_ext ?_
      have hval : ∀ w : (G.subdivideEdge e t₀ ht₀).FormDomain ∅,
          TauCeti.W1p.value (transportEdgeH1 e e rfl false (glueEdgeH1 w)) =ᵐ[
          volume.restrict (Ioo 0 (G.edgeLen e))] TauCeti.W1p.value (glueEdgeH1 w) := fun w ↦
        TauCeti.W1p.value_compAffineIsometryEquivL_ae
          (U := ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩) (V := ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩)
          (edgeCoordMap (G.edgeLen e) false) (edgeCoordMap_preimage rfl false) _
      filter_upwards [hval (w₁ + w₂), hval w₁, hval w₂,
        TauCeti.W1p.value_add_ae (transportEdgeH1 e e rfl false (glueEdgeH1 w₁))
          (transportEdgeH1 e e rfl false (glueEdgeH1 w₂)),
        (gluedEdgeFun_memLp (w₁ + w₂)).coeFn_toLp,
        (gluedEdgeFun_memLp w₁).coeFn_toLp, (gluedEdgeFun_memLp w₂).coeFn_toLp]
        with x hv12 hv1 hv2 hadd h12 h1 h2
      rw [hv12, hadd, Pi.add_apply, hv1, hv2]; dsimp only [glueEdgeH1]
      rw [TauCeti.W1p.value_mk, TauCeti.W1p.value_mk, TauCeti.W1p.value_mk, h12, h1, h2]
      dsimp only [gluedEdgeFun]; split_ifs <;> simp
    · simp only [dite_eq_right he]; dsimp only [transportSubdivideInl]; exact map_add _ _ _)
  map_smul' c w := Subtype.ext (PiLp.ext fun e ↦ by
    classical
    simp only [subdivideEdgeToFormDomain, SetLike.val_smul, PiLp.smul_apply, WithLp.ofLp_toLp,
      subdivideEdgeToH1Fun, RingHom.id_apply]
    by_cases he : e = e₀
    · subst he; simp only [↓reduceDIte]; refine edgeH1_ext ?_
      have hval : ∀ w' : (G.subdivideEdge e t₀ ht₀).FormDomain ∅,
          TauCeti.W1p.value (transportEdgeH1 e e rfl false (glueEdgeH1 w')) =ᵐ[
          volume.restrict (Ioo 0 (G.edgeLen e))] TauCeti.W1p.value (glueEdgeH1 w') := fun w' ↦
        TauCeti.W1p.value_compAffineIsometryEquivL_ae
          (U := ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩) (V := ⟨Ioo 0 (G.edgeLen e), isOpen_Ioo⟩)
          (edgeCoordMap (G.edgeLen e) false) (edgeCoordMap_preimage rfl false) _
      filter_upwards [hval (c • w), hval w,
        TauCeti.W1p.value_smul_ae c (transportEdgeH1 e e rfl false (glueEdgeH1 w)),
        (gluedEdgeFun_memLp (c • w)).coeFn_toLp,
        (gluedEdgeFun_memLp w).coeFn_toLp] with x hvc hvw hsmul hc hw
      rw [hvc, hsmul, Pi.smul_apply, hvw]; dsimp only [glueEdgeH1]
      rw [TauCeti.W1p.value_mk, TauCeti.W1p.value_mk, hc, hw]
      dsimp only [gluedEdgeFun]; split_ifs <;> simp
    · simp only [dite_eq_right he]; dsimp only [transportSubdivideInl]; exact map_smul _ _ _)
  left_inv := subdivideEdge_left_inv G e₀ t₀ ht₀
  right_inv := subdivideEdge_right_inv G e₀ t₀ ht₀

private lemma setIntegral_Ioo_split {a b c : ℝ} (hab : a < b) (hbc : b < c)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo a c) volume) :
    ∫ x in Ioo a c, f x = (∫ x in Ioo a b, f x) + ∫ x in Ioo b c, f x := by
  have hii : IntervalIntegrable f volume a c :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (hab.trans hbc).le).2 hf
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hii.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc ⟨hab.le, hbc.le⟩)))
    (hii.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc ⟨hab.le, hbc.le⟩)))
  simpa only [intervalIntegral.integral_of_le (hab.trans hbc).le,
    intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hbc.le,
    integral_Ioc_eq_integral_Ioo] using hsplit.symm

private lemma subdivideEdge_sum_integral_eq {V BEdge : Type*} [Fintype BEdge] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (e₀ : BEdge)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀))
    (fG gG : BEdge → ℝ → ℝ) (fS gS : SubdivideEdgeIdx e₀ → ℝ → ℝ)
    (hint₀ : IntegrableOn (fun x ↦ fG e₀ x * gG e₀ x) (Ioo 0 (G.edgeLen e₀)) volume)
    (h_inl : ∀ x : {e : BEdge // e ≠ e₀},
      (fun t ↦ fG x.1 t * gG x.1 t) =ᵐ[volume.restrict (Ioo 0 (G.edgeLen x.1))]
        fun t ↦ fS (.inl x) t * gS (.inl x) t)
    (h_left : (fun t ↦ fG e₀ t * gG e₀ t) =ᵐ[volume.restrict (Ioo 0 t₀)]
      fun t ↦ fS (.inr false) t * gS (.inr false) t)
    (h_right : (fun s ↦ fG e₀ (s + t₀) * gG e₀ (s + t₀)) =ᵐ[
      volume.restrict (Ioo 0 (G.edgeLen e₀ - t₀))]
      fun s ↦ fS (.inr true) s * gS (.inr true) s) :
    (∑ e : BEdge, ∫ t in Ioo 0 (G.edgeLen e), fG e t * gG e t) =
      ∑ e' : {e : BEdge // e ≠ e₀} ⊕ Bool,
        ∫ t in Ioo 0 ((G.subdivideEdge e₀ t₀ ht₀).edgeLen e'), fS e' t * gS e' t := by
  rw [← (Equiv.sumCompl (· = e₀)).sum_comp, Fintype.sum_sum_type, Finset.univ_unique,
    Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [Finset.sum_singleton, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
  have hrest : ∑ x : {e : BEdge // e ≠ e₀}, ∫ t in Ioo 0 (G.edgeLen x.1), fG x.1 t * gG x.1 t =
      ∑ x : {e : BEdge // e ≠ e₀},
        ∫ t in Ioo 0 ((G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inl x)),
          fS (.inl x) t * gS (.inl x) t :=
    Finset.sum_congr rfl fun x _ ↦ integral_congr_ae (h_inl x)
  have he₀ : ∫ t in Ioo 0 (G.edgeLen e₀), fG e₀ t * gG e₀ t =
      (∫ t in Ioo 0 ((G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inr true)),
        fS (.inr true) t * gS (.inr true) t) +
      ∫ t in Ioo 0 ((G.subdivideEdge e₀ t₀ ht₀).edgeLen (.inr false)),
        fS (.inr false) t * gS (.inr false) t := by
    rw [setIntegral_Ioo_split ht₀.1 ht₀.2 hint₀, integral_congr_ae h_left,
      ← (mp_add_right_Ioo t₀ (G.edgeLen e₀)).integral_comp
        (Homeomorph.addRight t₀).measurableEmbedding (fun t ↦ fG e₀ t * gG e₀ t),
      integral_congr_ae h_right, add_comm]; rfl
  change (∫ t in Ioo 0 (G.edgeLen e₀), fG e₀ t * gG e₀ t) + _ = _
  rw [hrest, he₀]; ring

private lemma subdivideEdge_toL2_ae_inl {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀))
    (u : (G.subdivideEdge e₀ t₀ ht₀).FormDomain ∅) (x : {e : BEdge // e ≠ e₀}) :
    FormDomain.toL2 (subdivideEdgeFormDomainEquiv G e₀ t₀ ht₀ u) x.1 =ᵐ[
      volume.restrict (Ioo 0 (G.edgeLen x.1))]
      FormDomain.toL2 u (.inl x) := by
  filter_upwards [transportSubdivideInl_value_ae
    (subdivideEdge_edgeLen_inl G e₀ t₀ ht₀) x (u.1 (.inl x))] with t ht
  simp only [subdivideEdgeFormDomainEquiv, subdivideEdgeToFormDomain, subdivideEdgeToH1Fun,
    FormDomain.toL2_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right x.2]
  exact ht

private lemma subdivideEdge_toL2_ae_glued {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀))
    (u : (G.subdivideEdge e₀ t₀ ht₀).FormDomain ∅) :
    FormDomain.toL2 (subdivideEdgeFormDomainEquiv G e₀ t₀ ht₀ u) e₀ =ᵐ[
      volume.restrict (Ioo 0 (G.edgeLen e₀))]
      gluedEdgeFun u := by
  have hval : TauCeti.W1p.value (transportEdgeH1 e₀ e₀ rfl false (glueEdgeH1 u)) =ᵐ[
      volume.restrict (Ioo 0 (G.edgeLen e₀))] TauCeti.W1p.value (glueEdgeH1 u) :=
    TauCeti.W1p.value_compAffineIsometryEquivL_ae
      (U := ⟨Ioo 0 (G.edgeLen e₀), isOpen_Ioo⟩) (V := ⟨Ioo 0 (G.edgeLen e₀), isOpen_Ioo⟩)
      (edgeCoordMap (G.edgeLen e₀) false) (edgeCoordMap_preimage rfl false) _
  filter_upwards [hval, (gluedEdgeFun_memLp u).coeFn_toLp] with t hv ht
  simp only [subdivideEdgeFormDomainEquiv, subdivideEdgeToFormDomain, subdivideEdgeToH1Fun,
    FormDomain.toL2_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte]
  rw [hv]; simp only [glueEdgeH1, TauCeti.W1p.value_mk]; exact ht

private lemma subdivideEdge_toDerivL2_ae_inl {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀))
    (u : (G.subdivideEdge e₀ t₀ ht₀).FormDomain ∅) (x : {e : BEdge // e ≠ e₀}) :
    FormDomain.toDerivL2 (subdivideEdgeFormDomainEquiv G e₀ t₀ ht₀ u) x.1 =ᵐ[
      volume.restrict (Ioo 0 (G.edgeLen x.1))]
      FormDomain.toDerivL2 u (.inl x) := by
  filter_upwards [transportSubdivideInl_gradient_ae
    (subdivideEdge_edgeLen_inl G e₀ t₀ ht₀) x (u.1 (.inl x))] with t ht
  simp only [subdivideEdgeFormDomainEquiv, subdivideEdgeToFormDomain, subdivideEdgeToH1Fun,
    FormDomain.toDerivL2_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    dite_eq_right x.2]
  rw [ht]; rfl

private lemma subdivideEdge_toDerivL2_ae_glued {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀))
    (u : (G.subdivideEdge e₀ t₀ ht₀).FormDomain ∅) :
    FormDomain.toDerivL2 (subdivideEdgeFormDomainEquiv G e₀ t₀ ht₀ u) e₀ =ᵐ[
      volume.restrict (Ioo 0 (G.edgeLen e₀))]
      gluedEdgeDeriv u := by
  have hgrad : TauCeti.W1p.gradient (transportEdgeH1 e₀ e₀ rfl false (glueEdgeH1 u)) =ᵐ[
      volume.restrict (Ioo 0 (G.edgeLen e₀))]
      fun t ↦ (edgeCoordMap (G.edgeLen e₀) false).linearIsometryEquiv.symm
        (TauCeti.W1p.gradient (glueEdgeH1 u) (edgeCoordMap (G.edgeLen e₀) false t)) :=
    TauCeti.W1p.gradient_compAffineIsometryEquivL_ae
      (U := ⟨Ioo 0 (G.edgeLen e₀), isOpen_Ioo⟩) (V := ⟨Ioo 0 (G.edgeLen e₀), isOpen_Ioo⟩)
      (edgeCoordMap (G.edgeLen e₀) false) (edgeCoordMap_preimage rfl false) _
  filter_upwards [hgrad, (gluedEdgeDeriv_memLp u).coeFn_toLp] with t hg ht
  simp only [subdivideEdgeFormDomainEquiv, subdivideEdgeToFormDomain, subdivideEdgeToH1Fun,
    FormDomain.toDerivL2_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte]
  rw [hg]; simp only [edgeCoordMap, glueEdgeH1, TauCeti.W1p.gradient_mk]
  exact ht

private lemma subdivideEdge_toL2_ae_pieces {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀))
    (u : (G.subdivideEdge e₀ t₀ ht₀).FormDomain ∅) :
    ((fun t ↦ FormDomain.toL2 (subdivideEdgeFormDomainEquiv G e₀ t₀ ht₀ u) e₀ t) =ᵐ[
      volume.restrict (Ioo 0 t₀)] fun t ↦ FormDomain.toL2 u (.inr false) t) ∧
    ((fun s ↦ FormDomain.toL2 (subdivideEdgeFormDomainEquiv G e₀ t₀ ht₀ u) e₀ (s + t₀)) =ᵐ[
      volume.restrict (Ioo 0 (G.edgeLen e₀ - t₀))] fun s ↦ FormDomain.toL2 u (.inr true) s) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht₀.2.le)
        (subdivideEdge_toL2_ae_glued G e₀ t₀ ht₀ u),
      FormDomain.toL2_ae_eq_edgeRep u (.inr false),
      ae_restrict_mem measurableSet_Ioo] with t ht hr htmem
    rw [ht, hr]; simp [gluedEdgeFun, htmem.2.le]
  · have hmp := mp_add_right_Ioo t₀ (G.edgeLen e₀)
    filter_upwards [hmp.quasiMeasurePreserving.ae
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left ht₀.1.le)
          (subdivideEdge_toL2_ae_glued G e₀ t₀ ht₀ u)),
      FormDomain.toL2_ae_eq_edgeRep u (.inr true),
      ae_restrict_mem measurableSet_Ioo] with s hs hr hsmem
    have hgt : ¬ s + t₀ ≤ t₀ := by linarith [hsmem.1]
    rw [hs, hr]; simp [gluedEdgeFun, hgt]

private lemma subdivideEdge_toDerivL2_ae_pieces {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀))
    (u : (G.subdivideEdge e₀ t₀ ht₀).FormDomain ∅) :
    ((fun t ↦ FormDomain.toDerivL2 (subdivideEdgeFormDomainEquiv G e₀ t₀ ht₀ u) e₀ t) =ᵐ[
      volume.restrict (Ioo 0 t₀)] fun t ↦ FormDomain.toDerivL2 u (.inr false) t) ∧
    ((fun s ↦ FormDomain.toDerivL2 (subdivideEdgeFormDomainEquiv G e₀ t₀ ht₀ u) e₀ (s + t₀)) =ᵐ[
      volume.restrict (Ioo 0 (G.edgeLen e₀ - t₀))]
      fun s ↦ FormDomain.toDerivL2 u (.inr true) s) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht₀.2.le)
        (subdivideEdge_toDerivL2_ae_glued G e₀ t₀ ht₀ u),
      ae_restrict_mem measurableSet_Ioo] with t ht htmem
    rw [ht]; simp [gluedEdgeDeriv, htmem.2.le]
  · have hmp := mp_add_right_Ioo t₀ (G.edgeLen e₀)
    filter_upwards [hmp.quasiMeasurePreserving.ae
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left ht₀.1.le)
          (subdivideEdge_toDerivL2_ae_glued G e₀ t₀ ht₀ u)),
      ae_restrict_mem measurableSet_Ioo] with s hs hsmem
    have hgt : ¬ s + t₀ ≤ t₀ := by linarith [hsmem.1]
    rw [hs]; simp [gluedEdgeDeriv, hgt]

private lemma subdivideEdge_inner_toL2_eq {V BEdge : Type*} [Fintype BEdge] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀))
    (u w : (G.subdivideEdge e₀ t₀ ht₀).FormDomain ∅) :
    ⟪FormDomain.toL2 (subdivideEdgeFormDomainEquiv G e₀ t₀ ht₀ u),
        FormDomain.toL2 (subdivideEdgeFormDomainEquiv G e₀ t₀ ht₀ w)⟫_ℝ =
      ⟪FormDomain.toL2 u, FormDomain.toL2 w⟫_ℝ := by
  let e := subdivideEdgeFormDomainEquiv G e₀ t₀ ht₀
  rw [G.inner_graphL2_eq_sum, (G.subdivideEdge e₀ t₀ ht₀).inner_graphL2_eq_sum]
  exact subdivideEdge_sum_integral_eq G e₀ t₀ ht₀
    (fun r t ↦ FormDomain.toL2 (e u) r t) (fun r t ↦ FormDomain.toL2 (e w) r t)
    (fun r t ↦ FormDomain.toL2 u r t) (fun r t ↦ FormDomain.toL2 w r t)
    ((Lp.memLp (FormDomain.toL2 (e u) e₀)).integrable_mul (Lp.memLp (FormDomain.toL2 (e w) e₀)))
    (fun x ↦ (subdivideEdge_toL2_ae_inl G e₀ t₀ ht₀ u x).mul
      (subdivideEdge_toL2_ae_inl G e₀ t₀ ht₀ w x))
    ((subdivideEdge_toL2_ae_pieces G e₀ t₀ ht₀ u).1.mul
      (subdivideEdge_toL2_ae_pieces G e₀ t₀ ht₀ w).1)
    ((subdivideEdge_toL2_ae_pieces G e₀ t₀ ht₀ u).2.mul
      (subdivideEdge_toL2_ae_pieces G e₀ t₀ ht₀ w).2)

private lemma subdivideEdge_schrodingerForm_eq {V BEdge : Type*}
    [Finite V] [Fintype BEdge] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (e₀ : BEdge) (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀))
    (u w : (G.subdivideEdge e₀ t₀ ht₀).FormDomain ∅) :
    G.schrodingerForm ∅ 0 0 (subdivideEdgeFormDomainEquiv G e₀ t₀ ht₀ u)
        (subdivideEdgeFormDomainEquiv G e₀ t₀ ht₀ w) =
      (G.subdivideEdge e₀ t₀ ht₀).schrodingerForm ∅ 0 0 u w := by
  let _ := Fintype.ofFinite V
  let e := subdivideEdgeFormDomainEquiv G e₀ t₀ ht₀
  let Gs := G.subdivideEdge e₀ t₀ ht₀
  simp only [schrodingerForm_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  have hpot1 : ∑ r : BEdge, ∫ t in Ioo 0 (G.edgeLen r),
      ((0 : G.GraphL2) r : ℝ → ℝ) t * FormDomain.edgeRep (e u) r t *
        FormDomain.edgeRep (e w) r t = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hz : (fun t ↦ ((0 : G.GraphL2) r : ℝ → ℝ) t * FormDomain.edgeRep (e u) r t *
        FormDomain.edgeRep (e w) r t) =ᵐ[volume.restrict (Ioo 0 (G.edgeLen r))] fun _ ↦ 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen r)))] with t ht
      change ((0 : Lp ℝ 2 (volume.restrict (Ioo 0 (G.edgeLen r)))) : ℝ → ℝ) t * _ * _ = 0
      rw [ht, Pi.zero_apply, zero_mul, zero_mul]
    rw [integral_congr_ae hz, integral_zero]
  have hpot2 : ∑ r : SubdivideEdgeIdx e₀, ∫ t in Ioo 0 (Gs.edgeLen r),
      ((0 : Gs.GraphL2) r : ℝ → ℝ) t * FormDomain.edgeRep u r t *
        FormDomain.edgeRep w r t = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hz : (fun t ↦ ((0 : Gs.GraphL2) r : ℝ → ℝ) t * FormDomain.edgeRep u r t *
        FormDomain.edgeRep w r t) =ᵐ[volume.restrict (Ioo 0 (Gs.edgeLen r))] fun _ ↦ 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (Gs.edgeLen r)))] with t ht
      change ((0 : Lp ℝ 2 (volume.restrict (Ioo 0 (Gs.edgeLen r)))) : ℝ → ℝ) t * _ * _ = 0
      rw [ht, Pi.zero_apply, zero_mul, zero_mul]
    rw [integral_congr_ae hz, integral_zero]
  rw [hpot1, hpot2, add_zero, add_zero, G.inner_graphL2_eq_sum, Gs.inner_graphL2_eq_sum]
  exact subdivideEdge_sum_integral_eq G e₀ t₀ ht₀
    (fun r t ↦ FormDomain.toDerivL2 (e u) r t) (fun r t ↦ FormDomain.toDerivL2 (e w) r t)
    (fun r t ↦ FormDomain.toDerivL2 u r t) (fun r t ↦ FormDomain.toDerivL2 w r t)
    ((Lp.memLp (FormDomain.toDerivL2 (e u) e₀)).integrable_mul
      (Lp.memLp (FormDomain.toDerivL2 (e w) e₀)))
    (fun x ↦ (subdivideEdge_toDerivL2_ae_inl G e₀ t₀ ht₀ u x).mul
      (subdivideEdge_toDerivL2_ae_inl G e₀ t₀ ht₀ w x))
    ((subdivideEdge_toDerivL2_ae_pieces G e₀ t₀ ht₀ u).1.mul
      (subdivideEdge_toDerivL2_ae_pieces G e₀ t₀ ht₀ w).1)
    ((subdivideEdge_toDerivL2_ae_pieces G e₀ t₀ ht₀ u).2.mul
      (subdivideEdge_toDerivL2_ae_pieces G e₀ t₀ ht₀ w).2)

/-- **Theorem 4 (`\label{th:evals_cleaned}`, single-edge subdivision invariance)**:
inserting a degree-2 vertex at `t₀ ∈ (0, ℓ_{e₀})` along edge `e₀` preserves the Neumann–Kirchhoff
eigenvalues of `G`. -/
theorem isNKEigenvalue_subdivideEdge_iff {V BEdge : Type*} [Finite V] [Fintype BEdge]
    [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (e₀ : BEdge) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀)) (lam : ℝ) :
    IsNKEigenvalue (G.subdivideEdge e₀ t₀ ht₀) lam ↔ IsNKEigenvalue G lam :=
  isNKEigenvalue_iff_of_formEquiv (subdivideEdgeFormDomainEquiv G e₀ t₀ ht₀)
    (subdivideEdge_inner_toL2_eq G e₀ t₀ ht₀)
    (subdivideEdge_schrodingerForm_eq G e₀ t₀ ht₀) lam

/-- **Theorem 4 (`\label{th:evals_cleaned}`, Courant–Fischer eigenvalue invariance)**:
inserting a degree-2 vertex at `t₀ ∈ (0, ℓ_{e₀})` preserves every variational eigenvalue
`schrodingerEigval ∅ 0 0 k`. -/
theorem schrodingerEigval_subdivideEdge_eq {V BEdge : Type*} [Finite V] [Fintype BEdge]
    [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (e₀ : BEdge) (t₀ : ℝ)
    (ht₀ : t₀ ∈ Ioo 0 (G.edgeLen e₀)) (k : ℕ) :
    (G.subdivideEdge e₀ t₀ ht₀).schrodingerEigval ∅ 0 0 k = G.schrodingerEigval ∅ 0 0 k :=
  schrodingerEigval_eq_of_formEquiv (subdivideEdgeFormDomainEquiv G e₀ t₀ ht₀)
    (subdivideEdge_inner_toL2_eq G e₀ t₀ ht₀)
    (subdivideEdge_schrodingerForm_eq G e₀ t₀ ht₀) k

/-- Cleaned metric multigraph obtained from `G` by suppressing a degree-2 vertex `v` incident
solely to two distinct edges `e₁` (between `v₁` and `v`) and `e₂` (between `v` and `v₂`),
merging `e₁, e₂` into a single edge of length `G.edgeLen e₁ + G.edgeLen e₂`. -/
@[expose] def suppressDegreeTwoVertex {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (v v₁ v₂ : V) (hv₁ : v₁ ≠ v) (hv₂ : v₂ ≠ v)
    (e₁ e₂ : BEdge)
    (h_other : ∀ e : BEdge, e ≠ e₁ → e ≠ e₂ → G.src e ≠ v ∧ G.tgt e ≠ v) :
    MetricGraph {u : V // u ≠ v} ({e : BEdge // e ≠ e₁ ∧ e ≠ e₂} ⊕ Unit) Empty where
  src
    | .inl e => ⟨G.src e.1, (h_other e.1 e.2.1 e.2.2).1⟩
    | .inr () => ⟨v₁, hv₁⟩
  tgt
    | .inl e => ⟨G.tgt e.1, (h_other e.1 e.2.1 e.2.2).2⟩
    | .inr () => ⟨v₂, hv₂⟩
  edgeLenPos
    | .inl e => G.edgeLenPos e.1
    | .inr () => ⟨G.edgeLen e₁ + G.edgeLen e₂, add_pos (G.edgeLen_pos e₁) (G.edgeLen_pos e₂)⟩
  rayOrigin := Empty.elim

private noncomputable def suppressBEdgeEquiv {BEdge : Type*} (e₁ e₂ : BEdge) (he₁₂ : e₁ ≠ e₂) :
    BEdge ≃ SubdivideEdgeIdx (Sum.inr () : {e : BEdge // e ≠ e₁ ∧ e ≠ e₂} ⊕ Unit) :=
  let _ := Classical.decEq BEdge
  { toFun := fun e ↦ if he1 : e = e₁ then .inr false
      else if he2 : e = e₂ then .inr true
      else .inl ⟨.inl ⟨e, he1, he2⟩, by simp⟩
    invFun := fun
      | .inr false => e₁
      | .inr true => e₂
      | .inl ⟨.inl e, _⟩ => e.1
      | .inl ⟨.inr (), h⟩ => (h rfl).elim
    left_inv := fun e ↦ by
      by_cases he1 : e = e₁
      · simp [he1]
      · by_cases he2 : e = e₂
        · subst he2; simp [he₁₂.symm]
        · simp [he1, he2]
    right_inv := fun e' ↦ by
      rcases e' with ⟨e, hne⟩ | b
      · cases e with
        | inl e => simp [e.2.1, e.2.2]
        | inr u => exact (hne rfl).elim
      · cases b
        · simp
        · simp [he₁₂.symm] }

private lemma suppress_edgeLen_mem_Ioo {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (v v₁ v₂ : V) (hv₁ : v₁ ≠ v) (hv₂ : v₂ ≠ v)
    (e₁ e₂ : BEdge)
    (h_other : ∀ e : BEdge, e ≠ e₁ → e ≠ e₂ → G.src e ≠ v ∧ G.tgt e ≠ v) :
    G.edgeLen e₁ ∈
      Ioo 0 ((suppressDegreeTwoVertex G v v₁ v₂ hv₁ hv₂ e₁ e₂ h_other).edgeLen (.inr ())) :=
  ⟨G.edgeLen_pos e₁, lt_add_of_pos_right _ (G.edgeLen_pos e₂)⟩

private noncomputable def suppressDegreeTwoCombIso {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (v v₁ v₂ : V) (hv₁ : v₁ ≠ v) (hv₂ : v₂ ≠ v)
    (e₁ e₂ : BEdge) (he₁₂ : e₁ ≠ e₂)
    (hend₁ : s(G.src e₁, G.tgt e₁) = s(v₁, v))
    (hend₂ : s(G.src e₂, G.tgt e₂) = s(v, v₂))
    (h_other : ∀ e : BEdge, e ≠ e₁ → e ≠ e₂ → G.src e ≠ v ∧ G.tgt e ≠ v) :
    G.CombIso ((suppressDegreeTwoVertex G v v₁ v₂ hv₁ hv₂ e₁ e₂ h_other).subdivideEdge
      (.inr ()) (G.edgeLen e₁)
      (suppress_edgeLen_mem_Ioo G v v₁ v₂ hv₁ hv₂ e₁ e₂ h_other)) where
  vEquiv := by
    classical
    exact { toFun := fun u ↦ if hu : u = v then none else some ⟨u, hu⟩
            invFun := fun | none => v | some u => u.1
            left_inv := fun u ↦ by by_cases hu : u = v <;> simp [hu]
            right_inv := fun o ↦ by cases o with | none => simp | some u => simp [u.2] }
  bEdgeEquiv := suppressBEdgeEquiv e₁ e₂ he₁₂
  rayEquiv := Equiv.refl Empty
  edgeLen_eq e := by
    let _ := Classical.decEq BEdge
    have hb : suppressBEdgeEquiv e₁ e₂ he₁₂ e =
        if he1 : e = e₁ then .inr false
        else if he2 : e = e₂ then .inr true
        else .inl ⟨.inl ⟨e, he1, he2⟩, by simp⟩ := rfl
    change ((suppressDegreeTwoVertex G v v₁ v₂ hv₁ hv₂ e₁ e₂ h_other).subdivideEdge
      (.inr ()) (G.edgeLen e₁) _).edgeLen (suppressBEdgeEquiv e₁ e₂ he₁₂ e) = G.edgeLen e
    rw [hb]
    by_cases he1 : e = e₁
    · subst he1; rw [dite_eq_left rfl, subdivideEdge_edgeLen_inr_false]
    · by_cases he2 : e = e₂
      · subst he2
        rw [dite_eq_right he₁₂.symm, dite_eq_left rfl, subdivideEdge_edgeLen_inr_true]
        simp only [suppressDegreeTwoVertex, edgeLen_def, add_sub_cancel_left]
      · rw [dite_eq_right he1, dite_eq_right he2, subdivideEdge_edgeLen_inl]
        simp only [suppressDegreeTwoVertex, edgeLen_def]
  endpoints_eq e := by
    classical
    let _ := Classical.decEq BEdge
    have hb : suppressBEdgeEquiv e₁ e₂ he₁₂ e =
        if he1 : e = e₁ then .inr false
        else if he2 : e = e₂ then .inr true
        else .inl ⟨.inl ⟨e, he1, he2⟩, by simp⟩ := rfl
    change s(((suppressDegreeTwoVertex G v v₁ v₂ hv₁ hv₂ e₁ e₂ h_other).subdivideEdge
      (.inr ()) (G.edgeLen e₁) _).src (suppressBEdgeEquiv e₁ e₂ he₁₂ e),
      ((suppressDegreeTwoVertex G v v₁ v₂ hv₁ hv₂ e₁ e₂ h_other).subdivideEdge
        (.inr ()) (G.edgeLen e₁) _).tgt (suppressBEdgeEquiv e₁ e₂ he₁₂ e)) =
      s(if hu : G.src e = v then none else some ⟨G.src e, hu⟩,
        if hu : G.tgt e = v then none else some ⟨G.tgt e, hu⟩)
    rw [hb]
    by_cases he1 : e = e₁
    · subst he1
      rw [dite_eq_left rfl, subdivideEdge_src_inr_false, subdivideEdge_tgt_inr_false]
      simp only [suppressDegreeTwoVertex]
      have hmap := congrArg
        (Sym2.map fun u ↦
          if hu : u = v then (none : Option {u : V // u ≠ v}) else some ⟨u, hu⟩)
        hend₁
      simp only [Sym2.map_mk, hv₁, ↓reduceDIte] at hmap
      exact hmap.symm
    · by_cases he2 : e = e₂
      · subst he2
        rw [dite_eq_right he₁₂.symm, dite_eq_left rfl,
          subdivideEdge_src_inr_true, subdivideEdge_tgt_inr_true]
        simp only [suppressDegreeTwoVertex]
        have hmap := congrArg
          (Sym2.map fun u ↦
            if hu : u = v then (none : Option {u : V // u ≠ v}) else some ⟨u, hu⟩)
          hend₂
        simp only [Sym2.map_mk, hv₂, ↓reduceDIte] at hmap
        exact hmap.symm
      · rw [dite_eq_right he1, dite_eq_right he2,
          subdivideEdge_src_inl, subdivideEdge_tgt_inl]
        simp only [suppressDegreeTwoVertex]
        have hs := (h_other e he1 he2).1; have ht := (h_other e he1 he2).2; simp [hs, ht]
  rayOrigin_eq r := r.elim

theorem isNKEigenvalue_suppress_degree_two_iff {V BEdge : Type*} [Finite V] [Fintype BEdge]
    [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (v v₁ v₂ : V) (hv₁ : v₁ ≠ v) (hv₂ : v₂ ≠ v)
    (e₁ e₂ : BEdge) (he₁₂ : e₁ ≠ e₂)
    (hend₁ : s(G.src e₁, G.tgt e₁) = s(v₁, v))
    (hend₂ : s(G.src e₂, G.tgt e₂) = s(v, v₂))
    (h_other : ∀ e : BEdge, e ≠ e₁ → e ≠ e₂ → G.src e ≠ v ∧ G.tgt e ≠ v)
    (lam : ℝ) :
    IsNKEigenvalue (suppressDegreeTwoVertex G v v₁ v₂ hv₁ hv₂ e₁ e₂ h_other) lam ↔
      IsNKEigenvalue G lam :=
  (isNKEigenvalue_subdivideEdge_iff
    (suppressDegreeTwoVertex G v v₁ v₂ hv₁ hv₂ e₁ e₂ h_other) (.inr ()) (G.edgeLen e₁)
    (suppress_edgeLen_mem_Ioo G v v₁ v₂ hv₁ hv₂ e₁ e₂ h_other) lam).symm.trans
    (combIso_isNKEigenvalue_iff
      (suppressDegreeTwoCombIso G v v₁ v₂ hv₁ hv₂ e₁ e₂ he₁₂ hend₁ hend₂ h_other) lam).symm

/-- **Definition 1 & Theorem 4 (`\label{th:evals_cleaned}`, variational cleaning equality)**:
suppressing a degree-2 vertex preserves every variational eigenvalue `schrodingerEigval ∅ 0 0 k`. -/
theorem schrodingerEigval_suppress_degree_two_eq {V BEdge : Type*} [Finite V] [Fintype BEdge]
    [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (v v₁ v₂ : V) (hv₁ : v₁ ≠ v) (hv₂ : v₂ ≠ v)
    (e₁ e₂ : BEdge) (he₁₂ : e₁ ≠ e₂)
    (hend₁ : s(G.src e₁, G.tgt e₁) = s(v₁, v))
    (hend₂ : s(G.src e₂, G.tgt e₂) = s(v, v₂))
    (h_other : ∀ e : BEdge, e ≠ e₁ → e ≠ e₂ → G.src e ≠ v ∧ G.tgt e ≠ v)
    (k : ℕ) :
    (suppressDegreeTwoVertex G v v₁ v₂ hv₁ hv₂ e₁ e₂ h_other).schrodingerEigval ∅ 0 0 k =
      G.schrodingerEigval ∅ 0 0 k :=
  (schrodingerEigval_subdivideEdge_eq
    (suppressDegreeTwoVertex G v v₁ v₂ hv₁ hv₂ e₁ e₂ h_other) (.inr ())
    (G.edgeLen e₁) (suppress_edgeLen_mem_Ioo G v v₁ v₂ hv₁ hv₂ e₁ e₂ h_other) k).symm.trans
    ((combIso_schrodingerEigval_eq
      (suppressDegreeTwoCombIso G v v₁ v₂ hv₁ hv₂ e₁ e₂ he₁₂ hend₁ hend₂ h_other) k).symm)

end SubdivideEdgeInvariance

end Papers.arxiv_2312_09116
