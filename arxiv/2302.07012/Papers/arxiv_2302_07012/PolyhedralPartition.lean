/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper M Everink, Yiqiu Dong, Martin S
   Andersen, "Sparse Bayesian inference with regularized Gaussian distributions *",
   arXiv:2302.07012, https://arxiv.org/abs/2302.07012, DOI:
   https://doi.org/10.1088/1361-6420/acf9c5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PolyhedralProximal
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.Convex.Exposed
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Polyhedral Epigraphs, Subdifferential Partitions, and Orthogonal Subgradient Structure

Convex-analytic geometry of extended-real regularization functionals with polyhedral epigraphs on
`EuclideanSpace ℝ ι`, formalizing the polyhedral partition and constant-subdifferential theory of
Everink, Dong, and Andersen (`arXiv:2302.07012v1`, Section 2.2).

## Main declarations

* `Papers.arxiv_2302_07012.erealDom`, `Papers.arxiv_2302_07012.HasPolyhedralEpigraph`,
  `Papers.arxiv_2302_07012.HasPolyhedralEpigraph.inGamma0`,
  `Papers.arxiv_2302_07012.hasPolyhedralEpigraph_iff_exists_indicator_maxAffine`,
  `Papers.arxiv_2302_07012.hasPolyhedralEpigraph_indicator_polyhedron`,
  `Papers.arxiv_2302_07012.hasPolyhedralEpigraph_l1_comp`,
  `Papers.arxiv_2302_07012.hasPolyhedralEpigraph_add`.
* `Papers.arxiv_2302_07012.polyhedralCell`, `Papers.arxiv_2302_07012.polyhedralPartition`,
  `Papers.arxiv_2302_07012.subdifferential_eq_active_cone_add_convexHull`,
  `Papers.arxiv_2302_07012.subdifferential_eq_subdifferential_iff_active_eq`,
  `Papers.arxiv_2302_07012.HasPolyhedralEpigraph.finite_polyhedralPartition`,
  `Papers.arxiv_2302_07012.HasPolyhedralEpigraph.exists_epigraph_face_proj_intrinsicInterior`,
  `Papers.arxiv_2302_07012.HasPolyhedralEpigraph.mem_polyhedralPartition_iff_exists_epigraph_face`
  (Definition 2.7).
* `Papers.arxiv_2302_07012.cellSubdiff`,
  `Papers.arxiv_2302_07012.cellSubdiff_eq_subdifferential`,
  `Papers.arxiv_2302_07012.exists_active_grad_orthogonal_on_cell_of_repr`,
  `Papers.arxiv_2302_07012.exists_active_grad_orthogonal_on_cell`,
  `Papers.arxiv_2302_07012.sub_cellSubdiff_span_and_ball`.

## Source correspondence

Read against `arXiv:2302.07012v1` (`main.tex`, lines 355–470):
* `\label{as:polyhedral_epigraph}` (lines 356–363): `Papers.arxiv_2302_07012.erealDom`,
  `Papers.arxiv_2302_07012.HasPolyhedralEpigraph`,
  `Papers.arxiv_2302_07012.HasPolyhedralEpigraph.inGamma0`,
  `Papers.arxiv_2302_07012.hasPolyhedralEpigraph_iff_exists_indicator_maxAffine`,
  `Papers.arxiv_2302_07012.hasPolyhedralEpigraph_indicator_polyhedron`,
  `Papers.arxiv_2302_07012.hasPolyhedralEpigraph_l1_comp`,
  `Papers.arxiv_2302_07012.hasPolyhedralEpigraph_add`.
* `\label{def:polyhedral_partition}` (lines 367–373): `Papers.arxiv_2302_07012.polyhedralCell`,
  `Papers.arxiv_2302_07012.polyhedralPartition`, and their active-set, relative-interior, and
  epigraph-face projection characterizations.
* `\label{lemma:constant_subdifferential}` (lines 447–469): `Papers.arxiv_2302_07012.cellSubdiff`,
  `Papers.arxiv_2302_07012.cellSubdiff_eq_subdifferential`,
  `Papers.arxiv_2302_07012.exists_active_grad_orthogonal_on_cell_of_repr`,
  `Papers.arxiv_2302_07012.exists_active_grad_orthogonal_on_cell`,
  `Papers.arxiv_2302_07012.sub_cellSubdiff_span_and_ball`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators InnerProductSpace Pointwise

namespace Papers.arxiv_2302_07012

/-! ### Effective domain and polyhedral epigraphs -/

section EffectiveDomain
variable {E : Type*}

/-- Effective domain `{x | f x ≠ ⊤}` of an extended-real functional `f : E → EReal`. -/
def erealDom (f : E → EReal) : Set E := {x | f x ≠ ⊤}

/-- Definitional unfolding of `Papers.arxiv_2302_07012.erealDom`. -/
theorem erealDom_def (f : E → EReal) : erealDom f = {x | f x ≠ ⊤} := by rfl

@[simp, grind =]
theorem mem_erealDom_iff {f : E → EReal} {x : E} : x ∈ erealDom f ↔ f x ≠ ⊤ := by rfl
end EffectiveDomain

section PolyhedralEpigraphBasic
variable {ι : Type*}

/-- An extended-real functional `f : EuclideanSpace ℝ ι → EReal` has a *polyhedral epigraph* if it
is proper and its real epigraph `{(x, t) | f x ≤ t}` is a convex polyhedron. -/
def HasPolyhedralEpigraph (f : EuclideanSpace ℝ ι → EReal) : Prop :=
  TauCeti.IsProper f ∧
    TauCeti.IsConvexPolyhedron {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ (p.2 : EReal)}

/-- Definitional unfolding of `Papers.arxiv_2302_07012.HasPolyhedralEpigraph`. -/
theorem hasPolyhedralEpigraph_def (f : EuclideanSpace ℝ ι → EReal) :
    HasPolyhedralEpigraph f ↔ TauCeti.IsProper f ∧
      TauCeti.IsConvexPolyhedron {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ (p.2 : EReal)} := by rfl

@[simp, grind =]
theorem hasPolyhedralEpigraph_iff {f : EuclideanSpace ℝ ι → EReal} :
    HasPolyhedralEpigraph f ↔ TauCeti.IsProper f ∧
      TauCeti.IsConvexPolyhedron {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ (p.2 : EReal)} := by rfl

/-- Every functional with polyhedral epigraph belongs to `TauCeti.InGamma0`. -/
theorem HasPolyhedralEpigraph.inGamma0 {f : EuclideanSpace ℝ ι → EReal}
    (hf : HasPolyhedralEpigraph f) : TauCeti.InGamma0 f := by
  refine TauCeti.inGamma0_iff.mpr
    ⟨hf.1, hf.2.convex, lowerSemicontinuous_iff_isOpen_preimage.mpr fun y ↦ ?_⟩
  induction y with
  | top =>
    rw [show f ⁻¹' Ioi (⊤ : EReal) = ∅ from
      eq_empty_of_forall_notMem fun _ h ↦ not_top_lt (mem_Ioi.mp (mem_preimage.mp h))]
    exact isOpen_empty
  | bot =>
    rw [show f ⁻¹' Ioi (⊥ : EReal) = univ from
      eq_univ_of_forall fun x ↦ mem_Ioi.mpr (bot_lt_iff_ne_bot.mpr (hf.1.ne_bot x))]
    exact isOpen_univ
  | coe r =>
    rw [show f ⁻¹' Ioi (r : EReal) = (fun x : EuclideanSpace ℝ ι ↦ (x, r)) ⁻¹'
        {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ (p.2 : EReal)}ᶜ by ext x; simp [not_le]]
    exact hf.2.isClosed.isOpen_compl.preimage (continuous_id.prodMk continuous_const)

/-- The indicator functional of a nonempty convex polyhedron `C` has a polyhedral epigraph. -/
theorem hasPolyhedralEpigraph_indicator_polyhedron {C : Set (EuclideanSpace ℝ ι)}
    (hC : TauCeti.IsConvexPolyhedron C) (hCne : C.Nonempty) :
    HasPolyhedralEpigraph (fun x ↦ by classical exact if x ∈ C then (0 : EReal) else ⊤) := by
  classical
  refine ⟨TauCeti.isProper_ite hCne _, ?_⟩
  obtain ⟨r, gC, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hC
  let fstA := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) ℝ).toContinuousAffineMap
  let sndA := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) ℝ).toContinuousAffineMap
  convert TauCeti.isConvexPolyhedron_setOf_forall
    (Sum.elim (fun k : Fin r ↦ (gC k).comp fstA) (fun _ : Unit ↦ -sndA)) using 1
  ext ⟨x, t⟩; simp only [mem_ofPred_eq, Sum.forall, Unique.forall_iff]; split_ifs with hx
  · refine ⟨fun ht ↦ ⟨hx, by change -t ≤ 0; linarith [EReal.coe_nonneg.mp ht]⟩, fun ⟨_, ht⟩ ↦ ?_⟩
    change -t ≤ 0 at ht; exact EReal.coe_nonneg.mpr (by linarith)
  · simp only [top_le_iff, EReal.coe_ne_top, false_iff, not_and]; exact fun h _ ↦ hx h
end PolyhedralEpigraphBasic

section PolyhedralEpigraphFintype
variable {ι : Type*} [Fintype ι]

private def indMaxAffine (C : Set (EuclideanSpace ℝ ι)) {m : ℕ}
    (a : Fin (m + 1) → EuclideanSpace ℝ ι) (b : Fin (m + 1) → ℝ) (x : EuclideanSpace ℝ ι) : EReal :=
  by classical exact if x ∈ C then
    ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪a i, x⟫_ℝ + b i : ℝ) : EReal) else ⊤

private lemma contAffine_prod_decomp (g : (EuclideanSpace ℝ ι × ℝ) →ᴬ[ℝ] ℝ) :
    ∃ (u : EuclideanSpace ℝ ι) (γ β : ℝ), ∀ x t, g (x, t) = ⟪u, x⟫_ℝ + γ * t - β := by
  let L := g.contLinear
  let u := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
    (L.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ ι) ℝ))
  refine ⟨u, L (0, 1), -g (0, 0), fun x t ↦ ?_⟩
  have hvsub : g (x, t) - g (0, 0) = L (x, t) := by
    simpa [L, vsub_eq_sub] using (g.contLinear_apply_vsub (x, t) (0, 0)).symm
  have hsplit : (x, t) = (x, (0 : ℝ)) + t • ((0 : EuclideanSpace ℝ ι), (1 : ℝ)) := by ext <;> simp
  have hL : L (x, t) = ⟪u, x⟫_ℝ + L (0, 1) * t := by
    rw [hsplit, map_add, map_smul, smul_eq_mul, show ⟪u, x⟫_ℝ = L (x, 0) by simp [u], mul_comm]
  linarith

private lemma isConvexPolyhedron_epigraph_indMaxAffine {C : Set (EuclideanSpace ℝ ι)}
    (hC : TauCeti.IsConvexPolyhedron C) {m : ℕ} (a : Fin (m + 1) → EuclideanSpace ℝ ι)
    (b : Fin (m + 1) → ℝ) :
    TauCeti.IsConvexPolyhedron {p : EuclideanSpace ℝ ι × ℝ | indMaxAffine C a b p.1 ≤ p.2} := by
  obtain ⟨r, gC, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hC
  let fstA := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) ℝ).toContinuousAffineMap
  let sndA := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) ℝ).toContinuousAffineMap
  convert TauCeti.isConvexPolyhedron_setOf_forall (Sum.elim (fun k : Fin r ↦ (gC k).comp fstA)
    (fun i ↦ ((innerSL ℝ (a i)).toContinuousAffineMap.comp fstA +
      ContinuousAffineMap.const ℝ _ (b i)) - sndA)) using 1
  ext ⟨x, t⟩; simp only [mem_ofPred_eq, Sum.forall, indMaxAffine]; split_ifs with hx
  · simp only [EReal.coe_le_coe_iff, Finset.sup'_le_iff, Finset.mem_univ, forall_const]
    exact ⟨fun h ↦ ⟨hx, fun i ↦ by change ⟪a i, x⟫_ℝ + b i - t ≤ 0; linarith [h i]⟩,
      fun ⟨_, h⟩ i ↦ by have hi : ⟪a i, x⟫_ℝ + b i - t ≤ 0 := h i; linarith⟩
  · simp only [top_le_iff, EReal.coe_ne_top, false_iff, not_and]; exact fun h _ ↦ hx h

/-- **Indicator plus max-affine characterization of polyhedral epigraphs.**
An extended-real functional `f` on `EuclideanSpace ℝ ι` has a polyhedral epigraph if and only if
it equals the pointwise maximum of a nonempty finite family of affine functions on a nonempty
convex polyhedron `C` and `⊤` outside `C`. -/
theorem hasPolyhedralEpigraph_iff_exists_indicator_maxAffine {f : EuclideanSpace ℝ ι → EReal} :
    HasPolyhedralEpigraph f ↔
      ∃ (C : Set (EuclideanSpace ℝ ι)) (m : ℕ) (a : Fin (m + 1) → EuclideanSpace ℝ ι)
        (b : Fin (m + 1) → ℝ), TauCeti.IsConvexPolyhedron C ∧ C.Nonempty ∧
        ∀ x, f x = by
          classical exact if x ∈ C then
            ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪a i, x⟫_ℝ + b i : ℝ) : EReal)
          else ⊤ := by
  classical
  constructor
  · rintro ⟨hprop, hepi⟩
    set epi := {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ (p.2 : EReal)}
    obtain ⟨n, g, hg_epi⟩ := TauCeti.isConvexPolyhedron_iff.mp hepi
    choose u γ β hg_eq using fun k : Fin n ↦ contAffine_prod_decomp (g k)
    obtain ⟨x₀, r₀, hx₀⟩ := hprop.exists_eq_coe
    have hx₀_epi : (x₀, r₀) ∈ epi := by simp [epi, hx₀]
    rw [hg_epi] at hx₀_epi
    have hγ_nonpos (k : Fin n) : γ k ≤ 0 := by
      by_contra hpos; push Not at hpos
      let t : ℝ := max r₀ ((β k - ⟪u k, x₀⟫_ℝ + 1) / γ k)
      have hmem : (x₀, t) ∈ epi := by simp [epi, hx₀, t]
      rw [hg_epi] at hmem; have hk := hmem k; rw [hg_eq k x₀ t] at hk
      linarith [(div_le_iff₀ hpos).mp (le_max_right r₀ ((β k - ⟪u k, x₀⟫_ℝ + 1) / γ k))]
    let Kneg : Finset (Fin n) := Finset.univ.filter fun k ↦ γ k < 0
    have hKneg_ne : Kneg.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hγ0 (k : Fin n) : γ k = 0 := le_antisymm (hγ_nonpos k) (not_lt.mp fun hlt ↦ by
        have : k ∈ Kneg := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩; simp [hempty] at this)
      have hbad : (x₀, r₀ - 1) ∈ epi := by
        rw [hg_epi]; intro k; have hk0 := hx₀_epi k
        rw [hg_eq k x₀ r₀, hγ0 k, zero_mul] at hk0
        rw [hg_eq k x₀ (r₀ - 1), hγ0 k, zero_mul]; exact hk0
      simp only [epi, mem_ofPred_eq, hx₀, EReal.coe_le_coe_iff] at hbad; linarith
    let Kzero : Finset (Fin n) := Finset.univ.filter fun k ↦ γ k = 0
    let C : Set (EuclideanSpace ℝ ι) := {x | ∀ k ∈ Kzero, ⟪u k, x⟫_ℝ ≤ β k}
    have hC_poly : TauCeti.IsConvexPolyhedron C := by
      convert TauCeti.isConvexPolyhedron_halfspaceInter
        (fun k : Kzero ↦ u k.1) (fun k : Kzero ↦ β k.1) using 1
      ext x; simp [C]
    have hx₀_C : x₀ ∈ C := fun k hk ↦ by
      have hle := hx₀_epi k; rw [hg_eq k x₀ r₀, (Finset.mem_filter.mp hk).2, zero_mul] at hle
      linarith
    let m : ℕ := Kneg.card - 1
    have hm : Kneg.card = m + 1 := (Nat.sub_add_cancel hKneg_ne.card_pos).symm
    let e : Fin (m + 1) ≃ Kneg := (Kneg.equivFin.trans (finCongr hm)).symm
    let a : Fin (m + 1) → EuclideanSpace ℝ ι := fun i ↦ (-γ (e i).1)⁻¹ • u (e i).1
    let b : Fin (m + 1) → ℝ := fun i ↦ -((-γ (e i).1)⁻¹ * β (e i).1)
    refine ⟨C, m, a, b, hC_poly, ⟨x₀, hx₀_C⟩, fun x ↦ ?_⟩
    have hepi_iff (t : ℝ) : f x ≤ (t : EReal) ↔ x ∈ C ∧ ∀ i, ⟪a i, x⟫_ℝ + b i ≤ t := by
      change (x, t) ∈ epi ↔ _; rw [hg_epi]; simp only [mem_ofPred_eq]; constructor
      · intro h; refine ⟨fun k hk ↦ ?_, fun i ↦ ?_⟩
        · have hle := h k; rw [hg_eq k x t, (Finset.mem_filter.mp hk).2, zero_mul] at hle; linarith
        · have hpos : 0 < -γ (e i).1 := neg_pos.mpr (Finset.mem_filter.mp (e i).2).2
          have hle := h (e i).1; rw [hg_eq (e i).1 x t] at hle
          have h2 := mul_le_mul_of_nonneg_left (by linarith : ⟪u (e i).1, x⟫_ℝ - β (e i).1 ≤
            (-γ (e i).1) * t) (inv_nonneg.mpr hpos.le)
          rw [inv_mul_cancel_left₀ hpos.ne'] at h2
          simpa [a, b, real_inner_smul_left, mul_sub] using h2
      · rintro ⟨hxC, hmax⟩ k; rw [hg_eq k x t]
        rcases lt_or_eq_of_le (hγ_nonpos k) with hklt | hk0
        · let i : Fin (m + 1) := e.symm ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hklt⟩⟩
          have hi := hmax i; have hpos : 0 < -γ k := neg_pos.mpr hklt
          simp only [a, b, show (e i).1 = k by simp [i], real_inner_smul_left] at hi
          have hmul := mul_le_mul_of_nonneg_left hi hpos.le
          rw [mul_add, mul_neg, mul_inv_cancel_left₀ hpos.ne',
            mul_inv_cancel_left₀ hpos.ne'] at hmul; linarith
        · have hle := hxC k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk0⟩)
          rw [hk0, zero_mul]; linarith
    by_cases hxC : x ∈ C
    · simp only [hxC, ↓reduceIte]
      let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪a i, x⟫_ℝ + b i
      have hleM : f x ≤ (M : EReal) := (hepi_iff M).mpr
        ⟨hxC, fun i ↦ Finset.le_sup' (fun j ↦ ⟪a j, x⟫_ℝ + b j) (Finset.mem_univ i)⟩
      have hne_top : f x ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top M) hleM
      refine le_antisymm hleM ?_
      rw [← EReal.coe_toReal hne_top (hprop.ne_bot x), EReal.coe_le_coe_iff]
      exact (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ ↦
        ((hepi_iff (f x).toReal).mp (EReal.le_coe_toReal hne_top)).2 i
    · simp only [hxC, ↓reduceIte]
      exact by_contra fun hne ↦ hxC ((hepi_iff (f x).toReal).mp (EReal.le_coe_toReal hne)).1
  · rintro ⟨C, m, a, b, hC, hCne, hrepr⟩; rw [funext hrepr]
    exact ⟨TauCeti.isProper_ite hCne _, by
      simpa [indMaxAffine] using isConvexPolyhedron_epigraph_indMaxAffine hC a b⟩

private lemma erealDom_and_toReal_of_repr {f : EuclideanSpace ℝ ι → EReal}
    {C : Set (EuclideanSpace ℝ ι)} {m : ℕ} (a : Fin (m + 1) → EuclideanSpace ℝ ι)
    (b : Fin (m + 1) → ℝ) (hrepr : ∀ x, f x = indMaxAffine C a b x) :
    erealDom f = C ∧ ∀ x ∈ C,
      (f x).toReal = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪a i, x⟫_ℝ + b i :=
  ⟨by ext x; rw [mem_erealDom_iff, hrepr x, indMaxAffine]; by_cases hx : x ∈ C <;> simp [hx],
    fun x hx ↦ by rw [hrepr x, indMaxAffine]; simp only [hx, ↓reduceIte, EReal.toReal_coe]⟩

private lemma mem_subdifferential_indMaxAffine_iff {f : EuclideanSpace ℝ ι → EReal}
    {C : Set (EuclideanSpace ℝ ι)} {m : ℕ} (a : Fin (m + 1) → EuclideanSpace ℝ ι)
    (b : Fin (m + 1) → ℝ) (hrepr : ∀ x, f x = indMaxAffine C a b x) {x w : EuclideanSpace ℝ ι}
    (hx : x ∈ C) :
    w ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x ↔
      ∀ z ∈ C, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪a i, x⟫_ℝ + b i) +
        ⟪w, z - x⟫_ℝ ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪a i, z⟫_ℝ + b i := by
  classical
  have hf : f = fun y ↦ if y ∈ C then
      ((Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪a j, y⟫_ℝ + b j : ℝ) : EReal) else ⊤ :=
    funext hrepr
  rw [hf, TauCeti.mem_subdifferential_ite_iff (innerₗ (EuclideanSpace ℝ ι)) hx]
  exact forall₂_congr fun z _ ↦ by rw [innerₗ_apply_apply, real_inner_comm]

private lemma mem_subdifferential_of_active_repr {f : EuclideanSpace ℝ ι → EReal}
    {C : Set (EuclideanSpace ℝ ι)} {m : ℕ} (a : Fin (m + 1) → EuclideanSpace ℝ ι)
    (b : Fin (m + 1) → ℝ) (hrepr : ∀ x, f x = indMaxAffine C a b x) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ C) {i : Fin (m + 1)} (hi : ⟪a i, x⟫_ℝ + b i = (f x).toReal) :
    a i ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x := by
  rw [(erealDom_and_toReal_of_repr a b hrepr).2 x hx] at hi
  rw [mem_subdifferential_indMaxAffine_iff a b hrepr hx]; intro z _; rw [← hi, inner_sub_right]
  linarith [Finset.le_sup' (fun j ↦ ⟪a j, z⟫_ℝ + b j) (Finset.mem_univ i)]

private lemma exists_full_repr {f : EuclideanSpace ℝ ι → EReal} (hf : HasPolyhedralEpigraph f) :
    ∃ (C : Set (EuclideanSpace ℝ ι)) (r m : ℕ) (c : Fin r → EuclideanSpace ℝ ι) (d : Fin r → ℝ)
      (a : Fin (m + 1) → EuclideanSpace ℝ ι) (b : Fin (m + 1) → ℝ),
      C = {x | ∀ k, ⟪c k, x⟫_ℝ ≤ d k} ∧ erealDom f = C ∧ ∀ x, f x = indMaxAffine C a b x := by
  obtain ⟨C, m, a, b, hC_poly, _, hrepr⟩ :=
    hasPolyhedralEpigraph_iff_exists_indicator_maxAffine.mp hf
  obtain ⟨r, c, d, hC⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp hC_poly
  exact ⟨C, r, m, c, d, a, b, hC, (erealDom_and_toReal_of_repr a b hrepr).1, hrepr⟩
end PolyhedralEpigraphFintype

section PolyhedralEpigraphClosure
variable {ι : Type*} [Finite ι]

/-- A scaled `ℓ₁` composition penalty `x ↦ γ * ∑ j, ‖L x j‖` (`0 ≤ γ`) has a polyhedral epigraph. -/
theorem hasPolyhedralEpigraph_l1_comp {κ : Type*} [Fintype κ] {γ : ℝ} (hγ : 0 ≤ γ)
    (L : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) :
    HasPolyhedralEpigraph (fun x ↦ ((γ * ∑ j : κ, ‖L x j‖ : ℝ) : EReal)) := by
  have := Fintype.ofFinite ι; classical
  let m : ℕ := Fintype.card (κ → Bool) - 1
  have hm : Fintype.card (κ → Bool) = m + 1 := (Nat.sub_add_cancel Fintype.card_pos).symm
  let e : Fin (m + 1) ≃ (κ → Bool) := ((Fintype.equivFin (κ → Bool)).trans (finCongr hm)).symm
  let signVal (s : Bool) : ℝ := if s then 1 else -1
  let dualVec (σ : κ → Bool) : EuclideanSpace ℝ ι :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm (LinearMap.toContinuousLinearMap
      (γ • ∑ j : κ, signVal (σ j) • ((EuclideanSpace.proj j).toLinearMap.comp L)))
  have hdual (σ : κ → Bool) (x : EuclideanSpace ℝ ι) :
      ⟪dualVec σ, x⟫_ℝ = γ * ∑ j : κ, signVal (σ j) * L x j := by
    simp only [dualVec, InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      smul_eq_mul]; rfl
  refine hasPolyhedralEpigraph_iff_exists_indicator_maxAffine.mpr ⟨univ, m, fun i ↦ dualVec (e i),
    fun _ ↦ 0, TauCeti.isConvexPolyhedron_univ, univ_nonempty, fun x ↦ ?_⟩
  simp only [mem_univ, ↓reduceIte, add_zero, EReal.coe_eq_coe_iff]
  refine le_antisymm ?_ ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ ↦ ?_)
  · let σ₀ : κ → Bool := fun j ↦ decide (0 ≤ L x j)
    have hval : ⟪dualVec σ₀, x⟫_ℝ = γ * ∑ j : κ, ‖L x j‖ := by
      rw [hdual]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [σ₀, signVal, decide_eq_true_eq, Real.norm_eq_abs]
      split_ifs with h <;> [rw [one_mul, abs_of_nonneg h];
        rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]]
    rw [← hval, show dualVec σ₀ = dualVec (e (e.symm σ₀)) by simp]
    exact Finset.le_sup' (fun i ↦ ⟪dualVec (e i), x⟫_ℝ) (Finset.mem_univ (e.symm σ₀))
  · rw [hdual]; refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hγ
    simp only [signVal, Real.norm_eq_abs]; split_ifs <;>
      [exact (one_mul _).trans_le (le_abs_self _); exact (neg_one_mul _).trans_le (neg_le_abs _)]

/-- The sum of two functionals with polyhedral epigraphs and overlapping effective domains has a
polyhedral epigraph. -/
theorem hasPolyhedralEpigraph_add {f₁ f₂ : EuclideanSpace ℝ ι → EReal}
    (hf₁ : HasPolyhedralEpigraph f₁) (hf₂ : HasPolyhedralEpigraph f₂)
    (hdom : (erealDom f₁ ∩ erealDom f₂).Nonempty) :
    HasPolyhedralEpigraph (fun x ↦ f₁ x + f₂ x) := by
  have := Fintype.ofFinite ι; classical
  obtain ⟨C₁, m₁, a₁, b₁, hC₁, _, hrepr₁⟩ :=
    hasPolyhedralEpigraph_iff_exists_indicator_maxAffine.mp hf₁
  obtain ⟨C₂, m₂, a₂, b₂, hC₂, _, hrepr₂⟩ :=
    hasPolyhedralEpigraph_iff_exists_indicator_maxAffine.mp hf₂
  have hdom₁ := (erealDom_and_toReal_of_repr a₁ b₁ hrepr₁).1
  have hdom₂ := (erealDom_and_toReal_of_repr a₂ b₂ hrepr₂).1
  let m : ℕ := (m₁ + 1) * (m₂ + 1) - 1
  have hm : (m₁ + 1) * (m₂ + 1) = m + 1 :=
    (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos m₁) (Nat.succ_pos m₂))).symm
  let e : Fin (m + 1) ≃ Fin (m₁ + 1) × Fin (m₂ + 1) := (finProdFinEquiv.trans (finCongr hm)).symm
  refine hasPolyhedralEpigraph_iff_exists_indicator_maxAffine.mpr
    ⟨C₁ ∩ C₂, m, fun k ↦ a₁ (e k).1 + a₂ (e k).2, fun k ↦ b₁ (e k).1 + b₂ (e k).2,
      hC₁.inter hC₂, by rwa [← hdom₁, ← hdom₂], fun x ↦ ?_⟩
  rw [hrepr₁ x, hrepr₂ x]; by_cases hx₁ : x ∈ C₁
  · by_cases hx₂ : x ∈ C₂
    · have hx : x ∈ C₁ ∩ C₂ := ⟨hx₁, hx₂⟩
      simp only [hx₁, hx₂, hx, ↓reduceIte, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      refine le_antisymm ?_ ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun k _ ↦ ?_)
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          fun i ↦ ⟪a₁ i, x⟫_ℝ + b₁ i
        obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          fun j ↦ ⟪a₂ j, x⟫_ℝ + b₂ j
        rw [hi₀, hj₀]; let k₀ := e.symm (i₀, j₀)
        rw [show (⟪a₁ i₀, x⟫_ℝ + b₁ i₀) + (⟪a₂ j₀, x⟫_ℝ + b₂ j₀) =
            ⟪a₁ (e k₀).1 + a₂ (e k₀).2, x⟫_ℝ + (b₁ (e k₀).1 + b₂ (e k₀).2) by
          simp only [k₀, Equiv.apply_symm_apply, inner_add_left]; ring]
        exact Finset.le_sup'
          (fun k ↦ ⟪a₁ (e k).1 + a₂ (e k).2, x⟫_ℝ + (b₁ (e k).1 + b₂ (e k).2))
          (Finset.mem_univ k₀)
      · rw [inner_add_left]
        linarith [Finset.le_sup' (fun i ↦ ⟪a₁ i, x⟫_ℝ + b₁ i) (Finset.mem_univ (e k).1),
          Finset.le_sup' (fun j ↦ ⟪a₂ j, x⟫_ℝ + b₂ j) (Finset.mem_univ (e k).2)]
    · simp [hx₁, hx₂, show x ∉ C₁ ∩ C₂ from fun h ↦ hx₂ h.2]
  · by_cases hx₂ : x ∈ C₂ <;> simp [hx₁, hx₂, show x ∉ C₁ ∩ C₂ from fun h ↦ hx₁ h.1]
end PolyhedralEpigraphClosure

/-! ### Polyhedral partition and active-index subdifferential geometry -/

section PolyhedralPartition
variable {ι : Type*} [Fintype ι]

/-- The subdifferential equivalence cell `{y ∈ erealDom f | ∂f(y) = ∂f(x)}` of `x`. -/
def polyhedralCell (f : EuclideanSpace ℝ ι → EReal) (x : EuclideanSpace ℝ ι) :
    Set (EuclideanSpace ℝ ι) :=
  {y ∈ erealDom f | TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f y =
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x}

/-- Definitional unfolding of `Papers.arxiv_2302_07012.polyhedralCell`. -/
theorem polyhedralCell_def (f : EuclideanSpace ℝ ι → EReal) (x : EuclideanSpace ℝ ι) :
    polyhedralCell f x = {y ∈ erealDom f |
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f y =
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x} := by rfl

@[simp, grind =]
theorem mem_polyhedralCell_iff {f : EuclideanSpace ℝ ι → EReal} {x y : EuclideanSpace ℝ ι} :
    y ∈ polyhedralCell f x ↔ y ∈ erealDom f ∧
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f y =
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x := by rfl

/-- The polyhedral partition `{polyhedralCell f x | x ∈ erealDom f}` of `erealDom f`. -/
def polyhedralPartition (f : EuclideanSpace ℝ ι → EReal) : Set (Set (EuclideanSpace ℝ ι)) :=
  polyhedralCell f '' erealDom f

/-- Definitional unfolding of `Papers.arxiv_2302_07012.polyhedralPartition`. -/
theorem polyhedralPartition_def (f : EuclideanSpace ℝ ι → EReal) :
    polyhedralPartition f = polyhedralCell f '' erealDom f := by rfl

@[simp, grind =]
theorem mem_polyhedralPartition_iff {f : EuclideanSpace ℝ ι → EReal}
    {F : Set (EuclideanSpace ℝ ι)} :
    F ∈ polyhedralPartition f ↔ ∃ x ∈ erealDom f, polyhedralCell f x = F := by rfl

/-- Every point of `erealDom f` belongs to its own subdifferential cell. -/
theorem mem_polyhedralCell_self {f : EuclideanSpace ℝ ι → EReal} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ erealDom f) : x ∈ polyhedralCell f x := ⟨hx, rfl⟩

/-- Every subdifferential cell is contained in `erealDom f`. -/
theorem polyhedralCell_subset_erealDom (f : EuclideanSpace ℝ ι → EReal)
    (x : EuclideanSpace ℝ ι) : polyhedralCell f x ⊆ erealDom f := fun _ hy ↦ hy.1

/-- Two points in the same cell determine identical cells. -/
theorem polyhedralCell_eq_of_mem {f : EuclideanSpace ℝ ι → EReal} {x y : EuclideanSpace ℝ ι}
    (hy : y ∈ polyhedralCell f x) : polyhedralCell f y = polyhedralCell f x := by ext z; simp [hy.2]

/-- The union of all cells in `polyhedralPartition f` equals `erealDom f`. -/
theorem sUnion_polyhedralPartition (f : EuclideanSpace ℝ ι → EReal) :
    ⋃₀ polyhedralPartition f = erealDom f := by
  ext x; exact ⟨fun ⟨_, ⟨_, _, rfl⟩, hx⟩ ↦ hx.1,
    fun hx ↦ ⟨_, ⟨x, hx, rfl⟩, mem_polyhedralCell_self hx⟩⟩

/-- Distinct cells in `polyhedralPartition f` are pairwise disjoint. -/
theorem pairwiseDisjoint_polyhedralPartition (f : EuclideanSpace ℝ ι → EReal) :
    (polyhedralPartition f).PairwiseDisjoint id := by
  rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne; exact Set.disjoint_left.mpr fun _ hzx hzy ↦
    hne ((polyhedralCell_eq_of_mem hzx).symm.trans (polyhedralCell_eq_of_mem hzy))

/-- Every cell in `polyhedralPartition f` is nonempty. -/
theorem nonempty_of_mem_polyhedralPartition {f : EuclideanSpace ℝ ι → EReal}
    {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f) : F.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := hF; exact ⟨x, mem_polyhedralCell_self hx⟩

/-- **Active-index subdifferential formula** for `f = χ_C + max_i (⟪a i, ·⟫ + b i)` on a presented
convex polyhedron `C = {x | ∀ k, ⟪c k, x⟫ ≤ d k}`. -/
theorem subdifferential_eq_active_cone_add_convexHull {f : EuclideanSpace ℝ ι → EReal}
    {C : Set (EuclideanSpace ℝ ι)} {r m : ℕ} (c : Fin r → EuclideanSpace ℝ ι) (d : Fin r → ℝ)
    (a : Fin (m + 1) → EuclideanSpace ℝ ι) (b : Fin (m + 1) → ℝ)
    (hC : C = {x | ∀ k, ⟪c k, x⟫_ℝ ≤ d k})
    (hrepr : ∀ x, f x = by
      classical exact if x ∈ C then
        ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪a i, x⟫_ℝ + b i : ℝ) : EReal) else ⊤)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ C) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x =
      {w | ∃ μ : Fin r → ℝ, (∀ k, 0 ≤ μ k) ∧ (∀ k, ⟪c k, x⟫_ℝ < d k → μ k = 0) ∧
        w ∈ ({∑ k, μ k • c k} : Set (EuclideanSpace ℝ ι)) +
          convexHull ℝ (a '' {i : Fin (m + 1) | ⟪a i, x⟫_ℝ + b i = (f x).toReal})} := by
  classical
  let M : EuclideanSpace ℝ ι → ℝ := fun z ↦
    Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪a i, z⟫_ℝ + b i
  have hfx_toReal : (f x).toReal = M x := (erealDom_and_toReal_of_repr a b hrepr).2 x hx
  ext w; constructor
  · intro hw; have hsub := (mem_subdifferential_indMaxAffine_iff a b hrepr hx).mp hw
    let A : Fin r ⊕ Fin (m + 1) → WithLp 2 (EuclideanSpace ℝ ι × ℝ) :=
      Sum.elim (fun k ↦ WithLp.toLp 2 (c k, (0 : ℝ))) (fun i ↦ WithLp.toLp 2 (a i, (-1 : ℝ)))
    let B : Fin r ⊕ Fin (m + 1) → ℝ := Sum.elim d (fun i ↦ -b i)
    let p : WithLp 2 (EuclideanSpace ℝ ι × ℝ) := WithLp.toLp 2 (x, M x)
    let v : WithLp 2 (EuclideanSpace ℝ ι × ℝ) := WithLp.toLp 2 (w, (-1 : ℝ))
    have hp : ∀ idx, ⟪A idx, p⟫_ℝ ≤ B idx := by
      rintro (k | i) <;> rw [WithLp.prod_inner_apply]
      · simpa [A, B, p, Sum.elim_inl] using (hC ▸ hx) k
      · simp only [A, B, p, Sum.elim_inr, Real.inner_apply]
        linarith [Finset.le_sup' (fun j ↦ ⟪a j, x⟫_ℝ + b j) (Finset.mem_univ i)]
    have hv : ∀ q : WithLp 2 (EuclideanSpace ℝ ι × ℝ),
        (∀ idx, ⟪A idx, q⟫_ℝ ≤ B idx) → ⟪v, q - p⟫_ℝ ≤ 0 := fun q hq ↦ by
      have hyC : (WithLp.ofLp q).1 ∈ C := by
        rw [hC]; intro k; have hk := hq (Sum.inl k); rw [WithLp.prod_inner_apply] at hk
        simpa [A, B, Sum.elim_inl] using hk
      have hMy_le_t : M (WithLp.ofLp q).1 ≤ (WithLp.ofLp q).2 :=
        (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ ↦ by
          have hi := hq (Sum.inr i); rw [WithLp.prod_inner_apply] at hi
          simp only [A, B, Sum.elim_inr, Real.inner_apply] at hi; linarith
      rw [WithLp.prod_inner_apply]
      simp only [v, p, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub, Real.inner_apply, neg_one_mul]
      linarith [hsub (WithLp.ofLp q).1 hyC]
    obtain ⟨lam, hlam_nn, hlam_inact, hv_sum⟩ :=
      TauCeti.mem_active_cone_of_forall_inner_le_zero A B hp hv
    let μ : Fin r → ℝ := fun k ↦ lam (Sum.inl k)
    let ν : Fin (m + 1) → ℝ := fun i ↦ lam (Sum.inr i)
    have hof := congrArg WithLp.ofLp hv_sum; rw [Fintype.sum_sum_type] at hof
    have hv_fst : w = ∑ k, μ k • c k + ∑ i, ν i • a i := by
      simpa only [v, A, μ, ν, Sum.elim_inl, Sum.elim_inr, WithLp.ofLp_add, WithLp.ofLp_sum,
        WithLp.ofLp_smul, Prod.fst_add, Prod.fst_sum, Prod.smul_fst] using congrArg Prod.fst hof
    have hv_snd : ∑ i, ν i = 1 := by
      have h2 := congrArg Prod.snd hof
      simp only [v, A, Sum.elim_inl, Sum.elim_inr, WithLp.ofLp_add, WithLp.ofLp_sum,
        WithLp.ofLp_smul, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_zero,
        Finset.sum_const_zero, zero_add, mul_neg, mul_one, Finset.sum_neg_distrib] at h2
      dsimp only [ν]; linarith
    have hμ_inact (k : Fin r) (hlt : ⟪c k, x⟫_ℝ < d k) : μ k = 0 :=
      hlam_inact (Sum.inl k) (by rw [WithLp.prod_inner_apply]; simpa [A, B, p, Sum.elim_inl])
    let Iact : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ ⟪a i, x⟫_ℝ + b i = M x
    have hν_inact (i : Fin (m + 1)) (hi : i ∉ Iact) : ν i = 0 := by
      have hlt : ⟪a i, x⟫_ℝ + b i < M x := lt_of_le_of_ne
        (Finset.le_sup' (fun j ↦ ⟪a j, x⟫_ℝ + b j) (Finset.mem_univ i))
        fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      refine hlam_inact (Sum.inr i) ?_
      rw [WithLp.prod_inner_apply]; simp only [A, B, p, Sum.elim_inr, Real.inner_apply]; linarith
    have hsum_Iact : ∑ i ∈ Iact, ν i = 1 :=
      hv_snd ▸ Finset.sum_subset (Finset.subset_univ Iact) fun i _ hi ↦ hν_inact i hi
    have hconv_mem : ∑ i, ν i • a i ∈
        convexHull ℝ (a '' {i : Fin (m + 1) | ⟪a i, x⟫_ℝ + b i = (f x).toReal}) := by
      rw [hfx_toReal, (Finset.sum_subset (Finset.subset_univ Iact) fun i _ hi ↦ by
        simp [hν_inact i hi]).symm,
        show ∑ i ∈ Iact, ν i • a i = Iact.centerMass ν a by simp [Finset.centerMass, hsum_Iact]]
      exact Finset.centerMass_mem_convexHull Iact (fun i _ ↦ hlam_nn (Sum.inr i))
        (by rw [hsum_Iact]; exact zero_lt_one) fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
    exact ⟨μ, fun k ↦ hlam_nn (Sum.inl k), hμ_inact,
      hv_fst ▸ Set.add_mem_add (Set.mem_singleton _) hconv_mem⟩
  · rintro ⟨μ, hμ_nn, hμ_inact, hw_mem⟩
    obtain ⟨u, hu_eq, g, hg_conv, rfl⟩ := Set.mem_add.mp hw_mem
    rw [Set.mem_singleton_iff] at hu_eq; subst hu_eq
    have hg_sub : g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x :=
      convexHull_min (by
        rintro _ ⟨i, hi, rfl⟩; exact mem_subdifferential_of_active_repr a b hrepr hx hi)
        (TauCeti.convex_subdifferential _ f x) hg_conv
    rw [mem_subdifferential_indMaxAffine_iff a b hrepr hx] at hg_sub ⊢
    intro z hz; rw [inner_add_left, sum_inner]
    have hcone : ∑ k, ⟪μ k • c k, z - x⟫_ℝ ≤ 0 := Finset.sum_nonpos fun k _ ↦ by
      rw [real_inner_smul_left, inner_sub_right]
      rcases lt_or_eq_of_le ((hC ▸ hx) k) with hlt | heq
      · simp [hμ_inact k hlt]
      · exact mul_nonpos_of_nonneg_of_nonpos (hμ_nn k) (by linarith [(hC ▸ hz) k])
    linarith [hg_sub z hz]

/-- **Active-set characterization of subdifferential equality.** For
`f = χ_C + max_i (⟪a i, ·⟫ + b i)` with `C = {x | ∀ k, ⟪c k, x⟫ ≤ d k}`, two points `x, y ∈ C` have
`∂f(x) = ∂f(y)` iff they share the same active constraint and active affine index sets. -/
theorem subdifferential_eq_subdifferential_iff_active_eq {f : EuclideanSpace ℝ ι → EReal}
    {C : Set (EuclideanSpace ℝ ι)} {r m : ℕ} (c : Fin r → EuclideanSpace ℝ ι) (d : Fin r → ℝ)
    (a : Fin (m + 1) → EuclideanSpace ℝ ι) (b : Fin (m + 1) → ℝ)
    (hC : C = {x | ∀ k, ⟪c k, x⟫_ℝ ≤ d k})
    (hrepr : ∀ x, f x = by
      classical exact if x ∈ C then
        ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪a i, x⟫_ℝ + b i : ℝ) : EReal) else ⊤)
    {x y : EuclideanSpace ℝ ι} (hx : x ∈ C) (hy : y ∈ C) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f y ↔
      ({k : Fin r | ⟪c k, x⟫_ℝ = d k} = {k : Fin r | ⟪c k, y⟫_ℝ = d k}) ∧
        ({i : Fin (m + 1) | ⟪a i, x⟫_ℝ + b i = (f x).toReal} =
          {i : Fin (m + 1) | ⟪a i, y⟫_ℝ + b i = (f y).toReal}) := by
  classical
  let M : EuclideanSpace ℝ ι → ℝ := fun z ↦
    Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪a i, z⟫_ℝ + b i
  have htoReal := (erealDom_and_toReal_of_repr a b hrepr).2
  have hact_sub {u v : EuclideanSpace ℝ ι} (hu : u ∈ C) (hv : v ∈ C)
      (heq : TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f u ⊆
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f v) :
      ({k : Fin r | ⟪c k, u⟫_ℝ = d k} ⊆ {k : Fin r | ⟪c k, v⟫_ℝ = d k}) ∧
        ({i : Fin (m + 1) | ⟪a i, u⟫_ℝ + b i = (f u).toReal} ⊆
          {i : Fin (m + 1) | ⟪a i, v⟫_ℝ + b i = (f v).toReal}) := by
    refine ⟨fun k hk ↦ ?_, fun i hi ↦ ?_⟩
    · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        fun j ↦ ⟪a j, u⟫_ℝ + b j
      have hw₀_u := (mem_subdifferential_indMaxAffine_iff a b hrepr hu).mp
        (mem_subdifferential_of_active_repr a b hrepr hu (hi₀.symm.trans (htoReal u hu).symm))
      have hray : ∀ t : ℝ, 0 ≤ t →
          a i₀ + t • c k ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f v := fun t ht ↦
        heq ((mem_subdifferential_indMaxAffine_iff a b hrepr hu).mpr fun z hz ↦ by
          have hzk : ⟪c k, z⟫_ℝ ≤ d k := (hC ▸ hz) k; have huk : ⟪c k, u⟫_ℝ = d k := hk
          rw [inner_add_left, real_inner_smul_left, inner_sub_right (c k), huk]
          linarith [hw₀_u z hz, mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hzk)])
      by_contra hkv; have huk : ⟪c k, u⟫_ℝ = d k := hk
      have hpos : 0 < ⟪c k, u - v⟫_ℝ := by
        rw [inner_sub_right, huk]; linarith [lt_of_le_of_ne ((hC ▸ hv) k) hkv]
      let K : ℝ := |M u - M v - ⟪a i₀, u - v⟫_ℝ| + 1
      have hineq := (mem_subdifferential_indMaxAffine_iff a b hrepr hv).mp
        (hray (K / ⟪c k, u - v⟫_ℝ) (div_nonneg (by positivity) hpos.le)) u hu
      rw [inner_add_left, real_inner_smul_left, div_mul_cancel₀ K hpos.ne'] at hineq
      linarith [le_abs_self (M u - M v - ⟪a i₀, u - v⟫_ℝ)]
    · have hineq := (mem_subdifferential_indMaxAffine_iff a b hrepr hv).mp
        (heq (mem_subdifferential_of_active_repr a b hrepr hu hi)) u hu
      rw [inner_sub_right] at hineq; rw [mem_ofPred_eq, htoReal u hu] at hi
      rw [mem_ofPred_eq, htoReal v hv]
      exact le_antisymm (Finset.le_sup' (fun j ↦ ⟪a j, v⟫_ℝ + b j) (Finset.mem_univ i))
        (by linarith)
  refine ⟨fun heq ↦ ⟨Subset.antisymm (hact_sub hx hy heq.le).1 (hact_sub hy hx heq.ge).1,
    Subset.antisymm (hact_sub hx hy heq.le).2 (hact_sub hy hx heq.ge).2⟩, fun ⟨hk_eq, hi_eq⟩ ↦ ?_⟩
  rw [subdifferential_eq_active_cone_add_convexHull c d a b hC hrepr hx,
    subdifferential_eq_active_cone_add_convexHull c d a b hC hrepr hy, hi_eq]
  ext w; refine exists_congr fun μ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  refine forall_congr' fun k ↦ ?_
  have hkx : ⟪c k, x⟫_ℝ < d k ↔ k ∉ {j : Fin r | ⟪c j, x⟫_ℝ = d j} :=
    ⟨fun h he ↦ h.ne he, fun h ↦ lt_of_le_of_ne ((hC ▸ hx) k) h⟩
  have hky : ⟪c k, y⟫_ℝ < d k ↔ k ∉ {j : Fin r | ⟪c j, y⟫_ℝ = d j} :=
    ⟨fun h he ↦ h.ne he, fun h ↦ lt_of_le_of_ne ((hC ▸ hy) k) h⟩
  rw [hkx, hky, hk_eq]

private lemma exists_active_index {f : EuclideanSpace ℝ ι → EReal}
    {C : Set (EuclideanSpace ℝ ι)} {m : ℕ} (a : Fin (m + 1) → EuclideanSpace ℝ ι)
    (b : Fin (m + 1) → ℝ) (hrepr : ∀ x, f x = indMaxAffine C a b x) {x₀ : EuclideanSpace ℝ ι}
    (hx₀ : x₀ ∈ C) : ∃ i₀ : Fin (m + 1), ⟪a i₀, x₀⟫_ℝ + b i₀ = (f x₀).toReal := by
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ ⟪a i, x₀⟫_ℝ + b i
  exact ⟨i₀, hi₀.symm.trans ((erealDom_and_toReal_of_repr a b hrepr).2 x₀ hx₀).symm⟩

private def cellOpenSet {r m : ℕ} (c : Fin r → EuclideanSpace ℝ ι) (d : Fin r → ℝ)
    (a : Fin (m + 1) → EuclideanSpace ℝ ι) (b : Fin (m + 1) → ℝ) (x₀ : EuclideanSpace ℝ ι)
    (v₀ : ℝ) (i₀ : Fin (m + 1)) : Set (EuclideanSpace ℝ ι) :=
  {y | (∀ k, ⟪c k, x₀⟫_ℝ ≠ d k → ⟪c k, y⟫_ℝ < d k) ∧
    (∀ i, ⟪a i, x₀⟫_ℝ + b i ≠ v₀ → ⟪a i, y⟫_ℝ + b i < ⟪a i₀, y⟫_ℝ + b i₀)}

private def cellAffSet {r m : ℕ} (c : Fin r → EuclideanSpace ℝ ι) (d : Fin r → ℝ)
    (a : Fin (m + 1) → EuclideanSpace ℝ ι) (b : Fin (m + 1) → ℝ) (x₀ : EuclideanSpace ℝ ι)
    (v₀ : ℝ) (i₀ : Fin (m + 1)) : Set (EuclideanSpace ℝ ι) :=
  {y | (∀ k, ⟪c k, x₀⟫_ℝ = d k → ⟪c k, y⟫_ℝ = d k) ∧
    (∀ i, ⟪a i, x₀⟫_ℝ + b i = v₀ → ⟪a i, y⟫_ℝ + b i = ⟪a i₀, y⟫_ℝ + b i₀)}

private lemma cell_open_affineSpan_eq {f : EuclideanSpace ℝ ι → EReal}
    {C : Set (EuclideanSpace ℝ ι)} {r m : ℕ} (c : Fin r → EuclideanSpace ℝ ι) (d : Fin r → ℝ)
    (a : Fin (m + 1) → EuclideanSpace ℝ ι) (b : Fin (m + 1) → ℝ)
    (hC : C = {x | ∀ k, ⟪c k, x⟫_ℝ ≤ d k}) (hrepr : ∀ x, f x = indMaxAffine C a b x)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ C) {i₀ : Fin (m + 1)}
    (hi₀ : ⟪a i₀, x₀⟫_ℝ + b i₀ = (f x₀).toReal) :
    let U := cellOpenSet c d a b x₀ (f x₀).toReal i₀
    let A := cellAffSet c d a b x₀ (f x₀).toReal i₀
    let G := c '' {k | ⟪c k, x₀⟫_ℝ = d k} ∪
      (fun i ↦ a i - a i₀) '' {i | ⟪a i, x₀⟫_ℝ + b i = (f x₀).toReal}
    IsOpen U ∧ Convex ℝ U ∧ polyhedralCell f x₀ = U ∩ A ∧
      affineSpan ℝ (polyhedralCell f x₀) = AffineSubspace.mk' x₀ ((Submodule.span ℝ G)ᗮ) ∧
      (affineSpan ℝ (polyhedralCell f x₀) : Set (EuclideanSpace ℝ ι)) = A := by
  classical
  obtain ⟨hdom, htoReal⟩ := erealDom_and_toReal_of_repr a b hrepr; dsimp only
  set U := cellOpenSet c d a b x₀ (f x₀).toReal i₀
  set A := cellAffSet c d a b x₀ (f x₀).toReal i₀
  set G : Set (EuclideanSpace ℝ ι) := c '' {k | ⟪c k, x₀⟫_ℝ = d k} ∪
    (fun i ↦ a i - a i₀) '' {i | ⟪a i, x₀⟫_ℝ + b i = (f x₀).toReal}
  have hU_eq : U = (⋂ k : Fin r, ⋂ (_ : ⟪c k, x₀⟫_ℝ ≠ d k), {y | ⟪c k, y⟫_ℝ < d k}) ∩
      (⋂ i : Fin (m + 1), ⋂ (_ : ⟪a i, x₀⟫_ℝ + b i ≠ (f x₀).toReal),
        {y | ⟪a i, y⟫_ℝ + b i < ⟪a i₀, y⟫_ℝ + b i₀}) := by ext y; simp [U, cellOpenSet]
  have hU_open : IsOpen U := hU_eq ▸ IsOpen.inter
    (isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt (continuous_const.inner continuous_id) continuous_const)
    (isOpen_iInter_of_finite fun _ ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt ((continuous_const.inner continuous_id).add continuous_const)
        ((continuous_const.inner continuous_id).add continuous_const))
  have hU_conv : Convex ℝ U := hU_eq ▸ Convex.inter
    (convex_iInter fun k ↦ convex_iInter fun _ ↦ convex_halfSpace_lt (innerSL ℝ (c k)).isLinear _)
    (convex_iInter fun i ↦ convex_iInter fun _ ↦ by
      convert convex_halfSpace_lt (innerSL ℝ (a i - a i₀)).isLinear (b i₀ - b i) using 1
      ext y; change (⟪a i, y⟫_ℝ + b i < ⟪a i₀, y⟫_ℝ + b i₀) ↔ ⟪a i - a i₀, y⟫_ℝ < b i₀ - b i
      rw [inner_sub_left]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
  have hS_coe : (AffineSubspace.mk' x₀ ((Submodule.span ℝ G)ᗮ) : Set (EuclideanSpace ℝ ι)) = A := by
    ext y
    simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_orthogonal]
    have hspan_iff : (∀ u ∈ Submodule.span ℝ G, ⟪u, y - x₀⟫_ℝ = 0) ↔ ∀ g ∈ G, ⟪g, y - x₀⟫_ℝ = 0 :=
      ⟨fun h g hg ↦ h g (Submodule.subset_span hg), fun h u hu ↦ by
        have hker : Submodule.span ℝ G ≤ LinearMap.ker ((innerₗ _).flip (y - x₀)) :=
          Submodule.span_le.mpr fun g hg ↦ by
            simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply,
              innerₗ_apply_apply]; exact h g hg
        simpa only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply,
          innerₗ_apply_apply] using hker hu⟩
    rw [hspan_iff]; simp only [G, mem_union, or_imp, forall_and, mem_image, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, mem_ofPred_eq, inner_sub_left, inner_sub_right, A,
      cellAffSet]
    exact and_congr (forall₂_congr fun k hk ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
      (forall₂_congr fun i hi ↦ ⟨fun h ↦ by linarith [hi, hi₀], fun h ↦ by linarith [hi, hi₀]⟩)
  have hcell_eq : polyhedralCell f x₀ = U ∩ A := by
    ext y; rw [mem_polyhedralCell_iff, hdom]; constructor
    · rintro ⟨hyC, hsub_eq⟩
      obtain ⟨hk_eq, hi_eq⟩ :=
        (subdifferential_eq_subdifferential_iff_active_eq c d a b hC hrepr hyC hx₀).mp hsub_eq
      rw [Set.ext_iff] at hk_eq hi_eq
      have hMy : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪a i, y⟫_ℝ + b i) =
          ⟪a i₀, y⟫_ℝ + b i₀ := by
        have hi₀_y : ⟪a i₀, y⟫_ℝ + b i₀ = (f y).toReal := (hi_eq i₀).mpr hi₀
        rw [htoReal y hyC] at hi₀_y; exact hi₀_y.symm
      refine ⟨⟨fun k hk ↦ lt_of_le_of_ne ((hC ▸ hyC) k) fun he ↦ hk ((hk_eq k).mp he),
        fun i hi ↦ lt_of_le_of_ne (hMy ▸ Finset.le_sup' (fun j ↦ ⟪a j, y⟫_ℝ + b j)
          (Finset.mem_univ i)) fun he ↦ hi ((hi_eq i).mp (by
            change ⟪a i, y⟫_ℝ + b i = (f y).toReal; rw [htoReal y hyC, hMy]; exact he))⟩,
        ⟨fun k hk ↦ (hk_eq k).mpr hk, fun i hi ↦ by
          have h : ⟪a i, y⟫_ℝ + b i = (f y).toReal := (hi_eq i).mpr hi
          rwa [htoReal y hyC, hMy] at h⟩⟩
    · rintro ⟨⟨hyU_k, hyU_i⟩, ⟨hyA_k, hyA_i⟩⟩
      have hyC : y ∈ C := by
        rw [hC]; intro k
        by_cases hk : ⟪c k, x₀⟫_ℝ = d k <;> [exact (hyA_k k hk).le; exact (hyU_k k hk).le]
      have hMy : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪a i, y⟫_ℝ + b i) =
          ⟪a i₀, y⟫_ℝ + b i₀ := le_antisymm
        ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ ↦ by
          by_cases hi : ⟪a i, x₀⟫_ℝ + b i = (f x₀).toReal <;>
            [exact (hyA_i i hi).le; exact (hyU_i i hi).le])
        (Finset.le_sup' (fun j ↦ ⟪a j, y⟫_ℝ + b j) (Finset.mem_univ i₀))
      refine ⟨hyC,
        (subdifferential_eq_subdifferential_iff_active_eq c d a b hC hrepr hyC hx₀).mpr ⟨?_, ?_⟩⟩
      · ext k; exact ⟨fun he ↦ by_contra fun hk ↦ (hyU_k k hk).ne he, fun hk ↦ hyA_k k hk⟩
      · ext i; simp only [mem_ofPred_eq, htoReal y hyC, hMy]
        exact ⟨fun he ↦ by_contra fun hi ↦ (hyU_i i hi).ne he, fun hi ↦ hyA_i i hi⟩
  have hx₀_cell : x₀ ∈ polyhedralCell f x₀ := mem_polyhedralCell_self (hdom.symm ▸ hx₀)
  have hx₀_U : x₀ ∈ U := (hcell_eq ▸ hx₀_cell).1
  let S := AffineSubspace.mk' x₀ ((Submodule.span ℝ G)ᗮ)
  have hx₀_S : x₀ ∈ S := AffineSubspace.self_mem_mk' x₀ _
  have hspan_S : affineSpan ℝ (polyhedralCell f x₀) = S := by
    refine le_antisymm (affineSpan_le.mpr (by rw [hS_coe, hcell_eq]; exact inter_subset_right))
      fun z hz ↦ ?_
    have hcont : Continuous fun t : ℝ ↦ AffineMap.lineMap x₀ z t :=
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)).congr fun t ↦
          (AffineMap.lineMap_apply_module x₀ z t).symm
    have hex := (((hcont.tendsto' 0 x₀ (AffineMap.lineMap_apply_zero x₀ z)).eventually
      (hU_open.mem_nhds hx₀_U)).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    obtain ⟨t, ht_U, ht_pos⟩ := hex; replace ht_pos : 0 < t := mem_Ioi.mp ht_pos
    have hw_cell : AffineMap.lineMap x₀ z t ∈ polyhedralCell f x₀ :=
      hcell_eq ▸ ⟨ht_U, hS_coe ▸ AffineMap.lineMap_mem t hx₀_S hz⟩
    have hz_lin : AffineMap.lineMap x₀ (AffineMap.lineMap x₀ z t) t⁻¹ = z := by
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
      match_scalars <;> field_simp [ht_pos.ne']; ring
    exact hz_lin ▸ AffineMap.lineMap_mem t⁻¹ (subset_affineSpan ℝ _ hx₀_cell)
      (subset_affineSpan ℝ _ hw_cell)
  exact ⟨hU_open, hU_conv, hcell_eq, hspan_S, hspan_S ▸ hS_coe⟩

private lemma lt_of_le_on_of_mem_intrinsicInterior {P : Set (EuclideanSpace ℝ ι)}
    {y x₀ v : EuclideanSpace ℝ ι} {r : ℝ} (hP : ∀ p ∈ P, ⟪v, p⟫_ℝ ≤ r)
    (hy : y ∈ intrinsicInterior ℝ P) (hx₀ : x₀ ∈ P) (hlt : ⟪v, x₀⟫_ℝ < r) : ⟪v, y⟫_ℝ < r := by
  refine lt_of_le_of_ne (hP y (intrinsicInterior_subset hy)) fun heq ↦ ?_
  let g : EuclideanSpace ℝ ι →ᵃ[ℝ] ℝ :=
    AffineMap.const ℝ _ r - (innerSL ℝ v).toLinearMap.toAffineMap
  have h0 := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior (g := g)
    (fun p hp ↦ by change 0 ≤ r - ⟪v, p⟫_ℝ; linarith [hP p hp]) hy
    (by change r - ⟪v, y⟫_ℝ = 0; linarith) hx₀
  change r - ⟪v, x₀⟫_ℝ = 0 at h0; linarith

private lemma cell_closure_intrinsicInterior_eq {f : EuclideanSpace ℝ ι → EReal}
    {C : Set (EuclideanSpace ℝ ι)} {r m : ℕ} (c : Fin r → EuclideanSpace ℝ ι) (d : Fin r → ℝ)
    (a : Fin (m + 1) → EuclideanSpace ℝ ι) (b : Fin (m + 1) → ℝ)
    (hC : C = {x | ∀ k, ⟪c k, x⟫_ℝ ≤ d k}) (hrepr : ∀ x, f x = indMaxAffine C a b x)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ C) {i₀ : Fin (m + 1)}
    (hi₀ : ⟪a i₀, x₀⟫_ℝ + b i₀ = (f x₀).toReal) :
    let P := {y ∈ C | y ∈ (affineSpan ℝ (polyhedralCell f x₀) : Set (EuclideanSpace ℝ ι)) ∧
      ∀ i, ⟪a i, y⟫_ℝ + b i ≤ ⟪a i₀, y⟫_ℝ + b i₀}
    closure (polyhedralCell f x₀) = P ∧ TauCeti.IsConvexPolyhedron P ∧
      intrinsicInterior ℝ P = polyhedralCell f x₀ := by
  classical
  have hdom := (erealDom_and_toReal_of_repr a b hrepr).1
  obtain ⟨hU_open, -, hcell_eq, hspan_mk, hspan_A⟩ :=
    cell_open_affineSpan_eq c d a b hC hrepr hx₀ hi₀; dsimp only
  let S := affineSpan ℝ (polyhedralCell f x₀)
  set P := {y ∈ C | y ∈ (S : Set (EuclideanSpace ℝ ι)) ∧
    ∀ i, ⟪a i, y⟫_ℝ + b i ≤ ⟪a i₀, y⟫_ℝ + b i₀}
  have hP_poly : TauCeti.IsConvexPolyhedron P := by
    let W := Submodule.span ℝ (c '' {k | ⟪c k, x₀⟫_ℝ = d k} ∪
      (fun i ↦ a i - a i₀) '' {i | ⟪a i, x₀⟫_ℝ + b i = (f x₀).toReal})
    have hA_poly : TauCeti.IsConvexPolyhedron (S : Set (EuclideanSpace ℝ ι)) := by
      convert TauCeti.isConvexPolyhedron_inter_affine TauCeti.isConvexPolyhedron_univ
        W.orthogonalProjectionOnto (W.orthogonalProjectionOnto x₀) using 1
      ext y; simp only [S, hspan_mk, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
        mem_ofPred_eq, mem_univ, true_and]
      rw [← sub_eq_zero (a := W.orthogonalProjectionOnto y), ← map_sub,
        Submodule.orthogonalProjectionOnto_eq_zero_iff]
    have hI_poly : TauCeti.IsConvexPolyhedron
        {y | ∀ i, ⟪a i, y⟫_ℝ + b i ≤ ⟪a i₀, y⟫_ℝ + b i₀} := by
      convert TauCeti.isConvexPolyhedron_halfspaceInter
        (fun i : Fin (m + 1) ↦ a i - a i₀) (fun i ↦ b i₀ - b i) using 1
      ext y; simp only [mem_ofPred_eq, inner_sub_left]
      exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    exact (hC ▸ TauCeti.isConvexPolyhedron_halfspaceInter c d).inter (hA_poly.inter hI_poly)
  have hx₀_cell : x₀ ∈ polyhedralCell f x₀ := mem_polyhedralCell_self (hdom.symm ▸ hx₀)
  have hx₀_U := (hcell_eq ▸ hx₀_cell).1
  have hx₀_S : x₀ ∈ S := subset_affineSpan ℝ _ hx₀_cell
  have hcell_sub_P : polyhedralCell f x₀ ⊆ P := by
    intro y hy; obtain ⟨⟨hyU_k, hyU_i⟩, hyA⟩ := hcell_eq ▸ hy
    refine ⟨by rw [hC]; intro k; by_cases hk : ⟪c k, x₀⟫_ℝ = d k <;>
      [exact (hyA.1 k hk).le; exact (hyU_k k hk).le], hspan_A.symm ▸ hyA, fun i ↦ ?_⟩
    by_cases hi : ⟪a i, x₀⟫_ℝ + b i = (f x₀).toReal <;>
      [exact (hyA.2 i hi).le; exact (hyU_i i hi).le]
  have hcl_eq : closure (polyhedralCell f x₀) = P := by
    refine Subset.antisymm (closure_minimal hcell_sub_P hP_poly.isClosed) fun z hz ↦ ?_
    have hlim : Tendsto (fun t : ℝ ↦ AffineMap.lineMap z x₀ t) (𝓝[>] 0) (𝓝 z) :=
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const) |>.congr fun t ↦
          (AffineMap.lineMap_apply_module z x₀ t).symm).tendsto' 0 z
        (AffineMap.lineMap_apply_zero z x₀) |>.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    rw [hcell_eq]; refine ⟨?_, hspan_A ▸ SetLike.mem_coe.mpr (AffineMap.lineMap_mem t hz.2.1 hx₀_S)⟩
    rw [AffineMap.lineMap_apply_module]; refine ⟨fun k hk ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [inner_add_right, real_inner_smul_right]
      nlinarith [(hC ▸ hz.1) k, hx₀_U.1 k hk, sub_pos.mpr ht1]
    · simp only [inner_add_right, real_inner_smul_right]
      nlinarith [hz.2.2 i, hx₀_U.2 i hi, sub_pos.mpr ht1]
  have hspan_P : affineSpan ℝ P = S :=
    le_antisymm (affineSpan_le.mpr fun _ hy ↦ hy.2.1) (affineSpan_mono ℝ hcell_sub_P)
  have hx₀_P : x₀ ∈ P := hcell_sub_P hx₀_cell
  have hri_eq : intrinsicInterior ℝ P = polyhedralCell f x₀ := by
    rw [hcell_eq]; ext y; constructor
    · intro hy_ri; have hyP : y ∈ P := intrinsicInterior_subset hy_ri
      refine ⟨⟨fun k hk ↦ lt_of_le_on_of_mem_intrinsicInterior (fun p hp ↦ (hC ▸ hp.1) k) hy_ri
        hx₀_P (hx₀_U.1 k hk), fun i hi ↦ ?_⟩, hspan_A ▸ hyP.2.1⟩
      have hlt := lt_of_le_on_of_mem_intrinsicInterior (v := a i - a i₀) (r := b i₀ - b i)
        (fun p hp ↦ by rw [inner_sub_left]; linarith [hp.2.2 i]) hy_ri hx₀_P
        (by rw [inner_sub_left]; linarith [hx₀_U.2 i hi])
      rw [inner_sub_left] at hlt; linarith
    · rintro ⟨hyU, hyA⟩; rw [TauCeti.mem_intrinsicInterior_iff_eventually, hspan_P]
      refine ⟨SetLike.mem_coe.mp (hspan_A.symm ▸ hyA), ?_⟩
      filter_upwards [hU_open.mem_nhds hyU] with z hzU hz_span
      exact hcell_sub_P (hcell_eq ▸ ⟨hzU, hspan_A ▸ SetLike.mem_coe.mpr hz_span⟩)
  exact ⟨hcl_eq, hP_poly, hri_eq⟩

private lemma cell_structure {f : EuclideanSpace ℝ ι → EReal} (hf : HasPolyhedralEpigraph f)
    {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f) :
    (∃ U : Set (EuclideanSpace ℝ ι), IsOpen U ∧ Convex ℝ U ∧
      F = U ∩ (affineSpan ℝ F : Set (EuclideanSpace ℝ ι))) ∧
    TauCeti.IsConvexPolyhedron (closure F) ∧ F = intrinsicInterior ℝ (closure F) := by
  obtain ⟨C, r, m, c, d, a, b, hC, hdom, hrepr⟩ := exists_full_repr hf
  obtain ⟨x₀, hx₀, rfl⟩ := hF
  obtain ⟨i₀, hi₀⟩ := exists_active_index a b hrepr (hdom ▸ hx₀)
  obtain ⟨hU, hU_conv, hcell_eq, -, hspan_eq⟩ :=
    cell_open_affineSpan_eq c d a b hC hrepr (hdom ▸ hx₀) hi₀
  obtain ⟨hcl, hP_poly, hri⟩ :=
    cell_closure_intrinsicInterior_eq c d a b hC hrepr (hdom ▸ hx₀) hi₀
  exact ⟨⟨_, hU, hU_conv, hcell_eq.trans (by rw [hspan_eq])⟩, hcl ▸ hP_poly, by rw [hcl, hri]⟩

/-- Under `HasPolyhedralEpigraph f`, the polyhedral partition `polyhedralPartition f` is finite. -/
theorem HasPolyhedralEpigraph.finite_polyhedralPartition {f : EuclideanSpace ℝ ι → EReal}
    (hf : HasPolyhedralEpigraph f) : (polyhedralPartition f).Finite := by
  classical
  obtain ⟨C, r, m, c, d, a, b, hC, hdom, hrepr⟩ := exists_full_repr hf
  let sig (x : EuclideanSpace ℝ ι) : Set (Fin r) × Set (Fin (m + 1)) :=
    ({k | ⟪c k, x⟫_ℝ = d k}, {i | ⟪a i, x⟫_ℝ + b i = (f x).toReal})
  let repCell (s : Set (Fin r) × Set (Fin (m + 1))) : Set (EuclideanSpace ℝ ι) :=
    if h : ∃ x ∈ erealDom f, sig x = s then polyhedralCell f h.choose else ∅
  refine (Set.finite_univ.image repCell).subset fun _ ⟨x, hx, hFx⟩ ↦ ?_
  subst hFx; have hex : ∃ y ∈ erealDom f, sig y = sig x := ⟨x, hx, rfl⟩
  refine ⟨sig x, mem_univ _, ?_⟩; simp only [repCell, hex, ↓reduceDIte]
  exact polyhedralCell_eq_of_mem ⟨hex.choose_spec.1,
    (subdifferential_eq_subdifferential_iff_active_eq c d a b hC hrepr
      (hdom ▸ hex.choose_spec.1) (hdom ▸ hx)).mpr (Prod.ext_iff.mp hex.choose_spec.2)⟩

/-- Under `HasPolyhedralEpigraph f`, every cell `F ∈ polyhedralPartition f` is open in its affine
span. -/
theorem HasPolyhedralEpigraph.exists_isOpen_inter_affineSpan_of_mem_polyhedralPartition
    {f : EuclideanSpace ℝ ι → EReal} (hf : HasPolyhedralEpigraph f)
    {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f) :
    ∃ U : Set (EuclideanSpace ℝ ι), IsOpen U ∧
      F = U ∩ (affineSpan ℝ F : Set (EuclideanSpace ℝ ι)) := by
  obtain ⟨⟨U, hU, -, hFU⟩, -⟩ := cell_structure hf hF; exact ⟨U, hU, hFU⟩

/-- Under `HasPolyhedralEpigraph f`, the closure of every cell `F ∈ polyhedralPartition f` is a
convex polyhedron. -/
theorem HasPolyhedralEpigraph.isConvexPolyhedron_closure_of_mem_polyhedralPartition
    {f : EuclideanSpace ℝ ι → EReal} (hf : HasPolyhedralEpigraph f)
    {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f) :
    TauCeti.IsConvexPolyhedron (closure F) := (cell_structure hf hF).2.1

/-- Under `HasPolyhedralEpigraph f`, every cell `F ∈ polyhedralPartition f` equals the intrinsic
interior of its closure. -/
theorem HasPolyhedralEpigraph.eq_intrinsicInterior_closure_of_mem_polyhedralPartition
    {f : EuclideanSpace ℝ ι → EReal} (hf : HasPolyhedralEpigraph f)
    {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f) :
    F = intrinsicInterior ℝ (closure F) := (cell_structure hf hF).2.2

/-- Under `HasPolyhedralEpigraph f`, every cell `F ∈ polyhedralPartition f` is convex. -/
theorem HasPolyhedralEpigraph.convex_of_mem_polyhedralPartition {f : EuclideanSpace ℝ ι → EReal}
    (hf : HasPolyhedralEpigraph f) {F : Set (EuclideanSpace ℝ ι)}
    (hF : F ∈ polyhedralPartition f) : Convex ℝ F := by
  obtain ⟨⟨U, -, hU_conv, hFU⟩, -⟩ := cell_structure hf hF
  exact hFU ▸ hU_conv.inter (affineSpan ℝ F).convex

/-- Under `HasPolyhedralEpigraph f`, every cell `F ∈ polyhedralPartition f` is Borel measurable. -/
theorem HasPolyhedralEpigraph.measurableSet_of_mem_polyhedralPartition
    {f : EuclideanSpace ℝ ι → EReal} (hf : HasPolyhedralEpigraph f)
    {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f) : MeasurableSet F := by
  obtain ⟨U, hU, hFU⟩ := hf.exists_isOpen_inter_affineSpan_of_mem_polyhedralPartition hF
  rw [hFU, ← (AffineSubspace.isClosed_of_finiteDimensional (affineSpan ℝ F)).closure_eq]
  exact hU.measurableSet.inter isClosed_closure.measurableSet

private lemma image_intrinsicInterior_graph_affine {S : Set (EuclideanSpace ℝ ι)}
    (v : EuclideanSpace ℝ ι) (β : ℝ) :
    Prod.fst '' intrinsicInterior ℝ ((fun y ↦ (y, ⟪v, y⟫_ℝ + β)) '' S) =
      intrinsicInterior ℝ S := by
  let φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × ℝ := fun y ↦ (y, ⟪v, y⟫_ℝ + β)
  let φA : EuclideanSpace ℝ ι →ᵃ[ℝ] EuclideanSpace ℝ ι × ℝ :=
    AffineMap.prod (AffineMap.id ℝ (EuclideanSpace ℝ ι))
      (((innerₗ (EuclideanSpace ℝ ι)).flip v).toAffineMap + AffineMap.const ℝ _ β)
  have hφ_eq : φ = ⇑φA := by ext y <;> [rfl; simp [φ, φA, innerₗ_apply_apply]]
  have hφ_cont : Continuous φ :=
    continuous_id.prodMk ((continuous_const.inner continuous_id).add continuous_const)
  have hspan_im : affineSpan ℝ (φ '' S) = (affineSpan ℝ S).map φA := by
    rw [hφ_eq, AffineSubspace.map_span]
  ext x; constructor
  · rintro ⟨p, hp, rfl⟩; rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hp ⊢
    obtain ⟨hp_span, hp_ev⟩ := hp; rw [hspan_im] at hp_span
    obtain ⟨x', hx'_span, hx'_eq⟩ := hp_span; obtain rfl : x' = p.1 := congrArg Prod.fst hx'_eq
    have hp_phi : p = φ p.1 := by rw [hφ_eq]; exact hx'_eq.symm
    refine ⟨hx'_span, ?_⟩
    filter_upwards [(hφ_cont.tendsto' p.1 p hp_phi.symm).eventually hp_ev] with y hy hy_span
    obtain ⟨z, hzS, hz_eq⟩ := hy (by rw [hspan_im, hφ_eq]; exact ⟨y, hy_span, rfl⟩)
    have hzy : z = y := congrArg Prod.fst hz_eq; rwa [← hzy]
  · intro hx; obtain ⟨hx_span, hx_ev⟩ := TauCeti.mem_intrinsicInterior_iff_eventually.mp hx
    refine ⟨φ x, TauCeti.mem_intrinsicInterior_iff_eventually.mpr
      ⟨by rw [hspan_im, hφ_eq]; exact ⟨x, hx_span, rfl⟩, ?_⟩, rfl⟩
    filter_upwards [(continuous_fst.tendsto' (φ x) x rfl).eventually hx_ev] with p hp hp_span
    rw [hspan_im] at hp_span; obtain ⟨y, hy_span, hy_eq⟩ := hp_span
    obtain rfl : y = p.1 := congrArg Prod.fst hy_eq
    have hp_phi : p = φ p.1 := by rw [hφ_eq]; exact hy_eq.symm
    exact hp_phi ▸ ⟨p.1, hp hy_span, rfl⟩

/-- **Epigraph-face relative-interior projection representation.** For every cell
`F ∈ polyhedralPartition f` of a functional with polyhedral epigraph, there exists a nonempty
convex polyhedral exposed face `F_hat` of `{(x, t) | f x ≤ t}` lying in `{(x, t) | f x = t}` such
that `F = Prod.fst '' intrinsicInterior ℝ F_hat`. -/
theorem HasPolyhedralEpigraph.exists_epigraph_face_proj_intrinsicInterior
    {f : EuclideanSpace ℝ ι → EReal} (hf : HasPolyhedralEpigraph f)
    {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f) :
    ∃ F_hat : Set (EuclideanSpace ℝ ι × ℝ),
      F_hat ⊆ {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ (p.2 : EReal)} ∧
      F_hat.Nonempty ∧ TauCeti.IsConvexPolyhedron F_hat ∧
      IsExposed ℝ {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ (p.2 : EReal)} F_hat ∧
      (∀ p ∈ F_hat, f p.1 = (p.2 : EReal)) ∧ F = Prod.fst '' intrinsicInterior ℝ F_hat := by
  classical
  obtain ⟨C, r, m, c, d, a, b, hC, hdom, hrepr⟩ := exists_full_repr hf
  obtain ⟨x₀, hx₀, rfl⟩ := hF
  have htoReal := (erealDom_and_toReal_of_repr a b hrepr).2
  have hx₀C : x₀ ∈ C := hdom ▸ hx₀
  let M : EuclideanSpace ℝ ι → ℝ := fun z ↦
    Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪a i, z⟫_ℝ + b i
  obtain ⟨i₀, hi₀⟩ := exists_active_index a b hrepr hx₀C
  obtain ⟨-, -, -, -, hspan_A⟩ := cell_open_affineSpan_eq c d a b hC hrepr hx₀C hi₀
  obtain ⟨hcl, -, hri⟩ := cell_closure_intrinsicInterior_eq c d a b hC hrepr hx₀C hi₀
  let D := TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x₀
  have hDne : D.Nonempty := ⟨a i₀, mem_subdifferential_of_active_repr a b hrepr hx₀C hi₀⟩
  obtain ⟨w₀, hw₀_ri⟩ := hDne.intrinsicInterior (TauCeti.convex_subdifferential _ f x₀)
  have hw₀ : w₀ ∈ D := intrinsicInterior_subset hw₀_ri
  let l : (EuclideanSpace ℝ ι × ℝ) →L[ℝ] ℝ :=
    (innerSL ℝ w₀).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) ℝ) -
      ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) ℝ
  let epi : Set (EuclideanSpace ℝ ι × ℝ) := {p | f p.1 ≤ (p.2 : EReal)}
  let F_hat : Set (EuclideanSpace ℝ ι × ℝ) := {p ∈ epi | ∀ q ∈ epi, l q ≤ l p}
  have hp₀_epi : (x₀, M x₀) ∈ epi := by
    change f x₀ ≤ (M x₀ : EReal); rw [hrepr x₀, indMaxAffine]; simp [hx₀C, M]
  have hepi_mem {y : EuclideanSpace ℝ ι} {t : ℝ} (hq : (y, t) ∈ epi) : y ∈ C ∧ M y ≤ t := by
    change f y ≤ (t : EReal) at hq; rw [hrepr y, indMaxAffine] at hq
    split_ifs at hq with h <;> [exact ⟨h, EReal.coe_le_coe_iff.mp hq⟩; simp at hq]
  have hp₀_max : ∀ q ∈ epi, l q ≤ l (x₀, M x₀) := by
    rintro ⟨y, t⟩ hq; obtain ⟨hyC, ht_ge⟩ := hepi_mem hq
    have hw₀_sub := (mem_subdifferential_indMaxAffine_iff a b hrepr hx₀C).mp hw₀ y hyC
    change ⟪w₀, y⟫_ℝ - t ≤ ⟪w₀, x₀⟫_ℝ - M x₀; rw [inner_sub_right] at hw₀_sub; linarith
  have hMy_of_P {y : EuclideanSpace ℝ ι} (hy : y ∈ closure (polyhedralCell f x₀)) :
      y ∈ C ∧ M y = ⟪a i₀, y⟫_ℝ + b i₀ := by
    rw [hcl] at hy
    exact ⟨hy.1, le_antisymm ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ ↦ hy.2.2 i)
      (Finset.le_sup' (fun j ↦ ⟪a j, y⟫_ℝ + b j) (Finset.mem_univ i₀))⟩
  have hF_hat_eq : F_hat = (fun y ↦ (y, ⟪a i₀, y⟫_ℝ + b i₀)) '' closure (polyhedralCell f x₀) := by
    ext ⟨y, t⟩; constructor
    · rintro ⟨hq_epi, hq_max⟩; obtain ⟨hyC, ht_ge⟩ := hepi_mem hq_epi
      have hle_max : ⟪w₀, x₀⟫_ℝ - M x₀ ≤ ⟪w₀, y⟫_ℝ - t := hq_max (x₀, M x₀) hp₀_epi
      have hw₀_sub := (mem_subdifferential_indMaxAffine_iff a b hrepr hx₀C).mp hw₀ y hyC
      rw [inner_sub_right] at hw₀_sub; have ht_eq : t = M y := by linarith
      let g : EuclideanSpace ℝ ι →ᵃ[ℝ] ℝ :=
        AffineMap.const ℝ _ (M y - M x₀) - (innerSL ℝ (y - x₀)).toLinearMap.toAffineMap
      have hg_all : ∀ w ∈ D, ⟪w, y - x₀⟫_ℝ = M y - M x₀ := fun w hw ↦ by
        have hnn : ∀ u ∈ D, 0 ≤ g u := fun u hu ↦ by
          have hu_sub := (mem_subdifferential_indMaxAffine_iff a b hrepr hx₀C).mp hu y hyC
          change 0 ≤ (M y - M x₀) - ⟪y - x₀, u⟫_ℝ; rw [real_inner_comm]; linarith
        have hg0 : g w₀ = 0 := by
          change (M y - M x₀) - ⟪y - x₀, w₀⟫_ℝ = 0; rw [real_inner_comm, inner_sub_right]; linarith
        have h0 := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hnn hw₀_ri hg0 hw
        change (M y - M x₀) - ⟪y - x₀, w⟫_ℝ = 0 at h0; rw [real_inner_comm] at h0; linarith
      have hi_act (i : Fin (m + 1)) (hi : ⟪a i, x₀⟫_ℝ + b i = (f x₀).toReal) :
          ⟪a i, y⟫_ℝ + b i = M y := by
        have h1 := hg_all (a i) (mem_subdifferential_of_active_repr a b hrepr hx₀C hi)
        rw [htoReal x₀ hx₀C] at hi; rw [inner_sub_right] at h1; linarith
      have hyA : y ∈ (affineSpan ℝ (polyhedralCell f x₀) : Set _) := by
        rw [hspan_A]; refine ⟨fun k hk ↦ ?_, fun i hi ↦ (hi_act i hi).trans (hi_act i₀ hi₀).symm⟩
        have hck : w₀ + c k ∈ D := by
          rw [mem_subdifferential_indMaxAffine_iff a b hrepr hx₀C]
          intro z hz; have h1 := (mem_subdifferential_indMaxAffine_iff a b hrepr hx₀C).mp hw₀ z hz
          have hzk : ⟪c k, z⟫_ℝ ≤ d k := (hC ▸ hz) k
          rw [inner_add_left, inner_sub_right (c k), hk]; linarith
        have h1 := hg_all (w₀ + c k) hck; have h2 := hg_all w₀ hw₀
        rw [inner_add_left, inner_sub_right (c k), hk] at h1; linarith
      have hMy_i₀ : M y = ⟪a i₀, y⟫_ℝ + b i₀ := (hi_act i₀ hi₀).symm
      refine ⟨y, hcl.symm ▸ ⟨hyC, hyA, fun i ↦ hMy_i₀ ▸ Finset.le_sup'
        (fun j ↦ ⟪a j, y⟫_ℝ + b j) (Finset.mem_univ i)⟩, ?_⟩
      ext <;> [rfl; (dsimp only; rw [ht_eq, hMy_i₀])]
    · rintro ⟨y, hyP, hpt⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpt
      obtain ⟨hyC, hMy_i₀⟩ := hMy_of_P hyP
      have hy_epi : (y, ⟪a i₀, y⟫_ℝ + b i₀) ∈ epi := by
        change f y ≤ _; rw [hrepr y, indMaxAffine]
        simp only [hyC, ↓reduceIte, EReal.coe_le_coe_iff]; exact hMy_i₀.le
      have hl_on_cl : y ∈ {z | l (z, ⟪a i₀, z⟫_ℝ + b i₀) = l (x₀, M x₀)} := by
        refine closure_minimal (fun z hz ↦ ?_)
          (isClosed_eq (l.continuous.comp (continuous_id.prodMk
            ((continuous_const.inner continuous_id).add continuous_const))) continuous_const) hyP
        obtain ⟨hzC, hMz_i₀⟩ := hMy_of_P (subset_closure hz)
        have hw₀_z : w₀ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f z :=
          hz.2.symm ▸ hw₀
        have h1 := (mem_subdifferential_indMaxAffine_iff a b hrepr hx₀C).mp hw₀ z hzC
        have h2 := (mem_subdifferential_indMaxAffine_iff a b hrepr hzC).mp hw₀_z x₀ hx₀C
        change ⟪w₀, z⟫_ℝ - (⟪a i₀, z⟫_ℝ + b i₀) = ⟪w₀, x₀⟫_ℝ - M x₀
        rw [inner_sub_right] at h1 h2; linarith
      exact ⟨hy_epi, fun q hq ↦ (hp₀_max q hq).trans_eq hl_on_cl.symm⟩
  let g_exp : (EuclideanSpace ℝ ι × ℝ) →ᴬ[ℝ] ℝ :=
    ContinuousAffineMap.const ℝ _ (l (x₀, M x₀)) - l.toContinuousAffineMap
  have hF_hat_poly : TauCeti.IsConvexPolyhedron F_hat := by
    have heq : F_hat = epi ∩ {p | g_exp p ≤ 0} := by
      ext p; simp only [F_hat, mem_inter_iff, mem_ofPred_eq]; refine and_congr_right fun _ ↦ ?_
      change (∀ q ∈ epi, l q ≤ l p) ↔ l (x₀, M x₀) - l p ≤ 0
      exact ⟨fun h ↦ sub_nonpos.mpr (h _ hp₀_epi),
        fun h q hq ↦ (hp₀_max q hq).trans (sub_nonpos.mp h)⟩
    exact heq ▸ hf.2.inter (TauCeti.isConvexPolyhedron_setOf_le g_exp)
  have hF_hat_graph : ∀ p ∈ F_hat, f p.1 = (p.2 : EReal) := by
    intro p hp; rw [hF_hat_eq] at hp; obtain ⟨y, hyP, rfl⟩ := hp
    obtain ⟨hyC, hMy_i₀⟩ := hMy_of_P hyP
    rw [hrepr y, indMaxAffine]; simp only [hyC, ↓reduceIte, EReal.coe_eq_coe_iff]; exact hMy_i₀
  exact ⟨F_hat, fun _ hp ↦ hp.1, ⟨(x₀, M x₀), hp₀_epi, hp₀_max⟩, hF_hat_poly, fun _ ↦ ⟨l, rfl⟩,
    hF_hat_graph, by rw [hF_hat_eq, image_intrinsicInterior_graph_affine, hcl, hri]⟩

/-- **Equivalence between subdifferential cells and projected relative interiors of epigraph
faces.** Under `HasPolyhedralEpigraph f`, `F ∈ polyhedralPartition f` holds if and only if `F` is
the first-coordinate projection of `intrinsicInterior ℝ F_hat` for a nonempty exposed face `F_hat`
of the epigraph `{(x, t) | f x ≤ t}` contained in the graph `{(x, t) | f x = t}`. -/
theorem HasPolyhedralEpigraph.mem_polyhedralPartition_iff_exists_epigraph_face
    {f : EuclideanSpace ℝ ι → EReal} (hf : HasPolyhedralEpigraph f)
    {F : Set (EuclideanSpace ℝ ι)} :
    F ∈ polyhedralPartition f ↔
      ∃ F_hat : Set (EuclideanSpace ℝ ι × ℝ),
        F_hat.Nonempty ∧ IsExposed ℝ {p : EuclideanSpace ℝ ι × ℝ | f p.1 ≤ (p.2 : EReal)} F_hat ∧
        (∀ p ∈ F_hat, f p.1 = (p.2 : EReal)) ∧ F = Prod.fst '' intrinsicInterior ℝ F_hat := by
  constructor
  · intro hF
    obtain ⟨F_hat, _, hne, _, hexp, hgr, hproj⟩ :=
      hf.exists_epigraph_face_proj_intrinsicInterior hF
    exact ⟨F_hat, hne, hexp, hgr, hproj⟩
  · rintro ⟨F_hat, hne, hexp, hgr, rfl⟩
    obtain ⟨p₀, hp₀_ri⟩ := hne.intrinsicInterior (hexp.convex hf.2.convex)
    have hp₀_F : p₀ ∈ F_hat := intrinsicInterior_subset hp₀_ri
    let x₀ := p₀.1
    have hx₀_dom : x₀ ∈ erealDom f := by
      rw [mem_erealDom_iff, hgr p₀ hp₀_F]; exact EReal.coe_ne_top _
    obtain ⟨F_hat₀, hF₀_sub, _, _, hF₀_exp, hF₀_gr, hF₀_proj⟩ :=
      hf.exists_epigraph_face_proj_intrinsicInterior ⟨x₀, hx₀_dom, rfl⟩
    obtain ⟨q₀, hq₀_ri, hq₀_fst⟩ := hF₀_proj ▸ mem_polyhedralCell_self hx₀_dom
    have hq₀_snd : q₀.2 = p₀.2 := EReal.coe_eq_coe_iff.mp <|
      (hF₀_gr q₀ (intrinsicInterior_subset hq₀_ri)).symm.trans (hq₀_fst.symm ▸ hgr p₀ hp₀_F)
    have hp₀_ri₀ : p₀ ∈ intrinsicInterior ℝ F_hat₀ := (Prod.ext hq₀_fst hq₀_snd) ▸ hq₀_ri
    have hp₀_F₀ : p₀ ∈ F_hat₀ := intrinsicInterior_subset hp₀_ri₀
    have h₁ : F_hat₀ ∩ F_hat = F_hat :=
      (hF₀_exp.inter_of_subset hexp.subset).eq_of_mem_intrinsicInterior ⟨hp₀_F₀, hp₀_F⟩ hp₀_ri
    have h₂ : F_hat ∩ F_hat₀ = F_hat₀ :=
      (hexp.inter_of_subset hF₀_sub).eq_of_mem_intrinsicInterior ⟨hp₀_F, hp₀_F₀⟩ hp₀_ri₀
    rw [← h₁, Set.inter_comm, h₂, ← hF₀_proj]; exact ⟨x₀, hx₀_dom, rfl⟩
end PolyhedralPartition

/-! ### Constant cell subdifferential, orthogonality, and orthogonal-complement ball -/

section ConstantSubdifferential
variable {ι : Type*} [Fintype ι]

/-- The common subdifferential `∂f_F = ⋃ x ∈ F, ∂f(x)` of `f` over a subset `F`. -/
def cellSubdiff (f : EuclideanSpace ℝ ι → EReal) (F : Set (EuclideanSpace ℝ ι)) :
    Set (EuclideanSpace ℝ ι) :=
  ⋃ x ∈ F, TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x

/-- Definitional unfolding of `Papers.arxiv_2302_07012.cellSubdiff`. -/
theorem cellSubdiff_def (f : EuclideanSpace ℝ ι → EReal) (F : Set (EuclideanSpace ℝ ι)) :
    cellSubdiff f F = ⋃ x ∈ F, TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x := by rfl

@[simp, grind =]
theorem mem_cellSubdiff_iff {f : EuclideanSpace ℝ ι → EReal}
    {F : Set (EuclideanSpace ℝ ι)} {v : EuclideanSpace ℝ ι} :
    v ∈ cellSubdiff f F ↔
      ∃ x ∈ F, v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x := by
  simp only [cellSubdiff, mem_iUnion, exists_prop]

/-- For every cell `F ∈ polyhedralPartition f` and `x ∈ F`, `cellSubdiff f F = ∂f(x)`. -/
theorem cellSubdiff_eq_subdifferential {f : EuclideanSpace ℝ ι → EReal}
    {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ F) :
    cellSubdiff f F = TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x := by
  obtain ⟨x₀, -, rfl⟩ := hF; ext v; rw [mem_cellSubdiff_iff]
  exact ⟨fun ⟨_, hy, hv⟩ ↦ hy.2.trans hx.2.symm ▸ hv, fun hv ↦ ⟨x, hx, hv⟩⟩

/-- **Constant cell subdifferential and orthogonal affine slope** relative to an explicit indicator
plus max-affine presentation `(C, a, b)` of `f`: on every cell `F ∈ polyhedralPartition f`, some
active gradient `d ∈ ({0} ∪ Set.range a) ∩ cellSubdiff f F` and intercept `b₀ : ℝ` make `f` equal
`x ↦ ⟪d, x⟫ + b₀` on `F`, align `cellSubdiff f F - d` orthogonally to `vectorSpan ℝ F`, and
annihilate every local coordinate image `F_j u` keeping `x_j + F_j u ∈ F`. -/
theorem exists_active_grad_orthogonal_on_cell_of_repr {f : EuclideanSpace ℝ ι → EReal}
    {C : Set (EuclideanSpace ℝ ι)} {m : ℕ} (a : Fin (m + 1) → EuclideanSpace ℝ ι)
    (b : Fin (m + 1) → ℝ) (hC_poly : TauCeti.IsConvexPolyhedron C)
    (hrepr : ∀ x, f x = by
      classical exact if x ∈ C then
        ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪a i, x⟫_ℝ + b i : ℝ) : EReal) else ⊤)
    {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f) :
    ∃ d ∈ cellSubdiff f F, d ∈ ({0} : Set (EuclideanSpace ℝ ι)) ∪ Set.range a ∧
      ∃ b₀ : ℝ,
        (∀ x ∈ F, f x = ((⟪d, x⟫_ℝ + b₀ : ℝ) : EReal)) ∧
        (∀ v ∈ cellSubdiff f F, ∀ w ∈ vectorSpan ℝ F, ⟪v - d, w⟫_ℝ = 0) ∧
        (∀ (x_j : EuclideanSpace ℝ ι), x_j ∈ F → ∀ (q : ℕ)
          (F_j : EuclideanSpace ℝ (Fin q) →ₗ[ℝ] EuclideanSpace ℝ ι)
          (U : Set (EuclideanSpace ℝ (Fin q))),
          (∀ u ∈ U, x_j + F_j u ∈ F) →
          ∀ u ∈ U, (fun v ↦ ⟪v - d, F_j u⟫_ℝ) '' cellSubdiff f F = {0}) := by
  classical
  obtain ⟨r, c, d_vec, hC⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp hC_poly
  obtain ⟨x₀, hx₀_dom, rfl⟩ := hF
  obtain ⟨hdom, htoReal⟩ := erealDom_and_toReal_of_repr a b hrepr
  have hx₀C : x₀ ∈ C := hdom ▸ hx₀_dom
  obtain ⟨i₀, hi₀_act⟩ := exists_active_index a b hrepr hx₀C
  have hx₀_cell : x₀ ∈ polyhedralCell f x₀ := mem_polyhedralCell_self hx₀_dom
  have hd_mem : a i₀ ∈ cellSubdiff f (polyhedralCell f x₀) :=
    mem_cellSubdiff_iff.mpr ⟨x₀, hx₀_cell,
      mem_subdifferential_of_active_repr a b hrepr hx₀C hi₀_act⟩
  have hval : ∀ x ∈ polyhedralCell f x₀, f x = ((⟪a i₀, x⟫_ℝ + b i₀ : ℝ) : EReal) := by
    intro x hx; have hxC : x ∈ C := hdom ▸ hx.1
    obtain ⟨-, hi_eq⟩ :=
      (subdifferential_eq_subdifferential_iff_active_eq c d_vec a b hC hrepr hxC hx₀C).mp hx.2
    rw [Set.ext_iff] at hi_eq
    have hi₀_x : ⟪a i₀, x⟫_ℝ + b i₀ = (f x).toReal := (hi_eq i₀).mpr hi₀_act
    rw [htoReal x hxC] at hi₀_x
    rw [hrepr x]; simp only [hxC, ↓reduceIte, EReal.coe_eq_coe_iff]; exact hi₀_x.symm
  have horth : ∀ v ∈ cellSubdiff f (polyhedralCell f x₀),
      ∀ w ∈ vectorSpan ℝ (polyhedralCell f x₀), ⟪v - a i₀, w⟫_ℝ = 0 := fun v hv ↦ by
    have hdiff : ∀ x ∈ polyhedralCell f x₀, ∀ y ∈ polyhedralCell f x₀,
        ⟪v - a i₀, y - x⟫_ℝ = 0 := fun x hx y hy ↦ by
      have hvx : v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x := by
        rwa [← cellSubdiff_eq_subdifferential ⟨x₀, hx₀_dom, rfl⟩ hx]
      have hvy : v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f y := by
        rwa [← cellSubdiff_eq_subdifferential ⟨x₀, hx₀_dom, rfl⟩ hy]
      have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ _) hvx hy.1
      have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ _) hvy hx.1
      rw [hval x hx, hval y hy, EReal.toReal_coe, EReal.toReal_coe, innerₗ_apply_apply] at h1 h2
      rw [real_inner_comm v (y - x), inner_sub_right] at h1
      rw [real_inner_comm v (x - y), inner_sub_right] at h2
      rw [inner_sub_left, inner_sub_right, inner_sub_right]; linarith
    let L : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ := (innerₗ (EuclideanSpace ℝ ι)).flip (v - a i₀)
    have hker : polyhedralCell f x₀ -ᵥ polyhedralCell f x₀ ⊆ (LinearMap.ker L : Set _) := by
      rintro _ ⟨y, hy, x, hx, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, L, LinearMap.flip_apply,
        innerₗ_apply_apply, real_inner_comm, vsub_eq_sub]; exact hdiff x hx y hy
    intro w hw; have hw_ker : ⟪w, v - a i₀⟫_ℝ = 0 := Submodule.span_le.mpr hker hw
    rwa [real_inner_comm]
  refine ⟨a i₀, hd_mem, Or.inr ⟨i₀, rfl⟩, b i₀, hval, horth, fun x_j hx_j q F_j U hU u hu ↦ ?_⟩
  refine Subset.antisymm ?_ (by rintro _ rfl; exact ⟨a i₀, hd_mem, by simp⟩)
  rintro _ ⟨v, hv, rfl⟩
  have hmem_vs : F_j u ∈ vectorSpan ℝ (polyhedralCell f x₀) := by
    rw [show F_j u = (x_j + F_j u) -ᵥ x_j by simp [vsub_eq_sub]]
    exact vsub_mem_vectorSpan ℝ (hU u hu) hx_j
  exact Set.mem_singleton_iff.mpr (horth v hv (F_j u) hmem_vs)

/-- **Constant cell subdifferential and orthogonal affine slope.** Under `HasPolyhedralEpigraph f`,
for every cell `F ∈ polyhedralPartition f` there exist `d ∈ cellSubdiff f F` and `b₀ : ℝ` such that
`f` restricts to `x ↦ ⟪d, x⟫ + b₀` on `F`, `cellSubdiff f F - d` is orthogonal to `vectorSpan ℝ F`,
and `(fun v ↦ ⟪v - d, F_j u⟫) '' cellSubdiff f F = {0}` whenever `x_j ∈ F` and `x_j + F_j u ∈ F`. -/
theorem exists_active_grad_orthogonal_on_cell {f : EuclideanSpace ℝ ι → EReal}
    (hf : HasPolyhedralEpigraph f) {F : Set (EuclideanSpace ℝ ι)}
    (hF : F ∈ polyhedralPartition f) :
    ∃ d ∈ cellSubdiff f F, ∃ b₀ : ℝ,
      (∀ x ∈ F, f x = ((⟪d, x⟫_ℝ + b₀ : ℝ) : EReal)) ∧
      (∀ v ∈ cellSubdiff f F, ∀ w ∈ vectorSpan ℝ F, ⟪v - d, w⟫_ℝ = 0) ∧
      (∀ (x_j : EuclideanSpace ℝ ι), x_j ∈ F → ∀ (q : ℕ)
        (F_j : EuclideanSpace ℝ (Fin q) →ₗ[ℝ] EuclideanSpace ℝ ι)
        (U : Set (EuclideanSpace ℝ (Fin q))),
        (∀ u ∈ U, x_j + F_j u ∈ F) →
        ∀ u ∈ U, (fun v ↦ ⟪v - d, F_j u⟫_ℝ) '' cellSubdiff f F = {0}) := by
  obtain ⟨C, m, a, b, hC_poly, _, hrepr⟩ :=
    hasPolyhedralEpigraph_iff_exists_indicator_maxAffine.mp hf
  obtain ⟨d, hd_mem, -, b₀, hval, horth, hparam⟩ :=
    exists_active_grad_orthogonal_on_cell_of_repr a b hC_poly hrepr hF
  exact ⟨d, hd_mem, b₀, hval, horth, hparam⟩

/-- **Full-dimensional orthogonal-complement span and ball inclusion.**
For `HasPolyhedralEpigraph f`, `F ∈ polyhedralPartition f`, and `d ∈ cellSubdiff f F`, the set
`(· - d) '' cellSubdiff f F` lies in `(vectorSpan ℝ F)ᗮ`, spans `(vectorSpan ℝ F)ᗮ`, and contains a
closed ball of positive radius inside `(vectorSpan ℝ F)ᗮ`. -/
theorem sub_cellSubdiff_span_and_ball {f : EuclideanSpace ℝ ι → EReal}
    (hf : HasPolyhedralEpigraph f) {F : Set (EuclideanSpace ℝ ι)} (hF : F ∈ polyhedralPartition f)
    {d : EuclideanSpace ℝ ι} (hd : d ∈ cellSubdiff f F) :
    ((fun v ↦ v - d) '' cellSubdiff f F ⊆ ((vectorSpan ℝ F)ᗮ : Set (EuclideanSpace ℝ ι))) ∧
    Submodule.span ℝ ((fun v ↦ v - d) '' cellSubdiff f F) = (vectorSpan ℝ F)ᗮ ∧
    ∃ v₀ ∈ (vectorSpan ℝ F)ᗮ, ∃ r > 0,
      {w : EuclideanSpace ℝ ι | w ∈ (vectorSpan ℝ F)ᗮ ∧ ‖w - v₀‖ ≤ r} ⊆
        (fun v ↦ v - d) '' cellSubdiff f F := by
  classical
  set S : Set (EuclideanSpace ℝ ι) := (fun v ↦ v - d) '' cellSubdiff f F
  obtain ⟨d₀, -, _, -, horth₀, -⟩ := exists_active_grad_orthogonal_on_cell hf hF
  have hS_sub : S ⊆ ((vectorSpan ℝ F)ᗮ : Set (EuclideanSpace ℝ ι)) := by
    rintro _ ⟨v, hv, rfl⟩; rw [SetLike.mem_coe, Submodule.mem_orthogonal']
    intro w hw; dsimp only; rw [show v - d = (v - d₀) - (d - d₀) by abel, inner_sub_left]
    linarith [horth₀ v hv w hw, horth₀ d hd w hw]
  have ⟨x₀, hx₀_dom, hcell_F⟩ := hF
  have hx₀_F : x₀ ∈ F := hcell_F ▸ mem_polyhedralCell_self hx₀_dom
  have hspan_eq : Submodule.span ℝ S = (vectorSpan ℝ F)ᗮ := by
    refine le_antisymm (Submodule.span_le.mpr hS_sub) ?_
    obtain ⟨C, r, m, c, d_vec, a, b, hC, hdom, hrepr⟩ := exists_full_repr hf
    have hx₀C : x₀ ∈ C := hdom ▸ hx₀_dom
    obtain ⟨i₀, hi₀⟩ := exists_active_index a b hrepr hx₀C
    obtain ⟨-, -, -, hspan_mk, -⟩ := cell_open_affineSpan_eq c d_vec a b hC hrepr hx₀C hi₀
    have hvs_eq : vectorSpan ℝ F = (Submodule.span ℝ
        (c '' {k | ⟪c k, x₀⟫_ℝ = d_vec k} ∪
          (fun i ↦ a i - a i₀) '' {i | ⟪a i, x₀⟫_ℝ + b i = (f x₀).toReal}))ᗮ := by
      rw [← hcell_F, ← direction_affineSpan, hspan_mk, AffineSubspace.direction_mk']
    rw [hvs_eq, Submodule.orthogonal_orthogonal]
    have hcell_sub := cellSubdiff_eq_subdifferential hF hx₀_F
    have hd_x₀ := (mem_subdifferential_indMaxAffine_iff a b hrepr hx₀C).mp (hcell_sub ▸ hd)
    refine Submodule.span_le.mpr ?_
    rintro g (⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩)
    · have hc_mem : d + c k ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x₀ := by
        rw [mem_subdifferential_indMaxAffine_iff a b hrepr hx₀C]
        intro z hz; have hzk : ⟪c k, z⟫_ℝ ≤ d_vec k := (hC ▸ hz) k
        have hk' : ⟪c k, x₀⟫_ℝ = d_vec k := hk
        rw [inner_add_left, inner_sub_right (c k), hk']; linarith [hd_x₀ z hz]
      exact Submodule.subset_span ⟨d + c k, hcell_sub.symm ▸ hc_mem, add_sub_cancel_left d (c k)⟩
    · have hai : a i - d ∈ Submodule.span ℝ S := Submodule.subset_span
        ⟨a i, hcell_sub.symm ▸ mem_subdifferential_of_active_repr a b hrepr hx₀C hi, rfl⟩
      have hai₀ : a i₀ - d ∈ Submodule.span ℝ S := Submodule.subset_span
        ⟨a i₀, hcell_sub.symm ▸ mem_subdifferential_of_active_repr a b hrepr hx₀C hi₀, rfl⟩
      have hdiff_mem := Submodule.sub_mem _ hai hai₀
      rw [sub_sub_sub_cancel_right] at hdiff_mem; exact SetLike.mem_coe.mpr hdiff_mem
  have h0S : (0 : EuclideanSpace ℝ ι) ∈ S := ⟨d, hd, sub_self d⟩
  have hS_conv : Convex ℝ S := by
    let tr : EuclideanSpace ℝ ι →ᵃ[ℝ] EuclideanSpace ℝ ι :=
      AffineMap.id ℝ _ - AffineMap.const ℝ _ d
    rw [show S = ⇑tr '' cellSubdiff f F from rfl, cellSubdiff_eq_subdifferential hF hx₀_F]
    exact (TauCeti.convex_subdifferential (innerₗ (EuclideanSpace ℝ ι)) f x₀).affine_image tr
  have haff_S : ∀ w : EuclideanSpace ℝ ι, w ∈ affineSpan ℝ S ↔ w ∈ (vectorSpan ℝ F)ᗮ := by
    have hvs_S : vectorSpan ℝ S = (vectorSpan ℝ F)ᗮ := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ h0S,
        show (· -ᵥ (0 : EuclideanSpace ℝ ι)) '' S = S by ext z; simp [vsub_eq_sub], hspan_eq]
    intro w; have h0_aff : (0 : EuclideanSpace ℝ ι) ∈ affineSpan ℝ S := subset_affineSpan ℝ S h0S
    rw [← hvs_S, ← direction_affineSpan]
    exact ⟨fun hw ↦ by simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hw h0_aff,
      fun hw ↦ by simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hw h0_aff⟩
  have hSne : S.Nonempty := ⟨0, h0S⟩
  obtain ⟨v₀, hv₀_ri⟩ := hSne.intrinsicInterior hS_conv
  obtain ⟨hv₀_span, hv₀_ev⟩ := TauCeti.mem_intrinsicInterior_iff_eventually.mp hv₀_ri
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hv₀_ev
  refine ⟨hS_sub, hspan_eq, v₀, (haff_S v₀).mp hv₀_span, ε / 2, half_pos hε_pos, ?_⟩
  rintro w ⟨hw_orth, hw_norm⟩
  refine hε ?_ ((haff_S w).mpr hw_orth)
  rw [dist_eq_norm]; exact hw_norm.trans_lt (half_lt_self hε_pos)
end ConstantSubdifferential

end Papers.arxiv_2302_07012
