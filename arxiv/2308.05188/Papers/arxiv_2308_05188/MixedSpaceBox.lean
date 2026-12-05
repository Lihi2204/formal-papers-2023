/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murray Child, Martin Widmer, "On Mahler's
   inequality and small integral generators of totally complex number fields", arXiv:2308.05188,
   https://arxiv.org/abs/2308.05188, DOI: https://doi.org/10.4064/aa230601-18-9. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.NumberTheory.Height.MahlerMeasure

import Mathlib.FieldTheory.PrimitiveElement
import TauCeti.NumberTheory.NumberField.Index.PowerBasis
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.PowerBasis

/-!
# Minkowski Mixed-Space Lattice Box Lemma and Embedding Product Identities

This module provides the Minkowski mixed-space lattice box existence lemma (`main.tex`, line 676)
and the complex-embedding product identities for Mahler measure and discriminant of minimal
polynomials of integral generators (`main.tex`, lines 698–710) used in Section 3 of Murray Child
and Martin Widmer, *On Mahler's inequality and small integral generators of totally complex number
fields* (`arXiv:2308.05188`, `main.tex`).

## Main declarations

* `Papers.arxiv_2308_05188.IntegralGenBounds.exists_ringOfIntegers_in_mixedSpace_box`:
  existence of $c_\Lambda \ge 1$ such that every open axis-parallel box of side length
  $c \ge c_\Lambda$ in `NumberField.mixedEmbedding.mixedSpace K` contains
  $\boldsymbol{\sigma}(\alpha)$ for some $\alpha \in \mathcal{O}_K$ (`main.tex`, line 676).
* `Papers.arxiv_2308_05188.IntegralGenBounds.adjoin_eq_top_of_pairwise_complexEmbedding_ne`:
  separating complex embeddings implies $\mathbb{Q}(\alpha) = K$ (`main.tex`, line 698).
* `Papers.arxiv_2308_05188.IntegralGenBounds.mahlerMeasure_eq_prod_complexEmbedding`:
  $M(f_{\alpha,\mathbb{Z}}) = \prod_{\varphi : K \hookrightarrow \mathbb{C}}
  \max(1, |\varphi(\alpha)|)$ (`main.tex`, line 710).
* `Papers.arxiv_2308_05188.IntegralGenBounds.abs_discr_primitiveMinpoly_eq_prod_offDiag`:
  $|\Delta_{f_{\alpha,\mathbb{Z}}}| = \prod_{\varphi \ne \psi} |\varphi(\alpha) - \psi(\alpha)|$
  (`main.tex`, line 702).
-/

public section

namespace Papers.arxiv_2308_05188

namespace IntegralGenBounds

open Polynomial NumberField NumberField.InfinitePlace Module
open scoped NumberField IntermediateField ComplexConjugate

section MixedSpaceBox

/-- **Lattice points in axis-parallel boxes (`main.tex`, line 676)**: for every number field `K`,
there exists a constant $c_\Lambda \ge 1$ depending only on `K` such that whenever $c \ge c_\Lambda$
and `low : mixedEmbedding.index K → ℝ` specifies lower endpoints in the standard real coordinates
of $\mathbb{R}^r \times \mathbb{C}^s$, there exists $\alpha \in \mathcal{O}_K$ whose Minkowski
image lies strictly inside $\prod_\kappa (\mathrm{low}(\kappa), \mathrm{low}(\kappa) + c)$. -/
theorem exists_ringOfIntegers_in_mixedSpace_box (K : Type*) [Field K] [NumberField K] :
    ∃ cΛ : ℝ, 1 ≤ cΛ ∧
      ∀ {c : ℝ}, cΛ ≤ c → ∀ low : mixedEmbedding.index K → ℝ,
        ∃ α : 𝓞 K, ∀ κ : mixedEmbedding.index K,
          low κ < (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (α : K)) κ ∧
            (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (α : K)) κ < low κ + c := by
  classical
  let b := mixedEmbedding.latticeBasis K
  let std := mixedEmbedding.stdBasis K
  let R : ℝ :=
    ∑ κ : mixedEmbedding.index K,
      ∑ i : Free.ChooseBasisIndex ℤ (𝓞 K), |std.repr (b i) κ|
  have hR_nn : 0 ≤ R :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨2 * R + 2, by linarith, fun {c} hc low ↦ ?_⟩
  let z : mixedEmbedding.mixedSpace K :=
    std.repr.symm (Finsupp.equivFunOnFinite.symm fun κ ↦ low κ + c / 2)
  have hz_repr : ∀ κ : mixedEmbedding.index K, std.repr z κ = low κ + c / 2 := fun κ ↦ by
    simp [z]
  let m := ZSpan.floor b z
  have hm_mem : (m : mixedEmbedding.mixedSpace K) ∈ mixedEmbedding.integerLattice K := by
    rw [← mixedEmbedding.span_latticeBasis K]
    exact m.2
  obtain ⟨α, hα_eq⟩ := hm_mem
  have hα_mixed : mixedEmbedding K (α : K) = (m : mixedEmbedding.mixedSpace K) := by
    simpa [RingOfIntegers.coe_eq_algebraMap] using hα_eq
  refine ⟨α, fun κ ↦ ?_⟩
  rw [hα_mixed]
  have hfract_eq : z - (m : mixedEmbedding.mixedSpace K) = ZSpan.fract b z := rfl
  have hdiff_le : |std.repr (ZSpan.fract b z) κ| ≤ R := by
    conv_lhs => rw [← b.sum_repr (ZSpan.fract b z)]
    have hlin : std.repr (∑ i, (b.repr (ZSpan.fract b z) i) • b i) κ =
        ∑ i, b.repr (ZSpan.fract b z) i * std.repr (b i) κ := by
      simp [map_sum, map_smul]
    rw [hlin]
    calc |∑ i, b.repr (ZSpan.fract b z) i * std.repr (b i) κ|
        ≤ ∑ i, |b.repr (ZSpan.fract b z) i * std.repr (b i) κ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |std.repr (b i) κ| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, ZSpan.repr_fract_apply]
          have hf0 : 0 ≤ Int.fract (b.repr z i) := Int.fract_nonneg _
          have hf1 : Int.fract (b.repr z i) ≤ 1 := (Int.fract_lt_one _).le
          have habs1 : |Int.fract (b.repr z i)| ≤ 1 := by
            rw [abs_of_nonneg hf0]; exact hf1
          exact mul_le_of_le_one_left (abs_nonneg _) habs1
      _ ≤ R := by
          exact Finset.single_le_sum
            (f := fun κ' ↦ ∑ i, |std.repr (b i) κ'|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ κ)
  have hsub_repr : std.repr (ZSpan.fract b z) κ =
      (low κ + c / 2) - std.repr (m : mixedEmbedding.mixedSpace K) κ := by
    rw [← hfract_eq, map_sub, Finsupp.coe_sub, Pi.sub_apply, hz_repr]
  rw [hsub_repr] at hdiff_le
  have hlt : |(low κ + c / 2) - std.repr (m : mixedEmbedding.mixedSpace K) κ| < c / 2 := by
    linarith
  have habs := abs_lt.mp hlt
  exact ⟨by linarith, by linarith⟩

end MixedSpaceBox

section EmbeddingBridge

/-- If the complex embeddings of `K` take pairwise distinct values at `α : K`, then
$\mathbb{Q}(\alpha) = K$ (`main.tex`, line 698). -/
theorem adjoin_eq_top_of_pairwise_complexEmbedding_ne {K : Type*} [Field K] [NumberField K]
    {α : K} (hsep : ∀ φ ψ : K →+* ℂ, φ ≠ ψ → φ α ≠ ψ α) :
    ℚ⟮α⟯ = ⊤ := by
  classical
  rw [Field.primitive_element_iff_minpoly_natDegree_eq]
  apply le_antisymm (minpoly.natDegree_le α)
  have hx : IsIntegral ℚ α := IsIntegral.of_finite ℚ α
  let pC : ℂ[X] := (minpoly ℚ α).map (algebraMap ℚ ℂ)
  have hpC_mon : pC.Monic := (minpoly.monic hx).map (algebraMap ℚ ℂ)
  have hinj : Function.Injective (fun φ : K →+* ℂ ↦ φ α) :=
    fun φ ψ h ↦ by_contra fun hne ↦ hsep φ ψ hne h
  have hsub : Finset.univ.image (fun φ : K →+* ℂ ↦ φ α) ⊆ pC.roots.toFinset := by
    intro z hz
    obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset]
    exact (NumberField.mem_roots_map_minpoly_iff α (φ α)).mpr ⟨φ, rfl⟩
  calc finrank ℚ K
      = Fintype.card (K →+* ℂ) := (Embeddings.card K ℂ).symm
    _ = (Finset.univ.image (fun φ : K →+* ℂ ↦ φ α)).card :=
        (Finset.card_image_of_injective Finset.univ hinj).symm
    _ ≤ pC.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card pC.roots := Multiset.toFinset_card_le _
    _ ≤ pC.natDegree := card_roots' pC
    _ = (minpoly ℚ α).natDegree := (minpoly.monic hx).natDegree_map (algebraMap ℚ ℂ)

private lemma primitiveMinpoly_coe_ringOfIntegers {K : Type*} [Field K] [NumberField K] (α : 𝓞 K) :
    TauCeti.primitiveMinpoly (α : K) = minpoly ℤ α := by
  rw [TauCeti.primitiveMinpoly_eq_minpoly_int α.isIntegral_coe, RingOfIntegers.minpoly_coe]

/-- For an integral generator $\alpha \in \mathcal{O}_K$ (`ℚ⟮(α : K)⟯ = ⊤`),
$M(f_{\alpha,\mathbb{Z}}) = \prod_{\varphi : K \hookrightarrow \mathbb{C}}
\max(1, |\varphi(\alpha)|)$ (`main.tex`, line 710). -/
theorem mahlerMeasure_eq_prod_complexEmbedding {K : Type*} [Field K] [NumberField K]
    {α : 𝓞 K} (hα : ℚ⟮(α : K)⟯ = ⊤) :
    TauCeti.mahlerMeasure (α : K) = ∏ φ : K →+* ℂ, max 1 ‖φ (α : K)‖ := by
  classical
  let θ : TauCeti.NumberField.IntegralPrimitiveElement K :=
    ⟨α, (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun x _ ↦ IsAlgebraic.of_finite ℚ x)).mp hα⟩
  have hθ : (θ.1 : K) = (α : K) := rfl
  have hcard : Fintype.card (Fin θ.powerBasis.dim) = Fintype.card (K →+* ℂ) := by
    rw [Fintype.card_fin, ← θ.powerBasis.finrank, Embeddings.card K ℂ]
  let e : Fin θ.powerBasis.dim ≃ (K →+* ℂ) := Fintype.equivOfCardEq hcard
  let eAlg : Fin θ.powerBasis.dim ≃ (K →ₐ[ℚ] ℂ) := e.trans (RingHom.equivRatAlgHom K ℂ)
  have hroots := PowerBasis.roots_map_minpoly_eq_map_algHom θ.powerBasis eAlg
  rw [θ.powerBasis_gen, hθ] at hroots
  have hlc : (TauCeti.primitiveMinpoly (α : K)).leadingCoeff = 1 := by
    rw [primitiveMinpoly_coe_ringOfIntegers]
    exact (minpoly.monic α.isIntegral).leadingCoeff
  rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod, hlc, Int.cast_one, one_mul, aroots_def,
    hroots, Multiset.map_map, ← Finset.prod_eq_multiset_prod]
  have hcomp : (∏ i : Fin θ.powerBasis.dim, max 1 ‖e i (α : K)‖) =
      ∏ φ : K →+* ℂ, max 1 ‖φ (α : K)‖ :=
    Equiv.prod_comp e fun φ ↦ max 1 ‖φ (α : K)‖
  rw [← hcomp]
  exact Finset.prod_congr rfl fun i _ ↦ rfl

/-- For an integral generator $\alpha \in \mathcal{O}_K$ (`ℚ⟮(α : K)⟯ = ⊤`),
$|\Delta_{f_{\alpha,\mathbb{Z}}}| = \prod_{\varphi \ne \psi} |\varphi(\alpha) - \psi(\alpha)|$
(`main.tex`, line 702). -/
theorem abs_discr_primitiveMinpoly_eq_prod_offDiag {K : Type*} [Field K] [NumberField K]
    {α : 𝓞 K} (hα : ℚ⟮(α : K)⟯ = ⊤) :
    |((TauCeti.primitiveMinpoly (α : K)).discr : ℝ)| =
      ∏ p ∈ (Finset.univ : Finset (K →+* ℂ)).offDiag, ‖p.1 (α : K) - p.2 (α : K)‖ := by
  classical
  let θ : TauCeti.NumberField.IntegralPrimitiveElement K :=
    ⟨α, (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun x _ ↦ IsAlgebraic.of_finite ℚ x)).mp hα⟩
  have hθ : (θ.1 : K) = (α : K) := rfl
  have hcard : Fintype.card (Fin θ.powerBasis.dim) = Fintype.card (K →+* ℂ) := by
    rw [Fintype.card_fin, ← θ.powerBasis.finrank, Embeddings.card K ℂ]
  let e : Fin θ.powerBasis.dim ≃ (K →+* ℂ) := Fintype.equivOfCardEq hcard
  let eAlg : Fin θ.powerBasis.dim ≃ (K →ₐ[ℚ] ℂ) := e.trans (RingHom.equivRatAlgHom K ℂ)
  have hroots := PowerBasis.roots_map_minpoly_eq_map_algHom θ.powerBasis eAlg
  rw [θ.powerBasis_gen, hθ] at hroots
  have hx_int : IsIntegral ℚ (α : K) := IsIntegral.of_finite ℚ (α : K)
  have hdeg : (minpoly ℚ (α : K)).natDegree = θ.powerBasis.dim := by
    rw [← θ.powerBasis.finrank,
      (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (α : K)).mp hα]
  let eFin : Fin (minpoly ℚ (α : K)).natDegree ≃ Fin θ.powerBasis.dim := finCongr hdeg
  let r : Fin (minpoly ℚ (α : K)).natDegree → ℂ := fun i ↦ e (eFin i) (α : K)
  have hroots_r : ((minpoly ℚ (α : K)).map (algebraMap ℚ ℂ)).roots = Finset.univ.val.map r := by
    rw [hroots]
    have hmap : Finset.univ.val.map (fun i : Fin (minpoly ℚ (α : K)).natDegree ↦
        e (eFin i) (α : K)) =
        Finset.univ.val.map (fun j : Fin θ.powerBasis.dim ↦ e j (α : K)) := by
      have heq : (Finset.univ : Finset (Fin θ.powerBasis.dim)) =
          Finset.univ.map eFin.toEmbedding := by
        ext j; simp
      rw [heq, Finset.map_val, Multiset.map_map]
      rfl
    exact hmap.symm
  have hdiscr_C := (minpoly.monic hx_int).discr_eq_prod_roots_sub_sq hroots_r
  have hdiscr_Q : (minpoly ℚ (α : K)).discr = ((TauCeti.primitiveMinpoly (α : K)).discr : ℚ) := by
    rw [primitiveMinpoly_coe_ringOfIntegers, RingOfIntegers.minpoly_rat_coe,
      (minpoly.monic α.isIntegral).discr_map, eq_intCast]
  have hnorm_lhs : ‖algebraMap ℚ ℂ (minpoly ℚ (α : K)).discr‖ =
      |((TauCeti.primitiveMinpoly (α : K)).discr : ℝ)| := by
    rw [hdiscr_Q, map_intCast, Complex.norm_intCast]
  rw [← hnorm_lhs, hdiscr_C, norm_prod]
  have hsq_prod : (∏ i : Fin (minpoly ℚ (α : K)).natDegree,
        ‖∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2‖) =
      ∏ i : Fin (minpoly ℚ (α : K)).natDegree,
        ∏ j ∈ Finset.univ.erase i, ‖r i - r j‖ := by
    have hlhs : (∏ i : Fin (minpoly ℚ (α : K)).natDegree,
          ‖∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2‖) =
        ∏ i, ∏ j ∈ Finset.Ioi i, ‖r i - r j‖ * ‖r j - r i‖ := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [norm_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      calc ‖(r i - r j) ^ 2‖
          = ‖r i - r j‖ * ‖r i - r j‖ := by rw [norm_pow, sq]
        _ = ‖r i - r j‖ * ‖r j - r i‖ := by rw [norm_sub_rev (r j) (r i)]
    rw [hlhs]
    simpa [Finset.compl_singleton] using
      Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag
        (f := fun i j : Fin (minpoly ℚ (α : K)).natDegree ↦ ‖r j - r i‖)
  rw [hsq_prod]
  let σ : Fin (minpoly ℚ (α : K)).natDegree ≃ (K →+* ℂ) := eFin.trans e
  have hoff : ∏ p ∈ (Finset.univ : Finset (K →+* ℂ)).offDiag, ‖p.1 (α : K) - p.2 (α : K)‖ =
      ∏ φ : K →+* ℂ, ∏ ψ ∈ Finset.univ.erase φ, ‖φ (α : K) - ψ (α : K)‖ := by
    let F : Finset (K →+* ℂ) := Finset.univ
    have hoff_eq : F.offDiag =
        F.biUnion fun φ ↦
          (F.erase φ).map ⟨fun ψ ↦ (φ, ψ), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
      ext ⟨φ, ψ⟩
      simp only [Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_map, Finset.mem_erase]
      constructor
      · rintro ⟨hφ, hψ, hne⟩
        exact ⟨φ, hφ, ψ, ⟨hne.symm, hψ⟩, rfl⟩
      · rintro ⟨φ', hφ', ψ', ⟨hne, hψ'⟩, hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact ⟨hφ', hψ', hne.symm⟩
    rw [hoff_eq, Finset.prod_biUnion]
    · refine Finset.prod_congr rfl fun φ _ ↦ ?_
      rw [Finset.prod_map]
      rfl
    · intro φ _ ψ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, heq⟩ := hp2
      exact hne (Prod.mk.inj heq).1.symm
  rw [hoff]
  calc (∏ i : Fin (minpoly ℚ (α : K)).natDegree,
        ∏ j ∈ Finset.univ.erase i, ‖r i - r j‖)
      = ∏ i : Fin (minpoly ℚ (α : K)).natDegree,
          ∏ ψ ∈ Finset.univ.erase (σ i), ‖σ i (α : K) - ψ (α : K)‖ := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have herase : (Finset.univ : Finset (K →+* ℂ)).erase (σ i) =
            (Finset.univ.erase i).map σ.toEmbedding := by
          ext ψ
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
            Equiv.toEmbedding_apply]
          constructor
          · intro hne
            exact ⟨σ.symm ψ, fun h ↦ hne (by rw [← h, σ.apply_symm_apply]),
              σ.apply_symm_apply ψ⟩
          · rintro ⟨j, hj, rfl⟩ heq
            exact hj (σ.injective heq)
        rw [herase, Finset.prod_map]
        rfl
    _ = ∏ φ : K →+* ℂ, ∏ ψ ∈ Finset.univ.erase φ, ‖φ (α : K) - ψ (α : K)‖ :=
        Equiv.prod_comp σ fun φ ↦ ∏ ψ ∈ Finset.univ.erase φ, ‖φ (α : K) - ψ (α : K)‖

end EmbeddingBridge

end IntegralGenBounds

end Papers.arxiv_2308_05188
