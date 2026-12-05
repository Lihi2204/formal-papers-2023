module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Pasini, "Embeddings and hyperplanes
   of the Lie incidence geometry $A_{n,\{1,n\}}(\mathbb{F})$", arXiv:2306.17079 (v1),
   https://arxiv.org/abs/2306.17079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17079.MatrixColumns
public import Papers.arxiv_2306_17079.MatrixHyperplanes
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Complex.Module

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Order.Zorn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Classification of Arising Hyperplanes and Non-Existence of Absolutely Universal Embeddings

This file completes the proofs of Theorem 1.4, Corollary 1.5,
Section 5 (Lemmas 5.1–5.3, `\label{V0}`–`\label{V2}`), Theorem 1.6, and
Corollary 1.7 of Antonio Pasini, *Embeddings and hyperplanes of the Lie
incidence geometry $A_{n,\{1,n\}}(\mathbb{F})$* (`arXiv:2306.17079v1`), together with concrete
intended-domain witnesses over `GaloisField 2 2` (`n = 2`) and `ℂ` (`n = 3`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2306_17079.arisesFrom_unifiedEmbedding_eq_of_not_isQuasiSingularHyperplane`,
  `Papers.arxiv_2306_17079.arisesFrom_unifiedEmbedding_classification`: full Theorem 1.4
  classifying hyperplanes arising from `unifiedEmbedding n hn F σ`.
* `Papers.arxiv_2306_17079.not_embeddingIso_unifiedEmbedding_of_ne`,
  `Papers.arxiv_2306_17079.not_embeddingIso_naturalEmbedding_twistedEmbedding`,
  `Papers.arxiv_2306_17079.not_embeddingIso_twistedEmbedding_of_ne`: Corollary 1.5 showing
  distinct automorphisms yield non-isomorphic embeddings.
* `Papers.arxiv_2306_17079.ProjEmbedding.ArisesWithin`,
  `Papers.arxiv_2306_17079.isCoatom_comap_inf_of_isProjHyperplane_ne`,
  `Papers.arxiv_2306_17079.eq_inf_of_isCoatom_comap_of_le`: dimension-free relative hyperplane
  criterion usable even on disconnected subspaces such as `H₂` for `n = 2`.
* `Papers.arxiv_2306_17079.isGeometricHyperplane_inter_singularHyperplane`,
  `Papers.arxiv_2306_17079.isMaximalSubspace_inter_singularHyperplane`: Lemma 5.1.
* `Papers.arxiv_2306_17079.exists_hyperplane_inter_singular_of_aut`,
  `Papers.arxiv_2306_17079.exists_hyperplane_inter_singular_of_nontrivial_aut`: Lemma 5.2.
* `Papers.arxiv_2306_17079.exists_hyperplane_zorn_of_ne`: Lemma 5.3.
* `Papers.arxiv_2306_17079.not_covers_both_unifiedEmbedding`,
  `Papers.arxiv_2306_17079.not_covers_unifiedEmbedding_of_ne`,
  `not_isAbsolutelyUniversal_of_nontrivial_aut`: Theorem 1.6 and Corollary 1.7 for arbitrary
  (possibly
  infinite-dimensional) projective embeddings.
* `Papers.arxiv_2306_17079.witness_nontrivial_aut_galoisField_four`,
  `Papers.arxiv_2306_17079.witness_nontrivial_aut_complex`: concrete joint non-vacuity
  witnesses in positive and zero characteristic.

## Source correspondence

* Theorem 1.4 (`\label{Main1}`, lines 185–191, 380–393):
  `arisesFrom_unifiedEmbedding_eq_of_not_isQuasiSingularHyperplane`,
  `arisesFrom_unifiedEmbedding_classification`.
* Corollary 1.5 (`\label{Main2}`, lines 195–199): `not_embeddingIso_unifiedEmbedding_of_ne`,
  `not_embeddingIso_naturalEmbedding_twistedEmbedding`, `not_embeddingIso_twistedEmbedding_of_ne`.
* Lemma 5.1 (`\label{V0}`, lines 585–592): `isGeometricHyperplane_inter_singularHyperplane`,
  `isMaximalSubspace_inter_singularHyperplane`.
* Lemma 5.2 (`\label{V1}`, lines 598–609): `exists_hyperplane_inter_singular_of_aut`,
  `exists_hyperplane_inter_singular_of_nontrivial_aut`.
* Lemma 5.3 (`\label{V2}`, lines 611–622): `exists_hyperplane_zorn_of_ne`.
* Theorem 1.6 (`\label{Main4}`, lines 203–205, 625–627) and Corollary 1.7 (`\label{Main5}`,
  lines 209–211): `not_covers_both_unifiedEmbedding`, `not_covers_unifiedEmbedding_of_ne`,
  `not_covers_naturalEmbedding_and_twistedEmbedding`, `not_covers_both_twistedEmbedding`,
  `not_isAbsolutelyUniversal_of_nontrivial_aut`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_17079

open scoped LinearAlgebra.Projectivization Matrix

universe u v w

private lemma span_image_mono {α : Type*} {D : Type*} [DivisionRing D]
    {W : Type*} [AddCommGroup W] [Module D W] (f : α → ℙ D W) {A B : Set α} (hAB : A ⊆ B) :
    Projectivization.Subspace.span (f '' A) ≤ Projectivization.Subspace.span (f '' B) :=
  Projectivization.Subspace.span_le_subspace_iff.mpr
    ((Set.image_mono hAB).trans (Projectivization.Subspace.subset_span (f '' B)))

/-! ### Theorem 1.4 and Corollary 1.5 -/

section MainTheorem14AndCor15

private lemma eq_of_arisesFrom_of_ne_refl {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    {H : Set (PointHyperplaneFlag n F)} (hnot : ¬ IsQuasiSingularHyperplane n F H)
    {ρ σ : F ≃+* F} (hρσ : ρ ≠ σ) (hσ : σ ≠ RingEquiv.refl F)
    (hρ_ar : (unifiedEmbedding n hn F ρ).ArisesFrom H)
    (hσ_ar : (unifiedEmbedding n hn F σ).ArisesFrom H) : False := by
  obtain ⟨M, hM0, _, hHM, _⟩ := exists_matrix_of_arisesFrom_unifiedEmbedding hn hρ_ar
  obtain ⟨N, hN0, _, hHN, _⟩ := exists_matrix_of_arisesFrom_unifiedEmbedding hn hσ_ar
  have hequiv : ∀ x ξ : StdVec n F, x ≠ 0 → ξ ≠ 0 → dotProduct ξ x = 0 →
      (dotProduct ξ (M.mulVec (vecMap ρ.toRingHom x)) = 0 ↔
        dotProduct ξ (N.mulVec (vecMap σ.toRingHom x)) = 0) := by
    intro x ξ hx hξ hinc
    rw [← mem_matrixHyperplane_mkOfVec_iff hx hξ hinc,
      ← mem_matrixHyperplane_mkOfVec_iff hx hξ hinc, ← hHM, ← hHN]
  have hrk : N.rank = 1 :=
    rank_eq_one_of_twisted_perp_equiv hn hρσ hσ hM0 hN0 hequiv
  have hqs : IsQuasiSingularHyperplane n F (matrixHyperplane N σ) :=
    (isQuasiSingularHyperplane_matrixHyperplane_iff_of_ne_refl hn hσ hN0).mpr hrk
  exact hnot (hHN ▸ hqs)

/-- A geometric hyperplane of `lieFlagGeometry n hn F` that is not quasi-singular arises from
`unifiedEmbedding n hn F σ` for at most one automorphism `σ`. -/
theorem arisesFrom_unifiedEmbedding_eq_of_not_isQuasiSingularHyperplane {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] {H : Set (PointHyperplaneFlag n F)}
    (hnot : ¬ IsQuasiSingularHyperplane n F H) {ρ σ : F ≃+* F}
    (hρ : (unifiedEmbedding n hn F ρ).ArisesFrom H)
    (hσ : (unifiedEmbedding n hn F σ).ArisesFrom H) : ρ = σ := by
  by_contra hρσ
  by_cases hσ_refl : σ = RingEquiv.refl F
  · have hρ_refl : ρ ≠ RingEquiv.refl F := fun h ↦ hρσ (h.trans hσ_refl.symm)
    exact eq_of_arisesFrom_of_ne_refl hn hnot (Ne.symm hρσ) hρ_refl hσ hρ
  · exact eq_of_arisesFrom_of_ne_refl hn hnot hρσ hσ_refl hρ hσ

/-- Classification of hyperplanes arising from `unifiedEmbedding n hn F σ`: every quasi-singular
hyperplane arises for every automorphism `σ`, whereas every non-quasi-singular geometric
hyperplane arises for at most one `σ`. -/
theorem arisesFrom_unifiedEmbedding_classification {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] {H : Set (PointHyperplaneFlag n F)} :
    (IsQuasiSingularHyperplane n F H →
      ∀ σ : F ≃+* F, (unifiedEmbedding n hn F σ).ArisesFrom H) ∧
    (¬ IsQuasiSingularHyperplane n F H →
      ∀ ρ σ : F ≃+* F,
        (unifiedEmbedding n hn F ρ).ArisesFrom H →
        (unifiedEmbedding n hn F σ).ArisesFrom H → ρ = σ) :=
  ⟨fun hqs σ ↦ arisesFrom_unifiedEmbedding_of_isQuasiSingularHyperplane hn σ hqs,
    fun hnot _ _ hρ hσ ↦ arisesFrom_unifiedEmbedding_eq_of_not_isQuasiSingularHyperplane
      hn hnot hρ hσ⟩

/-- A non-quasi-singular hyperplane cannot arise from both `naturalEmbedding n hn F` and
`twistedEmbedding n hn F σ hσ`. -/
theorem not_arisesFrom_natural_and_twisted_of_not_isQuasiSingular
    {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F] {H : Set (PointHyperplaneFlag n F)}
    (hnot : ¬ IsQuasiSingularHyperplane n F H) (σ : F ≃+* F) (hσ : σ ≠ RingEquiv.refl F) :
    ¬ ((naturalEmbedding n hn F).ArisesFrom H ∧
      (twistedEmbedding n hn F σ hσ).ArisesFrom H) := by
  rintro ⟨hnat, htw⟩
  have h1 := (embeddingIso_unifiedEmbedding_refl n hn F).arisesFrom_iff.mpr hnat
  have h2 := (embeddingIso_unifiedEmbedding_of_ne_refl n hn F hσ).arisesFrom_iff.mpr htw
  exact hσ (arisesFrom_unifiedEmbedding_eq_of_not_isQuasiSingularHyperplane hn hnot h1 h2).symm

/-- If a non-quasi-singular hyperplane arises from both `twistedEmbedding n hn F ρ hρ` and
`twistedEmbedding n hn F σ hσ`, then `ρ = σ`. -/
theorem eq_of_arisesFrom_twistedEmbedding_of_not_isQuasiSingularHyperplane
    {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F] {H : Set (PointHyperplaneFlag n F)}
    (hnot : ¬ IsQuasiSingularHyperplane n F H) {ρ σ : F ≃+* F}
    (hρ : ρ ≠ RingEquiv.refl F) (hσ : σ ≠ RingEquiv.refl F)
    (haρ : (twistedEmbedding n hn F ρ hρ).ArisesFrom H)
    (haσ : (twistedEmbedding n hn F σ hσ).ArisesFrom H) : ρ = σ :=
  arisesFrom_unifiedEmbedding_eq_of_not_isQuasiSingularHyperplane hn hnot
    ((embeddingIso_unifiedEmbedding_of_ne_refl n hn F hρ).arisesFrom_iff.mpr haρ)
    ((embeddingIso_unifiedEmbedding_of_ne_refl n hn F hσ).arisesFrom_iff.mpr haσ)

/-- Distinct field automorphisms `ρ ≠ σ` yield non-isomorphic embeddings
`unifiedEmbedding n hn F ρ` and `unifiedEmbedding n hn F σ`. -/
theorem not_embeddingIso_unifiedEmbedding_of_ne {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    {ρ σ : F ≃+* F} (hρσ : ρ ≠ σ) :
    ¬ EmbeddingIso (unifiedEmbedding n hn F ρ) (unifiedEmbedding n hn F σ) := by
  intro hiso
  have hnt : Nontrivial (F ≃+* F) := ⟨⟨ρ, σ, hρσ⟩⟩
  obtain ⟨H, hHar, hnot⟩ :=
    @exists_arisesFrom_not_isQuasiSingularHyperplane_of_nontrivial_aut n hn F _ hnt ρ
  exact hρσ (arisesFrom_unifiedEmbedding_eq_of_not_isQuasiSingularHyperplane hn hnot hHar
    (hiso.arisesFrom_iff.mp hHar))

/-- For any nontrivial field automorphism `σ`, `naturalEmbedding n hn F` and
`twistedEmbedding n hn F σ hσ` are not isomorphic. -/
theorem not_embeddingIso_naturalEmbedding_twistedEmbedding {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] (σ : F ≃+* F) (hσ : σ ≠ RingEquiv.refl F) :
    ¬ EmbeddingIso (naturalEmbedding n hn F) (twistedEmbedding n hn F σ hσ) := by
  intro hiso
  have hiso' := ((embeddingIso_unifiedEmbedding_refl n hn F).trans hiso).trans
    (embeddingIso_unifiedEmbedding_of_ne_refl n hn F hσ).symm
  exact not_embeddingIso_unifiedEmbedding_of_ne hn hσ.symm hiso'

/-- Distinct nontrivial field automorphisms `ρ ≠ σ` yield non-isomorphic embeddings
`twistedEmbedding n hn F ρ hρ` and `twistedEmbedding n hn F σ hσ`. -/
theorem not_embeddingIso_twistedEmbedding_of_ne {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    {ρ σ : F ≃+* F} (hρ : ρ ≠ RingEquiv.refl F) (hσ : σ ≠ RingEquiv.refl F)
    (hρσ : ρ ≠ σ) :
    ¬ EmbeddingIso (twistedEmbedding n hn F ρ hρ) (twistedEmbedding n hn F σ hσ) := by
  intro hiso
  have hiso' := ((embeddingIso_unifiedEmbedding_of_ne_refl n hn F hρ).trans hiso).trans
    (embeddingIso_unifiedEmbedding_of_ne_refl n hn F hσ).symm
  exact not_embeddingIso_unifiedEmbedding_of_ne hn hρσ hiso'

end MainTheorem14AndCor15

/-! ### Relative hyperplanes (`ArisesWithin`) and dimension-free hyperplane intersections -/

section ArisesWithinAndHyperplaneInter

namespace ProjEmbedding

/-- A subset `K ⊆ S` *arises within* `S` from `ε` if `span (ε '' K)` is a hyperplane inside
`span (ε '' S)` (`IsCoatom ((span (ε '' K)).submodule.comap (span (ε '' S)).submodule.subtype)`)
and `K = S ∩ ε ⁻¹' (span (ε '' K))`. This works even when `S` is disconnected (such as `H₂`
for `n = 2`). -/
def ArisesWithin {P : Type u} {Γ : PointLineGeometry P}
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    (ε : ProjEmbedding Γ D W) (K S : Set P) : Prop :=
  K ⊆ S ∧
    IsCoatom ((Projectivization.Subspace.span (ε '' K)).submodule.comap
      (Projectivization.Subspace.span (ε '' S)).submodule.subtype) ∧
    K = S ∩ (ε ⁻¹' (Projectivization.Subspace.span (ε '' K) : Set (ℙ D W)))

theorem arisesWithin_def {P : Type u} {Γ : PointLineGeometry P}
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    (ε : ProjEmbedding Γ D W) (K S : Set P) :
    ε.ArisesWithin K S ↔
      K ⊆ S ∧
        IsCoatom ((Projectivization.Subspace.span (ε '' K)).submodule.comap
          (Projectivization.Subspace.span (ε '' S)).submodule.subtype) ∧
        K = S ∩ (ε ⁻¹' (Projectivization.Subspace.span (ε '' K) : Set (ℙ D W))) :=
  Iff.rfl

theorem ArisesWithin.subset {P : Type u} {Γ : PointLineGeometry P}
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    {ε : ProjEmbedding Γ D W} {K S : Set P} (h : ε.ArisesWithin K S) : K ⊆ S :=
  h.1

theorem ArisesWithin.isCoatom_comap {P : Type u} {Γ : PointLineGeometry P}
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    {ε : ProjEmbedding Γ D W} {K S : Set P} (h : ε.ArisesWithin K S) :
    IsCoatom ((Projectivization.Subspace.span (ε '' K)).submodule.comap
      (Projectivization.Subspace.span (ε '' S)).submodule.subtype) :=
  h.2.1

theorem ArisesWithin.eq_inter_preimage {P : Type u} {Γ : PointLineGeometry P}
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    {ε : ProjEmbedding Γ D W} {K S : Set P} (h : ε.ArisesWithin K S) :
    K = S ∩ (ε ⁻¹' (Projectivization.Subspace.span (ε '' K) : Set (ℙ D W))) :=
  h.2.2

theorem ArisesWithin.eq_preimage_of_subspaceArisesFrom {P : Type u} {Γ : PointLineGeometry P}
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    {ε : ProjEmbedding Γ D W} {K S : Set P}
    (hK : ε.ArisesWithin K S) (hS : ε.SubspaceArisesFrom S) :
    K = ε ⁻¹' (Projectivization.Subspace.span (ε '' K) : Set (ℙ D W)) := by
  have hle : Projectivization.Subspace.span (ε '' K) ≤
      Projectivization.Subspace.span (ε '' S) := span_image_mono ε hK.subset
  have hsub : ε ⁻¹' (Projectivization.Subspace.span (ε '' K) : Set (ℙ D W)) ⊆ S := by
    intro p hp; exact hS.2.symm ▸ hle hp
  exact hK.eq_inter_preimage.trans (Set.inter_eq_right.mpr hsub)

/-- Equivalence between `(ε.restrictSubspace S ...).ArisesFrom (Subtype.val ⁻¹' K)` and
`ε.ArisesWithin K S` whenever `S` arises as a subspace from `ε`. -/
theorem restrictSubspace_arisesFrom_iff_arisesWithin {P : Type u} {Γ : PointLineGeometry P}
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    (ε : ProjEmbedding Γ D W) {S : Set P} (hSub : Γ.IsSubspace S) (hNe : S.Nonempty)
    (hConn : ∀ x y : S, Relation.ReflTransGen (fun a b : S ↦ Γ.collinearGraph.Adj a.1 b.1) x y)
    (hSA : ε.SubspaceArisesFrom S) {K : Set P} (hKS : K ⊆ S)
    (hGeom : (Γ.subspaceGeometry S hSub hNe hConn).IsGeometricHyperplane (Subtype.val ⁻¹' K)) :
    (ε.restrictSubspace S hSub hNe hConn).ArisesFrom (Subtype.val ⁻¹' K) ↔
      ε.ArisesWithin K S := by
  rw [ε.restrictSubspace_arisesFrom_iff hSub hNe hConn hSA hKS hGeom,
    ← isCoatom_submodule_iff_finrank_quotient_eq_one, ε.arisesWithin_def]
  have hle : Projectivization.Subspace.span (ε '' K) ≤
      Projectivization.Subspace.span (ε '' S) := span_image_mono ε hKS
  have hsub : ε ⁻¹' (Projectivization.Subspace.span (ε '' K) : Set (ℙ D W)) ⊆ S := by
    intro p hp; exact hSA.2.symm ▸ hle hp
  rw [Set.inter_eq_right.mpr hsub]
  exact ⟨fun ⟨hco, hpre⟩ ↦ ⟨hKS, hco, hpre⟩, fun ⟨_, hco, hpre⟩ ↦ ⟨hco, hpre⟩⟩

end ProjEmbedding

/-- Dimension-free relative coatom lemma: if `H₁, H₂` are distinct projective hyperplanes in
`ℙ D W`, then `(H₁ ⊓ H₂).submodule` pulls back to a coatom of `H₂.submodule`. -/
theorem isCoatom_comap_inf_of_isProjHyperplane_ne
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    {H₁ H₂ : Projectivization.Subspace D W}
    (hH₁ : IsProjHyperplane H₁) (hH₂ : IsProjHyperplane H₂) (hne : H₁ ≠ H₂) :
    IsCoatom ((H₁ ⊓ H₂).submodule.comap H₂.submodule.subtype) := by
  have hco₁ : IsCoatom H₁.submodule := isProjHyperplane_iff_isCoatom_submodule.mp hH₁
  have hco₂ : IsCoatom H₂.submodule := isProjHyperplane_iff_isCoatom_submodule.mp hH₂
  have hfin1 : Module.finrank D (W ⧸ H₁.submodule) = 1 :=
    isCoatom_submodule_iff_finrank_quotient_eq_one.mp hco₁
  have hnot : ¬ H₂.submodule ≤ H₁.submodule := by
    intro hle
    exact hne (Projectivization.Subspace.submodule.injective
      ((hco₂.le_iff.mp hle).resolve_left hco₁.1))
  obtain ⟨v, hv2, hv1⟩ : ∃ v ∈ H₂.submodule, v ∉ H₁.submodule := by
    by_contra! hall; exact hnot fun x hx ↦ hall x hx
  let φ : H₂.submodule →ₗ[D] (W ⧸ H₁.submodule) := H₁.submodule.mkQ.comp H₂.submodule.subtype
  have hker : LinearMap.ker φ = (H₁ ⊓ H₂).submodule.comap H₂.submodule.subtype := by
    ext ⟨x, hx⟩
    simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Projectivization.Subspace.submodule_inf, Submodule.mem_inf, hx, and_true]
  have hφ_ne : φ ⟨v, hv2⟩ ≠ 0 := (Submodule.Quotient.mk_eq_zero H₁.submodule).not.mpr hv1
  have : FiniteDimensional D (W ⧸ H₁.submodule) := Module.finite_of_finrank_eq_succ hfin1
  have h1_le : 1 ≤ Module.finrank D (LinearMap.range φ) := by
    rw [← finrank_span_singleton (K := D) hφ_ne]
    exact Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨⟨v, hv2⟩, rfl⟩)
  have hrange_top : LinearMap.range φ = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (hfin1 ▸ h1_le))
  have hfin_q : Module.finrank D
      (H₂.submodule ⧸ (H₁ ⊓ H₂).submodule.comap H₂.submodule.subtype) = 1 := by
    rw [← hker, LinearEquiv.finrank_eq φ.quotKerEquivRange, hrange_top, finrank_top, hfin1]
  exact isCoatom_submodule_iff_finrank_quotient_eq_one.mpr hfin_q

/-- Dimension-free intersection recovery: if `H₁, H₂` are distinct projective hyperplanes,
`K ≤ H₁`, `K ≤ H₂`, and `K.submodule.comap H₁.submodule.subtype` is a coatom, then
`K = H₁ ⊓ H₂`. -/
theorem eq_inf_of_isCoatom_comap_of_le
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    {H₁ H₂ K : Projectivization.Subspace D W}
    (hH₁ : IsProjHyperplane H₁) (hH₂ : IsProjHyperplane H₂) (hne : H₁ ≠ H₂)
    (hK₁ : K ≤ H₁) (hK₂ : K ≤ H₂)
    (hco : IsCoatom (K.submodule.comap H₁.submodule.subtype)) :
    K = H₁ ⊓ H₂ := by
  have hco₁ : IsCoatom H₁.submodule := isProjHyperplane_iff_isCoatom_submodule.mp hH₁
  have hco₂ : IsCoatom H₂.submodule := isProjHyperplane_iff_isCoatom_submodule.mp hH₂
  have hle_inf : K ≤ H₁ ⊓ H₂ := fun _ hx ↦ ⟨hK₁ hx, hK₂ hx⟩
  have hnot_top : (H₁ ⊓ H₂).submodule.comap H₁.submodule.subtype ≠ ⊤ := by
    intro htop
    have hle : H₁.submodule ≤ H₂.submodule := fun x hx ↦ by
      have hx' : (⟨x, hx⟩ : H₁.submodule) ∈ (H₁ ⊓ H₂).submodule.comap H₁.submodule.subtype :=
        htop.symm ▸ Submodule.mem_top
      have hx_mem : x ∈ (H₁ ⊓ H₂).submodule := hx'
      rw [Projectivization.Subspace.submodule_inf, Submodule.mem_inf] at hx_mem
      exact hx_mem.2
    exact hne (Projectivization.Subspace.submodule.injective
      ((hco₁.le_iff.mp hle).resolve_left hco₂.1)).symm
  have hcomap_le : K.submodule.comap H₁.submodule.subtype ≤
      (H₁ ⊓ H₂).submodule.comap H₁.submodule.subtype :=
    Submodule.comap_mono (Projectivization.Subspace.submodule.monotone hle_inf)
  have hcomap_eq : K.submodule.comap H₁.submodule.subtype =
      (H₁ ⊓ H₂).submodule.comap H₁.submodule.subtype :=
    ((hco.le_iff.mp hcomap_le).resolve_left hnot_top).symm
  apply Projectivization.Subspace.submodule.injective
  apply le_antisymm (Projectivization.Subspace.submodule.monotone hle_inf)
  intro x hx
  have hx' := hx
  rw [Projectivization.Subspace.submodule_inf, Submodule.mem_inf] at hx
  have hx_comap : (⟨x, hx.1⟩ : H₁.submodule) ∈ (H₁ ⊓ H₂).submodule.comap H₁.submodule.subtype :=
    hx'
  rw [← hcomap_eq, Submodule.mem_comap] at hx_comap
  exact hx_comap

private lemma isProjHyperplane_of_ne_top_of_sup_span_singleton_eq_top'
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    {S : Projectivization.Subspace D W} (htop : S ≠ ⊤) {x : ℙ D W}
    (hsup : S ⊔ Projectivization.Subspace.span {x} = ⊤) : IsProjHyperplane S := by
  have hxS : x ∉ S := fun hx ↦ htop <| by
    have hEq : S ⊔ Projectivization.Subspace.span {x} = S :=
      sup_eq_left.mpr
        (Projectivization.Subspace.span_le_subspace_iff.mpr (Set.singleton_subset_iff.mpr hx))
    exact hEq.symm.trans hsup
  have hxRep : x.rep ∉ S.submodule := fun hrep ↦
    hxS (x.mk_rep ▸ (Projectivization.Subspace.mem_submodule_iff S x.rep_ne_zero).mp hrep)
  have hS_sup : S.submodule ⊔ x.submodule = ⊤ := by
    rw [← Projectivization.Subspace.submodule_span_singleton,
      ← map_sup Projectivization.Subspace.submodule, hsup,
      Projectivization.Subspace.submodule.map_top]
  have hq0 : S.submodule.mkQ x.rep ≠ 0 := (Submodule.Quotient.mk_eq_zero _).not.mpr hxRep
  have hqspan : (D ∙ S.submodule.mkQ x.rep) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨w⟩ _
    have hw : w ∈ S.submodule ⊔ (D ∙ x.rep) := by
      rw [← Projectivization.submodule_eq x, hS_sup]; trivial
    obtain ⟨s, hs, u, hu, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    exact Submodule.mem_span_singleton.mpr ⟨c, by
      change c • S.submodule.mkQ x.rep = S.submodule.mkQ (s + c • x.rep)
      have hs0 : S.submodule.mkQ s = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hs
      rw [map_add, map_smul, hs0, zero_add]⟩
  exact isProjHyperplane_iff_finrank_quotient_eq_one.mpr
    (by rw [← finrank_top, ← hqspan, finrank_span_singleton hq0])

end ArisesWithinAndHyperplaneInter

/-! ### Section 5, Lemma 5.1 -/

section Lemma51

/-- If `P` and `Q` are flags at distance `3`, then `H₁ ∩ H₁'` pulls back to a geometric
hyperplane of the induced geometry on `H₁ = quasiSingularHyperplane P.point P.hyperplane`. -/
theorem isGeometricHyperplane_inter_singularHyperplane {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    {P Q : PointHyperplaneFlag n F} (hdist : (lieFlagGeometry n hn F).collinearGraph.dist P Q = 3)
    (hSub : (lieFlagGeometry n hn F).IsSubspace (quasiSingularHyperplane P.point P.hyperplane))
    (hNe : (quasiSingularHyperplane P.point P.hyperplane).Nonempty)
    (hConn : ∀ x y : quasiSingularHyperplane P.point P.hyperplane,
      Relation.ReflTransGen
        (fun a b : quasiSingularHyperplane P.point P.hyperplane ↦
          (lieFlagGeometry n hn F).collinearGraph.Adj a.1 b.1) x y) :
    ((lieFlagGeometry n hn F).subspaceGeometry (quasiSingularHyperplane P.point P.hyperplane)
        hSub hNe hConn).IsGeometricHyperplane
      (Subtype.val ⁻¹'
        (quasiSingularHyperplane P.point P.hyperplane ∩
          quasiSingularHyperplane Q.point Q.hyperplane)) := by
  obtain ⟨hpQ, hqP⟩ := (lieFlagGeometry_dist_eq_three_iff hn).mp hdist
  refine (lieFlagGeometry n hn F).isGeometricHyperplane_inter_subspaceGeometry
    (isGeometricHyperplane_quasiSingularHyperplane hn Q.point Q.isHyperplane) ?_
  intro hsub
  have hP_in : P ∈ quasiSingularHyperplane Q.point Q.hyperplane := hsub (Or.inl P.incident)
  exact hP_in.elim hpQ hqP

/-- If `P` and `Q` are flags at distance `3`, then `H₁ ∩ H₁'` is a maximal subspace of
`H₁ = quasiSingularHyperplane P.point P.hyperplane`. -/
theorem isMaximalSubspace_inter_singularHyperplane {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    {P Q : PointHyperplaneFlag n F} (hdist : (lieFlagGeometry n hn F).collinearGraph.dist P Q = 3)
    (hSub : (lieFlagGeometry n hn F).IsSubspace (quasiSingularHyperplane P.point P.hyperplane))
    (hNe : (quasiSingularHyperplane P.point P.hyperplane).Nonempty)
    (hConn : ∀ x y : quasiSingularHyperplane P.point P.hyperplane,
      Relation.ReflTransGen
        (fun a b : quasiSingularHyperplane P.point P.hyperplane ↦
          (lieFlagGeometry n hn F).collinearGraph.Adj a.1 b.1) x y) :
    ((lieFlagGeometry n hn F).subspaceGeometry (quasiSingularHyperplane P.point P.hyperplane)
        hSub hNe hConn).IsMaximalSubspace
      (Subtype.val ⁻¹'
        (quasiSingularHyperplane P.point P.hyperplane ∩
          quasiSingularHyperplane Q.point Q.hyperplane)) := by
  let H₁ := quasiSingularHyperplane P.point P.hyperplane
  let H₁' := quasiSingularHyperplane Q.point Q.hyperplane
  let Γ₁ := (lieFlagGeometry n hn F).subspaceGeometry H₁ hSub hNe hConn
  let I : Set H₁ := Subtype.val ⁻¹' (H₁ ∩ H₁')
  have hI_geom : Γ₁.IsGeometricHyperplane I :=
    isGeometricHyperplane_inter_singularHyperplane hn hdist hSub hNe hConn
  obtain ⟨hpQ, hqP⟩ := (lieFlagGeometry_dist_eq_three_iff hn).mp hdist
  let P₁ : H₁ := ⟨P, Or.inl P.incident⟩
  have hP₁ : P₁ ∈ Iᶜ := fun hmem ↦ hmem.2.elim hpQ hqP
  let rel₁ : H₁ → H₁ → Prop := fun a b ↦ a ∈ Iᶜ ∧ b ∈ Iᶜ ∧ Γ₁.collinearGraph.Adj a b
  have rel₁_symm : ∀ {x y : H₁},
      Relation.ReflTransGen rel₁ x y → Relation.ReflTransGen rel₁ y x := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      exact (Relation.ReflTransGen.single (r := rel₁) ⟨huv.2.1, huv.1, huv.2.2.symm⟩).trans ih
  have to_P₁ : ∀ C₁ ∈ Iᶜ, Relation.ReflTransGen rel₁ C₁ P₁ := by
    intro C₁ hC₁
    have hC_not : C₁.1.point ∉ Q.hyperplane ∧ Q.point ∉ C₁.1.hyperplane := by
      have h : C₁.1 ∉ H₁' := fun hmem ↦ hC₁ ⟨C₁.2, hmem⟩
      exact not_or.mp h
    by_cases hCP : C₁ = P₁
    · rw [hCP]
    by_cases hsh : C₁.1.point = P.point ∨ C₁.1.hyperplane = P.hyperplane
    · exact Relation.ReflTransGen.single ⟨hC₁, hP₁,
        (PointLineGeometry.subspaceGeometry_collinearGraph_adj _).mpr
          ((lieFlagGeometry_collinearGraph_adj hn).mpr ⟨Subtype.coe_ne_coe.mpr hCP, hsh⟩)⟩
    push Not at hsh
    rcases C₁.2 with hcP | hpC
    · let R : PointHyperplaneFlag n F := ⟨C₁.1.point, P.hyperplane, P.isHyperplane, hcP⟩
      let R₁ : H₁ := ⟨R, Or.inr P.incident⟩
      have hR₁ : R₁ ∈ Iᶜ := fun hmem ↦ hmem.2.elim hC_not.1 hqP
      have hCR : C₁ ≠ R₁ := fun h ↦ hsh.2 (congrArg (fun z : H₁ ↦ z.1.hyperplane) h)
      have hRP : R₁ ≠ P₁ := fun h ↦ hsh.1 (congrArg (fun z : H₁ ↦ z.1.point) h)
      have hadj1 : Γ₁.collinearGraph.Adj C₁ R₁ :=
        (PointLineGeometry.subspaceGeometry_collinearGraph_adj _).mpr
          ((lieFlagGeometry_collinearGraph_adj hn).mpr ⟨Subtype.coe_ne_coe.mpr hCR, Or.inl rfl⟩)
      have hadj2 : Γ₁.collinearGraph.Adj R₁ P₁ :=
        (PointLineGeometry.subspaceGeometry_collinearGraph_adj _).mpr
          ((lieFlagGeometry_collinearGraph_adj hn).mpr ⟨Subtype.coe_ne_coe.mpr hRP, Or.inr rfl⟩)
      exact (Relation.ReflTransGen.single ⟨hC₁, hR₁, hadj1⟩).trans
        (Relation.ReflTransGen.single ⟨hR₁, hP₁, hadj2⟩)
    · let R : PointHyperplaneFlag n F := ⟨P.point, C₁.1.hyperplane, C₁.1.isHyperplane, hpC⟩
      let R₁ : H₁ := ⟨R, Or.inl P.incident⟩
      have hR₁ : R₁ ∈ Iᶜ := fun hmem ↦ hmem.2.elim hpQ hC_not.2
      have hCR : C₁ ≠ R₁ := fun h ↦ hsh.1 (congrArg (fun z : H₁ ↦ z.1.point) h)
      have hRP : R₁ ≠ P₁ := fun h ↦ hsh.2 (congrArg (fun z : H₁ ↦ z.1.hyperplane) h)
      have hadj1 : Γ₁.collinearGraph.Adj C₁ R₁ :=
        (PointLineGeometry.subspaceGeometry_collinearGraph_adj _).mpr
          ((lieFlagGeometry_collinearGraph_adj hn).mpr ⟨Subtype.coe_ne_coe.mpr hCR, Or.inr rfl⟩)
      have hadj2 : Γ₁.collinearGraph.Adj R₁ P₁ :=
        (PointLineGeometry.subspaceGeometry_collinearGraph_adj _).mpr
          ((lieFlagGeometry_collinearGraph_adj hn).mpr ⟨Subtype.coe_ne_coe.mpr hRP, Or.inl rfl⟩)
      exact (Relation.ReflTransGen.single ⟨hC₁, hR₁, hadj1⟩).trans
        (Relation.ReflTransGen.single ⟨hR₁, hP₁, hadj2⟩)
  exact Γ₁.isMaximalSubspace_of_isGeometricHyperplane_of_compl_connected hI_geom
    fun X hX Y hY ↦ (to_P₁ X hX).trans (rel₁_symm (to_P₁ Y hY))

end Lemma51

/-! ### Section 5, Lemma 5.2 -/

section Lemma52

private lemma dotProduct_vecMap {n : ℕ} {F : Type*} [Field F] (σ : F →+* F) (u v : StdVec n F) :
    vecMap σ u ⬝ᵥ vecMap σ v = σ (u ⬝ᵥ v) := by
  simp [dotProduct, map_sum, map_mul]

/-- If `a, b` are linearly independent and `u, v` satisfy `α' ⬝ᵥ u = 0`, `α' ⬝ᵥ v ≠ 0`,
`β' ⬝ᵥ v = 0`, `β' ⬝ᵥ u ≠ 0`, then `rankOneMatrix a α' + rankOneMatrix b β'` has rank `2`. -/
theorem rank_rankOneMatrix_add_eq_two {n : ℕ} {F : Type*} [Field F]
    {a b α' β' : StdVec n F}
    (hli_ab : ∀ c₁ c₂ : F, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0)
    {u v : StdVec n F} (hαu : α' ⬝ᵥ u = 0) (hαv : α' ⬝ᵥ v ≠ 0)
    (hβv : β' ⬝ᵥ v = 0) (hβu : β' ⬝ᵥ u ≠ 0) :
    (rankOneMatrix a α' + rankOneMatrix b β').rank = 2 := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) F := rankOneMatrix a α' + rankOneMatrix b β'
  have hle_span : LinearMap.range M.mulVecLin ≤ (F ∙ a) ⊔ (F ∙ b) := by
    rintro _ ⟨x, rfl⟩
    change M.mulVec x ∈ (F ∙ a) ⊔ (F ∙ b)
    rw [Matrix.add_mulVec, rankOneMatrix_mulVec, rankOneMatrix_mulVec]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b)))
  have ha0 : a ≠ 0 := fun h ↦ one_ne_zero (hli_ab 1 0 (by simp [h])).1
  have hb0 : b ≠ 0 := fun h ↦ one_ne_zero (hli_ab 0 1 (by simp [h])).2
  have hrk_le : M.rank ≤ 2 := by
    have h1 := Submodule.finrank_mono hle_span
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ a) (F ∙ b)
    have h3 : Module.finrank F (F ∙ a) = 1 := finrank_span_singleton ha0
    have h4 : Module.finrank F (F ∙ b) = 1 := finrank_span_singleton hb0
    exact h1.trans ((Nat.le_add_right _ _).trans_eq (h2.trans (by rw [h3, h4])))
  have hMu : M.mulVec u = (β' ⬝ᵥ u) • b := by
    simp [M, Matrix.add_mulVec, rankOneMatrix_mulVec, hαu]
  have hMv : M.mulVec v = (α' ⬝ᵥ v) • a := by
    simp [M, Matrix.add_mulVec, rankOneMatrix_mulVec, hβv]
  let w : Fin 2 → LinearMap.range M.mulVecLin :=
    ![⟨M.mulVec u, ⟨u, rfl⟩⟩, ⟨M.mulVec v, ⟨v, rfl⟩⟩]
  have hli : LinearIndependent F w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : (g 1 * (α' ⬝ᵥ v)) • a + (g 0 * (β' ⬝ᵥ u)) • b = 0 := by
      have h0 : g 0 • M.mulVec u + g 1 • M.mulVec v = 0 := by
        simpa [Fin.sum_univ_two, w] using congrArg Subtype.val hg
      simpa [hMu, hMv, smul_smul, add_comm] using h0
    obtain ⟨hc1, hc0⟩ := hli_ab (g 1 * (α' ⬝ᵥ v)) (g 0 * (β' ⬝ᵥ u)) hg'
    have hg0 : g 0 = 0 := (mul_eq_zero.mp hc0).resolve_right hβu
    have hg1 : g 1 = 0 := (mul_eq_zero.mp hc1).resolve_right hαv
    intro k; fin_cases k <;> assumption
  have hcard := LinearIndependent.fintype_card_le_finrank hli
  rw [Fintype.card_fin] at hcard
  exact le_antisymm hrk_le hcard

/-- For `2 ≤ n` and cross-nonorthogonal biorthogonal pairs `α ⬝ᵥ a = 0`, `β ⬝ᵥ b = 0`,
`α ⬝ᵥ b ≠ 0`, `β ⬝ᵥ a ≠ 0`, every scalar shift `rankOneMatrix a α + rankOneMatrix b β + c • 1`
has rank at least `2` (hence never `1`). -/
theorem two_le_rank_rankOne_add_rankOne_add_smul_one {n : ℕ} (hn : 2 ≤ n)
    {F : Type*} [Field F] {a b α β : StdVec n F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hαa : α ⬝ᵥ a = 0) (hβb : β ⬝ᵥ b = 0)
    (hαb : α ⬝ᵥ b ≠ 0) (hβa : β ⬝ᵥ a ≠ 0) (c : F) :
    2 ≤ (rankOneMatrix a α + rankOneMatrix b β + c • 1).rank := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) F := rankOneMatrix a α + rankOneMatrix b β
  have hli_ab : ∀ c₁ c₂ : F, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hsum
    have hdot : α ⬝ᵥ (c₁ • a + c₂ • b) = 0 := by rw [hsum, dotProduct_zero]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hαa, smul_eq_mul, smul_eq_mul,
      mul_zero, zero_add] at hdot
    have hc₂ : c₂ = 0 := (mul_eq_zero.mp hdot).resolve_right hαb
    rw [hc₂, zero_smul, add_zero] at hsum
    exact ⟨(smul_eq_zero.mp hsum).resolve_right ha, hc₂⟩
  by_cases hc0 : c = 0
  · subst hc0; rw [zero_smul, add_zero]
    have hrk := rank_rankOneMatrix_add_eq_two hli_ab hαa hαb hβb hβa
    omega
  · have hne_hyp : kerHyperplane α hα ≠ kerHyperplane β hβ := fun hEq ↦ by
      have hmem : Projectivization.mk F b hb ∈ kerHyperplane α hα := by
        rw [hEq, mk_mem_kerHyperplane_iff hβ hb]; exact hβb
      exact hαb ((mk_mem_kerHyperplane_iff hα hb).mp hmem)
    have hfin_inf := finrank_inf_of_isProjHyperplane_ne
      (isProjHyperplane_kerHyperplane α hα) (isProjHyperplane_kerHyperplane β hβ) hne_hyp
    have hpos : 0 < Module.finrank F (kerHyperplane α hα ⊓ kerHyperplane β hβ).submodule := by
      omega
    obtain ⟨w, hw_mem, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p := (kerHyperplane α hα ⊓ kerHyperplane β hβ).submodule)
      (fun hb_bot ↦ by rw [hb_bot, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos)
    rw [Projectivization.Subspace.submodule_inf, Submodule.mem_inf, submodule_kerHyperplane,
      submodule_kerHyperplane, LinearMap.mem_ker, LinearMap.mem_ker,
      dotProductEquiv_apply_apply, dotProductEquiv_apply_apply] at hw_mem
    have hMw : (M + c • 1).mulVec w = c • w := by
      simp [M, Matrix.add_mulVec, Matrix.smul_mulVec, rankOneMatrix_mulVec, hw_mem.1, hw_mem.2]
    have hMa : (M + c • 1).mulVec a = (β ⬝ᵥ a) • b + c • a := by
      simp [M, Matrix.add_mulVec, Matrix.smul_mulVec, rankOneMatrix_mulVec, hαa]
    let vecs : Fin 2 → LinearMap.range (M + c • 1).mulVecLin :=
      ![⟨(M + c • 1).mulVec w, ⟨w, rfl⟩⟩, ⟨(M + c • 1).mulVec a, ⟨a, rfl⟩⟩]
    have hli : LinearIndependent F vecs := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg' : g 0 • (M + c • 1).mulVec w + g 1 • (M + c • 1).mulVec a = 0 := by
        simpa [Fin.sum_univ_two, vecs] using congrArg Subtype.val hg
      have hdot : g 1 * ((β ⬝ᵥ a) * (α ⬝ᵥ b)) = 0 := by
        have h := congrArg (dotProduct α) hg'
        simp only [hMw, hMa, dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul,
          hw_mem.1, hαa, mul_zero, add_zero, zero_add] at h
        linear_combination h
      have hg1 : g 1 = 0 :=
        (mul_eq_zero.mp hdot).resolve_right (mul_ne_zero hβa hαb)
      rw [hg1, zero_smul, add_zero, hMw, smul_smul] at hg'
      have hg0 : g 0 = 0 :=
        (mul_eq_zero.mp ((smul_eq_zero.mp hg').resolve_right hw0)).resolve_right hc0
      intro k; fin_cases k <;> assumption
    have hcard := LinearIndependent.fintype_card_le_finrank hli
    rw [Fintype.card_fin] at hcard; exact hcard

private lemma exists_flag_dist_three_mkOfVec {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    {a α : StdVec n F} (ha : a ≠ 0) (hα : α ≠ 0) (hinc_a : α ⬝ᵥ a = 0) :
    ∃ (b β : StdVec n F) (hb : b ≠ 0) (hβ : β ≠ 0) (hinc_b : β ⬝ᵥ b = 0),
      α ⬝ᵥ b ≠ 0 ∧ β ⬝ᵥ a ≠ 0 ∧
      (lieFlagGeometry n hn F).collinearGraph.dist
        (PointHyperplaneFlag.mkOfVec ha hα hinc_a)
        (PointHyperplaneFlag.mkOfVec hb hβ hinc_b) = 3 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hα
  let b : StdVec n F := Pi.single i₀ (1 : F)
  have hb : b ≠ 0 := fun h0 ↦ by have hi := congr_fun h0 i₀; simp [b] at hi
  have hαb : α ⬝ᵥ b ≠ 0 := by simpa [b, dotProduct_single_one] using hi₀
  let P := PointHyperplaneFlag.mkOfVec ha hα hinc_a
  let q := Projectivization.mk F b hb
  have hqP : q ∉ P.hyperplane := by
    rw [PointHyperplaneFlag.mkOfVec_hyperplane, mk_mem_kerHyperplane_iff hα hb]
    exact hαb
  have hpq : P.point ∉ Projectivization.Subspace.span {q} := by
    intro hmem
    rw [mem_span_singleton_iff_eq] at hmem
    exact hqP (hmem ▸ P.incident)
  obtain ⟨B, hB, hqB_span, hpB⟩ :=
    exists_hyperplane_ge_and_notMem (J := Projectivization.Subspace.span {q}) hpq
  obtain ⟨β, hβ, rfl⟩ := exists_vec_kerHyperplane hB
  have hqB : q ∈ kerHyperplane β hβ := hqB_span (Projectivization.Subspace.subset_span {q} rfl)
  have hinc_b : β ⬝ᵥ b = 0 := (mk_mem_kerHyperplane_iff hβ hb).mp hqB
  have hβa : β ⬝ᵥ a ≠ 0 := by
    intro h0; exact hpB ((mk_mem_kerHyperplane_iff hβ ha).mpr h0)
  have hdist : (lieFlagGeometry n hn F).collinearGraph.dist
      (PointHyperplaneFlag.mkOfVec ha hα hinc_a) (PointHyperplaneFlag.mkOfVec hb hβ hinc_b) = 3 :=
    (lieFlagGeometry_dist_eq_three_iff hn).mpr ⟨hpB, hqP⟩
  exact ⟨b, β, hb, hβ, hinc_b, hαb, hβa, hdist⟩

/-- For an arbitrary fixed automorphism `ρ` under `3 ≤ n ∨ ∃ c : F, c ≠ 0 ∧ c ≠ 1`, every
singular hyperplane `H₁` admits a non-quasi-singular hyperplane `H₂` arising uniquely from
`unifiedEmbedding n hn F ρ` such that `H₁ ∩ H₂` is maximal in `H₁`, arises from every
`ε_τ|_{H₁}`, and satisfies `(unifiedEmbedding n hn F ρ).ArisesWithin (H₁ ∩ H₂) H₂`. -/
theorem exists_hyperplane_inter_singular_of_aut {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    (hndeg : 3 ≤ n ∨ ∃ c : F, c ≠ 0 ∧ c ≠ 1) (ρ : F ≃+* F)
    {H₁ : Set (PointHyperplaneFlag n F)} (hH₁ : IsSingularHyperplane n F H₁) :
    ∃ H₂ : Set (PointHyperplaneFlag n F),
      (lieFlagGeometry n hn F).IsGeometricHyperplane H₂ ∧
      (lieFlagGeometry n hn F).IsMaximalSubspace H₂ ∧
      ¬ IsQuasiSingularHyperplane n F H₂ ∧
      (∀ hSub₁ : (lieFlagGeometry n hn F).IsSubspace H₁,
        ∀ hNe₁ : H₁.Nonempty,
        ∀ hConn₁ : ∀ x y : H₁, Relation.ReflTransGen
          (fun a b : H₁ ↦ (lieFlagGeometry n hn F).collinearGraph.Adj a.1 b.1) x y,
        ((lieFlagGeometry n hn F).subspaceGeometry H₁ hSub₁ hNe₁ hConn₁).IsGeometricHyperplane
          (Subtype.val ⁻¹' (H₁ ∩ H₂)) ∧
        ((lieFlagGeometry n hn F).subspaceGeometry H₁ hSub₁ hNe₁ hConn₁).IsMaximalSubspace
          (Subtype.val ⁻¹' (H₁ ∩ H₂)) ∧
        ∀ τ : F ≃+* F,
          ((unifiedEmbedding n hn F τ).restrictSubspace H₁ hSub₁ hNe₁ hConn₁).ArisesFrom
            (Subtype.val ⁻¹' (H₁ ∩ H₂))) ∧
      (unifiedEmbedding n hn F ρ).ArisesFrom H₂ ∧
      (∀ τ : F ≃+* F, (unifiedEmbedding n hn F τ).ArisesFrom H₂ → τ = ρ) ∧
      (unifiedEmbedding n hn F ρ).ArisesWithin (H₁ ∩ H₂) H₂ ∧
      H₁ ∩ H₂ = (unifiedEmbedding n hn F ρ) ⁻¹'
        (Projectivization.Subspace.span ((unifiedEmbedding n hn F ρ) '' (H₁ ∩ H₂)) :
          Set (ℙ F (unifiedSubmodule n F ρ))) := by
  obtain ⟨P₀, rfl⟩ := hH₁
  obtain ⟨a, α, ha, hα, hinc_a, hP₀_eq⟩ := P₀.exists_vec_rep
  subst hP₀_eq
  obtain ⟨b, β, hb, hβ, hinc_b, hαb, hβa, hdist⟩ :=
    exists_flag_dist_three_mkOfVec hn ha hα hinc_a
  let P := PointHyperplaneFlag.mkOfVec ha hα hinc_a
  let Q := PointHyperplaneFlag.mkOfVec hb hβ hinc_b
  let H₁' := quasiSingularHyperplane Q.point Q.hyperplane
  let α' := vecMap ρ.toRingHom α
  let β' := vecMap ρ.toRingHom β
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) F := rankOneMatrix a α' + rankOneMatrix b β'
  let H₂ := matrixHyperplane M ρ
  have hli_ab : ∀ c₁ c₂ : F, c₁ • a + c₂ • b = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hsum
    have hdot : α ⬝ᵥ (c₁ • a + c₂ • b) = 0 := by rw [hsum, dotProduct_zero]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hinc_a, smul_eq_mul, smul_eq_mul,
      mul_zero, zero_add] at hdot
    have hc₂ : c₂ = 0 := (mul_eq_zero.mp hdot).resolve_right hαb
    rw [hc₂, zero_smul, add_zero] at hsum
    exact ⟨(smul_eq_zero.mp hsum).resolve_right ha, hc₂⟩
  have hM_rk : M.rank = 2 := by
    refine rank_rankOneMatrix_add_eq_two hli_ab
      (u := vecMap ρ.toRingHom a) (v := vecMap ρ.toRingHom b) ?_ ?_ ?_ ?_
    · rw [dotProduct_vecMap, hinc_a, map_zero]
    · rw [dotProduct_vecMap]; exact (map_ne_zero_iff ρ ρ.injective).mpr hαb
    · rw [dotProduct_vecMap, hinc_b, map_zero]
    · rw [dotProduct_vecMap]; exact (map_ne_zero_iff ρ ρ.injective).mpr hβa
  have hM0 : M ≠ 0 := fun h0 ↦ by rw [h0, Matrix.rank_zero] at hM_rk; omega
  have hM1 : ρ = RingEquiv.refl F →
      M ∉ F ∙ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) := by
    intro hρ hmem
    subst hρ
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp hmem
    have hrk := two_le_rank_rankOne_add_rankOne_add_smul_one hn ha hb hα hβ
      hinc_a hinc_b hαb hβa (-d)
    have hM_eq : M = rankOneMatrix a α + rankOneMatrix b β := rfl
    rw [← hM_eq, ← hd, neg_smul, add_neg_cancel, Matrix.rank_zero] at hrk
    omega
  have hnot_qs : ¬ IsQuasiSingularHyperplane n F H₂ := by
    by_cases hρ : ρ = RingEquiv.refl F
    · subst hρ
      rw [isQuasiSingularHyperplane_matrixHyperplane_refl_iff hn (hM1 rfl)]
      rintro ⟨c, hc⟩
      have hrk := two_le_rank_rankOne_add_rankOne_add_smul_one hn ha hb hα hβ
        hinc_a hinc_b hαb hβa c
      change 2 ≤ (M + c • 1).rank at hrk
      omega
    · rw [isQuasiSingularHyperplane_matrixHyperplane_iff_of_ne_refl hn hρ hM0]
      omega
  have hinter_eq : quasiSingularHyperplane P.point P.hyperplane ∩ H₂ =
      quasiSingularHyperplane P.point P.hyperplane ∩ H₁' := by
    have hP_mat : quasiSingularHyperplane P.point P.hyperplane =
        matrixHyperplane (rankOneMatrix a α') ρ :=
      quasiSingularHyperplane_eq_matrixHyperplane ha hα ρ
    have hQ_mat : H₁' = matrixHyperplane (rankOneMatrix b β') ρ :=
      quasiSingularHyperplane_eq_matrixHyperplane hb hβ ρ
    ext X
    obtain ⟨x, ξ, hx, hξ, hinc, rfl⟩ := X.exists_vec_rep
    simp only [Set.mem_inter_iff]
    rw [hP_mat, hQ_mat, mem_matrixHyperplane_mkOfVec_iff hx hξ hinc,
      mem_matrixHyperplane_mkOfVec_iff hx hξ hinc,
      mem_matrixHyperplane_mkOfVec_iff hx hξ hinc]
    have hsum : ξ ⬝ᵥ M.mulVec (vecMap ρ.toRingHom x) =
        ξ ⬝ᵥ (rankOneMatrix a α').mulVec (vecMap ρ.toRingHom x) +
          ξ ⬝ᵥ (rankOneMatrix b β').mulVec (vecMap ρ.toRingHom x) := by
      simp [M, Matrix.add_mulVec, dotProduct_add]
    rw [hsum]
    constructor
    · rintro ⟨h1, h12⟩; rw [h1, zero_add] at h12; exact ⟨h1, h12⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h1, h2, add_zero]⟩
  have hH₂_geom : (lieFlagGeometry n hn F).IsGeometricHyperplane H₂ :=
    isGeometricHyperplane_matrixHyperplane hn hM0 hM1
  have hH₂_max : (lieFlagGeometry n hn F).IsMaximalSubspace H₂ :=
    isMaximalSubspace_of_isGeometricHyperplane hn hndeg hH₂_geom
  have hH₂_ar : (unifiedEmbedding n hn F ρ).ArisesFrom H₂ :=
    (arisesFrom_unifiedEmbedding_matrixHyperplane hn hndeg hM0 hM1).1
  have hH₂_uniq : ∀ τ : F ≃+* F, (unifiedEmbedding n hn F τ).ArisesFrom H₂ → τ = ρ :=
    fun τ hτ ↦
      arisesFrom_unifiedEmbedding_eq_of_not_isQuasiSingularHyperplane hn hnot_qs hτ hH₂_ar
  have hsub_props : ∀ (hSub₁ : (lieFlagGeometry n hn F).IsSubspace
        (quasiSingularHyperplane P.point P.hyperplane))
      (hNe₁ : (quasiSingularHyperplane P.point P.hyperplane).Nonempty)
      (hConn₁ : ∀ x y : quasiSingularHyperplane P.point P.hyperplane,
        Relation.ReflTransGen
          (fun a b : quasiSingularHyperplane P.point P.hyperplane ↦
            (lieFlagGeometry n hn F).collinearGraph.Adj a.1 b.1) x y),
      ((lieFlagGeometry n hn F).subspaceGeometry _ hSub₁ hNe₁ hConn₁).IsGeometricHyperplane
        (Subtype.val ⁻¹' (quasiSingularHyperplane P.point P.hyperplane ∩ H₂)) ∧
      ((lieFlagGeometry n hn F).subspaceGeometry _ hSub₁ hNe₁ hConn₁).IsMaximalSubspace
        (Subtype.val ⁻¹' (quasiSingularHyperplane P.point P.hyperplane ∩ H₂)) ∧
      ∀ τ : F ≃+* F,
        ((unifiedEmbedding n hn F τ).restrictSubspace _ hSub₁ hNe₁ hConn₁).ArisesFrom
          (Subtype.val ⁻¹' (quasiSingularHyperplane P.point P.hyperplane ∩ H₂)) := by
    intro hSub₁ hNe₁ hConn₁
    have h12_geom := isGeometricHyperplane_inter_singularHyperplane hn hdist hSub₁ hNe₁ hConn₁
    have h12_max := isMaximalSubspace_inter_singularHyperplane hn hdist hSub₁ hNe₁ hConn₁
    have h12_pre : (Subtype.val : quasiSingularHyperplane P.point P.hyperplane → _) ⁻¹'
        (quasiSingularHyperplane P.point P.hyperplane ∩ H₂) =
        Subtype.val ⁻¹' (quasiSingularHyperplane P.point P.hyperplane ∩ H₁') := by
      rw [hinter_eq]
    refine ⟨h12_pre ▸ h12_geom, h12_pre ▸ h12_max, fun τ ↦ ?_⟩
    rw [h12_pre]
    let ε_τ := unifiedEmbedding n hn F τ
    have har1 : ε_τ.ArisesFrom (quasiSingularHyperplane P.point P.hyperplane) :=
      arisesFrom_unifiedEmbedding_of_isQuasiSingularHyperplane hn τ
        ⟨P.point, P.hyperplane, P.isHyperplane, rfl⟩
    have har1' : ε_τ.ArisesFrom H₁' :=
      arisesFrom_unifiedEmbedding_of_isQuasiSingularHyperplane hn τ
        ⟨Q.point, Q.hyperplane, Q.isHyperplane, rfl⟩
    let ℋ₁ := Projectivization.Subspace.span (ε_τ '' quasiSingularHyperplane P.point P.hyperplane)
    let ℋ₁' := Projectivization.Subspace.span (ε_τ '' H₁')
    have hne_ℋ : ℋ₁ ≠ ℋ₁' := fun hEq ↦ by
      have hP_in : P ∈ H₁' := by
        have hEq' : Projectivization.Subspace.span (ε_τ '' H₁') =
            Projectivization.Subspace.span
              (ε_τ '' quasiSingularHyperplane P.point P.hyperplane) := hEq.symm
        rw [har1'.2.2, hEq', ← har1.2.2]
        exact Or.inl P.incident
      obtain ⟨hpQ, hqP⟩ := (lieFlagGeometry_dist_eq_three_iff hn).mp hdist
      exact hP_in.elim hpQ hqP
    have hco_sub : IsCoatom ((ℋ₁' ⊓ ℋ₁).submodule.comap ℋ₁.submodule.subtype) :=
      isCoatom_comap_inf_of_isProjHyperplane_ne har1'.2.1 har1.2.1 hne_ℋ.symm
    let ℋ_sub := ((ℋ₁' ⊓ ℋ₁).submodule.comap ℋ₁.submodule.subtype).projectivization
    have hℋ_sub : IsProjHyperplane ℋ_sub := by
      rw [isProjHyperplane_iff_isCoatom_submodule,
        Projectivization.Subspace.submodule.apply_symm_apply]
      exact hco_sub
    have hpre_sub : (ε_τ.restrictSubspace _ hSub₁ hNe₁ hConn₁) ⁻¹' (ℋ_sub : Set _) =
        Subtype.val ⁻¹' (quasiSingularHyperplane P.point P.hyperplane ∩ H₁') := by
      ext s
      rw [Set.mem_preimage, SetLike.mem_coe, ε_τ.restrictSubspace_apply _ hSub₁ hNe₁ hConn₁ s,
        ← Projectivization.Subspace.mem_submodule_iff ℋ_sub (ε_τ.subtype_rep_ne_zero _ s)]
      have hsub_eq : ℋ_sub.submodule = (ℋ₁' ⊓ ℋ₁).submodule.comap ℋ₁.submodule.subtype :=
        Projectivization.Subspace.submodule.apply_symm_apply _
      rw [hsub_eq, Submodule.mem_comap, Submodule.coe_subtype,
        Projectivization.Subspace.submodule_inf, Submodule.mem_inf]
      have hmem1 : (ε_τ s.1).rep ∈ ℋ₁.submodule := ε_τ.rep_mem_span_image _ s
      have hiff1' : (ε_τ s.1).rep ∈ ℋ₁'.submodule ↔ s.1 ∈ H₁' := by
        rw [Projectivization.Subspace.mem_submodule_iff ℋ₁' (ε_τ s.1).rep_ne_zero,
          (ε_τ s.1).mk_rep]
        constructor
        · intro h; rw [har1'.2.2]; exact h
        · intro h; rw [har1'.2.2] at h; exact h
      simp only [Set.mem_preimage, Set.mem_inter_iff, s.2, true_and, hmem1, and_true]
      exact hiff1'
    rw [← hpre_sub]
    exact (ε_τ.restrictSubspace _ hSub₁ hNe₁ hConn₁).arisesFrom_preimage_of_isMaximalSubspace
      hℋ_sub (hpre_sub ▸ h12_max)
  have hSub₁ := (isGeometricHyperplane_quasiSingularHyperplane hn P.point P.isHyperplane).1
  have hNe₁ : (quasiSingularHyperplane P.point P.hyperplane).Nonempty := ⟨P, Or.inl P.incident⟩
  have hConn₁ := connected_quasiSingularHyperplane hn P.point P.isHyperplane
  have har1_ρ : (unifiedEmbedding n hn F ρ).ArisesFrom
      (quasiSingularHyperplane P.point P.hyperplane) :=
    arisesFrom_unifiedEmbedding_of_isQuasiSingularHyperplane hn ρ
      ⟨P.point, P.hyperplane, P.isHyperplane, rfl⟩
  have har12_ρ : (unifiedEmbedding n hn F ρ).ArisesWithin
      (quasiSingularHyperplane P.point P.hyperplane ∩ H₂)
      (quasiSingularHyperplane P.point P.hyperplane) :=
    ((unifiedEmbedding n hn F ρ).restrictSubspace_arisesFrom_iff_arisesWithin
      hSub₁ hNe₁ hConn₁ har1_ρ.subspaceArisesFrom Set.inter_subset_left
      (hsub_props hSub₁ hNe₁ hConn₁).1).mp ((hsub_props hSub₁ hNe₁ hConn₁).2.2 ρ)
  let ε_ρ := unifiedEmbedding n hn F ρ
  let K_ρ := Projectivization.Subspace.span
    (ε_ρ '' (quasiSingularHyperplane P.point P.hyperplane ∩ H₂))
  let ℋ₁_ρ := Projectivization.Subspace.span
    (ε_ρ '' quasiSingularHyperplane P.point P.hyperplane)
  let ℋ₂_ρ := Projectivization.Subspace.span (ε_ρ '' H₂)
  have hne12_ρ : ℋ₁_ρ ≠ ℋ₂_ρ := fun hEq ↦ by
    have hset : quasiSingularHyperplane P.point P.hyperplane = H₂ := by
      rw [har1_ρ.2.2, hH₂_ar.2.2]
      exact congrArg (fun S : Projectivization.Subspace F _ ↦ ε_ρ ⁻¹' (S : Set _)) hEq
    exact hnot_qs ⟨P.point, P.hyperplane, P.isHyperplane, hset.symm⟩
  have hK_inf : K_ρ = ℋ₁_ρ ⊓ ℋ₂_ρ :=
    eq_inf_of_isCoatom_comap_of_le har1_ρ.2.1 hH₂_ar.2.1 hne12_ρ
      (span_image_mono ε_ρ Set.inter_subset_left)
      (span_image_mono ε_ρ Set.inter_subset_right)
      har12_ρ.isCoatom_comap
  have hco2_ρ : IsCoatom (K_ρ.submodule.comap ℋ₂_ρ.submodule.subtype) := by
    rw [hK_inf]
    exact isCoatom_comap_inf_of_isProjHyperplane_ne har1_ρ.2.1 hH₂_ar.2.1 hne12_ρ
  have hpre_K : quasiSingularHyperplane P.point P.hyperplane ∩ H₂ = ε_ρ ⁻¹' (K_ρ : Set _) :=
    har12_ρ.eq_preimage_of_subspaceArisesFrom har1_ρ.subspaceArisesFrom
  have hwithin_H₂ : ε_ρ.ArisesWithin (quasiSingularHyperplane P.point P.hyperplane ∩ H₂) H₂ := by
    refine ⟨Set.inter_subset_right, hco2_ρ, ?_⟩
    have hK_sub : ε_ρ ⁻¹' (K_ρ : Set _) ⊆ H₂ := fun x hx ↦ (hpre_K ▸ hx).2
    rw [Set.inter_eq_right.mpr hK_sub]
    exact hpre_K
  exact ⟨H₂, hH₂_geom, hH₂_max, hnot_qs, hsub_props, hH₂_ar, hH₂_uniq, hwithin_H₂, hpre_K⟩

/-- Under `[Nontrivial (F ≃+* F)]`, every singular hyperplane `H₁` admits a maximal geometric
hyperplane `H₂` such that `H₁ ∩ H₂` is maximal and arises from every `ε_τ|_{H₁}`, while `H₂`
and `H₁ ∩ H₂` within `H₂` arise from a unique automorphism `ρ`. -/
theorem exists_hyperplane_inter_singular_of_nontrivial_aut {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] [Nontrivial (F ≃+* F)]
    {H₁ : Set (PointHyperplaneFlag n F)} (hH₁ : IsSingularHyperplane n F H₁) :
    ∃ H₂ : Set (PointHyperplaneFlag n F),
      (lieFlagGeometry n hn F).IsGeometricHyperplane H₂ ∧
      (lieFlagGeometry n hn F).IsMaximalSubspace H₂ ∧
      (∀ hSub₁ : (lieFlagGeometry n hn F).IsSubspace H₁,
        ∀ hNe₁ : H₁.Nonempty,
        ∀ hConn₁ : ∀ x y : H₁, Relation.ReflTransGen
          (fun a b : H₁ ↦ (lieFlagGeometry n hn F).collinearGraph.Adj a.1 b.1) x y,
        ((lieFlagGeometry n hn F).subspaceGeometry H₁ hSub₁ hNe₁ hConn₁).IsGeometricHyperplane
          (Subtype.val ⁻¹' (H₁ ∩ H₂)) ∧
        ((lieFlagGeometry n hn F).subspaceGeometry H₁ hSub₁ hNe₁ hConn₁).IsMaximalSubspace
          (Subtype.val ⁻¹' (H₁ ∩ H₂)) ∧
        ∀ τ : F ≃+* F,
          ((unifiedEmbedding n hn F τ).restrictSubspace H₁ hSub₁ hNe₁ hConn₁).ArisesFrom
            (Subtype.val ⁻¹' (H₁ ∩ H₂))) ∧
      ∃! ρ : F ≃+* F,
        (unifiedEmbedding n hn F ρ).ArisesFrom H₂ ∧
        (unifiedEmbedding n hn F ρ).ArisesWithin (H₁ ∩ H₂) H₂ := by
  have hndeg := exists_ne_zero_ne_one_of_nontrivial_aut (F := F)
  obtain ⟨H₂, hgeom, hmax, _, hsub, har, huniq, hwithin, _⟩ :=
    exists_hyperplane_inter_singular_of_aut hn (Or.inr hndeg) (RingEquiv.refl F) hH₁
  exact ⟨H₂, hgeom, hmax, hsub,
    ⟨RingEquiv.refl F, ⟨har, hwithin⟩, fun τ ⟨hτ, _⟩ ↦ huniq τ hτ⟩⟩

end Lemma52

/-! ### Section 5, Lemma 5.3 -/

section Lemma53

/-- Given `ρ ≠ σ` and hyperplanes `H₁, H₂` satisfying the relative-arising properties, Zorn's
lemma produces a maximal subspace `H₃` arising from `unifiedEmbedding n hn F σ` and not from
`unifiedEmbedding n hn F ρ`, satisfying `(H₁ ∩ H₂) ⊂ (H₃ ∩ H₂)`, `H₁ ∩ H₃ = H₁ ∩ H₂`,
`span (ε_σ '' (H₁ ∩ H₂)) = span (ε_σ '' H₁) ⊓ span (ε_σ '' H₃)`, and
`span (ε_σ '' (H₃ ∩ H₂)) = span (ε_σ '' H₃)`. -/
theorem exists_hyperplane_zorn_of_ne {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    {ρ σ : F ≃+* F} (hρσ : ρ ≠ σ)
    {H₁ H₂ : Set (PointHyperplaneFlag n F)}
    (hH₁ : IsSingularHyperplane n F H₁)
    (hSub₁ : (lieFlagGeometry n hn F).IsSubspace H₁)
    (hNe₁ : H₁.Nonempty)
    (hConn₁ : ∀ x y : H₁, Relation.ReflTransGen
      (fun a b : H₁ ↦ (lieFlagGeometry n hn F).collinearGraph.Adj a.1 b.1) x y)
    (hH₂_max : (lieFlagGeometry n hn F).IsMaximalSubspace H₂)
    (hH₂_ar : (unifiedEmbedding n hn F ρ).ArisesFrom H₂)
    (hH₂_uniq : ∀ τ : F ≃+* F, (unifiedEmbedding n hn F τ).ArisesFrom H₂ → τ = ρ)
    (hH₁₂_ρ : (unifiedEmbedding n hn F ρ).ArisesWithin (H₁ ∩ H₂) H₂)
    (hH₁₂_σ : ((unifiedEmbedding n hn F σ).restrictSubspace H₁ hSub₁ hNe₁ hConn₁).ArisesFrom
      (Subtype.val ⁻¹' (H₁ ∩ H₂))) :
    ∃ H₃ : Set (PointHyperplaneFlag n F),
      (unifiedEmbedding n hn F σ).ArisesFrom H₃ ∧
      ¬ (unifiedEmbedding n hn F ρ).ArisesFrom H₃ ∧
      (lieFlagGeometry n hn F).IsMaximalSubspace H₃ ∧
      (H₁ ∩ H₂) ⊂ (H₃ ∩ H₂) ∧
      H₁ ∩ H₃ = H₁ ∩ H₂ ∧
      Projectivization.Subspace.span ((unifiedEmbedding n hn F σ) '' (H₁ ∩ H₂)) =
        Projectivization.Subspace.span ((unifiedEmbedding n hn F σ) '' H₁) ⊓
          Projectivization.Subspace.span ((unifiedEmbedding n hn F σ) '' H₃) ∧
      Projectivization.Subspace.span ((unifiedEmbedding n hn F σ) '' (H₃ ∩ H₂)) =
        Projectivization.Subspace.span ((unifiedEmbedding n hn F σ) '' H₃) := by
  let hnt : Nontrivial (F ≃+* F) := ⟨⟨ρ, σ, hρσ⟩⟩
  let ε_σ := unifiedEmbedding n hn F σ
  let ε_ρ := unifiedEmbedding n hn F ρ
  have hH₁_qs : IsQuasiSingularHyperplane n F H₁ :=
    isQuasiSingularHyperplane_of_isSingularHyperplane hH₁
  have hH₁_ar_σ : ε_σ.ArisesFrom H₁ :=
    arisesFrom_unifiedEmbedding_of_isQuasiSingularHyperplane hn σ hH₁_qs
  have h12_within_σ : ε_σ.ArisesWithin (H₁ ∩ H₂) H₁ := by
    have hGeom :
        ((lieFlagGeometry n hn F).subspaceGeometry H₁ hSub₁ hNe₁ hConn₁).IsGeometricHyperplane
          (Subtype.val ⁻¹' (H₁ ∩ H₂)) := hH₁₂_σ.1
    exact (ε_σ.restrictSubspace_arisesFrom_iff_arisesWithin hSub₁ hNe₁ hConn₁
      hH₁_ar_σ.subspaceArisesFrom Set.inter_subset_left hGeom).mp hH₁₂_σ
  let 𝒳 : Set (Set (PointHyperplaneFlag n F)) :=
    {X | (H₁ ∩ H₂) ⊆ X ∧ X ⊆ H₂ ∧ (lieFlagGeometry n hn F).IsSubspace X ∧
      Projectivization.Subspace.span (ε_σ '' X) ≠ ⊤}
  have h12_in : (H₁ ∩ H₂) ∈ 𝒳 := by
    refine ⟨Set.Subset.rfl, Set.inter_subset_right, hSub₁.inter hH₂_max.1, ?_⟩
    intro htop
    have hle : Projectivization.Subspace.span (ε_σ '' (H₁ ∩ H₂)) ≤
        Projectivization.Subspace.span (ε_σ '' H₁) :=
      span_image_mono ε_σ Set.inter_subset_left
    exact hH₁_ar_σ.2.1.ne_top (top_unique (htop ▸ hle))
  have hchain : ∀ c ⊆ 𝒳, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ 𝒳, ∀ s ∈ c, s ⊆ ub := by
    intro c hc𝒳 hc_chain hc_ne
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨X₀, hX₀⟩ := hc_ne
      exact (hc𝒳 hX₀).1.trans (Set.subset_sUnion_of_mem hX₀)
    · exact Set.sUnion_subset fun X hX ↦ (hc𝒳 hX).2.1
    · rintro ℓ hℓ ⟨x, ⟨hxℓ, X₁, hX₁, hxX₁⟩, y, ⟨hyℓ, X₂, hX₂, hyX₂⟩, hxy⟩ z hzℓ
      rcases hc_chain.total hX₁ hX₂ with h12 | h21
      · exact Set.subset_sUnion_of_mem hX₂
          ((hc𝒳 hX₂).2.2.1.line_subset hℓ hxℓ (h12 hxX₁) hyℓ hyX₂ hxy hzℓ)
      · exact Set.subset_sUnion_of_mem hX₁
          ((hc𝒳 hX₁).2.2.1.line_subset hℓ hxℓ hxX₁ hyℓ (h21 hyX₂) hxy hzℓ)
    · let fdim : Set (PointHyperplaneFlag n F) → ℕ :=
        fun X ↦ Module.finrank F (Projectivization.Subspace.span (ε_σ '' X)).submodule
      let dims : Set ℕ := fdim '' c
      have hdims_ne : dims.Nonempty := hc_ne.image fdim
      have hdims_bdd : BddAbove dims := ⟨Module.finrank F (unifiedSubmodule n F σ), by
        rintro _ ⟨X, _, rfl⟩; exact Submodule.finrank_le _⟩
      obtain ⟨X_m, hX_m, hm_max⟩ := Nat.sSup_mem hdims_ne hdims_bdd
      have hmax : ∀ X ∈ c, fdim X ≤ fdim X_m := fun X hX ↦ by
        rw [hm_max]; exact le_csSup hdims_bdd ⟨X, hX, rfl⟩
      have hsub_m : Projectivization.Subspace.span (ε_σ '' ⋃₀ c) ≤
          Projectivization.Subspace.span (ε_σ '' X_m) := by
        rw [Projectivization.Subspace.span_le_subspace_iff]
        rintro _ ⟨p, ⟨X, hXc, hpX⟩, rfl⟩
        have hX_le : Projectivization.Subspace.span (ε_σ '' X) ≤
            Projectivization.Subspace.span (ε_σ '' X_m) := by
          rcases hc_chain.total hXc hX_m with hXXm | hXmX
          · exact span_image_mono ε_σ hXXm
          · have hsub_le := Projectivization.Subspace.submodule.monotone
              (span_image_mono ε_σ hXmX)
            have hfin_eq : fdim X_m = fdim X :=
              le_antisymm (Submodule.finrank_mono hsub_le) (hmax X hXc)
            have hsub_eq := Submodule.eq_of_le_of_finrank_eq hsub_le hfin_eq
            exact (Projectivization.Subspace.submodule.injective hsub_eq).ge
        exact hX_le (Projectivization.Subspace.subset_span _ ⟨p, hpX, rfl⟩)
      intro htop
      exact (hc𝒳 hX_m).2.2.2 (top_unique (htop ▸ hsub_m))
  obtain ⟨X, h12X, hXmax⟩ := zorn_subset_nonempty 𝒳 hchain (H₁ ∩ H₂) h12_in
  have hX_in : X ∈ 𝒳 := hXmax.prop
  let H := Projectivization.Subspace.span (ε_σ '' X)
  have hH_ne_top : H ≠ ⊤ := hX_in.2.2.2
  have hX_ne_H₂ : X ≠ H₂ := by
    intro hEq
    rcases ε_σ.arisesFrom_or_span_eq_top_of_isMaximalSubspace hH₂_ar.1 hH₂_max with har | htop
    · exact hρσ (hH₂_uniq σ har).symm
    · exact hH_ne_top (by dsimp only [H]; rw [hEq]; exact htop)
  have hX_ssub_H₂ : X ⊂ H₂ :=
    ⟨hX_in.2.1, fun hsub ↦ hX_ne_H₂ (Set.Subset.antisymm hX_in.2.1 hsub)⟩
  obtain ⟨x, hxH₂, hxX⟩ := Set.exists_of_ssubset hX_ssub_H₂
  let X' := PointLineGeometry.Subspace.span (lieFlagGeometry n hn F) (insert x X)
  have hX'_H₂ : (X' : Set (PointHyperplaneFlag n F)) ⊆ H₂ :=
    PointLineGeometry.Subspace.span_le_iff (S := ⟨H₂, hH₂_max.1⟩).mpr
      (Set.insert_subset hxH₂ hX_in.2.1)
  have hX_ssub_X' : X ⊂ (X' : Set (PointHyperplaneFlag n F)) :=
    ⟨Set.Subset.trans (Set.subset_insert x X) (PointLineGeometry.Subspace.subset_span _),
      fun hsub ↦ hxX (hsub (PointLineGeometry.Subspace.subset_span _ (Set.mem_insert x X)))⟩
  have hX'_not : (X' : Set (PointHyperplaneFlag n F)) ∉ 𝒳 := fun hmem ↦
    hX_ssub_X'.2 (hXmax.le_of_ge hmem hX_ssub_X'.1)
  have hX'_span_top : Projectivization.Subspace.span (ε_σ '' (X' : Set _)) = ⊤ := by
    by_contra hne
    exact hX'_not ⟨h12X.trans hX_ssub_X'.1, hX'_H₂, X'.isSubspace, hne⟩
  have hH_sup_top : H ⊔ Projectivization.Subspace.span {ε_σ x} = ⊤ := by
    have hle : Projectivization.Subspace.span (ε_σ '' (X' : Set _)) ≤
        H ⊔ Projectivization.Subspace.span {ε_σ x} := by
      rw [Projectivization.Subspace.span_le_subspace_iff]
      rintro _ ⟨p, hp, rfl⟩
      have himg := ε_σ.image_span_subset_proj_span (insert x X) ⟨p, hp, rfl⟩
      rwa [Set.image_insert_eq, ← Set.singleton_union, Projectivization.Subspace.span_union,
        sup_comm] at himg
    exact top_unique (hX'_span_top ▸ hle)
  have hH_proj : IsProjHyperplane H :=
    isProjHyperplane_of_ne_top_of_sup_span_singleton_eq_top' hH_ne_top hH_sup_top
  let H₃ := ε_σ ⁻¹' (H : Set (ℙ F (unifiedSubmodule n F σ)))
  have hH₃_geom : (lieFlagGeometry n hn F).IsGeometricHyperplane H₃ :=
    ε_σ.isGeometricHyperplane_preimage hH_proj
  have hH₃_max : (lieFlagGeometry n hn F).IsMaximalSubspace H₃ :=
    isMaximalSubspace_of_isGeometricHyperplane hn
      (Or.inr (@exists_ne_zero_ne_one_of_nontrivial_aut F _ hnt)) hH₃_geom
  have hH₃_ar : ε_σ.ArisesFrom H₃ :=
    ε_σ.arisesFrom_preimage_of_isMaximalSubspace hH_proj hH₃_max
  have hspan_H₃ : Projectivization.Subspace.span (ε_σ '' H₃) = H := by
    rw [show H₃ = ε_σ ⁻¹' (H : Set _) from rfl, Set.image_preimage_eq_inter_range]
    exact (ε_σ.arisesFrom_preimage_iff hH_proj).mp hH₃_ar
  have h32_eq_X : H₃ ∩ H₂ = X := by
    have hX_sub : X ⊆ H₃ ∩ H₂ := Set.subset_inter
      (fun p hp ↦ Projectivization.Subspace.subset_span (ε_σ '' X) ⟨p, hp, rfl⟩) hX_in.2.1
    have h32_in : H₃ ∩ H₂ ∈ 𝒳 := by
      refine ⟨h12X.trans hX_sub, Set.inter_subset_right, hH₃_max.1.inter hH₂_max.1, ?_⟩
      intro htop
      have hle : Projectivization.Subspace.span (ε_σ '' (H₃ ∩ H₂)) ≤ H :=
        hspan_H₃ ▸ span_image_mono ε_σ Set.inter_subset_left
      exact hH_ne_top (top_unique (htop ▸ hle))
    exact Set.Subset.antisymm (hXmax.le_of_ge h32_in hX_sub) hX_sub
  have h12_ssub_32 : (H₁ ∩ H₂) ⊂ (H₃ ∩ H₂) := by
    rw [h32_eq_X]
    refine ⟨h12X, fun hsub ↦ ?_⟩
    have hEq : X = H₁ ∩ H₂ := Set.Subset.antisymm hsub h12X
    have hH_lt : H < Projectivization.Subspace.span (ε_σ '' H₁) := by
      have hle : H ≤ Projectivization.Subspace.span (ε_σ '' H₁) := by
        dsimp only [H]; rw [hEq]
        exact span_image_mono ε_σ Set.inter_subset_left
      refine lt_of_le_of_ne hle fun hSpanEq ↦ ?_
      have hcomap_top : (Projectivization.Subspace.span (ε_σ '' (H₁ ∩ H₂))).submodule.comap
          (Projectivization.Subspace.span (ε_σ '' H₁)).submodule.subtype = ⊤ := by
        rw [eq_top_iff]; rintro ⟨w, hw⟩ _
        rw [Submodule.mem_comap, Submodule.coe_subtype]
        have hEq' : H = Projectivization.Subspace.span (ε_σ '' H₁) := hSpanEq
        dsimp only [H] at hEq'; rw [hEq] at hEq'
        rwa [hEq']
      exact h12_within_σ.isCoatom_comap.1 hcomap_top
    exact hH₁_ar_σ.2.1.ne_top (hH_proj.eq_top_of_lt hH_lt)
  have hspan_H₃_32 : Projectivization.Subspace.span (ε_σ '' (H₃ ∩ H₂)) =
      Projectivization.Subspace.span (ε_σ '' H₃) := by
    rw [h32_eq_X, hspan_H₃]
  have hne13_σ : Projectivization.Subspace.span (ε_σ '' H₁) ≠
      Projectivization.Subspace.span (ε_σ '' H₃) := by
    intro hEq
    have h13 : H₁ = H₃ := by
      rw [hH₁_ar_σ.2.2, hH₃_ar.2.2]
      exact congrArg (fun S : Projectivization.Subspace F _ ↦ ε_σ ⁻¹' (S : Set _)) hEq
    exact h12_ssub_32.ne (by rw [← h13])
  have hspan_12_inf : Projectivization.Subspace.span (ε_σ '' (H₁ ∩ H₂)) =
      Projectivization.Subspace.span (ε_σ '' H₁) ⊓
        Projectivization.Subspace.span (ε_σ '' H₃) :=
    eq_inf_of_isCoatom_comap_of_le hH₁_ar_σ.2.1 hH₃_ar.2.1 hne13_σ
      (span_image_mono ε_σ Set.inter_subset_left)
      (span_image_mono ε_σ (h12_ssub_32.1.trans Set.inter_subset_left))
      h12_within_σ.isCoatom_comap
  have h13_eq_12 : H₁ ∩ H₃ = H₁ ∩ H₂ := by
    have hpre_12 := h12_within_σ.eq_preimage_of_subspaceArisesFrom hH₁_ar_σ.subspaceArisesFrom
    have hEq_pre : ε_σ ⁻¹' (Projectivization.Subspace.span (ε_σ '' (H₁ ∩ H₂)) : Set _) =
        H₁ ∩ H₃ := by
      rw [hspan_12_inf]
      ext p
      simp only [Set.mem_preimage, SetLike.mem_coe, Projectivization.Subspace.mem_inf_iff,
        Set.mem_inter_iff]
      constructor
      · rintro ⟨hp1, hp3⟩
        exact ⟨by rw [hH₁_ar_σ.2.2]; exact hp1, by rw [hH₃_ar.2.2]; exact hp3⟩
      · rintro ⟨hp1, hp3⟩
        rw [hH₁_ar_σ.2.2] at hp1
        rw [hH₃_ar.2.2] at hp3
        exact ⟨hp1, hp3⟩
    exact (hpre_12.trans hEq_pre).symm
  have hH₃_not_ρ : ¬ ε_ρ.ArisesFrom H₃ := by
    intro hH₃_ρ
    let K_ρ := Projectivization.Subspace.span (ε_ρ '' (H₁ ∩ H₂))
    let ℋ₂_ρ := Projectivization.Subspace.span (ε_ρ '' H₂)
    let ℋ₃_ρ := Projectivization.Subspace.span (ε_ρ '' H₃)
    have hne23_ρ : ℋ₂_ρ ≠ ℋ₃_ρ := fun hEq ↦ by
      have h23 : H₂ = H₃ := by
        rw [hH₂_ar.2.2, hH₃_ρ.2.2]
        exact congrArg (fun S : Projectivization.Subspace F _ ↦ ε_ρ ⁻¹' (S : Set _)) hEq
      have hX_H₂ : H₃ ∩ H₂ = H₂ := by rw [← h23, Set.inter_self]
      exact hX_ne_H₂ (h32_eq_X.symm.trans hX_H₂)
    have hK_inf : K_ρ = ℋ₂_ρ ⊓ ℋ₃_ρ :=
      eq_inf_of_isCoatom_comap_of_le hH₂_ar.2.1 hH₃_ρ.2.1 hne23_ρ
        (span_image_mono ε_ρ Set.inter_subset_right)
        (span_image_mono ε_ρ (h12_ssub_32.1.trans Set.inter_subset_left))
        hH₁₂_ρ.isCoatom_comap
    have hpre_12_ρ := hH₁₂_ρ.eq_preimage_of_subspaceArisesFrom hH₂_ar.subspaceArisesFrom
    have heq_32 : H₁ ∩ H₂ = H₃ ∩ H₂ := by
      have hK_eq : ε_ρ ⁻¹' (K_ρ : Set _) = H₃ ∩ H₂ := by
        rw [hK_inf]
        ext p
        simp only [Set.mem_preimage, SetLike.mem_coe, Projectivization.Subspace.mem_inf_iff,
          Set.mem_inter_iff]
        constructor
        · rintro ⟨hp2, hp3⟩
          exact ⟨by rw [hH₃_ρ.2.2]; exact hp3, by rw [hH₂_ar.2.2]; exact hp2⟩
        · rintro ⟨hp3, hp2⟩
          rw [hH₂_ar.2.2] at hp2
          rw [hH₃_ρ.2.2] at hp3
          exact ⟨hp2, hp3⟩
      exact hpre_12_ρ.trans hK_eq
    exact h12_ssub_32.ne heq_32
  exact ⟨H₃, hH₃_ar, hH₃_not_ρ, hH₃_max, h12_ssub_32, h13_eq_12, hspan_12_inf, hspan_H₃_32⟩

end Lemma53

/-! ### Theorem 1.6 and Corollary 1.7 -/

section MainTheorem16AndCor17

/-- For any two distinct automorphisms `ρ ≠ σ` of `F`, no projective embedding
`ε : ProjEmbedding (lieFlagGeometry n hn F) D W` (over an arbitrary division ring `D` and possibly
infinite-dimensional vector space `W`) covers both `unifiedEmbedding n hn F σ` and
`unifiedEmbedding n hn F ρ`. -/
theorem not_covers_both_unifiedEmbedding {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    {ρ σ : F ≃+* F} (hρσ : ρ ≠ σ)
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    (ε : ProjEmbedding (lieFlagGeometry n hn F) D W) :
    ¬ (Covers ε (unifiedEmbedding n hn F σ) ∧ Covers ε (unifiedEmbedding n hn F ρ)) := by
  rintro ⟨hcovσ, hcovρ⟩
  have hnt : Nontrivial (F ≃+* F) := ⟨⟨ρ, σ, hρσ⟩⟩
  have hndeg := @exists_ne_zero_ne_one_of_nontrivial_aut F _ hnt
  obtain ⟨P₀⟩ := (lieFlagGeometry n hn F).nonempty_points
  let H₁ := quasiSingularHyperplane P₀.point P₀.hyperplane
  have hH₁ : IsSingularHyperplane n F H₁ := ⟨P₀, rfl⟩
  have hSub₁ : (lieFlagGeometry n hn F).IsSubspace H₁ :=
    (isGeometricHyperplane_quasiSingularHyperplane hn P₀.point P₀.isHyperplane).1
  have hNe₁ : H₁.Nonempty := ⟨P₀, Or.inl P₀.incident⟩
  have hConn₁ := connected_quasiSingularHyperplane hn P₀.point P₀.isHyperplane
  obtain ⟨H₂, _, hH₂_max, hH₂_notqs, hH₂_sub, hH₂_ar, hH₂_uniq, hH₁₂_ρ, _⟩ :=
    exists_hyperplane_inter_singular_of_aut hn (Or.inr hndeg) ρ hH₁
  obtain ⟨h12_geom, h12_max, h12_ar⟩ := hH₂_sub hSub₁ hNe₁ hConn₁
  obtain ⟨H₃, hH₃_σ, hH₃_notρ, hH₃_max, h12_ssub_32, _, _, _⟩ :=
    exists_hyperplane_zorn_of_ne hn hρσ hH₁ hSub₁ hNe₁ hConn₁
      hH₂_max hH₂_ar hH₂_uniq hH₁₂_ρ (h12_ar σ)
  have hH₁_qs : IsQuasiSingularHyperplane n F H₁ :=
    isQuasiSingularHyperplane_of_isSingularHyperplane hH₁
  have hH₁_max : (lieFlagGeometry n hn F).IsMaximalSubspace H₁ :=
    isMaximalSubspace_quasiSingularHyperplane hn P₀.point P₀.isHyperplane
  have hH₁_ε : ε.ArisesFrom H₁ := hcovσ.arisesFrom_of_isMaximalSubspace hH₁_max
    (arisesFrom_unifiedEmbedding_of_isQuasiSingularHyperplane hn σ hH₁_qs)
  have hH₂_ε : ε.ArisesFrom H₂ := hcovρ.arisesFrom_of_isMaximalSubspace hH₂_max hH₂_ar
  have hH₃_ε : ε.ArisesFrom H₃ := hcovσ.arisesFrom_of_isMaximalSubspace hH₃_max hH₃_σ
  have h12_ε : (ε.restrictSubspace H₁ hSub₁ hNe₁ hConn₁).ArisesFrom
      (Subtype.val ⁻¹' (H₁ ∩ H₂)) :=
    (hcovσ.restrictSubspace H₁ hSub₁ hNe₁ hConn₁).arisesFrom_of_isMaximalSubspace
      h12_max (h12_ar σ)
  have hK_within : ε.ArisesWithin (H₁ ∩ H₂) H₁ :=
    (ε.restrictSubspace_arisesFrom_iff_arisesWithin hSub₁ hNe₁ hConn₁
      hH₁_ε.subspaceArisesFrom Set.inter_subset_left h12_geom).mp h12_ε
  let K := Projectivization.Subspace.span (ε '' (H₁ ∩ H₂))
  let ℋ₁ := Projectivization.Subspace.span (ε '' H₁)
  let ℋ₂ := Projectivization.Subspace.span (ε '' H₂)
  let ℋ₃ := Projectivization.Subspace.span (ε '' H₃)
  have hne12 : ℋ₁ ≠ ℋ₂ := fun hEq ↦ by
    have hset : H₁ = H₂ := by
      rw [hH₁_ε.2.2, hH₂_ε.2.2]
      exact congrArg (fun S : Projectivization.Subspace D W ↦ ε ⁻¹' (S : Set _)) hEq
    exact hH₂_notqs (hset ▸ hH₁_qs)
  have hne23 : ℋ₂ ≠ ℋ₃ := fun hEq ↦ by
    have hset : H₂ = H₃ := by
      rw [hH₂_ε.2.2, hH₃_ε.2.2]
      exact congrArg (fun S : Projectivization.Subspace D W ↦ ε ⁻¹' (S : Set _)) hEq
    exact hH₃_notρ (hset ▸ hH₂_ar)
  have hK_inf12 : K = ℋ₁ ⊓ ℋ₂ :=
    eq_inf_of_isCoatom_comap_of_le hH₁_ε.2.1 hH₂_ε.2.1 hne12
      (span_image_mono ε Set.inter_subset_left)
      (span_image_mono ε Set.inter_subset_right)
      hK_within.isCoatom_comap
  have hco2 : IsCoatom (K.submodule.comap ℋ₂.submodule.subtype) := by
    rw [hK_inf12]
    exact isCoatom_comap_inf_of_isProjHyperplane_ne hH₁_ε.2.1 hH₂_ε.2.1 hne12
  have hK_inf23 : K = ℋ₂ ⊓ ℋ₃ :=
    eq_inf_of_isCoatom_comap_of_le hH₂_ε.2.1 hH₃_ε.2.1 hne23
      (span_image_mono ε Set.inter_subset_right)
      (span_image_mono ε (h12_ssub_32.1.trans Set.inter_subset_left))
      hco2
  have hpre_K := hK_within.eq_preimage_of_subspaceArisesFrom hH₁_ε.subspaceArisesFrom
  have heq_32 : H₁ ∩ H₂ = H₃ ∩ H₂ := by
    have hK_eq : ε ⁻¹' (K : Set _) = H₃ ∩ H₂ := by
      rw [hK_inf23]
      ext p
      simp only [Set.mem_preimage, SetLike.mem_coe, Projectivization.Subspace.mem_inf_iff,
        Set.mem_inter_iff]
      constructor
      · rintro ⟨hp2, hp3⟩
        exact ⟨by rw [hH₃_ε.2.2]; exact hp3, by rw [hH₂_ε.2.2]; exact hp2⟩
      · rintro ⟨hp3, hp2⟩
        rw [hH₂_ε.2.2] at hp2
        rw [hH₃_ε.2.2] at hp3
        exact ⟨hp2, hp3⟩
    exact hpre_K.trans hK_eq
  exact h12_ssub_32.ne heq_32

/-- For distinct automorphisms `ρ ≠ σ`, `unifiedEmbedding n hn F ρ` does not cover
`unifiedEmbedding n hn F σ`. -/
theorem not_covers_unifiedEmbedding_of_ne {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    {ρ σ : F ≃+* F} (hρσ : ρ ≠ σ) :
    ¬ Covers (unifiedEmbedding n hn F ρ) (unifiedEmbedding n hn F σ) :=
  fun hcov ↦ not_covers_both_unifiedEmbedding hn hρσ (unifiedEmbedding n hn F ρ)
    ⟨hcov, Covers.refl _⟩

/-- For any nontrivial automorphism `σ`, no projective embedding covers both
`naturalEmbedding n hn F` and `twistedEmbedding n hn F σ hσ`. -/
theorem not_covers_naturalEmbedding_and_twistedEmbedding {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] (σ : F ≃+* F) (hσ : σ ≠ RingEquiv.refl F)
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    (ε : ProjEmbedding (lieFlagGeometry n hn F) D W) :
    ¬ (Covers ε (naturalEmbedding n hn F) ∧ Covers ε (twistedEmbedding n hn F σ hσ)) := by
  rintro ⟨hnat, htw⟩
  exact not_covers_both_unifiedEmbedding hn hσ.symm ε
    ⟨htw.trans (embeddingIso_unifiedEmbedding_of_ne_refl n hn F hσ).symm.covers,
     hnat.trans (embeddingIso_unifiedEmbedding_refl n hn F).symm.covers⟩

/-- For distinct nontrivial automorphisms `ρ ≠ σ`, no projective embedding covers both
`twistedEmbedding n hn F σ hσ` and `twistedEmbedding n hn F ρ hρ`. -/
theorem not_covers_both_twistedEmbedding {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    {ρ σ : F ≃+* F} (hρ : ρ ≠ RingEquiv.refl F) (hσ : σ ≠ RingEquiv.refl F) (hρσ : ρ ≠ σ)
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    (ε : ProjEmbedding (lieFlagGeometry n hn F) D W) :
    ¬ (Covers ε (twistedEmbedding n hn F σ hσ) ∧ Covers ε (twistedEmbedding n hn F ρ hρ)) := by
  rintro ⟨h1, h2⟩
  exact not_covers_both_unifiedEmbedding hn hρσ ε
    ⟨h1.trans (embeddingIso_unifiedEmbedding_of_ne_refl n hn F hσ).symm.covers,
     h2.trans (embeddingIso_unifiedEmbedding_of_ne_refl n hn F hρ).symm.covers⟩

/-- If `F` admits a nontrivial field automorphism, then `lieFlagGeometry n hn F` admits no
absolutely universal projective embedding. -/
theorem not_isAbsolutelyUniversal_of_nontrivial_aut {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] [Nontrivial (F ≃+* F)]
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    (ε : ProjEmbedding (lieFlagGeometry n hn F) D W) :
    ¬ ε.IsAbsolutelyUniversal := by
  intro habs
  obtain ⟨ρ, σ, hρσ⟩ := exists_pair_ne (F ≃+* F)
  exact not_covers_both_unifiedEmbedding hn hρσ ε
    ⟨habs (unifiedEmbedding n hn F σ), habs (unifiedEmbedding n hn F ρ)⟩

end MainTheorem16AndCor17

/-! ### Intended-domain joint non-vacuity witnesses -/

section NonVacuityWitnesses

private lemma frobeniusEquiv_galoisField_two_two_ne_refl :
    frobeniusEquiv (GaloisField 2 2) 2 ≠ RingEquiv.refl (GaloisField 2 2) := by
  classical
  intro hEq
  have hsq : ∀ x : GaloisField 2 2, x ^ 2 = x := fun x ↦ by
    have hx := congrArg (fun f : GaloisField 2 2 ≃+* GaloisField 2 2 ↦ f x) hEq
    rw [frobeniusEquiv_def, RingEquiv.refl_apply] at hx
    exact hx
  have h01 : ∀ x : GaloisField 2 2, x = 0 ∨ x = 1 := fun x ↦ by
    have hmul : x * (x - 1) = 0 := by linear_combination hsq x
    exact (mul_eq_zero.mp hmul).imp id sub_eq_zero.mp
  let f : GaloisField 2 2 → Fin 2 := fun x ↦ if x = 0 then 0 else 1
  have hf : Function.Injective f := by
    intro x y hxy
    rcases h01 x with rfl | rfl <;> rcases h01 y with rfl | rfl <;> simp_all [f]
  have hle : Nat.card (GaloisField 2 2) ≤ 2 := by
    simpa using Nat.card_le_card_of_injective f hf
  have hcard : Nat.card (GaloisField 2 2) = 4 := by
    simpa using GaloisField.card (p := 2) (n := 2) (by decide)
  omega

/-- Positive-characteristic, `n = 2` joint non-vacuity witness on `GaloisField 2 2`: the Frobenius
automorphism `frobeniusEquiv (GaloisField 2 2) 2` is nontrivial, instantiating non-isomorphism,
non-covering, and non-existence of absolutely universal embeddings. -/
theorem witness_nontrivial_aut_galoisField_four :
    let F := GaloisField 2 2
    let frob : F ≃+* F := frobeniusEquiv F 2
    ∃ (hfrob : frob ≠ RingEquiv.refl F),
      ¬ EmbeddingIso (naturalEmbedding 2 le_rfl F) (twistedEmbedding 2 le_rfl F frob hfrob) ∧
      ¬ Covers (naturalEmbedding 2 le_rfl F) (twistedEmbedding 2 le_rfl F frob hfrob) ∧
      ¬ (naturalEmbedding 2 le_rfl F).IsAbsolutelyUniversal ∧
      ∀ ⦃D : Type v⦄ [DivisionRing D] ⦃W : Type w⦄ [AddCommGroup W] [Module D W]
        (ε : ProjEmbedding (lieFlagGeometry 2 le_rfl F) D W),
        ¬ (Covers ε (naturalEmbedding 2 le_rfl F) ∧
          Covers ε (twistedEmbedding 2 le_rfl F frob hfrob)) ∧
        ¬ ε.IsAbsolutelyUniversal := by
  intro F frob
  have hfrob : frob ≠ RingEquiv.refl F := frobeniusEquiv_galoisField_two_two_ne_refl
  have : Nontrivial (F ≃+* F) := ⟨⟨frob, RingEquiv.refl F, hfrob⟩⟩
  refine ⟨hfrob,
    not_embeddingIso_naturalEmbedding_twistedEmbedding le_rfl frob hfrob,
    fun hcov ↦ not_covers_naturalEmbedding_and_twistedEmbedding le_rfl frob hfrob
      (naturalEmbedding 2 le_rfl F) ⟨Covers.refl _, hcov⟩,
    not_isAbsolutelyUniversal_of_nontrivial_aut le_rfl (naturalEmbedding 2 le_rfl F),
    fun _ _ _ _ _ ε ↦
      ⟨not_covers_naturalEmbedding_and_twistedEmbedding le_rfl frob hfrob ε,
       not_isAbsolutelyUniversal_of_nontrivial_aut le_rfl ε⟩⟩

private lemma complex_conjAe_toRingEquiv_ne_refl :
    Complex.conjAe.toRingEquiv ≠ RingEquiv.refl ℂ := by
  intro hEq
  have hi := congrArg (fun f : ℂ ≃+* ℂ ↦ f Complex.I) hEq
  have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
  simp only [AlgEquiv.coe_toRingEquiv, RingEquiv.refl_apply] at hi
  have hconj : Complex.conjAe Complex.I = -Complex.I := by
    change starRingEnd ℂ Complex.I = -Complex.I
    exact Complex.conj_I
  rw [hconj] at hi
  have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination -hi
  exact absurd ((mul_eq_zero.mp h2I).resolve_right hI0) (by norm_num)

/-- Characteristic-zero, `n = 3` joint non-vacuity witness on `ℂ` with complex conjugation:
instantiates non-isomorphism, non-covering, and non-existence of absolutely universal
embeddings. -/
theorem witness_nontrivial_aut_complex :
    let conj : ℂ ≃+* ℂ := Complex.conjAe.toRingEquiv
    ∃ (hconj : conj ≠ RingEquiv.refl ℂ),
      ¬ EmbeddingIso (naturalEmbedding 3 (by decide) ℂ)
          (twistedEmbedding 3 (by decide) ℂ conj hconj) ∧
      ¬ Covers (naturalEmbedding 3 (by decide) ℂ)
          (twistedEmbedding 3 (by decide) ℂ conj hconj) ∧
      ¬ (naturalEmbedding 3 (by decide) ℂ).IsAbsolutelyUniversal ∧
      ∀ ⦃D : Type v⦄ [DivisionRing D] ⦃W : Type w⦄ [AddCommGroup W] [Module D W]
        (ε : ProjEmbedding (lieFlagGeometry 3 (by decide) ℂ) D W),
        ¬ (Covers ε (naturalEmbedding 3 (by decide) ℂ) ∧
          Covers ε (twistedEmbedding 3 (by decide) ℂ conj hconj)) ∧
        ¬ ε.IsAbsolutelyUniversal := by
  intro conj
  have hconj : conj ≠ RingEquiv.refl ℂ := complex_conjAe_toRingEquiv_ne_refl
  have : Nontrivial (ℂ ≃+* ℂ) := ⟨⟨conj, RingEquiv.refl ℂ, hconj⟩⟩
  refine ⟨hconj,
    not_embeddingIso_naturalEmbedding_twistedEmbedding (by decide) conj hconj,
    fun hcov ↦ not_covers_naturalEmbedding_and_twistedEmbedding (by decide) conj hconj
      (naturalEmbedding 3 (by decide) ℂ) ⟨Covers.refl _, hcov⟩,
    not_isAbsolutelyUniversal_of_nontrivial_aut (by decide) (naturalEmbedding 3 (by decide) ℂ),
    fun _ _ _ _ _ ε ↦
      ⟨not_covers_naturalEmbedding_and_twistedEmbedding (by decide) conj hconj ε,
       not_isAbsolutelyUniversal_of_nontrivial_aut (by decide) ε⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2306_17079
