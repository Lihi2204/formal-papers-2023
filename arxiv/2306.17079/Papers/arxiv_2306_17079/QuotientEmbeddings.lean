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

public import Papers.arxiv_2306_17079.MatrixHyperplanes
public import Mathlib.Algebra.CharP.Defs

import Mathlib.Algebra.CharP.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Quotient Embeddings, Polarized Classification, Characteristic-2 Erratum, and Conjectures

This file formalizes Section 6 and the open conjectures (Conjectures 1.1, 1.2, and 6.3) of
Antonio Pasini, *Embeddings and hyperplanes of the Lie incidence geometry
$A_{n,\{1,n\}}(\mathbb{F})$* (`arXiv:2306.17079v1`), under standard Lean axioms.

## Main declarations

* Covering/quotient invariance: `Covers.vectorRank_le`, `EmbeddingIso.isRelativelyUniversal_iff`,
  `ProjEmbedding.embeddingIso_quotient_iff_eq_bot`.
* Lemma 6.1 and characteristic-2 erratum:
  `definesQuotient_of_forall_three_le_rank`,
  `forall_three_le_rank_of_definesQuotient_naturalEmbedding`,
  `rankTwoTracelessCounterexample`, `definesQuotient_rankTwoTracelessCounterexample`,
  `exists_definesQuotient_rank_two_zmod2`.
* `[I]`-quotients and Theorem 6.2: `one_mem_tracelessSubmodule_iff`,
  `definesQuotient_one_unified_of_ne_refl`, `definesQuotient_one_natural`,
  `ProjEmbedding.IsPolarized`, `Covers.isPolarized`, `not_isPolarized_quotient_of_ne_refl`,
  `not_isPolarized_quotient_natural_of_not_mem`, `isPolarized_quotient_one_natural`,
  `eq_projectivization_span_one_of_isPolarized_quotient_natural`.
* Remark 4 & open conjectures: `arisesFrom_quotient_matrixHyperplane_iff`,
  `arisesFrom_quotient_one_natural_rankOne_iff`, `NaturalEmbeddingAbsolutelyUniversalConjecture`,
  `UnifiedEmbeddingRelativelyUniversalConjecture`, `PolarizedEmbeddingsClassificationConjecture`.

## Source correspondence

* Conjecture 1.1 (`\label{Conj Main}`, 163–165): `NaturalEmbeddingAbsolutelyUniversalConjecture`.
* Conjecture 1.2 (`\label{Main Conj}`, 169–171): `UnifiedEmbeddingRelativelyUniversalConjecture`.
* Section 6, Lemma 6.1 (`\label{quot1}`, lines 633–637):
  `definesQuotient_of_forall_three_le_rank`,
  `forall_three_le_rank_of_definesQuotient_naturalEmbedding`.
* Section 6, `[I]`-quotients (line 639): `one_mem_tracelessSubmodule_iff`,
  `definesQuotient_one_unified_of_ne_refl`, `definesQuotient_one_natural`.
* Section 6, Theorem 6.2 (`\label{quot2}`, lines 648–653): `ProjEmbedding.IsPolarized`,
  `Covers.isPolarized`, `not_isPolarized_quotient_of_ne_refl`,
  `not_isPolarized_quotient_natural_of_not_mem`, `isPolarized_quotient_one_natural`,
  `eq_projectivization_span_one_of_isPolarized_quotient_natural`.
* Section 6, Remark 4 (lines 655–658): `arisesFrom_quotient_matrixHyperplane_iff`,
  `arisesFrom_quotient_one_natural_rankOne_iff`,
  `arisesFrom_quotient_one_natural_iff_singular`.
* Conjecture 6.3 (`\label{last conj}`, 660–662): `PolarizedEmbeddingsClassificationConjecture`.

## Formalization Notes

* In Lemma 6.1 (`\label{quot1}`, lines 633–637), the converse direction for
  $\varepsilon_{\mathrm{nat}}$ requires $\mathrm{char}(\mathbb{F}) \neq 2$. When `(2 : F) = 0`,
  the traceless matrix $E_{0,0} + E_{1,1}$ has rank `2` (`rankTwoTracelessCounterexample_rank`)
  yet cannot be written as a sum of two traceless rank-one matrices, so its projective point still
  defines a quotient of `naturalEmbedding` (`definesQuotient_rankTwoTracelessCounterexample`,
  `exists_definesQuotient_rank_two_zmod2`). Under `(2 : F) ≠ 0`, the converse holds
  (`forall_three_le_rank_of_definesQuotient_naturalEmbedding`).
* In Remark 4 (lines 655–658), the general characterization
  `arisesFrom_quotient_matrixHyperplane_iff` for $\mathcal{H}_{N,\sigma}$ uses maximality of
  $\mathcal{H}_{N,\sigma}$ (hence `3 ≤ n ∨ ∃ c : F, c ≠ 0 ∧ c ≠ 1`, matching Proposition 2.3's
  `(2, ZMod 2)` restriction; refuted at `(2, ZMod 2)` by
  `exists_quotient_matrixHyperplane_saturationForm_zero_not_arisesFrom` and
  `exists_natural_quotient_saturationForm_zero_not_arisesFrom` in `MatrixHyperplanes.lean`),
  whereas the specialization to $\varepsilon_{\mathrm{nat}}/[I]$ and quasi-singular hyperplanes
  holds unconditionally for all `n ≥ 2` and all fields `F`
  (`arisesFrom_quotient_one_natural_rankOne_iff`,
  `arisesFrom_quotient_one_natural_iff_singular`).
-/

public section

namespace Papers.arxiv_2306_17079

open scoped LinearAlgebra.Projectivization Matrix

universe u v w v' w'

/-! ### General covering, quotient, and universality helpers -/

section CoveringAndIsoHelpers

/-- A covering morphism `Covers ε₁ ε₂` implies `ε₂.vectorRank ≤ ε₁.vectorRank`, in arbitrary
dimensions. -/
theorem Covers.vectorRank_le {P : Type u} {Γ : PointLineGeometry P}
    {D₁ : Type v} [DivisionRing D₁] {W₁ : Type w} [AddCommGroup W₁] [Module D₁ W₁]
    {D₂ : Type v'} [DivisionRing D₂] {W₂ : Type w'} [AddCommGroup W₂] [Module D₂ W₂]
    {ε₁ : ProjEmbedding Γ D₁ W₁} {ε₂ : ProjEmbedding Γ D₂ W₂}
    (hcov : Covers ε₁ ε₂) : ε₂.vectorRank ≤ ε₁.vectorRank := by
  obtain ⟨ϕ⟩ := hcov; obtain ⟨σ, f, hker, hf⟩ := ϕ.exists_semilinear
  have hfsurj := ϕ.surjective_semilinear_lift σ f hker hf
  let qMap : W₁ ⧸ LinearMap.ker f →ₛₗ[σ.toRingHom] W₂ := (LinearMap.ker f).liftQ f le_rfl
  have hqinj : Function.Injective qMap :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  have hqsurj : Function.Surjective qMap := fun w ↦
    let ⟨v, hv⟩ := hfsurj w; ⟨Submodule.Quotient.mk v, hv⟩
  have hqlift := lift_rank_eq_of_equiv_equiv σ
    (AddEquiv.ofBijective qMap.toAddMonoidHom ⟨hqinj, hqsurj⟩) σ.bijective qMap.map_smulₛₗ
  have hqle : Module.rank D₁ (W₁ ⧸ LinearMap.ker f) ≤ Module.rank D₁ W₁ :=
    le_self_add.trans_eq (Submodule.rank_quotient_add_rank (LinearMap.ker f))
  have hrank : Cardinal.lift.{w} (Module.rank D₂ W₂) ≤ Cardinal.lift.{w'} (Module.rank D₁ W₁) :=
    hqlift.symm.le.trans (Cardinal.lift_le.mpr hqle)
  rw [ProjEmbedding.vectorRank_def, ProjEmbedding.vectorRank_def]
  simpa using OrderHomClass.mono (Cardinal.toENat : Cardinal.{max w w'} →+*o ℕ∞) hrank

/-- Relative universality is invariant under `EmbeddingIso`. -/
theorem EmbeddingIso.isRelativelyUniversal_iff {P : Type u} {Γ : PointLineGeometry P}
    {D₁ : Type v} [DivisionRing D₁] {W₁ : Type w} [AddCommGroup W₁] [Module D₁ W₁]
    {D₂ : Type v'} [DivisionRing D₂] {W₂ : Type w'} [AddCommGroup W₂] [Module D₂ W₂]
    {ε₁ : ProjEmbedding Γ D₁ W₁} {ε₂ : ProjEmbedding Γ D₂ W₂} (hiso : EmbeddingIso ε₁ ε₂) :
    ε₁.IsRelativelyUniversal ↔ ε₂.IsRelativelyUniversal := by
  simp only [ProjEmbedding.isRelativelyUniversal_iff_forall_covers_imp_iso]
  exact ⟨fun h _ _ _ _ _ ε' hcov ↦ (h ε' (hcov.trans hiso.symm.covers)).trans hiso,
    fun h _ _ _ _ _ ε' hcov ↦ (h ε' (hcov.trans hiso.covers)).trans hiso.symm⟩

/-- A quotient embedding `ε.quotient K hK` is isomorphic to `ε` if and only if `K = ⊥`. -/
theorem ProjEmbedding.embeddingIso_quotient_iff_eq_bot {P : Type u} {Γ : PointLineGeometry P}
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    (ε : ProjEmbedding Γ D W) {K : Projectivization.Subspace D W} (hK : ε.DefinesQuotient K) :
    EmbeddingIso ε (ε.quotient K hK) ↔ K = ⊥ := by
  refine ⟨fun hiso ↦ ?_, fun h ↦ by
    subst h; exact ⟨ε.quotientHom ⊥ hK, ε.ker_quotientHom ⊥ hK⟩⟩
  obtain ⟨ψ⟩ := hiso.symm.covers
  have hcomp : ψ.comp (ε.quotientHom K hK) = EmbeddingHom.id ε := Subsingleton.elim _ _
  refine le_bot_iff.mp fun x hxK ↦ ?_
  have hxc : x ∈ (ψ.comp (ε.quotientHom K hK)).ker :=
    (ProjSpaceHom.mem_comp_ker_iff ψ.toProjSpaceHom _).mpr fun hx' ↦
      (hx' ((ε.ker_quotientHom K hK).symm ▸ hxK)).elim
  rwa [hcomp, EmbeddingHom.ker_id] at hxc

end CoveringAndIsoHelpers

/-! ### Private linear-equivalence transport and rank helpers -/

section InternalHelpers

private lemma embeddingIso_quotient_of_eq {P : Type u} {Γ : PointLineGeometry P}
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    (ε : ProjEmbedding Γ D W) {K₁ K₂ : Projectivization.Subspace D W}
    (hEq : K₁ = K₂) (hK₁ : ε.DefinesQuotient K₁) (hK₂ : ε.DefinesQuotient K₂) :
    EmbeddingIso (ε.quotient K₁ hK₁) (ε.quotient K₂ hK₂) := by
  cases hEq; exact EmbeddingIso.refl _

private lemma projectivization_map_comap {F : Type*} [Field F]
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module F W₁] [AddCommGroup W₂] [Module F W₂]
    (e : W₁ ≃ₗ[F] W₂) (S : Submodule F W₂) :
    Projectivization.Subspace.map e.toLinearMap e.injective
      (S.comap e.toLinearMap).projectivization = S.projectivization := by
  apply Projectivization.Subspace.submodule.injective
  simp [Submodule.map_comap_eq_of_surjective e.surjective]

private lemma projectivization_map {F : Type*} [Field F]
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module F W₁] [AddCommGroup W₂] [Module F W₂]
    (e : W₁ ≃ₗ[F] W₂) (S : Submodule F W₁) :
    Projectivization.Subspace.map e.toLinearMap e.injective S.projectivization =
      (S.map e.toLinearMap).projectivization := by
  apply Projectivization.Subspace.submodule.injective; simp

private lemma map_unified_refl_eq_natural {n : ℕ} (hn : 2 ≤ n) (F : Type u) [Field F]
    (P : PointHyperplaneFlag n F) :
    let e := LinearEquiv.ofEq (unifiedSubmodule n F (RingEquiv.refl F))
      (tracelessSubmodule n F) (unifiedSubmodule_refl n F)
    Projectivization.map e.toLinearMap e.injective
        (unifiedEmbedding n hn F (RingEquiv.refl F) P) = naturalEmbedding n hn F P := by
  intro e; obtain ⟨x, α, hx, hα, hinc, rfl⟩ := P.exists_vec_rep
  rw [unifiedEmbedding_mkOfVec, Projectivization.map_mk, naturalEmbedding_mkOfVec]; rfl

private lemma map_unified_ne_refl_eq_twisted {n : ℕ} (hn : 2 ≤ n) (F : Type u) [Field F]
    {σ : F ≃+* F} (hσ : σ ≠ RingEquiv.refl F) (P : PointHyperplaneFlag n F) :
    let e := LinearEquiv.ofTop (unifiedSubmodule n F σ) (unifiedSubmodule_of_ne_refl n F hσ)
    Projectivization.map e.toLinearMap e.injective (unifiedEmbedding n hn F σ P) =
      twistedEmbedding n hn F σ hσ P := by
  intro e; obtain ⟨x, α, hx, hα, hinc, rfl⟩ := P.exists_vec_rep
  rw [unifiedEmbedding_mkOfVec, Projectivization.map_mk, twistedEmbedding_mkOfVec]; rfl

private lemma submodule_span_image_of_linearEquiv {P : Type*} {Γ : PointLineGeometry P}
    {F : Type*} [Field F] {W₁ W₂ : Type*} [AddCommGroup W₁] [Module F W₁]
    [AddCommGroup W₂] [Module F W₂] {ε₁ : ProjEmbedding Γ F W₁} {ε₂ : ProjEmbedding Γ F W₂}
    (e : W₁ ≃ₗ[F] W₂)
    (hpt : ∀ p : P, Projectivization.map e.toLinearMap e.injective (ε₁ p) = ε₂ p)
    (X : Set P) :
    (Projectivization.Subspace.span (ε₂ '' X)).submodule =
      (Projectivization.Subspace.span (ε₁ '' X)).submodule.map e.toLinearMap := by
  have hproj : Projectivization.Subspace.span (ε₂ '' X) =
      Projectivization.Subspace.map e.toLinearMap e.injective
        (Projectivization.Subspace.span (ε₁ '' X)) := by
    refine le_antisymm ?_ ?_
    · rw [Projectivization.Subspace.span_le_subspace_iff]; rintro _ ⟨p, hpX, rfl⟩
      rw [SetLike.mem_coe, Projectivization.Subspace.mem_map_iff]
      exact ⟨ε₁ p, Projectivization.Subspace.subset_span _ ⟨p, hpX, rfl⟩, hpt p⟩
    · rw [Projectivization.Subspace.map_le_iff_le_comap,
        Projectivization.Subspace.span_le_subspace_iff]
      rintro _ ⟨p, hpX, rfl⟩; rw [SetLike.mem_coe, Projectivization.Subspace.mem_comap_iff, hpt p]
      exact Projectivization.Subspace.subset_span _ ⟨p, hpX, rfl⟩
  rw [hproj, Projectivization.Subspace.submodule_map]

private lemma definesQuotient_map_of_linearEquiv_iff {P : Type*} {Γ : PointLineGeometry P}
    {F : Type*} [Field F] {W₁ W₂ : Type*} [AddCommGroup W₁] [Module F W₁]
    [AddCommGroup W₂] [Module F W₂] {ε₁ : ProjEmbedding Γ F W₁} {ε₂ : ProjEmbedding Γ F W₂}
    (e : W₁ ≃ₗ[F] W₂)
    (hpt : ∀ p : P, Projectivization.map e.toLinearMap e.injective (ε₁ p) = ε₂ p)
    (K : Projectivization.Subspace F W₁) :
    ε₂.DefinesQuotient (Projectivization.Subspace.map e.toLinearMap e.injective K) ↔
      ε₁.DefinesQuotient K := by
  have hsubpt : ∀ p : P, (ε₂ p).submodule = (ε₁ p).submodule.map e.toLinearMap := fun p ↦ by
    rw [← Projectivization.Subspace.submodule_span_singleton (ε₂ p),
      ← Projectivization.Subspace.submodule_span_singleton (ε₁ p)]
    simpa only [Set.image_singleton] using submodule_span_image_of_linearEquiv e hpt {p}
  simp only [ProjEmbedding.definesQuotient_iff_disjoint_submodule,
    Projectivization.Subspace.submodule_map]
  refine forall₂_congr fun p q ↦ ?_; rw [hsubpt p, hsubpt q, ← Submodule.map_sup]
  constructor
  · intro hdisj; rw [disjoint_iff, Submodule.eq_bot_iff] at hdisj ⊢; intro u ⟨huK, huPQ⟩
    exact e.injective ((hdisj (e u) ⟨Submodule.mem_map_of_mem huK,
      Submodule.mem_map_of_mem huPQ⟩).trans (map_zero e).symm)
  · intro hdisj; rw [disjoint_iff, Submodule.eq_bot_iff] at hdisj ⊢
    rintro w ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, heq⟩⟩
    obtain rfl : u₁ = u₂ := e.injective heq.symm; rw [hdisj u₁ ⟨hu₁, hu₂⟩, map_zero]

private lemma embeddingIso_quotient_of_linearEquiv {P : Type u} {Γ : PointLineGeometry P}
    {F : Type v} [Field F] {W₁ : Type w} [AddCommGroup W₁] [Module F W₁]
    {W₂ : Type w'} [AddCommGroup W₂] [Module F W₂] {ε₁ : ProjEmbedding Γ F W₁}
    {ε₂ : ProjEmbedding Γ F W₂} (e : W₁ ≃ₗ[F] W₂)
    (hpt : ∀ p : P, Projectivization.map e.toLinearMap e.injective (ε₁ p) = ε₂ p)
    {K : Projectivization.Subspace F W₁} (hK : ε₁.DefinesQuotient K) :
    EmbeddingIso (ε₁.quotient K hK)
      (ε₂.quotient (Projectivization.Subspace.map e.toLinearMap e.injective K)
        ((definesQuotient_map_of_linearEquiv_iff e hpt K).mpr hK)) := by
  let K₂ := Projectivization.Subspace.map e.toLinearMap e.injective K
  have hK₂ : ε₂.DefinesQuotient K₂ := (definesQuotient_map_of_linearEquiv_iff e hpt K).mpr hK
  have hmap_le : K.submodule ≤ K₂.submodule.comap e.toLinearMap :=
    Submodule.map_le_iff_le_comap.mp (by rw [Projectivization.Subspace.submodule_map])
  let fQ : (W₁ ⧸ K.submodule) →ₛₗ[(RingEquiv.refl F).toRingHom] (W₂ ⧸ K₂.submodule) :=
    Submodule.mapQ K.submodule K₂.submodule e.toLinearMap hmap_le
  have hfinj : Function.Injective fQ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
    induction q using Submodule.Quotient.induction_on with | _ u =>
    rw [LinearMap.mem_ker] at hq
    change Submodule.mapQ K.submodule K₂.submodule e.toLinearMap hmap_le
      (Submodule.Quotient.mk u) = 0 at hq
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero,
      Projectivization.Subspace.submodule_map] at hq
    obtain ⟨v, hv, hvu⟩ := Submodule.mem_map.mp hq
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((e.injective hvu.symm) ▸ hv)
  let ϕQ := ProjSpaceHom.ofSemilinear (RingEquiv.refl F) fQ
  have hfker : ϕQ.ker = ⊥ := by
    rw [ProjSpaceHom.ker_ofSemilinear, LinearMap.ker_eq_bot.mpr hfinj,
      Submodule.projectivization.map_bot]
  refine ⟨{ __ := ϕQ, map_point := fun p ↦ ?_ }, hfker⟩
  have hp_out : ε₁.quotient K hK p ∉ ϕQ.ker := by
    rw [hfker, ← SetLike.mem_coe, Projectivization.Subspace.bot_coe]; exact Set.notMem_empty _
  refine ⟨hp_out, ?_⟩
  let q₁ := K.submodule.mkQ (ε₁ p).rep; have hq₁0 : q₁ ≠ 0 := hK.mkQ_rep_ne_zero p
  have hfQq₁ : fQ q₁ ≠ 0 := map_zero fQ ▸ hfinj.ne hq₁0
  have hx₁ : Projectivization.mk F q₁ hq₁0 ∉ ϕQ.ker := (ε₁.quotient_mk_rep K hK p) ▸ hp_out
  rw [show (⟨ε₁.quotient K hK p, hp_out⟩ : {x // x ∉ ϕQ.ker}) =
      ⟨Projectivization.mk F q₁ hq₁0, hx₁⟩ from Subtype.ext (ε₁.quotient_mk_rep K hK p),
    ProjSpaceHom.ofSemilinear_mk (RingEquiv.refl F) fQ hq₁0 hfQq₁ hx₁,
    ε₂.quotient_mk_rep K₂ hK₂ p]
  have hmk_pt : Projectivization.mk F (e.toLinearMap (ε₁ p).rep)
      (map_zero e.toLinearMap ▸ e.injective.ne (ε₁ p).rep_ne_zero) = ε₂ p :=
    (Projectivization.map_mk e.toLinearMap e.injective (ε₁ p).rep
      (ε₁ p).rep_ne_zero).symm.trans (by rw [(ε₁ p).mk_rep, hpt p])
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ (ε₂ p).rep_ne_zero).mp
    (hmk_pt.trans (ε₂ p).mk_rep.symm)
  refine (Projectivization.mk_eq_mk_iff' F _ _ hfQq₁ (hK₂.mkQ_rep_ne_zero p)).mpr ⟨c, ?_⟩
  change c • K₂.submodule.mkQ (ε₂ p).rep =
    Submodule.mapQ K.submodule K₂.submodule e.toLinearMap hmap_le (K.submodule.mkQ (ε₁ p).rep)
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
    ← Submodule.Quotient.mk_smul, hc]

private lemma quotient_iso_of_linearEquiv_comap {P : Type u} {Γ : PointLineGeometry P}
    {F : Type v} [Field F] {W₁ : Type w} [AddCommGroup W₁] [Module F W₁]
    {W₂ : Type w'} [AddCommGroup W₂] [Module F W₂] {ε₁ : ProjEmbedding Γ F W₁}
    {ε₂ : ProjEmbedding Γ F W₂} (e : W₁ ≃ₗ[F] W₂)
    (hpt : ∀ p : P, Projectivization.map e.toLinearMap e.injective (ε₁ p) = ε₂ p)
    {K : Projectivization.Subspace F W₂} (hK_ne : K ≠ ⊥) (hK : ε₂.DefinesQuotient K) :
    ∃ (K₀ : Projectivization.Subspace F W₁) (hK₀ : ε₁.DefinesQuotient K₀),
      K₀ ≠ ⊥ ∧ Projectivization.Subspace.map e.toLinearMap e.injective K₀ = K ∧
        EmbeddingIso (ε₁.quotient K₀ hK₀) (ε₂.quotient K hK) := by
  let K₀ : Projectivization.Subspace F W₁ := (K.submodule.comap e.toLinearMap).projectivization
  have hmap : Projectivization.Subspace.map e.toLinearMap e.injective K₀ = K :=
    (projectivization_map_comap e K.submodule).trans
      (Projectivization.Subspace.submodule.symm_apply_apply K)
  have hK₀ : ε₁.DefinesQuotient K₀ :=
    (definesQuotient_map_of_linearEquiv_iff e hpt K₀).mp (hmap.symm ▸ hK)
  have hK₀_ne : K₀ ≠ ⊥ := fun hbot ↦ hK_ne <| by
    rw [← hmap, hbot, Projectivization.Subspace.map_bot]
  exact ⟨K₀, hK₀, hK₀_ne, hmap, (embeddingIso_quotient_of_linearEquiv e hpt hK₀).trans
    (embeddingIso_quotient_of_eq ε₂ hmap _ hK)⟩

private lemma rank_smul_of_ne_zero {m n : ℕ} {F : Type*} [Field F] {c : F} (hc : c ≠ 0)
    (M : Matrix (Fin m) (Fin n) F) : (c • M).rank = M.rank := by
  have hrange : LinearMap.range (c • M).mulVecLin = LinearMap.range M.mulVecLin := by
    ext y; refine ⟨fun ⟨v, hv⟩ ↦ ⟨c • v, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨c⁻¹ • v, ?_⟩⟩
    · subst hv; change M.mulVec (c • v) = (c • M).mulVec v
      rw [Matrix.mulVec_smul, Matrix.smul_mulVec]
    · subst hv; change (c • M).mulVec (c⁻¹ • v) = M.mulVec v
      rw [Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ hc, one_smul]
  change Module.finrank F _ = Module.finrank F _; rw [hrange]

private lemma rank_eq_card_of_isUnit_det {n : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (hdet : IsUnit M.det) : M.rank = n + 1 := by
  have htop : LinearMap.range M.mulVecLin = ⊤ := eq_top_iff.mpr fun v _ ↦ ⟨M⁻¹.mulVec v, by
    change M.mulVec (M⁻¹.mulVec v) = v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]⟩
  change Module.finrank F (LinearMap.range M.mulVecLin) = n + 1
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private lemma rank_add_rankOne_le_two {n : ℕ} {F : Type*} [Field F]
    (x₁ α₁ x₂ α₂ : Fin (n + 1) → F) : (rankOneMatrix x₁ α₁ + rankOneMatrix x₂ α₂).rank ≤ 2 := by
  have hle : LinearMap.range (rankOneMatrix x₁ α₁ + rankOneMatrix x₂ α₂).mulVecLin ≤
      (F ∙ x₁) ⊔ (F ∙ x₂) := by
    rintro _ ⟨v, rfl⟩; change (rankOneMatrix x₁ α₁ + rankOneMatrix x₂ α₂).mulVec v ∈ _
    rw [Matrix.add_mulVec, rankOneMatrix_mulVec, rankOneMatrix_mulVec]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  have h1 : Module.finrank F (F ∙ x₁) ≤ 1 := (finrank_span_le_card ({x₁} : Set _)).trans (by simp)
  have h2 : Module.finrank F (F ∙ x₂) ≤ 1 := (finrank_span_le_card ({x₂} : Set _)).trans (by simp)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ x₁) (F ∙ x₂)
  have hfin := Submodule.finrank_mono hle
  change (rankOneMatrix x₁ α₁ + rankOneMatrix x₂ α₂).rank ≤ _ at hfin; omega

private lemma rank_ne_zero_of_ne_zero {n : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (hM : M ≠ 0) : M.rank ≠ 0 := fun hrk ↦ by
  have hbot : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hrk
  apply hM; ext i j
  have hcol : M.mulVec (Pi.single j 1) = 0 := by
    rw [← Submodule.mem_bot F, ← hbot]; exact ⟨Pi.single j 1, rfl⟩
  simpa [Matrix.mulVec_single_one] using congr_fun hcol i

private lemma span_singleton_projectivization_ne_bot {F : Type*} [Field F]
    {W : Type*} [AddCommGroup W] [Module F W] {v : W} (hv : v ≠ 0) :
    (F ∙ v).projectivization ≠ ⊥ := fun hbot ↦ hv <| by
  have hsub : (F ∙ v).projectivization.submodule = ⊥ := by
    simpa using congrArg Projectivization.Subspace.submodule hbot
  rwa [Projectivization.Subspace.submodule.apply_symm_apply,
    Submodule.span_singleton_eq_bot] at hsub

end InternalHelpers

/-! ### Lemma 6.1, its characteristic ≠ 2 converse, and characteristic 2 erratum -/

section Lemma61AndErratum

/-- **Lemma 6.1** (`\label{quot1}`, forward direction) for `unifiedEmbedding`: if every nonzero
matrix in `S ≤ unifiedSubmodule n F σ` has rank at least `3`, then `S.projectivization` defines a
quotient of `unifiedEmbedding n hn F σ`. -/
theorem definesQuotient_of_forall_three_le_rank {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    {σ : F ≃+* F} {S : Submodule F (unifiedSubmodule n F σ)}
    (hrank : ∀ M ∈ S, M ≠ 0 → 3 ≤ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F).rank) :
    (unifiedEmbedding n hn F σ).DefinesQuotient S.projectivization := by
  rw [(unifiedEmbedding n hn F σ).definesQuotient_iff_disjoint_submodule]; intro P Q
  rw [Projectivization.Subspace.submodule.apply_symm_apply, disjoint_iff, Submodule.eq_bot_iff]
  intro M ⟨hMS, hMPQ⟩; by_contra hM0
  rw [Projectivization.submodule_eq (unifiedEmbedding n hn F σ P),
    Projectivization.submodule_eq (unifiedEmbedding n hn F σ Q)] at hMPQ
  obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := Submodule.mem_sup.mp hMPQ
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
  obtain ⟨x₁, α₁, _, _, hX₁⟩ :=
    isPureMatrix_iff_rank_eq_one.mpr (rank_coe_rep_unifiedEmbedding hn σ P)
  obtain ⟨x₂, α₂, _, _, hX₂⟩ :=
    isPureMatrix_iff_rank_eq_one.mpr (rank_coe_rep_unifiedEmbedding hn σ Q)
  have hM_mat : (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) =
      rankOneMatrix (a • x₁) α₁ + rankOneMatrix (b • x₂) α₂ := by
    simpa [hX₁, hX₂, rankOneMatrix_smul_left] using (congrArg Subtype.val hsum).symm
  have hle2 : (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F).rank ≤ 2 :=
    hM_mat ▸ rank_add_rankOne_le_two (a • x₁) α₁ (b • x₂) α₂
  have hge3 := hrank M hMS hM0; omega

/-- **Lemma 6.1** (`\label{quot1}`, forward direction) for `naturalEmbedding`. -/
theorem definesQuotient_natural_of_forall_three_le_rank {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] {S : Submodule F (tracelessSubmodule n F)}
    (hrank : ∀ M ∈ S, M ≠ 0 → 3 ≤ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F).rank) :
    (naturalEmbedding n hn F).DefinesQuotient S.projectivization := by
  let e := LinearEquiv.ofEq (unifiedSubmodule n F (RingEquiv.refl F))
    (tracelessSubmodule n F) (unifiedSubmodule_refl n F)
  have hK₀ : (unifiedEmbedding n hn F (RingEquiv.refl F)).DefinesQuotient
      (S.comap e.toLinearMap).projectivization :=
    definesQuotient_of_forall_three_le_rank hn fun M hM hM0 ↦
      hrank (e M) hM (fun h ↦ hM0 (e.injective (h.trans (map_zero e).symm)))
  rw [← projectivization_map_comap e S]
  exact (definesQuotient_map_of_linearEquiv_iff e (map_unified_refl_eq_natural hn F) _).mpr hK₀

/-- **Lemma 6.1** (`\label{quot1}`, forward direction) for `twistedEmbedding`. -/
theorem definesQuotient_twisted_of_forall_three_le_rank {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] {σ : F ≃+* F} (hσ : σ ≠ RingEquiv.refl F)
    {S : Submodule F (Matrix (Fin (n + 1)) (Fin (n + 1)) F)}
    (hrank : ∀ M ∈ S, M ≠ 0 → 3 ≤ M.rank) :
    (twistedEmbedding n hn F σ hσ).DefinesQuotient S.projectivization := by
  let e := LinearEquiv.ofTop (unifiedSubmodule n F σ) (unifiedSubmodule_of_ne_refl n F hσ)
  have hK₀ : (unifiedEmbedding n hn F σ).DefinesQuotient
      (S.comap e.toLinearMap).projectivization :=
    definesQuotient_of_forall_three_le_rank hn fun M hM hM0 ↦
      hrank (e M) hM (fun h ↦ hM0 (e.injective (h.trans (map_zero e).symm)))
  rw [← projectivization_map_comap e S]
  exact (definesQuotient_map_of_linearEquiv_iff e
    (map_unified_ne_refl_eq_twisted hn F hσ) _).mpr hK₀

private lemma exists_rankOne_add_rankOne_traceless_of_rank_eq_two {n : ℕ} {F : Type*} [Field F]
    (htwo : (2 : F) ≠ 0) {M : Matrix (Fin (n + 1)) (Fin (n + 1)) F}
    (htr : M.trace = 0) (hrk : M.rank = 2) :
    ∃ (x₁ α₁ x₂ α₂ : Fin (n + 1) → F),
      x₁ ≠ 0 ∧ α₁ ≠ 0 ∧ α₁ ⬝ᵥ x₁ = 0 ∧ x₂ ≠ 0 ∧ α₂ ≠ 0 ∧ α₂ ⬝ᵥ x₂ = 0 ∧
      M = rankOneMatrix x₁ α₁ + rankOneMatrix x₂ α₂ := by
  let b := Module.finBasisOfFinrankEq F (LinearMap.range M.mulVecLin) hrk
  let v₁ : Fin (n + 1) → F := (b 0).1; let v₂ : Fin (n + 1) → F := (b 1).1
  let β₁ : Fin (n + 1) → F := fun j ↦ b.repr ⟨M.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ 0
  let β₂ : Fin (n + 1) → F := fun j ↦ b.repr ⟨M.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ 1
  have hM_eq : M = rankOneMatrix v₁ β₁ + rankOneMatrix v₂ β₂ := by
    ext i j
    have hcol := b.sum_repr ⟨M.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
    rw [Fin.sum_univ_two] at hcol
    have hij := congrArg (fun u : LinearMap.range M.mulVecLin ↦ (u : Fin (n + 1) → F) i) hcol
    change β₁ j * v₁ i + β₂ j * v₂ i = M.mulVec (Pi.single j 1) i at hij
    rw [Matrix.mulVec_single_one] at hij; simp only [Matrix.add_apply, rankOneMatrix_apply]
    rw [mul_comm (v₁ i), mul_comm (v₂ i)]; exact hij.symm
  have hdot_sum : β₁ ⬝ᵥ v₁ + β₂ ⬝ᵥ v₂ = 0 := by
    rw [← trace_rankOneMatrix v₁ β₁, ← trace_rankOneMatrix v₂ β₂, ← Matrix.trace_add,
      ← hM_eq, htr]
  have finish : ∀ u₁ γ₁ u₂ γ₂ : Fin (n + 1) → F, γ₁ ⬝ᵥ u₁ = 0 → γ₂ ⬝ᵥ u₂ = 0 →
      M = rankOneMatrix u₁ γ₁ + rankOneMatrix u₂ γ₂ →
      ∃ x₁ α₁ x₂ α₂ : Fin (n + 1) → F, x₁ ≠ 0 ∧ α₁ ≠ 0 ∧ α₁ ⬝ᵥ x₁ = 0 ∧
        x₂ ≠ 0 ∧ α₂ ≠ 0 ∧ α₂ ⬝ᵥ x₂ = 0 ∧ M = rankOneMatrix x₁ α₁ + rankOneMatrix x₂ α₂ :=
    fun u₁ γ₁ u₂ γ₂ h₁ h₂ heq ↦ by
    have hnz : ∀ u γ : Fin (n + 1) → F, M ≠ rankOneMatrix u γ := fun u γ hM ↦ by
      have : M.rank ≤ 1 :=
        hM ▸ (rankOneMatrix_eq_vecMulVec u γ).symm ▸ Matrix.rank_vecMulVec_le _ _
      omega
    have h1 : u₁ ≠ 0 ∧ γ₁ ≠ 0 := not_or.mp (rankOneMatrix_eq_zero_iff.not.mp fun h0 ↦
      hnz u₂ γ₂ (by rw [heq, h0, zero_add]))
    have h2 : u₂ ≠ 0 ∧ γ₂ ≠ 0 := not_or.mp (rankOneMatrix_eq_zero_iff.not.mp fun h0 ↦
      hnz u₁ γ₁ (by rw [heq, h0, add_zero]))
    exact ⟨u₁, γ₁, u₂, γ₂, h1.1, h1.2, h₁, h2.1, h2.2, h₂, heq⟩
  by_cases h12 : β₁ ⬝ᵥ v₂ ≠ 0
  · let t : F := -(β₁ ⬝ᵥ v₁) / (β₁ ⬝ᵥ v₂)
    have ht : t * (β₁ ⬝ᵥ v₂) = -(β₁ ⬝ᵥ v₁) := div_mul_cancel₀ _ h12
    refine finish (v₁ + t • v₂) β₁ v₂ (β₂ - t • β₁) ?_ ?_ (by rw [hM_eq]; ext i j; simp)
    · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, ht, add_neg_cancel]
    · rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, ht, sub_neg_eq_add, add_comm, hdot_sum]
  · rw [not_not] at h12; by_cases h21 : β₂ ⬝ᵥ v₁ ≠ 0
    · let t : F := -(β₂ ⬝ᵥ v₂) / (β₂ ⬝ᵥ v₁)
      have ht : t * (β₂ ⬝ᵥ v₁) = -(β₂ ⬝ᵥ v₂) := div_mul_cancel₀ _ h21
      refine finish v₁ (β₁ - t • β₂) (v₂ + t • v₁) β₂ ?_ ?_ (by rw [hM_eq]; ext i j; simp)
      · rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, ht, sub_neg_eq_add, hdot_sum]
      · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, ht, add_neg_cancel]
    · rw [not_not] at h21
      refine finish (v₁ + v₂) ((2 : F)⁻¹ • (β₁ + β₂)) (v₁ - v₂) ((2 : F)⁻¹ • (β₁ - β₂)) ?_ ?_ ?_
      · rw [smul_dotProduct, smul_eq_mul, add_dotProduct, dotProduct_add, dotProduct_add,
          h12, h21, add_zero, zero_add, hdot_sum, mul_zero]
      · rw [smul_dotProduct, smul_eq_mul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
          h12, h21, sub_zero, zero_sub, sub_neg_eq_add, hdot_sum, mul_zero]
      · rw [hM_eq]; ext i j; simp only [Matrix.add_apply, rankOneMatrix_apply, Pi.add_apply,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        calc v₁ i * β₁ j + v₂ i * β₂ j
            = ((2 : F)⁻¹ * 2) * (v₁ i * β₁ j + v₂ i * β₂ j) := by
              rw [inv_mul_cancel₀ htwo, one_mul]
          _ = (v₁ i + v₂ i) * ((2 : F)⁻¹ * (β₁ j + β₂ j)) +
              (v₁ i - v₂ i) * ((2 : F)⁻¹ * (β₁ j - β₂ j)) := by ring

/-- Sharp `(2 : F) ≠ 0` converse of **Lemma 6.1** for `naturalEmbedding`. -/
theorem forall_three_le_rank_of_definesQuotient_naturalEmbedding {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] (htwo : (2 : F) ≠ 0) {S : Submodule F (tracelessSubmodule n F)}
    (hS : (naturalEmbedding n hn F).DefinesQuotient S.projectivization) :
    ∀ M ∈ S, M ≠ 0 → 3 ≤ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F).rank := by
  intro M hMS hM0; by_contra! hlt
  have hArk0 : (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F).rank ≠ 0 :=
    rank_ne_zero_of_ne_zero (Subtype.coe_ne_coe.mpr hM0)
  have hAtr : (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F).trace = 0 :=
    (mem_tracelessSubmodule_iff).mp M.2
  rcases show (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F).rank = 1 ∨
      (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F).rank = 2 by omega with hrk1 | hrk2
  · obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F M hM0
    have hrk_rep : (((Projectivization.mk F M hM0).rep : tracelessSubmodule n F) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) F).rank = 1 := by
      rw [show (((Projectivization.mk F M hM0).rep : tracelessSubmodule n F) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) F) =
          (c : F) • (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) from congrArg Subtype.val hc.symm,
        rank_smul_of_ne_zero c.ne_zero, hrk1]
    obtain ⟨P, hP⟩ := (mem_range_naturalEmbedding_iff hn).mpr hrk_rep
    exact hS.notMem P (hP.symm ▸ (Submodule.mk_mem_projectivization_iff S hM0).mpr hMS)
  · obtain ⟨x₁, α₁, x₂, α₂, hx₁, hα₁, hinc₁, hx₂, hα₂, hinc₂, hAeq⟩ :=
      exists_rankOne_add_rankOne_traceless_of_rank_eq_two htwo hAtr hrk2
    let P := PointHyperplaneFlag.mkOfVec hx₁ hα₁ hinc₁
    let Q := PointHyperplaneFlag.mkOfVec hx₂ hα₂ hinc₂
    have hdisj := (naturalEmbedding n hn F).definesQuotient_iff_disjoint_submodule.mp hS P Q
    rw [Projectivization.Subspace.submodule.apply_symm_apply, disjoint_iff,
      Submodule.eq_bot_iff] at hdisj
    have hM_sup : M ∈ (naturalEmbedding n hn F P).submodule ⊔
        (naturalEmbedding n hn F Q).submodule := by
      rw [show M = ⟨rankOneMatrix x₁ α₁, rankOneMatrix_mem_tracelessSubmodule hinc₁⟩ +
          ⟨rankOneMatrix x₂ α₂, rankOneMatrix_mem_tracelessSubmodule hinc₂⟩ from Subtype.ext hAeq]
      refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
      all_goals rw [naturalEmbedding_mkOfVec, Projectivization.submodule_mk]
      all_goals exact Submodule.mem_span_singleton_self _
    exact hM0 (hdisj M ⟨hMS, hM_sup⟩)

/-- Complete characterization in **Lemma 6.1** for `naturalEmbedding` when
`(2 : F) ≠ 0`. -/
theorem definesQuotient_naturalEmbedding_iff {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    (htwo : (2 : F) ≠ 0) (S : Submodule F (tracelessSubmodule n F)) :
    (naturalEmbedding n hn F).DefinesQuotient S.projectivization ↔
      ∀ M ∈ S, M ≠ 0 → 3 ≤ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F).rank :=
  ⟨forall_three_le_rank_of_definesQuotient_naturalEmbedding hn htwo,
    definesQuotient_natural_of_forall_three_le_rank hn⟩

/-- Sharp `(2 : F) ≠ 0` converse of **Lemma 6.1** for
`unifiedEmbedding n hn F (RingEquiv.refl F)`. -/
theorem forall_three_le_rank_of_definesQuotient_unifiedEmbedding_refl {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] (htwo : (2 : F) ≠ 0)
    {S : Submodule F (unifiedSubmodule n F (RingEquiv.refl F))}
    (hS : (unifiedEmbedding n hn F (RingEquiv.refl F)).DefinesQuotient S.projectivization) :
    ∀ M ∈ S, M ≠ 0 → 3 ≤ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F).rank := by
  let e := LinearEquiv.ofEq (unifiedSubmodule n F (RingEquiv.refl F))
    (tracelessSubmodule n F) (unifiedSubmodule_refl n F)
  have hS' :
      (naturalEmbedding n hn F).DefinesQuotient (S.map e.toLinearMap).projectivization := by
    rw [← projectivization_map e S]
    exact (definesQuotient_map_of_linearEquiv_iff e (map_unified_refl_eq_natural hn F) _).mpr hS
  intro M hMS hM0
  exact forall_three_le_rank_of_definesQuotient_naturalEmbedding hn htwo hS' (e M)
    (Submodule.mem_map_of_mem hMS) (fun h ↦ hM0 (e.injective (h.trans (map_zero e).symm)))

/-- Complete characterization in **Lemma 6.1** for
`unifiedEmbedding n hn F (RingEquiv.refl F)` when `(2 : F) ≠ 0`. -/
theorem definesQuotient_unifiedEmbedding_refl_iff {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    (htwo : (2 : F) ≠ 0) (S : Submodule F (unifiedSubmodule n F (RingEquiv.refl F))) :
    (unifiedEmbedding n hn F (RingEquiv.refl F)).DefinesQuotient S.projectivization ↔
      ∀ M ∈ S, M ≠ 0 → 3 ≤ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F).rank :=
  ⟨forall_three_le_rank_of_definesQuotient_unifiedEmbedding_refl hn htwo,
    definesQuotient_of_forall_three_le_rank hn⟩

/-- The matrix $E_{0,0} + E_{1,1} \in M_{n+1}(\mathbb{F})$ ($n \ge 2$), which is traceless of
rank `2` in characteristic `2` and spans a quotient kernel of `naturalEmbedding` despite having
rank `< 3`. -/
def rankTwoTracelessCounterexample (n : ℕ) (hn : 2 ≤ n) (F : Type u) [Field F] :
    Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.single 0 0 1 + Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1

theorem rankTwoTracelessCounterexample_def (n : ℕ) (hn : 2 ≤ n) (F : Type u) [Field F] :
    rankTwoTracelessCounterexample n hn F =
      Matrix.single 0 0 1 + Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1 := by
  unfold rankTwoTracelessCounterexample; rfl

theorem rankTwoTracelessCounterexample_apply (n : ℕ) (hn : 2 ≤ n) (F : Type u) [Field F]
    (i j : Fin (n + 1)) :
    rankTwoTracelessCounterexample n hn F i j =
      (if (0 : Fin (n + 1)) = i ∧ (0 : Fin (n + 1)) = j then (1 : F) else 0) +
        (if (⟨1, by omega⟩ : Fin (n + 1)) = i ∧ (⟨1, by omega⟩ : Fin (n + 1)) = j then
          1 else 0) := by
  rw [rankTwoTracelessCounterexample_def, Matrix.add_apply,
    Matrix.single_apply, Matrix.single_apply]

/-- When `(2 : F) = 0`, `rankTwoTracelessCounterexample n hn F` lies in
`tracelessSubmodule n F`. -/
theorem rankTwoTracelessCounterexample_mem_traceless {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    (htwo : (2 : F) = 0) :
    rankTwoTracelessCounterexample n hn F ∈ tracelessSubmodule n F := by
  rw [mem_tracelessSubmodule_iff, rankTwoTracelessCounterexample_def, Matrix.trace_add,
    Matrix.trace_single_eq_same, Matrix.trace_single_eq_same, one_add_one_eq_two, htwo]

/-- For every `n ≥ 2` and `F`, `rankTwoTracelessCounterexample n hn F` has rank `2`. -/
theorem rankTwoTracelessCounterexample_rank {n : ℕ} (hn : 2 ≤ n) (F : Type u) [Field F] :
    (rankTwoTracelessCounterexample n hn F).rank = 2 := by
  let i₁ : Fin (n + 1) := ⟨1, by omega⟩
  have hle : (rankTwoTracelessCounterexample n hn F).rank ≤ 2 := by
    rw [rankTwoTracelessCounterexample_def, ← rankOneMatrix_single, ← rankOneMatrix_single]
    exact rank_add_rankOne_le_two _ _ _ _
  let v₀ := (rankTwoTracelessCounterexample n hn F).mulVec (Pi.single 0 1)
  let v₁ := (rankTwoTracelessCounterexample n hn F).mulVec (Pi.single i₁ 1)
  have hv₀0 : v₀ 0 = 1 := by simp [v₀, rankTwoTracelessCounterexample_apply, Fin.ext_iff]
  have hv₁0 : v₁ 0 = 0 := by simp [v₁, rankTwoTracelessCounterexample_apply, i₁, Fin.ext_iff]
  have hv₁1 : v₁ i₁ = 1 := by simp [v₁, rankTwoTracelessCounterexample_apply, i₁, Fin.ext_iff]
  let w : Fin 2 → LinearMap.range (rankTwoTracelessCounterexample n hn F).mulVecLin :=
    ![⟨v₀, ⟨Pi.single 0 1, rfl⟩⟩, ⟨v₁, ⟨Pi.single i₁ 1, rfl⟩⟩]
  have hli : LinearIndependent F w := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg' : g 0 • v₀ + g 1 • v₁ = 0 := by
      simpa [Fin.sum_univ_two, w] using congrArg Subtype.val hg
    have hg0 : g 0 = 0 := by simpa [hv₀0, hv₁0] using congr_fun hg' 0
    have hg1 : g 1 = 0 := by simpa [hg0, hv₁1] using congr_fun hg' i₁
    intro k; fin_cases k <;> assumption
  have hge := LinearIndependent.fintype_card_le_finrank hli
  rw [Fintype.card_fin] at hge; exact le_antisymm hle hge

private lemma linearIndependent_left_of_add_rankOne_rank_eq_two {n : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (hrk : M.rank = 2)
    {x₁ α₁ x₂ α₂ : Fin (n + 1) → F} (hM : M = rankOneMatrix x₁ α₁ + rankOneMatrix x₂ α₂) :
    LinearIndependent F ![x₁, x₂] := by
  have hscale : ∀ {u₁ u₂ β₁ β₂ : Fin (n + 1) → F} {a b : F}, a ≠ 0 → a • u₁ + b • u₂ = 0 →
      M = rankOneMatrix u₁ β₁ + rankOneMatrix u₂ β₂ → False := by
    intro u₁ u₂ β₁ β₂ a b ha0 hsum hM'
    have hu1 : u₁ = (-a⁻¹ * b) • u₂ := by
      rw [show (-a⁻¹ * b) • u₂ = a⁻¹ • (-(b • u₂)) by module, ← eq_neg_of_add_eq_zero_left hsum,
        smul_smul, inv_mul_cancel₀ ha0, one_smul]
    have hM1 : M = rankOneMatrix u₂ ((-a⁻¹ * b) • β₁ + β₂) := by
      rw [hM', hu1]; ext i j; simp [rankOneMatrix_apply]; ring
    have hle1 : M.rank ≤ 1 := by
      rw [hM1, rankOneMatrix_eq_vecMulVec]; exact Matrix.rank_vecMulVec_le _ _
    omega
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hsum : c 0 • x₁ + c 1 • x₂ = 0 := by simpa [Fin.sum_univ_two] using hc
  have hc0 : c 0 = 0 := by by_contra hc0; exact hscale hc0 hsum hM
  have hc1 : c 1 = 0 := by
    by_contra hc1
    exact hscale hc1 (by rw [add_comm (c 0 • x₁)] at hsum; exact hsum)
      (by rw [add_comm (rankOneMatrix x₁ α₁)] at hM; exact hM)
  intro i; fin_cases i <;> assumption

/-- Over any field `F` of characteristic `2`, the projective point spanned by
`rankTwoTracelessCounterexample n hn F` defines a quotient of `naturalEmbedding n hn F`,
demonstrating that the converse of Lemma 6.1 fails when `(2 : F) = 0`. -/
theorem definesQuotient_rankTwoTracelessCounterexample {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    (htwo : (2 : F) = 0) :
    (naturalEmbedding n hn F).DefinesQuotient
      (F ∙ (⟨rankTwoTracelessCounterexample n hn F,
        rankTwoTracelessCounterexample_mem_traceless hn htwo⟩ :
          tracelessSubmodule n F)).projectivization := by
  let M := rankTwoTracelessCounterexample n hn F; let i₁ : Fin (n + 1) := ⟨1, by omega⟩
  have h01 : (0 : Fin (n + 1)) ≠ i₁ := fun h ↦ by simpa [i₁] using congrArg Fin.val h
  rw [(naturalEmbedding n hn F).definesQuotient_iff_disjoint_submodule]; intro P Q
  rw [Projectivization.Subspace.submodule.apply_symm_apply, disjoint_iff, Submodule.eq_bot_iff]
  intro u ⟨huK, huPQ⟩; by_contra hu0
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp huK
  have hd0 : d ≠ 0 := fun h0 ↦ hu0 (by rw [← hd, h0, zero_smul])
  rw [Projectivization.submodule_eq (naturalEmbedding n hn F P),
    Projectivization.submodule_eq (naturalEmbedding n hn F Q)] at huPQ
  obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := Submodule.mem_sup.mp huPQ
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
  obtain ⟨y₁, α₁, _, _, hY₁⟩ :=
    isPureMatrix_iff_rank_eq_one.mpr (rank_coe_rep_naturalEmbedding hn P)
  obtain ⟨y₂, α₂, _, _, hY₂⟩ :=
    isPureMatrix_iff_rank_eq_one.mpr (rank_coe_rep_naturalEmbedding hn Q)
  let x₁ : Fin (n + 1) → F := a • y₁; let x₂ : Fin (n + 1) → F := b • y₂
  have hinc_of : ∀ (R : PointHyperplaneFlag n F) {y α : Fin (n + 1) → F},
      ((naturalEmbedding n hn F R).rep : Matrix (Fin (n + 1)) (Fin (n + 1)) F) =
        rankOneMatrix y α → ∀ s : F, α ⬝ᵥ (s • y) = 0 := by
    intro R y α hY s
    have h0 := ((naturalEmbedding n hn F R).rep : tracelessSubmodule n F).2
    rw [mem_tracelessSubmodule_iff, hY, trace_rankOneMatrix] at h0; simp [dotProduct_smul, h0]
  have hinc₁' : α₁ ⬝ᵥ x₁ = 0 := hinc_of P hY₁ a
  have hinc₂' : α₂ ⬝ᵥ x₂ = 0 := hinc_of Q hY₂ b
  have hdM : d • M = rankOneMatrix x₁ α₁ + rankOneMatrix x₂ α₂ := by
    simpa [M, x₁, x₂, hY₁, hY₂, rankOneMatrix_smul_left] using
      congrArg Subtype.val (hd.trans hsum.symm)
  have hdMrk : (d • M).rank = 2 :=
    (rank_smul_of_ne_zero hd0 M).trans (rankTwoTracelessCounterexample_rank hn F)
  have hli_x := linearIndependent_left_of_add_rankOne_rank_eq_two hdMrk hdM
  have hcol_zero : ∀ k : Fin (n + 1), k ≠ 0 → k ≠ i₁ → α₁ k = 0 ∧ α₂ k = 0 := fun k hk0 hk1 ↦ by
    have hcomb : α₁ k • x₁ + α₂ k • x₂ = 0 := by
      ext r; have h0 := congr_fun (congr_fun hdM r) k
      simp only [M, i₁, Matrix.smul_apply, smul_eq_mul, rankTwoTracelessCounterexample_apply,
        hk0.symm, hk1.symm, and_false, ↓reduceIte, add_zero, mul_zero,
        Matrix.add_apply, rankOneMatrix_apply] at h0
      simpa [mul_comm] using h0.symm
    have hlin := Fintype.linearIndependent_iff.mp hli_x ![α₁ k, α₂ k]
      (by simpa [Fin.sum_univ_two] using hcomb)
    exact ⟨hlin 0, hlin 1⟩
  have hdot_pair : ∀ v w : Fin (n + 1) → F,
      (∀ k : Fin (n + 1), k ≠ 0 → k ≠ i₁ → v k = 0) → v ⬝ᵥ w = v 0 * w 0 + v i₁ * w i₁ := by
    intro v w hv; change ∑ k : Fin (n + 1), v k * w k = v 0 * w 0 + v i₁ * w i₁
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1))),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩),
      ← add_assoc, Finset.sum_eq_zero fun k hk ↦ by
        rw [hv k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
          (Finset.ne_of_mem_erase hk), zero_mul], add_zero]
  have htr₁ : α₁ 0 * x₁ 0 + α₁ i₁ * x₁ i₁ = 0 :=
    (hdot_pair α₁ x₁ (fun k hk0 hk1 ↦ (hcol_zero k hk0 hk1).1)).symm.trans hinc₁'
  have htr₂ : α₂ 0 * x₂ 0 + α₂ i₁ * x₂ i₁ = 0 :=
    (hdot_pair α₂ x₂ (fun k hk0 hk1 ↦ (hcol_zero k hk0 hk1).2)).symm.trans hinc₂'
  have he00 : x₁ 0 * α₁ 0 + x₂ 0 * α₂ 0 = d := by
    simpa [M, rankTwoTracelessCounterexample_apply, Fin.ext_iff] using
      (congr_fun (congr_fun hdM 0) 0).symm
  have he01 : x₁ 0 * α₁ i₁ + x₂ 0 * α₂ i₁ = 0 := by
    simpa [M, i₁, rankTwoTracelessCounterexample_apply, Fin.ext_iff] using
      (congr_fun (congr_fun hdM 0) i₁).symm
  have he10 : x₁ i₁ * α₁ 0 + x₂ i₁ * α₂ 0 = 0 := by
    simpa [M, i₁, rankTwoTracelessCounterexample_apply, Fin.ext_iff] using
      (congr_fun (congr_fun hdM i₁) 0).symm
  have hsq : (x₁ 0 * α₁ 0 - x₂ 0 * α₂ 0) ^ 2 = 0 := by
    have hdiff : (x₁ 0 * α₁ 0 - x₂ 0 * α₂ 0) ^ 2 =
        -((x₁ 0 * α₁ 0) * (α₁ 0 * x₁ 0 + α₁ i₁ * x₁ i₁)) +
          ((x₂ 0 * α₂ 0) * (α₂ 0 * x₂ 0 + α₂ i₁ * x₂ i₁)) +
          ((x₁ 0 * α₁ i₁) * (x₁ i₁ * α₁ 0 + x₂ i₁ * α₂ 0)) -
          ((x₂ i₁ * α₂ 0) * (x₁ 0 * α₁ i₁ + x₂ 0 * α₂ i₁)) +
          2 * ((x₁ 0 * α₁ 0) ^ 2 - (x₁ 0 * α₁ 0) * (x₂ 0 * α₂ 0)) := by ring
    rw [htr₁, htr₂, he10, he01, htwo] at hdiff; simpa using hdiff
  exact hd0 (by rw [← he00, ← sub_eq_zero.mp (sq_eq_zero_iff.mp hsq), ← two_mul, htwo, zero_mul])

/-- Explicit witness over `(n, F) = (2, ZMod 2)` refuting the unrestricted converse of Lemma 6.1
on `naturalEmbedding`. -/
theorem exists_definesQuotient_rank_two_zmod2 :
    ∃ K : Projectivization.Subspace (ZMod 2) (tracelessSubmodule 2 (ZMod 2)),
      K ≠ ⊥ ∧ (naturalEmbedding 2 le_rfl (ZMod 2)).DefinesQuotient K ∧
        ∃ M : tracelessSubmodule 2 (ZMod 2),
          M ∈ K.submodule ∧ M ≠ 0 ∧ (M : Matrix (Fin 3) (Fin 3) (ZMod 2)).rank = 2 := by
  have htwo : (2 : ZMod 2) = 0 := by decide
  let M : tracelessSubmodule 2 (ZMod 2) :=
    ⟨rankTwoTracelessCounterexample 2 le_rfl (ZMod 2),
      rankTwoTracelessCounterexample_mem_traceless le_rfl htwo⟩
  let K := ((ZMod 2) ∙ M).projectivization
  have hM0 : M ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun (congrArg Subtype.val h0) 0) 0
    simp only [M, rankTwoTracelessCounterexample_apply, Fin.ext_iff] at h00; norm_num at h00
  refine ⟨K, span_singleton_projectivization_ne_bot hM0,
    definesQuotient_rankTwoTracelessCounterexample le_rfl htwo, M, ?_, hM0,
    rankTwoTracelessCounterexample_rank le_rfl (ZMod 2)⟩
  rw [Projectivization.Subspace.submodule.apply_symm_apply]
  exact Submodule.mem_span_singleton_self M

end Lemma61AndErratum

/-! ### Identity-matrix quotients (Section 6, line 639) -/

section IdentityQuotients

/-- Any matrix of rank `≥ 3` in `unifiedSubmodule n F σ` spans a quotient of
`unifiedEmbedding n hn F σ`. -/
theorem definesQuotient_singleton_of_rank_ge_three {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    {σ : F ≃+* F} (M : unifiedSubmodule n F σ)
    (hrk : 3 ≤ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F).rank) :
    (unifiedEmbedding n hn F σ).DefinesQuotient (F ∙ M).projectivization :=
  definesQuotient_of_forall_three_le_rank hn fun X hX hX0 ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hX
    change 3 ≤ (c • (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F)).rank
    rwa [rank_smul_of_ne_zero (fun h0 ↦ hX0 (by rw [h0, zero_smul]))]

/-- Any matrix of rank `≥ 3` in `tracelessSubmodule n F` spans a quotient of
`naturalEmbedding n hn F`. -/
theorem definesQuotient_singleton_natural_of_rank_ge_three {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] (M : tracelessSubmodule n F)
    (hrk : 3 ≤ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F).rank) :
    (naturalEmbedding n hn F).DefinesQuotient (F ∙ M).projectivization :=
  definesQuotient_natural_of_forall_three_le_rank hn fun X hX hX0 ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hX
    change 3 ≤ (c • (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F)).rank
    rwa [rank_smul_of_ne_zero (fun h0 ↦ hX0 (by rw [h0, zero_smul]))]

/-- Any matrix of rank `≥ 3` spans a quotient of `twistedEmbedding n hn F σ hσ`. -/
theorem definesQuotient_singleton_twisted_of_rank_ge_three {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] {σ : F ≃+* F} (hσ : σ ≠ RingEquiv.refl F)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hrk : 3 ≤ M.rank) :
    (twistedEmbedding n hn F σ hσ).DefinesQuotient (F ∙ M).projectivization :=
  definesQuotient_twisted_of_forall_three_le_rank hn hσ fun X hX hX0 ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hX
    rwa [rank_smul_of_ne_zero (fun h0 ↦ hX0 (by rw [h0, zero_smul]))]

/-- Any nonsingular matrix in `unifiedSubmodule n F σ` spans a quotient of
`unifiedEmbedding n hn F σ`. -/
theorem definesQuotient_singleton_of_isUnit_det {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    {σ : F ≃+* F} (M : unifiedSubmodule n F σ)
    (hdet : IsUnit (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F).det) :
    (unifiedEmbedding n hn F σ).DefinesQuotient (F ∙ M).projectivization :=
  definesQuotient_singleton_of_rank_ge_three hn M (by rw [rank_eq_card_of_isUnit_det hdet]; omega)

/-- Any nonsingular matrix in `tracelessSubmodule n F` spans a quotient of
`naturalEmbedding n hn F`. -/
theorem definesQuotient_singleton_natural_of_isUnit_det {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] (M : tracelessSubmodule n F)
    (hdet : IsUnit (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F).det) :
    (naturalEmbedding n hn F).DefinesQuotient (F ∙ M).projectivization :=
  definesQuotient_singleton_natural_of_rank_ge_three hn M
    (by rw [rank_eq_card_of_isUnit_det hdet]; omega)

/-- Any nonsingular matrix spans a quotient of `twistedEmbedding n hn F σ hσ`. -/
theorem definesQuotient_singleton_twisted_of_isUnit_det {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] {σ : F ≃+* F} (hσ : σ ≠ RingEquiv.refl F)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hdet : IsUnit M.det) :
    (twistedEmbedding n hn F σ hσ).DefinesQuotient (F ∙ M).projectivization :=
  definesQuotient_singleton_twisted_of_rank_ge_three hn hσ M
    (by rw [rank_eq_card_of_isUnit_det hdet]; omega)

/-- For every `σ ≠ RingEquiv.refl F`, `[I]` defines a quotient of `unifiedEmbedding n hn F σ`. -/
theorem definesQuotient_one_unified_of_ne_refl {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    {σ : F ≃+* F} (hσ : σ ≠ RingEquiv.refl F) :
    (unifiedEmbedding n hn F σ).DefinesQuotient
      (F ∙ (⟨1, (mem_unifiedSubmodule_iff).mpr fun h ↦ (hσ h).elim⟩ :
        unifiedSubmodule n F σ)).projectivization :=
  definesQuotient_singleton_of_isUnit_det hn _ (by simp)

/-- For every `σ ≠ RingEquiv.refl F`, `[I]` defines a quotient of
`twistedEmbedding n hn F σ hσ`. -/
theorem definesQuotient_one_twisted {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    {σ : F ≃+* F} (hσ : σ ≠ RingEquiv.refl F) :
    (twistedEmbedding n hn F σ hσ).DefinesQuotient
      (F ∙ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F)).projectivization :=
  definesQuotient_singleton_twisted_of_isUnit_det hn hσ 1 (by simp)

/-- The identity matrix `1` is traceless iff `ringChar F` is positive and divides `n + 1`. -/
theorem one_mem_tracelessSubmodule_iff {n : ℕ} {F : Type*} [Field F] :
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) ∈ tracelessSubmodule n F ↔
      0 < ringChar F ∧ ringChar F ∣ n + 1 := by
  rw [mem_tracelessSubmodule_iff, Matrix.trace_one, Fintype.card_fin,
    CharP.cast_eq_zero_iff F (ringChar F) (n + 1)]
  exact ⟨fun hdvd ↦ ⟨Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_dvd_iff] at hdvd; omega, hdvd⟩,
    fun h ↦ h.2⟩

/-- Whenever `1 ∈ tracelessSubmodule n F`, `[I]` defines a quotient of
`naturalEmbedding n hn F`. -/
theorem definesQuotient_one_natural {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    (hI : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) ∈ tracelessSubmodule n F) :
    (naturalEmbedding n hn F).DefinesQuotient
      (F ∙ (⟨1, hI⟩ : tracelessSubmodule n F)).projectivization :=
  definesQuotient_singleton_natural_of_isUnit_det hn ⟨1, hI⟩ (by simp)

/-- Whenever `0 < ringChar F ∧ ringChar F ∣ n + 1`, `[I]` defines a quotient of
`naturalEmbedding n hn F`. -/
theorem definesQuotient_one_natural_of_dvd {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    (hdiv : 0 < ringChar F ∧ ringChar F ∣ n + 1) :
    (naturalEmbedding n hn F).DefinesQuotient
      (F ∙ (⟨1, one_mem_tracelessSubmodule_iff.mpr hdiv⟩ :
        tracelessSubmodule n F)).projectivization :=
  definesQuotient_one_natural hn (one_mem_tracelessSubmodule_iff.mpr hdiv)

/-- Whenever `1 ∈ unifiedSubmodule n F (RingEquiv.refl F)`, `[I]` defines a quotient of
`unifiedEmbedding n hn F (RingEquiv.refl F)`. -/
theorem definesQuotient_one_unified_refl {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    (hI : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) ∈
      unifiedSubmodule n F (RingEquiv.refl F)) :
    (unifiedEmbedding n hn F (RingEquiv.refl F)).DefinesQuotient
      (F ∙ (⟨1, hI⟩ : unifiedSubmodule n F (RingEquiv.refl F))).projectivization :=
  definesQuotient_singleton_of_isUnit_det hn ⟨1, hI⟩ (by simp)

end IdentityQuotients

/-! ### Polarized embeddings and Theorem 6.2 -/

section PolarizedAndTheorem62

/-- A projective embedding `ε` of `lieFlagGeometry n hn F` is *polarized* if every singular
hyperplane of `lieFlagGeometry n hn F` arises from `ε`. -/
def ProjEmbedding.IsPolarized {n : ℕ} {hn : 2 ≤ n} {F : Type u} [Field F]
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    (ε : ProjEmbedding (lieFlagGeometry n hn F) D W) : Prop :=
  ∀ H : Set (PointHyperplaneFlag n F), IsSingularHyperplane n F H → ε.ArisesFrom H

theorem ProjEmbedding.isPolarized_def {n : ℕ} {hn : 2 ≤ n} {F : Type u} [Field F]
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    (ε : ProjEmbedding (lieFlagGeometry n hn F) D W) :
    ε.IsPolarized ↔
      ∀ H : Set (PointHyperplaneFlag n F), IsSingularHyperplane n F H → ε.ArisesFrom H :=
  Iff.rfl

theorem ProjEmbedding.isPolarized_iff {n : ℕ} {hn : 2 ≤ n} {F : Type u} [Field F]
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    (ε : ProjEmbedding (lieFlagGeometry n hn F) D W) :
    ε.IsPolarized ↔
      ∀ P₀ : PointHyperplaneFlag n F,
        ε.ArisesFrom (quasiSingularHyperplane P₀.point P₀.hyperplane) :=
  ⟨fun h P₀ ↦ h _ ⟨P₀, rfl⟩, fun h _ ⟨P₀, hEq⟩ ↦ hEq ▸ h P₀⟩

/-- `unifiedEmbedding n hn F σ` is polarized for all `n ≥ 2`, all `F`, and all `σ`. -/
theorem isPolarized_unifiedEmbedding {n : ℕ} (hn : 2 ≤ n) (F : Type u) [Field F] (σ : F ≃+* F) :
    (unifiedEmbedding n hn F σ).IsPolarized := fun _ hH ↦
  arisesFrom_unifiedEmbedding_of_isQuasiSingularHyperplane hn σ
    (isQuasiSingularHyperplane_of_isSingularHyperplane hH)

/-- `naturalEmbedding n hn F` is polarized for all `n ≥ 2` and all fields `F`. -/
theorem isPolarized_naturalEmbedding {n : ℕ} (hn : 2 ≤ n) (F : Type u) [Field F] :
    (naturalEmbedding n hn F).IsPolarized := fun _ hH ↦
  arisesFrom_naturalEmbedding_of_isQuasiSingularHyperplane hn
    (isQuasiSingularHyperplane_of_isSingularHyperplane hH)

/-- `twistedEmbedding n hn F σ hσ` is polarized for all `n ≥ 2`, all `F`, and all `σ ≠ id`. -/
theorem isPolarized_twistedEmbedding {n : ℕ} (hn : 2 ≤ n) (F : Type u) [Field F]
    (σ : F ≃+* F) (hσ : σ ≠ RingEquiv.refl F) :
    (twistedEmbedding n hn F σ hσ).IsPolarized := fun _ hH ↦
  arisesFrom_twistedEmbedding_of_isQuasiSingularHyperplane hn σ hσ
    (isQuasiSingularHyperplane_of_isSingularHyperplane hH)

/-- Polarity is preserved when taking covers: if `Covers ε₁ ε₂` and `ε₂.IsPolarized`, then
`ε₁.IsPolarized` (unconditionally for all `n ≥ 2` and all fields `F`). -/
theorem Covers.isPolarized {n : ℕ} {hn : 2 ≤ n} {F : Type u} [Field F]
    {D₁ : Type v} [DivisionRing D₁] {W₁ : Type w} [AddCommGroup W₁] [Module D₁ W₁]
    {D₂ : Type v'} [DivisionRing D₂] {W₂ : Type w'} [AddCommGroup W₂] [Module D₂ W₂]
    {ε₁ : ProjEmbedding (lieFlagGeometry n hn F) D₁ W₁}
    {ε₂ : ProjEmbedding (lieFlagGeometry n hn F) D₂ W₂}
    (hcov : Covers ε₁ ε₂) (hpol : ε₂.IsPolarized) : ε₁.IsPolarized := fun _ ⟨P₀, hEq⟩ ↦
  hEq ▸ hcov.arisesFrom_of_isMaximalSubspace
    (isMaximalSubspace_quasiSingularHyperplane hn P₀.point P₀.isHyperplane) (hpol _ ⟨P₀, rfl⟩)

/-- Polarity is invariant under `EmbeddingIso`. -/
theorem EmbeddingIso.isPolarized_iff {n : ℕ} {hn : 2 ≤ n} {F : Type u} [Field F]
    {D₁ : Type v} [DivisionRing D₁] {W₁ : Type w} [AddCommGroup W₁] [Module D₁ W₁]
    {D₂ : Type v'} [DivisionRing D₂] {W₂ : Type w'} [AddCommGroup W₂] [Module D₂ W₂]
    {ε₁ : ProjEmbedding (lieFlagGeometry n hn F) D₁ W₁}
    {ε₂ : ProjEmbedding (lieFlagGeometry n hn F) D₂ W₂} (hiso : EmbeddingIso ε₁ ε₂) :
    ε₁.IsPolarized ↔ ε₂.IsPolarized :=
  ⟨fun h ↦ hiso.symm.covers.isPolarized h, fun h ↦ hiso.covers.isPolarized h⟩

private lemma dual_eq_dotProduct_vec {n : ℕ} {F : Type*} [Field F]
    (φ : Module.Dual F (Fin (n + 1) → F)) :
    ∃ ξ : Fin (n + 1) → F, ∀ w : Fin (n + 1) → F, ξ ⬝ᵥ w = φ w := by
  refine ⟨fun i ↦ φ (Pi.single i 1), fun w ↦ ?_⟩
  have hw : w = ∑ i : Fin (n + 1), w i • Pi.single i (1 : F) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hw]
  simp [map_sum, map_smul, smul_eq_mul, dotProduct, mul_comm]

private lemma mem_span_singleton_of_forall_perp {n : ℕ} {F : Type*} [Field F]
    (x v : Fin (n + 1) → F)
    (hperp : ∀ α : Fin (n + 1) → F, α ≠ 0 → α ⬝ᵥ x = 0 → α ⬝ᵥ v = 0) : v ∈ F ∙ x := by
  by_contra hvx
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at hvx
  push Not at hvx; obtain ⟨φ, hφx, hφv⟩ := hvx
  obtain ⟨α, hα⟩ := dual_eq_dotProduct_vec φ
  have hα0 : α ≠ 0 := fun h0 ↦ hφv (by rw [← hα v, h0, zero_dotProduct])
  have hαx : α ⬝ᵥ x = 0 := by
    rw [hα]
    exact (Submodule.mem_dualAnnihilator φ).mp hφx x (Submodule.mem_span_singleton_self x)
  exact hφv ((hα v).symm.trans (hperp α hα0 hαx))

private lemma offdiag_eq_zero_of_forall_mulVec_mem_span {n : ℕ} {F : Type*} [Field F]
    (σ : F ≃+* F) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (hmem : ∀ x : Fin (n + 1) → F, M.mulVec x ∈ F ∙ vecMap σ.toRingHom x)
    {i j : Fin (n + 1)} (hij : i ≠ j) : M j i = 0 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hmem (Pi.single i 1))
  have h1 := congr_fun hc j; rw [Matrix.mulVec_single_one] at h1
  simpa [vecMap_single_one, Pi.single_eq_of_ne hij.symm] using h1.symm

private lemma eq_smul_one_of_forall_mulVec_mem_span {n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (hmem : ∀ x : Fin (n + 1) → F, M.mulVec x ∈ F ∙ x) : ∃ c : F, M = c • 1 := by
  have hoff : ∀ {i j : Fin (n + 1)}, i ≠ j → M j i = 0 := fun hij ↦
    offdiag_eq_zero_of_forall_mulVec_mem_span (RingEquiv.refl F) M
      (fun x ↦ by simpa [vecMap_id] using hmem x) hij
  have hdiag : ∀ i : Fin (n + 1), M i i = M 0 0 := fun i ↦ by
    by_cases hi0 : i = 0
    · subst hi0; rfl
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hmem (Pi.single 0 1 + Pi.single i 1))
      have h0 := congr_fun hc 0; have hi := congr_fun hc i
      simp only [Matrix.mulVec_add, Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne hi0,
        Pi.single_eq_of_ne (Ne.symm hi0), hoff hi0, hoff (Ne.symm hi0),
        add_zero, zero_add, mul_one] at h0 hi
      exact hi.symm.trans h0
  refine ⟨M 0 0, ?_⟩
  ext i j; by_cases hij : i = j <;> simp [hij, hdiag, hoff, Ne.symm]

private lemma eq_zero_of_forall_mulVec_mem_span_vecMap {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F]
    {σ : F ≃+* F} (hσ : σ ≠ RingEquiv.refl F) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F)
    (hmem : ∀ x : Fin (n + 1) → F, M.mulVec x ∈ F ∙ vecMap σ.toRingHom x) : M = 0 := by
  have hoff : ∀ {i j : Fin (n + 1)}, i ≠ j → M j i = 0 := fun hij ↦
    offdiag_eq_zero_of_forall_mulVec_mem_span σ M hmem hij
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : F, σ t₀ ≠ t₀ := by by_contra! hall; exact hσ (RingEquiv.ext hall)
  have hdiag : ∀ i : Fin (n + 1), M i i = 0 := fun i ↦ by
    let j : Fin (n + 1) := if i = 0 then ⟨1, Nat.succ_lt_succ hn⟩ else 0
    have hij : i ≠ j := by by_cases hi0 : i = 0 <;> simp [j, hi0, Fin.ext_iff]
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp (hmem (Pi.single i 1 + Pi.single j 1))
    have hMiMj : M i i = M j j := by
      have hi := congr_fun hc₁ i; have hj := congr_fun hc₁ j
      simp only [Matrix.mulVec_add, Matrix.mulVec_single_one, Matrix.col_apply, vecMap_add,
        vecMap_single_one, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm, hoff hij, hoff hij.symm,
        add_zero, zero_add, mul_one] at hi hj
      exact hi.symm.trans hj
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hmem (Pi.single i 1 + t₀ • Pi.single j 1))
    have hci : c = M i i := by
      simpa [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one, Matrix.col_apply,
        vecMap_add, vecMap_smul, vecMap_single_one, Pi.single_eq_of_ne hij, hoff hij.symm] using
        congr_fun hc i
    have hcj : c * σ t₀ = M j j * t₀ := by
      simpa [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_single_one, Matrix.col_apply,
        vecMap_add, vecMap_smul, vecMap_single_one, Pi.single_eq_of_ne hij.symm, hoff hij,
        mul_comm t₀ (M j j)] using congr_fun hc j
    rw [hci, ← hMiMj] at hcj
    exact (mul_eq_zero.mp (by rw [mul_sub, hcj, sub_self])).resolve_right (sub_ne_zero.mpr ht₀)
  ext i j; by_cases hij : i = j <;> simp [hij, hdiag, hoff, Ne.symm]

private lemma mem_matrixPerp_rankOne_of_le_span {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    {σ : F ≃+* F} {K : Projectivization.Subspace F (unifiedSubmodule n F σ)}
    (hK : (unifiedEmbedding n hn F σ).DefinesQuotient K)
    (hpol : ((unifiedEmbedding n hn F σ).quotient K hK).IsPolarized)
    {M : unifiedSubmodule n F σ} (hMK : M ∈ K.submodule)
    {a α : StdVec n F} (ha : a ≠ 0) (hα : α ≠ 0) (hinc : α ⬝ᵥ a = 0) :
    dotProduct (vecMap σ.toRingHom α)
      ((M : Matrix (Fin (n + 1)) (Fin (n + 1)) F).mulVec a) = 0 := by
  let P₀ := PointHyperplaneFlag.mkOfVec ha hα hinc
  have hle :=
    ((unifiedEmbedding n hn F σ).arisesFrom_and_le_of_quotient_arisesFrom_of_isMaximalSubspace
      hK (isMaximalSubspace_quasiSingularHyperplane hn P₀.point P₀.isHyperplane)
      (hpol _ ⟨P₀, rfl⟩)).2
  have hM_span := Projectivization.Subspace.submodule.monotone hle hMK
  dsimp only [P₀] at hM_span
  rwa [PointHyperplaneFlag.mkOfVec_point, PointHyperplaneFlag.mkOfVec_hyperplane,
    (arisesFrom_unifiedEmbedding_quasiSingularHyperplane hn ha hα σ).2,
    Submodule.mem_comap, Submodule.coe_subtype, mem_matrixPerp_iff, saturationForm_isSymm.eq,
    saturationForm_rankOneMatrix_left] at hM_span

/-- **Theorem 6.2** (`\label{quot2}`, first case): when `σ ≠ RingEquiv.refl F`, no proper
quotient of `unifiedEmbedding n hn F σ` is polarized. -/
theorem not_isPolarized_quotient_of_ne_refl {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    {σ : F ≃+* F} (hσ : σ ≠ RingEquiv.refl F)
    {K : Projectivization.Subspace F (unifiedSubmodule n F σ)} (hK_ne : K ≠ ⊥)
    (hK : (unifiedEmbedding n hn F σ).DefinesQuotient K) :
    ¬ ((unifiedEmbedding n hn F σ).quotient K hK).IsPolarized := by
  intro hpol
  have hsub_ne : K.submodule ≠ ⊥ := fun hbot ↦ hK_ne <|
    Projectivization.Subspace.submodule.injective (by simpa using hbot)
  obtain ⟨M, hMK, hM0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsub_ne
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) F := M
  have hmem : ∀ x : Fin (n + 1) → F, A.mulVec x ∈ F ∙ vecMap σ.toRingHom x := fun x ↦ by
    by_cases hx0 : x = 0
    · subst hx0; simp [Matrix.mulVec_zero]
    · have hperp : ∀ α : Fin (n + 1) → F, α ≠ 0 → α ⬝ᵥ x = 0 →
          α ⬝ᵥ vecMap σ.symm.toRingHom (A.mulVec x) = 0 := fun α hα hinc ↦ by
        have hdot0 := mem_matrixPerp_rankOne_of_le_span hn hK hpol hMK hx0 hα hinc
        rwa [show dotProduct (vecMap σ.toRingHom α) (A.mulVec x) =
            σ (α ⬝ᵥ vecMap σ.symm.toRingHom (A.mulVec x)) by simp [dotProduct, map_sum],
          map_eq_zero_iff σ σ.injective] at hdot0
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (mem_span_singleton_of_forall_perp x (vecMap σ.symm.toRingHom (A.mulVec x)) hperp)
      refine Submodule.mem_span_singleton.mpr ⟨σ c, ?_⟩
      ext i; simpa [vecMap_apply, map_mul] using congrArg σ (congr_fun hc i)
  exact Subtype.coe_ne_coe.mpr hM0 (eq_zero_of_forall_mulVec_mem_span_vecMap (by omega) hσ A hmem)

/-- **Theorem 6.2** (`\label{quot2}`, first case) for `twistedEmbedding`. -/
theorem not_isPolarized_quotient_twisted {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    {σ : F ≃+* F} (hσ : σ ≠ RingEquiv.refl F)
    {K : Projectivization.Subspace F (Matrix (Fin (n + 1)) (Fin (n + 1)) F)} (hK_ne : K ≠ ⊥)
    (hK : (twistedEmbedding n hn F σ hσ).DefinesQuotient K) :
    ¬ ((twistedEmbedding n hn F σ hσ).quotient K hK).IsPolarized := by
  let e := LinearEquiv.ofTop (unifiedSubmodule n F σ) (unifiedSubmodule_of_ne_refl n F hσ)
  obtain ⟨K₀, hK₀, hK₀_ne, _, hiso⟩ := quotient_iso_of_linearEquiv_comap e
    (map_unified_ne_refl_eq_twisted hn F hσ) hK_ne hK
  rw [← hiso.isPolarized_iff]; exact not_isPolarized_quotient_of_ne_refl hn hσ hK₀_ne hK₀

private lemma eq_smul_one_of_isPolarized_quotient_unified_refl {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F]
    {K : Projectivization.Subspace F (unifiedSubmodule n F (RingEquiv.refl F))}
    (hK : (unifiedEmbedding n hn F (RingEquiv.refl F)).DefinesQuotient K)
    (hpol : ((unifiedEmbedding n hn F (RingEquiv.refl F)).quotient K hK).IsPolarized)
    {M : unifiedSubmodule n F (RingEquiv.refl F)} (hMK : M ∈ K.submodule) :
    ∃ c : F, (M : Matrix (Fin (n + 1)) (Fin (n + 1)) F) = c • 1 := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) F := M
  apply eq_smul_one_of_forall_mulVec_mem_span A; intro x
  by_cases hx0 : x = 0
  · subst hx0; simp [Matrix.mulVec_zero]
  · refine mem_span_singleton_of_forall_perp x (A.mulVec x) fun α hα hinc ↦ ?_
    simpa [vecMap_id] using mem_matrixPerp_rankOne_of_le_span hn hK hpol hMK hx0 hα hinc

private lemma eq_projectivization_span_one_of_isPolarized_quotient_unified_refl {n : ℕ}
    (hn : 2 ≤ n) {F : Type u} [Field F]
    {K : Projectivization.Subspace F (unifiedSubmodule n F (RingEquiv.refl F))}
    (hK_ne : K ≠ ⊥) (hK : (unifiedEmbedding n hn F (RingEquiv.refl F)).DefinesQuotient K)
    (hpol : ((unifiedEmbedding n hn F (RingEquiv.refl F)).quotient K hK).IsPolarized) :
    ∃ hI : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) ∈
        unifiedSubmodule n F (RingEquiv.refl F),
      K = (F ∙ (⟨1, hI⟩ : unifiedSubmodule n F (RingEquiv.refl F))).projectivization := by
  have hsub_ne : K.submodule ≠ ⊥ := fun hbot ↦ hK_ne <|
    Projectivization.Subspace.submodule.injective (by simpa using hbot)
  obtain ⟨M₀, hM₀K, hM₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsub_ne
  obtain ⟨c, hc⟩ := eq_smul_one_of_isPolarized_quotient_unified_refl hn hK hpol hM₀K
  have hc0 : c ≠ 0 := fun h0 ↦ hM₀0 (Subtype.ext (by rw [hc, h0, zero_smul]; rfl))
  have hI : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) ∈
      unifiedSubmodule n F (RingEquiv.refl F) := by
    simpa [hc, smul_smul, hc0] using
      (unifiedSubmodule n F (RingEquiv.refl F)).smul_mem c⁻¹ M₀.2
  refine ⟨hI, Projectivization.Subspace.submodule.injective ?_⟩
  rw [Projectivization.Subspace.submodule.apply_symm_apply]
  have hle : K.submodule ≤ F ∙ (⟨1, hI⟩ : unifiedSubmodule n F (RingEquiv.refl F)) := fun X hXK ↦
    let ⟨d, hd⟩ := eq_smul_one_of_isPolarized_quotient_unified_refl hn hK hpol hXK
    Submodule.mem_span_singleton.mpr ⟨d, Subtype.ext hd.symm⟩
  have hfin_le := Submodule.finrank_mono hle
  have hfin_span :
      Module.finrank F (F ∙ (⟨1, hI⟩ : unifiedSubmodule n F (RingEquiv.refl F))) = 1 :=
    finrank_span_singleton fun h0 ↦ by
      simpa using congr_fun (congr_fun (congrArg Subtype.val h0) 0) 0
  have hfin_pos : 0 < Module.finrank F K.submodule :=
    Nat.pos_of_ne_zero fun h0 ↦ hsub_ne (Submodule.finrank_eq_zero.mp h0)
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

/-- **Theorem 6.2** (`\label{quot2}`, classification of polarized proper quotients of
`naturalEmbedding`): if a nontrivial subspace `K` defines a polarized quotient of
`naturalEmbedding n hn F`, then `1 ∈ tracelessSubmodule n F` and
`K = (F ∙ ⟨1, hI⟩).projectivization`. -/
theorem eq_projectivization_span_one_of_isPolarized_quotient_natural {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] {K : Projectivization.Subspace F (tracelessSubmodule n F)}
    (hK_ne : K ≠ ⊥) (hK : (naturalEmbedding n hn F).DefinesQuotient K)
    (hpol : ((naturalEmbedding n hn F).quotient K hK).IsPolarized) :
    ∃ hI : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) ∈ tracelessSubmodule n F,
      K = (F ∙ (⟨1, hI⟩ : tracelessSubmodule n F)).projectivization := by
  let e := LinearEquiv.ofEq (unifiedSubmodule n F (RingEquiv.refl F))
    (tracelessSubmodule n F) (unifiedSubmodule_refl n F)
  obtain ⟨K₀, hK₀, hK₀_ne, hmap, hiso⟩ := quotient_iso_of_linearEquiv_comap e
    (map_unified_refl_eq_natural hn F) hK_ne hK
  obtain ⟨hI₀, hK₀_eq⟩ := eq_projectivization_span_one_of_isPolarized_quotient_unified_refl hn
    hK₀_ne hK₀ (hiso.isPolarized_iff.mpr hpol)
  refine ⟨unifiedSubmodule_refl n F ▸ hI₀, ?_⟩
  rw [← hmap, hK₀_eq, projectivization_map, Submodule.map_span, Set.image_singleton]; rfl

/-- **Theorem 6.2** (`\label{quot2}`, negative case for `naturalEmbedding`): when
`1 ∉ tracelessSubmodule n F`, no proper quotient of `naturalEmbedding` is polarized. -/
theorem not_isPolarized_quotient_natural_of_not_mem {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    (hI : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) ∉ tracelessSubmodule n F)
    {K : Projectivization.Subspace F (tracelessSubmodule n F)} (hK_ne : K ≠ ⊥)
    (hK : (naturalEmbedding n hn F).DefinesQuotient K) :
    ¬ ((naturalEmbedding n hn F).quotient K hK).IsPolarized := fun hpol ↦
  let ⟨hI', _⟩ := eq_projectivization_span_one_of_isPolarized_quotient_natural hn hK_ne hK hpol
  hI hI'

/-- Characteristic form of `not_isPolarized_quotient_natural_of_not_mem`. -/
theorem not_isPolarized_quotient_natural_of_not_dvd {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    (hndiv : ¬ (0 < ringChar F ∧ ringChar F ∣ n + 1))
    {K : Projectivization.Subspace F (tracelessSubmodule n F)} (hK_ne : K ≠ ⊥)
    (hK : (naturalEmbedding n hn F).DefinesQuotient K) :
    ¬ ((naturalEmbedding n hn F).quotient K hK).IsPolarized :=
  not_isPolarized_quotient_natural_of_not_mem hn
    (fun hI ↦ hndiv (one_mem_tracelessSubmodule_iff.mp hI)) hK_ne hK

private lemma one_mem_submodule_span_natural_quasiSingular_iff {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F]
    (hI : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) ∈ tracelessSubmodule n F)
    {a α : StdVec n F} (ha : a ≠ 0) (hα : α ≠ 0) :
    (⟨1, hI⟩ : tracelessSubmodule n F) ∈
        (Projectivization.Subspace.span ((naturalEmbedding n hn F) ''
          quasiSingularHyperplane (Projectivization.mk F a ha)
            (kerHyperplane α hα))).submodule ↔
      α ⬝ᵥ a = 0 := by
  let e := LinearEquiv.ofEq (unifiedSubmodule n F (RingEquiv.refl F))
    (tracelessSubmodule n F) (unifiedSubmodule_refl n F)
  have hspan_nat := submodule_span_image_of_linearEquiv e (map_unified_refl_eq_natural hn F)
    (quasiSingularHyperplane (Projectivization.mk F a ha) (kerHyperplane α hα))
  have hspan_uni :=
    (arisesFrom_unifiedEmbedding_quasiSingularHyperplane hn ha hα (RingEquiv.refl F)).2
  rw [hspan_nat, show (Projectivization.Subspace.span ((unifiedEmbedding n hn F
      (RingEquiv.refl F)) '' quasiSingularHyperplane (Projectivization.mk F a ha)
      (kerHyperplane α hα))).submodule = _ from hspan_uni, Submodule.mem_map]
  constructor
  · rintro ⟨w, h1_mem, h1_eq⟩
    have hval : ((e w : tracelessSubmodule n F) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) F) = 1 := congrArg Subtype.val h1_eq
    change (w : Matrix (Fin (n + 1)) (Fin (n + 1)) F) = 1 at hval
    simpa [Submodule.mem_comap, mem_matrixPerp_iff, saturationForm_isSymm.eq,
      saturationForm_rankOneMatrix_left, hval, vecMap_id] using h1_mem
  · intro hinc; refine ⟨⟨1, by rwa [unifiedSubmodule_refl]⟩, ?_, rfl⟩
    simpa [Submodule.mem_comap, mem_matrixPerp_iff, saturationForm_isSymm.eq,
      saturationForm_rankOneMatrix_left, vecMap_id] using hinc

/-- **Theorem 6.2** (`\label{quot2}`, positive case for `naturalEmbedding`): when
`1 ∈ tracelessSubmodule n F`, `ε_{nat}/[I]` is polarized (for all `n ≥ 2`, `F`). -/
theorem isPolarized_quotient_one_natural {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    (hI : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) ∈ tracelessSubmodule n F) :
    ((naturalEmbedding n hn F).quotient
      ((F ∙ (⟨1, hI⟩ : tracelessSubmodule n F)).projectivization)
      (definesQuotient_one_natural hn hI)).IsPolarized := by
  intro H ⟨P₀, hEq⟩; subst hEq
  obtain ⟨a, α, ha, hα, hinc, hP₀⟩ := P₀.exists_vec_rep
  rw [hP₀, PointHyperplaneFlag.mkOfVec_point, PointHyperplaneFlag.mkOfVec_hyperplane]
  refine (naturalEmbedding n hn F).arisesFrom_quotient_of_arisesFrom_of_le
    (definesQuotient_one_natural hn hI)
    (arisesFrom_naturalEmbedding_of_isQuasiSingularHyperplane hn
      ⟨_, _, isProjHyperplane_kerHyperplane α hα, rfl⟩) ?_
  rw [← Projectivization.Subspace.submodule.le_iff_le,
    Projectivization.Subspace.submodule.apply_symm_apply, Submodule.span_singleton_le_iff_mem]
  exact (one_mem_submodule_span_natural_quasiSingular_iff hn hI ha hα).mpr hinc

/-- Morphic-image uniqueness corollary of **Theorem 6.2** (`σ ≠ id`). -/
theorem embeddingIso_of_covers_of_isPolarized_of_ne_refl {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] {σ : F ≃+* F} (hσ : σ ≠ RingEquiv.refl F)
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    {ε : ProjEmbedding (lieFlagGeometry n hn F) D W}
    (hcov : Covers (unifiedEmbedding n hn F σ) ε) (hpol : ε.IsPolarized) :
    EmbeddingIso (unifiedEmbedding n hn F σ) ε := by
  obtain ⟨ϕ⟩ := hcov; refine ⟨ϕ, ?_⟩; by_contra hne
  exact not_isPolarized_quotient_of_ne_refl hn hσ hne
    ((unifiedEmbedding n hn F σ).definesQuotient_ker ϕ)
    (((unifiedEmbedding n hn F σ).embeddingIso_quotient_ker ϕ).isPolarized_iff.mpr hpol)

/-- Morphic-image uniqueness corollary of **Theorem 6.2** (`1 ∉ M^0`). -/
theorem embeddingIso_of_covers_natural_of_isPolarized_of_not_mem {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F]
    (hI : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) ∉ tracelessSubmodule n F)
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    {ε : ProjEmbedding (lieFlagGeometry n hn F) D W}
    (hcov : Covers (naturalEmbedding n hn F) ε) (hpol : ε.IsPolarized) :
    EmbeddingIso (naturalEmbedding n hn F) ε := by
  obtain ⟨ϕ⟩ := hcov; refine ⟨ϕ, ?_⟩; by_contra hne
  exact not_isPolarized_quotient_natural_of_not_mem hn hI hne
    ((naturalEmbedding n hn F).definesQuotient_ker ϕ)
    (((naturalEmbedding n hn F).embeddingIso_quotient_ker ϕ).isPolarized_iff.mpr hpol)

/-- Morphic-image uniqueness corollary of **Theorem 6.2** (`1 ∈ M^0`): any polarized proper
morphic image of `naturalEmbedding n hn F` is isomorphic to `ε_{nat}/[I]`. -/
theorem embeddingIso_quotient_one_of_covers_natural_of_isPolarized {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F]
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    {ε : ProjEmbedding (lieFlagGeometry n hn F) D W}
    (hcov : Covers (naturalEmbedding n hn F) ε)
    (hniso : ¬ EmbeddingIso (naturalEmbedding n hn F) ε) (hpol : ε.IsPolarized) :
    ∃ hI : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) ∈ tracelessSubmodule n F,
      EmbeddingIso ((naturalEmbedding n hn F).quotient
        ((F ∙ (⟨1, hI⟩ : tracelessSubmodule n F)).projectivization)
        (definesQuotient_one_natural hn hI)) ε := by
  obtain ⟨ϕ⟩ := hcov; have hne : ϕ.ker ≠ ⊥ := fun hbot ↦ hniso ⟨ϕ, hbot⟩
  have hiso := (naturalEmbedding n hn F).embeddingIso_quotient_ker ϕ
  obtain ⟨hI, hKeq⟩ := eq_projectivization_span_one_of_isPolarized_quotient_natural hn hne
    ((naturalEmbedding n hn F).definesQuotient_ker ϕ) (hiso.isPolarized_iff.mpr hpol)
  exact ⟨hI, (embeddingIso_quotient_of_eq (naturalEmbedding n hn F) hKeq.symm
    (definesQuotient_one_natural hn hI) ((naturalEmbedding n hn F).definesQuotient_ker ϕ)).trans
    hiso⟩

/-- On `(n, F) = (2, ZMod 3)`, the identity matrix lies in `tracelessSubmodule 2 (ZMod 3)`. -/
theorem one_mem_tracelessSubmodule_zmod3 :
    (1 : Matrix (Fin 3) (Fin 3) (ZMod 3)) ∈ tracelessSubmodule 2 (ZMod 3) := by
  rw [one_mem_tracelessSubmodule_iff, ZMod.ringChar_zmod_n]; decide

/-- Non-vacuity witness on `(n, F) = (2, ZMod 3)` showing that `ε_{nat}/[I]` exists as a proper
polarized quotient of `naturalEmbedding 2 le_rfl (ZMod 3)`. -/
theorem exists_polarized_proper_quotient_zmod3 :
    let ε₀ := naturalEmbedding 2 le_rfl (ZMod 3)
    let K : Projectivization.Subspace (ZMod 3) (tracelessSubmodule 2 (ZMod 3)) :=
      ((ZMod 3) ∙ (⟨1, one_mem_tracelessSubmodule_zmod3⟩ :
        tracelessSubmodule 2 (ZMod 3))).projectivization
    ∃ hK : ε₀.DefinesQuotient K,
      K ≠ ⊥ ∧ ¬ EmbeddingIso ε₀ (ε₀.quotient K hK) ∧ (ε₀.quotient K hK).IsPolarized := by
  intro ε₀ K
  have hK : ε₀.DefinesQuotient K :=
    definesQuotient_one_natural le_rfl one_mem_tracelessSubmodule_zmod3
  have hKne : K ≠ ⊥ := span_singleton_projectivization_ne_bot fun h0 ↦ by
    simpa using congr_fun (congr_fun (congrArg Subtype.val h0) 0) 0
  exact ⟨hK, hKne, (ε₀.embeddingIso_quotient_iff_eq_bot hK).not.mpr hKne,
    isPolarized_quotient_one_natural le_rfl one_mem_tracelessSubmodule_zmod3⟩

end PolarizedAndTheorem62

/-! ### Remark 4: Hyperplanes arising from quotients -/

section Remark4

/-- Unconditional uniqueness of `(a, A)` in `quasiSingularHyperplane a A` for all `2 ≤ n` and all
fields `F`. -/
theorem quasiSingularHyperplane_inj {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    {a b : ℙ F (StdVec n F)} {A B : Projectivization.Subspace F (StdVec n F)}
    (hA : IsProjHyperplane A) (hB : IsProjHyperplane B)
    (hEq : quasiSingularHyperplane a A = quasiSingularHyperplane b B) : a = b ∧ A = B := by
  obtain ⟨α, hα, rfl⟩ := exists_vec_kerHyperplane hA
  obtain ⟨β, hβ, rfl⟩ := exists_vec_kerHyperplane hB
  rw [← a.mk_rep, ← b.mk_rep] at hEq
  have hcomap_eq :=
    (arisesFrom_unifiedEmbedding_quasiSingularHyperplane hn a.rep_ne_zero hα
      (RingEquiv.refl F)).2.symm.trans
      (hEq ▸ (arisesFrom_unifiedEmbedding_quasiSingularHyperplane hn b.rep_ne_zero hβ
        (RingEquiv.refl F)).2)
  have hinf_eq : matrixPerp (rankOneMatrix a.rep α) ⊓ tracelessSubmodule n F =
      matrixPerp (rankOneMatrix b.rep β) ⊓ tracelessSubmodule n F := by
    ext Y; simp only [Submodule.mem_inf]
    by_cases hY : Y ∈ tracelessSubmodule n F
    · simpa [vecMap_id, hY] using
        Submodule.ext_iff.mp hcomap_eq ⟨Y, by rwa [unifiedSubmodule_refl]⟩
    · simp [hY]
  have hmem : rankOneMatrix b.rep β ∈ Submodule.span F {rankOneMatrix a.rep α, 1} :=
    ((matrixPerp_inf_tracelessSubmodule_eq_iff _ _).mp hinf_eq) ▸ Submodule.subset_span (by simp)
  have hrk : (rankOneMatrix b.rep β).rank = 1 :=
    isPureMatrix_iff_rank_eq_one.mp (rankOneMatrix_isPureMatrix b.rep_ne_zero hβ)
  obtain ⟨c, hc⟩ := exists_smul_rankOneMatrix_of_mem_span_one hn a.rep_ne_zero hα hmem hrk
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hα; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp a.rep_ne_zero
  have hentry : ∀ i j, b.rep i * β j = (c : F) * (a.rep i * α j) := fun i j ↦ by
    simpa [rankOneMatrix_apply, Units.smul_def] using congr_fun (congr_fun hc i) j
  have hnz : (c : F) * (a.rep i₀ * α j₀) ≠ 0 := mul_ne_zero c.ne_zero (mul_ne_zero hi₀ hj₀)
  have hβj₀ : β j₀ ≠ 0 := fun h0 ↦ hnz (by simpa [h0] using (hentry i₀ j₀).symm)
  have hbi₀ : b.rep i₀ ≠ 0 := fun h0 ↦ hnz (by simpa [h0] using (hentry i₀ j₀).symm)
  have ha_eq : ((c : F) * α j₀ * (β j₀)⁻¹) • a.rep = b.rep := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (c : F) * α j₀ * (β j₀)⁻¹ * a.rep i = (c : F) * (a.rep i * α j₀) * (β j₀)⁻¹ by ring,
      ← hentry i j₀, mul_assoc, mul_inv_cancel₀ hβj₀, mul_one]
  have hα_eq : ((c : F) * a.rep i₀ * (b.rep i₀)⁻¹) • α = β := by
    ext j; simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (c : F) * a.rep i₀ * (b.rep i₀)⁻¹ * α j = (b.rep i₀)⁻¹ *
      ((c : F) * (a.rep i₀ * α j)) by ring, ← hentry i₀ j, ← mul_assoc, inv_mul_cancel₀ hbi₀,
      one_mul]
  refine ⟨?_, (kerHyperplane_eq_iff hα hβ).mpr
    ⟨Units.mk0 _ (mul_ne_zero (mul_ne_zero c.ne_zero hi₀) (inv_ne_zero hbi₀)), hα_eq.symm⟩⟩
  rw [← a.mk_rep, ← b.mk_rep]
  exact ((Projectivization.mk_eq_mk_iff' F _ _ b.rep_ne_zero a.rep_ne_zero).mpr ⟨_, ha_eq⟩).symm

/-- Unconditional characterization of singular hyperplanes among quasi-singular hyperplanes for
all `2 ≤ n` and all fields `F`. -/
theorem isSingularHyperplane_quasiSingularHyperplane_iff {n : ℕ} (hn : 2 ≤ n)
    {F : Type u} [Field F] {a : ℙ F (StdVec n F)}
    {A : Projectivization.Subspace F (StdVec n F)} (hA : IsProjHyperplane A) :
    IsSingularHyperplane n F (quasiSingularHyperplane a A) ↔ a ∈ A :=
  ⟨fun ⟨P₀, hEq⟩ ↦ let ⟨ha_eq, hA_eq⟩ := quasiSingularHyperplane_inj hn hA P₀.isHyperplane hEq
    ha_eq ▸ hA_eq ▸ P₀.incident, fun haA ↦ ⟨⟨a, A, hA, haA⟩, rfl⟩⟩

/-- **Remark 4** (general matrix form, under `3 ≤ n ∨ ∃ c : F, c ≠ 0 ∧ c ≠ 1`):
`matrixHyperplane N σ` arises from `ε_σ/[M]` iff `saturationForm n F N M = 0`. For `(2, ZMod 2)`,
the unrestricted equivalence fails
(`exists_quotient_matrixHyperplane_saturationForm_zero_not_arisesFrom`). -/
theorem arisesFrom_quotient_matrixHyperplane_iff {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    (hndeg : 3 ≤ n ∨ ∃ c : F, c ≠ 0 ∧ c ≠ 1) {σ : F ≃+* F}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) F}
    (hM_mem : M ∈ unifiedSubmodule n F σ) (_hM0 : M ≠ 0)
    (hKM : (unifiedEmbedding n hn F σ).DefinesQuotient
      ((F ∙ (⟨M, hM_mem⟩ : unifiedSubmodule n F σ)).projectivization))
    {N : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (hN0 : N ≠ 0)
    (hN1 : σ = RingEquiv.refl F → N ∉ F ∙ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F)) :
    ((unifiedEmbedding n hn F σ).quotient
        ((F ∙ (⟨M, hM_mem⟩ : unifiedSubmodule n F σ)).projectivization) hKM).ArisesFrom
        (matrixHyperplane N σ) ↔ saturationForm n F N M = 0 := by
  have hmax := isMaximalSubspace_of_isGeometricHyperplane hn hndeg
    (isGeometricHyperplane_matrixHyperplane hn hN0 hN1)
  have har := arisesFrom_unifiedEmbedding_matrixHyperplane hn hndeg hN0 hN1
  rw [(unifiedEmbedding n hn F σ).arisesFrom_quotient_iff_of_isMaximalSubspace hKM hmax,
    ← Projectivization.Subspace.submodule.le_iff_le,
    Projectivization.Subspace.submodule.apply_symm_apply, har.2,
    Submodule.span_singleton_le_iff_mem, Submodule.mem_comap, Submodule.coe_subtype,
    mem_matrixPerp_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨har.1, h⟩⟩

/-- **Remark 4** (rank-one specialization for `ε_{nat}/[I]`, unconditional for all `n ≥ 2` and all
fields `F` with `1 ∈ tracelessSubmodule n F`). -/
theorem arisesFrom_quotient_one_natural_rankOne_iff {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    (hI : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) ∈ tracelessSubmodule n F)
    {a α : StdVec n F} (ha : a ≠ 0) (hα : α ≠ 0) :
    ((naturalEmbedding n hn F).quotient
        ((F ∙ (⟨1, hI⟩ : tracelessSubmodule n F)).projectivization)
        (definesQuotient_one_natural hn hI)).ArisesFrom
        (matrixHyperplane (rankOneMatrix a α) (RingEquiv.refl F)) ↔ α ⬝ᵥ a = 0 := by
  rw [matrixHyperplane_rankOneMatrix_refl ha hα,
    (naturalEmbedding n hn F).arisesFrom_quotient_iff_of_isMaximalSubspace
      (definesQuotient_one_natural hn hI)
      (isMaximalSubspace_quasiSingularHyperplane hn _ (isProjHyperplane_kerHyperplane α hα)),
    ← Projectivization.Subspace.submodule.le_iff_le,
    Projectivization.Subspace.submodule.apply_symm_apply, Submodule.span_singleton_le_iff_mem,
    one_mem_submodule_span_natural_quasiSingular_iff hn hI ha hα]
  exact ⟨fun ⟨_, hinc⟩ ↦ hinc, fun hinc ↦
    ⟨arisesFrom_naturalEmbedding_of_isQuasiSingularHyperplane
      hn ⟨_, _, isProjHyperplane_kerHyperplane α hα, rfl⟩, hinc⟩⟩

/-- **Remark 4** (quasi-singular specialization, unconditional for all `n ≥ 2` and all fields `F`
with `1 ∈ tracelessSubmodule n F`). -/
theorem arisesFrom_quotient_one_natural_iff_singular
    {n : ℕ} (hn : 2 ≤ n) {F : Type u} [Field F]
    (hI : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) ∈ tracelessSubmodule n F)
    {H : Set (PointHyperplaneFlag n F)} (hH : IsQuasiSingularHyperplane n F H) :
    ((naturalEmbedding n hn F).quotient
        ((F ∙ (⟨1, hI⟩ : tracelessSubmodule n F)).projectivization)
        (definesQuotient_one_natural hn hI)).ArisesFrom H ↔ IsSingularHyperplane n F H := by
  obtain ⟨a, A, hA, rfl⟩ := hH; obtain ⟨α, hα, rfl⟩ := exists_vec_kerHyperplane hA
  rw [← a.mk_rep, ← matrixHyperplane_rankOneMatrix_refl a.rep_ne_zero hα,
    arisesFrom_quotient_one_natural_rankOne_iff hn hI a.rep_ne_zero hα,
    matrixHyperplane_rankOneMatrix_refl a.rep_ne_zero hα,
    isSingularHyperplane_quasiSingularHyperplane_iff hn (isProjHyperplane_kerHyperplane α hα),
    mk_mem_kerHyperplane_iff hα a.rep_ne_zero]

end Remark4

/-! ### Open conjectures (Conjectures 1.1, 1.2, and 6.3) -/

section Conjectures

/-- **Conjecture 1.1** (`\label{Conj Main}`, lines 163–165): if `|Aut(F)| = 1`, then
`naturalEmbedding n hn F` is absolutely universal. -/
def NaturalEmbeddingAbsolutelyUniversalConjecture (n : ℕ) (hn : 2 ≤ n)
    (F : Type u) [Field F] : Prop :=
  Subsingleton (F ≃+* F) → (naturalEmbedding n hn F).IsAbsolutelyUniversal

theorem naturalEmbeddingAbsolutelyUniversalConjecture_def (n : ℕ) (hn : 2 ≤ n)
    (F : Type u) [Field F] :
    NaturalEmbeddingAbsolutelyUniversalConjecture n hn F ↔
      (Subsingleton (F ≃+* F) → (naturalEmbedding n hn F).IsAbsolutelyUniversal) := Iff.rfl

/-- **Conjecture 1.2** (`\label{Main Conj}`, lines 169–171): both `naturalEmbedding n hn F` and
every twisting `twistedEmbedding n hn F σ hσ` are relatively universal. -/
def UnifiedEmbeddingRelativelyUniversalConjecture (n : ℕ) (hn : 2 ≤ n)
    (F : Type u) [Field F] : Prop :=
  ∀ σ : F ≃+* F, (unifiedEmbedding n hn F σ).IsRelativelyUniversal

theorem unifiedEmbeddingRelativelyUniversalConjecture_def (n : ℕ) (hn : 2 ≤ n)
    (F : Type u) [Field F] :
    UnifiedEmbeddingRelativelyUniversalConjecture n hn F ↔
      ∀ σ : F ≃+* F, (unifiedEmbedding n hn F σ).IsRelativelyUniversal := Iff.rfl

/-- Splitting **Conjecture 1.2** explicitly into `naturalEmbedding` and `twistedEmbedding`. -/
theorem unifiedEmbeddingRelativelyUniversalConjecture_iff (n : ℕ) (hn : 2 ≤ n)
    (F : Type u) [Field F] :
    UnifiedEmbeddingRelativelyUniversalConjecture n hn F ↔
      (naturalEmbedding n hn F).IsRelativelyUniversal ∧
        ∀ (σ : F ≃+* F) (hσ : σ ≠ RingEquiv.refl F),
          (twistedEmbedding n hn F σ hσ).IsRelativelyUniversal := by
  rw [unifiedEmbeddingRelativelyUniversalConjecture_def]
  refine ⟨fun h ↦ ⟨(embeddingIso_unifiedEmbedding_refl n hn F).isRelativelyUniversal_iff.mp
      (h (RingEquiv.refl F)), fun σ hσ ↦
      (embeddingIso_unifiedEmbedding_of_ne_refl n hn F hσ).isRelativelyUniversal_iff.mp (h σ)⟩,
    fun ⟨hnat, htw⟩ σ ↦ ?_⟩
  by_cases hσ : σ = RingEquiv.refl F
  · subst hσ; exact (embeddingIso_unifiedEmbedding_refl n hn F).isRelativelyUniversal_iff.mpr hnat
  · exact (embeddingIso_unifiedEmbedding_of_ne_refl n hn F hσ).isRelativelyUniversal_iff.mpr
      (htw σ hσ)

/-- **Conjecture 6.3** (`\label{last conj}`, lines 660–662): up to isomorphisms,
`naturalEmbedding`, its twistings `twistedEmbedding`, and `ε_{nat}/[I]` are the unique polarized
embeddings of `A_{n,{1,n}}(F)`. -/
def PolarizedEmbeddingsClassificationConjecture (n : ℕ) (hn : 2 ≤ n)
    (F : Type u) [Field F] : Prop :=
  ∀ ⦃D : Type u⦄ [DivisionRing D] ⦃W : Type u⦄ [AddCommGroup W] [Module D W]
    (ε : ProjEmbedding (lieFlagGeometry n hn F) D W),
    ε.IsPolarized →
      (∃ σ : F ≃+* F, EmbeddingIso ε (unifiedEmbedding n hn F σ)) ∨
        ∃ hI : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) ∈ tracelessSubmodule n F,
          EmbeddingIso ε ((naturalEmbedding n hn F).quotient
            ((F ∙ (⟨1, hI⟩ : tracelessSubmodule n F)).projectivization)
            (definesQuotient_one_natural hn hI))

theorem polarizedEmbeddingsClassificationConjecture_def (n : ℕ) (hn : 2 ≤ n)
    (F : Type u) [Field F] :
    PolarizedEmbeddingsClassificationConjecture n hn F ↔
      ∀ ⦃D : Type u⦄ [DivisionRing D] ⦃W : Type u⦄ [AddCommGroup W] [Module D W]
        (ε : ProjEmbedding (lieFlagGeometry n hn F) D W),
        ε.IsPolarized →
          (∃ σ : F ≃+* F, EmbeddingIso ε (unifiedEmbedding n hn F σ)) ∨
            ∃ hI : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) ∈ tracelessSubmodule n F,
              EmbeddingIso ε ((naturalEmbedding n hn F).quotient
                ((F ∙ (⟨1, hI⟩ : tracelessSubmodule n F)).projectivization)
                (definesQuotient_one_natural hn hI)) := Iff.rfl

/-- Explicit classification equivalence for **Conjecture 6.3** listing `naturalEmbedding`,
`twistedEmbedding` (`σ ≠ id`), and `ε_{nat}/[I]` (`0 < ringChar F ∧ ringChar F ∣ n + 1`). -/
theorem polarizedEmbeddingsClassificationConjecture_iff (n : ℕ) (hn : 2 ≤ n)
    (F : Type u) [Field F] :
    PolarizedEmbeddingsClassificationConjecture n hn F ↔
      ∀ ⦃D : Type u⦄ [DivisionRing D] ⦃W : Type u⦄ [AddCommGroup W] [Module D W]
        (ε : ProjEmbedding (lieFlagGeometry n hn F) D W),
        ε.IsPolarized →
          EmbeddingIso ε (naturalEmbedding n hn F) ∨
            (∃ (σ : F ≃+* F) (hσ : σ ≠ RingEquiv.refl F),
              EmbeddingIso ε (twistedEmbedding n hn F σ hσ)) ∨
            (∃ hdiv : 0 < ringChar F ∧ ringChar F ∣ n + 1,
              EmbeddingIso ε ((naturalEmbedding n hn F).quotient
                ((F ∙ (⟨1, one_mem_tracelessSubmodule_iff.mpr hdiv⟩ :
                  tracelessSubmodule n F)).projectivization)
                (definesQuotient_one_natural_of_dvd hn hdiv))) := by
  rw [polarizedEmbeddingsClassificationConjecture_def]
  refine forall₅_congr fun _ _ _ _ _ ↦ forall_congr' fun ε ↦ imp_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro (⟨σ, hiso⟩ | ⟨hI, hiso⟩)
    · by_cases hσ : σ = RingEquiv.refl F
      · subst hσ; exact Or.inl (hiso.trans (embeddingIso_unifiedEmbedding_refl n hn F))
      · exact Or.inr (Or.inl ⟨σ, hσ,
          hiso.trans (embeddingIso_unifiedEmbedding_of_ne_refl n hn F hσ)⟩)
    · exact Or.inr (Or.inr ⟨one_mem_tracelessSubmodule_iff.mp hI, hiso⟩)
  · rintro (hiso | ⟨σ, hσ, hiso⟩ | ⟨hdiv, hiso⟩)
    · exact Or.inl ⟨RingEquiv.refl F, hiso.trans (embeddingIso_unifiedEmbedding_refl n hn F).symm⟩
    · exact Or.inl ⟨σ, hiso.trans (embeddingIso_unifiedEmbedding_of_ne_refl n hn F hσ).symm⟩
    · exact Or.inr ⟨one_mem_tracelessSubmodule_iff.mpr hdiv, hiso⟩

end Conjectures

end Papers.arxiv_2306_17079
