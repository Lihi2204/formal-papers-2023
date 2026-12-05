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

public import Papers.arxiv_2306_17079.PointLineGeometries

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Covering Preorder, Universality, Quotients, and Arising Hyperplanes of Embeddings

This file develops the covering preorder and isomorphism relation on projective embeddings over
arbitrary division rings, relative and absolute universality (including the generating-rank
criterion), quotient embeddings and their isomorphism with morphic images, subspaces and geometric
hyperplanes arising from embeddings, and restrictions of embeddings and morphisms to connected
subspaces under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_17079.Covers`, `Papers.arxiv_2306_17079.EmbeddingIso`,
  `Papers.arxiv_2306_17079.ProjEmbedding.IsRelativelyUniversal`,
  `Papers.arxiv_2306_17079.ProjEmbedding.IsAbsolutelyUniversal`: covering preorder, isomorphism,
  and relative/absolute universality of projective embeddings.
* `Papers.arxiv_2306_17079.ProjEmbedding.DefinesQuotient`,
  `Papers.arxiv_2306_17079.ProjEmbedding.quotient`,
  `Papers.arxiv_2306_17079.ProjEmbedding.quotientHom`,
  `Papers.arxiv_2306_17079.ProjEmbedding.embeddingIso_quotient_ker`: quotient embeddings and
  their universal isomorphism with morphic images.
* `Papers.arxiv_2306_17079.ProjEmbedding.SubspaceArisesFrom`,
  `Papers.arxiv_2306_17079.ProjEmbedding.ArisesFrom`: subspaces and geometric hyperplanes arising
  from projective embeddings, together with maximality and quotient criteria.
* `Papers.arxiv_2306_17079.ProjEmbedding.restrictSubspace`,
  `Papers.arxiv_2306_17079.EmbeddingHom.restrictSubspace`: induced embeddings and restricted
  morphisms on connected subspaces.

## Source correspondence

* Section 1.2: `Covers`, `EmbeddingIso`, `IsRelativelyUniversal`,
  `IsAbsolutelyUniversal`, `ArisesFrom`, `SubspaceArisesFrom`.
* Proposition 1.1:
  `ProjEmbedding.arisesFrom_or_span_eq_top_of_isMaximalSubspace`,
  `ProjEmbedding.span_inter_range_eq_of_isMaximalSubspace_preimage`,
  `ProjEmbedding.arisesFrom_preimage_of_isMaximalSubspace`.
* Proposition 1.2:
  `ProjEmbedding.isRelativelyUniversal_of_vectorRank_eq_generatingRank`.
* Section 2.3, equation (1):
  `ProjEmbedding.DefinesQuotient`, `ProjEmbedding.quotient`,
  `ProjEmbedding.embeddingIso_quotient_ker`.
* Proposition 2.2:
  `ProjEmbedding.arisesFrom_of_quotient_arisesFrom_of_isMaximalSubspace`,
  `Covers.arisesFrom_of_isMaximalSubspace`.
* Proposition 2.3:
  `ProjEmbedding.arisesFrom_quotient_of_arisesFrom_of_le`,
  `ProjEmbedding.arisesFrom_quotient_iff_of_isMaximalSubspace`,
  `ProjEmbedding.arisesFrom_quotient_iff`.
* Section 5 (`\label{Absolute}`, induced embedding `ε|_{H}`):
  `ProjEmbedding.restrictSubspace`, `EmbeddingHom.restrictSubspace`, `Covers.restrictSubspace`.

## Formalization Notes

* In Proposition 2.3 (`\label{quot0}`, Section 2.3.2), the `"if"` direction holds unconditionally
  (`ProjEmbedding.arisesFrom_quotient_of_arisesFrom_of_le`), whereas the `"only if"` direction uses
  the proof of Proposition 2.2 and requires `H` to be a maximal subspace of `Γ`
  (`ProjEmbedding.arisesFrom_quotient_iff_of_isMaximalSubspace`). Without maximality of `H`, the
  exact unconditional equivalence is `ProjEmbedding.arisesFrom_quotient_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2306_17079

open scoped LinearAlgebra.Projectivization

universe u v w v' w' v₃ w₃

/-! ### Covering preorder, isomorphism of embeddings, universality, and generating-rank bound -/

/-- `Covers ε₁ ε₂` (`ε₁ ≥ ε₂`) means there exists a morphism of embeddings `EmbeddingHom ε₁ ε₂`. -/
def Covers {P : Type u} {Γ : PointLineGeometry P}
    {D₁ : Type v} [DivisionRing D₁] {W₁ : Type w} [AddCommGroup W₁] [Module D₁ W₁]
    {D₂ : Type v'} [DivisionRing D₂] {W₂ : Type w'} [AddCommGroup W₂] [Module D₂ W₂]
    (ε₁ : ProjEmbedding Γ D₁ W₁) (ε₂ : ProjEmbedding Γ D₂ W₂) : Prop :=
  Nonempty (EmbeddingHom ε₁ ε₂)

/-- `EmbeddingIso ε₁ ε₂` (`ε₁ ≅ ε₂`) means there exists `ϕ : EmbeddingHom ε₁ ε₂` with
`ϕ.ker = ⊥`. -/
def EmbeddingIso {P : Type u} {Γ : PointLineGeometry P}
    {D₁ : Type v} [DivisionRing D₁] {W₁ : Type w} [AddCommGroup W₁] [Module D₁ W₁]
    {D₂ : Type v'} [DivisionRing D₂] {W₂ : Type w'} [AddCommGroup W₂] [Module D₂ W₂]
    (ε₁ : ProjEmbedding Γ D₁ W₁) (ε₂ : ProjEmbedding Γ D₂ W₂) : Prop :=
  ∃ ϕ : EmbeddingHom ε₁ ε₂, ϕ.ker = ⊥

section CoversAndIso

variable {P : Type u} {Γ : PointLineGeometry P}
variable {D₁ : Type v} [DivisionRing D₁] {W₁ : Type w} [AddCommGroup W₁] [Module D₁ W₁]
variable {D₂ : Type v'} [DivisionRing D₂] {W₂ : Type w'} [AddCommGroup W₂] [Module D₂ W₂]
variable {D₃ : Type v₃} [DivisionRing D₃] {W₃ : Type w₃} [AddCommGroup W₃] [Module D₃ W₃]

theorem Covers.refl (ε : ProjEmbedding Γ D₁ W₁) : Covers ε ε := ⟨EmbeddingHom.id ε⟩

theorem Covers.trans {ε₁ : ProjEmbedding Γ D₁ W₁} {ε₂ : ProjEmbedding Γ D₂ W₂}
    {ε₃ : ProjEmbedding Γ D₃ W₃} (h₁₂ : Covers ε₁ ε₂) (h₂₃ : Covers ε₂ ε₃) : Covers ε₁ ε₃ :=
  let ⟨ϕ⟩ := h₁₂; let ⟨ψ⟩ := h₂₃; ⟨ψ.comp ϕ⟩

theorem EmbeddingIso.refl (ε : ProjEmbedding Γ D₁ W₁) : EmbeddingIso ε ε :=
  ⟨EmbeddingHom.id ε, EmbeddingHom.ker_id ε⟩

theorem EmbeddingIso.covers {ε₁ : ProjEmbedding Γ D₁ W₁} {ε₂ : ProjEmbedding Γ D₂ W₂}
    (h : EmbeddingIso ε₁ ε₂) : Covers ε₁ ε₂ := let ⟨ϕ, _⟩ := h; ⟨ϕ⟩

private lemma ker_eq_bot_of_left_inv {ε₁ : ProjEmbedding Γ D₁ W₁} {ε₂ : ProjEmbedding Γ D₂ W₂}
    (ϕ : EmbeddingHom ε₁ ε₂) (ψ : EmbeddingHom ε₂ ε₁) : ϕ.ker = ⊥ := by
  have hcomp : ψ.comp ϕ = EmbeddingHom.id ε₁ := Subsingleton.elim _ _
  rw [← SetLike.coe_set_eq, Projectivization.Subspace.bot_coe, Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hx_comp : x ∈ (ψ.comp ϕ).ker :=
    (ProjSpaceHom.mem_comp_ker_iff ψ.toProjSpaceHom ϕ.toProjSpaceHom).mpr fun hx' ↦ (hx' hx).elim
  rw [hcomp, EmbeddingHom.ker_id] at hx_comp
  rwa [← SetLike.mem_coe, Projectivization.Subspace.bot_coe] at hx_comp

theorem EmbeddingIso.symm {ε₁ : ProjEmbedding Γ D₁ W₁} {ε₂ : ProjEmbedding Γ D₂ W₂}
    (h : EmbeddingIso ε₁ ε₂) : EmbeddingIso ε₂ ε₁ :=
  let ⟨ϕ, hbot⟩ := h
  ⟨ϕ.symmOfKerEqBot hbot, ker_eq_bot_of_left_inv (ϕ.symmOfKerEqBot hbot) ϕ⟩

/-- `ε₁ ≅ ε₂ ↔ ε₁ ≥ ε₂ ∧ ε₂ ≥ ε₁`. -/
theorem embeddingIso_iff_covers_and_covers
    {ε₁ : ProjEmbedding Γ D₁ W₁} {ε₂ : ProjEmbedding Γ D₂ W₂} :
    EmbeddingIso ε₁ ε₂ ↔ Covers ε₁ ε₂ ∧ Covers ε₂ ε₁ :=
  ⟨fun h ↦ ⟨h.covers, h.symm.covers⟩, fun ⟨⟨ϕ⟩, ⟨ψ⟩⟩ ↦ ⟨ϕ, ker_eq_bot_of_left_inv ϕ ψ⟩⟩

theorem EmbeddingIso.trans {ε₁ : ProjEmbedding Γ D₁ W₁} {ε₂ : ProjEmbedding Γ D₂ W₂}
    {ε₃ : ProjEmbedding Γ D₃ W₃} (h₁₂ : EmbeddingIso ε₁ ε₂) (h₂₃ : EmbeddingIso ε₂ ε₃) :
    EmbeddingIso ε₁ ε₃ :=
  embeddingIso_iff_covers_and_covers.mpr
    ⟨h₁₂.covers.trans h₂₃.covers, h₂₃.symm.covers.trans h₁₂.symm.covers⟩

theorem EmbeddingIso.vectorRank_eq {ε₁ : ProjEmbedding Γ D₁ W₁} {ε₂ : ProjEmbedding Γ D₂ W₂}
    (h : EmbeddingIso ε₁ ε₂) : ε₁.vectorRank = ε₂.vectorRank := by
  obtain ⟨ϕ, hbot⟩ := h
  obtain ⟨σ, f, hker, hf⟩ := ϕ.exists_semilinear
  have hfinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, ← hker, hbot, Projectivization.Subspace.submodule.map_bot]
  have hlift := lift_rank_eq_of_equiv_equiv σ
    (AddEquiv.ofBijective f.toAddMonoidHom ⟨hfinj, ϕ.surjective_semilinear_lift σ f hker hf⟩)
    σ.bijective (fun r m ↦ f.map_smulₛₗ r m)
  rw [ProjEmbedding.vectorRank_def, ProjEmbedding.vectorRank_def]
  have h1 : (Cardinal.lift.{w'} (Module.rank D₁ W₁)).toENat = (Module.rank D₁ W₁).toENat := by simp
  have h2 : (Cardinal.lift.{w} (Module.rank D₂ W₂)).toENat = (Module.rank D₂ W₂).toENat := by simp
  rw [← h1, ← h2, hlift]

end CoversAndIso

namespace ProjEmbedding

section Universality

variable {P : Type u} {Γ : PointLineGeometry P}
variable {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]

/-- A projective embedding `ε` of `Γ` is *relatively universal* if every morphism from another
projective embedding `ε'` of `Γ` (over any division ring and module in `Type u`) to `ε` is an
isomorphism (`ϕ.ker = ⊥`). -/
def IsRelativelyUniversal (ε : ProjEmbedding Γ D W) : Prop :=
  ∀ ⦃D' : Type u⦄ [DivisionRing D'] ⦃W' : Type u⦄ [AddCommGroup W'] [Module D' W']
    (ε' : ProjEmbedding Γ D' W') (ϕ : EmbeddingHom ε' ε), ϕ.ker = ⊥

/-- Universe-polymorphic form of relative universality over arbitrary universes `v', w'`. -/
def IsRelativelyUniversalUniv (ε : ProjEmbedding Γ D W) : Prop :=
  ∀ ⦃D' : Type v'⦄ [DivisionRing D'] ⦃W' : Type w'⦄ [AddCommGroup W'] [Module D' W']
    (ε' : ProjEmbedding Γ D' W') (ϕ : EmbeddingHom ε' ε), ϕ.ker = ⊥

/-- A projective embedding `ε` of `Γ` is *absolutely universal* if it covers every projective
embedding `ε'` of `Γ` (over any division ring and module in `Type u`). -/
def IsAbsolutelyUniversal (ε : ProjEmbedding Γ D W) : Prop :=
  ∀ ⦃D' : Type u⦄ [DivisionRing D'] ⦃W' : Type u⦄ [AddCommGroup W'] [Module D' W']
    (ε' : ProjEmbedding Γ D' W'), Covers ε ε'

theorem isRelativelyUniversal_iff_forall_covers_imp_iso (ε : ProjEmbedding Γ D W) :
    ε.IsRelativelyUniversal ↔
      ∀ ⦃D' : Type u⦄ [DivisionRing D'] ⦃W' : Type u⦄ [AddCommGroup W'] [Module D' W']
        (ε' : ProjEmbedding Γ D' W'), Covers ε' ε → EmbeddingIso ε' ε :=
  ⟨fun h _ _ _ _ _ ε' ⟨ϕ⟩ ↦ ⟨ϕ, h ε' ϕ⟩,
    fun h _ _ _ _ _ ε' ϕ ↦ let ⟨ψ, hbot⟩ := h ε' ⟨ϕ⟩; Subsingleton.elim ϕ ψ ▸ hbot⟩

theorem IsAbsolutelyUniversal.isRelativelyUniversal
    {D₁ : Type u} [DivisionRing D₁] {W₁ : Type u} [AddCommGroup W₁] [Module D₁ W₁]
    {ε : ProjEmbedding Γ D₁ W₁} (h : ε.IsAbsolutelyUniversal) :
    ε.IsRelativelyUniversal :=
  (isRelativelyUniversal_iff_forall_covers_imp_iso ε).mpr fun _ _ _ _ _ ε' hcov ↦
    embeddingIso_iff_covers_and_covers.mpr ⟨hcov, h ε'⟩

theorem IsAbsolutelyUniversal.embeddingIso
    {D₁ : Type u} [DivisionRing D₁] {W₁ : Type u} [AddCommGroup W₁] [Module D₁ W₁]
    {D₂ : Type u} [DivisionRing D₂] {W₂ : Type u} [AddCommGroup W₂] [Module D₂ W₂]
    {ε₁ : ProjEmbedding Γ D₁ W₁} {ε₂ : ProjEmbedding Γ D₂ W₂}
    (h₁ : ε₁.IsAbsolutelyUniversal) (h₂ : ε₂.IsAbsolutelyUniversal) :
    EmbeddingIso ε₁ ε₂ :=
  embeddingIso_iff_covers_and_covers.mpr ⟨h₁ ε₂, h₂ ε₁⟩

/-- Generating-rank criterion for relative universality: if `ε.vectorRank = Γ.generatingRank ≠ ⊤`,
every morphism `ϕ : EmbeddingHom ε' ε` has trivial kernel `ϕ.ker = ⊥`. -/
theorem ker_eq_bot_of_vectorRank_eq_generatingRank (ε : ProjEmbedding Γ D W)
    (hrk : ε.vectorRank = Γ.generatingRank) (hfin : Γ.generatingRank ≠ ⊤)
    {D' : Type v'} [DivisionRing D'] {W' : Type w'} [AddCommGroup W'] [Module D' W']
    (ε' : ProjEmbedding Γ D' W') (ϕ : EmbeddingHom ε' ε) :
    ϕ.ker = ⊥ := by
  have hW_lt : (Module.rank D W).toENat < ⊤ := by
    rw [← vectorRank_def, hrk]; exact lt_top_iff_ne_top.mpr hfin
  have hW'_le : ε'.vectorRank ≤ ε.vectorRank :=
    ε'.vectorRank_le_generatingRank.trans_eq hrk.symm
  have : Module.Finite D W := Module.rank_lt_aleph0_iff.mp (Cardinal.toENat_lt_top.mp hW_lt)
  have : Module.Finite D' W' :=
    Module.rank_lt_aleph0_iff.mp (Cardinal.toENat_lt_top.mp (lt_of_le_of_lt hW'_le hW_lt))
  have hfinle : Module.finrank D' W' ≤ Module.finrank D W := by
    rwa [ε'.vectorRank_eq_finrank, ε.vectorRank_eq_finrank, Nat.cast_le] at hW'_le
  obtain ⟨σ, f, hker, hf⟩ := ϕ.exists_semilinear
  have hfsurj : Function.Surjective f := ϕ.surjective_semilinear_lift σ f hker hf
  let qMap : W' ⧸ LinearMap.ker f →ₛₗ[σ.toRingHom] W := (LinearMap.ker f).liftQ f le_rfl
  have hqinj : Function.Injective qMap :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  have hqsurj : Function.Surjective qMap := fun w ↦
    let ⟨v, hv⟩ := hfsurj w; ⟨Submodule.Quotient.mk v, hv⟩
  have hqlift := lift_rank_eq_of_equiv_equiv σ
    (AddEquiv.ofBijective qMap.toAddMonoidHom ⟨hqinj, hqsurj⟩)
    σ.bijective (fun r m ↦ qMap.map_smulₛₗ r m)
  have hqfin : Module.finrank D' (W' ⧸ LinearMap.ker f) = Module.finrank D W := by
    rw [Module.finrank, Module.finrank, ← Cardinal.toNat_lift.{w}, hqlift, Cardinal.toNat_lift]
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
  have hker_bot : LinearMap.ker f = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  apply Projectivization.Subspace.submodule.injective
  rw [hker, hker_bot, Projectivization.Subspace.submodule.map_bot]

/-- If `dim(ε) + 1 = grk(Γ) < ∞`, then `ε` is relatively universal. -/
theorem isRelativelyUniversal_of_vectorRank_eq_generatingRank (ε : ProjEmbedding Γ D W)
    (hrk : ε.vectorRank = Γ.generatingRank) (hfin : Γ.generatingRank ≠ ⊤) :
    ε.IsRelativelyUniversal :=
  fun _ _ _ _ _ ε' ϕ ↦ ε.ker_eq_bot_of_vectorRank_eq_generatingRank hrk hfin ε' ϕ

theorem isRelativelyUniversalUniv_of_vectorRank_eq_generatingRank (ε : ProjEmbedding Γ D W)
    (hrk : ε.vectorRank = Γ.generatingRank) (hfin : Γ.generatingRank ≠ ⊤) :
    ε.IsRelativelyUniversalUniv.{u, v, w, v', w'} :=
  fun _ _ _ _ _ ε' ϕ ↦ ε.ker_eq_bot_of_vectorRank_eq_generatingRank hrk hfin ε' ϕ

end Universality

/-! ### Quotient embeddings -/

section Quotients

variable {P : Type u} {Γ : PointLineGeometry P}
variable {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]

/-- A projective subspace `K` of `ℙ D W` *defines a quotient* of `ε : ProjEmbedding Γ D W` if
`K` is disjoint from every projective join `Projectivization.joinLine (ε p) (ε q)`. -/
def DefinesQuotient (ε : ProjEmbedding Γ D W) (K : Projectivization.Subspace D W) : Prop :=
  ∀ p q : P, K ⊓ Projectivization.joinLine (ε p) (ε q) = ⊥

theorem definesQuotient_def (ε : ProjEmbedding Γ D W) (K : Projectivization.Subspace D W) :
    ε.DefinesQuotient K ↔ ∀ p q : P, K ⊓ Projectivization.joinLine (ε p) (ε q) = ⊥ := Iff.rfl

theorem definesQuotient_iff_inter_eq_empty (ε : ProjEmbedding Γ D W)
    {K : Projectivization.Subspace D W} :
    ε.DefinesQuotient K ↔
      ∀ p q : P, (K : Set (ℙ D W)) ∩ Projectivization.joinLine (ε p) (ε q) = ∅ := by
  simp only [definesQuotient_def, Projectivization.Subspace.coe_inter_eq_empty_iff]

theorem definesQuotient_iff_disjoint_submodule (ε : ProjEmbedding Γ D W)
    {K : Projectivization.Subspace D W} :
    ε.DefinesQuotient K ↔
      ∀ p q : P, Disjoint K.submodule ((ε p).submodule ⊔ (ε q).submodule) := by
  simp only [definesQuotient_def, Projectivization.Subspace.inf_eq_bot_iff_disjoint_submodule,
    Projectivization.submodule_joinLine]

theorem DefinesQuotient.notMem {ε : ProjEmbedding Γ D W} {K : Projectivization.Subspace D W}
    (hK : ε.DefinesQuotient K) (p : P) : ε p ∉ K := by
  intro hpK
  have hmem : ε p ∈ (K ⊓ Projectivization.joinLine (ε p) (ε p) : Projectivization.Subspace D W) :=
    ⟨hpK, Projectivization.mem_joinLine_left _ _⟩
  rw [hK p p, ← SetLike.mem_coe, Projectivization.Subspace.bot_coe] at hmem
  exact hmem

theorem DefinesQuotient.mkQ_rep_ne_zero {ε : ProjEmbedding Γ D W}
    {K : Projectivization.Subspace D W} (hK : ε.DefinesQuotient K) (p : P) :
    K.submodule.mkQ (ε p).rep ≠ 0 := by
  intro h0
  apply hK.notMem p
  rw [← (ε p).mk_rep, ← Projectivization.Subspace.mem_submodule_iff _ (ε p).rep_ne_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mp h0

theorem DefinesQuotient.nonempty_quotient_proj {ε : ProjEmbedding Γ D W}
    {K : Projectivization.Subspace D W} (hK : ε.DefinesQuotient K) :
    Nonempty (ℙ D (W ⧸ K.submodule)) := by
  obtain ⟨p₀⟩ := Γ.nonempty_points
  exact ⟨Projectivization.mk D (K.submodule.mkQ (ε p₀).rep) (hK.mkQ_rep_ne_zero p₀)⟩

private lemma quotient_injective {ε : ProjEmbedding Γ D W} {K : Projectivization.Subspace D W}
    (hK : ε.DefinesQuotient K) :
    Function.Injective (fun p : P ↦
      Projectivization.mk D (K.submodule.mkQ (ε p).rep) (hK.mkQ_rep_ne_zero p)) := by
  intro p q hpq
  by_contra hne
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' D _ _
    (hK.mkQ_rep_ne_zero p) (hK.mkQ_rep_ne_zero q)).mp hpq
  rw [← map_smul] at hc
  have hk_mem : c • (ε q).rep - (ε p).rep ∈ K.submodule :=
    (Submodule.Quotient.eq K.submodule).mp hc
  have hdisj := (ε.definesQuotient_iff_disjoint_submodule.mp hK) p q
  have h0 : c • (ε q).rep - (ε p).rep = 0 := by
    have hin : c • (ε q).rep - (ε p).rep ∈ K.submodule ⊓ ((ε p).submodule ⊔ (ε q).submodule) := by
      refine ⟨hk_mem, ?_⟩
      change c • (ε q).rep - (ε p).rep ∈ (ε p).submodule ⊔ (ε q).submodule
      rw [Projectivization.submodule_eq (ε p), Projectivization.submodule_eq (ε q)]
      exact Submodule.sub_mem _
        (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)))
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
    rwa [hdisj.eq_bot, Submodule.mem_bot] at hin
  exact hne <| ε.injective <| by
    rw [← (ε p).mk_rep, ← (ε q).mk_rep]
    exact (Projectivization.mk_eq_mk_iff' D _ _
      (ε p).rep_ne_zero (ε q).rep_ne_zero).mpr ⟨c, sub_eq_zero.mp h0⟩

/-- The quotient projective embedding `ε/K : ProjEmbedding Γ D (W ⧸ K.submodule)` induced by a
subspace `K` satisfying `ε.DefinesQuotient K`. -/
@[no_expose]
noncomputable def quotient (ε : ProjEmbedding Γ D W) (K : Projectivization.Subspace D W)
    (hK : ε.DefinesQuotient K) : ProjEmbedding Γ D (W ⧸ K.submodule) where
  toFun p := Projectivization.mk D (K.submodule.mkQ (ε p).rep) (hK.mkQ_rep_ne_zero p)
  injective := quotient_injective hK
  span_range := by
    apply Projectivization.Subspace.submodule.injective
    rw [Projectivization.Subspace.submodule.map_top, eq_top_iff]
    rintro ⟨w⟩ hw_top; clear hw_top
    have hw : w ∈ Submodule.span D (Set.range fun p : P ↦ (ε p).rep) := by
      rw [ε.span_rep_range_eq_top]; trivial
    let T := (Projectivization.Subspace.span (Set.range fun p : P ↦
      Projectivization.mk D (K.submodule.mkQ (ε p).rep) (hK.mkQ_rep_ne_zero p))).submodule
    have hmem : K.submodule.mkQ w ∈ T := by
      induction hw using Submodule.span_induction with
      | mem _ hx =>
        rcases hx with ⟨p, rfl⟩
        exact (Projectivization.Subspace.mem_submodule_iff _ (hK.mkQ_rep_ne_zero p)).mpr
          (Projectivization.Subspace.subset_span _ ⟨p, rfl⟩)
      | zero => rw [map_zero]; exact zero_mem _
      | add _ _ _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
      | smul c _ _ ihx => rw [map_smul]; exact Submodule.smul_mem _ c ihx
    exact hmem
  map_line ℓ hℓ := by
    obtain ⟨p, hp, q, hq, hpq⟩ := Γ.two_le_line ℓ hℓ
    have himg := ε.image_line_eq_joinLine hℓ hp hq hpq
    let π : P → ℙ D (W ⧸ K.submodule) := fun r ↦
      Projectivization.mk D (K.submodule.mkQ (ε r).rep) (hK.mkQ_rep_ne_zero r)
    refine ⟨π p, π q, (quotient_injective hK).ne hpq, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨r, hrℓ, rfl⟩
      have hrJ : ε r ∈ Projectivization.joinLine (ε p) (ε q) :=
        SetLike.mem_coe.mp (himg ▸ ⟨r, hrℓ, rfl⟩)
      rw [SetLike.mem_coe,
        ← Projectivization.Subspace.mem_submodule_iff _ (hK.mkQ_rep_ne_zero r),
        Projectivization.submodule_joinLine, Projectivization.submodule_mk,
        Projectivization.submodule_mk]
      have hrepJ : (ε r).rep ∈ (ε p).submodule ⊔ (ε q).submodule := by
        rw [← Projectivization.submodule_joinLine]
        exact (Projectivization.Subspace.mem_submodule_iff _ (ε r).rep_ne_zero).mpr
          ((ε r).mk_rep.symm ▸ hrJ)
      rw [Projectivization.submodule_eq (ε p), Projectivization.submodule_eq (ε q)] at hrepJ
      obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := Submodule.mem_sup.mp hrepJ
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
      rw [← hsum, map_add, map_smul, map_smul]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ b (Submodule.mem_span_singleton_self _)))
    · intro z hz
      induction z using Projectivization.ind with | h w hw =>
      rw [SetLike.mem_coe, ← Projectivization.Subspace.mem_submodule_iff _ hw,
        Projectivization.submodule_joinLine, Projectivization.submodule_mk,
        Projectivization.submodule_mk] at hz
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
      let v : W := a • (ε p).rep + b • (ε q).rep
      have hmkQ_v : K.submodule.mkQ v =
          a • K.submodule.mkQ (ε p).rep + b • K.submodule.mkQ (ε q).rep := by
        simp [v, map_add, map_smul]
      have hv0 : v ≠ 0 := by rintro h0; exact hw (by rw [← hmkQ_v, h0, map_zero])
      have hvJ : Projectivization.mk D v hv0 ∈
          (Projectivization.joinLine (ε p) (ε q) : Set (ℙ D W)) := by
        rw [SetLike.mem_coe, ← Projectivization.Subspace.mem_submodule_iff _ hv0,
          Projectivization.submodule_joinLine, Projectivization.submodule_eq (ε p),
          Projectivization.submodule_eq (ε q)]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _)))
          (Submodule.mem_sup_right (Submodule.smul_mem _ b (Submodule.mem_span_singleton_self _)))
      obtain ⟨r, hrℓ, hεr⟩ : ∃ r ∈ ℓ, ε r = Projectivization.mk D v hv0 := by
        rwa [← himg] at hvJ
      refine ⟨r, hrℓ, ?_⟩
      have hmk_eq : Projectivization.mk D (ε r).rep (ε r).rep_ne_zero =
          Projectivization.mk D v hv0 := ((ε r).mk_rep).trans hεr
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' D _ _ (ε r).rep_ne_zero hv0).mp hmk_eq
      exact (Projectivization.mk_eq_mk_iff' D _ _ (hK.mkQ_rep_ne_zero r) hw).mpr
        ⟨c, by rw [← hmkQ_v, ← map_smul, hc]⟩

@[simp]
theorem quotient_mk_rep (ε : ProjEmbedding Γ D W) (K : Projectivization.Subspace D W)
    (hK : ε.DefinesQuotient K) (p : P) :
    ε.quotient K hK p =
      Projectivization.mk D (K.submodule.mkQ (ε p).rep) (hK.mkQ_rep_ne_zero p) := by
  unfold quotient; rfl

theorem quotient_eq_linearProjection (ε : ProjEmbedding Γ D W) (K : Projectivization.Subspace D W)
    (hK : ε.DefinesQuotient K) [Nonempty (ℙ D (W ⧸ K.submodule))] (p : P) :
    ε.quotient K hK p = Projectivization.linearProjection K.submodule.mkQ (ε p) := by
  rw [quotient_mk_rep]
  conv_rhs => rw [← (ε p).mk_rep]
  exact (Projectivization.linearProjection_mk K.submodule.mkQ
    (ε p).rep_ne_zero (hK.mkQ_rep_ne_zero p)).symm

/-- Canonical quotient morphism `π_K : EmbeddingHom ε (ε.quotient K hK)` with kernel `K`. -/
noncomputable def quotientHom (ε : ProjEmbedding Γ D W) (K : Projectivization.Subspace D W)
    (hK : ε.DefinesQuotient K) : EmbeddingHom ε (ε.quotient K hK) := by
  let qLin : W →ₛₗ[(RingEquiv.refl D).toRingHom] W ⧸ K.submodule := K.submodule.mkQ
  have hkerEq : (ProjSpaceHom.ofSemilinear (RingEquiv.refl D) qLin).ker = K := by
    rw [ProjSpaceHom.ker_ofSemilinear]
    change (LinearMap.ker K.submodule.mkQ).projectivization = K
    rw [Submodule.ker_mkQ, Projectivization.Subspace.submodule.symm_apply_apply]
  refine { __ := ProjSpaceHom.ofSemilinear (RingEquiv.refl D) qLin, map_point := fun p ↦ ?_ }
  have hp : ε p ∉ (ProjSpaceHom.ofSemilinear (RingEquiv.refl D) qLin).ker :=
    hkerEq.symm ▸ hK.notMem p
  refine ⟨hp, ?_⟩
  have hx : Projectivization.mk D (ε p).rep (ε p).rep_ne_zero ∉
      (ProjSpaceHom.ofSemilinear (RingEquiv.refl D) qLin).ker := by
    rw [(ε p).mk_rep]; exact hp
  rw [show (⟨ε p, hp⟩ : {x // x ∉ (ProjSpaceHom.ofSemilinear (RingEquiv.refl D) qLin).ker}) =
      ⟨Projectivization.mk D (ε p).rep (ε p).rep_ne_zero, hx⟩ from Subtype.ext (ε p).mk_rep.symm,
    ProjSpaceHom.ofSemilinear_mk (RingEquiv.refl D) qLin
      (ε p).rep_ne_zero (hK.mkQ_rep_ne_zero p) hx,
    ε.quotient_mk_rep K hK p]
  rfl

@[simp]
theorem ker_quotientHom (ε : ProjEmbedding Γ D W) (K : Projectivization.Subspace D W)
    (hK : ε.DefinesQuotient K) : (ε.quotientHom K hK).ker = K := by
  change (LinearMap.ker K.submodule.mkQ).projectivization = K
  rw [Submodule.ker_mkQ, Projectivization.Subspace.submodule.symm_apply_apply]

theorem covers_quotient (ε : ProjEmbedding Γ D W) (K : Projectivization.Subspace D W)
    (hK : ε.DefinesQuotient K) : Covers ε (ε.quotient K hK) := ⟨ε.quotientHom K hK⟩

/-- Every morphism `ϕ : EmbeddingHom ε₁ ε₂` has kernel `ϕ.ker` satisfying `ε₁.DefinesQuotient`. -/
theorem definesQuotient_ker {D₂ : Type v'} [DivisionRing D₂] {W₂ : Type w'} [AddCommGroup W₂]
    [Module D₂ W₂] {ε₁ : ProjEmbedding Γ D W} {ε₂ : ProjEmbedding Γ D₂ W₂}
    (ϕ : EmbeddingHom ε₁ ε₂) : ε₁.DefinesQuotient ϕ.ker := by
  obtain ⟨σ, f, hker, hf⟩ := ϕ.exists_semilinear
  rw [definesQuotient_iff_disjoint_submodule]
  intro p q
  rw [hker, disjoint_iff, Submodule.eq_bot_iff]
  intro u ⟨hfu_mem, hupq⟩
  have hfu : f u = 0 := LinearMap.mem_ker.mp hfu_mem
  have hupq' : u ∈ (D ∙ (ε₁ p).rep) ⊔ (D ∙ (ε₁ q).rep) := by
    rwa [← Projectivization.submodule_eq (ε₁ p), ← Projectivization.submodule_eq (ε₁ q)]
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hupq'
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
  obtain ⟨hfp0, hmk_p⟩ := EmbeddingHom.lift_mk_rep_eq ϕ hker hf p
  obtain ⟨hfq0, hmk_q⟩ := EmbeddingHom.lift_mk_rep_eq ϕ hker hf q
  by_cases hpq : p = q
  · subst hpq
    rw [← add_smul] at hfu ⊢
    rw [f.map_smulₛₗ] at hfu
    have hab0 : a + b = 0 := σ.injective
      (((smul_eq_zero.mp hfu).resolve_right hfp0).trans σ.map_zero.symm)
    rw [hab0, zero_smul]
  · have hli : LinearIndependent D₂ ![f (ε₁ p).rep, f (ε₁ q).rep] := by
      rw [LinearIndependent.pair_iff' hfp0]; intro c hc
      exact ε₂.injective.ne hpq <| hmk_p ▸ hmk_q ▸
        ((Projectivization.mk_eq_mk_iff' D₂ _ _ hfq0 hfp0).mpr ⟨c, hc⟩).symm
    rw [map_add, f.map_smulₛₗ, f.map_smulₛₗ] at hfu
    have hcoeff := (LinearIndependent.pair_iff.mp hli) (σ a) (σ b) hfu
    have ha0 : a = 0 := σ.injective (hcoeff.1.trans σ.map_zero.symm)
    have hb0 : b = 0 := σ.injective (hcoeff.2.trans σ.map_zero.symm)
    rw [ha0, hb0, zero_smul, zero_smul, add_zero]

/-- For every morphism `ϕ : EmbeddingHom ε₁ ε₂`, the quotient embedding `ε₁/ϕ.ker` is isomorphic to
`ε₂` (`EmbeddingIso (ε₁.quotient ϕ.ker (ε₁.definesQuotient_ker ϕ)) ε₂`). -/
theorem embeddingIso_quotient_ker {D₂ : Type v'} [DivisionRing D₂] {W₂ : Type w'}
    [AddCommGroup W₂] [Module D₂ W₂] {ε₁ : ProjEmbedding Γ D W} {ε₂ : ProjEmbedding Γ D₂ W₂}
    (ϕ : EmbeddingHom ε₁ ε₂) :
    EmbeddingIso (ε₁.quotient ϕ.ker (ε₁.definesQuotient_ker ϕ)) ε₂ := by
  have hK := ε₁.definesQuotient_ker ϕ
  obtain ⟨σ, f, hker, hf⟩ := ϕ.exists_semilinear
  let qMap : W ⧸ ϕ.ker.submodule →ₛₗ[σ.toRingHom] W₂ :=
    ϕ.ker.submodule.liftQ f (le_of_eq hker)
  have hqinj : Function.Injective qMap :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ (le_of_eq hker.symm))
  have hqker : (ProjSpaceHom.ofSemilinear σ qMap).ker = ⊥ := by
    rw [ProjSpaceHom.ker_ofSemilinear, LinearMap.ker_eq_bot.mpr hqinj,
      Submodule.projectivization.map_bot]
  refine ⟨{ __ := ProjSpaceHom.ofSemilinear σ qMap, map_point := fun p ↦ ?_ }, hqker⟩
  have hp_out : ε₁.quotient ϕ.ker hK p ∉ (ProjSpaceHom.ofSemilinear σ qMap).ker := by
    rw [hqker, ← SetLike.mem_coe, Projectivization.Subspace.bot_coe]; exact Set.notMem_empty _
  refine ⟨hp_out, ?_⟩
  have hqp : qMap (ϕ.ker.submodule.mkQ (ε₁ p).rep) = f (ε₁ p).rep := rfl
  have hfv : f (ε₁ p).rep ≠ 0 := hqp ▸ (map_zero qMap ▸ hqinj.ne (hK.mkQ_rep_ne_zero p))
  have hq0 : qMap (ϕ.ker.submodule.mkQ (ε₁ p).rep) ≠ 0 := hqp.symm ▸ hfv
  have hmk_q := ε₁.quotient_mk_rep ϕ.ker hK p
  have hx_q : Projectivization.mk D (ϕ.ker.submodule.mkQ (ε₁ p).rep) (hK.mkQ_rep_ne_zero p) ∉
      (ProjSpaceHom.ofSemilinear σ qMap).ker := hmk_q ▸ hp_out
  rw [show (⟨ε₁.quotient ϕ.ker hK p, hp_out⟩ :
        {x // x ∉ (ProjSpaceHom.ofSemilinear σ qMap).ker}) =
      ⟨Projectivization.mk D (ϕ.ker.submodule.mkQ (ε₁ p).rep) (hK.mkQ_rep_ne_zero p), hx_q⟩ from
      Subtype.ext hmk_q,
    ProjSpaceHom.ofSemilinear_mk σ qMap (hK.mkQ_rep_ne_zero p) hq0 hx_q]
  obtain ⟨_, hmk₂⟩ := EmbeddingHom.lift_mk_rep_eq ϕ hker hf p
  rw [← hmk₂]
  exact (Projectivization.mk_eq_mk_iff' D₂ _ _ hq0 hfv).mpr ⟨1, by rw [one_smul, hqp]⟩

end Quotients

/-! ### Subspaces and hyperplanes arising from embeddings (Propositions 1.1, 2.2, and 2.3) -/

section ArisesFrom

variable {P : Type u} {Γ : PointLineGeometry P}
variable {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]

/-- A subspace `S` of `Γ` *arises from* `ε : ProjEmbedding Γ D W` if
`Γ.IsSubspace S` and `S = ε ⁻¹' (Projectivization.Subspace.span (ε '' S))`. -/
def SubspaceArisesFrom (ε : ProjEmbedding Γ D W) (S : Set P) : Prop :=
  Γ.IsSubspace S ∧ S = ε ⁻¹' (Projectivization.Subspace.span (ε '' S) : Set (ℙ D W))

theorem subspaceArisesFrom_def (ε : ProjEmbedding Γ D W) (S : Set P) :
    ε.SubspaceArisesFrom S ↔
      Γ.IsSubspace S ∧ S = ε ⁻¹' (Projectivization.Subspace.span (ε '' S) : Set (ℙ D W)) :=
  Iff.rfl

/-- A geometric hyperplane `H` of `Γ` *arises from* `ε : ProjEmbedding Γ D W` if `H` is a geometric
hyperplane of `Γ`, `Projectivization.Subspace.span (ε '' H)` is a projective hyperplane of
`ℙ D W`, and `H = ε ⁻¹' (Projectivization.Subspace.span (ε '' H))`. -/
def ArisesFrom (ε : ProjEmbedding Γ D W) (H : Set P) : Prop :=
  Γ.IsGeometricHyperplane H ∧
    IsProjHyperplane (Projectivization.Subspace.span (ε '' H)) ∧
      H = ε ⁻¹' (Projectivization.Subspace.span (ε '' H) : Set (ℙ D W))

theorem arisesFrom_def (ε : ProjEmbedding Γ D W) (H : Set P) :
    ε.ArisesFrom H ↔
      Γ.IsGeometricHyperplane H ∧
        IsProjHyperplane (Projectivization.Subspace.span (ε '' H)) ∧
          H = ε ⁻¹' (Projectivization.Subspace.span (ε '' H) : Set (ℙ D W)) := Iff.rfl

theorem arisesFrom_iff_exists_projHyperplane (ε : ProjEmbedding Γ D W) {H : Set P} :
    ε.ArisesFrom H ↔
      Γ.IsGeometricHyperplane H ∧
        ∃ ℋ : Projectivization.Subspace D W, IsProjHyperplane ℋ ∧
          Projectivization.Subspace.span (ε '' H) = ℋ ∧ H = ε ⁻¹' (ℋ : Set (ℙ D W)) := by
  rw [arisesFrom_def]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨hH, hpre⟩ ↦ ⟨_, hH, rfl, hpre⟩, fun ⟨_, hH, hspan, hpre⟩ ↦ ⟨hspan ▸ hH, hspan ▸ hpre⟩⟩

theorem ArisesFrom.subspaceArisesFrom {ε : ProjEmbedding Γ D W} {H : Set P} (h : ε.ArisesFrom H) :
    ε.SubspaceArisesFrom H :=
  ⟨(Γ.isGeometricHyperplane_def H).mp h.1 |>.1, h.2.2⟩

theorem arisesFrom_iff_subspaceArisesFrom_and_isProjHyperplane (ε : ProjEmbedding Γ D W)
    {H : Set P} (hH : Γ.IsGeometricHyperplane H) :
    ε.ArisesFrom H ↔
      ε.SubspaceArisesFrom H ∧ IsProjHyperplane (Projectivization.Subspace.span (ε '' H)) :=
  ⟨fun h ↦ ⟨h.subspaceArisesFrom, h.2.1⟩, fun ⟨hs, hp⟩ ↦ ⟨hH, hp, hs.2⟩⟩

/-- For every projective hyperplane `ℋ` of `ℙ D W`, the preimage `ε ⁻¹' ℋ` is a geometric hyperplane
of `Γ`. -/
theorem isGeometricHyperplane_preimage (ε : ProjEmbedding Γ D W)
    {ℋ : Projectivization.Subspace D W} (hℋ : IsProjHyperplane ℋ) :
    Γ.IsGeometricHyperplane (ε ⁻¹' (ℋ : Set (ℙ D W))) := by
  rw [PointLineGeometry.isGeometricHyperplane_def]
  refine ⟨ε.isSubspace_preimage ℋ, fun huniv ↦ hℋ.ne_top ?_, fun ℓ hℓ ↦ ?_⟩
  · rw [eq_top_iff, ← ε.span_range, Projectivization.Subspace.span_le_subspace_iff]
    rintro _ ⟨p, rfl⟩
    exact Set.eq_univ_iff_forall.mp huniv p
  · obtain ⟨p, hp, q, hq, hpq⟩ := Γ.two_le_line ℓ hℓ
    have himg := ε.image_line_eq_joinLine hℓ hp hq hpq
    obtain ⟨z, hzℋ, hzJ⟩ := hℋ.inter_joinLine_nonempty (ε.injective.ne hpq)
    obtain ⟨r, hrℓ, rfl⟩ : ∃ r ∈ ℓ, ε r = z := by rwa [← himg] at hzJ
    exact ⟨r, hrℓ, hzℋ⟩

/-- `ε ⁻¹' ℋ` arises from `ε` iff
`Projectivization.Subspace.span ((ℋ : Set _) ∩ Set.range ε) = ℋ`. -/
theorem arisesFrom_preimage_iff (ε : ProjEmbedding Γ D W) {ℋ : Projectivization.Subspace D W}
    (hℋ : IsProjHyperplane ℋ) :
    ε.ArisesFrom (ε ⁻¹' (ℋ : Set (ℙ D W))) ↔
      Projectivization.Subspace.span ((ℋ : Set (ℙ D W)) ∩ Set.range ε) = ℋ := by
  have himg : ε '' (ε ⁻¹' (ℋ : Set (ℙ D W))) = (ℋ : Set (ℙ D W)) ∩ Set.range ε :=
    Set.image_preimage_eq_inter_range
  rw [arisesFrom_def, himg]
  refine ⟨fun ⟨_, hco, _⟩ ↦ ?_, fun hEq ↦ ⟨ε.isGeometricHyperplane_preimage hℋ, ?_, ?_⟩⟩
  · have hle : Projectivization.Subspace.span ((ℋ : Set (ℙ D W)) ∩ Set.range ε) ≤ ℋ :=
      Projectivization.Subspace.span_le_subspace_iff.mpr Set.inter_subset_left
    by_contra hne
    exact hℋ.ne_top (hco.eq_top_of_lt (lt_of_le_of_ne hle hne))
  · rwa [hEq]
  · rw [hEq]

private lemma isProjHyperplane_of_ne_top_of_sup_span_singleton_eq_top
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

/-- If `H` is a geometric hyperplane of `Γ` that is also a maximal subspace of `Γ`, then either
`H` arises from `ε` or `ε '' H` spans `ℙ D W`. -/
theorem arisesFrom_or_span_eq_top_of_isMaximalSubspace (ε : ProjEmbedding Γ D W) {H : Set P}
    (hH : Γ.IsGeometricHyperplane H) (hmax : Γ.IsMaximalSubspace H) :
    ε.ArisesFrom H ∨ Projectivization.Subspace.span (ε '' H) = ⊤ := by
  by_cases htop : Projectivization.Subspace.span (ε '' H) = ⊤
  · exact Or.inr htop
  · obtain ⟨x, hxH⟩ : ∃ x : P, x ∉ H := by
      by_contra! hall
      exact ((Γ.isMaximalSubspace_def H).mp hmax).2.1 (Set.eq_univ_iff_forall.mpr hall)
    have hsup : Projectivization.Subspace.span (ε '' H) ⊔
        Projectivization.Subspace.span {ε x} = ⊤ := by
      rw [← ε.span_image_eq_top_of_span_eq_top (hmax.span_insert_eq_top hxH), Set.image_insert_eq,
        ← Set.singleton_union, Projectivization.Subspace.span_union, sup_comm]
    refine Or.inl ⟨hH, isProjHyperplane_of_ne_top_of_sup_span_singleton_eq_top htop hsup, ?_⟩
    have hsub : H ⊆ ε ⁻¹' (Projectivization.Subspace.span (ε '' H) : Set (ℙ D W)) :=
      fun p hp ↦ Projectivization.Subspace.subset_span (ε '' H) ⟨p, hp, rfl⟩
    by_contra hne
    have hssub : H ⊂ ε ⁻¹' (Projectivization.Subspace.span (ε '' H) : Set (ℙ D W)) :=
      ⟨hsub, fun h ↦ hne (Set.Subset.antisymm hsub h)⟩
    have huniv := ((Γ.isMaximalSubspace_def H).mp hmax).2.2 _ (ε.isSubspace_preimage _) hssub
    apply htop
    rw [eq_top_iff, ← ε.span_range, Projectivization.Subspace.span_le_subspace_iff]
    rintro _ ⟨p, rfl⟩
    exact Set.eq_univ_iff_forall.mp huniv p

/-- If `ℋ` is a projective hyperplane of `ℙ D W` and `ε ⁻¹' ℋ` is a maximal subspace of `Γ`, then
`(ℋ : Set _) ∩ Set.range ε` spans `ℋ`. -/
theorem span_inter_range_eq_of_isMaximalSubspace_preimage (ε : ProjEmbedding Γ D W)
    {ℋ : Projectivization.Subspace D W} (hℋ : IsProjHyperplane ℋ)
    (hmax : Γ.IsMaximalSubspace (ε ⁻¹' (ℋ : Set (ℙ D W)))) :
    Projectivization.Subspace.span ((ℋ : Set (ℙ D W)) ∩ Set.range ε) = ℋ := by
  have hle : Projectivization.Subspace.span (ε '' (ε ⁻¹' (ℋ : Set (ℙ D W)))) ≤ ℋ := by
    rw [Set.image_preimage_eq_inter_range, Projectivization.Subspace.span_le_subspace_iff]
    exact Set.inter_subset_left
  rcases ε.arisesFrom_or_span_eq_top_of_isMaximalSubspace
      (ε.isGeometricHyperplane_preimage hℋ) hmax with har | htop
  · exact (ε.arisesFrom_preimage_iff hℋ).mp har
  · exact (hℋ.ne_top (top_unique (htop ▸ hle))).elim

/-- If `ℋ` is a projective hyperplane of `ℙ D W` and `ε ⁻¹' ℋ` is a maximal subspace of `Γ`, then
`ε ⁻¹' ℋ` arises from `ε`. -/
theorem arisesFrom_preimage_of_isMaximalSubspace (ε : ProjEmbedding Γ D W)
    {ℋ : Projectivization.Subspace D W} (hℋ : IsProjHyperplane ℋ)
    (hmax : Γ.IsMaximalSubspace (ε ⁻¹' (ℋ : Set (ℙ D W)))) :
    ε.ArisesFrom (ε ⁻¹' (ℋ : Set (ℙ D W))) :=
  (ε.arisesFrom_preimage_iff hℋ).mpr (ε.span_inter_range_eq_of_isMaximalSubspace_preimage hℋ hmax)

private lemma submodule_span_quotient_image (ε : ProjEmbedding Γ D W)
    {K : Projectivization.Subspace D W} (hK : ε.DefinesQuotient K) (X : Set P) :
    (Projectivization.Subspace.span (ε.quotient K hK '' X)).submodule =
      (Projectivization.Subspace.span (ε '' X)).submodule.map K.submodule.mkQ := by
  apply le_antisymm
  · rw [Projectivization.Subspace.submodule_span_eq_span_rep, Submodule.span_le]
    rintro _ ⟨_, ⟨p, hpX, rfl⟩, rfl⟩
    have hmk := ε.quotient_mk_rep K hK p
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep D (K.submodule.mkQ (ε p).rep)
      (hK.mkQ_rep_ne_zero p)
    have hrep_eq : (ε.quotient K hK p).rep = (c : D) • K.submodule.mkQ (ε p).rep := by
      have hcongr := congrArg Projectivization.rep hmk
      rw [hcongr, ← hc, Units.smul_def]
    rw [hrep_eq, ← map_smul]
    exact Submodule.mem_map_of_mem (Submodule.smul_mem _ (c : D)
      ((Projectivization.Subspace.mem_submodule_iff _ (ε p).rep_ne_zero).mpr
        ((ε p).mk_rep.symm ▸ Projectivization.Subspace.subset_span (ε '' X) ⟨p, hpX, rfl⟩)))
  · rw [Submodule.map_le_iff_le_comap, Projectivization.Subspace.submodule_span_eq_span_rep,
      Submodule.span_le]
    rintro _ ⟨_, ⟨p, hpX, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    exact (Projectivization.Subspace.mem_submodule_iff _ (hK.mkQ_rep_ne_zero p)).mpr
      ((ε.quotient_mk_rep K hK p) ▸
        Projectivization.Subspace.subset_span (ε.quotient K hK '' X) ⟨p, hpX, rfl⟩)

/-- If `H` arises from `ε` and `K ≤ Projectivization.Subspace.span (ε '' H)`, then `H` arises from
`ε.quotient K hK`. -/
theorem arisesFrom_quotient_of_arisesFrom_of_le (ε : ProjEmbedding Γ D W)
    {K : Projectivization.Subspace D W} (hK : ε.DefinesQuotient K) {H : Set P}
    (hH : ε.ArisesFrom H) (hle : K ≤ Projectivization.Subspace.span (ε '' H)) :
    (ε.quotient K hK).ArisesFrom H := by
  rcases hH with ⟨hGeom, hProjH, hPre⟩
  have hSuble : K.submodule ≤ (Projectivization.Subspace.span (ε '' H)).submodule :=
    Projectivization.Subspace.submodule.monotone hle
  refine ⟨hGeom, ?_, ?_⟩
  · rw [isProjHyperplane_iff_isCoatom_submodule, ε.submodule_span_quotient_image hK H]
    have hco : IsCoatom (Projectivization.Subspace.span (ε '' H)).submodule :=
      isProjHyperplane_iff_isCoatom_submodule.mp hProjH
    refine ⟨fun htop ↦ hco.1 ?_, fun N hN ↦ ?_⟩
    · rw [eq_top_iff]; intro w _
      obtain ⟨u, hu, huw⟩ := Submodule.mem_map.mp
        (htop.symm ▸ Submodule.mem_top : K.submodule.mkQ w ∈ _)
      simpa using (Projectivization.Subspace.span (ε '' H)).submodule.add_mem
        (hSuble ((Submodule.Quotient.eq K.submodule).mp huw.symm)) hu
    · have hcomap_lt : (Projectivization.Subspace.span (ε '' H)).submodule <
          N.comap K.submodule.mkQ := by
        refine lt_of_le_of_ne (Submodule.map_le_iff_le_comap.mp hN.le) fun hEq ↦ hN.ne ?_
        have hmap := congrArg (Submodule.map K.submodule.mkQ) hEq
        rwa [Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective K.submodule) N] at hmap
      have hcomap_top := hco.2 _ hcomap_lt
      rw [eq_top_iff]; rintro ⟨w⟩ _
      exact Submodule.mem_comap.mp (hcomap_top.symm ▸ Submodule.mem_top : w ∈ _)
  · ext p
    refine ⟨fun hp ↦ Projectivization.Subspace.subset_span _ ⟨p, hp, rfl⟩, fun hp ↦ ?_⟩
    have hmemQ : K.submodule.mkQ (ε p).rep ∈
        (Projectivization.Subspace.span (ε.quotient K hK '' H)).submodule :=
      (Projectivization.Subspace.mem_submodule_iff _ (hK.mkQ_rep_ne_zero p)).mpr
        ((ε.quotient_mk_rep K hK p) ▸ hp)
    rw [ε.submodule_span_quotient_image hK H] at hmemQ
    obtain ⟨u, hu, huEq⟩ := Submodule.mem_map.mp hmemQ
    have hrep_in : (ε p).rep ∈ (Projectivization.Subspace.span (ε '' H)).submodule := by
      simpa using (Projectivization.Subspace.span (ε '' H)).submodule.add_mem
        (hSuble ((Submodule.Quotient.eq K.submodule).mp huEq.symm)) hu
    have hp_in : ε p ∈ Projectivization.Subspace.span (ε '' H) := by
      rw [← (ε p).mk_rep]
      exact (Projectivization.Subspace.mem_submodule_iff _ (ε p).rep_ne_zero).mp hrep_in
    exact hPre.symm ▸ hp_in

/-- Exact unconditional equivalence for `ArisesFrom` on a quotient `ε/K`: `H` arises from
`ε.quotient K hK` iff `H` is a geometric hyperplane of `Γ`, `span (ε '' H) ⊔ K` is a projective
hyperplane of `ℙ D W`, and `H = ε ⁻¹' (span (ε '' H) ⊔ K)`. -/
theorem arisesFrom_quotient_iff (ε : ProjEmbedding Γ D W)
    {K : Projectivization.Subspace D W} (hK : ε.DefinesQuotient K) {H : Set P} :
    (ε.quotient K hK).ArisesFrom H ↔
      Γ.IsGeometricHyperplane H ∧
        IsProjHyperplane (Projectivization.Subspace.span (ε '' H) ⊔ K) ∧
          H = ε ⁻¹' ((Projectivization.Subspace.span (ε '' H) ⊔ K :
            Projectivization.Subspace D W) : Set (ℙ D W)) := by
  have hcomap_eq : ((Projectivization.Subspace.span (ε.quotient K hK '' H)).submodule.comap
      K.submodule.mkQ) = (Projectivization.Subspace.span (ε '' H) ⊔ K).submodule := by
    rw [ε.submodule_span_quotient_image hK H, map_sup Projectivization.Subspace.submodule,
      Submodule.comap_map_eq, Submodule.ker_mkQ]
  have hco_iff : IsProjHyperplane (Projectivization.Subspace.span (ε.quotient K hK '' H)) ↔
      IsProjHyperplane (Projectivization.Subspace.span (ε '' H) ⊔ K) := by
    rw [isProjHyperplane_iff_isCoatom_submodule, isProjHyperplane_iff_isCoatom_submodule,
      ← hcomap_eq]
    generalize (Projectivization.Subspace.span (ε.quotient K hK '' H)).submodule = Q
    refine ⟨fun hco ↦ ⟨fun htop ↦ hco.1 ?_, fun N hN ↦ ?_⟩,
      fun hco ↦ ⟨fun htop ↦ hco.1 (by rw [htop]; rfl), fun N hN ↦ ?_⟩⟩
    · rw [← Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective K.submodule) Q, htop,
        Submodule.map_top, Submodule.range_mkQ]
    · have hker_le : K.submodule ≤ N := fun k hk ↦ hN.le <| by
        have hk0 : K.submodule.mkQ k = 0 := (Submodule.Quotient.mk_eq_zero K.submodule).mpr hk
        rw [Submodule.mem_comap, hk0]
        exact zero_mem Q
      have hmap_lt : Q < N.map K.submodule.mkQ := by
        refine lt_of_le_of_ne ?_ fun hEq ↦ hN.ne ?_
        · rw [← Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective K.submodule) Q]
          exact Submodule.map_mono hN.le
        · have hcongr := congrArg (Submodule.comap K.submodule.mkQ) hEq
          rwa [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hker_le] at hcongr
      have hmap_top := hco.2 _ hmap_lt
      rw [eq_top_iff]; intro w _
      obtain ⟨n, hnN, hnw⟩ := Submodule.mem_map.mp
        (hmap_top.symm ▸ Submodule.mem_top : K.submodule.mkQ w ∈ _)
      simpa using N.add_mem (hker_le ((Submodule.Quotient.eq K.submodule).mp hnw.symm)) hnN
    · have hcomap_lt : Q.comap K.submodule.mkQ < N.comap K.submodule.mkQ :=
        lt_of_le_of_ne (Submodule.comap_mono hN.le) fun hEq ↦ hN.ne <| by
          have h1 := Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective K.submodule) Q
          have h2 := Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective K.submodule) N
          rw [← h1, ← h2, hEq]
      have htop := hco.2 _ hcomap_lt
      rw [eq_top_iff]; rintro ⟨w⟩ _
      exact Submodule.mem_comap.mp (htop.symm ▸ Submodule.mem_top : w ∈ _)
  have hpre_eq : (ε.quotient K hK ⁻¹'
      (Projectivization.Subspace.span (ε.quotient K hK '' H) : Set _)) =
      ε ⁻¹' ((Projectivization.Subspace.span (ε '' H) ⊔ K :
        Projectivization.Subspace D W) : Set (ℙ D W)) := by
    ext p
    simp only [Set.mem_preimage, SetLike.mem_coe]
    rw [ε.quotient_mk_rep K hK p,
      ← Projectivization.Subspace.mem_submodule_iff _ (hK.mkQ_rep_ne_zero p),
      ← Submodule.mem_comap, hcomap_eq,
      Projectivization.Subspace.mem_submodule_iff _ (ε p).rep_ne_zero, (ε p).mk_rep]
  rw [arisesFrom_def, hco_iff, hpre_eq]

/-- If `K` defines a quotient of `ε` and `H` is a geometric hyperplane of `Γ` that is maximal as a
subspace of `Γ` and arises from `ε.quotient K hK`, then `H` also arises from `ε` and
`K ≤ Projectivization.Subspace.span (ε '' H)`. -/
theorem arisesFrom_and_le_of_quotient_arisesFrom_of_isMaximalSubspace (ε : ProjEmbedding Γ D W)
    {K : Projectivization.Subspace D W} (hK : ε.DefinesQuotient K) {H : Set P}
    (hmax : Γ.IsMaximalSubspace H) (hq : (ε.quotient K hK).ArisesFrom H) :
    ε.ArisesFrom H ∧ K ≤ Projectivization.Subspace.span (ε '' H) := by
  obtain ⟨hGeom, hProjSup, hPreSup⟩ := (ε.arisesFrom_quotient_iff hK).mp hq
  have hEqSup : Projectivization.Subspace.span (ε '' H) =
      Projectivization.Subspace.span (ε '' H) ⊔ K := by
    by_contra hne
    have hlt : Projectivization.Subspace.span (ε '' H) <
        Projectivization.Subspace.span (ε '' H) ⊔ K := lt_of_le_of_ne le_sup_left hne
    have hne_top : Projectivization.Subspace.span (ε '' H) ≠ ⊤ := fun htop ↦
      hProjSup.ne_top (top_unique (htop ▸ le_sup_left))
    obtain ⟨x, hxH⟩ : ∃ x : P, x ∉ H := by
      by_contra! hall
      exact ((Γ.isMaximalSubspace_def H).mp hmax).2.1 (Set.eq_univ_iff_forall.mpr hall)
    have hins_top : Projectivization.Subspace.span (ε '' H) ⊔
        Projectivization.Subspace.span {ε x} = ⊤ := by
      rw [← ε.span_image_eq_top_of_span_eq_top (hmax.span_insert_eq_top hxH), Set.image_insert_eq,
        ← Set.singleton_union, Projectivization.Subspace.span_union, sup_comm]
    have hcoS := isProjHyperplane_of_ne_top_of_sup_span_singleton_eq_top hne_top hins_top
    exact hProjSup.ne_top (hcoS.eq_top_of_lt hlt)
  refine ⟨⟨hGeom, ?_, ?_⟩, le_sup_right.trans_eq hEqSup.symm⟩
  · rwa [hEqSup]
  · rwa [hEqSup]

theorem arisesFrom_of_quotient_arisesFrom_of_isMaximalSubspace (ε : ProjEmbedding Γ D W)
    {K : Projectivization.Subspace D W} (hK : ε.DefinesQuotient K) {H : Set P}
    (hmax : Γ.IsMaximalSubspace H) (hq : (ε.quotient K hK).ArisesFrom H) :
    ε.ArisesFrom H :=
  (ε.arisesFrom_and_le_of_quotient_arisesFrom_of_isMaximalSubspace hK hmax hq).1

/-- For a maximal subspace `H` of `Γ`, `H` arises from `ε.quotient K hK` iff `H` arises from `ε`
and `K ≤ Projectivization.Subspace.span (ε '' H)`. -/
theorem arisesFrom_quotient_iff_of_isMaximalSubspace (ε : ProjEmbedding Γ D W)
    {K : Projectivization.Subspace D W} (hK : ε.DefinesQuotient K) {H : Set P}
    (hmax : Γ.IsMaximalSubspace H) :
    (ε.quotient K hK).ArisesFrom H ↔
      ε.ArisesFrom H ∧ K ≤ Projectivization.Subspace.span (ε '' H) :=
  ⟨ε.arisesFrom_and_le_of_quotient_arisesFrom_of_isMaximalSubspace hK hmax,
    fun ⟨hH, hle⟩ ↦ ε.arisesFrom_quotient_of_arisesFrom_of_le hK hH hle⟩

end ArisesFrom

end ProjEmbedding

section IsoAndCoverArisesFrom

variable {P : Type u} {Γ : PointLineGeometry P}
variable {D₁ : Type v} [DivisionRing D₁] {W₁ : Type w} [AddCommGroup W₁] [Module D₁ W₁]
variable {D₂ : Type v'} [DivisionRing D₂] {W₂ : Type w'} [AddCommGroup W₂] [Module D₂ W₂]

private lemma arisesFrom_of_embeddingIso {ε₁ : ProjEmbedding Γ D₁ W₁}
    {ε₂ : ProjEmbedding Γ D₂ W₂} (hiso : EmbeddingIso ε₁ ε₂) {H : Set P}
    (hH : ε₁.ArisesFrom H) : ε₂.ArisesFrom H := by
  obtain ⟨ϕ, hbot⟩ := hiso
  obtain ⟨σ, f, hker, hf⟩ := ϕ.exists_semilinear
  have hfinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, ← hker, hbot, Projectivization.Subspace.submodule.map_bot]
  have hfsurj : Function.Surjective f := ϕ.surjective_semilinear_lift σ f hker hf
  have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  have : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
    ⟨RingHom.ext σ.symm_apply_apply, RingHom.ext σ.apply_symm_apply⟩
  have : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
    ⟨RingHom.ext σ.apply_symm_apply, RingHom.ext σ.symm_apply_apply⟩
  have hpt : ∀ p : P, Projectivization.map f hfinj (ε₁ p) = ε₂ p := fun p ↦ by
    obtain ⟨hfv, hmk⟩ := EmbeddingHom.lift_mk_rep_eq ϕ hker hf p
    conv_lhs => rw [← (ε₁ p).mk_rep]
    rw [Projectivization.map_mk]
    exact (Projectivization.mk_eq_mk_iff' D₂ _ _ _ hfv).mpr ⟨1, one_smul D₂ _⟩ |>.trans hmk
  let S₁ := Projectivization.Subspace.span (ε₁ '' H)
  have hspan_eq : Projectivization.Subspace.span (ε₂ '' H) =
      Projectivization.Subspace.map f hfinj S₁ := by
    apply le_antisymm
    · rw [Projectivization.Subspace.span_le_subspace_iff]
      rintro _ ⟨p, hpH, rfl⟩
      rw [SetLike.mem_coe, Projectivization.Subspace.mem_map_iff]
      exact ⟨ε₁ p, Projectivization.Subspace.subset_span _ ⟨p, hpH, rfl⟩, hpt p⟩
    · rw [Projectivization.Subspace.map_le_iff_le_comap,
        Projectivization.Subspace.span_le_subspace_iff]
      rintro _ ⟨p, hpH, rfl⟩
      rw [SetLike.mem_coe, Projectivization.Subspace.mem_comap_iff, hpt p]
      exact Projectivization.Subspace.subset_span _ ⟨p, hpH, rfl⟩
  refine ⟨hH.1, ?_, ?_⟩
  · rw [hspan_eq, isProjHyperplane_iff_isCoatom_submodule,
      Projectivization.Subspace.submodule_map]
    have hco₁ : IsCoatom S₁.submodule := isProjHyperplane_iff_isCoatom_submodule.mp hH.2.1
    refine ⟨fun htop ↦ hco₁.1 ?_, fun N hN ↦ ?_⟩
    · rw [eq_top_iff]; intro v _
      obtain ⟨u, hu, huv⟩ := Submodule.mem_map.mp (htop.symm ▸ Submodule.mem_top : f v ∈ _)
      exact hfinj huv ▸ hu
    · have hlt : S₁.submodule < N.comap f := lt_of_le_of_ne
        (Submodule.map_le_iff_le_comap.mp hN.le) fun hEq ↦ hN.ne <| by
          have := congrArg (Submodule.map f) hEq
          rwa [Submodule.map_comap_eq_of_surjective hfsurj N] at this
      have htop := hco₁.2 _ hlt
      rw [eq_top_iff]; intro w _
      obtain ⟨v, rfl⟩ := hfsurj w
      exact Submodule.mem_comap.mp (htop.symm ▸ Submodule.mem_top : v ∈ _)
  · ext p
    refine ⟨fun hp ↦ Projectivization.Subspace.subset_span _ ⟨p, hp, rfl⟩, fun hp ↦ ?_⟩
    rw [Set.mem_preimage, SetLike.mem_coe, hspan_eq, Projectivization.Subspace.mem_map_iff] at hp
    obtain ⟨q, hqS₁, hqEq⟩ := hp
    have hqp : q = ε₁ p := (Projectivization.map_injective f hfinj) (hqEq.trans (hpt p).symm)
    rw [hqp] at hqS₁
    exact hH.2.2.symm ▸ (show p ∈ ε₁ ⁻¹' (S₁ : Set (ℙ D₁ W₁)) from hqS₁)

/-- Isomorphic projective embeddings induce the exact same arising geometric hyperplanes. -/
theorem EmbeddingIso.arisesFrom_iff {ε₁ : ProjEmbedding Γ D₁ W₁} {ε₂ : ProjEmbedding Γ D₂ W₂}
    (hiso : EmbeddingIso ε₁ ε₂) {H : Set P} :
    ε₁.ArisesFrom H ↔ ε₂.ArisesFrom H :=
  ⟨arisesFrom_of_embeddingIso hiso, arisesFrom_of_embeddingIso hiso.symm⟩

/-- Covering pullback of maximal hyperplanes: if `Covers ε₁ ε₂` and `H` is a geometric hyperplane
of `Γ` that is maximal as a subspace of `Γ` and arises from `ε₂`, then `H` also arises from `ε₁`. -/
theorem Covers.arisesFrom_of_isMaximalSubspace {ε₁ : ProjEmbedding Γ D₁ W₁}
    {ε₂ : ProjEmbedding Γ D₂ W₂} (hcov : Covers ε₁ ε₂) {H : Set P}
    (hmax : Γ.IsMaximalSubspace H) (hH : ε₂.ArisesFrom H) :
    ε₁.ArisesFrom H := by
  obtain ⟨ϕ⟩ := hcov
  have hiso := ε₁.embeddingIso_quotient_ker ϕ
  exact ε₁.arisesFrom_of_quotient_arisesFrom_of_isMaximalSubspace
    (ε₁.definesQuotient_ker ϕ) hmax (hiso.arisesFrom_iff.mpr hH)

end IsoAndCoverArisesFrom

/-! ### Restriction of embeddings and morphisms to connected subspaces -/

namespace ProjEmbedding

variable {P : Type u} {Γ : PointLineGeometry P}
variable {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]

theorem rep_mem_span_image (ε : ProjEmbedding Γ D W) (S : Set P) (s : S) :
    (ε s.1).rep ∈ (Projectivization.Subspace.span (ε '' S)).submodule :=
  (Projectivization.Subspace.mem_submodule_iff _ (ε s.1).rep_ne_zero).mpr
    ((ε s.1).mk_rep.symm ▸ Projectivization.Subspace.subset_span (ε '' S) ⟨s.1, s.2, rfl⟩)

theorem subtype_rep_ne_zero (ε : ProjEmbedding Γ D W) (S : Set P) (s : S) :
    (⟨(ε s.1).rep, ε.rep_mem_span_image S s⟩ :
      (Projectivization.Subspace.span (ε '' S)).submodule) ≠ 0 :=
  fun h0 ↦ (ε s.1).rep_ne_zero (congrArg Subtype.val h0)

/-- The projective embedding of `Γ.subspaceGeometry S hSub hNe hConn` into
`ℙ D (Projectivization.Subspace.span (ε '' S)).submodule` induced by restricting `ε` to a nonempty
connected subspace `S` of `Γ`. -/
noncomputable def restrictSubspace (ε : ProjEmbedding Γ D W) (S : Set P)
    (hSub : Γ.IsSubspace S) (hNe : S.Nonempty)
    (hConn : ∀ x y : S, Relation.ReflTransGen (fun a b : S ↦ Γ.collinearGraph.Adj a.1 b.1) x y) :
    ProjEmbedding (Γ.subspaceGeometry S hSub hNe hConn) D
      (Projectivization.Subspace.span (ε '' S)).submodule where
  toFun s := Projectivization.mk D ⟨(ε s.1).rep, ε.rep_mem_span_image S s⟩
    (ε.subtype_rep_ne_zero S s)
  injective := by
    let U := (Projectivization.Subspace.span (ε '' S)).submodule
    have hinjU : Function.Injective U.subtype := Submodule.injective_subtype U
    intro s₁ s₂ hEq
    have hmap := congrArg (Projectivization.map U.subtype hinjU) hEq
    simp only [Projectivization.map_mk, Submodule.coe_subtype, (ε _).mk_rep] at hmap
    exact Subtype.ext (ε.injective hmap)
  span_range := by
    let U := (Projectivization.Subspace.span (ε '' S)).submodule
    have hinjU : Function.Injective U.subtype := Submodule.injective_subtype U
    let f : S → ℙ D U := fun s ↦
      Projectivization.mk D ⟨(ε s.1).rep, ε.rep_mem_span_image S s⟩ (ε.subtype_rep_ne_zero S s)
    have hmap_f : ∀ s : S, Projectivization.map U.subtype hinjU (f s) = ε s.1 := fun s ↦ by
      simp only [f, Projectivization.map_mk, Submodule.coe_subtype, (ε s.1).mk_rep]
    apply Projectivization.Subspace.submodule.injective
    rw [Projectivization.Subspace.submodule.map_top, eq_top_iff]
    rintro ⟨w, hwU⟩ _
    have hEqProj : Projectivization.Subspace.map U.subtype hinjU
        (Projectivization.Subspace.span (Set.range f)) =
        Projectivization.Subspace.span (ε '' S) := by
      apply le_antisymm
      · rw [Projectivization.Subspace.map_le_iff_le_comap,
          Projectivization.Subspace.span_le_subspace_iff]
        rintro _ ⟨s, rfl⟩
        rw [SetLike.mem_coe, Projectivization.Subspace.mem_comap_iff, hmap_f s]
        exact Projectivization.Subspace.subset_span (ε '' S) ⟨s.1, s.2, rfl⟩
      · rw [Projectivization.Subspace.span_le_subspace_iff]
        rintro _ ⟨x, hxS, rfl⟩
        rw [SetLike.mem_coe, Projectivization.Subspace.mem_map_iff]
        exact ⟨f ⟨x, hxS⟩, Projectivization.Subspace.subset_span _ ⟨⟨x, hxS⟩, rfl⟩,
          hmap_f ⟨x, hxS⟩⟩
    have hmap_span :
        (Projectivization.Subspace.span (Set.range f)).submodule.map U.subtype = U := by
      have hc := congrArg Projectivization.Subspace.submodule hEqProj
      rwa [Projectivization.Subspace.submodule_map U.subtype hinjU] at hc
    have hw_map : w ∈ (Projectivization.Subspace.span (Set.range f)).submodule.map U.subtype := by
      rw [hmap_span]; exact hwU
    obtain ⟨u, hu, huEq⟩ := Submodule.mem_map.mp hw_map
    exact (Subtype.ext huEq : u = ⟨w, hwU⟩) ▸ hu
  map_line L hL := by
    let U := (Projectivization.Subspace.span (ε '' S)).submodule
    have hinjU : Function.Injective U.subtype := Submodule.injective_subtype U
    let f : S → ℙ D U := fun s ↦
      Projectivization.mk D ⟨(ε s.1).rep, ε.rep_mem_span_image S s⟩ (ε.subtype_rep_ne_zero S s)
    have hmap_f : ∀ s : S, Projectivization.map U.subtype hinjU (f s) = ε s.1 := fun s ↦ by
      simp only [f, Projectivization.map_mk, Submodule.coe_subtype, (ε s.1).mk_rep]
    obtain ⟨ℓ, hℓ, hℓS, rfl⟩ := (Γ.mem_subspaceGeometry_lines_iff).mp hL
    obtain ⟨p, hpℓ, q, hqℓ, hpq⟩ := Γ.two_le_line ℓ hℓ
    let sp : S := ⟨p, hℓS hpℓ⟩; let sq : S := ⟨q, hℓS hqℓ⟩
    have hf_ne : f sp ≠ f sq := fun h ↦
      hpq (ε.injective (by rw [← hmap_f sp, ← hmap_f sq, h]))
    have himg := ε.image_line_eq_joinLine hℓ hpℓ hqℓ hpq
    have hspan_pt : ∀ s : S, Projectivization.Subspace.map U.subtype hinjU
        (Projectivization.Subspace.span {f s}) = Projectivization.Subspace.span {ε s.1} :=
      fun s ↦ by
        apply Projectivization.Subspace.submodule.injective
        rw [Projectivization.Subspace.submodule_map,
          Projectivization.Subspace.submodule_span_singleton,
          Projectivization.Subspace.submodule_span_singleton, ← hmap_f s,
          Projectivization.map_mk, Projectivization.submodule_mk, Projectivization.submodule_mk,
          Submodule.map_span, Set.image_singleton, Submodule.coe_subtype]
    refine ⟨f sp, f sq, hf_ne, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨sr, hsr, rfl⟩
      have hrJ : ε sr.1 ∈ Projectivization.joinLine (ε p) (ε q) :=
        SetLike.mem_coe.mp (himg ▸ ⟨sr.1, hsr, rfl⟩)
      have hle_map : Projectivization.map U.subtype hinjU (f sr) ∈
          Projectivization.Subspace.map U.subtype hinjU
            (Projectivization.joinLine (f sp) (f sq)) := by
        rw [hmap_f sr, Projectivization.joinLine_eq_sup, Projectivization.Subspace.map_sup,
          hspan_pt sp, hspan_pt sq, ← Projectivization.joinLine_eq_sup]
        exact hrJ
      rw [Projectivization.Subspace.mem_map_iff] at hle_map
      obtain ⟨z, hzJ, hzEq⟩ := hle_map
      have hzf : z = f sr := Projectivization.map_injective U.subtype hinjU hzEq
      rw [hzf] at hzJ
      exact hzJ
    · intro z hz
      have hz_map : Projectivization.map U.subtype hinjU z ∈
          (Projectivization.joinLine (ε p) (ε q) : Set (ℙ D W)) := by
        have hsub : Projectivization.Subspace.map U.subtype hinjU
            (Projectivization.joinLine (f sp) (f sq)) ≤ Projectivization.joinLine (ε p) (ε q) := by
          rw [Projectivization.Subspace.map_le_iff_le_comap, Projectivization.joinLine_le_iff]
          exact ⟨by rw [Projectivization.Subspace.mem_comap_iff, hmap_f sp];
                    exact Projectivization.mem_joinLine_left _ _,
                 by rw [Projectivization.Subspace.mem_comap_iff, hmap_f sq];
                    exact Projectivization.mem_joinLine_right _ _⟩
        exact hsub ((Projectivization.Subspace.mem_map_iff U.subtype hinjU _).mpr ⟨z, hz, rfl⟩)
      obtain ⟨r, hrℓ, hεr⟩ : ∃ r ∈ ℓ, ε r = Projectivization.map U.subtype hinjU z := by
        rwa [← himg] at hz_map
      let sr : S := ⟨r, hℓS hrℓ⟩
      refine ⟨sr, hrℓ, Projectivization.map_injective U.subtype hinjU ?_⟩
      rw [hmap_f sr, hεr]

theorem restrictSubspace_apply (ε : ProjEmbedding Γ D W) (S : Set P)
    (hSub : Γ.IsSubspace S) (hNe : S.Nonempty)
    (hConn : ∀ x y : S, Relation.ReflTransGen (fun a b : S ↦ Γ.collinearGraph.Adj a.1 b.1) x y)
    (s : S) :
    ε.restrictSubspace S hSub hNe hConn s =
      Projectivization.mk D ⟨(ε s.1).rep, ε.rep_mem_span_image S s⟩
        (ε.subtype_rep_ne_zero S s) := rfl

@[simp]
theorem map_subtype_restrictSubspace (ε : ProjEmbedding Γ D W) (S : Set P)
    (hSub : Γ.IsSubspace S) (hNe : S.Nonempty)
    (hConn : ∀ x y : S, Relation.ReflTransGen (fun a b : S ↦ Γ.collinearGraph.Adj a.1 b.1) x y)
    (s : S) (hinj : Function.Injective
      (Projectivization.Subspace.span (ε '' S)).submodule.subtype :=
      Submodule.injective_subtype _) :
    Projectivization.map (Projectivization.Subspace.span (ε '' S)).submodule.subtype hinj
      (ε.restrictSubspace S hSub hNe hConn s) = ε s.1 := by
  simp only [restrictSubspace_apply, Projectivization.map_mk, Submodule.coe_subtype,
    (ε s.1).mk_rep]

/-- Compatibility of `ArisesFrom` with `restrictSubspace`: for a subspace `S` arising from `ε`
(`ε.SubspaceArisesFrom S`) and a subset `K ⊆ S` such that `Subtype.val ⁻¹' K` is a geometric
hyperplane of `Γ.subspaceGeometry S ...`, `Subtype.val ⁻¹' K` arises from `ε.restrictSubspace S ...`
iff `span (ε '' K)` has codimension `1` in `span (ε '' S)` and `K = ε ⁻¹' (span (ε '' K))`. -/
theorem restrictSubspace_arisesFrom_iff (ε : ProjEmbedding Γ D W) {S : Set P}
    (hSub : Γ.IsSubspace S) (hNe : S.Nonempty)
    (hConn : ∀ x y : S, Relation.ReflTransGen (fun a b : S ↦ Γ.collinearGraph.Adj a.1 b.1) x y)
    (hSA : ε.SubspaceArisesFrom S) {K : Set P} (hKS : K ⊆ S)
    (hGeom : (Γ.subspaceGeometry S hSub hNe hConn).IsGeometricHyperplane (Subtype.val ⁻¹' K)) :
    (ε.restrictSubspace S hSub hNe hConn).ArisesFrom (Subtype.val ⁻¹' K) ↔
      Module.finrank D
        ((Projectivization.Subspace.span (ε '' S)).submodule ⧸
          ((Projectivization.Subspace.span (ε '' K)).submodule.comap
            (Projectivization.Subspace.span (ε '' S)).submodule.subtype)) = 1 ∧
        K = ε ⁻¹' (Projectivization.Subspace.span (ε '' K) : Set (ℙ D W)) := by
  let U := (Projectivization.Subspace.span (ε '' S)).submodule
  have hinjU : Function.Injective U.subtype := Submodule.injective_subtype U
  let εS := ε.restrictSubspace S hSub hNe hConn
  have hspan_mono : Projectivization.Subspace.span (ε '' K) ≤
      Projectivization.Subspace.span (ε '' S) :=
    Projectivization.Subspace.span_le_subspace_iff.mpr
      ((Set.image_mono hKS).trans (Projectivization.Subspace.subset_span (ε '' S)))
  have hmap_span : Projectivization.Subspace.map U.subtype hinjU
      (Projectivization.Subspace.span (εS '' (Subtype.val ⁻¹' K))) =
      Projectivization.Subspace.span (ε '' K) := by
    apply le_antisymm
    · rw [Projectivization.Subspace.map_le_iff_le_comap,
        Projectivization.Subspace.span_le_subspace_iff]
      rintro _ ⟨s, hsK, rfl⟩
      rw [SetLike.mem_coe, Projectivization.Subspace.mem_comap_iff,
        ε.map_subtype_restrictSubspace S hSub hNe hConn s hinjU]
      exact Projectivization.Subspace.subset_span (ε '' K) ⟨s.1, hsK, rfl⟩
    · rw [Projectivization.Subspace.span_le_subspace_iff]
      rintro _ ⟨x, hxK, rfl⟩
      rw [SetLike.mem_coe, Projectivization.Subspace.mem_map_iff]
      exact ⟨εS ⟨x, hKS hxK⟩,
        Projectivization.Subspace.subset_span _ ⟨⟨x, hKS hxK⟩, hxK, rfl⟩,
        ε.map_subtype_restrictSubspace S hSub hNe hConn ⟨x, hKS hxK⟩ hinjU⟩
  have hsub_eq : (Projectivization.Subspace.span (εS '' (Subtype.val ⁻¹' K))).submodule =
      (Projectivization.Subspace.span (ε '' K)).submodule.comap U.subtype := by
    have hcongr := congrArg Projectivization.Subspace.submodule hmap_span
    rw [Projectivization.Subspace.submodule_map U.subtype hinjU] at hcongr
    rw [← hcongr]
    ext u
    simp only [Submodule.mem_comap, Submodule.mem_map, Submodule.coe_subtype, Subtype.coe_inj,
      exists_eq_right]
  rw [arisesFrom_def, isProjHyperplane_iff_finrank_quotient_eq_one, hsub_eq]
  refine ⟨fun ⟨_, h1, hpre⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, hpre⟩ ↦ ⟨hGeom, h1, ?_⟩⟩
  · ext p
    refine ⟨fun hp ↦ Projectivization.Subspace.subset_span (ε '' K) ⟨p, hp, rfl⟩, fun hp ↦ ?_⟩
    have hpS : p ∈ S := hSA.2.symm ▸ hspan_mono hp
    have hmem_res : εS ⟨p, hpS⟩ ∈ Projectivization.Subspace.span (εS '' (Subtype.val ⁻¹' K)) := by
      have hp_map : Projectivization.map U.subtype hinjU (εS ⟨p, hpS⟩) ∈
          Projectivization.Subspace.map U.subtype hinjU
            (Projectivization.Subspace.span (εS '' (Subtype.val ⁻¹' K))) := by
        rw [ε.map_subtype_restrictSubspace S hSub hNe hConn ⟨p, hpS⟩ hinjU, hmap_span]
        exact hp
      rw [Projectivization.Subspace.mem_map_iff] at hp_map
      obtain ⟨z, hz, hzEq⟩ := hp_map
      exact (Projectivization.map_injective U.subtype hinjU hzEq) ▸ hz
    exact show (⟨p, hpS⟩ : S) ∈ Subtype.val ⁻¹' K from hpre.symm ▸ hmem_res
  · ext s
    refine ⟨fun hs ↦ Projectivization.Subspace.subset_span _ ⟨s, hs, rfl⟩, fun hs ↦ ?_⟩
    have hp_in : ε s.1 ∈ Projectivization.Subspace.span (ε '' K) := by
      rw [← hmap_span, ← ε.map_subtype_restrictSubspace S hSub hNe hConn s hinjU,
        Projectivization.Subspace.mem_map_iff]
      exact ⟨εS s, hs, rfl⟩
    exact hpre.symm ▸ hp_in

end ProjEmbedding

/-- Restriction of a morphism `ϕ : EmbeddingHom ε₁ ε₂` to a connected nonempty subspace `S`
of `Γ`. -/
noncomputable def EmbeddingHom.restrictSubspace {P : Type u} {Γ : PointLineGeometry P}
    {D₁ : Type v} [DivisionRing D₁] {W₁ : Type w} [AddCommGroup W₁] [Module D₁ W₁]
    {D₂ : Type v'} [DivisionRing D₂] {W₂ : Type w'} [AddCommGroup W₂] [Module D₂ W₂]
    {ε₁ : ProjEmbedding Γ D₁ W₁} {ε₂ : ProjEmbedding Γ D₂ W₂}
    (ϕ : EmbeddingHom ε₁ ε₂) (S : Set P) (hSub : Γ.IsSubspace S) (hNe : S.Nonempty)
    (hConn : ∀ x y : S, Relation.ReflTransGen (fun a b : S ↦ Γ.collinearGraph.Adj a.1 b.1) x y) :
    EmbeddingHom (ε₁.restrictSubspace S hSub hNe hConn)
      (ε₂.restrictSubspace S hSub hNe hConn) := by
  choose σ f hker hf using ϕ.exists_semilinear
  let U₁ := (Projectivization.Subspace.span (ε₁ '' S)).submodule
  let U₂ := (Projectivization.Subspace.span (ε₂ '' S)).submodule
  have hfU : ∀ u : U₁, f u.1 ∈ U₂ := by
    rintro ⟨w, hw⟩
    have hw_span : w ∈ Submodule.span D₁ (Projectivization.rep '' (ε₁ '' S)) := by
      rwa [← Projectivization.Subspace.submodule_span_eq_span_rep]
    change f w ∈ U₂
    clear hw
    induction hw_span using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
      obtain ⟨hfv, hmk⟩ := EmbeddingHom.lift_mk_rep_eq ϕ hker hf x
      exact (Projectivization.Subspace.mem_submodule_iff _ hfv).mpr
        (hmk ▸ Projectivization.Subspace.subset_span (ε₂ '' S) ⟨x, hxS, rfl⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
    | smul c _ _ ihx => rw [f.map_smulₛₗ]; exact Submodule.smul_mem _ (σ c) ihx
  let fS : U₁ →ₛₗ[σ.toRingHom] U₂ :=
    { toFun := fun u ↦ ⟨f u.1, hfU u⟩
      map_add' := fun u v ↦ Subtype.ext (map_add f u.1 v.1)
      map_smul' := fun r u ↦ Subtype.ext (f.map_smulₛₗ r u.1) }
  refine { __ := ProjSpaceHom.ofSemilinear σ fS, map_point := fun s ↦ ?_ }
  obtain ⟨hfv, hmk₂⟩ := EmbeddingHom.lift_mk_rep_eq ϕ hker hf s.1
  let u₁ : U₁ := ⟨(ε₁ s.1).rep, ε₁.rep_mem_span_image S s⟩
  have hu₁0 : u₁ ≠ 0 := ε₁.subtype_rep_ne_zero S s
  have hfSu : fS u₁ ≠ 0 := fun h0 ↦ hfv (congrArg Subtype.val h0)
  have hres₁ : ε₁.restrictSubspace S hSub hNe hConn s = Projectivization.mk D₁ u₁ hu₁0 := rfl
  have hxS : Projectivization.mk D₁ u₁ hu₁0 ∉ (ProjSpaceHom.ofSemilinear σ fS).ker := by
    rw [ProjSpaceHom.ker_ofSemilinear,
      Submodule.mk_mem_projectivization_iff (LinearMap.ker fS) hu₁0]
    exact hfSu
  refine ⟨hres₁ ▸ hxS, ?_⟩
  rw [show (⟨ε₁.restrictSubspace S hSub hNe hConn s, hres₁ ▸ hxS⟩ :
        {z // z ∉ (ProjSpaceHom.ofSemilinear σ fS).ker}) =
      ⟨Projectivization.mk D₁ u₁ hu₁0, hxS⟩ from Subtype.ext hres₁,
    ProjSpaceHom.ofSemilinear_mk σ fS hu₁0 hfSu hxS]
  apply Projectivization.map_injective U₂.subtype (Submodule.injective_subtype U₂)
  rw [Projectivization.map_mk, ε₂.map_subtype_restrictSubspace S hSub hNe hConn s]
  exact hmk₂

theorem Covers.restrictSubspace {P : Type u} {Γ : PointLineGeometry P}
    {D₁ : Type v} [DivisionRing D₁] {W₁ : Type w} [AddCommGroup W₁] [Module D₁ W₁]
    {D₂ : Type v'} [DivisionRing D₂] {W₂ : Type w'} [AddCommGroup W₂] [Module D₂ W₂]
    {ε₁ : ProjEmbedding Γ D₁ W₁} {ε₂ : ProjEmbedding Γ D₂ W₂}
    (hcov : Covers ε₁ ε₂) (S : Set P) (hSub : Γ.IsSubspace S) (hNe : S.Nonempty)
    (hConn : ∀ x y : S, Relation.ReflTransGen (fun a b : S ↦ Γ.collinearGraph.Adj a.1 b.1) x y) :
    Covers (ε₁.restrictSubspace S hSub hNe hConn) (ε₂.restrictSubspace S hSub hNe hConn) :=
  let ⟨ϕ⟩ := hcov; ⟨ϕ.restrictSubspace S hSub hNe hConn⟩

end Papers.arxiv_2306_17079
