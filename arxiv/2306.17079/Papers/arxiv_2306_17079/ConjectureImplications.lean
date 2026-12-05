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

public import Papers.arxiv_2306_17079.UniversalEmbeddings
public import Papers.arxiv_2306_17079.QuotientEmbeddings

import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Logic.Small.Basic

/-!
# Universe Independence of Universality and Conjecture Implications

This file formalizes the remaining implication of Section 6 (`main.tex`, line 666) together with
the universe-independence bridges for Antonio Pasini, *Embeddings and hyperplanes of the Lie
incidence geometry $A_{n,\{1,n\}}(\mathbb{F})$* (`arXiv:2306.17079v1`), under standard Lean
axioms:

1. **Universe independence of projective universality and classification**: any projective embedding
   `ε' : ProjEmbedding Γ D' W'` over arbitrary division-ring and module universes `v', w'`
   of a nontrivial connected point-line geometry `Γ` on `P : Type u` is isomorphic to an embedding
   over some division ring `D₀ : Type u` and module `W₀ : Type u`, and conversely every embedding
   lifts across `ULift` to `Type (max v v')` and `Type (max w w')`. Consequently:
   - `IsRelativelyUniversal` implies `IsRelativelyUniversalUniv.{u, v, w, v', w'}` for all
     `v', w'`, and is equivalent to `IsRelativelyUniversalUniv.{u, v, w, max u v', max u w'}`.
   - `IsAbsolutelyUniversal` implies `IsAbsolutelyUniversalUniv.{u, v, w, v', w'}` for all
     `v', w'`, and is equivalent to `IsAbsolutelyUniversalUniv.{u, v, w, max u v', max u w'}`.
   - `NaturalEmbeddingAbsolutelyUniversalConjecture`,
     `UnifiedEmbeddingRelativelyUniversalConjecture`, and
     `PolarizedEmbeddingsClassificationConjecture` satisfy corresponding arbitrary-universe
     implications and `Type (max u v)` / `Type (max u w)` equivalences.
2. **Conjecture 6.3 implies Conjecture 1.4** (`main.tex`, line 666): since polarity is preserved
   when taking covers (`Covers.isPolarized`) and no distinct unified embeddings cover one another
   (`not_covers_unifiedEmbedding_of_ne`), `PolarizedEmbeddingsClassificationConjecture n hn F`
   implies `UnifiedEmbeddingRelativelyUniversalConjecture n hn F` (both in `Type u` and across
   arbitrary division-ring and module universes `v', w'`).

## Main declarations

* `Papers.arxiv_2306_17079.ProjEmbedding.mapSemilinear`: transport of a projective embedding
  along a semilinear equivalence `(σ, e)`.
* `Papers.arxiv_2306_17079.exists_embeddingIso_type_u`: universe-shrinking theorem showing every
  projective embedding of a nontrivial geometry on `P : Type u` is isomorphic to one in `Type u`.
* `Papers.arxiv_2306_17079.ProjEmbedding.isRelativelyUniversalUniv_max_iff`,
  `Papers.arxiv_2306_17079.ProjEmbedding.isAbsolutelyUniversalUniv_max_iff`,
  `Papers.arxiv_2306_17079.polarizedEmbeddingsClassificationConjecture_iff_max`: universe
  equivalence theorems for relative/absolute universality and Conjecture 6.3.
* `Papers.arxiv_2306_17079.unifiedRelUnivConjecture_of_polarized`,
  `Papers.arxiv_2306_17079.isRelUnivUniv_unified_of_polarized`:
  explicit deduction of Conjecture 1.4 from Conjecture 6.3.
* `Papers.arxiv_2306_17079.exists_polarized_not_embeddingIso_unified_zmod3`: concrete check on
  `(2, ZMod 3)` showing `ε_{nat}/[I]` is polarized yet not isomorphic to any `unifiedEmbedding`.

## Source correspondence

* Section 6, line 666 (Conjecture 6.3 implies Conjecture 1.4):
  `unifiedRelUnivConjecture_of_polarized`,
  `isRelUnivUniv_unified_of_polarized`.
-/

public section

namespace Papers.arxiv_2306_17079

open scoped LinearAlgebra.Projectivization

universe u v w v' w'

/-! ### Semilinear transport and universe-shrinking of projective embeddings -/

section SemilinearTransport

variable {P : Type u} {Γ : PointLineGeometry P}
variable {D₁ : Type v} [DivisionRing D₁] {W₁ : Type w} [AddCommGroup W₁] [Module D₁ W₁]
variable {D₂ : Type v'} [DivisionRing D₂] {W₂ : Type w'} [AddCommGroup W₂] [Module D₂ W₂]

private def semilinearMapOfAddEquiv (σ : D₁ ≃+* D₂) (e : W₁ ≃+ W₂)
    (he : ∀ (c : D₁) (w : W₁), e (c • w) = σ c • e w) : W₁ →ₛₗ[σ.toRingHom] W₂ where
  toFun := e
  map_add' := e.map_add
  map_smul' c w := he c w

private def semilinearMapInvOfAddEquiv (σ : D₁ ≃+* D₂) (e : W₁ ≃+ W₂)
    (he : ∀ (c : D₁) (w : W₁), e (c • w) = σ c • e w) : W₂ →ₛₗ[σ.symm.toRingHom] W₁ where
  toFun := e.symm
  map_add' := e.symm.map_add
  map_smul' c w := e.injective <| by
    change e (e.symm (c • w)) = e (σ.symm c • e.symm w)
    rw [e.apply_symm_apply, he, e.apply_symm_apply, σ.apply_symm_apply]

private lemma semilinearMapOfAddEquiv_ne_zero (σ : D₁ ≃+* D₂) (e : W₁ ≃+ W₂)
    (he : ∀ (c : D₁) (w : W₁), e (c • w) = σ c • e w) {v : W₁} (hv : v ≠ 0) :
    semilinearMapOfAddEquiv σ e he v ≠ 0 :=
  fun h0 ↦ hv (e.injective (h0.trans e.map_zero.symm))

/-- Transport of a projective embedding `ε : ProjEmbedding Γ D₁ W₁` along a semilinear bijection
`(σ : D₁ ≃+* D₂, e : W₁ ≃+ W₂)`. -/
noncomputable def ProjEmbedding.mapSemilinear (ε : ProjEmbedding Γ D₁ W₁)
    (σ : D₁ ≃+* D₂) (e : W₁ ≃+ W₂)
    (he : ∀ (c : D₁) (w : W₁), e (c • w) = σ c • e w) :
    ProjEmbedding Γ D₂ W₂ where
  toFun p := Projectivization.mk D₂ (semilinearMapOfAddEquiv σ e he (ε p).rep)
    (semilinearMapOfAddEquiv_ne_zero σ e he (ε p).rep_ne_zero)
  injective := fun p q hpq ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' D₂ _ _ _ _).mp hpq
    apply ε.injective
    rw [← (ε p).mk_rep, ← (ε q).mk_rep]
    refine (Projectivization.mk_eq_mk_iff' D₁ _ _ (ε p).rep_ne_zero (ε q).rep_ne_zero).mpr
      ⟨σ.symm c, e.injective ?_⟩
    rw [he, σ.apply_symm_apply]
    exact hc
  span_range := by
    let f := semilinearMapOfAddEquiv σ e he
    let fInv := semilinearMapInvOfAddEquiv σ e he
    let S := (Projectivization.Subspace.span (Set.range fun p : P ↦
      Projectivization.mk D₂ (f (ε p).rep)
        (semilinearMapOfAddEquiv_ne_zero σ e he (ε p).rep_ne_zero))).submodule
    apply Projectivization.Subspace.submodule.injective
    rw [Projectivization.Subspace.submodule.map_top, eq_top_iff]
    intro w _
    have hpre : fInv w ∈ Submodule.span D₁ (Set.range fun p : P ↦ (ε p).rep) := by
      rw [ε.span_rep_range_eq_top]; trivial
    have hmap : ∀ u ∈ Submodule.span D₁ (Set.range fun p : P ↦ (ε p).rep), f u ∈ S := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem _ hx =>
        rcases hx with ⟨p, rfl⟩
        exact (Projectivization.Subspace.mem_submodule_iff _
          (semilinearMapOfAddEquiv_ne_zero σ e he (ε p).rep_ne_zero)).mpr
          (Projectivization.Subspace.subset_span _ ⟨p, rfl⟩)
      | zero => rw [map_zero]; exact S.zero_mem
      | add _ _ _ _ ihx ihy => rw [map_add]; exact S.add_mem ihx ihy
      | smul c _ _ ihx => rw [f.map_smulₛₗ]; exact S.smul_mem (σ c) ihx
    have hfw : f (fInv w) = w := e.apply_symm_apply w
    exact hfw ▸ hmap (fInv w) hpre
  map_line ℓ hℓ := by
    let f := semilinearMapOfAddEquiv σ e he
    let ι : P → ℙ D₂ W₂ := fun p ↦
      Projectivization.mk D₂ (f (ε p).rep)
        (semilinearMapOfAddEquiv_ne_zero σ e he (ε p).rep_ne_zero)
    have hι_inj : Function.Injective ι := fun p q hpq ↦ by
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' D₂ _ _ _ _).mp hpq
      apply ε.injective
      rw [← (ε p).mk_rep, ← (ε q).mk_rep]
      refine (Projectivization.mk_eq_mk_iff' D₁ _ _ (ε p).rep_ne_zero (ε q).rep_ne_zero).mpr
        ⟨σ.symm c, e.injective ?_⟩
      rw [he, σ.apply_symm_apply]
      exact hc
    obtain ⟨p, hp, q, hq, hpq⟩ := Γ.two_le_line ℓ hℓ
    have himg := ε.image_line_eq_joinLine hℓ hp hq hpq
    refine ⟨ι p, ι q, hι_inj.ne hpq, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨r, hrℓ, rfl⟩
      have hrJ : ε r ∈ Projectivization.joinLine (ε p) (ε q) :=
        SetLike.mem_coe.mp (himg ▸ ⟨r, hrℓ, rfl⟩)
      rw [SetLike.mem_coe, ← Projectivization.Subspace.mem_submodule_iff _
          (semilinearMapOfAddEquiv_ne_zero σ e he (ε r).rep_ne_zero),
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
      rw [← hsum, map_add, f.map_smulₛₗ, f.map_smulₛₗ]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.smul_mem _ (σ.toRingHom a)
          (Submodule.mem_span_singleton_self _)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ (σ.toRingHom b)
          (Submodule.mem_span_singleton_self _)))
    · intro z hz
      induction z using Projectivization.ind with | h w hw =>
      rw [SetLike.mem_coe, ← Projectivization.Subspace.mem_submodule_iff _ hw,
        Projectivization.submodule_joinLine, Projectivization.submodule_mk,
        Projectivization.submodule_mk] at hz
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
      let v : W₁ := σ.symm a • (ε p).rep + σ.symm b • (ε q).rep
      have hfv : f v = a • f (ε p).rep + b • f (ε q).rep := by
        simp only [v, map_add, f.map_smulₛₗ]
        change σ (σ.symm a) • f (ε p).rep + σ (σ.symm b) • f (ε q).rep = _
        rw [σ.apply_symm_apply, σ.apply_symm_apply]
      have hv0 : v ≠ 0 := fun h0 ↦ hw (by rw [← hfv, h0, map_zero])
      have hvJ : Projectivization.mk D₁ v hv0 ∈
          (Projectivization.joinLine (ε p) (ε q) : Set (ℙ D₁ W₁)) := by
        rw [SetLike.mem_coe, ← Projectivization.Subspace.mem_submodule_iff _ hv0,
          Projectivization.submodule_joinLine, Projectivization.submodule_eq (ε p),
          Projectivization.submodule_eq (ε q)]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      obtain ⟨r, hrℓ, hεr⟩ : ∃ r ∈ ℓ, ε r = Projectivization.mk D₁ v hv0 := by
        rwa [← himg] at hvJ
      refine ⟨r, hrℓ, ?_⟩
      have hmk_eq : Projectivization.mk D₁ (ε r).rep (ε r).rep_ne_zero =
          Projectivization.mk D₁ v hv0 := ((ε r).mk_rep).trans hεr
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' D₁ _ _ (ε r).rep_ne_zero hv0).mp hmk_eq
      refine (Projectivization.mk_eq_mk_iff' D₂ _ _ _ hw).mpr ⟨σ c, ?_⟩
      rw [← hfv]
      change σ.toRingHom c • f v = f (ε r).rep
      rw [← f.map_smulₛₗ, hc]

@[simp]
theorem ProjEmbedding.mapSemilinear_apply (ε : ProjEmbedding Γ D₁ W₁)
    (σ : D₁ ≃+* D₂) (e : W₁ ≃+ W₂)
    (he : ∀ (c : D₁) (w : W₁), e (c • w) = σ c • e w) (p : P) :
    ε.mapSemilinear σ e he p =
      Projectivization.mk D₂ (e (ε p).rep) (fun h0 ↦
        (ε p).rep_ne_zero (e.injective (h0.trans e.map_zero.symm))) := by
  unfold ProjEmbedding.mapSemilinear; rfl

/-- Any projective embedding is isomorphic to its semilinear transport `ε.mapSemilinear σ e he`. -/
theorem embeddingIso_mapSemilinear (ε : ProjEmbedding Γ D₁ W₁)
    (σ : D₁ ≃+* D₂) (e : W₁ ≃+ W₂)
    (he : ∀ (c : D₁) (w : W₁), e (c • w) = σ c • e w) :
    EmbeddingIso ε (ε.mapSemilinear σ e he) := by
  let f := semilinearMapOfAddEquiv σ e he
  let ϕ₀ := ProjSpaceHom.ofSemilinear σ f
  have hker : ϕ₀.ker = ⊥ := by
    rw [ProjSpaceHom.ker_ofSemilinear, LinearMap.ker_eq_bot.mpr (by
      intro u v huv; exact e.injective huv), Submodule.projectivization.map_bot]
  refine ⟨{ __ := ϕ₀, map_point := fun p ↦ ?_ }, hker⟩
  have hp : ε p ∉ ϕ₀.ker := by
    rw [hker, ← SetLike.mem_coe, Projectivization.Subspace.bot_coe]; exact Set.notMem_empty _
  have hfv : f (ε p).rep ≠ 0 := semilinearMapOfAddEquiv_ne_zero σ e he (ε p).rep_ne_zero
  have hx : Projectivization.mk D₁ (ε p).rep (ε p).rep_ne_zero ∉ ϕ₀.ker :=
    (ε p).mk_rep.symm ▸ hp
  refine ⟨hp, ?_⟩
  rw [show (⟨ε p, hp⟩ : {x // x ∉ ϕ₀.ker}) =
      ⟨Projectivization.mk D₁ (ε p).rep (ε p).rep_ne_zero, hx⟩ from Subtype.ext (ε p).mk_rep.symm,
    ProjSpaceHom.ofSemilinear_mk σ f (ε p).rep_ne_zero hfv hx, ε.mapSemilinear_apply]
  rfl

end SemilinearTransport

section UniverseShrinking

private lemma small_divisionRing_of_projEmbedding {P : Type u} [Nontrivial P]
    {Γ : PointLineGeometry P} {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W]
    [Module D W] (ε : ProjEmbedding Γ D W) : Small.{u} D := by
  classical
  obtain ⟨p₀⟩ := Γ.nonempty_points
  obtain ⟨ℓ, hℓ, _⟩ := Γ.exists_line_mem p₀
  obtain ⟨a, haℓ, b, hbℓ, hab⟩ := Γ.two_le_line ℓ hℓ
  have himg := ε.image_line_eq_joinLine hℓ haℓ hbℓ hab
  have hsum_ne : ∀ t : D, (ε a).rep + t • (ε b).rep ≠ 0 := fun t h0 ↦ by
    have ht0 : t ≠ 0 := by
      rintro rfl; simp only [zero_smul, add_zero] at h0; exact (ε a).rep_ne_zero h0
    apply ε.injective.ne hab
    rw [← (ε a).mk_rep, ← (ε b).mk_rep]
    exact (Projectivization.mk_eq_mk_iff' D _ _ (ε a).rep_ne_zero (ε b).rep_ne_zero).mpr
      ⟨-t, by rw [neg_smul, ← eq_neg_iff_add_eq_zero.mpr h0]⟩
  have hex :
      ∀ t : D, ∃ q : P, ε q = Projectivization.mk D ((ε a).rep + t • (ε b).rep) (hsum_ne t) :=
    fun t ↦ by
    have hmem : Projectivization.mk D ((ε a).rep + t • (ε b).rep) (hsum_ne t) ∈
        (Projectivization.joinLine (ε a) (ε b) : Set (ℙ D W)) := by
      rw [SetLike.mem_coe, ← Projectivization.Subspace.mem_submodule_iff _ (hsum_ne t),
        Projectivization.submodule_joinLine, Projectivization.submodule_eq (ε a),
        Projectivization.submodule_eq (ε b)]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_right (Submodule.smul_mem _ t (Submodule.mem_span_singleton_self _)))
    obtain ⟨q, _, hq⟩ : ∃ q ∈ ℓ, ε q = _ := by rwa [← himg] at hmem
    exact ⟨q, hq⟩
  choose g hg using hex
  have hginj : Function.Injective g := fun t₁ t₂ hEq ↦ by
    have hmk : Projectivization.mk D ((ε a).rep + t₁ • (ε b).rep) (hsum_ne t₁) =
        Projectivization.mk D ((ε a).rep + t₂ • (ε b).rep) (hsum_ne t₂) :=
      (hg t₁).symm.trans (congrArg ε hEq |>.trans (hg t₂))
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' D _ _ (hsum_ne t₁) (hsum_ne t₂)).mp hmk
    have hc1 : c = 1 := by
      by_contra hcne
      apply ε.injective.ne hab
      rw [← (ε a).mk_rep, ← (ε b).mk_rep]
      have hcomb : (c - 1) • (ε a).rep = (t₁ - c * t₂) • (ε b).rep := by
        have h1 : c • (ε a).rep + (c * t₂) • (ε b).rep = (ε a).rep + t₁ • (ε b).rep := by
          simpa [smul_add, smul_smul] using hc
        calc (c - 1) • (ε a).rep = c • (ε a).rep - (ε a).rep := by rw [sub_smul, one_smul]
          _ = t₁ • (ε b).rep - (c * t₂) • (ε b).rep := by
              rw [eq_sub_of_add_eq h1]; abel
          _ = (t₁ - c * t₂) • (ε b).rep := by rw [sub_smul]
      have hinv := congrArg ((c - 1)⁻¹ • ·) hcomb
      rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hcne), one_smul, smul_smul] at hinv
      exact (Projectivization.mk_eq_mk_iff' D _ _ (ε a).rep_ne_zero (ε b).rep_ne_zero).mpr
        ⟨_, hinv.symm⟩
    subst hc1
    rw [one_smul] at hc
    have hsm : t₂ • (ε b).rep = t₁ • (ε b).rep := add_left_cancel hc
    exact (smul_left_injective D (ε b).rep_ne_zero hsm).symm
  exact small_of_injective hginj

private lemma exists_embeddingIso_of_ringEquiv {P : Type u} {Γ : PointLineGeometry P}
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    {D₀ : Type u} [DivisionRing D₀] (σ : D ≃+* D₀) (ε : ProjEmbedding Γ D W) :
    ∃ (W₀ : Type u) (_ : AddCommGroup W₀) (_ : Module D₀ W₀)
      (ε₀ : ProjEmbedding Γ D₀ W₀), EmbeddingIso ε ε₀ := by
  obtain ⟨κ, a, _, hspan, hli⟩ := exists_linearIndependent' D (fun p : P ↦ (ε p).rep)
  have hspan_top : Submodule.span D (Set.range ((fun p : P ↦ (ε p).rep) ∘ a)) = ⊤ := by
    rw [hspan, ε.span_rep_range_eq_top]
  let b : Module.Basis κ D W := Module.Basis.mk hli (le_of_eq hspan_top.symm)
  let W₀ : Type u := κ →₀ D₀
  let eW : W ≃+ W₀ :=
    b.repr.toAddEquiv.trans (Finsupp.mapRange.addEquiv σ.toAddEquiv)
  have heW : ∀ (c : D) (w : W), eW (c • w) = σ c • eW w := fun c w ↦ by
    ext i
    calc (eW (c • w)) i = σ (b.repr (c • w) i) := rfl
      _ = σ (c * b.repr w i) := by rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      _ = (σ c • eW w) i := by rw [map_mul]; rfl
  exact ⟨W₀, inferInstance, inferInstance, ε.mapSemilinear σ eW heW,
    embeddingIso_mapSemilinear ε σ eW heW⟩

private lemma exists_embeddingIso_of_small_divisionRing {P : Type u} {Γ : PointLineGeometry P}
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    [Small.{u} D] (ε : ProjEmbedding Γ D W) :
    ∃ (D₀ : Type u) (_ : DivisionRing D₀) (W₀ : Type u) (_ : AddCommGroup W₀) (_ : Module D₀ W₀)
      (ε₀ : ProjEmbedding Γ D₀ W₀), EmbeddingIso ε ε₀ := by
  let D₀ : Type u := Shrink.{u} D
  let e : D₀ ≃ D := (equivShrink D).symm
  let instDiv : DivisionRing D₀ := e.divisionRing
  let σ : D₀ ≃+* D :=
    { toEquiv := e
      map_mul' := fun x y ↦ e.apply_symm_apply (e x * e y)
      map_add' := fun x y ↦ e.apply_symm_apply (e x + e y) }
  obtain ⟨W₀, instAdd, instMod, ε₀, hiso⟩ :=
    @exists_embeddingIso_of_ringEquiv P Γ D _ W _ _ D₀ instDiv σ.symm ε
  exact ⟨D₀, instDiv, W₀, instAdd, instMod, ε₀, hiso⟩

/-- Universe-shrinking theorem: every projective embedding `ε' : ProjEmbedding Γ D' W'` of a
nontrivial connected point-line geometry `Γ` on `P : Type u` is isomorphic to a projective
embedding `ε₀ : ProjEmbedding Γ D₀ W₀` with both `D₀ : Type u` and `W₀ : Type u`. -/
theorem exists_embeddingIso_type_u {P : Type u} [Nontrivial P] {Γ : PointLineGeometry P}
    {D' : Type v'} [DivisionRing D'] {W' : Type w'} [AddCommGroup W'] [Module D' W']
    (ε' : ProjEmbedding Γ D' W') :
    ∃ (D₀ : Type u) (_ : DivisionRing D₀) (W₀ : Type u) (_ : AddCommGroup W₀) (_ : Module D₀ W₀)
      (ε₀ : ProjEmbedding Γ D₀ W₀), EmbeddingIso ε' ε₀ := by
  have : Small.{u} D' := small_divisionRing_of_projEmbedding ε'
  exact exists_embeddingIso_of_small_divisionRing ε'

private structure LiftCarrier (α : Type v) : Type (max v v') where
  down : α

private def liftCarrierEquiv (α : Type v) : LiftCarrier.{v, v'} α ≃ α where
  toFun := LiftCarrier.down
  invFun := LiftCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl

private lemma exists_embeddingIso_of_addEquiv_ulift {P : Type u} {Γ : PointLineGeometry P}
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    {D' : Type v'} [DivisionRing D'] (σ : D ≃+* D') (ε : ProjEmbedding Γ D W)
    [Module D' (ULift.{w', w} W)]
    (he : ∀ (c : D) (w : W), ULift.up.{w', w} (c • w) = σ c • ULift.up.{w', w} w) :
    ∃ (W' : Type (max w w')) (_ : AddCommGroup W') (_ : Module D' W')
      (ε' : ProjEmbedding Γ D' W'), EmbeddingIso ε ε' :=
  let eW : W ≃+ ULift.{w', w} W := ⟨Equiv.ulift.symm, fun _ _ ↦ rfl⟩
  ⟨ULift.{w', w} W, inferInstance, inferInstance,
    ε.mapSemilinear σ eW he, embeddingIso_mapSemilinear ε σ eW he⟩

private lemma exists_embeddingIso_of_liftCarrier {P : Type u} {Γ : PointLineGeometry P}
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    (ε : ProjEmbedding Γ D W) [DivisionRing (LiftCarrier.{v, v'} D)]
    (σ : D ≃+* LiftCarrier.{v, v'} D) :
    ∃ (D' : Type (max v v')) (_ : DivisionRing D')
      (W' : Type (max w w')) (_ : AddCommGroup W') (_ : Module D' W')
      (ε' : ProjEmbedding Γ D' W'), EmbeddingIso ε ε' := by
  let instMod : Module (LiftCarrier.{v, v'} D) (ULift.{w', w} W) :=
    Module.compHom (ULift.{w', w} W) σ.symm.toRingHom
  obtain ⟨W', instAdd, instMod', ε', hiso⟩ :=
    @exists_embeddingIso_of_addEquiv_ulift P Γ D _ W _ _ (LiftCarrier.{v, v'} D) _ σ ε
      instMod fun c w ↦ by
        change ULift.up (c • w) = ULift.up (σ.symm (σ c) • w)
        rw [σ.symm_apply_apply]
  exact ⟨LiftCarrier.{v, v'} D, inferInstance, W', instAdd, instMod', ε', hiso⟩

/-- Every projective embedding `ε : ProjEmbedding Γ D W` is isomorphic to a projective embedding
over lifted universes `Type (max v v')` and `Type (max w w')`. -/
theorem exists_embeddingIso_ulift {P : Type u} {Γ : PointLineGeometry P}
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    (ε : ProjEmbedding Γ D W) :
    ∃ (D' : Type (max v v')) (_ : DivisionRing D')
      (W' : Type (max w w')) (_ : AddCommGroup W') (_ : Module D' W')
      (ε' : ProjEmbedding Γ D' W'), EmbeddingIso ε ε' := by
  let eD : LiftCarrier.{v, v'} D ≃ D := liftCarrierEquiv D
  let instDiv : DivisionRing (LiftCarrier.{v, v'} D) := eD.divisionRing
  let σ : D ≃+* LiftCarrier.{v, v'} D :=
    { toEquiv := eD.symm
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact @exists_embeddingIso_of_liftCarrier P Γ D _ W _ _ ε instDiv σ

end UniverseShrinking

/-! ### Universe-independence equivalences for universality and Conjecture 6.3 -/

section UniverseEquivalences

theorem ProjEmbedding.isRelativelyUniversalUniv_of_small
    {P : Type u} {Γ : PointLineGeometry P}
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    [Small.{u} D] (ε : ProjEmbedding Γ D W)
    (h : ε.IsRelativelyUniversal) :
    ε.IsRelativelyUniversalUniv.{u, v, w, v', w'} := by
  intro D' _ W' _ _ ε' ϕ
  obtain ⟨σ, _, _, _⟩ := ϕ.exists_semilinear
  have : Small.{u} D' := small_of_injective σ.injective
  obtain ⟨D₀, _, W₀, _, _, ε₀, hiso⟩ := exists_embeddingIso_of_small_divisionRing ε'
  obtain ⟨ψ, _⟩ := hiso.symm
  have hcomp : (ϕ.comp ψ).ker = ⊥ := h ε₀ (ϕ.comp ψ)
  rw [← SetLike.coe_set_eq, Projectivization.Subspace.bot_coe, Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨y, hy⟩ := ψ.surjective_toPartialFun x
  have hy_mem : y.1 ∈ (ϕ.comp ψ).ker :=
    (ProjSpaceHom.mem_comp_ker_iff ϕ.toProjSpaceHom ψ.toProjSpaceHom).mpr fun hy' ↦ by
      rw [show (⟨y.1, hy'⟩ : {z // z ∉ ψ.ker}) = y from Subtype.ext rfl, hy]; exact hx
  rw [hcomp, ← SetLike.mem_coe, Projectivization.Subspace.bot_coe] at hy_mem
  exact hy_mem

theorem ProjEmbedding.isRelativelyUniversalUniv_max_iff_of_small
    {P : Type u} {Γ : PointLineGeometry P}
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    [Small.{u} D] (ε : ProjEmbedding Γ D W) :
    ε.IsRelativelyUniversalUniv.{u, v, w, max u v', max u w'} ↔ ε.IsRelativelyUniversal := by
  constructor
  · intro h D' _ W' _ _ ε' ϕ
    obtain ⟨D'', _, W'', _, _, ε'', hiso⟩ := exists_embeddingIso_ulift.{u, u, u, v', w'} ε'
    obtain ⟨χ, _⟩ := hiso.symm
    have hcomp : (ϕ.comp χ).ker = ⊥ := h ε'' (ϕ.comp χ)
    rw [← SetLike.coe_set_eq, Projectivization.Subspace.bot_coe, Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨y, hy⟩ := χ.surjective_toPartialFun x
    have hy_mem : y.1 ∈ (ϕ.comp χ).ker :=
      (ProjSpaceHom.mem_comp_ker_iff ϕ.toProjSpaceHom χ.toProjSpaceHom).mpr fun hy' ↦ by
        rw [show (⟨y.1, hy'⟩ : {z // z ∉ χ.ker}) = y from Subtype.ext rfl, hy]; exact hx
    rw [hcomp, ← SetLike.mem_coe, Projectivization.Subspace.bot_coe] at hy_mem
    exact hy_mem
  · exact ε.isRelativelyUniversalUniv_of_small

/-- On any nontrivial connected point-line geometry `Γ` on `P : Type u`, relative universality in
`Type u` (`IsRelativelyUniversal`) implies `IsRelativelyUniversalUniv` for all `v', w'`. -/
theorem ProjEmbedding.IsRelativelyUniversal.isRelativelyUniversalUniv
    {P : Type u} [Nontrivial P] {Γ : PointLineGeometry P}
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    {ε : ProjEmbedding Γ D W} (h : ε.IsRelativelyUniversal) :
    ε.IsRelativelyUniversalUniv.{u, v, w, v', w'} := by
  have : Small.{u} D := small_divisionRing_of_projEmbedding ε
  exact ε.isRelativelyUniversalUniv_of_small h

/-- On any nontrivial connected point-line geometry `Γ` on `P : Type u`, relative universality in
`Type u` (`IsRelativelyUniversal`) is equivalent to relative universality across lifted universes
`Type (max u v')` and `Type (max u w')`. -/
theorem ProjEmbedding.isRelativelyUniversalUniv_max_iff
    {P : Type u} [Nontrivial P] {Γ : PointLineGeometry P}
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    (ε : ProjEmbedding Γ D W) :
    ε.IsRelativelyUniversalUniv.{u, v, w, max u v', max u w'} ↔ ε.IsRelativelyUniversal := by
  have : Small.{u} D := small_divisionRing_of_projEmbedding ε
  exact ε.isRelativelyUniversalUniv_max_iff_of_small

/-- Arbitrary-universe form of absolute universality for `ε : ProjEmbedding Γ D W`. -/
def ProjEmbedding.IsAbsolutelyUniversalUniv {P : Type u} {Γ : PointLineGeometry P}
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    (ε : ProjEmbedding Γ D W) : Prop :=
  ∀ ⦃D' : Type v'⦄ [DivisionRing D'] ⦃W' : Type w'⦄ [AddCommGroup W'] [Module D' W']
    (ε' : ProjEmbedding Γ D' W'), Covers ε ε'

/-- On any nontrivial connected point-line geometry `Γ` on `P : Type u`, absolute universality in
`Type u` (`IsAbsolutelyUniversal`) implies `IsAbsolutelyUniversalUniv` for all `v', w'`. -/
theorem ProjEmbedding.IsAbsolutelyUniversal.isAbsolutelyUniversalUniv
    {P : Type u} [Nontrivial P] {Γ : PointLineGeometry P}
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    {ε : ProjEmbedding Γ D W} (h : ε.IsAbsolutelyUniversal) :
    ε.IsAbsolutelyUniversalUniv.{u, v, w, v', w'} := by
  intro D' _ W' _ _ ε'
  obtain ⟨D₀, _, W₀, _, _, ε₀, hiso⟩ := exists_embeddingIso_type_u ε'
  exact (h ε₀).trans hiso.symm.covers

/-- On any nontrivial connected point-line geometry `Γ` on `P : Type u`, absolute universality in
`Type u` (`IsAbsolutelyUniversal`) is equivalent to absolute universality across lifted universes
`Type (max u v')` and `Type (max u w')`. -/
theorem ProjEmbedding.isAbsolutelyUniversalUniv_max_iff
    {P : Type u} [Nontrivial P] {Γ : PointLineGeometry P}
    {D : Type v} [DivisionRing D] {W : Type w} [AddCommGroup W] [Module D W]
    (ε : ProjEmbedding Γ D W) :
    ε.IsAbsolutelyUniversalUniv.{u, v, w, max u v', max u w'} ↔ ε.IsAbsolutelyUniversal := by
  refine ⟨fun h D' _ W' _ _ ε' ↦ ?_, fun h ↦ h.isAbsolutelyUniversalUniv⟩
  obtain ⟨D'', _, W'', _, _, ε'', hiso⟩ := exists_embeddingIso_ulift.{u, u, u, v', w'} ε'
  exact (h ε'').trans hiso.symm.covers

/-- For `2 ≤ n` and any field `F`, `PointHyperplaneFlag n F` is nontrivial. -/
theorem nontrivial_pointHyperplaneFlag {n : ℕ} (hn : 2 ≤ n) (F : Type*) [Field F] :
    Nontrivial (PointHyperplaneFlag n F) := by
  obtain ⟨P, Q, h3⟩ := exists_lieFlagGeometry_dist_eq_three hn F
  exact ⟨⟨P, Q, fun h ↦ by subst h; simp at h3⟩⟩

/-- Universe-independence of **Conjecture 1.3**: the `Type u` formulation
implies arbitrary-universe absolute universality of `naturalEmbedding n hn F` for all `v', w'`,
and is equivalent to the `Type (max u v')` / `Type (max u w')` formulation. -/
theorem naturalEmbeddingAbsolutelyUniversalConjecture_iff_max (n : ℕ) (hn : 2 ≤ n)
    (F : Type u) [Field F] :
    NaturalEmbeddingAbsolutelyUniversalConjecture n hn F ↔
      (Subsingleton (F ≃+* F) →
        (naturalEmbedding n hn F).IsAbsolutelyUniversalUniv.{u, u, u, max u v', max u w'}) := by
  have : Nontrivial (PointHyperplaneFlag n F) := nontrivial_pointHyperplaneFlag hn F
  rw [naturalEmbeddingAbsolutelyUniversalConjecture_def,
    (naturalEmbedding n hn F).isAbsolutelyUniversalUniv_max_iff]

/-- Arbitrary-universe (`v', w'`) forward implication from **Conjecture 1.3**. -/
theorem isAbsUnivUniv_natural_of_conjecture (n : ℕ) (hn : 2 ≤ n)
    (F : Type u) [Field F] (hconj : NaturalEmbeddingAbsolutelyUniversalConjecture n hn F)
    (hauto : Subsingleton (F ≃+* F)) :
    (naturalEmbedding n hn F).IsAbsolutelyUniversalUniv.{u, u, u, v', w'} := by
  have : Nontrivial (PointHyperplaneFlag n F) := nontrivial_pointHyperplaneFlag hn F
  rw [naturalEmbeddingAbsolutelyUniversalConjecture_def] at hconj
  exact (hconj hauto).isAbsolutelyUniversalUniv

/-- Universe-independence of **Conjecture 1.4**: the `Type u` formulation
is equivalent to arbitrary lifted-universe relative universality of `unifiedEmbedding n hn F σ`
for every `σ : F ≃+* F`. -/
theorem unifiedEmbeddingRelativelyUniversalConjecture_iff_max (n : ℕ) (hn : 2 ≤ n)
    (F : Type u) [Field F] :
    UnifiedEmbeddingRelativelyUniversalConjecture n hn F ↔
      ∀ σ : F ≃+* F,
        (unifiedEmbedding n hn F σ).IsRelativelyUniversalUniv.{u, u, u, max u v', max u w'} := by
  have : Nontrivial (PointHyperplaneFlag n F) := nontrivial_pointHyperplaneFlag hn F
  rw [unifiedEmbeddingRelativelyUniversalConjecture_def]
  exact forall_congr' fun σ ↦ (unifiedEmbedding n hn F σ).isRelativelyUniversalUniv_max_iff.symm

/-- Universe-independence of **Conjecture 6.3**: the `Type u` formulation
implies the arbitrary-universe (`Type v`, `Type w`) classification of polarized embeddings. -/
theorem polarizedClassification_univ_of_conjecture (n : ℕ) (hn : 2 ≤ n)
    (F : Type u) [Field F] (hconj : PolarizedEmbeddingsClassificationConjecture n hn F) :
    ∀ ⦃D : Type v⦄ [DivisionRing D] ⦃W : Type w⦄ [AddCommGroup W] [Module D W]
      (ε : ProjEmbedding (lieFlagGeometry n hn F) D W),
      ε.IsPolarized →
        (∃ σ : F ≃+* F, EmbeddingIso ε (unifiedEmbedding n hn F σ)) ∨
          ∃ hI : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) ∈ tracelessSubmodule n F,
            EmbeddingIso ε ((naturalEmbedding n hn F).quotient
              ((F ∙ (⟨1, hI⟩ : tracelessSubmodule n F)).projectivization)
              (definesQuotient_one_natural hn hI)) := by
  have : Nontrivial (PointHyperplaneFlag n F) := nontrivial_pointHyperplaneFlag hn F
  rw [polarizedEmbeddingsClassificationConjecture_def] at hconj
  intro D _ W _ _ ε hpol
  obtain ⟨D₀, _, W₀, _, _, ε₀, hiso⟩ := exists_embeddingIso_type_u ε
  rcases hconj ε₀ (hiso.isPolarized_iff.mp hpol) with ⟨σ, hiso'⟩ | ⟨hI, hiso'⟩
  · exact Or.inl ⟨σ, hiso.trans hiso'⟩
  · exact Or.inr ⟨hI, hiso.trans hiso'⟩

/-- Universe-independence equivalence for **Conjecture 6.3** across
`Type (max u v)` and `Type (max u w)`. -/
theorem polarizedEmbeddingsClassificationConjecture_iff_max (n : ℕ) (hn : 2 ≤ n)
    (F : Type u) [Field F] :
    PolarizedEmbeddingsClassificationConjecture n hn F ↔
      ∀ ⦃D : Type (max u v)⦄ [DivisionRing D] ⦃W : Type (max u w)⦄ [AddCommGroup W] [Module D W]
        (ε : ProjEmbedding (lieFlagGeometry n hn F) D W),
        ε.IsPolarized →
          (∃ σ : F ≃+* F, EmbeddingIso ε (unifiedEmbedding n hn F σ)) ∨
            ∃ hI : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) ∈ tracelessSubmodule n F,
              EmbeddingIso ε ((naturalEmbedding n hn F).quotient
                ((F ∙ (⟨1, hI⟩ : tracelessSubmodule n F)).projectivization)
                (definesQuotient_one_natural hn hI)) := by
  refine ⟨fun hconj ↦ polarizedClassification_univ_of_conjecture n hn F hconj, fun h ↦ ?_⟩
  rw [polarizedEmbeddingsClassificationConjecture_def]
  intro D _ W _ _ ε hpol
  obtain ⟨D', _, W', _, _, ε', hiso⟩ := exists_embeddingIso_ulift.{u, u, u, v, w} ε
  rcases h ε' (hiso.isPolarized_iff.mp hpol) with ⟨σ, hiso'⟩ | ⟨hI, hiso'⟩
  · exact Or.inl ⟨σ, hiso.trans hiso'⟩
  · exact Or.inr ⟨hI, hiso.trans hiso'⟩

end UniverseEquivalences

/-! ### Section 6 implication (line 666): Conjecture 6.3 implies Conjecture 1.4 -/

section Conjecture63To12

/-- **Section 6 implication** (`main.tex`, line 666): if **Conjecture 6.3**
holds for `(n, F)`, then **Conjecture 1.4** also holds for `(n, F)`
(`unifiedEmbedding n hn F σ` is relatively universal for every `σ : F ≃+* F`). -/
theorem unifiedRelUnivConjecture_of_polarized
    (n : ℕ) (hn : 2 ≤ n) (F : Type u) [Field F]
    (hconj : PolarizedEmbeddingsClassificationConjecture n hn F) :
    UnifiedEmbeddingRelativelyUniversalConjecture n hn F := by
  rw [unifiedEmbeddingRelativelyUniversalConjecture_def]
  rw [polarizedEmbeddingsClassificationConjecture_def] at hconj
  intro σ
  rw [ProjEmbedding.isRelativelyUniversal_iff_forall_covers_imp_iso]
  intro D' _ W' _ _ ε' hcov
  have hpol : ε'.IsPolarized := hcov.isPolarized (isPolarized_unifiedEmbedding hn F σ)
  rcases hconj ε' hpol with ⟨σ', hiso⟩ | ⟨hI, hiso⟩
  · by_cases hEq : σ' = σ
    · subst hEq; exact hiso
    · exact False.elim (not_covers_unifiedEmbedding_of_ne hn hEq (hiso.symm.covers.trans hcov))
  · let K := (F ∙ (⟨1, hI⟩ : tracelessSubmodule n F)).projectivization
    let Q := (naturalEmbedding n hn F).quotient K (definesQuotient_one_natural hn hI)
    have hcov_nat_Q : Covers (naturalEmbedding n hn F) Q :=
      (naturalEmbedding n hn F).covers_quotient K (definesQuotient_one_natural hn hI)
    have hcov_refl_Q : Covers (unifiedEmbedding n hn F (RingEquiv.refl F)) Q :=
      (embeddingIso_unifiedEmbedding_refl n hn F).covers.trans hcov_nat_Q
    have hcov_Q_σ : Covers Q (unifiedEmbedding n hn F σ) := hiso.symm.covers.trans hcov
    by_cases hσ : σ = RingEquiv.refl F
    · subst hσ
      have hcov_Q_nat : Covers Q (naturalEmbedding n hn F) :=
        hcov_Q_σ.trans (embeddingIso_unifiedEmbedding_refl n hn F).covers
      have hiso_nat_Q : EmbeddingIso (naturalEmbedding n hn F) Q :=
        embeddingIso_iff_covers_and_covers.mpr ⟨hcov_nat_Q, hcov_Q_nat⟩
      have hbot : K = ⊥ :=
        ((naturalEmbedding n hn F).embeddingIso_quotient_iff_eq_bot
          (definesQuotient_one_natural hn hI)).mp hiso_nat_Q
      have hsub_bot : (F ∙ (⟨1, hI⟩ : tracelessSubmodule n F)) = ⊥ := by
        have hcongr := congrArg Projectivization.Subspace.submodule hbot
        rwa [Projectivization.Subspace.submodule.apply_symm_apply,
          Projectivization.Subspace.submodule.map_bot] at hcongr
      have h10 : (⟨1, hI⟩ : tracelessSubmodule n F) = 0 :=
        Submodule.span_singleton_eq_bot.mp hsub_bot
      have h00 := congr_fun (congr_fun (congrArg Subtype.val h10) 0) 0
      simp at h00
    · exact False.elim (not_covers_unifiedEmbedding_of_ne hn (Ne.symm hσ)
        (hcov_refl_Q.trans hcov_Q_σ))

/-- Arbitrary-universe strengthening of the Section 6 implication (`main.tex`, line 666):
**Conjecture 6.3** implies relative universality of `naturalEmbedding n hn F`, every twisting
`twistedEmbedding n hn F σ hσ`, and every `unifiedEmbedding n hn F σ` with respect to morphisms
from projective embeddings over division rings `D' : Type v'` and modules `W' : Type w'` in
arbitrary universes. -/
theorem isRelUnivUniv_unified_of_polarized
    (n : ℕ) (hn : 2 ≤ n) (F : Type u) [Field F]
    (hconj : PolarizedEmbeddingsClassificationConjecture n hn F) (σ : F ≃+* F) :
    (unifiedEmbedding n hn F σ).IsRelativelyUniversalUniv.{u, u, u, v', w'} := by
  have : Nontrivial (PointHyperplaneFlag n F) := nontrivial_pointHyperplaneFlag hn F
  have hrel :=
    (unifiedEmbeddingRelativelyUniversalConjecture_def n hn F).mp
      (unifiedRelUnivConjecture_of_polarized n hn F hconj)
  exact (hrel σ).isRelativelyUniversalUniv

/-- Non-vacuity sanity witness on `(n, F) = (2, ZMod 3)`: the polarized proper quotient
`ε_{nat}/[I]` is genuinely distinct (not isomorphic) from every
`unifiedEmbedding 2 le_rfl (ZMod 3) σ`. -/
theorem exists_polarized_not_embeddingIso_unified_zmod3 :
    let ε₀ := naturalEmbedding 2 le_rfl (ZMod 3)
    let K : Projectivization.Subspace (ZMod 3) (tracelessSubmodule 2 (ZMod 3)) :=
      ((ZMod 3) ∙ (⟨1, one_mem_tracelessSubmodule_zmod3⟩ :
        tracelessSubmodule 2 (ZMod 3))).projectivization
    ∃ hK : ε₀.DefinesQuotient K,
      (ε₀.quotient K hK).IsPolarized ∧
        ∀ σ : ZMod 3 ≃+* ZMod 3,
          ¬ EmbeddingIso (ε₀.quotient K hK) (unifiedEmbedding 2 le_rfl (ZMod 3) σ) := by
  intro ε₀ K
  obtain ⟨hK, _, hniso, hpol⟩ := exists_polarized_proper_quotient_zmod3
  refine ⟨hK, hpol, fun σ hiso ↦ ?_⟩
  have hrk_eq := hiso.vectorRank_eq
  have hrk_q : (ε₀.quotient K hK).vectorRank < ε₀.vectorRank := by
    have hrk_q_val : (ε₀.quotient K hK).vectorRank = ((7 : ℕ) : ℕ∞) := by
      rw [ProjEmbedding.vectorRank_eq_finrank]
      have hsum := Submodule.finrank_quotient_add_finrank K.submodule
      have hK1 : Module.finrank (ZMod 3) K.submodule = 1 := by
        rw [Projectivization.Subspace.submodule.apply_symm_apply]
        exact finrank_span_singleton fun h0 ↦ by
          simpa using congr_fun (congr_fun (congrArg Subtype.val h0) 0) 0
      have htr : Module.finrank (ZMod 3) (tracelessSubmodule 2 (ZMod 3)) = 8 := by
        simpa using (finrank_tracelessSubmodule (n := 2) (F := ZMod 3))
      rw [hK1, htr] at hsum
      exact congrArg Nat.cast (by omega :
        Module.finrank (ZMod 3) (tracelessSubmodule 2 (ZMod 3) ⧸ K.submodule) = 7)
    rw [hrk_q_val, vectorRank_naturalEmbedding]
    norm_num
  have hrk_nat_le : ε₀.vectorRank ≤ (unifiedEmbedding 2 le_rfl (ZMod 3) σ).vectorRank := by
    rw [vectorRank_naturalEmbedding]
    by_cases hσ : σ = RingEquiv.refl (ZMod 3)
    · subst hσ; rw [vectorRank_unifiedEmbedding_refl]
    · rw [vectorRank_unifiedEmbedding_of_ne_refl 2 le_rfl (ZMod 3) hσ]
      norm_num
  rw [hrk_eq] at hrk_q
  exact not_lt_of_ge hrk_nat_le hrk_q

end Conjecture63To12

end Papers.arxiv_2306_17079
