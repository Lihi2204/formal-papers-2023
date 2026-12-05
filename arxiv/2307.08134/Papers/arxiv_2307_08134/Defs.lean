module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anamari Nakic, "Additivity
   of symmetric and subspace designs", arXiv:2307.08134, https://arxiv.org/abs/2307.08134.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.AdditiveDesign
public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import PaperLib.FieldTheory.Galois.FrattiniExtension
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import PaperLib.LinearAlgebra.Projectivization.SubspaceAvoidance
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Definitions and Canonical Design Bridges (`arxiv-2307.08134`)

Foundational predicates, group-additivity embeddings, cyclic design predicates, elementary abelian
group bridges, projective geometry designs `PG_d(n, q)`, and `2-(n, k, l)_q` subspace designs for
Buratti and Nakic, *Additivity of symmetric and subspace designs* (`arXiv:2307.08134`).

## Main declarations

- `IsEmbedding`, `IsAdditiveUnder`: explicit group-additivity embeddings into a prescribed abelian
  group `G`, bridged to `Finset.IsAdditiveDesign` and equivalence/group-isomorphism transport.
- `IsStrongEmbedding`, `IsStronglyAdditiveUnder`, `IsStronglyAdditiveUnderLiteral`: strong
  `G`-additivity matching zero-sum `k`-subsets of `f(V)` (repaired relative to the literal
  Section 1 wording `IsStronglyAdditiveUnderLiteral`, which matches all of `G`), plus
  `IsSmoothEmbedding`, `IsSmoothlyAdditiveUnder`, `IsStrictlyAdditiveUnder`, and
  `IsAlmostStrictlyAdditiveUnder`.
- `IsElementaryAbelianAddGroup`, `galoisFieldAddEquivPiZMod`, `extensionAddEquivPiZMod`:
  elementary abelian `p`-group `EA(p^t)` characterizations and additive isomorphisms from
  `GaloisField p t` and `FiniteField.Extension K p n` to `Fin _ → ZMod p`.
- `IsCyclicDesign`: cyclic incidence structure predicate (single `v`-cycle preserving the block
  family).
- `subspaceFinset`, `pgBlocks`, `IsSubspaceDesign`, `isBIBD_pgBlocks`,
  `isSymmetricBIBD_pgBlocks_pred`, `pgBlocks_isSubspaceDesign`: projective geometry `d`-subspace
  designs `PG_d(n, q)` and general `2-(n, k, l)_q` subspace designs on `ℙ K W`, connected to
  `Finset.IsBIBD`, `Finset.IsSymmetricBIBD`, and `qBinom`.

## Source correspondence

- `main.tex` (`arXiv:2307.08134`):
  - Section 1 (L84–L108): `IsEmbedding`, `IsAdditiveUnder`, `IsStrongEmbedding`,
    `IsStronglyAdditiveUnder`, `IsStronglyAdditiveUnderLiteral`, `IsSmoothEmbedding`,
    `IsSmoothlyAdditiveUnder`, `IsStrictlyAdditiveUnder`, `IsAlmostStrictlyAdditiveUnder`.
  - Section 1 (L130–L143): `IsElementaryAbelianAddGroup`, `subspaceFinset`, `pgBlocks`,
    `IsSubspaceDesign`, `isBIBD_pgBlocks`, `pgBlocks_isSubspaceDesign`.
  - Section 3 (L316): `IsCyclicDesign`.

## Formalization Notes

- Section 1 (L50–L51, L90–L91) literally defines strong `G`-additivity as mapping blocks onto all
  zero-sum `k`-subsets of `G` (`IsStronglyAdditiveUnderLiteral`), whereas the proofs in Sections 2
  (L289–L290) and 4 (L453) restrict to zero-sum `k`-subsets of `f(V)` (`IsStronglyAdditiveUnder`).
  We adopt `IsStronglyAdditiveUnder` for Theorems 2.2 and 4.1 while retaining
  `IsStronglyAdditiveUnderLiteral` for counterexamples.
-/

namespace Papers.arxiv_2307_08134

universe u

open scoped LinearAlgebra.Projectivization

public section

section AdditivityDefs

variable {V : Type*}

/-- An injective map `f : V → G` into an abelian group `G` is an *additive embedding* of a finite
block family `B : Finset (Finset V)` if `∑ x ∈ β, f x = 0` for every block `β ∈ B`. -/
def IsEmbedding (G : Type*) [AddCommGroup G] (B : Finset (Finset V)) (f : V → G) : Prop :=
  Function.Injective f ∧ ∀ β ∈ B, ∑ x ∈ β, f x = 0

/-- Definitional unfolding of `IsEmbedding`. -/
lemma isEmbedding_def (G : Type*) [AddCommGroup G] (B : Finset (Finset V)) (f : V → G) :
    IsEmbedding G B f = (Function.Injective f ∧ ∀ β ∈ B, ∑ x ∈ β, f x = 0) := by
  rfl

/-- Characterization of `IsEmbedding`. -/
@[simp, grind =]
lemma isEmbedding_iff (G : Type*) [AddCommGroup G] {B : Finset (Finset V)} {f : V → G} :
    IsEmbedding G B f ↔ Function.Injective f ∧ ∀ β ∈ B, ∑ x ∈ β, f x = 0 :=
  Iff.rfl

/-- A finite block family `B : Finset (Finset V)` is *`G`-additive* (`IsAdditiveUnder G B`) if
there exists an additive embedding `f : V → G` of `B` into `G`. -/
def IsAdditiveUnder (G : Type*) [AddCommGroup G] (B : Finset (Finset V)) : Prop :=
  ∃ f : V → G, IsEmbedding G B f

/-- Definitional unfolding of `IsAdditiveUnder`. -/
lemma isAdditiveUnder_def (G : Type*) [AddCommGroup G] (B : Finset (Finset V)) :
    IsAdditiveUnder G B = ∃ f : V → G, IsEmbedding G B f := by
  rfl

/-- Characterization of `IsAdditiveUnder`. -/
lemma isAdditiveUnder_iff (G : Type*) [AddCommGroup G] {B : Finset (Finset V)} :
    IsAdditiveUnder G B ↔ ∃ f : V → G, Function.Injective f ∧ ∀ β ∈ B, ∑ x ∈ β, f x = 0 :=
  Iff.rfl

/-- An additive embedding `f : V → G` makes `B` an additive design in the sense of
`Finset.IsAdditiveDesign`. -/
theorem IsAdditiveUnder.isAdditiveDesign {G : Type*} [AddCommGroup G] {B : Finset (Finset V)}
    (h : IsAdditiveUnder G B) : B.IsAdditiveDesign := by
  rcases h with ⟨f, hinj, hsum⟩
  exact Finset.IsAdditiveDesign.of_injective f hinj hsum

/-- A block family `B` satisfies `Finset.IsAdditiveDesign` iff it is `G`-additive for some
abelian group `G` in the same universe as `V`. -/
theorem isAdditiveDesign_iff_exists_isAdditiveUnder {V : Type u} {B : Finset (Finset V)} :
    B.IsAdditiveDesign ↔ ∃ (G : Type u) (_ : AddCommGroup G), IsAdditiveUnder G B :=
  Finset.isAdditiveDesign_iff

/-- Transporting `IsEmbedding` along an additive group isomorphism `e : G ≃+ H`. -/
theorem IsEmbedding.comp_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {B : Finset (Finset V)} {f : V → G} (hf : IsEmbedding G B f) (e : G ≃+ H) :
    IsEmbedding H B (e ∘ f) := by
  refine ⟨e.injective.comp hf.1, fun β hβ ↦ ?_⟩
  simp [Function.comp_apply, ← map_sum, hf.2 β hβ]

/-- Transporting `IsAdditiveUnder` along an additive group equivalence `e : G ≃+ H`. -/
theorem IsAdditiveUnder.of_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {B : Finset (Finset V)} (e : G ≃+ H) (h : IsAdditiveUnder G B) : IsAdditiveUnder H B := by
  rcases h with ⟨f, hf⟩
  exact ⟨e ∘ f, hf.comp_addEquiv e⟩

/-- Transporting `IsAdditiveUnder` along an injective group homomorphism `e : G →+ H`. -/
theorem IsAdditiveUnder.of_addMonoidHom {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {B : Finset (Finset V)} (e : G →+ H) (he : Function.Injective e)
    (h : IsAdditiveUnder G B) : IsAdditiveUnder H B := by
  rcases h with ⟨f, hf⟩
  refine ⟨e ∘ f, he.comp hf.1, fun β hβ ↦ ?_⟩
  simp [Function.comp_apply, ← map_sum, hf.2 β hβ]

/-- Equivalence invariance of `IsAdditiveUnder` under point-set transport `Finset.map`. -/
theorem Equiv.isAdditiveUnder_map_iff {W G : Type*} [AddCommGroup G] (e : V ≃ W)
    {B : Finset (Finset V)} :
    IsAdditiveUnder G (B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) ↔
      IsAdditiveUnder G B := by
  constructor
  · rintro ⟨f, hinj, hsum⟩
    refine ⟨f ∘ e, hinj.comp e.injective, fun β hβ ↦ ?_⟩
    have hmem : β.map e.toEmbedding ∈ B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding :=
      Finset.mem_map_of_mem _ hβ
    simpa [Finset.sum_map] using hsum _ hmem
  · rintro ⟨f, hinj, hsum⟩
    refine ⟨f ∘ e.symm, hinj.comp e.symm.injective, fun γ hγ ↦ ?_⟩
    rcases Finset.mem_map.mp hγ with ⟨β, hβ, rfl⟩
    simpa [Finset.sum_map] using hsum β hβ

/-- Equivalence invariance of `IsAdditiveUnder` under point-set transport `Finset.image`. -/
theorem Equiv.isAdditiveUnder_image_iff {W G : Type*} [DecidableEq W] [AddCommGroup G]
    (e : V ≃ W) {B : Finset (Finset V)} :
    IsAdditiveUnder G (B.image fun β ↦ β.map e.toEmbedding) ↔ IsAdditiveUnder G B := by
  have heq : B.image (fun β ↦ β.map e.toEmbedding) =
      B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding := by
    ext γ; simp
  rw [heq, Equiv.isAdditiveUnder_map_iff]

/-- Ambient-group strong `G`-additivity predicate requiring `f(B)` to equal the set of all
zero-sum `k`-subsets of the full ambient group `G`. -/
def IsStronglyAdditiveUnderLiteral (G : Type*) [AddCommGroup G] (k : ℕ)
    (B : Finset (Finset V)) : Prop :=
  ∃ f : V → G, IsEmbedding G B f ∧
    Set.range (fun β : B ↦ by classical exact β.1.image f) =
      {S : Finset G | S.card = k ∧ ∑ g ∈ S, g = 0}

/-- Definitional unfolding of `IsStronglyAdditiveUnderLiteral`. -/
lemma isStronglyAdditiveUnderLiteral_def (G : Type*) [AddCommGroup G] (k : ℕ)
    (B : Finset (Finset V)) :
    IsStronglyAdditiveUnderLiteral G k B =
      ∃ f : V → G, IsEmbedding G B f ∧
        Set.range (fun β : B ↦ by classical exact β.1.image f) =
          {S : Finset G | S.card = k ∧ ∑ g ∈ S, g = 0} := by
  rfl

section StrongAndStrict

variable [Fintype V]

/-- An additive embedding `f : V → G` is a *strong embedding* of a `k`-uniform block family `B`
if `f` maps `B` bijectively onto the set of all zero-sum `k`-subsets of `f(V)` (the
image-restricted notion of strong additivity). -/
def IsStrongEmbedding (G : Type*) [AddCommGroup G] (k : ℕ) (B : Finset (Finset V))
    (f : V → G) : Prop :=
  IsEmbedding G B f ∧
    by
      classical
      exact B.image (Finset.image f) =
        ((Finset.univ.image f).powersetCard k).filter (fun S ↦ ∑ g ∈ S, g = 0)

/-- Definitional unfolding of `IsStrongEmbedding`. -/
lemma isStrongEmbedding_def (G : Type*) [AddCommGroup G] (k : ℕ) (B : Finset (Finset V))
    (f : V → G) :
    IsStrongEmbedding G k B f =
      (IsEmbedding G B f ∧
        by
          classical
          exact B.image (Finset.image f) =
            ((Finset.univ.image f).powersetCard k).filter (fun S ↦ ∑ g ∈ S, g = 0)) := by
  rfl

/-- Elementwise characterization of `IsStrongEmbedding`: `f` is injective and `β ∈ B` iff
`β.card = k` and `∑ x ∈ β, f x = 0`. -/
@[simp, grind =]
theorem isStrongEmbedding_iff (G : Type*) [AddCommGroup G] {k : ℕ} {B : Finset (Finset V)}
    {f : V → G} :
    IsStrongEmbedding G k B f ↔
      Function.Injective f ∧ ∀ β : Finset V, β ∈ B ↔ β.card = k ∧ ∑ x ∈ β, f x = 0 := by
  classical
  rw [isStrongEmbedding_def]
  constructor
  · rintro ⟨⟨hinj, hsum⟩, himg⟩
    refine ⟨hinj, fun β ↦ ⟨fun hβ ↦ ?_, fun ⟨hcard, hzero⟩ ↦ ?_⟩⟩
    · have hmem : β.image f ∈ B.image (Finset.image f) := Finset.mem_image_of_mem _ hβ
      rw [himg, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.card_image_of_injective _ hinj] at hmem
      exact ⟨hmem.1.2, hsum β hβ⟩
    · have hmem : β.image f ∈
          ((Finset.univ.image f).powersetCard k).filter (fun S ↦ ∑ g ∈ S, g = 0) := by
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.image_subset_image (Finset.subset_univ β), ?_⟩, ?_⟩
        · rw [Finset.card_image_of_injective _ hinj, hcard]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h), hzero]
      rw [← himg, Finset.mem_image] at hmem
      rcases hmem with ⟨γ, hγ, hγβ⟩
      rwa [(Finset.image_injective hinj hγβ).symm]
  · rintro ⟨hinj, hiff⟩
    refine ⟨⟨hinj, fun β hβ ↦ ((hiff β).mp hβ).2⟩, ?_⟩
    ext S
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨β, hβ, rfl⟩
      have hbk := (hiff β).mp hβ
      exact ⟨⟨Finset.image_subset_image (Finset.subset_univ β),
        by rw [Finset.card_image_of_injective _ hinj, hbk.1]⟩,
        by rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h), hbk.2]⟩
    · rintro ⟨⟨hsub, hcard⟩, hzero⟩
      let β := Finset.univ.filter (fun x : V ↦ f x ∈ S)
      have hβ_img : β.image f = S := by
        ext g
        simp only [β, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hg
          rcases Finset.mem_image.mp (hsub hg) with ⟨x, -, rfl⟩
          exact ⟨x, hg, rfl⟩
      have hβ_mem : β ∈ B := by
        refine (hiff β).mpr ⟨?_, ?_⟩
        · rw [← Finset.card_image_of_injective _ hinj, hβ_img, hcard]
        · rw [← hβ_img, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)] at hzero
          exact hzero
      exact ⟨β, hβ_mem, hβ_img⟩

/-- A block family `B` is *strongly `G`-additive* (`IsStronglyAdditiveUnder G k B`) if there
exists a strong embedding `f : V → G` onto the zero-sum `k`-subsets of `f(V)`. -/
def IsStronglyAdditiveUnder (G : Type*) [AddCommGroup G] (k : ℕ)
    (B : Finset (Finset V)) : Prop :=
  ∃ f : V → G, IsStrongEmbedding G k B f

/-- Definitional unfolding of `IsStronglyAdditiveUnder`. -/
lemma isStronglyAdditiveUnder_def (G : Type*) [AddCommGroup G] (k : ℕ)
    (B : Finset (Finset V)) :
    IsStronglyAdditiveUnder G k B = ∃ f : V → G, IsStrongEmbedding G k B f := by
  rfl

/-- Elementwise characterization of `IsStronglyAdditiveUnder`. -/
lemma isStronglyAdditiveUnder_iff (G : Type*) [AddCommGroup G] {k : ℕ}
    {B : Finset (Finset V)} :
    IsStronglyAdditiveUnder G k B ↔
      ∃ f : V → G, Function.Injective f ∧
        ∀ β : Finset V, β ∈ B ↔ β.card = k ∧ ∑ x ∈ β, f x = 0 := by
  simp only [isStronglyAdditiveUnder_def, isStrongEmbedding_iff]

/-- Every strongly `G`-additive design is `G`-additive. -/
theorem IsStronglyAdditiveUnder.isAdditiveUnder {G : Type*} [AddCommGroup G] {k : ℕ}
    {B : Finset (Finset V)} (h : IsStronglyAdditiveUnder G k B) : IsAdditiveUnder G B := by
  rcases h with ⟨f, hf⟩
  exact ⟨f, (isStrongEmbedding_def G k B f ▸ hf).1⟩

/-- Transporting `IsStronglyAdditiveUnder` along an additive equivalence `e : G ≃+ H`. -/
theorem IsStronglyAdditiveUnder.of_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {k : ℕ} {B : Finset (Finset V)} (e : G ≃+ H) (h : IsStronglyAdditiveUnder G k B) :
    IsStronglyAdditiveUnder H k B := by
  rcases (isStronglyAdditiveUnder_iff G).mp h with ⟨f, hinj, hiff⟩
  refine (isStronglyAdditiveUnder_iff H).mpr ⟨e ∘ f, e.injective.comp hinj, fun β ↦ ?_⟩
  rw [hiff β]
  refine and_congr_right fun _ ↦ ?_
  have hsum : ∑ x ∈ β, (e ∘ f) x = e (∑ x ∈ β, f x) := by simp [Function.comp_apply, map_sum]
  rw [hsum, map_eq_zero_iff e e.injective]

/-- Transporting `IsStronglyAdditiveUnder` along an injective `G →+ H`. -/
theorem IsStronglyAdditiveUnder.of_addMonoidHom {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {k : ℕ} {B : Finset (Finset V)} (e : G →+ H) (he : Function.Injective e)
    (h : IsStronglyAdditiveUnder G k B) : IsStronglyAdditiveUnder H k B := by
  rcases (isStronglyAdditiveUnder_iff G).mp h with ⟨f, hinj, hiff⟩
  refine (isStronglyAdditiveUnder_iff H).mpr ⟨e ∘ f, he.comp hinj, fun β ↦ ?_⟩
  rw [hiff β]
  refine and_congr_right fun _ ↦ ?_
  have hsum : ∑ x ∈ β, (e ∘ f) x = e (∑ x ∈ β, f x) := by simp [Function.comp_apply, map_sum]
  rw [hsum, map_eq_zero_iff e he]

/-- Equivalence invariance of `IsStronglyAdditiveUnder` under `Finset.map`. -/
theorem Equiv.isStronglyAdditiveUnder_map_iff {W G : Type*} [Fintype W] [AddCommGroup G]
    (e : V ≃ W) {k : ℕ} {B : Finset (Finset V)} :
    IsStronglyAdditiveUnder G k (B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding) ↔
      IsStronglyAdditiveUnder G k B := by
  classical
  constructor
  · intro h
    rcases (isStronglyAdditiveUnder_iff G).mp h with ⟨f, hinj, hiff⟩
    refine (isStronglyAdditiveUnder_iff G).mpr ⟨f ∘ e, hinj.comp e.injective, fun β ↦ ?_⟩
    have hmem : β.map e.toEmbedding ∈
        B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding ↔ β ∈ B := by
      simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
      exact ⟨fun ⟨γ, hγ, hγβ⟩ ↦ Finset.map_injective e.toEmbedding hγβ ▸ hγ,
        fun hβ ↦ ⟨β, hβ, rfl⟩⟩
    have hcard : (β.map e.toEmbedding).card = β.card := Finset.card_map _
    have hsum : ∑ x ∈ β.map e.toEmbedding, f x = ∑ x ∈ β, (f ∘ e) x := by
      simp only [Finset.sum_map, Equiv.coe_toEmbedding, Function.comp_apply]
    simpa only [hmem, hcard, hsum] using hiff (β.map e.toEmbedding)
  · intro h
    rcases (isStronglyAdditiveUnder_iff G).mp h with ⟨f, hinj, hiff⟩
    refine (isStronglyAdditiveUnder_iff G).mpr
      ⟨f ∘ e.symm, hinj.comp e.symm.injective, fun γ ↦ ?_⟩
    have hmem : γ ∈ B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding ↔
        γ.map e.symm.toEmbedding ∈ B := by
      simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
      constructor
      · rintro ⟨β, hβ, rfl⟩
        have hback : (β.map e.toEmbedding).map e.symm.toEmbedding = β := by
          ext x; simp
        rwa [hback]
      · intro hγ
        refine ⟨γ.map e.symm.toEmbedding, hγ, ?_⟩
        ext x; simp
    have hcard : (γ.map e.symm.toEmbedding).card = γ.card := Finset.card_map _
    have hsum : ∑ x ∈ γ.map e.symm.toEmbedding, f x = ∑ x ∈ γ, (f ∘ e.symm) x := by
      simp only [Finset.sum_map, Equiv.coe_toEmbedding, Function.comp_apply]
    simpa only [hmem, hcard, hsum] using hiff (γ.map e.symm.toEmbedding)

/-- Equivalence invariance of `IsStronglyAdditiveUnder` under `Finset.image`. -/
theorem Equiv.isStronglyAdditiveUnder_image_iff {W G : Type*} [Fintype W] [DecidableEq W]
    [AddCommGroup G] (e : V ≃ W) {k : ℕ} {B : Finset (Finset V)} :
    IsStronglyAdditiveUnder G k (B.image fun β ↦ β.map e.toEmbedding) ↔
      IsStronglyAdditiveUnder G k B := by
  have heq : B.image (fun β ↦ β.map e.toEmbedding) =
      B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding := by
    ext γ; simp
  rw [heq, Equiv.isStronglyAdditiveUnder_map_iff]

/-- An additive embedding `f : V → G` is *smooth* if it is not a strong embedding. -/
def IsSmoothEmbedding (G : Type*) [AddCommGroup G] (k : ℕ) (B : Finset (Finset V))
    (f : V → G) : Prop :=
  IsEmbedding G B f ∧ ¬ IsStrongEmbedding G k B f

/-- Definitional unfolding of `IsSmoothEmbedding`. -/
lemma isSmoothEmbedding_def (G : Type*) [AddCommGroup G] (k : ℕ) (B : Finset (Finset V))
    (f : V → G) :
    IsSmoothEmbedding G k B f = (IsEmbedding G B f ∧ ¬ IsStrongEmbedding G k B f) := by
  rfl

/-- A block family `B` is *smoothly `G`-additive* if it admits a smooth embedding into `G`. -/
def IsSmoothlyAdditiveUnder (G : Type*) [AddCommGroup G] (k : ℕ)
    (B : Finset (Finset V)) : Prop :=
  ∃ f : V → G, IsSmoothEmbedding G k B f

/-- Definitional unfolding of `IsSmoothlyAdditiveUnder`. -/
lemma isSmoothlyAdditiveUnder_def (G : Type*) [AddCommGroup G] (k : ℕ)
    (B : Finset (Finset V)) :
    IsSmoothlyAdditiveUnder G k B = ∃ f : V → G, IsSmoothEmbedding G k B f := by
  rfl

/-- A block family `B` on `V` is *strictly `G`-additive* if it is `G`-additive and
`Fintype.card G = Fintype.card V`. -/
def IsStrictlyAdditiveUnder (G : Type*) [AddCommGroup G] [Fintype G]
    (B : Finset (Finset V)) : Prop :=
  IsAdditiveUnder G B ∧ Fintype.card G = Fintype.card V

/-- Definitional unfolding of `IsStrictlyAdditiveUnder`. -/
lemma isStrictlyAdditiveUnder_def (G : Type*) [AddCommGroup G] [Fintype G]
    (B : Finset (Finset V)) :
    IsStrictlyAdditiveUnder G B = (IsAdditiveUnder G B ∧ Fintype.card G = Fintype.card V) := by
  rfl

/-- `IsStrictlyAdditiveUnder G B` iff there exists a bijection `e : V ≃ G` making all blocks
zero-sum. -/
theorem isStrictlyAdditiveUnder_iff_exists_equiv (G : Type*) [AddCommGroup G] [Fintype G]
    {B : Finset (Finset V)} :
    IsStrictlyAdditiveUnder G B ↔ ∃ e : V ≃ G, ∀ β ∈ B, ∑ x ∈ β, e x = 0 := by
  constructor
  · rintro ⟨⟨f, hinj, hsum⟩, hcard⟩
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, hcard.symm⟩
    exact ⟨Equiv.ofBijective f hbij, hsum⟩
  · rintro ⟨e, hsum⟩
    exact ⟨⟨e, e.injective, hsum⟩, (Fintype.card_congr e).symm⟩

/-- Every strictly `G`-additive design satisfies `Finset.IsStrictlyAdditiveDesign`. -/
theorem IsStrictlyAdditiveUnder.isStrictlyAdditiveDesign {G : Type*} [AddCommGroup G]
    [Fintype G] {B : Finset (Finset V)} (h : IsStrictlyAdditiveUnder G B) :
    B.IsStrictlyAdditiveDesign := by
  rcases (isStrictlyAdditiveUnder_iff_exists_equiv G).mp h with ⟨e, hsum⟩
  exact Finset.IsStrictlyAdditiveDesign.of_equiv e hsum

/-- A block family `B` on `V` is *almost strictly `G`-additive* if it is `G`-additive and
`Fintype.card G = Fintype.card V + 1`. -/
def IsAlmostStrictlyAdditiveUnder (G : Type*) [AddCommGroup G] [Fintype G]
    (B : Finset (Finset V)) : Prop :=
  IsAdditiveUnder G B ∧ Fintype.card G = Fintype.card V + 1

/-- Definitional unfolding of `IsAlmostStrictlyAdditiveUnder`. -/
lemma isAlmostStrictlyAdditiveUnder_def (G : Type*) [AddCommGroup G] [Fintype G]
    (B : Finset (Finset V)) :
    IsAlmostStrictlyAdditiveUnder G B =
      (IsAdditiveUnder G B ∧ Fintype.card G = Fintype.card V + 1) := by
  rfl

end StrongAndStrict

end AdditivityDefs

section ElementaryAbelianAndCyclic

/-- An additive group `G` is *elementary abelian of order `p ^ t`* (`IsElementaryAbelianAddGroup`)
if `Nat.card G = p ^ t` and `Multiplicative G` satisfies `Group.IsElementaryAbelianPGroup p`. -/
def IsElementaryAbelianAddGroup (p t : ℕ) (G : Type*) [AddCommGroup G] : Prop :=
  Group.IsElementaryAbelianPGroup p (Multiplicative G) ∧ Nat.card G = p ^ t

/-- Definitional unfolding of `IsElementaryAbelianAddGroup`. -/
lemma isElementaryAbelianAddGroup_def (p t : ℕ) (G : Type*) [AddCommGroup G] :
    IsElementaryAbelianAddGroup p t G =
      (Group.IsElementaryAbelianPGroup p (Multiplicative G) ∧ Nat.card G = p ^ t) := by
  rfl

/-- Additive isomorphism from any finite-dimensional `(ZMod p)`-vector space of dimension `t` to
`Fin t → ZMod p`. -/
noncomputable def addEquivPiZModOfFinrank {p t : ℕ} [Fact p.Prime] (G : Type*)
    [AddCommGroup G] [Module (ZMod p) G] [Finite G] (hdim : Module.finrank (ZMod p) G = t) :
    G ≃+ (Fin t → ZMod p) :=
  let _ : Module.Finite (ZMod p) G := Module.Finite.of_finite
  let b := (Module.finBasis (ZMod p) G).reindex (Fintype.equivFinOfCardEq (by simp [hdim]))
  (Module.Basis.equivFun b).toAddEquiv

/-- `GaloisField p t` (`t ≠ 0`) is additively isomorphic to `Fin t → ZMod p`. -/
noncomputable def galoisFieldAddEquivPiZMod (p t : ℕ) [Fact p.Prime] (ht : t ≠ 0) :
    GaloisField p t ≃+ (Fin t → ZMod p) :=
  addEquivPiZModOfFinrank (GaloisField p t) (GaloisField.finrank p ht)

/-- When `Fintype.card K = p ^ a` (`0 < n`), `FiniteField.Extension K p n` is additively
isomorphic to `Fin (a * n) → ZMod p`. -/
noncomputable def extensionAddEquivPiZMod (K : Type*) [Field K] [Fintype K]
    (p a n : ℕ) [Fact p.Prime] [CharP K p] [NeZero n] [Algebra (ZMod p) K]
    (hcard : Fintype.card K = p ^ a) :
    FiniteField.Extension K p n ≃+ (Fin (a * n) → ZMod p) := by
  have hdimK : Module.finrank (ZMod p) K = a := by
    have hpow : p ^ Module.finrank (ZMod p) K = p ^ a :=
      (FiniteField.pow_finrank_eq_card p K).trans hcard
    exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hpow
  have hdimL : Module.finrank (ZMod p) (FiniteField.Extension K p n) = a * n := by
    rw [FiniteField.finrank_zmod_extension, hdimK]
  exact addEquivPiZModOfFinrank (FiniteField.Extension K p n) hdimL

/-- Any `Fin t → ZMod p` with `p` prime is an elementary abelian group of order `p ^ t`. -/
theorem isElementaryAbelianAddGroup_pi_zmod (p t : ℕ) [Fact p.Prime] :
    IsElementaryAbelianAddGroup p t (Fin t → ZMod p) := by
  refine ⟨?_, by simp [Nat.card_eq_fintype_card]⟩
  rw [Group.isElementaryAbelianPGroup_iff]
  refine ⟨⟨⟨fun a b ↦ by ext i; dsimp; ring⟩⟩, fun g ↦ ?_⟩
  ext i
  change p • g.toAdd i = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- `GaloisField p t` (`t ≠ 0`) is an elementary abelian group of order `p ^ t`. -/
theorem isElementaryAbelianAddGroup_galoisField (p t : ℕ) [Fact p.Prime] (ht : t ≠ 0) :
    IsElementaryAbelianAddGroup p t (GaloisField p t) := by
  refine ⟨?_, GaloisField.card p t ht⟩
  rw [Group.isElementaryAbelianPGroup_iff]
  refine ⟨⟨⟨fun a b ↦ add_comm (Multiplicative.toAdd a) (Multiplicative.toAdd b)⟩⟩,
    fun g ↦ ?_⟩
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one, nsmul_eq_mul,
    (CharP.cast_eq_zero_iff (GaloisField p t) p p).mpr dvd_rfl, zero_mul]

/-- Any `[Finite G]` group with `IsElementaryAbelianAddGroup p t G` is additively isomorphic to
`Fin t → ZMod p` when `p` is prime. -/
theorem nonempty_addEquiv_pi_zmod_of_isElementaryAbelian {p t : ℕ} [Fact p.Prime]
    (G : Type*) [AddCommGroup G] [Finite G] (hG : IsElementaryAbelianAddGroup p t G) :
    Nonempty (G ≃+ (Fin t → ZMod p)) := by
  obtain ⟨e⟩ := Group.IsElementaryAbelianPGroup.nonempty_mulEquiv_pi_zmod hG.1
  have hrank : Group.rank (Multiplicative G) = t := by
    have hcard := hG.1.card_eq_pow_rank
    rw [Nat.card_congr Multiplicative.toAdd, hG.2] at hcard
    exact (Nat.pow_right_injective (Fact.out : p.Prime).one_lt hcard).symm
  subst hrank
  exact ⟨{
    toFun := fun x i ↦ Multiplicative.toAdd (e (Multiplicative.ofAdd x) i)
    invFun := fun v ↦ Multiplicative.toAdd (e.symm (fun i ↦ Multiplicative.ofAdd (v i)))
    left_inv := fun x ↦ by simp
    right_inv := fun v ↦ by ext i; simp
    map_add' := fun x y ↦ by ext i; simp }⟩

/-- An incidence structure `(V, B)` (`Fintype.card V = v`) is *cyclic* (`IsCyclicDesign B`) if
there exists a cyclic permutation `σ : Equiv.Perm V` (having a single orbit generating all of `V`)
leaving `B` invariant under `β ↦ β.image σ`. -/
def IsCyclicDesign {V : Type*} [Fintype V] (B : Finset (Finset V)) : Prop :=
  ∃ σ : Equiv.Perm V,
    (∃ x₀ : V, Function.Bijective (fun i : ZMod (Fintype.card V) ↦ (σ ^ i.val) x₀)) ∧
      ∀ β ∈ B, by classical exact β.image σ ∈ B

/-- Definitional unfolding of `IsCyclicDesign`. -/
lemma isCyclicDesign_def {V : Type*} [Fintype V] (B : Finset (Finset V)) :
    IsCyclicDesign B =
      ∃ σ : Equiv.Perm V,
        (∃ x₀ : V, Function.Bijective (fun i : ZMod (Fintype.card V) ↦ (σ ^ i.val) x₀)) ∧
          ∀ β ∈ B, by classical exact β.image σ ∈ B := by
  rfl

/-- Characterization of `IsCyclicDesign` when `[DecidableEq V]`. -/
lemma isCyclicDesign_iff {V : Type*} [Fintype V] [DecidableEq V] {B : Finset (Finset V)} :
    IsCyclicDesign B ↔
      ∃ σ : Equiv.Perm V,
        (∃ x₀ : V, Function.Bijective (fun i : ZMod (Fintype.card V) ↦ (σ ^ i.val) x₀)) ∧
          ∀ β ∈ B, β.image σ ∈ B := by
  classical
  rw [isCyclicDesign_def]
  convert Iff.rfl

/-- The development `D.differenceSetDevelopment` in `ZMod v` is always a cyclic design when
`1 ≤ v` (via the shift `x ↦ x + 1`). -/
theorem isCyclicDesign_differenceSetDevelopment {v : ℕ} [NeZero v] (D : Finset (ZMod v)) :
    IsCyclicDesign D.differenceSetDevelopment := by
  let σ : Equiv.Perm (ZMod v) := Equiv.addRight (1 : ZMod v)
  refine (isCyclicDesign_iff).mpr ⟨σ, ⟨0, ?_⟩, fun β hβ ↦ ?_⟩
  · have hpow : ∀ (m : ℕ) (x : ZMod v), (σ ^ m) x = x + (m : ZMod v) := by
      intro m
      induction m with
      | zero => intro x; simp
      | succ m ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.coe_addRight]
        push_cast
        ring
    have hfun : (fun i : ZMod (Fintype.card (ZMod v)) ↦ (σ ^ i.val) 0) =
        fun i : ZMod (Fintype.card (ZMod v)) ↦ ((i.val : ℕ) : ZMod v) := by
      ext i
      rw [hpow, zero_add]
    rw [hfun]
    have hcard : Fintype.card (ZMod v) = v := ZMod.card v
    let _ : NeZero (Fintype.card (ZMod v)) := ⟨by rw [hcard]; exact NeZero.ne v⟩
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ ?_, by simp [hcard]⟩
    have ha : a.val < v := by have := ZMod.val_lt a; omega
    have hb : b.val < v := by have := ZMod.val_lt b; omega
    have hval : ((a.val : ℕ) : ZMod v).val = ((b.val : ℕ) : ZMod v).val := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
    exact ZMod.val_injective _ hval
  · rcases Finset.mem_differenceSetDevelopment_iff.mp hβ with ⟨g, rfl⟩
    refine Finset.mem_differenceSetDevelopment_iff.mpr ⟨g + 1, ?_⟩
    ext x
    simp only [Finset.mem_image, σ, Equiv.coe_addRight]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a + g, ⟨a, ha, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, by ring⟩

end ElementaryAbelianAndCyclic

section ProjectiveAndSubspaceDesigns

section

variable {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W]

/-- The `Finset` of points of `ℙ K W` belonging to a projective subspace
`L : Projectivization.Subspace K W`. -/
noncomputable def subspaceFinset (L : Projectivization.Subspace K W) : Finset (ℙ K W) :=
  let _ : Finite W := Module.finite_of_finite K
  (Set.toFinite (L : Set (ℙ K W))).toFinset

/-- Definitional unfolding of `subspaceFinset`. -/
lemma subspaceFinset_def (L : Projectivization.Subspace K W) :
    subspaceFinset L =
      let _ : Finite W := Module.finite_of_finite K
      (Set.toFinite (L : Set (ℙ K W))).toFinset := by
  rfl

/-- Membership in `subspaceFinset L` coincides with projective subspace membership. -/
@[simp, grind =]
lemma mem_subspaceFinset_iff {L : Projectivization.Subspace K W} {p : ℙ K W} :
    p ∈ subspaceFinset L ↔ p ∈ L := by
  let _ : Finite W := Module.finite_of_finite K
  exact Set.Finite.mem_toFinset _

/-- When `[Fintype (ℙ K W)]`, `subspaceFinset L` equals `Finset.univ.filter (· ∈ L)`. -/
lemma subspaceFinset_eq_filter (L : Projectivization.Subspace K W) :
    ∀ [Fintype (ℙ K W)] [DecidablePred (· ∈ L)],
      subspaceFinset L = Finset.univ.filter (· ∈ L) := by
  intro _ _
  ext p
  simp

/-- Injectivity of `L ↦ subspaceFinset L` on `Projectivization.Subspace K W`. -/
theorem subspaceFinset_injective :
    Function.Injective (subspaceFinset (K := K) (W := W)) := by
  intro L₁ L₂ h
  apply SetLike.ext
  intro p
  simpa using Finset.ext_iff.mp h p

/-- Cardinality of `subspaceFinset L` is `qBinom (Fintype.card K) (Module.finrank K L.submodule) 1`.
-/
theorem card_subspaceFinset (L : Projectivization.Subspace K W) :
    (subspaceFinset L).card = qBinom (Fintype.card K) (Module.finrank K L.submodule) 1 := by
  let _ : Finite W := Module.finite_of_finite K
  let _ : Fintype L := Fintype.ofFinite L
  have h1 : (subspaceFinset L).card = Nat.card (L : Set (ℙ K W)) := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_bij' (fun p hp ↦ ⟨p, mem_subspaceFinset_iff.mp hp⟩)
      (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun p _ ↦ mem_subspaceFinset_iff.mpr p.2) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [h1, Projectivization.Subspace.card_eq_pow_finrank_sub_one_div L, Nat.card_eq_fintype_card,
    qBinom_one_right]
  exact Nat.div_eq_of_eq_mul_left (Nat.sub_pos_of_lt Fintype.one_lt_card)
    (by rw [← qBinom_one_right, qBinom_one_right_mul_sub_one])

end

/-- The block family of `PG_d(n, q)` on `ℙ K W`: the `Finset` of point sets of all
`d`-dimensional projective subspaces (corresponding to `(d + 1)`-dimensional `K`-submodules of
`W`). -/
noncomputable def pgBlocks (K W : Type*) [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (d : ℕ) : Finset (Finset (ℙ K W)) := by
  classical
  let _ : Finite W := Module.finite_of_finite K
  let _ : Fintype W := Fintype.ofFinite W
  exact ((Finset.univ : Finset (Submodule K W)).filter
    (fun U : Submodule K W ↦ Module.finrank K U = d + 1)).image
      (fun U ↦ subspaceFinset U.projectivization)

/-- Definitional unfolding of `pgBlocks`. -/
lemma pgBlocks_def (K W : Type*) [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (d : ℕ) :
    pgBlocks K W d =
      by
        classical
        let _ : Finite W := Module.finite_of_finite K
        let _ : Fintype W := Fintype.ofFinite W
        exact ((Finset.univ : Finset (Submodule K W)).filter
          (fun U : Submodule K W ↦ Module.finrank K U = d + 1)).image
            (fun U ↦ subspaceFinset U.projectivization) := by
  rfl

section

variable {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W]

/-- Characterization of blocks belonging to `pgBlocks K W d`. -/
@[simp, grind =]
theorem mem_pgBlocks_iff {d : ℕ} {β : Finset (ℙ K W)} :
    β ∈ pgBlocks K W d ↔
      ∃ L : Projectivization.Subspace K W,
        Module.finrank K L.submodule = d + 1 ∧ subspaceFinset L = β := by
  classical
  let _ : Finite W := Module.finite_of_finite K
  let _ : Fintype W := Fintype.ofFinite W
  rw [pgBlocks_def, Finset.mem_image]
  constructor
  · rintro ⟨U, hU, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    refine ⟨U.projectivization, ?_, rfl⟩
    rwa [Projectivization.Subspace.submodule.apply_symm_apply]
  · rintro ⟨L, hdim, rfl⟩
    refine ⟨L.submodule, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdim⟩, ?_⟩
    rw [Projectivization.Subspace.submodule.symm_apply_apply]

/-- Image characterization of `pgBlocks K W d` independent of `Fintype W` instance choice. -/
private lemma pgBlocks_eq_image [Fintype W] [DecidableEq (ℙ K W)] (d : ℕ) :
    pgBlocks K W d =
      ((Finset.univ : Finset (Submodule K W)).filter
        (fun U : Submodule K W ↦ Module.finrank K U = d + 1)).image
          (fun U ↦ subspaceFinset U.projectivization) := by
  classical
  ext β
  rw [mem_pgBlocks_iff, Finset.mem_image]
  constructor
  · rintro ⟨L, hdim, rfl⟩
    refine ⟨L.submodule, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdim⟩, ?_⟩
    rw [Projectivization.Subspace.submodule.symm_apply_apply]
  · rintro ⟨U, hU, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    refine ⟨U.projectivization, ?_, rfl⟩
    rwa [Projectivization.Subspace.submodule.apply_symm_apply]

omit [FiniteDimensional K W] in
/-- Number of points of `ℙ K W` when `Module.finrank K W = m` is `qBinom (Fintype.card K) m 1`. -/
theorem card_projectivization_eq_qBinom {m : ℕ} (hW : Module.finrank K W = m) :
    ∀ [Fintype (ℙ K W)], Fintype.card (ℙ K W) = qBinom (Fintype.card K) m 1 := by
  intro _
  rw [← Nat.card_eq_fintype_card, Projectivization.card_of_finrank K W hW, qBinom_one_right,
    Nat.card_eq_fintype_card]

/-- The block count of `pgBlocks K W d` is `qBinom (Fintype.card K) (Module.finrank K W) (d + 1)`.
-/
theorem card_pgBlocks (d : ℕ) :
    (pgBlocks K W d).card = qBinom (Fintype.card K) (Module.finrank K W) (d + 1) := by
  classical
  let _ : Finite W := Module.finite_of_finite K
  let _ : Fintype W := Fintype.ofFinite W
  have hinj : Function.Injective (fun U : Submodule K W ↦ subspaceFinset U.projectivization) :=
    subspaceFinset_injective.comp Submodule.projectivization.injective
  rw [pgBlocks_eq_image, Finset.card_image_of_injective _ hinj]
  exact Submodule.card_finrank_eq (d + 1)

/-- For `1 ≤ d ≤ n`, `pgBlocks K W d` on an `(n + 1)`-dimensional `K`-space `W` is a
`([n + 1]_q, [d + 1]_q, [n - 1 choose d - 1]_q)`-BIBD. -/
theorem isBIBD_pgBlocks {n d : ℕ} (hW : Module.finrank K W = n + 1)
    (hd : 1 ≤ d) (hdn : d ≤ n) :
    ∀ [Fintype (ℙ K W)],
      (pgBlocks K W d).IsBIBD (qBinom (Fintype.card K) (n + 1) 1)
        (qBinom (Fintype.card K) (d + 1) 1) (qBinom (Fintype.card K) (n - 1) (d - 1)) := by
  intro _
  classical
  let _ : Finite W := Module.finite_of_finite K
  let _ : Fintype W := Fintype.ofFinite W
  rw [Finset.isBIBD_iff]
  refine ⟨card_projectivization_eq_qBinom hW, Nat.qBinom_pos _ (by omega), fun β hβ ↦ ?_,
    fun T hT ↦ ?_⟩
  · rcases mem_pgBlocks_iff.mp hβ with ⟨L, hdim, rfl⟩
    rw [card_subspaceFinset, hdim]
  · obtain ⟨p₁, p₂, hne, rfl⟩ := Finset.card_eq_two.mp hT
    let u : Submodule K W := (Projectivization.joinLine p₁ p₂).submodule
    have hu_dim : Module.finrank K u = 2 :=
      Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hne
    have hu_sup : u = p₁.submodule ⊔ p₂.submodule := Projectivization.submodule_joinLine p₁ p₂
    have hbij : ((pgBlocks K W d).filter ({p₁, p₂} ⊆ ·)).card =
        ((Finset.univ : Finset (Submodule K W)).filter
          (fun b : Submodule K W ↦ u ≤ b ∧ b ≤ ⊤ ∧
            Module.finrank K b = Module.finrank K u + (d - 1))).card := by
      refine Finset.card_bij
        (fun β _ ↦ (Projectivization.Subspace.span (β : Set (ℙ K W))).submodule) ?_ ?_ ?_
      · intro β hβ
        rw [Finset.mem_filter, mem_pgBlocks_iff] at hβ
        rcases hβ with ⟨⟨L, hdim, rfl⟩, hTsub⟩
        have hcoe : (subspaceFinset L : Set (ℙ K W)) = (L : Set (ℙ K W)) := by
          ext q; simp
        rw [hcoe, Projectivization.Subspace.span_coe]
        have hp₁ : p₁ ∈ L.submodule.projectivization := by
          have hm : p₁ ∈ subspaceFinset L := hTsub (Finset.mem_insert_self p₁ {p₂})
          rw [mem_subspaceFinset_iff] at hm
          rwa [Projectivization.Subspace.submodule.symm_apply_apply]
        have hp₂ : p₂ ∈ L.submodule.projectivization := by
          have hm : p₂ ∈ subspaceFinset L :=
            hTsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂))
          rw [mem_subspaceFinset_iff] at hm
          rwa [Projectivization.Subspace.submodule.symm_apply_apply]
        have huL : u ≤ L.submodule := by
          rw [hu_sup]
          exact sup_le ((Submodule.mem_projectivization_iff_submodule_le L.submodule p₁).mp hp₁)
            ((Submodule.mem_projectivization_iff_submodule_le L.submodule p₂).mp hp₂)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, huL, le_top, ?_⟩
        rw [hdim, hu_dim]
        omega
      · intro β₁ hβ₁ β₂ hβ₂ heq
        rw [Finset.mem_filter, mem_pgBlocks_iff] at hβ₁ hβ₂
        rcases hβ₁.1 with ⟨L₁, _, rfl⟩
        rcases hβ₂.1 with ⟨L₂, _, rfl⟩
        have hspan : ∀ L : Projectivization.Subspace K W,
            Projectivization.Subspace.span (subspaceFinset L : Set (ℙ K W)) = L := fun L ↦ by
          have hcoe : (subspaceFinset L : Set (ℙ K W)) = (L : Set (ℙ K W)) := by
            ext q; simp
          rw [hcoe, Projectivization.Subspace.span_coe]
        rw [hspan L₁, hspan L₂] at heq
        have hL : L₁ = L₂ := Projectivization.Subspace.submodule.injective heq
        rw [hL]
      · intro b hb
        rw [Finset.mem_filter] at hb
        refine ⟨subspaceFinset b.projectivization, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨mem_pgBlocks_iff.mpr ⟨b.projectivization, ?_, rfl⟩, ?_⟩
          · rw [Projectivization.Subspace.submodule.apply_symm_apply, hb.2.2.2, hu_dim]
            omega
          · have hp₁u : p₁.submodule ≤ u := hu_sup ▸ le_sup_left
            have hp₂u : p₂.submodule ≤ u := hu_sup ▸ le_sup_right
            intro p hp
            rw [Finset.mem_insert, Finset.mem_singleton] at hp
            rw [mem_subspaceFinset_iff, Submodule.mem_projectivization_iff_submodule_le]
            rcases hp with hp | hp
            · rw [hp]; exact hp₁u.trans hb.2.1
            · rw [hp]; exact hp₂u.trans hb.2.1
        · have hcoe : (subspaceFinset b.projectivization : Set (ℙ K W)) =
              (b.projectivization : Set (ℙ K W)) := by ext q; simp
          rw [hcoe, Projectivization.Subspace.span_coe,
            Projectivization.Subspace.submodule.apply_symm_apply]
    rw [hbij, Submodule.card_le_and_le_and_finrank_eq (u := u) (a := (⊤ : Submodule K W))
      le_top (d - 1), finrank_top K W, hW, hu_dim]
    simp

/-- For `2 ≤ n`, the point-hyperplane design `pgBlocks K W (n - 1)` is a symmetric
`([n + 1]_q, [n]_q, [n - 1]_q)`-BIBD. -/
theorem isSymmetricBIBD_pgBlocks_pred {n : ℕ}
    (hW : Module.finrank K W = n + 1) (hn : 2 ≤ n) :
    ∀ [Fintype (ℙ K W)],
      (pgBlocks K W (n - 1)).IsSymmetricBIBD (qBinom (Fintype.card K) (n + 1) 1)
        (qBinom (Fintype.card K) n 1) (qBinom (Fintype.card K) (n - 1) 1) := by
  intro _
  have hbibd : (pgBlocks K W (n - 1)).IsBIBD (qBinom (Fintype.card K) (n + 1) 1)
      (qBinom (Fintype.card K) (n - 1 + 1) 1)
      (qBinom (Fintype.card K) (n - 1) (n - 1 - 1)) :=
    isBIBD_pgBlocks hW (d := n - 1) (by omega) (by omega)
  have hsub : n - 1 + 1 = n := by omega
  have hsub2 : n - 1 - 1 = n - 2 := by omega
  rw [hsub, hsub2] at hbibd
  have hq : qBinom (Fintype.card K) (n - 1) (n - 2) = qBinom (Fintype.card K) (n - 1) 1 := by
    have hs := qBinom_symm (Fintype.card K) (n := n - 1) (k := 1) (by omega)
    have hidx : (n - 1) - 1 = n - 2 := by omega
    rwa [hidx] at hs
  rw [hq] at hbibd
  refine ⟨hbibd, ?_⟩
  rw [card_pgBlocks, hW, hsub, ← qBinom_symm (Fintype.card K) (n := n + 1) (k := 1) (by omega)]
  simp

end

/-- A *`2-(n, k, l)_q` subspace design* (`IsSubspaceDesign K W k l B`) is a `Finset.IsBIBD` on the
points of `ℙ K W` (`finrank K W = n`) whose blocks are point sets of `(k - 1)`-dimensional
projective subspaces (`k`-dimensional `K`-subspaces of `W`). -/
def IsSubspaceDesign (K W : Type*) [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (k l : ℕ) (B : Finset (Finset (ℙ K W))) : Prop :=
  let _ : Finite W := Module.finite_of_finite K
  let _ : Fintype (ℙ K W) := Fintype.ofFinite (ℙ K W)
  B.IsBIBD (qBinom (Fintype.card K) (Module.finrank K W) 1)
      (qBinom (Fintype.card K) k 1) l ∧
    ∀ β ∈ B, ∃ L : Projectivization.Subspace K W,
      Module.finrank K L.submodule = k ∧ β = subspaceFinset L

/-- Definitional unfolding of `IsSubspaceDesign`. -/
lemma isSubspaceDesign_def (K W : Type*) [Field K] [Fintype K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (k l : ℕ) (B : Finset (Finset (ℙ K W))) :
    IsSubspaceDesign K W k l B =
      (let _ : Finite W := Module.finite_of_finite K
      let _ : Fintype (ℙ K W) := Fintype.ofFinite (ℙ K W)
      B.IsBIBD (qBinom (Fintype.card K) (Module.finrank K W) 1)
          (qBinom (Fintype.card K) k 1) l ∧
        ∀ β ∈ B, ∃ L : Projectivization.Subspace K W,
          Module.finrank K L.submodule = k ∧ β = subspaceFinset L) := by
  rfl

section

variable {K W : Type*} [Field K] [Fintype K] [AddCommGroup W] [Module K W]
  [FiniteDimensional K W]

/-- Characterization of `IsSubspaceDesign`. -/
@[simp, grind =]
lemma isSubspaceDesign_iff {k l : ℕ} {B : Finset (Finset (ℙ K W))} :
    IsSubspaceDesign K W k l B ↔
      let _ : Finite W := Module.finite_of_finite K
      let _ : Fintype (ℙ K W) := Fintype.ofFinite (ℙ K W)
      B.IsBIBD (qBinom (Fintype.card K) (Module.finrank K W) 1)
          (qBinom (Fintype.card K) k 1) l ∧
        ∀ β ∈ B, ∃ L : Projectivization.Subspace K W,
          Module.finrank K L.submodule = k ∧ β = subspaceFinset L :=
  Iff.rfl

/-- `PG_d(n, q)` (`pgBlocks K W d` for `finrank K W = n + 1`, `1 ≤ d ≤ n`) is a
`2-(n + 1, d + 1, qBinom q (n - 1) (d - 1))_q` subspace design. -/
theorem pgBlocks_isSubspaceDesign {n d : ℕ} (hW : Module.finrank K W = n + 1)
    (hd : 1 ≤ d) (hdn : d ≤ n) :
    IsSubspaceDesign K W (d + 1) (qBinom (Fintype.card K) (n - 1) (d - 1)) (pgBlocks K W d) := by
  let _ : Finite W := Module.finite_of_finite K
  let _ : Fintype (ℙ K W) := Fintype.ofFinite (ℙ K W)
  have hbibd : (pgBlocks K W d).IsBIBD (qBinom (Fintype.card K) (n + 1) 1)
      (qBinom (Fintype.card K) (d + 1) 1) (qBinom (Fintype.card K) (n - 1) (d - 1)) :=
    isBIBD_pgBlocks hW hd hdn
  refine ⟨hW ▸ hbibd, fun β hβ ↦ ?_⟩
  rcases mem_pgBlocks_iff.mp hβ with ⟨L, hdim, rfl⟩
  exact ⟨L, hdim, rfl⟩

/-- Any `2-(n, k, l)_q` subspace design on `W` with `2 ≤ Module.finrank K W` satisfies
`2 ≤ k ≤ Module.finrank K W`. -/
theorem IsSubspaceDesign.two_le_and_le_finrank {k l : ℕ}
    {B : Finset (Finset (ℙ K W))} (hB : IsSubspaceDesign K W k l B)
    (hn : 2 ≤ Module.finrank K W) :
    2 ≤ k ∧ k ≤ Module.finrank K W := by
  let _ : Finite W := Module.finite_of_finite K
  let _ : Fintype (ℙ K W) := Fintype.ofFinite (ℙ K W)
  have hv2 : 2 ≤ qBinom (Fintype.card K) (Module.finrank K W) 1 := by
    rw [qBinom_one_right]
    have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
    calc
      2 ≤ 1 + Fintype.card K := by omega
      _ = ∑ i ∈ Finset.range 2, Fintype.card K ^ i := by simp [Finset.sum_range_succ]
      _ ≤ ∑ i ∈ Finset.range (Module.finrank K W), Fintype.card K ^ i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hn)
  obtain ⟨β, hβ⟩ := hB.1.nonempty hv2
  obtain ⟨L, hLdim, -⟩ := hB.2 β hβ
  have hk2 : 2 ≤ qBinom (Fintype.card K) k 1 := (hB.1.le_of_isTDesign hv2).1
  have hk_ge2 : 2 ≤ k := by
    by_contra! hlt
    have hk_le1 : qBinom (Fintype.card K) k 1 ≤ 1 := by
      interval_cases k
      · simp
      · simp
    omega
  exact ⟨hk_ge2, hLdim ▸ Submodule.finrank_le L.submodule⟩

end

end ProjectiveAndSubspaceDesigns

end

end Papers.arxiv_2307_08134
