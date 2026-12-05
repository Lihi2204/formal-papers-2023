module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joannes Vermant, Klara Stokes, "Structural
   rigidity and flexibility using graphs of groups", arXiv:2305.07588 (v1),
   https://arxiv.org/abs/2305.07588v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Papers.arxiv_2305_07588.Defs

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Groupoid of Realisations, Functoriality, Duality, and Isotropy

This module formalizes the categorical and group-theoretic structure of graph-of-groups
realisations and their motions from Section 3.1 of Vermant and Stokes (`arXiv:2305.07588v1`):

* **Groupoid of realisations** (Proposition, L319–339): `RealisationHom` and the
  `CategoryTheory.Groupoid (Realisation Γ G)` instance whose objects are graph-of-groups
  realisations $\rho \colon V \sqcup E \to S(G)$ and whose morphisms are motions
  $M \colon \rho_1 \to \rho_2$ with $\rho_1^M = \rho_2$.
* **Functoriality in the ambient group** (Proposition `GroupHom`, L343–360): every group
  homomorphism $f \colon G \to H$ induces a functor `mapRealisationFunctor Γ f` between
  groupoids of realisations, preserving identities and composition and yielding an exact
  isomorphism of groupoids for group isomorphisms.
* **Hypergraph duality** (Lemma `Dualhypergraph`, L370–387): `dualRealisationFunctor` and its
  exact inverse `dualRealisationInvFunctor` establish an involutive isomorphism between the
  groupoids of realisations of $\Gamma$ and $\Gamma^*$.
* **Self-normalising stabilisers** (Lemma `normalizer-lemma`, L391–410): exact characterisation
  of $\mathrm{Fix}(\mathrm{Stab}(y))$ for transitive actions, unconditional reverse implication,
  repaired biconditional under conjugate-rigidity (in particular for finite stabilisers), and a
  counterexample on the affine group $\mathbb{Q} \rtimes \mathbb{Q}_{>0}$ showing that the
  unqualified forward implication fails for infinite stabilisers.
* **Isotropy subgroup of motions** (Proposition `normalizer-lemmaMotions`, L418–430):
  `isotropySubgroup`, `stabilizerPiSubgroup`, and the three sufficient conditions ensuring
  $G_\rho = \prod_{x \in V \sqcup E \sqcup I} \rho(x)$ and hence
  $\rho^{M_1} = \rho^{M_2} \iff M_1 \sim M_2$.

## Main declarations

* `Papers.arxiv_2305_07588.RealisationHom`,
  `Papers.arxiv_2305_07588.instGroupoidRealisation`
* `Papers.arxiv_2305_07588.mapRealisation`,
  `Papers.arxiv_2305_07588.mapRealisationFunctor`,
  `Papers.arxiv_2305_07588.mapRealisationFunctor_id`,
  `Papers.arxiv_2305_07588.mapRealisationFunctor_comp`,
  `Papers.arxiv_2305_07588.mapRealisationFunctor_mulEquiv_comp_symm`,
  `Papers.arxiv_2305_07588.mapRealisationFunctor_mulEquiv_symm_comp`
* `Papers.arxiv_2305_07588.dualRealisation`, `Papers.arxiv_2305_07588.dualMotion`,
  `Papers.arxiv_2305_07588.dualRealisationFunctor`,
  `Papers.arxiv_2305_07588.dualRealisationInvFunctor`,
  `Papers.arxiv_2305_07588.dualRealisationFunctor_comp_inv`,
  `Papers.arxiv_2305_07588.dualRealisationInvFunctor_comp`,
  `Papers.arxiv_2305_07588.dualRealisationFunctor_comp_dual`
* `Papers.arxiv_2305_07588.fixedPoints_stabilizer_eq`,
  `Papers.arxiv_2305_07588.normalizer_stabilizer_eq_of_fixedPoints_eq_singleton`,
  `Papers.arxiv_2305_07588.normalizer_stabilizer_eq_iff_fixedPoints_eq_singleton`,
  `Papers.arxiv_2305_07588.normalizer_stabilizer_eq_iff_fixedPoints_eq_singleton_of_finite`,
  `Papers.arxiv_2305_07588.PosRatAffine`,
  `Papers.arxiv_2305_07588.dyadicAffineSubgroup`,
  `Papers.arxiv_2305_07588.normalizer_lemma_counterexample`
* `Papers.arxiv_2305_07588.isotropySubgroup`,
  `Papers.arxiv_2305_07588.stabilizerPiSubgroup`,
  `Papers.arxiv_2305_07588.isotropySubgroup_eq_of_vertex_selfNormalising`,
  `Papers.arxiv_2305_07588.isotropySubgroup_eq_of_edge_selfNormalising`,
  `Papers.arxiv_2305_07588.isotropySubgroup_eq_of_selfNormalising`,
  `Papers.arxiv_2305_07588.conjRealisation_eq_iff_motionEquiv_of_isotropySubgroup_eq`

## Source correspondence

Corresponds to Section 3.1 of `arXiv:2305.07588v1`
(`First_revision27August2024.tex`, lines 319–430):

* Proposition (L319–339): `RealisationHom`, `instGroupoidRealisation`.
* Proposition `\label{GroupHom}` (L343–360): `mapRealisationFunctor` and functoriality lemmas.
* Lemma `\label{Dualhypergraph}` (L370–387): `dualRealisationFunctor`,
  `dualRealisationInvFunctor`, and involutivity.
* Lemma `\label{normalizer-lemma}` (L391–410): `fixedPoints_stabilizer_eq`,
  `normalizer_stabilizer_eq_of_fixedPoints_eq_singleton`,
  `normalizer_stabilizer_eq_iff_fixedPoints_eq_singleton`,
  `normalizer_stabilizer_eq_iff_fixedPoints_eq_singleton_of_finite`,
  `normalizer_lemma_counterexample`.
* Proposition `\label{normalizer-lemmaMotions}` (L418–430): `isotropySubgroup`,
  `stabilizerPiSubgroup`, `isotropySubgroup_eq_stabilizerPiSubgroup`,
  `conjRealisation_eq_iff_motionEquiv_of_isotropySubgroup_eq`.

## Formalization Notes

* Lemma `\label{normalizer-lemma}` (`arXiv:2305.07588v1`, L391–410): the proof deduces
  $g \in N_G(\mathrm{Stab}(y))$ from $g\,\mathrm{Stab}(y)\,g^{-1} \subseteq \mathrm{Stab}(y)$,
  which requires equality of subgroups rather than one-sided inclusion. The reverse implication
  holds unconditionally (`normalizer_stabilizer_eq_of_fixedPoints_eq_singleton`), the
  biconditional holds whenever no conjugate of $\mathrm{Stab}(y)$ is strictly contained in
  $\mathrm{Stab}(y)$ (in particular for finite stabilisers), and
  `normalizer_lemma_counterexample` constructs a transitive action of
  $\mathbb{Q} \rtimes \mathbb{Q}_{>0}$ where the forward implication fails.
-/

public section

namespace Papers.arxiv_2305_07588

open CategoryTheory

/-! ### Groupoid of graph-of-groups realisations -/

section RealisationGroupoid

variable {V E G : Type*} [Group G] {Γ : IncidenceHypergraph V E}

/-- Composition of motions: if `σ` is a motion of `ρ₁` sending `ρ₁` to `ρ₂` and `τ` is a motion
of `ρ₂`, then the pointwise product `fun x ↦ τ x * σ x` is a motion of `ρ₁`. -/
theorem IsMotion.comp {ρ₁ ρ₂ : Realisation Γ G} {σ τ : ElemIdx Γ → G}
    (hσ : IsMotion ρ₁ σ) (hconj : conjRealisation ρ₁ σ = ρ₂) (hτ : IsMotion ρ₂ τ) :
    IsMotion ρ₁ (fun x ↦ τ x * σ x) := by
  rw [isMotion_iff]
  intro i
  have hσi := isMotion_iff.mp hσ i
  have hτi := isMotion_iff.mp hτ i
  constructor
  · have hτv : (τ (Sum.inr i))⁻¹ * τ (Sum.inl (Sum.inl i.vertex)) ∈
        conjSubgroup (σ (Sum.inl (Sum.inl i.vertex))) (ρ₁.subgroup (Sum.inl i.vertex)) := by
      simpa [← hconj] using hτi.1
    rw [mem_conjSubgroup_iff] at hτv
    have hmul := (ρ₁.subgroup (Sum.inl i.vertex)).mul_mem hσi.1 hτv
    have heq : (τ (Sum.inr i) * σ (Sum.inr i))⁻¹ *
          (τ (Sum.inl (Sum.inl i.vertex)) * σ (Sum.inl (Sum.inl i.vertex))) =
        (σ (Sum.inr i))⁻¹ * σ (Sum.inl (Sum.inl i.vertex)) *
          ((σ (Sum.inl (Sum.inl i.vertex)))⁻¹ *
            ((τ (Sum.inr i))⁻¹ * τ (Sum.inl (Sum.inl i.vertex))) *
            σ (Sum.inl (Sum.inl i.vertex))) := by
      group
    rwa [heq]
  · have hτe : (τ (Sum.inr i))⁻¹ * τ (Sum.inl (Sum.inr i.edge)) ∈
        conjSubgroup (σ (Sum.inl (Sum.inr i.edge))) (ρ₁.subgroup (Sum.inr i.edge)) := by
      simpa [← hconj] using hτi.2
    rw [mem_conjSubgroup_iff] at hτe
    have hmul := (ρ₁.subgroup (Sum.inr i.edge)).mul_mem hσi.2 hτe
    have heq : (τ (Sum.inr i) * σ (Sum.inr i))⁻¹ *
          (τ (Sum.inl (Sum.inr i.edge)) * σ (Sum.inl (Sum.inr i.edge))) =
        (σ (Sum.inr i))⁻¹ * σ (Sum.inl (Sum.inr i.edge)) *
          ((σ (Sum.inl (Sum.inr i.edge)))⁻¹ *
            ((τ (Sum.inr i))⁻¹ * τ (Sum.inl (Sum.inr i.edge))) *
            σ (Sum.inl (Sum.inr i.edge))) := by
      group
    rwa [heq]

/-- Inverse of a motion: if `σ` is a motion of `ρ₁` sending `ρ₁` to `ρ₂`, then
`fun x ↦ (σ x)⁻¹` is a motion of `ρ₂`. -/
theorem IsMotion.inv {ρ₁ ρ₂ : Realisation Γ G} {σ : ElemIdx Γ → G}
    (hσ : IsMotion ρ₁ σ) (hconj : conjRealisation ρ₁ σ = ρ₂) :
    IsMotion ρ₂ (fun x ↦ (σ x)⁻¹) := by
  rw [isMotion_iff]
  intro i
  have hσi := isMotion_iff.mp hσ i
  rw [← hconj]
  simp only [conjRealisation_subgroup, mem_conjSubgroup_iff]
  constructor
  · have hinv := (ρ₁.subgroup (Sum.inl i.vertex)).inv_mem hσi.1
    have heq : (σ (Sum.inl (Sum.inl i.vertex)))⁻¹ *
          (((σ (Sum.inr i))⁻¹)⁻¹ * (σ (Sum.inl (Sum.inl i.vertex)))⁻¹) *
          σ (Sum.inl (Sum.inl i.vertex)) =
        ((σ (Sum.inr i))⁻¹ * σ (Sum.inl (Sum.inl i.vertex)))⁻¹ := by
      group
    rwa [heq]
  · have hinv := (ρ₁.subgroup (Sum.inr i.edge)).inv_mem hσi.2
    have heq : (σ (Sum.inl (Sum.inr i.edge)))⁻¹ *
          (((σ (Sum.inr i))⁻¹)⁻¹ * (σ (Sum.inl (Sum.inr i.edge)))⁻¹) *
          σ (Sum.inl (Sum.inr i.edge)) =
        ((σ (Sum.inr i))⁻¹ * σ (Sum.inl (Sum.inr i.edge)))⁻¹ := by
      group
    rwa [heq]

theorem conjRealisation_inv (ρ : Realisation Γ G) (σ : ElemIdx Γ → G) :
    conjRealisation (conjRealisation ρ σ) (fun x ↦ (σ x)⁻¹) = ρ := by
  rw [← conjRealisation_mul]
  simp

/-- A morphism $M \colon \rho_1 \to \rho_2$ in the groupoid $\mathcal{M}$ of graph-of-groups
realisations: a motion `toFun` of `ρ₁` satisfying $\rho_1^M = \rho_2$. -/
@[ext]
structure RealisationHom (ρ₁ ρ₂ : Realisation Γ G) where
  /-- The underlying tuple $(\sigma_x)_{x \in V \sqcup E \sqcup I}$ of group elements. -/
  toFun : ElemIdx Γ → G
  /-- Proof that `toFun` is a motion of the source realisation `ρ₁`. -/
  isMotion : IsMotion ρ₁ toFun
  /-- Proof that conjugating `ρ₁` by `toFun` yields the target realisation `ρ₂`. -/
  conj_eq : conjRealisation ρ₁ toFun = ρ₂

/-- The identity morphism $(\mathrm{id}, \dots, \mathrm{id}) \colon \rho \to \rho$. -/
def RealisationHom.id (ρ : Realisation Γ G) : RealisationHom ρ ρ where
  toFun := trivialMotion 1
  isMotion := isMotion_trivialMotion ρ 1
  conj_eq := by
    rw [trivialMotion_def]
    exact conjRealisation_one ρ

/-- Composition of morphisms $M_1 \colon \rho_1 \to \rho_2$ and $M_2 \colon \rho_2 \to \rho_3$
given in diagrammatic order by $(M_2 \circ M_1)_x = (M_2)_x (M_1)_x$. -/
def RealisationHom.comp {ρ₁ ρ₂ ρ₃ : Realisation Γ G}
    (f : RealisationHom ρ₁ ρ₂) (g : RealisationHom ρ₂ ρ₃) : RealisationHom ρ₁ ρ₃ where
  toFun x := g.toFun x * f.toFun x
  isMotion := f.isMotion.comp f.conj_eq g.isMotion
  conj_eq := by
    rw [conjRealisation_mul, f.conj_eq, g.conj_eq]

/-- The inverse morphism $M^{-1} \colon \rho_2 \to \rho_1$ given by
$(M^{-1})_x = (M_x)^{-1}$. -/
def RealisationHom.inv {ρ₁ ρ₂ : Realisation Γ G}
    (f : RealisationHom ρ₁ ρ₂) : RealisationHom ρ₂ ρ₁ where
  toFun x := (f.toFun x)⁻¹
  isMotion := f.isMotion.inv f.conj_eq
  conj_eq := by
    rcases f with ⟨σ, _, hconj⟩
    subst hconj
    exact conjRealisation_inv ρ₁ σ

/-- The `CategoryTheory.Groupoid` structure on graph-of-groups realisations `Realisation Γ G`
(Proposition, L319–339). -/
instance instGroupoidRealisation : CategoryTheory.Groupoid (Realisation Γ G) where
  Hom := RealisationHom
  id := RealisationHom.id
  comp := RealisationHom.comp
  inv := RealisationHom.inv
  id_comp f := by
    ext x
    change f.toFun x * trivialMotion 1 x = f.toFun x
    simp
  comp_id f := by
    ext x
    change trivialMotion 1 x * f.toFun x = f.toFun x
    simp
  assoc f g h := by
    ext x
    change h.toFun x * (g.toFun x * f.toFun x) = (h.toFun x * g.toFun x) * f.toFun x
    rw [mul_assoc]
  inv_comp f := by
    ext x
    change f.toFun x * (f.toFun x)⁻¹ = trivialMotion 1 x
    simp
  comp_inv f := by
    ext x
    change (f.toFun x)⁻¹ * f.toFun x = trivialMotion 1 x
    simp

/-- Extensionality for morphisms in the groupoid `Realisation Γ G`. -/
@[ext]
theorem RealisationHom.hom_ext {ρ₁ ρ₂ : Realisation Γ G} {f g : ρ₁ ⟶ ρ₂}
    (h : ∀ x : ElemIdx Γ, f.toFun x = g.toFun x) : f = g :=
  RealisationHom.ext (funext h)

@[simp]
theorem RealisationHom.id_toFun (ρ : Realisation Γ G) (x : ElemIdx Γ) :
    (𝟙 ρ : ρ ⟶ ρ).toFun x = 1 :=
  trivialMotion_apply 1 x

@[simp]
theorem RealisationHom.comp_toFun {ρ₁ ρ₂ ρ₃ : Realisation Γ G}
    (f : ρ₁ ⟶ ρ₂) (g : ρ₂ ⟶ ρ₃) (x : ElemIdx Γ) :
    (f ≫ g).toFun x = g.toFun x * f.toFun x := by
  rfl

theorem RealisationHom.groupoidInv_toFun {ρ₁ ρ₂ : Realisation Γ G}
    (f : ρ₁ ⟶ ρ₂) (x : ElemIdx Γ) :
    (CategoryTheory.Groupoid.inv f).toFun x = (f.toFun x)⁻¹ := by
  rfl

@[simp]
theorem RealisationHom.inv_toFun {ρ₁ ρ₂ : Realisation Γ G}
    (f : ρ₁ ⟶ ρ₂) (x : ElemIdx Γ) :
    (CategoryTheory.inv f).toFun x = (f.toFun x)⁻¹ := by
  rw [← CategoryTheory.Groupoid.inv_eq_inv]
  rfl

@[simp]
theorem RealisationHom.eqToHom_toFun {ρ₁ ρ₂ : Realisation Γ G}
    (h : ρ₁ = ρ₂) (x : ElemIdx Γ) :
    (CategoryTheory.eqToHom h).toFun x = 1 := by
  subst h
  exact RealisationHom.id_toFun ρ₁ x

end RealisationGroupoid

/-! ### Functoriality with respect to group homomorphisms -/

section GroupHomFunctor

variable {V E G H K : Type*} [Group G] [Group H] [Group K]

/-- The pushforward graph-of-groups realisation $f_*(\rho)$ along a group homomorphism
$f \colon G \to H$, defined by $f_*(\rho)(x) = f(\rho(x))$. -/
def mapRealisation {Γ : IncidenceHypergraph V E} (f : G →* H) (ρ : Realisation Γ G) :
    Realisation Γ H where
  subgroup x := (ρ.subgroup x).map f

/-- Definitional unfolding of `mapRealisation`. -/
theorem mapRealisation_def {Γ : IncidenceHypergraph V E} (f : G →* H) (ρ : Realisation Γ G) :
    mapRealisation f ρ = ⟨fun x ↦ (ρ.subgroup x).map f⟩ := by
  rfl

@[simp]
theorem mapRealisation_subgroup {Γ : IncidenceHypergraph V E} (f : G →* H) (ρ : Realisation Γ G)
    (x : V ⊕ E) :
    (mapRealisation f ρ).subgroup x = (ρ.subgroup x).map f := by
  rfl

@[simp]
theorem mapRealisation_id {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    mapRealisation (MonoidHom.id G) ρ = ρ := by
  ext x g
  simp

theorem mapRealisation_comp {Γ : IncidenceHypergraph V E} (f : G →* H) (g : H →* K)
    (ρ : Realisation Γ G) :
    mapRealisation (g.comp f) ρ = mapRealisation g (mapRealisation f ρ) := by
  ext x k
  simp [Subgroup.map_map]

theorem isMotion_map {Γ : IncidenceHypergraph V E} (f : G →* H) {ρ : Realisation Γ G}
    {σ : ElemIdx Γ → G} (hσ : IsMotion ρ σ) :
    IsMotion (mapRealisation f ρ) (fun x ↦ f (σ x)) := by
  rw [isMotion_iff]
  intro i
  have hi := isMotion_iff.mp hσ i
  constructor
  · rw [mapRealisation_subgroup, ← map_inv, ← map_mul]
    exact Subgroup.mem_map_of_mem f hi.1
  · rw [mapRealisation_subgroup, ← map_inv, ← map_mul]
    exact Subgroup.mem_map_of_mem f hi.2

theorem conjRealisation_map {Γ : IncidenceHypergraph V E} (f : G →* H) (ρ : Realisation Γ G)
    (σ : ElemIdx Γ → G) :
    conjRealisation (mapRealisation f ρ) (fun x ↦ f (σ x)) =
      mapRealisation f (conjRealisation ρ σ) := by
  ext x y
  simp [conjSubgroup_map]

/-- The functor $f_* \colon \mathcal{M}_G \to \mathcal{M}_H$ between groupoids of realisations
induced by a group homomorphism $f \colon G \to H$ (Proposition `GroupHom`, L343–360). -/
def mapRealisationFunctor (Γ : IncidenceHypergraph V E) (f : G →* H) :
    Realisation Γ G ⥤ Realisation Γ H where
  obj ρ := mapRealisation f ρ
  map m :=
    { toFun := fun x ↦ f (m.toFun x)
      isMotion := isMotion_map f m.isMotion
      conj_eq := by rw [conjRealisation_map, m.conj_eq] }
  map_id ρ := by
    apply RealisationHom.hom_ext
    intro x
    simp
  map_comp m₁ m₂ := by
    apply RealisationHom.hom_ext
    intro x
    simp [map_mul]

@[simp]
theorem mapRealisationFunctor_obj (Γ : IncidenceHypergraph V E) (f : G →* H)
    (ρ : Realisation Γ G) :
    (mapRealisationFunctor Γ f).obj ρ = mapRealisation f ρ := by
  rfl

@[simp]
theorem mapRealisationFunctor_map_toFun (Γ : IncidenceHypergraph V E) (f : G →* H)
    {ρ₁ ρ₂ : Realisation Γ G} (m : ρ₁ ⟶ ρ₂) (x : ElemIdx Γ) :
    ((mapRealisationFunctor Γ f).map m).toFun x = f (m.toFun x) := by
  rfl

/-- Functoriality on identities: $\mathrm{id}_* = \mathrm{id}$ (Proposition `GroupHom`, L349). -/
theorem mapRealisationFunctor_id (Γ : IncidenceHypergraph V E) :
    mapRealisationFunctor Γ (MonoidHom.id G) = 𝟭 (Realisation Γ G) := by
  apply CategoryTheory.Functor.ext
  · intro ρ₁ ρ₂ m
    apply RealisationHom.hom_ext
    intro x
    simp
  · intro ρ
    exact mapRealisation_id ρ

/-- Functoriality on composition: $(g \circ f)_* = g_* \circ f_*$
(Proposition `GroupHom`, L349). -/
theorem mapRealisationFunctor_comp (Γ : IncidenceHypergraph V E) (f : G →* H) (g : H →* K) :
    mapRealisationFunctor Γ (g.comp f) =
      mapRealisationFunctor Γ f ⋙ mapRealisationFunctor Γ g := by
  apply CategoryTheory.Functor.ext
  · intro ρ₁ ρ₂ m
    apply RealisationHom.hom_ext
    intro x
    simp
  · intro ρ
    exact mapRealisation_comp f g ρ

/-- For a group isomorphism $e \colon G \simeq^* H$, the induced functors compose to the identity
on $\mathcal{M}_G$ (Proposition `GroupHom`, L349). -/
theorem mapRealisationFunctor_mulEquiv_comp_symm (Γ : IncidenceHypergraph V E) (e : G ≃* H) :
    mapRealisationFunctor Γ e.toMonoidHom ⋙ mapRealisationFunctor Γ e.symm.toMonoidHom =
      𝟭 (Realisation Γ G) := by
  rw [← mapRealisationFunctor_comp]
  have hcomp : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by
    ext x
    simp
  rw [hcomp, mapRealisationFunctor_id]

/-- For a group isomorphism $e \colon G \simeq^* H$, the induced functors compose to the identity
on $\mathcal{M}_H$ (Proposition `GroupHom`, L349). -/
theorem mapRealisationFunctor_mulEquiv_symm_comp (Γ : IncidenceHypergraph V E) (e : G ≃* H) :
    mapRealisationFunctor Γ e.symm.toMonoidHom ⋙ mapRealisationFunctor Γ e.toMonoidHom =
      𝟭 (Realisation Γ H) := by
  rw [← mapRealisationFunctor_comp]
  have hcomp : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id H := by
    ext x
    simp
  rw [hcomp, mapRealisationFunctor_id]

end GroupHomFunctor

/-! ### Dual hypergraph isomorphism of groupoids -/

section DualMotionDef

variable {V E G : Type*}

/-- Transport a tuple `σ : ElemIdx Γ → G` to `ElemIdx (dualHypergraph Γ) → G` along
`dualElemIdxEquiv Γ`. -/
def dualMotion {Γ : IncidenceHypergraph V E} (σ : ElemIdx Γ → G) :
    ElemIdx (dualHypergraph Γ) → G :=
  fun x ↦ σ ((dualElemIdxEquiv Γ).symm x)

/-- Definitional unfolding of `dualMotion`. -/
theorem dualMotion_def {Γ : IncidenceHypergraph V E} (σ : ElemIdx Γ → G) :
    dualMotion σ = fun x ↦ σ ((dualElemIdxEquiv Γ).symm x) := by
  rfl

@[simp]
theorem dualMotion_inl_inl {Γ : IncidenceHypergraph V E} (σ : ElemIdx Γ → G) (e : E) :
    dualMotion σ (Sum.inl (Sum.inl e)) = σ (Sum.inl (Sum.inr e)) := by
  simp only [dualMotion_def, dualElemIdxEquiv_symm_inl_inl]

@[simp]
theorem dualMotion_inl_inr {Γ : IncidenceHypergraph V E} (σ : ElemIdx Γ → G) (v : V) :
    dualMotion σ (Sum.inl (Sum.inr v)) = σ (Sum.inl (Sum.inl v)) := by
  simp only [dualMotion_def, dualElemIdxEquiv_symm_inl_inr]

@[simp]
theorem dualMotion_inr {Γ : IncidenceHypergraph V E} (σ : ElemIdx Γ → G)
    (i : Incidence (dualHypergraph Γ)) :
    dualMotion σ (Sum.inr i) = σ (Sum.inr ((dualIncidenceEquiv Γ).symm i)) := by
  simp only [dualMotion_def, dualElemIdxEquiv_symm_inr]

/-- Transport a tuple `τ : ElemIdx (dualHypergraph Γ) → G` back to `ElemIdx Γ → G` along
`dualElemIdxEquiv Γ`. -/
def dualMotionInv {Γ : IncidenceHypergraph V E} (τ : ElemIdx (dualHypergraph Γ) → G) :
    ElemIdx Γ → G :=
  fun x ↦ τ (dualElemIdxEquiv Γ x)

/-- Definitional unfolding of `dualMotionInv`. -/
theorem dualMotionInv_def {Γ : IncidenceHypergraph V E} (τ : ElemIdx (dualHypergraph Γ) → G) :
    dualMotionInv τ = fun x ↦ τ (dualElemIdxEquiv Γ x) := by
  rfl

@[simp]
theorem dualMotionInv_inl_inl {Γ : IncidenceHypergraph V E} (τ : ElemIdx (dualHypergraph Γ) → G)
    (v : V) :
    dualMotionInv τ (Sum.inl (Sum.inl v)) = τ (Sum.inl (Sum.inr v)) := by
  simp only [dualMotionInv_def, dualElemIdxEquiv_inl_inl]

@[simp]
theorem dualMotionInv_inl_inr {Γ : IncidenceHypergraph V E} (τ : ElemIdx (dualHypergraph Γ) → G)
    (e : E) :
    dualMotionInv τ (Sum.inl (Sum.inr e)) = τ (Sum.inl (Sum.inl e)) := by
  simp only [dualMotionInv_def, dualElemIdxEquiv_inl_inr]

@[simp]
theorem dualMotionInv_inr {Γ : IncidenceHypergraph V E} (τ : ElemIdx (dualHypergraph Γ) → G)
    (i : Incidence Γ) :
    dualMotionInv τ (Sum.inr i) = τ (Sum.inr (dualIncidenceEquiv Γ i)) := by
  simp only [dualMotionInv_def, dualElemIdxEquiv_inr]

@[simp]
theorem dualMotionInv_dualMotion {Γ : IncidenceHypergraph V E} (σ : ElemIdx Γ → G) :
    dualMotionInv (dualMotion σ) = σ := by
  funext x
  simp only [dualMotionInv_def, dualMotion_def, Equiv.symm_apply_apply]

@[simp]
theorem dualMotion_dualMotionInv {Γ : IncidenceHypergraph V E}
    (τ : ElemIdx (dualHypergraph Γ) → G) :
    dualMotion (dualMotionInv τ) = τ := by
  funext x
  simp only [dualMotion_def, dualMotionInv_def, Equiv.apply_symm_apply]

end DualMotionDef

section DualRealisationDef

variable {V E G : Type*} [Group G]

/-- The dual realisation on `dualHypergraph Γ` obtained by swapping vertex and hyperedge
subgroups of `ρ`. -/
def dualRealisation {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    Realisation (dualHypergraph Γ) G where
  subgroup
    | Sum.inl e => ρ.subgroup (Sum.inr e)
    | Sum.inr v => ρ.subgroup (Sum.inl v)

/-- Definitional unfolding of `dualRealisation`. -/
theorem dualRealisation_def {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    dualRealisation ρ =
      ⟨fun
        | Sum.inl e => ρ.subgroup (Sum.inr e)
        | Sum.inr v => ρ.subgroup (Sum.inl v)⟩ := by
  rfl

@[simp]
theorem dualRealisation_subgroup_inl {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) (e : E) :
    (dualRealisation ρ).subgroup (Sum.inl e) = ρ.subgroup (Sum.inr e) := by
  rfl

@[simp]
theorem dualRealisation_subgroup_inr {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) (v : V) :
    (dualRealisation ρ).subgroup (Sum.inr v) = ρ.subgroup (Sum.inl v) := by
  rfl

/-- Inverse dual realisation mapping `Realisation (dualHypergraph Γ) G` back to
`Realisation Γ G`. -/
def dualRealisationInv {Γ : IncidenceHypergraph V E} (ρ : Realisation (dualHypergraph Γ) G) :
    Realisation Γ G where
  subgroup
    | Sum.inl v => ρ.subgroup (Sum.inr v)
    | Sum.inr e => ρ.subgroup (Sum.inl e)

@[simp]
theorem dualRealisationInv_subgroup_inl {Γ : IncidenceHypergraph V E}
    (ρ : Realisation (dualHypergraph Γ) G) (v : V) :
    (dualRealisationInv ρ).subgroup (Sum.inl v) = ρ.subgroup (Sum.inr v) := by
  rfl

@[simp]
theorem dualRealisationInv_subgroup_inr {Γ : IncidenceHypergraph V E}
    (ρ : Realisation (dualHypergraph Γ) G) (e : E) :
    (dualRealisationInv ρ).subgroup (Sum.inr e) = ρ.subgroup (Sum.inl e) := by
  rfl

@[simp]
theorem dualRealisationInv_dualRealisation {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G) :
    dualRealisationInv (dualRealisation ρ) = ρ := by
  ext x g
  cases x <;> rfl

@[simp]
theorem dualRealisation_dualRealisationInv {Γ : IncidenceHypergraph V E}
    (ρ : Realisation (dualHypergraph Γ) G) :
    dualRealisation (dualRealisationInv ρ) = ρ := by
  ext x g
  cases x <;> rfl

theorem isMotion_dualMotion {Γ : IncidenceHypergraph V E} {ρ : Realisation Γ G}
    {σ : ElemIdx Γ → G} (hσ : IsMotion ρ σ) :
    IsMotion (dualRealisation ρ) (dualMotion σ) := by
  rw [isMotion_iff]
  intro i
  have hi := isMotion_iff.mp hσ ((dualIncidenceEquiv Γ).symm i)
  rw [dualIncidenceEquiv_symm_vertex, dualIncidenceEquiv_symm_edge] at hi
  rw [dualMotion_inr, dualMotion_inl_inl, dualMotion_inl_inr,
    dualRealisation_subgroup_inl, dualRealisation_subgroup_inr]
  exact ⟨hi.2, hi.1⟩

theorem isMotion_dualMotionInv {Γ : IncidenceHypergraph V E}
    {ρ : Realisation (dualHypergraph Γ) G} {τ : ElemIdx (dualHypergraph Γ) → G}
    (hτ : IsMotion ρ τ) :
    IsMotion (dualRealisationInv ρ) (dualMotionInv τ) := by
  rw [isMotion_iff]
  intro i
  have hi := isMotion_iff.mp hτ (dualIncidenceEquiv Γ i)
  rw [dualIncidenceEquiv_vertex, dualIncidenceEquiv_edge] at hi
  rw [dualMotionInv_inr, dualMotionInv_inl_inl, dualMotionInv_inl_inr,
    dualRealisationInv_subgroup_inl, dualRealisationInv_subgroup_inr]
  exact ⟨hi.2, hi.1⟩

theorem conjRealisation_dualMotion {Γ : IncidenceHypergraph V E} (ρ : Realisation Γ G)
    (σ : ElemIdx Γ → G) :
    conjRealisation (dualRealisation ρ) (dualMotion σ) =
      dualRealisation (conjRealisation ρ σ) := by
  ext x g
  cases x <;> simp

theorem conjRealisation_dualMotionInv {Γ : IncidenceHypergraph V E}
    (ρ : Realisation (dualHypergraph Γ) G) (τ : ElemIdx (dualHypergraph Γ) → G) :
    conjRealisation (dualRealisationInv ρ) (dualMotionInv τ) =
      dualRealisationInv (conjRealisation ρ τ) := by
  ext x g
  cases x <;> simp

end DualRealisationDef

section DualHypergraphFunctor

variable {V E : Type*}

/-- The isomorphism of groupoids $\mathcal{M}_\Gamma \to \mathcal{M}_{\Gamma^*}$ induced by
hypergraph duality (Lemma `Dualhypergraph`, L370–387). -/
def dualRealisationFunctor (Γ : IncidenceHypergraph V E) (G : Type*) [Group G] :
    Realisation Γ G ⥤ Realisation (dualHypergraph Γ) G where
  obj ρ := dualRealisation ρ
  map m :=
    { toFun := dualMotion m.toFun
      isMotion := isMotion_dualMotion m.isMotion
      conj_eq := by rw [conjRealisation_dualMotion, m.conj_eq] }
  map_id ρ := by
    apply RealisationHom.hom_ext
    intro x
    rcases x with (e | v) | i <;> simp
  map_comp m₁ m₂ := by
    apply RealisationHom.hom_ext
    intro x
    rcases x with (e | v) | i <;> simp

/-- The inverse functor $\mathcal{M}_{\Gamma^*} \to \mathcal{M}_\Gamma$ of hypergraph duality
(Lemma `Dualhypergraph`, L370–387). -/
def dualRealisationInvFunctor (Γ : IncidenceHypergraph V E) (G : Type*) [Group G] :
    Realisation (dualHypergraph Γ) G ⥤ Realisation Γ G where
  obj ρ := dualRealisationInv ρ
  map m :=
    { toFun := dualMotionInv m.toFun
      isMotion := isMotion_dualMotionInv m.isMotion
      conj_eq := by rw [conjRealisation_dualMotionInv, m.conj_eq] }
  map_id ρ := by
    apply RealisationHom.hom_ext
    intro x
    rcases x with (v | e) | i <;> simp
  map_comp m₁ m₂ := by
    apply RealisationHom.hom_ext
    intro x
    rcases x with (v | e) | i <;> simp

@[simp]
theorem dualRealisationFunctor_obj (Γ : IncidenceHypergraph V E) (G : Type*) [Group G]
    (ρ : Realisation Γ G) :
    (dualRealisationFunctor Γ G).obj ρ = dualRealisation ρ := by
  rfl

@[simp]
theorem dualRealisationFunctor_map_toFun (Γ : IncidenceHypergraph V E) (G : Type*) [Group G]
    {ρ₁ ρ₂ : Realisation Γ G} (m : ρ₁ ⟶ ρ₂) (x : ElemIdx (dualHypergraph Γ)) :
    ((dualRealisationFunctor Γ G).map m).toFun x = dualMotion m.toFun x := by
  rfl

@[simp]
theorem dualRealisationInvFunctor_obj (Γ : IncidenceHypergraph V E) (G : Type*) [Group G]
    (ρ : Realisation (dualHypergraph Γ) G) :
    (dualRealisationInvFunctor Γ G).obj ρ = dualRealisationInv ρ := by
  rfl

@[simp]
theorem dualRealisationInvFunctor_map_toFun (Γ : IncidenceHypergraph V E) (G : Type*) [Group G]
    {ρ₁ ρ₂ : Realisation (dualHypergraph Γ) G} (m : ρ₁ ⟶ ρ₂) (x : ElemIdx Γ) :
    ((dualRealisationInvFunctor Γ G).map m).toFun x = dualMotionInv m.toFun x := by
  rfl

/-- Exact inverse identity $\mathcal{M}_\Gamma \to \mathcal{M}_{\Gamma^*} \to \mathcal{M}_\Gamma$
(Lemma `Dualhypergraph`, L370–387). -/
theorem dualRealisationFunctor_comp_inv (Γ : IncidenceHypergraph V E) (G : Type*) [Group G] :
    dualRealisationFunctor Γ G ⋙ dualRealisationInvFunctor Γ G = 𝟭 (Realisation Γ G) := by
  apply CategoryTheory.Functor.ext
  · intro ρ₁ ρ₂ m
    apply RealisationHom.hom_ext
    intro x
    simp only [Functor.comp_map, Functor.id_map, RealisationHom.comp_toFun,
      RealisationHom.eqToHom_toFun, dualRealisationInvFunctor_map_toFun, mul_one, one_mul]
    exact congrFun (dualMotionInv_dualMotion m.toFun) x
  · intro ρ
    exact dualRealisationInv_dualRealisation ρ

/-- Exact inverse identity $\mathcal{M}_{\Gamma^*} \to \mathcal{M}_\Gamma \to
\mathcal{M}_{\Gamma^*}$ (Lemma `Dualhypergraph`, L370–387). -/
theorem dualRealisationInvFunctor_comp (Γ : IncidenceHypergraph V E) (G : Type*) [Group G] :
    dualRealisationInvFunctor Γ G ⋙ dualRealisationFunctor Γ G =
      𝟭 (Realisation (dualHypergraph Γ) G) := by
  apply CategoryTheory.Functor.ext
  · intro ρ₁ ρ₂ m
    apply RealisationHom.hom_ext
    intro x
    simp only [Functor.comp_map, Functor.id_map, RealisationHom.comp_toFun,
      RealisationHom.eqToHom_toFun, dualRealisationFunctor_map_toFun, mul_one, one_mul]
    exact congrFun (dualMotion_dualMotionInv m.toFun) x
  · intro ρ
    exact dualRealisation_dualRealisationInv ρ

/-- Transport functor along an equality of incidence hypergraphs. -/
def castRealisationFunctor {Γ₁ Γ₂ : IncidenceHypergraph V E} (h : Γ₁ = Γ₂)
    (G : Type*) [Group G] : Realisation Γ₁ G ⥤ Realisation Γ₂ G :=
  h ▸ 𝟭 (Realisation Γ₁ G)

private theorem cast_elemIdx_inl_inl {Γ₁ Γ₂ : IncidenceHypergraph V E} (h : Γ₁ = Γ₂) (v : V) :
    (h ▸ (Sum.inl (Sum.inl v) : ElemIdx Γ₁) : ElemIdx Γ₂) = Sum.inl (Sum.inl v) := by
  subst h; rfl

private theorem cast_elemIdx_inl_inr {Γ₁ Γ₂ : IncidenceHypergraph V E} (h : Γ₁ = Γ₂) (e : E) :
    (h ▸ (Sum.inl (Sum.inr e) : ElemIdx Γ₁) : ElemIdx Γ₂) = Sum.inl (Sum.inr e) := by
  subst h; rfl

private theorem cast_elemIdx_inr {Γ₁ Γ₂ : IncidenceHypergraph V E} (h : Γ₁ = Γ₂)
    (i : Incidence Γ₁) :
    (h ▸ (Sum.inr i : ElemIdx Γ₁) : ElemIdx Γ₂) = Sum.inr (h ▸ i) := by
  subst h; rfl

private theorem cast_incidence_vertex {Γ₁ Γ₂ : IncidenceHypergraph V E} (h : Γ₁ = Γ₂)
    (i : Incidence Γ₁) :
    (h ▸ i : Incidence Γ₂).vertex = i.vertex := by
  subst h; rfl

private theorem cast_incidence_edge {Γ₁ Γ₂ : IncidenceHypergraph V E} (h : Γ₁ = Γ₂)
    (i : Incidence Γ₁) :
    (h ▸ i : Incidence Γ₂).edge = i.edge := by
  subst h; rfl

/-- Involutive duality identity $\mathcal{M}_\Gamma \to \mathcal{M}_{\Gamma^*} \to
\mathcal{M}_{\Gamma^{**}} \cong \mathcal{M}_\Gamma$ along `dualHypergraph_dualHypergraph Γ`
(Lemma `Dualhypergraph`, L370–387). -/
theorem dualRealisationFunctor_comp_dual (Γ : IncidenceHypergraph V E) (G : Type*) [Group G] :
    dualRealisationFunctor Γ G ⋙ dualRealisationFunctor (dualHypergraph Γ) G ⋙
      castRealisationFunctor (dualHypergraph_dualHypergraph Γ) G =
      𝟭 (Realisation Γ G) := by
  have heq : dualRealisationFunctor (dualHypergraph Γ) G ⋙
      castRealisationFunctor (dualHypergraph_dualHypergraph Γ) G =
      dualRealisationInvFunctor Γ G := by
    have hdd := dualHypergraph_dualHypergraph Γ
    apply CategoryTheory.Functor.ext
    · intro ρ₁ ρ₂ m
      apply RealisationHom.hom_ext
      intro x
      have hcast : ∀ {Γ' : IncidenceHypergraph V E} (h : Γ' = Γ)
          (ρ₁' ρ₂' : Realisation Γ' G) (m' : ρ₁' ⟶ ρ₂') (y : ElemIdx Γ),
          ((castRealisationFunctor h G).map m').toFun y =
            m'.toFun (h.symm ▸ y) := by
        intro Γ' h ρ₁' ρ₂' m' y
        subst h
        rfl
      simp only [Functor.comp_map, RealisationHom.comp_toFun, RealisationHom.eqToHom_toFun,
        dualRealisationInvFunctor_map_toFun, mul_one, one_mul]
      rw [hcast hdd, dualRealisationFunctor_map_toFun]
      rcases x with (v | e) | i
      · rw [cast_elemIdx_inl_inl hdd.symm, dualMotion_inl_inl, dualMotionInv_inl_inl]
      · rw [cast_elemIdx_inl_inr hdd.symm, dualMotion_inl_inr, dualMotionInv_inl_inr]
      · rw [cast_elemIdx_inr hdd.symm, dualMotion_inr, dualMotionInv_inr]
        congr 2
        apply Incidence.ext
        · rw [dualIncidenceEquiv_symm_vertex, dualIncidenceEquiv_vertex]
          exact cast_incidence_edge hdd.symm i
        · rw [dualIncidenceEquiv_symm_edge, dualIncidenceEquiv_edge]
          exact cast_incidence_vertex hdd.symm i
    · intro ρ
      have hcastObj : ∀ {Γ' : IncidenceHypergraph V E} (h : Γ' = Γ) (ρ' : Realisation Γ' G),
          (castRealisationFunctor h G).obj ρ' = ⟨ρ'.subgroup⟩ := by
        intro Γ' h ρ'
        subst h
        rfl
      simp only [Functor.comp_obj, dualRealisationFunctor_obj, dualRealisationInvFunctor_obj]
      rw [hcastObj hdd]
      ext x g
      cases x <;> rfl
  rw [heq]
  exact dualRealisationFunctor_comp_inv Γ G

end DualHypergraphFunctor

/-! ### Self-normalising stabilisers and Erratum #1 (`normalizer-lemma`) -/

section NormalizerLemma

variable {G X : Type*} [Group G] [MulAction G X]

/-- Exact characterisation of the fixed-point set of a stabiliser under a transitive group
action: $x \in \mathrm{Fix}(\mathrm{Stab}(y))$ iff there exists $g \in G$ with $g \cdot x = y$
and $g\,\mathrm{Stab}(y)\,g^{-1} \le \mathrm{Stab}(y)$. -/
theorem fixedPoints_stabilizer_eq [MulAction.IsPretransitive G X] (y : X) :
    MulAction.fixedPoints (MulAction.stabilizer G y) X =
      { x : X | ∃ g : G, g • x = y ∧
        conjSubgroup g (MulAction.stabilizer G y) ≤ MulAction.stabilizer G y } := by
  ext x
  simp only [MulAction.mem_fixedPoints, Set.mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨g, hgx⟩ := MulAction.exists_smul_eq G x y
    refine ⟨g, hgx, ?_⟩
    intro k hk
    rw [mem_conjSubgroup_iff] at hk
    rw [MulAction.mem_stabilizer_iff]
    have hfix : (g⁻¹ * k * g) • x = x := hx ⟨g⁻¹ * k * g, hk⟩
    calc
      k • y = k • (g • x) := by rw [hgx]
      _ = g • ((g⁻¹ * k * g) • x) := by simp [mul_smul]
      _ = g • x := by rw [hfix]
      _ = y := hgx
  · rintro ⟨g, hgx, hconj⟩ ⟨h, hh⟩
    have hgh : g * h * g⁻¹ ∈ MulAction.stabilizer G y := by
      apply hconj
      rw [mem_conjSubgroup_iff]
      simpa [mul_assoc] using hh
    rw [MulAction.mem_stabilizer_iff] at hgh
    have h1 : g • (h • x) = g • x := by
      calc
        g • (h • x) = (g * h * g⁻¹) • (g • x) := by simp [mul_smul]
        _ = (g * h * g⁻¹) • y := by rw [hgx]
        _ = y := hgh
        _ = g • x := hgx.symm
    have h2 := congrArg (g⁻¹ • ·) h1
    simpa [mul_smul] using h2

/-- The orbit of $y$ under the normaliser $N_G(\mathrm{Stab}(y))$ is always contained in
$\mathrm{Fix}(\mathrm{Stab}(y))$. -/
theorem orbit_normalizer_stabilizer_subset_fixedPoints (y : X) :
    MulAction.orbit (Subgroup.normalizer (MulAction.stabilizer G y : Set G)) y ⊆
      MulAction.fixedPoints (MulAction.stabilizer G y) X := by
  rintro x ⟨⟨n, hn⟩, rfl⟩
  rw [MulAction.mem_fixedPoints]
  intro ⟨h, hh⟩
  have hconj : n⁻¹ * h * n ∈ MulAction.stabilizer G y := by
    have hinv : n⁻¹ ∈ Subgroup.normalizer (MulAction.stabilizer G y : Set G) :=
      (Subgroup.normalizer _).inv_mem hn
    have hmem : n⁻¹ * h * (n⁻¹)⁻¹ ∈ MulAction.stabilizer G y :=
      (Subgroup.mem_normalizer_iff.mp hinv h).mp hh
    simpa using hmem
  rw [MulAction.mem_stabilizer_iff] at hconj
  change h • (n • y) = n • y
  calc
    h • (n • y) = n • ((n⁻¹ * h * n) • y) := by simp [mul_smul]
    _ = n • y := by rw [hconj]

/-- Unconditional reverse direction of Lemma `normalizer-lemma` (L391–410): if
$\mathrm{Fix}(\mathrm{Stab}(y)) = \{y\}$, then $N_G(\mathrm{Stab}(y)) = \mathrm{Stab}(y)$. -/
theorem normalizer_stabilizer_eq_of_fixedPoints_eq_singleton (y : X)
    (hfix : MulAction.fixedPoints (MulAction.stabilizer G y) X = {y}) :
    Subgroup.normalizer (MulAction.stabilizer G y : Set G) = MulAction.stabilizer G y := by
  apply le_antisymm _ Subgroup.le_normalizer
  intro g hg
  have hmem : g • y ∈ MulAction.fixedPoints (MulAction.stabilizer G y) X :=
    orbit_normalizer_stabilizer_subset_fixedPoints y ⟨⟨g, hg⟩, rfl⟩
  rw [hfix, Set.mem_singleton_iff] at hmem
  exact MulAction.mem_stabilizer_iff.mpr hmem

/-- Repaired biconditional of Lemma `normalizer-lemma` (L391–410): under a transitive action, if
no conjugate of $\mathrm{Stab}(y)$ is strictly contained in $\mathrm{Stab}(y)$, then
$N_G(\mathrm{Stab}(y)) = \mathrm{Stab}(y) \iff \mathrm{Fix}(\mathrm{Stab}(y)) = \{y\}$. -/
theorem normalizer_stabilizer_eq_iff_fixedPoints_eq_singleton [MulAction.IsPretransitive G X]
    (y : X)
    (hconj : ∀ g : G,
      conjSubgroup g (MulAction.stabilizer G y) ≤ MulAction.stabilizer G y →
      conjSubgroup g (MulAction.stabilizer G y) = MulAction.stabilizer G y) :
    Subgroup.normalizer (MulAction.stabilizer G y : Set G) = MulAction.stabilizer G y ↔
      MulAction.fixedPoints (MulAction.stabilizer G y) X = {y} := by
  constructor
  · intro hnorm
    ext x
    rw [fixedPoints_stabilizer_eq, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨g, hgx, hle⟩
      have heq : conjSubgroup g (MulAction.stabilizer G y) = MulAction.stabilizer G y :=
        hconj g hle
      have hgN : g ∈ Subgroup.normalizer (MulAction.stabilizer G y : Set G) :=
        conjSubgroup_eq_self_iff_mem_normalizer.mp heq
      rw [hnorm, MulAction.mem_stabilizer_iff] at hgN
      have hgy : g • x = g • y := hgx.trans hgN.symm
      have h2 := congrArg (g⁻¹ • ·) hgy
      simpa [mul_smul] using h2
    · rintro rfl
      exact ⟨1, one_smul G x, by simp⟩
  · exact normalizer_stabilizer_eq_of_fixedPoints_eq_singleton y

/-- For a transitive action with finite stabiliser $\mathrm{Stab}(y)$, the biconditional of Lemma
`normalizer-lemma` holds without extra hypotheses. -/
theorem normalizer_stabilizer_eq_iff_fixedPoints_eq_singleton_of_finite
    [MulAction.IsPretransitive G X] (y : X) [Finite (MulAction.stabilizer G y)] :
    Subgroup.normalizer (MulAction.stabilizer G y : Set G) = MulAction.stabilizer G y ↔
      MulAction.fixedPoints (MulAction.stabilizer G y) X = {y} := by
  apply normalizer_stabilizer_eq_iff_fixedPoints_eq_singleton y
  intro g hle
  apply le_antisymm hle
  let φ : MulAction.stabilizer G y → MulAction.stabilizer G y := fun s ↦
    ⟨g * s.1 * g⁻¹, hle (by rw [mem_conjSubgroup_iff]; simp [mul_assoc])⟩
  have hφ_inj : Function.Injective φ := by
    intro s₁ s₂ h
    have hval : g * s₁.1 * g⁻¹ = g * s₂.1 * g⁻¹ := congrArg Subtype.val h
    apply Subtype.ext
    exact mul_left_cancel (mul_right_cancel hval)
  have hφ_surj : Function.Surjective φ := Finite.surjective_of_injective hφ_inj
  intro t ht
  obtain ⟨s, hs⟩ := hφ_surj ⟨t, ht⟩
  have hval : g * s.1 * g⁻¹ = t := congrArg Subtype.val hs
  rw [mem_conjSubgroup_iff]
  have heq : g⁻¹ * t * g = s.1 := by rw [← hval]; group
  rw [heq]
  exact s.2

end NormalizerLemma

/-! #### Counterexample to the unqualified forward implication of Lemma `normalizer-lemma` -/

section NormalizerCounterexample

/-- The orientation-preserving rational affine group $\mathbb{Q} \rtimes \mathbb{Q}_{>0}$,
consisting of pairs $(b, r) \in \mathbb{Q} \times \mathbb{Q}_{>0}$ with multiplication
$(b_1, r_1)(b_2, r_2) = (b_1 + r_1 b_2, r_1 r_2)$. -/
@[ext]
structure PosRatAffine where
  /-- The translation component $b \in \mathbb{Q}$. -/
  trans : ℚ
  /-- The positive dilation component $r \in \mathbb{Q}_{>0}$. -/
  scale : ℚ
  /-- Positivity of the dilation component. -/
  scale_pos : 0 < scale

/-- Group structure on `PosRatAffine` corresponding to the semidirect product
$\mathbb{Q} \rtimes \mathbb{Q}_{>0}$. -/
instance instGroupPosRatAffine : Group PosRatAffine where
  mul x y := ⟨x.trans + x.scale * y.trans, x.scale * y.scale, mul_pos x.scale_pos y.scale_pos⟩
  one := ⟨0, 1, zero_lt_one⟩
  inv x := ⟨-x.trans / x.scale, x.scale⁻¹, inv_pos.mpr x.scale_pos⟩
  mul_assoc x y z := by
    apply PosRatAffine.ext
    · change (x.trans + x.scale * y.trans) + (x.scale * y.scale) * z.trans =
        x.trans + x.scale * (y.trans + y.scale * z.trans)
      ring
    · change (x.scale * y.scale) * z.scale = x.scale * (y.scale * z.scale)
      ring
  one_mul x := by
    apply PosRatAffine.ext
    · change 0 + 1 * x.trans = x.trans
      ring
    · change 1 * x.scale = x.scale
      ring
  mul_one x := by
    apply PosRatAffine.ext
    · change x.trans + x.scale * 0 = x.trans
      ring
    · change x.scale * 1 = x.scale
      ring
  inv_mul_cancel x := by
    have hs : x.scale ≠ 0 := ne_of_gt x.scale_pos
    apply PosRatAffine.ext
    · change -x.trans / x.scale + x.scale⁻¹ * x.trans = 0
      field_simp [hs]
      ring
    · change x.scale⁻¹ * x.scale = 1
      field_simp [hs]

@[simp]
theorem PosRatAffine.one_trans : (1 : PosRatAffine).trans = 0 := by
  rfl

@[simp]
theorem PosRatAffine.one_scale : (1 : PosRatAffine).scale = 1 := by
  rfl

@[simp]
theorem PosRatAffine.mul_trans (x y : PosRatAffine) :
    (x * y).trans = x.trans + x.scale * y.trans := by
  rfl

@[simp]
theorem PosRatAffine.mul_scale (x y : PosRatAffine) :
    (x * y).scale = x.scale * y.scale := by
  rfl

@[simp]
theorem PosRatAffine.inv_trans (x : PosRatAffine) :
    x⁻¹.trans = -x.trans / x.scale := by
  rfl

@[simp]
theorem PosRatAffine.inv_scale (x : PosRatAffine) :
    x⁻¹.scale = x.scale⁻¹ := by
  rfl

/-- Explicit formula for conjugation in `PosRatAffine`. -/
theorem PosRatAffine.conj_trans (g x : PosRatAffine) :
    (g * x * g⁻¹).trans = g.scale * x.trans + (1 - x.scale) * g.trans := by
  have hs : g.scale ≠ 0 := ne_of_gt g.scale_pos
  simp only [PosRatAffine.mul_trans, PosRatAffine.mul_scale, PosRatAffine.inv_trans]
  field_simp [hs]
  ring

theorem PosRatAffine.conj_scale (g x : PosRatAffine) :
    (g * x * g⁻¹).scale = x.scale := by
  have hs : g.scale ≠ 0 := ne_of_gt g.scale_pos
  simp only [PosRatAffine.mul_scale, PosRatAffine.inv_scale]
  field_simp [hs]

/-- Predicate characterizing dyadic rationals $b \in \mathbb{Z}[1/2]$. -/
private def IsDyadic (q : ℚ) : Prop :=
  ∃ (a : ℤ) (n : ℕ), q = (a : ℚ) / (2 : ℚ) ^ n

private theorem isDyadic_zero : IsDyadic 0 :=
  ⟨0, 0, by simp⟩

private theorem isDyadic_one : IsDyadic 1 :=
  ⟨1, 0, by simp⟩

private theorem isDyadic_neg {q : ℚ} (hq : IsDyadic q) : IsDyadic (-q) := by
  rcases hq with ⟨a, n, rfl⟩
  exact ⟨-a, n, by simp [neg_div]⟩

private theorem isDyadic_add {q₁ q₂ : ℚ} (h₁ : IsDyadic q₁) (h₂ : IsDyadic q₂) :
    IsDyadic (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, n₁, rfl⟩
  rcases h₂ with ⟨a₂, n₂, rfl⟩
  refine ⟨a₁ * (2 : ℤ) ^ n₂ + a₂ * (2 : ℤ) ^ n₁, n₁ + n₂, ?_⟩
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  push_cast
  rw [pow_add]
  field_simp [h2]

private theorem isDyadic_zpow_two (m : ℤ) : IsDyadic ((2 : ℚ) ^ m) := by
  cases m with
  | ofNat k =>
    refine ⟨(2 : ℤ) ^ k, 0, ?_⟩
    simp
  | negSucc k =>
    refine ⟨1, k + 1, ?_⟩
    rw [zpow_negSucc]
    simp [one_div]

private theorem isDyadic_mul {q₁ q₂ : ℚ} (h₁ : IsDyadic q₁) (h₂ : IsDyadic q₂) :
    IsDyadic (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, n₁, rfl⟩
  rcases h₂ with ⟨a₂, n₂, rfl⟩
  refine ⟨a₁ * a₂, n₁ + n₂, ?_⟩
  push_cast
  rw [pow_add, div_mul_div_comm]

/-- A positive rational `r` with both `r` and `r⁻¹` in $\mathbb{Z}[1/2]$ is an integer power
of `2`. -/
private theorem exists_zpow_two_of_isDyadic_and_inv {r : ℚ} (hr : 0 < r)
    (h₁ : IsDyadic r) (h₂ : IsDyadic r⁻¹) : ∃ m : ℤ, r = (2 : ℚ) ^ m := by
  rcases h₁ with ⟨a, n, ha⟩
  rcases h₂ with ⟨c, k, hc⟩
  have h2n : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  have h2k : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
  have ha_pos : (0 : ℤ) < a := by
    have : (0 : ℚ) < (a : ℚ) := by
      have hmul := mul_pos hr h2n
      rw [ha, div_mul_cancel₀ _ (ne_of_gt h2n)] at hmul
      exact hmul
    exact_mod_cast this
  have hc_pos : (0 : ℤ) < c := by
    have hrinv : 0 < r⁻¹ := inv_pos.mpr hr
    have : (0 : ℚ) < (c : ℚ) := by
      have hmul := mul_pos hrinv h2k
      rw [hc, div_mul_cancel₀ _ (ne_of_gt h2k)] at hmul
      exact hmul
    exact_mod_cast this
  have hprod_rat : ((a * c : ℤ) : ℚ) = ((2 : ℚ) ^ (n + k)) := by
    have h1 : r * r⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hr)
    rw [hc, ha] at h1
    have h2ne : (2 : ℚ) ≠ 0 := by norm_num
    push_cast
    rw [pow_add]
    field_simp [h2ne] at h1 ⊢
    linarith
  have hprod_nat : a.toNat * c.toNat = 2 ^ (n + k) := by
    have ha_eq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (le_of_lt ha_pos)
    have hc_eq : (c.toNat : ℤ) = c := Int.toNat_of_nonneg (le_of_lt hc_pos)
    have hmul_int : ((a.toNat * c.toNat : ℕ) : ℤ) = a * c := by
      rw [Nat.cast_mul, ha_eq, hc_eq]
    have hz : ((a.toNat * c.toNat : ℕ) : ℚ) = ((2 ^ (n + k) : ℕ) : ℚ) := by
      rw [← Int.cast_natCast, hmul_int]
      simpa using hprod_rat
    exact_mod_cast hz
  have hdvd : a.toNat ∣ 2 ^ (n + k) := ⟨c.toNat, hprod_nat.symm⟩
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  refine ⟨(j : ℤ) - (n : ℤ), ?_⟩
  have ha_eq : (a : ℚ) = (2 : ℚ) ^ j := by
    have h1 : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (le_of_lt ha_pos)
    rw [← h1, hj]
    push_cast
    rfl
  rw [ha, ha_eq, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_natCast]

/-- The subgroup $K = \mathbb{Z}[1/2] \rtimes 2^{\mathbb{Z}} \le \mathbb{Q} \rtimes
\mathbb{Q}_{>0}$. -/
def dyadicAffineSubgroup : Subgroup PosRatAffine where
  carrier := { x : PosRatAffine | (∃ m : ℤ, x.scale = (2 : ℚ) ^ m) ∧ IsDyadic x.trans }
  one_mem' := ⟨⟨0, by simp⟩, isDyadic_zero⟩
  mul_mem' {x y} hx hy := by
    rcases hx with ⟨⟨m₁, hm₁⟩, hb₁⟩
    rcases hy with ⟨⟨m₂, hm₂⟩, hb₂⟩
    refine ⟨⟨m₁ + m₂, ?_⟩, ?_⟩
    · simp only [PosRatAffine.mul_scale, hm₁, hm₂, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    · simp only [PosRatAffine.mul_trans, hm₁]
      exact isDyadic_add hb₁ (isDyadic_mul (isDyadic_zpow_two m₁) hb₂)
  inv_mem' {x} hx := by
    rcases hx with ⟨⟨m, hm⟩, hb⟩
    refine ⟨⟨-m, ?_⟩, ?_⟩
    · simp only [PosRatAffine.inv_scale, hm, zpow_neg]
    · simp only [PosRatAffine.inv_trans, hm, div_eq_mul_inv, ← zpow_neg]
      exact isDyadic_mul (isDyadic_neg hb) (isDyadic_zpow_two (-m))

theorem mem_dyadicAffineSubgroup_iff (x : PosRatAffine) :
    x ∈ dyadicAffineSubgroup ↔
      (∃ m : ℤ, x.scale = (2 : ℚ) ^ m) ∧
      (∃ (a : ℤ) (n : ℕ), x.trans = (a : ℚ) / (2 : ℚ) ^ n) := by
  rfl

/-- The subgroup `dyadicAffineSubgroup` is self-normalising in `PosRatAffine`. -/
theorem normalizer_dyadicAffineSubgroup_eq :
    Subgroup.normalizer (dyadicAffineSubgroup : Set PosRatAffine) = dyadicAffineSubgroup := by
  apply le_antisymm _ Subgroup.le_normalizer
  intro g hg
  have h1_mem : (⟨1, 1, zero_lt_one⟩ : PosRatAffine) ∈ dyadicAffineSubgroup :=
    ⟨⟨0, by simp⟩, isDyadic_one⟩
  have h2_mem : (⟨0, 2, by norm_num⟩ : PosRatAffine) ∈ dyadicAffineSubgroup :=
    ⟨⟨1, by simp⟩, isDyadic_zero⟩
  have hgs : IsDyadic g.scale := by
    have hconj := (Subgroup.mem_normalizer_iff.mp hg ⟨1, 1, zero_lt_one⟩).mp h1_mem
    have htrans := hconj.2
    rw [PosRatAffine.conj_trans] at htrans
    simpa using htrans
  have hgs_inv : IsDyadic g.scale⁻¹ := by
    have hginv := (Subgroup.normalizer _).inv_mem hg
    have hconj := (Subgroup.mem_normalizer_iff.mp hginv ⟨1, 1, zero_lt_one⟩).mp h1_mem
    have htrans := hconj.2
    rw [PosRatAffine.conj_trans] at htrans
    simpa [PosRatAffine.inv_scale] using htrans
  have hm : ∃ m : ℤ, g.scale = (2 : ℚ) ^ m :=
    exists_zpow_two_of_isDyadic_and_inv g.scale_pos hgs hgs_inv
  have hgu : IsDyadic g.trans := by
    have hconj := (Subgroup.mem_normalizer_iff.mp hg ⟨0, 2, by norm_num⟩).mp h2_mem
    have htrans := hconj.2
    rw [PosRatAffine.conj_trans] at htrans
    have hneg : IsDyadic (-g.trans) := by
      have : g.scale * 0 + (1 - 2) * g.trans = -g.trans := by ring
      rwa [this] at htrans
    simpa using isDyadic_neg hneg
  exact ⟨hm, hgu⟩

private theorem one_third_ne_zpow_two (m : ℤ) : (1 / 3 : ℚ) ≠ (2 : ℚ) ^ m := by
  intro h
  cases m with
  | ofNat k =>
    have hpow : (1 / 3 : ℚ) = (2 : ℚ) ^ k := by
      simpa using h
    have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ k := one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2)
    linarith
  | negSucc k =>
    rw [zpow_negSucc] at h
    have hpow : (2 : ℚ) ^ (k + 1) = 3 := by
      have hne : (2 : ℚ) ^ (k + 1) ≠ 0 := by positivity
      field_simp [hne] at h
      linarith
    have hnat : 2 ^ (k + 1) = 3 := by exact_mod_cast hpow
    have heven : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (Nat.succ_ne_zero k)
    rw [hnat] at heven
    omega

/-- Counterexample to the forward implication of Lemma `normalizer-lemma` (`arXiv:2305.07588v1`,
L391–410): for the transitive left action of `PosRatAffine` ($\mathbb{Q} \rtimes \mathbb{Q}_{>0}$)
on `PosRatAffine ⧸ dyadicAffineSubgroup`, the stabiliser of the base coset
`y = ((1 : PosRatAffine) : PosRatAffine ⧸ dyadicAffineSubgroup)` is self-normalising, yet its
fixed-point set strictly contains `{y}` (witnessed by `(0, 1/3) • y`). -/
theorem normalizer_lemma_counterexample :
    let y : PosRatAffine ⧸ dyadicAffineSubgroup := ((1 : PosRatAffine) : _)
    MulAction.IsPretransitive PosRatAffine (PosRatAffine ⧸ dyadicAffineSubgroup) ∧
    Subgroup.normalizer (MulAction.stabilizer PosRatAffine y : Set PosRatAffine) =
      MulAction.stabilizer PosRatAffine y ∧
    MulAction.fixedPoints (MulAction.stabilizer PosRatAffine y)
      (PosRatAffine ⧸ dyadicAffineSubgroup) ≠ {y} := by
  intro y
  have hstab : MulAction.stabilizer PosRatAffine y = dyadicAffineSubgroup := by
    ext g
    rw [MulAction.mem_stabilizer_iff]
    change ((g * 1 : PosRatAffine) : PosRatAffine ⧸ dyadicAffineSubgroup) =
      ((1 : PosRatAffine) : PosRatAffine ⧸ dyadicAffineSubgroup) ↔ g ∈ dyadicAffineSubgroup
    rw [mul_one, QuotientGroup.eq]
    simp
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [hstab]
    exact normalizer_dyadicAffineSubgroup_eq
  · intro hfix
    let g₀ : PosRatAffine := ⟨0, 1 / 3, by norm_num⟩
    let x : PosRatAffine ⧸ dyadicAffineSubgroup := g₀ • y
    have hx_mem : x ∈ MulAction.fixedPoints (MulAction.stabilizer PosRatAffine y)
        (PosRatAffine ⧸ dyadicAffineSubgroup) := by
      rw [MulAction.mem_fixedPoints]
      intro ⟨k, hk⟩
      rw [hstab] at hk
      change ((k * (g₀ * 1) : PosRatAffine) : PosRatAffine ⧸ dyadicAffineSubgroup) =
        ((g₀ * 1 : PosRatAffine) : PosRatAffine ⧸ dyadicAffineSubgroup)
      rw [mul_one, QuotientGroup.eq]
      have hconj : (k * g₀)⁻¹ * g₀ = g₀⁻¹ * k⁻¹ * g₀ := by group
      rw [hconj]
      have hk_inv : k⁻¹ ∈ dyadicAffineSubgroup := dyadicAffineSubgroup.inv_mem hk
      rcases hk_inv with ⟨⟨m, hm⟩, hb⟩
      refine ⟨⟨m, ?_⟩, ?_⟩
      · have hs := PosRatAffine.conj_scale g₀⁻¹ k⁻¹
        simpa [hm] using hs
      · have ht := PosRatAffine.conj_trans g₀⁻¹ k⁻¹
        have htr : (g₀⁻¹ * k⁻¹ * g₀).trans = 3 * k⁻¹.trans := by
          have : g₀⁻¹.trans = 0 := by simp [g₀]
          have hsc : g₀⁻¹.scale = 3 := by simp [g₀]
          simpa [this, hsc] using ht
        rw [htr]
        exact isDyadic_mul ⟨3, 0, by simp⟩ hb
    rw [hfix, Set.mem_singleton_iff] at hx_mem
    have hg₀ : g₀ ∈ dyadicAffineSubgroup := by
      rw [← hstab, MulAction.mem_stabilizer_iff]
      exact hx_mem
    rcases hg₀.1 with ⟨m, hm⟩
    exact one_third_ne_zpow_two m hm

end NormalizerCounterexample

/-! ### Isotropy subgroup of motions (Proposition `normalizer-lemmaMotions`) -/

section IsotropySubgroup

variable {V E G : Type*} [Group G] {Γ : IncidenceHypergraph V E}

/-- The isotropy subgroup $G_\rho = \{M \in G^{V \sqcup E \sqcup I} \mid M \text{ is a motion
of } \rho \text{ and } \rho^M = \rho\}$ (Proposition `normalizer-lemmaMotions`, L413–430). -/
def isotropySubgroup (ρ : Realisation Γ G) : Subgroup (ElemIdx Γ → G) where
  carrier := { σ : ElemIdx Γ → G | IsMotion ρ σ ∧ conjRealisation ρ σ = ρ }
  one_mem' := by
    have hone : (1 : ElemIdx Γ → G) = trivialMotion 1 := by
      funext x
      simp
    refine ⟨?_, conjRealisation_one ρ⟩
    rw [hone]
    exact isMotion_trivialMotion ρ 1
  mul_mem' {τ σ} hτ hσ :=
    ⟨hσ.1.comp hσ.2 hτ.1, by
      change conjRealisation ρ (fun x ↦ τ x * σ x) = ρ
      rw [conjRealisation_mul, hσ.2, hτ.2]⟩
  inv_mem' {σ} hσ :=
    ⟨hσ.1.inv hσ.2, by
      change conjRealisation ρ (fun x ↦ (σ x)⁻¹) = ρ
      conv_lhs => rw [← hσ.2]
      exact conjRealisation_inv ρ σ⟩

@[simp]
theorem mem_isotropySubgroup_iff (ρ : Realisation Γ G) (σ : ElemIdx Γ → G) :
    σ ∈ isotropySubgroup ρ ↔ IsMotion ρ σ ∧ conjRealisation ρ σ = ρ := by
  rfl

/-- The product subgroup $\prod_{x \in V \sqcup E \sqcup I} \rho(x) \le G^{V \sqcup E \sqcup I}$. -/
def stabilizerPiSubgroup (ρ : Realisation Γ G) : Subgroup (ElemIdx Γ → G) :=
  Subgroup.pi Set.univ (fun x ↦ ρ.subgroupAt x)

/-- Definitional unfolding of `stabilizerPiSubgroup`. -/
theorem stabilizerPiSubgroup_def (ρ : Realisation Γ G) :
    stabilizerPiSubgroup ρ = Subgroup.pi Set.univ (fun x ↦ ρ.subgroupAt x) := by
  rfl

@[simp]
theorem mem_stabilizerPiSubgroup_iff (ρ : Realisation Γ G) (σ : ElemIdx Γ → G) :
    σ ∈ stabilizerPiSubgroup ρ ↔ ∀ x : ElemIdx Γ, σ x ∈ ρ.subgroupAt x := by
  simp only [stabilizerPiSubgroup_def, Subgroup.mem_pi, Set.mem_univ, forall_const]

/-- Every tuple with $\sigma_x \in \rho(x)$ for all $x$ lies in the isotropy subgroup $G_\rho$. -/
theorem stabilizerPiSubgroup_le_isotropySubgroup (ρ : Realisation Γ G) :
    stabilizerPiSubgroup ρ ≤ isotropySubgroup ρ := by
  intro σ hσ
  rw [mem_stabilizerPiSubgroup_iff] at hσ
  exact ⟨isMotion_of_forall_mem hσ, conjRealisation_eq_self_of_forall_mem hσ⟩

private theorem mem_subgroupAt_inr_of_mem {ρ : Realisation Γ G} {σ : ElemIdx Γ → G}
    (hM : IsMotion ρ σ)
    (hv : ∀ v : V, σ (Sum.inl (Sum.inl v)) ∈ ρ.subgroup (Sum.inl v))
    (he : ∀ e : E, σ (Sum.inl (Sum.inr e)) ∈ ρ.subgroup (Sum.inr e))
    (i : Incidence Γ) :
    σ (Sum.inr i) ∈ ρ.subgroupAt (Sum.inr i) := by
  have hi := isMotion_iff.mp hM i
  rw [Realisation.subgroupAt_inr]
  constructor
  · have hmul := (ρ.subgroup (Sum.inl i.vertex)).mul_mem (hv i.vertex)
      ((ρ.subgroup (Sum.inl i.vertex)).inv_mem hi.1)
    have hEq : σ (Sum.inr i) =
        σ (Sum.inl (Sum.inl i.vertex)) *
          ((σ (Sum.inr i))⁻¹ * σ (Sum.inl (Sum.inl i.vertex)))⁻¹ := by
      group
    rwa [hEq]
  · have hmul := (ρ.subgroup (Sum.inr i.edge)).mul_mem (he i.edge)
      ((ρ.subgroup (Sum.inr i.edge)).inv_mem hi.2)
    have hEq : σ (Sum.inr i) =
        σ (Sum.inl (Sum.inr i.edge)) *
          ((σ (Sum.inr i))⁻¹ * σ (Sum.inl (Sum.inr i.edge)))⁻¹ := by
      group
    rwa [hEq]

/-- Proposition `normalizer-lemmaMotions`, condition (1) (L418–430): if every vertex subgroup is
self-normalising and every hyperedge subgroup equals the intersection of its incident vertex
subgroups, then $G_\rho = \prod_x \rho(x)$. -/
theorem isotropySubgroup_eq_of_vertex_selfNormalising (ρ : Realisation Γ G)
    (hnorm : ∀ v : V,
      Subgroup.normalizer (ρ.subgroup (Sum.inl v) : Set G) = ρ.subgroup (Sum.inl v))
    (hedge : ∀ e : E,
      ρ.subgroup (Sum.inr e) = ⨅ v : { v : V // Γ.inc v e }, ρ.subgroup (Sum.inl v.1)) :
    isotropySubgroup ρ = stabilizerPiSubgroup ρ := by
  apply le_antisymm _ (stabilizerPiSubgroup_le_isotropySubgroup ρ)
  intro σ ⟨hM, hconj⟩
  rw [mem_stabilizerPiSubgroup_iff]
  have hv : ∀ v : V, σ (Sum.inl (Sum.inl v)) ∈ ρ.subgroup (Sum.inl v) := by
    intro v
    have hcv : conjSubgroup (σ (Sum.inl (Sum.inl v))) (ρ.subgroup (Sum.inl v)) =
        ρ.subgroup (Sum.inl v) := by
      simpa using congrArg (fun ρ' ↦ ρ'.subgroup (Sum.inl v)) hconj
    rw [conjSubgroup_eq_self_iff_mem_normalizer, hnorm v] at hcv
    exact hcv
  have he : ∀ e : E, σ (Sum.inl (Sum.inr e)) ∈ ρ.subgroup (Sum.inr e) := by
    intro e
    rw [hedge e, Subgroup.mem_iInf]
    rintro ⟨v, hve⟩
    let i : Incidence Γ := ⟨v, e, hve⟩
    have hi := isMotion_iff.mp hM i
    have he_le : ρ.subgroup (Sum.inr e) ≤ ρ.subgroup (Sum.inl v) := by
      rw [hedge e]
      exact iInf_le (fun u : { v : V // Γ.inc v e } ↦ ρ.subgroup (Sum.inl u.1)) ⟨v, hve⟩
    have hmul := (ρ.subgroup (Sum.inl v)).mul_mem
      ((ρ.subgroup (Sum.inl v)).mul_mem (hv v)
        ((ρ.subgroup (Sum.inl v)).inv_mem hi.1))
      (he_le hi.2)
    have hEq : σ (Sum.inl (Sum.inr e)) =
        σ (Sum.inl (Sum.inl v)) *
          ((σ (Sum.inr i))⁻¹ * σ (Sum.inl (Sum.inl v)))⁻¹ *
          ((σ (Sum.inr i))⁻¹ * σ (Sum.inl (Sum.inr e))) := by
      group
    rwa [hEq]
  intro x
  rcases x with (v | e) | i
  · rw [Realisation.subgroupAt_inl]
    exact hv v
  · rw [Realisation.subgroupAt_inl]
    exact he e
  · exact mem_subgroupAt_inr_of_mem hM hv he i

/-- Proposition `normalizer-lemmaMotions`, condition (2) (L418–430): if every hyperedge subgroup
is self-normalising and every vertex subgroup equals the intersection of its incident hyperedge
subgroups, then $G_\rho = \prod_x \rho(x)$ (proved by duality from condition (1)). -/
theorem isotropySubgroup_eq_of_edge_selfNormalising (ρ : Realisation Γ G)
    (hnorm : ∀ e : E,
      Subgroup.normalizer (ρ.subgroup (Sum.inr e) : Set G) = ρ.subgroup (Sum.inr e))
    (hvert : ∀ v : V,
      ρ.subgroup (Sum.inl v) = ⨅ e : { e : E // Γ.inc v e }, ρ.subgroup (Sum.inr e.1)) :
    isotropySubgroup ρ = stabilizerPiSubgroup ρ := by
  have hdual : isotropySubgroup (dualRealisation ρ) = stabilizerPiSubgroup (dualRealisation ρ) := by
    apply isotropySubgroup_eq_of_vertex_selfNormalising (dualRealisation ρ)
    · intro e
      exact hnorm e
    · intro v
      rw [dualRealisation_subgroup_inr, hvert v]
      ext g
      simp only [Subgroup.mem_iInf, dualRealisation_subgroup_inl]
      constructor
      · intro h ⟨e, he⟩
        exact h ⟨e, (dualHypergraph_inc Γ e v).mp he⟩
      · intro h ⟨e, he⟩
        exact h ⟨e, (dualHypergraph_inc Γ e v).mpr he⟩
  apply le_antisymm _ (stabilizerPiSubgroup_le_isotropySubgroup ρ)
  intro σ ⟨hM, hconj⟩
  have hdmem : dualMotion σ ∈ isotropySubgroup (dualRealisation ρ) := by
    refine ⟨isMotion_dualMotion hM, ?_⟩
    rw [conjRealisation_dualMotion, hconj]
  rw [hdual, mem_stabilizerPiSubgroup_iff] at hdmem
  rw [mem_stabilizerPiSubgroup_iff]
  intro x
  rcases x with (v | e) | i
  · have h := hdmem (Sum.inl (Sum.inr v))
    rw [dualMotion_inl_inr, Realisation.subgroupAt_inl, dualRealisation_subgroup_inr] at h
    rw [Realisation.subgroupAt_inl]
    exact h
  · have h := hdmem (Sum.inl (Sum.inl e))
    rw [dualMotion_inl_inl, Realisation.subgroupAt_inl, dualRealisation_subgroup_inl] at h
    rw [Realisation.subgroupAt_inl]
    exact h
  · have hi := hdmem (Sum.inr (dualIncidenceEquiv Γ i))
    rw [dualMotion_inr, Equiv.symm_apply_apply, Realisation.subgroupAt_inr,
      dualIncidenceEquiv_vertex, dualIncidenceEquiv_edge,
      dualRealisation_subgroup_inl, dualRealisation_subgroup_inr] at hi
    rw [Realisation.subgroupAt_inr]
    exact ⟨hi.2, hi.1⟩

/-- Proposition `normalizer-lemmaMotions`, condition (3) (L418–430): if every vertex and hyperedge
subgroup is self-normalising, then $G_\rho = \prod_x \rho(x)$. -/
theorem isotropySubgroup_eq_of_selfNormalising (ρ : Realisation Γ G)
    (hnorm : ∀ x : V ⊕ E, Subgroup.normalizer (ρ.subgroup x : Set G) = ρ.subgroup x) :
    isotropySubgroup ρ = stabilizerPiSubgroup ρ := by
  apply le_antisymm _ (stabilizerPiSubgroup_le_isotropySubgroup ρ)
  intro σ ⟨hM, hconj⟩
  rw [mem_stabilizerPiSubgroup_iff]
  have hx : ∀ x : V ⊕ E, σ (Sum.inl x) ∈ ρ.subgroup x := by
    intro x
    have hcx : conjSubgroup (σ (Sum.inl x)) (ρ.subgroup x) = ρ.subgroup x := by
      simpa using congrArg (fun ρ' ↦ ρ'.subgroup x) hconj
    rw [conjSubgroup_eq_self_iff_mem_normalizer, hnorm x] at hcx
    exact hcx
  intro y
  rcases y with x | i
  · rw [Realisation.subgroupAt_inl]
    exact hx x
  · exact mem_subgroupAt_inr_of_mem hM (fun v ↦ hx (Sum.inl v)) (fun e ↦ hx (Sum.inr e)) i

/-- Proposition `normalizer-lemmaMotions` (L418–430): unified statement combining conditions
(1), (2), and (3). -/
theorem isotropySubgroup_eq_stabilizerPiSubgroup (ρ : Realisation Γ G)
    (h : ((∀ v : V,
            Subgroup.normalizer (ρ.subgroup (Sum.inl v) : Set G) = ρ.subgroup (Sum.inl v)) ∧
          (∀ e : E,
            ρ.subgroup (Sum.inr e) = ⨅ v : { v : V // Γ.inc v e }, ρ.subgroup (Sum.inl v.1))) ∨
         ((∀ e : E,
            Subgroup.normalizer (ρ.subgroup (Sum.inr e) : Set G) = ρ.subgroup (Sum.inr e)) ∧
          (∀ v : V,
            ρ.subgroup (Sum.inl v) = ⨅ e : { e : E // Γ.inc v e }, ρ.subgroup (Sum.inr e.1))) ∨
         (∀ x : V ⊕ E, Subgroup.normalizer (ρ.subgroup x : Set G) = ρ.subgroup x)) :
    isotropySubgroup ρ = stabilizerPiSubgroup ρ := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3
  · exact isotropySubgroup_eq_of_vertex_selfNormalising ρ h1 h2
  · exact isotropySubgroup_eq_of_edge_selfNormalising ρ h1 h2
  · exact isotropySubgroup_eq_of_selfNormalising ρ h3

/-- Corollary (L412–416): whenever $G_\rho = \prod_x \rho(x)$, two motions of $\rho$ yield the
same conjugated realisation if and only if they are equivalent. -/
theorem conjRealisation_eq_iff_motionEquiv_of_isotropySubgroup_eq {ρ : Realisation Γ G}
    (hiso : isotropySubgroup ρ = stabilizerPiSubgroup ρ)
    {σ₁ σ₂ : ElemIdx Γ → G} (h₁ : IsMotion ρ σ₁) (h₂ : IsMotion ρ σ₂) :
    conjRealisation ρ σ₁ = conjRealisation ρ σ₂ ↔ MotionEquiv ρ σ₁ σ₂ := by
  constructor
  · intro hconj
    let m₁ : ρ ⟶ conjRealisation ρ σ₁ := ⟨σ₁, h₁, rfl⟩
    let m₂ : ρ ⟶ conjRealisation ρ σ₁ := ⟨σ₂, h₂, hconj.symm⟩
    let loop : ρ ⟶ ρ := m₁ ≫ CategoryTheory.Groupoid.inv m₂
    have hmem : loop.toFun ∈ isotropySubgroup ρ := ⟨loop.isMotion, loop.conj_eq⟩
    rw [hiso, mem_stabilizerPiSubgroup_iff] at hmem
    rw [motionEquiv_iff]
    exact hmem
  · exact MotionEquiv.conjRealisation_eq

/-- Under any of the three conditions of Proposition `normalizer-lemmaMotions`, two motions of
$\rho$ produce equal conjugated realisations if and only if they are equivalent. -/
theorem conjRealisation_eq_iff_motionEquiv (ρ : Realisation Γ G)
    (h : ((∀ v : V,
            Subgroup.normalizer (ρ.subgroup (Sum.inl v) : Set G) = ρ.subgroup (Sum.inl v)) ∧
          (∀ e : E,
            ρ.subgroup (Sum.inr e) = ⨅ v : { v : V // Γ.inc v e }, ρ.subgroup (Sum.inl v.1))) ∨
         ((∀ e : E,
            Subgroup.normalizer (ρ.subgroup (Sum.inr e) : Set G) = ρ.subgroup (Sum.inr e)) ∧
          (∀ v : V,
            ρ.subgroup (Sum.inl v) = ⨅ e : { e : E // Γ.inc v e }, ρ.subgroup (Sum.inr e.1))) ∨
         (∀ x : V ⊕ E, Subgroup.normalizer (ρ.subgroup x : Set G) = ρ.subgroup x))
    {σ₁ σ₂ : ElemIdx Γ → G} (h₁ : IsMotion ρ σ₁) (h₂ : IsMotion ρ σ₂) :
    conjRealisation ρ σ₁ = conjRealisation ρ σ₂ ↔ MotionEquiv ρ σ₁ σ₂ :=
  conjRealisation_eq_iff_motionEquiv_of_isotropySubgroup_eq
    (isotropySubgroup_eq_stabilizerPiSubgroup ρ h) h₁ h₂

end IsotropySubgroup

end Papers.arxiv_2305_07588
