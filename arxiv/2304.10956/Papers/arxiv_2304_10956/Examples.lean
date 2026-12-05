module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lingyuan Ye, "Ultraposet, Distributive Lattice,
and Coherent Locale", arXiv:2304.10956 (v1), https://arxiv.org/abs/2304.10956v1. Original paper
copyright (c) 2023 Lingyuan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2304_10956/README.md. -/

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.Order.Sum.Order
public import Papers.arxiv_2304_10956.Categories
public import Papers.arxiv_2304_10956.Constructions

/-!
# First-Order Łoś Theorem, Scott-Continuous Embedding, and Categorical Limits and Coproducts

This module formalizes Łoś's ultraproduct theorem for first-order theories, the characterization
of left ultrafunctors between canonical complete-lattice ultraposets as Scott-continuous maps
(yielding the full-and-faithful embedding $\mathbf{CPos} \hookrightarrow \mathbf{UltLPos}$),
categorical hom-poset completeness for $\mathbf{UltLPos}$ and $\mathbf{UltRPos}$, and products,
terminal objects, initial objects, and binary coproducts of ultraposets from Sections 1 and 2 of
Lingyuan Ye, *Ultraposet, Distributive Lattice, and Coherent Locale* (`arXiv:2304.10956v1`),
proved under standard Lean axioms.

## Main declarations

- `los_ultraproduct_model`: Łoś's ultraproduct theorem for models of a first-order theory $T$.
- `CanonicalUltra.isLeftUltrafunctor_iff_scottContinuous`, `cposToUltLPos`,
  `fullyFaithfulCposToUltLPos`: Scott-continuity characterization and full-and-faithful embedding
  $\mathbf{CPos} \hookrightarrow \mathbf{UltLPos}$.
- `UltLPos.Hom.instCompleteLattice`, `UltRPos.Hom.instCompleteLattice`: categorical hom-poset
  completeness when the codomain is a complete lattice.
- `instUltraposetPi`, `instUltraposetProd`, `instUltraposetPUnit`, `instUltraposetPEmpty`,
  `Ultraposet.eq_of_isEmpty`, `instUltraposetSum`: products, terminal/initial ultraposets, and
  binary coproducts with universal properties in `UltLPos`, `UltRPos`, `UltPos`.

## Formalization Notes

None.
-/

public section

open CategoryTheory

namespace Papers.arxiv_2304_10956

universe u

/-! ### 1. Łoś's Ultraproduct Theorem for First-Order Logic -/

/-- Łoś's ultraproduct theorem for first-order theories: if $\{M_s\}_{s \in S}$ is a family of
nonempty models of a first-order theory $T$ and $\mu$ is an ultrafilter on $S$, then the
ultraproduct $\prod_\mu M_s$ is again a model of $T$. -/
theorem los_ultraproduct_model {L : FirstOrder.Language} {T : L.Theory} {S : Type*}
    (M : S → Type*) [∀ s, L.Structure (M s)] [∀ s, Nonempty (M s)] [∀ s, M s ⊨ T]
    (μ : Ultrafilter S) : ((μ : Filter S).Product M) ⊨ T :=
  (FirstOrder.Language.Theory.model_iff T).mpr fun φ hφ ↦
    (FirstOrder.Language.Ultraproduct.sentence_realize φ).mpr <|
      Filter.Eventually.of_forall fun _ ↦
        FirstOrder.Language.Theory.realize_sentence_of_mem T hφ

/-! ### 2. Canonical Ultrastructure, Scott Continuity, and `CPos ⥤ UltLPos` -/

namespace CanonicalUltra

private lemma finset_exists_upper_bound_of_directed {I : Type u} [Preorder I] [IsDirectedOrder I]
    [Nonempty I] (t : Finset I) : ∃ m : I, ∀ i ∈ t, i ≤ m := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨m⟩ := ‹Nonempty I›
    exact ⟨m, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | @insert a s _ ih =>
    obtain ⟨m₀, hm₀⟩ := ih
    obtain ⟨m, ham, hm₀m⟩ := directed_of (· ≤ ·) a m₀
    refine ⟨m, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact ham
    · exact (hm₀ i his).trans hm₀m

private lemma exists_ultrafilter_mem_Ici_of_directed (I : Type u) [Preorder I] [IsDirectedOrder I]
    [Nonempty I] : ∃ μ : Ultrafilter I, ∀ i : I, Set.Ici i ∈ μ := by
  refine exists_ultrafilter_of_finite_iInter_nonempty (K := fun i : I ↦ Set.Ici i) fun t ↦ ?_
  obtain ⟨m, hm⟩ := finset_exists_upper_bound_of_directed t
  exact ⟨m, Set.mem_iInter₂.mpr fun i hi ↦ hm i hi⟩

private lemma val_ultraprod_eq_iSup_of_mem_Ici {I M : Type u} [Preorder I] [CompleteLattice M]
    {p : I → M} (hp : Monotone p) {μ : Ultrafilter I} (hμ : ∀ i : I, Set.Ici i ∈ μ) :
    (Ultraposet.ultraprod (fun i : I ↦ ofVal (p i)) μ).val = ⨆ i : I, p i := by
  rw [val_ultraprod]
  refine le_antisymm (iSup₂_le fun A hA ↦ ?_) (iSup_le fun i ↦ ?_)
  · obtain ⟨i₀, hi₀⟩ := Filter.nonempty_of_mem (f := (μ : Filter I)) hA
    exact (iInf₂_le i₀ hi₀).trans (le_iSup p i₀)
  · refine le_trans ?_
      (le_iSup₂ (f := fun A _ ↦ ⨅ j ∈ A, (ofVal (p j)).val) (Set.Ici i) (hμ i))
    exact le_iInf₂ fun j hj ↦ hp hj

/-- For complete lattices `L₁` and `L₂` equipped with the canonical ultrastructure, a function
`φ : L₁ → L₂` induces a left ultrafunctor `CanonicalUltra L₁ → CanonicalUltra L₂` if and only if
`φ` is Scott-continuous (monotone and preserving sups of nonempty directed sets). -/
theorem isLeftUltrafunctor_iff_scottContinuous {L₁ L₂ : Type u} [CompleteLattice L₁]
    [CompleteLattice L₂] {φ : L₁ → L₂} :
    IsLeftUltrafunctor (fun x : CanonicalUltra L₁ ↦ ofVal (φ x.val)) ↔ ScottContinuous φ := by
  constructor
  · rintro ⟨hmono_ultra, hleft⟩
    have hmono : Monotone φ := fun a b hab ↦ hmono_ultra (a := ofVal a) (b := ofVal b) hab
    rw [scottContinuous_iff_map_sSup]
    intro d hne hdir
    let _ : Nonempty ↥d := hne.to_subtype
    let _ : IsDirectedOrder ↥d :=
      ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦
        let ⟨c, hc, hac, hbc⟩ := hdir a ha b hb; ⟨⟨c, hc⟩, hac, hbc⟩⟩
    obtain ⟨μ, hμ⟩ := exists_ultrafilter_mem_Ici_of_directed ↥d
    have hp : Monotone (Subtype.val : ↥d → L₁) := fun _ _ h ↦ h
    have hu₁ := val_ultraprod_eq_iSup_of_mem_Ici hp hμ
    have hu₂ := val_ultraprod_eq_iSup_of_mem_Ici (p := fun x : ↥d ↦ φ x.1) (hmono.comp hp) hμ
    have hineq : φ (⨆ x : ↥d, x.1) ≤ ⨆ x : ↥d, φ x.1 := by
      rw [← hu₁, ← hu₂]; exact hleft (fun x : ↥d ↦ ofVal x.1) μ
    rw [sSup_eq_iSup', sSup_image, iSup_subtype']
    exact le_antisymm hineq (iSup_le fun x ↦ hmono (le_iSup (Subtype.val : ↥d → L₁) x))
  · intro hscott
    refine ⟨fun _ _ hxy ↦ hscott.monotone hxy, fun {S} f μ ↦ ?_⟩
    change φ (Ultraposet.ultraprod f μ).val ≤
      (Ultraposet.ultraprod (fun s ↦ ofVal (φ (f s).val)) μ).val
    rw [val_ultraprod, val_ultraprod]
    let g : Set S → L₁ := fun A ↦ ⨅ s ∈ A, (f s).val
    let d : Set L₁ := g '' {A : Set S | A ∈ μ}
    have hne : d.Nonempty := ⟨g Set.univ, Set.univ, Filter.univ_mem, rfl⟩
    have hdir : DirectedOn (· ≤ ·) d := by
      rintro _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩
      exact ⟨g (A₁ ∩ A₂), ⟨A₁ ∩ A₂, Filter.inter_mem hA₁ hA₂, rfl⟩,
        biInf_mono Set.inter_subset_left, biInf_mono Set.inter_subset_right⟩
    have hd_sup : sSup d = ⨆ A ∈ (μ : Filter S), ⨅ s ∈ A, (f s).val := by rw [sSup_image]; rfl
    rw [← hd_sup, hscott.map_sSup hne hdir, ← Set.image_comp, sSup_image]
    exact iSup₂_le fun A (hA : A ∈ μ) ↦
      (le_iInf₂ fun s hs ↦ hscott.monotone (iInf₂_le s hs)).trans
        (le_iSup₂ (f := fun B _ ↦ ⨅ s ∈ B, φ (f s).val) A hA)

/-- Indexed directed-poset formulation of the Scott characterization: a monotone map
`φ : L₁ →o L₂` between complete lattices induces a left ultrafunctor on `CanonicalUltra` if and
only if `φ` preserves `iSup` of all monotone families indexed by nonempty directed preorders. -/
theorem isLeftUltrafunctor_iff_map_directed_iSup {L₁ L₂ : Type u} [CompleteLattice L₁]
    [CompleteLattice L₂] (φ : L₁ →o L₂) :
    IsLeftUltrafunctor (fun x : CanonicalUltra L₁ ↦ ofVal (φ x.val)) ↔
      ∀ (I : Type u) [Preorder I] [IsDirectedOrder I] [Nonempty I] (p : I → L₁),
        Monotone p → φ (⨆ i, p i) = ⨆ i, φ (p i) := by
  rw [isLeftUltrafunctor_iff_scottContinuous, scottContinuous_iff_map_sSup]
  refine ⟨fun h I _ _ _ p hp ↦ ?_, fun h d hne hdir ↦ ?_⟩
  · have hdir : DirectedOn (· ≤ ·) (Set.range p) := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
      exact ⟨p k, ⟨k, rfl⟩, hp hik, hp hjk⟩
    rw [← sSup_range, h (Set.range_nonempty p) hdir, sSup_image, iSup_range]
  · let _ : Nonempty ↥d := hne.to_subtype
    let _ : IsDirectedOrder ↥d :=
      ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦
        let ⟨c, hc, hac, hbc⟩ := hdir a ha b hb; ⟨⟨c, hc⟩, hac, hbc⟩⟩
    rw [sSup_eq_iSup', sSup_image, iSup_subtype']
    exact h ↥d Subtype.val fun _ _ hxy ↦ hxy

/-- Canonical order isomorphism between `LeftUltrafunctor (CanonicalUltra L₁) (CanonicalUltra L₂)`
and `ScottHom L₁ L₂` for complete lattices `L₁` and `L₂`. -/
noncomputable def leftUltrafunctorOrderIsoScottHom (L₁ L₂ : Type u) [CompleteLattice L₁]
    [CompleteLattice L₂] :
    LeftUltrafunctor (CanonicalUltra L₁) (CanonicalUltra L₂) ≃o ScottHom L₁ L₂ where
  toFun ψ := ⟨fun x ↦ (ψ (ofVal x)).val, by
    rw [← isLeftUltrafunctor_iff_scottContinuous]; convert ψ.isLeftUltrafunctor using 1⟩
  invFun φ := LeftUltrafunctor.ofIsLeftUltrafunctor (fun x ↦ ofVal (φ x.val))
    (isLeftUltrafunctor_iff_scottContinuous.mpr φ.scottContinuous)
  left_inv _ := by ext ⟨_⟩; rfl
  right_inv _ := by ext _; rfl
  map_rel_iff' := ⟨fun h ⟨x⟩ ↦ h x, fun h x ↦ h (ofVal x)⟩

@[simp, grind =] theorem leftUltrafunctorOrderIsoScottHom_apply {L₁ L₂ : Type u}
    [CompleteLattice L₁] [CompleteLattice L₂]
    (ψ : LeftUltrafunctor (CanonicalUltra L₁) (CanonicalUltra L₂)) (x : L₁) :
    leftUltrafunctorOrderIsoScottHom L₁ L₂ ψ x = (ψ (ofVal x)).val := by rfl
@[simp, grind =] theorem leftUltrafunctorOrderIsoScottHom_symm_apply {L₁ L₂ : Type u}
    [CompleteLattice L₁] [CompleteLattice L₂] (φ : ScottHom L₁ L₂) (x : CanonicalUltra L₁) :
    (leftUltrafunctorOrderIsoScottHom L₁ L₂).symm φ x = ofVal (φ x.val) := by rfl

end CanonicalUltra

/-- Full-and-faithful `Pos`-enriched functor $\mathbf{CPos} \hookrightarrow \mathbf{UltLPos}$
equipping each complete lattice with its canonical ultrastructure. -/
@[expose] noncomputable def cposToUltLPos : CPos.{u} ⥤ UltLPos.{u} where
  obj X := UltLPos.of (CanonicalUltra X)
  map {X Y} f := UltLPos.ofHom ((CanonicalUltra.leftUltrafunctorOrderIsoScottHom X Y).symm f.hom)
  map_id _ := by ext ⟨_⟩; rfl
  map_comp _ _ := by ext ⟨_⟩; rfl

@[simp, grind =] theorem cposToUltLPos_obj (X : CPos.{u}) :
    cposToUltLPos.obj X = UltLPos.of (CanonicalUltra X) := by rfl
@[simp, grind =] theorem cposToUltLPos_map_hom {X Y : CPos.{u}} (f : X ⟶ Y) :
    (cposToUltLPos.map f).hom =
      (CanonicalUltra.leftUltrafunctorOrderIsoScottHom X Y).symm f.hom := by rfl
@[simp, grind =] theorem cposToUltLPos_map_apply {X Y : CPos.{u}} (f : X ⟶ Y)
    (x : CanonicalUltra X) : cposToUltLPos.map f x = CanonicalUltra.ofVal (f x.val) := by rfl

/-- `cposToUltLPos` preserves and reflects the pointwise partial order on morphisms. -/
@[simp, grind =] theorem cposToUltLPos_map_le_iff {X Y : CPos.{u}} {f g : X ⟶ Y} :
    cposToUltLPos.map f ≤ cposToUltLPos.map g ↔ f ≤ g :=
  ⟨fun h x ↦ h (CanonicalUltra.ofVal x), fun h ⟨x⟩ ↦ h x⟩

/-- Bundled full-and-faithful witness for `cposToUltLPos : CPos.{u} ⥤ UltLPos.{u}`. -/
noncomputable def fullyFaithfulCposToUltLPos : cposToUltLPos.{u}.FullyFaithful where
  preimage {X Y} g := ⟨CanonicalUltra.leftUltrafunctorOrderIsoScottHom X Y g.hom⟩
  map_preimage {_ _} _ := by ext ⟨_⟩; rfl
  preimage_map {_ _} _ := by ext _; rfl

/-- `cposToUltLPos` is a full functor. -/
noncomputable instance instFullCposToUltLPos : cposToUltLPos.{u}.Full :=
  fullyFaithfulCposToUltLPos.full
/-- `cposToUltLPos` is a faithful functor. -/
noncomputable instance instFaithfulCposToUltLPos : cposToUltLPos.{u}.Faithful :=
  fullyFaithfulCposToUltLPos.faithful

/-! ### 3. Categorical Hom-Poset Completeness on `UltLPos` and `UltRPos` -/

namespace UltLPos
section HomCompleteLattice
variable {X : UltLPos.{u}} {Q : Type u} [CompleteLattice Q] [Ultraposet Q]

/-- Pointwise supremum `sSup` on `X ⟶ UltLPos.of Q`. -/
noncomputable instance Hom.instSupSet : SupSet (X ⟶ UltLPos.of Q) where
  sSup S := ⟨⟨⟨fun x ↦ ⨆ f ∈ S, f x, fun _ _ h ↦ iSup₂_mono fun f _ ↦ f.hom.monotone h⟩,
    fun g μ ↦ iSup₂_le fun f hf ↦ (f.hom.map_ultraprod_le g μ).trans
      (Ultraposet.ultraprod_mono
        (fun s ↦ le_biSup (fun (ψ : X ⟶ UltLPos.of Q) ↦ ψ (g s)) hf) μ)⟩⟩

/-- Complete lattice structure on `X ⟶ UltLPos.of Q` when `Q` is a complete-lattice ultraposet,
with arbitrary joins computed pointwise in `X →o Q`. -/
noncomputable instance Hom.instCompleteLattice : CompleteLattice (X ⟶ UltLPos.of Q) :=
  completeLatticeOfSup (X ⟶ UltLPos.of Q) fun _ ↦
    ⟨fun _ hf x ↦ le_biSup (fun (ψ : X ⟶ UltLPos.of Q) ↦ ψ x) hf,
      fun _ hg x ↦ iSup₂_le fun _ hf ↦ hg hf x⟩

@[simp, grind =] theorem Hom.sSup_apply (S : Set (X ⟶ UltLPos.of Q)) (x : X) :
    sSup S x = ⨆ f ∈ S, f x := by rfl
@[simp, grind =] theorem Hom.iSup_apply {ι : Sort*} (f : ι → (X ⟶ UltLPos.of Q)) (x : X) :
    (⨆ i, f i) x = ⨆ i, f i x := by rw [iSup, Hom.sSup_apply, iSup_range]
@[simp, grind =] theorem Hom.sup_apply (f g : X ⟶ UltLPos.of Q) (x : X) :
    (f ⊔ g) x = f x ⊔ g x := by
  let h : X ⟶ UltLPos.of Q := ⟨f.hom ⊔ g.hom⟩
  exact le_antisymm
    ((sup_le (fun y ↦ le_sup_left (b := g y)) (fun y ↦ le_sup_right (a := f y)) : f ⊔ g ≤ h) x)
    (sup_le (le_sup_left (a := f) (b := g) x) (le_sup_right (a := f) (b := g) x))

end HomCompleteLattice
end UltLPos

namespace UltRPos
section HomCompleteLattice
variable {X : UltRPos.{u}} {Q : Type u} [CompleteLattice Q] [Ultraposet Q]

/-- Pointwise infimum `sInf` on `X ⟶ UltRPos.of Q`. -/
noncomputable instance Hom.instInfSet : InfSet (X ⟶ UltRPos.of Q) where
  sInf S := ⟨⟨⟨fun x ↦ ⨅ f ∈ S, f x, fun _ _ h ↦ iInf₂_mono fun f _ ↦ f.hom.monotone h⟩,
    fun g μ ↦ le_iInf₂ fun f hf ↦
      (Ultraposet.ultraprod_mono
        (fun s ↦ biInf_le (fun (ψ : X ⟶ UltRPos.of Q) ↦ ψ (g s)) hf) μ).trans
        (f.hom.le_map_ultraprod g μ)⟩⟩

/-- Complete lattice structure on `X ⟶ UltRPos.of Q` when `Q` is a complete-lattice ultraposet,
with arbitrary meets computed pointwise in `X →o Q`. -/
noncomputable instance Hom.instCompleteLattice : CompleteLattice (X ⟶ UltRPos.of Q) :=
  completeLatticeOfInf (X ⟶ UltRPos.of Q) fun _ ↦
    ⟨fun _ hf x ↦ biInf_le (fun (ψ : X ⟶ UltRPos.of Q) ↦ ψ x) hf,
      fun _ hg x ↦ le_iInf₂ fun _ hf ↦ hg hf x⟩

@[simp, grind =] theorem Hom.sInf_apply (S : Set (X ⟶ UltRPos.of Q)) (x : X) :
    sInf S x = ⨅ f ∈ S, f x := by rfl
@[simp, grind =] theorem Hom.iInf_apply {ι : Sort*} (f : ι → (X ⟶ UltRPos.of Q)) (x : X) :
    (⨅ i, f i) x = ⨅ i, f i x := by rw [iInf, Hom.sInf_apply, iInf_range]
@[simp, grind =] theorem Hom.inf_apply (f g : X ⟶ UltRPos.of Q) (x : X) :
    (f ⊓ g) x = f x ⊓ g x := by
  let h : X ⟶ UltRPos.of Q := ⟨f.hom ⊓ g.hom⟩
  exact le_antisymm
    (le_inf (inf_le_left (a := f) (b := g) x) (inf_le_right (a := f) (b := g) x))
    ((le_inf (fun y ↦ inf_le_left (b := g y)) (fun y ↦ inf_le_right (a := f y)) : h ≤ f ⊓ g) x)

end HomCompleteLattice
end UltRPos

/-! ### 4. Categorical Products, Terminal, Initial, and Binary Coproducts -/

section PiStructure
variable {Q : Type u} [PartialOrder Q] [Ultraposet Q] {ι : Type u} {P : ι → Type u}
  [∀ i, PartialOrder (P i)] [∀ i, Ultraposet (P i)]

/-- Pointwise ultraposet structure on an indexed product $\prod_{i \in \iota} P_i$. -/
instance instUltraposetPi : Ultraposet (∀ i, P i) where
  ultraprod f μ i := Ultraposet.ultraprod (fun s ↦ f s i) μ
  ultraprod_mono hfg μ i := Ultraposet.ultraprod_mono (fun s ↦ hfg s i) μ
  ultraprod_pure f s := funext fun i ↦ Ultraposet.ultraprod_pure (fun x ↦ f x i) s
  ultraprod_kleisliPair_le f μ ν i := Ultraposet.ultraprod_kleisliPair_le (fun s ↦ f s i) μ ν
  ultraprod_map_of_injective {_ _} f {_} hi ν :=
    funext fun i ↦ Ultraposet.ultraprod_map_of_injective (fun s ↦ f s i) hi ν

/-- Coordinatewise evaluation of ultraproducts in $\prod_{i \in \iota} P_i$. -/
@[simp, grind =] theorem pi_ultraprod_apply {S : Type u} (f : S → ∀ i, P i) (μ : Ultrafilter S)
    (i : ι) : Ultraposet.ultraprod f μ i = Ultraposet.ultraprod (fun s ↦ f s i) μ := by rfl

/-- Coordinate projection $\pi_i : \prod_{j \in \iota} P_j \to P_i$ as a strict ultrafunctor. -/
def Ultrafunctor.piProj (i : ι) : Ultrafunctor (∀ j, P j) (P i) where
  toFun x := x i; monotone' _ _ h := h i; map_ultraprod' _ _ := rfl

/-- Definitional unfolding of `Ultrafunctor.piProj`. -/
theorem Ultrafunctor.piProj_def (i : ι) (x : ∀ j, P j) : Ultrafunctor.piProj i x = x i := by rfl
@[simp, grind =] theorem Ultrafunctor.piProj_apply (i : ι) (x : ∀ j, P j) :
    Ultrafunctor.piProj i x = x i := by rfl

/-- Order isomorphism identifying left ultrafunctors into $\prod_i P_i$ with families of left
ultrafunctors into each factor $P_i$. -/
def LeftUltrafunctor.piOrderIso :
    LeftUltrafunctor Q (∀ i, P i) ≃o ∀ i, LeftUltrafunctor Q (P i) where
  toFun φ i := (Ultrafunctor.piProj i).toLeftUltrafunctor.comp φ
  invFun ψ := ⟨⟨fun q i ↦ ψ i q, fun _ _ h i ↦ (ψ i).monotone h⟩,
    fun f μ i ↦ (ψ i).map_ultraprod_le f μ⟩
  left_inv _ := by ext _ _; rfl
  right_inv _ := funext fun _ ↦ by ext _; rfl
  map_rel_iff' := ⟨fun h q i ↦ h i q, fun h i q ↦ h q i⟩

@[simp, grind =] theorem LeftUltrafunctor.piOrderIso_apply (φ : LeftUltrafunctor Q (∀ i, P i))
    (i : ι) (q : Q) : LeftUltrafunctor.piOrderIso φ i q = φ q i := by rfl
@[simp, grind =] theorem LeftUltrafunctor.piOrderIso_symm_apply
    (ψ : ∀ i, LeftUltrafunctor Q (P i)) (q : Q) (i : ι) :
    LeftUltrafunctor.piOrderIso.symm ψ q i = ψ i q := by rfl

/-- Order isomorphism identifying right ultrafunctors into $\prod_i P_i$ with families of right
ultrafunctors into each factor $P_i$. -/
def RightUltrafunctor.piOrderIso :
    RightUltrafunctor Q (∀ i, P i) ≃o ∀ i, RightUltrafunctor Q (P i) where
  toFun φ i := (Ultrafunctor.piProj i).toRightUltrafunctor.comp φ
  invFun ψ := ⟨⟨fun q i ↦ ψ i q, fun _ _ h i ↦ (ψ i).monotone h⟩,
    fun f μ i ↦ (ψ i).le_map_ultraprod f μ⟩
  left_inv _ := by ext _ _; rfl
  right_inv _ := funext fun _ ↦ by ext _; rfl
  map_rel_iff' := ⟨fun h q i ↦ h i q, fun h i q ↦ h q i⟩

@[simp, grind =] theorem RightUltrafunctor.piOrderIso_apply (φ : RightUltrafunctor Q (∀ i, P i))
    (i : ι) (q : Q) : RightUltrafunctor.piOrderIso φ i q = φ q i := by rfl
@[simp, grind =] theorem RightUltrafunctor.piOrderIso_symm_apply
    (ψ : ∀ i, RightUltrafunctor Q (P i)) (q : Q) (i : ι) :
    RightUltrafunctor.piOrderIso.symm ψ q i = ψ i q := by rfl

/-- Order isomorphism identifying strict ultrafunctors into $\prod_i P_i$ with families of strict
ultrafunctors into each factor $P_i$. -/
def Ultrafunctor.piOrderIso : Ultrafunctor Q (∀ i, P i) ≃o ∀ i, Ultrafunctor Q (P i) where
  toFun φ i := (Ultrafunctor.piProj i).comp φ
  invFun ψ := ⟨⟨fun q i ↦ ψ i q, fun _ _ h i ↦ (ψ i).monotone h⟩,
    fun f μ ↦ funext fun i ↦ (ψ i).map_ultraprod f μ⟩
  left_inv _ := by ext _ _; rfl
  right_inv _ := funext fun _ ↦ by ext _; rfl
  map_rel_iff' := ⟨fun h q i ↦ h i q, fun h i q ↦ h q i⟩

@[simp, grind =] theorem Ultrafunctor.piOrderIso_apply (φ : Ultrafunctor Q (∀ i, P i)) (i : ι)
    (q : Q) : Ultrafunctor.piOrderIso φ i q = φ q i := by rfl
@[simp, grind =] theorem Ultrafunctor.piOrderIso_symm_apply (ψ : ∀ i, Ultrafunctor Q (P i))
    (q : Q) (i : ι) : Ultrafunctor.piOrderIso.symm ψ q i = ψ i q := by rfl

end PiStructure

/-- Product fan for a family `X : ι → UltLPos.{u}` with vertex `UltLPos.of (∀ i, X i)`. -/
@[expose] def UltLPos.piFan {ι : Type u} (X : ι → UltLPos.{u}) : Limits.Fan X :=
  Limits.Fan.mk (UltLPos.of (∀ i, X i)) fun i ↦ ⟨(Ultrafunctor.piProj i).toLeftUltrafunctor⟩
/-- The pointwise product ultraposet `∀ i, X i` is the categorical product in `UltLPos.{u}`. -/
def UltLPos.piIsLimit {ι : Type u} (X : ι → UltLPos.{u}) : Limits.IsLimit (UltLPos.piFan X) :=
  Limits.Fan.IsLimit.mk _ (fun s ↦ ⟨LeftUltrafunctor.piOrderIso.symm fun i ↦ (s.proj i).hom⟩)
    (fun _ _ ↦ by ext _; rfl)
    (fun s _ hm ↦ by ext x; funext i; exact congrArg (fun k : s.pt ⟶ X i ↦ k x) (hm i))

/-- Product fan for a family `X : ι → UltRPos.{u}` with vertex `UltRPos.of (∀ i, X i)`. -/
@[expose] def UltRPos.piFan {ι : Type u} (X : ι → UltRPos.{u}) : Limits.Fan X :=
  Limits.Fan.mk (UltRPos.of (∀ i, X i)) fun i ↦ ⟨(Ultrafunctor.piProj i).toRightUltrafunctor⟩
/-- The pointwise product ultraposet `∀ i, X i` is the categorical product in `UltRPos.{u}`. -/
def UltRPos.piIsLimit {ι : Type u} (X : ι → UltRPos.{u}) : Limits.IsLimit (UltRPos.piFan X) :=
  Limits.Fan.IsLimit.mk _ (fun s ↦ ⟨RightUltrafunctor.piOrderIso.symm fun i ↦ (s.proj i).hom⟩)
    (fun _ _ ↦ by ext _; rfl)
    (fun s _ hm ↦ by ext x; funext i; exact congrArg (fun k : s.pt ⟶ X i ↦ k x) (hm i))

/-- Product fan for a family `X : ι → UltPos.{u}` with vertex `UltPos.of (∀ i, X i)`. -/
@[expose] def UltPos.piFan {ι : Type u} (X : ι → UltPos.{u}) : Limits.Fan X :=
  Limits.Fan.mk (UltPos.of (∀ i, X i)) fun i ↦ ⟨Ultrafunctor.piProj i⟩
/-- The pointwise product ultraposet `∀ i, X i` is the categorical product in `UltPos.{u}`. -/
def UltPos.piIsLimit {ι : Type u} (X : ι → UltPos.{u}) : Limits.IsLimit (UltPos.piFan X) :=
  Limits.Fan.IsLimit.mk _ (fun s ↦ ⟨Ultrafunctor.piOrderIso.symm fun i ↦ (s.proj i).hom⟩)
    (fun _ _ ↦ by ext _; rfl)
    (fun s _ hm ↦ by ext x; funext i; exact congrArg (fun k : s.pt ⟶ X i ↦ k x) (hm i))

section BinaryProducts
variable {P Q : Type u} [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q]

/-- Componentwise ultraposet structure on a binary product $P \times Q$. -/
instance instUltraposetProd : Ultraposet (P × Q) where
  ultraprod f μ :=
    (Ultraposet.ultraprod (fun s ↦ (f s).1) μ, Ultraposet.ultraprod (fun s ↦ (f s).2) μ)
  ultraprod_mono hfg μ :=
    ⟨Ultraposet.ultraprod_mono (fun s ↦ (hfg s).1) μ,
      Ultraposet.ultraprod_mono (fun s ↦ (hfg s).2) μ⟩
  ultraprod_pure f s :=
    Prod.ext (Ultraposet.ultraprod_pure (fun x ↦ (f x).1) s)
      (Ultraposet.ultraprod_pure (fun x ↦ (f x).2) s)
  ultraprod_kleisliPair_le f μ ν :=
    ⟨Ultraposet.ultraprod_kleisliPair_le (fun s ↦ (f s).1) μ ν,
      Ultraposet.ultraprod_kleisliPair_le (fun s ↦ (f s).2) μ ν⟩
  ultraprod_map_of_injective {_ _} f {_} hi ν :=
    Prod.ext (Ultraposet.ultraprod_map_of_injective (fun s ↦ (f s).1) hi ν)
      (Ultraposet.ultraprod_map_of_injective (fun s ↦ (f s).2) hi ν)

/-- First coordinate of an ultraproduct in $P \times Q$. -/
@[simp, grind =] theorem prod_ultraprod_fst {S : Type u} (f : S → P × Q) (μ : Ultrafilter S) :
    (Ultraposet.ultraprod f μ).1 = Ultraposet.ultraprod (fun s ↦ (f s).1) μ := by rfl
/-- Second coordinate of an ultraproduct in $P \times Q$. -/
@[simp, grind =] theorem prod_ultraprod_snd {S : Type u} (f : S → P × Q) (μ : Ultrafilter S) :
    (Ultraposet.ultraprod f μ).2 = Ultraposet.ultraprod (fun s ↦ (f s).2) μ := by rfl

/-- First projection $P \times Q \to P$ as a strict ultrafunctor. -/
def Ultrafunctor.fst : Ultrafunctor (P × Q) P where
  toFun := Prod.fst; monotone' _ _ h := h.1; map_ultraprod' _ _ := rfl
/-- Second projection $P \times Q \to Q$ as a strict ultrafunctor. -/
def Ultrafunctor.snd : Ultrafunctor (P × Q) Q where
  toFun := Prod.snd; monotone' _ _ h := h.2; map_ultraprod' _ _ := rfl

@[simp, grind =] theorem Ultrafunctor.fst_apply (x : P × Q) : Ultrafunctor.fst x = x.1 := by rfl
@[simp, grind =] theorem Ultrafunctor.snd_apply (x : P × Q) : Ultrafunctor.snd x = x.2 := by rfl

end BinaryProducts

/-- Trivial terminal ultraposet structure on `PUnit.{u + 1}`. -/
instance instUltraposetPUnit : Ultraposet PUnit.{u + 1} where
  ultraprod _ _ := PUnit.unit; ultraprod_mono _ _ := le_rfl; ultraprod_pure _ _ := rfl
  ultraprod_kleisliPair_le _ _ _ := le_rfl; ultraprod_map_of_injective {_ _} _ {_} _ _ := rfl

/-- `UltLPos.of PUnit.{u + 1}` is terminal in `UltLPos.{u}`. -/
def UltLPos.punitIsTerminal : Limits.IsTerminal (UltLPos.of PUnit.{u + 1}) :=
  Limits.IsTerminal.ofUniqueHom
    (fun _ ↦ ⟨⟨⟨fun _ ↦ PUnit.unit, fun _ _ _ ↦ le_rfl⟩, fun _ _ ↦ le_rfl⟩⟩)
    (fun _ _ ↦ UltLPos.ext fun _ ↦ rfl)
/-- `UltRPos.of PUnit.{u + 1}` is terminal in `UltRPos.{u}`. -/
def UltRPos.punitIsTerminal : Limits.IsTerminal (UltRPos.of PUnit.{u + 1}) :=
  Limits.IsTerminal.ofUniqueHom
    (fun _ ↦ ⟨⟨⟨fun _ ↦ PUnit.unit, fun _ _ _ ↦ le_rfl⟩, fun _ _ ↦ le_rfl⟩⟩)
    (fun _ _ ↦ UltRPos.ext fun _ ↦ rfl)
/-- `UltPos.of PUnit.{u + 1}` is terminal in `UltPos.{u}`. -/
def UltPos.punitIsTerminal : Limits.IsTerminal (UltPos.of PUnit.{u + 1}) :=
  Limits.IsTerminal.ofUniqueHom
    (fun _ ↦ ⟨⟨⟨fun _ ↦ PUnit.unit, fun _ _ _ ↦ le_rfl⟩, fun _ _ ↦ rfl⟩⟩)
    (fun _ _ ↦ UltPos.ext fun _ ↦ rfl)

private lemma false_of_ultrafilter_of_isEmpty {S P : Type*} [IsEmpty P] (f : S → P)
    (μ : Ultrafilter S) : False := by
  have hEmpty : (Set.univ : Set S) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun s _ ↦ isEmptyElim (f s)
  exact μ.empty_notMem (hEmpty ▸ Filter.univ_mem)

/-- Unique initial ultraposet structure on the empty poset `PEmpty.{u + 1}`. -/
instance instUltraposetPEmpty : Ultraposet PEmpty.{u + 1} where
  ultraprod f μ := False.elim (by exact false_of_ultrafilter_of_isEmpty f μ)
  ultraprod_mono {_ f _} _ μ := by exact (false_of_ultrafilter_of_isEmpty f μ).elim
  ultraprod_pure f s := (f s).elim
  ultraprod_kleisliPair_le f μ ν := by
    exact (false_of_ultrafilter_of_isEmpty f (kleisliPair μ ν)).elim
  ultraprod_map_of_injective {_ _} f {i} _ ν := by
    exact (false_of_ultrafilter_of_isEmpty (f ∘ i) ν).elim

/-- Any empty poset admits at most one `Ultraposet` structure. -/
theorem Ultraposet.eq_of_isEmpty {P : Type u} [PartialOrder P] [IsEmpty P]
    (u₁ u₂ : Ultraposet P) : u₁ = u₂ := by
  cases u₁; cases u₂; congr; funext S f μ; exact (false_of_ultrafilter_of_isEmpty f μ).elim

/-- `UltLPos.of PEmpty.{u + 1}` is initial in `UltLPos.{u}`. -/
def UltLPos.pemptyIsInitial : Limits.IsInitial (UltLPos.of PEmpty.{u + 1}) :=
  Limits.IsInitial.ofUniqueHom
    (fun _ ↦ ⟨⟨⟨PEmpty.elim, fun a ↦ a.elim⟩,
      fun f μ ↦ (false_of_ultrafilter_of_isEmpty f μ).elim⟩⟩)
    (fun _ _ ↦ UltLPos.ext fun a ↦ a.elim)
/-- `UltRPos.of PEmpty.{u + 1}` is initial in `UltRPos.{u}`. -/
def UltRPos.pemptyIsInitial : Limits.IsInitial (UltRPos.of PEmpty.{u + 1}) :=
  Limits.IsInitial.ofUniqueHom
    (fun _ ↦ ⟨⟨⟨PEmpty.elim, fun a ↦ a.elim⟩,
      fun f μ ↦ (false_of_ultrafilter_of_isEmpty f μ).elim⟩⟩)
    (fun _ _ ↦ UltRPos.ext fun a ↦ a.elim)
/-- `UltPos.of PEmpty.{u + 1}` is initial in `UltPos.{u}`. -/
def UltPos.pemptyIsInitial : Limits.IsInitial (UltPos.of PEmpty.{u + 1}) :=
  Limits.IsInitial.ofUniqueHom
    (fun _ ↦ ⟨⟨⟨PEmpty.elim, fun a ↦ a.elim⟩,
      fun f μ ↦ (false_of_ultrafilter_of_isEmpty f μ).elim⟩⟩)
    (fun _ _ ↦ UltPos.ext fun a ↦ a.elim)

section BinaryCoproducts

private lemma isLeft_compl_eq_isRight {P Q S : Type u} (f : S → P ⊕ Q) :
    ({s : S | (f s).isLeft = true})ᶜ = {s : S | (f s).isRight = true} := by
  ext s; cases f s <;> simp
private lemma inl_getLeft_eq {P Q : Type u} (x : P ⊕ Q) (hx : x.isLeft = true) :
    Sum.inl (x.getLeft hx) = x := by cases x <;> cases hx; rfl
private lemma inr_getRight_eq {P Q : Type u} (x : P ⊕ Q) (hx : x.isRight = true) :
    Sum.inr (x.getRight hx) = x := by cases x <;> cases hx; rfl
private lemma sum_swap_le_swap_iff {P Q : Type u} [Preorder P] [Preorder Q] {x y : P ⊕ Q} :
    Sum.swap x ≤ Sum.swap y ↔ x ≤ y := by cases x <;> cases y <;> simp

private lemma sum_elim_monotone {P Q R : Type u} [Preorder P] [Preorder Q] [Preorder R]
    {φP : P → R} {φQ : Q → R} (hP : Monotone φP) (hQ : Monotone φQ) :
    Monotone (Sum.elim φP φQ) := by
  rintro (p₁ | q₁) (p₂ | q₂) hxy
  · exact hP (Sum.inl_le_inl_iff.mp hxy)
  · exact (Sum.not_inl_le_inr hxy).elim
  · exact (Sum.not_inr_le_inl hxy).elim
  · exact hQ (Sum.inr_le_inr_iff.mp hxy)

private noncomputable def sumUltraprodRaw {P Q : Type u} [PartialOrder P] [Ultraposet P]
    [PartialOrder Q] [Ultraposet Q] {S : Type u} (f : S → P ⊕ Q) (μ : Ultrafilter S) : P ⊕ Q :=
  let _ := Classical.propDecidable ({s : S | (f s).isLeft = true} ∈ μ)
  if hL : {s : S | (f s).isLeft = true} ∈ μ then
    Sum.inl (Ultraposet.ultraprod
      (fun w : ↥{s : S | (f s).isLeft = true} ↦ (f w.1).getLeft w.2)
      (μ.comap Subtype.val_injective (by rwa [Subtype.range_coe])))
  else
    Sum.inr (Ultraposet.ultraprod
      (fun w : ↥{s : S | (f s).isRight = true} ↦ (f w.1).getRight w.2)
      (μ.comap Subtype.val_injective (by
        rw [Subtype.range_coe, ← isLeft_compl_eq_isRight, Ultrafilter.compl_mem_iff_notMem]
        exact hL)))

private lemma sumUltraprodRaw_eq_inl_of_map {P Q : Type u} [PartialOrder P] [Ultraposet P]
    [PartialOrder Q] [Ultraposet Q] {W S : Type u} (f : S → P ⊕ Q) {j : W → S}
    (hj : Function.Injective j) (g : W → P) (hfj : ∀ w : W, f (j w) = Sum.inl (g w))
    (ν : Ultrafilter W) : sumUltraprodRaw f (ν.map j) = Sum.inl (Ultraposet.ultraprod g ν) := by
  have hsub : Set.range j ⊆ {s : S | (f s).isLeft = true} := by
    rintro _ ⟨w, rfl⟩; change (f (j w)).isLeft = true; rw [hfj w]; rfl
  have hmem : Set.range j ∈ ν.map j :=
    Filter.mem_map.mpr (by rw [Set.preimage_range]; exact Filter.univ_mem)
  have hL : {s : S | (f s).isLeft = true} ∈ ν.map j := Filter.mem_of_superset hmem hsub
  dsimp only [sumUltraprodRaw]; split_ifs; congr 1
  let k : W → ↥{s : S | (f s).isLeft = true} := fun w ↦ ⟨j w, by
    change (f (j w)).isLeft = true; rw [hfj w]; rfl⟩
  have hk : Function.Injective k := fun _ _ h ↦ hj (congrArg Subtype.val h)
  have hcomap : (ν.map j).comap Subtype.val_injective (by rwa [Subtype.range_coe]) = ν.map k := by
    apply ultrafilter_map_injective_of_injective Subtype.val_injective
    rw [ultrafilter_map_comap, Ultrafilter.map_map]; rfl
  rw [hcomap, Ultraposet.ultraprod_map_of_injective _ hk ν]; congr 1; funext w
  exact Sum.inl.inj ((inl_getLeft_eq (f (j w)) _).trans (hfj w))

private lemma sumUltraprodRaw_eq_inr_of_map {P Q : Type u} [PartialOrder P] [Ultraposet P]
    [PartialOrder Q] [Ultraposet Q] {W S : Type u} (f : S → P ⊕ Q) {j : W → S}
    (hj : Function.Injective j) (g : W → Q) (hfj : ∀ w : W, f (j w) = Sum.inr (g w))
    (ν : Ultrafilter W) : sumUltraprodRaw f (ν.map j) = Sum.inr (Ultraposet.ultraprod g ν) := by
  have hsub : Set.range j ⊆ {s : S | (f s).isRight = true} := by
    rintro _ ⟨w, rfl⟩; change (f (j w)).isRight = true; rw [hfj w]; rfl
  have hmem : Set.range j ∈ ν.map j :=
    Filter.mem_map.mpr (by rw [Set.preimage_range]; exact Filter.univ_mem)
  have hR : {s : S | (f s).isRight = true} ∈ ν.map j := Filter.mem_of_superset hmem hsub
  have hnotL : {s : S | (f s).isLeft = true} ∉ ν.map j := by
    rwa [← Ultrafilter.compl_mem_iff_notMem, isLeft_compl_eq_isRight]
  dsimp only [sumUltraprodRaw]; split_ifs; congr 1
  let k : W → ↥{s : S | (f s).isRight = true} := fun w ↦ ⟨j w, by
    change (f (j w)).isRight = true; rw [hfj w]; rfl⟩
  have hk : Function.Injective k := fun _ _ h ↦ hj (congrArg Subtype.val h)
  have hcomap :
      (ν.map j).comap Subtype.val_injective (by rw [Subtype.range_coe]; exact hR) = ν.map k := by
    apply ultrafilter_map_injective_of_injective Subtype.val_injective
    rw [ultrafilter_map_comap, Ultrafilter.map_map]; rfl
  rw [hcomap, Ultraposet.ultraprod_map_of_injective _ hk ν]; congr 1; funext w
  exact Sum.inr.inj ((inr_getRight_eq (f (j w)) _).trans (hfj w))

private lemma exists_map_inl_or_inr {P Q S : Type u} (f : S → P ⊕ Q) (μ : Ultrafilter S) :
    (∃ (W : Type u) (j : W → S) (g : W → P) (ν : Ultrafilter W),
      Function.Injective j ∧ ν.map j = μ ∧ ∀ w, f (j w) = Sum.inl (g w)) ∨
    (∃ (W : Type u) (j : W → S) (g : W → Q) (ν : Ultrafilter W),
      Function.Injective j ∧ ν.map j = μ ∧ ∀ w, f (j w) = Sum.inr (g w)) := by
  by_cases hL : {s : S | (f s).isLeft = true} ∈ μ
  · refine Or.inl ⟨↥{s : S | (f s).isLeft = true}, Subtype.val, fun w ↦ (f w.1).getLeft w.2,
      μ.comap Subtype.val_injective (by rwa [Subtype.range_coe]), Subtype.val_injective,
      ultrafilter_map_comap μ Subtype.val_injective _, fun w ↦ (inl_getLeft_eq (f w.1) w.2).symm⟩
  · have hR : {s : S | (f s).isRight = true} ∈ μ := by
      rwa [← isLeft_compl_eq_isRight, Ultrafilter.compl_mem_iff_notMem]
    refine Or.inr ⟨↥{s : S | (f s).isRight = true}, Subtype.val, fun w ↦ (f w.1).getRight w.2,
      μ.comap Subtype.val_injective (by rwa [Subtype.range_coe]), Subtype.val_injective,
      ultrafilter_map_comap μ Subtype.val_injective _, fun w ↦ (inr_getRight_eq (f w.1) w.2).symm⟩

private lemma sumUltraprodRaw_swap {P Q : Type u} [PartialOrder P] [Ultraposet P]
    [PartialOrder Q] [Ultraposet Q] {S : Type u} (f : S → P ⊕ Q) (μ : Ultrafilter S) :
    sumUltraprodRaw (Sum.swap ∘ f) μ = Sum.swap (sumUltraprodRaw f μ) := by
  rcases exists_map_inl_or_inr f μ with ⟨W, j, g, ν, hj, rfl, hg⟩ | ⟨W, j, g, ν, hj, rfl, hg⟩
  · rw [sumUltraprodRaw_eq_inl_of_map f hj g hg ν,
      sumUltraprodRaw_eq_inr_of_map (Sum.swap ∘ f) hj g
        (fun w ↦ by change Sum.swap (f (j w)) = _; rw [hg w]; rfl) ν]; rfl
  · rw [sumUltraprodRaw_eq_inr_of_map f hj g hg ν,
      sumUltraprodRaw_eq_inl_of_map (Sum.swap ∘ f) hj g
        (fun w ↦ by change Sum.swap (f (j w)) = _; rw [hg w]; rfl) ν]; rfl

private lemma sumUltraprodRaw_kleisliPair_le_of_isLeft {P Q : Type u} [PartialOrder P]
    [Ultraposet P] [PartialOrder Q] [Ultraposet Q] {S T : Type u} (f : S → P ⊕ Q)
    (μ : T → Ultrafilter S) (ν : Ultrafilter T)
    (hL : {s : S | (f s).isLeft = true} ∈ kleisliPair μ ν) :
    sumUltraprodRaw f (kleisliPair μ ν) ≤
      sumUltraprodRaw (fun t ↦ sumUltraprodRaw f (μ t)) ν := by
  let AL : Set S := {s : S | (f s).isLeft = true}
  let BL : Set T := {t : T | AL ∈ μ t}
  have hBL : BL ∈ ν := mem_kleisliPair_iff.mp hL
  let gL : ↥AL → P := fun a ↦ (f a.1).getLeft a.2
  let μ' : ↥BL → Ultrafilter ↥AL := fun b ↦
    (μ b.1).comap Subtype.val_injective (by rw [Subtype.range_coe]; exact b.2)
  let ν' : Ultrafilter ↥BL :=
    ν.comap Subtype.val_injective (by rw [Subtype.range_coe]; exact hBL)
  have hμ' : ∀ b : ↥BL, (μ' b).map Subtype.val = μ b.1 := fun b ↦
    ultrafilter_map_comap (μ b.1) Subtype.val_injective _
  have hν' : ν'.map Subtype.val = ν := ultrafilter_map_comap ν Subtype.val_injective _
  have hkleisli : (kleisliPair μ' ν').map Subtype.val = kleisliPair μ ν := by
    rw [map_kleisliPair, funext hμ']
    exact (kleisliPair_map μ Subtype.val ν').symm.trans (congrArg (kleisliPair μ) hν')
  let F : T → P ⊕ Q := fun t ↦ sumUltraprodRaw f (μ t)
  have hFb : ∀ b : ↥BL, F b.1 = Sum.inl (Ultraposet.ultraprod gL (μ' b)) := fun b ↦ by
    change sumUltraprodRaw f (μ b.1) = _; rw [← hμ' b]
    exact sumUltraprodRaw_eq_inl_of_map f Subtype.val_injective gL
      (fun a ↦ (inl_getLeft_eq (f a.1) a.2).symm) (μ' b)
  rw [← hkleisli, sumUltraprodRaw_eq_inl_of_map f Subtype.val_injective gL
      (fun a ↦ (inl_getLeft_eq (f a.1) a.2).symm) (kleisliPair μ' ν'),
    ← hν', sumUltraprodRaw_eq_inl_of_map F Subtype.val_injective
      (fun b : ↥BL ↦ Ultraposet.ultraprod gL (μ' b)) hFb ν', Sum.inl_le_inl_iff]
  exact Ultraposet.ultraprod_kleisliPair_le gL μ' ν'

section SumCore
variable {P Q : Type u} [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q]

/-- Binary coproduct ultraposet structure on the disjoint union $P \oplus Q$: for
$f : S \to P \oplus Q$ and $\mu \in \beta S$, $\langle f, \mu \rangle$ restricts along whichever
of $f^{-1}(P)$ or $f^{-1}(Q)$ belongs to $\mu$. -/
noncomputable instance instUltraposetSum : Ultraposet (P ⊕ Q) where
  ultraprod {S} f μ :=
    let _ := Classical.propDecidable ({s : S | (f s).isLeft = true} ∈ μ)
    if hL : {s : S | (f s).isLeft = true} ∈ μ then
      Sum.inl (Ultraposet.ultraprod
        (fun w : ↥{s : S | (f s).isLeft = true} ↦ (f w.1).getLeft w.2)
        (μ.comap Subtype.val_injective (by rwa [Subtype.range_coe])))
    else
      Sum.inr (Ultraposet.ultraprod
        (fun w : ↥{s : S | (f s).isRight = true} ↦ (f w.1).getRight w.2)
        (μ.comap Subtype.val_injective (by
          rw [Subtype.range_coe, ← isLeft_compl_eq_isRight, Ultrafilter.compl_mem_iff_notMem]
          exact hL)))
  ultraprod_mono {_ f₁ f₂} hfg μ := by
    change sumUltraprodRaw f₁ μ ≤ sumUltraprodRaw f₂ μ
    rcases exists_map_inl_or_inr f₁ μ with
      ⟨W, j, g₁, ν, hj, rfl, hg₁⟩ | ⟨W, j, g₁, ν, hj, rfl, hg₁⟩
    · have h₂ : ∀ w, (f₂ (j w)).isLeft = true := fun w ↦ by
        have hs := hfg (j w); rw [hg₁ w] at hs
        cases h : f₂ (j w) with
        | inl _ => rfl
        | inr _ => rw [h] at hs; exact (Sum.not_inl_le_inr hs).elim
      let g₂ : W → P := fun w ↦ (f₂ (j w)).getLeft (h₂ w)
      have hg₂ : ∀ w, f₂ (j w) = Sum.inl (g₂ w) :=
        fun w ↦ (inl_getLeft_eq (f₂ (j w)) (h₂ w)).symm
      rw [sumUltraprodRaw_eq_inl_of_map f₁ hj g₁ hg₁ ν,
        sumUltraprodRaw_eq_inl_of_map f₂ hj g₂ hg₂ ν, Sum.inl_le_inl_iff]
      refine Ultraposet.ultraprod_mono (fun w ↦ ?_) ν
      have hs := hfg (j w); rwa [hg₁ w, hg₂ w, Sum.inl_le_inl_iff] at hs
    · have h₂ : ∀ w, (f₂ (j w)).isRight = true := fun w ↦ by
        have hs := hfg (j w); rw [hg₁ w] at hs
        cases h : f₂ (j w) with
        | inl _ => rw [h] at hs; exact (Sum.not_inr_le_inl hs).elim
        | inr _ => rfl
      let g₂ : W → Q := fun w ↦ (f₂ (j w)).getRight (h₂ w)
      have hg₂ : ∀ w, f₂ (j w) = Sum.inr (g₂ w) :=
        fun w ↦ (inr_getRight_eq (f₂ (j w)) (h₂ w)).symm
      rw [sumUltraprodRaw_eq_inr_of_map f₁ hj g₁ hg₁ ν,
        sumUltraprodRaw_eq_inr_of_map f₂ hj g₂ hg₂ ν, Sum.inr_le_inr_iff]
      refine Ultraposet.ultraprod_mono (fun w ↦ ?_) ν
      have hs := hfg (j w); rwa [hg₁ w, hg₂ w, Sum.inr_le_inr_iff] at hs
  ultraprod_pure {S} f s := by
    change sumUltraprodRaw f (pure s) = f s
    let j : PUnit.{u + 1} → S := fun _ ↦ s
    have hj : Function.Injective j := fun ⟨⟩ ⟨⟩ _ ↦ rfl
    have hmap : (pure PUnit.unit : Ultrafilter PUnit.{u + 1}).map j = pure s := by ext A; simp [j]
    rw [← hmap]
    cases hs : f s with
    | inl p =>
      rw [sumUltraprodRaw_eq_inl_of_map f hj (fun _ ↦ p) (fun _ ↦ hs) (pure PUnit.unit),
        Ultraposet.ultraprod_pure]
    | inr q =>
      rw [sumUltraprodRaw_eq_inr_of_map f hj (fun _ ↦ q) (fun _ ↦ hs) (pure PUnit.unit),
        Ultraposet.ultraprod_pure]
  ultraprod_kleisliPair_le {S T} f μ ν := by
    change sumUltraprodRaw f (kleisliPair μ ν) ≤
      sumUltraprodRaw (fun t ↦ sumUltraprodRaw f (μ t)) ν
    by_cases hL : {s : S | (f s).isLeft = true} ∈ kleisliPair μ ν
    · exact sumUltraprodRaw_kleisliPair_le_of_isLeft f μ ν hL
    · have hSwapL : {s : S | ((Sum.swap ∘ f) s).isLeft = true} ∈ kleisliPair μ ν := by
        have hset : {s : S | ((Sum.swap ∘ f) s).isLeft = true} =
            {s : S | (f s).isRight = true} := by
          ext s; change (Sum.swap (f s)).isLeft = true ↔ (f s).isRight = true; cases f s <;> simp
        rwa [hset, ← isLeft_compl_eq_isRight, Ultrafilter.compl_mem_iff_notMem]
      have hle := sumUltraprodRaw_kleisliPair_le_of_isLeft (Sum.swap ∘ f) μ ν hSwapL
      have hF : (fun t ↦ sumUltraprodRaw (Sum.swap ∘ f) (μ t)) =
          Sum.swap ∘ fun t ↦ sumUltraprodRaw f (μ t) :=
        funext fun t ↦ sumUltraprodRaw_swap f (μ t)
      rwa [sumUltraprodRaw_swap, hF, sumUltraprodRaw_swap, sum_swap_le_swap_iff] at hle
  ultraprod_map_of_injective {_ _} f {i} hi ν := by
    change sumUltraprodRaw f (ν.map i) = sumUltraprodRaw (f ∘ i) ν
    rcases exists_map_inl_or_inr (f ∘ i) ν with
      ⟨U, j, g, ρ, hj, rfl, hg⟩ | ⟨U, j, g, ρ, hj, rfl, hg⟩
    · rw [Ultrafilter.map_map, sumUltraprodRaw_eq_inl_of_map f (hi.comp hj) g hg ρ,
        sumUltraprodRaw_eq_inl_of_map (f ∘ i) hj g hg ρ]
    · rw [Ultrafilter.map_map, sumUltraprodRaw_eq_inr_of_map f (hi.comp hj) g hg ρ,
        sumUltraprodRaw_eq_inr_of_map (f ∘ i) hj g hg ρ]

private lemma ultraprod_sum_eq_raw {S : Type u} (f : S → P ⊕ Q) (μ : Ultrafilter S) :
    Ultraposet.ultraprod f μ = sumUltraprodRaw f μ := rfl

/-- Left coproduct inclusion $P \hookrightarrow P \oplus Q$ as a strict ultrafunctor. -/
noncomputable def Ultrafunctor.inl : Ultrafunctor P (P ⊕ Q) where
  toFun := Sum.inl; monotone' := Sum.inl_mono
  map_ultraprod' g ν := by
    dsimp only [OrderHom.coe_mk]
    rw [ultraprod_sum_eq_raw, ← Ultrafilter.map_id ν,
      sumUltraprodRaw_eq_inl_of_map (Sum.inl ∘ g) Function.injective_id g (fun _ ↦ rfl) ν,
      Ultrafilter.map_id]
/-- Right coproduct inclusion $Q \hookrightarrow P \oplus Q$ as a strict ultrafunctor. -/
noncomputable def Ultrafunctor.inr : Ultrafunctor Q (P ⊕ Q) where
  toFun := Sum.inr; monotone' := Sum.inr_mono
  map_ultraprod' g ν := by
    dsimp only [OrderHom.coe_mk]
    rw [ultraprod_sum_eq_raw, ← Ultrafilter.map_id ν,
      sumUltraprodRaw_eq_inr_of_map (Sum.inr ∘ g) Function.injective_id g (fun _ ↦ rfl) ν,
      Ultrafilter.map_id]

@[simp, grind =] theorem Ultrafunctor.inl_apply (p : P) :
    (Ultrafunctor.inl : Ultrafunctor P (P ⊕ Q)) p = Sum.inl p := by rfl
@[simp, grind =] theorem Ultrafunctor.inr_apply (q : Q) :
    (Ultrafunctor.inr : Ultrafunctor Q (P ⊕ Q)) q = Sum.inr q := by rfl

end SumCore

section SumOrderIso
variable {P Q R : Type u} [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q]
  [PartialOrder R] [Ultraposet R]

private lemma sum_elim_ultraprod_cases {S : Type u} (φP : P → R) (φQ : Q → R) (f : S → P ⊕ Q)
    (μ : Ultrafilter S) :
    (∃ (W : Type u) (g : W → P) (ν : Ultrafilter W),
      Sum.elim φP φQ (Ultraposet.ultraprod f μ) = φP (Ultraposet.ultraprod g ν) ∧
      Ultraposet.ultraprod (Sum.elim φP φQ ∘ f) μ = Ultraposet.ultraprod (φP ∘ g) ν) ∨
    (∃ (W : Type u) (g : W → Q) (ν : Ultrafilter W),
      Sum.elim φP φQ (Ultraposet.ultraprod f μ) = φQ (Ultraposet.ultraprod g ν) ∧
      Ultraposet.ultraprod (Sum.elim φP φQ ∘ f) μ = Ultraposet.ultraprod (φQ ∘ g) ν) := by
  rcases exists_map_inl_or_inr f μ with ⟨W, j, g, ν, hj, rfl, hg⟩ | ⟨W, j, g, ν, hj, rfl, hg⟩
  · refine Or.inl ⟨W, g, ν, ?_, ?_⟩
    · rw [ultraprod_sum_eq_raw, sumUltraprodRaw_eq_inl_of_map f hj g hg ν]; rfl
    · rw [Ultraposet.ultraprod_map_of_injective _ hj ν]
      congr 1; funext w; change Sum.elim φP φQ (f (j w)) = φP (g w); rw [hg w]; rfl
  · refine Or.inr ⟨W, g, ν, ?_, ?_⟩
    · rw [ultraprod_sum_eq_raw, sumUltraprodRaw_eq_inr_of_map f hj g hg ν]; rfl
    · rw [Ultraposet.ultraprod_map_of_injective _ hj ν]
      congr 1; funext w; change Sum.elim φP φQ (f (j w)) = φQ (g w); rw [hg w]; rfl

/-- Order isomorphism identifying left ultrafunctors out of $P \oplus Q$ with pairs of left
ultrafunctors out of $P$ and $Q$. -/
noncomputable def LeftUltrafunctor.sumOrderIso :
    LeftUltrafunctor (P ⊕ Q) R ≃o LeftUltrafunctor P R × LeftUltrafunctor Q R where
  toFun ψ := (ψ.comp Ultrafunctor.inl.toLeftUltrafunctor,
    ψ.comp Ultrafunctor.inr.toLeftUltrafunctor)
  invFun φ := ⟨⟨Sum.elim φ.1 φ.2, sum_elim_monotone φ.1.monotone φ.2.monotone⟩, fun f μ ↦ by
    dsimp only [OrderHom.coe_mk]
    rcases sum_elim_ultraprod_cases φ.1 φ.2 f μ with ⟨_, g, ν, h₁, h₂⟩ | ⟨_, g, ν, h₁, h₂⟩
    · rw [h₁, h₂]; exact φ.1.map_ultraprod_le g ν
    · rw [h₁, h₂]; exact φ.2.map_ultraprod_le g ν⟩
  left_inv _ := by ext (_ | _) <;> rfl
  right_inv _ := Prod.ext (by ext _; rfl) (by ext _; rfl)
  map_rel_iff' :=
    ⟨fun ⟨h₁, h₂⟩ x ↦ by cases x with | inl p => exact h₁ p | inr q => exact h₂ q,
      fun h ↦ ⟨fun p ↦ h (Sum.inl p), fun q ↦ h (Sum.inr q)⟩⟩

@[simp, grind =] theorem LeftUltrafunctor.sumOrderIso_apply_fst (ψ : LeftUltrafunctor (P ⊕ Q) R)
    (p : P) : (LeftUltrafunctor.sumOrderIso ψ).1 p = ψ (Sum.inl p) := by rfl
@[simp, grind =] theorem LeftUltrafunctor.sumOrderIso_apply_snd (ψ : LeftUltrafunctor (P ⊕ Q) R)
    (q : Q) : (LeftUltrafunctor.sumOrderIso ψ).2 q = ψ (Sum.inr q) := by rfl
@[simp, grind =] theorem LeftUltrafunctor.sumOrderIso_symm_apply_inl
    (φ : LeftUltrafunctor P R × LeftUltrafunctor Q R) (p : P) :
    LeftUltrafunctor.sumOrderIso.symm φ (Sum.inl p) = φ.1 p := by rfl
@[simp, grind =] theorem LeftUltrafunctor.sumOrderIso_symm_apply_inr
    (φ : LeftUltrafunctor P R × LeftUltrafunctor Q R) (q : Q) :
    LeftUltrafunctor.sumOrderIso.symm φ (Sum.inr q) = φ.2 q := by rfl

/-- Order isomorphism identifying right ultrafunctors out of $P \oplus Q$ with pairs of right
ultrafunctors out of $P$ and $Q$. -/
noncomputable def RightUltrafunctor.sumOrderIso :
    RightUltrafunctor (P ⊕ Q) R ≃o RightUltrafunctor P R × RightUltrafunctor Q R where
  toFun ψ := (ψ.comp Ultrafunctor.inl.toRightUltrafunctor,
    ψ.comp Ultrafunctor.inr.toRightUltrafunctor)
  invFun φ := ⟨⟨Sum.elim φ.1 φ.2, sum_elim_monotone φ.1.monotone φ.2.monotone⟩, fun f μ ↦ by
    dsimp only [OrderHom.coe_mk]
    rcases sum_elim_ultraprod_cases φ.1 φ.2 f μ with ⟨_, g, ν, h₁, h₂⟩ | ⟨_, g, ν, h₁, h₂⟩
    · rw [h₁, h₂]; exact φ.1.le_map_ultraprod g ν
    · rw [h₁, h₂]; exact φ.2.le_map_ultraprod g ν⟩
  left_inv _ := by ext (_ | _) <;> rfl
  right_inv _ := Prod.ext (by ext _; rfl) (by ext _; rfl)
  map_rel_iff' :=
    ⟨fun ⟨h₁, h₂⟩ x ↦ by cases x with | inl p => exact h₁ p | inr q => exact h₂ q,
      fun h ↦ ⟨fun p ↦ h (Sum.inl p), fun q ↦ h (Sum.inr q)⟩⟩

@[simp, grind =] theorem RightUltrafunctor.sumOrderIso_apply_fst (ψ : RightUltrafunctor (P ⊕ Q) R)
    (p : P) : (RightUltrafunctor.sumOrderIso ψ).1 p = ψ (Sum.inl p) := by rfl
@[simp, grind =] theorem RightUltrafunctor.sumOrderIso_apply_snd (ψ : RightUltrafunctor (P ⊕ Q) R)
    (q : Q) : (RightUltrafunctor.sumOrderIso ψ).2 q = ψ (Sum.inr q) := by rfl
@[simp, grind =] theorem RightUltrafunctor.sumOrderIso_symm_apply_inl
    (φ : RightUltrafunctor P R × RightUltrafunctor Q R) (p : P) :
    RightUltrafunctor.sumOrderIso.symm φ (Sum.inl p) = φ.1 p := by rfl
@[simp, grind =] theorem RightUltrafunctor.sumOrderIso_symm_apply_inr
    (φ : RightUltrafunctor P R × RightUltrafunctor Q R) (q : Q) :
    RightUltrafunctor.sumOrderIso.symm φ (Sum.inr q) = φ.2 q := by rfl

/-- Order isomorphism identifying strict ultrafunctors out of $P \oplus Q$ with pairs of strict
ultrafunctors out of $P$ and $Q$. -/
noncomputable def Ultrafunctor.sumOrderIso :
    Ultrafunctor (P ⊕ Q) R ≃o Ultrafunctor P R × Ultrafunctor Q R where
  toFun ψ := (ψ.comp Ultrafunctor.inl, ψ.comp Ultrafunctor.inr)
  invFun φ := Ultrafunctor.ofLeftRight
    (LeftUltrafunctor.sumOrderIso.symm (φ.1.toLeftUltrafunctor, φ.2.toLeftUltrafunctor))
    (RightUltrafunctor.sumOrderIso.symm (φ.1.toRightUltrafunctor, φ.2.toRightUltrafunctor)) rfl
  left_inv _ := by ext (_ | _) <;> rfl
  right_inv _ := Prod.ext (by ext _; rfl) (by ext _; rfl)
  map_rel_iff' :=
    ⟨fun ⟨h₁, h₂⟩ x ↦ by cases x with | inl p => exact h₁ p | inr q => exact h₂ q,
      fun h ↦ ⟨fun p ↦ h (Sum.inl p), fun q ↦ h (Sum.inr q)⟩⟩

@[simp, grind =] theorem Ultrafunctor.sumOrderIso_apply_fst (ψ : Ultrafunctor (P ⊕ Q) R) (p : P) :
    (Ultrafunctor.sumOrderIso ψ).1 p = ψ (Sum.inl p) := by rfl
@[simp, grind =] theorem Ultrafunctor.sumOrderIso_apply_snd (ψ : Ultrafunctor (P ⊕ Q) R) (q : Q) :
    (Ultrafunctor.sumOrderIso ψ).2 q = ψ (Sum.inr q) := by rfl
@[simp, grind =] theorem Ultrafunctor.sumOrderIso_symm_apply_inl
    (φ : Ultrafunctor P R × Ultrafunctor Q R) (p : P) :
    Ultrafunctor.sumOrderIso.symm φ (Sum.inl p) = φ.1 p := by rfl
@[simp, grind =] theorem Ultrafunctor.sumOrderIso_symm_apply_inr
    (φ : Ultrafunctor P R × Ultrafunctor Q R) (q : Q) :
    Ultrafunctor.sumOrderIso.symm φ (Sum.inr q) = φ.2 q := by rfl

end SumOrderIso

/-- Binary coproduct cofan for `X Y : UltLPos.{u}` with vertex `UltLPos.of (X ⊕ Y)`. -/
@[expose] noncomputable def UltLPos.sumCofan (X Y : UltLPos.{u}) : Limits.BinaryCofan X Y :=
  Limits.BinaryCofan.mk (P := UltLPos.of (X ⊕ Y))
    ⟨Ultrafunctor.inl.toLeftUltrafunctor⟩ ⟨Ultrafunctor.inr.toLeftUltrafunctor⟩
/-- The disjoint union ultraposet `X ⊕ Y` is the binary coproduct in `UltLPos.{u}`. -/
noncomputable def UltLPos.sumIsColimit (X Y : UltLPos.{u}) :
    Limits.IsColimit (UltLPos.sumCofan X Y) :=
  Limits.BinaryCofan.isColimitMk
    (fun s ↦ ⟨LeftUltrafunctor.sumOrderIso.symm (s.inl.hom, s.inr.hom)⟩)
    (fun _ ↦ by ext _; rfl) (fun _ ↦ by ext _; rfl)
    (fun s _ h₁ h₂ ↦ by
      ext (x | y); exacts [congrArg (fun k : X ⟶ s.pt ↦ k x) h₁,
        congrArg (fun k : Y ⟶ s.pt ↦ k y) h₂])

/-- Binary coproduct cofan for `X Y : UltRPos.{u}` with vertex `UltRPos.of (X ⊕ Y)`. -/
@[expose] noncomputable def UltRPos.sumCofan (X Y : UltRPos.{u}) : Limits.BinaryCofan X Y :=
  Limits.BinaryCofan.mk (P := UltRPos.of (X ⊕ Y))
    ⟨Ultrafunctor.inl.toRightUltrafunctor⟩ ⟨Ultrafunctor.inr.toRightUltrafunctor⟩
/-- The disjoint union ultraposet `X ⊕ Y` is the binary coproduct in `UltRPos.{u}`. -/
noncomputable def UltRPos.sumIsColimit (X Y : UltRPos.{u}) :
    Limits.IsColimit (UltRPos.sumCofan X Y) :=
  Limits.BinaryCofan.isColimitMk
    (fun s ↦ ⟨RightUltrafunctor.sumOrderIso.symm (s.inl.hom, s.inr.hom)⟩)
    (fun _ ↦ by ext _; rfl) (fun _ ↦ by ext _; rfl)
    (fun s _ h₁ h₂ ↦ by
      ext (x | y); exacts [congrArg (fun k : X ⟶ s.pt ↦ k x) h₁,
        congrArg (fun k : Y ⟶ s.pt ↦ k y) h₂])

/-- Binary coproduct cofan for `X Y : UltPos.{u}` with vertex `UltPos.of (X ⊕ Y)`. -/
@[expose] noncomputable def UltPos.sumCofan (X Y : UltPos.{u}) : Limits.BinaryCofan X Y :=
  Limits.BinaryCofan.mk (P := UltPos.of (X ⊕ Y)) ⟨Ultrafunctor.inl⟩ ⟨Ultrafunctor.inr⟩
/-- The disjoint union ultraposet `X ⊕ Y` is the binary coproduct in `UltPos.{u}`. -/
noncomputable def UltPos.sumIsColimit (X Y : UltPos.{u}) :
    Limits.IsColimit (UltPos.sumCofan X Y) :=
  Limits.BinaryCofan.isColimitMk
    (fun s ↦ ⟨Ultrafunctor.sumOrderIso.symm (s.inl.hom, s.inr.hom)⟩)
    (fun _ ↦ by ext _; rfl) (fun _ ↦ by ext _; rfl)
    (fun s _ h₁ h₂ ↦ by
      ext (x | y); exacts [congrArg (fun k : X ⟶ s.pt ↦ k x) h₁,
        congrArg (fun k : Y ⟶ s.pt ↦ k y) h₂])

end BinaryCoproducts

end Papers.arxiv_2304_10956
