module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lingyuan Ye, "Ultraposet, Distributive Lattice,
and Coherent Locale", arXiv:2304.10956 (v1), https://arxiv.org/abs/2304.10956v1. Original paper
copyright (c) 2023 Lingyuan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2304_10956/README.md. -/

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Papers.arxiv_2304_10956.Reconstruction

/-! # Dualities for Distributive Lattices and Coherent Locales
Section 6 (`\label{sec:dual}`, lines 771–869) of Lingyuan Ye (`arXiv:2304.10956v1`), proving
$\mathbf{CLoc} \simeq \mathbf{CUltLPos}$ and $\mathbf{DL}^{\mathrm{op}} \simeq \mathbf{CUltPos}$
under standard Lean axioms. Errata: None. -/

public section
open CategoryTheory Opposite
namespace Papers.arxiv_2304_10956
universe u

/-! ### 1. Frame Structure on $\Omega(P)$ and $\Omega : \mathbf{UltLPos} \to \mathbf{Loc}$ -/
noncomputable instance UltraClLowerSet.instFrameDual {P : Type u} [PartialOrder P]
    [Ultraposet P] : Order.Frame (UltraClLowerSet P)ᵒᵈ :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun K S ↦ by
        rw [← OrderDual.ofDual_le_ofDual]; intro x hx
        change x ∈ ((OrderDual.ofDual K ⊔ sInf (OrderDual.ofDual ⁻¹' S) :
          UltraClLowerSet P) : Set P)
        rw [UltraClLowerSet.coe_sup, Set.mem_union, UltraClLowerSet.coe_sInf, Set.mem_sInter]
        exact (em (x ∈ OrderDual.ofDual K)).imp id fun hxK _ ⟨L, hL, hEq⟩ ↦ hEq ▸
          ((Set.mem_union _ _ _).mp (OrderDual.ofDual_le_ofDual.mpr
            (le_biSup (fun M : (UltraClLowerSet P)ᵒᵈ ↦ K ⊓ M) (hL : OrderDual.toDual L ∈ S)) hx)
            |>.resolve_left hxK) }
namespace LeftUltrafunctor
variable {P : Type u} [PartialOrder P] [Ultraposet P]
@[simp, grind =] theorem twoPoset_inf_apply (φ ψ : LeftUltrafunctor P TwoPoset.{u}) (p : P) :
    (φ ⊓ ψ) p = φ p ⊓ ψ p := by
  let χ : LeftUltrafunctor P TwoPoset.{u} :=
    ⟨⟨fun q ↦ φ q ⊓ ψ q, fun _ _ h ↦ inf_le_inf (φ.monotone h) (ψ.monotone h)⟩,
      fun f μ ↦ (inf_le_inf (φ.map_ultraprod_le f μ) (ψ.map_ultraprod_le f μ)).trans_eq
        (map_inf (twoPosetUltraprodBoundedLatticeHom μ) (φ ∘ f) (ψ ∘ f)).symm⟩
  have hEq : φ ⊓ ψ = χ := le_antisymm
    (fun q ↦ le_inf ((inf_le_left : φ ⊓ ψ ≤ φ) q) ((inf_le_right : φ ⊓ ψ ≤ ψ) q))
    (le_inf (fun _ ↦ inf_le_left) (fun _ ↦ inf_le_right))
  exact congrArg (fun ξ : LeftUltrafunctor P TwoPoset.{u} ↦ ξ p) hEq
theorem twoPoset_sup_apply (φ ψ : LeftUltrafunctor P TwoPoset.{u}) (p : P) :
    (φ ⊔ ψ) p = φ p ⊔ ψ p := by rfl
theorem twoPoset_top_apply (p : P) : (⊤ : LeftUltrafunctor P TwoPoset.{u}) p = ⊤ := top_apply p
theorem twoPoset_bot_apply (p : P) : (⊥ : LeftUltrafunctor P TwoPoset.{u}) p = ⊥ := by rfl
noncomputable instance instFrameTwoPoset : Order.Frame (LeftUltrafunctor P TwoPoset.{u}) :=
  { LeftUltrafunctor.instCompleteLattice,
    Order.Frame.ofMinimalAxioms
      { inf_sSup_le_iSup_inf := fun φ S p ↦ by
          rw [twoPoset_inf_apply, sSup_apply]
          rcases TwoPoset.eq_bot_or_eq_top (φ p) with hp | hp
          · rw [hp, bot_inf_eq]; exact bot_le
          · rw [hp, top_inf_eq]; refine iSup₂_le fun ψ hψ ↦ ?_
            have hle := le_biSup (fun χ : LeftUltrafunctor P TwoPoset.{u} ↦ φ ⊓ χ) hψ
            simpa only [twoPoset_inf_apply, hp, top_inf_eq] using hle p } with }
end LeftUltrafunctor
section OmegaMap
variable {P Q R : Type u} [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q]
  [PartialOrder R] [Ultraposet R]
/-- Precomposition frame homomorphism $\varphi^* : \Omega(Q) \to \Omega(P)$ along $f : P \to Q$. -/
noncomputable def omegaMap (f : LeftUltrafunctor P Q) :
    FrameHom (LeftUltrafunctor Q TwoPoset.{u}) (LeftUltrafunctor P TwoPoset.{u}) where
  toFun ψ := ψ.comp f; map_inf' _ _ := LeftUltrafunctor.ext fun _ ↦ by simp
  map_top' := LeftUltrafunctor.ext fun _ ↦ by simp
  map_sSup' _ := LeftUltrafunctor.ext fun _ ↦ by simp [sSup_image]
theorem omegaMap_def (f : LeftUltrafunctor P Q) (ψ) : omegaMap f ψ = ψ.comp f := by rfl
@[simp, grind =] theorem omegaMap_apply (f : LeftUltrafunctor P Q) (ψ) (p : P) :
    omegaMap f ψ p = ψ (f p) := by rfl
@[simp, grind =] theorem omegaMap_id : omegaMap (.id P) = .id _ :=
  FrameHom.ext fun _ ↦ LeftUltrafunctor.ext fun _ ↦ rfl
@[simp, grind =] theorem omegaMap_comp (g : LeftUltrafunctor Q R) (f : LeftUltrafunctor P Q) :
    omegaMap (g.comp f) = (omegaMap f).comp (omegaMap g) :=
  FrameHom.ext fun _ ↦ LeftUltrafunctor.ext fun _ ↦ rfl
end OmegaMap
/-- Covariant locale functor $\Omega : \mathbf{UltLPos} \to \mathbf{Loc}$. -/
@[expose] noncomputable def omegaFunctor : UltLPos.{u} ⥤ Locale.{u} where
  obj P := Locale.of (LeftUltrafunctor P TwoPoset.{u}); map f := (Frm.ofHom (omegaMap f.hom)).op
  map_id _ := Quiver.Hom.unop_inj (Frm.hom_ext omegaMap_id)
  map_comp f g := Quiver.Hom.unop_inj (Frm.hom_ext (omegaMap_comp g.hom f.hom))
@[simp, grind =] theorem omegaFunctor_obj (P : UltLPos.{u}) :
    omegaFunctor.obj P = Locale.of (LeftUltrafunctor P TwoPoset.{u}) := by rfl
@[grind =] theorem omegaFunctor_map {P Q : UltLPos.{u}} (f : P ⟶ Q) :
    omegaFunctor.map f = (Frm.ofHom (omegaMap f.hom)).op := by rfl
theorem idealMapFrameHom_comp_modLeftUltrafunctorTwoOrderIsoIdeal {C D : Type u}
    [DistribLattice C] [BoundedOrder C] [DistribLattice D] [BoundedOrder D]
    (σ : BoundedLatticeHom C D)
    (φ : LeftUltrafunctor (BoundedLatticeHom C TwoPoset.{u}) TwoPoset.{u}) :
    idealMapFrameHom σ (modLeftUltrafunctorTwoOrderIsoIdeal C φ) =
      modLeftUltrafunctorTwoOrderIsoIdeal D (omegaMap (modMap σ).toLeftUltrafunctor φ) := by
  let I : Order.Ideal C := modLeftUltrafunctorTwoOrderIsoIdeal C φ
  apply (modLeftUltrafunctorTwoOrderIsoIdeal D).symm.injective
  rw [OrderIso.symm_apply_apply]; refine LeftUltrafunctor.ext fun x ↦ ?_
  rw [TwoPoset.eq_iff_eq_bot_iff, modLeftUltrafunctorTwoOrderIsoIdeal_symm_apply_eq_bot_iff,
    omegaMap_apply, ← (modLeftUltrafunctorTwoOrderIsoIdeal C).symm_apply_apply φ,
    OrderIso.apply_symm_apply, modLeftUltrafunctorTwoOrderIsoIdeal_symm_apply_eq_bot_iff]
  change (∀ d ∈ idealMapFrameHom σ I, x d = ⊥) ↔ ∀ c ∈ I, (modMap σ x) c = ⊥
  simp only [mem_idealMapFrameHom_iff, modMap_apply]
  exact ⟨fun h c hc ↦ h (σ c) ⟨c, hc, le_rfl⟩,
    fun h d ⟨c, hc, hd⟩ ↦ TwoPoset.le_bot_iff.mp ((OrderHomClass.mono x hd).trans_eq (h c hc))⟩
/-! ### 2. Subcategory `CUltLPos` and Restricted $\Omega : \mathbf{CUltLPos} \to \mathbf{CLoc}$ -/
namespace UltLPos
/-- Every categorical isomorphism in `UltLPos.{u}` is a strict ultraposet isomorphism. -/
def ultraposetIsoOfIso {X Y : UltLPos.{u}} (i : X ≅ Y) : UltraposetIso X Y where
  toOrderIso :=
    { toFun := i.hom, invFun := i.inv
      left_inv := fun x ↦ congrArg (fun k : X ⟶ X ↦ k x) i.hom_inv_id
      right_inv := fun y ↦ congrArg (fun k : Y ⟶ Y ↦ k y) i.inv_hom_id
      map_rel_iff' := fun {a b} ↦ ⟨fun h ↦ by
          have h' : i.inv (i.hom a) ≤ i.inv (i.hom b) := i.inv.hom.monotone h
          rwa [← comp_apply, ← comp_apply, i.hom_inv_id, id_apply, id_apply] at h',
        fun h ↦ i.hom.hom.monotone h⟩ }
  map_ultraprod' f μ := by
    change i.hom (Ultraposet.ultraprod f μ) = Ultraposet.ultraprod (i.hom ∘ f) μ
    refine le_antisymm (i.hom.hom.map_ultraprod_le f μ) ?_
    have hinv := i.inv.hom.map_ultraprod_le (i.hom ∘ f) μ
    have hc : i.inv.hom ∘ i.hom ∘ f = f :=
      funext fun s ↦ congrArg (fun k : X ⟶ X ↦ k (f s)) i.hom_inv_id
    rw [hc] at hinv
    have hm : i.hom (i.inv (Ultraposet.ultraprod (i.hom ∘ f) μ)) ≤
        i.hom (Ultraposet.ultraprod f μ) := i.hom.hom.monotone hinv
    rwa [← comp_apply, i.inv_hom_id, id_apply] at hm
@[simp, grind =] theorem ultraposetIsoOfIso_apply {X Y : UltLPos.{u}} (i : X ≅ Y) (x : X) :
    ultraposetIsoOfIso i x = i.hom x := by rfl
@[simp, grind =] theorem ultraposetIsoOfIso_symm_apply {X Y : UltLPos.{u}} (i : X ≅ Y) (y : Y) :
    (ultraposetIsoOfIso i).symm y = i.inv y := by rfl
end UltLPos
/-- Predicate stating that `P` lies in the essential image of `ptFunctor`. -/
def InEssImagePt (P : Type u) [PartialOrder P] [Ultraposet P] : Prop :=
  ∃ L, Nonempty (ptFunctor.obj L ≅ UltLPos.of P)
theorem inEssImagePt_def (P : Type u) [PartialOrder P] [Ultraposet P] :
    InEssImagePt P = ∃ L, Nonempty (ptFunctor.obj L ≅ UltLPos.of P) := by rfl
section InEssImagePtAPI
variable {P Q : Type u} [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q]
@[simp, grind =] theorem inEssImagePt_iff :
    InEssImagePt P ↔ ∃ L, Nonempty (ptFunctor.obj L ≅ UltLPos.of P) := by rfl
theorem inEssImagePt_pt (L : CoherentLocale.{u}) : InEssImagePt (FrameHom L TwoPoset.{u}) :=
  ⟨L, ⟨Iso.refl _⟩⟩
theorem inEssImagePt_mod (D : Type u) [DistribLattice D] [BoundedOrder D] :
    InEssImagePt (BoundedLatticeHom D TwoPoset.{u}) :=
  ⟨idlFunctor.obj (op (BddDistLat.of D)), ⟨idlFunctorPtIsoMod.app (op (BddDistLat.of D))⟩⟩
theorem UltraposetIso.inEssImagePt_iff (e : UltraposetIso P Q) : InEssImagePt P ↔ InEssImagePt Q :=
  ⟨fun ⟨L, ⟨i⟩⟩ ↦ ⟨L, ⟨i.trans (UltLPos.isoOfUltraposetIso e)⟩⟩,
   fun ⟨L, ⟨i⟩⟩ ↦ ⟨L, ⟨i.trans (UltLPos.isoOfUltraposetIso e.symm)⟩⟩⟩
theorem inEssImagePt_iff_exists_mod : InEssImagePt P ↔ ∃ D : BddDistLat.{u},
    Nonempty (UltLPos.of (BoundedLatticeHom D TwoPoset.{u}) ≅ UltLPos.of P) :=
  ⟨fun ⟨L, ⟨i⟩⟩ ↦ ⟨BddDistLat.of (Order.CompactElements L),
    ⟨(idlFunctorPtIsoMod.app (op (BddDistLat.of (Order.CompactElements L)))).symm.trans
      ((ptFunctor.mapIso (CoherentLocale.idlCompactIso L)).trans i)⟩⟩,
   fun ⟨D, ⟨i⟩⟩ ↦ ⟨idlFunctor.obj (op D), ⟨(idlFunctorPtIsoMod.app (op D)).trans i⟩⟩⟩
end InEssImagePtAPI
private lemma isCompactElement_map_orderIso {A B : Type u} [CompleteLattice A] [CompleteLattice B]
    (e : A ≃o B) {a : A} (ha : IsCompactElement a) : IsCompactElement (e a) := by
  rw [isCompactElement_iff_le_of_directed_sSup_le] at ha ⊢; intro s hs hdir hle
  have hdir' : DirectedOn (· ≤ ·) (e.symm '' s) := fun _ ⟨u, hu, hu'⟩ _ ⟨v, hv, hv'⟩ ↦
    let ⟨w, hw, huw, hvw⟩ := hdir u hu v hv
    ⟨e.symm w, ⟨w, hw, rfl⟩, hu' ▸ e.symm.monotone huw, hv' ▸ e.symm.monotone hvw⟩
  have hle' : a ≤ sSup (e.symm '' s) := by
    rw [← map_sSup e.symm]; exact (e.symm_apply_apply a).symm.le.trans (e.symm.monotone hle)
  obtain ⟨_, ⟨y, hy, rfl⟩, hay⟩ := ha (e.symm '' s) (hs.image e.symm) hdir' hle'
  exact ⟨y, hy, (e.monotone hay).trans_eq (e.apply_symm_apply y)⟩
private lemma isCompactElement_orderIso_iff {A B : Type u} [CompleteLattice A] [CompleteLattice B]
    (e : A ≃o B) {a : A} : IsCompactElement (e a) ↔ IsCompactElement a :=
  ⟨fun h ↦ e.symm_apply_apply a ▸ isCompactElement_map_orderIso e.symm h,
    isCompactElement_map_orderIso e⟩
private lemma isCoherentFrame_of_orderIso {A B : Type u} [Order.Frame A] [Order.IsCoherentFrame A]
    [Order.Frame B] (e : A ≃o B) : Order.IsCoherentFrame B := by
  obtain ⟨hcg, htop, hinf⟩ := Order.isCoherentFrame_iff.mp ‹Order.IsCoherentFrame A›
  refine Order.isCoherentFrame_iff.mpr ⟨⟨fun b ↦ ?_⟩, ?_, fun x y hx hy ↦ ?_⟩
  · obtain ⟨S, hS, hb⟩ := hcg.exists_sSup_eq (e.symm b)
    refine ⟨e '' S, fun _ ⟨a, ha, hEq⟩ ↦ hEq ▸ (isCompactElement_orderIso_iff e).mpr (hS a ha), ?_⟩
    rw [isLUB_iff_sSup_eq, ← map_sSup e, hb, e.apply_symm_apply]
  · rw [← map_top e, isCompactElement_orderIso_iff]; exact htop
  · rw [← e.apply_symm_apply (x ⊓ y), map_inf e.symm, isCompactElement_orderIso_iff]
    exact hinf ((isCompactElement_orderIso_iff e.symm).mpr hx)
      ((isCompactElement_orderIso_iff e.symm).mpr hy)
/-- Full subcategory $\mathbf{CUltLPos}$ of `UltLPos` on the essential image of `ptFunctor`. -/
structure CUltLPos : Type (u + 1) where
  /-- Construct an object of `CUltLPos` from an ultraposet in the essential image of `ptFunctor`. -/
  of ::
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Partial order on `carrier`. -/
  [toPartialOrder : PartialOrder carrier]
  /-- Ultraposet structure on `carrier`. -/
  [toUltraposet : Ultraposet carrier]
  /-- Witness that `carrier` lies in the essential image of `ptFunctor`. -/
  inEssImagePt' : InEssImagePt carrier
namespace CUltLPos
instance instCoeSort : CoeSort CUltLPos.{u} (Type u) := ⟨CUltLPos.carrier⟩
attribute [coe] CUltLPos.carrier
instance instPartialOrder (P : CUltLPos.{u}) : PartialOrder P := P.toPartialOrder
instance instUltraposet (P : CUltLPos.{u}) : Ultraposet P := P.toUltraposet
theorem inEssImagePt (P : CUltLPos.{u}) : InEssImagePt P := P.inEssImagePt'
noncomputable instance instInhabited : Inhabited CUltLPos.{u} := ⟨.of _ (inEssImagePt_mod PUnit)⟩
/-- Morphisms in `CUltLPos.{u}`: bundled left ultrafunctors `LeftUltrafunctor P Q`. -/
@[ext] structure Hom (P Q : CUltLPos.{u}) : Type u where
  /-- Underlying `LeftUltrafunctor P Q`. -/
  hom : LeftUltrafunctor P Q
instance instCategory : Category CUltLPos.{u} where
  Hom := Hom; id P := ⟨LeftUltrafunctor.id P⟩; comp f g := ⟨g.hom.comp f.hom⟩
instance Hom.instFunLike (P Q : CUltLPos.{u}) : FunLike (P ⟶ Q) P Q where
  coe f := f.hom; coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)
instance Hom.instOrderHomClass (P Q : CUltLPos.{u}) : OrderHomClass (P ⟶ Q) P Q :=
  ⟨fun f _ _ h ↦ f.hom.monotone h⟩
instance Hom.instPartialOrder (P Q : CUltLPos.{u}) : PartialOrder (P ⟶ Q) :=
  PartialOrder.lift DFunLike.coe DFunLike.coe_injective
/-- Full-and-faithful forgetful functor embedding `CUltLPos.{u}` into `UltLPos.{u}`. -/
@[expose] def toUltLPos : CUltLPos.{u} ⥤ UltLPos.{u} where obj P := UltLPos.of P; map f := ⟨f.hom⟩
/-- Bundled full-faithfulness witness for `CUltLPos.toUltLPos`. -/
def fullyFaithfulToUltLPos : toUltLPos.{u}.FullyFaithful where preimage g := ⟨g.hom⟩
instance instFullToUltLPos : toUltLPos.{u}.Full := fullyFaithfulToUltLPos.full
instance instFaithfulToUltLPos : toUltLPos.{u}.Faithful := fullyFaithfulToUltLPos.faithful
section Morphisms
variable {P Q R : CUltLPos.{u}}
@[ext] theorem ext {f g : P ⟶ Q} (h : ∀ x : P, f x = g x) : f = g := DFunLike.ext f g h
@[simp, grind =] lemma id_apply (P : CUltLPos.{u}) (x : P) : (𝟙 P : P ⟶ P) x = x := by rfl
@[simp, grind =] lemma comp_apply (f : P ⟶ Q) (g : Q ⟶ R) (x : P) : (f ≫ g) x = g (f x) := by rfl
/-- Construct an isomorphism in `CUltLPos.{u}` from an `UltraposetIso`. -/
def isoOfUltraposetIso (e : UltraposetIso P Q) : P ≅ Q :=
  { hom := ⟨e.toUltrafunctor.toLeftUltrafunctor⟩, inv := ⟨e.symm.toUltrafunctor.toLeftUltrafunctor⟩
    hom_inv_id := DFunLike.ext _ _ e.symm_apply_apply
    inv_hom_id := DFunLike.ext _ _ e.apply_symm_apply }
@[simp, grind =] lemma toUltLPos_obj (P : CUltLPos.{u}) : toUltLPos.obj P = UltLPos.of P := by rfl
@[grind =] lemma toUltLPos_map_apply (f : P ⟶ Q) (x : P) : toUltLPos.map f x = f x := by rfl
/-- Every isomorphism in `CUltLPos.{u}` is an `UltraposetIso`. -/
def ultraposetIsoOfIso (i : P ≅ Q) : UltraposetIso P Q :=
  UltLPos.ultraposetIsoOfIso (toUltLPos.mapIso i)
end Morphisms
instance instIsCoherentFrameOmega (P : CUltLPos.{u}) :
    Order.IsCoherentFrame (LeftUltrafunctor P TwoPoset.{u}) := by
  obtain ⟨D, ⟨i⟩⟩ := inEssImagePt_iff_exists_mod.mp P.inEssImagePt
  exact isCoherentFrame_of_orderIso ((modLeftUltrafunctorTwoOrderIsoIdeal D).symm.trans
    ((UltLPos.ultraposetIsoOfIso i).leftUltrafunctorCongrLeft TwoPoset.{u}))
end CUltLPos
/-- Corestriction $\mathrm{pt} : \mathbf{CLoc} \to \mathbf{CUltLPos}$ of `ptFunctor`. -/
@[expose] noncomputable def ptToCUltLPos : CoherentLocale.{u} ⥤ CUltLPos.{u} where
  obj L := CUltLPos.of (FrameHom L TwoPoset.{u}) (inEssImagePt_pt L); map f := ⟨ptMap f.unopHom⟩
@[simp, grind =] theorem ptToCUltLPos_obj (L : CoherentLocale.{u}) :
    ptToCUltLPos.obj L = CUltLPos.of (FrameHom L TwoPoset.{u}) (inEssImagePt_pt L) := by rfl
@[grind =] theorem ptToCUltLPos_map_apply {L₁ L₂ : CoherentLocale.{u}} (f : L₁ ⟶ L₂)
    (x : FrameHom L₁ TwoPoset.{u}) : ptToCUltLPos.map f x = x.comp f.unopHom := by rfl
@[simp, grind =] theorem ptToCUltLPos_comp_toUltLPos :
    ptToCUltLPos.{u} ⋙ CUltLPos.toUltLPos = ptFunctor := by rfl
instance instEssSurjPtToCUltLPos : ptToCUltLPos.{u}.EssSurj where
  mem_essImage P := let ⟨L, ⟨i⟩⟩ := P.inEssImagePt
    ⟨L, ⟨CUltLPos.fullyFaithfulToUltLPos.preimageIso i⟩⟩
/-- Restricted locale functor $\Omega : \mathbf{CUltLPos} \to \mathbf{CLoc}$. -/
@[expose] noncomputable def omegaCUltLPosFunctor : CUltLPos.{u} ⥤ CoherentLocale.{u} where
  obj P := CoherentLocale.of (LeftUltrafunctor P TwoPoset.{u}); map f := ⟨omegaMap f.hom⟩
  map_id _ := CoherentLocale.Hom.ext omegaMap_id
  map_comp _ _ := CoherentLocale.Hom.ext (omegaMap_comp _ _)
@[simp, grind =] theorem omegaCUltLPosFunctor_obj (P : CUltLPos.{u}) :
    omegaCUltLPosFunctor.obj P = CoherentLocale.of (LeftUltrafunctor P TwoPoset.{u}) := by rfl
@[simp, grind =] theorem omegaCUltLPosFunctor_comp_toLocale :
    omegaCUltLPosFunctor.{u} ⋙ CoherentLocale.toLocale =
      CUltLPos.toUltLPos ⋙ omegaFunctor := by rfl
/-! ### 3. Adjunction $\Omega \dashv \mathrm{pt}$ and $\mathbf{CLoc} \simeq \mathbf{CUltLPos}$ -/
/-- Pointwise specialization partial order on locale morphisms `X ⟶ Y`. -/
scoped instance instPartialOrderLocaleHom (X Y : Locale.{u}) : PartialOrder (X ⟶ Y) :=
  PartialOrder.lift (fun f : X ⟶ Y ↦ (f.unop.hom : Y → X))
    fun _ _ h ↦ Quiver.Hom.unop_inj (Frm.hom_ext (DFunLike.coe_injective h))
section PtOmegaEval
variable {P : Type u} [PartialOrder P] [Ultraposet P] {L : Type u} [Order.Frame L]
  [Order.IsCoherentFrame L]
/-- Evaluation at an open `u : L` as a left ultrafunctor $\mathrm{pt}(L) \to \mathbf{2}$. -/
noncomputable def evalPtLeftUltrafunctor (u : L) :
    LeftUltrafunctor (FrameHom L TwoPoset.{u}) TwoPoset.{u} where
  toFun x := x u; monotone' _ _ h := frameHom_le_def.mp h u
  map_ultraprod_le' f μ := by
    change (Ultraposet.ultraprod f μ) u ≤ Ultraposet.ultraprod (fun s ↦ f s u) μ
    rw [frameHomTwo_ultraprod_apply]
    exact iSup₂_le fun _ hku ↦ Ultraposet.ultraprod_mono (fun s ↦ OrderHomClass.mono (f s) hku) μ
@[simp, grind =] theorem evalPtLeftUltrafunctor_apply (u : L) (x : FrameHom L TwoPoset.{u}) :
    evalPtLeftUltrafunctor u x = x u := by rfl
private noncomputable def evalOmegaFrameHomAt
    (g : FrameHom L (LeftUltrafunctor P TwoPoset.{u})) (p : P) : FrameHom L TwoPoset.{u} :=
  { toFun := fun u ↦ g u p, map_inf' := fun _ _ ↦ by simp [map_inf]
    map_top' := by simp [map_top], map_sSup' := fun _ ↦ by simp [map_sSup, sSup_image] }
end PtOmegaEval
/-- Natural hom-poset order isomorphism $\mathbf{UltLPos}(P, \mathrm{pt}(L)) \simeq_{\mathrm{o}}
\mathbf{Frm}(L, \Omega(P))$. -/
noncomputable def leftUltrafunctorPtOrderIsoFrameHomOmega (P : Type u) [PartialOrder P]
    [Ultraposet P] (L : Type u) [Order.Frame L] [Order.IsCoherentFrame L] :
    LeftUltrafunctor P (FrameHom L TwoPoset.{u}) ≃o FrameHom L (LeftUltrafunctor P TwoPoset.{u}) :=
  { toFun := fun f ↦
      { toFun := fun u ↦ (evalPtLeftUltrafunctor u).comp f
        map_inf' := fun _ _ ↦ LeftUltrafunctor.ext fun _ ↦ by simp
        map_top' := LeftUltrafunctor.ext fun _ ↦ by simp
        map_sSup' := fun S ↦ LeftUltrafunctor.ext fun p ↦ by
          change f p (sSup S) = (sSup ((fun u : L ↦ (evalPtLeftUltrafunctor u).comp f) '' S)) p
          simp [map_sSup, sSup_image] }
    invFun := fun g ↦
      { toFun := evalOmegaFrameHomAt g
        monotone' := fun _ _ hp ↦ frameHom_le_def.mpr fun u ↦ (g u).monotone hp
        map_ultraprod_le' := fun h μ ↦ (coherentFrameHomTwoOrderIsoCompactMod L).map_rel_iff.mp <|
          boundedLatticeHom_le_def.mpr fun k ↦ by
            change g (k : L) (Ultraposet.ultraprod h μ) ≤
              (Ultraposet.ultraprod (fun s ↦ evalOmegaFrameHomAt g (h s)) μ) (k : L)
            rw [frameHomTwo_ultraprod_apply_of_isCompactElement _ μ k.isCompactElement]
            exact (g (k : L)).map_ultraprod_le h μ }
    left_inv := fun _ ↦ LeftUltrafunctor.ext fun _ ↦ FrameHom.ext fun _ ↦ rfl
    right_inv := fun _ ↦ FrameHom.ext fun _ ↦ LeftUltrafunctor.ext fun _ ↦ rfl
    map_rel_iff' := ⟨fun h p ↦ frameHom_le_def.mpr fun u ↦ h u p,
      fun h u p ↦ frameHom_le_def.mp (h p) u⟩ }
/-- Reconstruction order isomorphism $\Omega(\mathrm{pt}(L)) \simeq_{\mathrm{o}} L$. -/
noncomputable def ptLeftUltrafunctorTwoOrderIsoFrame (L : Type u) [Order.Frame L]
    [Order.IsCoherentFrame L] : LeftUltrafunctor (FrameHom L TwoPoset.{u}) TwoPoset.{u} ≃o L :=
  ((coherentFrameHomTwoUltraposetIsoCompactMod L).leftUltrafunctorCongrLeft TwoPoset.{u}).trans
    ((modLeftUltrafunctorTwoOrderIsoIdeal (Order.CompactElements L)).trans
      (Order.CoherentFrame.orderIsoIdealCompact L).symm)
section PtOmegaSimp
variable {P : Type u} [PartialOrder P] [Ultraposet P] {L : Type u} [Order.Frame L]
  [Order.IsCoherentFrame L]
@[simp, grind =] theorem leftUltrafunctorPtOrderIsoFrameHomOmega_apply
    (f : LeftUltrafunctor P (FrameHom L TwoPoset.{u})) (u : L) (p : P) :
    leftUltrafunctorPtOrderIsoFrameHomOmega P L f u p = f p u := by rfl
@[simp, grind =] theorem leftUltrafunctorPtOrderIsoFrameHomOmega_symm_apply
    (g : FrameHom L (LeftUltrafunctor P TwoPoset.{u})) (p : P) (u : L) :
    (leftUltrafunctorPtOrderIsoFrameHomOmega P L).symm g p u = g u p := by rfl
@[grind =] theorem ptLeftUltrafunctorTwoOrderIsoFrame_symm_apply_apply (u : L)
    (x : FrameHom L TwoPoset.{u}) : (ptLeftUltrafunctorTwoOrderIsoFrame L).symm u x = x u := by
  dsimp [ptLeftUltrafunctorTwoOrderIsoFrame]
  rw [TwoPoset.eq_iff_eq_bot_iff, UltraposetIso.leftUltrafunctorCongrLeft_symm_apply,
    modLeftUltrafunctorTwoOrderIsoIdeal_symm_apply_eq_bot_iff]
  have hu : (⨆ (k : Order.CompactElements L) (_ : (k : L) ≤ u), (k : L)) = u :=
    (Order.CoherentFrame.orderIsoIdealCompact L).left_inv u
  conv_rhs => rw [← hu, map_iSup₂]
  simp only [iSup_eq_bot]
  exact ⟨fun h k hku ↦ h (Order.CoherentFrame.mem_orderIsoIdealCompact_iff.mpr hku),
    fun h k hk ↦ h k (Order.CoherentFrame.mem_orderIsoIdealCompact_iff.mp hk)⟩
@[simp, grind =] theorem ptLeftUltrafunctorTwoOrderIsoFrame_symm_apply (u : L) :
    (ptLeftUltrafunctorTwoOrderIsoFrame L).symm u = evalPtLeftUltrafunctor u :=
  LeftUltrafunctor.ext (ptLeftUltrafunctorTwoOrderIsoFrame_symm_apply_apply u)
end PtOmegaSimp
/-- Hom-poset order isomorphism $\mathbf{UltLPos}(P, \mathrm{pt}(L)) \simeq_{\mathrm{o}}
\mathbf{Loc}(\Omega(P), L)$. -/
noncomputable def ultLPosPtHomOrderIsoLocaleOmega (P : UltLPos.{u}) (L : CoherentLocale.{u}) :
    (P ⟶ ptFunctor.obj L) ≃o (omegaFunctor.obj P ⟶ CoherentLocale.toLocale.obj L) where
  toFun f := (Frm.ofHom (leftUltrafunctorPtOrderIsoFrameHomOmega P L f.hom)).op
  invFun g := ⟨(leftUltrafunctorPtOrderIsoFrameHomOmega P L).symm
    (Frm.Hom.hom g.unop : FrameHom L (LeftUltrafunctor P TwoPoset.{u}))⟩
  left_inv f := UltLPos.Hom.ext ((leftUltrafunctorPtOrderIsoFrameHomOmega P L).left_inv f.hom)
  right_inv g := Quiver.Hom.unop_inj <| Frm.hom_ext <|
    (leftUltrafunctorPtOrderIsoFrameHomOmega P L).right_inv
      (Frm.Hom.hom g.unop : FrameHom L (LeftUltrafunctor P TwoPoset.{u}))
  map_rel_iff' := (leftUltrafunctorPtOrderIsoFrameHomOmega P L).map_rel_iff
theorem ultLPosPtHomEquivLocaleOmega_naturality {P' P : UltLPos.{u}} {L L' : CoherentLocale.{u}}
    (h : P' ⟶ P) (f : P ⟶ ptFunctor.obj L) (k : L ⟶ L') :
    ultLPosPtHomOrderIsoLocaleOmega P' L' (h ≫ f ≫ ptFunctor.map k) =
      omegaFunctor.map h ≫ ultLPosPtHomOrderIsoLocaleOmega P L f ≫
        CoherentLocale.toLocale.map k := by
  refine Quiver.Hom.unop_inj (Frm.ext fun _ ↦ LeftUltrafunctor.ext fun _ ↦ ?_); rfl
/-- Adjunction $\Omega \dashv \mathrm{pt}$ between `CUltLPos.{u}` and `CoherentLocale.{u}`. -/
noncomputable def omegaPtCUltLPosAdjunction : omegaCUltLPosFunctor.{u} ⊣ ptToCUltLPos.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P L ↦
        { toFun := fun g ↦ ⟨(leftUltrafunctorPtOrderIsoFrameHomOmega P L).symm g.unopHom⟩
          invFun := fun f ↦ ⟨leftUltrafunctorPtOrderIsoFrameHomOmega P L f.hom⟩
          left_inv := fun g ↦ CoherentLocale.Hom.ext
            ((leftUltrafunctorPtOrderIsoFrameHomOmega P L).right_inv g.unopHom)
          right_inv := fun f ↦ CUltLPos.Hom.ext
            ((leftUltrafunctorPtOrderIsoFrameHomOmega P L).left_inv f.hom) }
      homEquiv_naturality_left_symm := fun _ _ ↦ by
        refine CoherentLocale.ext fun _ ↦ LeftUltrafunctor.ext fun _ ↦ ?_; rfl
      homEquiv_naturality_right := fun _ _ ↦ by
        refine CUltLPos.ext fun _ ↦ FrameHom.ext fun _ ↦ ?_; rfl }
@[simp, grind =] theorem omegaPtCUltLPosAdjunction_counit_app_unopHom (L : CoherentLocale.{u}) :
    (omegaPtCUltLPosAdjunction.counit.app L).unopHom =
      ((ptLeftUltrafunctorTwoOrderIsoFrame L).symm :
        FrameHom L (LeftUltrafunctor (FrameHom L TwoPoset.{u}) TwoPoset.{u})) := by
  rw [(omegaPtCUltLPosAdjunction.homEquiv_symm_id L).symm]
  refine FrameHom.ext fun u ↦ LeftUltrafunctor.ext fun x ↦ ?_; dsimp [omegaPtCUltLPosAdjunction]
  exact (ptLeftUltrafunctorTwoOrderIsoFrame_symm_apply_apply u x).symm
instance instIsIsoOmegaPtCUltLPosCounit : IsIso omegaPtCUltLPosAdjunction.{u}.counit := by
  have _ : ∀ L : CoherentLocale.{u}, IsIso (omegaPtCUltLPosAdjunction.counit.app L) := fun L ↦
    (CoherentLocale.Hom.ext (omegaPtCUltLPosAdjunction_counit_app_unopHom L) :
      omegaPtCUltLPosAdjunction.counit.app L =
        (CoherentLocale.isoOfOrderIso (ptLeftUltrafunctorTwoOrderIsoFrame L).symm).hom) ▸
      inferInstance
  exact NatIso.isIso_of_isIso_app _
private noncomputable instance : ptToCUltLPos.{u}.Full :=
  omegaPtCUltLPosAdjunction.fullyFaithfulROfIsIsoCounit.full
private noncomputable instance : ptToCUltLPos.{u}.Faithful :=
  omegaPtCUltLPosAdjunction.fullyFaithfulROfIsIsoCounit.faithful
/-- `ptFunctor : CoherentLocale.{u} ⥤ UltLPos.{u}` is full and faithful. -/
noncomputable def fullyFaithfulPtFunctor : ptFunctor.{u}.FullyFaithful :=
  omegaPtCUltLPosAdjunction.fullyFaithfulROfIsIsoCounit.comp CUltLPos.fullyFaithfulToUltLPos
noncomputable instance instFullPtFunctor : ptFunctor.{u}.Full := fullyFaithfulPtFunctor.full
noncomputable instance instFaithfulPtFunctor : ptFunctor.{u}.Faithful :=
  fullyFaithfulPtFunctor.faithful
instance instIsIsoOmegaPtCUltLPosUnit : IsIso omegaPtCUltLPosAdjunction.{u}.unit := by
  have _ : ∀ P : CUltLPos.{u}, IsIso (omegaPtCUltLPosAdjunction.unit.app P) := fun P ↦
    let ⟨L, ⟨i⟩⟩ := P.inEssImagePt
    (Adjunction.isIso_unit_app_iff_mem_essImage (h := omegaPtCUltLPosAdjunction)).mpr
      ⟨L, ⟨CUltLPos.fullyFaithfulToUltLPos.preimageIso i⟩⟩
  exact NatIso.isIso_of_isIso_app _
/-- Categorical equivalence $\mathbf{CLoc} \simeq \mathbf{CUltLPos}$. -/
noncomputable def coherentLocaleEquivCUltLPos : CoherentLocale.{u} ≌ CUltLPos.{u} :=
  omegaPtCUltLPosAdjunction.toEquivalence.symm
@[simp, grind =] theorem coherentLocaleEquivCUltLPos_functor :
    coherentLocaleEquivCUltLPos.{u}.functor = ptToCUltLPos := by rfl
@[simp, grind =] theorem coherentLocaleEquivCUltLPos_inverse :
    coherentLocaleEquivCUltLPos.{u}.inverse = omegaCUltLPosFunctor := by rfl
/-! ### 4. $\Omega_u : \mathbf{UltPos} \to \mathbf{DL}^{\mathrm{op}}$, `CUltPos`, and Ideals -/
namespace Ultrafunctor
variable {P : Type u} [PartialOrder P] [Ultraposet P]
noncomputable instance instBoundedOrderTwoPoset : BoundedOrder (Ultrafunctor P TwoPoset.{u}) :=
  { top := ⟨⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl⟩,
      fun _ μ ↦ (map_top (twoPosetUltraprodBoundedLatticeHom μ)).symm⟩, le_top := fun _ _ ↦ le_top
    bot := ⟨⟨fun _ ↦ ⊥, fun _ _ _ ↦ le_rfl⟩,
      fun _ μ ↦ (map_bot (twoPosetUltraprodBoundedLatticeHom μ)).symm⟩, bot_le := fun _ _ ↦ bot_le }
@[simp, grind =] lemma twoPoset_top_apply (p : P) : (⊤ : Ultrafunctor P TwoPoset.{u}) p = ⊤ := rfl
@[simp, grind =] lemma twoPoset_bot_apply (p : P) : (⊥ : Ultrafunctor P TwoPoset.{u}) p = ⊥ := rfl
noncomputable instance instMaxTwoPoset : Max (Ultrafunctor P TwoPoset.{u}) where
  max φ ψ := ⟨⟨fun p ↦ φ p ⊔ ψ p, fun _ _ h ↦ sup_le_sup (φ.monotone h) (ψ.monotone h)⟩,
    fun f μ ↦ (congrArg₂ (· ⊔ ·) (φ.map_ultraprod f μ) (ψ.map_ultraprod f μ)).trans
      (map_sup (twoPosetUltraprodBoundedLatticeHom μ) (φ ∘ f) (ψ ∘ f)).symm⟩
noncomputable instance instMinTwoPoset : Min (Ultrafunctor P TwoPoset.{u}) where
  min φ ψ := ⟨⟨fun p ↦ φ p ⊓ ψ p, fun _ _ h ↦ inf_le_inf (φ.monotone h) (ψ.monotone h)⟩,
    fun f μ ↦ (congrArg₂ (· ⊓ ·) (φ.map_ultraprod f μ) (ψ.map_ultraprod f μ)).trans
      (map_inf (twoPosetUltraprodBoundedLatticeHom μ) (φ ∘ f) (ψ ∘ f)).symm⟩
@[simp, grind =] theorem twoPoset_sup_apply (φ ψ : Ultrafunctor P TwoPoset.{u}) (p : P) :
    (φ ⊔ ψ) p = φ p ⊔ ψ p := by rfl
@[simp, grind =] theorem twoPoset_inf_apply (φ ψ : Ultrafunctor P TwoPoset.{u}) (p : P) :
    (φ ⊓ ψ) p = φ p ⊓ ψ p := by rfl
noncomputable instance instDistribLatticeTwoPoset :
    DistribLattice (Ultrafunctor P TwoPoset.{u}) :=
  DFunLike.coe_injective.distribLattice _ .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
end Ultrafunctor
section OmegaUltMap
variable {P Q R : Type u} [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q]
  [PartialOrder R] [Ultraposet R]
/-- Precomposition bounded lattice homomorphism $\varphi^* : \Omega_u(Q) \to \Omega_u(P)$. -/
noncomputable def omegaUltMap (f : Ultrafunctor P Q) :
    BoundedLatticeHom (Ultrafunctor Q TwoPoset.{u}) (Ultrafunctor P TwoPoset.{u}) where
  toFun ψ := ψ.comp f; map_sup' _ _ := Ultrafunctor.ext fun _ ↦ rfl
  map_inf' _ _ := Ultrafunctor.ext fun _ ↦ rfl
  map_top' := Ultrafunctor.ext fun _ ↦ rfl; map_bot' := Ultrafunctor.ext fun _ ↦ rfl
theorem omegaUltMap_def (f : Ultrafunctor P Q) (ψ) : omegaUltMap f ψ = ψ.comp f := by rfl
@[simp, grind =] theorem omegaUltMap_apply (f : Ultrafunctor P Q) (ψ : Ultrafunctor Q TwoPoset.{u})
    (p : P) : omegaUltMap f ψ p = ψ (f p) := by rfl
@[simp, grind =] theorem omegaUltMap_id : omegaUltMap (.id P) = .id _ :=
  BoundedLatticeHom.ext fun _ ↦ Ultrafunctor.ext fun _ ↦ rfl
@[simp, grind =] theorem omegaUltMap_comp (g : Ultrafunctor Q R) (f : Ultrafunctor P Q) :
    omegaUltMap (g.comp f) = (omegaUltMap f).comp (omegaUltMap g) :=
  BoundedLatticeHom.ext fun _ ↦ Ultrafunctor.ext fun _ ↦ rfl
end OmegaUltMap
/-- Functor $\Omega_u : \mathbf{UltPos} \to \mathbf{DL}^{\mathrm{op}}$. -/
@[expose] noncomputable def omegaUltFunctor : UltPos.{u} ⥤ BddDistLat.{u}ᵒᵖ where
  obj P := op (BddDistLat.of (Ultrafunctor P TwoPoset.{u}))
  map f := (BddDistLat.ofHom (omegaUltMap f.hom)).op
  map_id _ := Quiver.Hom.unop_inj (BddDistLat.hom_ext omegaUltMap_id)
  map_comp f g := Quiver.Hom.unop_inj (BddDistLat.hom_ext (omegaUltMap_comp g.hom f.hom))
@[simp, grind =] theorem omegaUltFunctor_obj (P : UltPos.{u}) :
    omegaUltFunctor.obj P = op (BddDistLat.of (Ultrafunctor P TwoPoset.{u})) := by rfl
@[grind =] theorem omegaUltFunctor_map_unop_apply {P Q : UltPos.{u}} (f : P ⟶ Q)
    (ψ : Ultrafunctor Q TwoPoset.{u}) : (omegaUltFunctor.map f).unop ψ = ψ.comp f.hom := by rfl
/-- Predicate stating that `P` lies in the essential image of `modFunctor`. -/
def InEssImageMod (P : Type u) [PartialOrder P] [Ultraposet P] : Prop :=
  ∃ D, Nonempty (modFunctor.obj (op D) ≅ UltPos.of P)
theorem inEssImageMod_def (P : Type u) [PartialOrder P] [Ultraposet P] :
    InEssImageMod P = ∃ D, Nonempty (modFunctor.obj (op D) ≅ UltPos.of P) := by rfl
section InEssImageModAPI
variable {P Q : Type u} [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q]
@[simp, grind =] theorem inEssImageMod_iff :
    InEssImageMod P ↔ ∃ D, Nonempty (modFunctor.obj (op D) ≅ UltPos.of P) := by rfl
theorem inEssImageMod_mod (D : Type u) [DistribLattice D] [BoundedOrder D] :
    InEssImageMod (BoundedLatticeHom D TwoPoset.{u}) := ⟨BddDistLat.of D, ⟨Iso.refl _⟩⟩
theorem UltraposetIso.inEssImageMod_iff (e : UltraposetIso P Q) :
    InEssImageMod P ↔ InEssImageMod Q :=
  ⟨fun ⟨D, ⟨i⟩⟩ ↦ ⟨D, ⟨i.trans (UltPos.isoOfUltraposetIso e)⟩⟩,
   fun ⟨D, ⟨i⟩⟩ ↦ ⟨D, ⟨i.trans (UltPos.isoOfUltraposetIso e.symm)⟩⟩⟩
theorem inEssImageMod_iff_inEssImagePt : InEssImageMod P ↔ InEssImagePt P := by
  rw [inEssImageMod_iff, inEssImagePt_iff_exists_mod]
  exact ⟨fun ⟨D, ⟨i⟩⟩ ↦ ⟨D, ⟨ultPosToUltLPos.mapIso i⟩⟩,
    fun ⟨D, ⟨i⟩⟩ ↦ ⟨D, ⟨UltPos.isoOfUltraposetIso (UltLPos.ultraposetIsoOfIso i)⟩⟩⟩
end InEssImageModAPI
/-- Full subcategory $\mathbf{CUltPos}$ of `UltPos` on the essential image of `modFunctor`. -/
structure CUltPos : Type (u + 1) where
  /-- Construct an object of `CUltPos` from an ultraposet in the essential image of `modFunctor`. -/
  of ::
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Partial order on `carrier`. -/
  [toPartialOrder : PartialOrder carrier]
  /-- Ultraposet structure on `carrier`. -/
  [toUltraposet : Ultraposet carrier]
  /-- Witness that `carrier` lies in the essential image of `modFunctor`. -/
  inEssImageMod' : InEssImageMod carrier
namespace CUltPos
instance instCoeSort : CoeSort CUltPos.{u} (Type u) := ⟨CUltPos.carrier⟩
attribute [coe] CUltPos.carrier
instance instPartialOrder (P : CUltPos.{u}) : PartialOrder P := P.toPartialOrder
instance instUltraposet (P : CUltPos.{u}) : Ultraposet P := P.toUltraposet
theorem inEssImageMod (P : CUltPos.{u}) : InEssImageMod P := P.inEssImageMod'
noncomputable instance instInhabited : Inhabited CUltPos.{u} := ⟨.of _ (inEssImageMod_mod PUnit)⟩
/-- Morphisms in `CUltPos.{u}`: bundled strict ultrafunctors `Ultrafunctor P Q`. -/
@[ext] structure Hom (P Q : CUltPos.{u}) : Type u where
  /-- Underlying `Ultrafunctor P Q`. -/
  hom : Ultrafunctor P Q
instance instCategory : Category CUltPos.{u} where
  Hom := Hom; id P := ⟨Ultrafunctor.id P⟩; comp f g := ⟨g.hom.comp f.hom⟩
instance Hom.instFunLike (P Q : CUltPos.{u}) : FunLike (P ⟶ Q) P Q where
  coe f := f.hom; coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)
instance Hom.instOrderHomClass (P Q : CUltPos.{u}) : OrderHomClass (P ⟶ Q) P Q :=
  ⟨fun f _ _ h ↦ f.hom.monotone h⟩
instance Hom.instPartialOrder (P Q : CUltPos.{u}) : PartialOrder (P ⟶ Q) :=
  PartialOrder.lift DFunLike.coe DFunLike.coe_injective
/-- Full-and-faithful forgetful functor embedding `CUltPos.{u}` into `UltPos.{u}`. -/
@[expose] def toUltPos : CUltPos.{u} ⥤ UltPos.{u} where obj P := UltPos.of P; map f := ⟨f.hom⟩
/-- Bundled full-faithfulness witness for `CUltPos.toUltPos`. -/
def fullyFaithfulToUltPos : toUltPos.{u}.FullyFaithful where preimage g := ⟨g.hom⟩
instance instFullToUltPos : toUltPos.{u}.Full := fullyFaithfulToUltPos.full
instance instFaithfulToUltPos : toUltPos.{u}.Faithful := fullyFaithfulToUltPos.faithful
section Morphisms
variable {P Q R : CUltPos.{u}}
@[ext] theorem ext {f g : P ⟶ Q} (h : ∀ x : P, f x = g x) : f = g := DFunLike.ext f g h
@[simp, grind =] lemma id_apply (P : CUltPos.{u}) (x : P) : (𝟙 P : P ⟶ P) x = x := by rfl
@[simp, grind =] lemma comp_apply (f : P ⟶ Q) (g : Q ⟶ R) (x : P) : (f ≫ g) x = g (f x) := by rfl
/-- Construct an isomorphism in `CUltPos.{u}` from an `UltraposetIso`. -/
def isoOfUltraposetIso (e : UltraposetIso P Q) : P ≅ Q :=
  { hom := ⟨e.toUltrafunctor⟩, inv := ⟨e.symm.toUltrafunctor⟩
    hom_inv_id := DFunLike.ext _ _ e.symm_apply_apply
    inv_hom_id := DFunLike.ext _ _ e.apply_symm_apply }
@[simp, grind =] lemma toUltPos_obj (P : CUltPos.{u}) : toUltPos.obj P = UltPos.of P := by rfl
@[grind =] lemma toUltPos_map_apply (f : P ⟶ Q) (x : P) : toUltPos.map f x = f x := by rfl
/-- Every isomorphism in `CUltPos.{u}` is an `UltraposetIso`. -/
def ultraposetIsoOfIso (i : P ≅ Q) : UltraposetIso P Q :=
  UltLPos.ultraposetIsoOfIso (ultPosToUltLPos.mapIso (toUltPos.mapIso i))
end Morphisms
end CUltPos
/-- Corestriction $\mathrm{Mod} : \mathbf{DL}^{\mathrm{op}} \to \mathbf{CUltPos}$. -/
@[expose] noncomputable def modToCUltPos : BddDistLat.{u}ᵒᵖ ⥤ CUltPos.{u} where
  obj D := CUltPos.of (BoundedLatticeHom D.unop TwoPoset.{u}) (inEssImageMod_mod D.unop)
  map f := ⟨modMap f.unop.hom⟩
@[simp, grind =] theorem modToCUltPos_obj (D : BddDistLat.{u}ᵒᵖ) : modToCUltPos.obj D =
    CUltPos.of (BoundedLatticeHom D.unop TwoPoset.{u}) (inEssImageMod_mod D.unop) := by rfl
@[grind =] theorem modToCUltPos_map_apply {C D : BddDistLat.{u}ᵒᵖ} (f : C ⟶ D)
    (x : BoundedLatticeHom C.unop TwoPoset.{u}) :
    modToCUltPos.map f x = x.comp f.unop.hom := by rfl
@[simp, grind =] theorem modToCUltPos_comp_toUltPos :
    modToCUltPos.{u} ⋙ CUltPos.toUltPos = modFunctor := by rfl
instance instEssSurjModToCUltPos : modToCUltPos.{u}.EssSurj where
  mem_essImage P := let ⟨D, ⟨i⟩⟩ := P.inEssImageMod
    ⟨op D, ⟨CUltPos.fullyFaithfulToUltPos.preimageIso i⟩⟩
/-- Wide faithful forgetful functor embedding `CUltPos.{u}` into `CUltLPos.{u}`. -/
@[expose] def cUltPosToCUltLPos : CUltPos.{u} ⥤ CUltLPos.{u} where
  obj P := CUltLPos.of P (inEssImageMod_iff_inEssImagePt.mp P.inEssImageMod)
  map f := ⟨f.hom.toLeftUltrafunctor⟩
@[simp, grind =] theorem cUltPosToCUltLPos_obj (P : CUltPos.{u}) : cUltPosToCUltLPos.obj P =
    CUltLPos.of P (inEssImageMod_iff_inEssImagePt.mp P.inEssImageMod) := by rfl
@[grind =] theorem cUltPosToCUltLPos_map_apply {P Q : CUltPos.{u}} (f : P ⟶ Q) (x : P) :
    cUltPosToCUltLPos.map f x = f x := by rfl
@[simp, grind =] theorem cUltPosToCUltLPos_comp_toUltLPos :
    cUltPosToCUltLPos.{u} ⋙ CUltLPos.toUltLPos = CUltPos.toUltPos ⋙ ultPosToUltLPos := by rfl
instance instFaithfulCUltPosToCUltLPos : cUltPosToCUltLPos.{u}.Faithful where
  map_injective h := CUltPos.ext fun x ↦ congrArg (fun k : cUltPosToCUltLPos.obj _ ⟶ _ ↦ k x) h
private lemma ideal_eq_biSup_principal {D : Type*} [SemilatticeSup D] [OrderBot D]
    (I : Order.Ideal D) : I = ⨆ d ∈ I, Order.Ideal.principal d :=
  le_antisymm (fun _ hd ↦ Order.Ideal.mem_of_mem_of_le Order.Ideal.mem_principal_self
      (le_biSup (fun x ↦ Order.Ideal.principal x) hd))
    (iSup₂_le fun _ hd ↦ Order.Ideal.principal_le_iff.mpr hd)
/-- Canonical frame homomorphism $\mathrm{Idl}(\Omega_u(P)) \to \Omega(P)$ sending $I$ to
$\bigvee_{\varphi \in I} \varphi$. -/
noncomputable def idealUltrafunctorToLeftFrameHom (P : Type u) [PartialOrder P] [Ultraposet P] :
    FrameHom (Order.Ideal (Ultrafunctor P TwoPoset.{u})) (LeftUltrafunctor P TwoPoset.{u}) where
  toFun I := ⨆ φ ∈ I, φ.toLeftUltrafunctor
  map_inf' I J := by
    refine le_antisymm (iSup₂_le fun _ ⟨hI, hJ⟩ ↦ le_inf
      (le_biSup (fun ψ : Ultrafunctor P TwoPoset.{u} ↦ ψ.toLeftUltrafunctor) hI)
      (le_biSup (fun ψ : Ultrafunctor P TwoPoset.{u} ↦ ψ.toLeftUltrafunctor) hJ)) ?_
    rw [iSup₂_inf_eq]; refine iSup₂_le fun φ hI ↦ ?_
    rw [inf_iSup₂_eq]; refine iSup₂_le fun ψ hJ ↦ ?_
    have heq : φ.toLeftUltrafunctor ⊓ ψ.toLeftUltrafunctor = (φ ⊓ ψ).toLeftUltrafunctor :=
      LeftUltrafunctor.ext (LeftUltrafunctor.twoPoset_inf_apply _ _)
    exact heq ▸ le_biSup (fun χ : Ultrafunctor P TwoPoset.{u} ↦ χ.toLeftUltrafunctor)
      (⟨I.lower inf_le_left hI, J.lower inf_le_right hJ⟩ : φ ⊓ ψ ∈ I ⊓ J)
  map_top' := eq_top_iff.mpr <|
    (LeftUltrafunctor.ext LeftUltrafunctor.top_apply : (⊤ : LeftUltrafunctor P TwoPoset.{u}) =
      (⊤ : Ultrafunctor P TwoPoset.{u}).toLeftUltrafunctor) ▸
      le_biSup (fun φ : Ultrafunctor P TwoPoset.{u} ↦ φ.toLeftUltrafunctor)
        (trivial : (⊤ : Ultrafunctor P TwoPoset.{u}) ∈ (⊤ : Order.Ideal _))
  map_sSup' S := by
    let r : LeftUltrafunctor P TwoPoset.{u} → Order.Ideal (Ultrafunctor P TwoPoset.{u}) := fun ψ ↦
      { carrier := {φ : Ultrafunctor P TwoPoset.{u} | φ.toLeftUltrafunctor ≤ ψ}
        lower' := fun _ _ hle hφ p ↦ (hle p).trans (hφ p), nonempty' := ⟨⊥, fun _ ↦ bot_le⟩
        directed' := fun φ₁ h₁ φ₂ h₂ ↦ ⟨φ₁ ⊔ φ₂, fun p ↦ sup_le (h₁ p) (h₂ p),
          le_sup_left, le_sup_right⟩ }
    have hgc : GaloisConnection
        (fun I : Order.Ideal (Ultrafunctor P TwoPoset.{u}) ↦ ⨆ φ ∈ I, φ.toLeftUltrafunctor) r :=
      fun _ _ ↦ ⟨fun h _ hφ ↦ (le_biSup (fun χ : Ultrafunctor _ _ ↦ χ.toLeftUltrafunctor)
        hφ).trans h, fun h ↦ iSup₂_le h⟩
    rw [hgc.l_sSup, sSup_image]
section OmegaUltRestrict
variable {P Q : Type u} [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q]
@[simp, grind =] theorem idealUltrafunctorToLeftFrameHom_apply
    (I : Order.Ideal (Ultrafunctor P TwoPoset.{u})) (p : P) :
    idealUltrafunctorToLeftFrameHom P I p = ⨆ φ ∈ I, φ p := by
  change (⨆ φ ∈ I, φ.toLeftUltrafunctor) p = ⨆ φ ∈ I, φ p
  simp only [LeftUltrafunctor.iSup_apply]; rfl
@[simp, grind =] theorem idealUltrafunctorToLeftFrameHom_principal
    (φ : Ultrafunctor P TwoPoset.{u}) :
    idealUltrafunctorToLeftFrameHom P (Order.Ideal.principal φ) = φ.toLeftUltrafunctor :=
  le_antisymm (iSup₂_le fun _ hψ ↦ Order.Ideal.mem_principal.mp hψ)
    (le_iSup₂ (f := fun (ψ : Ultrafunctor P TwoPoset.{u})
      (_ : ψ ∈ Order.Ideal.principal φ) ↦ ψ.toLeftUltrafunctor) φ Order.Ideal.mem_principal_self)
theorem idealUltrafunctorToLeftFrameHom_naturality (f : Ultrafunctor P Q) :
    (idealUltrafunctorToLeftFrameHom P).comp (idealMapFrameHom (omegaUltMap f)) =
      (omegaMap f.toLeftUltrafunctor).comp (idealUltrafunctorToLeftFrameHom Q) := by
  refine FrameHom.ext fun J ↦ ?_
  change idealUltrafunctorToLeftFrameHom P (idealMapFrameHom (omegaUltMap f) J) =
    omegaMap f.toLeftUltrafunctor (idealUltrafunctorToLeftFrameHom Q J)
  conv_lhs => rw [ideal_eq_biSup_principal J]
  conv_rhs => rw [ideal_eq_biSup_principal J]
  simp only [map_iSup₂, idealMapFrameHom_principal, idealUltrafunctorToLeftFrameHom_principal]; rfl
private noncomputable def omegaToOmegaUltIdlNatTrans :
    cUltPosToCUltLPos.{u} ⋙ omegaCUltLPosFunctor.{u} ⟶
      CUltPos.toUltPos.{u} ⋙ omegaUltFunctor.{u} ⋙ idlFunctor.{u} where
  app P := ⟨idealUltrafunctorToLeftFrameHom P⟩
  naturality _ _ f := CoherentLocale.Hom.ext (idealUltrafunctorToLeftFrameHom_naturality f.hom).symm
private instance instIsIsoOmegaToOmegaUltIdlApp (P : CUltPos.{u}) :
    IsIso (omegaToOmegaUltIdlNatTrans.app P) := by
  obtain ⟨D, ⟨i⟩⟩ := P.inEssImageMod
  let j : modToCUltPos.obj (op D) ≅ P := CUltPos.fullyFaithfulToUltPos.preimageIso i
  let e₁ := modLeftUltrafunctorTwoOrderIsoIdeal D
  let σ : BoundedLatticeHom D (Ultrafunctor (BoundedLatticeHom D TwoPoset.{u}) TwoPoset.{u}) :=
    ((modUltrafunctorTwoOrderIso D).symm : BoundedLatticeHom D _)
  let invHom : FrameHom (LeftUltrafunctor (BoundedLatticeHom D TwoPoset.{u}) TwoPoset.{u})
      (Order.Ideal (Ultrafunctor (BoundedLatticeHom D TwoPoset.{u}) TwoPoset.{u})) :=
    (idealMapFrameHom σ).comp (e₁ : FrameHom _ _)
  have hfg : (idealUltrafunctorToLeftFrameHom (BoundedLatticeHom D TwoPoset.{u})).comp invHom =
      FrameHom.id _ := FrameHom.ext fun ψ ↦ LeftUltrafunctor.ext fun x ↦ by
    change idealUltrafunctorToLeftFrameHom _ (idealMapFrameHom σ (e₁ ψ)) x = ψ x
    rw [TwoPoset.eq_iff_eq_bot_iff, idealUltrafunctorToLeftFrameHom_apply, iSup₂_eq_bot]
    conv_rhs =>
      rw [← e₁.symm_apply_apply ψ, modLeftUltrafunctorTwoOrderIsoIdeal_symm_apply_eq_bot_iff]
    change (∀ φ ∈ idealMapFrameHom σ (e₁ ψ), φ x = ⊥) ↔ ∀ ⦃d : D⦄, d ∈ e₁ ψ → x d = ⊥
    simp only [mem_idealMapFrameHom_iff]
    exact ⟨fun h d hd ↦ modUltrafunctorTwoOrderIso_symm_apply_apply D d x ▸ h (σ d) ⟨d, hd, le_rfl⟩,
      fun h φ ⟨d, hd, hle⟩ ↦ TwoPoset.le_bot_iff.mp ((hle x).trans_eq
        ((modUltrafunctorTwoOrderIso_symm_apply_apply D d x).trans (h hd)))⟩
  have hgf : invHom.comp (idealUltrafunctorToLeftFrameHom (BoundedLatticeHom D TwoPoset.{u})) =
      FrameHom.id _ := FrameHom.ext fun I ↦ by
    change invHom (idealUltrafunctorToLeftFrameHom _ I) = I
    conv_lhs => rw [ideal_eq_biSup_principal I]
    conv_rhs => rw [ideal_eq_biSup_principal I]
    rw [map_iSup₂, map_iSup₂]; refine iSup_congr fun φ ↦ iSup_congr fun _ ↦ ?_
    rw [idealUltrafunctorToLeftFrameHom_principal]
    change idealMapFrameHom σ (e₁ φ.toLeftUltrafunctor) = _
    rw [modLeftUltrafunctorTwoOrderIsoIdeal_toLeftUltrafunctor D φ, idealMapFrameHom_principal]
    exact congrArg Order.Ideal.principal ((modUltrafunctorTwoOrderIso D).symm_apply_apply φ)
  have _ : IsIso (omegaToOmegaUltIdlNatTrans.app (modToCUltPos.obj (op D))) :=
    ⟨⟨⟨invHom⟩, CoherentLocale.Hom.ext hfg, CoherentLocale.Hom.ext hgf⟩⟩
  exact IsIso.of_isIso_fac_left (omegaToOmegaUltIdlNatTrans.naturality j.hom)
end OmegaUltRestrict
/-- Natural isomorphism $\mathrm{Idl} \circ \Omega_u \cong \Omega$ on `CUltPos.{u}`. -/
noncomputable def omegaUltCompIdlIsoCoherentOmega :
    CUltPos.toUltPos.{u} ⋙ omegaUltFunctor.{u} ⋙ idlFunctor.{u} ≅
      cUltPosToCUltLPos.{u} ⋙ omegaCUltLPosFunctor.{u} :=
  have : IsIso omegaToOmegaUltIdlNatTrans.{u} := NatIso.isIso_of_isIso_app _
  (asIso omegaToOmegaUltIdlNatTrans.{u}).symm
/-- Natural isomorphism in `Locale.{u}` between $\mathrm{Idl} \circ \Omega_u$ and $\Omega$. -/
noncomputable def omegaUltCompIdlIsoOmega :
    CUltPos.toUltPos.{u} ⋙ omegaUltFunctor.{u} ⋙ idlFunctor.{u} ⋙ CoherentLocale.toLocale.{u} ≅
      cUltPosToCUltLPos.{u} ⋙ CUltLPos.toUltLPos.{u} ⋙ omegaFunctor.{u} :=
  (Functor.associator CUltPos.toUltPos (omegaUltFunctor ⋙ idlFunctor)
    CoherentLocale.toLocale).symm ≪≫
    (Functor.isoWhiskerLeft CUltPos.toUltPos
      (Functor.associator omegaUltFunctor idlFunctor CoherentLocale.toLocale).symm).symm ≪≫
    Functor.isoWhiskerRight omegaUltCompIdlIsoCoherentOmega CoherentLocale.toLocale ≪≫
    Functor.associator cUltPosToCUltLPos omegaCUltLPosFunctor CoherentLocale.toLocale

/-! ### 5. Full-Faithfulness of $\mathrm{Mod}$ and Equivalence on `CUltPos` -/
/-- Hom-poset order isomorphism
$\mathbf{UltPos}(\mathrm{Mod}(C), \mathrm{Mod}(D)) \simeq_{\mathrm{o}} \mathbf{DL}(D, C)$. -/
noncomputable def modHomOrderIsoBoundedLatticeHom (C D : Type u) [DistribLattice C] [BoundedOrder C]
    [DistribLattice D] [BoundedOrder D] :
    Ultrafunctor (BoundedLatticeHom C TwoPoset.{u}) (BoundedLatticeHom D TwoPoset.{u}) ≃o
      BoundedLatticeHom D C :=
  let toHom := fun f : Ultrafunctor (BoundedLatticeHom C _) (BoundedLatticeHom D _) ↦
    ((modUltrafunctorTwoOrderIso C : BoundedLatticeHom _ C).comp (omegaUltMap f)).comp
      ((modUltrafunctorTwoOrderIso D).symm : BoundedLatticeHom D _)
  have hleft : Function.LeftInverse modMap toHom := fun f ↦
    Ultrafunctor.ext fun x ↦ BoundedLatticeHom.ext fun d ↦ by
      change x (modUltrafunctorTwoOrderIso C
        (omegaUltMap f ((modUltrafunctorTwoOrderIso D).symm d))) = f x d
      rw [apply_modUltrafunctorTwoOrderIso, omegaUltMap_apply,
        modUltrafunctorTwoOrderIso_symm_apply_apply]
  { toFun := toHom, invFun := modMap, left_inv := hleft
    right_inv := fun σ ↦ BoundedLatticeHom.ext fun d ↦ (modUltrafunctorTwoOrderIso C).symm.injective
      <| Ultrafunctor.ext fun x ↦ by
        rw [modUltrafunctorTwoOrderIso_symm_apply_apply,
          modUltrafunctorTwoOrderIso_symm_apply_apply]
        exact congrArg (fun g : BoundedLatticeHom D TwoPoset.{u} ↦ g d)
          (congrArg (fun h ↦ h x) (hleft (modMap σ)))
    map_rel_iff' := fun {f g} ↦
      (modFunctor_map_le_iff (C := op (BddDistLat.of C)) (D := op (BddDistLat.of D))
        (f := (BddDistLat.ofHom (toHom f)).op) (g := (BddDistLat.ofHom (toHom g)).op)).symm.trans
        (by change modMap (toHom f) ≤ modMap (toHom g) ↔ f ≤ g; rw [hleft, hleft]) }
section ModFullFaithfulAPI
variable {C D : Type u} [DistribLattice C] [BoundedOrder C] [DistribLattice D] [BoundedOrder D]
@[simp, grind =] theorem modHomOrderIsoBoundedLatticeHom_symm_apply (σ : BoundedLatticeHom D C) :
    (modHomOrderIsoBoundedLatticeHom C D).symm σ = modMap σ := by rfl
theorem idealMapFrameHom_modHomOrderIsoBoundedLatticeHom
    (f : Ultrafunctor (BoundedLatticeHom C TwoPoset.{u}) (BoundedLatticeHom D TwoPoset.{u}))
    (I : Order.Ideal D) : idealMapFrameHom (modHomOrderIsoBoundedLatticeHom C D f) I =
      modLeftUltrafunctorTwoOrderIsoIdeal C
        (omegaMap f.toLeftUltrafunctor ((modLeftUltrafunctorTwoOrderIsoIdeal D).symm I)) := by
  have hf : f = modMap (modHomOrderIsoBoundedLatticeHom C D f) :=
    ((modHomOrderIsoBoundedLatticeHom C D).left_inv f).symm
  conv_rhs => rw [hf]
  rw [← idealMapFrameHom_comp_modLeftUltrafunctorTwoOrderIsoIdeal, OrderIso.apply_symm_apply]
end ModFullFaithfulAPI
/-- `modFunctor : BddDistLat.{u}ᵒᵖ ⥤ UltPos.{u}` is full and faithful. -/
noncomputable def fullyFaithfulModFunctor : modFunctor.{u}.FullyFaithful where
  preimage {C D} f := (BddDistLat.ofHom (modHomOrderIsoBoundedLatticeHom C.unop D.unop f.hom)).op
  map_preimage {C D} f :=
    UltPos.Hom.ext ((modHomOrderIsoBoundedLatticeHom C.unop D.unop).left_inv f.hom)
  preimage_map {C D} σ := Quiver.Hom.unop_inj <| BddDistLat.hom_ext <|
    (modHomOrderIsoBoundedLatticeHom C.unop D.unop).right_inv σ.unop.hom
noncomputable instance instFullModFunctor : modFunctor.{u}.Full := fullyFaithfulModFunctor.full
noncomputable instance instFaithfulModFunctor : modFunctor.{u}.Faithful :=
  fullyFaithfulModFunctor.faithful
private noncomputable def ffModToCUltPos : modToCUltPos.{u}.FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful (F := modToCUltPos.{u}) (G := CUltPos.toUltPos.{u})
    fullyFaithfulModFunctor
private noncomputable instance : modToCUltPos.{u}.Full := ffModToCUltPos.full
private noncomputable instance : modToCUltPos.{u}.Faithful := ffModToCUltPos.faithful
noncomputable instance instIsEquivalenceModToCUltPos : modToCUltPos.{u}.IsEquivalence where
/-- Categorical equivalence $\mathbf{DL}^{\mathrm{op}} \simeq \mathbf{CUltPos}$. -/
noncomputable def bddDistLatOpEquivCUltPos : BddDistLat.{u}ᵒᵖ ≌ CUltPos.{u} :=
  modToCUltPos.{u}.asEquivalence
@[simp, grind =] theorem bddDistLatOpEquivCUltPos_functor :
    bddDistLatOpEquivCUltPos.{u}.functor = modToCUltPos := by rfl
end Papers.arxiv_2304_10956
