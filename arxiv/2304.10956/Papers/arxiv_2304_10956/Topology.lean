module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lingyuan Ye, "Ultraposet, Distributive Lattice,
and Coherent Locale", arXiv:2304.10956 (v1), https://arxiv.org/abs/2304.10956v1. Original paper
copyright (c) 2023 Lingyuan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2304_10956/README.md. -/

public import Mathlib.Topology.Category.CompHaus.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Ultrafilter
public import Papers.arxiv_2304_10956.Categories
public import Papers.arxiv_2304_10956.Constructions

/-!
# Topological Structures in Ultraposets, Manes Equivalence, and `TwoPoset` Classifications

Topological structures induced by ultraposets, the categorical equivalence
$\mathbf{UltSet} \simeq \mathbf{CompHaus}$, the full-and-faithful Nachbin embedding
$\mathbf{CompOrd} \hookrightarrow \mathbf{UltPos}$, and the classification of left, right, and
strict ultrafunctors into $\mathbf{2} = \{0 < 1\}$ from Sections 2 and 3 of Lingyuan Ye,
*Ultraposet, Distributive Lattice, and Coherent Locale* (`arXiv:2304.10956v1`), proved under
standard Lean axioms.
-/

@[expose] public section

open CategoryTheory
open scoped Topology

namespace Papers.arxiv_2304_10956

universe u

/-! ### 1. Closed-Set Lattice $\mathrm{Cl}(P)$, Compactness, and Functor to `CompTopClosed` -/

section ClosedSetTopology
variable {P Q : Type u} [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q]

theorem IsUltraClosed.empty : IsUltraClosed (∅ : Set P) :=
  fun _ _ h ↦ (Ultrafilter.empty_notMem h).elim

theorem IsUltraClosed.univ : IsUltraClosed (Set.univ : Set P) := fun _ _ _ ↦ Set.mem_univ _

theorem IsUltraClosed.inter {K L : Set P} (hK : IsUltraClosed K) (hL : IsUltraClosed L) :
    IsUltraClosed (K ∩ L) := fun f μ h ↦
  ⟨hK f μ (Filter.mem_of_superset h (Set.preimage_mono Set.inter_subset_left)),
    hL f μ (Filter.mem_of_superset h (Set.preimage_mono Set.inter_subset_right))⟩

theorem IsUltraClosed.union {K L : Set P} (hK : IsUltraClosed K) (hL : IsUltraClosed L) :
    IsUltraClosed (K ∪ L) := by
  intro S f μ h; by_cases hKμ : f ⁻¹' K ∈ μ
  · exact Or.inl (hK f μ hKμ)
  · exact Or.inr (hL f μ (Filter.mem_of_superset
      (Filter.inter_mem h (Ultrafilter.compl_mem_iff_notMem.mpr hKμ))
      fun _ ⟨hsKL, hsK⟩ ↦ hsKL.resolve_left hsK))

theorem IsUltraClosed.sInter {𝒮 : Set (Set P)} (h𝒮 : ∀ K ∈ 𝒮, IsUltraClosed K) :
    IsUltraClosed (⋂₀ 𝒮) := fun f μ h _ hK ↦
  h𝒮 _ hK f μ (Filter.mem_of_superset h (Set.preimage_mono (Set.sInter_subset_of_mem hK)))

theorem IsUltraClosed.iInter {ι : Sort*} {K : ι → Set P} (hK : ∀ i, IsUltraClosed (K i)) :
    IsUltraClosed (⋂ i, K i) := fun f μ h ↦ Set.mem_iInter.mpr fun i ↦
  hK i f μ (Filter.mem_of_superset h (Set.preimage_mono (Set.iInter_subset K i)))

theorem IsUltraClosed.biInter {ι : Type*} {s : Set ι} {K : ι → Set P}
    (hK : ∀ i ∈ s, IsUltraClosed (K i)) : IsUltraClosed (⋂ i ∈ s, K i) :=
  IsUltraClosed.iInter fun i ↦ IsUltraClosed.iInter fun hi ↦ hK i hi

namespace UltraClosedSet
/-- Arbitrary infimum `⋂ K ∈ S, K` in `UltraClosedSet P`. -/
instance instInfSet : InfSet (UltraClosedSet P) :=
  ⟨fun S ↦ ⟨⋂ K ∈ S, (K : Set P), IsUltraClosed.biInter fun K _ ↦ K.isUltraClosed⟩⟩
/-- Complete lattice structure on $\mathrm{Cl}(P)$ (`UltraClosedSet P`) ordered by inclusion. -/
noncomputable instance instCompleteLattice : CompleteLattice (UltraClosedSet P) where
  sup K L := ⟨K ∪ L, IsUltraClosed.union K.isUltraClosed L.isUltraClosed⟩
  le_sup_left _ _ := Set.subset_union_left; le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf K L := ⟨K ∩ L, IsUltraClosed.inter K.isUltraClosed L.isUltraClosed⟩
  inf_le_left _ _ := Set.inter_subset_left; inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  top := ⟨Set.univ, IsUltraClosed.univ⟩; le_top _ _ _ := Set.mem_univ _
  bot := ⟨∅, IsUltraClosed.empty⟩; bot_le _ _ := False.elim
  __ := completeLatticeOfInf (UltraClosedSet P) fun _ ↦
    ⟨fun K hK _ hx ↦ Set.mem_iInter₂.mp hx K hK,
      fun _ hL _ hx ↦ Set.mem_iInter₂.mpr fun _ hK ↦ hL hK hx⟩
@[simp, grind =] theorem coe_bot : ((⊥ : UltraClosedSet P) : Set P) = ∅ := rfl
@[simp, grind =] theorem coe_top : ((⊤ : UltraClosedSet P) : Set P) = Set.univ := rfl
@[simp, grind =] theorem coe_inf (K L : UltraClosedSet P) :
    ((K ⊓ L : UltraClosedSet P) : Set P) = (K : Set P) ∩ L := rfl
@[simp, grind =] theorem coe_sup (K L : UltraClosedSet P) :
    ((K ⊔ L : UltraClosedSet P) : Set P) = (K : Set P) ∪ L := rfl
@[simp, grind =] theorem coe_sInf (S : Set (UltraClosedSet P)) :
    ((sInf S : UltraClosedSet P) : Set P) = ⋂ K ∈ S, (K : Set P) := rfl
@[simp, grind =] theorem coe_iInf {ι : Sort*} (K : ι → UltraClosedSet P) :
    ((⨅ i, K i : UltraClosedSet P) : Set P) = ⋂ i, (K i : Set P) := by
  rw [iInf, coe_sInf, Set.biInter_range]
end UltraClosedSet
end ClosedSetTopology

/-- Type wrapper equipping an ultraposet `P` with the closed-set topology $\mathrm{Cl}(P)$. -/
@[ext] structure UltraClTop (P : Type u) : Type u where
  /-- Wrap a point of `P` in `UltraClTop P`. -/
  ofVal ::
  /-- Underlying point in `P`. -/
  val : P

namespace UltraClTop
/-- Canonical equivalence between `UltraClTop P` and `P`. -/
def equiv (P : Type u) : UltraClTop P ≃ P := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem equiv_apply {P : Type u} (x : UltraClTop P) : equiv P x = x.val := rfl
@[simp, grind =] theorem equiv_symm_apply {P : Type u} (p : P) : (equiv P).symm p = ofVal p := rfl
@[simp] theorem val_ofVal {P : Type u} (p : P) : (ofVal p).val = p := rfl
@[simp, grind =] theorem ofVal_val {P : Type u} (x : UltraClTop P) : ofVal x.val = x := rfl
theorem ofVal_injective {P : Type u} : Function.Injective (ofVal : P → UltraClTop P) :=
  (equiv P).symm.injective
theorem val_image_eq_preimage {P : Type u} (s : Set (UltraClTop P)) : val '' s = ofVal ⁻¹' s :=
  (equiv P).image_eq_preimage_symm s
theorem ofVal_image_eq_preimage {P : Type u} (s : Set P) : ofVal '' s = val ⁻¹' s :=
  (equiv P).symm.image_eq_preimage_symm s

section Topology
variable {P : Type u} [PartialOrder P] [Ultraposet P]
/-- Closed-set topology $\mathrm{Cl}(P)$ on `UltraClTop P`. -/
instance instTopologicalSpace : TopologicalSpace (UltraClTop P) where
  IsOpen U := IsUltraClosed (ofVal ⁻¹' Uᶜ)
  isOpen_univ := by simp
  isOpen_inter U V hU hV := by
    rw [Set.compl_inter, Set.preimage_union]; exact IsUltraClosed.union hU hV
  isOpen_sUnion S hS := by
    rw [Set.compl_sUnion, Set.preimage_sInter, Set.biInter_image]
    exact IsUltraClosed.biInter fun U hU ↦ hS U hU
theorem isOpen_iff_preimage {U : Set (UltraClTop P)} : IsOpen U ↔ IsUltraClosed (ofVal ⁻¹' Uᶜ) :=
  ⟨fun h ↦ h, fun h ↦ h⟩
theorem isOpen_iff {U : Set (UltraClTop P)} : IsOpen U ↔ IsUltraClosed (val '' Uᶜ) := by
  rw [val_image_eq_preimage]; exact isOpen_iff_preimage
theorem isClosed_iff {K : Set (UltraClTop P)} : IsClosed K ↔ IsUltraClosed (val '' K) := by
  rw [← isOpen_compl_iff, isOpen_iff, compl_compl]
theorem isClosed_iff_preimage {K : Set (UltraClTop P)} :
    IsClosed K ↔ IsUltraClosed (ofVal ⁻¹' K) := by rw [isClosed_iff, val_image_eq_preimage]
@[simp, grind =] theorem isClosed_ofVal_image_iff {K : Set P} :
    IsClosed (ofVal '' K) ↔ IsUltraClosed K := by
  rw [isClosed_iff_preimage, Set.preimage_image_eq _ ofVal_injective]
@[simp, grind =] theorem isClosed_val_preimage_iff {K : Set P} :
    IsClosed (val ⁻¹' K) ↔ IsUltraClosed K := by
  rw [← ofVal_image_eq_preimage, isClosed_ofVal_image_iff]
/-- Every ultraposet `P` equipped with its closed-set topology `UltraClTop P` is compact. -/
instance instCompactSpace : CompactSpace (UltraClTop P) := by
  refine ⟨isCompact_iff_finite_subfamily_closed.mpr fun Z hZ hDisj ↦ ?_⟩; by_contra hAll
  have hFIP : ∀ t : Finset _, (⋂ i ∈ t, ofVal ⁻¹' Z i).Nonempty := fun t ↦ by
    have ht : (⋂ i ∈ t, Z i).Nonempty := Set.nonempty_iff_ne_empty.mpr fun htEmpty ↦
      hAll ⟨t, by rw [htEmpty]; exact disjoint_bot_right⟩
    obtain ⟨x, hx⟩ := ht
    exact ⟨x.val, Set.mem_iInter₂.mpr fun i hi ↦ Set.mem_iInter₂.mp hx i hi⟩
  obtain ⟨μ, hμ⟩ := exists_ultrafilter_of_finite_iInter_nonempty hFIP
  exact Set.disjoint_left.mp hDisj (Set.mem_univ (ofVal (Ultraposet.ultraprod id μ)))
    (Set.mem_iInter.mpr fun i ↦ (isClosed_iff_preimage.mp (hZ i)) id μ (hμ i))
end Topology
end UltraClTop

section UltrafunctorClosedContinuous
variable {P Q : Type u} [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q]
theorem Ultrafunctor.isUltraClosed_preimage (φ : Ultrafunctor P Q) {L : Set Q}
    (hL : IsUltraClosed L) : IsUltraClosed (φ ⁻¹' L) := by
  intro S f μ hf; change φ (Ultraposet.ultraprod f μ) ∈ L
  rw [φ.map_ultraprod]; exact hL (φ ∘ f) μ hf
theorem Ultrafunctor.isUltraClosed_image (φ : Ultrafunctor P Q) {K : Set P}
    (hK : IsUltraClosed K) : IsUltraClosed (φ '' K) := by
  rw [isUltraClosed_iff_forall_mem]; intro S f hf μ
  let g : S → P := fun s ↦ (hf s).choose
  refine ⟨Ultraposet.ultraprod g μ,
    isUltraClosed_iff_forall_mem.mp hK g (fun s ↦ (hf s).choose_spec.1) μ, ?_⟩
  rw [φ.map_ultraprod, show φ ∘ g = f from funext fun s ↦ (hf s).choose_spec.2]
/-- Every strict ultrafunctor induces a continuous map `UltraClTop P → UltraClTop Q`. -/
theorem Ultrafunctor.continuous_ultraClTop (φ : Ultrafunctor P Q) :
    Continuous (fun x : UltraClTop P ↦ UltraClTop.ofVal (φ x.val)) :=
  continuous_iff_isClosed.mpr fun _ hL ↦ UltraClTop.isClosed_iff_preimage.mpr
    (φ.isUltraClosed_preimage (UltraClTop.isClosed_iff_preimage.mp hL))
/-- Every strict ultrafunctor induces a closed map `UltraClTop P → UltraClTop Q`. -/
theorem Ultrafunctor.isClosedMap_ultraClTop (φ : Ultrafunctor P Q) :
    IsClosedMap (fun x : UltraClTop P ↦ UltraClTop.ofVal (φ x.val)) := by
  intro K hK; rw [UltraClTop.isClosed_iff_preimage] at hK ⊢
  have himg : UltraClTop.ofVal ⁻¹' ((fun x : UltraClTop P ↦ UltraClTop.ofVal (φ x.val)) '' K) =
      φ '' (UltraClTop.ofVal ⁻¹' K) := by
    ext q; simp only [Set.mem_preimage, Set.mem_image, UltraClTop.ofVal.injEq]
    exact ⟨fun ⟨x, hx, hq⟩ ↦ ⟨x.val, hx, hq⟩, fun ⟨p, hp, hq⟩ ↦ ⟨UltraClTop.ofVal p, hp, hq⟩⟩
  rw [himg]; exact (φ.isUltraClosed_image hK : IsUltraClosed _)
/-- Functor $\mathrm{Cl}(-) : \mathbf{UltPos} \to \mathbf{CTop}_c$. -/
def ultraClFunctor : UltPos.{u} ⥤ CompTopClosed.{u} where
  obj X := CompTopClosed.of (UltraClTop X)
  map f := CompTopClosed.ofHom ⟨_, f.hom.continuous_ultraClTop⟩ f.hom.isClosedMap_ultraClTop
@[simp, grind =] theorem ultraClFunctor_obj (X : UltPos.{u}) :
    ultraClFunctor.obj X = CompTopClosed.of (UltraClTop X) := rfl
/-- Pointwise evaluation of `ultraClFunctor` on a morphism. -/
@[grind =] theorem ultraClFunctor_map_apply {X Y : UltPos.{u}} (f : X ⟶ Y)
    (x : UltraClTop X) : ultraClFunctor.map f x = UltraClTop.ofVal (f x.val) := rfl
end UltrafunctorClosedContinuous

/-! ### 2. Manes–Lurie Equivalence and Nachbin Embedding -/

namespace UltraClTop
variable {P : Type u} [PartialOrder P] [Ultraposet P]
private lemma isUltraClosed_ultraprod_locus_of_isUltraset (hP : IsUltraset P) (A : Set P) :
    IsUltraClosed {x : P | ∃ μ : Ultrafilter P, A ∈ μ ∧ Ultraposet.ultraprod id μ = x} := by
  rw [isUltraClosed_iff_forall_mem]; intro S f hf ν
  let μf : S → Ultrafilter P := fun s ↦ (hf s).choose
  refine ⟨kleisliPair μf ν,
    mem_kleisliPair_iff.mpr (Filter.univ_mem' fun s ↦ (hf s).choose_spec.1), ?_⟩
  rw [Ultraposet.ultraprod_kleisliPair_eq hP id μf ν]
  congr 1; exact funext fun s ↦ (hf s).choose_spec.2
/-- Closure of `ofVal '' A` in `UltraClTop P` on an ultraset `P`. -/
theorem closure_ofVal_image_of_isUltraset (hP : IsUltraset P) (A : Set P) :
    closure (ofVal '' A) =
      ofVal '' {x : P | ∃ μ : Ultrafilter P, A ∈ μ ∧ Ultraposet.ultraprod id μ = x} := by
  refine Set.Subset.antisymm
    (closure_minimal (Set.image_mono fun x hx ↦ ⟨pure x, hx, Ultraposet.ultraprod_pure id x⟩)
      (isClosed_ofVal_image_iff.mpr (isUltraClosed_ultraprod_locus_of_isUltraset hP A))) ?_
  rintro _ ⟨x, ⟨μ, hAμ, rfl⟩, rfl⟩
  exact (isClosed_iff_preimage.mp isClosed_closure) id μ
    (Filter.mem_of_superset hAμ fun a ha ↦ subset_closure (Set.mem_image_of_mem ofVal ha))
/-- Ultrafilter convergence in `UltraClTop P` on an ultraset `P` equals `ultraprod`. -/
theorem le_nhds_iff_of_isUltraset (hP : IsUltraset P) {μ : Ultrafilter (UltraClTop P)}
    {x : UltraClTop P} :
    (μ : Filter (UltraClTop P)) ≤ 𝓝 x ↔ x.val = Ultraposet.ultraprod val μ := by
  refine ⟨fun hμ ↦ ?_, fun hx V hV ↦ ?_⟩
  · let μP : Ultrafilter P := μ.map val
    let I : Type u := {A : Set P // A ∈ μP}
    have hex : ∀ i : I, ∃ ν : Ultrafilter P, i.1 ∈ ν ∧ Ultraposet.ultraprod id ν = x.val := by
      intro i
      have hxcl : x ∈ closure (ofVal '' i.1) := by
        by_contra hxnot
        have himg : ofVal '' i.1 ∈ μ := by
          rw [ofVal_image_eq_preimage]; exact Ultrafilter.mem_map.mp i.2
        exact Ultrafilter.compl_notMem_iff.mpr himg (Filter.mem_of_superset
          (hμ (isClosed_closure.isOpen_compl.mem_nhds hxnot))
          (Set.compl_subset_compl.mpr subset_closure))
      rw [closure_ofVal_image_of_isUltraset hP i.1] at hxcl
      rcases hxcl with ⟨y, ⟨ν, hiν, hy⟩, hxy⟩; exact ⟨ν, hiν, hy.trans (congrArg val hxy)⟩
    let ν : I → Ultrafilter P := fun i ↦ (hex i).choose
    obtain ⟨θ, hθ⟩ := exists_ultrafilter_of_finite_iInter_nonempty
      (K := fun i : I ↦ {j : I | j.1 ⊆ i.1}) fun t ↦
        ⟨⟨⋂ i ∈ t, i.1, (Filter.biInter_finset_mem t).mpr fun i _ ↦ i.2⟩,
          Set.mem_iInter₂.mpr fun _ hi ↦ Set.biInter_subset_of_mem hi⟩
    let lam : Ultrafilter P := kleisliPair ν θ
    have hsub : ∀ A : Set P, A ∈ μP → A ∈ lam := fun A hA ↦
      mem_kleisliPair_iff.mpr <| Filter.mem_of_superset (hθ ⟨A, hA⟩) fun j hj ↦
        Filter.mem_of_superset (hex j).choose_spec.1 hj
    have hlamEq : lam = μP := Ultrafilter.ext fun A ↦
      ⟨fun hA ↦ by_contra fun hnot ↦ Ultrafilter.compl_notMem_iff.mpr hA
        (hsub Aᶜ (Ultrafilter.compl_mem_iff_notMem.mpr hnot)), fun hA ↦ hsub A hA⟩
    calc
      x.val = Ultraposet.ultraprod (Function.const I x.val) θ :=
        hP (Ultraposet.le_ultraprod_const x.val θ)
      _ = Ultraposet.ultraprod (fun i : I ↦ Ultraposet.ultraprod id (ν i)) θ := by
        congr 1; exact (funext fun i ↦ (hex i).choose_spec.2).symm
      _ = Ultraposet.ultraprod id lam := (Ultraposet.ultraprod_kleisliPair_eq hP id ν θ).symm
      _ = Ultraposet.ultraprod id μP := by rw [hlamEq]
      _ = Ultraposet.ultraprod val μ := Ultraposet.ultraprod_map_eq hP id val μ
  · obtain ⟨U, hUV, hUopen, hxU⟩ := mem_nhds_iff.mp hV
    refine Filter.mem_of_superset ?_ hUV; by_contra hUnot
    have hUc : val ⁻¹' (ofVal ⁻¹' Uᶜ) ∈ μ := by
      rw [show val ⁻¹' (ofVal ⁻¹' Uᶜ) = Uᶜ by ext; simp]
      exact Ultrafilter.compl_mem_iff_notMem.mpr hUnot
    have hmem := (isOpen_iff_preimage.mp hUopen) val μ hUc
    rw [← hx, Set.mem_preimage, ofVal_val] at hmem; exact hmem hxU
/-- For any ultraset `P`, the closed-set topology `UltraClTop P` is Hausdorff (`T2Space`). -/
theorem t2Space_of_isUltraset (hP : IsUltraset P) : T2Space (UltraClTop P) :=
  t2_iff_ultrafilter.mpr fun {_ _} _ hx hy ↦ UltraClTop.ext <|
    ((le_nhds_iff_of_isUltraset hP).mp hx).trans ((le_nhds_iff_of_isUltraset hP).mp hy).symm
/-- On an ultraset `P`, `Ultrafilter.extend` into `UltraClTop P` agrees with `ultraprod`. -/
theorem ultrafilter_extend_eq_of_isUltraset (hP : IsUltraset P) {S : Type u} (f : S → P)
    (μ : Ultrafilter S) :
    Ultrafilter.extend (ofVal ∘ f) μ = ofVal (Ultraposet.ultraprod f μ) := by
  let _ : T2Space (UltraClTop P) := t2Space_of_isUltraset hP
  rw [ultrafilter_extend_eq_iff, le_nhds_iff_of_isUltraset hP, val_ofVal,
    Ultraposet.ultraprod_map_eq hP val (ofVal ∘ f) μ]; rfl
end UltraClTop

/-- Every object of `UltSet` has a Hausdorff closed-set topology `UltraClTop X`. -/
instance UltSet.instT2SpaceUltraClTop (X : UltSet.{u}) : T2Space (UltraClTop X) :=
  UltraClTop.t2Space_of_isUltraset X.isUltraset

namespace CompactHausUltra
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
/-- In `CompactHausUltra X`, ultra-closed subsets coincide with closed subsets of `X`. -/
theorem isUltraClosed_iff_isClosed {K : Set (CompactHausUltra X)} :
    IsUltraClosed K ↔ IsClosed (ofVal ⁻¹' K) := by
  refine ⟨fun hK ↦ isClosed_iff_ultrafilter.mpr fun x μ hμ hxμ ↦ ?_, fun hK S f μ hf ↦
    isClosed_iff_ultrafilter.mp hK (Ultrafilter.extend (val ∘ f) μ) (μ.map (val ∘ f))
      (ultrafilter_extend_eq_iff.mp rfl) hf⟩
  have hprod : Ultraposet.ultraprod ofVal μ ∈ K := hK ofVal μ hxμ
  have hext : Ultrafilter.extend (val ∘ ofVal) μ = x := by
    rw [ultrafilter_extend_eq_iff, show μ.map (val ∘ ofVal) = μ by ext; rfl]; exact hμ
  rwa [CompactHausUltra.ext ((val_ultraprod ofVal μ).trans hext)] at hprod
variable (X) in
/-- Homeomorphism `UltraClTop (CompactHausUltra X) ≃ₜ X` recovering the topology of `X`. -/
def ultraClTopHomeo : UltraClTop (CompactHausUltra X) ≃ₜ X where
  toEquiv := (UltraClTop.equiv (CompactHausUltra X)).trans (equiv X)
  continuous_toFun := continuous_iff_isClosed.mpr fun K hK ↦
    UltraClTop.isClosed_iff_preimage.mpr ((isUltraClosed_iff_isClosed (K := val ⁻¹' K)).mpr hK)
  continuous_invFun := continuous_iff_isClosed.mpr fun _ hK ↦
    isUltraClosed_iff_isClosed.mp (UltraClTop.isClosed_iff_preimage.mp hK)
@[simp, grind =] theorem ultraClTopHomeo_apply (x : UltraClTop (CompactHausUltra X)) :
    ultraClTopHomeo X x = x.val.val := rfl
@[simp, grind =] theorem ultraClTopHomeo_symm_apply (x : X) :
    (ultraClTopHomeo X).symm x = UltraClTop.ofVal (ofVal x) := rfl
/-- Any continuous map between compact Hausdorff spaces induces a strict ultrafunctor. -/
noncomputable def mapUltrafunctor {Y : Type u} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (g : C(X, Y)) : Ultrafunctor (CompactHausUltra X) (CompactHausUltra Y) where
  toFun x := ofVal (g x.val)
  monotone' _ _ h := by subst h; rfl
  map_ultraprod' f μ := CompactHausUltra.ext <| (ultrafilter_extend_eq_iff.mpr
    (g.continuous.continuousAt.tendsto.comp (ultrafilter_extend_eq_iff.mp rfl))).symm
@[simp, grind =] theorem mapUltrafunctor_apply {Y : Type u} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] (g : C(X, Y)) (x : CompactHausUltra X) :
    mapUltrafunctor g x = ofVal (g x.val) := rfl
end CompactHausUltra

/-- Functor $\mathrm{Cl}(-) : \mathbf{UltSet} \to \mathbf{CompHaus}$. -/
def ultSetToCompHaus : UltSet.{u} ⥤ CompHaus.{u} where
  obj X := CompHaus.of (UltraClTop X)
  map f := CompHausLike.ofHom _ ⟨fun x ↦ UltraClTop.ofVal (f x.val), f.hom.continuous_ultraClTop⟩
@[simp, grind =] theorem ultSetToCompHaus_obj (X : UltSet.{u}) :
    ultSetToCompHaus.obj X = CompHaus.of (UltraClTop X) := rfl
/-- Pointwise evaluation of `ultSetToCompHaus` on a morphism. -/
@[grind =] theorem ultSetToCompHaus_map_apply {X Y : UltSet.{u}} (f : X ⟶ Y)
    (x : UltraClTop X) : ultSetToCompHaus.map f x = UltraClTop.ofVal (f x.val) := rfl

/-- Functor $\mathbf{CompHaus} \to \mathbf{UltSet}$ via ultrafilter convergence. -/
noncomputable def compHausToUltSet : CompHaus.{u} ⥤ UltSet.{u} where
  obj Y := CompactHausUltra.toUltSet Y
  map g := ⟨CompactHausUltra.mapUltrafunctor g.hom.hom⟩
@[simp, grind =] theorem compHausToUltSet_obj (Y : CompHaus.{u}) :
    compHausToUltSet.obj Y = CompactHausUltra.toUltSet Y := rfl
/-- Pointwise evaluation of `compHausToUltSet` on a morphism. -/
@[grind =] theorem compHausToUltSet_map_apply {X Y : CompHaus.{u}} (g : X ⟶ Y)
    (x : CompactHausUltra X) : compHausToUltSet.map g x = CompactHausUltra.ofVal (g x.val) := rfl

/-- Canonical ultraposet isomorphism `X ≃ CompactHausUltra (UltraClTop X)` for an ultraset `X`. -/
noncomputable def UltSet.unitUltraposetIso (X : UltSet.{u}) :
    UltraposetIso X (CompactHausUltra (UltraClTop X)) where
  toOrderIso :=
    { toEquiv := (UltraClTop.equiv X).symm.trans (CompactHausUltra.equiv (UltraClTop X)).symm
      map_rel_iff' := by simp [le_iff_eq_of_isUltraset X.isUltraset, UltraClTop.ext_iff] }
  map_ultraprod' f μ := CompactHausUltra.ext
    (UltraClTop.ultrafilter_extend_eq_of_isUltraset X.isUltraset f μ).symm

/-- Categorical equivalence $\mathbf{UltSet} \simeq \mathbf{CompHaus}$. -/
noncomputable def ultSetEquivCompHaus : UltSet.{u} ≌ CompHaus.{u} :=
  CategoryTheory.Equivalence.mk ultSetToCompHaus compHausToUltSet
    (NatIso.ofComponents (fun X ↦
      { hom := ⟨(UltSet.unitUltraposetIso X).toUltrafunctor⟩
        inv := ⟨(UltSet.unitUltraposetIso X).symm.toUltrafunctor⟩
        hom_inv_id := by ext x; exact (UltSet.unitUltraposetIso X).symm_apply_apply x
        inv_hom_id := by ext y; exact (UltSet.unitUltraposetIso X).apply_symm_apply y })
      fun _ ↦ by ext; rfl)
    (NatIso.ofComponents (fun Y ↦ CompHausLike.isoOfHomeo (CompactHausUltra.ultraClTopHomeo Y))
      fun _ ↦ by ext; rfl)
@[simp, grind =] theorem ultSetEquivCompHaus_functor :
    ultSetEquivCompHaus.{u}.functor = ultSetToCompHaus := rfl
@[simp, grind =] theorem ultSetEquivCompHaus_inverse :
    ultSetEquivCompHaus.{u}.inverse = compHausToUltSet := rfl

/-- Strict ultrafunctors between compact ordered spaces coincide with continuous monotone maps. -/
theorem CompactOrdUltra.isUltrafunctor_iff {X Y : Type u} [TopologicalSpace X] [PartialOrder X]
    [CompactSpace X] [T2Space X] [OrderClosedTopology X] [TopologicalSpace Y] [PartialOrder Y]
    [CompactSpace Y] [T2Space Y] [OrderClosedTopology Y] {φ : X → Y} :
    IsUltrafunctor (CompactOrdUltra.ofVal ∘ φ ∘ CompactOrdUltra.val) ↔
      Continuous φ ∧ Monotone φ := by
  refine ⟨fun ⟨hmono, hprod⟩ ↦ ⟨continuous_iff_ultrafilter.mpr fun x μ hμ ↦ ?_,
    fun _ _ hxy ↦ hmono hxy⟩, fun ⟨hcont, hmono⟩ ↦ ⟨fun _ _ hxy ↦ hmono hxy, fun _ _ ↦
      CompactOrdUltra.ext (ultrafilter_extend_eq_iff.mpr
        (hcont.continuousAt.tendsto.comp (ultrafilter_extend_eq_iff.mp rfl))).symm⟩⟩
  have hx : Ultrafilter.extend id μ = x := by
    rw [ultrafilter_extend_eq_iff, show μ.map id = μ by ext; rfl]; exact hμ
  have hEq : φ (Ultrafilter.extend id μ) = Ultrafilter.extend φ μ :=
    congrArg CompactOrdUltra.val (hprod CompactOrdUltra.ofVal μ)
  rw [hx] at hEq; exact ultrafilter_extend_eq_iff.mp hEq.symm

/-- Full-and-faithful Nachbin embedding $\mathbf{CompOrd} \hookrightarrow \mathbf{UltPos}$. -/
noncomputable def compOrdToUltPos : CompOrd.{u} ⥤ UltPos.{u} where
  obj X := UltPos.of (CompactOrdUltra X)
  map f := ⟨Ultrafunctor.ofIsUltrafunctor (CompactOrdUltra.ofVal ∘ f ∘ CompactOrdUltra.val)
    (CompactOrdUltra.isUltrafunctor_iff.mpr
      ⟨ContinuousMapClass.map_continuous f, OrderHomClass.mono f⟩)⟩
@[simp, grind =] theorem compOrdToUltPos_obj (X : CompOrd.{u}) :
    compOrdToUltPos.obj X = UltPos.of (CompactOrdUltra X) := rfl
/-- Pointwise evaluation of `compOrdToUltPos` on a morphism. -/
@[grind =] theorem compOrdToUltPos_map_apply {X Y : CompOrd.{u}} (f : X ⟶ Y)
    (x : CompactOrdUltra X) : compOrdToUltPos.map f x = CompactOrdUltra.ofVal (f x.val) := rfl
@[simp, grind =] theorem compOrdToUltPos_map_le_iff {X Y : CompOrd.{u}} {f g : X ⟶ Y} :
    compOrdToUltPos.map f ≤ compOrdToUltPos.map g ↔ f ≤ g :=
  ⟨fun h x ↦ h (CompactOrdUltra.ofVal x), fun h x ↦ h x.val⟩
/-- Bundled full-faithfulness witness for `compOrdToUltPos`. -/
noncomputable def fullyFaithfulCompOrdToUltPos : compOrdToUltPos.{u}.FullyFaithful where
  preimage {X Y} g :=
    let φ : X → Y := fun x ↦ (g (CompactOrdUltra.ofVal x)).val
    have hEq : CompactOrdUltra.ofVal ∘ φ ∘ CompactOrdUltra.val = (g : CompactOrdUltra X → _) :=
      funext fun x ↦ CompactOrdUltra.ofVal_val (g x)
    have hφ := CompactOrdUltra.isUltrafunctor_iff.mp (hEq ▸ g.hom.isUltrafunctor)
    ⟨⟨⟨φ, hφ.2⟩, hφ.1⟩⟩
  map_preimage g := UltPos.ext fun x ↦ CompactOrdUltra.ofVal_val (g x)
  preimage_map _ := CompOrd.ext fun _ ↦ rfl
/-- `compOrdToUltPos` is a full functor. -/
noncomputable instance instFullCompOrdToUltPos : compOrdToUltPos.{u}.Full :=
  fullyFaithfulCompOrdToUltPos.full
/-- `compOrdToUltPos` is a faithful functor. -/
noncomputable instance instFaithfulCompOrdToUltPos : compOrdToUltPos.{u}.Faithful :=
  fullyFaithfulCompOrdToUltPos.faithful

/-! ### 3. Closed Lower and Upper Sets $\mathrm{Cl}_\downarrow(P)$ and $\mathrm{Cl}_\uparrow(P)$ -/

/-- Principal lower sets `Set.Iic p` in `CanonicalUltra L` are ultra-closed. -/
theorem CanonicalUltra.isUltraClosed_Iic {L : Type u} [CompleteLattice L] (p : CanonicalUltra L) :
    IsUltraClosed (Set.Iic p) := by
  rw [isUltraClosed_iff_forall_mem]; intro S f hf μ
  change Ultraposet.ultraprod f μ ≤ p; rw [CanonicalUltra.ultraprod_eq]
  refine iSup₂_le fun A hA ↦ ?_
  obtain ⟨s₀, hs₀⟩ := (μ : Filter S).nonempty_of_mem hA; exact (iInf₂_le s₀ hs₀).trans (hf s₀)
/-- Principal lower sets `Set.Iic p` in `CompactOrdUltra X` are ultra-closed. -/
theorem CompactOrdUltra.isUltraClosed_Iic {X : Type u} [TopologicalSpace X] [PartialOrder X]
    [CompactSpace X] [T2Space X] [OrderClosedTopology X] (p : CompactOrdUltra X) :
    IsUltraClosed (Set.Iic p) := by
  rw [isUltraClosed_iff_forall_mem]; intro S f hf μ
  exact (Ultraposet.ultraprod_mono (P := CompactOrdUltra X) (f := f) (g := Function.const S p)
    hf μ).trans_eq (CompactOrdUltra.ext (ultrafilter_extend_eq_iff.mpr tendsto_const_nhds))
/-- Principal upper sets `Set.Ici p` in any ultraposet `P` are ultra-closed. -/
theorem Ultraposet.isUltraClosed_Ici {P : Type u} [PartialOrder P] [Ultraposet P] (p : P) :
    IsUltraClosed (Set.Ici p) := by
  rw [isUltraClosed_iff_forall_mem]; intro S f hf μ
  exact (Ultraposet.le_ultraprod_const p μ).trans
    (Ultraposet.ultraprod_mono (P := P) (f := Function.const S p) (g := f) hf μ)

/-- Bundled closed downward-closed subset $K \in \mathrm{Cl}_\downarrow(P)$ of an ultraposet. -/
@[ext] structure UltraClLowerSet (P : Type u) [PartialOrder P] [Ultraposet P] : Type u where
  /-- Underlying subset of `P`. -/
  carrier : Set P
  /-- Ultra-closedness of `carrier`. -/
  isUltraClosed' : IsUltraClosed carrier
  /-- Downward closedness of `carrier`. -/
  isLowerSet' : IsLowerSet carrier

/-- Bundled closed upward-closed subset $U \in \mathrm{Cl}_\uparrow(P)$ of an ultraposet. -/
@[ext] structure UltraClUpperSet (P : Type u) [PartialOrder P] [Ultraposet P] : Type u where
  /-- Underlying subset of `P`. -/
  carrier : Set P
  /-- Ultra-closedness of `carrier`. -/
  isUltraClosed' : IsUltraClosed carrier
  /-- Upward closedness of `carrier`. -/
  isUpperSet' : IsUpperSet carrier

namespace UltraClLowerSet
variable {P : Type u} [PartialOrder P] [Ultraposet P]
/-- Membership coercion `SetLike (UltraClLowerSet P) P`. -/
instance instSetLike : SetLike (UltraClLowerSet P) P := ⟨carrier, fun _ _ h ↦ UltraClLowerSet.ext h⟩
/-- Inclusion partial order on `UltraClLowerSet P`. -/
instance instPartialOrder : PartialOrder (UltraClLowerSet P) :=
  PartialOrder.lift SetLike.coe SetLike.coe_injective
theorem isUltraClosed (K : UltraClLowerSet P) : IsUltraClosed (K : Set P) := K.isUltraClosed'
theorem isLowerSet (K : UltraClLowerSet P) : IsLowerSet (K : Set P) := K.isLowerSet'
@[simp, grind =] theorem coe_mk (K : Set P) (hc : IsUltraClosed K) (hl : IsLowerSet K) :
    ((⟨K, hc, hl⟩ : UltraClLowerSet P) : Set P) = K := rfl
@[simp, grind =] theorem mem_mk {K : Set P} {hc : IsUltraClosed K} {hl : IsLowerSet K} {x : P} :
    x ∈ (⟨K, hc, hl⟩ : UltraClLowerSet P) ↔ x ∈ K := Iff.rfl
@[simp, grind =] theorem le_iff_subset {K L : UltraClLowerSet P} :
    K ≤ L ↔ (K : Set P) ⊆ (L : Set P) := Iff.rfl
/-- Arbitrary infimum `⋂₀` of `UltraClLowerSet P`. -/
instance instInfSet : InfSet (UltraClLowerSet P) :=
  ⟨fun S ↦ ⟨⋂₀ (SetLike.coe '' S),
    IsUltraClosed.sInter (by rintro _ ⟨K, _, rfl⟩; exact K.isUltraClosed),
    isLowerSet_sInter (by rintro _ ⟨K, _, rfl⟩; exact K.isLowerSet)⟩⟩
/-- Complete lattice structure on $\mathrm{Cl}_\downarrow(P)$ (`UltraClLowerSet P`). -/
noncomputable instance instCompleteLattice : CompleteLattice (UltraClLowerSet P) where
  sup K L := ⟨K ∪ L, IsUltraClosed.union K.isUltraClosed L.isUltraClosed,
    K.isLowerSet.union L.isLowerSet⟩
  le_sup_left _ _ := Set.subset_union_left; le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf K L := ⟨K ∩ L, IsUltraClosed.inter K.isUltraClosed L.isUltraClosed,
    K.isLowerSet.inter L.isLowerSet⟩
  inf_le_left _ _ := Set.inter_subset_left; inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  top := ⟨Set.univ, IsUltraClosed.univ, isLowerSet_univ⟩; le_top _ _ _ := Set.mem_univ _
  bot := ⟨∅, IsUltraClosed.empty, isLowerSet_empty⟩; bot_le _ _ := False.elim
  __ := completeLatticeOfInf (UltraClLowerSet P) fun _ ↦
    ⟨fun K hK _ hx ↦ Set.mem_sInter.mp hx (K : Set P) (Set.mem_image_of_mem SetLike.coe hK),
      fun _ hL _ hx ↦ Set.mem_sInter.mpr fun _ ⟨_, hK, hEq⟩ ↦ hEq ▸ hL hK hx⟩
@[simp, grind =] theorem coe_bot : ((⊥ : UltraClLowerSet P) : Set P) = ∅ := rfl
@[simp, grind =] theorem coe_top : ((⊤ : UltraClLowerSet P) : Set P) = Set.univ := rfl
@[simp, grind =] theorem coe_inf (K L : UltraClLowerSet P) :
    ((K ⊓ L : UltraClLowerSet P) : Set P) = (K : Set P) ∩ L := rfl
@[simp, grind =] theorem coe_sup (K L : UltraClLowerSet P) :
    ((K ⊔ L : UltraClLowerSet P) : Set P) = (K : Set P) ∪ L := rfl
@[simp, grind =] theorem coe_sInf (S : Set (UltraClLowerSet P)) :
    ((sInf S : UltraClLowerSet P) : Set P) = ⋂₀ (SetLike.coe '' S) := rfl
@[simp, grind =] theorem coe_iInf {ι : Sort*} (K : ι → UltraClLowerSet P) :
    ((⨅ i, K i : UltraClLowerSet P) : Set P) = ⋂ i, (K i : Set P) := by
  rw [iInf, coe_sInf, Set.sInter_image, Set.biInter_range]
end UltraClLowerSet

namespace UltraClUpperSet
variable {P : Type u} [PartialOrder P] [Ultraposet P]
/-- Membership coercion `SetLike (UltraClUpperSet P) P`. -/
instance instSetLike : SetLike (UltraClUpperSet P) P := ⟨carrier, fun _ _ h ↦ UltraClUpperSet.ext h⟩
/-- Inclusion partial order on `UltraClUpperSet P`. -/
instance instPartialOrder : PartialOrder (UltraClUpperSet P) :=
  PartialOrder.lift SetLike.coe SetLike.coe_injective
theorem isUltraClosed (U : UltraClUpperSet P) : IsUltraClosed (U : Set P) := U.isUltraClosed'
theorem isUpperSet (U : UltraClUpperSet P) : IsUpperSet (U : Set P) := U.isUpperSet'
@[simp, grind =] theorem coe_mk (U : Set P) (hc : IsUltraClosed U) (hu : IsUpperSet U) :
    ((⟨U, hc, hu⟩ : UltraClUpperSet P) : Set P) = U := rfl
@[simp, grind =] theorem mem_mk {U : Set P} {hc : IsUltraClosed U} {hu : IsUpperSet U} {x : P} :
    x ∈ (⟨U, hc, hu⟩ : UltraClUpperSet P) ↔ x ∈ U := Iff.rfl
@[simp, grind =] theorem le_iff_subset {U V : UltraClUpperSet P} :
    U ≤ V ↔ (U : Set P) ⊆ (V : Set P) := Iff.rfl
/-- Arbitrary infimum `⋂₀` of `UltraClUpperSet P`. -/
instance instInfSet : InfSet (UltraClUpperSet P) :=
  ⟨fun S ↦ ⟨⋂₀ (SetLike.coe '' S),
    IsUltraClosed.sInter (by rintro _ ⟨U, _, rfl⟩; exact U.isUltraClosed),
    isUpperSet_sInter (by rintro _ ⟨U, _, rfl⟩; exact U.isUpperSet)⟩⟩
/-- Complete lattice structure on $\mathrm{Cl}_\uparrow(P)$ (`UltraClUpperSet P`). -/
noncomputable instance instCompleteLattice : CompleteLattice (UltraClUpperSet P) where
  sup U V := ⟨U ∪ V, IsUltraClosed.union U.isUltraClosed V.isUltraClosed,
    U.isUpperSet.union V.isUpperSet⟩
  le_sup_left _ _ := Set.subset_union_left; le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf U V := ⟨U ∩ V, IsUltraClosed.inter U.isUltraClosed V.isUltraClosed,
    U.isUpperSet.inter V.isUpperSet⟩
  inf_le_left _ _ := Set.inter_subset_left; inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  top := ⟨Set.univ, IsUltraClosed.univ, isUpperSet_univ⟩; le_top _ _ _ := Set.mem_univ _
  bot := ⟨∅, IsUltraClosed.empty, isUpperSet_empty⟩; bot_le _ _ := False.elim
  __ := completeLatticeOfInf (UltraClUpperSet P) fun _ ↦
    ⟨fun U hU _ hx ↦ Set.mem_sInter.mp hx (U : Set P) (Set.mem_image_of_mem SetLike.coe hU),
      fun _ hV _ hx ↦ Set.mem_sInter.mpr fun _ ⟨_, hU, hEq⟩ ↦ hEq ▸ hV hU hx⟩
@[simp, grind =] theorem coe_bot : ((⊥ : UltraClUpperSet P) : Set P) = ∅ := rfl
@[simp, grind =] theorem coe_top : ((⊤ : UltraClUpperSet P) : Set P) = Set.univ := rfl
@[simp, grind =] theorem coe_inf (U V : UltraClUpperSet P) :
    ((U ⊓ V : UltraClUpperSet P) : Set P) = (U : Set P) ∩ V := rfl
@[simp, grind =] theorem coe_sup (U V : UltraClUpperSet P) :
    ((U ⊔ V : UltraClUpperSet P) : Set P) = (U : Set P) ∪ V := rfl
@[simp, grind =] theorem coe_sInf (S : Set (UltraClUpperSet P)) :
    ((sInf S : UltraClUpperSet P) : Set P) = ⋂₀ (SetLike.coe '' S) := rfl
@[simp, grind =] theorem coe_iInf {ι : Sort*} (U : ι → UltraClUpperSet P) :
    ((⨅ i, U i : UltraClUpperSet P) : Set P) = ⋂ i, (U i : Set P) := by
  rw [iInf, coe_sInf, Set.sInter_image, Set.biInter_range]
end UltraClUpperSet

section PreimageAndLowerUpperTopologies
variable {P Q : Type u} [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q]
theorem LeftUltrafunctor.isUltraClosed_preimage_of_isLowerSet (φ : LeftUltrafunctor P Q)
    {L : Set Q} (hLc : IsUltraClosed L) (hLl : IsLowerSet L) : IsUltraClosed (φ ⁻¹' L) :=
  fun f μ hf ↦ hLl (φ.map_ultraprod_le f μ) (hLc (φ ∘ f) μ hf)
/-- Preimage of a bundled `UltraClLowerSet Q` along `φ : LeftUltrafunctor P Q`. -/
def LeftUltrafunctor.preimageUltraClLowerSet (φ : LeftUltrafunctor P Q)
    (L : UltraClLowerSet Q) : UltraClLowerSet P :=
  ⟨φ ⁻¹' L, φ.isUltraClosed_preimage_of_isLowerSet L.isUltraClosed L.isLowerSet,
    L.isLowerSet.preimage φ.monotone⟩
@[simp, grind =] theorem LeftUltrafunctor.coe_preimageUltraClLowerSet (φ : LeftUltrafunctor P Q)
    (L : UltraClLowerSet Q) : (φ.preimageUltraClLowerSet L : Set P) = φ ⁻¹' L := rfl
theorem RightUltrafunctor.isUltraClosed_preimage_of_isUpperSet (φ : RightUltrafunctor P Q)
    {L : Set Q} (hLc : IsUltraClosed L) (hLu : IsUpperSet L) : IsUltraClosed (φ ⁻¹' L) :=
  fun f μ hf ↦ hLu (φ.le_map_ultraprod f μ) (hLc (φ ∘ f) μ hf)
/-- Preimage of a bundled `UltraClUpperSet Q` along `φ : RightUltrafunctor P Q`. -/
def RightUltrafunctor.preimageUltraClUpperSet (φ : RightUltrafunctor P Q)
    (L : UltraClUpperSet Q) : UltraClUpperSet P :=
  ⟨φ ⁻¹' L, φ.isUltraClosed_preimage_of_isUpperSet L.isUltraClosed L.isUpperSet,
    L.isUpperSet.preimage φ.monotone⟩
@[simp, grind =] theorem RightUltrafunctor.coe_preimageUltraClUpperSet (φ : RightUltrafunctor P Q)
    (L : UltraClUpperSet Q) : (φ.preimageUltraClUpperSet L : Set P) = φ ⁻¹' L := rfl
end PreimageAndLowerUpperTopologies

/-- Type wrapper equipping an ultraposet `P` with the topology $\mathrm{Cl}_\downarrow(P)$. -/
@[ext] structure UltraClLowerTop (P : Type u) : Type u where
  /-- Wrap a point of `P` in `UltraClLowerTop P`. -/
  ofVal ::
  /-- Underlying point in `P`. -/
  val : P

namespace UltraClLowerTop
variable {P : Type u} [PartialOrder P] [Ultraposet P]
/-- Topology $\mathrm{Cl}_\downarrow(P)$ on `UltraClLowerTop P`. -/
instance instTopologicalSpace : TopologicalSpace (UltraClLowerTop P) where
  IsOpen U := IsUltraClosed (ofVal ⁻¹' Uᶜ) ∧ IsLowerSet (ofVal ⁻¹' Uᶜ)
  isOpen_univ := by
    rw [Set.compl_univ, Set.preimage_empty]; exact ⟨IsUltraClosed.empty, isLowerSet_empty⟩
  isOpen_inter U V hU hV := by
    rw [Set.compl_inter, Set.preimage_union]; exact ⟨IsUltraClosed.union hU.1 hV.1, hU.2.union hV.2⟩
  isOpen_sUnion S hS := by
    rw [Set.compl_sUnion, Set.preimage_sInter]
    exact ⟨IsUltraClosed.biInter (by rintro _ ⟨U, hU, rfl⟩; exact (hS U hU).1),
      isLowerSet_iInter₂ (by rintro _ ⟨U, hU, rfl⟩; exact (hS U hU).2)⟩
theorem isClosed_iff {K : Set (UltraClLowerTop P)} :
    IsClosed K ↔ IsUltraClosed (ofVal ⁻¹' K) ∧ IsLowerSet (ofVal ⁻¹' K) := by
  have hOpen : IsOpen Kᶜ ↔ IsUltraClosed (ofVal ⁻¹' Kᶜᶜ) ∧ IsLowerSet (ofVal ⁻¹' Kᶜᶜ) := Iff.rfl
  rw [← isOpen_compl_iff, hOpen, compl_compl]
theorem continuous_ofUltraClTop : Continuous (fun x : UltraClTop P ↦ ofVal x.val) :=
  continuous_iff_isClosed.mpr fun _ hK ↦
    UltraClTop.isClosed_iff_preimage.mpr (isClosed_iff.mp hK).1
/-- Compactness of `UltraClLowerTop P`, inherited from `UltraClTop P`. -/
instance instCompactSpace : CompactSpace (UltraClLowerTop P) := by
  have hsurj : Function.Surjective (fun x : UltraClTop P ↦ ofVal x.val) :=
    fun y ↦ ⟨UltraClTop.ofVal y.val, rfl⟩
  exact ⟨hsurj.range_eq ▸ isCompact_range continuous_ofUltraClTop⟩
end UltraClLowerTop

/-- Every left ultrafunctor is continuous between `UltraClLowerTop P` and `UltraClLowerTop Q`. -/
theorem LeftUltrafunctor.continuous_ultraClLowerTop {P Q : Type u} [PartialOrder P] [Ultraposet P]
    [PartialOrder Q] [Ultraposet Q] (φ : LeftUltrafunctor P Q) :
    Continuous (fun x : UltraClLowerTop P ↦ UltraClLowerTop.ofVal (φ x.val)) :=
  continuous_iff_isClosed.mpr fun _ hL ↦ by
    obtain ⟨hc, hl⟩ := UltraClLowerTop.isClosed_iff.mp hL
    exact UltraClLowerTop.isClosed_iff.mpr
      ⟨φ.isUltraClosed_preimage_of_isLowerSet hc hl, hl.preimage φ.monotone⟩
/-- Functor $\mathrm{Cl}_\downarrow(-) : \mathbf{UltLPos} \to \mathbf{CTop}$. -/
def ultraClLowerFunctor : UltLPos.{u} ⥤ CompTop.{u} where
  obj X := CompTop.of (UltraClLowerTop X)
  map f := CompTop.ofHom ⟨_, f.hom.continuous_ultraClLowerTop⟩
@[simp, grind =] theorem ultraClLowerFunctor_obj (X : UltLPos.{u}) :
    ultraClLowerFunctor.obj X = CompTop.of (UltraClLowerTop X) := rfl
/-- Pointwise evaluation of `ultraClLowerFunctor` on a morphism. -/
@[grind =] theorem ultraClLowerFunctor_map_apply {X Y : UltLPos.{u}} (f : X ⟶ Y)
    (x : UltraClLowerTop X) : ultraClLowerFunctor.map f x = UltraClLowerTop.ofVal (f x.val) := rfl

/-- Type wrapper equipping an ultraposet `P` with the topology $\mathrm{Cl}_\uparrow(P)$. -/
@[ext] structure UltraClUpperTop (P : Type u) : Type u where
  /-- Wrap a point of `P` in `UltraClUpperTop P`. -/
  ofVal ::
  /-- Underlying point in `P`. -/
  val : P

namespace UltraClUpperTop
variable {P : Type u} [PartialOrder P] [Ultraposet P]
/-- Topology $\mathrm{Cl}_\uparrow(P)$ on `UltraClUpperTop P`. -/
instance instTopologicalSpace : TopologicalSpace (UltraClUpperTop P) where
  IsOpen U := IsUltraClosed (ofVal ⁻¹' Uᶜ) ∧ IsUpperSet (ofVal ⁻¹' Uᶜ)
  isOpen_univ := by
    rw [Set.compl_univ, Set.preimage_empty]; exact ⟨IsUltraClosed.empty, isUpperSet_empty⟩
  isOpen_inter U V hU hV := by
    rw [Set.compl_inter, Set.preimage_union]; exact ⟨IsUltraClosed.union hU.1 hV.1, hU.2.union hV.2⟩
  isOpen_sUnion S hS := by
    rw [Set.compl_sUnion, Set.preimage_sInter]
    exact ⟨IsUltraClosed.biInter (by rintro _ ⟨U, hU, rfl⟩; exact (hS U hU).1),
      isUpperSet_iInter₂ (by rintro _ ⟨U, hU, rfl⟩; exact (hS U hU).2)⟩
theorem isClosed_iff {K : Set (UltraClUpperTop P)} :
    IsClosed K ↔ IsUltraClosed (ofVal ⁻¹' K) ∧ IsUpperSet (ofVal ⁻¹' K) := by
  have hOpen : IsOpen Kᶜ ↔ IsUltraClosed (ofVal ⁻¹' Kᶜᶜ) ∧ IsUpperSet (ofVal ⁻¹' Kᶜᶜ) := Iff.rfl
  rw [← isOpen_compl_iff, hOpen, compl_compl]
theorem continuous_ofUltraClTop : Continuous (fun x : UltraClTop P ↦ ofVal x.val) :=
  continuous_iff_isClosed.mpr fun _ hK ↦
    UltraClTop.isClosed_iff_preimage.mpr (isClosed_iff.mp hK).1
/-- Compactness of `UltraClUpperTop P`, inherited from `UltraClTop P`. -/
instance instCompactSpace : CompactSpace (UltraClUpperTop P) := by
  have hsurj : Function.Surjective (fun x : UltraClTop P ↦ ofVal x.val) :=
    fun y ↦ ⟨UltraClTop.ofVal y.val, rfl⟩
  exact ⟨hsurj.range_eq ▸ isCompact_range continuous_ofUltraClTop⟩
end UltraClUpperTop

/-- Every right ultrafunctor is continuous between `UltraClUpperTop P` and `UltraClUpperTop Q`. -/
theorem RightUltrafunctor.continuous_ultraClUpperTop {P Q : Type u} [PartialOrder P] [Ultraposet P]
    [PartialOrder Q] [Ultraposet Q] (φ : RightUltrafunctor P Q) :
    Continuous (fun x : UltraClUpperTop P ↦ UltraClUpperTop.ofVal (φ x.val)) :=
  continuous_iff_isClosed.mpr fun _ hL ↦ by
    obtain ⟨hc, hu⟩ := UltraClUpperTop.isClosed_iff.mp hL
    exact UltraClUpperTop.isClosed_iff.mpr
      ⟨φ.isUltraClosed_preimage_of_isUpperSet hc hu, hu.preimage φ.monotone⟩
/-- Functor $\mathrm{Cl}_\uparrow(-) : \mathbf{UltRPos} \to \mathbf{CTop}$. -/
def ultraClUpperFunctor : UltRPos.{u} ⥤ CompTop.{u} where
  obj X := CompTop.of (UltraClUpperTop X)
  map f := CompTop.ofHom ⟨_, f.hom.continuous_ultraClUpperTop⟩
@[simp, grind =] theorem ultraClUpperFunctor_obj (X : UltRPos.{u}) :
    ultraClUpperFunctor.obj X = CompTop.of (UltraClUpperTop X) := rfl
/-- Pointwise evaluation of `ultraClUpperFunctor` on a morphism. -/
@[grind =] theorem ultraClUpperFunctor_map_apply {X Y : UltRPos.{u}} (f : X ⟶ Y)
    (x : UltraClUpperTop X) : ultraClUpperFunctor.map f x = UltraClUpperTop.ofVal (f x.val) := rfl

/-! ### 4. Classification of Ultrafunctors into $\mathbf{2}$ and the Patch Topology -/

section TwoPosetClassification

/-- `{⊥}` as a closed lower set of `TwoPoset.{u}`. -/
def TwoPoset.botUltraClLowerSet : UltraClLowerSet TwoPoset.{u} :=
  ⟨{⊥}, fun f μ hf ↦ (TwoPoset.ultraprod_eq_bot_iff f μ).mpr hf,
    fun _ _ hxy hx ↦ le_bot_iff.mp (hx ▸ hxy)⟩
@[simp, grind =] theorem TwoPoset.coe_botUltraClLowerSet :
    (TwoPoset.botUltraClLowerSet.{u} : Set TwoPoset.{u}) = {⊥} := rfl
/-- `{⊤}` as a closed upper set of `TwoPoset.{u}`. -/
def TwoPoset.topUltraClUpperSet : UltraClUpperSet TwoPoset.{u} :=
  ⟨{⊤}, fun f μ hf ↦ (TwoPoset.ultraprod_eq_top_iff f μ).mpr hf,
    fun _ _ hxy hx ↦ top_le_iff.mp (hx ▸ hxy)⟩
@[simp, grind =] theorem TwoPoset.coe_topUltraClUpperSet :
    (TwoPoset.topUltraClUpperSet.{u} : Set TwoPoset.{u}) = {⊤} := rfl

section LeftRightRepresentability
variable {P Q : Type u} [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q]

/-- Characteristic left ultrafunctor $P \to \mathbf{2}$ sending $K$ to $\bot$ and $K^c$ to
$\top$. -/
noncomputable def UltraClLowerSet.toLeftUltrafunctorTwo (K : UltraClLowerSet P) :
    LeftUltrafunctor P TwoPoset.{u} where
  toFun p :=
    let _ : Decidable (p ∈ K) := Classical.propDecidable (p ∈ K)
    if p ∈ K then ⊥ else ⊤
  monotone' p q hpq := by
    classical
    rw [TwoPoset.le_iff_eq_bot_imp]; intro hq
    have hqK : q ∈ K := by by_contra hnot; simp [hnot] at hq
    exact ite_eq_left_iff.mpr fun hnot ↦ (hnot (K.isLowerSet hpq hqK)).elim
  map_ultraprod_le' f μ := by
    classical
    by_cases hf : f ⁻¹' (K : Set P) ∈ μ
    · exact le_of_eq_of_le (ite_eq_left_iff.mpr fun (h : Ultraposet.ultraprod f μ ∉ K) ↦
        (h (K.isUltraClosed f μ hf)).elim) bot_le
    · exact le_of_le_of_eq le_top ((TwoPoset.ultraprod_eq_top_iff _ μ).mpr <|
        Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr hf) fun _ hs ↦
          ite_eq_right_iff.mpr fun h ↦ (hs h).elim).symm
@[simp, grind =] theorem UltraClLowerSet.toLeftUltrafunctorTwo_apply_eq_bot_iff
    (K : UltraClLowerSet P) (p : P) : K.toLeftUltrafunctorTwo p = ⊥ ↔ p ∈ K := by
  classical
  change (if p ∈ K then (⊥ : TwoPoset.{u}) else ⊤) = ⊥ ↔ p ∈ K; split_ifs with hp <;> simp [hp]
@[simp, grind =] theorem UltraClLowerSet.toLeftUltrafunctorTwo_apply_eq_top_iff
    (K : UltraClLowerSet P) (p : P) : K.toLeftUltrafunctorTwo p = ⊤ ↔ p ∉ K := by
  rw [← TwoPoset.ne_bot_iff, ne_eq, K.toLeftUltrafunctorTwo_apply_eq_bot_iff]

variable (P) in
/-- Contravariant order isomorphism $\mathbf{UltLPos}(P, \mathbf{2}) \simeq_{\mathrm{o}}
\mathrm{Cl}_\downarrow(P)^{\mathrm{op}}$. -/
noncomputable def leftUltrafunctorTwoOrderIsoClLowerDual :
    LeftUltrafunctor P TwoPoset.{u} ≃o (UltraClLowerSet P)ᵒᵈ where
  toFun φ := OrderDual.toDual (φ.preimageUltraClLowerSet TwoPoset.botUltraClLowerSet)
  invFun K := (OrderDual.ofDual K).toLeftUltrafunctorTwo
  left_inv φ := LeftUltrafunctor.ext fun p ↦ by
    rw [TwoPoset.eq_iff_eq_bot_iff, UltraClLowerSet.toLeftUltrafunctorTwo_apply_eq_bot_iff]; rfl
  right_inv K := OrderDual.ofDual.injective <| UltraClLowerSet.ext <| Set.ext fun p ↦
    (OrderDual.ofDual K).toLeftUltrafunctorTwo_apply_eq_bot_iff p
  map_rel_iff' {φ ψ} := by
    change (ψ ⁻¹' {⊥} : Set P) ⊆ φ ⁻¹' {⊥} ↔ φ ≤ ψ
    simp only [Set.subset_def, Set.mem_preimage, Set.mem_singleton_iff, LeftUltrafunctor.le_def,
      TwoPoset.le_iff_eq_bot_imp]
@[simp, grind =] theorem leftUltrafunctorTwoOrderIsoClLowerDual_apply
    (φ : LeftUltrafunctor P TwoPoset.{u}) : leftUltrafunctorTwoOrderIsoClLowerDual P φ =
      OrderDual.toDual (φ.preimageUltraClLowerSet TwoPoset.botUltraClLowerSet) := rfl
@[simp, grind =] theorem leftUltrafunctorTwoOrderIsoClLowerDual_symm_apply
    (K : (UltraClLowerSet P)ᵒᵈ) : (leftUltrafunctorTwoOrderIsoClLowerDual P).symm K =
      (OrderDual.ofDual K).toLeftUltrafunctorTwo := rfl
theorem leftUltrafunctorTwoOrderIsoClLowerDual_comp (f : LeftUltrafunctor P Q)
    (φ : LeftUltrafunctor Q TwoPoset.{u}) :
    leftUltrafunctorTwoOrderIsoClLowerDual P (φ.comp f) =
      OrderDual.toDual (f.preimageUltraClLowerSet (OrderDual.ofDual
        (leftUltrafunctorTwoOrderIsoClLowerDual Q φ))) := rfl

variable (P) in
/-- Dualized order isomorphism $\mathbf{UltLPos}(P, \mathbf{2})^{\mathrm{op}} \simeq_{\mathrm{o}}
\mathrm{Cl}_\downarrow(P)$. -/
noncomputable def leftUltrafunctorTwoDualOrderIsoClLower :
    (LeftUltrafunctor P TwoPoset.{u})ᵒᵈ ≃o UltraClLowerSet P where
  toFun φ := OrderDual.ofDual (leftUltrafunctorTwoOrderIsoClLowerDual P (OrderDual.ofDual φ))
  invFun K := OrderDual.toDual
    ((leftUltrafunctorTwoOrderIsoClLowerDual P).symm (OrderDual.toDual K))
  left_inv φ := congrArg OrderDual.toDual
    ((leftUltrafunctorTwoOrderIsoClLowerDual P).left_inv (OrderDual.ofDual φ))
  right_inv K := congrArg OrderDual.ofDual
    ((leftUltrafunctorTwoOrderIsoClLowerDual P).right_inv (OrderDual.toDual K))
  map_rel_iff' {φ ψ} := (leftUltrafunctorTwoOrderIsoClLowerDual P).map_rel_iff
    (a := OrderDual.ofDual ψ) (b := OrderDual.ofDual φ)
@[simp, grind =] theorem leftUltrafunctorTwoDualOrderIsoClLower_apply
    (φ : (LeftUltrafunctor P TwoPoset.{u})ᵒᵈ) : leftUltrafunctorTwoDualOrderIsoClLower P φ =
      (OrderDual.ofDual φ).preimageUltraClLowerSet TwoPoset.botUltraClLowerSet := rfl
@[simp, grind =] theorem leftUltrafunctorTwoDualOrderIsoClLower_symm_apply
    (K : UltraClLowerSet P) : (leftUltrafunctorTwoDualOrderIsoClLower P).symm K =
      OrderDual.toDual K.toLeftUltrafunctorTwo := rfl

/-- Characteristic right ultrafunctor $P \to \mathbf{2}$ sending $U$ to $\top$ and $U^c$ to
$\bot$. -/
noncomputable def UltraClUpperSet.toRightUltrafunctorTwo (U : UltraClUpperSet P) :
    RightUltrafunctor P TwoPoset.{u} where
  toFun p :=
    let _ : Decidable (p ∈ U) := Classical.propDecidable (p ∈ U)
    if p ∈ U then ⊤ else ⊥
  monotone' p q hpq := by
    classical
    rw [TwoPoset.le_iff_eq_bot_imp]; intro hq
    have hqU : q ∉ U := by intro h; simp [h] at hq
    exact ite_eq_right_iff.mpr fun hp ↦ (hqU (U.isUpperSet hpq hp)).elim
  le_map_ultraprod' f μ := by
    classical
    by_cases hf : f ⁻¹' (U : Set P) ∈ μ
    · exact le_of_le_of_eq le_top (ite_eq_left_iff.mpr fun (h : Ultraposet.ultraprod f μ ∉ U) ↦
        (h (U.isUltraClosed f μ hf)).elim).symm
    · exact le_of_eq_of_le ((TwoPoset.ultraprod_eq_bot_iff _ μ).mpr <|
        Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr hf) fun _ hs ↦
          ite_eq_right_iff.mpr fun h ↦ (hs h).elim) bot_le
@[simp, grind =] theorem UltraClUpperSet.toRightUltrafunctorTwo_apply_eq_top_iff
    (U : UltraClUpperSet P) (p : P) : U.toRightUltrafunctorTwo p = ⊤ ↔ p ∈ U := by
  classical
  change (if p ∈ U then (⊤ : TwoPoset.{u}) else ⊥) = ⊤ ↔ p ∈ U; split_ifs with hp <;> simp [hp]
@[simp, grind =] theorem UltraClUpperSet.toRightUltrafunctorTwo_apply_eq_bot_iff
    (U : UltraClUpperSet P) (p : P) : U.toRightUltrafunctorTwo p = ⊥ ↔ p ∉ U := by
  rw [← TwoPoset.ne_top_iff, ne_eq, U.toRightUltrafunctorTwo_apply_eq_top_iff]

variable (P) in
/-- Covariant order isomorphism $\mathbf{UltRPos}(P, \mathbf{2}) \simeq_{\mathrm{o}}
\mathrm{Cl}_\uparrow(P)$. -/
noncomputable def rightUltrafunctorTwoOrderIsoClUpper :
    RightUltrafunctor P TwoPoset.{u} ≃o UltraClUpperSet P where
  toFun φ := φ.preimageUltraClUpperSet TwoPoset.topUltraClUpperSet
  invFun U := U.toRightUltrafunctorTwo
  left_inv φ := RightUltrafunctor.ext fun p ↦ by
    rw [TwoPoset.eq_iff_eq_bot_iff, UltraClUpperSet.toRightUltrafunctorTwo_apply_eq_bot_iff]
    change p ∉ φ ⁻¹' {⊤} ↔ φ p = ⊥; simp [TwoPoset.ne_top_iff]
  right_inv U := UltraClUpperSet.ext <| Set.ext fun p ↦ U.toRightUltrafunctorTwo_apply_eq_top_iff p
  map_rel_iff' {φ ψ} := by
    change (φ ⁻¹' {⊤} : Set P) ⊆ ψ ⁻¹' {⊤} ↔ φ ≤ ψ
    refine ⟨fun h p ↦ ?_, fun h p hp ↦ top_le_iff.mp (hp ▸ h p)⟩
    rw [TwoPoset.le_iff_eq_bot_imp]; intro hψ; by_contra hφ
    exact bot_ne_top (hψ.symm.trans (h (TwoPoset.ne_bot_iff.mp hφ)))
@[simp, grind =] theorem rightUltrafunctorTwoOrderIsoClUpper_apply
    (φ : RightUltrafunctor P TwoPoset.{u}) : rightUltrafunctorTwoOrderIsoClUpper P φ =
      φ.preimageUltraClUpperSet TwoPoset.topUltraClUpperSet := rfl
@[simp, grind =] theorem rightUltrafunctorTwoOrderIsoClUpper_symm_apply (U : UltraClUpperSet P) :
    (rightUltrafunctorTwoOrderIsoClUpper P).symm U = U.toRightUltrafunctorTwo := rfl
theorem rightUltrafunctorTwoOrderIsoClUpper_comp (f : RightUltrafunctor P Q)
    (φ : RightUltrafunctor Q TwoPoset.{u}) :
    rightUltrafunctorTwoOrderIsoClUpper P (φ.comp f) =
      f.preimageUltraClUpperSet (rightUltrafunctorTwoOrderIsoClUpper Q φ) := rfl
end LeftRightRepresentability

/-- Bundled complemented clopen pair $(K, \overline{K}) \in \mathrm{Cl}_\updownarrow(P)$ ordered by
reverse inclusion on `downSet`. -/
@[ext] structure UltraClopenPair (P : Type u) [PartialOrder P] [Ultraposet P] : Type u where
  /-- Closed downward-closed component $K \in \mathrm{Cl}_\downarrow(P)$. -/
  downSet : Set P
  /-- Ultra-closedness of `downSet`. -/
  isUltraClosed_downSet : IsUltraClosed downSet
  /-- Downward closedness of `downSet`. -/
  isLowerSet_downSet : IsLowerSet downSet
  /-- Ultra-closedness of the complementary upper set `downSetᶜ`. -/
  isUltraClosed_compl : IsUltraClosed downSetᶜ

namespace UltraClopenPair
variable {P : Type u} [PartialOrder P] [Ultraposet P]
/-- Complementary closed upward-closed component $\overline{K} = P \setminus K$. -/
def upSet (K : UltraClopenPair P) : Set P := K.downSetᶜ
theorem upSet_def (K : UltraClopenPair P) : K.upSet = K.downSetᶜ := rfl
@[simp, grind =] theorem mem_upSet_iff {K : UltraClopenPair P} {p : P} :
    p ∈ K.upSet ↔ p ∉ K.downSet := Iff.rfl
theorem isUltraClosed_upSet (K : UltraClopenPair P) : IsUltraClosed K.upSet := K.isUltraClosed_compl
theorem isUpperSet_upSet (K : UltraClopenPair P) : IsUpperSet K.upSet := K.isLowerSet_downSet.compl
/-- Underlying `UltraClLowerSet P` of a clopen pair. -/
def toUltraClLowerSet (K : UltraClopenPair P) : UltraClLowerSet P :=
  ⟨K.downSet, K.isUltraClosed_downSet, K.isLowerSet_downSet⟩
/-- Underlying `UltraClUpperSet P` of a clopen pair. -/
def toUltraClUpperSet (K : UltraClopenPair P) : UltraClUpperSet P :=
  ⟨K.upSet, K.isUltraClosed_upSet, K.isUpperSet_upSet⟩
@[simp, grind =] theorem coe_toUltraClLowerSet (K : UltraClopenPair P) :
    (K.toUltraClLowerSet : Set P) = K.downSet := rfl
@[simp, grind =] theorem coe_toUltraClUpperSet (K : UltraClopenPair P) :
    (K.toUltraClUpperSet : Set P) = K.upSet := rfl
theorem upSet_injective : Function.Injective (upSet : UltraClopenPair P → Set P) :=
  fun _ _ h ↦ UltraClopenPair.ext (compl_injective h)
/-- Partial order on `UltraClopenPair P` by reverse inclusion on `downSet`. -/
instance instPartialOrder : PartialOrder (UltraClopenPair P) where
  le K L := L.downSet ⊆ K.downSet; le_refl _ := Set.Subset.rfl
  le_trans _ _ _ hKL hLM := hLM.trans hKL
  le_antisymm _ _ hKL hLK := UltraClopenPair.ext (Set.Subset.antisymm hLK hKL)
@[simp, grind =] theorem le_iff_downSet_superset {K L : UltraClopenPair P} :
    K ≤ L ↔ L.downSet ⊆ K.downSet := Iff.rfl
theorem le_iff_upSet_subset {K L : UltraClopenPair P} : K ≤ L ↔ K.upSet ⊆ L.upSet :=
  Set.compl_subset_compl.symm
/-- Bounded order on `UltraClopenPair P` (`⊥` has `downSet = Set.univ`, `⊤` has `downSet = ∅`). -/
instance instBoundedOrder : BoundedOrder (UltraClopenPair P) where
  bot := ⟨Set.univ, IsUltraClosed.univ, isLowerSet_univ,
    by rw [Set.compl_univ]; exact IsUltraClosed.empty⟩
  bot_le _ _ _ := Set.mem_univ _
  top := ⟨∅, IsUltraClosed.empty, isLowerSet_empty,
    by rw [Set.compl_empty]; exact IsUltraClosed.univ⟩
  le_top _ _ := False.elim
/-- Distributive lattice structure on $\mathrm{Cl}_\updownarrow(P)$ (`UltraClopenPair P`). -/
instance instDistribLattice : DistribLattice (UltraClopenPair P) where
  sup K L := ⟨K.downSet ∩ L.downSet,
    IsUltraClosed.inter K.isUltraClosed_downSet L.isUltraClosed_downSet,
    K.isLowerSet_downSet.inter L.isLowerSet_downSet, by
      rw [Set.compl_inter]; exact IsUltraClosed.union K.isUltraClosed_compl L.isUltraClosed_compl⟩
  le_sup_left _ _ := Set.inter_subset_left; le_sup_right _ _ := Set.inter_subset_right
  sup_le _ _ _ h1 h2 := Set.subset_inter h1 h2
  inf K L := ⟨K.downSet ∪ L.downSet,
    IsUltraClosed.union K.isUltraClosed_downSet L.isUltraClosed_downSet,
    K.isLowerSet_downSet.union L.isLowerSet_downSet, by
      rw [Set.compl_union]; exact IsUltraClosed.inter K.isUltraClosed_compl L.isUltraClosed_compl⟩
  inf_le_left _ _ := Set.subset_union_left; inf_le_right _ _ := Set.subset_union_right
  le_inf _ _ _ h1 h2 := Set.union_subset h1 h2
  le_sup_inf _ _ _ := Set.inter_union_distrib_left _ _ _ |>.subset
@[simp, grind =] theorem downSet_bot : (⊥ : UltraClopenPair P).downSet = Set.univ := rfl
@[simp, grind =] theorem downSet_top : (⊤ : UltraClopenPair P).downSet = ∅ := rfl
@[simp, grind =] theorem upSet_bot : (⊥ : UltraClopenPair P).upSet = ∅ := Set.compl_univ
@[simp, grind =] theorem upSet_top : (⊤ : UltraClopenPair P).upSet = Set.univ := Set.compl_empty
@[simp, grind =] theorem downSet_sup (K L : UltraClopenPair P) :
    (K ⊔ L).downSet = K.downSet ∩ L.downSet := rfl
@[simp, grind =] theorem downSet_inf (K L : UltraClopenPair P) :
    (K ⊓ L).downSet = K.downSet ∪ L.downSet := rfl
@[simp, grind =] theorem upSet_sup (K L : UltraClopenPair P) :
    (K ⊔ L).upSet = K.upSet ∪ L.upSet := Set.compl_inter K.downSet L.downSet
@[simp, grind =] theorem upSet_inf (K L : UltraClopenPair P) :
    (K ⊓ L).upSet = K.upSet ∩ L.upSet := Set.compl_union K.downSet L.downSet
/-- Characteristic strict ultrafunctor $P \to \mathbf{2}$ associated with a clopen pair. -/
noncomputable def toUltrafunctorTwo (K : UltraClopenPair P) : Ultrafunctor P TwoPoset.{u} :=
  Ultrafunctor.ofLeftRight K.toUltraClLowerSet.toLeftUltrafunctorTwo
    K.toUltraClUpperSet.toRightUltrafunctorTwo <| funext fun p ↦ by
      rw [TwoPoset.eq_iff_eq_bot_iff, UltraClLowerSet.toLeftUltrafunctorTwo_apply_eq_bot_iff,
        UltraClUpperSet.toRightUltrafunctorTwo_apply_eq_bot_iff]
      change p ∈ K.downSet ↔ p ∉ K.downSetᶜ; simp
@[simp, grind =] theorem toUltrafunctorTwo_apply_eq_bot_iff (K : UltraClopenPair P) (p : P) :
    K.toUltrafunctorTwo p = ⊥ ↔ p ∈ K.downSet :=
  K.toUltraClLowerSet.toLeftUltrafunctorTwo_apply_eq_bot_iff p
@[simp, grind =] theorem toUltrafunctorTwo_apply_eq_top_iff (K : UltraClopenPair P) (p : P) :
    K.toUltrafunctorTwo p = ⊤ ↔ p ∈ K.upSet := by
  rw [← TwoPoset.ne_bot_iff, ne_eq, K.toUltrafunctorTwo_apply_eq_bot_iff, mem_upSet_iff]
end UltraClopenPair

/-- Canonical clopen pair `({⊥}, {⊤})` on `TwoPoset.{u}`. -/
def TwoPoset.botTopUltraClopenPair : UltraClopenPair TwoPoset.{u} :=
  ⟨{⊥}, TwoPoset.botUltraClLowerSet.isUltraClosed, TwoPoset.botUltraClLowerSet.isLowerSet, by
    rw [show ({⊥}ᶜ : Set TwoPoset.{u}) = {⊤} by ext; simp [TwoPoset.ne_bot_iff]]
    exact (TwoPoset.topUltraClUpperSet.isUltraClosed : IsUltraClosed {⊤})⟩
@[simp, grind =] theorem TwoPoset.downSet_botTopUltraClopenPair :
    TwoPoset.botTopUltraClopenPair.{u}.downSet = {⊥} := rfl

/-- Type wrapper equipping an ultraposet `P` with its patch topology
$\mathrm{Cl}_\updownarrow(P)$. -/
@[ext] structure UltraPatchTop (P : Type u) : Type u where
  /-- Wrap a point of `P` in `UltraPatchTop P`. -/
  ofVal ::
  /-- Underlying point in `P`. -/
  val : P

namespace UltraPatchTop
variable {P : Type u} [PartialOrder P] [Ultraposet P]
/-- Patch topology on `UltraPatchTop P` generated by clopen-pair components. -/
instance instTopologicalSpace : TopologicalSpace (UltraPatchTop P) :=
  TopologicalSpace.generateFrom
    {U | ∃ K : UltraClopenPair P, U = val ⁻¹' K.downSet ∨ U = val ⁻¹' K.upSet}
theorem continuous_ofUltraClTop : Continuous (fun x : UltraClTop P ↦ ofVal x.val) := by
  refine continuous_generateFrom_iff.mpr ?_; rintro _ ⟨K, rfl | rfl⟩
  · rw [UltraClTop.isOpen_iff_preimage]; exact (K.isUltraClosed_upSet : IsUltraClosed _)
  · rw [UltraClTop.isOpen_iff_preimage]
    have hEq : UltraClTop.ofVal ⁻¹' ((fun x : UltraClTop P ↦ ofVal x.val) ⁻¹' (val ⁻¹' K.upSet))ᶜ =
        K.downSet := compl_compl K.downSet
    rw [hEq]; exact (K.isUltraClosed_downSet : IsUltraClosed K.downSet)
/-- Compactness of `UltraPatchTop P`, inherited from `UltraClTop P`. -/
instance instCompactSpace : CompactSpace (UltraPatchTop P) := by
  have hsurj : Function.Surjective (fun x : UltraClTop P ↦ ofVal x.val) :=
    fun y ↦ ⟨UltraClTop.ofVal y.val, rfl⟩
  exact ⟨hsurj.range_eq ▸ isCompact_range continuous_ofUltraClTop⟩
end UltraPatchTop

section ClopenRepresentability
variable {P Q : Type u} [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q]

/-- Preimage of a clopen pair along a strict ultrafunctor `φ : Ultrafunctor P Q`. -/
def Ultrafunctor.preimageUltraClopenPair (φ : Ultrafunctor P Q) (L : UltraClopenPair Q) :
    UltraClopenPair P :=
  ⟨φ ⁻¹' L.downSet, φ.isUltraClosed_preimage L.isUltraClosed_downSet,
    L.isLowerSet_downSet.preimage φ.monotone, by
      rw [← Set.preimage_compl]
      exact (φ.isUltraClosed_preimage L.isUltraClosed_compl : IsUltraClosed _)⟩
@[simp, grind =] theorem Ultrafunctor.downSet_preimageUltraClopenPair (φ : Ultrafunctor P Q)
    (L : UltraClopenPair Q) : (φ.preimageUltraClopenPair L).downSet = φ ⁻¹' L.downSet := rfl
@[simp, grind =] theorem Ultrafunctor.upSet_preimageUltraClopenPair (φ : Ultrafunctor P Q)
    (L : UltraClopenPair Q) : (φ.preimageUltraClopenPair L).upSet = φ ⁻¹' L.upSet := rfl

variable (P) in
/-- Order isomorphism $\mathbf{UltPos}(P, \mathbf{2}) \simeq_{\mathrm{o}}
\mathrm{Cl}_\updownarrow(P)$ classifying strict ultrafunctors into $\mathbf{2}$ by clopen pairs. -/
noncomputable def ultrafunctorTwoOrderIsoClopenPair :
    Ultrafunctor P TwoPoset.{u} ≃o UltraClopenPair P where
  toFun φ := φ.preimageUltraClopenPair TwoPoset.botTopUltraClopenPair
  invFun K := K.toUltrafunctorTwo
  left_inv φ := Ultrafunctor.ext fun p ↦ by
    rw [TwoPoset.eq_iff_eq_bot_iff, UltraClopenPair.toUltrafunctorTwo_apply_eq_bot_iff]; rfl
  right_inv K := UltraClopenPair.ext <| Set.ext fun p ↦ K.toUltrafunctorTwo_apply_eq_bot_iff p
  map_rel_iff' {φ ψ} := by
    change (ψ ⁻¹' {⊥} : Set P) ⊆ φ ⁻¹' {⊥} ↔ φ ≤ ψ
    simp only [Set.subset_def, Set.mem_preimage, Set.mem_singleton_iff, Ultrafunctor.le_def,
      TwoPoset.le_iff_eq_bot_imp]
@[simp, grind =] theorem ultrafunctorTwoOrderIsoClopenPair_apply
    (φ : Ultrafunctor P TwoPoset.{u}) : ultrafunctorTwoOrderIsoClopenPair P φ =
      φ.preimageUltraClopenPair TwoPoset.botTopUltraClopenPair := rfl
@[simp, grind =] theorem ultrafunctorTwoOrderIsoClopenPair_symm_apply (K : UltraClopenPair P) :
    (ultrafunctorTwoOrderIsoClopenPair P).symm K = K.toUltrafunctorTwo := rfl
theorem ultrafunctorTwoOrderIsoClopenPair_comp (f : Ultrafunctor P Q)
    (φ : Ultrafunctor Q TwoPoset.{u}) : ultrafunctorTwoOrderIsoClopenPair P (φ.comp f) =
      f.preimageUltraClopenPair (ultrafunctorTwoOrderIsoClopenPair Q φ) := rfl
theorem toUltraClLowerSet_ultrafunctorTwoOrderIsoClopenPair (φ : Ultrafunctor P TwoPoset.{u}) :
    OrderDual.toDual (ultrafunctorTwoOrderIsoClopenPair P φ).toUltraClLowerSet =
      leftUltrafunctorTwoOrderIsoClLowerDual P φ.toLeftUltrafunctor := rfl
theorem toUltraClUpperSet_ultrafunctorTwoOrderIsoClopenPair (φ : Ultrafunctor P TwoPoset.{u}) :
    (ultrafunctorTwoOrderIsoClopenPair P φ).toUltraClUpperSet =
      rightUltrafunctorTwoOrderIsoClUpper P φ.toRightUltrafunctor :=
  UltraClUpperSet.ext <| Set.ext fun p ↦ by change φ p ≠ ⊥ ↔ φ p = ⊤; exact TwoPoset.ne_bot_iff

/-- Every strict ultrafunctor is continuous for the patch topology. -/
theorem Ultrafunctor.continuous_ultraPatchTop (φ : Ultrafunctor P Q) :
    Continuous (fun x : UltraPatchTop P ↦ UltraPatchTop.ofVal (φ x.val)) := by
  refine continuous_generateFrom_iff.mpr ?_; rintro _ ⟨L, rfl | rfl⟩
  · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨φ.preimageUltraClopenPair L, Or.inl rfl⟩
  · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨φ.preimageUltraClopenPair L, Or.inr rfl⟩
end ClopenRepresentability

/-- Patch-topology functor $\mathrm{Cl}_\updownarrow(-) : \mathbf{UltPos} \to \mathbf{CTop}$. -/
def ultraPatchFunctor : UltPos.{u} ⥤ CompTop.{u} where
  obj X := CompTop.of (UltraPatchTop X)
  map f := CompTop.ofHom ⟨_, f.hom.continuous_ultraPatchTop⟩
@[simp, grind =] theorem ultraPatchFunctor_obj (X : UltPos.{u}) :
    ultraPatchFunctor.obj X = CompTop.of (UltraPatchTop X) := rfl
/-- Pointwise evaluation of `ultraPatchFunctor` on a morphism. -/
@[grind =] theorem ultraPatchFunctor_map_apply {X Y : UltPos.{u}} (f : X ⟶ Y)
    (x : UltraPatchTop X) : ultraPatchFunctor.map f x = UltraPatchTop.ofVal (f x.val) := rfl
end TwoPosetClassification

end Papers.arxiv_2304_10956
