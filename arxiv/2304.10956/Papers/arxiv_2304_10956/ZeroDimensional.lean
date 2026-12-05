module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lingyuan Ye, "Ultraposet, Distributive Lattice,
and Coherent Locale", arXiv:2304.10956 (v1), https://arxiv.org/abs/2304.10956v1. Original paper
copyright (c) 2023 Lingyuan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2304_10956/README.md. -/

public import Mathlib.Topology.Category.Profinite.Basic
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Order.Priestley
public import Mathlib.Topology.Separation.Regular
public import Papers.arxiv_2304_10956.Categories
public import Papers.arxiv_2304_10956.Topology

/-!
# Zero-Dimensional Ultraposets, Priestley Equivalence, and Stone Spaces

Topological and categorical theory of zero-dimensional ultraposets and ultrasets from Section 7 of
Lingyuan Ye, *Ultraposet, Distributive Lattice, and Coherent Locale* (`arXiv:2304.10956v1`), proved
under standard Lean axioms.

## Main declarations

- `IsZeroDimUltraposet`, `isZeroDimUltraposet_iff_exists_ultrafunctor_two`,
  `UltraposetIso.isZeroDimUltraposet_iff`, `TwoPoset.isZeroDimUltraposet`
- `UltraClopenPair.ultraprod_mem_downSet_iff`, `UltraClopenPair.ultraprod_mem_upSet_iff`,
  `IsZeroDimUltraposet.ultraprod_kleisliPair_eq`, `IsZeroDimUltraposet.ultraprod_map_eq`
- `UltraClTop.instPartialOrder`, `UltraClTop.priestleySpace_of_isZeroDimUltraposet`,
  `UltraClTop.ultrafilter_extend_eq_of_isZeroDimUltraposet`, `UltraClTop.compactOrdUltraposetIso`
- `CompactOrdUltra.isUltraClosed_iff_isClosed`, `CompactOrdUltra.ultraClTopHomeo`,
  `CompactOrdUltra.ultraClTopOrderIso`, `CompactOrdUltra.isZeroDimUltraposet_iff_priestleySpace`
- `IsUltraset.isZeroDimUltraposet_iff_totallyDisconnectedSpace`,
  `CompactHausUltra.isZeroDimUltraposet_iff_totallyDisconnectedSpace`
- `ZeroDimUltPos`, `ZeroDimUltLPos`, `ZeroDimUltSet`, `zeroDimUltPosToZeroDimUltLPos`,
  `priestleyCatEquivZeroDimUltPos`, `profiniteEquivZeroDimUltSet`

## Source correspondence

- `ultrposet.tex` (`arXiv:2304.10956v1`), Section 7:
  - `\label{def:zerodim}` (901–903), `\label{rem:zerobool}` (905–907, 980–987):
    `IsZeroDimUltraposet`, `ZeroDimUltSet`, `profiniteEquivZeroDimUltSet`.
  - `\label{lem:zerotop}` (920–944), `\label{cor:zeropriestley}` (945–958, 973–978):
    `IsZeroDimUltraposet.ultraprod_kleisliPair_eq`, `ZeroDimUltPos`, `ZeroDimUltLPos`,
    `priestleyCatEquivZeroDimUltPos`.

## Formalization Notes

None.
-/

public section

open CategoryTheory
open scoped Topology

namespace Papers.arxiv_2304_10956

universe u

/-! ### 1. Zero-Dimensional Ultraposets and Clopen-Pair Separation -/

/-- An ultraposet `P` is zero-dimensional if whenever `¬ p ≤ q`, there exists a complemented clopen
pair `K : UltraClopenPair P` with `p ∈ K.upSet` and `q ∈ K.downSet`. -/
def IsZeroDimUltraposet (P : Type u) [PartialOrder P] [Ultraposet P] : Prop :=
  ∀ ⦃p q : P⦄, ¬ p ≤ q → ∃ K : UltraClopenPair P, p ∈ K.upSet ∧ q ∈ K.downSet
theorem isZeroDimUltraposet_def (P : Type u) [PartialOrder P] [Ultraposet P] :
    IsZeroDimUltraposet P =
      (∀ ⦃p q : P⦄, ¬ p ≤ q → ∃ K : UltraClopenPair P, p ∈ K.upSet ∧ q ∈ K.downSet) := by rfl
@[simp, grind =] theorem isZeroDimUltraposet_iff {P : Type u} [PartialOrder P] [Ultraposet P] :
    IsZeroDimUltraposet P ↔
      ∀ ⦃p q : P⦄, ¬ p ≤ q → ∃ K : UltraClopenPair P, p ∈ K.upSet ∧ q ∈ K.downSet := by rfl

theorem IsZeroDimUltraposet.le_of_forall_downSet {P : Type u} [PartialOrder P] [Ultraposet P]
    (hP : IsZeroDimUltraposet P) {p q : P}
    (h : ∀ K : UltraClopenPair P, q ∈ K.downSet → p ∈ K.downSet) : p ≤ q := by
  by_contra hpq; obtain ⟨K, hp, hq⟩ := hP hpq; exact hp (h K hq)

/-- Characterization of zero-dimensionality by strict ultrafunctors into `TwoPoset.{u}`. -/
theorem isZeroDimUltraposet_iff_exists_ultrafunctor_two {P : Type u} [PartialOrder P]
    [Ultraposet P] : IsZeroDimUltraposet P ↔
      ∀ ⦃p q : P⦄, ¬ p ≤ q → ∃ φ : Ultrafunctor P TwoPoset.{u}, φ p = ⊤ ∧ φ q = ⊥ := by
  refine ⟨fun hP p q hpq ↦ ?_, fun h p q hpq ↦ ?_⟩
  · obtain ⟨K, hp, hq⟩ := hP hpq
    exact ⟨K.toUltrafunctorTwo, (K.toUltrafunctorTwo_apply_eq_top_iff p).mpr hp,
      (K.toUltrafunctorTwo_apply_eq_bot_iff q).mpr hq⟩
  · obtain ⟨φ, hp, hq⟩ := h hpq
    refine ⟨ultrafunctorTwoOrderIsoClopenPair P φ, ?_, ?_⟩
    · change φ p ∉ ({⊥} : Set TwoPoset.{u}); simp [hp]
    · change φ q ∈ ({⊥} : Set TwoPoset.{u}); simp [hq]

/-- Isomorphisms of ultraposets preserve and reflect `IsZeroDimUltraposet`. -/
theorem UltraposetIso.isZeroDimUltraposet_iff {P Q : Type u} [PartialOrder P] [Ultraposet P]
    [PartialOrder Q] [Ultraposet Q] (e : UltraposetIso P Q) :
    IsZeroDimUltraposet P ↔ IsZeroDimUltraposet Q := by
  have aux : ∀ {A B : Type u} [PartialOrder A] [Ultraposet A] [PartialOrder B] [Ultraposet B]
      (i : UltraposetIso A B), IsZeroDimUltraposet A → IsZeroDimUltraposet B := by
    intro A B _ _ _ _ i hA x y hxy
    obtain ⟨K, hx, hy⟩ := hA (p := i.symm x) (q := i.symm y) fun h ↦ hxy <| by
      simpa using (OrderIsoClass.map_le_map_iff i).mpr h
    exact ⟨i.symm.toUltrafunctor.preimageUltraClopenPair K, hx, hy⟩
  exact ⟨aux e, aux e.symm⟩

/-- The two-element ultraposet `TwoPoset.{u}` is zero-dimensional. -/
theorem TwoPoset.isZeroDimUltraposet : IsZeroDimUltraposet TwoPoset.{u} := by
  intro p q hpq
  have hp : p = ⊤ := TwoPoset.ne_bot_iff.mp fun h ↦ hpq (h ▸ bot_le)
  have hq : q = ⊥ := TwoPoset.ne_top_iff.mp fun h ↦ hpq (h ▸ le_top)
  exact ⟨TwoPoset.botTopUltraClopenPair, by simp [hp], by simp [hq]⟩

/-! ### 2. Clopen Ultraproduct Membership and Strict Kleisli Associativity -/

/-- For any clopen pair `K` in an ultraposet `P`, `⟨f, μ⟩ ∈ K.downSet ↔ f ⁻¹' K.downSet ∈ μ`. -/
theorem UltraClopenPair.ultraprod_mem_downSet_iff {P S : Type u} [PartialOrder P] [Ultraposet P]
    (K : UltraClopenPair P) (f : S → P) (μ : Ultrafilter S) :
    Ultraposet.ultraprod f μ ∈ K.downSet ↔ f ⁻¹' K.downSet ∈ μ :=
  ⟨fun h ↦ by_contra fun hnot ↦
    K.isUltraClosed_upSet f μ (Ultrafilter.compl_mem_iff_notMem.mpr hnot) h,
    fun h ↦ K.isUltraClosed_downSet f μ h⟩

theorem UltraClopenPair.ultraprod_mem_upSet_iff {P S : Type u} [PartialOrder P] [Ultraposet P]
    (K : UltraClopenPair P) (f : S → P) (μ : Ultrafilter S) :
    Ultraposet.ultraprod f μ ∈ K.upSet ↔ f ⁻¹' K.upSet ∈ μ := by
  rw [K.mem_upSet_iff, K.ultraprod_mem_downSet_iff, ← Ultrafilter.compl_mem_iff_notMem]; rfl

/-- On any zero-dimensional ultraposet `P`, Kleisli associativity holds with strict equality. -/
theorem IsZeroDimUltraposet.ultraprod_kleisliPair_eq {P S T : Type u} [PartialOrder P]
    [Ultraposet P] (hP : IsZeroDimUltraposet P) (f : S → P) (μ : T → Ultrafilter S)
    (ν : Ultrafilter T) : Ultraposet.ultraprod f (kleisliPair μ ν) =
      Ultraposet.ultraprod (fun t ↦ Ultraposet.ultraprod f (μ t)) ν := by
  refine le_antisymm (Ultraposet.ultraprod_kleisliPair_le f μ ν) ?_; by_contra hnot
  obtain ⟨K, hrhs, hlhs⟩ := hP hnot
  have h1 : {t : T | f ⁻¹' K.downSet ∈ μ t} ∈ ν :=
    mem_kleisliPair_iff.mp ((K.ultraprod_mem_downSet_iff f (kleisliPair μ ν)).mp hlhs)
  have h2 : {t : T | Ultraposet.ultraprod f (μ t) ∈ K.upSet} ∈ ν :=
    (K.ultraprod_mem_upSet_iff (fun t ↦ Ultraposet.ultraprod f (μ t)) ν).mp hrhs
  exact Ultrafilter.compl_notMem_iff.mpr h1
    (Filter.mem_of_superset h2 fun t ht ↦ mt (K.ultraprod_mem_downSet_iff f (μ t)).mpr ht)

/-- On any zero-dimensional ultraposet `P`, arbitrary pushforward commutes with ultraproducts. -/
theorem IsZeroDimUltraposet.ultraprod_map_eq {P W S : Type u} [PartialOrder P] [Ultraposet P]
    (hP : IsZeroDimUltraposet P) (f : S → P) (g : W → S) (μ : Ultrafilter W) :
    Ultraposet.ultraprod f (μ.map g) = Ultraposet.ultraprod (f ∘ g) μ := by
  rw [← kleisliPair_pure_comp g μ, hP.ultraprod_kleisliPair_eq f (pure ∘ g) μ]
  congr 1; exact funext fun w ↦ Ultraposet.ultraprod_pure f (g w)

/-! ### 3. Ordered Topology and Priestley Structure on `UltraClTop P` -/

namespace UltraClTop
instance instPartialOrder {P : Type u} [PartialOrder P] : PartialOrder (UltraClTop P) :=
  PartialOrder.lift val (fun _ _ h ↦ UltraClTop.ext h)
@[simp, grind =] theorem val_le_val {P : Type u} [PartialOrder P] {x y : UltraClTop P} :
    x.val ≤ y.val ↔ x ≤ y := by rfl
@[simp, grind =] theorem ofVal_le_ofVal {P : Type u} [PartialOrder P] {p q : P} :
    ofVal p ≤ ofVal q ↔ p ≤ q := by rfl

section UltraposetPriestley
variable {P : Type u} [PartialOrder P] [Ultraposet P]

@[simp, grind =] theorem isClopen_val_preimage_iff {A : Set P} :
    IsClopen (val ⁻¹' A : Set (UltraClTop P)) ↔ IsUltraClosed A ∧ IsUltraClosed Aᶜ := by
  rw [IsClopen, isClosed_val_preimage_iff, ← isClosed_compl_iff, ← Set.preimage_compl,
    isClosed_val_preimage_iff]
theorem isClopen_val_preimage_downSet (K : UltraClopenPair P) :
    IsClopen (val ⁻¹' K.downSet : Set (UltraClTop P)) :=
  isClopen_val_preimage_iff.mpr ⟨K.isUltraClosed_downSet, K.isUltraClosed_compl⟩
theorem isLowerSet_val_preimage_downSet (K : UltraClopenPair P) :
    IsLowerSet (val ⁻¹' K.downSet : Set (UltraClTop P)) :=
  fun _ _ hxy hx ↦ K.isLowerSet_downSet hxy hx
theorem isClopen_val_preimage_upSet (K : UltraClopenPair P) :
    IsClopen (val ⁻¹' K.upSet : Set (UltraClTop P)) := by
  refine isClopen_val_preimage_iff.mpr ⟨K.isUltraClosed_upSet, ?_⟩
  rw [K.upSet_def, compl_compl]; exact K.isUltraClosed_downSet
theorem isUpperSet_val_preimage_upSet (K : UltraClopenPair P) :
    IsUpperSet (val ⁻¹' K.upSet : Set (UltraClTop P)) := fun _ _ hxy hx ↦ K.isUpperSet_upSet hxy hx

/-- When `P` is a zero-dimensional ultraposet, `UltraClTop P` is a Priestley space. -/
theorem priestleySpace_of_isZeroDimUltraposet (hP : IsZeroDimUltraposet P) :
    PriestleySpace (UltraClTop P) where
  priestley {_ _} hxy :=
    let ⟨K, hx, hy⟩ := hP hxy
    ⟨val ⁻¹' K.upSet, isClopen_val_preimage_upSet K, isUpperSet_val_preimage_upSet K,
      hx, not_not.mpr hy⟩

theorem t2Space_of_isZeroDimUltraposet (hP : IsZeroDimUltraposet P) : T2Space (UltraClTop P) := by
  let _ : PriestleySpace (UltraClTop P) := priestleySpace_of_isZeroDimUltraposet hP; infer_instance
theorem orderClosedTopology_of_isZeroDimUltraposet (hP : IsZeroDimUltraposet P) :
    OrderClosedTopology (UltraClTop P) := by
  let _ : PriestleySpace (UltraClTop P) := priestleySpace_of_isZeroDimUltraposet hP
  exact PriestleySpace.toOrderClosedTopology

private lemma tendsto_ofVal_ultraprod {S : Type u} (f : S → P) (μ : Ultrafilter S) :
    Filter.Tendsto (ofVal ∘ f) (μ : Filter S) (𝓝 (ofVal (Ultraposet.ultraprod f μ))) := by
  intro V hV; obtain ⟨U, hUV, hUopen, hwU⟩ := mem_nhds_iff.mp hV
  refine Filter.mem_of_superset ?_ (Set.preimage_mono hUV); by_contra hUnot
  exact (isOpen_iff_preimage.mp hUopen) f μ (Ultrafilter.compl_mem_iff_notMem.mpr hUnot) hwU

/-- Topological ultrafilter extension into `UltraClTop P` coincides with `ultraprod` on `P`. -/
theorem ultrafilter_extend_eq_of_isZeroDimUltraposet {S : Type u} (hP : IsZeroDimUltraposet P)
    (f : S → P) (μ : Ultrafilter S) :
    Ultrafilter.extend (ofVal ∘ f) μ = ofVal (Ultraposet.ultraprod f μ) := by
  let _ : T2Space (UltraClTop P) := t2Space_of_isZeroDimUltraposet hP
  exact ultrafilter_extend_eq_iff.mpr (tendsto_ofVal_ultraprod f μ)

/-- Canonical ultraposet isomorphism `P ≃ CompactOrdUltra (UltraClTop P)` for zero-dimensional
`P`. -/
noncomputable def compactOrdUltraposetIso (hP : IsZeroDimUltraposet P) :
    @UltraposetIso P (CompactOrdUltra (UltraClTop P)) _ _ _
      (@CompactOrdUltra.instUltraposet _ _ _ _
        (t2Space_of_isZeroDimUltraposet hP) (orderClosedTopology_of_isZeroDimUltraposet hP)) :=
  let _ : T2Space (UltraClTop P) := t2Space_of_isZeroDimUltraposet hP
  let _ : OrderClosedTopology (UltraClTop P) := orderClosedTopology_of_isZeroDimUltraposet hP
  { toOrderIso := { toEquiv := (equiv P).symm.trans (CompactOrdUltra.equiv (UltraClTop P)).symm
                    map_rel_iff' := Iff.rfl }
    map_ultraprod' := fun f μ ↦
      CompactOrdUltra.ext (ultrafilter_extend_eq_of_isZeroDimUltraposet hP f μ).symm }
end UltraposetPriestley
end UltraClTop

/-! ### 4. Compact Ordered Ultraposets, Priestley Spaces, and Totally Disconnected Ultrasets -/

namespace CompactOrdUltra
section CompactOrdPriestley
variable {X : Type u} [TopologicalSpace X] [PartialOrder X] [CompactSpace X] [T2Space X]
  [OrderClosedTopology X]

theorem isUltraClosed_iff_isClosed {K : Set (CompactOrdUltra X)} :
    IsUltraClosed K ↔ IsClosed (ofVal ⁻¹' K) := by
  refine ⟨fun hK ↦ isClosed_iff_ultrafilter.mpr fun x μ hμ hxμ ↦ ?_, fun hK S f μ hf ↦
    isClosed_iff_ultrafilter.mp hK (Ultrafilter.extend (val ∘ f) μ) (μ.map (val ∘ f))
      (ultrafilter_extend_eq_iff.mp rfl) hf⟩
  have hprod : Ultraposet.ultraprod ofVal μ ∈ K := hK ofVal μ hxμ
  have hext : Ultrafilter.extend (val ∘ ofVal) μ = x := by
    rw [ultrafilter_extend_eq_iff, show μ.map (val ∘ ofVal) = μ by ext; rfl]; exact hμ
  rwa [CompactOrdUltra.ext ((val_ultraprod ofVal μ).trans hext)] at hprod

variable (X) in
/-- Homeomorphism `UltraClTop (CompactOrdUltra X) ≃ₜ X` recovering the topology of `X`. -/
def ultraClTopHomeo : UltraClTop (CompactOrdUltra X) ≃ₜ X where
  toEquiv := (UltraClTop.equiv (CompactOrdUltra X)).trans (equiv X)
  continuous_toFun := continuous_iff_isClosed.mpr fun K hK ↦
    UltraClTop.isClosed_iff_preimage.mpr ((isUltraClosed_iff_isClosed (K := val ⁻¹' K)).mpr hK)
  continuous_invFun := continuous_iff_isClosed.mpr fun _ hK ↦
    isUltraClosed_iff_isClosed.mp (UltraClTop.isClosed_iff_preimage.mp hK)
@[simp, grind =] theorem ultraClTopHomeo_apply (x : UltraClTop (CompactOrdUltra X)) :
    ultraClTopHomeo X x = x.val.val := by rfl
@[simp, grind =] theorem ultraClTopHomeo_symm_apply (x : X) :
    (ultraClTopHomeo X).symm x = UltraClTop.ofVal (ofVal x) := by rfl
end CompactOrdPriestley

/-- Order isomorphism `UltraClTop (CompactOrdUltra X) ≃o X` for any partially ordered type `X`. -/
def ultraClTopOrderIso (X : Type u) [PartialOrder X] : UltraClTop (CompactOrdUltra X) ≃o X where
  toEquiv := (UltraClTop.equiv (CompactOrdUltra X)).trans (equiv X)
  map_rel_iff' := Iff.rfl
@[simp, grind =] theorem ultraClTopOrderIso_apply {X : Type u} [PartialOrder X]
    (x : UltraClTop (CompactOrdUltra X)) : ultraClTopOrderIso X x = x.val.val := by rfl
@[simp, grind =] theorem ultraClTopOrderIso_symm_apply {X : Type u} [PartialOrder X] (x : X) :
    (ultraClTopOrderIso X).symm x = UltraClTop.ofVal (ofVal x) := by rfl
theorem continuous_ultraClTopOrderIso (X : Type u) [TopologicalSpace X] [PartialOrder X]
    [CompactSpace X] [T2Space X] [OrderClosedTopology X] :
    Continuous (ultraClTopOrderIso X) := (ultraClTopHomeo X).continuous
theorem continuous_ultraClTopOrderIso_symm (X : Type u) [TopologicalSpace X] [PartialOrder X]
    [CompactSpace X] [T2Space X] [OrderClosedTopology X] :
    Continuous (ultraClTopOrderIso X).symm := (ultraClTopHomeo X).symm.continuous

theorem isZeroDimUltraposet {X : Type u} [TopologicalSpace X] [PartialOrder X] [CompactSpace X]
    [PriestleySpace X] : IsZeroDimUltraposet (CompactOrdUltra X) := by
  intro x y hxy
  obtain ⟨U, hUcl, hUlow, hxU, hyU⟩ := exists_isClopen_lower_of_not_le (x := x.val) (y := y.val) hxy
  exact ⟨⟨val ⁻¹' U, (isUltraClosed_iff_isClosed (K := val ⁻¹' U)).mpr hUcl.isClosed,
    fun _ _ hab ha ↦ hUlow hab ha,
    (isUltraClosed_iff_isClosed (K := (val ⁻¹' U)ᶜ)).mpr hUcl.compl.isClosed⟩, hxU, hyU⟩

/-- `CompactOrdUltra X` is zero-dimensional if and only if `X` is a Priestley space. -/
theorem isZeroDimUltraposet_iff_priestleySpace {X : Type u} [TopologicalSpace X] [PartialOrder X]
    [CompactSpace X] [T2Space X] [OrderClosedTopology X] :
    IsZeroDimUltraposet (CompactOrdUltra X) ↔ PriestleySpace X := by
  refine ⟨fun h ↦ ⟨fun {x y} hxy ↦ ?_⟩, fun _ ↦ isZeroDimUltraposet⟩
  obtain ⟨K, hx, hy⟩ := h (p := ofVal x) (q := ofVal y) hxy
  refine ⟨ofVal ⁻¹' K.upSet, ⟨isUltraClosed_iff_isClosed.mp K.isUltraClosed_upSet, ?_⟩,
    fun _ _ hab ha ↦ K.isUpperSet_upSet hab ha, hx, not_not.mpr hy⟩
  rw [← isClosed_compl_iff, ← Set.preimage_compl, K.upSet_def, compl_compl]
  exact isUltraClosed_iff_isClosed.mp K.isUltraClosed_downSet

/-- Remark 7.9 (`\tau^u` closed sets): a subset of `UltraClLowerTop (CompactOrdUltra X)` is closed
if and only if its preimage in `X` is a closed lower set. -/
theorem isClosed_ultraClLowerTop_iff {X : Type u} [TopologicalSpace X] [PartialOrder X]
    [CompactSpace X] [T2Space X] [OrderClosedTopology X]
    {K : Set (UltraClLowerTop (CompactOrdUltra X))} :
    IsClosed K ↔
      IsClosed ((UltraClLowerTop.ofVal ∘ ofVal) ⁻¹' K) ∧
        IsLowerSet ((UltraClLowerTop.ofVal ∘ ofVal) ⁻¹' K) := by
  rw [UltraClLowerTop.isClosed_iff, isUltraClosed_iff_isClosed]
  exact and_congr_right' ⟨fun h _ _ hab ha ↦ h hab ha, fun h _ _ hab ha ↦ h hab ha⟩

/-- Remark 7.9 (`\tau^u` spectral open-upset topology): a subset of
`UltraClLowerTop (CompactOrdUltra X)` is open if and only if its preimage in `X` is an open upper
set. -/
theorem isOpen_ultraClLowerTop_iff {X : Type u} [TopologicalSpace X] [PartialOrder X]
    [CompactSpace X] [T2Space X] [OrderClosedTopology X]
    {U : Set (UltraClLowerTop (CompactOrdUltra X))} :
    IsOpen U ↔
      IsOpen ((UltraClLowerTop.ofVal ∘ ofVal) ⁻¹' U) ∧
        IsUpperSet ((UltraClLowerTop.ofVal ∘ ofVal) ⁻¹' U) := by
  rw [← isClosed_compl_iff, isClosed_ultraClLowerTop_iff, Set.preimage_compl, isClosed_compl_iff,
    isLowerSet_compl]

/-- Remark 7.9 (`\tau^d` closed sets): a subset of `UltraClUpperTop (CompactOrdUltra X)` is closed
if and only if its preimage in `X` is a closed upper set. -/
theorem isClosed_ultraClUpperTop_iff {X : Type u} [TopologicalSpace X] [PartialOrder X]
    [CompactSpace X] [T2Space X] [OrderClosedTopology X]
    {K : Set (UltraClUpperTop (CompactOrdUltra X))} :
    IsClosed K ↔
      IsClosed ((UltraClUpperTop.ofVal ∘ ofVal) ⁻¹' K) ∧
        IsUpperSet ((UltraClUpperTop.ofVal ∘ ofVal) ⁻¹' K) := by
  rw [UltraClUpperTop.isClosed_iff, isUltraClosed_iff_isClosed]
  exact and_congr_right' ⟨fun h _ _ hab ha ↦ h hab ha, fun h _ _ hab ha ↦ h hab ha⟩

/-- Remark 7.9 (`\tau^d` open-downset topology): a subset of `UltraClUpperTop (CompactOrdUltra X)`
is open if and only if its preimage in `X` is an open lower set. -/
theorem isOpen_ultraClUpperTop_iff {X : Type u} [TopologicalSpace X] [PartialOrder X]
    [CompactSpace X] [T2Space X] [OrderClosedTopology X]
    {U : Set (UltraClUpperTop (CompactOrdUltra X))} :
    IsOpen U ↔
      IsOpen ((UltraClUpperTop.ofVal ∘ ofVal) ⁻¹' U) ∧
        IsLowerSet ((UltraClUpperTop.ofVal ∘ ofVal) ⁻¹' U) := by
  rw [← isClosed_compl_iff, isClosed_ultraClUpperTop_iff, Set.preimage_compl, isClosed_compl_iff,
    isUpperSet_compl]
end CompactOrdUltra

/-- An ultraset `X` is zero-dimensional iff `UltraClTop X` is totally disconnected. -/
theorem IsUltraset.isZeroDimUltraposet_iff_totallyDisconnectedSpace {X : Type u} [PartialOrder X]
    [Ultraposet X] (hX : IsUltraset X) :
    IsZeroDimUltraposet X ↔ TotallyDisconnectedSpace (UltraClTop X) := by
  let _ : T2Space (UltraClTop X) := UltraClTop.t2Space_of_isUltraset hX
  refine ⟨fun hZ ↦ ?_, fun hTD p q hpq ↦ ?_⟩
  · let _ : PriestleySpace (UltraClTop X) := UltraClTop.priestleySpace_of_isZeroDimUltraposet hZ
    infer_instance
  · have hTS := totallyDisconnectedSpace_iff_totallySeparatedSpace.mp hTD
    obtain ⟨U, hUcl, hpU, hqU⟩ := exists_isClopen_of_totally_separated
      (fun h : UltraClTop.ofVal p = UltraClTop.ofVal q ↦ hpq (UltraClTop.ofVal.inj h).le)
    refine ⟨⟨UltraClTop.ofVal ⁻¹' Uᶜ, UltraClTop.isClosed_iff_preimage.mp hUcl.compl.isClosed,
      fun _ _ hab ha ↦ (hX hab).symm ▸ ha, ?_⟩, not_not.mpr hpU, hqU⟩
    rw [← Set.preimage_compl, compl_compl]; exact UltraClTop.isClosed_iff_preimage.mp hUcl.isClosed

theorem CompactHausUltra.isZeroDimUltraposet_iff_totallyDisconnectedSpace {X : Type u}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    IsZeroDimUltraposet (CompactHausUltra X) ↔ TotallyDisconnectedSpace X := by
  rw [CompactHausUltra.isUltraset.isZeroDimUltraposet_iff_totallyDisconnectedSpace]
  have hemb := (CompactHausUltra.ultraClTopHomeo X).isEmbedding
  rw [← hemb.isTotallyDisconnected_range, (CompactHausUltra.ultraClTopHomeo X).surjective.range_eq]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.isTotallyDisconnected_univ⟩

theorem CompactHausUltra.isZeroDimUltraposet {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TotallyDisconnectedSpace X] : IsZeroDimUltraposet (CompactHausUltra X) :=
  CompactHausUltra.isZeroDimUltraposet_iff_totallyDisconnectedSpace.mpr inferInstance

/-! ### 5. Full Subcategories `ZeroDimUltPos`, `ZeroDimUltLPos`, and `ZeroDimUltSet` -/

/-- Bundled `Pos`-enriched full subcategory of `UltPos` on zero-dimensional ultraposets. -/
structure ZeroDimUltPos : Type (u + 1) where
  /-- Construct an object of `ZeroDimUltPos` from a zero-dimensional ultraposet. -/
  of ::
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Underlying partial order on `carrier`. -/
  [toPartialOrder : PartialOrder carrier]
  /-- Underlying ultraposet structure on `carrier`. -/
  [toUltraposet : Ultraposet carrier]
  /-- Zero-dimensionality witness on `carrier`. -/
  isZeroDim' : IsZeroDimUltraposet carrier

namespace ZeroDimUltPos
instance instCoeSort : CoeSort ZeroDimUltPos.{u} (Type u) := ⟨ZeroDimUltPos.carrier⟩
attribute [coe] ZeroDimUltPos.carrier
instance instPartialOrder (P : ZeroDimUltPos.{u}) : PartialOrder P := P.toPartialOrder
instance instUltraposet (P : ZeroDimUltPos.{u}) : Ultraposet P := P.toUltraposet
theorem isZeroDimUltraposet (P : ZeroDimUltPos.{u}) : IsZeroDimUltraposet P := P.isZeroDim'
noncomputable instance instInhabited : Inhabited ZeroDimUltPos.{u} :=
  ⟨ZeroDimUltPos.of TwoPoset.{u} TwoPoset.isZeroDimUltraposet⟩
theorem coe_of (P : Type u) [PartialOrder P] [Ultraposet P] (hP : IsZeroDimUltraposet P) :
    (ZeroDimUltPos.of P hP : Type u) = P := by rfl
instance instPriestleySpaceUltraClTop (P : ZeroDimUltPos.{u}) : PriestleySpace (UltraClTop P) :=
  UltraClTop.priestleySpace_of_isZeroDimUltraposet P.isZeroDimUltraposet
/-- Morphisms in `ZeroDimUltPos.{u}`: bundled strict ultrafunctors `Ultrafunctor P Q`. -/
@[ext] structure Hom (P Q : ZeroDimUltPos.{u}) : Type u where
  /-- Construct a morphism in `ZeroDimUltPos` from an `Ultrafunctor`. -/
  ofUltrafunctor ::
  /-- Underlying `Ultrafunctor P Q`. -/
  hom : Ultrafunctor P Q
instance instCategory : Category ZeroDimUltPos.{u} where
  Hom := Hom; id P := ⟨Ultrafunctor.id P⟩; comp f g := ⟨g.hom.comp f.hom⟩
instance Hom.instFunLike (P Q : ZeroDimUltPos.{u}) : FunLike (P ⟶ Q) P Q where
  coe f := f.hom; coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)
instance Hom.instOrderHomClass (P Q : ZeroDimUltPos.{u}) : OrderHomClass (P ⟶ Q) P Q where
  map_rel f _ _ hab := f.hom.monotone hab
@[ext] theorem ext {P Q : ZeroDimUltPos.{u}} {f g : P ⟶ Q} (h : ∀ x : P, f x = g x) : f = g :=
  DFunLike.ext f g h
@[simp, grind =] lemma coe_hom {P Q : ZeroDimUltPos.{u}} (f : P ⟶ Q) : ⇑f.hom = ⇑f := by rfl
@[simp, grind =] lemma hom_id (P : ZeroDimUltPos.{u}) :
    (𝟙 P : P ⟶ P).hom = Ultrafunctor.id P := by rfl
@[simp, grind =] lemma hom_comp {P Q R : ZeroDimUltPos.{u}} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).hom = g.hom.comp f.hom := by rfl
@[simp, grind =] lemma id_apply (P : ZeroDimUltPos.{u}) (x : P) : (𝟙 P : P ⟶ P) x = x := by rfl
@[simp, grind =] lemma comp_apply {P Q R : ZeroDimUltPos.{u}} (f : P ⟶ Q) (g : Q ⟶ R) (x : P) :
    (f ≫ g) x = g (f x) := by rfl
instance Hom.instPartialOrder (P Q : ZeroDimUltPos.{u}) : PartialOrder (P ⟶ Q) :=
  PartialOrder.lift (fun f : P ⟶ Q ↦ (f : P → Q)) DFunLike.coe_injective
@[grind =] theorem Hom.le_iff {P Q : ZeroDimUltPos.{u}} {f g : P ⟶ Q} :
    f ≤ g ↔ ∀ x : P, f x ≤ g x := by rfl
/-- Construct an isomorphism in `ZeroDimUltPos.{u}` from an `UltraposetIso`. -/
def isoOfUltraposetIso {P Q : ZeroDimUltPos.{u}} (e : UltraposetIso P Q) : P ≅ Q where
  hom := ⟨e.toUltrafunctor⟩; inv := ⟨e.symm.toUltrafunctor⟩
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y
@[simp, grind =] lemma isoOfUltraposetIso_hom_apply {P Q : ZeroDimUltPos.{u}}
    (e : UltraposetIso P Q) (x : P) : (isoOfUltraposetIso e).hom x = e x := by rfl
@[simp, grind =] lemma isoOfUltraposetIso_inv_apply {P Q : ZeroDimUltPos.{u}}
    (e : UltraposetIso P Q) (y : Q) : (isoOfUltraposetIso e).inv y = e.symm y := by rfl
/-- Full-and-faithful forgetful functor embedding `ZeroDimUltPos.{u}` into `UltPos.{u}`. -/
@[expose] def toUltPos : ZeroDimUltPos.{u} ⥤ UltPos.{u} where obj P := UltPos.of P; map f := ⟨f.hom⟩
@[simp, grind =] lemma toUltPos_obj (P : ZeroDimUltPos.{u}) :
    toUltPos.obj P = UltPos.of P := by rfl
@[simp, grind =] lemma toUltPos_map_hom {P Q : ZeroDimUltPos.{u}} (f : P ⟶ Q) :
    (toUltPos.map f).hom = f.hom := by rfl
@[grind =] lemma toUltPos_map_apply {P Q : ZeroDimUltPos.{u}} (f : P ⟶ Q) (x : P) :
    toUltPos.map f x = f x := by rfl
@[simp, grind =] theorem toUltPos_map_le_iff {P Q : ZeroDimUltPos.{u}} {f g : P ⟶ Q} :
    toUltPos.map f ≤ toUltPos.map g ↔ f ≤ g := by rfl
/-- Bundled full-faithfulness witness for `ZeroDimUltPos.toUltPos`. -/
def fullyFaithfulToUltPos : toUltPos.{u}.FullyFaithful where preimage g := ⟨g.hom⟩
instance instFullToUltPos : toUltPos.{u}.Full := fullyFaithfulToUltPos.full
instance instFaithfulToUltPos : toUltPos.{u}.Faithful := fullyFaithfulToUltPos.faithful
/-- Canonical ultraposet isomorphism `P ≃ CompactOrdUltra (UltraClTop P)` on `ZeroDimUltPos`. -/
noncomputable def unitUltraposetIso (P : ZeroDimUltPos.{u}) :
    UltraposetIso P (CompactOrdUltra (UltraClTop P)) :=
  UltraClTop.compactOrdUltraposetIso P.isZeroDimUltraposet
@[simp, grind =] theorem unitUltraposetIso_apply (P : ZeroDimUltPos.{u}) (p : P) :
    unitUltraposetIso P p = CompactOrdUltra.ofVal (UltraClTop.ofVal p) := by rfl
@[simp, grind =] theorem unitUltraposetIso_symm_apply (P : ZeroDimUltPos.{u})
    (x : CompactOrdUltra (UltraClTop P)) : (unitUltraposetIso P).symm x = x.val.val := by rfl
end ZeroDimUltPos

/-- Bundled `Pos`-enriched full subcategory of `UltLPos` on zero-dimensional ultraposets. -/
structure ZeroDimUltLPos : Type (u + 1) where
  /-- Construct an object of `ZeroDimUltLPos` from a zero-dimensional ultraposet. -/
  of ::
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Underlying partial order on `carrier`. -/
  [toPartialOrder : PartialOrder carrier]
  /-- Underlying ultraposet structure on `carrier`. -/
  [toUltraposet : Ultraposet carrier]
  /-- Zero-dimensionality witness on `carrier`. -/
  isZeroDim' : IsZeroDimUltraposet carrier

namespace ZeroDimUltLPos
instance instCoeSort : CoeSort ZeroDimUltLPos.{u} (Type u) := ⟨ZeroDimUltLPos.carrier⟩
attribute [coe] ZeroDimUltLPos.carrier
instance instPartialOrder (P : ZeroDimUltLPos.{u}) : PartialOrder P := P.toPartialOrder
instance instUltraposet (P : ZeroDimUltLPos.{u}) : Ultraposet P := P.toUltraposet
theorem isZeroDimUltraposet (P : ZeroDimUltLPos.{u}) : IsZeroDimUltraposet P := P.isZeroDim'
noncomputable instance instInhabited : Inhabited ZeroDimUltLPos.{u} :=
  ⟨ZeroDimUltLPos.of TwoPoset.{u} TwoPoset.isZeroDimUltraposet⟩
theorem coe_of (P : Type u) [PartialOrder P] [Ultraposet P] (hP : IsZeroDimUltraposet P) :
    (ZeroDimUltLPos.of P hP : Type u) = P := by rfl
/-- Morphisms in `ZeroDimUltLPos.{u}`: bundled left ultrafunctors `LeftUltrafunctor P Q`. -/
@[ext] structure Hom (P Q : ZeroDimUltLPos.{u}) : Type u where
  /-- Construct a morphism in `ZeroDimUltLPos` from a `LeftUltrafunctor`. -/
  ofLeftUltrafunctor ::
  /-- Underlying `LeftUltrafunctor P Q`. -/
  hom : LeftUltrafunctor P Q
instance instCategory : Category ZeroDimUltLPos.{u} where
  Hom := Hom; id P := ⟨LeftUltrafunctor.id P⟩; comp f g := ⟨g.hom.comp f.hom⟩
instance Hom.instFunLike (P Q : ZeroDimUltLPos.{u}) : FunLike (P ⟶ Q) P Q where
  coe f := f.hom; coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)
instance Hom.instOrderHomClass (P Q : ZeroDimUltLPos.{u}) : OrderHomClass (P ⟶ Q) P Q where
  map_rel f _ _ hab := f.hom.monotone hab
@[ext] theorem ext {P Q : ZeroDimUltLPos.{u}} {f g : P ⟶ Q} (h : ∀ x : P, f x = g x) : f = g :=
  DFunLike.ext f g h
@[simp, grind =] lemma coe_hom {P Q : ZeroDimUltLPos.{u}} (f : P ⟶ Q) : ⇑f.hom = ⇑f := by rfl
@[simp, grind =] lemma hom_id (P : ZeroDimUltLPos.{u}) :
    (𝟙 P : P ⟶ P).hom = LeftUltrafunctor.id P := by rfl
@[simp, grind =] lemma hom_comp {P Q R : ZeroDimUltLPos.{u}} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g).hom = g.hom.comp f.hom := by rfl
@[simp, grind =] lemma id_apply (P : ZeroDimUltLPos.{u}) (x : P) : (𝟙 P : P ⟶ P) x = x := by rfl
@[simp, grind =] lemma comp_apply {P Q R : ZeroDimUltLPos.{u}} (f : P ⟶ Q) (g : Q ⟶ R) (x : P) :
    (f ≫ g) x = g (f x) := by rfl
instance Hom.instPartialOrder (P Q : ZeroDimUltLPos.{u}) : PartialOrder (P ⟶ Q) :=
  PartialOrder.lift (fun f : P ⟶ Q ↦ (f : P → Q)) DFunLike.coe_injective
@[grind =] theorem Hom.le_iff {P Q : ZeroDimUltLPos.{u}} {f g : P ⟶ Q} :
    f ≤ g ↔ ∀ x : P, f x ≤ g x := by rfl
/-- Construct an isomorphism in `ZeroDimUltLPos.{u}` from an `UltraposetIso`. -/
def isoOfUltraposetIso {P Q : ZeroDimUltLPos.{u}} (e : UltraposetIso P Q) : P ≅ Q where
  hom := ⟨e.toUltrafunctor.toLeftUltrafunctor⟩; inv := ⟨e.symm.toUltrafunctor.toLeftUltrafunctor⟩
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y
@[simp, grind =] lemma isoOfUltraposetIso_hom_apply {P Q : ZeroDimUltLPos.{u}}
    (e : UltraposetIso P Q) (x : P) : (isoOfUltraposetIso e).hom x = e x := by rfl
@[simp, grind =] lemma isoOfUltraposetIso_inv_apply {P Q : ZeroDimUltLPos.{u}}
    (e : UltraposetIso P Q) (y : Q) : (isoOfUltraposetIso e).inv y = e.symm y := by rfl
/-- Full-and-faithful forgetful functor embedding `ZeroDimUltLPos.{u}` into `UltLPos.{u}`. -/
@[expose] def toUltLPos : ZeroDimUltLPos.{u} ⥤ UltLPos.{u} where
  obj P := UltLPos.of P; map f := ⟨f.hom⟩
@[simp, grind =] lemma toUltLPos_obj (P : ZeroDimUltLPos.{u}) :
    toUltLPos.obj P = UltLPos.of P := by rfl
@[simp, grind =] lemma toUltLPos_map_hom {P Q : ZeroDimUltLPos.{u}} (f : P ⟶ Q) :
    (toUltLPos.map f).hom = f.hom := by rfl
@[grind =] lemma toUltLPos_map_apply {P Q : ZeroDimUltLPos.{u}} (f : P ⟶ Q) (x : P) :
    toUltLPos.map f x = f x := by rfl
@[simp, grind =] theorem toUltLPos_map_le_iff {P Q : ZeroDimUltLPos.{u}} {f g : P ⟶ Q} :
    toUltLPos.map f ≤ toUltLPos.map g ↔ f ≤ g := by rfl
/-- Bundled full-faithfulness witness for `ZeroDimUltLPos.toUltLPos`. -/
def fullyFaithfulToUltLPos : toUltLPos.{u}.FullyFaithful where preimage g := ⟨g.hom⟩
instance instFullToUltLPos : toUltLPos.{u}.Full := fullyFaithfulToUltLPos.full
instance instFaithfulToUltLPos : toUltLPos.{u}.Faithful := fullyFaithfulToUltLPos.faithful
end ZeroDimUltLPos

/-- Wide faithful forgetful functor from `ZeroDimUltPos.{u}` to `ZeroDimUltLPos.{u}`. -/
@[expose] def zeroDimUltPosToZeroDimUltLPos : ZeroDimUltPos.{u} ⥤ ZeroDimUltLPos.{u} where
  obj P := ZeroDimUltLPos.of P P.isZeroDimUltraposet; map f := ⟨f.hom.toLeftUltrafunctor⟩
@[simp, grind =] theorem zeroDimUltPosToZeroDimUltLPos_obj (P : ZeroDimUltPos.{u}) :
    zeroDimUltPosToZeroDimUltLPos.obj P = ZeroDimUltLPos.of P P.isZeroDimUltraposet := by rfl
@[grind =] theorem zeroDimUltPosToZeroDimUltLPos_map_apply {P Q : ZeroDimUltPos.{u}} (f : P ⟶ Q)
    (x : P) : zeroDimUltPosToZeroDimUltLPos.map f x = f x := by rfl
@[simp, grind =] theorem zeroDimUltPosToZeroDimUltLPos_map_le_iff {P Q : ZeroDimUltPos.{u}}
    {f g : P ⟶ Q} :
    zeroDimUltPosToZeroDimUltLPos.map f ≤ zeroDimUltPosToZeroDimUltLPos.map g ↔ f ≤ g := by rfl
instance instFaithfulZeroDimUltPosToZeroDimUltLPos :
    zeroDimUltPosToZeroDimUltLPos.{u}.Faithful where
  map_injective h := ZeroDimUltPos.ext fun x ↦
    congrArg (fun k : zeroDimUltPosToZeroDimUltLPos.obj _ ⟶ _ ↦ k x) h
/-- Compatibility of `zeroDimUltPosToZeroDimUltLPos` with the embeddings into `UltPos`/`UltLPos`. -/
def zeroDimUltPosToZeroDimUltLPosCompToUltLPosIso :
    zeroDimUltPosToZeroDimUltLPos.{u} ⋙ ZeroDimUltLPos.toUltLPos ≅
      ZeroDimUltPos.toUltPos ⋙ ultPosToUltLPos :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by ext; rfl

/-- Bundled full subcategory of zero-dimensional ultrasets with strict ultrafunctors. -/
structure ZeroDimUltSet : Type (u + 1) where
  /-- Construct an object of `ZeroDimUltSet` from a zero-dimensional ultraset. -/
  of ::
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Underlying discrete partial order on `carrier`. -/
  [toPartialOrder : PartialOrder carrier]
  /-- Underlying ultraposet structure on `carrier`. -/
  [toUltraposet : Ultraposet carrier]
  /-- Discreteness witness on `carrier`. -/
  isUltraset' : IsUltraset carrier
  /-- Zero-dimensionality witness on `carrier`. -/
  isZeroDim' : IsZeroDimUltraposet carrier

namespace ZeroDimUltSet
instance instCoeSort : CoeSort ZeroDimUltSet.{u} (Type u) := ⟨ZeroDimUltSet.carrier⟩
attribute [coe] ZeroDimUltSet.carrier
instance instPartialOrder (X : ZeroDimUltSet.{u}) : PartialOrder X := X.toPartialOrder
instance instUltraposet (X : ZeroDimUltSet.{u}) : Ultraposet X := X.toUltraposet
theorem isUltraset (X : ZeroDimUltSet.{u}) : IsUltraset X := X.isUltraset'
theorem isZeroDimUltraposet (X : ZeroDimUltSet.{u}) : IsZeroDimUltraposet X := X.isZeroDim'
noncomputable instance instInhabited : Inhabited ZeroDimUltSet.{u} :=
  ⟨ZeroDimUltSet.of (CompactHausUltra PUnit) CompactHausUltra.isUltraset
    CompactHausUltra.isZeroDimUltraposet⟩
theorem coe_of (X : Type u) [PartialOrder X] [Ultraposet X] (hU : IsUltraset X)
    (hZ : IsZeroDimUltraposet X) : (ZeroDimUltSet.of X hU hZ : Type u) = X := by rfl
instance instPriestleySpaceUltraClTop (X : ZeroDimUltSet.{u}) : PriestleySpace (UltraClTop X) :=
  UltraClTop.priestleySpace_of_isZeroDimUltraposet X.isZeroDimUltraposet
/-- Morphisms in `ZeroDimUltSet.{u}`: bundled strict ultrafunctors `Ultrafunctor X Y`. -/
@[ext] structure Hom (X Y : ZeroDimUltSet.{u}) : Type u where
  /-- Construct a morphism in `ZeroDimUltSet` from an `Ultrafunctor`. -/
  ofUltrafunctor ::
  /-- Underlying `Ultrafunctor X Y`. -/
  hom : Ultrafunctor X Y
instance instCategory : Category ZeroDimUltSet.{u} where
  Hom := Hom; id X := ⟨Ultrafunctor.id X⟩; comp f g := ⟨g.hom.comp f.hom⟩
instance Hom.instFunLike (X Y : ZeroDimUltSet.{u}) : FunLike (X ⟶ Y) X Y where
  coe f := f.hom; coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)
instance Hom.instOrderHomClass (X Y : ZeroDimUltSet.{u}) : OrderHomClass (X ⟶ Y) X Y where
  map_rel f _ _ hab := f.hom.monotone hab
@[ext] theorem ext {X Y : ZeroDimUltSet.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h
@[simp, grind =] lemma coe_hom {X Y : ZeroDimUltSet.{u}} (f : X ⟶ Y) : ⇑f.hom = ⇑f := by rfl
@[simp, grind =] lemma hom_id (X : ZeroDimUltSet.{u}) :
    (𝟙 X : X ⟶ X).hom = Ultrafunctor.id X := by rfl
@[simp, grind =] lemma hom_comp {X Y Z : ZeroDimUltSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := by rfl
@[simp, grind =] lemma id_apply (X : ZeroDimUltSet.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := by rfl
@[simp, grind =] lemma comp_apply {X Y Z : ZeroDimUltSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := by rfl
/-- Construct an isomorphism in `ZeroDimUltSet.{u}` from an `UltraposetIso`. -/
def isoOfUltraposetIso {X Y : ZeroDimUltSet.{u}} (e : UltraposetIso X Y) : X ≅ Y where
  hom := ⟨e.toUltrafunctor⟩; inv := ⟨e.symm.toUltrafunctor⟩
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext y; exact e.apply_symm_apply y
@[simp, grind =] lemma isoOfUltraposetIso_hom_apply {X Y : ZeroDimUltSet.{u}}
    (e : UltraposetIso X Y) (x : X) : (isoOfUltraposetIso e).hom x = e x := by rfl
@[simp, grind =] lemma isoOfUltraposetIso_inv_apply {X Y : ZeroDimUltSet.{u}}
    (e : UltraposetIso X Y) (y : Y) : (isoOfUltraposetIso e).inv y = e.symm y := by rfl
/-- Full-and-faithful forgetful functor embedding `ZeroDimUltSet.{u}` into `UltSet.{u}`. -/
@[expose] def toUltSet : ZeroDimUltSet.{u} ⥤ UltSet.{u} where
  obj X := UltSet.of X X.isUltraset; map f := ⟨f.hom⟩
@[simp, grind =] lemma toUltSet_obj (X : ZeroDimUltSet.{u}) :
    toUltSet.obj X = UltSet.of X X.isUltraset := by rfl
@[simp, grind =] lemma toUltSet_map_hom {X Y : ZeroDimUltSet.{u}} (f : X ⟶ Y) :
    (toUltSet.map f).hom = f.hom := by rfl
@[grind =] lemma toUltSet_map_apply {X Y : ZeroDimUltSet.{u}} (f : X ⟶ Y) (x : X) :
    toUltSet.map f x = f x := by rfl
/-- Bundled full-faithfulness witness for `ZeroDimUltSet.toUltSet`. -/
def fullyFaithfulToUltSet : toUltSet.{u}.FullyFaithful where preimage g := ⟨g.hom⟩
instance instFullToUltSet : toUltSet.{u}.Full := fullyFaithfulToUltSet.full
instance instFaithfulToUltSet : toUltSet.{u}.Faithful := fullyFaithfulToUltSet.faithful
/-- Full-and-faithful forgetful functor embedding `ZeroDimUltSet.{u}` into `ZeroDimUltPos.{u}`. -/
@[expose] def toZeroDimUltPos : ZeroDimUltSet.{u} ⥤ ZeroDimUltPos.{u} where
  obj X := ZeroDimUltPos.of X X.isZeroDimUltraposet; map f := ⟨f.hom⟩
@[simp, grind =] lemma toZeroDimUltPos_obj (X : ZeroDimUltSet.{u}) :
    toZeroDimUltPos.obj X = ZeroDimUltPos.of X X.isZeroDimUltraposet := by rfl
@[simp, grind =] lemma toZeroDimUltPos_map_hom {X Y : ZeroDimUltSet.{u}} (f : X ⟶ Y) :
    (toZeroDimUltPos.map f).hom = f.hom := by rfl
@[grind =] lemma toZeroDimUltPos_map_apply {X Y : ZeroDimUltSet.{u}} (f : X ⟶ Y) (x : X) :
    toZeroDimUltPos.map f x = f x := by rfl
/-- Bundled full-faithfulness witness for `ZeroDimUltSet.toZeroDimUltPos`. -/
def fullyFaithfulToZeroDimUltPos : toZeroDimUltPos.{u}.FullyFaithful where preimage g := ⟨g.hom⟩
instance instFullToZeroDimUltPos : toZeroDimUltPos.{u}.Full := fullyFaithfulToZeroDimUltPos.full
instance instFaithfulToZeroDimUltPos : toZeroDimUltPos.{u}.Faithful :=
  fullyFaithfulToZeroDimUltPos.faithful
end ZeroDimUltSet

/-! ### 6. Equivalences `PriestleyCat ≌ ZeroDimUltPos` and `Profinite ≌ ZeroDimUltSet` -/

/-- Functor `PriestleyCat.{u} ⥤ ZeroDimUltPos.{u}` via topological ultraproducts. -/
@[expose] noncomputable def priestleyToZeroDimUltPos : PriestleyCat.{u} ⥤ ZeroDimUltPos.{u} where
  obj X := ZeroDimUltPos.of (CompactOrdUltra X) CompactOrdUltra.isZeroDimUltraposet
  map f := ⟨(compOrdToUltPos.map (PriestleyCat.toCompOrd.map f)).hom⟩
@[simp, grind =] theorem priestleyToZeroDimUltPos_obj (X : PriestleyCat.{u}) :
    priestleyToZeroDimUltPos.obj X =
      ZeroDimUltPos.of (CompactOrdUltra X) CompactOrdUltra.isZeroDimUltraposet := by rfl
@[grind =] theorem priestleyToZeroDimUltPos_map_apply {X Y : PriestleyCat.{u}} (f : X ⟶ Y)
    (x : CompactOrdUltra X) :
    priestleyToZeroDimUltPos.map f x = CompactOrdUltra.ofVal (f x.val) := by rfl
@[simp, grind =] theorem priestleyToZeroDimUltPos_map_le_iff {X Y : PriestleyCat.{u}}
    {f g : X ⟶ Y} : priestleyToZeroDimUltPos.map f ≤ priestleyToZeroDimUltPos.map g ↔ f ≤ g :=
  ⟨fun h x ↦ h (CompactOrdUltra.ofVal x), fun h x ↦ h x.val⟩

/-- Functor `ZeroDimUltPos.{u} ⥤ PriestleyCat.{u}` equipping `P` with `UltraClTop P`. -/
@[expose] def zeroDimUltPosToPriestley : ZeroDimUltPos.{u} ⥤ PriestleyCat.{u} where
  obj P := PriestleyCat.of (UltraClTop P)
  map f := PriestleyCat.ofHom
    ⟨⟨fun x ↦ UltraClTop.ofVal (f x.val), fun _ _ h ↦ f.hom.monotone h⟩,
      f.hom.continuous_ultraClTop⟩
@[simp, grind =] theorem zeroDimUltPosToPriestley_obj (P : ZeroDimUltPos.{u}) :
    zeroDimUltPosToPriestley.obj P = PriestleyCat.of (UltraClTop P) := by rfl
@[grind =] theorem zeroDimUltPosToPriestley_map_apply {P Q : ZeroDimUltPos.{u}} (f : P ⟶ Q)
    (x : UltraClTop P) : zeroDimUltPosToPriestley.map f x = UltraClTop.ofVal (f x.val) := by rfl
@[simp, grind =] theorem zeroDimUltPosToPriestley_map_le_iff {P Q : ZeroDimUltPos.{u}}
    {f g : P ⟶ Q} : zeroDimUltPosToPriestley.map f ≤ zeroDimUltPosToPriestley.map g ↔ f ≤ g :=
  ⟨fun h x ↦ h (UltraClTop.ofVal x), fun h x ↦ h x.val⟩

/-- Equivalence of categories `PriestleyCat.{u} ≌ ZeroDimUltPos.{u}`. -/
noncomputable def priestleyCatEquivZeroDimUltPos : PriestleyCat.{u} ≌ ZeroDimUltPos.{u} :=
  CategoryTheory.Equivalence.mk priestleyToZeroDimUltPos zeroDimUltPosToPriestley
    (NatIso.ofComponents (fun X ↦
      (PriestleyCat.isoOfOrderIsoHomeo (CompactOrdUltra.ultraClTopOrderIso X)
        (CompactOrdUltra.continuous_ultraClTopOrderIso X)
        (CompactOrdUltra.continuous_ultraClTopOrderIso_symm X)).symm) fun _ ↦ by ext; rfl)
    (NatIso.ofComponents (fun P ↦
      (ZeroDimUltPos.isoOfUltraposetIso (ZeroDimUltPos.unitUltraposetIso P)).symm)
      fun _ ↦ by ext; rfl)
@[simp, grind =] theorem priestleyCatEquivZeroDimUltPos_functor :
    priestleyCatEquivZeroDimUltPos.{u}.functor = priestleyToZeroDimUltPos := by rfl
@[simp, grind =] theorem priestleyCatEquivZeroDimUltPos_inverse :
    priestleyCatEquivZeroDimUltPos.{u}.inverse = zeroDimUltPosToPriestley := by rfl

/-- Compatibility of `priestleyToZeroDimUltPos` with the embeddings into `CompOrd` and `UltPos`. -/
noncomputable def priestleyToZeroDimUltPosCompToUltPosIso :
    priestleyToZeroDimUltPos.{u} ⋙ ZeroDimUltPos.toUltPos ≅
      PriestleyCat.toCompOrd ⋙ compOrdToUltPos :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by ext; rfl

/-- Functor `Profinite.{u} ⥤ ZeroDimUltSet.{u}` sending a Stone space to its ultraset. -/
@[expose] noncomputable def profiniteToZeroDimUltSet : Profinite.{u} ⥤ ZeroDimUltSet.{u} where
  obj Y := ZeroDimUltSet.of (CompactHausUltra Y) CompactHausUltra.isUltraset
    CompactHausUltra.isZeroDimUltraposet
  map g := ⟨CompactHausUltra.mapUltrafunctor g.hom.hom⟩
@[simp, grind =] theorem profiniteToZeroDimUltSet_obj (Y : Profinite.{u}) :
    profiniteToZeroDimUltSet.obj Y =
      ZeroDimUltSet.of (CompactHausUltra Y) CompactHausUltra.isUltraset
        CompactHausUltra.isZeroDimUltraposet := by rfl
@[grind =] theorem profiniteToZeroDimUltSet_map_apply {X Y : Profinite.{u}} (g : X ⟶ Y)
    (x : CompactHausUltra X) :
    profiniteToZeroDimUltSet.map g x = CompactHausUltra.ofVal (g x.val) := by rfl

/-- Functor `ZeroDimUltSet.{u} ⥤ Profinite.{u}` equipping `X` with `UltraClTop X`. -/
@[expose] def zeroDimUltSetToProfinite : ZeroDimUltSet.{u} ⥤ Profinite.{u} where
  obj X := Profinite.of (UltraClTop X)
  map f := CompHausLike.ofHom _ ⟨fun x ↦ UltraClTop.ofVal (f x.val), f.hom.continuous_ultraClTop⟩
@[simp, grind =] theorem zeroDimUltSetToProfinite_obj (X : ZeroDimUltSet.{u}) :
    zeroDimUltSetToProfinite.obj X = Profinite.of (UltraClTop X) := by rfl
@[grind =] theorem zeroDimUltSetToProfinite_map_apply {X Y : ZeroDimUltSet.{u}} (f : X ⟶ Y)
    (x : UltraClTop X) : zeroDimUltSetToProfinite.map f x = UltraClTop.ofVal (f x.val) := by rfl

/-- Equivalence of categories `Profinite.{u} ≌ ZeroDimUltSet.{u}` between Stone spaces and
zero-dimensional ultrasets. -/
noncomputable def profiniteEquivZeroDimUltSet : Profinite.{u} ≌ ZeroDimUltSet.{u} :=
  CategoryTheory.Equivalence.mk profiniteToZeroDimUltSet zeroDimUltSetToProfinite
    (NatIso.ofComponents (fun Y ↦
      (CompHausLike.isoOfHomeo (CompactHausUltra.ultraClTopHomeo Y)).symm) fun _ ↦ by ext; rfl)
    (NatIso.ofComponents (fun X ↦
      (ZeroDimUltSet.isoOfUltraposetIso
        (UltSet.unitUltraposetIso (ZeroDimUltSet.toUltSet.obj X))).symm) fun _ ↦ by ext; rfl)
@[simp, grind =] theorem profiniteEquivZeroDimUltSet_functor :
    profiniteEquivZeroDimUltSet.{u}.functor = profiniteToZeroDimUltSet := by rfl
@[simp, grind =] theorem profiniteEquivZeroDimUltSet_inverse :
    profiniteEquivZeroDimUltSet.{u}.inverse = zeroDimUltSetToProfinite := by rfl

/-- Compatibility of `profiniteToZeroDimUltSet` with `profiniteToCompHaus ⋙ compHausToUltSet`. -/
noncomputable def profiniteToZeroDimUltSetCompToUltSetIso :
    profiniteToZeroDimUltSet.{u} ⋙ ZeroDimUltSet.toUltSet ≅
      profiniteToCompHaus ⋙ compHausToUltSet :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by ext; rfl

/-- Compatibility of `profiniteToZeroDimUltSet` with the composite embeddings into `UltPos`. -/
noncomputable def profiniteToZeroDimUltSetCompToUltPosIso :
    profiniteToZeroDimUltSet.{u} ⋙ ZeroDimUltSet.toZeroDimUltPos ⋙ ZeroDimUltPos.toUltPos ≅
      profiniteToCompHaus ⋙ compHausToUltSet ⋙ UltSet.toUltPos :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by ext; rfl

end Papers.arxiv_2304_10956
