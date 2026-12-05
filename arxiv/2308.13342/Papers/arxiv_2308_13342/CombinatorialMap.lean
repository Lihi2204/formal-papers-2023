module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Criel Merino, Iain Moffatt, Steven Noble,
   "The critical group of a combinatorial map", arXiv:2308.13342,
   https://arxiv.org/abs/2308.13342, DOI: https://doi.org/10.5070/c65365550. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.CleanMap.Basic
public import Mathlib.Basic.Real.Basic
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import PaperLib.Combinatorics.RibbonGraph.CleanMap.Subdivision
import PaperLib.GroupTheory.Perm.FirstReturn.Basic

/-!
# Combinatorial Maps, Partial Duality, and Spanning Quasi-Trees

This module formalizes the foundational theory of combinatorial maps (including the empty-dart
stipulation representing an isolated vertex with zero edges), cyclic permutations and first-return
restrictions, Chmutov partial duality, surface orientation reversal, induced submaps, and spanning
quasi-trees from Criel Merino, Iain Moffatt, and Steven Noble, *The critical group of a
combinatorial map* (`arXiv:2308.13342v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.13342».IsCyclicPerm`, `Papers.«arxiv-2308.13342».firstReturn`: single-orbit
  permutations and first-return restrictions to subsets of darts.
* `Papers.«arxiv-2308.13342».emptyMap`, `Papers.«arxiv-2308.13342».emptyMapUniv`,
  `Papers.«arxiv-2308.13342».mapVertexCount`, `Papers.«arxiv-2308.13342».mapFaceCount`,
  `Papers.«arxiv-2308.13342».mapEulerChar`, `Papers.«arxiv-2308.13342».IsConnectedMap`,
  `Papers.«arxiv-2308.13342».mapGenus`, `Papers.«arxiv-2308.13342».IsPlaneMap`,
  `Papers.«arxiv-2308.13342».IsBouquet`, `Papers.«arxiv-2308.13342».IsQuasiTree`: empty-admitting
  combinatorial map invariants and topological classes on `PaperLib.RibbonGraph`.
* `Papers.«arxiv-2308.13342».edgeRevRestrict`, `Papers.«arxiv-2308.13342».partialDual`,
  `Papers.«arxiv-2308.13342».chmutovDual`, `Papers.«arxiv-2308.13342».mirrorMap`,
  `Papers.«arxiv-2308.13342».inducedSubmap`, `Papers.«arxiv-2308.13342».IsSpanningQuasiTree`,
  `Papers.«arxiv-2308.13342».spanningQuasiTreeFinset`,
  `Papers.«arxiv-2308.13342».spanningQuasiTreeCount`: partial duality, geometric duality, surface
  orientation reversal, edge-induced submaps (`facePerm_inducedSubmap_partialDual_compl`), and
  spanning quasi-trees (`isSpanningQuasiTree_iff_isCyclicPerm`, `isSpanningQuasiTree_mirrorMap_iff`,
  `isSpanningQuasiTree_partialDual_symmDiff_iff`, `even_card_symmDiff_of_isSpanningQuasiTree`).
-/

public section

namespace Papers.arxiv_2308_13342

open Equiv

universe u

/-! ### Cyclic Permutations and First-Return Restrictions -/

/-- A permutation `τ` on `D` is cyclic if every pair of elements lies in the same `τ`-cycle. -/
def IsCyclicPerm {D : Type*} (τ : Equiv.Perm D) : Prop := ∀ x y : D, τ.SameCycle x y

/-- Definitional expansion of `IsCyclicPerm`. -/
theorem isCyclicPerm_def {D : Type*} (τ : Equiv.Perm D) :
    IsCyclicPerm τ = ∀ x y : D, τ.SameCycle x y := by rfl

/-- Simp characterization of `IsCyclicPerm`. -/
@[simp] theorem isCyclicPerm_iff {D : Type*} {τ : Equiv.Perm D} :
    IsCyclicPerm τ ↔ ∀ x y : D, τ.SameCycle x y := by exact Iff.rfl

/-- Every permutation on an empty domain is vacuously cyclic. -/
theorem isCyclicPerm_of_isEmpty {D : Type*} [IsEmpty D] (τ : Equiv.Perm D) : IsCyclicPerm τ :=
  fun x ↦ IsEmpty.elim ‹IsEmpty D› x

/-- On a finite nonempty domain, a permutation is cyclic if and only if its orbit count is `1`. -/
theorem isCyclicPerm_iff_orbitCount_eq_one {D : Type*} [Finite D] [Nonempty D]
    {τ : Equiv.Perm D} : IsCyclicPerm τ ↔ TauCeti.orbitCount τ = 1 := by
  rw [isCyclicPerm_iff, ← TauCeti.orbitCount_le_one_iff]
  have hpos := Equiv.Perm.orbitCount_pos τ; omega

/-- Inverting a permutation preserves cyclicity. -/
theorem isCyclicPerm_inv {D : Type*} {τ : Equiv.Perm D} :
    IsCyclicPerm τ⁻¹ ↔ IsCyclicPerm τ := by simp only [isCyclicPerm_iff, Equiv.Perm.sameCycle_inv]

/-- Transporting a permutation across an equivalence preserves cyclicity. -/
theorem isCyclicPerm_permCongr {D D' : Type*} (e : D ≃ D') {τ : Equiv.Perm D} :
    IsCyclicPerm (e.permCongr τ) ↔ IsCyclicPerm τ := by
  have hzpow (k : ℤ) (x : D) : ((e.permCongr τ) ^ k) (e x) = e ((τ ^ k) x) := by
    rw [← Equiv.permCongrHom_coe, ← map_zpow, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
      Equiv.symm_apply_apply]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · obtain ⟨k, hk⟩ := h (e x) (e y); exact ⟨k, e.injective ((hzpow k x).symm.trans hk)⟩
  · obtain ⟨k, hk⟩ := h (e.symm x) (e.symm y)
    exact ⟨k, by simpa [Equiv.apply_symm_apply] using (hzpow k (e.symm x)).trans (congrArg e hk)⟩

/-- Conjugating a permutation preserves cyclicity. -/
theorem isCyclicPerm_conj {D : Type*} (g τ : Equiv.Perm D) :
    IsCyclicPerm (g * τ * g⁻¹) ↔ IsCyclicPerm τ := by
  rw [← Equiv.permCongr_eq_mul, isCyclicPerm_permCongr]

/-- Reversing the order of a product of two permutations preserves cyclicity. -/
theorem isCyclicPerm_mul_comm {D : Type*} (τ₁ τ₂ : Equiv.Perm D) :
    IsCyclicPerm (τ₁ * τ₂) ↔ IsCyclicPerm (τ₂ * τ₁) := by
  have hconj : τ₂ * τ₁ = τ₁⁻¹ * (τ₁ * τ₂) * (τ₁⁻¹)⁻¹ := by group
  rw [hconj, isCyclicPerm_conj]

private theorem permFirstReturn_congr_dec {D : Type*} [Finite D] (τ : Equiv.Perm D)
    (p : D → Prop) (i₁ i₂ : DecidablePred p) :
    @Equiv.Perm.firstReturn D _ τ p i₁ = @Equiv.Perm.firstReturn D _ τ p i₂ := by
  ext x; simp only [Equiv.Perm.coe_firstReturn_apply]
  have ht : @Equiv.Perm.firstReturnTime D _ τ p i₁ x =
      @Equiv.Perm.firstReturnTime D _ τ p i₂ x := by
    rw [@Equiv.Perm.firstReturnTime_eq_iff D _ τ p i₁]
    exact (@Equiv.Perm.firstReturnTime_eq_iff D _ τ p i₂ x _).mp rfl
  rw [ht]

/-- The first-return permutation induced by `τ` on a subset `S` of a finite type `D`. -/
noncomputable def firstReturn {D : Type*} [Finite D] (τ : Equiv.Perm D) (S : Set D) :
    Equiv.Perm {d : D // d ∈ S} :=
  @Equiv.Perm.firstReturn D _ τ (· ∈ S) (Classical.decPred _)

/-- If `τ x` already lies in `S`, then `firstReturn τ S` sends `x` directly to `τ x`. -/
theorem firstReturn_apply_of_mem {D : Type*} [Finite D] {τ : Equiv.Perm D} {S : Set D}
    {x : {d : D // d ∈ S}} (h : τ x.1 ∈ S) : firstReturn τ S x = ⟨τ x.1, h⟩ :=
  @Equiv.Perm.firstReturn_apply_of_apply D _ τ (· ∈ S) (Classical.decPred _) x h

/-- The inverse of `firstReturn τ S` is `firstReturn τ⁻¹ S`. -/
@[simp] theorem firstReturn_inv {D : Type*} [Finite D] (τ : Equiv.Perm D) (S : Set D) :
    (firstReturn τ S)⁻¹ = firstReturn τ⁻¹ S :=
  @Equiv.Perm.inv_firstReturn D _ τ (· ∈ S) (Classical.decPred _)

/-- The first-return restriction of `1` is `1`. -/
@[simp] theorem firstReturn_one {D : Type*} [Finite D] (S : Set D) :
    firstReturn (1 : Equiv.Perm D) S = 1 :=
  @Equiv.Perm.firstReturn_one D _ (· ∈ S) (Classical.decPred _)

/-- Restricting a first-return permutation from `S₁` further to `S₂ ⊆ S₁` agrees with the direct
first-return restriction to `S₂`. -/
theorem firstReturn_nested {D : Type*} [Finite D] (τ : Equiv.Perm D) {S₁ S₂ : Set D}
    (h : S₂ ⊆ S₁) :
    (Equiv.subtypeSubtypeEquivSubtype (p := (· ∈ S₁)) (q := (· ∈ S₂))
        (fun {_} ha ↦ h ha)).permCongr
      (firstReturn (firstReturn τ S₁) {x : {d : D // d ∈ S₁} | x.1 ∈ S₂}) =
      firstReturn τ S₂ := by
  let i₁ : DecidablePred (· ∈ S₁) := Classical.decPred _
  let i₂ : DecidablePred (· ∈ S₂) := Classical.decPred _
  let i₁₂ : DecidablePred (fun x : {d : D // d ∈ S₁} ↦ x.1 ∈ S₂) := fun x ↦ i₂ x.1
  have hdec : firstReturn (firstReturn τ S₁) {x : {d : D // d ∈ S₁} | x.1 ∈ S₂} =
      @Equiv.Perm.firstReturn {d : D // d ∈ S₁} Subtype.finite
        (@Equiv.Perm.firstReturn D _ τ (· ∈ S₁) i₁) (fun x ↦ x.1 ∈ S₂) i₁₂ :=
    permFirstReturn_congr_dec _ _ _ _
  rw [hdec]
  exact @Equiv.Perm.permCongr_firstReturn_firstReturn_of_le D _ τ (· ∈ S₁) (· ∈ S₂) i₁ i₂ h

/-- Two elements of `S` lie in the same cycle of `firstReturn τ S` iff they lie in the same cycle
of `τ`. -/
@[simp] theorem sameCycle_firstReturn_iff {D : Type*} [Finite D] {τ : Equiv.Perm D} {S : Set D}
    {x y : {d : D // d ∈ S}} : (firstReturn τ S).SameCycle x y ↔ τ.SameCycle x.1 y.1 :=
  @Equiv.Perm.sameCycle_firstReturn_iff D _ τ (· ∈ S) (Classical.decPred _) x y

/-- The cycle count of `firstReturn τ S` never exceeds that of `τ`. -/
theorem orbitCount_firstReturn_le {D : Type*} [Finite D] (τ : Equiv.Perm D) (S : Set D) :
    TauCeti.orbitCount (firstReturn τ S) ≤ TauCeti.orbitCount τ := by
  rw [TauCeti.orbitCount_def, TauCeti.orbitCount_def]
  let f : Quotient (Equiv.Perm.SameCycle.setoid (firstReturn τ S)) →
      Quotient (Equiv.Perm.SameCycle.setoid τ) :=
    Quotient.lift (fun x : {d : D // d ∈ S} ↦ Quotient.mk _ x.1)
      (fun _ _ h ↦ Quotient.sound (sameCycle_firstReturn_iff.mp h))
  refine Nat.card_le_card_of_injective f fun q₁ q₂ hq ↦ ?_
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
  exact Quotient.sound (sameCycle_firstReturn_iff.mpr (Quotient.exact hq))

/-- The cycle count of `firstReturn τ S` equals that of `τ` iff every cycle of `τ` meets `S`. -/
theorem orbitCount_firstReturn_eq_iff {D : Type*} [Finite D] (τ : Equiv.Perm D) (S : Set D) :
    TauCeti.orbitCount (firstReturn τ S) = TauCeti.orbitCount τ ↔
      ∀ d : D, ∃ s ∈ S, τ.SameCycle d s := by
  rw [TauCeti.orbitCount_def, TauCeti.orbitCount_def]
  let f : Quotient (Equiv.Perm.SameCycle.setoid (firstReturn τ S)) →
      Quotient (Equiv.Perm.SameCycle.setoid τ) :=
    Quotient.lift (fun x : {d : D // d ∈ S} ↦ Quotient.mk _ x.1)
      (fun _ _ h ↦ Quotient.sound (sameCycle_firstReturn_iff.mp h))
  have hinj : Function.Injective f := fun q₁ q₂ hq ↦ by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨y, rfl⟩ := Quotient.exists_rep q₂
    exact Quotient.sound (sameCycle_firstReturn_iff.mpr (Quotient.exact hq))
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid (firstReturn τ S))) := Fintype.ofFinite _
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid τ)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    show Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid (firstReturn τ S))) =
        Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid τ)) ↔ Function.Bijective f from
      ⟨fun hc ↦ (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hc⟩,
        Fintype.card_of_bijective⟩]
  refine ⟨fun hb d ↦ ?_, fun hS ↦ ⟨hinj, fun q ↦ ?_⟩⟩
  · obtain ⟨q, hq⟩ := hb.2 (Quotient.mk _ d)
    obtain ⟨⟨s, hs⟩, rfl⟩ := Quotient.exists_rep q; exact ⟨s, hs, (Quotient.exact hq).symm⟩
  · obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    obtain ⟨s, hs, hds⟩ := hS d; exact ⟨Quotient.mk _ ⟨s, hs⟩, Quotient.sound hds.symm⟩

/-- When every cycle of `τ` meets `S`, `firstReturn τ S` has the same orbit count as `τ`. -/
theorem orbitCount_firstReturn_eq {D : Type*} [Finite D] {τ : Equiv.Perm D} {S : Set D}
    (hS : ∀ d : D, ∃ s ∈ S, τ.SameCycle d s) :
    TauCeti.orbitCount (firstReturn τ S) = TauCeti.orbitCount τ :=
  (orbitCount_firstReturn_eq_iff τ S).mpr hS

/-- Any first-return restriction of a cyclic permutation is cyclic. -/
theorem IsCyclicPerm.firstReturn {D : Type*} [Finite D] {τ : Equiv.Perm D}
    (hτ : IsCyclicPerm τ) (S : Set D) :
    IsCyclicPerm (Papers.arxiv_2308_13342.firstReturn τ S) :=
  fun x y ↦ sameCycle_firstReturn_iff.mpr (hτ x.1 y.1)

/-- When every cycle of `τ` intersects `S`, `firstReturn τ S` is cyclic iff `τ` is cyclic. -/
theorem isCyclicPerm_firstReturn_iff {D : Type*} [Finite D] {τ : Equiv.Perm D} {S : Set D}
    (hS : ∀ d : D, ∃ s ∈ S, τ.SameCycle d s) :
    IsCyclicPerm (firstReturn τ S) ↔ IsCyclicPerm τ := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ h.firstReturn S⟩
  obtain ⟨sx, hsx, hxs⟩ := hS x; obtain ⟨sy, hsy, hys⟩ := hS y
  exact hxs.trans ((sameCycle_firstReturn_iff.mp (h ⟨sx, hsx⟩ ⟨sy, hsy⟩)).trans hys.symm)

/-! ### Empty-Admitting Map Invariants on `PaperLib.RibbonGraph` -/

/-- The empty combinatorial map in `Type 0`, representing a single isolated vertex with no edges
and one ambient face. -/
@[expose] def emptyMap : PaperLib.RibbonGraph.{0} where
  D := Empty; fintypeD := inferInstance; decidableEqD := inferInstance; rot := 1; edgeRev := 1
  isPerfectMatching_edgeRev := by
    rw [TauCeti.isPerfectMatching_iff]; exact ⟨fun a ↦ a.elim, fun a ↦ a.elim⟩

instance instIsEmptyEmptyMapD : IsEmpty emptyMap.D := Empty.instIsEmpty

/-- Universe-polymorphic empty combinatorial map in `Type u`, representing a single isolated
vertex with no edges and one ambient face. -/
@[expose] def emptyMapUniv : PaperLib.RibbonGraph.{u} where
  D := PEmpty.{u + 1}; fintypeD := inferInstance; decidableEqD := inferInstance
  rot := 1; edgeRev := 1
  isPerfectMatching_edgeRev := by
    rw [TauCeti.isPerfectMatching_iff]; exact ⟨fun a ↦ a.elim, fun a ↦ a.elim⟩

instance instIsEmptyEmptyMapUnivD : IsEmpty emptyMapUniv.{u}.D := PEmpty.instIsEmpty

/-- Number of vertices of a combinatorial map, equal to `1` when `M.D` is empty and
`M.vertexCount` otherwise. -/
noncomputable def mapVertexCount (M : PaperLib.RibbonGraph.{u}) : ℕ :=
  @ite _ (IsEmpty M.D) (Classical.propDecidable _) 1 M.vertexCount

/-- An empty-dart combinatorial map has `1` vertex. -/
@[simp] theorem mapVertexCount_of_isEmpty (M : PaperLib.RibbonGraph.{u}) [IsEmpty M.D] :
    mapVertexCount M = 1 := by simp [mapVertexCount, ‹IsEmpty M.D›]

/-- A nonempty-dart combinatorial map has `M.vertexCount` vertices. -/
@[simp] theorem mapVertexCount_of_nonempty (M : PaperLib.RibbonGraph.{u}) [Nonempty M.D] :
    mapVertexCount M = M.vertexCount := by simp [mapVertexCount]

/-- Every combinatorial map has at least one vertex. -/
theorem mapVertexCount_pos (M : PaperLib.RibbonGraph.{u}) : 0 < mapVertexCount M := by
  by_cases h : IsEmpty M.D
  · simp
  · rw [not_isEmpty_iff] at h
    rw [mapVertexCount_of_nonempty, M.vertexCount_eq_orbitCount]
    exact Equiv.Perm.orbitCount_pos M.rot

/-- Number of faces of a combinatorial map, equal to `1` when `M.D` is empty and `M.faceCount`
otherwise. -/
noncomputable def mapFaceCount (M : PaperLib.RibbonGraph.{u}) : ℕ :=
  @ite _ (IsEmpty M.D) (Classical.propDecidable _) 1 M.faceCount

/-- An empty-dart combinatorial map has `1` face. -/
@[simp] theorem mapFaceCount_of_isEmpty (M : PaperLib.RibbonGraph.{u}) [IsEmpty M.D] :
    mapFaceCount M = 1 := by simp [mapFaceCount, ‹IsEmpty M.D›]

/-- A nonempty-dart combinatorial map has `M.faceCount` faces. -/
@[simp] theorem mapFaceCount_of_nonempty (M : PaperLib.RibbonGraph.{u}) [Nonempty M.D] :
    mapFaceCount M = M.faceCount := by simp [mapFaceCount]

/-- Every combinatorial map has at least one face. -/
theorem mapFaceCount_pos (M : PaperLib.RibbonGraph.{u}) : 0 < mapFaceCount M := by
  by_cases h : IsEmpty M.D
  · simp
  · rw [not_isEmpty_iff] at h
    rw [mapFaceCount_of_nonempty, M.faceCount_eq_orbitCount]
    exact Equiv.Perm.orbitCount_pos M.facePerm

/-- An empty-dart combinatorial map has `0` edges. -/
@[simp] theorem edgeCount_of_isEmpty (M : PaperLib.RibbonGraph.{u}) [IsEmpty M.D] :
    M.edgeCount = 0 := by
  have h := M.two_mul_edgeCount
  rw [Fintype.card_eq_zero] at h
  omega

/-- Euler characteristic `v - e + f` of a combinatorial map under the empty-dart convention. -/
noncomputable def mapEulerChar (M : PaperLib.RibbonGraph.{u}) : ℤ :=
  (mapVertexCount M : ℤ) - M.edgeCount + mapFaceCount M

/-- Definitional expansion of `mapEulerChar`. -/
theorem mapEulerChar_def (M : PaperLib.RibbonGraph.{u}) :
    mapEulerChar M = (mapVertexCount M : ℤ) - M.edgeCount + mapFaceCount M := by rfl

/-- An empty-dart combinatorial map has Euler characteristic `2`. -/
@[simp] theorem mapEulerChar_of_isEmpty (M : PaperLib.RibbonGraph.{u}) [IsEmpty M.D] :
    mapEulerChar M = 2 := by simp [mapEulerChar_def]

/-- On a nonempty-dart map, `mapEulerChar` agrees with `PaperLib.RibbonGraph.eulerChar`. -/
@[simp] theorem mapEulerChar_of_nonempty (M : PaperLib.RibbonGraph.{u}) [Nonempty M.D] :
    mapEulerChar M = M.eulerChar := by simp [mapEulerChar_def, M.eulerChar_def]

/-- The Euler characteristic of any combinatorial map is even. -/
theorem even_mapEulerChar (M : PaperLib.RibbonGraph.{u}) : Even (mapEulerChar M) := by
  by_cases h : IsEmpty M.D
  · exact ⟨1, by simp⟩
  · rw [not_isEmpty_iff] at h
    rw [mapEulerChar_of_nonempty]
    exact M.even_eulerChar

/-- Connectedness of a combinatorial map, defined as pretransitivity of the monodromy group on
darts so that the empty-dart single-vertex map is connected alongside connected nonempty maps. -/
def IsConnectedMap (M : PaperLib.RibbonGraph.{u}) : Prop :=
  MulAction.IsPretransitive M.monodromyGroup M.D

/-- Definitional expansion of `IsConnectedMap`. -/
theorem isConnectedMap_def (M : PaperLib.RibbonGraph.{u}) :
    IsConnectedMap M = MulAction.IsPretransitive M.monodromyGroup M.D := by rfl

/-- Between any two darts of a connected combinatorial map there is a monodromy group element
sending one to the other. -/
theorem IsConnectedMap.exists_smul_eq {M : PaperLib.RibbonGraph.{u}} (hM : IsConnectedMap M)
    (x y : M.D) : ∃ g : M.monodromyGroup, g • x = y := by
  let _ : MulAction.IsPretransitive M.monodromyGroup M.D := hM
  exact MulAction.exists_smul_eq M.monodromyGroup x y

/-- A combinatorial map is connected iff its dart set is empty or it is connected as a nonempty
ribbon graph. -/
theorem isConnectedMap_iff_isEmpty_or_isConnected (M : PaperLib.RibbonGraph.{u}) :
    IsConnectedMap M ↔ IsEmpty M.D ∨ M.IsConnected := by
  rw [isConnectedMap_def, M.isConnected_iff]
  by_cases h : IsEmpty M.D
  · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ ⟨fun x ↦ IsEmpty.elim h x⟩⟩
  · rw [not_isEmpty_iff] at h
    exact ⟨fun hp ↦ Or.inr ⟨h, hp⟩,
      fun hor ↦ hor.elim (fun he ↦ absurd h (not_nonempty_iff.mpr he)) And.right⟩

/-- Every empty-dart combinatorial map is connected. -/
@[simp] theorem isConnectedMap_of_isEmpty (M : PaperLib.RibbonGraph.{u}) [IsEmpty M.D] :
    IsConnectedMap M :=
  (isConnectedMap_iff_isEmpty_or_isConnected M).mpr (Or.inl ‹IsEmpty M.D›)

/-- `emptyMap` is connected. -/
theorem isConnectedMap_emptyMap : IsConnectedMap emptyMap :=
  isConnectedMap_of_isEmpty emptyMap

/-- `emptyMapUniv` is connected. -/
theorem isConnectedMap_emptyMapUniv : IsConnectedMap emptyMapUniv.{u} :=
  isConnectedMap_of_isEmpty emptyMapUniv

/-- Isomorphisms of ribbon graphs preserve `IsConnectedMap`. -/
theorem Iso.isConnectedMap_iff {M N : PaperLib.RibbonGraph.{u}} (f : M.Iso N) :
    IsConnectedMap M ↔ IsConnectedMap N := by
  rw [isConnectedMap_iff_isEmpty_or_isConnected, isConnectedMap_iff_isEmpty_or_isConnected,
    f.dart.isEmpty_congr, f.isConnected_iff]

/-- Isomorphisms of ribbon graphs preserve `mapVertexCount`. -/
theorem Iso.mapVertexCount_eq {M N : PaperLib.RibbonGraph.{u}} (f : M.Iso N) :
    mapVertexCount M = mapVertexCount N := by
  by_cases h : IsEmpty M.D
  · have : IsEmpty N.D := f.dart.isEmpty_congr.mp h; simp
  · rw [not_isEmpty_iff] at h
    have : Nonempty N.D := f.dart.nonempty_congr.mp h
    simp [f.vertexCount_eq]

/-- Isomorphisms of ribbon graphs preserve `mapFaceCount`. -/
theorem Iso.mapFaceCount_eq {M N : PaperLib.RibbonGraph.{u}} (f : M.Iso N) :
    mapFaceCount M = mapFaceCount N := by
  by_cases h : IsEmpty M.D
  · have : IsEmpty N.D := f.dart.isEmpty_congr.mp h; simp
  · rw [not_isEmpty_iff] at h
    have : Nonempty N.D := f.dart.nonempty_congr.mp h
    simp [f.faceCount_eq]

/-- Isomorphisms of ribbon graphs preserve `mapEulerChar`. -/
theorem Iso.mapEulerChar_eq {M N : PaperLib.RibbonGraph.{u}} (f : M.Iso N) :
    mapEulerChar M = mapEulerChar N := by
  simp only [mapEulerChar_def, Iso.mapVertexCount_eq f, f.edgeCount_eq, Iso.mapFaceCount_eq f]

/-- Vertex-cycle partition characterization of connectedness: a nonempty-dart map is connected if
and only if every partition of its vertex cycles into two nonempty disjoint collections is crossed
by the two darts of some edge. -/
theorem isConnectedMap_iff_vertex_partition (M : PaperLib.RibbonGraph.{u}) [Nonempty M.D] :
    IsConnectedMap M ↔
      ∀ C₁ C₂ : Set M.Vertex, C₁.Nonempty → C₂.Nonempty → Disjoint C₁ C₂ →
        C₁ ∪ C₂ = Set.univ → ∃ d : M.D, M.vertexOf d ∈ C₁ ∧ M.vertexOf (M.edgeRev d) ∈ C₂ := by
  constructor
  · intro hconn C₁ C₂ h₁ h₂ hdisj huniv
    by_contra! hno
    obtain ⟨v₁, hv₁⟩ := h₁
    obtain ⟨v₂, hv₂⟩ := h₂
    obtain ⟨d₁, rfl⟩ := M.vertexOf_surjective v₁
    obtain ⟨d₂, rfl⟩ := M.vertexOf_surjective v₂
    have hinv_edge (d : M.D) : M.vertexOf (M.edgeRev d) ∈ C₁ ↔ M.vertexOf d ∈ C₁ := by
      refine ⟨fun h ↦ (huniv ▸ Set.mem_univ _).resolve_right fun hc₂ ↦ ?_,
        fun h ↦ (huniv ▸ Set.mem_univ _).resolve_right (hno d h)⟩
      have := hno (M.edgeRev d) h
      rw [M.edgeRev_apply_apply] at this
      exact this hc₂
    have hinv_mono : ∀ g ∈ M.monodromyGroup, ∀ d : M.D,
        M.vertexOf (g d) ∈ C₁ ↔ M.vertexOf d ∈ C₁ := by
      intro g hg
      rw [M.monodromyGroup_def] at hg
      refine Subgroup.closure_induction (fun ρ hρ d ↦ ?_) (fun _ ↦ Iff.rfl)
        (fun ρ₁ ρ₂ _ _ ih₁ ih₂ d ↦ (ih₁ (ρ₂ d)).trans (ih₂ d))
        (fun ρ _ ih d ↦ by simpa using (ih (ρ⁻¹ d)).symm) hg
      rcases hρ with rfl | rfl
      · rw [M.vertexOf_rot]
      · exact hinv_edge d
    obtain ⟨g, hg⟩ := hconn.exists_smul_eq d₁ d₂
    exact Set.disjoint_left.mp hdisj (hg ▸ (hinv_mono g.1 g.2 d₁).mpr hv₁) hv₂
  · intro hpart
    obtain ⟨d₀⟩ := ‹Nonempty M.D›
    let O : Set M.D := MulAction.orbit M.monodromyGroup d₀
    let C₁ : Set M.Vertex := M.vertexOf '' O
    have hO_iff (d : M.D) : M.vertexOf d ∈ C₁ ↔ d ∈ O := by
      refine ⟨fun ⟨d', hd', hEq⟩ ↦ ?_, fun hd ↦ ⟨d, hd, rfl⟩⟩
      obtain ⟨k, rfl⟩ := M.vertexOf_eq_vertexOf_iff.mp hEq
      obtain ⟨g, rfl⟩ := hd'
      exact ⟨⟨M.rot ^ k, zpow_mem M.rot_mem_monodromyGroup k⟩ * g, rfl⟩
    have hC₂ : C₁ᶜ = ∅ := by
      by_contra hne
      obtain ⟨d, hd₁, hd₂⟩ := hpart C₁ C₁ᶜ ⟨M.vertexOf d₀, d₀, MulAction.mem_orbit_self d₀, rfl⟩
        (Set.nonempty_iff_ne_empty.mpr hne) disjoint_compl_right (Set.union_compl_self C₁)
      obtain ⟨g, rfl⟩ := (hO_iff d).mp hd₁
      exact hd₂ ((hO_iff _).mpr ⟨⟨M.edgeRev, M.edgeRev_mem_monodromyGroup⟩ * g, rfl⟩)
    have hO_univ : ∀ d : M.D, d ∈ O := fun d ↦ by
      rw [← hO_iff, Set.compl_empty_iff.mp hC₂]; exact Set.mem_univ _
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨gx, rfl⟩ := hO_univ x
    obtain ⟨gy, rfl⟩ := hO_univ y
    exact ⟨gy * gx⁻¹, by simp [mul_smul]⟩

/-- Face-cycle partition characterization of connectedness: a nonempty-dart map is connected if
and only if every partition of its face cycles into two nonempty disjoint collections is crossed
by the two darts of some edge. -/
theorem isConnectedMap_iff_face_partition (M : PaperLib.RibbonGraph.{u}) [Nonempty M.D] :
    IsConnectedMap M ↔
      ∀ C₁ C₂ : Set M.Face, C₁.Nonempty → C₂.Nonempty → Disjoint C₁ C₂ →
        C₁ ∪ C₂ = Set.univ → ∃ d : M.D, M.faceOf d ∈ C₁ ∧ M.faceOf (M.edgeRev d) ∈ C₂ := by
  let M' : PaperLib.RibbonGraph.{u} :=
    { D := M.D, fintypeD := M.fintypeD, decidableEqD := M.decidableEqD,
      rot := M.facePerm, edgeRev := M.edgeRev,
      isPerfectMatching_edgeRev := M.isPerfectMatching_edgeRev }
  have hmono : M'.monodromyGroup = M.monodromyGroup := by
    rw [M'.monodromyGroup_def, M.monodromyGroup_def]
    refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact M.monodromyGroup_def ▸ M.facePerm_mem_monodromyGroup
      · exact Set.mem_singleton_iff.mp hx' ▸ Subgroup.subset_closure (Or.inr rfl)
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · have hrot : M.rot = (M.facePerm * M.edgeRev)⁻¹ := by
          rw [M.facePerm_eq_rot_inv_mul_edgeRev, mul_assoc, M.edgeRev_mul_self, mul_one, inv_inv]
        rw [hrot]
        exact inv_mem (mul_mem (Subgroup.subset_closure (Or.inl rfl))
          (Subgroup.subset_closure (Or.inr rfl)))
      · exact Set.mem_singleton_iff.mp hx' ▸ Subgroup.subset_closure (Or.inr rfl)
  have hconn : IsConnectedMap M ↔ IsConnectedMap M' := by
    rw [isConnectedMap_def, isConnectedMap_def, hmono]
  have : Nonempty M'.D := ‹Nonempty M.D›
  exact hconn.trans (isConnectedMap_iff_vertex_partition M')

/-- Combinatorial genus `(2 - mapEulerChar M) / 2` of a map. -/
noncomputable def mapGenus (M : PaperLib.RibbonGraph.{u}) : ℕ :=
  ((2 - mapEulerChar M) / 2).toNat

/-- Definitional expansion of `mapGenus`. -/
theorem mapGenus_def (M : PaperLib.RibbonGraph.{u}) :
    mapGenus M = ((2 - mapEulerChar M) / 2).toNat := by rfl

/-- An empty-dart combinatorial map has genus `0`. -/
@[simp] theorem mapGenus_of_isEmpty (M : PaperLib.RibbonGraph.{u}) [IsEmpty M.D] :
    mapGenus M = 0 := by simp [mapGenus_def]

/-- `emptyMap` has genus `0`. -/
theorem mapGenus_emptyMap : mapGenus emptyMap = 0 := mapGenus_of_isEmpty emptyMap

/-- `emptyMapUniv` has genus `0`. -/
theorem mapGenus_emptyMapUniv : mapGenus emptyMapUniv.{u} = 0 :=
  mapGenus_of_isEmpty emptyMapUniv

/-- On a nonempty-dart map, `mapGenus` agrees with `PaperLib.RibbonGraph.genus`. -/
@[simp] theorem mapGenus_eq_genus (M : PaperLib.RibbonGraph.{u}) [Nonempty M.D] :
    mapGenus M = M.genus := by simp [mapGenus_def, M.genus_def]

/-- Isomorphisms of ribbon graphs preserve `mapGenus`. -/
theorem Iso.mapGenus_eq {M N : PaperLib.RibbonGraph.{u}} (f : M.Iso N) :
    mapGenus M = mapGenus N := by simp only [mapGenus_def, Iso.mapEulerChar_eq f]

/-- Every connected combinatorial map has Euler characteristic at most `2`. -/
theorem IsConnectedMap.mapEulerChar_le_two {M : PaperLib.RibbonGraph.{u}}
    (hM : IsConnectedMap M) : mapEulerChar M ≤ 2 := by
  rcases (isConnectedMap_iff_isEmpty_or_isConnected M).mp hM with hE | hC
  · simp
  · have := (M.isConnected_iff.mp hC).1
    rw [mapEulerChar_of_nonempty]; exact hC.eulerChar_le_two

/-- Integer Euler-genus identity `2 * g = 2 - v + e - f` for a connected combinatorial map. -/
theorem two_mul_mapGenus_eq {M : PaperLib.RibbonGraph.{u}} (hM : IsConnectedMap M) :
    (2 : ℤ) * (mapGenus M : ℤ) = 2 - mapVertexCount M + M.edgeCount - mapFaceCount M := by
  have hle := hM.mapEulerChar_le_two
  obtain ⟨k, hk⟩ := even_mapEulerChar M
  rw [mapGenus_def]
  have hdiv : ((2 - mapEulerChar M) / 2).toNat = (1 - k).toNat := by omega
  rw [hdiv, mapEulerChar_def] at *
  omega

/-- Real Euler-genus formula `g = (2 - v + e - f) / 2` for a connected combinatorial map. -/
theorem mapGenus_cast_real {M : PaperLib.RibbonGraph.{u}} (hM : IsConnectedMap M) :
    (mapGenus M : ℝ) = (2 - mapVertexCount M + M.edgeCount - mapFaceCount M) / 2 := by
  have h : (2 : ℝ) * (mapGenus M : ℝ) =
      2 - (mapVertexCount M : ℝ) + (M.edgeCount : ℝ) - (mapFaceCount M : ℝ) := by
    exact_mod_cast two_mul_mapGenus_eq hM
  rw [← h, mul_div_cancel_left₀ _ two_ne_zero]

/-- A combinatorial map is plane if it is connected and has genus `0`. -/
def IsPlaneMap (M : PaperLib.RibbonGraph.{u}) : Prop :=
  IsConnectedMap M ∧ mapGenus M = 0

/-- Definitional expansion of `IsPlaneMap`. -/
theorem isPlaneMap_def (M : PaperLib.RibbonGraph.{u}) :
    IsPlaneMap M = (IsConnectedMap M ∧ mapGenus M = 0) := by rfl

/-- Simp characterization of `IsPlaneMap`. -/
@[simp] theorem isPlaneMap_iff (M : PaperLib.RibbonGraph.{u}) :
    IsPlaneMap M ↔ IsConnectedMap M ∧ mapGenus M = 0 := by exact Iff.rfl

/-- A combinatorial map is plane iff it is connected and has Euler characteristic `2`. -/
theorem isPlaneMap_iff_mapEulerChar_eq_two (M : PaperLib.RibbonGraph.{u}) :
    IsPlaneMap M ↔ IsConnectedMap M ∧ mapEulerChar M = 2 := by
  rw [isPlaneMap_iff]
  refine ⟨fun ⟨hc, hg⟩ ↦ ⟨hc, ?_⟩, fun ⟨hc, he⟩ ↦ ⟨hc, by simp [mapGenus_def, he]⟩⟩
  have h := two_mul_mapGenus_eq hc
  rw [hg, mapEulerChar_def] at *
  omega

/-- On nonempty-dart maps, `IsPlaneMap` agrees with `PaperLib.RibbonGraph.IsPlanar`. -/
theorem isPlaneMap_iff_isPlanar (M : PaperLib.RibbonGraph.{u}) [Nonempty M.D] :
    IsPlaneMap M ↔ M.IsPlanar := by
  rw [isPlaneMap_iff, isConnectedMap_iff_isEmpty_or_isConnected, mapGenus_eq_genus,
    M.isPlanar_iff]
  simp

/-- A combinatorial map is a bouquet if it has exactly one vertex. -/
def IsBouquet (M : PaperLib.RibbonGraph.{u}) : Prop :=
  mapVertexCount M = 1

/-- Definitional expansion of `IsBouquet`. -/
theorem isBouquet_def (M : PaperLib.RibbonGraph.{u}) :
    IsBouquet M = (mapVertexCount M = 1) := by rfl

/-- Simp characterization of `IsBouquet`. -/
@[simp] theorem isBouquet_iff (M : PaperLib.RibbonGraph.{u}) :
    IsBouquet M ↔ mapVertexCount M = 1 := by exact Iff.rfl

/-- A combinatorial map is a bouquet iff its vertex rotation `rot` is cyclic. -/
theorem isBouquet_iff_isCyclicPerm_rot (M : PaperLib.RibbonGraph.{u}) :
    IsBouquet M ↔ IsCyclicPerm M.rot := by
  by_cases h : IsEmpty M.D
  · exact ⟨fun _ ↦ isCyclicPerm_of_isEmpty M.rot, fun _ ↦ by simp⟩
  · rw [not_isEmpty_iff] at h
    rw [isBouquet_iff, mapVertexCount_of_nonempty, M.vertexCount_eq_orbitCount,
      isCyclicPerm_iff_orbitCount_eq_one]

/-- Every bouquet is a connected combinatorial map. -/
theorem IsBouquet.isConnectedMap {M : PaperLib.RibbonGraph.{u}} (h : IsBouquet M) :
    IsConnectedMap M := by
  rw [isBouquet_iff_isCyclicPerm_rot] at h
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨k, hk⟩ := h x y
  exact ⟨⟨M.rot ^ k, zpow_mem M.rot_mem_monodromyGroup k⟩, hk⟩

/-- A combinatorial map is a quasi-tree if it has exactly one face. -/
def IsQuasiTree (M : PaperLib.RibbonGraph.{u}) : Prop :=
  mapFaceCount M = 1

/-- Definitional expansion of `IsQuasiTree`. -/
theorem isQuasiTree_def (M : PaperLib.RibbonGraph.{u}) :
    IsQuasiTree M = (mapFaceCount M = 1) := by rfl

/-- Simp characterization of `IsQuasiTree`. -/
@[simp] theorem isQuasiTree_iff (M : PaperLib.RibbonGraph.{u}) :
    IsQuasiTree M ↔ mapFaceCount M = 1 := by exact Iff.rfl

/-- A combinatorial map is a quasi-tree iff its face permutation `facePerm` is cyclic. -/
theorem isQuasiTree_iff_isCyclicPerm_facePerm (M : PaperLib.RibbonGraph.{u}) :
    IsQuasiTree M ↔ IsCyclicPerm M.facePerm := by
  by_cases h : IsEmpty M.D
  · exact ⟨fun _ ↦ isCyclicPerm_of_isEmpty M.facePerm, fun _ ↦ by simp⟩
  · rw [not_isEmpty_iff] at h
    rw [isQuasiTree_iff, mapFaceCount_of_nonempty, M.faceCount_eq_orbitCount,
      isCyclicPerm_iff_orbitCount_eq_one]

/-- Every quasi-tree is a connected combinatorial map. -/
theorem IsQuasiTree.isConnectedMap {M : PaperLib.RibbonGraph.{u}} (h : IsQuasiTree M) :
    IsConnectedMap M := by
  rw [isQuasiTree_iff_isCyclicPerm_facePerm] at h
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨k, hk⟩ := h x y
  exact ⟨⟨M.facePerm ^ k, zpow_mem M.facePerm_mem_monodromyGroup k⟩, hk⟩

/-! ### Partial Duals, Chmutov Geometric Dual, Mirror Map, and Induced Submaps -/

/-- The involution `α^A` on darts that acts as `edgeRev` on darts of edges in `A` and fixes all
other darts. -/
def edgeRevRestrict (M : PaperLib.RibbonGraph.{u}) (A : Finset M.Edge) : Equiv.Perm M.D where
  toFun d := if M.edgeOf d ∈ A then M.edgeRev d else d
  invFun d := if M.edgeOf d ∈ A then M.edgeRev d else d
  left_inv d := by
    dsimp only; split_ifs with h₁ h₂
    · exact M.edgeRev_apply_apply d
    · exact absurd (M.edgeOf_edgeRev d ▸ h₁) h₂
    · rfl
  right_inv d := by
    dsimp only; split_ifs with h₁ h₂
    · exact M.edgeRev_apply_apply d
    · exact absurd (M.edgeOf_edgeRev d ▸ h₁) h₂
    · rfl

/-- Evaluation of `edgeRevRestrict M A` at a dart `d`. -/
@[simp] theorem edgeRevRestrict_apply (M : PaperLib.RibbonGraph.{u}) (A : Finset M.Edge)
    (d : M.D) : edgeRevRestrict M A d = if M.edgeOf d ∈ A then M.edgeRev d else d := by rfl

/-- Restricting `edgeRev` to `∅` gives `1`. -/
@[simp] theorem edgeRevRestrict_empty (M : PaperLib.RibbonGraph.{u}) :
    edgeRevRestrict M ∅ = 1 := by ext d; simp

/-- Restricting `edgeRev` to all edges gives `M.edgeRev`. -/
@[simp] theorem edgeRevRestrict_univ (M : PaperLib.RibbonGraph.{u}) :
    edgeRevRestrict M Finset.univ = M.edgeRev := by ext d; simp

/-- `edgeRevRestrict` preserves the underlying edge of every dart. -/
theorem edgeOf_edgeRevRestrict (M : PaperLib.RibbonGraph.{u}) (A : Finset M.Edge)
    (d : M.D) : M.edgeOf (edgeRevRestrict M A d) = M.edgeOf d := by
  rw [edgeRevRestrict_apply]; split_ifs <;> simp

/-- `edgeRevRestrict` is an involution on darts. -/
theorem edgeRevRestrict_apply_apply (M : PaperLib.RibbonGraph.{u}) (A : Finset M.Edge)
    (d : M.D) : edgeRevRestrict M A (edgeRevRestrict M A d) = d :=
  (edgeRevRestrict M A).left_inv d

/-- Squaring `edgeRevRestrict M A` gives `1`. -/
@[simp] theorem edgeRevRestrict_mul_self (M : PaperLib.RibbonGraph.{u}) (A : Finset M.Edge) :
    edgeRevRestrict M A * edgeRevRestrict M A = 1 :=
  Equiv.ext (edgeRevRestrict_apply_apply M A)

/-- `edgeRevRestrict M A` equals its own inverse. -/
@[simp] theorem edgeRevRestrict_inv (M : PaperLib.RibbonGraph.{u}) (A : Finset M.Edge) :
    (edgeRevRestrict M A)⁻¹ = edgeRevRestrict M A :=
  inv_eq_iff_mul_eq_one.mpr (edgeRevRestrict_mul_self M A)

/-- Multiplying two restricted edge-reversal involutions corresponds to symmetric difference of
edge sets. -/
theorem edgeRevRestrict_mul_edgeRevRestrict (M : PaperLib.RibbonGraph.{u})
    (A B : Finset M.Edge) :
    edgeRevRestrict M A * edgeRevRestrict M B = edgeRevRestrict M (symmDiff A B) := by
  ext d
  simp only [Equiv.Perm.mul_apply, edgeRevRestrict_apply, Finset.mem_symmDiff]
  by_cases hA : M.edgeOf d ∈ A <;> by_cases hB : M.edgeOf d ∈ B <;> simp [hA, hB]

/-- The sign of `edgeRevRestrict M A` is `(-1) ^ A.card`. -/
theorem sign_edgeRevRestrict (M : PaperLib.RibbonGraph.{u}) (A : Finset M.Edge) :
    Equiv.Perm.sign (edgeRevRestrict M A) = (-1 : ℤˣ) ^ A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert e B heB ih =>
    have hsymm : insert e B = symmDiff ({e} : Finset M.Edge) B := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim (fun hx ↦ Or.inl ⟨hx, hx ▸ heB⟩)
        (fun hx ↦ Or.inr ⟨hx, fun hxe ↦ heB (hxe ▸ hx)⟩),
        fun h ↦ h.elim (fun ⟨hx, _⟩ ↦ Or.inl hx) (fun ⟨hx, _⟩ ↦ Or.inr hx)⟩
    obtain ⟨d, rfl⟩ := M.edgeOf_surjective e
    have hsingle : edgeRevRestrict M {M.edgeOf d} = Equiv.swap d (M.edgeRev d) := by
      ext x
      simp only [edgeRevRestrict_apply, Finset.mem_singleton]
      rcases eq_or_ne x d with rfl | hxd
      · simp
      · rcases eq_or_ne x (M.edgeRev d) with rfl | hxd'
        · simp [M.edgeRev_apply_apply]
        · have hne : M.edgeOf x ≠ M.edgeOf d :=
            fun h ↦ (M.edgeOf_eq_edgeOf_iff.mp h).elim hxd hxd'
          simp [hne, Equiv.swap_apply_of_ne_of_ne hxd hxd']
    rw [hsymm, ← edgeRevRestrict_mul_edgeRevRestrict, map_mul, hsingle,
      Equiv.Perm.sign_swap (M.edgeRev_ne d).symm, ih, ← hsymm, Finset.card_insert_of_notMem heB,
      pow_add, pow_one, mul_comm]

/-- Chmutov's partial dual `M^A` with respect to an edge subset `A`, retaining the dart set and
edge-reversal involution of `M` while replacing the vertex rotation by `edgeRevRestrict M A * rot`.
Notice `(partialDual M A).Edge` is definitionally `M.Edge`. -/
@[expose] def partialDual (M : PaperLib.RibbonGraph.{u}) (A : Finset M.Edge) :
    PaperLib.RibbonGraph.{u} where
  D := M.D
  fintypeD := M.fintypeD
  decidableEqD := M.decidableEqD
  rot := edgeRevRestrict M A * M.rot
  edgeRev := M.edgeRev
  isPerfectMatching_edgeRev := M.isPerfectMatching_edgeRev

/-- The vertex rotation of `partialDual M A` is `edgeRevRestrict M A * M.rot`. -/
@[simp] theorem rot_partialDual (M : PaperLib.RibbonGraph.{u}) (A : Finset M.Edge) :
    (partialDual M A).rot = edgeRevRestrict M A * M.rot := rfl

/-- The edge-reversal involution of `partialDual M A` is `M.edgeRev`. -/
@[simp] theorem edgeRev_partialDual (M : PaperLib.RibbonGraph.{u}) (A : Finset M.Edge) :
    (partialDual M A).edgeRev = M.edgeRev := rfl

/-- The face permutation of `partialDual M A` is `M.rot⁻¹ * edgeRevRestrict M Aᶜ`. -/
theorem facePerm_partialDual (M : PaperLib.RibbonGraph.{u}) (A : Finset M.Edge) :
    (partialDual M A).facePerm = M.rot⁻¹ * edgeRevRestrict M Aᶜ := by
  have hcompl : symmDiff A Finset.univ = Aᶜ := by ext e; simp [Finset.mem_symmDiff]
  refine ((partialDual M A).facePerm_eq_rot_inv_mul_edgeRev).trans ?_
  change (edgeRevRestrict M A * M.rot)⁻¹ * M.edgeRev = M.rot⁻¹ * edgeRevRestrict M Aᶜ
  rw [mul_inv_rev, edgeRevRestrict_inv, mul_assoc, ← edgeRevRestrict_univ,
    edgeRevRestrict_mul_edgeRevRestrict, hcompl]

/-- Partial dual with respect to `∅` is the original map. -/
@[simp] theorem partialDual_empty (M : PaperLib.RibbonGraph.{u}) : partialDual M ∅ = M := by
  cases M; simp [partialDual]

/-- Iterating partial duality on `A` and then `B` equals taking the partial dual on `symmDiff A B`.
-/
theorem partialDual_partialDual (M : PaperLib.RibbonGraph.{u}) (A B : Finset M.Edge) :
    partialDual (partialDual M A) B = partialDual M (symmDiff A B) := by
  have hrot : ((partialDual (partialDual M A) B).rot : Equiv.Perm M.D) =
      edgeRevRestrict M (symmDiff A B) * M.rot := by
    let αB : Equiv.Perm M.D := edgeRevRestrict (partialDual M A) B
    have hB : αB = edgeRevRestrict M B := by ext d; rfl
    change αB * (edgeRevRestrict M A * M.rot) = _
    rw [hB, ← mul_assoc, edgeRevRestrict_mul_edgeRevRestrict, symmDiff_comm]
  rcases M with ⟨D, fD, dD, rot, edgeRev, hpm⟩
  exact congrArg (fun r : Equiv.Perm D ↦ PaperLib.RibbonGraph.mk D fD dD r edgeRev hpm) hrot

/-- Forming the partial dual with respect to `A` twice recovers `M`. -/
@[simp] theorem partialDual_involutive (M : PaperLib.RibbonGraph.{u}) (A : Finset M.Edge) :
    partialDual (partialDual M A) A = M := by
  refine (partialDual_partialDual M A A).trans ?_
  rw [symmDiff_self, Finset.bot_eq_empty, partialDual_empty]

private theorem orbitRel_partialDual_iff (M : PaperLib.RibbonGraph.{u}) (A : Finset M.Edge)
    (x y : M.D) :
    MulAction.orbitRel (partialDual M A).monodromyGroup (partialDual M A).D x y ↔
      MulAction.orbitRel M.monodromyGroup M.D x y := by
  have hfwd : ∀ τ ∈ Subgroup.closure ({edgeRevRestrict M A * M.rot, M.edgeRev} : Set (Perm M.D)),
      ∀ z : M.D, MulAction.orbitRel M.monodromyGroup M.D (τ z) z := by
    intro τ hτ
    refine Subgroup.closure_induction (fun ρ hρ z ↦ ?_) (fun z ↦ ⟨1, rfl⟩)
      (fun ρ₁ ρ₂ _ _ ih₁ ih₂ z ↦ (MulAction.orbitRel M.monodromyGroup M.D).trans (ih₁ (ρ₂ z))
        (ih₂ z))
      (fun ρ _ ih z ↦ ?_) hτ
    · rcases hρ with rfl | rfl
      · by_cases hA : M.edgeOf (M.rot z) ∈ A
        · refine ⟨⟨M.edgeRev * M.rot,
            mul_mem M.edgeRev_mem_monodromyGroup M.rot_mem_monodromyGroup⟩, ?_⟩
          change M.edgeRev (M.rot z) = edgeRevRestrict M A (M.rot z); simp [hA]
        · refine ⟨⟨M.rot, M.rot_mem_monodromyGroup⟩, ?_⟩
          change M.rot z = edgeRevRestrict M A (M.rot z); simp [hA]
      · exact ⟨⟨M.edgeRev, M.edgeRev_mem_monodromyGroup⟩, rfl⟩
    · have h := ih (ρ⁻¹ z)
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
      exact (MulAction.orbitRel M.monodromyGroup M.D).symm h
  have hbwd : ∀ τ ∈ Subgroup.closure ({M.rot, M.edgeRev} : Set (Perm M.D)),
      ∀ z : M.D,
        MulAction.orbitRel (partialDual M A).monodromyGroup (partialDual M A).D (τ z) z := by
    intro τ hτ
    refine Subgroup.closure_induction (fun ρ hρ z ↦ ?_) (fun z ↦ ⟨1, rfl⟩)
      (fun ρ₁ ρ₂ _ _ ih₁ ih₂ z ↦
        (MulAction.orbitRel (partialDual M A).monodromyGroup (partialDual M A).D).trans
          (ih₁ (ρ₂ z)) (ih₂ z))
      (fun ρ _ ih z ↦ ?_) hτ
    · rcases hρ with rfl | rfl
      · by_cases hA : M.edgeOf (M.rot z) ∈ A
        · refine ⟨⟨(partialDual M A).edgeRev * (partialDual M A).rot,
            mul_mem (partialDual M A).edgeRev_mem_monodromyGroup
              (partialDual M A).rot_mem_monodromyGroup⟩, ?_⟩
          change M.edgeRev (edgeRevRestrict M A (M.rot z)) = M.rot z; simp [hA]
        · refine ⟨⟨(partialDual M A).rot, (partialDual M A).rot_mem_monodromyGroup⟩, ?_⟩
          change edgeRevRestrict M A (M.rot z) = M.rot z; simp [hA]
      · exact ⟨⟨(partialDual M A).edgeRev, (partialDual M A).edgeRev_mem_monodromyGroup⟩, rfl⟩
    · have h := ih (ρ⁻¹ z)
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
      exact (MulAction.orbitRel (partialDual M A).monodromyGroup (partialDual M A).D).symm h
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · have hmem : (g.1 : Perm M.D) ∈ Subgroup.closure {edgeRevRestrict M A * M.rot, M.edgeRev} :=
      SetLike.ext_iff.mp (partialDual M A).monodromyGroup_def g.1 |>.mp g.2
    exact (hg : (g.1 : Perm M.D) y = x) ▸ hfwd g.1 hmem y
  · have hmem : g.1 ∈ Subgroup.closure {M.rot, M.edgeRev} :=
      SetLike.ext_iff.mp M.monodromyGroup_def g.1 |>.mp g.2
    exact (hg : g.1 y = x) ▸ hbwd g.1 hmem y

/-- Partial duality preserves the monodromy orbit relation on darts. -/
theorem orbitRel_partialDual (M : PaperLib.RibbonGraph.{u}) (A : Finset M.Edge) :
    MulAction.orbitRel (partialDual M A).monodromyGroup (partialDual M A).D =
      MulAction.orbitRel M.monodromyGroup M.D :=
  Setoid.ext (orbitRel_partialDual_iff M A)

/-- Partial duality preserves connectedness of combinatorial maps. -/
@[simp] theorem isConnectedMap_partialDual_iff (M : PaperLib.RibbonGraph.{u}) (A : Finset M.Edge) :
    IsConnectedMap (partialDual M A) ↔ IsConnectedMap M := by
  rw [isConnectedMap_def, isConnectedMap_def]
  exact ⟨fun ⟨h⟩ ↦ ⟨fun x y ↦ (orbitRel_partialDual_iff M A y x).mp (h x y)⟩,
    fun ⟨h⟩ ↦ ⟨fun x y ↦ (orbitRel_partialDual_iff M A y x).mpr (h x y)⟩⟩

/-- The geometric dual `M^* = M^E` of a combinatorial map `M`. -/
@[expose] def chmutovDual (M : PaperLib.RibbonGraph.{u}) : PaperLib.RibbonGraph.{u} :=
  partialDual M Finset.univ

/-- Definitional expansion of `chmutovDual`. -/
theorem chmutovDual_def (M : PaperLib.RibbonGraph.{u}) :
    chmutovDual M = partialDual M Finset.univ := rfl

/-- The vertex rotation of `chmutovDual M` is `M.edgeRev * M.rot`. -/
@[simp] theorem rot_chmutovDual (M : PaperLib.RibbonGraph.{u}) :
    (chmutovDual M).rot = M.edgeRev * M.rot := by
  change edgeRevRestrict M Finset.univ * M.rot = M.edgeRev * M.rot; rw [edgeRevRestrict_univ]

/-- The vertex rotation of `chmutovDual M` equals `M.facePerm⁻¹`. -/
theorem rot_chmutovDual_eq_facePerm_inv (M : PaperLib.RibbonGraph.{u}) :
    (chmutovDual M).rot = M.facePerm⁻¹ :=
  (rot_chmutovDual M).trans (by rw [M.facePerm_def, inv_inv])

/-- The edge-reversal involution of `chmutovDual M` is `M.edgeRev`. -/
@[simp] theorem edgeRev_chmutovDual (M : PaperLib.RibbonGraph.{u}) :
    (chmutovDual M).edgeRev = M.edgeRev := rfl

/-- The face permutation of `chmutovDual M` is `M.rot⁻¹`. -/
@[simp] theorem facePerm_chmutovDual (M : PaperLib.RibbonGraph.{u}) :
    (chmutovDual M).facePerm = M.rot⁻¹ := by
  refine (facePerm_partialDual M Finset.univ).trans ?_
  rw [Finset.compl_univ, edgeRevRestrict_empty, mul_one]

/-- Forming `chmutovDual` twice recovers `M` on the nose. -/
@[simp] theorem chmutovDual_chmutovDual (M : PaperLib.RibbonGraph.{u}) :
    chmutovDual (chmutovDual M) = M := partialDual_involutive M Finset.univ

/-- The vertex count of `chmutovDual M` equals the face count of `M`. -/
@[simp] theorem mapVertexCount_chmutovDual (M : PaperLib.RibbonGraph.{u}) :
    mapVertexCount (chmutovDual M) = mapFaceCount M := by
  by_cases h : IsEmpty M.D
  · have : IsEmpty (chmutovDual M).D := h; simp
  · rw [not_isEmpty_iff] at h
    have : Nonempty (chmutovDual M).D := h
    rw [mapVertexCount_of_nonempty, mapFaceCount_of_nonempty,
      (chmutovDual M).vertexCount_eq_orbitCount, M.faceCount_eq_orbitCount]
    change TauCeti.orbitCount (edgeRevRestrict M Finset.univ * M.rot) =
      TauCeti.orbitCount M.facePerm
    rw [edgeRevRestrict_univ, M.facePerm_def, Equiv.Perm.orbitCount_inv]

/-- The face count of `chmutovDual M` equals the vertex count of `M`. -/
@[simp] theorem mapFaceCount_chmutovDual (M : PaperLib.RibbonGraph.{u}) :
    mapFaceCount (chmutovDual M) = mapVertexCount M := by
  simpa using (mapVertexCount_chmutovDual (chmutovDual M)).symm

/-- `chmutovDual M` has the same edge count as `M`. -/
@[simp] theorem edgeCount_chmutovDual (M : PaperLib.RibbonGraph.{u}) :
    (chmutovDual M).edgeCount = M.edgeCount := rfl

/-- `chmutovDual M` has the same Euler characteristic as `M`. -/
@[simp] theorem mapEulerChar_chmutovDual (M : PaperLib.RibbonGraph.{u}) :
    mapEulerChar (chmutovDual M) = mapEulerChar M := by
  simp only [mapEulerChar_def, mapVertexCount_chmutovDual, edgeCount_chmutovDual,
    mapFaceCount_chmutovDual]; ring

/-- `chmutovDual M` has the same genus as `M`. -/
@[simp] theorem mapGenus_chmutovDual (M : PaperLib.RibbonGraph.{u}) :
    mapGenus (chmutovDual M) = mapGenus M := by simp [mapGenus_def]

/-- `chmutovDual M` is connected iff `M` is connected. -/
@[simp] theorem isConnectedMap_chmutovDual_iff (M : PaperLib.RibbonGraph.{u}) :
    IsConnectedMap (chmutovDual M) ↔ IsConnectedMap M :=
  isConnectedMap_partialDual_iff M Finset.univ

/-- `chmutovDual M` is a plane map iff `M` is a plane map. -/
theorem isPlaneMap_chmutovDual_iff (M : PaperLib.RibbonGraph.{u}) :
    IsPlaneMap (chmutovDual M) ↔ IsPlaneMap M := by simp [IsPlaneMap]

/-- Surface-orientation reversal of a combinatorial map `M = [σ, α, σ⁻¹α]`, yielding
`mirrorMap M = [σ⁻¹, α, σα]` on `M.D`. -/
@[expose] def mirrorMap (M : PaperLib.RibbonGraph.{u}) : PaperLib.RibbonGraph.{u} where
  D := M.D; fintypeD := M.fintypeD; decidableEqD := M.decidableEqD
  rot := M.rot⁻¹; edgeRev := M.edgeRev; isPerfectMatching_edgeRev := M.isPerfectMatching_edgeRev

/-- The vertex rotation of `mirrorMap M` is `M.rot⁻¹`. -/
@[simp] theorem rot_mirrorMap (M : PaperLib.RibbonGraph.{u}) : (mirrorMap M).rot = M.rot⁻¹ := rfl

/-- The edge-reversal involution of `mirrorMap M` is `M.edgeRev`. -/
@[simp] theorem edgeRev_mirrorMap (M : PaperLib.RibbonGraph.{u}) :
    (mirrorMap M).edgeRev = M.edgeRev := rfl

/-- The face permutation of `mirrorMap M` is `M.rot * M.edgeRev`. -/
theorem facePerm_mirrorMap (M : PaperLib.RibbonGraph.{u}) :
    (mirrorMap M).facePerm = M.rot * M.edgeRev := by
  refine ((mirrorMap M).facePerm_eq_rot_inv_mul_edgeRev).trans ?_
  change M.rot⁻¹⁻¹ * M.edgeRev = M.rot * M.edgeRev; rw [inv_inv]

/-- Reversing surface orientation twice recovers `M` on the nose. -/
@[simp] theorem mirrorMap_mirrorMap (M : PaperLib.RibbonGraph.{u}) :
    mirrorMap (mirrorMap M) = M := by
  rcases M with ⟨D, fD, dD, rot, edgeRev, hpm⟩
  exact congrArg (fun r : Equiv.Perm D ↦ PaperLib.RibbonGraph.mk D fD dD r edgeRev hpm)
    (inv_inv rot)

/-- `mirrorMap M` has the same monodromy group as `M`. -/
@[simp] theorem monodromyGroup_mirrorMap (M : PaperLib.RibbonGraph.{u}) :
    (mirrorMap M).monodromyGroup = M.monodromyGroup := by
  refine ((mirrorMap M).monodromyGroup_def).trans ?_
  change Subgroup.closure {M.rot⁻¹, M.edgeRev} = M.monodromyGroup
  rw [M.monodromyGroup_def]
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact inv_mem (Subgroup.subset_closure (Or.inl rfl))
    · exact Set.mem_singleton_iff.mp hx' ▸ Subgroup.subset_closure (Or.inr rfl)
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · rw [← inv_inv M.rot]; exact inv_mem (Subgroup.subset_closure (Or.inl rfl))
    · exact Set.mem_singleton_iff.mp hx' ▸ Subgroup.subset_closure (Or.inr rfl)

/-- `mirrorMap M` is connected iff `M` is connected. -/
@[simp] theorem isConnectedMap_mirrorMap_iff (M : PaperLib.RibbonGraph.{u}) :
    IsConnectedMap (mirrorMap M) ↔ IsConnectedMap M := by
  have hmem (g : Equiv.Perm M.D) : g ∈ (mirrorMap M).monodromyGroup ↔ g ∈ M.monodromyGroup :=
    SetLike.ext_iff.mp (monodromyGroup_mirrorMap M) g
  rw [isConnectedMap_def, isConnectedMap_def]
  refine ⟨fun ⟨h⟩ ↦ ⟨fun x y ↦ ?_⟩, fun ⟨h⟩ ↦ ⟨fun x y ↦ ?_⟩⟩
  · obtain ⟨g, hg⟩ := h x y; exact ⟨⟨g.1, (hmem g.1).mp g.2⟩, hg⟩
  · obtain ⟨g, hg⟩ := h x y; exact ⟨⟨g.1, (hmem g.1).mpr g.2⟩, hg⟩

/-- `mirrorMap M` has the same vertex count as `M`. -/
@[simp] theorem mapVertexCount_mirrorMap (M : PaperLib.RibbonGraph.{u}) :
    mapVertexCount (mirrorMap M) = mapVertexCount M := by
  by_cases h : IsEmpty M.D
  · have : IsEmpty (mirrorMap M).D := h; simp
  · rw [not_isEmpty_iff] at h
    have : Nonempty (mirrorMap M).D := h
    rw [mapVertexCount_of_nonempty, mapVertexCount_of_nonempty,
      (mirrorMap M).vertexCount_eq_orbitCount, M.vertexCount_eq_orbitCount]
    exact Equiv.Perm.orbitCount_inv M.rot

/-- `mirrorMap M` is a bouquet iff `M` is a bouquet. -/
theorem isBouquet_mirrorMap_iff (M : PaperLib.RibbonGraph.{u}) :
    IsBouquet (mirrorMap M) ↔ IsBouquet M := by simp [IsBouquet]

/-- Restricted edge reversal on `mirrorMap M` is identical to `edgeRevRestrict M`. -/
@[simp] theorem edgeRevRestrict_mirrorMap (M : PaperLib.RibbonGraph.{u}) (A : Finset M.Edge) :
    edgeRevRestrict (mirrorMap M) A = edgeRevRestrict M A := by ext d; rfl

/-- Vertex rotation of `partialDual (mirrorMap M) T` conjugated by `edgeRevRestrict M T`. -/
theorem rot_partialDual_mirrorMap (M : PaperLib.RibbonGraph.{u}) (T : Finset M.Edge) :
    (partialDual (mirrorMap M) T).rot =
      edgeRevRestrict M T * (edgeRevRestrict M T * M.rot)⁻¹ * edgeRevRestrict M T := by
  let αT : Equiv.Perm M.D := edgeRevRestrict (mirrorMap M) T
  have heq : αT = edgeRevRestrict M T := by ext d; rfl
  change αT * M.rot⁻¹ =
    edgeRevRestrict M T * (edgeRevRestrict M T * M.rot)⁻¹ * edgeRevRestrict M T
  simp only [heq, mul_inv_rev, edgeRevRestrict_inv, mul_assoc, edgeRevRestrict_mul_self, mul_one]

/-- The submap `M[A]` induced by an edge subset `A`, formed on the darts of edges in `A` via
first-return vertex rotation and restricted edge reversal. -/
@[expose] noncomputable def inducedSubmap (M : PaperLib.RibbonGraph.{u}) (A : Finset M.Edge) :
    PaperLib.RibbonGraph.{u} where
  D := {d : M.D // M.edgeOf d ∈ A}; fintypeD := Subtype.fintype _; decidableEqD := inferInstance
  rot := firstReturn M.rot {d : M.D | M.edgeOf d ∈ A}
  edgeRev := M.edgeRev.subtypePerm (fun d ↦ by rw [M.edgeOf_edgeRev])
  isPerfectMatching_edgeRev := by
    rw [TauCeti.isPerfectMatching_iff]
    exact ⟨fun d ↦ Subtype.ext (M.edgeRev_apply_apply d.1),
      fun d h ↦ M.edgeRev_ne d.1 (congrArg Subtype.val h)⟩

/-- Vertex rotation of `inducedSubmap M A`. -/
@[simp] theorem rot_inducedSubmap (M : PaperLib.RibbonGraph.{u}) (A : Finset M.Edge) :
    (inducedSubmap M A).rot = firstReturn M.rot {d : M.D | M.edgeOf d ∈ A} := rfl

/-- Action of `edgeRev` on a dart of `inducedSubmap M A`. -/
@[simp] theorem coe_edgeRev_inducedSubmap (M : PaperLib.RibbonGraph.{u}) (A : Finset M.Edge)
    (d : (inducedSubmap M A).D) : ((inducedSubmap M A).edgeRev d).1 = M.edgeRev d.1 := rfl

/-- Canonical equivalence between the edges of `inducedSubmap M A` and `{e : M.Edge // e ∈ A}`. -/
noncomputable def inducedSubmapEdgeEquiv (M : PaperLib.RibbonGraph.{u}) (A : Finset M.Edge) :
    (inducedSubmap M A).Edge ≃ {e : M.Edge // e ∈ A} := by
  refine Equiv.ofBijective
    (Quotient.lift (fun d : (inducedSubmap M A).D ↦ (⟨M.edgeOf d.1, d.2⟩ : {e : M.Edge // e ∈ A}))
      (fun d₁ d₂ h ↦ ?_))
    ⟨fun e₁ e₂ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · rcases ((inducedSubmap M A).involutive_edgeRev.sameCycle_iff d₁ d₂).mp h with rfl | hrev
    · rfl
    · apply Subtype.ext
      dsimp only [inducedSubmap] at d₁ d₂ hrev ⊢
      have hc : d₁.1 = M.edgeRev d₂.1 := congrArg Subtype.val hrev
      rw [hc, M.edgeOf_edgeRev]
  · obtain ⟨d₁, rfl⟩ := Quotient.exists_rep e₁; obtain ⟨d₂, rfl⟩ := Quotient.exists_rep e₂
    rcases M.edgeOf_eq_edgeOf_iff.mp (congrArg Subtype.val h) with hd | hd
    · exact congrArg Quotient.mk'' (Subtype.ext hd)
    · exact Quotient.sound (((inducedSubmap M A).involutive_edgeRev.sameCycle_iff d₁ d₂).mpr
        (Or.inr (Subtype.ext hd)))
  · obtain ⟨d, rfl⟩ := M.edgeOf_surjective e; exact ⟨(inducedSubmap M A).edgeOf ⟨d, he⟩, rfl⟩

/-- `inducedSubmapEdgeEquiv` maps the edge of a submap dart `d` to `⟨M.edgeOf d.1, d.2⟩`. -/
@[simp] theorem inducedSubmapEdgeEquiv_edgeOf (M : PaperLib.RibbonGraph.{u}) (A : Finset M.Edge)
    (d : (inducedSubmap M A).D) :
    inducedSubmapEdgeEquiv M A ((inducedSubmap M A).edgeOf d) = ⟨M.edgeOf d.1, d.2⟩ := by rfl

/-- The number of edges of `inducedSubmap M A` is `A.card`. -/
@[simp] theorem edgeCount_inducedSubmap (M : PaperLib.RibbonGraph.{u}) (A : Finset M.Edge) :
    (inducedSubmap M A).edgeCount = A.card := by
  rw [(inducedSubmap M A).edgeCount_def, Fintype.card_congr (inducedSubmapEdgeEquiv M A),
    Fintype.card_coe]

/-- Taking an induced submap of `inducedSubmap M A` on `B ⊆ A` is naturally isomorphic to
`inducedSubmap M B`. -/
noncomputable def inducedSubmap_inducedSubmap (M : PaperLib.RibbonGraph.{u})
    {A B : Finset M.Edge} (hBA : B ⊆ A) :
    (inducedSubmap (inducedSubmap M A)
      (Finset.univ.filter fun e ↦ (inducedSubmapEdgeEquiv M A e).1 ∈ B)).Iso
      (inducedSubmap M B) := by
  let B' : Finset (inducedSubmap M A).Edge :=
    Finset.univ.filter fun e ↦ (inducedSubmapEdgeEquiv M A e).1 ∈ B
  have hmem (x : (inducedSubmap M A).D) :
      (inducedSubmap M A).edgeOf x ∈ B' ↔ M.edgeOf x.1 ∈ B := by simp [B']
  let e₁ : (inducedSubmap (inducedSubmap M A) B').D ≃
      {x : (inducedSubmap M A).D // M.edgeOf x.1 ∈ B} :=
    Equiv.subtypeEquivRight hmem
  let e₂ : {x : (inducedSubmap M A).D // M.edgeOf x.1 ∈ B} ≃ (inducedSubmap M B).D :=
    Equiv.subtypeSubtypeEquivSubtype (p := (fun d : M.D ↦ M.edgeOf d ∈ A))
      (q := (fun d : M.D ↦ M.edgeOf d ∈ B)) (fun {_} hd ↦ hBA hd)
  refine { dart := e₁.trans e₂, map_rot := fun x ↦ ?_, map_edgeRev := fun _ ↦ rfl }
  have hnest := firstReturn_nested M.rot (S₁ := {d : M.D | M.edgeOf d ∈ A})
    (S₂ := {d : M.D | M.edgeOf d ∈ B}) (fun _ hd ↦ hBA hd)
  let σ₀ := (inducedSubmap (inducedSubmap M A) B').rot
  let σ₁ := firstReturn (firstReturn M.rot {d : M.D | M.edgeOf d ∈ A})
    {x : {d : M.D // M.edgeOf d ∈ A} | M.edgeOf x.1 ∈ B}
  have hcong : e₁.permCongr σ₀ = σ₁ := by
    let iB' : DecidablePred (fun x : (inducedSubmap M A).D ↦ (inducedSubmap M A).edgeOf x ∈ B') :=
      Classical.decPred _
    let iB : DecidablePred (fun x : (inducedSubmap M A).D ↦ M.edgeOf x.1 ∈ B) :=
      Classical.decPred _
    have hp := @Equiv.Perm.permCongr_firstReturn (inducedSubmap M A).D _ (inducedSubmap M A).D _
      (Equiv.refl _) (inducedSubmap M A).rot _ iB' _ iB hmem
    have he₁ : (Equiv.refl (inducedSubmap M A).D).subtypeEquiv hmem = e₁ := by ext; rfl
    have hrefl : (Equiv.refl (inducedSubmap M A).D).permCongr (inducedSubmap M A).rot =
        (inducedSubmap M A).rot := by ext; rfl
    rw [hrefl, he₁] at hp; exact hp
  apply Subtype.ext
  let y := e₁ x
  have h1 : (σ₀ x).1.1 = (σ₁ y).1.1 := by
    have hc := Equiv.congr_fun hcong y
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hc
    exact congrArg (fun z ↦ z.1.1) hc
  have h2 : (σ₁ y).1.1 = ((firstReturn M.rot {d : M.D | M.edgeOf d ∈ B}) (e₂ y)).1 :=
    congrArg (fun τ ↦ (τ (e₂ y)).1) hnest
  exact h1.trans h2

/-- The face permutation of `(partialDual M S)[Sᶜ]` equals the first-return restriction of
`M.facePerm` to the darts of `Sᶜ`. -/
theorem facePerm_inducedSubmap_partialDual_compl (M : PaperLib.RibbonGraph.{u})
    (S : Finset M.Edge) :
    (inducedSubmap (partialDual M S) Sᶜ).facePerm =
      firstReturn M.facePerm {d : M.D | M.edgeOf d ∈ Sᶜ} := by
  let D₀ : Set M.D := {d : M.D | M.edgeOf d ∈ Sᶜ}
  let i₀ : DecidablePred (· ∈ D₀) := Classical.decPred _
  let ψ : Equiv.Perm M.D := M.rot⁻¹ * edgeRevRestrict M S
  have hrot_inv : ((inducedSubmap (partialDual M S) Sᶜ).rot⁻¹ : Perm {d : M.D // d ∈ D₀}) =
      firstReturn ψ D₀ := by
    have hrot : ((inducedSubmap (partialDual M S) Sᶜ).rot : Perm {d : M.D // d ∈ D₀}) =
        firstReturn (edgeRevRestrict M S * M.rot) D₀ := by
      let ρS : Perm M.D := (partialDual M S).rot
      have hS : ρS = edgeRevRestrict M S * M.rot := by ext d; rfl
      exact congrArg (fun τ : Perm M.D ↦ firstReturn τ D₀) hS
    rw [hrot, firstReturn_inv,
      show (edgeRevRestrict M S * M.rot)⁻¹ = ψ by rw [mul_inv_rev, edgeRevRestrict_inv]]
  refine Equiv.ext fun u ↦ Subtype.ext ?_
  let u₀ : {d : M.D // d ∈ D₀} := ⟨u.1, u.2⟩
  let t : {d : M.D // d ∈ D₀} := ⟨M.edgeRev u₀.1, by
    change M.edgeOf (M.edgeRev u₀.1) ∈ Sᶜ; rw [M.edgeOf_edgeRev]; exact u₀.2⟩
  have hlhs : ((inducedSubmap (partialDual M S) Sᶜ).facePerm u).1 = (firstReturn ψ D₀ t).1 := by
    have hf :=
      Equiv.congr_fun (inducedSubmap (partialDual M S) Sᶜ).facePerm_eq_rot_inv_mul_edgeRev u
    exact (congrArg Subtype.val hf).trans
      (congrArg (fun τ : Perm {d : M.D // d ∈ D₀} ↦ (τ t).1) hrot_inv)
  have hrhs : ((firstReturn M.facePerm D₀) u₀).1 =
      (@Equiv.Perm.firstReturn M.D _ M.facePerm (· ∈ D₀) i₀ u₀).1 := rfl
  change ((inducedSubmap (partialDual M S) Sᶜ).facePerm u).1 = ((firstReturn M.facePerm D₀) u₀).1
  rw [hlhs, hrhs]
  change ((@Equiv.Perm.firstReturn M.D _ ψ (· ∈ D₀) i₀ t : {d : M.D // d ∈ D₀}) : M.D) = _
  simp only [Equiv.Perm.coe_firstReturn_apply]
  let r := @Equiv.Perm.firstReturnTime M.D _ M.facePerm (· ∈ D₀) i₀ u₀
  have hr_pos : 0 < r := @Equiv.Perm.firstReturnTime_pos M.D _ M.facePerm (· ∈ D₀) i₀ u₀
  have hr_mem : (M.facePerm ^ r) u₀.1 ∈ D₀ :=
    @Equiv.Perm.pow_firstReturnTime_apply_prop M.D _ M.facePerm (· ∈ D₀) i₀ u₀
  have hr_lt : ∀ k, 0 < k → k < r → (M.facePerm ^ k) u₀.1 ∉ D₀ := fun k hk₀ hk ↦
    @Equiv.Perm.not_prop_pow_apply_of_lt_firstReturnTime M.D _ M.facePerm (· ∈ D₀) i₀ u₀ k hk₀ hk
  have hpow : ∀ k, 0 < k → k ≤ r → (ψ ^ k) t.1 = (M.facePerm ^ k) u₀.1 := by
    intro k hk₀ hkr
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀.ne'
    induction m with
    | zero =>
      have hu : M.edgeOf (M.edgeRev u₀.1) ∉ S := by
        rw [M.edgeOf_edgeRev]; exact Finset.mem_compl.mp u₀.2
      simp only [pow_one, ψ, t, Equiv.Perm.mul_apply, edgeRevRestrict_apply, hu, ↓reduceIte]
      rw [M.facePerm_eq_rot_inv_mul_edgeRev]; rfl
    | succ m ih =>
      have hm_lt : m + 1 < r := Nat.lt_of_succ_le hkr
      have hnot : (M.facePerm ^ (m + 1)) u₀.1 ∉ D₀ := hr_lt (m + 1) (Nat.succ_pos m) hm_lt
      have hmemS : M.edgeOf ((M.facePerm ^ (m + 1)) u₀.1) ∈ S := by
        by_contra hns; exact hnot (Finset.mem_compl.mpr hns)
      rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.succ_pos m) hm_lt.le]
      simp only [ψ, Equiv.Perm.mul_apply, edgeRevRestrict_apply, hmemS, ↓reduceIte]
      rw [pow_succ' M.facePerm (m + 1), M.facePerm_eq_rot_inv_mul_edgeRev]; rfl
  have htime : @Equiv.Perm.firstReturnTime M.D _ ψ (· ∈ D₀) i₀ t = r := by
    rw [@Equiv.Perm.firstReturnTime_eq_iff M.D _ ψ (· ∈ D₀) i₀]
    refine ⟨hr_pos, ?_, fun k hk₀ hk ↦ ?_⟩
    · rw [hpow r hr_pos le_rfl]; exact hr_mem
    · rw [hpow k hk₀ hk.le]; exact hr_lt k hk₀ hk
  rw [htime, hpow r hr_pos le_rfl]

private theorem firstReturn_edgeRevRestrict_mul_rot (M : PaperLib.RibbonGraph.{u})
    (T : Finset M.Edge) :
    firstReturn (edgeRevRestrict M T * M.rot) {d : M.D | M.edgeOf d ∈ T} =
      (inducedSubmap M T).edgeRev * (inducedSubmap M T).rot := by
  let S : Set M.D := {d : M.D | M.edgeOf d ∈ T}
  let π : Equiv.Perm M.D := edgeRevRestrict M T * M.rot
  let iS : DecidablePred (· ∈ S) := Classical.decPred _
  dsimp only [inducedSubmap]; ext x
  change ((@Equiv.Perm.firstReturn M.D _ π (· ∈ S) iS x : {d : M.D // d ∈ S}) : M.D) =
    M.edgeRev ((@Equiv.Perm.firstReturn M.D _ M.rot (· ∈ S) iS x : {d : M.D // d ∈ S}) : M.D)
  simp only [Equiv.Perm.coe_firstReturn_apply]
  let r := @Equiv.Perm.firstReturnTime M.D _ M.rot (· ∈ S) iS x
  have hr_pos : 0 < r := @Equiv.Perm.firstReturnTime_pos M.D _ M.rot (· ∈ S) iS x
  have hr_mem : (M.rot ^ r) x.1 ∈ S :=
    @Equiv.Perm.pow_firstReturnTime_apply_prop M.D _ M.rot (· ∈ S) iS x
  have hr_lt : ∀ k, 0 < k → k < r → (M.rot ^ k) x.1 ∉ S := fun k hk₀ hk ↦
    @Equiv.Perm.not_prop_pow_apply_of_lt_firstReturnTime M.D _ M.rot (· ∈ S) iS x k hk₀ hk
  have hpow : ∀ j, j < r → (π ^ j) x.1 = (M.rot ^ j) x.1 := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hj)]
      have hnot : M.edgeOf ((M.rot ^ (j + 1)) x.1) ∉ T := hr_lt (j + 1) (Nat.succ_pos j) hj
      rw [pow_succ', Equiv.Perm.mul_apply] at hnot; simp [π, pow_succ', hnot]
  have hpow_r : (π ^ r) x.1 = M.edgeRev ((M.rot ^ r) x.1) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
    have hmem : M.edgeOf (M.rot ((M.rot ^ m) x.1)) ∈ T := by
      have h1 : M.edgeOf ((M.rot ^ r) x.1) ∈ T := hr_mem
      rwa [hm, pow_succ', Equiv.Perm.mul_apply] at h1
    rw [hm, pow_succ', Equiv.Perm.mul_apply, hpow m (hm ▸ Nat.lt_succ_self m)]
    simp [π, pow_succ', hmem]
  have htime : @Equiv.Perm.firstReturnTime M.D _ π (· ∈ S) iS x = r := by
    rw [@Equiv.Perm.firstReturnTime_eq_iff M.D _ π (· ∈ S) iS]
    refine ⟨hr_pos, ?_, fun k hk₀ hk ↦ ?_⟩
    · rw [hpow_r]; change M.edgeOf (M.edgeRev _) ∈ T; rw [M.edgeOf_edgeRev]; exact hr_mem
    · rw [hpow k hk]; exact hr_lt k hk₀ hk
  rw [htime, hpow_r]

private theorem exists_sameCycle_edgeRevRestrict_mul_rot_iff (M : PaperLib.RibbonGraph.{u})
    (T : Finset M.Edge) (d : M.D) :
    (∃ s, M.edgeOf s ∈ T ∧ (edgeRevRestrict M T * M.rot).SameCycle d s) ↔
      ∃ s, M.edgeOf s ∈ T ∧ M.rot.SameCycle d s := by
  let π : Equiv.Perm M.D := edgeRevRestrict M T * M.rot
  constructor
  · intro ⟨s, hs, hds⟩
    by_contra! hno
    have hpow : ∀ k : ℤ, (π ^ k) d = (M.rot ^ k) d := by
      intro k
      induction k using Int.induction_on with
      | zero => rfl
      | succ k ih =>
        rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
        have hnot : M.edgeOf ((M.rot ^ (1 + (k : ℤ))) d) ∉ T := fun hm ↦ hno _ hm ⟨1 + k, rfl⟩
        rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, zpow_natCast] at hnot
        simp [π, zpow_add, hnot]
      | pred k ih =>
        rw [sub_eq_add_neg, add_comm (-k : ℤ) (-1), zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
          ih]
        have hnot : M.edgeOf ((M.rot ^ (-k : ℤ)) d) ∉ T := fun hm ↦ hno _ hm ⟨-k, rfl⟩
        have hfix : edgeRevRestrict M T ((M.rot ^ (-k : ℤ)) d) = (M.rot ^ (-k : ℤ)) d := by
          rw [edgeRevRestrict_apply, ite_eq_right_iff]; exact fun hm ↦ absurd hm hnot
        have hπinv : π⁻¹ ((M.rot ^ (-k : ℤ)) d) = M.rot⁻¹ ((M.rot ^ (-k : ℤ)) d) := by
          change (M.rot⁻¹ * (edgeRevRestrict M T)⁻¹) ((M.rot ^ (-k : ℤ)) d) = _
          rw [edgeRevRestrict_inv, Equiv.Perm.mul_apply, hfix]
        rw [hπinv, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    obtain ⟨k, rfl⟩ := hds
    exact hno ((M.rot ^ k) d) (hpow k ▸ hs) ⟨k, rfl⟩
  · intro ⟨s, hs, hds⟩
    have hex : ∃ n : ℕ, M.edgeOf ((M.rot ^ n) d) ∈ T := by
      by_cases hd : d = s
      · exact ⟨0, by simpa [hd] using hs⟩
      · obtain ⟨n, -, hn⟩ :=
          hds.exists_pos_pow_eq_of_mem_periodicPts (M.rot.injective.mem_periodicPts d)
        exact ⟨n, hn.symm ▸ hs⟩
    classical
    let n := Nat.find hex
    have hn_mem : M.edgeOf ((M.rot ^ n) d) ∈ T := Nat.find_spec hex
    have hn_min : ∀ k < n, M.edgeOf ((M.rot ^ k) d) ∉ T := fun k hk ↦ Nat.find_min hex hk
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · rw [hn0, pow_zero, Equiv.Perm.one_apply] at hn_mem
      exact ⟨d, hn_mem, Equiv.Perm.SameCycle.refl π d⟩
    · have hpow : ∀ j < n, (π ^ j) d = (M.rot ^ j) d := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hj)]
          have hnot := hn_min (j + 1) hj
          rw [pow_succ', Equiv.Perm.mul_apply] at hnot; simp [π, pow_succ', hnot]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
      have hpow_n : (π ^ n) d = M.edgeRev ((M.rot ^ n) d) := by
        have hmem_m : M.edgeOf (M.rot ((M.rot ^ m) d)) ∈ T := by
          have h1 := hn_mem; rwa [hm, pow_succ', Equiv.Perm.mul_apply] at h1
        rw [hm, pow_succ', Equiv.Perm.mul_apply, hpow m (hm ▸ Nat.lt_succ_self m)]
        simp [π, pow_succ', hmem_m]
      exact ⟨(π ^ n) d, by rw [hpow_n, M.edgeOf_edgeRev]; exact hn_mem, ⟨n, by rw [zpow_natCast]⟩⟩

/-! ### Spanning Quasi-Trees -/

/-- An edge subset `T` is a spanning quasi-tree of `M` if `M[T]` is a quasi-tree with the same
number of vertices as `M`. -/
def IsSpanningQuasiTree (M : PaperLib.RibbonGraph.{u}) (T : Finset M.Edge) : Prop :=
  IsQuasiTree (inducedSubmap M T) ∧ mapVertexCount (inducedSubmap M T) = mapVertexCount M

/-- Definitional expansion of `IsSpanningQuasiTree`. -/
theorem isSpanningQuasiTree_def (M : PaperLib.RibbonGraph.{u}) (T : Finset M.Edge) :
    IsSpanningQuasiTree M T =
      (IsQuasiTree (inducedSubmap M T) ∧
        mapVertexCount (inducedSubmap M T) = mapVertexCount M) := by rfl

/-- Simp characterization of `IsSpanningQuasiTree`. -/
@[simp] theorem isSpanningQuasiTree_iff (M : PaperLib.RibbonGraph.{u}) (T : Finset M.Edge) :
    IsSpanningQuasiTree M T ↔
      IsQuasiTree (inducedSubmap M T) ∧
        mapVertexCount (inducedSubmap M T) = mapVertexCount M := by exact Iff.rfl

/-- Finite set of all spanning quasi-tree edge subsets of `M`. -/
noncomputable def spanningQuasiTreeFinset (M : PaperLib.RibbonGraph.{u}) :
    Finset (Finset M.Edge) :=
  @Finset.filter (Finset M.Edge) (IsSpanningQuasiTree M) (Classical.decPred _) Finset.univ

/-- Membership in `spanningQuasiTreeFinset M`. -/
@[simp] theorem mem_spanningQuasiTreeFinset_iff (M : PaperLib.RibbonGraph.{u}) (T : Finset M.Edge) :
    T ∈ spanningQuasiTreeFinset M ↔ IsSpanningQuasiTree M T := by
  classical simp [spanningQuasiTreeFinset]

/-- Total number of spanning quasi-trees of `M`. -/
noncomputable def spanningQuasiTreeCount (M : PaperLib.RibbonGraph.{u}) : ℕ :=
  (spanningQuasiTreeFinset M).card

/-- Definitional expansion of `spanningQuasiTreeCount`. -/
theorem spanningQuasiTreeCount_def (M : PaperLib.RibbonGraph.{u}) :
    spanningQuasiTreeCount M = (spanningQuasiTreeFinset M).card := by rfl

/-- An edge subset `T` induces a spanning quasi-tree of `M` iff `edgeRevRestrict M T * M.rot` is
cyclic. -/
theorem isSpanningQuasiTree_iff_isCyclicPerm (M : PaperLib.RibbonGraph.{u})
    (T : Finset M.Edge) :
    IsSpanningQuasiTree M T ↔ IsCyclicPerm (edgeRevRestrict M T * M.rot) := by
  by_cases hD : IsEmpty M.D
  · have hE : IsEmpty M.Edge :=
      ⟨fun e ↦ by obtain ⟨d, _⟩ := M.edgeOf_surjective e; exact hD.false d⟩
    have hT : T = ∅ := Finset.eq_empty_of_isEmpty T; subst hT
    have hsub : IsEmpty (inducedSubmap M ∅).D := ⟨fun x ↦ hD.false x.1⟩
    exact ⟨fun _ ↦ isCyclicPerm_of_isEmpty _, fun _ ↦ by simp⟩
  · rw [not_isEmpty_iff] at hD
    rcases T.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
    · have hsub : IsEmpty (inducedSubmap M ∅).D := ⟨fun x ↦ Finset.notMem_empty _ x.2⟩
      rw [isSpanningQuasiTree_iff, edgeRevRestrict_empty, one_mul,
        ← isBouquet_iff_isCyclicPerm_rot, isBouquet_iff]
      simp [eq_comm]
    · obtain ⟨d₀, rfl⟩ := M.edgeOf_surjective e₀
      have hsub : Nonempty (inducedSubmap M T).D := ⟨⟨d₀, he₀⟩⟩
      let S : Set M.D := {d : M.D | M.edgeOf d ∈ T}
      rw [isSpanningQuasiTree_iff, isQuasiTree_iff_isCyclicPerm_facePerm,
        ← isCyclicPerm_inv, (inducedSubmap M T).facePerm_def, inv_inv,
        mapVertexCount_of_nonempty, mapVertexCount_of_nonempty,
        (inducedSubmap M T).vertexCount_eq_orbitCount, M.vertexCount_eq_orbitCount]
      have hfr := firstReturn_edgeRevRestrict_mul_rot M T
      dsimp only [inducedSubmap] at hfr ⊢
      rw [← hfr, orbitCount_firstReturn_eq_iff]
      refine ⟨fun ⟨hcyc, hmeet⟩ ↦ ?_, fun hcyc ↦ ?_⟩
      · exact (isCyclicPerm_firstReturn_iff fun d ↦
          (exists_sameCycle_edgeRevRestrict_mul_rot_iff M T d).mpr (hmeet d)).mp hcyc
      · exact ⟨hcyc.firstReturn S, fun d ↦
          (exists_sameCycle_edgeRevRestrict_mul_rot_iff M T d).mp ⟨d₀, he₀, hcyc d d₀⟩⟩

/-- `T` is a spanning quasi-tree of `M` iff `partialDual M T` is a bouquet. -/
theorem isSpanningQuasiTree_iff_isBouquet_partialDual (M : PaperLib.RibbonGraph.{u})
    (T : Finset M.Edge) : IsSpanningQuasiTree M T ↔ IsBouquet (partialDual M T) := by
  rw [isBouquet_iff_isCyclicPerm_rot, isSpanningQuasiTree_iff_isCyclicPerm]; rfl

/-- Surface orientation reversal preserves spanning quasi-trees. -/
@[simp] theorem isSpanningQuasiTree_mirrorMap_iff (M : PaperLib.RibbonGraph.{u})
    (T : Finset M.Edge) : IsSpanningQuasiTree (mirrorMap M) T ↔ IsSpanningQuasiTree M T := by
  let ρ : Perm M.D := (partialDual (mirrorMap M) T).rot
  have hr : ρ =
      edgeRevRestrict M T * (edgeRevRestrict M T * M.rot)⁻¹ * (edgeRevRestrict M T)⁻¹ :=
    (rot_partialDual_mirrorMap M T).trans (by rw [edgeRevRestrict_inv])
  have hcyc : @IsCyclicPerm M.D ρ ↔ @IsCyclicPerm M.D (edgeRevRestrict M T * M.rot) := by
    rw [hr, isCyclicPerm_conj, isCyclicPerm_inv]
  exact (isSpanningQuasiTree_iff_isBouquet_partialDual (mirrorMap M) T).trans
    ((isBouquet_iff_isCyclicPerm_rot _).trans
      (hcyc.trans (isSpanningQuasiTree_iff_isCyclicPerm M T).symm))

/-- `T` is a spanning quasi-tree of `M` iff `symmDiff T A` is a spanning quasi-tree of
`partialDual M A`. -/
theorem isSpanningQuasiTree_partialDual_symmDiff_iff (M : PaperLib.RibbonGraph.{u})
    (A T : Finset M.Edge) :
    IsSpanningQuasiTree M T ↔ IsSpanningQuasiTree (partialDual M A) (symmDiff T A) := by
  rw [isSpanningQuasiTree_iff_isCyclicPerm M T,
    isSpanningQuasiTree_iff_isCyclicPerm (partialDual M A) (symmDiff T A)]
  let αTA : Perm M.D := edgeRevRestrict (partialDual M A) (symmDiff T A)
  have heq : αTA = edgeRevRestrict M (symmDiff T A) := by ext d; rfl
  change IsCyclicPerm (edgeRevRestrict M T * M.rot) ↔
    IsCyclicPerm (αTA * (edgeRevRestrict M A * M.rot))
  rw [heq, ← mul_assoc, edgeRevRestrict_mul_edgeRevRestrict, symmDiff_symmDiff_cancel_right]

/-- Partial duality preserves the number of spanning quasi-trees. -/
@[simp] theorem spanningQuasiTreeCount_partialDual (M : PaperLib.RibbonGraph.{u})
    (A : Finset M.Edge) :
    spanningQuasiTreeCount (partialDual M A) = spanningQuasiTreeCount M := by
  rw [spanningQuasiTreeCount_def, spanningQuasiTreeCount_def]
  have hinj : Function.Injective (fun T : Finset M.Edge ↦ symmDiff T A) :=
    fun T₁ T₂ h ↦ by simpa [symmDiff_symmDiff_cancel_right] using congrArg (symmDiff · A) h
  let emb : Finset M.Edge ↪ Finset (partialDual M A).Edge := ⟨fun T ↦ symmDiff T A, hinj⟩
  have hmap : spanningQuasiTreeFinset (partialDual M A) =
      (spanningQuasiTreeFinset M).map emb := by
    ext S; let S' : Finset M.Edge := S; rw [mem_spanningQuasiTreeFinset_iff, Finset.mem_map]
    have hc : symmDiff (symmDiff S' A) A = S' := symmDiff_symmDiff_cancel_right A S'
    refine ⟨fun hS ↦ ⟨symmDiff S' A, ?_, hc⟩, ?_⟩
    · rw [mem_spanningQuasiTreeFinset_iff, isSpanningQuasiTree_partialDual_symmDiff_iff M A]
      exact hc.symm ▸ hS
    · rintro ⟨T, hT, rfl⟩
      exact (isSpanningQuasiTree_partialDual_symmDiff_iff M A T).mp
        ((mem_spanningQuasiTreeFinset_iff M T).mp hT)
  rw [hmap, Finset.card_map]

/-- Only connected maps admit spanning quasi-trees. -/
theorem IsSpanningQuasiTree.isConnectedMap {M : PaperLib.RibbonGraph.{u}} {T : Finset M.Edge}
    (hT : IsSpanningQuasiTree M T) : IsConnectedMap M := by
  rw [← isConnectedMap_partialDual_iff M T]
  exact ((isSpanningQuasiTree_iff_isBouquet_partialDual M T).mp hT).isConnectedMap

/-- On a disconnected map, `edgeRevRestrict M T * M.rot` is never cyclic for any edge subset `T`.
-/
theorem not_isCyclicPerm_edgeRevRestrict_mul_rot_of_not_isConnectedMap
    {M : PaperLib.RibbonGraph.{u}} (hM : ¬ IsConnectedMap M) (T : Finset M.Edge) :
    ¬ IsCyclicPerm (edgeRevRestrict M T * M.rot) :=
  fun h ↦ hM (((isSpanningQuasiTree_iff_isCyclicPerm M T).mpr h).isConnectedMap)

/-- The symmetric difference of any two spanning quasi-trees of a map has even cardinality. -/
theorem even_card_symmDiff_of_isSpanningQuasiTree {M : PaperLib.RibbonGraph.{u}}
    {T₁ T₂ : Finset M.Edge} (h₁ : IsSpanningQuasiTree M T₁) (h₂ : IsSpanningQuasiTree M T₂) :
    Even (symmDiff T₁ T₂).card := by
  by_cases hD : IsEmpty M.D
  · have hE : IsEmpty M.Edge :=
      ⟨fun e ↦ by obtain ⟨d, _⟩ := M.edgeOf_surjective e; exact hD.false d⟩
    rw [Finset.eq_empty_of_isEmpty (symmDiff T₁ T₂), Finset.card_empty]; exact Even.zero
  · rw [not_isEmpty_iff] at hD
    let π₁ := edgeRevRestrict M T₁ * M.rot; let π₂ := edgeRevRestrict M T₂ * M.rot
    have hc₁ : TauCeti.orbitCount π₁ = 1 :=
      isCyclicPerm_iff_orbitCount_eq_one.mp ((isSpanningQuasiTree_iff_isCyclicPerm M T₁).mp h₁)
    have hc₂ : TauCeti.orbitCount π₂ = 1 :=
      isCyclicPerm_iff_orbitCount_eq_one.mp ((isSpanningQuasiTree_iff_isCyclicPerm M T₂).mp h₂)
    have hsign : Equiv.Perm.sign π₁ = Equiv.Perm.sign π₂ := by
      rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount,
        Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, hc₁, hc₂]
    have hmul : edgeRevRestrict M (symmDiff T₁ T₂) * π₁ = π₂ := by
      simp only [π₁, π₂, ← mul_assoc, edgeRevRestrict_mul_edgeRevRestrict, symmDiff_comm T₁ T₂,
        symmDiff_symmDiff_cancel_right]
    have hs1 : Equiv.Perm.sign (edgeRevRestrict M (symmDiff T₁ T₂)) = 1 := by
      have hm := congrArg Equiv.Perm.sign hmul; rw [map_mul, hsign] at hm
      exact mul_right_cancel (hm.trans (one_mul _).symm)
    rw [sign_edgeRevRestrict] at hs1; by_contra hodd
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
    rw [hk, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one] at hs1
    exact absurd hs1 (by decide)

end Papers.arxiv_2308_13342
