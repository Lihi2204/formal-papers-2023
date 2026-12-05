module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henning Krause, "An analogue of Stone duality via support", arXiv:2307.12391 (July 23, 2023;
J. Pure Appl. Algebra, 2024, https://doi.org/10.1016/j.jpaa.2024.107621),
https://arxiv.org/abs/2307.12391v1. Original paper copyright (c) 2023 Henning Krause, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Order.Frame.PosetSite
public import PaperLib.Order.Lattice.ModularHeightTwo
public import Mathlib.Order.Category.BddLat
public import Papers.arxiv_2307_12391.SpacesAndSemilattices

/-!
# Prime Ideal Spectra of Bounded Lattices and Hochster Duality

This module formalizes the support-datum adjunctions for arbitrary bounded lattices and Hochster
duality between closed and open support spaces.

For an arbitrary bounded lattice `L` (without assuming distributivity):
1. `PrimeIdealSpectrum L` carries the topology with closed basis `supp a = {I | a ∉ I}` (open basis
   `basicOpen a = {I | a ∈ I}`). Its specialization preorder is ideal inclusion, making it `T₀`,
   and `(PrimeIdealSpectrum L, suppClosedsHom L)` is the terminal closed support datum on `L`,
   giving the adjunction `topToClosedsBddLat ⊣ primeIdealSpectrumFunctor`.
2. `HochsterDual L` equips the same underlying set of prime ideals with the open basis `supp a`. It
   is homeomorphic to `PrimeIdealSpectrum Lᵒᵈ`, yields the terminal open support datum on `L`, and
   gives `topToOpensBddLat ⊣ hochsterDualFunctor`, together with its Sierpiński-space reformulation
   `bddLatOpenSierpinskiEquiv`.
3. For a bounded distributive lattice `L`, `HochsterDual L ≃ₜ Order.JPrimeFilter
   (Order.finiteSupTopology L)`, whence both `HochsterDual L` and `PrimeIdealSpectrum L` are
   `SpectralSpace`s.
4. Witnesses establish nontriviality and non-discreteness on `Fin 3`, emptiness of
   `PrimeIdealSpectrum (ModularM (Fin 3))`, and a non-distributive bounded lattice
   `WithTop (ModularM (Fin 3))` with nonempty spectrum.

## Main declarations

- `Papers.arxiv_2307_12391.PrimeIdealSpectrum`, `PrimeIdealSpectrum.equivPrimeIdeal`,
  `PrimeIdealSpectrum.equivBoundedLatticeHomProp`, `PrimeIdealSpectrum.supp`,
  `PrimeIdealSpectrum.basicOpen`, `PrimeIdealSpectrum.instTopologicalSpace`,
  `PrimeIdealSpectrum.isTopologicalBasis_range_basicOpen`,
  `PrimeIdealSpectrum.isClosed_iff_exists_iInter_supp`,
  `PrimeIdealSpectrum.mem_closure_singleton_iff`, `PrimeIdealSpectrum.instT0Space`,
  `PrimeIdealSpectrum.suppClosedsHom`, `PrimeIdealSpectrum.comap`: prime ideal spectrum and closed
  support topology.
- `Papers.arxiv_2307_12391.ClosedSupportDatum`, `ClosedSupportDatum.Hom`,
  `ClosedSupportDatum.instCategory`, `ClosedSupportDatum.mkOfSet`, `closedSupportMap_iff`,
  `universalClosedSupportDatum`, `closedsComapBddLatHom`, `topToClosedsBddLat`,
  `primeIdealSpectrumFunctor`, `bddLatClosedHomEquiv`, `bddLatClosedAdjunction`,
  `existsUnique_closedSupportDatumHom`, `isTerminal_universalClosedSupportDatum`: closed support
  data and the `Cl ⊣ Spc` adjunction.
- `Papers.arxiv_2307_12391.HochsterDual`, `HochsterDual.supp`,
  `HochsterDual.instTopologicalSpace`,
  `HochsterDual.isTopologicalBasis_range_supp`, `HochsterDual.isOpen_iff_exists_iUnion_supp`,
  `HochsterDual.suppOpensHom`, `HochsterDual.equivBoundedLatticeHomProp`, `HochsterDual.comap`,
  `boundedLatticeHomPropDualEquiv`, `hochsterDualHomeomorphDual`: Hochster dual space and
  homeomorphism $\mathrm{Spc}(L)^\vee \cong \mathrm{Spc}(L^{\mathrm{op}})$.
- `Papers.arxiv_2307_12391.OpenSupportDatum`, `OpenSupportDatum.Hom`,
  `OpenSupportDatum.instCategory`, `universalOpenSupportDatum`,
  `openSupportEquivClosedSupportDual`, `opensComapBddLatHom`, `topToOpensBddLat`,
  `hochsterDualFunctor`, `bddLatOpenHomEquiv`, `bddLatOpenAdjunction`,
  `existsUnique_openSupportDatumHom`, `isTerminalUniversalOpenSupportDatum`: open support data,
  open/closed duality, and the `Ω ⊣ Spc(-)^\vee` adjunction.
- `Papers.arxiv_2307_12391.hochsterDualHomeomorphJPrimeFilter`, `HochsterDual.instSpectralSpace`,
  `PrimeIdealSpectrum.instSpectralSpace`, `bddLatOpenSierpinskiEquiv`: spectral-space instances and
  Sierpiński-space reformulation.
- `Papers.arxiv_2307_12391.nontrivial_primeIdealSpectrum_fin_three`,
  `nontrivial_hochsterDual_fin_three`, `not_discreteTopology_primeIdealSpectrum_fin_three`,
  `isEmpty_primeIdealSpectrum_modularM_fin_three`, `not_distrib_withTop_modularM_fin_three`,
  `nonempty_primeIdealSpectrum_withTop_modularM_fin_three`,
  `nonempty_hochsterDual_withTop_modularM_fin_three`: nontriviality and non-distributive witnesses.

## Source correspondence

From Henning Krause, "An analogue of Stone duality via support" (`arXiv:2307.12391v1`,
`main.tex`, Sections 3 and 4):
- Section 3: `PrimeIdealSpectrum`,
  `PrimeIdealSpectrum.equivBoundedLatticeHomProp`, `PrimeIdealSpectrum.supp`,
  `PrimeIdealSpectrum.basicOpen`, `PrimeIdealSpectrum.instTopologicalSpace`, `ClosedSupportDatum`,
  `closedSupportMap_iff`, `topToClosedsBddLat`, `primeIdealSpectrumFunctor`.
- Theorem: `bddLatClosedHomEquiv`, `bddLatClosedAdjunction`,
  `existsUnique_closedSupportDatumHom`, `isTerminal_universalClosedSupportDatum`.
- Section 4: `HochsterDual`, `HochsterDual.supp`, `HochsterDual.instTopologicalSpace`,
  `hochsterDualHomeomorphDual`, `boundedLatticeHomPropDualEquiv`, `OpenSupportDatum`,
  `openSupportEquivClosedSupportDual`, `topToOpensBddLat`,
  `hochsterDualFunctor`.
- Theorem: `bddLatOpenHomEquiv`,
  `bddLatOpenAdjunction`, `existsUnique_openSupportDatumHom`,
  `isTerminalUniversalOpenSupportDatum`.
- Remarks (1)–(2): `hochsterDualHomeomorphJPrimeFilter`, `HochsterDual.instSpectralSpace`,
  `PrimeIdealSpectrum.instSpectralSpace`, `bddLatOpenSierpinskiEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_12391

universe u v

open CategoryTheory Opposite TopologicalSpace
open scoped Papers.arxiv_2307_12391

/-! ### Section 3: Prime ideal spectrum of a bounded lattice -/

/-- A point of the prime ideal spectrum of a bounded lattice `L`, consisting of an order ideal
together with a proof that it is prime. -/
@[ext]
structure PrimeIdealSpectrum (L : Type u) [Lattice L] [BoundedOrder L] where
  /-- The underlying order ideal in `L`. -/
  toIdeal : Order.Ideal L
  /-- Proof that `toIdeal` is a prime ideal. -/
  isPrime : toIdeal.IsPrime

namespace PrimeIdealSpectrum

section Basic

variable {L : Type u} [Lattice L] [BoundedOrder L]

/-- Every prime ideal in a bounded lattice omits `⊤`. -/
lemma top_notMem (I : PrimeIdealSpectrum L) : (⊤ : L) ∉ I.toIdeal := fun htop ↦
  I.isPrime.ne_univ (Set.eq_univ_iff_forall.mpr fun _ ↦ I.toIdeal.lower le_top htop)

/-- Every prime ideal in a bounded lattice contains `⊥`. -/
lemma bot_mem (I : PrimeIdealSpectrum L) : (⊥ : L) ∈ I.toIdeal := I.toIdeal.bot_mem

/-- Join membership characterization for a point of `PrimeIdealSpectrum L`. -/
lemma sup_mem_iff (I : PrimeIdealSpectrum L) {a b : L} :
    a ⊔ b ∈ I.toIdeal ↔ a ∈ I.toIdeal ∧ b ∈ I.toIdeal := Order.Ideal.sup_mem_iff

/-- Meet membership characterization for a point of `PrimeIdealSpectrum L`. -/
@[simp] lemma inf_mem_iff (I : PrimeIdealSpectrum L) {a b : L} :
    a ⊓ b ∈ I.toIdeal ↔ a ∈ I.toIdeal ∨ b ∈ I.toIdeal :=
  ⟨fun h ↦ I.isPrime.mem_or_mem h, fun h ↦
    h.elim (fun ha ↦ I.toIdeal.lower inf_le_left ha) (fun hb ↦ I.toIdeal.lower inf_le_right hb)⟩

/-- Extensionality for `PrimeIdealSpectrum L` in terms of ideal membership. -/
lemma ext_mem {I J : PrimeIdealSpectrum L} (h : ∀ a : L, a ∈ I.toIdeal ↔ a ∈ J.toIdeal) :
    I = J := PrimeIdealSpectrum.ext (Order.Ideal.ext (Set.ext h))

/-- Construct a point of `PrimeIdealSpectrum L` from a predicate `P : L → Prop` satisfying the
prime-ideal axioms (`⊥`, `¬ ⊤`, downward closure, join closure, and meet primality). -/
def ofPred (P : L → Prop) (hbot : P ⊥) (htop : ¬ P ⊤)
    (hlow : ∀ ⦃a b : L⦄, a ≤ b → P b → P a) (hsup : ∀ ⦃a b : L⦄, P a → P b → P (a ⊔ b))
    (hinf : ∀ ⦃a b : L⦄, P (a ⊓ b) → P a ∨ P b) : PrimeIdealSpectrum L :=
  let hI : Order.IsIdeal {a : L | P a} :=
    { IsLowerSet := fun _ _ hab hb ↦ hlow hab hb
      Nonempty := ⟨⊥, hbot⟩
      Directed := fun _ ha _ hb ↦ ⟨_ ⊔ _, hsup ha hb, le_sup_left, le_sup_right⟩ }
  have _ : hI.toIdeal.IsProper := Order.Ideal.isProper_of_notMem (p := ⊤) htop
  ⟨hI.toIdeal, Order.Ideal.IsPrime.of_mem_or_mem fun {_ _} hab ↦ hinf hab⟩

/-- Unfolding equation for `PrimeIdealSpectrum.ofPred`. -/
lemma ofPred_def (P : L → Prop) (hbot : P ⊥) (htop : ¬ P ⊤)
    (hlow : ∀ ⦃a b : L⦄, a ≤ b → P b → P a) (hsup : ∀ ⦃a b : L⦄, P a → P b → P (a ⊔ b))
    (hinf : ∀ ⦃a b : L⦄, P (a ⊓ b) → P a ∨ P b) :
    ((ofPred P hbot htop hlow hsup hinf).toIdeal : Set L) = {a : L | P a} := rfl

@[simp, grind =] lemma mem_ofPred {P : L → Prop} {hbot : P ⊥} {htop : ¬ P ⊤}
    {hlow : ∀ ⦃a b : L⦄, a ≤ b → P b → P a} {hsup : ∀ ⦃a b : L⦄, P a → P b → P (a ⊔ b)}
    {hinf : ∀ ⦃a b : L⦄, P (a ⊓ b) → P a ∨ P b} {a : L} :
    a ∈ (ofPred P hbot htop hlow hsup hinf).toIdeal ↔ P a := Iff.rfl

variable (L) in
/-- Equivalence between `PrimeIdealSpectrum L` and the subtype of prime ideals of `L`. -/
def equivPrimeIdeal : PrimeIdealSpectrum L ≃ {I : Order.Ideal L // I.IsPrime} where
  toFun I := ⟨I.toIdeal, I.isPrime⟩
  invFun I := ⟨I.1, I.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Unfolding equation for `PrimeIdealSpectrum.equivPrimeIdeal`. -/
lemma equivPrimeIdeal_def (I : PrimeIdealSpectrum L) :
    equivPrimeIdeal L I = ⟨I.toIdeal, I.isPrime⟩ := rfl
@[simp, grind =] lemma equivPrimeIdeal_apply_val (I : PrimeIdealSpectrum L) :
    (equivPrimeIdeal L I).1 = I.toIdeal := rfl
@[simp, grind =] lemma equivPrimeIdeal_symm_apply_toIdeal (I : {I : Order.Ideal L // I.IsPrime}) :
    ((equivPrimeIdeal L).symm I).toIdeal = I.1 := rfl

variable (L) in
/-- Equivalence identifying `PrimeIdealSpectrum L` with `BoundedLatticeHom L Prop` via
`I ↦ (a ↦ a ∉ I.toIdeal)` and `φ ↦ φ ⁻¹' {False}`. -/
def equivBoundedLatticeHomProp : PrimeIdealSpectrum L ≃ BoundedLatticeHom L Prop where
  toFun I :=
    { toFun := fun a ↦ a ∉ I.toIdeal
      map_sup' := fun _ _ ↦ propext (by simp only [sup_mem_iff, not_and_or]; rfl)
      map_inf' := fun _ _ ↦ propext (by simp only [inf_mem_iff, not_or]; rfl)
      map_top' := eq_true I.top_notMem
      map_bot' := eq_false (not_not.mpr I.bot_mem) }
  invFun φ := ofPred (fun a ↦ φ a = False) (by simp) (by simp)
    (fun _ _ hab hb ↦ by
      rw [eq_iff_iff, iff_false] at hb ⊢
      exact fun ha ↦ hb (OrderHomClass.mono φ hab ha))
    (fun a b ha hb ↦ by
      rw [map_sup, eq_iff_iff, iff_false]
      rw [eq_iff_iff, iff_false] at ha hb
      exact fun h ↦ (show φ a ∨ φ b from h).elim ha hb)
    (fun a b hab ↦ by
      rw [map_inf, eq_iff_iff, iff_false] at hab
      exact (not_and_or.mp hab).imp eq_false eq_false)
  left_inv I := ext_mem fun a ↦ by change (a ∉ I.toIdeal) = False ↔ a ∈ I.toIdeal; simp
  right_inv φ := BoundedLatticeHom.ext fun a ↦ propext <| by change ¬ (φ a = False) ↔ φ a; simp

/-- Unfolding equation for `PrimeIdealSpectrum.equivBoundedLatticeHomProp`. -/
lemma equivBoundedLatticeHomProp_def (I : PrimeIdealSpectrum L) :
    ⇑(equivBoundedLatticeHomProp L I) = fun a ↦ a ∉ I.toIdeal := rfl
@[simp, grind =] lemma equivBoundedLatticeHomProp_apply (I : PrimeIdealSpectrum L) (a : L) :
    equivBoundedLatticeHomProp L I a = (a ∉ I.toIdeal) := rfl
@[simp, grind =] lemma coe_equivBoundedLatticeHomProp_symm (φ : BoundedLatticeHom L Prop) :
    (((equivBoundedLatticeHomProp L).symm φ).toIdeal : Set L) = φ ⁻¹' {False} := rfl
@[simp, grind =] lemma mem_equivBoundedLatticeHomProp_symm_iff (φ : BoundedLatticeHom L Prop)
    (a : L) : a ∈ ((equivBoundedLatticeHomProp L).symm φ).toIdeal ↔ ¬ φ a := by
  change φ a = False ↔ ¬ φ a; simp

/-- The closed support subset `supp a = {I | a ∉ I.toIdeal}` in `PrimeIdealSpectrum L`. -/
def supp (a : L) : Set (PrimeIdealSpectrum L) := {I | a ∉ I.toIdeal}
/-- The basic open subset `basicOpen a = {I | a ∈ I.toIdeal}` in `PrimeIdealSpectrum L`. -/
def basicOpen (a : L) : Set (PrimeIdealSpectrum L) := {I | a ∈ I.toIdeal}
/-- Unfolding equation for `PrimeIdealSpectrum.supp`. -/
lemma supp_def (a : L) : supp a = {I : PrimeIdealSpectrum L | a ∉ I.toIdeal} := rfl
/-- Unfolding equation for `PrimeIdealSpectrum.basicOpen`. -/
lemma basicOpen_def (a : L) : basicOpen a = {I : PrimeIdealSpectrum L | a ∈ I.toIdeal} := rfl
@[simp, grind =] lemma mem_supp {a : L} {I : PrimeIdealSpectrum L} :
    I ∈ supp a ↔ a ∉ I.toIdeal := Iff.rfl
@[simp, grind =] lemma mem_basicOpen {a : L} {I : PrimeIdealSpectrum L} :
    I ∈ basicOpen a ↔ a ∈ I.toIdeal := Iff.rfl
@[simp] lemma compl_supp (a : L) : (supp a)ᶜ = basicOpen a := by ext I; simp
@[simp] lemma compl_basicOpen (a : L) : (basicOpen a)ᶜ = supp a := by ext I; simp
@[simp, grind =] lemma supp_bot : supp (⊥ : L) = ∅ := by ext I; simp
@[simp, grind =] lemma supp_top : supp (⊤ : L) = Set.univ := by ext I; simp [I.top_notMem]
@[simp, grind =] lemma supp_sup (a b : L) : supp (a ⊔ b) = supp a ∪ supp b := by
  ext I; simp only [mem_supp, sup_mem_iff, Set.mem_union, not_and_or]
@[simp, grind =] lemma supp_inf (a b : L) : supp (a ⊓ b) = supp a ∩ supp b := by
  ext I; simp only [mem_supp, inf_mem_iff, Set.mem_inter_iff, not_or]

/-- The intersection of all support sets `supp a` is empty. -/
theorem iInter_supp : ⋂ a : L, supp a = ∅ :=
  Set.eq_empty_of_subset_empty ((Set.iInter_subset supp ⊥).trans supp_bot.le)

@[simp, grind =] lemma basicOpen_bot : basicOpen (⊥ : L) = Set.univ := by ext I; simp
@[simp, grind =] lemma basicOpen_top : basicOpen (⊤ : L) = ∅ := by ext I; simp [I.top_notMem]
@[simp, grind =] lemma basicOpen_sup (a b : L) : basicOpen (a ⊔ b) = basicOpen a ∩ basicOpen b := by
  ext I; simp
@[simp, grind =] lemma basicOpen_inf (a b : L) : basicOpen (a ⊓ b) = basicOpen a ∪ basicOpen b := by
  ext I; simp

/-- Topology on `PrimeIdealSpectrum L` generated by `basicOpen a`, making `supp a` a closed basis.
-/
instance instTopologicalSpace : TopologicalSpace (PrimeIdealSpectrum L) :=
  TopologicalSpace.generateFrom (Set.range (basicOpen (L := L)))

/-- The family `{basicOpen a | a : L}` is a topological basis for `PrimeIdealSpectrum L`. -/
theorem isTopologicalBasis_range_basicOpen :
    TopologicalSpace.IsTopologicalBasis (Set.range (basicOpen (L := L))) where
  exists_subset_inter := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ I hI
    exact ⟨basicOpen (a ⊔ b), ⟨a ⊔ b, rfl⟩, by rwa [basicOpen_sup], (basicOpen_sup a b).le⟩
  sUnion_eq := Set.eq_univ_iff_forall.mpr fun I ↦
    Set.mem_sUnion.mpr ⟨basicOpen (⊥ : L), ⟨⊥, rfl⟩, I.bot_mem⟩
  eq_generateFrom := rfl

/-- Each `basicOpen a` is open in `PrimeIdealSpectrum L`. -/
lemma isOpen_basicOpen (a : L) : IsOpen (basicOpen a) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩

/-- Each support set `supp a` is closed in `PrimeIdealSpectrum L`. -/
lemma isClosed_supp (a : L) : IsClosed (supp a) := by
  rw [← isOpen_compl_iff, compl_supp]; exact isOpen_basicOpen a

/-- A subset of `PrimeIdealSpectrum L` is closed iff it is an intersection of supports `supp a`. -/
theorem isClosed_iff_exists_iInter_supp {Z : Set (PrimeIdealSpectrum L)} :
    IsClosed Z ↔ ∃ S : Set L, Z = ⋂ a ∈ S, supp a := by
  refine ⟨fun hZ ↦ ⟨{a : L | basicOpen a ⊆ Zᶜ}, ?_⟩, fun ⟨_, h⟩ ↦
    h ▸ isClosed_biInter fun a _ ↦ isClosed_supp a⟩
  have hopen : Zᶜ = ⋃ a ∈ {a : L | basicOpen a ⊆ Zᶜ}, basicOpen a := by
    ext I; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    refine ⟨fun hI ↦ ?_, fun ⟨_, ha, hIa⟩ ↦ ha hIa⟩
    obtain ⟨_, ⟨a, rfl⟩, hIa, haZ⟩ :=
      isTopologicalBasis_range_basicOpen.isOpen_iff.mp hZ.isOpen_compl I hI
    exact ⟨a, haZ, hIa⟩
  calc Z = Zᶜᶜ := (compl_compl Z).symm
    _ = (⋃ a ∈ {a : L | basicOpen a ⊆ Zᶜ}, basicOpen a)ᶜ := congrArg compl hopen
    _ = ⋂ a ∈ {a : L | basicOpen a ⊆ Zᶜ}, supp a := by
      simp only [Set.compl_iUnion₂, compl_basicOpen]

/-- The specialization order on `PrimeIdealSpectrum L` coincides with ideal inclusion:
`I ∈ closure {J} ↔ I.toIdeal ≤ J.toIdeal`. -/
theorem mem_closure_singleton_iff (I J : PrimeIdealSpectrum L) :
    I ∈ closure ({J} : Set (PrimeIdealSpectrum L)) ↔ I.toIdeal ≤ J.toIdeal := by
  rw [isTopologicalBasis_range_basicOpen.mem_closure_iff]
  refine ⟨fun h a haI ↦ ?_, ?_⟩
  · obtain ⟨_, hKa, hKJ⟩ := h (basicOpen a) ⟨a, rfl⟩ haI
    rwa [Set.mem_singleton_iff.mp hKJ] at hKa
  · rintro h _ ⟨a, rfl⟩ haI
    exact ⟨J, h haI, Set.mem_singleton J⟩

/-- `PrimeIdealSpectrum L` is always a `T₀` topological space. -/
instance instT0Space : T0Space (PrimeIdealSpectrum L) := by
  rw [t0Space_iff_inseparable]
  intro I J hIJ
  rw [inseparable_iff_mem_closure] at hIJ
  exact PrimeIdealSpectrum.ext (le_antisymm
    ((mem_closure_singleton_iff I J).mp hIJ.1) ((mem_closure_singleton_iff J I).mp hIJ.2))

variable (L) in
/-- Universal closed support homomorphism `L → Closeds (PrimeIdealSpectrum L)`. -/
def suppClosedsHom : BoundedLatticeHom L (Closeds (PrimeIdealSpectrum L)) where
  toFun a := ⟨supp a, isClosed_supp a⟩
  map_sup' a b := Closeds.ext (supp_sup a b)
  map_inf' a b := Closeds.ext (supp_inf a b)
  map_top' := Closeds.ext supp_top
  map_bot' := Closeds.ext supp_bot

/-- Unfolding equation for `PrimeIdealSpectrum.suppClosedsHom`. -/
lemma suppClosedsHom_def (a : L) : suppClosedsHom L a = ⟨supp a, isClosed_supp a⟩ := rfl
@[simp, grind =] lemma coe_suppClosedsHom (a : L) :
    ((suppClosedsHom L a : Closeds (PrimeIdealSpectrum L)) : Set (PrimeIdealSpectrum L)) =
      supp a := rfl
@[simp, grind =] lemma mem_suppClosedsHom {a : L} {I : PrimeIdealSpectrum L} :
    I ∈ suppClosedsHom L a ↔ a ∉ I.toIdeal := Iff.rfl

end Basic

section Functoriality

variable {L₁ : Type*} [Lattice L₁] [BoundedOrder L₁]
variable {L₂ : Type*} [Lattice L₂] [BoundedOrder L₂]
variable {L₃ : Type*} [Lattice L₃] [BoundedOrder L₃]

/-- Contravariant continuous pullback map `PrimeIdealSpectrum L₂ → PrimeIdealSpectrum L₁` induced by
a bounded lattice homomorphism `φ : BoundedLatticeHom L₁ L₂`. -/
def comap (φ : BoundedLatticeHom L₁ L₂) : C(PrimeIdealSpectrum L₂, PrimeIdealSpectrum L₁) where
  toFun J := ofPred (fun a ↦ φ a ∈ J.toIdeal) (by simp) (by simp [J.top_notMem])
    (fun _ _ hab hb ↦ J.toIdeal.lower (OrderHomClass.mono φ hab) hb)
    (fun _ _ ha hb ↦ by rw [map_sup, sup_mem_iff]; exact ⟨ha, hb⟩)
    (fun _ _ hab ↦ by rw [map_inf, inf_mem_iff] at hab; exact hab)
  continuous_toFun := continuous_generateFrom_iff.mpr <| by
    rintro _ ⟨a, rfl⟩; exact isOpen_basicOpen (φ a)

/-- Unfolding equation for `PrimeIdealSpectrum.comap`. -/
lemma comap_def (φ : BoundedLatticeHom L₁ L₂) (J : PrimeIdealSpectrum L₂) :
    ((comap φ J).toIdeal : Set L₁) = φ ⁻¹' (J.toIdeal : Set L₂) := rfl
@[simp, grind =] lemma mem_comap_toIdeal (φ : BoundedLatticeHom L₁ L₂) (J : PrimeIdealSpectrum L₂)
    (a : L₁) : a ∈ (comap φ J).toIdeal ↔ φ a ∈ J.toIdeal := Iff.rfl
@[simp] lemma comap_preimage_basicOpen (φ : BoundedLatticeHom L₁ L₂) (a : L₁) :
    comap φ ⁻¹' basicOpen a = basicOpen (φ a) := rfl
@[simp] lemma comap_preimage_supp (φ : BoundedLatticeHom L₁ L₂) (a : L₁) :
    comap φ ⁻¹' supp a = supp (φ a) := rfl
@[simp] lemma comap_id :
    comap (BoundedLatticeHom.id L₁) = ContinuousMap.id (PrimeIdealSpectrum L₁) :=
  ContinuousMap.ext fun _ ↦ ext_mem fun _ ↦ Iff.rfl
@[simp] lemma comap_comp (ψ : BoundedLatticeHom L₂ L₃) (φ : BoundedLatticeHom L₁ L₂) :
    comap (ψ.comp φ) = (comap φ).comp (comap ψ) :=
  ContinuousMap.ext fun _ ↦ ext_mem fun _ ↦ Iff.rfl

end Functoriality

end PrimeIdealSpectrum

/-! ### Closed support data and the `Cl ⊣ Spc` adjunction -/

/-- A closed support datum on a bounded lattice `L`: a topological space `space` together with a
bounded lattice homomorphism `L → Closeds space`. -/
structure ClosedSupportDatum (L : Type u) [Lattice L] [BoundedOrder L] where
  /-- The underlying topological space. -/
  space : Type v
  /-- The topology on `space`. -/
  [topologicalSpace : TopologicalSpace space]
  /-- The closed support map `L → Closeds space`. -/
  supp : BoundedLatticeHom L (Closeds space)

attribute [instance] ClosedSupportDatum.topologicalSpace

namespace ClosedSupportDatum
section Category
variable {L : Type u} [Lattice L] [BoundedOrder L]

/-- A morphism of closed support data `(X, σ) → (Y, τ)` is a continuous map `f : X → Y` satisfying
`σ a = f⁻¹(τ a)` for all `a : L`. -/
@[ext]
structure Hom (S T : ClosedSupportDatum.{u, v} L) where
  /-- Underlying continuous map between the support spaces. -/
  toContinuousMap : C(S.space, T.space)
  /-- Preimage compatibility with the closed support homomorphisms. -/
  preimage_supp : ∀ a : L, (T.supp a).preimage toContinuousMap.continuous = S.supp a

/-- Category of closed support data on a bounded lattice `L`. -/
instance instCategory : Category (ClosedSupportDatum.{u, v} L) where
  Hom := Hom
  id S := ⟨ContinuousMap.id S.space, fun _ ↦ Closeds.ext rfl⟩
  comp {S T U} f g :=
    ⟨g.toContinuousMap.comp f.toContinuousMap, fun a ↦ by
      calc (U.supp a).preimage (g.toContinuousMap.comp f.toContinuousMap).continuous
          = ((U.supp a).preimage g.toContinuousMap.continuous).preimage
              f.toContinuousMap.continuous := Closeds.ext rfl
        _ = (T.supp a).preimage f.toContinuousMap.continuous := by rw [g.preimage_supp a]
        _ = S.supp a := f.preimage_supp a⟩
  id_comp _ := Hom.ext (ContinuousMap.ext fun _ ↦ rfl)
  comp_id _ := Hom.ext (ContinuousMap.ext fun _ ↦ rfl)
  assoc _ _ _ := Hom.ext (ContinuousMap.ext fun _ ↦ rfl)

@[simp] lemma id_toContinuousMap (S : ClosedSupportDatum.{u, v} L) :
    (𝟙 S : Hom S S).toContinuousMap = ContinuousMap.id S.space := rfl
@[simp] lemma comp_toContinuousMap {S T U : ClosedSupportDatum.{u, v} L} (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).toContinuousMap = g.toContinuousMap.comp f.toContinuousMap := rfl

/-- Construct a `ClosedSupportDatum L` from a set-valued closed support map satisfying the
`(∅)`, `(∨)`, and `(∧)` axioms. -/
def mkOfSet (X : Type v) [TopologicalSpace X] (σ : L → Set X)
    (hclosed : ∀ a : L, IsClosed (σ a)) (hbot : σ ⊥ = ∅) (htop : σ ⊤ = Set.univ)
    (hsup : ∀ a b : L, σ (a ⊔ b) = σ a ∪ σ b) (hinf : ∀ a b : L, σ (a ⊓ b) = σ a ∩ σ b) :
    ClosedSupportDatum.{u, v} L where
  space := X
  supp :=
    { toFun := fun a ↦ ⟨σ a, hclosed a⟩
      map_sup' := fun a b ↦ Closeds.ext (hsup a b)
      map_inf' := fun a b ↦ Closeds.ext (hinf a b)
      map_top' := Closeds.ext htop
      map_bot' := Closeds.ext hbot }

@[grind =] lemma mkOfSet_supp_coe (X : Type v) [TopologicalSpace X] (σ : L → Set X)
    (hclosed : ∀ a : L, IsClosed (σ a)) (hbot : σ ⊥ = ∅) (htop : σ ⊤ = Set.univ)
    (hsup : ∀ a b : L, σ (a ⊔ b) = σ a ∪ σ b) (hinf : ∀ a b : L, σ (a ⊓ b) = σ a ∩ σ b) (a : L) :
    ((mkOfSet X σ hclosed hbot htop hsup hinf).supp a).carrier = σ a := rfl

end Category
end ClosedSupportDatum

/-- A set-valued assignment `σ : L → Set X` arises from a bounded lattice homomorphism
`L → Closeds X` if and only if each `σ a` is closed and `σ` satisfies `(∅)`, `(∨)`, and `(∧)`. -/
theorem closedSupportMap_iff {L : Type u} [Lattice L] [BoundedOrder L]
    {X : Type v} [TopologicalSpace X] (σ : L → Set X) :
    (∃ τ : BoundedLatticeHom L (Closeds X), ∀ a : L, (τ a : Set X) = σ a) ↔
      (∀ a : L, IsClosed (σ a)) ∧ σ ⊥ = ∅ ∧ σ ⊤ = Set.univ ∧
        (∀ a b : L, σ (a ⊔ b) = σ a ∪ σ b) ∧ (∀ a b : L, σ (a ⊓ b) = σ a ∩ σ b) := by
  refine ⟨fun ⟨τ, hτ⟩ ↦ ⟨fun a ↦ hτ a ▸ (τ a).isClosed, ?_, ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩,
    fun ⟨hc, hb, ht, hs, hi⟩ ↦ ⟨(ClosedSupportDatum.mkOfSet X σ hc hb ht hs hi).supp, fun _ ↦ rfl⟩⟩
  · rw [← hτ ⊥, map_bot, Closeds.coe_bot]
  · rw [← hτ ⊤, map_top, Closeds.coe_top]
  · rw [← hτ (a ⊔ b), ← hτ a, ← hτ b, map_sup, Closeds.coe_sup]
  · rw [← hτ (a ⊓ b), ← hτ a, ← hτ b, map_inf, Closeds.coe_inf]

/-- The universal closed support datum `(PrimeIdealSpectrum L, suppClosedsHom L)` on `L`. -/
def universalClosedSupportDatum (L : Type u) [Lattice L] [BoundedOrder L] :
    ClosedSupportDatum.{u, u} L where
  space := PrimeIdealSpectrum L
  supp := PrimeIdealSpectrum.suppClosedsHom L

@[simp, grind =] lemma universalClosedSupportDatum_space (L : Type u) [Lattice L]
    [BoundedOrder L] : (universalClosedSupportDatum L).space = PrimeIdealSpectrum L := rfl
@[simp, grind =] lemma universalClosedSupportDatum_supp (L : Type u) [Lattice L] [BoundedOrder L] :
    (universalClosedSupportDatum L).supp = PrimeIdealSpectrum.suppClosedsHom L := rfl

section ClosedsFunctor
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Preimage of closed sets along `f : C(X, Y)` as `BoundedLatticeHom (Closeds Y) (Closeds X)`. -/
def closedsComapBddLatHom (f : C(X, Y)) : BoundedLatticeHom (Closeds Y) (Closeds X) where
  toFun s := s.preimage f.continuous
  map_sup' _ _ := Closeds.ext rfl
  map_inf' _ _ := Closeds.ext rfl
  map_top' := Closeds.ext rfl
  map_bot' := Closeds.ext rfl

/-- Unfolding equation for `closedsComapBddLatHom`. -/
lemma closedsComapBddLatHom_def (f : C(X, Y)) (s : Closeds Y) :
    closedsComapBddLatHom f s = s.preimage f.continuous := rfl
@[simp, grind =] lemma closedsComapBddLatHom_apply (f : C(X, Y)) (s : Closeds Y) :
    closedsComapBddLatHom f s = s.preimage f.continuous := rfl
@[simp] lemma closedsComapBddLatHom_id :
    closedsComapBddLatHom (ContinuousMap.id X) = BoundedLatticeHom.id (Closeds X) :=
  BoundedLatticeHom.ext fun _ ↦ Closeds.ext rfl
@[simp] lemma closedsComapBddLatHom_comp (g : C(Y, Z)) (f : C(X, Y)) :
    closedsComapBddLatHom (g.comp f) =
      (closedsComapBddLatHom f).comp (closedsComapBddLatHom g) :=
  BoundedLatticeHom.ext fun _ ↦ Closeds.ext rfl
end ClosedsFunctor

/-- The contravariant functor `TopCat ⥤ BddLatᵒᵖ` sending `X` to `Closeds X`. -/
def topToClosedsBddLat : TopCat.{u} ⥤ BddLat.{u}ᵒᵖ where
  obj X := op (BddLat.of (Closeds X))
  map f := (BddLat.ofHom (closedsComapBddLatHom f.hom)).op
  map_id _ := Quiver.Hom.unop_inj (BddLat.hom_ext closedsComapBddLatHom_id)
  map_comp f g := Quiver.Hom.unop_inj (BddLat.hom_ext (closedsComapBddLatHom_comp g.hom f.hom))

/-- The functor `BddLatᵒᵖ ⥤ TopCat` sending `L` to `PrimeIdealSpectrum L`. -/
def primeIdealSpectrumFunctor : BddLat.{u}ᵒᵖ ⥤ TopCat.{u} where
  obj L := TopCat.of (PrimeIdealSpectrum L.unop)
  map f := TopCat.ofHom (PrimeIdealSpectrum.comap f.unop.hom)
  map_id _ := TopCat.hom_ext PrimeIdealSpectrum.comap_id
  map_comp f g := TopCat.hom_ext (PrimeIdealSpectrum.comap_comp f.unop.hom g.unop.hom)

/-- Natural bijection `C(X, PrimeIdealSpectrum L) ≃ BoundedLatticeHom L (Closeds X)` taking a
continuous map `f` to `a ↦ (suppClosedsHom L a).preimage f.continuous`. -/
def bddLatClosedHomEquiv (X : Type v) [TopologicalSpace X]
    (L : Type u) [Lattice L] [BoundedOrder L] :
    C(X, PrimeIdealSpectrum L) ≃ BoundedLatticeHom L (Closeds X) where
  toFun f := (closedsComapBddLatHom f).comp (PrimeIdealSpectrum.suppClosedsHom L)
  invFun σ :=
    { toFun := fun x ↦ PrimeIdealSpectrum.ofPred (fun a ↦ x ∉ σ a)
        (by change x ∉ (σ ⊥ : Set X); rw [map_bot, Closeds.coe_bot]; exact Set.notMem_empty x)
        (by change ¬ (x ∉ (σ ⊤ : Set X)); rw [map_top, Closeds.coe_top]
            exact not_not.mpr (Set.mem_univ x))
        (fun _ _ hab hb ha ↦ hb (OrderHomClass.mono σ hab ha))
        (fun _ _ ha hb ↦ by
          change x ∉ (σ (_ ⊔ _) : Set X); rw [map_sup, Closeds.coe_sup, Set.mem_union, not_or]
          exact ⟨ha, hb⟩)
        (fun _ _ hab ↦ by
          change x ∉ (σ (_ ⊓ _) : Set X) at hab
          rw [map_inf, Closeds.coe_inf, Set.mem_inter_iff, not_and_or] at hab; exact hab)
      continuous_toFun := continuous_generateFrom_iff.mpr <| by
        rintro _ ⟨a, rfl⟩; exact (σ a).isClosed.isOpen_compl }
  left_inv f := ContinuousMap.ext fun x ↦ PrimeIdealSpectrum.ext_mem fun a ↦ by
    change ¬ (a ∉ (f x).toIdeal) ↔ a ∈ (f x).toIdeal; exact not_not
  right_inv σ := BoundedLatticeHom.ext fun a ↦ Closeds.ext <| Set.ext fun x ↦ by
    change ¬ (x ∉ σ a) ↔ x ∈ σ a; exact not_not

/-- Unfolding equation for `bddLatClosedHomEquiv`. -/
lemma bddLatClosedHomEquiv_def (X : Type v) [TopologicalSpace X]
    (L : Type u) [Lattice L] [BoundedOrder L] (f : C(X, PrimeIdealSpectrum L)) :
    bddLatClosedHomEquiv X L f =
      (closedsComapBddLatHom f).comp (PrimeIdealSpectrum.suppClosedsHom L) := rfl
@[simp, grind =] lemma bddLatClosedHomEquiv_apply {X : Type v} [TopologicalSpace X]
    {L : Type u} [Lattice L] [BoundedOrder L] (f : C(X, PrimeIdealSpectrum L)) (a : L) :
    bddLatClosedHomEquiv X L f a = (PrimeIdealSpectrum.suppClosedsHom L a).preimage f.continuous :=
  rfl
@[simp, grind =] lemma mem_bddLatClosedHomEquiv_symm_iff {X : Type v} [TopologicalSpace X]
    {L : Type u} [Lattice L] [BoundedOrder L] (σ : BoundedLatticeHom L (Closeds X))
    (x : X) (a : L) : a ∈ ((bddLatClosedHomEquiv X L).symm σ x).toIdeal ↔ x ∉ σ a := Iff.rfl

/-- The adjunction `topToClosedsBddLat ⊣ primeIdealSpectrumFunctor`. -/
def bddLatClosedAdjunction : topToClosedsBddLat.{u} ⊣ primeIdealSpectrumFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv X L :=
        { toFun f := TopCat.ofHom ((bddLatClosedHomEquiv X L.unop).symm f.unop.hom)
          invFun g := (BddLat.ofHom (bddLatClosedHomEquiv X L.unop g.hom)).op
          left_inv f := Quiver.Hom.unop_inj <|
            BddLat.hom_ext ((bddLatClosedHomEquiv X L.unop).apply_symm_apply f.unop.hom)
          right_inv g := TopCat.hom_ext ((bddLatClosedHomEquiv X L.unop).symm_apply_apply g.hom) }
      homEquiv_naturality_left_symm _ _ :=
        Quiver.Hom.unop_inj <| BddLat.hom_ext <| BoundedLatticeHom.ext fun _ ↦ Closeds.ext rfl
      homEquiv_naturality_right _ _ :=
        TopCat.hom_ext <| ContinuousMap.ext fun _ ↦ PrimeIdealSpectrum.ext_mem fun _ ↦ Iff.rfl }

/-- Universe-polymorphic universal property of `PrimeIdealSpectrum L`: every closed support datum
`S` on `L` admits a unique continuous map to `PrimeIdealSpectrum L` pulling back `suppClosedsHom L`
to `S.supp`. -/
theorem existsUnique_closedSupportDatumHom {L : Type u} [Lattice L] [BoundedOrder L]
    (S : ClosedSupportDatum.{u, v} L) :
    ∃! f : C(S.space, PrimeIdealSpectrum L),
      ∀ a : L, (PrimeIdealSpectrum.suppClosedsHom L a).preimage f.continuous = S.supp a :=
  ⟨(bddLatClosedHomEquiv S.space L).symm S.supp,
    fun a ↦ DFunLike.congr_fun ((bddLatClosedHomEquiv S.space L).apply_symm_apply S.supp) a,
    fun _ hf ↦ ((bddLatClosedHomEquiv S.space L).eq_symm_apply).mpr (BoundedLatticeHom.ext hf)⟩

/-- `(PrimeIdealSpectrum L, suppClosedsHom L)` is terminal in `ClosedSupportDatum L`. -/
def isTerminal_universalClosedSupportDatum (L : Type u) [Lattice L] [BoundedOrder L] :
    Limits.IsTerminal (universalClosedSupportDatum L) :=
  Limits.IsTerminal.ofUniqueHom
    (fun S ↦ ⟨(bddLatClosedHomEquiv S.space L).symm S.supp, fun a ↦
      DFunLike.congr_fun ((bddLatClosedHomEquiv S.space L).apply_symm_apply S.supp) a⟩)
    (fun S f ↦ ClosedSupportDatum.Hom.ext <|
      ((bddLatClosedHomEquiv S.space L).eq_symm_apply).mpr (BoundedLatticeHom.ext f.preimage_supp))

/-! ### Section 4: Hochster duality and open support data -/

/-- The Hochster dual space of `PrimeIdealSpectrum L`, having the same underlying set of prime
ideals equipped with the topology whose open basis consists of the support sets `supp a`. -/
@[ext]
structure HochsterDual (L : Type u) [Lattice L] [BoundedOrder L] where
  /-- The underlying point of `PrimeIdealSpectrum L`. -/
  toPrime : PrimeIdealSpectrum L

namespace HochsterDual
section Basic
variable {L : Type u} [Lattice L] [BoundedOrder L]

/-- The open support subset `supp a = {I | a ∉ I.toPrime.toIdeal}` in `HochsterDual L`. -/
def supp (a : L) : Set (HochsterDual L) := {I | a ∉ I.toPrime.toIdeal}
/-- Unfolding equation for `HochsterDual.supp`. -/
lemma supp_def (a : L) : supp a = {I : HochsterDual L | a ∉ I.toPrime.toIdeal} := rfl
@[simp, grind =] lemma mem_supp {a : L} {I : HochsterDual L} :
    I ∈ supp a ↔ a ∉ I.toPrime.toIdeal := Iff.rfl
@[simp, grind =] lemma supp_bot : supp (⊥ : L) = ∅ := by ext I; simp
@[simp, grind =] lemma supp_top : supp (⊤ : L) = Set.univ := by ext I; simp [I.toPrime.top_notMem]
@[simp, grind =] lemma supp_sup (a b : L) : supp (a ⊔ b) = supp a ∪ supp b := by
  ext I; simp only [mem_supp, PrimeIdealSpectrum.sup_mem_iff, Set.mem_union, not_and_or]
@[simp, grind =] lemma supp_inf (a b : L) : supp (a ⊓ b) = supp a ∩ supp b := by
  ext I; simp only [mem_supp, PrimeIdealSpectrum.inf_mem_iff, Set.mem_inter_iff, not_or]

/-- The union of all support sets `HochsterDual.supp a` covers `HochsterDual L`. -/
theorem iUnion_supp : ⋃ a : L, supp a = Set.univ :=
  Set.eq_univ_of_subset (Set.subset_iUnion supp ⊤) supp_top

/-- Topology on `HochsterDual L` generated by the open basis `{HochsterDual.supp a | a : L}`. -/
instance instTopologicalSpace : TopologicalSpace (HochsterDual L) :=
  TopologicalSpace.generateFrom (Set.range (supp (L := L)))

/-- The family `{HochsterDual.supp a | a : L}` is a topological basis for `HochsterDual L`. -/
theorem isTopologicalBasis_range_supp :
    TopologicalSpace.IsTopologicalBasis (Set.range (supp (L := L))) where
  exists_subset_inter := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ I hI
    exact ⟨supp (a ⊓ b), ⟨a ⊓ b, rfl⟩, by rwa [supp_inf], (supp_inf a b).le⟩
  sUnion_eq := Set.eq_univ_iff_forall.mpr fun I ↦
    Set.mem_sUnion.mpr ⟨supp (⊤ : L), ⟨⊤, rfl⟩, I.toPrime.top_notMem⟩
  eq_generateFrom := rfl

/-- Each support set `HochsterDual.supp a` is open in `HochsterDual L`. -/
lemma isOpen_supp (a : L) : IsOpen (supp a) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩

/-- A subset of `HochsterDual L` is open iff it is a union of support sets `supp a`. -/
theorem isOpen_iff_exists_iUnion_supp {U : Set (HochsterDual L)} :
    IsOpen U ↔ ∃ S : Set L, U = ⋃ a ∈ S, supp a := by
  refine ⟨fun hU ↦ ⟨{a : L | supp a ⊆ U}, ?_⟩, fun ⟨_, h⟩ ↦
    h ▸ isOpen_biUnion fun a _ ↦ isOpen_supp a⟩
  ext I; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  refine ⟨fun hI ↦ ?_, fun ⟨_, ha, hIa⟩ ↦ ha hIa⟩
  obtain ⟨_, ⟨a, rfl⟩, hIa, haU⟩ := isTopologicalBasis_range_supp.isOpen_iff.mp hU I hI
  exact ⟨a, haU, hIa⟩

variable (L) in
/-- Universal open support homomorphism `L → Opens (HochsterDual L)`. -/
def suppOpensHom : BoundedLatticeHom L (Opens (HochsterDual L)) where
  toFun a := ⟨supp a, isOpen_supp a⟩
  map_sup' a b := Opens.ext (supp_sup a b)
  map_inf' a b := Opens.ext (supp_inf a b)
  map_top' := Opens.ext supp_top
  map_bot' := Opens.ext supp_bot

/-- Unfolding equation for `HochsterDual.suppOpensHom`. -/
lemma suppOpensHom_def (a : L) : suppOpensHom L a = ⟨supp a, isOpen_supp a⟩ := rfl
@[simp, grind =] lemma coe_suppOpensHom (a : L) :
    ((suppOpensHom L a : Opens (HochsterDual L)) : Set (HochsterDual L)) = supp a := rfl
@[simp, grind =] lemma mem_suppOpensHom {a : L} {I : HochsterDual L} :
    I ∈ suppOpensHom L a ↔ a ∉ I.toPrime.toIdeal := Iff.rfl

variable (L) in
/-- Equivalence identifying `HochsterDual L` with `BoundedLatticeHom L Prop`. -/
def equivBoundedLatticeHomProp : HochsterDual L ≃ BoundedLatticeHom L Prop where
  toFun I := PrimeIdealSpectrum.equivBoundedLatticeHomProp L I.toPrime
  invFun φ := ⟨(PrimeIdealSpectrum.equivBoundedLatticeHomProp L).symm φ⟩
  left_inv I := HochsterDual.ext <|
    (PrimeIdealSpectrum.equivBoundedLatticeHomProp L).left_inv I.toPrime
  right_inv φ := (PrimeIdealSpectrum.equivBoundedLatticeHomProp L).right_inv φ

@[simp, grind =] lemma equivBoundedLatticeHomProp_apply (I : HochsterDual L) (a : L) :
    equivBoundedLatticeHomProp L I a = (a ∉ I.toPrime.toIdeal) := rfl
@[simp, grind =] lemma mem_equivBoundedLatticeHomProp_symm_iff (φ : BoundedLatticeHom L Prop)
    (a : L) : a ∈ ((equivBoundedLatticeHomProp L).symm φ).toPrime.toIdeal ↔ ¬ φ a :=
  PrimeIdealSpectrum.mem_equivBoundedLatticeHomProp_symm_iff φ a
end Basic

section Functoriality
variable {L₁ : Type*} [Lattice L₁] [BoundedOrder L₁]
variable {L₂ : Type*} [Lattice L₂] [BoundedOrder L₂]
variable {L₃ : Type*} [Lattice L₃] [BoundedOrder L₃]

/-- Contravariant continuous pullback map `HochsterDual L₂ → HochsterDual L₁` induced by
`φ : BoundedLatticeHom L₁ L₂`. -/
def comap (φ : BoundedLatticeHom L₁ L₂) : C(HochsterDual L₂, HochsterDual L₁) where
  toFun I := ⟨PrimeIdealSpectrum.comap φ I.toPrime⟩
  continuous_toFun := continuous_generateFrom_iff.mpr <| by
    rintro _ ⟨a, rfl⟩; exact isOpen_supp (φ a)

/-- Unfolding equation for `HochsterDual.comap`. -/
lemma comap_def (φ : BoundedLatticeHom L₁ L₂) (I : HochsterDual L₂) :
    comap φ I = ⟨PrimeIdealSpectrum.comap φ I.toPrime⟩ := rfl
@[simp, grind =] lemma comap_apply_toPrime (φ : BoundedLatticeHom L₁ L₂) (I : HochsterDual L₂) :
    (comap φ I).toPrime = PrimeIdealSpectrum.comap φ I.toPrime := rfl
@[simp] lemma comap_preimage_supp (φ : BoundedLatticeHom L₁ L₂) (a : L₁) :
    comap φ ⁻¹' supp a = supp (φ a) := rfl
@[simp] lemma comap_id : comap (BoundedLatticeHom.id L₁) = ContinuousMap.id (HochsterDual L₁) :=
  ContinuousMap.ext fun _ ↦ HochsterDual.ext (PrimeIdealSpectrum.ext_mem fun _ ↦ Iff.rfl)
@[simp] lemma comap_comp (ψ : BoundedLatticeHom L₂ L₃) (φ : BoundedLatticeHom L₁ L₂) :
    comap (ψ.comp φ) = (comap φ).comp (comap ψ) :=
  ContinuousMap.ext fun _ ↦ HochsterDual.ext (PrimeIdealSpectrum.ext_mem fun _ ↦ Iff.rfl)
end Functoriality
end HochsterDual

/-- Equivalence identifying `BoundedLatticeHom L Propᵒᵈ` with `BoundedLatticeHom Lᵒᵈ Prop`. -/
def boundedLatticeHomPropDualEquiv (L : Type u) [Lattice L] [BoundedOrder L] :
    BoundedLatticeHom L Propᵒᵈ ≃ BoundedLatticeHom Lᵒᵈ Prop where
  toFun φ :=
    { toFun := fun a ↦ OrderDual.ofDual (φ (OrderDual.ofDual a))
      map_sup' := fun a b ↦ by
        change OrderDual.ofDual (φ (OrderDual.ofDual a ⊓ OrderDual.ofDual b)) = _
        rw [map_inf]; rfl
      map_inf' := fun a b ↦ by
        change OrderDual.ofDual (φ (OrderDual.ofDual a ⊔ OrderDual.ofDual b)) = _
        rw [map_sup]; rfl
      map_top' := by change OrderDual.ofDual (φ ⊥) = True; rw [map_bot]; rfl
      map_bot' := by change OrderDual.ofDual (φ ⊤) = False; rw [map_top]; rfl }
  invFun ψ :=
    { toFun := fun a ↦ OrderDual.toDual (ψ (OrderDual.toDual a))
      map_sup' := fun a b ↦ by
        change OrderDual.toDual (ψ (OrderDual.toDual a ⊓ OrderDual.toDual b)) = _
        rw [map_inf]; rfl
      map_inf' := fun a b ↦ by
        change OrderDual.toDual (ψ (OrderDual.toDual a ⊔ OrderDual.toDual b)) = _
        rw [map_sup]; rfl
      map_top' := by change OrderDual.toDual (ψ ⊥) = ⊤; rw [map_bot]; rfl
      map_bot' := by change OrderDual.toDual (ψ ⊤) = ⊥; rw [map_top]; rfl }
  left_inv _ := BoundedLatticeHom.ext fun _ ↦ rfl
  right_inv _ := BoundedLatticeHom.ext fun _ ↦ rfl

@[simp, grind =] lemma boundedLatticeHomPropDualEquiv_apply {L : Type u} [Lattice L]
    [BoundedOrder L] (φ : BoundedLatticeHom L Propᵒᵈ) (a : Lᵒᵈ) :
    boundedLatticeHomPropDualEquiv L φ a = OrderDual.ofDual (φ (OrderDual.ofDual a)) := rfl
@[simp, grind =] lemma boundedLatticeHomPropDualEquiv_symm_apply {L : Type u} [Lattice L]
    [BoundedOrder L] (ψ : BoundedLatticeHom Lᵒᵈ Prop) (a : L) :
    (boundedLatticeHomPropDualEquiv L).symm ψ a = OrderDual.toDual (ψ (OrderDual.toDual a)) := rfl

/-- Canonical homeomorphism `HochsterDual L ≃ₜ PrimeIdealSpectrum Lᵒᵈ` sending a prime ideal `I`
of `L` to the prime ideal `OrderDual.toDual '' (I : Set L)ᶜ` of `Lᵒᵈ`. -/
def hochsterDualHomeomorphDual (L : Type u) [Lattice L] [BoundedOrder L] :
    HochsterDual L ≃ₜ PrimeIdealSpectrum Lᵒᵈ where
  toFun I :=
    have hmem : ∀ a : Lᵒᵈ, a ∈ OrderDual.toDual '' (I.toPrime.toIdeal : Set L)ᶜ ↔
        OrderDual.ofDual a ∉ I.toPrime.toIdeal := fun a ↦ by
      simp only [Set.mem_image, Set.mem_compl_iff, SetLike.mem_coe]
      exact ⟨fun ⟨_, hx, hxa⟩ ↦ hxa ▸ hx, fun ha ↦ ⟨OrderDual.ofDual a, ha, rfl⟩⟩
    PrimeIdealSpectrum.ofPred (fun a : Lᵒᵈ ↦ a ∈ OrderDual.toDual '' (I.toPrime.toIdeal : Set L)ᶜ)
      ((hmem _).mpr I.toPrime.top_notMem)
      (fun h ↦ (hmem _).mp h I.toPrime.bot_mem)
      (fun a b hab hb ↦ (hmem a).mpr fun ha ↦
        (hmem b).mp hb (I.toPrime.toIdeal.lower (OrderDual.ofDual_le_ofDual.mpr hab) ha))
      (fun a b ha hb ↦ (hmem _).mpr <| by
        change OrderDual.ofDual a ⊓ OrderDual.ofDual b ∉ I.toPrime.toIdeal
        rw [I.toPrime.inf_mem_iff, not_or]; exact ⟨(hmem a).mp ha, (hmem b).mp hb⟩)
      (fun a b hab ↦ by
        have hab' : OrderDual.ofDual a ⊔ OrderDual.ofDual b ∉ I.toPrime.toIdeal :=
          (hmem (a ⊓ b)).mp hab
        rw [I.toPrime.sup_mem_iff, not_and_or] at hab'
        exact hab'.imp (hmem a).mpr (hmem b).mpr)
  invFun J := ⟨PrimeIdealSpectrum.ofPred (fun a : L ↦ OrderDual.toDual a ∉ J.toIdeal)
    J.top_notMem (by simp)
    (fun _ _ hab hb ha ↦ hb (J.toIdeal.lower (OrderDual.toDual_le_toDual.mpr hab) ha))
    (fun a b ha hb ↦ by
      change OrderDual.toDual a ⊓ OrderDual.toDual b ∉ J.toIdeal
      rw [J.inf_mem_iff, not_or]; exact ⟨ha, hb⟩)
    (fun a b hab ↦ by
      change OrderDual.toDual a ⊔ OrderDual.toDual b ∉ J.toIdeal at hab
      rw [J.sup_mem_iff, not_and_or] at hab; exact hab)⟩
  left_inv I := HochsterDual.ext <| PrimeIdealSpectrum.ext_mem fun a ↦ by
    change ¬ (OrderDual.toDual a ∈ OrderDual.toDual '' (I.toPrime.toIdeal : Set L)ᶜ) ↔
      a ∈ I.toPrime.toIdeal; simp
  right_inv J := PrimeIdealSpectrum.ext_mem fun a ↦ by
    change a ∈ OrderDual.toDual '' ({x : L | OrderDual.toDual x ∉ J.toIdeal} : Set L)ᶜ ↔
      a ∈ J.toIdeal; simp
  continuous_toFun := continuous_generateFrom_iff.mpr <| by
    rintro _ ⟨a, rfl⟩
    suffices hpre : {I : HochsterDual L | a ∈ OrderDual.toDual '' (I.toPrime.toIdeal : Set L)ᶜ} =
        HochsterDual.supp (OrderDual.ofDual a) by
      change IsOpen {I : HochsterDual L | a ∈ OrderDual.toDual '' (I.toPrime.toIdeal : Set L)ᶜ}
      rw [hpre]; exact HochsterDual.isOpen_supp (OrderDual.ofDual a)
    ext I; simp
  continuous_invFun := continuous_generateFrom_iff.mpr <| by
    rintro _ ⟨a, rfl⟩
    suffices hpre : {J : PrimeIdealSpectrum Lᵒᵈ | ¬ (OrderDual.toDual a ∉ J.toIdeal)} =
        PrimeIdealSpectrum.basicOpen (OrderDual.toDual a) by
      change IsOpen {J : PrimeIdealSpectrum Lᵒᵈ | ¬ (OrderDual.toDual a ∉ J.toIdeal)}
      rw [hpre]; exact PrimeIdealSpectrum.isOpen_basicOpen (OrderDual.toDual a)
    ext J; exact not_not

@[simp, grind =] lemma mem_hochsterDualHomeomorphDual_iff {L : Type u} [Lattice L] [BoundedOrder L]
    (I : HochsterDual L) (a : Lᵒᵈ) :
    a ∈ (hochsterDualHomeomorphDual L I).toIdeal ↔ OrderDual.ofDual a ∉ I.toPrime.toIdeal := by
  change a ∈ OrderDual.toDual '' (I.toPrime.toIdeal : Set L)ᶜ ↔ _; simp
@[simp, grind =] lemma mem_hochsterDualHomeomorphDual_symm_iff {L : Type u} [Lattice L]
    [BoundedOrder L] (J : PrimeIdealSpectrum Lᵒᵈ) (a : L) :
    a ∈ ((hochsterDualHomeomorphDual L).symm J).toPrime.toIdeal ↔
      OrderDual.toDual a ∉ J.toIdeal := Iff.rfl
@[simp] lemma hochsterDualHomeomorphDual_preimage_basicOpen {L : Type u} [Lattice L]
    [BoundedOrder L] (a : Lᵒᵈ) :
    hochsterDualHomeomorphDual L ⁻¹' PrimeIdealSpectrum.basicOpen a =
      HochsterDual.supp (OrderDual.ofDual a) := by ext I; simp
@[simp] lemma hochsterDualHomeomorphDual_symm_preimage_supp {L : Type u} [Lattice L]
    [BoundedOrder L] (a : L) :
    (hochsterDualHomeomorphDual L).symm ⁻¹' HochsterDual.supp a =
      PrimeIdealSpectrum.basicOpen (OrderDual.toDual a) := by ext J; simp

/-- `HochsterDual L` is always a `T₀` topological space. -/
instance HochsterDual.instT0Space {L : Type u} [Lattice L] [BoundedOrder L] :
    T0Space (HochsterDual L) := (hochsterDualHomeomorphDual L).isEmbedding.t0Space

/-! ### Open support data, open/closed duality, and the `Ω ⊣ Spc(-)^\vee` adjunction -/

/-- An open support datum on a bounded lattice `L`: a topological space `space` together with a
bounded lattice homomorphism `L → Opens space`. -/
structure OpenSupportDatum (L : Type u) [Lattice L] [BoundedOrder L] where
  /-- The underlying topological space. -/
  space : Type v
  /-- The topology on `space`. -/
  [topologicalSpace : TopologicalSpace space]
  /-- The open support map `L → Opens space`. -/
  supp : BoundedLatticeHom L (Opens space)

attribute [instance] OpenSupportDatum.topologicalSpace

namespace OpenSupportDatum
section Category
variable {L : Type u} [Lattice L] [BoundedOrder L]

/-- A morphism of open support data `(X, σ) → (Y, τ)` is a continuous map `f : X → Y` satisfying
`σ a = Opens.comap f (τ a)` for all `a : L`. -/
@[ext]
structure Hom (S T : OpenSupportDatum.{u, v} L) where
  /-- Underlying continuous map between the support spaces. -/
  toContinuousMap : C(S.space, T.space)
  /-- Preimage compatibility with the open support homomorphisms. -/
  preimage_supp : ∀ a : L, Opens.comap toContinuousMap (T.supp a) = S.supp a

/-- Category of open support data on a bounded lattice `L`. -/
instance instCategory : Category (OpenSupportDatum.{u, v} L) where
  Hom := Hom
  id S := ⟨ContinuousMap.id S.space, fun _ ↦ Opens.ext rfl⟩
  comp {S T U} f g :=
    ⟨g.toContinuousMap.comp f.toContinuousMap, fun a ↦ by
      calc Opens.comap (g.toContinuousMap.comp f.toContinuousMap) (U.supp a)
          = Opens.comap f.toContinuousMap (Opens.comap g.toContinuousMap (U.supp a)) :=
            Opens.ext rfl
        _ = Opens.comap f.toContinuousMap (T.supp a) := by rw [g.preimage_supp a]
        _ = S.supp a := f.preimage_supp a⟩
  id_comp _ := Hom.ext (ContinuousMap.ext fun _ ↦ rfl)
  comp_id _ := Hom.ext (ContinuousMap.ext fun _ ↦ rfl)
  assoc _ _ _ := Hom.ext (ContinuousMap.ext fun _ ↦ rfl)

@[simp] lemma id_toContinuousMap (S : OpenSupportDatum.{u, v} L) :
    (𝟙 S : Hom S S).toContinuousMap = ContinuousMap.id S.space := rfl
@[simp] lemma comp_toContinuousMap {S T U : OpenSupportDatum.{u, v} L} (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).toContinuousMap = g.toContinuousMap.comp f.toContinuousMap := rfl
end Category
end OpenSupportDatum

/-- The universal open support datum `(HochsterDual L, HochsterDual.suppOpensHom L)` on `L`. -/
def universalOpenSupportDatum (L : Type u) [Lattice L] [BoundedOrder L] :
    OpenSupportDatum.{u, u} L where
  space := HochsterDual L
  supp := HochsterDual.suppOpensHom L

@[simp, grind =] lemma universalOpenSupportDatum_space (L : Type u) [Lattice L] [BoundedOrder L] :
    (universalOpenSupportDatum L).space = HochsterDual L := rfl
@[simp, grind =] lemma universalOpenSupportDatum_supp (L : Type u) [Lattice L] [BoundedOrder L] :
    (universalOpenSupportDatum L).supp = HochsterDual.suppOpensHom L := rfl

/-- Natural duality bijection `BoundedLatticeHom L (Opens X) ≃ BoundedLatticeHom Lᵒᵈ (Closeds X)`
taking an open support homomorphism `σ` to `a ↦ (σ (OrderDual.ofDual a)).compl`. -/
def openSupportEquivClosedSupportDual (L : Type u) [Lattice L] [BoundedOrder L]
    (X : Type v) [TopologicalSpace X] :
    BoundedLatticeHom L (Opens X) ≃ BoundedLatticeHom Lᵒᵈ (Closeds X) where
  toFun σ :=
    { toFun := fun a ↦ (σ (OrderDual.ofDual a)).compl
      map_sup' := fun a b ↦ Closeds.ext <| by
        change ((σ (OrderDual.ofDual a ⊓ OrderDual.ofDual b) : Opens X) : Set X)ᶜ = _
        rw [map_inf, Opens.coe_inf, Set.compl_inter]; rfl
      map_inf' := fun a b ↦ Closeds.ext <| by
        change ((σ (OrderDual.ofDual a ⊔ OrderDual.ofDual b) : Opens X) : Set X)ᶜ = _
        rw [map_sup, Opens.coe_sup, Set.compl_union]; rfl
      map_top' := Closeds.ext <| by
        change ((σ ⊥ : Opens X) : Set X)ᶜ = Set.univ; rw [map_bot, Opens.coe_bot, Set.compl_empty]
      map_bot' := Closeds.ext <| by
        change ((σ ⊤ : Opens X) : Set X)ᶜ = ∅; rw [map_top, Opens.coe_top, Set.compl_univ] }
  invFun τ :=
    { toFun := fun a ↦ (τ (OrderDual.toDual a)).compl
      map_sup' := fun a b ↦ Opens.ext <| by
        change ((τ (OrderDual.toDual a ⊓ OrderDual.toDual b) : Closeds X) : Set X)ᶜ = _
        rw [map_inf, Closeds.coe_inf, Set.compl_inter]; rfl
      map_inf' := fun a b ↦ Opens.ext <| by
        change ((τ (OrderDual.toDual a ⊔ OrderDual.toDual b) : Closeds X) : Set X)ᶜ = _
        rw [map_sup, Closeds.coe_sup, Set.compl_union]; rfl
      map_top' := Opens.ext <| by
        change ((τ ⊥ : Closeds X) : Set X)ᶜ = Set.univ
        rw [map_bot, Closeds.coe_bot, Set.compl_empty]
      map_bot' := Opens.ext <| by
        change ((τ ⊤ : Closeds X) : Set X)ᶜ = ∅; rw [map_top, Closeds.coe_top, Set.compl_univ] }
  left_inv _ := BoundedLatticeHom.ext fun _ ↦ Opens.compl_compl _
  right_inv _ := BoundedLatticeHom.ext fun _ ↦ Closeds.compl_compl _

@[simp, grind =] lemma openSupportEquivClosedSupportDual_apply {L : Type u} [Lattice L]
    [BoundedOrder L] {X : Type v} [TopologicalSpace X] (σ : BoundedLatticeHom L (Opens X))
    (a : Lᵒᵈ) : openSupportEquivClosedSupportDual L X σ a = (σ (OrderDual.ofDual a)).compl := rfl
@[simp, grind =] lemma openSupportEquivClosedSupportDual_symm_apply {L : Type u} [Lattice L]
    [BoundedOrder L] {X : Type v} [TopologicalSpace X] (τ : BoundedLatticeHom Lᵒᵈ (Closeds X))
    (a : L) :
    (openSupportEquivClosedSupportDual L X).symm τ a = (τ (OrderDual.toDual a)).compl := rfl

section OpensFunctor
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Preimage of open sets along `f : C(X, Y)` as `BoundedLatticeHom (Opens Y) (Opens X)`. -/
def opensComapBddLatHom (f : C(X, Y)) : BoundedLatticeHom (Opens Y) (Opens X) where
  toFun U := Opens.comap f U
  map_sup' _ _ := Opens.ext rfl
  map_inf' _ _ := Opens.ext rfl
  map_top' := Opens.ext rfl
  map_bot' := Opens.ext rfl

/-- Unfolding equation for `opensComapBddLatHom`. -/
lemma opensComapBddLatHom_def (f : C(X, Y)) (U : Opens Y) :
    opensComapBddLatHom f U = Opens.comap f U := rfl
@[simp, grind =] lemma opensComapBddLatHom_apply (f : C(X, Y)) (U : Opens Y) :
    opensComapBddLatHom f U = Opens.comap f U := rfl
@[simp] lemma opensComapBddLatHom_id :
    opensComapBddLatHom (ContinuousMap.id X) = BoundedLatticeHom.id (Opens X) :=
  BoundedLatticeHom.ext fun _ ↦ Opens.ext rfl
@[simp] lemma opensComapBddLatHom_comp (g : C(Y, Z)) (f : C(X, Y)) :
    opensComapBddLatHom (g.comp f) = (opensComapBddLatHom f).comp (opensComapBddLatHom g) :=
  BoundedLatticeHom.ext fun _ ↦ Opens.ext rfl
end OpensFunctor

/-- The contravariant functor `TopCat ⥤ BddLatᵒᵖ` sending `X` to `Opens X`. -/
def topToOpensBddLat : TopCat.{u} ⥤ BddLat.{u}ᵒᵖ where
  obj X := op (BddLat.of (Opens X))
  map f := (BddLat.ofHom (opensComapBddLatHom f.hom)).op
  map_id _ := Quiver.Hom.unop_inj (BddLat.hom_ext opensComapBddLatHom_id)
  map_comp f g := Quiver.Hom.unop_inj (BddLat.hom_ext (opensComapBddLatHom_comp g.hom f.hom))

/-- The functor `BddLatᵒᵖ ⥤ TopCat` sending `L` to `HochsterDual L`. -/
def hochsterDualFunctor : BddLat.{u}ᵒᵖ ⥤ TopCat.{u} where
  obj L := TopCat.of (HochsterDual L.unop)
  map f := TopCat.ofHom (HochsterDual.comap f.unop.hom)
  map_id _ := TopCat.hom_ext HochsterDual.comap_id
  map_comp f g := TopCat.hom_ext (HochsterDual.comap_comp f.unop.hom g.unop.hom)

/-- Natural bijection `C(X, HochsterDual L) ≃ BoundedLatticeHom L (Opens X)` obtained from
`bddLatClosedHomEquiv`, `hochsterDualHomeomorphDual`, and `openSupportEquivClosedSupportDual`. -/
def bddLatOpenHomEquiv (X : Type v) [TopologicalSpace X]
    (L : Type u) [Lattice L] [BoundedOrder L] :
    C(X, HochsterDual L) ≃ BoundedLatticeHom L (Opens X) :=
  let eDual : C(X, HochsterDual L) ≃ C(X, PrimeIdealSpectrum Lᵒᵈ) :=
    { toFun := fun f ↦
        ⟨hochsterDualHomeomorphDual L ∘ f,
          (hochsterDualHomeomorphDual L).continuous.comp f.continuous⟩
      invFun := fun g ↦
        ⟨(hochsterDualHomeomorphDual L).symm ∘ g,
          (hochsterDualHomeomorphDual L).symm.continuous.comp g.continuous⟩
      left_inv := fun f ↦ ContinuousMap.ext fun x ↦ (hochsterDualHomeomorphDual L).left_inv (f x)
      right_inv := fun g ↦
        ContinuousMap.ext fun x ↦ (hochsterDualHomeomorphDual L).right_inv (g x) }
  (eDual.trans (bddLatClosedHomEquiv X Lᵒᵈ)).trans (openSupportEquivClosedSupportDual L X).symm

@[simp, grind =] lemma bddLatOpenHomEquiv_apply {X : Type v} [TopologicalSpace X]
    {L : Type u} [Lattice L] [BoundedOrder L] (f : C(X, HochsterDual L)) (a : L) :
    bddLatOpenHomEquiv X L f a = Opens.comap f (HochsterDual.suppOpensHom L a) := by
  ext x
  change ¬ (OrderDual.toDual a ∉ (hochsterDualHomeomorphDual L (f x)).toIdeal) ↔
    a ∉ (f x).toPrime.toIdeal
  simp

@[simp, grind =] lemma mem_bddLatOpenHomEquiv_symm_iff {X : Type v} [TopologicalSpace X]
    {L : Type u} [Lattice L] [BoundedOrder L] (σ : BoundedLatticeHom L (Opens X))
    (x : X) (a : L) : a ∈ ((bddLatOpenHomEquiv X L).symm σ x).toPrime.toIdeal ↔ x ∉ σ a := by
  change OrderDual.toDual a ∉
      ((bddLatClosedHomEquiv X Lᵒᵈ).symm (openSupportEquivClosedSupportDual L X σ) x).toIdeal ↔
    x ∉ σ a
  rw [mem_bddLatClosedHomEquiv_symm_iff, openSupportEquivClosedSupportDual_apply]
  change ¬ (x ∉ (σ a : Set X)ᶜ) ↔ x ∉ σ a; simp

/-- The adjunction `topToOpensBddLat ⊣ hochsterDualFunctor`. -/
def bddLatOpenAdjunction : topToOpensBddLat.{u} ⊣ hochsterDualFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv X L :=
        { toFun f := TopCat.ofHom ((bddLatOpenHomEquiv X L.unop).symm f.unop.hom)
          invFun g := (BddLat.ofHom (bddLatOpenHomEquiv X L.unop g.hom)).op
          left_inv f := Quiver.Hom.unop_inj <|
            BddLat.hom_ext ((bddLatOpenHomEquiv X L.unop).apply_symm_apply f.unop.hom)
          right_inv g := TopCat.hom_ext ((bddLatOpenHomEquiv X L.unop).symm_apply_apply g.hom) }
      homEquiv_naturality_left_symm {X' X L} f g := by
        apply Quiver.Hom.unop_inj
        refine BddLat.hom_ext (BoundedLatticeHom.ext fun a ↦ Opens.ext ?_)
        let g' : C(X, HochsterDual L.unop) := g.hom; let f' : C(X', X) := f.hom
        change ((bddLatOpenHomEquiv X' L.unop (g'.comp f') a : Opens X') : Set X') =
          f' ⁻¹' ((bddLatOpenHomEquiv X L.unop g' a : Opens X) : Set X)
        rw [bddLatOpenHomEquiv_apply, bddLatOpenHomEquiv_apply]; rfl
      homEquiv_naturality_right {X L L'} f g :=
        TopCat.hom_ext <| ContinuousMap.ext fun x ↦ HochsterDual.ext <|
          PrimeIdealSpectrum.ext_mem fun a ↦ by
            let f' : BoundedLatticeHom L.unop (Opens X) := f.unop.hom
            let g' : BoundedLatticeHom L'.unop L.unop := g.unop.hom
            change a ∈ ((bddLatOpenHomEquiv X L'.unop).symm (f'.comp g') x).toPrime.toIdeal ↔
              g' a ∈ ((bddLatOpenHomEquiv X L.unop).symm f' x).toPrime.toIdeal
            rw [mem_bddLatOpenHomEquiv_symm_iff, mem_bddLatOpenHomEquiv_symm_iff]; rfl }

/-- Universe-polymorphic universal property of `HochsterDual L`: every open support datum `S` on
`L` admits a unique continuous map to `HochsterDual L` pulling back `HochsterDual.suppOpensHom L`
to `S.supp`. -/
theorem existsUnique_openSupportDatumHom {L : Type u} [Lattice L] [BoundedOrder L]
    (S : OpenSupportDatum.{u, v} L) :
    ∃! f : C(S.space, HochsterDual L),
      ∀ a : L, Opens.comap f (HochsterDual.suppOpensHom L a) = S.supp a := by
  refine ⟨(bddLatOpenHomEquiv S.space L).symm S.supp, fun a ↦ ?_, fun f hf ↦ ?_⟩
  · rw [← bddLatOpenHomEquiv_apply]
    exact DFunLike.congr_fun ((bddLatOpenHomEquiv S.space L).apply_symm_apply S.supp) a
  · refine ((bddLatOpenHomEquiv S.space L).eq_symm_apply).mpr (BoundedLatticeHom.ext fun a ↦ ?_)
    rw [bddLatOpenHomEquiv_apply, hf a]

/-- `(HochsterDual L, HochsterDual.suppOpensHom L)` is terminal in `OpenSupportDatum L`. -/
def isTerminalUniversalOpenSupportDatum (L : Type u) [Lattice L] [BoundedOrder L] :
    Limits.IsTerminal (universalOpenSupportDatum L) :=
  Limits.IsTerminal.ofUniqueHom
    (fun S ↦ ⟨(bddLatOpenHomEquiv S.space L).symm S.supp, fun a ↦ by
      let g : C(S.space, HochsterDual L) := (bddLatOpenHomEquiv S.space L).symm S.supp
      change Opens.comap g (HochsterDual.suppOpensHom L a) = S.supp a
      rw [← bddLatOpenHomEquiv_apply]
      exact DFunLike.congr_fun ((bddLatOpenHomEquiv S.space L).apply_symm_apply S.supp) a⟩)
    (fun S f ↦ OpenSupportDatum.Hom.ext <| by
      let f' : C(S.space, HochsterDual L) := f.toContinuousMap
      change f' = (bddLatOpenHomEquiv S.space L).symm S.supp
      refine ((bddLatOpenHomEquiv S.space L).eq_symm_apply).mpr (BoundedLatticeHom.ext fun a ↦ ?_)
      rw [bddLatOpenHomEquiv_apply]; exact f.preimage_supp a)

/-! ### Remarks (1) & (2): Spectral spaces and Sierpiński-space reformulation -/

section SpectralSpace
variable {L : Type u} [DistribLattice L] [BoundedOrder L]

variable (L) in
/-- Homeomorphism identifying `HochsterDual L` with `Order.JPrimeFilter (Order.finiteSupTopology L)`
for any bounded distributive lattice `L`. -/
def hochsterDualHomeomorphJPrimeFilter :
    HochsterDual L ≃ₜ Order.JPrimeFilter (Order.finiteSupTopology L) where
  toFun I := (Order.JPrimeFilter.equivPrimePFilterFiniteSup L).symm
    ⟨I.toPrime.isPrime.toPrimePair.F, I.toPrime.isPrime.toPrimePair.F_isPrime⟩
  invFun P :=
    let F := Order.JPrimeFilter.equivPrimePFilterFiniteSup L P
    ⟨⟨F.2.toPrimePair.I, F.2.toPrimePair.I_isPrime⟩⟩
  left_inv I := HochsterDual.ext <| PrimeIdealSpectrum.ext_mem fun a ↦ by
    change a ∈ ((I.toPrime.isPrime.toPrimePair.F : Set L)ᶜ) ↔ a ∈ I.toPrime.toIdeal
    rw [I.toPrime.isPrime.toPrimePair.compl_F_eq_I]; rfl
  right_inv P := Order.JPrimeFilter.ext fun a ↦ by
    change a ∈ (((Order.JPrimeFilter.equivPrimePFilterFiniteSup L P).2.toPrimePair.I : Set L)ᶜ) ↔
      a ∈ P
    rw [((Order.JPrimeFilter.equivPrimePFilterFiniteSup L P).2.toPrimePair).compl_I_eq_F]
    exact Order.JPrimeFilter.mem_equivPrimePFilterFiniteSup_iff P a
  continuous_toFun := by
    rw [Order.JPrimeFilter.isTopologicalBasis_basicOpen.eq_generateFrom,
      continuous_generateFrom_iff]
    rintro _ ⟨a, rfl⟩
    have hpre : (fun I : HochsterDual L ↦
        (Order.JPrimeFilter.equivPrimePFilterFiniteSup L).symm
          ⟨I.toPrime.isPrime.toPrimePair.F, I.toPrime.isPrime.toPrimePair.F_isPrime⟩) ⁻¹'
        Order.JPrimeFilter.basicOpen (Order.finiteSupTopology L) a = HochsterDual.supp a := by
      ext I
      simp only [Set.mem_preimage, Order.JPrimeFilter.mem_basicOpen,
        Order.JPrimeFilter.mem_equivPrimePFilterFiniteSup_symm_iff, HochsterDual.mem_supp]
      change a ∈ (I.toPrime.isPrime.toPrimePair.F : Set L) ↔ a ∉ I.toPrime.toIdeal
      rw [← I.toPrime.isPrime.toPrimePair.compl_I_eq_F]; rfl
    rw [hpre]; exact HochsterDual.isOpen_supp a
  continuous_invFun := continuous_generateFrom_iff.mpr <| by
    rintro _ ⟨a, rfl⟩
    have hpre : (fun P : Order.JPrimeFilter (Order.finiteSupTopology L) ↦
        (⟨⟨(Order.JPrimeFilter.equivPrimePFilterFiniteSup L P).2.toPrimePair.I,
          (Order.JPrimeFilter.equivPrimePFilterFiniteSup L P).2.toPrimePair.I_isPrime⟩⟩ :
          HochsterDual L)) ⁻¹' HochsterDual.supp a =
        Order.JPrimeFilter.basicOpen (Order.finiteSupTopology L) a := by
      ext P
      simp only [Set.mem_preimage, HochsterDual.mem_supp, Order.JPrimeFilter.mem_basicOpen]
      change a ∉ ((Order.JPrimeFilter.equivPrimePFilterFiniteSup L P).1 : Set L)ᶜ ↔ a ∈ P
      rw [Set.mem_compl_iff, not_not]
      exact Order.JPrimeFilter.mem_equivPrimePFilterFiniteSup_iff P a
    rw [hpre]; exact Order.JPrimeFilter.isOpen_basicOpen a

@[simp, grind =] lemma mem_hochsterDualHomeomorphJPrimeFilter_iff (I : HochsterDual L) (a : L) :
    a ∈ hochsterDualHomeomorphJPrimeFilter L I ↔ a ∉ I.toPrime.toIdeal := by
  change a ∈ (I.toPrime.isPrime.toPrimePair.F : Set L) ↔ a ∉ I.toPrime.toIdeal
  rw [← I.toPrime.isPrime.toPrimePair.compl_I_eq_F]; rfl

@[simp, grind =] lemma mem_hochsterDualHomeomorphJPrimeFilter_symm_iff
    (P : Order.JPrimeFilter (Order.finiteSupTopology L)) (a : L) :
    a ∈ ((hochsterDualHomeomorphJPrimeFilter L).symm P).toPrime.toIdeal ↔ a ∉ P := by
  change a ∈ ((Order.JPrimeFilter.equivPrimePFilterFiniteSup L P).1 : Set L)ᶜ ↔ a ∉ P
  exact not_congr (Order.JPrimeFilter.mem_equivPrimePFilterFiniteSup_iff P a)

/-- For any bounded distributive lattice `L`, `HochsterDual L` is a spectral space. -/
instance HochsterDual.instSpectralSpace : SpectralSpace (HochsterDual L) := by
  have _ : CompactSpace (HochsterDual L) := (hochsterDualHomeomorphJPrimeFilter L).symm.compactSpace
  exact (hochsterDualHomeomorphJPrimeFilter L).isOpenEmbedding.spectralSpace

/-- For any bounded distributive lattice `L`, `PrimeIdealSpectrum L` is a spectral space. -/
instance PrimeIdealSpectrum.instSpectralSpace : SpectralSpace (PrimeIdealSpectrum L) := by
  let eIso : L ≃o Lᵒᵈᵒᵈ := OrderIso.dualDual L
  let f : C(PrimeIdealSpectrum L, PrimeIdealSpectrum Lᵒᵈᵒᵈ) :=
    PrimeIdealSpectrum.comap (eIso.symm : BoundedLatticeHom Lᵒᵈᵒᵈ L)
  let g : C(PrimeIdealSpectrum Lᵒᵈᵒᵈ, PrimeIdealSpectrum L) :=
    PrimeIdealSpectrum.comap (eIso : BoundedLatticeHom L Lᵒᵈᵒᵈ)
  let eDouble : PrimeIdealSpectrum L ≃ₜ PrimeIdealSpectrum Lᵒᵈᵒᵈ :=
    { toFun := f, invFun := g
      left_inv := fun _ ↦ PrimeIdealSpectrum.ext_mem fun _ ↦ Iff.rfl
      right_inv := fun _ ↦ PrimeIdealSpectrum.ext_mem fun _ ↦ Iff.rfl
      continuous_toFun := f.continuous, continuous_invFun := g.continuous }
  let e : PrimeIdealSpectrum L ≃ₜ HochsterDual Lᵒᵈ :=
    eDouble.trans (hochsterDualHomeomorphDual Lᵒᵈ).symm
  have _ : CompactSpace (PrimeIdealSpectrum L) := e.symm.compactSpace
  exact e.isOpenEmbedding.spectralSpace
end SpectralSpace

section Sierpinski
/-- Sierpiński-space reformulation of the open-support adjunction:
`C(X, HochsterDual L) ≃ BoundedLatticeHom L C(X, Prop)`. -/
def bddLatOpenSierpinskiEquiv (X : Type v) [TopologicalSpace X]
    (L : Type u) [Lattice L] [BoundedOrder L] :
    C(X, HochsterDual L) ≃ BoundedLatticeHom L C(X, Prop) :=
  let eHom : BoundedLatticeHom L (Opens X) ≃ BoundedLatticeHom L C(X, Prop) :=
    { toFun := fun σ ↦
        ((opensOrderIsoContinuousProp X : BoundedLatticeHom (Opens X) C(X, Prop))).comp σ
      invFun := fun τ ↦
        ((opensOrderIsoContinuousProp X).symm : BoundedLatticeHom C(X, Prop) (Opens X)).comp τ
      left_inv := fun _ ↦ BoundedLatticeHom.ext fun _ ↦ Opens.ext (by ext x; simp)
      right_inv := fun _ ↦ BoundedLatticeHom.ext fun _ ↦ ContinuousMap.ext fun x ↦ by
        simp }
  (bddLatOpenHomEquiv X L).trans eHom

@[simp, grind =] lemma bddLatOpenSierpinskiEquiv_apply {X : Type v} [TopologicalSpace X]
    {L : Type u} [Lattice L] [BoundedOrder L] (f : C(X, HochsterDual L)) (a : L) (x : X) :
    bddLatOpenSierpinskiEquiv X L f a x ↔ a ∉ (f x).toPrime.toIdeal := by
  simp [bddLatOpenSierpinskiEquiv]
end Sierpinski

/-! ### Non-vacuity and non-distributive bounded lattice witnesses -/

section Witnesses

/-- Helper constructing a principal prime ideal `Set.Iic c` in `Fin 3` for `c < 2`. -/
private def finThreePrime (c : Fin 3) (hc : c < 2) : PrimeIdealSpectrum (Fin 3) :=
  PrimeIdealSpectrum.ofPred (fun a : Fin 3 ↦ a ≤ c) (Fin.zero_le c) (not_le_of_gt hc)
    (fun _ _ hab hbc ↦ hab.trans hbc) (fun _ _ ha hb ↦ sup_le ha hb)
    (fun a b hab ↦ (le_total a b).elim (fun h ↦ Or.inl (by rwa [inf_eq_left.mpr h] at hab))
      (fun h ↦ Or.inr (by rwa [inf_eq_right.mpr h] at hab)))

/-- `PrimeIdealSpectrum (Fin 3)` is nontrivial. -/
theorem nontrivial_primeIdealSpectrum_fin_three : Nontrivial (PrimeIdealSpectrum (Fin 3)) := by
  refine ⟨⟨finThreePrime 0 (by decide), finThreePrime 1 (by decide), fun h ↦ ?_⟩⟩
  have h1 : (1 : Fin 3) ∈ (finThreePrime 1 (by decide)).toIdeal :=
    (PrimeIdealSpectrum.mem_ofPred).mpr le_rfl
  rw [← h] at h1
  exact absurd ((PrimeIdealSpectrum.mem_ofPred).mp h1) (by decide)

/-- `HochsterDual (Fin 3)` is nontrivial. -/
theorem nontrivial_hochsterDual_fin_three : Nontrivial (HochsterDual (Fin 3)) := by
  obtain ⟨I, J, hne⟩ := nontrivial_primeIdealSpectrum_fin_three
  exact ⟨⟨⟨I⟩, ⟨J⟩, fun h ↦ hne (congrArg HochsterDual.toPrime h)⟩⟩

/-- `PrimeIdealSpectrum (Fin 3)` does not carry the discrete topology. -/
theorem not_discreteTopology_primeIdealSpectrum_fin_three :
    ¬ DiscreteTopology (PrimeIdealSpectrum (Fin 3)) := by
  intro _
  let I₀ := finThreePrime 0 (by decide); let I₁ := finThreePrime 1 (by decide)
  have hmem : I₀ ∈ closure ({I₁} : Set (PrimeIdealSpectrum (Fin 3))) :=
    (PrimeIdealSpectrum.mem_closure_singleton_iff I₀ I₁).mpr fun _ hx ↦
      le_trans hx (by decide : (0 : Fin 3) ≤ 1)
  rw [(isClosed_discrete ({I₁} : Set (PrimeIdealSpectrum (Fin 3)))).closure_eq,
    Set.mem_singleton_iff] at hmem
  have h1 : (1 : Fin 3) ∈ I₁.toIdeal := (PrimeIdealSpectrum.mem_ofPred).mpr le_rfl
  rw [← hmem] at h1
  exact absurd ((PrimeIdealSpectrum.mem_ofPred).mp h1) (by decide)

/-- The non-distributive diamond lattice `ModularM (Fin 3)` has empty prime ideal spectrum. -/
theorem isEmpty_primeIdealSpectrum_modularM_fin_three :
    IsEmpty (PrimeIdealSpectrum (ModularM (Fin 3))) := by
  refine ⟨fun I ↦ I.top_notMem ?_⟩
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hmem : ∀ {i j : Fin 3}, i ≠ j →
      ModularM.atom i ∈ I.toIdeal ∨ ModularM.atom j ∈ I.toIdeal := fun hij ↦ by
    rw [← I.inf_mem_iff, ModularM.atom_inf_atom_of_ne hij]; exact I.bot_mem
  have htop : ∀ {i j : Fin 3}, i ≠ j → ModularM.atom i ∈ I.toIdeal →
      ModularM.atom j ∈ I.toIdeal → (⊤ : ModularM (Fin 3)) ∈ I.toIdeal := fun hij hi hj ↦ by
    rw [ModularM.top_eq, ← ModularM.atom_sup_atom_of_ne hij]; exact I.sup_mem_iff.mpr ⟨hi, hj⟩
  rcases hmem h01 with h0 | h1
  · rcases hmem h12 with h1 | h2
    · exact htop h01 h0 h1
    · exact htop h02 h0 h2
  · rcases hmem h02 with h0 | h2
    · exact htop h01 h0 h1
    · exact htop h12 h1 h2

/-- Adjoining a new top element to `ModularM (Fin 3)` yields a non-distributive bounded lattice. -/
theorem not_distrib_withTop_modularM_fin_three :
    ∃ x y z : WithTop (ModularM (Fin 3)), ¬ ((x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) := by
  obtain ⟨x, y, z, h⟩ := ModularM.not_distrib_fin_three
  refine ⟨(x : WithTop _), (y : WithTop _), (z : WithTop _), ?_⟩
  simpa only [← WithTop.coe_sup, ← WithTop.coe_inf, WithTop.coe_le_coe] using h

/-- For any bounded lattice `L`, `WithTop.coe '' Set.univ` is a prime ideal in `WithTop L`. -/
private def withTopPrimeIdeal {L : Type u} [Lattice L] [BoundedOrder L] :
    PrimeIdealSpectrum (WithTop L) :=
  PrimeIdealSpectrum.ofPred (fun x : WithTop L ↦ x ≤ ((⊤ : L) : WithTop L))
    bot_le (by simp) (fun _ _ hxy hy ↦ hxy.trans hy) (fun _ _ hx hy ↦ sup_le hx hy)
    (fun x y hxy ↦ by
      cases x with
      | top => cases y with
        | top => exact absurd hxy (by simp)
        | coe _ => exact Or.inr (WithTop.coe_le_coe.mpr le_top)
      | coe _ => exact Or.inl (WithTop.coe_le_coe.mpr le_top))

/-- The non-distributive bounded lattice `WithTop (ModularM (Fin 3))` has nonempty spectrum. -/
theorem nonempty_primeIdealSpectrum_withTop_modularM_fin_three :
    Nonempty (PrimeIdealSpectrum (WithTop (ModularM (Fin 3)))) := ⟨withTopPrimeIdeal⟩

/-- The non-distributive bounded lattice `WithTop (ModularM (Fin 3))` has nonempty Hochster dual.
-/
theorem nonempty_hochsterDual_withTop_modularM_fin_three :
    Nonempty (HochsterDual (WithTop (ModularM (Fin 3)))) := ⟨⟨withTopPrimeIdeal⟩⟩

end Witnesses

end Papers.arxiv_2307_12391
