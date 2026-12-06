module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgenii Reznichenko, "Almost
   paratopological groups", arXiv:2306.06241v1, https://arxiv.org/abs/2306.06241. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactness.LindelofSigma
public import PaperLib.Topology.Metrizable.CardinalInvariants
public import PaperLib.Topology.Metrizable.Stratifiable
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.LocallyFinite

import Mathlib.Topology.Separation.Regular

/-!
# Definitions, Extent, $\omega$-Cellularity, $\Sigma$-Spaces, and Mal'tsev Operations

This module formalizes Section 2 (`defs.tex`) and the Mal'tsev operation definitions from Section 1
(`intro.tex`) of Evgenii Reznichenko, *Almost paratopological groups* (`arXiv:2306.06241v1`):

- Topological indistinguishability (`Inseparable`) and $T_0$ separation quotients
  (`SeparationQuotient`);
- Countable extent (`HasCountableExtent`), the Suslin / ccc property
  (`TopologicalSpace.cellularity X ≤ Cardinal.aleph0`), and $\omega$-cellular spaces
  (`IsOmegaCellular`), together with preservation under continuous surjections and the implication
  $\omega$-cellular $\implies$ ccc;
- $\Sigma$-spaces (`IsSigmaSpace`), $\sigma$-countably compact spaces (`IsSigmaCountablyCompact`),
  and closely $\sigma$-countably compact spaces (`IsCloselySigmaCountablyCompact`), together with
  the bridge `TopologicalSpace.IsSigmaSpace.toReznichenkoSigmaSpace` from closed point-network
  $\Sigma$-spaces and Statement 1 characterizing $\Sigma$-spaces with countable extent;
- Separately continuous Mal'tsev operations (`IsMaltsevOp`, `IsSeparatelyContinuousMaltsevOp`),
  the canonical group Mal'tsev operation $M_G(x, y, z) = x y^{-1} z$, and retraction stability.

## Main declarations

- `HasCountableExtent`, `hasCountableExtent_iff`, `HasCountableExtent.of_lindelofSpace`,
  `HasCountableExtent.of_isClosed`, `Homeomorph.hasCountableExtent_iff`: countable extent and
  its Lindelöf, closed-subspace, and homeomorphism inheritance.
- `IsOmegaCellular`, `isOmegaCellular_iff`, `IsOmegaCellular.countable_of_isCellularFamily`,
  `IsOmegaCellular.cellularity_le_aleph0`, `IsOmegaCellular.of_continuous_surjective`,
  `Homeomorph.isOmegaCellular_iff`: $\omega$-cellular spaces and their ccc property.
- `IsSigmaSpace`, `isSigmaSpace_iff`, `TopologicalSpace.IsSigmaSpace.toReznichenkoSigmaSpace`,
  `IsSigmaCountablyCompact`, `IsCloselySigmaCountablyCompact`,
  `IsCloselySigmaCountablyCompact.isSigmaCountablyCompact`,
  `isSigmaSpace_and_hasCountableExtent_of_countable_network`,
  `isSigmaSpace_and_hasCountableExtent_iff_countable_network`,
  `IsCloselySigmaCountablyCompact.exists_countable_network`,
  `IsCloselySigmaCountablyCompact.isSigmaSpace_and_hasCountableExtent`,
  `CountablyCompactSpace.isCloselySigmaCountablyCompact`,
  `TopologicalSpace.IsLindelofSigma.exists_countable_network_of_regularSpace`,
  `IsLindelofSigma.isSigmaSpace_and_hasCountableExtent_of_regularSpace`,
  `SigmaCompactSpace.isSigmaSpace_and_hasCountableExtent_of_regularSpace`,
  `IsSigmaSpace.of_isClosed`: $\Sigma$-spaces and Statement 1.
- `IsMaltsevOp`, `IsSeparatelyContinuousMaltsevOp`, `groupMaltsevOp`,
  `isMaltsevOp_groupMaltsevOp`, `isSeparatelyContinuousMaltsevOp_groupMaltsevOp`,
  `isMaltsevOp_retract`: Mal'tsev operations on spaces, quasitopological groups, and retracts.

## Source correspondence

- `intro.tex` (lines 18--28): `IsMaltsevOp`,
  `IsSeparatelyContinuousMaltsevOp`, `groupMaltsevOp`, `isMaltsevOp_groupMaltsevOp`,
  `isSeparatelyContinuousMaltsevOp_groupMaltsevOp`, `isMaltsevOp_retract`.
- `defs.tex`:
  - Lines 19--20 (topological indistinguishability): Mathlib `Inseparable`
    (`inseparable_iff_mem_closure`).
  - Line 23 (countable extent): `HasCountableExtent`, `hasCountableExtent_iff`.
  - Lines 25--29 (ccc and $\omega$-cellularity): `IsOmegaCellular`,
    `IsOmegaCellular.countable_of_isCellularFamily`, `IsOmegaCellular.cellularity_le_aleph0`.
  - Lines 32--37 ($\Sigma$-spaces, Lindel\"of $\Sigma$-spaces, $\sigma$-compact spaces):
    `IsSigmaSpace`, `TopologicalSpace.IsSigmaSpace.toReznichenkoSigmaSpace`,
    `IsLindelofSigma.isSigmaSpace_and_hasCountableExtent_of_regularSpace`,
    `SigmaCompactSpace.isSigmaSpace_and_hasCountableExtent_of_regularSpace`.
  - Lines 39--48 (Statement 1):
    `isSigmaSpace_and_hasCountableExtent_iff_countable_network` (and unconditional converse
    `isSigmaSpace_and_hasCountableExtent_of_countable_network`).
  - Lines 51--54 ($\sigma$-countably compact and closely $\sigma$-countably compact):
    `IsSigmaCountablyCompact`, `IsCloselySigmaCountablyCompact`,
    `IsCloselySigmaCountablyCompact.isSigmaSpace_and_hasCountableExtent`.

## Formalization notes

- Statement 1 (`defs.tex:39-48`) requires `[T1Space X]` for the forward direction; without $T_1$,
  the forward direction fails even for regular topological groups (documented with a
  machine-checked counterexample in `README.md` and `Examples.lean`).
- `HasCountableExtent` is defined directly here rather than imported from
  `PaperLib.Topology.ContinuousMap.FunctionallyCountable`, because that module collides with
  `PaperLib.Topology.Compactness.Pseudocompact` (a transitive dependency of
  `PaperLib.Topology.Compactness.LindelofSigma`) on `TopologicalSpace.IsDiscreteFamily.closure`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2306_06241

/-! ### Countable extent -/

/-- A topological space `X` has *countable extent* if every closed discrete subset of `X` is at
most countable. -/
def HasCountableExtent (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ D : Set X, IsClosed D → DiscreteTopology D → D.Countable

/-- Unfolding equivalence for `HasCountableExtent`. -/
@[simp, grind =]
theorem hasCountableExtent_iff {X : Type*} [TopologicalSpace X] :
    HasCountableExtent X ↔ ∀ D : Set X, IsClosed D → DiscreteTopology D → D.Countable :=
  Iff.rfl

/-- Every Lindelöf space has countable extent. -/
theorem HasCountableExtent.of_lindelofSpace {X : Type*} [TopologicalSpace X] [LindelofSpace X] :
    HasCountableExtent X := by
  classical
  intro D hD hDisc
  have hopen : ∀ x : D, ∃ U : Set X, IsOpen U ∧ U ∩ D = {x.1} := by
    intro x
    have h1 : IsOpen ({x} : Set D) := isOpen_discrete _
    rw [isOpen_induced_iff] at h1
    obtain ⟨U, hUo, hUeq⟩ := h1
    refine ⟨U, hUo, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hyU, hyD⟩
      have : (⟨y, hyD⟩ : D) ∈ ({x} : Set D) := by
        rw [← hUeq]
        exact hyU
      exact congrArg Subtype.val (Set.mem_singleton_iff.1 this)
    · rintro rfl
      have : x ∈ ({x} : Set D) := rfl
      rw [← hUeq] at this
      exact ⟨this, x.2⟩
  choose U hUo hUD using hopen
  let V : X → Set X := fun x ↦ if hx : x ∈ D then U ⟨x, hx⟩ else ∅
  obtain ⟨s, hscnt, hscov⟩ := hD.isLindelof.elim_nhds_subcover V fun x hxD ↦ by
    have hVx : V x = U ⟨x, hxD⟩ := dite_eq_left hxD
    rw [hVx]
    have hxmem : x ∈ U ⟨x, hxD⟩ ∩ D := by
      rw [hUD ⟨x, hxD⟩]
      exact Set.mem_singleton _
    exact (hUo ⟨x, hxD⟩).mem_nhds hxmem.1
  have hDsub : D ⊆ s := by
    intro x hxD
    obtain ⟨y, hys, hxVy⟩ := Set.mem_iUnion₂.1 (hscov.2 hxD)
    by_cases hyD : y ∈ D
    · have hVy : V y = U ⟨y, hyD⟩ := dite_eq_left hyD
      rw [hVy] at hxVy
      have : x ∈ U ⟨y, hyD⟩ ∩ D := ⟨hxVy, hxD⟩
      rw [hUD ⟨y, hyD⟩, Set.mem_singleton_iff] at this
      subst this
      exact hys
    · have hVy : V y = ∅ := dite_eq_right hyD
      rw [hVy] at hxVy
      exact hxVy.elim
  exact hscnt.mono hDsub

/-- A closed subspace of a space with countable extent has countable extent. -/
theorem HasCountableExtent.of_isClosed {X : Type*} [TopologicalSpace X] (hX : HasCountableExtent X)
    {F : Set X} (hF : IsClosed F) : HasCountableExtent F := by
  intro D hD hDisc
  have hD' : IsClosed ((↑) '' D : Set X) := hF.isClosedMap_subtype_val D hD
  have hy_mem : ∀ y : ↥((↑) '' D : Set X), ∃ w ∈ D, (w : X) = y.1 := fun y ↦ y.2
  have hinv_cont : Continuous (fun y : ↥((↑) '' D : Set X) ↦
      (⟨Classical.choose (hy_mem y), (Classical.choose_spec (hy_mem y)).1⟩ : D)) := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.subtype_mk ?_ _
    have heq : (fun y : ↥((↑) '' D : Set X) ↦ ((Classical.choose (hy_mem y) : F) : X)) =
        Subtype.val := funext fun y ↦ (Classical.choose_spec (hy_mem y)).2
    exact continuous_subtype_val.congr fun y ↦ (congrFun heq y).symm
  let e : D ≃ₜ ↥((↑) '' D : Set X) :=
    { toFun := fun x ↦ ⟨x.1, x.1, x.2, rfl⟩
      invFun := fun y ↦ ⟨Classical.choose (hy_mem y), (Classical.choose_spec (hy_mem y)).1⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext
        (Classical.choose_spec (hy_mem ⟨x.1, x.1, x.2, rfl⟩)).2)
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (hy_mem y)).2
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun x ↦ ⟨x.1, x.2, rfl⟩
      continuous_invFun := hinv_cont }
  have hDisc' : DiscreteTopology ↥((↑) '' D : Set X) :=
    @Homeomorph.discreteTopology _ _ _ _ hDisc e
  have := (hX ((↑) '' D) hD' hDisc').to_subtype
  exact Function.Injective.countable
    (f := fun x : D ↦ (⟨x.1, x.1, x.2, rfl⟩ : ↥((↑) '' D : Set X)))
    fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : ↥((↑) '' D : Set X) ↦ z.1) h))

/-- Homeomorphisms preserve countable extent. -/
theorem Homeomorph.hasCountableExtent_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : HasCountableExtent X ↔ HasCountableExtent Y := by
  constructor
  · intro hX D hD hDisc
    have hD' : IsClosed (e.symm '' D) := (e.symm.isClosed_image).2 hD
    let φ : D ≃ₜ ↥(e.symm '' D) :=
      { toFun := fun y ↦ ⟨e.symm y.1, ⟨y.1, y.2, rfl⟩⟩
        invFun := fun x ↦ ⟨e x.1, by obtain ⟨y, hy, hyx⟩ := x.2; rw [← hyx]; simpa using hy⟩
        left_inv := fun y ↦ by ext; simp
        right_inv := fun x ↦ by ext; simp
        continuous_toFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk
          fun y ↦ ⟨y.1, y.2, rfl⟩
        continuous_invFun := (e.continuous.comp continuous_subtype_val).subtype_mk
          fun x ↦ by
            dsimp only [Function.comp_apply]
            obtain ⟨y, hy, hyx⟩ := x.2
            rw [← hyx]
            simpa using hy }
    have hDisc' : DiscreteTopology ↥(e.symm '' D) := φ.discreteTopology
    have := (hX (e.symm '' D) hD' hDisc').to_subtype
    exact Function.Injective.countable
      (f := fun y : D ↦ (⟨e.symm y.1, ⟨y.1, y.2, rfl⟩⟩ : ↥(e.symm '' D)))
      fun a b h ↦ Subtype.ext (e.symm.injective (congrArg Subtype.val h))
  · intro hY D hD hDisc
    have hD' : IsClosed (e '' D) := (e.isClosed_image).2 hD
    let φ : D ≃ₜ ↥(e '' D) :=
      { toFun := fun y ↦ ⟨e y.1, ⟨y.1, y.2, rfl⟩⟩
        invFun := fun x ↦ ⟨e.symm x.1, by obtain ⟨y, hy, hyx⟩ := x.2; rw [← hyx]; simpa using hy⟩
        left_inv := fun y ↦ by ext; simp
        right_inv := fun x ↦ by ext; simp
        continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk
          fun y ↦ ⟨y.1, y.2, rfl⟩
        continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk
          fun x ↦ by
            dsimp only [Function.comp_apply]
            obtain ⟨y, hy, hyx⟩ := x.2
            rw [← hyx]
            simpa using hy }
    have hDisc' : DiscreteTopology ↥(e '' D) := φ.discreteTopology
    have := (hY (e '' D) hD' hDisc').to_subtype
    exact Function.Injective.countable
      (f := fun y : D ↦ (⟨e y.1, ⟨y.1, y.2, rfl⟩⟩ : ↥(e '' D)))
      fun a b h ↦ Subtype.ext (e.injective (congrArg Subtype.val h))

/-! ### $\omega$-cellular spaces and the Suslin (ccc) property -/

/-- A topological space `X` is *$\omega$-cellular* if every family `ℒ` of $G_\delta$ subsets of `X`
contains a countable subfamily `ℳ ⊆ ℒ` with $\overline{\bigcup \mathcal{L}} =
\overline{\bigcup \mathcal{M}}$. -/
def IsOmegaCellular (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ ℒ : Set (Set X), (∀ S ∈ ℒ, IsGδ S) → ∃ ℳ ⊆ ℒ, ℳ.Countable ∧ closure (⋃₀ ℒ) = closure (⋃₀ ℳ)

/-- Unfolding equivalence for `IsOmegaCellular`. -/
@[simp, grind =]
theorem isOmegaCellular_iff {X : Type*} [TopologicalSpace X] :
    IsOmegaCellular X ↔
      ∀ ℒ : Set (Set X), (∀ S ∈ ℒ, IsGδ S) →
        ∃ ℳ ⊆ ℒ, ℳ.Countable ∧ closure (⋃₀ ℒ) = closure (⋃₀ ℳ) :=
  Iff.rfl

/-- Every disjoint family of nonempty open sets in an $\omega$-cellular space is countable. -/
theorem IsOmegaCellular.countable_of_isCellularFamily {X : Type*} [TopologicalSpace X]
    (hX : IsOmegaCellular X) {𝒞 : Set (Set X)} (h𝒞 : TopologicalSpace.IsCellularFamily 𝒞) :
    𝒞.Countable := by
  obtain ⟨ℳ, hℳsub, hℳcnt, hcl⟩ := hX 𝒞 (fun U hU ↦ (h𝒞.isOpen hU).isGδ)
  have heq : 𝒞 = ℳ := by
    refine Set.Subset.antisymm (fun U hU ↦ ?_) hℳsub
    obtain ⟨x, hxU⟩ := h𝒞.nonempty hU
    have hxcl : x ∈ closure (⋃₀ ℳ) := by
      rw [← hcl]
      exact subset_closure ⟨U, hU, hxU⟩
    rw [mem_closure_iff] at hxcl
    obtain ⟨y, hyU, V, hVℳ, hyV⟩ := hxcl U (h𝒞.isOpen hU) hxU
    by_cases hUV : U = V
    · rwa [hUV]
    · exfalso
      exact Set.disjoint_left.1 (h𝒞.pairwiseDisjoint hU (hℳsub hVℳ) hUV) hyU hyV
  rwa [heq]

/-- Every $\omega$-cellular space has the Suslin (ccc) property: $\mathrm{cellularity}(X) \le
\aleph_0$. -/
theorem IsOmegaCellular.cellularity_le_aleph0 {X : Type*} [TopologicalSpace X]
    (hX : IsOmegaCellular X) : TopologicalSpace.cellularity X ≤ Cardinal.aleph0 := by
  rw [TopologicalSpace.cellularity_def]
  refine csSup_le (TopologicalSpace.nonempty_cellularity_set (X := X)) ?_
  rintro _ ⟨𝒞, h𝒞, rfl⟩
  exact Cardinal.le_aleph0_iff_set_countable.2 (hX.countable_of_isCellularFamily h𝒞)

/-- Continuous surjective images of $\omega$-cellular spaces are $\omega$-cellular. -/
theorem IsOmegaCellular.of_continuous_surjective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IsOmegaCellular X) {f : X → Y} (hf : Continuous f)
    (hsurj : Function.Surjective f) : IsOmegaCellular Y := by
  intro ℒ hℒ
  let ℒ' : Set (Set X) := (Set.preimage f) '' ℒ
  have hℒ' : ∀ S ∈ ℒ', IsGδ S := by
    rintro _ ⟨T, hT, rfl⟩
    exact (hℒ T hT).preimage hf
  obtain ⟨ℳ', hℳ'sub, hℳ'cnt, hcl'⟩ := hX ℒ' hℒ'
  have hchoose : ∀ S ∈ ℳ', ∃ T ∈ ℒ, f ⁻¹' T = S := fun S hS ↦ hℳ'sub hS
  choose φ hφ using hchoose
  have := hℳ'cnt.to_subtype
  let ℳ : Set (Set Y) := Set.range fun S : ℳ' ↦ φ S.1 S.2
  refine ⟨ℳ, ?_, Set.countable_range _, ?_⟩
  · rintro _ ⟨S, rfl⟩
    exact (hφ S.1 S.2).1
  · have hpre_eq : f ⁻¹' (⋃₀ ℒ) = ⋃₀ ℒ' := by
      ext x
      simp [ℒ']
    have hpre_ℳ : f ⁻¹' (⋃₀ ℳ) = ⋃₀ ℳ' := by
      ext x
      simp only [Set.mem_preimage, Set.mem_sUnion, ℳ, Set.mem_range, Subtype.exists]
      constructor
      · rintro ⟨T, ⟨S, hS, hTeq⟩, hx⟩
        refine ⟨S, hS, ?_⟩
        rw [← (hφ S hS).2, hTeq]
        exact hx
      · rintro ⟨S, hS, hx⟩
        refine ⟨φ S hS, ⟨S, hS, rfl⟩, ?_⟩
        change x ∈ f ⁻¹' φ S hS
        rw [(hφ S hS).2]
        exact hx
    have himg_ℒ : f '' (⋃₀ ℒ') = ⋃₀ ℒ := by
      rw [← hpre_eq, Set.image_preimage_eq _ hsurj]
    have himg_ℳ : f '' (⋃₀ ℳ') = ⋃₀ ℳ := by
      rw [← hpre_ℳ, Set.image_preimage_eq _ hsurj]
    have hcl_img : f '' closure (⋃₀ ℒ') = f '' closure (⋃₀ ℳ') := by rw [hcl']
    refine Set.Subset.antisymm (closure_minimal ?_ isClosed_closure)
      (closure_mono fun y hy ↦ by
        rcases hy with ⟨_, ⟨T, rfl⟩, hyT⟩
        exact Set.mem_sUnion.2 ⟨φ T.1 T.2, (hφ T.1 T.2).1, hyT⟩)
    rw [← himg_ℒ]
    calc
      f '' (⋃₀ ℒ') ⊆ f '' closure (⋃₀ ℒ') := Set.image_mono subset_closure
      _ = f '' closure (⋃₀ ℳ') := hcl_img
      _ ⊆ closure (f '' (⋃₀ ℳ')) := image_closure_subset_closure_image hf
      _ = closure (⋃₀ ℳ) := by rw [himg_ℳ]

/-- Homeomorphisms preserve $\omega$-cellularity. -/
theorem Homeomorph.isOmegaCellular_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : IsOmegaCellular X ↔ IsOmegaCellular Y :=
  ⟨fun hX ↦ hX.of_continuous_surjective e.continuous e.surjective,
   fun hY ↦ hY.of_continuous_surjective e.symm.continuous e.symm.surjective⟩

/-! ### $\Sigma$-spaces and $\sigma$-countably compact spaces -/

/-- A topological space `X` is a *$\Sigma$-space* (in Reznichenko's sense, `defs.tex:32-34`) if
there exist a countable sequence of locally finite families `𝒮 : ℕ → Set (Set X)` and a cover `𝒞`
of `X` by closed countably compact sets such that `⋃ n, 𝒮 n` is a network modulo `𝒞`.

Whereas `TopologicalSpace.IsSigmaSpace` (`PaperLib.Topology.Metrizable.Stratifiable`) requires
a $\sigma$-locally finite closed point-network $\mathcal{N}$ (Nagami's strong $\Sigma$-spaces),
Reznichenko (`defs.tex:32-34`) uses the more general Nagami $\Sigma$-space definition via a
$\sigma$-locally finite family $\mathcal{S}$ forming a network modulo a cover $\mathcal{C}$ by
closed countably compact sets; see `TopologicalSpace.IsSigmaSpace.toReznichenkoSigmaSpace`. -/
def IsSigmaSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ (𝒮 : ℕ → Set (Set X)) (𝒞 : Set (Set X)),
    (∀ n, LocallyFinite (fun s : ↥(𝒮 n) ↦ (s : Set X))) ∧
    (∀ C ∈ 𝒞, IsClosed C ∧ IsCountablyCompact C) ∧
    ⋃₀ 𝒞 = Set.univ ∧
    TopologicalSpace.IsNetworkMod (⋃ n, 𝒮 n) 𝒞

/-- Unfolding equivalence for `IsSigmaSpace`. -/
@[simp, grind =]
theorem isSigmaSpace_iff {X : Type*} [TopologicalSpace X] :
    IsSigmaSpace X ↔
      ∃ (𝒮 : ℕ → Set (Set X)) (𝒞 : Set (Set X)),
        (∀ n, LocallyFinite (fun s : ↥(𝒮 n) ↦ (s : Set X))) ∧
        (∀ C ∈ 𝒞, IsClosed C ∧ IsCountablyCompact C) ∧
        ⋃₀ 𝒞 = Set.univ ∧
        TopologicalSpace.IsNetworkMod (⋃ n, 𝒮 n) 𝒞 :=
  Iff.rfl

/-- Every space with a $\sigma$-locally finite closed point-network
(`TopologicalSpace.IsSigmaSpace`) is a $\Sigma$-space in Reznichenko's sense (`IsSigmaSpace`),
taking $\mathcal{C} = \{\overline{\{x\}} : x \in X\}$. -/
theorem TopologicalSpace.IsSigmaSpace.toReznichenkoSigmaSpace {X : Type*}
    [TopologicalSpace X] (hX : TopologicalSpace.IsSigmaSpace X) : IsSigmaSpace X := by
  obtain ⟨𝒩, h𝒩net, h𝒩slf, h𝒩cl⟩ := TopologicalSpace.isSigmaSpace_iff.1 hX
  obtain ⟨F, hF_union, hF_sub⟩ := TopologicalSpace.isSigmaLocallyFiniteCollection_iff.1 h𝒩slf
  let 𝒞 : Set (Set X) := Set.range fun x : X ↦ closure ({x} : Set X)
  refine ⟨F, 𝒞, fun n ↦ (hF_sub n).2, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨isClosed_closure, IsCompact.isCountablyCompact ?_⟩
    refine isCompact_iff_finite_subcover.2 fun U hUo hcov ↦ ?_
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.1 (hcov (subset_closure (Set.mem_singleton x)))
    obtain ⟨N, hN, hxN, hNU⟩ := TopologicalSpace.isTopologicalNetwork_iff.1 h𝒩net (hUo i) x hxi
    refine ⟨{i}, ?_⟩
    simpa using ((h𝒩cl N hN).closure_subset_iff.2 (Set.singleton_subset_iff.2 hxN)).trans hNU
  · ext x
    simp only [𝒞, Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
    exact ⟨x, subset_closure (Set.mem_singleton x)⟩
  · rintro _ ⟨x, rfl⟩ U hUo hclU
    have hxU : x ∈ U := hclU (subset_closure (Set.mem_singleton x))
    obtain ⟨N, hN, hxN, hNU⟩ := TopologicalSpace.isTopologicalNetwork_iff.1 h𝒩net hUo x hxU
    refine ⟨N, ?_, (h𝒩cl N hN).closure_subset_iff.2 (Set.singleton_subset_iff.2 hxN), hNU⟩
    rw [hF_union]
    exact hN

/-- A topological space `X` is *$\sigma$-countably compact* if it is a countable union of countably
compact subsets. -/
def IsSigmaCountablyCompact (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ (C : ℕ → Set X), (∀ n, IsCountablyCompact (C n)) ∧ (⋃ n, C n) = Set.univ

/-- Unfolding equivalence for `IsSigmaCountablyCompact`. -/
@[simp, grind =]
theorem isSigmaCountablyCompact_iff {X : Type*} [TopologicalSpace X] :
    IsSigmaCountablyCompact X ↔
      ∃ (C : ℕ → Set X), (∀ n, IsCountablyCompact (C n)) ∧ (⋃ n, C n) = Set.univ :=
  Iff.rfl

/-- A topological space `X` is *closely $\sigma$-countably compact* if it is a countable union of
closed countably compact subsets. -/
def IsCloselySigmaCountablyCompact (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ (C : ℕ → Set X), (∀ n, IsClosed (C n) ∧ IsCountablyCompact (C n)) ∧ (⋃ n, C n) = Set.univ

/-- Unfolding equivalence for `IsCloselySigmaCountablyCompact`. -/
@[simp, grind =]
theorem isCloselySigmaCountablyCompact_iff {X : Type*} [TopologicalSpace X] :
    IsCloselySigmaCountablyCompact X ↔
      ∃ (C : ℕ → Set X), (∀ n, IsClosed (C n) ∧ IsCountablyCompact (C n)) ∧
        (⋃ n, C n) = Set.univ :=
  Iff.rfl

/-- Unconditional converse of Statement 1: any space admitting a countable network modulo a cover
by closed countably compact sets is a $\Sigma$-space with countable extent. -/
theorem isSigmaSpace_and_hasCountableExtent_of_countable_network {X : Type*} [TopologicalSpace X]
    {𝒞 𝒩 : Set (Set X)} (h𝒞 : ∀ C ∈ 𝒞, IsClosed C ∧ IsCountablyCompact C)
    (hcov : ⋃₀ 𝒞 = Set.univ) (h𝒩cnt : 𝒩.Countable)
    (hnet : TopologicalSpace.IsNetworkMod 𝒩 𝒞) :
    IsSigmaSpace X ∧ HasCountableExtent X := by
  constructor
  · rcases 𝒩.eq_empty_or_nonempty with rfl | h𝒩ne
    · refine ⟨fun _ ↦ ∅, 𝒞, fun _ _ ↦ ⟨Set.univ, univ_mem, Set.toFinite _⟩, h𝒞, hcov, ?_⟩
      simpa using hnet
    · obtain ⟨f, hf⟩ := h𝒩cnt.exists_eq_range h𝒩ne
      refine ⟨fun n ↦ {f n}, 𝒞, fun _ _ ↦ ⟨Set.univ, univ_mem, Set.toFinite _⟩, h𝒞, hcov, ?_⟩
      have hunion : (⋃ n, ({f n} : Set (Set X))) = 𝒩 := by
        ext S
        simp [hf]
      rwa [hunion]
  · intro D hD hDisc
    have hcov_x : ∀ x : D, ∃ C ∈ 𝒞, (x : X) ∈ C := by
      intro x
      have hx : (x : X) ∈ ⋃₀ 𝒞 := by rw [hcov]; exact Set.mem_univ _
      exact Set.mem_sUnion.1 hx
    choose C hC_mem hxC using hcov_x
    have hfin : ∀ x : D, (D ∩ C x).Finite := by
      intro x
      let K : Set ↥(C x) := (↑) ⁻¹' D
      have hKcl : IsClosed K := hD.preimage continuous_subtype_val
      have hKdisc : DiscreteTopology K := by
        rw [discreteTopology_iff_isOpen_singleton]
        intro ⟨⟨y, hyC⟩, hyD⟩
        have hopen : IsOpen ({⟨y, hyD⟩} : Set D) := isOpen_discrete _
        rw [isOpen_induced_iff] at hopen ⊢
        obtain ⟨U, hUo, hUeq⟩ := hopen
        refine ⟨(↑) ⁻¹' U, hUo.preimage continuous_subtype_val, ?_⟩
        ext ⟨⟨z, hzC⟩, hzD⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq] at hUeq ⊢
        have : (⟨z, hzD⟩ : D) ∈ ({⟨y, hyD⟩} : Set D) ↔ z ∈ U := by
          rw [← hUeq]
          rfl
        simpa using this.symm
      have hCm : C x ∈ 𝒞 := hC_mem x
      have hKcc : IsCountablyCompact K :=
        (isCountablyCompact_iff_isCountablyCompact_univ.1 (h𝒞 (C x) hCm).2).of_isClosed_subset
          hKcl (Set.subset_univ K)
      have hKfin : K.Finite := by
        by_contra hKinf
        obtain ⟨a, haK, ha_acc⟩ := hKcc.exists_accPt_of_infinite Set.Subset.rfl hKinf
        have hopen_a : IsOpen ({⟨a, haK⟩} : Set K) := isOpen_discrete _
        rw [isOpen_induced_iff] at hopen_a
        obtain ⟨W, hWo, hWeq⟩ := hopen_a
        have haW : a ∈ W := by
          have : (⟨a, haK⟩ : K) ∈ ({⟨a, haK⟩} : Set K) := rfl
          rw [← hWeq] at this
          exact this
        obtain ⟨y1, hyC, ⟨hyW, hyK_mem⟩, hy_ne⟩ := by
          simpa [Filter.inf_principal] using accPt_iff_nhds.1 ha_acc W (hWo.mem_nhds haW)
        have hyK : (⟨⟨y1, hyC⟩, hyK_mem⟩ : K) ∈ ({⟨a, haK⟩} : Set K) := by
          rw [← hWeq]
          exact hyW
        exact hy_ne (congrArg Subtype.val (Set.mem_singleton_iff.1 hyK))
      have himg : ((↑) '' K : Set X) = D ∩ C x := by
        ext z
        simp only [K, Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
          exists_eq_right, Set.mem_inter_iff]
        tauto
      rw [← himg]
      exact hKfin.image _
    have hopenU : ∀ x : D, IsOpen ((D \ C x)ᶜ) := by
      intro x
      rw [isOpen_compl_iff]
      have hcl_sub : IsClosed ((↑) '' ((↑) ⁻¹' (D \ C x) : Set D) : Set X) :=
        hD.isClosedMap_subtype_val _ (isClosed_discrete _)
      have heq : ((↑) '' ((↑) ⁻¹' (D \ C x) : Set D) : Set X) = D \ C x := by
        ext z
        simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
          exists_eq_right, Set.mem_sdiff]
        tauto
      rwa [heq] at hcl_sub
    have hpick : ∀ x : D, ∃ S ∈ 𝒩, C x ⊆ S ∧ S ⊆ (D \ C x)ᶜ := by
      intro x
      refine hnet (hC_mem x) (hopenU x) ?_
      intro z hzC hzc
      exact hzc.2 hzC
    choose S hS𝒩 hCS hSU using hpick
    let 𝒩₀ : Set (Set X) := Set.range S
    have h𝒩₀cnt : 𝒩₀.Countable := h𝒩cnt.mono (by rintro _ ⟨x, rfl⟩; exact hS𝒩 x)
    have hsub_union : D ⊆ ⋃ N : 𝒩₀, (D ∩ (N : Set X)) := by
      intro y hyD
      refine Set.mem_iUnion.2 ⟨⟨S ⟨y, hyD⟩, ⟨⟨y, hyD⟩, rfl⟩⟩, hyD, ?_⟩
      exact hCS ⟨y, hyD⟩ (hxC ⟨y, hyD⟩)
    have hcnt_union : (⋃ N : 𝒩₀, (D ∩ (N : Set X))).Countable := by
      have := h𝒩₀cnt.to_subtype
      refine Set.countable_iUnion fun N ↦ ?_
      obtain ⟨x, hxN⟩ := N.2
      have hsubN : D ∩ (N : Set X) ⊆ D ∩ C x := by
        rw [← hxN]
        intro z ⟨hzD, hzS⟩
        refine ⟨hzD, ?_⟩
        have hzU := hSU x hzS
        by_contra hzCx
        exact hzU ⟨hzD, hzCx⟩
      exact ((hfin x).subset hsubN).countable
    exact hcnt_union.mono hsub_union

/-- **Statement 1** (`defs.tex:39-48`): a $T_1$ topological space $X$ is a $\Sigma$-space with
countable extent if and only if there exist a countable family $\mathcal{S}$ and a cover
$\mathcal{C}$ of $X$ by closed countably compact sets such that $\mathcal{S}$ is a network modulo
$\mathcal{C}$. -/
theorem isSigmaSpace_and_hasCountableExtent_iff_countable_network {X : Type*}
    [TopologicalSpace X] [T1Space X] :
    (IsSigmaSpace X ∧ HasCountableExtent X) ↔
      ∃ (𝒞 𝒩 : Set (Set X)),
        (∀ C ∈ 𝒞, IsClosed C ∧ IsCountablyCompact C) ∧
        ⋃₀ 𝒞 = Set.univ ∧
        𝒩.Countable ∧
        TopologicalSpace.IsNetworkMod 𝒩 𝒞 := by
  refine ⟨?_, fun ⟨𝒞, 𝒩, h𝒞, hcov, h𝒩cnt, hnet⟩ ↦
    isSigmaSpace_and_hasCountableExtent_of_countable_network h𝒞 hcov h𝒩cnt hnet⟩
  rintro ⟨⟨𝒮, 𝒞, h𝒮lf, h𝒞, hcov, hnet⟩, hExt⟩
  have hcnt_n : ∀ n : ℕ, (𝒮 n \ {∅}).Countable := by
    intro n
    let 𝒮' : Set (Set X) := 𝒮 n \ {∅}
    have hne_s : ∀ S : 𝒮', (S : Set X).Nonempty := by
      rintro ⟨S, _, hSne⟩
      exact Set.nonempty_iff_ne_empty.2 hSne
    choose pt hpt using hne_s
    let D : Set X := Set.range pt
    have hD_lf : ∀ x : X, ∃ U ∈ 𝓝 x, (U ∩ D).Finite := by
      intro x
      obtain ⟨U, hxU, hfinU⟩ := h𝒮lf n x
      refine ⟨U, hxU, ?_⟩
      let I : Set ↥(𝒮 n) := {s | ((s : Set X) ∩ U).Nonempty}
      have := hfinU.to_subtype
      refine (Set.finite_range (fun s : I ↦
        if hs : (s.1 : Set X) = ∅ then x else pt ⟨s.1.1, s.1.2, hs⟩)).subset ?_
      rintro _ ⟨hyU, ⟨s, rfl⟩⟩
      refine ⟨⟨⟨s.1, s.2.1⟩, ⟨pt s, hpt s, hyU⟩⟩, ?_⟩
      exact dite_eq_right s.2.2
    have hD_cl : IsClosed D := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro x hxD
      obtain ⟨U, hxU, hfinU⟩ := hD_lf x
      have hFcl : IsClosed (U ∩ D) := hfinU.isClosed
      have hxF : x ∉ U ∩ D := fun h ↦ hxD h.2
      have hnhds : U ∩ (U ∩ D)ᶜ ∈ 𝓝 x := Filter.inter_mem hxU (hFcl.isOpen_compl.mem_nhds hxF)
      refine Filter.mem_of_superset hnhds ?_
      intro y ⟨hyU, hyF⟩ hyD
      exact hyF ⟨hyU, hyD⟩
    have hD_disc : DiscreteTopology D := by
      rw [discreteTopology_iff_isOpen_singleton]
      intro d
      obtain ⟨U, hdU, hfinU⟩ := hD_lf d.1
      let F : Set X := (U ∩ D) \ {d.1}
      have hFcl : IsClosed F := (hfinU.sdiff).isClosed
      have hdF : d.1 ∉ F := fun h ↦ h.2 rfl
      have hUo : IsOpen (interior U ∩ Fᶜ) := isOpen_interior.inter hFcl.isOpen_compl
      rw [isOpen_induced_iff]
      refine ⟨interior U ∩ Fᶜ, hUo, ?_⟩
      ext y
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff, F, Set.mem_sdiff,
        Set.mem_singleton_iff, not_and, not_not]
      constructor
      · intro ⟨hyU, hyF⟩
        have hyU' : (y : X) ∈ U := interior_subset hyU
        exact Subtype.ext (hyF ⟨hyU', y.2⟩)
      · rintro rfl
        exact ⟨mem_interior_iff_mem_nhds.2 hdU, fun _ ↦ rfl⟩
    have hD_cnt : D.Countable := hExt D hD_cl hD_disc
    have hfib_fin : ∀ x : D, {S : 𝒮' | pt S = x.1}.Finite := by
      intro x
      obtain ⟨U, hxU, hfinU⟩ := h𝒮lf n x.1
      let I : Set ↥(𝒮 n) := {s | ((s : Set X) ∩ U).Nonempty}
      have := hfinU.to_subtype
      let inj : {S : 𝒮' | pt S = x.1} → I := fun S ↦
        ⟨⟨S.1.1, S.1.2.1⟩, ⟨x.1, by
          have hSpt : pt S.1 = x.1 := S.2
          have hm : pt S.1 ∈ (S.1 : Set X) := hpt S.1
          rw [hSpt] at hm
          exact hm, mem_of_mem_nhds hxU⟩⟩
      refine Finite.of_injective inj ?_
      intro S₁ S₂ h
      ext1
      apply Subtype.ext
      exact congrArg (fun z : I ↦ (z.1 : Set X)) h
    have h𝒮'cnt : Countable 𝒮' := by
      have := hD_cnt.to_subtype
      have hsub_eq : (Set.univ : Set 𝒮') = ⋃ x : D, {S : 𝒮' | pt S = x.1} := by
        ext S
        simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
        exact ⟨⟨pt S, ⟨S, rfl⟩⟩, rfl⟩
      have huniv_cnt : (Set.univ : Set 𝒮').Countable := by
        rw [hsub_eq]
        exact Set.countable_iUnion fun x ↦ (hfib_fin x).countable
      exact Set.countable_univ_iff.1 huniv_cnt
    exact Set.to_countable 𝒮'
  let 𝒩 : Set (Set X) := (⋃ n : ℕ, (𝒮 n \ {∅})) ∪ {∅}
  refine ⟨𝒞, 𝒩, h𝒞, hcov, (Set.countable_iUnion hcnt_n).union (Set.countable_singleton ∅), ?_⟩
  intro C hC U hUo hCU
  obtain ⟨S, hS_mem, hCS, hSU⟩ := hnet hC hUo hCU
  refine ⟨S, ?_, hCS, hSU⟩
  by_cases hSem : S = ∅
  · subst hSem
    exact Set.mem_union_right _ rfl
  · obtain ⟨n, hSn⟩ := Set.mem_iUnion.1 hS_mem
    exact Set.mem_union_left _ (Set.mem_iUnion.2 ⟨n, hSn, hSem⟩)

/-- Every closely $\sigma$-countably compact space admits a countable network modulo a cover by
closed countably compact sets. -/
theorem IsCloselySigmaCountablyCompact.exists_countable_network {X : Type*} [TopologicalSpace X]
    (hX : IsCloselySigmaCountablyCompact X) :
    ∃ (𝒞 𝒩 : Set (Set X)),
      (∀ C ∈ 𝒞, IsClosed C ∧ IsCountablyCompact C) ∧
      ⋃₀ 𝒞 = Set.univ ∧
      𝒩.Countable ∧
      TopologicalSpace.IsNetworkMod 𝒩 𝒞 := by
  obtain ⟨C, hC, hcov⟩ := hX
  let 𝒞 : Set (Set X) := Set.range C
  refine ⟨𝒞, 𝒞, ?_, ?_, Set.countable_range C, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hC n
  · rw [Set.sUnion_range]
    exact hcov
  · intro K hK U _ hKU
    exact ⟨K, hK, Set.Subset.rfl, hKU⟩

/-- Every closely $\sigma$-countably compact space is a $\Sigma$-space with countable extent. -/
theorem IsCloselySigmaCountablyCompact.isSigmaSpace_and_hasCountableExtent {X : Type*}
    [TopologicalSpace X] (hX : IsCloselySigmaCountablyCompact X) :
    IsSigmaSpace X ∧ HasCountableExtent X := by
  obtain ⟨𝒞, 𝒩, h𝒞, hcov, h𝒩cnt, hnet⟩ := hX.exists_countable_network
  exact isSigmaSpace_and_hasCountableExtent_of_countable_network h𝒞 hcov h𝒩cnt hnet

/-- Every countably compact space is closely $\sigma$-countably compact. -/
theorem CountablyCompactSpace.isCloselySigmaCountablyCompact (X : Type*) [TopologicalSpace X]
    [CountablyCompactSpace X] : IsCloselySigmaCountablyCompact X :=
  ⟨fun _ ↦ Set.univ, fun _ ↦ ⟨isClosed_univ, CountablyCompactSpace.isCountablyCompact_univ⟩,
    Set.iUnion_const _⟩

/-- Every closely $\sigma$-countably compact space is $\sigma$-countably compact. -/
theorem IsCloselySigmaCountablyCompact.isSigmaCountablyCompact {X : Type*} [TopologicalSpace X]
    (hX : IsCloselySigmaCountablyCompact X) : IsSigmaCountablyCompact X :=
  let ⟨C, hC, hcov⟩ := hX
  ⟨C, fun n ↦ (hC n).2, hcov⟩

/-- Every regular Lindelöf $\Sigma$-space admits a countable network modulo a cover by closed
countably compact sets. -/
theorem TopologicalSpace.IsLindelofSigma.exists_countable_network_of_regularSpace {X : Type*}
    [TopologicalSpace X] [RegularSpace X] (hX : TopologicalSpace.IsLindelofSigma X) :
    ∃ (𝒞 𝒩 : Set (Set X)),
      (∀ C ∈ 𝒞, IsClosed C ∧ IsCountablyCompact C) ∧
      ⋃₀ 𝒞 = Set.univ ∧
      𝒩.Countable ∧
      TopologicalSpace.IsNetworkMod 𝒩 𝒞 := by
  obtain ⟨𝒞, 𝒩, h𝒞comp, hcov, h𝒩cnt, hnet⟩ := (TopologicalSpace.isLindelofSigma_iff X).1 hX
  let 𝒞' : Set (Set X) := closure '' 𝒞
  let 𝒩' : Set (Set X) := closure '' 𝒩
  refine ⟨𝒞', 𝒩', ?_, ?_, h𝒩cnt.image closure, ?_⟩
  · rintro _ ⟨K, hK, rfl⟩
    exact ⟨isClosed_closure, (h𝒞comp K hK).closure.isCountablyCompact⟩
  · refine Set.Subset.antisymm (Set.sUnion_subset fun _ _ ↦ Set.subset_univ _) fun x _ ↦ ?_
    have hx : x ∈ ⋃₀ 𝒞 := by rw [hcov]; exact Set.mem_univ x
    obtain ⟨K, hK, hxK⟩ := Set.mem_sUnion.1 hx
    exact Set.mem_sUnion.2 ⟨closure K, ⟨K, hK, rfl⟩, subset_closure hxK⟩
  · rintro _ ⟨K, hK, rfl⟩ U hUo hclKU
    obtain ⟨V, W, hVo, hWo, hclKV, hUW, hVW⟩ :=
      SeparatedNhds.of_isCompact_isClosed (h𝒞comp K hK).closure hUo.isClosed_compl
        (Set.disjoint_compl_right_iff_subset.2 hclKU)
    obtain ⟨N, hN, hKN, hNV⟩ := hnet hK hVo (subset_closure.trans hclKV)
    refine ⟨closure N, ⟨N, hN, rfl⟩, closure_mono hKN, ?_⟩
    have hclVW : closure V ⊆ Wᶜ := hWo.isClosed_compl.closure_subset_iff.2 hVW.subset_compl_right
    exact (closure_mono hNV).trans (hclVW.trans (Set.compl_subset_comm.1 hUW))

/-- Every regular Lindelöf $\Sigma$-space is a $\Sigma$-space with countable extent. -/
theorem TopologicalSpace.IsLindelofSigma.isSigmaSpace_and_hasCountableExtent_of_regularSpace
    {X : Type*} [TopologicalSpace X] [RegularSpace X] (hX : TopologicalSpace.IsLindelofSigma X) :
    IsSigmaSpace X ∧ HasCountableExtent X := by
  obtain ⟨𝒞, 𝒩, h𝒞, hcov, h𝒩cnt, hnet⟩ :=
    TopologicalSpace.IsLindelofSigma.exists_countable_network_of_regularSpace hX
  exact isSigmaSpace_and_hasCountableExtent_of_countable_network h𝒞 hcov h𝒩cnt hnet

/-- Every regular $\sigma$-compact space is a $\Sigma$-space with countable extent. -/
theorem SigmaCompactSpace.isSigmaSpace_and_hasCountableExtent_of_regularSpace (X : Type*)
    [TopologicalSpace X] [RegularSpace X] [SigmaCompactSpace X] :
    IsSigmaSpace X ∧ HasCountableExtent X := by
  have hLS : TopologicalSpace.IsLindelofSigma X :=
    TopologicalSpace.IsLindelofSigma.of_sigmaCompactSpace
  exact TopologicalSpace.IsLindelofSigma.isSigmaSpace_and_hasCountableExtent_of_regularSpace hLS

/-- A closed subspace of a $\Sigma$-space is a $\Sigma$-space. -/
theorem IsSigmaSpace.of_isClosed {X : Type*} [TopologicalSpace X] (hX : IsSigmaSpace X)
    {F : Set X} (hF : IsClosed F) : IsSigmaSpace F := by
  obtain ⟨𝒮, 𝒞, h𝒮lf, h𝒞, hcov, hnet⟩ := hX
  let 𝒮' : ℕ → Set (Set F) := fun n ↦ (Set.preimage ((↑) : F → X)) '' (𝒮 n)
  let 𝒞' : Set (Set F) := (Set.preimage ((↑) : F → X)) '' 𝒞
  refine ⟨𝒮', 𝒞', ?_, ?_, ?_, ?_⟩
  · intro n x
    obtain ⟨U, hxU, hfinU⟩ := h𝒮lf n (x : X)
    refine ⟨(↑) ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hxU, ?_⟩
    let inj : {s : ↥(𝒮' n) | ((s : Set F) ∩ ((↑) ⁻¹' U)).Nonempty} →
        {s : ↥(𝒮 n) | ((s : Set X) ∩ U).Nonempty} := fun s ↦
      ⟨⟨Classical.choose s.1.2, (Classical.choose_spec s.1.2).1⟩, by
        obtain ⟨y, hyS, hyU⟩ := s.2
        refine ⟨(y : X), ?_, hyU⟩
        rw [← (Classical.choose_spec s.1.2).2] at hyS
        exact hyS⟩
    have := hfinU.to_subtype
    refine Finite.of_injective inj ?_
    intro S₁ S₂ h
    ext1
    apply Subtype.ext
    rw [← (Classical.choose_spec S₁.1.2).2, ← (Classical.choose_spec S₂.1.2).2]
    exact congrArg (fun z : {s : ↥(𝒮 n) | ((s : Set X) ∩ U).Nonempty} ↦
      ((↑) ⁻¹' (z.1 : Set X) : Set F)) h
  · rintro _ ⟨C, hC, rfl⟩
    refine ⟨(h𝒞 C hC).1.preimage continuous_subtype_val, ?_⟩
    rw [isCountablyCompact_iff_seq_clusterPt]
    intro seq hseq
    obtain ⟨a, haC, ha_cl⟩ := (h𝒞 C hC).2.seq_clusterPt (fun n ↦ (seq n : X))
      (hseq.mono fun n hn ↦ hn)
    have haF : a ∈ F := isClosed_iff_clusterPt.1 hF a
      (ha_cl.clusterPt.mono (tendsto_principal.2 (Filter.Eventually.of_forall fun n ↦ (seq n).2)))
    refine ⟨⟨a, haF⟩, haC, ?_⟩
    rw [MapClusterPt, clusterPt_iff_nonempty]
    intro U hU V hV
    rw [mem_nhds_induced] at hU
    obtain ⟨W, hWa, hWU⟩ := hU
    have hV' : ((↑) '' V : Set X) ∈ Filter.map (fun n ↦ (seq n : X)) atTop :=
      Filter.image_mem_map hV
    obtain ⟨_, hzW, y, hyV, rfl⟩ := clusterPt_iff_nonempty.1 ha_cl hWa hV'
    exact ⟨y, hWU hzW, hyV⟩
  · ext x
    simp only [𝒞', Set.mem_sUnion, Set.mem_image, Set.mem_univ, iff_true]
    have hx : (x : X) ∈ ⋃₀ 𝒞 := by rw [hcov]; exact Set.mem_univ _
    obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.1 hx
    refine ⟨(↑) ⁻¹' C, ⟨C, hC, rfl⟩, ?_⟩
    exact hxC
  · rintro _ ⟨C, hC, rfl⟩ U hUo hCU
    rw [isOpen_induced_iff] at hUo
    obtain ⟨V, hVo, rfl⟩ := hUo
    let W : Set X := V ∪ Fᶜ
    have hWo : IsOpen W := hVo.union hF.isOpen_compl
    have hCW : C ⊆ W := by
      intro x hxC
      by_cases hxF : x ∈ F
      · exact Or.inl (hCU (show (⟨x, hxF⟩ : F) ∈ (↑) ⁻¹' C from hxC))
      · exact Or.inr hxF
    obtain ⟨S, hS_mem, hCS, hSW⟩ := hnet hC hWo hCW
    obtain ⟨n, hSn⟩ := Set.mem_iUnion.1 hS_mem
    refine ⟨(↑) ⁻¹' S, Set.mem_iUnion.2 ⟨n, S, hSn, rfl⟩, Set.preimage_mono hCS, ?_⟩
    intro x hxS
    rcases hSW hxS with hxV | hxFc
    · exact hxV
    · exact (hxFc x.2).elim

/-! ### Mal'tsev operations -/

/-- A ternary operation `M : X → X → X → X` is a *Mal'tsev operation* if `M x y y = x` and
`M y y x = x` for all `x, y : X`. -/
@[expose] def IsMaltsevOp {X : Type*} (M : X → X → X → X) : Prop :=
  ∀ x y : X, M x y y = x ∧ M y y x = x

/-- A ternary operation `M : X → X → X → X` on a topological space `X` is a *separately continuous
Mal'tsev operation* if it is a Mal'tsev operation and continuous in each of its three arguments
separately. -/
@[expose]
def IsSeparatelyContinuousMaltsevOp {X : Type*} [TopologicalSpace X] (M : X → X → X → X) : Prop :=
  IsMaltsevOp M ∧
    (∀ y z : X, Continuous fun x ↦ M x y z) ∧
    (∀ x z : X, Continuous fun y ↦ M x y z) ∧
    (∀ x y : X, Continuous fun z ↦ M x y z)

/-- The canonical Mal'tsev operation $M_G(x, y, z) = x y^{-1} z$ on a group `G`. -/
def groupMaltsevOp (G : Type*) [Group G] (x y z : G) : G :=
  x * y⁻¹ * z

/-- The canonical group operation $M_G(x, y, z) = x y^{-1} z$ is a Mal'tsev operation. -/
theorem isMaltsevOp_groupMaltsevOp (G : Type*) [Group G] :
    IsMaltsevOp (groupMaltsevOp G) := by
  intro x y
  simp [groupMaltsevOp]

/-- On every quasitopological group (`[SeparatelyContinuousMul G] [ContinuousInv G]`), the
canonical Mal'tsev operation $M_G(x, y, z) = x y^{-1} z$ is separately continuous. -/
theorem isSeparatelyContinuousMaltsevOp_groupMaltsevOp (G : Type*) [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] [ContinuousInv G] :
    IsSeparatelyContinuousMaltsevOp (groupMaltsevOp G) := by
  refine ⟨isMaltsevOp_groupMaltsevOp G, ?_, ?_, ?_⟩
  · intro y z
    simpa [groupMaltsevOp, mul_assoc] using continuous_mul_const (y⁻¹ * z)
  · intro x z
    have h1 : Continuous fun y : G ↦ x * y⁻¹ := (continuous_const_mul x).comp continuous_inv
    exact (continuous_mul_const z).comp h1
  · intro x y
    simpa [groupMaltsevOp] using continuous_const_mul (x * y⁻¹)

/-- Restricting a Mal'tsev operation `M` on `X` along a retraction `r : X → X`
(`∀ x, r (r x) = r x`) yields a Mal'tsev operation on `Set.range r`. -/
theorem isMaltsevOp_retract {X : Type*} {M : X → X → X → X} (hM : IsMaltsevOp M)
    {r : X → X} (hr : ∀ x : X, r (r x) = r x) :
    IsMaltsevOp (fun x y z : Set.range r ↦
      (⟨r (M x.1 y.1 z.1), Set.mem_range_self _⟩ : Set.range r)) := by
  rintro ⟨_, ⟨x, rfl⟩⟩ ⟨_, ⟨y, rfl⟩⟩
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · dsimp only
    rw [(hM (r x) (r y)).1, hr]
  · dsimp only
    rw [(hM (r x) (r y)).2, hr]

end Papers.arxiv_2306_06241
