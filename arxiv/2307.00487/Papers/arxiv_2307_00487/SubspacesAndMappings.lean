module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Kumar, Sumit Mittal, Brij K. Tyagi,
   "On $\theta$-Hurewicz and $\alpha$-Hurewicz Topological spaces", arXiv:2307.00487,
   https://arxiv.org/abs/2307.00487v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00487.Defs
public import PaperLib.Topology.SelectionPrinciples.LuzinFamily

/-!
# Preservation of $\alpha$-Hurewicz and $\theta$-Hurewicz Properties in Subspaces and Mappings

Formalization of Section 3 of `arXiv:2307.00487v1`, analyzing the behavior of $\alpha$-Hurewicz and
$\theta$-Hurewicz spaces under subspaces and generalized continuous or open mappings.

## Main declarations

- `Papers.arxiv_2307_00487.fortTopology`,
  `Papers.arxiv_2307_00487.isAlphaCompactSpace_fortTopology`,
  `Papers.arxiv_2307_00487.isAlphaHurewiczSpace_fortTopology`,
  `Papers.arxiv_2307_00487.isThetaHurewiczSpace_fortTopology`,
  `Papers.arxiv_2307_00487.not_isAlphaHurewiczSpace_fortSubspace`,
  `Papers.arxiv_2307_00487.not_isThetaHurewiczSpace_fortSubspace` — Example 3.1
  and Remark showing that neither the $\alpha$-Hurewicz property nor the $\theta$-Hurewicz property
  is hereditary to open (or $\alpha$-open) subspaces.
- `Papers.arxiv_2307_00487.IsClopen.isAlphaOpen_image_subtypeVal`,
  `Papers.arxiv_2307_00487.IsClopen.isThetaOpen_image_subtypeVal`,
  `Papers.arxiv_2307_00487.IsAlphaHurewiczSpace.clopen_subspace`,
  `Papers.arxiv_2307_00487.IsThetaHurewiczSpace.clopen_subspace` — Proposition 3.2
  establishing preservation of the $\alpha$-Hurewicz and $\theta$-Hurewicz properties under clopen
  subspaces.
- `Papers.arxiv_2307_00487.IsAmbientThetaHurewiczSet`,
  `Papers.arxiv_2307_00487.IsThetaOpen.preimage_subtypeVal`,
  `Papers.arxiv_2307_00487.IsThetaHurewiczSpace.isAmbientThetaHurewiczSet` — Proposition 3.3
  showing that every $\theta$-Hurewicz subspace $Y \subseteq X$ satisfies the ambient
  $\theta$-open covering selection property in $X$.
- `Papers.arxiv_2307_00487.OmegaOneCounterexampleSpace`,
  `Papers.arxiv_2307_00487.basicNhdsU`,
  `Papers.arxiv_2307_00487.basicNhdsXPrime`,
  `Papers.arxiv_2307_00487.omegaOneSubspaceY`,
  `Papers.arxiv_2307_00487.not_isThetaHurewiczSpace_omegaOneSubspaceY`,
  `Papers.arxiv_2307_00487.isAmbientThetaHurewiczSet_omegaOneSubspaceY` — Example 3.4 constructed
  on `FirstUncountableOrdinal` ($\omega_1$), showing that the converse of Proposition 3.3 fails.
- `Papers.arxiv_2307_00487.IsAlphaHurewiczSpace.isHurewiczSpace_of_isAlphaContinuous_surjective`,
  `Papers.arxiv_2307_00487.IsAlphaHurewiczSpace.of_isAlphaIrresolute_surjective`,
  `Papers.arxiv_2307_00487.IsAlphaHurewiczSpace.isHurewiczSpace_of_continuous_surjective`,
  `IsThetaHurewiczSpace.isHurewiczSpace_of_isStronglyThetaContinuous_surjective`,
  `Papers.arxiv_2307_00487.IsThetaHurewiczSpace.of_isThetaContinuous_surjective`,
  `Papers.arxiv_2307_00487.IsThetaHurewiczSpace.of_continuous_surjective`,
  `Papers.arxiv_2307_00487.isAlphaHurewiczSpace_iff_exists_isStronglyAlphaOpenMap_bijective` —
  Theorems 3.5, 3.6, 3.8, 3.9, 3.11 and Corollaries 3.7, 3.10 on preservation under mappings and
  characterization via strongly $\alpha$-open bijections.

## Source correspondence

- Source file —
  `ON_theta-HUREWICZ_AND_alpha-HUREWICZ_TOPOLOGICAL_SPACES.tex`
  (`arXiv:2307.00487v1`)
- Section 3 Example 3.1 and Remark (lines 268--272) —
  `fortTopology`, `finite_compl_of_isAlphaOpen_fortTopology`, `isAlphaCompactSpace_fortTopology`,
  `isAlphaHurewiczSpace_fortTopology`, `isThetaHurewiczSpace_fortTopology`,
  `isOpen_fortTopology_compl_singleton`, `isAlphaOpen_fortTopology_compl_singleton`,
  `discreteTopology_fortSubspace`, `not_isAlphaHurewiczSpace_fortSubspace`,
  `not_isThetaHurewiczSpace_fortSubspace`.
- Section 3 Proposition 3.2 (`\label{IL}`, lines 275--280) —
  `IsClopen.isAlphaOpen_image_subtypeVal`, `IsClopen.isThetaOpen_image_subtypeVal`,
  `IsAlphaHurewiczSpace.clopen_subspace`, `IsThetaHurewiczSpace.clopen_subspace`.
- Section 3 Proposition 3.3 (`\label{PPP}`, lines 282--292) —
  `IsAmbientThetaHurewiczSet`, `IsThetaOpen.preimage_subtypeVal`,
  `IsThetaHurewiczSpace.isAmbientThetaHurewiczSet`.
- Section 3 Example 3.4 (lines 293--302) —
  `OmegaOneCounterexampleSpace`, `basicNhdsU`, `basicNhdsXPrime`, `omegaOneSubspaceY`,
  `discreteTopology_omegaOneSubspaceY`, `not_isThetaHurewiczSpace_omegaOneSubspaceY`,
  `u_mem_closure_basicNhdsXPrime`, `isAmbientThetaHurewiczSet_omegaOneSubspaceY`.
- Section 3 Theorems 3.5--3.11 and Corollaries 3.7, 3.10 (lines 315--359) —
  `IsAlphaHurewiczSpace.isHurewiczSpace_of_isAlphaContinuous_surjective`,
  `IsAlphaHurewiczSpace.of_isAlphaIrresolute_surjective`,
  `IsAlphaHurewiczSpace.isHurewiczSpace_of_continuous_surjective`,
  `IsThetaHurewiczSpace.isHurewiczSpace_of_isStronglyThetaContinuous_surjective`,
  `IsThetaHurewiczSpace.of_isThetaContinuous_surjective`,
  `IsThetaHurewiczSpace.of_continuous_surjective`,
  `IsAlphaHurewiczSpace.isHurewiczSpace_alphaTopology_and_isStronglyAlphaOpenMap_id`,
  `isAlphaHurewiczSpace_of_isStronglyAlphaOpenMap_bijective`,
  `isAlphaHurewiczSpace_iff_exists_isStronglyAlphaOpenMap_bijective`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2307_00487

open Filter Function PaperLib.TopologicalSpace Set TopologicalSpace

/-! ### Section 3: Uncountable discrete spaces and Example 3.1 -/

section FortCounterexample

variable {X : Type*}

/-- Every uncountable discrete space fails to be mildly Hurewicz (the clopen singleton cover
$\{\{x\} : x \in X\}$ admits no countable subcover). -/
private lemma not_isMildlyHurewiczSpace_of_discrete_not_countable
    [TopologicalSpace X] [DiscreteTopology X] (hnc : ¬ Countable X) :
    ¬ IsMildlyHurewiczSpace X := by
  intro hM
  let 𝒜 : ℕ → Set (Set X) := fun _ ↦ range singleton
  have h𝒜 : ∀ k, (∀ A ∈ 𝒜 k, IsClopen A) ∧ ⋃₀ 𝒜 k = univ := fun _ ↦ by
    refine ⟨?_, eq_univ_iff_forall.mpr fun x ↦ mem_sUnion.mpr ⟨{x}, ⟨x, rfl⟩, mem_singleton x⟩⟩
    rintro _ ⟨x, rfl⟩
    exact isClopen_discrete {x}
  obtain ⟨ℬ, hℬ, hevt⟩ := (isMildlyHurewiczSpace_iff X).mp hM 𝒜 h𝒜
  have hfin_sUnion : ∀ k, (⋃₀ ℬ k).Finite := fun k ↦ by
    refine (hℬ k).2.sUnion fun B hB ↦ ?_
    obtain ⟨x, rfl⟩ := (hℬ k).1 hB
    exact finite_singleton x
  have huniv_sub : (univ : Set X) ⊆ ⋃ k, ⋃₀ ℬ k := fun x _ ↦ by
    obtain ⟨k, hxk⟩ := (hevt x).exists
    exact mem_iUnion.mpr ⟨k, hxk⟩
  have hcnt : (univ : Set X).Countable :=
    (countable_iUnion fun k ↦ (hfin_sUnion k).countable).mono huniv_sub
  exact hnc (countable_univ_iff.mp hcnt)

/-- Fort's topology on $X$ with distinguished point $x_0$ (Example 3.1), in which a
subset $A \subseteq X$ is open if and only if $x_0 \notin A$ or $X \setminus A$ is finite. -/
@[instance_reducible]
def fortTopology (x₀ : X) : TopologicalSpace X where
  IsOpen A := x₀ ∉ A ∨ Aᶜ.Finite
  isOpen_univ := Or.inr (by simp)
  isOpen_inter A B hA hB := by
    rcases hA with hxA | hAfin
    · exact Or.inl fun h ↦ hxA h.1
    · rcases hB with hxB | hBfin
      · exact Or.inl fun h ↦ hxB h.2
      · exact Or.inr (compl_inter A B ▸ hAfin.union hBfin)
  isOpen_sUnion s hs := by
    by_cases h : ∃ t ∈ s, x₀ ∈ t
    · obtain ⟨t, hts, hxt⟩ := h
      rcases hs t hts with hnot | htfin
      · exact (hnot hxt).elim
      · exact Or.inr (htfin.subset (compl_subset_compl.mpr (subset_sUnion_of_mem hts)))
    · refine Or.inl fun hx ↦ h ?_
      obtain ⟨t, hts, hxt⟩ := mem_sUnion.mp hx
      exact ⟨t, hts, hxt⟩

theorem fortTopology_def (x₀ : X) :
    (fortTopology x₀).IsOpen = fun A ↦ x₀ ∉ A ∨ Aᶜ.Finite := by
  rfl

/-- A subset $A \subseteq X$ is open in `fortTopology x₀` if and only if $x_0 \notin A$ or
$A^c$ is finite. -/
@[simp]
theorem isOpen_fortTopology_iff {x₀ : X} {A : Set X} :
    @IsOpen X (fortTopology x₀) A ↔ x₀ ∉ A ∨ Aᶜ.Finite :=
  Iff.rfl

private lemma finite_compl_of_isAlphaOpen_of_isOpen_iff [TopologicalSpace X] {x₀ : X}
    (hfort : ∀ U : Set X, IsOpen U ↔ x₀ ∉ U ∨ Uᶜ.Finite) {A : Set X}
    (hA : IsAlphaOpen A) (hx₀ : x₀ ∈ A) : Aᶜ.Finite := by
  have hA' : A ⊆ interior (closure (interior A)) := isAlphaOpen_iff.mp hA
  have hx_int : x₀ ∈ interior (closure (interior A)) := hA' hx₀
  have hfin : (interior (closure (interior A)))ᶜ.Finite :=
    ((hfort _).mp isOpen_interior).resolve_left (not_not_intro hx_int)
  have hclosed : IsClosed (interior A ∪ {x₀}) := by
    rw [← isOpen_compl_iff, hfort]
    exact Or.inl fun h ↦ h (Or.inr (mem_singleton x₀))
  have hcl_sub : closure (interior A) ⊆ A :=
    (closure_minimal subset_union_left hclosed).trans
      (union_subset interior_subset (singleton_subset_iff.mpr hx₀))
  exact hfin.subset (compl_subset_compl.mpr (interior_subset.trans hcl_sub))

/-- In `fortTopology x₀`, every $\alpha$-open subset $A \subseteq X$ containing $x_0$ has finite
complement $A^c$. -/
theorem finite_compl_of_isAlphaOpen_fortTopology {x₀ : X} {A : Set X}
    (hA : @IsAlphaOpen X (fortTopology x₀) A) (hx₀ : x₀ ∈ A) : Aᶜ.Finite :=
  @finite_compl_of_isAlphaOpen_of_isOpen_iff X (fortTopology x₀) x₀
    (fun _ ↦ Iff.rfl) A hA hx₀

private lemma isAlphaCompactSpace_of_isOpen_iff [TopologicalSpace X] {x₀ : X}
    (hfort : ∀ U : Set X, IsOpen U ↔ x₀ ∉ U ∨ Uᶜ.Finite) :
    IsAlphaCompactSpace X := by
  classical
  rw [isAlphaCompactSpace_iff]
  intro 𝒜 h𝒜 hcov
  obtain ⟨A₀, hA₀𝒜, hx₀A₀⟩ := mem_sUnion.mp (hcov.symm ▸ mem_univ x₀)
  have hA₀_fin : A₀ᶜ.Finite :=
    finite_compl_of_isAlphaOpen_of_isOpen_iff hfort (h𝒜 A₀ hA₀𝒜) hx₀A₀
  choose f hf𝒜 hxf using fun x : X ↦ mem_sUnion.mp (hcov.symm ▸ mem_univ x)
  refine ⟨insert A₀ (f '' A₀ᶜ), insert_subset hA₀𝒜 ?_, (hA₀_fin.image f).insert A₀,
    eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact hf𝒜 x
  · by_cases hx : x ∈ A₀
    · exact mem_sUnion.mpr ⟨A₀, mem_insert A₀ _, hx⟩
    · exact mem_sUnion.mpr ⟨f x, mem_insert_of_mem A₀ ⟨x, hx, rfl⟩, hxf x⟩

/-- The space $(X, \mathrm{fortTopology}\ x_0)$ is $\alpha$-compact. -/
theorem isAlphaCompactSpace_fortTopology (x₀ : X) :
    @IsAlphaCompactSpace X (fortTopology x₀) :=
  @isAlphaCompactSpace_of_isOpen_iff X (fortTopology x₀) x₀ (fun _ ↦ Iff.rfl)

private lemma isAlphaHurewiczSpace_of_isAlphaCompactSpace
    [TopologicalSpace X] (hX : IsAlphaCompactSpace X) : IsAlphaHurewiczSpace X := by
  rw [isAlphaHurewiczSpace_iff]
  intro 𝒜 h𝒜
  choose ℬ hℬsub hℬfin hℬcov using
    fun k ↦ (isAlphaCompactSpace_iff X).mp hX (𝒜 k) (h𝒜 k).1 (h𝒜 k).2
  refine ⟨ℬ, fun k ↦ ⟨hℬsub k, hℬfin k⟩, fun x ↦ Eventually.of_forall fun k ↦ ?_⟩
  rw [hℬcov k]
  exact mem_univ x

/-- Example 3.1: $(X, \mathrm{fortTopology}\ x_0)$ is an $\alpha$-Hurewicz space. -/
theorem isAlphaHurewiczSpace_fortTopology (x₀ : X) :
    @IsAlphaHurewiczSpace X (fortTopology x₀) :=
  @isAlphaHurewiczSpace_of_isAlphaCompactSpace X (fortTopology x₀)
    (isAlphaCompactSpace_fortTopology x₀)

/-- Remark after Example 3.1 (line 272): $(X, \mathrm{fortTopology}\ x_0)$ is a $\theta$-Hurewicz
space. -/
theorem isThetaHurewiczSpace_fortTopology (x₀ : X) :
    @IsThetaHurewiczSpace X (fortTopology x₀) :=
  @IsHurewiczSpace.isThetaHurewiczSpace X (fortTopology x₀)
    (@IsAlphaHurewiczSpace.isHurewiczSpace X (fortTopology x₀)
      (isAlphaHurewiczSpace_fortTopology x₀))

/-- In `fortTopology x₀`, the punctured subspace $Y = X \setminus \{x_0\}$ is open. -/
theorem isOpen_fortTopology_compl_singleton (x₀ : X) :
    @IsOpen X (fortTopology x₀) ({x₀}ᶜ) :=
  isOpen_fortTopology_iff.mpr (Or.inl (not_not_intro (mem_singleton x₀)))

/-- In `fortTopology x₀`, the punctured subspace $Y = X \setminus \{x_0\}$ is $\alpha$-open. -/
theorem isAlphaOpen_fortTopology_compl_singleton (x₀ : X) :
    @IsAlphaOpen X (fortTopology x₀) ({x₀}ᶜ) :=
  @IsOpen.isAlphaOpen X (fortTopology x₀) ({x₀}ᶜ) (isOpen_fortTopology_compl_singleton x₀)

private lemma discreteTopology_compl_singleton_of_isOpen_iff [TopologicalSpace X] {x₀ : X}
    (hfort : ∀ U : Set X, IsOpen U ↔ x₀ ∉ U ∨ Uᶜ.Finite) :
    DiscreteTopology ({x₀}ᶜ : Set X) := by
  refine discreteTopology_iff_forall_isOpen.mpr fun U ↦ ?_
  have hopen : IsOpen ((Subtype.val : ({x₀}ᶜ : Set X) → X) '' U) := by
    rw [hfort]
    refine Or.inl ?_
    rintro ⟨y, _, hy⟩
    exact y.2 (by simpa only [mem_singleton_iff] using hy)
  rw [← preimage_image_eq U Subtype.val_injective]
  exact hopen.preimage continuous_subtype_val

/-- The subspace topology induced by `fortTopology x₀` on $Y = X \setminus \{x_0\}$ is the discrete
topology. -/
theorem discreteTopology_fortSubspace (x₀ : X) :
    @DiscreteTopology ({x₀}ᶜ : Set X)
      (@instTopologicalSpaceSubtype X (· ∈ ({x₀}ᶜ : Set X)) (fortTopology x₀)) :=
  @discreteTopology_compl_singleton_of_isOpen_iff X (fortTopology x₀) x₀ (fun _ ↦ Iff.rfl)

/-- If $X$ is uncountable, then the punctured subspace $Y = X \setminus \{x_0\}$ is uncountable. -/
theorem not_countable_fortSubspace (x₀ : X) (hnc : ¬ Countable X) :
    ¬ Countable ({x₀}ᶜ : Set X) := by
  intro hcnt
  have hset : ({x₀}ᶜ : Set X).Countable := countable_coe_iff.mp hcnt
  have huniv : (univ : Set X).Countable :=
    (hset.insert x₀).mono fun x _ ↦ by
      by_cases hx : x = x₀
      · exact Or.inl hx
      · exact Or.inr hx
  exact hnc (countable_univ_iff.mp huniv)

/-- Example 3.1: When $X$ is uncountable, the open (and $\alpha$-open) subspace
$Y = X \setminus \{x_0\}$ of $(X, \mathrm{fortTopology}\ x_0)$ is not $\alpha$-Hurewicz. -/
theorem not_isAlphaHurewiczSpace_fortSubspace (x₀ : X) (hnc : ¬ Countable X) :
    ¬ @IsAlphaHurewiczSpace ({x₀}ᶜ : Set X)
      (@instTopologicalSpaceSubtype X (· ∈ ({x₀}ᶜ : Set X)) (fortTopology x₀)) := by
  let tY : TopologicalSpace ({x₀}ᶜ : Set X) :=
    @instTopologicalSpaceSubtype X (· ∈ ({x₀}ᶜ : Set X)) (fortTopology x₀)
  intro hA
  exact @not_isMildlyHurewiczSpace_of_discrete_not_countable ({x₀}ᶜ : Set X) tY
    (discreteTopology_fortSubspace x₀) (not_countable_fortSubspace x₀ hnc)
    (@IsThetaHurewiczSpace.isMildlyHurewiczSpace ({x₀}ᶜ : Set X) tY
      (@IsHurewiczSpace.isThetaHurewiczSpace ({x₀}ᶜ : Set X) tY
        (@IsAlphaHurewiczSpace.isHurewiczSpace ({x₀}ᶜ : Set X) tY hA)))

/-- Remark after Example 3.1 (line 272): When $X$ is uncountable, the open subspace
$Y = X \setminus \{x_0\}$ of $(X, \mathrm{fortTopology}\ x_0)$ is not $\theta$-Hurewicz. -/
theorem not_isThetaHurewiczSpace_fortSubspace (x₀ : X) (hnc : ¬ Countable X) :
    ¬ @IsThetaHurewiczSpace ({x₀}ᶜ : Set X)
      (@instTopologicalSpaceSubtype X (· ∈ ({x₀}ᶜ : Set X)) (fortTopology x₀)) := by
  let tY : TopologicalSpace ({x₀}ᶜ : Set X) :=
    @instTopologicalSpaceSubtype X (· ∈ ({x₀}ᶜ : Set X)) (fortTopology x₀)
  intro hT
  exact @not_isMildlyHurewiczSpace_of_discrete_not_countable ({x₀}ᶜ : Set X) tY
    (discreteTopology_fortSubspace x₀) (not_countable_fortSubspace x₀ hnc)
    (@IsThetaHurewiczSpace.isMildlyHurewiczSpace ({x₀}ᶜ : Set X) tY hT)

end FortCounterexample

/-! ### Section 3: Proposition 3.2 on clopen subspaces -/

section ClopenSubspaces

variable {X : Type*} [TopologicalSpace X]

/-- If $Y \subseteq X$ is clopen and $U \subseteq Y$ is $\alpha$-open in the subspace topology on
$Y$, then its image in $X$ is $\alpha$-open in $X$. -/
theorem IsClopen.isAlphaOpen_image_subtypeVal {Y : Set X} (hY : IsClopen Y)
    {U : Set Y} (hU : IsAlphaOpen U) :
    IsAlphaOpen ((Subtype.val : Y → X) '' U) := by
  rw [isAlphaOpen_iff] at hU ⊢
  have h_int : ∀ W : Set Y,
      (Subtype.val : Y → X) '' interior W ⊆ interior ((Subtype.val : Y → X) '' W) := fun W ↦
    interior_maximal (image_mono interior_subset)
      (hY.isOpen.isOpenEmbedding_subtypeVal.isOpenMap (interior W) isOpen_interior)
  have h1 : (Subtype.val : Y → X) '' U ⊆
      interior ((Subtype.val : Y → X) '' closure (interior U)) :=
    (image_mono hU).trans (h_int (closure (interior U)))
  have h2 : (Subtype.val : Y → X) '' closure (interior U) ⊆
      closure ((Subtype.val : Y → X) '' interior U) :=
    image_closure_subset_closure_image continuous_subtype_val
  have h3 : closure ((Subtype.val : Y → X) '' interior U) ⊆
      closure (interior ((Subtype.val : Y → X) '' U)) :=
    closure_mono (h_int U)
  exact h1.trans (interior_mono (h2.trans h3))

/-- If $Y \subseteq X$ is clopen and $U \subseteq Y$ is $\theta$-open in the subspace topology on
$Y$, then its image in $X$ is $\theta$-open in $X$. -/
theorem IsClopen.isThetaOpen_image_subtypeVal {Y : Set X} (hY : IsClopen Y)
    {U : Set Y} (hU : IsThetaOpen U) :
    IsThetaOpen ((Subtype.val : Y → X) '' U) := by
  rw [isThetaOpen_iff]
  rintro _ ⟨y, hyU, rfl⟩
  obtain ⟨V, hVo, hyV, hVU⟩ := isThetaOpen_iff.mp hU y hyU
  refine ⟨(Subtype.val : Y → X) '' V, hY.isOpen.isOpenEmbedding_subtypeVal.isOpenMap V hVo,
    ⟨y, hyV, rfl⟩, ?_⟩
  have hcl_closed : IsClosed ((Subtype.val : Y → X) '' closure V) :=
    hY.isClosed.isClosedEmbedding_subtypeVal.isClosedMap (closure V) isClosed_closure
  exact (closure_minimal (image_mono subset_closure) hcl_closed).trans (image_mono hVU)

/-- Proposition 3.2 (`\label{IL}`, $\alpha$-Hurewicz case): Every clopen subspace of an
$\alpha$-Hurewicz space is $\alpha$-Hurewicz. -/
theorem IsAlphaHurewiczSpace.clopen_subspace {Y : Set X}
    (hX : IsAlphaHurewiczSpace X) (hY : IsClopen Y) :
    IsAlphaHurewiczSpace Y := by
  classical
  rw [isAlphaHurewiczSpace_iff]
  intro 𝒜 h𝒜
  let ℬ : ℕ → Set (Set X) := fun k ↦ insert Yᶜ ((image (Subtype.val : Y → X)) '' 𝒜 k)
  have hℬ : ∀ k, (∀ B ∈ ℬ k, IsAlphaOpen B) ∧ ⋃₀ ℬ k = univ := fun k ↦ by
    refine ⟨?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · rintro B (rfl | ⟨A, hA𝒜, rfl⟩)
      · exact hY.compl.isOpen.isAlphaOpen
      · exact IsClopen.isAlphaOpen_image_subtypeVal hY ((h𝒜 k).1 A hA𝒜)
    · by_cases hx : x ∈ Y
      · obtain ⟨A, hA𝒜, hxA⟩ := mem_sUnion.mp ((h𝒜 k).2.symm ▸ mem_univ (⟨x, hx⟩ : Y))
        exact mem_sUnion.mpr
          ⟨(Subtype.val : Y → X) '' A, mem_insert_of_mem Yᶜ ⟨A, hA𝒜, rfl⟩, ⟨⟨x, hx⟩, hxA, rfl⟩⟩
      · exact mem_sUnion.mpr ⟨Yᶜ, mem_insert Yᶜ _, hx⟩
  obtain ⟨ℬ', hℬ', hevt⟩ := (isAlphaHurewiczSpace_iff X).mp hX ℬ hℬ
  let 𝒜' : ℕ → Set (Set Y) := fun k ↦ (preimage (Subtype.val : Y → X)) '' (ℬ' k \ {Yᶜ})
  refine ⟨𝒜', fun k ↦ ⟨?_, ((hℬ' k).2.sdiff).image _⟩, fun y ↦ (hevt y.1).mono fun k hyk ↦ ?_⟩
  · rintro _ ⟨U, ⟨hUℬ', hUnot⟩, rfl⟩
    rcases (hℬ' k).1 hUℬ' with rfl | ⟨A, hA𝒜, rfl⟩
    · exact (hUnot (mem_singleton Yᶜ)).elim
    · rwa [preimage_image_eq A Subtype.val_injective]
  · obtain ⟨U, hUℬ', hyU⟩ := mem_sUnion.mp hyk
    have hUnot : U ∉ ({Yᶜ} : Set (Set X)) := by
      rintro (rfl : U = Yᶜ)
      exact hyU y.2
    exact mem_sUnion.mpr ⟨(Subtype.val : Y → X) ⁻¹' U, ⟨U, ⟨hUℬ', hUnot⟩, rfl⟩, hyU⟩

/-- Proposition 3.2 (`\label{IL}`, $\theta$-Hurewicz case): Every clopen subspace of a
$\theta$-Hurewicz space is $\theta$-Hurewicz. -/
theorem IsThetaHurewiczSpace.clopen_subspace {Y : Set X}
    (hX : IsThetaHurewiczSpace X) (hY : IsClopen Y) :
    IsThetaHurewiczSpace Y := by
  classical
  rw [isThetaHurewiczSpace_iff]
  intro 𝒜 h𝒜
  let ℬ : ℕ → Set (Set X) := fun k ↦ insert Yᶜ ((image (Subtype.val : Y → X)) '' 𝒜 k)
  have hℬ : ∀ k, (∀ B ∈ ℬ k, IsThetaOpen B) ∧ ⋃₀ ℬ k = univ := fun k ↦ by
    refine ⟨?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · rintro B (rfl | ⟨A, hA𝒜, rfl⟩)
      · exact isThetaOpen_of_isClopen hY.compl
      · exact IsClopen.isThetaOpen_image_subtypeVal hY ((h𝒜 k).1 A hA𝒜)
    · by_cases hx : x ∈ Y
      · obtain ⟨A, hA𝒜, hxA⟩ := mem_sUnion.mp ((h𝒜 k).2.symm ▸ mem_univ (⟨x, hx⟩ : Y))
        exact mem_sUnion.mpr
          ⟨(Subtype.val : Y → X) '' A, mem_insert_of_mem Yᶜ ⟨A, hA𝒜, rfl⟩, ⟨⟨x, hx⟩, hxA, rfl⟩⟩
      · exact mem_sUnion.mpr ⟨Yᶜ, mem_insert Yᶜ _, hx⟩
  obtain ⟨ℬ', hℬ', hevt⟩ := (isThetaHurewiczSpace_iff X).mp hX ℬ hℬ
  let 𝒜' : ℕ → Set (Set Y) := fun k ↦ (preimage (Subtype.val : Y → X)) '' (ℬ' k \ {Yᶜ})
  refine ⟨𝒜', fun k ↦ ⟨?_, ((hℬ' k).2.sdiff).image _⟩, fun y ↦ (hevt y.1).mono fun k hyk ↦ ?_⟩
  · rintro _ ⟨U, ⟨hUℬ', hUnot⟩, rfl⟩
    rcases (hℬ' k).1 hUℬ' with rfl | ⟨A, hA𝒜, rfl⟩
    · exact (hUnot (mem_singleton Yᶜ)).elim
    · rwa [preimage_image_eq A Subtype.val_injective]
  · obtain ⟨U, hUℬ', hyU⟩ := mem_sUnion.mp hyk
    have hUnot : U ∉ ({Yᶜ} : Set (Set X)) := by
      rintro (rfl : U = Yᶜ)
      exact hyU y.2
    exact mem_sUnion.mpr ⟨(Subtype.val : Y → X) ⁻¹' U, ⟨U, ⟨hUℬ', hUnot⟩, rfl⟩, hyU⟩

end ClopenSubspaces

/-! ### Section 3: Proposition 3.3 on ambient $\theta$-open covers -/

section AmbientThetaHurewicz

variable {X : Type*} [TopologicalSpace X]

/-- Relative ambient $\theta$-Hurewicz covering property for a subset $Y \subseteq X$
(Proposition 3.3): for every sequence $(\mathcal{A}_k)_{k \in \mathbb{N}}$ of
covers of $Y$ by $\theta$-open subsets of $X$, there exists a sequence
$(\mathcal{B}_k)_{k \in \mathbb{N}}$ of finite subfamilies $\mathcal{B}_k \subseteq \mathcal{A}_k$
such that every $y \in Y$ belongs to $\bigcup \mathcal{B}_k$ for all but finitely many
$k \in \mathbb{N}$. -/
def IsAmbientThetaHurewiczSet (Y : Set X) : Prop :=
  ∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsThetaOpen A) ∧ Y ⊆ ⋃₀ 𝒜 k) →
    ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
      ∀ y ∈ Y, ∀ᶠ k in atTop, y ∈ ⋃₀ ℬ k

theorem isAmbientThetaHurewiczSet_def (Y : Set X) :
    IsAmbientThetaHurewiczSet Y =
      (∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsThetaOpen A) ∧ Y ⊆ ⋃₀ 𝒜 k) →
        ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
          ∀ y ∈ Y, ∀ᶠ k in atTop, y ∈ ⋃₀ ℬ k) := by
  rfl

@[simp, grind =]
theorem isAmbientThetaHurewiczSet_iff {Y : Set X} :
    IsAmbientThetaHurewiczSet Y ↔
      ∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsThetaOpen A) ∧ Y ⊆ ⋃₀ 𝒜 k) →
        ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
          ∀ y ∈ Y, ∀ᶠ k in atTop, y ∈ ⋃₀ ℬ k :=
  Iff.rfl

/-- For any subspace $Y \subseteq X$ and any $\theta$-open subset $A \subseteq X$, the trace
`Subtype.val ⁻¹' A` is $\theta$-open in $Y$. -/
theorem IsThetaOpen.preimage_subtypeVal {Y : Set X} {A : Set X} (hA : IsThetaOpen A) :
    IsThetaOpen ((Subtype.val : Y → X) ⁻¹' A) := by
  rw [isThetaOpen_iff]
  intro y hyA
  obtain ⟨U, hUo, hyU, hUA⟩ := isThetaOpen_iff.mp hA y.1 hyA
  refine ⟨(Subtype.val : Y → X) ⁻¹' U, hUo.preimage continuous_subtype_val, hyU, ?_⟩
  rw [← image_subset_iff]
  exact (image_closure_subset_closure_image continuous_subtype_val).trans
    ((closure_mono (image_preimage_subset _ U)).trans hUA)

/-- Proposition 3.3: If a subspace $Y \subseteq X$ is $\theta$-Hurewicz, then $Y$
satisfies the relative ambient $\theta$-Hurewicz covering property `IsAmbientThetaHurewiczSet Y`. -/
theorem IsThetaHurewiczSpace.isAmbientThetaHurewiczSet {Y : Set X}
    (hY : IsThetaHurewiczSpace Y) : IsAmbientThetaHurewiczSet Y := by
  classical
  intro 𝒜 h𝒜
  let ℬ : ℕ → Set (Set Y) := fun k ↦ (preimage (Subtype.val : Y → X)) '' 𝒜 k
  have hℬ : ∀ k, (∀ B ∈ ℬ k, IsThetaOpen B) ∧ ⋃₀ ℬ k = univ := fun k ↦ by
    refine ⟨?_, eq_univ_iff_forall.mpr fun y ↦ ?_⟩
    · rintro _ ⟨A, hA𝒜, rfl⟩
      exact IsThetaOpen.preimage_subtypeVal ((h𝒜 k).1 A hA𝒜)
    · obtain ⟨A, hA𝒜, hyA⟩ := mem_sUnion.mp ((h𝒜 k).2 y.2)
      exact mem_sUnion.mpr ⟨(Subtype.val : Y → X) ⁻¹' A, ⟨A, hA𝒜, rfl⟩, hyA⟩
  obtain ⟨𝒞, h𝒞, hevt⟩ := (isThetaHurewiczSpace_iff Y).mp hY ℬ hℬ
  choose AOf hAOf_mem hAOf_eq using fun (k : ℕ) (C : 𝒞 k) ↦ (h𝒞 k).1 C.2
  let 𝒜' : ℕ → Set (Set X) := fun k ↦ range (AOf k)
  refine ⟨𝒜', fun k ↦ ⟨?_, ?_⟩, fun y hyY ↦ (hevt ⟨y, hyY⟩).mono fun k hyk ↦ ?_⟩
  · rintro _ ⟨C, rfl⟩
    exact hAOf_mem k C
  · have : Finite (𝒞 k) := (h𝒞 k).2.to_subtype
    exact finite_range (AOf k)
  · obtain ⟨C, hC𝒞, hyC⟩ := mem_sUnion.mp hyk
    refine mem_sUnion.mpr ⟨AOf k ⟨C, hC𝒞⟩, ⟨⟨C, hC𝒞⟩, rfl⟩, ?_⟩
    change (⟨y, hyY⟩ : Y) ∈ (Subtype.val : Y → X) ⁻¹' AOf k ⟨C, hC𝒞⟩
    rwa [hAOf_eq k ⟨C, hC𝒞⟩]

end AmbientThetaHurewicz

/-! ### Section 3: Example 3.4 counterexample to the converse of Proposition 3.3 -/

section OmegaOneCounterexample

/-- The carrier $X = W \cup U \cup \{x'\}$ of Example 3.4, where
$W = \{\langle u_\alpha, v_i \rangle : \alpha < \omega_1,\; i \in \omega\}$,
$U = \{u_\alpha : \alpha < \omega_1\}$, and $x' \notin W \cup U$. -/
inductive OmegaOneCounterexampleSpace : Type 1
  | w (α : FirstUncountableOrdinal) (i : ℕ)
  | u (α : FirstUncountableOrdinal)
  | xPrime

/-- Basic neighborhood $A_{u_\alpha}(i) = \{u_\alpha\} \cup \{\langle u_\alpha, v_j \rangle :
j \ge i\}$ of $u_\alpha$ in `OmegaOneCounterexampleSpace` (Example 3.4). -/
def basicNhdsU (α : FirstUncountableOrdinal) (i : ℕ) : Set OmegaOneCounterexampleSpace :=
  {.u α} ∪ {x | ∃ j ≥ i, x = .w α j}

theorem basicNhdsU_def (α : FirstUncountableOrdinal) (i : ℕ) :
    basicNhdsU α i = {.u α} ∪ {x | ∃ j ≥ i, x = .w α j} := by
  rfl

@[simp, grind =]
theorem mem_basicNhdsU_iff {α : FirstUncountableOrdinal} {i : ℕ}
    {x : OmegaOneCounterexampleSpace} :
    x ∈ basicNhdsU α i ↔ x = .u α ∨ ∃ j ≥ i, x = .w α j :=
  Iff.rfl

/-- Basic neighborhood $A_{x'}(\alpha) = \{x'\} \cup \{\langle u_\beta, v_j \rangle :
\beta > \alpha,\; j \in \omega\}$ of $x'$ in `OmegaOneCounterexampleSpace` (Example 3.4). -/
def basicNhdsXPrime (α : FirstUncountableOrdinal) : Set OmegaOneCounterexampleSpace :=
  {.xPrime} ∪ {x | ∃ β > α, ∃ j : ℕ, x = .w β j}

theorem basicNhdsXPrime_def (α : FirstUncountableOrdinal) :
    basicNhdsXPrime α = {.xPrime} ∪ {x | ∃ β > α, ∃ j : ℕ, x = .w β j} := by
  rfl

@[simp, grind =]
theorem mem_basicNhdsXPrime_iff {α : FirstUncountableOrdinal}
    {x : OmegaOneCounterexampleSpace} :
    x ∈ basicNhdsXPrime α ↔ x = .xPrime ∨ ∃ β > α, ∃ j : ℕ, x = .w β j :=
  Iff.rfl

private lemma basicNhdsU_antitone (α : FirstUncountableOrdinal) : Antitone (basicNhdsU α) := by
  intro i₁ i₂ hi x hx
  rcases hx with rfl | ⟨j, hj, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j, hi.trans hj, rfl⟩

private lemma basicNhdsXPrime_antitone : Antitone basicNhdsXPrime := by
  intro α₁ α₂ hα x hx
  rcases hx with rfl | ⟨β, hβ, j, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨β, lt_of_le_of_lt hα hβ, j, rfl⟩

private def zeroFirstUncountableOrdinal : FirstUncountableOrdinal :=
  ⟨0, by
    rw [Cardinal.ord_aleph]
    exact Ordinal.omega_pos 1⟩

/-- The topology on `OmegaOneCounterexampleSpace` from Example 3.4, where each point of $W$ is
isolated, basic neighborhoods of $u_\alpha$ have the form `basicNhdsU α i`, and basic neighborhoods
of $x'$ have the form `basicNhdsXPrime α`. -/
@[instance_reducible]
instance instTopologicalSpaceOmegaOneCounterexampleSpace :
    TopologicalSpace OmegaOneCounterexampleSpace where
  IsOpen O :=
    (∀ α, .u α ∈ O → ∃ i : ℕ, basicNhdsU α i ⊆ O) ∧
      (.xPrime ∈ O → ∃ α : FirstUncountableOrdinal, basicNhdsXPrime α ⊆ O)
  isOpen_univ :=
    ⟨fun _ _ ↦ ⟨0, subset_univ _⟩,
      fun _ ↦ ⟨⟨0, by rw [Cardinal.ord_aleph]; exact Ordinal.omega_pos 1⟩, subset_univ _⟩⟩
  isOpen_inter O₁ O₂ h₁ h₂ := by
    refine ⟨fun α hα ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨i₁, hi₁⟩ := h₁.1 α hα.1
      obtain ⟨i₂, hi₂⟩ := h₂.1 α hα.2
      exact ⟨max i₁ i₂, subset_inter
        ((basicNhdsU_antitone α (le_max_left i₁ i₂)).trans hi₁)
        ((basicNhdsU_antitone α (le_max_right i₁ i₂)).trans hi₂)⟩
    · obtain ⟨α₁, hα₁⟩ := h₁.2 hx.1
      obtain ⟨α₂, hα₂⟩ := h₂.2 hx.2
      exact ⟨max α₁ α₂, subset_inter
        ((basicNhdsXPrime_antitone (le_max_left α₁ α₂)).trans hα₁)
        ((basicNhdsXPrime_antitone (le_max_right α₁ α₂)).trans hα₂)⟩
  isOpen_sUnion S hS := by
    refine ⟨fun α hα ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨O, hOS, hαO⟩ := mem_sUnion.mp hα
      obtain ⟨i, hi⟩ := (hS O hOS).1 α hαO
      exact ⟨i, hi.trans (subset_sUnion_of_mem hOS)⟩
    · obtain ⟨O, hOS, hxO⟩ := mem_sUnion.mp hx
      obtain ⟨α, hα⟩ := (hS O hOS).2 hxO
      exact ⟨α, hα.trans (subset_sUnion_of_mem hOS)⟩

@[simp, grind =]
theorem isOpen_omegaOneCounterexampleSpace_iff {O : Set OmegaOneCounterexampleSpace} :
    IsOpen O ↔
      (∀ α, .u α ∈ O → ∃ i : ℕ, basicNhdsU α i ⊆ O) ∧
        (.xPrime ∈ O → ∃ α : FirstUncountableOrdinal, basicNhdsXPrime α ⊆ O) :=
  Iff.rfl

/-- Every basic neighborhood `basicNhdsU α i` is open in `OmegaOneCounterexampleSpace`. -/
theorem isOpen_basicNhdsU (α : FirstUncountableOrdinal) (i : ℕ) :
    IsOpen (basicNhdsU α i) := by
  rw [isOpen_omegaOneCounterexampleSpace_iff]
  refine ⟨fun γ hγ ↦ ?_, fun hx ↦ ?_⟩
  · rcases hγ with hEq | ⟨j, _, hEq⟩
    · cases hEq
      exact ⟨i, Subset.rfl⟩
    · cases hEq
  · rcases hx with hEq | ⟨j, _, hEq⟩ <;> cases hEq

/-- Every basic neighborhood `basicNhdsXPrime α` is open in `OmegaOneCounterexampleSpace`. -/
theorem isOpen_basicNhdsXPrime (α : FirstUncountableOrdinal) :
    IsOpen (basicNhdsXPrime α) := by
  rw [isOpen_omegaOneCounterexampleSpace_iff]
  refine ⟨fun γ hγ ↦ ?_, fun _ ↦ ⟨α, Subset.rfl⟩⟩
  rcases hγ with hEq | ⟨β, _, j, hEq⟩ <;> cases hEq

/-- The subspace $Y = \{u_\alpha : \alpha < \omega_1\} \cup \{x'\}$ of
`OmegaOneCounterexampleSpace` (Example 3.4). -/
def omegaOneSubspaceY : Set OmegaOneCounterexampleSpace :=
  range OmegaOneCounterexampleSpace.u ∪ {.xPrime}

theorem omegaOneSubspaceY_def :
    omegaOneSubspaceY = range OmegaOneCounterexampleSpace.u ∪ {.xPrime} := by
  rfl

@[simp, grind =]
theorem mem_omegaOneSubspaceY_iff {x : OmegaOneCounterexampleSpace} :
    x ∈ omegaOneSubspaceY ↔
      (∃ α : FirstUncountableOrdinal, OmegaOneCounterexampleSpace.u α = x) ∨ x = .xPrime :=
  Iff.rfl

/-- The induced subspace topology on `omegaOneSubspaceY` is discrete. -/
instance discreteTopology_omegaOneSubspaceY : DiscreteTopology omegaOneSubspaceY := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨x, ⟨α, rfl⟩ | rfl⟩
  · have hEq : ({⟨.u α, Or.inl ⟨α, rfl⟩⟩} : Set omegaOneSubspaceY) =
        (Subtype.val : omegaOneSubspaceY → _) ⁻¹' basicNhdsU α 0 := by
      ext ⟨z, hz⟩
      simp only [mem_singleton_iff, Subtype.ext_iff, mem_preimage, mem_basicNhdsU_iff]
      refine ⟨fun h ↦ Or.inl h, ?_⟩
      rintro (h | ⟨j, _, rfl⟩)
      · exact h
      · rcases hz with ⟨γ, hEq⟩ | hEq <;> cases hEq
    rw [hEq]
    exact (isOpen_basicNhdsU α 0).preimage continuous_subtype_val
  · have hEq : ({⟨.xPrime, Or.inr rfl⟩} : Set omegaOneSubspaceY) =
        (Subtype.val : omegaOneSubspaceY → _) ⁻¹' basicNhdsXPrime zeroFirstUncountableOrdinal := by
      ext ⟨z, hz⟩
      simp only [mem_singleton_iff, Subtype.ext_iff, mem_preimage, mem_basicNhdsXPrime_iff]
      refine ⟨fun h ↦ Or.inl h, ?_⟩
      rintro (h | ⟨β, _, j, rfl⟩)
      · exact h
      · rcases hz with ⟨γ, hEq⟩ | hEq <;> cases hEq
    rw [hEq]
    exact (isOpen_basicNhdsXPrime zeroFirstUncountableOrdinal).preimage continuous_subtype_val

private lemma not_countable_firstUncountableOrdinal : ¬ Countable FirstUncountableOrdinal := by
  intro hcnt
  have huniv : (univ : Set FirstUncountableOrdinal).Countable := to_countable univ
  obtain ⟨α, hα⟩ := countable_iff_bddAbove_firstUncountableOrdinal.mp huniv
  have hsucc : Order.succ α.1 < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
    (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt α.2
  let α' : FirstUncountableOrdinal := ⟨Order.succ α.1, hsucc⟩
  have hle : α' ≤ α := hα (mem_univ α')
  have hlt : α < α' := Subtype.coe_lt_coe.mp (Order.lt_succ α.1)
  exact not_lt_of_ge hle hlt

/-- The subspace `omegaOneSubspaceY` is uncountable. -/
theorem not_countable_omegaOneSubspaceY : ¬ Countable omegaOneSubspaceY := by
  intro hcnt
  let emb : FirstUncountableOrdinal → omegaOneSubspaceY :=
    fun α ↦ ⟨.u α, Or.inl ⟨α, rfl⟩⟩
  have hinj : Injective emb := fun α₁ α₂ h ↦ by
    have h' : (emb α₁).1 = (emb α₂).1 := congr_arg Subtype.val h
    cases h'
    rfl
  exact not_countable_firstUncountableOrdinal (hinj.countable)

/-- Example 3.4 (line 296): The subspace `omegaOneSubspaceY` is not $\theta$-Hurewicz. -/
theorem not_isThetaHurewiczSpace_omegaOneSubspaceY :
    ¬ IsThetaHurewiczSpace omegaOneSubspaceY := by
  intro hT
  exact not_isMildlyHurewiczSpace_of_discrete_not_countable
    not_countable_omegaOneSubspaceY hT.isMildlyHurewiczSpace

/-- For every $\alpha < \beta$ in `FirstUncountableOrdinal`, the point $u_\beta$ belongs to the
closure of `basicNhdsXPrime α` in `OmegaOneCounterexampleSpace`. -/
theorem u_mem_closure_basicNhdsXPrime {α β : FirstUncountableOrdinal} (hαβ : α < β) :
    OmegaOneCounterexampleSpace.u β ∈ closure (basicNhdsXPrime α) := by
  rw [mem_closure_iff]
  intro O hOo hβO
  obtain ⟨i, hi⟩ := (isOpen_omegaOneCounterexampleSpace_iff.mp hOo).1 β hβO
  refine ⟨.w β i, hi (Or.inr ⟨i, le_rfl, rfl⟩), Or.inr ⟨β, hαβ, i, rfl⟩⟩

/-- Example 3.4 (lines 298--302): The non-$\theta$-Hurewicz subspace `omegaOneSubspaceY` satisfies
`IsAmbientThetaHurewiczSet omegaOneSubspaceY`, showing that the converse of Proposition 3.3 does
not hold. -/
theorem isAmbientThetaHurewiczSet_omegaOneSubspaceY :
    IsAmbientThetaHurewiczSet omegaOneSubspaceY := by
  classical
  intro 𝒜 h𝒜
  have hex : ∀ k : ℕ, ∃ (A : Set OmegaOneCounterexampleSpace) (β : FirstUncountableOrdinal),
      A ∈ 𝒜 k ∧ .xPrime ∈ A ∧ ∀ α > β, .u α ∈ A := fun k ↦ by
    obtain ⟨A, hA𝒜, hxA⟩ := mem_sUnion.mp ((h𝒜 k).2 (Or.inr rfl))
    obtain ⟨B, hBo, hxB, hBA⟩ := isThetaOpen_iff.mp ((h𝒜 k).1 A hA𝒜) .xPrime hxA
    obtain ⟨β, hβB⟩ := (isOpen_omegaOneCounterexampleSpace_iff.mp hBo).2 hxB
    refine ⟨A, β, hA𝒜, hxA, fun α hαβ ↦ ?_⟩
    exact hBA (closure_mono hβB (u_mem_closure_basicNhdsXPrime hαβ))
  choose A β hA𝒜 hxA huA using hex
  let S : Set FirstUncountableOrdinal := ⋃ k : ℕ, Iic (β k)
  have hS_cnt : S.Countable :=
    countable_iUnion fun k ↦
      countable_iff_bddAbove_firstUncountableOrdinal.mpr ⟨β k, fun _ h ↦ h⟩
  have hS_ne : S.Nonempty := ⟨β 0, mem_iUnion.mpr ⟨0, mem_Iic.mpr le_rfl⟩⟩
  obtain ⟨e, he⟩ := hS_cnt.exists_eq_range hS_ne
  have hex' : ∀ (k i : ℕ), ∃ A' ∈ 𝒜 k, .u (e i) ∈ A' := fun k i ↦
    mem_sUnion.mp ((h𝒜 k).2 (Or.inl ⟨e i, rfl⟩))
  choose A' hA'𝒜 hueA' using hex'
  let ℬ : ℕ → Set (Set OmegaOneCounterexampleSpace) :=
    fun k ↦ insert (A k) ((Finset.range (k + 1)).image (A' k))
  refine ⟨ℬ, fun k ↦ ⟨insert_subset (hA𝒜 k) ?_, (Finset.finite_toSet _).insert (A k)⟩,
    fun y hyY ↦ ?_⟩
  · rintro _ hU
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU
    exact hA'𝒜 k i
  · rcases hyY with ⟨α, rfl⟩ | rfl
    · by_cases hαS : α ∈ S
      · rw [he] at hαS
        obtain ⟨i, rfl⟩ := hαS
        refine eventually_atTop.mpr ⟨i, fun k hk ↦ ?_⟩
        refine mem_sUnion.mpr ⟨A' k i, mem_insert_of_mem (A k) ?_, hueA' k i⟩
        exact Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩)
      · refine Eventually.of_forall fun k ↦ ?_
        have hgt : α > β k := not_le.mp fun hle ↦ hαS (mem_iUnion.mpr ⟨k, hle⟩)
        exact mem_sUnion.mpr ⟨A k, mem_insert (A k) _, huA k α hgt⟩
    · exact Eventually.of_forall fun k ↦ mem_sUnion.mpr ⟨A k, mem_insert (A k) _, hxA k⟩

end OmegaOneCounterexample

/-! ### Section 3: Theorems 3.5--3.11 and Corollaries 3.7, 3.10 on mappings -/

section MappingPreservation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

omit [TopologicalSpace X] [TopologicalSpace Y] in
private lemma pushforward_hurewicz_of_surjective {P : Set X → Prop} {Q : Set Y → Prop}
    {f : X → Y} (hsurj : Surjective f) (hf : ∀ A : Set Y, Q A → P (f ⁻¹' A))
    (hX : ∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, P A) ∧ ⋃₀ 𝒜 k = univ) →
      ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
        ∀ x : X, ∀ᶠ k in atTop, x ∈ ⋃₀ ℬ k) :
    ∀ 𝒜 : ℕ → Set (Set Y), (∀ k, (∀ A ∈ 𝒜 k, Q A) ∧ ⋃₀ 𝒜 k = univ) →
      ∃ ℬ : ℕ → Set (Set Y), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
        ∀ y : Y, ∀ᶠ k in atTop, y ∈ ⋃₀ ℬ k := by
  intro 𝒜 h𝒜
  let 𝒜_X : ℕ → Set (Set X) := fun k ↦ (preimage f) '' 𝒜 k
  have h𝒜_X : ∀ k, (∀ U ∈ 𝒜_X k, P U) ∧ ⋃₀ 𝒜_X k = univ := fun k ↦ by
    refine ⟨?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · rintro _ ⟨A, hA𝒜, rfl⟩
      exact hf A ((h𝒜 k).1 A hA𝒜)
    · obtain ⟨A, hA𝒜, hfxA⟩ := mem_sUnion.mp ((h𝒜 k).2.symm ▸ mem_univ (f x))
      exact mem_sUnion.mpr ⟨f ⁻¹' A, ⟨A, hA𝒜, rfl⟩, hfxA⟩
  obtain ⟨ℬ_X, hℬ_X, hevt⟩ := hX 𝒜_X h𝒜_X
  let ℬ : ℕ → Set (Set Y) := fun k ↦ (image f) '' ℬ_X k
  refine ⟨ℬ, fun k ↦ ⟨?_, ((hℬ_X k).2).image _⟩, fun y ↦ ?_⟩
  · rintro _ ⟨U, hUℬ, rfl⟩
    obtain ⟨A, hA𝒜, rfl⟩ := (hℬ_X k).1 hUℬ
    rwa [hsurj.image_preimage A]
  · obtain ⟨x, rfl⟩ := hsurj y
    refine (hevt x).mono fun k hxk ↦ ?_
    obtain ⟨U, hUℬ, hxU⟩ := mem_sUnion.mp hxk
    exact mem_sUnion.mpr ⟨f '' U, ⟨U, hUℬ, rfl⟩, ⟨x, hxU, rfl⟩⟩

/-- Theorem 3.5 (line 315): An $\alpha$-continuous surjective image of an $\alpha$-Hurewicz space is
a Hurewicz space. -/
theorem IsAlphaHurewiczSpace.isHurewiczSpace_of_isAlphaContinuous_surjective {f : X → Y}
    (hX : IsAlphaHurewiczSpace X) (hf : IsAlphaContinuous f) (hsurj : Surjective f) :
    IsHurewiczSpace Y :=
  (isHurewiczSpace_iff Y).mpr
    (pushforward_hurewicz_of_surjective hsurj (isAlphaContinuous_iff.mp hf)
      ((isAlphaHurewiczSpace_iff X).mp hX))

/-- Theorem 3.6 (line 321): An $\alpha$-irresolute surjective image of an $\alpha$-Hurewicz space is
an $\alpha$-Hurewicz space. -/
theorem IsAlphaHurewiczSpace.of_isAlphaIrresolute_surjective {f : X → Y}
    (hX : IsAlphaHurewiczSpace X) (hf : IsAlphaIrresolute f) (hsurj : Surjective f) :
    IsAlphaHurewiczSpace Y :=
  (isAlphaHurewiczSpace_iff Y).mpr
    (pushforward_hurewicz_of_surjective hsurj (isAlphaIrresolute_iff.mp hf)
      ((isAlphaHurewiczSpace_iff X).mp hX))

/-- Corollary 3.7 (line 326): A continuous surjective image of an $\alpha$-Hurewicz space is a
Hurewicz space. -/
theorem IsAlphaHurewiczSpace.isHurewiczSpace_of_continuous_surjective {f : X → Y}
    (hX : IsAlphaHurewiczSpace X) (hf : Continuous f) (hsurj : Surjective f) :
    IsHurewiczSpace Y :=
  hX.isHurewiczSpace_of_isAlphaContinuous_surjective (.of_continuous hf) hsurj

/-- Theorem 3.8 (line 329): A strongly $\theta$-continuous surjective image of a $\theta$-Hurewicz
space is a Hurewicz space. -/
theorem IsThetaHurewiczSpace.isHurewiczSpace_of_isStronglyThetaContinuous_surjective {f : X → Y}
    (hX : IsThetaHurewiczSpace X) (hf : IsStronglyThetaContinuous f) (hsurj : Surjective f) :
    IsHurewiczSpace Y :=
  (isHurewiczSpace_iff Y).mpr
    (pushforward_hurewicz_of_surjective hsurj (fun _ ↦ hf.isThetaOpen_preimage)
      ((isThetaHurewiczSpace_iff X).mp hX))

/-- Theorem 3.9 (line 338): A $\theta$-continuous surjective image of a $\theta$-Hurewicz space is
a $\theta$-Hurewicz space. -/
theorem IsThetaHurewiczSpace.of_isThetaContinuous_surjective {f : X → Y}
    (hX : IsThetaHurewiczSpace X) (hf : IsThetaContinuous f) (hsurj : Surjective f) :
    IsThetaHurewiczSpace Y :=
  (isThetaHurewiczSpace_iff Y).mpr
    (pushforward_hurewicz_of_surjective hsurj (fun _ ↦ hf.isThetaOpen_preimage)
      ((isThetaHurewiczSpace_iff X).mp hX))

/-- Corollary 3.10 (line 347): A continuous surjective image of a $\theta$-Hurewicz space is a
$\theta$-Hurewicz space. -/
theorem IsThetaHurewiczSpace.of_continuous_surjective {f : X → Y}
    (hX : IsThetaHurewiczSpace X) (hf : Continuous f) (hsurj : Surjective f) :
    IsThetaHurewiczSpace Y :=
  hX.of_isThetaContinuous_surjective (.of_continuous hf) hsurj

end MappingPreservation

section StronglyAlphaOpenCharacterization

/-- Theorem 3.11 `(1) => (2)` (line 356): If $(X, \tau)$ is $\alpha$-Hurewicz, then the identity map
$\mathrm{id}_X : (X, \tau) \to (X, \tau_\alpha)$ is a strongly $\alpha$-open bijection onto the
Hurewicz space $(X, \tau_\alpha)$. -/
theorem IsAlphaHurewiczSpace.isHurewiczSpace_alphaTopology_and_isStronglyAlphaOpenMap_id
    {X : Type*} [t : TopologicalSpace X] (hX : IsAlphaHurewiczSpace X) :
    Bijective (id : X → X) ∧
      @IsStronglyAlphaOpenMap X X t (alphaTopology X) id ∧
      @IsHurewiczSpace X (alphaTopology X) :=
  ⟨bijective_id,
    (@isStronglyAlphaOpenMap_iff X X t (alphaTopology X) id).mpr
      fun U hU ↦ by simpa only [image_id, isOpen_alphaTopology_iff] using hU,
    isAlphaHurewiczSpace_iff_alphaTopology.mp hX⟩

/-- Theorem 3.11 `(2) => (1)` (line 357): If $f : X \to Y$ is a strongly $\alpha$-open bijection
from $X$ onto a Hurewicz space $Y$, then $X$ is $\alpha$-Hurewicz. -/
theorem isAlphaHurewiczSpace_of_isStronglyAlphaOpenMap_bijective
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hbij : Bijective f) (hf : IsStronglyAlphaOpenMap f) (hY : IsHurewiczSpace Y) :
    IsAlphaHurewiczSpace X := by
  rw [isAlphaHurewiczSpace_iff]
  intro 𝒜 h𝒜
  let 𝒜_Y : ℕ → Set (Set Y) := fun k ↦ (image f) '' 𝒜 k
  have h𝒜_Y : ∀ k, (∀ B ∈ 𝒜_Y k, IsOpen B) ∧ ⋃₀ 𝒜_Y k = univ := fun k ↦ by
    refine ⟨?_, eq_univ_iff_forall.mpr fun y ↦ ?_⟩
    · rintro _ ⟨A, hA𝒜, rfl⟩
      exact isStronglyAlphaOpenMap_iff.mp hf A ((h𝒜 k).1 A hA𝒜)
    · obtain ⟨x, rfl⟩ := hbij.surjective y
      obtain ⟨A, hA𝒜, hxA⟩ := mem_sUnion.mp ((h𝒜 k).2.symm ▸ mem_univ x)
      exact mem_sUnion.mpr ⟨f '' A, ⟨A, hA𝒜, rfl⟩, ⟨x, hxA, rfl⟩⟩
  obtain ⟨ℬ_Y, hℬ_Y, hevt⟩ := (isHurewiczSpace_iff Y).mp hY 𝒜_Y h𝒜_Y
  let ℬ : ℕ → Set (Set X) := fun k ↦ (preimage f) '' ℬ_Y k
  refine ⟨ℬ, fun k ↦ ⟨?_, ((hℬ_Y k).2).image _⟩, fun x ↦ (hevt (f x)).mono fun k hfxk ↦ ?_⟩
  · rintro _ ⟨V, hVℬ, rfl⟩
    obtain ⟨A, hA𝒜, rfl⟩ := (hℬ_Y k).1 hVℬ
    rwa [preimage_image_eq A hbij.injective]
  · obtain ⟨V, hVℬ, hfxV⟩ := mem_sUnion.mp hfxk
    exact mem_sUnion.mpr ⟨f ⁻¹' V, ⟨V, hVℬ, rfl⟩, hfxV⟩

/-- Theorem 3.11 (lines 351--359): A space $(X, \tau)$ is $\alpha$-Hurewicz if and only if it admits
a strongly $\alpha$-open bijection onto a Hurewicz space $(Y, \tau')$. -/
theorem isAlphaHurewiczSpace_iff_exists_isStronglyAlphaOpenMap_bijective.{u}
    {X : Type u} [t : TopologicalSpace X] :
    IsAlphaHurewiczSpace X ↔
      ∃ (Y : Type u) (t' : TopologicalSpace Y) (f : X → Y),
        Bijective f ∧ @IsStronglyAlphaOpenMap X Y t t' f ∧ @IsHurewiczSpace Y t' :=
  ⟨fun hX ↦ ⟨X, alphaTopology X, id,
    hX.isHurewiczSpace_alphaTopology_and_isStronglyAlphaOpenMap_id⟩,
    fun ⟨Y, t', f, hbij, hf, hH⟩ ↦
      @isAlphaHurewiczSpace_of_isStronglyAlphaOpenMap_bijective X Y t t' f hbij hf hH⟩

end StronglyAlphaOpenCharacterization

end Papers.arxiv_2307_00487
