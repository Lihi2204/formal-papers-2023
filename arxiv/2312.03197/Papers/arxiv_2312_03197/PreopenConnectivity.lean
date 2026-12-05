module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anika Njamcul, Aleksandar Pavlović, "On
   topology expansion using ideals", arXiv:2312.03197, https://arxiv.org/abs/2312.03197.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03197.SimpleExpansion
public import PaperLib.Topology.TopologicalSpace.SimpleExtension.Submaximal
public import PaperLib.Topology.Sets.IdealTopology.Compatibility

import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Irrational

/-!
# Preserving Regular Open Sets and Connectivity Under Ideal Topology Expansion

This module formalizes Section 4 (*Preserving regular open sets and connectivity*) of Anika
Njamcul and Aleksandar Pavlović, *On topology expansion using ideals* (`arXiv:2312.03197`),
proving all results unconditionally under standard Lean axioms:

1. **Semiregularization invariance (`deltaTopology_idealTopology_eq_of_isCodenseIdeal`)**:
   proves Theorem `\label{T64JH}`, showing that if $\tau \cap \mathcal{I} = \{\emptyset\}$, then
   $\tau_s = (\tau^*)_s$.
2. **Dense-set expansion (`deltaTopology_idealTopology_eq_of_dense`,
   `deltaTopology_idealTopology_idealOfAssignment_eq_of_dense`)**: proves Proposition
   `\label{prop2}`, showing that expanding by a dense set $A$ via any open neighborhood assignment
   preserves semiregularization `deltaTopology`, together with the non-necessity counterexample
   $X = (2, 3) \cup (4, 5)$, $A = (2, 3) \cap \mathbb{Q}$ (`twoThreeUnionFourFive`,
   `ratTwoThreeSubspace`).
3. **Disconnectedness for non-preopen or non-codense expansions
   (`not_connectedSpace_idealTopology_of_not_isPreopen`,
   `not_connectedSpace_idealTopology_idealOfFrontierAssignment_of_not_isCodenseIdeal`,
   `not_connectedSpace_idealTopology_idealOfAssignment_of_not_isCodenseIdeal`)**: proves
   Proposition `\label{prop3}` and Remark `\label{R1}` unconditionally, plus the general-ideal
   versions with properness or `[Nontrivial X]`.
4. **Preferred van Douwen neighborhood assignments (`IsPreferredAssignment`,
   `preferredAssignment`)**: formalizes the three-clause neighborhood selection rule (minimal
   open neighborhood if one exists; else open neighborhood inside $\Int(\Cl(A))$ if possible; else
   arbitrary open neighborhood) and proves $U_x \subseteq \Int(\Cl(A))$ for $x \in A$ whenever
   $A$ is preopen (`IsPreferredAssignment.subset_interior_closure_of_isPreopen`).
5. **Codenseness, regular-open preservation, and connectivity equivalence for preopen sets
   (`isCodenseIdeal_preferred_iff_isPreopen`,
   `deltaTopology_idealTopology_preferred_eq_of_isPreopen`,
   `connectedSpace_idealTopology_preferred_iff_isPreopen`,
   `exists_not_isROEquivalent_idealOfAssignment_of_isPreopen`)**: proves the codenseness
   characterization for preferred assignments, repairs regular-open preservation from
   $\mathcal{I}_A$ to $\mathcal{I}'_A$, and characterizes connectedness of $\tau^*(\mathcal{I}'_A)$
   via preopenness of $A$.

## Main declarations

Inside `namespace Papers.arxiv_2312_03197`:

- `deltaTopology_idealTopology_eq_of_isCodenseIdeal`,
  `deltaTopology_idealTopology_eq_of_dense`,
  `deltaTopology_idealTopology_idealOfAssignment_eq_of_dense`:
  semiregularization invariance for codense ideals and dense-set assignment ideals.
- `twoThreeUnionFourFive`, `ratTwoThreeSubspace`,
  `deltaTopology_idealTopology_ratTwoThreeSubspace`:
  non-dense subspace witness preserving semiregularization.
- `exists_not_isROEquivalent_idealOfAssignment_of_isPreopen`:
  counterexample showing regular-open preservation can fail for arbitrary preopen $\mathcal{I}_A$.
- `not_connectedSpace_idealTopology_of_not_isPreopen`,
  `not_connectedSpace_idealTopology_idealOfAssignment_of_not_isPreopen`,
  `not_connectedSpace_idealTopology_idealOfFrontierAssignment_of_not_isCodenseIdeal`,
  `not_connectedSpace_idealTopology_idealOfAssignment_of_not_isCodenseIdeal`,
  `not_connectedSpace_idealTopology_of_not_isCodenseIdeal_of_isProper`,
  `not_connectedSpace_idealTopology_of_not_isCodenseIdeal`:
  disconnectedness under non-preopen or non-codense ideal expansions.
- `IsMinimalOpenNhds`, `IsPreferredAssignment`, `preferredAssignment`,
  `preferredAssignment_isPreferredAssignment`, `isCodenseIdeal_preferred_iff_isPreopen`,
  `isCodenseIdeal_frontier_preferred_iff_isPreopen`,
  `deltaTopology_idealTopology_preferred_eq_of_isPreopen`,
  `deltaTopology_idealTopology_frontier_preferred_eq_of_isPreopen`,
  `connectedSpace_idealTopology_preferred_iff_isPreopen`,
  `connectedSpace_idealTopology_frontier_preferred_iff_isPreopen`:
  preferred van Douwen assignments, codenseness, regular-open preservation, and connectivity.

## Source correspondence

- Compiled source: `main.tex` (`arXiv:2312.03197`), Section 4
  (`main.tex` L281–358):
  - Theorem `\label{T64JH}` (`main.tex` L288):
    `deltaTopology_idealTopology_eq_of_isCodenseIdeal`.
  - Proposition `\label{prop2}` (`main.tex` L291–296):
    `deltaTopology_idealTopology_eq_of_dense`,
    `deltaTopology_idealTopology_idealOfAssignment_eq_of_dense`.
  - Non-dense example (`main.tex` L299–301): `twoThreeUnionFourFive`,
    `ratTwoThreeSubspace`, `deltaTopology_idealTopology_ratTwoThreeSubspace`.
  - Proposition `\label{prop3}` (`main.tex` L306–311):
    `not_connectedSpace_idealTopology_of_not_isPreopen`,
    `not_connectedSpace_idealTopology_idealOfAssignment_of_not_isPreopen`.
  - Remark `\label{R1}` (`main.tex` L314–316):
    `not_connectedSpace_idealTopology_idealOfFrontierAssignment_of_not_isCodenseIdeal`,
    `not_connectedSpace_idealTopology_idealOfAssignment_of_not_isCodenseIdeal`.
  - Preferred assignment `\mathcal{I}'_A` (`main.tex` L321–327):
    `IsMinimalOpenNhds`, `IsPreferredAssignment`, `preferredAssignment`,
    `preferredAssignment_isPreferredAssignment`.
  - Lemma `\label{L2}` (`main.tex` L330–338): `isCodenseIdeal_preferred_iff_isPreopen`,
    `isCodenseIdeal_frontier_preferred_iff_isPreopen`.
  - Corollary `\label{cor_preopen}` (`main.tex` L342–344): repaired as
    `deltaTopology_idealTopology_preferred_eq_of_isPreopen` and
    `deltaTopology_idealTopology_frontier_preferred_eq_of_isPreopen` (counterexample for
    arbitrary $\mathcal{I}_A$: `exists_not_isROEquivalent_idealOfAssignment_of_isPreopen`).
  - Theorem `\label{thm_con_preopen}` (`main.tex` L350–357):
    `connectedSpace_idealTopology_preferred_iff_isPreopen`,
    `connectedSpace_idealTopology_frontier_preferred_iff_isPreopen`.

## Formalization Notes

- Section 4 Corollary 1 (`\label{cor_preopen}`, `main.tex` L342–344) writes $\mathcal{I}_A$ in
  place of the preferred assignment ideal $\mathcal{I}'_A$ from the preceding definition and Lemma
  `\label{L2}`. Counterexample for arbitrary $\mathcal{I}_A$:
  `exists_not_isROEquivalent_idealOfAssignment_of_isPreopen`; repaired for $\mathcal{I}'_A$ in
  `deltaTopology_idealTopology_preferred_eq_of_isPreopen`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_03197

open Set TopologicalSpace PaperLib.TopologicalSpace

section SemiregularizationPreservation

/-- If `I` is a codense ideal with respect to `t` (`t ∩ I = {∅}`), then `idealTopology I` and `t`
have the same semiregularization `deltaTopology`. -/
theorem deltaTopology_idealTopology_eq_of_isCodenseIdeal
    {X : Type*} [t : TopologicalSpace X] {I : Order.Ideal (Set X)}
    (hI : IsCodenseIdeal t I) :
    @deltaTopology X (@idealTopology X t I) = @deltaTopology X t :=
  isROEquivalent_iff_deltaTopology_eq.mp
    (isROEquivalent_iff.mpr fun _ ↦ hI.isRegularOpen_idealTopology_iff)

private lemma interior_sdiff_eq_empty_of_dense {X : Type*} [t : TopologicalSpace X]
    {A : Set X} (hA : @Dense X t A) (O : Set X) :
    @interior X t (O \ A) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  obtain ⟨y, hyInt, hyA⟩ :=
    @Dense.inter_open_nonempty X t A hA (@interior X t (O \ A)) (@isOpen_interior X t _) ⟨x, hx⟩
  exact ((@interior_subset X t (O \ A)) hyInt).2 hyA

/-- **Dense-set semiregularization invariance** (frontier-assignment form): if `A` is dense in `t`,
then `idealTopology (idealOfFrontierAssignment U A)` and `t` have the same semiregularization for
every open neighborhood assignment `U` on `A \ interior A`. -/
theorem deltaTopology_idealTopology_eq_of_dense
    {X : Type*} [t : TopologicalSpace X] {A : Set X} (hA : @Dense X t A)
    {U : X → Set X} (hU : ∀ x ∈ A \ @interior X t A, @IsOpen X t (U x)) :
    @deltaTopology X (@idealTopology X t (idealOfFrontierAssignment U A)) =
      @deltaTopology X t := by
  refine deltaTopology_idealTopology_eq_of_isCodenseIdeal ?_
  exact (isCodenseIdeal_idealOfFrontierAssignment_iff hU).mpr fun x _ ↦
    interior_sdiff_eq_empty_of_dense hA (U x)

/-- **Dense-set semiregularization invariance** (full-assignment form): if `A` is dense in `t`,
then `idealTopology (idealOfAssignment U A)` and `t` have the same semiregularization for every
open neighborhood assignment `U` on `A`. -/
theorem deltaTopology_idealTopology_idealOfAssignment_eq_of_dense
    {X : Type*} [t : TopologicalSpace X] {A : Set X} (hA : @Dense X t A)
    {U : X → Set X} (hU : ∀ x ∈ A, @IsOpen X t (U x)) :
    @deltaTopology X (@idealTopology X t (idealOfAssignment U A)) =
      @deltaTopology X t := by
  refine deltaTopology_idealTopology_eq_of_isCodenseIdeal ?_
  exact (isCodenseIdeal_idealOfAssignment_iff hU).mpr fun x _ ↦
    interior_sdiff_eq_empty_of_dense hA (U x)

end SemiregularizationPreservation

section NonDenseExample

/-- The subspace `(2, 3) ∪ (4, 5)` of Euclidean `ℝ`. -/
abbrev twoThreeUnionFourFive : Type :=
  {x : ℝ // x ∈ Set.Ioo (2 : ℝ) 3 ∪ Set.Ioo 4 5}

/-- Definitional characterization of `twoThreeUnionFourFive`. -/
theorem twoThreeUnionFourFive_def :
    twoThreeUnionFourFive = {x : ℝ // x ∈ Set.Ioo (2 : ℝ) 3 ∪ Set.Ioo 4 5} := by
  rfl

/-- The subset `(2, 3) ∩ ℚ` inside `twoThreeUnionFourFive`. -/
def ratTwoThreeSubspace : Set twoThreeUnionFourFive :=
  {x | (x : ℝ) ∈ Set.Ioo (2 : ℝ) 3 ∩ Set.range ((↑) : ℚ → ℝ)}

/-- Definitional characterization of `ratTwoThreeSubspace`. -/
theorem ratTwoThreeSubspace_def :
    ratTwoThreeSubspace = {x : twoThreeUnionFourFive |
      (x : ℝ) ∈ Set.Ioo (2 : ℝ) 3 ∩ Set.range ((↑) : ℚ → ℝ)} := by
  rfl

/-- Membership characterization for `ratTwoThreeSubspace`. -/
@[simp, grind =]
theorem mem_ratTwoThreeSubspace_iff {x : twoThreeUnionFourFive} :
    x ∈ ratTwoThreeSubspace ↔ (x : ℝ) ∈ Set.Ioo (2 : ℝ) 3 ∩ Set.range ((↑) : ℚ → ℝ) := by
  rfl

/-- The subset `ratTwoThreeSubspace` is not open in `twoThreeUnionFourFive`. -/
theorem not_isOpen_ratTwoThreeSubspace : ¬ IsOpen ratTwoThreeSubspace := by
  intro ho
  rw [isOpen_induced_iff] at ho
  obtain ⟨V, hVo, hVeq⟩ := ho
  have h52_mem : (⟨5 / 2, Or.inl ⟨by norm_num, by norm_num⟩⟩ : twoThreeUnionFourFive) ∈
      ratTwoThreeSubspace := ⟨⟨by norm_num, by norm_num⟩, ⟨5 / 2, by norm_num⟩⟩
  have h52_V : (5 / 2 : ℝ) ∈ V := by
    have h' : (⟨5 / 2, Or.inl ⟨by norm_num, by norm_num⟩⟩ : twoThreeUnionFourFive) ∈
        Subtype.val ⁻¹' V := hVeq ▸ h52_mem
    exact h'
  obtain ⟨r, ⟨hrV, hrI⟩, hrIrr⟩ :=
    dense_irrational.inter_open_nonempty (V ∩ Set.Ioo (2 : ℝ) 3) (hVo.inter isOpen_Ioo)
      ⟨5 / 2, h52_V, by norm_num, by norm_num⟩
  have hr_mem : (⟨r, Or.inl hrI⟩ : twoThreeUnionFourFive) ∈ Subtype.val ⁻¹' V := hrV
  rw [hVeq, mem_ratTwoThreeSubspace_iff] at hr_mem
  exact hrIrr hr_mem.2

/-- The subset `ratTwoThreeSubspace` is not dense in `twoThreeUnionFourFive` because it is
disjoint from the nonempty open subset `(4, 5)`. -/
theorem not_dense_ratTwoThreeSubspace : ¬ Dense ratTwoThreeSubspace := by
  intro hd
  let W : Set twoThreeUnionFourFive := Subtype.val ⁻¹' Set.Ioo (4 : ℝ) 5
  have hWo : IsOpen W := isOpen_Ioo.preimage continuous_subtype_val
  let x₀ : twoThreeUnionFourFive := ⟨9 / 2, Or.inr ⟨by norm_num, by norm_num⟩⟩
  have hx₀ : x₀ ∈ W := ⟨by norm_num, by norm_num⟩
  obtain ⟨y, hyW, hyA⟩ := hd.inter_open_nonempty W hWo ⟨x₀, hx₀⟩
  rw [mem_ratTwoThreeSubspace_iff] at hyA
  have hlt3 : (y : ℝ) < 3 := hyA.1.2
  have hgt4 : (4 : ℝ) < (y : ℝ) := hyW.1
  linarith

/-- The subset `ratTwoThreeSubspace` is preopen in `twoThreeUnionFourFive`, since its closure
contains the open set `(2, 3)`. -/
theorem isPreopen_ratTwoThreeSubspace : IsPreopen ratTwoThreeSubspace := by
  let U₂₃ : Set twoThreeUnionFourFive := Subtype.val ⁻¹' Set.Ioo (2 : ℝ) 3
  have hU₂₃_open : IsOpen U₂₃ := isOpen_Ioo.preimage continuous_subtype_val
  have hU₂₃_cl : U₂₃ ⊆ closure ratTwoThreeSubspace := by
    intro x hx
    rw [mem_closure_iff]
    intro O hO hxO
    rw [isOpen_induced_iff] at hO
    obtain ⟨V, hVo, rfl⟩ := hO
    have hxVI : (x : ℝ) ∈ V ∩ Set.Ioo (2 : ℝ) 3 := ⟨hxO, hx⟩
    obtain ⟨r, ⟨hrV, hrI⟩, hrQ⟩ :=
      (Rat.denseRange_cast).inter_open_nonempty (V ∩ Set.Ioo (2 : ℝ) 3)
        (hVo.inter isOpen_Ioo) ⟨(x : ℝ), hxVI⟩
    refine ⟨⟨r, Or.inl hrI⟩, hrV, ?_⟩
    exact ⟨hrI, hrQ⟩
  have hsub : ratTwoThreeSubspace ⊆ U₂₃ := fun _ hx ↦ hx.1
  exact hsub.trans (interior_maximal hU₂₃_cl hU₂₃_open)

/-- On `twoThreeUnionFourFive`, expanding the subspace topology via `ratTwoThreeSubspace` with
the constant neighborhood assignment `U _ = (2, 3)` preserves semiregularization even though
`ratTwoThreeSubspace` is not dense. -/
theorem deltaTopology_idealTopology_ratTwoThreeSubspace :
    @deltaTopology twoThreeUnionFourFive
      (idealTopology
        (idealOfAssignment
          (fun _ : twoThreeUnionFourFive ↦ Subtype.val ⁻¹' Set.Ioo (2 : ℝ) 3)
          ratTwoThreeSubspace)) =
      @deltaTopology twoThreeUnionFourFive inferInstance := by
  let U : twoThreeUnionFourFive → Set twoThreeUnionFourFive :=
    fun _ ↦ Subtype.val ⁻¹' Set.Ioo (2 : ℝ) 3
  have hUo : ∀ x ∈ ratTwoThreeSubspace, IsOpen (U x) :=
    fun _ _ ↦ isOpen_Ioo.preimage continuous_subtype_val
  refine deltaTopology_idealTopology_eq_of_isCodenseIdeal ?_
  rw [isCodenseIdeal_idealOfAssignment_iff hUo]
  intro x _
  refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
  have hIntOpen : IsOpen (interior (U x \ ratTwoThreeSubspace)) := isOpen_interior
  rw [isOpen_induced_iff] at hIntOpen
  obtain ⟨V, hVo, hVeq⟩ := hIntOpen
  have hyV : (y : ℝ) ∈ V := by
    have hy' : y ∈ Subtype.val ⁻¹' V := hVeq ▸ hy
    exact hy'
  have hyI : (y : ℝ) ∈ Set.Ioo (2 : ℝ) 3 := ((interior_subset hy).1)
  obtain ⟨r, ⟨hrV, hrI⟩, hrQ⟩ :=
    (Rat.denseRange_cast).inter_open_nonempty (V ∩ Set.Ioo (2 : ℝ) 3)
      (hVo.inter isOpen_Ioo) ⟨(y : ℝ), ⟨hyV, hyI⟩⟩
  let z : twoThreeUnionFourFive := ⟨r, Or.inl hrI⟩
  have hzInt : z ∈ interior (U x \ ratTwoThreeSubspace) := by
    rw [← hVeq]
    exact hrV
  exact (interior_subset hzInt).2 ⟨hrI, hrQ⟩

/-- **Arbitrary-assignment counterexample for preopen sets**: using the arbitrary neighborhood
assignment ideal $\mathcal{I}_A$ in place of a preferred assignment ideal $\mathcal{I}'_A$ can fail
to preserve regular open sets for preopen subsets. Taking the preopen non-open subset
`ratTwoThreeSubspace` in `twoThreeUnionFourFive` with `U _ = Set.univ`, the singleton `{9/2}`
becomes clopen (hence regular open) in `idealTopology (idealOfAssignment U ratTwoThreeSubspace)`
while not open in `twoThreeUnionFourFive`, so the semiregularization `deltaTopology` is not
preserved. -/
theorem exists_not_isROEquivalent_idealOfAssignment_of_isPreopen :
    ∃ (X : Type) (t : TopologicalSpace X) (A : Set X) (U : X → Set X),
      ¬ @IsOpen X t A ∧
      @IsPreopen X t A ∧
      (∀ x ∈ A, @IsOpen X t (U x) ∧ x ∈ U x) ∧
      ¬ IsROEquivalent (@idealTopology X t (idealOfAssignment U A)) t ∧
      @deltaTopology X (@idealTopology X t (idealOfAssignment U A)) ≠ @deltaTopology X t := by
  let U : twoThreeUnionFourFive → Set twoThreeUnionFourFive := fun _ ↦ Set.univ
  let I : Order.Ideal (Set twoThreeUnionFourFive) := idealOfAssignment U ratTwoThreeSubspace
  let x₀ : twoThreeUnionFourFive := ⟨9 / 2, Or.inr ⟨by norm_num, by norm_num⟩⟩
  let y₀ : twoThreeUnionFourFive := ⟨5 / 2, Or.inl ⟨by norm_num, by norm_num⟩⟩
  have hy₀_mem : y₀ ∈ ratTwoThreeSubspace := ⟨⟨by norm_num, by norm_num⟩, ⟨5 / 2, by norm_num⟩⟩
  have hx₀_not_rat : x₀ ∉ ratTwoThreeSubspace := fun h ↦ by
    rw [mem_ratTwoThreeSubspace_iff] at h
    have hlt3 : (9 / 2 : ℝ) < 3 := h.1.2
    norm_num at hlt3
  have hx₀_memI : ({x₀} : Set twoThreeUnionFourFive) ∈ I := by
    refine I.lower ?_ (sdiff_mem_idealOfAssignment U hy₀_mem)
    rintro z rfl
    exact ⟨trivial, hx₀_not_rat⟩
  let V : Set twoThreeUnionFourFive := Subtype.val ⁻¹' Set.Ioo (4 : ℝ) 5
  have hVo : IsOpen V := isOpen_Ioo.preimage continuous_subtype_val
  have hVsdiffI : V \ {x₀} ∈ I := by
    refine I.lower ?_ (sdiff_mem_idealOfAssignment U hy₀_mem)
    intro z hz
    refine ⟨trivial, fun hzA ↦ ?_⟩
    rw [mem_ratTwoThreeSubspace_iff] at hzA
    have hz4 : (4 : ℝ) < (z : ℝ) := hz.1.1
    have hz3 : (z : ℝ) < 3 := hzA.1.2
    linarith
  have hx₀_eq : ({x₀} : Set twoThreeUnionFourFive) = V \ (V \ {x₀}) := by
    ext z
    simp only [Set.mem_singleton_iff, Set.mem_sdiff, not_and, not_not]
    refine ⟨?_, fun h ↦ h.2 h.1⟩
    rintro rfl
    exact ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ rfl⟩
  have hx₀_clopen : @IsClopen twoThreeUnionFourFive (idealTopology I) {x₀} := by
    refine ⟨@isClosed_idealTopology_of_mem _ _ I {x₀} hx₀_memI, ?_⟩
    rw [hx₀_eq]
    exact @isOpen_idealTopology_sdiff_of_mem _ _ I V (V \ {x₀}) hVo hVsdiffI
  have hx₀_ro : @IsRegularOpen twoThreeUnionFourFive (idealTopology I) {x₀} :=
    @IsClopen.isRegularOpen twoThreeUnionFourFive (idealTopology I) {x₀} hx₀_clopen
  have hx₀_not_open : ¬ IsOpen ({x₀} : Set twoThreeUnionFourFive) := by
    intro ho
    rw [isOpen_induced_iff] at ho
    obtain ⟨W, hWo, hWeq⟩ := ho
    have hx₀_W : (9 / 2 : ℝ) ∈ W := by
      have h' : x₀ ∈ Subtype.val ⁻¹' W := hWeq ▸ Set.mem_singleton x₀
      exact h'
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.isOpen_iff.mp (hWo.inter (isOpen_Ioo (a := (4 : ℝ)) (b := 5))) (9 / 2)
        ⟨hx₀_W, by norm_num, by norm_num⟩
    let δ' : ℝ := min δ (1 / 4)
    have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
    have hpt_W : (9 / 2 + δ' / 2 : ℝ) ∈ W ∩ Set.Ioo (4 : ℝ) 5 := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ'_pos)]
      linarith [min_le_left δ (1 / 4)]
    let z : twoThreeUnionFourFive := ⟨9 / 2 + δ' / 2, Or.inr hpt_W.2⟩
    have hz_mem : z ∈ Subtype.val ⁻¹' W := hpt_W.1
    rw [hWeq, Set.mem_singleton_iff] at hz_mem
    have hval : (z : ℝ) = (x₀ : ℝ) := congrArg Subtype.val hz_mem
    change 9 / 2 + δ' / 2 = 9 / 2 at hval
    linarith
  have hnot_ro : ¬ IsROEquivalent (@idealTopology twoThreeUnionFourFive inferInstance I)
      inferInstance := by
    intro hro
    exact hx₀_not_open (((isROEquivalent_iff.mp hro {x₀}).mp hx₀_ro).isOpen)
  refine ⟨twoThreeUnionFourFive, inferInstance, ratTwoThreeSubspace, U,
    not_isOpen_ratTwoThreeSubspace, isPreopen_ratTwoThreeSubspace,
    fun _ _ ↦ ⟨isOpen_univ, trivial⟩, hnot_ro, ?_⟩
  intro heq
  exact hnot_ro (isROEquivalent_iff_deltaTopology_eq.mpr heq)

end NonDenseExample

section DisconnectednessResults

private lemma not_connectedSpace_idealTopology_of_isClopen_witness
    {X : Type*} [t : TopologicalSpace X] {I : Order.Ideal (Set X)} {W : Set X}
    (hWo : @IsOpen X t W) (hWI : W ∈ I) (hWne : W.Nonempty) (hWuniv : W ≠ Set.univ) :
    ¬ @ConnectedSpace X (@idealTopology X t I) := by
  intro hcon
  let _ : TopologicalSpace X := @idealTopology X t I
  have hclopen : IsClopen W :=
    ⟨@isClosed_idealTopology_of_mem X t I W hWI, @idealTopology_le X t I W hWo⟩
  rcases isClopen_iff.mp hclopen with hem | huniv
  · exact hWne.ne_empty hem
  · exact hWuniv huniv

/-- **Disconnectedness for non-preopen sets** (frontier-assignment form): if `A` is not preopen
in `t`, then `idealTopology (idealOfFrontierAssignment U A)` is not connected for any open
neighborhood assignment `U` on `A \ interior A`. -/
theorem not_connectedSpace_idealTopology_of_not_isPreopen
    {X : Type*} [t : TopologicalSpace X] {A : Set X} (hA : ¬ @IsPreopen X t A)
    {U : X → Set X} (hU : ∀ x ∈ A \ @interior X t A, @IsOpen X t (U x) ∧ x ∈ U x) :
    ¬ @ConnectedSpace X (@idealTopology X t (idealOfFrontierAssignment U A)) := by
  rw [@isPreopen_iff X t A, Set.not_subset] at hA
  obtain ⟨x, hxA, hxNotIntCl⟩ := hA
  have hxNotInt : x ∉ @interior X t A := fun hxInt ↦
    hxNotIntCl ((@interior_mono X t _ _ (@subset_closure X t A)) hxInt)
  have hxFr : x ∈ A \ @interior X t A := ⟨hxA, hxNotInt⟩
  let W : Set X := U x \ @closure X t A
  have hWo : @IsOpen X t W := (hU x hxFr).1.sdiff (@isClosed_closure X t A)
  have hWI : W ∈ idealOfFrontierAssignment U A := by
    refine (idealOfFrontierAssignment U A).lower ?_
      (sdiff_mem_idealOfFrontierAssignment U hxFr)
    exact Set.sdiff_subset_sdiff_right (@subset_closure X t A)
  have hWne : W.Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hem
    exact hxNotIntCl ((@interior_maximal X t _ _ hem (hU x hxFr).1) (hU x hxFr).2)
  have hWuniv : W ≠ Set.univ := by
    intro huniv
    have hxW : x ∈ W := huniv ▸ Set.mem_univ x
    exact hxW.2 ((@subset_closure X t A) hxA)
  exact not_connectedSpace_idealTopology_of_isClopen_witness hWo hWI hWne hWuniv

/-- **Disconnectedness for non-preopen sets** (full-assignment form): if `A` is not preopen in
`t`, then `idealTopology (idealOfAssignment U A)` is not connected for any open neighborhood
assignment `U` on `A`. -/
theorem not_connectedSpace_idealTopology_idealOfAssignment_of_not_isPreopen
    {X : Type*} [t : TopologicalSpace X] {A : Set X} (hA : ¬ @IsPreopen X t A)
    {U : X → Set X} (hU : ∀ x ∈ A, @IsOpen X t (U x) ∧ x ∈ U x) :
    ¬ @ConnectedSpace X (@idealTopology X t (idealOfAssignment U A)) := by
  rw [@isPreopen_iff X t A, Set.not_subset] at hA
  obtain ⟨x, hxA, hxNotIntCl⟩ := hA
  let W : Set X := U x \ @closure X t A
  have hWo : @IsOpen X t W := (hU x hxA).1.sdiff (@isClosed_closure X t A)
  have hWI : W ∈ idealOfAssignment U A := by
    refine (idealOfAssignment U A).lower ?_ (sdiff_mem_idealOfAssignment U hxA)
    exact Set.sdiff_subset_sdiff_right (@subset_closure X t A)
  have hWne : W.Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hem
    exact hxNotIntCl ((@interior_maximal X t _ _ hem (hU x hxA).1) (hU x hxA).2)
  have hWuniv : W ≠ Set.univ := by
    intro huniv
    have hxW : x ∈ W := huniv ▸ Set.mem_univ x
    exact hxW.2 ((@subset_closure X t A) hxA)
  exact not_connectedSpace_idealTopology_of_isClopen_witness hWo hWI hWne hWuniv

private lemma ne_univ_of_mem_idealOfAssignment {X : Type*} {U : X → Set X} {A B : Set X}
    (hB : B ∈ idealOfAssignment U A) (hBne : B.Nonempty) : B ≠ Set.univ := by
  rw [mem_idealOfAssignment_iff] at hB
  obtain ⟨F, hFA, hBF⟩ := hB
  have hFne : F.Nonempty := by
    by_contra hFe
    rw [Finset.not_nonempty_iff_eq_empty] at hFe
    subst hFe
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.subset_empty_iff]
      at hBF
    exact hBne.ne_empty hBF
  obtain ⟨x₀, hx₀F⟩ := hFne
  intro huniv
  obtain ⟨x, _, hx⟩ := Set.mem_iUnion₂.mp (hBF (huniv ▸ Set.mem_univ x₀))
  exact hx.2 (hFA hx₀F)

/-- **Disconnectedness for non-codense assignment ideals** (frontier-assignment form): if
`idealOfFrontierAssignment U A` is not codense with respect to `t` (`t ∩ I_A ≠ {∅}`), then
`idealTopology` is not connected (with no nontriviality assumption needed because any nonempty
`B ∈ I_A` avoids some `x₀ ∈ A`). -/
theorem not_connectedSpace_idealTopology_idealOfFrontierAssignment_of_not_isCodenseIdeal
    {X : Type*} [t : TopologicalSpace X] {U : X → Set X} {A : Set X}
    (hI : ¬ IsCodenseIdeal t (idealOfFrontierAssignment U A)) :
    ¬ @ConnectedSpace X (@idealTopology X t (idealOfFrontierAssignment U A)) := by
  rw [isCodenseIdeal_iff] at hI
  push Not at hI
  obtain ⟨B, hBo, hBI, hBne⟩ := hI
  have hBuniv : B ≠ Set.univ :=
    ne_univ_of_mem_idealOfAssignment (idealOfFrontierAssignment_le U A hBI) hBne
  exact not_connectedSpace_idealTopology_of_isClopen_witness hBo hBI hBne hBuniv

/-- **Disconnectedness for non-codense assignment ideals** (full-assignment form): if
`idealOfAssignment U A` is not codense with respect to `t` (`t ∩ I_A ≠ {∅}`), then
`idealTopology` is not connected. -/
theorem not_connectedSpace_idealTopology_idealOfAssignment_of_not_isCodenseIdeal
    {X : Type*} [t : TopologicalSpace X] {U : X → Set X} {A : Set X}
    (hI : ¬ IsCodenseIdeal t (idealOfAssignment U A)) :
    ¬ @ConnectedSpace X (@idealTopology X t (idealOfAssignment U A)) := by
  rw [isCodenseIdeal_iff] at hI
  push Not at hI
  obtain ⟨B, hBo, hBI, hBne⟩ := hI
  have hBuniv : B ≠ Set.univ := ne_univ_of_mem_idealOfAssignment hBI hBne
  exact not_connectedSpace_idealTopology_of_isClopen_witness hBo hBI hBne hBuniv

/-- **Disconnectedness for non-codense proper ideals**: for any proper ideal `I` on `X`, if `I` is
not codense with respect to `t`, then `idealTopology I` is not connected. -/
theorem not_connectedSpace_idealTopology_of_not_isCodenseIdeal_of_isProper
    {X : Type*} [t : TopologicalSpace X] {I : Order.Ideal (Set X)} (hproper : I.IsProper)
    (hI : ¬ IsCodenseIdeal t I) :
    ¬ @ConnectedSpace X (@idealTopology X t I) := by
  rw [isCodenseIdeal_iff] at hI
  push Not at hI
  obtain ⟨B, hBo, hBI, hBne⟩ := hI
  have hBuniv : B ≠ Set.univ := fun huniv ↦
    (Order.Ideal.isProper_iff_top_notMem.mp hproper) (by rw [Set.top_eq_univ, ← huniv]; exact hBI)
  exact not_connectedSpace_idealTopology_of_isClopen_witness hBo hBI hBne hBuniv

/-- **Disconnectedness for non-codense ideals on nontrivial spaces**: if `I` is not codense with
respect to `t` (`t ∩ I ≠ {∅}`), then `idealTopology I` is not connected. -/
theorem not_connectedSpace_idealTopology_of_not_isCodenseIdeal
    {X : Type*} [Nontrivial X] [t : TopologicalSpace X] {I : Order.Ideal (Set X)}
    (hI : ¬ IsCodenseIdeal t I) :
    ¬ @ConnectedSpace X (@idealTopology X t I) := by
  rw [isCodenseIdeal_iff] at hI
  push Not at hI
  obtain ⟨B, hBo, hBI, hBne⟩ := hI
  intro hcon
  let _ : TopologicalSpace X := @idealTopology X t I
  have hBclopen : IsClopen B :=
    ⟨@isClosed_idealTopology_of_mem X t I B hBI, @idealTopology_le X t I B hBo⟩
  have hBuniv : B = Set.univ := by
    rcases isClopen_iff.mp hBclopen with hem | huniv
    · exact absurd hem hBne.ne_empty
    · exact huniv
  have hunivI : (Set.univ : Set X) ∈ I := hBuniv ▸ hBI
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hxClosed : IsClosed ({x} : Set X) :=
    @isClosed_idealTopology_of_mem X t I {x} (I.lower (Set.subset_univ _) hunivI)
  have hxcClosed : IsClosed ({x}ᶜ : Set X) :=
    @isClosed_idealTopology_of_mem X t I {x}ᶜ (I.lower (Set.subset_univ _) hunivI)
  have hxClopen : IsClopen ({x} : Set X) := ⟨hxClosed, isClosed_compl_iff.mp hxcClosed⟩
  rcases isClopen_iff.mp hxClopen with hem | huniv
  · exact Set.singleton_ne_empty x hem
  · have hy : y ∈ ({x} : Set X) := huniv ▸ Set.mem_univ y
    exact hxy (Set.mem_singleton_iff.mp hy).symm

end DisconnectednessResults

section PreferredAssignments

/-- `IsMinimalOpenNhds x V` states that `V` is the smallest open neighborhood of `x`: `V` is
open, `x ∈ V`, and `V ⊆ W` for every open set `W` containing `x`. -/
def IsMinimalOpenNhds {X : Type*} [t : TopologicalSpace X] (x : X) (V : Set X) : Prop :=
  @IsOpen X t V ∧ x ∈ V ∧ ∀ W : Set X, @IsOpen X t W → x ∈ W → V ⊆ W

/-- Definitional characterization of `IsMinimalOpenNhds`. -/
theorem isMinimalOpenNhds_def {X : Type*} [t : TopologicalSpace X] (x : X) (V : Set X) :
    IsMinimalOpenNhds x V =
      (@IsOpen X t V ∧ x ∈ V ∧ ∀ W : Set X, @IsOpen X t W → x ∈ W → V ⊆ W) := by
  rfl

/-- Logical equivalence unfolding `IsMinimalOpenNhds`. -/
@[simp, grind =]
theorem isMinimalOpenNhds_iff {X : Type*} [t : TopologicalSpace X] {x : X} {V : Set X} :
    IsMinimalOpenNhds x V ↔
      @IsOpen X t V ∧ x ∈ V ∧ ∀ W : Set X, @IsOpen X t W → x ∈ W → V ⊆ W := by
  rfl

/-- A neighborhood assignment `U : X → Set X` is a *preferred van Douwen assignment* for `A` if
for every `x : X`:
1. `U x` is an open neighborhood of `x`;
2. if `x` admits a minimal open neighborhood, `U x` is minimal;
3. otherwise, if `x` admits an open neighborhood inside `interior (closure A)`, then
   `U x ⊆ interior (closure A)`. -/
def IsPreferredAssignment {X : Type*} [t : TopologicalSpace X]
    (A : Set X) (U : X → Set X) : Prop :=
  ∀ x : X,
    (@IsOpen X t (U x) ∧ x ∈ U x) ∧
    ((∃ V : Set X, IsMinimalOpenNhds x V) → IsMinimalOpenNhds x (U x)) ∧
    ((¬ ∃ V : Set X, IsMinimalOpenNhds x V) →
      (∃ V : Set X, @IsOpen X t V ∧ x ∈ V ∧ V ⊆ @interior X t (@closure X t A)) →
      U x ⊆ @interior X t (@closure X t A))

/-- Definitional characterization of `IsPreferredAssignment`. -/
theorem isPreferredAssignment_def {X : Type*} [t : TopologicalSpace X]
    (A : Set X) (U : X → Set X) :
    IsPreferredAssignment A U =
      (∀ x : X,
        (@IsOpen X t (U x) ∧ x ∈ U x) ∧
        ((∃ V : Set X, IsMinimalOpenNhds x V) → IsMinimalOpenNhds x (U x)) ∧
        ((¬ ∃ V : Set X, IsMinimalOpenNhds x V) →
          (∃ V : Set X, @IsOpen X t V ∧ x ∈ V ∧ V ⊆ @interior X t (@closure X t A)) →
          U x ⊆ @interior X t (@closure X t A))) := by
  rfl

/-- Logical equivalence unfolding `IsPreferredAssignment`. -/
@[simp, grind =]
theorem isPreferredAssignment_iff {X : Type*} [t : TopologicalSpace X]
    {A : Set X} {U : X → Set X} :
    IsPreferredAssignment A U ↔
      ∀ x : X,
        (@IsOpen X t (U x) ∧ x ∈ U x) ∧
        ((∃ V : Set X, IsMinimalOpenNhds x V) → IsMinimalOpenNhds x (U x)) ∧
        ((¬ ∃ V : Set X, IsMinimalOpenNhds x V) →
          (∃ V : Set X, @IsOpen X t V ∧ x ∈ V ∧ V ⊆ @interior X t (@closure X t A)) →
          U x ⊆ @interior X t (@closure X t A)) := by
  rfl

/-- Every preferred assignment maps each `x : X` to an open neighborhood of `x`. -/
theorem IsPreferredAssignment.isOpen_and_mem {X : Type*} [t : TopologicalSpace X]
    {A : Set X} {U : X → Set X} (hU : IsPreferredAssignment A U) (x : X) :
    @IsOpen X t (U x) ∧ x ∈ U x :=
  (isPreferredAssignment_iff.mp hU x).1

/-- When `A` is preopen and `U` is a preferred assignment for `A`, every `x ∈ A` satisfies
`U x ⊆ interior (closure A)`. -/
theorem IsPreferredAssignment.subset_interior_closure_of_isPreopen
    {X : Type*} [t : TopologicalSpace X] {A : Set X} {U : X → Set X}
    (hU : IsPreferredAssignment A U) (hA : @IsPreopen X t A) {x : X} (hx : x ∈ A) :
    U x ⊆ @interior X t (@closure X t A) := by
  have hxInt : x ∈ @interior X t (@closure X t A) := hA hx
  by_cases hmin : ∃ V : Set X, IsMinimalOpenNhds x V
  · have hminU : IsMinimalOpenNhds x (U x) := (isPreferredAssignment_iff.mp hU x).2.1 hmin
    exact (isMinimalOpenNhds_iff.mp hminU).2.2
      (@interior X t (@closure X t A)) (@isOpen_interior X t _) hxInt
  · exact (isPreferredAssignment_iff.mp hU x).2.2 hmin
      ⟨@interior X t (@closure X t A), @isOpen_interior X t _, hxInt, Set.Subset.rfl⟩

/-- Canonical choice of a preferred van Douwen neighborhood assignment for `A : Set X`. -/
noncomputable def preferredAssignment {X : Type*} [t : TopologicalSpace X] (A : Set X) :
    X → Set X := by
  classical
  exact fun x ↦
    if h1 : ∃ V : Set X, IsMinimalOpenNhds x V then
      Classical.choose h1
    else if h2 : ∃ V : Set X, @IsOpen X t V ∧ x ∈ V ∧ V ⊆ @interior X t (@closure X t A) then
      Classical.choose h2
    else
      Set.univ

/-- Definitional unfolding of `preferredAssignment`. -/
theorem preferredAssignment_def {X : Type*} [t : TopologicalSpace X] (A : Set X) :
    preferredAssignment A = by
      classical
      exact fun x ↦
        if h1 : ∃ V : Set X, IsMinimalOpenNhds x V then
          Classical.choose h1
        else if h2 : ∃ V : Set X, @IsOpen X t V ∧ x ∈ V ∧
            V ⊆ @interior X t (@closure X t A) then
          Classical.choose h2
        else
          Set.univ := by
  rfl

/-- `preferredAssignment A` satisfies `IsPreferredAssignment A`. -/
theorem preferredAssignment_isPreferredAssignment {X : Type*} [t : TopologicalSpace X]
    (A : Set X) :
    IsPreferredAssignment A (preferredAssignment A) := by
  classical
  rw [isPreferredAssignment_iff]
  intro x
  rw [preferredAssignment_def]
  dsimp only
  split_ifs with h1 h2
  · have hmin : IsMinimalOpenNhds x (Classical.choose h1) := Classical.choose_spec h1
    have hmin_unfold := isMinimalOpenNhds_iff.mp hmin
    exact ⟨⟨hmin_unfold.1, hmin_unfold.2.1⟩, fun _ ↦ hmin, fun hn _ ↦ absurd h1 hn⟩
  · have hspec := Classical.choose_spec h2
    exact ⟨⟨hspec.1, hspec.2.1⟩, fun hex ↦ absurd hex h1, fun _ _ ↦ hspec.2.2⟩
  · exact ⟨⟨@isOpen_univ X t, Set.mem_univ x⟩, fun hex ↦ absurd hex h1,
      fun _ hex2 ↦ absurd hex2 h2⟩

end PreferredAssignments

section PreopenCodenseAndConnectivity

/-- **Codenseness of preferred full assignment**: for a preferred assignment `U` of `A`,
`idealOfAssignment U A` is codense with respect to `t` if and only if `A` is preopen in `t`. -/
theorem isCodenseIdeal_preferred_iff_isPreopen
    {X : Type*} [t : TopologicalSpace X] {A : Set X} {U : X → Set X}
    (hU : IsPreferredAssignment A U) :
    IsCodenseIdeal t (idealOfAssignment U A) ↔ @IsPreopen X t A := by
  have hUo : ∀ x ∈ A, @IsOpen X t (U x) := fun x _ ↦ (hU.isOpen_and_mem x).1
  rw [isCodenseIdeal_idealOfAssignment_iff hUo]
  refine ⟨fun hint x hxA ↦ ?_, fun hA x hxA ↦ ?_⟩
  · by_contra hxNotInt
    have hW_sub : U x \ @closure X t A ⊆ U x \ A :=
      Set.sdiff_subset_sdiff_right (@subset_closure X t A)
    have hW_open : @IsOpen X t (U x \ @closure X t A) :=
      (hU.isOpen_and_mem x).1.sdiff (@isClosed_closure X t A)
    have hW_eq : U x \ @closure X t A = ∅ := by
      have hsub : U x \ @closure X t A ⊆ @interior X t (U x \ A) :=
        @interior_maximal X t _ _ hW_sub hW_open
      rwa [hint x hxA, Set.subset_empty_iff] at hsub
    rw [Set.sdiff_eq_empty] at hW_eq
    exact hxNotInt ((@interior_maximal X t _ _ hW_eq (hU.isOpen_and_mem x).1)
      (hU.isOpen_and_mem x).2)
  · have hsub : U x \ A ⊆ @interior X t (@closure X t A) \ A :=
      Set.sdiff_subset_sdiff_left (hU.subset_interior_closure_of_isPreopen hA hxA)
    have hint_sub : @interior X t (U x \ A) ⊆
        @interior X t (@interior X t (@closure X t A) \ A) :=
      @interior_mono X t _ _ hsub
    rw [@IsPreopen.interior_sdiff_eq_empty X t A hA, Set.subset_empty_iff] at hint_sub
    exact hint_sub

/-- **Codenseness of preferred frontier assignment**: for a preferred assignment `U` of `A`,
`idealOfFrontierAssignment U A` is codense with respect to `t` if and only if `A` is preopen in
`t`. -/
theorem isCodenseIdeal_frontier_preferred_iff_isPreopen
    {X : Type*} [t : TopologicalSpace X] {A : Set X} {U : X → Set X}
    (hU : IsPreferredAssignment A U) :
    IsCodenseIdeal t (idealOfFrontierAssignment U A) ↔ @IsPreopen X t A := by
  have hUo : ∀ x ∈ A \ @interior X t A, @IsOpen X t (U x) :=
    fun x _ ↦ (hU.isOpen_and_mem x).1
  rw [isCodenseIdeal_idealOfFrontierAssignment_iff hUo]
  refine ⟨fun hint x hxA ↦ ?_, fun hA x hxFr ↦ ?_⟩
  · by_contra hxNotIntCl
    have hxNotInt : x ∉ @interior X t A := fun hxInt ↦
      hxNotIntCl ((@interior_mono X t _ _ (@subset_closure X t A)) hxInt)
    have hW_sub : U x \ @closure X t A ⊆ U x \ A :=
      Set.sdiff_subset_sdiff_right (@subset_closure X t A)
    have hW_open : @IsOpen X t (U x \ @closure X t A) :=
      (hU.isOpen_and_mem x).1.sdiff (@isClosed_closure X t A)
    have hW_eq : U x \ @closure X t A = ∅ := by
      have hsub : U x \ @closure X t A ⊆ @interior X t (U x \ A) :=
        @interior_maximal X t _ _ hW_sub hW_open
      rwa [hint x ⟨hxA, hxNotInt⟩, Set.subset_empty_iff] at hsub
    rw [Set.sdiff_eq_empty] at hW_eq
    exact hxNotIntCl ((@interior_maximal X t _ _ hW_eq (hU.isOpen_and_mem x).1)
      (hU.isOpen_and_mem x).2)
  · have hsub : U x \ A ⊆ @interior X t (@closure X t A) \ A :=
      Set.sdiff_subset_sdiff_left (hU.subset_interior_closure_of_isPreopen hA hxFr.1)
    have hint_sub : @interior X t (U x \ A) ⊆
        @interior X t (@interior X t (@closure X t A) \ A) :=
      @interior_mono X t _ _ hsub
    rw [@IsPreopen.interior_sdiff_eq_empty X t A hA, Set.subset_empty_iff] at hint_sub
    exact hint_sub

/-- **Semiregularization preservation for preferred full assignment**: if `U` is a preferred
assignment of a preopen set `A`, then `idealTopology (idealOfAssignment U A)` and `t` have the
same semiregularization `deltaTopology`. -/
theorem deltaTopology_idealTopology_preferred_eq_of_isPreopen
    {X : Type*} [t : TopologicalSpace X] {A : Set X} {U : X → Set X}
    (hU : IsPreferredAssignment A U) (hA : @IsPreopen X t A) :
    @deltaTopology X (@idealTopology X t (idealOfAssignment U A)) = @deltaTopology X t :=
  deltaTopology_idealTopology_eq_of_isCodenseIdeal
    ((isCodenseIdeal_preferred_iff_isPreopen hU).mpr hA)

/-- **Semiregularization preservation for preferred frontier assignment**: if `U` is a preferred
assignment of a preopen set `A`, then `idealTopology (idealOfFrontierAssignment U A)` and `t` have
the same semiregularization `deltaTopology`. -/
theorem deltaTopology_idealTopology_frontier_preferred_eq_of_isPreopen
    {X : Type*} [t : TopologicalSpace X] {A : Set X} {U : X → Set X}
    (hU : IsPreferredAssignment A U) (hA : @IsPreopen X t A) :
    @deltaTopology X (@idealTopology X t (idealOfFrontierAssignment U A)) =
      @deltaTopology X t :=
  deltaTopology_idealTopology_eq_of_isCodenseIdeal
    ((isCodenseIdeal_frontier_preferred_iff_isPreopen hU).mpr hA)

private lemma connectedSpace_of_le {X : Type*} {t₁ t₂ : TopologicalSpace X}
    (hle : t₁ ≤ t₂) (hcon : @ConnectedSpace X t₁) :
    @ConnectedSpace X t₂ := by
  let _ : TopologicalSpace X := t₂
  have hne : Nonempty X := @ConnectedSpace.toNonempty X t₁ hcon
  refine connectedSpace_iff_clopen.mpr ⟨hne, fun U hU ↦ ?_⟩
  have hU₁_closed : @IsClosed X t₁ U :=
    (@isOpen_compl_iff X U t₁).mp (hle _ ((@isOpen_compl_iff X U t₂).mpr hU.1))
  have hU₁ : @IsClopen X t₁ U := ⟨hU₁_closed, hle _ hU.2⟩
  exact (@isClopen_iff X t₁ (@ConnectedSpace.toPreconnectedSpace X t₁ hcon) U).mp hU₁

private lemma connectedSpace_idealTopology_principal_interior_closure_sdiff
    {X : Type*} [t : TopologicalSpace X] (hcon : @ConnectedSpace X t)
    {A : Set X} (hA : @IsPreopen X t A) :
    @ConnectedSpace X
      (@idealTopology X t (Order.Ideal.principal (@interior X t (@closure X t A) \ A))) := by
  let S : Set X := @interior X t (@closure X t A) \ A
  let Imax : Order.Ideal (Set X) := Order.Ideal.principal S
  have hcomp : IsIdealCompatible t Imax := isIdealCompatible_principal t S
  have hne : Nonempty X := @ConnectedSpace.toNonempty X t hcon
  let _ : TopologicalSpace X := @idealTopology X t Imax
  refine connectedSpace_iff_clopen.mpr ⟨hne, fun B hB ↦ ?_⟩
  obtain ⟨V₁, K₁, hV₁o, hK₁I, hBeq⟩ := hcomp.isOpen_idealTopology_iff_exists_sdiff.mp hB.isOpen
  obtain ⟨V₂, K₂, hV₂o, hK₂I, hBceq⟩ :=
    hcomp.isOpen_idealTopology_iff_exists_sdiff.mp hB.isClosed.isOpen_compl
  let I₁ : Set X := V₁ ∩ K₁
  let I₂ : Set X := V₂ ∩ K₂
  have hI₁_sub_S : I₁ ⊆ S := Set.inter_subset_right.trans (Order.Ideal.mem_principal.mp hK₁I)
  have hI₂_sub_S : I₂ ⊆ S := Set.inter_subset_right.trans (Order.Ideal.mem_principal.mp hK₂I)
  have hBeq' : B = V₁ \ I₁ := by
    rw [hBeq]
    ext x
    simp only [I₁, Set.mem_sdiff, Set.mem_inter_iff, not_and]
    tauto
  have hBceq' : Bᶜ = V₂ \ I₂ := by
    rw [hBceq]
    ext x
    simp only [I₂, Set.mem_sdiff, Set.mem_inter_iff, not_and]
    tauto
  have hunion_eq : I₁ ∪ I₂ = V₁ ∩ V₂ := by
    ext x
    constructor
    · rintro (hx₁ | hx₂)
      · refine ⟨hx₁.1, ?_⟩
        have hxNotB : x ∉ B := by
          rw [hBeq']
          exact fun h ↦ h.2 hx₁
        have hxBc : x ∈ Bᶜ := hxNotB
        rw [hBceq'] at hxBc
        exact hxBc.1
      · refine ⟨?_, hx₂.1⟩
        have hxNotBc : x ∉ Bᶜ := by
          rw [hBceq']
          exact fun h ↦ h.2 hx₂
        have hxB : x ∈ B := not_not.mp hxNotBc
        rw [hBeq'] at hxB
        exact hxB.1
    · rintro ⟨hxV₁, hxV₂⟩
      by_cases hxB : x ∈ B
      · rw [hBeq'] at hxB
        have hxNotBc : x ∉ Bᶜ := not_not.mpr (by rw [hBeq']; exact hxB)
        rw [hBceq'] at hxNotBc
        simp only [Set.mem_sdiff, not_and, not_not] at hxNotBc
        exact Or.inr (hxNotBc hxV₂)
      · have hxBc : x ∈ Bᶜ := hxB
        rw [hBceq'] at hxBc
        rw [hBeq'] at hxB
        simp only [Set.mem_sdiff, not_and, not_not] at hxB
        exact Or.inl (hxB hxV₁)
  have hunion_open : @IsOpen X t (I₁ ∪ I₂) := by
    rw [hunion_eq]
    exact @IsOpen.inter X t V₁ V₂ hV₁o hV₂o
  have hunion_empty : I₁ ∪ I₂ = ∅ := by
    have hsub : I₁ ∪ I₂ ⊆ @interior X t S :=
      @interior_maximal X t _ _ (Set.union_subset hI₁_sub_S hI₂_sub_S) hunion_open
    rwa [@IsPreopen.interior_sdiff_eq_empty X t A hA, Set.subset_empty_iff] at hsub
  have hI₁_empty : I₁ = ∅ := Set.subset_empty_iff.mp (Set.subset_union_left.trans hunion_empty.le)
  have hI₂_empty : I₂ = ∅ := Set.subset_empty_iff.mp (Set.subset_union_right.trans hunion_empty.le)
  have hB_t_open : @IsOpen X t B := by
    rw [hBeq', hI₁_empty, Set.sdiff_empty]
    exact hV₁o
  have hBc_t_open : @IsOpen X t Bᶜ := by
    rw [hBceq', hI₂_empty, Set.sdiff_empty]
    exact hV₂o
  exact (@isClopen_iff X t (@ConnectedSpace.toPreconnectedSpace X t hcon) B).mp
    ⟨(@isOpen_compl_iff X B t).mp hBc_t_open, hB_t_open⟩

/-- **Connectivity equivalence for preferred full assignment**: if `t` is connected and `U` is a
preferred assignment of `A`, then `idealTopology (idealOfAssignment U A)` is connected if and
only if `A` is preopen in `t`. -/
theorem connectedSpace_idealTopology_preferred_iff_isPreopen
    {X : Type*} [t : TopologicalSpace X] (hcon : @ConnectedSpace X t)
    {A : Set X} {U : X → Set X} (hU : IsPreferredAssignment A U) :
    @ConnectedSpace X (@idealTopology X t (idealOfAssignment U A)) ↔ @IsPreopen X t A := by
  refine ⟨fun hconStar ↦ ?_, fun hA ↦ ?_⟩
  · by_contra hNotPreopen
    exact not_connectedSpace_idealTopology_idealOfAssignment_of_not_isPreopen hNotPreopen
      (fun x _ ↦ hU.isOpen_and_mem x) hconStar
  · have hle : idealOfAssignment U A ≤
        Order.Ideal.principal (@interior X t (@closure X t A) \ A) := by
      intro K hK
      rw [mem_idealOfAssignment_iff] at hK
      rw [Order.Ideal.mem_principal]
      obtain ⟨F, hFA, hKF⟩ := hK
      refine hKF.trans ?_
      intro y hy
      obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp hy
      exact ⟨hU.subset_interior_closure_of_isPreopen hA (hFA hxF) hyx.1, hyx.2⟩
    exact connectedSpace_of_le (@idealTopology_antitone X t _ _ hle)
      (connectedSpace_idealTopology_principal_interior_closure_sdiff hcon hA)

/-- **Connectivity equivalence for preferred frontier assignment**: if `t` is connected and `U`
is a preferred assignment of `A`, then `idealTopology (idealOfFrontierAssignment U A)` is
connected if and only if `A` is preopen in `t`. -/
theorem connectedSpace_idealTopology_frontier_preferred_iff_isPreopen
    {X : Type*} [t : TopologicalSpace X] (hcon : @ConnectedSpace X t)
    {A : Set X} {U : X → Set X} (hU : IsPreferredAssignment A U) :
    @ConnectedSpace X (@idealTopology X t (idealOfFrontierAssignment U A)) ↔ @IsPreopen X t A := by
  refine ⟨fun hconStar ↦ ?_, fun hA ↦ ?_⟩
  · by_contra hNotPreopen
    exact not_connectedSpace_idealTopology_of_not_isPreopen hNotPreopen
      (fun x _ ↦ hU.isOpen_and_mem x) hconStar
  · have hle : idealOfFrontierAssignment U A ≤ idealOfAssignment U A :=
      idealOfFrontierAssignment_le U A
    exact connectedSpace_of_le (@idealTopology_antitone X t _ _ hle)
      ((connectedSpace_idealTopology_preferred_iff_isPreopen hcon hU).mpr hA)

end PreopenCodenseAndConnectivity

end Papers.arxiv_2312_03197
