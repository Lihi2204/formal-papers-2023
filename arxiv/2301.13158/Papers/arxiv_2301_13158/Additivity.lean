module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boaz Tsaban, "Selection principles and
   proofs from the Book", arXiv:2301.13158, https://arxiv.org/abs/2301.13158v1, DOI:
   https://doi.org/10.4153/S0008439523000905. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13158.SlalomAdditivity
public import PaperLib.Topology.SelectionPrinciples.GammaSets

import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Sqrt
import Mathlib.Logic.Encodable.Basic

/-!
# Additivity of Rothberger's Property, Corollary 5.5, and $\mathsf{U}_n(\Gamma, \Gamma)$

Second half of Section 5 (`\label{sec:add}`, *The additivity of Rothberger's property*) of Boaz
Tsaban, *"Selection principles and proofs from the Book"* (`arXiv:2301.13158`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `isRothbergerSpace_iUnion_of_lt_addNull`,
  `addNull_le_subspaceAdditivity_isRothbergerSpace`,
  `addNull_le_lindelofPropertyAdditivity_isRothbergerSpace`: Carlson's Theorem 5.1 and
  Corollary 5.5(1) ($\mathrm{add}(\mathcal{N}) \le
  \mathrm{add}(\mathsf{S}_1(\mathcal{O}, \mathcal{O}))$ for Lindelöf spaces, derived from
  Theorem 5.4 and witnessed unconditionally by $\mathbb{R}$).
- `hasSingleSelection_gamma_proper_iUnion_of_lt_addNull`,
  `hasSingleSelection_gamma_openCovers_iUnion_of_lt_addNull`,
  `addNull_le_subspaceAdditivity_hasSingleSelection_gamma`,
  `addNull_le_propertyAdditivity_hasSingleSelection_gamma`: Corollary 5.5(2)
  ($\mathrm{add}(\mathcal{N}) \le \mathrm{add}(\mathsf{S}_1(\Gamma, \mathcal{O}))$, derived from
  Theorem 5.4 and witnessed unconditionally by $\mathbb{N}^{\mathbb{N}}$).
- `HasUnionCardLeNatGammaSelection`, `HasUnionCardLeSqNatGammaSelection`,
  `hasUnionCardLeNatGammaSelection_iff_hasUnionCardLeSqNatGammaSelection`,
  `hasUnionCardLeNatGammaSelection_iUnion_of_lt_addNull`,
  `addNull_le_subspaceAdditivity_hasUnionCardLeNatGammaSelection`,
  `addNull_le_propertyAdditivity_hasUnionCardLeNatGammaSelection`: property
  $\mathsf{U}_n(\Gamma, \Gamma)$ (with 1-indexed bounds $n + 1$ and $(n + 1)^2$) and Theorem 5.6
  ($\mathrm{add}(\mathcal{N}) \le \mathrm{add}(\mathsf{U}_n(\Gamma, \Gamma))$, witnessed
  unconditionally by $\mathbb{N}^{\mathbb{N}}$).
- `hasSingleSelection_gamma_nat`, `hasUnionCardLeNatGammaSelection_nat`,
  `not_isRothbergerSpace_real`, `not_hasSingleSelection_gamma_baire`,
  `not_hasUnionCardLeNatGammaSelection_baire`: non-degenerate positive and negative witnesses.
-/

public section

namespace Papers.arxiv_2301_13158

universe u

open Filter Set
open scoped Cardinal Topology

/-! ### Theorem 5.1 (`Carlson`) and Corollary 5.5 -/

section CarlsonAndCorollaries

private lemma gammaCover_infinite {X : Type*} {𝒰 : Set (Set X)} (h : Topology.IsGammaCover 𝒰) :
    𝒰.Infinite :=
  (Topology.isGammaCover_iff.mp h).2.1

private lemma gammaCover_not_mem_univ {X : Type*} {𝒰 : Set (Set X)} (h : Topology.IsGammaCover 𝒰) :
    univ ∉ 𝒰 :=
  (Topology.isProperCover_iff.mp (Topology.isGammaCover_iff.mp h).1).2

private lemma gammaCover_finite_miss {X : Type*} {𝒰 : Set (Set X)} (h : Topology.IsGammaCover 𝒰)
    (x : X) : {U ∈ 𝒰 | x ∉ U}.Finite :=
  (Topology.isGammaCover_iff.mp h).2.2 x

private lemma gammaCover_isUnrestrictedOmega {X : Type*} {𝒰 : Set (Set X)}
    (h : Topology.IsGammaCover 𝒰) : Topology.IsUnrestrictedOmegaCover 𝒰 :=
  (Topology.isGammaCover_iff_isUnrestrictedGammaCover.mp h).1.isUnrestrictedOmegaCover

private lemma gammaCover_trace_of_forall_not_subset {X : Type*} [TopologicalSpace X]
    {B : Set X} {𝒱 : Set (Set X)} (h𝒱_open : ∀ O ∈ 𝒱, IsOpen O)
    (h𝒱_gam : Topology.IsGammaCover 𝒱) (hnot : ∀ O ∈ 𝒱, ¬ B ⊆ O) :
    {W : Set B | ∃ O ∈ 𝒱, (Subtype.val : B → X) ⁻¹' O = W} ∈ Topology.gammaOpenCovers B := by
  classical
  let 𝒲 : Set (Set B) := {W : Set B | ∃ O ∈ 𝒱, (Subtype.val : B → X) ⁻¹' O = W}
  have huniv : (univ : Set B) ∉ 𝒲 := by
    rintro ⟨O, hO, hEq⟩
    apply hnot O hO
    intro x hx
    have : (⟨x, hx⟩ : B) ∈ (Subtype.val : B → X) ⁻¹' O := hEq.symm ▸ mem_univ _
    exact this
  have hfin_miss : ∀ y : B, {W ∈ 𝒲 | y ∉ W}.Finite := fun y ↦ by
    refine ((gammaCover_finite_miss h𝒱_gam y.1).image
      (fun O : Set X ↦ (Subtype.val : B → X) ⁻¹' O)).subset ?_
    rintro _ ⟨⟨O, hO, rfl⟩, hyO⟩
    exact ⟨O, ⟨hO, hyO⟩, rfl⟩
  have h𝒲inf : 𝒲.Infinite := by
    by_contra h𝒲fin
    rw [Set.not_infinite] at h𝒲fin
    choose y hy using fun W : 𝒲 ↦ show ∃ y : B, y ∉ W.1 by
      by_contra hall; push Not at hall
      exact huniv (eq_univ_iff_forall.mpr hall ▸ W.2)
    let F : Finset B :=
      h𝒲fin.toFinset.attach.image fun W ↦ y ⟨W.1, h𝒲fin.mem_toFinset.mp W.2⟩
    obtain ⟨O, hO, hFO⟩ :=
      (Topology.isUnrestrictedOmegaCover_iff.mp (gammaCover_isUnrestrictedOmega h𝒱_gam))
        (F.image Subtype.val)
    have hmemW : (Subtype.val : B → X) ⁻¹' O ∈ 𝒲 := ⟨O, hO, rfl⟩
    have hyF : y ⟨(Subtype.val : B → X) ⁻¹' O, hmemW⟩ ∈ F :=
      Finset.mem_image.mpr ⟨⟨_, h𝒲fin.mem_toFinset.mpr hmemW⟩, Finset.mem_attach _ _, rfl⟩
    exact hy ⟨_, hmemW⟩ (hFO (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, hyF, rfl⟩)))
  refine Topology.mem_gammaOpenCovers_iff.mpr ⟨?_,
    Topology.isGammaCover_iff_isUnrestrictedGammaCover.mpr
      ⟨Topology.isUnrestrictedGammaCover_iff.mpr ⟨h𝒲inf, hfin_miss⟩, huniv⟩⟩
  rintro _ ⟨O, hO, rfl⟩
  exact (h𝒱_open O hO).preimage continuous_subtype_val

/-- A topological space $X$ is a Rothberger space if and only if
$\mathsf{S}_1(\mathcal{O}_{\mathrm{all}}(X), \mathcal{O}_{\mathrm{all}}(X))$ holds. -/
theorem isRothbergerSpace_iff_hasSingleSelection_openCovers (X : Type*) [TopologicalSpace X] :
    Topology.IsRothbergerSpace X ↔ Topology.HasSingleSelection (openCovers X) (openCovers X) := by
  rw [Topology.hasSingleSelection_iff]
  refine ⟨fun h U hU ↦ ?_, fun h U hU ↦ ?_⟩
  · obtain ⟨u, hu_mem, hu_cov⟩ := h U fun n ↦ mem_openCovers_iff.mp (hU n)
    refine ⟨u, hu_mem, mem_openCovers_iff.mpr ⟨?_, by rwa [sUnion_range]⟩⟩
    rintro _ ⟨n, rfl⟩
    exact (mem_openCovers_iff.mp (hU n)).1 (u n) (hu_mem n)
  · obtain ⟨u, hu_mem, hu_cov⟩ := h U fun n ↦ mem_openCovers_iff.mpr (hU n)
    exact ⟨u, hu_mem, by rw [← sUnion_range]; exact (mem_openCovers_iff.mp hu_cov).2⟩

/-- **Theorem 5.1 (`Carlson`) & Corollary 5.5(1)**: if a nonempty Lindelöf
space $X$ is a union of strictly fewer than $\mathrm{add}(\mathcal{N})$ Rothberger subspaces,
then $X$ is a Rothberger space. -/
theorem isRothbergerSpace_iUnion_of_lt_addNull {X : Type u} [TopologicalSpace X] [LindelofSpace X]
    [Nonempty X] {ι : Type u} (hι : Cardinal.lift.{0} #ι < Cardinal.lift.{u} addNull)
    (A : ι → Set X) (hAcov : (⋃ i, A i) = univ)
    (hARoth : ∀ i : ι, Topology.IsRothbergerSpace (A i)) :
    Topology.IsRothbergerSpace X := by
  let 𝒜 : ∀ (Y : Type u) [TopologicalSpace Y], Set (Set (Set Y)) :=
    fun Y _ ↦ Topology.countableSubfamilies (openCovers Y)
  have h𝒜_open : ∀ 𝒰 ∈ 𝒜 X, (∀ U ∈ 𝒰, IsOpen U) ∧ 𝒰.Nonempty := fun 𝒰 h𝒰 ↦ by
    have hcov := mem_openCovers_iff.mp (Topology.mem_countableSubfamilies_iff.mp h𝒰).1
    refine ⟨hcov.1, ?_⟩
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨U, hU, _⟩ := mem_sUnion.mp (hcov.2.symm ▸ mem_univ x₀)
    exact ⟨U, hU⟩
  have h𝒜_ref : ∀ 𝒰 ∈ 𝒜 X, ∀ 𝒱 ∈ 𝒜 X, ∃ 𝒲 ∈ 𝒜 X,
      Topology.IsRefinement 𝒲 𝒰 ∧ Topology.IsRefinement 𝒲 𝒱 := by
    intro 𝒰 h𝒰 𝒱 h𝒱
    have h𝒰' := Topology.mem_countableSubfamilies_iff.mp h𝒰
    have h𝒱' := Topology.mem_countableSubfamilies_iff.mp h𝒱
    refine ⟨image2 (· ∩ ·) 𝒰 𝒱, Topology.mem_countableSubfamilies_iff.mpr
      ⟨mem_openCovers_iff.mpr ⟨?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩,
        h𝒰'.2.image2 h𝒱'.2 _⟩,
      Topology.isRefinement_iff.mpr fun _ ⟨U, hU, _, _, hEq⟩ ↦ ⟨U, hU, hEq ▸ inter_subset_left⟩,
      Topology.isRefinement_iff.mpr fun _ ⟨_, _, V, hV, hEq⟩ ↦ ⟨V, hV, hEq ▸ inter_subset_right⟩⟩
    · rintro _ ⟨U, hU, V, hV, rfl⟩
      exact ((mem_openCovers_iff.mp h𝒰'.1).1 U hU).inter ((mem_openCovers_iff.mp h𝒱'.1).1 V hV)
    · obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp ((mem_openCovers_iff.mp h𝒰'.1).2.symm ▸ mem_univ x)
      obtain ⟨V, hV, hxV⟩ := mem_sUnion.mp ((mem_openCovers_iff.mp h𝒱'.1).2.symm ▸ mem_univ x)
      exact mem_sUnion.mpr ⟨U ∩ V, ⟨U, hU, V, hV, rfl⟩, hxU, hxV⟩
  have h𝒜_trace : ∀ (B : Set X) (𝒰 : Set (Set X)), 𝒰 ∈ 𝒜 X →
      {W : Set B | ∃ O ∈ 𝒰, (Subtype.val : B → X) ⁻¹' O = W} ∈ 𝒜 B ∨ ∃ O ∈ 𝒰, B ⊆ O := by
    intro B 𝒰 h𝒰
    left
    have h𝒰' := Topology.mem_countableSubfamilies_iff.mp h𝒰
    have hcov := mem_openCovers_iff.mp h𝒰'.1
    refine Topology.mem_countableSubfamilies_iff.mpr ⟨mem_openCovers_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨O, hO, rfl⟩
      exact (hcov.1 O hO).preimage continuous_subtype_val
    · refine eq_univ_iff_forall.mpr fun y ↦ ?_
      obtain ⟨O, hO, hyO⟩ := mem_sUnion.mp (hcov.2.symm ▸ mem_univ y.1)
      exact mem_sUnion.mpr ⟨(Subtype.val : B → X) ⁻¹' O, ⟨O, hO, rfl⟩, hyO⟩
    · simpa [Set.image] using h𝒰'.2.image (fun O : Set X ↦ (Subtype.val : B → X) ⁻¹' O)
  have hcntSel := Topology.hasSingleSelection_iff.mp
    (hasSingleSelection_coverType_of_iUnion_lt_addNull 𝒜 h𝒜_open
      (fun 𝒰 h𝒰 ↦ (Topology.mem_countableSubfamilies_iff.mp h𝒰).2) h𝒜_ref h𝒜_trace hι A hAcov
      fun i ↦ ((isRothbergerSpace_iff_hasSingleSelection_openCovers (A i)).mp (hARoth i)).mono
        (Topology.countableSubfamilies_subset _) Subset.rfl)
  rw [isRothbergerSpace_iff_hasSingleSelection_openCovers, Topology.hasSingleSelection_iff]
  intro 𝒰 h𝒰
  choose t ht_cnt ht_cov using fun n : ℕ ↦
    (isLindelof_iff_countable_subcover.mp isLindelof_univ) (fun U : 𝒰 n ↦ U.1)
      (fun U ↦ (mem_openCovers_iff.mp (h𝒰 n)).1 U.1 U.2) fun x _ ↦ by
        obtain ⟨U, hU𝒰, hxU⟩ := mem_sUnion.mp ((mem_openCovers_iff.mp (h𝒰 n)).2.symm ▸ mem_univ x)
        exact mem_iUnion.mpr ⟨⟨U, hU𝒰⟩, hxU⟩
  let 𝒱 : ℕ → Set (Set X) := fun n ↦ Subtype.val '' (t n)
  have h𝒱_sub : ∀ n, 𝒱 n ⊆ 𝒰 n := by rintro n _ ⟨U, _, rfl⟩; exact U.2
  have h𝒱_mem : ∀ n, 𝒱 n ∈ 𝒜 X := fun n ↦ Topology.mem_countableSubfamilies_iff.mpr
    ⟨mem_openCovers_iff.mpr ⟨fun V hV ↦ (mem_openCovers_iff.mp (h𝒰 n)).1 V (h𝒱_sub n hV),
      eq_univ_iff_forall.mpr fun x ↦ by
        obtain ⟨U, hUt, hxU⟩ := mem_iUnion₂.mp (ht_cov n (mem_univ x))
        exact mem_sUnion.mpr ⟨U.1, ⟨U, hUt, rfl⟩, hxU⟩⟩,
      (ht_cnt n).image _⟩
  obtain ⟨u, hu_mem, hu_cov⟩ := hcntSel 𝒱 h𝒱_mem
  exact ⟨u, fun n ↦ h𝒱_sub n (hu_mem n), hu_cov⟩

/-- Cardinal form of **Theorem 5.1 (`Carlson`)**: for every nonempty
Lindelöf space $X$ that is not Rothberger,
$\mathrm{add}(\mathcal{N}) \le \mathrm{add}_{\mathrm{sub}}(\mathsf{S}_1(\mathcal{O},
\mathcal{O}); X)$. -/
theorem addNull_le_subspaceAdditivity_isRothbergerSpace {X : Type u} [TopologicalSpace X]
    [LindelofSpace X] [Nonempty X] (hnotRoth : ¬ Topology.IsRothbergerSpace X) :
    Cardinal.lift.{u} addNull ≤
      Cardinal.lift.{0} (subspaceAdditivity (fun {Y} _ ↦ Topology.IsRothbergerSpace Y) X) :=
  le_subspaceAdditivity_of_iUnion hnotRoth
    (fun x ↦ @Topology.IsRothbergerSpace.of_countable ({x} : Set X) _ inferInstance ⟨⟨x, rfl⟩⟩)
    (fun _ A hι hcov hA ↦ isRothbergerSpace_iUnion_of_lt_addNull hι A hcov hA)

private lemma gamma_trace_mem_or_exists_superset {X : Type*} [TopologicalSpace X]
    (B : Set X) {𝒰 : Set (Set X)}
    (h𝒰 : 𝒰 ∈ Topology.countableSubfamilies (Topology.gammaOpenCovers X)) :
    {W : Set B | ∃ O ∈ 𝒰, (Subtype.val : B → X) ⁻¹' O = W} ∈
      Topology.countableSubfamilies (Topology.gammaOpenCovers B) ∨ ∃ O ∈ 𝒰, B ⊆ O := by
  by_cases hsup : ∃ O ∈ 𝒰, B ⊆ O
  · exact Or.inr hsup
  · left
    obtain ⟨h𝒰_gam, h𝒰_cnt⟩ := Topology.mem_countableSubfamilies_iff.mp h𝒰
    obtain ⟨h𝒰_open, h𝒰_cover⟩ := Topology.mem_gammaOpenCovers_iff.mp h𝒰_gam
    refine Topology.mem_countableSubfamilies_iff.mpr
      ⟨gammaCover_trace_of_forall_not_subset h𝒰_open h𝒰_cover fun O hO ↦
        fun hBO ↦ hsup ⟨O, hO, hBO⟩, ?_⟩
    simpa [Set.image] using h𝒰_cnt.image (fun O : Set X ↦ (Subtype.val : B → X) ⁻¹' O)

/-- **Corollary 5.5(2)** (proper open cover target): if $X = \bigcup_{i \in \iota} A_i$ with
$|\iota| < \mathrm{add}(\mathcal{N})$ and each subspace $A_i$ satisfies
$\mathsf{S}_1(\Gamma(A_i), \mathcal{O}_{\mathrm{all}}(A_i))$, then
$\mathsf{S}_1(\Gamma(X), \mathcal{O}(X))$ holds. -/
theorem hasSingleSelection_gamma_proper_iUnion_of_lt_addNull {X : Type u} [TopologicalSpace X]
    {ι : Type u} (hι : Cardinal.lift.{0} #ι < Cardinal.lift.{u} addNull)
    (A : ι → Set X) (hAcov : (⋃ i, A i) = univ)
    (hA : ∀ i : ι,
      Topology.HasSingleSelection (Topology.gammaOpenCovers (A i)) (openCovers (A i))) :
    Topology.HasSingleSelection (Topology.gammaOpenCovers X) (Topology.properOpenCovers X) := by
  let 𝒜 : ∀ (Y : Type u) [TopologicalSpace Y], Set (Set (Set Y)) :=
    fun Y _ ↦ Topology.countableSubfamilies (Topology.gammaOpenCovers Y)
  have h𝒜_open : ∀ 𝒰 ∈ 𝒜 X, (∀ U ∈ 𝒰, IsOpen U) ∧ 𝒰.Nonempty := fun 𝒰 h𝒰 ↦ by
    have hgam := Topology.mem_gammaOpenCovers_iff.mp (Topology.mem_countableSubfamilies_iff.mp h𝒰).1
    exact ⟨hgam.1, (gammaCover_infinite hgam.2).nonempty⟩
  have h𝒜_ref : ∀ 𝒰 ∈ 𝒜 X, ∀ 𝒱 ∈ 𝒜 X, ∃ 𝒲 ∈ 𝒜 X,
      Topology.IsRefinement 𝒲 𝒰 ∧ Topology.IsRefinement 𝒲 𝒱 := by
    intro 𝒰 h𝒰 𝒱 h𝒱
    have h𝒰' := (Topology.mem_countableSubfamilies_iff.mp h𝒰).1
    have h𝒱' := (Topology.mem_countableSubfamilies_iff.mp h𝒱).1
    dsimp only [𝒜]
    rw [Topology.gammaOpenCovers_def] at h𝒰' h𝒱' ⊢
    exact Topology.exists_common_refinement_countable_gammaCoversIn
      (fun _ hU _ hV ↦ (Set.mem_ofPred_eq.mp hU).inter (Set.mem_ofPred_eq.mp hV)) h𝒰' h𝒱'
  have hcntSel := Topology.hasSingleSelection_iff.mp
    (hasSingleSelection_coverType_of_iUnion_lt_addNull 𝒜 h𝒜_open
      (fun 𝒰 h𝒰 ↦ (Topology.mem_countableSubfamilies_iff.mp h𝒰).2) h𝒜_ref
      gamma_trace_mem_or_exists_superset hι A hAcov
      fun i ↦ (hA i).mono (Topology.countableSubfamilies_subset _) Subset.rfl)
  rw [Topology.hasSingleSelection_iff]
  intro U hU
  choose V hV_sub hV_cnt hV_gam using fun n ↦
    (Topology.mem_gammaOpenCovers_iff.mp (hU n)).2.exists_countable_subset
  have hV_mem : ∀ n, V n ∈ 𝒜 X := fun n ↦ Topology.mem_countableSubfamilies_iff.mpr
    ⟨Topology.mem_gammaOpenCovers_iff.mpr
      ⟨fun W hW ↦ (Topology.mem_gammaOpenCovers_iff.mp (hU n)).1 W (hV_sub n hW), hV_gam n⟩,
      hV_cnt n⟩
  obtain ⟨u, hu_mem, hu_cov⟩ := hcntSel V hV_mem
  refine ⟨u, fun n ↦ hV_sub n (hu_mem n), Topology.mem_properOpenCovers_iff.mpr
    ⟨(mem_openCovers_iff.mp hu_cov).1, Topology.isProperCover_iff.mpr
      ⟨(mem_openCovers_iff.mp hu_cov).2, ?_⟩⟩⟩
  rintro ⟨n, hn⟩
  exact gammaCover_not_mem_univ (Topology.mem_gammaOpenCovers_iff.mp (hU n)).2
    (hn ▸ hV_sub n (hu_mem n))

/-- **Corollary 5.5(2)** (unrestricted open cover target): if $X = \bigcup_{i \in \iota} A_i$ with
$|\iota| < \mathrm{add}(\mathcal{N})$ and each subspace $A_i$ satisfies
$\mathsf{S}_1(\Gamma(A_i), \mathcal{O}_{\mathrm{all}}(A_i))$, then
$\mathsf{S}_1(\Gamma(X), \mathcal{O}_{\mathrm{all}}(X))$ holds. -/
theorem hasSingleSelection_gamma_openCovers_iUnion_of_lt_addNull {X : Type u} [TopologicalSpace X]
    {ι : Type u} (hι : Cardinal.lift.{0} #ι < Cardinal.lift.{u} addNull)
    (A : ι → Set X) (hAcov : (⋃ i, A i) = univ)
    (hA : ∀ i : ι,
      Topology.HasSingleSelection (Topology.gammaOpenCovers (A i)) (openCovers (A i))) :
    Topology.HasSingleSelection (Topology.gammaOpenCovers X) (openCovers X) :=
  (hasSingleSelection_gamma_proper_iUnion_of_lt_addNull hι A hAcov hA).mono
    Subset.rfl (properOpenCovers_subset_openCovers X)

/-- Every countable topological space satisfies $\mathsf{S}_1(\Gamma(Y), \Gamma(Y))$. -/
theorem hasSingleSelection_gammaOpenCovers_of_countable (Y : Type*) [TopologicalSpace Y]
    [Countable Y] :
    Topology.HasSingleSelection (Topology.gammaOpenCovers Y) (Topology.gammaOpenCovers Y) := by
  classical
  rw [Topology.hasSingleSelection_iff]
  intro U hU
  by_cases hne : Nonempty Y
  · obtain ⟨e, he⟩ := exists_surjective_nat Y
    let B : ℕ → Finset Y := fun n ↦ (Finset.range (n + 1)).image e
    have hsel : ∀ n : ℕ, ∃ S ∈ U n, (B n : Set Y) ⊆ S := fun n ↦
      (Topology.isOmegaCover_iff.mp
        (Topology.mem_gammaOpenCovers_iff.mp (hU n)).2.isOmegaCover).2 (B n)
    choose u hu_mem hu_sub using hsel
    refine ⟨u, hu_mem, Topology.mem_gammaOpenCovers_iff.mpr ⟨?_,
      Topology.isGammaCover_range_of_eventually_mem ?_ ?_⟩⟩
    · rintro _ ⟨n, rfl⟩
      exact (Topology.mem_gammaOpenCovers_iff.mp (hU n)).1 (u n) (hu_mem n)
    · intro n huniv
      exact gammaCover_not_mem_univ (Topology.mem_gammaOpenCovers_iff.mp (hU n)).2
        (huniv ▸ hu_mem n)
    · intro y
      obtain ⟨k, rfl⟩ := he y
      refine eventually_atTop.mpr ⟨k, fun n hn ↦ hu_sub n ?_⟩
      exact Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩)
  · obtain ⟨S, hS⟩ := (gammaCover_infinite (Topology.mem_gammaOpenCovers_iff.mp (hU 0)).2).nonempty
    have hSuniv : S = univ := eq_univ_iff_forall.mpr fun y ↦ False.elim (hne ⟨y⟩)
    exact absurd (hSuniv ▸ hS)
      (gammaCover_not_mem_univ (Topology.mem_gammaOpenCovers_iff.mp (hU 0)).2)

private lemma hasSingleSelection_gamma_proper_of_countable (Y : Type*) [TopologicalSpace Y]
    [Countable Y] :
    Topology.HasSingleSelection (Topology.gammaOpenCovers Y) (Topology.properOpenCovers Y) :=
  (hasSingleSelection_gammaOpenCovers_of_countable Y).mono Subset.rfl
    ((Topology.gammaOpenCovers_subset_omegaOpenCovers Y).trans
      ((Topology.omegaOpenCovers_subset_largeOpenCovers Y).trans
        (Topology.largeOpenCovers_subset_properOpenCovers Y)))

/-- Cardinal form of **Corollary 5.5(2)**: for every space $X$ failing
$\mathsf{S}_1(\Gamma(X), \mathcal{O}(X))$,
$\mathrm{add}(\mathcal{N}) \le \mathrm{add}_{\mathrm{sub}}(\mathsf{S}_1(\Gamma,
\mathcal{O}); X)$. -/
theorem addNull_le_subspaceAdditivity_hasSingleSelection_gamma {X : Type u} [TopologicalSpace X]
    (hnot : ¬ Topology.HasSingleSelection (Topology.gammaOpenCovers X)
      (Topology.properOpenCovers X)) :
    Cardinal.lift.{u} addNull ≤
      Cardinal.lift.{0} (subspaceAdditivity (fun {Y} _ ↦
        Topology.HasSingleSelection (Topology.gammaOpenCovers Y)
          (Topology.properOpenCovers Y)) X) :=
  le_subspaceAdditivity_of_iUnion hnot
    (fun x ↦ hasSingleSelection_gamma_proper_of_countable ({x} : Set X))
    (fun _ A hι hcov hA ↦ hasSingleSelection_gamma_proper_iUnion_of_lt_addNull hι A hcov fun i ↦
      (hA i).mono Subset.rfl (properOpenCovers_subset_openCovers (A i)))

end CarlsonAndCorollaries

/-! ### Property $\mathsf{U}_n(\Gamma, \Gamma)$ and Theorem 5.6 -/

section UnionBoundedGamma

/-- Selection principle $\mathsf{U}_n(\Gamma, \Gamma)$: for every sequence
$(\mathcal{U}_n)_{n \in \mathbb{N}}$ of open $\gamma$-covers of $X$, there exist finite subsets
$\mathcal{F}_n \subseteq \mathcal{U}_n$ with $|\mathcal{F}_n| \le n + 1$ for all $n$ (matching
1-indexed $|\mathcal{F}_n| \le n$ for $n \ge 1$) such that every $x \in X$ belongs to
$\bigcup \mathcal{F}_n$ for all but finitely many $n$. -/
def HasUnionCardLeNatGammaSelection (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set (Set X), (∀ n, U n ∈ Topology.gammaOpenCovers X) →
    ∃ F : ℕ → Finset (Set X),
      (∀ n, (F n : Set (Set X)) ⊆ U n ∧ (F n).card ≤ n + 1) ∧
      ∀ x : X, ∀ᶠ n in atTop, x ∈ ⋃₀ (F n : Set (Set X))

/-- Definitional equality unfolding `HasUnionCardLeNatGammaSelection`. -/
theorem hasUnionCardLeNatGammaSelection_def (X : Type*) [TopologicalSpace X] :
    HasUnionCardLeNatGammaSelection X =
      (∀ U : ℕ → Set (Set X), (∀ n, U n ∈ Topology.gammaOpenCovers X) →
        ∃ F : ℕ → Finset (Set X),
          (∀ n, (F n : Set (Set X)) ⊆ U n ∧ (F n).card ≤ n + 1) ∧
          ∀ x : X, ∀ᶠ n in atTop, x ∈ ⋃₀ (F n : Set (Set X))) := by
  rfl

/-- Defining equivalence for `HasUnionCardLeNatGammaSelection`. -/
@[simp, grind =]
theorem hasUnionCardLeNatGammaSelection_iff {X : Type*} [TopologicalSpace X] :
    HasUnionCardLeNatGammaSelection X ↔
      ∀ U : ℕ → Set (Set X), (∀ n, U n ∈ Topology.gammaOpenCovers X) →
        ∃ F : ℕ → Finset (Set X),
          (∀ n, (F n : Set (Set X)) ⊆ U n ∧ (F n).card ≤ n + 1) ∧
          ∀ x : X, ∀ᶠ n in atTop, x ∈ ⋃₀ (F n : Set (Set X)) := by
  rfl

/-- Quadratic cardinality variant $\mathsf{U}_{n^2}(\Gamma, \Gamma)$, where the $n$-th selected
finite subfamily has size at most $(n + 1)^2$ (matching 1-indexed $n^2$ for $n \ge 1$). -/
def HasUnionCardLeSqNatGammaSelection (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : ℕ → Set (Set X), (∀ n, U n ∈ Topology.gammaOpenCovers X) →
    ∃ F : ℕ → Finset (Set X),
      (∀ n, (F n : Set (Set X)) ⊆ U n ∧ (F n).card ≤ (n + 1) ^ 2) ∧
      ∀ x : X, ∀ᶠ n in atTop, x ∈ ⋃₀ (F n : Set (Set X))

/-- Definitional equality unfolding `HasUnionCardLeSqNatGammaSelection`. -/
theorem hasUnionCardLeSqNatGammaSelection_def (X : Type*) [TopologicalSpace X] :
    HasUnionCardLeSqNatGammaSelection X =
      (∀ U : ℕ → Set (Set X), (∀ n, U n ∈ Topology.gammaOpenCovers X) →
        ∃ F : ℕ → Finset (Set X),
          (∀ n, (F n : Set (Set X)) ⊆ U n ∧ (F n).card ≤ (n + 1) ^ 2) ∧
          ∀ x : X, ∀ᶠ n in atTop, x ∈ ⋃₀ (F n : Set (Set X))) := by
  rfl

/-- Defining equivalence for `HasUnionCardLeSqNatGammaSelection`. -/
@[simp, grind =]
theorem hasUnionCardLeSqNatGammaSelection_iff {X : Type*} [TopologicalSpace X] :
    HasUnionCardLeSqNatGammaSelection X ↔
      ∀ U : ℕ → Set (Set X), (∀ n, U n ∈ Topology.gammaOpenCovers X) →
        ∃ F : ℕ → Finset (Set X),
          (∀ n, (F n : Set (Set X)) ⊆ U n ∧ (F n).card ≤ (n + 1) ^ 2) ∧
          ∀ x : X, ∀ᶠ n in atTop, x ∈ ⋃₀ (F n : Set (Set X)) := by
  rfl

/-- $\mathsf{S}_1(\Gamma(X), \Gamma(X))$ implies $\mathsf{U}_n(\Gamma, \Gamma)$. -/
theorem HasSingleSelection.hasUnionCardLeNatGammaSelection {X : Type*} [TopologicalSpace X]
    (h : Topology.HasSingleSelection (Topology.gammaOpenCovers X) (Topology.gammaOpenCovers X)) :
    HasUnionCardLeNatGammaSelection X := by
  rw [Topology.gammaOpenCovers_def,
    Topology.hasSingleSelection_gammaCoversIn_gamma_iff_eventually_mem
      (fun _ hU _ hV ↦ (Set.mem_ofPred_eq.mp hU).inter (Set.mem_ofPred_eq.mp hV))] at h
  rw [hasUnionCardLeNatGammaSelection_iff]
  intro U hU
  have hU' : ∀ n, U n ∈ Topology.gammaCoversIn {U : Set X | IsOpen U} := fun n ↦ by
    rw [← Topology.gammaOpenCovers_def]; exact hU n
  obtain ⟨u, hu_mem, hu_evt⟩ := h U hU'
  refine ⟨fun n ↦ {u n}, fun n ↦ ?_, fun x ↦ (hu_evt x).mono fun n hxn ↦ ?_⟩
  · simp [hu_mem n]
  · simp [hxn]

/-- $\mathsf{U}_n(\Gamma, \Gamma)$ implies $U_{\mathrm{fin}}(\Gamma(X), \Gamma(X))$. -/
theorem HasUnionCardLeNatGammaSelection.hasUnionFinSelection {X : Type*} [TopologicalSpace X]
    (h : HasUnionCardLeNatGammaSelection X) :
    Topology.HasUnionFinSelection (Topology.gammaOpenCovers X) (Topology.gammaOpenCovers X) := by
  rw [Topology.hasUnionFinSelection_iff]
  intro U hU
  obtain ⟨F, hF, hevt⟩ := (hasUnionCardLeNatGammaSelection_iff.mp h) U hU
  refine ⟨fun n ↦ (F n : Set (Set X)), fun n ↦ ⟨(hF n).1, (F n).finite_toSet⟩, ?_⟩
  by_cases huniv : ∃ n, ⋃₀ (F n : Set (Set X)) = univ
  · exact Or.inr huniv
  · push Not at huniv
    refine Or.inl (Topology.mem_gammaOpenCovers_iff.mpr ⟨?_,
      Topology.isGammaCover_range_of_eventually_mem huniv hevt⟩)
    rintro _ ⟨n, rfl⟩
    exact isOpen_sUnion fun W hW ↦ (Topology.mem_gammaOpenCovers_iff.mp (hU n)).1 W ((hF n).1 hW)

private lemma lift_finset_along_refinement {X : Type*} {𝒲 𝒰 : Set (Set X)}
    (href : Topology.IsRefinement 𝒲 𝒰) {G : Finset (Set X)} (hG : (G : Set (Set X)) ⊆ 𝒲) :
    ∃ F : Finset (Set X), (F : Set (Set X)) ⊆ 𝒰 ∧ F.card ≤ G.card ∧
      ⋃₀ (G : Set (Set X)) ⊆ ⋃₀ (F : Set (Set X)) := by
  classical
  choose f hfU hfSub using fun Z : G ↦ (Topology.isRefinement_iff.mp href) Z.1 (hG Z.2)
  refine ⟨G.attach.image f, ?_, (Finset.card_image_le).trans (by simp), fun x hx ↦ ?_⟩
  · intro W hW
    obtain ⟨Z, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hW)
    exact hfU Z
  · obtain ⟨Z, hZG, hxZ⟩ := mem_sUnion.mp hx
    refine mem_sUnion.mpr ⟨f ⟨Z, hZG⟩, Finset.mem_coe.mpr ?_, hfSub ⟨Z, hZG⟩ hxZ⟩
    exact Finset.mem_image.mpr ⟨⟨Z, hZG⟩, Finset.mem_attach _ _, rfl⟩

/-- Equivalence $\mathsf{U}_n(\Gamma, \Gamma) \iff \mathsf{U}_{n^2}(\Gamma, \Gamma)$ via refining
chains and blocks indexed by `Nat.sqrt`. -/
theorem hasUnionCardLeNatGammaSelection_iff_hasUnionCardLeSqNatGammaSelection
    (X : Type*) [TopologicalSpace X] :
    HasUnionCardLeNatGammaSelection X ↔ HasUnionCardLeSqNatGammaSelection X := by
  rw [hasUnionCardLeNatGammaSelection_iff, hasUnionCardLeSqNatGammaSelection_iff]
  refine ⟨fun h U hU ↦ ?_, fun h U hU ↦ ?_⟩
  · obtain ⟨F, hF, hevt⟩ := h U hU
    refine ⟨F, fun n ↦ ⟨(hF n).1, (hF n).2.trans ?_⟩, hevt⟩
    nlinarith
  · have hU' : ∀ n, U n ∈ Topology.gammaCoversIn {U : Set X | IsOpen U} := fun n ↦ by
      rw [← Topology.gammaOpenCovers_def]; exact hU n
    obtain ⟨𝒲, h𝒲_mem, _, h𝒲_ref⟩ :=
      Topology.exists_refining_seq_gammaCoversIn
        (fun _ hU _ hV ↦ (Set.mem_ofPred_eq.mp hU).inter (Set.mem_ofPred_eq.mp hV)) hU'
    let W : ℕ → Set (Set X) := fun k ↦ 𝒲 ((k + 2) ^ 2)
    have hW_mem : ∀ k, W k ∈ Topology.gammaOpenCovers X := fun k ↦ by
      rw [Topology.gammaOpenCovers_def]
      exact (Topology.mem_countableSubfamilies_iff.mp (h𝒲_mem ((k + 2) ^ 2))).1
    obtain ⟨G, hG, hevt⟩ := h W hW_mem
    let idx : ℕ → ℕ := fun n ↦ Nat.sqrt (n + 1) - 1
    have hidx_pos : ∀ n, 1 ≤ Nat.sqrt (n + 1) := fun n ↦ Nat.sqrt_pos.mpr (Nat.succ_pos n)
    have hidx_succ : ∀ n, idx n + 1 = Nat.sqrt (n + 1) := fun n ↦ by
      dsimp only [idx]; exact Nat.sub_add_cancel (hidx_pos n)
    have hlift : ∀ n : ℕ, ∃ F : Finset (Set X),
        (F : Set (Set X)) ⊆ U n ∧ F.card ≤ (G (idx n)).card ∧
        ⋃₀ (G (idx n) : Set (Set X)) ⊆ ⋃₀ (F : Set (Set X)) := fun n ↦ by
      have hle : n ≤ (idx n + 2) ^ 2 := by
        have hlt : n + 1 < (Nat.sqrt (n + 1) + 1) ^ 2 := by
          simpa [sq] using Nat.lt_succ_sqrt (n + 1)
        rw [show idx n + 2 = (idx n + 1) + 1 by omega, hidx_succ n]
        omega
      exact lift_finset_along_refinement (h𝒲_ref hle) (hG (idx n)).1
    choose F hFU hFcard hFsub using hlift
    refine ⟨F, fun n ↦ ⟨hFU n, (hFcard n).trans ((hG (idx n)).2.trans ?_)⟩, fun x ↦ ?_⟩
    · rw [hidx_succ n]
      simpa [sq] using Nat.sqrt_le (n + 1)
    · obtain ⟨K, hK⟩ := eventually_atTop.mp (hevt x)
      refine eventually_atTop.mpr ⟨(K + 1) ^ 2, fun n hn ↦ ?_⟩
      have hsq : K + 1 ≤ Nat.sqrt (n + 1) :=
        Nat.le_sqrt.mpr (by simpa [sq] using hn.trans (Nat.le_succ n))
      exact hFsub n (hK (idx n) (by dsimp only [idx]; omega))

/-- **Theorem 5.6**: if $X = \bigcup_{i \in \iota} A_i$ with
$|\iota| < \mathrm{add}(\mathcal{N})$ and each subspace $A_i$ satisfies
$\mathsf{U}_n(\Gamma, \Gamma)$, then $X$ satisfies $\mathsf{U}_n(\Gamma, \Gamma)$. -/
theorem hasUnionCardLeNatGammaSelection_iUnion_of_lt_addNull {X : Type u} [TopologicalSpace X]
    {ι : Type u} (hι : Cardinal.lift.{0} #ι < Cardinal.lift.{u} addNull)
    (A : ι → Set X) (hAcov : (⋃ i, A i) = univ)
    (hA : ∀ i : ι, HasUnionCardLeNatGammaSelection (A i)) :
    HasUnionCardLeNatGammaSelection X := by
  rw [hasUnionCardLeNatGammaSelection_iff_hasUnionCardLeSqNatGammaSelection,
    hasUnionCardLeSqNatGammaSelection_iff]
  intro U hU
  choose 𝒱 h𝒱_sub h𝒱_cnt h𝒱_gam using fun n : ℕ ↦
    (Topology.mem_gammaOpenCovers_iff.mp (hU n)).2.exists_countable_subset
  choose e he_rng using fun n : ℕ ↦
    (h𝒱_cnt n).exists_eq_range (gammaCover_infinite (h𝒱_gam n)).nonempty
  have hsub_idx : ∀ i : ι, ∃ T : ℕ → Finset ℕ,
      (∀ n, (T n).card ≤ n + 1) ∧ ∀ x ∈ A i, ∀ᶠ n in atTop, ∃ m ∈ T n, x ∈ e n m := by
    intro i
    classical
    let S_bad : Set ℕ := {n : ℕ | ∀ W ∈ 𝒱 n, ¬ (A i ⊆ W)}
    by_cases hS_fin : S_bad.Finite
    · let pick : ℕ → Finset ℕ := fun n ↦
        if h : ∃ m : ℕ, A i ⊆ e n m then {h.choose} else ∅
      refine ⟨pick, fun n ↦ ?_, fun x hx ↦ ?_⟩
      · dsimp only [pick]; split_ifs <;> simp
      · have hevt_good : ∀ᶠ n in atTop, n ∉ S_bad := by
          rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite]
          simpa [Set.compl_ofPred] using hS_fin
        refine hevt_good.mono fun n hnot_bad ↦ ?_
        obtain ⟨W, hW_mem, hAW⟩ : ∃ W ∈ 𝒱 n, A i ⊆ W := by
          by_contra hall; push Not at hall; exact hnot_bad hall
        obtain ⟨m₀, hm₀⟩ := he_rng n ▸ hW_mem
        have hex : ∃ m : ℕ, A i ⊆ e n m := ⟨m₀, hm₀ ▸ hAW⟩
        have hpick_eq : pick n = {hex.choose} := dite_eq_left hex
        exact ⟨hex.choose, hpick_eq ▸ Finset.mem_singleton_self _, hex.choose_spec hx⟩
    · let φ : ℕ → ℕ := Nat.nth (· ∈ S_bad)
      have hφ_mono : StrictMono φ := Nat.nth_strictMono hS_fin
      have hφ_rng : range φ = S_bad := Nat.range_nth_of_infinite hS_fin
      let V : ℕ → Set (Set (A i)) := fun k ↦
        {W : Set (A i) | ∃ O ∈ 𝒱 (φ k), (Subtype.val : A i → X) ⁻¹' O = W}
      have hV : ∀ k, V k ∈ Topology.gammaOpenCovers (A i) := fun k ↦
        gammaCover_trace_of_forall_not_subset
          (fun O hO ↦ (Topology.mem_gammaOpenCovers_iff.mp (hU (φ k))).1 O (h𝒱_sub (φ k) hO))
          (h𝒱_gam (φ k)) (by
            have hmem : φ k ∈ S_bad := by rw [← hφ_rng]; exact ⟨k, rfl⟩
            exact hmem)
      obtain ⟨G, hG_card, hG_evt⟩ := (hasUnionCardLeNatGammaSelection_iff.mp (hA i)) V hV
      have hlift_k : ∀ k : ℕ,
          ∃ T : Finset ℕ, T.card ≤ (G k).card ∧
            ⋃₀ (G k : Set (Set (A i))) ⊆ ⋃ m ∈ T, (Subtype.val : A i → X) ⁻¹' (e (φ k) m) := by
        intro k
        choose idx hidx_sub using fun Z : G k ↦ show ∃ m : ℕ,
            Z.1 ⊆ (Subtype.val : A i → X) ⁻¹' (e (φ k) m) by
          obtain ⟨O, hO_mem, hO_eq⟩ := (hG_card k).1 Z.2
          obtain ⟨m, rfl⟩ := he_rng (φ k) ▸ hO_mem
          exact ⟨m, hO_eq ▸ Subset.rfl⟩
        refine ⟨(G k).attach.image idx, (Finset.card_image_le).trans (by simp), fun y hy ↦ ?_⟩
        obtain ⟨Z, hZG, hyZ⟩ := mem_sUnion.mp hy
        exact mem_iUnion₂.mpr ⟨idx ⟨Z, hZG⟩,
          Finset.mem_image.mpr ⟨⟨Z, hZG⟩, Finset.mem_attach _ _, rfl⟩, hidx_sub ⟨Z, hZG⟩ hyZ⟩
      let T : ℕ → Finset ℕ := fun n ↦
        if h : ∃ k : ℕ, φ k = n then (hlift_k h.choose).choose
        else if h' : ∃ m : ℕ, A i ⊆ e n m then {h'.choose} else ∅
      refine ⟨T, fun n ↦ ?_, fun x hx ↦ ?_⟩
      · dsimp only [T]; split_ifs with h h'
        · exact (hlift_k h.choose).choose_spec.1.trans
            ((hG_card h.choose).2.trans (Nat.succ_le_succ
              ((hφ_mono.id_le h.choose).trans h.choose_spec.le)))
        · simp
        · simp
      · obtain ⟨K, hK⟩ := eventually_atTop.mp (hG_evt ⟨x, hx⟩)
        refine eventually_atTop.mpr ⟨φ K, fun n hn ↦ ?_⟩
        dsimp only [T]
        by_cases h : ∃ k : ℕ, φ k = n
        · rw [dite_eq_left h]
          have hkK : K ≤ h.choose := hφ_mono.le_iff_le.mp (h.choose_spec.symm ▸ hn)
          obtain ⟨m, hmT, hxm⟩ :=
            mem_iUnion₂.mp ((hlift_k h.choose).choose_spec.2 (hK h.choose hkK))
          refine ⟨m, hmT, ?_⟩
          have hcongr : ∀ (k' : ℕ), k' = n → x ∈ e k' m → x ∈ e n m := by rintro _ rfl h; exact h
          exact hcongr (φ h.choose) h.choose_spec hxm
        · rw [dite_eq_right h]
          have hnot_bad : n ∉ S_bad := fun hbad ↦ h (by rwa [← hφ_rng] at hbad)
          obtain ⟨W, hW_mem, hAW⟩ : ∃ W ∈ 𝒱 n, A i ⊆ W := by
            by_contra hall; push Not at hall; exact hnot_bad hall
          obtain ⟨m₀, hm₀⟩ := he_rng n ▸ hW_mem
          have h' : ∃ m : ℕ, A i ⊆ e n m := ⟨m₀, hm₀ ▸ hAW⟩
          rw [dite_eq_left h']
          exact ⟨h'.choose, Finset.mem_singleton_self _, h'.choose_spec hx⟩
  choose T hT_card hT_evt using hsub_idx
  choose enc henc_inj using fun n : ℕ ↦
    Countable.exists_injective_nat { s : Finset ℕ // s.card ≤ n + 1 }
  let f : ι → (ℕ → ℕ) := fun i n ↦ enc n ⟨T i n, hT_card i n⟩
  obtain ⟨S_code, hS_card, hS_evt⟩ := isSlalomLocalized_of_card_lt_addNull f hι
  classical
  let dec : ℕ → ℕ → Finset ℕ := fun n c ↦
    if h : ∃ s : { s : Finset ℕ // s.card ≤ n + 1 }, enc n s = c then h.choose.1 else ∅
  have hdec_card : ∀ n c, (dec n c).card ≤ n + 1 := fun n c ↦ by
    dsimp only [dec]; split_ifs with h
    · exact h.choose.2
    · simp
  have hdec_enc : ∀ n (s : { s : Finset ℕ // s.card ≤ n + 1 }),
      dec n (enc n s) = s.1 := fun n s ↦ by
    dsimp only [dec]
    rw [dite_eq_left ⟨s, rfl⟩]
    exact congrArg Subtype.val
      (henc_inj n (Exists.choose_spec (⟨s, rfl⟩ : ∃ s', enc n s' = enc n s)))
  let I : ℕ → Finset ℕ := fun n ↦ (S_code n).biUnion (dec n)
  have hI_card : ∀ n, (I n).card ≤ (n + 1) ^ 2 := fun n ↦ by
    calc (I n).card
      _ ≤ ∑ c ∈ S_code n, (dec n c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ S_code n, (n + 1) := Finset.sum_le_sum fun c _ ↦ hdec_card n c
      _ = (S_code n).card * (n + 1) := by simp
      _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right (n + 1) (hS_card n)
      _ = (n + 1) ^ 2 := by ring
  let F : ℕ → Finset (Set X) := fun n ↦ (I n).image (e n)
  refine ⟨F, fun n ↦ ⟨?_, (Finset.card_image_le).trans (hI_card n)⟩, fun x ↦ ?_⟩
  · intro W hW
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hW)
    exact h𝒱_sub n (he_rng n ▸ ⟨m, rfl⟩)
  · obtain ⟨i, hxi⟩ := mem_iUnion.mp (hAcov.symm ▸ mem_univ x)
    refine ((hT_evt i x hxi).and (hS_evt i)).mono fun n ⟨⟨m, hmT, hxm⟩, hfS⟩ ↦ ?_
    have hmI : m ∈ I n := by
      refine Finset.mem_biUnion.mpr ⟨f i n, hfS, ?_⟩
      dsimp only [f]
      rw [hdec_enc n ⟨T i n, hT_card i n⟩]
      exact hmT
    exact mem_sUnion.mpr ⟨e n m, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, hmI, rfl⟩), hxm⟩

/-- Cardinal form of **Theorem 5.6**: for every space $X$ failing
$\mathsf{U}_n(\Gamma, \Gamma)$,
$\mathrm{add}(\mathcal{N}) \le \mathrm{add}_{\mathrm{sub}}(\mathsf{U}_n(\Gamma,
\Gamma); X)$. -/
theorem addNull_le_subspaceAdditivity_hasUnionCardLeNatGammaSelection {X : Type u}
    [TopologicalSpace X] (hnot : ¬ HasUnionCardLeNatGammaSelection X) :
    Cardinal.lift.{u} addNull ≤
      Cardinal.lift.{0} (subspaceAdditivity (fun {Y} _ ↦ HasUnionCardLeNatGammaSelection Y) X) :=
  le_subspaceAdditivity_of_iUnion hnot
    (fun x ↦ by
      rw [hasUnionCardLeNatGammaSelection_iff]
      intro U hU
      exact absurd (Set.toFinite (U 0))
        (gammaCover_infinite (Topology.mem_gammaOpenCovers_iff.mp (hU 0)).2))
    (fun _ A hι hcov hA ↦ hasUnionCardLeNatGammaSelection_iUnion_of_lt_addNull hι A hcov hA)

end UnionBoundedGamma

/-! ### Unconditional `propertyAdditivity` bounds and non-degenerate witnesses -/

section PropertyAdditivityAndWitnesses

private lemma isRothbergerSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (h : Topology.IsRothbergerSpace X) :
    Topology.IsRothbergerSpace Y := by
  intro U hU
  let V : ℕ → Set (Set X) := fun n ↦ (fun W : Set Y ↦ e ⁻¹' W) '' U n
  have hV : ∀ n, (∀ S ∈ V n, IsOpen S) ∧ ⋃₀ V n = univ := fun n ↦ by
    refine ⟨?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · rintro _ ⟨W, hW, rfl⟩
      exact ((hU n).1 W hW).preimage e.continuous
    · obtain ⟨W, hW, hxW⟩ := mem_sUnion.mp ((hU n).2.symm ▸ mem_univ (e x))
      exact mem_sUnion.mpr ⟨e ⁻¹' W, ⟨W, hW, rfl⟩, hxW⟩
  obtain ⟨v, hv_mem, hv_cov⟩ := h V hV
  choose u hu_mem hu_eq using hv_mem
  refine ⟨u, hu_mem, eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  obtain ⟨n, hyn⟩ := mem_iUnion.mp (hv_cov.symm ▸ mem_univ (e.symm y))
  have hmem : e.symm y ∈ e ⁻¹' u n := by rw [← hu_eq n] at hyn; exact hyn
  exact mem_iUnion.mpr ⟨n, by simpa using hmem⟩

/-- $\mathbb{R}$ is not a Rothberger space. -/
theorem not_isRothbergerSpace_real : ¬ Topology.IsRothbergerSpace ℝ := fun h ↦
  Topology.not_isRothbergerSpace_univ_real
    (isRothbergerSpace_of_homeomorph (Homeomorph.Set.univ ℝ).symm h)

/-- Unconditional **Theorem 5.1** / **Corollary 5.5(1)** for Lindelöf property additivity:
$\mathrm{add}(\mathcal{N}) \le \mathrm{add}_{\mathrm{Lind}}(\mathsf{S}_1(\mathcal{O},
\mathcal{O}))$, witnessed by $\mathbb{R}$. -/
theorem addNull_le_lindelofPropertyAdditivity_isRothbergerSpace :
    Cardinal.lift.{1} addNull ≤
      lindelofPropertyAdditivity (fun {Y : Type 0} _ ↦ Topology.IsRothbergerSpace Y) :=
  le_lindelofPropertyAdditivity_of_iUnion
    ⟨ℝ, inferInstance, inferInstance, inferInstance, not_isRothbergerSpace_real,
      fun x ↦ @Topology.IsRothbergerSpace.of_countable ({x} : Set ℝ) _ inferInstance ⟨⟨x, rfl⟩⟩⟩
    (fun _ A hι hcov hA ↦ isRothbergerSpace_iUnion_of_lt_addNull hι A hcov hA)

/-- Non-vacuity witness: the discrete space $\mathbb{N}$ admits an open $\gamma$-cover. -/
theorem exists_mem_gammaOpenCovers_nat : (Topology.gammaOpenCovers ℕ).Nonempty := by
  obtain ⟨𝒰, h𝒰⟩ := Topology.exists_isGammaCover_nat
  exact ⟨𝒰, Topology.mem_gammaOpenCovers_iff.mpr ⟨fun U _ ↦ isOpen_discrete U, h𝒰⟩⟩

/-- Positive witness: $\mathbb{N}$ satisfies $\mathsf{S}_1(\Gamma, \Gamma)$. -/
theorem hasSingleSelection_gamma_gamma_nat :
    Topology.HasSingleSelection (Topology.gammaOpenCovers ℕ) (Topology.gammaOpenCovers ℕ) :=
  hasSingleSelection_gammaOpenCovers_of_countable ℕ

/-- Positive witness: $\mathbb{N}$ satisfies $\mathsf{S}_1(\Gamma, \mathcal{O})$. -/
theorem hasSingleSelection_gamma_nat :
    Topology.HasSingleSelection (Topology.gammaOpenCovers ℕ) (Topology.properOpenCovers ℕ) :=
  hasSingleSelection_gamma_proper_of_countable ℕ

/-- Positive witness: $\mathbb{N}$ satisfies $\mathsf{U}_n(\Gamma, \Gamma)$. -/
theorem hasUnionCardLeNatGammaSelection_nat : HasUnionCardLeNatGammaSelection ℕ :=
  HasSingleSelection.hasUnionCardLeNatGammaSelection hasSingleSelection_gamma_gamma_nat

private def baireCoordLe (n m : ℕ) : Set (ℕ → ℕ) :=
  (fun f : ℕ → ℕ ↦ f n) ⁻¹' {k : ℕ | k ≤ m}

private lemma mem_baireCoordLe {n m : ℕ} {f : ℕ → ℕ} : f ∈ baireCoordLe n m ↔ f n ≤ m := by
  rfl

private lemma baireCoordLe_injective (n : ℕ) : Function.Injective (baireCoordLe n) := by
  intro m₁ m₂ hEq
  have h₁ : m₁ ≤ m₂ := by
    have hm : (fun _ : ℕ ↦ m₁) ∈ baireCoordLe n m₁ := mem_baireCoordLe.mpr le_rfl
    rw [hEq] at hm
    exact mem_baireCoordLe.mp hm
  have h₂ : m₂ ≤ m₁ := by
    have hm : (fun _ : ℕ ↦ m₂) ∈ baireCoordLe n m₂ := mem_baireCoordLe.mpr le_rfl
    rw [← hEq] at hm
    exact mem_baireCoordLe.mp hm
  exact le_antisymm h₁ h₂

private lemma baireCoordLe_gammaOpenCover (n : ℕ) :
    range (baireCoordLe n) ∈ Topology.gammaOpenCovers (ℕ → ℕ) := by
  refine Topology.mem_gammaOpenCovers_iff.mpr ⟨?_,
    Topology.isGammaCover_iff_isUnrestrictedGammaCover.mpr
      ⟨Topology.isUnrestrictedGammaCover_iff.mpr ⟨?_, ?_⟩, ?_⟩⟩
  · rintro _ ⟨m, rfl⟩
    have hc : Continuous (fun f : ℕ → ℕ ↦ f n) := continuous_apply n
    rw [baireCoordLe]
    exact (isOpen_discrete {k : ℕ | k ≤ m}).preimage hc
  · exact Set.infinite_range_of_injective (baireCoordLe_injective n)
  · intro f
    refine ((Finset.range (f n)).image (baireCoordLe n)).finite_toSet.subset ?_
    rintro _ ⟨⟨m, rfl⟩, hf⟩
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨m, Finset.mem_range.mpr (Nat.lt_of_not_ge (mt mem_baireCoordLe.mpr hf)), rfl⟩
  · rintro ⟨m, hm⟩
    have hmem : (fun _ : ℕ ↦ m + 1) ∈ baireCoordLe n m := hm.symm ▸ mem_univ _
    exact Nat.not_succ_le_self m (mem_baireCoordLe.mp hmem)

/-- The Baire space $\mathbb{N}^{\mathbb{N}}$ fails $\mathsf{S}_1(\Gamma, \mathcal{O})$. -/
theorem not_hasSingleSelection_gamma_baire :
    ¬ Topology.HasSingleSelection (Topology.gammaOpenCovers (ℕ → ℕ))
      (Topology.properOpenCovers (ℕ → ℕ)) := by
  rw [Topology.hasSingleSelection_iff]
  intro h
  obtain ⟨u, hu_mem, hu_cov⟩ := h (fun n ↦ range (baireCoordLe n)) baireCoordLe_gammaOpenCover
  choose m hm using hu_mem
  let g : ℕ → ℕ := fun n ↦ m n + 1
  obtain ⟨_, ⟨n, rfl⟩, hgn⟩ := mem_sUnion.mp
    ((Topology.isProperCover_iff.mp (Topology.mem_properOpenCovers_iff.mp hu_cov).2).1.symm ▸
      mem_univ g)
  have hgn' : g ∈ baireCoordLe n (m n) := hm n ▸ hgn
  exact Nat.not_succ_le_self (m n) (mem_baireCoordLe.mp hgn')

/-- The Baire space $\mathbb{N}^{\mathbb{N}}$ fails $\mathsf{U}_n(\Gamma, \Gamma)$. -/
theorem not_hasUnionCardLeNatGammaSelection_baire :
    ¬ HasUnionCardLeNatGammaSelection (ℕ → ℕ) := by
  rw [hasUnionCardLeNatGammaSelection_iff]
  intro h
  obtain ⟨F, hF, hevt⟩ := h (fun n ↦ range (baireCoordLe n)) baireCoordLe_gammaOpenCover
  classical
  let idx : ℕ → Set (ℕ → ℕ) → ℕ :=
    fun n S ↦ if hS : ∃ m, baireCoordLe n m = S then hS.choose else 0
  let M : ℕ → ℕ := fun n ↦ (F n).sup (idx n)
  let g : ℕ → ℕ := fun n ↦ M n + 1
  obtain ⟨n, S, hSF, hgS⟩ := (hevt g).exists
  obtain ⟨m, hm⟩ := (hF n).1 (Finset.mem_coe.mpr hSF)
  have hle : idx n S ≤ M n := Finset.le_sup hSF
  have hex : ∃ m, baireCoordLe n m = S := ⟨m, hm⟩
  have hidx_eq : baireCoordLe n (idx n S) = S := by
    dsimp only [idx]
    rw [dite_eq_left hex]
    exact hex.choose_spec
  have hgS' : g ∈ baireCoordLe n (idx n S) := hidx_eq.symm ▸ hgS
  have hg_le : M n + 1 ≤ idx n S := mem_baireCoordLe.mp hgS'
  omega

/-- Unconditional **Corollary 5.5(2)** for property additivity:
$\mathrm{add}(\mathcal{N}) \le \mathrm{add}(\mathsf{S}_1(\Gamma, \mathcal{O}))$, witnessed by
$\mathbb{N}^{\mathbb{N}}$. -/
theorem addNull_le_propertyAdditivity_hasSingleSelection_gamma :
    Cardinal.lift.{1} addNull ≤
      propertyAdditivity (fun {Y : Type 0} _ ↦
        Topology.HasSingleSelection (Topology.gammaOpenCovers Y) (Topology.properOpenCovers Y)) :=
  le_propertyAdditivity_of_iUnion
    ⟨ℕ → ℕ, inferInstance, not_hasSingleSelection_gamma_baire,
      fun x ↦ hasSingleSelection_gamma_proper_of_countable ({x} : Set (ℕ → ℕ))⟩
    (fun _ A hι hcov hA ↦ hasSingleSelection_gamma_proper_iUnion_of_lt_addNull hι A hcov fun i ↦
      (hA i).mono Subset.rfl (properOpenCovers_subset_openCovers (A i)))

/-- Unconditional **Theorem 5.6** for property additivity:
$\mathrm{add}(\mathcal{N}) \le \mathrm{add}(\mathsf{U}_n(\Gamma, \Gamma))$, witnessed by
$\mathbb{N}^{\mathbb{N}}$. -/
theorem addNull_le_propertyAdditivity_hasUnionCardLeNatGammaSelection :
    Cardinal.lift.{1} addNull ≤
      propertyAdditivity (fun {Y : Type 0} _ ↦ HasUnionCardLeNatGammaSelection Y) :=
  le_propertyAdditivity_of_iUnion
    ⟨ℕ → ℕ, inferInstance, not_hasUnionCardLeNatGammaSelection_baire,
      fun x ↦ HasSingleSelection.hasUnionCardLeNatGammaSelection
        (hasSingleSelection_gammaOpenCovers_of_countable ({x} : Set (ℕ → ℕ)))⟩
    (fun _ A hι hcov hA ↦ hasUnionCardLeNatGammaSelection_iUnion_of_lt_addNull hι A hcov hA)

end PropertyAdditivityAndWitnesses

end Papers.arxiv_2301_13158
