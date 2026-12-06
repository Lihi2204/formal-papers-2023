module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Raymond, "Shifts of finite type on
   locally finite groups", arXiv:2304.07582v2, https://arxiv.org/abs/2304.07582v2, DOI:
   https://doi.org/10.1017/etds.2024.14. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.MeasureEntropy
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2304_07582.FreeExtensionSFT
public import TauCeti.GroupTheory.LocallyFinite

import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Measures of Maximal Entropy for Shifts of Finite Type on Countable Locally Finite Groups

This module formalizes Section 4.2.4 (lines 1057--1109) of Raymond's *Shifts of Finite Type on
Locally Finite Groups* (`main.tex`, `arXiv:2304.07582`) under
standard Lean axioms on `SymbolicDynamics.FullShift.MulSubshift A G`:

1. **Exhausting finite-subgroup cylinder basis (Lemma 4.19)**: every `G`-SFT `X` on
   a countable locally finite group `G` admits a monotone exhausting chain of finite subgroups
   `H n ≤ G` and `H n`-SFTs `Y n` with `X = freeExtension (Y n)` whose subgroup cylinders form a
   topological basis on `X`.
2. **Coset-product uniform measure (`main.tex` lines 1108--1109)**: pushing forward the infinite
   product of the uniform measure on `Y` indexed by `G ⧸ H` along `freeExtensionMeasurableEquivPi`
   defines a shift-invariant probability measure `freeExtensionUniformMeasure Y hY` attaining
   entropy `Y.topEntropy`.
3. **Existence and uniqueness of MMEs (Lemma 4.20, Theorem II(a) => II(e))**: uniqueness holds on
   every `G`-SFT (`eq_of_isMeasureOfMaximalEntropy_of_isLocallyFinite`), existence-and-uniqueness
   holds on every nonempty `G`-SFT (`existsUnique_isMeasureOfMaximalEntropy_of_isLocallyFinite`),
   and `(⊥ : MulSubshift Bool G)` shows nonemptiness is necessary
   (`not_exists_isMeasureOfMaximalEntropy_bot`).

## Main declarations

* `Papers.arxiv_2304_07582.exists_monotone_finite_subgroup_exhaustion`,
  `Papers.arxiv_2304_07582.iUnion_coe_eq_univ_of_monotone_iSup_eq_top`,
  `Papers.arxiv_2304_07582.cylinder_eq_biUnion_subgroup_cylinders`,
  `Papers.arxiv_2304_07582.isTopologicalBasis_subgroupCylinders`,
  `Papers.arxiv_2304_07582.exists_exhausting_finite_subgroups_freeExtension`.
* `Papers.arxiv_2304_07582.freeExtensionEquivPi`,
  `Papers.arxiv_2304_07582.freeExtensionMeasurableEquivPi`,
  `Papers.arxiv_2304_07582.freeExtensionUniformMeasure`,
  `Papers.arxiv_2304_07582.isProbabilityMeasure_freeExtensionUniformMeasure`,
  `Papers.arxiv_2304_07582.isMulShiftInvariantMeasure_freeExtensionUniformMeasure`,
  `Papers.arxiv_2304_07582.measureEntropy_freeExtensionUniformMeasure`.
* `Papers.arxiv_2304_07582.eq_of_isMeasureOfMaximalEntropy_of_isLocallyFinite`,
  `Papers.arxiv_2304_07582.existsUnique_isMeasureOfMaximalEntropy_of_isLocallyFinite`,
  `Papers.arxiv_2304_07582.not_exists_isMeasureOfMaximalEntropy_bot`.
* `Papers.arxiv_2304_07582.not_cylinder_eq_biInter_subgroup_cylinders_bool_zmod_two`,
  `Papers.arxiv_2304_07582.existsUnique_mme_top_bool_zmod_two`,
  `Papers.arxiv_2304_07582.existsUnique_mme_top_bool_finsupp_zmod_two`,
  `Papers.arxiv_2304_07582.existsUnique_mme_proper_sft_finsupp_zmod_two`.

## Source correspondence

* `main.tex` (`arXiv:2304.07582`):
  - Section 4.2.4, Lemma 4.19 (lines 1061--1082):
    `exists_monotone_finite_subgroup_exhaustion`, `iUnion_coe_eq_univ_of_monotone_iSup_eq_top`,
    `cylinder_eq_biUnion_subgroup_cylinders`, `isTopologicalBasis_subgroupCylinders`,
    `exists_exhausting_finite_subgroups_freeExtension`.
  - Section 4.2.4, Lemma 4.20 (Theorem II(a) => II(e), lines 1084--1106):
    `eq_of_isMeasureOfMaximalEntropy_of_isLocallyFinite`,
    `existsUnique_isMeasureOfMaximalEntropy_of_isLocallyFinite`,
    `not_exists_isMeasureOfMaximalEntropy_bot`.
  - Section 4.2.4, coset-product uniform measure construction (lines 1108--1109):
    `freeExtensionEquivPi`, `freeExtensionMeasurableEquivPi`, `freeExtensionUniformMeasure`,
    `isProbabilityMeasure_freeExtensionUniformMeasure`,
    `isMulShiftInvariantMeasure_freeExtensionUniformMeasure`,
    `measureEntropy_freeExtensionUniformMeasure`.

## Formalization notes

* **Nonemptiness of SFTs in MME existence** (`main.tex` lines 72, 265, 380, 946, 1085): Line 265
  explicitly allows $G$-shifts defined by forbidden patterns (and hence $G$-SFTs) to be empty, while
  line 1085 asserts existence of a unique Borel probability MME for every $G$-SFT without
  restricting to nonempty $G$-SFTs. Because `⊥` supports no probability measure
  (`not_exists_isMeasureOfMaximalEntropy_bot`), uniqueness holds unconditionally across all $G$-SFTs
  (`eq_of_isMeasureOfMaximalEntropy_of_isLocallyFinite`) while existence-and-uniqueness requires
  `(X : Set (G → A)).Nonempty` (`existsUnique_isMeasureOfMaximalEntropy_of_isLocallyFinite`).
* **Union vs. intersection in cylinder decomposition** (`main.tex` line 1078): Line 1078 prints
  $\bigcap_{z \in [w]_{H_N} \cap Y_N} ([z] \cap X)$ instead of $\bigcup_{z \in [w]_{H_N} \cap Y_N}
  ([z] \cap X)$; distinct subgroup cylinders have empty intersection
  (`not_cylinder_eq_biInter_subgroup_cylinders_bool_zmod_two`), whereas their union equals
  $[w] \cap X$ (`cylinder_eq_biUnion_subgroup_cylinders`).
-/

public section
noncomputable section

namespace Papers.arxiv_2304_07582

open SymbolicDynamics FullShift Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

/-! ### 1. Exhausting finite-subgroup SFT basis on countable locally finite groups -/

section ExhaustingFiniteSubgroups

variable {A G : Type*} [Group G]

/-- Every countable locally finite group `G` admits a monotone sequence of finite subgroups
`H : ℕ → Subgroup G` containing a given finite subgroup `H₀` at `H 0` whose supremum is `⊤`. -/
theorem exists_monotone_finite_subgroup_exhaustion [Countable G]
    [TauCeti.Group.IsLocallyFinite G] (H₀ : Subgroup G) [Finite H₀] :
    ∃ H : ℕ → Subgroup G,
      H₀ ≤ H 0 ∧ Monotone H ∧ (∀ n, Finite (H n)) ∧ ⨆ n, H n = ⊤ := by
  classical
  let _ : Fintype H₀ := Fintype.ofFinite H₀
  let S₀ : Finset G := (Finset.univ : Finset H₀).image Subtype.val
  have hS₀eq : Subgroup.closure (S₀ : Set G) = H₀ := by
    refine le_antisymm ((Subgroup.closure_le H₀).mpr ?_) fun g hg ↦
      Subgroup.subset_closure (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨⟨g, hg⟩, Finset.mem_univ _, rfl⟩))
    rintro g hg; rcases Finset.mem_image.mp (Finset.mem_coe.mp hg) with ⟨h, _, rfl⟩; exact h.2
  obtain ⟨e, he⟩ := exists_surjective_nat G
  let S : ℕ → Finset G := fun n ↦ S₀ ∪ (Finset.range n).image e
  let H : ℕ → Subgroup G := fun n ↦ Subgroup.closure (S n : Set G)
  have hH₀ : H₀ ≤ H 0 := hS₀eq ▸ Subgroup.closure_mono (by simp [S])
  have hmono : Monotone H := fun m n hmn ↦ Subgroup.closure_mono fun g hg ↦ by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hg) with hg₀ | hgn
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ hg₀)
    · rcases Finset.mem_image.mp hgn with ⟨k, hk, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ <| Finset.mem_image.mpr
        ⟨k, Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hmn), rfl⟩)
  have hfin : ∀ n, Finite (H n) := fun _ ↦ TauCeti.Group.IsLocallyFinite.finite_closure_finset _
  refine ⟨H, hH₀, hmono, hfin, eq_top_iff.mpr fun g _ ↦ ?_⟩
  obtain ⟨n, rfl⟩ := he g
  exact Subgroup.mem_iSup_of_mem (n + 1) (Subgroup.subset_closure <| Finset.mem_coe.mpr <|
    Finset.mem_union_right _ <| Finset.mem_image.mpr
      ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), rfl⟩)

/-- For any monotone sequence of subgroups `H : ℕ → Subgroup G` with `⨆ n, H n = ⊤`, the set-level
union `⋃ n, (H n : Set G)` exhausts `G`. -/
theorem iUnion_coe_eq_univ_of_monotone_iSup_eq_top {H : ℕ → Subgroup G} (hmono : Monotone H)
    (htop : ⨆ n, H n = ⊤) : (⋃ n : ℕ, (H n : Set G)) = Set.univ := by
  rw [← Subgroup.coe_iSup_of_directed hmono.directed_le, htop, Subgroup.coe_top]

/-- **Cylinder decomposition into subgroup cylinders**: if `X = freeExtension Y` for a subgroup
`H ≤ G` and finite window `F ⊆ H`, then every `F`-cylinder in `X` equals the union of the `H`-coset
cylinders `{x : X | ∀ h : H, x.1 h.1 = y.1 h}` over all `y : Y` agreeing with `w` on `F`. -/
theorem cylinder_eq_biUnion_subgroup_cylinders [TopologicalSpace A] {H : Subgroup G}
    {Y : MulSubshift A H} {X : MulSubshift A G} (hXY : X = freeExtension Y)
    (F : Finset G) (hFH : (F : Set G) ⊆ H) (w : G → A) :
    {x : X | ∀ g ∈ F, x.1 g = w g} =
      ⋃ (y : Y) (_ : ∀ g : G, (hg : g ∈ F) → y.1 ⟨g, hFH hg⟩ = w g),
        {x : X | ∀ h : H, x.1 h.1 = y.1 h} := by
  subst hXY; ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
  exact ⟨fun hx ↦ ⟨fun h : H ↦ x.1 h.1, freeExtension_restrict_mem x.2, hx, fun _ ↦ rfl⟩,
    fun ⟨y, _, hyw, hxy⟩ g hg ↦ (hxy ⟨g, hFH hg⟩).trans (hyw g hg)⟩

/-- **Subgroup cylinder basis for the subspace topology**: if `H : ℕ → Subgroup G` is a monotone
exhausting chain of finite subgroups (`⨆ n, H n = ⊤`) and `X = freeExtension (Y n)` for all `n`,
then `{S : Set X | ∃ (n : ℕ) (y : Y n), S = {x : X | ∀ h : H n, x.1 h.1 = y.1 h}}` is a topological
basis for the subspace topology on `X`. -/
theorem isTopologicalBasis_subgroupCylinders [TopologicalSpace A] [DiscreteTopology A]
    {H : ℕ → Subgroup G} (hmono : Monotone H) (hfin : ∀ n, Finite (H n)) (htop : ⨆ n, H n = ⊤)
    {Y : ∀ n, MulSubshift A (H n)} {X : MulSubshift A G} (hXY : ∀ n, X = freeExtension (Y n)) :
    TopologicalSpace.IsTopologicalBasis
      {S : Set X | ∃ (n : ℕ) (y : Y n), S = {x : X | ∀ h : H n, x.1 h.1 = y.1 h}} := by
  classical
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun x₀ U hx₀U hUopen ↦ ?_
  · rintro S ⟨n, y, rfl⟩
    have _ : Finite (H n) := hfin n
    have heq : {x : X | ∀ h : H n, x.1 h.1 = y.1 h} =
        ⋂ h : H n, (fun x : X ↦ x.1 h.1) ⁻¹' {y.1 h} := by ext x; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun h ↦
      (isOpen_discrete _).preimage ((continuous_apply h.1).comp continuous_subtype_val)
  · obtain ⟨U₀, hU₀open, hU₀eq⟩ := isOpen_induced_iff.mp hUopen
    have hx₀U₀ : x₀.1 ∈ U₀ := by rw [← hU₀eq] at hx₀U; exact hx₀U
    obtain ⟨I, u, hu, hIsub⟩ := isOpen_pi_iff.mp hU₀open x₀.1 hx₀U₀
    have hmem : ∀ g ∈ I, ∃ n : ℕ, g ∈ H n := fun g _ ↦
      (Subgroup.mem_iSup_of_directed hmono.directed_le).mp (htop ▸ Subgroup.mem_top g)
    choose n_of hn_of using hmem
    let N : ℕ := I.sup fun g ↦ if hg : g ∈ I then n_of g hg else 0
    have hIsubHN : (I : Set G) ⊆ H N := fun g hgI ↦ by
      have hg : g ∈ I := Finset.mem_coe.mp hgI
      have hle : n_of g hg ≤ N := by
        simpa [hg] using Finset.le_sup (f := fun g ↦ if hg : g ∈ I then n_of g hg else 0) hg
      exact hmono hle (hn_of g hg)
    let y₀ : Y N := ⟨fun h : H N ↦ x₀.1 h.1, freeExtension_restrict_mem (hXY N ▸ x₀.2)⟩
    have hsub_cyl : {x : X | ∀ h : H N, x.1 h.1 = y₀.1 h} ⊆
        {x : X | ∀ g ∈ I, x.1 g = x₀.1 g} := by
      rw [cylinder_eq_biUnion_subgroup_cylinders (hXY N) I hIsubHN x₀.1]
      exact Set.subset_iUnion₂ (s := fun (y : Y N)
        (_ : ∀ g : G, (hg : g ∈ I) → y.1 ⟨g, hIsubHN hg⟩ = x₀.1 g) ↦
          {x : X | ∀ h : H N, x.1 h.1 = y.1 h}) y₀ (fun _ _ ↦ rfl)
    refine ⟨{x : X | ∀ h : H N, x.1 h.1 = y₀.1 h}, ⟨N, y₀, rfl⟩, fun _ ↦ rfl, fun x hx ↦ ?_⟩
    rw [← hU₀eq]; exact hIsub fun g hg ↦ (hsub_cyl hx g hg).symm ▸ (hu g hg).2

/-- **Lemma 4.19 (exhausting finite-subgroup presentation and cylinder basis of SFTs on countable
locally finite groups)**: for every `G`-SFT `X` on a countable locally finite group `G`, there
exist a monotone exhausting sequence of finite subgroups `H n ≤ G` and `H n`-SFTs
`Y n : MulSubshift A (H n)` such that `X = freeExtension (Y n)` for all `n`, and the subgroup
cylinders `{S : Set X | ∃ (n : ℕ) (y : Y n), S = {x : X | ∀ h : H n, x.1 h.1 = y.1 h}}` form a
topological basis for the subspace topology on `X`. -/
theorem exists_exhausting_finite_subgroups_freeExtension [Countable G]
    [TauCeti.Group.IsLocallyFinite G] [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [Inhabited A] {X : MulSubshift A G} (hX : X.IsOfFiniteType) :
    ∃ (H : ℕ → Subgroup G) (Y : ∀ n, MulSubshift A (H n)),
      Monotone H ∧ (∀ n, Finite (H n)) ∧ (⨆ n, H n = ⊤) ∧
        (∀ n, (Y n).IsOfFiniteType ∧ X = freeExtension (Y n)) ∧
        TopologicalSpace.IsTopologicalBasis
          {S : Set X | ∃ (n : ℕ) (y : Y n), S = {x : X | ∀ h : H n, x.1 h.1 = y.1 h}} := by
  obtain ⟨F₀, Y₀, hY₀sft, hXY₀⟩ := exists_finset_freeExtension hX
  let H₀ : Subgroup G := Subgroup.closure (F₀ : Set G)
  have _ : Finite H₀ := TauCeti.Group.IsLocallyFinite.finite_closure_finset F₀
  obtain ⟨H, hH₀, hmono, hfin, htop⟩ := exists_monotone_finite_subgroup_exhaustion H₀
  let hH₀n : ∀ n, H₀ ≤ H n := fun n ↦ hH₀.trans (hmono (Nat.zero_le n))
  let Y : ∀ n, MulSubshift A (H n) := fun n ↦ freeExtensionOfLE Y₀ (hH₀n n)
  have hXY : ∀ n, X = freeExtension (Y n) := fun n ↦ by rw [freeExtension_freeExtensionOfLE, hXY₀]
  exact ⟨H, Y, hmono, hfin, htop,
    fun n ↦ ⟨(freeExtensionOfLE_isOfFiniteType_iff (hH₀n n)).mpr hY₀sft, hXY n⟩,
    isTopologicalBasis_subgroupCylinders hmono hfin htop hXY⟩

end ExhaustingFiniteSubgroups

/-! ### 2. Coset-product uniform measure on free extensions and its entropy -/

section FreeExtensionUniformMeasure

section FreeExtensionEquivPi

variable {A G : Type*} [Group G] [TopologicalSpace A]

/-- Homeomorphism `((G ⧸ H) → Y) ≃ₜ freeExtension Y` induced by the canonical left coset choice
function `Quotient.out : G ⧸ H → G`. -/
def freeExtensionEquivPi (H : Subgroup G) (Y : MulSubshift A H) :
    ((G ⧸ H) → Y) ≃ₜ freeExtension Y where
  toFun u :=
    ⟨freeExtensionHomeomorph H Quotient.out (isLeftCosetChoice_out H) (fun q ↦ (u q).1),
      freeExtensionHomeomorph_mem (isLeftCosetChoice_out H) (fun q ↦ (u q).2)⟩
  invFun x q :=
    ⟨(freeExtensionHomeomorph H Quotient.out (isLeftCosetChoice_out H)).symm x.1 q,
      freeExtensionHomeomorph_symm_mem (isLeftCosetChoice_out H) x.2 q⟩
  left_inv u := funext fun q ↦ Subtype.ext <|
    congrFun ((freeExtensionHomeomorph H Quotient.out (isLeftCosetChoice_out H)).left_inv
      (fun r ↦ (u r).1)) q
  right_inv x := Subtype.ext <|
    (freeExtensionHomeomorph H Quotient.out (isLeftCosetChoice_out H)).right_inv x.1
  continuous_toFun :=
    Continuous.subtype_mk
      ((freeExtensionHomeomorph H Quotient.out (isLeftCosetChoice_out H)).continuous.comp
        (continuous_pi fun q ↦ continuous_subtype_val.comp (continuous_apply q))) _
  continuous_invFun :=
    continuous_pi fun q ↦ Continuous.subtype_mk ((continuous_apply q).comp <|
      (freeExtensionHomeomorph H Quotient.out (isLeftCosetChoice_out H)).symm.continuous.comp
        continuous_subtype_val) _

/-- Definitional expansion of `(freeExtensionEquivPi H Y u : G → A)`. -/
theorem freeExtensionEquivPi_def (H : Subgroup G) (Y : MulSubshift A H) (u : (G ⧸ H) → Y) :
    (freeExtensionEquivPi H Y u : G → A) =
      freeExtensionHomeomorph H Quotient.out (isLeftCosetChoice_out H) (fun q ↦ (u q).1) := by rfl

/-- Definitional expansion of `((freeExtensionEquivPi H Y).symm x q : H → A)`. -/
theorem freeExtensionEquivPi_symm_def (H : Subgroup G) (Y : MulSubshift A H)
    (x : freeExtension Y) (q : G ⧸ H) :
    ((freeExtensionEquivPi H Y).symm x q : H → A) =
      (freeExtensionHomeomorph H Quotient.out (isLeftCosetChoice_out H)).symm x.1 q := by rfl

/-- Forward coercion evaluation of `freeExtensionEquivPi H Y`. -/
@[simp, grind =] theorem coe_freeExtensionEquivPi_apply (H : Subgroup G) (Y : MulSubshift A H)
    (u : (G ⧸ H) → Y) : (freeExtensionEquivPi H Y u : G → A) =
      freeExtensionHomeomorph H Quotient.out (isLeftCosetChoice_out H) (fun q ↦ (u q).1) := by rfl

/-- Inverse coercion evaluation of `freeExtensionEquivPi H Y`. -/
@[simp, grind =] theorem coe_freeExtensionEquivPi_symm_apply (H : Subgroup G) (Y : MulSubshift A H)
    (x : freeExtension Y) (q : G ⧸ H) : ((freeExtensionEquivPi H Y).symm x q : H → A) =
      (freeExtensionHomeomorph H Quotient.out (isLeftCosetChoice_out H)).symm x.1 q := by rfl

end FreeExtensionEquivPi

variable {A G : Type*} [Group G] [Countable G]
  [TopologicalSpace A] [DiscreteTopology A] [Finite A] [MeasurableSpace A] [BorelSpace A]

/-- On a countable group `G` and finite discrete Borel alphabet `A`, both `(G ⧸ H) → Y` and
`freeExtension Y` carry second-countable Borel σ-algebras, turning `freeExtensionEquivPi H Y` into a
measurable equivalence. -/
def freeExtensionMeasurableEquivPi (H : Subgroup G) (Y : MulSubshift A H) :
    ((G ⧸ H) → Y) ≃ᵐ freeExtension Y :=
  let _ : SecondCountableTopology A := Finite.toSecondCountableTopology
  let _ : Countable H := Subtype.countable
  let _ : Countable (G ⧸ H) := Quotient.countable
  let _ : SecondCountableTopology (H → A) := inferInstance
  let _ : BorelSpace (H → A) := Pi.borelSpace
  let _ : SecondCountableTopology Y := (Topology.IsInducing.subtypeVal :
    Topology.IsInducing (Subtype.val : Y → H → A)).secondCountableTopology
  let _ : BorelSpace Y := Subtype.borelSpace _
  let _ : BorelSpace ((G ⧸ H) → Y) := Pi.borelSpace
  (freeExtensionEquivPi H Y).toMeasurableEquiv

omit [DiscreteTopology A] in
/-- Definitional expansion of `(freeExtensionMeasurableEquivPi H Y).toEquiv`. -/
theorem freeExtensionMeasurableEquivPi_def (H : Subgroup G) (Y : MulSubshift A H) :
    (freeExtensionMeasurableEquivPi H Y).toEquiv = (freeExtensionEquivPi H Y).toEquiv := by rfl

omit [DiscreteTopology A] in
/-- Underlying `Equiv` of `freeExtensionMeasurableEquivPi H Y`. -/
@[simp] theorem freeExtensionMeasurableEquivPi_toEquiv (H : Subgroup G) (Y : MulSubshift A H) :
    (freeExtensionMeasurableEquivPi H Y).toEquiv = (freeExtensionEquivPi H Y).toEquiv := by rfl

omit [DiscreteTopology A] in
/-- Forward coercion evaluation of `freeExtensionMeasurableEquivPi H Y`. -/
@[simp, grind =] theorem coe_freeExtensionMeasurableEquivPi_apply (H : Subgroup G)
    (Y : MulSubshift A H) (u : (G ⧸ H) → Y) : (freeExtensionMeasurableEquivPi H Y u : G → A) =
      freeExtensionHomeomorph H Quotient.out (isLeftCosetChoice_out H) (fun q ↦ (u q).1) := by rfl

omit [DiscreteTopology A] in
/-- Inverse coercion evaluation of `freeExtensionMeasurableEquivPi H Y`. -/
@[simp, grind =] theorem coe_freeExtensionMeasurableEquivPi_symm_apply (H : Subgroup G)
    (Y : MulSubshift A H) (x : freeExtension Y) (q : G ⧸ H) :
    ((freeExtensionMeasurableEquivPi H Y).symm x q : H → A) =
      (freeExtensionHomeomorph H Quotient.out (isLeftCosetChoice_out H)).symm x.1 q := by rfl

/-- The **coset-product uniform measure** on `freeExtension Y` (for a finite subgroup `H ≤ G` and
nonempty `Y : MulSubshift A H`, `main.tex` lines 1108--1109), defined as the pushforward of the
infinite product of the uniform probability measure on `Y` indexed by `G ⧸ H` along
`freeExtensionMeasurableEquivPi H Y`. -/
def freeExtensionUniformMeasure {H : Subgroup G} [Finite H]
    (Y : MulSubshift A H) (hY : (Y : Set (H → A)).Nonempty) : Measure (freeExtension Y) :=
  let _ : Fintype Y := Fintype.ofFinite Y
  let _ : Nonempty Y := hY.to_subtype
  (Measure.infinitePi fun _ : G ⧸ H ↦ (PMF.uniformFintype Y).toMeasure).map
    (freeExtensionMeasurableEquivPi H Y)

omit [DiscreteTopology A] in
/-- Definitional expansion of `freeExtensionUniformMeasure`. -/
theorem freeExtensionUniformMeasure_def {H : Subgroup G} [Finite H]
    (Y : MulSubshift A H) (hY : (Y : Set (H → A)).Nonempty) :
    freeExtensionUniformMeasure Y hY =
      (let _ : Fintype Y := Fintype.ofFinite Y; let _ : Nonempty Y := hY.to_subtype
       (Measure.infinitePi fun _ : G ⧸ H ↦ (PMF.uniformFintype Y).toMeasure).map
         (freeExtensionMeasurableEquivPi H Y)) := by rfl

/-- `freeExtensionUniformMeasure Y hY` is a probability measure on `freeExtension Y`. -/
instance isProbabilityMeasure_freeExtensionUniformMeasure {H : Subgroup G} [Finite H]
    (Y : MulSubshift A H) (hY : (Y : Set (H → A)).Nonempty) :
    IsProbabilityMeasure (freeExtensionUniformMeasure Y hY) := by
  rw [freeExtensionUniformMeasure_def]
  let _ : Fintype Y := Fintype.ofFinite Y; let _ : Nonempty Y := hY.to_subtype
  exact (Measure.isProbabilityMeasure_map_iff
    (freeExtensionMeasurableEquivPi H Y).measurable.aemeasurable).mpr inferInstance

/-- `freeExtensionUniformMeasure Y hY` is shift-invariant on `freeExtension Y`. -/
theorem isMulShiftInvariantMeasure_freeExtensionUniformMeasure {H : Subgroup G} [Finite H]
    (Y : MulSubshift A H) (hY : (Y : Set (H → A)).Nonempty) :
    IsMulShiftInvariantMeasure (freeExtension Y) (freeExtensionUniformMeasure Y hY) := by
  classical
  let _ : Fintype Y := Fintype.ofFinite Y
  let _ : Nonempty Y := hY.to_subtype
  let nu : Measure Y := (PMF.uniformFintype Y).toMeasure
  let prodNu : Measure ((G ⧸ H) → Y) := Measure.infinitePi fun _ : G ⧸ H ↦ nu
  let e : ((G ⧸ H) → Y) ≃ᵐ freeExtension Y := freeExtensionMeasurableEquivPi H Y
  let ζ : G ⧸ H → G := Quotient.out
  have hζ : IsLeftCosetChoice H ζ := isLeftCosetChoice_out H
  have hν_shift : ∀ k : H, nu.map (Y.restrictShift k) = nu := fun k ↦ by
    have hbij : Function.Bijective (Y.restrictShift k) :=
      Function.bijective_iff_has_inverse.mpr ⟨Y.restrictShift k⁻¹,
        fun y ↦ by rw [← Y.restrictShift_mul, mul_inv_cancel, Y.restrictShift_one],
        fun y ↦ by rw [← Y.restrictShift_mul, inv_mul_cancel, Y.restrictShift_one]⟩
    let ek : Y ≃ Y := Equiv.ofBijective (Y.restrictShift k) hbij
    have hpmf : (PMF.uniformFintype Y).map ek = PMF.uniformFintype Y := by
      ext y
      rw [PMF.map_apply, tsum_eq_single (ek.symm y) fun x hx ↦ by
        have : y ≠ ek x := fun h ↦ hx (ek.symm_apply_eq.mpr h).symm; simp [this]]
      rw [ite_eq_left (ek.apply_symm_apply y).symm]; simp [PMF.uniformFintype_apply]
    have hm : Measurable (Y.restrictShift k) := (Y.continuous_restrictShift k).measurable
    rw [show (Y.restrictShift k : Y → Y) = ek from rfl,
      PMF.toMeasure_map ek (PMF.uniformFintype Y) hm, hpmf]
  intro g
  refine ⟨((freeExtension Y).continuous_restrictShift g).measurable, ?_⟩
  rw [freeExtensionUniformMeasure_def]
  change (prodNu.map e).map ((freeExtension Y).restrictShift g) = prodNu.map e
  rw [Measure.map_map ((freeExtension Y).continuous_restrictShift g).measurable e.measurable]
  have hconj : (((freeExtension Y).restrictShift g : freeExtension Y → freeExtension Y) ∘ e) =
      e ∘ (fun u : (G ⧸ H) → Y ↦ fun q : G ⧸ H ↦
        Y.restrictShift ⟨(ζ (g • q))⁻¹ * (g * ζ q), hζ.mul_mem_subgroup g q⟩ (u (g • q))) := by
    funext u; apply Subtype.ext
    rw [Function.comp_apply, MulSubshift.coe_restrictShift, Function.comp_apply,
      coe_freeExtensionMeasurableEquivPi_apply H Y, coe_freeExtensionMeasurableEquivPi_apply H Y,
      ← freeExtensionHomeomorph_cosetShift H ζ hζ g (fun q ↦ (u q).1)]
    congr 1; funext q; simp only [cosetShift_apply, MulSubshift.coe_restrictShift]
  rw [hconj, ← Measure.map_map e.measurable]
  · congr 1
    let gperm : G ⧸ H ≃ G ⧸ H :=
      { toFun := fun q ↦ g⁻¹ • q, invFun := fun q ↦ g • q
        left_inv := fun q ↦ by simp, right_inv := fun q ↦ by simp }
    let shiftPerCoset : (q : G ⧸ H) → Y → Y := fun q ↦
      Y.restrictShift ⟨(ζ (g • q))⁻¹ * (g * ζ q), hζ.mul_mem_subgroup g q⟩
    have hdecomp : (fun (u : (G ⧸ H) → Y) (q : G ⧸ H) ↦ shiftPerCoset q (u (g • q))) =
        (fun (v : (G ⧸ H) → Y) (q : G ⧸ H) ↦ shiftPerCoset q (v q)) ∘
          (MeasurableEquiv.piCongrLeft (fun _ ↦ Y) gperm) := by
      funext u q; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, gperm, shiftPerCoset]
    have hm_pi : Measurable (fun (v : (G ⧸ H) → Y) (q : G ⧸ H) ↦ shiftPerCoset q (v q)) :=
      measurable_pi_iff.mpr fun q ↦
        ((Y.continuous_restrictShift _).measurable).comp (measurable_pi_apply q)
    rw [hdecomp,
      ← Measure.map_map hm_pi (MeasurableEquiv.piCongrLeft (fun _ ↦ Y) gperm).measurable,
      Measure.infinitePi_map_piCongrLeft (fun _ : G ⧸ H ↦ nu) gperm,
      Measure.infinitePi_map_pi (fun _ : G ⧸ H ↦ nu)
        (fun q ↦ (Y.continuous_restrictShift _).measurable)]
    congr 1; funext q; exact hν_shift _
  · exact measurable_pi_iff.mpr fun q ↦
      ((Y.continuous_restrictShift _).measurable).comp (measurable_pi_apply (g • q))

private lemma freeExtensionUniformMeasure_map_subgroup {H K : Subgroup G} [Finite H] [Finite K]
    (hHK : H ≤ K) (Y : MulSubshift A H) (hY : (Y : Set (H → A)).Nonempty) :
    let YK : MulSubshift A K := freeExtensionOfLE Y hHK
    let _ : Fintype YK := Fintype.ofFinite YK
    let _ : Nonempty YK := ((freeExtensionOfLE_nonempty_iff hHK).mpr hY).to_subtype
    (freeExtensionUniformMeasure Y hY).map
        (fun x : freeExtension Y ↦ (⟨fun k : K ↦ x.1 k.1,
          mem_freeExtensionOfLE_iff.mpr fun k ↦ by
            simpa only [Subgroup.coe_mul, mul_assoc] using
              mem_freeExtension_iff.mp x.2 k.1⟩ : YK)) =
      (PMF.uniformFintype YK).toMeasure := by
  classical
  intro YK _ _
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype Y := Fintype.ofFinite Y
  let _ : Nonempty Y := hY.to_subtype
  let ζ : G ⧸ H → G := Quotient.out
  have hζ : IsLeftCosetChoice H ζ := isLeftCosetChoice_out H
  let proj : freeExtension Y → YK := fun x ↦ ⟨fun k : K ↦ x.1 k.1,
    mem_freeExtensionOfLE_iff.mpr fun k ↦ by
      simpa only [Subgroup.coe_mul, mul_assoc] using mem_freeExtension_iff.mp x.2 k.1⟩
  have hproj : Measurable proj :=
    (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k.1).comp measurable_subtype_coe).subtype_mk
  let S : Finset (G ⧸ H) := (Finset.univ : Finset K).image fun k : K ↦ (k.1 : G ⧸ H)
  have hmemS : ∀ k : K, (k.1 : G ⧸ H) ∈ S := fun k ↦
    Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  have hzq_mem : ∀ q ∈ S, ζ q ∈ K := fun q hq ↦ by
    rcases Finset.mem_image.mp hq with ⟨k, _, hk⟩
    have hmem : (ζ q)⁻¹ * k.1 ∈ H := hk ▸ hζ.mem_subgroup k.1
    rw [show ζ q = k.1 * ((ζ q)⁻¹ * k.1)⁻¹ by simp]
    exact K.mul_mem k.2 (hHK (H.inv_mem hmem))
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), PMF.uniformFintype_apply,
    freeExtensionUniformMeasure_def,
    Measure.map_map hproj (freeExtensionMeasurableEquivPi H Y).measurable,
    Measure.map_apply (hproj.comp (freeExtensionMeasurableEquivPi H Y).measurable)
      (measurableSet_singleton y)]
  let g : (S → Y) → YK := fun v ↦
    ⟨fun k : K ↦ (v ⟨(k.1 : G ⧸ H), hmemS k⟩).1 ⟨(ζ (k.1 : G ⧸ H))⁻¹ * k.1, hζ.mem_subgroup k.1⟩,
      mem_freeExtensionOfLE_iff.mpr fun k ↦ by
        let q : G ⧸ H := (k.1 : G ⧸ H)
        have hqS : q ∈ S := hmemS k
        let c : H := ⟨(ζ q)⁻¹ * k.1, hζ.mem_subgroup k.1⟩
        have hshift : (fun m : H ↦
            (v ⟨((k.1 * m.1 : G) : G ⧸ H), hmemS ⟨k.1 * m.1, K.mul_mem k.2 (hHK m.2)⟩⟩).1
              ⟨(ζ ((k.1 * m.1 : G) : G ⧸ H))⁻¹ * (k.1 * m.1), hζ.mem_subgroup _⟩) =
            mulShift c (v ⟨q, hqS⟩).1 := funext fun m ↦ by
          have hmk : ((k.1 * m.1 : G) : G ⧸ H) = q := QuotientGroup.mk_mul_of_mem k.1 m.2
          have hsub : (⟨((k.1 * m.1 : G) : G ⧸ H),
              hmemS ⟨k.1 * m.1, K.mul_mem k.2 (hHK m.2)⟩⟩ : S) = ⟨q, hqS⟩ := Subtype.ext hmk
          refine (congr_arg (fun r : S ↦ (v r).1 _) hsub).trans ?_
          dsimp only [mulShift_apply, c]; refine congrArg (v ⟨q, hqS⟩).1 (Subtype.ext ?_)
          change (ζ ((k.1 * m.1 : G) : G ⧸ H))⁻¹ * (k.1 * m.1) = (ζ q)⁻¹ * k.1 * m.1
          rw [hmk, mul_assoc]
        rw [hshift]; exact Y.mapsTo c (v ⟨q, hqS⟩).2⟩
  have hcomp : (proj ∘ freeExtensionMeasurableEquivPi H Y) = g ∘ S.restrict := by
    funext u; apply Subtype.ext; funext k
    change (freeExtensionMeasurableEquivPi H Y u : G → A) k.1 = _
    rw [coe_freeExtensionMeasurableEquivPi_apply, freeExtensionHomeomorph_apply]; rfl
  have hm_g : Measurable g := measurable_of_finite g
  rw [hcomp, Set.preimage_comp, ← Measure.map_apply (Finset.measurable_restrict S)
    ((measurableSet_singleton y).preimage hm_g), Measure.infinitePi_map_restrict]
  have hg_bij : Function.Bijective g := by
    refine ⟨fun v₁ v₂ hv ↦ funext fun q ↦ Subtype.ext <| funext fun h ↦ ?_, fun y' ↦ ?_⟩
    · let kh : K := ⟨ζ q.1 * h.1, K.mul_mem (hzq_mem q.1 q.2) (hHK h.2)⟩
      have hval := congrFun (congrArg Subtype.val hv) kh
      have hmk : (kh.1 : G ⧸ H) = q.1 := hζ.mk_mul q.1 h
      have hsub : (⟨(kh.1 : G ⧸ H), hmemS kh⟩ : S) = q := Subtype.ext hmk
      have hc : (⟨(ζ (kh.1 : G ⧸ H))⁻¹ * kh.1, hζ.mem_subgroup kh.1⟩ : H) = h := Subtype.ext <| by
        change (ζ (kh.1 : G ⧸ H))⁻¹ * (ζ q.1 * h.1) = h.1; rw [hmk, inv_mul_cancel_left]
      dsimp only [g] at hval; rwa [hsub, hc] at hval
    · refine ⟨fun q ↦ ⟨fun h : H ↦ y'.1 ⟨ζ q.1 * h.1, K.mul_mem (hzq_mem q.1 q.2) (hHK h.2)⟩, by
          simpa only [Subgroup.coe_mul] using
            mem_freeExtensionOfLE_iff.mp y'.2 ⟨ζ q.1, hzq_mem q.1 q.2⟩⟩,
        Subtype.ext <| funext fun k ↦ congrArg y'.1 (Subtype.ext (mul_inv_cancel_left _ _))⟩
  have hpre : g ⁻¹' {y} = {(Equiv.ofBijective g hg_bij).symm y} := by
    ext v; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hv ↦ ((Equiv.ofBijective g hg_bij).symm_apply_eq.mpr hv.symm).symm,
      fun hv ↦ hv ▸ (Equiv.ofBijective g hg_bij).apply_symm_apply y⟩
  rw [hpre, Measure.pi_singleton]
  have hcard : Fintype.card YK = (Fintype.card Y) ^ S.card := by
    rw [Fintype.card_congr (Equiv.ofBijective g hg_bij).symm, Fintype.card_fun, Fintype.card_coe]
  rw [hcard, Nat.cast_pow, ENNReal.inv_pow]; simp [PMF.uniformFintype_apply, Finset.prod_const]

/-- On a countable locally finite group `G`, the coset-product uniform measure
`freeExtensionUniformMeasure Y hY` attains measure-theoretic entropy `Y.topEntropy`
(equal to `(freeExtension Y).topEntropy`). -/
theorem measureEntropy_freeExtensionUniformMeasure
    [TauCeti.Group.IsLocallyFinite G] {H : Subgroup G} [Finite H]
    (Y : MulSubshift A H) (hY : (Y : Set (H → A)).Nonempty) :
    (freeExtension Y).measureEntropy (freeExtensionUniformMeasure Y hY) = Y.topEntropy := by
  classical
  obtain ⟨K, hHK, hmono, hfin, htop⟩ := exists_monotone_finite_subgroup_exhaustion H
  let F : ℕ → Finset G := fun n ↦ (Set.toFinite (K n : Set G)).toFinset
  have hmemF : ∀ n (g : G), g ∈ F n ↔ g ∈ K n := fun n _ ↦ (Set.toFinite (K n : Set G)).mem_toFinset
  have hFoelner : IsRightFoelnerSeq F :=
    isRightFoelnerSeq_of_monotone_subgroup hmono (fun _ ↦ Set.toFinite _) htop
  have hinv := isMulShiftInvariantMeasure_freeExtensionUniformMeasure Y hY
  have hterm : ∀ n,
      (freeExtension Y).finsetEntropy (freeExtensionUniformMeasure Y hY) (F n) / ((F n).card : ℝ) =
        Y.topEntropy := fun n ↦ by
    have _ : Finite (K n) := hfin n
    let _ : Fintype (K n) := Fintype.ofFinite (K n)
    have hKn : H ≤ K n := hHK.trans (hmono (Nat.zero_le n))
    let Yn : MulSubshift A (K n) := freeExtensionOfLE Y hKn
    let _ : Fintype Yn := Fintype.ofFinite Yn
    let _ : Nonempty Yn := ((freeExtensionOfLE_nonempty_iff hKn).mpr hY).to_subtype
    let proj : freeExtension Y → Yn := fun x ↦ ⟨fun k : K n ↦ x.1 k.1,
      mem_freeExtensionOfLE_iff.mpr fun k ↦ by
        simpa only [Subgroup.coe_mul, mul_assoc] using mem_freeExtension_iff.mp x.2 k.1⟩
    let eF : Yn ≃ᵐ admissibleBlocks (freeExtension Y : Set (G → A)) (F n) :=
      { toFun := fun y ↦ ⟨fun u ↦ y.1 ⟨u.1, (hmemF n u.1).mp u.2⟩, by
          obtain ⟨x, hx, hxy⟩ := exists_mem_freeExtension_restrict_eq y.2
          exact ⟨x, freeExtension_freeExtensionOfLE Y hKn ▸ hx,
            funext fun u ↦ hxy ⟨u.1, (hmemF n u.1).mp u.2⟩⟩⟩
        invFun := fun w ↦ ⟨fun k : K n ↦ w.1 ⟨k.1, (hmemF n k.1).mpr k.2⟩, by
          rcases mem_admissibleBlocks_iff.mp w.2 with ⟨x, hx, hxw⟩
          have hx'' : (fun k : K n ↦ x k.1) ∈ freeExtensionOfLE Y hKn :=
            freeExtension_restrict_mem ((freeExtension_freeExtensionOfLE Y hKn).symm ▸ hx)
          rwa [show (fun k : K n ↦ w.1 ⟨k.1, (hmemF n k.1).mpr k.2⟩) = fun k : K n ↦ x k.1 from
            funext fun k ↦ (congrFun hxw ⟨k.1, (hmemF n k.1).mpr k.2⟩).symm]⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        measurable_toFun := measurable_of_finite _, measurable_invFun := measurable_of_finite _ }
    have hfin_ent :
        (freeExtension Y).finsetEntropy (freeExtensionUniformMeasure Y hY) (F n) =
          Real.log (Nat.card (admissibleBlocks (freeExtension Y : Set (G → A)) (F n))) := by
      let B := admissibleBlocks (freeExtension Y : Set (G → A)) (F n)
      let _ : Fintype B := Fintype.ofFinite B
      let _ : Nonempty B := ⟨eF (Classical.arbitrary Yn)⟩
      let _ : Fintype A := Fintype.ofFinite A
      rw [(freeExtension Y).finsetEntropy_eq_shannonEntropyReal]
      have hproj_m : Measurable proj :=
        (measurable_pi_iff.mpr fun k ↦
          (measurable_pi_apply k.1).comp measurable_subtype_coe).subtype_mk
      have hmap_block :
          ((freeExtensionUniformMeasure Y hY).map fun (x : freeExtension Y) (u : F n) ↦ x.1 u.1) =
            (PMF.uniformFintype Yn).toMeasure.map (fun (y : Yn) (u : F n) ↦ (eF y).1 u) := by
        rw [show (fun (x : freeExtension Y) (u : F n) ↦ x.1 u.1) = (fun y : Yn ↦ (eF y).1) ∘ proj
            from rfl,
          ← Measure.map_map (measurable_of_finite _) hproj_m,
          freeExtensionUniformMeasure_map_subgroup hKn Y hY]
      rw [hmap_block, show (fun (y : Yn) (u : F n) ↦ (eF y).1 u) = Subtype.val ∘ ⇑eF from rfl,
        ← Measure.map_map measurable_subtype_coe eF.measurable]
      have heq_map : (PMF.uniformFintype Yn).toMeasure.map eF =
          (PMF.uniformFintype B).toMeasure := by
        rw [PMF.toMeasure_map eF (PMF.uniformFintype Yn) eF.measurable]; congr 1; ext w
        rw [PMF.map_apply, tsum_eq_single (eF.symm w) fun y hy ↦ by
          have : w ≠ eF y := fun h ↦ hy (eF.symm_apply_eq.mpr h).symm; simp [this],
          ite_eq_left (eF.apply_symm_apply w).symm]
        simp only [PMF.uniformFintype_apply, Fintype.card_congr eF.toEquiv]
        exact congrArg (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹) rfl
      rw [heq_map, PMF.toMeasure_map (Subtype.val : B → F n → A)
          (PMF.uniformFintype B) measurable_subtype_coe,
        InformationTheory.shannonEntropyReal_toMeasure,
        InformationTheory.pmfShannonEntropyReal_map_of_injective _ Subtype.val_injective,
        (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl,
        Nat.card_eq_fintype_card]
    have hcard_Fn : (F n).card = Nat.card (K n) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (F n) (hmemF n)]
    rw [hfin_ent, show Nat.card (admissibleBlocks (freeExtension Y : Set (G → A)) (F n)) =
      Nat.card Yn from (Nat.card_congr eF.toEquiv).symm, hcard_Fn, ← Yn.topEntropy_of_finite,
      topEntropy_freeExtensionOfLE hKn hY]
  rw [(freeExtension Y).measureEntropy_eq_iInf_of_isRightFoelnerSeq hinv hFoelner]
  simp [hterm]

end FreeExtensionUniformMeasure

/-! ### 3. Uniqueness and existence of MME for SFTs on countable locally finite groups -/

section LocallyFiniteMME

variable {A G : Type*} [Group G] [Countable G] [TauCeti.Group.IsLocallyFinite G]
  [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
  [MeasurableSpace A] [BorelSpace A]

/-- **Uniqueness of the measure of maximal entropy** (`main.tex` lines 1084--1106): for any `G`-SFT
`X` on a countable locally finite group `G` (including `X = ⊥`), any two measures of maximal entropy
`μ₁, μ₂` on `X` are equal. -/
theorem eq_of_isMeasureOfMaximalEntropy_of_isLocallyFinite {X : MulSubshift A G}
    (hXsft : X.IsOfFiniteType) {μ₁ μ₂ : Measure X}
    (hμ₁ : X.IsMeasureOfMaximalEntropy μ₁) (hμ₂ : X.IsMeasureOfMaximalEntropy μ₂) :
    μ₁ = μ₂ := by
  classical
  rcases hμ₁ with ⟨_, hinv₁, hent₁⟩
  rcases hμ₂ with ⟨_, hinv₂, hent₂⟩
  obtain ⟨H, Y, hmono, hfin, htop, hYn, hB_basis⟩ :=
    exists_exhausting_finite_subgroups_freeExtension hXsft
  let F : ℕ → Finset G := fun n ↦ (Set.toFinite (H n : Set G)).toFinset
  have hmemF : ∀ n (g : G), g ∈ F n ↔ g ∈ H n := fun n _ ↦ (Set.toFinite (H n : Set G)).mem_toFinset
  have hFoelner : IsRightFoelnerSeq F :=
    isRightFoelnerSeq_of_monotone_subgroup hmono (fun _ ↦ Set.toFinite _) htop
  have hmax_fin : ∀ (μ : Measure X) [IsProbabilityMeasure μ],
      IsMulShiftInvariantMeasure X μ → X.measureEntropy μ = X.topEntropy →
      ∀ n : ℕ, X.finsetEntropy μ (F n) =
        Real.log (Nat.card (admissibleBlocks (X : Set (G → A)) (F n))) := by
    intro μ _ _ hent n
    have hFn_ne : (F n).Nonempty := hFoelner.nonempty n
    have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr hFn_ne.card_pos
    have hge_top : X.topEntropy ≤ X.finsetEntropy μ (F n) / ((F n).card : ℝ) :=
      hent ▸ X.measureEntropy_le_div μ hFn_ne
    have htop_eq : X.topEntropy =
        Real.log (Nat.card (admissibleBlocks (X : Set (G → A)) (F n))) / ((F n).card : ℝ) := by
      have _ : Finite (H n) := hfin n
      let _ : Fintype (H n) := Fintype.ofFinite (H n)
      let _ : Fintype (Y n) := Fintype.ofFinite (Y n)
      have hcard_eq : Nat.card (admissibleBlocks (X : Set (G → A)) (F n)) = Nat.card (Y n) := by
        rw [(hYn n).2]
        refine Nat.card_congr
          { toFun := fun w ↦ ⟨fun h : H n ↦ w.1 ⟨h.1, (hmemF n h.1).mpr h.2⟩, by
              rcases mem_admissibleBlocks_iff.mp w.2 with ⟨x, hx, hxw⟩
              have hx' : (fun h : H n ↦ x h.1) ∈ Y n := freeExtension_restrict_mem hx
              rwa [show (fun h : H n ↦ w.1 ⟨h.1, (hmemF n h.1).mpr h.2⟩) = fun h : H n ↦ x h.1
                from funext fun h ↦ (congrFun hxw ⟨h.1, (hmemF n h.1).mpr h.2⟩).symm]⟩
            invFun := fun y ↦ ⟨fun u ↦ y.1 ⟨u.1, (hmemF n u.1).mp u.2⟩, by
              obtain ⟨x, hx, hxy⟩ := exists_mem_freeExtension_restrict_eq y.2
              exact ⟨x, hx, funext fun u ↦ hxy ⟨u.1, (hmemF n u.1).mp u.2⟩⟩⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      have hcard_Fn : (F n).card = Nat.card (H n) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (F n) (hmemF n)]
      by_cases hXne : (X : Set (G → A)).Nonempty
      · have hYne : ((Y n : MulSubshift A (H n)) : Set (H n → A)).Nonempty :=
          freeExtension_nonempty_iff.mp ((hYn n).2 ▸ hXne)
        rw [(hYn n).2, topEntropy_freeExtension hYne, (Y n).topEntropy_of_finite,
          ← (hYn n).2, hcard_eq, hcard_Fn]
      · have hXbot : X = ⊥ := MulSubshift.coe_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hXne)
        subst hXbot; simp
    rw [htop_eq] at hge_top
    exact le_antisymm (X.finsetEntropy_le_log_card μ (F n))
      ((div_le_div_iff_of_pos_right hFn_pos).mp hge_top)
  let subCyl (n : ℕ) (y : Y n) : Set X := {x : X | ∀ h : H n, x.1 h.1 = y.1 h}
  let B : Set (Set X) := {S : Set X | ∃ (n : ℕ) (y : Y n), S = subCyl n y}
  let C : Set (Set X) := insert ∅ B
  have hsubCyl_eq : ∀ (n : ℕ) (y : Y n), μ₁ (subCyl n y) = μ₂ (subCyl n y) := fun n y ↦ by
    let w : F n → A := fun u ↦ y.1 ⟨u.1, (hmemF n u.1).mp u.2⟩
    have hw : w ∈ admissibleBlocks (X : Set (G → A)) (F n) := by
      obtain ⟨x, hx, hxy⟩ := exists_mem_freeExtension_restrict_eq y.2
      exact ⟨x, (hYn n).2.symm ▸ hx, funext fun u ↦ hxy ⟨u.1, (hmemF n u.1).mp u.2⟩⟩
    have hset : subCyl n y = {x : X | (fun u : F n ↦ x.1 u.1) = w} := by
      ext x; simp only [subCyl, Set.mem_ofPred_eq, funext_iff, w]
      exact ⟨fun hx u ↦ hx ⟨u.1, (hmemF n u.1).mp u.2⟩, fun hx h ↦ hx ⟨h.1, (hmemF n h.1).mpr h.2⟩⟩
    rw [hset]
    exact ((X.finsetEntropy_eq_log_card_iff μ₁ (F n)).mp (hmax_fin μ₁ hinv₁ hent₁ n) w hw).trans
      ((X.finsetEntropy_eq_log_card_iff μ₂ (F n)).mp (hmax_fin μ₂ hinv₂ hent₂ n) w hw).symm
  have hC_pi : IsPiSystem C := by
    rintro S₁ (rfl | ⟨n₁, y₁, rfl⟩) S₂ (rfl | ⟨n₂, y₂, rfl⟩) hne
    · simp at hne
    · simp at hne
    · simp at hne
    · obtain ⟨x₀, hx₀₁, hx₀₂⟩ := hne
      rcases le_total n₁ n₂ with hle | hle
      · refine Or.inr ⟨n₂, y₂, ?_⟩
        ext x; simp only [Set.mem_inter_iff, subCyl, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun u ↦ (h ⟨u.1, hmono hle u.2⟩).trans <|
          (hx₀₂ ⟨u.1, hmono hle u.2⟩).symm.trans (hx₀₁ u), h⟩⟩
      · refine Or.inr ⟨n₁, y₁, ?_⟩
        ext x; simp only [Set.mem_inter_iff, subCyl, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun u ↦ (h ⟨u.1, hmono hle u.2⟩).trans <|
          (hx₀₁ ⟨u.1, hmono hle u.2⟩).symm.trans (hx₀₂ u)⟩⟩
  have _ : SecondCountableTopology A := Finite.toSecondCountableTopology
  have _ : SecondCountableTopology X :=
    (Topology.IsInducing.subtypeVal :
      Topology.IsInducing (Subtype.val : X → G → A)).secondCountableTopology
  have hgen : (inferInstance : MeasurableSpace X) = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun S hS ↦ ?_)
    · rw [BorelSpace.measurable_eq (α := X), hB_basis.borel_eq_generateFrom]
      exact MeasurableSpace.generateFrom_mono (Set.subset_insert ∅ B)
    · rcases hS with rfl | ⟨n, y, rfl⟩
      · exact MeasurableSet.empty
      · exact (hB_basis.isOpen ⟨n, y, rfl⟩).measurableSet
  refine ext_of_generate_finite C hgen hC_pi (fun S hS ↦ ?_) (by simp)
  rcases hS with rfl | ⟨n, y, rfl⟩
  · simp
  · exact hsubCyl_eq n y

/-- **Lemma 4.20 (Theorem II(a) => II(e), existence and uniqueness of the measure of maximal
entropy, `main.tex` lines 1084--1106)**: every nonempty `G`-SFT `X` on a countable locally finite
group `G` admits a unique measure of maximal entropy. -/
theorem existsUnique_isMeasureOfMaximalEntropy_of_isLocallyFinite
    {X : MulSubshift A G} (hXsft : X.IsOfFiniteType) (hXne : (X : Set (G → A)).Nonempty) :
    ∃! μ : Measure X, X.IsMeasureOfMaximalEntropy μ := by
  obtain ⟨F, Y, _, hXY⟩ := exists_finset_freeExtension hXsft
  let H : Subgroup G := Subgroup.closure (F : Set G)
  have _ : Finite H := TauCeti.Group.IsLocallyFinite.finite_closure_finset F
  have hYne : (Y : Set (H → A)).Nonempty := freeExtension_nonempty_iff.mp (hXY ▸ hXne)
  let μ₀ : Measure (freeExtension Y) := freeExtensionUniformMeasure Y hYne
  let e : freeExtension Y ≃ᵐ X :=
    { toFun := fun x ↦ ⟨x.1, hXY ▸ x.2⟩, invFun := fun x ↦ ⟨x.1, hXY ▸ x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      measurable_toFun :=
        ((continuous_subtype_val :
          Continuous (Subtype.val : freeExtension Y → G → A)).subtype_mk _).measurable
      measurable_invFun :=
        ((continuous_subtype_val : Continuous (Subtype.val : X → G → A)).subtype_mk _).measurable }
  let μ : Measure X := μ₀.map e
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have hμ_inv : IsMulShiftInvariantMeasure X μ := by
    subst hXY; simpa [μ, e] using isMulShiftInvariantMeasure_freeExtensionUniformMeasure Y hYne
  have hμ_ent : X.measureEntropy μ = X.topEntropy := by
    subst hXY
    simpa [μ, e] using
      (measureEntropy_freeExtensionUniformMeasure Y hYne).trans (topEntropy_freeExtension hYne).symm
  exact ⟨μ, ⟨hμ_prob, hμ_inv, hμ_ent⟩, fun _ hν ↦
    eq_of_isMeasureOfMaximalEntropy_of_isLocallyFinite hXsft hν ⟨hμ_prob, hμ_inv, hμ_ent⟩⟩

end LocallyFiniteMME

section EmptySFTCounterexample

/-- **Empty-SFT counterexample (`main.tex` lines 72, 265, 380, 946, 1085)**: for every group `G`,
the empty subshift `(⊥ : MulSubshift Bool G)` is of finite type yet admits no measure of maximal
entropy because an empty measurable space supports no probability measure. -/
theorem not_exists_isMeasureOfMaximalEntropy_bot (G : Type*) [Group G] :
    (⊥ : MulSubshift Bool G).IsOfFiniteType ∧
      ¬ ∃ μ : Measure (⊥ : MulSubshift Bool G),
        (⊥ : MulSubshift Bool G).IsMeasureOfMaximalEntropy μ := by
  refine ⟨MulSubshift.isOfFiniteType_bot, fun ⟨μ, hμ⟩ ↦ ?_⟩
  have _ : IsProbabilityMeasure μ := (MulSubshift.isMeasureOfMaximalEntropy_iff.mp hμ).1
  have huniv : (Set.univ : Set (⊥ : MulSubshift Bool G)) = ∅ :=
    Set.univ_eq_empty_iff.mpr ⟨fun x ↦ MulSubshift.notMem_bot x.1 x.2⟩
  have h1 : μ Set.univ = 1 := measure_univ
  rw [huniv, measure_empty] at h1; exact zero_ne_one h1

end EmptySFTCounterexample

/-! ### 4. Concrete witnesses on `Bool`, `Multiplicative (ZMod 2)`, and direct sums -/

section Witnesses

/-- Concrete counterexample to the printed `\bigcap` symbol in `main.tex` line 1078 on `Bool` and
`Multiplicative (ZMod 2)`: for `H = ⊤`, `Y = ⊤`, `X = freeExtension Y`, `F = {1}`, and `w = false`,
the cylinder `{x : X | ∀ g ∈ F, x.1 g = w g}` is nonempty while the intersection over all `y : Y`
agreeing with `w` on `F` is empty. -/
theorem not_cylinder_eq_biInter_subgroup_cylinders_bool_zmod_two :
    let G := Multiplicative (ZMod 2)
    let H : Subgroup G := ⊤
    let Y : MulSubshift Bool H := ⊤
    let X : MulSubshift Bool G := freeExtension Y
    let F : Finset G := {1}
    let w : G → Bool := fun _ ↦ false
    have hFH : (F : Set G) ⊆ H := fun _ _ ↦ Subgroup.mem_top _
    {x : X | ∀ g ∈ F, x.1 g = w g} ≠
      ⋂ (y : Y) (_ : ∀ g : G, (hg : g ∈ F) → y.1 ⟨g, hFH hg⟩ = w g),
        {x : X | ∀ h : H, x.1 h.1 = y.1 h} := by
  intro G H Y X F w hFH heq
  let x₀ : X := ⟨w, mem_freeExtension_iff.mpr fun _ ↦ MulSubshift.mem_top _⟩
  have hx₀ : x₀ ∈ {x : X | ∀ g ∈ F, x.1 g = w g} := fun _ _ ↦ rfl
  rw [heq, Set.mem_iInter₂] at hx₀
  let g₁ : G := Multiplicative.ofAdd (1 : ZMod 2)
  have hg₁_ne : g₁ ≠ 1 := fun h ↦ by have h0 := congrArg Multiplicative.toAdd h; simp [g₁] at h0
  let y₁ : Y := ⟨fun h : H ↦ decide (h.1 = g₁), MulSubshift.mem_top _⟩
  have hy₁ : ∀ g : G, (hg : g ∈ F) → y₁.1 ⟨g, hFH hg⟩ = w g := fun g hg ↦ by
    rcases Finset.mem_singleton.mp hg with rfl; exact decide_eq_false hg₁_ne.symm
  have hval := hx₀ y₁ hy₁ ⟨g₁, Subgroup.mem_top g₁⟩
  simp [x₀, w, y₁] at hval

/-- Concrete finite-group witness on `Bool` and `Multiplicative (ZMod 2)`: the full binary shift has
a unique measure of maximal entropy, with strictly positive entropy `Real.log 2`. -/
theorem existsUnique_mme_top_bool_zmod_two :
    ∃! μ : Measure (⊤ : MulSubshift Bool (Multiplicative (ZMod 2))),
      (⊤ : MulSubshift Bool (Multiplicative (ZMod 2))).IsMeasureOfMaximalEntropy μ ∧
        0 < (⊤ : MulSubshift Bool (Multiplicative (ZMod 2))).measureEntropy μ := by
  have _ : TauCeti.Group.IsLocallyFinite (Multiplicative (ZMod 2)) :=
    TauCeti.Group.IsLocallyFinite.of_finite
  let X : MulSubshift Bool (Multiplicative (ZMod 2)) := ⊤
  obtain ⟨μ, hμ, huniq⟩ := existsUnique_isMeasureOfMaximalEntropy_of_isLocallyFinite
    (X := X) MulSubshift.isOfFiniteType_top ⟨fun _ ↦ false, trivial⟩
  refine ⟨μ, ⟨hμ, ?_⟩, fun ν ⟨hν, _⟩ ↦ huniq ν hν⟩
  rw [hμ.2.2, topEntropy_top_bool_multiplicative_zmod_two]; exact Real.log_pos one_lt_two

/-- Concrete infinite countable locally finite group witness: `Multiplicative (ℕ →₀ ZMod 2)` is an
infinite countable locally finite group whose full binary shift admits a unique measure of maximal
entropy, with strictly positive entropy `Real.log 2`. -/
theorem existsUnique_mme_top_bool_finsupp_zmod_two :
    Infinite (Multiplicative (ℕ →₀ ZMod 2)) ∧
      Countable (Multiplicative (ℕ →₀ ZMod 2)) ∧
      TauCeti.Group.IsLocallyFinite (Multiplicative (ℕ →₀ ZMod 2)) ∧
      ∃! μ : Measure (⊤ : MulSubshift Bool (Multiplicative (ℕ →₀ ZMod 2))),
        (⊤ : MulSubshift Bool (Multiplicative (ℕ →₀ ZMod 2))).IsMeasureOfMaximalEntropy μ ∧
          0 < (⊤ : MulSubshift Bool (Multiplicative (ℕ →₀ ZMod 2))).measureEntropy μ := by
  have hinf : Infinite (Multiplicative (ℕ →₀ ZMod 2)) :=
    Infinite.of_injective (fun n : ℕ ↦ Multiplicative.ofAdd (Finsupp.single n (1 : ZMod 2)))
      fun m n h ↦ by
        have h' := congrArg (fun g : Multiplicative (ℕ →₀ ZMod 2) ↦ Multiplicative.toAdd g m) h
        simp only [toAdd_ofAdd, Finsupp.single_apply] at h'
        by_contra hne; rw [ite_eq_right (Ne.symm hne)] at h'; simp at h'
  have hcnt : Countable (Multiplicative (ℕ →₀ ZMod 2)) :=
    Multiplicative.toAdd.countable_iff.mpr inferInstance
  have htor : IsAddTorsion (ℕ →₀ ZMod 2) := fun f ↦ by
    rw [← isOfFinOrder_ofAdd_iff, isOfFinOrder_iff_pow_eq_one]
    refine ⟨2, by decide, Multiplicative.toAdd.injective ?_⟩
    ext n; simp only [toAdd_pow, toAdd_ofAdd, toAdd_one, Finsupp.coe_smul, Pi.smul_apply,
      Finsupp.coe_zero, Pi.zero_apply]
    rw [nsmul_eq_mul 2 (f n), show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
  have hloc : TauCeti.Group.IsLocallyFinite (Multiplicative (ℕ →₀ ZMod 2)) :=
    TauCeti.Group.isLocallyFinite_multiplicative_iff.mpr htor
  let X : MulSubshift Bool (Multiplicative (ℕ →₀ ZMod 2)) := ⊤
  obtain ⟨μ, hμ, huniq⟩ := existsUnique_isMeasureOfMaximalEntropy_of_isLocallyFinite
    (X := X) MulSubshift.isOfFiniteType_top ⟨fun _ ↦ false, trivial⟩
  have hpos : 0 < X.measureEntropy μ := by
    rw [hμ.2.2, MulSubshift.topEntropy_top, Nat.card_eq_fintype_card, Fintype.card_bool]
    norm_num; exact Real.log_pos one_lt_two
  exact ⟨hinf, hcnt, hloc, μ, ⟨hμ, hpos⟩, fun ν ⟨hν, _⟩ ↦ huniq ν hν⟩

/-- Concrete proper-SFT witness on the infinite countable locally finite group
`Multiplicative (ℕ →₀ ZMod 2)`: extending `constBoolSubshift H` from the two-element subgroup `H`
generated by `Finsupp.single 0 1` yields a proper nonempty SFT `⊥ < X < ⊤` with positive entropy
`Real.log 2 / 2` and a unique measure of maximal entropy. -/
theorem existsUnique_mme_proper_sft_finsupp_zmod_two :
    ∃ X : MulSubshift Bool (Multiplicative (ℕ →₀ ZMod 2)),
      ⊥ < X ∧ X < ⊤ ∧ X.IsOfFiniteType ∧ X.topEntropy = Real.log 2 / 2 ∧
        ∃! μ : Measure X, X.IsMeasureOfMaximalEntropy μ := by
  obtain ⟨_, hcnt, hloc, _⟩ := existsUnique_mme_top_bool_finsupp_zmod_two
  let φ : Multiplicative (ZMod 2) →* Multiplicative (ℕ →₀ ZMod 2) :=
    { toFun := fun z ↦ Multiplicative.ofAdd (Finsupp.single 0 (Multiplicative.toAdd z))
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [Finsupp.single_add] }
  have hφ_inj : Function.Injective φ := fun a b h ↦ Multiplicative.toAdd.injective <| by
    simpa [φ] using congrArg (fun g : Multiplicative (ℕ →₀ ZMod 2) ↦ Multiplicative.toAdd g 0) h
  let H : Subgroup (Multiplicative (ℕ →₀ ZMod 2)) := φ.range
  let _ : Fintype H := Fintype.ofFinite H
  let Y : MulSubshift Bool H := constBoolSubshift H
  have hYne : (Y : Set (H → Bool)).Nonempty :=
    ⟨fun _ ↦ false, mem_constBoolSubshift_iff.mpr fun _ _ ↦ rfl⟩
  have hYsft : Y.IsOfFiniteType :=
    (show Y.HasWindow Finset.univ from
      ⟨forbiddenPatterns (Y : Set (H → Bool)), fun _ _ ↦ Finset.subset_univ _,
        Y.ofForbidden_forbiddenPatterns.symm⟩).isOfFiniteType
  let X : MulSubshift Bool (Multiplicative (ℕ →₀ ZMod 2)) := freeExtension Y
  have hXne : (X : Set (Multiplicative (ℕ →₀ ZMod 2) → Bool)).Nonempty :=
    freeExtension_nonempty_iff.mpr hYne
  have hbot : ⊥ < X := bot_lt_iff_ne_bot.mpr (MulSubshift.coe_nonempty.mp hXne)
  let g₀ : Multiplicative (ℕ →₀ ZMod 2) := φ (Multiplicative.ofAdd (1 : ZMod 2))
  have hg₀_ne : g₀ ≠ 1 := fun h ↦ by
    have h1 := hφ_inj (h.trans φ.map_one.symm)
    have h0 := congrArg Multiplicative.toAdd h1; simp at h0
  have htop : X < ⊤ := lt_top_iff_ne_top.mpr fun heq ↦ by
    let delta : Multiplicative (ℕ →₀ ZMod 2) → Bool := fun g ↦ decide (g = 1)
    have hdelta : delta ∈ X := heq ▸ MulSubshift.mem_top delta
    have h01 := mem_constBoolSubshift_iff.mp (freeExtension_restrict_mem hdelta) 1
      ⟨g₀, ⟨Multiplicative.ofAdd 1, rfl⟩⟩
    exact Bool.false_ne_true
      ((decide_eq_false hg₀_ne).symm.trans (h01.symm.trans (by simp [delta])))
  have hHcard : Nat.card H = 2 := by
    have hbij : Function.Bijective φ.rangeRestrict :=
      ⟨fun a b h ↦ hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
    rw [← Nat.card_congr (Equiv.ofBijective φ.rangeRestrict hbij), Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, ZMod.card 2]
  have hY_sub : (Y : Set (H → Bool)) = {fun _ ↦ false, fun _ ↦ true} := by
    ext y; rw [SetLike.mem_coe, mem_constBoolSubshift_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> intro _ _ <;> rfl⟩
    cases h1 : y 1
    · exact Or.inl (funext fun h ↦ (hy h 1).trans h1)
    · exact Or.inr (funext fun h ↦ (hy h 1).trans h1)
  have hYcard : Nat.card Y = 2 := by
    change Nat.card (Y : Set (H → Bool)) = 2
    rw [hY_sub, Nat.card_coe_set_eq,
      Set.ncard_pair fun h ↦ Bool.false_ne_true (congrFun h 1)]
  have hXent : X.topEntropy = Real.log 2 / 2 := by
    rw [topEntropy_freeExtension hYne, Y.topEntropy_of_finite, hYcard, hHcard]; norm_num
  exact ⟨X, hbot, htop, isOfFiniteType_freeExtension hYsft, hXent,
    existsUnique_isMeasureOfMaximalEntropy_of_isLocallyFinite
      (isOfFiniteType_freeExtension hYsft) hXne⟩

end Witnesses

end Papers.arxiv_2304_07582
