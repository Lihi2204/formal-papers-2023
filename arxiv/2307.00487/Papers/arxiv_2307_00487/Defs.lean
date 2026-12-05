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

public import PaperLib.Topology.GeneralizedOpen.AOpen
public import PaperLib.Topology.Sets.IdealTopology.ThetaOpen
public import PaperLib.Topology.SelectionPrinciples.Basic
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Generalized Open Sets, Semi-Regularity, and Variants of Hurewicz Topological Spaces

Foundational definitions and preliminary equivalences for $\theta$-Hurewicz, $\alpha$-Hurewicz,
semi-Hurewicz, mildly Hurewicz, nearly Hurewicz, almost Hurewicz, and $\theta$-almost Hurewicz
topological spaces on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2307_00487.isAlphaOpen_iff_exists_isOpen`,
  `Papers.arxiv_2307_00487.isAlphaClosed_iff_closure_interior_closure_subset`,
  `Papers.arxiv_2307_00487.isSemiOpen_iff_exists_isOpen`,
  `Papers.arxiv_2307_00487.isSemiClosed_iff_semiClosure_eq` — equivalent characterizations of
  $\alpha$-open, $\alpha$-closed, semi-open, and semi-closed subsets.
- `Papers.arxiv_2307_00487.isThetaOpen_of_isClopen`,
  `Papers.arxiv_2307_00487.alphaTopology`,
  `Papers.arxiv_2307_00487.alphaTopology_le`,
  `Papers.arxiv_2307_00487.IsAlphaCompactSpace`,
  `Papers.arxiv_2307_00487.IsThetaCompactSpace` — generalized openness hierarchy, the Njåstad
  $\alpha$-topology $\tau_\alpha$, $\alpha$-compactness, and $\theta$-compactness.
- `Papers.arxiv_2307_00487.IsDorsettSemiregularSpace`,
  `Papers.arxiv_2307_00487.isDorsettSemiregularSpace_iff_exists_semiClosure_subset` —
  Dorsett semi-regularity ($s$-regularity) and its semi-closure neighborhood characterization.
- `Papers.arxiv_2307_00487.IsHurewiczSpace`,
  `Papers.arxiv_2307_00487.IsSemiHurewiczSpace`,
  `Papers.arxiv_2307_00487.IsAlphaHurewiczSpace`,
  `Papers.arxiv_2307_00487.IsThetaHurewiczSpace`,
  `Papers.arxiv_2307_00487.IsMildlyHurewiczSpace`,
  `Papers.arxiv_2307_00487.IsNearlyHurewiczSpace`,
  `Papers.arxiv_2307_00487.IsAlmostHurewiczSpace`,
  `Papers.arxiv_2307_00487.IsThetaAlmostHurewiczSpace` — Hurewicz covering variants and their
  implication chain.
- `Papers.arxiv_2307_00487.HasUFinSelection`,
  `Papers.arxiv_2307_00487.isHurewiczSpace_iff_hasUnionFinSelection`,
  `Papers.arxiv_2307_00487.isMildlyHurewiczSpace_iff_hasUnionFinSelection`,
  `Papers.arxiv_2307_00487.isThetaHurewiczSpace_iff_hasUnionFinSelection`,
  `Papers.arxiv_2307_00487.isAlphaHurewiczSpace_iff_hasUnionFinSelection`,
  `Papers.arxiv_2307_00487.IsSemiHurewiczSpace.hasUnionFinSelection`,
  `Papers.arxiv_2307_00487.isHurewiczSpace_iff_hasUFinSelection`,
  `Papers.arxiv_2307_00487.isMildlyHurewiczSpace_iff_hasUFinSelection`,
  `Papers.arxiv_2307_00487.isThetaHurewiczSpace_iff_hasUFinSelection`,
  `Papers.arxiv_2307_00487.isAlphaHurewiczSpace_iff_hasUFinSelection`,
  `Papers.arxiv_2307_00487.isSemiHurewiczSpace_iff_hasUFinSelection` — selection-principle
  formulations $U_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$ via both canonical
  `Topology.HasUnionFinSelection` and sequential `HasUFinSelection`.

## Source correspondence

- Source file —
  `ON_theta-HUREWICZ_AND_alpha-HUREWICZ_TOPOLOGICAL_SPACES.tex`
  (`arXiv:2307.00487v1`)
- Section 1 classical Hurewicz property, $\sigma$-compactness, and Lindelöfness (lines 70--72) —
  `IsHurewiczSpace`, `isHurewiczSpace_of_sigmaCompactSpace`, `IsHurewiczSpace.lindelofSpace`.
- Section 1 generalized open sets and hierarchy (lines 83--93) —
  `isAlphaOpen_iff_exists_isOpen`, `isAlphaClosed_iff_closure_interior_closure_subset`,
  `isSemiOpen_iff_exists_isOpen`, `isSemiClosed_iff_semiClosure_eq`,
  `isThetaOpen_of_isClopen`, `IsAlphaCompactSpace`, `IsThetaCompactSpace`.
- Section 1 semi-regularity and Lemma 1.1 (lines 94--99) —
  `IsDorsettSemiregularSpace`, `isDorsettSemiregularSpace_iff_exists_semiClosure_subset`.
- Section 1 Definition 1.2 of semi-Hurewicz, mildly Hurewicz, $\theta$-Hurewicz, and
  $\alpha$-Hurewicz spaces and implications (lines 102--114) —
  `IsSemiHurewiczSpace`, `IsMildlyHurewiczSpace`, `IsThetaHurewiczSpace`, `IsAlphaHurewiczSpace`,
  `IsSemiHurewiczSpace.isAlphaHurewiczSpace`, `IsAlphaHurewiczSpace.isHurewiczSpace`,
  `IsHurewiczSpace.isThetaHurewiczSpace`, `IsThetaHurewiczSpace.isMildlyHurewiczSpace`,
  `HasUFinSelection`, `isHurewiczSpace_iff_hasUnionFinSelection`,
  `isMildlyHurewiczSpace_iff_hasUnionFinSelection`,
  `isThetaHurewiczSpace_iff_hasUnionFinSelection`,
  `isAlphaHurewiczSpace_iff_hasUnionFinSelection`, `IsSemiHurewiczSpace.hasUnionFinSelection`,
  `isHurewiczSpace_iff_hasUFinSelection`,
  `isMildlyHurewiczSpace_iff_hasUFinSelection`, `isThetaHurewiczSpace_iff_hasUFinSelection`,
  `isAlphaHurewiczSpace_iff_hasUFinSelection`, `isSemiHurewiczSpace_iff_hasUFinSelection`.
- Section 2 topologies $\tau_\theta$ and $\tau_\alpha$ and equivalence with Hurewicz (lines
  119--130) — `alphaTopology`, `isOpen_alphaTopology_iff`, `alphaTopology_le`,
  `isThetaHurewiczSpace_iff_thetaTopology`, `isAlphaHurewiczSpace_iff_alphaTopology`,
  `isSemiHurewiczSpace_of_countable`, `isAlphaHurewiczSpace_of_countable`,
  `isThetaHurewiczSpace_of_countable`.
- Section 2 nearly Hurewicz, almost Hurewicz, and Theorem 2.5 (lines
  146--157) — `IsNearlyHurewiczSpace`, `IsAlmostHurewiczSpace`,
  `IsHurewiczSpace.isNearlyHurewiczSpace`, `IsNearlyHurewiczSpace.isAlmostHurewiczSpace`,
  `IsAlmostHurewiczSpace.isThetaHurewiczSpace`.
- Section 3 generalized continuity predicates (lines 303--313) —
  `IsAlphaContinuous`, `IsAlphaIrresolute`, `IsAlphaOpenMap`, `IsStronglyAlphaOpenMap`,
  `IsThetaContinuous`, `IsStronglyThetaContinuous`.
- Section 4 concluding remark on Veličko $\theta$-closure and $\theta$-almost Hurewicz spaces
  (lines 434--437) — `IsThetaAlmostHurewiczSpace`,
  `IsAlmostHurewiczSpace.isThetaAlmostHurewiczSpace`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2307_00487

open Filter PaperLib.TopologicalSpace Set TopologicalSpace

/-! ### Section 1: Generalized open sets and the $\alpha$-topology -/

section GeneralizedOpenSets

variable {X : Type*} [TopologicalSpace X]

/-- Every clopen subset of a topological space is $\theta$-open. -/
theorem isThetaOpen_of_isClopen {A : Set X} (hA : IsClopen A) : IsThetaOpen A :=
  isThetaOpen_iff.mpr fun _ hx ↦ ⟨A, hA.isOpen, hx, hA.isClosed.closure_eq.le⟩

/-- A subset $A \subseteq X$ is $\alpha$-open if and only if there exists an open set
$B \subseteq X$ such that $B \subseteq A \subseteq \mathrm{int}(\overline{B})$. -/
theorem isAlphaOpen_iff_exists_isOpen {A : Set X} :
    IsAlphaOpen A ↔ ∃ B : Set X, IsOpen B ∧ B ⊆ A ∧ A ⊆ interior (closure B) := by
  rw [isAlphaOpen_iff]
  exact ⟨fun hA ↦ ⟨interior A, isOpen_interior, interior_subset, hA⟩,
    fun ⟨B, hB, hBA, hA⟩ ↦ hA.trans (interior_mono (closure_mono (interior_maximal hBA hB)))⟩

/-- A subset $A \subseteq X$ is $\alpha$-closed if and only if
$\overline{\mathrm{int}(\overline{A})} \subseteq A$. -/
theorem isAlphaClosed_iff_closure_interior_closure_subset {A : Set X} :
    IsAlphaClosed A ↔ closure (interior (closure A)) ⊆ A := by
  rw [isAlphaClosed_iff, isAlphaOpen_iff, interior_compl, closure_compl, interior_compl,
    compl_subset_compl]

/-- A subset $A \subseteq X$ is semi-open if and only if there exists an open set $B \subseteq X$
such that $B \subseteq A \subseteq \overline{B}$. -/
theorem isSemiOpen_iff_exists_isOpen {A : Set X} :
    IsSemiOpen A ↔ ∃ B : Set X, IsOpen B ∧ B ⊆ A ∧ A ⊆ closure B := by
  rw [isSemiOpen_iff]
  exact ⟨fun hA ↦ ⟨interior A, isOpen_interior, interior_subset, hA⟩,
    fun ⟨B, hB, hBA, hA⟩ ↦ hA.trans (closure_mono (interior_maximal hBA hB))⟩

/-- If $A \subseteq X$ is semi-closed, then its semi-closure equals $A$. -/
theorem IsSemiClosed.semiClosure_eq {A : Set X} (hA : IsSemiClosed A) : semiClosure A = A :=
  Subset.antisymm (semiClosure_minimal Subset.rfl hA) subset_semiClosure

/-- A subset $A \subseteq X$ is semi-closed if and only if $\mathrm{scl}(A) = A$. -/
theorem isSemiClosed_iff_semiClosure_eq {A : Set X} :
    IsSemiClosed A ↔ semiClosure A = A :=
  ⟨IsSemiClosed.semiClosure_eq, fun h ↦ h ▸ isSemiClosed_semiClosure⟩

/-- The empty set is $\alpha$-open. -/
theorem isAlphaOpen_empty : IsAlphaOpen (∅ : Set X) :=
  isOpen_empty.isAlphaOpen

/-- The whole space `Set.univ` is $\alpha$-open. -/
theorem isAlphaOpen_univ : IsAlphaOpen (univ : Set X) :=
  isOpen_univ.isAlphaOpen

/-- The intersection of two $\alpha$-open sets is $\alpha$-open. -/
theorem isAlphaOpen_inter {A B : Set X} (hA : IsAlphaOpen A) (hB : IsAlphaOpen B) :
    IsAlphaOpen (A ∩ B) := by
  rw [isAlphaOpen_iff, interior_inter]
  refine (inter_subset_inter hA hB).trans
    (interior_maximal ?_ (isOpen_interior.inter isOpen_interior))
  have h1 : interior (closure (interior A)) ∩ interior (closure (interior B)) ⊆
      closure (interior (closure (interior A)) ∩ interior B) :=
    (inter_subset_inter_right _ interior_subset).trans isOpen_interior.inter_closure
  have h2 : interior (closure (interior A)) ∩ interior B ⊆
      closure (interior A ∩ interior B) := by
    rw [inter_comm]
    refine (inter_subset_inter_right _ interior_subset).trans ?_
    simpa only [inter_comm] using isOpen_interior.inter_closure
  exact h1.trans (closure_minimal h2 isClosed_closure)

/-- The union of two $\alpha$-open sets is $\alpha$-open. -/
theorem isAlphaOpen_union {A B : Set X} (hA : IsAlphaOpen A) (hB : IsAlphaOpen B) :
    IsAlphaOpen (A ∪ B) := by
  rw [← sUnion_pair A B]
  refine IsAlphaOpen.sUnion ?_
  rintro U (rfl | rfl)
  · exact hA
  · exact hB

/-- The union of two $\theta$-open sets is $\theta$-open. -/
theorem isThetaOpen_union {A B : Set X} (hA : IsThetaOpen A) (hB : IsThetaOpen B) :
    IsThetaOpen (A ∪ B) := by
  rw [← sUnion_pair A B]
  refine isThetaOpen_sUnion ?_
  rintro U (rfl | rfl)
  · exact hA
  · exact hB

/-- An indexed union of $\theta$-open sets is $\theta$-open. -/
theorem isThetaOpen_iUnion {ι : Sort*} {s : ι → Set X} (hs : ∀ i, IsThetaOpen (s i)) :
    IsThetaOpen (⋃ i, s i) :=
  sUnion_range s ▸ isThetaOpen_sUnion (forall_mem_range.2 hs)

/-- An indexed union of $\alpha$-open sets is $\alpha$-open. -/
theorem isAlphaOpen_iUnion {ι : Sort*} {s : ι → Set X} (hs : ∀ i, IsAlphaOpen (s i)) :
    IsAlphaOpen (⋃ i, s i) :=
  sUnion_range s ▸ IsAlphaOpen.sUnion (forall_mem_range.2 hs)

end GeneralizedOpenSets

section AlphaTopology

variable (X : Type*) [t : TopologicalSpace X]

/-- Njåstad's $\alpha$-topology $\tau_\alpha$ on $X$, whose open sets are the $\alpha$-open subsets
of $(X, \tau)$. -/
@[instance_reducible]
def alphaTopology : TopologicalSpace X where
  IsOpen := IsAlphaOpen
  isOpen_univ := isAlphaOpen_univ
  isOpen_inter _ _ := isAlphaOpen_inter
  isOpen_sUnion _ := IsAlphaOpen.sUnion

theorem alphaTopology_def :
    @alphaTopology X t =
      { IsOpen := IsAlphaOpen
        isOpen_univ := isAlphaOpen_univ
        isOpen_inter := fun _ _ ↦ isAlphaOpen_inter
        isOpen_sUnion := fun _ ↦ IsAlphaOpen.sUnion } := by
  rfl

variable {X} in
/-- A set is open in `alphaTopology X` if and only if it is $\alpha$-open in $X$. -/
@[simp, grind =]
theorem isOpen_alphaTopology_iff {U : Set X} :
    @IsOpen X (alphaTopology X) U ↔ IsAlphaOpen U :=
  Iff.rfl

/-- The $\alpha$-topology $\tau_\alpha$ is finer than the original topology $\tau$
($\tau \subseteq \tau_\alpha$, i.e., `alphaTopology X ≤ t` in Mathlib's order on topologies). -/
theorem alphaTopology_le :
    @alphaTopology X t ≤ t :=
  fun _ hU ↦ hU.isAlphaOpen

/-- The $\theta$-topology $\tau_\theta$ is coarser than $\tau$, which is coarser than $\tau_\alpha$
($\tau_\theta \subseteq \tau \subseteq \tau_\alpha$). -/
theorem alphaTopology_le_thetaTopology :
    @alphaTopology X t ≤ @thetaTopology X t :=
  (alphaTopology_le X).trans (le_thetaTopology X)

end AlphaTopology

/-! ### Section 1: $\alpha$-compactness, $\theta$-compactness, and Dorsett semi-regularity -/

section CompactAndSemiregular

variable (X : Type*) [TopologicalSpace X]

/-- A topological space $X$ is **$\alpha$-compact** (Maheshwari--Thakur 1985) if every $\alpha$-open
cover of $X$ admits a finite subcover. -/
def IsAlphaCompactSpace : Prop :=
  ∀ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, IsAlphaOpen A) → ⋃₀ 𝒜 = univ →
    ∃ ℬ : Set (Set X), ℬ ⊆ 𝒜 ∧ ℬ.Finite ∧ ⋃₀ ℬ = univ

theorem isAlphaCompactSpace_def :
    IsAlphaCompactSpace X =
      (∀ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, IsAlphaOpen A) → ⋃₀ 𝒜 = univ →
        ∃ ℬ : Set (Set X), ℬ ⊆ 𝒜 ∧ ℬ.Finite ∧ ⋃₀ ℬ = univ) := by
  rfl

@[simp, grind =]
theorem isAlphaCompactSpace_iff :
    IsAlphaCompactSpace X ↔
      ∀ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, IsAlphaOpen A) → ⋃₀ 𝒜 = univ →
        ∃ ℬ : Set (Set X), ℬ ⊆ 𝒜 ∧ ℬ.Finite ∧ ⋃₀ ℬ = univ :=
  Iff.rfl

/-- A topological space $X$ is **$\theta$-compact** (Kohli--Das 2006) if every $\theta$-open cover
of $X$ admits a finite subcover. -/
def IsThetaCompactSpace : Prop :=
  ∀ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, IsThetaOpen A) → ⋃₀ 𝒜 = univ →
    ∃ ℬ : Set (Set X), ℬ ⊆ 𝒜 ∧ ℬ.Finite ∧ ⋃₀ ℬ = univ

theorem isThetaCompactSpace_def :
    IsThetaCompactSpace X =
      (∀ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, IsThetaOpen A) → ⋃₀ 𝒜 = univ →
        ∃ ℬ : Set (Set X), ℬ ⊆ 𝒜 ∧ ℬ.Finite ∧ ⋃₀ ℬ = univ) := by
  rfl

@[simp, grind =]
theorem isThetaCompactSpace_iff :
    IsThetaCompactSpace X ↔
      ∀ 𝒜 : Set (Set X), (∀ A ∈ 𝒜, IsThetaOpen A) → ⋃₀ 𝒜 = univ →
        ∃ ℬ : Set (Set X), ℬ ⊆ 𝒜 ∧ ℬ.Finite ∧ ⋃₀ ℬ = univ :=
  Iff.rfl

variable {X}

/-- Every $\alpha$-compact space is compact. -/
theorem IsAlphaCompactSpace.compactSpace (hX : IsAlphaCompactSpace X) : CompactSpace X := by
  refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hUo hUcov ↦ ?_⟩
  obtain ⟨ℬ, hℬsub, hℬfin, hℬcov⟩ :=
    hX (range U) (forall_mem_range.mpr fun i ↦ (hUo i).isAlphaOpen)
      (eq_univ_of_univ_subset (by simpa only [sUnion_range] using hUcov))
  classical
  choose idx hidx using fun B : ℬ ↦ hℬsub B.2
  refine ⟨hℬfin.toFinset.attach.image fun B ↦ idx ⟨B.1, hℬfin.mem_toFinset.mp B.2⟩,
    fun x _ ↦ ?_⟩
  obtain ⟨B, hBℬ, hxB⟩ := mem_sUnion.mp (hℬcov.symm ▸ mem_univ x)
  refine mem_biUnion (Finset.mem_image.mpr
    ⟨⟨B, hℬfin.mem_toFinset.mpr hBℬ⟩, Finset.mem_attach _ _, rfl⟩) ?_
  rwa [hidx ⟨B, hBℬ⟩]

/-- Every compact space is $\theta$-compact. -/
theorem isThetaCompactSpace_of_compactSpace [CompactSpace X] : IsThetaCompactSpace X := by
  intro 𝒜 h𝒜 hcov
  have hcomp : IsCompact (univ : Set X) := CompactSpace.isCompact_univ
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun A : 𝒜 ↦ (A : Set X))
    (fun A ↦ (h𝒜 A.1 A.2).isOpen) (fun x _ ↦ by
      obtain ⟨A, hA𝒜, hxA⟩ := mem_sUnion.mp (hcov.symm ▸ mem_univ x)
      exact mem_iUnion.mpr ⟨⟨A, hA𝒜⟩, hxA⟩)
  refine ⟨Subtype.val '' (t : Set 𝒜), ?_, (t.finite_toSet).image Subtype.val, ?_⟩
  · rintro _ ⟨A, _, rfl⟩
    exact A.2
  · refine eq_univ_of_univ_subset (ht.trans ?_)
    intro x hx
    obtain ⟨A, hAt, hxA⟩ := mem_iUnion₂.mp hx
    exact mem_sUnion.mpr ⟨A.1, ⟨A, hAt, rfl⟩, hxA⟩

variable (X)

/-- A topological space $X$ is **semi-regular in the sense of Dorsett** (Dorsett 1982, also called
$s$-regular) if for every point $x \in X$ and every semi-closed set $A \subseteq X$ with
$x \notin A$, there exist disjoint semi-open sets $B, C \subseteq X$ such that $x \in B$ and
$A \subseteq C$. -/
def IsDorsettSemiregularSpace : Prop :=
  ∀ (x : X) (A : Set X), IsSemiClosed A → x ∉ A →
    ∃ B C : Set X, IsSemiOpen B ∧ IsSemiOpen C ∧ Disjoint B C ∧ x ∈ B ∧ A ⊆ C

theorem isDorsettSemiregularSpace_def :
    IsDorsettSemiregularSpace X =
      (∀ (x : X) (A : Set X), IsSemiClosed A → x ∉ A →
        ∃ B C : Set X, IsSemiOpen B ∧ IsSemiOpen C ∧ Disjoint B C ∧ x ∈ B ∧ A ⊆ C) := by
  rfl

@[simp, grind =]
theorem isDorsettSemiregularSpace_iff :
    IsDorsettSemiregularSpace X ↔
      ∀ (x : X) (A : Set X), IsSemiClosed A → x ∉ A →
        ∃ B C : Set X, IsSemiOpen B ∧ IsSemiOpen C ∧ Disjoint B C ∧ x ∈ B ∧ A ⊆ C :=
  Iff.rfl

variable {X}

/-- Dorsett's characterization of semi-regular spaces (Lemma 1.1): $X$ is Dorsett semi-regular if
and only if for every $x \in X$ and every semi-open set $A$ containing $x$, there exists a
semi-open set $B$ such that $x \in B \subseteq \mathrm{scl}(B) \subseteq A$. -/
theorem isDorsettSemiregularSpace_iff_exists_semiClosure_subset :
    IsDorsettSemiregularSpace X ↔
      ∀ (x : X) (A : Set X), IsSemiOpen A → x ∈ A →
        ∃ B : Set X, IsSemiOpen B ∧ x ∈ B ∧ semiClosure B ⊆ A := by
  rw [isDorsettSemiregularSpace_iff]
  constructor
  · intro h x A hA hxA
    have hAc : IsSemiClosed Aᶜ := by
      rw [isSemiClosed_iff, compl_compl]
      exact hA
    have hxAc : x ∉ Aᶜ := not_not_intro hxA
    obtain ⟨B, C, hB, hC, hBC, hxB, hAcC⟩ := h x Aᶜ hAc hxAc
    refine ⟨B, hB, hxB, ?_⟩
    have hBCc : B ⊆ Cᶜ := hBC.subset_compl_right
    have hCcA : Cᶜ ⊆ A := compl_subset_comm.mp hAcC
    have hCc_closed : IsSemiClosed Cᶜ := by
      rw [isSemiClosed_iff, compl_compl]
      exact hC
    exact (semiClosure_minimal hBCc hCc_closed).trans hCcA
  · intro h x A hA hxA
    have hAc : IsSemiOpen Aᶜ := isSemiClosed_iff.mp hA
    obtain ⟨B, hB, hxB, hBAc⟩ := h x Aᶜ hAc hxA
    refine ⟨B, (semiClosure B)ᶜ, hB, isSemiClosed_iff.mp isSemiClosed_semiClosure, ?_, hxB, ?_⟩
    · exact disjoint_compl_right.mono_left subset_semiClosure
    · exact subset_compl_comm.mp hBAc

end CompactAndSemiregular

/-! ### Section 1 & Section 2: Hurewicz covering variants and hierarchy -/

section HurewiczVariants

variable (X : Type*) [TopologicalSpace X]

/-- A topological space $X$ has the **Hurewicz property** (Hurewicz 1925) if for every sequence
$(\mathcal{A}_k)_{k \in \mathbb{N}}$ of open covers of $X$, there exists a sequence
$(\mathcal{B}_k)_{k \in \mathbb{N}}$ of finite subfamilies $\mathcal{B}_k \subseteq \mathcal{A}_k$
such that every point $x \in X$ belongs to $\bigcup \mathcal{B}_k$ for all but finitely many
$k \in \mathbb{N}$. -/
def IsHurewiczSpace : Prop :=
  ∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsOpen A) ∧ ⋃₀ 𝒜 k = univ) →
    ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
      ∀ x : X, ∀ᶠ k in atTop, x ∈ ⋃₀ ℬ k

theorem isHurewiczSpace_def :
    IsHurewiczSpace X =
      (∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsOpen A) ∧ ⋃₀ 𝒜 k = univ) →
        ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
          ∀ x : X, ∀ᶠ k in atTop, x ∈ ⋃₀ ℬ k) := by
  rfl

@[simp, grind =]
theorem isHurewiczSpace_iff :
    IsHurewiczSpace X ↔
      ∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsOpen A) ∧ ⋃₀ 𝒜 k = univ) →
        ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
          ∀ x : X, ∀ᶠ k in atTop, x ∈ ⋃₀ ℬ k :=
  Iff.rfl

/-- A topological space $X$ is **semi-Hurewicz** (Kočinac--Sabah--Khan--Seba 2017) if for every
sequence $(\mathcal{A}_k)_{k \in \mathbb{N}}$ of semi-open covers of $X$, there exists a sequence
$(\mathcal{B}_k)_{k \in \mathbb{N}}$ of finite subfamilies $\mathcal{B}_k \subseteq \mathcal{A}_k$
such that every point $x \in X$ belongs to $\bigcup \mathcal{B}_k$ for all but finitely many
$k \in \mathbb{N}$. -/
def IsSemiHurewiczSpace : Prop :=
  ∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsSemiOpen A) ∧ ⋃₀ 𝒜 k = univ) →
    ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
      ∀ x : X, ∀ᶠ k in atTop, x ∈ ⋃₀ ℬ k

theorem isSemiHurewiczSpace_def :
    IsSemiHurewiczSpace X =
      (∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsSemiOpen A) ∧ ⋃₀ 𝒜 k = univ) →
        ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
          ∀ x : X, ∀ᶠ k in atTop, x ∈ ⋃₀ ℬ k) := by
  rfl

@[simp, grind =]
theorem isSemiHurewiczSpace_iff :
    IsSemiHurewiczSpace X ↔
      ∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsSemiOpen A) ∧ ⋃₀ 𝒜 k = univ) →
        ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
          ∀ x : X, ∀ᶠ k in atTop, x ∈ ⋃₀ ℬ k :=
  Iff.rfl

/-- A topological space $X$ is **mildly Hurewicz** (Kočinac 2016) if for every sequence
$(\mathcal{A}_k)_{k \in \mathbb{N}}$ of clopen covers of $X$, there exists a sequence
$(\mathcal{B}_k)_{k \in \mathbb{N}}$ of finite subfamilies $\mathcal{B}_k \subseteq \mathcal{A}_k$
such that every point $x \in X$ belongs to $\bigcup \mathcal{B}_k$ for all but finitely many
$k \in \mathbb{N}$. -/
def IsMildlyHurewiczSpace : Prop :=
  ∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsClopen A) ∧ ⋃₀ 𝒜 k = univ) →
    ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
      ∀ x : X, ∀ᶠ k in atTop, x ∈ ⋃₀ ℬ k

theorem isMildlyHurewiczSpace_def :
    IsMildlyHurewiczSpace X =
      (∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsClopen A) ∧ ⋃₀ 𝒜 k = univ) →
        ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
          ∀ x : X, ∀ᶠ k in atTop, x ∈ ⋃₀ ℬ k) := by
  rfl

@[simp, grind =]
theorem isMildlyHurewiczSpace_iff :
    IsMildlyHurewiczSpace X ↔
      ∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsClopen A) ∧ ⋃₀ 𝒜 k = univ) →
        ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
          ∀ x : X, ∀ᶠ k in atTop, x ∈ ⋃₀ ℬ k :=
  Iff.rfl

/-- A topological space $X$ is **$\theta$-Hurewicz** if for every sequence
$(\mathcal{A}_k)_{k \in \mathbb{N}}$ of $\theta$-open covers of $X$, there exists a sequence
$(\mathcal{B}_k)_{k \in \mathbb{N}}$ of finite subfamilies $\mathcal{B}_k \subseteq \mathcal{A}_k$
such that every point $x \in X$ belongs to $\bigcup \mathcal{B}_k$ for all but finitely many
$k \in \mathbb{N}$. -/
def IsThetaHurewiczSpace : Prop :=
  ∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsThetaOpen A) ∧ ⋃₀ 𝒜 k = univ) →
    ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
      ∀ x : X, ∀ᶠ k in atTop, x ∈ ⋃₀ ℬ k

theorem isThetaHurewiczSpace_def :
    IsThetaHurewiczSpace X =
      (∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsThetaOpen A) ∧ ⋃₀ 𝒜 k = univ) →
        ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
          ∀ x : X, ∀ᶠ k in atTop, x ∈ ⋃₀ ℬ k) := by
  rfl

@[simp, grind =]
theorem isThetaHurewiczSpace_iff :
    IsThetaHurewiczSpace X ↔
      ∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsThetaOpen A) ∧ ⋃₀ 𝒜 k = univ) →
        ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
          ∀ x : X, ∀ᶠ k in atTop, x ∈ ⋃₀ ℬ k :=
  Iff.rfl

/-- A topological space $X$ is **$\alpha$-Hurewicz** if for every sequence
$(\mathcal{A}_k)_{k \in \mathbb{N}}$ of $\alpha$-open covers of $X$, there exists a sequence
$(\mathcal{B}_k)_{k \in \mathbb{N}}$ of finite subfamilies $\mathcal{B}_k \subseteq \mathcal{A}_k$
such that every point $x \in X$ belongs to $\bigcup \mathcal{B}_k$ for all but finitely many
$k \in \mathbb{N}$. -/
def IsAlphaHurewiczSpace : Prop :=
  ∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsAlphaOpen A) ∧ ⋃₀ 𝒜 k = univ) →
    ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
      ∀ x : X, ∀ᶠ k in atTop, x ∈ ⋃₀ ℬ k

theorem isAlphaHurewiczSpace_def :
    IsAlphaHurewiczSpace X =
      (∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsAlphaOpen A) ∧ ⋃₀ 𝒜 k = univ) →
        ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
          ∀ x : X, ∀ᶠ k in atTop, x ∈ ⋃₀ ℬ k) := by
  rfl

@[simp, grind =]
theorem isAlphaHurewiczSpace_iff :
    IsAlphaHurewiczSpace X ↔
      ∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsAlphaOpen A) ∧ ⋃₀ 𝒜 k = univ) →
        ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
          ∀ x : X, ∀ᶠ k in atTop, x ∈ ⋃₀ ℬ k :=
  Iff.rfl

/-- A topological space $X$ is **nearly Hurewicz** (Aqsa--Khan 2019) if for every sequence
$(\mathcal{A}_k)_{k \in \mathbb{N}}$ of open covers of $X$, there exists a sequence
$(\mathcal{B}_k)_{k \in \mathbb{N}}$ of finite subfamilies $\mathcal{B}_k \subseteq \mathcal{A}_k$
such that every point $x \in X$ belongs to
$\bigcup_{B \in \mathcal{B}_k} \mathrm{int}(\overline{B})$ for all but finitely many
$k \in \mathbb{N}$. -/
def IsNearlyHurewiczSpace : Prop :=
  ∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsOpen A) ∧ ⋃₀ 𝒜 k = univ) →
    ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
      ∀ x : X, ∀ᶠ k in atTop, ∃ B ∈ ℬ k, x ∈ interior (closure B)

theorem isNearlyHurewiczSpace_def :
    IsNearlyHurewiczSpace X =
      (∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsOpen A) ∧ ⋃₀ 𝒜 k = univ) →
        ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
          ∀ x : X, ∀ᶠ k in atTop, ∃ B ∈ ℬ k, x ∈ interior (closure B)) := by
  rfl

@[simp, grind =]
theorem isNearlyHurewiczSpace_iff :
    IsNearlyHurewiczSpace X ↔
      ∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsOpen A) ∧ ⋃₀ 𝒜 k = univ) →
        ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
          ∀ x : X, ∀ᶠ k in atTop, ∃ B ∈ ℬ k, x ∈ interior (closure B) :=
  Iff.rfl

/-- A topological space $X$ is **almost Hurewicz** (Song--Li 2013) if for every sequence
$(\mathcal{A}_k)_{k \in \mathbb{N}}$ of open covers of $X$, there exists a sequence
$(\mathcal{B}_k)_{k \in \mathbb{N}}$ of finite subfamilies $\mathcal{B}_k \subseteq \mathcal{A}_k$
such that every point $x \in X$ belongs to $\bigcup_{B \in \mathcal{B}_k} \overline{B}$ for all
but finitely many $k \in \mathbb{N}$. -/
def IsAlmostHurewiczSpace : Prop :=
  ∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsOpen A) ∧ ⋃₀ 𝒜 k = univ) →
    ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
      ∀ x : X, ∀ᶠ k in atTop, ∃ B ∈ ℬ k, x ∈ closure B

theorem isAlmostHurewiczSpace_def :
    IsAlmostHurewiczSpace X =
      (∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsOpen A) ∧ ⋃₀ 𝒜 k = univ) →
        ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
          ∀ x : X, ∀ᶠ k in atTop, ∃ B ∈ ℬ k, x ∈ closure B) := by
  rfl

@[simp, grind =]
theorem isAlmostHurewiczSpace_iff :
    IsAlmostHurewiczSpace X ↔
      ∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsOpen A) ∧ ⋃₀ 𝒜 k = univ) →
        ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
          ∀ x : X, ∀ᶠ k in atTop, ∃ B ∈ ℬ k, x ∈ closure B :=
  Iff.rfl

/-- A topological space $X$ is **$\theta$-almost Hurewicz** (also called almost $\theta$-Hurewicz)
if for every sequence $(\mathcal{A}_k)_{k \in \mathbb{N}}$ of open covers of $X$, there exists a
sequence $(\mathcal{B}_k)_{k \in \mathbb{N}}$ of finite subfamilies
$\mathcal{B}_k \subseteq \mathcal{A}_k$ such that every point $x \in X$ belongs to
$\bigcup_{B \in \mathcal{B}_k} \mathrm{Cl}_\theta(\overline{B})$ for all but finitely many
$k \in \mathbb{N}$. -/
def IsThetaAlmostHurewiczSpace : Prop :=
  ∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsOpen A) ∧ ⋃₀ 𝒜 k = univ) →
    ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
      ∀ x : X, ∀ᶠ k in atTop, ∃ B ∈ ℬ k, x ∈ thetaClosure (closure B)

theorem isThetaAlmostHurewiczSpace_def :
    IsThetaAlmostHurewiczSpace X =
      (∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsOpen A) ∧ ⋃₀ 𝒜 k = univ) →
        ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
          ∀ x : X, ∀ᶠ k in atTop, ∃ B ∈ ℬ k, x ∈ thetaClosure (closure B)) := by
  rfl

@[simp, grind =]
theorem isThetaAlmostHurewiczSpace_iff :
    IsThetaAlmostHurewiczSpace X ↔
      ∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, IsOpen A) ∧ ⋃₀ 𝒜 k = univ) →
        ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
          ∀ x : X, ∀ᶠ k in atTop, ∃ B ∈ ℬ k, x ∈ thetaClosure (closure B) :=
  Iff.rfl

variable {X}

/-- A space $(X, \tau)$ is $\theta$-Hurewicz if and only if $(X, \tau_\theta)$ is Hurewicz. -/
theorem isThetaHurewiczSpace_iff_thetaTopology :
    IsThetaHurewiczSpace X ↔ @IsHurewiczSpace X (thetaTopology X) := by
  simp only [isThetaHurewiczSpace_iff, isHurewiczSpace_iff, isOpen_thetaTopology_iff]

/-- A space $(X, \tau)$ is $\alpha$-Hurewicz if and only if $(X, \tau_\alpha)$ is Hurewicz. -/
theorem isAlphaHurewiczSpace_iff_alphaTopology :
    IsAlphaHurewiczSpace X ↔ @IsHurewiczSpace X (alphaTopology X) :=
  Iff.rfl

/-- Every semi-Hurewicz space is $\alpha$-Hurewicz. -/
theorem IsSemiHurewiczSpace.isAlphaHurewiczSpace (h : IsSemiHurewiczSpace X) :
    IsAlphaHurewiczSpace X :=
  fun 𝒜 h𝒜 ↦ h 𝒜 fun k ↦ ⟨fun A hA ↦ (h𝒜 k).1 A hA |>.isSemiOpen, (h𝒜 k).2⟩

/-- Every $\alpha$-Hurewicz space is Hurewicz. -/
theorem IsAlphaHurewiczSpace.isHurewiczSpace (h : IsAlphaHurewiczSpace X) :
    IsHurewiczSpace X :=
  fun 𝒜 h𝒜 ↦ h 𝒜 fun k ↦ ⟨fun A hA ↦ (h𝒜 k).1 A hA |>.isAlphaOpen, (h𝒜 k).2⟩

/-- Every Hurewicz space is $\theta$-Hurewicz. -/
theorem IsHurewiczSpace.isThetaHurewiczSpace (h : IsHurewiczSpace X) :
    IsThetaHurewiczSpace X :=
  fun 𝒜 h𝒜 ↦ h 𝒜 fun k ↦ ⟨fun A hA ↦ (h𝒜 k).1 A hA |>.isOpen, (h𝒜 k).2⟩

/-- Every $\theta$-Hurewicz space is mildly Hurewicz. -/
theorem IsThetaHurewiczSpace.isMildlyHurewiczSpace (h : IsThetaHurewiczSpace X) :
    IsMildlyHurewiczSpace X :=
  fun 𝒜 h𝒜 ↦ h 𝒜 fun k ↦ ⟨fun A hA ↦ isThetaOpen_of_isClopen ((h𝒜 k).1 A hA), (h𝒜 k).2⟩

/-- Every Hurewicz space is nearly Hurewicz. -/
theorem IsHurewiczSpace.isNearlyHurewiczSpace (h : IsHurewiczSpace X) :
    IsNearlyHurewiczSpace X := by
  intro 𝒜 h𝒜
  obtain ⟨ℬ, hℬ, hevt⟩ := h 𝒜 h𝒜
  refine ⟨ℬ, hℬ, fun x ↦ (hevt x).mono fun k hxk ↦ ?_⟩
  obtain ⟨B, hBℬ, hxB⟩ := mem_sUnion.mp hxk
  exact ⟨B, hBℬ, ((h𝒜 k).1 B (hℬ k |>.1 hBℬ)).subset_interior_closure hxB⟩

/-- Every nearly Hurewicz space is almost Hurewicz. -/
theorem IsNearlyHurewiczSpace.isAlmostHurewiczSpace (h : IsNearlyHurewiczSpace X) :
    IsAlmostHurewiczSpace X := by
  intro 𝒜 h𝒜
  obtain ⟨ℬ, hℬ, hevt⟩ := h 𝒜 h𝒜
  refine ⟨ℬ, hℬ, fun x ↦ (hevt x).mono fun k ⟨B, hBℬ, hxB⟩ ↦ ⟨B, hBℬ, interior_subset hxB⟩⟩

/-- Theorem 2.5: Every almost Hurewicz space is $\theta$-Hurewicz. -/
theorem IsAlmostHurewiczSpace.isThetaHurewiczSpace (h : IsAlmostHurewiczSpace X) :
    IsThetaHurewiczSpace X := by
  classical
  intro 𝒜 h𝒜
  have hex : ∀ (k : ℕ) (x : X), ∃ B : Set X, ∃ A ∈ 𝒜 k,
      IsOpen B ∧ x ∈ B ∧ closure B ⊆ A := fun k x ↦ by
    obtain ⟨A, hA𝒜, hxA⟩ := mem_sUnion.mp ((h𝒜 k).2.symm ▸ mem_univ x)
    obtain ⟨B, hBo, hxB, hBA⟩ := isThetaOpen_iff.mp ((h𝒜 k).1 A hA𝒜) x hxA
    exact ⟨B, A, hA𝒜, hBo, hxB, hBA⟩
  choose B A hA𝒜 hBo hxB hBA using hex
  let ℬ : ℕ → Set (Set X) := fun k ↦ range (B k)
  have hℬ_cov : ∀ k, (∀ U ∈ ℬ k, IsOpen U) ∧ ⋃₀ ℬ k = univ := fun k ↦ by
    refine ⟨?_, eq_univ_iff_forall.mpr fun x ↦ mem_sUnion.mpr ⟨B k x, ⟨x, rfl⟩, hxB k x⟩⟩
    rintro _ ⟨x, rfl⟩
    exact hBo k x
  obtain ⟨ℬ', hℬ', hevt⟩ := h ℬ hℬ_cov
  choose xOf hxOf using fun (k : ℕ) (U : ℬ' k) ↦ (hℬ' k).1 U.2
  let 𝒜' : ℕ → Set (Set X) := fun k ↦ range fun U : ℬ' k ↦ A k (xOf k U)
  refine ⟨𝒜', fun k ↦ ⟨?_, ?_⟩, fun x ↦ (hevt x).mono fun k ⟨U, hUℬ', hxU⟩ ↦ ?_⟩
  · rintro _ ⟨U, rfl⟩
    exact hA𝒜 k (xOf k U)
  · have : Finite (ℬ' k) := (hℬ' k).2.to_subtype
    exact finite_range _
  · refine mem_sUnion.mpr ⟨A k (xOf k ⟨U, hUℬ'⟩), ⟨⟨U, hUℬ'⟩, rfl⟩, ?_⟩
    apply hBA k (xOf k ⟨U, hUℬ'⟩)
    rwa [hxOf k ⟨U, hUℬ'⟩]

/-- Every almost Hurewicz space is $\theta$-almost Hurewicz. -/
theorem IsAlmostHurewiczSpace.isThetaAlmostHurewiczSpace (h : IsAlmostHurewiczSpace X) :
    IsThetaAlmostHurewiczSpace X := by
  intro 𝒜 h𝒜
  obtain ⟨ℬ, hℬ, hevt⟩ := h 𝒜 h𝒜
  refine ⟨ℬ, hℬ, fun x ↦ (hevt x).mono fun k ⟨B, hBℬ, hxB⟩ ↦
    ⟨B, hBℬ, subset_thetaClosure (closure B) hxB⟩⟩

/-- Every $\sigma$-compact space has the Hurewicz property. -/
theorem isHurewiczSpace_of_sigmaCompactSpace [SigmaCompactSpace X] : IsHurewiczSpace X := by
  classical
  intro 𝒜 h𝒜
  let K : ℕ → Set X := fun n ↦ ⋃ i ≤ n, compactCovering X i
  have hK_comp : ∀ n, IsCompact (K n) := fun n ↦
    (finite_le_nat n).isCompact_biUnion fun i _ ↦ isCompact_compactCovering X i
  have hK_mono : Monotone K := fun m n hmn _ hx ↦ by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i, hi.trans hmn, hxi⟩
  have hfin : ∀ k, ∃ ℬ : Set (Set X), ℬ ⊆ 𝒜 k ∧ ℬ.Finite ∧ K k ⊆ ⋃₀ ℬ := fun k ↦ by
    obtain ⟨t, ht⟩ := (hK_comp k).elim_finite_subcover (fun A : 𝒜 k ↦ (A : Set X))
      (fun A ↦ (h𝒜 k).1 A.1 A.2) (fun x _ ↦ by
        obtain ⟨A, hA𝒜, hxA⟩ := mem_sUnion.mp ((h𝒜 k).2.symm ▸ mem_univ x)
        exact mem_iUnion.mpr ⟨⟨A, hA𝒜⟩, hxA⟩)
    refine ⟨Subtype.val '' (t : Set (𝒜 k)), ?_, (t.finite_toSet).image Subtype.val,
      ht.trans fun x hx ↦ ?_⟩
    · rintro _ ⟨A, _, rfl⟩
      exact A.2
    · obtain ⟨A, hAt, hxA⟩ := mem_iUnion₂.mp hx
      exact mem_sUnion.mpr ⟨A.1, ⟨A, hAt, rfl⟩, hxA⟩
  choose ℬ hℬsub hℬfin hKℬ using hfin
  refine ⟨ℬ, fun k ↦ ⟨hℬsub k, hℬfin k⟩, fun x ↦ ?_⟩
  obtain ⟨n, hxn⟩ := mem_iUnion.mp (iUnion_compactCovering X ▸ mem_univ x)
  have hxnK : x ∈ K n := mem_iUnion₂.mpr ⟨n, le_rfl, hxn⟩
  exact eventually_atTop.mpr ⟨n, fun k hk ↦ hKℬ k (hK_mono hk hxnK)⟩

/-- Every Hurewicz space is a Lindelöf space. -/
theorem IsHurewiczSpace.lindelofSpace (h : IsHurewiczSpace X) : LindelofSpace X := by
  classical
  refine isLindelof_univ_iff.mp (isLindelof_iff_countable_subcover.mpr fun {ι} U hUo hUcov ↦ ?_)
  obtain ⟨ℬ, hℬ, hevt⟩ := h (fun _ ↦ range U) fun _ ↦
    ⟨forall_mem_range.mpr hUo, eq_univ_of_univ_subset (by simpa only [sUnion_range] using hUcov)⟩
  have hcnt : (⋃ k, ℬ k).Countable := countable_iUnion fun k ↦ (hℬ k).2.countable
  have hsub : ⋃ k, ℬ k ⊆ range U := iUnion_subset fun k ↦ (hℬ k).1
  have : Countable (⋃ k, ℬ k) := hcnt.to_subtype
  choose idx hidx using fun B : ⋃ k, ℬ k ↦ hsub B.2
  refine ⟨range idx, countable_range idx, fun x _ ↦ ?_⟩
  obtain ⟨k, hxk⟩ := (hevt x).exists
  obtain ⟨B, hBℬ, hxB⟩ := mem_sUnion.mp hxk
  have hB_mem : B ∈ ⋃ k, ℬ k := mem_iUnion.mpr ⟨k, hBℬ⟩
  refine mem_biUnion (mem_range_self ⟨B, hB_mem⟩) ?_
  rwa [hidx ⟨B, hB_mem⟩]

/-- Every countable space has the semi-Hurewicz property. -/
theorem isSemiHurewiczSpace_of_countable [Countable X] : IsSemiHurewiczSpace X := by
  classical
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · refine fun _ _ ↦ ⟨fun _ ↦ ∅, fun _ ↦ ⟨empty_subset _, finite_empty⟩, fun x ↦ hEmpty.elim x⟩
  · obtain ⟨e, he⟩ := exists_surjective_nat X
    intro 𝒜 h𝒜
    have hex : ∀ (k i : ℕ), ∃ A ∈ 𝒜 k, e i ∈ A := fun k i ↦
      mem_sUnion.mp ((h𝒜 k).2.symm ▸ mem_univ (e i))
    choose A hA𝒜 heA using hex
    refine ⟨fun k ↦ (Finset.range (k + 1)).image (A k), fun k ↦ ⟨?_, Finset.finite_toSet _⟩,
      fun x ↦ ?_⟩
    · rintro _ hU
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU
      exact hA𝒜 k i
    · obtain ⟨i, rfl⟩ := he x
      refine eventually_atTop.mpr ⟨i, fun k hk ↦ mem_sUnion.mpr ⟨A k i, ?_, heA k i⟩⟩
      exact Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩)

/-- Theorem 2.1: Every countable space $X$ has the $\alpha$-Hurewicz property. -/
theorem isAlphaHurewiczSpace_of_countable [Countable X] : IsAlphaHurewiczSpace X :=
  isSemiHurewiczSpace_of_countable.isAlphaHurewiczSpace

/-- Every countable space $X$ has the $\theta$-Hurewicz property. -/
theorem isThetaHurewiczSpace_of_countable [Countable X] : IsThetaHurewiczSpace X :=
  isAlphaHurewiczSpace_of_countable.isHurewiczSpace.isThetaHurewiczSpace

end HurewiczVariants

/-! ### Section 1: Selection-principle characterization
$U_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$ -/

section SelectionPrinciples

variable {X : Type*}

/-- Sequential selection principle $U_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$: for every sequence
$(\mathcal{A}_k)_{k \in \mathbb{N}}$ in $\mathcal{A}$, there exists a sequence
$(\mathcal{B}_k)_{k \in \mathbb{N}}$ of finite subfamilies $\mathcal{B}_k \subseteq \mathcal{A}_k$
such that the sequence of unions $(\bigcup \mathcal{B}_k)_{k \in \mathbb{N}}$ belongs to
$\mathcal{B}$. -/
def HasUFinSelection (𝒜 : Set (Set (Set X))) (ℬ : Set (ℕ → Set X)) : Prop :=
  ∀ A : ℕ → Set (Set X), (∀ k, A k ∈ 𝒜) →
    ∃ B : ℕ → Set (Set X), (∀ k, B k ⊆ A k ∧ (B k).Finite) ∧ (fun k ↦ ⋃₀ B k) ∈ ℬ

theorem hasUFinSelection_def (𝒜 : Set (Set (Set X))) (ℬ : Set (ℕ → Set X)) :
    HasUFinSelection 𝒜 ℬ =
      (∀ A : ℕ → Set (Set X), (∀ k, A k ∈ 𝒜) →
        ∃ B : ℕ → Set (Set X), (∀ k, B k ⊆ A k ∧ (B k).Finite) ∧ (fun k ↦ ⋃₀ B k) ∈ ℬ) := by
  rfl

@[simp, grind =]
theorem hasUFinSelection_iff {𝒜 : Set (Set (Set X))} {ℬ : Set (ℕ → Set X)} :
    HasUFinSelection 𝒜 ℬ ↔
      ∀ A : ℕ → Set (Set X), (∀ k, A k ∈ 𝒜) →
        ∃ B : ℕ → Set (Set X), (∀ k, B k ⊆ A k ∧ (B k).Finite) ∧ (fun k ↦ ⋃₀ B k) ∈ ℬ :=
  Iff.rfl

/-- The collection of all covers of $X$ whose members satisfy predicate $P$. -/
def coversOf (P : Set X → Prop) : Set (Set (Set X)) :=
  {𝒰 | (∀ U ∈ 𝒰, P U) ∧ ⋃₀ 𝒰 = univ}

theorem coversOf_def (P : Set X → Prop) :
    coversOf P = {𝒰 | (∀ U ∈ 𝒰, P U) ∧ ⋃₀ 𝒰 = univ} := by
  rfl

@[simp, grind =]
theorem mem_coversOf_iff {P : Set X → Prop} {𝒰 : Set (Set X)} :
    𝒰 ∈ coversOf P ↔ (∀ U ∈ 𝒰, P U) ∧ ⋃₀ 𝒰 = univ :=
  Iff.rfl

/-- The collection of all $\gamma$-cover sequences of $X$ whose members satisfy predicate $P$
(each point $x \in X$ belongs to $C_k$ for all but finitely many $k \in \mathbb{N}$, i.e.,
$\{k \in \mathbb{N} \mid x \notin C_k\}$ is finite). -/
def gammaSeqCoversOf (P : Set X → Prop) : Set (ℕ → Set X) :=
  {C | (∀ k, P (C k)) ∧ ∀ x : X, {k : ℕ | x ∉ C k}.Finite}

theorem gammaSeqCoversOf_def (P : Set X → Prop) :
    gammaSeqCoversOf P = {C | (∀ k, P (C k)) ∧ ∀ x : X, {k : ℕ | x ∉ C k}.Finite} := by
  rfl

@[simp, grind =]
theorem mem_gammaSeqCoversOf_iff {P : Set X → Prop} {C : ℕ → Set X} :
    C ∈ gammaSeqCoversOf P ↔ (∀ k, P (C k)) ∧ ∀ x : X, {k : ℕ | x ∉ C k}.Finite :=
  Iff.rfl

private lemma finite_notMem_iff_eventually_mem {C : ℕ → Set X} {x : X} :
    {k : ℕ | x ∉ C k}.Finite ↔ ∀ᶠ k in atTop, x ∈ C k := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite]

private lemma isClosedUnderFiniteUnions_sUnion {P : Set X → Prop}
    (h0 : P ∅) (h2 : ∀ {U V}, P U → P V → P (U ∪ V))
    {ℬ : Set (Set X)} (hℬ : ℬ.Finite) (hP : ∀ B ∈ ℬ, P B) : P (⋃₀ ℬ) := by
  induction ℬ, hℬ using Set.Finite.induction_on with
  | empty => simpa only [sUnion_empty] using h0
  | @insert U S _ _ ih =>
    rw [sUnion_insert]
    exact h2 (hP U (mem_insert U S)) (ih fun V hV ↦ hP V (mem_insert_of_mem U hV))

variable [TopologicalSpace X]

/-- The Hurewicz property of $X$ is equivalent to $U_{\mathrm{fin}}(\mathcal{O}, \Gamma)$. -/
theorem isHurewiczSpace_iff_hasUFinSelection :
    IsHurewiczSpace X ↔
      HasUFinSelection (coversOf (IsOpen : Set X → Prop))
        (gammaSeqCoversOf (IsOpen : Set X → Prop)) := by
  rw [isHurewiczSpace_iff, hasUFinSelection_iff]
  refine forall_congr' fun 𝒜 ↦ imp_congr_right fun h𝒜 ↦ exists_congr fun ℬ ↦ and_congr_right
    fun hℬ ↦ ?_
  rw [mem_gammaSeqCoversOf_iff, and_iff_right (fun k ↦ isOpen_sUnion fun B hB ↦
    (h𝒜 k).1 B ((hℬ k).1 hB))]
  exact forall_congr' fun x ↦ finite_notMem_iff_eventually_mem.symm

/-- The mildly Hurewicz property of $X$ is equivalent to
$U_{\mathrm{fin}}(\mathcal{CO}, c\text{-}\Gamma)$. -/
theorem isMildlyHurewiczSpace_iff_hasUFinSelection :
    IsMildlyHurewiczSpace X ↔
      HasUFinSelection (coversOf (IsClopen : Set X → Prop))
        (gammaSeqCoversOf (IsClopen : Set X → Prop)) := by
  rw [isMildlyHurewiczSpace_iff, hasUFinSelection_iff]
  refine forall_congr' fun 𝒜 ↦ imp_congr_right fun h𝒜 ↦ exists_congr fun ℬ ↦ and_congr_right
    fun hℬ ↦ ?_
  rw [mem_gammaSeqCoversOf_iff, and_iff_right (fun k ↦
    isClosedUnderFiniteUnions_sUnion isClopen_empty (fun hU hV ↦ hU.union hV) (hℬ k).2
      fun B hB ↦ (h𝒜 k).1 B ((hℬ k).1 hB))]
  exact forall_congr' fun x ↦ finite_notMem_iff_eventually_mem.symm

/-- The $\theta$-Hurewicz property of $X$ is equivalent to
$U_{\mathrm{fin}}(\theta\text{-}\mathcal{O}, \theta\text{-}\Gamma)$. -/
theorem isThetaHurewiczSpace_iff_hasUFinSelection :
    IsThetaHurewiczSpace X ↔
      HasUFinSelection (coversOf (IsThetaOpen : Set X → Prop))
        (gammaSeqCoversOf (IsThetaOpen : Set X → Prop)) := by
  rw [isThetaHurewiczSpace_iff, hasUFinSelection_iff]
  refine forall_congr' fun 𝒜 ↦ imp_congr_right fun h𝒜 ↦ exists_congr fun ℬ ↦ and_congr_right
    fun hℬ ↦ ?_
  rw [mem_gammaSeqCoversOf_iff, and_iff_right (fun k ↦ isThetaOpen_sUnion fun B hB ↦
    (h𝒜 k).1 B ((hℬ k).1 hB))]
  exact forall_congr' fun x ↦ finite_notMem_iff_eventually_mem.symm

/-- The $\alpha$-Hurewicz property of $X$ is equivalent to
$U_{\mathrm{fin}}(\alpha\text{-}\mathcal{O}, \alpha\text{-}\Gamma)$. -/
theorem isAlphaHurewiczSpace_iff_hasUFinSelection :
    IsAlphaHurewiczSpace X ↔
      HasUFinSelection (coversOf (IsAlphaOpen : Set X → Prop))
        (gammaSeqCoversOf (IsAlphaOpen : Set X → Prop)) := by
  rw [isAlphaHurewiczSpace_iff, hasUFinSelection_iff]
  refine forall_congr' fun 𝒜 ↦ imp_congr_right fun h𝒜 ↦ exists_congr fun ℬ ↦ and_congr_right
    fun hℬ ↦ ?_
  rw [mem_gammaSeqCoversOf_iff, and_iff_right (fun k ↦ IsAlphaOpen.sUnion fun B hB ↦
    (h𝒜 k).1 B ((hℬ k).1 hB))]
  exact forall_congr' fun x ↦ finite_notMem_iff_eventually_mem.symm

/-- The semi-Hurewicz property of $X$ is equivalent to
$U_{\mathrm{fin}}(s\text{-}\mathcal{O}, s\text{-}\Gamma)$. -/
theorem isSemiHurewiczSpace_iff_hasUFinSelection :
    IsSemiHurewiczSpace X ↔
      HasUFinSelection (coversOf (IsSemiOpen : Set X → Prop))
        (gammaSeqCoversOf (IsSemiOpen : Set X → Prop)) := by
  rw [isSemiHurewiczSpace_iff, hasUFinSelection_iff]
  refine forall_congr' fun 𝒜 ↦ imp_congr_right fun h𝒜 ↦ exists_congr fun ℬ ↦ and_congr_right
    fun hℬ ↦ ?_
  rw [mem_gammaSeqCoversOf_iff, and_iff_right (fun k ↦ IsSemiOpen.sUnion fun B hB ↦
    (h𝒜 k).1 B ((hℬ k).1 hB))]
  exact forall_congr' fun x ↦ finite_notMem_iff_eventually_mem.symm

omit [TopologicalSpace X] in
private lemma hasUnionFinSelection_properCoversIn_of_hurewicz {P : Set X → Prop}
    (h0 : P ∅) (h2 : ∀ {U V}, P U → P V → P (U ∪ V))
    (hH : ∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, P A) ∧ ⋃₀ 𝒜 k = univ) →
      ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
        ∀ x : X, ∀ᶠ k in atTop, x ∈ ⋃₀ ℬ k) :
    Topology.HasUnionFinSelection (Topology.properCoversIn {U : Set X | P U})
      (Topology.gammaCoversIn {U : Set X | P U}) := by
  rw [Topology.hasUnionFinSelection_iff]
  intro U hU
  obtain ⟨V, hV, hevt⟩ := hH U fun k ↦
    let hk := Topology.mem_properCoversIn_iff.mp (hU k)
    ⟨fun A hA ↦ hk.1 hA, (Topology.isProperCover_iff.mp hk.2).1⟩
  refine ⟨V, hV, ?_⟩
  by_cases huniv : ∃ k, ⋃₀ V k = univ
  · exact Or.inr huniv
  · push Not at huniv
    left
    refine Topology.mem_gammaCoversIn_iff.mpr ⟨?_, Topology.isGammaCover_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · rintro _ ⟨k, rfl⟩
      exact isClosedUnderFiniteUnions_sUnion h0 h2 (hV k).2 fun B hB ↦
        (Topology.mem_properCoversIn_iff.mp (hU k)).1 ((hV k).1 hB)
    · refine Topology.isProperCover_iff.mpr ⟨eq_univ_iff_forall.mpr fun x ↦ ?_, ?_⟩
      · obtain ⟨k, hxk⟩ := (hevt x).exists
        exact mem_sUnion.mpr ⟨⋃₀ V k, ⟨k, rfl⟩, hxk⟩
      · rintro ⟨k, hk⟩
        exact huniv k hk
    · intro hfin
      have hex : ∀ W ∈ range (fun k ↦ ⋃₀ V k), ∃ x : X, x ∉ W := fun W hW ↦ by
        obtain ⟨k, rfl⟩ := hW
        exact nonempty_compl.mpr (huniv k)
      classical
      choose xOf hxOf using fun W : range (fun k ↦ ⋃₀ V k) ↦ hex W.1 W.2
      have : Finite (range (fun n ↦ ⋃₀ V n)) := hfin.to_subtype
      have hall : ∀ᶠ k in atTop, ∀ W : range (fun n ↦ ⋃₀ V n), xOf W ∈ ⋃₀ V k :=
        Filter.eventually_all.mpr fun W ↦ hevt (xOf W)
      obtain ⟨k, hk⟩ := hall.exists
      exact hxOf ⟨⋃₀ V k, ⟨k, rfl⟩⟩ (hk ⟨⋃₀ V k, ⟨k, rfl⟩⟩)
    · intro x
      have hsub : {W ∈ range (fun k ↦ ⋃₀ V k) | x ∉ W} ⊆
          (fun k ↦ ⋃₀ V k) '' {k : ℕ | x ∉ ⋃₀ V k} := by
        rintro W ⟨⟨k, rfl⟩, hxk⟩
        exact ⟨k, hxk, rfl⟩
      exact ((finite_notMem_iff_eventually_mem.mpr (hevt x)).image _).subset hsub

omit [TopologicalSpace X] in
private lemma hurewicz_of_hasUnionFinSelection_properCoversIn {P : Set X → Prop}
    (hinter : ∀ {U V}, P U → P V → P (U ∩ V))
    (hunion : ∀ {U V}, P U → P V → P (U ∪ V))
    (hS : Topology.HasUnionFinSelection (Topology.properCoversIn {U : Set X | P U})
      (Topology.gammaCoversIn {U : Set X | P U})) :
    ∀ 𝒜 : ℕ → Set (Set X), (∀ k, (∀ A ∈ 𝒜 k, P A) ∧ ⋃₀ 𝒜 k = univ) →
      ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
        ∀ x : X, ∀ᶠ k in atTop, x ∈ ⋃₀ ℬ k := by
  classical
  have hOm : Topology.HasUnionFinSelection (Topology.omegaCoversIn {U : Set X | P U})
      (Topology.gammaCoversIn {U : Set X | P U}) :=
    (Topology.hasUnionFinSelection_properCoversIn_iff_omegaCoversIn
      (fun _ hU _ hV ↦ hunion hU hV) _).mp hS
  have hevt_om :=
    (Topology.hasUnionFinSelection_omegaCoversIn_gamma_iff_eventually_mem
      (fun _ hU _ hV ↦ hinter hU hV) (fun _ hU _ hV ↦ hunion hU hV)).mp hOm
  intro 𝒜 h𝒜
  let HasFinSub : ℕ → Prop := fun k ↦ ∃ F ⊆ 𝒜 k, F.Finite ∧ ⋃₀ F = univ
  let J : Set ℕ := {k : ℕ | ¬ HasFinSub k}
  by_cases hJfin : J.Finite
  · choose F hFsub hFfin hFcov using fun (k : ℕ) (hk : HasFinSub k) ↦ hk
    refine ⟨fun k ↦ if hk : HasFinSub k then F k hk else ∅, fun k ↦ ?_, fun x ↦ ?_⟩
    · by_cases hk : HasFinSub k
      · simp only [hk, ↓reduceDIte]; exact ⟨hFsub k hk, hFfin k hk⟩
      · simp only [hk, ↓reduceDIte]; exact ⟨empty_subset _, finite_empty⟩
    · rw [← Nat.cofinite_eq_atTop]
      refine (Filter.eventually_cofinite.mpr hJfin).mono fun k hk ↦ ?_
      have hk' : HasFinSub k := by simpa only [J, mem_ofPred_eq, not_not] using hk
      simp only [hk', ↓reduceDIte, hFcov k hk', mem_univ]
  · have hJinf : J.Infinite := hJfin
    have : Infinite J := hJinf.to_subtype
    let e : ℕ ↪o ℕ := Nat.orderEmbeddingOfSet J
    have he_range : range e = J := Nat.orderEmbeddingOfSet_range J
    have he_mem : ∀ m : ℕ, e m ∈ J := fun m ↦ he_range ▸ mem_range_self m
    have hneX : Nonempty X := by
      by_contra hne
      apply he_mem 0
      exact ⟨∅, empty_subset _, finite_empty, eq_univ_iff_forall.mpr fun x ↦ (hne ⟨x⟩).elim⟩
    let 𝒲 : ℕ → Set (Set X) := fun m ↦
      {W : Set X | ∃ F ⊆ 𝒜 (e m), F.Finite ∧ F.Nonempty ∧ ⋃₀ F = W}
    have h𝒲 : ∀ m, 𝒲 m ∈ Topology.omegaCoversIn {U : Set X | P U} := fun m ↦ by
      refine Topology.mem_omegaCoversIn_iff.mpr ⟨?_,
        Topology.isOmegaCover_iff_isUnrestrictedOmegaCover.mpr ⟨?_, ?_⟩⟩
      · rintro _ ⟨F, hFs, hFf, hFn, rfl⟩
        induction F, hFf using Set.Finite.induction_on with
        | empty => exact False.elim (not_nonempty_empty hFn)
        | @insert U S hUS hSf ih =>
          rw [sUnion_insert]
          by_cases hSne : S.Nonempty
          · exact hunion ((h𝒜 (e m)).1 U (hFs (mem_insert U S)))
              (ih (subset_trans (subset_insert U S) hFs) hSne)
          · rw [not_nonempty_iff_eq_empty.mp hSne, sUnion_empty, union_empty]
            exact (h𝒜 (e m)).1 U (hFs (mem_insert U S))
      · refine Topology.isUnrestrictedOmegaCover_iff.mpr fun G ↦ ?_
        by_cases hG : G.Nonempty
        · choose f hf𝒜 hxf using fun x : X ↦ mem_sUnion.mp ((h𝒜 (e m)).2.symm ▸ mem_univ x)
          refine ⟨⋃₀ (f '' (G : Set X)), ⟨f '' (G : Set X), ?_, G.finite_toSet.image f,
            (Finset.coe_nonempty.mpr hG).image f, rfl⟩,
            fun x hx ↦ mem_sUnion.mpr ⟨f x, ⟨x, hx, rfl⟩, hxf x⟩⟩
          rintro _ ⟨x, _, rfl⟩; exact hf𝒜 x
        · obtain ⟨x₀⟩ := hneX
          obtain ⟨U, hU𝒜, _⟩ := mem_sUnion.mp ((h𝒜 (e m)).2.symm ▸ mem_univ x₀)
          refine ⟨U, ⟨{U}, singleton_subset_iff.mpr hU𝒜, finite_singleton U,
            singleton_nonempty U, sUnion_singleton U⟩, ?_⟩
          simp [Finset.not_nonempty_iff_eq_empty.mp hG]
      · rintro ⟨F, hFs, hFf, _, hFc⟩
        exact he_mem m ⟨F, hFs, hFf, hFc⟩
    obtain ⟨𝒱, h𝒱, hres⟩ := hevt_om 𝒲 h𝒲
    have hV_lift : ∀ m, ∃ V ⊆ 𝒜 (e m), V.Finite ∧ ⋃₀ V = ⋃₀ 𝒱 m := fun m ↦ by
      choose F hFs hFf _ hFc using fun W : 𝒱 m ↦ (h𝒱 m).1 W.2
      refine ⟨⋃ W : 𝒱 m, F W, iUnion_subset hFs,
        have : Finite (𝒱 m) := (h𝒱 m).2.to_subtype; finite_iUnion hFf, ?_⟩
      rw [sUnion_iUnion]; ext x; simp only [mem_iUnion, mem_sUnion, Subtype.exists]
      refine ⟨fun ⟨W, hW, hx⟩ ↦ ⟨W, hW, ?_⟩, fun ⟨W, hW, hx⟩ ↦ ⟨W, hW, ?_⟩⟩
      · have hc : ⋃₀ F ⟨W, hW⟩ = W := hFc ⟨W, hW⟩
        exact hc ▸ mem_sUnion.mpr hx
      · have hc : ⋃₀ F ⟨W, hW⟩ = W := hFc ⟨W, hW⟩
        exact mem_sUnion.mp (hc.symm ▸ hx)
    choose VJ hVJsub hVJfin hVJeq using hV_lift
    have hevtJ : ∀ x : X, ∀ᶠ m in atTop, x ∈ ⋃₀ VJ m := by
      rcases hres with hevt | ⟨m, hm⟩
      · exact fun x ↦ (hevt x).mono fun m hxm ↦ (hVJeq m).symm ▸ hxm
      · exact False.elim (he_mem m ⟨VJ m, hVJsub m, hVJfin m, (hVJeq m).trans hm⟩)
    choose FI hFIsub hFIfin hFIcov using fun (k : ℕ) (hk : HasFinSub k) ↦ hk
    have hJ_inv : ∀ k, k ∈ J → ∃ m, e m = k := fun k hk ↦ by rwa [← he_range] at hk
    let inv : ℕ → ℕ := fun k ↦ if hk : k ∈ J then Classical.choose (hJ_inv k hk) else 0
    have hinv_eq : ∀ k, ¬ HasFinSub k → e (inv k) = k := fun k hk ↦ by
      have hkJ : k ∈ J := hk
      simpa only [inv, hkJ, ↓reduceDIte] using Classical.choose_spec (hJ_inv k hkJ)
    let ℬ : ℕ → Set (Set X) := fun k ↦
      if hk : HasFinSub k then FI k hk else VJ (inv k)
    refine ⟨ℬ, fun k ↦ ?_, fun x ↦ ?_⟩
    · by_cases hk : HasFinSub k
      · simp only [ℬ, hk, ↓reduceDIte]; exact ⟨hFIsub k hk, hFIfin k hk⟩
      · simp only [ℬ, hk, ↓reduceDIte]
        have heq : e (inv k) = k := hinv_eq k hk
        exact ⟨by simpa only [heq] using hVJsub (inv k), hVJfin (inv k)⟩
    · obtain ⟨M, hM⟩ := eventually_atTop.mp (hevtJ x)
      refine eventually_atTop.mpr ⟨e M, fun k hk ↦ ?_⟩
      by_cases hkF : HasFinSub k
      · simp only [ℬ, hkF, ↓reduceDIte, hFIcov k hkF, mem_univ]
      · simp only [ℬ, hkF, ↓reduceDIte]
        have heq : e (inv k) = k := hinv_eq k hkF
        have hMle : M ≤ inv k := e.le_iff_le.mp (heq.symm ▸ hk)
        exact hM (inv k) hMle

/-- The Hurewicz property of $X$ is equivalent to the canonical selection principle
$U_{\mathrm{fin}}(\mathcal{O}, \Gamma)$ (`Topology.HasUnionFinSelection`). -/
theorem isHurewiczSpace_iff_hasUnionFinSelection :
    IsHurewiczSpace X ↔
      Topology.HasUnionFinSelection (Topology.properCoversIn {U : Set X | IsOpen U})
        (Topology.gammaCoversIn {U : Set X | IsOpen U}) :=
  ⟨fun h ↦ hasUnionFinSelection_properCoversIn_of_hurewicz isOpen_empty
    (fun hU hV ↦ hU.union hV) ((isHurewiczSpace_iff X).mp h),
   fun h ↦ (isHurewiczSpace_iff X).mpr
    (hurewicz_of_hasUnionFinSelection_properCoversIn (fun hU hV ↦ hU.inter hV)
      (fun hU hV ↦ hU.union hV) h)⟩

/-- The mildly Hurewicz property of $X$ is equivalent to the canonical selection principle
$U_{\mathrm{fin}}(\mathcal{CO}, c\text{-}\Gamma)$ (`Topology.HasUnionFinSelection`). -/
theorem isMildlyHurewiczSpace_iff_hasUnionFinSelection :
    IsMildlyHurewiczSpace X ↔
      Topology.HasUnionFinSelection (Topology.properCoversIn {U : Set X | IsClopen U})
        (Topology.gammaCoversIn {U : Set X | IsClopen U}) :=
  ⟨fun h ↦ hasUnionFinSelection_properCoversIn_of_hurewicz isClopen_empty
    (fun hU hV ↦ hU.union hV) ((isMildlyHurewiczSpace_iff X).mp h),
   fun h ↦ (isMildlyHurewiczSpace_iff X).mpr
    (hurewicz_of_hasUnionFinSelection_properCoversIn (fun hU hV ↦ hU.inter hV)
      (fun hU hV ↦ hU.union hV) h)⟩

/-- The $\theta$-Hurewicz property of $X$ is equivalent to the canonical selection principle
$U_{\mathrm{fin}}(\theta\text{-}\mathcal{O}, \theta\text{-}\Gamma)$
(`Topology.HasUnionFinSelection`). -/
theorem isThetaHurewiczSpace_iff_hasUnionFinSelection :
    IsThetaHurewiczSpace X ↔
      Topology.HasUnionFinSelection (Topology.properCoversIn {U : Set X | IsThetaOpen U})
        (Topology.gammaCoversIn {U : Set X | IsThetaOpen U}) :=
  ⟨fun h ↦ hasUnionFinSelection_properCoversIn_of_hurewicz isThetaOpen_empty
    (fun hU hV ↦ isThetaOpen_union hU hV) ((isThetaHurewiczSpace_iff X).mp h),
   fun h ↦ (isThetaHurewiczSpace_iff X).mpr
    (hurewicz_of_hasUnionFinSelection_properCoversIn (fun hU hV ↦ hU.inter hV)
      (fun hU hV ↦ isThetaOpen_union hU hV) h)⟩

/-- The $\alpha$-Hurewicz property of $X$ is equivalent to the canonical selection principle
$U_{\mathrm{fin}}(\alpha\text{-}\mathcal{O}, \alpha\text{-}\Gamma)$
(`Topology.HasUnionFinSelection`). -/
theorem isAlphaHurewiczSpace_iff_hasUnionFinSelection :
    IsAlphaHurewiczSpace X ↔
      Topology.HasUnionFinSelection (Topology.properCoversIn {U : Set X | IsAlphaOpen U})
        (Topology.gammaCoversIn {U : Set X | IsAlphaOpen U}) :=
  ⟨fun h ↦ hasUnionFinSelection_properCoversIn_of_hurewicz isAlphaOpen_empty
    (fun hU hV ↦ isAlphaOpen_union hU hV) ((isAlphaHurewiczSpace_iff X).mp h),
   fun h ↦ (isAlphaHurewiczSpace_iff X).mpr
    (hurewicz_of_hasUnionFinSelection_properCoversIn (fun hU hV ↦ isAlphaOpen_inter hU hV)
      (fun hU hV ↦ isAlphaOpen_union hU hV) h)⟩

/-- Every semi-Hurewicz space satisfies the canonical selection principle
$U_{\mathrm{fin}}(s\text{-}\mathcal{O}, s\text{-}\Gamma)$ (`Topology.HasUnionFinSelection`). -/
theorem IsSemiHurewiczSpace.hasUnionFinSelection (h : IsSemiHurewiczSpace X) :
    Topology.HasUnionFinSelection (Topology.properCoversIn {U : Set X | IsSemiOpen U})
      (Topology.gammaCoversIn {U : Set X | IsSemiOpen U}) :=
  hasUnionFinSelection_properCoversIn_of_hurewicz isOpen_empty.isSemiOpen
    (fun hU hV ↦ by
      rw [← sUnion_pair]
      exact IsSemiOpen.sUnion fun W hW ↦ by rcases hW with rfl | rfl <;> assumption)
    ((isSemiHurewiczSpace_iff X).mp h)

end SelectionPrinciples

/-! ### Section 3: Generalized continuity and openness of mappings -/

section GeneralizedMappings

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map $f : X \to Y$ is **$\alpha$-continuous** (Mashhour--Abd El-Monsef--El-Deeb 1982) if the
preimage of every open subset of $Y$ is $\alpha$-open in $X$. -/
def IsAlphaContinuous (f : X → Y) : Prop :=
  ∀ U : Set Y, IsOpen U → IsAlphaOpen (f ⁻¹' U)

theorem isAlphaContinuous_def (f : X → Y) :
    IsAlphaContinuous f = (∀ U : Set Y, IsOpen U → IsAlphaOpen (f ⁻¹' U)) := by
  rfl

@[simp, grind =]
theorem isAlphaContinuous_iff {f : X → Y} :
    IsAlphaContinuous f ↔ ∀ U : Set Y, IsOpen U → IsAlphaOpen (f ⁻¹' U) :=
  Iff.rfl

/-- A map $f : X \to Y$ is **$\alpha$-irresolute** (Maheshwari--Thakur 1980) if the preimage of
every $\alpha$-open subset of $Y$ is $\alpha$-open in $X$. -/
def IsAlphaIrresolute (f : X → Y) : Prop :=
  ∀ U : Set Y, IsAlphaOpen U → IsAlphaOpen (f ⁻¹' U)

theorem isAlphaIrresolute_def (f : X → Y) :
    IsAlphaIrresolute f = (∀ U : Set Y, IsAlphaOpen U → IsAlphaOpen (f ⁻¹' U)) := by
  rfl

@[simp, grind =]
theorem isAlphaIrresolute_iff {f : X → Y} :
    IsAlphaIrresolute f ↔ ∀ U : Set Y, IsAlphaOpen U → IsAlphaOpen (f ⁻¹' U) :=
  Iff.rfl

/-- A map $f : X \to Y$ is **$\alpha$-open** if the image of every $\alpha$-open subset of $X$ is
$\alpha$-open in $Y$. -/
def IsAlphaOpenMap (f : X → Y) : Prop :=
  ∀ U : Set X, IsAlphaOpen U → IsAlphaOpen (f '' U)

theorem isAlphaOpenMap_def (f : X → Y) :
    IsAlphaOpenMap f = (∀ U : Set X, IsAlphaOpen U → IsAlphaOpen (f '' U)) := by
  rfl

@[simp, grind =]
theorem isAlphaOpenMap_iff {f : X → Y} :
    IsAlphaOpenMap f ↔ ∀ U : Set X, IsAlphaOpen U → IsAlphaOpen (f '' U) :=
  Iff.rfl

/-- A map $f : X \to Y$ is **strongly $\alpha$-open** if the image of every $\alpha$-open subset
of $X$ is open in $Y$. -/
def IsStronglyAlphaOpenMap (f : X → Y) : Prop :=
  ∀ U : Set X, IsAlphaOpen U → IsOpen (f '' U)

theorem isStronglyAlphaOpenMap_def (f : X → Y) :
    IsStronglyAlphaOpenMap f = (∀ U : Set X, IsAlphaOpen U → IsOpen (f '' U)) := by
  rfl

@[simp, grind =]
theorem isStronglyAlphaOpenMap_iff {f : X → Y} :
    IsStronglyAlphaOpenMap f ↔ ∀ U : Set X, IsAlphaOpen U → IsOpen (f '' U) :=
  Iff.rfl

/-- A map $f : X \to Y$ is **$\theta$-continuous** (Fomin 1941) if for every $x \in X$ and every
open set $B \subseteq Y$ containing $f(x)$, there exists an open set $A \subseteq X$ containing $x$
such that $f(\overline{A}) \subseteq \overline{B}$. -/
def IsThetaContinuous (f : X → Y) : Prop :=
  ∀ (x : X) (B : Set Y), IsOpen B → f x ∈ B →
    ∃ A : Set X, IsOpen A ∧ x ∈ A ∧ f '' closure A ⊆ closure B

theorem isThetaContinuous_def (f : X → Y) :
    IsThetaContinuous f =
      (∀ (x : X) (B : Set Y), IsOpen B → f x ∈ B →
        ∃ A : Set X, IsOpen A ∧ x ∈ A ∧ f '' closure A ⊆ closure B) := by
  rfl

@[simp, grind =]
theorem isThetaContinuous_iff {f : X → Y} :
    IsThetaContinuous f ↔
      ∀ (x : X) (B : Set Y), IsOpen B → f x ∈ B →
        ∃ A : Set X, IsOpen A ∧ x ∈ A ∧ f '' closure A ⊆ closure B :=
  Iff.rfl

/-- A map $f : X \to Y$ is **strongly $\theta$-continuous** (Long--Herrington 1981) if for every
$x \in X$ and every open set $B \subseteq Y$ containing $f(x)$, there exists an open set
$A \subseteq X$ containing $x$ such that $f(\overline{A}) \subseteq B$. -/
def IsStronglyThetaContinuous (f : X → Y) : Prop :=
  ∀ (x : X) (B : Set Y), IsOpen B → f x ∈ B →
    ∃ A : Set X, IsOpen A ∧ x ∈ A ∧ f '' closure A ⊆ B

theorem isStronglyThetaContinuous_def (f : X → Y) :
    IsStronglyThetaContinuous f =
      (∀ (x : X) (B : Set Y), IsOpen B → f x ∈ B →
        ∃ A : Set X, IsOpen A ∧ x ∈ A ∧ f '' closure A ⊆ B) := by
  rfl

@[simp, grind =]
theorem isStronglyThetaContinuous_iff {f : X → Y} :
    IsStronglyThetaContinuous f ↔
      ∀ (x : X) (B : Set Y), IsOpen B → f x ∈ B →
        ∃ A : Set X, IsOpen A ∧ x ∈ A ∧ f '' closure A ⊆ B :=
  Iff.rfl

/-- Every continuous map is $\alpha$-continuous. -/
theorem IsAlphaContinuous.of_continuous {f : X → Y} (hf : Continuous f) : IsAlphaContinuous f :=
  fun _ hU ↦ (hU.preimage hf).isAlphaOpen

/-- Every strongly $\theta$-continuous map is $\theta$-continuous. -/
theorem IsStronglyThetaContinuous.isThetaContinuous {f : X → Y}
    (hf : IsStronglyThetaContinuous f) : IsThetaContinuous f :=
  fun x B hBo hfx ↦
    let ⟨A, hAo, hxA, hAB⟩ := hf x B hBo hfx
    ⟨A, hAo, hxA, hAB.trans subset_closure⟩

/-- Every continuous map is $\theta$-continuous. -/
theorem IsThetaContinuous.of_continuous {f : X → Y} (hf : Continuous f) : IsThetaContinuous f :=
  fun _ B hBo hfx ↦ ⟨f ⁻¹' B, hBo.preimage hf, hfx,
    (image_closure_subset_closure_image hf).trans (closure_mono (image_preimage_subset f B))⟩

/-- Under a strongly $\theta$-continuous map $f : X \to Y$, the preimage of every open set in $Y$
is $\theta$-open in $X$. -/
theorem IsStronglyThetaContinuous.isThetaOpen_preimage {f : X → Y}
    (hf : IsStronglyThetaContinuous f) {B : Set Y} (hB : IsOpen B) :
    IsThetaOpen (f ⁻¹' B) :=
  isThetaOpen_iff.mpr fun x hx ↦
    let ⟨A, hAo, hxA, hAB⟩ := hf x B hB hx
    ⟨A, hAo, hxA, image_subset_iff.mp hAB⟩

/-- Under a $\theta$-continuous map $f : X \to Y$, the preimage of every $\theta$-open set in $Y$
is $\theta$-open in $X$. -/
theorem IsThetaContinuous.isThetaOpen_preimage {f : X → Y}
    (hf : IsThetaContinuous f) {U : Set Y} (hU : IsThetaOpen U) :
    IsThetaOpen (f ⁻¹' U) :=
  isThetaOpen_iff.mpr fun x hx ↦
    let ⟨B, hBo, hfxB, hBU⟩ := isThetaOpen_iff.mp hU (f x) hx
    let ⟨A, hAo, hxA, hAB⟩ := hf x B hBo hfxB
    ⟨A, hAo, hxA, image_subset_iff.mp (hAB.trans hBU)⟩

end GeneralizedMappings

end Papers.arxiv_2307_00487
