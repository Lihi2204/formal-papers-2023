module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Klyachko, Mikhail S. Terekhov,
   "Invariant systems of weighted representatives", arXiv:2306.11883 (v3),
   https://arxiv.org/abs/2306.11883, DOI: https://doi.org/10.1007/s10801-025-01400-y. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.GroupTheory.Coset.MultiCover

/-!
# Symmetrization of Systems of Multiple Representatives and Theorem KL

Formalizes the group-action multiple-representative symmetrization theory of Section 3 and Theorem
KL of Klyachko–Terekhov (`DOR-PR-E.TEX`):

1. **Multiple representative systems and invariant families**:
   `IsMultipleRepSystem`, `maxCard`, `IsInvariantSet`, `IsFamilyInvariant`, and the explicit
   orbit-density threshold set `symmetrizeMultiRep`.
2. **Symmetrization via Sun's theorem** (`symmetrizeMultiRep_spec`, `exists_symmetrizeMultiRep`):
   For `0 < k`, a `G`-invariant family `ℱ` of finite subsets of bounded size `≤ m`, and a finite
   `k`-multiple representative system `X`, `Y = symmetrizeMultiRep G k m X` is a finite
   `G`-invariant `1`-multiple representative system satisfying
   `k * Y.ncard ≤ (X ∩ Y).ncard * m ≤ X.ncard * m`.
3. **Theorem KL and sharp `k`-multiple bound**:
   Theorem KL at `k = 1` (`theoremKL_symmetrizeMultiRep`, `theoremKL`) and the sharp `k`-multiple
   invariant bound `Y.ncard ≤ X.ncard * (m - k + 1)` (`exists_k_multiple_invariant_rep`), proved
   under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2306.11883».IsMultipleRepSystem`, `Papers.«arxiv-2306.11883».maxCard`,
  `Papers.«arxiv-2306.11883».IsInvariantSet`, `Papers.«arxiv-2306.11883».IsFamilyInvariant`,
  `Papers.«arxiv-2306.11883».symmetrizeMultiRep`.
- `Papers.«arxiv-2306.11883».symmetrizeMultiRep_spec`,
  `Papers.«arxiv-2306.11883».symmetrizeMultiRep_spec_maxCard`,
  `Papers.«arxiv-2306.11883».exists_symmetrizeMultiRep`,
  `Papers.«arxiv-2306.11883».theoremKL_symmetrizeMultiRep`,
  `Papers.«arxiv-2306.11883».theoremKL`,
  `Papers.«arxiv-2306.11883».exists_k_multiple_invariant_rep`.

## Source correspondence

- `DOR-PR-E.TEX`:
  - Theorem KL `[KL21]` (lines 83–99): `theoremKL`, `theoremKL_symmetrizeMultiRep`.
  - Symmetrization of systems of multiple representatives (lines 110–141, §3 lines 540–614):
    `symmetrizeMultiRep_spec`, `symmetrizeMultiRep_spec_maxCard`, `exists_symmetrizeMultiRep`,
    `exists_k_multiple_invariant_rep`.
-/

public section

namespace Papers.arxiv_2306_11883

open scoped Pointwise BigOperators

/-! ### 1. Multiple Representative Systems and Invariant Families -/

section Defs

section SetDefs

variable {U : Type*}

/-- A subset `X : Set U` is a *`k`-multiple system of representatives* for `ℱ : Set (Set U)` if
every `F ∈ ℱ` intersects `X` in at least `k` elements. -/
def IsMultipleRepSystem (k : ℕ) (ℱ : Set (Set U)) (X : Set U) : Prop :=
  ∀ F ∈ ℱ, k ≤ (X ∩ F).ncard

/-- Definitional equality for `IsMultipleRepSystem`. -/
theorem isMultipleRepSystem_def (k : ℕ) (ℱ : Set (Set U)) (X : Set U) :
    IsMultipleRepSystem k ℱ X = ∀ F ∈ ℱ, k ≤ (X ∩ F).ncard := by rfl

/-- Characterization of `IsMultipleRepSystem`. -/
@[simp, grind =]
theorem isMultipleRepSystem_iff {k : ℕ} {ℱ : Set (Set U)} {X : Set U} :
    IsMultipleRepSystem k ℱ X ↔ ∀ F ∈ ℱ, k ≤ (X ∩ F).ncard := by rfl

/-- Lowering the multiplicity `k₁ ≤ k₂` preserves `IsMultipleRepSystem`. -/
theorem IsMultipleRepSystem.mono_left {k₁ k₂ : ℕ} {ℱ : Set (Set U)} {X : Set U}
    (hX : IsMultipleRepSystem k₂ ℱ X) (hk : k₁ ≤ k₂) :
    IsMultipleRepSystem k₁ ℱ X :=
  fun F hF ↦ hk.trans (hX F hF)

/-- Enlarging a `k`-multiple representative system `X ⊆ Y` preserves `IsMultipleRepSystem` when
every member of `ℱ` is finite. -/
theorem IsMultipleRepSystem.mono_set {k : ℕ} {ℱ : Set (Set U)} {X Y : Set U}
    (hX : IsMultipleRepSystem k ℱ X) (hXY : X ⊆ Y) (hℱ : ∀ F ∈ ℱ, F.Finite) :
    IsMultipleRepSystem k ℱ Y :=
  fun F hF ↦ (hX F hF).trans (Set.ncard_le_ncard
    (Set.inter_subset_inter_left F hXY) ((hℱ F hF).subset Set.inter_subset_right))

/-- A `1`-multiple representative system is a set intersecting every member of `ℱ`. -/
theorem isMultipleRepSystem_one_iff {ℱ : Set (Set U)} (hℱ : ∀ F ∈ ℱ, F.Finite) {X : Set U} :
    IsMultipleRepSystem 1 ℱ X ↔ ∀ F ∈ ℱ, (X ∩ F).Nonempty := by
  refine forall₂_congr fun F hF ↦ ?_
  rw [Nat.succ_le_iff, Set.ncard_pos ((hℱ F hF).subset Set.inter_subset_right)]

/-- The maximum cardinality `maxCard ℱ` of sets in `ℱ : Set (Set U)` (defined via `sSup` in
`ℕ`, equal to `0` when `ℱ = ∅`). -/
noncomputable def maxCard (ℱ : Set (Set U)) : ℕ :=
  sSup (Set.ncard '' ℱ)

/-- Definitional equality for `maxCard`. -/
theorem maxCard_def (ℱ : Set (Set U)) : maxCard ℱ = sSup (Set.ncard '' ℱ) := by rfl

/-- The maximum cardinality of the empty family is `0`. -/
@[simp]
theorem maxCard_empty : maxCard (∅ : Set (Set U)) = 0 := by
  rw [maxCard_def]
  simp

/-- Every member of a size-bounded family `ℱ` has cardinality at most `maxCard ℱ`. -/
theorem ncard_le_maxCard {ℱ : Set (Set U)} (hbdd : BddAbove (Set.ncard '' ℱ))
    {F : Set U} (hF : F ∈ ℱ) : F.ncard ≤ maxCard ℱ :=
  le_csSup hbdd ⟨F, hF, rfl⟩

/-- If every member of `ℱ` has cardinality at most `m`, then `maxCard ℱ ≤ m`. -/
theorem maxCard_le_of_forall {ℱ : Set (Set U)} {m : ℕ} (hm : ∀ F ∈ ℱ, F.ncard ≤ m) :
    maxCard ℱ ≤ m := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simp
  · refine csSup_le (hne.image Set.ncard) ?_
    rintro _ ⟨F, hF, rfl⟩
    exact hm F hF

/-- Any nonempty size-bounded family `ℱ` attains `maxCard ℱ`. -/
theorem exists_ncard_eq_maxCard {ℱ : Set (Set U)} (hne : ℱ.Nonempty)
    (hbdd : BddAbove (Set.ncard '' ℱ)) : ∃ F ∈ ℱ, F.ncard = maxCard ℱ := by
  obtain ⟨B, hB⟩ := hbdd
  have hsub : Set.ncard '' ℱ ⊆ Set.Iic B := fun _ hx ↦ hB hx
  have hfin : (Set.ncard '' ℱ).Finite := (Set.finite_Iic B).subset hsub
  obtain ⟨F, hF, hFeq⟩ := (hne.image Set.ncard).csSup_mem hfin
  exact ⟨F, hF, hFeq⟩

end SetDefs

section Actions

variable (G : Type*) {U : Type*} [Group G] [MulAction G U]

/-- A subset `Y : Set U` is *`G`-invariant* if `g • Y = Y` for every `g : G`. -/
def IsInvariantSet (Y : Set U) : Prop :=
  ∀ g : G, g • Y = Y

/-- Definitional equality for `IsInvariantSet`. -/
theorem isInvariantSet_def (Y : Set U) : IsInvariantSet G Y = ∀ g : G, g • Y = Y := by rfl

/-- The empty set is `G`-invariant. -/
theorem isInvariantSet_empty : IsInvariantSet G (∅ : Set U) := by
  rw [isInvariantSet_def]
  simp

/-- The universal set is `G`-invariant. -/
theorem isInvariantSet_univ : IsInvariantSet G (Set.univ : Set U) := by
  rw [isInvariantSet_def]
  simp

/-- A family `ℱ : Set (Set U)` is *`G`-invariant* if `g • F ∈ ℱ` for every `g : G` and
`F ∈ ℱ`. -/
def IsFamilyInvariant (ℱ : Set (Set U)) : Prop :=
  ∀ (g : G) (F : Set U), F ∈ ℱ → g • F ∈ ℱ

/-- Definitional equality for `IsFamilyInvariant`. -/
theorem isFamilyInvariant_def (ℱ : Set (Set U)) :
    IsFamilyInvariant G ℱ = ∀ (g : G) (F : Set U), F ∈ ℱ → g • F ∈ ℱ := by rfl

/-- The explicit orbit-union set for multiple-representative symmetrization, with the finiteness
guard `(MulAction.orbit G y).Finite` avoiding `Set.ncard = 0` on infinite orbits. -/
def symmetrizeMultiRep (k m : ℕ) (X : Set U) : Set U :=
  {y : U | (MulAction.orbit G y).Finite ∧
    k * (MulAction.orbit G y).ncard ≤ ((MulAction.orbit G y) ∩ X).ncard * m}

/-- Definitional equality for `symmetrizeMultiRep`. -/
theorem symmetrizeMultiRep_def (k m : ℕ) (X : Set U) :
    symmetrizeMultiRep G k m X =
      {y : U | (MulAction.orbit G y).Finite ∧
        k * (MulAction.orbit G y).ncard ≤ ((MulAction.orbit G y) ∩ X).ncard * m} := by rfl

end Actions

section ActionsAPI

variable {G U : Type*} [Group G] [MulAction G U]

/-- Characterization of `IsInvariantSet`. -/
@[simp, grind =]
theorem isInvariantSet_iff {Y : Set U} : IsInvariantSet G Y ↔ ∀ g : G, g • Y = Y := by rfl

/-- Pointwise membership characterization of `IsInvariantSet`. -/
theorem isInvariantSet_iff_forall_mem {Y : Set U} :
    IsInvariantSet G Y ↔ ∀ (g : G) (y : U), y ∈ Y → g • y ∈ Y := by
  refine ⟨fun h g y hy ↦ h g ▸ Set.smul_mem_smul_set hy, fun h g ↦ ?_⟩
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact h g y hy
  · intro y hy
    refine ⟨g⁻¹ • y, h g⁻¹ y hy, ?_⟩
    simp

/-- Equivalence membership characterization of `IsInvariantSet`. -/
theorem isInvariantSet_iff_mem_iff {Y : Set U} :
    IsInvariantSet G Y ↔ ∀ (g : G) (y : U), g • y ∈ Y ↔ y ∈ Y := by
  rw [isInvariantSet_iff_forall_mem]
  refine ⟨fun h g y ↦ ⟨fun hgy ↦ ?_, h g y⟩, fun h g y hy ↦ (h g y).mpr hy⟩
  simpa using h g⁻¹ (g • y) hgy

/-- The union of two `G`-invariant sets is `G`-invariant. -/
theorem IsInvariantSet.union {X Y : Set U} (hX : IsInvariantSet G X)
    (hY : IsInvariantSet G Y) : IsInvariantSet G (X ∪ Y) := by
  rw [isInvariantSet_iff_forall_mem] at hX hY ⊢
  rintro g u (hu | hu)
  · exact Or.inl (hX g u hu)
  · exact Or.inr (hY g u hu)

/-- The intersection of two `G`-invariant sets is `G`-invariant. -/
theorem IsInvariantSet.inter {X Y : Set U} (hX : IsInvariantSet G X)
    (hY : IsInvariantSet G Y) : IsInvariantSet G (X ∩ Y) := by
  rw [isInvariantSet_iff_forall_mem] at hX hY ⊢
  exact fun g u ⟨huX, huY⟩ ↦ ⟨hX g u huX, hY g u huY⟩

/-- The set difference of two `G`-invariant sets is `G`-invariant. -/
theorem IsInvariantSet.sdiff {X Y : Set U} (hX : IsInvariantSet G X)
    (hY : IsInvariantSet G Y) : IsInvariantSet G (X \ Y) := by
  rw [isInvariantSet_iff_mem_iff] at hX hY ⊢
  intro g u
  simp [hX g u, hY g u]

/-- The complement of a `G`-invariant set is `G`-invariant. -/
theorem IsInvariantSet.compl {Y : Set U} (hY : IsInvariantSet G Y) :
    IsInvariantSet G Yᶜ := by
  rw [Set.compl_eq_univ_sdiff]
  exact (isInvariantSet_univ G).sdiff hY

/-- Characterization of `IsFamilyInvariant`. -/
@[simp, grind =]
theorem isFamilyInvariant_iff {ℱ : Set (Set U)} :
    IsFamilyInvariant G ℱ ↔ ∀ (g : G) (F : Set U), F ∈ ℱ → g • F ∈ ℱ := by rfl

/-- Membership characterization for `symmetrizeMultiRep`. -/
@[simp, grind =]
theorem mem_symmetrizeMultiRep_iff {k m : ℕ} {X : Set U} {y : U} :
    y ∈ symmetrizeMultiRep G k m X ↔
      (MulAction.orbit G y).Finite ∧
        k * (MulAction.orbit G y).ncard ≤ ((MulAction.orbit G y) ∩ X).ncard * m := by rfl

end ActionsAPI

section ActionsExplicit

variable (G : Type*) {U : Type*} [Group G] [MulAction G U]

/-- The set `symmetrizeMultiRep G k m X` is `G`-invariant. -/
theorem isInvariantSet_symmetrizeMultiRep (k m : ℕ) (X : Set U) :
    IsInvariantSet G (symmetrizeMultiRep G k m X) := by
  rw [isInvariantSet_iff_forall_mem]
  intro g y hy
  rwa [mem_symmetrizeMultiRep_iff, MulAction.orbit_smul]

end ActionsExplicit

end Defs

/-! ### 2. Symmetrization of Multiple Representatives and Theorem KL -/

section Symmetrize

variable {G U : Type*} [Group G] [MulAction G U]

private lemma symmetrizeMultiRep_finite_and_bound (k m : ℕ) (hk : 0 < k) {X : Set U}
    (hX_fin : X.Finite) :
    let Y := symmetrizeMultiRep G k m X
    Y.Finite ∧ k * Y.ncard ≤ (X ∩ Y).ncard * m ∧ k * Y.ncard ≤ X.ncard * m := by
  classical
  intro Y
  have hY_inv : IsInvariantSet G Y := isInvariantSet_symmetrizeMultiRep G k m X
  have hsub_union : Y ⊆ ⋃ x ∈ (X ∩ Y), MulAction.orbit G x := by
    intro y hy
    obtain ⟨hOfin, hle⟩ := mem_symmetrizeMultiRep_iff.mp hy
    have hO_pos : 0 < (MulAction.orbit G y).ncard :=
      (Set.ncard_pos hOfin).mpr ⟨y, MulAction.mem_orbit_self y⟩
    have hOX_pos : 0 < ((MulAction.orbit G y) ∩ X).ncard := by
      by_contra h0
      have heq0 : ((MulAction.orbit G y) ∩ X).ncard = 0 := by omega
      rw [heq0, zero_mul] at hle
      have hmul_pos : 0 < k * (MulAction.orbit G y).ncard := Nat.mul_pos hk hO_pos
      omega
    obtain ⟨x, hxO, hxX⟩ := (Set.ncard_pos (hOfin.subset Set.inter_subset_left)).mp hOX_pos
    have horb_eq : MulAction.orbit G x = MulAction.orbit G y :=
      MulAction.orbit_eq_iff.mpr hxO
    have hxY : x ∈ Y := by
      rw [mem_symmetrizeMultiRep_iff, horb_eq]
      exact ⟨hOfin, hle⟩
    exact Set.mem_iUnion₂.mpr ⟨x, ⟨hxX, hxY⟩, horb_eq.symm ▸ MulAction.mem_orbit_self y⟩
  have hY_fin : Y.Finite := by
    refine ((hX_fin.subset Set.inter_subset_left).biUnion ?_).subset hsub_union
    rintro x ⟨_, hxY⟩
    exact (mem_symmetrizeMultiRep_iff.mp hxY).1
  let Yfin : Finset U := hY_fin.toFinset
  let Xfin : Finset U := hX_fin.toFinset
  let XYfin : Finset U := (hX_fin.subset (Set.inter_subset_left (s := X) (t := Y))).toFinset
  let 𝒪 : Finset (Set U) := Yfin.image (MulAction.orbit G)
  have hO_spec : ∀ O ∈ 𝒪, ∃ y ∈ Y, O = MulAction.orbit G y := by
    intro O hO
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hO
    exact ⟨y, hY_fin.mem_toFinset.mp hy, rfl⟩
  have hO_fin : ∀ O ∈ 𝒪, O.Finite := fun O hO ↦ by
    obtain ⟨y, hy, rfl⟩ := hO_spec O hO
    exact (mem_symmetrizeMultiRep_iff.mp hy).1
  have hO_sub_Y : ∀ O ∈ 𝒪, O ⊆ Y := fun O hO ↦ by
    obtain ⟨y, hy, rfl⟩ := hO_spec O hO
    rintro _ ⟨g, rfl⟩
    exact (isInvariantSet_iff_forall_mem.mp hY_inv) g y hy
  have hO_disj : (𝒪 : Set (Set U)).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨y₁, _, rfl⟩ := hO_spec O₁ hO₁
    obtain ⟨y₂, _, rfl⟩ := hO_spec O₂ hO₂
    exact hne ((MulAction.orbit_eq_iff.mpr hz₁).symm.trans (MulAction.orbit_eq_iff.mpr hz₂))
  have hdisj1 :
      (𝒪.attach : Set {O : Set U // O ∈ 𝒪}).PairwiseDisjoint
        fun O ↦ (hO_fin O.1 O.2).toFinset := by
    intro O₁ _ O₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have hdis := hO_disj O₁.2 O₂.2 fun h ↦ hne (Subtype.ext h)
    dsimp only [Function.onFun, id] at hdis
    rw [Set.disjoint_left] at hdis
    exact hdis ((hO_fin O₁.1 O₁.2).mem_toFinset.mp hz₁)
      ((hO_fin O₂.1 O₂.2).mem_toFinset.mp hz₂)
  have hY_eq : Yfin = 𝒪.attach.biUnion fun O ↦ (hO_fin O.1 O.2).toFinset := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Set.Finite.mem_toFinset,
      Subtype.exists, Yfin]
    exact ⟨fun hy ↦ ⟨_, Finset.mem_image.mpr ⟨y, hY_fin.mem_toFinset.mpr hy, rfl⟩,
      MulAction.mem_orbit_self y⟩, fun ⟨O, hO, hyO⟩ ↦ hO_sub_Y O hO hyO⟩
  have hXY_eq : XYfin = 𝒪.attach.biUnion fun O ↦ (hO_fin O.1 O.2).toFinset ∩ Xfin := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_inter,
      Set.Finite.mem_toFinset, Subtype.exists, XYfin, Xfin]
    exact ⟨fun ⟨hxX, hxY⟩ ↦ ⟨_, Finset.mem_image.mpr ⟨x, hY_fin.mem_toFinset.mpr hxY, rfl⟩,
      MulAction.mem_orbit_self x, hxX⟩, fun ⟨O, hO, hxO, hxX⟩ ↦ ⟨hxX, hO_sub_Y O hO hxO⟩⟩
  have hY_card : Y.ncard = ∑ O ∈ 𝒪.attach, O.1.ncard := by
    rw [← hY_fin.coe_toFinset, Set.ncard_coe_finset]
    change Yfin.card = _
    rw [hY_eq, Finset.card_biUnion fun a ha b hb h ↦ hdisj1 ha hb h]
    refine Finset.sum_congr rfl fun O _ ↦ ?_
    rw [← Set.ncard_coe_finset, (hO_fin O.1 O.2).coe_toFinset]
  have hXY_card : (X ∩ Y).ncard = ∑ O ∈ 𝒪.attach, (O.1 ∩ X).ncard := by
    rw [← (hX_fin.subset Set.inter_subset_left).coe_toFinset, Set.ncard_coe_finset]
    change XYfin.card = _
    rw [hXY_eq, Finset.card_biUnion fun a ha b hb h ↦
      (hdisj1 ha hb h).mono Finset.inter_subset_left Finset.inter_subset_left]
    refine Finset.sum_congr rfl fun O _ ↦ ?_
    rw [← Set.ncard_coe_finset, Finset.coe_inter, (hO_fin O.1 O.2).coe_toFinset,
      hX_fin.coe_toFinset]
  have hbound_XY : k * Y.ncard ≤ (X ∩ Y).ncard * m := by
    rw [hY_card, hXY_card, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun O _ ↦ ?_
    obtain ⟨y, hy, hyO⟩ := hO_spec O.1 O.2
    exact hyO ▸ (mem_symmetrizeMultiRep_iff.mp hy).2
  exact ⟨hY_fin, hbound_XY, hbound_XY.trans (Nat.mul_le_mul_right m
    (Set.ncard_le_ncard Set.inter_subset_left hX_fin))⟩

private lemma symmetrizeMultiRep_hits
    {ℱ : Set (Set U)} (hℱ_inv : IsFamilyInvariant G ℱ) {k m : ℕ} (hk : 0 < k)
    (hm : ∀ F ∈ ℱ, F.Finite ∧ F.ncard ≤ m) {X : Set U} (hX_fin : X.Finite)
    (hX_rep : IsMultipleRepSystem k ℱ X) :
    IsMultipleRepSystem 1 ℱ (symmetrizeMultiRep G k m X) := by
  classical
  let Y := symmetrizeMultiRep G k m X
  rw [isMultipleRepSystem_one_iff (fun F hF ↦ (hm F hF).1)]
  intro F hF
  obtain ⟨hF_fin, hF_m⟩ := hm F hF
  set s : Finset U := hF_fin.toFinset
  set Xfin : Finset U := hX_fin.toFinset
  let idx : Finset (U × U) := (s ×ˢ Xfin).filter fun p ↦ p.2 ∈ MulAction.orbit G p.1
  let Hfam : U × U → Subgroup G := fun p ↦ MulAction.stabilizer G p.1
  let gfam : U × U → G := fun p ↦
    if hp : p.2 ∈ MulAction.orbit G p.1 then
      Classical.choose (MulAction.mem_orbit_iff.mp hp)
    else 1
  have hgfam : ∀ p : U × U, (hp : p.2 ∈ MulAction.orbit G p.1) → gfam p • p.1 = p.2 :=
    fun p hp ↦ by
      simp only [gfam, hp, ↓reduceDIte]
      exact Classical.choose_spec (MulAction.mem_orbit_iff.mp hp)
  have hcover : Subgroup.IsLeftCosetMultiCover k idx Hfam gfam := by
    rw [Subgroup.isLeftCosetMultiCover_iff]
    intro g
    have hg_rep : k ≤ (X ∩ (g • F)).ncard := hX_rep (g • F) (hℱ_inv g F hF)
    have hsmul_inj : Function.Injective (fun u : U ↦ g • u) := (MulAction.toPerm g).injective
    have hbij : {f : U | f ∈ s ∧ g • f ∈ X}.ncard = (X ∩ (g • F)).ncard := by
      have himg : (fun f : U ↦ g • f) '' {f : U | f ∈ s ∧ g • f ∈ X} = X ∩ (g • F) := by
        ext x
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff,
          Set.mem_smul_set_iff_inv_smul_mem]
        constructor
        · rintro ⟨f, ⟨hf, hgfx⟩, rfl⟩
          exact ⟨hgfx, by simpa using hF_fin.mem_toFinset.mp hf⟩
        · rintro ⟨hxX, hgxF⟩
          exact ⟨g⁻¹ • x, ⟨hF_fin.mem_toFinset.mpr hgxF, by simpa using hxX⟩, by simp⟩
      rw [← himg, Set.ncard_image_of_injective _ hsmul_inj]
    have hbij2 :
        {p : U × U | p ∈ idx ∧ g ∈ gfam p • (Hfam p : Set G)}.ncard =
          {f : U | f ∈ s ∧ g • f ∈ X}.ncard := by
      have hcos_eq : ∀ f x : U, (hp : x ∈ MulAction.orbit G f) →
          (g ∈ gfam (f, x) • (Hfam (f, x) : Set G) ↔ g • f = x) := by
        intro f x hp
        rw [mem_leftCoset_iff, SetLike.mem_coe, MulAction.mem_stabilizer_iff, mul_smul]
        change (gfam (f, x))⁻¹ • g • f = f ↔ g • f = x
        constructor
        · intro h
          have h1 := congrArg (gfam (f, x) • ·) h
          simpa [smul_smul, hgfam (f, x) hp] using h1
        · intro h
          have h1 : g • f = gfam (f, x) • f := h.trans (hgfam (f, x) hp).symm
          rw [h1, inv_smul_smul]
      have himg : Prod.fst '' {p : U × U | p ∈ idx ∧ g ∈ gfam p • (Hfam p : Set G)} =
          {f : U | f ∈ s ∧ g • f ∈ X} := by
        ext f
        simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, exists_and_right, exists_eq_right]
        constructor
        · rintro ⟨x, hp_idx, hg_coset⟩
          obtain ⟨hp_prod, hp_orb⟩ := Finset.mem_filter.mp hp_idx
          obtain ⟨hf_s, hx_X⟩ := Finset.mem_product.mp hp_prod
          rw [hcos_eq f x hp_orb] at hg_coset
          exact ⟨hf_s, hg_coset ▸ hX_fin.mem_toFinset.mp hx_X⟩
        · rintro ⟨hf_s, hgf_X⟩
          have horb : g • f ∈ MulAction.orbit G f := MulAction.mem_orbit f g
          refine ⟨g • f, Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hf_s, hX_fin.mem_toFinset.mpr hgf_X⟩, horb⟩, ?_⟩
          exact (hcos_eq f (g • f) horb).mpr rfl
      have hinj : Set.InjOn Prod.fst
          {p : U × U | p ∈ idx ∧ g ∈ gfam p • (Hfam p : Set G)} := by
        rintro ⟨f₁, x₁⟩ h₁ ⟨f₂, x₂⟩ h₂ hfeq
        dsimp only at hfeq
        subst hfeq
        have h1 : g • f₁ = x₁ := (hcos_eq f₁ x₁ (Finset.mem_filter.mp h₁.1).2).mp h₁.2
        have h2 : g • f₁ = x₂ := (hcos_eq f₁ x₂ (Finset.mem_filter.mp h₂.1).2).mp h₂.2
        exact Prod.ext rfl (h1.symm.trans h2)
      rw [← himg, Set.InjOn.ncard_image hinj]
    rw [hbij2, hbij]
    exact hg_rep
  have hsun : (k : ℚ) ≤ ∑ p ∈ idx, ((Hfam p).index : ℚ)⁻¹ :=
    hcover.le_sum_inv_index
  have hsum_eq :
      (∑ p ∈ idx, ((Hfam p).index : ℚ)⁻¹) =
        ∑ f ∈ s,
          (((MulAction.orbit G f) ∩ X).ncard : ℚ) * ((MulAction.orbit G f).ncard : ℚ)⁻¹ := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hset : ((Xfin.filter fun x ↦ x ∈ MulAction.orbit G f : Finset U) : Set U) =
        (MulAction.orbit G f) ∩ X := by
      ext x
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_inter_iff, Xfin,
        hX_fin.mem_toFinset, and_comm]
    have hcard : (Xfin.filter fun x ↦ x ∈ MulAction.orbit G f).card =
        ((MulAction.orbit G f) ∩ X).ncard := by
      rw [← Set.ncard_coe_finset, hset]
    simp only [Hfam, MulAction.index_stabilizer G f, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hsum_eq] at hsun
  have hs_ne : s.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    rw [hem, Finset.sum_empty] at hsun
    exact (Nat.cast_pos (α := ℚ) |>.mpr hk).not_ge hsun
  have hm_pos : 0 < m := by
    obtain ⟨f₀, hf₀⟩ := hs_ne
    have h1 : 1 ≤ s.card := Finset.card_pos.mpr ⟨f₀, hf₀⟩
    have hs_card : s.card = F.ncard := by rw [← Set.ncard_coe_finset s, hF_fin.coe_toFinset]
    omega
  by_contra hnone
  rw [Set.not_nonempty_iff_eq_empty] at hnone
  have hnotY : ∀ f ∈ s, f ∉ Y := fun f hf hfY ↦
    Set.notMem_empty f (hnone ▸ ⟨hfY, hF_fin.mem_toFinset.mp hf⟩)
  have hlt : ∀ f ∈ s,
      (((MulAction.orbit G f) ∩ X).ncard : ℚ) * ((MulAction.orbit G f).ncard : ℚ)⁻¹ <
        (k : ℚ) / (m : ℚ) := fun f hf ↦ by
    have hk_q : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk
    have hm_q : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
    by_cases horb_fin : (MulAction.orbit G f).Finite
    · have hnot := hnotY f hf
      rw [mem_symmetrizeMultiRep_iff, not_and, not_le] at hnot
      have horb_q : (0 : ℚ) < ((MulAction.orbit G f).ncard : ℚ) :=
        Nat.cast_pos.mpr ((Set.ncard_pos horb_fin).mpr ⟨f, MulAction.mem_orbit_self f⟩)
      have hq_lt : (((MulAction.orbit G f) ∩ X).ncard : ℚ) * (m : ℚ) <
          (k : ℚ) * ((MulAction.orbit G f).ncard : ℚ) := by
        exact_mod_cast hnot horb_fin
      rwa [← div_eq_mul_inv, div_lt_div_iff₀ horb_q hm_q]
    · rw [Set.Infinite.ncard horb_fin, Nat.cast_zero, inv_zero, mul_zero]
      exact div_pos hk_q hm_q
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hs_ne hlt
  have hs_le_m : (s.card : ℚ) ≤ (m : ℚ) := by
    have hs_card : s.card = F.ncard := by rw [← Set.ncard_coe_finset s, hF_fin.coe_toFinset]
    exact_mod_cast hs_card.symm ▸ hF_m
  have hbound : (∑ _f ∈ s, (k : ℚ) / (m : ℚ)) ≤ (k : ℚ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc']
    exact div_le_of_le_mul₀ (Nat.cast_nonneg m) (Nat.cast_nonneg k)
      (by rw [mul_comm (k : ℚ)]; exact mul_le_mul_of_nonneg_right hs_le_m (Nat.cast_nonneg k))
  exact (hsun.trans_lt (hsum_lt.trans_le hbound)).false

/-- **Symmetrization of multiple representatives (explicit form, `0 < k`)**:
if `0 < k`, `ℱ` is a `G`-invariant family of finite subsets of cardinality at most `m`, and `X` is
a finite `k`-multiple representative system for `ℱ`, then `Y = symmetrizeMultiRep G k m X` is a
finite `G`-invariant `1`-multiple (ordinary) representative system for `ℱ` satisfying
`k * Y.ncard ≤ (X ∩ Y).ncard * m ≤ X.ncard * m`. -/
theorem symmetrizeMultiRep_spec {ℱ : Set (Set U)} (hℱ_inv : IsFamilyInvariant G ℱ)
    {k m : ℕ} (hk : 0 < k) (hm : ∀ F ∈ ℱ, F.Finite ∧ F.ncard ≤ m)
    {X : Set U} (hX_fin : X.Finite) (hX_rep : IsMultipleRepSystem k ℱ X) :
    let Y := symmetrizeMultiRep G k m X
    Y.Finite ∧ IsInvariantSet G Y ∧ IsMultipleRepSystem 1 ℱ Y ∧
      k * Y.ncard ≤ (X ∩ Y).ncard * m ∧ k * Y.ncard ≤ X.ncard * m := by
  have hfb := symmetrizeMultiRep_finite_and_bound (G := G) k m hk hX_fin
  have hhit := symmetrizeMultiRep_hits hℱ_inv hk hm hX_fin hX_rep
  exact ⟨hfb.1, isInvariantSet_symmetrizeMultiRep G k m X, hhit, hfb.2.1, hfb.2.2⟩

/-- Exact `maxCard ℱ` version of `symmetrizeMultiRep_spec`. -/
theorem symmetrizeMultiRep_spec_maxCard {ℱ : Set (Set U)} (hℱ_inv : IsFamilyInvariant G ℱ)
    (hℱ_fin : ∀ F ∈ ℱ, F.Finite) (hbdd : BddAbove (Set.ncard '' ℱ))
    {k : ℕ} (hk : 0 < k) {X : Set U} (hX_fin : X.Finite) (hX_rep : IsMultipleRepSystem k ℱ X) :
    let Y := symmetrizeMultiRep G k (maxCard ℱ) X
    Y.Finite ∧ IsInvariantSet G Y ∧ IsMultipleRepSystem 1 ℱ Y ∧
      k * Y.ncard ≤ (X ∩ Y).ncard * maxCard ℱ ∧ k * Y.ncard ≤ X.ncard * maxCard ℱ :=
  symmetrizeMultiRep_spec hℱ_inv hk (fun F hF ↦ ⟨hℱ_fin F hF, ncard_le_maxCard hbdd hF⟩)
    hX_fin hX_rep

/-- **Existence form for all `k : ℕ`**: for every `k : ℕ` (including `k = 0`, where `Y = ∅`),
there exists a finite `G`-invariant `Y` satisfying
`k * Y.ncard ≤ (X ∩ Y).ncard * m ≤ X.ncard * m` that is `0`-multiple when `k = 0` and
`1`-multiple when `0 < k`. -/
theorem exists_symmetrizeMultiRep {ℱ : Set (Set U)} (hℱ_inv : IsFamilyInvariant G ℱ)
    {k m : ℕ} (hm : ∀ F ∈ ℱ, F.Finite ∧ F.ncard ≤ m)
    {X : Set U} (hX_fin : X.Finite) (hX_rep : IsMultipleRepSystem k ℱ X) :
    ∃ Y : Set U, Y.Finite ∧ IsInvariantSet G Y ∧
      (0 < k → IsMultipleRepSystem 1 ℱ Y) ∧ IsMultipleRepSystem 0 ℱ Y ∧
      k * Y.ncard ≤ (X ∩ Y).ncard * m ∧ k * Y.ncard ≤ X.ncard * m := by
  cases k with
  | zero =>
    refine ⟨∅, Set.finite_empty, isInvariantSet_empty G, fun hk ↦ (Nat.not_lt_zero 0 hk).elim,
      fun _ _ ↦ Nat.zero_le _, by simp, by simp⟩
  | succ k' =>
    have h := symmetrizeMultiRep_spec hℱ_inv (Nat.succ_pos k') hm hX_fin hX_rep
    exact ⟨symmetrizeMultiRep G (k' + 1) m X, h.1, h.2.1, fun _ ↦ h.2.2.1,
      h.2.2.1.mono_left (Nat.zero_le _), h.2.2.2.1, h.2.2.2.2⟩

/-- **Theorem KL (`k = 1`, explicit formula)**:
for a `G`-invariant family `ℱ` of finite subsets with uniformly bounded cardinality and a finite
system of representatives `X`, `Y = symmetrizeMultiRep G 1 (maxCard ℱ) X` is a finite
`G`-invariant system of representatives satisfying
`Y.ncard ≤ (X ∩ Y).ncard * maxCard ℱ ≤ X.ncard * maxCard ℱ`. -/
theorem theoremKL_symmetrizeMultiRep {ℱ : Set (Set U)} (hℱ_inv : IsFamilyInvariant G ℱ)
    (hℱ_fin : ∀ F ∈ ℱ, F.Finite) (hbdd : BddAbove (Set.ncard '' ℱ))
    {X : Set U} (hX_fin : X.Finite) (hX_rep : IsMultipleRepSystem 1 ℱ X) :
    let Y := symmetrizeMultiRep G 1 (maxCard ℱ) X
    Y.Finite ∧ IsInvariantSet G Y ∧ IsMultipleRepSystem 1 ℱ Y ∧
      Y.ncard ≤ (X ∩ Y).ncard * maxCard ℱ ∧ Y.ncard ≤ X.ncard * maxCard ℱ := by
  simpa only [one_mul] using
    symmetrizeMultiRep_spec_maxCard hℱ_inv hℱ_fin hbdd Nat.one_pos hX_fin hX_rep

/-- **Theorem KL (`k = 1`, existence form)**:
for a `G`-invariant family `ℱ` of finite subsets with uniformly bounded cardinality and a finite
system of representatives `X`, there exists a finite `G`-invariant system of representatives `Y`
satisfying `Y.ncard ≤ (X ∩ Y).ncard * maxCard ℱ ≤ X.ncard * maxCard ℱ`. -/
theorem theoremKL {ℱ : Set (Set U)} (hℱ_inv : IsFamilyInvariant G ℱ)
    (hℱ_fin : ∀ F ∈ ℱ, F.Finite) (hbdd : BddAbove (Set.ncard '' ℱ))
    {X : Set U} (hX_fin : X.Finite) (hX_rep : IsMultipleRepSystem 1 ℱ X) :
    ∃ Y : Set U, Y.Finite ∧ IsInvariantSet G Y ∧ IsMultipleRepSystem 1 ℱ Y ∧
      Y.ncard ≤ (X ∩ Y).ncard * maxCard ℱ ∧ Y.ncard ≤ X.ncard * maxCard ℱ :=
  ⟨symmetrizeMultiRep G 1 (maxCard ℱ) X,
    theoremKL_symmetrizeMultiRep hℱ_inv hℱ_fin hbdd hX_fin hX_rep⟩

/-- **True `k`-multiple symmetrization bound**: when `Y` itself is required to be a
`k`-multiple representative system (`IsMultipleRepSystem k ℱ Y`), a finite `G`-invariant
`k`-multiple representative system `Y` exists satisfying `Y.ncard ≤ X.ncard * (m - k + 1)`. -/
theorem exists_k_multiple_invariant_rep {ℱ : Set (Set U)} (hℱ_inv : IsFamilyInvariant G ℱ)
    {k m : ℕ} (hm : ∀ F ∈ ℱ, F.Finite ∧ F.ncard ≤ m)
    {X : Set U} (hX_fin : X.Finite) (hX_rep : IsMultipleRepSystem k ℱ X) :
    ∃ Y : Set U, Y.Finite ∧ IsInvariantSet G Y ∧ IsMultipleRepSystem k ℱ Y ∧
      Y.ncard ≤ X.ncard * (m - k + 1) := by
  classical
  let ℱ' : Set (Set U) :=
    {F' : Set U | ∃ F ∈ ℱ, F' ⊆ F ∧ F'.Finite ∧ F'.ncard + k = F.ncard + 1}
  have hsmul_inj : ∀ g : G, Function.Injective (fun x : U ↦ g • x) :=
    fun g ↦ (MulAction.toPerm g).injective
  have hℱ'_inv : IsFamilyInvariant G ℱ' := by
    rintro g F' ⟨F, hF, hF'F, hF'fin, hcard⟩
    refine ⟨g • F, hℱ_inv g F hF, Set.smul_set_mono hF'F, hF'fin.smul_set, ?_⟩
    rw [← Set.image_smul, Set.ncard_image_of_injective _ (hsmul_inj g),
      ← Set.image_smul, Set.ncard_image_of_injective _ (hsmul_inj g)]
    exact hcard
  have hℱ'_fin : ∀ F' ∈ ℱ', F'.Finite := fun _ ⟨_, _, _, hfin, _⟩ ↦ hfin
  have hℱ'_bdd : BddAbove (Set.ncard '' ℱ') := by
    refine ⟨m - k + 1, ?_⟩
    rintro _ ⟨F', ⟨F, hF, _, _, hcard⟩, rfl⟩
    have hFm := (hm F hF).2
    omega
  have hX_rep' : IsMultipleRepSystem 1 ℱ' X := by
    rw [isMultipleRepSystem_one_iff hℱ'_fin]
    rintro F' ⟨F, hF, hF'F, hF'fin, hcard⟩
    have hFfin := (hm F hF).1
    have hk_le : k ≤ (X ∩ F).ncard := hX_rep F hF
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hsub : X ∩ F ⊆ F \ F' := fun x ⟨hxX, hxF⟩ ↦
      ⟨hxF, fun hxF' ↦ Set.notMem_empty x (hdisj ▸ ⟨hxX, hxF'⟩)⟩
    have hle1 : (X ∩ F).ncard ≤ (F \ F').ncard := Set.ncard_le_ncard hsub (hFfin.sdiff)
    have hsum : (F \ F').ncard + F'.ncard = F.ncard :=
      Set.ncard_sdiff_add_ncard_of_subset hF'F hFfin
    omega
  obtain ⟨Y, hY_fin, hY_inv, hY_rep', _, hY_card⟩ :=
    theoremKL hℱ'_inv hℱ'_fin hℱ'_bdd hX_fin hX_rep'
  have hY_rep : IsMultipleRepSystem k ℱ Y := by
    intro F hF
    have hFfin := (hm F hF).1
    have hk_le_F : k ≤ F.ncard :=
      (hX_rep F hF).trans (Set.ncard_le_ncard Set.inter_subset_right hFfin)
    by_contra hlt
    have hle_diff : F.ncard - k + 1 ≤ (F \ Y).ncard := by
      have hsum : (F \ (F ∩ Y)).ncard + (F ∩ Y).ncard = F.ncard :=
        Set.ncard_sdiff_add_ncard_of_subset Set.inter_subset_left hFfin
      have hdiff : F \ (F ∩ Y) = F \ Y := by ext x; simp
      rw [hdiff, Set.inter_comm] at hsum
      omega
    obtain ⟨F', hF'sub, hF'card⟩ := Set.exists_subset_card_eq (n := F.ncard - k + 1) hle_diff
    have hF'fin : F'.Finite := (hFfin.sdiff).subset hF'sub
    have hF'mem : F' ∈ ℱ' := ⟨F, hF, hF'sub.trans Set.sdiff_subset, hF'fin, by omega⟩
    have h1 := hY_rep' F' hF'mem
    have hdisj : Y ∩ F' = ∅ := Set.eq_empty_of_forall_notMem fun x ⟨hxY, hxF'⟩ ↦
      (hF'sub hxF').2 hxY
    rw [hdisj, Set.ncard_empty] at h1
    omega
  have hmax : maxCard ℱ' ≤ m - k + 1 := by
    refine maxCard_le_of_forall ?_
    rintro F' ⟨F, hF, _, _, hcard⟩
    have hFm := (hm F hF).2
    omega
  exact ⟨Y, hY_fin, hY_inv, hY_rep, hY_card.trans (Nat.mul_le_mul_left X.ncard hmax)⟩

end Symmetrize

end Papers.arxiv_2306_11883
