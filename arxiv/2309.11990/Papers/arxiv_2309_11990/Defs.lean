module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitalij A. Chatyrko,
   "On σ-compact Hattori spaces", arXiv:2309.11990 (v1),
   https://arxiv.org/abs/2309.11990v1. Original paper copyright (c) 2023 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Semibiorthogonal
public import PaperLib.Topology.Order.SorgenfreyLine
public import Mathlib.Topology.Separation.GDelta

import PaperLib.SetTheory.Descriptive.BorelHierarchy
import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Hattori Spaces, Scattered $G_\delta$-Subsets, and Sorgenfrey Subspaces

This module develops the foundational topological definitions and structural lemmas for Hattori
spaces $H(A) = (\mathbb{R}, \tau(A))$ (`Papers.arxiv_2309_11990.HattoriSpace A`), along with
supporting theory on scattered subspaces of second-countable spaces and compactness, Lindelöf, and
separability properties of the Sorgenfrey line:

1. **Kannan–Rajagopalan scatteredness theorems**: every second-countable scattered space is
   countable, and every scattered subspace of a second-countable perfectly normal $T_1$-space (in
   particular $\mathbb{R}$) is a $G_\delta$-set (proved using PaperLib's
   `Descriptive.IsBoldfaceSigma0 2` $F_\sigma$-hierarchy).
2. **Sorgenfrey line compactness and hereditary properties**: every compact subset of
   `SorgenfreyLine` is countable, $\sigma$-compact subsets of `SorgenfreyLine` are precisely the
   countable subsets (hence `SorgenfreyLine` is not $\sigma$-compact), and `SorgenfreyLine` is
   hereditarily Lindelöf and hereditarily separable.
3. **Hattori spaces (`HattoriSpace A`)**: the carrier, linear order, topological basis, Euclidean
   vs. Sorgenfrey neighborhood bases on $A$ vs. $\mathbb{R} \setminus A$, continuous comparisons
   $\mathbb{R}_\ell \to H(A) \to \mathbb{R}$, and first-countable, Hausdorff, $T_1$, regular,
   $T_3$, hereditarily Lindelöf, and hereditarily separable properties.

## Main declarations

- `Papers.arxiv_2309_11990.countable_of_isScatteredSpace_of_secondCountable`,
  `Papers.arxiv_2309_11990.isGδ_of_isScatteredSpace_of_secondCountable`,
  `Papers.arxiv_2309_11990.countable_of_isScatteredSpace_real`,
  `Papers.arxiv_2309_11990.isGδ_of_isScatteredSpace_real`.
- `Papers.arxiv_2309_11990.SorgenfreyLine.countable_of_isCompact`,
  `Papers.arxiv_2309_11990.SorgenfreyLine.isSigmaCompact_iff_countable`,
  `Papers.arxiv_2309_11990.SorgenfreyLine.not_sigmaCompactSpace`,
  `Papers.arxiv_2309_11990.SorgenfreyLine.isLindelof`,
  `Papers.arxiv_2309_11990.SorgenfreyLine.instLindelofSpaceSubtype`,
  `Papers.arxiv_2309_11990.SorgenfreyLine.instLindelofSpace`,
  `Papers.arxiv_2309_11990.SorgenfreyLine.instSeparableSpaceSubtype`.
- `Papers.arxiv_2309_11990.HattoriSpace`, `Papers.arxiv_2309_11990.HattoriSpace.hattoriBasis`,
  `Papers.arxiv_2309_11990.HattoriSpace.isTopologicalBasis_hattoriBasis`,
  `Papers.arxiv_2309_11990.HattoriSpace.hasBasis_nhds_of_mem`,
  `Papers.arxiv_2309_11990.HattoriSpace.hasBasis_nhds_of_notMem`,
  `Papers.arxiv_2309_11990.HattoriSpace.isOpen_iff`,
  `Papers.arxiv_2309_11990.HattoriSpace.continuous_toReal`,
  `Papers.arxiv_2309_11990.HattoriSpace.continuous_ofSorgenfrey`,
  `Papers.arxiv_2309_11990.HattoriSpace.isLindelof`,
  `Papers.arxiv_2309_11990.HattoriSpace.instRegularSpace`,
  `Papers.arxiv_2309_11990.HattoriSpace.instSeparableSpaceSubtype`.

## Source correspondence

- Source file: `main.tex` (`arXiv:2309.11990v1`).
- Section 1, Hattori space definition and basic properties (lines 97–116):
  `HattoriSpace`, `HattoriSpace.ofReal`, `HattoriSpace.equivReal`, `HattoriSpace.instLinearOrder`,
  `HattoriSpace.hattoriBasis`, `HattoriSpace.instTopologicalSpace`,
  `HattoriSpace.isTopologicalBasis_hattoriBasis`, `HattoriSpace.hasBasis_nhds_of_mem`,
  `HattoriSpace.hasBasis_nhds_of_notMem`, `HattoriSpace.isOpen_iff`,
  `HattoriSpace.continuous_toReal`, `HattoriSpace.continuous_ofSorgenfrey`,
  `HattoriSpace.instFirstCountableTopology`, `HattoriSpace.instT2Space`,
  `HattoriSpace.instT1Space`, `HattoriSpace.instRegularSpace`, `HattoriSpace.instT3Space`,
  `HattoriSpace.isLindelof`, `HattoriSpace.instLindelofSpace`,
  `HattoriSpace.instLindelofSpaceSubtype`, `HattoriSpace.instSeparableSpace`,
  `HattoriSpace.instSeparableSpaceSubtype`, `SorgenfreyLine.countable_of_isCompact`,
  `SorgenfreyLine.not_sigmaCompactSpace`, `SorgenfreyLine.isLindelof`,
  `SorgenfreyLine.instLindelofSpaceSubtype`, `SorgenfreyLine.instLindelofSpace`,
  `SorgenfreyLine.instSeparableSpaceSubtype`.
- Section 2, Kannan–Rajagopalan scattered $G_\delta$ citation (`\cite[Corollary 4]{KR}`, line 159):
  `countable_of_isScatteredSpace_of_secondCountable`,
  `isGδ_of_isScatteredSpace_of_secondCountable`,
  `countable_of_isScatteredSpace_real`, `isGδ_of_isScatteredSpace_real`.
- Section 3, Observation (b) (line 273): `SorgenfreyLine.isSigmaCompact_iff_countable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_11990

open Filter PaperLib Set Topology

private lemma isClosed_isBoldfaceSigma0_two {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsClosed s) : Descriptive.IsBoldfaceSigma0 2 s := by
  have hpi : Descriptive.IsBoldfacePi0 1 s := Descriptive.isBoldfacePi0_one_iff.mpr hs
  exact hpi.isBoldfaceSigma0_succ

private lemma isOpen_isBoldfaceSigma0_two {X : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X]
    {s : Set X} (hs : IsOpen s) : Descriptive.IsBoldfaceSigma0 2 s := by
  rw [← Descriptive.isBoldfacePi0_compl_iff, Descriptive.isBoldfacePi0_two_iff_isGδ]
  exact hs.isClosed_compl.isGδ

/-! ### Kannan–Rajagopalan countability and $G_\delta$ theorems for scattered spaces -/

/-- Every second-countable scattered topological space is countable. -/
theorem countable_of_isScatteredSpace_of_secondCountable {X : Type*}
    [TopologicalSpace X] [SecondCountableTopology X]
    (h : TopologicalSpace.IsScatteredSpace X) : Countable X := by
  let S : Set (Set X) := {W : Set X | IsOpen W ∧ W.Countable}
  let G : Set X := ⋃₀ S
  obtain ⟨T, hT_cnt, hTS, hTG⟩ :=
    TopologicalSpace.isOpen_sUnion_countable S (fun W hW ↦ hW.1)
  have hG_cnt : G.Countable := by
    change (⋃₀ S).Countable
    rw [← hTG]
    exact hT_cnt.sUnion fun W hW ↦ (hTS hW).2
  have hGc_empty : Gᶜ = ∅ := by
    by_contra hne
    obtain ⟨x, hxGc, U, hU_open, hUGc⟩ := h Gᶜ (Set.nonempty_iff_ne_empty.mpr hne)
    have hU_eq : U = (U ∩ G) ∪ {x} := by
      rw [← hUGc, ← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
    have hU_cnt : U.Countable := by
      rw [hU_eq]
      exact (hG_cnt.mono Set.inter_subset_right).union (Set.countable_singleton x)
    have hxU : x ∈ U := (hUGc.symm ▸ Set.mem_singleton x).1
    have hxG : x ∈ G := Set.mem_sUnion.mpr ⟨U, ⟨hU_open, hU_cnt⟩, hxU⟩
    exact hxGc hxG
  have hG_univ : G = Set.univ := compl_empty_iff.mp hGc_empty
  exact Set.countable_univ_iff.mp (hG_univ ▸ hG_cnt)

/-- Every scattered subspace of a second-countable perfectly normal $T_1$-space is a
$G_\delta$-subset. -/
theorem isGδ_of_isScatteredSpace_of_secondCountable {X : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [T1Space X] [PerfectlyNormalSpace X]
    {s : Set X} (hs : TopologicalSpace.IsScatteredSpace ↥s) : IsGδ s := by
  let S : Set (Set X) := {W : Set X | IsOpen W ∧ Descriptive.IsBoldfaceSigma0 2 (W \ s)}
  let G : Set X := ⋃₀ S
  have hG_open : IsOpen G := isOpen_sUnion fun W hW ↦ hW.1
  obtain ⟨T, hT_cnt, hTS, hTG⟩ :=
    TopologicalSpace.isOpen_sUnion_countable S (fun W hW ↦ hW.1)
  have hGs_Fσ : Descriptive.IsBoldfaceSigma0 2 (G \ s) := by
    have : Countable ↥T := hT_cnt.to_subtype
    have h_eq : G \ s = ⋃ w : ↥T, w.1 \ s := by
      change (⋃₀ S) \ s = _
      rw [← hTG, Set.sUnion_eq_iUnion, Set.iUnion_sdiff]
    rw [h_eq]
    exact Descriptive.IsBoldfaceSigma0.iUnion fun w ↦ (hTS w.2).2
  let K : Set X := Gᶜ
  have hK_closed : IsClosed K := hG_open.isClosed_compl
  have hKs_empty : K ∩ s = ∅ := by
    by_contra hne
    obtain ⟨x₁, hx₁K, hx₁s⟩ := Set.nonempty_iff_ne_empty.mpr hne
    let A : Set ↥s := Subtype.val ⁻¹' K
    obtain ⟨y, hyA, V, hV_open, hVA⟩ := hs A ⟨⟨x₁, hx₁s⟩, hx₁K⟩
    rcases isOpen_induced_iff.mp hV_open with ⟨U, hU_open, rfl⟩
    let x₀ : X := y.1
    have hx₀s : x₀ ∈ s := y.2
    have hx₀K : x₀ ∈ K := hyA
    have hx₀U : x₀ ∈ U := (hVA.symm ▸ Set.mem_singleton y).1
    have hUKs : ∀ z, z ∈ U → z ∈ K → z ∈ s → z = x₀ := by
      intro z hzU hzK hzs
      have hmem : (⟨z, hzs⟩ : ↥s) ∈ (Subtype.val ⁻¹' U) ∩ A := ⟨hzU, hzK⟩
      rw [hVA, Set.mem_singleton_iff] at hmem
      exact congrArg Subtype.val hmem
    have hUs_eq : U \ s = (U ∩ (G \ s)) ∪ ((U \ {x₀}) ∩ K) := by
      ext z
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hzU, hzs⟩
        by_cases hzG : z ∈ G
        · exact Or.inl ⟨hzU, hzG, hzs⟩
        · exact Or.inr ⟨⟨hzU, fun hzx ↦ hzs (hzx ▸ hx₀s)⟩, hzG⟩
      · rintro (⟨hzU, _, hzs⟩ | ⟨⟨hzU, hzx⟩, hzK⟩)
        · exact ⟨hzU, hzs⟩
        · exact ⟨hzU, fun hzs ↦ hzx (hUKs z hzU hzK hzs)⟩
    have hUs_Fσ : Descriptive.IsBoldfaceSigma0 2 (U \ s) := by
      rw [hUs_eq]
      have h1 : Descriptive.IsBoldfaceSigma0 2 (U ∩ (G \ s)) :=
        (isOpen_isBoldfaceSigma0_two hU_open).inter hGs_Fσ
      have h2 : Descriptive.IsBoldfaceSigma0 2 ((U \ {x₀}) ∩ K) :=
        (isOpen_isBoldfaceSigma0_two (hU_open.sdiff isClosed_singleton)).inter
          (isClosed_isBoldfaceSigma0_two hK_closed)
      exact h1.union h2
    have hx₀G : x₀ ∈ G := Set.mem_sUnion.mpr ⟨U, ⟨hU_open, hUs_Fσ⟩, hx₀U⟩
    exact hx₀K hx₀G
  have hsc_eq : sᶜ = K ∪ (G \ s) := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff]
    constructor
    · intro hzs
      by_cases hzG : z ∈ G
      · exact Or.inr ⟨hzG, hzs⟩
      · exact Or.inl hzG
    · rintro (hzK | ⟨_, hzs⟩)
      · intro hzs
        have hmem : z ∈ K ∩ s := ⟨hzK, hzs⟩
        rw [hKs_empty] at hmem
        exact hmem
      · exact hzs
  rw [← Descriptive.isBoldfacePi0_two_iff_isGδ, ← Descriptive.isBoldfaceSigma0_compl_iff, hsc_eq]
  exact (isClosed_isBoldfaceSigma0_two hK_closed).union hGs_Fσ

/-- Every scattered subset of the Euclidean real line $\mathbb{R}$ is countable. -/
theorem countable_of_isScatteredSpace_real {s : Set ℝ}
    (hs : TopologicalSpace.IsScatteredSpace ↥s) : s.Countable :=
  Set.countable_coe_iff.mp (countable_of_isScatteredSpace_of_secondCountable hs)

/-- Every scattered subset of the Euclidean real line $\mathbb{R}$ is a $G_\delta$-subset. -/
theorem isGδ_of_isScatteredSpace_real {s : Set ℝ}
    (hs : TopologicalSpace.IsScatteredSpace ↥s) : IsGδ s :=
  isGδ_of_isScatteredSpace_of_secondCountable hs

/-! ### Sorgenfrey line compactness, $\sigma$-compactness, and hereditary properties -/

private lemma countable_of_pairwiseDisjoint_Ioo {α : Type*} {S : Set α} (a b : α → ℝ)
    (hlt : ∀ x ∈ S, a x < b x)
    (hdisj : S.PairwiseDisjoint fun x ↦ Set.Ioo (a x) (b x)) : S.Countable := by
  choose q hq using fun x : ↥S ↦ exists_rat_btwn (hlt x.1 x.2)
  have hq_inj : Function.Injective q := by
    intro x y hxy
    by_contra hne
    have hdis := hdisj x.2 y.2 (Subtype.coe_ne_coe.mpr hne)
    have hmem₁ : (q x : ℝ) ∈ Set.Ioo (a x.1) (b x.1) := hq x
    have hmem₂ : (q x : ℝ) ∈ Set.Ioo (a y.1) (b y.1) := hxy ▸ hq y
    exact Set.disjoint_left.mp hdis hmem₁ hmem₂
  exact Set.countable_coe_iff.mp hq_inj.countable

namespace SorgenfreyLine

open TopologicalSpace TopologicalSpace.SorgenfreyLine

private lemma exists_greatest_of_isCompact_nonempty {K S : Set SorgenfreyLine}
    (hK : IsCompact K) (hSK : S ⊆ K) (hSne : S.Nonempty) :
    ∃ m ∈ S, ∀ s ∈ S, s ≤ m := by
  classical
  by_contra! hm
  have hnot_mem_of_ub : ∀ x, (∀ s ∈ S, s ≤ x) → x ∉ S := fun x hub hxS ↦ by
    rcases hm x hxS with ⟨s, hsS, hxs⟩
    exact not_lt_of_ge (hub s hsS) hxs
  let U : ↥K → Set SorgenfreyLine := fun x ↦
    if h : ∃ s ∈ S, x.1 < s then Set.Iio (Classical.choose h)
    else Set.Ico x.1 (x.1 + ofReal 1)
  have hU_open : ∀ x : ↥K, IsOpen (U x) := by
    intro x
    dsimp only [U]
    split_ifs with h
    · exact isOpen_Iio _
    · exact isOpen_Ico _ _
  have hK_cov : K ⊆ ⋃ x : ↥K, U x := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    dsimp only [U]
    split_ifs with h
    · exact (Classical.choose_spec h).2
    · refine Set.left_mem_Ico.mpr ?_
      rw [← toReal_lt_toReal, toReal_add, toReal_ofReal]
      linarith
  obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover U hU_open hK_cov
  let F₁ : Finset ↥K := F.filter fun x ↦ ∃ s ∈ S, x.1 < s
  have hS_cov : ∀ s ∈ S, ∃ (x : ↥K) (hx : x ∈ F₁),
      s < Classical.choose (Finset.mem_filter.mp hx).2 := by
    intro s hsS
    have hsF := hF_cov (hSK hsS)
    rcases Set.mem_iUnion₂.mp hsF with ⟨x, hxF, hsU⟩
    dsimp only [U] at hsU
    split_ifs at hsU with h
    · exact ⟨x, Finset.mem_filter.mpr ⟨hxF, h⟩, hsU⟩
    · push Not at h
      have hsx : s ≤ x.1 := h s hsS
      have hxs : x.1 ≤ s := hsU.1
      have hxeq : x.1 = s := le_antisymm hxs hsx
      exact absurd (hxeq ▸ hsS) (hnot_mem_of_ub x.1 h)
  rcases hSne with ⟨s₀, hs₀⟩
  rcases hS_cov s₀ hs₀ with ⟨x₀, hx₀, -⟩
  have hF₁_ne : F₁.Nonempty := ⟨x₀, hx₀⟩
  let g : {x // x ∈ F₁} → SorgenfreyLine :=
    fun x ↦ Classical.choose (Finset.mem_filter.mp x.2).2
  have hgS : ∀ x : {x // x ∈ F₁}, g x ∈ S :=
    fun x ↦ (Classical.choose_spec (Finset.mem_filter.mp x.2).2).1
  let m := F₁.attach.sup' (Finset.attach_nonempty_iff.mpr hF₁_ne) g
  obtain ⟨y₀, -, hy₀_eq⟩ :=
    Finset.exists_mem_eq_sup' (Finset.attach_nonempty_iff.mpr hF₁_ne) g
  have hmS : m ∈ S := by
    change F₁.attach.sup' (Finset.attach_nonempty_iff.mpr hF₁_ne) g ∈ S
    rw [hy₀_eq]
    exact hgS y₀
  rcases hS_cov m hmS with ⟨x₁, hx₁, hlt⟩
  have hle : g ⟨x₁, hx₁⟩ ≤ m := Finset.le_sup' g (Finset.mem_attach F₁ ⟨x₁, hx₁⟩)
  exact not_lt_of_ge hle hlt

/-- Every compact subset of `SorgenfreyLine` is countable. -/
theorem countable_of_isCompact {K : Set SorgenfreyLine} (hK : IsCompact K) : K.Countable := by
  classical
  let K₁ : Set SorgenfreyLine := {x ∈ K | (K ∩ Set.Iio x).Nonempty}
  let K₀ : Set SorgenfreyLine := {x ∈ K | ¬ (K ∩ Set.Iio x).Nonempty}
  have hK₀_sub : K₀.Subsingleton := by
    intro x hx y hy
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact absurd ⟨x, hx.1, hlt⟩ hy.2
    · rfl
    · exact absurd ⟨y, hy.1, hgt⟩ hx.2
  have h_pred : ∀ x : ↥K₁, ∃ m ∈ K ∩ Set.Iio x.1, ∀ s ∈ K ∩ Set.Iio x.1, s ≤ m :=
    fun x ↦ exists_greatest_of_isCompact_nonempty hK Set.inter_subset_left x.2.2
  choose p hp_mem hp_max using h_pred
  let p_ext : SorgenfreyLine → SorgenfreyLine :=
    fun x ↦ if hx : x ∈ K₁ then p ⟨x, hx⟩ else x
  have hK₁_lt : ∀ x ∈ K₁, (p_ext x).toReal < x.toReal := by
    intro x hx
    have hp_eq : p_ext x = p ⟨x, hx⟩ := by simp only [p_ext]; split_ifs; rfl
    rw [hp_eq, toReal_lt_toReal]
    exact (hp_mem ⟨x, hx⟩).2
  have hK₁_disj : K₁.PairwiseDisjoint fun x ↦ Set.Ioo (p_ext x).toReal x.toReal := by
    have haux : ∀ {x y : SorgenfreyLine}, x ∈ K₁ → y ∈ K₁ → x < y →
        Disjoint (Set.Ioo (p_ext x).toReal x.toReal) (Set.Ioo (p_ext y).toReal y.toReal) := by
      intro x y hx hy hxy
      have hle : x ≤ p ⟨y, hy⟩ := hp_max ⟨y, hy⟩ x ⟨hx.1, hxy⟩
      have hp_eq : p_ext y = p ⟨y, hy⟩ := by simp only [p_ext]; split_ifs; rfl
      have hle' : x.toReal ≤ (p_ext y).toReal := by
        rw [hp_eq, toReal_le_toReal]
        exact hle
      rw [Set.disjoint_left]
      intro r hr₁ hr₂
      linarith [hr₁.2, hr₂.1]
    intro x hx y hy hne
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · exact haux hx hy hxy
    · exact (haux hy hx hyx).symm
  have hK₁_cnt : K₁.Countable :=
    countable_of_pairwiseDisjoint_Ioo _ _ hK₁_lt hK₁_disj
  have hK_eq : K = K₁ ∪ K₀ := by
    ext x
    by_cases hne : (K ∩ Set.Iio x).Nonempty <;> simp [K₁, K₀, hne]
  rw [hK_eq]
  exact hK₁_cnt.union hK₀_sub.countable

/-- A subset of `SorgenfreyLine` is $\sigma$-compact if and only if it is countable. -/
theorem isSigmaCompact_iff_countable {s : Set SorgenfreyLine} :
    IsSigmaCompact s ↔ s.Countable := by
  constructor
  · rintro ⟨K, hKc, rfl⟩
    exact Set.countable_iUnion fun n ↦ countable_of_isCompact (hKc n)
  · intro hs
    have : Countable ↥s := hs.to_subtype
    have hs_eq : s = ⋃ x : ↥s, ({x.1} : Set SorgenfreyLine) := by
      ext y
      simp
    rw [hs_eq]
    exact isSigmaCompact_iUnion_of_isCompact _ fun _ ↦ isCompact_singleton

/-- The Sorgenfrey line is not $\sigma$-compact. -/
theorem not_sigmaCompactSpace : ¬ SigmaCompactSpace SorgenfreyLine := by
  intro h
  have hcnt : (Set.univ : Set SorgenfreyLine).Countable :=
    isSigmaCompact_iff_countable.mp isSigmaCompact_univ
  have : Countable SorgenfreyLine := Set.countable_univ_iff.mp hcnt
  have hcntR : Countable ℝ := ofReal_injective.countable
  exact not_countable_iff.mpr (inferInstance : Uncountable ℝ) hcntR

/-- Every subset of `SorgenfreyLine` is Lindelöf (`SorgenfreyLine` is hereditarily Lindelöf). -/
theorem isLindelof (s : Set SorgenfreyLine) : IsLindelof s := by
  refine isLindelof_of_countable_subcover fun {ι} U hUo hsU ↦ ?_
  have hex : ∀ x : ↥s, ∃ (i : ι) (b : SorgenfreyLine), x.1 < b ∧ Set.Ico x.1 b ⊆ U i := by
    intro x
    rcases Set.mem_iUnion.mp (hsU x.2) with ⟨i, hxi⟩
    rcases isOpen_iff_forall_exists_Ico.mp (hUo i) x.1 hxi with ⟨b, hxb, hbU⟩
    exact ⟨i, b, hxb, hbU⟩
  choose idx b hxb hbU using hex
  let V : ↥s → Set ℝ := fun x ↦ Set.Ioo x.1.toReal (b x).toReal
  obtain ⟨T₁, hT₁_cnt, hT₁_eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable V (fun _ ↦ isOpen_Ioo)
  let W_real : Set ℝ := ⋃ x : ↥s, V x
  let T₂ : Set ↥s := {x : ↥s | x.1.toReal ∉ W_real}
  have hT₂_lt : ∀ x ∈ T₂, x.1.toReal < (b x).toReal :=
    fun x _ ↦ toReal_lt_toReal.mpr (hxb x)
  have hT₂_disj : T₂.PairwiseDisjoint fun x ↦ Set.Ioo x.1.toReal (b x).toReal := by
    have haux : ∀ {x y : ↥s}, x ∈ T₂ → y ∈ T₂ → x.1 < y.1 →
        Disjoint (Set.Ioo x.1.toReal (b x).toReal) (Set.Ioo y.1.toReal (b y).toReal) := by
      intro x y _ hy hxy
      have hle : (b x).toReal ≤ y.1.toReal := by
        by_contra hlt
        push Not at hlt
        exact hy (Set.mem_iUnion.mpr ⟨x, toReal_lt_toReal.mpr hxy, hlt⟩)
      rw [Set.disjoint_left]
      intro r hr₁ hr₂
      linarith [hr₁.2, hr₂.1]
    intro x hx y hy hne
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hxy | hyx
    · exact haux hx hy hxy
    · exact (haux hy hx hyx).symm
  have hT₂_cnt : T₂.Countable :=
    countable_of_pairwiseDisjoint_Ioo _ _ hT₂_lt hT₂_disj
  refine ⟨idx '' (T₁ ∪ T₂), (hT₁_cnt.union hT₂_cnt).image idx, ?_⟩
  intro z hz
  by_cases hzW : z.toReal ∈ W_real
  · have hzT₁ : z.toReal ∈ ⋃ x ∈ T₁, V x := by rwa [hT₁_eq]
    rcases Set.mem_iUnion₂.mp hzT₁ with ⟨x, hxT₁, hzV⟩
    refine Set.mem_iUnion₂.mpr ⟨idx x, ⟨x, Or.inl hxT₁, rfl⟩, hbU x ?_⟩
    exact ⟨(toReal_lt_toReal.mp hzV.1).le, toReal_lt_toReal.mp hzV.2⟩
  · let z' : ↥s := ⟨z, hz⟩
    have hzT₂ : z' ∈ T₂ := hzW
    refine Set.mem_iUnion₂.mpr ⟨idx z', ⟨z', Or.inr hzT₂, rfl⟩, hbU z' ?_⟩
    exact Set.left_mem_Ico.mpr (hxb z')

/-- Every subspace of `SorgenfreyLine` is a Lindelöf space. -/
scoped instance instLindelofSpaceSubtype (s : Set SorgenfreyLine) : LindelofSpace ↥s :=
  isLindelof_iff_lindelofSpace.mp (isLindelof s)

/-- `SorgenfreyLine` is a Lindelöf space. -/
scoped instance instLindelofSpace : LindelofSpace SorgenfreyLine :=
  isLindelof_univ_iff.mp (isLindelof Set.univ)

/-- Every subspace of `SorgenfreyLine` is separable (`SorgenfreyLine` is hereditarily separable). -/
scoped instance instSeparableSpaceSubtype (s : Set SorgenfreyLine) : SeparableSpace ↥s := by
  classical
  obtain ⟨D_sub, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense ↥(toReal '' s)
  have : Countable ↥D_sub := hD_cnt.to_subtype
  choose f hfs hfeq using fun u : ↥D_sub ↦ u.1.2
  let D₀ : Set SorgenfreyLine := Set.range f
  have hD₀_cnt : D₀.Countable := Set.countable_range f
  have hD₀_sub : D₀ ⊆ s := by
    rintro _ ⟨u, rfl⟩
    exact hfs u
  have hD₀_closure : toReal '' s ⊆ closure (toReal '' D₀) := by
    rintro _ ⟨y, hys, rfl⟩
    rw [mem_closure_iff]
    intro W hW hyW
    have hW_sub : IsOpen ((Subtype.val : ↥(toReal '' s) → ℝ) ⁻¹' W) :=
      hW.preimage continuous_subtype_val
    obtain ⟨v, hvW, hvD⟩ :=
      hD_dense.inter_open_nonempty _ hW_sub ⟨⟨y.toReal, y, hys, rfl⟩, hyW⟩
    exact ⟨v.1, hvW, f ⟨v, hvD⟩, ⟨⟨v, hvD⟩, rfl⟩, hfeq ⟨v, hvD⟩⟩
  let L : Set SorgenfreyLine := {x ∈ s | ∃ ε : ℝ, 0 < ε ∧ s ∩ Set.Ioo x (x + ofReal ε) = ∅}
  have hL_sub : L ⊆ s := fun _ hx ↦ hx.1
  choose ε_fn hε_pos hε_empty using fun x : ↥L ↦ x.2.2
  let ε_ext : SorgenfreyLine → ℝ := fun x ↦ if hx : x ∈ L then ε_fn ⟨x, hx⟩ else 1
  have hL_lt : ∀ x ∈ L, x.toReal < x.toReal + ε_ext x := by
    intro x hx
    have hε_eq : ε_ext x = ε_fn ⟨x, hx⟩ := by simp only [ε_ext]; split_ifs; rfl
    rw [hε_eq]
    linarith [hε_pos ⟨x, hx⟩]
  have hL_disj : L.PairwiseDisjoint fun x ↦ Set.Ioo x.toReal (x.toReal + ε_ext x) := by
    have haux : ∀ {x y : SorgenfreyLine}, x ∈ L → y ∈ L → x < y →
        Disjoint (Set.Ioo x.toReal (x.toReal + ε_ext x))
          (Set.Ioo y.toReal (y.toReal + ε_ext y)) := by
      intro x y hx hy hxy
      have hle : x.toReal + ε_ext x ≤ y.toReal := by
        have hε_eq : ε_ext x = ε_fn ⟨x, hx⟩ := by simp only [ε_ext]; split_ifs; rfl
        rw [hε_eq]
        by_contra hlt
        push Not at hlt
        have hy_mem : y ∈ s ∩ Set.Ioo x (x + ofReal (ε_fn ⟨x, hx⟩)) := by
          refine ⟨hy.1, hxy, ?_⟩
          rw [← toReal_lt_toReal, toReal_add, toReal_ofReal]
          exact hlt
        rw [hε_empty ⟨x, hx⟩] at hy_mem
        exact hy_mem
      rw [Set.disjoint_left]
      intro r hr₁ hr₂
      linarith [hr₁.2, hr₂.1]
    intro x hx y hy hne
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · exact haux hx hy hxy
    · exact (haux hy hx hyx).symm
  have hL_cnt : L.Countable := countable_of_pairwiseDisjoint_Ioo _ _ hL_lt hL_disj
  let D : Set ↥s := Subtype.val ⁻¹' (D₀ ∪ L)
  refine ⟨⟨D, (hD₀_cnt.union hL_cnt).preimage Subtype.val_injective, ?_⟩⟩
  · rw [dense_iff_inter_open]
    rintro W hW ⟨⟨x, hxs⟩, hxW⟩
    rcases isOpen_induced_iff.mp hW with ⟨U, hU_open, rfl⟩
    rcases isOpen_iff_forall_exists_Ico.mp hU_open x hxW with ⟨b, hxb, hbU⟩
    let ε : ℝ := b.toReal - x.toReal
    have hε : 0 < ε := sub_pos.mpr (toReal_lt_toReal.mpr hxb)
    have hb_eq : x + ofReal ε = b := by
      ext
      simp [ε]
    by_cases hxL : x ∈ L
    · exact ⟨⟨x, hxs⟩, hxW, Or.inr hxL⟩
    · have hne : (s ∩ Set.Ioo x (x + ofReal ε)).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        exact hxL ⟨hxs, ε, hε, hempty⟩
      rcases hne with ⟨y, hys, hxy, hyb⟩
      have hy_cl : y.toReal ∈ closure (toReal '' D₀) := hD₀_closure ⟨y, hys, rfl⟩
      have hy_Ioo : y.toReal ∈ Set.Ioo x.toReal (x.toReal + ε) := by
        refine ⟨toReal_lt_toReal.mpr hxy, ?_⟩
        have hlt := toReal_lt_toReal.mpr hyb
        rwa [toReal_add, toReal_ofReal] at hlt
      rcases mem_closure_iff.mp hy_cl _ isOpen_Ioo hy_Ioo with ⟨_, ⟨hr₁, hr₂⟩, d, hdD₀, rfl⟩
      have hds : d ∈ s := hD₀_sub hdD₀
      refine ⟨⟨d, hds⟩, hbU ?_, Or.inl hdD₀⟩
      rw [← hb_eq]
      refine ⟨(toReal_lt_toReal.mp hr₁).le, ?_⟩
      rw [← toReal_lt_toReal, toReal_add, toReal_ofReal]
      exact hr₂

end SorgenfreyLine

/-! ### Hattori spaces $H(A)$ -/

/-- The Hattori space $H(A) = (\mathbb{R}, \tau(A))$ parametrized by a subset $A \subseteq
\mathbb{R}$, carrying Euclidean open-interval neighborhoods at points of $A$ and Sorgenfrey
half-open neighborhoods $[x, x + \varepsilon)$ at points of $\mathbb{R} \setminus A$. -/
@[ext]
structure HattoriSpace (A : Set ℝ) where
  /-- The underlying real number of a point in the Hattori space $H(A)$. -/
  toReal : ℝ

namespace HattoriSpace

section CarrierAndOrder

variable {A : Set ℝ}

/-- Canonical map embedding a real number into `HattoriSpace A`. -/
def ofReal (x : ℝ) : HattoriSpace A :=
  ⟨x⟩

@[simp] lemma ofReal_toReal (x : HattoriSpace A) : ofReal x.toReal = x := rfl

@[simp] lemma toReal_ofReal (x : ℝ) : (ofReal (A := A) x).toReal = x := rfl

/-- `HattoriSpace.toReal` is injective. -/
lemma toReal_injective : Function.Injective (toReal (A := A)) :=
  fun _ _ h ↦ HattoriSpace.ext h

/-- `HattoriSpace.ofReal` is injective. -/
lemma ofReal_injective : Function.Injective (ofReal (A := A)) :=
  fun _ _ h ↦ congrArg toReal h

@[simp] lemma ofReal_inj {x y : ℝ} : ofReal (A := A) x = ofReal y ↔ x = y :=
  ofReal_injective.eq_iff

/-- `HattoriSpace.toReal` is bijective. -/
lemma toReal_bijective : Function.Bijective (toReal (A := A)) :=
  ⟨toReal_injective, fun r ↦ ⟨ofReal r, rfl⟩⟩

/-- `HattoriSpace.ofReal` is bijective. -/
lemma ofReal_bijective : Function.Bijective (ofReal (A := A)) :=
  ⟨ofReal_injective, fun x ↦ ⟨x.toReal, ofReal_toReal x⟩⟩

/-- Canonical bijection between `HattoriSpace A` and $\mathbb{R}$. -/
def equivReal : HattoriSpace A ≃ ℝ where
  toFun := toReal
  invFun := ofReal
  left_inv := ofReal_toReal
  right_inv := toReal_ofReal

@[simp] lemma equivReal_apply (x : HattoriSpace A) : equivReal x = x.toReal := rfl

@[simp] lemma equivReal_symm_apply (x : ℝ) : equivReal.symm x = ofReal (A := A) x := rfl

/-- `HattoriSpace A` is inhabited by `ofReal 0`. -/
instance instInhabited : Inhabited (HattoriSpace A) :=
  ⟨ofReal 0⟩

/-- `HattoriSpace A` is nontrivial (`ofReal 0 ≠ ofReal 1`). -/
instance instNontrivial : Nontrivial (HattoriSpace A) :=
  ⟨⟨ofReal 0, ofReal 1, fun h ↦ zero_ne_one (congrArg toReal h)⟩⟩

/-- Linear order on `HattoriSpace A`, transported from $\mathbb{R}$. -/
noncomputable instance instLinearOrder : LinearOrder (HattoriSpace A) where
  le x y := x.toReal ≤ y.toReal
  lt x y := x.toReal < y.toReal
  le_refl x := le_refl x.toReal
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ hxy hyx := HattoriSpace.ext (le_antisymm hxy hyx)
  le_total x y := le_total x.toReal y.toReal
  toDecidableLE x y := Classical.dec (x.toReal ≤ y.toReal)

@[simp] lemma toReal_le_toReal {x y : HattoriSpace A} : x.toReal ≤ y.toReal ↔ x ≤ y := Iff.rfl

@[simp] lemma toReal_lt_toReal {x y : HattoriSpace A} : x.toReal < y.toReal ↔ x < y := Iff.rfl

@[simp] lemma ofReal_le_ofReal {x y : ℝ} : ofReal (A := A) x ≤ ofReal y ↔ x ≤ y := Iff.rfl

@[simp] lemma ofReal_lt_ofReal {x y : ℝ} : ofReal (A := A) x < ofReal y ↔ x < y := Iff.rfl

@[simp] lemma image_toReal_image_ofReal (s : Set ℝ) : toReal '' (ofReal (A := A) '' s) = s := by
  ext x; simp

@[simp] lemma image_ofReal_image_toReal (s : Set (HattoriSpace A)) :
    ofReal '' (toReal '' s) = s := by
  ext x; simp

@[simp] lemma preimage_toReal_Ioo (a b : ℝ) :
    toReal (A := A) ⁻¹' Set.Ioo a b = Set.Ioo (ofReal a) (ofReal b) := rfl

@[simp] lemma preimage_toReal_Ico (a b : ℝ) :
    toReal (A := A) ⁻¹' Set.Ico a b = Set.Ico (ofReal a) (ofReal b) := rfl

@[simp] lemma preimage_toReal_Icc (a b : ℝ) :
    toReal (A := A) ⁻¹' Set.Icc a b = Set.Icc (ofReal a) (ofReal b) := rfl

@[simp] lemma preimage_ofReal_Ioo (a b : HattoriSpace A) :
    ofReal ⁻¹' Set.Ioo a b = Set.Ioo a.toReal b.toReal := rfl

@[simp] lemma preimage_ofReal_Ico (a b : HattoriSpace A) :
    ofReal ⁻¹' Set.Ico a b = Set.Ico a.toReal b.toReal := rfl

@[simp] lemma preimage_ofReal_Icc (a b : HattoriSpace A) :
    ofReal ⁻¹' Set.Icc a b = Set.Icc a.toReal b.toReal := rfl

@[simp] lemma image_ofReal_Ioo (a b : ℝ) :
    ofReal (A := A) '' Set.Ioo a b = Set.Ioo (ofReal a) (ofReal b) := by
  ext x; exact ⟨by rintro ⟨r, hr, rfl⟩; exact hr, fun hx ↦ ⟨x.toReal, hx, ofReal_toReal x⟩⟩

@[simp] lemma image_ofReal_Ico (a b : ℝ) :
    ofReal (A := A) '' Set.Ico a b = Set.Ico (ofReal a) (ofReal b) := by
  ext x; exact ⟨by rintro ⟨r, hr, rfl⟩; exact hr, fun hx ↦ ⟨x.toReal, hx, ofReal_toReal x⟩⟩

@[simp] lemma image_ofReal_Icc (a b : ℝ) :
    ofReal (A := A) '' Set.Icc a b = Set.Icc (ofReal a) (ofReal b) := by
  ext x; exact ⟨by rintro ⟨r, hr, rfl⟩; exact hr, fun hx ↦ ⟨x.toReal, hx, ofReal_toReal x⟩⟩

@[simp] lemma image_toReal_Ioo (a b : HattoriSpace A) :
    toReal '' Set.Ioo a b = Set.Ioo a.toReal b.toReal := by
  ext r; exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hr ↦ ⟨ofReal r, hr, rfl⟩⟩

@[simp] lemma image_toReal_Ico (a b : HattoriSpace A) :
    toReal '' Set.Ico a b = Set.Ico a.toReal b.toReal := by
  ext r; exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hr ↦ ⟨ofReal r, hr, rfl⟩⟩

@[simp] lemma image_toReal_Icc (a b : HattoriSpace A) :
    toReal '' Set.Icc a b = Set.Icc a.toReal b.toReal := by
  ext r; exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hr ↦ ⟨ofReal r, hr, rfl⟩⟩

end CarrierAndOrder

/-! ### Hattori topology, topological basis, and neighborhood bases -/

/-- Canonical basis of the Hattori topology $\tau(A)$ on `HattoriSpace A`, consisting of all
Euclidean open intervals $(a, b)$ ($a < b$) together with all half-open intervals $[x, b)$ with
$x \notin A$ and $x < b$. -/
def hattoriBasis (A : Set ℝ) : Set (Set (HattoriSpace A)) :=
  {U | ∃ a b : ℝ, a < b ∧ U = Set.Ioo (ofReal a) (ofReal b)} ∪
    {U | ∃ x ∉ A, ∃ b > x, U = Set.Ico (ofReal x) (ofReal b)}

/-- Definitional equation for `HattoriSpace.hattoriBasis`. -/
lemma hattoriBasis_def (A : Set ℝ) :
    hattoriBasis A =
      {U | ∃ a b : ℝ, a < b ∧ U = Set.Ioo (ofReal a) (ofReal b)} ∪
        {U | ∃ x ∉ A, ∃ b > x, U = Set.Ico (ofReal x) (ofReal b)} :=
  rfl

/-- Membership characterization for `HattoriSpace.hattoriBasis`. -/
@[simp, grind =]
lemma mem_hattoriBasis_iff {A : Set ℝ} {U : Set (HattoriSpace A)} :
    U ∈ hattoriBasis A ↔
      (∃ a b : ℝ, a < b ∧ U = Set.Ioo (ofReal a) (ofReal b)) ∨
        (∃ x ∉ A, ∃ b > x, U = Set.Ico (ofReal x) (ofReal b)) :=
  Iff.rfl

/-- The Hattori topology $\tau(A)$ on `HattoriSpace A`, generated by `hattoriBasis A`. -/
@[instance_reducible]
def instTopologicalSpace (A : Set ℝ) : TopologicalSpace (HattoriSpace A) :=
  TopologicalSpace.generateFrom (hattoriBasis A)

attribute [instance] instTopologicalSpace

private lemma exists_Ioo_of_mem_hattoriBasis_of_mem {A : Set ℝ} {U : Set (HattoriSpace A)}
    {z : HattoriSpace A} (hU : U ∈ hattoriBasis A) (hzU : z ∈ U) (hzA : z.toReal ∈ A) :
    ∃ a b : ℝ, a < z.toReal ∧ z.toReal < b ∧ Set.Ioo (ofReal a) (ofReal b) ⊆ U := by
  rcases hU with ⟨a, b, _, rfl⟩ | ⟨x, hxA, b, _, rfl⟩
  · exact ⟨a, b, hzU.1, hzU.2, Set.Subset.rfl⟩
  · have hxz : x < z.toReal := lt_of_le_of_ne hzU.1 fun h ↦ hxA (h ▸ hzA)
    exact ⟨x, b, hxz, hzU.2, Set.Ioo_subset_Ico_self⟩

private lemma exists_Ico_of_mem_hattoriBasis {A : Set ℝ} {U : Set (HattoriSpace A)}
    {z : HattoriSpace A} (hU : U ∈ hattoriBasis A) (hzU : z ∈ U) :
    ∃ b : ℝ, z.toReal < b ∧ Set.Ico z (ofReal b) ⊆ U := by
  rcases hU with ⟨a, b, _, rfl⟩ | ⟨x, _, b, _, rfl⟩
  · refine ⟨b, hzU.2, fun y hy ↦ ⟨?_, hy.2⟩⟩
    exact lt_of_lt_of_le hzU.1 hy.1
  · exact ⟨b, hzU.2, Set.Ico_subset_Ico_left hzU.1⟩

/-- The family `hattoriBasis A` is a topological basis for `HattoriSpace A`. -/
theorem isTopologicalBasis_hattoriBasis (A : Set ℝ) :
    TopologicalSpace.IsTopologicalBasis (hattoriBasis A) := by
  refine ⟨?_, ?_, rfl⟩
  · intro t₁ ht₁ t₂ ht₂ z ⟨hz₁, hz₂⟩
    by_cases hzA : z.toReal ∈ A
    · obtain ⟨a₁, b₁, ha₁, hb₁, hsub₁⟩ := exists_Ioo_of_mem_hattoriBasis_of_mem ht₁ hz₁ hzA
      obtain ⟨a₂, b₂, ha₂, hb₂, hsub₂⟩ := exists_Ioo_of_mem_hattoriBasis_of_mem ht₂ hz₂ hzA
      let a := max a₁ a₂
      let b := min b₁ b₂
      have haz : a < z.toReal := max_lt ha₁ ha₂
      have hzb : z.toReal < b := lt_min hb₁ hb₂
      refine ⟨Set.Ioo (ofReal a) (ofReal b), Or.inl ⟨a, b, haz.trans hzb, rfl⟩, ⟨haz, hzb⟩, ?_⟩
      intro y hy
      exact ⟨hsub₁ ⟨lt_of_le_of_lt (le_max_left a₁ a₂) hy.1,
        lt_of_lt_of_le hy.2 (min_le_left b₁ b₂)⟩,
        hsub₂ ⟨lt_of_le_of_lt (le_max_right a₁ a₂) hy.1,
          lt_of_lt_of_le hy.2 (min_le_right b₁ b₂)⟩⟩
    · obtain ⟨b₁, hb₁, hsub₁⟩ := exists_Ico_of_mem_hattoriBasis ht₁ hz₁
      obtain ⟨b₂, hb₂, hsub₂⟩ := exists_Ico_of_mem_hattoriBasis ht₂ hz₂
      let b := min b₁ b₂
      have hzb : z.toReal < b := lt_min hb₁ hb₂
      refine ⟨Set.Ico (ofReal z.toReal) (ofReal b), Or.inr ⟨z.toReal, hzA, b, hzb, rfl⟩,
        ⟨le_rfl, hzb⟩, ?_⟩
      rw [ofReal_toReal]
      intro y hy
      exact ⟨hsub₁ ⟨hy.1, lt_of_lt_of_le hy.2 (min_le_left b₁ b₂)⟩,
        hsub₂ ⟨hy.1, lt_of_lt_of_le hy.2 (min_le_right b₁ b₂)⟩⟩
  · ext z
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    refine ⟨Set.Ioo (ofReal (z.toReal - 1)) (ofReal (z.toReal + 1)),
      Or.inl ⟨z.toReal - 1, z.toReal + 1, by linarith, rfl⟩, ?_⟩
    exact ⟨by change z.toReal - 1 < z.toReal; linarith,
      by change z.toReal < z.toReal + 1; linarith⟩

section TopologyAPI

variable {A : Set ℝ}

/-- At every point $x \in H(A)$ with $x \in A$, the symmetric open intervals $(x - \varepsilon,
x + \varepsilon)$ ($\varepsilon > 0$) form a neighborhood basis of $x$. -/
theorem hasBasis_nhds_of_mem {x : HattoriSpace A} (hx : x.toReal ∈ A) :
    (𝓝 x).HasBasis (0 < ·)
      (fun ε ↦ Set.Ioo (ofReal (x.toReal - ε)) (ofReal (x.toReal + ε))) := by
  rw [Filter.hasBasis_iff]
  intro s
  rw [(isTopologicalBasis_hattoriBasis A).mem_nhds_iff]
  constructor
  · rintro ⟨U, hU, hxU, hUs⟩
    obtain ⟨a, b, ha, hb, hsub⟩ := exists_Ioo_of_mem_hattoriBasis_of_mem hU hxU hx
    let ε : ℝ := min (x.toReal - a) (b - x.toReal)
    have hε : 0 < ε := lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
    refine ⟨ε, hε, (Set.Subset.trans ?_ hsub).trans hUs⟩
    intro y hy
    have h₁ : x.toReal - ε < y.toReal := hy.1
    have h₂ : y.toReal < x.toReal + ε := hy.2
    have h₃ : ε ≤ x.toReal - a := min_le_left _ _
    have h₄ : ε ≤ b - x.toReal := min_le_right _ _
    exact ⟨by change a < y.toReal; linarith, by change y.toReal < b; linarith⟩
  · rintro ⟨ε, hε, hsub⟩
    refine ⟨Set.Ioo (ofReal (x.toReal - ε)) (ofReal (x.toReal + ε)),
      Or.inl ⟨x.toReal - ε, x.toReal + ε, by linarith, rfl⟩, ?_, hsub⟩
    exact ⟨by change x.toReal - ε < x.toReal; linarith,
      by change x.toReal < x.toReal + ε; linarith⟩

/-- At every point $x \in H(A)$ with $x \notin A$, the half-open intervals $[x, x + \varepsilon)$
($\varepsilon > 0$) form a neighborhood basis of $x$. -/
theorem hasBasis_nhds_of_notMem {x : HattoriSpace A} (hx : x.toReal ∉ A) :
    (𝓝 x).HasBasis (0 < ·) (fun ε ↦ Set.Ico x (ofReal (x.toReal + ε))) := by
  rw [Filter.hasBasis_iff]
  intro s
  rw [(isTopologicalBasis_hattoriBasis A).mem_nhds_iff]
  constructor
  · rintro ⟨U, hU, hxU, hUs⟩
    obtain ⟨b, hb, hsub⟩ := exists_Ico_of_mem_hattoriBasis hU hxU
    refine ⟨b - x.toReal, sub_pos.mpr hb, ?_⟩
    rw [add_sub_cancel]
    exact hsub.trans hUs
  · rintro ⟨ε, hε, hsub⟩
    refine ⟨Set.Ico x (ofReal (x.toReal + ε)),
      Or.inr ⟨x.toReal, hx, x.toReal + ε, by linarith, by rw [ofReal_toReal x]⟩, ?_, hsub⟩
    exact ⟨le_rfl, by change x.toReal < x.toReal + ε; linarith⟩

/-- A subset $U$ of `HattoriSpace A` is open if and only if every $x \in U$ with $x \in A$ admits
$\varepsilon > 0$ with $(x - \varepsilon, x + \varepsilon) \subseteq U$, and every $x \in U$ with
$x \notin A$ admits $\varepsilon > 0$ with $[x, x + \varepsilon) \subseteq U$. -/
theorem isOpen_iff {U : Set (HattoriSpace A)} :
    IsOpen U ↔
      (∀ x ∈ U, x.toReal ∈ A →
        ∃ ε > 0, Set.Ioo (ofReal (x.toReal - ε)) (ofReal (x.toReal + ε)) ⊆ U) ∧
      (∀ x ∈ U, x.toReal ∉ A →
        ∃ ε > 0, Set.Ico x (ofReal (x.toReal + ε)) ⊆ U) := by
  rw [isOpen_iff_mem_nhds]
  constructor
  · intro h
    exact ⟨fun x hxU hxA ↦ (hasBasis_nhds_of_mem hxA).mem_iff.mp (h x hxU),
      fun x hxU hxA ↦ (hasBasis_nhds_of_notMem hxA).mem_iff.mp (h x hxU)⟩
  · rintro ⟨h₁, h₂⟩ x hxU
    by_cases hxA : x.toReal ∈ A
    · exact (hasBasis_nhds_of_mem hxA).mem_iff.mpr (h₁ x hxU hxA)
    · exact (hasBasis_nhds_of_notMem hxA).mem_iff.mpr (h₂ x hxU hxA)

/-- Every open interval $(a, b)$ is open in `HattoriSpace A`. -/
theorem isOpen_Ioo (a b : HattoriSpace A) : IsOpen (Set.Ioo a b) := by
  by_cases hab : a < b
  · exact (isTopologicalBasis_hattoriBasis A).isOpen
      (Or.inl ⟨a.toReal, b.toReal, hab, by simp⟩)
  · rw [Set.Ioo_eq_empty hab]
    exact isOpen_empty

/-- The canonical projection `HattoriSpace.toReal : HattoriSpace A → ℝ` onto the Euclidean real
line is continuous. -/
theorem continuous_toReal : Continuous (toReal : HattoriSpace A → ℝ) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  rcases Metric.isOpen_iff.mp hU x.toReal hx with ⟨ε, hε, hball⟩
  refine ⟨Set.Ioo (ofReal (x.toReal - ε)) (ofReal (x.toReal + ε)), ?_, isOpen_Ioo _ _, ?_⟩
  · intro y hy
    apply hball
    rw [Real.ball_eq_Ioo]
    exact hy
  · exact ⟨by change x.toReal - ε < x.toReal; linarith,
      by change x.toReal < x.toReal + ε; linarith⟩

/-- Every open upper ray $(a, \infty)$ is open in `HattoriSpace A`. -/
theorem isOpen_Ioi (a : HattoriSpace A) : IsOpen (Set.Ioi a) :=
  _root_.isOpen_Ioi.preimage (f := toReal) continuous_toReal

/-- Every open lower ray $(-\infty, a)$ is open in `HattoriSpace A`. -/
theorem isOpen_Iio (a : HattoriSpace A) : IsOpen (Set.Iio a) :=
  _root_.isOpen_Iio.preimage (f := toReal) continuous_toReal

/-- Every closed lower ray $(-\infty, a]$ is closed in `HattoriSpace A`. -/
theorem isClosed_Iic (a : HattoriSpace A) : IsClosed (Set.Iic a) :=
  _root_.isClosed_Iic.preimage (f := toReal) continuous_toReal

/-- Every closed upper ray $[a, \infty)$ is closed in `HattoriSpace A`. -/
theorem isClosed_Ici (a : HattoriSpace A) : IsClosed (Set.Ici a) :=
  _root_.isClosed_Ici.preimage (f := toReal) continuous_toReal

/-- Every closed bounded interval $[a, b]$ is closed in `HattoriSpace A`. -/
theorem isClosed_Icc (a b : HattoriSpace A) : IsClosed (Set.Icc a b) :=
  _root_.isClosed_Icc.preimage (f := toReal) continuous_toReal

/-- Whenever $a \notin A$, the half-open interval $[a, b)$ is open in `HattoriSpace A`. -/
theorem isOpen_Ico_of_notMem {a b : ℝ} (ha : a ∉ A) :
    IsOpen (Set.Ico (ofReal (A := A) a) (ofReal b)) := by
  by_cases hab : a < b
  · exact (isTopologicalBasis_hattoriBasis A).isOpen (Or.inr ⟨a, ha, b, hab, rfl⟩)
  · rw [Set.Ico_eq_empty (mt ofReal_lt_ofReal.mp hab)]
    exact isOpen_empty

/-- Whenever $a \notin A$, the closed upper ray $[a, \infty)$ is open in `HattoriSpace A`. -/
theorem isOpen_Ici_of_notMem {a : ℝ} (ha : a ∉ A) :
    IsOpen (Set.Ici (ofReal (A := A) a)) := by
  have heq : Set.Ici (ofReal (A := A) a) =
      Set.Ico (ofReal a) (ofReal (a + 1)) ∪ Set.Ioi (ofReal a) := by
    ext x
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ico, Set.mem_Ioi, ← toReal_le_toReal,
      ← toReal_lt_toReal, toReal_ofReal]
    exact ⟨fun hx ↦ by
      by_cases h : x.toReal < a + 1
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (by linarith),
      fun hx ↦ hx.elim And.left le_of_lt⟩
  rw [heq]
  exact (isOpen_Ico_of_notMem ha).union (isOpen_Ioi _)

/-- Whenever $a \notin A$ and $b \notin A$, the half-open interval $[a, b)$ is clopen in
`HattoriSpace A`. -/
theorem isClopen_Ico_of_notMem {a b : ℝ} (ha : a ∉ A) (hb : b ∉ A) :
    IsClopen (Set.Ico (ofReal (A := A) a) (ofReal b)) := by
  refine ⟨?_, isOpen_Ico_of_notMem ha⟩
  rw [← Set.Ici_inter_Iio, ← Set.compl_Ici]
  exact (isClosed_Ici _).inter (isOpen_Ici_of_notMem hb).isClosed_compl

/-- The canonical identity map from `SorgenfreyLine` onto `HattoriSpace A` is continuous. -/
theorem continuous_ofSorgenfrey :
    Continuous (fun x : TopologicalSpace.SorgenfreyLine ↦ ofReal (A := A) x.toReal) := by
  rw [(isTopologicalBasis_hattoriBasis A).continuous_iff]
  rintro U (⟨a, b, _, rfl⟩ | ⟨x, _, b, _, rfl⟩)
  · exact (_root_.isOpen_Ioo (a := a) (b := b)).preimage
      TopologicalSpace.SorgenfreyLine.continuous_toReal
  · exact TopologicalSpace.SorgenfreyLine.isOpen_Ico
      (TopologicalSpace.SorgenfreyLine.ofReal x) (TopologicalSpace.SorgenfreyLine.ofReal b)

end TopologyAPI

/-! ### Separation, countability, hereditary Lindelöf, and hereditary separability -/

section TopologicalProperties

open scoped SorgenfreyLine

variable {A : Set ℝ}

/-- Every Hattori space `HattoriSpace A` is first-countable. -/
instance instFirstCountableTopology : FirstCountableTopology (HattoriSpace A) where
  nhds_generated_countable x := by
    by_cases hx : x.toReal ∈ A
    · have hbasis : (𝓝 x).HasBasis (fun _ : ℕ ↦ True)
          (fun n ↦ Set.Ioo (ofReal (x.toReal - 1 / ((n : ℝ) + 1)))
            (ofReal (x.toReal + 1 / ((n : ℝ) + 1)))) := by
        rw [Filter.hasBasis_iff]
        intro s
        rw [(hasBasis_nhds_of_mem hx).mem_iff]
        constructor
        · rintro ⟨ε, hε, hsub⟩
          rcases exists_nat_one_div_lt hε with ⟨n, hn⟩
          refine ⟨n, trivial, Set.Subset.trans ?_ hsub⟩
          intro y hy
          have h₁ : x.toReal - 1 / ((n : ℝ) + 1) < y.toReal := hy.1
          have h₂ : y.toReal < x.toReal + 1 / ((n : ℝ) + 1) := hy.2
          exact ⟨by change x.toReal - ε < y.toReal; linarith,
            by change y.toReal < x.toReal + ε; linarith⟩
        · rintro ⟨n, -, hsub⟩
          exact ⟨1 / ((n : ℝ) + 1), by positivity, hsub⟩
      exact hbasis.isCountablyGenerated
    · have hbasis : (𝓝 x).HasBasis (fun _ : ℕ ↦ True)
          (fun n ↦ Set.Ico x (ofReal (x.toReal + 1 / ((n : ℝ) + 1)))) := by
        rw [Filter.hasBasis_iff]
        intro s
        rw [(hasBasis_nhds_of_notMem hx).mem_iff]
        constructor
        · rintro ⟨ε, hε, hsub⟩
          rcases exists_nat_one_div_lt hε with ⟨n, hn⟩
          refine ⟨n, trivial, (Set.Ico_subset_Ico_right ?_).trans hsub⟩
          rw [ofReal_le_ofReal]
          linarith
        · rintro ⟨n, -, hsub⟩
          exact ⟨1 / ((n : ℝ) + 1), by positivity, hsub⟩
      exact hbasis.isCountablyGenerated

/-- Every Hattori space `HattoriSpace A` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (HattoriSpace A) :=
  T2Space.of_injective_continuous toReal_injective continuous_toReal

/-- Every Hattori space `HattoriSpace A` is a $T_1$-space. -/
instance instT1Space : T1Space (HattoriSpace A) :=
  inferInstance

/-- Every Hattori space `HattoriSpace A` is regular. -/
instance instRegularSpace : RegularSpace (HattoriSpace A) := by
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun x s hs ↦ ?_
  by_cases hx : x.toReal ∈ A
  · obtain ⟨ε, hε, hsub⟩ := (hasBasis_nhds_of_mem hx).mem_iff.mp hs
    refine ⟨Set.Icc (ofReal (x.toReal - ε / 2)) (ofReal (x.toReal + ε / 2)), ?_,
      isClosed_Icc _ _, Set.Subset.trans ?_ hsub⟩
    · refine mem_of_superset
        ((isOpen_Ioo (ofReal (x.toReal - ε / 2)) (ofReal (x.toReal + ε / 2))).mem_nhds ?_)
        Set.Ioo_subset_Icc_self
      exact ⟨by change x.toReal - ε / 2 < x.toReal; linarith,
        by change x.toReal < x.toReal + ε / 2; linarith⟩
    · intro y hy
      have h₁ : x.toReal - ε / 2 ≤ y.toReal := hy.1
      have h₂ : y.toReal ≤ x.toReal + ε / 2 := hy.2
      exact ⟨by change x.toReal - ε < y.toReal; linarith,
        by change y.toReal < x.toReal + ε; linarith⟩
  · obtain ⟨ε, hε, hsub⟩ := (hasBasis_nhds_of_notMem hx).mem_iff.mp hs
    refine ⟨Set.Icc x (ofReal (x.toReal + ε / 2)), ?_,
      isClosed_Icc _ _, Set.Subset.trans ?_ hsub⟩
    · have hopen : IsOpen (Set.Ico x (ofReal (x.toReal + ε / 2))) := by
        simpa only [ofReal_toReal] using
          isOpen_Ico_of_notMem (A := A) (b := x.toReal + ε / 2) hx
      refine mem_of_superset (hopen.mem_nhds ?_) Set.Ico_subset_Icc_self
      exact ⟨le_rfl, by change x.toReal < x.toReal + ε / 2; linarith⟩
    · intro y hy
      have h₂ : y.toReal ≤ x.toReal + ε / 2 := hy.2
      exact ⟨hy.1, by change y.toReal < x.toReal + ε; linarith⟩

/-- Every Hattori space `HattoriSpace A` is a $T_3$-space. -/
instance instT3Space : T3Space (HattoriSpace A) :=
  inferInstance

/-- Every subset of `HattoriSpace A` is Lindelöf (`HattoriSpace A` is hereditarily Lindelöf). -/
theorem isLindelof (s : Set (HattoriSpace A)) : IsLindelof s := by
  let f : TopologicalSpace.SorgenfreyLine → HattoriSpace A := fun x ↦ ofReal x.toReal
  have hf_surj : Function.Surjective f :=
    fun y ↦ ⟨TopologicalSpace.SorgenfreyLine.ofReal y.toReal, ofReal_toReal y⟩
  rw [← Set.image_preimage_eq s hf_surj]
  exact (SorgenfreyLine.isLindelof (f ⁻¹' s)).image continuous_ofSorgenfrey

/-- Every Hattori space `HattoriSpace A` is a Lindelöf space. -/
instance instLindelofSpace : LindelofSpace (HattoriSpace A) :=
  isLindelof_univ_iff.mp (isLindelof Set.univ)

/-- Every subspace of `HattoriSpace A` is a Lindelöf space. -/
instance instLindelofSpaceSubtype (s : Set (HattoriSpace A)) : LindelofSpace ↥s :=
  isLindelof_iff_lindelofSpace.mp (isLindelof s)

/-- Every Hattori space `HattoriSpace A` is separable. -/
instance instSeparableSpace : TopologicalSpace.SeparableSpace (HattoriSpace A) := by
  have hsurj : Function.Surjective
      (fun x : TopologicalSpace.SorgenfreyLine ↦ ofReal (A := A) x.toReal) :=
    fun y ↦ ⟨TopologicalSpace.SorgenfreyLine.ofReal y.toReal, ofReal_toReal y⟩
  exact hsurj.denseRange.separableSpace continuous_ofSorgenfrey

/-- Every subspace of `HattoriSpace A` is separable (`HattoriSpace A` is hereditarily
separable). -/
instance instSeparableSpaceSubtype (s : Set (HattoriSpace A)) :
    TopologicalSpace.SeparableSpace ↥s := by
  let f : TopologicalSpace.SorgenfreyLine → HattoriSpace A := fun x ↦ ofReal x.toReal
  let g : ↥(f ⁻¹' s) → ↥s := fun x ↦ ⟨f x.1, x.2⟩
  have hg_cont : Continuous g :=
    (continuous_ofSorgenfrey.comp continuous_subtype_val).subtype_mk _
  have hg_surj : Function.Surjective g := fun y ↦
    ⟨⟨TopologicalSpace.SorgenfreyLine.ofReal y.1.toReal, by simp [f]⟩,
      Subtype.ext (ofReal_toReal y.1)⟩
  exact hg_surj.denseRange.separableSpace hg_cont

end TopologicalProperties

end HattoriSpace

end Papers.arxiv_2309_11990
