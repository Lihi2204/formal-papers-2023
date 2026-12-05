module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wojciech Bielas, Mateusz Kula, Szymon Plewik, "On compact subsets of the reals",
arXiv:2312.13047 (v1), https://arxiv.org/abs/2312.13047. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Topology.Order.DedekindCompletion
public import Papers.arxiv_2312_13047.Defs

import PaperLib.Topology.Instances.BrouwerCantor
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Topology.ConnectedComponents

/-!
# Order Structure of Gaps and Intervals for Compact Real Subsets (`arXiv:2312.13047`)

This module formalizes the gap/interval order infrastructure from Section 3 (lines 380--395) of
Wojciech Bielas, Mateusz Kula, and Szymon Plewik, *On compact subsets of the reals*
(`arXiv:2312.13047v1`):
1. Structure of `gapsOf X` ($\mathcal{A}_X$) and `intervalsOf X` ($\mathcal{B}_X$), free endpoints,
   density of $\bigcup(\mathcal{A}_X \cup \mathcal{B}_X)$, and linear order `GapInterval X`.
2. Proposition 10 (`\label{p1}`, `exists_strictMono_homeomorph_image_eq_iff`).
3. Cantor-set characterizations (`exists_strictMono_homeomorph_cantorSet_of_intervalsOf_empty`,
   `exists_strictMono_homeomorph_cantorSet_of_perfect_empty_interior`) and
   `nonempty_orderIso_of_countable_dense_bounded`.

## Source correspondence (`main.tex`, `arXiv:2312.13047v1`)

- Section 3, lines 380--395 (`GapInterval`, `\label{p1}`, Cantor set characterizations).
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace Topology

namespace Papers.arxiv_2312_13047

/-! ### Structure of `gapsOf X` and `intervalsOf X` and canonical linear order -/

section GapIntervalStructure

/-- Every $X$-gap is nonempty. -/
lemma IsGapOf.nonempty {X G : Set ℝ} (hG : IsGapOf X G) : G.Nonempty :=
  let ⟨x, hx, heq⟩ := isGapOf_iff.mp hG; ⟨x, heq ▸ mem_connectedComponentIn hx⟩

/-- Every $X$-gap is contained in $X^c$. -/
lemma IsGapOf.subset_compl {X G : Set ℝ} (hG : IsGapOf X G) : G ⊆ Xᶜ :=
  let ⟨x, _, heq⟩ := isGapOf_iff.mp hG; heq ▸ connectedComponentIn_subset Xᶜ x

/-- Every $X$-gap is preconnected. -/
lemma IsGapOf.isPreconnected {X G : Set ℝ} (hG : IsGapOf X G) : IsPreconnected G :=
  let ⟨_, _, heq⟩ := isGapOf_iff.mp hG; heq ▸ isPreconnected_connectedComponentIn

/-- Every $X$-gap is order-connected (`Set.OrdConnected`). -/
lemma IsGapOf.ordConnected {X G : Set ℝ} (hG : IsGapOf X G) : G.OrdConnected :=
  hG.isPreconnected.ordConnected

/-- For closed $X \subseteq \mathbb{R}$, every $X$-gap is open in $\mathbb{R}$. -/
lemma IsGapOf.isOpen {X G : Set ℝ} (hX : IsClosed X) (hG : IsGapOf X G) : IsOpen G := by
  obtain ⟨x, _, rfl⟩ := isGapOf_iff.mp hG
  refine isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp hX.isOpen_compl y (connectedComponentIn_subset Xᶜ x hy)
  refine Filter.mem_of_superset (Metric.ball_mem_nhds y hr) fun z hz ↦ ?_
  have hsub := isPreconnected_Ioo.subset_connectedComponentIn
    (show y ∈ Ioo (y - r) (y + r) from ⟨by linarith, by linarith⟩) (Real.ball_eq_Ioo y r ▸ hball)
  exact (connectedComponentIn_eq hy).symm ▸ hsub (Real.ball_eq_Ioo y r ▸ hz)

/-- The family $\mathcal{A}_X = \mathrm{gapsOf}\, X$ is pairwise disjoint. -/
theorem gapsOf_pairwiseDisjoint (X : Set ℝ) : (gapsOf X).PairwiseDisjoint id := by
  intro _ hG₁ _ hG₂ hne
  obtain ⟨_, _, rfl⟩ := isGapOf_iff.mp (mem_gapsOf_iff.mp hG₁)
  obtain ⟨_, _, rfl⟩ := isGapOf_iff.mp (mem_gapsOf_iff.mp hG₂)
  exact disjoint_left.mpr fun _ hz₁ hz₂ ↦ hne
    ((connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm)

/-- For closed $X \subseteq \mathbb{R}$, the family `gapsOf X` is countable. -/
theorem countable_gapsOf {X : Set ℝ} (hX : IsClosed X) : (gapsOf X).Countable :=
  (gapsOf_pairwiseDisjoint X).countable_of_isOpen
    (fun _ hG ↦ IsGapOf.isOpen hX (mem_gapsOf_iff.mp hG))
    fun _ hG ↦ IsGapOf.nonempty (mem_gapsOf_iff.mp hG)

/-- The only gap of the empty set is `Set.univ`. -/
theorem gapsOf_empty : gapsOf (∅ : Set ℝ) = {Set.univ} := by
  have huniv : ∀ x : ℝ, connectedComponentIn Set.univ x = Set.univ := fun x ↦
    eq_univ_of_univ_subset (isPreconnected_univ.subset_connectedComponentIn (mem_univ x) Subset.rfl)
  ext G; simp only [mem_gapsOf_iff, isGapOf_iff, compl_empty, mem_univ, true_and, mem_singleton_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ hx.trans (huniv x), fun h ↦ ⟨0, h.trans (huniv 0).symm⟩⟩

/-- Every $X$-interval is nonempty. -/
lemma IsIntervalOf.nonempty {X I : Set ℝ} (hI : IsIntervalOf X I) : I.Nonempty :=
  (isIntervalOf_iff.mp hI).2.nonempty

/-- Every $X$-interval is nontrivial. -/
lemma IsIntervalOf.nontrivial {X I : Set ℝ} (hI : IsIntervalOf X I) : I.Nontrivial :=
  (isIntervalOf_iff.mp hI).2

/-- Every $X$-interval is contained in $X$. -/
lemma IsIntervalOf.subset {X I : Set ℝ} (hI : IsIntervalOf X I) : I ⊆ X :=
  let ⟨⟨x, _, heq⟩, _⟩ := isIntervalOf_iff.mp hI; heq ▸ connectedComponentIn_subset X x

/-- Every $X$-interval is preconnected. -/
lemma IsIntervalOf.isPreconnected {X I : Set ℝ} (hI : IsIntervalOf X I) : IsPreconnected I :=
  let ⟨⟨_, _, heq⟩, _⟩ := isIntervalOf_iff.mp hI; heq ▸ isPreconnected_connectedComponentIn

/-- Every $X$-interval is order-connected (`Set.OrdConnected`). -/
lemma IsIntervalOf.ordConnected {X I : Set ℝ} (hI : IsIntervalOf X I) : I.OrdConnected :=
  hI.isPreconnected.ordConnected

/-- For closed $X \subseteq \mathbb{R}$, every $X$-interval is closed in $\mathbb{R}$. -/
lemma IsIntervalOf.isClosed {X I : Set ℝ} (hX : IsClosed X) (hI : IsIntervalOf X I) : IsClosed I :=
  let ⟨⟨_, _, heq⟩, _⟩ := isIntervalOf_iff.mp hI; heq ▸ hX.connectedComponentIn

/-- For compact $X \subseteq \mathbb{R}$, every $X$-interval is compact. -/
lemma IsIntervalOf.isCompact {X I : Set ℝ} (hX : IsCompact X) (hI : IsIntervalOf X I) :
    IsCompact I := hX.of_isClosed_subset (hI.isClosed hX.isClosed) hI.subset

/-- The family $\mathcal{B}_X = \mathrm{intervalsOf}\, X$ is pairwise disjoint. -/
theorem intervalsOf_pairwiseDisjoint (X : Set ℝ) : (intervalsOf X).PairwiseDisjoint id := by
  intro _ hI₁ _ hI₂ hne
  obtain ⟨⟨_, _, rfl⟩, _⟩ := isIntervalOf_iff.mp (mem_intervalsOf_iff.mp hI₁)
  obtain ⟨⟨_, _, rfl⟩, _⟩ := isIntervalOf_iff.mp (mem_intervalsOf_iff.mp hI₂)
  exact disjoint_left.mpr fun _ hz₁ hz₂ ↦ hne
    ((connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm)

/-- Every $X$-interval contains a rational number, hence `intervalsOf X` is countable. -/
theorem countable_intervalsOf (X : Set ℝ) : (intervalsOf X).Countable := by
  have hrat : ∀ I ∈ intervalsOf X, ∃ q : ℚ, (q : ℝ) ∈ I := fun I hI ↦ by
    have hI' := mem_intervalsOf_iff.mp hI
    obtain ⟨a, ha, b, hb, hab⟩ := hI'.nontrivial
    rcases hab.lt_or_gt with h | h
    · obtain ⟨q, h1, h2⟩ := exists_rat_btwn h; exact ⟨q, hI'.ordConnected.out ha hb ⟨h1.le, h2.le⟩⟩
    · obtain ⟨q, h1, h2⟩ := exists_rat_btwn h; exact ⟨q, hI'.ordConnected.out hb ha ⟨h1.le, h2.le⟩⟩
  classical
  let f : ↥(intervalsOf X) → ℚ := fun I ↦ (hrat I.1 I.2).choose
  refine Injective.countable (f := f) (fun I₁ I₂ heq ↦ Subtype.ext <| by_contra fun hne ↦ ?_)
    |>.to_set
  have h1 : ((f I₁ : ℚ) : ℝ) ∈ I₁.1 := (hrat I₁.1 I₁.2).choose_spec
  have h2 : ((f I₂ : ℚ) : ℝ) ∈ I₂.1 := (hrat I₂.1 I₂.2).choose_spec
  have heq' : ((f I₁ : ℚ) : ℝ) = (f I₂ : ℚ) := congrArg (Rat.cast : ℚ → ℝ) heq
  rw [← heq'] at h2
  exact (intervalsOf_pairwiseDisjoint X I₁.2 I₂.2 hne).notMem_of_mem_left h1 h2

/-- The families `gapsOf X` and `intervalsOf X` are disjoint. -/
theorem disjoint_gapsOf_intervalsOf (X : Set ℝ) : Disjoint (gapsOf X) (intervalsOf X) :=
  disjoint_left.mpr fun _ hG hI ↦ let ⟨_, hx⟩ := (mem_gapsOf_iff.mp hG).nonempty
    (mem_gapsOf_iff.mp hG).subset_compl hx ((mem_intervalsOf_iff.mp hI).subset hx)

/-- The union of all $X$-gaps is $X^c$. -/
theorem sUnion_gapsOf_eq_compl (X : Set ℝ) : ⋃₀ gapsOf X = Xᶜ :=
  Subset.antisymm (sUnion_subset fun _ hG ↦ (mem_gapsOf_iff.mp hG).subset_compl)
    fun x hx ↦ mem_sUnion.mpr ⟨connectedComponentIn Xᶜ x,
      mem_gapsOf_iff.mpr (isGapOf_iff.mpr ⟨x, hx, rfl⟩), mem_connectedComponentIn hx⟩

/-- For nonempty compact $X \subseteq \mathbb{R}$, $(-\infty, \inf X)$ is an $X$-gap. -/
lemma Iio_sInf_mem_gapsOf {X : Set ℝ} (hX : IsCompact X) (hXne : X.Nonempty) :
    Iio (sInf X) ∈ gapsOf X := by
  have hx0 : sInf X - 1 ∈ Xᶜ := fun hmem ↦ by linarith [csInf_le hX.bddBelow hmem]
  refine mem_gapsOf_iff.mpr (isGapOf_iff.mpr ⟨sInf X - 1, hx0, Subset.antisymm
    (isPreconnected_Iio.subset_connectedComponentIn (by linarith : sInf X - 1 < sInf X)
      fun _ hy hyX ↦ (show _ < sInf X from hy).not_ge (csInf_le hX.bddBelow hyX))
    fun _ hy ↦ by_contra fun hny ↦ connectedComponentIn_subset Xᶜ _
      (isPreconnected_connectedComponentIn.ordConnected.out (mem_connectedComponentIn hx0) hy
        ⟨by linarith, not_lt.mp hny⟩) (hX.sInf_mem hXne)⟩)

/-- For nonempty compact $X \subseteq \mathbb{R}$, $(\sup X, +\infty)$ is an $X$-gap. -/
lemma Ioi_sSup_mem_gapsOf {X : Set ℝ} (hX : IsCompact X) (hXne : X.Nonempty) :
    Ioi (sSup X) ∈ gapsOf X := by
  have hx0 : sSup X + 1 ∈ Xᶜ := fun hmem ↦ by linarith [le_csSup hX.bddAbove hmem]
  refine mem_gapsOf_iff.mpr (isGapOf_iff.mpr ⟨sSup X + 1, hx0, Subset.antisymm
    (isPreconnected_Ioi.subset_connectedComponentIn (by linarith : sSup X < sSup X + 1)
      fun _ hy hyX ↦ (show sSup X < _ from hy).not_ge (le_csSup hX.bddAbove hyX))
    fun _ hy ↦ by_contra fun hny ↦ connectedComponentIn_subset Xᶜ _
      (isPreconnected_connectedComponentIn.ordConnected.out hy (mem_connectedComponentIn hx0)
        ⟨not_lt.mp hny, by linarith⟩) (hX.sSup_mem hXne)⟩)

/-- An open interval $(a, b) \subseteq X^c$ with $a, b \in X$ and $a < b$ is an $X$-gap. -/
lemma Ioo_mem_gapsOf {X : Set ℝ} {a b : ℝ} (hab : a < b) (ha : a ∈ X) (hb : b ∈ X)
    (hsub : Ioo a b ⊆ Xᶜ) : Ioo a b ∈ gapsOf X := by
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  refine mem_gapsOf_iff.mpr (isGapOf_iff.mpr ⟨(a + b) / 2, hsub hm, Subset.antisymm
    (isPreconnected_Ioo.subset_connectedComponentIn hm hsub) fun _ hy ↦ ⟨?_, ?_⟩⟩)
  · exact by_contra fun hna ↦ connectedComponentIn_subset Xᶜ _
      (isPreconnected_connectedComponentIn.ordConnected.out hy (mem_connectedComponentIn (hsub hm))
        ⟨not_lt.mp hna, hm.1.le⟩) ha
  · exact by_contra fun hnb ↦ connectedComponentIn_subset Xᶜ _
      (isPreconnected_connectedComponentIn.ordConnected.out (mem_connectedComponentIn (hsub hm)) hy
        ⟨hm.2.le, not_lt.mp hnb⟩) hb

/-- Classification of $X$-gaps for nonempty compact $X \subseteq \mathbb{R}$. -/
theorem IsGapOf.eq_Iio_or_Ioi_or_Ioo {X G : Set ℝ} (hX : IsCompact X) (hXne : X.Nonempty)
    (hG : G ∈ gapsOf X) :
    G = Iio (sInf X) ∨ G = Ioi (sSup X) ∨
      ∃ a b : ℝ, a < b ∧ a ∈ X ∧ b ∈ X ∧ Ioo a b ⊆ Xᶜ ∧ G = Ioo a b := by
  obtain ⟨x, hx, rfl⟩ := isGapOf_iff.mp (mem_gapsOf_iff.mp hG)
  rcases lt_trichotomy x (sInf X) with hlt | heq | hgt
  · exact Or.inl <| by_contra fun hne ↦ (gapsOf_pairwiseDisjoint X hG
      (Iio_sInf_mem_gapsOf hX hXne) hne).notMem_of_mem_left (mem_connectedComponentIn hx) hlt
  · exact absurd (heq ▸ hX.sInf_mem hXne) hx
  · rcases lt_trichotomy x (sSup X) with hlt' | heq' | hgt'
    · right; right
      let L := X ∩ Iio x; let R := X ∩ Ioi x
      have hLne : L.Nonempty := ⟨sInf X, hX.sInf_mem hXne, hgt⟩
      have hRne : R.Nonempty := ⟨sSup X, hX.sSup_mem hXne, hlt'⟩
      have hLb : BddAbove L := ⟨x, fun _ hz ↦ hz.2.le⟩
      have hRb : BddBelow R := ⟨x, fun _ hz ↦ hz.2.le⟩
      have haX : sSup L ∈ X := hX.isClosed.closure_subset
        (closure_mono inter_subset_left (csSup_mem_closure hLne hLb))
      have hbX : sInf R ∈ X := hX.isClosed.closure_subset
        (closure_mono inter_subset_left (csInf_mem_closure hRne hRb))
      have hax : sSup L < x :=
        lt_of_le_of_ne (csSup_le hLne fun _ hz ↦ hz.2.le) fun h ↦ hx (h ▸ haX)
      have hxb : x < sInf R :=
        lt_of_le_of_ne (le_csInf hRne fun _ hz ↦ hz.2.le) fun h ↦ hx (h.symm ▸ hbX)
      have hsub : Ioo (sSup L) (sInf R) ⊆ Xᶜ := fun y hy hyX ↦ by
        rcases lt_trichotomy y x with hyx | rfl | hxy
        · exact hy.1.not_ge (le_csSup hLb ⟨hyX, hyx⟩)
        · exact hx hyX
        · exact hy.2.not_ge (csInf_le hRb ⟨hyX, hxy⟩)
      exact ⟨sSup L, sInf R, hax.trans hxb, haX, hbX, hsub, by_contra fun hne ↦
        (gapsOf_pairwiseDisjoint X hG (Ioo_mem_gapsOf (hax.trans hxb) haX hbX hsub)
          hne).notMem_of_mem_left (mem_connectedComponentIn hx) ⟨hax, hxb⟩⟩
    · exact absurd (heq' ▸ hX.sSup_mem hXne) hx
    · exact Or.inr <| Or.inl <| by_contra fun hne ↦ (gapsOf_pairwiseDisjoint X hG
        (Ioi_sSup_mem_gapsOf hX hXne) hne).notMem_of_mem_left (mem_connectedComponentIn hx) hgt'

/-- For nonempty compact $X \subseteq \mathbb{R}$, an $X$-gap is bounded above iff it is not
$(\sup X, +\infty)$. -/
lemma IsGapOf.bddAbove_iff_ne_Ioi {X G : Set ℝ} (hX : IsCompact X) (hXne : X.Nonempty)
    (hG : G ∈ gapsOf X) : BddAbove G ↔ G ≠ Ioi (sSup X) := by
  refine ⟨fun ⟨M, hM⟩ heq ↦ ?_, fun hne ↦ ?_⟩
  · subst heq; linarith [le_max_left M (sSup X),
      hM (show sSup X < max M (sSup X) + 1 by linarith [le_max_right M (sSup X)])]
  · rcases IsGapOf.eq_Iio_or_Ioi_or_Ioo hX hXne hG with rfl | rfl | ⟨_, _, _, _, _, _, rfl⟩
    exacts [bddAbove_Iio, absurd rfl hne, bddAbove_Ioo]

/-- For nonempty compact $X \subseteq \mathbb{R}$, an $X$-gap is bounded below iff it is not
$(-\infty, \inf X)$. -/
lemma IsGapOf.bddBelow_iff_ne_Iio {X G : Set ℝ} (hX : IsCompact X) (hXne : X.Nonempty)
    (hG : G ∈ gapsOf X) : BddBelow G ↔ G ≠ Iio (sInf X) := by
  refine ⟨fun ⟨m, hm⟩ heq ↦ ?_, fun hne ↦ ?_⟩
  · subst heq; linarith [min_le_left m (sInf X),
      hm (show min m (sInf X) - 1 < sInf X by linarith [min_le_right m (sInf X)])]
  · rcases IsGapOf.eq_Iio_or_Ioi_or_Ioo hX hXne hG with rfl | rfl | ⟨_, _, _, _, _, _, rfl⟩
    exacts [absurd rfl hne, bddBelow_Ioi, bddBelow_Ioo]

/-- Endpoint properties of a bounded-above $X$-gap for nonempty compact $X \subseteq \mathbb{R}$. -/
lemma IsGapOf.bddAbove_endpoints {X G : Set ℝ} (hX : IsCompact X) (hXne : X.Nonempty)
    (hG : G ∈ gapsOf X) (hbdd : BddAbove G) :
    sSup G ∈ X ∧ G ⊆ Iio (sSup G) ∧ ∃ c < sSup G, Ioo c (sSup G) ⊆ G := by
  have hne := (IsGapOf.bddAbove_iff_ne_Ioi hX hXne hG).mp hbdd
  rcases IsGapOf.eq_Iio_or_Ioi_or_Ioo hX hXne hG with rfl | rfl | ⟨a, b, hab, _, hbX, _, rfl⟩
  · rw [csSup_Iio]; exact ⟨hX.sInf_mem hXne, Subset.rfl, sInf X - 1, by linarith, fun _ hz ↦ hz.2⟩
  · exact absurd rfl hne
  · rw [csSup_Ioo hab]; exact ⟨hbX, Ioo_subset_Iio_self, a, hab, Subset.rfl⟩

/-- Endpoint properties of a bounded-below $X$-gap for nonempty compact $X \subseteq \mathbb{R}$. -/
lemma IsGapOf.bddBelow_endpoints {X G : Set ℝ} (hX : IsCompact X) (hXne : X.Nonempty)
    (hG : G ∈ gapsOf X) (hbdd : BddBelow G) :
    sInf G ∈ X ∧ G ⊆ Ioi (sInf G) ∧ ∃ d > sInf G, Ioo (sInf G) d ⊆ G := by
  have hne := (IsGapOf.bddBelow_iff_ne_Iio hX hXne hG).mp hbdd
  rcases IsGapOf.eq_Iio_or_Ioi_or_Ioo hX hXne hG with rfl | rfl | ⟨a, b, hab, haX, _, _, rfl⟩
  · exact absurd rfl hne
  · rw [csInf_Ioi]; exact ⟨hX.sSup_mem hXne, Subset.rfl, sSup X + 1, by linarith, fun _ hz ↦ hz.1⟩
  · rw [csInf_Ioo hab]; exact ⟨haX, Ioo_subset_Ioi_self, b, hab, Subset.rfl⟩

/-- For compact $X \subseteq \mathbb{R}$, every $X$-interval $I \in \mathcal{B}_X$ is a
nondegenerate closed interval $[a, b] \subseteq X$ with $a = \inf I < b = \sup I$. -/
theorem IsIntervalOf.eq_Icc {X I : Set ℝ} (hX : IsCompact X) (hI : I ∈ intervalsOf X) :
    sInf I < sSup I ∧ I = Icc (sInf I) (sSup I) := by
  have hI' := mem_intervalsOf_iff.mp hI
  have hIc := hI'.isCompact hX
  have hsub : I = Icc (sInf I) (sSup I) := Subset.antisymm
    (fun _ hz ↦ ⟨csInf_le hIc.bddBelow hz, le_csSup hIc.bddAbove hz⟩)
    (fun _ hz ↦ hI'.ordConnected.out (hIc.sInf_mem hI'.nonempty) (hIc.sSup_mem hI'.nonempty) hz)
  refine ⟨lt_of_le_of_ne (csInf_le hIc.bddBelow (hIc.sSup_mem hI'.nonempty)) fun heq ↦ ?_, hsub⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hI'.nontrivial
  have hu' : u ∈ Icc (sInf I) (sSup I) := hsub ▸ hu
  have hv' : v ∈ Icc (sInf I) (sSup I) := hsub ▸ hv
  exact huv (by linarith [hu'.1, hu'.2, hv'.1, hv'.2])

/-- An $X$-interval $I = [a, b]$ in compact $X \subseteq \mathbb{R}$ is maximal connected in $X$,
so $X^c$ meets $(a - \delta, a)$ and $(b, b + \delta)$ for every $\delta > 0$. -/
lemma IsIntervalOf.compl_inter_Ioo_endpoints {X I : Set ℝ} (hX : IsCompact X)
    (hI : I ∈ intervalsOf X) {δ : ℝ} (hδ : 0 < δ) :
    (Ioo (sInf I - δ) (sInf I) ∩ Xᶜ).Nonempty ∧ (Ioo (sSup I) (sSup I + δ) ∩ Xᶜ).Nonempty := by
  have hI' := mem_intervalsOf_iff.mp hI
  obtain ⟨⟨x, _, hIeq⟩, _⟩ := isIntervalOf_iff.mp hI'
  obtain ⟨hlt, hIcc⟩ := IsIntervalOf.eq_Icc hX hI
  have haI : sInf I ∈ I := hIcc.symm.subset (left_mem_Icc.mpr hlt.le)
  have hbI : sSup I ∈ I := hIcc.symm.subset (right_mem_Icc.mpr hlt.le)
  have haI' : sInf I ∈ connectedComponentIn X x := hIeq ▸ haI
  have hbI' : sSup I ∈ connectedComponentIn X x := hIeq ▸ hbI
  have ha_comp : connectedComponentIn X (sInf I) = I :=
    (connectedComponentIn_eq haI').symm.trans hIeq.symm
  have hb_comp : connectedComponentIn X (sSup I) = I :=
    (connectedComponentIn_eq hbI').symm.trans hIeq.symm
  refine ⟨by_contra fun hno ↦ ?_, by_contra fun hno ↦ ?_⟩
  · rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hno
    have hsub : Icc (sInf I - δ / 2) (sInf I) ⊆ X := fun z hz ↦ hz.2.lt_or_eq.elim
      (fun hzlt ↦ by_contra fun hzX ↦ hno z ⟨⟨by linarith [hz.1], hzlt⟩, hzX⟩)
      fun heq ↦ heq ▸ hI'.subset haI
    have hcomp : Icc (sInf I - δ / 2) (sInf I) ⊆ connectedComponentIn X (sInf I) :=
      isPreconnected_Icc.subset_connectedComponentIn (right_mem_Icc.mpr (by linarith)) hsub
    rw [ha_comp] at hcomp
    linarith [(hIcc.subset (hcomp (left_mem_Icc.mpr (by linarith)))).1]
  · rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hno
    have hsub : Icc (sSup I) (sSup I + δ / 2) ⊆ X := fun z hz ↦ hz.1.lt_or_eq.elim
      (fun hzgt ↦ by_contra fun hzX ↦ hno z ⟨⟨hzgt, by linarith [hz.2]⟩, hzX⟩)
      fun heq ↦ heq ▸ hI'.subset hbI
    have hcomp : Icc (sSup I) (sSup I + δ / 2) ⊆ connectedComponentIn X (sSup I) :=
      isPreconnected_Icc.subset_connectedComponentIn (left_mem_Icc.mpr (by linarith)) hsub
    rw [hb_comp] at hcomp
    linarith [(hIcc.subset (hcomp (right_mem_Icc.mpr (by linarith)))).2]

private lemma subEndPoints_preimage_interval {X I : Set ℝ} (hX : IsCompact X)
    (hI : I ∈ intervalsOf X) :
    subEndPoints (Subtype.val ⁻¹' I : Set ↥X) =
      {⟨sInf I, (mem_intervalsOf_iff.mp hI).subset
          (((mem_intervalsOf_iff.mp hI).isCompact hX).sInf_mem
            (mem_intervalsOf_iff.mp hI).nonempty)⟩,
        ⟨sSup I, (mem_intervalsOf_iff.mp hI).subset
          (((mem_intervalsOf_iff.mp hI).isCompact hX).sSup_mem
            (mem_intervalsOf_iff.mp hI).nonempty)⟩} := by
  have hI' := mem_intervalsOf_iff.mp hI
  obtain ⟨hab, hIcc⟩ := IsIntervalOf.eq_Icc hX hI
  let f : unitInterval → ↥X := fun t ↦
    ⟨((iccHomeomorphUnitInterval hab).symm t : ℝ),
      hI'.subset (hIcc.symm.subset ((iccHomeomorphUnitInterval hab).symm t).2)⟩
  have hf_emb : Topology.IsEmbedding f :=
    ((Continuous.subtype_mk (continuous_subtype_val.comp
      (iccHomeomorphUnitInterval hab).symm.continuous) _).isClosedEmbedding fun _ _ h ↦
      (iccHomeomorphUnitInterval hab).symm.injective
        (Subtype.ext (congrArg (Subtype.val : ↥X → ℝ) h))).isEmbedding
  have hf_rng : range f = (Subtype.val ⁻¹' I : Set ↥X) := by
    ext z; simp only [f, mem_range, mem_preimage]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ hIcc.symm.subset ((iccHomeomorphUnitInterval hab).symm t).2,
      fun hz ↦ ⟨iccHomeomorphUnitInterval hab ⟨z.1, hIcc.subset hz⟩, by ext; simp⟩⟩
  exact IsArcBetween.subEndPoints_eq ⟨f, hf_emb, hf_rng, by ext; simp [f], by ext; simp [f]⟩

/-- Endpoint characterization of `IsRealFreeEndpoint` on compact $X \subseteq \mathbb{R}$. -/
theorem IsIntervalOf.isRealFreeEndpoint_iff_sub_Ioo {X I : Set ℝ} (hX : IsCompact X)
    (hI : I ∈ intervalsOf X) (e : ℝ) :
    IsRealFreeEndpoint X I e ↔
      (e = sInf I ∧ ∃ c < e, Ioo c e ⊆ Xᶜ) ∨ (e = sSup I ∧ ∃ d > e, Ioo e d ⊆ Xᶜ) := by
  have hI' := mem_intervalsOf_iff.mp hI
  obtain ⟨hab, hIcc⟩ := IsIntervalOf.eq_Icc hX hI
  have haX : sInf I ∈ X := hI'.subset ((hI'.isCompact hX).sInf_mem hI'.nonempty)
  have hbX : sSup I ∈ X := hI'.subset ((hI'.isCompact hX).sSup_mem hI'.nonempty)
  constructor
  · intro he
    obtain ⟨_, _, _, hend, hint⟩ := isFreeEndpoint_iff.mp (isRealFreeEndpoint_iff.mp he).2
    rw [subEndPoints_preimage_interval hX hI] at hend
    simp only [mem_insert_iff, mem_singleton_iff] at hend
    obtain ⟨U, hUI, hUo, heU⟩ := mem_interior.mp hint
    obtain ⟨V, hVo, hUV⟩ := isOpen_induced_iff.mp hUo
    have heV : e ∈ V := by
      change (⟨e, he.1⟩ : ↥X) ∈ Subtype.val ⁻¹' V
      rw [hUV]; exact heU
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVo e heV
    have hVsub : Ioo (e - r) (e + r) ∩ X ⊆ I := fun y ⟨hy, hyX⟩ ↦ hUI <| by
      change (⟨y, hyX⟩ : ↥X) ∈ U
      rw [← hUV]
      exact hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    rcases hend with ha_eq | hb_eq
    · have heq : e = sInf I := congrArg Subtype.val ha_eq
      exact Or.inl ⟨heq, e - r, by linarith, fun y hy hyX ↦ by
        have h1 := (hIcc.subset (hVsub ⟨⟨hy.1, by linarith [hy.2]⟩, hyX⟩)).1
        exact (heq ▸ hy.2).not_ge h1⟩
    · have heq : e = sSup I := congrArg Subtype.val hb_eq
      exact Or.inr ⟨heq, e + r, by linarith, fun y hy hyX ↦ by
        have h2 := (hIcc.subset (hVsub ⟨⟨by linarith [hy.1], hy.2⟩, hyX⟩)).2
        exact (heq ▸ hy.1).not_ge h2⟩
  · intro hdisj
    have hcomp : ∃ x : ↥X, (Subtype.val ⁻¹' I : Set ↥X) = connectedComponent x := by
      obtain ⟨⟨x, hx, hIeq⟩, _⟩ := isIntervalOf_iff.mp hI'
      exact ⟨⟨x, hx⟩, by ext z; simp [hIeq, connectedComponentIn_eq_image hx]⟩
    have hnt : (Subtype.val ⁻¹' I : Set ↥X).Nontrivial :=
      ⟨⟨sInf I, haX⟩, hIcc.symm.subset (left_mem_Icc.mpr hab.le),
        ⟨sSup I, hbX⟩, hIcc.symm.subset (right_mem_Icc.mpr hab.le),
        fun h ↦ hab.ne (congrArg Subtype.val h)⟩
    have hstar := hasArcOpenComponents_of_isCompact_real hX
    rcases hdisj with ⟨rfl, c, hc, hsub⟩ | ⟨rfl, d, hd, hsub⟩
    · exact isRealFreeEndpoint_iff.mpr ⟨haX, isFreeEndpoint_iff.mpr
        ⟨hstar, hcomp, hnt, subEndPoints_preimage_interval hX hI ▸ Or.inl rfl,
          mem_interior.mpr ⟨Subtype.val ⁻¹' Ioo c (sSup I), fun z hz ↦ hIcc.symm.subset
            ⟨by_contra fun hlt ↦ hsub ⟨hz.1, not_le.mp hlt⟩ z.2, hz.2.le⟩,
            isOpen_Ioo.preimage continuous_subtype_val, hc, hab⟩⟩⟩
    · exact isRealFreeEndpoint_iff.mpr ⟨hbX, isFreeEndpoint_iff.mpr
        ⟨hstar, hcomp, hnt, subEndPoints_preimage_interval hX hI ▸ Or.inr rfl,
          mem_interior.mpr ⟨Subtype.val ⁻¹' Ioo (sInf I) d, fun z hz ↦ hIcc.symm.subset
            ⟨hz.1.le, by_contra fun hlt ↦ hsub ⟨not_le.mp hlt, hz.2⟩ z.2⟩,
            isOpen_Ioo.preimage continuous_subtype_val, hab, hd⟩⟩⟩

/-- For an $X$-interval $I \in \mathcal{B}_X$ of compact $X \subseteq \mathbb{R}$, $\inf I$ is
free in $X$ iff there is a bounded-above $X$-gap $G$ with $\sup G = \inf I$. -/
theorem IsIntervalOf.isRealFreeEndpoint_sInf_iff {X I : Set ℝ} (hX : IsCompact X)
    (hI : I ∈ intervalsOf X) :
    IsRealFreeEndpoint X I (sInf I) ↔ ∃ G ∈ gapsOf X, BddAbove G ∧ sSup G = sInf I := by
  have hI' := mem_intervalsOf_iff.mp hI
  obtain ⟨hab, _⟩ := IsIntervalOf.eq_Icc hX hI
  have haX : sInf I ∈ X := hI'.subset ((hI'.isCompact hX).sInf_mem hI'.nonempty)
  have hXne : X.Nonempty := ⟨sInf I, haX⟩
  rw [IsIntervalOf.isRealFreeEndpoint_iff_sub_Ioo hX hI]
  constructor
  · rintro (⟨_, c, hc, hsub⟩ | ⟨heq, _⟩)
    · have hm : (c + sInf I) / 2 ∈ Ioo c (sInf I) := ⟨by linarith, by linarith⟩
      let G := connectedComponentIn Xᶜ ((c + sInf I) / 2)
      have hG : G ∈ gapsOf X := mem_gapsOf_iff.mpr (isGapOf_iff.mpr ⟨_, hsub hm, rfl⟩)
      have hG_bdd : BddAbove G := (IsGapOf.bddAbove_iff_ne_Ioi hX hXne hG).mpr fun heq ↦ by
        have hmemG : (c + sInf I) / 2 ∈ G := mem_connectedComponentIn (hsub hm)
        rw [heq] at hmemG
        exact ((show sSup X < (c + sInf I) / 2 from hmemG).trans hm.2).not_ge
          (le_csSup hX.bddAbove haX)
      have hG_sub : G ⊆ Iio (sInf I) := fun _ hy ↦ by_contra fun hny ↦
        connectedComponentIn_subset Xᶜ _ (isPreconnected_connectedComponentIn.ordConnected.out
          (mem_connectedComponentIn (hsub hm)) hy ⟨hm.2.le, not_lt.mp hny⟩) haX
      refine ⟨G, hG, hG_bdd, le_antisymm
        (csSup_le (IsGapOf.nonempty (mem_gapsOf_iff.mp hG)) fun _ hy ↦ (hG_sub hy).le) ?_⟩
      rw [← csSup_Ioo hc]
      exact csSup_le_csSup hG_bdd (nonempty_Ioo.mpr hc)
        (isPreconnected_Ioo.subset_connectedComponentIn hm hsub)
    · exact absurd heq hab.ne
  · rintro ⟨G, hG, hG_bdd, hsup⟩
    obtain ⟨_, _, c, hc, hsub⟩ := IsGapOf.bddAbove_endpoints hX hXne hG hG_bdd
    exact Or.inl ⟨rfl, c, hsup ▸ hc, (hsup ▸ hsub).trans (mem_gapsOf_iff.mp hG).subset_compl⟩

/-- For an $X$-interval $I \in \mathcal{B}_X$ of compact $X \subseteq \mathbb{R}$, $\sup I$ is
free in $X$ iff there is a bounded-below $X$-gap $G$ with $\inf G = \sup I$. -/
theorem IsIntervalOf.isRealFreeEndpoint_sSup_iff {X I : Set ℝ} (hX : IsCompact X)
    (hI : I ∈ intervalsOf X) :
    IsRealFreeEndpoint X I (sSup I) ↔ ∃ G ∈ gapsOf X, BddBelow G ∧ sInf G = sSup I := by
  have hI' := mem_intervalsOf_iff.mp hI
  obtain ⟨hab, _⟩ := IsIntervalOf.eq_Icc hX hI
  have hbX : sSup I ∈ X := hI'.subset ((hI'.isCompact hX).sSup_mem hI'.nonempty)
  have hXne : X.Nonempty := ⟨sSup I, hbX⟩
  rw [IsIntervalOf.isRealFreeEndpoint_iff_sub_Ioo hX hI]
  constructor
  · rintro (⟨heq, _⟩ | ⟨_, d, hd, hsub⟩)
    · exact absurd heq.symm hab.ne
    · have hm : (sSup I + d) / 2 ∈ Ioo (sSup I) d := ⟨by linarith, by linarith⟩
      let G := connectedComponentIn Xᶜ ((sSup I + d) / 2)
      have hG : G ∈ gapsOf X := mem_gapsOf_iff.mpr (isGapOf_iff.mpr ⟨_, hsub hm, rfl⟩)
      have hG_bdd : BddBelow G := (IsGapOf.bddBelow_iff_ne_Iio hX hXne hG).mpr fun heq ↦ by
        have hmemG : (sSup I + d) / 2 ∈ G := mem_connectedComponentIn (hsub hm)
        rw [heq] at hmemG
        exact (hm.1.trans (show (sSup I + d) / 2 < sInf X from hmemG)).not_ge
          (csInf_le hX.bddBelow hbX)
      have hG_sub : G ⊆ Ioi (sSup I) := fun _ hy ↦ by_contra fun hny ↦
        connectedComponentIn_subset Xᶜ _ (isPreconnected_connectedComponentIn.ordConnected.out
          hy (mem_connectedComponentIn (hsub hm)) ⟨not_lt.mp hny, hm.1.le⟩) hbX
      refine ⟨G, hG, hG_bdd, le_antisymm ?_
        (le_csInf (IsGapOf.nonempty (mem_gapsOf_iff.mp hG)) fun _ hy ↦ (hG_sub hy).le)⟩
      rw [← csInf_Ioo hd]
      exact csInf_le_csInf hG_bdd (nonempty_Ioo.mpr hd)
        (isPreconnected_Ioo.subset_connectedComponentIn hm hsub)
  · rintro ⟨G, hG, hG_bdd, hinf⟩
    obtain ⟨_, _, d, hd, hsub⟩ := IsGapOf.bddBelow_endpoints hX hXne hG hG_bdd
    exact Or.inr ⟨rfl, d, hinf ▸ hd, (hinf ▸ hsub).trans (mem_gapsOf_iff.mp hG).subset_compl⟩

/-- For any subset $X \subseteq \mathbb{R}$, $\bigcup (\mathcal{A}_X \cup \mathcal{B}_X)$ is
dense in $\mathbb{R}$. -/
theorem dense_sUnion_gapsOf_union_intervalsOf (X : Set ℝ) :
    Dense (⋃₀ (gapsOf X ∪ intervalsOf X)) := by
  rw [dense_iff_inter_open]; intro U hU ⟨x, hxU⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  by_cases hsub : Metric.ball x r ⊆ X
  · have hxX : x ∈ X := hsub (Metric.mem_ball_self hr)
    have hball_sub := isPreconnected_Ioo.subset_connectedComponentIn
      (show x ∈ Ioo (x - r) (x + r) from ⟨by linarith, by linarith⟩) (Real.ball_eq_Ioo x r ▸ hsub)
    refine ⟨x, hxU, mem_sUnion.mpr ⟨connectedComponentIn X x, Or.inr (mem_intervalsOf_iff.mpr
      (isIntervalOf_iff.mpr ⟨⟨x, hxX, rfl⟩, ⟨x, mem_connectedComponentIn hxX, x + r / 2,
        hball_sub ⟨by linarith, by linarith⟩, by linarith⟩⟩)), mem_connectedComponentIn hxX⟩⟩
  · obtain ⟨y, hyball, hyX⟩ := not_subset.mp hsub
    exact ⟨y, hball hyball, mem_sUnion.mpr ⟨connectedComponentIn Xᶜ y,
      Or.inl (mem_gapsOf_iff.mpr (isGapOf_iff.mpr ⟨y, hyX, rfl⟩)), mem_connectedComponentIn hyX⟩⟩

/-- Element of the ordered partition $\mathcal{A}_X \cup \mathcal{B}_X$ of $X \subseteq \mathbb{R}$.
-/
@[ext]
structure GapInterval (X : Set ℝ) where
  /-- The underlying subset of $\mathbb{R}$ ($X$-gap or $X$-interval). -/
  val : Set ℝ
  /-- Proof that `val` belongs to `gapsOf X ∪ intervalsOf X`. -/
  mem : val ∈ gapsOf X ∪ intervalsOf X

namespace GapInterval

lemma val_injective {X : Set ℝ} : Injective (GapInterval.val : GapInterval X → Set ℝ) :=
  fun _ _ h ↦ GapInterval.ext h

/-- The subset of `GapInterval X` consisting of $X$-gaps ($\mathcal{A}_X$). -/
def gaps (X : Set ℝ) : Set (GapInterval X) := {I : GapInterval X | I.val ∈ gapsOf X}

lemma gaps_def (X : Set ℝ) : gaps X = {I : GapInterval X | I.val ∈ gapsOf X} := rfl

@[simp, grind =] lemma mem_gaps_iff {X : Set ℝ} {I : GapInterval X} :
    I ∈ gaps X ↔ I.val ∈ gapsOf X := Iff.rfl

/-- The subset of `GapInterval X` consisting of $X$-intervals ($\mathcal{B}_X$). -/
def intervals (X : Set ℝ) : Set (GapInterval X) := {I : GapInterval X | I.val ∈ intervalsOf X}

lemma intervals_def (X : Set ℝ) :
    intervals X = {I : GapInterval X | I.val ∈ intervalsOf X} := rfl

@[simp, grind =] lemma mem_intervals_iff {X : Set ℝ} {I : GapInterval X} :
    I ∈ intervals X ↔ I.val ∈ intervalsOf X := Iff.rfl

lemma gaps_union_intervals (X : Set ℝ) : gaps X ∪ intervals X = Set.univ :=
  eq_univ_of_forall fun I ↦ I.mem

lemma disjoint_gaps_intervals (X : Set ℝ) : Disjoint (gaps X) (intervals X) :=
  disjoint_left.mpr fun _ hG hI ↦ (disjoint_gapsOf_intervalsOf X).notMem_of_mem_left hG hI

lemma val_nonempty {X : Set ℝ} (I : GapInterval X) : I.val.Nonempty :=
  I.mem.elim (fun h ↦ (mem_gapsOf_iff.mp h).nonempty) fun h ↦ (mem_intervalsOf_iff.mp h).nonempty

lemma val_ordConnected {X : Set ℝ} (I : GapInterval X) : I.val.OrdConnected :=
  I.mem.elim (fun h ↦ (mem_gapsOf_iff.mp h).ordConnected)
    fun h ↦ (mem_intervalsOf_iff.mp h).ordConnected

lemma disjoint_val_of_ne {X : Set ℝ} {I J : GapInterval X} (hne : I ≠ J) :
    Disjoint I.val J.val := by
  have hval : I.val ≠ J.val := fun h ↦ hne (GapInterval.ext h)
  rcases I.mem with hI | hI <;> rcases J.mem with hJ | hJ
  · exact gapsOf_pairwiseDisjoint X hI hJ hval
  · exact disjoint_left.mpr fun _ hxI hxJ ↦
      (mem_gapsOf_iff.mp hI).subset_compl hxI ((mem_intervalsOf_iff.mp hJ).subset hxJ)
  · exact disjoint_left.mpr fun _ hxI hxJ ↦
      (mem_gapsOf_iff.mp hJ).subset_compl hxJ ((mem_intervalsOf_iff.mp hI).subset hxI)
  · exact intervalsOf_pairwiseDisjoint X hI hJ hval

/-- Canonical linear order on `GapInterval X` where $I < J \iff I <_s J$. -/
noncomputable instance instLinearOrder (X : Set ℝ) : LinearOrder (GapInterval X) where
  le I J := I = J ∨ Set.LtSet I.val J.val
  lt I J := Set.LtSet I.val J.val
  le_refl _ := Or.inl rfl
  le_trans _ J _ hIJ hJK := hIJ.elim (fun h ↦ h ▸ hJK)
    fun h1 ↦ hJK.elim (fun h ↦ Or.inr (h ▸ h1)) fun h2 ↦ Or.inr (h1.trans h2 (val_nonempty J))
  lt_iff_le_not_ge I J := ⟨fun hIJ ↦ ⟨Or.inr hIJ, fun hJI ↦ hJI.elim
    (fun h ↦ Set.LtSet.irrefl (val_nonempty _) (h ▸ hIJ))
    (hIJ.asymm (val_nonempty I) (val_nonempty J))⟩,
    fun ⟨hIJ, hJI⟩ ↦ hIJ.resolve_left fun h ↦ hJI (Or.inl h.symm)⟩
  le_antisymm I J hIJ hJI := hIJ.elim id fun h1 ↦ hJI.elim Eq.symm
    fun h2 ↦ absurd h2 (h1.asymm (val_nonempty I) (val_nonempty J))
  le_total I J := (eq_or_ne I J).elim (fun heq ↦ Or.inl (Or.inl heq)) fun hne ↦
    ((val_ordConnected I).ltSet_or_ltSet_of_disjoint (val_ordConnected J)
      (disjoint_val_of_ne hne)).imp Or.inr Or.inr
  toDecidableLE := Classical.decRel _
  toDecidableEq := Classical.decEq _
  toDecidableLT := Classical.decRel _

@[simp, grind =] lemma lt_iff {X : Set ℝ} {I J : GapInterval X} : I < J ↔ Set.LtSet I.val J.val :=
  Iff.rfl

@[simp, grind =] lemma le_iff {X : Set ℝ} {I J : GapInterval X} :
    I ≤ J ↔ I = J ∨ Set.LtSet I.val J.val := Iff.rfl

/-- For closed $X \subseteq \mathbb{R}$, `GapInterval X` is countable. -/
theorem countable {X : Set ℝ} (hX : IsClosed X) : Countable (GapInterval X) :=
  have _ := ((countable_gapsOf hX).union (countable_intervalsOf X)).to_subtype
  Injective.countable (f := fun I : GapInterval X ↦ (⟨I.val, I.mem⟩ : ↥(gapsOf X ∪ intervalsOf X)))
    fun _ _ h ↦ GapInterval.ext (congrArg Subtype.val h)

/-- Left-unbounded gap $(-\infty, \inf X)$ of nonempty compact $X \subseteq \mathbb{R}$. -/
noncomputable def botGap {X : Set ℝ} (hX : IsCompact X) (hXne : X.Nonempty) : GapInterval X :=
  ⟨Iio (sInf X), Or.inl (Iio_sInf_mem_gapsOf hX hXne)⟩

/-- Right-unbounded gap $(\sup X, +\infty)$ of nonempty compact $X \subseteq \mathbb{R}$. -/
noncomputable def topGap {X : Set ℝ} (hX : IsCompact X) (hXne : X.Nonempty) : GapInterval X :=
  ⟨Ioi (sSup X), Or.inl (Ioi_sSup_mem_gapsOf hX hXne)⟩

@[simp] lemma val_botGap {X : Set ℝ} (hX : IsCompact X) (hXne : X.Nonempty) :
    (botGap hX hXne).val = Iio (sInf X) := rfl

@[simp] lemma val_topGap {X : Set ℝ} (hX : IsCompact X) (hXne : X.Nonempty) :
    (topGap hX hXne).val = Ioi (sSup X) := rfl

lemma botGap_mem_gaps {X : Set ℝ} (hX : IsCompact X) (hXne : X.Nonempty) :
    botGap hX hXne ∈ gaps X := Iio_sInf_mem_gapsOf hX hXne

lemma topGap_mem_gaps {X : Set ℝ} (hX : IsCompact X) (hXne : X.Nonempty) :
    topGap hX hXne ∈ gaps X := Ioi_sSup_mem_gapsOf hX hXne

/-- `botGap hX hXne` is the least element of `GapInterval X`. -/
theorem isLeast_botGap {X : Set ℝ} (hX : IsCompact X) (hXne : X.Nonempty) :
    IsLeast (Set.univ : Set (GapInterval X)) (botGap hX hXne) :=
  ⟨mem_univ _, fun I _ ↦ if heq : I = botGap hX hXne then heq.symm.le else Or.inr fun _ hx _ hy ↦
    (show _ < sInf X from hx).trans_le <| I.mem.elim (fun hG ↦ by
      rcases IsGapOf.eq_Iio_or_Ioi_or_Ioo hX hXne hG with he0 | he0 | ⟨_, _, _, haX, _, _, he0⟩
      · exact absurd (GapInterval.ext he0) heq
      · rw [he0] at hy; exact (csInf_le hX.bddBelow (hX.sSup_mem hXne)).trans hy.le
      · rw [he0] at hy; exact (csInf_le hX.bddBelow haX).trans hy.1.le)
      fun hI ↦ csInf_le hX.bddBelow ((mem_intervalsOf_iff.mp hI).subset hy)⟩

/-- `topGap hX hXne` is the greatest element of `GapInterval X`. -/
theorem isGreatest_topGap {X : Set ℝ} (hX : IsCompact X) (hXne : X.Nonempty) :
    IsGreatest (Set.univ : Set (GapInterval X)) (topGap hX hXne) :=
  ⟨mem_univ _, fun I _ ↦ if heq : I = topGap hX hXne then heq.le else Or.inr fun _ hx _ hy ↦
    lt_of_le_of_lt (I.mem.elim (fun hG ↦ by
      rcases IsGapOf.eq_Iio_or_Ioi_or_Ioo hX hXne hG with he0 | he0 | ⟨_, _, _, _, hbX, _, he0⟩
      · rw [he0] at hx; exact hx.le.trans (le_csSup hX.bddAbove (hX.sInf_mem hXne))
      · exact absurd (GapInterval.ext he0) heq
      · rw [he0] at hx; exact hx.2.le.trans (le_csSup hX.bddAbove hbX))
      fun hI ↦ le_csSup hX.bddAbove ((mem_intervalsOf_iff.mp hI).subset hx))
      (show sSup X < _ from hy)⟩

/-- For nonempty compact $X \subseteq \mathbb{R}$, `botGap < topGap`. -/
theorem botGap_lt_topGap {X : Set ℝ} (hX : IsCompact X) (hXne : X.Nonempty) :
    botGap hX hXne < topGap hX hXne := lt_iff.mpr fun _ hx _ hy ↦
  (show _ < sInf X from hx).trans_le ((csInf_le hX.bddBelow (hX.sSup_mem hXne)).trans hy.le)

lemma nontrivial_of_isCompact_nonempty {X : Set ℝ} (hX : IsCompact X) (hXne : X.Nonempty) :
    Nontrivial (GapInterval X) := ⟨⟨botGap hX hXne, topGap hX hXne, (botGap_lt_topGap hX hXne).ne⟩⟩

lemma nontrivial_gaps_of_isCompact_nonempty {X : Set ℝ} (hX : IsCompact X) (hXne : X.Nonempty) :
    Nontrivial ↥(gaps X) :=
  ⟨⟨⟨botGap hX hXne, botGap_mem_gaps hX hXne⟩, ⟨topGap hX hXne, topGap_mem_gaps hX hXne⟩,
    fun h ↦ (botGap_lt_topGap hX hXne).ne (congrArg Subtype.val h)⟩⟩

lemma bddAbove_val_iff_ne_topGap {X : Set ℝ} (hX : IsCompact X) (hXne : X.Nonempty)
    (I : GapInterval X) : BddAbove I.val ↔ I ≠ topGap hX hXne :=
  I.mem.elim (fun hG ↦ by
    rw [IsGapOf.bddAbove_iff_ne_Ioi hX hXne hG]
    exact ⟨fun h heq ↦ h (congrArg GapInterval.val heq), fun h heq ↦ h (GapInterval.ext heq)⟩)
    fun hI ↦ ⟨fun _ heq ↦ (disjoint_gapsOf_intervalsOf X).notMem_of_mem_left
      (Ioi_sSup_mem_gapsOf hX hXne) (val_topGap hX hXne ▸ heq ▸ hI),
      fun _ ↦ ((mem_intervalsOf_iff.mp hI).isCompact hX).bddAbove⟩

lemma bddBelow_val_iff_ne_botGap {X : Set ℝ} (hX : IsCompact X) (hXne : X.Nonempty)
    (I : GapInterval X) : BddBelow I.val ↔ I ≠ botGap hX hXne :=
  I.mem.elim (fun hG ↦ by
    rw [IsGapOf.bddBelow_iff_ne_Iio hX hXne hG]
    exact ⟨fun h heq ↦ h (congrArg GapInterval.val heq), fun h heq ↦ h (GapInterval.ext heq)⟩)
    fun hI ↦ ⟨fun _ heq ↦ (disjoint_gapsOf_intervalsOf X).notMem_of_mem_left
      (Iio_sInf_mem_gapsOf hX hXne) (val_botGap hX hXne ▸ heq ▸ hI),
      fun _ ↦ ((mem_intervalsOf_iff.mp hI).isCompact hX).bddBelow⟩

end GapInterval

end GapIntervalStructure

/-! ### Proposition 10 (`\label{p1}`): order-isomorphism characterization of `GapInterval` -/

section Proposition10

private noncomputable def extendDenseRealFun {D₁ D₂ : Set ℝ} (e : ↥D₁ ≃o ↥D₂) (x : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ u : ↥D₁, u.1 ≤ x ∧ (e u).1 = y}

private lemma dense_exists_btwn {D : Set ℝ} (hD : Dense D) {a b : ℝ} (hab : a < b) :
    ∃ u ∈ D, a < u ∧ u < b :=
  let ⟨u, huI, huD⟩ := hD.inter_open_nonempty (Ioo a b) isOpen_Ioo (nonempty_Ioo.mpr hab)
  ⟨u, huD, huI.1, huI.2⟩

private lemma extendDenseRealFun_bddAbove {D₁ D₂ : Set ℝ} (hD₁ : Dense D₁)
    (e : ↥D₁ ≃o ↥D₂) (x : ℝ) : BddAbove {y : ℝ | ∃ u : ↥D₁, u.1 ≤ x ∧ (e u).1 = y} :=
  let ⟨v, hv, hxv⟩ := dense_exists_btwn hD₁ (show x < x + 1 by linarith)
  ⟨(e ⟨v, hv⟩).1, by rintro _ ⟨u, hux, rfl⟩; exact e.monotone (hux.trans hxv.1.le)⟩

private lemma extendDenseRealFun_nonempty {D₁ D₂ : Set ℝ} (hD₁ : Dense D₁)
    (e : ↥D₁ ≃o ↥D₂) (x : ℝ) : {y : ℝ | ∃ u : ↥D₁, u.1 ≤ x ∧ (e u).1 = y}.Nonempty :=
  let ⟨u, hu, _, hux⟩ := dense_exists_btwn hD₁ (show x - 1 < x by linarith)
  ⟨(e ⟨u, hu⟩).1, ⟨u, hu⟩, hux.le, rfl⟩

private lemma extendDenseRealFun_coe {D₁ D₂ : Set ℝ} (hD₁ : Dense D₁) (e : ↥D₁ ≃o ↥D₂)
    (u : ↥D₁) : extendDenseRealFun e u.1 = (e u).1 :=
  le_antisymm (csSup_le (extendDenseRealFun_nonempty hD₁ e u.1)
    (by rintro _ ⟨w, hwu, rfl⟩; exact e.monotone hwu))
    (le_csSup (extendDenseRealFun_bddAbove hD₁ e u.1) ⟨u, le_rfl, rfl⟩)

private lemma strictMono_extendDenseRealFun {D₁ D₂ : Set ℝ} (hD₁ : Dense D₁)
    (e : ↥D₁ ≃o ↥D₂) : StrictMono (extendDenseRealFun e) := fun x₁ x₂ hx ↦ by
  obtain ⟨u₁, hu₁, hx₁u₁, hu₁m⟩ := dense_exists_btwn hD₁ (show x₁ < (x₁ + x₂) / 2 by linarith)
  obtain ⟨u₂, hu₂, hmu₂, hu₂x₂⟩ := dense_exists_btwn hD₁ (show (x₁ + x₂) / 2 < x₂ by linarith)
  have hle₁ : extendDenseRealFun e x₁ ≤ (e ⟨u₁, hu₁⟩).1 :=
    csSup_le (extendDenseRealFun_nonempty hD₁ e x₁)
      (by rintro _ ⟨w, hwx₁, rfl⟩; exact e.monotone (hwx₁.trans hx₁u₁.le))
  exact hle₁.trans_lt ((Subtype.coe_lt_coe.mpr
    (e.strictMono (Subtype.mk_lt_mk.mpr (hu₁m.trans hmu₂)))).trans_le
      (le_csSup (extendDenseRealFun_bddAbove hD₁ e x₂) ⟨⟨u₂, hu₂⟩, hu₂x₂.le, rfl⟩))

private lemma extendDenseRealFun_symm_apply {D₁ D₂ : Set ℝ} (hD₁ : Dense D₁) (hD₂ : Dense D₂)
    (e : ↥D₁ ≃o ↥D₂) (x : ℝ) : extendDenseRealFun e.symm (extendDenseRealFun e x) = x := by
  have hle : ∀ u : ↥D₁, u.1 ≤ extendDenseRealFun e.symm (extendDenseRealFun e x) ↔ u.1 ≤ x :=
    fun u ↦ by
      have h1 : (e u).1 ≤ extendDenseRealFun e x ↔
          (e.symm (e u)).1 ≤ extendDenseRealFun e.symm (extendDenseRealFun e x) :=
        ⟨fun h ↦ le_csSup (extendDenseRealFun_bddAbove hD₂ e.symm _) ⟨e u, h, rfl⟩,
          fun h ↦ by_contra fun hn ↦ h.not_gt <| (extendDenseRealFun_coe hD₂ e.symm (e u)) ▸
            strictMono_extendDenseRealFun hD₂ e.symm (not_le.mp hn)⟩
      have h2 : u.1 ≤ x ↔ (e u).1 ≤ extendDenseRealFun e x :=
        ⟨fun h ↦ le_csSup (extendDenseRealFun_bddAbove hD₁ e x) ⟨u, h, rfl⟩,
          fun h ↦ by_contra fun hn ↦ h.not_gt <| (extendDenseRealFun_coe hD₁ e u) ▸
            strictMono_extendDenseRealFun hD₁ e (not_le.mp hn)⟩
      rw [e.symm_apply_apply] at h1; exact h1.symm.trans h2.symm
  by_contra hne; rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨u, hu, h1, h2⟩ := dense_exists_btwn hD₁ h; exact h1.not_ge ((hle ⟨u, hu⟩).mpr h2.le)
  · obtain ⟨u, hu, h1, h2⟩ := dense_exists_btwn hD₁ h; exact h1.not_ge ((hle ⟨u, hu⟩).mp h2.le)

private noncomputable def extendOrderIsoDenseReal {D₁ D₂ : Set ℝ} (hD₁ : Dense D₁) (hD₂ : Dense D₂)
    (e : ↥D₁ ≃o ↥D₂) : {f : ℝ ≃ₜ ℝ // StrictMono f ∧ ∀ u : ↥D₁, f u.1 = (e u).1} :=
  let fOrd : ℝ ≃o ℝ :=
    { toFun := extendDenseRealFun e, invFun := extendDenseRealFun e.symm
      left_inv := extendDenseRealFun_symm_apply hD₁ hD₂ e
      right_inv := extendDenseRealFun_symm_apply hD₂ hD₁ e.symm
      map_rel_iff' := (strictMono_extendDenseRealFun hD₁ e).le_iff_le }
  ⟨fOrd.toHomeomorph, fOrd.strictMono, extendDenseRealFun_coe hD₁ e⟩

private noncomputable def orderIsoSubtype {S T : Set ℝ} (e : ℝ ≃o ℝ)
    (h1 : ∀ x ∈ S, e x ∈ T) (h2 : ∀ y ∈ T, e.symm y ∈ S) : ↥S ≃o ↥T where
  toFun x := ⟨e x.1, h1 x.1 x.2⟩; invFun y := ⟨e.symm y.1, h2 y.1 y.2⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)
  map_rel_iff' := e.map_rel_iff'

private noncomputable def affineRealOrderIso {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ℝ ≃o ℝ where
  toFun x := c + (x - a) / (b - a) * (d - c); invFun y := a + (y - c) / (d - c) * (b - a)
  left_inv _ := by have := (sub_pos.mpr hab).ne'; have := (sub_pos.mpr hcd).ne'; field_simp; ring
  right_inv _ := by have := (sub_pos.mpr hab).ne'; have := (sub_pos.mpr hcd).ne'; field_simp; ring
  map_rel_iff' := fun {x₁ x₂} ↦ by
    change c + (x₁ - a) / (b - a) * (d - c) ≤ c + (x₂ - a) / (b - a) * (d - c) ↔ x₁ ≤ x₂
    rw [add_le_add_iff_left, mul_le_mul_iff_left₀ (sub_pos.mpr hcd),
      div_le_div_iff_of_pos_right (sub_pos.mpr hab), sub_le_sub_iff_right]

private lemma affineRealOrderIso_endpoints {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    affineRealOrderIso hab hcd a = c ∧ affineRealOrderIso hab hcd b = d :=
  ⟨by simp [affineRealOrderIso],
    by change c + (b - a) / (b - a) * (d - c) = d
       rw [div_self (sub_pos.mpr hab).ne', one_mul, add_sub_cancel]⟩

private noncomputable def orderIsoSetCast {S T : Set ℝ} (h : S = T) : ↥S ≃o ↥T where
  toFun x := ⟨x.1, h ▸ x.2⟩; invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

private noncomputable def shiftOrderIso (r : ℝ) : ℝ ≃o ℝ where
  toFun x := x + r; invFun y := y - r
  left_inv _ := add_sub_cancel_right _ _; right_inv _ := sub_add_cancel _ _
  map_rel_iff' := add_le_add_iff_right r

private noncomputable def affineIooOrderIso {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ↥(Ioo a b) ≃o ↥(Ioo c d) :=
  let e := affineRealOrderIso hab hcd
  have h := affineRealOrderIso_endpoints hab hcd
  orderIsoSubtype e (fun _ hx ↦ ⟨h.1 ▸ e.strictMono hx.1, h.2 ▸ e.strictMono hx.2⟩)
    (fun _ hy ↦ ⟨e.symm_apply_apply a ▸ e.symm.strictMono (h.1 ▸ hy.1),
      e.symm_apply_apply b ▸ e.symm.strictMono (h.2 ▸ hy.2)⟩)

private noncomputable def affineIccOrderIso {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ↥(Icc a b) ≃o ↥(Icc c d) :=
  let e := affineRealOrderIso hab hcd
  have h := affineRealOrderIso_endpoints hab hcd
  orderIsoSubtype e (fun _ hx ↦ ⟨h.1 ▸ e.monotone hx.1, h.2 ▸ e.monotone hx.2⟩)
    (fun _ hy ↦ ⟨e.symm_apply_apply a ▸ e.symm.monotone (h.1 ▸ hy.1),
      e.symm_apply_apply b ▸ e.symm.monotone (h.2 ▸ hy.2)⟩)

private lemma homeomorph_image_connectedComponentIn (f : ℝ ≃ₜ ℝ) (S : Set ℝ) (x : ℝ) :
    f '' connectedComponentIn S x = connectedComponentIn (f '' S) (f x) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    have hxS := connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩
    exact ((isPreconnected_connectedComponentIn (F := S) (x := x)).image f
      f.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem f (mem_connectedComponentIn hxS))
      (image_mono (connectedComponentIn_subset S x)) (mem_image_of_mem f hy)
  · intro z hz
    have hfx := connectedComponentIn_nonempty_iff.mp ⟨z, hz⟩
    have hmem := ((isPreconnected_connectedComponentIn (F := f '' S) (x := f x)).image f.symm
      f.symm.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem f.symm (mem_connectedComponentIn hfx))
      (fun _ ⟨w, hw, hwf⟩ ↦ by
        obtain ⟨u, hu, huw⟩ := connectedComponentIn_subset (f '' S) (f x) hw
        exact hwf ▸ (f.symm_apply_eq.mpr huw.symm) ▸ hu)
      (mem_image_of_mem f.symm hz)
    exact ⟨f.symm z, f.symm_apply_apply x ▸ hmem, f.apply_symm_apply z⟩

private lemma image_gapsOf_of_homeomorph {f : ℝ ≃ₜ ℝ} {X Y : Set ℝ} (hXY : f '' X = Y)
    {G : Set ℝ} : f '' G ∈ gapsOf Y ↔ G ∈ gapsOf X := by
  have hcompl : f '' Xᶜ = Yᶜ := by
    rw [f.image_eq_preimage_symm, preimage_compl, ← f.image_eq_preimage_symm, hXY]
  refine ⟨fun hG ↦ ?_, fun hG ↦ ?_⟩
  · obtain ⟨y, hyc, hyG⟩ := isGapOf_iff.mp (mem_gapsOf_iff.mp hG)
    obtain ⟨x, hxc, rfl⟩ := hcompl.symm.subset hyc
    exact mem_gapsOf_iff.mpr (isGapOf_iff.mpr ⟨x, hxc,
      (f.injective.image_injective (by rw [homeomorph_image_connectedComponentIn, hcompl,
        ← hyG])).symm⟩)
  · obtain ⟨x, hxc, rfl⟩ := isGapOf_iff.mp (mem_gapsOf_iff.mp hG)
    rw [homeomorph_image_connectedComponentIn, hcompl]
    exact mem_gapsOf_iff.mpr (isGapOf_iff.mpr ⟨f x, hcompl ▸ mem_image_of_mem f hxc, rfl⟩)

private lemma image_intervalsOf_of_homeomorph {f : ℝ ≃ₜ ℝ} {X Y : Set ℝ} (hXY : f '' X = Y)
    {I : Set ℝ} : f '' I ∈ intervalsOf Y ↔ I ∈ intervalsOf X := by
  refine ⟨fun hI ↦ ?_, fun hI ↦ ?_⟩
  · obtain ⟨⟨y, hy, hyI⟩, _, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, huv⟩ :=
      isIntervalOf_iff.mp (mem_intervalsOf_iff.mp hI)
    obtain ⟨x, hx, rfl⟩ := hXY.symm.subset hy
    exact mem_intervalsOf_iff.mpr (isIntervalOf_iff.mpr ⟨⟨x, hx, (f.injective.image_injective
      (by rw [homeomorph_image_connectedComponentIn, hXY, ← hyI])).symm⟩,
      a, ha, b, hb, fun h ↦ huv (congrArg f h)⟩)
  · obtain ⟨⟨x, hx, rfl⟩, a, ha, b, hb, hab⟩ := isIntervalOf_iff.mp (mem_intervalsOf_iff.mp hI)
    have himg : f '' connectedComponentIn X x = connectedComponentIn Y (f x) := by
      rw [homeomorph_image_connectedComponentIn, hXY]
    exact himg ▸ mem_intervalsOf_iff.mpr (isIntervalOf_iff.mpr
      ⟨⟨f x, hXY ▸ mem_image_of_mem f hx, rfl⟩, f a, himg ▸ mem_image_of_mem f ha,
        f b, himg ▸ mem_image_of_mem f hb, fun h ↦ hab (f.injective h)⟩)

private noncomputable def gapIntervalOrderIsoPiece {X Y : Set ℝ}
    (hX : IsCompact X) (hXne : X.Nonempty) (hY : IsCompact Y) (hYne : Y.Nonempty)
    (F : GapInterval X ≃o GapInterval Y) (hFg : F '' GapInterval.gaps X = GapInterval.gaps Y)
    (I : GapInterval X) : ↥I.val ≃o ↥(F I).val := by
  classical
  have hF_iff : ∀ J : GapInterval X, F J ∈ GapInterval.gaps Y ↔ J ∈ GapInterval.gaps X :=
    fun J ↦ hFg ▸ F.injective.mem_set_image
  have hbot : F (GapInterval.botGap hX hXne) = GapInterval.botGap hY hYne :=
    ((GapInterval.isLeast_botGap hY hYne).unique ⟨mem_univ _, fun J _ ↦ by
      simpa using F.monotone ((GapInterval.isLeast_botGap hX hXne).2 (mem_univ (F.symm J)))⟩).symm
  have htop : F (GapInterval.topGap hX hXne) = GapInterval.topGap hY hYne :=
    ((GapInterval.isGreatest_topGap hY hYne).unique ⟨mem_univ _, fun J _ ↦ by
      simpa using F.monotone
        ((GapInterval.isGreatest_topGap hX hXne).2 (mem_univ (F.symm J)))⟩).symm
  by_cases hIbot : I = GapInterval.botGap hX hXne
  · let e := shiftOrderIso (sInf Y - sInf X)
    exact (orderIsoSetCast (by rw [hIbot, GapInterval.val_botGap])).trans
      ((orderIsoSubtype (S := Iio (sInf X)) (T := Iio (sInf Y)) e
        (fun x hx ↦ mem_Iio.mpr (by dsimp [e, shiftOrderIso]; linarith [mem_Iio.mp hx]))
        (fun y hy ↦ mem_Iio.mpr (by dsimp [e, shiftOrderIso]; linarith [mem_Iio.mp hy]))).trans
        (orderIsoSetCast (by rw [hIbot, hbot, GapInterval.val_botGap])))
  · by_cases hItop : I = GapInterval.topGap hX hXne
    · let e := shiftOrderIso (sSup Y - sSup X)
      exact (orderIsoSetCast (by rw [hItop, GapInterval.val_topGap])).trans
        ((orderIsoSubtype (S := Ioi (sSup X)) (T := Ioi (sSup Y)) e
          (fun x hx ↦ mem_Ioi.mpr (by dsimp [e, shiftOrderIso]; linarith [mem_Ioi.mp hx]))
          (fun y hy ↦ mem_Ioi.mpr (by dsimp [e, shiftOrderIso]; linarith [mem_Ioi.mp hy]))).trans
          (orderIsoSetCast (by rw [hItop, htop, GapInterval.val_topGap])))
    · by_cases hIG : I.val ∈ gapsOf X
      · have hFG : (F I).val ∈ gapsOf Y :=
          GapInterval.mem_gaps_iff.mp ((hF_iff I).mpr (GapInterval.mem_gaps_iff.mpr hIG))
        have hI_oo : ∃ a b : ℝ, a < b ∧ I.val = Ioo a b := by
          rcases IsGapOf.eq_Iio_or_Ioi_or_Ioo hX hXne hIG with h | h | h
          exacts [absurd (GapInterval.ext h) hIbot, absurd (GapInterval.ext h) hItop,
            let ⟨a, b, hab, _, _, _, heq⟩ := h; ⟨a, b, hab, heq⟩]
        have hF_oo : ∃ c d : ℝ, c < d ∧ (F I).val = Ioo c d := by
          rcases IsGapOf.eq_Iio_or_Ioi_or_Ioo hY hYne hFG with h | h | h
          exacts [absurd (F.injective ((GapInterval.ext h).trans hbot.symm)) hIbot,
            absurd (F.injective ((GapInterval.ext h).trans htop.symm)) hItop,
            let ⟨c, d, hcd, _, _, _, heq⟩ := h; ⟨c, d, hcd, heq⟩]
        exact (orderIsoSetCast hI_oo.choose_spec.choose_spec.2).trans
          ((affineIooOrderIso hI_oo.choose_spec.choose_spec.1
            hF_oo.choose_spec.choose_spec.1).trans
            (orderIsoSetCast hF_oo.choose_spec.choose_spec.2.symm))
      · have hII : I.val ∈ intervalsOf X := I.mem.resolve_left hIG
        have hFI : (F I).val ∈ intervalsOf Y := (F I).mem.resolve_left fun hFG ↦
          hIG (GapInterval.mem_gaps_iff.mp ((hF_iff I).mp (GapInterval.mem_gaps_iff.mpr hFG)))
        have hIcc := IsIntervalOf.eq_Icc hX hII
        have hFcc := IsIntervalOf.eq_Icc hY hFI
        exact (orderIsoSetCast hIcc.2).trans
          ((affineIccOrderIso hIcc.1 hFcc.1).trans (orderIsoSetCast hFcc.2.symm))

private lemma subsingleton_gapInterval_empty : Subsingleton (GapInterval ∅) := by
  refine ⟨fun I J ↦ ?_⟩
  have hmem : ∀ K : GapInterval ∅, K.val = Set.univ := fun K ↦ K.mem.elim
    (fun h ↦ by simp_all [gapsOf_empty])
    fun h ↦ let ⟨x, hx⟩ := (mem_intervalsOf_iff.mp h).nonempty
      absurd ((mem_intervalsOf_iff.mp h).subset hx) (notMem_empty x)
  exact GapInterval.ext ((hmem I).trans (hmem J).symm)

/-- Compact subsets $X, Y \subseteq \mathbb{R}$ satisfy $f[X] = Y$ for some strictly increasing
homeomorphism $f : \mathbb{R} \simeq_t \mathbb{R}$ if and only if `GapInterval X ≃o GapInterval Y`
via an order isomorphism mapping $\mathcal{A}_X$ onto $\mathcal{A}_Y$. -/
theorem exists_strictMono_homeomorph_image_eq_iff {X Y : Set ℝ} (hX : IsCompact X)
    (hY : IsCompact Y) :
    (∃ f : ℝ ≃ₜ ℝ, StrictMono f ∧ f '' X = Y) ↔
      ∃ F : GapInterval X ≃o GapInterval Y, F '' GapInterval.gaps X = GapInterval.gaps Y := by
  constructor
  · rintro ⟨f, hf_mono, hf_eq⟩
    have hinv_eq : f.symm '' Y = X := by rw [← hf_eq, ← image_comp]; simp
    let toFun : GapInterval X → GapInterval Y := fun I ↦ ⟨f '' I.val, I.mem.elim
      (fun h ↦ Or.inl ((image_gapsOf_of_homeomorph hf_eq).mpr h))
      fun h ↦ Or.inr ((image_intervalsOf_of_homeomorph hf_eq).mpr h)⟩
    let invFun : GapInterval Y → GapInterval X := fun J ↦ ⟨f.symm '' J.val, J.mem.elim
      (fun h ↦ Or.inl ((image_gapsOf_of_homeomorph hinv_eq).mpr h))
      fun h ↦ Or.inr ((image_intervalsOf_of_homeomorph hinv_eq).mpr h)⟩
    have hleft : LeftInverse invFun toFun := fun I ↦ by ext x; simp [toFun, invFun]
    have hright : RightInverse invFun toFun := fun J ↦ by ext y; simp [toFun, invFun]
    refine ⟨⟨⟨toFun, invFun, hleft, hright⟩, fun {I J} ↦ ?_⟩, ?_⟩
    · rw [GapInterval.le_iff, GapInterval.le_iff]
      refine ⟨fun h ↦ h.elim (fun heq ↦ Or.inl (GapInterval.ext (f.injective.image_injective
        (congrArg GapInterval.val heq)))) fun hlt ↦ Or.inr fun _ hx _ hy ↦
          hf_mono.lt_iff_lt.mp (hlt (mem_image_of_mem f hx) (mem_image_of_mem f hy)),
        fun h ↦ h.elim (fun heq ↦ Or.inl (congrArg toFun heq))
          fun hlt ↦ Or.inr (hlt.image_of_strictMono hf_mono)⟩
    · ext J; simp only [mem_image, GapInterval.mem_gaps_iff]
      exact ⟨by rintro ⟨I, hI, rfl⟩; exact (image_gapsOf_of_homeomorph hf_eq).mpr hI,
        fun hJ ↦ ⟨invFun J, (image_gapsOf_of_homeomorph hinv_eq).mpr hJ, hright J⟩⟩
  · rintro ⟨F, hFg⟩
    rcases X.eq_empty_or_nonempty with rfl | hXne <;>
        rcases Y.eq_empty_or_nonempty with rfl | hYne
    · exact ⟨Homeomorph.refl ℝ, strictMono_id, image_empty _⟩
    · have _ := subsingleton_gapInterval_empty
      obtain ⟨J₁, J₂, hne⟩ := GapInterval.nontrivial_of_isCompact_nonempty hY hYne
      exact absurd (congrArg F (Subsingleton.elim (F.symm J₁) (F.symm J₂))) (by simpa using hne)
    · have _ := subsingleton_gapInterval_empty
      obtain ⟨I₁, I₂, hne⟩ := GapInterval.nontrivial_of_isCompact_nonempty hX hXne
      exact absurd (Subsingleton.elim (F I₁) (F I₂)) fun h ↦ hne (F.injective h)
    · classical
      let DX := ⋃₀ (gapsOf X ∪ intervalsOf X); let DY := ⋃₀ (gapsOf Y ∪ intervalsOf Y)
      have huniq : ∀ {x : ℝ} (hx : x ∈ DX), ∃! I : GapInterval X, x ∈ I.val := fun hx ↦ by
        obtain ⟨S, hS, hxS⟩ := mem_sUnion.mp hx
        exact ⟨⟨S, hS⟩, hxS, fun J hxJ ↦ by_contra fun hne ↦
          (GapInterval.disjoint_val_of_ne hne).notMem_of_mem_right hxS hxJ⟩
      let idxX : ↥DX → GapInterval X := fun x ↦ (huniq x.2).exists.choose
      have hidxX : ∀ x : ↥DX, x.1 ∈ (idxX x).val := fun x ↦ (huniq x.2).exists.choose_spec
      have hidxX_u : ∀ (x : ↥DX) (I : GapInterval X), x.1 ∈ I.val → idxX x = I :=
        fun x I hxI ↦ (huniq x.2).unique (hidxX x) hxI
      let piece := gapIntervalOrderIsoPiece hX hXne hY hYne F hFg
      have hpeq : ∀ {I J : GapInterval X}, I = J → ∀ {z : ℝ} (hzI : z ∈ I.val)
          (hzJ : z ∈ J.val), (piece I ⟨z, hzI⟩).1 = (piece J ⟨z, hzJ⟩).1 := by
        rintro I _ rfl z _ _; rfl
      let f₀ : ↥DX → ↥DY := fun x ↦ ⟨(piece (idxX x) ⟨x.1, hidxX x⟩).1,
        mem_sUnion.mpr ⟨(F (idxX x)).val, (F (idxX x)).mem, (piece (idxX x) ⟨x.1, hidxX x⟩).2⟩⟩
      have hf₀_mono : StrictMono f₀ := fun x₁ x₂ hx ↦ by
        change (f₀ x₁).1 < (f₀ x₂).1
        by_cases heq : idxX x₁ = idxX x₂
        · exact (Subtype.coe_lt_coe.mpr ((piece (idxX x₁)).strictMono
            (show (⟨x₁.1, hidxX x₁⟩ : ↥(idxX x₁).val) < ⟨x₂.1, heq ▸ hidxX x₂⟩ from
              Subtype.mk_lt_mk.mpr hx))).trans_eq (hpeq heq (heq ▸ hidxX x₂) (hidxX x₂))
        · have hIlt : idxX x₁ < idxX x₂ := (lt_or_gt_of_ne heq).resolve_right fun h ↦
            not_lt.mpr (Subtype.coe_lt_coe.mp hx).le (GapInterval.lt_iff.mp h (hidxX x₂) (hidxX x₁))
          exact GapInterval.lt_iff.mp (F.strictMono hIlt)
            (piece (idxX x₁) ⟨x₁.1, hidxX x₁⟩).2 (piece (idxX x₂) ⟨x₂.1, hidxX x₂⟩).2
      have hf₀_surj : Surjective f₀ := fun y ↦ by
        obtain ⟨J, hJmem, hyJ⟩ := mem_sUnion.mp y.2
        have hFJ : y.1 ∈ (F (F.symm ⟨J, hJmem⟩)).val := by rw [F.apply_symm_apply]; exact hyJ
        let p := (piece (F.symm ⟨J, hJmem⟩)).symm ⟨y.1, hFJ⟩
        have hpDX : p.1 ∈ DX := mem_sUnion.mpr ⟨_, (F.symm ⟨J, hJmem⟩).mem, p.2⟩
        refine ⟨⟨p.1, hpDX⟩, Subtype.ext ?_⟩
        change (piece (idxX ⟨p.1, hpDX⟩) ⟨p.1, hidxX ⟨p.1, hpDX⟩⟩).1 = y.1
        rw [hpeq (hidxX_u ⟨p.1, hpDX⟩ _ p.2) (hidxX ⟨p.1, hpDX⟩) p.2]
        exact congrArg Subtype.val ((piece (F.symm ⟨J, hJmem⟩)).apply_symm_apply ⟨y.1, hFJ⟩)
      obtain ⟨f, hf_mono, hf_coe⟩ := extendOrderIsoDenseReal
        (dense_sUnion_gapsOf_union_intervalsOf X) (dense_sUnion_gapsOf_union_intervalsOf Y)
        (StrictMono.orderIsoOfSurjective f₀ hf₀_mono hf₀_surj)
      have hF_iff : ∀ I : GapInterval X, F I ∈ GapInterval.gaps Y ↔ I ∈ GapInterval.gaps X :=
        fun I ↦ hFg ▸ F.injective.mem_set_image
      have himg_compl : f '' Xᶜ = Yᶜ := by
        ext y; constructor
        · rintro ⟨x, hx, rfl⟩
          have hx_gap := mem_gapsOf_iff.mpr (isGapOf_iff.mpr ⟨x, hx, rfl⟩)
          let I : GapInterval X := ⟨connectedComponentIn Xᶜ x, Or.inl hx_gap⟩
          have hxDX : x ∈ DX := mem_sUnion.mpr ⟨I.val, I.mem, mem_connectedComponentIn hx⟩
          rw [hf_coe ⟨x, hxDX⟩]
          have hmem : (f₀ ⟨x, hxDX⟩).1 ∈ (F I).val := by
            change (piece (idxX ⟨x, hxDX⟩) ⟨x, hidxX ⟨x, hxDX⟩⟩).1 ∈ (F I).val
            rw [hpeq (hidxX_u ⟨x, hxDX⟩ I (mem_connectedComponentIn hx)) _
              (mem_connectedComponentIn hx)]
            exact (piece I ⟨x, mem_connectedComponentIn hx⟩).2
          have hFg_mem := (mem_gapsOf_iff.mp (GapInterval.mem_gaps_iff.mp ((hF_iff I).mpr hx_gap)))
          exact hFg_mem.subset_compl hmem
        · intro hy
          have hy_mem : y ∈ DY := mem_sUnion.mpr ⟨connectedComponentIn Yᶜ y,
            Or.inl (mem_gapsOf_iff.mpr (isGapOf_iff.mpr ⟨y, hy, rfl⟩)), mem_connectedComponentIn hy⟩
          obtain ⟨⟨x, hxDX⟩, hxy⟩ := hf₀_surj ⟨y, hy_mem⟩
          have hy_eq : (piece (idxX ⟨x, hxDX⟩) ⟨x, hidxX ⟨x, hxDX⟩⟩).1 = y :=
            congrArg Subtype.val hxy
          refine ⟨x, fun hxX ↦ hy ?_, (hf_coe ⟨x, hxDX⟩).trans (congrArg Subtype.val hxy)⟩
          have hF_not_gap : F (idxX ⟨x, hxDX⟩) ∉ GapInterval.gaps Y := fun hgap ↦
            (mem_gapsOf_iff.mp ((hF_iff _).mp hgap)).subset_compl (hidxX ⟨x, hxDX⟩) hxX
          exact (mem_intervalsOf_iff.mp ((F (idxX ⟨x, hxDX⟩)).mem.resolve_left hF_not_gap)).subset
            (hy_eq ▸ (piece (idxX ⟨x, hxDX⟩) ⟨x, hidxX ⟨x, hxDX⟩⟩).2)
      exact ⟨f, hf_mono, compl_injective (by
        rw [f.image_eq_preimage_symm, ← preimage_compl, ← f.image_eq_preimage_symm, himg_compl])⟩

end Proposition10

/-! ### Cantor set characterization via Proposition 10 (lines 392--395) -/

section CantorSetCharacterization

private lemma Icc_subset_preCantorSet_width :
    ∀ (n : ℕ) (a b : ℝ), Icc a b ⊆ preCantorSet n → b - a ≤ (1 / 3 : ℝ) ^ n
  | 0, a, b, hsub => if hab : a ≤ b then by
      have ha : a ∈ Icc (0 : ℝ) 1 := preCantorSet_zero ▸ hsub (left_mem_Icc.mpr hab)
      have hb : b ∈ Icc (0 : ℝ) 1 := preCantorSet_zero ▸ hsub (right_mem_Icc.mpr hab)
      simpa using show b - a ≤ 1 by linarith [ha.1, hb.2]
    else (show b - a ≤ 0 by linarith [not_le.mp hab]).trans (by norm_num)
  | n + 1, a, b, hsub => if hab : a ≤ b then by
      have hhalf : (1 / 2 : ℝ) ∉ preCantorSet (n + 1) := by
        rw [preCantorSet_succ]; rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩) <;>
          linarith [(preCantorSet_subset_unitInterval hx).1,
            (preCantorSet_subset_unitInterval hx).2]
      have hnot : (1 / 2 : ℝ) ∉ Icc a b := fun hmem ↦ hhalf (hsub hmem)
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with ha_gt | hb_lt
      · have hpre : Icc (3 * a - 2) (3 * b - 2) ⊆ preCantorSet n := fun u hu ↦ by
          have hm := hsub (show (2 + u) / 3 ∈ Icc a b from ⟨by linarith [hu.1], by linarith [hu.2]⟩)
          rw [preCantorSet_succ] at hm; rcases hm with ⟨x, hx, hfx⟩ | ⟨x, hx, hfx⟩
          · dsimp only at hfx
            linarith [(preCantorSet_subset_unitInterval hx).2, hu.1, ha_gt]
          · dsimp only at hfx
            exact (show u = x by linarith) ▸ hx
        rw [pow_succ]; linarith [Icc_subset_preCantorSet_width n (3 * a - 2) (3 * b - 2) hpre]
      · have hpre : Icc (3 * a) (3 * b) ⊆ preCantorSet n := fun u hu ↦ by
          have hm := hsub (show u / 3 ∈ Icc a b from ⟨by linarith [hu.1], by linarith [hu.2]⟩)
          rw [preCantorSet_succ] at hm; rcases hm with ⟨x, hx, hfx⟩ | ⟨x, hx, hfx⟩
          · dsimp only at hfx
            exact (show u = x by linarith) ▸ hx
          · dsimp only at hfx
            linarith [(preCantorSet_subset_unitInterval hx).1, hu.2, hb_lt]
        rw [pow_succ]; linarith [Icc_subset_preCantorSet_width n (3 * a) (3 * b) hpre]
    else (show b - a ≤ 0 by linarith [not_le.mp hab]).trans (by positivity)

/-- The ternary Cantor set has empty interior in $\mathbb{R}$. -/
theorem interior_cantorSet_eq_empty : interior cantorSet = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  obtain ⟨U, hUc, hUo, hxU⟩ := mem_interior.mp hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
  have hIcc : Icc (x - r / 2) (x + r / 2) ⊆ cantorSet := fun y hy ↦ hUc <| hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (show (1 / 3 : ℝ) < 1 by norm_num)
  linarith [Icc_subset_preCantorSet_width n (x - r / 2) (x + r / 2)
    (hIcc.trans (iInter_subset preCantorSet n))]

/-- For any $X \subseteq \mathbb{R}$, $\mathcal{B}_X = \emptyset \iff \mathrm{int}_\mathbb{R} X =
\emptyset$. -/
theorem intervalsOf_eq_empty_iff_interior_eq_empty (X : Set ℝ) :
    intervalsOf X = ∅ ↔ interior X = ∅ := by
  constructor
  · intro hB; refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨U, hUX, hUo, hxU⟩ := mem_interior.mp hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
    have hIoo := isPreconnected_Ioo.subset_connectedComponentIn
      (show x ∈ Ioo (x - r) (x + r) from ⟨by linarith, by linarith⟩)
      (Real.ball_eq_Ioo x r ▸ hball.trans hUX)
    have hmem : connectedComponentIn X x ∈ intervalsOf X := mem_intervalsOf_iff.mpr
      (isIntervalOf_iff.mpr ⟨⟨x, hUX hxU, rfl⟩,
        ⟨x, mem_connectedComponentIn (hUX hxU), x + r / 2,
          hIoo ⟨by linarith, by linarith⟩, by linarith⟩⟩)
    rw [hB] at hmem; exact notMem_empty _ hmem
  · intro hint; refine eq_empty_iff_forall_notMem.mpr fun I hI ↦ ?_
    have hI' := mem_intervalsOf_iff.mp hI; obtain ⟨a, ha, b, hb, hab⟩ := hI'.nontrivial
    have hm : (a + b) / 2 ∈ interior X := by
      rcases lt_or_gt_of_ne hab with h | h
      · exact mem_interior.mpr ⟨Ioo a b, fun _ hy ↦ hI'.subset (hI'.ordConnected.out ha hb
          ⟨hy.1.le, hy.2.le⟩), isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
      · exact mem_interior.mpr ⟨Ioo b a, fun _ hy ↦ hI'.subset (hI'.ordConnected.out hb ha
          ⟨hy.1.le, hy.2.le⟩), isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
    rw [hint] at hm; exact notMem_empty _ hm

/-- The ternary Cantor set has no nontrivial connected components ($\mathcal{B}_C = \emptyset$). -/
theorem intervalsOf_cantorSet_eq_empty : intervalsOf cantorSet = ∅ :=
  (intervalsOf_eq_empty_iff_interior_eq_empty cantorSet).mpr interior_cantorSet_eq_empty

/-- Every point of the ternary Cantor set is an accumulation point of `cantorSet`. -/
theorem cantorSet_accPt {x : ℝ} (hx : x ∈ cantorSet) : AccPt x (𝓟 cantorSet) := by
  rw [accPt_iff_nhds]; intro U hUx
  obtain ⟨V, hVU, hVo, hxV⟩ := _root_.mem_nhds_iff.mp hUx
  have hne : ∃ y : cantorSet, y ∈ (Subtype.val ⁻¹' V : Set cantorSet) ∧ y ≠ ⟨x, hx⟩ := by
    by_contra hno_y; push Not at hno_y
    exact TopologicalSpace.not_isOpen_singleton_cantorSet (⟨x, hx⟩ : cantorSet)
      ((by ext y; exact ⟨fun hy ↦ hno_y y hy, fun hy ↦ hy ▸ hxV⟩ :
        (Subtype.val ⁻¹' V : Set cantorSet) = {⟨x, hx⟩}) ▸ hVo.preimage continuous_subtype_val)
  obtain ⟨⟨y, hyC⟩, hyV, hyx⟩ := hne
  exact ⟨y, ⟨hVU hyV, hyC⟩, fun h ↦ hyx (Subtype.ext h)⟩

/-- For nonempty compact $X \subseteq \mathbb{R}$ with $\mathcal{B}_X = \emptyset$,
`GapInterval X` is densely ordered iff $X$ has no isolated points. -/
theorem denselyOrdered_gapInterval_iff_accPt {X : Set ℝ} (hX : IsCompact X) (hXne : X.Nonempty)
    (hB : intervalsOf X = ∅) :
    DenselyOrdered (GapInterval X) ↔ ∀ x ∈ X, AccPt x (𝓟 X) := by
  have hint := (intervalsOf_eq_empty_iff_interior_eq_empty X).mp hB
  constructor
  · intro hdense x hxX; rw [accPt_iff_nhds]; intro U hUx
    by_contra hno; push Not at hno
    obtain ⟨V, hVU, hVo, hxV⟩ := _root_.mem_nhds_iff.mp hUx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVo x hxV
    have hcompl_LR : Ioo (x - r) x ⊆ Xᶜ ∧ Ioo x (x + r) ⊆ Xᶜ :=
      ⟨fun y hy hyX ↦ hy.2.ne
        (hno y ⟨hVU (hball (by rw [Real.ball_eq_Ioo]; exact ⟨hy.1, by linarith [hy.2]⟩)), hyX⟩),
       fun y hy hyX ↦ hy.1.ne'
        (hno y ⟨hVU (hball (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hy.1], hy.2⟩)), hyX⟩)⟩
    have hm₁ : x - r / 2 ∈ Ioo (x - r) x := ⟨by linarith, by linarith⟩
    have hm₂ : x + r / 2 ∈ Ioo x (x + r) := ⟨by linarith, by linarith⟩
    let G₁ : GapInterval X := ⟨connectedComponentIn Xᶜ (x - r / 2),
      Or.inl (mem_gapsOf_iff.mpr (isGapOf_iff.mpr ⟨_, hcompl_LR.1 hm₁, rfl⟩))⟩
    let G₂ : GapInterval X := ⟨connectedComponentIn Xᶜ (x + r / 2),
      Or.inl (mem_gapsOf_iff.mpr (isGapOf_iff.mpr ⟨_, hcompl_LR.2 hm₂, rfl⟩))⟩
    have hG₁₂ : G₁ < G₂ := GapInterval.lt_iff.mpr fun _ hu _ hv ↦ lt_trans
      (by_contra fun hle ↦ connectedComponentIn_subset Xᶜ _
        (isPreconnected_connectedComponentIn.ordConnected.out
          (mem_connectedComponentIn (hcompl_LR.1 hm₁)) hu ⟨hm₁.2.le, not_lt.mp hle⟩) hxX)
      (by_contra fun hle ↦ connectedComponentIn_subset Xᶜ _
        (isPreconnected_connectedComponentIn.ordConnected.out hv
          (mem_connectedComponentIn (hcompl_LR.2 hm₂)) ⟨not_lt.mp hle, hm₂.1.le⟩) hxX)
    obtain ⟨K, hG₁K, hKG₂⟩ := hdense.dense G₁ G₂ hG₁₂
    have hK_gap : K.val ∈ gapsOf X := K.mem.resolve_right (by rw [hB]; exact notMem_empty _)
    obtain ⟨y, hyK⟩ := (mem_gapsOf_iff.mp hK_gap).nonempty
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · have hbound := GapInterval.lt_iff.mp hG₁K (mem_connectedComponentIn (hcompl_LR.1 hm₁)) hyK
      exact (GapInterval.disjoint_val_of_ne hG₁K.ne).notMem_of_mem_left
        (isPreconnected_Ioo.subset_connectedComponentIn hm₁ hcompl_LR.1
          ⟨by linarith, hlt⟩) hyK
    · exact (mem_gapsOf_iff.mp hK_gap).subset_compl hyK hxX
    · have hbound := GapInterval.lt_iff.mp hKG₂ hyK (mem_connectedComponentIn (hcompl_LR.2 hm₂))
      exact (GapInterval.disjoint_val_of_ne hKG₂.ne).notMem_of_mem_left hyK
        (isPreconnected_Ioo.subset_connectedComponentIn hm₂ hcompl_LR.2
          ⟨hgt, by linarith⟩)
  · intro hacc; refine ⟨fun I J hIJ ↦ ?_⟩
    have hI_gap : I.val ∈ gapsOf X := I.mem.resolve_right (by rw [hB]; exact notMem_empty _)
    have hJ_gap : J.val ∈ gapsOf X := J.mem.resolve_right (by rw [hB]; exact notMem_empty _)
    have hI_ne_top : I ≠ GapInterval.topGap hX hXne := fun h ↦
      hIJ.not_ge (h ▸ (GapInterval.isGreatest_topGap hX hXne).2 (mem_univ J))
    have hJ_ne_bot : J ≠ GapInterval.botGap hX hXne := fun h ↦
      hIJ.not_ge (h ▸ (GapInterval.isLeast_botGap hX hXne).2 (mem_univ I))
    obtain ⟨haX, hI_sub, c, hc, hc_sub⟩ := IsGapOf.bddAbove_endpoints hX hXne hI_gap
      ((GapInterval.bddAbove_val_iff_ne_topGap hX hXne I).mpr hI_ne_top)
    obtain ⟨hbX, hJ_sub, d, hd, hd_sub⟩ := IsGapOf.bddBelow_endpoints hX hXne hJ_gap
      ((GapInterval.bddBelow_val_iff_ne_botGap hX hXne J).mpr hJ_ne_bot)
    let a := sSup I.val; let b := sInf J.val
    have hab : a ≤ b := csSup_le I.val_nonempty fun _ hx ↦
      le_csInf J.val_nonempty fun _ hy ↦ (GapInterval.lt_iff.mp hIJ hx hy).le
    have hab_lt : a < b := lt_of_le_of_ne hab fun heq ↦ by
      obtain ⟨y, ⟨hyIoo, hyX⟩, hyne⟩ :=
        (accPt_iff_nhds.mp (hacc a haX)) (Ioo c d) (isOpen_Ioo.mem_nhds ⟨hc, heq ▸ hd⟩)
      rcases lt_or_gt_of_ne hyne with hlt | hgt
      · exact (mem_gapsOf_iff.mp hI_gap).subset_compl (hc_sub ⟨hyIoo.1, hlt⟩) hyX
      · exact (mem_gapsOf_iff.mp hJ_gap).subset_compl
          (hd_sub ⟨show b < y from heq ▸ hgt, hyIoo.2⟩) hyX
    have hnot_sub : ¬ Ioo a b ⊆ X := fun hsub ↦ by
      have hm : (a + b) / 2 ∈ interior X :=
        mem_interior.mpr ⟨Ioo a b, hsub, isOpen_Ioo, ⟨by linarith, by linarith⟩⟩
      rw [hint] at hm; exact notMem_empty _ hm
    obtain ⟨z, hz_oo, hzX⟩ := not_subset.mp hnot_sub
    let K : GapInterval X :=
      ⟨connectedComponentIn Xᶜ z, Or.inl (mem_gapsOf_iff.mpr (isGapOf_iff.mpr ⟨z, hzX, rfl⟩))⟩
    have hK_oo : K.val ⊆ Ioo a b := fun y hy ↦ ⟨by_contra fun hle ↦
      connectedComponentIn_subset Xᶜ z (isPreconnected_connectedComponentIn.ordConnected.out hy
        (mem_connectedComponentIn hzX) ⟨not_lt.mp hle, hz_oo.1.le⟩) haX,
      by_contra fun hle ↦ connectedComponentIn_subset Xᶜ z
        (isPreconnected_connectedComponentIn.ordConnected.out (mem_connectedComponentIn hzX) hy
          ⟨hz_oo.2.le, not_lt.mp hle⟩) hbX⟩
    exact ⟨K, GapInterval.lt_iff.mpr fun _ hu _ hv ↦ (hI_sub hu).trans (hK_oo hv).1,
      GapInterval.lt_iff.mpr fun _ hu _ hv ↦ (hK_oo hu).2.trans (hJ_sub hv)⟩

/-- `GapInterval cantorSet` is densely ordered. -/
theorem denselyOrdered_gapInterval_cantorSet : DenselyOrdered (GapInterval cantorSet) :=
  (denselyOrdered_gapInterval_iff_accPt isCompact_cantorSet ⟨0, zero_mem_cantorSet⟩
    intervalsOf_cantorSet_eq_empty).mpr fun _ hx ↦ cantorSet_accPt hx

/-- $\mathcal{A}_C = \mathrm{GapInterval.gaps}\, \mathrm{cantorSet}$ is densely ordered. -/
theorem denselyOrdered_gaps_cantorSet : DenselyOrdered ↥(GapInterval.gaps cantorSet) :=
  ⟨fun I J hIJ ↦ let ⟨K, hIK, hKJ⟩ := denselyOrdered_gapInterval_cantorSet.dense I.1 J.1 hIJ
    ⟨⟨K, K.mem.resolve_right (by rw [intervalsOf_cantorSet_eq_empty]; exact notMem_empty _)⟩,
      hIK, hKJ⟩⟩

private noncomputable def extendBoundedIooOrderIso {α β : Type*} [LinearOrder α] [LinearOrder β]
    {a₀ a₁ : α} (ha₀ : IsLeast Set.univ a₀) (ha₁ : IsGreatest Set.univ a₁) (ha01 : a₀ < a₁)
    {b₀ b₁ : β} (hb₀ : IsLeast Set.univ b₀) (hb₁ : IsGreatest Set.univ b₁) (hb01 : b₀ < b₁)
    (e : ↥(Ioo a₀ a₁) ≃o ↥(Ioo b₀ b₁)) : α ≃o β :=
  let f : α → β := fun x ↦ if hx0 : x = a₀ then b₀ else if hx1 : x = a₁ then b₁ else
    (e ⟨x, lt_of_le_of_ne (ha₀.2 (mem_univ x)) (Ne.symm hx0),
      lt_of_le_of_ne (ha₁.2 (mem_univ x)) hx1⟩).1
  have hf0 : f a₀ = b₀ := by simp [f]
  have hf1 : f a₁ = b₁ := by simp [f, ha01.ne']
  have hfIoo : ∀ {x : α} (hx : x ∈ Ioo a₀ a₁), f x = (e ⟨x, hx⟩).1 := fun hx ↦ by
    simp [f, hx.1.ne', hx.2.ne]
  StrictMono.orderIsoOfSurjective f
    (fun x₁ x₂ hlt ↦ by
      rcases eq_or_lt_of_le (ha₀.2 (mem_univ x₁)) with h10 | h10 <;>
          rcases eq_or_lt_of_le (ha₁.2 (mem_univ x₂)) with h21 | h21
      · simpa [← h10, h21, hf0, hf1] using hb01
      · have hx₂ : x₂ ∈ Ioo a₀ a₁ := ⟨h10.symm ▸ hlt, h21⟩
        rw [← h10, hf0, hfIoo hx₂]; exact (e ⟨x₂, hx₂⟩).2.1
      · have hx₁ : x₁ ∈ Ioo a₀ a₁ := ⟨h10, h21 ▸ hlt⟩
        rw [h21, hf1, hfIoo hx₁]; exact (e ⟨x₁, hx₁⟩).2.2
      · have hx₁ : x₁ ∈ Ioo a₀ a₁ := ⟨h10, hlt.trans h21⟩
        have hx₂ : x₂ ∈ Ioo a₀ a₁ := ⟨h10.trans hlt, h21⟩
        rw [hfIoo hx₁, hfIoo hx₂]; exact e.strictMono hlt)
    (fun y ↦ by
      rcases eq_or_lt_of_le (hb₀.2 (mem_univ y)) with h0 | h0
      · exact ⟨a₀, h0 ▸ hf0⟩
      · rcases eq_or_lt_of_le (hb₁.2 (mem_univ y)) with h1 | h1
        · exact ⟨a₁, h1 ▸ hf1⟩
        · have hy : y ∈ Ioo b₀ b₁ := ⟨h0, h1⟩
          exact ⟨(e.symm ⟨y, hy⟩).1,
            (hfIoo (e.symm ⟨y, hy⟩).2).trans (congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩))⟩)

private lemma ioo_dense_noMin_noMax {γ : Type*} [LinearOrder γ] [DenselyOrdered γ]
    {c₀ c₁ : γ} (hc01 : c₀ < c₁) :
    Nonempty ↥(Ioo c₀ c₁) ∧ DenselyOrdered ↥(Ioo c₀ c₁) ∧
      NoMinOrder ↥(Ioo c₀ c₁) ∧ NoMaxOrder ↥(Ioo c₀ c₁) :=
  ⟨let ⟨m, h1, h2⟩ := exists_between hc01; ⟨⟨m, h1, h2⟩⟩,
   ⟨fun x y hxy ↦ let ⟨m, h1, h2⟩ := exists_between (Subtype.coe_lt_coe.mpr hxy)
      ⟨⟨m, x.2.1.trans h1, h2.trans y.2.2⟩, h1, h2⟩⟩,
   ⟨fun x ↦ let ⟨m, h1, h2⟩ := exists_between x.2.1; ⟨⟨m, h1, h2.trans x.2.2⟩, h2⟩⟩,
   ⟨fun x ↦ let ⟨m, h1, h2⟩ := exists_between x.2.2; ⟨⟨m, x.2.1.trans h1, h2⟩, h1⟩⟩⟩

/-- Every two countable nontrivial bounded densely ordered linear orders are order-isomorphic. -/
theorem nonempty_orderIso_of_countable_dense_bounded {α β : Type*}
    [LinearOrder α] [Countable α] [DenselyOrdered α] [Nontrivial α]
    [LinearOrder β] [Countable β] [DenselyOrdered β] [Nontrivial β]
    {a₀ a₁ : α} (ha₀ : IsLeast Set.univ a₀) (ha₁ : IsGreatest Set.univ a₁)
    {b₀ b₁ : β} (hb₀ : IsLeast Set.univ b₀) (hb₁ : IsGreatest Set.univ b₁) :
    Nonempty (α ≃o β) := by
  have ha01 : a₀ < a₁ := let ⟨x, y, h⟩ := exists_pair_lt α
    (ha₀.2 (mem_univ x)).trans_lt (h.trans_le (ha₁.2 (mem_univ y)))
  have hb01 : b₀ < b₁ := let ⟨x, y, h⟩ := exists_pair_lt β
    (hb₀.2 (mem_univ x)).trans_lt (h.trans_le (hb₁.2 (mem_univ y)))
  obtain ⟨_, _, _, _⟩ := ioo_dense_noMin_noMax ha01
  obtain ⟨_, _, _, _⟩ := ioo_dense_noMin_noMax hb01
  obtain ⟨e⟩ := Order.iso_of_countable_dense (α := ↥(Ioo a₀ a₁)) (β := ↥(Ioo b₀ b₁))
  exact ⟨extendBoundedIooOrderIso ha₀ ha₁ ha01 hb₀ hb₁ hb01 e⟩

/-- Any nonempty compact subset $X \subseteq \mathbb{R}$ with $\mathcal{B}_X = \emptyset$ and
densely ordered $\mathcal{A}_X$ is the image of `cantorSet` under a strictly increasing
homeomorphism of $\mathbb{R}$. -/
theorem exists_strictMono_homeomorph_cantorSet_of_intervalsOf_empty {X : Set ℝ} (hX : IsCompact X)
    (hXne : X.Nonempty) (hB : intervalsOf X = ∅)
    (hdense : DenselyOrdered ↥(GapInterval.gaps X)) :
    ∃ f : ℝ ≃ₜ ℝ, StrictMono f ∧ f '' cantorSet = X := by
  have hC := isCompact_cantorSet; have hCne : cantorSet.Nonempty := ⟨0, zero_mem_cantorSet⟩
  have hdense_X : DenselyOrdered (GapInterval X) := ⟨fun I J hIJ ↦ by
    have hIg : I ∈ GapInterval.gaps X := I.mem.resolve_right (by rw [hB]; exact notMem_empty _)
    have hJg : J ∈ GapInterval.gaps X := J.mem.resolve_right (by rw [hB]; exact notMem_empty _)
    obtain ⟨⟨K, _⟩, hIK, hKJ⟩ := hdense.dense ⟨I, hIg⟩ ⟨J, hJg⟩ hIJ; exact ⟨K, hIK, hKJ⟩⟩
  have hcntC := GapInterval.countable hC.isClosed
  have hntC := GapInterval.nontrivial_of_isCompact_nonempty hC hCne
  have hdenseC := denselyOrdered_gapInterval_cantorSet
  have hcntX := GapInterval.countable hX.isClosed
  have hntX := GapInterval.nontrivial_of_isCompact_nonempty hX hXne
  obtain ⟨F⟩ := nonempty_orderIso_of_countable_dense_bounded
    (GapInterval.isLeast_botGap hC hCne) (GapInterval.isGreatest_topGap hC hCne)
    (GapInterval.isLeast_botGap hX hXne) (GapInterval.isGreatest_topGap hX hXne)
  have hFg : F '' GapInterval.gaps cantorSet = GapInterval.gaps X := by
    have hgc : GapInterval.gaps cantorSet = Set.univ := eq_univ_of_forall fun I ↦
      I.mem.resolve_right (by rw [intervalsOf_cantorSet_eq_empty]; exact notMem_empty _)
    have hgx : GapInterval.gaps X = Set.univ := eq_univ_of_forall fun I ↦
      I.mem.resolve_right (by rw [hB]; exact notMem_empty _)
    rw [hgc, hgx, Set.image_univ_of_surjective F.surjective]
  exact (exists_strictMono_homeomorph_image_eq_iff hC hX).mpr ⟨F, hFg⟩

/-- Any nonempty compact subset $X \subseteq \mathbb{R}$ that is dense in itself and has empty
interior in $\mathbb{R}$ is the image of `cantorSet` under a strictly increasing homeomorphism of
$\mathbb{R}$. -/
theorem exists_strictMono_homeomorph_cantorSet_of_perfect_empty_interior {X : Set ℝ}
    (hX : IsCompact X) (hXne : X.Nonempty) (hacc : ∀ x ∈ X, AccPt x (𝓟 X))
    (hint : interior X = ∅) :
    ∃ f : ℝ ≃ₜ ℝ, StrictMono f ∧ f '' cantorSet = X := by
  have hB := (intervalsOf_eq_empty_iff_interior_eq_empty X).mpr hint
  have hdense_G := (denselyOrdered_gapInterval_iff_accPt hX hXne hB).mpr hacc
  exact exists_strictMono_homeomorph_cantorSet_of_intervalsOf_empty hX hXne hB ⟨fun I J hIJ ↦
    let ⟨K, hIK, hKJ⟩ := hdense_G.dense I.1 J.1 hIJ
    ⟨⟨K, K.mem.resolve_right (by rw [hB]; exact notMem_empty _)⟩, hIK, hKJ⟩⟩

end CantorSetCharacterization

end Papers.arxiv_2312_13047

end
