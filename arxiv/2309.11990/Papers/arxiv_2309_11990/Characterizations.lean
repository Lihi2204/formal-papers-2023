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

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import Papers.arxiv_2309_11990.Subspaces

import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Necessary, Sufficient, and Equivalent Conditions for $\sigma$-Compact Hattori Spaces

This module establishes the equivalence between $\sigma$-compactness and the $F_\sigma$ property
(`Descriptive.IsBoldfaceSigma0 2`) in Hausdorff $\sigma$-compact spaces, analyzes the structure of
compact subsets of Hattori spaces $H(A)$ (`Papers.arxiv_2309_11990.HattoriSpace A`), and proves
the paper's necessary conditions, sufficient conditions, and five-way characterization of
$\sigma$-compactness for $H(A)$:

1. **$\sigma$-compact subsets and $F_\sigma$-sets (`Descriptive.IsBoldfaceSigma0 2`)**: in any
   $\sigma$-compact space every $F_\sigma$-subset is $\sigma$-compact
   (`isSigmaCompact_of_isBoldfaceSigma0_two`), in any Hausdorff space every $\sigma$-compact subset
   is $F_\sigma$ (`isBoldfaceSigma0_two_of_isSigmaCompact`), and hence in any Hausdorff
   $\sigma$-compact space — in particular $\mathbb{R}$ and any $\sigma$-compact $H(A)$ — the
   $\sigma$-compact subsets coincide with the $F_\sigma$-subsets.
2. **Compact subsets and necessary conditions for $\sigma$-compactness of $H(A)$**: every point
   $x \in K$ of a compact subset $K \subseteq H(A)$ with $x \notin A$ is isolated from the left in
   $K$ (`exists_Ioo_left_disjoint_of_isCompact_of_notMem`), so $K \cap (\mathbb{R} \setminus A)$ is
   countable (`countable_inter_ofReal_compl_of_isCompact`). Consequently, whenever $H(A)$ is
   $\sigma$-compact, $\mathbb{R} \setminus A$ is both countable and nowhere dense in $H(A)$ (and in
   $\mathbb{R}$).
3. **Sufficient conditions for $\sigma$-compactness of $H(A)$**: if $\mathbb{R} \setminus A$ is
   countable and a $G_\delta$-subset of $\mathbb{R}$ — in particular if it is countable and closed
   in $\mathbb{R}$, or countable and scattered in $\mathbb{R}$ — then $H(A)$ is $\sigma$-compact.
4. **Five-way characterization of $\sigma$-compactness of $H(A)$**: $H(A)$ is $\sigma$-compact if
   and only if $\mathbb{R} \setminus A$ is contained in a closed subset inside a $\sigma$-compact
   subset of $H(A)$, if and only if $\mathbb{R} \setminus A$ is contained in a closed
   $\sigma$-compact subset of $H(A)$, if and only if the Euclidean closure
   $\mathrm{Cl}_{\mathbb{R}}(\mathbb{R} \setminus A)$ is $\sigma$-compact in $H(A)$, and if and
   only if the Hattori closure $\mathrm{Cl}_{H(A)}(\mathbb{R} \setminus A)$ is $\sigma$-compact in
   $H(A)$ (`tfae_sigmaCompactSpace`).

## Main declarations

- `Papers.arxiv_2309_11990.isSigmaCompact_of_isBoldfaceSigma0_two`,
  `Papers.arxiv_2309_11990.isBoldfaceSigma0_two_of_isSigmaCompact`,
  `Papers.arxiv_2309_11990.isSigmaCompact_iff_isBoldfaceSigma0_two_of_sigmaCompactSpace`,
  `Papers.arxiv_2309_11990.isSigmaCompact_iff_isBoldfaceSigma0_two_real`,
  `Papers.arxiv_2309_11990.HattoriSpace.isSigmaCompact_iff_isBoldfaceSigma0_two`:
  equivalence between $\sigma$-compactness and the $F_\sigma$ property in Hausdorff
  $\sigma$-compact spaces, $\mathbb{R}$, and $\sigma$-compact Hattori spaces.
- `Papers.arxiv_2309_11990.HattoriSpace.exists_Ioo_left_disjoint_of_isCompact_of_notMem`,
  `Papers.arxiv_2309_11990.HattoriSpace.countable_inter_ofReal_compl_of_isCompact`:
  left-isolation at Sorgenfrey points and countability of $K \cap (\mathbb{R} \setminus A)$ for
  compact $K \subseteq H(A)$.
- `Papers.arxiv_2309_11990.HattoriSpace.countable_compl_of_sigmaCompactSpace`,
  `Papers.arxiv_2309_11990.HattoriSpace.isNowhereDense_compl_of_sigmaCompactSpace`,
  `Papers.arxiv_2309_11990.HattoriSpace.isNowhereDense_ofReal_compl_of_sigmaCompactSpace`,
  `Papers.arxiv_2309_11990.HattoriSpace.countable_and_isNowhereDense_of_sigmaCompactSpace`:
  countability and nowhere-denseness of $\mathbb{R} \setminus A$ when $H(A)$ is $\sigma$-compact.
- `Papers.arxiv_2309_11990.HattoriSpace.sigmaCompactSpace_of_countable_isGδ`,
  `Papers.arxiv_2309_11990.HattoriSpace.sigmaCompactSpace_of_countable_isClosed`,
  `Papers.arxiv_2309_11990.HattoriSpace.sigmaCompactSpace_of_countable_isScatteredSpace`:
  sufficient conditions for $H(A)$ to be $\sigma$-compact.
- `Papers.arxiv_2309_11990.HattoriSpace.tfae_sigmaCompactSpace`,
  `Papers.arxiv_2309_11990.HattoriSpace.sigmaCompactSpace_iff_exists_isSigmaCompact_and_isClosed`,
  `Papers.arxiv_2309_11990.HattoriSpace.sigmaCompactSpace_iff_exists_isClosed_isSigmaCompact`,
  `Papers.arxiv_2309_11990.HattoriSpace.sigmaCompactSpace_iff_isSigmaCompact_ofReal_closure`,
  `Papers.arxiv_2309_11990.HattoriSpace.sigmaCompactSpace_iff_isSigmaCompact_closure`:
  equivalent characterizations of $\sigma$-compact Hattori spaces.

## Source correspondence

- Source file: `main.tex` (`arXiv:2309.11990v1`).
- Proposition 1.1 (`\label{prop_1}`, lines 125–128):
  `HattoriSpace.exists_Ioo_left_disjoint_of_isCompact_of_notMem`,
  `HattoriSpace.countable_inter_ofReal_compl_of_isCompact`,
  `HattoriSpace.countable_compl_of_sigmaCompactSpace`,
  `HattoriSpace.isNowhereDense_compl_of_sigmaCompactSpace`,
  `HattoriSpace.isNowhereDense_ofReal_compl_of_sigmaCompactSpace`,
  `HattoriSpace.countable_and_isNowhereDense_of_sigmaCompactSpace`.
- Proposition 2.2 (`\label{prop_3}`, lines 151–154):
  `HattoriSpace.sigmaCompactSpace_of_countable_isGδ`,
  `HattoriSpace.sigmaCompactSpace_of_countable_isClosed`.
- Corollary 2.3 (`\label{cor}`, lines 161–164):
  `HattoriSpace.sigmaCompactSpace_of_countable_isScatteredSpace`.
- Theorem 2.4 (`\label{character}`, lines 168–184):
  `HattoriSpace.tfae_sigmaCompactSpace`,
  `HattoriSpace.sigmaCompactSpace_iff_exists_isSigmaCompact_and_isClosed`,
  `HattoriSpace.sigmaCompactSpace_iff_exists_isClosed_isSigmaCompact`,
  `HattoriSpace.sigmaCompactSpace_iff_isSigmaCompact_ofReal_closure`,
  `HattoriSpace.sigmaCompactSpace_iff_isSigmaCompact_closure`.
- Section 3, Observation (a) (line 272) and advance note on Problem 3.1 (`\label{problem}`, lines
  285–286):
  `isSigmaCompact_of_isBoldfaceSigma0_two`, `isBoldfaceSigma0_two_of_isSigmaCompact`,
  `isSigmaCompact_iff_isBoldfaceSigma0_two_of_sigmaCompactSpace`,
  `isSigmaCompact_iff_isBoldfaceSigma0_two_real`,
  `HattoriSpace.isSigmaCompact_iff_isBoldfaceSigma0_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_11990

open Filter PaperLib Set Topology

/-! ### $\sigma$-compact subsets and $F_\sigma$-sets -/

section SigmaCompactFσ

/-- In a $\sigma$-compact topological space, every $F_\sigma$-subset
(`Descriptive.IsBoldfaceSigma0 2`) is $\sigma$-compact. -/
theorem isSigmaCompact_of_isBoldfaceSigma0_two {X : Type*} [TopologicalSpace X]
    [SigmaCompactSpace X] {s : Set X} (hs : Descriptive.IsBoldfaceSigma0 2 s) :
    IsSigmaCompact s := by
  rcases Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp hs with ⟨F, hFc, rfl⟩
  exact isSigmaCompact_iUnion F fun n ↦
    isSigmaCompact_univ.of_isClosed_subset (hFc n) (Set.subset_univ _)

/-- In a Hausdorff topological space, every $\sigma$-compact subset is an $F_\sigma$-set
(`Descriptive.IsBoldfaceSigma0 2`). -/
theorem isBoldfaceSigma0_two_of_isSigmaCompact {X : Type*} [TopologicalSpace X] [T2Space X]
    {s : Set X} (hs : IsSigmaCompact s) : Descriptive.IsBoldfaceSigma0 2 s := by
  rcases hs with ⟨K, hKc, rfl⟩
  exact Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mpr
    ⟨K, fun n ↦ (hKc n).isClosed, rfl⟩

/-- In a Hausdorff $\sigma$-compact topological space, a subset is $\sigma$-compact if and only if
it is an $F_\sigma$-subset (`Descriptive.IsBoldfaceSigma0 2`). -/
theorem isSigmaCompact_iff_isBoldfaceSigma0_two_of_sigmaCompactSpace {X : Type*}
    [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X] {s : Set X} :
    IsSigmaCompact s ↔ Descriptive.IsBoldfaceSigma0 2 s :=
  ⟨isBoldfaceSigma0_two_of_isSigmaCompact, isSigmaCompact_of_isBoldfaceSigma0_two⟩

/-- A subset of the Euclidean real line $\mathbb{R}$ is $\sigma$-compact if and only if it is an
$F_\sigma$-set (`Descriptive.IsBoldfaceSigma0 2`). -/
theorem isSigmaCompact_iff_isBoldfaceSigma0_two_real {s : Set ℝ} :
    IsSigmaCompact s ↔ Descriptive.IsBoldfaceSigma0 2 s :=
  isSigmaCompact_iff_isBoldfaceSigma0_two_of_sigmaCompactSpace

end SigmaCompactFσ

private lemma isSigmaCompact_union {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsSigmaCompact s) (ht : IsSigmaCompact t) : IsSigmaCompact (s ∪ t) := by
  rcases hs with ⟨K₁, hK₁, rfl⟩
  rcases ht with ⟨K₂, hK₂, rfl⟩
  exact ⟨fun n ↦ K₁ n ∪ K₂ n, fun n ↦ (hK₁ n).union (hK₂ n), Set.iUnion_union_distrib K₁ K₂⟩

private lemma isSigmaCompact_of_countable {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : s.Countable) : IsSigmaCompact s := by
  have : Countable ↥s := hs.to_subtype
  have hs_eq : s = ⋃ x : ↥s, ({x.1} : Set X) := by
    ext y
    simp
  rw [hs_eq]
  exact isSigmaCompact_iUnion_of_isCompact _ fun _ ↦ isCompact_singleton

namespace HattoriSpace

/-- In a $\sigma$-compact Hattori space `HattoriSpace A`, a subset is $\sigma$-compact if and only
if it is an $F_\sigma$-subset (`Descriptive.IsBoldfaceSigma0 2`). -/
theorem isSigmaCompact_iff_isBoldfaceSigma0_two {A : Set ℝ} [SigmaCompactSpace (HattoriSpace A)]
    {s : Set (HattoriSpace A)} : IsSigmaCompact s ↔ Descriptive.IsBoldfaceSigma0 2 s :=
  isSigmaCompact_iff_isBoldfaceSigma0_two_of_sigmaCompactSpace

/-! ### Compact subsets and necessary conditions for $\sigma$-compactness of $H(A)$ -/

/-- For any compact subset $K$ of `HattoriSpace A` and any point $x \in K$ with $x \notin A$, there
exists $\delta > 0$ such that the open interval $(x - \delta, x)$ is disjoint from $K$. -/
theorem exists_Ioo_left_disjoint_of_isCompact_of_notMem {A : Set ℝ} {K : Set (HattoriSpace A)}
    (hK : IsCompact K) {x : HattoriSpace A} (hxK : x ∈ K) (hxA : x.toReal ∉ A) :
    ∃ δ > 0, Disjoint K (Set.Ioo (ofReal (x.toReal - δ)) x) := by
  classical
  by_contra! h
  have hne : ∀ δ > 0, ∃ y ∈ K, y ∈ Set.Ioo (ofReal (x.toReal - δ)) x := fun δ hδ ↦
    Set.not_disjoint_iff.mp (h δ hδ)
  let U : ↥K → Set (HattoriSpace A) := fun y ↦ if y.1 < x then Set.Iio y.1 else Set.Ici x
  have hU_open : ∀ y : ↥K, IsOpen (U y) := by
    intro y
    dsimp only [U]
    split_ifs
    · exact isOpen_Iio y.1
    · simpa only [ofReal_toReal] using isOpen_Ici_of_notMem hxA
  have hK_cov : K ⊆ ⋃ y : ↥K, U y := by
    intro z hzK
    rcases lt_or_ge z x with hzx | hxz
    · obtain ⟨y, hyK, hyIoo⟩ := hne (x.toReal - z.toReal) (sub_pos.mpr (toReal_lt_toReal.mpr hzx))
      refine Set.mem_iUnion.mpr ⟨⟨y, hyK⟩, ?_⟩
      dsimp only [U]
      split_ifs with hlt
      · have hzy : z.toReal < y.toReal := by
          have hlt' : x.toReal - (x.toReal - z.toReal) < y.toReal := hyIoo.1
          linarith
        exact toReal_lt_toReal.mp hzy
      · exact absurd hyIoo.2 hlt
    · refine Set.mem_iUnion.mpr ⟨⟨x, hxK⟩, ?_⟩
      dsimp only [U]
      split_ifs with hlt
      · exact absurd hlt (lt_irrefl x)
      · exact hxz
  obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover U hU_open hK_cov
  let F₁ : Finset ↥K := F.filter fun y ↦ y.1 < x
  have hlt_cov : ∀ z ∈ K, z < x → ∃ y ∈ F₁, z < y.1 := by
    intro z hzK hzx
    rcases Set.mem_iUnion₂.mp (hF_cov hzK) with ⟨y, hyF, hzU⟩
    dsimp only [U] at hzU
    split_ifs at hzU with hyx
    · exact ⟨y, Finset.mem_filter.mpr ⟨hyF, hyx⟩, hzU⟩
    · exact absurd (lt_of_lt_of_le hzx hzU) (lt_irrefl z)
  obtain ⟨z₀, hz₀K, hz₀Ioo⟩ := hne 1 zero_lt_one
  obtain ⟨y₀, hy₀F₁, -⟩ := hlt_cov z₀ hz₀K hz₀Ioo.2
  have hF₁_ne : F₁.Nonempty := ⟨y₀, hy₀F₁⟩
  let m : HattoriSpace A := F₁.sup' hF₁_ne Subtype.val
  obtain ⟨yₘ, hyₘF₁, hyₘ_eq⟩ := Finset.exists_mem_eq_sup' hF₁_ne Subtype.val
  have hmK : m ∈ K := by
    change F₁.sup' hF₁_ne Subtype.val ∈ K
    rw [hyₘ_eq]
    exact yₘ.2
  have hmx : m < x := by
    change F₁.sup' hF₁_ne Subtype.val < x
    rw [hyₘ_eq]
    exact (Finset.mem_filter.mp hyₘF₁).2
  obtain ⟨y₁, hy₁F₁, hmy₁⟩ := hlt_cov m hmK hmx
  exact not_lt_of_ge (Finset.le_sup' Subtype.val hy₁F₁) hmy₁

/-- For any compact subset $K$ of `HattoriSpace A`, the intersection of $K$ with the Sorgenfrey
locus `ofReal '' (Set.univ \ A)` is countable. -/
theorem countable_inter_ofReal_compl_of_isCompact {A : Set ℝ} {K : Set (HattoriSpace A)}
    (hK : IsCompact K) : (K ∩ ofReal '' (Set.univ \ A)).Countable := by
  let S : Set (HattoriSpace A) := K ∩ ofReal '' (Set.univ \ A)
  have hS_notMem : ∀ x : ↥S, x.1.toReal ∉ A := by
    intro x
    rcases x.2.2 with ⟨r, hr, hreq⟩
    simpa only [← hreq, toReal_ofReal] using hr.2
  choose δ hδ_pos hδ_disj using fun x : ↥S ↦
    exists_Ioo_left_disjoint_of_isCompact_of_notMem hK x.2.1 (hS_notMem x)
  choose q hq using fun x : ↥S ↦ exists_rat_btwn (sub_lt_self x.1.toReal (hδ_pos x))
  have hq_inj : Function.Injective q := by
    have haux : ∀ {x y : ↥S}, x.1 < y.1 → q x ≠ q y := by
      intro x y hxy hqeq
      have hq_lt : (q y : ℝ) < x.1.toReal := hqeq ▸ (hq x).2
      have h_gt : y.1.toReal - δ y < x.1.toReal := lt_trans (hq y).1 hq_lt
      have hx_mem : x.1 ∈ Set.Ioo (ofReal (y.1.toReal - δ y)) y.1 :=
        ⟨toReal_lt_toReal.mp h_gt, hxy⟩
      exact Set.disjoint_left.mp (hδ_disj y) x.2.1 hx_mem
    intro x y hqeq
    by_contra hne
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hlt | hgt
    · exact haux hlt hqeq
    · exact haux hgt hqeq.symm
  exact Set.countable_coe_iff.mp hq_inj.countable

/-- If `HattoriSpace A` is $\sigma$-compact, then $\mathbb{R} \setminus A$ is countable. -/
theorem countable_compl_of_sigmaCompactSpace {A : Set ℝ} [SigmaCompactSpace (HattoriSpace A)] :
    (Set.univ \ A).Countable := by
  obtain ⟨K, hKc, hKcov⟩ := SigmaCompactSpace.exists_compact_covering (X := HattoriSpace A)
  have himg_eq : ofReal (A := A) '' (Set.univ \ A) =
      ⋃ n, K n ∩ ofReal (A := A) '' (Set.univ \ A) := by
    rw [← Set.iUnion_inter, hKcov, Set.univ_inter]
  have himg_cnt : (ofReal (A := A) '' (Set.univ \ A)).Countable := by
    rw [himg_eq]
    exact Set.countable_iUnion fun n ↦ countable_inter_ofReal_compl_of_isCompact (hKc n)
  rw [← image_toReal_image_ofReal (A := A) (Set.univ \ A)]
  exact himg_cnt.image toReal

/-- If `HattoriSpace A` is $\sigma$-compact, then $\mathbb{R} \setminus A$ is nowhere dense in the
Euclidean real line $\mathbb{R}$. -/
theorem isNowhereDense_compl_of_sigmaCompactSpace {A : Set ℝ}
    [SigmaCompactSpace (HattoriSpace A)] : IsNowhereDense (Set.univ \ A) := by
  change interior (closure (Set.univ \ A)) = ∅
  by_contra hne
  let U : Set ℝ := interior (closure (Set.univ \ A))
  have hU_open : IsOpen U := isOpen_interior
  have : Nonempty ↥U := (Set.nonempty_iff_ne_empty.mpr hne).to_subtype
  have : BaireSpace ↥U := hU_open.baireSpace
  obtain ⟨K, hKc, hKcov⟩ := SigmaCompactSpace.exists_compact_covering (X := HattoriSpace A)
  let F : ℕ → Set ℝ := fun n ↦ toReal '' K n
  have hFc : ∀ n, IsClosed ((Subtype.val : ↥U → ℝ) ⁻¹' F n) := fun n ↦
    (((hKc n).image continuous_toReal).isClosed).preimage continuous_subtype_val
  have hFcov : (⋃ n, (Subtype.val : ↥U → ℝ) ⁻¹' F n) = Set.univ := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    have hu : ofReal (A := A) u.1 ∈ ⋃ n, K n := hKcov.symm ▸ Set.mem_univ _
    rcases Set.mem_iUnion.mp hu with ⟨n, hn⟩
    exact ⟨n, ofReal u.1, hn, rfl⟩
  obtain ⟨n, w, hw⟩ := nonempty_interior_of_iUnion_of_closed hFc hFcov
  let V : Set ℝ := (Subtype.val : ↥U → ℝ) '' interior ((Subtype.val : ↥U → ℝ) ⁻¹' F n)
  have hV_open : IsOpen V := hU_open.isOpenMap_subtype_val _ isOpen_interior
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV_open w.1 ⟨w, hw, rfl⟩
  let p : ℝ := w.1 - r
  let q : ℝ := w.1 + r
  have hpq_V : Set.Ioo p q ⊆ V := by
    simpa only [Real.ball_eq_Ioo, p, q] using hball
  have hpq_K : Set.Ioo (ofReal (A := A) p) (ofReal q) ⊆ K n := by
    intro z hz
    have hzF : z.toReal ∈ F n := by
      rcases hpq_V hz with ⟨u, hu, hu_eq⟩
      have huF : u ∈ (Subtype.val : ↥U → ℝ) ⁻¹' F n := interior_subset hu
      exact hu_eq ▸ huF
    rcases hzF with ⟨k, hk, hkeq⟩
    exact toReal_injective hkeq ▸ hk
  have hw_cl : w.1 ∈ closure (Set.univ \ A) := interior_subset w.2
  have hw_pq : w.1 ∈ Set.Ioo p q := ⟨by dsimp [p]; linarith, by dsimp [q]; linarith⟩
  obtain ⟨y, hy_pq, hy_compl⟩ := mem_closure_iff.mp hw_cl (Set.Ioo p q) _root_.isOpen_Ioo hw_pq
  have hyK : ofReal (A := A) y ∈ K n := hpq_K hy_pq
  obtain ⟨δ, hδ, hdisj⟩ :=
    exists_Ioo_left_disjoint_of_isCompact_of_notMem (hKc n) hyK hy_compl.2
  let z : ℝ := max ((p + y) / 2) (y - δ / 2)
  have hpy : p < y := hy_pq.1
  have hyq : y < q := hy_pq.2
  have hpz : p < z := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hzy : z < y := max_lt (by linarith) (by linarith)
  have hzK : ofReal (A := A) z ∈ K n := hpq_K ⟨hpz, lt_trans hzy hyq⟩
  have hyδz : y - δ < z := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hzIoo : ofReal (A := A) z ∈ Set.Ioo (ofReal (y - δ)) (ofReal y) := by
    refine ⟨?_, toReal_lt_toReal.mp hzy⟩
    rw [← toReal_lt_toReal, toReal_ofReal, toReal_ofReal]
    exact hyδz
  exact Set.disjoint_left.mp hdisj hzK hzIoo

/-- If `HattoriSpace A` is $\sigma$-compact, then the image of $\mathbb{R} \setminus A$ is nowhere
dense in `HattoriSpace A`. -/
theorem isNowhereDense_ofReal_compl_of_sigmaCompactSpace {A : Set ℝ}
    [SigmaCompactSpace (HattoriSpace A)] :
    IsNowhereDense (ofReal (A := A) '' (Set.univ \ A)) :=
  isNowhereDense_ofReal_image_iff.mpr isNowhereDense_compl_of_sigmaCompactSpace

/-- If `HattoriSpace A` is $\sigma$-compact, then $\mathbb{R} \setminus A$ is countable and its
image in `HattoriSpace A` is nowhere dense. -/
theorem countable_and_isNowhereDense_of_sigmaCompactSpace {A : Set ℝ}
    [SigmaCompactSpace (HattoriSpace A)] :
    (Set.univ \ A).Countable ∧ IsNowhereDense (ofReal (A := A) '' (Set.univ \ A)) :=
  ⟨countable_compl_of_sigmaCompactSpace, isNowhereDense_ofReal_compl_of_sigmaCompactSpace⟩

/-! ### Sufficient conditions for $\sigma$-compactness of $H(A)$ -/

private lemma isSigmaCompact_ofReal_image_iff_of_subset {A B : Set ℝ} (hB : B ⊆ A) :
    IsSigmaCompact (ofReal (A := A) '' B) ↔ IsSigmaCompact B := by
  let e := subspaceHomeomorphRealOfSubset hB
  rw [isSigmaCompact_iff_isSigmaCompact_univ, e.isEmbedding.isSigmaCompact_iff,
    Set.image_univ_of_surjective e.surjective, ← isSigmaCompact_iff_isSigmaCompact_univ]

/-- If $\mathbb{R} \setminus A$ is countable and a $G_\delta$-subset of $\mathbb{R}$, then
`HattoriSpace A` is $\sigma$-compact. -/
theorem sigmaCompactSpace_of_countable_isGδ {A : Set ℝ} (hcnt : (Set.univ \ A).Countable)
    (hg : IsGδ (Set.univ \ A)) : SigmaCompactSpace (HattoriSpace A) := by
  have hA_Fσ : Descriptive.IsBoldfaceSigma0 2 A := by
    rw [← Descriptive.isBoldfacePi0_compl_iff, Descriptive.isBoldfacePi0_two_iff_isGδ]
    exact Set.compl_eq_univ_sdiff A ▸ hg
  have hA_sigma : IsSigmaCompact (ofReal (A := A) '' A) :=
    (isSigmaCompact_ofReal_image_iff_of_subset Set.Subset.rfl).mpr
      (isSigmaCompact_of_isBoldfaceSigma0_two hA_Fσ)
  have hB_sigma : IsSigmaCompact (ofReal (A := A) '' (Set.univ \ A)) :=
    isSigmaCompact_of_countable (hcnt.image ofReal)
  refine isSigmaCompact_univ_iff.mp ?_
  have huniv : (Set.univ : Set (HattoriSpace A)) =
      ofReal (A := A) '' A ∪ ofReal (A := A) '' (Set.univ \ A) := by
    rw [← Set.image_union, Set.union_sdiff_self, Set.union_univ,
      Set.image_univ_of_surjective ofReal_bijective.2]
  rw [huniv]
  exact isSigmaCompact_union hA_sigma hB_sigma

/-- If $\mathbb{R} \setminus A$ is countable and closed in $\mathbb{R}$, then `HattoriSpace A` is
$\sigma$-compact. -/
theorem sigmaCompactSpace_of_countable_isClosed {A : Set ℝ} (hcnt : (Set.univ \ A).Countable)
    (hcl : IsClosed (Set.univ \ A)) : SigmaCompactSpace (HattoriSpace A) :=
  sigmaCompactSpace_of_countable_isGδ hcnt hcl.isGδ

/-- If $\mathbb{R} \setminus A$ is countable and scattered in the Euclidean topology on
$\mathbb{R}$, then `HattoriSpace A` is $\sigma$-compact. -/
theorem sigmaCompactSpace_of_countable_isScatteredSpace {A : Set ℝ}
    (hcnt : (Set.univ \ A).Countable)
    (hscat : TopologicalSpace.IsScatteredSpace ↥(Set.univ \ A)) :
    SigmaCompactSpace (HattoriSpace A) :=
  sigmaCompactSpace_of_countable_isGδ hcnt (isGδ_of_isScatteredSpace_real hscat)

/-! ### Characterizations of $\sigma$-compact Hattori spaces -/

private lemma isClosed_ofReal_closure_compl (A : Set ℝ) :
    IsClosed (ofReal (A := A) '' closure (Set.univ \ A)) := by
  have heq : ofReal (A := A) '' closure (Set.univ \ A) = toReal ⁻¹' closure (Set.univ \ A) := by
    ext x
    exact ⟨by rintro ⟨r, hr, rfl⟩; exact hr, fun hx ↦ ⟨x.toReal, hx, ofReal_toReal x⟩⟩
  rw [heq]
  exact isClosed_closure.preimage continuous_toReal

private lemma sigmaCompactSpace_of_isSigmaCompact_closure {A : Set ℝ}
    (h : IsSigmaCompact (closure (ofReal (A := A) '' (Set.univ \ A)))) :
    SigmaCompactSpace (HattoriSpace A) := by
  let F : Set (HattoriSpace A) := closure (ofReal (A := A) '' (Set.univ \ A))
  let U : Set (HattoriSpace A) := Fᶜ
  have hU_open : IsOpen U := isClosed_closure.isOpen_compl
  have hUA : toReal '' U ⊆ A := by
    rintro _ ⟨x, hxU, rfl⟩
    by_contra hxA
    have hxB : x ∈ ofReal (A := A) '' (Set.univ \ A) :=
      ⟨x.toReal, ⟨Set.mem_univ _, hxA⟩, ofReal_toReal x⟩
    exact hxU (subset_closure hxB)
  have hU_real_open : IsOpen (toReal '' U) := by
    rw [Metric.isOpen_iff]
    rintro _ ⟨x, hxU, rfl⟩
    have hxA : x.toReal ∈ A := hUA ⟨x, hxU, rfl⟩
    obtain ⟨ε, hε, hsub⟩ := (hasBasis_nhds_of_mem hxA).mem_iff.mp (hU_open.mem_nhds hxU)
    refine ⟨ε, hε, ?_⟩
    rw [Real.ball_eq_Ioo]
    intro r hr
    exact ⟨ofReal r, hsub hr, rfl⟩
  have hU_Fσ : Descriptive.IsBoldfaceSigma0 2 (toReal '' U) := by
    rw [← Descriptive.isBoldfacePi0_compl_iff, Descriptive.isBoldfacePi0_two_iff_isGδ]
    exact hU_real_open.isClosed_compl.isGδ
  have hU_sigma : IsSigmaCompact U := by
    rw [← image_ofReal_image_toReal U]
    exact (isSigmaCompact_ofReal_image_iff_of_subset hUA).mpr
      (isSigmaCompact_of_isBoldfaceSigma0_two hU_Fσ)
  refine isSigmaCompact_univ_iff.mp ?_
  rw [← Set.union_compl_self F]
  exact isSigmaCompact_union h hU_sigma

/-- `HattoriSpace A` is $\sigma$-compact if and only if there exist a $\sigma$-compact subset $D$
and a closed subset $C$ of `HattoriSpace A` with $\mathbb{R} \setminus A \subseteq C \subseteq
D$. -/
theorem sigmaCompactSpace_iff_exists_isSigmaCompact_and_isClosed {A : Set ℝ} :
    SigmaCompactSpace (HattoriSpace A) ↔
      ∃ D C : Set (HattoriSpace A),
        IsSigmaCompact D ∧ IsClosed C ∧ ofReal '' (Set.univ \ A) ⊆ C ∧ C ⊆ D := by
  constructor
  · intro h
    exact ⟨Set.univ, Set.univ, h.isSigmaCompact_univ, isClosed_univ, Set.subset_univ _,
      Set.Subset.rfl⟩
  · rintro ⟨D, C, hD, hC, hBC, hCD⟩
    have hC_sigma : IsSigmaCompact C := hD.of_isClosed_subset hC hCD
    exact sigmaCompactSpace_of_isSigmaCompact_closure
      (hC_sigma.of_isClosed_subset isClosed_closure (closure_minimal hBC hC))

/-- `HattoriSpace A` is $\sigma$-compact if and only if there exists a closed $\sigma$-compact
subset $C$ of `HattoriSpace A` containing $\mathbb{R} \setminus A$. -/
theorem sigmaCompactSpace_iff_exists_isClosed_isSigmaCompact {A : Set ℝ} :
    SigmaCompactSpace (HattoriSpace A) ↔
      ∃ C : Set (HattoriSpace A), IsClosed C ∧ IsSigmaCompact C ∧ ofReal '' (Set.univ \ A) ⊆ C := by
  constructor
  · intro h
    exact ⟨Set.univ, isClosed_univ, h.isSigmaCompact_univ, Set.subset_univ _⟩
  · rintro ⟨C, hC_closed, hC_sigma, hBC⟩
    exact sigmaCompactSpace_of_isSigmaCompact_closure
      (hC_sigma.of_isClosed_subset isClosed_closure (closure_minimal hBC hC_closed))

/-- `HattoriSpace A` is $\sigma$-compact if and only if the Euclidean closure of
$\mathbb{R} \setminus A$, embedded via `ofReal`, is $\sigma$-compact in `HattoriSpace A`. -/
theorem sigmaCompactSpace_iff_isSigmaCompact_ofReal_closure {A : Set ℝ} :
    SigmaCompactSpace (HattoriSpace A) ↔
      IsSigmaCompact (ofReal (A := A) '' closure (Set.univ \ A)) := by
  constructor
  · intro h
    exact h.isSigmaCompact_univ.of_isClosed_subset (isClosed_ofReal_closure_compl A)
      (Set.subset_univ _)
  · intro h
    exact sigmaCompactSpace_iff_exists_isClosed_isSigmaCompact.mpr
      ⟨ofReal (A := A) '' closure (Set.univ \ A), isClosed_ofReal_closure_compl A, h,
        Set.image_mono subset_closure⟩

/-- `HattoriSpace A` is $\sigma$-compact if and only if the closure of $\mathbb{R} \setminus A$ in
`HattoriSpace A` is $\sigma$-compact in `HattoriSpace A`. -/
theorem sigmaCompactSpace_iff_isSigmaCompact_closure {A : Set ℝ} :
    SigmaCompactSpace (HattoriSpace A) ↔
      IsSigmaCompact (closure (ofReal (A := A) '' (Set.univ \ A))) :=
  ⟨fun h ↦ h.isSigmaCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _),
    sigmaCompactSpace_of_isSigmaCompact_closure⟩

/-- Five equivalent characterizations for `HattoriSpace A` to be $\sigma$-compact in terms of
closed and $\sigma$-compact supersets and the Euclidean and Hattori closures of
$\mathbb{R} \setminus A$. -/
theorem tfae_sigmaCompactSpace (A : Set ℝ) :
    List.TFAE
      [ (∃ D C : Set (HattoriSpace A),
          IsSigmaCompact D ∧ IsClosed C ∧ ofReal '' (Set.univ \ A) ⊆ C ∧ C ⊆ D),
        (∃ C : Set (HattoriSpace A),
          IsClosed C ∧ IsSigmaCompact C ∧ ofReal '' (Set.univ \ A) ⊆ C),
        IsSigmaCompact (ofReal (A := A) '' closure (Set.univ \ A)),
        IsSigmaCompact (closure (ofReal (A := A) '' (Set.univ \ A))),
        SigmaCompactSpace (HattoriSpace A) ] := by
  refine List.tfae_of_forall (b := SigmaCompactSpace (HattoriSpace A)) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact sigmaCompactSpace_iff_exists_isSigmaCompact_and_isClosed.symm
  · exact sigmaCompactSpace_iff_exists_isClosed_isSigmaCompact.symm
  · exact sigmaCompactSpace_iff_isSigmaCompact_ofReal_closure.symm
  · exact sigmaCompactSpace_iff_isSigmaCompact_closure.symm
  · exact Iff.rfl

end HattoriSpace

end Papers.arxiv_2309_11990
