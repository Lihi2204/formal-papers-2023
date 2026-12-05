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
public import PaperLib.Topology.Cardinal.Tightness
public import PaperLib.Topology.Order.SorgenfreyLine
public import PaperLib.Topology.TopologicalSpace.SimpleExtension.MaximalConnected
public import Mathlib.Topology.Instances.CantorSet

/-!
# Separating Counterexamples for $\alpha$-Hurewicz, $\theta$-Hurewicz, and Semi-Hurewicz Spaces

This module formalizes the separating examples of Section 2 (Examples 2.2, 2.3, and 2.4, lines
132--145) of Kumar, Mittal, and Tyagi, *On $\theta$-Hurewicz and $\alpha$-Hurewicz Topological
spaces* (`arXiv:2307.00487v1`), distinguishing $\alpha$-compactness, $\theta$-compactness,
semi-Hurewicz, $\alpha$-Hurewicz, Hurewicz, $\theta$-Hurewicz, and mildly Hurewicz spaces across
cocountable spaces, discrete spaces, the Euclidean real line $\mathbb{R}$, the Sorgenfrey line,
three-set topologies $\tau = \{\emptyset, A, X\}$, and uncountable particular point spaces.

## Main declarations

- `IsAlphaCompactSpace.isAlphaHurewiczSpace`, `isSemiHurewiczSpace_cocountableTopology`,
  `isAlphaHurewiczSpace_cocountableTopology`, `not_compactSpace_cocountableTopology_real`,
  `not_isAlphaCompactSpace_cocountableTopology_real` — Example 2.2 (1).
- `IsThetaCompactSpace.isThetaHurewiczSpace`, `isThetaHurewiczSpace_nat`,
  `not_isThetaCompactSpace_nat` — Example 2.2 (2).
- `isHurewiczSpace_real`, `isMildlyHurewiczSpace_real`, `interior_cantorSet_eq_empty`,
  `not_isSemiHurewiczSpace_real` — Example 2.2 (3).
- `not_isMildlyHurewiczSpace_sorgenfreyLine`, `not_isThetaHurewiczSpace_sorgenfreyLine`,
  `not_isHurewiczSpace_sorgenfreyLine`, `not_isAlphaHurewiczSpace_sorgenfreyLine` — Example 2.2 (4).
- `threeSetTopology`, `isOpen_threeSetTopology_iff`, `isHurewiczSpace_threeSetTopology`,
  `isMildlyHurewiczSpace_threeSetTopology`, `isAlphaOpen_union_singleton_threeSetTopology`,
  `not_isAlphaHurewiczSpace_threeSetTopology`, `not_isSemiHurewiczSpace_threeSetTopology` —
  Example 2.3.
- `not_lindelofSpace_particularPoint`, `not_isHurewiczSpace_particularPoint`,
  `closure_particularPoint_of_isOpen_nonempty`, `isThetaOpen_particularPoint_iff`,
  `isThetaHurewiczSpace_particularPoint` — Example 2.4.

## Source correspondence

- Source file —
  `ON_theta-HUREWICZ_AND_alpha-HUREWICZ_TOPOLOGICAL_SPACES.tex`
  (`arXiv:2307.00487v1`)
- Section 2 Example 2.2 (lines 132--138) — `IsAlphaCompactSpace.isAlphaHurewiczSpace`,
  `isSemiHurewiczSpace_cocountableTopology`, `not_isAlphaCompactSpace_cocountableTopology_real`,
  `IsThetaCompactSpace.isThetaHurewiczSpace`, `isThetaHurewiczSpace_nat`,
  `not_isThetaCompactSpace_nat`, `isHurewiczSpace_real`, `not_isSemiHurewiczSpace_real`,
  `not_isMildlyHurewiczSpace_sorgenfreyLine`, `not_isHurewiczSpace_sorgenfreyLine`,
  `not_isAlphaHurewiczSpace_sorgenfreyLine`.
- Section 2 Example 2.3 (lines 141--142) — `threeSetTopology`, `isHurewiczSpace_threeSetTopology`,
  `isAlphaOpen_union_singleton_threeSetTopology`, `not_isAlphaHurewiczSpace_threeSetTopology`.
- Section 2 Example 2.4 (lines 143--145) — `not_lindelofSpace_particularPoint`,
  `not_isHurewiczSpace_particularPoint`, `isThetaOpen_particularPoint_iff`,
  `isThetaHurewiczSpace_particularPoint`.

## Formalization notes

In Example 2.3, the tacit nonemptiness condition `A.Nonempty` is included so that
$\overline{A} = X$ and each $A \cup \{p\}$ is $\alpha$-open.
-/

public section

namespace Papers.arxiv_2307_00487

open Filter PaperLib.TopologicalSpace Set TopologicalSpace Topology

/-! ### Section 2: Example 2.2 (1), (2), (3) -/

section Example2_2_Parts1To3

/-- Example 2.2 (1): Every $\alpha$-compact space is $\alpha$-Hurewicz. -/
theorem IsAlphaCompactSpace.isAlphaHurewiczSpace {X : Type*} [TopologicalSpace X]
    (hX : IsAlphaCompactSpace X) : IsAlphaHurewiczSpace X := by
  classical
  rw [isAlphaCompactSpace_iff] at hX
  rw [isAlphaHurewiczSpace_iff]
  intro 𝒜 h𝒜
  choose ℬ hℬsub hℬfin hℬcov using fun k ↦ hX (𝒜 k) (h𝒜 k).1 (h𝒜 k).2
  exact ⟨ℬ, fun k ↦ ⟨hℬsub k, hℬfin k⟩,
    fun x ↦ Filter.Eventually.of_forall fun k ↦ (hℬcov k).symm ▸ mem_univ x⟩

private lemma countable_compl_of_isSemiOpen_cocountableTopology {X : Type*} {A : Set X}
    (hA : @IsSemiOpen X (cocountableTopology X) A) (hAne : A.Nonempty) : Aᶜ.Countable := by
  let _ : TopologicalSpace X := cocountableTopology X
  have hIntNe : (interior A).Nonempty := by
    by_contra hEmpty
    rw [not_nonempty_iff_eq_empty] at hEmpty
    have hsub : A ⊆ ∅ := by simpa only [hEmpty, closure_empty] using isSemiOpen_iff.mp hA
    exact hAne.ne_empty (subset_empty_iff.mp hsub)
  have hOpen : @IsOpen X (cocountableTopology X) (interior A) := isOpen_interior
  rcases isOpen_cocountableTopology_iff.mp hOpen with hEq | hCnt
  · exact False.elim (hIntNe.ne_empty hEq)
  · exact hCnt.mono (compl_subset_compl.mpr interior_subset)

/-- Every space equipped with the cocountable topology is semi-Hurewicz. -/
theorem isSemiHurewiczSpace_cocountableTopology (X : Type*) :
    @IsSemiHurewiczSpace X (cocountableTopology X) := by
  classical
  let _ : TopologicalSpace X := cocountableTopology X
  rw [isSemiHurewiczSpace_iff]
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · exact fun _ _ ↦ ⟨fun _ ↦ ∅, fun _ ↦ ⟨empty_subset _, finite_empty⟩, fun x ↦ isEmptyElim x⟩
  · obtain ⟨x₀⟩ := hNe
    intro 𝒜 h𝒜
    choose A hA𝒜 hxA using fun (k : ℕ) (x : X) ↦ mem_sUnion.mp ((h𝒜 k).2.symm ▸ mem_univ x)
    let S : Set X := ⋃ k : ℕ, (A k x₀)ᶜ
    have hS_cnt : S.Countable := countable_iUnion fun k ↦
      countable_compl_of_isSemiOpen_cocountableTopology ((h𝒜 k).1 _ (hA𝒜 k x₀)) ⟨x₀, hxA k x₀⟩
    by_cases hSne : S.Nonempty
    · have : Countable S := hS_cnt.to_subtype
      have : Nonempty S := hSne.to_subtype
      obtain ⟨e, he⟩ := exists_surjective_nat S
      let ℬ : ℕ → Set (Set X) := fun k ↦
        insert (A k x₀) ((Finset.range (k + 1)).image fun i ↦ A k (e i).1)
      refine ⟨ℬ, fun k ↦ ⟨?_, (Finset.finite_toSet _).insert _⟩, fun x ↦ ?_⟩
      · rintro U (rfl | hU)
        · exact hA𝒜 k x₀
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU; exact hA𝒜 k (e i).1
      · by_cases hxS : x ∈ S
        · obtain ⟨i, hi⟩ := he ⟨x, hxS⟩
          have hval : (e i).1 = x := congrArg Subtype.val hi
          refine eventually_atTop.mpr ⟨i, fun k hk ↦ mem_sUnion.mpr ⟨A k x, ?_, hxA k x⟩⟩
          exact mem_insert_of_mem (A k x₀) (Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), by rw [hval]⟩))
        · refine Filter.Eventually.of_forall fun k ↦ mem_sUnion.mpr ⟨A k x₀, mem_insert _ _, ?_⟩
          by_contra hxnot
          exact hxS (mem_iUnion.mpr ⟨k, hxnot⟩)
    · rw [not_nonempty_iff_eq_empty] at hSne
      refine ⟨fun k ↦ {A k x₀}, fun k ↦ ⟨singleton_subset_iff.mpr (hA𝒜 k x₀),
        finite_singleton _⟩, fun x ↦ Filter.Eventually.of_forall fun k ↦ ?_⟩
      rw [sUnion_singleton]
      by_contra hxnot
      have hxS : x ∈ S := mem_iUnion.mpr ⟨k, hxnot⟩
      rw [hSne] at hxS
      exact hxS

/-- Every space equipped with the cocountable topology is $\alpha$-Hurewicz. -/
theorem isAlphaHurewiczSpace_cocountableTopology (X : Type*) :
    @IsAlphaHurewiczSpace X (cocountableTopology X) :=
  @IsSemiHurewiczSpace.isAlphaHurewiczSpace X (cocountableTopology X)
    (isSemiHurewiczSpace_cocountableTopology X)

/-- The real line equipped with the cocountable topology is not compact. -/
theorem not_compactSpace_cocountableTopology_real :
    ¬ @CompactSpace ℝ (cocountableTopology ℝ) := by
  let _ : TopologicalSpace ℝ := cocountableTopology ℝ
  intro hcomp
  let U : ℕ → Set ℝ := fun n ↦ ((Nat.cast : ℕ → ℝ) '' Ici n)ᶜ
  have hUo : ∀ n, @IsOpen ℝ (cocountableTopology ℝ) (U n) := fun n ↦ by
    rw [isOpen_cocountableTopology_iff, compl_compl]
    exact Or.inr ((to_countable (Ici n)).image _)
  have hUcov : (univ : Set ℝ) ⊆ ⋃ n : ℕ, U n := fun x _ ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt x
    refine mem_iUnion.mpr ⟨n, ?_⟩
    rintro ⟨m, hm, rfl⟩
    linarith [(Nat.cast_le (α := ℝ)).mpr hm]
  obtain ⟨t, ht⟩ :=
    (@CompactSpace.isCompact_univ ℝ (cocountableTopology ℝ) hcomp).elim_finite_subcover U hUo hUcov
  let N : ℕ := t.sup id + 1
  obtain ⟨n, hnt, hUn⟩ := mem_iUnion₂.mp (ht (mem_univ (N : ℝ)))
  exact hUn ⟨N, Nat.le_succ_of_le (Finset.le_sup (f := id) hnt), rfl⟩

/-- Example 2.2 (1): The real line equipped with the cocountable topology is $\alpha$-Hurewicz
but not $\alpha$-compact. -/
theorem not_isAlphaCompactSpace_cocountableTopology_real :
    ¬ @IsAlphaCompactSpace ℝ (cocountableTopology ℝ) :=
  fun h ↦ not_compactSpace_cocountableTopology_real
    (@IsAlphaCompactSpace.compactSpace ℝ (cocountableTopology ℝ) h)

/-- Example 2.2 (2): Every $\theta$-compact space is $\theta$-Hurewicz. -/
theorem IsThetaCompactSpace.isThetaHurewiczSpace {X : Type*} [TopologicalSpace X]
    (hX : IsThetaCompactSpace X) : IsThetaHurewiczSpace X := by
  classical
  rw [isThetaCompactSpace_iff] at hX
  rw [isThetaHurewiczSpace_iff]
  intro 𝒜 h𝒜
  choose ℬ hℬsub hℬfin hℬcov using fun k ↦ hX (𝒜 k) (h𝒜 k).1 (h𝒜 k).2
  exact ⟨ℬ, fun k ↦ ⟨hℬsub k, hℬfin k⟩,
    fun x ↦ Filter.Eventually.of_forall fun k ↦ (hℬcov k).symm ▸ mem_univ x⟩

/-- Example 2.2 (2): The countably infinite discrete space $\mathbb{N}$ is $\theta$-Hurewicz. -/
theorem isThetaHurewiczSpace_nat : IsThetaHurewiczSpace ℕ :=
  isThetaHurewiczSpace_of_countable

/-- Example 2.2 (2): The countably infinite discrete space $\mathbb{N}$ is not $\theta$-compact,
witnessed by the $\theta$-open singleton cover $\{\{n\} \mid n \in \mathbb{N}\}$. -/
theorem not_isThetaCompactSpace_nat : ¬ IsThetaCompactSpace ℕ := by
  rw [isThetaCompactSpace_iff]
  intro h
  let 𝒜 : Set (Set ℕ) := range fun n : ℕ ↦ ({n} : Set ℕ)
  have h𝒜 : ∀ A ∈ 𝒜, IsThetaOpen A := by
    rintro _ ⟨n, rfl⟩; exact isThetaOpen_of_isClopen (isClopen_discrete _)
  obtain ⟨ℬ, hℬsub, hℬfin, hℬcov⟩ := h 𝒜 h𝒜 (by ext n; simp [𝒜])
  have hUnivFin : (univ : Set ℕ).Finite := by
    rw [← hℬcov]
    refine hℬfin.sUnion fun B hB ↦ ?_
    obtain ⟨n, rfl⟩ := hℬsub hB; exact finite_singleton n
  exact infinite_univ hUnivFin

/-- Example 2.2 (3): The real line $\mathbb{R}$ with the Euclidean topology has the Hurewicz
property. -/
theorem isHurewiczSpace_real : IsHurewiczSpace ℝ :=
  isHurewiczSpace_of_sigmaCompactSpace

/-- The real line $\mathbb{R}$ with the Euclidean topology is mildly Hurewicz. -/
theorem isMildlyHurewiczSpace_real : IsMildlyHurewiczSpace ℝ :=
  isHurewiczSpace_real.isThetaHurewiczSpace.isMildlyHurewiczSpace

/-- The interior of the ternary Cantor set in $\mathbb{R}$ is empty. -/
theorem interior_cantorSet_eq_empty : interior cantorSet = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  rw [Real.ball_eq_Ioo] at hball
  let y : ℝ := x + ε / 2
  have hxI : x ∈ Ioo (x - ε) (x + ε) := ⟨by linarith, by linarith⟩
  have hyI : y ∈ Ioo (x - ε) (x + ε) := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  have hxy : (⟨x, hball hxI⟩ : cantorSet) = ⟨y, hball hyI⟩ := by
    apply cantorSetHomeomorphNatToBool.injective
    ext n
    let fn : cantorSet → Bool := fun c ↦ cantorSetHomeomorphNatToBool c n
    have hfn_cont : Continuous fn :=
      (continuous_apply n).comp cantorSetHomeomorphNatToBool.continuous
    let b : Bool := fn ⟨x, hball hxI⟩
    obtain ⟨U₀, hU₀_open, hU₀_eq⟩ :=
      isOpen_induced_iff.mp ((isOpen_discrete {b}).preimage hfn_cont)
    obtain ⟨V₀, hV₀_open, hV₀_eq⟩ :=
      isOpen_induced_iff.mp ((isOpen_discrete {b}ᶜ).preimage hfn_cont)
    have hxU₀ : x ∈ U₀ := by
      change (⟨x, hball hxI⟩ : cantorSet) ∈ Subtype.val ⁻¹' U₀
      rw [hU₀_eq]; exact mem_singleton b
    by_contra hne_b
    have hyV₀ : y ∈ V₀ := by
      change (⟨y, hball hyI⟩ : cantorSet) ∈ Subtype.val ⁻¹' V₀
      rw [hV₀_eq]; exact fun h : fn ⟨y, hball hyI⟩ = b ↦ hne_b h.symm
    have hcov : Ioo (x - ε) (x + ε) ⊆ U₀ ∪ V₀ := fun z hz ↦ by
      by_cases hzb : fn ⟨z, hball hz⟩ = b
      · left; change (⟨z, hball hz⟩ : cantorSet) ∈ Subtype.val ⁻¹' U₀; rwa [hU₀_eq]
      · right; change (⟨z, hball hz⟩ : cantorSet) ∈ Subtype.val ⁻¹' V₀; rwa [hV₀_eq]
    obtain ⟨z, hzI, hzU₀, hzV₀⟩ :=
      isPreconnected_Ioo U₀ V₀ hU₀_open hV₀_open hcov ⟨x, hxI, hxU₀⟩ ⟨y, hyI, hyV₀⟩
    have hzU : (⟨z, hball hzI⟩ : cantorSet) ∈ fn ⁻¹' {b} := hU₀_eq ▸ hzU₀
    have hzV : (⟨z, hball hzI⟩ : cantorSet) ∈ fn ⁻¹' {b}ᶜ := hV₀_eq ▸ hzV₀
    exact hzV hzU
  have hval : x = y := congrArg Subtype.val hxy
  dsimp [y] at hval; linarith

/-- The function space $\mathbb{N} \to \mathrm{Bool}$ is uncountable. -/
theorem not_countable_nat_to_bool : ¬ Countable (ℕ → Bool) := by
  intro hcnt
  have : Nonempty (ℕ → Bool) := ⟨fun _ ↦ false⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := he (fun k ↦ !(e k k))
  have hdiag : e n n = !(e n n) := congrFun hn n
  revert hdiag; cases e n n <;> decide

/-- Example 2.2 (3): The real line $\mathbb{R}$ with the Euclidean topology is not semi-Hurewicz. -/
theorem not_isSemiHurewiczSpace_real : ¬ IsSemiHurewiczSpace ℝ := by
  rw [isSemiHurewiczSpace_iff]
  intro h
  have hcl : closure cantorSetᶜ = (univ : Set ℝ) := by
    rw [closure_compl, interior_cantorSet_eq_empty, compl_empty]
  let A : cantorSet → Set ℝ := fun x ↦ cantorSetᶜ ∪ {(x : ℝ)}
  have hA_semi : ∀ x : cantorSet, IsSemiOpen (A x) := fun x ↦
    isSemiOpen_iff_exists_isOpen.mpr ⟨cantorSetᶜ, isClosed_cantorSet.isOpen_compl,
      subset_union_left, by rw [hcl]; exact subset_univ _⟩
  let 𝒜 : Set (Set ℝ) := range A
  have h𝒜_cov : ⋃₀ 𝒜 = univ := eq_univ_iff_forall.mpr fun y ↦ by
    by_cases hy : y ∈ cantorSet
    · exact mem_sUnion.mpr ⟨A ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, Or.inr rfl⟩
    · exact mem_sUnion.mpr ⟨A ⟨0, zero_mem_cantorSet⟩, ⟨⟨0, zero_mem_cantorSet⟩, rfl⟩, Or.inl hy⟩
  obtain ⟨ℬ, hℬ, hevt⟩ := h (fun _ ↦ 𝒜) fun _ ↦ ⟨forall_mem_range.mpr hA_semi, h𝒜_cov⟩
  have hfin_inter : ∀ k, (cantorSet ∩ ⋃₀ ℬ k).Finite := fun k ↦ by
    have hbi : (⋃ B ∈ ℬ k, cantorSet ∩ B).Finite :=
      (hℬ k).2.biUnion (t := fun B ↦ cantorSet ∩ B) fun B hB ↦ by
        obtain ⟨x, rfl⟩ := (hℬ k).1 hB
        have heq : cantorSet ∩ (cantorSetᶜ ∪ {(x : ℝ)}) = {(x : ℝ)} := by
          ext z; simp only [mem_inter_iff, mem_union, mem_compl_iff, mem_singleton_iff]
          exact ⟨fun ⟨hz, h⟩ ↦ h.resolve_left (not_not_intro hz),
            fun h ↦ ⟨h.symm ▸ x.2, Or.inr h⟩⟩
        exact heq ▸ finite_singleton (x : ℝ)
    exact hbi.subset fun z ⟨hz, B, hB, hzB⟩ ↦ mem_iUnion₂.mpr ⟨B, hB, hz, hzB⟩
  have hcnt : cantorSet.Countable :=
    (countable_iUnion fun k ↦ (hfin_inter k).countable).mono fun y hy ↦ by
      obtain ⟨k, hyk⟩ := (hevt y).exists; exact mem_iUnion.mpr ⟨k, hy, hyk⟩
  have : Countable cantorSet := hcnt.to_subtype
  exact not_countable_nat_to_bool cantorSetEquivNatToBool.symm.injective.countable

end Example2_2_Parts1To3

/-! ### Section 2: Example 2.2 (4) (Sorgenfrey line) -/

section Example2_2_SorgenfreyLine

private noncomputable def sLeft (a b : ℝ) (m : ℕ) : ℝ := b - (b - a) / (2 : ℝ) ^ m

private noncomputable def sRight (a b : ℝ) (m : ℕ) : ℝ := b - (b - a) / (2 : ℝ) ^ (m + 1)

private lemma sLeft_zero (a b : ℝ) : sLeft a b 0 = a := by simp [sLeft]

private lemma sLeft_lt_sRight {a b : ℝ} (hab : a < b) (m : ℕ) :
    sLeft a b m < sRight a b m := by
  dsimp [sLeft, sRight]
  have hpos : (0 : ℝ) < (b - a) / (2 : ℝ) ^ m := div_pos (sub_pos.mpr hab) (by positivity)
  rw [pow_succ, ← div_div]; linarith

private lemma sLeft_mono {a b : ℝ} (hab : a < b) : Monotone (sLeft a b) :=
  monotone_nat_of_le_succ fun m ↦ (sLeft_lt_sRight hab m).le

private lemma le_sLeft {a b : ℝ} (hab : a < b) (m : ℕ) : a ≤ sLeft a b m := by
  simpa only [sLeft_zero] using sLeft_mono hab (Nat.zero_le m)

private lemma sRight_lt {a b : ℝ} (hab : a < b) (m : ℕ) : sRight a b m < b := by
  dsimp [sRight]
  have hpos : (0 : ℝ) < (b - a) / (2 : ℝ) ^ (m + 1) := div_pos (sub_pos.mpr hab) (by positivity)
  linarith

private lemma disjoint_Ico_sLeft_sRight {a b : ℝ} (hab : a < b) {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (Ico (sLeft a b m) (sRight a b m)) (Ico (sLeft a b n) (sRight a b n)) := by
  rcases hmn.lt_or_gt with hlt | hgt
  · refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have hle : sRight a b m ≤ sLeft a b n := sLeft_mono hab hlt
    linarith [hx₁.2, hx₂.1]
  · refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have hle : sRight a b n ≤ sLeft a b m := sLeft_mono hab hgt
    linarith [hx₁.1, hx₂.2]

private lemma exists_mem_Ico_sLeft_sRight {a b x : ℝ} (hx : x ∈ Ico a b) :
    ∃ m : ℕ, x ∈ Ico (sLeft a b m) (sRight a b m) := by
  classical
  have hab : a < b := lt_of_le_of_lt hx.1 hx.2
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  have hex : ∃ m : ℕ, x < sRight a b m := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / (b - x))
    refine ⟨N, ?_⟩
    have hpow_nat : N < 2 ^ (N + 1) :=
      Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self N))
    have hpow : (N : ℝ) < (2 : ℝ) ^ (N + 1) := by exact_mod_cast hpow_nat
    have hmul : b - a < (2 : ℝ) ^ (N + 1) * (b - x) := (div_lt_iff₀ hbx).mp (hN.trans hpow)
    have hdiv2 : (b - a) / (2 : ℝ) ^ (N + 1) < b - x :=
      (div_lt_iff₀ (by positivity)).mpr (by linarith)
    dsimp [sRight]; linarith
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases h : Nat.find hex with _ | k
  · simpa only [sLeft_zero] using hx.1
  · exact not_lt.mp (Nat.find_min hex (h ▸ Nat.lt_succ_self k))

private noncomputable def treeInterval : ∀ k : ℕ, (Fin k → ℕ) → ℝ × ℝ
  | 0, _ => (0, 1)
  | k + 1, w =>
    let p := treeInterval k (fun i : Fin k ↦ w i.castSucc)
    (sLeft p.1 p.2 (w (Fin.last k)), sRight p.1 p.2 (w (Fin.last k)))

private lemma treeInterval_fst_lt_snd :
    ∀ (k : ℕ) (w : Fin k → ℕ), (treeInterval k w).1 < (treeInterval k w).2
  | 0, _ => zero_lt_one
  | k + 1, w => sLeft_lt_sRight (treeInterval_fst_lt_snd k (fun i ↦ w i.castSucc)) (w (Fin.last k))

private lemma treeInterval_subset_prev (k : ℕ) (w : Fin (k + 1) → ℕ) :
    Ico (treeInterval (k + 1) w).1 (treeInterval (k + 1) w).2 ⊆
      Ico (treeInterval k (fun i ↦ w i.castSucc)).1
        (treeInterval k (fun i ↦ w i.castSucc)).2 := by
  have hlt := treeInterval_fst_lt_snd k (fun i ↦ w i.castSucc)
  exact fun _ hx ↦ ⟨(le_sLeft hlt _).trans hx.1, hx.2.trans (sRight_lt hlt _)⟩

private lemma disjoint_treeInterval :
    ∀ (k : ℕ) {w₁ w₂ : Fin k → ℕ}, w₁ ≠ w₂ →
      Disjoint (Ico (treeInterval k w₁).1 (treeInterval k w₁).2)
        (Ico (treeInterval k w₂).1 (treeInterval k w₂).2)
  | 0, w₁, w₂, hne => False.elim (hne (Subsingleton.elim w₁ w₂))
  | k + 1, w₁, w₂, hne => by
    by_cases hinit : (fun i : Fin k ↦ w₁ i.castSucc) = (fun i : Fin k ↦ w₂ i.castSucc)
    · have hlast : w₁ (Fin.last k) ≠ w₂ (Fin.last k) := fun h ↦ hne <| by
        ext i; exact Fin.lastCases h (fun j ↦ congrFun hinit j) i
      dsimp only [treeInterval]; rw [hinit]
      exact disjoint_Ico_sLeft_sRight
        (treeInterval_fst_lt_snd k (fun i ↦ w₂ i.castSucc)) hlast
    · exact (disjoint_treeInterval k hinit).mono
        (treeInterval_subset_prev k w₁) (treeInterval_subset_prev k w₂)

private lemma exists_mem_treeInterval :
    ∀ (k : ℕ) {x : ℝ}, x ∈ Ico (0 : ℝ) 1 →
      ∃ w : Fin k → ℕ, x ∈ Ico (treeInterval k w).1 (treeInterval k w).2
  | 0, _, hx => ⟨Fin.elim0, hx⟩
  | k + 1, x, hx => by
    obtain ⟨w₀, hw₀⟩ := exists_mem_treeInterval k hx
    obtain ⟨m, hm⟩ := exists_mem_Ico_sLeft_sRight hw₀
    let w : Fin (k + 1) → ℕ := Fin.lastCases m w₀
    have hinit : (fun i : Fin k ↦ w i.castSucc) = w₀ := funext fun i ↦ Fin.lastCases_castSucc i
    have hlast : w (Fin.last k) = m := Fin.lastCases_last
    refine ⟨w, ?_⟩
    dsimp only [treeInterval]; rwa [hinit, hlast]

private def branchPrefix (s : ℕ → ℕ) (k : ℕ) : Fin k → ℕ := fun i ↦ s i.1

private noncomputable def branchLeft (s : ℕ → ℕ) (k : ℕ) : ℝ :=
  (treeInterval k (branchPrefix s k)).1

private noncomputable def branchRight (s : ℕ → ℕ) (k : ℕ) : ℝ :=
  (treeInterval k (branchPrefix s k)).2

private lemma branchLeft_lt_branchRight (s : ℕ → ℕ) (k : ℕ) :
    branchLeft s k < branchRight s k :=
  treeInterval_fst_lt_snd k (branchPrefix s k)

private lemma branchLeft_le_succ (s : ℕ → ℕ) (k : ℕ) :
    branchLeft s k ≤ branchLeft s (k + 1) :=
  le_sLeft (branchLeft_lt_branchRight s k) (s k)

private lemma branchRight_succ_lt (s : ℕ → ℕ) (k : ℕ) :
    branchRight s (k + 1) < branchRight s k :=
  sRight_lt (branchLeft_lt_branchRight s k) (s k)

private lemma branchLeft_mono (s : ℕ → ℕ) : Monotone (branchLeft s) :=
  monotone_nat_of_le_succ (branchLeft_le_succ s)

private lemma branchRight_anti (s : ℕ → ℕ) : Antitone (branchRight s) :=
  antitone_nat_of_succ_le fun k ↦ (branchRight_succ_lt s k).le

private lemma branchLeft_le_branchRight (s : ℕ → ℕ) (k m : ℕ) :
    branchLeft s k ≤ branchRight s m := by
  rcases le_total k m with hkm | hmk
  · exact (branchLeft_mono s hkm).trans (branchLeft_lt_branchRight s m).le
  · exact (branchLeft_lt_branchRight s k).le.trans (branchRight_anti s hmk)

private lemma iSup_branchLeft_mem_Ico (s : ℕ → ℕ) (k : ℕ) :
    (⨆ n : ℕ, branchLeft s n) ∈ Ico (branchLeft s k) (branchRight s k) := by
  have hbdd : BddAbove (range (branchLeft s)) := by
    refine ⟨branchRight s 0, ?_⟩
    rintro _ ⟨n, rfl⟩; exact branchLeft_le_branchRight s n 0
  exact ⟨le_ciSup hbdd k,
    (ciSup_le fun n ↦ branchLeft_le_branchRight s n (k + 1)).trans_lt (branchRight_succ_lt s k)⟩

/-- Example 2.2 (4): The Sorgenfrey line is not mildly Hurewicz. -/
theorem not_isMildlyHurewiczSpace_sorgenfreyLine :
    ¬ IsMildlyHurewiczSpace SorgenfreyLine := by
  classical
  rw [isMildlyHurewiczSpace_iff]
  intro h
  let I : ∀ k : ℕ, (Fin (k + 1) → ℕ) → Set SorgenfreyLine := fun k w ↦
    Ico (SorgenfreyLine.ofReal (treeInterval (k + 1) w).1)
      (SorgenfreyLine.ofReal (treeInterval (k + 1) w).2)
  let U₀ : Set SorgenfreyLine := Iio (SorgenfreyLine.ofReal 0)
  let U₁ : Set SorgenfreyLine := Ici (SorgenfreyLine.ofReal 1)
  let 𝒜 : ℕ → Set (Set SorgenfreyLine) := fun k ↦ {U₀, U₁} ∪ range (I k)
  have h𝒜_clopen : ∀ k, ∀ A ∈ 𝒜 k, IsClopen A := by
    intro k A hA
    rcases hA with (rfl | rfl) | ⟨w, rfl⟩
    · exact ⟨SorgenfreyLine.isClosed_Iio _, SorgenfreyLine.isOpen_Iio _⟩
    · exact ⟨SorgenfreyLine.isClosed_Ici _, SorgenfreyLine.isOpen_Ici _⟩
    · exact SorgenfreyLine.isClopen_Ico _ _
  have h𝒜_cov : ∀ k, ⋃₀ 𝒜 k = univ := fun k ↦ eq_univ_iff_forall.mpr fun x ↦ by
    by_cases hx0 : x.toReal < 0
    · exact mem_sUnion.mpr ⟨U₀, Or.inl (Or.inl rfl), SorgenfreyLine.toReal_lt_toReal.mp hx0⟩
    · by_cases hx1 : 1 ≤ x.toReal
      · exact mem_sUnion.mpr ⟨U₁, Or.inl (Or.inr rfl), SorgenfreyLine.toReal_le_toReal.mp hx1⟩
      · obtain ⟨w, hw⟩ := exists_mem_treeInterval (k + 1) ⟨not_lt.mp hx0, not_le.mp hx1⟩
        exact mem_sUnion.mpr ⟨I k w, Or.inr ⟨w, rfl⟩,
          SorgenfreyLine.toReal_le_toReal.mp hw.1, SorgenfreyLine.toReal_lt_toReal.mp hw.2⟩
  obtain ⟨ℬ, hℬ, hevt⟩ := h 𝒜 fun k ↦ ⟨h𝒜_clopen k, h𝒜_cov k⟩
  let S : ℕ → Set (Set SorgenfreyLine) := fun k ↦ {U ∈ ℬ k | ∃ w, I k w = U}
  have hS_fin : ∀ k, (S k).Finite := fun k ↦ (hℬ k).2.subset fun _ hU ↦ hU.1
  choose wOf hwOf using fun (k : ℕ) (U : S k) ↦ U.2.2
  have hL_fin : ∀ k, (range fun U : S k ↦ wOf k U (Fin.last k)).Finite := fun k ↦ by
    have : Finite (S k) := (hS_fin k).to_subtype
    exact finite_range _
  let s : ℕ → ℕ := fun k ↦ (hL_fin k).toFinset.sup id + 1
  let x : ℝ := ⨆ n : ℕ, branchLeft s n
  have hx01 : x ∈ Ico (0 : ℝ) 1 := iSup_branchLeft_mem_Ico s 0
  have hx_notMem : ∀ k, SorgenfreyLine.ofReal x ∉ ⋃₀ ℬ k := by
    intro k hmem
    obtain ⟨U, hUℬ, hxU⟩ := mem_sUnion.mp hmem
    rcases (hℬ k).1 hUℬ with (rfl | rfl) | ⟨w, rfl⟩
    · linarith [SorgenfreyLine.ofReal_lt_ofReal.mp hxU, hx01.1]
    · linarith [SorgenfreyLine.ofReal_le_ofReal.mp hxU, hx01.2]
    · let US : S k := ⟨I k w, hUℬ, w, rfl⟩
      let w' : Fin (k + 1) → ℕ := wOf k US
      have hxI' : SorgenfreyLine.ofReal x ∈ I k w' := (hwOf k US).symm ▸ hxU
      have hxw' : x ∈ Ico (treeInterval (k + 1) w').1 (treeInterval (k + 1) w').2 :=
        ⟨SorgenfreyLine.ofReal_le_ofReal.mp hxI'.1,
          SorgenfreyLine.ofReal_lt_ofReal.mp hxI'.2⟩
      have hxs : x ∈ Ico (treeInterval (k + 1) (branchPrefix s (k + 1))).1
          (treeInterval (k + 1) (branchPrefix s (k + 1))).2 :=
        iSup_branchLeft_mem_Ico s (k + 1)
      have hne : w' ≠ branchPrefix s (k + 1) := by
        intro heq
        have hle : w' (Fin.last k) ≤ (hL_fin k).toFinset.sup id :=
          Finset.le_sup (f := id) ((hL_fin k).mem_toFinset.mpr ⟨US, rfl⟩)
        have hlast : w' (Fin.last k) = s k := by rw [heq]; rfl
        dsimp [s] at hlast; omega
      exact disjoint_left.mp (disjoint_treeInterval (k + 1) hne) hxw' hxs
  obtain ⟨k, hxk⟩ := (hevt (SorgenfreyLine.ofReal x)).exists
  exact hx_notMem k hxk

/-- Example 2.2 (4): The Sorgenfrey line is not $\theta$-Hurewicz. -/
theorem not_isThetaHurewiczSpace_sorgenfreyLine :
    ¬ IsThetaHurewiczSpace SorgenfreyLine :=
  fun h ↦ not_isMildlyHurewiczSpace_sorgenfreyLine h.isMildlyHurewiczSpace

/-- Example 2.2 (4): The Sorgenfrey line does not have the Hurewicz property. -/
theorem not_isHurewiczSpace_sorgenfreyLine :
    ¬ IsHurewiczSpace SorgenfreyLine :=
  fun h ↦ not_isThetaHurewiczSpace_sorgenfreyLine h.isThetaHurewiczSpace

/-- Example 2.2 (4): The Sorgenfrey line does not have the $\alpha$-Hurewicz property. -/
theorem not_isAlphaHurewiczSpace_sorgenfreyLine :
    ¬ IsAlphaHurewiczSpace SorgenfreyLine :=
  fun h ↦ not_isHurewiczSpace_sorgenfreyLine h.isHurewiczSpace

end Example2_2_SorgenfreyLine

/-! ### Section 2: Example 2.3 and Example 2.4 -/

section Examples2_3_And_2_4

variable {X : Type*}

/-- Example 2.3: The three-set topology $\tau = \{\emptyset, A, X\}$ on $X$ associated with a
subset $A \subseteq X$. -/
@[instance_reducible]
def threeSetTopology (A : Set X) : TopologicalSpace X where
  IsOpen U := U = ∅ ∨ U = A ∨ U = univ
  isOpen_univ := Or.inr (Or.inr rfl)
  isOpen_inter U V hU hV := by
    rcases hU with rfl | rfl | rfl <;> rcases hV with rfl | rfl | rfl <;> simp
  isOpen_sUnion S hS := by
    by_cases huniv : univ ∈ S
    · exact Or.inr (Or.inr (eq_univ_of_univ_subset (subset_sUnion_of_mem huniv)))
    · by_cases hA : A ∈ S
      · right; left
        refine Subset.antisymm (sUnion_subset fun U hUS ↦ ?_) (subset_sUnion_of_mem hA)
        rcases hS U hUS with rfl | rfl | rfl
        · exact empty_subset A
        · exact Subset.rfl
        · exact False.elim (huniv hUS)
      · left
        refine Subset.antisymm (sUnion_subset fun U hUS ↦ ?_) (empty_subset _)
        rcases hS U hUS with rfl | rfl | rfl
        · exact Subset.rfl
        · exact False.elim (hA hUS)
        · exact False.elim (huniv hUS)

/-- Characterization of open sets in `threeSetTopology A`. -/
@[simp]
theorem isOpen_threeSetTopology_iff {A U : Set X} :
    @IsOpen X (threeSetTopology A) U ↔ U = ∅ ∨ U = A ∨ U = univ :=
  Iff.rfl

/-- Example 2.3: For any subset $A \subseteq X$, the space $(X, \{\emptyset, A, X\})$ has the
Hurewicz property. -/
theorem isHurewiczSpace_threeSetTopology (A : Set X) :
    @IsHurewiczSpace X (threeSetTopology A) := by
  let _ : TopologicalSpace X := threeSetTopology A
  rw [isHurewiczSpace_iff]
  intro 𝒜 h𝒜
  have hfin : ∀ k, (𝒜 k).Finite := fun k ↦
    (({∅, A, univ} : Set (Set X)).toFinite).subset (h𝒜 k).1
  exact ⟨𝒜, fun k ↦ ⟨Subset.rfl, hfin k⟩,
    fun x ↦ Filter.Eventually.of_forall fun k ↦ (h𝒜 k).2.symm ▸ mem_univ x⟩

/-- For any subset $A \subseteq X$, the space $(X, \{\emptyset, A, X\})$ is mildly Hurewicz. -/
theorem isMildlyHurewiczSpace_threeSetTopology (A : Set X) :
    @IsMildlyHurewiczSpace X (threeSetTopology A) :=
  @IsThetaHurewiczSpace.isMildlyHurewiczSpace X (threeSetTopology A)
    (@IsHurewiczSpace.isThetaHurewiczSpace X (threeSetTopology A)
      (isHurewiczSpace_threeSetTopology A))

/-- In `threeSetTopology A`, the closure of a nonempty set $A$ is `Set.univ`. -/
theorem closure_eq_univ_threeSetTopology {A : Set X} (hA : A.Nonempty) :
    @closure X (threeSetTopology A) A = univ := by
  let _ : TopologicalSpace X := threeSetTopology A
  refine eq_univ_iff_forall.mpr fun x ↦ mem_closure_iff.mpr fun U hUo hxU ↦ ?_
  rcases isOpen_threeSetTopology_iff.mp hUo with rfl | rfl | rfl
  · exact False.elim hxU
  · simpa only [inter_self] using hA
  · simpa only [univ_inter] using hA

/-- Example 2.3: If $A \subseteq X$ is nonempty, then every set of the form $A \cup \{p\}$ is
$\alpha$-open in `threeSetTopology A`. -/
theorem isAlphaOpen_union_singleton_threeSetTopology {A : Set X} (hA : A.Nonempty) (p : X) :
    @IsAlphaOpen X (threeSetTopology A) (A ∪ {p}) := by
  let _ : TopologicalSpace X := threeSetTopology A
  rw [isAlphaOpen_iff_exists_isOpen]
  refine ⟨A, Or.inr (Or.inl rfl), subset_union_left, ?_⟩
  rw [closure_eq_univ_threeSetTopology hA, interior_univ]; exact subset_univ _

/-- If $A \subseteq X$ is nonempty, then every set of the form $A \cup \{p\}$ is semi-open in
`threeSetTopology A`. -/
theorem isSemiOpen_union_singleton_threeSetTopology {A : Set X} (hA : A.Nonempty) (p : X) :
    @IsSemiOpen X (threeSetTopology A) (A ∪ {p}) :=
  @IsAlphaOpen.isSemiOpen X (threeSetTopology A) _
    (isAlphaOpen_union_singleton_threeSetTopology hA p)

/-- Example 2.3: If $X$ is uncountable and $A \subseteq X$ is finite and nonempty, then
$(X, \{\emptyset, A, X\})$ is not $\alpha$-Hurewicz. -/
theorem not_isAlphaHurewiczSpace_threeSetTopology (hX : ¬ Countable X) {A : Set X}
    (hAfin : A.Finite) (hAne : A.Nonempty) :
    ¬ @IsAlphaHurewiczSpace X (threeSetTopology A) := by
  let _ : TopologicalSpace X := threeSetTopology A
  rw [isAlphaHurewiczSpace_iff]
  intro h
  have hAc_ne : Aᶜ.Nonempty := by
    by_contra hEmpty
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hEmpty
    have : Finite X := finite_univ_iff.mp (hEmpty ▸ hAfin)
    exact hX inferInstance
  obtain ⟨p₀, hp₀⟩ := hAc_ne
  let 𝒜 : Set (Set X) := (fun p : X ↦ A ∪ {p}) '' Aᶜ
  have h𝒜_alpha : ∀ U ∈ 𝒜, @IsAlphaOpen X (threeSetTopology A) U := by
    rintro _ ⟨p, _, rfl⟩; exact isAlphaOpen_union_singleton_threeSetTopology hAne p
  have h𝒜_cov : ⋃₀ 𝒜 = univ := eq_univ_iff_forall.mpr fun x ↦ by
    by_cases hx : x ∈ A
    · exact mem_sUnion.mpr ⟨A ∪ {p₀}, ⟨p₀, hp₀, rfl⟩, Or.inl hx⟩
    · exact mem_sUnion.mpr ⟨A ∪ {x}, ⟨x, hx, rfl⟩, Or.inr rfl⟩
  obtain ⟨ℬ, hℬ, hevt⟩ := h (fun _ ↦ 𝒜) fun _ ↦ ⟨h𝒜_alpha, h𝒜_cov⟩
  have hfin_k : ∀ k, (⋃₀ ℬ k).Finite := fun k ↦
    (hℬ k).2.sUnion fun U hU ↦ by
      obtain ⟨p, _, rfl⟩ := (hℬ k).1 hU; exact hAfin.union (finite_singleton p)
  have hUnivCnt : (univ : Set X).Countable :=
    (countable_iUnion fun k ↦ (hfin_k k).countable).mono fun x _ ↦ by
      obtain ⟨k, hxk⟩ := (hevt x).exists; exact mem_iUnion.mpr ⟨k, hxk⟩
  exact hX (countable_univ_iff.mp hUnivCnt)

/-- If $X$ is uncountable and $A \subseteq X$ is finite and nonempty, then
$(X, \{\emptyset, A, X\})$ is not semi-Hurewicz. -/
theorem not_isSemiHurewiczSpace_threeSetTopology (hX : ¬ Countable X) {A : Set X}
    (hAfin : A.Finite) (hAne : A.Nonempty) :
    ¬ @IsSemiHurewiczSpace X (threeSetTopology A) :=
  fun h ↦ not_isAlphaHurewiczSpace_threeSetTopology hX hAfin hAne
    (@IsSemiHurewiczSpace.isAlphaHurewiczSpace X (threeSetTopology A) h)

/-- Example 2.4: An uncountable set $X$ equipped with the particular point topology
`particularPoint X p` is not a Lindelöf space. -/
theorem not_lindelofSpace_particularPoint (hX : ¬ Countable X) (p : X) :
    ¬ @LindelofSpace X (particularPoint X p) := by
  let _ : TopologicalSpace X := particularPoint X p
  intro hL
  have hUnivL : @IsLindelof X (particularPoint X p) univ :=
    @LindelofSpace.isLindelof_univ X (particularPoint X p) hL
  obtain ⟨s, hs_cnt, hscov⟩ := isLindelof_iff_countable_subcover.mp hUnivL
    (fun x : X ↦ ({p, x} : Set X))
    (fun x ↦ isOpen_particularPoint_iff.mpr (Or.inr (Or.inl rfl)))
    (fun x _ ↦ mem_iUnion.mpr ⟨x, Or.inr rfl⟩)
  have hsub : (univ : Set X) ⊆ {p} ∪ s := fun x hx ↦ by
    obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.mp (hscov hx)
    rcases hxy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hys
  exact hX (countable_univ_iff.mp (((countable_singleton p).union hs_cnt).mono hsub))

/-- Example 2.4: An uncountable set $X$ equipped with the particular point topology
`particularPoint X p` does not have the Hurewicz property. -/
theorem not_isHurewiczSpace_particularPoint (hX : ¬ Countable X) (p : X) :
    ¬ @IsHurewiczSpace X (particularPoint X p) :=
  fun h ↦ not_lindelofSpace_particularPoint hX p
    (@IsHurewiczSpace.lindelofSpace X (particularPoint X p) h)

/-- Example 2.4: In the particular point topology `particularPoint X p`, the closure of every
nonempty open set is `Set.univ`. -/
theorem closure_particularPoint_of_isOpen_nonempty {p : X} {A : Set X}
    (hAo : @IsOpen X (particularPoint X p) A) (hAne : A.Nonempty) :
    @closure X (particularPoint X p) A = univ := by
  let _ : TopologicalSpace X := particularPoint X p
  have hpA : p ∈ A := (isOpen_particularPoint_iff.mp hAo).resolve_left hAne.ne_empty
  refine eq_univ_iff_forall.mpr fun x ↦ mem_closure_iff.mpr fun V hVo hxV ↦ ?_
  have hpV : p ∈ V := (isOpen_particularPoint_iff.mp hVo).resolve_left
    (nonempty_iff_ne_empty.mp ⟨x, hxV⟩)
  exact ⟨p, hpV, hpA⟩

/-- Example 2.4: In the particular point topology `particularPoint X p`, the only $\theta$-open
subsets are $\emptyset$ and `Set.univ`. -/
theorem isThetaOpen_particularPoint_iff {p : X} {U : Set X} :
    @IsThetaOpen X (particularPoint X p) U ↔ U = ∅ ∨ U = univ := by
  let _ : TopologicalSpace X := particularPoint X p
  constructor
  · intro hU
    by_cases hEmpty : U = ∅
    · exact Or.inl hEmpty
    · right
      obtain ⟨x, hxU⟩ := nonempty_iff_ne_empty.mpr hEmpty
      obtain ⟨V, hVo, hxV, hVU⟩ := isThetaOpen_iff.mp hU x hxU
      rw [closure_particularPoint_of_isOpen_nonempty hVo ⟨x, hxV⟩] at hVU
      exact eq_univ_of_univ_subset hVU
  · rintro (rfl | rfl)
    · exact isThetaOpen_empty
    · exact isThetaOpen_univ

/-- Example 2.4: For any type $X$ and point $p \in X$, the particular point space
`(X, particularPoint X p)` is $\theta$-Hurewicz. -/
theorem isThetaHurewiczSpace_particularPoint (X : Type*) (p : X) :
    @IsThetaHurewiczSpace X (particularPoint X p) := by
  let _ : TopologicalSpace X := particularPoint X p
  rw [isThetaHurewiczSpace_iff]
  intro 𝒜 h𝒜
  have hfin : ∀ k, (𝒜 k).Finite := fun k ↦
    (({∅, univ} : Set (Set X)).toFinite).subset fun U hU ↦
      isThetaOpen_particularPoint_iff.mp ((h𝒜 k).1 U hU)
  exact ⟨𝒜, fun k ↦ ⟨Subset.rfl, hfin k⟩,
    fun x ↦ Filter.Eventually.of_forall fun k ↦ (h𝒜 k).2.symm ▸ mem_univ x⟩

end Examples2_3_And_2_4

end Papers.arxiv_2307_00487
