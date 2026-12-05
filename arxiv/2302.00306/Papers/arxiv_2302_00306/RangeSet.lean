module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshito Ishiki, "Uniqueness and homogeneity
   of non-separable Urysohn universal ultrametric spaces", arXiv:2302.00306,
   https://arxiv.org/abs/2302.00306. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Range sets, tenuous sets, and $R$-valued ultrametrics

This module formalizes the foundational notions of range sets, $R$-valued ultrametrics,
semi-sporadic sets, tenuous sets, and finite extensions of tenuous range sets from Section 1 and
Section 2 of Yoshito Ishiki, *Uniqueness and homogeneity of non-separable Urysohn universal
ultrametric spaces* (`arXiv:2302.00306`).

## Main declarations

* `IsRangeSet`: predicate asserting `R ⊆ Set.Ici 0` and `(0 : ℝ) ∈ R`.
* `IsRValuedDist`: predicate asserting `dist x y ∈ R` for all `x y : X`.
* `IsSemiSporadic`: predicate asserting `E = insert 0 (Set.range a)` for a strictly decreasing
  sequence `a : ℕ → ℝ` in `(0, ∞)` converging to `0`.
* `IsTenuous`: predicate asserting `E.Finite ∨ IsSemiSporadic E`.
* `tenuousRangeSubsets`: the collection `TEN(R)` of tenuous range subsets of `R`.
* `finiteExtensionRangeSubsets`: the collection `F(R/S)` of `T ∈ TEN(R)` with `S ⊆ T` and
  `(T \ S).Finite`.
* `isTenuous_iff_isClosed_and_finite_inter_Ici`: characterization of tenuous subsets of `[0, ∞)`.
* `isTenuous_union`, `isTenuous_biUnion_finset`, `isTenuous_iUnion_of_stabilizing`: closure
  properties of tenuous sets.
* `exists_isLeast_of_isTenuous_of_bddBelow_pos`: minimum attainment on subsets of tenuous sets.

## Source correspondence

* Section 1 (`Unique.tex`, lines 358–426): range sets, $R$-ultrametrics, semi-sporadic and
  tenuous sets, `TEN(R)`.
* Lemma `lem:discom` (`Unique.tex`, lines 745–753): `isTenuous_iff_isClosed_and_finite_inter_Ici`.
* Lemma `lem:noref` (`Unique.tex`, lines 757–762): `isTenuous_biUnion_finset`.
* Lemma `lem:unionrange` (`Unique.tex`, lines 938–976): `isTenuous_iUnion_of_stabilizing`.
* Section 2 (`Unique.tex`, lines 1107–1110): `finiteExtensionRangeSubsets` (`F(R/S)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00306

open Filter Topology

/-- A subset `R ⊆ ℝ` is a *range set* if `R ⊆ [0, ∞)` and `0 ∈ R`. -/
def IsRangeSet (R : Set ℝ) : Prop :=
  R ⊆ Set.Ici 0 ∧ (0 : ℝ) ∈ R

lemma isRangeSet_iff {R : Set ℝ} : IsRangeSet R ↔ R ⊆ Set.Ici 0 ∧ (0 : ℝ) ∈ R :=
  Iff.rfl

lemma IsRangeSet.nonneg {R : Set ℝ} (hR : IsRangeSet R) {r : ℝ} (hr : r ∈ R) : 0 ≤ r :=
  hR.1 hr

lemma IsRangeSet.zero_mem {R : Set ℝ} (hR : IsRangeSet R) : (0 : ℝ) ∈ R :=
  hR.2

lemma IsRangeSet.inter {R S : Set ℝ} (hR : IsRangeSet R) (hS : IsRangeSet S) :
    IsRangeSet (R ∩ S) :=
  ⟨Set.inter_subset_left.trans hR.1, ⟨hR.2, hS.2⟩⟩

lemma IsRangeSet.union {R S : Set ℝ} (hR : IsRangeSet R) (hS : IsRangeSet S) :
    IsRangeSet (R ∪ S) :=
  ⟨Set.union_subset hR.1 hS.1, Or.inl hR.2⟩

lemma isRangeSet_singleton_zero : IsRangeSet {(0 : ℝ)} :=
  ⟨Set.singleton_subset_iff.mpr le_rfl, rfl⟩

/-- A distance function on `X` is *$R$-valued* if `dist x y ∈ R` for all `x, y : X`. -/
def IsRValuedDist (R : Set ℝ) (X : Type*) [Dist X] : Prop :=
  ∀ x y : X, dist x y ∈ R

lemma isRValuedDist_iff {R : Set ℝ} {X : Type*} [Dist X] :
    IsRValuedDist R X ↔ ∀ x y : X, dist x y ∈ R :=
  Iff.rfl

lemma IsRValuedDist.mono {R S : Set ℝ} {X : Type*} [Dist X]
    (hRS : R ⊆ S) (h : IsRValuedDist R X) : IsRValuedDist S X :=
  fun x y ↦ hRS (h x y)

lemma IsRValuedDist.subtype {R : Set ℝ} {X : Type*} [PseudoMetricSpace X]
    (h : IsRValuedDist R X) (p : X → Prop) : IsRValuedDist R (Subtype p) :=
  fun x y ↦ h x.1 y.1

/-- A subset `E ⊆ [0, ∞)` is *semi-sporadic* if there is a strictly decreasing sequence
`a : ℕ → ℝ` in `(0, ∞)` converging to `0` such that `E = {0} ∪ range a`. -/
def IsSemiSporadic (E : Set ℝ) : Prop :=
  ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ StrictAnti a ∧ Tendsto a atTop (nhds 0) ∧
    E = insert 0 (Set.range a)

/-- A subset `E ⊆ [0, ∞)` is *tenuous* if it is finite or semi-sporadic. -/
def IsTenuous (E : Set ℝ) : Prop :=
  E.Finite ∨ IsSemiSporadic E

lemma isTenuous_iff {E : Set ℝ} : IsTenuous E ↔ E.Finite ∨ IsSemiSporadic E :=
  Iff.rfl

/-- `tenuousRangeSubsets R` (`TEN(R)`) is the set of all tenuous range subsets of `R`. -/
def tenuousRangeSubsets (R : Set ℝ) : Set (Set ℝ) :=
  {S : Set ℝ | S ⊆ R ∧ IsRangeSet S ∧ IsTenuous S}

lemma mem_tenuousRangeSubsets_iff {R S : Set ℝ} :
    S ∈ tenuousRangeSubsets R ↔ S ⊆ R ∧ IsRangeSet S ∧ IsTenuous S :=
  Iff.rfl

/-- `finiteExtensionRangeSubsets R S` (`F(R/S)`) is the set of all `T ∈ TEN(R)` containing `S`
such that `T \ S` is finite. -/
def finiteExtensionRangeSubsets (R S : Set ℝ) : Set (Set ℝ) :=
  {T : Set ℝ | T ∈ tenuousRangeSubsets R ∧ S ⊆ T ∧ (T \ S).Finite}

lemma mem_finiteExtensionRangeSubsets_iff {R S T : Set ℝ} :
    T ∈ finiteExtensionRangeSubsets R S ↔ T ∈ tenuousRangeSubsets R ∧ S ⊆ T ∧ (T \ S).Finite :=
  Iff.rfl

lemma IsSemiSporadic.subset_Ici {E : Set ℝ} (hE : IsSemiSporadic E) : E ⊆ Set.Ici 0 := by
  rcases hE with ⟨a, ha_pos, -, -, rfl⟩
  intro x hx
  rcases hx with rfl | ⟨n, rfl⟩
  · exact le_rfl
  · exact (ha_pos n).le

lemma IsSemiSporadic.zero_mem {E : Set ℝ} (hE : IsSemiSporadic E) : (0 : ℝ) ∈ E := by
  rcases hE with ⟨a, -, -, -, rfl⟩
  exact Set.mem_insert 0 _

lemma IsSemiSporadic.finite_inter_Ici {E : Set ℝ} (hE : IsSemiSporadic E) {r : ℝ} (hr : 0 < r) :
    (E ∩ Set.Ici r).Finite := by
  rcases hE with ⟨a, -, -, ha_tendsto, rfl⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp ha_tendsto r hr)
  refine ((Finset.range N).finite_toSet.image a).subset ?_
  intro x ⟨hxE, hxr⟩
  rw [Set.mem_Ici] at hxr
  rcases hxE with rfl | ⟨n, rfl⟩
  · linarith
  · refine ⟨n, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra! hn
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)] at hlt
    linarith

lemma IsTenuous.finite_inter_Ici {E : Set ℝ} (hE : IsTenuous E) {r : ℝ} (hr : 0 < r) :
    (E ∩ Set.Ici r).Finite := by
  rcases hE with hfin | hsemi
  · exact hfin.inter_of_left _
  · exact hsemi.finite_inter_Ici hr

lemma IsTenuous.finite_inter_Ioi {E : Set ℝ} (hE : IsTenuous E) {r : ℝ} (hr : 0 < r) :
    (E ∩ Set.Ioi r).Finite :=
  (hE.finite_inter_Ici hr).subset (Set.inter_subset_inter_right _ Set.Ioi_subset_Ici_self)

private lemma isClosed_of_zero_mem_and_finite_inter_Ici {E : Set ℝ} (hE0 : E ⊆ Set.Ici 0)
    (h0 : (0 : ℝ) ∈ E) (hfin : ∀ r > 0, (E ∩ Set.Ici r).Finite) : IsClosed E := by
  rw [← isOpen_compl_iff]
  refine Metric.isOpen_iff.mpr fun l hl ↦ ?_
  rcases lt_trichotomy l 0 with hlt | rfl | hgt
  · refine ⟨-l, neg_pos.mpr hlt, fun y hy hyE ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    have hy0 : 0 ≤ y := hE0 hyE
    linarith
  · exact (hl h0).elim
  · have hclosed_sub : IsClosed (E ∩ Set.Ici (l / 2)) := (hfin (l / 2) (half_pos hgt)).isClosed
    have hnot : l ∉ E ∩ Set.Ici (l / 2) := fun h ↦ hl h.1
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hclosed_sub.isOpen_compl l hnot
    refine ⟨min δ (l / 2), lt_min hδ_pos (half_pos hgt), fun y hy hyE ↦ ?_⟩
    rw [Metric.mem_ball, lt_min_iff] at hy
    have hyl2 := hy.2
    rw [Real.dist_eq, abs_lt] at hyl2
    have hy_ge : l / 2 ≤ y := by linarith [hyl2.1]
    exact hδ (Metric.mem_ball.mpr hy.1) ⟨hyE, hy_ge⟩

lemma IsSemiSporadic.isClosed {E : Set ℝ} (hE : IsSemiSporadic E) : IsClosed E :=
  isClosed_of_zero_mem_and_finite_inter_Ici hE.subset_Ici hE.zero_mem
    fun _ hr ↦ hE.finite_inter_Ici hr

lemma IsTenuous.isClosed {E : Set ℝ} (hE : IsTenuous E) : IsClosed E := by
  rcases hE with hfin | hsemi
  · exact hfin.isClosed
  · exact hsemi.isClosed

lemma IsTenuous.countable {E : Set ℝ} (hE : IsTenuous E) : E.Countable := by
  rcases hE with hfin | ⟨a, -, -, -, rfl⟩
  · exact hfin.countable
  · exact (Set.countable_range a).insert 0

private noncomputable def enumDecreasing (S : Set ℝ) : ℕ → ℝ
  | 0 => sSup S
  | n + 1 => sSup (S ∩ Set.Iio (enumDecreasing S n))

private lemma enumDecreasing_spec {S : Set ℝ} (hS_inf : S.Infinite) (hS_pos : S ⊆ Set.Ioi 0)
    (hS_fin : ∀ r > 0, (S ∩ Set.Ici r).Finite) :
    ∀ n : ℕ, enumDecreasing S n ∈ S ∧ (∀ m < n, enumDecreasing S n < enumDecreasing S m) ∧
      (∀ x ∈ S, (∀ m ≤ n, x ≠ enumDecreasing S m) → x < enumDecreasing S n) := by
  have hS_bdd : BddAbove S := by
    obtain ⟨x₀, hx₀⟩ := hS_inf.nonempty
    obtain ⟨B, hB⟩ := (hS_fin x₀ (hS_pos hx₀)).bddAbove
    refine ⟨max x₀ B, fun x hx ↦ ?_⟩
    rcases le_total x x₀ with h | h
    · exact le_trans h (le_max_left _ _)
    · exact le_trans (hB ⟨hx, h⟩) (le_max_right _ _)
  have hmax : ∀ T : Set ℝ, T.Nonempty → T ⊆ S → sSup T ∈ T ∧ ∀ y ∈ T, y ≤ sSup T := by
    intro T hT_ne hTS
    obtain ⟨y₀, hy₀⟩ := hT_ne
    have hT_ne : T.Nonempty := ⟨y₀, hy₀⟩
    have hy₀_pos : 0 < y₀ := hS_pos (hTS hy₀)
    have hT_fin : (T ∩ Set.Ici y₀).Finite :=
      (hS_fin y₀ hy₀_pos).subset (Set.inter_subset_inter_left _ hTS)
    have hT_ne' : (T ∩ Set.Ici y₀).Nonempty := ⟨y₀, hy₀, le_rfl⟩
    have hsup_eq : sSup T = sSup (T ∩ Set.Ici y₀) := by
      apply le_antisymm
      · refine csSup_le hT_ne fun y hy ↦ ?_
        rcases le_total y y₀ with h | h
        · exact h.trans (le_csSup hT_fin.bddAbove ⟨hy₀, le_rfl⟩)
        · exact le_csSup hT_fin.bddAbove ⟨hy, h⟩
      · exact csSup_le_csSup (hS_bdd.mono hTS) hT_ne' Set.inter_subset_left
    rw [hsup_eq]
    have hmax_mem : (hT_fin.toFinset.max' (hT_fin.toFinset_nonempty.mpr hT_ne')) ∈
        T ∩ Set.Ici y₀ :=
      hT_fin.mem_toFinset.mp (Finset.max'_mem _ _)
    have hsup_val : sSup (T ∩ Set.Ici y₀) =
        hT_fin.toFinset.max' (hT_fin.toFinset_nonempty.mpr hT_ne') := by
      apply le_antisymm
      · refine csSup_le hT_ne' fun y hy ↦ ?_
        exact Finset.le_max' _ y (hT_fin.mem_toFinset.mpr hy)
      · exact le_csSup hT_fin.bddAbove hmax_mem
    rw [hsup_val]
    exact ⟨hmax_mem.1, fun y hy ↦ hsup_val ▸ hsup_eq ▸ le_csSup (hS_bdd.mono hTS) hy⟩
  intro n
  induction n with
  | zero =>
    obtain ⟨hmem, hle⟩ := hmax S hS_inf.nonempty Set.Subset.rfl
    refine ⟨hmem, fun m hm ↦ (Nat.not_lt_zero m hm).elim, fun x hx hne ↦ ?_⟩
    exact lt_of_le_of_ne (hle x hx) (hne 0 le_rfl)
  | succ n ih =>
    obtain ⟨hmem_n, hlt_n, hrem_n⟩ := ih
    let T := S ∩ Set.Iio (enumDecreasing S n)
    have hT_ne : T.Nonempty := by
      have hsub_fin : (S \ T).Finite := by
        refine (hS_fin (enumDecreasing S n) (hS_pos hmem_n)).subset ?_
        intro x ⟨hxS, hxT⟩
        refine ⟨hxS, ?_⟩
        simp only [T, Set.mem_inter_iff, Set.mem_Iio, not_and, not_lt] at hxT
        exact hxT hxS
      obtain ⟨x, hx⟩ := (hS_inf.sdiff hsub_fin).nonempty
      refine ⟨x, hx.1, ?_⟩
      by_contra h
      exact hx.2 ⟨hx.1, fun hxT ↦ h hxT.2⟩
    obtain ⟨hmem_s, hle_s⟩ := hmax T hT_ne Set.inter_subset_left
    have hlt_sn : enumDecreasing S (n + 1) < enumDecreasing S n := hmem_s.2
    refine ⟨hmem_s.1, ?_, ?_⟩
    · intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm' | rfl
      · exact hlt_sn.trans (hlt_n m hm')
      · exact hlt_sn
    · intro x hx hne
      have hx_lt_n : x < enumDecreasing S n :=
        hrem_n x hx fun m hm ↦ hne m (Nat.le_succ_of_le hm)
      exact lt_of_le_of_ne (hle_s x ⟨hx, hx_lt_n⟩) (hne (n + 1) le_rfl)

/-- **Lemma `lem:discom` (`Unique.tex`, lines 745–753)**:
A subset `K ⊆ [0, ∞)` is tenuous if and only if `K` is closed in `[0, ∞)` (equivalently, closed in
`ℝ`) and `K ∩ [r, ∞)` is finite for all `r > 0`. -/
theorem isTenuous_iff_isClosed_and_finite_inter_Ici {K : Set ℝ} (hK : K ⊆ Set.Ici 0) :
    IsTenuous K ↔ IsClosed K ∧ ∀ r > 0, (K ∩ Set.Ici r).Finite := by
  refine ⟨fun h ↦ ⟨h.isClosed, fun r hr ↦ h.finite_inter_Ici hr⟩, fun ⟨hclosed, hfin⟩ ↦ ?_⟩
  by_cases hK_fin : K.Finite
  · exact Or.inl hK_fin
  · right
    let S := K \ {0}
    have hS_inf : S.Infinite := Set.Infinite.sdiff hK_fin (Set.finite_singleton 0)
    have hS_pos : S ⊆ Set.Ioi 0 := fun x ⟨hxK, hx0⟩ ↦ lt_of_le_of_ne (hK hxK) (Ne.symm hx0)
    have hS_fin : ∀ r > 0, (S ∩ Set.Ici r).Finite :=
      fun r hr ↦ (hfin r hr).subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
    have hspec := enumDecreasing_spec hS_inf hS_pos hS_fin
    have ha_pos : ∀ n, 0 < enumDecreasing S n := fun n ↦ hS_pos (hspec n).1
    have ha_anti : StrictAnti (enumDecreasing S) := fun m n hmn ↦ (hspec n).2.1 m hmn
    have ha_tendsto : Tendsto (enumDecreasing S) atTop (nhds 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hfin_ε := hS_fin (ε / 2) (half_pos hε)
      have hset_fin : {n | ε ≤ enumDecreasing S n}.Finite := by
        refine (hfin_ε.preimage ha_anti.injective.injOn).subset ?_
        intro n hn
        rw [Set.mem_ofPred_eq] at hn
        exact ⟨(hspec n).1, Set.mem_Ici.mpr (by linarith)⟩
      obtain ⟨N, hN⟩ := hset_fin.bddAbove.exists_ge 0
      refine Filter.eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
      have hlt : enumDecreasing S n < ε := by
        by_contra! hge
        have hleN := hN.2 n hge
        omega
      rw [Real.dist_eq, sub_zero, abs_of_pos (ha_pos n)]
      exact hlt
    have hzero : (0 : ℝ) ∈ K :=
      hclosed.mem_of_tendsto ha_tendsto (Filter.Eventually.of_forall fun n ↦ (hspec n).1.1)
    refine ⟨enumDecreasing S, ha_pos, ha_anti, ha_tendsto, ?_⟩
    ext x
    simp only [Set.mem_insert_iff, Set.mem_range]
    constructor
    · intro hxK
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right
        have hxS : x ∈ S := ⟨hxK, hx0⟩
        have hfin_x := hS_fin x (hS_pos hxS)
        by_contra! hno
        let N := hfin_x.toFinset.card
        have hsub : ∀ k ∈ Finset.range (N + 1), enumDecreasing S k ∈ hfin_x.toFinset := by
          intro k _
          rw [hfin_x.mem_toFinset]
          refine ⟨(hspec k).1, le_of_lt ?_⟩
          exact (hspec k).2.2 x hxS fun j _ ↦ (hno j).symm
        have hcard := Finset.card_le_card_of_injOn (f := enumDecreasing S) hsub
          ha_anti.injective.injOn
        rw [Finset.card_range] at hcard
        omega
    · rintro (rfl | ⟨n, rfl⟩)
      · exact hzero
      · exact (hspec n).1.1

/-- If `F ⊆ [0, ∞)` is tenuous and `E ⊆ F` with `0 ∈ E`, then `E` is tenuous. -/
lemma IsTenuous.rangeSubset {E F : Set ℝ} (hF : IsTenuous F) (hF0 : F ⊆ Set.Ici 0)
    (hEF : E ⊆ F) (h0 : (0 : ℝ) ∈ E) : IsTenuous E := by
  have hE0 : E ⊆ Set.Ici 0 := hEF.trans hF0
  rw [isTenuous_iff_isClosed_and_finite_inter_Ici hE0]
  refine ⟨isClosed_of_zero_mem_and_finite_inter_Ici hE0 h0 fun r hr ↦
      (hF.finite_inter_Ici hr).subset (Set.inter_subset_inter_left _ hEF),
    fun r hr ↦ (hF.finite_inter_Ici hr).subset (Set.inter_subset_inter_left _ hEF)⟩

/-- Union of two tenuous subsets of `[0, ∞)` is tenuous. -/
lemma isTenuous_union {E F : Set ℝ} (hE : IsTenuous E) (hE0 : E ⊆ Set.Ici 0)
    (hF : IsTenuous F) (hF0 : F ⊆ Set.Ici 0) : IsTenuous (E ∪ F) := by
  rw [isTenuous_iff_isClosed_and_finite_inter_Ici (Set.union_subset hE0 hF0)]
  refine ⟨hE.isClosed.union hF.isClosed, fun r hr ↦ ?_⟩
  rw [Set.union_inter_distrib_right]
  exact (hE.finite_inter_Ici hr).union (hF.finite_inter_Ici hr)

/-- **Lemma `lem:noref` (`Unique.tex`, lines 757–762)**:
A finite union of tenuous subsets of `[0, ∞)` is tenuous. -/
theorem isTenuous_biUnion_finset {ι : Type*} (I : Finset ι) (S : ι → Set ℝ)
    (hS : ∀ i ∈ I, IsTenuous (S i)) (hS0 : ∀ i ∈ I, S i ⊆ Set.Ici 0) :
    IsTenuous (⋃ i ∈ I, S i) := by
  rw [isTenuous_iff_isClosed_and_finite_inter_Ici (Set.iUnion₂_subset hS0)]
  refine ⟨I.finite_toSet.isClosed_biUnion fun i hi ↦ (hS i hi).isClosed, fun r hr ↦ ?_⟩
  have heq : (⋃ i ∈ I, S i) ∩ Set.Ici r = ⋃ i ∈ I, (S i ∩ Set.Ici r) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Ici, exists_prop]
    exact ⟨fun ⟨⟨i, hi, hx⟩, hxr⟩ ↦ ⟨i, hi, hx, hxr⟩, fun ⟨i, hi, hx, hxr⟩ ↦ ⟨⟨i, hi, hx⟩, hxr⟩⟩
  rw [heq]
  exact I.finite_toSet.biUnion fun i hi ↦ (hS i hi).finite_inter_Ici hr

/-- **Lemma `lem:unionrange` (`Unique.tex`, lines 938–976)**:
If `{S_i}_{i ∈ ℕ}` is a family of tenuous range sets and `{t_i}_{i ∈ ℕ}` is a non-increasing
sequence in `(0, ∞)` converging to `0` such that `S_i ∩ (t_i, ∞) = S_{i+1} ∩ (t_i, ∞)` for all
`i`, then `⋃ i, S_i` is a tenuous range set. -/
theorem isTenuous_iUnion_of_stabilizing {S : ℕ → Set ℝ} (hS_range : ∀ i, IsRangeSet (S i))
    (hS_ten : ∀ i, IsTenuous (S i)) {t : ℕ → ℝ} (ht_pos : ∀ i, 0 < t i)
    (ht_anti : Antitone t) (ht_tendsto : Tendsto t atTop (nhds 0))
    (hstab : ∀ i, S i ∩ Set.Ioi (t i) = S (i + 1) ∩ Set.Ioi (t i)) :
    IsRangeSet (⋃ i, S i) ∧ IsTenuous (⋃ i, S i) := by
  have h0 : (0 : ℝ) ∈ ⋃ i, S i := Set.mem_iUnion.mpr ⟨0, (hS_range 0).zero_mem⟩
  have hnonneg : (⋃ i, S i) ⊆ Set.Ici 0 := Set.iUnion_subset fun i ↦ (hS_range i).1
  refine ⟨⟨hnonneg, h0⟩, ?_⟩
  rw [isTenuous_iff_isClosed_and_finite_inter_Ici hnonneg]
  have hfin_Ici : ∀ r > 0, ((⋃ i, S i) ∩ Set.Ici r).Finite := by
    intro r hr
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp ht_tendsto r hr)
    have htN_lt : t N < r := by
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos N)] at this
      exact this
    have hge : ∀ n ≥ N, S n ∩ Set.Ici r = S N ∩ Set.Ici r := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        have htk : t k < r := lt_of_le_of_lt (ht_anti hk) htN_lt
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ici]
        constructor
        · rintro ⟨hxk, hxr⟩
          have hx_ioi : x ∈ S (k + 1) ∩ Set.Ioi (t k) := ⟨hxk, lt_of_lt_of_le htk hxr⟩
          rw [← hstab k] at hx_ioi
          have hmem : x ∈ S k ∩ Set.Ici r := ⟨hx_ioi.1, hxr⟩
          rw [ih] at hmem
          exact hmem
        · rintro ⟨hxN, hxr⟩
          have hmem : x ∈ S N ∩ Set.Ici r := ⟨hxN, hxr⟩
          rw [← ih] at hmem
          have hx_ioi : x ∈ S k ∩ Set.Ioi (t k) := ⟨hmem.1, lt_of_lt_of_le htk hxr⟩
          rw [hstab k] at hx_ioi
          exact ⟨hx_ioi.1, hxr⟩
    have hunion_eq :
        (⋃ i, S i) ∩ Set.Ici r = ⋃ i ∈ Finset.range (N + 1), (S i ∩ Set.Ici r) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Ici, Finset.mem_range]
      constructor
      · rintro ⟨⟨n, hxn⟩, hxr⟩
        rcases le_or_gt n N with hn | hn
        · exact ⟨n, Nat.lt_succ_of_le hn, hxn, hxr⟩
        · have hmem : x ∈ S n ∩ Set.Ici r := ⟨hxn, hxr⟩
          rw [hge n hn.le] at hmem
          exact ⟨N, Nat.lt_succ_self N, hmem.1, hxr⟩
      · rintro ⟨n, -, hxn, hxr⟩
        exact ⟨⟨n, hxn⟩, hxr⟩
    rw [hunion_eq]
    exact (Finset.range (N + 1)).finite_toSet.biUnion fun i _ ↦ (hS_ten i).finite_inter_Ici hr
  exact ⟨isClosed_of_zero_mem_and_finite_inter_Ici hnonneg h0 hfin_Ici, hfin_Ici⟩

/-- Every nonempty subset `D` of a tenuous subset of `[0, ∞)` that either contains `0` or is
bounded below by some `r > 0` has a least element. -/
theorem exists_isLeast_of_isTenuous {E D : Set ℝ} (hE : IsTenuous E) (hE0 : E ⊆ Set.Ici 0)
    (hDE : D ⊆ E) (hD_ne : D.Nonempty) (hD_bound : (0 : ℝ) ∈ D ∨ ∃ r > 0, D ⊆ Set.Ici r) :
    ∃ m ∈ D, IsLeast D m := by
  rcases hD_bound with h0 | ⟨r, hr, hDr⟩
  · exact ⟨0, h0, h0, fun x hx ↦ hE0 (hDE hx)⟩
  · have hD_fin : D.Finite := by
      refine (hE.finite_inter_Ici hr).subset ?_
      intro x hxD
      exact ⟨hDE hxD, hDr hxD⟩
    let m := hD_fin.toFinset.min' (hD_fin.toFinset_nonempty.mpr hD_ne)
    have hmD : m ∈ D := hD_fin.mem_toFinset.mp (Finset.min'_mem _ _)
    exact ⟨m, hmD, hmD, fun x hxD ↦ Finset.min'_le _ x (hD_fin.mem_toFinset.mpr hxD)⟩

/-- Every nonempty subset `D` of a tenuous subset of `[0, ∞)` has a greatest element. -/
theorem exists_isGreatest_of_isTenuous {E D : Set ℝ} (hE : IsTenuous E) (hE0 : E ⊆ Set.Ici 0)
    (hDE : D ⊆ E) (hD_ne : D.Nonempty) : ∃ m ∈ D, IsGreatest D m := by
  obtain ⟨d₀, hd₀⟩ := hD_ne
  by_cases hd₀_zero : d₀ = 0
  · by_cases hpos : ∃ x ∈ D, 0 < x
    · obtain ⟨x₁, hx₁, hx₁_pos⟩ := hpos
      have hF_fin : (D ∩ Set.Ici x₁).Finite :=
        (hE.finite_inter_Ici hx₁_pos).subset (Set.inter_subset_inter_left _ hDE)
      let m := hF_fin.toFinset.max' (hF_fin.toFinset_nonempty.mpr ⟨x₁, hx₁, le_rfl⟩)
      have hmF : m ∈ D ∩ Set.Ici x₁ := hF_fin.mem_toFinset.mp (Finset.max'_mem _ _)
      refine ⟨m, hmF.1, hmF.1, fun x hxD ↦ ?_⟩
      rcases le_total x x₁ with h | h
      · exact h.trans hmF.2
      · exact Finset.le_max' _ x (hF_fin.mem_toFinset.mpr ⟨hxD, h⟩)
    · push Not at hpos
      refine ⟨0, hd₀_zero ▸ hd₀, hd₀_zero ▸ hd₀, fun x hxD ↦ ?_⟩
      exact le_antisymm (hpos x hxD) (hE0 (hDE hxD)) ▸ le_rfl
  · have hd₀_pos : 0 < d₀ := lt_of_le_of_ne (hE0 (hDE hd₀)) (Ne.symm hd₀_zero)
    have hF_fin : (D ∩ Set.Ici d₀).Finite :=
      (hE.finite_inter_Ici hd₀_pos).subset (Set.inter_subset_inter_left _ hDE)
    let m := hF_fin.toFinset.max' (hF_fin.toFinset_nonempty.mpr ⟨d₀, hd₀, le_rfl⟩)
    have hmF : m ∈ D ∩ Set.Ici d₀ := hF_fin.mem_toFinset.mp (Finset.max'_mem _ _)
    refine ⟨m, hmF.1, hmF.1, fun x hxD ↦ ?_⟩
    rcases le_total x d₀ with h | h
    · exact h.trans hmF.2
    · exact Finset.le_max' _ x (hF_fin.mem_toFinset.mpr ⟨hxD, h⟩)

lemma singleton_zero_mem_tenuousRangeSubsets {R : Set ℝ} (hR : IsRangeSet R) :
    {(0 : ℝ)} ∈ tenuousRangeSubsets R :=
  ⟨Set.singleton_subset_iff.mpr hR.zero_mem, isRangeSet_singleton_zero,
    Or.inl (Set.finite_singleton 0)⟩

lemma tenuousRangeSubsets.inter {R S T : Set ℝ}
    (hS : S ∈ tenuousRangeSubsets R) (hT : T ∈ tenuousRangeSubsets R) :
    S ∩ T ∈ tenuousRangeSubsets R :=
  ⟨Set.inter_subset_left.trans hS.1, hS.2.1.inter hT.2.1,
    hS.2.2.rangeSubset hS.2.1.1 Set.inter_subset_left ⟨hS.2.1.zero_mem, hT.2.1.zero_mem⟩⟩

lemma tenuousRangeSubsets.union {R S T : Set ℝ}
    (hS : S ∈ tenuousRangeSubsets R) (hT : T ∈ tenuousRangeSubsets R) :
    S ∪ T ∈ tenuousRangeSubsets R :=
  ⟨Set.union_subset hS.1 hT.1, hS.2.1.union hT.2.1,
    isTenuous_union hS.2.2 hS.2.1.1 hT.2.2 hT.2.1.1⟩

end Papers.arxiv_2302_00306
