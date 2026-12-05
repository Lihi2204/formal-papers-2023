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

public import PaperLib.Topology.Instances.CantorSpace
public import PaperLib.Topology.SelectionPrinciples.Basic
public import PaperLib.Topology.SelectionPrinciples.Covers
public import PaperLib.Topology.SelectionPrinciples.QuasiNormal
public import Mathlib.Topology.Connected.TotallyDisconnected

import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Bases
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.PerfectlyNormal

/-!
# Real Sets, Point-Finite Open Covers, and Lemma 2.2

Foundational definitions and Lemma 2.2 for Section 2 of
Boaz Tsaban, *"Selection principles and proofs from the Book"* (`arXiv:2301.13158v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsRealSet`, `IsRealSet.perfectlyNormalSpace`, `IsRealSet.subtype`,
  `exists_disjoint_wordCylinder_covering`, `isRealSet_cantor`, `isRealSet_subtype_cantor`,
  `isRealSet_nat`, `isRealSet_baire`, `isRealSet_of_totallyDisconnectedSpace_subtype_real`:
  real sets, perfect normality, disjoint `PiNat.wordCylinder` coverings, and real-set
  characterizations including totally disconnected subsets of $\mathbb{R}$.
- `IsPointFinite`, `pointFiniteOpenCovers`, `hasSingleSelection_pointFiniteOpenCovers_iff`,
  `hasSingleSelection_pointFiniteOpenCovers_iff_of_isRealSet`: point-finite open covers
  $\mathrm{PF}(X)$ and a non-circular proof of Lemma 2.2 via
  `[cbc, Theorem 1]` and Bukovsk\'y--Rec{\l}aw--Repick\'y `[BRR91, Corollary 5.3]`.
- `ParticularPointBaireSpace`, `not_forall_topologicalSpace_lemma_PF`: counterexample showing
  perfect normality cannot be dropped in Lemma 2.2.
- `exists_mem_pointFiniteOpenCovers_nat`, `hasSingleSelection_pointFiniteOpenCovers_nat`:
  non-degenerate $\mathbb{N}$ witnesses for $\mathrm{PF}$ and Lemma 2.2.
-/

public section

namespace Papers.arxiv_2301_13158

open Filter Set
open scoped Topology

/-! ### Shared measurability and combinatorial helpers -/

section Helpers

private lemma exists_forall_ge_notMem_of_finite {S : Set ℕ} (hS : S.Finite) :
    ∃ N : ℕ, ∀ m ≥ N, m ∉ S :=
  ⟨hS.toFinset.sup id + 1, fun _ hm hxm ↦
    Nat.not_succ_le_self _ ((Finset.le_sup (f := id) (hS.mem_toFinset.mpr hxm)).trans' hm)⟩

private lemma le_of_sup_image_range_lt {K₀ : ℕ} {f : ℕ → ℕ} {k : ℕ}
    (hk : ((Finset.range K₀).image f).sup id + 1 ≤ f k) : K₀ ≤ k :=
  not_lt.mp fun hlt ↦ Nat.not_succ_le_self _ ((Finset.le_sup (f := id)
    (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hlt, rfl⟩)).trans' hk)

private noncomputable def enumCountableInfinite {α : Type*} {S : Set α}
    (hcnt : S.Countable) (hinf : S.Infinite) : ℕ ≃ S :=
  have : Countable S := hcnt.to_subtype
  have : Infinite S := hinf.to_subtype
  Classical.choice nonempty_equiv_of_countable

private lemma measurable_natSeq_of_measurableSet_le {X : Type*} [MeasurableSpace X]
    (g : X → ℕ → ℕ) (hle : ∀ n M : ℕ, MeasurableSet {x : X | g x n ≤ M}) :
    Measurable g :=
  Measurable.of_eval fun n ↦ measurable_to_countable fun x₀ ↦ by
    rcases hgx : g x₀ n with _ | M
    · simpa [show (fun x ↦ g x n) ⁻¹' {0} = {x : X | g x n ≤ 0} by ext; simp] using hle n 0
    · exact (show (fun x ↦ g x n) ⁻¹' {M + 1} = {x | g x n ≤ M + 1} \ {x | g x n ≤ M} by
        ext x; simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq]; omega) ▸
        (hle n (M + 1)).diff (hle n M)

private lemma exists_injective_selection_ge {α : Type*} (a : ℕ → ℕ → α)
    (ha : ∀ n, Function.Injective (a n)) (b : ℕ → ℕ) :
    ∃ u : ℕ → α, Function.Injective u ∧ ∀ n, ∃ m ≥ b n, u n = a n m := by
  classical
  have hex : ∀ (n : ℕ) (S : Finset α), ∃ m, b n ≤ m ∧ a n m ∉ S := fun n S ↦ by
    by_contra hall; push Not at hall
    exact (infinite_range_of_injective ((ha n).comp fun _ _ h ↦ Nat.add_right_cancel h))
      (S.finite_toSet.subset (range_subset_iff.mpr fun k ↦ hall (k + b n) (Nat.le_add_left _ _)))
  have : ∀ (n : ℕ) (S : Finset α), DecidablePred fun m ↦ b n ≤ m ∧ a n m ∉ S :=
    fun _ _ ↦ Classical.decPred _
  let step : ℕ → Finset α := Nat.rec ∅ fun n prev ↦ insert (a n (Nat.find (hex n prev))) prev
  let mIdx : ℕ → ℕ := fun n ↦ Nat.find (hex n (step n))
  have hstep : ∀ {i n : ℕ}, i < n → a i (mIdx i) ∈ step n := fun {i n} hin ↦ by
    induction hin with
    | refl => exact Finset.mem_insert_self _ _
    | step _ ih => exact Finset.mem_insert_of_mem ih
  refine ⟨fun n ↦ a n (mIdx n), fun i j hij ↦ ?_,
    fun n ↦ ⟨mIdx n, (Nat.find_spec (hex n (step n))).1, rfl⟩⟩
  have hij' : a i (mIdx i) = a j (mIdx j) := hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd (hij' ▸ hstep hlt) (Nat.find_spec (hex j (step j))).2
  · rfl
  · exact absurd (hij'.symm ▸ hstep hgt) (Nat.find_spec (hex i (step i))).2

end Helpers

/-! ### Real sets and Cantor space cylinders -/

section RealSets

/-- A topological space $X$ is a **real set** if every open subset of $X$ is a countable union of
clopen subsets of $X$. -/
def IsRealSet (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U →
    ∃ 𝒞 : Set (Set X), 𝒞.Countable ∧ (∀ C ∈ 𝒞, IsClopen C) ∧ ⋃₀ 𝒞 = U

theorem isRealSet_def (X : Type*) [TopologicalSpace X] : IsRealSet X =
    (∀ U : Set X, IsOpen U →
      ∃ 𝒞 : Set (Set X), 𝒞.Countable ∧ (∀ C ∈ 𝒞, IsClopen C) ∧ ⋃₀ 𝒞 = U) := by rfl

@[simp, grind =]
theorem isRealSet_iff {X : Type*} [TopologicalSpace X] : IsRealSet X ↔
    ∀ U : Set X, IsOpen U →
      ∃ 𝒞 : Set (Set X), 𝒞.Countable ∧ (∀ C ∈ 𝒞, IsClopen C) ∧ ⋃₀ 𝒞 = U := by rfl

private lemma isClopen_continuous_indicator_one {X : Type*} [TopologicalSpace X]
    {A : Set X} (hA : IsClopen A) : Continuous (A.indicator (fun _ : X ↦ (1 : ℝ))) := by
  classical
  refine continuous_def.mpr fun U _ ↦ ?_
  by_cases h0 : (0 : ℝ) ∈ U <;> by_cases h1 : (1 : ℝ) ∈ U
  · convert isOpen_univ using 1; ext x; by_cases hx : x ∈ A <;> simp [hx, h0, h1]
  · convert hA.isClosed.isOpen_compl using 1; ext x; by_cases hx : x ∈ A <;> simp [hx, h0, h1]
  · convert hA.isOpen using 1; ext x; by_cases hx : x ∈ A <;> simp [hx, h0, h1]
  · convert isOpen_empty using 1; ext x; by_cases hx : x ∈ A <;> simp [hx, h0, h1]

/-- Every real set is a perfectly normal topological space. -/
theorem IsRealSet.perfectlyNormalSpace {X : Type*} [TopologicalSpace X] (hX : IsRealSet X) :
    PerfectlyNormalSpace X := by
  refine perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mpr fun s hs ↦ ?_
  obtain ⟨𝒞, h𝒞_cnt, h𝒞_clopen, h𝒞_union⟩ := hX sᶜ hs.isOpen_compl
  rcases 𝒞.eq_empty_or_nonempty with rfl | h𝒞_ne
  · refine ⟨0, ?_, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
    have hs_univ : s = univ := by rw [← compl_compl s, ← h𝒞_union, sUnion_empty]; simp
    ext x; simp [hs_univ]
  · obtain ⟨C, rfl⟩ := h𝒞_cnt.exists_eq_range h𝒞_ne
    have hC_union : (⋃ n, C n) = sᶜ := by rw [← sUnion_range, h𝒞_union]
    let g : ℕ → X → ℝ := fun n x ↦ (C n).indicator (fun _ ↦ (1 : ℝ)) x * (1 / 2 / 2 ^ n)
    have hg0 : ∀ x n, 0 ≤ g n x := fun x n ↦
      mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) x) (by positivity)
    have hg1 : ∀ x n, g n x ≤ 1 / 2 / 2 ^ n := fun x n ↦ by
      by_cases hx : x ∈ C n
      · simp [g, hx]
      · simp only [g, indicator_of_notMem hx, zero_mul]; positivity
    have hsb : ∀ x n, ‖g n x‖ ≤ 1 / 2 / 2 ^ n := fun x n ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x n)]; exact hg1 x n
    have hsx : ∀ x, Summable fun n ↦ g n x := fun x ↦
      (summable_geometric_two' 1).of_norm_bounded fun n ↦ hsb x n
    refine ⟨⟨fun x ↦ ∑' n, g n x, continuous_tsum
      (fun n ↦ (isClopen_continuous_indicator_one
        (h𝒞_clopen (C n) ⟨n, rfl⟩)).mul continuous_const)
      (summable_geometric_two' 1) fun n x ↦ hsb x n⟩, ?_, fun x ↦ ⟨tsum_nonneg (hg0 x),
      ((hsx x).tsum_le_tsum (hg1 x) (summable_geometric_two' 1)).trans_eq
        (tsum_geometric_two' 1)⟩⟩
    ext x; simp only [ContinuousMap.coe_mk, mem_preimage, mem_singleton_iff]
    refine ⟨fun hxs ↦ ?_, fun hf0 ↦ ?_⟩
    · have : ∀ n, g n x = 0 := fun n ↦ by
        simp [g, show x ∉ C n from fun h ↦ (hC_union ▸ mem_iUnion.mpr ⟨n, h⟩ : x ∈ sᶜ) hxs]
      simp [this]
    · by_contra hxs
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hC_union.symm ▸ hxs : x ∈ ⋃ n, C n)
      linarith [show 0 < g i x by simp [g, hxi], (hsx x).le_tsum i fun j _ ↦ hg0 x j]

/-- Every subspace of a real set is a real set. -/
theorem IsRealSet.subtype {X : Type*} [TopologicalSpace X] (hX : IsRealSet X) (S : Set X) :
    IsRealSet S := by
  intro V hV
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hV
  obtain ⟨𝒞, h𝒞_cnt, h𝒞_clopen, h𝒞_union⟩ := hX U hU
  refine ⟨(fun C : Set X ↦ Subtype.val ⁻¹' C) '' 𝒞, h𝒞_cnt.image _, ?_, ?_⟩
  · rintro _ ⟨C, hC, rfl⟩; exact (h𝒞_clopen C hC).preimage continuous_subtype_val
  · rw [sUnion_image, ← preimage_iUnion₂, ← sUnion_eq_biUnion, h𝒞_union]

private lemma exists_wordCylinder_subset_nhds {α : Type*} [TopologicalSpace α]
    {U : Set (ℕ → α)} {x : ℕ → α} (hU : U ∈ nhds x) :
    ∃ w : List α, x ∈ PiNat.wordCylinder w ∧ PiNat.wordCylinder w ⊆ U := by
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨I, hIfin, t, ht, hsub⟩ := hU
  let N : ℕ := hIfin.toFinset.sup id + 1
  let w : List α := List.ofFn fun i : Fin N ↦ x i
  refine ⟨w, PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ (List.getElem_ofFn (h := hi)).symm,
    fun y hy ↦ hsub fun i hiI ↦ ?_⟩
  have hi_len : i < w.length := by
    dsimp only [w]; rw [List.length_ofFn]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) (hIfin.mem_toFinset.mpr hiI))
  rw [(PiNat.mem_wordCylinder_iff.mp hy i hi_len).trans (List.getElem_ofFn (h := hi_len))]
  exact mem_of_mem_nhds (ht i)

/-- Every open subset of Cantor space $\{0,1\}^{\mathbb{N}}$ is a countable disjoint union of
basic clopen cylinder sets `PiNat.wordCylinder w`. -/
theorem exists_disjoint_wordCylinder_covering {U : Set (ℕ → Bool)} (hU : IsOpen U) :
    ∃ 𝒲 : Set (List Bool), 𝒲.Countable ∧
      (∀ w ∈ 𝒲, PiNat.wordCylinder w ⊆ U) ∧
      (Pairwise fun w₁ w₂ : 𝒲 ↦ Disjoint (PiNat.wordCylinder w₁.1) (PiNat.wordCylinder w₂.1)) ∧
      (⋃ w ∈ 𝒲, PiNat.wordCylinder w) = U := by
  let 𝒲 : Set (List Bool) :=
    {w : List Bool |
      PiNat.wordCylinder w ⊆ U ∧ ∀ k < w.length, ¬ PiNat.wordCylinder (w.take k) ⊆ U}
  have hnot_pref : ∀ {w₁ w₂ : List Bool}, w₁ ∈ 𝒲 → w₂ ∈ 𝒲 → w₁ ≠ w₂ → ¬ w₁ <+: w₂ :=
    fun {w₁ w₂} hw₁ hw₂ hne ⟨t, ht_eq⟩ ↦ by
      subst ht_eq
      have ht : t ≠ [] := fun ht ↦ hne (by simp [ht])
      exact hw₂.2 w₁.length (by simp [List.length_pos_iff_ne_nil.mpr ht]) (by simpa using hw₁.1)
  refine ⟨𝒲, Set.to_countable 𝒲, fun _ hw ↦ hw.1, ?_, ?_⟩
  · rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ hne
    rw [PiNat.disjoint_wordCylinder_iff]
    exact not_or.mpr ⟨hnot_pref hw₁ hw₂ (Subtype.coe_ne_coe.mpr hne),
      hnot_pref hw₂ hw₁ (Subtype.coe_ne_coe.mpr hne.symm)⟩
  · ext x; simp only [mem_iUnion, exists_prop]
    refine ⟨fun ⟨w, hw, hxw⟩ ↦ hw.1 hxw, fun hxU ↦ ?_⟩
    classical
    obtain ⟨w₀, hxw₀, hw₀_sub⟩ := exists_wordCylinder_subset_nhds (hU.mem_nhds hxU)
    have hex : ∃ k ≤ w₀.length, PiNat.wordCylinder (w₀.take k) ⊆ U :=
      ⟨w₀.length, le_rfl, by simpa using hw₀_sub⟩
    let k₀ := Nat.find hex
    have hk₀_le : k₀ ≤ w₀.length := (Nat.find_spec hex).1
    refine ⟨w₀.take k₀, ⟨(Nat.find_spec hex).2, fun j hj hsub ↦ ?_⟩,
      PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ ?_⟩
    · rw [List.length_take, Nat.min_eq_left hk₀_le] at hj
      exact Nat.find_min hex hj
        ⟨hj.le.trans hk₀_le, (List.take_take.trans (by rw [Nat.min_eq_left hj.le])) ▸ hsub⟩
    · rw [List.getElem_take]
      exact PiNat.mem_wordCylinder_iff.mp hxw₀ i
        (lt_of_lt_of_le hi ((List.length_take_le k₀ w₀).trans hk₀_le))

private lemma isRealSet_pi_nat {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [Countable α] : IsRealSet (ℕ → α) := fun U hU ↦ by
  let 𝒲 : Set (List α) := {w | PiNat.wordCylinder w ⊆ U}
  refine ⟨PiNat.wordCylinder '' 𝒲, (Set.to_countable 𝒲).image _,
    fun _ ⟨w, _, hw⟩ ↦ hw ▸ PiNat.isClopen_wordCylinder w, ?_⟩
  ext x; simp only [mem_sUnion, mem_image, exists_exists_and_eq_and]
  refine ⟨fun ⟨w, hw, hxs⟩ ↦ hw hxs, fun hxU ↦ ?_⟩
  obtain ⟨w, hxw, hw_sub⟩ := exists_wordCylinder_subset_nhds (hU.mem_nhds hxU)
  exact ⟨w, hw_sub, hxw⟩

/-- Cantor space $\{0,1\}^{\mathbb{N}}$ is a real set. -/
theorem isRealSet_cantor : IsRealSet (ℕ → Bool) := isRealSet_pi_nat

/-- Every subset $X \subseteq \{0,1\}^{\mathbb{N}}$ (with the induced subspace topology) is a real
set. -/
theorem isRealSet_subtype_cantor (X : Set (ℕ → Bool)) : IsRealSet X :=
  isRealSet_cantor.subtype X

/-- The discrete space $\mathbb{N}$ is a real set. -/
theorem isRealSet_nat : IsRealSet ℕ := fun U _ ↦
  ⟨{U}, countable_singleton U, fun _ hV ↦ hV ▸ isClopen_discrete U, sUnion_singleton U⟩

/-- Baire space $\mathbb{N}^{\mathbb{N}}$ is a real set. -/
theorem isRealSet_baire : IsRealSet (ℕ → ℕ) := isRealSet_pi_nat

/-- Every totally disconnected subset $X \subseteq \mathbb{R}$ (with the induced subspace
topology) is a real set. -/
theorem isRealSet_of_totallyDisconnectedSpace_subtype_real
    (X : Set ℝ) [TotallyDisconnectedSpace X] : IsRealSet X := by
  intro U hU
  have hX_td : IsTotallyDisconnected X := totallyDisconnectedSpace_subtype_iff.mp inferInstance
  obtain ⟨𝒞, h𝒞_cnt, h𝒞_sub, h𝒞_un⟩ := TopologicalSpace.isOpen_sUnion_countable
    {C : Set X | IsClopen C ∧ C ⊆ U} fun _ hC ↦ hC.1.isOpen
  refine ⟨𝒞, h𝒞_cnt, fun C hC ↦ (h𝒞_sub hC).1, ?_⟩
  rw [h𝒞_un]; refine Subset.antisymm (sUnion_subset fun _ hC ↦ hC.2) fun x hxU ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  have hgap : ∀ a b : ℝ, a < b → ∃ z ∉ X, z ∈ Ioo a b := fun a b hab ↦ by
    by_contra hall; push Not at hall
    have hIoo : Ioo a b ⊆ X := fun z hz ↦ by_contra fun hn ↦ hall z hn hz
    obtain ⟨z, hz_not, hz_mem⟩ := isTotallyDisconnected_iff_lt.mp hX_td
      ((2 * a + b) / 3) (hIoo ⟨by linarith, by linarith⟩)
      ((a + 2 * b) / 3) (hIoo ⟨by linarith, by linarith⟩) (by linarith)
    exact hall z hz_not ⟨by linarith [hz_mem.1], by linarith [hz_mem.2]⟩
  obtain ⟨p, hp_not, hp_mem⟩ := hgap (x.1 - δ) x.1 (by linarith)
  obtain ⟨q, hq_not, hq_mem⟩ := hgap x.1 (x.1 + δ) (by linarith)
  have hC_closed : IsClosed (Subtype.val ⁻¹' Ioo p q : Set X) := by
    have heq : (Subtype.val ⁻¹' Ioo p q : Set X) = Subtype.val ⁻¹' Icc p q := by
      ext y; simp only [mem_preimage, mem_Ioo, mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩, fun ⟨h1, h2⟩ ↦
        ⟨lt_of_le_of_ne h1 fun h ↦ hp_not (h ▸ y.2),
          lt_of_le_of_ne h2 fun h ↦ hq_not (h.symm ▸ y.2)⟩⟩
    exact heq ▸ isClosed_Icc.preimage continuous_subtype_val
  refine mem_sUnion.mpr ⟨Subtype.val ⁻¹' Ioo p q,
    ⟨⟨hC_closed, isOpen_Ioo.preimage continuous_subtype_val⟩, fun y hy ↦ hball ?_⟩,
    hp_mem.2, hq_mem.1⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hp_mem.1, hy.1], by linarith [hq_mem.2, hy.2]⟩

end RealSets

/-! ### Point-finite open covers, Borel characterizations, and Lemma 2.2 -/

section PointFiniteCovers

/-- A family $\mathcal{U} \subseteq \mathcal{P}(X)$ is **point-finite** if every point of $X$
belongs to only finitely many members of $\mathcal{U}$. -/
def IsPointFinite {X : Type*} (𝒰 : Set (Set X)) : Prop :=
  ∀ x : X, {U ∈ 𝒰 | x ∈ U}.Finite

theorem isPointFinite_def {X : Type*} (𝒰 : Set (Set X)) :
    IsPointFinite 𝒰 = ∀ x : X, {U ∈ 𝒰 | x ∈ U}.Finite := by rfl

@[simp, grind =]
theorem isPointFinite_iff {X : Type*} {𝒰 : Set (Set X)} :
    IsPointFinite 𝒰 ↔ ∀ x : X, {U ∈ 𝒰 | x ∈ U}.Finite := by rfl

/-- The collection $\mathrm{PF}(X)$ of all countably infinite point-finite families of open sets in
$X$. -/
def pointFiniteOpenCovers (X : Type*) [TopologicalSpace X] : Set (Set (Set X)) :=
  {𝒰 | (∀ U ∈ 𝒰, IsOpen U) ∧ 𝒰.Countable ∧ 𝒰.Infinite ∧ IsPointFinite 𝒰}

theorem pointFiniteOpenCovers_def (X : Type*) [TopologicalSpace X] :
    pointFiniteOpenCovers X =
      {𝒰 | (∀ U ∈ 𝒰, IsOpen U) ∧ 𝒰.Countable ∧ 𝒰.Infinite ∧ IsPointFinite 𝒰} := by rfl

@[simp, grind =]
theorem mem_pointFiniteOpenCovers_iff {X : Type*} [TopologicalSpace X] {𝒰 : Set (Set X)} :
    𝒰 ∈ pointFiniteOpenCovers X ↔
      (∀ U ∈ 𝒰, IsOpen U) ∧ 𝒰.Countable ∧ 𝒰.Infinite ∧ IsPointFinite 𝒰 := by rfl

private lemma exists_seq_eventually_mem_of_hasUnionFinSelection_gamma
    {X : Type*} {𝒜 : Set (Set X)}
    (h𝒜_inter : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∩ V ∈ 𝒜)
    (h𝒜_union : ∀ U ∈ 𝒜, ∀ V ∈ 𝒜, U ∪ V ∈ 𝒜)
    (hUF : Topology.HasUnionFinSelection
      (Topology.countableSubfamilies (Topology.gammaCoversIn 𝒜)) (Topology.gammaCoversIn 𝒜))
    (C : ℕ → ℕ → Set X) (hC_mem : ∀ k m, C k m ∈ 𝒜)
    (hC_mono : ∀ k {m₁ m₂}, m₁ ≤ m₂ → C k m₁ ⊆ C k m₂)
    (hC_cov : ∀ k x, ∃ m, x ∈ C k m) :
    ∃ M : ℕ → ℕ, ∀ x : X, ∀ᶠ k in atTop, x ∈ C k (M k) := by
  classical
  let K : Set ℕ := {k : ℕ | ∀ m : ℕ, C k m ≠ univ}
  have hex_univ : ∀ k ∉ K, ∃ m, C k m = univ := fun k hk ↦ by simpa [K] using hk
  rcases K.finite_or_infinite with hK_fin | hK_inf
  · obtain ⟨N, hN⟩ := exists_forall_ge_notMem_of_finite hK_fin
    exact ⟨fun k ↦ if hk : k ∉ K then Classical.choose (hex_univ k hk) else 0, fun _ ↦
      eventually_atTop.mpr ⟨N, fun k hk ↦ by
        simp [hN k hk, Classical.choose_spec (hex_univ k (hN k hk))]⟩⟩
  · let eK : ℕ ≃ K := enumCountableInfinite (Set.to_countable K) hK_inf
    let φ : ℕ → ℕ := fun j ↦ (eK j).1
    obtain ⟨V, hV, hres⟩ :=
      (Topology.hasUnionFinSelection_countable_gammaCoversIn_gamma_iff_eventually_mem
        h𝒜_inter h𝒜_union).mp hUF (fun j ↦ range (C (φ j))) fun j ↦
          Topology.mem_countableSubfamilies_iff.mpr
            ⟨Topology.mem_gammaCoversIn_iff.mpr ⟨by rintro _ ⟨m, rfl⟩; exact hC_mem (φ j) m,
              Topology.isGammaCover_range_of_eventually_mem (eK j).2 fun x ↦ by
                obtain ⟨m₀, hm₀⟩ := hC_cov (φ j) x
                exact eventually_atTop.mpr ⟨m₀, fun m hm ↦ hC_mono (φ j) hm hm₀⟩⟩,
              countable_range _⟩
    have hex_b : ∀ j : ℕ, ∃ M : ℕ, ⋃₀ V j ⊆ C (φ j) M := fun j ↦ by
      have hex_idx : ∀ F : (hV j).2.toFinset, ∃ m : ℕ, C (φ j) m = F.1 :=
        fun F ↦ (hV j).1 ((hV j).2.mem_toFinset.mp F.2)
      choose idx hidx using hex_idx
      refine ⟨((hV j).2.toFinset.attach.image idx).sup id, fun x ⟨F, hF, hxF⟩ ↦ ?_⟩
      let F' : (hV j).2.toFinset := ⟨F, (hV j).2.mem_toFinset.mpr hF⟩
      exact hC_mono (φ j) (Finset.le_sup (f := id)
        (Finset.mem_image.mpr ⟨F', Finset.mem_attach _ _, rfl⟩)) ((hidx F').symm ▸ hxF)
    choose M_sub hM_sub using hex_b
    rcases hres with hevt | ⟨j₀, hj₀⟩
    · refine ⟨fun k ↦
          if hk : k ∈ K then M_sub (eK.symm ⟨k, hk⟩) else Classical.choose (hex_univ k hk),
        fun x ↦ ?_⟩
      obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (hevt x)
      refine eventually_atTop.mpr ⟨((Finset.range J₀).image φ).sup id + 1, fun k hk ↦ ?_⟩
      by_cases hkK : k ∈ K
      · let j := eK.symm ⟨k, hkK⟩
        have hφj : φ j = k := congrArg Subtype.val (eK.apply_symm_apply ⟨k, hkK⟩)
        exact (by simp [hkK, j, hφj] :
          C k (if hk : k ∈ K then M_sub (eK.symm ⟨k, hk⟩) else Classical.choose (hex_univ k hk)) =
            C (φ j) (M_sub j)) ▸
          hM_sub j (hJ₀ j (le_of_sup_image_range_lt (f := φ) (hφj.symm ▸ hk)))
      · simp [hkK, Classical.choose_spec (hex_univ k hkK)]
    · exact absurd (eq_univ_iff_forall.mpr fun x ↦ hM_sub j₀ (hj₀ ▸ mem_univ x))
        ((eK j₀).2 (M_sub j₀))

private lemma forall_measurable_nat_isEventuallyBoundedSeq_of_hasUnionFinSelection_gamma
    {X : Type*} [MeasurableSpace X]
    (hUF : Topology.HasUnionFinSelection
      (Topology.countableSubfamilies (Topology.gammaCoversIn {B : Set X | MeasurableSet B}))
      (Topology.gammaCoversIn {B : Set X | MeasurableSet B})) :
    ∀ g : X → ℕ → ℕ, Measurable g → Topology.IsEventuallyBoundedSeq (range g) := fun g hg ↦ by
  obtain ⟨b₀, hb₀⟩ := exists_seq_eventually_mem_of_hasUnionFinSelection_gamma
    (fun _ hA _ hB ↦ MeasurableSet.inter hA hB) (fun _ hA _ hB ↦ MeasurableSet.union hA hB)
    hUF (fun n m ↦ {x : X | g x n ≤ m})
    (fun n m ↦ ((measurable_pi_apply n).comp hg) (MeasurableSet.of_discrete (s := Iic m)))
    (fun _ _ _ hm _ hx ↦ le_trans hx hm)
    (fun n x ↦ show ∃ m, g x n ≤ m from ⟨g x n, le_rfl⟩)
  exact Topology.isEventuallyBoundedSeq_iff.mpr ⟨b₀, by rintro _ ⟨x, rfl⟩; exact hb₀ x⟩

/-- Equivalence `[cbc, Theorem 1]` between boundedness of measurable images in
$\mathbb{N}^{\mathbb{N}}$ and $S_1(\mathcal{B}_\Gamma, \mathcal{B}_\Gamma)$ for countable Borel
$\gamma$-covers. -/
theorem forall_measurable_nat_isEventuallyBoundedSeq_iff_hasSingleSelection_measurableGamma
    {X : Type*} [MeasurableSpace X] :
    (∀ g : X → ℕ → ℕ, Measurable g → Topology.IsEventuallyBoundedSeq (range g)) ↔
      Topology.HasSingleSelection
        (Topology.countableSubfamilies (Topology.gammaCoversIn {B : Set X | MeasurableSet B}))
        (Topology.gammaCoversIn {B : Set X | MeasurableSet B}) := by
  classical
  constructor
  · intro hbdd
    rw [Topology.hasSingleSelection_iff]
    intro ℱ hℱ
    choose B hB_inj hB_rng hB_univ hB_evt using fun n ↦
      (Topology.isGammaCover_iff_exists_injective_seq_of_countable
        (Topology.mem_countableSubfamilies_iff.mp (hℱ n)).2).mp
        (Topology.mem_gammaCoversIn_iff.mp
          (Topology.mem_countableSubfamilies_iff.mp (hℱ n)).1).2
    have hex : ∀ (x : X) (n : ℕ), ∃ M : ℕ, ∀ m ≥ M, x ∈ B n m :=
      fun x n ↦ eventually_atTop.mp (hB_evt n x)
    let g : X → ℕ → ℕ := fun x n ↦ Nat.find (hex x n)
    have hg_meas : Measurable g := measurable_natSeq_of_measurableSet_le g fun n M ↦ by
      have heq : {x : X | g x n ≤ M} = ⋂ m ≥ M, B n m := by
        ext x; simp only [mem_ofPred_eq, mem_iInter]
        exact ⟨fun hgm m hm ↦ Nat.find_spec (hex x n) m (hgm.trans hm),
          fun hall ↦ Nat.find_min' (hex x n) hall⟩
      refine heq ▸ MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ ?_
      exact (Topology.mem_gammaCoversIn_iff.mp
        (Topology.mem_countableSubfamilies_iff.mp (hℱ n)).1).1 ((hB_rng n).subset ⟨m, rfl⟩)
    obtain ⟨b₀, hb₀⟩ := Topology.isEventuallyBoundedSeq_iff.mp (hbdd g hg_meas)
    obtain ⟨u, hu_inj, hu_spec⟩ := exists_injective_selection_ge B hB_inj b₀
    refine ⟨u, fun n ↦ let ⟨m, _, hm⟩ := hu_spec n; hm ▸ (hB_rng n).subset ⟨m, rfl⟩,
      Topology.mem_gammaCoversIn_iff.mpr ⟨?_, ?_⟩⟩
    · rintro _ ⟨n, rfl⟩; obtain ⟨m, _, hm⟩ := hu_spec n
      exact hm ▸ (Topology.mem_gammaCoversIn_iff.mp
        (Topology.mem_countableSubfamilies_iff.mp (hℱ n)).1).1 ((hB_rng n).subset ⟨m, rfl⟩)
    · refine Topology.isGammaCover_range_of_injective_eventually_mem hu_inj
        (fun n ↦ let ⟨m, _, hm⟩ := hu_spec n; hm ▸ hB_univ n m) fun x ↦ ?_
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hb₀ (g x) ⟨x, rfl⟩)
      exact eventually_atTop.mpr ⟨N, fun n hn ↦
        let ⟨m, hm_ge, hm_eq⟩ := hu_spec n
        hm_eq ▸ Nat.find_spec (hex x n) m ((hN n hn).trans hm_ge)⟩
  · exact fun hBG ↦
      forall_measurable_nat_isEventuallyBoundedSeq_of_hasUnionFinSelection_gamma
        hBG.hasUnionFinSelection

/-- Equivalence
$S_1(\mathrm{PF}(X), \mathrm{PF}(X)) \iff S_1(\mathcal{F}_\Gamma, \mathcal{F}_\Gamma)$ between
single selection for point-finite open covers and for closed $\gamma$-covers. -/
theorem hasSingleSelection_pointFiniteOpenCovers_iff_closedGamma
    {X : Type*} [TopologicalSpace X] :
    Topology.HasSingleSelection (pointFiniteOpenCovers X) (pointFiniteOpenCovers X) ↔
      Topology.HasSingleSelection
        (Topology.gammaCoversIn {F : Set X | IsClosed F})
        (Topology.gammaCoversIn {F : Set X | IsClosed F}) := by
  classical
  rw [Topology.hasSingleSelection_iff, Topology.hasSingleSelection_iff]
  constructor
  · intro hPF ℱ hℱ
    choose ℱ' hℱ'_sub hℱ'_cnt hℱ'_gam using fun n ↦
      (Topology.mem_gammaCoversIn_iff.mp (hℱ n)).2.exists_countable_subset
    obtain ⟨u, hu_mem, _, _, hu_inf, hu_pf⟩ := hPF (fun n ↦ compl '' ℱ' n) fun n ↦ by
      have hgam := Topology.isGammaCover_iff.mp (hℱ'_gam n)
      refine ⟨?_, (hℱ'_cnt n).image _, hgam.2.1.image compl_injective.injOn, fun x ↦ ?_⟩
      · rintro _ ⟨F, hF, rfl⟩
        exact ((Topology.mem_gammaCoversIn_iff.mp (hℱ n)).1 (hℱ'_sub n hF)).isOpen_compl
      · refine ((hgam.2.2 x).image compl).subset ?_
        rintro _ ⟨⟨F, hF, rfl⟩, hxF⟩; exact ⟨F, ⟨hF, hxF⟩, rfl⟩
    let v : ℕ → Set X := compl ∘ u
    have hv_mem : ∀ n, v n ∈ ℱ n := fun n ↦
      let ⟨F, hF, hFeq⟩ := hu_mem n; (by simp [v, ← hFeq] : v n = F) ▸ hℱ'_sub n hF
    have hv_inf : (range v).Infinite := range_comp compl u ▸ hu_inf.image compl_injective.injOn
    have hv_cofin : ∀ x : X, {F ∈ range v | x ∉ F}.Finite := fun x ↦ by
      rw [range_comp]; refine ((hu_pf x).image compl).subset ?_
      rintro _ ⟨⟨U, hU, rfl⟩, hxU⟩; exact ⟨U, ⟨hU, not_not.mp hxU⟩, rfl⟩
    refine ⟨v, hv_mem, Topology.mem_gammaCoversIn_iff.mpr ⟨fun F ⟨n, hn⟩ ↦
      hn ▸ (Topology.mem_gammaCoversIn_iff.mp (hℱ n)).1 (hv_mem n),
      Topology.isGammaCover_iff.mpr
        ⟨Topology.isProperCover_iff.mpr ⟨ext fun x ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩, hv_inf, hv_cofin⟩⟩⟩
    · simp only [mem_sUnion, mem_univ, iff_true]
      obtain ⟨F, hFv, hxF⟩ := (hv_inf.sdiff (hv_cofin x)).nonempty
      exact ⟨F, hFv, not_not.mp fun hnot ↦ hxF ⟨hFv, hnot⟩⟩
    · exact (Topology.isProperCover_iff.mp (Topology.isGammaCover_iff.mp
        (Topology.mem_gammaCoversIn_iff.mp (hℱ n)).2).1).2 (hn ▸ hv_mem n)
  · intro hFG 𝒰 h𝒰
    obtain ⟨v, hv_mem, hv_gam⟩ := hFG (fun n ↦ compl '' (𝒰 n \ {∅})) fun n ↦ by
      have hU_diff_inf : (𝒰 n \ {∅}).Infinite := (h𝒰 n).2.2.1.sdiff (finite_singleton ∅)
      refine Topology.mem_gammaCoversIn_iff.mpr ⟨?_, Topology.isGammaCover_iff.mpr
        ⟨Topology.isProperCover_iff.mpr ⟨?_, ?_⟩,
          hU_diff_inf.image compl_injective.injOn, fun x ↦ ?_⟩⟩
      · rintro _ ⟨U, hU, rfl⟩; exact ((h𝒰 n).1 U hU.1).isClosed_compl
      · ext x; simp only [mem_sUnion, mem_univ, iff_true]
        obtain ⟨U, hU_diff, hxU⟩ := (hU_diff_inf.sdiff ((h𝒰 n).2.2.2 x)).nonempty
        exact ⟨Uᶜ, ⟨U, hU_diff, rfl⟩, fun hmem ↦ hxU ⟨hU_diff.1, hmem⟩⟩
      · rintro ⟨U, ⟨_, hne⟩, hUeq⟩; exact hne (compl_injective (hUeq.trans compl_empty.symm))
      · refine (((h𝒰 n).2.2.2 x).image compl).subset ?_
        rintro _ ⟨⟨U, hU, rfl⟩, hxU⟩; exact ⟨U, ⟨hU.1, not_not.mp hxU⟩, rfl⟩
    choose u hu_mem hu_eq using fun n ↦ hv_mem n
    have hv_rng : range v = compl '' range u := by
      rw [show v = compl ∘ u from funext fun n ↦ (hu_eq n).symm, range_comp]
    refine ⟨u, fun n ↦ (hu_mem n).1, by rintro _ ⟨n, rfl⟩; exact (h𝒰 n).1 (u n) (hu_mem n).1,
      countable_range u, Set.Infinite.of_image compl
        (hv_rng ▸ (Topology.isGammaCover_iff.mp
          (Topology.mem_gammaCoversIn_iff.mp hv_gam).2).2.1), fun x ↦ ?_⟩
    have hgam_cofin := (Topology.isGammaCover_iff.mp
      (Topology.mem_gammaCoversIn_iff.mp hv_gam).2).2.2 x
    refine Set.Finite.of_finite_image (f := compl) (hgam_cofin.subset ?_) compl_injective.injOn
    rintro _ ⟨U, ⟨⟨n, rfl⟩, hxU⟩, rfl⟩
    exact ⟨⟨n, (hu_eq n).symm⟩, fun h ↦ h hxU⟩

/-- Implication
$S_1(\mathcal{F}_\Gamma, \mathcal{F}_\Gamma) \implies
U_{\mathrm{fin}}(\mathcal{F}, \mathcal{F}_\Gamma)$
for countable closed covers and closed $\gamma$-covers. -/
theorem hasUnionFinSelection_closedProper_closedGamma_of_hasSingleSelection_closedGamma
    {X : Type*} [TopologicalSpace X]
    (hFG : Topology.HasSingleSelection
      (Topology.gammaCoversIn {F : Set X | IsClosed F})
      (Topology.gammaCoversIn {F : Set X | IsClosed F})) :
    Topology.HasUnionFinSelection
      (Topology.countableSubfamilies (Topology.properCoversIn {F : Set X | IsClosed F}))
      (Topology.gammaCoversIn {F : Set X | IsClosed F}) :=
  (Topology.hasUnionFinSelection_countable_properCoversIn_iff_gammaCoversIn
    (fun _ hF _ hG ↦ IsClosed.union hF hG) (Topology.gammaCoversIn {F : Set X | IsClosed F})).mpr
    hFG.hasUnionFinSelection

private def IsClosedGammaApprox {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ F G : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ (∀ n, IsClosed (G n)) ∧
    (∀ n, Disjoint (F n) (G n)) ∧
    (∀ x, (x ∈ A → ∀ᶠ n in atTop, x ∈ F n) ∧ (x ∉ A → ∀ᶠ n in atTop, x ∈ G n))

private lemma exists_closedGammaApprox_diagonal {X : Type*} [TopologicalSpace X]
    (hUF : Topology.HasUnionFinSelection
      (Topology.gammaCoversIn {F : Set X | IsClosed F})
      (Topology.gammaCoversIn {F : Set X | IsClosed F}))
    {S : ℕ → Set X} (hS : ∀ k, IsClosedGammaApprox (S k)) :
    ∃ F G : ℕ → Set X, (∀ k, IsClosed (F k)) ∧ (∀ k, IsClosed (G k)) ∧
      (∀ k, Disjoint (F k) (G k)) ∧
      (∀ x, ∀ᶠ k in atTop, (x ∈ S k → x ∈ F k) ∧ (x ∉ S k → x ∈ G k)) := by
  choose F₀ G₀ hF_cl hG_cl hdisj hlim using hS
  let C : ℕ → ℕ → Set X := fun k m ↦
    ⋂ j ≥ m, ((F₀ k j ∩ F₀ k (j + 1)) ∪ (G₀ k j ∩ G₀ k (j + 1)))
  obtain ⟨M, hM⟩ := exists_seq_eventually_mem_of_hasUnionFinSelection_gamma
    (fun _ hF _ hG ↦ IsClosed.inter hF hG) (fun _ hF _ hG ↦ IsClosed.union hF hG)
    (hUF.mono (Topology.countableSubfamilies_subset _) Subset.rfl) C
    (fun k m ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      ((hF_cl k j).inter (hF_cl k (j + 1))).union ((hG_cl k j).inter (hG_cl k (j + 1))))
    (fun k _ _ hm _ hx ↦ mem_iInter₂.mpr fun j hj ↦ mem_iInter₂.mp hx j (hm.trans hj))
    fun k x ↦ by
      by_cases hx : x ∈ S k
      · obtain ⟨N, hN⟩ := eventually_atTop.mp ((hlim k x).1 hx)
        exact ⟨N, mem_iInter₂.mpr fun j hj ↦ Or.inl ⟨hN j hj, hN (j + 1) (Nat.le_succ_of_le hj)⟩⟩
      · obtain ⟨N, hN⟩ := eventually_atTop.mp ((hlim k x).2 hx)
        exact ⟨N, mem_iInter₂.mpr fun j hj ↦ Or.inr ⟨hN j hj, hN (j + 1) (Nat.le_succ_of_le hj)⟩⟩
  refine ⟨fun k ↦ F₀ k (M k), fun k ↦ G₀ k (M k), fun k ↦ hF_cl k (M k),
    fun k ↦ hG_cl k (M k), fun k ↦ hdisj k (M k), fun x ↦ (hM x).mono fun k hxC ↦ ?_⟩
  have hprop : ∀ d : ℕ, (x ∈ F₀ k (M k) → x ∈ F₀ k (M k + d)) ∧
      (x ∈ G₀ k (M k) → x ∈ G₀ k (M k + d)) := fun d ↦ by
    induction d with
    | zero => exact ⟨id, id⟩
    | succ d ih =>
      rcases mem_iInter₂.mp hxC (M k + d) (Nat.le_add_right _ _) with ⟨hF1, hF2⟩ | ⟨hG1, hG2⟩
      · exact ⟨fun _ ↦ hF2, fun hxG ↦ absurd hF1 (disjoint_right.mp (hdisj k (M k + d)) (ih.2 hxG))⟩
      · exact ⟨fun hxF ↦ absurd hG1 (disjoint_left.mp (hdisj k (M k + d)) (ih.1 hxF)), fun _ ↦ hG2⟩
  have hdisj_or : x ∈ F₀ k (M k) ∨ x ∈ G₀ k (M k) :=
    (mem_iInter₂.mp hxC (M k) le_rfl).imp (fun h ↦ h.1) (fun h ↦ h.1)
  refine ⟨fun hxS ↦ hdisj_or.elim id fun hxG ↦ ?_, fun hxS ↦ hdisj_or.elim (fun hxF ↦ ?_) id⟩
  · obtain ⟨J, hJ⟩ := eventually_atTop.mp ((hlim k x).1 hxS)
    exact absurd (hJ (M k + J) (Nat.le_add_left _ _))
      (disjoint_right.mp (hdisj k (M k + J)) ((hprop J).2 hxG))
  · obtain ⟨J, hJ⟩ := eventually_atTop.mp ((hlim k x).2 hxS)
    exact absurd (hJ (M k + J) (Nat.le_add_left _ _))
      (disjoint_left.mp (hdisj k (M k + J)) ((hprop J).1 hxF))

private lemma isClosedGammaApprox_of_measurableSet {X : Type*} [TopologicalSpace X]
    [PerfectlyNormalSpace X] [m₀ : MeasurableSpace X] [hborel : BorelSpace X]
    (hUF : Topology.HasUnionFinSelection
      (Topology.gammaCoversIn {F : Set X | IsClosed F})
      (Topology.gammaCoversIn {F : Set X | IsClosed F}))
    {s : Set X} (hs : @MeasurableSet X m₀ s) : IsClosedGammaApprox s := by
  have hclosed : ∀ F : Set X, IsClosed F → IsClosedGammaApprox F := fun F hF ↦ by
    obtain ⟨ψ, hψ_zero, hψ_Icc⟩ :=
      perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mp inferInstance F hF
    refine ⟨fun _ ↦ F, fun n ↦ {x | 1 / (n + 1 : ℝ) ≤ ψ x}, fun _ ↦ hF,
      fun _ ↦ isClosed_Ici.preimage ψ.continuous, fun n ↦ disjoint_left.mpr fun x hxF hle ↦ by
        have hψ0 : ψ x = 0 := by simpa using (hψ_zero ▸ hxF : x ∈ ψ ⁻¹' {0})
        linarith [mem_ofPred_eq.mp hle, show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity],
      fun x ↦ ⟨fun hxF ↦ Eventually.of_forall fun _ ↦ hxF, fun hxF ↦ by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_of_le_of_ne (hψ_Icc x).1 fun h0 ↦
          hxF (by rw [hψ_zero]; exact mem_preimage.mpr (mem_singleton_iff.mpr h0.symm)))
        exact eventually_atTop.mpr ⟨N, fun n hn ↦ (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le⟩⟩⟩
  have hcompl : ∀ A : Set X, IsClosedGammaApprox A → IsClosedGammaApprox Aᶜ :=
    fun A ⟨F, G, hF, hG, hdisj, hlim⟩ ↦ ⟨G, F, hG, hF, fun n ↦ (hdisj n).symm,
      fun x ↦ ⟨fun h ↦ (hlim x).2 h, fun h ↦ (hlim x).1 (not_not.mp h)⟩⟩
  have hunion : ∀ A B : Set X, IsClosedGammaApprox A → IsClosedGammaApprox B →
      IsClosedGammaApprox (A ∪ B) :=
        fun A B ⟨F₁, G₁, hF₁, hG₁, hd₁, hl₁⟩ ⟨F₂, G₂, hF₂, hG₂, hd₂, hl₂⟩ ↦
    ⟨fun n ↦ F₁ n ∪ F₂ n, fun n ↦ G₁ n ∩ G₂ n, fun n ↦ (hF₁ n).union (hF₂ n),
      fun n ↦ (hG₁ n).inter (hG₂ n),
      fun n ↦ disjoint_union_left.mpr
        ⟨(hd₁ n).mono_right inter_subset_left, (hd₂ n).mono_right inter_subset_right⟩,
      fun x ↦ ⟨fun h ↦ h.elim (fun ha ↦ ((hl₁ x).1 ha).mono fun _ ↦ Or.inl)
          (fun hb ↦ ((hl₂ x).1 hb).mono fun _ ↦ Or.inr),
        fun h ↦ (((hl₁ x).2 (not_or.mp h).1).and ((hl₂ x).2 (not_or.mp h).2)).mono
          fun _ hp ↦ hp⟩⟩
  let m : MeasurableSpace X :=
    { MeasurableSet' := IsClosedGammaApprox
      measurableSet_empty := hclosed ∅ isClosed_empty
      measurableSet_compl := hcompl
      measurableSet_iUnion := fun A hA ↦ by
        let B : ℕ → Set X := Nat.rec (A 0) fun k prev ↦ prev ∪ A (k + 1)
        have hB_mono : ∀ {i k}, i ≤ k → B i ⊆ B k := fun {i k} hik ↦
          Nat.le_induction Subset.rfl (fun _ _ ih ↦ ih.trans subset_union_left) k hik
        have hAB : ∀ i, A i ⊆ B i := Nat.rec Subset.rfl fun _ _ ↦ subset_union_right
        have hBA : ∀ k, B k ⊆ ⋃ i, A i :=
          Nat.rec (subset_iUnion A 0) fun k ih ↦ union_subset ih (subset_iUnion A (k + 1))
        have hB : ∀ k, IsClosedGammaApprox (B k) :=
          Nat.rec (motive := fun k ↦ IsClosedGammaApprox (B k)) (hA 0)
            fun k ih ↦ hunion _ _ ih (hA (k + 1))
        obtain ⟨F, G, hF, hG, hdisj, hlim⟩ := exists_closedGammaApprox_diagonal hUF hB
        refine ⟨F, G, hF, hG, hdisj, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
        · obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hx
          obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim x)
          exact eventually_atTop.mpr ⟨max K i₀, fun k hk ↦ (hK k ((le_max_left _ _).trans hk)).1
            (hB_mono ((le_max_right _ _).trans hk) (hAB i₀ hi₀))⟩
        · exact (hlim x).mono fun k hk ↦ hk.2 fun hxB ↦ hx (hBA k hxB) }
  have hle : m₀ ≤ m := by
    rw [hborel.measurable_eq, borel]
    exact MeasurableSpace.generateFrom_le fun U hU ↦ by
      change IsClosedGammaApprox U; simpa using hcompl Uᶜ (hclosed Uᶜ hU.isClosed_compl)
  exact (hle s hs : @MeasurableSet X m s)

/-- Theorem of Bukovsk\'y--Rec{\l}aw--Repick\'y (`[BRR91, Corollary 5.3]`): on a perfectly normal
space with its Borel $\sigma$-algebra, $U_{\mathrm{fin}}(\mathcal{F}_\Gamma, \mathcal{F}_\Gamma)$
implies that every Borel measurable map $X \to \mathbb{N}^{\mathbb{N}}$ has eventually bounded
range. -/
theorem forall_borelMeasurable_nat_isEventuallyBoundedSeq_of_hasUnionFinSelection_closedGamma
    {X : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X] [MeasurableSpace X] [BorelSpace X]
    (hUF : Topology.HasUnionFinSelection
      (Topology.gammaCoversIn {F : Set X | IsClosed F})
      (Topology.gammaCoversIn {F : Set X | IsClosed F})) :
    ∀ g : X → ℕ → ℕ, Measurable g → Topology.IsEventuallyBoundedSeq (range g) := by
  intro g hg
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  obtain ⟨F, G, hF_cl, _, hdisj, hlim⟩ := exists_closedGammaApprox_diagonal hUF fun k ↦
    isClosedGammaApprox_of_measurableSet hUF
      (((measurable_pi_apply (e k).1).comp hg) (MeasurableSet.of_discrete (s := Iic (e k).2)))
  let U : ℕ → ℕ → Set X := fun n M ↦ ⋃ m ≤ M, F (e.symm (n, m))
  have hU_cov : ∀ n x, ∃ M, x ∈ U n M := fun n x ↦ by
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hlim x)
    let M : ℕ := max (g x n) (((Finset.range K₀).image fun k ↦ (e k).2).sup id + 1)
    have hK_le : K₀ ≤ e.symm (n, M) :=
      le_of_sup_image_range_lt (f := fun k ↦ (e k).2) (by simp [M])
    refine ⟨M, mem_iUnion₂.mpr ⟨M, le_rfl, (hK₀ _ hK_le).1 ?_⟩⟩
    exact show g x (e (e.symm (n, M))).1 ≤ (e (e.symm (n, M))).2 by simp [M]
  obtain ⟨b₀, hb₀⟩ := exists_seq_eventually_mem_of_hasUnionFinSelection_gamma
    (fun _ hF _ hG ↦ IsClosed.inter hF hG) (fun _ hF _ hG ↦ IsClosed.union hF hG)
    (hUF.mono (Topology.countableSubfamilies_subset _) Subset.rfl) U
    (fun n M ↦ (finite_le_nat M).isClosed_biUnion fun m _ ↦ hF_cl _)
    (fun n _ _ hM _ hx ↦ by
      obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.mp hx; exact mem_iUnion₂.mpr ⟨m, hm.trans hM, hxm⟩) hU_cov
  refine Topology.isEventuallyBoundedSeq_iff.mpr ⟨b₀, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hlim x)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hb₀ x)
  let N₀ : ℕ := ((Finset.range K₀).image fun k ↦ (e k).1).sup id + 1
  refine eventually_atTop.mpr ⟨max N₁ N₀, fun n hn ↦ ?_⟩
  obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.mp (hN₁ n ((le_max_left _ _).trans hn))
  have hK_le : K₀ ≤ e.symm (n, m) :=
    le_of_sup_image_range_lt (f :=
      fun k ↦ (e k).1) (by simpa [N₀] using (le_max_right N₁ N₀).trans hn)
  by_contra hgt; push Not at hgt
  exact disjoint_left.mp (hdisj _) hxm
    ((hK₀ _ hK_le).2 (by simpa using (lt_of_le_of_lt hm hgt).not_ge))

/-- Forward direction of Lemma 2.2: if every measurable map $X \to \mathbb{N}^{\mathbb{N}}$ has
eventually bounded range, then $X$ satisfies $S_1(\mathrm{PF}(X), \mathrm{PF}(X))$. -/
theorem hasSingleSelection_pointFiniteOpenCovers_of_forall_measurable_nat_isEventuallyBoundedSeq
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (hbdd : ∀ g : X → ℕ → ℕ, Measurable g → Topology.IsEventuallyBoundedSeq (range g)) :
    Topology.HasSingleSelection (pointFiniteOpenCovers X) (pointFiniteOpenCovers X) := by
  have hBG :=
    forall_measurable_nat_isEventuallyBoundedSeq_iff_hasSingleSelection_measurableGamma.mp hbdd
  rw [hasSingleSelection_pointFiniteOpenCovers_iff_closedGamma, Topology.hasSingleSelection_iff]
  intro ℱ hℱ
  choose ℱ' hℱ'_sub hℱ'_cnt hℱ'_gam using fun n ↦
    (Topology.mem_gammaCoversIn_iff.mp (hℱ n)).2.exists_countable_subset
  obtain ⟨v, hv_mem, hv_gam⟩ := Topology.hasSingleSelection_iff.mp hBG ℱ' fun n ↦
    Topology.mem_countableSubfamilies_iff.mpr ⟨Topology.mem_gammaCoversIn_iff.mpr
      ⟨fun F hF ↦ ((Topology.mem_gammaCoversIn_iff.mp (hℱ n)).1 (hℱ'_sub n hF)).measurableSet,
        hℱ'_gam n⟩, hℱ'_cnt n⟩
  exact ⟨v, fun n ↦ hℱ'_sub n (hv_mem n), Topology.mem_gammaCoversIn_iff.mpr
    ⟨by rintro _ ⟨n,
      rfl⟩; exact (Topology.mem_gammaCoversIn_iff.mp (hℱ n)).1 (hℱ'_sub n (hv_mem n)),
      (Topology.mem_gammaCoversIn_iff.mp hv_gam).2⟩⟩

/-- Converse direction of Lemma 2.2: on a perfectly normal space with its Borel $\sigma$-algebra,
$S_1(\mathrm{PF}(X), \mathrm{PF}(X))$ implies that every Borel measurable map
$X \to \mathbb{N}^{\mathbb{N}}$ has eventually bounded range. -/
theorem
    forall_borelMeasurable_nat_isEventuallyBoundedSeq_of_hasSingleSelection_pointFiniteOpenCovers
    {X : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X] [MeasurableSpace X] [BorelSpace X]
    (hPF : Topology.HasSingleSelection (pointFiniteOpenCovers X) (pointFiniteOpenCovers X)) :
    ∀ g : X → ℕ → ℕ, Measurable g → Topology.IsEventuallyBoundedSeq (range g) :=
  forall_borelMeasurable_nat_isEventuallyBoundedSeq_of_hasUnionFinSelection_closedGamma
    (hasSingleSelection_pointFiniteOpenCovers_iff_closedGamma.mp hPF).hasUnionFinSelection

/-- **Lemma 2.2**: For every perfectly normal topological space $X$ equipped with its Borel
$\sigma$-algebra, $S_1(\mathrm{PF}(X), \mathrm{PF}(X))$ holds if and only if every Borel
measurable map $X \to \mathbb{N}^{\mathbb{N}}$ has eventually bounded range. -/
theorem hasSingleSelection_pointFiniteOpenCovers_iff
    {X : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X] [MeasurableSpace X] [BorelSpace X] :
    Topology.HasSingleSelection (pointFiniteOpenCovers X) (pointFiniteOpenCovers X) ↔
      ∀ g : X → ℕ → ℕ, Measurable g → Topology.IsEventuallyBoundedSeq (range g) :=
  ⟨forall_borelMeasurable_nat_isEventuallyBoundedSeq_of_hasSingleSelection_pointFiniteOpenCovers,
    hasSingleSelection_pointFiniteOpenCovers_of_forall_measurable_nat_isEventuallyBoundedSeq⟩

/-- Specialization of Lemma 2.2 to real sets. -/
theorem hasSingleSelection_pointFiniteOpenCovers_iff_of_isRealSet
    {X : Type*} [TopologicalSpace X] (hX : IsRealSet X) [MeasurableSpace X] [BorelSpace X] :
    Topology.HasSingleSelection (pointFiniteOpenCovers X) (pointFiniteOpenCovers X) ↔
      ∀ g : X → ℕ → ℕ, Measurable g → Topology.IsEventuallyBoundedSeq (range g) :=
  have := hX.perfectlyNormalSpace
  hasSingleSelection_pointFiniteOpenCovers_iff

end PointFiniteCovers

/-! ### Necessity of perfect normality in Lemma 2.2 and $\mathbb{N}$ witnesses -/

section ParticularPointCounterexample

/-- Wrapper around $\mathbb{N}^{\mathbb{N}}$ equipped with the particular-point topology
distinguishing the constant zero sequence `fun _ ↦ 0` and its Borel $\sigma$-algebra. -/
@[ext] structure ParticularPointBaireSpace : Type where
  /-- Underlying sequence in $\mathbb{N}^{\mathbb{N}}$. -/
  val : ℕ → ℕ

instance instTopologicalSpaceParticularPointBaireSpace :
    TopologicalSpace ParticularPointBaireSpace where
  IsOpen U := U = ∅ ∨ (⟨fun _ ↦ 0⟩ : ParticularPointBaireSpace) ∈ U
  isOpen_univ := Or.inr (mem_univ _)
  isOpen_inter s t hU hV := hU.elim (fun h ↦ Or.inl (h ▸ empty_inter t))
    fun h0U ↦ hV.elim (fun h ↦ Or.inl (h ▸ inter_empty s)) fun h0V ↦ Or.inr ⟨h0U, h0V⟩
  isOpen_sUnion 𝒮 h𝒮 := by
    by_cases hne : ∃ U ∈ 𝒮, U ≠ ∅
    · obtain ⟨U, hU𝒮, hUne⟩ := hne
      rcases h𝒮 U hU𝒮 with rfl | h0
      · exact absurd rfl hUne
      · exact Or.inr (mem_sUnion_of_mem h0 hU𝒮)
    · push Not at hne; exact Or.inl (sUnion_eq_empty.mpr hne)

@[simp, grind =]
theorem isOpen_particularPointBaireSpace_iff {U : Set ParticularPointBaireSpace} :
    IsOpen U ↔ U = ∅ ∨ (⟨fun _ ↦ 0⟩ : ParticularPointBaireSpace) ∈ U := by rfl

instance instMeasurableSpaceParticularPointBaireSpace :
    MeasurableSpace ParticularPointBaireSpace := borel ParticularPointBaireSpace

instance instBorelSpaceParticularPointBaireSpace :
    BorelSpace ParticularPointBaireSpace := ⟨rfl⟩

/-- `ParticularPointBaireSpace` admits no countably infinite point-finite open covers. -/
theorem pointFiniteOpenCovers_particularPointBaireSpace_eq_empty :
    pointFiniteOpenCovers ParticularPointBaireSpace = ∅ := by
  ext 𝒰; simp only [mem_pointFiniteOpenCovers_iff, mem_empty_iff_false, iff_false]
  rintro ⟨hopen, _, hinf, hpf⟩
  exact (hinf.sdiff (finite_singleton ∅)) ((hpf ⟨fun _ ↦ 0⟩).subset fun U ⟨hU, hne⟩ ↦
    ⟨hU, (isOpen_particularPointBaireSpace_iff.mp (hopen U hU)).resolve_left hne⟩)

/-- Consequently `ParticularPointBaireSpace` satisfies $S_1(\mathrm{PF}, \mathrm{PF})$ vacuously. -/
theorem hasSingleSelection_pointFiniteOpenCovers_particularPointBaireSpace :
    Topology.HasSingleSelection
      (pointFiniteOpenCovers ParticularPointBaireSpace)
      (pointFiniteOpenCovers ParticularPointBaireSpace) :=
  Topology.hasSingleSelection_iff.mpr fun 𝒰 h𝒰 ↦ by
    have h0 := h𝒰 0
    rw [pointFiniteOpenCovers_particularPointBaireSpace_eq_empty] at h0
    exact h0.elim

/-- Every subset of `ParticularPointBaireSpace` is Borel measurable, so the projection
`ParticularPointBaireSpace.val` is Borel measurable with unbounded range. -/
theorem exists_borelMeasurable_unbounded_particularPointBaireSpace :
    ∃ g : ParticularPointBaireSpace → ℕ → ℕ,
      Measurable g ∧ ¬ Topology.IsEventuallyBoundedSeq (range g) := by
  refine ⟨ParticularPointBaireSpace.val, fun s _ ↦ ?_, fun hbdd ↦ ?_⟩
  · by_cases h0 : (⟨fun _ ↦ 0⟩ : ParticularPointBaireSpace) ∈ ParticularPointBaireSpace.val ⁻¹' s
    · exact (isOpen_particularPointBaireSpace_iff.mpr (Or.inr h0)).measurableSet
    · exact (isOpen_compl_iff.mp
        (isOpen_particularPointBaireSpace_iff.mpr (Or.inr h0))).measurableSet
  · obtain ⟨b₀, hb₀⟩ := Topology.isEventuallyBoundedSeq_iff.mp hbdd
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hb₀ (fun n ↦ b₀ n + 1) ⟨⟨fun n ↦ b₀ n + 1⟩, rfl⟩)
    exact Nat.not_succ_le_self (b₀ N) (hN N le_rfl)

/-- `ParticularPointBaireSpace` is not perfectly normal. -/
theorem not_perfectlyNormalSpace_particularPointBaireSpace :
    ¬ PerfectlyNormalSpace ParticularPointBaireSpace := by
  intro hPN
  let p₀ : ParticularPointBaireSpace := ⟨fun _ ↦ 0⟩
  let p₁ : ParticularPointBaireSpace := ⟨fun _ ↦ 1⟩
  have hne : p₀ ≠ p₁ := fun h ↦ by
    have := congrArg (fun p : ParticularPointBaireSpace ↦ p.val 0) h; norm_num [p₀, p₁] at this
  obtain ⟨f, hf_zero, _⟩ := perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mp hPN {p₁}
    (isOpen_compl_iff.mp (isOpen_particularPointBaireSpace_iff.mpr (Or.inr hne)))
  have hf1 : f p₁ = 0 := mem_singleton_iff.mp (mem_preimage.mp (hf_zero ▸ mem_singleton p₁))
  have hf0_ne : f p₀ ≠ 0 := fun h0 ↦ hne
    (mem_singleton_iff.mp (hf_zero.symm ▸ mem_preimage.mpr (mem_singleton_iff.mpr h0)))
  have hp1_mem : p₁ ∈ f ⁻¹' Metric.ball 0 (|f p₀| / 2) := by simp [hf1, abs_pos.mpr hf0_ne]
  rcases isOpen_particularPointBaireSpace_iff.mp
      (Metric.isOpen_ball.preimage f.continuous) with hU_emp | hp0_mem
  · exact absurd (hU_emp ▸ hp1_mem) (notMem_empty p₁)
  · simp only [mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at hp0_mem
    linarith [abs_pos.mpr hf0_ne]

/-- Disproof showing that Lemma 2.2 fails for arbitrary Borel topological spaces without
`PerfectlyNormalSpace`. -/
theorem not_forall_topologicalSpace_lemma_PF :
    ¬ ∀ (X : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X],
      (Topology.HasSingleSelection (pointFiniteOpenCovers X) (pointFiniteOpenCovers X) ↔
        ∀ g : X → ℕ → ℕ, Measurable g → Topology.IsEventuallyBoundedSeq (range g)) := fun h ↦
  let ⟨g, hg_meas, hg_unbdd⟩ := exists_borelMeasurable_unbounded_particularPointBaireSpace
  hg_unbdd ((h ParticularPointBaireSpace).mp
    hasSingleSelection_pointFiniteOpenCovers_particularPointBaireSpace g hg_meas)

/-- Non-degenerate witness on $\mathbb{N}$: the singleton family $\{\{n\} \mid n \in \mathbb{N}\}$
belongs to $\mathrm{PF}(\mathbb{N})$. -/
theorem exists_mem_pointFiniteOpenCovers_nat :
    ∃ 𝒰 : Set (Set ℕ), 𝒰 ∈ pointFiniteOpenCovers ℕ := by
  refine ⟨range (fun n : ℕ ↦ ({n} : Set ℕ)), fun _ _ ↦ isOpen_discrete _,
    countable_range _, infinite_range_of_injective (fun _ _ h ↦ singleton_injective h),
    fun x ↦ (finite_singleton ({x} : Set ℕ)).subset ?_⟩
  rintro _ ⟨⟨n, rfl⟩, hx⟩; simp [← mem_singleton_iff.mp hx]

/-- Non-degenerate witness on $\mathbb{N}$: $\mathbb{N}$ satisfies
$S_1(\mathrm{PF}, \mathrm{PF})$. -/
theorem hasSingleSelection_pointFiniteOpenCovers_nat :
    Topology.HasSingleSelection (pointFiniteOpenCovers ℕ) (pointFiniteOpenCovers ℕ) :=
  (hasSingleSelection_pointFiniteOpenCovers_iff_of_isRealSet isRealSet_nat).mpr fun g _ ↦
    Topology.isEventuallyBoundedSeq_iff.mpr
      ⟨fun n ↦ (Finset.range (n + 1)).sup (fun x ↦ g x n), by
        rintro _ ⟨x, rfl⟩
        exact eventually_atTop.mpr ⟨x, fun n hn ↦
          Finset.le_sup (f := fun x ↦ g x n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))⟩⟩

end ParticularPointCounterexample

end Papers.arxiv_2301_13158
