module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miquel Ortega, Juanjo Rué, Oriol Serra,
   "Product-free sets in the free group", arXiv:2302.03748, https://arxiv.org/abs/2302.03748,
   DOI: https://doi.org/10.1112/mtk.12255. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ProductFree
public import Papers.arxiv_2302_03748.LayerMeasure

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Sharp `1 / k` Upper Density Bound for Strongly `k`-Product-Free Sets in Free Semigroups

This module proves the sharp `1 / k` upper asymptotic density bound for strongly `k`-product-free
subsets (`k ≥ 2`) of the free semigroup `FreeSemigroup α` over any finite alphabet `α`, together
with the tight length-residue witness achieving density `1 / k`:

1. **Product-set layer measure estimates (`M = 1`)**: Exact decomposition, upper bound, and
   single-step and iterated lower bounds for `(FS.layerMeasure α).real` on product sets
   `W * A` when `W` has unique products in `H ⊇ A`.
2. **Unique-products density bound**: For a dense subsemigroup `H ⊆ FreeSemigroup α`, strongly
   `k`-product-free `S ⊆ H`, and finite `W ⊆ S` with unique products in `H`,
   `relUpperLayerDensity H S ≤ (∑ i ∈ Finset.range k, ((layerMeasure α).real W) ^ i)⁻¹`.
3. **Right-cone `ε`-regularity and unique-products criterion**: Cone length `coneLen`,
   `ε`-regularity `IsEpsRegular` on `rightCone w`, right-cone product identities, and the
   length-gap plus divisor-freeness criterion for unique products in `rightCone w`.
4. **Pseudorandom density bound**: Finite-step layer accumulation yields
   `d * ∑ i ∈ Finset.range k, (d / (d + 2 * ε)) ^ i ≤ 1` for `ε`-regular strongly
   `k`-product-free `S ⊆ rightCone w`.
5. **Density increment and main bound**: Every subset admits an `ε`-regular right cone without
   decreasing upper density; sending `ε → 0⁺` yields `upperLayerDensity S ≤ 1 / (k : ℝ)`.
6. **Sharpness witness**: `FS.lengthModOneSet α k = {w | w.length % k = 1}` is
   strongly `k`-product-free and has `upperLayerDensity = 1 / (k : ℝ)` whenever `[Nonempty α]`.

## Main declarations

- `FS.layerMeasure_real_singleton_mul`,
  `FS.layerMeasure_real_image_mul_left`,
  `FS.layerMeasure_real_mul_inter_ballSet_eq`,
  `FS.layerMeasure_real_mul_inter_ballSet_le`,
  `FS.layerMeasure_real_mul_inter_ballSet_ge`,
  `FS.exists_const_iterate_mul_layerMeasure_real_ge`.
- `FS.eventually_layerMeasure_real_inter_ballSet_pos`,
  `FS.tendsto_layerMeasure_real_inter_ballSet_atTop`,
  `FS.relUpperLayerDensity_le_of_hasUniqueMulProductsIn`.
- `FS.coneLen`, `FS.IsEpsRegular`, `FS.IsEpsRegular.mono_eps`,
  `FS.singleton_mul_rightCone_none`, `FS.singleton_mul_rightCone_some`,
  `FS.mul_mem_rightCone_some_of_mem`,
  `FS.hasUniqueMulProductsIn_rightCone_of_length_gap`.
- `FS.relUpperLayerDensity_rightCone_mul_geom_le`.
- `FS.exists_rightCone_isEpsRegular`,
  `FS.upperLayerDensity_le_inv_of_isStronglyMulFree`.
- `FS.lengthModOneSet`, `FS.of_mem_lengthModOneSet`,
  `FS.isStronglyMulFree_lengthModOneSet`, `FS.upperLayerDensity_lengthModOneSet`,
  `FS.exists_isStronglyMulFree_upperLayerDensity_eq`,
  `FS.nonvacuity_upperLayerDensity_le_inv_of_isStronglyMulFree`.

## Source correspondence

Corresponds to `kproductfree.tex`:
-  (Section 1 & Section 4 ):
  `FS.upperLayerDensity_le_inv_of_isStronglyMulFree`,
  `FS.lengthModOneSet`, `FS.of_mem_lengthModOneSet`,
  `FS.isStronglyMulFree_lengthModOneSet`, `FS.upperLayerDensity_lengthModOneSet`,
  `FS.exists_isStronglyMulFree_upperLayerDensity_eq`,
  `FS.nonvacuity_upperLayerDensity_le_inv_of_isStronglyMulFree`.
-  (Section 3, `M = 1` free-semigroup analog):
  `FS.layerMeasure_real_mul_inter_ballSet_le`,
  `FS.layerMeasure_real_mul_inter_ballSet_ge`,
  `FS.exists_const_iterate_mul_layerMeasure_real_ge`,
  `FS.relUpperLayerDensity_le_of_hasUniqueMulProductsIn`.
-  and  (Section 3, `M = 1`
  free-semigroup analog):
  `FS.coneLen`, `FS.IsEpsRegular`,
  `FS.hasUniqueMulProductsIn_rightCone_of_length_gap`,
  `FS.relUpperLayerDensity_rightCone_mul_geom_le`,
  `FS.exists_rightCone_isEpsRegular`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset Pointwise

namespace Papers.arxiv_2302_03748

open scoped FS

namespace FS

open _root_.FreeSemigroup

/-! ### 1. Word prefix helpers and product-set layer measure estimates -/

private def toWordList {α : Type*} (w : FreeSemigroup α) : List α := w.head :: w.tail
private lemma toWordList_mul {α : Type*} (u v : FreeSemigroup α) :
    toWordList (u * v) = toWordList u ++ toWordList v := rfl
private lemma length_toWordList {α : Type*} (w : FreeSemigroup α) :
    (toWordList w).length = w.length := rfl
private lemma toWordList_injective {α : Type*} : Function.Injective (toWordList (α := α)) := by
  rintro ⟨a₁, l₁⟩ ⟨a₂, l₂⟩ h; injection h with ha hl; subst ha hl; rfl
private lemma word_length_pos {α : Type*} (w : FreeSemigroup α) : 0 < w.length :=
  Nat.succ_pos _

private lemma mul_eq_mul_of_length_eq {α : Type*} {u₁ x₁ u₂ x₂ : FreeSemigroup α}
    (heq : u₁ * x₁ = u₂ * x₂) (hlen : u₁.length = u₂.length) : u₁ = u₂ ∧ x₁ = x₂ := by
  have h := List.append_inj (by simpa only [toWordList_mul] using congrArg toWordList heq)
    (by simpa only [length_toWordList] using hlen)
  exact ⟨toWordList_injective h.1, toWordList_injective h.2⟩

private lemma eq_mul_of_mul_eq_mul_of_length_lt {α : Type*} {u₁ x₁ u₂ x₂ : FreeSemigroup α}
    (heq : u₁ * x₁ = u₂ * x₂) (hlt : u₁.length < u₂.length) :
    ∃ t : FreeSemigroup α, u₁ * t = u₂ ∧ t * x₂ = x₁ := by
  have hlist : toWordList u₁ ++ toWordList x₁ = toWordList u₂ ++ toWordList x₂ := by
    simpa only [toWordList_mul] using congrArg toWordList heq
  rcases List.append_eq_append_iff.mp hlist with ⟨a, hu₂, hx₁⟩ | ⟨a, hu₁, _⟩
  · cases a with
    | nil =>
      have := congrArg List.length hu₂
      simp only [List.append_nil, length_toWordList] at this; omega
    | cons c l =>
      exact ⟨⟨c, l⟩, toWordList_injective (by rw [toWordList_mul]; exact hu₂.symm),
        toWordList_injective (by rw [toWordList_mul]; exact hx₁.symm)⟩
  · have := congrArg List.length hu₁
    simp only [List.length_append, length_toWordList] at this; omega

private lemma one_le_sum_range_pow {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ ∑ i ∈ Finset.range k, x ^ i := by
  have h0 : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  simpa using Finset.single_le_sum (f := fun i ↦ x ^ i) (fun i _ ↦ pow_nonneg hx i) h0

private lemma tendsto_sum_range_pow {u : ℕ → ℝ} {a : ℝ}
    (hu : Filter.Tendsto u Filter.atTop (nhds a)) (k : ℕ) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range k, (u n) ^ i) Filter.atTop
      (nhds (∑ i ∈ Finset.range k, a ^ i)) := by
  induction k with
  | zero => simp
  | succ k ih => simpa only [Finset.sum_range_succ] using ih.add (hu.pow k)

/-- Singleton layer measure on `FreeSemigroup α` is multiplicative:
`μ({w * a}) = μ({w}) * μ({a})`. -/
theorem layerMeasure_real_singleton_mul {α : Type*} (w a : FreeSemigroup α) :
    (layerMeasure α).real {w * a} = (layerMeasure α).real {w} * (layerMeasure α).real {a} := by
  rw [layerMeasure_real_singleton, layerMeasure_real_singleton, layerMeasure_real_singleton,
    length_mul, pow_add, mul_inv]

/-- Left multiplication by a word `w` scales `(layerMeasure α).real` of any finite subset `B`
by `(layerMeasure α).real {w}`. -/
theorem layerMeasure_real_image_mul_left {α : Type*} [Finite α]
    (w : FreeSemigroup α) {B : Set (FreeSemigroup α)} (hB : B.Finite) :
    (layerMeasure α).real ((w * ·) '' B) = (layerMeasure α).real {w} * (layerMeasure α).real B := by
  classical
  have himg : ((w * ·) '' B).Finite := hB.image (w * ·)
  have htoFinset : himg.toFinset = hB.toFinset.image (w * ·) := by ext z; simp
  rw [layerMeasure_real_eq_sum_toFinset himg, htoFinset,
    Finset.sum_image (fun _ _ _ _ h ↦ mul_left_cancel h),
    layerMeasure_real_eq_sum_toFinset hB, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ layerMeasure_real_singleton_mul w a

private lemma length_add_le_iff {α : Type*} (w a : FreeSemigroup α) (n : ℕ) :
    w.length + a.length ≤ n ↔ a.length ≤ n - w.length := by
  have ha : 1 ≤ a.length := word_length_pos a; omega

/-- Exact layer-measure decomposition of `(W * A) ∩ ballSet α n` when `W` is finite and has unique
products in `H ⊇ A`. -/
theorem layerMeasure_real_mul_inter_ballSet_eq {α : Type*} [Finite α]
    {W H A : Set (FreeSemigroup α)} (hW : W.Finite) (hAH : A ⊆ H)
    (hWuniq : Set.HasUniqueMulProductsIn W H) (n : ℕ) :
    (layerMeasure α).real ((W * A) ∩ ballSet α n) =
      ∑ w ∈ hW.toFinset,
        (layerMeasure α).real {w} * (layerMeasure α).real (A ∩ ballSet α (n - w.length)) := by
  have hEq : (W * A) ∩ ballSet α n =
      ⋃ w ∈ hW.toFinset, (w * ·) '' (A ∩ ballSet α (n - w.length)) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_mul, mem_ballSet_iff, Set.mem_iUnion,
      Set.Finite.mem_toFinset, Set.mem_image]
    constructor
    · rintro ⟨⟨w, hw, a, ha, rfl⟩, hlen⟩
      rw [length_mul, length_add_le_iff] at hlen
      exact ⟨w, hw, a, ⟨ha, hlen⟩, rfl⟩
    · rintro ⟨w, hw, a, ⟨ha, hlen⟩, rfl⟩
      exact ⟨⟨w, hw, a, ha, rfl⟩, by rw [length_mul, length_add_le_iff]; exact hlen⟩
  have hDisj : (hW.toFinset : Set (FreeSemigroup α)).PairwiseDisjoint
      (fun w ↦ (w * ·) '' (A ∩ ballSet α (n - w.length))) := by
    intro w₁ hw₁ w₂ hw₂ hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a₁, ⟨ha₁, _⟩, rfl⟩ ⟨a₂, ⟨ha₂, _⟩, heq⟩
    exact hne (hWuniq (hW.mem_toFinset.mp hw₁) (hAH ha₁) (hW.mem_toFinset.mp hw₂) (hAH ha₂)
      heq.symm).1
  rw [hEq, layerMeasure_real_biUnion hW.toFinset hDisj
    (fun w _ ↦ ((finite_ballSet α _).subset Set.inter_subset_right).image (w * ·))]
  exact Finset.sum_congr rfl fun w _ ↦
    layerMeasure_real_image_mul_left w ((finite_ballSet α _).subset Set.inter_subset_right)

/-- Upper bound `(layerMeasure α).real ((W * A) ∩ ballSet α n) ≤ μ(W) * μ(A ∩ ballSet α n)`
for finite `W` with unique products in `H ⊇ A`. -/
theorem layerMeasure_real_mul_inter_ballSet_le {α : Type*} [Finite α]
    {W H A : Set (FreeSemigroup α)} (hW : W.Finite) (hAH : A ⊆ H)
    (hWuniq : Set.HasUniqueMulProductsIn W H) (n : ℕ) :
    (layerMeasure α).real ((W * A) ∩ ballSet α n) ≤
      (layerMeasure α).real W * (layerMeasure α).real (A ∩ ballSet α n) := by
  rw [layerMeasure_real_mul_inter_ballSet_eq hW hAH hWuniq n,
    layerMeasure_real_eq_sum_toFinset hW, Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg
  refine layerMeasure_real_mono (Set.inter_subset_inter_right A fun z hz ↦ ?_)
    ((finite_ballSet α n).subset Set.inter_subset_right)
  exact (mem_ballSet_iff.mp hz).trans (Nat.sub_le n w.length)

private lemma layerMeasure_real_sphereSet_le_one {α : Type*} [Finite α] (i : ℕ) :
    (layerMeasure α).real (sphereSet α i) ≤ 1 := by
  rcases isEmpty_or_nonempty α with hEmpty | hNonempty
  · have hEq : sphereSet α i = ∅ := Set.eq_empty_of_forall_notMem fun w _ ↦ hEmpty.elim w.head
    simp [hEq]
  · cases i with
    | zero => simp
    | succ i => rw [layerMeasure_real_sphereSet_succ]

private lemma sum_Icc_layerMeasure_real_inter_sphereSet_le {α : Type*} [Finite α]
    (A : Set (FreeSemigroup α)) (a b : ℕ) :
    ∑ i ∈ Finset.Icc a b, (layerMeasure α).real (A ∩ sphereSet α i) ≤
      ((Finset.Icc a b).card : ℝ) := by
  calc ∑ i ∈ Finset.Icc a b, (layerMeasure α).real (A ∩ sphereSet α i)
      ≤ ∑ _i ∈ Finset.Icc a b, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ (layerMeasure_real_mono Set.inter_subset_right
          (finite_sphereSet α i)).trans (layerMeasure_real_sphereSet_le_one i)
    _ = ((Finset.Icc a b).card : ℝ) := by simp

private lemma layerMeasure_real_inter_ballSet_sub_le {α : Type*} [Finite α]
    (A : Set (FreeSemigroup α)) (n k : ℕ) :
    (layerMeasure α).real (A ∩ ballSet α n) - (layerMeasure α).real (A ∩ ballSet α (n - k)) ≤
      (k : ℝ) := by
  classical
  rw [layerMeasure_real_inter_ballSet, layerMeasure_real_inter_ballSet]
  have hUnion : Finset.Icc 1 n = Finset.Icc 1 (n - k) ∪ Finset.Icc (n - k + 1) n := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hDisj : Disjoint (Finset.Icc 1 (n - k)) (Finset.Icc (n - k + 1) n) := by
    rw [Finset.disjoint_left]; intro i h₁ h₂; simp only [Finset.mem_Icc] at h₁ h₂; omega
  rw [hUnion, Finset.sum_union hDisj, add_sub_cancel_left]
  refine (sum_Icc_layerMeasure_real_inter_sphereSet_le A (n - k + 1) n).trans ?_
  rw [Nat.card_Icc]; exact_mod_cast (show n + 1 - (n - k + 1) ≤ k by omega)

/-- Lower bound for `(layerMeasure α).real ((W * A) ∩ ballSet α n)` in terms of the maximum
word length in `W`, when `W` is finite and has unique products in `H ⊇ A`. -/
theorem layerMeasure_real_mul_inter_ballSet_ge {α : Type*} [Finite α]
    {W H A : Set (FreeSemigroup α)} (hW : W.Finite) (hAH : A ⊆ H)
    (hWuniq : Set.HasUniqueMulProductsIn W H) (n : ℕ) :
    (layerMeasure α).real W * (layerMeasure α).real (A ∩ ballSet α n) -
        (layerMeasure α).real W * ((hW.toFinset.sup FreeSemigroup.length : ℕ) : ℝ) ≤
      (layerMeasure α).real ((W * A) ∩ ballSet α n) := by
  set L : ℕ := hW.toFinset.sup FreeSemigroup.length
  rw [layerMeasure_real_mul_inter_ballSet_eq hW hAH hWuniq n,
    layerMeasure_real_eq_sum_toFinset hW, ← mul_sub, Finset.sum_mul]
  refine Finset.sum_le_sum fun w hw ↦ mul_le_mul_of_nonneg_left ?_ MeasureTheory.measureReal_nonneg
  have hle : (w.length : ℝ) ≤ (L : ℝ) :=
    Nat.cast_le.mpr (Finset.le_sup (f := FreeSemigroup.length) hw)
  linarith [layerMeasure_real_inter_ballSet_sub_le A n w.length]

/-- Iterated lower bound for `(W * ·)^[j] A` inside a subsemigroup `H` where finite `W ⊆ H` has
unique products: there is a constant `C ≥ 0` independent of `n` such that
`μ(W) ^ j * μ(A ∩ ballSet α n) - C ≤ μ(((W * ·)^[j] A) ∩ ballSet α n)` for all `n`. -/
theorem exists_const_iterate_mul_layerMeasure_real_ge {α : Type*} [Finite α]
    {W H A : Set (FreeSemigroup α)} (hHmul : H * H ⊆ H) (hWH : W ⊆ H) (hAH : A ⊆ H)
    (hW : W.Finite) (hWuniq : Set.HasUniqueMulProductsIn W H) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ((layerMeasure α).real W) ^ j * (layerMeasure α).real (A ∩ ballSet α n) - C ≤
        (layerMeasure α).real (((W * ·)^[j] A) ∩ ballSet α n) := by
  induction j with
  | zero => exact ⟨0, le_rfl, fun n ↦ by simp⟩
  | succ j ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    set L : ℕ := hW.toFinset.sup FreeSemigroup.length
    refine ⟨(layerMeasure α).real W * C + (layerMeasure α).real W * (L : ℝ), by positivity,
      fun n ↦ ?_⟩
    rw [Function.iterate_succ_apply', pow_succ']
    have hstep := layerMeasure_real_mul_inter_ballSet_ge hW
      (Set.iterate_mul_subset hHmul hWH hAH j) hWuniq n
    have hmul := mul_le_mul_of_nonneg_left (hC n)
      (MeasureTheory.measureReal_nonneg (μ := layerMeasure α) (s := W))
    linarith

/-! ### 2. Dense subsets and the unique-products density bound (`M = 1`) -/

/-- For a dense subset `H` of `FreeSemigroup α` over a nonempty finite alphabet,
`(layerMeasure α).real (H ∩ ballSet α n)` is eventually strictly positive. -/
theorem eventually_layerMeasure_real_inter_ballSet_pos {α : Type*} [Finite α] [Nonempty α]
    {H : Set (FreeSemigroup α)} (hH : IsDenseSubset H) :
    ∀ᶠ n : ℕ in Filter.atTop, 0 < (layerMeasure α).real (H ∩ ballSet α n) := by
  obtain ⟨δ, hδ, hev⟩ := (isDenseSubset_def H).mp hH
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn hn1
  rw [layerMeasure_real_ballSet] at hn
  exact lt_trans (mul_pos hδ (Nat.cast_pos.mpr hn1)) hn

/-- For a dense subset `H` of `FreeSemigroup α` over a nonempty finite alphabet,
`(layerMeasure α).real (H ∩ ballSet α n) → +∞`. -/
theorem tendsto_layerMeasure_real_inter_ballSet_atTop {α : Type*} [Finite α] [Nonempty α]
    {H : Set (FreeSemigroup α)} (hH : IsDenseSubset H) :
    Filter.Tendsto (fun n : ℕ ↦ (layerMeasure α).real (H ∩ ballSet α n))
      Filter.atTop Filter.atTop := by
  obtain ⟨δ, hδ, hev⟩ := (isDenseSubset_def H).mp hH
  rw [Filter.tendsto_atTop]; intro B
  filter_upwards [hev, tendsto_natCast_atTop_atTop.eventually_ge_atTop (B / δ)] with n hn hge
  rw [layerMeasure_real_ballSet] at hn
  have hB : B ≤ δ * (n : ℝ) := by rwa [div_le_iff₀' hδ] at hge
  linarith

/-- Unique-products relative upper density bound on `FreeSemigroup α`: for a dense subsemigroup
`H`, a strongly `k`-product-free subset `S ⊆ H` (`k ≥ 2`), and a finite `W ⊆ S` with unique
products in `H`, `relUpperLayerDensity H S ≤ 1 / ∑ i ∈ Finset.range k, μ(W) ^ i`. -/
theorem relUpperLayerDensity_le_of_hasUniqueMulProductsIn {α : Type*} [Finite α] [Nonempty α]
    {H S W : Set (FreeSemigroup α)} (hHmul : H * H ⊆ H) (hHdense : IsDenseSubset H)
    {k : ℕ} (hk : 2 ≤ k) (hSH : S ⊆ H) (hS : S.IsStronglyMulFree k)
    (hWS : W ⊆ S) (hWfin : W.Finite) (hWuniq : Set.HasUniqueMulProductsIn W H) :
    relUpperLayerDensity H S ≤ 1 / ∑ i ∈ Finset.range k, ((layerMeasure α).real W) ^ i := by
  have hWH : W ⊆ H := hWS.trans hSH
  set M : ℝ := ∑ i ∈ Finset.range k, ((layerMeasure α).real W) ^ i
  have hM_pos : 0 < M :=
    lt_of_lt_of_le zero_lt_one (one_le_sum_range_pow MeasureTheory.measureReal_nonneg (by omega))
  have hdisj := Set.pairwiseDisjoint_iterate_mul_of_isStronglyMulFree hHmul hSH hWS hS hWuniq
  choose C hC0 hC using fun i : ℕ ↦
    exists_const_iterate_mul_layerMeasure_real_ge hHmul hWH hSH hWfin hWuniq i
  set Ctot : ℝ := ∑ i ∈ Finset.range k, C i
  have hbound : ∀ n : ℕ, M * (layerMeasure α).real (S ∩ ballSet α n) - Ctot ≤
      (layerMeasure α).real (H ∩ ballSet α n) := fun n ↦ by
    have hsub : (⋃ i ∈ Finset.range k, ((W * ·)^[i] S) ∩ ballSet α n) ⊆ H ∩ ballSet α n :=
      Set.iUnion₂_subset fun i _ ↦
        Set.inter_subset_inter_left _ (Set.iterate_mul_subset hHmul hWH hSH i)
    have hdisj_n : (Finset.range k : Set ℕ).PairwiseDisjoint
        (fun i ↦ ((W * ·)^[i] S) ∩ ballSet α n) :=
      fun i hi j hj hij ↦ (hdisj hi hj hij).mono Set.inter_subset_left Set.inter_subset_left
    have hsum_le : ∑ i ∈ Finset.range k, (layerMeasure α).real (((W * ·)^[i] S) ∩ ballSet α n) ≤
        (layerMeasure α).real (H ∩ ballSet α n) := by
      rw [← layerMeasure_real_biUnion (Finset.range k) hdisj_n
        (fun _ _ ↦ (finite_ballSet α n).subset Set.inter_subset_right)]
      exact layerMeasure_real_mono hsub ((finite_ballSet α n).subset Set.inter_subset_right)
    have hsum_ge : M * (layerMeasure α).real (S ∩ ballSet α n) - Ctot ≤
        ∑ i ∈ Finset.range k, (layerMeasure α).real (((W * ·)^[i] S) ∩ ballSet α n) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ ↦ hC i n
    exact hsum_ge.trans hsum_le
  refine le_of_forall_pos_le_add fun η hη ↦ relUpperLayerDensity_le_of_eventually_le ?_
  filter_upwards [eventually_layerMeasure_real_inter_ballSet_pos hHdense,
    (tendsto_layerMeasure_real_inter_ballSet_atTop hHdense).eventually_ge_atTop
      (Ctot / (η * M))] with n hpos hge
  have hCtot : Ctot ≤ η * M * (layerMeasure α).real (H ∩ ballSet α n) := by
    rwa [div_le_iff₀' (mul_pos hη hM_pos)] at hge
  rw [div_le_iff₀ hpos]
  have hident : M * ((1 / M + η) * (layerMeasure α).real (H ∩ ballSet α n)) =
      (1 + η * M) * (layerMeasure α).real (H ∩ ballSet α n) := by field_simp [hM_pos.ne']
  exact le_of_mul_le_mul_left (by linarith [hbound n]) hM_pos

/-! ### 3. Right-cone `ε`-regularity and unique-products criterion -/

/-- Length of the base word defining `rightCone w` (`0` for `none`, `u.length` for
`some u`). -/
def coneLen {α : Type*} : Option (FreeSemigroup α) → ℕ
  | none => 0
  | some u => u.length
lemma coneLen_def {α : Type*} (w : Option (FreeSemigroup α)) :
    coneLen w = match w with | none => 0 | some u => u.length := by cases w <;> rfl
@[simp, grind =] lemma coneLen_none (α : Type*) :
    coneLen (none : Option (FreeSemigroup α)) = 0 := rfl
@[simp, grind =] lemma coneLen_some {α : Type*} (u : FreeSemigroup α) :
    coneLen (some u) = u.length := rfl

/-- A subset `S ⊆ FreeSemigroup α` is `ε`-regular in `rightCone w` if passing to any subcone
`rightCone (some v)` (`v ∈ rightCone w`) increases the relative upper density of `S` by at most
`ε`. -/
def IsEpsRegular {α : Type*} (w : Option (FreeSemigroup α)) (ε : ℝ)
    (S : Set (FreeSemigroup α)) : Prop :=
  ∀ v ∈ rightCone w,
    relUpperLayerDensity (rightCone (some v)) (S ∩ rightCone (some v)) ≤
      relUpperLayerDensity (rightCone w) S + ε
lemma isEpsRegular_def {α : Type*} (w : Option (FreeSemigroup α)) (ε : ℝ)
    (S : Set (FreeSemigroup α)) :
    IsEpsRegular w ε S = ∀ v ∈ rightCone w,
      relUpperLayerDensity (rightCone (some v)) (S ∩ rightCone (some v)) ≤
        relUpperLayerDensity (rightCone w) S + ε := rfl
@[grind =] lemma isEpsRegular_iff {α : Type*} {w : Option (FreeSemigroup α)} {ε : ℝ}
    {S : Set (FreeSemigroup α)} :
    IsEpsRegular w ε S ↔ ∀ v ∈ rightCone w,
      relUpperLayerDensity (rightCone (some v)) (S ∩ rightCone (some v)) ≤
        relUpperLayerDensity (rightCone w) S + ε := Iff.rfl

/-- `IsEpsRegular` is monotone in the error tolerance `ε`. -/
theorem IsEpsRegular.mono_eps {α : Type*} {w : Option (FreeSemigroup α)} {ε₁ ε₂ : ℝ}
    {S : Set (FreeSemigroup α)} (h : IsEpsRegular w ε₁ S) (hε : ε₁ ≤ ε₂) :
    IsEpsRegular w ε₂ S :=
  fun v hv ↦ (h v hv).trans (by linarith)

/-- Multiplying `rightCone none = Set.univ` on the left by `{u}` yields
`rightCone (some u) \ {u}`. -/
theorem singleton_mul_rightCone_none {α : Type*} (u : FreeSemigroup α) :
    ({u} : Set (FreeSemigroup α)) * rightCone none = rightCone (some u) \ {u} := by
  ext z
  simp only [rightCone_none, rightCone_some, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_mul, Set.mem_univ, true_and, exists_eq_left]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨Or.inr ⟨t, rfl⟩, fun h ↦ ?_⟩
    have hlen := congrArg FreeSemigroup.length h
    rw [length_mul] at hlen; have := word_length_pos t; omega
  · rintro ⟨rfl | h, hne⟩
    · exact absurd rfl hne
    · exact h

/-- Multiplying `rightCone (some w₀)` on the left by `{u}` yields `rightCone (some (u * w₀))`. -/
theorem singleton_mul_rightCone_some {α : Type*} (u w₀ : FreeSemigroup α) :
    ({u} : Set (FreeSemigroup α)) * rightCone (some w₀) = rightCone (some (u * w₀)) := by
  ext z
  simp only [rightCone_some, Set.mem_mul, Set.mem_union, Set.mem_singleton_iff, Set.mem_univ,
    true_and, exists_eq_left]
  constructor
  · rintro ⟨x, rfl | ⟨t, rfl⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨t, mul_assoc u w₀ t⟩
  · rintro (rfl | ⟨t, rfl⟩)
    · exact ⟨w₀, Or.inl rfl, rfl⟩
    · exact ⟨w₀ * t, Or.inr ⟨t, rfl⟩, (mul_assoc u w₀ t).symm⟩

/-- If `u ∈ rightCone (some w₀)`, then `u * w₀ ∈ rightCone (some w₀)`. -/
theorem mul_mem_rightCone_some_of_mem {α : Type*} {u w₀ : FreeSemigroup α}
    (hu : u ∈ rightCone (some w₀)) : u * w₀ ∈ rightCone (some w₀) :=
  rightCone_mul_subset (some w₀) (Set.mul_mem_mul hu (self_mem_rightCone_some w₀))

private lemma mem_rightCone_of_mul_mem_of_length_gt {α : Type*} {w : Option (FreeSemigroup α)}
    {t x : FreeSemigroup α} (htx : t * x ∈ rightCone w) (hlen : coneLen w < t.length) :
    t ∈ rightCone w := by
  cases w with
  | none => trivial
  | some w₀ =>
    rw [coneLen_some] at hlen; rw [rightCone_some] at htx ⊢
    rcases htx with heq | ⟨u, hu, z, -, hmul⟩
    · have htx_len := congrArg FreeSemigroup.length (Set.mem_singleton_iff.mp heq)
      rw [length_mul] at htx_len; omega
    · rw [Set.mem_singleton_iff.mp hu] at hmul
      obtain ⟨s, hs, -⟩ := eq_mul_of_mul_eq_mul_of_length_lt hmul hlen
      exact Or.inr ⟨w₀, rfl, s, trivial, hs⟩

/-- Unique-products criterion on `rightCone w`: if elements of `W` have equal lengths or lengths
separated by strictly more than `coneLen w`, and `W` is divisor-free in `rightCone w`, then `W`
has unique products in `rightCone w`. -/
theorem hasUniqueMulProductsIn_rightCone_of_length_gap {α : Type*}
    {w : Option (FreeSemigroup α)} {W : Set (FreeSemigroup α)}
    (hgap : ∀ u ∈ W, ∀ v ∈ W,
      u.length = v.length ∨ u.length + coneLen w < v.length ∨ v.length + coneLen w < u.length)
    (hdiv : Set.IsMulDivisorFreeIn W (rightCone w)) :
    Set.HasUniqueMulProductsIn W (rightCone w) := by
  have hlt_contra : ∀ {u₁ x₁ u₂ x₂ : FreeSemigroup α},
      u₁ ∈ W → x₁ ∈ rightCone w → u₂ ∈ W → u₁ * x₁ = u₂ * x₂ →
      u₁.length + coneLen w < u₂.length → False := by
    intro u₁ x₁ u₂ x₂ hu₁ hx₁ hu₂ heq hlt
    obtain ⟨t, htu, htx⟩ := eq_mul_of_mul_eq_mul_of_length_lt heq (by omega)
    have htlen : coneLen w < t.length := by
      have := congrArg FreeSemigroup.length htu; rw [length_mul] at this; omega
    exact hdiv hu₁ hu₂ (mem_rightCone_of_mul_mem_of_length_gt (htx.symm ▸ hx₁) htlen) htu
  intro u₁ hu₁ x₁ hx₁ u₂ hu₂ x₂ hx₂ heq
  rcases hgap u₁ hu₁ u₂ hu₂ with hlen | hlt | hgt
  · exact mul_eq_mul_of_length_eq heq hlen
  · exact False.elim (hlt_contra hu₁ hx₁ hu₂ heq hlt)
  · exact False.elim (hlt_contra hu₂ hx₂ hu₁ heq.symm hgt)

/-! ### 4. Pseudorandom density bound on `FreeSemigroup α` -/

private def subconeAnchor {α : Type*} (w : Option (FreeSemigroup α)) (u : FreeSemigroup α) :
    FreeSemigroup α := match w with | none => u | some w₀ => u * w₀
private lemma subconeAnchor_mem {α : Type*} {w : Option (FreeSemigroup α)} {u : FreeSemigroup α}
    (hu : u ∈ rightCone w) : subconeAnchor w u ∈ rightCone w := by
  cases w with | none => trivial | some w₀ => exact mul_mem_rightCone_some_of_mem hu
private lemma singleton_mul_rightCone_subset_anchor {α : Type*}
    (w : Option (FreeSemigroup α)) (u : FreeSemigroup α) :
    ({u} : Set (FreeSemigroup α)) * rightCone w ⊆ rightCone (some (subconeAnchor w u)) := by
  cases w with
  | none => rw [singleton_mul_rightCone_none]; exact Set.sdiff_subset
  | some w₀ => rw [singleton_mul_rightCone_some]; exact Set.Subset.rfl

private lemma layerMeasure_real_anchor_le {α : Type*} [Finite α]
    (w : Option (FreeSemigroup α)) (u : FreeSemigroup α) (n : ℕ) :
    (layerMeasure α).real (rightCone (some (subconeAnchor w u)) ∩ ballSet α n) ≤
      (layerMeasure α).real ((({u} : Set (FreeSemigroup α)) * rightCone w) ∩ ballSet α n) + 1 := by
  cases w with
  | none =>
    have hsub : rightCone (some u) ∩ ballSet α n ⊆
        ((({u} : Set (FreeSemigroup α)) * rightCone none) ∩ ballSet α n) ∪ {u} := by
      rw [singleton_mul_rightCone_none]; rintro z ⟨hzC, hzB⟩
      exact (eq_or_ne z u).elim Or.inr fun hzu ↦ Or.inl ⟨⟨hzC, hzu⟩, hzB⟩
    have hu_le : (layerMeasure α).real ({u} : Set (FreeSemigroup α)) ≤ 1 :=
      (layerMeasure_real_mono (fun z hz ↦ by rw [Set.mem_singleton_iff.mp hz, mem_sphereSet_iff])
        (finite_sphereSet α u.length)).trans (layerMeasure_real_sphereSet_le_one u.length)
    exact (layerMeasure_real_mono hsub
      (((finite_ballSet α n).subset Set.inter_subset_right).union (Set.finite_singleton u))).trans
      ((MeasureTheory.measureReal_union_le _ _).trans (by linarith))
  | some w₀ => rw [subconeAnchor, ← singleton_mul_rightCone_some]; linarith

private lemma eventually_mul_rightCone_inter_le {α : Type*} [Finite α] [Nonempty α]
    {w : Option (FreeSemigroup α)} {ε : ℝ} (hε : 0 < ε)
    {S W : Set (FreeSemigroup α)} (hSw : S ⊆ rightCone w) (hreg : IsEpsRegular w ε S)
    (hWS : W ⊆ S) (hWfin : W.Finite) (hWuniq : Set.HasUniqueMulProductsIn W (rightCone w)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (layerMeasure α).real ((S ∩ (W * rightCone w)) ∩ ballSet α n) ≤
        (relUpperLayerDensity (rightCone w) S + 3 / 2 * ε) *
          ((layerMeasure α).real W * (layerMeasure α).real (rightCone w ∩ ballSet α n) +
            (hWfin.toFinset.card : ℝ)) := by
  set d : ℝ := relUpperLayerDensity (rightCone w) S
  have hcoeff_nn : 0 ≤ d + 3 / 2 * ε := by linarith [relUpperLayerDensity_nonneg hSw]
  have hev_each : ∀ u ∈ hWfin.toFinset, ∀ᶠ n : ℕ in Filter.atTop,
      (layerMeasure α).real ((S ∩ (({u} : Set (FreeSemigroup α)) * rightCone w)) ∩ ballSet α n) ≤
        (d + 3 / 2 * ε) *
          ((layerMeasure α).real ((({u} : Set (FreeSemigroup α)) * rightCone w) ∩ ballSet α n) +
            1) := by
    intro u hu; set v : FreeSemigroup α := subconeAnchor w u
    have hlt : relUpperLayerDensity (rightCone (some v)) (S ∩ rightCone (some v)) <
        d + 3 / 2 * ε := by
      linarith [hreg v (subconeAnchor_mem (hSw (hWS (hWfin.mem_toFinset.mp hu))))]
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt
        (isBoundedUnder_relUpperLayerDensity Set.inter_subset_right),
      eventually_layerMeasure_real_inter_ballSet_pos (isDenseSubset_rightCone (some v))] with
        n hratio hpos
    have h1 := ((div_lt_iff₀ hpos).mp hratio).le
    have h2 := layerMeasure_real_mono (Set.inter_subset_inter_left (ballSet α n)
      (Set.inter_subset_inter_right S (singleton_mul_rightCone_subset_anchor w u)))
      ((finite_ballSet α n).subset Set.inter_subset_right)
    exact h2.trans (h1.trans (mul_le_mul_of_nonneg_left (layerMeasure_real_anchor_le w u n)
      hcoeff_nn))
  filter_upwards [(Filter.eventually_all_finset hWfin.toFinset).mpr hev_each] with n hn
  have hDisj : (hWfin.toFinset : Set (FreeSemigroup α)).PairwiseDisjoint
      (fun u ↦ ({u} : Set (FreeSemigroup α)) * rightCone w) := by
    intro u₁ hu₁ u₂ hu₂ hne; refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, rfl, x₁, hx₁, rfl⟩ ⟨_, rfl, x₂, hx₂, heq⟩
    exact hne (hWuniq (hWfin.mem_toFinset.mp hu₁) hx₁ (hWfin.mem_toFinset.mp hu₂) hx₂ heq.symm).1
  have hUnion_S : (S ∩ (W * rightCone w)) ∩ ballSet α n = ⋃ u ∈ hWfin.toFinset,
      (S ∩ (({u} : Set (FreeSemigroup α)) * rightCone w)) ∩ ballSet α n := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_mul, Set.mem_iUnion, Set.Finite.mem_toFinset,
      Set.mem_singleton_iff, exists_eq_left]; tauto
  have hUnion_W : (W * rightCone w) ∩ ballSet α n =
      ⋃ u ∈ hWfin.toFinset, (({u} : Set (FreeSemigroup α)) * rightCone w) ∩ ballSet α n := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_mul, Set.mem_iUnion, Set.Finite.mem_toFinset,
      Set.mem_singleton_iff, exists_eq_left]; tauto
  calc (layerMeasure α).real ((S ∩ (W * rightCone w)) ∩ ballSet α n)
      = ∑ u ∈ hWfin.toFinset, (layerMeasure α).real
          ((S ∩ (({u} : Set (FreeSemigroup α)) * rightCone w)) ∩ ballSet α n) := by
        rw [hUnion_S, layerMeasure_real_biUnion hWfin.toFinset
          (fun _ hu₁ _ hu₂ hne ↦ (hDisj hu₁ hu₂ hne).mono
            (Set.inter_subset_left.trans Set.inter_subset_right)
            (Set.inter_subset_left.trans Set.inter_subset_right))
          (fun _ _ ↦ (finite_ballSet α n).subset Set.inter_subset_right)]
    _ ≤ ∑ u ∈ hWfin.toFinset, (d + 3 / 2 * ε) *
          ((layerMeasure α).real ((({u} : Set (FreeSemigroup α)) * rightCone w) ∩ ballSet α n) +
            1) := Finset.sum_le_sum hn
    _ = (d + 3 / 2 * ε) * ((layerMeasure α).real ((W * rightCone w) ∩ ballSet α n) +
          (hWfin.toFinset.card : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_one, hUnion_W,
          layerMeasure_real_biUnion hWfin.toFinset
            (fun _ hu₁ _ hu₂ hne ↦ (hDisj hu₁ hu₂ hne).mono
              Set.inter_subset_left Set.inter_subset_left)
            (fun _ _ ↦ (finite_ballSet α n).subset Set.inter_subset_right)]
    _ ≤ (d + 3 / 2 * ε) * ((layerMeasure α).real W *
          (layerMeasure α).real (rightCone w ∩ ballSet α n) + (hWfin.toFinset.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (layerMeasure_real_mul_inter_ballSet_le hWfin Set.Subset.rfl hWuniq n) le_rfl) hcoeff_nn

private lemma union_sphere_layer_valid {α : Type*} [Finite α] {w : Option (FreeSemigroup α)}
    {S W : Set (FreeSemigroup α)} (hWS : W ⊆ S) (hWfin : W.Finite)
    (hWgap : ∀ u ∈ W, ∀ v ∈ W,
      u.length = v.length ∨ u.length + coneLen w < v.length ∨ v.length + coneLen w < u.length)
    (hWdiv : Set.IsMulDivisorFreeIn W (rightCone w)) {ℓ : ℕ}
    (hℓ : hWfin.toFinset.sup FreeSemigroup.length + coneLen w < ℓ) :
    let E : Set (FreeSemigroup α) := (S \ (W * rightCone w)) ∩ sphereSet α ℓ
    W ∪ E ⊆ S ∧ (W ∪ E).Finite ∧
      (∀ u ∈ W ∪ E, ∀ v ∈ W ∪ E,
        u.length = v.length ∨ u.length + coneLen w < v.length ∨ v.length + coneLen w < u.length) ∧
      Set.IsMulDivisorFreeIn (W ∪ E) (rightCone w) ∧
      (layerMeasure α).real (W ∪ E) = (layerMeasure α).real W + (layerMeasure α).real E := by
  dsimp only
  set L : ℕ := hWfin.toFinset.sup FreeSemigroup.length
  set E : Set (FreeSemigroup α) := (S \ (W * rightCone w)) ∩ sphereSet α ℓ
  have hleL : ∀ u ∈ W, u.length ≤ L := fun u hu ↦
    Finset.le_sup (f := FreeSemigroup.length) (hWfin.mem_toFinset.mpr hu)
  have hEfin : E.Finite := (finite_sphereSet α ℓ).subset Set.inter_subset_right
  have hWE_disj : Disjoint W E := Set.disjoint_left.mpr fun u huW huE ↦ by
    have := hleL u huW; have := mem_sphereSet_iff.mp huE.2; omega
  refine ⟨Set.union_subset hWS (Set.inter_subset_left.trans Set.sdiff_subset), hWfin.union hEfin,
    ?_, ?_, layerMeasure_real_union hWE_disj hWfin hEfin⟩
  · intro u hu v hv
    rcases hu with huW | huE <;> rcases hv with hvW | hvE
    · exact hWgap u huW v hvW
    · right; left; have := hleL u huW; have := mem_sphereSet_iff.mp hvE.2; omega
    · right; right; have := hleL v hvW; have := mem_sphereSet_iff.mp huE.2; omega
    · left; rw [mem_sphereSet_iff.mp huE.2, mem_sphereSet_iff.mp hvE.2]
  · intro u hu v hv t ht hmul
    have hlt_len : u.length < v.length := by
      have := congrArg FreeSemigroup.length hmul; rw [length_mul] at this
      have := word_length_pos t; omega
    rcases hu with huW | huE <;> rcases hv with hvW | hvE
    · exact hWdiv huW hvW ht hmul
    · exact hvE.1.2 ⟨u, huW, t, ht, hmul⟩
    · have := hleL v hvW; have := mem_sphereSet_iff.mp huE.2; omega
    · have := mem_sphereSet_iff.mp huE.2; have := mem_sphereSet_iff.mp hvE.2; omega

private lemma exists_layer_extension_of_isEpsRegular {α : Type*} [Finite α] [Nonempty α]
    {w : Option (FreeSemigroup α)} {ε θ' δw : ℝ} (hε : 0 < ε) (hδw : 0 < δw)
    (hδw_ev : ∀ᶠ n : ℕ in Filter.atTop,
      δw * (layerMeasure α).real (ballSet α n) < (layerMeasure α).real (rightCone w ∩ ballSet α n))
    {S W : Set (FreeSemigroup α)} (hSw : S ⊆ rightCone w) (hreg : IsEpsRegular w ε S)
    (hgap_pos : 0 < relUpperLayerDensity (rightCone w) S -
      θ' * (relUpperLayerDensity (rightCone w) S + 2 * ε))
    (hWS : W ⊆ S) (hWfin : W.Finite)
    (hWgap : ∀ u ∈ W, ∀ v ∈ W,
      u.length = v.length ∨ u.length + coneLen w < v.length ∨ v.length + coneLen w < u.length)
    (hWdiv : Set.IsMulDivisorFreeIn W (rightCone w))
    (hWlt : (layerMeasure α).real W < θ') :
    ∃ W' : Set (FreeSemigroup α),
      W' ⊆ S ∧ W'.Finite ∧
      (∀ u ∈ W', ∀ v ∈ W',
        u.length = v.length ∨ u.length + coneLen w < v.length ∨ v.length + coneLen w < u.length) ∧
      Set.IsMulDivisorFreeIn W' (rightCone w) ∧
      (layerMeasure α).real W +
          (relUpperLayerDensity (rightCone w) S -
            θ' * (relUpperLayerDensity (rightCone w) S + 2 * ε)) / 4 * δw ≤
        (layerMeasure α).real W' := by
  set d : ℝ := relUpperLayerDensity (rightCone w) S
  set gap : ℝ := d - θ' * (d + 2 * ε)
  have hd_nn : 0 ≤ d := relUpperLayerDensity_nonneg hSw
  have hWuniq := hasUniqueMulProductsIn_rightCone_of_length_gap hWgap hWdiv
  set M₀ : ℕ := hWfin.toFinset.sup FreeSemigroup.length + coneLen w
  set T : Set (FreeSemigroup α) := S \ (W * rightCone w)
  have hfreq : ∃ᶠ n : ℕ in Filter.atTop, d - gap / 2 <
      (layerMeasure α).real (S ∩ ballSet α n) / (layerMeasure α).real (rightCone w ∩ ballSet α n) :=
    Filter.frequently_lt_of_lt_limsup (isCoboundedUnder_relUpperLayerDensity (rightCone w) S)
      (by rw [← relUpperLayerDensity_def]; linarith)
  set B : ℝ := (d + 3 / 2 * ε) * (hWfin.toFinset.card : ℝ) + (M₀ : ℝ)
  have hstep_pos : 0 < gap / 4 * δw := by positivity
  have hev_big : ∀ᶠ n : ℕ in Filter.atTop, M₀ < n ∧ B ≤ gap / 4 * δw * (n : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop M₀,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (B / (gap / 4 * δw))] with n hn hge
    exact ⟨hn, by rwa [div_le_iff₀' hstep_pos] at hge⟩
  obtain ⟨n, hfn, hdn, hregn, hM₀_lt, hBn⟩ := (hfreq.and_eventually
    (hδw_ev.and ((eventually_mul_rightCone_inter_le hε hSw hreg hWS hWfin hWuniq).and
      hev_big))).exists
  rw [layerMeasure_real_ballSet] at hdn
  have hC_pos : 0 < (layerMeasure α).real (rightCone w ∩ ballSet α n) :=
    lt_trans (mul_pos hδw (Nat.cast_pos.mpr (by omega))) hdn
  have hS_lb := (lt_div_iff₀ hC_pos).mp hfn
  have hS_split : (layerMeasure α).real (S ∩ ballSet α n) ≤
      (layerMeasure α).real (T ∩ ballSet α n) +
        (layerMeasure α).real ((S ∩ (W * rightCone w)) ∩ ballSet α n) := by
    have hsub : S ∩ ballSet α n ⊆ (T ∩ ballSet α n) ∪ ((S ∩ (W * rightCone w)) ∩ ballSet α n) := by
      rintro z ⟨hzS, hzB⟩
      exact (Classical.em (z ∈ W * rightCone w)).elim (fun hzW ↦ Or.inr ⟨⟨hzS, hzW⟩, hzB⟩)
        (fun hzW ↦ Or.inl ⟨⟨hzS, hzW⟩, hzB⟩)
    exact (layerMeasure_real_mono hsub (((finite_ballSet α n).subset Set.inter_subset_right).union
      ((finite_ballSet α n).subset Set.inter_subset_right))).trans
      (MeasureTheory.measureReal_union_le _ _)
  have hW_prod : (d + 3 / 2 * ε) * (layerMeasure α).real W ≤ d - gap := by
    have : (d + 3 / 2 * ε) * (layerMeasure α).real W ≤ (d + 2 * ε) * θ' := by
      nlinarith [MeasureTheory.measureReal_nonneg (μ := layerMeasure α) (s := W)]
    linarith
  have hT_lb : gap / 2 * (δw * (n : ℝ)) - (d + 3 / 2 * ε) * (hWfin.toFinset.card : ℝ) ≤
      (layerMeasure α).real (T ∩ ballSet α n) := by
    have h1 : (d + 3 / 2 * ε) * ((layerMeasure α).real W *
        (layerMeasure α).real (rightCone w ∩ ballSet α n)) ≤
        (d - gap) * (layerMeasure α).real (rightCone w ∩ ballSet α n) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hW_prod hC_pos.le
    have h2 : gap / 2 * (δw * (n : ℝ)) ≤
        gap / 2 * (layerMeasure α).real (rightCone w ∩ ballSet α n) :=
      mul_le_mul_of_nonneg_left hdn.le (by linarith)
    linarith
  have hsum_tail : gap / 4 * δw * (n : ℝ) ≤
      ∑ i ∈ Finset.Icc (M₀ + 1) n, (layerMeasure α).real (T ∩ sphereSet α i) := by
    rw [layerMeasure_real_inter_ballSet] at hT_lb
    have hU : Finset.Icc 1 n = Finset.Icc 1 M₀ ∪ Finset.Icc (M₀ + 1) n := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hD : Disjoint (Finset.Icc 1 M₀) (Finset.Icc (M₀ + 1) n) := by
      rw [Finset.disjoint_left]; intro i h₁ h₂; simp only [Finset.mem_Icc] at h₁ h₂; omega
    rw [hU, Finset.sum_union hD] at hT_lb
    have hhead : ∑ i ∈ Finset.Icc 1 M₀, (layerMeasure α).real (T ∩ sphereSet α i) ≤ (M₀ : ℝ) := by
      refine (sum_Icc_layerMeasure_real_inter_sphereSet_le T 1 M₀).trans ?_
      rw [Nat.card_Icc]; exact_mod_cast (show M₀ + 1 - 1 ≤ M₀ by omega)
    have hhalf : gap / 2 * (δw * (n : ℝ)) = 2 * (gap / 4 * δw * (n : ℝ)) := by ring
    dsimp only [B] at hBn; linarith
  have hex : ∃ ℓ ∈ Finset.Icc (M₀ + 1) n,
      gap / 4 * δw ≤ (layerMeasure α).real (T ∩ sphereSet α ℓ) := by
    by_contra hall; push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty ⟨n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩ hall
    simp only [Finset.sum_const, nsmul_eq_mul] at hlt
    have hcard : ((Finset.Icc (M₀ + 1) n).card : ℝ) ≤ (n : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (show n + 1 - (M₀ + 1) ≤ n by omega)
    nlinarith
  obtain ⟨ℓ, hℓ_mem, hℓ_lb⟩ := hex
  have hℓ_gt : hWfin.toFinset.sup FreeSemigroup.length + coneLen w < ℓ := by
    have := (Finset.mem_Icc.mp hℓ_mem).1; omega
  obtain ⟨hsub, hfin, hgap', hdiv', hmeas⟩ := union_sphere_layer_valid hWS hWfin hWgap hWdiv hℓ_gt
  exact ⟨W ∪ (T ∩ sphereSet α ℓ), hsub, hfin, hgap', hdiv', by linarith⟩

/-- Pseudorandom density bound on `FreeSemigroup α`: for `k ≥ 2`, `ε > 0`, and a strongly
`k`-product-free `S ⊆ rightCone w` that is `ε`-regular in `rightCone w`, its relative upper
density `d = relUpperLayerDensity (rightCone w) S` satisfies
`d * ∑ i ∈ Finset.range k, (d / (d + 2 * ε)) ^ i ≤ 1`. -/
theorem relUpperLayerDensity_rightCone_mul_geom_le {α : Type*} [Finite α] [Nonempty α]
    {w : Option (FreeSemigroup α)} {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε)
    {S : Set (FreeSemigroup α)} (hSw : S ⊆ rightCone w) (hS : S.IsStronglyMulFree k)
    (hreg : IsEpsRegular w ε S) :
    let d := relUpperLayerDensity (rightCone w) S
    d * ∑ i ∈ Finset.range k, (d / (d + 2 * ε)) ^ i ≤ 1 := by
  dsimp only
  set d : ℝ := relUpperLayerDensity (rightCone w) S
  have hd_nn : 0 ≤ d := relUpperLayerDensity_nonneg hSw
  rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
  · rw [← hd0, zero_mul]; norm_num
  have hden_pos : 0 < d + 2 * ε := by linarith
  set θ : ℝ := d / (d + 2 * ε)
  have hθ_pos : 0 < θ := div_pos hd_pos hden_pos
  have hbound_lt : ∀ θ' : ℝ, 0 ≤ θ' → θ' < θ → d * ∑ i ∈ Finset.range k, θ' ^ i ≤ 1 := by
    intro θ' hθ'_nn hθ'_lt
    have hgap_pos : 0 < d - θ' * (d + 2 * ε) := by
      have := (lt_div_iff₀ hden_pos).mp hθ'_lt; linarith
    obtain ⟨δw, hδw, hδw_ev⟩ := (isDenseSubset_def (rightCone w)).mp (isDenseSubset_rightCone w)
    set step : ℝ := (d - θ' * (d + 2 * ε)) / 4 * δw
    have hstep_pos : 0 < step := by positivity
    have hind : ∀ m : ℕ, ∃ W : Set (FreeSemigroup α),
        W ⊆ S ∧ W.Finite ∧
        (∀ u ∈ W, ∀ v ∈ W,
          u.length = v.length ∨ u.length + coneLen w < v.length ∨
            v.length + coneLen w < u.length) ∧
        Set.IsMulDivisorFreeIn W (rightCone w) ∧
        min θ' ((m : ℝ) * step) ≤ (layerMeasure α).real W := by
      intro m
      induction m with
      | zero =>
        exact ⟨∅, Set.empty_subset S, Set.finite_empty, fun _ h ↦ False.elim h,
          Set.isMulDivisorFreeIn_empty_left _, by simp⟩
      | succ m ih =>
        obtain ⟨W, hWS, hWfin, hWgap, hWdiv, hWlb⟩ := ih
        by_cases hge : θ' ≤ (layerMeasure α).real W
        · exact ⟨W, hWS, hWfin, hWgap, hWdiv, (min_le_left _ _).trans hge⟩
        · push Not at hge
          obtain ⟨W', hW'S, hW'fin, hW'gap, hW'div, hW'lb⟩ :=
            exists_layer_extension_of_isEpsRegular hε hδw hδw_ev hSw hreg hgap_pos
              hWS hWfin hWgap hWdiv hge
          change (layerMeasure α).real W + step ≤ (layerMeasure α).real W' at hW'lb
          have h1 : (m : ℝ) * step ≤ (layerMeasure α).real W := by
            rcases min_cases θ' ((m : ℝ) * step) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
          have h2 : (((m + 1 : ℕ) : ℝ)) * step ≤ (layerMeasure α).real W' := by
            push_cast; linarith
          exact ⟨W', hW'S, hW'fin, hW'gap, hW'div, (min_le_right _ _).trans h2⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (θ' / step)
    obtain ⟨W, hWS, hWfin, hWgap, hWdiv, hWlb⟩ := hind m
    rw [min_eq_left ((div_lt_iff₀ hstep_pos).mp hm).le] at hWlb
    have hdens := relUpperLayerDensity_le_of_hasUniqueMulProductsIn (rightCone_mul_subset w)
      (isDenseSubset_rightCone w) hk hSw hS hWS hWfin
      (hasUniqueMulProductsIn_rightCone_of_length_gap hWgap hWdiv)
    have hsum_le : ∑ i ∈ Finset.range k, θ' ^ i ≤
        ∑ i ∈ Finset.range k, ((layerMeasure α).real W) ^ i :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ hθ'_nn hWlb i
    have hsum_pos : 0 < ∑ i ∈ Finset.range k, ((layerMeasure α).real W) ^ i :=
      lt_of_lt_of_le zero_lt_one (one_le_sum_range_pow MeasureTheory.measureReal_nonneg (by omega))
    exact (mul_le_mul_of_nonneg_left hsum_le hd_nn).trans ((le_div_iff₀ hsum_pos).mp hdens)
  let seq : ℕ → ℝ := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) * θ
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds θ) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    have hsub : Filter.Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hinv
    simpa [seq] using hsub.mul_const θ
  refine le_of_tendsto (tendsto_const_nhds.mul (tendsto_sum_range_pow hseq_tendsto k))
    (Filter.Eventually.of_forall fun n ↦ ?_)
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hfrac_lt : 1 / ((n : ℝ) + 2) < 1 := by
    rw [div_lt_one hn2]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfrac_pos : 0 < 1 / ((n : ℝ) + 2) := div_pos one_pos hn2
  exact hbound_lt (seq n) (mul_nonneg (by linarith) hθ_pos.le) (by nlinarith)

/-! ### 5. Density increment and the `1 / k` upper bound on `FreeSemigroup α` -/

/-- Density increment on `FreeSemigroup α`: for every `ε > 0` and every subset `S`, there exists
a right cone `rightCone w` in which `S ∩ rightCone w` is `ε`-regular with relative upper density
at least `upperLayerDensity S`. -/
theorem exists_rightCone_isEpsRegular {α : Type*} [Finite α] {ε : ℝ} (hε : 0 < ε)
    (S : Set (FreeSemigroup α)) :
    ∃ w : Option (FreeSemigroup α),
      IsEpsRegular w ε (S ∩ rightCone w) ∧
        upperLayerDensity S ≤ relUpperLayerDensity (rightCone w) (S ∩ rightCone w) := by
  by_contra hnone; push Not at hnone
  have hind : ∀ m : ℕ, ∃ w : Option (FreeSemigroup α),
      upperLayerDensity S + (m : ℝ) * ε ≤
        relUpperLayerDensity (rightCone w) (S ∩ rightCone w) := by
    intro m
    induction m with
    | zero => exact ⟨none, by simp⟩
    | succ m ih =>
      obtain ⟨w, hw⟩ := ih
      have hge : upperLayerDensity S ≤ relUpperLayerDensity (rightCone w) (S ∩ rightCone w) := by
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hε.le]
      have hnot : ¬ IsEpsRegular w ε (S ∩ rightCone w) := fun hreg ↦ (hnone w hreg).not_ge hge
      rw [isEpsRegular_iff] at hnot; push Not at hnot
      obtain ⟨v, hv, hlt⟩ := hnot
      have hinter : (S ∩ rightCone w) ∩ rightCone (some v) = S ∩ rightCone (some v) := by
        rw [Set.inter_assoc, Set.inter_eq_right.mpr (rightCone_some_subset_of_mem hv)]
      rw [hinter] at hlt
      exact ⟨some v, by push_cast; linarith⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm' : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
  obtain ⟨w, hw⟩ := hind m
  linarith [upperLayerDensity_nonneg S,
    relUpperLayerDensity_le_one (H := rightCone w) (A := S ∩ rightCone w) Set.inter_subset_right]

/-- Every strongly `k`-product-free subset (`k ≥ 2`) of `FreeSemigroup α` over a finite alphabet
`α` has upper asymptotic density at most `1 / (k : ℝ)`. -/
theorem upperLayerDensity_le_inv_of_isStronglyMulFree {α : Type*} [Finite α] {k : ℕ}
    (hk : 2 ≤ k) {S : Set (FreeSemigroup α)} (hS : S.IsStronglyMulFree k) :
    upperLayerDensity S ≤ 1 / (k : ℝ) := by
  rcases isEmpty_or_nonempty α with hEmpty | hNonempty
  · have hzero : upperLayerDensity S ≤ 0 := upperLayerDensity_le_of_eventually_le <|
      Filter.Eventually.of_forall fun n ↦ by
        have hSempty : S ∩ ballSet α n = ∅ :=
          Set.eq_empty_of_forall_notMem fun w _ ↦ hEmpty.elim w.head
        simp [hSempty]
    exact hzero.trans (by positivity)
  · set d₀ : ℝ := upperLayerDensity S
    have hd₀_nn : 0 ≤ d₀ := upperLayerDensity_nonneg S
    rcases eq_or_lt_of_le hd₀_nn with hd₀_eq | hd₀_pos
    · rw [← hd₀_eq]; positivity
    have heps : ∀ ε : ℝ, 0 < ε → d₀ * ∑ i ∈ Finset.range k, (d₀ / (d₀ + 2 * ε)) ^ i ≤ 1 := by
      intro ε hε
      obtain ⟨w, hreg, hd₀_le⟩ := exists_rightCone_isEpsRegular hε S
      set d : ℝ := relUpperLayerDensity (rightCone w) (S ∩ rightCone w)
      have hgeom := relUpperLayerDensity_rightCone_mul_geom_le hk hε Set.inter_subset_right
        (hS.mono Set.inter_subset_left) hreg
      dsimp only at hgeom
      have hratio_le : d₀ / (d₀ + 2 * ε) ≤ d / (d + 2 * ε) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      have hratio_nn : 0 ≤ d₀ / (d₀ + 2 * ε) := by positivity
      have hsum_le : ∑ i ∈ Finset.range k, (d₀ / (d₀ + 2 * ε)) ^ i ≤
          ∑ i ∈ Finset.range k, (d / (d + 2 * ε)) ^ i :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ hratio_nn hratio_le i
      exact (mul_le_mul hd₀_le hsum_le (Finset.sum_nonneg fun i _ ↦ pow_nonneg hratio_nn i)
        (hd₀_nn.trans hd₀_le)).trans hgeom
    let eps : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have heps_tendsto : Filter.Tendsto eps Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have hratio_tendsto : Filter.Tendsto (fun n : ℕ ↦ d₀ / (d₀ + 2 * eps n)) Filter.atTop
        (nhds 1) := by
      have hden : Filter.Tendsto (fun n : ℕ ↦ d₀ + 2 * eps n) Filter.atTop (nhds d₀) := by
        simpa using tendsto_const_nhds.add (heps_tendsto.const_mul 2)
      simpa [← div_eq_mul_inv, div_self hd₀_pos.ne'] using (hden.inv₀ hd₀_pos.ne').const_mul d₀
    have hprod_tendsto : Filter.Tendsto
        (fun n : ℕ ↦ d₀ * ∑ i ∈ Finset.range k, (d₀ / (d₀ + 2 * eps n)) ^ i) Filter.atTop
        (nhds (d₀ * (k : ℝ))) := by
      have hsum : Filter.Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range k, (d₀ / (d₀ + 2 * eps n)) ^ i)
          Filter.atTop (nhds (k : ℝ)) := by
        simpa using tendsto_sum_range_pow hratio_tendsto k
      exact tendsto_const_nhds.mul hsum
    have hmul_le : d₀ * (k : ℝ) ≤ 1 :=
      le_of_tendsto hprod_tendsto (Filter.Eventually.of_forall fun n ↦ heps (eps n) (by positivity))
    exact (le_div_iff₀ (Nat.cast_pos.mpr (by omega))).mpr hmul_le

/-! ### 6. Sharpness witness in `FreeSemigroup α` -/

/-- The subset of `FreeSemigroup α` consisting of words whose length is congruent to `1` modulo
`k`. -/
def lengthModOneSet (α : Type*) (k : ℕ) : Set (FreeSemigroup α) := {w | w.length % k = 1}
lemma lengthModOneSet_def (α : Type*) (k : ℕ) :
    lengthModOneSet α k = {w | w.length % k = 1} := rfl
@[simp, grind =] lemma mem_lengthModOneSet_iff {α : Type*} {k : ℕ} {w : FreeSemigroup α} :
    w ∈ lengthModOneSet α k ↔ w.length % k = 1 := Iff.rfl

/-- For `k ≥ 2`, every generator `FreeSemigroup.of x` belongs to `lengthModOneSet α k`. -/
theorem of_mem_lengthModOneSet {α : Type*} (x : α) {k : ℕ} (hk : 2 ≤ k) :
    FreeSemigroup.of x ∈ lengthModOneSet α k := by
  rw [mem_lengthModOneSet_iff, length_of, Nat.mod_eq_of_lt (by omega)]

private lemma length_mod_of_mem_mulFold_lengthModOneSet {α : Type*} {k : ℕ} (hk : 2 ≤ k) :
    ∀ {ℓ : ℕ}, 1 ≤ ℓ → ∀ {w : FreeSemigroup α},
      w ∈ Set.mulFold (lengthModOneSet α k) ℓ → w.length % k = ℓ % k
  | 0, h, _, _ => absurd h (by omega)
  | 1, _, _, hw => by
    rw [Set.mulFold_one, mem_lengthModOneSet_iff] at hw; rw [hw, Nat.mod_eq_of_lt (by omega)]
  | m + 2, _, _, hw => by
    rw [Set.mulFold_succ_succ] at hw; rcases hw with ⟨a, ha, b, hb, rfl⟩
    rw [length_mul, Nat.add_mod, mem_lengthModOneSet_iff.mp ha,
      length_mod_of_mem_mulFold_lengthModOneSet hk (by omega) hb, Nat.add_mod_mod,
      show 1 + (m + 1) = m + 2 by omega]

/-- For `k ≥ 2`, `lengthModOneSet α k` is strongly `k`-product-free. -/
theorem isStronglyMulFree_lengthModOneSet (α : Type*) {k : ℕ} (hk : 2 ≤ k) :
    (lengthModOneSet α k).IsStronglyMulFree k := by
  intro ℓ h2 hℓk
  rw [Set.isKMulFree_iff_disjoint_mulFold, Set.disjoint_left]
  intro w hw1 hw2
  have hmod := (length_mod_of_mem_mulFold_lengthModOneSet hk (by omega) hw1).symm.trans
    (mem_lengthModOneSet_iff.mp hw2)
  rcases eq_or_lt_of_le hℓk with rfl | hlt
  · simp at hmod
  · rw [Nat.mod_eq_of_lt hlt] at hmod; omega

/-- Over any nonempty finite alphabet `α` and for `k ≥ 2`, `lengthModOneSet α k`
attains the sharp upper asymptotic density `1 / (k : ℝ)`. -/
theorem upperLayerDensity_lengthModOneSet (α : Type*) [Finite α] [Nonempty α] {k : ℕ}
    (hk : 2 ≤ k) :
    upperLayerDensity (lengthModOneSet α k) = 1 / (k : ℝ) := by
  refine le_antisymm
    (upperLayerDensity_le_inv_of_isStronglyMulFree hk (isStronglyMulFree_lengthModOneSet α hk)) ?_
  rw [upperLayerDensity_def]
  have hfreq : ∃ᶠ n : ℕ in Filter.atTop,
      1 / (k : ℝ) ≤ (layerMeasure α).real (lengthModOneSet α k ∩ ballSet α n) /
        (layerMeasure α).real (ballSet α n) := by
    rw [Filter.frequently_atTop]; intro N
    refine ⟨(N + 1) * k, by nlinarith, ?_⟩
    rw [layerMeasure_real_inter_ballSet, layerMeasure_real_ballSet]
    let g : ℕ → ℕ := fun j ↦ j * k + 1
    have hg_inj : Function.Injective g := fun j₁ j₂ h ↦
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (by dsimp only [g] at h; omega)
    have hsub : (Finset.range (N + 1)).image g ⊆ Finset.Icc 1 ((N + 1) * k) := by
      intro i hi; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]
      have hjk : (j + 1) * k ≤ (N + 1) * k := Nat.mul_le_mul_right k hj
      exact ⟨by dsimp only [g]; omega, by dsimp only [g]; nlinarith⟩
    have hsum_ge : ((N + 1 : ℕ) : ℝ) ≤ ∑ i ∈ Finset.Icc 1 ((N + 1) * k),
        (layerMeasure α).real (lengthModOneSet α k ∩ sphereSet α i) := by
      calc ((N + 1 : ℕ) : ℝ)
          = ∑ _j ∈ Finset.range (N + 1), (1 : ℝ) := by simp
        _ = ∑ j ∈ Finset.range (N + 1),
              (layerMeasure α).real (lengthModOneSet α k ∩ sphereSet α (g j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hEq : lengthModOneSet α k ∩ sphereSet α (g j) = sphereSet α (g j) := by
              ext w; simp only [Set.mem_inter_iff, mem_lengthModOneSet_iff, mem_sphereSet_iff,
                and_iff_right_iff_imp]
              intro hlen; rw [hlen]; dsimp only [g]
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            rw [hEq, layerMeasure_real_sphereSet_succ]
        _ = ∑ i ∈ (Finset.range (N + 1)).image g,
              (layerMeasure α).real (lengthModOneSet α k ∩ sphereSet α i) :=
            (Finset.sum_image (f := fun i ↦
              (layerMeasure α).real (lengthModOneSet α k ∩ sphereSet α i))
              (fun _ _ _ _ h ↦ hg_inj h)).symm
        _ ≤ ∑ i ∈ Finset.Icc 1 ((N + 1) * k),
              (layerMeasure α).real (lengthModOneSet α k ∩ sphereSet α i) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ ↦ MeasureTheory.measureReal_nonneg)
    have hden_pos : (0 : ℝ) < (((N + 1) * k : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < (N + 1) * k by nlinarith)
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) hden_pos]
    push_cast at hsum_ge ⊢; nlinarith
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (layerMeasure α).real (lengthModOneSet α k ∩ ballSet α n) /
        (layerMeasure α).real (ballSet α n)) := by
    simpa only [Set.univ_inter] using
      isBoundedUnder_relUpperLayerDensity (Set.subset_univ (lengthModOneSet α k))
  exact Filter.le_limsup_of_frequently_le hfreq hbdd

/-- **Sharpness and non-vacuity of the `1 / k` free-semigroup bound**: over any nonempty finite
alphabet `α` and `k ≥ 2`, there exists a nonempty strongly `k`-product-free subset of
`FreeSemigroup α` of upper asymptotic density `1 / (k : ℝ)`. -/
theorem exists_isStronglyMulFree_upperLayerDensity_eq {α : Type*} [Finite α] [Nonempty α]
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ S : Set (FreeSemigroup α),
      S.Nonempty ∧ S.IsStronglyMulFree k ∧ upperLayerDensity S = 1 / (k : ℝ) := by
  obtain ⟨x⟩ := ‹Nonempty α›
  exact ⟨lengthModOneSet α k, ⟨FreeSemigroup.of x, of_mem_lengthModOneSet x hk⟩,
    isStronglyMulFree_lengthModOneSet α hk, upperLayerDensity_lengthModOneSet α hk⟩

/-- Unconditional non-degenerate joint-hypothesis witness on `FreeSemigroup (Fin 2)` for
`upperLayerDensity_le_inv_of_isStronglyMulFree`. -/
theorem nonvacuity_upperLayerDensity_le_inv_of_isStronglyMulFree {k : ℕ} (hk : 2 ≤ k) :
    let S : Set (FreeSemigroup (Fin 2)) := lengthModOneSet (Fin 2) k
    2 ≤ Nat.card (Fin 2) ∧
      S.Nonempty ∧
      S.IsStronglyMulFree k ∧
      upperLayerDensity S ≤ 1 / (k : ℝ) := by
  intro S
  have hS := isStronglyMulFree_lengthModOneSet (Fin 2) hk
  exact ⟨by simp, ⟨FreeSemigroup.of (0 : Fin 2), of_mem_lengthModOneSet (0 : Fin 2) hk⟩, hS,
    upperLayerDensity_le_inv_of_isStronglyMulFree hk hS⟩

end FS

end Papers.arxiv_2302_03748
