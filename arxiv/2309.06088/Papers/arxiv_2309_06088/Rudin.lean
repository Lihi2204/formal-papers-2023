module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Szilárd Gy. Révész, "Kahane's upper density and syndetic sets in LCA groups",
arXiv:2309.06088 (v2), https://arxiv.org/abs/2309.06088v2. Original paper copyright (c) 2023
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Group.Measure

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Separation.Regular

/-!
# Rudin's Almost-Invariance Lemma for Haar Measure on LCA Groups

This file proves Rudin's almost-invariance lemma (and its symmetric difference-set variant) for
additive Haar measures on locally compact Abelian Hausdorff groups using Ruzsa's elementary
polynomial-growth argument. Given any compact set `C` and any `ε > 0`, there exists a precompact
open neighborhood `W` of `0` such that `V = W - W` satisfies
`μ (V + C) < ENNReal.ofReal (1 + ε) * μ V`.

## Main declarations

- `Papers.arxiv_2309_06088.iterAddSet`: iterated Minkowski sumset `iterAddSet K m` (`0 ↦ {0}`,
  `m + 1 ↦ iterAddSet K m + K`), together with its basic algebraic and topological API.
- `Papers.arxiv_2309_06088.exists_precompactOpen_sub_measure_add_lt`: symmetric difference-set
  form
  of Rudin's lemma, producing an open neighborhood `W` of `0` with compact closure such that
  `μ ((W - W) + C) < ENNReal.ofReal (1 + ε) * μ (W - W)`.
- `Papers.arxiv_2309_06088.exists_precompactOpen_sub_measure_add_lt_ennreal`: extended nonnegative
  real multiplier form of `exists_precompactOpen_sub_measure_add_lt`.
- `Papers.arxiv_2309_06088.exists_precompactOpen_sub_measure_add_lt_toReal`: real-valued corollary
  of `exists_precompactOpen_sub_measure_add_lt`.
- `Papers.arxiv_2309_06088.rudin_haar_almost_invariant`: Rudin's lemma producing a nonempty
  precompact open set `V` with `μ (V + C) < ENNReal.ofReal (1 + ε) * μ V`.
- `Papers.arxiv_2309_06088.rudin_haar_almost_invariant_ennreal`: extended nonnegative real
  multiplier form of `rudin_haar_almost_invariant`.
- `Papers.arxiv_2309_06088.rudin_haar_almost_invariant_toReal`: real-valued corollary of
  `rudin_haar_almost_invariant`.

## Source correspondence

Formalizes Theorem 2 (`th:Rudinlemma`) and the symmetric difference-set variant used in the
proof of Lemma 5 (`l:partition`) from `main.tex`
(Szilárd Gy. Révész, "Kahane's upper density and syndetic sets in LCA groups", arXiv:2309.06088).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_06088

open Set Filter MeasureTheory
open scoped Pointwise Topology ENNReal

section IterAddSet

variable {G : Type*}

/-- The `m`-fold iterated Minkowski sumset of a subset `K` of an additive monoid, defined
recursively by `iterAddSet K 0 = {0}` and `iterAddSet K (m + 1) = iterAddSet K m + K`. -/
@[expose] def iterAddSet [AddZeroClass G] (K : Set G) : ℕ → Set G
  | 0 => {0}
  | m + 1 => iterAddSet K m + K

/-- Unfolding characterization of `iterAddSet` via natural-number recursion. -/
lemma iterAddSet_def [AddZeroClass G] (K : Set G) :
    iterAddSet K = Nat.rec ({0} : Set G) (fun _ s ↦ s + K) := by
  funext m
  induction m with
  | zero => rfl
  | succ m ih => simpa [iterAddSet] using congrArg (· + K) ih

@[simp, grind =]
lemma iterAddSet_zero [AddZeroClass G] (K : Set G) : iterAddSet K 0 = {0} := rfl

@[simp, grind =]
lemma iterAddSet_succ [AddZeroClass G] (K : Set G) (m : ℕ) :
    iterAddSet K (m + 1) = iterAddSet K m + K := rfl

/-- The `1`-fold iterated Minkowski sumset of `K` equals `K`. -/
lemma iterAddSet_one [AddZeroClass G] (K : Set G) : iterAddSet K 1 = K := by
  simp [iterAddSet]

/-- Iterated Minkowski sumsets are additive in the step index. -/
lemma iterAddSet_add [AddMonoid G] (K : Set G) (m n : ℕ) :
    iterAddSet K (m + n) = iterAddSet K m + iterAddSet K n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, iterAddSet_succ, ih, iterAddSet_succ, add_assoc]

/-- Iterated Minkowski sumsets are monotone with respect to set inclusion. -/
lemma iterAddSet_mono [AddZeroClass G] {K L : Set G} (h : K ⊆ L) (m : ℕ) :
    iterAddSet K m ⊆ iterAddSet L m := by
  induction m with
  | zero => exact Subset.rfl
  | succ m ih => exact Set.add_subset_add ih h

/-- If `0 ∈ K`, then `0` belongs to every iterated Minkowski sumset `iterAddSet K m`. -/
lemma zero_mem_iterAddSet [AddZeroClass G] {K : Set G} (h0 : (0 : G) ∈ K) (m : ℕ) :
    (0 : G) ∈ iterAddSet K m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simpa using Set.add_mem_add ih h0

/-- If `K` is nonempty, then every iterated Minkowski sumset `iterAddSet K m` is nonempty. -/
lemma nonempty_iterAddSet [AddZeroClass G] {K : Set G} (hK : K.Nonempty) (m : ℕ) :
    (iterAddSet K m).Nonempty := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih => exact ih.add hK

/-- Pointwise negation commutes with iterated Minkowski sumsets in an Abelian group. -/
lemma neg_iterAddSet [AddCommGroup G] (K : Set G) (m : ℕ) :
    -(iterAddSet K m) = iterAddSet (-K) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterAddSet_succ, iterAddSet_succ, neg_add_rev, add_comm, ih]

/-- For a symmetric subset `K` of an Abelian group, the `2 * m`-fold iterated sumset equals the
difference set of the `m`-fold iterated sumset. -/
lemma iterAddSet_two_mul_eq_sub [AddCommGroup G] {K : Set G} (hK : -K = K) (m : ℕ) :
    iterAddSet K (2 * m) = iterAddSet K m - iterAddSet K m := by
  rw [two_mul, iterAddSet_add, sub_eq_add_neg, neg_iterAddSet, hK]

/-- Every positive iterated Minkowski sumset of an open set in a topological additive group is
open. -/
lemma isOpen_iterAddSet [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    {K : Set G} (hK : IsOpen K) {m : ℕ} (hm : 0 < m) : IsOpen (iterAddSet K m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [iterAddSet_succ]
  exact hK.add_left

/-- Every iterated Minkowski sumset of a compact set is compact. -/
lemma isCompact_iterAddSet [AddZeroClass G] [TopologicalSpace G] [ContinuousAdd G]
    {K : Set G} (hK : IsCompact K) (m : ℕ) : IsCompact (iterAddSet K m) := by
  induction m with
  | zero => exact isCompact_singleton
  | succ m ih =>
    rw [iterAddSet_succ]
    exact ih.add hK

/-- If `closure K` is compact in a Hausdorff additive topological monoid, then the closure of
`iterAddSet K m` is contained in `iterAddSet (closure K) m`. -/
lemma closure_iterAddSet_subset [AddZeroClass G] [TopologicalSpace G] [ContinuousAdd G]
    [T2Space G] {K : Set G} (hK : IsCompact (closure K)) (m : ℕ) :
    closure (iterAddSet K m) ⊆ iterAddSet (closure K) m :=
  ((isCompact_iterAddSet hK m).isClosed).closure_subset_iff.mpr
    (iterAddSet_mono subset_closure m)

/-- Every iterated Minkowski sumset of a set with compact closure in a Hausdorff additive
topological monoid has compact closure. -/
lemma isCompact_closure_iterAddSet [AddZeroClass G] [TopologicalSpace G] [ContinuousAdd G]
    [T2Space G] {K : Set G} (hK : IsCompact (closure K)) (m : ℕ) :
    IsCompact (closure (iterAddSet K m)) :=
  (isCompact_iterAddSet hK m).of_isClosed_subset isClosed_closure
    (closure_iterAddSet_subset hK m)

end IterAddSet

section PolynomialGrowthHelpers

private lemma iterAddSet_subset_iterAddSet_add {G : Type*} [AddCommGroup G] {K T : Set G}
    (hKT : K + K ⊆ T + K) (m : ℕ) :
    iterAddSet K (m + 1) ⊆ iterAddSet T m + K := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      iterAddSet K (m + 2) = iterAddSet K (m + 1) + K := rfl
      _ ⊆ (iterAddSet T m + K) + K := Set.add_subset_add_right ih
      _ = iterAddSet T m + (K + K) := by rw [add_assoc]
      _ ⊆ iterAddSet T m + (T + K) := Set.add_subset_add_left hKT
      _ = (iterAddSet T m + T) + K := by rw [add_assoc]
      _ = iterAddSet T (m + 1) + K := rfl

private lemma exists_finset_cover_iterAddSet {G : Type*} [AddCommGroup G] (T : Finset G) (m : ℕ) :
    ∃ S : Finset G, S.card ≤ (m + 1) ^ T.card ∧ iterAddSet (T : Set G) m ⊆ (S : Set G) := by
  classical
  let φ : (T → Fin (m + 1)) → G := fun f ↦ ∑ t : T, (f t : ℕ) • (t : G)
  refine ⟨Finset.univ.image φ, ?_, ?_⟩
  · calc
      (Finset.univ.image φ).card ≤ (Finset.univ : Finset (T → Fin (m + 1))).card :=
        Finset.card_image_le
      _ = (m + 1) ^ T.card := by
        simp [Fintype.card_pi]
  · have hmem : ∀ k : ℕ, ∀ x ∈ iterAddSet (T : Set G) k,
        ∃ f : T → ℕ, (∀ t, f t ≤ k) ∧ x = ∑ t : T, f t • (t : G) := by
      intro k
      induction k with
      | zero =>
        intro x hx
        simp only [iterAddSet_zero, mem_singleton_iff] at hx
        refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, ?_⟩
        simp [hx]
      | succ k ih =>
        intro x hx
        rw [iterAddSet_succ] at hx
        rcases Set.mem_add.mp hx with ⟨y, hy, z, hz, rfl⟩
        rcases ih y hy with ⟨f, hf, rfl⟩
        have hz' : z ∈ T := by simpa using hz
        let z₀ : T := ⟨z, hz'⟩
        refine ⟨fun t ↦ f t + if t = z₀ then 1 else 0, ?_, ?_⟩
        · intro t
          dsimp only
          split_ifs
          · exact Nat.add_le_add_right (hf t) 1
          · exact (hf t).trans (Nat.le_succ k)
        · have hsum :
              ∑ t : T, (f t + if t = z₀ then 1 else 0) • (t : G) =
                (∑ t : T, f t • (t : G)) + ∑ t : T, (if t = z₀ then 1 else 0) • (t : G) := by
            simp_rw [add_nsmul, Finset.sum_add_distrib]
          rw [hsum]
          congr 1
          simp [z₀]
    intro x hx
    rcases hmem m x hx with ⟨f, hf, rfl⟩
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ?_)
    refine ⟨fun t ↦ ⟨f t, Nat.lt_succ_of_le (hf t)⟩, Finset.mem_univ _, ?_⟩
    rfl

private lemma exists_nat_succ_lt_of_poly_bound {a : ℕ → ℝ} {c M : ℝ} {d : ℕ}
    (hc : 1 < c) (ha0 : 0 < a 0) (hbound : ∀ m : ℕ, a m ≤ (2 * ((m + 1 : ℕ) : ℝ)) ^ d * M) :
    ∃ m : ℕ, a (m + 1) < c * a m := by
  by_contra h
  push Not at h
  have hgrow : ∀ m : ℕ, c ^ m * a 0 ≤ a m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        c ^ (m + 1) * a 0 = c * (c ^ m * a 0) := by ring
        _ ≤ c * a m := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ a (m + 1) := h m
  have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ d / c ^ n)) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt d hc
  have hshift : Tendsto (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ d / c ^ (m + 1))) atTop (𝓝 0) :=
    htend.comp (tendsto_add_atTop_nat 1)
  let B : ℝ := c * (2 : ℝ) ^ d * M
  have hscaled : Tendsto (fun m : ℕ ↦ B * (((m + 1 : ℕ) : ℝ) ^ d / c ^ (m + 1))) atTop (𝓝 0) := by
    simpa using hshift.const_mul B
  have hev : ∀ᶠ m in atTop, B * (((m + 1 : ℕ) : ℝ) ^ d / c ^ (m + 1)) < a 0 :=
    hscaled.eventually (Iio_mem_nhds ha0)
  obtain ⟨m, hm⟩ := hev.exists
  have hc_pos : 0 < c := by linarith
  have hcpow_pos : 0 < c ^ m := pow_pos hc_pos m
  have hle : c ^ m * a 0 ≤ (2 * ((m + 1 : ℕ) : ℝ)) ^ d * M := (hgrow m).trans (hbound m)
  have hrew : B * (((m + 1 : ℕ) : ℝ) ^ d / c ^ (m + 1)) =
      ((2 * ((m + 1 : ℕ) : ℝ)) ^ d * M) / c ^ m := by
    simp only [B, pow_succ, mul_pow]
    field_simp [hc_pos.ne', hcpow_pos.ne']
  rw [hrew, div_lt_iff₀ hcpow_pos] at hm
  linarith

end PolynomialGrowthHelpers

section RudinLemma

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

private lemma isCompact_closure_sub [T2Space G] {W : Set G} (hW : IsCompact (closure W)) :
    IsCompact (closure (W - W)) := by
  have hcomp : IsCompact (closure W + -(closure W)) := hW.add hW.neg
  have hsub : closure (W - W) ⊆ closure W + -(closure W) := by
    refine hcomp.isClosed.closure_subset_iff.mpr ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, subset_closure ha, -b, by simpa using subset_closure hb, (sub_eq_add_neg a b).symm⟩
  exact hcomp.of_isClosed_subset isClosed_closure hsub

private lemma exists_symmetric_precompactOpen_superset [LocallyCompactSpace G] [T2Space G]
    {C : Set G} (hC : IsCompact C) :
    ∃ K : Set G, IsOpen K ∧ (0 : G) ∈ K ∧ -K = K ∧ C ⊆ K ∧ IsCompact (closure K) := by
  obtain ⟨U₀, hU₀_open, h0_U₀, _, hU₀_comp⟩ :=
    exists_open_between_and_isCompact_closure (K := ({0} : Set G)) (U := Set.univ)
      isCompact_singleton isOpen_univ (subset_univ _)
  let U : Set G := U₀ ∩ (-U₀)
  have hU_open : IsOpen U := hU₀_open.inter hU₀_open.neg
  have h0_U : (0 : G) ∈ U := ⟨h0_U₀ (mem_singleton 0), by simpa using h0_U₀ (mem_singleton 0)⟩
  have hU_symm : -U = U := by
    ext x
    simp [U, and_comm]
  have hU_comp : IsCompact (closure U) :=
    hU₀_comp.of_isClosed_subset isClosed_closure (closure_mono Set.inter_subset_left)
  let C' : Set G := C ∪ (-C) ∪ {0}
  have hC'_comp : IsCompact C' := (hC.union hC.neg).union isCompact_singleton
  have h0_C' : (0 : G) ∈ C' := Or.inr (mem_singleton 0)
  have hC'_symm : -C' = C' := by
    ext x
    simp [C', or_comm]
  refine ⟨C' + U, hU_open.add_left, ?_, ?_, ?_, ?_⟩
  · simpa using Set.add_mem_add h0_C' h0_U
  · rw [neg_add_rev, add_comm, hC'_symm, hU_symm]
  · intro x hx
    have hx' : x ∈ C' := Or.inl (Or.inl hx)
    simpa using Set.add_mem_add hx' h0_U
  · have hsub : closure (C' + U) ⊆ C' + closure U :=
      ((hC'_comp.add hU_comp).isClosed).closure_subset_iff.mpr
        (Set.add_subset_add Subset.rfl subset_closure)
    exact (hC'_comp.add hU_comp).of_isClosed_subset isClosed_closure hsub

private lemma exists_finset_add_self_subset {K : Set G} (hK_open : IsOpen K) (h0 : (0 : G) ∈ K)
    (hK_comp : IsCompact (closure K)) :
    ∃ T : Finset G, K + K ⊆ (T : Set G) + K := by
  have hcov : closure K + closure K ⊆ ⋃ x : G, (x +ᵥ K) := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x, ?_⟩
    exact ⟨0, h0, by simp⟩
  obtain ⟨T, hT⟩ := (hK_comp.add hK_comp).elim_finite_subcover (fun x : G ↦ x +ᵥ K)
    (fun x ↦ hK_open.vadd x) hcov
  refine ⟨T, ?_⟩
  intro y hy
  have hy' : y ∈ closure K + closure K := Set.add_subset_add subset_closure subset_closure hy
  rcases Set.mem_iUnion₂.mp (hT hy') with ⟨t, ht, k, hk, rfl⟩
  exact Set.add_mem_add (Finset.mem_coe.mpr ht) hk

private lemma measure_iterAddSet_le [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure]
    {K : Set G} {T : Finset G} (hKT : K + K ⊆ (T : Set G) + K) (m : ℕ) :
    μ (iterAddSet K (m + 1)) ≤ ((m + 1) ^ T.card : ℕ) * μ K := by
  obtain ⟨S, hS_card, hS_sub⟩ := exists_finset_cover_iterAddSet T m
  have hcov : iterAddSet K (m + 1) ⊆ ⋃ s ∈ S, s +ᵥ K := by
    intro x hx
    rcases Set.mem_add.mp (iterAddSet_subset_iterAddSet_add hKT m hx) with ⟨a, ha, b, hb, rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨a, Finset.mem_coe.mp (hS_sub ha), b, hb, rfl⟩
  calc
    μ (iterAddSet K (m + 1)) ≤ μ (⋃ s ∈ S, s +ᵥ K) := measure_mono hcov
    _ ≤ ∑ s ∈ S, μ (s +ᵥ K) := measure_biUnion_finset_le S (fun s ↦ s +ᵥ K)
    _ = ∑ _s ∈ S, μ K := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hpre : s +ᵥ K = (fun h ↦ (-s) + h) ⁻¹' K := by
        ext x
        simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      rw [hpre, measure_preimage_add]
    _ = (S.card : ℝ≥0∞) * μ K := by simp
    _ ≤ (((m + 1) ^ T.card : ℕ) : ℝ≥0∞) * μ K := by
      gcongr

/-- Symmetric difference-set form of Rudin's almost-invariance lemma for additive Haar measure on
a locally compact Abelian Hausdorff group: for any compact set `C` and any `ε > 0`, there exists
an open neighborhood `W` of `0` with compact closure such that
`μ ((W - W) + C) < ENNReal.ofReal (1 + ε) * μ (W - W)`. -/
theorem exists_precompactOpen_sub_measure_add_lt [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]
    {C : Set G} (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Set G, IsOpen W ∧ (0 : G) ∈ W ∧ IsCompact (closure W) ∧
      μ ((W - W) + C) < ENNReal.ofReal (1 + ε) * μ (W - W) := by
  obtain ⟨K, hK_open, h0_K, hK_symm, hCK, hK_comp⟩ :=
    exists_symmetric_precompactOpen_superset hC
  obtain ⟨T, hKT⟩ := exists_finset_add_self_subset hK_open h0_K hK_comp
  let W : ℕ → Set G := fun m ↦ iterAddSet K (m + 1)
  let V : ℕ → Set G := fun m ↦ W m - W m
  have hV_eq : ∀ m, V m = iterAddSet K (2 * (m + 1)) := fun m ↦
    (iterAddSet_two_mul_eq_sub hK_symm (m + 1)).symm
  have hV_open : ∀ m, IsOpen (V m) := fun m ↦ by
    rw [hV_eq]
    exact isOpen_iterAddSet hK_open (by omega)
  have hV_ne : ∀ m, (V m).Nonempty := fun m ↦ by
    rw [hV_eq]
    exact nonempty_iterAddSet ⟨0, h0_K⟩ _
  have hV_lt_top : ∀ m, μ (V m) < ⊤ := fun m ↦ by
    rw [hV_eq]
    exact (measure_mono subset_closure).trans_lt
      (isCompact_closure_iterAddSet hK_comp _).measure_lt_top
  have hV_pos : ∀ m, 0 < μ (V m) := fun m ↦
    (hV_open m).measure_pos μ (hV_ne m)
  have hK_lt_top : μ K < ⊤ :=
    (measure_mono subset_closure).trans_lt hK_comp.measure_lt_top
  let a : ℕ → ℝ := fun m ↦ (μ (V m)).toReal
  have ha0 : 0 < a 0 := ENNReal.toReal_pos (hV_pos 0).ne' (hV_lt_top 0).ne
  have hbound : ∀ m : ℕ, a m ≤ (2 * ((m + 1 : ℕ) : ℝ)) ^ T.card * (μ K).toReal := by
    intro m
    have hle_enn : μ (V m) ≤ (((2 * (m + 1)) ^ T.card : ℕ) : ℝ≥0∞) * μ K := by
      have hidx : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [hV_eq, hidx]
      exact measure_iterAddSet_le μ hKT (2 * m + 1)
    have hrhs_ne : ((((2 * (m + 1)) ^ T.card : ℕ) : ℝ≥0∞) * μ K) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hK_lt_top.ne
    have hreal := ENNReal.toReal_mono hrhs_ne hle_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_mul,
      Nat.cast_ofNat] at hreal
    exact hreal
  obtain ⟨m, hm⟩ := exists_nat_succ_lt_of_poly_bound (c := 1 + ε) (by linarith) ha0 hbound
  refine ⟨W m, isOpen_iterAddSet hK_open (Nat.succ_pos m), zero_mem_iterAddSet h0_K (m + 1),
    isCompact_closure_iterAddSet hK_comp (m + 1), ?_⟩
  have hstep : V m + C ⊆ V (m + 1) := by
    rw [hV_eq m, hV_eq (m + 1)]
    have hidx : 2 * (m + 1 + 1) = 2 * (m + 1) + 1 + 1 := by omega
    rw [hidx, iterAddSet_succ, iterAddSet_succ]
    intro x hx
    rcases Set.mem_add.mp hx with ⟨u, hu, c, hc, rfl⟩
    have h1 : u + c ∈ iterAddSet K (2 * (m + 1)) + K := Set.add_mem_add hu (hCK hc)
    simpa using Set.add_mem_add h1 h0_K
  have hlt_enn : μ (V (m + 1)) < ENNReal.ofReal (1 + ε) * μ (V m) := by
    rw [← ENNReal.toReal_lt_toReal (hV_lt_top (m + 1)).ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hV_lt_top m).ne)]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
    exact hm
  exact (measure_mono hstep).trans_lt hlt_enn

/-- Extended nonnegative real multiplier form of `exists_precompactOpen_sub_measure_add_lt`. -/
theorem exists_precompactOpen_sub_measure_add_lt_ennreal [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]
    {C : Set G} (hC : IsCompact C) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ W : Set G, IsOpen W ∧ (0 : G) ∈ W ∧ IsCompact (closure W) ∧
      μ ((W - W) + C) < (1 + ε) * μ (W - W) := by
  by_cases htop : ε = ⊤
  · obtain ⟨W, hW_open, h0_W, hW_comp, hlt⟩ :=
      exists_precompactOpen_sub_measure_add_lt μ hC zero_lt_one
    refine ⟨W, hW_open, h0_W, hW_comp, ?_⟩
    have hmul_le : ENNReal.ofReal (1 + 1) * μ (W - W) ≤ (1 + ε) * μ (W - W) := by
      gcongr
      simp [htop]
    exact hlt.trans_le hmul_le
  · have hε_real : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    obtain ⟨W, hW_open, h0_W, hW_comp, hlt⟩ :=
      exists_precompactOpen_sub_measure_add_lt μ hC hε_real
    refine ⟨W, hW_open, h0_W, hW_comp, ?_⟩
    have hcoeff : ENNReal.ofReal (1 + ε.toReal) = 1 + ε := by
      rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal htop]
    rwa [hcoeff] at hlt

/-- Real-valued form of `exists_precompactOpen_sub_measure_add_lt`. -/
theorem exists_precompactOpen_sub_measure_add_lt_toReal [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]
    {C : Set G} (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Set G, IsOpen W ∧ (0 : G) ∈ W ∧ IsCompact (closure W) ∧
      (μ ((W - W) + C)).toReal < (1 + ε) * (μ (W - W)).toReal := by
  obtain ⟨W, hW_open, h0_W, hW_comp, hlt⟩ :=
    exists_precompactOpen_sub_measure_add_lt μ hC hε
  have hV_lt_top : μ (W - W) < ⊤ :=
    (measure_mono subset_closure).trans_lt (isCompact_closure_sub hW_comp).measure_lt_top
  have hVC_lt_top : μ ((W - W) + C) < ⊤ :=
    hlt.trans (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV_lt_top)
  refine ⟨W, hW_open, h0_W, hW_comp, ?_⟩
  have hreal := (ENNReal.toReal_lt_toReal hVC_lt_top.ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV_lt_top.ne)).mpr hlt
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hreal

/-- Rudin's almost-invariance lemma for additive Haar measure on a locally compact Abelian
Hausdorff group: for every compact set `C` and every `ε > 0`, there exists a nonempty open set `V`
with compact closure such that `μ (V + C) < ENNReal.ofReal (1 + ε) * μ V`. -/
theorem rudin_haar_almost_invariant [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]
    {C : Set G} (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set G, IsOpen V ∧ V.Nonempty ∧ IsCompact (closure V) ∧
      μ (V + C) < ENNReal.ofReal (1 + ε) * μ V := by
  obtain ⟨W, hW_open, h0_W, hW_comp, hlt⟩ :=
    exists_precompactOpen_sub_measure_add_lt μ hC hε
  refine ⟨W - W, ?_, ?_, isCompact_closure_sub hW_comp, hlt⟩
  · rw [sub_eq_add_neg]
    exact hW_open.neg.add_left
  · exact ⟨0, by simpa using Set.sub_mem_sub h0_W h0_W⟩

/-- Extended nonnegative real multiplier form of `rudin_haar_almost_invariant`. -/
theorem rudin_haar_almost_invariant_ennreal [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]
    {C : Set G} (hC : IsCompact C) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ V : Set G, IsOpen V ∧ V.Nonempty ∧ IsCompact (closure V) ∧
      μ (V + C) < (1 + ε) * μ V := by
  obtain ⟨W, hW_open, h0_W, hW_comp, hlt⟩ :=
    exists_precompactOpen_sub_measure_add_lt_ennreal μ hC hε
  refine ⟨W - W, ?_, ?_, isCompact_closure_sub hW_comp, hlt⟩
  · rw [sub_eq_add_neg]
    exact hW_open.neg.add_left
  · exact ⟨0, by simpa using Set.sub_mem_sub h0_W h0_W⟩

/-- Real-valued form of `rudin_haar_almost_invariant`. -/
theorem rudin_haar_almost_invariant_toReal [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]
    {C : Set G} (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set G, IsOpen V ∧ V.Nonempty ∧ IsCompact (closure V) ∧
      (μ (V + C)).toReal < (1 + ε) * (μ V).toReal := by
  obtain ⟨W, hW_open, h0_W, hW_comp, hlt⟩ :=
    exists_precompactOpen_sub_measure_add_lt_toReal μ hC hε
  refine ⟨W - W, ?_, ?_, isCompact_closure_sub hW_comp, hlt⟩
  · rw [sub_eq_add_neg]
    exact hW_open.neg.add_left
  · exact ⟨0, by simpa using Set.sub_mem_sub h0_W h0_W⟩

end RudinLemma

end Papers.arxiv_2309_06088
