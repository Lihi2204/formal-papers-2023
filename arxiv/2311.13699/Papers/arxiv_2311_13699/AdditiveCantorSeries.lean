module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliot Glazer, "A Topological Tennenbaum
   Theorem", arXiv:2311.13699, https://arxiv.org/abs/2311.13699v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13699.CantorMeasure

/-!
# Additive Cantor Series Engine

This module formalizes the additive Cantor-series engine used in the proof of Theorem 1 and in
Claim 1 of Theorem 2 of Elliot Glazer's *A Topological Tennenbaum Theorem* (`arXiv:2311.13699v1`),
working in canonically ordered semirings without subtraction.

## Main declarations

- `Papers.arxiv_2311_13699.addPartialSum`, `Papers.arxiv_2311_13699.addBoundHyp`,
  `Papers.arxiv_2311_13699.addSeriesLimit`:
  finite partial sums `base + ∑_{i < N, r i = true} y i`, rapid metric convergence hypothesis, and
  Cantor-series limit `z_r`.
- `Papers.arxiv_2311_13699.sum_ne_of_five_mul_lt`:
  distinct finite index sets yield distinct subset sums whenever `0 < y 0` and
  `5 * y n < y (n + 1)`.
- `Papers.arxiv_2311_13699.cauchySeq_addPartialSum`,
  `Papers.arxiv_2311_13699.tendsto_addPartialSum`,
  `Papers.arxiv_2311_13699.measurable_addSeriesLimit`,
  `Papers.arxiv_2311_13699.injective_addSeriesLimit`,
  `Papers.arxiv_2311_13699.addSeriesLimit_union_finset`:
  Cauchy convergence, Borel measurability, injectivity, and finite-union additivity of `z_r`.
- `Papers.arxiv_2311_13699.fairCoinMeasure_add_claim`,
  `Papers.arxiv_2311_13699.false_of_addCantorSeries`:
  the exponential measure bound $P(z_{r'} < z_r \wedge |z_r - z_{r'}| < y_n) < 2^{-k}$ and the
  resulting Kolmogorov zero-one contradiction.

## Source correspondence

- `main.tex` (`arXiv:2311.13699v1`), lines 61--97 (Theorem 1 and its
  Claim) and lines 215--243 (Theorem 2, Claim 1 and Subclaim 2).

## Formalization Notes

None. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_13699

open Filter Function MeasureTheory ProbabilityTheory Set FirstOrder FirstOrder.Arithmetic
open scoped ENNReal Topology

section AddCantorSeries

/-- Finite partial sum `base + ∑_{i < N, r i = true} y i` of an additive Cantor series. -/
def addPartialSum {M : Type*} [AddCommMonoid M] (base : M) (y : ℕ → M) (N : ℕ)
    (r : ℕ → Bool) : M :=
  base + ∑ i ∈ Finset.range N, if r i then y i else 0

theorem addPartialSum_def {M : Type*} [AddCommMonoid M] (base : M) (y : ℕ → M) (N : ℕ)
    (r : ℕ → Bool) :
    addPartialSum base y N r = base + ∑ i ∈ Finset.range N, if r i then y i else 0 := by rfl

@[simp, grind =]
theorem addPartialSum_zero {M : Type*} [AddCommMonoid M] (base : M) (y : ℕ → M)
    (r : ℕ → Bool) :
    addPartialSum base y 0 r = base := by
  simp [addPartialSum]

/-- One-step recursion for `addPartialSum`. -/
theorem addPartialSum_succ {M : Type*} [AddCommMonoid M] (base : M) (y : ℕ → M)
    (N : ℕ) (r : ℕ → Bool) :
    addPartialSum base y (N + 1) r =
      if r N then addPartialSum base y N r + y N else addPartialSum base y N r := by
  simp only [addPartialSum, Finset.sum_range_succ]
  cases hN : r N <;> simp [add_assoc]

/-- Filtered-Finset representation of `addPartialSum`. -/
theorem addPartialSum_eq_sum_filter {M : Type*} [AddCommMonoid M] (base : M) (y : ℕ → M)
    (N : ℕ) (r : ℕ → Bool) :
    addPartialSum base y N r =
      base + ∑ i ∈ (Finset.range N).filter (fun i ↦ r i = true), y i := by
  simp only [addPartialSum, Finset.sum_filter]

/-- Rapid metric convergence hypothesis for an additive Cantor series. -/
def addBoundHyp {M : Type*} [MetricSpace M] [AddCommMonoid M] (base : M) (y : ℕ → M) : Prop :=
  ∀ m ≥ 1, ∀ S T U : Finset ℕ, S ⊆ Finset.range m → T ⊆ Finset.range m →
    U ⊆ Finset.range m → T ≠ U →
    dist (base + ∑ i ∈ S, y i) (base + ∑ i ∈ S, y i + y m) <
      (5 : ℝ)⁻¹ ^ m * dist (base + ∑ i ∈ T, y i) (base + ∑ i ∈ U, y i)

theorem addBoundHyp_def {M : Type*} [MetricSpace M] [AddCommMonoid M] (base : M) (y : ℕ → M) :
    addBoundHyp base y =
      (∀ m ≥ 1, ∀ S T U : Finset ℕ, S ⊆ Finset.range m → T ⊆ Finset.range m →
        U ⊆ Finset.range m → T ≠ U →
        dist (base + ∑ i ∈ S, y i) (base + ∑ i ∈ S, y i + y m) <
          (5 : ℝ)⁻¹ ^ m * dist (base + ∑ i ∈ T, y i) (base + ∑ i ∈ U, y i)) := by rfl

@[simp, grind =]
theorem addBoundHyp_iff {M : Type*} [MetricSpace M] [AddCommMonoid M] {base : M} {y : ℕ → M} :
    addBoundHyp base y ↔
      ∀ m ≥ 1, ∀ S T U : Finset ℕ, S ⊆ Finset.range m → T ⊆ Finset.range m →
        U ⊆ Finset.range m → T ≠ U →
        dist (base + ∑ i ∈ S, y i) (base + ∑ i ∈ S, y i + y m) <
          (5 : ℝ)⁻¹ ^ m * dist (base + ∑ i ∈ T, y i) (base + ∑ i ∈ U, y i) := by rfl

/-- Limit `z_r = lim_N (base + ∑_{i < N, r i = true} y i)` of an additive Cantor series. -/
noncomputable def addSeriesLimit {M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    (base : M) (y : ℕ → M) (r : ℕ → Bool) : M :=
  limUnder Filter.atTop (fun N ↦ addPartialSum base y N r)

theorem addSeriesLimit_def {M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    (base : M) (y : ℕ → M) (r : ℕ → Bool) :
    addSeriesLimit base y r = limUnder Filter.atTop (fun N ↦ addPartialSum base y N r) := by rfl

/-- Positivity `0 < y n` for a super-quintupling sequence `5 * y n < y (n + 1)` with `0 < y 0`. -/
theorem pos_of_five_mul_lt {M : Type*} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M]
    {y : ℕ → M} (hy0 : 0 < y 0) (hy5 : ∀ n, (5 : M) * y n < y (n + 1)) (n : ℕ) : 0 < y n := by
  induction n with
  | zero => exact hy0
  | succ n ih => exact (mul_pos (by norm_num) ih).trans (hy5 n)

/-- Strict monotonicity of a super-quintupling sequence `5 * y n < y (n + 1)` with `0 < y 0`. -/
theorem strictMono_of_five_mul_lt {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] {y : ℕ → M} (hy0 : 0 < y 0)
    (hy5 : ∀ n, (5 : M) * y n < y (n + 1)) : StrictMono y := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hle : y n ≤ (5 : M) * y n := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right (by norm_num : (1 : M) ≤ 5)
      (pos_of_five_mul_lt hy0 hy5 n).le
  exact hle.trans_lt (hy5 n)

private lemma four_mul_sum_range_lt_of_add {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] {y : ℕ → M} (hy0 : 0 < y 0)
    (hy5 : ∀ n, (5 : M) * y n < y (n + 1)) (m : ℕ) :
    (4 : M) * ∑ i ∈ Finset.range m, y i < y m := by
  induction m with
  | zero => simpa using hy0
  | succ m ih =>
    calc (4 : M) * ∑ i ∈ Finset.range (m + 1), y i
        = (4 : M) * ∑ i ∈ Finset.range m, y i + (4 : M) * y m := by
          rw [Finset.sum_range_succ, mul_add]
      _ < y m + (4 : M) * y m := (add_lt_add_iff_right _).mpr ih
      _ = (5 : M) * y m := by ring
      _ < y (m + 1) := hy5 m

/-- For any `T ⊆ Finset.range m`, `4 * ∑ i ∈ T, y i < y m`. -/
theorem four_mul_sum_subset_lt_of_five_mul_lt {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] {y : ℕ → M} (hy0 : 0 < y 0)
    (hy5 : ∀ n, (5 : M) * y n < y (n + 1)) {T : Finset ℕ} {m : ℕ}
    (hT : T ⊆ Finset.range m) : (4 : M) * ∑ i ∈ T, y i < y m := by
  have hsum : ∑ i ∈ T, y i ≤ ∑ i ∈ Finset.range m, y i :=
    Finset.sum_le_sum_of_subset_of_nonneg hT fun i _ _ ↦ (pos_of_five_mul_lt hy0 hy5 i).le
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_lt
    (four_mul_sum_range_lt_of_add hy0 hy5 m)

/-- Distinct finite subsets `T ≠ U` have distinct sums `base + ∑_{T} y_i ≠ base + ∑_{U} y_i`
whenever `0 < y 0` and `5 * y n < y (n + 1)`. -/
theorem sum_ne_of_five_mul_lt {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] {y : ℕ → M} (hy0 : 0 < y 0)
    (hy5 : ∀ n, (5 : M) * y n < y (n + 1)) (base : M) {T U : Finset ℕ} (hTU : T ≠ U) :
    base + ∑ i ∈ T, y i ≠ base + ∑ i ∈ U, y i := by
  classical
  intro heq
  have hsum_eq : ∑ i ∈ T, y i = ∑ i ∈ U, y i := add_left_cancel heq
  have hsymm_ne : (symmDiff T U).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (symmDiff_eq_bot.not.mpr hTU)
  let m := (symmDiff T U).max' hsymm_ne
  have hm_mem : m ∈ symmDiff T U := Finset.max'_mem _ hsymm_ne
  suffices haux : ∀ A B : Finset ℕ, m ∈ A \ B →
      (∀ j ∈ A \ B, j ≤ m) → (∀ j ∈ B \ A, j ≤ m) → ∑ i ∈ A, y i = ∑ i ∈ B, y i → False by
    rw [Finset.mem_symmDiff] at hm_mem
    rcases hm_mem with hmTU | hmUT
    · exact haux T U (Finset.mem_sdiff.mpr hmTU)
        (fun j hj ↦ Finset.le_max' _ j (Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hj))))
        (fun j hj ↦ Finset.le_max' _ j (Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hj))))
        hsum_eq
    · exact haux U T (Finset.mem_sdiff.mpr hmUT)
        (fun j hj ↦ Finset.le_max' _ j (Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hj))))
        (fun j hj ↦ Finset.le_max' _ j (Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hj))))
        hsum_eq.symm
  intro A B hmAB _ hBA heqAB
  have hBA_lt : B \ A ⊆ Finset.range m := fun j hj ↦ Finset.mem_range.mpr <|
    lt_of_le_of_ne (hBA j hj) fun hjm ↦
      (Finset.mem_sdiff.mp hj).2 (hjm ▸ (Finset.mem_sdiff.mp hmAB).1)
  have hsumB_lt : ∑ i ∈ B \ A, y i < y m := by
    have h4 := four_mul_sum_subset_lt_of_five_mul_lt hy0 hy5 hBA_lt
    have h1 : ∑ i ∈ B \ A, y i ≤ (4 : M) * ∑ i ∈ B \ A, y i := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right (by norm_num : (1 : M) ≤ 4)
        (Finset.sum_nonneg fun i _ ↦ (pos_of_five_mul_lt hy0 hy5 i).le)
    exact h1.trans_lt h4
  have hym_le : y m ≤ ∑ i ∈ A \ B, y i :=
    Finset.single_le_sum (fun i _ ↦ (pos_of_five_mul_lt hy0 hy5 i).le) hmAB
  have hsplitA : ∑ i ∈ A, y i = ∑ i ∈ A ∩ B, y i + ∑ i ∈ A \ B, y i := by
    rw [← Finset.sum_union disjoint_inf_sdiff]
    congr 1; ext x; by_cases hx : x ∈ B <;> simp
  have hsplitB : ∑ i ∈ B, y i = ∑ i ∈ A ∩ B, y i + ∑ i ∈ B \ A, y i := by
    rw [Finset.inter_comm, ← Finset.sum_union disjoint_inf_sdiff]
    congr 1; ext x; by_cases hx : x ∈ A <;> simp
  rw [hsplitA, hsplitB] at heqAB
  exact (hsumB_lt.trans_le hym_le).ne' (add_left_cancel heqAB)

/-- Partial sums of an additive Cantor series form a Cauchy sequence. -/
theorem cauchySeq_addPartialSum {M : Type*} [MetricSpace M] [AddCommMonoid M] {base : M}
    {y : ℕ → M} (hbound : addBoundHyp base y) (r : ℕ → Bool) :
    CauchySeq (fun N ↦ addPartialSum base y N r) := by
  let δ₀ : ℝ := dist base (base + y 0)
  refine cauchySeq_of_le_geometric (5 : ℝ)⁻¹ δ₀ (by norm_num) fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    simp only [_root_.pow_zero, mul_one, addPartialSum, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, add_zero]
    cases r 0
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, dist_self]
      exact dist_nonneg
    · simp only [↓reduceIte]
      exact le_rfl
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    rw [addPartialSum_succ]
    cases hrn : r n
    · simp only [Bool.false_eq_true, ↓reduceIte, dist_self]
      exact mul_nonneg dist_nonneg (pow_nonneg (by norm_num) _)
    · simp only [↓reduceIte, addPartialSum_eq_sum_filter]
      have hlt := hbound n hn1 ((Finset.range n).filter (fun i ↦ r i = true)) ∅ {0}
        (Finset.filter_subset _ _) (Finset.empty_subset _)
        (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hn1)) (by simp)
      simp only [Finset.sum_empty, add_zero, Finset.sum_singleton] at hlt
      exact hlt.le.trans_eq (mul_comm _ _)

/-- Partial sums of an additive Cantor series converge to `addSeriesLimit`. -/
theorem tendsto_addPartialSum {M : Type*} [MetricSpace M] [CompleteSpace M] [AddCommMonoid M]
    {base : M} {y : ℕ → M} (hbound : addBoundHyp base y) (r : ℕ → Bool) :
    Filter.Tendsto (fun N ↦ addPartialSum base y N r) Filter.atTop
      (𝓝 (addSeriesLimit base y r)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_addPartialSum hbound r))

/-- `r ↦ addSeriesLimit base y r` is Borel measurable on `ℕ → Bool`. -/
theorem measurable_addSeriesLimit {M : Type*} [MetricSpace M] [CompleteSpace M] [AddCommMonoid M]
    [ContinuousAdd M] [MeasurableSpace M] [BorelSpace M] {base : M} {y : ℕ → M}
    (hbound : addBoundHyp base y) :
    Measurable (addSeriesLimit base y) := by
  have hcont : ∀ N : ℕ, Continuous (fun r : ℕ → Bool ↦ addPartialSum base y N r) := by
    intro N
    induction N with
    | zero =>
      simp only [addPartialSum, Finset.range_zero, Finset.sum_empty, add_zero]
      exact continuous_const
    | succ N ih =>
      have hstep : (fun r : ℕ → Bool ↦ addPartialSum base y (N + 1) r) =
          fun r ↦ addPartialSum base y N r + if r N then y N else 0 :=
        funext fun r ↦ by simp [addPartialSum, Finset.sum_range_succ, add_assoc]
      rw [hstep]
      exact ih.add ((continuous_of_discreteTopology
        (f := fun b : Bool ↦ if b then y N else 0)).comp (continuous_apply N))
  exact measurable_of_tendsto_metrizable (fun N ↦ (hcont N).measurable)
    (tendsto_pi_nhds.mpr fun r ↦ tendsto_addPartialSum hbound r)

/-- The additive Cantor series map `r ↦ addSeriesLimit base y r` is injective. -/
theorem injective_addSeriesLimit {M : Type*} [MetricSpace M] [CompleteSpace M] [CommSemiring M]
    [LinearOrder M] [IsStrictOrderedRing M] {base : M} {y : ℕ → M} (hy0 : 0 < y 0)
    (hy5 : ∀ n, (5 : M) * y n < y (n + 1)) (hbound : addBoundHyp base y) :
    Function.Injective (addSeriesLimit base y) := by
  intro r₁ r₂ hreq
  by_contra hne
  obtain ⟨m₀, hm₀, hagree⟩ := first_diff_of_ne hne
  let T := (Finset.range (m₀ + 1)).filter (fun i ↦ r₁ i = true)
  let U := (Finset.range (m₀ + 1)).filter (fun i ↦ r₂ i = true)
  have hTU : T ≠ U := filter_diff_ne hm₀
  have hPne : addPartialSum base y (m₀ + 1) r₁ ≠ addPartialSum base y (m₀ + 1) r₂ := by
    have hpre : addPartialSum base y m₀ r₁ = addPartialSum base y m₀ r₂ := by
      simp only [addPartialSum]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hagree i (Finset.mem_range.mp hi)]
    rw [addPartialSum_succ, addPartialSum_succ, hpre]
    have hym₀ : 0 < y m₀ := pos_of_five_mul_lt hy0 hy5 m₀
    cases h1 : r₁ m₀ <;> cases h2 : r₂ m₀
    · exact (hm₀ (h1.trans h2.symm)).elim
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact (lt_add_of_pos_right _ hym₀).ne
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact (lt_add_of_pos_right _ hym₀).ne'
    · exact (hm₀ (h1.trans h2.symm)).elim
  let δ := dist (addPartialSum base y (m₀ + 1) r₁) (addPartialSum base y (m₀ + 1) r₂)
  have hδ : 0 < δ := dist_pos.mpr hPne
  have hstep : ∀ (r : ℕ → Bool) (m : ℕ), m ≥ m₀ + 1 →
      dist (addPartialSum base y m r) (addPartialSum base y (m + 1) r) ≤ (5 : ℝ)⁻¹ ^ m * δ := by
    intro r m hm
    rw [addPartialSum_succ]
    cases hrm : r m
    · simp only [Bool.false_eq_true, ↓reduceIte, dist_self]
      exact mul_nonneg (pow_nonneg (by norm_num) _) hδ.le
    · simp only [↓reduceIte, addPartialSum_eq_sum_filter]
      have hlt := hbound m (by omega) ((Finset.range m).filter (fun i ↦ r i = true)) T U
        (Finset.filter_subset _ _) ((Finset.filter_subset _ _).trans (Finset.range_mono hm))
        ((Finset.filter_subset _ _).trans (Finset.range_mono hm)) hTU
      simpa only [δ, addPartialSum_eq_sum_filter] using hlt.le
  have h1 := dist_tail_le_quarter_of_geom (tendsto_addPartialSum hbound r₁) (hstep r₁)
  have h2 := dist_tail_le_quarter_of_geom (tendsto_addPartialSum hbound r₂) (hstep r₂)
  have htri : δ ≤ δ / 4 + dist (addSeriesLimit base y r₁) (addSeriesLimit base y r₂) + δ / 4 := by
    have ht := dist_triangle (addPartialSum base y (m₀ + 1) r₁) (addSeriesLimit base y r₁)
      (addPartialSum base y (m₀ + 1) r₂)
    have ht2 := dist_triangle (addSeriesLimit base y r₁) (addSeriesLimit base y r₂)
      (addPartialSum base y (m₀ + 1) r₂)
    rw [dist_comm (addSeriesLimit base y r₂)] at ht2
    linarith
  rw [hreq, dist_self, add_zero] at htri
  linarith

/-- Adding a finite disjoint set of indices `B` adds `∑ i ∈ B, y i` to `addSeriesLimit`. -/
theorem addSeriesLimit_union_finset {M : Type*} [MetricSpace M] [CompleteSpace M] [AddCommMonoid M]
    [ContinuousAdd M] {base : M} {y : ℕ → M} (hbound : addBoundHyp base y)
    {B : Finset ℕ} {r : ℕ → Bool} (hB : ∀ i ∈ B, r i = false) :
    addSeriesLimit base y (fun i ↦ if i ∈ B then true else r i) =
      addSeriesLimit base y r + ∑ i ∈ B, y i := by
  let rB : ℕ → Bool := fun i ↦ if i ∈ B then true else r i
  let N₀ := B.sup id + 1
  have hsub : ∀ N ≥ N₀, B ⊆ Finset.range N := fun N hN i hi ↦
    Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hi) (by omega))
  have hpartial : ∀ N ≥ N₀,
      addPartialSum base y N rB = addPartialSum base y N r + ∑ i ∈ B, y i := fun N hN ↦ by
    simp only [addPartialSum, add_assoc]
    congr 1
    have hsplit : ∑ i ∈ Finset.range N, (if rB i then y i else 0) =
        ∑ i ∈ Finset.range N, ((if r i then y i else 0) + if i ∈ B then y i else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ B <;> simp [rB, hi, hB]
    rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub N hN)]
  exact tendsto_nhds_unique (tendsto_addPartialSum hbound rB)
    (((tendsto_addPartialSum hbound r).add tendsto_const_nhds).congr'
      (Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ (hpartial N hN).symm⟩))

/-- Symmetry identity $P(z_{r'} < z_r) = 1/2$ for an additive Cantor series. -/
theorem fairCoinMeasure_addSeriesLimit_lt_eq_half {M : Type*} [MetricSpace M] [CompleteSpace M]
    [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] [ContinuousAdd M]
    [MeasurableSpace M] [BorelSpace M] {base : M} {y : ℕ → M}
    (hy0 : 0 < y 0) (hy5 : ∀ n, (5 : M) * y n < y (n + 1)) (hbound : addBoundHyp base y)
    (hlt_meas : MeasurableSet {p : M × M | p.1 < p.2}) :
    fairCoinMeasure {r | addSeriesLimit base y (bitFlip r) < addSeriesLimit base y r} =
      (2 : ℝ≥0∞)⁻¹ := by
  let z := addSeriesLimit base y
  have hz_meas : Measurable z := measurable_addSeriesLimit hbound
  have hzinj : Function.Injective z := injective_addSeriesLimit hy0 hy5 hbound
  let A : Set (ℕ → Bool) := {r | z (bitFlip r) < z r}
  have hAm : MeasurableSet A :=
    ((hz_meas.comp bitFlip.continuous.measurable).prodMk hz_meas) hlt_meas
  have hA_compl : Aᶜ = bitFlip ⁻¹' A := by
    ext r
    simp only [A, mem_compl_iff, mem_ofPred_eq, not_lt, mem_preimage, bitFlip_bitFlip]
    exact ⟨fun hle ↦ lt_of_le_of_ne hle fun heq ↦ bitFlip_ne_self r (hzinj heq.symm), le_of_lt⟩
  exact fairCoinMeasure_eq_half_of_compl_eq_preimage hAm hA_compl

/-- Subclaim for the additive Cantor series: for all `n` and `k`, the event
`z_{r'} < z_r ∧ |z_r - z_{r'}| < y_n` has `fairCoinMeasure < 2⁻¹ ^ k`. -/
theorem fairCoinMeasure_add_claim {M : Type*} [MetricSpace M] [CompleteSpace M] [CommSemiring M]
    [LinearOrder M] [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] [ContinuousAdd M]
    [MeasurableSpace M] [BorelSpace M] {base : M} {y : ℕ → M}
    (hy0 : 0 < y 0) (hy5 : ∀ n, (5 : M) * y n < y (n + 1)) (hbound : addBoundHyp base y)
    (hlt_meas : MeasurableSet {p : M × M | p.1 < p.2}) (n k : ℕ) :
    fairCoinMeasure {r | addSeriesLimit base y (bitFlip r) < addSeriesLimit base y r ∧
      arithAbsDiff (addSeriesLimit base y r) (addSeriesLimit base y (bitFlip r)) < y n} <
      (2 : ℝ≥0∞)⁻¹ ^ k := by
  let z := addSeriesLimit base y
  let d : (ℕ → Bool) → M := fun r ↦ arithAbsDiff (z r) (z (bitFlip r))
  let E : Set (ℕ → Bool) := {r | z (bitFlip r) < z r ∧ d r < y n}
  have hz_meas : Measurable z := measurable_addSeriesLimit hbound
  have hE_eq : E = {r | z (bitFlip r) < z r ∧ z r < z (bitFlip r) + y n} := by
    ext r; simp only [E, mem_ofPred_eq, d]
    exact and_congr_right fun hlt ↦ arithAbsDiff_lt_iff_of_lt hlt
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    have h1 : MeasurableSet {r | z (bitFlip r) < z r} :=
      ((hz_meas.comp bitFlip.continuous.measurable).prodMk hz_meas) hlt_meas
    have h2 : MeasurableSet {r | z r < z (bitFlip r) + y n} :=
      (hz_meas.prodMk (((continuous_id.add continuous_const).measurable).comp
        (hz_meas.comp bitFlip.continuous.measurable))) hlt_meas
    exact h1.inter h2
  let s : Finset ℕ := Finset.Icc (n + 1) (n + k + 1)
  refine fairCoinMeasure_lt_pow_inv_of_Icc hE_meas n k fun r₁ hr₁ r₂ hr₂ hdom ↦ ?_
  by_contra hne
  have hagree : ∀ i, i ∉ s → r₁ i = r₂ i := fun i hi ↦ by
    simpa using congrArg (fun f ↦ f ⟨i, hi⟩) hdom
  suffices hcontra : ∀ u₁ u₂ : ℕ → Bool, u₁ ∈ E → u₂ ∈ E → u₁ ≠ u₂ →
      (∀ i, i ∉ s → u₁ i = u₂ i) → d u₂ ≤ d u₁ → False by
    rcases le_total (d r₂) (d r₁) with h21 | h12
    · exact hcontra r₁ r₂ hr₁ hr₂ hne hagree h21
    · exact hcontra r₂ r₁ hr₂ hr₁ (Ne.symm hne) (fun i hi ↦ (hagree i hi).symm) h12
  intro u₁ u₂ hu₁ hu₂ hune huagree hdle
  obtain ⟨hr1_eq, hr2_eq, hroc1, hroc2, hra1, hra2, hbu1, hbu2, hdisj, hne_empty⟩ :=
    injOn_compl_decomp s huagree
  let D₁ := s.filter fun i ↦ u₁ i = true ∧ u₂ i = false
  let D₂ := s.filter fun i ↦ u₂ i = true ∧ u₁ i = false
  let rAnd : ℕ → Bool := fun i ↦ u₁ i && u₂ i
  let S₁ : M := ∑ i ∈ D₁, y i
  let S₂ : M := ∑ i ∈ D₂, y i
  have hz1 : z u₁ = z rAnd + S₁ := by
    conv_lhs => rw [hr1_eq]
    exact addSeriesLimit_union_finset hbound hra1
  have hz2 : z u₂ = z rAnd + S₂ := by
    conv_lhs => rw [hr2_eq]
    exact addSeriesLimit_union_finset hbound hra2
  have hzc1 : z (bitFlip rAnd) = z (bitFlip u₁) + S₁ := by
    rw [hroc1]; exact addSeriesLimit_union_finset hbound hbu1
  have hzc2 : z (bitFlip rAnd) = z (bitFlip u₂) + S₂ := by
    rw [hroc2]; exact addSeriesLimit_union_finset hbound hbu2
  have hrel1 : z (bitFlip rAnd) + d u₁ = z rAnd + 2 * S₁ := by
    calc z (bitFlip rAnd) + d u₁
        = z (bitFlip u₁) + S₁ + d u₁ := by rw [hzc1]
      _ = (z (bitFlip u₁) + d u₁) + S₁ := by ring
      _ = z rAnd + S₁ + S₁ := by rw [arithAbsDiff_eq_of_ge hu₁.1.le, hz1]
      _ = z rAnd + 2 * S₁ := by ring
  have hrel2 : z (bitFlip rAnd) + d u₂ = z rAnd + 2 * S₂ := by
    calc z (bitFlip rAnd) + d u₂
        = z (bitFlip u₂) + S₂ + d u₂ := by rw [hzc2]
      _ = (z (bitFlip u₂) + d u₂) + S₂ := by ring
      _ = z rAnd + S₂ + S₂ := by rw [arithAbsDiff_eq_of_ge hu₂.1.le, hz2]
      _ = z rAnd + 2 * S₂ := by ring
  have hS_le : S₂ ≤ S₁ := by
    have h2S : 2 * S₂ ≤ 2 * S₁ :=
      le_of_add_le_add_left (by rw [← hrel2, ← hrel1]; exact (add_le_add_iff_left _).mpr hdle)
    by_contra hlt
    exact not_lt_of_ge h2S (mul_lt_mul_of_pos_left (lt_of_not_ge hlt) (by norm_num))
  have hD_rel : d u₁ + 2 * S₂ = d u₂ + 2 * S₁ := add_left_cancel <| by
    calc z (bitFlip rAnd) + (d u₁ + 2 * S₂)
        = (z (bitFlip rAnd) + d u₁) + 2 * S₂ := by ring
      _ = z rAnd + 2 * S₁ + 2 * S₂ := by rw [hrel1]
      _ = (z rAnd + 2 * S₂) + 2 * S₁ := by ring
      _ = (z (bitFlip rAnd) + d u₂) + 2 * S₁ := by rw [← hrel2]
      _ = z (bitFlip rAnd) + (d u₂ + 2 * S₁) := by ring
  have hD1_ne : D₁.Nonempty := by
    by_contra hD1e
    rw [Finset.not_nonempty_iff_eq_empty] at hD1e
    obtain ⟨j, hj⟩ := hne_empty hune hD1e
    have hS2_pos : 0 < S₂ := (pos_of_five_mul_lt hy0 hy5 j).trans_le
      (Finset.single_le_sum (fun i _ ↦ (pos_of_five_mul_lt hy0 hy5 i).le) hj)
    have hS1_0 : S₁ = 0 := by simp [S₁, hD1e]
    rw [hS1_0] at hS_le
    exact not_lt_of_ge hS_le hS2_pos
  let m₁ := D₁.max' hD1_ne
  have hm₁_mem : m₁ ∈ D₁ := Finset.max'_mem D₁ hD1_ne
  have hD2_sub : D₂ ⊆ Finset.range m₁ := fun j hj ↦ Finset.mem_range.mpr <| by
    by_contra hjge
    have hjne : j ≠ m₁ := fun heq ↦ Finset.disjoint_left.mp hdisj hm₁_mem (heq ▸ hj)
    have hm₁_lt_j : m₁ < j := lt_of_le_of_ne (Nat.le_of_not_lt hjge) hjne.symm
    have h4S1 : (4 : M) * S₁ < y j := four_mul_sum_subset_lt_of_five_mul_lt hy0 hy5
      fun i hi ↦ Finset.mem_range.mpr ((D₁.le_max' i hi).trans_lt hm₁_lt_j)
    have hS1_le_4S1 : S₁ ≤ (4 : M) * S₁ := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right (by norm_num : (1 : M) ≤ 4)
        (Finset.sum_nonneg fun i _ ↦ (pos_of_five_mul_lt hy0 hy5 i).le)
    have hS1_lt : S₁ < y j := hS1_le_4S1.trans_lt h4S1
    have hyj_le : y j ≤ S₂ := Finset.single_le_sum (fun i _ ↦ (pos_of_five_mul_lt hy0 hy5 i).le) hj
    exact not_lt_of_ge hS_le (hS1_lt.trans_le hyj_le)
  have h2S2 : (2 : M) * S₂ < y m₁ := (mul_le_mul_of_nonneg_right (by norm_num : (2 : M) ≤ 4)
    (Finset.sum_nonneg fun i _ ↦ (pos_of_five_mul_lt hy0 hy5 i).le)).trans_lt
      (four_mul_sum_subset_lt_of_five_mul_lt hy0 hy5 hD2_sub)
  have hym₁_le : y m₁ ≤ S₁ :=
    Finset.single_le_sum (fun i _ ↦ (pos_of_five_mul_lt hy0 hy5 i).le) hm₁_mem
  have hlt_add : y m₁ + y m₁ < d u₁ + y m₁ := by
    calc y m₁ + y m₁ = 2 * y m₁ := by ring
      _ ≤ 2 * S₁ := mul_le_mul_of_nonneg_left hym₁_le (by norm_num)
      _ ≤ d u₂ + 2 * S₁ := le_add_self
      _ = d u₁ + 2 * S₂ := hD_rel.symm
      _ < d u₁ + y m₁ := (add_lt_add_iff_left _).mpr h2S2
  have hym₁_lt_d : y m₁ < d u₁ := lt_of_add_lt_add_right hlt_add
  have hn_lt_m₁ : n < m₁ := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁_mem).1).1
    omega
  exact not_lt_of_gt ((strictMono_of_five_mul_lt hy0 hy5 hn_lt_m₁).trans hym₁_lt_d) hu₁.2

/-- No metric semiring can support an additive Cantor series satisfying `hy0`, `hy5`, `hbound`,
and Borel `<` (`hlt_meas`). -/
theorem false_of_addCantorSeries {M : Type*} [MetricSpace M] [CompleteSpace M] [CommSemiring M]
    [LinearOrder M] [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] [ContinuousAdd M]
    [MeasurableSpace M] [BorelSpace M] {base : M} {y : ℕ → M}
    (hy0 : 0 < y 0) (hy5 : ∀ n, (5 : M) * y n < y (n + 1)) (hbound : addBoundHyp base y)
    (hlt_meas : MeasurableSet {p : M × M | p.1 < p.2}) : False := by
  let z := addSeriesLimit base y
  let d : (ℕ → Bool) → M := fun r ↦ arithAbsDiff (z r) (z (bitFlip r))
  have hz_meas : Measurable z := measurable_addSeriesLimit hbound
  have hzinj : Function.Injective z := injective_addSeriesLimit hy0 hy5 hbound
  let A : Set (ℕ → Bool) := {r | z (bitFlip r) < z r}
  have hAm : MeasurableSet A :=
    ((hz_meas.comp bitFlip.continuous.measurable).prodMk hz_meas) hlt_meas
  have hA_compl : Aᶜ = bitFlip ⁻¹' A := by
    ext r
    simp only [A, mem_compl_iff, mem_ofPred_eq, not_lt, mem_preimage, bitFlip_bitFlip]
    exact ⟨fun hle ↦ lt_of_le_of_ne hle fun heq ↦ bitFlip_ne_self r (hzinj heq.symm), le_of_lt⟩
  let T : Set (ℕ → Bool) := {r | ∀ n : ℕ, z (bitFlip r) + y n < z r}
  have hTm : MeasurableSet T := by
    have hTeq : T = ⋂ n : ℕ, {r | z (bitFlip r) + y n < z r} := by ext r; simp [T]
    rw [hTeq]
    exact MeasurableSet.iInter fun n ↦
      ((((continuous_id.add continuous_const).measurable).comp
        (hz_meas.comp bitFlip.continuous.measurable)).prodMk hz_meas) hlt_meas
  have hTA : T ⊆ A := fun r hr ↦ le_self_add.trans_lt (hr 0)
  let E : ℕ → Set (ℕ → Bool) := fun n ↦ {r | z (bitFlip r) < z r ∧ d r < y n}
  have hdiff_sub : A \ T ⊆ ⋃ n : ℕ, E n := by
    rintro r ⟨hrA, hrT⟩
    simp only [T, mem_ofPred_eq, not_forall, not_lt] at hrT
    obtain ⟨n, hn⟩ := hrT
    rw [← arithAbsDiff_eq_of_ge hrA.le] at hn
    exact mem_iUnion.mpr ⟨n + 1, hrA,
      (le_of_add_le_add_left hn).trans_lt (strictMono_of_five_mul_lt hy0 hy5 (Nat.lt_succ_self n))⟩
  have hT_half := fairCoinMeasure_eq_half_of_sub_iUnion_null hAm hA_compl hTA hdiff_sub
    (fairCoinMeasure_add_claim hy0 hy5 hbound hlt_meas)
  have htail : ∀ N : ℕ, T = tailReset N ⁻¹' T := fun N ↦ by
    ext r
    let r₀ := tailReset N r
    obtain ⟨hr_eq, hflip_eq, hr0_B, hflip_B⟩ := tailReset_decomp N r
    let B := (Finset.range N).filter fun i ↦ r i = true
    let SB : M := ∑ i ∈ B, y i
    have hzr : z r = z r₀ + SB := by
      conv_lhs => rw [hr_eq]
      exact addSeriesLimit_union_finset hbound hr0_B
    have hzc : z (bitFlip r₀) = z (bitFlip r) + SB := by
      rw [hflip_eq]; exact addSeriesLimit_union_finset hbound hflip_B
    simp only [mem_preimage, T, mem_ofPred_eq]
    change (∀ n, z (bitFlip r) + y n < z r) ↔ (∀ n, z (bitFlip r₀) + y n < z r₀)
    constructor
    · intro hr n
      let m := max n N + 1
      have h4SB : (4 : M) * SB < y m := four_mul_sum_subset_lt_of_five_mul_lt hy0 hy5
        ((Finset.filter_subset _ _).trans (Finset.range_mono (by omega)))
      have h2SB : (2 : M) * SB < y m := (mul_le_mul_of_nonneg_right (by norm_num : (2 : M) ≤ 4)
        (Finset.sum_nonneg fun i _ ↦ (pos_of_five_mul_lt hy0 hy5 i).le)).trans_lt h4SB
      have hynm : y n < y m := strictMono_of_five_mul_lt hy0 hy5 (by omega)
      have h2ym : y m + y m ≤ (5 : M) * y m := by
        calc y m + y m = (2 : M) * y m := by ring
          _ ≤ (5 : M) * y m :=
            mul_le_mul_of_nonneg_right (by norm_num) (pos_of_five_mul_lt hy0 hy5 m).le
      have hbound_y : 2 * SB + y n < y (m + 1) :=
        (add_lt_add h2SB hynm).trans (h2ym.trans_lt (hy5 m))
      exact lt_of_add_lt_add_right <| calc
        (z (bitFlip r₀) + y n) + SB = z (bitFlip r) + (2 * SB + y n) := by rw [hzc]; ring
        _ < z (bitFlip r) + y (m + 1) := (add_lt_add_iff_left _).mpr hbound_y
        _ < z r := hr (m + 1)
        _ = z r₀ + SB := hzr
    · intro hr0 n
      let m := max n N + 1
      calc z (bitFlip r) + y n
          < z (bitFlip r) + y (m + 1) :=
            (add_lt_add_iff_left _).mpr (strictMono_of_five_mul_lt hy0 hy5 (by omega))
        _ ≤ z (bitFlip r) + SB + y (m + 1) := by
            rw [add_assoc (z (bitFlip r)) SB (y (m + 1))]
            exact (add_le_add_iff_left (z (bitFlip r))).mpr
              (le_add_self : y (m + 1) ≤ SB + y (m + 1))
        _ = z (bitFlip r₀) + y (m + 1) := by rw [hzc]
        _ < z r₀ := hr0 (m + 1)
        _ ≤ z r₀ + SB := le_self_add
        _ = z r := hzr.symm
  exact not_tailInvariant_half hTm hT_half htail

end AddCantorSeries

end Papers.arxiv_2311_13699
