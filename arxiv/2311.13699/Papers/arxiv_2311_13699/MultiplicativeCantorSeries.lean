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
# Multiplicative Cantor Series Engine

This module formalizes the multiplicative Cantor-series engine used in Claim 2 of Theorem 2 of
Elliot Glazer's *A Topological Tennenbaum Theorem* (`arXiv:2311.13699v1`), working in models of
$\mathsf{Q} + \mathrm{IOpen}$ via Euclidean floor division (`arithFloorDiv`) without rational
division.

## Main declarations

- `Papers.arxiv_2311_13699.mulPartialSum`, `Papers.arxiv_2311_13699.mulBoundHyp`,
  `Papers.arxiv_2311_13699.mulSeriesLimit`:
  finite partial products `base * ∏_{i < N, r i = true} y i`, rapid metric convergence hypothesis,
  and Cantor-product limit `z_r`.
- `Papers.arxiv_2311_13699.prod_ne_of_pow_five_lt`:
  distinct finite index sets yield distinct subset products whenever `0 < base`, `1 < y 0`, and
  `y n ^ 5 < y (n + 1)`.
- `Papers.arxiv_2311_13699.cauchySeq_mulPartialSum`,
  `Papers.arxiv_2311_13699.tendsto_mulPartialSum`,
  `Papers.arxiv_2311_13699.measurable_mulSeriesLimit`,
  `Papers.arxiv_2311_13699.injective_mulSeriesLimit`,
  `Papers.arxiv_2311_13699.mulSeriesLimit_union_finset`,
  `Papers.arxiv_2311_13699.pos_mulSeriesLimit`:
  Cauchy convergence, Borel measurability, injectivity, finite-union multiplicativity, and strict
  positivity of `z_r`.
- `Papers.arxiv_2311_13699.fairCoinMeasure_mul_claim`,
  `Papers.arxiv_2311_13699.false_of_mulCantorSeries`:
  the exponential measure bound $P(z_{r'} < z_r \wedge \lfloor z_r / z_{r'} \rfloor < y_n) < 2^{-k}$
  and the resulting Kolmogorov zero-one contradiction.

## Source correspondence

- `main.tex` (`arXiv:2311.13699v1`), lines 288--326 (Theorem 2,
  Claim 2 and Subclaim 2).

## Formalization Notes

None. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_13699

open Filter Function MeasureTheory ProbabilityTheory Set FirstOrder FirstOrder.Arithmetic
open scoped ENNReal Topology

section MulCantorSeries

/-- Finite partial product `base * ∏_{i < N, r i = true} y i` of a multiplicative Cantor
series. -/
def mulPartialSum {M : Type*} [CommMonoid M] (base : M) (y : ℕ → M) (N : ℕ)
    (r : ℕ → Bool) : M :=
  base * ∏ i ∈ Finset.range N, if r i then y i else 1

theorem mulPartialSum_def {M : Type*} [CommMonoid M] (base : M) (y : ℕ → M) (N : ℕ)
    (r : ℕ → Bool) :
    mulPartialSum base y N r = base * ∏ i ∈ Finset.range N, if r i then y i else 1 := by rfl

@[simp, grind =]
theorem mulPartialSum_zero {M : Type*} [CommMonoid M] (base : M) (y : ℕ → M)
    (r : ℕ → Bool) :
    mulPartialSum base y 0 r = base := by
  simp [mulPartialSum]

/-- One-step recursion for `mulPartialSum`. -/
theorem mulPartialSum_succ {M : Type*} [CommMonoid M] (base : M) (y : ℕ → M)
    (N : ℕ) (r : ℕ → Bool) :
    mulPartialSum base y (N + 1) r =
      if r N then mulPartialSum base y N r * y N else mulPartialSum base y N r := by
  simp only [mulPartialSum, Finset.prod_range_succ]
  cases hN : r N <;> simp [mul_assoc]

/-- Filtered-Finset representation of `mulPartialSum`. -/
theorem mulPartialSum_eq_prod_filter {M : Type*} [CommMonoid M] (base : M) (y : ℕ → M)
    (N : ℕ) (r : ℕ → Bool) :
    mulPartialSum base y N r =
      base * ∏ i ∈ (Finset.range N).filter (fun i ↦ r i = true), y i := by
  simp only [mulPartialSum, Finset.prod_filter]

/-- Rapid metric convergence hypothesis for a multiplicative Cantor series. -/
def mulBoundHyp {M : Type*} [MetricSpace M] [CommMonoid M] (base : M) (y : ℕ → M) : Prop :=
  ∀ m ≥ 1, ∀ S T U : Finset ℕ, S ⊆ Finset.range m → T ⊆ Finset.range m →
    U ⊆ Finset.range m → T ≠ U →
    dist (base * ∏ i ∈ S, y i) ((base * ∏ i ∈ S, y i) * y m) <
      (5 : ℝ)⁻¹ ^ m * dist (base * ∏ i ∈ T, y i) (base * ∏ i ∈ U, y i)

theorem mulBoundHyp_def {M : Type*} [MetricSpace M] [CommMonoid M] (base : M) (y : ℕ → M) :
    mulBoundHyp base y =
      (∀ m ≥ 1, ∀ S T U : Finset ℕ, S ⊆ Finset.range m → T ⊆ Finset.range m →
        U ⊆ Finset.range m → T ≠ U →
        dist (base * ∏ i ∈ S, y i) ((base * ∏ i ∈ S, y i) * y m) <
          (5 : ℝ)⁻¹ ^ m * dist (base * ∏ i ∈ T, y i) (base * ∏ i ∈ U, y i)) := by rfl

@[simp, grind =]
theorem mulBoundHyp_iff {M : Type*} [MetricSpace M] [CommMonoid M] {base : M} {y : ℕ → M} :
    mulBoundHyp base y ↔
      ∀ m ≥ 1, ∀ S T U : Finset ℕ, S ⊆ Finset.range m → T ⊆ Finset.range m →
        U ⊆ Finset.range m → T ≠ U →
        dist (base * ∏ i ∈ S, y i) ((base * ∏ i ∈ S, y i) * y m) <
          (5 : ℝ)⁻¹ ^ m * dist (base * ∏ i ∈ T, y i) (base * ∏ i ∈ U, y i) := by rfl

/-- Limit `z_r = lim_N (base * ∏_{i < N, r i = true} y i)` of a multiplicative Cantor series. -/
noncomputable def mulSeriesLimit {M : Type*} [TopologicalSpace M] [CommMonoid M]
    (base : M) (y : ℕ → M) (r : ℕ → Bool) : M :=
  limUnder Filter.atTop (fun N ↦ mulPartialSum base y N r)

theorem mulSeriesLimit_def {M : Type*} [TopologicalSpace M] [CommMonoid M]
    (base : M) (y : ℕ → M) (r : ℕ → Bool) :
    mulSeriesLimit base y r = limUnder Filter.atTop (fun N ↦ mulPartialSum base y N r) := by rfl

/-- Bound `1 < y n` for a sequence satisfying `1 < y 0` and `y n ^ 5 < y (n + 1)`. -/
theorem one_lt_of_pow_five_lt {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] {y : ℕ → M} (hy0 : 1 < y 0)
    (hy5 : ∀ n, y n ^ 5 < y (n + 1)) (n : ℕ) : 1 < y n := by
  induction n with
  | zero => exact hy0
  | succ n ih => exact (one_lt_pow₀ ih (by norm_num)).trans (hy5 n)

private lemma two_le_y_of_mul {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] [SuccAddOrder M] {y : ℕ → M} (hy0 : 1 < y 0)
    (hy5 : ∀ n, y n ^ 5 < y (n + 1)) (n : ℕ) : (2 : M) ≤ y n := by
  simpa only [one_add_one_eq_two] using Order.add_one_le_iff.mpr (one_lt_of_pow_five_lt hy0 hy5 n)

/-- Strict monotonicity of a sequence satisfying `1 < y 0` and `y n ^ 5 < y (n + 1)`. -/
theorem strictMono_of_pow_five_lt {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] {y : ℕ → M} (hy0 : 1 < y 0)
    (hy5 : ∀ n, y n ^ 5 < y (n + 1)) : StrictMono y := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  exact (le_self_pow₀ (one_lt_of_pow_five_lt hy0 hy5 n).le (by norm_num)).trans_lt (hy5 n)

private lemma prod_range_pow_four_lt_of_mul {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] {y : ℕ → M} (hy0 : 1 < y 0)
    (hy5 : ∀ n, y n ^ 5 < y (n + 1)) (m : ℕ) :
    (∏ i ∈ Finset.range m, y i) ^ 4 < y m := by
  induction m with
  | zero => simpa using hy0
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_pow]
    have hlt := mul_lt_mul_of_pos_right ih
      (pow_pos (zero_lt_one.trans (one_lt_of_pow_five_lt hy0 hy5 m)) 4)
    exact hlt.trans ((by ring : y m * y m ^ 4 = y m ^ 5) ▸ hy5 m)

/-- For any `T ⊆ Finset.range m`, `(∏ i ∈ T, y i) ^ 4 < y m`. -/
theorem prod_subset_pow_four_lt_of_pow_five_lt {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] {y : ℕ → M} (hy0 : 1 < y 0)
    (hy5 : ∀ n, y n ^ 5 < y (n + 1)) {T : Finset ℕ} {m : ℕ}
    (hT : T ⊆ Finset.range m) : (∏ i ∈ T, y i) ^ 4 < y m := by
  have hprod : ∏ i ∈ T, y i ≤ ∏ i ∈ Finset.range m, y i :=
    Finset.prod_le_prod_of_subset_of_one_le hT fun i _ _ ↦ (one_lt_of_pow_five_lt hy0 hy5 i).le
  have hnn : 0 ≤ ∏ i ∈ T, y i :=
    Finset.prod_nonneg fun i _ ↦ (zero_lt_one.trans (one_lt_of_pow_five_lt hy0 hy5 i)).le
  exact (pow_le_pow_left₀ hnn hprod 4).trans_lt (prod_range_pow_four_lt_of_mul hy0 hy5 m)

/-- Distinct finite subsets `T ≠ U` have distinct products `base * ∏_{T} y_i ≠ base * ∏_{U} y_i`
whenever `0 < base`, `1 < y 0`, and `y n ^ 5 < y (n + 1)`. -/
theorem prod_ne_of_pow_five_lt {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] {base : M} (hbase : 0 < base) {y : ℕ → M}
    (hy0 : 1 < y 0) (hy5 : ∀ n, y n ^ 5 < y (n + 1)) {T U : Finset ℕ} (hTU : T ≠ U) :
    base * ∏ i ∈ T, y i ≠ base * ∏ i ∈ U, y i := by
  classical
  intro heq
  have hprod_eq : ∏ i ∈ T, y i = ∏ i ∈ U, y i :=
    le_antisymm (le_of_mul_le_mul_left heq.le hbase) (le_of_mul_le_mul_left heq.ge hbase)
  have hsymm_ne : (symmDiff T U).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (symmDiff_eq_bot.not.mpr hTU)
  let m := (symmDiff T U).max' hsymm_ne
  have hm_mem : m ∈ symmDiff T U := Finset.max'_mem _ hsymm_ne
  suffices haux : ∀ A B : Finset ℕ, m ∈ A \ B →
      (∀ j ∈ A \ B, j ≤ m) → (∀ j ∈ B \ A, j ≤ m) → ∏ i ∈ A, y i = ∏ i ∈ B, y i → False by
    rw [Finset.mem_symmDiff] at hm_mem
    rcases hm_mem with hmTU | hmUT
    · exact haux T U (Finset.mem_sdiff.mpr hmTU)
        (fun j hj ↦ Finset.le_max' _ j (Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hj))))
        (fun j hj ↦ Finset.le_max' _ j (Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hj))))
        hprod_eq
    · exact haux U T (Finset.mem_sdiff.mpr hmUT)
        (fun j hj ↦ Finset.le_max' _ j (Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hj))))
        (fun j hj ↦ Finset.le_max' _ j (Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hj))))
        hprod_eq.symm
  intro A B hmAB _ hBA heqAB
  have hBA_lt : B \ A ⊆ Finset.range m := fun j hj ↦ Finset.mem_range.mpr <|
    lt_of_le_of_ne (hBA j hj) fun hjm ↦
      (Finset.mem_sdiff.mp hj).2 (hjm ▸ (Finset.mem_sdiff.mp hmAB).1)
  have hPB_ge1 : 1 ≤ ∏ i ∈ B \ A, y i :=
    Finset.one_le_prod fun i _ ↦ (one_lt_of_pow_five_lt hy0 hy5 i).le
  have hprodB_lt : ∏ i ∈ B \ A, y i < y m :=
    (le_self_pow₀ hPB_ge1 (by norm_num)).trans_lt
      (prod_subset_pow_four_lt_of_pow_five_lt hy0 hy5 hBA_lt)
  have hym_le : y m ≤ ∏ i ∈ A \ B, y i :=
    Finset.single_le_prod (fun i _ ↦ (one_lt_of_pow_five_lt hy0 hy5 i).le) hmAB
  have hinter_pos : 0 < ∏ i ∈ A ∩ B, y i :=
    Finset.prod_pos fun i _ ↦ zero_lt_one.trans (one_lt_of_pow_five_lt hy0 hy5 i)
  have hsplitA : ∏ i ∈ A, y i = (∏ i ∈ A ∩ B, y i) * ∏ i ∈ A \ B, y i := by
    rw [← Finset.prod_union disjoint_inf_sdiff]
    congr 1; ext x; by_cases hx : x ∈ B <;> simp
  have hsplitB : ∏ i ∈ B, y i = (∏ i ∈ A ∩ B, y i) * ∏ i ∈ B \ A, y i := by
    rw [Finset.inter_comm, ← Finset.prod_union disjoint_inf_sdiff]
    congr 1; ext x; by_cases hx : x ∈ A <;> simp
  rw [hsplitA, hsplitB] at heqAB
  have heq_sdiff : ∏ i ∈ A \ B, y i = ∏ i ∈ B \ A, y i :=
    le_antisymm (le_of_mul_le_mul_left heqAB.le hinter_pos)
      (le_of_mul_le_mul_left heqAB.ge hinter_pos)
  exact (hprodB_lt.trans_le hym_le).ne' heq_sdiff

private lemma two_mul_sq_lt_pow_four {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] {P : M} (hP2 : (2 : M) ≤ P) : (2 : M) * P ^ 2 ≤ P ^ 4 := by
  have hP0 : 0 ≤ P := (by norm_num : (0 : M) ≤ 2).trans hP2
  have hP1 : 1 ≤ P := (by norm_num : (1 : M) ≤ 2).trans hP2
  calc (2 : M) * P ^ 2 ≤ P * P ^ 2 := mul_le_mul_of_nonneg_right hP2 (pow_nonneg hP0 2)
    _ ≤ P ^ 2 * P ^ 2 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hP1 (by norm_num)) (pow_nonneg hP0 2)
    _ = P ^ 4 := by ring

/-- Partial products of a multiplicative Cantor series form a Cauchy sequence. -/
theorem cauchySeq_mulPartialSum {M : Type*} [MetricSpace M] [CommMonoid M] {base : M} {y : ℕ → M}
    (hbound : mulBoundHyp base y) (r : ℕ → Bool) :
    CauchySeq (fun N ↦ mulPartialSum base y N r) := by
  let δ₀ : ℝ := dist base (base * y 0)
  refine cauchySeq_of_le_geometric (5 : ℝ)⁻¹ δ₀ (by norm_num) fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn
    simp only [_root_.pow_zero, mul_one, mulPartialSum, Finset.prod_range_succ, Finset.range_zero,
      Finset.prod_empty, one_mul]
    cases r 0
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, dist_self]
      exact dist_nonneg
    · simp only [↓reduceIte]
      exact le_rfl
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    rw [mulPartialSum_succ]
    cases hrn : r n
    · simp only [Bool.false_eq_true, ↓reduceIte, dist_self]
      exact mul_nonneg dist_nonneg (pow_nonneg (by norm_num) _)
    · simp only [↓reduceIte, mulPartialSum_eq_prod_filter]
      have hlt := hbound n hn1 ((Finset.range n).filter (fun i ↦ r i = true)) ∅ {0}
        (Finset.filter_subset _ _) (Finset.empty_subset _)
        (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hn1)) (by simp)
      simp only [Finset.prod_empty, mul_one, Finset.prod_singleton] at hlt
      exact hlt.le.trans_eq (mul_comm _ _)

/-- Partial products of a multiplicative Cantor series converge to `mulSeriesLimit`. -/
theorem tendsto_mulPartialSum {M : Type*} [MetricSpace M] [CompleteSpace M] [CommMonoid M]
    {base : M} {y : ℕ → M} (hbound : mulBoundHyp base y) (r : ℕ → Bool) :
    Filter.Tendsto (fun N ↦ mulPartialSum base y N r) Filter.atTop
      (𝓝 (mulSeriesLimit base y r)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_mulPartialSum hbound r))

/-- `r ↦ mulSeriesLimit base y r` is Borel measurable on `ℕ → Bool`. -/
theorem measurable_mulSeriesLimit {M : Type*} [MetricSpace M] [CompleteSpace M] [CommMonoid M]
    [ContinuousMul M] [MeasurableSpace M] [BorelSpace M] {base : M} {y : ℕ → M}
    (hbound : mulBoundHyp base y) :
    Measurable (mulSeriesLimit base y) := by
  have hcont : ∀ N : ℕ, Continuous (fun r : ℕ → Bool ↦ mulPartialSum base y N r) := by
    intro N
    induction N with
    | zero =>
      simp only [mulPartialSum, Finset.range_zero, Finset.prod_empty, mul_one]
      exact continuous_const
    | succ N ih =>
      have hstep : (fun r : ℕ → Bool ↦ mulPartialSum base y (N + 1) r) =
          fun r ↦ mulPartialSum base y N r * if r N then y N else 1 :=
        funext fun r ↦ by simp [mulPartialSum, Finset.prod_range_succ, mul_assoc]
      rw [hstep]
      exact ih.mul ((continuous_of_discreteTopology
        (f := fun b : Bool ↦ if b then y N else 1)).comp (continuous_apply N))
  exact measurable_of_tendsto_metrizable (fun N ↦ (hcont N).measurable)
    (tendsto_pi_nhds.mpr fun r ↦ tendsto_mulPartialSum hbound r)

/-- The multiplicative Cantor series map `r ↦ mulSeriesLimit base y r` is injective. -/
theorem injective_mulSeriesLimit {M : Type*} [MetricSpace M] [CompleteSpace M] [CommSemiring M]
    [LinearOrder M] [IsStrictOrderedRing M] {base : M} {y : ℕ → M} (hbase : 0 < base)
    (hy0 : 1 < y 0) (hy5 : ∀ n, y n ^ 5 < y (n + 1)) (hbound : mulBoundHyp base y) :
    Function.Injective (mulSeriesLimit base y) := by
  intro r₁ r₂ hreq
  by_contra hne
  obtain ⟨m₀, hm₀, hagree⟩ := first_diff_of_ne hne
  let T := (Finset.range (m₀ + 1)).filter (fun i ↦ r₁ i = true)
  let U := (Finset.range (m₀ + 1)).filter (fun i ↦ r₂ i = true)
  have hTU : T ≠ U := filter_diff_ne hm₀
  have hPne : mulPartialSum base y (m₀ + 1) r₁ ≠ mulPartialSum base y (m₀ + 1) r₂ := by
    have hpre : mulPartialSum base y m₀ r₁ = mulPartialSum base y m₀ r₂ := by
      simp only [mulPartialSum]
      congr 1
      exact Finset.prod_congr rfl fun i hi ↦ by rw [hagree i (Finset.mem_range.mp hi)]
    have hpos : 0 < mulPartialSum base y m₀ r₁ := by
      refine mul_pos hbase (Finset.prod_pos fun i _ ↦ ?_)
      cases r₁ i
      · simp
      · simp [zero_lt_one.trans (one_lt_of_pow_five_lt hy0 hy5 i)]
    have hlt_mul : mulPartialSum base y m₀ r₁ < mulPartialSum base y m₀ r₁ * y m₀ := by
      simpa [mul_one] using mul_lt_mul_of_pos_left (one_lt_of_pow_five_lt hy0 hy5 m₀) hpos
    rw [mulPartialSum_succ, mulPartialSum_succ, hpre]
    cases h1 : r₁ m₀ <;> cases h2 : r₂ m₀
    · exact (hm₀ (h1.trans h2.symm)).elim
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hpre]; exact hlt_mul.ne
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← hpre]; exact hlt_mul.ne'
    · exact (hm₀ (h1.trans h2.symm)).elim
  let δ := dist (mulPartialSum base y (m₀ + 1) r₁) (mulPartialSum base y (m₀ + 1) r₂)
  have hδ : 0 < δ := dist_pos.mpr hPne
  have hstep : ∀ (r : ℕ → Bool) (m : ℕ), m ≥ m₀ + 1 →
      dist (mulPartialSum base y m r) (mulPartialSum base y (m + 1) r) ≤ (5 : ℝ)⁻¹ ^ m * δ := by
    intro r m hm
    rw [mulPartialSum_succ]
    cases hrm : r m
    · simp only [Bool.false_eq_true, ↓reduceIte, dist_self]
      exact mul_nonneg (pow_nonneg (by norm_num) _) hδ.le
    · simp only [↓reduceIte, mulPartialSum_eq_prod_filter]
      have hlt := hbound m (by omega) ((Finset.range m).filter (fun i ↦ r i = true)) T U
        (Finset.filter_subset _ _) ((Finset.filter_subset _ _).trans (Finset.range_mono hm))
        ((Finset.filter_subset _ _).trans (Finset.range_mono hm)) hTU
      simpa only [δ, mulPartialSum_eq_prod_filter] using hlt.le
  have h1 := dist_tail_le_quarter_of_geom (tendsto_mulPartialSum hbound r₁) (hstep r₁)
  have h2 := dist_tail_le_quarter_of_geom (tendsto_mulPartialSum hbound r₂) (hstep r₂)
  have htri : δ ≤ δ / 4 + dist (mulSeriesLimit base y r₁) (mulSeriesLimit base y r₂) + δ / 4 := by
    have ht := dist_triangle (mulPartialSum base y (m₀ + 1) r₁) (mulSeriesLimit base y r₁)
      (mulPartialSum base y (m₀ + 1) r₂)
    have ht2 := dist_triangle (mulSeriesLimit base y r₁) (mulSeriesLimit base y r₂)
      (mulPartialSum base y (m₀ + 1) r₂)
    rw [dist_comm (mulSeriesLimit base y r₂)] at ht2
    linarith
  rw [hreq, dist_self, add_zero] at htri
  linarith

/-- Adding a finite disjoint set of indices `B` multiplies `mulSeriesLimit` by `∏ i ∈ B, y i`. -/
theorem mulSeriesLimit_union_finset {M : Type*} [MetricSpace M] [CompleteSpace M] [CommMonoid M]
    [ContinuousMul M] {base : M} {y : ℕ → M} (hbound : mulBoundHyp base y)
    {B : Finset ℕ} {r : ℕ → Bool} (hB : ∀ i ∈ B, r i = false) :
    mulSeriesLimit base y (fun i ↦ if i ∈ B then true else r i) =
      mulSeriesLimit base y r * ∏ i ∈ B, y i := by
  let rB : ℕ → Bool := fun i ↦ if i ∈ B then true else r i
  let N₀ := B.sup id + 1
  have hsub : ∀ N ≥ N₀, B ⊆ Finset.range N := fun N hN i hi ↦
    Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hi) (by omega))
  have hpartial : ∀ N ≥ N₀,
      mulPartialSum base y N rB = mulPartialSum base y N r * ∏ i ∈ B, y i := fun N hN ↦ by
    simp only [mulPartialSum, mul_assoc]
    congr 1
    have hsplit : ∏ i ∈ Finset.range N, (if rB i then y i else 1) =
        ∏ i ∈ Finset.range N, ((if r i then y i else 1) * if i ∈ B then y i else 1) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ B <;> simp [rB, hi, hB]
    rw [hsplit, Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsub N hN)]
  exact tendsto_nhds_unique (tendsto_mulPartialSum hbound rB)
    (((tendsto_mulPartialSum hbound r).mul tendsto_const_nhds).congr'
      (Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ (hpartial N hN).symm⟩))

/-- Every multiplicative Cantor series limit `mulSeriesLimit base y r` is strictly positive. -/
theorem pos_mulSeriesLimit {M : Type*} [MetricSpace M] [CompleteSpace M] [CommSemiring M]
    [LinearOrder M] [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] [ContinuousMul M]
    {base : M} {y : ℕ → M} (hbase : 0 < base) (hy0 : 1 < y 0)
    (hy5 : ∀ n, y n ^ 5 < y (n + 1)) (hbound : mulBoundHyp base y) (r : ℕ → Bool) :
    0 < mulSeriesLimit base y r := by
  have hpos_of_false : ∀ (s : ℕ → Bool) (k : ℕ), s k = false → 0 < mulSeriesLimit base y s := by
    intro s k hsk
    let s' : ℕ → Bool := fun i ↦ if i ∈ ({k} : Finset ℕ) then true else s i
    have hsne : s' ≠ s := by
      intro heq
      have h0 : s' k = s k := congrArg (fun f ↦ f k) heq
      simp only [s', Finset.mem_singleton, ↓reduceIte, hsk] at h0
      exact Bool.false_ne_true h0.symm
    have hmul : mulSeriesLimit base y s' = mulSeriesLimit base y s * y k := by
      simpa only [Finset.prod_singleton] using mulSeriesLimit_union_finset hbound
        (B := {k}) (r := s) (fun i hi ↦ by simpa using (Finset.mem_singleton.mp hi).symm ▸ hsk)
    refine lt_of_le_of_ne zero_le fun h0 ↦ hsne (injective_mulSeriesLimit hbase hy0 hy5 hbound ?_)
    rw [hmul, ← h0, zero_mul]
  cases hr0 : r 0
  · exact hpos_of_false r 0 hr0
  · let r' : ℕ → Bool := fun i ↦ if i = 0 then false else r i
    have hr'_0 : r' 0 = false := by simp [r']
    have hr_eq : r = fun i ↦ if i ∈ ({0} : Finset ℕ) then true else r' i := by
      ext i; by_cases hi : i = 0 <;> simp [r', hi, hr0]
    have hmul : mulSeriesLimit base y r = mulSeriesLimit base y r' * y 0 := by
      conv_lhs => rw [hr_eq]
      simpa only [Finset.prod_singleton] using mulSeriesLimit_union_finset hbound
        (B := {0}) (r := r') (fun i hi ↦ by simp [Finset.mem_singleton.mp hi, hr'_0])
    rw [hmul]
    exact mul_pos (hpos_of_false r' 0 hr'_0) (zero_lt_one.trans hy0)

/-- Subclaim for the multiplicative Cantor series: for all `n` and `k`, the event
`z_{r'} < z_r ∧ ⌊z_r / z_{r'}⌋ < y_n` has `fairCoinMeasure < 2⁻¹ ^ k`. -/
theorem fairCoinMeasure_mul_claim {M : Type*} [MetricSpace M] [CompleteSpace M] [CommSemiring M]
    [LinearOrder M] [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] [SuccAddOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] [ContinuousMul M] [MeasurableSpace M] [BorelSpace M]
    {base : M} {y : ℕ → M} (hbase : 0 < base) (hy0 : 1 < y 0) (hy5 : ∀ n, y n ^ 5 < y (n + 1))
    (hbound : mulBoundHyp base y) (hlt_meas : MeasurableSet {p : M × M | p.1 < p.2})
    (n k : ℕ) :
    fairCoinMeasure {r | mulSeriesLimit base y (bitFlip r) < mulSeriesLimit base y r ∧
      arithFloorDiv (mulSeriesLimit base y r) (mulSeriesLimit base y (bitFlip r)) < y n} <
      (2 : ℝ≥0∞)⁻¹ ^ k := by
  let z := mulSeriesLimit base y
  let d : (ℕ → Bool) → M := fun r ↦ arithFloorDiv (z r) (z (bitFlip r))
  let E : Set (ℕ → Bool) := {r | z (bitFlip r) < z r ∧ d r < y n}
  have hz_pos : ∀ r, 0 < z r := pos_mulSeriesLimit hbase hy0 hy5 hbound
  have hz_meas : Measurable z := measurable_mulSeriesLimit hbound
  have hE_eq : E = {r | z (bitFlip r) < z r ∧ z r < y n * z (bitFlip r)} := by
    ext r; simp only [E, mem_ofPred_eq, d]
    exact and_congr_right fun _ ↦ arithFloorDiv_lt_iff (z r) (z (bitFlip r)) (y n)
      (hz_pos (bitFlip r))
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    have h1 : MeasurableSet {r | z (bitFlip r) < z r} :=
      ((hz_meas.comp bitFlip.continuous.measurable).prodMk hz_meas) hlt_meas
    have h2 : MeasurableSet {r | z r < y n * z (bitFlip r)} :=
      (hz_meas.prodMk (((continuous_const.mul continuous_id).measurable).comp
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
  let P₁ : M := ∏ i ∈ D₁, y i
  let P₂ : M := ∏ i ∈ D₂, y i
  have hP₁_ge1 : 1 ≤ P₁ := Finset.one_le_prod fun i _ ↦ (one_lt_of_pow_five_lt hy0 hy5 i).le
  have hP₂_ge1 : 1 ≤ P₂ := Finset.one_le_prod fun i _ ↦ (one_lt_of_pow_five_lt hy0 hy5 i).le
  have hP₁_pos : 0 < P₁ := zero_lt_one.trans_le hP₁_ge1
  have hP₂_pos : 0 < P₂ := zero_lt_one.trans_le hP₂_ge1
  have hz1 : z u₁ = z rAnd * P₁ := by
    conv_lhs => rw [hr1_eq]
    exact mulSeriesLimit_union_finset hbound hra1
  have hz2 : z u₂ = z rAnd * P₂ := by
    conv_lhs => rw [hr2_eq]
    exact mulSeriesLimit_union_finset hbound hra2
  have hzc1 : z (bitFlip rAnd) = z (bitFlip u₁) * P₁ := by
    rw [hroc1]; exact mulSeriesLimit_union_finset hbound hbu1
  have hzc2 : z (bitFlip rAnd) = z (bitFlip u₂) * P₂ := by
    rw [hroc2]; exact mulSeriesLimit_union_finset hbound hbu2
  have hcross : z u₁ * z (bitFlip u₂) * P₂ ^ 2 = z u₂ * z (bitFlip u₁) * P₁ ^ 2 := by
    calc z u₁ * z (bitFlip u₂) * P₂ ^ 2
        = z rAnd * P₁ * (z (bitFlip u₂) * P₂) * P₂ := by rw [hz1]; ring
      _ = z rAnd * P₁ * z (bitFlip rAnd) * P₂ := by rw [hzc2]
      _ = z rAnd * P₂ * (z (bitFlip u₁) * P₁) * P₁ := by rw [hzc1]; ring
      _ = z u₂ * z (bitFlip u₁) * P₁ ^ 2 := by rw [hz2]; ring
  have hd_ge1 : ∀ u ∈ E, 1 ≤ d u := fun u hu ↦
    one_le_arithFloorDiv_of_le (hz_pos (bitFlip u)) hu.1.le
  have hd_le : ∀ u, d u * z (bitFlip u) ≤ z u := fun u ↦
    arithFloorDiv_mul_le (z u) (z (bitFlip u)) (hz_pos (bitFlip u))
  have hd_lt : ∀ u ∈ E, z u < 2 * d u * z (bitFlip u) := fun u hu ↦ by
    have h1 := lt_arithFloorDiv_add_one_mul (z u) (z (bitFlip u)) (hz_pos (bitFlip u))
    have hdu2 : d u + 1 ≤ 2 * d u := by
      calc d u + 1 ≤ d u + d u := (add_le_add_iff_left (d u)).mpr (hd_ge1 u hu)
        _ = 2 * d u := (two_mul (d u)).symm
    exact h1.trans_le (mul_le_mul_of_nonneg_right hdu2 (hz_pos (bitFlip u)).le)
  have nineq : ∀ a b : ℕ → Bool, b ∈ E →
      ∀ Pa Pb : M, 0 < Pa → 0 < Pb →
      z a * z (bitFlip b) * Pb ^ 2 = z b * z (bitFlip a) * Pa ^ 2 →
      d a * Pb ^ 2 < 2 * d b * Pa ^ 2 := by
    intro a b hb Pa Pb hPa hPb hcr
    have hl : d a * Pb ^ 2 * (z (bitFlip a) * z (bitFlip b)) ≤ z a * z (bitFlip b) * Pb ^ 2 := by
      calc d a * Pb ^ 2 * (z (bitFlip a) * z (bitFlip b))
          = (d a * z (bitFlip a)) * (z (bitFlip b) * Pb ^ 2) := by ring
        _ ≤ z a * (z (bitFlip b) * Pb ^ 2) :=
            mul_le_mul_of_nonneg_right (hd_le a) (mul_nonneg (hz_pos _).le (pow_nonneg hPb.le 2))
        _ = z a * z (bitFlip b) * Pb ^ 2 := by ring
    have hr : z b * z (bitFlip a) * Pa ^ 2 <
        2 * d b * Pa ^ 2 * (z (bitFlip a) * z (bitFlip b)) := by
      calc z b * z (bitFlip a) * Pa ^ 2
          = z b * (z (bitFlip a) * Pa ^ 2) := by ring
        _ < (2 * d b * z (bitFlip b)) * (z (bitFlip a) * Pa ^ 2) :=
            mul_lt_mul_of_pos_right (hd_lt b hb) (mul_pos (hz_pos _) (pow_pos hPa 2))
        _ = 2 * d b * Pa ^ 2 * (z (bitFlip a) * z (bitFlip b)) := by ring
    exact lt_of_mul_lt_mul_right ((hl.trans_eq hcr).trans_lt hr)
      (mul_pos (hz_pos _) (hz_pos _)).le
  have nineq1 := nineq u₁ u₂ hu₂ P₁ P₂ hP₁_pos hP₂_pos hcross
  have nineq2 := nineq u₂ u₁ hu₁ P₂ P₁ hP₂_pos hP₁_pos hcross.symm
  have hd1_ge1 : 1 ≤ d u₁ := hd_ge1 u₁ hu₁
  have hd2_ge1 : 1 ≤ d u₂ := hd_ge1 u₂ hu₂
  have hD1_ne : D₁.Nonempty := by
    by_contra hD1e
    rw [Finset.not_nonempty_iff_eq_empty] at hD1e
    obtain ⟨j, hj⟩ := hne_empty hune hD1e
    have h2_le_P2 : (2 : M) ≤ P₂ := (two_le_y_of_mul hy0 hy5 j).trans
      (Finset.single_le_prod (fun i _ ↦ (one_lt_of_pow_five_lt hy0 hy5 i).le) hj)
    have h24 : (2 : M) < P₂ ^ 2 := (by norm_num : (2 : M) < 4).trans_le <|
      (by norm_num : (4 : M) = 2 ^ 2).symm ▸ pow_le_pow_left₀ (by norm_num) h2_le_P2 2
    have hcontra1 : 2 * d u₁ < 2 * d u₂ := calc
      2 * d u₁ = d u₁ * 2 := by ring
      _ < d u₁ * P₂ ^ 2 := mul_lt_mul_of_pos_left h24 (zero_lt_one.trans_le hd1_ge1)
      _ < 2 * d u₂ * P₁ ^ 2 := nineq1
      _ = 2 * d u₂ := by simp [P₁, hD1e]
    exact not_lt_of_ge hdle (lt_of_mul_lt_mul_left hcontra1 (by norm_num))
  let m₁ := D₁.max' hD1_ne
  have hm₁_mem : m₁ ∈ D₁ := Finset.max'_mem D₁ hD1_ne
  have hD2_sub : D₂ ⊆ Finset.range m₁ := fun j hj ↦ Finset.mem_range.mpr <| by
    by_contra hjge
    have hjne : j ≠ m₁ := fun heq ↦ Finset.disjoint_left.mp hdisj hm₁_mem (heq ▸ hj)
    have hm₁_lt_j : m₁ < j := lt_of_le_of_ne (Nat.le_of_not_lt hjge) hjne.symm
    have hP1_4 : P₁ ^ 4 < y j := prod_subset_pow_four_lt_of_pow_five_lt hy0 hy5
      fun i hi ↦ Finset.mem_range.mpr ((D₁.le_max' i hi).trans_lt hm₁_lt_j)
    have hyj_le : y j ≤ P₂ :=
      Finset.single_le_prod (fun i _ ↦ (one_lt_of_pow_five_lt hy0 hy5 i).le) hj
    have hP1_ge2 : (2 : M) ≤ P₁ := (two_le_y_of_mul hy0 hy5 m₁).trans
      (Finset.single_le_prod (fun i _ ↦ (one_lt_of_pow_five_lt hy0 hy5 i).le) hm₁_mem)
    have h2P1_2_lt : 2 * P₁ ^ 2 < P₂ ^ 2 := (two_mul_sq_lt_pow_four hP1_ge2).trans_lt
      (hP1_4.trans_le (hyj_le.trans (le_self_pow₀ hP₂_ge1 (by norm_num))))
    have hcontra1 : d u₁ * (2 * P₁ ^ 2) < d u₂ * (2 * P₁ ^ 2) := calc
      d u₁ * (2 * P₁ ^ 2) < d u₁ * P₂ ^ 2 :=
        mul_lt_mul_of_pos_left h2P1_2_lt (zero_lt_one.trans_le hd1_ge1)
      _ < 2 * d u₂ * P₁ ^ 2 := nineq1
      _ = d u₂ * (2 * P₁ ^ 2) := by ring
    exact not_lt_of_ge hdle
      (lt_of_mul_lt_mul_right hcontra1 (mul_pos (by norm_num) (pow_pos hP₁_pos 2)).le)
  have hn_lt_m₁ : n < m₁ := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁_mem).1).1; omega
  have h2P2_2_lt : 2 * P₂ ^ 2 < y m₁ := by
    by_cases hD2e : D₂ = ∅
    · simp only [P₂, hD2e, Finset.prod_empty, one_pow, mul_one]
      have h2y0 : (2 : M) < y 0 ^ 5 := (by norm_num : (2 : M) < 2 ^ 5).trans_le
        (pow_le_pow_left₀ (by norm_num) (two_le_y_of_mul hy0 hy5 0) 5)
      exact (h2y0.trans (hy5 0)).trans_le ((strictMono_of_pow_five_lt hy0 hy5).monotone (by omega))
    · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hD2e
      have hP2_ge2 : (2 : M) ≤ P₂ := (two_le_y_of_mul hy0 hy5 j).trans
        (Finset.single_le_prod (fun i _ ↦ (one_lt_of_pow_five_lt hy0 hy5 i).le) hj)
      exact (two_mul_sq_lt_pow_four hP2_ge2).trans_lt
        (prod_subset_pow_four_lt_of_pow_five_lt hy0 hy5 hD2_sub)
  have hym₁_le_P1 : y m₁ ≤ P₁ :=
    Finset.single_le_prod (fun i _ ↦ (one_lt_of_pow_five_lt hy0 hy5 i).le) hm₁_mem
  have hym₁_pos : 0 < y m₁ := zero_lt_one.trans (one_lt_of_pow_five_lt hy0 hy5 m₁)
  have hmul_ym : y m₁ * y m₁ < d u₁ * y m₁ := calc
    y m₁ * y m₁ = y m₁ ^ 2 := by ring
    _ ≤ P₁ ^ 2 := pow_le_pow_left₀ hym₁_pos.le hym₁_le_P1 2
    _ = 1 * P₁ ^ 2 := (one_mul _).symm
    _ ≤ d u₂ * P₁ ^ 2 := mul_le_mul_of_nonneg_right hd2_ge1 (pow_nonneg hP₁_pos.le 2)
    _ < 2 * d u₁ * P₂ ^ 2 := nineq2
    _ = d u₁ * (2 * P₂ ^ 2) := by ring
    _ < d u₁ * y m₁ := mul_lt_mul_of_pos_left h2P2_2_lt (zero_lt_one.trans_le hd1_ge1)
  exact not_lt_of_gt
    ((strictMono_of_pow_five_lt hy0 hy5 hn_lt_m₁).trans
      (lt_of_mul_lt_mul_right hmul_ym hym₁_pos.le))
    hu₁.2

/-- No metric semiring can support a multiplicative Cantor series satisfying `hbase`, `hy0`, `hy5`,
`hbound`, and Borel `<` (`hlt_meas`). -/
theorem false_of_mulCantorSeries {M : Type*} [MetricSpace M] [CompleteSpace M] [CommSemiring M]
    [LinearOrder M] [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] [SuccAddOrder M]
    [CompatibleArithmetic M] [M ⊨ qIOpenTheory] [ContinuousMul M] [MeasurableSpace M] [BorelSpace M]
    {base : M} {y : ℕ → M} (hbase : 0 < base) (hy0 : 1 < y 0) (hy5 : ∀ n, y n ^ 5 < y (n + 1))
    (hbound : mulBoundHyp base y) (hlt_meas : MeasurableSet {p : M × M | p.1 < p.2}) : False := by
  let z := mulSeriesLimit base y
  let d : (ℕ → Bool) → M := fun r ↦ arithFloorDiv (z r) (z (bitFlip r))
  have hz_pos : ∀ r, 0 < z r := pos_mulSeriesLimit hbase hy0 hy5 hbound
  have hz_meas : Measurable z := measurable_mulSeriesLimit hbound
  have hzinj : Function.Injective z := injective_mulSeriesLimit hbase hy0 hy5 hbound
  let A : Set (ℕ → Bool) := {r | z (bitFlip r) < z r}
  have hAm : MeasurableSet A :=
    ((hz_meas.comp bitFlip.continuous.measurable).prodMk hz_meas) hlt_meas
  have hA_compl : Aᶜ = bitFlip ⁻¹' A := by
    ext r
    simp only [A, mem_compl_iff, mem_ofPred_eq, not_lt, mem_preimage, bitFlip_bitFlip]
    exact ⟨fun hle ↦ lt_of_le_of_ne hle fun heq ↦ bitFlip_ne_self r (hzinj heq.symm), le_of_lt⟩
  let T : Set (ℕ → Bool) := {r | ∀ n : ℕ, y n * z (bitFlip r) < z r}
  have hTm : MeasurableSet T := by
    have hTeq : T = ⋂ n : ℕ, {r | y n * z (bitFlip r) < z r} := by ext r; simp [T]
    rw [hTeq]
    exact MeasurableSet.iInter fun n ↦
      ((((continuous_const.mul continuous_id).measurable).comp
        (hz_meas.comp bitFlip.continuous.measurable)).prodMk hz_meas) hlt_meas
  have hTA : T ⊆ A := fun r hr ↦ by
    have h0 := hr 0
    have hlt := mul_lt_mul_of_pos_right hy0 (hz_pos (bitFlip r))
    rw [one_mul] at hlt
    exact hlt.trans h0
  let E : ℕ → Set (ℕ → Bool) := fun n ↦ {r | z (bitFlip r) < z r ∧ d r < y n}
  have hdiff_sub : A \ T ⊆ ⋃ n : ℕ, E n := by
    rintro r ⟨hrA, hrT⟩
    simp only [T, mem_ofPred_eq, not_forall, not_lt] at hrT
    obtain ⟨n, hn⟩ := hrT
    have hd_le : d r ≤ y n := le_of_mul_le_mul_right
      ((arithFloorDiv_mul_le (z r) (z (bitFlip r)) (hz_pos (bitFlip r))).trans hn)
      (hz_pos (bitFlip r))
    exact mem_iUnion.mpr ⟨n + 1, hrA, hd_le.trans_lt
      (strictMono_of_pow_five_lt hy0 hy5 (Nat.lt_succ_self n))⟩
  have hT_half := fairCoinMeasure_eq_half_of_sub_iUnion_null hAm hA_compl hTA hdiff_sub
    (fairCoinMeasure_mul_claim hbase hy0 hy5 hbound hlt_meas)
  have htail : ∀ N : ℕ, T = tailReset N ⁻¹' T := fun N ↦ by
    ext r
    let r₀ := tailReset N r
    obtain ⟨hr_eq, hflip_eq, hr0_B, hflip_B⟩ := tailReset_decomp N r
    let B := (Finset.range N).filter fun i ↦ r i = true
    let PB : M := ∏ i ∈ B, y i
    have hPB_ge1 : 1 ≤ PB := Finset.one_le_prod fun i _ ↦ (one_lt_of_pow_five_lt hy0 hy5 i).le
    have hPB_pos : 0 < PB := zero_lt_one.trans_le hPB_ge1
    have hzr : z r = z r₀ * PB := by
      conv_lhs => rw [hr_eq]
      exact mulSeriesLimit_union_finset hbound hr0_B
    have hzc : z (bitFlip r₀) = z (bitFlip r) * PB := by
      rw [hflip_eq]; exact mulSeriesLimit_union_finset hbound hflip_B
    simp only [mem_preimage, T, mem_ofPred_eq]
    change (∀ n, y n * z (bitFlip r) < z r) ↔ (∀ n, y n * z (bitFlip r₀) < z r₀)
    constructor
    · intro hr n
      let m := max n N + 1
      have hPB4 : PB ^ 4 < y m := prod_subset_pow_four_lt_of_pow_five_lt hy0 hy5
        ((Finset.filter_subset _ _).trans (Finset.range_mono (by omega)))
      have hPB2 : PB ^ 2 < y m := (pow_le_pow_right₀ hPB_ge1 (by norm_num)).trans_lt hPB4
      have hynm : y n < y m := strictMono_of_pow_five_lt hy0 hy5 (by omega)
      have hym2 : y m * y m ≤ y m ^ 5 := by
        calc y m * y m = y m ^ 2 := by ring
          _ ≤ y m ^ 5 := pow_le_pow_right₀ (one_lt_of_pow_five_lt hy0 hy5 m).le (by norm_num)
      have hbound_y : y n * PB ^ 2 < y (m + 1) :=
        (mul_lt_mul'' hynm hPB2 (zero_lt_one.trans (one_lt_of_pow_five_lt hy0 hy5 n)).le
          (pow_nonneg hPB_pos.le 2)).trans (hym2.trans_lt (hy5 m))
      have hlt_PB : (y n * z (bitFlip r₀)) * PB < z r₀ * PB := calc
        (y n * z (bitFlip r₀)) * PB = (y n * PB ^ 2) * z (bitFlip r) := by rw [hzc]; ring
        _ < y (m + 1) * z (bitFlip r) := mul_lt_mul_of_pos_right hbound_y (hz_pos (bitFlip r))
        _ < z r := hr (m + 1)
        _ = z r₀ * PB := hzr
      exact lt_of_mul_lt_mul_right hlt_PB hPB_pos.le
    · intro hr0 n
      let m := max n N + 1
      calc y n * z (bitFlip r)
          < y (m + 1) * z (bitFlip r) :=
            mul_lt_mul_of_pos_right (strictMono_of_pow_five_lt hy0 hy5 (by omega))
              (hz_pos (bitFlip r))
        _ ≤ y (m + 1) * (z (bitFlip r) * PB) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (hz_pos _).le hPB_ge1)
              (zero_lt_one.trans (one_lt_of_pow_five_lt hy0 hy5 (m + 1))).le
        _ = y (m + 1) * z (bitFlip r₀) := by rw [hzc]
        _ < z r₀ := hr0 (m + 1)
        _ ≤ z r₀ * PB := le_mul_of_one_le_right (hz_pos _).le hPB_ge1
        _ = z r := hzr.symm
  exact not_tailInvariant_half hTm hT_half htail

end MulCantorSeries

end Papers.arxiv_2311_13699
