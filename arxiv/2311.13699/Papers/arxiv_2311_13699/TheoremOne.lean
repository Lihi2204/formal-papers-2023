module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliot Glazer, "A Topological Tennenbaum
   Theorem", arXiv:2311.13699, https://arxiv.org/abs/2311.13699v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Perfect
public import Papers.arxiv_2311_13699.AdditiveCantorSeries
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Topology.Perfect

/-!
# Impossibility of Topological Models of Peano Arithmetic on Perfect Polish Spaces

This module formalizes Theorem 1 and its Claim from Elliot Glazer's *A Topological Tennenbaum
Theorem* (`arXiv:2311.13699v1`, lines 19--98), together with the resulting negative answers to the
first two parts of Question 3.6 of Enayat, Hamkins, and Wcisło on Baire space `ℕ → ℕ` and
`ℕ → ℝ`, as well as sharpness witnesses showing that neither `PerfectSpace` nor first-order
arithmetic discreteness can be omitted.

## Main declarations

- `Papers.arxiv_2311_13699.measurableSet_le_of_continuousAdd`,
  `Papers.arxiv_2311_13699.measurableSet_lt_of_continuousAdd`:
  in a Polish canonically ordered discrete semiring with continuous addition, `≤` and `<` are Borel
  sets in `M × M` by Suslin's theorem applied to their existential projections.
- `Papers.arxiv_2311_13699.exists_gt_five_dist_zero_lt`,
  `Papers.arxiv_2311_13699.thm1BaseSeq`,
  `Papers.arxiv_2311_13699.tendsto_thm1BaseSeq_zero`:
  sequence `x_n > 5` with `dist 0 x_n < 1 / (n + 1)` converging to `0` in a perfect metric
  canonically ordered discrete semiring.
- `Papers.arxiv_2311_13699.thm1StepPred`,
  `Papers.arxiv_2311_13699.thm1StepIdx`,
  `Papers.arxiv_2311_13699.thm1Seq`,
  `Papers.arxiv_2311_13699.thm1Limit`:
  recursive sequence `y_0 = x_0`, `y_{n+1} = x_k * y_n` choosing the least index `k` at each step,
  and the resulting additive Cantor-series limit `z_r`.
- `Papers.arxiv_2311_13699.indicatorBool`,
  `Papers.arxiv_2311_13699.thm1Limit_add_finset`,
  `Papers.arxiv_2311_13699.thm1Limit_add_of_disjoint_finite`:
  additivity `z_{χ_A} + z_{χ_B} = z_{χ_{A ∪ B}}` for disjoint `A, B ⊆ ℕ` with `B` finite.
- `Papers.arxiv_2311_13699.theoremOne_claim`,
  `Papers.arxiv_2311_13699.theoremOne_of_structure`,
  `Papers.arxiv_2311_13699.theoremOne`:
  the exponential measure bound $P(z_{r'} < z_r \wedge |z_r - z_{r'}| < y_n) < 2^{-k}$ and the
  nonexistence of continuous models of `peanoTheory` on perfect Polish spaces.
- `Papers.arxiv_2311_13699.not_topological_peano_baireSpace`,
  `Papers.arxiv_2311_13699.not_topological_peano_realSeq`,
  `Papers.arxiv_2311_13699.nat_discrete_polish_peano_witness`,
  `Papers.arxiv_2311_13699.nnreal_perfect_polish_semiring_witness`:
  negative answers for `ℕ → ℕ` and `ℕ → ℝ`, and sharpness witnesses on discrete `ℕ` and `ℝ≥0`.

## Source correspondence

- `main.tex` (`arXiv:2311.13699v1`), lines 23--24 (Question on Baire
  space and `ℝ^ω`), lines 44--67 (Theorem 1 statement, Borelness of `<`, recursive construction of
  `x_n`, `y_n`, `z_r`, and finite-union additivity), and lines 72--98 (Claim and Kolmogorov
  zero-one contradiction).

## Formalization Notes

None. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_13699

open Filter Function MeasureTheory ProbabilityTheory Set FirstOrder FirstOrder.Arithmetic
open scoped ENNReal NNReal Topology

/-! ### 1. Borelness of Order under Continuous Addition -/

section BorelOrderFromContinuousAdd

/-- In a Polish canonically ordered discrete semiring with continuous addition, the order graph
`{p : M × M | p.1 ≤ p.2}` is Borel measurable by Suslin's theorem. -/
theorem measurableSet_le_of_continuousAdd (M : Type*) [TopologicalSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M] [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] [SuccAddOrder M] [ContinuousAdd M] :
    MeasurableSet {p : M × M | p.1 ≤ p.2} := by
  have hnomax : NoMaxOrder M := ⟨fun a ↦ ⟨a + 1, lt_add_of_pos_right a zero_lt_one⟩⟩
  let S₁ : Set ((M × M) × M) := {q | q.1.1 + q.2 = q.1.2}
  have hS₁_closed : IsClosed S₁ := isClosed_eq
    ((continuous_fst.comp continuous_fst).add continuous_snd) (continuous_snd.comp continuous_fst)
  have hle_eq : {p : M × M | p.1 ≤ p.2} = Prod.fst '' S₁ := by
    ext ⟨x, y⟩; simp only [mem_ofPred_eq, mem_image, Prod.exists, S₁]
    exact ⟨fun hxy ↦ let ⟨z, hz⟩ := exists_add_of_le hxy; ⟨x, y, z, hz.symm, rfl⟩,
      by rintro ⟨x', y', z, hsum, ⟨rfl, rfl⟩⟩; rw [← hsum]; exact le_self_add⟩
  have hle_ana : AnalyticSet {p : M × M | p.1 ≤ p.2} :=
    hle_eq ▸ hS₁_closed.analyticSet.image_of_continuous continuous_fst
  let S₂ : Set ((M × M) × M) := {q | (q.1.2 + 1) + q.2 = q.1.1}
  have hS₂_closed : IsClosed S₂ := isClosed_eq
    (((continuous_snd.comp continuous_fst).add continuous_const).add continuous_snd)
    (continuous_fst.comp continuous_fst)
  have hcompl_eq : {p : M × M | p.1 ≤ p.2}ᶜ = Prod.fst '' S₂ := by
    ext ⟨x, y⟩; simp only [mem_compl_iff, mem_ofPred_eq, not_le, mem_image, Prod.exists, S₂]
    constructor
    · intro hyx
      obtain ⟨z, rfl⟩ := exists_add_of_le (Order.add_one_le_iff.mpr hyx)
      exact ⟨(y + 1) + z, y, z, rfl, rfl⟩
    · rintro ⟨x', y', z, hsum, ⟨rfl, rfl⟩⟩
      rw [← hsum]; exact Order.add_one_le_iff.mp le_self_add
  have hcompl_ana : AnalyticSet {p : M × M | p.1 ≤ p.2}ᶜ :=
    hcompl_eq ▸ hS₂_closed.analyticSet.image_of_continuous continuous_fst
  exact hle_ana.measurableSet_of_compl hcompl_ana

/-- In a Polish canonically ordered discrete semiring with continuous addition, the strict order
`{p : M × M | p.1 < p.2}` is Borel measurable. -/
theorem measurableSet_lt_of_continuousAdd (M : Type*) [TopologicalSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M] [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] [SuccAddOrder M] [ContinuousAdd M] :
    MeasurableSet {p : M × M | p.1 < p.2} := by
  have hlt_eq : {p : M × M | p.1 < p.2} = Prod.swap ⁻¹' {p : M × M | p.1 ≤ p.2}ᶜ := by
    ext ⟨x, y⟩; simp [not_le]
  rw [hlt_eq]
  exact measurable_swap (measurableSet_le_of_continuousAdd M).compl

end BorelOrderFromContinuousAdd

/-! ### 2. Base Sequence `x_n > 5` Converging to `0` in Perfect Metric Models -/

section BaseSeq

private lemma eq_natCast_of_le_natCast {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] [SuccAddOrder M] :
    ∀ (k : ℕ) {x : M}, x ≤ (k : M) → ∃ m ≤ k, x = (m : M)
  | 0, x, hx => by
    rw [Nat.cast_zero] at hx
    exact ⟨0, le_rfl, by simpa using le_antisymm hx zero_le⟩
  | k + 1, x, hx => by
    have hnomax : NoMaxOrder M := ⟨fun a ↦ ⟨a + 1, lt_add_of_pos_right a zero_lt_one⟩⟩
    by_cases hxk : x ≤ (k : M)
    · obtain ⟨m, hmk, rfl⟩ := eq_natCast_of_le_natCast k hxk
      exact ⟨m, Nat.le_succ_of_le hmk, rfl⟩
    · have hge : (k : M) + 1 ≤ x := Order.add_one_le_iff.mpr (lt_of_not_ge hxk)
      rw [Nat.cast_succ] at hx
      exact ⟨k + 1, le_rfl, by simpa [Nat.cast_succ] using le_antisymm hx hge⟩

private lemma finite_Iic_natCast {M : Type*} [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] [SuccAddOrder M] (k : ℕ) :
    {x : M | x ≤ (k : M)}.Finite :=
  ((Set.finite_Iic k).image (Nat.cast : ℕ → M)).subset fun _ hx ↦
    let ⟨m, hmk, hxm⟩ := eq_natCast_of_le_natCast k hx; ⟨m, hmk, hxm.symm⟩

variable (M : Type*) [MetricSpace M] [PerfectSpace M] [CommSemiring M] [LinearOrder M]
  [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] [SuccAddOrder M]

/-- In a perfect metric canonically ordered discrete semiring, every open ball of radius
`1 / (n + 1)` around `0` contains an element strictly greater than `5`. -/
theorem exists_gt_five_dist_zero_lt (n : ℕ) :
    ∃ x : M, (5 : M) < x ∧ dist (0 : M) x < 1 / ((n : ℝ) + 1) := by
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hr : 0 < r := one_div_pos.mpr (by positivity)
  by_contra hall; push Not at hall
  have hsub : Metric.ball (0 : M) r ⊆ {x : M | x ≤ (5 : M)} := fun x hx ↦ by
    by_contra hgt
    have hd : dist (0 : M) x < r := by simpa [Metric.mem_ball, dist_comm] using hx
    exact not_le_of_gt hd (hall x (lt_of_not_ge hgt))
  have hpunct_closed : IsClosed (Metric.ball (0 : M) r \ ({0} : Set M)) :=
    ((finite_Iic_natCast (M := M) 5).subset hsub).sdiff.isClosed
  have h0_nhds : Metric.ball (0 : M) r ∩ (Metric.ball (0 : M) r \ ({0} : Set M))ᶜ ∈ 𝓝 (0 : M) :=
    Filter.inter_mem (Metric.ball_mem_nhds 0 hr)
      (hpunct_closed.isOpen_compl.mem_nhds fun hmem ↦ hmem.2 rfl)
  have hempty_eq :
      (Metric.ball (0 : M) r ∩ (Metric.ball (0 : M) r \ ({0} : Set M))ᶜ) ∩ ({0} : Set M)ᶜ = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff, mem_singleton_iff,
      mem_empty_iff_false, iff_false]
    tauto
  exact Filter.empty_notMem (𝓝[≠] (0 : M))
    (hempty_eq ▸ mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨_, h0_nhds, Subset.rfl⟩)

/-- Chosen base sequence `x_n > 5` with `dist 0 x_n < 1 / (n + 1)` in a perfect metric
canonically ordered discrete semiring. -/
noncomputable def thm1BaseSeq (n : ℕ) : M :=
  (exists_gt_five_dist_zero_lt M n).choose

/-- Definitional unfolding of `thm1BaseSeq`. -/
theorem thm1BaseSeq_def (n : ℕ) :
    thm1BaseSeq M n = (exists_gt_five_dist_zero_lt M n).choose := by rfl

/-- Every term of `thm1BaseSeq M` strictly exceeds `5`. -/
theorem five_lt_thm1BaseSeq (n : ℕ) : (5 : M) < thm1BaseSeq M n :=
  (exists_gt_five_dist_zero_lt M n).choose_spec.1

/-- Metric bound `dist 0 (thm1BaseSeq M n) < 1 / (n + 1)`. -/
theorem dist_zero_thm1BaseSeq_lt (n : ℕ) : dist (0 : M) (thm1BaseSeq M n) < 1 / ((n : ℝ) + 1) :=
  (exists_gt_five_dist_zero_lt M n).choose_spec.2

/-- For `n ≥ 1`, `dist 0 (thm1BaseSeq M n) < 1 / n`. -/
theorem dist_zero_thm1BaseSeq_lt_inv {n : ℕ} (hn : 1 ≤ n) :
    dist (0 : M) (thm1BaseSeq M n) < 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  exact (dist_zero_thm1BaseSeq_lt M n).trans (one_div_lt_one_div_of_lt hn_pos (by linarith))

/-- The base sequence `thm1BaseSeq M` converges to `0` as `n → ∞`. -/
theorem tendsto_thm1BaseSeq_zero : Tendsto (thm1BaseSeq M) atTop (𝓝 0) := by
  refine tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [dist_comm]; exact (dist_zero_thm1BaseSeq_lt M n).le

end BaseSeq

/-! ### 3. Recursive Sequence `y_0 = x_0`, `y_{n+1} = x_k * y_n` with Least `k`, and Limit `z_r` -/

section IndicatorBool

/-- Characteristic sequence `χ_A : ℕ → Bool` of a subset `A : Set ℕ`. -/
noncomputable def indicatorBool (A : Set ℕ) (n : ℕ) : Bool := by
  classical
  exact decide (n ∈ A)

/-- Definitional unfolding of `indicatorBool`. -/
theorem indicatorBool_def (A : Set ℕ) (n : ℕ) :
    indicatorBool A n = @decide (n ∈ A) (Classical.propDecidable _) := by rfl

/-- `indicatorBool A n = true` if and only if `n ∈ A`. -/
@[simp, grind =]
theorem indicatorBool_eq_true_iff {A : Set ℕ} {n : ℕ} :
    indicatorBool A n = true ↔ n ∈ A := by
  rw [indicatorBool_def]; exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- `indicatorBool A n = false` if and only if `n ∉ A`. -/
@[simp, grind =]
theorem indicatorBool_eq_false_iff {A : Set ℕ} {n : ℕ} :
    indicatorBool A n = false ↔ n ∉ A := by
  rw [indicatorBool_def]; exact @decide_eq_false_iff_not _ (Classical.propDecidable _)

/-- On `(B : Set ℕ)` for `B : Finset ℕ`, `indicatorBool` agrees with `decide (· ∈ B)`. -/
@[simp, grind =]
theorem indicatorBool_coe_finset (B : Finset ℕ) :
    indicatorBool (B : Set ℕ) = fun n ↦ decide (n ∈ B) := by
  ext n; by_cases hn : n ∈ B <;> simp [hn]

end IndicatorBool

section RecursiveCantorSeq

variable (M : Type*) [MetricSpace M] [PerfectSpace M] [CommSemiring M] [LinearOrder M]
  [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] [SuccAddOrder M]

/-- Step condition for the recursive definition of `thm1Seq`: at stage `n`, index `k` ensures that
adding `thm1BaseSeq M k * y n` perturbs every subset sum over `Finset.range (n + 1)` by less than
`5⁻¹ ^ (n + 1)` times every nonzero pairwise subset-sum distance on `Finset.range (n + 1)`. -/
def thm1StepPred (y : ℕ → M) (n k : ℕ) : Prop :=
  ∀ S T U : Finset ℕ, S ⊆ Finset.range (n + 1) → T ⊆ Finset.range (n + 1) →
    U ⊆ Finset.range (n + 1) → T ≠ U →
    dist (∑ i ∈ S, y i) (∑ i ∈ S, y i + thm1BaseSeq M k * y n) <
      (5 : ℝ)⁻¹ ^ (n + 1) * dist (∑ i ∈ T, y i) (∑ i ∈ U, y i)

/-- Definitional unfolding of `thm1StepPred`. -/
theorem thm1StepPred_def (y : ℕ → M) (n k : ℕ) :
    thm1StepPred M y n k =
      (∀ S T U : Finset ℕ, S ⊆ Finset.range (n + 1) → T ⊆ Finset.range (n + 1) →
        U ⊆ Finset.range (n + 1) → T ≠ U →
        dist (∑ i ∈ S, y i) (∑ i ∈ S, y i + thm1BaseSeq M k * y n) <
          (5 : ℝ)⁻¹ ^ (n + 1) * dist (∑ i ∈ T, y i) (∑ i ∈ U, y i)) := by rfl

/-- Equivalence characterization of `thm1StepPred`. -/
@[simp, grind =]
theorem thm1StepPred_iff {y : ℕ → M} {n k : ℕ} :
    thm1StepPred M y n k ↔
      ∀ S T U : Finset ℕ, S ⊆ Finset.range (n + 1) → T ⊆ Finset.range (n + 1) →
        U ⊆ Finset.range (n + 1) → T ≠ U →
        dist (∑ i ∈ S, y i) (∑ i ∈ S, y i + thm1BaseSeq M k * y n) <
          (5 : ℝ)⁻¹ ^ (n + 1) * dist (∑ i ∈ T, y i) (∑ i ∈ U, y i) := by rfl

private lemma thm1StepPred_congr {y₁ y₂ : ℕ → M} {n k : ℕ} (h : ∀ i ≤ n, y₁ i = y₂ i) :
    thm1StepPred M y₁ n k ↔ thm1StepPred M y₂ n k := by
  have hsum : ∀ A : Finset ℕ, A ⊆ Finset.range (n + 1) → ∑ i ∈ A, y₁ i = ∑ i ∈ A, y₂ i :=
    fun A hA ↦ Finset.sum_congr rfl fun i hi ↦
      h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hA hi)))
  simp only [thm1StepPred_iff]
  refine forall_congr' fun S ↦ forall_congr' fun T ↦ forall_congr' fun U ↦
    imp_congr_right fun hS ↦ imp_congr_right fun hT ↦ imp_congr_right fun hU ↦
      imp_congr_right fun _ ↦ ?_
  rw [hsum S hS, hsum T hT, hsum U hU, h n le_rfl]

/-- Least index `k` satisfying `thm1StepPred M y n k` when one exists (defaulting to `0`
otherwise). -/
noncomputable def thm1StepIdx (y : ℕ → M) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, thm1StepPred M y n k then Nat.find h else 0

/-- Definitional unfolding of `thm1StepIdx`. -/
theorem thm1StepIdx_def (y : ℕ → M) (n : ℕ) :
    thm1StepIdx M y n =
      @dite ℕ (∃ k : ℕ, thm1StepPred M y n k) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := by rfl

private noncomputable def thm1Prefix : ℕ → ℕ → M
  | 0 => fun _ ↦ thm1BaseSeq M 0
  | n + 1 =>
    let prev := thm1Prefix n
    let k := thm1StepIdx M prev n
    fun i ↦ if i = n + 1 then thm1BaseSeq M k * prev n else prev i

private lemma thm1Prefix_eq_of_le {i n m : ℕ} (hin : i ≤ n) (hnm : n ≤ m) :
    thm1Prefix M m i = thm1Prefix M n i := by
  induction m with
  | zero => obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hnm; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · rfl
    · have hne : i ≠ m + 1 := by omega
      simp only [thm1Prefix, hne, ↓reduceIte]
      exact ih (Nat.le_of_lt_succ hlt)

/-- Recursively constructed super-quintupling sequence `y_0 = x_0`, `y_{n+1} = x_k * y_n` where `k`
is the least index satisfying `thm1StepPred`. -/
noncomputable def thm1Seq (n : ℕ) : M :=
  thm1Prefix M n n

/-- Definitional characterization of `thm1Seq M 0`. -/
@[simp, grind =]
theorem thm1Seq_zero : thm1Seq M 0 = thm1BaseSeq M 0 := by rfl

/-- Recursive equation for `thm1Seq M (n + 1)` in terms of `thm1StepIdx M (thm1Seq M) n`. -/
theorem thm1Seq_succ (n : ℕ) :
    thm1Seq M (n + 1) = thm1BaseSeq M (thm1StepIdx M (thm1Seq M) n) * thm1Seq M n := by
  have hagree : ∀ i ≤ n, thm1Prefix M n i = thm1Seq M i :=
    fun i hi ↦ thm1Prefix_eq_of_le M le_rfl hi
  have hidx : thm1StepIdx M (thm1Prefix M n) n = thm1StepIdx M (thm1Seq M) n := by
    let F : (ℕ → Prop) → ℕ := fun p ↦
      @dite ℕ (∃ k : ℕ, p k) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred p) h) (fun _ ↦ 0)
    have heq : thm1StepPred M (thm1Prefix M n) n = thm1StepPred M (thm1Seq M) n :=
      funext fun k ↦ propext (thm1StepPred_congr M hagree)
    exact congrArg F heq
  simp only [thm1Seq, thm1Prefix, ↓reduceIte, hidx]

/-- Base inequality `5 < thm1Seq M 0`. -/
theorem five_lt_thm1Seq_zero : (5 : M) < thm1Seq M 0 := by
  rw [thm1Seq_zero]; exact five_lt_thm1BaseSeq M 0

/-- Positivity `0 < thm1Seq M 0`. -/
theorem thm1Seq_zero_pos : (0 : M) < thm1Seq M 0 :=
  (by norm_num : (0 : M) < 5).trans (five_lt_thm1Seq_zero M)

/-- Super-quintupling growth `5 * thm1Seq M n < thm1Seq M (n + 1)` for every `n : ℕ`. -/
theorem five_mul_thm1Seq_lt (n : ℕ) : (5 : M) * thm1Seq M n < thm1Seq M (n + 1) := by
  have hpos : ∀ m : ℕ, (0 : M) < thm1Seq M m := by
    intro m; induction m with
    | zero => exact thm1Seq_zero_pos M
    | succ m ih =>
      rw [thm1Seq_succ]
      exact mul_pos ((by norm_num : (0 : M) < 5).trans (five_lt_thm1BaseSeq M _)) ih
  rw [thm1Seq_succ]
  exact mul_lt_mul_of_pos_right (five_lt_thm1BaseSeq M _) (hpos n)

/-- Positivity `0 < thm1Seq M n` for all `n : ℕ`. -/
theorem thm1Seq_pos (n : ℕ) : (0 : M) < thm1Seq M n :=
  pos_of_five_mul_lt (thm1Seq_zero_pos M) (five_mul_thm1Seq_lt M) n

/-- Existence of a valid index `k` satisfying `thm1StepPred M y n k` for any prefix `y` satisfying
`0 < y 0` and `5 * y i < y (i + 1)` for `i < n`, whenever `+` and `*` are continuous. -/
theorem exists_thm1StepPred_of_prefix [ContinuousAdd M] [ContinuousMul M] {y : ℕ → M} {n : ℕ}
    (hy0 : 0 < y 0) (hy5 : ∀ i < n, (5 : M) * y i < y (i + 1)) :
    ∃ k : ℕ, thm1StepPred M y n k := by
  have hpos_prefix : ∀ i ≤ n, 0 < y i := by
    intro i hi; induction i with
    | zero => exact hy0
    | succ i ih => exact (mul_pos (by norm_num) (ih (by omega))).trans (hy5 i (by omega))
  let yExt : ℕ → M := fun i ↦ if i ≤ n then y i else (6 : M) ^ (i - n) * y n
  have hyExt0 : 0 < yExt 0 := by simpa [yExt] using hy0
  have hyExt5 : ∀ m : ℕ, (5 : M) * yExt m < yExt (m + 1) := by
    intro m
    by_cases hm : m < n
    · have hm1 : m + 1 ≤ n := hm
      simpa [yExt, hm.le, hm1] using hy5 m hm
    · rcases eq_or_lt_of_le (Nat.le_of_not_lt hm) with hmn | hgt
      · subst hmn
        have hn1 : ¬ (n + 1 ≤ n) := by omega
        simp only [yExt, le_rfl, hn1, ↓reduceIte, Nat.add_sub_cancel_left, pow_one]
        exact mul_lt_mul_of_pos_right (by norm_num : (5 : M) < 6) (hpos_prefix n le_rfl)
      · have hmle : ¬ (m ≤ n) := by omega
        have hm1le : ¬ (m + 1 ≤ n) := by omega
        have hsub : m + 1 - n = (m - n) + 1 := by omega
        simp only [yExt, hmle, hm1le, ↓reduceIte, hsub, _root_.pow_succ', mul_assoc]
        exact mul_lt_mul_of_pos_right (by norm_num : (5 : M) < 6)
          (mul_pos (pow_pos (by norm_num : (0 : M) < 6) _) (hpos_prefix n le_rfl))
  have hsum_eq : ∀ A : Finset ℕ, A ⊆ Finset.range (n + 1) → ∑ i ∈ A, y i = ∑ i ∈ A, yExt i :=
    fun A hA ↦ Finset.sum_congr rfl fun i hi ↦ by
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hA hi))
      simp [yExt, hle]
  let P : Finset (Finset ℕ) := (Finset.range (n + 1)).powerset
  have hev_triple : ∀ S ∈ P, ∀ T ∈ P, ∀ U ∈ P,
      ∀ᶠ k in atTop, T ≠ U →
        dist (∑ i ∈ S, y i) (∑ i ∈ S, y i + thm1BaseSeq M k * y n) <
          (5 : ℝ)⁻¹ ^ (n + 1) * dist (∑ i ∈ T, y i) (∑ i ∈ U, y i) := by
    intro S _ T hT U hU
    by_cases hTU : T = U
    · exact Filter.Eventually.of_forall fun _ hne ↦ (hne hTU).elim
    · have hne_sum : ∑ i ∈ T, y i ≠ ∑ i ∈ U, y i := by
        rw [hsum_eq T (Finset.mem_powerset.mp hT), hsum_eq U (Finset.mem_powerset.mp hU)]
        simpa using sum_ne_of_five_mul_lt hyExt0 hyExt5 0 hTU
      have hrhs_pos : 0 < (5 : ℝ)⁻¹ ^ (n + 1) * dist (∑ i ∈ T, y i) (∑ i ∈ U, y i) :=
        mul_pos (pow_pos (by norm_num) _) (dist_pos.mpr hne_sum)
      have hmul_tend : Tendsto (fun k ↦ thm1BaseSeq M k * y n) atTop (𝓝 0) := by
        simpa [zero_mul] using (tendsto_thm1BaseSeq_zero M).mul_const (y n)
      have hadd_tend :
          Tendsto (fun k ↦ ∑ i ∈ S, y i + thm1BaseSeq M k * y n) atTop (𝓝 (∑ i ∈ S, y i)) := by
        simpa [add_zero] using tendsto_const_nhds.add hmul_tend
      have hdist_tend :
          Tendsto (fun k ↦ dist (∑ i ∈ S, y i) (∑ i ∈ S, y i + thm1BaseSeq M k * y n))
            atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := ∑ i ∈ S, y i)).dist hadd_tend
        rwa [dist_self] at h
      filter_upwards [(tendsto_order.mp hdist_tend).2 _ hrhs_pos] with k hk _
      exact hk
  have hev_all : ∀ᶠ k in atTop, ∀ S ∈ P, ∀ T ∈ P, ∀ U ∈ P, T ≠ U →
      dist (∑ i ∈ S, y i) (∑ i ∈ S, y i + thm1BaseSeq M k * y n) <
        (5 : ℝ)⁻¹ ^ (n + 1) * dist (∑ i ∈ T, y i) (∑ i ∈ U, y i) := by
    rw [Filter.eventually_all_finset]; intro S hS
    rw [Filter.eventually_all_finset]; intro T hT
    rw [Filter.eventually_all_finset]; intro U hU
    exact hev_triple S hS T hT U hU
  obtain ⟨k, hk⟩ := hev_all.exists
  exact ⟨k, fun S T U hS hT hU hTU ↦ hk S (Finset.mem_powerset.mpr hS)
    T (Finset.mem_powerset.mpr hT) U (Finset.mem_powerset.mpr hU) hTU⟩

/-- Existence of a valid step index `k` at every stage `n` along `thm1Seq M`. -/
theorem exists_thm1StepPred [ContinuousAdd M] [ContinuousMul M] (n : ℕ) :
    ∃ k : ℕ, thm1StepPred M (thm1Seq M) n k :=
  exists_thm1StepPred_of_prefix M (thm1Seq_zero_pos M) fun i _ ↦ five_mul_thm1Seq_lt M i

/-- `thm1StepIdx M (thm1Seq M) n` satisfies `thm1StepPred M (thm1Seq M) n`. -/
theorem thm1StepPred_thm1StepIdx [ContinuousAdd M] [ContinuousMul M] (n : ℕ) :
    thm1StepPred M (thm1Seq M) n (thm1StepIdx M (thm1Seq M) n) := by
  classical
  rw [thm1StepIdx_def]; split_ifs with h
  · exact @Nat.find_spec _ (Classical.decPred _) h
  · exact (h (exists_thm1StepPred M n)).elim

/-- Minimality of the chosen index: `thm1StepIdx M (thm1Seq M) n` is the least `k` satisfying
`thm1StepPred M (thm1Seq M) n k`. -/
theorem thm1StepIdx_le_of_thm1StepPred {n k : ℕ}
    (hk : thm1StepPred M (thm1Seq M) n k) :
    thm1StepIdx M (thm1Seq M) n ≤ k := by
  classical
  rw [thm1StepIdx_def]; split_ifs with h
  · exact @Nat.find_min' _ (Classical.decPred _) h k hk
  · exact (h ⟨k, hk⟩).elim

/-- The sequence `thm1Seq M` satisfies `addBoundHyp 0 (thm1Seq M)`. -/
theorem addBoundHyp_thm1Seq [ContinuousAdd M] [ContinuousMul M] :
    addBoundHyp (0 : M) (thm1Seq M) := by
  rw [addBoundHyp_iff]
  intro m hm S T U hS hT hU hTU
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simpa only [zero_add, ← thm1Seq_succ] using thm1StepPred_thm1StepIdx M n S T U hS hT hU hTU

/-- Cantor-series limit `z_r = lim_N ∑_{r n = true, n < N} thm1Seq M n` for `r : ℕ → Bool`. -/
noncomputable def thm1Limit (r : ℕ → Bool) : M :=
  addSeriesLimit 0 (thm1Seq M) r

/-- Definitional unfolding of `thm1Limit`. -/
theorem thm1Limit_def (r : ℕ → Bool) : thm1Limit M r = addSeriesLimit 0 (thm1Seq M) r := by rfl

/-- For every `r : ℕ → Bool`, the partial sums `∑_{i < N, r i = true} thm1Seq M i` form a Cauchy
sequence. -/
theorem cauchySeq_thm1PartialSum [ContinuousAdd M] [ContinuousMul M] (r : ℕ → Bool) :
    CauchySeq (fun N ↦ ∑ i ∈ Finset.range N, if r i then thm1Seq M i else 0) := by
  simpa [addPartialSum_def] using cauchySeq_addPartialSum (addBoundHyp_thm1Seq M) r

/-- For every `r : ℕ → Bool`, the partial sums `∑_{i < N, r i = true} thm1Seq M i` converge to
`thm1Limit M r`. -/
theorem tendsto_thm1PartialSum [CompleteSpace M] [ContinuousAdd M] [ContinuousMul M]
    (r : ℕ → Bool) :
    Tendsto (fun N ↦ ∑ i ∈ Finset.range N, if r i then thm1Seq M i else 0) atTop
      (𝓝 (thm1Limit M r)) := by
  simpa [addPartialSum_def, thm1Limit_def] using tendsto_addPartialSum (addBoundHyp_thm1Seq M) r

/-- Injectivity of the Cantor-series map `r ↦ thm1Limit M r`. -/
theorem injective_thm1Limit [CompleteSpace M] [ContinuousAdd M] [ContinuousMul M] :
    Function.Injective (thm1Limit M) :=
  injective_addSeriesLimit (thm1Seq_zero_pos M) (five_mul_thm1Seq_lt M) (addBoundHyp_thm1Seq M)

/-- Evaluation of `thm1Limit M` on the characteristic sequence of a finite set `B : Finset ℕ`. -/
theorem thm1Limit_finset [CompleteSpace M] [ContinuousAdd M] [ContinuousMul M] (B : Finset ℕ) :
    thm1Limit M (fun n ↦ decide (n ∈ B)) = ∑ i ∈ B, thm1Seq M i := by
  have hzero : thm1Limit M (fun _ ↦ false) = 0 :=
    tendsto_nhds_unique (tendsto_thm1PartialSum M (fun _ ↦ false)) (by simp)
  have hunion := addSeriesLimit_union_finset (addBoundHyp_thm1Seq M)
    (B := B) (r := fun _ ↦ false) (fun _ _ ↦ rfl)
  have hfun : (fun i ↦ if i ∈ B then true else false) = fun n ↦ decide (n ∈ B) := by
    ext n; by_cases hn : n ∈ B <;> simp [hn]
  rw [← hfun]
  change addSeriesLimit 0 (thm1Seq M) (fun i ↦ if i ∈ B then true else false) = _
  rw [hunion]
  change thm1Limit M (fun _ ↦ false) + ∑ i ∈ B, thm1Seq M i = _
  rw [hzero, zero_add]

/-- Finite-union additivity `z_{χ_A} + z_{χ_B} = z_{χ_{A ∪ B}}` for `A : Set ℕ` and `B : Finset ℕ`
with `Disjoint A (B : Set ℕ)`. -/
theorem thm1Limit_add_finset [CompleteSpace M] [ContinuousAdd M] [ContinuousMul M]
    {A : Set ℕ} {B : Finset ℕ} (hAB : Disjoint A (B : Set ℕ)) :
    thm1Limit M (indicatorBool A) + thm1Limit M (fun n ↦ decide (n ∈ B)) =
      thm1Limit M (indicatorBool (A ∪ (B : Set ℕ))) := by
  have hrA : ∀ i ∈ B, indicatorBool A i = false := fun i hi ↦
    indicatorBool_eq_false_iff.mpr (Set.disjoint_right.mp hAB hi)
  have hunion := addSeriesLimit_union_finset (addBoundHyp_thm1Seq M) hrA
  have hfun : (fun i ↦ if i ∈ B then true else indicatorBool A i) =
      indicatorBool (A ∪ (B : Set ℕ)) := by
    ext n; rw [Bool.eq_iff_iff]; by_cases hnB : n ∈ B <;> simp [hnB]
  rw [thm1Limit_finset M B]
  change addSeriesLimit 0 (thm1Seq M) (indicatorBool A) + ∑ i ∈ B, thm1Seq M i =
    addSeriesLimit 0 (thm1Seq M) (indicatorBool (A ∪ (B : Set ℕ)))
  rw [← hunion, hfun]

/-- Finite-union additivity `z_{χ_A} + z_{χ_B} = z_{χ_{A ∪ B}}` for disjoint subsets `A, B ⊆ ℕ`
with `B` finite. -/
theorem thm1Limit_add_of_disjoint_finite [CompleteSpace M] [ContinuousAdd M] [ContinuousMul M]
    {A B : Set ℕ} (hAB : Disjoint A B) (hB : B.Finite) :
    thm1Limit M (indicatorBool A) + thm1Limit M (indicatorBool B) =
      thm1Limit M (indicatorBool (A ∪ B)) := by
  have hB_eq : indicatorBool B = fun n ↦ decide (n ∈ hB.toFinset) := by
    conv_lhs => rw [← hB.coe_toFinset, indicatorBool_coe_finset]
  have hAB' : Disjoint A (hB.toFinset : Set ℕ) := by simpa using hAB
  simpa only [hB.coe_toFinset, ← hB_eq] using thm1Limit_add_finset M hAB'

/-- Symmetry identity $P(z_{r'} < z_r) = 1/2$ for `thm1Limit`. -/
theorem fairCoinMeasure_thm1Limit_lt_eq_half [CompleteSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] [ContinuousAdd M] [ContinuousMul M] :
    fairCoinMeasure {r | thm1Limit M (bitFlip r) < thm1Limit M r} = (2 : ℝ≥0∞)⁻¹ :=
  fairCoinMeasure_addSeriesLimit_lt_eq_half (thm1Seq_zero_pos M) (five_mul_thm1Seq_lt M)
    (addBoundHyp_thm1Seq M) (measurableSet_lt_of_continuousAdd M)

end RecursiveCantorSeq

/-! ### 4. Exponential Measure Bound, Impossibility Theorem, Corollaries, and Sharpness -/

section MainTheoremAndCorollaries

/-- Exponential tail-separation bound: for every `n` and `k`, the fair-coin probability that
`z_{r'} < z_r` and `|z_r - z_{r'}| < y_n` is strictly less than `2⁻¹ ^ k`. -/
theorem theoremOne_claim (M : Type*) [MetricSpace M] [CompleteSpace M]
    [SecondCountableTopology M] [PerfectSpace M] [MeasurableSpace M] [BorelSpace M]
    [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] [CanonicallyOrderedAdd M]
    [SuccAddOrder M] [ContinuousAdd M] [ContinuousMul M] (n k : ℕ) :
    fairCoinMeasure {r | thm1Limit M (bitFlip r) < thm1Limit M r ∧
      arithAbsDiff (thm1Limit M r) (thm1Limit M (bitFlip r)) < thm1Seq M n} <
      (2 : ℝ≥0∞)⁻¹ ^ k :=
  fairCoinMeasure_add_claim (thm1Seq_zero_pos M) (five_mul_thm1Seq_lt M)
    (addBoundHyp_thm1Seq M) (measurableSet_lt_of_continuousAdd M) n k

/-- No perfect Polish canonically ordered discrete semiring admits continuous addition and
multiplication. -/
theorem false_of_perfect_polish_discreteOrderedSemiring (M : Type*) [TopologicalSpace M]
    [PolishSpace M] [PerfectSpace M] [CommSemiring M] [LinearOrder M]
    [IsStrictOrderedRing M] [CanonicallyOrderedAdd M] [SuccAddOrder M]
    [ContinuousAdd M] [ContinuousMul M] : False := by
  let mMet : TopologicalSpace.UpgradedIsCompletelyMetrizableSpace M :=
    TopologicalSpace.upgradeIsCompletelyMetrizable M
  let mMeas : MeasurableSpace M := borel M
  have hborel : BorelSpace M := ⟨rfl⟩
  exact false_of_addCantorSeries (thm1Seq_zero_pos M) (five_mul_thm1Seq_lt M)
    (addBoundHyp_thm1Seq M) (measurableSet_lt_of_continuousAdd M)

/-- Structure-level impossibility of a model of `peanoTheory` on a perfect Polish space with
continuous addition and multiplication operations. -/
theorem theoremOne_of_structure (M : Type*) [TopologicalSpace M] [PolishSpace M]
    [PerfectSpace M] [Language.arithmetic.Structure M] [M ⊨ peanoTheory]
    (hadd : Continuous fun p : M × M ↦
      Language.Structure.funMap (L := Language.arithmetic) addFunc ![p.1, p.2])
    (hmul : Continuous fun p : M × M ↦
      Language.Structure.funMap (L := Language.arithmetic) mulFunc ![p.1, p.2]) : False := by
  let mSemi : CommSemiring M := commSemiringOfPaMinus M
  let mOrd : LinearOrder M := linearOrderOfPaMinus M
  have hsor : IsStrictOrderedRing M := isStrictOrderedRingOfPaMinus M
  have hcanon : CanonicallyOrderedAdd M := canonicallyOrderedAddOfPaMinus M
  let mSucc : SuccAddOrder M := succAddOrderOfPaMinus M
  have hcadd : ContinuousAdd M := ⟨hadd⟩
  have hcmul : ContinuousMul M := ⟨hmul⟩
  exact false_of_perfect_polish_discreteOrderedSemiring M

/-- There is no model of first-order Peano arithmetic on a perfect Polish space whose addition and
multiplication are continuous. -/
theorem theoremOne (M : Type*) [TopologicalSpace M] [PolishSpace M] [PerfectSpace M]
    [Zero M] [One M] [Add M] [Mul M] [LE M] [CompatibleArithmetic M]
    [M ⊨ peanoTheory] [ContinuousAdd M] [ContinuousMul M] : False := by
  refine theoremOne_of_structure M ?_ ?_
  · have heq :
        (fun p : M × M ↦
          Language.Structure.funMap (L := Language.arithmetic) addFunc ![p.1, p.2]) =
          fun p : M × M ↦ p.1 + p.2 :=
      funext fun p ↦ CompatibleArithmetic.funMap_add ![p.1, p.2]
    rw [heq]; exact continuous_add
  · have heq :
        (fun p : M × M ↦
          Language.Structure.funMap (L := Language.arithmetic) mulFunc ![p.1, p.2]) =
          fun p : M × M ↦ p.1 * p.2 :=
      funext fun p ↦ CompatibleArithmetic.funMap_mul ![p.1, p.2]
    rw [heq]; exact continuous_mul

/-- Baire space `ℕ → ℕ` does not support any topological model of `peanoTheory`. -/
theorem not_topological_peano_baireSpace :
    ¬ ∃ (_ : Language.arithmetic.Structure (ℕ → ℕ)),
      ((ℕ → ℕ) ⊨ peanoTheory) ∧
      Continuous (fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦
        Language.Structure.funMap (L := Language.arithmetic) addFunc ![p.1, p.2]) ∧
      Continuous (fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦
        Language.Structure.funMap (L := Language.arithmetic) mulFunc ![p.1, p.2]) := by
  rintro ⟨_, _, hadd, hmul⟩
  exact theoremOne_of_structure (ℕ → ℕ) hadd hmul

/-- Countable real product space `ℕ → ℝ` does not support any topological model of
`peanoTheory`. -/
theorem not_topological_peano_realSeq :
    ¬ ∃ (_ : Language.arithmetic.Structure (ℕ → ℝ)),
      ((ℕ → ℝ) ⊨ peanoTheory) ∧
      Continuous (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦
        Language.Structure.funMap (L := Language.arithmetic) addFunc ![p.1, p.2]) ∧
      Continuous (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦
        Language.Structure.funMap (L := Language.arithmetic) mulFunc ![p.1, p.2]) := by
  rintro ⟨_, _, hadd, hmul⟩
  exact theoremOne_of_structure (ℕ → ℝ) hadd hmul

/-- Sharpness of the `PerfectSpace` hypothesis: discrete `ℕ` is a Polish space modelling
`peanoTheory` with continuous addition and multiplication, while failing `PerfectSpace`. -/
theorem nat_discrete_polish_peano_witness :
    PolishSpace ℕ ∧ ContinuousAdd ℕ ∧ ContinuousMul ℕ ∧ (ℕ ⊨ peanoTheory) ∧
      ¬ PerfectSpace ℕ := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun hperf ↦ ?_⟩
  have hne : (𝓝[≠] (0 : ℕ)).NeBot := @PerfectSpace.not_isolated ℕ _ hperf 0
  have h0_nhds : ({0} : Set ℕ) ∈ 𝓝 (0 : ℕ) := (isOpen_discrete ({0} : Set ℕ)).mem_nhds rfl
  have hempty : (∅ : Set ℕ) ∈ 𝓝[≠] (0 : ℕ) := by
    have heq : ({0} : Set ℕ) ∩ ({0} : Set ℕ)ᶜ = ∅ := Set.inter_compl_self _
    exact heq ▸ mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨{0}, h0_nhds, Subset.rfl⟩
  exact Filter.empty_notMem (𝓝[≠] (0 : ℕ)) hempty

/-- Sharpness of the first-order discrete arithmetic hypothesis: `ℝ≥0` is a perfect Polish
canonically ordered strict ordered commutative semiring with continuous addition and
multiplication, while failing `paMinusTheory` and `peanoTheory`. -/
theorem nnreal_perfect_polish_semiring_witness :
    let _ : CompatibleArithmetic ℝ≥0 := compatibleArithmeticOf ℝ≥0
    PolishSpace ℝ≥0 ∧ PerfectSpace ℝ≥0 ∧ ContinuousAdd ℝ≥0 ∧ ContinuousMul ℝ≥0 ∧
      ¬ (ℝ≥0 ⊨ paMinusTheory) ∧ ¬ (ℝ≥0 ⊨ peanoTheory) := by
  let mCompat : CompatibleArithmetic ℝ≥0 := compatibleArithmeticOf ℝ≥0
  have hpolish : PolishSpace ℝ≥0 :=
    (IsClosed.isClosedEmbedding_subtypeVal isClosed_Ici).polishSpace
  have hperf : PerfectSpace ℝ≥0 := by
    refine ⟨preperfect_iff_nhds.mpr fun x _ U hU ↦ ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    let δ : ℝ≥0 := ⟨ε / 2, by positivity⟩
    have hδ : (δ : ℝ) = ε / 2 := rfl
    let y : ℝ≥0 := x + δ
    have hdist : dist y x < ε := by
      have hd : dist y x = ε / 2 := by
        rw [NNReal.dist_eq, show (y : ℝ) = (x : ℝ) + (δ : ℝ) from NNReal.coe_add x δ, hδ,
          add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
    have hy_ne : y ≠ x := fun heq ↦ by
      have h1 : (x : ℝ) + ε / 2 = x := by
        simpa [y, NNReal.coe_add, hδ] using congrArg NNReal.toReal heq
      linarith
    exact ⟨y, ⟨hball hdist, trivial⟩, hy_ne⟩
  have hnot_paMinus : ¬ (ℝ≥0 ⊨ paMinusTheory) := by
    intro hmod
    obtain ⟨_, _, ⟨hsucc⟩⟩ := (models_paMinusTheory_iff (M := ℝ≥0)).mp hmod
    let mSucc : SuccAddOrder ℝ≥0 := hsucc
    have hnomax : NoMaxOrder ℝ≥0 := ⟨fun a ↦ ⟨a + 1, lt_add_of_pos_right a zero_lt_one⟩⟩
    have h1 : (0 : ℝ≥0) + 1 ≤ (2⁻¹ : ℝ≥0) :=
      Order.add_one_le_iff.mpr (by norm_num : (0 : ℝ≥0) < 2⁻¹)
    simp at h1
  have hnot_peano : ¬ (ℝ≥0 ⊨ peanoTheory) := fun hpeano ↦
    hnot_paMinus (@instModelsPaMinusOfPeano ℝ≥0 _ hpeano)
  exact ⟨hpolish, hperf, inferInstance, inferInstance, hnot_paMinus, hnot_peano⟩

end MainTheoremAndCorollaries

end Papers.arxiv_2311_13699
