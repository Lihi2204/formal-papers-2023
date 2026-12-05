module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliot Glazer, "A Topological Tennenbaum
   Theorem", arXiv:2311.13699, https://arxiv.org/abs/2311.13699v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13699.BorelOrder
public import Papers.arxiv_2311_13699.AdditiveCantorSeries
public import Papers.arxiv_2311_13699.MultiplicativeCantorSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Topological Tennenbaum Theorem on Uncountable Polish Borel Models of Weak Arithmetic

This module formalizes Theorem 2, Corollary 1, Claim 1 (with Subclaims 1 and 2), Claim 2 (with
Subclaims 1 and 2), and the negative answer to Question 3.6 (part 3) of Enayat, Hamkins, and
Wcisło from Elliot Glazer's *A Topological Tennenbaum Theorem* (`arXiv:2311.13699v1`,
lines 23--24 and 111--326), together with a countable discrete sharpness witness on `ℕ`.

1. **Level embeddings and singleton indicator perturbations**:
   for `c ∉ countableCut M` in a Polish Borel model of `FirstOrder.Arithmetic.qIOpenTheory` with
   Borel `+` and `*`, Galvin's increasing Cantor embedding lemma yields lexicographically strictly
   increasing topological embeddings `levelEmbedding` ($f_n : 2^\omega \to X_n$) into
   `scaleLevelSet c n`, and the singleton indicators `singletonChar k` ($\chi_{\{k\}}$) converge
   pointwise to `0` while satisfying `0 <_{\mathrm{lex}} \chi_{\{k\}}`.
2. **Claim 1 and Corollary 1 under $\mathsf{Q} + \mathrm{IOpen}$**:
   using the differences `claimOneStep` ($h_{k,n} = f_n(\chi_{\{k\}}) - f_n(0)$), continuity of
   addition implies `m + h_{k,n} \to m` as `k \to \infty` for `m \ge c^2` (`claimOne_subclaimOne`),
   allowing recursive selection of least indices `claimOneIdx` ($k_n$) so that `claimOneSeq`
   ($y_n = h_{k_n,n}$) satisfies `y_{n+1} > 5 y_n` and `addBoundHyp (c ^ 2) y`, yielding
   `claimOne_subclaimTwo`, discontinuity of addition (`claimOne`), and `corollaryOne`.
3. **Claim 2 and Theorem 2 under $\mathsf{Q} + \mathrm{I}\Delta_0 + \mathsf{Exp}$**:
   using right-accumulation points of `s ↦ pow2 (f_n s)` (`exists_not_right_isolated_eval`) and
   differences `claimTwoStep` ($h_{k,n} = f_n(u_{k,n}) - f_n(t_n)$), continuity of multiplication
   implies `pow2 (m + h_{k,n}) \to pow2 m` for `m \ge c^2` (`claimTwo_subclaimOne`), allowing
   recursive selection of least indices `claimTwoIdx` ($k_n$) so that `claimTwoSeq`
   ($y_n = 2^{h_{k_n,n}}$) satisfies `y_{n+1} > y_n^5` and `mulBoundHyp (pow2 (c ^ 2)) y`,
   yielding `claimTwo_subclaimTwo`, discontinuity of multiplication (`claimTwo`), `theoremTwo`,
   and `not_topological_peano_of_uncountable_polish`.

## Main declarations

- `Papers.arxiv_2311_13699.levelEmbedding`, `Papers.arxiv_2311_13699.singletonChar`,
  `Papers.arxiv_2311_13699.tendsto_singletonChar`.
- `Papers.arxiv_2311_13699.claimOneStep`, `Papers.arxiv_2311_13699.claimOne_subclaimOne`,
  `Papers.arxiv_2311_13699.claimOneIdx`, `Papers.arxiv_2311_13699.claimOneSeq`,
  `Papers.arxiv_2311_13699.claimOneLimit`, `Papers.arxiv_2311_13699.claimOne_subclaimTwo`,
  `Papers.arxiv_2311_13699.claimOne`, `Papers.arxiv_2311_13699.corollaryOne`,
  `Papers.arxiv_2311_13699.corollaryOne_of_structure`.
- `Papers.arxiv_2311_13699.claimTwoStep`, `Papers.arxiv_2311_13699.claimTwo_subclaimOne`,
  `Papers.arxiv_2311_13699.claimTwo_subclaimOne_binaryExpOp`,
  `Papers.arxiv_2311_13699.claimTwoIdx`, `Papers.arxiv_2311_13699.claimTwoSeq`,
  `Papers.arxiv_2311_13699.claimTwoLimit`, `Papers.arxiv_2311_13699.claimTwo_subclaimTwo`,
  `Papers.arxiv_2311_13699.claimTwo`, `Papers.arxiv_2311_13699.theoremTwo`,
  `Papers.arxiv_2311_13699.theoremTwo_of_structure`,
  `Papers.arxiv_2311_13699.not_topological_peano_of_uncountable_polish`,
  `Papers.arxiv_2311_13699.nat_countable_polish_qIDelta0Exp_witness`.

## Source correspondence

- `main.tex` (`arXiv:2311.13699v1`), lines 23--24 (Question on
  uncountable Polish models of `PA`), lines 111--126 (Theorem 2 and Corollary 1), lines 161--243
  (level embeddings $f_n$, Claim 1, and Subclaims 1--2), and lines 246--326 (Claim 2 and
  Subclaims 1--2).

## Formalization Notes

None. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_13699

open Filter Function MeasureTheory ProbabilityTheory Set FirstOrder FirstOrder.Arithmetic
open scoped ENNReal Topology

/-! ### 1. Increasing Level Embeddings and Singleton Indicators -/

/-- Boolean singleton indicator `χ_{k} : ℕ → Bool` taking `true` solely at coordinate `k`. -/
def singletonChar (k : ℕ) : ℕ → Bool :=
  fun i ↦ decide (i = k)

/-- Definitional unfolding of `singletonChar`. -/
theorem singletonChar_def (k : ℕ) : singletonChar k = fun i ↦ decide (i = k) := by rfl

/-- Coordinate evaluation of `singletonChar`. -/
@[simp, grind =]
theorem singletonChar_apply (k i : ℕ) : singletonChar k i = decide (i = k) := by rfl

/-- Every singleton indicator `singletonChar k` is lexicographically strictly greater than the
constant-`false` sequence. -/
theorem toLex_zero_lt_singletonChar (k : ℕ) :
    toLex (fun _ : ℕ ↦ false) < toLex (singletonChar k) :=
  ⟨k, fun j hj ↦ by simp [singletonChar_apply, ne_of_lt hj], by simp [singletonChar_apply]⟩

/-- In the product topology on Cantor space `ℕ → Bool`, `singletonChar k` converges to the
constant-`false` sequence as `k → ∞`. -/
theorem tendsto_singletonChar :
    Tendsto singletonChar atTop (𝓝 (fun _ : ℕ ↦ false)) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_const_nhds.congr' <| by
    filter_upwards [Filter.eventually_gt_atTop i] with k hk
    simp [singletonChar_apply, ne_of_lt hk]

private noncomputable def recLeastIdxPrefix {α : Type*} (stepVal : ℕ → ℕ → α)
    (stepIdx : (ℕ → α) → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ ↦ 0
  | n + 1 =>
    let prev := recLeastIdxPrefix stepVal stepIdx n
    let k := stepIdx (fun i ↦ stepVal (prev i) i) n
    fun i ↦ if i = n + 1 then k else prev i

private lemma recLeastIdxPrefix_eq_of_le {α : Type*} (stepVal : ℕ → ℕ → α)
    (stepIdx : (ℕ → α) → ℕ → ℕ) {i n m : ℕ} (hin : i ≤ n) (hnm : n ≤ m) :
    recLeastIdxPrefix stepVal stepIdx m i = recLeastIdxPrefix stepVal stepIdx n i := by
  induction m with
  | zero => obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hnm; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · rfl
    · have hne : i ≠ m + 1 := by omega
      simp only [recLeastIdxPrefix, hne, ↓reduceIte]
      exact ih (Nat.le_of_lt_succ hlt)

private noncomputable def recLeastIdx {α : Type*} (stepVal : ℕ → ℕ → α)
    (stepIdx : (ℕ → α) → ℕ → ℕ) (n : ℕ) : ℕ :=
  recLeastIdxPrefix stepVal stepIdx n n

private lemma recLeastIdx_succ {α : Type*} (stepVal : ℕ → ℕ → α)
    (stepIdx : (ℕ → α) → ℕ → ℕ) (n : ℕ)
    (hcongr : ∀ {y₁ y₂ : ℕ → α}, (∀ i ≤ n, y₁ i = y₂ i) → stepIdx y₁ n = stepIdx y₂ n) :
    recLeastIdx stepVal stepIdx (n + 1) =
      stepIdx (fun i ↦ stepVal (recLeastIdx stepVal stepIdx i) i) n := by
  simp only [recLeastIdx, recLeastIdxPrefix, ↓reduceIte]
  exact hcongr fun i hi ↦ by rw [recLeastIdxPrefix_eq_of_le stepVal stepIdx le_rfl hi]

section LevelEmbeddings

variable {M : Type*} [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M]
  [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ qIOpenTheory]

/-- Existence of a lexicographically strictly increasing topological embedding of Cantor space
`ℕ → Bool` into `scaleLevelSet c n` when `c ∉ countableCut M` and `+`, `*` are Borel. -/
theorem exists_levelEmbedding (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (n : ℕ) :
    ∃ f : (ℕ → Bool) → M, Topology.IsEmbedding f ∧ Set.range f ⊆ scaleLevelSet c n ∧
      ∀ s t : ℕ → Bool, toLex s < toLex t → f s < f t :=
  increasing_embedding_of_uncountable_borel hadd
    (measurableSet_scaleLevelSet hadd hmul c n) (not_countable_scaleLevelSet hc n)

/-- Chosen lexicographically strictly increasing topological embedding `f_n : (ℕ → Bool) → M` into
`scaleLevelSet c n` for `c ∉ countableCut M`. -/
noncomputable def levelEmbedding (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (n : ℕ) : (ℕ → Bool) → M :=
  (exists_levelEmbedding hadd hmul hc n).choose

/-- Definitional unfolding of `levelEmbedding`. -/
theorem levelEmbedding_def (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (n : ℕ) :
    levelEmbedding hadd hmul hc n = (exists_levelEmbedding hadd hmul hc n).choose := by rfl

/-- `levelEmbedding` is a topological embedding of Cantor space into `M`. -/
theorem isEmbedding_levelEmbedding (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (n : ℕ) :
    Topology.IsEmbedding (levelEmbedding hadd hmul hc n) :=
  (exists_levelEmbedding hadd hmul hc n).choose_spec.1

/-- Continuity of `levelEmbedding`. -/
theorem continuous_levelEmbedding (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (n : ℕ) :
    Continuous (levelEmbedding hadd hmul hc n) :=
  (isEmbedding_levelEmbedding hadd hmul hc n).continuous

/-- Every value of `levelEmbedding` at stage `n` belongs to `scaleLevelSet c n`. -/
theorem levelEmbedding_mem_scaleLevelSet (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (n : ℕ)
    (s : ℕ → Bool) : levelEmbedding hadd hmul hc n s ∈ scaleLevelSet c n :=
  (exists_levelEmbedding hadd hmul hc n).choose_spec.2.1 ⟨s, rfl⟩

/-- `levelEmbedding` is strictly increasing with respect to the lexicographic order on
`ℕ → Bool`. -/
theorem levelEmbedding_lt_of_toLex_lt (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (n : ℕ)
    {s t : ℕ → Bool} (hst : toLex s < toLex t) :
    levelEmbedding hadd hmul hc n s < levelEmbedding hadd hmul hc n t :=
  (exists_levelEmbedding hadd hmul hc n).choose_spec.2.2 s t hst

/-- Every value of `levelEmbedding` at stage `n` is strictly less than `c ^ 2`. -/
theorem levelEmbedding_lt_sq (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (n : ℕ)
    (s : ℕ → Bool) : levelEmbedding hadd hmul hc n s < c ^ 2 :=
  lt_sq_of_mem_scaleLevelSet hc (levelEmbedding_mem_scaleLevelSet hadd hmul hc n s)

/-- Subtraction-free step increment `h_{k,n} = f_n(χ_{k}) - f_n(0)` at coordinate `k` and scale
level `n`. -/
noncomputable def claimOneStep (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (k n : ℕ) : M :=
  let _ : CanonicallyOrderedAdd M :=
    (models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)).2.1
  arithAbsDiff (levelEmbedding hadd hmul hc n (singletonChar k))
    (levelEmbedding hadd hmul hc n (fun _ ↦ false))

/-- Definitional unfolding of `claimOneStep`. -/
theorem claimOneStep_def (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (k n : ℕ) :
    claimOneStep hadd hmul hc k n =
      (let _ : CanonicallyOrderedAdd M :=
        (models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)).2.1
      arithAbsDiff (levelEmbedding hadd hmul hc n (singletonChar k))
        (levelEmbedding hadd hmul hc n (fun _ ↦ false))) := by rfl

/-- Identification of `claimOneStep` with `arithAbsDiff` under `[CanonicallyOrderedAdd M]`. -/
theorem claimOneStep_eq_arithAbsDiff [CanonicallyOrderedAdd M]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (k n : ℕ) :
    claimOneStep hadd hmul hc k n =
      arithAbsDiff (levelEmbedding hadd hmul hc n (singletonChar k))
        (levelEmbedding hadd hmul hc n (fun _ ↦ false)) := by rfl

/-- Additive decomposition `f_n(0) + h_{k,n} = f_n(χ_{k})`. -/
theorem add_claimOneStep (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (k n : ℕ) :
    levelEmbedding hadd hmul hc n (fun _ ↦ false) + claimOneStep hadd hmul hc k n =
      levelEmbedding hadd hmul hc n (singletonChar k) := by
  obtain ⟨_, hcan, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : CanonicallyOrderedAdd M := hcan
  rw [claimOneStep_eq_arithAbsDiff]
  exact arithAbsDiff_eq_of_ge
    (levelEmbedding_lt_of_toLex_lt hadd hmul hc n (toLex_zero_lt_singletonChar k)).le

/-- Every step `claimOneStep hadd hmul hc k n` lies in
`[scaleStepA c n, scaleStepA c n * scaleStepB c n)`. -/
theorem claimOneStep_bounds (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (k n : ℕ) :
    scaleStepA c n ≤ claimOneStep hadd hmul hc k n ∧
      claimOneStep hadd hmul hc k n < scaleStepA c n * scaleStepB c n := by
  obtain ⟨_, hcan, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : CanonicallyOrderedAdd M := hcan
  rw [claimOneStep_eq_arithAbsDiff]
  exact arithAbsDiff_bounds_of_mem_scaleLevelSet hc
    (levelEmbedding_mem_scaleLevelSet hadd hmul hc n (fun _ ↦ false))
    (levelEmbedding_mem_scaleLevelSet hadd hmul hc n (singletonChar k))
    (levelEmbedding_lt_of_toLex_lt hadd hmul hc n (toLex_zero_lt_singletonChar k))

/-- Lower bound `c ≤ claimOneStep hadd hmul hc k n`. -/
theorem le_claimOneStep (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (k n : ℕ) :
    c ≤ claimOneStep hadd hmul hc k n :=
  (le_scaleStepA hc n).trans (claimOneStep_bounds hadd hmul hc k n).1

/-- Strict positivity `0 < claimOneStep hadd hmul hc k n`. -/
theorem claimOneStep_pos (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (k n : ℕ) :
    0 < claimOneStep hadd hmul hc k n :=
  (scaleStepA_pos hc n).trans_le (claimOneStep_bounds hadd hmul hc k n).1

/-- Super-quintupling separation `5 * h_{k₁, n} < h_{k₂, n + 1}` between consecutive scale
levels. -/
theorem five_mul_claimOneStep_lt (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (k₁ k₂ n : ℕ) :
    (5 : M) * claimOneStep hadd hmul hc k₁ n < claimOneStep hadd hmul hc k₂ (n + 1) := by
  obtain ⟨hsor, _, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := hsor
  exact (mul_lt_mul_of_pos_left (claimOneStep_bounds hadd hmul hc k₁ n).2
    (by norm_num : (0 : M) < 5)).trans
      ((five_mul_scaleStepA_mul_scaleStepB_lt hc n).trans_le
        (claimOneStep_bounds hadd hmul hc k₂ (n + 1)).1)

/-- Under continuous addition, for every `m ≥ c ^ 2` and every level `n`, `m + h_{k,n}` converges
to `m` as `k → ∞`. -/
theorem claimOne_subclaimOne [ContinuousAdd M] (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) {m : M}
    (hm : c ^ 2 ≤ m) (n : ℕ) :
    Tendsto (fun k ↦ m + claimOneStep hadd hmul hc k n) atTop (𝓝 m) := by
  obtain ⟨_, hcan, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : CanonicallyOrderedAdd M := hcan
  let x := levelEmbedding hadd hmul hc n (fun _ ↦ false)
  have hxm : x ≤ m := (levelEmbedding_lt_sq hadd hmul hc n (fun _ ↦ false)).le.trans hm
  let d := arithAbsDiff m x
  have hdx : d + x = m := by rw [add_comm]; exact arithAbsDiff_eq_of_ge hxm
  have hfn_tend :
      Tendsto (fun k ↦ levelEmbedding hadd hmul hc n (singletonChar k)) atTop (𝓝 x) :=
    ((continuous_levelEmbedding hadd hmul hc n).tendsto (fun _ ↦ false)).comp
      tendsto_singletonChar
  have hsum_tend :
      Tendsto (fun k ↦ d + levelEmbedding hadd hmul hc n (singletonChar k)) atTop (𝓝 m) :=
    hdx ▸ tendsto_const_nhds.add hfn_tend
  refine hsum_tend.congr fun k ↦ ?_
  calc d + levelEmbedding hadd hmul hc n (singletonChar k)
      = d + (x + claimOneStep hadd hmul hc k n) := by rw [← add_claimOneStep]
    _ = (d + x) + claimOneStep hadd hmul hc k n := (add_assoc _ _ _).symm
    _ = m + claimOneStep hadd hmul hc k n := by rw [hdx]

end LevelEmbeddings

/-! ### 2. Discontinuity of Addition under `qIOpenTheory` -/

section ClaimOneMetric

variable {M : Type*} [MetricSpace M] [CompleteSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] [CommSemiring M] [LinearOrder M]
  [CompatibleArithmetic M] [M ⊨ qIOpenTheory]

/-- Metric step predicate at stage `n + 1` for the additive Cantor series with base `c ^ 2`. -/
def claimOneStepPred (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (y : ℕ → M) (n k : ℕ) : Prop :=
  ∀ S T U : Finset ℕ, S ⊆ Finset.range (n + 1) → T ⊆ Finset.range (n + 1) →
    U ⊆ Finset.range (n + 1) → T ≠ U →
    dist (c ^ 2 + ∑ i ∈ S, y i)
      (c ^ 2 + ∑ i ∈ S, y i + claimOneStep hadd hmul hc k (n + 1)) <
      (5 : ℝ)⁻¹ ^ (n + 1) * dist (c ^ 2 + ∑ i ∈ T, y i) (c ^ 2 + ∑ i ∈ U, y i)

/-- Definitional unfolding of `claimOneStepPred`. -/
theorem claimOneStepPred_def (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (y : ℕ → M) (n k : ℕ) :
    claimOneStepPred hadd hmul hc y n k =
      (∀ S T U : Finset ℕ, S ⊆ Finset.range (n + 1) → T ⊆ Finset.range (n + 1) →
        U ⊆ Finset.range (n + 1) → T ≠ U →
        dist (c ^ 2 + ∑ i ∈ S, y i)
          (c ^ 2 + ∑ i ∈ S, y i + claimOneStep hadd hmul hc k (n + 1)) <
          (5 : ℝ)⁻¹ ^ (n + 1) * dist (c ^ 2 + ∑ i ∈ T, y i) (c ^ 2 + ∑ i ∈ U, y i)) := by rfl

/-- Equivalence characterization of `claimOneStepPred`. -/
@[simp, grind =]
theorem claimOneStepPred_iff {hadd : Measurable fun p : M × M ↦ p.1 + p.2}
    {hmul : Measurable fun p : M × M ↦ p.1 * p.2} {c : M} {hc : c ∉ countableCut M}
    {y : ℕ → M} {n k : ℕ} :
    claimOneStepPred hadd hmul hc y n k ↔
      ∀ S T U : Finset ℕ, S ⊆ Finset.range (n + 1) → T ⊆ Finset.range (n + 1) →
        U ⊆ Finset.range (n + 1) → T ≠ U →
        dist (c ^ 2 + ∑ i ∈ S, y i)
          (c ^ 2 + ∑ i ∈ S, y i + claimOneStep hadd hmul hc k (n + 1)) <
          (5 : ℝ)⁻¹ ^ (n + 1) * dist (c ^ 2 + ∑ i ∈ T, y i) (c ^ 2 + ∑ i ∈ U, y i) := by rfl

private lemma claimOneStepPred_congr (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    {y₁ y₂ : ℕ → M} {n k : ℕ} (h : ∀ i ≤ n, y₁ i = y₂ i) :
    claimOneStepPred hadd hmul hc y₁ n k ↔ claimOneStepPred hadd hmul hc y₂ n k := by
  have hsum : ∀ A : Finset ℕ, A ⊆ Finset.range (n + 1) → ∑ i ∈ A, y₁ i = ∑ i ∈ A, y₂ i :=
    fun A hA ↦ Finset.sum_congr rfl fun i hi ↦
      h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hA hi)))
  simp only [claimOneStepPred_iff]
  refine forall_congr' fun S ↦ forall_congr' fun T ↦ forall_congr' fun U ↦
    imp_congr_right fun hS ↦ imp_congr_right fun hT ↦ imp_congr_right fun hU ↦
      imp_congr_right fun _ ↦ ?_
  rw [hsum S hS, hsum T hT, hsum U hU]

/-- Least index `k` satisfying `claimOneStepPred` at stage `n + 1` (defaulting to `0` if none
exists). -/
noncomputable def claimOneStepIdx (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (y : ℕ → M) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, claimOneStepPred hadd hmul hc y n k then Nat.find h else 0

/-- Definitional unfolding of `claimOneStepIdx`. -/
theorem claimOneStepIdx_def (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (y : ℕ → M) (n : ℕ) :
    claimOneStepIdx hadd hmul hc y n =
      @dite ℕ (∃ k : ℕ, claimOneStepPred hadd hmul hc y n k) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := by rfl

/-- Recursively selected index sequence `k_n` with `k_0 = 0` and `k_{n + 1}` equal to the least
index satisfying `claimOneStepPred`. -/
noncomputable def claimOneIdx (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (n : ℕ) : ℕ :=
  recLeastIdx (claimOneStep hadd hmul hc) (claimOneStepIdx hadd hmul hc) n

/-- Base value `k_0 = 0` of `claimOneIdx`. -/
@[simp, grind =]
theorem claimOneIdx_zero (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) :
    claimOneIdx hadd hmul hc 0 = 0 := by rfl

/-- Additive Cantor-series sequence `y_n = h_{k_n, n}` built from `claimOneIdx`. -/
noncomputable def claimOneSeq (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (n : ℕ) : M :=
  claimOneStep hadd hmul hc (claimOneIdx hadd hmul hc n) n

/-- Definitional unfolding of `claimOneSeq`. -/
theorem claimOneSeq_def (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (n : ℕ) :
    claimOneSeq hadd hmul hc n =
      claimOneStep hadd hmul hc (claimOneIdx hadd hmul hc n) n := by rfl

/-- Recursive characterization of `claimOneIdx` at `n + 1` via `claimOneStepIdx` on
`claimOneSeq`. -/
theorem claimOneIdx_succ (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (n : ℕ) :
    claimOneIdx hadd hmul hc (n + 1) =
      claimOneStepIdx hadd hmul hc (claimOneSeq hadd hmul hc) n := by
  refine recLeastIdx_succ _ _ n fun {y₁ y₂} h ↦ ?_
  let F : (ℕ → Prop) → ℕ := fun p ↦
    @dite ℕ (∃ k : ℕ, p k) (Classical.propDecidable _)
      (fun h ↦ @Nat.find _ (Classical.decPred p) h) (fun _ ↦ 0)
  exact congrArg F (funext fun k ↦ propext (claimOneStepPred_congr hadd hmul hc h))

/-- Lower bound `c ≤ y_0` on `claimOneSeq`. -/
theorem le_claimOneSeq_zero (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) :
    c ≤ claimOneSeq hadd hmul hc 0 :=
  le_claimOneStep hadd hmul hc _ 0

/-- Strict positivity `0 < y_0` of `claimOneSeq`. -/
theorem claimOneSeq_zero_pos (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) :
    0 < claimOneSeq hadd hmul hc 0 :=
  claimOneStep_pos hadd hmul hc _ 0

/-- Super-quintupling growth `5 * y_n < y_{n + 1}` of `claimOneSeq`. -/
theorem five_mul_claimOneSeq_lt (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (n : ℕ) :
    (5 : M) * claimOneSeq hadd hmul hc n < claimOneSeq hadd hmul hc (n + 1) :=
  five_mul_claimOneStep_lt hadd hmul hc _ _ n

/-- Under continuous addition, at every stage `n` there exists an index `k` satisfying
`claimOneStepPred` along `claimOneSeq`. -/
theorem exists_claimOneStepPred [ContinuousAdd M]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (n : ℕ) :
    ∃ k : ℕ, claimOneStepPred hadd hmul hc (claimOneSeq hadd hmul hc) n k := by
  obtain ⟨hsor, hcan, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := hsor
  have : CanonicallyOrderedAdd M := hcan
  let y := claimOneSeq hadd hmul hc
  let P : Finset (Finset ℕ) := (Finset.range (n + 1)).powerset
  have hev_triple : ∀ S ∈ P, ∀ T ∈ P, ∀ U ∈ P, ∀ᶠ k in atTop, T ≠ U →
      dist (c ^ 2 + ∑ i ∈ S, y i)
        (c ^ 2 + ∑ i ∈ S, y i + claimOneStep hadd hmul hc k (n + 1)) <
        (5 : ℝ)⁻¹ ^ (n + 1) * dist (c ^ 2 + ∑ i ∈ T, y i) (c ^ 2 + ∑ i ∈ U, y i) := by
    intro S _ T _ U _
    by_cases hTU : T = U
    · exact Filter.Eventually.of_forall fun _ hne ↦ (hne hTU).elim
    · have hne_sum : c ^ 2 + ∑ i ∈ T, y i ≠ c ^ 2 + ∑ i ∈ U, y i :=
        sum_ne_of_five_mul_lt (claimOneSeq_zero_pos hadd hmul hc)
          (five_mul_claimOneSeq_lt hadd hmul hc) (c ^ 2) hTU
      have hrhs_pos :
          0 < (5 : ℝ)⁻¹ ^ (n + 1) * dist (c ^ 2 + ∑ i ∈ T, y i) (c ^ 2 + ∑ i ∈ U, y i) :=
        mul_pos (pow_pos (by norm_num) _) (dist_pos.mpr hne_sum)
      have hm_ge : c ^ 2 ≤ c ^ 2 + ∑ i ∈ S, y i := le_self_add
      have hsub := claimOne_subclaimOne hadd hmul hc hm_ge (n + 1)
      have hdist :
          Tendsto (fun k ↦ dist (c ^ 2 + ∑ i ∈ S, y i)
            (c ^ 2 + ∑ i ∈ S, y i + claimOneStep hadd hmul hc k (n + 1))) atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := c ^ 2 + ∑ i ∈ S, y i)).dist hsub
        rwa [dist_self] at h
      filter_upwards [(tendsto_order.mp hdist).2 _ hrhs_pos] with k hk _
      exact hk
  have hev_all : ∀ᶠ k in atTop, ∀ S ∈ P, ∀ T ∈ P, ∀ U ∈ P, T ≠ U →
      dist (c ^ 2 + ∑ i ∈ S, y i)
        (c ^ 2 + ∑ i ∈ S, y i + claimOneStep hadd hmul hc k (n + 1)) <
        (5 : ℝ)⁻¹ ^ (n + 1) * dist (c ^ 2 + ∑ i ∈ T, y i) (c ^ 2 + ∑ i ∈ U, y i) := by
    rw [Filter.eventually_all_finset]; intro S hS
    rw [Filter.eventually_all_finset]; intro T hT
    rw [Filter.eventually_all_finset]; intro U hU
    exact hev_triple S hS T hT U hU
  obtain ⟨k, hk⟩ := hev_all.exists
  exact ⟨k, fun S T U hS hT hU hTU ↦ hk S (Finset.mem_powerset.mpr hS)
    T (Finset.mem_powerset.mpr hT) U (Finset.mem_powerset.mpr hU) hTU⟩

/-- Under continuous addition, `claimOneIdx hadd hmul hc (n + 1)` satisfies `claimOneStepPred`. -/
theorem claimOneStepPred_claimOneIdx_succ [ContinuousAdd M]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (n : ℕ) :
    claimOneStepPred hadd hmul hc (claimOneSeq hadd hmul hc) n
      (claimOneIdx hadd hmul hc (n + 1)) := by
  classical
  rw [claimOneIdx_succ, claimOneStepIdx_def]
  split_ifs with h
  · exact @Nat.find_spec _ (Classical.decPred _) h
  · exact (h (exists_claimOneStepPred hadd hmul hc n)).elim

/-- Minimality of the chosen index `claimOneIdx hadd hmul hc (n + 1)`. -/
theorem claimOneIdx_succ_le (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) {n k : ℕ}
    (hk : claimOneStepPred hadd hmul hc (claimOneSeq hadd hmul hc) n k) :
    claimOneIdx hadd hmul hc (n + 1) ≤ k := by
  classical
  rw [claimOneIdx_succ, claimOneStepIdx_def]
  split_ifs with h
  · exact @Nat.find_min' _ (Classical.decPred _) h k hk
  · exact (h ⟨k, hk⟩).elim

/-- Under continuous addition, `claimOneSeq` satisfies `addBoundHyp (c ^ 2)`. -/
theorem addBoundHyp_claimOneSeq [ContinuousAdd M]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) :
    addBoundHyp (c ^ 2) (claimOneSeq hadd hmul hc) := by
  rw [addBoundHyp_iff]
  intro m hm S T U hS hT hU hTU
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simpa only [← claimOneSeq_def] using
    claimOneStepPred_claimOneIdx_succ hadd hmul hc n S T U hS hT hU hTU

/-- Additive Cantor-series limit `z_r = lim_N (c ^ 2 + ∑_{r n = true, n < N} y_n)` built from
`claimOneSeq`. -/
noncomputable def claimOneLimit (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (r : ℕ → Bool) : M :=
  addSeriesLimit (c ^ 2) (claimOneSeq hadd hmul hc) r

/-- Definitional unfolding of `claimOneLimit`. -/
theorem claimOneLimit_def (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (r : ℕ → Bool) :
    claimOneLimit hadd hmul hc r = addSeriesLimit (c ^ 2) (claimOneSeq hadd hmul hc) r := by rfl

/-- Under continuous addition, the partial sums of `claimOneSeq` form a Cauchy sequence for every
`r : ℕ → Bool`. -/
theorem cauchySeq_claimOnePartialSum [ContinuousAdd M]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (r : ℕ → Bool) :
    CauchySeq (fun N ↦ addPartialSum (c ^ 2) (claimOneSeq hadd hmul hc) N r) :=
  cauchySeq_addPartialSum (addBoundHyp_claimOneSeq hadd hmul hc) r

/-- Under continuous addition, `addPartialSum (c ^ 2) (claimOneSeq ...) N r` converges to
`claimOneLimit ... r` as `N → ∞`. -/
theorem tendsto_claimOnePartialSum [ContinuousAdd M]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (r : ℕ → Bool) :
    Tendsto (fun N ↦ addPartialSum (c ^ 2) (claimOneSeq hadd hmul hc) N r) atTop
      (𝓝 (claimOneLimit hadd hmul hc r)) :=
  tendsto_addPartialSum (addBoundHyp_claimOneSeq hadd hmul hc) r

/-- Under continuous addition, `r ↦ claimOneLimit hadd hmul hc r` is injective. -/
theorem injective_claimOneLimit [ContinuousAdd M]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) :
    Injective (claimOneLimit hadd hmul hc) := by
  obtain ⟨hsor, _, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := hsor
  exact injective_addSeriesLimit (claimOneSeq_zero_pos hadd hmul hc)
    (five_mul_claimOneSeq_lt hadd hmul hc) (addBoundHyp_claimOneSeq hadd hmul hc)

/-- Symmetry identity `P(z_{r'} < z_r) = 1 / 2` for `claimOneLimit`. -/
theorem fairCoinMeasure_claimOneLimit_lt [ContinuousAdd M]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) :
    fairCoinMeasure {r | claimOneLimit hadd hmul hc (bitFlip r) <
      claimOneLimit hadd hmul hc r} = (2 : ℝ≥0∞)⁻¹ := by
  obtain ⟨hsor, _, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := hsor
  exact fairCoinMeasure_addSeriesLimit_lt_eq_half (claimOneSeq_zero_pos hadd hmul hc)
    (five_mul_claimOneSeq_lt hadd hmul hc) (addBoundHyp_claimOneSeq hadd hmul hc)
    (measurableSet_lt_of_measurable_add hadd)

/-- Exponential tail-separation bound for `claimOneLimit`: for all `n` and `k`, the fair-coin
probability that `z_{r'} < z_r` and `|z_r - z_{r'}| < y_n` is strictly less than `2⁻¹ ^ k`. -/
theorem claimOne_subclaimTwo [CanonicallyOrderedAdd M] [ContinuousAdd M]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (n k : ℕ) :
    fairCoinMeasure
      {r | claimOneLimit hadd hmul hc (bitFlip r) < claimOneLimit hadd hmul hc r ∧
        arithAbsDiff (claimOneLimit hadd hmul hc r)
          (claimOneLimit hadd hmul hc (bitFlip r)) < claimOneSeq hadd hmul hc n} <
      (2 : ℝ≥0∞)⁻¹ ^ k := by
  obtain ⟨hsor, _, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := hsor
  exact fairCoinMeasure_add_claim (claimOneSeq_zero_pos hadd hmul hc)
    (five_mul_claimOneSeq_lt hadd hmul hc) (addBoundHyp_claimOneSeq hadd hmul hc)
    (measurableSet_lt_of_measurable_add hadd) n k

end ClaimOneMetric

private theorem false_of_continuousAdd_qIOpen
    {M : Type*} [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M]
    [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ qIOpenTheory]
    [ContinuousAdd M] (hunc : ¬ Countable M)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) : False := by
  let mMet : TopologicalSpace.UpgradedIsCompletelyMetrizableSpace M :=
    TopologicalSpace.upgradeIsCompletelyMetrizable M
  obtain ⟨hsor, hcan, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := hsor
  have : CanonicallyOrderedAdd M := hcan
  have hadd : Measurable fun p : M × M ↦ p.1 + p.2 := continuous_add.measurable
  obtain ⟨c, hc⟩ := exists_notMem_countableCut hunc hadd
  exact false_of_addCantorSeries (claimOneSeq_zero_pos hadd hmul hc)
    (five_mul_claimOneSeq_lt hadd hmul hc) (addBoundHyp_claimOneSeq hadd hmul hc)
    (measurableSet_lt_of_measurable_add hadd)

private lemma funMap_add_eq_add (M : Type*) [Zero M] [One M] [Add M] [Mul M] [LE M]
    [CompatibleArithmetic M] :
    (fun p : M × M ↦
      Language.Structure.funMap (L := Language.arithmetic) addFunc ![p.1, p.2]) =
      fun p : M × M ↦ p.1 + p.2 :=
  funext fun p ↦ CompatibleArithmetic.funMap_add ![p.1, p.2]

private lemma funMap_mul_eq_mul (M : Type*) [Zero M] [One M] [Add M] [Mul M] [LE M]
    [CompatibleArithmetic M] :
    (fun p : M × M ↦
      Language.Structure.funMap (L := Language.arithmetic) mulFunc ![p.1, p.2]) =
      fun p : M × M ↦ p.1 * p.2 :=
  funext fun p ↦ CompatibleArithmetic.funMap_mul ![p.1, p.2]

/-- Structure-level impossibility of a model of `qIOpenTheory` on an uncountable Polish space
with continuous addition and Borel multiplication. -/
theorem corollaryOne_of_structure (M : Type*) [TopologicalSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M] [Language.arithmetic.Structure M] [M ⊨ qIOpenTheory]
    (hunc : ¬ Countable M)
    (hcadd : Continuous fun p : M × M ↦
      Language.Structure.funMap (L := Language.arithmetic) addFunc ![p.1, p.2])
    (hmul : Measurable fun p : M × M ↦
      Language.Structure.funMap (L := Language.arithmetic) mulFunc ![p.1, p.2]) : False := by
  let mSemi : CommSemiring M := commSemiringOfPaMinus M
  let mOrd : LinearOrder M := linearOrderOfPaMinus M
  let mCompat : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  have hcadd' : ContinuousAdd M := ⟨(funMap_add_eq_add M) ▸ hcadd⟩
  have hmul' : Measurable fun p : M × M ↦ p.1 * p.2 := (funMap_mul_eq_mul M) ▸ hmul
  exact false_of_continuousAdd_qIOpen hunc hmul'

/-- Structure-level discontinuity of addition in any uncountable Polish model of `qIOpenTheory`
with Borel multiplication. -/
theorem claimOne_of_structure (M : Type*) [TopologicalSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M] [Language.arithmetic.Structure M] [M ⊨ qIOpenTheory]
    (hunc : ¬ Countable M)
    (hmul : Measurable fun p : M × M ↦
      Language.Structure.funMap (L := Language.arithmetic) mulFunc ![p.1, p.2]) :
    ¬ Continuous (fun p : M × M ↦
      Language.Structure.funMap (L := Language.arithmetic) addFunc ![p.1, p.2]) :=
  fun hcadd ↦ corollaryOne_of_structure M hunc hcadd hmul

/-- In any model of `qIOpenTheory` on an uncountable Polish space whose multiplication is Borel
measurable, addition is not continuous. -/
theorem claimOne (M : Type*) [TopologicalSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [Zero M] [One M] [Add M] [Mul M] [LE M] [CompatibleArithmetic M]
    [M ⊨ qIOpenTheory] (hunc : ¬ Countable M)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) :
    ¬ Continuous (fun p : M × M ↦ p.1 + p.2) := by
  have h := claimOne_of_structure M hunc ((funMap_mul_eq_mul M).symm ▸ hmul)
  rwa [funMap_add_eq_add M] at h

/-- Typeclass form of `claimOne`: no uncountable Polish model of `qIOpenTheory` with Borel
multiplication satisfies `ContinuousAdd M`. -/
theorem claimOne_not_continuousAdd (M : Type*) [TopologicalSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [Zero M] [One M] [Add M] [Mul M] [LE M] [CompatibleArithmetic M]
    [M ⊨ qIOpenTheory] (hunc : ¬ Countable M)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) :
    ¬ ContinuousAdd M :=
  fun ⟨hc⟩ ↦ claimOne M hunc hmul hc

/-- There is no model of `qIOpenTheory` on an uncountable Polish space in which addition is
continuous and multiplication is Borel measurable. -/
theorem corollaryOne (M : Type*) [TopologicalSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [Zero M] [One M] [Add M] [Mul M] [LE M] [CompatibleArithmetic M]
    [M ⊨ qIOpenTheory] [ContinuousAdd M] (hunc : ¬ Countable M)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) : False :=
  corollaryOne_of_structure M hunc
    ((funMap_add_eq_add M).symm ▸ continuous_add) ((funMap_mul_eq_mul M).symm ▸ hmul)

/-! ### 3. Discontinuity of Multiplication and Main Theorem under `qIDelta0ExpTheory` -/

private lemma pow2_pow_eq_pow2_natCast_mul {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory] (a : M) (r : ℕ) :
    pow2 a ^ r = pow2 ((r : M) * a) := by
  induction r with
  | zero => simp [pow2_zero]
  | succ r ih =>
    rw [_root_.pow_succ', ih, Nat.cast_succ, add_mul, one_mul, add_comm ((r : M) * a) a, pow2_add]

private lemma prod_pow2_eq_pow2_sum {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ iDelta0ExpTheory] {ι : Type*} (S : Finset ι) (f : ι → M) :
    ∏ i ∈ S, pow2 (f i) = pow2 (∑ i ∈ S, f i) := by
  induction S using Finset.cons_induction with
  | empty => simp [pow2_zero]
  | cons j T hj ih => rw [Finset.prod_cons, Finset.sum_cons, ih, pow2_add]

section ClaimTwoMetric

variable {M : Type*} [MetricSpace M] [CompleteSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] [CommSemiring M] [LinearOrder M]
  [CompatibleArithmetic M] [M ⊨ qIDelta0ExpTheory]

/-- Chosen lexicographic right-accumulation base point `t_n : ℕ → Bool` for the composite map
`s ↦ pow2 (f_n s)`. -/
noncomputable def claimTwoBasePt (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (n : ℕ) : ℕ → Bool :=
  (exists_not_right_isolated_eval (fun s ↦ pow2 (levelEmbedding hadd hmul hc n s))).choose

/-- Definitional unfolding of `claimTwoBasePt`. -/
theorem claimTwoBasePt_def (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (n : ℕ) :
    claimTwoBasePt hadd hmul hc n =
      (exists_not_right_isolated_eval
        (fun s ↦ pow2 (levelEmbedding hadd hmul hc n s))).choose := by rfl

/-- Chosen sequence `u_{k,n} : ℕ → Bool` strictly above `claimTwoBasePt` in `toLex` whose images
under `pow2 ∘ f_n` lie within `2⁻¹ ^ k` of `pow2 (f_n t_n)`. -/
noncomputable def claimTwoRightSeq (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (k n : ℕ) : ℕ → Bool :=
  ((exists_not_right_isolated_eval
    (fun s ↦ pow2 (levelEmbedding hadd hmul hc n s))).choose_spec k).choose

/-- Definitional unfolding of `claimTwoRightSeq`. -/
theorem claimTwoRightSeq_def (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (k n : ℕ) :
    claimTwoRightSeq hadd hmul hc k n =
      ((exists_not_right_isolated_eval
        (fun s ↦ pow2 (levelEmbedding hadd hmul hc n s))).choose_spec k).choose := by rfl

/-- Strict lexicographic inequality `toLex t_n < toLex u_{k,n}`. -/
theorem toLex_claimTwoBasePt_lt (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (k n : ℕ) :
    toLex (claimTwoBasePt hadd hmul hc n) < toLex (claimTwoRightSeq hadd hmul hc k n) :=
  ((exists_not_right_isolated_eval
    (fun s ↦ pow2 (levelEmbedding hadd hmul hc n s))).choose_spec k).choose_spec.1

/-- Metric proximity `dist (pow2 (f_n t_n)) (pow2 (f_n u_{k,n})) < 2⁻¹ ^ k`. -/
theorem dist_pow2_claimTwoBasePt_lt (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (k n : ℕ) :
    dist (pow2 (levelEmbedding hadd hmul hc n (claimTwoBasePt hadd hmul hc n)))
      (pow2 (levelEmbedding hadd hmul hc n (claimTwoRightSeq hadd hmul hc k n))) <
      (2 : ℝ)⁻¹ ^ k :=
  ((exists_not_right_isolated_eval
    (fun s ↦ pow2 (levelEmbedding hadd hmul hc n s))).choose_spec k).choose_spec.2

/-- Convergence `pow2 (f_n u_{k,n}) → pow2 (f_n t_n)` as `k → ∞`. -/
theorem tendsto_pow2_claimTwoRightSeq (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (n : ℕ) :
    Tendsto (fun k ↦ pow2 (levelEmbedding hadd hmul hc n (claimTwoRightSeq hadd hmul hc k n)))
      atTop (𝓝 (pow2 (levelEmbedding hadd hmul hc n (claimTwoBasePt hadd hmul hc n)))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hpow
  rw [dist_comm]
  exact (dist_pow2_claimTwoBasePt_lt hadd hmul hc k n).le

/-- Subtraction-free step increment `h_{k,n} = f_n(u_{k,n}) - f_n(t_n)` for the multiplicative
discontinuity argument. -/
noncomputable def claimTwoStep (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (k n : ℕ) : M :=
  let _ : CanonicallyOrderedAdd M :=
    (models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)).2.1
  arithAbsDiff (levelEmbedding hadd hmul hc n (claimTwoRightSeq hadd hmul hc k n))
    (levelEmbedding hadd hmul hc n (claimTwoBasePt hadd hmul hc n))

/-- Definitional unfolding of `claimTwoStep`. -/
theorem claimTwoStep_def (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (k n : ℕ) :
    claimTwoStep hadd hmul hc k n =
      (let _ : CanonicallyOrderedAdd M :=
        (models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)).2.1
      arithAbsDiff (levelEmbedding hadd hmul hc n (claimTwoRightSeq hadd hmul hc k n))
        (levelEmbedding hadd hmul hc n (claimTwoBasePt hadd hmul hc n))) := by rfl

/-- Identification of `claimTwoStep` with `arithAbsDiff` under `[CanonicallyOrderedAdd M]`. -/
theorem claimTwoStep_eq_arithAbsDiff [CanonicallyOrderedAdd M]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (k n : ℕ) :
    claimTwoStep hadd hmul hc k n =
      arithAbsDiff (levelEmbedding hadd hmul hc n (claimTwoRightSeq hadd hmul hc k n))
        (levelEmbedding hadd hmul hc n (claimTwoBasePt hadd hmul hc n)) := by rfl

/-- Additive decomposition `f_n(t_n) + h_{k,n} = f_n(u_{k,n})`. -/
theorem add_claimTwoStep (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (k n : ℕ) :
    levelEmbedding hadd hmul hc n (claimTwoBasePt hadd hmul hc n) +
      claimTwoStep hadd hmul hc k n =
      levelEmbedding hadd hmul hc n (claimTwoRightSeq hadd hmul hc k n) := by
  obtain ⟨_, hcan, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : CanonicallyOrderedAdd M := hcan
  rw [claimTwoStep_eq_arithAbsDiff]
  exact arithAbsDiff_eq_of_ge
    (levelEmbedding_lt_of_toLex_lt hadd hmul hc n (toLex_claimTwoBasePt_lt hadd hmul hc k n)).le

/-- Upper bound `f_n(t_n) < c ^ 2` on the base value at stage `n`. -/
theorem claimTwoBase_lt_sq (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (n : ℕ) :
    levelEmbedding hadd hmul hc n (claimTwoBasePt hadd hmul hc n) < c ^ 2 :=
  levelEmbedding_lt_sq hadd hmul hc n (claimTwoBasePt hadd hmul hc n)

/-- Every step `claimTwoStep hadd hmul hc k n` lies in
`[scaleStepA c n, scaleStepA c n * scaleStepB c n)`. -/
theorem claimTwoStep_bounds (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (k n : ℕ) :
    scaleStepA c n ≤ claimTwoStep hadd hmul hc k n ∧
      claimTwoStep hadd hmul hc k n < scaleStepA c n * scaleStepB c n := by
  obtain ⟨_, hcan, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : CanonicallyOrderedAdd M := hcan
  rw [claimTwoStep_eq_arithAbsDiff]
  exact arithAbsDiff_bounds_of_mem_scaleLevelSet hc
    (levelEmbedding_mem_scaleLevelSet hadd hmul hc n (claimTwoBasePt hadd hmul hc n))
    (levelEmbedding_mem_scaleLevelSet hadd hmul hc n (claimTwoRightSeq hadd hmul hc k n))
    (levelEmbedding_lt_of_toLex_lt hadd hmul hc n (toLex_claimTwoBasePt_lt hadd hmul hc k n))

/-- Lower bound `c ≤ claimTwoStep hadd hmul hc k n`. -/
theorem le_claimTwoStep (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (k n : ℕ) :
    c ≤ claimTwoStep hadd hmul hc k n :=
  (le_scaleStepA hc n).trans (claimTwoStep_bounds hadd hmul hc k n).1

/-- Super-quintupling separation `5 * h_{k₁, n} < h_{k₂, n + 1}` for `claimTwoStep`. -/
theorem five_mul_claimTwoStep_lt (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (k₁ k₂ n : ℕ) :
    (5 : M) * claimTwoStep hadd hmul hc k₁ n < claimTwoStep hadd hmul hc k₂ (n + 1) := by
  obtain ⟨hsor, _, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := hsor
  exact (mul_lt_mul_of_pos_left (claimTwoStep_bounds hadd hmul hc k₁ n).2
    (by norm_num : (0 : M) < 5)).trans
      ((five_mul_scaleStepA_mul_scaleStepB_lt hc n).trans_le
        (claimTwoStep_bounds hadd hmul hc k₂ (n + 1)).1)

/-- Fifth-power separation `pow2 (h_{k₁, n}) ^ 5 < pow2 (h_{k₂, n + 1})` between consecutive
levels. -/
theorem pow2_claimTwoStep_pow_five_lt (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (k₁ k₂ n : ℕ) :
    pow2 (claimTwoStep hadd hmul hc k₁ n) ^ 5 <
      pow2 (claimTwoStep hadd hmul hc k₂ (n + 1)) := by
  have h5 := pow2_pow_eq_pow2_natCast_mul (claimTwoStep hadd hmul hc k₁ n) 5
  norm_num at h5
  rw [h5]
  exact pow2_strictMono (five_mul_claimTwoStep_lt hadd hmul hc k₁ k₂ n)

/-- Under continuous multiplication, for every `m ≥ c ^ 2` and every level `n`,
`pow2 (m + h_{k,n})` converges to `pow2 m` as `k → ∞`. -/
theorem claimTwo_subclaimOne [ContinuousMul M] (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) {m : M}
    (hm : c ^ 2 ≤ m) (n : ℕ) :
    Tendsto (fun k ↦ pow2 (m + claimTwoStep hadd hmul hc k n)) atTop (𝓝 (pow2 m)) := by
  obtain ⟨_, hcan, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : CanonicallyOrderedAdd M := hcan
  let x := levelEmbedding hadd hmul hc n (claimTwoBasePt hadd hmul hc n)
  have hxm : x ≤ m := (claimTwoBase_lt_sq hadd hmul hc n).le.trans hm
  let d := arithAbsDiff m x
  have hdx : d + x = m := by rw [add_comm]; exact arithAbsDiff_eq_of_ge hxm
  have hmul_tend :
      Tendsto (fun k ↦ pow2 d *
        pow2 (levelEmbedding hadd hmul hc n (claimTwoRightSeq hadd hmul hc k n)))
        atTop (𝓝 (pow2 d * pow2 x)) :=
    tendsto_const_nhds.mul (tendsto_pow2_claimTwoRightSeq hadd hmul hc n)
  have hlim_eq : pow2 d * pow2 x = pow2 m := by rw [← pow2_add, hdx]
  rw [← hlim_eq]
  refine hmul_tend.congr fun k ↦ ?_
  calc pow2 d * pow2 (levelEmbedding hadd hmul hc n (claimTwoRightSeq hadd hmul hc k n))
      = pow2 d * pow2 (x + claimTwoStep hadd hmul hc k n) := by rw [← add_claimTwoStep]
    _ = pow2 (d + (x + claimTwoStep hadd hmul hc k n)) := (pow2_add _ _).symm
    _ = pow2 ((d + x) + claimTwoStep hadd hmul hc k n) := by rw [add_assoc]
    _ = pow2 (m + claimTwoStep hadd hmul hc k n) := by rw [hdx]

/-- Binary-exponential formulation of `claimTwo_subclaimOne` via `binaryExpOp (2 : M)`. -/
theorem claimTwo_subclaimOne_binaryExpOp [ContinuousMul M]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) {m : M}
    (hm : c ^ 2 ≤ m) (n : ℕ) :
    Tendsto (fun k ↦ binaryExpOp (2 : M) (m + claimTwoStep hadd hmul hc k n))
      atTop (𝓝 (binaryExpOp (2 : M) m)) := by
  simpa only [binaryExpOp_two_eq_pow2] using claimTwo_subclaimOne hadd hmul hc hm n

/-- Metric step predicate at stage `n + 1` for the multiplicative Cantor series with base
`pow2 (c ^ 2)`. -/
def claimTwoStepPred (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (y : ℕ → M) (n k : ℕ) : Prop :=
  ∀ S T U : Finset ℕ, S ⊆ Finset.range (n + 1) → T ⊆ Finset.range (n + 1) →
    U ⊆ Finset.range (n + 1) → T ≠ U →
    dist (pow2 (c ^ 2) * ∏ i ∈ S, y i)
      ((pow2 (c ^ 2) * ∏ i ∈ S, y i) * pow2 (claimTwoStep hadd hmul hc k (n + 1))) <
      (5 : ℝ)⁻¹ ^ (n + 1) *
        dist (pow2 (c ^ 2) * ∏ i ∈ T, y i) (pow2 (c ^ 2) * ∏ i ∈ U, y i)

/-- Definitional unfolding of `claimTwoStepPred`. -/
theorem claimTwoStepPred_def (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (y : ℕ → M) (n k : ℕ) :
    claimTwoStepPred hadd hmul hc y n k =
      (∀ S T U : Finset ℕ, S ⊆ Finset.range (n + 1) → T ⊆ Finset.range (n + 1) →
        U ⊆ Finset.range (n + 1) → T ≠ U →
        dist (pow2 (c ^ 2) * ∏ i ∈ S, y i)
          ((pow2 (c ^ 2) * ∏ i ∈ S, y i) * pow2 (claimTwoStep hadd hmul hc k (n + 1))) <
          (5 : ℝ)⁻¹ ^ (n + 1) *
            dist (pow2 (c ^ 2) * ∏ i ∈ T, y i) (pow2 (c ^ 2) * ∏ i ∈ U, y i)) := by rfl

/-- Equivalence characterization of `claimTwoStepPred`. -/
@[simp, grind =]
theorem claimTwoStepPred_iff {hadd : Measurable fun p : M × M ↦ p.1 + p.2}
    {hmul : Measurable fun p : M × M ↦ p.1 * p.2} {c : M} {hc : c ∉ countableCut M}
    {y : ℕ → M} {n k : ℕ} :
    claimTwoStepPred hadd hmul hc y n k ↔
      ∀ S T U : Finset ℕ, S ⊆ Finset.range (n + 1) → T ⊆ Finset.range (n + 1) →
        U ⊆ Finset.range (n + 1) → T ≠ U →
        dist (pow2 (c ^ 2) * ∏ i ∈ S, y i)
          ((pow2 (c ^ 2) * ∏ i ∈ S, y i) * pow2 (claimTwoStep hadd hmul hc k (n + 1))) <
          (5 : ℝ)⁻¹ ^ (n + 1) *
            dist (pow2 (c ^ 2) * ∏ i ∈ T, y i) (pow2 (c ^ 2) * ∏ i ∈ U, y i) := by rfl

private lemma claimTwoStepPred_congr (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    {y₁ y₂ : ℕ → M} {n k : ℕ} (h : ∀ i ≤ n, y₁ i = y₂ i) :
    claimTwoStepPred hadd hmul hc y₁ n k ↔ claimTwoStepPred hadd hmul hc y₂ n k := by
  have hprod : ∀ A : Finset ℕ, A ⊆ Finset.range (n + 1) → ∏ i ∈ A, y₁ i = ∏ i ∈ A, y₂ i :=
    fun A hA ↦ Finset.prod_congr rfl fun i hi ↦
      h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hA hi)))
  simp only [claimTwoStepPred_iff]
  refine forall_congr' fun S ↦ forall_congr' fun T ↦ forall_congr' fun U ↦
    imp_congr_right fun hS ↦ imp_congr_right fun hT ↦ imp_congr_right fun hU ↦
      imp_congr_right fun _ ↦ ?_
  rw [hprod S hS, hprod T hT, hprod U hU]

/-- Least index `k` satisfying `claimTwoStepPred` at stage `n + 1` (defaulting to `0` if none
exists). -/
noncomputable def claimTwoStepIdx (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (y : ℕ → M) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, claimTwoStepPred hadd hmul hc y n k then Nat.find h else 0

/-- Definitional unfolding of `claimTwoStepIdx`. -/
theorem claimTwoStepIdx_def (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (y : ℕ → M) (n : ℕ) :
    claimTwoStepIdx hadd hmul hc y n =
      @dite ℕ (∃ k : ℕ, claimTwoStepPred hadd hmul hc y n k) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := by rfl

/-- Recursively selected index sequence `k_n` with `k_0 = 0` and `k_{n + 1}` equal to the least
index satisfying `claimTwoStepPred`. -/
noncomputable def claimTwoIdx (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (n : ℕ) : ℕ :=
  recLeastIdx (fun k i ↦ pow2 (claimTwoStep hadd hmul hc k i)) (claimTwoStepIdx hadd hmul hc) n

/-- Base value `k_0 = 0` of `claimTwoIdx`. -/
@[simp, grind =]
theorem claimTwoIdx_zero (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) :
    claimTwoIdx hadd hmul hc 0 = 0 := by rfl

/-- Multiplicative Cantor-series sequence `y_n = pow2 (h_{k_n, n})` built from `claimTwoIdx`. -/
noncomputable def claimTwoSeq (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (n : ℕ) : M :=
  pow2 (claimTwoStep hadd hmul hc (claimTwoIdx hadd hmul hc n) n)

/-- Definitional unfolding of `claimTwoSeq`. -/
theorem claimTwoSeq_def (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (n : ℕ) :
    claimTwoSeq hadd hmul hc n =
      pow2 (claimTwoStep hadd hmul hc (claimTwoIdx hadd hmul hc n) n) := by rfl

/-- Recursive characterization of `claimTwoIdx` at `n + 1` via `claimTwoStepIdx` on
`claimTwoSeq`. -/
theorem claimTwoIdx_succ (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (n : ℕ) :
    claimTwoIdx hadd hmul hc (n + 1) =
      claimTwoStepIdx hadd hmul hc (claimTwoSeq hadd hmul hc) n := by
  refine recLeastIdx_succ _ _ n fun {y₁ y₂} h ↦ ?_
  let F : (ℕ → Prop) → ℕ := fun p ↦
    @dite ℕ (∃ k : ℕ, p k) (Classical.propDecidable _)
      (fun h ↦ @Nat.find _ (Classical.decPred p) h) (fun _ ↦ 0)
  exact congrArg F (funext fun k ↦ propext (claimTwoStepPred_congr hadd hmul hc h))

/-- Lower bound `pow2 c ≤ y_0` on `claimTwoSeq`. -/
theorem pow2_le_claimTwoSeq_zero (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) :
    pow2 c ≤ claimTwoSeq hadd hmul hc 0 :=
  pow2_mono (le_claimTwoStep hadd hmul hc _ 0)

/-- Base inequality `1 < y_0` for `claimTwoSeq`. -/
theorem one_lt_claimTwoSeq_zero (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) :
    1 < claimTwoSeq hadd hmul hc 0 := by
  have hc_pos : (0 : M) < c := by simpa using natCast_lt_of_notMem_countableCut hc 0
  have h1 : (1 : M) < pow2 c := pow2_zero (M := M) ▸ pow2_strictMono hc_pos
  exact h1.trans_le (pow2_le_claimTwoSeq_zero hadd hmul hc)

/-- Fifth-power growth `y_n ^ 5 < y_{n + 1}` of `claimTwoSeq`. -/
theorem claimTwoSeq_pow_five_lt (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (n : ℕ) :
    claimTwoSeq hadd hmul hc n ^ 5 < claimTwoSeq hadd hmul hc (n + 1) :=
  pow2_claimTwoStep_pow_five_lt hadd hmul hc _ _ n

/-- Under continuous multiplication, at every stage `n` there exists an index `k` satisfying
`claimTwoStepPred` along `claimTwoSeq`. -/
theorem exists_claimTwoStepPred [ContinuousMul M]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (n : ℕ) :
    ∃ k : ℕ, claimTwoStepPred hadd hmul hc (claimTwoSeq hadd hmul hc) n k := by
  obtain ⟨hsor, hcan, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := hsor
  have : CanonicallyOrderedAdd M := hcan
  let y := claimTwoSeq hadd hmul hc
  let a : ℕ → M := fun i ↦ claimTwoStep hadd hmul hc (claimTwoIdx hadd hmul hc i) i
  let P : Finset (Finset ℕ) := (Finset.range (n + 1)).powerset
  have hprod_eq : ∀ S : Finset ℕ, pow2 (c ^ 2) * ∏ i ∈ S, y i = pow2 (c ^ 2 + ∑ i ∈ S, a i) :=
    fun S ↦ by
      change pow2 (c ^ 2) * ∏ i ∈ S, pow2 (a i) = pow2 (c ^ 2 + ∑ i ∈ S, a i)
      rw [prod_pow2_eq_pow2_sum, ← pow2_add]
  have hev_triple : ∀ S ∈ P, ∀ T ∈ P, ∀ U ∈ P, ∀ᶠ k in atTop, T ≠ U →
      dist (pow2 (c ^ 2) * ∏ i ∈ S, y i)
        ((pow2 (c ^ 2) * ∏ i ∈ S, y i) * pow2 (claimTwoStep hadd hmul hc k (n + 1))) <
        (5 : ℝ)⁻¹ ^ (n + 1) *
          dist (pow2 (c ^ 2) * ∏ i ∈ T, y i) (pow2 (c ^ 2) * ∏ i ∈ U, y i) := by
    intro S _ T _ U _
    by_cases hTU : T = U
    · exact Filter.Eventually.of_forall fun _ hne ↦ (hne hTU).elim
    · have hne_prod : pow2 (c ^ 2) * ∏ i ∈ T, y i ≠ pow2 (c ^ 2) * ∏ i ∈ U, y i :=
        prod_ne_of_pow_five_lt (pow2_pos (c ^ 2)) (one_lt_claimTwoSeq_zero hadd hmul hc)
          (claimTwoSeq_pow_five_lt hadd hmul hc) hTU
      have hrhs_pos :
          0 < (5 : ℝ)⁻¹ ^ (n + 1) *
            dist (pow2 (c ^ 2) * ∏ i ∈ T, y i) (pow2 (c ^ 2) * ∏ i ∈ U, y i) :=
        mul_pos (pow_pos (by norm_num) _) (dist_pos.mpr hne_prod)
      have hm_ge : c ^ 2 ≤ c ^ 2 + ∑ i ∈ S, a i := le_self_add
      have hsub := claimTwo_subclaimOne hadd hmul hc hm_ge (n + 1)
      have hmul_tend :
          Tendsto (fun k ↦ (pow2 (c ^ 2) * ∏ i ∈ S, y i) *
            pow2 (claimTwoStep hadd hmul hc k (n + 1))) atTop
            (𝓝 (pow2 (c ^ 2) * ∏ i ∈ S, y i)) := by
        rw [hprod_eq S]
        exact hsub.congr fun k ↦ pow2_add _ _
      have hdist :
          Tendsto (fun k ↦ dist (pow2 (c ^ 2) * ∏ i ∈ S, y i)
            ((pow2 (c ^ 2) * ∏ i ∈ S, y i) *
              pow2 (claimTwoStep hadd hmul hc k (n + 1)))) atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := pow2 (c ^ 2) * ∏ i ∈ S, y i)).dist hmul_tend
        rwa [dist_self] at h
      filter_upwards [(tendsto_order.mp hdist).2 _ hrhs_pos] with k hk _
      exact hk
  have hev_all : ∀ᶠ k in atTop, ∀ S ∈ P, ∀ T ∈ P, ∀ U ∈ P, T ≠ U →
      dist (pow2 (c ^ 2) * ∏ i ∈ S, y i)
        ((pow2 (c ^ 2) * ∏ i ∈ S, y i) * pow2 (claimTwoStep hadd hmul hc k (n + 1))) <
        (5 : ℝ)⁻¹ ^ (n + 1) *
          dist (pow2 (c ^ 2) * ∏ i ∈ T, y i) (pow2 (c ^ 2) * ∏ i ∈ U, y i) := by
    rw [Filter.eventually_all_finset]; intro S hS
    rw [Filter.eventually_all_finset]; intro T hT
    rw [Filter.eventually_all_finset]; intro U hU
    exact hev_triple S hS T hT U hU
  obtain ⟨k, hk⟩ := hev_all.exists
  exact ⟨k, fun S T U hS hT hU hTU ↦ hk S (Finset.mem_powerset.mpr hS)
    T (Finset.mem_powerset.mpr hT) U (Finset.mem_powerset.mpr hU) hTU⟩

/-- Under continuous multiplication, `claimTwoIdx hadd hmul hc (n + 1)` satisfies
`claimTwoStepPred`. -/
theorem claimTwoStepPred_claimTwoIdx_succ [ContinuousMul M]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) (n : ℕ) :
    claimTwoStepPred hadd hmul hc (claimTwoSeq hadd hmul hc) n
      (claimTwoIdx hadd hmul hc (n + 1)) := by
  classical
  rw [claimTwoIdx_succ, claimTwoStepIdx_def]
  split_ifs with h
  · exact @Nat.find_spec _ (Classical.decPred _) h
  · exact (h (exists_claimTwoStepPred hadd hmul hc n)).elim

/-- Minimality of the chosen index `claimTwoIdx hadd hmul hc (n + 1)`. -/
theorem claimTwoIdx_succ_le (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) {n k : ℕ}
    (hk : claimTwoStepPred hadd hmul hc (claimTwoSeq hadd hmul hc) n k) :
    claimTwoIdx hadd hmul hc (n + 1) ≤ k := by
  classical
  rw [claimTwoIdx_succ, claimTwoStepIdx_def]
  split_ifs with h
  · exact @Nat.find_min' _ (Classical.decPred _) h k hk
  · exact (h ⟨k, hk⟩).elim

/-- Under continuous multiplication, `claimTwoSeq` satisfies `mulBoundHyp (pow2 (c ^ 2))`. -/
theorem mulBoundHyp_claimTwoSeq [ContinuousMul M]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) :
    mulBoundHyp (pow2 (c ^ 2)) (claimTwoSeq hadd hmul hc) := by
  rw [mulBoundHyp_iff]
  intro m hm S T U hS hT hU hTU
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simpa only [← claimTwoSeq_def] using
    claimTwoStepPred_claimTwoIdx_succ hadd hmul hc n S T U hS hT hU hTU

/-- Multiplicative Cantor-series limit `z_r = lim_N (pow2 (c ^ 2) * ∏_{r n = true, n < N} y_n)`
built from `claimTwoSeq`. -/
noncomputable def claimTwoLimit (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (r : ℕ → Bool) : M :=
  mulSeriesLimit (pow2 (c ^ 2)) (claimTwoSeq hadd hmul hc) r

/-- Definitional unfolding of `claimTwoLimit`. -/
theorem claimTwoLimit_def (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (r : ℕ → Bool) :
    claimTwoLimit hadd hmul hc r =
      mulSeriesLimit (pow2 (c ^ 2)) (claimTwoSeq hadd hmul hc) r := by rfl

/-- Under continuous multiplication, the partial products of `claimTwoSeq` form a Cauchy sequence
for every `r : ℕ → Bool`. -/
theorem cauchySeq_claimTwoPartialSum [ContinuousMul M]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (r : ℕ → Bool) :
    CauchySeq (fun N ↦ mulPartialSum (pow2 (c ^ 2)) (claimTwoSeq hadd hmul hc) N r) :=
  cauchySeq_mulPartialSum (mulBoundHyp_claimTwoSeq hadd hmul hc) r

/-- Under continuous multiplication, `mulPartialSum (pow2 (c ^ 2)) (claimTwoSeq ...) N r` converges
to `claimTwoLimit ... r` as `N → ∞`. -/
theorem tendsto_claimTwoPartialSum [ContinuousMul M]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (r : ℕ → Bool) :
    Tendsto (fun N ↦ mulPartialSum (pow2 (c ^ 2)) (claimTwoSeq hadd hmul hc) N r) atTop
      (𝓝 (claimTwoLimit hadd hmul hc r)) :=
  tendsto_mulPartialSum (mulBoundHyp_claimTwoSeq hadd hmul hc) r

/-- Under continuous multiplication, `r ↦ claimTwoLimit hadd hmul hc r` is injective. -/
theorem injective_claimTwoLimit [ContinuousMul M]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) :
    Injective (claimTwoLimit hadd hmul hc) := by
  obtain ⟨hsor, _, _⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := hsor
  exact injective_mulSeriesLimit (pow2_pos (c ^ 2)) (one_lt_claimTwoSeq_zero hadd hmul hc)
    (claimTwoSeq_pow_five_lt hadd hmul hc) (mulBoundHyp_claimTwoSeq hadd hmul hc)

/-- Symmetry identity `P(z_{r'} < z_r) = 1 / 2` for `claimTwoLimit`. -/
theorem fairCoinMeasure_claimTwoLimit_lt [ContinuousMul M]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M) :
    fairCoinMeasure {r | claimTwoLimit hadd hmul hc (bitFlip r) <
      claimTwoLimit hadd hmul hc r} = (2 : ℝ≥0∞)⁻¹ := by
  let z := claimTwoLimit hadd hmul hc
  have hz_meas : Measurable z := measurable_mulSeriesLimit (mulBoundHyp_claimTwoSeq hadd hmul hc)
  have hzinj : Injective z := injective_claimTwoLimit hadd hmul hc
  let A : Set (ℕ → Bool) := {r | z (bitFlip r) < z r}
  have hAm : MeasurableSet A :=
    ((hz_meas.comp bitFlip.continuous.measurable).prodMk hz_meas)
      (measurableSet_lt_of_measurable_add hadd)
  have hA_compl : Aᶜ = bitFlip ⁻¹' A := by
    ext r
    simp only [A, mem_compl_iff, mem_ofPred_eq, not_lt, mem_preimage, bitFlip_bitFlip]
    exact ⟨fun hle ↦ lt_of_le_of_ne hle fun heq ↦ bitFlip_ne_self r (hzinj heq.symm), le_of_lt⟩
  exact fairCoinMeasure_eq_half_of_compl_eq_preimage hAm hA_compl

/-- Exponential tail-separation bound for `claimTwoLimit`: for all `n` and `k`, the fair-coin
probability that `z_{r'} < z_r` and `⌊z_r / z_{r'}⌋ < y_n` is strictly less than `2⁻¹ ^ k`. -/
theorem claimTwo_subclaimTwo [ContinuousMul M]
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) {c : M} (hc : c ∉ countableCut M)
    (n k : ℕ) :
    fairCoinMeasure
      {r | claimTwoLimit hadd hmul hc (bitFlip r) < claimTwoLimit hadd hmul hc r ∧
        arithFloorDiv (claimTwoLimit hadd hmul hc r)
          (claimTwoLimit hadd hmul hc (bitFlip r)) < claimTwoSeq hadd hmul hc n} <
      (2 : ℝ≥0∞)⁻¹ ^ k := by
  obtain ⟨hsor, hcan, ⟨hsucc⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := hsor
  have : CanonicallyOrderedAdd M := hcan
  have : SuccAddOrder M := hsucc
  exact fairCoinMeasure_mul_claim (pow2_pos (c ^ 2)) (one_lt_claimTwoSeq_zero hadd hmul hc)
    (claimTwoSeq_pow_five_lt hadd hmul hc) (mulBoundHyp_claimTwoSeq hadd hmul hc)
    (measurableSet_lt_of_measurable_add hadd) n k

end ClaimTwoMetric

private theorem false_of_continuousMul_qIDelta0Exp
    {M : Type*} [TopologicalSpace M] [PolishSpace M] [MeasurableSpace M] [BorelSpace M]
    [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ qIDelta0ExpTheory]
    [ContinuousMul M] (hunc : ¬ Countable M)
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2) : False := by
  let mMet : TopologicalSpace.UpgradedIsCompletelyMetrizableSpace M :=
    TopologicalSpace.upgradeIsCompletelyMetrizable M
  obtain ⟨hsor, hcan, ⟨hsucc⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have : IsStrictOrderedRing M := hsor
  have : CanonicallyOrderedAdd M := hcan
  have : SuccAddOrder M := hsucc
  have hmul : Measurable fun p : M × M ↦ p.1 * p.2 := continuous_mul.measurable
  obtain ⟨c, hc⟩ := exists_notMem_countableCut hunc hadd
  exact false_of_mulCantorSeries (pow2_pos (c ^ 2)) (one_lt_claimTwoSeq_zero hadd hmul hc)
    (claimTwoSeq_pow_five_lt hadd hmul hc) (mulBoundHyp_claimTwoSeq hadd hmul hc)
    (measurableSet_lt_of_measurable_add hadd)

/-- Structure-level discontinuity of multiplication in any uncountable Polish model of
`qIDelta0ExpTheory` with Borel addition. -/
theorem claimTwo_of_structure (M : Type*) [TopologicalSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M] [Language.arithmetic.Structure M] [M ⊨ qIDelta0ExpTheory]
    (hunc : ¬ Countable M)
    (hadd : Measurable fun p : M × M ↦
      Language.Structure.funMap (L := Language.arithmetic) addFunc ![p.1, p.2]) :
    ¬ Continuous (fun p : M × M ↦
      Language.Structure.funMap (L := Language.arithmetic) mulFunc ![p.1, p.2]) := by
  intro hcmul
  let mSemi : CommSemiring M := commSemiringOfPaMinus M
  let mOrd : LinearOrder M := linearOrderOfPaMinus M
  let mCompat : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  have hcmul' : ContinuousMul M := ⟨(funMap_mul_eq_mul M) ▸ hcmul⟩
  have hadd' : Measurable fun p : M × M ↦ p.1 + p.2 := (funMap_add_eq_add M) ▸ hadd
  exact false_of_continuousMul_qIDelta0Exp hunc hadd'

/-- In any model of `qIDelta0ExpTheory` on an uncountable Polish space whose addition is Borel
measurable, multiplication is not continuous. -/
theorem claimTwo (M : Type*) [TopologicalSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [Zero M] [One M] [Add M] [Mul M] [LE M] [CompatibleArithmetic M]
    [M ⊨ qIDelta0ExpTheory] (hunc : ¬ Countable M)
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2) :
    ¬ Continuous (fun p : M × M ↦ p.1 * p.2) := by
  have h := claimTwo_of_structure M hunc ((funMap_add_eq_add M).symm ▸ hadd)
  rwa [funMap_mul_eq_mul M] at h

/-- Typeclass form of `claimTwo`: no uncountable Polish model of `qIDelta0ExpTheory` with Borel
addition satisfies `ContinuousMul M`. -/
theorem claimTwo_not_continuousMul (M : Type*) [TopologicalSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [Zero M] [One M] [Add M] [Mul M] [LE M] [CompatibleArithmetic M]
    [M ⊨ qIDelta0ExpTheory] (hunc : ¬ Countable M)
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2) :
    ¬ ContinuousMul M :=
  fun ⟨hc⟩ ↦ claimTwo M hunc hadd hc

/-- Structure-level topological Tennenbaum theorem: in any model of `qIDelta0ExpTheory` on an
uncountable Polish space with Borel addition and multiplication, neither addition nor
multiplication is continuous. -/
theorem theoremTwo_of_structure (M : Type*) [TopologicalSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M] [Language.arithmetic.Structure M] [M ⊨ qIDelta0ExpTheory]
    (hunc : ¬ Countable M)
    (hadd : Measurable fun p : M × M ↦
      Language.Structure.funMap (L := Language.arithmetic) addFunc ![p.1, p.2])
    (hmul : Measurable fun p : M × M ↦
      Language.Structure.funMap (L := Language.arithmetic) mulFunc ![p.1, p.2]) :
    ¬ Continuous (fun p : M × M ↦
      Language.Structure.funMap (L := Language.arithmetic) addFunc ![p.1, p.2]) ∧
    ¬ Continuous (fun p : M × M ↦
      Language.Structure.funMap (L := Language.arithmetic) mulFunc ![p.1, p.2]) :=
  ⟨claimOne_of_structure M hunc hmul, claimTwo_of_structure M hunc hadd⟩

/-- Topological Tennenbaum theorem: in any model of `qIDelta0ExpTheory` on an uncountable Polish
space whose addition and multiplication are Borel measurable, neither addition nor multiplication
is continuous. -/
theorem theoremTwo (M : Type*) [TopologicalSpace M] [PolishSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [Zero M] [One M] [Add M] [Mul M] [LE M] [CompatibleArithmetic M]
    [M ⊨ qIDelta0ExpTheory] (hunc : ¬ Countable M)
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) :
    ¬ Continuous (fun p : M × M ↦ p.1 + p.2) ∧
      ¬ Continuous (fun p : M × M ↦ p.1 * p.2) :=
  ⟨claimOne M hunc hmul, claimTwo M hunc hadd⟩

/-- Typeclass form of `theoremTwo`: in any uncountable Polish Borel model of `qIDelta0ExpTheory`,
neither `ContinuousAdd M` nor `ContinuousMul M` holds. -/
theorem theoremTwo_not_continuousAdd_not_continuousMul (M : Type*) [TopologicalSpace M]
    [PolishSpace M] [MeasurableSpace M] [BorelSpace M]
    [Zero M] [One M] [Add M] [Mul M] [LE M] [CompatibleArithmetic M]
    [M ⊨ qIDelta0ExpTheory] (hunc : ¬ Countable M)
    (hadd : Measurable fun p : M × M ↦ p.1 + p.2)
    (hmul : Measurable fun p : M × M ↦ p.1 * p.2) :
    ¬ ContinuousAdd M ∧ ¬ ContinuousMul M :=
  ⟨claimOne_not_continuousAdd M hunc hmul, claimTwo_not_continuousMul M hunc hadd⟩

/-- No uncountable Polish space supports a topological model of first-order Peano arithmetic
`peanoTheory`. -/
theorem not_topological_peano_of_uncountable_polish (M : Type*) [TopologicalSpace M]
    [PolishSpace M] (hunc : ¬ Countable M) :
    ¬ ∃ (_ : Language.arithmetic.Structure M),
      (M ⊨ peanoTheory) ∧
      Continuous (fun p : M × M ↦
        Language.Structure.funMap (L := Language.arithmetic) addFunc ![p.1, p.2]) ∧
      Continuous (fun p : M × M ↦
        Language.Structure.funMap (L := Language.arithmetic) mulFunc ![p.1, p.2]) := by
  rintro ⟨_, _, hcadd, hcmul⟩
  let mMeas : MeasurableSpace M := borel M
  have hborel : BorelSpace M := ⟨rfl⟩
  have hexp : M ⊨ qIDelta0ExpTheory := models_qIDelta0ExpTheory_of_models_peanoTheory M
  exact (theoremTwo_of_structure M hunc hcadd.measurable hcmul.measurable).1 hcadd

/-- Sharpness of the uncountability hypothesis: discrete `ℕ` is a countable Polish Borel model of
`qIDelta0ExpTheory` and `qIOpenTheory` in which both `+` and `*` are continuous (and Borel
measurable). -/
theorem nat_countable_polish_qIDelta0Exp_witness :
    Countable ℕ ∧ PolishSpace ℕ ∧ BorelSpace ℕ ∧
      (ℕ ⊨ qIDelta0ExpTheory) ∧ (ℕ ⊨ qIOpenTheory) ∧
      Continuous (fun p : ℕ × ℕ ↦ p.1 + p.2) ∧
      Continuous (fun p : ℕ × ℕ ↦ p.1 * p.2) ∧
      Measurable (fun p : ℕ × ℕ ↦ p.1 + p.2) ∧
      Measurable (fun p : ℕ × ℕ ↦ p.1 * p.2) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    continuous_add, continuous_mul, continuous_add.measurable, continuous_mul.measurable⟩

end Papers.arxiv_2311_13699
