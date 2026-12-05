module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lizhou Fan, Wenyue Hua, Lingyao Li, Haoyang
   Ling, Yongfeng Zhang, "NPHardEval: Dynamic Benchmark on Reasoning Ability of Large Language
   Models via Complexity Classes", arXiv:2312.14890, https://arxiv.org/abs/2312.14890. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14890.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Benchmark Difficulty Scaling, Synthesis Feasibility, and Evaluation Metrics (`arXiv:2312.14890`)

Formalizes the mathematical properties of the difficulty-progression schedule (§3.2,
`paper.tex:326`), simple-graph synthesis feasibility (§3.3, `paper.tex:336`), Weighted Accuracy and
Failure Rate evaluation metrics (§4.4, `paper.tex:413-419`), performance-decay Chebyshev bounds
(§5.1, `paper.tex:450`), and binary-decision random-guessing score inflation (§6.1,
`paper.tex:615`), proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2312_14890

/-! ### Sections 3.2 & 3.3: `GCP-D` 10-level progression and simple-graph feasibility -/

/-- Level 1 (`0 : Fin 10`) of `GCP-D` has `6` vertices and `6` edges (`paper.tex:326`). -/
public theorem gcpDifficulty_first_level :
    gcpDifficultyNodes 0 = 6 ∧ gcpDifficultyEdges 0 = 6 :=
  ⟨rfl, rfl⟩

/-- Level 10 (`9 : Fin 10`) of `GCP-D` has `15` vertices and `24` edges (`paper.tex:326`). -/
public theorem gcpDifficulty_last_level :
    gcpDifficultyNodes 9 = 15 ∧ gcpDifficultyEdges 9 = 24 :=
  ⟨rfl, rfl⟩

/-- Each subsequent difficulty level adds `1` vertex and `2` edges (`paper.tex:326`). -/
public theorem gcpDifficulty_step (i : Fin 9) :
    gcpDifficultyNodes i.succ = gcpDifficultyNodes i.castSucc + 1 ∧
      gcpDifficultyEdges i.succ = gcpDifficultyEdges i.castSucc + 2 :=
  gcpDifficulty_step_eq i

/-- At every difficulty level `1..10`, the prescribed edge count `2i + 6` fits within the maximum
number `(n.choose 2)` of edges of a simple loopless undirected graph on `n = i + 6` vertices
(`paper.tex:326, 336`). -/
public theorem gcpDifficultyEdges_le_choose_two (level : Fin 10) :
    gcpDifficultyEdges level ≤ (gcpDifficultyNodes level).choose 2 := by
  fin_cases level <;> decide

/-- **Graph Synthesis Feasibility (`paper.tex:326, 336`)**: for every difficulty level `1..10`,
there exists a simple undirected graph (no self-loops, no duplicate edges) on
`gcpDifficultyNodes level` vertices with exact edge count `gcpDifficultyEdges level`. -/
public theorem exists_simpleGraph_at_gcpDifficulty (level : Fin 10) :
    ∃ (G : SimpleGraph (Fin (gcpDifficultyNodes level))) (_ : DecidableRel G.Adj),
      G.edgeFinset.card = gcpDifficultyEdges level := by
  classical
  let n := gcpDifficultyNodes level
  have hcardTop : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hle : gcpDifficultyEdges level ≤ (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by
    rw [hcardTop]
    exact gcpDifficultyEdges_le_choose_two level
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hle
  let G : SimpleGraph (Fin n) := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))
  refine ⟨G, inferInstance, ?_⟩
  have hNoDiag : Disjoint (E : Set (Sym2 (Fin n))) Sym2.diagSet := by
    rw [Set.disjoint_left]
    intro e heE hDiag
    have heTop : e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := by
      simpa [SimpleGraph.mem_edgeFinset] using hEsub heE
    exact SimpleGraph.not_isDiag_of_mem_edgeSet _ heTop hDiag
  have hEdgeSet : G.edgeSet = (E : Set (Sym2 (Fin n))) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, hNoDiag.sdiff_eq_left]
  convert hEcard using 1
  congr 1
  ext e
  exact (@SimpleGraph.mem_edgeFinset (Fin n) G e G.fintypeEdgeSet).trans
    (by rw [hEdgeSet]; exact Finset.mem_coe)

/-! ### Section 4.4: Weighted Accuracy (`WA`) and Failure Rate (`FR`) (`paper.tex:413-419`) -/

/-- Linear difficulty weight `w_i = i` (`1, 2, …, 10` on `0`-indexed `Fin 10`) over any semiring
`R` (`paper.tex:413-415`). -/
@[expose]
public def linearLevelWeight {R : Type*} [Semiring R] (level : Fin 10) : R :=
  (level.1 : R) + 1

/-- **Weighted Accuracy (`WA`, `paper.tex:414-415`)** over `n` difficulty levels:
`WA(w, A) = (∑_i w_i * A_i) / (∑_i w_i)`. -/
@[expose]
public def weightedAccuracy {F : Type*} [Field F] {n : ℕ} (w A : Fin n → F) : F :=
  (∑ i : Fin n, w i * A i) / (∑ i : Fin n, w i)

/-- Unweighted mean accuracy `(∑_i A_i) / n` across `n` difficulty levels. -/
@[expose]
public def meanAccuracy {F : Type*} [Field F] {n : ℕ} (A : Fin n → F) : F :=
  (∑ i : Fin n, A i) / (n : F)

/-- **Failure Rate (`FR`, `paper.tex:418-419`)**: `FR(f) = (∑_{i=1}^{10} f_i) / 100`, where `f i`
is the number of failed attempts out of `10` at difficulty level `i`. -/
@[expose]
public def failureRate {F : Type*} [Field F] (f : Fin 10 → ℕ) : F :=
  (∑ i : Fin 10, (f i : F)) / 100

private theorem univ_fin10_eq :
    (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by
  decide

/-- The linear difficulty weights `1, 2, …, 10` sum to `55` (`paper.tex:413-415`). -/
public theorem sum_linearLevelWeight_eq_55 {R : Type*} [CommSemiring R] :
    (∑ i : Fin 10, linearLevelWeight (R := R) i) = 55 := by
  rw [univ_fin10_eq]
  simp [linearLevelWeight]
  norm_num

/-- In any strict ordered field, the sum of `linearLevelWeight` is strictly positive (`55 > 0`). -/
public theorem sum_linearLevelWeight_pos {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    (0 : F) < ∑ i : Fin 10, linearLevelWeight (R := F) i := by
  rw [sum_linearLevelWeight_eq_55]
  norm_num

/-- `linearLevelWeight` is strictly increasing (hence monotone) across difficulty levels `1..10`. -/
public theorem strictMono_linearLevelWeight {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    StrictMono (linearLevelWeight (R := F)) := by
  intro i j hij
  simp only [linearLevelWeight]
  have hlt : (i.1 : F) < (j.1 : F) := Nat.cast_lt.mpr hij
  linarith

section OrderedFieldMetrics

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Weighted Accuracy is non-negative when weights are non-negative with positive total weight and
level accuracies satisfy `0 ≤ A i` (`paper.tex:414`). -/
public theorem weightedAccuracy_nonneg {n : ℕ} {w A : Fin n → F}
    (hw : ∀ i, 0 ≤ w i) (hwSum : 0 < ∑ i, w i) (hA : ∀ i, 0 ≤ A i) :
    0 ≤ weightedAccuracy w A :=
  div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hA i)) hwSum.le

/-- Weighted Accuracy is at most `1` when weights are non-negative with positive total weight and
level accuracies satisfy `A i ≤ 1` (`paper.tex:414`). -/
public theorem weightedAccuracy_le_one {n : ℕ} {w A : Fin n → F}
    (hw : ∀ i, 0 ≤ w i) (hwSum : 0 < ∑ i, w i) (hA : ∀ i, A i ≤ 1) :
    weightedAccuracy w A ≤ 1 := by
  rw [weightedAccuracy, div_le_one hwSum]
  calc ∑ i : Fin n, w i * A i
      ≤ ∑ i : Fin n, w i * 1 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hA i) (hw i)
    _ = ∑ i : Fin n, w i := by simp

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Constant per-level accuracy `c` yields `weightedAccuracy w (fun _ => c) = c` for any weights
with nonzero sum (`paper.tex:414, 509`). -/
public theorem weightedAccuracy_const {n : ℕ} {w : Fin n → F} (hwSum : (∑ i, w i) ≠ 0) (c : F) :
    weightedAccuracy w (fun _ => c) = c := by
  rw [weightedAccuracy, ← Finset.sum_mul, mul_comm, mul_div_assoc, div_self hwSum, mul_one]

/-- Weighted Accuracy is monotone in the per-level accuracy vector `A`. -/
@[gcongr]
public theorem weightedAccuracy_mono {n : ℕ} {w A₁ A₂ : Fin n → F}
    (hw : ∀ i, 0 ≤ w i) (hwSum : 0 < ∑ i, w i) (hA : ∀ i, A₁ i ≤ A₂ i) :
    weightedAccuracy w A₁ ≤ weightedAccuracy w A₂ :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hA i) (hw i))
    hwSum.le

/-- **Performance-Decay Chebyshev Bound (`paper.tex:414, 450`)**: whenever difficulty weights `w`
are monotone increasing (`w_1 ≤ … ≤ w_n`) and model accuracy `A` is antitone (`A_1 ≥ … ≥ A_n`,
reflecting performance decay as difficulty increases), Weighted Accuracy does not exceed unweighted
mean accuracy. -/
public theorem weightedAccuracy_le_meanAccuracy_of_antitone {n : ℕ} (hn : 0 < n)
    {w A : Fin n → F} (hwSum : 0 < ∑ i, w i) (hwMono : Monotone w) (hAAnti : Antitone A) :
    weightedAccuracy w A ≤ meanAccuracy A := by
  have hnF : (0 : F) < (n : F) := Nat.cast_pos.mpr hn
  have hAnti : Antivary w A := antivary_iff_forall_mul_nonpos.mpr fun i j => by
    rcases le_total i j with hij | hji
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hwMono hij))
        (sub_nonpos.mpr (hAAnti hij))
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hwMono hji))
        (sub_nonneg.mpr (hAAnti hji))
  have hCheb := hAnti.card_smul_sum_le_sum_smul_sum
  simp only [Fintype.card_fin, nsmul_eq_mul, smul_eq_mul] at hCheb
  rw [weightedAccuracy, meanAccuracy, div_le_div_iff₀ hwSum hnF]
  linarith

/-- Failure Rate lies in `[0, 1]` whenever each difficulty level records at most `10` failed trials
out of `10` (`paper.tex:418-419`). -/
public theorem failureRate_bounds {f : Fin 10 → ℕ} (hf : ∀ i, f i ≤ 10) :
    0 ≤ failureRate (F := F) f ∧ failureRate (F := F) f ≤ 1 := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => Nat.cast_nonneg (f i)) (by norm_num), ?_⟩
  rw [failureRate, div_le_one (by norm_num)]
  have hsum : (∑ i : Fin 10, (f i : F)) ≤ ∑ _i : Fin 10, (10 : F) :=
    Finset.sum_le_sum fun i _ => by exact_mod_cast hf i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  norm_num at hsum
  linarith

/-- **Joint Accuracy–Failure Bound (`paper.tex:413-419, 459`)**: when `c i` correct answers and
`f i` unparseable failures out of `10` trials at level `i` satisfy `c i + f i ≤ 10`, the unweighted
mean accuracy and Failure Rate sum to at most `1`. -/
public theorem meanAccuracy_add_failureRate_le_one {c f : Fin 10 → ℕ}
    (hcf : ∀ i, c i + f i ≤ 10) :
    meanAccuracy (fun i : Fin 10 => (c i : F) / 10) + failureRate (F := F) f ≤ 1 := by
  rw [meanAccuracy, failureRate]
  have hsum : (∑ i : Fin 10, ((c i : F) + (f i : F))) ≤ ∑ _i : Fin 10, (10 : F) :=
    Finset.sum_le_sum fun i _ => by exact_mod_cast hcf i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hdiv : (∑ i : Fin 10, (c i : F) / 10) = (∑ i : Fin 10, (c i : F)) / 10 :=
    (Finset.sum_div _ _ _).symm
  rw [hdiv]
  norm_num at hsum ⊢
  linarith

/-! ### Section 6.1: Random-guessing inflation on binary decision tasks (`paper.tex:615`) -/

/-- Expected single-instance accuracy of a uniform random `{false, true}` guesser against ground
truth `truth : Bool` (`paper.tex:615`). -/
@[expose]
public def binaryRandomGuessAccuracy (truth : Bool) : F :=
  ((if false == truth then (1 : F) else 0) + (if true == truth then (1 : F) else 0)) / 2

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- A uniform random `{false, true}` guesser achieves expected accuracy `1 / 2` regardless of
whether the ground-truth decision answer is `true` or `false` (`paper.tex:615`). -/
public theorem binaryRandomGuessAccuracy_eq_half (truth : Bool) :
    binaryRandomGuessAccuracy (F := F) truth = 1 / 2 := by
  cases truth <;> simp [binaryRandomGuessAccuracy]

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- **Binary Decision Random-Guessing Inflation (`paper.tex:615`)**: across any sequence of ground
truths `truths : Fin n → Bool` and any weights `w` with nonzero sum, uniform random binary guessing
achieves expected Weighted Accuracy `1 / 2` without performing valid reasoning. -/
public theorem weightedAccuracy_binaryRandomGuess {n : ℕ} {w : Fin n → F}
    (hwSum : (∑ i, w i) ≠ 0) (truths : Fin n → Bool) :
    weightedAccuracy w (fun i => binaryRandomGuessAccuracy (F := F) (truths i)) = 1 / 2 := by
  simp_rw [binaryRandomGuessAccuracy_eq_half]
  exact weightedAccuracy_const hwSum (1 / 2)

end OrderedFieldMetrics

/-! ### Non-degenerate witness instantiations -/

/-- Concrete strictly decaying 10-level accuracy profile `(10 - i) / 10` over `ℚ`. -/
@[expose]
public def sampleDecayingAccuracy (i : Fin 10) : ℚ :=
  (10 - (i.1 : ℚ)) / 10

/-- Joint non-vacuity witness for `weightedAccuracy_le_meanAccuracy_of_antitone`: under
`linearLevelWeight` and `sampleDecayingAccuracy`, all hypotheses hold simultaneously and
`weightedAccuracy` (`2 / 5`) is strictly below `meanAccuracy` (`11 / 20`). -/
public theorem nonvacuity_weightedAccuracy_strict_lt_meanAccuracy :
    (0 : ℚ) < (∑ i : Fin 10, linearLevelWeight i) ∧
      Monotone (linearLevelWeight (R := ℚ)) ∧
      Antitone sampleDecayingAccuracy ∧
      weightedAccuracy (linearLevelWeight (R := ℚ)) sampleDecayingAccuracy = 2 / 5 ∧
      meanAccuracy sampleDecayingAccuracy = 11 / 20 ∧
      weightedAccuracy (linearLevelWeight (R := ℚ)) sampleDecayingAccuracy <
        meanAccuracy sampleDecayingAccuracy := by
  have hWA : weightedAccuracy (linearLevelWeight (R := ℚ)) sampleDecayingAccuracy = 2 / 5 := by
    rw [weightedAccuracy, univ_fin10_eq]
    simp [linearLevelWeight, sampleDecayingAccuracy]
    norm_num
  have hMA : meanAccuracy sampleDecayingAccuracy = 11 / 20 := by
    rw [meanAccuracy, univ_fin10_eq]
    simp [sampleDecayingAccuracy]
    norm_num
  refine ⟨sum_linearLevelWeight_pos, strictMono_linearLevelWeight.monotone, ?_, hWA, hMA, ?_⟩
  · intro i j hij
    simp only [sampleDecayingAccuracy]
    have hle : (i.1 : ℚ) ≤ (j.1 : ℚ) := Nat.cast_le.mpr hij
    linarith
  · rw [hWA, hMA]
    norm_num

end Papers.arxiv_2312_14890
