module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Cembrano, Svenja M. Griesbach,
   Maximilian J. Stahlberg, "Deterministic Impartial Selection with Weights", arXiv:2310.14991,
   https://arxiv.org/abs/2310.14991, DOI: https://doi.org/10.1145/3677177. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2310_14991.Defs
public import Papers.arxiv_2310_14991.PartitionSystems

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Impartial Selection (Section 4)

This module formalizes Section 4 of *Deterministic Impartial Selection with Weights*
(Cembrano, Griesbach, and Stahlberg, `arXiv:2310.14991`):

- Modified scores `modifiedScore` (`\hat{\sigma}_{S_1^p}(j; A)`) and lexicographic tie-breaking
  argmax `lexMax`.
- Algorithm 1: `selectMechanism` (parameterized by any
  `PartitionSystem`) and `selectMech` (`\textsc{Select}_k`, using `canonicalPartitionSystem`).
- Lemma 4.2: `lemma_bound_nice`, proving impartiality and
  `(1 / b)`-optimality of `\textsc{Select}_k`.
- Algorithm 2: `padWeightMatrix` and `genSelectionMechanism`
  (`\textsc{Gen}_{\mathrm{Alg}, k}`).
- Lemma 4.3: `lemma_bounds_extension`, proving
  impartiality and `(\tilde{k} / k) \tilde{\alpha}`-optimality of `\textsc{Gen}_{\mathrm{Alg}, k}`.
- Theorem 4.1: `theorem_main`, establishing the main approximation guarantee
  `\alpha = (k - k \bmod 2) / (k \lceil 2n / (k - k \bmod 2) \rceil)` for `1 < k < n` and
  `k - k \bmod 2 \ge 2\sqrt{n}`, together with the `2 / k` lower bound remark.
- Theorem 4.4: `theorem_tightness`, proving that the `(1 / b)` analysis
  of `\textsc{Select}_k` is tight.

## Main definitions

- `modifiedScore`: deduplicated candidate score `\hat{\sigma}_{S_1^p}(j; A)`.
- `selectMechanism`, `selectMech`: Algorithm 1 (`\textsc{Select}_k`).
- `padWeightMatrix`, `genSelectionMechanism`: Algorithm 2 (`\textsc{Gen}_{\mathrm{Alg}, k}`).

## Main results

- `lemma_bound_nice`: Lemma 4.2.
- `lemma_bounds_extension`: Lemma 4.3.
- `theorem_main`: Theorem 4.1.
- `theorem_main_alpha_ge_two_div_k`: lower bound `\alpha \ge 2 / k`.
- `theorem_tightness`: Theorem 4.4.
-/

public section

open scoped Finset

namespace Papers.arxiv_2310_14991

/-! ### Modified scores and lexicographic maximizer -/

/-- The modified score `\hat{\sigma}_{S_1^p}(j; A)` of agent `j` in partition `p`
(Algorithm 1, Section 4): equals `\sigma_{S_1^{l(j)}}(j)` when `p = l(j)`, equals
`\sigma_{S_1^{r(j)} \setminus S_1^{l(j)}}(j)` when `p = r(j)`, and `0` otherwise. -/
noncomputable def modifiedScore {n k b : ℕ} (S : PartitionSystem (Fin n) k b)
    (A : WeightMatrix n) (p : Fin k) (j : Fin n) : ℝ :=
  if p = S.leftIdx j then
    agentScoreRestricted A (S.voters (S.leftIdx j)) j
  else if p = S.rightIdx j then
    agentScoreRestricted A (S.voters (S.rightIdx j) \ S.voters (S.leftIdx j)) j
  else
    0

/-- Modified score at the first candidacy `l(j)`. -/
theorem modifiedScore_leftIdx {n k b : ℕ} (S : PartitionSystem (Fin n) k b)
    (A : WeightMatrix n) (j : Fin n) :
    modifiedScore S A (S.leftIdx j) j = agentScoreRestricted A (S.voters (S.leftIdx j)) j := by
  simp [modifiedScore]

/-- Modified score at the second candidacy `r(j)`. -/
theorem modifiedScore_rightIdx {n k b : ℕ} (S : PartitionSystem (Fin n) k b)
    (A : WeightMatrix n) (j : Fin n) :
    modifiedScore S A (S.rightIdx j) j =
      agentScoreRestricted A (S.voters (S.rightIdx j) \ S.voters (S.leftIdx j)) j := by
  have hne : S.rightIdx j ≠ S.leftIdx j := (S.leftIdx_ne_rightIdx j).symm
  simp [modifiedScore, hne]

/-- Every modified score is non-negative. -/
theorem modifiedScore_nonneg {n k b : ℕ} (S : PartitionSystem (Fin n) k b)
    (A : WeightMatrix n) (p : Fin k) (j : Fin n) : 0 ≤ modifiedScore S A p j := by
  unfold modifiedScore
  split_ifs
  · exact agentScoreRestricted_nonneg A _ j
  · exact agentScoreRestricted_nonneg A _ j
  · exact le_rfl

/-- Equation (4): the modified scores of agent `j` across
its two candidacies sum to its exact total score `\sigma(j; A)`. -/
theorem modifiedScore_left_add_right {n k b : ℕ} (S : PartitionSystem (Fin n) k b)
    (A : WeightMatrix n) (j : Fin n) :
    modifiedScore S A (S.leftIdx j) j + modifiedScore S A (S.rightIdx j) j = agentScore A j := by
  rw [modifiedScore_leftIdx, modifiedScore_rightIdx, agentScoreRestricted_add_sdiff,
    S.voters_union_leftIdx_rightIdx, agentScoreRestricted_erase_self]

/-- Every modified score is at most the agent's total score. -/
theorem modifiedScore_le_agentScore {n k b : ℕ} (S : PartitionSystem (Fin n) k b)
    (A : WeightMatrix n) (p : Fin k) (j : Fin n) :
    modifiedScore S A p j ≤ agentScore A j := by
  unfold modifiedScore
  split_ifs
  · exact agentScoreRestricted_le_agentScore A _ j
  · exact agentScoreRestricted_le_agentScore A _ j
  · exact agentScore_nonneg A j

/-- Impartiality invariance of modified scores: if `A_{-v} = A'_{-v}` and `v ∈ S_2^p`, then
`\hat{\sigma}_{S_1^p}(j; A) = \hat{\sigma}_{S_1^p}(j; A')` for every agent `j`. -/
theorem modifiedScore_congr_of_agreesExcept {n k b : ℕ} (S : PartitionSystem (Fin n) k b)
    {A A' : WeightMatrix n} {v : Fin n} (hA : AgreesExcept A A' v) {p : Fin k}
    (hv : v ∈ S.cand p) (j : Fin n) :
    modifiedScore S A p j = modifiedScore S A' p j := by
  have hv_not : v ∉ S.voters p := by simp [hv]
  unfold modifiedScore
  split_ifs with h1 h2
  · rw [← h1]
    exact agentScoreRestricted_congr_of_agreesExcept hA hv_not j
  · rw [← h2]
    exact agentScoreRestricted_congr_of_agreesExcept hA
      (fun hv_mem ↦ hv_not (Finset.mem_sdiff.mp hv_mem).1) j
  · rfl

/-- Unique lexicographic maximizer of `(val j, j)` over a nonempty finite set `T` in a linear
order `α`. -/
noncomputable def lexMax {α : Type*} [LinearOrder α] (T : Finset α) (hne : T.Nonempty)
    (val : α → ℝ) : α :=
  (Finset.exists_max_image T (fun j ↦ toLex (val j, j)) hne).choose

/-- `lexMax T hne val` belongs to `T`. -/
theorem lexMax_mem {α : Type*} [LinearOrder α] (T : Finset α) (hne : T.Nonempty) (val : α → ℝ) :
    lexMax T hne val ∈ T :=
  (Finset.exists_max_image T (fun j ↦ toLex (val j, j)) hne).choose_spec.1

/-- `lexMax T hne val` lexicographically maximizes `(val j, j)` over `T`. -/
theorem le_lexMax {α : Type*} [LinearOrder α] (T : Finset α) (hne : T.Nonempty) (val : α → ℝ)
    {j : α} (hj : j ∈ T) :
    toLex (val j, j) ≤ toLex (val (lexMax T hne val), lexMax T hne val) :=
  (Finset.exists_max_image T (fun x ↦ toLex (val x, x)) hne).choose_spec.2 j hj

/-- The first coordinate `val` is maximized at `lexMax T hne val`. -/
theorem val_le_val_lexMax {α : Type*} [LinearOrder α] (T : Finset α) (hne : T.Nonempty)
    (val : α → ℝ) {j : α} (hj : j ∈ T) : val j ≤ val (lexMax T hne val) := by
  have hlex := le_lexMax T hne val hj
  rcases Prod.Lex.le_iff.mp hlex with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Uniqueness of the lexicographic maximizer: any `i ∈ T` attaining the lexicographic maximum
equals `lexMax T hne val`. -/
theorem eq_lexMax_of_forall_le {α : Type*} [LinearOrder α] {T : Finset α} {hne : T.Nonempty}
    {val : α → ℝ} {i : α} (hi : i ∈ T)
    (hmax : ∀ j ∈ T, toLex (val j, j) ≤ toLex (val i, i)) :
    i = lexMax T hne val := by
  have h1 : toLex (val i, i) ≤ toLex (val (lexMax T hne val), lexMax T hne val) :=
    le_lexMax T hne val hi
  have h2 : toLex (val (lexMax T hne val), lexMax T hne val) ≤ toLex (val i, i) :=
    hmax (lexMax T hne val) (lexMax_mem T hne val)
  have heq : toLex (val i, i) = toLex (val (lexMax T hne val), lexMax T hne val) :=
    le_antisymm h1 h2
  exact congrArg (fun p : ℝ ×ₗ α ↦ (ofLex p).2) heq

/-- Congruence of `lexMax` when two score functions agree on `T`. -/
theorem lexMax_congr {α : Type*} [LinearOrder α] (T : Finset α) (hne : T.Nonempty)
    {val val' : α → ℝ} (h : ∀ j ∈ T, val j = val' j) :
    lexMax T hne val = lexMax T hne val' := by
  refine eq_lexMax_of_forall_le (lexMax_mem T hne val) fun j hj ↦ ?_
  rw [← h j hj, ← h _ (lexMax_mem T hne val)]
  exact le_lexMax T hne val hj

/-- When `val` is constant on `T`, `lexMax T hne val` returns the largest index `T.max' hne`. -/
theorem lexMax_eq_max'_of_const {α : Type*} [LinearOrder α] (T : Finset α) (hne : T.Nonempty)
    {val : α → ℝ} {c : ℝ} (hc : ∀ j ∈ T, val j = c) :
    lexMax T hne val = T.max' hne := by
  symm
  refine eq_lexMax_of_forall_le (Finset.max'_mem T hne) fun j hj ↦ ?_
  rw [hc j hj, hc _ (Finset.max'_mem T hne)]
  exact Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, Finset.le_max' T j hj⟩)

/-! ### Algorithm 1 (`Select_k`) and Lemma 4.2 (`lem:bound-nice-n-k`) -/

/-- The candidate `i^p = \argmax_{j \in S_2^p} (\hat{\sigma}_{S_1^p}(j), j)` selected from
partition `p` in Algorithm 1. -/
noncomputable def selectCandidate {n k b : ℕ} (S : PartitionSystem (Fin n) k b) (hb : 0 < b)
    (A : WeightMatrix n) (p : Fin k) : Fin n :=
  lexMax (S.cand p) (Finset.card_pos.mp (by rw [S.card_cand p]; exact hb)) (modifiedScore S A p)

/-- `selectCandidate S hb A p` belongs to `S_2^p`. -/
theorem selectCandidate_mem {n k b : ℕ} (S : PartitionSystem (Fin n) k b) (hb : 0 < b)
    (A : WeightMatrix n) (p : Fin k) : selectCandidate S hb A p ∈ S.cand p :=
  lexMax_mem _ _ _

/-- Equation (5):
`\hat{\sigma}_{S_1^p}(i^p) ≥ \hat{\sigma}_{S_1^p}(j)` for every `j ∈ S_2^p`. -/
theorem modifiedScore_le_selectCandidate {n k b : ℕ} (S : PartitionSystem (Fin n) k b)
    (hb : 0 < b) (A : WeightMatrix n) (p : Fin k) {j : Fin n} (hj : j ∈ S.cand p) :
    modifiedScore S A p j ≤ modifiedScore S A p (selectCandidate S hb A p) :=
  val_le_val_lexMax _ _ _ hj

/-- **Algorithm 1:** the partition-based `(n, k)`-selection
mechanism `\textsc{Select}_k` associated with any robust balanced partition system `S`. -/
noncomputable def selectMechanism {n k b : ℕ} (S : PartitionSystem (Fin n) k b) (hb : 0 < b) :
    SelectionMechanism n k where
  select A := Finset.univ.image (selectCandidate S hb A)
  card_le A := Finset.card_image_le.trans (by simp)

/-- The canonical `\textsc{Select}_k` mechanism using the normalized partition system
`\mathcal{S}(n, k)` with `S_2^0 = {j | j < b}`. -/
noncomputable def selectMech {n k b : ℕ} (hk_pos : 0 < k) (hkn : k < n) (hk_even : 2 ∣ k)
    (hkb : k * b = 2 * n) (hb_le : b ≤ k / 2) : SelectionMechanism n k :=
  selectMechanism (canonicalPartitionSystem hk_pos hk_even hkb hb_le) (by
    have hmul : k * 2 < k * b := by omega
    have h2b : 2 < b := lt_of_mul_lt_mul_left hmul (Nat.zero_le k)
    omega)

/-- Impartiality of `selectMechanism` (first part of Lemma 4.2). -/
theorem selectMechanism_isImpartial {n k b : ℕ} (S : PartitionSystem (Fin n) k b) (hb : 0 < b) :
    (selectMechanism S hb).IsImpartial := by
  have hdir : ∀ A A' : WeightMatrix n, ∀ j : Fin n, AgreesExcept A A' j →
      j ∈ (selectMechanism S hb).select A → j ∈ (selectMechanism S hb).select A' := by
    intro A A' j hA hj
    rcases Finset.mem_image.mp hj with ⟨p, -, hpj⟩
    have hj_cand : j ∈ S.cand p := hpj ▸ selectCandidate_mem S hb A p
    have hcongr : selectCandidate S hb A p = selectCandidate S hb A' p :=
      lexMax_congr _ _ fun i _ ↦ modifiedScore_congr_of_agreesExcept S hA hj_cand i
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hcongr.symm.trans hpj⟩
  rw [SelectionMechanism.isImpartial_iff]
  intro A A' j hA
  exact ⟨hdir A A' j hA, hdir A' A j hA.symm⟩

/-- Equation (6): the sum of selected modified scores in `j`'s
two partitions is at least `\sigma(j; A)`. -/
theorem agentScore_le_modifiedScore_selected_pair {n k b : ℕ}
    (S : PartitionSystem (Fin n) k b) (hb : 0 < b) (A : WeightMatrix n) (j : Fin n) :
    agentScore A j ≤
      modifiedScore S A (S.leftIdx j) (selectCandidate S hb A (S.leftIdx j)) +
        modifiedScore S A (S.rightIdx j) (selectCandidate S hb A (S.rightIdx j)) := by
  rw [← modifiedScore_left_add_right S A j]
  exact add_le_add
    (modifiedScore_le_selectCandidate S hb A (S.leftIdx j) (S.mem_cand_leftIdx j))
    (modifiedScore_le_selectCandidate S hb A (S.rightIdx j) (S.mem_cand_rightIdx j))

/-- Equation (7): the total score of `selectMechanism` is at least
the sum of selected modified scores across all `k` partitions. -/
theorem sum_modifiedScore_selected_le_score {n k b : ℕ}
    (S : PartitionSystem (Fin n) k b) (hb : 0 < b) (A : WeightMatrix n) :
    ∑ p : Fin k, modifiedScore S A p (selectCandidate S hb A p) ≤
      score A ((selectMechanism S hb).select A) := by
  let X := (selectMechanism S hb).select A
  let P_L : Finset (Fin k) :=
    Finset.univ.filter fun p : Fin k ↦ p = S.leftIdx (selectCandidate S hb A p)
  let P_R : Finset (Fin k) :=
    Finset.univ.filter fun p : Fin k ↦ p = S.rightIdx (selectCandidate S hb A p)
  have hdisj : Disjoint P_L P_R := by
    rw [Finset.disjoint_left]
    intro p hpL hpR
    have h1 : p = S.leftIdx (selectCandidate S hb A p) := (Finset.mem_filter.mp hpL).2
    have h2 : p = S.rightIdx (selectCandidate S hb A p) := (Finset.mem_filter.mp hpR).2
    exact S.leftIdx_ne_rightIdx (selectCandidate S hb A p) (h1.symm.trans h2)
  have hunion : P_L ∪ P_R = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, P_L, P_R]
    exact (S.mem_cand_iff_eq_leftIdx_or_rightIdx _ p).mp (selectCandidate_mem S hb A p)
  have hL : ∑ p ∈ P_L, modifiedScore S A p (selectCandidate S hb A p) ≤
      ∑ j ∈ X, modifiedScore S A (S.leftIdx j) j := by
    have heq : ∑ p ∈ P_L, modifiedScore S A p (selectCandidate S hb A p) =
        ∑ p ∈ P_L, modifiedScore S A (S.leftIdx (selectCandidate S hb A p))
          (selectCandidate S hb A p) :=
      Finset.sum_congr rfl fun p hp ↦ by rw [← (Finset.mem_filter.mp hp).2]
    rw [heq]
    have hinj : Set.InjOn (selectCandidate S hb A) (P_L : Set (Fin k)) := by
      intro p₁ hp₁ p₂ hp₂ hcand
      have h1 : p₁ = S.leftIdx (selectCandidate S hb A p₁) := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂ = S.leftIdx (selectCandidate S hb A p₂) := (Finset.mem_filter.mp hp₂).2
      rw [h1, h2, hcand]
    rw [← Finset.sum_image (f := fun j ↦ modifiedScore S A (S.leftIdx j) j) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_image (Finset.subset_univ P_L))
      fun j _ _ ↦ modifiedScore_nonneg S A (S.leftIdx j) j
  have hR : ∑ p ∈ P_R, modifiedScore S A p (selectCandidate S hb A p) ≤
      ∑ j ∈ X, modifiedScore S A (S.rightIdx j) j := by
    have heq : ∑ p ∈ P_R, modifiedScore S A p (selectCandidate S hb A p) =
        ∑ p ∈ P_R, modifiedScore S A (S.rightIdx (selectCandidate S hb A p))
          (selectCandidate S hb A p) :=
      Finset.sum_congr rfl fun p hp ↦ by rw [← (Finset.mem_filter.mp hp).2]
    rw [heq]
    have hinj : Set.InjOn (selectCandidate S hb A) (P_R : Set (Fin k)) := by
      intro p₁ hp₁ p₂ hp₂ hcand
      have h1 : p₁ = S.rightIdx (selectCandidate S hb A p₁) := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂ = S.rightIdx (selectCandidate S hb A p₂) := (Finset.mem_filter.mp hp₂).2
      rw [h1, h2, hcand]
    rw [← Finset.sum_image (f := fun j ↦ modifiedScore S A (S.rightIdx j) j) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_image (Finset.subset_univ P_R))
      fun j _ _ ↦ modifiedScore_nonneg S A (S.rightIdx j) j
  calc
    ∑ p : Fin k, modifiedScore S A p (selectCandidate S hb A p)
        = ∑ p ∈ P_L ∪ P_R, modifiedScore S A p (selectCandidate S hb A p) := by rw [hunion]
    _ = (∑ p ∈ P_L, modifiedScore S A p (selectCandidate S hb A p)) +
          (∑ p ∈ P_R, modifiedScore S A p (selectCandidate S hb A p)) := Finset.sum_union hdisj
    _ ≤ (∑ j ∈ X, modifiedScore S A (S.leftIdx j) j) +
          (∑ j ∈ X, modifiedScore S A (S.rightIdx j) j) := add_le_add hL hR
    _ = ∑ j ∈ X, (modifiedScore S A (S.leftIdx j) j + modifiedScore S A (S.rightIdx j) j) :=
          (Finset.sum_add_distrib).symm
    _ = ∑ j ∈ X, agentScore A j :=
          Finset.sum_congr rfl fun j _ ↦ modifiedScore_left_add_right S A j
    _ = score A X := (score_eq_sum_agentScore A X).symm

/-- Approximation ratio `1 / b` of `selectMechanism` (second part of Lemma 4.2). -/
theorem selectMechanism_isAlphaOptimal {n k b : ℕ} (S : PartitionSystem (Fin n) k b)
    (hb : 0 < b) (hkn : k ≤ n) :
    (selectMechanism S hb).IsAlphaOptimal (1 / (b : ℝ)) := by
  rw [SelectionMechanism.isAlphaOptimal_iff]
  intro A
  let U := optSet hkn A
  obtain ⟨f, hdisj, hunion, hindep⟩ := S.exists_independent_partition U
  have hpart : ∀ t : Fin b, score A (f t) ≤ score A ((selectMechanism S hb).select A) := by
    intro t
    let Q := (f t).biUnion fun j ↦ ({S.leftIdx j, S.rightIdx j} : Finset (Fin k))
    have hpair_disj : Set.PairwiseDisjoint (f t : Set (Fin n))
        (fun j ↦ ({S.leftIdx j, S.rightIdx j} : Finset (Fin k))) := by
      intro u hu v hv huv
      rw [Function.onFun, Finset.disjoint_left]
      intro p hpu hpv
      have hu_cand : u ∈ S.cand p := (S.mem_cand_iff_eq_leftIdx_or_rightIdx u p).mpr (by
        simpa using hpu)
      have hv_cand : v ∈ S.cand p := (S.mem_cand_iff_eq_leftIdx_or_rightIdx v p).mpr (by
        simpa using hpv)
      exact hindep t u hu v hv huv p hu_cand hv_cand
    have hsum_Q :
        ∑ p ∈ Q, modifiedScore S A p (selectCandidate S hb A p) =
          ∑ j ∈ f t,
            (modifiedScore S A (S.leftIdx j) (selectCandidate S hb A (S.leftIdx j)) +
              modifiedScore S A (S.rightIdx j) (selectCandidate S hb A (S.rightIdx j))) := by
      rw [Finset.sum_biUnion hpair_disj]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_pair (S.leftIdx_ne_rightIdx j)
    calc
      score A (f t)
          = ∑ j ∈ f t, agentScore A j := score_eq_sum_agentScore A (f t)
      _ ≤ ∑ j ∈ f t,
            (modifiedScore S A (S.leftIdx j) (selectCandidate S hb A (S.leftIdx j)) +
              modifiedScore S A (S.rightIdx j) (selectCandidate S hb A (S.rightIdx j))) :=
            Finset.sum_le_sum fun j _ ↦ agentScore_le_modifiedScore_selected_pair S hb A j
      _ = ∑ p ∈ Q, modifiedScore S A p (selectCandidate S hb A p) := hsum_Q.symm
      _ ≤ ∑ p : Fin k, modifiedScore S A p (selectCandidate S hb A p) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Q)
              fun p _ _ ↦ modifiedScore_nonneg S A p _
      _ ≤ score A ((selectMechanism S hb).select A) :=
            sum_modifiedScore_selected_le_score S hb A
  have hsum_U : ∑ t : Fin b, score A (f t) = optScore k A := by
    rw [← score_optSet hkn A]
    change ∑ t : Fin b, score A (f t) = score A U
    have hunion' : Finset.univ.biUnion f = U := by
      ext x
      rw [← hunion]
      simp
    rw [← hunion', score_eq_sum_agentScore, Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun t _ ↦ score_eq_sum_agentScore A (f t)
    · intro t₁ _ t₂ _ hne
      exact hdisj hne
  have hmul : optScore k A ≤ (b : ℝ) * score A ((selectMechanism S hb).select A) := by
    calc
      optScore k A = ∑ t : Fin b, score A (f t) := hsum_U.symm
      _ ≤ ∑ _t : Fin b, score A ((selectMechanism S hb).select A) :=
            Finset.sum_le_sum fun t _ ↦ hpart t
      _ = (b : ℝ) * score A ((selectMechanism S hb).select A) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [one_div, inv_mul_le_iff₀ hb_pos]
  exact hmul

/-- **Lemma 4.2:** Under `k < n`, `2 ∣ k`, `k * b = 2 * n`, and
`b ≤ k / 2`, `\textsc{Select}_k` is an impartial and `(1 / b)`-optimal `(n, k)`-selection
mechanism. -/
theorem lemma_bound_nice {n k b : ℕ} (hk_pos : 0 < k) (hkn : k < n) (hk_even : 2 ∣ k)
    (hkb : k * b = 2 * n) (hb_le : b ≤ k / 2) :
    (selectMech hk_pos hkn hk_even hkb hb_le).IsImpartial ∧
      (selectMech hk_pos hkn hk_even hkb hb_le).IsAlphaOptimal (1 / (b : ℝ)) :=
  ⟨selectMechanism_isImpartial _ _, selectMechanism_isAlphaOptimal _ _ (le_of_lt hkn)⟩

/-! ### Algorithm 2 (`Gen`) and Lemma 4.3 (`lem:bounds-nice-not-nice-n-k`) -/

/-- Pad an `n × n` weight matrix `A` with zero rows and columns to obtain an `n' × n'` weight
matrix `\tilde{A}` (Algorithm 2 and Algorithm 4). -/
def padWeightMatrix {n : ℕ} (n' : ℕ) (A : WeightMatrix n) : WeightMatrix n' where
  entry i j :=
    if hi : i.val < n then
      if hj : j.val < n then A.entry ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      0
  nonneg i j := by
    split_ifs
    · exact A.nonneg _ _
    · exact le_rfl
    · exact le_rfl
  diag_zero i := by
    split_ifs
    · exact A.diag_zero _
    · rfl

/-- Padding preserves row agreement outside agent `i`. -/
theorem agreesExcept_padWeightMatrix {n n' : ℕ} (hnn' : n ≤ n') {A A' : WeightMatrix n}
    {i : Fin n} (hA : AgreesExcept A A' i) :
    AgreesExcept (padWeightMatrix n' A) (padWeightMatrix n' A') (Fin.castLE hnn' i) := by
  rw [agreesExcept_iff] at hA ⊢
  intro r hr c
  unfold padWeightMatrix
  dsimp only
  split_ifs with hrn hcn
  · refine hA ⟨r.val, hrn⟩ ?_ ⟨c.val, hcn⟩
    intro heq
    apply hr
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  · rfl
  · rfl

/-- For any original agent `j : Fin n`, its score in the padded matrix equals its score in `A`. -/
theorem agentScore_padWeightMatrix_castLE {n n' : ℕ} (hnn' : n ≤ n') (A : WeightMatrix n)
    (j : Fin n) :
    agentScore (padWeightMatrix n' A) (Fin.castLE hnn' j) = agentScore A j := by
  rw [agentScore_eq_sum, agentScore_eq_sum]
  unfold padWeightMatrix
  dsimp only
  have hfilt :
      ∑ i : Fin n',
        (if hi : i.val < n then
          if hj : (Fin.castLE hnn' j).val < n then A.entry ⟨i.val, hi⟩ ⟨(Fin.castLE hnn' j).val, hj⟩
          else 0
        else 0) =
      ∑ i ∈ (Finset.univ : Finset (Fin n')).filter (fun i : Fin n' ↦ i.val < n),
        if hi : i.val < n then A.entry ⟨i.val, hi⟩ j else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi hj
    · rfl
    · exact absurd j.isLt hj
    · rfl
  rw [hfilt]
  refine Finset.sum_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin n))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun i _ ↦ ⟨Fin.castLE hnn' i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩,
      Fin.ext rfl⟩)
    (fun i hi ↦ ?_)
  have hi' : i.val < n := (Finset.mem_filter.mp hi).2
  simp [hi']

/-- Every dummy agent `j` with `n ≤ j` has zero score in `padWeightMatrix n' A`. -/
theorem agentScore_padWeightMatrix_of_ge {n n' : ℕ} (A : WeightMatrix n)
    {j : Fin n'} (hj : n ≤ j.val) :
    agentScore (padWeightMatrix n' A) j = 0 := by
  rw [agentScore_eq_sum]
  unfold padWeightMatrix
  dsimp only
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hnot : ¬ j.val < n := Nat.not_lt.mpr hj
  split_ifs
  · rfl
  · rfl

/-- Restrict a subset `S ⊆ Fin n'` to the original agents `Fin n` (dropping dummy agents `≥ n`). -/
def restrictAgents {n n' : ℕ} (hnn' : n ≤ n') (S : Finset (Fin n')) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ Fin.castLE hnn' j ∈ S

/-- Membership characterization of `restrictAgents`. -/
@[simp]
theorem mem_restrictAgents_iff {n n' : ℕ} (hnn' : n ≤ n') (S : Finset (Fin n')) (j : Fin n) :
    j ∈ restrictAgents hnn' S ↔ Fin.castLE hnn' j ∈ S := by
  simp [restrictAgents]

/-- Restricting to original agents never increases cardinality. -/
theorem card_restrictAgents_le {n n' : ℕ} (hnn' : n ≤ n') (S : Finset (Fin n')) :
    (restrictAgents hnn' S).card ≤ S.card := by
  have hcard : (restrictAgents hnn' S).card =
      ((restrictAgents hnn' S).image (Fin.castLE hnn')).card :=
    (Finset.card_image_of_injective _ (Fin.castLE_injective hnn')).symm
  rw [hcard]
  refine Finset.card_le_card fun x hx ↦ ?_
  rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
  exact (mem_restrictAgents_iff hnn' S j).mp hj

/-- Restricting `S` to original agents preserves total score because dummy agents receive zero
votes. -/
theorem score_restrictAgents_eq_score_pad {n n' : ℕ} (hnn' : n ≤ n') (A : WeightMatrix n)
    (S : Finset (Fin n')) :
    score A (restrictAgents hnn' S) = score (padWeightMatrix n' A) S := by
  rw [score_eq_sum_agentScore, score_eq_sum_agentScore]
  have hsplit : ∑ j ∈ S, agentScore (padWeightMatrix n' A) j =
      ∑ j ∈ S.filter (fun j : Fin n' ↦ j.val < n), agentScore (padWeightMatrix n' A) j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ S) fun j hjS hjnot ↦ ?_
    have hjge : n ≤ j.val := Nat.le_of_not_lt fun hlt ↦
      hjnot (Finset.mem_filter.mpr ⟨hjS, hlt⟩)
    exact agentScore_padWeightMatrix_of_ge A hjge
  rw [hsplit]
  symm
  refine Finset.sum_bij (fun j hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin n))
    (fun j hj ↦ mem_restrictAgents_iff hnn' S _ |>.mpr (Finset.mem_filter.mp hj).1)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j hj ↦ ⟨Fin.castLE hnn' j,
      Finset.mem_filter.mpr ⟨(mem_restrictAgents_iff hnn' S j).mp hj, j.isLt⟩, Fin.ext rfl⟩)
    (fun j hj ↦ ?_)
  have hjlt : j.val < n := (Finset.mem_filter.mp hj).2
  have hcast : agentScore (padWeightMatrix n' A) j =
      agentScore (padWeightMatrix n' A) (Fin.castLE hnn' ⟨j.val, hjlt⟩) :=
    congrArg (agentScore (padWeightMatrix n' A)) (Fin.ext rfl)
  rw [hcast]
  exact agentScore_padWeightMatrix_castLE hnn' A ⟨j.val, hjlt⟩

/-- **Algorithm 2:** extend an `(n', k')`-selection mechanism `alg`
to an `(n, k)`-selection mechanism `\textsc{Gen}_{\mathrm{Alg}, k}` for `k' ≤ k` and `n ≤ n'`
by zero-padding the input matrix and restricting selected agents to `Fin n`. -/
def genSelectionMechanism {n n' k k' : ℕ} (hk'k : k' ≤ k) (hnn' : n ≤ n')
    (alg : SelectionMechanism n' k') : SelectionMechanism n k where
  select A := restrictAgents hnn' (alg.select (padWeightMatrix n' A))
  card_le A := (card_restrictAgents_le hnn' _).trans
    ((alg.card_le (padWeightMatrix n' A)).trans hk'k)

/-- **Lemma 4.3:** If `alg` is an impartial and
`\tilde{\alpha}`-optimal `(\tilde{n}, \tilde{k})`-selection mechanism with
`0 < \tilde{k} ≤ k ≤ n ≤ \tilde{n}` and `0 ≤ \tilde{\alpha}`, then
`\textsc{Gen}_{\mathrm{Alg}, k}` is an impartial and
`(\tilde{k} / k) \tilde{\alpha}`-optimal `(n, k)`-selection mechanism. -/
theorem lemma_bounds_extension {k' k n n' : ℕ} (hk'_pos : 0 < k') (hk'k : k' ≤ k)
    (hkn : k ≤ n) (hnn' : n ≤ n') {α' : ℝ} (hα' : 0 ≤ α')
    (alg : SelectionMechanism n' k') (himp : alg.IsImpartial) (hopt : alg.IsAlphaOptimal α') :
    (genSelectionMechanism hk'k hnn' alg).IsImpartial ∧
      (genSelectionMechanism hk'k hnn' alg).IsAlphaOptimal (((k' : ℝ) / (k : ℝ)) * α') := by
  constructor
  · rw [SelectionMechanism.isImpartial_iff]
    intro A A' i hA
    simp only [genSelectionMechanism, mem_restrictAgents_iff]
    exact (SelectionMechanism.isImpartial_iff alg).mp himp
      (padWeightMatrix n' A) (padWeightMatrix n' A') (Fin.castLE hnn' i)
      (agreesExcept_padWeightMatrix hnn' hA)
  · rw [SelectionMechanism.isAlphaOptimal_iff]
    intro A
    let S := optSet hkn A
    have hScard : S.card = k := card_optSet hkn A
    obtain ⟨T, hTS, hTcard, havg⟩ :=
      exists_subset_card_mul_sum_ge hk'_pos (hScard.symm ▸ hk'k) (agentScore A)
    rw [hScard, ← score_eq_sum_agentScore, ← score_eq_sum_agentScore, score_optSet hkn A] at havg
    -- Lift T to Fin n'
    let T' : Finset (Fin n') := T.image (Fin.castLE hnn')
    have hT'card : T'.card = k' := by
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective hnn'), hTcard]
    have hscore_T' : score (padWeightMatrix n' A) T' = score A T := by
      rw [score_eq_sum_agentScore, score_eq_sum_agentScore,
        Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hnn' h)]
      exact Finset.sum_congr rfl fun j _ ↦ agentScore_padWeightMatrix_castLE hnn' A j
    have hT'_le : score A T ≤ optScore k' (padWeightMatrix n' A) := by
      rw [← hscore_T']
      exact score_le_optScore (padWeightMatrix n' A) hT'card
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast lt_of_lt_of_le hk'_pos hk'k
    have hopt_ratio :
        ((k' : ℝ) / (k : ℝ)) * optScore k A ≤ optScore k' (padWeightMatrix n' A) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
      calc
        (k' : ℝ) * optScore k A ≤ (k : ℝ) * score A T := havg
        _ ≤ (k : ℝ) * optScore k' (padWeightMatrix n' A) := by gcongr
        _ = optScore k' (padWeightMatrix n' A) * (k : ℝ) := mul_comm _ _
    have halg := (SelectionMechanism.isAlphaOptimal_iff alg α').mp hopt (padWeightMatrix n' A)
    have hgen_score : score A ((genSelectionMechanism hk'k hnn' alg).select A) =
        score (padWeightMatrix n' A) (alg.select (padWeightMatrix n' A)) :=
      score_restrictAgents_eq_score_pad hnn' A _
    rw [hgen_score]
    calc
      ((k' : ℝ) / (k : ℝ)) * α' * optScore k A
          = α' * (((k' : ℝ) / (k : ℝ)) * optScore k A) := by ring
      _ ≤ α' * optScore k' (padWeightMatrix n' A) := by gcongr
      _ ≤ score (padWeightMatrix n' A) (alg.select (padWeightMatrix n' A)) := halg

/-! ### Arithmetic helper for Theorems 4.1 and 5.1 -/

/-- Shared parameter verification for `thm:main` and `thm:assignment`: given `1 < k < n` and
`2 * √n ≤ k - k % 2`, the even parameters `k̃ = k - k % 2`, `b = ⌈2n / k̃⌉₊`, and
`ñ = (k̃ / 2) * b` satisfy all hypotheses of Lemmas 4.2, 4.3, 5.2, and 5.3. -/
theorem nice_params_of_sqrt {n k : ℕ} (hk_gt : 1 < k) (hkn : k < n)
    (hsqrt : 2 * Real.sqrt (n : ℝ) ≤ ((k - k % 2 : ℕ) : ℝ)) :
    let k' := k - k % 2
    let b := Nat.ceil ((2 * (n : ℝ)) / (k' : ℝ))
    let n' := (k' / 2) * b
    0 < k' ∧ k' ≤ k ∧ k' < n' ∧ n ≤ n' ∧ 2 ∣ k' ∧ k' * b = 2 * n' ∧ b ≤ k' / 2 ∧ 0 < b := by
  intro k' b n'
  have hk'_pos : 0 < k' := by omega
  have hk'_le : k' ≤ k := Nat.sub_le k (k % 2)
  have hk'_even : 2 ∣ k' := by omega
  have hk'_real_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast hk'_pos
  have hb_real : (2 * (n : ℝ)) / (k' : ℝ) ≤ (b : ℝ) := Nat.le_ceil _
  have h2n_le : 2 * (n : ℝ) ≤ (b : ℝ) * (k' : ℝ) := (div_le_iff₀ hk'_real_pos).mp hb_real
  have h2n_le_nat : 2 * n ≤ k' * b := by
    have : (2 * n : ℝ) ≤ (k' * b : ℝ) := by linarith
    exact_mod_cast this
  have hkb_eq : k' * b = 2 * n' := by
    have : 2 * (k' / 2) = k' := by omega
    calc
      k' * b = (2 * (k' / 2)) * b := by rw [this]
      _ = 2 * ((k' / 2) * b) := by ring
  have hn_le : n ≤ n' := by omega
  have hk'_lt_n' : k' < n' := by omega
  have hsq : (2 * Real.sqrt (n : ℝ)) ^ 2 ≤ ((k' : ℝ)) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have h4n_real : 4 * (n : ℝ) ≤ (k' : ℝ) ^ 2 := by
    have hsqrt_sq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    nlinarith
  have h4n_nat : 4 * n ≤ k' * k' := by
    have : ((4 * n : ℕ) : ℝ) ≤ ((k' * k' : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast this
  have h2n_le_half : 2 * n ≤ (k' / 2) * k' := by
    have : k' = 2 * (k' / 2) := by omega
    nlinarith
  have hb_le : b ≤ k' / 2 := by
    refine Nat.ceil_le.mpr ?_
    rw [div_le_iff₀ hk'_real_pos]
    have : ((2 * n : ℕ) : ℝ) ≤ (((k' / 2) * k' : ℕ) : ℝ) := by exact_mod_cast h2n_le_half
    push_cast at this
    linarith
  have hb_pos : 0 < b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    rw [hb0, mul_zero] at h2n_le_nat
    omega
  exact ⟨hk'_pos, hk'_le, hk'_lt_n', hn_le, hk'_even, hkb_eq, hb_le, hb_pos⟩

/-! ### Theorem 4.1 (`thm:main`) -/

/-- **Theorem 4.1:** For `1 < k < n` with `k - k \bmod 2 \ge 2\sqrt{n}`,
there exists an impartial `(n, k)`-selection mechanism that is `\alpha`-optimal with
`\alpha = (k - k \bmod 2) / (k \lceil 2n / (k - k \bmod 2) \rceil)`. -/
theorem theorem_main {n k : ℕ} (hk_gt : 1 < k) (hkn : k < n)
    (hsqrt : 2 * Real.sqrt (n : ℝ) ≤ ((k - k % 2 : ℕ) : ℝ)) :
    ∃ f : SelectionMechanism n k,
      f.IsImpartial ∧
        f.IsAlphaOptimal
          (((k - k % 2 : ℕ) : ℝ) /
            ((k : ℝ) * (Nat.ceil ((2 * (n : ℝ)) / ((k - k % 2 : ℕ) : ℝ)) : ℝ))) := by
  set k' := k - k % 2
  set b := Nat.ceil ((2 * (n : ℝ)) / (k' : ℝ))
  set n' := (k' / 2) * b
  obtain ⟨hk'_pos, hk'_le, hk'_lt_n', hn_le, hk'_even, hkb_eq, hb_le, hb_pos⟩ :=
    nice_params_of_sqrt hk_gt hkn hsqrt
  let base := selectMech hk'_pos hk'_lt_n' hk'_even hkb_eq hb_le
  obtain ⟨himp_base, hopt_base⟩ := lemma_bound_nice hk'_pos hk'_lt_n' hk'_even hkb_eq hb_le
  have hα_nonneg : 0 ≤ (1 : ℝ) / (b : ℝ) := by positivity
  obtain ⟨himp, hopt⟩ := lemma_bounds_extension hk'_pos hk'_le (le_of_lt hkn) hn_le hα_nonneg
    base himp_base hopt_base
  refine ⟨genSelectionMechanism hk'_le hn_le base, himp, ?_⟩
  have hα_eq : ((k' : ℝ) / (k : ℝ)) * (1 / (b : ℝ)) = (k' : ℝ) / ((k : ℝ) * (b : ℝ)) := by
    ring
  rwa [hα_eq] at hopt

/-- Remark after Theorem 4.1 (Section 4, lines 658–661): whenever `1 < k < n` and
`k - k \bmod 2 \ge 2\sqrt{n}`, the approximation ratio of Theorem 4.1 satisfies
`\alpha \ge 2 / k`. -/
theorem theorem_main_alpha_ge_two_div_k {n k : ℕ} (hk_gt : 1 < k) (hkn : k < n)
    (hsqrt : 2 * Real.sqrt (n : ℝ) ≤ ((k - k % 2 : ℕ) : ℝ)) :
    (2 : ℝ) / (k : ℝ) ≤
      ((k - k % 2 : ℕ) : ℝ) /
        ((k : ℝ) * (Nat.ceil ((2 * (n : ℝ)) / ((k - k % 2 : ℕ) : ℝ)) : ℝ)) := by
  obtain ⟨hk'_pos, _, _, _, hk'_even, _, hb_le, hb_pos⟩ := nice_params_of_sqrt hk_gt hkn hsqrt
  set k' := k - k % 2
  set b := Nat.ceil ((2 * (n : ℝ)) / (k' : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hb_real_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have h2b_le_k' : (2 : ℝ) * (b : ℝ) ≤ (k' : ℝ) := by
    have : 2 * b ≤ k' := by omega
    exact_mod_cast this
  rw [div_le_div_iff₀ hk_pos (mul_pos hk_pos hb_real_pos)]
  nlinarith

/-! ### Theorem 4.4 (`thm:tightness`) -/

/-- Tightness of the `(1 / b)` approximation analysis for any normalized partition system
(`S_2^0 = {j | j < b}`). -/
theorem selectMechanism_not_alphaOptimal_of_gt {n k b : ℕ} (hk_pos : 0 < k) (hkn : k < n)
    (hkb : k * b = 2 * n) (hb_le : b ≤ k / 2)
    (S : PartitionSystem (Fin n) k b)
    (hnorm : S.cand ⟨0, hk_pos⟩ = Finset.univ.filter fun j : Fin n ↦ j.val < b)
    {ε : ℝ} (hε : 0 < ε) :
    ¬ (selectMechanism S (by
      have hmul : k * 2 < k * b := by omega
      have h2b : 2 < b := lt_of_mul_lt_mul_left hmul (Nat.zero_le k)
      omega)).IsAlphaOptimal (1 / (b : ℝ) + ε) := by
  have hb_gt_two : 2 < b := by
    have hmul : k * 2 < k * b := by omega
    exact lt_of_mul_lt_mul_left hmul (Nat.zero_le k)
  have hb_pos : 0 < b := by omega
  let p0 : Fin k := ⟨0, hk_pos⟩
  have hmem_p0 : ∀ j : Fin n, j ∈ S.cand p0 ↔ j.val < b := fun j ↦ by
    rw [hnorm, Finset.mem_filter]
    simp
  have hl_zero : ∀ j : Fin n, j ∈ S.cand p0 → S.leftIdx j = p0 := fun j hj ↦ by
    have hle : S.leftIdx j ≤ p0 := S.leftIdx_le_of_mem_cand hj
    exact Fin.ext (Nat.eq_zero_of_le_zero hle)
  -- For each j ∈ S_2^0, pick h(j) ∈ S_2^{r(j)} \ {j} (hence h(j) ∉ S_2^0 and h(j) > j)
  have hex_h : ∀ j : Fin n, j ∈ S.cand p0 →
      ∃ h : Fin n, h ∈ S.cand (S.rightIdx j) ∧ h ∉ S.cand p0 := by
    intro j hj
    have hcard : ((S.cand (S.rightIdx j)).erase j).card = b - 1 := by
      rw [Finset.card_erase_of_mem (S.mem_cand_rightIdx j), S.card_cand]
    have hne : ((S.cand (S.rightIdx j)).erase j).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨h, hh⟩ := hne
    rcases Finset.mem_erase.mp hh with ⟨hh_ne, hh_cand⟩
    refine ⟨h, hh_cand, fun hh0 ↦ hh_ne ?_⟩
    have hl0 : S.leftIdx j = p0 := hl_zero j hj
    have hinter := S.cand_inter_leftIdx_rightIdx j
    rw [hl0] at hinter
    have hmem : h ∈ ({j} : Finset (Fin n)) := hinter ▸ Finset.mem_inter.mpr ⟨hh0, hh_cand⟩
    exact Finset.mem_singleton.mp hmem
  let hfun : Fin n → Fin n := fun j ↦
    if hj : j ∈ S.cand p0 then (hex_h j hj).choose else j
  have hh_cand : ∀ j : Fin n, j ∈ S.cand p0 → hfun j ∈ S.cand (S.rightIdx j) := fun j hj ↦ by
    simp only [hfun, hj, ↓reduceDIte]
    exact (hex_h j hj).choose_spec.1
  have hh_not_p0 : ∀ j : Fin n, j ∈ S.cand p0 → hfun j ∉ S.cand p0 := fun j hj ↦ by
    simp only [hfun, hj, ↓reduceDIte]
    exact (hex_h j hj).choose_spec.2
  have hh_gt : ∀ j : Fin n, j ∈ S.cand p0 → j < hfun j := fun j hj ↦ by
    have hj_lt : j.val < b := (hmem_p0 j).mp hj
    have hh_ge : b ≤ (hfun j).val := Nat.le_of_not_lt fun hlt ↦
      hh_not_p0 j hj ((hmem_p0 (hfun j)).mpr hlt)
    exact Fin.lt_def.mpr (lt_of_lt_of_le hj_lt hh_ge)
  -- Construct the tightness instance A ∈ A_n
  let A : WeightMatrix n := {
    entry := fun i j ↦ if j ∈ S.cand p0 ∧ i = hfun j then 1 else 0
    nonneg := fun i j ↦ by split_ifs <;> norm_num
    diag_zero := fun i ↦ by
      split_ifs with h
      · exact False.elim ((ne_of_lt (hh_gt i h.1)) h.2)
      · rfl
  }
  -- Exact agent scores in A
  have hscore_in : ∀ j : Fin n, j ∈ S.cand p0 → agentScore A j = 1 := fun j hj ↦ by
    rw [agentScore_eq_sum]
    rw [Finset.sum_eq_single (hfun j)]
    · simp [A, hj]
    · intro i _ hne
      simp [A, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hscore_out : ∀ j : Fin n, j ∉ S.cand p0 → agentScore A j = 0 := fun j hj ↦ by
    rw [agentScore_eq_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [A, hj]
  -- Optimal k-subset score is at least b (since S_2^0 has size b ≤ k ≤ n)
  have hb_le_k : b ≤ k := by omega
  obtain ⟨K, hSub, hKcard⟩ :=
    Finset.exists_subset_card_eq (s := Finset.univ \ S.cand p0) (n := k - b)
      (by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          S.card_cand p0]
        omega)
  let Opt : Finset (Fin n) := S.cand p0 ∪ K
  have hOpt_disj : Disjoint (S.cand p0) K :=
    Finset.disjoint_left.mpr fun x hx0 hxK ↦ (Finset.mem_sdiff.mp (hSub hxK)).2 hx0
  have hOpt_card : Opt.card = k := by
    rw [Finset.card_union_of_disjoint hOpt_disj, S.card_cand p0, hKcard]
    omega
  have hOpt_score : score A Opt = (b : ℝ) := by
    rw [score_eq_sum_agentScore, Finset.sum_union hOpt_disj]
    have h1 : ∑ j ∈ S.cand p0, agentScore A j = (b : ℝ) := by
      calc
        ∑ j ∈ S.cand p0, agentScore A j = ∑ _j ∈ S.cand p0, (1 : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦ hscore_in j hj
        _ = (b : ℝ) := by rw [Finset.sum_const, S.card_cand p0, nsmul_eq_mul, mul_one]
    have h2 : ∑ j ∈ K, agentScore A j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hscore_out j (Finset.mem_sdiff.mp (hSub hj)).2
    rw [h1, h2, add_zero]
  have hb_le_opt : (b : ℝ) ≤ optScore k A := hOpt_score ▸ score_le_optScore A hOpt_card
  -- For every p ≠ p0, all modified scores in S_2^p are 0 and selectCandidate p ∉ S_2^0
  have hmod_zero_ne : ∀ p : Fin k, p ≠ p0 → ∀ j ∈ S.cand p, modifiedScore S A p j = 0 := by
    intro p hp j hjp
    by_cases hj0 : j ∈ S.cand p0
    · have hl0 : S.leftIdx j = p0 := hl_zero j hj0
      have hrp : p = S.rightIdx j := by
        rcases (S.mem_cand_iff_eq_leftIdx_or_rightIdx j p).mp hjp with h1 | h2
        · exact absurd (h1.trans hl0) hp
        · exact h2
      rw [hrp, modifiedScore_rightIdx, agentScoreRestricted_eq_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_not_l : i ∉ S.voters (S.leftIdx j) := (Finset.mem_sdiff.mp hi).2
      have hi_in_p0 : i ∈ S.cand p0 := by
        rw [hl0, PartitionSystem.mem_voters_iff, not_not] at hi_not_l
        exact hi_not_l
      have hine : i ≠ hfun j := fun heq ↦ hh_not_p0 j hj0 (heq ▸ hi_in_p0)
      simp [A, hine]
    · exact le_antisymm ((modifiedScore_le_agentScore S A p j).trans (le_of_eq (hscore_out j hj0)))
        (modifiedScore_nonneg S A p j)
  have hcand_ne_not_p0 : ∀ p : Fin k, p ≠ p0 → selectCandidate S hb_pos A p ∉ S.cand p0 := by
    intro p hp hmem0
    set s := selectCandidate S hb_pos A p with hs_def
    have hsel_mem : s ∈ S.cand p := selectCandidate_mem S hb_pos A p
    have hl0 : S.leftIdx s = p0 := hl_zero s hmem0
    have hrp : p = S.rightIdx s := by
      rcases (S.mem_cand_iff_eq_leftIdx_or_rightIdx s p).mp hsel_mem with h1 | h2
      · exact absurd (h1.trans hl0) hp
      · exact h2
    have hh_mem_p : hfun s ∈ S.cand p := hrp ▸ hh_cand s hmem0
    have hmax_eq : s =
        (S.cand p).max' (Finset.card_pos.mp (by rw [S.card_cand p]; exact hb_pos)) :=
      lexMax_eq_max'_of_const _ _ (hmod_zero_ne p hp)
    have hh_le : hfun s ≤ s :=
      calc
        hfun s ≤ (S.cand p).max' (Finset.card_pos.mp (by rw [S.card_cand p]; exact hb_pos)) :=
          Finset.le_max' _ _ hh_mem_p
        _ = s := hmax_eq.symm
    exact not_lt_of_ge hh_le (hh_gt s hmem0)
  -- Therefore the total score of selectMechanism on A is exactly 1
  have hsel_score : score A ((selectMechanism S hb_pos).select A) = 1 := by
    rw [score_eq_sum_agentScore]
    have h0_mem : selectCandidate S hb_pos A p0 ∈ (selectMechanism S hb_pos).select A :=
      Finset.mem_image.mpr ⟨p0, Finset.mem_univ p0, rfl⟩
    rw [Finset.sum_eq_single (selectCandidate S hb_pos A p0)]
    · exact hscore_in _ (selectCandidate_mem S hb_pos A p0)
    · intro j hj hne
      rcases Finset.mem_image.mp hj with ⟨p, -, rfl⟩
      have hp : p ≠ p0 := fun h ↦ hne (congrArg _ h)
      exact hscore_out _ (hcand_ne_not_p0 p hp)
    · intro h
      exact absurd h0_mem h
  -- Contradiction with (1 / b + ε)-optimality
  intro hopt
  have hbound := (SelectionMechanism.isAlphaOptimal_iff _ _).mp hopt A
  rw [hsel_score] at hbound
  have hb_real_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have h1 : (1 / (b : ℝ) + ε) * (b : ℝ) ≤ (1 / (b : ℝ) + ε) * optScore k A := by
    have hpos_coeff : 0 ≤ 1 / (b : ℝ) + ε := by positivity
    exact mul_le_mul_of_nonneg_left hb_le_opt hpos_coeff
  have h2 : (1 / (b : ℝ) + ε) * (b : ℝ) = 1 + ε * (b : ℝ) := by
    field_simp
  have h3 : 0 < ε * (b : ℝ) := mul_pos hε hb_real_pos
  linarith

/-- **Theorem 4.4:** Under `k < n`, `2 ∣ k`, `k * b = 2 * n`, and
`b ≤ k / 2`, for every `ε > 0`, `\textsc{Select}_k` is not `(1 / b + ε)`-optimal. -/
theorem theorem_tightness {n k b : ℕ} (hk_pos : 0 < k) (hkn : k < n) (hk_even : 2 ∣ k)
    (hkb : k * b = 2 * n) (hb_le : b ≤ k / 2) {ε : ℝ} (hε : 0 < ε) :
    ¬ (selectMech hk_pos hkn hk_even hkb hb_le).IsAlphaOptimal (1 / (b : ℝ) + ε) :=
  selectMechanism_not_alphaOptimal_of_gt hk_pos hkn hkb hb_le
    (canonicalPartitionSystem hk_pos hk_even hkb hb_le)
    (canonicalPartitionSystem_cand_zero hk_pos hk_even hkb hb_le) hε

end Papers.arxiv_2310_14991
