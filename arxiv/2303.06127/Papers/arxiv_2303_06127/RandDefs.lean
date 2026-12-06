module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Borodin, Christodoulos Karavasilis,
   "Any-Order Online Interval Selection", arXiv:2303.06127, https://arxiv.org/abs/2303.06127.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2303_06127.Defs
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Any-Order Online Interval Selection: Randomized, Weighted, and Permutation Models

Randomized online algorithm models (`MemRandAlg` for Definition `def:mem-rand`,
`BehavioralRandAlg`, `RandAlg`), weighted interval selection (`WeightedInterval`,
`IsWeightedFeasible`, `optWeight`, `expectedWeight` for Section 4), and random-order
arrival permutations (`permuteList` for Section 5) for
Allan Borodin and Christodoulos Karavasilis, *Any-Order Online Interval Selection*
(`arXiv:2303.06127`).
-/

public section

namespace Papers.arxiv_2303_06127

open scoped NNReal ENNReal

/-! ### Randomized online algorithm models -/

/-- Expected cardinality `𝔼[|S|]` of a probability distribution over finite interval sets. -/
public noncomputable def expectedCard (μ : PMF (Finset HalfOpenInterval)) : ℝ :=
  ∑' S : Finset HalfOpenInterval, (μ S).toReal * (S.card : ℝ)

/-- Formula for `expectedCard`. -/
public theorem expectedCard_eq (μ : PMF (Finset HalfOpenInterval)) :
    expectedCard μ = ∑' S : Finset HalfOpenInterval, (μ S).toReal * (S.card : ℝ) := by
  rw [expectedCard]

/-- Expected cardinality of a point mass equals the set cardinality. -/
public theorem expectedCard_pure (S : Finset HalfOpenInterval) :
    expectedCard (PMF.pure S) = (S.card : ℝ) := by
  unfold expectedCard
  rw [tsum_eq_single S]
  · simp
  · intro T hT
    simp [PMF.pure_apply, hT]

/-- Expected cardinality is nonnegative. -/
public theorem expectedCard_nonneg (μ : PMF (Finset HalfOpenInterval)) :
    0 ≤ expectedCard μ := by
  unfold expectedCard
  exact tsum_nonneg (fun S ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))

/-- If every set in `μ.support` belongs to a finite family `U`, then `expectedCard μ` equals the
finite sum over `U`. -/
public theorem expectedCard_eq_sum_of_support_subset {μ : PMF (Finset HalfOpenInterval)}
    {U : Finset (Finset HalfOpenInterval)} (hsupp : ∀ S ∈ μ.support, S ∈ U) :
    expectedCard μ = ∑ S ∈ U, (μ S).toReal * (S.card : ℝ) := by
  unfold expectedCard
  rw [tsum_eq_sum]
  intro S hSU
  have hzero : μ S = 0 := by
    by_contra hne
    exact hSU (hsupp S ((PMF.mem_support_iff μ S).mpr hne))
  simp [hzero]

/-- Sum of `(μ a).toReal` over a finite superset of `μ.support` equals `1`. -/
public theorem sum_toReal_eq_one_of_support_subset {α : Type*} {μ : PMF α}
    {U : Finset α} (hsupp : ∀ a ∈ μ.support, a ∈ U) :
    ∑ a ∈ U, (μ a).toReal = 1 := by
  have htsum : ∑' a : α, μ a = 1 := μ.tsum_coe
  have hEq : (∑' a : α, μ a) = ∑ a ∈ U, μ a := by
    apply tsum_eq_sum
    intro a ha
    by_contra hne
    exact ha (hsupp a ((PMF.mem_support_iff μ a).mpr hne))
  have hfin : ∑ a ∈ U, μ a = 1 := hEq.symm.trans htsum
  have hne : ∀ a ∈ U, μ a ≠ ⊤ := fun a _ ↦ PMF.apply_ne_top μ a
  rw [← ENNReal.toReal_sum hne, hfin, ENNReal.toReal_one]

/-- Memoryless randomized algorithm (Definition `def:mem-rand`, `main.tex:379-382`):
takes newly arrived interval `I` with probability `prob I S ∈ [0, 1]` depending only on `I`
and the current solution `S`. -/
@[ext]
public structure MemRandAlg where
  /-- Acceptance probability `F(I_new, S)`. -/
  prob : HalfOpenInterval → Finset HalfOpenInterval → ℝ
  /-- Acceptance probabilities are nonnegative. -/
  prob_nonneg : ∀ I S, 0 ≤ prob I S
  /-- Acceptance probabilities are at most `1`. -/
  prob_le_one : ∀ I S, prob I S ≤ 1

namespace MemRandAlg

private noncomputable def boolPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp0 (by linarith)]
    simp)

/-- One randomized transition step of a memoryless randomized algorithm. -/
public noncomputable def stepPMF (A : MemRandAlg) (S : Finset HalfOpenInterval)
    (I : HalfOpenInterval) : PMF (Finset HalfOpenInterval) :=
  (boolPMF (A.prob I S) (A.prob_nonneg I S) (A.prob_le_one I S)).map
    (fun b ↦ if b then takeInterval S I else S)

/-- Execute `A` from starting state `S` on arrival sequence `rest`. -/
public noncomputable def runFromPMF (A : MemRandAlg) :
    Finset HalfOpenInterval → List HalfOpenInterval → PMF (Finset HalfOpenInterval)
  | S, [] => PMF.pure S
  | S, I :: rest => (A.stepPMF S I).bind (fun S' ↦ A.runFromPMF S' rest)

/-- Execute `A` from `∅` on arrival sequence `inst`. -/
public noncomputable def runPMF (A : MemRandAlg) (inst : List HalfOpenInterval) :
    PMF (Finset HalfOpenInterval) :=
  A.runFromPMF ∅ inst

/-- Expected solution size `𝔼[|ALG(inst)|]`. -/
public noncomputable def expectedSize (A : MemRandAlg) (inst : List HalfOpenInterval) : ℝ :=
  expectedCard (A.runPMF inst)

/-- Equation lemma for `runFromPMF` on the empty list. -/
@[simp]
public theorem runFromPMF_nil (A : MemRandAlg) (S : Finset HalfOpenInterval) :
    A.runFromPMF S [] = PMF.pure S := by
  rw [show A.runFromPMF S [] = PMF.pure S by rw [runFromPMF]]

/-- Equation lemma for `runFromPMF` on a cons list. -/
@[simp]
public theorem runFromPMF_cons (A : MemRandAlg) (S : Finset HalfOpenInterval)
    (I : HalfOpenInterval) (rest : List HalfOpenInterval) :
    A.runFromPMF S (I :: rest) = (A.stepPMF S I).bind (fun S' ↦ A.runFromPMF S' rest) := by
  rw [show A.runFromPMF S (I :: rest) =
    (A.stepPMF S I).bind (fun S' ↦ A.runFromPMF S' rest) by rw [runFromPMF]]

/-- Equation lemma for `runPMF`. -/
public theorem runPMF_eq (A : MemRandAlg) (inst : List HalfOpenInterval) :
    A.runPMF inst = A.runFromPMF ∅ inst := by
  rw [show A.runPMF inst = A.runFromPMF ∅ inst by rw [runPMF]]

/-- Equation lemma for `expectedSize`. -/
public theorem expectedSize_eq (A : MemRandAlg) (inst : List HalfOpenInterval) :
    A.expectedSize inst = expectedCard (A.runPMF inst) := by
  rw [show A.expectedSize inst = expectedCard (A.runPMF inst) by rw [expectedSize]]

/-- `runFromPMF` distributes over append via `PMF.bind`. -/
public theorem runFromPMF_append (A : MemRandAlg) (S : Finset HalfOpenInterval)
    (l₁ l₂ : List HalfOpenInterval) :
    A.runFromPMF S (l₁ ++ l₂) = (A.runFromPMF S l₁).bind (fun S' ↦ A.runFromPMF S' l₂) := by
  induction l₁ generalizing S with
  | nil => simp [A.runFromPMF_nil]
  | cons I tl ih =>
    simp only [List.cons_append, A.runFromPMF_cons, PMF.bind_bind]
    congr 1
    funext S'
    exact ih S'

/-- `runPMF` distributes over append via `PMF.bind`. -/
public theorem runPMF_append (A : MemRandAlg) (l₁ l₂ : List HalfOpenInterval) :
    A.runPMF (l₁ ++ l₂) = (A.runPMF l₁).bind (fun S' ↦ A.runFromPMF S' l₂) :=
  A.runFromPMF_append ∅ l₁ l₂

/-- Every state in the support of `stepPMF` is feasible and contained in `insert I S`. -/
public theorem stepPMF_support (A : MemRandAlg) {S : Finset HalfOpenInterval}
    (hS : IsFeasible S) (I : HalfOpenInterval) :
    ∀ S' ∈ (A.stepPMF S I).support, (∀ J ∈ S', J = I ∨ J ∈ S) ∧ IsFeasible S' := by
  intro S' hS'
  unfold stepPMF at hS'
  rw [PMF.mem_support_map_iff] at hS'
  rcases hS' with ⟨b, _, rfl⟩
  cases b
  · exact ⟨fun J hJ ↦ Or.inr hJ, hS⟩
  · exact ⟨fun J hJ ↦ ((mem_takeInterval_iff S I J).mp hJ).imp id And.left, hS.takeInterval I⟩

/-- Every state in the support of `runFromPMF` is feasible and contained in `S ∪ rest`. -/
public theorem runFromPMF_support (A : MemRandAlg) {S : Finset HalfOpenInterval}
    (hS : IsFeasible S) (rest : List HalfOpenInterval) :
    ∀ S' ∈ (A.runFromPMF S rest).support, (∀ J ∈ S', J ∈ S ∨ J ∈ rest) ∧ IsFeasible S' := by
  induction rest generalizing S with
  | nil =>
    intro S' hS'
    rw [runFromPMF_nil, PMF.mem_support_pure_iff] at hS'
    subst hS'
    exact ⟨fun J hJ ↦ Or.inl hJ, hS⟩
  | cons I tl ih =>
    intro S' hS'
    rw [runFromPMF_cons, PMF.mem_support_bind_iff] at hS'
    rcases hS' with ⟨S1, hS1, hS'⟩
    obtain ⟨hsub1, hf1⟩ := A.stepPMF_support hS I S1 hS1
    obtain ⟨hsub2, hf2⟩ := ih hf1 S' hS'
    refine ⟨fun J hJ ↦ ?_, hf2⟩
    rcases hsub2 J hJ with hJS1 | hJtl
    · rcases hsub1 J hJS1 with rfl | hJS
      · exact Or.inr List.mem_cons_self
      · exact Or.inl hJS
    · exact Or.inr (List.mem_cons_of_mem I hJtl)

/-- Every state in the support of `A.runPMF inst` is feasible for `inst`. -/
public theorem runPMF_support_isFeasibleFor (A : MemRandAlg) (inst : List HalfOpenInterval) :
    ∀ S ∈ (A.runPMF inst).support, IsFeasibleFor inst S := by
  intro S hS
  obtain ⟨hsub, hf⟩ := A.runFromPMF_support isFeasible_empty inst S hS
  refine IsFeasibleFor.mk (fun J hJ ↦ ?_) hf
  rcases hsub J hJ with hE | hmem
  · exact absurd hE (Finset.notMem_empty _)
  · exact hmem

/-- Probability of staying in `{I}` upon arrival of an identical copy `I` is `1`. -/
public theorem stepPMF_singleton_self (A : MemRandAlg) (I : HalfOpenInterval) :
    A.stepPMF {I} I = PMF.pure {I} := by
  change (boolPMF (A.prob I {I}) (A.prob_nonneg I {I}) (A.prob_le_one I {I})).map
    (fun b : Bool ↦ if b then takeInterval {I} I else {I}) = PMF.pure {I}
  have hfun : (fun b : Bool ↦ if b then takeInterval {I} I else {I}) =
      Function.const Bool {I} := by
    funext b
    cases b <;> simp [takeInterval_singleton_self]
  rw [hfun, PMF.map_const]

/-- If `prob I S = 0`, `stepPMF S I = PMF.pure S`. -/
public theorem stepPMF_eq_pure_of_prob_zero (A : MemRandAlg) (S : Finset HalfOpenInterval)
    (I : HalfOpenInterval) (h0 : A.prob I S = 0) :
    A.stepPMF S I = PMF.pure S := by
  ext T
  change ((boolPMF (A.prob I S) (A.prob_nonneg I S) (A.prob_le_one I S)).map
    (fun b : Bool ↦ if b then takeInterval S I else S)) T = PMF.pure S T
  unfold boolPMF
  rw [PMF.map_apply, tsum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, PMF.ofFintype_apply, h0, sub_zero,
    ENNReal.ofReal_one, ENNReal.ofReal_zero, PMF.pure_apply]
  split_ifs <;> simp

/-- Transition probability to `{I}` in one step when `I` conflicts with every interval in `S`. -/
public theorem stepPMF_apply_singleton_of_all_conflict (A : MemRandAlg)
    {S : Finset HalfOpenInterval} {I : HalfOpenInterval}
    (hconf : ∀ J ∈ S, J.Conflicts I) (hne : S ≠ {I}) :
    A.stepPMF S I {I} = ENNReal.ofReal (A.prob I S) := by
  change ((boolPMF (A.prob I S) (A.prob_nonneg I S) (A.prob_le_one I S)).map
    (fun b : Bool ↦ if b then takeInterval S I else S)) {I} = ENNReal.ofReal (A.prob I S)
  unfold boolPMF
  rw [PMF.map_apply, tsum_bool]
  have htake : takeInterval S I = {I} := takeInterval_eq_singleton_of_all_conflict hconf
  simp [htake, Ne.symm hne]

/-- Transition probability to stay in `S` when `I` conflicts with every interval in `S` and
`S ≠ {I}`. -/
public theorem stepPMF_apply_self_of_all_conflict (A : MemRandAlg)
    {S : Finset HalfOpenInterval} {I : HalfOpenInterval}
    (hconf : ∀ J ∈ S, J.Conflicts I) (hne : S ≠ {I}) :
    A.stepPMF S I S = ENNReal.ofReal (1 - A.prob I S) := by
  change ((boolPMF (A.prob I S) (A.prob_nonneg I S) (A.prob_le_one I S)).map
    (fun b : Bool ↦ if b then takeInterval S I else S)) S = ENNReal.ofReal (1 - A.prob I S)
  unfold boolPMF
  rw [PMF.map_apply, tsum_bool]
  have htake : takeInterval S I = {I} := takeInterval_eq_singleton_of_all_conflict hconf
  simp [htake, hne]

/-- After `m` identical copies of `I` starting from `{I}`, the state remains `{I}` with
probability `1`. -/
public theorem runFromPMF_singleton_replicate (A : MemRandAlg) (I : HalfOpenInterval) (m : ℕ) :
    A.runFromPMF {I} (List.replicate m I) = PMF.pure {I} := by
  induction m with
  | zero => exact A.runFromPMF_nil {I}
  | succ n ih =>
    rw [List.replicate_succ, runFromPMF_cons, A.stepPMF_singleton_self, PMF.pure_bind, ih]

/-- After `m` identical copies of `I` starting from `S` (where every `J ∈ S` conflicts with `I`),
the probability of ending in `{I}` is at least `1 - (1 - prob I S)^m`. -/
public theorem runFromPMF_replicate_apply_singleton (A : MemRandAlg)
    {S : Finset HalfOpenInterval} {I : HalfOpenInterval}
    (hconf : ∀ J ∈ S, J.Conflicts I) (m : ℕ) :
    ENNReal.ofReal (1 - (1 - A.prob I S) ^ m) ≤ A.runFromPMF S (List.replicate m I) {I} := by
  by_cases hSI : S = {I}
  · subst hSI
    rw [A.runFromPMF_singleton_replicate, PMF.pure_apply_self]
    exact ENNReal.ofReal_le_one.mpr (by
      have h0 : 0 ≤ (1 - A.prob I {I}) ^ m := pow_nonneg (by linarith [A.prob_le_one I {I}]) m
      linarith)
  · induction m with
    | zero =>
      simp
    | succ n ih =>
      classical
      rw [List.replicate_succ, runFromPMF_cons, PMF.bind_apply]
      have hterm : A.stepPMF S I {I} * A.runFromPMF {I} (List.replicate n I) {I} +
          A.stepPMF S I S * A.runFromPMF S (List.replicate n I) {I} ≤
          ∑' S', A.stepPMF S I S' * A.runFromPMF S' (List.replicate n I) {I} := by
        have hpair : ({({I} : Finset HalfOpenInterval), S} : Finset (Finset HalfOpenInterval)).sum
            (fun S' ↦ A.stepPMF S I S' * A.runFromPMF S' (List.replicate n I) {I}) ≤
            ∑' S', A.stepPMF S I S' * A.runFromPMF S' (List.replicate n I) {I} :=
          sum_le_tsum _
        rw [Finset.sum_pair (Ne.symm hSI)] at hpair
        exact hpair
      refine le_trans ?_ hterm
      rw [A.stepPMF_apply_singleton_of_all_conflict hconf hSI,
        A.runFromPMF_singleton_replicate, PMF.pure_apply_self, mul_one,
        A.stepPMF_apply_self_of_all_conflict hconf hSI]
      have hp0 : 0 ≤ A.prob I S := A.prob_nonneg I S
      have hp1 : 0 ≤ 1 - A.prob I S := by linarith [A.prob_le_one I S]
      have hpow0 : 0 ≤ (1 - A.prob I S) ^ n := pow_nonneg hp1 n
      have hpow1 : (1 - A.prob I S) ^ n ≤ 1 := pow_le_one₀ hp1 (by linarith)
      have hrhs : ENNReal.ofReal (1 - (1 - A.prob I S) ^ (n + 1)) =
          ENNReal.ofReal (A.prob I S) +
          ENNReal.ofReal (1 - A.prob I S) * ENNReal.ofReal (1 - (1 - A.prob I S) ^ n) := by
        rw [← ENNReal.ofReal_mul hp1, ← ENNReal.ofReal_add hp0 (by nlinarith)]
        congr 1
        ring
      rw [hrhs]
      gcongr

end MemRandAlg

/-- A general history-dependent randomized online algorithm (behavioral strategy):
at each step, chooses a distribution over feasible subsets of `insert I S` based on the full
history `hist`, current solution `S`, and new interval `I`. -/
@[ext]
public structure BehavioralRandAlg where
  /-- Randomized step kernel given history, current state, and arriving interval. -/
  stepPMF : List HalfOpenInterval → Finset HalfOpenInterval → HalfOpenInterval →
    PMF (Finset HalfOpenInterval)
  /-- Support stays inside feasible subsets of `insert I S`. -/
  stepPMF_support : ∀ hist S I, IsFeasible S →
    ∀ S' ∈ (stepPMF hist S I).support, (∀ J ∈ S', J = I ∨ J ∈ S) ∧ IsFeasible S'

namespace BehavioralRandAlg

/-- Execute a behavioral randomized algorithm from history `hist` and state `S`. -/
public noncomputable def runFromPMF (A : BehavioralRandAlg) :
    List HalfOpenInterval → Finset HalfOpenInterval → List HalfOpenInterval →
    PMF (Finset HalfOpenInterval)
  | _, S, [] => PMF.pure S
  | hist, S, I :: rest =>
    (A.stepPMF hist S I).bind (fun S' ↦ A.runFromPMF (hist ++ [I]) S' rest)

/-- Execute a behavioral randomized algorithm from `∅`. -/
public noncomputable def runPMF (A : BehavioralRandAlg) (inst : List HalfOpenInterval) :
    PMF (Finset HalfOpenInterval) :=
  A.runFromPMF [] ∅ inst

/-- Expected solution size of a behavioral randomized algorithm. -/
public noncomputable def expectedSize (A : BehavioralRandAlg)
    (inst : List HalfOpenInterval) : ℝ :=
  expectedCard (A.runPMF inst)

/-- Equation lemma for `runFromPMF` on the empty list. -/
@[simp]
public theorem runFromPMF_nil (A : BehavioralRandAlg) (hist : List HalfOpenInterval)
    (S : Finset HalfOpenInterval) : A.runFromPMF hist S [] = PMF.pure S := by
  rw [show A.runFromPMF hist S [] = PMF.pure S by rw [runFromPMF]]

/-- Equation lemma for `runFromPMF` on a cons list. -/
@[simp]
public theorem runFromPMF_cons (A : BehavioralRandAlg) (hist : List HalfOpenInterval)
    (S : Finset HalfOpenInterval) (I : HalfOpenInterval) (rest : List HalfOpenInterval) :
    A.runFromPMF hist S (I :: rest) =
      (A.stepPMF hist S I).bind (fun S' ↦ A.runFromPMF (hist ++ [I]) S' rest) := by
  rw [show A.runFromPMF hist S (I :: rest) =
    (A.stepPMF hist S I).bind (fun S' ↦ A.runFromPMF (hist ++ [I]) S' rest) by rw [runFromPMF]]

/-- Equation lemma for `runPMF`. -/
public theorem runPMF_eq (A : BehavioralRandAlg) (inst : List HalfOpenInterval) :
    A.runPMF inst = A.runFromPMF [] ∅ inst := by
  rw [show A.runPMF inst = A.runFromPMF [] ∅ inst by rw [runPMF]]

/-- Equation lemma for `expectedSize`. -/
public theorem expectedSize_eq (A : BehavioralRandAlg) (inst : List HalfOpenInterval) :
    A.expectedSize inst = expectedCard (A.runPMF inst) := by
  rw [show A.expectedSize inst = expectedCard (A.runPMF inst) by rw [expectedSize]]

/-- `runFromPMF` distributes over append via `PMF.bind`. -/
public theorem runFromPMF_append (A : BehavioralRandAlg) (hist : List HalfOpenInterval)
    (S : Finset HalfOpenInterval) (l₁ l₂ : List HalfOpenInterval) :
    A.runFromPMF hist S (l₁ ++ l₂) =
      (A.runFromPMF hist S l₁).bind (fun S' ↦ A.runFromPMF (hist ++ l₁) S' l₂) := by
  induction l₁ generalizing hist S with
  | nil => simp [A.runFromPMF_nil]
  | cons I tl ih =>
    simp only [List.cons_append, A.runFromPMF_cons, PMF.bind_bind]
    congr 1
    funext S'
    simpa [List.append_assoc] using ih (hist ++ [I]) S'

/-- `runPMF` distributes over append via `PMF.bind`. -/
public theorem runPMF_append (A : BehavioralRandAlg) (l₁ l₂ : List HalfOpenInterval) :
    A.runPMF (l₁ ++ l₂) = (A.runPMF l₁).bind (fun S' ↦ A.runFromPMF l₁ S' l₂) := by
  simpa [runPMF_eq] using A.runFromPMF_append [] ∅ l₁ l₂

/-- Every state in the support of `runFromPMF` is feasible and contained in `S ∪ rest`. -/
public theorem runFromPMF_support (A : BehavioralRandAlg) (hist : List HalfOpenInterval)
    {S : Finset HalfOpenInterval} (hS : IsFeasible S) (rest : List HalfOpenInterval) :
    ∀ S' ∈ (A.runFromPMF hist S rest).support, (∀ J ∈ S', J ∈ S ∨ J ∈ rest) ∧ IsFeasible S' := by
  induction rest generalizing hist S with
  | nil =>
    intro S' hS'
    rw [runFromPMF_nil, PMF.mem_support_pure_iff] at hS'
    subst hS'
    exact ⟨fun J hJ ↦ Or.inl hJ, hS⟩
  | cons I tl ih =>
    intro S' hS'
    rw [runFromPMF_cons, PMF.mem_support_bind_iff] at hS'
    rcases hS' with ⟨S1, hS1, hS'⟩
    obtain ⟨hsub1, hf1⟩ := A.stepPMF_support hist S I hS S1 hS1
    obtain ⟨hsub2, hf2⟩ := ih (hist ++ [I]) hf1 S' hS'
    refine ⟨fun J hJ ↦ ?_, hf2⟩
    rcases hsub2 J hJ with hJS1 | hJtl
    · rcases hsub1 J hJS1 with rfl | hJS
      · exact Or.inr List.mem_cons_self
      · exact Or.inl hJS
    · exact Or.inr (List.mem_cons_of_mem I hJtl)

/-- Every state in the support of `A.runPMF inst` is feasible for `inst`. -/
public theorem runPMF_support_isFeasibleFor (A : BehavioralRandAlg)
    (inst : List HalfOpenInterval) :
    ∀ S ∈ (A.runPMF inst).support, IsFeasibleFor inst S := by
  intro S hS
  obtain ⟨hsub, hf⟩ := A.runFromPMF_support [] isFeasible_empty inst S hS
  refine IsFeasibleFor.mk (fun J hJ ↦ ?_) hf
  rcases hsub J hJ with hE | hmem
  · exact absurd hE (Finset.notMem_empty _)
  · exact hmem

end BehavioralRandAlg

/-- A mixed randomized online algorithm represented as a `PMF` over deterministic online
algorithms (`DetAlg`). -/
public abbrev RandAlg : Type := PMF DetAlg

namespace RandAlg

/-- Output distribution of a mixed randomized algorithm on arrival sequence `inst`. -/
public noncomputable def runPMF (μ : RandAlg) (inst : List HalfOpenInterval) :
    PMF (Finset HalfOpenInterval) :=
  μ.map (fun A ↦ A.run inst)

/-- Expected solution cardinality of a mixed randomized algorithm. -/
public noncomputable def expectedSize (μ : RandAlg) (inst : List HalfOpenInterval) : ℝ :=
  expectedCard (runPMF μ inst)

/-- Equation lemma for `RandAlg.expectedSize`. -/
public theorem expectedSize_eq (μ : RandAlg) (inst : List HalfOpenInterval) :
    expectedSize μ inst = expectedCard (runPMF μ inst) := by
  rw [expectedSize]

/-- Expected size of a mixed randomized algorithm equals the expectation of deterministic sizes. -/
public theorem expectedSize_eq_tsum (μ : RandAlg) (inst : List HalfOpenInterval) :
    expectedSize μ inst = ∑' A : DetAlg, (μ A).toReal * ((A.run inst).card : ℝ) := by
  unfold expectedSize expectedCard runPMF
  have htsum : (∑' S : Finset HalfOpenInterval, (μ.map (fun A ↦ A.run inst) S) * (S.card : ℝ≥0∞)) =
      ∑' A : DetAlg, μ A * ((A.run inst).card : ℝ≥0∞) :=
    Cslib.Probability.PMF.tsum_map_mul μ (fun A ↦ A.run inst) (fun S ↦ (S.card : ℝ≥0∞))
  have hLHS : ∑' S : Finset HalfOpenInterval,
      ((μ.map (fun A ↦ A.run inst) S).toReal * (S.card : ℝ)) =
      (∑' S : Finset HalfOpenInterval,
        (μ.map (fun A ↦ A.run inst) S) * (S.card : ℝ≥0∞)).toReal := by
    rw [ENNReal.tsum_toReal_eq (fun S ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ S) (ENNReal.natCast_ne_top _))]
    congr 1; ext S; rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hRHS : ∑' A : DetAlg, (μ A).toReal * ((A.run inst).card : ℝ) =
      (∑' A : DetAlg, μ A * ((A.run inst).card : ℝ≥0∞)).toReal := by
    rw [ENNReal.tsum_toReal_eq (fun A ↦
      ENNReal.mul_ne_top (PMF.apply_ne_top _ A) (ENNReal.natCast_ne_top _))]
    congr 1; ext A; rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [hLHS, hRHS, htsum]

end RandAlg

/-! ### Weighted intervals (Section 4) -/

/-- A weighted half-open interval with nonnegative real weight (Section 4, `main.tex:610`). -/
@[ext]
public structure WeightedInterval where
  /-- Underlying half-open interval. -/
  interval : HalfOpenInterval
  /-- Nonnegative weight of the interval. -/
  weight : ℝ
  /-- Weight nonnegativity. -/
  weight_nonneg : 0 ≤ weight

/-- A finite set of weighted intervals is feasible iff distinct elements have non-conflicting
underlying intervals. -/
public def IsWeightedFeasible (S : Finset WeightedInterval) : Prop :=
  (S : Set WeightedInterval).Pairwise (fun x y ↦ ¬ x.interval.Conflicts y.interval)

/-- Characterization of `IsWeightedFeasible`. -/
public theorem isWeightedFeasible_iff (S : Finset WeightedInterval) :
    IsWeightedFeasible S ↔ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ x.interval.Conflicts y.interval :=
  Iff.rfl

/-- Total weight of a finite set of weighted intervals. -/
public def totalWeight (S : Finset WeightedInterval) : ℝ :=
  ∑ x ∈ S, x.weight

/-- Formula for `totalWeight`. -/
public theorem totalWeight_eq (S : Finset WeightedInterval) :
    totalWeight S = ∑ x ∈ S, x.weight := by
  rw [totalWeight]

/-- Total weight is always nonnegative. -/
public theorem totalWeight_nonneg (S : Finset WeightedInterval) : 0 ≤ totalWeight S :=
  Finset.sum_nonneg (fun x _ ↦ x.weight_nonneg)

/-- Empty set is weighted-feasible. -/
public theorem isWeightedFeasible_empty : IsWeightedFeasible ∅ := by
  simp [IsWeightedFeasible]

/-- Subsets of weighted-feasible sets are weighted-feasible. -/
public theorem IsWeightedFeasible.subset {S T : Finset WeightedInterval}
    (hT : IsWeightedFeasible T) (hST : S ⊆ T) : IsWeightedFeasible S :=
  hT.mono (Finset.coe_subset.mpr hST)

/-- A weighted-feasible solution for weighted arrival sequence `inst`. -/
public def IsWeightedFeasibleFor (inst : List WeightedInterval)
    (S : Finset WeightedInterval) : Prop :=
  (∀ x ∈ S, x ∈ inst) ∧ IsWeightedFeasible S

/-- Characterization of `IsWeightedFeasibleFor`. -/
public theorem isWeightedFeasibleFor_iff (inst : List WeightedInterval)
    (S : Finset WeightedInterval) :
    IsWeightedFeasibleFor inst S ↔ (∀ x ∈ S, x ∈ inst) ∧ IsWeightedFeasible S :=
  Iff.rfl

/-- Optimal offline weight `OPT(inst)` for a weighted interval instance (Section 4). -/
public noncomputable def optWeight (inst : List WeightedInterval) : ℝ := by
  classical
  have hne : (inst.toFinset.powerset.filter IsWeightedFeasible).Nonempty := by
    refine ⟨∅, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset _, isWeightedFeasible_empty⟩
  exact ((inst.toFinset.powerset.filter IsWeightedFeasible).image totalWeight).max'
    (hne.image totalWeight)

/-- Every weighted-feasible solution for `inst` has total weight at most `optWeight inst`. -/
public theorem totalWeight_le_optWeight {inst : List WeightedInterval}
    {S : Finset WeightedInterval} (hS : IsWeightedFeasibleFor inst S) :
    totalWeight S ≤ optWeight inst := by
  classical
  unfold optWeight
  apply Finset.le_max'
  rw [Finset.mem_image]
  refine ⟨S, ?_, rfl⟩
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun x hx ↦ List.mem_toFinset.mpr (hS.1 x hx), hS.2⟩

/-- There exists an optimal weighted-feasible solution attaining `optWeight inst`. -/
public theorem exists_opt_weighted (inst : List WeightedInterval) :
    ∃ S, IsWeightedFeasibleFor inst S ∧ totalWeight S = optWeight inst := by
  classical
  unfold optWeight
  have hne : (inst.toFinset.powerset.filter IsWeightedFeasible).Nonempty := by
    refine ⟨∅, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset _, isWeightedFeasible_empty⟩
  have hmem := Finset.max'_mem
    ((inst.toFinset.powerset.filter IsWeightedFeasible).image totalWeight) (hne.image totalWeight)
  rw [Finset.mem_image] at hmem
  rcases hmem with ⟨S, hSF, hEq⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hSF
  exact ⟨S, ⟨fun x hx ↦ List.mem_toFinset.mp (hSF.1 hx), hSF.2⟩, hEq⟩

/-- `optWeight` is always nonnegative. -/
public theorem optWeight_nonneg (inst : List WeightedInterval) : 0 ≤ optWeight inst := by
  obtain ⟨S, _, hEq⟩ := exists_opt_weighted inst
  rw [← hEq]
  exact totalWeight_nonneg S

/-- Expected total weight of a probability distribution over finite sets of weighted intervals. -/
public noncomputable def expectedWeight (μ : PMF (Finset WeightedInterval)) : ℝ :=
  ∑' S : Finset WeightedInterval, (μ S).toReal * totalWeight S

/-- Formula for `expectedWeight`. -/
public theorem expectedWeight_eq (μ : PMF (Finset WeightedInterval)) :
    expectedWeight μ = ∑' S : Finset WeightedInterval, (μ S).toReal * totalWeight S := by
  rw [expectedWeight]

/-! ### Random-order arrival permutations (Section 5) -/

/-- Permute a finite arrival list `l` by a permutation `σ` of `Fin l.length`
(Section 5, random-order model). -/
public def permuteList {α : Type*} (l : List α) (σ : Equiv.Perm (Fin l.length)) : List α :=
  List.ofFn (fun i : Fin l.length ↦ l[σ i])

/-- Length of a permuted list equals the original length. -/
@[simp]
public theorem length_permuteList {α : Type*} (l : List α) (σ : Equiv.Perm (Fin l.length)) :
    (permuteList l σ).length = l.length := by
  simp [permuteList]

/-- Indexing into a permuted list. -/
@[simp]
public theorem getElem_permuteList {α : Type*} (l : List α) (σ : Equiv.Perm (Fin l.length))
    (i : ℕ) (hi : i < (permuteList l σ).length) :
    (permuteList l σ)[i] = l[σ ⟨i, by simpa using hi⟩] := by
  simp [permuteList]

/-- `permuteList l σ` is a permutation of `l`. -/
public theorem permuteList_perm {α : Type*} (l : List α) (σ : Equiv.Perm (Fin l.length)) :
    (permuteList l σ).Perm l := by
  classical
  rw [List.perm_iff_count]
  intro a
  have h1 : ∀ m : List α,
      m.count a = (Finset.univ.filter (fun i : Fin m.length ↦ m[i.1] = a)).card := by
    intro m
    induction m with
    | nil => simp
    | cons x xs ih =>
      rw [List.count_cons, ih, Finset.card_filter, Finset.card_filter]
      change (∑ i : Fin xs.length, if xs[i.1] = a then 1 else 0) +
          (if (x == a) = true then 1 else 0) =
        ∑ i : Fin (xs.length + 1), if (x :: xs)[i.1] = a then 1 else 0
      rw [Fin.sum_univ_succ]
      by_cases hxa : x = a <;> simp [hxa, add_comm]
  rw [h1 (permuteList l σ), h1 l]
  refine Finset.card_bij (fun i _ ↦ σ ⟨i.1, by simpa using i.2⟩) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hget := hi.2
    rw [getElem_permuteList] at hget
    exact hget
  · intro i₁ _ i₂ _ heq
    have hfin : (⟨i₁.1, by simpa using i₁.2⟩ : Fin l.length) =
        ⟨i₂.1, by simpa using i₂.2⟩ := σ.injective heq
    have hval : i₁.1 = i₂.1 := congrArg (Fin.val (n := l.length)) hfin
    exact Fin.ext hval
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨⟨(σ.symm j).1, by simp⟩, ?_, by simp⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [getElem_permuteList]
    simpa using hj.2

/-- Permuting an arrival instance preserves `optSize`. -/
public theorem optSize_permuteList (inst : List HalfOpenInterval)
    (σ : Equiv.Perm (Fin inst.length)) :
    optSize (permuteList inst σ) = optSize inst :=
  optSize_perm (permuteList_perm inst σ)

/-- Permuting an arrival instance preserves `numDistinctLengths`. -/
public theorem numDistinctLengths_permuteList (inst : List HalfOpenInterval)
    (σ : Equiv.Perm (Fin inst.length)) :
    numDistinctLengths (permuteList inst σ) = numDistinctLengths inst :=
  numDistinctLengths_perm (permuteList_perm inst σ)

end Papers.arxiv_2303_06127

end
