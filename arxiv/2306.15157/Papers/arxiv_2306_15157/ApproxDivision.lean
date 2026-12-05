module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Kordonis, Petros Maragos,
   "Revisiting Tropical Polynomial Division: Theory, Algorithms and Application to Neural
   Networks", arXiv:2306.15157 (v1), https://arxiv.org/abs/2306.15157v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2306_15157.Defs

import PaperLib.Analysis.PolyhedralBanach.Polytope
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Order.Lattice

/-!
# Approximate Tropical Polynomial Division via Alternating Clustering and Linear Programming

Sample-based approximate tropical polynomial division with bounded term budget, alternating
sample partitioning and linear programming decomposition, lower-epigraph convex-hull constraint
reduction, extreme-point barycentric linear constraints for the candidate slope polytope, and
monotonicity of the sample approximation error (`arXiv:2306.15157v1`), verified under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2306_15157.IsSampleFeasibleTerm`, `IsReducedFeasibleTerm`,
  `IsSampleFeasibleCandidate`, `sampleMaxObjective`, `IsOptimalProb1Candidate`, `clusterSet`,
  `clusterSum`, `clusterCard`, `IsMaximizingPartition`, `exists_isMaximizingPartition`,
  `prob2Objective`, `prob3Objective`,
  `sampleMaxObjective_eq_sum_cluster_of_isMaximizingPartition`, `IsOptimalProb2Candidate`,
  `IsOptimalProb3Term`, `isOptimalProb2Candidate_iff_forall_prob3`.
* `Papers.arxiv_2306_15157.InLowerEpiHull`, `forall_le_iff_forall_mem_lowerHull`,
  `mem_newtonQuotientSet_iff_exists_barycentric_extremePoints`, `IsProb4Feasible`,
  `IsOptimalProb4`, `isOptimalProb3Term_iff_exists_optimalProb4`.
* `Papers.arxiv_2306_15157.exists_optimal_prob3_term`, `IsApproxAlgRun`, `exists_approxAlgRun`,
  `approxError`, `approxError_nonneg`, `approxError_step_le`, `approxError_antitoneOn`,
  `approxError_antitone`, `exists_strictDecrease_approxAlgRun`.

## Source correspondence

* Section V: sample optimization, sample partition, linear programs, lower-hull reduction,
  Algorithm 2, sample error `(14)`, and Proposition 6
  (`\label{MonotProp}`, proved following Appendix `\label{Proof5}`).
* Subsection V-A: extreme-point barycentric formulation.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2306_15157

variable {n N mq k : ℕ}

/-! ### 1. Sample Optimization, Alternating Partition, and LP Decomposition -/

/-- Sample feasibility of an affine term `(a, b)` on sample points `pts`. -/
def IsSampleFeasibleTerm (p d : TropPoly n) (hp : 0 < p.numTerms) (hd : 0 < d.numTerms)
    (pts : Fin N → Fin n → ℝ) (a : Fin n → ℝ) (b : ℝ) : Prop :=
  (∀ j : Fin N, dotProduct a (pts j) + b ≤ polyDiffReal p d hp hd (pts j)) ∧
    a ∈ newtonQuotientSet p d

@[simp, grind =] theorem isSampleFeasibleTerm_iff {p d : TropPoly n} {hp : 0 < p.numTerms}
    {hd : 0 < d.numTerms} {pts : Fin N → Fin n → ℝ} {a : Fin n → ℝ} {b : ℝ} :
    IsSampleFeasibleTerm p d hp hd pts a b ↔
      (∀ j : Fin N, dotProduct a (pts j) + b ≤ polyDiffReal p d hp hd (pts j)) ∧
        a ∈ newtonQuotientSet p d := (Iff.rfl)

/-- Reduced sample feasibility of `(a, b)` imposing upper-bound inequalities only on `j ∈ J`. -/
def IsReducedFeasibleTerm (p d : TropPoly n) (hp : 0 < p.numTerms) (hd : 0 < d.numTerms)
    (pts : Fin N → Fin n → ℝ) (J : Finset (Fin N)) (a : Fin n → ℝ) (b : ℝ) : Prop :=
  (∀ j ∈ J, dotProduct a (pts j) + b ≤ polyDiffReal p d hp hd (pts j)) ∧
    a ∈ newtonQuotientSet p d

@[simp, grind =] theorem isReducedFeasibleTerm_iff {p d : TropPoly n} {hp : 0 < p.numTerms}
    {hd : 0 < d.numTerms} {pts : Fin N → Fin n → ℝ} {J : Finset (Fin N)} {a : Fin n → ℝ} {b : ℝ} :
    IsReducedFeasibleTerm p d hp hd pts J a b ↔
      (∀ j ∈ J, dotProduct a (pts j) + b ≤ polyDiffReal p d hp hd (pts j)) ∧
        a ∈ newtonQuotientSet p d := (Iff.rfl)

/-- Sample feasibility of an `mq`-term tropical polynomial candidate `q`. -/
def IsSampleFeasibleCandidate (p d : TropPoly n) (hp : 0 < p.numTerms) (hd : 0 < d.numTerms)
    (pts : Fin N → Fin n → ℝ) (mq : ℕ) (q : TropPoly n) : Prop :=
  q.numTerms = mq ∧
    ∀ i : Fin q.numTerms, IsSampleFeasibleTerm p d hp hd pts (q.slope i) (q.intercept i)

@[simp, grind =] theorem isSampleFeasibleCandidate_iff {p d : TropPoly n} {hp : 0 < p.numTerms}
    {hd : 0 < d.numTerms} {pts : Fin N → Fin n → ℝ} {q : TropPoly n} :
    IsSampleFeasibleCandidate p d hp hd pts mq q ↔ q.numTerms = mq ∧
      ∀ i : Fin q.numTerms, IsSampleFeasibleTerm p d hp hd pts (q.slope i) (q.intercept i) :=
  (Iff.rfl)

/-- Every sample-feasible candidate `q` satisfies `q(x_j) ≤ p(x_j) - d(x_j)` at all samples. -/
theorem IsSampleFeasibleCandidate.evalReal_le_polyDiffReal {p d q : TropPoly n}
    {hp : 0 < p.numTerms} {hd : 0 < d.numTerms} {pts : Fin N → Fin n → ℝ}
    (hcand : IsSampleFeasibleCandidate p d hp hd pts mq q) (hq : 0 < q.numTerms) (j : Fin N) :
    q.evalReal hq (pts j) ≤ polyDiffReal p d hp hd (pts j) := by
  rw [TropPoly.evalReal_def]; exact Finset.sup'_le _ _ fun i _ ↦ (hcand.2 i).1 j

/-- Sample maximization objective `∑_{j=1}^N q(x_j)` on the sample set `pts`. -/
def sampleMaxObjective (pts : Fin N → Fin n → ℝ) (q : TropPoly n) (hq : 0 < q.numTerms) : ℝ :=
  ∑ j : Fin N, q.evalReal hq (pts j)

theorem sampleMaxObjective_def (pts : Fin N → Fin n → ℝ) (q : TropPoly n) (hq : 0 < q.numTerms) :
    sampleMaxObjective pts q hq = ∑ j : Fin N, q.evalReal hq (pts j) := (rfl)

/-- Global optimality of an `mq`-term candidate `q` for the sample maximization problem. -/
def IsOptimalProb1Candidate (p d : TropPoly n) (hp : 0 < p.numTerms) (hd : 0 < d.numTerms)
    (pts : Fin N → Fin n → ℝ) (hmq : 0 < mq) (q : TropPoly n) : Prop :=
  ∃ hq : q.numTerms = mq, IsSampleFeasibleCandidate p d hp hd pts mq q ∧
    ∀ (q' : TropPoly n) (hq' : q'.numTerms = mq), IsSampleFeasibleCandidate p d hp hd pts mq q' →
      sampleMaxObjective pts q' (hq' ▸ hmq) ≤ sampleMaxObjective pts q (hq ▸ hmq)

@[simp, grind =] theorem isOptimalProb1Candidate_iff {p d : TropPoly n} {hp : 0 < p.numTerms}
    {hd : 0 < d.numTerms} {pts : Fin N → Fin n → ℝ} {hmq : 0 < mq} {q : TropPoly n} :
    IsOptimalProb1Candidate p d hp hd pts hmq q ↔ ∃ hq : q.numTerms = mq,
      IsSampleFeasibleCandidate p d hp hd pts mq q ∧ ∀ (q' : TropPoly n) (hq' : q'.numTerms = mq),
        IsSampleFeasibleCandidate p d hp hd pts mq q' →
          sampleMaxObjective pts q' (hq' ▸ hmq) ≤ sampleMaxObjective pts q (hq ▸ hmq) := (Iff.rfl)

/-- Sample indices assigned to cluster `i` under a partition map `part : Fin N → Fin mq`. -/
def clusterSet (part : Fin N → Fin mq) (i : Fin mq) : Finset (Fin N) :=
  Finset.univ.filter fun j ↦ part j = i
theorem clusterSet_def (part : Fin N → Fin mq) (i : Fin mq) :
    clusterSet part i = Finset.univ.filter fun j ↦ part j = i := (rfl)

@[simp, grind =] theorem mem_clusterSet_iff {part : Fin N → Fin mq} {i : Fin mq} {j : Fin N} :
    j ∈ clusterSet part i ↔ part j = i := by simp [clusterSet_def]

/-- Sum `s_i = ∑_{j ∈ I_i} x_j` of sample vectors in cluster `i`. -/
def clusterSum (pts : Fin N → Fin n → ℝ) (part : Fin N → Fin mq) (i : Fin mq) : Fin n → ℝ :=
  ∑ j ∈ clusterSet part i, pts j
theorem clusterSum_def (pts : Fin N → Fin n → ℝ) (part : Fin N → Fin mq) (i : Fin mq) :
    clusterSum pts part i = ∑ j ∈ clusterSet part i, pts j := (rfl)

/-- Cardinality `N_i = |I_i|` of sample cluster `i`. -/
def clusterCard (part : Fin N → Fin mq) (i : Fin mq) : ℕ := (clusterSet part i).card
theorem clusterCard_def (part : Fin N → Fin mq) (i : Fin mq) :
    clusterCard part i = (clusterSet part i).card := (rfl)
theorem clusterCard_le (part : Fin N → Fin mq) (i : Fin mq) : clusterCard part i ≤ N := by
  simpa [clusterCard_def] using Finset.card_le_univ (clusterSet part i)

/-- Clusters `clusterSet part i` form a pairwise disjoint partition of `Fin N`. -/
theorem pairwiseDisjoint_clusterSet (part : Fin N → Fin mq) :
    (↑(Finset.univ : Finset (Fin mq)) : Set (Fin mq)).PairwiseDisjoint (clusterSet part) := by
  intro i₁ _ i₂ _ hne; change Disjoint (clusterSet part i₁) (clusterSet part i₂)
  rw [Finset.disjoint_left]
  exact fun j hj₁ hj₂ ↦ hne ((mem_clusterSet_iff.mp hj₁).symm.trans (mem_clusterSet_iff.mp hj₂))

/-- The disjoint union of `clusterSet part i` over `i : Fin mq` equals `Finset.univ`. -/
theorem biUnion_clusterSet (part : Fin N → Fin mq) :
    (Finset.univ : Finset (Fin mq)).biUnion (clusterSet part) = Finset.univ := by ext j; simp

private lemma sum_clusterSet_apply (part : Fin N → Fin mq) (F : Fin mq → Fin N → ℝ) :
    (∑ i : Fin mq, ∑ j ∈ clusterSet part i, F i j) = ∑ j : Fin N, F (part j) j := by
  simp_rw [show ∀ i, (∑ j ∈ clusterSet part i, F i j) = ∑ j ∈ clusterSet part i, F (part j) j from
    fun i ↦ Finset.sum_congr rfl fun j hj ↦ by rw [mem_clusterSet_iff.mp hj]]
  rw [← Finset.sum_biUnion (pairwiseDisjoint_clusterSet part), biUnion_clusterSet]

/-- Partition `part` assigns each sample `pts j` to a maximizing affine term of `q`. -/
def IsMaximizingPartition (pts : Fin N → Fin n → ℝ) (q : TropPoly n)
    (part : Fin N → Fin q.numTerms) : Prop :=
  ∀ j : Fin N, ∀ i' : Fin q.numTerms, dotProduct (q.slope i') (pts j) + q.intercept i' ≤
    dotProduct (q.slope (part j)) (pts j) + q.intercept (part j)

@[simp, grind =] theorem isMaximizingPartition_iff {pts : Fin N → Fin n → ℝ} {q : TropPoly n}
    {part : Fin N → Fin q.numTerms} : IsMaximizingPartition pts q part ↔
      ∀ j : Fin N, ∀ i' : Fin q.numTerms, dotProduct (q.slope i') (pts j) + q.intercept i' ≤
        dotProduct (q.slope (part j)) (pts j) + q.intercept (part j) := (Iff.rfl)

/-- Every tropical polynomial `q` with `0 < q.numTerms` admits a maximizing sample partition. -/
theorem exists_isMaximizingPartition (pts : Fin N → Fin n → ℝ) (q : TropPoly n)
    (hq : 0 < q.numTerms) :
    ∃ part : Fin N → Fin q.numTerms, IsMaximizingPartition pts q part := by
  refine ⟨fun j ↦ Classical.choose (q.exists_term_eq_evalReal hq (pts j)), fun j i' ↦ ?_⟩
  rw [Classical.choose_spec (q.exists_term_eq_evalReal hq (pts j))]
  exact q.term_le_evalReal hq i' (pts j)

/-- Under `IsMaximizingPartition`, the assigned term attains `q.evalReal` at `pts j`. -/
theorem IsMaximizingPartition.evalReal_eq {pts : Fin N → Fin n → ℝ} {q : TropPoly n}
    {part : Fin N → Fin q.numTerms} (hpart : IsMaximizingPartition pts q part)
    (hq : 0 < q.numTerms) (j : Fin N) :
    q.evalReal hq (pts j) = dotProduct (q.slope (part j)) (pts j) + q.intercept (part j) := by
  refine le_antisymm ?_ (q.term_le_evalReal hq (part j) (pts j))
  rw [TropPoly.evalReal_def]; exact Finset.sup'_le _ _ fun i' _ ↦ hpart j i'

/-- Linearized partitioned sample objective `∑_i ∑_{j ∈ I_i} (a_iᵀ x_j + b_i)`. -/
def prob2Objective (pts : Fin N → Fin n → ℝ) (q : TropPoly n)
    (part : Fin N → Fin q.numTerms) : ℝ :=
  ∑ i : Fin q.numTerms, ∑ j ∈ clusterSet part i, (dotProduct (q.slope i) (pts j) + q.intercept i)
theorem prob2Objective_def (pts : Fin N → Fin n → ℝ) (q : TropPoly n)
    (part : Fin N → Fin q.numTerms) : prob2Objective pts q part = ∑ i : Fin q.numTerms,
      ∑ j ∈ clusterSet part i, (dotProduct (q.slope i) (pts j) + q.intercept i) := (rfl)

/-- Single-cluster linear objective `s_iᵀ a + N_i b`. -/
def prob3Objective (s : Fin n → ℝ) (Ni : ℕ) (a : Fin n → ℝ) (b : ℝ) : ℝ :=
  dotProduct s a + (Ni : ℝ) * b
theorem prob3Objective_def :
    prob3Objective (n := n) = fun s (Ni : ℕ) a b ↦ dotProduct s a + (Ni : ℝ) * b := (rfl)
@[simp, grind =] theorem prob3Objective_apply (s : Fin n → ℝ) (Ni : ℕ) (a : Fin n → ℝ) (b : ℝ) :
    prob3Objective s Ni a b = dotProduct s a + (Ni : ℝ) * b := (rfl)

/-- Rewriting `prob2Objective` as a single sum over samples `j : Fin N`. -/
theorem prob2Objective_eq_sum_samples (pts : Fin N → Fin n → ℝ) (q : TropPoly n)
    (part : Fin N → Fin q.numTerms) : prob2Objective pts q part =
      ∑ j : Fin N, (dotProduct (q.slope (part j)) (pts j) + q.intercept (part j)) :=
  sum_clusterSet_apply part fun i j ↦ dotProduct (q.slope i) (pts j) + q.intercept i

/-- Exact decomposition of `prob2Objective` into the sum of per-cluster linear objectives. -/
theorem prob2Objective_eq_sum_prob3Objective (pts : Fin N → Fin n → ℝ) (q : TropPoly n)
    (part : Fin N → Fin q.numTerms) : prob2Objective pts q part =
      ∑ i : Fin q.numTerms, (dotProduct (clusterSum pts part i) (q.slope i) +
        (clusterCard part i : ℝ) * q.intercept i) := by
  rw [prob2Objective_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← clusterCard_def, clusterSum_def,
    sum_dotProduct]
  exact congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ dotProduct_comm (q.slope i) (pts j))

/-- For any sample partition `part`, `prob2Objective pts q part ≤ sampleMaxObjective pts q hq`. -/
theorem prob2Objective_le_sampleMaxObjective (pts : Fin N → Fin n → ℝ) (q : TropPoly n)
    (hq : 0 < q.numTerms) (part : Fin N → Fin q.numTerms) :
    prob2Objective pts q part ≤ sampleMaxObjective pts q hq := by
  rw [prob2Objective_eq_sum_samples, sampleMaxObjective_def]
  exact Finset.sum_le_sum fun j _ ↦ q.term_le_evalReal hq (part j) (pts j)

/-- Under `IsMaximizingPartition`, `∑_j q(x_j)` equals the sum of per-cluster objectives. -/
theorem sampleMaxObjective_eq_sum_cluster_of_isMaximizingPartition
    {pts : Fin N → Fin n → ℝ} {q : TropPoly n} {part : Fin N → Fin q.numTerms}
    (hpart : IsMaximizingPartition pts q part) (hq : 0 < q.numTerms) :
    ∑ j : Fin N, q.evalReal hq (pts j) =
      ∑ i : Fin q.numTerms, (dotProduct (clusterSum pts part i) (q.slope i) +
        (clusterCard part i : ℝ) * q.intercept i) := by
  rw [Finset.sum_congr rfl fun j _ ↦ hpart.evalReal_eq hq j,
    ← prob2Objective_eq_sum_samples, prob2Objective_eq_sum_prob3Objective]

/-- Optimality of a single affine term `(a, b)` for cluster parameters `(s, Ni)`. -/
def IsOptimalProb3Term (p d : TropPoly n) (hp : 0 < p.numTerms) (hd : 0 < d.numTerms)
    (pts : Fin N → Fin n → ℝ) (s : Fin n → ℝ) (Ni : ℕ) (a : Fin n → ℝ) (b : ℝ) : Prop :=
  IsSampleFeasibleTerm p d hp hd pts a b ∧
    ∀ (a' : Fin n → ℝ) (b' : ℝ), IsSampleFeasibleTerm p d hp hd pts a' b' →
      dotProduct s a' + (Ni : ℝ) * b' ≤ dotProduct s a + (Ni : ℝ) * b

@[simp, grind =] theorem isOptimalProb3Term_iff {p d : TropPoly n} {hp : 0 < p.numTerms}
    {hd : 0 < d.numTerms} {pts : Fin N → Fin n → ℝ} {s : Fin n → ℝ} {Ni : ℕ}
    {a : Fin n → ℝ} {b : ℝ} : IsOptimalProb3Term p d hp hd pts s Ni a b ↔
      IsSampleFeasibleTerm p d hp hd pts a b ∧
        ∀ (a' : Fin n → ℝ) (b' : ℝ), IsSampleFeasibleTerm p d hp hd pts a' b' →
          dotProduct s a' + (Ni : ℝ) * b' ≤ dotProduct s a + (Ni : ℝ) * b := (Iff.rfl)

/-- Optimality of an `mq`-term candidate `q` for a fixed partition `part : Fin N → Fin mq`. -/
def IsOptimalProb2Candidate (p d : TropPoly n) (hp : 0 < p.numTerms) (hd : 0 < d.numTerms)
    (pts : Fin N → Fin n → ℝ) (part : Fin N → Fin mq) (q : TropPoly n) : Prop :=
  ∃ hq : q.numTerms = mq, IsSampleFeasibleCandidate p d hp hd pts mq q ∧
    ∀ (q' : TropPoly n) (hq' : q'.numTerms = mq), IsSampleFeasibleCandidate p d hp hd pts mq q' →
      prob2Objective pts q' (fun j ↦ (part j).cast hq'.symm) ≤
        prob2Objective pts q (fun j ↦ (part j).cast hq.symm)

@[simp, grind =] theorem isOptimalProb2Candidate_iff {p d : TropPoly n} {hp : 0 < p.numTerms}
    {hd : 0 < d.numTerms} {pts : Fin N → Fin n → ℝ} {part : Fin N → Fin mq} {q : TropPoly n} :
    IsOptimalProb2Candidate p d hp hd pts part q ↔
      ∃ hq : q.numTerms = mq, IsSampleFeasibleCandidate p d hp hd pts mq q ∧
        ∀ (q' : TropPoly n) (hq' : q'.numTerms = mq),
          IsSampleFeasibleCandidate p d hp hd pts mq q' →
            prob2Objective pts q' (fun j ↦ (part j).cast hq'.symm) ≤
              prob2Objective pts q (fun j ↦ (part j).cast hq.symm) := (Iff.rfl)

private lemma prob2Objective_cast_eq {q : TropPoly n} (hq : q.numTerms = mq)
    (pts : Fin N → Fin n → ℝ) (part : Fin N → Fin mq) :
    prob2Objective pts q (fun j ↦ (part j).cast hq.symm) =
      ∑ i : Fin mq, (dotProduct (clusterSum pts part i) (q.slope (i.cast hq.symm)) +
        (clusterCard part i : ℝ) * q.intercept (i.cast hq.symm)) := by
  subst hq; exact prob2Objective_eq_sum_prob3Objective pts q part

/-- Exact equivalence between the partitioned `mq`-term LP and `mq` single-term LPs. -/
theorem isOptimalProb2Candidate_iff_forall_prob3 {p d : TropPoly n}
    {hp : 0 < p.numTerms} {hd : 0 < d.numTerms} {pts : Fin N → Fin n → ℝ}
    (part : Fin N → Fin mq) (q : TropPoly n) :
    IsOptimalProb2Candidate p d hp hd pts part q ↔
      ∃ hq : q.numTerms = mq, ∀ i : Fin mq,
        IsOptimalProb3Term p d hp hd pts (clusterSum pts part i) (clusterCard part i)
          (q.slope (i.cast hq.symm)) (q.intercept (i.cast hq.symm)) := by
  revert part mq; intro mq part
  by_cases hq_eq : q.numTerms = mq
  · revert part; cases hq_eq; intro part; constructor
    · rintro ⟨_, hcand, hmax⟩; refine ⟨rfl, fun i₀ ↦ ⟨hcand.2 i₀, fun a' b' hab' ↦ ?_⟩⟩
      classical
      let q' : TropPoly n :=
        ⟨q.numTerms, Function.update q.slope i₀ a', Function.update q.intercept i₀ b'⟩
      have hcand' : IsSampleFeasibleCandidate p d hp hd pts q.numTerms q' := ⟨rfl, fun l ↦ by
        by_cases hl : l = i₀; · rw [hl]; simpa [q'] using hab'
        · simpa [q', hl] using hcand.2 l⟩
      have hle : prob2Objective pts q' part ≤ prob2Objective pts q part := hmax q' rfl hcand'
      rw [prob2Objective_eq_sum_prob3Objective, prob2Objective_eq_sum_prob3Objective,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hle
      have herase := Finset.sum_congr (s₁ := Finset.univ.erase i₀) rfl fun i hi ↦ show
        dotProduct (clusterSum pts part i) (q'.slope i) +
            (clusterCard part i : ℝ) * q'.intercept i =
          dotProduct (clusterSum pts part i) (q.slope i) +
            (clusterCard part i : ℝ) * q.intercept i by simp [q', Finset.ne_of_mem_erase hi]
      rw [herase, add_le_add_iff_right] at hle; simpa [q'] using hle
    · rintro ⟨_, hopt⟩; refine ⟨rfl, ⟨rfl, fun i ↦ (hopt i).1⟩, fun q' hq' hcand' ↦ ?_⟩
      rw [prob2Objective_cast_eq hq', prob2Objective_cast_eq rfl]
      exact Finset.sum_le_sum fun i _ ↦ (hopt i).2 _ _ (hcand'.2 (i.cast hq'.symm))
  · exact ⟨fun ⟨h, _⟩ ↦ (hq_eq h).elim, fun ⟨h, _⟩ ↦ (hq_eq h).elim⟩

/-! ### 2. Lower-Epigraph Convex-Hull Constraint Reduction -/

/-- `J` spans the lower epigraph hull of `(pts j, fval j)` in `ℝ^n × ℝ`. -/
def InLowerEpiHull (pts : Fin N → Fin n → ℝ) (fval : Fin N → ℝ) (J : Finset (Fin N)) : Prop :=
  ∀ j : Fin N, (pts j, fval j) ∈
    convexHull ℝ ((fun l ↦ (pts l, fval l)) '' (J : Set (Fin N))) +
      (({0} : Set (Fin n → ℝ)) ×ˢ Set.Ici (0 : ℝ))

@[simp, grind =] theorem inLowerEpiHull_iff {pts : Fin N → Fin n → ℝ} {fval : Fin N → ℝ}
    {J : Finset (Fin N)} : InLowerEpiHull pts fval J ↔ ∀ j : Fin N, (pts j, fval j) ∈
      convexHull ℝ ((fun l ↦ (pts l, fval l)) '' (J : Set (Fin N))) +
        (({0} : Set (Fin n → ℝ)) ×ˢ Set.Ici (0 : ℝ)) := (Iff.rfl)

/-- The full sample index set `Finset.univ` always satisfies `InLowerEpiHull`. -/
theorem inLowerEpiHull_univ (pts : Fin N → Fin n → ℝ) (fval : Fin N → ℝ) :
    InLowerEpiHull pts fval Finset.univ := fun j ↦
  ⟨(pts j, fval j), subset_convexHull ℝ _ ⟨j, by simp, rfl⟩, (0, 0),
    ⟨Set.mem_singleton 0, le_rfl⟩, by simp⟩

/-- Under `InLowerEpiHull pts fval J`, all sample upper bounds reduce to `j ∈ J`. -/
theorem forall_le_iff_forall_mem_lowerHull {pts : Fin N → Fin n → ℝ} {fval : Fin N → ℝ}
    {J : Finset (Fin N)} (hJ : InLowerEpiHull pts fval J) (a : Fin n → ℝ) (b : ℝ) :
    (∀ j : Fin N, dotProduct a (pts j) + b ≤ fval j) ↔
      ∀ j ∈ J, dotProduct a (pts j) + b ≤ fval j := by
  refine ⟨fun h j _ ↦ h j, fun h j ↦ ?_⟩
  rcases Set.mem_add.mp (hJ j) with ⟨⟨u, v⟩, huv, ⟨w₁, w₂⟩, ⟨rfl : w₁ = 0, hw₂ : 0 ≤ w₂⟩, hsum⟩
  have hu : u = pts j := by simpa using congrArg Prod.fst hsum
  have hv : v ≤ fval j := by have := congrArg Prod.snd hsum; dsimp at this; linarith
  let φ : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ dotProduct a q.1 - q.2
      map_add' := fun q₁ q₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]; ring
      map_smul' := fun c q ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul, RingHom.id_apply]
        ring }
  have hsub : ((fun l ↦ (pts l, fval l)) '' (J : Set (Fin N))) ⊆
      {q : (Fin n → ℝ) × ℝ | φ q ≤ -b} := by
    rintro _ ⟨l, hlJ, rfl⟩; change dotProduct a (pts l) - fval l ≤ -b; linarith [h l hlJ]
  have huv_le : dotProduct a u - v ≤ -b :=
    convexHull_min hsub (convex_halfSpace_le φ.isLinear (-b)) huv
  rw [← hu]; linarith

/-- Equivalence between `IsReducedFeasibleTerm` on `J` and `IsSampleFeasibleTerm` under
`InLowerEpiHull`. -/
theorem isReducedFeasibleTerm_iff_isSampleFeasibleTerm {p d : TropPoly n}
    {hp : 0 < p.numTerms} {hd : 0 < d.numTerms} {pts : Fin N → Fin n → ℝ} {J : Finset (Fin N)}
    (hJ : InLowerEpiHull pts (fun j ↦ polyDiffReal p d hp hd (pts j)) J)
    (a : Fin n → ℝ) (b : ℝ) :
    IsReducedFeasibleTerm p d hp hd pts J a b ↔ IsSampleFeasibleTerm p d hp hd pts a b := by
  rw [isReducedFeasibleTerm_iff, isSampleFeasibleTerm_iff,
    forall_le_iff_forall_mem_lowerHull hJ a b]

/-! ### 3. Extreme-Point Linear Constraints for `newtonQuotientSet` -/

/-- Finite injective enumeration of `p.newtonPolytope.extremePoints ℝ`. -/
theorem exists_extremePoints_enumeration (p : TropPoly n) :
    ∃ (k : ℕ) (a_ext : Fin k → Fin n → ℝ),
      Function.Injective a_ext ∧ Set.range a_ext = p.newtonPolytope.extremePoints ℝ := by
  let S : Finset (Fin n → ℝ) := p.isPolytope_newtonPolytope.extremePoints_finite.toFinset
  refine ⟨S.card, fun l ↦ (S.equivFin.symm l : Fin n → ℝ),
    fun l₁ l₂ h ↦ S.equivFin.symm.injective (Subtype.ext h), ?_⟩
  ext u; simp only [Set.mem_range]
  exact ⟨fun ⟨l, hl⟩ ↦ hl ▸ (Set.Finite.mem_toFinset _).mp (S.equivFin.symm l).2,
    fun hu ↦ ⟨S.equivFin ⟨u, (Set.Finite.mem_toFinset _).mpr hu⟩, by simp⟩⟩

private lemma mem_convexHull_range_iff_exists_barycentric
    (a_ext : Fin k → Fin n → ℝ) (u : Fin n → ℝ) :
    u ∈ convexHull ℝ (Set.range a_ext) ↔ ∃ w : Fin k → ℝ,
      (∀ l, 0 ≤ w l) ∧ (∑ l : Fin k, w l = 1) ∧ u = ∑ l : Fin k, w l • a_ext l := by
  refine ⟨fun hu ↦ ?_, fun ⟨w, hw₀, hw₁, heq⟩ ↦
    heq ▸ mem_convexHull_of_exists_fintype w a_ext hw₀ hw₁ Set.mem_range_self rfl⟩
  rw [convexHull_range_eq_exists_affineCombination] at hu
  rcases hu with ⟨s, w, hw₀, hw₁, hcomb⟩; classical
  have hfilt : (Finset.univ : Finset (Fin k)).filter (· ∈ s) = s := by ext l; simp
  refine ⟨fun l ↦ if l ∈ s then w l else 0,
    fun l ↦ by dsimp only; split_ifs with hl; exacts [hw₀ l hl, le_rfl],
    by rw [← Finset.sum_filter, hfilt, hw₁], ?_⟩
  rw [← hcomb, Finset.affineCombination_eq_linear_combination s a_ext w hw₁, ← hfilt,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun l _ ↦ by by_cases hl : l ∈ s <;> simp [hl]

/-- Barycentric linear-constraint characterization of `a_hat ∈ newtonQuotientSet p d` via the
extreme points `a_ext` of `p.newtonPolytope`. -/
theorem mem_newtonQuotientSet_iff_exists_barycentric_extremePoints {p d : TropPoly n}
    {a_ext : Fin k → Fin n → ℝ} (ha_ext : Set.range a_ext = p.newtonPolytope.extremePoints ℝ)
    (a_hat : Fin n → ℝ) : a_hat ∈ newtonQuotientSet p d ↔
      ∃ lam : Fin d.numTerms → Fin k → ℝ, (∀ j l, 0 ≤ lam j l) ∧ (∀ j, ∑ l : Fin k, lam j l = 1) ∧
        ∀ j, a_hat + d.slope j = ∑ l : Fin k, lam j l • a_ext l := by
  have hpoly : p.newtonPolytope = convexHull ℝ (Set.range a_ext) :=
    ha_ext ▸ p.isPolytope_newtonPolytope.convexHull_extremePoints
  rw [mem_newtonQuotientSet_iff]; simp_rw [hpoly, mem_convexHull_range_iff_exists_barycentric]
  exact ⟨fun h ↦ ⟨fun j ↦ Classical.choose (h j),
      fun j l ↦ (Classical.choose_spec (h j)).1 l, fun j ↦ (Classical.choose_spec (h j)).2.1,
      fun j ↦ (Classical.choose_spec (h j)).2.2⟩,
    fun ⟨lam, h₀, h₁, heq⟩ j ↦ ⟨lam j, h₀ j, h₁ j, heq j⟩⟩

/-- Feasibility in the explicit linear program with extreme-point barycentric variables `lam`. -/
def IsProb4Feasible (p d : TropPoly n) (hp : 0 < p.numTerms) (hd : 0 < d.numTerms)
    (pts : Fin N → Fin n → ℝ) (J : Finset (Fin N)) (a_ext : Fin k → Fin n → ℝ)
    (a : Fin n → ℝ) (b : ℝ) (lam : Fin d.numTerms → Fin k → ℝ) : Prop :=
  (∀ j ∈ J, dotProduct a (pts j) + b ≤ polyDiffReal p d hp hd (pts j)) ∧
    (∀ j l, 0 ≤ lam j l) ∧ (∀ j, ∑ l : Fin k, lam j l = 1) ∧
    ∀ j, a + d.slope j = ∑ l : Fin k, lam j l • a_ext l

@[simp, grind =] theorem isProb4Feasible_iff {p d : TropPoly n} {hp : 0 < p.numTerms}
    {hd : 0 < d.numTerms} {pts : Fin N → Fin n → ℝ} {J : Finset (Fin N)}
    {a_ext : Fin k → Fin n → ℝ} {a : Fin n → ℝ} {b : ℝ} {lam : Fin d.numTerms → Fin k → ℝ} :
    IsProb4Feasible p d hp hd pts J a_ext a b lam ↔
      (∀ j ∈ J, dotProduct a (pts j) + b ≤ polyDiffReal p d hp hd (pts j)) ∧
        (∀ j l, 0 ≤ lam j l) ∧ (∀ j, ∑ l : Fin k, lam j l = 1) ∧
        ∀ j, a + d.slope j = ∑ l : Fin k, lam j l • a_ext l := (Iff.rfl)

/-- Optimality in the explicit extreme-point linear program for cluster `(s, Ni)`. -/
def IsOptimalProb4 (p d : TropPoly n) (hp : 0 < p.numTerms) (hd : 0 < d.numTerms)
    (pts : Fin N → Fin n → ℝ) (J : Finset (Fin N)) (a_ext : Fin k → Fin n → ℝ)
    (s : Fin n → ℝ) (Ni : ℕ) (a : Fin n → ℝ) (b : ℝ) (lam : Fin d.numTerms → Fin k → ℝ) : Prop :=
  IsProb4Feasible p d hp hd pts J a_ext a b lam ∧
    ∀ (a' : Fin n → ℝ) (b' : ℝ) (lam' : Fin d.numTerms → Fin k → ℝ),
      IsProb4Feasible p d hp hd pts J a_ext a' b' lam' →
        dotProduct s a' + (Ni : ℝ) * b' ≤ dotProduct s a + (Ni : ℝ) * b

@[simp, grind =] theorem isOptimalProb4_iff {p d : TropPoly n} {hp : 0 < p.numTerms}
    {hd : 0 < d.numTerms} {pts : Fin N → Fin n → ℝ} {J : Finset (Fin N)}
    {a_ext : Fin k → Fin n → ℝ} {s : Fin n → ℝ} {Ni : ℕ} {a : Fin n → ℝ} {b : ℝ}
    {lam : Fin d.numTerms → Fin k → ℝ} : IsOptimalProb4 p d hp hd pts J a_ext s Ni a b lam ↔
      IsProb4Feasible p d hp hd pts J a_ext a b lam ∧
        ∀ (a' : Fin n → ℝ) (b' : ℝ) (lam' : Fin d.numTerms → Fin k → ℝ),
          IsProb4Feasible p d hp hd pts J a_ext a' b' lam' →
            dotProduct s a' + (Ni : ℝ) * b' ≤ dotProduct s a + (Ni : ℝ) * b := (Iff.rfl)

/-- Projection of `IsProb4Feasible` onto `(a, b)` equals `IsReducedFeasibleTerm`. -/
theorem isReducedFeasibleTerm_iff_exists_prob4Feasible {p d : TropPoly n}
    {hp : 0 < p.numTerms} {hd : 0 < d.numTerms} {pts : Fin N → Fin n → ℝ}
    {J : Finset (Fin N)} {a_ext : Fin k → Fin n → ℝ}
    (ha_ext : Set.range a_ext = p.newtonPolytope.extremePoints ℝ) (a : Fin n → ℝ) (b : ℝ) :
    IsReducedFeasibleTerm p d hp hd pts J a b ↔
      ∃ lam : Fin d.numTerms → Fin k → ℝ, IsProb4Feasible p d hp hd pts J a_ext a b lam := by
  rw [isReducedFeasibleTerm_iff,
    mem_newtonQuotientSet_iff_exists_barycentric_extremePoints ha_ext]
  exact ⟨fun ⟨hJ, lam, h⟩ ↦ ⟨lam, hJ, h⟩, fun ⟨lam, hJ, h⟩ ↦ ⟨hJ, lam, h⟩⟩

/-- Exact equivalence between optimal solutions of the single-cluster problem and of the
explicit extreme-point linear program. -/
theorem isOptimalProb3Term_iff_exists_optimalProb4 {p d : TropPoly n}
    {hp : 0 < p.numTerms} {hd : 0 < d.numTerms} {pts : Fin N → Fin n → ℝ} {J : Finset (Fin N)}
    (hJ : InLowerEpiHull pts (fun j ↦ polyDiffReal p d hp hd (pts j)) J)
    {a_ext : Fin k → Fin n → ℝ} (ha_ext : Set.range a_ext = p.newtonPolytope.extremePoints ℝ)
    (s : Fin n → ℝ) (Ni : ℕ) (a : Fin n → ℝ) (b : ℝ) :
    IsOptimalProb3Term p d hp hd pts s Ni a b ↔
      ∃ lam : Fin d.numTerms → Fin k → ℝ, IsOptimalProb4 p d hp hd pts J a_ext s Ni a b lam := by
  have hfeas : ∀ (a' : Fin n → ℝ) (b' : ℝ), IsSampleFeasibleTerm p d hp hd pts a' b' ↔
      ∃ lam', IsProb4Feasible p d hp hd pts J a_ext a' b' lam' := fun a' b' ↦
    (isReducedFeasibleTerm_iff_isSampleFeasibleTerm hJ a' b').symm.trans
      (isReducedFeasibleTerm_iff_exists_prob4Feasible ha_ext a' b')
  refine ⟨fun ⟨hab, hmax⟩ ↦ ?_, fun ⟨lam, hlam, hmax⟩ ↦ ⟨(hfeas a b).mpr ⟨lam, hlam⟩, ?_⟩⟩
  · rcases (hfeas a b).mp hab with ⟨lam, hlam⟩
    exact ⟨lam, hlam, fun a' b' lam' hlam' ↦ hmax a' b' ((hfeas a' b').mpr ⟨lam', hlam'⟩)⟩
  · intro a' b' hab'; rcases (hfeas a' b').mp hab' with ⟨lam', hlam'⟩
    exact hmax a' b' lam' hlam'

/-! ### 4. LP Feasibility, Attainment, Alternating Algorithm, and Error Monotonicity -/

private noncomputable def maxSampleIntercept (p d : TropPoly n) (hp : 0 < p.numTerms)
    (hd : 0 < d.numTerms) (pts : Fin N → Fin n → ℝ) (a : Fin n → ℝ) : ℝ :=
  if hN : 0 < N then (Finset.univ : Finset (Fin N)).inf'
    (by have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN; exact Finset.univ_nonempty)
    (fun j ↦ polyDiffReal p d hp hd (pts j) - dotProduct a (pts j))
  else 0

private lemma isSampleFeasibleTerm_maxSampleIntercept {p d : TropPoly n}
    (hp : 0 < p.numTerms) (hd : 0 < d.numTerms) (pts : Fin N → Fin n → ℝ)
    {a : Fin n → ℝ} (ha : a ∈ newtonQuotientSet p d) :
    IsSampleFeasibleTerm p d hp hd pts a (maxSampleIntercept p d hp hd pts a) := by
  refine ⟨fun j ↦ ?_, ha⟩
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ j)
  have hle : maxSampleIntercept p d hp hd pts a ≤
      polyDiffReal p d hp hd (pts j) - dotProduct a (pts j) := by
    rw [maxSampleIntercept, dite_eq_left_of_eq_true (eq_true hN)]
    exact Finset.inf'_le _ (Finset.mem_univ j)
  linarith

private lemma le_maxSampleIntercept_of_isSampleFeasibleTerm {p d : TropPoly n}
    {hp : 0 < p.numTerms} {hd : 0 < d.numTerms} {pts : Fin N → Fin n → ℝ}
    (hN : 0 < N) {a : Fin n → ℝ} {b : ℝ} (hab : IsSampleFeasibleTerm p d hp hd pts a b) :
    b ≤ maxSampleIntercept p d hp hd pts a := by
  rw [maxSampleIntercept, dite_eq_left_of_eq_true (eq_true hN)]
  exact Finset.le_inf' _ _ fun j _ ↦ by linarith [hab.1 j]

private lemma continuous_maxSampleIntercept (p d : TropPoly n) (hp : 0 < p.numTerms)
    (hd : 0 < d.numTerms) (pts : Fin N → Fin n → ℝ) :
    Continuous (maxSampleIntercept p d hp hd pts) := by
  unfold maxSampleIntercept; split_ifs with hN
  · have hne : (Finset.univ : Finset (Fin N)).Nonempty := by
      have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN; exact Finset.univ_nonempty
    refine Continuous.finset_inf'_apply hne fun j _ ↦ continuous_const.sub ?_
    simpa [dotProduct] using
      (by fun_prop : Continuous fun a : Fin n → ℝ ↦ ∑ l : Fin n, a l * pts j l)
  · exact continuous_const

/-- Whenever `newtonQuotientSet p d` is nonempty, the single-cluster LP for any cluster `i` of
`part` is feasible and attains an optimal term `(a_opt, b_opt)`. -/
theorem exists_optimal_prob3_term {p d : TropPoly n} (hp : 0 < p.numTerms) (hd : 0 < d.numTerms)
    (pts : Fin N → Fin n → ℝ) (hC : (newtonQuotientSet p d).Nonempty)
    (part : Fin N → Fin mq) (i : Fin mq) : ∃ (a_opt : Fin n → ℝ) (b_opt : ℝ),
      IsOptimalProb3Term p d hp hd pts (clusterSum pts part i) (clusterCard part i)
        a_opt b_opt := by
  let s := clusterSum pts part i; let Ni := clusterCard part i
  have hdot : Continuous fun a : Fin n → ℝ ↦ dotProduct s a := by
    simpa [dotProduct] using (by fun_prop : Continuous fun a : Fin n → ℝ ↦ ∑ l : Fin n, s l * a l)
  have hcont : Continuous fun a ↦
      dotProduct s a + (Ni : ℝ) * maxSampleIntercept p d hp hd pts a :=
    hdot.add (continuous_const.mul (continuous_maxSampleIntercept p d hp hd pts))
  obtain ⟨a_opt, ha_opt, hmax⟩ :=
    (isCompact_newtonQuotientSet hd).exists_isMaxOn hC hcont.continuousOn
  refine ⟨a_opt, maxSampleIntercept p d hp hd pts a_opt,
    isSampleFeasibleTerm_maxSampleIntercept hp hd pts ha_opt, fun a' b' hab' ↦ ?_⟩
  have hle_b : (Ni : ℝ) * b' ≤ (Ni : ℝ) * maxSampleIntercept p d hp hd pts a' := by
    rcases Nat.eq_zero_or_pos Ni with h0 | hpos; · simp [h0]
    · exact mul_le_mul_of_nonneg_left (le_maxSampleIntercept_of_isSampleFeasibleTerm
        (lt_of_lt_of_le hpos (clusterCard_le part i)) hab') (Nat.cast_nonneg Ni)
  exact (add_le_add le_rfl hle_b).trans (hmax hab'.2)

/-- Execution trace of the alternating clustering and linear programming algorithm. -/
def IsApproxAlgRun (p d : TropPoly n) (hp : 0 < p.numTerms) (hd : 0 < d.numTerms)
    (pts : Fin N → Fin n → ℝ) (q : ℕ → TropPoly n) (part : ℕ → Fin N → Fin mq) : Prop :=
  ∀ t : ℕ, ∃ hq : (q (t + 1)).numTerms = mq,
    (∀ i : Fin mq,
      IsOptimalProb3Term p d hp hd pts (clusterSum pts (part t) i) (clusterCard (part t) i)
        ((q (t + 1)).slope (i.cast hq.symm)) ((q (t + 1)).intercept (i.cast hq.symm))) ∧
    IsMaximizingPartition pts (q (t + 1)) (fun j ↦ (part (t + 1) j).cast hq.symm)

@[simp, grind =] theorem isApproxAlgRun_iff {p d : TropPoly n} {hp : 0 < p.numTerms}
    {hd : 0 < d.numTerms} {pts : Fin N → Fin n → ℝ} {q : ℕ → TropPoly n}
    {part : ℕ → Fin N → Fin mq} : IsApproxAlgRun p d hp hd pts q part ↔
      ∀ t : ℕ, ∃ hq : (q (t + 1)).numTerms = mq,
        (∀ i : Fin mq,
          IsOptimalProb3Term p d hp hd pts (clusterSum pts (part t) i) (clusterCard (part t) i)
            ((q (t + 1)).slope (i.cast hq.symm)) ((q (t + 1)).intercept (i.cast hq.symm))) ∧
        IsMaximizingPartition pts (q (t + 1)) (fun j ↦ (part (t + 1) j).cast hq.symm) := (Iff.rfl)

/-- Every iterate `q (t + 1)` of an `IsApproxAlgRun` has positive term count when `0 < mq`. -/
theorem IsApproxAlgRun.numTerms_succ_pos {p d : TropPoly n} {hp : 0 < p.numTerms}
    {hd : 0 < d.numTerms} {pts : Fin N → Fin n → ℝ} {q : ℕ → TropPoly n}
    {part : ℕ → Fin N → Fin mq} (hrun : IsApproxAlgRun p d hp hd pts q part)
    (hmq : 0 < mq) (t : ℕ) : 0 < (q (t + 1)).numTerms := by
  rcases hrun t with ⟨hq, -⟩; exact hq ▸ hmq

/-- Every iterate `q (t + 1)` of an `IsApproxAlgRun` is a sample-feasible `mq`-term candidate. -/
theorem IsApproxAlgRun.isSampleFeasibleCandidate_succ {p d : TropPoly n}
    {hp : 0 < p.numTerms} {hd : 0 < d.numTerms} {pts : Fin N → Fin n → ℝ}
    {q : ℕ → TropPoly n} {part : ℕ → Fin N → Fin mq}
    (hrun : IsApproxAlgRun p d hp hd pts q part) (t : ℕ) :
    IsSampleFeasibleCandidate p d hp hd pts mq (q (t + 1)) := by
  rcases hrun t with ⟨hq, hopt, -⟩; exact ⟨hq, fun l ↦ by simpa using (hopt (l.cast hq)).1⟩

/-- From any initial partition `part₀` (`0 < mq`), whenever `newtonQuotientSet p d` is nonempty
there exists a valid infinite execution trace `IsApproxAlgRun` starting at `part 0 = part₀`. -/
theorem exists_approxAlgRun {p d : TropPoly n} (hp : 0 < p.numTerms) (hd : 0 < d.numTerms)
    (hmq : 0 < mq) (pts : Fin N → Fin n → ℝ) (hC : (newtonQuotientSet p d).Nonempty)
    (part₀ : Fin N → Fin mq) : ∃ (q : ℕ → TropPoly n) (part : ℕ → Fin N → Fin mq),
      part 0 = part₀ ∧ IsApproxAlgRun p d hp hd pts q part := by
  let stepQ (cur : Fin N → Fin mq) : TropPoly n :=
    ⟨mq, fun i ↦ Classical.choose (exists_optimal_prob3_term hp hd pts hC cur i),
      fun i ↦ Classical.choose (Classical.choose_spec
        (exists_optimal_prob3_term hp hd pts hC cur i))⟩
  let stepPart (cur : Fin N → Fin mq) : Fin N → Fin mq :=
    Classical.choose (exists_isMaximizingPartition pts (stepQ cur) hmq)
  let part : ℕ → Fin N → Fin mq := fun t ↦ stepPart^[t] part₀
  let q : ℕ → TropPoly n := fun | 0 => TropPoly.bot n | t + 1 => stepQ (part t)
  refine ⟨q, part, rfl, fun t ↦ ⟨rfl, fun i ↦ Classical.choose_spec
    (Classical.choose_spec (exists_optimal_prob3_term hp hd pts hC (part t) i)), ?_⟩⟩
  rw [show part (t + 1) = stepPart (part t) from Function.iterate_succ_apply' stepPart t part₀]
  exact Classical.choose_spec (exists_isMaximizingPartition pts (stepQ (part t)) hmq)

/-- Sample approximation error `∑_{j=1}^N (p(x_j) - d(x_j) - q(x_j))`. -/
def approxError (p d : TropPoly n) (hp : 0 < p.numTerms) (hd : 0 < d.numTerms)
    (pts : Fin N → Fin n → ℝ) (q : TropPoly n) (hq : 0 < q.numTerms) : ℝ :=
  ∑ j : Fin N, (p.evalReal hp (pts j) - d.evalReal hd (pts j) - q.evalReal hq (pts j))
theorem approxError_def (p d : TropPoly n) (hp : 0 < p.numTerms) (hd : 0 < d.numTerms)
    (pts : Fin N → Fin n → ℝ) (q : TropPoly n) (hq : 0 < q.numTerms) :
    approxError p d hp hd pts q hq = ∑ j : Fin N,
      (p.evalReal hp (pts j) - d.evalReal hd (pts j) - q.evalReal hq (pts j)) := (rfl)

/-- Decomposition of `approxError` as `∑_j f(x_j) - sampleMaxObjective pts q hq`. -/
theorem approxError_eq_sum_polyDiffReal_sub_sampleMaxObjective (p d : TropPoly n)
    (hp : 0 < p.numTerms) (hd : 0 < d.numTerms) (pts : Fin N → Fin n → ℝ)
    (q : TropPoly n) (hq : 0 < q.numTerms) : approxError p d hp hd pts q hq =
      (∑ j : Fin N, polyDiffReal p d hp hd (pts j)) - sampleMaxObjective pts q hq := by
  rw [approxError_def, sampleMaxObjective_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [polyDiffReal_def]

/-- Sample approximation error is nonnegative for every sample-feasible candidate `q`. -/
theorem approxError_nonneg_of_isSampleFeasibleCandidate {p d q : TropPoly n}
    {hp : 0 < p.numTerms} {hd : 0 < d.numTerms} {pts : Fin N → Fin n → ℝ}
    (hcand : IsSampleFeasibleCandidate p d hp hd pts mq q) (hq : 0 < q.numTerms) :
    0 ≤ approxError p d hp hd pts q hq := by
  rw [approxError_def]; refine Finset.sum_nonneg fun j _ ↦ ?_
  have hle := hcand.evalReal_le_polyDiffReal hq j; rw [polyDiffReal_def] at hle; linarith

/-- Nonnegativity of `approxError` at every step `t ≥ 1` of an `IsApproxAlgRun`. -/
theorem approxError_nonneg {p d : TropPoly n} {hp : 0 < p.numTerms}
    {hd : 0 < d.numTerms} {pts : Fin N → Fin n → ℝ} {q : ℕ → TropPoly n}
    {part : ℕ → Fin N → Fin mq} (hrun : IsApproxAlgRun p d hp hd pts q part)
    {t : ℕ} (ht : 1 ≤ t) (hq : 0 < (q t).numTerms) :
    0 ≤ approxError p d hp hd pts (q t) hq := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact approxError_nonneg_of_isSampleFeasibleCandidate (hrun.isSampleFeasibleCandidate_succ m) hq

/-- One-step non-decreasing property of `sampleMaxObjective` along an `IsApproxAlgRun`. -/
theorem sampleMaxObjective_step_le {p d : TropPoly n} {hp : 0 < p.numTerms}
    {hd : 0 < d.numTerms} {pts : Fin N → Fin n → ℝ} {q : ℕ → TropPoly n}
    {part : ℕ → Fin N → Fin mq} (hrun : IsApproxAlgRun p d hp hd pts q part)
    (hmq : 0 < mq) (t : ℕ) :
    sampleMaxObjective pts (q (t + 1)) (hrun.numTerms_succ_pos hmq t) ≤
      sampleMaxObjective pts (q (t + 2)) (hrun.numTerms_succ_pos hmq (t + 1)) := by
  have hq₁_pos := hrun.numTerms_succ_pos hmq t
  have hq₂_pos := hrun.numTerms_succ_pos hmq (t + 1)
  have hcand₁ := hrun.isSampleFeasibleCandidate_succ t
  rcases hrun t with ⟨hq₁, _, hmax₁⟩; rcases hrun (t + 1) with ⟨hq₂, hopt₂, _⟩
  rw [sampleMaxObjective_def (q := q (t + 1)),
    sampleMaxObjective_eq_sum_cluster_of_isMaximizingPartition hmax₁ hq₁_pos,
    ← prob2Objective_eq_sum_prob3Objective, prob2Objective_cast_eq hq₁]
  refine le_trans ?_ (prob2Objective_le_sampleMaxObjective pts (q (t + 2)) hq₂_pos
    (fun j ↦ (part (t + 1) j).cast hq₂.symm))
  rw [prob2Objective_cast_eq hq₂]
  exact Finset.sum_le_sum fun i _ ↦ (hopt₂ i).2 _ _ (hcand₁.2 (i.cast hq₁.symm))

/-- One-step monotonicity `e(t + 1) ≤ e(t)` of the sample approximation error for `t ≥ 1`. -/
theorem approxError_step_le {p d : TropPoly n} {hp : 0 < p.numTerms}
    {hd : 0 < d.numTerms} {pts : Fin N → Fin n → ℝ} {q : ℕ → TropPoly n}
    {part : ℕ → Fin N → Fin mq} (hrun : IsApproxAlgRun p d hp hd pts q part)
    (hmq : 0 < mq) (t : ℕ) :
    approxError p d hp hd pts (q (t + 2)) (hrun.numTerms_succ_pos hmq (t + 1)) ≤
      approxError p d hp hd pts (q (t + 1)) (hrun.numTerms_succ_pos hmq t) := by
  rw [approxError_eq_sum_polyDiffReal_sub_sampleMaxObjective,
    approxError_eq_sum_polyDiffReal_sub_sampleMaxObjective]
  exact sub_le_sub_left (sampleMaxObjective_step_le hrun hmq t) _

/-- `AntitoneOn` formulation of error monotonicity on `Set.Ici 0`. -/
theorem approxError_antitoneOn {p d : TropPoly n} {hp : 0 < p.numTerms}
    {hd : 0 < d.numTerms} {pts : Fin N → Fin n → ℝ} {q : ℕ → TropPoly n}
    {part : ℕ → Fin N → Fin mq} (hrun : IsApproxAlgRun p d hp hd pts q part) (hmq : 0 < mq) :
    AntitoneOn
      (fun t : ℕ ↦ approxError p d hp hd pts (q (t + 1)) (hrun.numTerms_succ_pos hmq t))
      (Set.Ici 0) :=
  (antitone_nat_of_succ_le
    (f := fun t : ℕ ↦ approxError p d hp hd pts (q (t + 1)) (hrun.numTerms_succ_pos hmq t))
    (approxError_step_le hrun hmq)).antitoneOn _

/-- Monotonicity of `approxError` across arbitrary steps `1 ≤ t₁ ≤ t₂` of an `IsApproxAlgRun`. -/
theorem approxError_antitone {p d : TropPoly n} {hp : 0 < p.numTerms}
    {hd : 0 < d.numTerms} {pts : Fin N → Fin n → ℝ} {q : ℕ → TropPoly n}
    {part : ℕ → Fin N → Fin mq} (hrun : IsApproxAlgRun p d hp hd pts q part) (hmq : 0 < mq)
    {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (hle : t₁ ≤ t₂)
    (hq₁ : 0 < (q t₁).numTerms) (hq₂ : 0 < (q t₂).numTerms) :
    approxError p d hp hd pts (q t₂) hq₂ ≤ approxError p d hp hd pts (q t₁) hq₁ := by
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le' ht₁
  obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_le' (ht₁.trans hle)
  exact antitone_nat_of_succ_le
    (f := fun t : ℕ ↦ approxError p d hp hd pts (q (t + 1)) (hrun.numTerms_succ_pos hmq t))
    (approxError_step_le hrun hmq) (Nat.le_of_succ_le_succ hle)

/-! ### 5. Concrete Non-Vacuity Verification -/

private abbrev nonvacDividend : TropPoly 1 :=
  ⟨2, fun i _ ↦ if i.1 = 0 then (-1 : ℝ) else 1, fun _ ↦ 0⟩
private lemma nonvac_hp : 0 < nonvacDividend.numTerms := Nat.zero_lt_two
private lemma nonvac_hd : 0 < (TropPoly.zeroConst 1).numTerms := Nat.zero_lt_one
private def nonvacPts : Fin 3 → Fin 1 → ℝ := ![fun _ ↦ -1, fun _ ↦ 0, fun _ ↦ 1]

private lemma polyDiffReal_nonvac :
    polyDiffReal nonvacDividend (TropPoly.zeroConst 1) nonvac_hp nonvac_hd (nonvacPts 0) = 1 ∧
      polyDiffReal nonvacDividend (TropPoly.zeroConst 1) nonvac_hp nonvac_hd (nonvacPts 1) = 0 ∧
      polyDiffReal nonvacDividend (TropPoly.zeroConst 1) nonvac_hp nonvac_hd
        (nonvacPts 2) = 1 := by
  have heval : ∀ c : ℝ, nonvacDividend.evalReal nonvac_hp (fun _ ↦ c) = max (-c) c := fun c ↦ by
    refine le_antisymm ?_ (max_le
      (le_trans (by simp [dotProduct]) (nonvacDividend.term_le_evalReal nonvac_hp 0 _))
      (le_trans (by simp [dotProduct]) (nonvacDividend.term_le_evalReal nonvac_hp 1 _)))
    rw [TropPoly.evalReal_def]
    exact Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp [dotProduct]
  refine ⟨?_, ?_, ?_⟩ <;> simp [polyDiffReal_def, TropPoly.evalReal_zeroConst, nonvacPts, heval]

private lemma isSampleFeasibleTerm_nonvac_iff (a : Fin 1 → ℝ) (b : ℝ) :
    IsSampleFeasibleTerm nonvacDividend (TropPoly.zeroConst 1) nonvac_hp nonvac_hd nonvacPts a b ↔
      -1 ≤ a 0 ∧ a 0 ≤ 1 ∧ b ≤ 0 := by
  rcases polyDiffReal_nonvac with ⟨hf0, hf1, hf2⟩
  rw [isSampleFeasibleTerm_iff, mem_newtonQuotientSet_iff]; constructor
  · rintro ⟨hpts, hC⟩
    have ha : a ∈ convexHull ℝ (Set.range nonvacDividend.slope) := by
      rw [← TropPoly.newtonPolytope_def]; simpa using hC ⟨0, nonvac_hd⟩
    have hconv : Convex ℝ {u : Fin 1 → ℝ | -1 ≤ u 0 ∧ u 0 ≤ 1} :=
      fun u₁ hu₁ u₂ hu₂ c₁ c₂ hc₁ hc₂ _ ↦ by
        change -1 ≤ (c₁ • u₁ + c₂ • u₂) 0 ∧ (c₁ • u₁ + c₂ • u₂) 0 ≤ 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact ⟨by nlinarith [hu₁.1, hu₂.1], by nlinarith [hu₁.2, hu₂.2]⟩
    have hsub : Set.range nonvacDividend.slope ⊆ {u : Fin 1 → ℝ | -1 ≤ u 0 ∧ u 0 ≤ 1} := by
      rintro _ ⟨i, rfl⟩; fin_cases i <;> simp
    obtain ⟨h₁, h₂⟩ := convexHull_min hsub hconv ha
    exact ⟨h₁, h₂, by have hb := hpts 1; rw [hf1] at hb; simpa [nonvacPts, dotProduct] using hb⟩
  · rintro ⟨h₁, h₂, hb⟩; refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hf0, hf1, hf2] <;>
        simp [nonvacPts, dotProduct] <;> linarith
    · fin_cases j; simp only [TropPoly.zeroConst_slope, add_zero, TropPoly.newtonPolytope_def]
      let w : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then (1 - a 0) / 2 else (1 + a 0) / 2
      refine mem_convexHull_of_exists_fintype w nonvacDividend.slope
        (fun i ↦ by fin_cases i <;> dsimp [w] <;> linarith)
        (by rw [Fin.sum_univ_two]; dsimp [w]; ring) Set.mem_range_self ?_
      ext l; rw [Subsingleton.elim l 0, Fin.sum_univ_two]; simp [w]; ring

/-- Concrete non-vacuity check: a genuine `IsApproxAlgRun` trace whose sample approximation error
strictly decreases from `1` at iteration `1` to `0` at iteration `2`. -/
theorem exists_strictDecrease_approxAlgRun :
    ∃ (p d : TropPoly 1) (hp : 0 < p.numTerms) (hd : 0 < d.numTerms)
      (pts : Fin 3 → Fin 1 → ℝ) (q : ℕ → TropPoly 1) (part : ℕ → Fin 3 → Fin 2)
      (hq₁ : 0 < (q 1).numTerms) (hq₂ : 0 < (q 2).numTerms),
      IsApproxAlgRun p d hp hd pts q part ∧
        approxError p d hp hd pts (q 2) hq₂ < approxError p d hp hd pts (q 1) hq₁ ∧
        approxError p d hp hd pts (q 2) hq₂ = 0 := by
  let q₁ : TropPoly 1 := ⟨2, fun i _ ↦ if i.1 = 0 then (1 / 2 : ℝ) else -1 / 2, fun _ ↦ 0⟩
  let q₂ : TropPoly 1 := ⟨2, fun i _ ↦ if i.1 = 0 then (1 : ℝ) else -1, fun _ ↦ 0⟩
  let p₀ : Fin 3 → Fin 2 := ![0, 1, 0]; let p₁ : Fin 3 → Fin 2 := ![1, 0, 0]
  let qSeq : ℕ → TropPoly 1 := fun | 0 => TropPoly.bot 1 | 1 => q₁ | _ + 2 => q₂
  let partSeq : ℕ → Fin 3 → Fin 2 := fun | 0 => p₀ | _ + 1 => p₁
  have hmax_q₁ : IsMaximizingPartition nonvacPts q₁ p₁ := fun j i' ↦ by
    fin_cases j <;> fin_cases i' <;> simp [q₁, p₁, nonvacPts, dotProduct] <;> norm_num
  have hmax_q₂ : IsMaximizingPartition nonvacPts q₂ p₁ := fun j i' ↦ by
    fin_cases j <;> fin_cases i' <;> simp [q₂, p₁, nonvacPts, dotProduct]
  have hcs (pr : Fin 3 → Fin 2) (i : Fin 2) : clusterSum nonvacPts pr i =
      fun _ ↦ ∑ j : Fin 3, if pr j = i then nonvacPts j 0 else 0 := by
    ext l; rw [Subsingleton.elim l 0, clusterSum_def, clusterSet_def,
      Finset.sum_apply, Finset.sum_filter]
  have hcc : clusterCard p₀ 0 = 2 ∧ clusterCard p₀ 1 = 1 ∧
      clusterCard p₁ 0 = 2 ∧ clusterCard p₁ 1 = 1 := by decide
  have hopt₀ : ∀ i : Fin 2,
      IsOptimalProb3Term nonvacDividend (TropPoly.zeroConst 1) nonvac_hp nonvac_hd nonvacPts
        (clusterSum nonvacPts p₀ i) (clusterCard p₀ i) (q₁.slope i) (q₁.intercept i) := by
    rw [Fin.forall_fin_two]
    refine ⟨⟨(isSampleFeasibleTerm_nonvac_iff _ _).mpr (by simp [q₁]; norm_num),
        fun a' b' hab' ↦ ?_⟩,
      ⟨(isSampleFeasibleTerm_nonvac_iff _ _).mpr (by simp [q₁]; norm_num),
        fun a' b' hab' ↦ ?_⟩⟩ <;>
      rcases (isSampleFeasibleTerm_nonvac_iff _ _).mp hab' with ⟨_, _, hb'⟩
    · rw [hcs, Fin.sum_univ_three, hcc.1]; simp [q₁, p₀, nonvacPts, dotProduct]; linarith
    · rw [hcs, Fin.sum_univ_three, hcc.2.1]; simp [q₁, p₀, nonvacPts, dotProduct]; linarith
  have hopt₁ : ∀ i : Fin 2,
      IsOptimalProb3Term nonvacDividend (TropPoly.zeroConst 1) nonvac_hp nonvac_hd nonvacPts
        (clusterSum nonvacPts p₁ i) (clusterCard p₁ i) (q₂.slope i) (q₂.intercept i) := by
    rw [Fin.forall_fin_two]
    refine ⟨⟨(isSampleFeasibleTerm_nonvac_iff _ _).mpr (by simp [q₂]), fun a' b' hab' ↦ ?_⟩,
      ⟨(isSampleFeasibleTerm_nonvac_iff _ _).mpr (by simp [q₂]), fun a' b' hab' ↦ ?_⟩⟩ <;>
      rcases (isSampleFeasibleTerm_nonvac_iff _ _).mp hab' with ⟨ha₁, ha₂, hb'⟩
    · rw [hcs, Fin.sum_univ_three, hcc.2.2.1]; simp [q₂, p₁, nonvacPts, dotProduct]; linarith
    · rw [hcs, Fin.sum_univ_three, hcc.2.2.2]; simp [q₂, p₁, nonvacPts, dotProduct]; linarith
  have hrun : IsApproxAlgRun nonvacDividend (TropPoly.zeroConst 1) nonvac_hp nonvac_hd
      nonvacPts qSeq partSeq := fun
    | 0 => ⟨rfl, hopt₀, hmax_q₁⟩
    | _ + 1 => ⟨rfl, hopt₁, hmax_q₂⟩
  have hq₁_pos : 0 < (qSeq 1).numTerms := Nat.zero_lt_two
  have hq₂_pos : 0 < (qSeq 2).numTerms := Nat.zero_lt_two
  rcases polyDiffReal_nonvac with ⟨hf0, hf1, hf2⟩
  have herr₁ : approxError nonvacDividend (TropPoly.zeroConst 1) nonvac_hp nonvac_hd nonvacPts
      (qSeq 1) hq₁_pos = 1 := by
    rw [approxError_eq_sum_polyDiffReal_sub_sampleMaxObjective, sampleMaxObjective_def]
    have hev := hmax_q₁.evalReal_eq hq₁_pos
    rw [Fin.sum_univ_three, Fin.sum_univ_three, hf0, hf1, hf2, hev 0, hev 1, hev 2]
    simp [q₁, p₁, nonvacPts, dotProduct]; norm_num
  have herr₂ : approxError nonvacDividend (TropPoly.zeroConst 1) nonvac_hp nonvac_hd nonvacPts
      (qSeq 2) hq₂_pos = 0 := by
    rw [approxError_eq_sum_polyDiffReal_sub_sampleMaxObjective, sampleMaxObjective_def]
    have hev := hmax_q₂.evalReal_eq hq₂_pos
    rw [Fin.sum_univ_three, Fin.sum_univ_three, hf0, hf1, hf2, hev 0, hev 1, hev 2]
    simp [q₂, p₁, nonvacPts, dotProduct]
  exact ⟨nonvacDividend, TropPoly.zeroConst 1, nonvac_hp, nonvac_hd, nonvacPts, qSeq, partSeq,
    hq₁_pos, hq₂_pos, hrun, by linarith, herr₂⟩

end Papers.arxiv_2306_15157
