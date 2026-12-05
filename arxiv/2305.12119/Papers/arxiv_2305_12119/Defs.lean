module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Anari, Moses Charikar, Prasanna
   Ramakrishnan, "Distortion in metric matching with ordinal preferences", arXiv:2305.12119,
   https://arxiv.org/abs/2305.12119, DOI: https://doi.org/10.1145/3580507.3597740. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.StableMatching.Basic
public import CslibFrontier.GameTheory.RandomAssignment.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Preliminaries for Metric Matching with Ordinal Preferences

Core definitions and foundational API for Section 2 (`sec:prelims`, `main.tex:241-269`) of
Nima Anari, Moses Charikar, and Prasanna Ramakrishnan, *Distortion in metric matching with ordinal
preferences* (`arXiv:2305.12119`).

## Main definitions

- `ConsistentMetric`: a pseudometric on agents `Fin n` and items `Fin n` consistent with an
  ordinal preference profile `Cslib.GameTheory.RandomAssignment.Profile n`.
- `matchingCost`, `optCost`, `fracCost`, `partialMatchingCost`: matching cost functionals and
  optimal perfect matching cost.
- `IsPartialMatching`, `IsFractionalMatching`, `DetMechanism`, `RandMechanism`: deterministic,
  fractional/randomized, and partial matching abstractions.
- `cutDist`, `cutMetric`, `cutWeight`, `matchingCutCount`, `partialMatchingCutCount`: cut
  pseudometrics and cut weights across bipartitions of `Fin n ⊕ Fin n`.

## References

- N. Anari, M. Charikar, P. Ramakrishnan, *Distortion in metric matching with ordinal preferences*,
  EC 2023 / `arXiv:2305.12119`, Section 2 (`sec:prelims`).
-/

public section

namespace Papers.arxiv_2305_12119

open Finset Matrix
open Cslib.GameTheory.RandomAssignment (Profile AssignmentRule IsFeasible)
open Cslib.Algorithms.Lean.StableMatching (Matching)

/-- Rank of item `b` in agent `a`'s preference list (`0` is most preferred). -/
abbrev prefRank {n : ℕ} (P : Profile n) (a b : Fin n) : Fin n :=
  (P a).symm b

/-- Agent `a` prefers item `b₁` over item `b₂` in profile `P` (weakly, or strictly when
`b₁ ≠ b₂`). -/
def Prefers {n : ℕ} (P : Profile n) (a b₁ b₂ : Fin n) : Prop :=
  prefRank P a b₁ ≤ prefRank P a b₂

/-- Agent `a` strictly prefers item `b₁` over item `b₂` in profile `P`. -/
def StrictlyPrefers {n : ℕ} (P : Profile n) (a b₁ b₂ : Fin n) : Prop :=
  prefRank P a b₁ < prefRank P a b₂

/-- The top `k` favorite items of agent `a` under preference profile `P`. -/
def topChoices {n : ℕ} (P : Profile n) (a : Fin n) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun b : Fin n ↦ (prefRank P a b).val < k

/-- Distance between an agent `a : Fin n` and an item `b : Fin n` in a pseudometric on
`Fin n ⊕ Fin n`. -/
def abDist {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (a b : Fin n) : ℝ :=
  @dist (Fin n ⊕ Fin n) d.toDist (.inl a) (.inr b)

/-- A pseudometric `d` on `A ∪ B` (`Fin n ⊕ Fin n`) is *consistent* with an ordinal preference
profile `P` if every agent's preference list orders items by nondecreasing distance. -/
def ConsistentMetric {n : ℕ} (P : Profile n)
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) : Prop :=
  ∀ a : Fin n, Monotone fun r : Fin n ↦ abDist d a (P a r)

/-- Total cost of a perfect matching `M : Matching n` in pseudometric `d`. -/
def matchingCost {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (M : Matching n) : ℝ :=
  ∑ a : Fin n, abDist d a (M a)

/-- Optimal perfect matching cost `cost(M_OPT)` in pseudometric `d`. -/
noncomputable def optCost {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n)) : ℝ :=
  (Finset.univ : Finset (Matching n)).inf' ⟨Equiv.refl _, Finset.mem_univ _⟩ (matchingCost d)

/-- Expected cost of a fractional matching `p : Matrix (Fin n) (Fin n) ℝ` in pseudometric `d`. -/
def fracCost {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (p : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, p a b * abDist d a b

/-- A partial matching on `Fin n × Fin n` is a set of pairs with no shared agent or item. -/
def IsPartialMatching {n : ℕ} (M : Finset (Fin n × Fin n)) : Prop :=
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂)

/-- Total cost of a partial matching `M : Finset (Fin n × Fin n)` in pseudometric `d`. -/
def partialMatchingCost {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (M : Finset (Fin n × Fin n)) : ℝ :=
  ∑ e ∈ M, abDist d e.1 e.2

/-- A (possibly non-perfect) fractional matching `p` on `Fin n × Fin n` has nonnegative entries
with every agent and item total weight at most `1`. -/
def IsFractionalMatching {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ a b, 0 ≤ p a b) ∧ (∀ a, ∑ b, p a b ≤ 1) ∧ (∀ b, ∑ a, p a b ≤ 1)

/-- A deterministic perfect matching mechanism maps each preference profile to a matching. -/
abbrev DetMechanism (n : ℕ) : Type := Profile n → Matching n

/-- A randomized (fractional) perfect matching mechanism maps each preference profile to a
matrix in the Birkhoff polytope `doublyStochastic ℝ (Fin n)`. -/
abbrev RandMechanism (n : ℕ) : Type := AssignmentRule n

/-- Cut indicator distance `d_S(x, y) = 1[(x ∈ S) ≠ (y ∈ S)]` on a finite type `α`. -/
noncomputable def cutDist {α : Type*} (S : Finset α) (x y : α) : ℝ :=
  by
    classical
    exact if (x ∈ S) = (y ∈ S) then 0 else 1

/-- The cut pseudometric `d_S` associated with a subset `S : Finset α`. -/
@[instance_reducible]
noncomputable def cutMetric {α : Type*} (S : Finset α) : PseudoMetricSpace α where
  dist := cutDist S
  dist_self x := by
    classical
    simp [cutDist]
  dist_comm x y := by
    classical
    simp only [cutDist]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]
  dist_triangle x y z := by
    classical
    simp only [cutDist]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases hz : z ∈ S <;> simp [hx, hy, hz]

/-- Weight of a fractional matching `p` crossing a cut `(S, Sᶜ)` of `Fin n ⊕ Fin n`. -/
noncomputable def cutWeight {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ)
    (S : Finset (Fin n ⊕ Fin n)) : ℝ :=
  fracCost (cutMetric S) p

/-- Number of edges of a perfect matching `M` crossing a cut `(S, Sᶜ)` of `Fin n ⊕ Fin n`. -/
noncomputable def matchingCutCount {n : ℕ} (M : Matching n)
    (S : Finset (Fin n ⊕ Fin n)) : ℝ :=
  matchingCost (cutMetric S) M

/-- Number of edges of a partial matching `M` crossing a cut `(S, Sᶜ)` of `Fin n ⊕ Fin n`. -/
noncomputable def partialMatchingCutCount {n : ℕ} (M : Finset (Fin n × Fin n))
    (S : Finset (Fin n ⊕ Fin n)) : ℝ :=
  partialMatchingCost (cutMetric S) M

/-- Construct a `PseudoMetricSpace` on `Fin n ⊕ Fin n` by embedding points on the real line `ℝ`. -/
@[instance_reducible]
noncomputable def lineMetric {n : ℕ} (pos : Fin n ⊕ Fin n → ℝ) :
    PseudoMetricSpace (Fin n ⊕ Fin n) :=
  PseudoMetricSpace.induced pos inferInstance

/-! ### Basic API lemmas -/

theorem prefRank_eq {n : ℕ} (P : Profile n) (a b : Fin n) :
    prefRank P a b = (P a).symm b := by
  rfl

theorem prefers_iff {n : ℕ} (P : Profile n) (a b₁ b₂ : Fin n) :
    Prefers P a b₁ b₂ ↔ prefRank P a b₁ ≤ prefRank P a b₂ := by
  rfl

theorem strictlyPrefers_iff {n : ℕ} (P : Profile n) (a b₁ b₂ : Fin n) :
    StrictlyPrefers P a b₁ b₂ ↔ prefRank P a b₁ < prefRank P a b₂ := by
  rfl

theorem abDist_eq {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (a b : Fin n) :
    abDist d a b = @dist (Fin n ⊕ Fin n) d.toDist (.inl a) (.inr b) := by
  rfl

theorem matchingCost_eq {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (M : Matching n) :
    matchingCost d M = ∑ a : Fin n, abDist d a (M a) := by
  rfl

theorem fracCost_eq {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (p : Matrix (Fin n) (Fin n) ℝ) :
    fracCost d p = ∑ a : Fin n, ∑ b : Fin n, p a b * abDist d a b := by
  rfl

theorem partialMatchingCost_eq {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (M : Finset (Fin n × Fin n)) :
    partialMatchingCost d M = ∑ e ∈ M, abDist d e.1 e.2 := by
  rfl

theorem isPartialMatching_iff {n : ℕ} (M : Finset (Fin n × Fin n)) :
    IsPartialMatching M ↔
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
      (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂) := by
  rfl

theorem isFractionalMatching_iff {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ) :
    IsFractionalMatching p ↔
      (∀ a b, 0 ≤ p a b) ∧ (∀ a, ∑ b, p a b ≤ 1) ∧ (∀ b, ∑ a, p a b ≤ 1) := by
  rfl

theorem cutWeight_eq {n : ℕ} (p : Matrix (Fin n) (Fin n) ℝ)
    (S : Finset (Fin n ⊕ Fin n)) :
    cutWeight p S = fracCost (cutMetric S) p := by
  rfl

theorem matchingCutCount_eq {n : ℕ} (M : Matching n) (S : Finset (Fin n ⊕ Fin n)) :
    matchingCutCount M S = matchingCost (cutMetric S) M := by
  rfl

theorem partialMatchingCutCount_eq {n : ℕ} (M : Finset (Fin n × Fin n))
    (S : Finset (Fin n ⊕ Fin n)) :
    partialMatchingCutCount M S = partialMatchingCost (cutMetric S) M := by
  rfl

theorem abDist_nonneg {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (a b : Fin n) :
    0 ≤ abDist d a b :=
  @dist_nonneg _ d (.inl a) (.inr b)

theorem lineMetric_dist {n : ℕ} (pos : Fin n ⊕ Fin n → ℝ) (x y : Fin n ⊕ Fin n) :
    @dist _ (lineMetric pos).toDist x y = |pos x - pos y| := by
  change dist (pos x) (pos y) = |pos x - pos y|
  exact Real.dist_eq (pos x) (pos y)

theorem lineMetric_abDist {n : ℕ} (pos : Fin n ⊕ Fin n → ℝ) (a b : Fin n) :
    abDist (lineMetric pos) a b = |pos (.inl a) - pos (.inr b)| :=
  lineMetric_dist pos (.inl a) (.inr b)

theorem consistentMetric_iff_rank_le {n : ℕ} (P : Profile n)
    (d : PseudoMetricSpace (Fin n ⊕ Fin n)) :
    ConsistentMetric P d ↔
      ∀ a b₁ b₂ : Fin n, prefRank P a b₁ ≤ prefRank P a b₂ → abDist d a b₁ ≤ abDist d a b₂ := by
  constructor
  · intro h a b₁ b₂ hle
    have := h a hle
    simpa [prefRank] using this
  · intro h a r₁ r₂ hle
    exact h a (P a r₁) (P a r₂) (by simpa [prefRank] using hle)

theorem ConsistentMetric.dist_le_of_prefers {n : ℕ} {P : Profile n}
    {d : PseudoMetricSpace (Fin n ⊕ Fin n)} (h : ConsistentMetric P d)
    {a b₁ b₂ : Fin n} (hp : Prefers P a b₁ b₂) :
    abDist d a b₁ ≤ abDist d a b₂ :=
  (consistentMetric_iff_rank_le P d).1 h a b₁ b₂ hp

theorem card_topChoices {n : ℕ} (P : Profile n) (a : Fin n) {k : ℕ} (hk : k ≤ n) :
    (topChoices P a k).card = k := by
  classical
  have hbij : (topChoices P a k).card =
      ((Finset.univ : Finset (Fin n)).filter fun r : Fin n ↦ r.val < k).card := by
    refine Finset.card_bij (fun b _ ↦ prefRank P a b) ?_ ?_ ?_
    · intro b hb
      simp only [topChoices, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact hb
    · intro b₁ _ b₂ _ heq
      exact (P a).symm.injective heq
    · intro r hr
      refine ⟨P a r, ?_, by simp [prefRank]⟩
      simp only [topChoices, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      simpa [prefRank] using hr
  rw [hbij]
  have hcard : ((Finset.univ : Finset (Fin n)).filter fun r : Fin n ↦ r.val < k).card =
      (Finset.range k).card := by
    refine Finset.card_bij (fun r _ ↦ r.val) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_range.2 hr
    · intro r₁ _ r₂ _ heq
      exact Fin.ext heq
    · intro m hm
      have hmk : m < k := Finset.mem_range.1 hm
      refine ⟨⟨m, lt_of_lt_of_le hmk hk⟩, ?_, rfl⟩
      simp [hmk]
  rw [hcard, Finset.card_range]

theorem mem_topChoices_iff {n : ℕ} (P : Profile n) (a b : Fin n) (k : ℕ) :
    b ∈ topChoices P a k ↔ (prefRank P a b).val < k := by
  simp [topChoices]

theorem exists_rank_ge_of_card_le {n : ℕ} (P : Profile n) (a : Fin n)
    {T : Finset (Fin n)} {k : ℕ} (hT : k ≤ T.card) {b : Fin n} (hb : b ∈ topChoices P a k) :
    ∃ b' ∈ T, prefRank P a b ≤ prefRank P a b' := by
  classical
  by_contra h
  push Not at h
  have hsub : T ⊆ (Finset.univ : Finset (Fin n)).filter
      fun b' ↦ (prefRank P a b').val < (prefRank P a b).val := by
    intro b' hb'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h b' hb'
  have hle := Finset.card_le_card hsub
  have hfilt : ((Finset.univ : Finset (Fin n)).filter
      fun b' ↦ (prefRank P a b').val < (prefRank P a b).val).card = (prefRank P a b).val := by
    have := card_topChoices P a (le_of_lt (prefRank P a b).isLt)
    simpa [topChoices] using this
  rw [hfilt] at hle
  have hlt : (prefRank P a b).val < k := (mem_topChoices_iff P a b k).1 hb
  omega

theorem matchingCost_nonneg {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (M : Matching n) :
    0 ≤ matchingCost d M :=
  Finset.sum_nonneg fun a _ ↦ abDist_nonneg d a (M a)

theorem optCost_le {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (M : Matching n) :
    optCost d ≤ matchingCost d M :=
  Finset.inf'_le (matchingCost d) (Finset.mem_univ M)

theorem exists_optMatching {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n)) :
    ∃ M : Matching n, matchingCost d M = optCost d := by
  obtain ⟨M, _, hM⟩ := Finset.exists_mem_eq_inf'
    (s := (Finset.univ : Finset (Matching n)))
    ⟨Equiv.refl _, Finset.mem_univ _⟩ (matchingCost d)
  exact ⟨M, hM.symm⟩

theorem optCost_nonneg {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n)) :
    0 ≤ optCost d := by
  obtain ⟨M, hM⟩ := exists_optMatching d
  rw [← hM]
  exact matchingCost_nonneg d M

theorem le_optCost {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n)) {c : ℝ}
    (hc : ∀ M : Matching n, c ≤ matchingCost d M) :
    c ≤ optCost d := by
  obtain ⟨M, hM⟩ := exists_optMatching d
  rw [← hM]
  exact hc M

theorem fracCost_nonneg {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    {p : Matrix (Fin n) (Fin n) ℝ} (hp : ∀ a b, 0 ≤ p a b) :
    0 ≤ fracCost d p :=
  Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
    mul_nonneg (hp a b) (abDist_nonneg d a b)

theorem partialMatchingCost_nonneg {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    (M : Finset (Fin n × Fin n)) :
    0 ≤ partialMatchingCost d M :=
  Finset.sum_nonneg fun e _ ↦ abDist_nonneg d e.1 e.2

theorem isFractionalMatching_of_mem_doublyStochastic {n : ℕ}
    {p : Matrix (Fin n) (Fin n) ℝ} (hp : p ∈ doublyStochastic ℝ (Fin n)) :
    IsFractionalMatching p := by
  rw [mem_doublyStochastic] at hp
  refine ⟨hp.1, ?_, ?_⟩
  · intro a
    have h := congr_fun hp.2.1 a
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] at h
    exact le_of_eq h
  · intro b
    have h := congr_fun hp.2.2 b
    simp only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul] at h
    exact le_of_eq h

theorem fracCost_permMatrix {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n)) (M : Matching n) :
    fracCost d (Equiv.Perm.permMatrix ℝ M) = matchingCost d M := by
  unfold fracCost matchingCost
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (M a)]
  · simp [Equiv.Perm.permMatrix]
  · intro b _ hne
    simp [Equiv.Perm.permMatrix, hne.symm]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Every doubly stochastic matrix `p` is a convex combination of perfect matchings whose expected
cost equals `fracCost d p` (via Birkhoff–von Neumann). -/
theorem exists_convex_comb_matchingCost_eq_fracCost {n : ℕ}
    {p : Matrix (Fin n) (Fin n) ℝ} (hp : p ∈ doublyStochastic ℝ (Fin n)) :
    ∃ w : Matching n → ℝ, (∀ M, 0 ≤ w M) ∧ (∑ M, w M = 1) ∧
      ∀ d : PseudoMetricSpace (Fin n ⊕ Fin n),
        ∑ M, w M * matchingCost d M = fracCost d p := by
  obtain ⟨w, hw0, hw1, hwp⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hp
  refine ⟨w, hw0, hw1, fun d ↦ ?_⟩
  rw [← hwp]
  simp only [fracCost, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    ∑ M : Matching n, w M * matchingCost d M
        = ∑ M : Matching n, w M * fracCost d (Equiv.Perm.permMatrix ℝ M) := by
          simp_rw [fracCost_permMatrix]
    _ = ∑ M : Matching n, ∑ a : Fin n, ∑ b : Fin n,
          w M * (Equiv.Perm.permMatrix ℝ M a b * abDist d a b) := by
          refine Finset.sum_congr rfl fun M _ ↦ ?_
          simp only [fracCost, Finset.mul_sum]
    _ = ∑ a : Fin n, ∑ b : Fin n,
          (∑ M : Matching n, w M * Equiv.Perm.permMatrix ℝ M a b) * abDist d a b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun M _ ↦ by ring

theorem optCost_le_fracCost {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    {p : Matrix (Fin n) (Fin n) ℝ} (hp : p ∈ doublyStochastic ℝ (Fin n)) :
    optCost d ≤ fracCost d p := by
  obtain ⟨w, hw0, hw1, hcost⟩ := exists_convex_comb_matchingCost_eq_fracCost hp
  rw [← hcost d]
  calc
    optCost d = (∑ M : Matching n, w M) * optCost d := by rw [hw1, one_mul]
    _ = ∑ M : Matching n, w M * optCost d := Finset.sum_mul _ _ _
    _ ≤ ∑ M : Matching n, w M * matchingCost d M :=
      Finset.sum_le_sum fun M _ ↦ mul_le_mul_of_nonneg_left (optCost_le d M) (hw0 M)

theorem cutMetric_dist {α : Type*} (S : Finset α) (x y : α) :
    @dist α (cutMetric S).toDist x y = cutDist S x y := by
  rfl

theorem cutMetric_abDist {n : ℕ} (S : Finset (Fin n ⊕ Fin n)) (a b : Fin n) :
    abDist (cutMetric S) a b = cutDist S (.inl a) (.inr b) := by
  rfl

theorem cutDist_nonneg {α : Type*} (S : Finset α) (x y : α) :
    0 ≤ cutDist S x y := by
  classical
  unfold cutDist
  split_ifs <;> norm_num

theorem cutDist_le_one {α : Type*} (S : Finset α) (x y : α) :
    cutDist S x y ≤ 1 := by
  classical
  unfold cutDist
  split_ifs <;> norm_num

theorem cutDist_comm {α : Type*} (S : Finset α) (x y : α) :
    cutDist S x y = cutDist S y x :=
  (cutMetric S).dist_comm x y

theorem cutDist_self {α : Type*} (S : Finset α) (x : α) :
    cutDist S x x = 0 :=
  (cutMetric S).dist_self x

theorem cutDist_eq_one_iff {α : Type*} (S : Finset α) (x y : α) :
    cutDist S x y = 1 ↔ (x ∈ S) ≠ (y ∈ S) := by
  classical
  unfold cutDist
  by_cases h : (x ∈ S) = (y ∈ S) <;> simp [h]

theorem cutDist_eq_zero_iff {α : Type*} (S : Finset α) (x y : α) :
    cutDist S x y = 0 ↔ (x ∈ S) = (y ∈ S) := by
  classical
  unfold cutDist
  by_cases h : (x ∈ S) = (y ∈ S) <;> simp [h]

theorem cutWeight_nonneg {n : ℕ} {p : Matrix (Fin n) (Fin n) ℝ} (hp : ∀ a b, 0 ≤ p a b)
    (S : Finset (Fin n ⊕ Fin n)) :
    0 ≤ cutWeight p S :=
  fracCost_nonneg (cutMetric S) hp

theorem partialMatchingCutCount_nonneg {n : ℕ} (M : Finset (Fin n × Fin n))
    (S : Finset (Fin n ⊕ Fin n)) :
    0 ≤ partialMatchingCutCount M S :=
  partialMatchingCost_nonneg (cutMetric S) M

theorem isPartialMatching_toEdgeSet {n : ℕ} (M : Matching n) :
    IsPartialMatching (Finset.univ.image fun a : Fin n ↦ (a, M a)) := by
  constructor
  · intro e₁ h₁ e₂ h₂ hfst
    rcases Finset.mem_image.1 h₁ with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.1 h₂ with ⟨a₂, _, rfl⟩
    simp only at hfst
    subst hfst
    rfl
  · intro e₁ h₁ e₂ h₂ hsnd
    rcases Finset.mem_image.1 h₁ with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.1 h₂ with ⟨a₂, _, rfl⟩
    simp only at hsnd
    have ha : a₁ = a₂ := M.injective hsnd
    subst ha
    rfl

/-- Intended-domain non-vacuity witness: a 2-agent, 2-item metric instance on the real line with
strictly positive optimal matching cost `1`, consistent with the identity preference profile. -/
theorem exists_nontrivial_consistent_instance :
    ∃ (P : Profile 2) (d : PseudoMetricSpace (Fin 2 ⊕ Fin 2)),
      ConsistentMetric P d ∧ optCost d = 1 := by
  let pos : Fin 2 ⊕ Fin 2 → ℝ
    | .inl ⟨0, _⟩ => 0
    | .inl ⟨1, _⟩ => 1
    | .inr ⟨0, _⟩ => 0
    | .inr ⟨1, _⟩ => 2
  refine ⟨fun _ ↦ Equiv.refl _, lineMetric pos, ?_, ?_⟩
  · intro a r₁ r₂ hle
    fin_cases a <;> fin_cases r₁ <;> fin_cases r₂ <;>
      first
      | exact absurd hle (by decide)
      | (simp only [abDist, lineMetric_dist, Equiv.refl_apply, pos]; norm_num)
  · refine le_antisymm ?_ ?_
    · refine le_trans (optCost_le (lineMetric pos) (Equiv.refl _)) ?_
      simp [matchingCost, abDist, lineMetric_dist, Fin.sum_univ_two, pos]
      norm_num
    · refine le_optCost (lineMetric pos) fun M ↦ ?_
      have h0 : M 0 = 0 ∨ M 0 = 1 := by omega
      rcases h0 with h0 | h0
      · have h1 : M 1 = 1 := by
          have := M.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
          omega
        simp [matchingCost, abDist, lineMetric_dist, Fin.sum_univ_two, h0, h1, pos]
        norm_num
      · have h1 : M 1 = 0 := by
          have := M.injective.ne (show (1 : Fin 2) ≠ 0 by decide)
          omega
        simp [matchingCost, abDist, lineMetric_dist, Fin.sum_univ_two, h0, h1, pos]

end Papers.arxiv_2305_12119

end
