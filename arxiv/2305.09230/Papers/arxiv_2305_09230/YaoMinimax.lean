module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Lower Bounds for
   Non-Adaptive Shortest Path Relaxation", arXiv:2305.09230, https://arxiv.org/abs/2305.09230.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Minimax
public import Papers.arxiv_2305_09230.TightEdges

import CslibFrontier.Probability.Minimax.Value
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Section 3 Framework: Reduced Cost Conversion and Yao's Principle

This module formalizes Definition 1, Lemma 1, Corollary 1 (`cor:red`), Lemma 2 (`lem:yao`), and
Corollary 2 (`cor:yao`) of Section 3 (`main.tex:104-149`) of David Eppstein's
*Lower Bounds for Non-Adaptive Shortest Path Relaxation* (`arXiv:2305.09230`):

* `WeightDist`, `RandRelaxAlg`, `ValidRandRelaxAlg`, `expectedReducedCost` (`r_G`),
  `distExpectedReducedCost` (`ρ_G`), and `relaxErrorProb` (Definition 1).
* `reduced_cost_conversion_quant` / `reduced_cost_conversion` (Lemma 1) and
  `reduced_cost_lower_bound_transfer` (Corollary `cor:red`).
* `yao_minimax_principle` and `yao_minimax_attained` (Lemma `lem:yao`), proved by reducing the
  infinite strategy and real-weight spaces losslessly to finite tight-edge classes and compressed
  sequences, then applying von Neumann's minimax theorem `Cslib.Probability.exists_isMinimaxValue`.
* `yao_lower_bound` (Corollary `cor:yao`).
-/

public section

namespace Papers.arxiv_2305_09230

open scoped ENNReal
open Cslib.Probability

/-! ### Definition 1: Distributions, Expected Reduced Cost, and Error Probability -/

/-- The family `𝒟_G` of probability distributions on valid real edge weightings `W_G`
(Definition 1, `main.tex:125-127`). -/
abbrev WeightDist {V : Type*} (G : Digraph V) (s : V) : Type _ :=
  PMF (ValidWeight G s)

/-- A randomized non-adaptive relaxation algorithm on `G`: a probability distribution over
relaxation sequences. -/
abbrev RandRelaxAlg {V : Type*} (G : Digraph V) : Type _ :=
  PMF (List (DirEdge G))

/-- A randomized non-adaptive relaxation algorithm guaranteed to compute exact shortest-path
distances on every valid weighting (a distribution on `Σ_G`). -/
abbrev ValidRandRelaxAlg {V : Type*} [Finite V] [DecidableEq V] (G : Digraph V) (s : V) : Type _ :=
  PMF (ValidRelaxSeq G s)

/-- Expected reduced cost `r_G(𝒜, w)` of a guaranteed-correct randomized algorithm `𝒜` on a valid
edge weighting `w` (Definition 1, `main.tex:126-127`). -/
noncomputable def expectedReducedCost {V : Type*} [Finite V] [DecidableEq V] (G : Digraph V)
    (s : V) (𝒜 : ValidRandRelaxAlg G s) (w : ValidWeight G s) : ℝ≥0∞ :=
  ∑' σ : ValidRelaxSeq G s, 𝒜 σ * (reducedCost G s σ.1 w.1 : ℝ≥0∞)

/-- Expected reduced cost `ρ_G(σ, D)` of a deterministic relaxation sequence `σ ∈ Σ_G` against a
weight distribution `D ∈ 𝒟_G` (Definition 1, `main.tex:127`). -/
noncomputable def distExpectedReducedCost {V : Type*} [Finite V] [DecidableEq V] (G : Digraph V)
    (s : V) (σ : ValidRelaxSeq G s) (D : WeightDist G s) : ℝ≥0∞ :=
  ∑' w : ValidWeight G s, D w * (reducedCost G s σ.1 w.1 : ℝ≥0∞)

/-- The failure probability of a randomized relaxation algorithm `𝒜` on a valid weighting `w`,
using `Cslib.Probability.PMF.errorProb`. -/
noncomputable def relaxErrorProb {V : Type*} [Finite V] [DecidableEq V] (G : Digraph V) (s : V)
    (𝒜 : RandRelaxAlg G) (w : ValidWeight G s) : ℝ :=
  Cslib.Probability.PMF.errorProb (fun σ (w : ValidWeight G s) ↦ IsCorrect G s w.1 σ) 𝒜 w

/-- `relaxErrorProb` is always nonnegative. -/
theorem relaxErrorProb_nonneg {V : Type*} [Finite V] [DecidableEq V] (G : Digraph V) (s : V)
    (𝒜 : RandRelaxAlg G) (w : ValidWeight G s) : 0 ≤ relaxErrorProb G s 𝒜 w :=
  Cslib.Probability.PMF.errorProb_nonneg

/-- `relaxErrorProb` equals `Cslib.Probability.PMF.errorProb` for the correctness predicate. -/
theorem relaxErrorProb_eq {V : Type*} [Finite V] [DecidableEq V] (G : Digraph V) (s : V)
    (𝒜 : RandRelaxAlg G) (w : ValidWeight G s) :
    relaxErrorProb G s 𝒜 w =
      Cslib.Probability.PMF.errorProb (fun σ (w : ValidWeight G s) ↦ IsCorrect G s w.1 σ) 𝒜 w := by
  rfl

/-- A deterministic sequence correct on `w` has `relaxErrorProb = 0` on `w`. -/
theorem relaxErrorProb_pure_of_isCorrect {V : Type*} [Finite V] [DecidableEq V] (G : Digraph V)
    (s : V) (σ : List (DirEdge G)) (w : ValidWeight G s) (hcorr : IsCorrect G s w.1 σ) :
    relaxErrorProb G s (PMF.pure σ) w = 0 := by
  classical
  unfold relaxErrorProb Cslib.Probability.PMF.errorProb
  have h0 : (PMF.pure σ).toOuterMeasure { τ | ¬ IsCorrect G s w.1 τ } = 0 := by
    rw [PMF.toOuterMeasure_apply, tsum_eq_single σ (fun τ hτ ↦ by simp [hτ])]
    simp [Set.indicator, hcorr]
  rw [h0]
  simp

/-- Expected reduced cost `ρ_G(σ, D)` is at most the length of `σ`. -/
theorem distExpectedReducedCost_le_length {V : Type*} [Finite V] [DecidableEq V] (G : Digraph V)
    (s : V) (σ : ValidRelaxSeq G s) (D : WeightDist G s) :
    distExpectedReducedCost G s σ D ≤ (σ.1.length : ℝ≥0∞) := by
  unfold distExpectedReducedCost
  calc ∑' w, D w * (reducedCost G s σ.1 w.1 : ℝ≥0∞)
      ≤ ∑' w, D w * (σ.1.length : ℝ≥0∞) :=
        tsum_le_tsum fun w ↦ mul_le_mul_of_nonneg_left
          (Nat.cast_le.2 (reducedCost_le_length G s σ.1 w.1)) zero_le
    _ = (σ.1.length : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, D.tsum_coe, one_mul]

/-- Expected reduced cost on a point-mass weight distribution equals the reduced cost. -/
theorem distExpectedReducedCost_pure {V : Type*} [Finite V] [DecidableEq V] (G : Digraph V)
    (s : V) (σ : ValidRelaxSeq G s) (w : ValidWeight G s) :
    distExpectedReducedCost G s σ (PMF.pure w) = (reducedCost G s σ.1 w.1 : ℝ≥0∞) := by
  unfold distExpectedReducedCost
  rw [tsum_eq_single w (fun w' hw' ↦ by simp [hw'])]
  simp

/-! ### Helper Lemmas on `PMF` Expectations -/

/-- Change of variables for expectations along `PMF.map` in `ℝ≥0∞`. -/
theorem pmf_tsum_map_mul {α β : Type*} (μ : PMF α) (f : α → β) (g : β → ℝ≥0∞) :
    ∑' b, (μ.map f) b * g b = ∑' a, μ a * g (f a) := by
  classical
  have h1 : ∀ b, (μ.map f) b * g b = ∑' a, (if b = f a then μ a else 0) * g b := by
    intro b
    rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun a ↦ ?_
  have h2 : ∀ b, (if b = f a then μ a else 0) * g b = if b = f a then μ a * g (f a) else 0 := by
    intro b
    split_ifs with h
    · rw [h]
    · simp
  simp_rw [h2]
  simp [tsum_ite_eq]

/-- Change of variables for `distExpectedReducedCost` along a `PMF.map` distribution. -/
theorem distExpectedReducedCost_map {V α : Type*} [Finite V] [DecidableEq V] (G : Digraph V)
    (s : V) (σ : ValidRelaxSeq G s) (μ : PMF α) (f : α → ValidWeight G s) :
    distExpectedReducedCost G s σ (μ.map f) =
      ∑' a : α, μ a * (reducedCost G s σ.1 (f a).1 : ℝ≥0∞) := by
  unfold distExpectedReducedCost
  exact pmf_tsum_map_mul μ f _

/-- Express the outer measure of an event as a `tsum` over a `PMF`. -/
private theorem pmf_toOuterMeasure_eq_tsum {α : Type*} (μ : PMF α) (P : α → Prop)
    [DecidablePred P] :
    μ.toOuterMeasure { a | P a } = ∑' a, if P a then μ a else 0 := by
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases h : P a <;> simp [Set.indicator, h]

/-! ### Lemma 1 and Corollary 1 (`cor:red`): Reduced Cost Conversion -/

/-- **Lemma 1 (quantitative form)** (`main.tex:110-112`):
given a randomized non-adaptive relaxation algorithm `𝒜` taking at most `steps` steps and erring
with probability at most `ε` on every valid weighting `w`, appending `bellmanFordSeq G` produces
a guaranteed-correct randomized algorithm `ℬ` whose expected reduced cost on every `w` is at most
`steps + ε * ((|V| - 1) * |E|)`. -/
theorem reduced_cost_conversion_quant {V : Type*} [Finite V] [DecidableEq V] (G : Digraph V)
    (s : V) (𝒜 : RandRelaxAlg G) (steps : ℕ) (ε : ℝ)
    (hlen : ∀ σ ∈ 𝒜.support, σ.length ≤ steps)
    (herr : ∀ w : ValidWeight G s, relaxErrorProb G s 𝒜 w ≤ ε) :
    ∃ ℬ : ValidRandRelaxAlg G s, ∀ w : ValidWeight G s,
      expectedReducedCost G s ℬ w ≤
        (steps : ℝ≥0∞) + ENNReal.ofReal ε * (((Nat.card V - 1) * edgeCount G : ℕ) : ℝ≥0∞) := by
  classical
  let f : List (DirEdge G) → ValidRelaxSeq G s :=
    fun σ ↦ ⟨σ ++ bellmanFordSeq G, append_bellmanFordSeq_isCorrectOnAll G s σ⟩
  refine ⟨𝒜.map f, fun w ↦ ?_⟩
  unfold expectedReducedCost
  rw [pmf_tsum_map_mul]
  let B : ℕ := (Nat.card V - 1) * edgeCount G
  have hpoint : ∀ σ : List (DirEdge G),
      𝒜 σ * (reducedCost G s (f σ).1 w.1 : ℝ≥0∞) ≤
        𝒜 σ * (steps : ℝ≥0∞) + (if ¬ IsCorrect G s w.1 σ then 𝒜 σ else 0) * (B : ℝ≥0∞) := by
    intro σ
    by_cases hsupp : σ ∈ 𝒜.support
    · have hσ : σ.length ≤ steps := hlen σ hsupp
      by_cases hcorr : IsCorrect G s w.1 σ
      · simp only [hcorr, not_true_eq_false, ↓reduceIte, zero_mul, add_zero]
        have hrc : reducedCost G s (f σ).1 w.1 ≤ steps :=
          (reducedCost_append_le_left hcorr).trans hσ
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 hrc) zero_le
      · simp only [hcorr, not_false_eq_true, ↓reduceIte]
        have hrc : reducedCost G s (f σ).1 w.1 ≤ steps + B := by
          have h1 := reducedCost_le_length G s (f σ).1 w.1
          have h2 : (f σ).1.length = σ.length + B := by
            simp [f, B, length_bellmanFordSeq]
          omega
        calc 𝒜 σ * (reducedCost G s (f σ).1 w.1 : ℝ≥0∞)
            ≤ 𝒜 σ * ((steps + B : ℕ) : ℝ≥0∞) :=
              mul_le_mul_of_nonneg_left (Nat.cast_le.2 hrc) zero_le
          _ = 𝒜 σ * (steps : ℝ≥0∞) + 𝒜 σ * (B : ℝ≥0∞) := by
              rw [Nat.cast_add, mul_add]
    · have h0 : 𝒜 σ = 0 := (PMF.apply_eq_zero_iff 𝒜 σ).2 hsupp
      simp [h0]
  have hsum : (∑' σ : List (DirEdge G), 𝒜 σ * (reducedCost G s (f σ).1 w.1 : ℝ≥0∞)) ≤
      ∑' σ : List (DirEdge G),
        (𝒜 σ * (steps : ℝ≥0∞) + (if ¬ IsCorrect G s w.1 σ then 𝒜 σ else 0) * (B : ℝ≥0∞)) :=
    tsum_le_tsum hpoint
  rw [tsum_add, ENNReal.tsum_mul_right, 𝒜.tsum_coe, one_mul,
    ENNReal.tsum_mul_right] at hsum
  have hmeas : (∑' σ : List (DirEdge G), if ¬ IsCorrect G s w.1 σ then 𝒜 σ else 0) ≤
      ENNReal.ofReal ε := by
    rw [← pmf_toOuterMeasure_eq_tsum 𝒜 (fun σ ↦ ¬ IsCorrect G s w.1 σ)]
    have hε : 0 ≤ ε := Cslib.Probability.PMF.errorProb_nonneg.trans (herr w)
    have hle := herr w
    have hne_top : 𝒜.toOuterMeasure { σ | ¬ IsCorrect G s w.1 σ } ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      rw [← 𝒜.tsum_coe, PMF.toOuterMeasure_apply]
      exact tsum_le_tsum fun σ ↦ Set.indicator_le_self _ _ σ
    unfold relaxErrorProb Cslib.Probability.PMF.errorProb at hle
    rwa [← ENNReal.ofReal_le_ofReal_iff hε, ENNReal.ofReal_toReal hne_top] at hle
  exact hsum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hmeas zero_le))

/-- **Corollary 1 (`cor:red`, quantitative form)** (`main.tex:118-121`):
any lower bound `L` on the worst-case expected reduced cost of guaranteed-correct randomized
algorithms transfers to a lower bound `L - ε * ((|V| - 1) * |E|)` on the step count of any
randomized algorithm erring with probability at most `ε`. -/
theorem reduced_cost_lower_bound_transfer {V : Type*} [Finite V] [DecidableEq V] (G : Digraph V)
    (s : V) (𝒜 : RandRelaxAlg G) (steps : ℕ) (ε L : ℝ)
    (hlen : ∀ σ ∈ 𝒜.support, σ.length ≤ steps)
    (herr : ∀ w : ValidWeight G s, relaxErrorProb G s 𝒜 w ≤ ε)
    (hL : ∀ ℬ : ValidRandRelaxAlg G s, ∃ w : ValidWeight G s,
      ENNReal.ofReal L ≤ expectedReducedCost G s ℬ w) :
    L ≤ (steps : ℝ) + ε * (((Nat.card V - 1) * edgeCount G : ℕ) : ℝ) := by
  obtain ⟨ℬ, hℬ⟩ := reduced_cost_conversion_quant G s 𝒜 steps ε hlen herr
  obtain ⟨w, hw⟩ := hL ℬ
  have hle : ENNReal.ofReal L ≤
      (steps : ℝ≥0∞) + ENNReal.ofReal ε * (((Nat.card V - 1) * edgeCount G : ℕ) : ℝ≥0∞) :=
    hw.trans (hℬ w)
  have hε : 0 ≤ ε := Cslib.Probability.PMF.errorProb_nonneg.trans (herr w)
  have hrhs : (steps : ℝ≥0∞) + ENNReal.ofReal ε * (((Nat.card V - 1) * edgeCount G : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal ((steps : ℝ) + ε * (((Nat.card V - 1) * edgeCount G : ℕ) : ℝ)) := by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (mul_nonneg hε (Nat.cast_nonneg _)),
      ENNReal.ofReal_natCast, ENNReal.ofReal_mul hε, ENNReal.ofReal_natCast]
  rw [hrhs] at hle
  have hrhs_nn : 0 ≤ (steps : ℝ) + ε * (((Nat.card V - 1) * edgeCount G : ℕ) : ℝ) :=
    add_nonneg (Nat.cast_nonneg _) (mul_nonneg hε (Nat.cast_nonneg _))
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).1 hle

/-- **Lemma 1 (family form)** (`main.tex:110-112`):
for a family of graphs `G k`, if randomized algorithms `𝒜 k` take at most `steps k` steps and
err with probability at most `ε k`, then there exist guaranteed-correct randomized algorithms
`ℬ k` whose expected reduced cost on every weighting is at most
`steps k + ε k * ((n_k - 1) * m_k)`. -/
theorem reduced_cost_conversion {ι : Type*} (V : ι → Type*) [∀ k, Finite (V k)]
    [∀ k, DecidableEq (V k)] (G : ∀ k, Digraph (V k)) (src : ∀ k, V k)
    (𝒜 : ∀ k, RandRelaxAlg (G k)) (steps : ι → ℕ) (ε : ι → ℝ)
    (hlen : ∀ k, ∀ σ ∈ (𝒜 k).support, σ.length ≤ steps k)
    (herr : ∀ k, ∀ w : ValidWeight (G k) (src k), relaxErrorProb (G k) (src k) (𝒜 k) w ≤ ε k) :
    ∃ ℬ : ∀ k, ValidRandRelaxAlg (G k) (src k),
      ∀ k, ∀ w : ValidWeight (G k) (src k),
        expectedReducedCost (G k) (src k) (ℬ k) w ≤
          (steps k : ℝ≥0∞) +
            ENNReal.ofReal (ε k) * (((Nat.card (V k) - 1) * edgeCount (G k) : ℕ) : ℝ≥0∞) := by
  choose ℬ hℬ using fun k ↦
    reduced_cost_conversion_quant (G k) (src k) (𝒜 k) (steps k) (ε k) (hlen k) (herr k)
  exact ⟨ℬ, hℬ⟩

/-! ### Finite Reduction for Yao's Minimax Principle -/

section FiniteReduction

variable {V : Type*} [Finite V]

/-- Finite type of realizable tight-edge subsets of `(G, s)`. -/
private abbrev TightClass (G : Digraph V) (s : V) : Type _ :=
  { T : Set (DirEdge G) // ∃ w : ValidWeight G s, tightEdges G s w = T }

private noncomputable def toTightClass (G : Digraph V) (s : V) (w : ValidWeight G s) :
    TightClass G s :=
  ⟨tightEdges G s w, ⟨w, rfl⟩⟩

private noncomputable def repWeight (G : Digraph V) (s : V) (c : TightClass G s) :
    ValidWeight G s :=
  c.2.choose

private theorem tightEdges_repWeight (G : Digraph V) (s : V) (c : TightClass G s) :
    tightEdges G s (repWeight G s c) = c.1 :=
  c.2.choose_spec

private theorem reducedCost_repWeight_toTightClass [DecidableEq V] (G : Digraph V) (s : V)
    (σ : List (DirEdge G)) (w : ValidWeight G s) :
    reducedCost G s σ (repWeight G s (toTightClass G s w)).1 = reducedCost G s σ w.1 :=
  reducedCost_eq_of_tightEdges_eq (tightEdges_repWeight G s (toTightClass G s w)) σ

private instance instFiniteTightClass (G : Digraph V) (s : V) : Finite (TightClass G s) := by
  have : Finite (Set (DirEdge G)) := inferInstance
  exact Subtype.finite

private instance instNonemptyTightClass (G : Digraph V) (s : V) : Nonempty (TightClass G s) :=
  ⟨toTightClass G s ⟨fun _ ↦ 0, noNegCycle_of_nonneg fun _ ↦ le_rfl⟩⟩

/-- Remove every relaxation step that does not advance the correct-vertex set for any realizable
tight-edge class. -/
private noncomputable def compressAux (G : Digraph V) (s : V)
    (st : TightClass G s → Set V) : List (DirEdge G) → List (DirEdge G)
  | [] => []
  | e :: rest => by
    classical
    exact if ∀ c : TightClass G s, tightAdvance c.1 (st c) e = st c then
      compressAux G s st rest
    else
      e :: compressAux G s (fun c ↦ tightAdvance c.1 (st c) e) rest

/-- Compressing `σ` preserves the final reached correct-vertex set for every tight-edge class. -/
private theorem tightReach_compressAux (G : Digraph V) (s : V) :
    ∀ (σ : List (DirEdge G)) (st : TightClass G s → Set V) (c : TightClass G s),
      tightReach c.1 (st c) (compressAux G s st σ) = tightReach c.1 (st c) σ
  | [], _, _ => rfl
  | e :: rest, st, c => by
    classical
    unfold compressAux
    split_ifs with h
    · rw [tightReach_cons, h c, tightReach_compressAux G s rest st c]
    · rw [tightReach_cons, tightReach_cons]
      exact tightReach_compressAux G s rest (fun c' ↦ tightAdvance c'.1 (st c') e) c

/-- Compressing `σ` never increases the prefix length needed to reach `Set.univ` for any class. -/
private theorem exists_take_compressAux_eq_univ (G : Digraph V) (s : V) :
    ∀ (σ : List (DirEdge G)) (st : TightClass G s → Set V) (c : TightClass G s) (k : ℕ),
      tightReach c.1 (st c) (σ.take k) = Set.univ →
      ∃ k' ≤ k, k' ≤ (compressAux G s st σ).length ∧
        tightReach c.1 (st c) ((compressAux G s st σ).take k') = Set.univ
  | [], st, c, k, h => ⟨0, Nat.zero_le k, Nat.zero_le _, by simpa using h⟩
  | e :: rest, st, c, k, h => by
    classical
    cases k with
    | zero =>
      exact ⟨0, le_rfl, Nat.zero_le _, by simpa using h⟩
    | succ j =>
      unfold compressAux
      split_ifs with hstay
      · simp only [List.take_succ_cons, tightReach_cons, hstay c] at h
        obtain ⟨k', hk'j, hk'len, hreach⟩ :=
          exists_take_compressAux_eq_univ G s rest st c j h
        exact ⟨k', by omega, hk'len, hreach⟩
      · simp only [List.take_succ_cons, tightReach_cons] at h
        obtain ⟨k', hk'j, hk'len, hreach⟩ :=
          exists_take_compressAux_eq_univ G s rest (fun c' ↦ tightAdvance c'.1 (st c') e) c j h
        exact ⟨k' + 1, by omega, by simpa using Nat.succ_le_succ hk'len, by
          simpa [List.take_succ_cons, tightReach_cons] using hreach⟩

/-- Potential function: total number of vertices not yet correct across all tight-edge classes. -/
private noncomputable def missingCount (G : Digraph V) (s : V)
    (st : TightClass G s → Set V) : ℕ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (TightClass G s) := Fintype.ofFinite (TightClass G s)
  exact ∑ c : TightClass G s, (Finset.univ.filter fun v : V ↦ v ∉ st c).card

/-- Every kept step strictly decreases `missingCount`, bounding `(compressAux G s st σ).length`. -/
private theorem length_compressAux_le (G : Digraph V) (s : V) :
    ∀ (σ : List (DirEdge G)) (st : TightClass G s → Set V),
      (compressAux G s st σ).length ≤ missingCount G s st
  | [], _ => Nat.zero_le _
  | e :: rest, st => by
    classical
    let _ : Fintype V := Fintype.ofFinite V
    let _ : Fintype (TightClass G s) := Fintype.ofFinite (TightClass G s)
    unfold compressAux
    split_ifs with hstay
    · exact length_compressAux_le G s rest st
    · push Not at hstay
      obtain ⟨c₀, hc₀⟩ := hstay
      let st' : TightClass G s → Set V := fun c ↦ tightAdvance c.1 (st c) e
      have hsub_le : ∀ c : TightClass G s,
          (Finset.univ.filter fun v : V ↦ v ∉ st' c).card ≤
          (Finset.univ.filter fun v : V ↦ v ∉ st c).card := by
        intro c
        refine Finset.card_le_card fun v hv ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact fun hmem ↦ hv (subset_tightAdvance c.1 (st c) e hmem)
      have hstrict : (Finset.univ.filter fun v : V ↦ v ∉ st' c₀).card <
          (Finset.univ.filter fun v : V ↦ v ∉ st c₀).card := by
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun v hv ↦ ?_, fun heq ↦ hc₀ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          exact fun hmem ↦ hv (subset_tightAdvance c₀.1 (st c₀) e hmem)
        · ext v
          have hv := Finset.ext_iff.1 heq v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact not_iff_not.1 hv
      have hpot_lt : missingCount G s st' < missingCount G s st := by
        unfold missingCount
        exact Finset.sum_lt_sum (fun c _ ↦ hsub_le c) ⟨c₀, Finset.mem_univ c₀, hstrict⟩
      have hih := length_compressAux_le G s rest st'
      change (e :: compressAux G s st' rest).length ≤ missingCount G s st
      simp only [List.length_cons]
      omega

/-- The uniform length upper bound for compressed relaxation sequences. -/
private noncomputable def compressBound (G : Digraph V) (s : V) : ℕ :=
  Nat.card (TightClass G s) * Nat.card V

private theorem missingCount_le_compressBound (G : Digraph V) (s : V)
    (st : TightClass G s → Set V) :
    missingCount G s st ≤ compressBound G s := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (TightClass G s) := Fintype.ofFinite (TightClass G s)
  unfold missingCount compressBound
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  calc ∑ c : TightClass G s, (Finset.univ.filter fun v : V ↦ v ∉ st c).card
      ≤ ∑ _c : TightClass G s, Fintype.card V := by
        refine Finset.sum_le_sum fun c _ ↦ ?_
        exact (Finset.card_filter_le _ _).trans (by simp)
    _ = Fintype.card (TightClass G s) * Fintype.card V := by simp

/-- Compress any valid relaxation sequence to a bounded-length valid relaxation sequence with
pointwise no-larger reduced cost on every weighting. -/
private noncomputable def compressSeq [DecidableEq V] (G : Digraph V) (s : V)
    (σ : ValidRelaxSeq G s) :
    { τ : ValidRelaxSeq G s // τ.1.length ≤ compressBound G s } := by
  let raw := compressAux G s (fun _ ↦ initCorrectSet G s) σ.1
  have hcorr : IsCorrectOnAll G s raw := by
    rw [isCorrectOnAll_iff]
    intro w
    rw [isCorrect_iff_tightReach]
    have h1 := tightReach_compressAux G s σ.1 (fun _ ↦ initCorrectSet G s) (toTightClass G s w)
    have h2 : tightReach (tightEdges G s w) (initCorrectSet G s) σ.1 = Set.univ :=
      (isCorrect_iff_tightReach G s w σ.1).1 ((isCorrectOnAll_iff.1 σ.2) w)
    simpa [raw, toTightClass] using h1.trans h2
  have hlen : raw.length ≤ compressBound G s :=
    (length_compressAux_le G s σ.1 _).trans (missingCount_le_compressBound G s _)
  exact ⟨⟨raw, hcorr⟩, hlen⟩

private theorem reducedCost_compressSeq_le [DecidableEq V] (G : Digraph V) (s : V)
    (σ : ValidRelaxSeq G s) (w : ValidWeight G s) :
    reducedCost G s (compressSeq G s σ).1.1 w.1 ≤ reducedCost G s σ.1 w.1 := by
  have htake : IsCorrect G s w.1 (σ.1.take (reducedCost G s σ.1 w.1)) :=
    isCorrect_take_reducedCost ((isCorrectOnAll_iff.1 σ.2) w)
  rw [isCorrect_iff_tightReach] at htake
  obtain ⟨k', hk'le, hk'len, hreach⟩ :=
    exists_take_compressAux_eq_univ G s σ.1 (fun _ ↦ initCorrectSet G s)
      (toTightClass G s w) (reducedCost G s σ.1 w.1) htake
  have hcorr' : IsCorrect G s w.1 ((compressSeq G s σ).1.1.take k') := by
    rw [isCorrect_iff_tightReach]
    exact hreach
  exact (reducedCost_le_of_isCorrect_take hk'len hcorr').trans hk'le

private instance instFiniteBoundedValidRelaxSeq [DecidableEq V] (G : Digraph V) (s : V) :
    Finite { τ : ValidRelaxSeq G s // τ.1.length ≤ compressBound G s } := by
  let B := compressBound G s
  have : Finite (Fin (B + 1) → Option (DirEdge G)) := inferInstance
  refine Finite.of_injective
    (fun x : { τ : ValidRelaxSeq G s // τ.1.length ≤ B } ↦
      (fun i : Fin (B + 1) ↦ x.1.1[i.1]?)) ?_
  intro a b h
  have hlist : a.1.1 = b.1.1 := by
    refine List.ext_getElem? fun i ↦ ?_
    by_cases hi : i < B + 1
    · exact congrFun h ⟨i, hi⟩
    · have ha : a.1.1.length ≤ i := le_trans a.2 (by omega)
      have hb : b.1.1.length ≤ i := le_trans b.2 (by omega)
      rw [List.getElem?_eq_none ha, List.getElem?_eq_none hb]
  exact Subtype.ext (Subtype.ext hlist)

private instance instNonemptyBoundedValidRelaxSeq [DecidableEq V] (G : Digraph V) (s : V) :
    Nonempty { τ : ValidRelaxSeq G s // τ.1.length ≤ compressBound G s } :=
  ⟨compressSeq G s ⟨bellmanFordSeq G, bellmanFordSeq_isCorrectOnAll G s⟩⟩

end FiniteReduction

/-! ### Lemma 2 (`lem:yao`) and Corollary 2 (`cor:yao`): Yao's Principle -/

/-- Weak minimax inequality (averaging direction): for every valid randomized algorithm `𝒜` and
every weight distribution `D`, `⨅ σ, ρ_G(σ, D) ≤ ⨆ w, r_G(𝒜, w)`. -/
theorem iInf_distExpectedReducedCost_le_iSup_expectedReducedCost
    {V : Type*} [Finite V] [DecidableEq V] (G : Digraph V) (s : V)
    (𝒜 : ValidRandRelaxAlg G s) (D : WeightDist G s) :
    (⨅ σ : ValidRelaxSeq G s, distExpectedReducedCost G s σ D) ≤
      ⨆ w : ValidWeight G s, expectedReducedCost G s 𝒜 w := by
  obtain ⟨σ, _, hσ⟩ :=
    Cslib.Probability.PMF.exists_mem_support_tsum_mul_le_tsum_mul 𝒜 D
      (fun (σ : ValidRelaxSeq G s) (w : ValidWeight G s) ↦ (reducedCost G s σ.1 w.1 : ℝ≥0∞))
  refine (iInf_le (fun σ ↦ distExpectedReducedCost G s σ D) σ).trans ?_
  calc distExpectedReducedCost G s σ D
      ≤ ∑' w : ValidWeight G s, D w * expectedReducedCost G s 𝒜 w := hσ
    _ ≤ ∑' w : ValidWeight G s, D w * (⨆ w' : ValidWeight G s, expectedReducedCost G s 𝒜 w') :=
        tsum_le_tsum (fun w ↦ mul_le_mul_of_nonneg_left (le_iSup _ w) zero_le)
    _ = ⨆ w' : ValidWeight G s, expectedReducedCost G s 𝒜 w' := by
        rw [ENNReal.tsum_mul_right, D.tsum_coe, one_mul]

/-- **Lemma 2 (Yao's principle with attained optima)** (`lem:yao`, `main.tex:129-135`):
for any finite directed graph `G` with specified source vertex `s`, there exist an optimal
randomized relaxation algorithm `𝒜*` and an optimal weight distribution `D*` achieving the
common minimax value `v`:
`min_𝒜 max_w r_G(𝒜, w) = max_D min_σ ρ_G(σ, D) = v`. -/
theorem yao_minimax_attained {V : Type*} [Finite V] [DecidableEq V] (G : Digraph V) (s : V) :
    ∃ (v : ℝ≥0∞) (𝒜₀ : ValidRandRelaxAlg G s) (D₀ : WeightDist G s),
      (∀ w : ValidWeight G s, expectedReducedCost G s 𝒜₀ w ≤ v) ∧
      (∀ σ : ValidRelaxSeq G s, v ≤ distExpectedReducedCost G s σ D₀) ∧
      (⨅ 𝒜 : ValidRandRelaxAlg G s, ⨆ w : ValidWeight G s, expectedReducedCost G s 𝒜 w) = v ∧
      (⨆ D : WeightDist G s, ⨅ σ : ValidRelaxSeq G s, distExpectedReducedCost G s σ D) = v := by
  classical
  let I := { τ : ValidRelaxSeq G s // τ.1.length ≤ compressBound G s }
  let J := TightClass G s
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype J := Fintype.ofFinite J
  let M : I → J → ℝ := fun i j ↦ (reducedCost G s i.1.1 (repWeight G s j).1 : ℝ)
  obtain ⟨v, ⟨p, hp⟩, ⟨q, hq⟩⟩ := Cslib.Probability.exists_isMinimaxValue M
  let 𝒜₀ : ValidRandRelaxAlg G s := (Cslib.Probability.PMF.ofStdSimplex p).map Subtype.val
  let D₀ : WeightDist G s := (Cslib.Probability.PMF.ofStdSimplex q).map (repWeight G s)
  have h𝒜₀ : ∀ w : ValidWeight G s, expectedReducedCost G s 𝒜₀ w ≤ ENNReal.ofReal v := by
    intro w
    unfold expectedReducedCost
    rw [pmf_tsum_map_mul, tsum_fintype]
    have heq : ∑ i : I, Cslib.Probability.PMF.ofStdSimplex p i *
          (reducedCost G s i.1.1 w.1 : ℝ≥0∞) =
        ENNReal.ofReal (∑ i : I, p.weights i * M i (toTightClass G s w)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        mul_nonneg (p.weights_nonneg i) (Nat.cast_nonneg _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Cslib.Probability.PMF.ofStdSimplex_apply,
        ENNReal.ofReal_mul (p.weights_nonneg i), ENNReal.ofReal_natCast,
        reducedCost_repWeight_toTightClass]
    rw [heq]
    exact ENNReal.ofReal_le_ofReal (hp (toTightClass G s w))
  have hD₀ : ∀ σ : ValidRelaxSeq G s, ENNReal.ofReal v ≤ distExpectedReducedCost G s σ D₀ := by
    intro σ
    let i₀ : I := compressSeq G s σ
    have hcomp : ENNReal.ofReal v ≤ distExpectedReducedCost G s i₀.1 D₀ := by
      unfold distExpectedReducedCost
      rw [pmf_tsum_map_mul, tsum_fintype]
      have heq : ∑ j : J, Cslib.Probability.PMF.ofStdSimplex q j *
            (reducedCost G s i₀.1.1 (repWeight G s j).1 : ℝ≥0∞) =
          ENNReal.ofReal (∑ j : J, q.weights j * M i₀ j) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦
          mul_nonneg (q.weights_nonneg j) (Nat.cast_nonneg _)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Cslib.Probability.PMF.ofStdSimplex_apply,
          ENNReal.ofReal_mul (q.weights_nonneg j), ENNReal.ofReal_natCast]
      rw [heq]
      exact ENNReal.ofReal_le_ofReal (hq i₀)
    refine hcomp.trans ?_
    unfold distExpectedReducedCost
    exact tsum_le_tsum fun w ↦
      mul_le_mul_of_nonneg_left (Nat.cast_le.2 (reducedCost_compressSeq_le G s σ w)) zero_le
  have hLHS : (⨅ 𝒜 : ValidRandRelaxAlg G s, ⨆ w : ValidWeight G s, expectedReducedCost G s 𝒜 w) =
      ENNReal.ofReal v := by
    apply le_antisymm
    · exact (iInf_le (fun 𝒜 ↦ ⨆ w, expectedReducedCost G s 𝒜 w) 𝒜₀).trans (iSup_le h𝒜₀)
    · refine le_iInf fun 𝒜 ↦ ?_
      exact (le_iInf hD₀).trans
        (iInf_distExpectedReducedCost_le_iSup_expectedReducedCost G s 𝒜 D₀)
  have hRHS : (⨆ D : WeightDist G s, ⨅ σ : ValidRelaxSeq G s, distExpectedReducedCost G s σ D) =
      ENNReal.ofReal v := by
    apply le_antisymm
    · refine iSup_le fun D ↦ ?_
      exact (iInf_distExpectedReducedCost_le_iSup_expectedReducedCost G s 𝒜₀ D).trans
        (iSup_le h𝒜₀)
    · exact (le_iInf hD₀).trans
        (le_iSup (fun D ↦ ⨅ σ : ValidRelaxSeq G s, distExpectedReducedCost G s σ D) D₀)
  exact ⟨ENNReal.ofReal v, 𝒜₀, D₀, h𝒜₀, hD₀, hLHS, hRHS⟩

/-- **Lemma 2 (Yao's principle)** (`lem:yao`, `main.tex:129-135`):
for any finite directed graph `G` with specified source vertex `s`,
`min_𝒜 max_{w ∈ W_G} r_G(𝒜, w) = max_{D ∈ 𝒟_G} min_{σ ∈ Σ_G} ρ_G(σ, D)`. -/
theorem yao_minimax_principle {V : Type*} [Finite V] [DecidableEq V] (G : Digraph V) (s : V) :
    (⨅ 𝒜 : ValidRandRelaxAlg G s, ⨆ w : ValidWeight G s, expectedReducedCost G s 𝒜 w) =
      ⨆ D : WeightDist G s, ⨅ σ : ValidRelaxSeq G s, distExpectedReducedCost G s σ D := by
  obtain ⟨v, _, _, _, _, hL, hR⟩ := yao_minimax_attained G s
  rw [hL, hR]

/-- **Corollary 2** (`cor:yao`, `main.tex:141-144`):
for any weight distribution `D ∈ 𝒟_G` and any guaranteed-correct randomized non-adaptive
relaxation algorithm `𝒜`, `min_{σ ∈ Σ_G} ρ_G(σ, D)` is a lower bound on the worst-case expected
reduced cost of `𝒜` (and is attained by some worst-case weighting `w ∈ W_G`). -/
theorem yao_lower_bound {V : Type*} [Finite V] [DecidableEq V] (G : Digraph V) (s : V)
    (D : WeightDist G s) (𝒜 : ValidRandRelaxAlg G s) :
    ∃ w : ValidWeight G s,
      (⨅ σ : ValidRelaxSeq G s, distExpectedReducedCost G s σ D) ≤
        expectedReducedCost G s 𝒜 w := by
  classical
  let J := TightClass G s
  let _ : Fintype J := Fintype.ofFinite J
  have hcongr : ∀ w : ValidWeight G s,
      expectedReducedCost G s 𝒜 w =
        expectedReducedCost G s 𝒜 (repWeight G s (toTightClass G s w)) := by
    intro w
    unfold expectedReducedCost
    refine tsum_congr fun σ ↦ ?_
    rw [reducedCost_repWeight_toTightClass]
  obtain ⟨jmax, hjmax⟩ :=
    Finite.exists_max (fun j : J ↦ expectedReducedCost G s 𝒜 (repWeight G s j))
  refine ⟨repWeight G s jmax, ?_⟩
  refine (iInf_distExpectedReducedCost_le_iSup_expectedReducedCost G s 𝒜 D).trans ?_
  refine iSup_le fun w ↦ ?_
  rw [hcongr w]
  exact hjmax (toTightClass G s w)

end Papers.arxiv_2305_09230
