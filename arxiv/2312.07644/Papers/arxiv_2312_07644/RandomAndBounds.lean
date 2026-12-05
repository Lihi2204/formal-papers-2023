module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roldan Pozo, "Approximation algorithms for
   k-median problems on complex networks: theory and practice", arXiv:2312.07644,
   https://arxiv.org/abs/2312.07644. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2312_07644.CentralityMethods
public import Papers.arxiv_2312_07644.EpidemicEquivalence

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Section 3.8, Section 6, and Exact Graph-Family Formulas

This module formalizes the random expected-value baseline from Section 3.8 (`main.tex:350-366`),
the $k = 1$ average pairwise distance identity and super-algorithm from Section 6
(`main.tex:913, 931`), and exact analytical $k$-median formulas on complete and star graphs for
Roldan Pozo, *"Approximation algorithms for k-median problems on complex networks: theory and
practice"* (`arXiv:2312.07644`), under standard Lean axioms.

## Main definitions

- `expectedAvgDist`: exact uniform mean `E*(k) = (1 / binom(|V|, k)) ∑_{|S|=k} A(S)`
  (`eq:expvalue`, `main.tex:355`).
- `sampleAvgDist`: finite sample mean `E(k) = (1 / N) ∑_{i=1}^N A(S_i)` (`eqn:Ek`,
  `main.tex:362`).
- `KSubset`, `uniformKSubsetMeasure`: finite discrete probability space of `k`-element vertex
  subsets with the uniform measure via `Cslib.Probability.PMF.uniformOfFintype`.
- `superAlgorithmVal`: minimum average distance across a finite ensemble of heuristic candidate
  sets (`main.tex:931`).

## Main results

- `optimalKMedian_le_expectedAvgDist`, `one_le_expectedAvgDist`, `expectedAvgDist_le_diam`,
  `one_le_expectedAvgDist_div_optimalKMedian`: fundamental bounds `1 ≤ M*(k) ≤ E*(k) ≤ D`.
- `expectedAvgDist_one_eq_avg_pairwise_dist`: for `|V| ≥ 2`, `E*(1)` equals the average pairwise
  distance `(1 / (|V|(|V|-1))) ∑_{u, v} d(u, v)` (`main.tex:913`).
- `integral_avgDist_uniform`, `sampleAvgDist_expectation`, `sampleAvgDist_variance`,
  `sampleAvgDist_stdDev`, `sampleAvgDist_chebyshev`, `sampleAvgDist_strong_law`,
  `sampleAvgDist_central_limit`: exact i.i.d. uniform sampling laws (`μ* = μ`, `σ* = σ / √N`),
  Chebyshev concentration, Strong Law of Large Numbers, and Central Limit Theorem (`main.tex:359`).
- `optimalKMedian_and_expectedAvgDist_top`, `optimalKMedian_and_expectedAvgDist_starGraph_one`:
  exact analytical solutions on complete graphs `K_n` and star graphs `S_n` (showing
  `E*(1) = 2 - 2/|V| < 2 · M*(1)` on all stars, `main.tex:486, 496`).
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2312_07644

/-! ### Section 3.8: Exact expected value `E*(k)` and sample mean `E(k)` -/

section ExpectedValue

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Exact expected average distance `E*(k) = (1 / binom(|V|, k)) ∑_{|S|=k} A(S)` of a uniformly
random `k`-element subset (`eq:expvalue`, `main.tex:355`). -/
noncomputable def expectedAvgDist (k : ℕ) : ℝ :=
  (∑ S ∈ kSubsets k (Finset.univ : Finset V), avgDist G S) /
    (((Fintype.card V).choose k : ℕ) : ℝ)

/-- Ratio formula for `expectedAvgDist`. -/
theorem expectedAvgDist_eq_div (k : ℕ) :
    expectedAvgDist G k =
      (∑ S ∈ kSubsets k (Finset.univ : Finset V), avgDist G S) /
        (((Fintype.card V).choose k : ℕ) : ℝ) := by
  rfl

/-- Sample-mean approximation `E(k) = (1 / N) ∑_{i=1}^N A(S_i)` over `N` sampled subsets
(`eqn:Ek`, `main.tex:362`). -/
noncomputable def sampleAvgDist (N : ℕ) (S : Fin N → Finset V) : ℝ :=
  (∑ i : Fin N, avgDist G (S i)) / (N : ℝ)

/-- Ratio formula for `sampleAvgDist`. -/
theorem sampleAvgDist_eq_div (N : ℕ) (S : Fin N → Finset V) :
    sampleAvgDist G N S = (∑ i : Fin N, avgDist G (S i)) / (N : ℝ) := by
  rfl

/-- The optimal $k$-median value never exceeds the expected random average distance:
`M*(k) ≤ E*(k)` for every `k ≤ |V|`. -/
theorem optimalKMedian_le_expectedAvgDist {k : ℕ} (hk : k ≤ Fintype.card V) :
    optimalKMedian G k ≤ expectedAvgDist G k := by
  unfold expectedAvgDist
  have hpos : (0 : ℝ) < (((Fintype.card V).choose k : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hk)
  rw [le_div_iff₀ hpos]
  calc optimalKMedian G k * (((Fintype.card V).choose k : ℕ) : ℝ)
      = ∑ _S ∈ kSubsets k (Finset.univ : Finset V), optimalKMedian G k := by
        rw [Finset.sum_const, card_kSubsets_univ, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ S ∈ kSubsets k (Finset.univ : Finset V), avgDist G S :=
        Finset.sum_le_sum fun S hS ↦ optimalKMedian_le_avgDist G (mem_kSubsets_univ_iff.mp hS)

/-- Lower bound `1 ≤ E*(k)` for a connected graph and `1 ≤ k < |V|`. -/
theorem one_le_expectedAvgDist {G : SimpleGraph V} (hG : G.Connected) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k < Fintype.card V) : 1 ≤ expectedAvgDist G k :=
  (one_le_optimalKMedian hG hk1 hk2).trans
    (optimalKMedian_le_expectedAvgDist G (Nat.le_of_lt hk2))

/-- Upper bound `E*(k) ≤ diam(G)` for a connected graph and `1 ≤ k ≤ |V|`. -/
theorem expectedAvgDist_le_diam {G : SimpleGraph V} (hG : G.Connected) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ Fintype.card V) : expectedAvgDist G k ≤ G.diam := by
  unfold expectedAvgDist
  have hpos : (0 : ℝ) < (((Fintype.card V).choose k : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hk2)
  rw [div_le_iff₀ hpos]
  calc ∑ S ∈ kSubsets k (Finset.univ : Finset V), avgDist G S
      ≤ ∑ _S ∈ kSubsets k (Finset.univ : Finset V), (G.diam : ℝ) := by
        refine Finset.sum_le_sum fun S hS ↦ ?_
        have hcard : S.card = k := mem_kSubsets_univ_iff.mp hS
        exact avgDist_le_diam hG (Finset.card_pos.mp (by omega))
    _ = (G.diam : ℝ) * (((Fintype.card V).choose k : ℕ) : ℝ) := by
        rw [Finset.sum_const, card_kSubsets_univ, nsmul_eq_mul, mul_comm]

/-- Ratio bound `1 ≤ E*(k) / M*(k)` (`Table 2`, `main.tex:474`). -/
theorem one_le_expectedAvgDist_div_optimalKMedian {G : SimpleGraph V} (hG : G.Connected) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < Fintype.card V) :
    1 ≤ expectedAvgDist G k / optimalKMedian G k := by
  have hpos : 0 < optimalKMedian G k :=
    lt_of_lt_of_le zero_lt_one (one_le_optimalKMedian hG hk1 hk2)
  rw [one_le_div hpos]
  exact optimalKMedian_le_expectedAvgDist G (Nat.le_of_lt hk2)

/-- Section 6 identity (`main.tex:913`): `E*(1)` equals the average pairwise distance across all
ordered pairs of distinct vertices `(1 / (|V|(|V|-1))) ∑_{u, v} d(u, v)`. -/
theorem expectedAvgDist_one_eq_avg_pairwise_dist :
    expectedAvgDist G 1 =
      (∑ u : V, ∑ v : V, (G.dist u v : ℝ)) /
        ((Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ)) := by
  classical
  unfold expectedAvgDist
  have hchoose : (Fintype.card V).choose 1 = Fintype.card V := Nat.choose_one_right _
  have hpow : kSubsets 1 (Finset.univ : Finset V) = Finset.univ.image (fun u : V ↦ ({u} : Finset V))
      := by
    ext S
    simp only [mem_kSubsets_univ_iff, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.card_eq_one]
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨u, rfl⟩
  rw [hchoose, hpow, Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
  have hterm : ∀ u : V, avgDist G {u} =
      (∑ v : V, (G.dist u v : ℝ)) / ((Fintype.card V - 1 : ℕ) : ℝ) := by
    intro u
    rw [avgDist_eq_div, Finset.card_singleton, farness_eq_sum_univ]
    congr 1
    push_cast
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [vertexSetDist_singleton, SimpleGraph.dist_comm]
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u, ← Finset.sum_div, div_div, mul_comm]

end ExpectedValue

/-! ### Exact i.i.d. uniform sampling: `μ* = μ`, `σ* = σ / √N`, and Chebyshev concentration -/

section SamplingProbability

/-- Bundled `k`-element subset of a finite vertex type `V`, carrying a canonical discrete
`MeasurableSpace` and `Fintype` structure for uniform sampling (`main.tex:358-365`). -/
@[ext]
structure KSubset (V : Type*) [Fintype V] (k : ℕ) where
  /-- Underlying `k`-element finite subset of `V`. -/
  val : Finset V
  /-- Cardinality certificate `|val| = k`. -/
  card_eq : val.card = k

section

variable {V : Type*} [Fintype V]

/-- Discrete measurable space on `KSubset V k`. -/
instance instMeasurableSpaceKSubset (k : ℕ) : MeasurableSpace (KSubset V k) := ⊤

/-- Singleton measurability on `KSubset V k`. -/
instance instMeasurableSingletonClassKSubset (k : ℕ) :
    MeasurableSingletonClass (KSubset V k) :=
  ⟨fun _ ↦ trivial⟩

/-- Canonical equivalence between `KSubset V k` and `{S : Finset V // S ∈ kSubsets k univ}`. -/
def kSubsetEquivSubtype (k : ℕ) :
    KSubset V k ≃ { S : Finset V // S ∈ kSubsets k (Finset.univ : Finset V) } where
  toFun s := ⟨s.val, mem_kSubsets_univ_iff.mpr s.card_eq⟩
  invFun s := ⟨s.1, mem_kSubsets_univ_iff.mp s.2⟩
  left_inv s := by cases s; rfl
  right_inv s := by cases s; rfl

/-- Finiteness of `KSubset V k`. -/
instance instFintypeKSubset (k : ℕ) : Fintype (KSubset V k) :=
  Fintype.ofEquiv _ (kSubsetEquivSubtype k).symm

/-- Cardinality of `KSubset V k` equals `binom(|V|, k)` (`main.tex:102`). -/
theorem card_kSubset (k : ℕ) : Fintype.card (KSubset V k) = (Fintype.card V).choose k := by
  rw [Fintype.card_congr (kSubsetEquivSubtype (V := V) k), Fintype.card_coe, card_kSubsets_univ]

end

/-- Uniform probability measure on `KSubset V k` via `Cslib.Probability.PMF.uniformOfFintype`,
modeling a uniform random `k`-element vertex set (`main.tex:358`). -/
noncomputable def uniformKSubsetMeasure (V : Type*) [Fintype V] {k : ℕ}
    (hk : k ≤ Fintype.card V) : Measure (KSubset V k) :=
  have : Nonempty (KSubset V k) := by
    obtain ⟨S, hS⟩ := kSubsets_univ_nonempty (V := V) hk
    exact ⟨⟨S, mem_kSubsets_univ_iff.mp hS⟩⟩
  (Cslib.Probability.PMF.uniformOfFintype (KSubset V k)).toMeasure

variable {V : Type*} [Fintype V]

/-- `uniformKSubsetMeasure` is a probability measure. -/
instance instIsProbabilityMeasureUniformKSubset {k : ℕ} (hk : k ≤ Fintype.card V) :
    IsProbabilityMeasure (uniformKSubsetMeasure V hk) := by
  unfold uniformKSubsetMeasure
  exact PMF.toMeasure.isProbabilityMeasure _

/-- Expectation of any real observable under `uniformKSubsetMeasure` equals its finite average. -/
theorem integral_uniformKSubsetMeasure {k : ℕ} (hk : k ≤ Fintype.card V)
    (f : KSubset V k → ℝ) :
    ∫ s, f s ∂(uniformKSubsetMeasure V hk) =
      (∑ s : KSubset V k, f s) / (((Fintype.card V).choose k : ℕ) : ℝ) := by
  have : Nonempty (KSubset V k) := by
    obtain ⟨S, hS⟩ := kSubsets_univ_nonempty (V := V) hk
    exact ⟨⟨S, mem_kSubsets_univ_iff.mp hS⟩⟩
  unfold uniformKSubsetMeasure
  rw [PMF.integral_eq_sum]
  have hterm : ∀ s : KSubset V k,
      (Cslib.Probability.PMF.uniformOfFintype (KSubset V k) s).toReal • f s =
        f s / (((Fintype.card V).choose k : ℕ) : ℝ) := by
    intro s
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      card_kSubset, smul_eq_mul, inv_mul_eq_div]
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s, ← Finset.sum_div]

/-- Expectation of `A(S)` under `uniformKSubsetMeasure` equals `E*(k)` (`main.tex:355-358`). -/
theorem integral_avgDist_uniform (G : SimpleGraph V) {k : ℕ} (hk : k ≤ Fintype.card V) :
    ∫ s : KSubset V k, avgDist G s.val ∂(uniformKSubsetMeasure V hk) = expectedAvgDist G k := by
  rw [integral_uniformKSubsetMeasure hk, expectedAvgDist]
  congr 1
  have hsum :
      ∑ s : KSubset V k, avgDist G s.val =
        ∑ s : { S : Finset V // S ∈ kSubsets k (Finset.univ : Finset V) }, avgDist G s.1 :=
    Fintype.sum_equiv (kSubsetEquivSubtype (V := V) k) (fun s ↦ avgDist G s.val)
      (fun s ↦ avgDist G s.1) (fun _ ↦ rfl)
  rw [hsum]
  exact Finset.sum_coe_sort (kSubsets k (Finset.univ : Finset V)) (avgDist G)

private theorem memLp_two_of_discrete_prob {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] (f : α → ℝ) :
    MemLp f 2 μ := by
  have := Fintype.ofFinite α
  exact MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_of_finite f))
    (∑ a : α, |f a|) (Filter.Eventually.of_forall fun a ↦ by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (f x)) (Finset.mem_univ a))

/-- Unbiasedness of the `N`-sample Monte Carlo estimator `E(k)` (`μ* = μ`, `main.tex:359`):
under `N ≥ 1` i.i.d. uniform draws from `V|_k`, the expected value of `sampleAvgDist` equals
`E*(k)`. -/
theorem sampleAvgDist_expectation (G : SimpleGraph V) {k N : ℕ} (hk : k ≤ Fintype.card V)
    (hN : 1 ≤ N) :
    ∫ ω : Fin N → KSubset V k, sampleAvgDist G N (fun i ↦ (ω i).val)
        ∂(Measure.pi fun _ : Fin N ↦ uniformKSubsetMeasure V hk) =
      expectedAvgDist G k := by
  let μ := uniformKSubsetMeasure V hk
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hint : ∀ i : Fin N,
      Integrable (fun ω : Fin N → KSubset V k ↦ avgDist G (ω i).val)
        (Measure.pi fun _ : Fin N ↦ μ) := by
    intro i
    exact (memLp_two_of_discrete_prob
      (fun ω : Fin N → KSubset V k ↦ avgDist G (ω i).val)).integrable one_le_two
  have heq : (fun ω : Fin N → KSubset V k ↦ sampleAvgDist G N (fun i ↦ (ω i).val)) =
      fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, avgDist G (ω i).val := by
    ext ω
    rw [sampleAvgDist, inv_mul_eq_div]
  rw [heq, integral_const_mul, MeasureTheory.integral_finsetSum _ (fun i _ ↦ hint i)]
  have hcoord : ∀ i : Fin N,
      ∫ ω : Fin N → KSubset V k, avgDist G (ω i).val ∂(Measure.pi fun _ : Fin N ↦ μ) =
        expectedAvgDist G k := by
    intro i
    exact (MeasureTheory.integral_comp_eval (μ := fun _ : Fin N ↦ μ)
      (f := fun s : KSubset V k ↦ avgDist G s.val) (i := i)
      (Measurable.aestronglyMeasurable (measurable_of_finite _))).trans
      (integral_avgDist_uniform G hk)
  rw [Finset.sum_congr rfl fun i _ ↦ hcoord i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hN_ne]

/-- Exact variance reduction law (`main.tex:359`): under `N ≥ 1` i.i.d. uniform draws from `V|_k`,
`Var[E(k)] = Var[A] / N`. -/
theorem sampleAvgDist_variance (G : SimpleGraph V) {k N : ℕ} (hk : k ≤ Fintype.card V)
    (hN : 1 ≤ N) :
    Var[fun ω : Fin N → KSubset V k ↦ sampleAvgDist G N (fun i ↦ (ω i).val);
        Measure.pi fun _ : Fin N ↦ uniformKSubsetMeasure V hk] =
      Var[fun s : KSubset V k ↦ avgDist G s.val; uniformKSubsetMeasure V hk] / (N : ℝ) := by
  let μ := uniformKSubsetMeasure V hk
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : (fun ω : Fin N → KSubset V k ↦ sampleAvgDist G N (fun i ↦ (ω i).val)) =
      fun ω ↦ (N : ℝ)⁻¹ * (∑ i : Fin N, fun ω' : Fin N → KSubset V k ↦ avgDist G (ω' i).val) ω := by
    ext ω
    simp only [sampleAvgDist, Finset.sum_apply, inv_mul_eq_div]
  rw [heq, ProbabilityTheory.variance_const_mul,
    ProbabilityTheory.variance_sum_pi
      (fun _ : Fin N ↦ memLp_two_of_discrete_prob (fun s : KSubset V k ↦ avgDist G s.val)),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]

/-- Exact standard deviation law `σ* = σ / √N` (`main.tex:359`): the standard deviation of the
`N`-sample average `E(k)` equals `σ / √N`. -/
theorem sampleAvgDist_stdDev (G : SimpleGraph V) {k N : ℕ} (hk : k ≤ Fintype.card V)
    (hN : 1 ≤ N) :
    Real.sqrt (Var[fun ω : Fin N → KSubset V k ↦ sampleAvgDist G N (fun i ↦ (ω i).val);
        Measure.pi fun _ : Fin N ↦ uniformKSubsetMeasure V hk]) =
      Real.sqrt (Var[fun s : KSubset V k ↦ avgDist G s.val; uniformKSubsetMeasure V hk]) /
        Real.sqrt (N : ℝ) := by
  rw [sampleAvgDist_variance G hk hN, Real.sqrt_div (ProbabilityTheory.variance_nonneg _ _)]

/-- Quantitative concentration (Chebyshev / weak LLN, `main.tex:359`): for any `ε > 0` and `N ≥ 1`,
`ℙ(|E(k) - E*(k)| ≥ ε) ≤ Var[A] / (N · ε²)`. -/
theorem sampleAvgDist_chebyshev (G : SimpleGraph V) {k N : ℕ} (hk : k ≤ Fintype.card V)
    (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin N ↦ uniformKSubsetMeasure V hk)
      {ω : Fin N → KSubset V k |
        ε ≤ |sampleAvgDist G N (fun i ↦ (ω i).val) - expectedAvgDist G k|} ≤
      ENNReal.ofReal
        (Var[fun s : KSubset V k ↦ avgDist G s.val; uniformKSubsetMeasure V hk] /
          ((N : ℝ) * ε ^ 2)) := by
  let π := Measure.pi fun _ : Fin N ↦ uniformKSubsetMeasure V hk
  have hmem : MemLp (fun ω : Fin N → KSubset V k ↦ sampleAvgDist G N (fun i ↦ (ω i).val)) 2 π :=
    memLp_two_of_discrete_prob _
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem hε
  rw [sampleAvgDist_expectation G hk hN, sampleAvgDist_variance G hk hN, div_div] at hcheb
  exact hcheb

/-- Strong Law of Large Numbers for `E(k)` (`main.tex:359`): for an infinite i.i.d. sequence of
uniformly random `k`-element vertex subsets, the sample average `E(k)` converges almost surely to
the exact expected value `E*(k)`. -/
theorem sampleAvgDist_strong_law (G : SimpleGraph V) {k : ℕ} (hk : k ≤ Fintype.card V) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ uniformKSubsetMeasure V hk),
      Filter.Tendsto
        (fun N : ℕ ↦ sampleAvgDist G N (fun i : Fin N ↦ (ω i.val).val))
        Filter.atTop (nhds (expectedAvgDist G k)) := by
  have hint : Integrable (fun s : KSubset V k ↦ avgDist G s.val) (uniformKSubsetMeasure V hk) :=
    (memLp_two_of_discrete_prob (fun s : KSubset V k ↦ avgDist G s.val)).integrable one_le_two
  have hslln := TauCeti.Probability.strong_law_ae_infinitePi (uniformKSubsetMeasure V hk) hint
  rw [integral_avgDist_uniform G hk] at hslln
  filter_upwards [hslln] with ω hω
  convert hω using 1
  funext N
  simp only [sampleAvgDist, smul_eq_mul, inv_mul_eq_div]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i ↦ avgDist G (ω i).val) N

/-- Central Limit Theorem for `E(k)` (`main.tex:359`): for an infinite i.i.d. sequence of
uniformly random `k`-element vertex subsets, the standardized sample mean
`√N · (E(k) - E*(k))` converges in distribution to a centered normal random variable with variance
`Var[A]`. -/
theorem sampleAvgDist_central_limit (G : SimpleGraph V) {k : ℕ} (hk : k ≤ Fintype.card V)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω' → ℝ}
    (hY : HasLaw Y
      (gaussianReal 0
        (Var[fun s : KSubset V k ↦ avgDist G s.val; uniformKSubsetMeasure V hk]).toNNReal) P') :
    TendstoInDistribution
      (fun (N : ℕ) (ω : ℕ → KSubset V k) ↦
        Real.sqrt (N : ℝ) *
          (sampleAvgDist G N (fun i : Fin N ↦ (ω i.val).val) - expectedAvgDist G k))
      Filter.atTop Y (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ uniformKSubsetMeasure V hk) P' := by
  let Q := uniformKSubsetMeasure V hk
  let P := Measure.infinitePi fun _ : ℕ ↦ Q
  let f : KSubset V k → ℝ := fun s ↦ avgDist G s.val
  let X : ℕ → (ℕ → KSubset V k) → ℝ := fun i ω ↦ f (ω i)
  have hmf : Measurable f := measurable_of_finite f
  have hmap0 : P.map (fun ω : ℕ → KSubset V k ↦ ω 0) = Q :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ Q) 0
  have hid0 : IdentDistrib (X 0) f P Q :=
    ⟨(hmf.comp (measurable_pi_apply 0)).aemeasurable, hmf.aemeasurable, by
      change P.map (f ∘ fun ω : ℕ → KSubset V k ↦ ω 0) = Q.map f
      rw [← Measure.map_map hmf (measurable_pi_apply 0), hmap0]⟩
  have hX : MemLp (X 0) 2 P := hid0.memLp_iff.mpr (memLp_two_of_discrete_prob f)
  have hindep : iIndepFun X P := iIndepFun_infinitePi (fun _ ↦ hmf)
  have hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P := fun i ↦
    (Measure.identDistrib_eval_infinitePi Q i 0).comp hmf
  have hY' : HasLaw Y (gaussianReal 0 (Var[X 0; P]).toNNReal) P' := by
    rwa [hid0.variance_eq]
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub hY' hX hindep hident
  have hint0 : P[X 0] = expectedAvgDist G k := by
    rw [hid0.integral_eq]
    exact integral_avgDist_uniform G hk
  convert hclt using 1
  funext N ω
  rw [hint0]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [sampleAvgDist]
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsq : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNpos)
    have hmul : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hNpos)
    rw [sampleAvgDist, Fin.sum_univ_eq_sum_range (fun i ↦ f (ω i)) N]
    field_simp [hsq, ne_of_gt hNpos]
    linear_combination
      (∑ i ∈ Finset.range N, f (ω i) - (N : ℝ) * expectedAvgDist G k) * hmul

end SamplingProbability

/-! ### Section 6: Amalgamated super-algorithm (`main.tex:931`) -/

section SuperAlgorithm

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Amalgamated super-algorithm value (`main.tex:931`): given a nonempty finite ensemble
`candidates` of `k`-element subsets returned by the individual heuristic methods, select the
minimum average distance among them. -/
noncomputable def superAlgorithmVal (candidates : Finset (Finset V))
    (hc : candidates.Nonempty) : ℝ :=
  candidates.inf' hc (avgDist G)

/-- The super-algorithm is at least as good as every constituent heuristic in the ensemble. -/
theorem superAlgorithmVal_le_mem {candidates : Finset (Finset V)} (hc : candidates.Nonempty)
    {S : Finset V} (hS : S ∈ candidates) :
    superAlgorithmVal G candidates hc ≤ avgDist G S :=
  Finset.inf'_le (avgDist G) hS

/-- If every candidate in the ensemble has size `k`, the super-algorithm value is bounded below
by the true optimal `M*(k)`. -/
theorem optimalKMedian_le_superAlgorithmVal {k : ℕ} {candidates : Finset (Finset V)}
    (hc : candidates.Nonempty) (hk : ∀ S ∈ candidates, S.card = k) :
    optimalKMedian G k ≤ superAlgorithmVal G candidates hc := by
  unfold superAlgorithmVal
  rw [Finset.le_inf'_iff]
  intro S hS
  exact optimalKMedian_le_avgDist G (hk S hS)

end SuperAlgorithm

/-! ### Exact analytical $k$-median solutions on complete graphs and star graphs -/

section CanonicalGraphFamilies

variable {V : Type*} [Fintype V]

/-- On the complete graph `K_n`, every nonempty `S` has farness `F(S) = |V| - |S|`. -/
theorem farness_top {S : Finset V} (hS : S.Nonempty) :
    farness (⊤ : SimpleGraph V) S = Fintype.card V - S.card := by
  classical
  have hG : (⊤ : SimpleGraph V).Connected := by
    have : Nonempty V := ⟨hS.choose⟩
    exact SimpleGraph.connected_top
  rw [farness_eq_card_sub_iff_isDominatingSet hG hS, SimpleGraph.isDominatingSet_iff]
  intro v
  by_cases hv : v ∈ S
  · exact Or.inl hv
  · right
    obtain ⟨u, hu⟩ := hS
    exact ⟨u, hu, fun h ↦ hv (h ▸ hu)⟩

/-- On the complete graph `K_n`, every nonempty proper subset `S` has `A(S) = 1`. -/
theorem avgDist_top {S : Finset V} (hS : S.Nonempty) (hlt : S.card < Fintype.card V) :
    avgDist (⊤ : SimpleGraph V) S = 1 := by
  rw [avgDist_eq_div, farness_top hS]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hlt))

/-- On the complete graph `K_n`, `M*(k) = 1` and `E*(k) = 1` for `1 ≤ k < |V|`. -/
theorem optimalKMedian_and_expectedAvgDist_top {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < Fintype.card V) :
    optimalKMedian (⊤ : SimpleGraph V) k = 1 ∧ expectedAvgDist (⊤ : SimpleGraph V) k = 1 := by
  have hconst : ∀ S ∈ kSubsets k (Finset.univ : Finset V), avgDist (⊤ : SimpleGraph V) S = 1 := by
    intro S hS
    have hcard : S.card = k := mem_kSubsets_univ_iff.mp hS
    exact avgDist_top (Finset.card_pos.mp (by omega)) (hcard ▸ hk2)
  constructor
  · obtain ⟨S, hS, heq⟩ := exists_avgDist_eq_optimalKMedian (⊤ : SimpleGraph V) (Nat.le_of_lt hk2)
    rw [← heq]
    exact hconst S (mem_kSubsets_univ_iff.mpr hS)
  · unfold expectedAvgDist
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_kSubsets_univ, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.le_of_lt hk2))))

omit [Fintype V] in
/-- Distance between two distinct leaves of a star graph is `2`. -/
theorem dist_starGraph_leaf_leaf {r u v : V} (hu : u ≠ r) (hv : v ≠ r) (huv : u ≠ v) :
    (starGraph r).dist u v = 2 := by
  have hconn := SimpleGraph.connected_starGraph r
  have hle : (starGraph r).dist u v ≤ 2 := by
    let w : (starGraph r).Walk u v :=
      SimpleGraph.Walk.cons (SimpleGraph.starGraph_center_adj' hu.symm)
        (SimpleGraph.Walk.cons (SimpleGraph.starGraph_center_adj hv.symm) SimpleGraph.Walk.nil)
    exact (SimpleGraph.dist_le w).trans_eq (by simp [w])
  have hnadj : ¬ (starGraph r).Adj u v := by
    rw [SimpleGraph.starGraph_adj]
    rintro ⟨_, h | h⟩
    · exact hu h
    · exact hv h
  have hgt : 1 < (starGraph r).dist u v := hconn.one_lt_dist_of_ne_of_not_adj huv hnadj
  omega

/-- On the star graph `starGraph r`, the center `{r}` has farness `|V| - 1` and average
distance `1`. -/
theorem farness_and_avgDist_starGraph_center (r : V) (hcard : 2 ≤ Fintype.card V) :
    farness (starGraph r) {r} = Fintype.card V - 1 ∧ avgDist (starGraph r) {r} = 1 := by
  have hconn := SimpleGraph.connected_starGraph r
  have hdom : (starGraph r).IsDominatingSet ({r} : Set V) := by
    rw [SimpleGraph.isDominatingSet_iff]
    intro v
    by_cases hv : v = r
    · exact Or.inl (by simp [hv])
    · exact Or.inr ⟨r, by simp, SimpleGraph.starGraph_center_adj' (Ne.symm hv)⟩
  have hf : farness (starGraph r) {r} = Fintype.card V - 1 := by
    have h := (farness_eq_card_sub_iff_isDominatingSet hconn (Finset.singleton_nonempty r)).mpr
      (by simpa using hdom)
    simpa only [Finset.card_singleton] using h
  refine ⟨hf, ?_⟩
  rw [avgDist_eq_div, Finset.card_singleton, hf]
  exact div_self (Nat.cast_ne_zero.mpr (by omega))

/-- On the star graph `starGraph r` with `|V| ≥ 2`, any leaf `ℓ ≠ r` has farness `2|V| - 3`. -/
theorem farness_starGraph_leaf {r l : V} (hl : l ≠ r) (hcard : 2 ≤ Fintype.card V) :
    farness (starGraph r) {l} = 2 * Fintype.card V - 3 := by
  classical
  rw [farness_eq_sum_univ]
  have hsum :
      ∑ v : V, vertexSetDist (starGraph r) v {l} =
        ∑ v : V, if v = l then 0 else if v = r then 1 else 2 := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [vertexSetDist_singleton]
    split_ifs with h1 h2
    · rw [h1, SimpleGraph.dist_self]
    · rw [h2, SimpleGraph.dist_eq_one_iff_adj]
      exact SimpleGraph.starGraph_center_adj hl.symm
    · exact dist_starGraph_leaf_leaf h2 hl h1
  rw [hsum]
  have hsplit :
      (∑ v : V, if v = l then 0 else if v = r then 1 else 2) =
        (∑ v ∈ (Finset.univ.erase l).erase r, 2) + 1 := by
    have h1 : ∑ v : V, (if v = l then 0 else if v = r then 1 else 2) =
        ∑ v ∈ Finset.univ.erase l, (if v = r then 1 else 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hne : v ≠ l := (Finset.mem_erase.mp hv).1
      simp only [hne, ↓reduceIte]
    have hr_mem : r ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hl.symm, Finset.mem_univ r⟩
    rw [h1, ← Finset.add_sum_erase _ _ hr_mem]
    simp only [↓reduceIte, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hne : v ≠ r := (Finset.mem_erase.mp hv).1
    simp only [hne, ↓reduceIte]
  have hcard_er : ((Finset.univ.erase l).erase r).card = Fintype.card V - 2 := by
    have hr_mem : r ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hl.symm, Finset.mem_univ r⟩
    rw [Finset.card_erase_of_mem hr_mem, Finset.card_erase_of_mem (Finset.mem_univ l),
      Finset.card_univ]
    omega
  rw [hsplit, Finset.sum_const, hcard_er, smul_eq_mul]
  omega

/-- Exact 1-median solution on any star graph (`|V| ≥ 3`): `M*(1) = 1`, achieved uniquely by the
center `{r}`, and `E*(1) = 2 - 2 / |V| < 2 · M*(1)` (giving an exact infinite family where
uniform random guessing is strictly within a factor of `2` of optimal, `main.tex:486, 496`). -/
theorem optimalKMedian_and_expectedAvgDist_starGraph_one (r : V) (hcard : 3 ≤ Fintype.card V) :
    optimalKMedian (starGraph r) 1 = 1 ∧
      (∀ S : Finset V, IsKMedianSolution (starGraph r) 1 S ↔ S = {r}) ∧
      expectedAvgDist (starGraph r) 1 = 2 - 2 / (Fintype.card V : ℝ) ∧
      expectedAvgDist (starGraph r) 1 < 2 * optimalKMedian (starGraph r) 1 := by
  classical
  have hconn := SimpleGraph.connected_starGraph r
  have hcard2 : 2 ≤ Fintype.card V := by omega
  have hcenter := farness_and_avgDist_starGraph_center r hcard2
  have hopt : optimalKMedian (starGraph r) 1 = 1 := by
    refine le_antisymm ?_ (one_le_optimalKMedian hconn le_rfl (by omega))
    calc optimalKMedian (starGraph r) 1 ≤ avgDist (starGraph r) {r} :=
          optimalKMedian_le_avgDist (starGraph r) (Finset.card_singleton r)
      _ = 1 := hcenter.2
  have huniq : ∀ S : Finset V, IsKMedianSolution (starGraph r) 1 S ↔ S = {r} := by
    intro S
    rw [isKMedianSolution_iff_avgDist_eq_optimal (starGraph r) (by omega), hopt]
    constructor
    · rintro ⟨hScard, hA⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hScard
      by_contra hne
      have hvr : v ≠ r := fun h ↦ hne (by rw [h])
      have hfl := farness_starGraph_leaf hvr hcard2
      rw [avgDist_eq_div, Finset.card_singleton, hfl] at hA
      have hden : ((Fintype.card V - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnum : ((2 * Fintype.card V - 3 : ℕ) : ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ) :=
        (div_eq_one_iff_eq hden).mp hA
      have hnat : 2 * Fintype.card V - 3 = Fintype.card V - 1 := Nat.cast_inj.mp hnum
      omega
    · rintro rfl
      exact ⟨Finset.card_singleton r, hcenter.2⟩
  have hexp : expectedAvgDist (starGraph r) 1 = 2 - 2 / (Fintype.card V : ℝ) := by
    unfold expectedAvgDist
    have hchoose : (Fintype.card V).choose 1 = Fintype.card V := Nat.choose_one_right _
    have hpow : kSubsets 1 (Finset.univ : Finset V) =
        Finset.univ.image (fun u : V ↦ ({u} : Finset V)) := by
      ext S
      simp only [mem_kSubsets_univ_iff, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.card_eq_one]
      constructor
      · rintro ⟨u, rfl⟩; exact ⟨u, rfl⟩
      · rintro ⟨u, rfl⟩; exact ⟨u, rfl⟩
    rw [hchoose, hpow, Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hcenter.2]
    have hleaf_const : ∀ l ∈ Finset.univ.erase r,
        avgDist (starGraph r) {l} =
          ((2 * Fintype.card V - 3 : ℕ) : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ) := by
      intro l hl
      rw [avgDist_eq_div, Finset.card_singleton,
        farness_starGraph_leaf (Finset.mem_erase.mp hl).1 hcard2]
    rw [Finset.sum_congr rfl hleaf_const, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, nsmul_eq_mul]
    have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1_ne : ((Fintype.card V - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel₀ _ hn1_ne]
    have hcast : ((2 * Fintype.card V - 3 : ℕ) : ℝ) = 2 * (Fintype.card V : ℝ) - 3 := by
      have : 3 ≤ 2 * Fintype.card V := by omega
      rw [Nat.cast_sub this, Nat.cast_mul]
      norm_num
    rw [hcast]
    field_simp [hn_ne]
    ring
  refine ⟨hopt, huniq, hexp, ?_⟩
  rw [hopt, hexp]
  have hpos : (0 : ℝ) < 2 / (Fintype.card V : ℝ) := by
    have : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  linarith

end CanonicalGraphFamilies

end Papers.arxiv_2312_07644
