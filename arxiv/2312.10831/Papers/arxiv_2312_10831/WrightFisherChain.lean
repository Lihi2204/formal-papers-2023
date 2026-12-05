module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Braverman and Han L. Gan,
   "Steady-state Dirichlet approximation of the Wright-Fisher model using the prelimit generator
   comparison approach of Stein's method", arXiv:2312.10831 (v1), https://arxiv.org/abs/2312.10831.
   Original paper copyright (c) 2023 Anton Braverman and Han L. Gan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.Unichain
public import Papers.arxiv_2312_10831.MultinomialMoments
public import Papers.arxiv_2312_10831.SimplexDefs
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Multinomial.Marginal
import TauCeti.Probability.Kernel.Invariance

/-!
# Wright–Fisher Markov Chain, Stationary Law, Generator, and Step Moments

Formalizes the finite-population Wright–Fisher Markov chain with parent-independent mutation on
the discrete simplex grid $\nabla^K$, its unique stationary distribution, its discrete-time
generator, the one-step moment identities and third/fourth moment bounds, and the $K$-th
coordinate lower binomial tail bound from Anton Braverman and Han L. Gan, *Steady-state Dirichlet
approximation of the Wright-Fisher model using the prelimit generator comparison approach of
Stein's method* (`arXiv:2312.10831v1`, `Prelimit_WF.tex`). All
results are proved under standard Lean axioms.

## Main declarations

- **Mutation parameters and transition law** (`\label{eq:tp}`, `\label{ass:main}`): `mutTotal`,
  `dirichletMutProb`, `wfFullCoord`, `wfOffspringProb`, `wfOffspringSimplex`, `countsToSimplex`,
  `simplexToCounts`, `wfStepLaw`, `wfStepLaw_real_singleton`,
  `wfStepLaw_real_singleton_eq_factorial`.
- **Finite-state chain and unique stationary law**: `wfGridState`, `wfTransMatrix`,
  `isStochasticMatrix_wfTransMatrix`, `isIrreducible_wfTransMatrix`, `isUnichain_wfTransMatrix`,
  `isAperiodic_wfTransMatrix`, `wfGridKernel`, `isUnichain_wfGridKernel`,
  `isAperiodic_wfGridKernel`, `wfStationaryLaw`, `integral_wfStepLaw_wfStationaryLaw`,
  `eq_wfStationaryLaw_of_stationary`, `wfStepIterExp`, `wfStepIterExp_succ`.
- **Discrete Markov chain generator**: `wfGenerator`, `integral_wfGenerator_wfStationaryLaw`,
  `wfGenerator_congr_of_eqOn`.
- **One-step moments** (`\label{lem:moments}`): `wfBarCoord`, `wfDriftPoly`, `wfDiffPoly`,
  `wfStepMean`, `wfStepCov`, `wfStepThird`, `wfStepFourthAbs`, `wfStepMean_eq_wfDriftPoly`,
  `wfStepCov_eq_wfDiffPoly`, `abs_wfStepThird_le`, `exists_abs_wfStepThird_le`,
  `wfStepFourthAbs_le`.
- **$K$-th coordinate binomial tail bound** (`\label{lem:binomialprob}`):
  `wfStepLaw_last_le_div_prob_le`, `wfStepLaw_last_le_div_prob_le_of_pos`.

## Source correspondence

- `Prelimit_WF.tex` (`arXiv:2312.10831v1`): Section 1
  (eqs. (1.1), (1.3), irreducibility/aperiodicity/stationary law); Section 2.2
  (Definition 2.1); Appendix B (Lemma B.1, Lemma B.3).
-/

public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2312_10831

/-! ### Private helpers for `Fin K` splits and finite-support measures -/

private lemma sum_fin_split {M : Type*} [AddCommMonoid M] {K : ℕ} (hK : 1 ≤ K) (f : Fin K → M) :
    ∑ m : Fin K, f m = (∑ i : Fin (K - 1), f ⟨i.1, by omega⟩) + f ⟨K - 1, by omega⟩ := by
  let e : Fin ((K - 1) + 1) ≃ Fin K := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]; rfl

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (A : Set α) : (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma integrable_sum_smul_dirac {α ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset ι) (w : ι → ℝ≥0∞) (hw : ∀ i ∈ s, w i ≠ ⊤)
    (g : ι → α) (f : α → ℝ) : Integrable f (∑ i ∈ s, w i • Measure.dirac (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, integrable_add_measure]
    exact ⟨(integrable_dirac eNorm_lt_top).smul_measure (hw a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)⟩

private lemma integral_sum_smul_dirac {α ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset ι) (w : ι → ℝ≥0∞) (hw : ∀ i ∈ s, w i ≠ ⊤)
    (g : ι → α) (f : α → ℝ) :
    ∫ x, f x ∂(∑ i ∈ s, w i • Measure.dirac (g i)) = ∑ i ∈ s, (w i).toReal * f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Integrable f (w a • Measure.dirac (g a)) :=
      (integrable_dirac eNorm_lt_top).smul_measure (hw a (Finset.mem_insert_self a s))
    have h2 := integrable_sum_smul_dirac s w (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)) g f
    rw [Finset.sum_insert ha, integral_add_measure h1 h2, Finset.sum_insert ha,
      integral_smul_measure, integral_dirac, smul_eq_mul,
      ih fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)]

private lemma measure_eq_of_compl_eq_zero_of_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {s : Set α} (hs : s.Finite) {μ ν : Measure α}
    (hμ : μ sᶜ = 0) (hν : ν sᶜ = 0) (hpt : ∀ x ∈ s, μ {x} = ν {x}) : μ = ν := by
  ext A _
  have h1 : μ A = μ (A ∩ s) := by
    have h0 : μ (A \ s) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hμ
    simpa [h0] using (measure_inter_add_sdiff A hs.measurableSet (μ := μ)).symm
  have h2 : ν A = ν (A ∩ s) := by
    have h0 : ν (A \ s) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hν
    simpa [h0] using (measure_inter_add_sdiff A hs.measurableSet (μ := ν)).symm
  classical
  have hfin : (A ∩ s).Finite := hs.subset Set.inter_subset_right
  have hunion : A ∩ s = ⋃ x ∈ hfin.toFinset, ({x} : Set α) := by
    ext x; simp [Set.Finite.mem_toFinset]
  rw [h1, h2, hunion,
    measure_biUnion_finset (fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _),
    measure_biUnion_finset (fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _)]
  exact Finset.sum_congr rfl fun x hx ↦ hpt x (hfin.mem_toFinset.mp hx).2

private lemma measure_eq_sum_dirac_of_fintype {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ : Measure S) : μ = ∑ x : S, μ {x} • Measure.dirac x := by
  ext A _
  classical
  have hunion : A = ⋃ x ∈ (Finset.univ.filter (· ∈ A)), ({x} : Set S) := by ext x; simp
  conv_lhs => rw [hunion]
  rw [measure_biUnion_finset (fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ measurableSet_singleton _),
    finset_sum_measure_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by
    by_cases hx : x ∈ A <;> simp [hx, smul_apply, Measure.dirac_apply]

/-! ### Mutation parameters and Wright–Fisher offspring simplex -/

/-- Total parent-independent mutation probability $\Sigma = \sum_{m=1}^K p_m$. -/
def mutTotal {K : ℕ} (p : Fin K → ℝ) : ℝ := ∑ m : Fin K, p m
/-- Definitional equality for `mutTotal`. -/
theorem mutTotal_def {K : ℕ} (p : Fin K → ℝ) : mutTotal p = ∑ m : Fin K, p m := by rfl
/-- Total mutation probability of the zero vector is zero. -/
@[simp, grind =] theorem mutTotal_zero {K : ℕ} : mutTotal (0 : Fin K → ℝ) = 0 := by simp [mutTotal]
/-- Nonnegativity of `mutTotal` for nonnegative mutation probabilities. -/
theorem mutTotal_nonneg {K : ℕ} {p : Fin K → ℝ} (hp : ∀ m, 0 ≤ p m) : 0 ≤ mutTotal p :=
  Finset.sum_nonneg fun m _ ↦ hp m
/-- Each coordinate probability is bounded above by the total mutation probability. -/
theorem apply_le_mutTotal {K : ℕ} {p : Fin K → ℝ} (hp : ∀ m, 0 ≤ p m) (m : Fin K) :
    p m ≤ mutTotal p := Finset.single_le_sum (fun j _ ↦ hp j) (Finset.mem_univ m)

/-- For $K \ge 2$ and strictly positive mutation probabilities, $\Sigma - p_m > 0$. -/
theorem mutTotal_sub_pos {K : ℕ} (hK : 2 ≤ K) {p : Fin K → ℝ} (hp : ∀ m, 0 < p m) (m : Fin K) :
    0 < mutTotal p - p m := by
  have hne : ∃ j : Fin K, j ≠ m := by
    by_cases hm : m.1 = 0
    · exact ⟨⟨1, by omega⟩, fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
  obtain ⟨j, hjm⟩ := hne
  have hsum : p j + p m ≤ mutTotal p := by
    rw [mutTotal_def, ← Finset.sum_pair hjm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ ↦ (hp r).le
  linarith [hp j]

/-- Dirichlet-scaled mutation probabilities $p_m = \beta_m / (2 N)$. -/
def dirichletMutProb {K : ℕ} (β : Fin K → ℝ) (N : ℕ) : Fin K → ℝ := fun m ↦ β m / (2 * (N : ℝ))
/-- Definitional equality for `dirichletMutProb`. -/
theorem dirichletMutProb_def {K : ℕ} (β : Fin K → ℝ) (N : ℕ) :
    dirichletMutProb β N = fun m ↦ β m / (2 * (N : ℝ)) := by rfl
/-- Evaluation of `dirichletMutProb`. -/
@[simp, grind =] theorem dirichletMutProb_apply {K : ℕ} (β : Fin K → ℝ) (N : ℕ) (m : Fin K) :
    dirichletMutProb β N m = β m / (2 * (N : ℝ)) := by rfl
/-- Total mutation probability under the Dirichlet scaling $p_m = \beta_m / (2 N)$. -/
@[simp, grind =] theorem mutTotal_dirichletMutProb {K : ℕ} (β : Fin K → ℝ) (N : ℕ) :
    mutTotal (dirichletMutProb β N) = (∑ m : Fin K, β m) / (2 * (N : ℝ)) := by
  simp [mutTotal_def, dirichletMutProb_apply, Finset.sum_div]

/-- Full $K$-coordinate allele frequency vector extending $\bm{u} \in \mathbb{R}^{K-1}$ by
$u_K = 1 - \sum_{i=1}^{K-1} u_i$. -/
def wfFullCoord {K : ℕ} (u : Fin (K - 1) → ℝ) (m : Fin K) : ℝ :=
  if hm : m.1 < K - 1 then u ⟨m.1, hm⟩ else 1 - ∑ i : Fin (K - 1), u i
/-- Definitional equality for `wfFullCoord`. -/
theorem wfFullCoord_def {K : ℕ} (u : Fin (K - 1) → ℝ) (m : Fin K) :
    wfFullCoord u m =
      if hm : m.1 < K - 1 then u ⟨m.1, hm⟩ else 1 - ∑ i : Fin (K - 1), u i := by rfl
/-- Evaluation of `wfFullCoord` on the first $K - 1$ coordinates. -/
theorem wfFullCoord_of_lt {K : ℕ} (u : Fin (K - 1) → ℝ) {m : Fin K} (hm : m.1 < K - 1) :
    wfFullCoord u m = u ⟨m.1, hm⟩ := dite_eq_left hm
/-- Evaluation of `wfFullCoord` at an embedded index `⟨i.1, _⟩`. -/
@[simp, grind =] theorem wfFullCoord_castSucc {K : ℕ} (u : Fin (K - 1) → ℝ) (i : Fin (K - 1)) :
    wfFullCoord u ⟨i.1, by omega⟩ = u i := dite_eq_left i.2
/-- Evaluation of `wfFullCoord` at the final $K$-th coordinate. -/
@[simp, grind =] theorem wfFullCoord_last {K : ℕ} (hK : 1 ≤ K) (u : Fin (K - 1) → ℝ) :
    wfFullCoord u ⟨K - 1, by omega⟩ = 1 - ∑ i : Fin (K - 1), u i := dite_eq_right (Nat.lt_irrefl _)

/-- Nonnegativity of `wfFullCoord` on the closed simplex. -/
theorem wfFullCoord_nonneg {K : ℕ} {u : Fin (K - 1) → ℝ} (hu : u ∈ closedSimplex (K - 1))
    (m : Fin K) : 0 ≤ wfFullCoord u m := by
  have hu' := mem_closedSimplex_iff.mp hu
  rw [wfFullCoord_def]; split_ifs with hm
  · exact hu'.1 ⟨m.1, hm⟩
  · exact sub_nonneg.mpr hu'.2

/-- Upper bound `wfFullCoord u m ≤ 1` on the closed simplex. -/
theorem wfFullCoord_le_one {K : ℕ} {u : Fin (K - 1) → ℝ} (hu : u ∈ closedSimplex (K - 1))
    (m : Fin K) : wfFullCoord u m ≤ 1 := by
  have hu' := mem_closedSimplex_iff.mp hu
  rw [wfFullCoord_def]; split_ifs with hm
  · exact (Finset.single_le_sum (fun j _ ↦ hu'.1 j) (Finset.mem_univ ⟨m.1, hm⟩)).trans hu'.2
  · have hsum : 0 ≤ ∑ j : Fin (K - 1), u j := Finset.sum_nonneg fun j _ ↦ hu'.1 j
    linarith

/-- The $K$ full coordinates of any vector in $\mathbb{R}^{K-1}$ sum to $1$ when $K \ge 1$. -/
theorem sum_wfFullCoord {K : ℕ} (hK : 1 ≤ K) (u : Fin (K - 1) → ℝ) :
    ∑ m : Fin K, wfFullCoord u m = 1 := by rw [sum_fin_split hK, wfFullCoord_last hK]; simp

/-- One-step offspring allele probability $u_m (1 - \Sigma) + p_m$ under parent-independent
mutation. -/
def wfOffspringProb {K : ℕ} (p : Fin K → ℝ) (u : Fin (K - 1) → ℝ) (m : Fin K) : ℝ :=
  wfFullCoord u m * (1 - mutTotal p) + p m
/-- Definitional equality for `wfOffspringProb`. -/
theorem wfOffspringProb_def {K : ℕ} (p : Fin K → ℝ) (u : Fin (K - 1) → ℝ) :
    wfOffspringProb p u = fun m ↦ wfFullCoord u m * (1 - mutTotal p) + p m := by rfl
/-- Pointwise formula for `wfOffspringProb`. -/
@[simp, grind =] theorem wfOffspringProb_apply {K : ℕ} (p : Fin K → ℝ) (u : Fin (K - 1) → ℝ)
    (m : Fin K) : wfOffspringProb p u m = wfFullCoord u m * (1 - mutTotal p) + p m := by rfl
/-- Offspring probabilities are nonnegative on the closed simplex. -/
theorem wfOffspringProb_nonneg {K : ℕ} {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m)
    (hp_sum : mutTotal p ≤ 1) {u : Fin (K - 1) → ℝ} (hu : u ∈ closedSimplex (K - 1)) (m : Fin K) :
    0 ≤ wfOffspringProb p u m :=
  add_nonneg (mul_nonneg (wfFullCoord_nonneg hu m) (sub_nonneg.mpr hp_sum)) (hp_nonneg m)
/-- Offspring probabilities are strictly positive on the closed simplex when every $p_m > 0$. -/
theorem wfOffspringProb_pos {K : ℕ} {p : Fin K → ℝ} (hp_pos : ∀ m, 0 < p m)
    (hp_sum : mutTotal p ≤ 1) {u : Fin (K - 1) → ℝ} (hu : u ∈ closedSimplex (K - 1)) (m : Fin K) :
    0 < wfOffspringProb p u m :=
  add_pos_of_nonneg_of_pos (mul_nonneg (wfFullCoord_nonneg hu m) (sub_nonneg.mpr hp_sum)) (hp_pos m)
/-- The $K$ offspring probabilities sum to $1$ when $K \ge 1$. -/
theorem sum_wfOffspringProb {K : ℕ} (hK : 1 ≤ K) (p : Fin K → ℝ) (u : Fin (K - 1) → ℝ) :
    ∑ m : Fin K, wfOffspringProb p u m = 1 := by
  simp only [wfOffspringProb_apply, Finset.sum_add_distrib, ← Finset.sum_mul, sum_wfFullCoord hK,
    one_mul, ← mutTotal_def]; ring

/-- Offspring probability vector as a canonical element of `Convexity.StdSimplex ℝ≥0 (Fin K)`,
totalized outside the closed simplex by falling back to the origin. -/
def wfOffspringSimplex {K : ℕ} (hK : 1 ≤ K) {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m)
    (hp_sum : mutTotal p ≤ 1) (u : Fin (K - 1) → ℝ) : StdSimplex ℝ≥0 (Fin K) :=
  let v : Fin (K - 1) → ℝ := @ite _ (u ∈ closedSimplex (K - 1)) (Classical.propDecidable _) u 0
  have hv : v ∈ closedSimplex (K - 1) := by
    by_cases hu : u ∈ closedSimplex (K - 1)
    · simp [v, hu]
    · simp [v, hu]
  { weights := Finsupp.equivFunOnFinite.symm fun m ↦ Real.toNNReal (wfOffspringProb p v m)
    nonneg := fun _ ↦ bot_le
    total := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      apply NNReal.coe_injective; rw [NNReal.coe_sum, NNReal.coe_one]
      rw [Finset.sum_congr rfl fun m _ ↦ by
        change (Real.toNNReal (wfOffspringProb p v m) : ℝ) = wfOffspringProb p v m
        exact Real.coe_toNNReal _ (wfOffspringProb_nonneg hp_nonneg hp_sum hv m)]
      exact sum_wfOffspringProb hK p v }

/-- Definitional equality for the weights of `wfOffspringSimplex`. -/
theorem wfOffspringSimplex_weights_def {K : ℕ} (hK : 1 ≤ K) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (u : Fin (K - 1) → ℝ) (m : Fin K) :
    (wfOffspringSimplex hK hp_nonneg hp_sum u).weights m =
      Real.toNNReal (wfOffspringProb p
        (@ite _ (u ∈ closedSimplex (K - 1)) (Classical.propDecidable _) u 0) m) := by rfl

/-- On the closed simplex, the real weights of `wfOffspringSimplex` equal `wfOffspringProb`. -/
@[simp, grind =] theorem wfOffspringSimplex_weights_of_mem {K : ℕ} (hK : 1 ≤ K) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) {u : Fin (K - 1) → ℝ}
    (hu : u ∈ closedSimplex (K - 1)) (m : Fin K) :
    ((wfOffspringSimplex hK hp_nonneg hp_sum u).weights m : ℝ) = wfOffspringProb p u m := by
  rw [wfOffspringSimplex_weights_def, ite_eq_left hu,
    Real.coe_toNNReal _ (wfOffspringProb_nonneg hp_nonneg hp_sum hu m)]

/-- Maps a $K$-category count vector to its $(K-1)$-dimensional normalized frequency vector
$(c_1 / N, \dots, c_{K-1} / N)$. -/
def countsToSimplex (K N : ℕ) (c : Fin K → ℕ) : Fin (K - 1) → ℝ :=
  fun i ↦ (c ⟨i.1, by omega⟩ : ℝ) / (N : ℝ)
/-- Definitional equality for `countsToSimplex`. -/
theorem countsToSimplex_def (K N : ℕ) (c : Fin K → ℕ) :
    countsToSimplex K N c = fun i ↦ (c ⟨i.1, by omega⟩ : ℝ) / (N : ℝ) := by rfl
/-- Coordinatewise evaluation of `countsToSimplex`. -/
@[simp, grind =] theorem countsToSimplex_apply (K N : ℕ) (c : Fin K → ℕ) (i : Fin (K - 1)) :
    countsToSimplex K N c i = (c ⟨i.1, by omega⟩ : ℝ) / (N : ℝ) := by rfl
/-- Measurability of `countsToSimplex`. -/
theorem measurable_countsToSimplex (K N : ℕ) : Measurable (countsToSimplex K N) :=
  measurable_of_countable _

/-- Normalized count vectors summing to $N > 0$ lie in $\nabla^K$. -/
theorem countsToSimplex_mem_wfSimplexGrid {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {c : Fin K → ℕ}
    (hc : ∑ m : Fin K, c m = N) : countsToSimplex K N c ∈ wfSimplexGrid K N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [mem_wfSimplexGrid_iff, mem_closedSimplex_iff]
  refine ⟨⟨fun i ↦ by simp only [countsToSimplex_apply]; positivity, ?_⟩, ?_⟩
  · have hsum_le : ∑ i : Fin (K - 1), c ⟨i.1, by omega⟩ ≤ N := by
      rw [← hc, sum_fin_split hK]; exact Nat.le_add_right _ _
    simp only [countsToSimplex_apply, ← Finset.sum_div]
    rw [div_le_one hNpos]; exact_mod_cast hsum_le
  · refine mem_scaledGrid_iff.mpr ⟨fun i ↦ (c ⟨i.1, by omega⟩ : ℤ), ?_⟩
    ext i; simp [gridPoint_apply, countsToSimplex_apply, div_eq_inv_mul]

/-- Recovers the $K$-category integer count vector from a point in $\nabla^K$. -/
def simplexToCounts (K N : ℕ) (y : Fin (K - 1) → ℝ) : Fin K → ℕ :=
  fun m ↦ if hm : m.1 < K - 1 then ⌊(N : ℝ) * y ⟨m.1, hm⟩⌋₊
    else N - ∑ i : Fin (K - 1), ⌊(N : ℝ) * y i⌋₊
/-- Definitional equality for `simplexToCounts`. -/
theorem simplexToCounts_def (K N : ℕ) (y : Fin (K - 1) → ℝ) :
    simplexToCounts K N y = fun m ↦ if hm : m.1 < K - 1 then ⌊(N : ℝ) * y ⟨m.1, hm⟩⌋₊
      else N - ∑ i : Fin (K - 1), ⌊(N : ℝ) * y i⌋₊ := by rfl
/-- Evaluation of `simplexToCounts` at coordinate `m`. -/
@[simp, grind =] theorem simplexToCounts_apply (K N : ℕ) (y : Fin (K - 1) → ℝ) (m : Fin K) :
    simplexToCounts K N y m = if hm : m.1 < K - 1 then ⌊(N : ℝ) * y ⟨m.1, hm⟩⌋₊
      else N - ∑ i : Fin (K - 1), ⌊(N : ℝ) * y i⌋₊ := by rfl

/-- On $\nabla^K$ with $N > 0$, `simplexToCounts K N y` casts to $N \cdot \mathrm{wfFullCoord}(y)$
in every coordinate. -/
theorem cast_simplexToCounts_of_mem {K N : ℕ} (hN : 0 < N) {y : Fin (K - 1) → ℝ}
    (hy : y ∈ wfSimplexGrid K N) (m : Fin K) :
    (simplexToCounts K N y m : ℝ) = (N : ℝ) * wfFullCoord y m := by
  have hy' := mem_wfSimplexGrid_iff.mp hy
  have hys := mem_closedSimplex_iff.mp hy'.1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  obtain ⟨k, hk⟩ := mem_scaledGrid_iff.mp hy'.2
  have hinit (i : Fin (K - 1)) : (⌊(N : ℝ) * y i⌋₊ : ℝ) = (N : ℝ) * y i := by
    have hyi : y i = (1 / (N : ℝ)) * (k i : ℝ) := by
      simpa [gridPoint_apply] using congrFun hk.symm i
    have hk0 : 0 ≤ k i := by
      exact_mod_cast nonneg_of_mul_nonneg_right (hyi ▸ hys.1 i) (one_div_pos.mpr hNpos)
    have hNy : (N : ℝ) * y i = ((k i).toNat : ℝ) := by
      rw [hyi]; field_simp [hNne]; exact_mod_cast (Int.toNat_of_nonneg hk0).symm
    rw [hNy, Nat.floor_natCast]
  rw [simplexToCounts_apply, wfFullCoord_def]; split_ifs with hm
  · exact hinit ⟨m.1, hm⟩
  · have hsum_le : ∑ i : Fin (K - 1), ⌊(N : ℝ) * y i⌋₊ ≤ N := by
      have hcast : ((∑ i : Fin (K - 1), ⌊(N : ℝ) * y i⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) := by
        rw [Nat.cast_sum, Finset.sum_congr rfl fun i _ ↦ hinit i, ← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left hys.2 hNpos.le).trans_eq (mul_one _)
      exact_mod_cast hcast
    rw [Nat.cast_sub hsum_le, Nat.cast_sum, Finset.sum_congr rfl fun i _ ↦ hinit i,
      ← Finset.mul_sum]; ring

/-- The integer counts recovered by `simplexToCounts` from a grid point sum to $N$. -/
theorem sum_simplexToCounts_of_mem {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {y : Fin (K - 1) → ℝ}
    (hy : y ∈ wfSimplexGrid K N) : ∑ m : Fin K, simplexToCounts K N y m = N := by
  have hcast : ((∑ m : Fin K, simplexToCounts K N y m : ℕ) : ℝ) = (N : ℝ) := by
    rw [Nat.cast_sum, Finset.sum_congr rfl fun m _ ↦ cast_simplexToCounts_of_mem hN hy m,
      ← Finset.mul_sum, sum_wfFullCoord hK, mul_one]
  exact_mod_cast hcast

/-- For count vectors summing to $N > 0$, `countsToSimplex K N c = y` characterizes
`c = simplexToCounts K N y`. -/
theorem countsToSimplex_eq_iff {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {c : Fin K → ℕ}
    (hc : ∑ m : Fin K, c m = N) {y : Fin (K - 1) → ℝ} (hy : y ∈ wfSimplexGrid K N) :
    countsToSimplex K N c = y ↔ c = simplexToCounts K N y := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  constructor
  · intro hcy; ext m
    have hinit (i : Fin (K - 1)) : c ⟨i.1, by omega⟩ = ⌊(N : ℝ) * y i⌋₊ := by
      have hi := congrFun hcy i; simp only [countsToSimplex_apply] at hi
      have hNy : (N : ℝ) * y i = (c ⟨i.1, by omega⟩ : ℝ) := by rw [← hi]; field_simp [hNne]
      rw [hNy, Nat.floor_natCast]
    rw [simplexToCounts_apply]; split_ifs with hm
    · exact hinit ⟨m.1, hm⟩
    · have hm_val : m.1 = K - 1 := by have := m.2; omega
      have hc' := hc; rw [sum_fin_split hK] at hc'
      have hlast : c m = c ⟨K - 1, by omega⟩ := congrArg c (Fin.ext hm_val)
      have hsum : ∑ i : Fin (K - 1), c ⟨i.1, by omega⟩ = ∑ i : Fin (K - 1), ⌊(N : ℝ) * y i⌋₊ :=
        Finset.sum_congr rfl fun i _ ↦ hinit i
      omega
  · rintro rfl; ext i
    rw [countsToSimplex_apply, cast_simplexToCounts_of_mem hN hy, wfFullCoord_castSucc]
    field_simp [hNne]

/-- One-step transition law of the rescaled Wright–Fisher Markov chain on $\mathbb{R}^{K-1}$,
defined as the pushforward of `multinomialMeasure` by `countsToSimplex K N`. -/
def wfStepLaw {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m)
    (hp_sum : mutTotal p ≤ 1) (u : Fin (K - 1) → ℝ) : Measure (Fin (K - 1) → ℝ) :=
  (multinomialMeasure N (wfOffspringSimplex hK hp_nonneg hp_sum u)).map (countsToSimplex K N)
/-- Definitional equality for `wfStepLaw`. -/
theorem wfStepLaw_def {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m)
    (hp_sum : mutTotal p ≤ 1) (u : Fin (K - 1) → ℝ) :
    wfStepLaw hK N hp_nonneg hp_sum u =
      (multinomialMeasure N (wfOffspringSimplex hK hp_nonneg hp_sum u)).map
        (countsToSimplex K N) := by rfl

/-- The one-step Wright–Fisher transition law is a probability measure. -/
theorem isProbabilityMeasure_wfStepLaw {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (u : Fin (K - 1) → ℝ) :
    IsProbabilityMeasure (wfStepLaw hK N hp_nonneg hp_sum u) := by
  let _ := isProbabilityMeasure_multinomialMeasure N (wfOffspringSimplex hK hp_nonneg hp_sum u)
  exact (Measure.isProbabilityMeasure_map_iff (measurable_countsToSimplex K N).aemeasurable).mpr
    inferInstance

/-- Every real-valued function on $\mathbb{R}^{K-1}$ is integrable with respect to `wfStepLaw`. -/
theorem integrable_wfStepLaw {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m)
    (hp_sum : mutTotal p ≤ 1) (u : Fin (K - 1) → ℝ) (f : (Fin (K - 1) → ℝ) → ℝ) :
    Integrable f (wfStepLaw hK N hp_nonneg hp_sum u) := by
  rw [wfStepLaw_def, multinomialMeasure_def,
    Measure.map_finset_sum (measurable_countsToSimplex K N).aemeasurable]
  rw [Finset.sum_congr rfl fun c _ ↦ by
    rw [Measure.map_smul _ (measurable_countsToSimplex K N).aemeasurable,
      Measure.map_dirac' (measurable_countsToSimplex K N)]]
  exact integrable_sum_smul_dirac _ _ (fun _ _ ↦ multinomialWeight_ne_top _ _) _ f

/-- Change-of-variables formula expressing expectations under `wfStepLaw` directly as expectations
under `multinomialMeasure`. -/
theorem integral_wfStepLaw {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m)
    (hp_sum : mutTotal p ≤ 1) (u : Fin (K - 1) → ℝ) (f : (Fin (K - 1) → ℝ) → ℝ) :
    ∫ y, f y ∂wfStepLaw hK N hp_nonneg hp_sum u =
      ∫ c, f (countsToSimplex K N c)
        ∂multinomialMeasure N (wfOffspringSimplex hK hp_nonneg hp_sum u) := by
  rw [wfStepLaw_def, multinomialMeasure_def,
    Measure.map_finset_sum (measurable_countsToSimplex K N).aemeasurable]
  rw [Finset.sum_congr rfl fun c _ ↦ by
    rw [Measure.map_smul _ (measurable_countsToSimplex K N).aemeasurable,
      Measure.map_dirac' (measurable_countsToSimplex K N)]]
  rw [integral_sum_smul_dirac _ _ (fun _ _ ↦ multinomialWeight_ne_top _ _) _ f,
    ← multinomialMeasure_def, integral_multinomialMeasure]
  exact Finset.sum_congr (by congr!) fun c _ ↦ by rw [multinomialWeight_toReal, smul_eq_mul]

/-- For $N > 0$, `wfStepLaw` assigns zero mass to the complement of $\nabla^K$. -/
theorem wfStepLaw_compl_wfSimplexGrid {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (u : Fin (K - 1) → ℝ) :
    wfStepLaw hK N hp_nonneg hp_sum u (wfSimplexGrid K N)ᶜ = 0 := by
  let q := wfOffspringSimplex hK hp_nonneg hp_sum u
  let _ := isProbabilityMeasure_multinomialMeasure N q
  rw [wfStepLaw_def, Measure.map_apply (measurable_countsToSimplex K N)
    (finite_wfSimplexGrid hN).measurableSet.compl]
  have hsub : countsToSimplex K N ⁻¹' (wfSimplexGrid K N)ᶜ ⊆ {c : Fin K → ℕ | ∑ m, c m = N}ᶜ :=
    fun _ hc hsum ↦ hc (countsToSimplex_mem_wfSimplexGrid hK hN hsum)
  have hcompl : multinomialMeasure N q {c : Fin K → ℕ | ∑ m, c m = N}ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff MeasurableSet.of_discrete]; exact multinomialMeasure_sum_eq N q
  exact measure_mono_null hsub hcompl

/-- Exact multinomial transition probability formula for `wfStepLaw` on $\nabla^K$. -/
theorem wfStepLaw_real_singleton {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) {u y : Fin (K - 1) → ℝ}
    (hu : u ∈ closedSimplex (K - 1)) (hy : y ∈ wfSimplexGrid K N) :
    (wfStepLaw hK N hp_nonneg hp_sum u {y}).toReal =
      (Nat.multinomial Finset.univ (simplexToCounts K N y) : ℝ) *
        ∏ m : Fin K, wfOffspringProb p u m ^ (simplexToCounts K N y m) := by
  let q := wfOffspringSimplex hK hp_nonneg hp_sum u
  let _ := isProbabilityMeasure_multinomialMeasure N q
  have hmeas : wfStepLaw hK N hp_nonneg hp_sum u {y} =
      multinomialMeasure N q {simplexToCounts K N y} := by
    rw [wfStepLaw_def,
      Measure.map_apply (measurable_countsToSimplex K N) (measurableSet_singleton y)]
    have hfull : ∀ᵐ c ∂multinomialMeasure N q, ∑ m : Fin K, c m = N := by
      rw [ae_iff]
      change multinomialMeasure N q {c : Fin K → ℕ | ∑ m, c m = N}ᶜ = 0
      rw [prob_compl_eq_zero_iff MeasurableSet.of_discrete]; exact multinomialMeasure_sum_eq N q
    exact measure_congr (by filter_upwards [hfull] with c hc
                            exact countsToSimplex_eq_iff hK hN hc hy)
  rw [hmeas, multinomialMeasure_singleton, ite_eq_left (sum_simplexToCounts_of_mem hK hN hy),
    multinomialWeight_toReal, multinomialWeightReal_def]
  congr 1
  exact Finset.prod_congr rfl fun m _ ↦ by
    rw [wfOffspringSimplex_weights_of_mem hK hp_nonneg hp_sum hu m]

/-- Factorial form of the multinomial transition probability formula for `wfStepLaw` on $\nabla^K$.
-/
theorem wfStepLaw_real_singleton_eq_factorial {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) {u y : Fin (K - 1) → ℝ}
    (hu : u ∈ closedSimplex (K - 1)) (hy : y ∈ wfSimplexGrid K N) :
    (wfStepLaw hK N hp_nonneg hp_sum u {y}).toReal =
      ((N.factorial : ℝ) / ∏ m : Fin K, ((simplexToCounts K N y m).factorial : ℝ)) *
        ∏ m : Fin K, wfOffspringProb p u m ^ (simplexToCounts K N y m) := by
  rw [wfStepLaw_real_singleton hK hN hp_nonneg hp_sum hu hy]; congr 1
  have hfac := Nat.multinomial_spec Finset.univ (simplexToCounts K N y)
  rw [sum_simplexToCounts_of_mem hK hN hy, mul_comm] at hfac
  have hpos : (∏ m : Fin K, ((simplexToCounts K N y m).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eq_div_iff hpos]; exact_mod_cast hfac

/-! ### Finite-state Markov chain on `wfGridState`, kernel, and unique stationary law -/

/-- The finite state space $\nabla^K$ of the Wright–Fisher chain as a subtype of
$\mathbb{R}^{K-1}$. -/
abbrev wfGridState (K N : ℕ) : Type := ↥(wfSimplexGrid K N)

/-- Finiteness of the Wright–Fisher simplex grid $\nabla^K$ for every $K, N \in \mathbb{N}$. -/
theorem finite_wfSimplexGrid_all (K N : ℕ) : (wfSimplexGrid K N).Finite := by
  by_cases hN : 0 < N
  · exact finite_wfSimplexGrid hN
  · obtain rfl : N = 0 := Nat.eq_zero_of_not_pos hN
    refine (Set.finite_singleton (0 : Fin (K - 1) → ℝ)).subset fun u hu ↦ ?_
    obtain ⟨k, rfl⟩ := mem_scaledGrid_iff.mp (mem_wfSimplexGrid_iff.mp hu).2
    ext i; simp [gridPoint_apply]

/-- Canonical `Finite` instance on `wfGridState K N`. -/
instance instFiniteWfGridState (K N : ℕ) : Finite (wfGridState K N) :=
  (finite_wfSimplexGrid_all K N).to_subtype
/-- Canonical `Fintype` instance on `wfGridState K N`. -/
instance instFintypeWfGridState (K N : ℕ) : Fintype (wfGridState K N) :=
  (finite_wfSimplexGrid_all K N).fintype
/-- Canonical `Nonempty` instance on `wfGridState K N`. -/
instance instNonemptyWfGridState (K N : ℕ) : Nonempty (wfGridState K N) :=
  ⟨⟨0, zero_mem_wfSimplexGrid K N⟩⟩
/-- Canonical `DecidableEq` instance on `wfGridState K N`. -/
instance instDecidableEqWfGridState (K N : ℕ) : DecidableEq (wfGridState K N) :=
  Classical.decEq _

/-- Finite-state transition matrix $P_{\bm{u}}(\bm{y})$ of the Wright–Fisher chain on $\nabla^K$.
-/
def wfTransMatrix {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m)
    (hp_sum : mutTotal p ≤ 1) : Matrix (wfGridState K N) (wfGridState K N) ℝ :=
  Matrix.of fun u y ↦ (wfStepLaw hK N hp_nonneg hp_sum u.1 {y.1}).toReal
/-- Definitional equality for `wfTransMatrix`. -/
theorem wfTransMatrix_def {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m)
    (hp_sum : mutTotal p ≤ 1) :
    wfTransMatrix hK N hp_nonneg hp_sum =
      Matrix.of fun u y ↦ (wfStepLaw hK N hp_nonneg hp_sum u.1 {y.1}).toReal := by rfl
/-- Entrywise evaluation of `wfTransMatrix`. -/
@[simp, grind =] theorem wfTransMatrix_apply {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (u y : wfGridState K N) :
    wfTransMatrix hK N hp_nonneg hp_sum u y = (wfStepLaw hK N hp_nonneg hp_sum u.1 {y.1}).toReal :=
  by rfl

/-- For $N > 0$, `wfTransMatrix` is a row-stochastic matrix. -/
theorem isStochasticMatrix_wfTransMatrix {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) :
    IsStochasticMatrix (wfTransMatrix hK N hp_nonneg hp_sum) := by
  refine ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun u ↦ ?_⟩
  let _ := isProbabilityMeasure_wfStepLaw hK N hp_nonneg hp_sum u.1
  simp only [wfTransMatrix_apply]
  rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  have hunion :
      wfSimplexGrid K N = ⋃ y ∈ (Finset.univ : Finset (wfGridState K N)), ({y.1} : Set _) := by
    ext x; simp only [Set.mem_iUnion, Finset.mem_univ, exists_const, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
  rw [← measure_biUnion_finset
      (fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr (fun h ↦ hab (Subtype.ext h)))
      (fun _ _ ↦ measurableSet_singleton _), ← hunion]
  have hsplit := measure_add_measure_compl (finite_wfSimplexGrid hN).measurableSet
    (μ := wfStepLaw hK N hp_nonneg hp_sum u.1)
  rw [wfStepLaw_compl_wfSimplexGrid hK hN hp_nonneg hp_sum u.1, add_zero, measure_univ] at hsplit
  rw [hsplit, ENNReal.toReal_one]

/-- When every $p_m > 0$, every entry of `wfTransMatrix` is strictly positive in one step. -/
theorem wfTransMatrix_pos {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) (u y : wfGridState K N) :
    0 < wfTransMatrix hK N (fun m ↦ (hp_pos m).le) hp_sum u y := by
  have hu_simp : u.1 ∈ closedSimplex (K - 1) := (mem_wfSimplexGrid_iff.mp u.2).1
  rw [wfTransMatrix_apply,
    wfStepLaw_real_singleton_eq_factorial hK hN (fun m ↦ (hp_pos m).le) hp_sum hu_simp y.2]
  exact mul_pos
    (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos N))
      (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)))
    (Finset.prod_pos fun m _ ↦ pow_pos (wfOffspringProb_pos hp_pos hp_sum hu_simp m) _)

/-- Irreducibility of `wfTransMatrix` under strictly positive mutation probabilities. -/
theorem isIrreducible_wfTransMatrix {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) :
    (wfTransMatrix hK N (fun m ↦ (hp_pos m).le) hp_sum).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos
    (fun u y ↦ (wfTransMatrix_pos hK hN hp_pos hp_sum u y).le)]
  exact fun u y ↦ ⟨1, one_pos, by simpa using wfTransMatrix_pos hK hN hp_pos hp_sum u y⟩

/-- Unichain property of `wfTransMatrix` under strictly positive mutation probabilities. -/
theorem isUnichain_wfTransMatrix {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) :
    (wfTransMatrix hK N (fun m ↦ (hp_pos m).le) hp_sum).IsUnichain :=
  (isIrreducible_wfTransMatrix hK hN hp_pos hp_sum).isUnichain
    (isStochasticMatrix_wfTransMatrix hK hN (fun m ↦ (hp_pos m).le) hp_sum)

/-- Aperiodicity of `wfTransMatrix` under strictly positive mutation probabilities. -/
theorem isAperiodic_wfTransMatrix {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) :
    (wfTransMatrix hK N (fun m ↦ (hp_pos m).le) hp_sum).IsAperiodic := by
  set P := wfTransMatrix hK N (fun m ↦ (hp_pos m).le) hp_sum
  have hPpos : ∀ u y, 0 < P u y := wfTransMatrix_pos hK hN hp_pos hp_sum
  have hpow_pos : ∀ k : ℕ, 1 ≤ k → ∀ u y, 0 < (P ^ k) u y := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      intro u y; rcases Nat.eq_zero_or_pos k with rfl | hkp
      · simpa using hPpos u y
      · rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_pos (fun z _ ↦ mul_pos (ih hkp u z) (hPpos z y)) Finset.univ_nonempty
  exact fun x ↦ ⟨1, fun k hk ↦ hpow_pos k hk x x⟩

/-- The finite-state Wright–Fisher Markov kernel on `wfGridState K N`. -/
def wfGridKernel {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m)
    (hp_sum : mutTotal p ≤ 1) : Kernel (wfGridState K N) (wfGridState K N) :=
  Matrix.rowStochastic.toKernel
    (IsStochasticMatrix.toRowStochastic (isStochasticMatrix_wfTransMatrix hK hN hp_nonneg hp_sum))
/-- Definitional equality for `wfGridKernel`. -/
theorem wfGridKernel_def {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) :
    wfGridKernel hK hN hp_nonneg hp_sum = Matrix.rowStochastic.toKernel
      (IsStochasticMatrix.toRowStochastic
        (isStochasticMatrix_wfTransMatrix hK hN hp_nonneg hp_sum)) := by rfl
/-- `wfGridKernel` is a Markov kernel. -/
instance instIsMarkovKernelWfGridKernel {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) :
    IsMarkovKernel (wfGridKernel hK hN hp_nonneg hp_sum) := by rw [wfGridKernel_def]; infer_instance

/-- Singleton transition probabilities of `wfGridKernel` match `wfStepLaw`. -/
@[simp, grind =] theorem wfGridKernel_apply_singleton {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N)
    {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1)
    (u y : wfGridState K N) :
    wfGridKernel hK hN hp_nonneg hp_sum u {y} = wfStepLaw hK N hp_nonneg hp_sum u.1 {y.1} := by
  let _ := isProbabilityMeasure_wfStepLaw hK N hp_nonneg hp_sum u.1
  rw [wfGridKernel_def, Matrix.rowStochastic.toKernel_apply_singleton,
    IsStochasticMatrix.toRowStochastic_def]
  simp only [Matrix.of_apply, wfTransMatrix_apply]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- Pushing `wfGridKernel` forward along `Subtype.val` recovers `wfStepLaw`. -/
theorem map_val_wfGridKernel {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (u : wfGridState K N) :
    (wfGridKernel hK hN hp_nonneg hp_sum u).map Subtype.val =
      wfStepLaw hK N hp_nonneg hp_sum u.1 := by
  refine measure_eq_of_compl_eq_zero_of_singleton (finite_wfSimplexGrid hN) ?_
    (wfStepLaw_compl_wfSimplexGrid hK hN hp_nonneg hp_sum u.1) ?_
  · rw [Measure.map_apply measurable_subtype_coe (finite_wfSimplexGrid hN).measurableSet.compl]
    have h0 : Subtype.val ⁻¹' (wfSimplexGrid K N)ᶜ = (∅ : Set (wfGridState K N)) := by ext y; simp
    rw [h0, measure_empty]
  · intro x hx
    rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton x)]
    have hpre :
        Subtype.val ⁻¹' ({x} : Set (Fin (K - 1) → ℝ)) = ({⟨x, hx⟩} : Set (wfGridState K N)) := by
      ext y; simp [Subtype.ext_iff]
    rw [hpre, wfGridKernel_apply_singleton]

/-- Expectation under `wfGridKernel` coincides with expectation under `wfStepLaw`. -/
theorem integral_wfGridKernel {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (u : wfGridState K N)
    (f : (Fin (K - 1) → ℝ) → ℝ) :
    ∫ y, f y.1 ∂wfGridKernel hK hN hp_nonneg hp_sum u =
      ∫ y, f y ∂wfStepLaw hK N hp_nonneg hp_sum u.1 := by
  rw [← map_val_wfGridKernel hK hN hp_nonneg hp_sum u]
  set μ := wfGridKernel hK hN hp_nonneg hp_sum u
  conv_lhs => rw [measure_eq_sum_dirac_of_fintype μ]
  conv_rhs => rw [measure_eq_sum_dirac_of_fintype μ,
    Measure.map_finset_sum measurable_subtype_coe.aemeasurable]
  have hmap : ∑ x : wfGridState K N, (μ {x} • Measure.dirac x).map Subtype.val =
      ∑ x : wfGridState K N, μ {x} • Measure.dirac x.1 :=
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [Measure.map_smul _ measurable_subtype_coe.aemeasurable,
        Measure.map_dirac' measurable_subtype_coe]
  rw [hmap, integral_sum_smul_dirac _ _ (fun _ _ ↦ measure_ne_top _ _) _
      (fun y : wfGridState K N ↦ f y.1),
    integral_sum_smul_dirac _ _ (fun _ _ ↦ measure_ne_top _ _) _ f]

/-- Finite-sum representation of expectations under `wfStepLaw` on $\nabla^K$. -/
theorem integral_wfStepLaw_eq_sum {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (u : wfGridState K N)
    (f : (Fin (K - 1) → ℝ) → ℝ) :
    ∫ y, f y ∂wfStepLaw hK N hp_nonneg hp_sum u.1 =
      ∑ y : wfGridState K N, (wfStepLaw hK N hp_nonneg hp_sum u.1 {y.1}).toReal * f y.1 := by
  rw [← integral_wfGridKernel hK hN hp_nonneg hp_sum u f,
    measure_eq_sum_dirac_of_fintype (wfGridKernel hK hN hp_nonneg hp_sum u),
    integral_sum_smul_dirac _ _ (fun _ _ ↦ measure_ne_top _ _) _ (fun y : wfGridState K N ↦ f y.1)]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [wfGridKernel_apply_singleton]

/-- `wfGridKernel` is unichain under strictly positive mutation probabilities. -/
theorem isUnichain_wfGridKernel {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) :
    (wfGridKernel hK hN (fun m ↦ (hp_pos m).le) hp_sum).IsUnichain :=
  (Matrix.isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix
    (isStochasticMatrix_wfTransMatrix hK hN (fun m ↦ (hp_pos m).le) hp_sum)).mp
    (isUnichain_wfTransMatrix hK hN hp_pos hp_sum)

/-- `wfGridKernel` is aperiodic under strictly positive mutation probabilities. -/
theorem isAperiodic_wfGridKernel {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) :
    (wfGridKernel hK hN (fun m ↦ (hp_pos m).le) hp_sum).IsAperiodic := by
  refine Kernel.isAperiodic_iff.mpr fun u ↦ Kernel.period_eq_one_of_pos_apply ?_
  rw [wfGridKernel_apply_singleton]
  have hpos := wfTransMatrix_pos hK hN hp_pos hp_sum u u
  rw [wfTransMatrix_apply] at hpos
  exact (ENNReal.toReal_pos_iff.mp hpos).1

/-- Unique stationary distribution of the Wright–Fisher Markov chain, realized as a probability
measure on $\mathbb{R}^{K-1}$ supported on $\nabla^K$. -/
def wfStationaryLaw {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) : Measure (Fin (K - 1) → ℝ) :=
  (isUnichain_wfGridKernel hK hN hp_pos hp_sum).stationary.map Subtype.val
/-- Definitional equality for `wfStationaryLaw`. -/
theorem wfStationaryLaw_def {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) :
    wfStationaryLaw hK hN hp_pos hp_sum =
      (isUnichain_wfGridKernel hK hN hp_pos hp_sum).stationary.map Subtype.val := by rfl

/-- `wfStationaryLaw` is a probability measure. -/
theorem isProbabilityMeasure_wfStationaryLaw {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) :
    IsProbabilityMeasure (wfStationaryLaw hK hN hp_pos hp_sum) := by
  let _ := (isUnichain_wfGridKernel hK hN hp_pos hp_sum).isProbabilityMeasure_stationary
  exact (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance

/-- `wfStationaryLaw` assigns zero mass outside $\nabla^K$. -/
theorem wfStationaryLaw_compl_wfSimplexGrid {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) :
    wfStationaryLaw hK hN hp_pos hp_sum (wfSimplexGrid K N)ᶜ = 0 := by
  rw [wfStationaryLaw_def, Measure.map_apply measurable_subtype_coe
    (finite_wfSimplexGrid hN).measurableSet.compl]
  have h0 : Subtype.val ⁻¹' (wfSimplexGrid K N)ᶜ = (∅ : Set (wfGridState K N)) := by ext y; simp
  rw [h0, measure_empty]

private lemma wfStationaryLaw_eq_sum_dirac {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) :
    wfStationaryLaw hK hN hp_pos hp_sum =
      ∑ u : wfGridState K N,
        (isUnichain_wfGridKernel hK hN hp_pos hp_sum).stationary {u} • Measure.dirac u.1 := by
  rw [wfStationaryLaw_def]
  conv_lhs => rw [measure_eq_sum_dirac_of_fintype
    (isUnichain_wfGridKernel hK hN hp_pos hp_sum).stationary]
  rw [Measure.map_finset_sum measurable_subtype_coe.aemeasurable]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Measure.map_smul _ measurable_subtype_coe.aemeasurable,
      Measure.map_dirac' measurable_subtype_coe]

/-- Every real-valued function on $\mathbb{R}^{K-1}$ is integrable under `wfStationaryLaw`. -/
theorem integrable_wfStationaryLaw {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) (f : (Fin (K - 1) → ℝ) → ℝ) :
    Integrable f (wfStationaryLaw hK hN hp_pos hp_sum) := by
  let _ := (isUnichain_wfGridKernel hK hN hp_pos hp_sum).isProbabilityMeasure_stationary
  rw [wfStationaryLaw_eq_sum_dirac]
  exact integrable_sum_smul_dirac _ _ (fun _ _ ↦ measure_ne_top _ _) _ f

/-- Finite-sum formula for expectations under `wfStationaryLaw`. -/
theorem integral_wfStationaryLaw_eq_sum {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) (f : (Fin (K - 1) → ℝ) → ℝ) :
    ∫ u, f u ∂wfStationaryLaw hK hN hp_pos hp_sum =
      ∑ u : wfGridState K N,
        ((isUnichain_wfGridKernel hK hN hp_pos hp_sum).stationary {u}).toReal * f u.1 := by
  let _ := (isUnichain_wfGridKernel hK hN hp_pos hp_sum).isProbabilityMeasure_stationary
  rw [wfStationaryLaw_eq_sum_dirac]
  exact integral_sum_smul_dirac _ _ (fun _ _ ↦ measure_ne_top _ _) _ f

/-- Stationarity identity for `wfStationaryLaw` on any $f : \mathbb{R}^{K-1} \to \mathbb{R}$. -/
theorem integral_wfStepLaw_wfStationaryLaw {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) (f : (Fin (K - 1) → ℝ) → ℝ) :
    ∫ u, (∫ y, f y ∂wfStepLaw hK N (fun m ↦ (hp_pos m).le) hp_sum u)
        ∂wfStationaryLaw hK hN hp_pos hp_sum =
      ∫ u, f u ∂wfStationaryLaw hK hN hp_pos hp_sum := by
  set hκ := isUnichain_wfGridKernel hK hN hp_pos hp_sum
  set π := hκ.stationary
  let _ := hκ.isProbabilityMeasure_stationary
  have hinv := Kernel.invariant_iff_singleton.mp hκ.invariant_stationary
  have hinv_real (y : wfGridState K N) :
      ∑ u : wfGridState K N,
          (π {u}).toReal * (wfStepLaw hK N (fun m ↦ (hp_pos m).le) hp_sum u.1 {y.1}).toReal =
        (π {y}).toReal := by
    have hy := hinv y; rw [tsum_fintype] at hy
    have hto := congrArg ENNReal.toReal hy
    rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
      at hto
    simpa only [ENNReal.toReal_mul, wfGridKernel_apply_singleton] using hto
  rw [integral_wfStationaryLaw_eq_sum, integral_wfStationaryLaw_eq_sum]
  calc
    ∑ u : wfGridState K N, (π {u}).toReal *
        (∫ y, f y ∂wfStepLaw hK N (fun m ↦ (hp_pos m).le) hp_sum u.1)
      = ∑ u : wfGridState K N, (π {u}).toReal * ∑ y : wfGridState K N,
          (wfStepLaw hK N (fun m ↦ (hp_pos m).le) hp_sum u.1 {y.1}).toReal * f y.1 :=
        Finset.sum_congr rfl fun u _ ↦ by
          rw [integral_wfStepLaw_eq_sum hK hN (fun m ↦ (hp_pos m).le) hp_sum u f]
    _ = ∑ y : wfGridState K N, (∑ u : wfGridState K N, (π {u}).toReal *
          (wfStepLaw hK N (fun m ↦ (hp_pos m).le) hp_sum u.1 {y.1}).toReal) * f y.1 := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
    _ = ∑ y : wfGridState K N, (π {y}).toReal * f y.1 :=
        Finset.sum_congr rfl fun y _ ↦ by rw [hinv_real y]

/-- Uniqueness of the stationary distribution on $\nabla^K$. -/
theorem eq_wfStationaryLaw_of_stationary {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) {μ : Measure (Fin (K - 1) → ℝ)}
    [IsProbabilityMeasure μ] (hμ_supp : μ (wfSimplexGrid K N)ᶜ = 0)
    (hμ_stat : ∀ f : (Fin (K - 1) → ℝ) → ℝ,
      ∫ u, (∫ y, f y ∂wfStepLaw hK N (fun m ↦ (hp_pos m).le) hp_sum u) ∂μ = ∫ u, f u ∂μ) :
    μ = wfStationaryLaw hK hN hp_pos hp_sum := by
  let ν : Measure (wfGridState K N) := ∑ u : wfGridState K N, μ {u.1} • Measure.dirac u
  have hν_sing (u : wfGridState K N) : ν {u} = μ {u.1} := by
    rw [finset_sum_measure_apply, Finset.sum_eq_single u]
    · simp [smul_apply]
    · intro _ _ hxu; simp [smul_apply, hxu.symm]
    · simp
  have hμ_eq_map : μ = ν.map Subtype.val := by
    refine measure_eq_of_compl_eq_zero_of_singleton (finite_wfSimplexGrid hN) hμ_supp ?_ ?_
    · rw [Measure.map_apply measurable_subtype_coe (finite_wfSimplexGrid hN).measurableSet.compl]
      have h0 : Subtype.val ⁻¹' (wfSimplexGrid K N)ᶜ = (∅ : Set (wfGridState K N)) := by ext y; simp
      rw [h0, measure_empty]
    · intro x hx
      rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton x)]
      have hpre : Subtype.val ⁻¹' ({x} : Set (Fin (K - 1) → ℝ)) =
          ({⟨x, hx⟩} : Set (wfGridState K N)) := by ext y; simp [Subtype.ext_iff]
      rw [hpre, hν_sing]
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    have h1 : ν.map Subtype.val Set.univ = 1 := by rw [← hμ_eq_map, measure_univ]
    rwa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ] at h1
  have hμ_eq_sum : μ = ∑ u : wfGridState K N, μ {u.1} • Measure.dirac u.1 := by
    conv_lhs => rw [hμ_eq_map]
    rw [Measure.map_finset_sum measurable_subtype_coe.aemeasurable]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Measure.map_smul _ measurable_subtype_coe.aemeasurable,
        Measure.map_dirac' measurable_subtype_coe]
  have hinv : (wfGridKernel hK hN (fun m ↦ (hp_pos m).le) hp_sum).Invariant ν := by
    refine Kernel.invariant_iff_singleton.mpr fun y ↦ ?_
    rw [tsum_fintype]
    have hstat_y := hμ_stat (Set.indicator {y.1} (1 : (Fin (K - 1) → ℝ) → ℝ))
    have hlhs : ∫ u, (∫ z, Set.indicator {y.1} (1 : (Fin (K - 1) → ℝ) → ℝ) z
          ∂wfStepLaw hK N (fun m ↦ (hp_pos m).le) hp_sum u) ∂μ =
        ∑ u : wfGridState K N,
          (ν {u}).toReal * (wfGridKernel hK hN (fun m ↦ (hp_pos m).le) hp_sum u {y}).toReal := by
      conv_lhs => rw [hμ_eq_sum]
      rw [integral_sum_smul_dirac _ _ (fun _ _ ↦ measure_ne_top _ _) _ _]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [hν_sing, wfGridKernel_apply_singleton,
          integral_indicator_one (measurableSet_singleton y.1), measureReal_def]
    have hrhs : ∫ u, Set.indicator {y.1} (1 : (Fin (K - 1) → ℝ) → ℝ) u ∂μ = (ν {y}).toReal := by
      rw [integral_indicator_one (measurableSet_singleton y.1), measureReal_def, hν_sing]
    rw [hlhs, hrhs] at hstat_y
    have hne : (∑ u : wfGridState K N,
        ν {u} * wfGridKernel hK hN (fun m ↦ (hp_pos m).le) hp_sum u {y}) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    rw [← ENNReal.toReal_eq_toReal_iff' hne (measure_ne_top _ _),
      ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    simpa only [ENNReal.toReal_mul] using hstat_y
  rw [hμ_eq_map, (isUnichain_wfGridKernel hK hN hp_pos hp_sum).eq_stationary hinv,
    wfStationaryLaw_def]

/-- The $t$-step expectation operator $\mathbb{E}_{\bm{u}}[f(\bm{U}(t))]$ of the Wright–Fisher
Markov chain started from $\bm{u} \in \nabla^K$, totalized to $0$ outside $\nabla^K$. -/
def wfStepIterExp {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m)
    (hp_sum : mutTotal p ≤ 1) (t : ℕ) (f : (Fin (K - 1) → ℝ) → ℝ) (u : Fin (K - 1) → ℝ) : ℝ :=
  @dite _ (u ∈ wfSimplexGrid K N) (Classical.propDecidable _)
    (fun hu ↦ ∫ ω, f (ω t).1 ∂markovChainLaw
      (Measure.dirac (⟨u, hu⟩ : wfGridState K N)) (wfGridKernel hK hN hp_nonneg hp_sum))
    (fun _ ↦ 0)
/-- Definitional equality for `wfStepIterExp`. -/
theorem wfStepIterExp_def {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (t : ℕ) (f : (Fin (K - 1) → ℝ) → ℝ)
    (u : Fin (K - 1) → ℝ) :
    wfStepIterExp hK hN hp_nonneg hp_sum t f u =
      @dite _ (u ∈ wfSimplexGrid K N) (Classical.propDecidable _)
        (fun hu ↦ ∫ ω, f (ω t).1 ∂markovChainLaw
          (Measure.dirac (⟨u, hu⟩ : wfGridState K N)) (wfGridKernel hK hN hp_nonneg hp_sum))
        (fun _ ↦ 0) := by rfl

private lemma wfStepIterExp_eq_kernel_pow {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (t : ℕ) (f : (Fin (K - 1) → ℝ) → ℝ)
    {u : Fin (K - 1) → ℝ} (hu : u ∈ wfSimplexGrid K N) :
    wfStepIterExp hK hN hp_nonneg hp_sum t f u =
      ∫ y, f y.1 ∂((wfGridKernel hK hN hp_nonneg hp_sum ^ t) ⟨u, hu⟩) := by
  set κ := wfGridKernel hK hN hp_nonneg hp_sum
  rw [wfStepIterExp_def, dite_eq_left hu]
  have hmap := Measure.markovChainLaw_map_eval
    (ν := Measure.dirac (⟨u, hu⟩ : wfGridState K N)) (κ := κ) t
  have hcomp : (κ ^ t) ∘ₘ Measure.dirac (⟨u, hu⟩ : wfGridState K N) = (κ ^ t) ⟨u, hu⟩ :=
    Measure.dirac_bind (κ ^ t).measurable ⟨u, hu⟩
  rw [← hcomp, ← hmap, integral_map (measurable_pi_apply t).aemeasurable
    (Measurable.of_discrete (f := fun y : wfGridState K N ↦ f y.1)).aestronglyMeasurable]

/-- At time $t = 0$, `wfStepIterExp` evaluates $f$ at the initial state $\bm{u} \in \nabla^K$. -/
@[simp, grind =] theorem wfStepIterExp_zero {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (f : (Fin (K - 1) → ℝ) → ℝ)
    {u : Fin (K - 1) → ℝ} (hu : u ∈ wfSimplexGrid K N) :
    wfStepIterExp hK hN hp_nonneg hp_sum 0 f u = f u := by
  rw [wfStepIterExp_eq_kernel_pow hK hN hp_nonneg hp_sum 0 f hu, pow_zero, Kernel.one_def,
    Kernel.id_apply, integral_dirac]

/-- At time $t = 1$, `wfStepIterExp` equals the one-step expectation under `wfStepLaw`. -/
theorem wfStepIterExp_one {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (f : (Fin (K - 1) → ℝ) → ℝ)
    {u : Fin (K - 1) → ℝ} (hu : u ∈ wfSimplexGrid K N) :
    wfStepIterExp hK hN hp_nonneg hp_sum 1 f u = ∫ y, f y ∂wfStepLaw hK N hp_nonneg hp_sum u := by
  rw [wfStepIterExp_eq_kernel_pow hK hN hp_nonneg hp_sum 1 f hu, pow_one,
    integral_wfGridKernel hK hN hp_nonneg hp_sum ⟨u, hu⟩ f]

/-- Chapman–Kolmogorov one-step recursion for `wfStepIterExp` on $\nabla^K$. -/
theorem wfStepIterExp_succ {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (t : ℕ) (f : (Fin (K - 1) → ℝ) → ℝ)
    {u : Fin (K - 1) → ℝ} (hu : u ∈ wfSimplexGrid K N) :
    wfStepIterExp hK hN hp_nonneg hp_sum (t + 1) f u =
      ∫ y, wfStepIterExp hK hN hp_nonneg hp_sum t f y ∂wfStepLaw hK N hp_nonneg hp_sum u := by
  set κ := wfGridKernel hK hN hp_nonneg hp_sum
  rw [wfStepIterExp_eq_kernel_pow hK hN hp_nonneg hp_sum (t + 1) f hu, pow_succ]
  have hmul : κ ^ t * κ = (κ ^ t) ∘ₖ κ := rfl
  rw [hmul, Kernel.integral_comp Integrable.of_finite,
    ← integral_wfGridKernel hK hN hp_nonneg hp_sum ⟨u, hu⟩]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦
    (wfStepIterExp_eq_kernel_pow hK hN hp_nonneg hp_sum t f y.2).symm)

/-! ### Discrete Markov chain generator -/

/-- Discrete-time Markov chain generator
$\mathcal{G}_{\bm{U}} f(\bm{u}) = \mathbb{E}_{\bm{u}}[f(\bm{U}(1))] - f(\bm{u})$. -/
def wfGenerator {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m)
    (hp_sum : mutTotal p ≤ 1) (f : (Fin (K - 1) → ℝ) → ℝ) (u : Fin (K - 1) → ℝ) : ℝ :=
  (∫ y, f y ∂wfStepLaw hK N hp_nonneg hp_sum u) - f u
/-- Definitional equality for `wfGenerator`. -/
theorem wfGenerator_def {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m)
    (hp_sum : mutTotal p ≤ 1) (f : (Fin (K - 1) → ℝ) → ℝ) :
    wfGenerator hK N hp_nonneg hp_sum f =
      fun u ↦ (∫ y, f y ∂wfStepLaw hK N hp_nonneg hp_sum u) - f u := by rfl
/-- Pointwise evaluation of `wfGenerator`. -/
theorem wfGenerator_apply {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m)
    (hp_sum : mutTotal p ≤ 1) (f : (Fin (K - 1) → ℝ) → ℝ) (u : Fin (K - 1) → ℝ) :
    wfGenerator hK N hp_nonneg hp_sum f u =
      (∫ y, f y ∂wfStepLaw hK N hp_nonneg hp_sum u) - f u := by rfl

/-- The discrete generator has zero expectation under `wfStationaryLaw`. -/
theorem integral_wfGenerator_wfStationaryLaw {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) (f : (Fin (K - 1) → ℝ) → ℝ) :
    ∫ u, wfGenerator hK N (fun m ↦ (hp_pos m).le) hp_sum f u
        ∂wfStationaryLaw hK hN hp_pos hp_sum = 0 := by
  simp_rw [wfGenerator_apply]
  rw [integral_sub (integrable_wfStationaryLaw hK hN hp_pos hp_sum _)
    (integrable_wfStationaryLaw hK hN hp_pos hp_sum f),
    integral_wfStepLaw_wfStationaryLaw hK hN hp_pos hp_sum f, sub_self]

/-- Additivity of `wfGenerator`. -/
theorem wfGenerator_fun_add {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (f g : (Fin (K - 1) → ℝ) → ℝ)
    (u : Fin (K - 1) → ℝ) :
    wfGenerator hK N hp_nonneg hp_sum (fun y ↦ f y + g y) u =
      wfGenerator hK N hp_nonneg hp_sum f u + wfGenerator hK N hp_nonneg hp_sum g u := by
  simp only [wfGenerator_apply]
  rw [integral_add (integrable_wfStepLaw hK N hp_nonneg hp_sum u f)
    (integrable_wfStepLaw hK N hp_nonneg hp_sum u g)]; ring

/-- Subtractivity of `wfGenerator`. -/
theorem wfGenerator_fun_sub {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (f g : (Fin (K - 1) → ℝ) → ℝ)
    (u : Fin (K - 1) → ℝ) :
    wfGenerator hK N hp_nonneg hp_sum (fun y ↦ f y - g y) u =
      wfGenerator hK N hp_nonneg hp_sum f u - wfGenerator hK N hp_nonneg hp_sum g u := by
  simp only [wfGenerator_apply]
  rw [integral_sub (integrable_wfStepLaw hK N hp_nonneg hp_sum u f)
    (integrable_wfStepLaw hK N hp_nonneg hp_sum u g)]; ring

/-- Scalar linearity of `wfGenerator`. -/
theorem wfGenerator_const_mul {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (c : ℝ) (f : (Fin (K - 1) → ℝ) → ℝ)
    (u : Fin (K - 1) → ℝ) :
    wfGenerator hK N hp_nonneg hp_sum (fun y ↦ c * f y) u =
      c * wfGenerator hK N hp_nonneg hp_sum f u := by
  simp only [wfGenerator_apply, integral_const_mul]; ring

/-- `wfGenerator` annihilates constant functions. -/
@[simp] theorem wfGenerator_const {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (c : ℝ) (u : Fin (K - 1) → ℝ) :
    wfGenerator hK N hp_nonneg hp_sum (fun _ ↦ c) u = 0 := by
  let _ := isProbabilityMeasure_wfStepLaw hK N hp_nonneg hp_sum u
  simp [wfGenerator_apply]

/-- On $\nabla^K$ with $N > 0$, `wfGenerator` depends only on values on $\nabla^K$. -/
theorem wfGenerator_congr_of_eqOn {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) {f₁ f₂ : (Fin (K - 1) → ℝ) → ℝ}
    (heq : Set.EqOn f₁ f₂ (wfSimplexGrid K N)) {u : Fin (K - 1) → ℝ}
    (hu : u ∈ wfSimplexGrid K N) :
    wfGenerator hK N hp_nonneg hp_sum f₁ u = wfGenerator hK N hp_nonneg hp_sum f₂ u := by
  rw [wfGenerator_apply, wfGenerator_apply, heq hu,
    integral_wfStepLaw_eq_sum hK hN hp_nonneg hp_sum ⟨u, hu⟩ f₁,
    integral_wfStepLaw_eq_sum hK hN hp_nonneg hp_sum ⟨u, hu⟩ f₂]
  congr 1; exact Finset.sum_congr rfl fun y _ ↦ by rw [heq y.2]

/-! ### One-step drift, covariance, third moment, and fourth absolute moment -/

/-- Centered mutation coordinate $\bar{u}_i = u_i \Sigma - p_i$. -/
def wfBarCoord {K : ℕ} (p : Fin K → ℝ) (u : Fin (K - 1) → ℝ) (i : Fin (K - 1)) : ℝ :=
  u i * mutTotal p - p ⟨i.1, by omega⟩
/-- Definitional equality for `wfBarCoord`. -/
theorem wfBarCoord_def {K : ℕ} (p : Fin K → ℝ) (u : Fin (K - 1) → ℝ) :
    wfBarCoord p u = fun i ↦ u i * mutTotal p - p ⟨i.1, by omega⟩ := by rfl
/-- Pointwise evaluation of `wfBarCoord`. -/
@[simp, grind =] theorem wfBarCoord_apply {K : ℕ} (p : Fin K → ℝ) (u : Fin (K - 1) → ℝ)
    (i : Fin (K - 1)) : wfBarCoord p u i = u i * mutTotal p - p ⟨i.1, by omega⟩ := by rfl

/-- On the closed simplex, $|\bar{u}_i| \le \Sigma$. -/
theorem abs_wfBarCoord_le {K : ℕ} {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m)
    {u : Fin (K - 1) → ℝ} (hu : u ∈ closedSimplex (K - 1)) (i : Fin (K - 1)) :
    |wfBarCoord p u i| ≤ mutTotal p := by
  have hu' := mem_closedSimplex_iff.mp hu
  have hu0 : 0 ≤ u i := hu'.1 i
  have hu1 : u i ≤ 1 := (Finset.single_le_sum (fun j _ ↦ hu'.1 j) (Finset.mem_univ i)).trans hu'.2
  have hp0 : 0 ≤ p ⟨i.1, by omega⟩ := hp_nonneg _
  have hp_le : p ⟨i.1, by omega⟩ ≤ mutTotal p := apply_le_mutTotal hp_nonneg _
  have hS0 : 0 ≤ mutTotal p := mutTotal_nonneg hp_nonneg
  rw [wfBarCoord_apply, abs_le]; constructor <;> nlinarith

/-- Polynomial extension of the one-step drift $b_i(\bm{x}) = -\bar{x}_i$. -/
def wfDriftPoly {K : ℕ} (p : Fin K → ℝ) (i : Fin (K - 1)) (x : Fin (K - 1) → ℝ) : ℝ :=
  -wfBarCoord p x i
/-- Definitional equality for `wfDriftPoly`. -/
theorem wfDriftPoly_def {K : ℕ} (p : Fin K → ℝ) (i : Fin (K - 1)) :
    wfDriftPoly p i = fun x ↦ -wfBarCoord p x i := by rfl
/-- Pointwise evaluation of `wfDriftPoly`. -/
@[simp, grind =] theorem wfDriftPoly_apply {K : ℕ} (p : Fin K → ℝ) (i : Fin (K - 1))
    (x : Fin (K - 1) → ℝ) : wfDriftPoly p i x = -wfBarCoord p x i := by rfl

/-- Polynomial extension of the one-step second moment
$a_{ij}(\bm{x}) = \bar{x}_i \bar{x}_j + N^{-1}(x_i - \bar{x}_i)(\delta_{ij} - (x_j - \bar{x}_j))$.
-/
def wfDiffPoly {K : ℕ} (N : ℕ) (p : Fin K → ℝ) (i j : Fin (K - 1)) (x : Fin (K - 1) → ℝ) : ℝ :=
  wfBarCoord p x i * wfBarCoord p x j +
    (1 / (N : ℝ)) * (x i - wfBarCoord p x i) *
      ((if i = j then (1 : ℝ) else 0) - (x j - wfBarCoord p x j))
/-- Definitional equality for `wfDiffPoly`. -/
theorem wfDiffPoly_def {K : ℕ} (N : ℕ) (p : Fin K → ℝ) (i j : Fin (K - 1)) :
    wfDiffPoly N p i j = fun x ↦ wfBarCoord p x i * wfBarCoord p x j +
      (1 / (N : ℝ)) * (x i - wfBarCoord p x i) *
        ((if i = j then (1 : ℝ) else 0) - (x j - wfBarCoord p x j)) := by rfl
/-- Pointwise evaluation of `wfDiffPoly`. -/
@[simp, grind =] theorem wfDiffPoly_apply {K : ℕ} (N : ℕ) (p : Fin K → ℝ) (i j : Fin (K - 1))
    (x : Fin (K - 1) → ℝ) :
    wfDiffPoly N p i j x = wfBarCoord p x i * wfBarCoord p x j +
      (1 / (N : ℝ)) * (x i - wfBarCoord p x i) *
        ((if i = j then (1 : ℝ) else 0) - (x j - wfBarCoord p x j)) := by rfl

/-- One-step drift $b_i(\bm{u}) = \mathbb{E}_{\bm{u}}[U_i(1) - u_i]$. -/
def wfStepMean {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m)
    (hp_sum : mutTotal p ≤ 1) (i : Fin (K - 1)) (u : Fin (K - 1) → ℝ) : ℝ :=
  ∫ y, (y i - u i) ∂wfStepLaw hK N hp_nonneg hp_sum u
/-- Definitional equality for `wfStepMean`. -/
theorem wfStepMean_def {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m)
    (hp_sum : mutTotal p ≤ 1) (i : Fin (K - 1)) (u : Fin (K - 1) → ℝ) :
    wfStepMean hK N hp_nonneg hp_sum i u = ∫ y, (y i - u i) ∂wfStepLaw hK N hp_nonneg hp_sum u :=
  by rfl

/-- One-step second moment $a_{ij}(\bm{u}) = \mathbb{E}_{\bm{u}}[(U_i(1) - u_i)(U_j(1) - u_j)]$. -/
def wfStepCov {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m)
    (hp_sum : mutTotal p ≤ 1) (i j : Fin (K - 1)) (u : Fin (K - 1) → ℝ) : ℝ :=
  ∫ y, (y i - u i) * (y j - u j) ∂wfStepLaw hK N hp_nonneg hp_sum u
/-- Definitional equality for `wfStepCov`. -/
theorem wfStepCov_def {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m)
    (hp_sum : mutTotal p ≤ 1) (i j : Fin (K - 1)) (u : Fin (K - 1) → ℝ) :
    wfStepCov hK N hp_nonneg hp_sum i j u =
      ∫ y, (y i - u i) * (y j - u j) ∂wfStepLaw hK N hp_nonneg hp_sum u := by rfl

/-- One-step third moment
$c_{ijk}(\bm{u}) = \mathbb{E}_{\bm{u}}[(U_i(1) - u_i)(U_j(1) - u_j)(U_k(1) - u_k)]$. -/
def wfStepThird {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m)
    (hp_sum : mutTotal p ≤ 1) (i j k : Fin (K - 1)) (u : Fin (K - 1) → ℝ) : ℝ :=
  ∫ y, (y i - u i) * (y j - u j) * (y k - u k) ∂wfStepLaw hK N hp_nonneg hp_sum u
/-- Definitional equality for `wfStepThird`. -/
theorem wfStepThird_def {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m)
    (hp_sum : mutTotal p ≤ 1) (i j k : Fin (K - 1)) (u : Fin (K - 1) → ℝ) :
    wfStepThird hK N hp_nonneg hp_sum i j k u =
      ∫ y, (y i - u i) * (y j - u j) * (y k - u k) ∂wfStepLaw hK N hp_nonneg hp_sum u := by rfl

/-- One-step fourth absolute moment
$\bar{d}_{ijk\ell}(\bm{u}) = \mathbb{E}_{\bm{u}}[\prod_{r \in \{i,j,k,\ell\}} |U_r(1) - u_r|]$. -/
def wfStepFourthAbs {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m)
    (hp_sum : mutTotal p ≤ 1) (i j k l : Fin (K - 1)) (u : Fin (K - 1) → ℝ) : ℝ :=
  ∫ y, |(y i - u i) * (y j - u j) * (y k - u k) * (y l - u l)|
    ∂wfStepLaw hK N hp_nonneg hp_sum u
/-- Definitional equality for `wfStepFourthAbs`. -/
theorem wfStepFourthAbs_def {K : ℕ} (hK : 1 ≤ K) (N : ℕ) {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m)
    (hp_sum : mutTotal p ≤ 1) (i j k l : Fin (K - 1)) (u : Fin (K - 1) → ℝ) :
    wfStepFourthAbs hK N hp_nonneg hp_sum i j k l u =
      ∫ y, |(y i - u i) * (y j - u j) * (y k - u k) * (y l - u l)|
        ∂wfStepLaw hK N hp_nonneg hp_sum u := by rfl

private lemma wfOffspringProb_castSucc_eq {K : ℕ} (p : Fin K → ℝ) (u : Fin (K - 1) → ℝ)
    (i : Fin (K - 1)) : wfOffspringProb p u ⟨i.1, by omega⟩ = u i - wfBarCoord p u i := by
  simp only [wfOffspringProb_apply, wfFullCoord_castSucc, wfBarCoord_apply]; ring

private lemma integral_centered_one_multinomial {ι : Type*} [Fintype ι] {N : ℕ} (hN : 0 < N)
    (q : StdSimplex ℝ≥0 ι) (i : ι) :
    ∫ c, ((c i : ℝ) / (N : ℝ) - (q.weights i : ℝ)) ∂multinomialMeasure N q = 0 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let _ := isProbabilityMeasure_multinomialMeasure N q
  rw [integral_sub (integrable_multinomialMeasure _ N q) (integrable_multinomialMeasure _ N q),
    integral_div, integral_eval_multinomialMeasure, integral_const, probReal_univ, one_smul]
  field_simp [hNne]; ring

private lemma integral_centered_two_multinomial {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) (q : StdSimplex ℝ≥0 ι) (i j : ι) :
    ∫ c, ((c i : ℝ) / (N : ℝ) - (q.weights i : ℝ)) *
        ((c j : ℝ) / (N : ℝ) - (q.weights j : ℝ)) ∂multinomialMeasure N q =
      (1 / (N : ℝ)) * (q.weights i : ℝ) *
        ((if i = j then (1 : ℝ) else 0) - (q.weights j : ℝ)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let _ := isProbabilityMeasure_multinomialMeasure N q
  have hexp (c : ι → ℕ) :
      ((c i : ℝ) / (N : ℝ) - (q.weights i : ℝ)) * ((c j : ℝ) / (N : ℝ) - (q.weights j : ℝ)) =
        ((c i : ℝ) * (c j : ℝ)) / (N : ℝ) ^ 2 - (q.weights j : ℝ) * ((c i : ℝ) / (N : ℝ)) -
          (q.weights i : ℝ) * ((c j : ℝ) / (N : ℝ)) + (q.weights i : ℝ) * (q.weights j : ℝ) := by
    ring
  simp_rw [hexp]
  have hint := fun g : (ι → ℕ) → ℝ ↦ integrable_multinomialMeasure g N q
  rw [integral_add (hint _) (hint _), integral_sub (hint _) (hint _),
    integral_sub (hint _) (hint _), integral_div, integral_const_mul, integral_const_mul,
    integral_div, integral_div, integral_eval_multinomialMeasure, integral_eval_multinomialMeasure,
    integral_const, probReal_univ, one_smul]
  by_cases hij : i = j
  · subst hij
    have hsq : (fun c : ι → ℕ ↦ (c i : ℝ) * (c i : ℝ)) = fun c ↦ (c i : ℝ) ^ 2 := by ext c; ring
    rw [ite_eq_left rfl, hsq, integral_sq_eval_multinomialMeasure]; field_simp [hNne]; ring
  · rw [ite_eq_right hij, integral_mul_eval_multinomialMeasure_of_ne N q hij]
    field_simp [hNne]; ring

private lemma abs_integral_centered_two_multinomial_le {ι : Type*} [Fintype ι] {N : ℕ}
    (hN : 0 < N) (q : StdSimplex ℝ≥0 ι) (i j : ι) :
    |∫ c, ((c i : ℝ) / (N : ℝ) - (q.weights i : ℝ)) *
        ((c j : ℝ) / (N : ℝ) - (q.weights j : ℝ)) ∂multinomialMeasure N q| ≤
      1 / (4 * (N : ℝ)) := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [integral_centered_two_multinomial hN q i j]
  have hqi0 : (0 : ℝ) ≤ q.weights i := (q.weights i).coe_nonneg
  have hqj0 : (0 : ℝ) ≤ q.weights j := (q.weights j).coe_nonneg
  have hbound : |(q.weights i : ℝ) * ((if i = j then (1 : ℝ) else 0) - (q.weights j : ℝ))| ≤
      1 / 4 := by
    by_cases hij : i = j
    · subst hij
      have hqi1 : (q.weights i : ℝ) ≤ 1 := by exact_mod_cast q.weights_apply_le_one i
      rw [ite_eq_left rfl, abs_of_nonneg (mul_nonneg hqi0 (sub_nonneg.mpr hqi1))]
      nlinarith [sq_nonneg ((q.weights i : ℝ) - 1 / 2)]
    · rw [ite_eq_right hij, zero_sub, mul_neg, abs_neg, abs_of_nonneg (mul_nonneg hqi0 hqj0)]
      have hsum : (q.weights i : ℝ) + (q.weights j : ℝ) ≤ 1 := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({i, j} : Finset ι)) (fun r _ _ ↦ (q.weights r).coe_nonneg)
        have htot : ∑ r : ι, (q.weights r : ℝ) = 1 := by exact_mod_cast q.total_of_fintype
        rwa [Finset.sum_pair hij, htot] at h1
      nlinarith [sq_nonneg ((q.weights i : ℝ) - (q.weights j : ℝ))]
  rw [mul_assoc, abs_mul, abs_of_pos (one_div_pos.mpr hNpos)]
  exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by ring)

/-- Exact one-step drift identity $b_i(\bm{u}) = -\bar{u}_i$ on the closed simplex. -/
theorem wfStepMean_eq_wfDriftPoly {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (i : Fin (K - 1))
    {u : Fin (K - 1) → ℝ} (hu : u ∈ closedSimplex (K - 1)) :
    wfStepMean hK N hp_nonneg hp_sum i u = wfDriftPoly p i u := by
  rw [wfStepMean_def, integral_wfStepLaw]
  set q := wfOffspringSimplex hK hp_nonneg hp_sum u
  let _ := isProbabilityMeasure_multinomialMeasure N q
  have hqi : (q.weights ⟨i.1, by omega⟩ : ℝ) = u i - wfBarCoord p u i := by
    rw [wfOffspringSimplex_weights_of_mem hK hp_nonneg hp_sum hu, wfOffspringProb_castSucc_eq]
  have hrew (c : Fin K → ℕ) : countsToSimplex K N c i - u i =
      ((c ⟨i.1, by omega⟩ : ℝ) / (N : ℝ) - (q.weights ⟨i.1, by omega⟩ : ℝ)) - wfBarCoord p u i := by
    rw [countsToSimplex_apply, hqi]; ring
  simp_rw [hrew]
  rw [integral_sub (integrable_multinomialMeasure _ N q) (integrable_multinomialMeasure _ N q),
    integral_centered_one_multinomial hN q ⟨i.1, by omega⟩, integral_const, probReal_univ, one_smul,
    zero_sub, wfDriftPoly_apply]

/-- Exact one-step second-moment identity $a_{ij}(\bm{u}) = \mathrm{wfDiffPoly}_{ij}(\bm{u})$
on the closed simplex. -/
theorem wfStepCov_eq_wfDiffPoly {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (i j : Fin (K - 1))
    {u : Fin (K - 1) → ℝ} (hu : u ∈ closedSimplex (K - 1)) :
    wfStepCov hK N hp_nonneg hp_sum i j u = wfDiffPoly N p i j u := by
  rw [wfStepCov_def, integral_wfStepLaw]
  set q := wfOffspringSimplex hK hp_nonneg hp_sum u
  let _ := isProbabilityMeasure_multinomialMeasure N q
  let i' : Fin K := ⟨i.1, by omega⟩; let j' : Fin K := ⟨j.1, by omega⟩
  have hqi : (q.weights i' : ℝ) = u i - wfBarCoord p u i := by
    rw [wfOffspringSimplex_weights_of_mem hK hp_nonneg hp_sum hu, wfOffspringProb_castSucc_eq]
  have hqj : (q.weights j' : ℝ) = u j - wfBarCoord p u j := by
    rw [wfOffspringSimplex_weights_of_mem hK hp_nonneg hp_sum hu, wfOffspringProb_castSucc_eq]
  have hexp (c : Fin K → ℕ) :
      (countsToSimplex K N c i - u i) * (countsToSimplex K N c j - u j) =
        ((c i' : ℝ) / (N : ℝ) - (q.weights i' : ℝ)) * ((c j' : ℝ) / (N : ℝ) - (q.weights j' : ℝ)) -
          wfBarCoord p u j * ((c i' : ℝ) / (N : ℝ) - (q.weights i' : ℝ)) -
          wfBarCoord p u i * ((c j' : ℝ) / (N : ℝ) - (q.weights j' : ℝ)) +
          wfBarCoord p u i * wfBarCoord p u j := by
    simp only [countsToSimplex_apply, i', j', hqi, hqj]; ring
  simp_rw [hexp]
  have hint := fun g : (Fin K → ℕ) → ℝ ↦ integrable_multinomialMeasure g N q
  rw [integral_add (hint _) (hint _), integral_sub (hint _) (hint _),
    integral_sub (hint _) (hint _), integral_const_mul, integral_const_mul,
    integral_centered_two_multinomial hN q i' j', integral_centered_one_multinomial hN q i',
    integral_centered_one_multinomial hN q j', integral_const, probReal_univ, one_smul]
  have hiff : (i' = j') ↔ (i = j) := by simp [i', j', Fin.ext_iff]
  simp only [hiff, hqi, hqj, mul_zero, sub_zero, wfDiffPoly_apply]; ring

/-- Upper bound $|c_{ijk}(\bm{u})| \le 2 (1 / N + \Sigma)^2$ on the one-step third moment over
the closed simplex. -/
theorem abs_wfStepThird_le {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (i j k : Fin (K - 1))
    {u : Fin (K - 1) → ℝ} (hu : u ∈ closedSimplex (K - 1)) :
    |wfStepThird hK N hp_nonneg hp_sum i j k u| ≤ 2 * (1 / (N : ℝ) + mutTotal p) ^ 2 := by
  rw [wfStepThird_def, integral_wfStepLaw]
  set q := wfOffspringSimplex hK hp_nonneg hp_sum u
  let _ := isProbabilityMeasure_multinomialMeasure N q
  let i' : Fin K := ⟨i.1, by omega⟩; let j' : Fin K := ⟨j.1, by omega⟩
  let k' : Fin K := ⟨k.1, by omega⟩
  have hq (r : Fin (K - 1)) : (q.weights ⟨r.1, by omega⟩ : ℝ) = u r - wfBarCoord p u r := by
    rw [wfOffspringSimplex_weights_of_mem hK hp_nonneg hp_sum hu, wfOffspringProb_castSucc_eq]
  let Z (r : Fin K) (c : Fin K → ℕ) : ℝ := (c r : ℝ) / (N : ℝ) - (q.weights r : ℝ)
  let bi := wfBarCoord p u i; let bj := wfBarCoord p u j; let bk := wfBarCoord p u k
  have hexp (c : Fin K → ℕ) :
      (countsToSimplex K N c i - u i) * (countsToSimplex K N c j - u j) *
          (countsToSimplex K N c k - u k) =
        Z i' c * Z j' c * Z k' c - bk * (Z i' c * Z j' c) - bj * (Z i' c * Z k' c) -
          bi * (Z j' c * Z k' c) + bj * bk * Z i' c + bi * bk * Z j' c +
          bi * bj * Z k' c - bi * bj * bk := by
    have hci : countsToSimplex K N c i - u i = Z i' c - bi := by
      simp only [countsToSimplex_apply, Z, i', bi, hq i]; ring
    have hcj : countsToSimplex K N c j - u j = Z j' c - bj := by
      simp only [countsToSimplex_apply, Z, j', bj, hq j]; ring
    have hck : countsToSimplex K N c k - u k = Z k' c - bk := by
      simp only [countsToSimplex_apply, Z, k', bk, hq k]; ring
    rw [hci, hcj, hck]; ring
  simp_rw [hexp]
  have hint := fun g : (Fin K → ℕ) → ℝ ↦ integrable_multinomialMeasure g N q
  rw [integral_sub (hint _) (hint _), integral_add (hint _) (hint _),
    integral_add (hint _) (hint _), integral_add (hint _) (hint _),
    integral_sub (hint _) (hint _), integral_sub (hint _) (hint _),
    integral_sub (hint _) (hint _), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_centered_one_multinomial hN q i', integral_centered_one_multinomial hN q j',
    integral_centered_one_multinomial hN q k', integral_const, probReal_univ, one_smul]
  simp only [mul_zero, add_zero]
  have hS0 : 0 ≤ mutTotal p := mutTotal_nonneg hp_nonneg
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hbi := abs_wfBarCoord_le hp_nonneg hu i; have hbj := abs_wfBarCoord_le hp_nonneg hu j
  have hbk := abs_wfBarCoord_le hp_nonneg hu k
  have h3 := abs_integral_centered_three_multinomialMeasure_le hN q i' j' k'
  have hm1 : |bk * ∫ c, Z i' c * Z j' c ∂multinomialMeasure N q| ≤
      mutTotal p * (1 / (4 * (N : ℝ))) := by
    rw [abs_mul]
    exact mul_le_mul hbk (abs_integral_centered_two_multinomial_le hN q i' j') (abs_nonneg _) hS0
  have hm2 : |bj * ∫ c, Z i' c * Z k' c ∂multinomialMeasure N q| ≤
      mutTotal p * (1 / (4 * (N : ℝ))) := by
    rw [abs_mul]
    exact mul_le_mul hbj (abs_integral_centered_two_multinomial_le hN q i' k') (abs_nonneg _) hS0
  have hm3 : |bi * ∫ c, Z j' c * Z k' c ∂multinomialMeasure N q| ≤
      mutTotal p * (1 / (4 * (N : ℝ))) := by
    rw [abs_mul]
    exact mul_le_mul hbi (abs_integral_centered_two_multinomial_le hN q j' k') (abs_nonneg _) hS0
  have hbbb : |bi * bj * bk| ≤ mutTotal p ^ 2 := by
    rw [abs_mul, abs_mul]
    have h1 : |bi| * |bj| ≤ mutTotal p ^ 2 := by nlinarith [abs_nonneg bi, abs_nonneg bj]
    have h2 : |bk| ≤ 1 := hbk.trans hp_sum
    nlinarith [abs_nonneg bk, sq_nonneg (mutTotal p)]
  have hdiv : 0 ≤ mutTotal p / (N : ℝ) := div_nonneg hS0 hNpos.le
  have hinv : 0 ≤ 1 / (N : ℝ) ^ 2 := by positivity
  have hsq : 1 / (N : ℝ) ^ 2 + 3 * (mutTotal p * (1 / (4 * (N : ℝ)))) + mutTotal p ^ 2 ≤
      2 * (1 / (N : ℝ) + mutTotal p) ^ 2 := by
    have heq : 2 * (1 / (N : ℝ) + mutTotal p) ^ 2 -
        (1 / (N : ℝ) ^ 2 + 3 * (mutTotal p * (1 / (4 * (N : ℝ)))) + mutTotal p ^ 2) =
        1 / (N : ℝ) ^ 2 + (13 / 4) * (mutTotal p / (N : ℝ)) + mutTotal p ^ 2 := by ring
    linarith [sq_nonneg (mutTotal p)]
  have htri : ∀ a b c d e : ℝ, |a - b - c - d - e| ≤ |a| + |b| + |c| + |d| + |e| := fun a b c d e ↦
    by linarith [abs_sub a b, abs_sub (a - b) c, abs_sub (a - b - c) d, abs_sub (a - b - c - d) e]
  exact (htri _ _ _ _ _).trans (by linarith)

/-- Existential constant form of the one-step third-moment bound. -/
theorem exists_abs_wfStepThird_le :
    ∃ C > (0 : ℝ), ∀ {K N : ℕ} (hK : 1 ≤ K), 0 < N → ∀ {p : Fin K → ℝ}
      (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (i j k : Fin (K - 1))
      {u : Fin (K - 1) → ℝ}, u ∈ closedSimplex (K - 1) →
      |wfStepThird hK N hp_nonneg hp_sum i j k u| ≤ C * (1 / (N : ℝ) + mutTotal p) ^ 2 :=
  ⟨2, by norm_num, fun {_ _} hK hN {_} hp_nonneg hp_sum i j k {_} hu ↦
    abs_wfStepThird_le hK hN hp_nonneg hp_sum i j k hu⟩

private lemma integral_pow_four_coord_le {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (i : Fin (K - 1))
    {u : Fin (K - 1) → ℝ} (hu : u ∈ closedSimplex (K - 1)) :
    ∫ y, (y i - u i) ^ 4 ∂wfStepLaw hK N hp_nonneg hp_sum u ≤
      (2 / Real.sqrt (N : ℝ) + mutTotal p) ^ 4 := by
  rw [integral_wfStepLaw]
  set q := wfOffspringSimplex hK hp_nonneg hp_sum u
  let _ := isProbabilityMeasure_multinomialMeasure N q
  let i' : Fin K := ⟨i.1, by omega⟩
  have hqi : (q.weights i' : ℝ) = u i - wfBarCoord p u i := by
    rw [wfOffspringSimplex_weights_of_mem hK hp_nonneg hp_sum hu, wfOffspringProb_castSucc_eq]
  let Z (c : Fin K → ℕ) : ℝ := (c i' : ℝ) / (N : ℝ) - (q.weights i' : ℝ)
  let b : ℝ := wfBarCoord p u i
  have hexp (c : Fin K → ℕ) : (countsToSimplex K N c i - u i) ^ 4 =
      Z c ^ 4 - 4 * b * Z c ^ 3 + 6 * b ^ 2 * Z c ^ 2 - 4 * b ^ 3 * Z c + b ^ 4 := by
    have hci : countsToSimplex K N c i - u i = Z c - b := by
      simp only [countsToSimplex_apply, Z, i', b, hqi]; ring
    rw [hci]; ring
  simp_rw [hexp]
  have hint := fun g : (Fin K → ℕ) → ℝ ↦ integrable_multinomialMeasure g N q
  rw [integral_add (hint _) (hint _), integral_sub (hint _) (hint _),
    integral_add (hint _) (hint _), integral_sub (hint _) (hint _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_centered_one_multinomial hN q i', integral_const, probReal_univ, one_smul]
  simp only [mul_zero, sub_zero]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  set s : ℝ := Real.sqrt (N : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hNpos
  have hs_sq : s ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
  have hs_ge1 : 1 ≤ s := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hN : (1 : ℝ) ≤ N)
  have hZ4 : ∫ c, Z c ^ 4 ∂multinomialMeasure N q ≤ 16 / (N : ℝ) ^ 2 := by
    have hdiv (c : Fin K → ℕ) :
        Z c ^ 4 = ((c i' : ℝ) - (N : ℝ) * (q.weights i' : ℝ)) ^ 4 / (N : ℝ) ^ 4 := by
      simp only [Z]; field_simp [hNne]
    simp_rw [hdiv]
    rw [integral_div]
    have hmap_int : ∫ c, ((c i' : ℝ) - (N : ℝ) * (q.weights i' : ℝ)) ^ 4 ∂multinomialMeasure N q =
        ∫ m : ℕ, ((m : ℝ) - (N : ℝ) * (q.multinomialCellProbability i' : ℝ)) ^ 4
          ∂ProbabilityTheory.binomial N (q.multinomialCellProbability i') := by
      rw [← map_eval_multinomialMeasure N q i',
        integral_map (measurable_pi_apply i').aemeasurable
          (measurable_of_countable _).aestronglyMeasurable]
      simp only [StdSimplex.coe_multinomialCellProbability]
    rw [hmap_int]
    calc
      (∫ m : ℕ, ((m : ℝ) - (N : ℝ) * (q.multinomialCellProbability i' : ℝ)) ^ 4
          ∂ProbabilityTheory.binomial N (q.multinomialCellProbability i')) / (N : ℝ) ^ 4
        ≤ (4 * (N : ℝ) ^ 2) / (N : ℝ) ^ 4 :=
          div_le_div_of_nonneg_right (integral_sub_mean_pow_four_binomial_le N _) (by positivity)
      _ ≤ (16 * (N : ℝ) ^ 2) / (N : ℝ) ^ 4 :=
          div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (N : ℝ)]) (by positivity)
      _ = 16 / (N : ℝ) ^ 2 := by field_simp [hNne]
  have hZ3 : |∫ c, Z c ^ 3 ∂multinomialMeasure N q| ≤ 1 / (N : ℝ) ^ 2 := by
    simpa [pow_three, mul_assoc] using
      abs_integral_centered_three_multinomialMeasure_le hN q i' i' i'
  have hZ2 : ∫ c, Z c ^ 2 ∂multinomialMeasure N q ≤ 1 / (4 * (N : ℝ)) := by
    simpa [sq] using (le_abs_self _).trans (abs_integral_centered_two_multinomial_le hN q i' i')
  have hb := abs_wfBarCoord_le hp_nonneg hu i
  have hS0 : 0 ≤ mutTotal p := mutTotal_nonneg hp_nonneg
  have hb_sq : b ^ 2 ≤ mutTotal p ^ 2 := by nlinarith [abs_le.mp hb]
  have hb_pow4 : b ^ 4 ≤ mutTotal p ^ 4 := by nlinarith [sq_nonneg b, sq_nonneg (mutTotal p)]
  have hterm3 : -(4 * b * ∫ c, Z c ^ 3 ∂multinomialMeasure N q) ≤
      32 * mutTotal p / ((N : ℝ) * s) := by
    have habs : |4 * b * ∫ c, Z c ^ 3 ∂multinomialMeasure N q| ≤
        4 * mutTotal p * (1 / (N : ℝ) ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num)) hZ3 (abs_nonneg _)
        (by positivity)
    have hdiv : 1 / (N : ℝ) ^ 2 ≤ 1 / ((N : ℝ) * s) :=
      one_div_le_one_div_of_le (mul_pos hNpos hs_pos) (by nlinarith)
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 4 * mutTotal p)
    have hpos_r : 0 ≤ mutTotal p / ((N : ℝ) * s) := by positivity
    linarith [neg_le_abs (4 * b * ∫ c, Z c ^ 3 ∂multinomialMeasure N q),
      show 4 * mutTotal p * (1 / ((N : ℝ) * s)) = 4 * (mutTotal p / ((N : ℝ) * s)) by ring,
      show 32 * mutTotal p / ((N : ℝ) * s) = 32 * (mutTotal p / ((N : ℝ) * s)) by ring]
  have hterm2 :
      6 * b ^ 2 * ∫ c, Z c ^ 2 ∂multinomialMeasure N q ≤ 24 * mutTotal p ^ 2 / (N : ℝ) := by
    have h1 : 6 * b ^ 2 * ∫ c, Z c ^ 2 ∂multinomialMeasure N q ≤
        6 * mutTotal p ^ 2 * (1 / (4 * (N : ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hb_sq (by norm_num)) hZ2
        (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
    have hpos_r : 0 ≤ mutTotal p ^ 2 / (N : ℝ) := by positivity
    linarith [show 6 * mutTotal p ^ 2 * (1 / (4 * (N : ℝ))) =
        (3 / 2) * (mutTotal p ^ 2 / (N : ℝ)) by ring,
      show 24 * mutTotal p ^ 2 / (N : ℝ) = 24 * (mutTotal p ^ 2 / (N : ℝ)) by ring]
  have hrhs : (2 / s + mutTotal p) ^ 4 =
      16 / (N : ℝ) ^ 2 + 32 * mutTotal p / ((N : ℝ) * s) +
        24 * mutTotal p ^ 2 / (N : ℝ) + 8 * mutTotal p ^ 3 / s + mutTotal p ^ 4 := by
    rw [← hs_sq]; field_simp [hs_pos.ne']; ring
  have hpos2 : 0 ≤ 8 * mutTotal p ^ 3 / s := by positivity
  rw [hrhs]; linarith

/-- Upper bound $\bar{d}_{ijk\ell}(\bm{u}) \le (2 / \sqrt{N} + \Sigma)^4$ on the one-step fourth
absolute moment over the closed simplex. -/
theorem wfStepFourthAbs_le {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) {p : Fin K → ℝ}
    (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1) (i j k l : Fin (K - 1))
    {u : Fin (K - 1) → ℝ} (hu : u ∈ closedSimplex (K - 1)) :
    wfStepFourthAbs hK N hp_nonneg hp_sum i j k l u ≤
      (2 / Real.sqrt (N : ℝ) + mutTotal p) ^ 4 := by
  rw [wfStepFourthAbs_def]
  have hamgm (y : Fin (K - 1) → ℝ) :
      |(y i - u i) * (y j - u j) * (y k - u k) * (y l - u l)| ≤
        ((y i - u i) ^ 4 + (y j - u j) ^ 4 + (y k - u k) ^ 4 + (y l - u l) ^ 4) / 4 := by
    set a := y i - u i; set b := y j - u j; set c := y k - u k; set d := y l - u l
    rw [abs_mul, abs_mul, abs_mul]
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2),
      sq_nonneg (|a| * |b| - |c| * |d|), sq_abs a, sq_abs b, sq_abs c, sq_abs d]
  have hint := fun g : (Fin (K - 1) → ℝ) → ℝ ↦ integrable_wfStepLaw hK N hp_nonneg hp_sum u g
  calc
    ∫ y, |(y i - u i) * (y j - u j) * (y k - u k) * (y l - u l)|
        ∂wfStepLaw hK N hp_nonneg hp_sum u
      ≤ ∫ y, ((y i - u i) ^ 4 + (y j - u j) ^ 4 + (y k - u k) ^ 4 + (y l - u l) ^ 4) / 4
          ∂wfStepLaw hK N hp_nonneg hp_sum u := integral_mono (hint _) (hint _) hamgm
    _ = ((∫ y, (y i - u i) ^ 4 ∂wfStepLaw hK N hp_nonneg hp_sum u) +
          (∫ y, (y j - u j) ^ 4 ∂wfStepLaw hK N hp_nonneg hp_sum u) +
          (∫ y, (y k - u k) ^ 4 ∂wfStepLaw hK N hp_nonneg hp_sum u) +
          (∫ y, (y l - u l) ^ 4 ∂wfStepLaw hK N hp_nonneg hp_sum u)) / 4 := by
        rw [integral_div, integral_add (hint _) (hint _), integral_add (hint _) (hint _),
          integral_add (hint _) (hint _)]
    _ ≤ (2 / Real.sqrt (N : ℝ) + mutTotal p) ^ 4 := by
        linarith [integral_pow_four_coord_le hK hN hp_nonneg hp_sum i hu,
          integral_pow_four_coord_le hK hN hp_nonneg hp_sum j hu,
          integral_pow_four_coord_le hK hN hp_nonneg hp_sum k hu,
          integral_pow_four_coord_le hK hN hp_nonneg hp_sum l hu]

/-! ### Wright–Fisher $K$-th coordinate lower binomial tail bound -/

/-- Upper bound on the lower tail probability $\mathbb{P}_{\bm{u}}(U_K(1) \le M / N)$ for the
$K$-th allele frequency coordinate. -/
theorem wfStepLaw_last_le_div_prob_le {K N : ℕ} (hK : 1 ≤ K) (hN : 0 < N) (M : ℕ)
    {p : Fin K → ℝ} (hp_nonneg : ∀ m, 0 ≤ p m) (hp_sum : mutTotal p ≤ 1)
    (hSigmapK : 0 < mutTotal p - p ⟨K - 1, by omega⟩) {u : Fin (K - 1) → ℝ}
    (hu : u ∈ closedSimplex (K - 1)) :
    (wfStepLaw hK N hp_nonneg hp_sum u
      {y | 1 - ∑ i : Fin (K - 1), y i ≤ (M : ℝ) / (N : ℝ)}).toReal ≤
      ((M + 1 : ℝ) * (N : ℝ) ^ M / (mutTotal p - p ⟨K - 1, by omega⟩) ^ M) *
        (1 - (1 - ∑ i : Fin (K - 1), u i) * (1 - mutTotal p)) ^ N := by
  set q := wfOffspringSimplex hK hp_nonneg hp_sum u
  let _ := isProbabilityMeasure_multinomialMeasure N q
  let lastIdx : Fin K := ⟨K - 1, by omega⟩
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hS_meas : MeasurableSet {y : Fin (K - 1) → ℝ |
      1 - ∑ i : Fin (K - 1), y i ≤ (M : ℝ) / (N : ℝ)} :=
    isClosed_Iic.measurableSet.preimage (by fun_prop : Continuous fun y : Fin (K - 1) → ℝ ↦
      1 - ∑ i : Fin (K - 1), y i).measurable
  have hmeas_eq :
      wfStepLaw hK N hp_nonneg hp_sum u
          {y | 1 - ∑ i : Fin (K - 1), y i ≤ (M : ℝ) / (N : ℝ)} =
        ProbabilityTheory.binomial N (q.multinomialCellProbability lastIdx)
          {j : ℕ | (j : ℝ) / (N : ℝ) ≤ (M : ℝ) / (N : ℝ)} := by
    rw [wfStepLaw_def, Measure.map_apply (measurable_countsToSimplex K N) hS_meas,
      ← map_eval_multinomialMeasure N q lastIdx,
      Measure.map_apply (measurable_pi_apply lastIdx) MeasurableSet.of_discrete]
    have hfull : ∀ᵐ c ∂multinomialMeasure N q, ∑ m : Fin K, c m = N := by
      rw [ae_iff]
      change multinomialMeasure N q {c : Fin K → ℕ | ∑ m, c m = N}ᶜ = 0
      rw [prob_compl_eq_zero_iff MeasurableSet.of_discrete]; exact multinomialMeasure_sum_eq N q
    refine measure_congr ?_
    filter_upwards [hfull] with c hc
    have hsum_cast : (∑ i : Fin (K - 1), (c ⟨i.1, by omega⟩ : ℝ)) + (c lastIdx : ℝ) = (N : ℝ) := by
      have hnat := sum_fin_split hK c; rw [hc] at hnat; exact_mod_cast hnat.symm
    have hcoord : 1 - ∑ i : Fin (K - 1), countsToSimplex K N c i = (c lastIdx : ℝ) / (N : ℝ) := by
      simp only [countsToSimplex_apply, ← Finset.sum_div]; field_simp [hNne]; linarith
    change (1 - ∑ i : Fin (K - 1), countsToSimplex K N c i ≤ (M : ℝ) / (N : ℝ)) ↔
      ((c lastIdx : ℝ) / (N : ℝ) ≤ (M : ℝ) / (N : ℝ))
    rw [hcoord]
  rw [hmeas_eq]
  have hu' := mem_closedSimplex_iff.mp hu
  have huK1 : 1 - ∑ i : Fin (K - 1), u i ≤ 1 := by
    have hsum : 0 ≤ ∑ i : Fin (K - 1), u i := Finset.sum_nonneg fun i _ ↦ hu'.1 i
    linarith
  have hq : (q.multinomialCellProbability lastIdx : ℝ) =
      (1 - ∑ i : Fin (K - 1), u i) * (1 - mutTotal p) + p lastIdx := by
    rw [StdSimplex.coe_multinomialCellProbability,
      wfOffspringSimplex_weights_of_mem hK hp_nonneg hp_sum hu, wfOffspringProb_apply,
      wfFullCoord_last hK]
  exact binomial_le_div_prob_le hN M (sub_nonneg.mpr hu'.2) huK1 (hp_nonneg lastIdx) hSigmapK
    hp_sum _ hq

/-- Corollary of `wfStepLaw_last_le_div_prob_le` for $K \ge 2$ and strictly positive mutation
probabilities $p_m > 0$. -/
theorem wfStepLaw_last_le_div_prob_le_of_pos {K N : ℕ} (hK : 2 ≤ K) (hN : 0 < N) (M : ℕ)
    {p : Fin K → ℝ} (hp_pos : ∀ m, 0 < p m) (hp_sum : mutTotal p ≤ 1) {u : Fin (K - 1) → ℝ}
    (hu : u ∈ closedSimplex (K - 1)) :
    (wfStepLaw (by omega : 1 ≤ K) N (fun m ↦ (hp_pos m).le) hp_sum u
      {y | 1 - ∑ i : Fin (K - 1), y i ≤ (M : ℝ) / (N : ℝ)}).toReal ≤
      ((M + 1 : ℝ) * (N : ℝ) ^ M / (mutTotal p - p ⟨K - 1, by omega⟩) ^ M) *
        (1 - (1 - ∑ i : Fin (K - 1), u i) * (1 - mutTotal p)) ^ N :=
  wfStepLaw_last_le_div_prob_le (by omega) hN M (fun m ↦ (hp_pos m).le) hp_sum
    (mutTotal_sub_pos hK hp_pos ⟨K - 1, by omega⟩) hu

end Papers.arxiv_2312_10831
