module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raashid Altaf, Pravesh Biyani, "Stochastic
   Trip Planning in High Dimensional Public Transit Network", arXiv:2306.15941v1,
   https://arxiv.org/abs/2306.15941v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Density
public import Mathlib.Probability.Moments.Variance

/-!
# Public Transit Network Model, Optimality Index, and Graph Examples

Formalizes the transit network digraph model, dynamic and static path lengths, shortest-path CDF,
optimality-index and variance-regularized selection, transfer probability, hub vs non-hub
classification, ETA-shifted ranked travel times, 100 m GPS stop-visit filtering, and concrete
witnesses from Altaf and Biyani, "Stochastic Trip Planning in High Dimensional Public Transit
Network", under standard Lean axioms.

## Main declarations

- `TransitNetwork`, `IsDirectedEdgePath`, `StochasticTransitNetwork`: digraph transit network,
  route edge sequences, probability space, and stochastic edge weights.
- `arrivalTimeFrom`, `arrivalTime`, `dynamicPathLengthFrom`, `dynamicPathLength`,
  `staticPathLength`, `dynamicPathLength_eq_final_arrivalTime`: arrival times, dynamic/static
  path lengths, and telescoping identity.
- `minPathLength`, `cdfMinPathLength_eq_one_sub_prob_forall_gt`,
  `cdfMinPathLength_eq_one_sub_lintegral_pdf`, `cdfMinPathLength_real_eq_one_sub_integral_pdf`:
  shortest-path random variable and CDF formulas.
- `optimalityIndex`, `sum_optimalityIndex_le_one`, `exists_max_optimalityIndex`,
  `nearOptimalPaths`, `nearOptimalPaths_nonempty`, `exists_minVariance_nearOptimal`:
  optimality index bounds and variance-regularized selection.
- `transferProb`, `IsNonHubNode`, `IsHubNode`, `exGraph`, `exTransitNetwork`,
  `exStochasticNetwork`, `hubNonHubGraph`, `hubNonHubNetwork`: transfer probability, hub/non-hub
  classification, and concrete graph/network witnesses.
- `rankedTravelTime`, `ValidTransferETAs`, `euclideanDistSq2D`, `euclideanDist2D`,
  `isValidStopVisit`: ETA-shifted travel times and 100 m GPS proximity filter.

## Source correspondence (`main.tex`)

- Sec. 3.1 (`\ref{subsec: Network Def}`): `TransitNetwork`, `IsDirectedEdgePath`.
- Sec. 3.2 (Eq. (1)–(4)): `StochasticTransitNetwork`, `arrivalTime`, `dynamicPathLength`,
  `staticPathLength`, `dynamicPathLength_eq_final_arrivalTime`, `minPathLength`,
  `cdfMinPathLength_eq_one_sub_prob_forall_gt`, `cdfMinPathLength_eq_one_sub_lintegral_pdf`.
- Sec. 3.3 (`\ref{subsec:obj-func}`): `optimalityIndex`, `sum_optimalityIndex_le_one`,
  `exists_max_optimalityIndex`, `nearOptimalPaths`, `exists_minVariance_nearOptimal`.
- Sec. 4.4 (Fig. 2 `fig:ex_graph`, Eq. (6), Fig. 3 `fig:hub_nhub`): `transferProb`,
  `exGraph`, `exTransitNetwork`, `exStochasticNetwork`, `IsNonHubNode`, `IsHubNode`,
  `hubNonHubGraph`, `hubNonHubNetwork`.
- Sec. 4.6 (Eq. (7)–(8)): `rankedTravelTime`, `ValidTransferETAs`,
  `optimalityIndex_rankedTravelTime_eq`.
- Sec. 5.1: `euclideanDistSq2D`, `euclideanDist2D`, `minStopDist2D`, `isValidStopVisit`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_15941

section TransitNetwork

/-- A list `es : List (V × V)` is a directed edge path from `s` to `t` in `D` if consecutive
edges share endpoints and each edge is an arc of `D`. -/
def IsDirectedEdgePath {V : Type*} (D : Digraph V) : V → V → List (V × V) → Prop
  | s, t, [] => s = t
  | s, t, e :: es => e.1 = s ∧ D.Adj e.1 e.2 ∧ IsDirectedEdgePath D e.2 t es
/-- Characterization of an empty directed edge path. -/
@[simp, grind =] theorem isDirectedEdgePath_nil {V : Type*} (D : Digraph V) (s t : V) :
    IsDirectedEdgePath D s t [] ↔ s = t := .rfl
/-- Characterization of a cons directed edge path. -/
@[simp, grind =] theorem isDirectedEdgePath_cons {V : Type*} (D : Digraph V) (s t : V)
    (e : V × V) (es : List (V × V)) : IsDirectedEdgePath D s t (e :: es) ↔
      e.1 = s ∧ D.Adj e.1 e.2 ∧ IsDirectedEdgePath D e.2 t es := .rfl
/-- Every edge occurring in a directed edge path is an arc of `D`. -/
theorem IsDirectedEdgePath.adj_of_mem {V : Type*} {D : Digraph V} {s t : V}
    {es : List (V × V)} (h : IsDirectedEdgePath D s t es) : ∀ e ∈ es, D.Adj e.1 e.2 := by
  induction es generalizing s with
  | nil => intro _ he; cases he
  | cons _ _ ih =>
    rcases h with ⟨_, hadj, htail⟩
    intro e he; rcases List.mem_cons.mp he with rfl | hm; exacts [hadj, ih htail e hm]
/-- Concatenating two directed edge paths yields a directed edge path. -/
theorem IsDirectedEdgePath.append {V : Type*} {D : Digraph V} {s u t : V}
    {es₁ es₂ : List (V × V)} (h₁ : IsDirectedEdgePath D s u es₁)
    (h₂ : IsDirectedEdgePath D u t es₂) : IsDirectedEdgePath D s t (es₁ ++ es₂) := by
  induction es₁ generalizing s with
  | nil => rcases h₁ with rfl; exact h₂
  | cons _ _ ih => rcases h₁ with ⟨hstart, hadj, hrest⟩; exact ⟨hstart, hadj, ih hrest⟩

/-- A public transit network over stop type `V`, with underlying digraph of stops and direct
edges together with a finite collection of transit routes given as valid edge lists. -/
@[ext] structure TransitNetwork (V : Type*) where
  /-- Underlying directed graph whose arcs `(u, v)` connect consecutive stops. -/
  digraph : Digraph V
  /-- Finite set of routes, each represented as a sequence of directed edges. -/
  routes : Finset (List (V × V))
  /-- Every edge on every route is a valid arc of `digraph`. -/
  routes_valid : ∀ r ∈ routes, ∀ e ∈ r, digraph.Adj e.1 e.2

/-- A stochastic transit network equipping a `TransitNetwork V` with a probability space `(Ω, P)`
and a time-dependent stochastic edge-weight process `weight e t ω`. -/
@[ext] structure StochasticTransitNetwork (V Ω : Type*) [MeasurableSpace Ω]
    extends TransitNetwork V where
  /-- Underlying probability measure on sample trajectories `Ω`. -/
  P : Measure Ω
  /-- Proof that `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- Edge-weight random process `w_e(t, ω)` indexed by edge `e`, time `t`, and outcome `ω`. -/
  weight : V × V → ℝ → Ω → ℝ
  /-- Measurability of the edge weight in `ω` for each fixed edge and time. -/
  measurable_weight : ∀ e t, Measurable (weight e t)

/-- Expose `IsProbabilityMeasure` on the measure carried by a `StochasticTransitNetwork`. -/
instance instIsProbabilityMeasureStochasticTransitNetwork {V Ω : Type*} [MeasurableSpace Ω]
    (N : StochasticTransitNetwork V Ω) : IsProbabilityMeasure N.P := N.isProbabilityMeasure

end TransitNetwork

section DynamicAndStaticPathLength

variable {V Ω : Type*} [MeasurableSpace Ω]

/-- Arrival time at step `j` along edge sequence `es` starting at initial query time `t₀`. -/
def arrivalTimeFrom (N : StochasticTransitNetwork V Ω) : List (V × V) → ℝ → ℕ → Ω → ℝ
  | [], t₀, _, _ => t₀
  | _ :: _, t₀, 0, _ => t₀
  | e :: es, t₀, j + 1, ω => arrivalTimeFrom N es (t₀ + N.weight e t₀ ω) j ω
/-- Arrival time at step `j` along edge sequence `es` starting at `τ₀ = 0`. -/
def arrivalTime (N : StochasticTransitNetwork V Ω) (es : List (V × V)) (j : ℕ) (ω : Ω) : ℝ :=
  arrivalTimeFrom N es 0 j ω
/-- Definitional unfolding of `arrivalTime`. -/
lemma arrivalTime_def (N : StochasticTransitNetwork V Ω) (es : List (V × V)) (j : ℕ) (ω : Ω) :
    arrivalTime N es j ω = arrivalTimeFrom N es 0 j ω := rfl
/-- Arrival time along an empty edge list remains `t₀`. -/
@[simp, grind =] theorem arrivalTimeFrom_nil (N : StochasticTransitNetwork V Ω) (t₀ : ℝ) (j : ℕ)
    (ω : Ω) : arrivalTimeFrom N [] t₀ j ω = t₀ := by cases j <;> rfl
/-- Arrival time at step `0` is the initial time `t₀`. -/
@[simp, grind =] theorem arrivalTimeFrom_zero (N : StochasticTransitNetwork V Ω)
    (es : List (V × V)) (t₀ : ℝ) (ω : Ω) : arrivalTimeFrom N es t₀ 0 ω = t₀ := by cases es <;> rfl
/-- Step equation for `arrivalTimeFrom` on a nonempty edge list. -/
@[simp, grind =] theorem arrivalTimeFrom_cons_succ (N : StochasticTransitNetwork V Ω)
    (e : V × V) (es : List (V × V)) (t₀ : ℝ) (j : ℕ) (ω : Ω) :
    arrivalTimeFrom N (e :: es) t₀ (j + 1) ω =
      arrivalTimeFrom N es (t₀ + N.weight e t₀ ω) j ω := rfl
/-- Arrival time along an empty edge list starting from `0` is `0`. -/
@[simp, grind =] theorem arrivalTime_nil (N : StochasticTransitNetwork V Ω) (j : ℕ) (ω : Ω) :
    arrivalTime N [] j ω = 0 := arrivalTimeFrom_nil N 0 j ω
/-- Arrival time at step `0` starting from `0` is `0`. -/
@[simp, grind =] theorem arrivalTime_zero (N : StochasticTransitNetwork V Ω)
    (es : List (V × V)) (ω : Ω) : arrivalTime N es 0 ω = 0 := arrivalTimeFrom_zero N es 0 ω
/-- Step equation for `arrivalTime` on a nonempty edge list starting from `0`. -/
@[simp, grind =] theorem arrivalTime_cons_succ (N : StochasticTransitNetwork V Ω)
    (e : V × V) (es : List (V × V)) (j : ℕ) (ω : Ω) :
    arrivalTime N (e :: es) (j + 1) ω = arrivalTimeFrom N es (N.weight e 0 ω) j ω := by
  simp [arrivalTime_def]

/-- Inductive recurrence `τ_{j+1} = τ_j + w_{e_j}(τ_j, ω)` for `j < es.length`. -/
theorem arrivalTimeFrom_succ (N : StochasticTransitNetwork V Ω) (es : List (V × V))
    (t₀ : ℝ) {j : ℕ} (hj : j < es.length) (ω : Ω) :
    arrivalTimeFrom N es t₀ (j + 1) ω =
      arrivalTimeFrom N es t₀ j ω + N.weight es[j] (arrivalTimeFrom N es t₀ j ω) ω := by
  induction es generalizing t₀ j with
  | nil => simp at hj
  | cons e es ih =>
    cases j with
    | zero => simp
    | succ k => simpa using ih (t₀ + N.weight e t₀ ω) (Nat.lt_of_succ_lt_succ hj)
/-- Inductive recurrence `τ_{j+1} = τ_j + w_{e_j}(τ_j, ω)` starting from `τ₀ = 0`. -/
theorem arrivalTime_succ (N : StochasticTransitNetwork V Ω) (es : List (V × V))
    {j : ℕ} (hj : j < es.length) (ω : Ω) :
    arrivalTime N es (j + 1) ω = arrivalTime N es j ω + N.weight es[j] (arrivalTime N es j ω) ω :=
  arrivalTimeFrom_succ N es 0 hj ω

/-- Dynamic total length of edge sequence `es` starting at initial query time `t₀`. -/
def dynamicPathLengthFrom (N : StochasticTransitNetwork V Ω) : List (V × V) → ℝ → Ω → ℝ
  | [], _, _ => 0
  | e :: es, t₀, ω => N.weight e t₀ ω + dynamicPathLengthFrom N es (t₀ + N.weight e t₀ ω) ω
/-- Dynamic total length of edge sequence `es` starting at `τ₀ = 0`. -/
def dynamicPathLength (N : StochasticTransitNetwork V Ω) (es : List (V × V)) (ω : Ω) : ℝ :=
  dynamicPathLengthFrom N es 0 ω
/-- Definitional unfolding of `dynamicPathLength`. -/
lemma dynamicPathLength_def (N : StochasticTransitNetwork V Ω) (es : List (V × V)) (ω : Ω) :
    dynamicPathLength N es ω = dynamicPathLengthFrom N es 0 ω := rfl
/-- Dynamic length of the empty edge list is `0`. -/
@[simp, grind =] theorem dynamicPathLengthFrom_nil (N : StochasticTransitNetwork V Ω)
    (t₀ : ℝ) (ω : Ω) : dynamicPathLengthFrom N [] t₀ ω = 0 := rfl
/-- Dynamic length step on `e :: es`. -/
@[simp, grind =] theorem dynamicPathLengthFrom_cons (N : StochasticTransitNetwork V Ω)
    (e : V × V) (es : List (V × V)) (t₀ : ℝ) (ω : Ω) :
    dynamicPathLengthFrom N (e :: es) t₀ ω =
      N.weight e t₀ ω + dynamicPathLengthFrom N es (t₀ + N.weight e t₀ ω) ω := rfl
/-- Dynamic length of the empty edge list starting from `0` is `0`. -/
@[simp, grind =] theorem dynamicPathLength_nil (N : StochasticTransitNetwork V Ω) (ω : Ω) :
    dynamicPathLength N [] ω = 0 := rfl
/-- Dynamic length step on `e :: es` starting from `0`. -/
@[simp, grind =] theorem dynamicPathLength_cons (N : StochasticTransitNetwork V Ω)
    (e : V × V) (es : List (V × V)) (ω : Ω) :
    dynamicPathLength N (e :: es) ω =
      N.weight e 0 ω + dynamicPathLengthFrom N es (N.weight e 0 ω) ω := by
  simp [dynamicPathLength_def]

/-- Dynamic path length from `t₀` equals the sum of edge weights at the arrival times. -/
theorem dynamicPathLengthFrom_eq_sum (N : StochasticTransitNetwork V Ω) (es : List (V × V))
    (t₀ : ℝ) (ω : Ω) :
    dynamicPathLengthFrom N es t₀ ω =
      ∑ j : Fin es.length, N.weight es[j] (arrivalTimeFrom N es t₀ j ω) ω := by
  induction es generalizing t₀ with
  | nil => simp
  | cons e es ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, dynamicPathLengthFrom_cons, Fin.val_zero,
      arrivalTimeFrom_zero, Fin.val_succ, arrivalTimeFrom_cons_succ]
    congr 1; exact ih (t₀ + N.weight e t₀ ω)
/-- Dynamic path length starting from `0` equals the sum of edge weights at arrival times. -/
theorem dynamicPathLength_eq_sum (N : StochasticTransitNetwork V Ω) (es : List (V × V)) (ω : Ω) :
    dynamicPathLength N es ω = ∑ j : Fin es.length, N.weight es[j] (arrivalTime N es j ω) ω :=
  dynamicPathLengthFrom_eq_sum N es 0 ω
/-- Telescoping identity: initial time plus dynamic path length equals final arrival time. -/
theorem add_dynamicPathLengthFrom_eq_final_arrivalTimeFrom (N : StochasticTransitNetwork V Ω)
    (es : List (V × V)) (t₀ : ℝ) (ω : Ω) :
    t₀ + dynamicPathLengthFrom N es t₀ ω = arrivalTimeFrom N es t₀ es.length ω := by
  induction es generalizing t₀ with
  | nil => simp
  | cons e es ih =>
    simp only [dynamicPathLengthFrom_cons, List.length_cons, arrivalTimeFrom_cons_succ]
    rw [← add_assoc]; exact ih (t₀ + N.weight e t₀ ω)
/-- Telescoping identity from `τ₀ = 0`: dynamic path length equals the final arrival time. -/
theorem dynamicPathLength_eq_final_arrivalTime (N : StochasticTransitNetwork V Ω)
    (es : List (V × V)) (ω : Ω) : dynamicPathLength N es ω = arrivalTime N es es.length ω := by
  simpa [dynamicPathLength, arrivalTime] using
    add_dynamicPathLengthFrom_eq_final_arrivalTimeFrom N es 0 ω

/-- Static path length evaluating every edge weight at a fixed query time `t`. -/
def staticPathLength (N : StochasticTransitNetwork V Ω) (es : List (V × V))
    (t : ℝ) (ω : Ω) : ℝ := (es.map fun e ↦ N.weight e t ω).sum
/-- Definitional unfolding of `staticPathLength`. -/
lemma staticPathLength_def (N : StochasticTransitNetwork V Ω) (es : List (V × V))
    (t : ℝ) (ω : Ω) : staticPathLength N es t ω = (es.map fun e ↦ N.weight e t ω).sum := rfl
/-- Static length of the empty edge list is `0`. -/
@[simp, grind =] theorem staticPathLength_nil (N : StochasticTransitNetwork V Ω)
    (t : ℝ) (ω : Ω) : staticPathLength N [] t ω = 0 := rfl
/-- Static length step on `e :: es`. -/
@[simp, grind =] theorem staticPathLength_cons (N : StochasticTransitNetwork V Ω)
    (e : V × V) (es : List (V × V)) (t : ℝ) (ω : Ω) :
    staticPathLength N (e :: es) t ω = N.weight e t ω + staticPathLength N es t ω := rfl
/-- Indexed sum form of `staticPathLength`. -/
theorem staticPathLength_eq_sum (N : StochasticTransitNetwork V Ω) (es : List (V × V))
    (t : ℝ) (ω : Ω) : staticPathLength N es t ω = ∑ j : Fin es.length, N.weight es[j] t ω := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [staticPathLength_cons, ih]; simp_rw [List.length_cons]; rw [Fin.sum_univ_succ]; rfl
/-- When edge weights along `es` are time-independent at `ω`, dynamic and static lengths agree. -/
theorem dynamicPathLengthFrom_eq_staticPathLength_of_timeIndep
    (N : StochasticTransitNetwork V Ω) (es : List (V × V)) (t₀ : ℝ) (ω : Ω)
    (htime : ∀ e ∈ es, ∀ t₁ t₂ : ℝ, N.weight e t₁ ω = N.weight e t₂ ω) :
    dynamicPathLengthFrom N es t₀ ω = staticPathLength N es t₀ ω := by
  induction es generalizing t₀ with
  | nil => simp
  | cons e es ih =>
    have hr : ∀ e' ∈ es, ∀ t₁ t₂, N.weight e' t₁ ω = N.weight e' t₂ ω :=
      fun e' he' ↦ htime e' (List.mem_cons_of_mem e he')
    rw [dynamicPathLengthFrom_cons, staticPathLength_cons, ih _ hr]
    congr 1; rw [staticPathLength_def, staticPathLength_def]
    congr 1; exact List.map_congr_left fun a ha ↦ hr a ha _ _

/-- For each fixed time `t`, `ω ↦ staticPathLength N es t ω` is measurable. -/
theorem measurable_staticPathLength (N : StochasticTransitNetwork V Ω) (es : List (V × V))
    (t : ℝ) : Measurable (staticPathLength N es t) := by
  induction es with
  | nil => change Measurable (fun _ : Ω ↦ (0 : ℝ)); exact measurable_const
  | cons e es ih =>
    rw [show staticPathLength N (e :: es) t = fun ω ↦ N.weight e t ω + staticPathLength N es t ω
      from funext (staticPathLength_cons N e es t)]
    exact (N.measurable_weight e t).add ih
/-- Under joint measurability of edge weights in `(t, ω)`, `arrivalTimeFrom` is measurable. -/
theorem measurable_arrivalTimeFrom (N : StochasticTransitNetwork V Ω)
    (hjoint : ∀ e, Measurable (Function.uncurry (N.weight e)))
    (es : List (V × V)) (j : ℕ) {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (fun ω ↦ arrivalTimeFrom N es (f ω) j ω) := by
  induction es generalizing j f with
  | nil => simpa using hf
  | cons e es ih =>
    cases j <;> [simpa using hf; exact ih _ (hf.add ((hjoint e).comp (hf.prodMk measurable_id)))]
/-- Under joint measurability of edge weights, `dynamicPathLengthFrom` is measurable. -/
theorem measurable_dynamicPathLengthFrom (N : StochasticTransitNetwork V Ω)
    (hjoint : ∀ e, Measurable (Function.uncurry (N.weight e)))
    (es : List (V × V)) {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (fun ω ↦ dynamicPathLengthFrom N es (f ω) ω) := by
  induction es generalizing f with
  | nil => change Measurable (fun _ : Ω ↦ (0 : ℝ)); exact measurable_const
  | cons e es ih =>
    have hw : Measurable (fun ω ↦ N.weight e (f ω) ω) := (hjoint e).comp (hf.prodMk measurable_id)
    exact hw.add (ih (hf.add hw))
/-- Under joint measurability of edge weights, `dynamicPathLength` is measurable. -/
theorem measurable_dynamicPathLength (N : StochasticTransitNetwork V Ω)
    (hjoint : ∀ e, Measurable (Function.uncurry (N.weight e))) (es : List (V × V)) :
    Measurable (dynamicPathLength N es) :=
  measurable_dynamicPathLengthFrom N hjoint es measurable_const

end DynamicAndStaticPathLength

section ShortestPathCDF

/-- Minimum path length `M = min_i L_i(ω)` across `p` candidate paths (`p ≠ 0`). -/
def minPathLength {Ω : Type*} {p : ℕ} [NeZero p] (L : Fin p → Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ L i ω)
/-- Definitional unfolding of `minPathLength`. -/
lemma minPathLength_def {Ω : Type*} {p : ℕ} [NeZero p] (L : Fin p → Ω → ℝ) (ω : Ω) :
    minPathLength L ω = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ L i ω) := rfl
/-- `minPathLength L ω` is at most every individual path length `L i ω`. -/
theorem minPathLength_le {Ω : Type*} {p : ℕ} [NeZero p] (L : Fin p → Ω → ℝ) (ω : Ω) (i : Fin p) :
    minPathLength L ω ≤ L i ω := Finset.inf'_le (fun i ↦ L i ω) (mem_univ i)
/-- Lower bound characterization of `minPathLength`. -/
theorem le_minPathLength_iff {Ω : Type*} {p : ℕ} [NeZero p] (L : Fin p → Ω → ℝ) (ω : Ω) (l : ℝ) :
    l ≤ minPathLength L ω ↔ ∀ i : Fin p, l ≤ L i ω := by simp [minPathLength]
/-- Strict lower bound characterization of `minPathLength`. -/
theorem lt_minPathLength_iff {Ω : Type*} {p : ℕ} [NeZero p] (L : Fin p → Ω → ℝ) (ω : Ω) (l : ℝ) :
    l < minPathLength L ω ↔ ∀ i : Fin p, l < L i ω := by simp [minPathLength]
/-- Upper bound characterization: `min_i L_i(ω) ≤ l` iff some path has length `≤ l`. -/
theorem minPathLength_le_iff {Ω : Type*} {p : ℕ} [NeZero p] (L : Fin p → Ω → ℝ) (ω : Ω) (l : ℝ) :
    minPathLength L ω ≤ l ↔ ∃ i : Fin p, L i ω ≤ l := by
  rw [← not_lt, lt_minPathLength_iff]; push Not; rfl
private lemma set_minPathLength_le_eq_compl_forall_lt {Ω : Type*} {p : ℕ} [NeZero p]
    (L : Fin p → Ω → ℝ) (l : ℝ) : {ω | minPathLength L ω ≤ l} = {ω | ∀ i : Fin p, l < L i ω}ᶜ := by
  ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, ← lt_minPathLength_iff, not_lt]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Measurability of `minPathLength` when every candidate path length is measurable. -/
theorem measurable_minPathLength {p : ℕ} [NeZero p] {L : Fin p → Ω → ℝ}
    (hL : ∀ i, Measurable (L i)) : Measurable (minPathLength L) := by
  refine measurable_of_Iic fun l ↦ ?_
  rw [show minPathLength L ⁻¹' Set.Iic l = ⋃ i : Fin p, {ω | L i ω ≤ l} by
    ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact minPathLength_le_iff L ω l]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_le (hL i) measurable_const
private lemma measurableSet_forall_lt {p : ℕ} {L : Fin p → Ω → ℝ} (hL : ∀ i, Measurable (L i))
    (l : ℝ) : MeasurableSet {ω | ∀ i : Fin p, l < L i ω} := by
  rw [show {ω | ∀ i : Fin p, l < L i ω} = ⋂ i : Fin p, {ω | l < L i ω} by ext ω; simp]
  exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (hL i)
private lemma prob_compl_of_nullMeasurable {P : Measure Ω} [IsProbabilityMeasure P]
    {s : Set Ω} (hs : NullMeasurableSet s P) : P sᶜ = 1 - P s :=
  ENNReal.eq_sub_of_add_eq (measure_ne_top P s)
    (add_comm (P s) (P sᶜ) ▸ by simpa [measure_univ] using measure_add_measure_compl₀ hs)
private lemma probReal_compl_of_nullMeasurable {P : Measure Ω} [IsProbabilityMeasure P]
    {s : Set Ω} (hs : NullMeasurableSet s P) : P.real sᶜ = 1 - P.real s := by
  have h := congrArg ENNReal.toReal (prob_compl_of_nullMeasurable hs)
  rw [ENNReal.toReal_sub_of_le ((measure_mono (Set.subset_univ s)).trans_eq measure_univ)
    ENNReal.one_ne_top] at h
  simpa [Measure.real] using h
/-- Extended-nonnegative CDF complement identity `P[M ≤ l] = 1 - P[∀ i, l < L_i]`. -/
theorem cdfMinPathLength_ennreal_eq_one_sub_prob_forall_gt {p : ℕ} [NeZero p]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : Fin p → Ω → ℝ}
    (hL : ∀ i, Measurable (L i)) (l : ℝ) :
    P {ω | minPathLength L ω ≤ l} = 1 - P {ω | ∀ i : Fin p, l < L i ω} :=
  set_minPathLength_le_eq_compl_forall_lt L l ▸
    prob_compl_of_nullMeasurable (measurableSet_forall_lt hL l).nullMeasurableSet
/-- Real-valued CDF complement identity `P.real[M ≤ l] = 1 - P.real[∀ i, l < L_i]`. -/
theorem cdfMinPathLength_eq_one_sub_prob_forall_gt {p : ℕ} [NeZero p]
    (P : Measure Ω) [IsProbabilityMeasure P] {L : Fin p → Ω → ℝ}
    (hL : ∀ i, Measurable (L i)) (l : ℝ) :
    P.real {ω | minPathLength L ω ≤ l} = 1 - P.real {ω | ∀ i : Fin p, l < L i ω} :=
  set_minPathLength_le_eq_compl_forall_lt L l ▸
    probReal_compl_of_nullMeasurable (measurableSet_forall_lt hL l).nullMeasurableSet

/-- Joint-density `ENNReal` integral formula for the shortest-path CDF with respect to product
Lebesgue measure `Measure.pi`. -/
theorem cdfMinPathLength_eq_one_sub_lintegral_pdf {p : ℕ} [NeZero p]
    (P : Measure Ω) [IsProbabilityMeasure P] (L : Fin p → Ω → ℝ)
    [HasPDF (fun ω i ↦ L i ω) P (Measure.pi fun _ : Fin p ↦ (volume : Measure ℝ))] (l : ℝ) :
    P {ω | minPathLength L ω ≤ l} =
      1 - ∫⁻ x in Set.univ.pi (fun _ : Fin p ↦ Set.Ioi l),
        pdf (fun ω i ↦ L i ω) P (Measure.pi fun _ : Fin p ↦ volume) x
          ∂(Measure.pi fun _ : Fin p ↦ volume) := by
  let X : Ω → Fin p → ℝ := fun ω i ↦ L i ω
  let μ : Measure (Fin p → ℝ) := Measure.pi fun _ : Fin p ↦ volume
  let box : Set (Fin p → ℝ) := Set.univ.pi fun _ : Fin p ↦ Set.Ioi l
  have hbox : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  have hpre : X ⁻¹' box = {ω | ∀ i : Fin p, l < L i ω} := by ext ω; simp [X, box]
  rw [set_minPathLength_le_eq_compl_forall_lt, prob_compl_of_nullMeasurable
      (hpre ▸ (HasPDF.aemeasurable X P μ).nullMeasurableSet_preimage hbox),
    ← hpre, ← Measure.map_apply_of_aemeasurable (HasPDF.aemeasurable X P μ) hbox,
    map_eq_setLIntegral_pdf X P μ hbox]
/-- Joint-density real Bochner integral formula for the shortest-path CDF. -/
theorem cdfMinPathLength_real_eq_one_sub_integral_pdf {p : ℕ} [NeZero p]
    (P : Measure Ω) [IsProbabilityMeasure P] (L : Fin p → Ω → ℝ)
    [HasPDF (fun ω i ↦ L i ω) P (Measure.pi fun _ : Fin p ↦ (volume : Measure ℝ))] (l : ℝ) :
    P.real {ω | minPathLength L ω ≤ l} =
      1 - ∫ x in Set.univ.pi (fun _ : Fin p ↦ Set.Ioi l),
        (pdf (fun ω i ↦ L i ω) P (Measure.pi fun _ : Fin p ↦ volume) x).toReal
          ∂(Measure.pi fun _ : Fin p ↦ volume) := by
  let X : Ω → Fin p → ℝ := fun ω i ↦ L i ω
  let μ : Measure (Fin p → ℝ) := Measure.pi fun _ : Fin p ↦ volume
  let box : Set (Fin p → ℝ) := Set.univ.pi fun _ : Fin p ↦ Set.Ioi l
  have hbox : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  have h_eq : (∫⁻ x in box, pdf X P μ x ∂μ).toReal = ∫ x in box, (pdf X P μ x).toReal ∂μ :=
    (integral_toReal (measurable_pdf X P μ).aemeasurable.restrict
      (ae_restrict_of_ae pdf.ae_lt_top)).symm
  have h_toReal := congrArg ENNReal.toReal (cdfMinPathLength_eq_one_sub_lintegral_pdf P L l)
  have hle : ∫⁻ x in box, pdf X P μ x ∂μ ≤ 1 := by
    rw [← map_eq_setLIntegral_pdf X P μ hbox,
      Measure.map_apply_of_aemeasurable (HasPDF.aemeasurable X P μ) hbox]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top] at h_toReal
  simpa [Measure.real, h_eq] using h_toReal
end ShortestPathCDF

section OptimalityIndex
/-- Removing one index from `Fin k` with `2 ≤ k` leaves a nonempty finset. -/
theorem erase_univ_nonempty {k : ℕ} (hk : 2 ≤ k) (j : Fin k) : (Finset.univ.erase j).Nonempty := by
  refine ⟨⟨if (j : ℕ) = 0 then 1 else 0, by split_ifs <;> omega⟩,
    Finset.mem_erase.mpr ⟨?_, mem_univ _⟩⟩
  intro h; have hv := congrArg Fin.val h; dsimp at hv; split_ifs at hv <;> omega
/-- Strict-minimum events `{ω | ∀ i ≠ j, L j ω < L i ω}` are pairwise disjoint across `j`. -/
theorem strictMinEvent_pairwise_disjoint {Ω : Type*} {k : ℕ} (L : Fin k → Ω → ℝ) :
    Pairwise fun j₁ j₂ : Fin k ↦ Disjoint {ω | ∀ i : Fin k, i ≠ j₁ → L j₁ ω < L i ω}
      {ω | ∀ i : Fin k, i ≠ j₂ → L j₂ ω < L i ω} := fun _ _ hne ↦
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ lt_asymm (h₁ _ hne.symm) (h₂ _ hne)

variable {Ω : Type*} [MeasurableSpace Ω]
/-- Optimality index `C_j` of path `j`: probability that `L j` is strictly shorter than every
other candidate path `L i` (`i ≠ j`). -/
def optimalityIndex {k : ℕ} (P : Measure Ω) (L : Fin k → Ω → ℝ) (j : Fin k) : ℝ :=
  P.real {ω | ∀ i : Fin k, i ≠ j → L j ω < L i ω}
/-- Definitional unfolding of `optimalityIndex`. -/
lemma optimalityIndex_def {k : ℕ} (P : Measure Ω) (L : Fin k → Ω → ℝ) (j : Fin k) :
    optimalityIndex P L j = P.real {ω | ∀ i : Fin k, i ≠ j → L j ω < L i ω} := rfl
/-- Every optimality index is nonnegative. -/
theorem optimalityIndex_nonneg {k : ℕ} (P : Measure Ω) (L : Fin k → Ω → ℝ) (j : Fin k) :
    0 ≤ optimalityIndex P L j := measureReal_nonneg
/-- For a probability measure, every optimality index is at most `1`. -/
theorem optimalityIndex_le_one {k : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (L : Fin k → Ω → ℝ) (j : Fin k) : optimalityIndex P L j ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
/-- When `2 ≤ k`, `optimalityIndex P L j` equals `P.real {ω | L j ω < min_{i ≠ j} L i ω}`. -/
theorem optimalityIndex_eq_lt_min {k : ℕ} (hk : 2 ≤ k) (P : Measure Ω) (L : Fin k → Ω → ℝ)
    (j : Fin k) : optimalityIndex P L j = P.real {ω | L j ω <
      (Finset.univ.erase j).inf' (erase_univ_nonempty hk j) (fun i ↦ L i ω)} := by
  refine congrArg P.real ?_; ext ω; simp [Finset.lt_inf'_iff, ne_comm]
/-- The optimality indices of finitely many measurable candidate paths sum to at most `1`. -/
theorem sum_optimalityIndex_le_one {k : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    {L : Fin k → Ω → ℝ} (hL : ∀ i, Measurable (L i)) :
    ∑ j : Fin k, optimalityIndex P L j ≤ 1 := by
  let E : Fin k → Set Ω := fun j ↦ {ω | ∀ i : Fin k, i ≠ j → L j ω < L i ω}
  have hE : ∀ j, MeasurableSet (E j) := fun j ↦ by
    rw [show E j = ⋂ i : Fin k, ⋂ (_ : i ≠ j), {ω | L j ω < L i ω} by ext ω; simp [E]]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt (hL j) (hL i)
  have hsum : ∑ j : Fin k, P (E j) = P (⋃ j : Fin k, E j) := by
    rw [measure_iUnion (strictMinEvent_pairwise_disjoint L) hE, tsum_fintype]
  have h_toReal : ∑ j : Fin k, (P (E j)).toReal ≤ 1 := by
    rw [← ENNReal.toReal_sum (fun j _ ↦ measure_ne_top P (E j)), hsum]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
  simpa [optimalityIndex, Measure.real, E] using h_toReal
/-- Maximum optimality index over all candidate paths (`0` if `k = 0`). -/
noncomputable def maxOptimalityIndex {k : ℕ} (P : Measure Ω) (L : Fin k → Ω → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin k)).Nonempty then Finset.univ.sup' h (optimalityIndex P L)
  else 0
/-- Definitional unfolding of `maxOptimalityIndex`. -/
lemma maxOptimalityIndex_def {k : ℕ} (P : Measure Ω) (L : Fin k → Ω → ℝ) :
    maxOptimalityIndex P L =
      if h : (Finset.univ : Finset (Fin k)).Nonempty then Finset.univ.sup' h (optimalityIndex P L)
      else 0 := rfl
/-- For nonempty path families, `maxOptimalityIndex` is `Finset.univ.sup'`. -/
theorem maxOptimalityIndex_eq_sup' {k : ℕ} [NeZero k] (P : Measure Ω) (L : Fin k → Ω → ℝ) :
    maxOptimalityIndex P L = Finset.univ.sup' Finset.univ_nonempty (optimalityIndex P L) := by
  rw [maxOptimalityIndex, dite_eq_left]
/-- Every path's optimality index is bounded above by `maxOptimalityIndex`. -/
theorem le_maxOptimalityIndex {k : ℕ} (P : Measure Ω) (L : Fin k → Ω → ℝ) (j : Fin k) :
    optimalityIndex P L j ≤ maxOptimalityIndex P L := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨j, mem_univ j⟩
  simp only [maxOptimalityIndex, hne, ↓reduceDIte]
  exact Finset.le_sup' (optimalityIndex P L) (mem_univ j)
/-- Existence of a path maximizing the optimality index when `k ≠ 0`. -/
theorem exists_max_optimalityIndex {k : ℕ} [NeZero k] (P : Measure Ω) (L : Fin k → Ω → ℝ) :
    ∃ p : Fin k, ∀ j : Fin k, optimalityIndex P L j ≤ optimalityIndex P L p := by
  obtain ⟨p, _, hp⟩ :=
    Finset.exists_max_image Finset.univ (optimalityIndex P L) Finset.univ_nonempty
  exact ⟨p, fun j ↦ hp j (mem_univ j)⟩
/-- Existence of a path attaining `maxOptimalityIndex P L` when `k ≠ 0`. -/
theorem exists_eq_maxOptimalityIndex {k : ℕ} [NeZero k] (P : Measure Ω) (L : Fin k → Ω → ℝ) :
    ∃ p : Fin k, optimalityIndex P L p = maxOptimalityIndex P L := by
  obtain ⟨p, hp⟩ := exists_max_optimalityIndex P L
  refine ⟨p, le_antisymm (le_maxOptimalityIndex P L p) ?_⟩
  rw [maxOptimalityIndex_eq_sup']; exact Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ hp j

/-- The `1%` (`0.01`) optimality-index tolerance used in variance-regularized selection. -/
noncomputable def paperOptTolerance : ℝ := 1 / 100
/-- Definitional unfolding of `paperOptTolerance`. -/
lemma paperOptTolerance_def : paperOptTolerance = 1 / 100 := rfl
/-- Nonnegativity of `paperOptTolerance`. -/
theorem paperOptTolerance_nonneg : 0 ≤ paperOptTolerance := by norm_num [paperOptTolerance]
/-- Candidate paths whose optimality index lies within `ε` of `maxOptimalityIndex P L`. -/
noncomputable def nearOptimalPaths {k : ℕ} (P : Measure Ω) (L : Fin k → Ω → ℝ)
    (ε : ℝ) : Finset (Fin k) :=
  Finset.univ.filter fun j ↦ maxOptimalityIndex P L - ε ≤ optimalityIndex P L j
/-- Definitional unfolding of `nearOptimalPaths`. -/
lemma nearOptimalPaths_def {k : ℕ} (P : Measure Ω) (L : Fin k → Ω → ℝ) (ε : ℝ) :
    nearOptimalPaths P L ε =
      Finset.univ.filter fun j ↦ maxOptimalityIndex P L - ε ≤ optimalityIndex P L j := rfl
/-- Membership characterization for `nearOptimalPaths`. -/
@[simp, grind =] theorem mem_nearOptimalPaths_iff {k : ℕ} (P : Measure Ω) (L : Fin k → Ω → ℝ)
    (ε : ℝ) (j : Fin k) :
    j ∈ nearOptimalPaths P L ε ↔ maxOptimalityIndex P L - ε ≤ optimalityIndex P L j := by
  simp [nearOptimalPaths]
/-- Whenever `k ≠ 0` and `0 ≤ ε`, `nearOptimalPaths P L ε` is nonempty. -/
theorem nearOptimalPaths_nonempty {k : ℕ} [NeZero k] (P : Measure Ω) (L : Fin k → Ω → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) : (nearOptimalPaths P L ε).Nonempty := by
  obtain ⟨p, hp⟩ := exists_eq_maxOptimalityIndex P L
  refine ⟨p, (mem_nearOptimalPaths_iff P L ε p).mpr ?_⟩; linarith
/-- Extended-nonnegative variance version of `exists_minVariance_nearOptimal`. -/
theorem exists_minEvariance_nearOptimal {k : ℕ} [NeZero k] (P : Measure Ω) (L : Fin k → Ω → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) : ∃ p' ∈ nearOptimalPaths P L ε,
      ∀ j ∈ nearOptimalPaths P L ε, eVar[L p'; P] ≤ eVar[L j; P] :=
  Finset.exists_min_image (nearOptimalPaths P L ε) (fun j ↦ eVar[L j; P])
    (nearOptimalPaths_nonempty P L hε)
/-- Existence of a near-optimal path minimizing variance `Var[L ·; P]` among `L²(P)` candidate
paths over a probability space. -/
theorem exists_minVariance_nearOptimal {k : ℕ} [NeZero k] (P : Measure Ω) [IsProbabilityMeasure P]
    {L : Fin k → Ω → ℝ} (hL : ∀ j, MemLp (L j) 2 P) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ p' ∈ nearOptimalPaths P L ε,
      ∀ j ∈ nearOptimalPaths P L ε, Var[L p'; P] ≤ Var[L j; P] := by
  obtain ⟨p', hp', hmin⟩ := exists_minEvariance_nearOptimal P L hε
  exact ⟨p', hp', fun j hj ↦ ENNReal.toReal_mono (hL j).evariance_ne_top (hmin j hj)⟩

end OptimalityIndex

section TransferAndHubExamples

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Transfer probability `P[τ₁ ≤ τ₂]` from one route arriving at `τ₁` to another at `τ₂`. -/
def transferProb (P : Measure Ω) (τ₁ τ₂ : Ω → ℝ) : ℝ := P.real {ω | τ₁ ω ≤ τ₂ ω}
/-- Definitional unfolding of `transferProb`. -/
lemma transferProb_def (P : Measure Ω) (τ₁ τ₂ : Ω → ℝ) :
    transferProb P τ₁ τ₂ = P.real {ω | τ₁ ω ≤ τ₂ ω} := rfl
/-- Transfer probability is nonnegative. -/
theorem transferProb_nonneg (P : Measure Ω) (τ₁ τ₂ : Ω → ℝ) :
    0 ≤ transferProb P τ₁ τ₂ := measureReal_nonneg
/-- For a probability measure `P`, transfer probability is at most `1`. -/
theorem transferProb_le_one (P : Measure Ω) [IsProbabilityMeasure P] (τ₁ τ₂ : Ω → ℝ) :
    transferProb P τ₁ τ₂ ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
/-- Complement identity `P[τ₁ ≤ τ₂] = 1 - P[τ₂ < τ₁]` for measurable arrival times. -/
theorem transferProb_eq_one_sub_gt (P : Measure Ω) [IsProbabilityMeasure P]
    {τ₁ τ₂ : Ω → ℝ} (h₁ : Measurable τ₁) (h₂ : Measurable τ₂) :
    transferProb P τ₁ τ₂ = 1 - P.real {ω | τ₂ ω < τ₁ ω} := by
  rw [transferProb, show {ω | τ₁ ω ≤ τ₂ ω} = {ω | τ₂ ω < τ₁ ω}ᶜ by ext ω; simp]
  exact probReal_compl_of_nullMeasurable (measurableSet_lt h₂ h₁).nullMeasurableSet
/-- Monotonicity of `transferProb`. -/
theorem transferProb_mono (P : Measure Ω) [IsFiniteMeasure P] {τ₁ τ₁' τ₂ τ₂' : Ω → ℝ}
    (h1 : ∀ ω, τ₁' ω ≤ τ₁ ω) (h2 : ∀ ω, τ₂ ω ≤ τ₂' ω) :
    transferProb P τ₁ τ₂ ≤ transferProb P τ₁' τ₂' :=
  measureReal_mono fun ω hω ↦ (h1 ω).trans (hω.trans (h2 ω))

/-- A vertex `v` in a finite digraph `D` is a non-hub node if `inDegree = 1` and `outDegree = 1`. -/
def IsNonHubNode {V : Type*} [Fintype V] (D : Digraph V) (v : V) : Prop :=
  D.inDegree v = 1 ∧ D.outDegree v = 1
/-- A vertex `v` in a finite digraph `D` is a hub node if `2 ≤ inDegree` or `2 ≤ outDegree`. -/
def IsHubNode {V : Type*} [Fintype V] (D : Digraph V) (v : V) : Prop :=
  2 ≤ D.inDegree v ∨ 2 ≤ D.outDegree v
/-- Definitional unfolding of `IsNonHubNode`. -/
lemma isNonHubNode_def {V : Type*} [Fintype V] (D : Digraph V) (v : V) :
    IsNonHubNode D v = (D.inDegree v = 1 ∧ D.outDegree v = 1) := rfl
/-- Definitional unfolding of `IsHubNode`. -/
lemma isHubNode_def {V : Type*} [Fintype V] (D : Digraph V) (v : V) :
    IsHubNode D v = (2 ≤ D.inDegree v ∨ 2 ≤ D.outDegree v) := rfl
/-- Characterization of `IsNonHubNode`. -/
@[grind =] theorem isNonHubNode_iff {V : Type*} [Fintype V] (D : Digraph V) (v : V) :
    IsNonHubNode D v ↔ D.inDegree v = 1 ∧ D.outDegree v = 1 := .rfl
/-- Characterization of `IsHubNode`. -/
@[grind =] theorem isHubNode_iff {V : Type*} [Fintype V] (D : Digraph V) (v : V) :
    IsHubNode D v ↔ 2 ≤ D.inDegree v ∨ 2 ≤ D.outDegree v := .rfl
/-- A non-hub node cannot be a hub node. -/
theorem IsNonHubNode.not_isHubNode {V : Type*} [Fintype V] {D : Digraph V} {v : V}
    (h : IsNonHubNode D v) : ¬ IsHubNode D v := by
  intro hhub; rcases h with ⟨_, _⟩; rcases hhub with h2 | h2 <;> omega
/-- A hub node cannot be a non-hub node. -/
theorem IsHubNode.not_isNonHubNode {V : Type*} [Fintype V] {D : Digraph V} {v : V}
    (h : IsHubNode D v) : ¬ IsNonHubNode D v := fun hn ↦ hn.not_isHubNode h
/-- Arc reversal preserves `IsNonHubNode`. -/
@[simp] theorem isNonHubNode_reverse_iff {V : Type*} [Fintype V] (D : Digraph V) (v : V) :
    IsNonHubNode D.reverse v ↔ IsNonHubNode D v := by simp [IsNonHubNode, and_comm]
/-- Arc reversal preserves `IsHubNode`. -/
@[simp] theorem isHubNode_reverse_iff {V : Type*} [Fintype V] (D : Digraph V) (v : V) :
    IsHubNode D.reverse v ↔ IsHubNode D v := by simp [IsHubNode, or_comm]
/-- Every vertex with positive indegree and outdegree is either a non-hub node or a hub node. -/
theorem isNonHubNode_or_isHubNode_of_one_le_degree {V : Type*} [Fintype V] (D : Digraph V)
    {v : V} (hin : 1 ≤ D.inDegree v) (hout : 1 ≤ D.outDegree v) :
    IsNonHubNode D v ∨ IsHubNode D v := by rw [isNonHubNode_iff, isHubNode_iff]; omega

/-- Concrete 5-vertex digraph for the example network (`0 = v_s`, `1 = v_1`, `2 = v_2`,
`3 = v_3`, `4 = v_t`) with the 6 directed edges `(0,1), (1,4), (1,2), (2,4), (1,3), (3,4)`. -/
def exGraph : Digraph (Fin 5) :=
  Digraph.mk' fun u v ↦
    (u == 0 && v == 1) || (u == 1 && v == 4) || (u == 1 && v == 2) ||
      (u == 2 && v == 4) || (u == 1 && v == 3) || (u == 3 && v == 4)
/-- Adjacency decidability for `exGraph`. -/
instance : DecidableRel exGraph.Adj := inferInstanceAs <| DecidableRel (Digraph.mk' _).Adj
/-- Adjacency characterization for `exGraph`. -/
@[simp] theorem exGraph_adj (u v : Fin 5) :
    exGraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨ (u = 1 ∧ v = 2) ∨
      (u = 2 ∧ v = 4) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 4) := by
  simp [exGraph, Bool.or_eq_true, Bool.and_eq_true]; tauto
/-- `exGraph` is loopless, oriented, and has `6` directed arcs. -/
theorem exGraph_properties : exGraph.IsLoopless ∧ exGraph.IsOriented ∧ exGraph.arcCount = 6 := by
  refine ⟨fun v ↦ by fin_cases v <;> simp, fun u v ↦ by fin_cases u <;> fin_cases v <;> simp, ?_⟩
  rw [Digraph.arcCount_eq_card_filter]; decide

/-- First route at `v_1` in `exGraph`: `[e₂, e₄] = [(1, 2), (2, 4)]`. -/
def exRoute1 : List (Fin 5 × Fin 5) := [(1, 2), (2, 4)]
/-- Second route at `v_1` in `exGraph`: `[e₃, e₅] = [(1, 3), (3, 4)]`. -/
def exRoute2 : List (Fin 5 × Fin 5) := [(1, 3), (3, 4)]
/-- Third (direct) route at `v_1` in `exGraph`: `[e₆] = [(1, 4)]`. -/
def exRoute3 : List (Fin 5 × Fin 5) := [(1, 4)]
/-- Full `v_s`-to-`v_t` path `[e₁, e₂, e₄] = [(0, 1), (1, 2), (2, 4)]`. -/
def exFullRoute1 : List (Fin 5 × Fin 5) := [(0, 1), (1, 2), (2, 4)]
/-- Validity of `exRoute1`, `exRoute2`, `exRoute3`, and `exFullRoute1` in `exGraph`. -/
theorem exRoutes_isDirectedEdgePath :
    IsDirectedEdgePath exGraph 1 4 exRoute1 ∧ IsDirectedEdgePath exGraph 1 4 exRoute2 ∧
      IsDirectedEdgePath exGraph 1 4 exRoute3 ∧ IsDirectedEdgePath exGraph 0 4 exFullRoute1 := by
  simp [exRoute1, exRoute2, exRoute3, exFullRoute1]
/-- Concrete `TransitNetwork (Fin 5)` witnessing `exGraph` and its 3 routes from `v_1` to `v_t`. -/
def exTransitNetwork : TransitNetwork (Fin 5) where
  digraph := exGraph
  routes := {exRoute1, exRoute2, exRoute3}
  routes_valid := by
    intro r hr e he; simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact exRoutes_isDirectedEdgePath.1.adj_of_mem e he
    · exact exRoutes_isDirectedEdgePath.2.1.adj_of_mem e he
    · exact exRoutes_isDirectedEdgePath.2.2.1.adj_of_mem e he
/-- `exTransitNetwork` contains the 3 routes at `v_1`. -/
theorem exTransitNetwork_routes_card : exTransitNetwork.routes.card = 3 := by decide
/-- In `exGraph`, `v_1` and `v_t` are hub nodes while `v_2` and `v_3` are non-hub nodes. -/
theorem exGraph_hub_classification :
    IsHubNode exGraph 1 ∧ IsNonHubNode exGraph 2 ∧
      IsNonHubNode exGraph 3 ∧ IsHubNode exGraph 4 := by
  simp only [IsHubNode, IsNonHubNode, Digraph.inDegree_eq_card_filter,
    Digraph.outDegree_eq_card_filter]; decide

/-- Symmetric two-point probability measure on `Bool` (`P({true}) = P({false}) = 1/2`). -/
noncomputable def exMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
/-- `exMeasure` is a probability measure. -/
instance instIsProbabilityMeasure_exMeasure : IsProbabilityMeasure exMeasure := by
  constructor
  have htwo : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  simpa [exMeasure] using htwo

private lemma exMeasure_real (s : Set Bool) :
    exMeasure.real s =
      s.indicator (fun _ ↦ (1 / 2 : ℝ)) true + s.indicator (fun _ ↦ (1 / 2 : ℝ)) false := by
  have h1 : ((1 / 2 : ℝ≥0∞) • Measure.dirac true) s ≠ ∞ := by
    by_cases ht : true ∈ s <;> simp [Measure.dirac_apply', ht]
  have h2 : ((1 / 2 : ℝ≥0∞) • Measure.dirac false) s ≠ ∞ := by
    by_cases hf : false ∈ s <;> simp [Measure.dirac_apply', hf]
  rw [Measure.real, exMeasure, add_apply, ENNReal.toReal_add h1 h2, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [Measure.dirac_apply', ht, hf]

private lemma variance_exMeasure (f : Bool → ℝ) :
    Var[f; exMeasure] = ((f true - f false) / 2) ^ 2 := by
  have hint (g : Bool → ℝ) :
      ∫ b, g b ∂exMeasure = (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := by
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    rw [exMeasure, integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]; simp
  rw [variance_eq_integral (Measurable.of_discrete).aemeasurable, hint, hint]; ring

/-- Time- and state-dependent edge weights on `Fin 5` for the concrete `StochasticTransitNetwork`.
-/
noncomputable def exWeight (e : Fin 5 × Fin 5) (t : ℝ) (b : Bool) : ℝ :=
  if e = (0, 1) then 2 else if e = (1, 2) then (if b then 1 else 4)
  else if e = (2, 4) then 1 + t / 10 else if e = (1, 3) then (if b then 2 else 3)
  else if e = (3, 4) then 1 else if e = (1, 4) then 6 else 1
/-- Definitional unfolding of `exWeight`. -/
lemma exWeight_def (e : Fin 5 × Fin 5) (t : ℝ) (b : Bool) :
    exWeight e t b =
      if e = (0, 1) then 2 else if e = (1, 2) then (if b then 1 else 4)
      else if e = (2, 4) then 1 + t / 10 else if e = (1, 3) then (if b then 2 else 3)
      else if e = (3, 4) then 1 else if e = (1, 4) then 6 else 1 := rfl
/-- Joint measurability in `(t, b)` of `exWeight e`. -/
theorem exWeight_joint_measurable (e : Fin 5 × Fin 5) :
    Measurable (Function.uncurry (exWeight e)) := by
  change Measurable (fun p : ℝ × Bool ↦ exWeight e p.1 p.2)
  have mBool (a b : ℝ) : Measurable (fun p : ℝ × Bool ↦ if p.2 then a else b) :=
    Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
      measurable_const measurable_const
  simp_rw [exWeight_def]; split_ifs <;> first | exact measurable_const | exact mBool _ _ |
    exact measurable_const.add (measurable_fst.div_const 10)
/-- Explicit non-degenerate `StochasticTransitNetwork (Fin 5) Bool` instantiating `exGraph`. -/
noncomputable def exStochasticNetwork : StochasticTransitNetwork (Fin 5) Bool where
  toTransitNetwork := exTransitNetwork
  P := exMeasure
  isProbabilityMeasure := instIsProbabilityMeasure_exMeasure
  weight := exWeight
  measurable_weight := fun _ _ ↦ Measurable.of_discrete

/-- Dynamic and static path lengths on the 3 routes of `exStochasticNetwork`. -/
theorem exStochasticNetwork_pathLengths :
    (dynamicPathLength exStochasticNetwork exRoute1 true = 21 / 10 ∧
      dynamicPathLength exStochasticNetwork exRoute1 false = 27 / 5) ∧
    (staticPathLength exStochasticNetwork exRoute1 0 true = 2 ∧
      staticPathLength exStochasticNetwork exRoute1 0 false = 5) ∧
    (dynamicPathLength exStochasticNetwork exRoute1 true ≠
      staticPathLength exStochasticNetwork exRoute1 0 true) ∧
    (dynamicPathLength exStochasticNetwork exRoute2 true = 3 ∧
      dynamicPathLength exStochasticNetwork exRoute2 false = 4) ∧
    (dynamicPathLength exStochasticNetwork exRoute3 true = 6 ∧
      dynamicPathLength exStochasticNetwork exRoute3 false = 6) := by
  simp only [dynamicPathLength, dynamicPathLengthFrom, staticPathLength, exStochasticNetwork,
    exRoute1, exRoute2, exRoute3, exWeight]; norm_num
/-- Candidate dynamic path-length family for the 3 routes at `v_1` in `exStochasticNetwork`. -/
noncomputable def exRouteLengths : Fin 3 → Bool → ℝ
  | 0 => dynamicPathLength exStochasticNetwork exRoute1
  | 1 => dynamicPathLength exStochasticNetwork exRoute2
  | 2 => dynamicPathLength exStochasticNetwork exRoute3

/-- Every candidate route length in `exStochasticNetwork` belongs to `L²(exMeasure)`. -/
theorem exRouteLengths_memLp (j : Fin 3) : MemLp (exRouteLengths j) 2 exMeasure := by
  let M : ℝ := max |exRouteLengths j true| |exRouteLengths j false|
  have hbound : ∀ b : Bool, ‖exRouteLengths j b‖ ≤ M := fun b ↦ by
    cases b <;> [exact le_max_right _ _; exact le_max_left _ _]
  exact MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable M
    (Filter.Eventually.of_forall hbound)

/-- Optimality indices `(1/2, 1/2, 0)`, near-optimal set membership, and strict variance
separation `Var[L₁] < Var[L₀]` on `exStochasticNetwork`. -/
theorem exStochasticNetwork_optimality_and_variance :
    optimalityIndex exMeasure exRouteLengths 0 = 1 / 2 ∧
    optimalityIndex exMeasure exRouteLengths 1 = 1 / 2 ∧
    optimalityIndex exMeasure exRouteLengths 2 = 0 ∧
    (0 ∈ nearOptimalPaths exMeasure exRouteLengths paperOptTolerance ∧
      1 ∈ nearOptimalPaths exMeasure exRouteLengths paperOptTolerance ∧
      2 ∉ nearOptimalPaths exMeasure exRouteLengths paperOptTolerance) ∧
    Var[exRouteLengths 1; exMeasure] < Var[exRouteLengths 0; exMeasure] := by
  rcases exStochasticNetwork_pathLengths with ⟨⟨h0t, h0f⟩, _, _, ⟨h1t, h1f⟩, ⟨h2t, h2f⟩⟩
  have hopt0 : optimalityIndex exMeasure exRouteLengths 0 = 1 / 2 := by
    rw [optimalityIndex, exMeasure_real, Set.indicator_of_mem (fun i hi ↦ by
        fin_cases i <;> dsimp only [exRouteLengths] at * <;>
          [exact (hi rfl).elim; linarith; linarith]),
      Set.indicator_of_notMem (fun h ↦ by
        have := h 1 (by decide); dsimp only [exRouteLengths] at this; linarith)]; norm_num
  have hopt1 : optimalityIndex exMeasure exRouteLengths 1 = 1 / 2 := by
    rw [optimalityIndex, exMeasure_real, Set.indicator_of_notMem (fun h ↦ by
        have := h 0 (by decide); dsimp only [exRouteLengths] at this; linarith),
      Set.indicator_of_mem (fun i hi ↦ by
        fin_cases i <;> dsimp only [exRouteLengths] at * <;>
          [linarith; exact (hi rfl).elim; linarith])]; norm_num
  have hopt2 : optimalityIndex exMeasure exRouteLengths 2 = 0 := by
    rw [optimalityIndex, exMeasure_real, Set.indicator_of_notMem (fun h ↦ by
        have := h 0 (by decide); dsimp only [exRouteLengths] at this; linarith),
      Set.indicator_of_notMem (fun h ↦ by
        have := h 0 (by decide); dsimp only [exRouteLengths] at this; linarith)]; norm_num
  have hmax : maxOptimalityIndex exMeasure exRouteLengths = 1 / 2 := by
    refine le_antisymm ?_ (hopt0 ▸ le_maxOptimalityIndex exMeasure exRouteLengths 0)
    rw [maxOptimalityIndex_eq_sup']
    exact Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ by
      fin_cases j <;> dsimp <;> linarith [hopt0, hopt1, hopt2]
  refine ⟨hopt0, hopt1, hopt2, ?_, ?_⟩
  · simp only [mem_nearOptimalPaths_iff, hmax, hopt0, hopt1, hopt2, paperOptTolerance]; norm_num
  · dsimp only [exRouteLengths]
    rw [variance_exMeasure, variance_exMeasure, h1t, h1f, h0t, h0f]; norm_num

/-- Variance-regularized selection via `exists_minVariance_nearOptimal` uniquely selects route
`1` (`exRoute2`) on `exStochasticNetwork`. -/
theorem exStochasticNetwork_minVariance_witness :
    ∃ p' ∈ nearOptimalPaths exMeasure exRouteLengths paperOptTolerance,
      p' = 1 ∧
      ∀ j ∈ nearOptimalPaths exMeasure exRouteLengths paperOptTolerance,
        Var[exRouteLengths p'; exMeasure] ≤ Var[exRouteLengths j; exMeasure] := by
  obtain ⟨p', hp', hmin⟩ :=
    exists_minVariance_nearOptimal exMeasure exRouteLengths_memLp paperOptTolerance_nonneg
  rcases exStochasticNetwork_optimality_and_variance with ⟨_, _, _, ⟨h0, h1, h2⟩, hlt⟩
  refine ⟨p', hp', ?_, hmin⟩
  fin_cases p'
  · exact absurd (hmin 1 h1) (not_le_of_gt hlt)
  · rfl
  · exact absurd hp' h2

/-- Non-trivial transfer probability witness (`1/2`) on `exMeasure`. -/
theorem exMeasure_transferProb_witness :
    transferProb exMeasure (fun b ↦ if b then (2 : ℝ) else 5) (fun _ ↦ 3) = 1 / 2 := by
  rw [transferProb, exMeasure_real, Set.indicator_of_mem (by norm_num),
    Set.indicator_of_notMem (by norm_num)]; norm_num

/-- Concrete 9-vertex digraph matching the hub/non-hub figure (`0 = v_1`, `1 = v_2`, `2 = v_3`,
with three inlet nodes `3, 4, 7` into `v_1` and three outlet nodes `5, 6, 8` from `v_3`). -/
def hubNonHubGraph : Digraph (Fin 9) :=
  Digraph.mk' fun u v ↦
    ((u == 3 || u == 4 || u == 7) && v == 0) ||
      (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && (v == 5 || v == 6 || v == 8))
/-- Adjacency decidability for `hubNonHubGraph`. -/
instance : DecidableRel hubNonHubGraph.Adj := inferInstanceAs <| DecidableRel (Digraph.mk' _).Adj
/-- Adjacency characterization for `hubNonHubGraph`. -/
@[simp] theorem hubNonHubGraph_adj (u v : Fin 9) :
    hubNonHubGraph.Adj u v ↔ ((u = 3 ∨ u = 4 ∨ u = 7) ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ (v = 5 ∨ v = 6 ∨ v = 8)) := by
  simp [hubNonHubGraph, Bool.or_eq_true, Bool.and_eq_true]; tauto
/-- `hubNonHubGraph` is loopless, oriented, and has `8` directed arcs. -/
theorem hubNonHubGraph_properties :
    hubNonHubGraph.IsLoopless ∧ hubNonHubGraph.IsOriented ∧ hubNonHubGraph.arcCount = 8 := by
  refine ⟨fun v ↦ by fin_cases v <;> simp, fun u v ↦ by fin_cases u <;> fin_cases v <;> simp, ?_⟩
  rw [Digraph.arcCount_eq_card_filter]; decide
/-- In `hubNonHubGraph`, `v_1` (`0`) and `v_3` (`2`) are hub nodes and `v_2` (`1`) is non-hub. -/
theorem hubNonHubGraph_classification :
    IsHubNode hubNonHubGraph 0 ∧ IsNonHubNode hubNonHubGraph 1 ∧ IsHubNode hubNonHubGraph 2 := by
  simp only [IsHubNode, IsNonHubNode, Digraph.inDegree_eq_card_filter,
    Digraph.outDegree_eq_card_filter]; decide
/-- Three colored routes traversing `v_1 → v_2 → v_3` in `hubNonHubGraph`. -/
def hubNonHubRoutes : Finset (List (Fin 9 × Fin 9)) :=
  {[(3, 0), (0, 1), (1, 2), (2, 5)], [(4, 0), (0, 1), (1, 2), (2, 6)],
   [(7, 0), (0, 1), (1, 2), (2, 8)]}
/-- Concrete `TransitNetwork (Fin 9)` witnessing the three routes through `hubNonHubGraph`. -/
def hubNonHubNetwork : TransitNetwork (Fin 9) where
  digraph := hubNonHubGraph; routes := hubNonHubRoutes
  routes_valid := fun r hr e he ↦ by
    simp only [hubNonHubRoutes, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp

end TransferAndHubExamples

section RankedPathsAndGPS

variable {V Ω : Type*} [MeasurableSpace Ω]

/-- Ranked shortest-path total travel time `η₀ + ∑ j, w_{e_j}(τ_j + η_j, ω)` for edge list
`es` and earliest bus ETA sequence `η : ℕ → ℝ` (returning `0` on `[]`). -/
def rankedTravelTime (N : StochasticTransitNetwork V Ω) (es : List (V × V))
    (η : ℕ → ℝ) (ω : Ω) : ℝ :=
  (if es = [] then 0 else η 0) +
    ∑ j : Fin es.length, N.weight es[j] (arrivalTime N es j ω + η j) ω
/-- Definitional unfolding of `rankedTravelTime`. -/
lemma rankedTravelTime_def (N : StochasticTransitNetwork V Ω) (es : List (V × V))
    (η : ℕ → ℝ) (ω : Ω) :
    rankedTravelTime N es η ω =
      (if es = [] then 0 else η 0) +
        ∑ j : Fin es.length, N.weight es[j] (arrivalTime N es j ω + η j) ω := rfl
/-- Transfer ETA feasibility: for each leg `m'`, cumulative travel up to `m'` is `≤ η m'`. -/
def ValidTransferETAs (N : StochasticTransitNetwork V Ω) (es : List (V × V))
    (η : ℕ → ℝ) (ω : Ω) : Prop :=
  ∀ m' : Fin es.length, (∑ j ∈ Finset.univ.filter (fun j : Fin es.length ↦ (j : ℕ) < (m' : ℕ)),
    N.weight es[j] (arrivalTime N es j ω + η j) ω) ≤ η m'
/-- Definitional unfolding of `ValidTransferETAs`. -/
lemma validTransferETAs_def (N : StochasticTransitNetwork V Ω) (es : List (V × V))
    (η : ℕ → ℝ) (ω : Ω) :
    ValidTransferETAs N es η ω =
      (∀ m' : Fin es.length,
        (∑ j ∈ Finset.univ.filter (fun j : Fin es.length ↦ (j : ℕ) < (m' : ℕ)),
          N.weight es[j] (arrivalTime N es j ω + η j) ω) ≤ η m') := rfl
/-- Characterization of `ValidTransferETAs`. -/
@[grind =] theorem validTransferETAs_iff (N : StochasticTransitNetwork V Ω) (es : List (V × V))
    (η : ℕ → ℝ) (ω : Ω) :
    ValidTransferETAs N es η ω ↔
      ∀ m' : Fin es.length,
        (∑ j ∈ Finset.univ.filter (fun j : Fin es.length ↦ (j : ℕ) < (m' : ℕ)),
          N.weight es[j] (arrivalTime N es j ω + η j) ω) ≤ η m' := .rfl
/-- An empty edge path trivially satisfies transfer ETA feasibility. -/
@[simp] theorem validTransferETAs_nil (N : StochasticTransitNetwork V Ω)
    (η : ℕ → ℝ) (ω : Ω) : ValidTransferETAs N [] η ω :=
  fun m' ↦ Fin.elim0 m'
private lemma sum_filter_lt_one_pair (N : StochasticTransitNetwork V Ω) (e₀ e₁ : V × V)
    (η : ℕ → ℝ) (ω : Ω) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin [e₀, e₁].length ↦ (j : ℕ) < 1),
      N.weight [e₀, e₁][j] (arrivalTime N [e₀, e₁] j ω + η j) ω) =
        N.weight e₀ (η 0) ω := by
  rw [Finset.sum_eq_single ⟨0, by simp⟩]
  · simp
  · intro j hj hne
    have hlt : (j : ℕ) < 1 := (Finset.mem_filter.mp hj).2
    exact absurd (Fin.ext (Nat.lt_one_iff.mp hlt)) hne
  · intro hmem; simp at hmem
/-- Characterization of `ValidTransferETAs` on a two-edge path `[e₀, e₁]`. -/
theorem validTransferETAs_pair (N : StochasticTransitNetwork V Ω) (e₀ e₁ : V × V)
    (η : ℕ → ℝ) (ω : Ω) :
    ValidTransferETAs N [e₀, e₁] η ω ↔
      0 ≤ η 0 ∧ N.weight e₀ (η 0) ω ≤ η 1 := by
  have hemp : (Finset.univ.filter fun j : Fin [e₀, e₁].length ↦ (j : ℕ) < 0) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun j _ ↦ Nat.not_lt_zero _
  rw [validTransferETAs_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h ⟨0, by simp⟩
      dsimp only at h0
      rw [hemp, Finset.sum_empty] at h0
      exact h0
    · have h1 := h ⟨1, by simp⟩
      dsimp only at h1
      rw [sum_filter_lt_one_pair] at h1
      exact h1
  · rintro ⟨h0, h1⟩ m'
    rcases m' with ⟨m, hm⟩
    simp only [List.length_cons, List.length_nil] at hm
    have hm_cases : m = 0 ∨ m = 1 := by omega
    rcases hm_cases with rfl | rfl
    · dsimp only; rw [hemp, Finset.sum_empty]; exact h0
    · dsimp only; rw [sum_filter_lt_one_pair]; exact h1
/-- Under `ValidTransferETAs` and nonnegative edge weights, every transfer ETA `η m'` is
nonnegative. -/
theorem ValidTransferETAs.nonneg_of_weight_nonneg {N : StochasticTransitNetwork V Ω}
    {es : List (V × V)} {η : ℕ → ℝ} {ω : Ω}
    (hη : ValidTransferETAs N es η ω) (hw : ∀ e t, 0 ≤ N.weight e t ω)
    (m' : Fin es.length) : 0 ≤ η m' :=
  (Finset.sum_nonneg fun _ _ ↦ hw _ _).trans (hη m')
/-- On a nonempty path with `ValidTransferETAs` and nonnegative weights, `0 ≤ η 0`. -/
theorem ValidTransferETAs.eta_zero_nonneg {N : StochasticTransitNetwork V Ω}
    {es : List (V × V)} (hes : es ≠ []) {η : ℕ → ℝ} {ω : Ω}
    (hη : ValidTransferETAs N es η ω) (hw : ∀ e t, 0 ≤ N.weight e t ω) : 0 ≤ η 0 :=
  hη.nonneg_of_weight_nonneg hw ⟨0, List.length_pos_iff.mpr hes⟩
/-- Ranked travel time along an empty path is `0`. -/
@[simp] theorem rankedTravelTime_nil (N : StochasticTransitNetwork V Ω) (η : ℕ → ℝ) (ω : Ω) :
    rankedTravelTime N [] η ω = 0 := by simp [rankedTravelTime]
/-- Ranked travel time along a nonempty path equals `η 0 + ∑ j, w_{e_j}(τ_j + η_j, ω)`. -/
theorem rankedTravelTime_ne_nil (N : StochasticTransitNetwork V Ω) {es : List (V × V)}
    (hes : es ≠ []) (η : ℕ → ℝ) (ω : Ω) : rankedTravelTime N es η ω =
      η 0 + ∑ j : Fin es.length, N.weight es[j] (arrivalTime N es j ω + η j) ω := by
  simp [rankedTravelTime, hes]
/-- With zero ETAs (`η = 0`), `rankedTravelTime` recovers `dynamicPathLength`. -/
theorem rankedTravelTime_zero_eta (N : StochasticTransitNetwork V Ω) (es : List (V × V)) (ω : Ω) :
    rankedTravelTime N es (fun _ ↦ 0) ω = dynamicPathLength N es ω := by
  simp [rankedTravelTime, dynamicPathLength_eq_sum]
/-- Ranked travel time is nonnegative when `0 ≤ η 0` and edge weights are nonnegative. -/
theorem rankedTravelTime_nonneg (N : StochasticTransitNetwork V Ω) (es : List (V × V))
    {η : ℕ → ℝ} (hη0 : 0 ≤ η 0) (ω : Ω) (hw : ∀ e t, 0 ≤ N.weight e t ω) :
    0 ≤ rankedTravelTime N es η ω := by
  rw [rankedTravelTime_def]; refine add_nonneg ?_ (Finset.sum_nonneg fun j _ ↦ hw _ _)
  split_ifs <;> [exact le_rfl; exact hη0]
/-- Under `ValidTransferETAs` and nonnegative edge weights, `rankedTravelTime` is nonnegative. -/
theorem rankedTravelTime_nonneg_of_validTransferETAs (N : StochasticTransitNetwork V Ω)
    (es : List (V × V)) {η : ℕ → ℝ} {ω : Ω}
    (hη : ValidTransferETAs N es η ω) (hw : ∀ e t, 0 ≤ N.weight e t ω) :
    0 ≤ rankedTravelTime N es η ω := by
  by_cases hes : es = []
  · subst hes; simp
  · exact rankedTravelTime_nonneg N es (hη.eta_zero_nonneg hes hw) ω hw
/-- On a nonempty path with nonnegative edge weights, total travel time is at least `η 0`. -/
theorem le_rankedTravelTime_eta0 (N : StochasticTransitNetwork V Ω) {es : List (V × V)}
    (hes : es ≠ []) (η : ℕ → ℝ) (ω : Ω) (hw : ∀ e t, 0 ≤ N.weight e t ω) :
    η 0 ≤ rankedTravelTime N es η ω := by
  rw [rankedTravelTime_ne_nil N hes]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hw _ _)
/-- Under joint measurability of edge weights, `rankedTravelTime` is measurable. -/
theorem measurable_rankedTravelTime (N : StochasticTransitNetwork V Ω)
    (hjoint : ∀ e, Measurable (Function.uncurry (N.weight e)))
    (es : List (V × V)) (η : ℕ → ℝ) : Measurable (rankedTravelTime N es η) := by
  rw [show rankedTravelTime N es η = fun ω ↦
      (if es = [] then 0 else η 0) +
        ∑ j : Fin es.length, N.weight es[j] (arrivalTime N es j ω + η j) ω from
    funext (rankedTravelTime_def N es η)]
  refine measurable_const.add (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  exact (hjoint es[j]).comp
    (((measurable_arrivalTimeFrom N hjoint es j measurable_const).add measurable_const).prodMk
      measurable_id)
/-- For `2 ≤ k` candidate paths, `P[tt_j < min_{i ≠ j} tt_i]` agrees with `optimalityIndex`. -/
theorem optimalityIndex_rankedTravelTime_eq {k : ℕ} (hk : 2 ≤ k)
    (N : StochasticTransitNetwork V Ω) (paths : Fin k → List (V × V)) (etas : Fin k → ℕ → ℝ)
    (j : Fin k) : optimalityIndex N.P (fun i ω ↦ rankedTravelTime N (paths i) (etas i) ω) j =
      N.P.real {ω | rankedTravelTime N (paths j) (etas j) ω < (Finset.univ.erase j).inf'
        (erase_univ_nonempty hk j) (fun i ↦ rankedTravelTime N (paths i) (etas i) ω)} :=
  optimalityIndex_eq_lt_min hk N.P (fun i ω ↦ rankedTravelTime N (paths i) (etas i) ω) j
/-- Positive and negative `ValidTransferETAs` witnesses on `exRoute1` in `exStochasticNetwork`. -/
theorem exStochasticNetwork_validTransferETAs_witness :
    ValidTransferETAs exStochasticNetwork exRoute1 (fun k ↦ if k = 0 then 0 else 5) true ∧
      ¬ ValidTransferETAs exStochasticNetwork exRoute1 (fun _ ↦ 0) false := by
  simp only [exRoute1, validTransferETAs_pair, exStochasticNetwork, exWeight_def]
  norm_num

/-- GPS proximity threshold in meters (`100` m) for valid stop-visit sampling. -/
def gpsThresholdMeters : ℝ := 100
/-- Definitional unfolding of `gpsThresholdMeters`. -/
lemma gpsThresholdMeters_def : gpsThresholdMeters = 100 := rfl
/-- Squared 2D Euclidean distance `(p.1 - q.1)^2 + (p.2 - q.2)^2` on `ℝ × ℝ`. -/
def euclideanDistSq2D (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2
/-- Definitional unfolding of `euclideanDistSq2D`. -/
lemma euclideanDistSq2D_def (p q : ℝ × ℝ) :
    euclideanDistSq2D p q = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := rfl
/-- 2D Euclidean distance `√((p.1 - q.1)^2 + (p.2 - q.2)^2)` on `ℝ × ℝ`. -/
noncomputable def euclideanDist2D (p q : ℝ × ℝ) : ℝ := Real.sqrt (euclideanDistSq2D p q)
/-- Definitional unfolding of `euclideanDist2D`. -/
lemma euclideanDist2D_def (p q : ℝ × ℝ) :
    euclideanDist2D p q = Real.sqrt (euclideanDistSq2D p q) := rfl
/-- `euclideanDistSq2D` and `euclideanDist2D` are nonnegative. -/
theorem euclideanDist2D_nonneg (p q : ℝ × ℝ) :
    0 ≤ euclideanDistSq2D p q ∧ 0 ≤ euclideanDist2D p q := by
  refine ⟨?_, Real.sqrt_nonneg _⟩; rw [euclideanDistSq2D_def]; positivity
/-- Distance from a point to itself is `0`. -/
@[simp] theorem euclideanDist2D_self (p : ℝ × ℝ) : euclideanDist2D p p = 0 := by
  simp [euclideanDist2D, euclideanDistSq2D]
/-- Symmetry of `euclideanDist2D`. -/
theorem euclideanDist2D_comm (p q : ℝ × ℝ) : euclideanDist2D p q = euclideanDist2D q p := by
  rw [euclideanDist2D_def, euclideanDist2D_def, euclideanDistSq2D_def, euclideanDistSq2D_def]
  rw [show (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 by ring]
/-- Separation axiom: `euclideanDist2D p q = 0 ↔ p = q`. -/
theorem euclideanDist2D_eq_zero_iff (p q : ℝ × ℝ) : euclideanDist2D p q = 0 ↔ p = q := by
  rw [euclideanDist2D, Real.sqrt_eq_zero (euclideanDist2D_nonneg p q).1, euclideanDistSq2D]
  refine ⟨fun h ↦ Prod.ext ?_ ?_, fun h ↦ h ▸ by simp⟩ <;>
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (by linarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]) (sq_nonneg _)))
/-- Triangle inequality for `euclideanDist2D`. -/
theorem euclideanDist2D_triangle (p q r : ℝ × ℝ) :
    euclideanDist2D p r ≤ euclideanDist2D p q + euclideanDist2D q r := by
  rw [euclideanDist2D_def, euclideanDist2D_def, euclideanDist2D_def,
    euclideanDistSq2D_def, euclideanDistSq2D_def, euclideanDistSq2D_def]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  set a₁ := p.1 - q.1; set a₂ := p.2 - q.2; set b₁ := q.1 - r.1; set b₂ := q.2 - r.2
  have hcs : a₁ * b₁ + a₂ * b₂ ≤ √(a₁ ^ 2 + a₂ ^ 2) * √(b₁ ^ 2 + b₂ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)])
  have hsqa : √(a₁ ^ 2 + a₂ ^ 2) ^ 2 = a₁ ^ 2 + a₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hsqb : √(b₁ ^ 2 + b₂ ^ 2) ^ 2 = b₁ ^ 2 + b₂ ^ 2 := Real.sq_sqrt (by positivity)
  rw [show p.1 - r.1 = a₁ + b₁ by ring, show p.2 - r.2 = a₂ + b₂ by ring]; nlinarith
/-- Minimum GPS distance from trajectory samples `traj` over nonempty `s` to `stopPos`. -/
noncomputable def minStopDist2D (stopPos : ℝ × ℝ) {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (traj : ι → ℝ × ℝ) : ℝ := s.inf' hs fun i ↦ euclideanDist2D (traj i) stopPos
/-- Definitional unfolding of `minStopDist2D`. -/
lemma minStopDist2D_def (stopPos : ℝ × ℝ) {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (traj : ι → ℝ × ℝ) :
    minStopDist2D stopPos s hs traj = s.inf' hs fun i ↦ euclideanDist2D (traj i) stopPos := rfl
/-- Existence of a sampled time attaining the minimum distance to `stopPos`. -/
theorem exists_argmin_stopDist2D (stopPos : ℝ × ℝ) {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (traj : ι → ℝ × ℝ) :
    ∃ t ∈ s, euclideanDist2D (traj t) stopPos = minStopDist2D stopPos s hs traj := by
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image s (fun i ↦ euclideanDist2D (traj i) stopPos) hs
  exact ⟨t, ht, le_antisymm (Finset.le_inf' hs _ fun i hi ↦ hmin i hi) (Finset.inf'_le _ ht)⟩
/-- A trip over `s` is a valid stop visit at `stopPos` iff some sample lies within `100` m. -/
def isValidStopVisit (stopPos : ℝ × ℝ) {ι : Type*} (s : Finset ι) (traj : ι → ℝ × ℝ) : Prop :=
  ∃ i ∈ s, euclideanDist2D (traj i) stopPos ≤ gpsThresholdMeters
/-- Definitional unfolding of `isValidStopVisit`. -/
lemma isValidStopVisit_def (stopPos : ℝ × ℝ) {ι : Type*} (s : Finset ι) (traj : ι → ℝ × ℝ) :
    isValidStopVisit stopPos s traj =
      (∃ i ∈ s, euclideanDist2D (traj i) stopPos ≤ gpsThresholdMeters) := rfl
/-- Characterization of `isValidStopVisit`. -/
@[grind =] theorem isValidStopVisit_iff (stopPos : ℝ × ℝ) {ι : Type*} (s : Finset ι)
    (traj : ι → ℝ × ℝ) :
    isValidStopVisit stopPos s traj ↔
      ∃ i ∈ s, euclideanDist2D (traj i) stopPos ≤ gpsThresholdMeters := .rfl
/-- A trip with no GPS samples is discarded (`¬ isValidStopVisit`). -/
@[simp] theorem not_isValidStopVisit_empty (stopPos : ℝ × ℝ) {ι : Type*} (traj : ι → ℝ × ℝ) :
    ¬ isValidStopVisit stopPos (∅ : Finset ι) traj := by simp [isValidStopVisit]
/-- For nonempty sample sets, `isValidStopVisit` holds iff `minStopDist2D ≤ 100`. -/
theorem isValidStopVisit_iff_minStopDist2D_le (stopPos : ℝ × ℝ) {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (traj : ι → ℝ × ℝ) :
    isValidStopVisit stopPos s traj ↔ minStopDist2D stopPos s hs traj ≤ gpsThresholdMeters := by
  simp [isValidStopVisit, minStopDist2D, Finset.inf'_le_iff]
/-- Squared-distance form of `isValidStopVisit`: some sample has squared distance `≤ 10000`. -/
theorem isValidStopVisit_iff_exists_distSq_le (stopPos : ℝ × ℝ) {ι : Type*}
    (s : Finset ι) (traj : ι → ℝ × ℝ) :
    isValidStopVisit stopPos s traj ↔ ∃ i ∈ s, euclideanDistSq2D (traj i) stopPos ≤ 10000 := by
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  rw [euclideanDist2D, gpsThresholdMeters, Real.sqrt_le_iff]; norm_num
/-- GPS proximity witnesses: `(30, 40)` passes `100` m; `(120, 0)` and `(0, 150)` fail. -/
theorem gpsThreshold_witness :
    isValidStopVisit (0, 0) ({0, 1} : Finset (Fin 2))
      (fun i ↦ if i = 0 then (30, 40) else (150, 0)) ∧
    ¬ isValidStopVisit (0, 0) ({0, 1} : Finset (Fin 2))
      (fun i ↦ if i = 0 then (120, 0) else (0, 150)) := by
  rw [isValidStopVisit_iff_exists_distSq_le, isValidStopVisit_iff_exists_distSq_le]
  exact ⟨⟨0, by simp, by norm_num [euclideanDistSq2D]⟩,
    fun ⟨i, _, hi⟩ ↦ by fin_cases i <;> norm_num [euclideanDistSq2D] at hi⟩

end RankedPathsAndGPS

end Papers.arxiv_2306_15941
