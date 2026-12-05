module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Meister, "A fast
   algorithm for All-Pairs-Shortest-Paths suitable for neural networks", arXiv:2308.07403v1,
   https://arxiv.org/abs/2308.07403v1. Original paper copyright (c) 2023 Markus Meister, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import CslibFrontier.Algorithms.ShortestPaths.Power
public import CslibFrontier.Foundations.Combinatorics.Digraph.MatrixTree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.LinearAlgebra.Matrix.Invertible
public import PaperLib.LinearAlgebra.Matrix.PerronReducible

import Mathlib.Algebra.Order.AddGroupWithTop
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Resolvent-Based All-Pairs Shortest Paths (`arXiv:2308.07403v1`)

This module defines the graph-theoretic, matrix-analytic, greedy-descent, and analog-network
objects studied in Markus Meister, *"A fast algorithm for All-Pairs-Shortest-Paths
suitable for neural networks"* (`arXiv:2308.07403v1`).

Following Eq. (3) (`eq:adjacency`) and Footnote 1 of `arXiv:2308.07403v1`, an edge from vertex
`j` to vertex `i` is indexed at row `i` and column `j` in the adjacency matrix `A`, the weight
matrix `W`, the resolvent `Y(γ) = (1 - γ A)⁻¹`, the shortest-path distance matrix `D`, and the
R-distance `R(γ)`.

## Main definitions

* `Papers.arxiv_2308_07403.paperAdjMatrix`: paper-oriented adjacency matrix `(G.adjMatrix ℝ)ᵀ`.
* `Papers.arxiv_2308_07403.IsDirectedWalk`, `Papers.arxiv_2308_07403.walksOfLen`,
  `Papers.arxiv_2308_07403.walkCount`: directed walks and exact walk counts `N_{ij}^{(k)}`.
* `Papers.arxiv_2308_07403.resolventMatrix`, `Papers.arxiv_2308_07403.rDist`,
  `Papers.arxiv_2308_07403.roundedRDist`: the matrix resolvent `Y(γ)`, R-distance `R_{ij}(γ)`,
  and ceiling-rounded R-distance `⌈R_{ij}(γ)⌉`.
* `Papers.arxiv_2308_07403.intWeightStepMatrix`, `Papers.arxiv_2308_07403.intDist`,
  `Papers.arxiv_2308_07403.intWalkCountStep`, `Papers.arxiv_2308_07403.intWalkCount`:
  positive-integer-weighted digraphs, step matrix `X_{ij} = γ^{W_{ij}}`, distances, and walk counts.
* `Papers.arxiv_2308_07403.realWeightStepMatrix`, `Papers.arxiv_2308_07403.realDist`,
  `Papers.arxiv_2308_07403.realShortestWalkCount`: positive-real-weighted digraphs.
* `Papers.arxiv_2308_07403.criticalGain`, `Papers.arxiv_2308_07403.totalCommunicability`,
  `Papers.arxiv_2308_07403.AnalogNetworkEq`,
  `Papers.arxiv_2308_07403.IsGloballyCorrectUnweighted`,
  `Papers.arxiv_2308_07403.IsLocallyCorrectUnweighted`: critical gain, communicability,
  analog recurrent circuit equations, and global/local correctness criteria.
-/

public section

namespace Papers.arxiv_2308_07403

open Matrix MinTropical

variable {V : Type*}

/-! ### 1. Unweighted directed graphs, walks, and adjacency matrices -/

/-- The paper's adjacency matrix `A` of a directed graph `G` (Eq. (3) / `eq:adjacency`,
`main.tex:135-140`): `A i j = 1` if there is a directed edge from `j` to `i`, and `0` otherwise.
This is the transpose of `Digraph.adjMatrix ℝ G`. -/
def paperAdjMatrix (G : Digraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  (G.adjMatrix ℝ)ᵀ

/-- Entry formula for `paperAdjMatrix G`. -/
theorem paperAdjMatrix_apply (G : Digraph V) [DecidableRel G.Adj] (i j : V) :
    paperAdjMatrix G i j = if G.Adj j i then 1 else 0 := by
  simp [paperAdjMatrix]

/-- `paperAdjMatrix G` is entrywise nonnegative. -/
theorem paperAdjMatrix_nonneg (G : Digraph V) [DecidableRel G.Adj] (i j : V) :
    0 ≤ paperAdjMatrix G i j := by
  rw [paperAdjMatrix_apply]
  split_ifs <;> norm_num

/-- `paperAdjMatrix G` equals the transpose of `Digraph.adjMatrix ℝ G`. -/
theorem paperAdjMatrix_eq_transpose (G : Digraph V) [DecidableRel G.Adj] :
    paperAdjMatrix G = (G.adjMatrix ℝ)ᵀ := by
  rfl

/-- `IsDirectedWalk G u l` means that the vertex sequence `u :: l` follows directed edges of `G`. -/
def IsDirectedWalk (G : Digraph V) : V → List V → Prop
  | _, [] => True
  | u, v :: l => G.Adj u v ∧ IsDirectedWalk G v l

@[simp]
theorem isDirectedWalk_nil (G : Digraph V) (u : V) : IsDirectedWalk G u [] ↔ True := by
  rfl

@[simp]
theorem isDirectedWalk_cons (G : Digraph V) (u v : V) (l : List V) :
    IsDirectedWalk G u (v :: l) ↔ G.Adj u v ∧ IsDirectedWalk G v l := by
  rfl

/-- Concatenation preserves directed walks. -/
theorem isDirectedWalk_append {G : Digraph V} {u : V} {l₁ l₂ : List V} :
    IsDirectedWalk G u (l₁ ++ l₂) ↔
      IsDirectedWalk G u l₁ ∧ IsDirectedWalk G (l₁.getLastD u) l₂ := by
  induction l₁ generalizing u with
  | nil => simp
  | cons v l ih =>
    simp only [List.cons_append, isDirectedWalk_cons, List.getLastD_cons, ih, and_assoc]

/-- The finite set of all directed walks of length `k` from `j` to `i` in `G`. -/
def walksOfLen (G : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    ℕ → V → V → Finset (List V)
  | 0, j, i => if j = i then {[]} else ∅
  | k + 1, j, i =>
      (Finset.univ.filter fun v => G.Adj j v).biUnion fun v =>
        (walksOfLen G k v i).image (List.cons v)

@[simp]
theorem walksOfLen_zero (G : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (j i : V) : walksOfLen G 0 j i = if j = i then {[]} else ∅ := by
  rfl

@[simp]
theorem walksOfLen_succ (G : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k : ℕ) (j i : V) :
    walksOfLen G (k + 1) j i =
      (Finset.univ.filter fun v => G.Adj j v).biUnion fun v =>
        (walksOfLen G k v i).image (List.cons v) := by
  rfl

/-- Membership in `walksOfLen G k j i` characterizes directed walks of length `k` from `j`
to `i`. -/
theorem mem_walksOfLen_iff (G : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    ∀ {k : ℕ} {j i : V} {l : List V},
      l ∈ walksOfLen G k j i ↔ l.length = k ∧ IsDirectedWalk G j l ∧ l.getLastD j = i
  | 0, j, i, l => by
    cases l with
    | nil =>
      by_cases h : j = i <;> simp [h]
    | cons v l' =>
      by_cases h : j = i <;> simp [h]
  | k + 1, j, i, l => by
    cases l with
    | nil => simp
    | cons v l' =>
      simp only [walksOfLen_succ, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image, List.cons.injEq, List.length_cons, Nat.succ.injEq,
        isDirectedWalk_cons, List.getLastD_cons]
      constructor
      · rintro ⟨w, hw, l₀, hl₀, rfl, rfl⟩
        obtain ⟨hlen, hwalk, hlast⟩ := (mem_walksOfLen_iff G).mp hl₀
        exact ⟨hlen, ⟨hw, hwalk⟩, hlast⟩
      · rintro ⟨hlen, ⟨hw, hwalk⟩, hlast⟩
        exact ⟨v, hw, l', (mem_walksOfLen_iff G).mpr ⟨hlen, hwalk, hlast⟩, rfl, rfl⟩

/-- `walkCount G k i j` is `N_{ij}^{(k)}`, the number of directed walks of length `k` from `j` to
`i` in `G` (`main.tex:147`). -/
def walkCount (G : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k : ℕ) (i j : V) : ℕ :=
  (walksOfLen G k j i).card

/-- Combinatorial characterization of `walkCount G k i j` as the cardinality of `walksOfLen`. -/
theorem walkCount_eq_card (G : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k : ℕ) (i j : V) : walkCount G k i j = (walksOfLen G k j i).card := by
  rfl

@[simp]
theorem walkCount_zero (G : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (i j : V) : walkCount G 0 i j = if j = i then 1 else 0 := by
  rw [walkCount_eq_card, walksOfLen_zero]
  by_cases h : j = i <;> simp [h]

/-- Step-recurrence for `walkCount`: decomposing a `(k + 1)`-step walk at its first edge. -/
theorem walkCount_succ (G : Digraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (k : ℕ) (i j : V) :
    walkCount G (k + 1) i j = ∑ v : V, (if G.Adj j v then 1 else 0) * walkCount G k i v := by
  rw [walkCount_eq_card, walksOfLen_succ, Finset.card_biUnion]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hv
    · rw [Finset.card_image_of_injective _ List.cons_injective, one_mul, walkCount_eq_card]
    · simp
  · intro v₁ _ v₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro l hl₁ hl₂
    rw [Finset.mem_image] at hl₁ hl₂
    rcases hl₁ with ⟨l₁, _, rfl⟩
    rcases hl₂ with ⟨l₂, _, heq⟩
    exact hne (List.cons.inj heq).1.symm

/-- Maximum out-degree of a finite directed graph `G`. -/
def maxOutDeg (G : Digraph V) [Fintype V] [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup fun v : V => (Finset.univ.filter fun w => G.Adj v w).card

/-- Supremum formula for `maxOutDeg G`. -/
theorem maxOutDeg_eq_sup (G : Digraph V) [Fintype V] [DecidableRel G.Adj] :
    maxOutDeg G = Finset.univ.sup fun v : V => (Finset.univ.filter fun w => G.Adj v w).card := by
  rfl

/-- Every vertex's out-degree is bounded by `maxOutDeg G`. -/
theorem outDeg_le_maxOutDeg (G : Digraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    (Finset.univ.filter fun w => G.Adj v w).card ≤ maxOutDeg G :=
  Finset.le_sup (f := fun u : V => (Finset.univ.filter fun w => G.Adj u w).card) (Finset.mem_univ v)

/-- Walk count upper bound `walkCount G k i j ≤ (maxOutDeg G) ^ k`. -/
theorem walkCount_le_maxOutDeg_pow (G : Digraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (k : ℕ) (i j : V) :
    walkCount G k i j ≤ maxOutDeg G ^ k := by
  induction k generalizing j with
  | zero =>
    rw [walkCount_zero, pow_zero]
    split_ifs <;> omega
  | succ k ih =>
    rw [walkCount_succ, pow_succ']
    calc ∑ v : V, (if G.Adj j v then 1 else 0) * walkCount G k i v
        ≤ ∑ v : V, (if G.Adj j v then 1 else 0) * maxOutDeg G ^ k := by
          refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (ih v)
      _ = (∑ v : V, if G.Adj j v then 1 else 0) * maxOutDeg G ^ k := by
          rw [Finset.sum_mul]
      _ = (Finset.univ.filter fun v => G.Adj j v).card * maxOutDeg G ^ k := by
          rw [Finset.card_filter]
      _ ≤ maxOutDeg G * maxOutDeg G ^ k :=
          Nat.mul_le_mul_right _ (outDeg_le_maxOutDeg G j)

/-! ### 2. Resolvent matrix, R-distance, critical gain, and communicability -/

/-- The resolvent matrix `Y(γ) = (1 - γ A)⁻¹` (Eq. (4) / `eq:inverse`, `main.tex:153`). -/
noncomputable def resolventMatrix [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (γ : ℝ) : Matrix V V ℝ :=
  (1 - γ • A)⁻¹

/-- Formula for `resolventMatrix A γ`. -/
theorem resolventMatrix_eq_inv [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (γ : ℝ) :
    resolventMatrix A γ = (1 - γ • A)⁻¹ := by
  rfl

/-- The R-distance `R_{ij}(γ) = log(Y_{ij}(γ)) / log(γ)` for an adjacency matrix `A`
(Eq. (9) / `eq:distance-function`, `main.tex:184`). -/
noncomputable def rDist [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (γ : ℝ) (i j : V) : ℝ :=
  Real.log (resolventMatrix A γ i j) / Real.log γ

/-- Formula for `rDist A γ i j`. -/
theorem rDist_eq_div_log [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (γ : ℝ) (i j : V) :
    rDist A γ i j = Real.log (resolventMatrix A γ i j) / Real.log γ := by
  rfl

/-- The ceiling-rounded R-distance `⌈R_{ij}(γ)⌉` (Eq. (10) / `eq:rounded-distance-function`,
`main.tex:190`). -/
noncomputable def roundedRDist [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (γ : ℝ) (i j : V) : ℤ :=
  ⌈rDist A γ i j⌉

/-- Formula for `roundedRDist A γ i j`. -/
theorem roundedRDist_eq_ceil [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (γ : ℝ) (i j : V) :
    roundedRDist A γ i j = ⌈rDist A γ i j⌉ := by
  rfl

/-- The weighted resolvent `Y = (1 - X)⁻¹` for a step-weight matrix `X` (`main.tex:224`). -/
noncomputable def weightedResolvent [Fintype V] [DecidableEq V]
    (X : Matrix V V ℝ) : Matrix V V ℝ :=
  (1 - X)⁻¹

/-- Formula for `weightedResolvent X`. -/
theorem weightedResolvent_eq_inv [Fintype V] [DecidableEq V] (X : Matrix V V ℝ) :
    weightedResolvent X = (1 - X)⁻¹ := by
  rfl

/-- The weighted R-distance `R_{ij}(γ) = log([(1 - X)⁻¹]_{ij}) / log(γ)`
(Eqs. (1), (13), (17), `main.tex:116,261,287`). -/
noncomputable def weightedRDist [Fintype V] [DecidableEq V]
    (X : Matrix V V ℝ) (γ : ℝ) (i j : V) : ℝ :=
  Real.log (weightedResolvent X i j) / Real.log γ

/-- Formula for `weightedRDist X γ i j`. -/
theorem weightedRDist_eq_div_log [Fintype V] [DecidableEq V]
    (X : Matrix V V ℝ) (γ : ℝ) (i j : V) :
    weightedRDist X γ i j = Real.log (weightedResolvent X i j) / Real.log γ := by
  rfl

/-- The unweighted R-distance coincides with `weightedRDist (γ • A) γ`. -/
theorem rDist_eq_weightedRDist [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (γ : ℝ) (i j : V) :
    rDist A γ i j = weightedRDist (γ • A) γ i j := by
  rfl

/-- The critical gain `γ_c = 1 / λ_max` where `λ_max = Matrix.perronRoot A` is the spectral radius
of `A` (Eq. (18) / `eq:critical-gain`, `main.tex:310`). -/
noncomputable def criticalGain [Fintype V] (A : Matrix V V ℝ) : ℝ :=
  (Matrix.perronRoot A)⁻¹

/-- Formula for `criticalGain A`. -/
theorem criticalGain_eq_inv_perronRoot [Fintype V] (A : Matrix V V ℝ) :
    criticalGain A = (Matrix.perronRoot A)⁻¹ := by
  rfl

/-- Resolvent-based total communicability `C_r(A) = ∑_{i,j} [(1 - γ A)⁻¹]_{ij}`
(Benzi–Klymko 2013; Eq. (27), `main.tex:456`). -/
noncomputable def totalCommunicability [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (γ : ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, resolventMatrix A γ i j

/-- Formula for `totalCommunicability A γ`. -/
theorem totalCommunicability_eq_sum [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (γ : ℝ) :
    totalCommunicability A γ = ∑ i : V, ∑ j : V, resolventMatrix A γ i j := by
  rfl

/-- The recurrent linear analog circuit equations `v = γ w` and `w = u + A v`
(Eqs. (22)–(23), `main.tex:403,410`). -/
def AnalogNetworkEq [Fintype V] (A : Matrix V V ℝ) (γ : ℝ) (u v w : V → ℝ) : Prop :=
  v = γ • w ∧ w = u + A *ᵥ v

/-- Characterization of `AnalogNetworkEq`. -/
theorem analogNetworkEq_iff [Fintype V] (A : Matrix V V ℝ) (γ : ℝ) (u v w : V → ℝ) :
    AnalogNetworkEq A γ u v w ↔ v = γ • w ∧ w = u + A *ᵥ v := by
  rfl

/-! ### 3. Positive-integer-weighted directed graphs (Section 2.2) -/

/-- A `WithTop ℕ`-valued weight matrix `W` (where `W i j` is the weight of edge `j → i` and `⊤`
means no edge) has positive integer weights when no edge has weight `0` (`main.tex:199-207`). -/
def IsPosNatWeight (W : Matrix V V (WithTop ℕ)) : Prop :=
  ∀ i j : V, W i j ≠ (0 : WithTop ℕ)

/-- Characterization of `IsPosNatWeight`. -/
theorem isPosNatWeight_iff (W : Matrix V V (WithTop ℕ)) :
    IsPosNatWeight W ↔ ∀ i j : V, W i j ≠ (0 : WithTop ℕ) := by
  rfl

/-- Every finite entry of a positive-integer weight matrix is at least `1`. -/
theorem IsPosNatWeight.pos {W : Matrix V V (WithTop ℕ)} (hW : IsPosNatWeight W)
    {i j : V} {w : ℕ} (hw : W i j = (w : WithTop ℕ)) : 0 < w := by
  by_contra h0
  have hw0 : w = 0 := by omega
  subst hw0
  exact hW i j hw

/-- Support directed graph of an integer-weighted matrix `W` (edge `j → i` iff `W i j ≠ ⊤`). -/
def intSupportDigraph (W : Matrix V V (WithTop ℕ)) : Digraph V where
  Adj j i := W i j ≠ ⊤

/-- Adjacency characterization of `intSupportDigraph W`. -/
theorem intSupportDigraph_adj_iff (W : Matrix V V (WithTop ℕ)) (j i : V) :
    (intSupportDigraph W).Adj j i ↔ W i j ≠ ⊤ := by
  rfl

instance instDecidableRelIntSupportDigraph (W : Matrix V V (WithTop ℕ)) :
    DecidableRel (intSupportDigraph W).Adj :=
  fun j i => inferInstanceAs (Decidable (W i j ≠ ⊤))

/-- The min-tropical matrix corresponding to `W` in `Cslib.Algorithms.ShortestPaths` orientation
(entry `(j, i)` is edge `j → i`). -/
def intTropMatrix (W : Matrix V V (WithTop ℕ)) : Matrix V V (MinTropical (WithTop ℕ)) :=
  Matrix.of fun j i => MinTropical.trop (W i j)

/-- Entry formula for `intTropMatrix W`. -/
theorem intTropMatrix_apply (W : Matrix V V (WithTop ℕ)) (j i : V) :
    intTropMatrix W j i = MinTropical.trop (W i j) := by
  rfl

/-- Every `WithTop ℕ`-weighted matrix has no negative cycles over `MinTropical (WithTop ℕ)`. -/
theorem noNegCycle_intTropMatrix (W : Matrix V V (WithTop ℕ)) :
    Cslib.Algorithms.ShortestPaths.NoNegCycle (intTropMatrix W) := by
  intro i l _
  change (1 : MinTropical (WithTop ℕ)) ≤ _
  rw [← MinTropical.untrop_le_iff, MinTropical.untrop_one]
  exact bot_le

/-- Exact shortest-path distance `D_{ij}` from `j` to `i` for an integer-weighted digraph `W`,
computed via `Cslib.Algorithms.ShortestPaths` tropical matrix powers (`main.tex:205`). -/
def intDist [Fintype V] [DecidableEq V] (W : Matrix V V (WithTop ℕ)) (i j : V) : WithTop ℕ :=
  MinTropical.untrop (((1 + intTropMatrix W) ^ (Fintype.card V - 1)) j i)

/-- Formula for `intDist W i j` in terms of tropical matrix powers. -/
theorem intDist_eq_untrop [Fintype V] [DecidableEq V] (W : Matrix V V (WithTop ℕ)) (i j : V) :
    intDist W i j = MinTropical.untrop (((1 + intTropMatrix W) ^ (Fintype.card V - 1)) j i) := by
  rfl

/-- The canonical unweighted weight matrix (`1` on edges `j → i`, `⊤` otherwise; `main.tex:207`). -/
def unweightedWeightMatrix (G : Digraph V) [DecidableRel G.Adj] : Matrix V V (WithTop ℕ) :=
  Matrix.of fun i j => if G.Adj j i then (1 : WithTop ℕ) else ⊤

/-- Entry formula for `unweightedWeightMatrix G`. -/
theorem unweightedWeightMatrix_apply (G : Digraph V) [DecidableRel G.Adj] (i j : V) :
    unweightedWeightMatrix G i j = if G.Adj j i then (1 : WithTop ℕ) else ⊤ := by
  rfl

/-- `unweightedWeightMatrix G` has positive integer weights. -/
theorem isPosNatWeight_unweightedWeightMatrix (G : Digraph V) [DecidableRel G.Adj] :
    IsPosNatWeight (unweightedWeightMatrix G) := by
  intro i j
  rw [unweightedWeightMatrix_apply]
  split_ifs <;> simp

/-- Support digraph of `unweightedWeightMatrix G` is `G` itself. -/
theorem intSupportDigraph_unweightedWeightMatrix (G : Digraph V) [DecidableRel G.Adj] :
    intSupportDigraph (unweightedWeightMatrix G) = G := by
  ext j i
  simp [intSupportDigraph, unweightedWeightMatrix]

/-- Shortest-path distance `D_{ij}` from `j` to `i` in an unweighted digraph `G`
(`main.tex:166`). -/
def unweightedDist [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (i j : V) : WithTop ℕ :=
  intDist (unweightedWeightMatrix G) i j

/-- `unweightedDist G` is the integer-weighted distance of `unweightedWeightMatrix G`. -/
theorem unweightedDist_eq_intDist [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (i j : V) : unweightedDist G i j = intDist (unweightedWeightMatrix G) i j := by
  rfl

/-- Maximum finite shortest-path distance in an unweighted digraph `G`. -/
def maxFiniteUnweightedDist [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup fun p : V × V => (unweightedDist G p.1 p.2).untopD 0

/-- Supremum formula for `maxFiniteUnweightedDist G`. -/
theorem maxFiniteUnweightedDist_eq_sup [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] :
    maxFiniteUnweightedDist G =
      Finset.univ.sup fun p : V × V => (unweightedDist G p.1 p.2).untopD 0 := by
  rfl

/-- Every finite unweighted shortest distance is bounded by `maxFiniteUnweightedDist G`. -/
theorem le_maxFiniteUnweightedDist [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    {i j : V} {d : ℕ} (hd : unweightedDist G i j = (d : WithTop ℕ)) :
    d ≤ maxFiniteUnweightedDist G := by
  have h := Finset.le_sup
    (f := fun p : V × V => (unweightedDist G p.1 p.2).untopD 0) (Finset.mem_univ (i, j))
  rw [hd] at h
  exact h

/-- Maximum finite shortest-path distance in an integer-weighted digraph `W`. -/
def maxFiniteIntDist [Fintype V] [DecidableEq V] (W : Matrix V V (WithTop ℕ)) : ℕ :=
  Finset.univ.sup fun p : V × V => (intDist W p.1 p.2).untopD 0

/-- Supremum formula for `maxFiniteIntDist W`. -/
theorem maxFiniteIntDist_eq_sup [Fintype V] [DecidableEq V] (W : Matrix V V (WithTop ℕ)) :
    maxFiniteIntDist W = Finset.univ.sup fun p : V × V => (intDist W p.1 p.2).untopD 0 := by
  rfl

/-- Every finite integer-weighted shortest distance is bounded by `maxFiniteIntDist W`. -/
theorem le_maxFiniteIntDist [Fintype V] [DecidableEq V] (W : Matrix V V (WithTop ℕ))
    {i j : V} {d : ℕ} (hd : intDist W i j = (d : WithTop ℕ)) :
    d ≤ maxFiniteIntDist W := by
  have h := Finset.le_sup
    (f := fun p : V × V => (intDist W p.1 p.2).untopD 0) (Finset.mem_univ (i, j))
  rw [hd] at h
  exact h

/-- Total weight of a walk `l` starting at `j` in an integer-weighted digraph `W`. -/
def intWalkWeight (W : Matrix V V (WithTop ℕ)) (j : V) (l : List V) : WithTop ℕ :=
  MinTropical.untrop (Cslib.Algorithms.ShortestPaths.walkWeight (intTropMatrix W) j l)

/-- Relationship between `intWalkWeight` and `Cslib.Algorithms.ShortestPaths.walkWeight`. -/
theorem intWalkWeight_eq_untrop (W : Matrix V V (WithTop ℕ)) (j : V) (l : List V) :
    intWalkWeight W j l =
      MinTropical.untrop (Cslib.Algorithms.ShortestPaths.walkWeight (intTropMatrix W) j l) := by
  rfl

@[simp]
theorem intWalkWeight_nil (W : Matrix V V (WithTop ℕ)) (j : V) :
    intWalkWeight W j [] = 0 := by
  simp [intWalkWeight]

@[simp]
theorem intWalkWeight_cons (W : Matrix V V (WithTop ℕ)) (j v : V) (l : List V) :
    intWalkWeight W j (v :: l) = W v j + intWalkWeight W v l := by
  simp [intWalkWeight, MinTropical.untrop_mul, intTropMatrix_apply]

/-- The step-weight matrix `X_{ij}(γ) = γ^{W_{ij}}` (and `0` when `W_{ij} = ⊤`;
`main.tex:212-219`). -/
def intWeightStepMatrix (W : Matrix V V (WithTop ℕ)) (γ : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j =>
    match W i j with
    | ⊤ => 0
    | (w : ℕ) => γ ^ w

/-- Entry formula for `intWeightStepMatrix` on a finite edge weight. -/
theorem intWeightStepMatrix_apply_coe (W : Matrix V V (WithTop ℕ)) (γ : ℝ) {i j : V} {w : ℕ}
    (hw : W i j = (w : WithTop ℕ)) : intWeightStepMatrix W γ i j = γ ^ w := by
  simp [intWeightStepMatrix, hw]

/-- Entry formula for `intWeightStepMatrix` when no edge exists (`W i j = ⊤`). -/
theorem intWeightStepMatrix_apply_top (W : Matrix V V (WithTop ℕ)) (γ : ℝ) {i j : V}
    (hw : W i j = ⊤) : intWeightStepMatrix W γ i j = 0 := by
  simp [intWeightStepMatrix, hw]

/-- `intWeightStepMatrix W γ` is entrywise nonnegative whenever `0 ≤ γ`. -/
theorem intWeightStepMatrix_nonneg (W : Matrix V V (WithTop ℕ)) {γ : ℝ} (hγ : 0 ≤ γ)
    (i j : V) : 0 ≤ intWeightStepMatrix W γ i j := by
  simp only [intWeightStepMatrix, Matrix.of_apply]
  cases h : W i j with
  | top => exact le_rfl
  | coe w => exact pow_nonneg hγ w

/-- Special case: for an unweighted graph (`W_{ij} ∈ {1, ∞}`), `X(γ) = γ A` (`main.tex:228`). -/
theorem intWeightStepMatrix_unweighted (G : Digraph V) [DecidableRel G.Adj] (γ : ℝ) :
    intWeightStepMatrix (unweightedWeightMatrix G) γ = γ • paperAdjMatrix G := by
  ext i j
  simp only [intWeightStepMatrix, unweightedWeightMatrix, Matrix.of_apply, Matrix.smul_apply,
    paperAdjMatrix_apply, smul_eq_mul]
  split_ifs with h
  · change γ ^ (1 : ℕ) = γ * 1
    simp
  · simp

/-- `intWalkCountStep W k d i j` is `M_{ij}^{(k,d)}`, the number of `k`-step walks from `j` to `i`
with total integer weight `d` (`main.tex:237`). -/
def intWalkCountStep [Fintype V] [DecidableEq V] (W : Matrix V V (WithTop ℕ))
    (k d : ℕ) (i j : V) : ℕ :=
  ((walksOfLen (intSupportDigraph W) k j i).filter fun l => intWalkWeight W j l = d).card

/-- Combinatorial cardinality formula for `intWalkCountStep`. -/
theorem intWalkCountStep_eq_card [Fintype V] [DecidableEq V] (W : Matrix V V (WithTop ℕ))
    (k d : ℕ) (i j : V) :
    intWalkCountStep W k d i j =
      ((walksOfLen (intSupportDigraph W) k j i).filter fun l => intWalkWeight W j l = d).card := by
  rfl

/-- `intWalkCount W d i j` is `N_{ij}^{(d)}`, the number of walks from `j` to `i` with total
integer weight `d` (for positive integer weights, every such walk has at most `d` steps;
`main.tex:249`). -/
def intWalkCount [Fintype V] [DecidableEq V] (W : Matrix V V (WithTop ℕ))
    (d : ℕ) (i j : V) : ℕ :=
  ∑ k ∈ Finset.range (d + 1), intWalkCountStep W k d i j

/-- Sum-over-steps formula for `intWalkCount`. -/
theorem intWalkCount_eq_sum [Fintype V] [DecidableEq V] (W : Matrix V V (WithTop ℕ))
    (d : ℕ) (i j : V) :
    intWalkCount W d i j = ∑ k ∈ Finset.range (d + 1), intWalkCountStep W k d i j := by
  rfl

/-! ### 4. Positive-real-weighted directed graphs (Section 2.3) -/

/-- A `WithTop ℝ`-valued weight matrix `W` (where `W i j` is the weight of edge `j → i` and `⊤`
means no edge) has positive real weights when every finite entry is strictly positive
(`main.tex:270-272`). -/
def IsPosRealWeight (W : Matrix V V (WithTop ℝ)) : Prop :=
  ∀ i j : V, ∀ w : ℝ, W i j = (w : WithTop ℝ) → 0 < w

/-- Characterization of `IsPosRealWeight`. -/
theorem isPosRealWeight_iff (W : Matrix V V (WithTop ℝ)) :
    IsPosRealWeight W ↔ ∀ i j : V, ∀ w : ℝ, W i j = (w : WithTop ℝ) → 0 < w := by
  rfl

/-- Support directed graph of a real-weighted matrix `W` (edge `j → i` iff `W i j ≠ ⊤`). -/
def realSupportDigraph (W : Matrix V V (WithTop ℝ)) : Digraph V where
  Adj j i := W i j ≠ ⊤

/-- Adjacency characterization of `realSupportDigraph W`. -/
theorem realSupportDigraph_adj_iff (W : Matrix V V (WithTop ℝ)) (j i : V) :
    (realSupportDigraph W).Adj j i ↔ W i j ≠ ⊤ := by
  rfl

/-- The min-tropical matrix corresponding to a real-weighted matrix `W` in
`Cslib.Algorithms.ShortestPaths` orientation (entry `(j, i)` is edge `j → i`). -/
def realTropMatrix (W : Matrix V V (WithTop ℝ)) : Matrix V V (MinTropical (WithTop ℝ)) :=
  Matrix.of fun j i => MinTropical.trop (W i j)

/-- Entry formula for `realTropMatrix W`. -/
theorem realTropMatrix_apply (W : Matrix V V (WithTop ℝ)) (j i : V) :
    realTropMatrix W j i = MinTropical.trop (W i j) := by
  rfl

/-- Every positive-real-weighted matrix has no negative cycles over `MinTropical (WithTop ℝ)`. -/
theorem noNegCycle_realTropMatrix {W : Matrix V V (WithTop ℝ)} (hW : IsPosRealWeight W) :
    Cslib.Algorithms.ShortestPaths.NoNegCycle (realTropMatrix W) := by
  intro i l _
  have hwalk : ∀ (u : V) (p : List V),
      (1 : MinTropical (WithTop ℝ)) ≤
        Cslib.Algorithms.ShortestPaths.walkWeight (realTropMatrix W) u p := by
    intro u p
    induction p generalizing u with
    | nil => simp
    | cons v p ih =>
      rw [Cslib.Algorithms.ShortestPaths.walkWeight_cons]
      have hstep : (1 : MinTropical (WithTop ℝ)) ≤ realTropMatrix W u v := by
        rw [realTropMatrix_apply, ← MinTropical.untrop_le_iff, MinTropical.untrop_one,
          MinTropical.untrop_trop]
        cases hw : W v u with
        | top => exact le_top
        | coe r =>
          exact WithTop.coe_le_coe.mpr (hW v u r hw).le
      exact one_le_mul hstep (ih v)
  exact hwalk i l

/-- Exact shortest-path distance `D_{ij}` from `j` to `i` for a real-weighted digraph `W`,
computed via `Cslib.Algorithms.ShortestPaths` tropical matrix powers (`main.tex:278`). -/
noncomputable def realDist [Fintype V] [DecidableEq V]
    (W : Matrix V V (WithTop ℝ)) (i j : V) : WithTop ℝ :=
  MinTropical.untrop (((1 + realTropMatrix W) ^ (Fintype.card V - 1)) j i)

/-- Formula for `realDist W i j` in terms of tropical matrix powers. -/
theorem realDist_eq_untrop [Fintype V] [DecidableEq V] (W : Matrix V V (WithTop ℝ)) (i j : V) :
    realDist W i j = MinTropical.untrop (((1 + realTropMatrix W) ^ (Fintype.card V - 1)) j i) := by
  rfl

/-- Total weight of a walk `l` starting at `j` in a real-weighted digraph `W`. -/
def realWalkWeight (W : Matrix V V (WithTop ℝ)) (j : V) (l : List V) : WithTop ℝ :=
  MinTropical.untrop (Cslib.Algorithms.ShortestPaths.walkWeight (realTropMatrix W) j l)

/-- Relationship between `realWalkWeight` and `Cslib.Algorithms.ShortestPaths.walkWeight`. -/
theorem realWalkWeight_eq_untrop (W : Matrix V V (WithTop ℝ)) (j : V) (l : List V) :
    realWalkWeight W j l =
      MinTropical.untrop (Cslib.Algorithms.ShortestPaths.walkWeight (realTropMatrix W) j l) := by
  rfl

@[simp]
theorem realWalkWeight_nil (W : Matrix V V (WithTop ℝ)) (j : V) :
    realWalkWeight W j [] = 0 := by
  simp [realWalkWeight]

@[simp]
theorem realWalkWeight_cons (W : Matrix V V (WithTop ℝ)) (j v : V) (l : List V) :
    realWalkWeight W j (v :: l) = W v j + realWalkWeight W v l := by
  simp [realWalkWeight, MinTropical.untrop_mul, realTropMatrix_apply]

/-- The real-weighted step matrix `X_{ij}(γ) = γ^{W_{ij}}` (and `0` when `W_{ij} = ⊤`;
`main.tex:272-276`). -/
noncomputable def realWeightStepMatrix (W : Matrix V V (WithTop ℝ)) (γ : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j =>
    match W i j with
    | ⊤ => 0
    | (w : ℝ) => Real.rpow γ w

/-- Entry formula for `realWeightStepMatrix` on a finite edge weight. -/
theorem realWeightStepMatrix_apply_coe (W : Matrix V V (WithTop ℝ)) (γ : ℝ) {i j : V} {w : ℝ}
    (hw : W i j = (w : WithTop ℝ)) : realWeightStepMatrix W γ i j = γ ^ w := by
  simp [realWeightStepMatrix, hw]

/-- Entry formula for `realWeightStepMatrix` when no edge exists (`W i j = ⊤`). -/
theorem realWeightStepMatrix_apply_top (W : Matrix V V (WithTop ℝ)) (γ : ℝ) {i j : V}
    (hw : W i j = ⊤) : realWeightStepMatrix W γ i j = 0 := by
  simp [realWeightStepMatrix, hw]

/-- `realWeightStepMatrix W γ` is entrywise nonnegative whenever `0 ≤ γ`. -/
theorem realWeightStepMatrix_nonneg (W : Matrix V V (WithTop ℝ)) {γ : ℝ} (hγ : 0 ≤ γ)
    (i j : V) : 0 ≤ realWeightStepMatrix W γ i j := by
  simp only [realWeightStepMatrix, Matrix.of_apply]
  cases h : W i j with
  | top => exact le_rfl
  | coe w => exact Real.rpow_nonneg hγ w

/-- Number of shortest walks from `j` to `i` achieving `realDist W i j` in a real-weighted
digraph `W`. -/
noncomputable def realShortestWalkCount [Fintype V] [DecidableEq V]
    (W : Matrix V V (WithTop ℝ)) (i j : V) : ℕ :=
  Nat.card { l : List V //
    IsDirectedWalk (realSupportDigraph W) j l ∧
      l.getLastD j = i ∧
      realWalkWeight W j l = realDist W i j }

/-- Characterization of `realShortestWalkCount`. -/
theorem realShortestWalkCount_eq_natCard [Fintype V] [DecidableEq V]
    (W : Matrix V V (WithTop ℝ)) (i j : V) :
    realShortestWalkCount W i j =
      Nat.card { l : List V //
        IsDirectedWalk (realSupportDigraph W) j l ∧
          l.getLastD j = i ∧
          realWalkWeight W j l = realDist W i j } := by
  rfl

/-! ### 5. Global and local correctness for greedy shortest-path descent (Section 3.1–3.3) -/

/-- Global accuracy of the rounded R-distance on an unweighted digraph `G` (Section 3.1,
Eq. (10), `main.tex:190,303`): for every reachable pair `(j, i)`, `⌈R_{ij}(γ)⌉ = D_{ij}`. -/
def IsGloballyCorrectUnweighted [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (γ : ℝ) : Prop :=
  ∀ i j : V, ∀ d : ℕ, unweightedDist G i j = (d : WithTop ℕ) →
    roundedRDist (paperAdjMatrix G) γ i j = (d : ℤ)

/-- Characterization of `IsGloballyCorrectUnweighted`. -/
theorem isGloballyCorrectUnweighted_iff [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (γ : ℝ) :
    IsGloballyCorrectUnweighted G γ ↔
      ∀ i j : V, ∀ d : ℕ, unweightedDist G i j = (d : WithTop ℕ) →
        roundedRDist (paperAdjMatrix G) γ i j = (d : ℤ) := by
  rfl

/-- `j` is an exact shortest-path successor of `i` toward goal `g` in an unweighted digraph `G`
(Eq. (21) / `eq:descent`, `main.tex:347`). -/
def IsOptimalUnweightedSuccessor [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (g i j : V) : Prop :=
  G.Adj i j ∧ unweightedDist G g j ≠ ⊤ ∧
    ∀ j' : V, G.Adj i j' → unweightedDist G g j ≤ unweightedDist G g j'

/-- Characterization of `IsOptimalUnweightedSuccessor`. -/
theorem isOptimalUnweightedSuccessor_iff [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (g i j : V) :
    IsOptimalUnweightedSuccessor G g i j ↔
      G.Adj i j ∧ unweightedDist G g j ≠ ⊤ ∧
        ∀ j' : V, G.Adj i j' → unweightedDist G g j ≤ unweightedDist G g j' := by
  rfl

/-- `j` minimizes the R-distance `R_{g j}(γ)` among successors of `i` that can reach `g`
(Section 3.2, Eq. (21) / `eq:descent`, `main.tex:347-352`). -/
def IsRDistOptimalSuccessor [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (γ : ℝ) (g i j : V) : Prop :=
  G.Adj i j ∧ unweightedDist G g j ≠ ⊤ ∧
    ∀ j' : V, G.Adj i j' → unweightedDist G g j' ≠ ⊤ →
      rDist (paperAdjMatrix G) γ g j ≤ rDist (paperAdjMatrix G) γ g j'

/-- Characterization of `IsRDistOptimalSuccessor`. -/
theorem isRDistOptimalSuccessor_iff [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (γ : ℝ) (g i j : V) :
    IsRDistOptimalSuccessor G γ g i j ↔
      G.Adj i j ∧ unweightedDist G g j ≠ ⊤ ∧
        ∀ j' : V, G.Adj i j' → unweightedDist G g j' ≠ ⊤ →
          rDist (paperAdjMatrix G) γ g j ≤ rDist (paperAdjMatrix G) γ g j' := by
  rfl

/-- Local correctness of the R-distance on an unweighted digraph `G` (Section 3.2,
`main.tex:352`): for every start `i ≠ g` that can reach `g`, every successor minimizing
`R_{g j}(γ)` is an exact shortest-path successor minimizing `D_{g j}`. -/
def IsLocallyCorrectUnweighted [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (γ : ℝ) : Prop :=
  ∀ g i : V, i ≠ g → unweightedDist G g i ≠ ⊤ →
    ∀ j : V, IsRDistOptimalSuccessor G γ g i j → IsOptimalUnweightedSuccessor G g i j

/-- Characterization of `IsLocallyCorrectUnweighted`. -/
theorem isLocallyCorrectUnweighted_iff [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (γ : ℝ) :
    IsLocallyCorrectUnweighted G γ ↔
      ∀ g i : V, i ≠ g → unweightedDist G g i ≠ ⊤ →
        ∀ j : V, IsRDistOptimalSuccessor G γ g i j → IsOptimalUnweightedSuccessor G g i j := by
  rfl

/-- `j` is an exact shortest-path successor of `i` toward goal `g` in a positive-real-weighted
digraph `W` (minimizing `W_{j i} + D_{g j}`). -/
def IsOptimalWeightedSuccessor [Fintype V] [DecidableEq V]
    (W : Matrix V V (WithTop ℝ)) (g i j : V) : Prop :=
  W j i ≠ ⊤ ∧ realDist W g j ≠ ⊤ ∧
    ∀ j' : V, W j' i ≠ ⊤ → W j i + realDist W g j ≤ W j' i + realDist W g j'

/-- Characterization of `IsOptimalWeightedSuccessor`. -/
theorem isOptimalWeightedSuccessor_iff [Fintype V] [DecidableEq V]
    (W : Matrix V V (WithTop ℝ)) (g i j : V) :
    IsOptimalWeightedSuccessor W g i j ↔
      W j i ≠ ⊤ ∧ realDist W g j ≠ ⊤ ∧
        ∀ j' : V, W j' i ≠ ⊤ → W j i + realDist W g j ≤ W j' i + realDist W g j' := by
  rfl

/-- `j` minimizes `W_{j i} + R_{g j}(γ)` among successors of `i` that can reach `g` in a
positive-real-weighted digraph `W` (Section 3.3, `main.tex:365-369`). -/
def IsWeightedRDistOptimalSuccessor [Fintype V] [DecidableEq V]
    (W : Matrix V V (WithTop ℝ)) (γ : ℝ) (g i j : V) : Prop :=
  ∃ w : ℝ, W j i = (w : WithTop ℝ) ∧ realDist W g j ≠ ⊤ ∧
    ∀ j' : V, ∀ w' : ℝ, W j' i = (w' : WithTop ℝ) → realDist W g j' ≠ ⊤ →
      w + weightedRDist (realWeightStepMatrix W γ) γ g j ≤
        w' + weightedRDist (realWeightStepMatrix W γ) γ g j'

/-- Characterization of `IsWeightedRDistOptimalSuccessor`. -/
theorem isWeightedRDistOptimalSuccessor_iff [Fintype V] [DecidableEq V]
    (W : Matrix V V (WithTop ℝ)) (γ : ℝ) (g i j : V) :
    IsWeightedRDistOptimalSuccessor W γ g i j ↔
      ∃ w : ℝ, W j i = (w : WithTop ℝ) ∧ realDist W g j ≠ ⊤ ∧
        ∀ j' : V, ∀ w' : ℝ, W j' i = (w' : WithTop ℝ) → realDist W g j' ≠ ⊤ →
          w + weightedRDist (realWeightStepMatrix W γ) γ g j ≤
            w' + weightedRDist (realWeightStepMatrix W γ) γ g j' := by
  rfl

end Papers.arxiv_2308_07403
