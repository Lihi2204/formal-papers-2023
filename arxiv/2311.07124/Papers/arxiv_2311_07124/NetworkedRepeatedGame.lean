module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daizhan Cheng, Changxi Li, "Design of
   zero-determinant strategies and its application to networked repeated games",
   arXiv:2311.07124, https://arxiv.org/abs/2311.07124v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_07124/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Sym.Card
public import Papers.arxiv_2311_07124.ZeroDeterminantDesign

import Mathlib.Tactic

/-!
# Zero-Determinant Strategies for Networked Repeated Games via Fictitious Opponent Players

This module formalizes under standard Lean axioms the fictitious opponent player (FOP) reduction
and zero-determinant (ZD) strategy design theory for networked repeated games (NRGs), corresponding
to Section 4 (`main.tex` lines 939–1182, Subsections 4.1 and 4.2) of Cheng and Li
(`arXiv:2311.07124v1`):

1. **Symmetric fundamental games and networked repeated games**: symmetric two-player games
   $G \in \mathcal{G}_{[2; k, k]}$ satisfying $c_1(x, y) = c_2(y, x)$, their embedding into
   `FiniteGame 2 ![k, k]`, and networked repeated games $G^{nr} = ((N, E), G, \Pi)$ over an
   arbitrary (possibly infinite) vertex type $V$ with local neighborhood update rules.
2. **Fictitious opponent player (FOP) strategy space and stars-and-bars reduction**: ordered
   neighborhood profile count $k^{\deg(i)}$, unordered action-histogram strategy space
   $S_{-i} = \{(d_1, \dots, d_k) \in \mathbb{N}^k \mid \sum_{j=1}^k d_j = d\}$, canonical bijection
   with `Sym (Fin k) d`, exact stars-and-bars cardinality $\binom{k + d - 1}{d} =
   \frac{(k + d - 1)!}{(k - 1)!\, d!} \le k^d$ (with strict inequality for $k, d \ge 2$), and exact
   equality between pairwise network payoffs and aggregate FOP payoffs.
3. **Networked Prisoner's Dilemma and general degree-$d$ binary FOP games**: Prisoner's Dilemma
   fundamental game ($S < P < R < T$), canonical equivalence $S_{-i} \simeq \mathrm{Fin}(d + 1)$,
   explicit row-major payoff vectors $V^c_i, V^c_{-i}$ and extraction vector $\xi_{1,1}$ for
   arbitrary degree $d$, and general pinning and extortion enforcement and availability theorems.
4. **Non-homogeneous 9-player network and $-\xi_{1,1}$ sign counterexample**: exact encoding of the
   9-vertex network graph, degree and vector verifications for players $A$ ($\deg = 2$), $B$
   ($\deg = 3$), and $C$ ($\deg = 4$), counterexample showing that the $-\xi_{1,1}$ sign fails to
   enforce $\ell(E c_A, E c_{-A}, 1) = 0$ under any primitive PEE, and repaired $+\xi_{1,1}$
   pinning and extortion availability witnesses for all three players $A, B, C$.
5. **Cycle ring networks of arbitrary size**: reuse of `SimpleGraph.cycleGraph (n + 3)` for all
   $n \in \mathbb{N}$, ring-size-independent degree-2 FOP reduction, Press–Dyson /
   Hilbe–Nowak–Sigmund permissibility obstruction for slope $1/2$ across all Prisoner's Dilemma
   parameters $S < P < R < T$, and positive extortion availability for slopes $\ell > 1$.

## Main declarations

* `Papers.arxiv_2311_07124.SymmetricTwoPlayerGame`,
  `Papers.arxiv_2311_07124.NetworkedRepeatedGame`,
  `Papers.arxiv_2311_07124.NetworkedRepeatedGame.IsValidNeighborhoodRule`.
* `Papers.arxiv_2311_07124.FopStrategy`, `Papers.arxiv_2311_07124.fopStrategyEquivSym`,
  `Papers.arxiv_2311_07124.card_fopStrategy_eq_choose`,
  `Papers.arxiv_2311_07124.card_fopStrategy_eq_factorial_div`,
  `Papers.arxiv_2311_07124.card_fopStrategy_lt_pow`,
  `Papers.arxiv_2311_07124.neighborHistogram`,
  `Papers.arxiv_2311_07124.fopSelfPayoff`, `Papers.arxiv_2311_07124.fopOppPayoff`,
  `Papers.arxiv_2311_07124.sum_neighbor_payoff_eq_fopSelfPayoff`,
  `Papers.arxiv_2311_07124.sum_neighbor_payoff_eq_fopOppPayoff`,
  `Papers.arxiv_2311_07124.fopFiniteGame`.
* `Papers.arxiv_2311_07124.prisonersDilemmaSymGame`,
  `Papers.arxiv_2311_07124.IsPrisonersDilemmaParam`,
  `Papers.arxiv_2311_07124.fopStrategyFin2Equiv`, `Papers.arxiv_2311_07124.pdFopGame`.
* `Papers.arxiv_2311_07124.fig1Graph`, `Papers.arxiv_2311_07124.fig1PlayerA`,
  `Papers.arxiv_2311_07124.fig1PlayerB`, `Papers.arxiv_2311_07124.fig1PlayerC`,
  `Papers.arxiv_2311_07124.errata_sec4_2_minus_xi_sign`,
  `Papers.arxiv_2311_07124.errata_sec4_2_minus_xi_inhabited_witness`,
  `Papers.arxiv_2311_07124.fig1PlayerA_pinning_available`,
  `Papers.arxiv_2311_07124.fig1PlayerA_extortion_available`,
  `Papers.arxiv_2311_07124.fig1PlayerB_pinning_available`,
  `Papers.arxiv_2311_07124.fig1PlayerB_extortion_available`,
  `Papers.arxiv_2311_07124.fig1PlayerC_pinning_available`,
  `Papers.arxiv_2311_07124.fig1PlayerC_extortion_available`.
* `Papers.arxiv_2311_07124.cycleRingNRG`,
  `Papers.arxiv_2311_07124.cycle_slope_half_algebraic_relation`,
  `Papers.arxiv_2311_07124.not_isPermissibleZDDesign_cycle_slope_half`,
  `Papers.arxiv_2311_07124.cycleGraph_extortion_available`.

## Source correspondence

Source file: `main.tex` (`arXiv:2311.07124v1`), Subsections 4.1–4.2:
* Definition `\label{d5.1.1}` and Remark `\label{r5.1.2}`: `SymmetricTwoPlayerGame`,
  `SymmetricTwoPlayerGame.toFiniteGame`, `NetworkedRepeatedGame`,
  `NetworkedRepeatedGame.IsValidNeighborhoodRule`.
* Equations `\label{5.1.1}`–`\label{5.1.3}` and Remark `\label{r5.2.1}`(ii)–(iii):
  `card_neighborProfile_eq_pow_degree`, `FopStrategy`, `fopStrategyEquivSym`,
  `card_fopStrategy_eq_choose`, `card_fopStrategy_eq_factorial_div`, `card_fopStrategy_le_pow`,
  `card_fopStrategy_lt_pow`, `neighborHistogram`, `fopSelfPayoff`, `fopOppPayoff`,
  `sum_neighbor_payoff_eq_fopSelfPayoff`, `sum_neighbor_payoff_eq_fopOppPayoff`,
  `fopFiniteGameOfEquiv`, `fopFiniteGame`.
* Table `\label{Tab.5.2.1}` and Figure `\label{Fig.5.2.1}` (`main.tex` lines 1000–1134):
  `prisonersDilemmaSymGame`, `IsPrisonersDilemmaParam`, `fopStrategyFin2Equiv`, `pdFopGame`,
  `fig1Graph`, `fig1Graph_degrees`, `fig1PlayerA_vectors`, `fig1PlayerB_vectors`,
  `fig1PlayerC_vectors`, `fig1PlayerA_pinning_available`, `fig1PlayerA_extortion_available`,
  `fig1PlayerB_pinning_available`, `fig1PlayerB_extortion_available`,
  `fig1PlayerC_pinning_available`, `fig1PlayerC_extortion_available`.
* Figure `\label{Fig.5.2.2}` and Remark `\label{r5.2.1}`(i), (iv) (`main.tex` lines 1138–1181):
  `cycleRingNRG`, `cycleGraph_fop_reduction`, `cycle_slope_half_algebraic_relation`,
  `not_isPermissibleZDDesign_cycle_slope_half`, `cycleGraph_extortion_available`.

## Formalization Notes

* Subsection 4.2, unnumbered displayed equations on `main.tex` lines 1075, 1083, and 1163
  (`arXiv:2311.07124v1`, pp. 13–14): write $-\xi_{1,1}$ instead of $+\xi_{1,1}$ when specializing
  Proposition `\label{a3.2}` (`p_{i,j} = \mu_{i,j} \ell_{i,j}(V^c) + \xi_{i,j}`). Under any
  primitive PEE transition matrix $L$ with $\mu \ne 0$, setting $p_{1,1} = \mu \ell(V^c) -
  \xi_{1,1}$ yields $\mu \ell(E c_i, E c_{-i}, 1) = 2 (\xi_{1,1} \cdot x^*) > 0$ rather than $0$
  (`errata_sec4_2_minus_xi_sign`, `errata_sec4_2_minus_xi_inhabited_witness`).
-/

@[expose] public section

open Filter
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2311_07124

/-! ### 1. Symmetric fundamental games and networked repeated games -/

/-- A symmetric two-player finite game $G \in \mathcal{G}_{[2; k, k]}$ with common action space
$S_0 = \mathrm{Fin}\,k$ and payoff functions satisfying $c_1(x, y) = c_2(y, x)$. -/
@[ext]
structure SymmetricTwoPlayerGame (k : ℕ) where
  /-- Payoff function $c_1(x, y)$ of player $1$. -/
  payoff1 : Fin k → Fin k → ℝ
  /-- Payoff function $c_2(x, y)$ of player $2$. -/
  payoff2 : Fin k → Fin k → ℝ
  /-- Symmetry identity $c_1(x, y) = c_2(y, x)$ for all $x, y \in \mathrm{Fin}\,k$. -/
  symm : ∀ x y : Fin k, payoff1 x y = payoff2 y x
/-- Reversed symmetry identity $c_2(x, y) = c_1(y, x)$ in a `SymmetricTwoPlayerGame`. -/
theorem SymmetricTwoPlayerGame.payoff2_eq_payoff1_swap {k : ℕ} (G : SymmetricTwoPlayerGame k)
    (x y : Fin k) : G.payoff2 x y = G.payoff1 y x := (G.symm y x).symm

/-- Canonical constructor building a `SymmetricTwoPlayerGame` from player $1$'s payoff matrix $c_1$
by setting $c_2(x, y) = c_1(y, x)$. -/
def SymmetricTwoPlayerGame.ofPayoff1 {k : ℕ} (c : Fin k → Fin k → ℝ) :
    SymmetricTwoPlayerGame k := ⟨c, fun x y ↦ c y x, fun _ _ ↦ rfl⟩
/-- Player $1$'s payoff in `SymmetricTwoPlayerGame.ofPayoff1 c` is $c(x, y)$. -/
@[simp, grind =] theorem SymmetricTwoPlayerGame.ofPayoff1_payoff1 {k : ℕ} (c : Fin k → Fin k → ℝ)
    (x y : Fin k) : (SymmetricTwoPlayerGame.ofPayoff1 c).payoff1 x y = c x y := rfl
/-- Player $2$'s payoff in `SymmetricTwoPlayerGame.ofPayoff1 c` is $c(y, x)$. -/
@[simp, grind =] theorem SymmetricTwoPlayerGame.ofPayoff1_payoff2 {k : ℕ} (c : Fin k → Fin k → ℝ)
    (x y : Fin k) : (SymmetricTwoPlayerGame.ofPayoff1 c).payoff2 x y = c y x := rfl

/-- Embedding of a `SymmetricTwoPlayerGame k` into `FiniteGame 2 ![k, k]`. -/
def SymmetricTwoPlayerGame.toFiniteGame {k : ℕ} (G : SymmetricTwoPlayerGame k) :
    FiniteGame 2 ![k, k] where
  payoff p s := match p with | 0 => G.payoff1 (s 0) (s 1) | 1 => G.payoff2 (s 0) (s 1)
/-- Definitional expansion of `SymmetricTwoPlayerGame.toFiniteGame`. -/
theorem SymmetricTwoPlayerGame.toFiniteGame_def {k : ℕ} (G : SymmetricTwoPlayerGame k) :
    G.toFiniteGame = { payoff := fun p s ↦ match p with
      | 0 => G.payoff1 (s 0) (s 1) | 1 => G.payoff2 (s 0) (s 1) } := rfl
/-- Player $0$'s payoff in `G.toFiniteGame` equals `G.payoff1 (s 0) (s 1)`. -/
@[simp, grind =] theorem SymmetricTwoPlayerGame.toFiniteGame_payoff_zero {k : ℕ}
    (G : SymmetricTwoPlayerGame k) (s : (m : Fin 2) → Fin (![k, k] m)) :
    G.toFiniteGame.payoff 0 s = G.payoff1 (s 0) (s 1) := rfl
/-- Player $1$'s payoff in `G.toFiniteGame` equals `G.payoff2 (s 0) (s 1)`. -/
@[simp, grind =] theorem SymmetricTwoPlayerGame.toFiniteGame_payoff_one {k : ℕ}
    (G : SymmetricTwoPlayerGame k) (s : (m : Fin 2) → Fin (![k, k] m)) :
    G.toFiniteGame.payoff 1 s = G.payoff2 (s 0) (s 1) := rfl

/-- A networked repeated game $G^{nr} = ((N, E), G, \Pi)$ over player type $V$ with network graph
`graph : SimpleGraph V`, symmetric fundamental game `baseGame : SymmetricTwoPlayerGame k`, and
local memory-one neighborhood strategy updating rule `updateRule`. -/
structure NetworkedRepeatedGame (V : Type*) (k : ℕ) where
  /-- Undirected network graph $(N, E)$ on the set of players $V$. -/
  graph : SimpleGraph V
  /-- Symmetric two-player fundamental network game $G \in \mathcal{G}_{[2; k, k]}$. -/
  baseGame : SymmetricTwoPlayerGame k
  /-- Local memory-one strategy updating rule $\Pi$ giving each player $i$'s next-step action
  probabilities from her own action and her immediate neighbors' actions. -/
  updateRule : (i : V) → (Fin k × (graph.neighborSet i → Fin k)) → Fin k → ℝ

/-- Stochastic validity predicate for a networked repeated game: for every player $i$ and local
neighborhood state, `nrg.updateRule i state` is a probability distribution on `Fin k`. -/
def NetworkedRepeatedGame.IsValidNeighborhoodRule {V : Type*} {k : ℕ}
    (nrg : NetworkedRepeatedGame V k) : Prop :=
  ∀ (i : V) (state : Fin k × (nrg.graph.neighborSet i → Fin k)),
    ProbabilityTheory.IsProbDist (nrg.updateRule i state)
/-- Definitional expansion of `NetworkedRepeatedGame.IsValidNeighborhoodRule`. -/
theorem NetworkedRepeatedGame.isValidNeighborhoodRule_def {V : Type*} {k : ℕ}
    (nrg : NetworkedRepeatedGame V k) : nrg.IsValidNeighborhoodRule =
      ∀ (i : V) (state : Fin k × (nrg.graph.neighborSet i → Fin k)),
        ProbabilityTheory.IsProbDist (nrg.updateRule i state) := rfl
/-- Pointwise characterization of `NetworkedRepeatedGame.IsValidNeighborhoodRule`. -/
@[grind =] theorem NetworkedRepeatedGame.isValidNeighborhoodRule_iff {V : Type*} {k : ℕ}
    {nrg : NetworkedRepeatedGame V k} : nrg.IsValidNeighborhoodRule ↔
      ∀ (i : V) (state : Fin k × (nrg.graph.neighborSet i → Fin k)),
        ProbabilityTheory.IsProbDist (nrg.updateRule i state) := Iff.rfl

/-- Total single-stage payoff $\sum_{v \in N(i)} c_1(x_i, x_v)$ earned by player $i$ against her
immediate neighbors at global action profile $x : V \to \mathrm{Fin}\,k$. -/
def NetworkedRepeatedGame.playerNetworkPayoff {V : Type*} {k : ℕ}
    (nrg : NetworkedRepeatedGame V k) (i : V) [Fintype (nrg.graph.neighborSet i)]
    (x : V → Fin k) : ℝ :=
  ∑ v : nrg.graph.neighborSet i, nrg.baseGame.payoff1 (x i) (x v.val)
/-- Definitional expansion of `NetworkedRepeatedGame.playerNetworkPayoff`. -/
theorem NetworkedRepeatedGame.playerNetworkPayoff_def {V : Type*} {k : ℕ}
    (nrg : NetworkedRepeatedGame V k) (i : V) [Fintype (nrg.graph.neighborSet i)] (x : V → Fin k) :
    nrg.playerNetworkPayoff i x =
      ∑ v : nrg.graph.neighborSet i, nrg.baseGame.payoff1 (x i) (x v.val) := rfl

/-- Total single-stage payoff $\sum_{v \in N(i)} c_1(x_v, x_i)$ earned by player $i$'s immediate
neighbors from their interactions with player $i$ at global profile $x : V \to \mathrm{Fin}\,k$. -/
def NetworkedRepeatedGame.neighborsPayoffFromPlayer {V : Type*} {k : ℕ}
    (nrg : NetworkedRepeatedGame V k) (i : V) [Fintype (nrg.graph.neighborSet i)]
    (x : V → Fin k) : ℝ :=
  ∑ v : nrg.graph.neighborSet i, nrg.baseGame.payoff1 (x v.val) (x i)
/-- Definitional expansion of `NetworkedRepeatedGame.neighborsPayoffFromPlayer`. -/
theorem NetworkedRepeatedGame.neighborsPayoffFromPlayer_def {V : Type*} {k : ℕ}
    (nrg : NetworkedRepeatedGame V k) (i : V) [Fintype (nrg.graph.neighborSet i)] (x : V → Fin k) :
    nrg.neighborsPayoffFromPlayer i x =
      ∑ v : nrg.graph.neighborSet i, nrg.baseGame.payoff1 (x v.val) (x i) := rfl

/-! ### 2. Fictitious opponent player (FOP) strategy space and stars-and-bars reduction -/

/-- Ordered neighborhood action assignments `G.neighborSet i → Fin k` around a player $i$ of finite
degree have cardinality $k^{\deg(i)}$. -/
theorem card_neighborProfile_eq_pow_degree {V : Type*} [DecidableEq V] (G : SimpleGraph V) (i : V)
    [Fintype (G.neighborSet i)] (k : ℕ) :
    Fintype.card (G.neighborSet i → Fin k) = k ^ G.degree i := by
  rw [Fintype.card_fun, Fintype.card_fin, G.card_neighborSet_eq_degree]

/-- Unordered fictitious opponent player (FOP) strategy space
$S_{-i} = \{(d_1, \dots, d_k) \in \mathbb{N}^k \mid \sum_{j=1}^k d_j = d\}$ recording the action
counts among player $i$'s $d$ neighbors. -/
def FopStrategy (k d : ℕ) : Type :=
  { count : Fin k → ℕ // count ∈ Finset.Nat.antidiagonalTuple k d }
/-- Canonical `Fintype` instance on `FopStrategy k d`. -/
instance instFintypeFopStrategy (k d : ℕ) : Fintype (FopStrategy k d) :=
  Finset.fintypeCoeSort (Finset.Nat.antidiagonalTuple k d)
/-- Canonical `DecidableEq` instance on `FopStrategy k d`. -/
instance instDecidableEqFopStrategy (k d : ℕ) : DecidableEq (FopStrategy k d) :=
  inferInstanceAs (DecidableEq { count : Fin k → ℕ // count ∈ Finset.Nat.antidiagonalTuple k d })

/-- Action-count tuple $(d_1, \dots, d_k) : \mathrm{Fin}\,k \to \mathbb{N}$ of an FOP strategy. -/
def FopStrategy.count {k d : ℕ} (s : FopStrategy k d) : Fin k → ℕ := s.val
/-- Definitional expansion of `FopStrategy.count`. -/
theorem FopStrategy.count_def {k d : ℕ} (s : FopStrategy k d) : s.count = s.val := rfl
/-- Two FOP strategies coincide iff they assign the same neighbor count to every action. -/
@[ext] theorem FopStrategy.ext {k d : ℕ} {s₁ s₂ : FopStrategy k d}
    (h : ∀ j : Fin k, s₁.count j = s₂.count j) : s₁ = s₂ := Subtype.ext (funext h)
/-- Constructor building `FopStrategy k d` from `count : Fin k → ℕ` and $\sum_j \mathrm{count}(j) =
d$. -/
def FopStrategy.mkOfSum {k d : ℕ} (count : Fin k → ℕ) (h : ∑ j : Fin k, count j = d) :
    FopStrategy k d := ⟨count, Finset.Nat.mem_antidiagonalTuple.mpr h⟩
/-- Evaluating `.count` on `FopStrategy.mkOfSum count h` returns `count`. -/
@[simp, grind =] theorem FopStrategy.mkOfSum_count {k d : ℕ} (count : Fin k → ℕ)
    (h : ∑ j : Fin k, count j = d) (j : Fin k) : (FopStrategy.mkOfSum count h).count j = count j :=
  rfl
/-- The action counts of any `s : FopStrategy k d` sum to $d$. -/
@[simp, grind =] theorem FopStrategy.sum_count {k d : ℕ} (s : FopStrategy k d) :
    ∑ j : Fin k, s.count j = d := Finset.Nat.mem_antidiagonalTuple.mp s.property
/-- Every coordinate count `s.count j` of `s : FopStrategy k d` is at most $d$. -/
theorem FopStrategy.count_le {k d : ℕ} (s : FopStrategy k d) (j : Fin k) : s.count j ≤ d :=
  calc s.count j ≤ ∑ m : Fin k, s.count m :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    _ = d := s.sum_count

private lemma multiset_count_sum_replicate {k : ℕ} (f : Fin k → ℕ) (i : Fin k) :
    Multiset.count i (∑ j : Fin k, Multiset.replicate (f j) j) = f i := by
  rw [Multiset.count_sum', Finset.sum_eq_single i]
  · exact Multiset.count_replicate_self i (f i)
  · intro j _ hji; simp [Multiset.count_replicate, hji]
  · simp

/-- Decomposition of a multiset on `Fin k` into a sum of replicated singletons. -/
lemma multiset_eq_sum_replicate_count {k : ℕ} (M : Multiset (Fin k)) :
    M = ∑ j : Fin k, Multiset.replicate (Multiset.count j M) j := by
  ext i; exact (multiset_count_sum_replicate (fun j ↦ Multiset.count j M) i).symm

/-- The sum of multiplicities over `Fin k` equals the cardinality of the multiset. -/
lemma sum_multiset_count_eq_card {k : ℕ} (M : Multiset (Fin k)) :
    (∑ j : Fin k, Multiset.count j M) = M.card := by
  conv_rhs => rw [multiset_eq_sum_replicate_count M]
  rw [Multiset.card_sum]; simp

/-- Canonical bijection between `FopStrategy k d` (count tuples summing to $d$) and `Sym (Fin k) d`
(size-$d$ multisets of actions in `Fin k`). -/
def fopStrategyEquivSym (k d : ℕ) : FopStrategy k d ≃ Sym (Fin k) d where
  toFun s := ⟨∑ j : Fin k, Multiset.replicate (s.count j) j, by
    rw [Multiset.card_sum]; simp [s.sum_count]⟩
  invFun m := FopStrategy.mkOfSum (fun j ↦ Multiset.count j (m : Multiset (Fin k)))
    ((sum_multiset_count_eq_card (m : Multiset (Fin k))).trans m.prop)
  left_inv s := by ext i; exact multiset_count_sum_replicate s.count i
  right_inv m := Subtype.ext (multiset_eq_sum_replicate_count (m : Multiset (Fin k))).symm
/-- Underlying multiset of `fopStrategyEquivSym k d s`. -/
@[simp, grind =] theorem fopStrategyEquivSym_apply_coe {k d : ℕ} (s : FopStrategy k d) :
    ((fopStrategyEquivSym k d s : Sym (Fin k) d) : Multiset (Fin k)) =
      ∑ j : Fin k, Multiset.replicate (s.count j) j := rfl
/-- Action count of `(fopStrategyEquivSym k d).symm m` at action `j`. -/
@[simp, grind =] theorem fopStrategyEquivSym_symm_count {k d : ℕ} (m : Sym (Fin k) d) (j : Fin k) :
    ((fopStrategyEquivSym k d).symm m).count j = Multiset.count j (m : Multiset (Fin k)) := rfl

/-- Stars-and-bars cardinality formula: $|S_{-i}| = \binom{k + d - 1}{d}$ for all $k, d \in
\mathbb{N}$. -/
theorem card_fopStrategy_eq_choose (k d : ℕ) :
    Fintype.card (FopStrategy k d) = (k + d - 1).choose d := by
  rw [Fintype.card_congr (fopStrategyEquivSym k d), Sym.card_sym_eq_choose, Fintype.card_fin]

/-- Factorial stars-and-bars formula: for $k \ge 1$,
$|S_{-i}| = \frac{(k + d - 1)!}{(k - 1)!\, d!}$. -/
theorem card_fopStrategy_eq_factorial_div {k : ℕ} (hk : 0 < k) (d : ℕ) :
    Fintype.card (FopStrategy k d) =
      (k + d - 1).factorial / ((k - 1).factorial * d.factorial) := by
  rw [card_fopStrategy_eq_choose, Nat.choose_eq_factorial_div_factorial (by omega),
    show k + d - 1 - d = k - 1 by omega, mul_comm]

private lemma choose_stars_bars_le_pow : ∀ k d : ℕ, (k + d - 1).choose d ≤ k ^ d
  | k, 0 => by simp
  | 0, d + 1 => by simp
  | 1, d + 1 => by simp
  | k + 2, d + 1 => by
    have hstep : (k + 2 + (d + 1) - 1).choose (d + 1) =
        (k + 2 + d - 1).choose d + (k + 1 + (d + 1) - 1).choose (d + 1) := by
      rw [show k + 2 + (d + 1) - 1 = (k + 1 + d) + 1 by omega,
        show k + 2 + d - 1 = k + 1 + d by omega,
        show k + 1 + (d + 1) - 1 = k + 1 + d by omega]
      exact Nat.choose_succ_succ (k + 1 + d) d
    rw [hstep, pow_succ']
    calc (k + 2 + d - 1).choose d + (k + 1 + (d + 1) - 1).choose (d + 1)
        ≤ (k + 2) ^ d + (k + 1) ^ (d + 1) :=
          Nat.add_le_add (choose_stars_bars_le_pow (k + 2) d)
            (choose_stars_bars_le_pow (k + 1) (d + 1))
      _ = (k + 2) ^ d + (k + 1) * (k + 1) ^ d := by rw [pow_succ']
      _ ≤ (k + 2) ^ d + (k + 1) * (k + 2) ^ d :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)) _
      _ = (k + 2) * (k + 2) ^ d := by ring

/-- Complexity comparison: $|S_{-i}| \le k^d$ for all $k, d \in \mathbb{N}$. -/
theorem card_fopStrategy_le_pow (k d : ℕ) : Fintype.card (FopStrategy k d) ≤ k ^ d := by
  rw [card_fopStrategy_eq_choose]; exact choose_stars_bars_le_pow k d

/-- Strict complexity reduction: whenever $k \ge 2$ and $d \ge 2$, $|S_{-i}| < k^d$. -/
theorem card_fopStrategy_lt_pow {k d : ℕ} (hk : 2 ≤ k) (hd : 2 ≤ d) :
    Fintype.card (FopStrategy k d) < k ^ d := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  rw [card_fopStrategy_eq_choose]
  have hstep : (k' + 2 + (d' + 2) - 1).choose (d' + 2) =
      (k' + 2 + (d' + 1) - 1).choose (d' + 1) + (k' + 1 + (d' + 2) - 1).choose (d' + 2) := by
    rw [show k' + 2 + (d' + 2) - 1 = (k' + 2 + d') + 1 by omega,
      show k' + 2 + (d' + 1) - 1 = k' + 2 + d' by omega,
      show k' + 1 + (d' + 2) - 1 = k' + 2 + d' by omega]
    exact Nat.choose_succ_succ (k' + 2 + d') (d' + 1)
  have hpow_lt : (k' + 1) ^ (d' + 1) < (k' + 2) ^ (d' + 1) :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  rw [hstep, pow_succ' (k' + 2) (d' + 1)]
  calc (k' + 2 + (d' + 1) - 1).choose (d' + 1) + (k' + 1 + (d' + 2) - 1).choose (d' + 2)
      ≤ (k' + 2) ^ (d' + 1) + (k' + 1) ^ (d' + 2) :=
        Nat.add_le_add (choose_stars_bars_le_pow (k' + 2) (d' + 1))
          (choose_stars_bars_le_pow (k' + 1) (d' + 2))
    _ = (k' + 2) ^ (d' + 1) + (k' + 1) * (k' + 1) ^ (d' + 1) := by rw [pow_succ' (k' + 1) (d' + 1)]
    _ < (k' + 2) ^ (d' + 1) + (k' + 1) * (k' + 2) ^ (d' + 1) :=
        Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hpow_lt (by omega)) _
    _ = (k' + 2) * (k' + 2) ^ (d' + 1) := by ring

/-- Action-count histogram mapping an ordered neighborhood profile
$\sigma : G.\mathrm{neighborSet}\,i \to \mathrm{Fin}\,k$ to its unordered FOP strategy in
`FopStrategy k (G.degree i)`. -/
def neighborHistogram {V : Type*} (G : SimpleGraph V) (i : V) [Fintype (G.neighborSet i)]
    {k : ℕ} (σ : G.neighborSet i → Fin k) : FopStrategy k (G.degree i) :=
  FopStrategy.mkOfSum (fun j ↦ (Finset.univ.filter fun v : G.neighborSet i ↦ σ v = j).card) <| by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (G.neighborSet i))) (t := (Finset.univ : Finset (Fin k)))
      (f := σ) (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ, G.card_neighborSet_eq_degree] at hcard; exact hcard.symm
/-- Coordinate count of `neighborHistogram G i σ` at action `j`. -/
@[simp, grind =] theorem neighborHistogram_count {V : Type*} (G : SimpleGraph V) (i : V)
    [Fintype (G.neighborSet i)] {k : ℕ} (σ : G.neighborSet i → Fin k) (j : Fin k) :
    (neighborHistogram G i σ).count j =
      (Finset.univ.filter fun v : G.neighborSet i ↦ σ v = j).card := rfl

/-- Aggregate payoff $c_i(x_i, s_*) = \sum_{j=1}^k d_j c_1(x_i, s_j)$ of player $i$ against FOP
strategy $s_* \in S_{-i}$. -/
def fopSelfPayoff {k d : ℕ} (base : SymmetricTwoPlayerGame k) (x_i : Fin k)
    (s : FopStrategy k d) : ℝ := ∑ j : Fin k, (s.count j : ℝ) * base.payoff1 x_i j
/-- Definitional expansion of `fopSelfPayoff`. -/
theorem fopSelfPayoff_def {k d : ℕ} (base : SymmetricTwoPlayerGame k) (x_i : Fin k)
    (s : FopStrategy k d) :
    fopSelfPayoff base x_i s = ∑ j : Fin k, (s.count j : ℝ) * base.payoff1 x_i j := rfl

/-- Aggregate payoff $c_{-i}(x_i, s_*) = \sum_{j=1}^k d_j c_2(x_i, s_j)$ earned by the fictitious
opponent player $p_{-i}$ from player $i$. -/
def fopOppPayoff {k d : ℕ} (base : SymmetricTwoPlayerGame k) (x_i : Fin k)
    (s : FopStrategy k d) : ℝ := ∑ j : Fin k, (s.count j : ℝ) * base.payoff2 x_i j
/-- Definitional expansion of `fopOppPayoff`. -/
theorem fopOppPayoff_def {k d : ℕ} (base : SymmetricTwoPlayerGame k) (x_i : Fin k)
    (s : FopStrategy k d) :
    fopOppPayoff base x_i s = ∑ j : Fin k, (s.count j : ℝ) * base.payoff2 x_i j := rfl
/-- By symmetry of the fundamental game, `fopOppPayoff` equals $\sum_{j=1}^k d_j c_1(s_j, x_i)$. -/
theorem fopOppPayoff_eq_sum_payoff1_swap {k d : ℕ} (base : SymmetricTwoPlayerGame k) (x_i : Fin k)
    (s : FopStrategy k d) :
    fopOppPayoff base x_i s = ∑ j : Fin k, (s.count j : ℝ) * base.payoff1 j x_i :=
  Finset.sum_congr rfl fun j _ ↦ by rw [base.payoff2_eq_payoff1_swap]

/-- Exact network-to-FOP self-payoff bridge: over any (possibly infinite) network graph $G$, player
$i$'s sum of pairwise payoffs against her neighbors equals `fopSelfPayoff` at
`neighborHistogram G i σ`. -/
theorem sum_neighbor_payoff_eq_fopSelfPayoff {V : Type*} (G : SimpleGraph V) (i : V)
    [Fintype (G.neighborSet i)] {k : ℕ} (base : SymmetricTwoPlayerGame k) (x_i : Fin k)
    (σ : G.neighborSet i → Fin k) :
    (∑ v : G.neighborSet i, base.payoff1 x_i (σ v)) =
      fopSelfPayoff base x_i (neighborHistogram G i σ) := by
  rw [fopSelfPayoff_def, ← Finset.sum_fiberwise_of_maps_to (g := σ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc (∑ v ∈ Finset.univ.filter (fun v : G.neighborSet i ↦ σ v = j), base.payoff1 x_i (σ v))
      = ∑ _v ∈ Finset.univ.filter (fun v : G.neighborSet i ↦ σ v = j), base.payoff1 x_i j :=
        Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
    _ = ((neighborHistogram G i σ).count j : ℝ) * base.payoff1 x_i j := by simp [nsmul_eq_mul]

/-- Exact network-to-FOP opponent-payoff bridge: over any (possibly infinite) network graph $G$,
the sum of payoffs earned by player $i$'s neighbors from player $i$ equals `fopOppPayoff` at
`neighborHistogram G i σ`. -/
theorem sum_neighbor_payoff_eq_fopOppPayoff {V : Type*} (G : SimpleGraph V) (i : V)
    [Fintype (G.neighborSet i)] {k : ℕ} (base : SymmetricTwoPlayerGame k) (x_i : Fin k)
    (σ : G.neighborSet i → Fin k) :
    (∑ v : G.neighborSet i, base.payoff1 (σ v) x_i) =
      fopOppPayoff base x_i (neighborHistogram G i σ) := by
  rw [fopOppPayoff_eq_sum_payoff1_swap,
    ← Finset.sum_fiberwise_of_maps_to (g := σ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc (∑ v ∈ Finset.univ.filter (fun v : G.neighborSet i ↦ σ v = j), base.payoff1 (σ v) x_i)
      = ∑ _v ∈ Finset.univ.filter (fun v : G.neighborSet i ↦ σ v = j), base.payoff1 j x_i :=
        Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
    _ = ((neighborHistogram G i σ).count j : ℝ) * base.payoff1 j x_i := by simp [nsmul_eq_mul]

/-- Global-profile specialization of `sum_neighbor_payoff_eq_fopSelfPayoff`. -/
theorem NetworkedRepeatedGame.playerNetworkPayoff_eq_fopSelfPayoff {V : Type*} {k : ℕ}
    (nrg : NetworkedRepeatedGame V k) (i : V) [Fintype (nrg.graph.neighborSet i)]
    (x : V → Fin k) : nrg.playerNetworkPayoff i x =
      fopSelfPayoff nrg.baseGame (x i) (neighborHistogram nrg.graph i fun v ↦ x v.val) :=
  sum_neighbor_payoff_eq_fopSelfPayoff nrg.graph i nrg.baseGame (x i) fun v ↦ x v.val

/-- Global-profile specialization of `sum_neighbor_payoff_eq_fopOppPayoff`. -/
theorem NetworkedRepeatedGame.neighborsPayoffFromPlayer_eq_fopOppPayoff {V : Type*} {k : ℕ}
    (nrg : NetworkedRepeatedGame V k) (i : V) [Fintype (nrg.graph.neighborSet i)]
    (x : V → Fin k) : nrg.neighborsPayoffFromPlayer i x =
      fopOppPayoff nrg.baseGame (x i) (neighborHistogram nrg.graph i fun v ↦ x v.val) :=
  sum_neighbor_payoff_eq_fopOppPayoff nrg.graph i nrg.baseGame (x i) fun v ↦ x v.val

/-- Canonical two-player `FiniteGame 2 ![k, m]` between player $i$ (player $0$) and her degree-$d$
FOP $p_{-i}$ (player $1$) indexed along `e : FopStrategy k d ≃ Fin m`. -/
def fopFiniteGameOfEquiv {k d m : ℕ} (base : SymmetricTwoPlayerGame k)
    (e : FopStrategy k d ≃ Fin m) : FiniteGame 2 ![k, m] where
  payoff p s := match p with
    | 0 => fopSelfPayoff base (s 0) (e.symm (s 1))
    | 1 => fopOppPayoff base (s 0) (e.symm (s 1))
/-- Definitional expansion of `fopFiniteGameOfEquiv`. -/
theorem fopFiniteGameOfEquiv_def {k d m : ℕ} (base : SymmetricTwoPlayerGame k)
    (e : FopStrategy k d ≃ Fin m) : fopFiniteGameOfEquiv base e =
      { payoff := fun p s ↦ match p with
          | 0 => fopSelfPayoff base (s 0) (e.symm (s 1))
          | 1 => fopOppPayoff base (s 0) (e.symm (s 1)) } := rfl
/-- Player $0$'s payoff in `fopFiniteGameOfEquiv` equals `fopSelfPayoff`. -/
@[simp, grind =] theorem fopFiniteGameOfEquiv_payoff_zero {k d m : ℕ}
    (base : SymmetricTwoPlayerGame k) (e : FopStrategy k d ≃ Fin m)
    (s : (p : Fin 2) → Fin (![k, m] p)) :
    (fopFiniteGameOfEquiv base e).payoff 0 s = fopSelfPayoff base (s 0) (e.symm (s 1)) := rfl
/-- Player $1$'s payoff in `fopFiniteGameOfEquiv` equals `fopOppPayoff`. -/
@[simp, grind =] theorem fopFiniteGameOfEquiv_payoff_one {k d m : ℕ}
    (base : SymmetricTwoPlayerGame k) (e : FopStrategy k d ≃ Fin m)
    (s : (p : Fin 2) → Fin (![k, m] p)) :
    (fopFiniteGameOfEquiv base e).payoff 1 s = fopOppPayoff base (s 0) (e.symm (s 1)) := rfl

/-- Two-player `FiniteGame 2 ![k, Fintype.card (FopStrategy k d)]` between player $i$ and her
degree-$d$ FOP $p_{-i}$ via `Fintype.equivFin`. -/
noncomputable def fopFiniteGame {k : ℕ} (base : SymmetricTwoPlayerGame k) (d : ℕ) :
    FiniteGame 2 ![k, Fintype.card (FopStrategy k d)] :=
  fopFiniteGameOfEquiv base (Fintype.equivFin (FopStrategy k d))
/-- Definitional expansion of `fopFiniteGame`. -/
theorem fopFiniteGame_def {k : ℕ} (base : SymmetricTwoPlayerGame k) (d : ℕ) :
    fopFiniteGame base d = fopFiniteGameOfEquiv base (Fintype.equivFin (FopStrategy k d)) := rfl

/-! ### 3. Networked Prisoner's Dilemma and general degree-$d$ binary FOP games -/

/-- Symmetric Prisoner's Dilemma fundamental game on $\{C, D\} \simeq \mathrm{Fin}\,2$ ($0 = C$,
$1 = D$) with payoff bimatrix $(R, R), (S, T), (T, S), (P, P)$. -/
def prisonersDilemmaSymGame (T R P S : ℝ) : SymmetricTwoPlayerGame 2 :=
  SymmetricTwoPlayerGame.ofPayoff1 fun (x y : Fin 2) ↦
    match x, y with | 0, 0 => R | 0, 1 => S | 1, 0 => T | 1, 1 => P
/-- Definitional expansion of `prisonersDilemmaSymGame`. -/
theorem prisonersDilemmaSymGame_def (T R P S : ℝ) :
    prisonersDilemmaSymGame T R P S = SymmetricTwoPlayerGame.ofPayoff1
      (fun (x y : Fin 2) ↦ match x, y with | 0, 0 => R | 0, 1 => S | 1, 0 => T | 1, 1 => P) := rfl

/-- Strict payoff ordering $S < P < R < T$ characterizing Prisoner's Dilemma parameters. -/
def IsPrisonersDilemmaParam (T R P S : ℝ) : Prop := S < P ∧ P < R ∧ R < T
/-- Definitional expansion of `IsPrisonersDilemmaParam`. -/
theorem isPrisonersDilemmaParam_def (T R P S : ℝ) :
    IsPrisonersDilemmaParam T R P S = (S < P ∧ P < R ∧ R < T) := rfl
/-- Conjunction characterization of `IsPrisonersDilemmaParam`. -/
@[grind =] theorem isPrisonersDilemmaParam_iff {T R P S : ℝ} :
    IsPrisonersDilemmaParam T R P S ↔ S < P ∧ P < R ∧ R < T := Iff.rfl

/-- Canonical equivalence `FopStrategy 2 d ≃ Fin (d + 1)` indexing a binary degree-$d$ FOP strategy
by the number $m \in \{0, \dots, d\}$ of defecting ($1 = D$) neighbors, ordering $S_{-i}$ as
$(C^d, C^{d-1}D, \dots, D^d)$. -/
def fopStrategyFin2Equiv (d : ℕ) : FopStrategy 2 d ≃ Fin (d + 1) where
  toFun s := ⟨s.count 1, Nat.lt_succ_of_le (s.count_le 1)⟩
  invFun m := FopStrategy.mkOfSum ![d - m.val, m.val] (by simp [Fin.sum_univ_two]; omega)
  left_inv s := by
    ext j
    have hsum : s.count 0 + s.count 1 = d := by rw [← Fin.sum_univ_two]; exact s.sum_count
    fin_cases j
    · simp; omega
    · simp
  right_inv m := by ext; simp
/-- Forward evaluation of `fopStrategyFin2Equiv d`. -/
@[simp, grind =] theorem fopStrategyFin2Equiv_apply (d : ℕ) (s : FopStrategy 2 d) :
    (fopStrategyFin2Equiv d s).val = s.count 1 := rfl
/-- Cooperating-neighbor count (`0 = C`) of `(fopStrategyFin2Equiv d).symm m` equals `d - m.val`. -/
@[simp, grind =] theorem fopStrategyFin2Equiv_symm_count_zero (d : ℕ) (m : Fin (d + 1)) :
    ((fopStrategyFin2Equiv d).symm m).count 0 = d - m.val := rfl
/-- Defecting-neighbor count (`1 = D`) of `(fopStrategyFin2Equiv d).symm m` equals `m.val`. -/
@[simp, grind =] theorem fopStrategyFin2Equiv_symm_count_one (d : ℕ) (m : Fin (d + 1)) :
    ((fopStrategyFin2Equiv d).symm m).count 1 = m.val := rfl
/-- For binary actions $k = 2$, the FOP strategy space of degree $d$ has cardinality $d + 1$. -/
theorem card_fopStrategy_two (d : ℕ) : Fintype.card (FopStrategy 2 d) = d + 1 := by
  rw [Fintype.card_congr (fopStrategyFin2Equiv d), Fintype.card_fin]

/-- Action-count tuple `![2, d + 1]` for a binary-action player facing a degree-$d$ FOP. -/
def binaryFopActions (d : ℕ) : Fin 2 → ℕ := ![2, d + 1]
/-- Definitional expansion of `binaryFopActions`. -/
theorem binaryFopActions_def (d : ℕ) : binaryFopActions d = ![2, d + 1] := rfl
/-- Every mode of `binaryFopActions d` has nonzero action count. -/
instance instNeZeroBinaryFopActions (d : ℕ) (i : Fin 2) : NeZero (binaryFopActions d i) := by
  fin_cases i <;> exact ⟨by simp [binaryFopActions_def]⟩
/-- Player $0$ in `binaryFopActions d` has $2 - 1 = 1 > 0$ independent ZD design row. -/
instance instNeZeroBinaryFopActionsSubOne (d : ℕ) : NeZero (binaryFopActions d 0 - 1) :=
  ⟨by simp [binaryFopActions_def]⟩

/-- Profile count $\kappa = 2(d + 1)$ of `binaryFopActions d`. -/
theorem prod_binaryFopActions (d : ℕ) :
    (∏ m : Fin 2, binaryFopActions d m) = 2 * (d + 1) := by
  simp [binaryFopActions_def, Fin.prod_univ_two]
/-- Reindexing equivalence identifying the profile space of `binaryFopActions d` with
`Fin (2 * (d + 1))`. -/
def binaryFopProfileEquiv (d : ℕ) :
    Fin (∏ m : Fin 2, binaryFopActions d m) ≃ Fin (2 * (d + 1)) :=
  finCongr (prod_binaryFopActions d)

/-- Encoded profile index of player action `a : Fin (binaryFopActions d 0)` and defecting-neighbor
count `m : Fin (d + 1)` in `binaryFopActions d`. -/
def binaryFopEncode (d : ℕ) (a : Fin (binaryFopActions d 0)) (m : Fin (d + 1)) :
    Fin (∏ i : Fin 2, binaryFopActions d i) :=
  Matrix.lexMultiIndexEquiv (binaryFopActions d) (Fin.cons a (Fin.cons m finZeroElim))
/-- Numeric value `(d + 1) * a.val + m.val` of `binaryFopEncode d a m`. -/
theorem binaryFopEncode_val (d : ℕ) (a : Fin (binaryFopActions d 0)) (m : Fin (d + 1)) :
    (binaryFopEncode d a m).val = a.val * (d + 1) + m.val := by
  have hv := congrArg Fin.val (Matrix.lexMultiIndexEquiv_fin_two (binaryFopActions d)
    (Fin.cons a (Fin.cons m finZeroElim)))
  simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, Fin.cons_one,
    Fin.cons_zero, show binaryFopActions d 1 = d + 1 from rfl] at hv
  change (Matrix.lexMultiIndexEquiv (binaryFopActions d)
    (Fin.cons a (Fin.cons m finZeroElim))).val = a.val * (d + 1) + m.val
  rw [hv, Nat.mul_comm (d + 1) a.val, Nat.add_comm]; rfl

private lemma binaryFopDecode_zero_iff (d : ℕ) (r : Fin (∏ i : Fin 2, binaryFopActions d i)) :
    (Matrix.lexMultiIndexEquiv (binaryFopActions d)).symm r 0 = 0 ↔ r.val < d + 1 := by
  obtain ⟨s, rfl⟩ := (Matrix.lexMultiIndexEquiv (binaryFopActions d)).surjective r
  rw [Equiv.symm_apply_apply]
  have hs : s = Fin.cons (s 0) (Fin.cons (s 1) finZeroElim) := by ext i; fin_cases i <;> rfl
  have hv : (Matrix.lexMultiIndexEquiv (binaryFopActions d) s).val =
      (s 0).val * (d + 1) + (s 1).val := by
    conv_lhs => rw [hs]
    exact binaryFopEncode_val d (s 0) (s 1)
  have h0 : (s 0).val < 2 := by simpa [binaryFopActions_def] using (s 0).isLt
  have h1 : (s 1).val < d + 1 := by simpa [binaryFopActions_def] using (s 1).isLt
  rw [Fin.ext_iff, Fin.val_zero, hv]
  constructor
  · intro h; rw [h, zero_mul, zero_add]; exact h1
  · intro hlt
    by_contra hne
    have hge1 : 1 ≤ (s 0).val := Nat.one_le_iff_ne_zero.mpr hne
    have hmul : d + 1 ≤ (s 0).val * (d + 1) := by nlinarith
    omega

/-- Action slice $\Phi_{1,1}$ of `binaryFopActions d` consists of `{r | r < d + 1}`. -/
theorem mem_actionSlice_binaryFopActions_zero_zero (d : ℕ)
    (r : Fin (∏ i : Fin 2, binaryFopActions d i)) :
    r ∈ actionSlice (binaryFopActions d) 0 0 ↔ r.val < d + 1 := by
  rw [mem_actionSlice, binaryFopDecode_zero_iff]

/-- Strategy extraction vector $\xi_{1,1}$ of `binaryFopActions d` equals $1$ on the first $d + 1$
profiles and $0$ on the remaining $d + 1$ profiles. -/
theorem strategyExtractVec_binaryFopActions_zero_zero (d : ℕ)
    (r : Fin (∏ i : Fin 2, binaryFopActions d i)) :
    strategyExtractVec (binaryFopActions d) 0 0 r = if r.val < d + 1 then 1 else 0 := by
  rw [strategyExtractVec_apply]; simp only [binaryFopDecode_zero_iff]

/-- Two-player degree-$d$ Prisoner's Dilemma FOP game `FiniteGame 2 ![2, d + 1]` between a
degree-$d$ player (player $0$) and her FOP $p_{-i}$ (player $1$). -/
noncomputable def pdFopGame (T R P S : ℝ) (d : ℕ) : FiniteGame 2 (binaryFopActions d) :=
  fopFiniteGameOfEquiv (prisonersDilemmaSymGame T R P S) (fopStrategyFin2Equiv d)
/-- Definitional expansion of `pdFopGame`. -/
theorem pdFopGame_def (T R P S : ℝ) (d : ℕ) : pdFopGame T R P S d =
    fopFiniteGameOfEquiv (prisonersDilemmaSymGame T R P S) (fopStrategyFin2Equiv d) := rfl

/-- Explicit coordinates of player $0$'s payoff vector $V^c_i$ in `pdFopGame T R P S d`. -/
theorem pdFopGame_payoffRowVec_zero_encode (T R P S : ℝ) (d : ℕ) (m : Fin (d + 1)) :
    (pdFopGame T R P S d).payoffRowVec 0 (binaryFopEncode d 0 m) =
      ((d - m.val : ℕ) : ℝ) * R + (m.val : ℝ) * S ∧
    (pdFopGame T R P S d).payoffRowVec 0 (binaryFopEncode d 1 m) =
      ((d - m.val : ℕ) : ℝ) * T + (m.val : ℝ) * P := by
  let s0 : ∀ i : Fin 2, Fin (binaryFopActions d i) := Fin.cons 0 (Fin.cons m finZeroElim)
  let s1 : ∀ i : Fin 2, Fin (binaryFopActions d i) := Fin.cons 1 (Fin.cons m finZeroElim)
  constructor
  · rw [show binaryFopEncode d 0 m = Matrix.lexMultiIndexEquiv (binaryFopActions d) s0 from rfl,
      FiniteGame.payoffRowVec_lexMultiIndexEquiv, pdFopGame_def, fopFiniteGameOfEquiv_def]
    change fopSelfPayoff (prisonersDilemmaSymGame T R P S) 0 ((fopStrategyFin2Equiv d).symm m) = _
    rw [fopSelfPayoff_def, Fin.sum_univ_two]; simp [prisonersDilemmaSymGame_def]
  · rw [show binaryFopEncode d 1 m = Matrix.lexMultiIndexEquiv (binaryFopActions d) s1 from rfl,
      FiniteGame.payoffRowVec_lexMultiIndexEquiv, pdFopGame_def, fopFiniteGameOfEquiv_def]
    change fopSelfPayoff (prisonersDilemmaSymGame T R P S) 1 ((fopStrategyFin2Equiv d).symm m) = _
    rw [fopSelfPayoff_def, Fin.sum_univ_two]; simp [prisonersDilemmaSymGame_def]

/-- Explicit coordinates of FOP $p_{-i}$'s payoff vector $V^c_{-i}$ in `pdFopGame T R P S d`. -/
theorem pdFopGame_payoffRowVec_one_encode (T R P S : ℝ) (d : ℕ) (m : Fin (d + 1)) :
    (pdFopGame T R P S d).payoffRowVec 1 (binaryFopEncode d 0 m) =
      ((d - m.val : ℕ) : ℝ) * R + (m.val : ℝ) * T ∧
    (pdFopGame T R P S d).payoffRowVec 1 (binaryFopEncode d 1 m) =
      ((d - m.val : ℕ) : ℝ) * S + (m.val : ℝ) * P := by
  let s0 : ∀ i : Fin 2, Fin (binaryFopActions d i) := Fin.cons 0 (Fin.cons m finZeroElim)
  let s1 : ∀ i : Fin 2, Fin (binaryFopActions d i) := Fin.cons 1 (Fin.cons m finZeroElim)
  constructor
  · rw [show binaryFopEncode d 0 m = Matrix.lexMultiIndexEquiv (binaryFopActions d) s0 from rfl,
      FiniteGame.payoffRowVec_lexMultiIndexEquiv, pdFopGame_def, fopFiniteGameOfEquiv_def]
    change fopOppPayoff (prisonersDilemmaSymGame T R P S) 0 ((fopStrategyFin2Equiv d).symm m) = _
    rw [fopOppPayoff_def, Fin.sum_univ_two]; simp [prisonersDilemmaSymGame_def]
  · rw [show binaryFopEncode d 1 m = Matrix.lexMultiIndexEquiv (binaryFopActions d) s1 from rfl,
      FiniteGame.payoffRowVec_lexMultiIndexEquiv, pdFopGame_def, fopFiniteGameOfEquiv_def]
    change fopOppPayoff (prisonersDilemmaSymGame T R P S) 1 ((fopStrategyFin2Equiv d).symm m) = _
    rw [fopOppPayoff_def, Fin.sum_univ_two]; simp [prisonersDilemmaSymGame_def]

private lemma binaryFopSymm_eq_encode (d : ℕ) (r : Fin (∏ i : Fin 2, binaryFopActions d i)) :
    ((hlt : r.val < d + 1) → r = binaryFopEncode d 0 ⟨r.val, hlt⟩) ∧
    ((hge : d + 1 ≤ r.val) → r = binaryFopEncode d 1 ⟨r.val - (d + 1), by
      have hr : r.val < 2 * (d + 1) := prod_binaryFopActions d ▸ r.isLt; omega⟩) := by
  have hr : r.val < 2 * (d + 1) := prod_binaryFopActions d ▸ r.isLt
  have h1_val : (1 : Fin (binaryFopActions d 0)).val = 1 := rfl
  refine ⟨fun _ ↦ Fin.ext (by rw [binaryFopEncode_val]; simp), fun hge ↦ Fin.ext ?_⟩
  rw [binaryFopEncode_val, h1_val]
  dsimp
  omega

/-- Affine-linear functional $E c_{-i} - r$ representing a pinning relation $E c_{-i} = r$. -/
def fopPinningLinear (r : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := mkPayoffLinear ![0, 1] (-r)
/-- Evaluating `fopPinningLinear r` on `Fin.snoc Ec 1` yields `Ec 1 - r`. -/
@[simp, grind =] theorem fopPinningLinear_snoc (r : ℝ) (Ec : Fin 2 → ℝ) :
    fopPinningLinear r (Fin.snoc Ec 1) = Ec 1 - r := by
  rw [fopPinningLinear, mkPayoffLinear_snoc, Fin.sum_univ_two]; simp; ring

/-- Affine-linear functional $(E c_i - r) - \ell (E c_{-i} - r)$ representing an extortion or
generous payoff relation $E c_i - r = \ell (E c_{-i} - r)$. -/
def fopExtortionLinear (ℓ r : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := mkPayoffLinear ![1, -ℓ] ((ℓ - 1) * r)
/-- Evaluating `fopExtortionLinear ℓ r` on `Fin.snoc Ec 1` yields `(Ec 0 - r) - ℓ * (Ec 1 - r)`. -/
@[simp, grind =] theorem fopExtortionLinear_snoc (ℓ r : ℝ) (Ec : Fin 2 → ℝ) :
    fopExtortionLinear ℓ r (Fin.snoc Ec 1) = (Ec 0 - r) - ℓ * (Ec 1 - r) := by
  rw [fopExtortionLinear, mkPayoffLinear_snoc, Fin.sum_univ_two]; simp; ring

/-- General degree-$d$ pinning enforcement: when player $0$ designs row $0$ of $L_0$ via
`zdDesignRow` with `fopPinningLinear r` and $\mu_0 \ne 0$, every stationary distribution $\mu$
satisfies $E c_{-i} = r$. -/
theorem pdFopGame_pinning_enforces {T R P S r μ₀ : ℝ} {d : ℕ}
    {L : (τ : Fin 2) → Matrix (Fin (binaryFopActions d τ)) (Fin (∏ m, binaryFopActions d m)) ℝ}
    (hL : ∀ τ, IsColRandomMatrix (L τ))
    {μ : Fin (∏ m, binaryFopActions d m) → ℝ}
    (hμ_prob : ProbabilityTheory.IsProbDist μ) (hμ_stat : peeMatrix L *ᵥ μ = μ)
    (hrow : (fun c ↦ L 0 0 c) =
      zdDesignRow (pdFopGame T R P S d) 0 (fun _ ↦ fopPinningLinear r) (fun _ ↦ μ₀) 0)
    (hμ₀ : μ₀ ≠ 0) : expectedPayoff (pdFopGame T R P S d) μ 1 = r := by
  have hcast : Fin.castLT (0 : Fin (binaryFopActions d 0 - 1))
      (Nat.lt_of_lt_of_le (0 : Fin (binaryFopActions d 0 - 1)).isLt (Nat.sub_le _ _)) = 0 := rfl
  rw [zdDesignRow_eq_zdSingleRow, hcast] at hrow
  have hrel := zdSingleRow_enforces_payoff_relation (pdFopGame T R P S d) hL hμ_prob hμ_stat
    (j := 0) (ℓ₀ := fopPinningLinear r) (μ₀ := μ₀) hrow hμ₀
  rwa [fopPinningLinear_snoc, sub_eq_zero] at hrel

/-- General degree-$d$ extortion enforcement: when player $0$ designs row $0$ of $L_0$ via
`zdDesignRow` with `fopExtortionLinear ℓ r` and $\mu_0 \ne 0$, every stationary distribution $\mu$
satisfies $E c_i - r = \ell (E c_{-i} - r)$. -/
theorem pdFopGame_extortion_enforces {T R P S ℓ r μ₀ : ℝ} {d : ℕ}
    {L : (τ : Fin 2) → Matrix (Fin (binaryFopActions d τ)) (Fin (∏ m, binaryFopActions d m)) ℝ}
    (hL : ∀ τ, IsColRandomMatrix (L τ))
    {μ : Fin (∏ m, binaryFopActions d m) → ℝ}
    (hμ_prob : ProbabilityTheory.IsProbDist μ) (hμ_stat : peeMatrix L *ᵥ μ = μ)
    (hrow : (fun c ↦ L 0 0 c) =
      zdDesignRow (pdFopGame T R P S d) 0 (fun _ ↦ fopExtortionLinear ℓ r) (fun _ ↦ μ₀) 0)
    (hμ₀ : μ₀ ≠ 0) : expectedPayoff (pdFopGame T R P S d) μ 0 - r =
      ℓ * (expectedPayoff (pdFopGame T R P S d) μ 1 - r) := by
  have hcast : Fin.castLT (0 : Fin (binaryFopActions d 0 - 1))
      (Nat.lt_of_lt_of_le (0 : Fin (binaryFopActions d 0 - 1)).isLt (Nat.sub_le _ _)) = 0 := rfl
  rw [zdDesignRow_eq_zdSingleRow, hcast] at hrow
  have hrel := zdSingleRow_enforces_payoff_relation (pdFopGame T R P S d) hL hμ_prob hμ_stat
    (j := 0) (ℓ₀ := fopExtortionLinear ℓ r) (μ₀ := μ₀) hrow hμ₀
  rwa [fopExtortionLinear_snoc, sub_eq_zero] at hrel

/-- Canonical memory-one strategy pair `(L_0, L_1)` in a degree-$d$ binary FOP game obtained by
completing player $0$'s 1-row design `p` via `completeStrategyMatrix` against the uniform strictly
interior FOP strategy `(d + 1)⁻¹`. -/
noncomputable def binaryFopUniformOppStrategy (d : ℕ)
    (p : Fin (binaryFopActions d 0 - 1) → Fin (∏ m, binaryFopActions d m) → ℝ) :
    (τ : Fin 2) → Matrix (Fin (binaryFopActions d τ)) (Fin (∏ m, binaryFopActions d m)) ℝ
  | 0 => completeStrategyMatrix p
  | 1 => Matrix.of fun _ _ ↦ ((d + 1 : ℕ) : ℝ)⁻¹

private lemma isColRandom_and_isPrimitive_binaryFopUniformOpp {d : ℕ}
    {p : Fin (binaryFopActions d 0 - 1) → Fin (∏ m, binaryFopActions d m) → ℝ}
    (hIoo : ∀ c : Fin (∏ m, binaryFopActions d m), p 0 c ∈ Set.Ioo 0 1) :
    IsPermissibleZDDesign p ∧
    (∀ τ, IsColRandomMatrix (binaryFopUniformOppStrategy d p τ)) ∧
    (peeMatrix (binaryFopUniformOppStrategy d p)).IsPrimitive := by
  have hj₀ : ∀ j : Fin (binaryFopActions d 0 - 1), j = 0 := fun j ↦ by
    ext; have hj := j.isLt; simp [binaryFopActions_def] at hj ⊢; omega
  have hsum : ∀ c, (∑ j : Fin (binaryFopActions d 0 - 1), p j c) = p 0 c := fun c ↦ by
    have hu : (Finset.univ : Finset (Fin (binaryFopActions d 0 - 1))) = {0} := by
      ext j; simp [hj₀ j]
    rw [hu, Finset.sum_singleton]
  have hperm : IsPermissibleZDDesign p := by
    rw [isPermissibleZDDesign_iff]
    exact ⟨fun j c ↦ by rw [hj₀ j]; exact ⟨(hIoo c).1.le, (hIoo c).2.le⟩,
      fun c ↦ by rw [hsum c]; exact ⟨(hIoo c).1.le, (hIoo c).2.le⟩⟩
  have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hcol : ∀ τ, IsColRandomMatrix (binaryFopUniformOppStrategy d p τ) := fun τ ↦ by
    fin_cases τ
    · exact isColRandomMatrix_completeStrategyMatrix_iff.mpr hperm
    · intro _; rw [ProbabilityTheory.isProbDist_iff]
      refine ⟨fun _ ↦ inv_nonneg.mpr hd_pos.le, ?_⟩
      change ∑ x : Fin (binaryFopActions d 1), ((d + 1 : ℕ) : ℝ)⁻¹ = 1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp only [Fin.isValue, Nat.cast_add, Nat.cast_one, nsmul_eq_mul]
      have hb1 : ((binaryFopActions d 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by simp [binaryFopActions_def]
      rw [hb1]
      exact mul_inv_cancel₀ (G₀ := ℝ) (by positivity)
  have hpos : ∀ τ a c, 0 < binaryFopUniformOppStrategy d p τ a c := fun τ a c ↦ by
    fin_cases τ
    · by_cases ha : a.val = 0
      · have ha0 : a = Fin.castLT (0 : Fin (binaryFopActions d 0 - 1))
            (Nat.lt_of_lt_of_le (0 : Fin (binaryFopActions d 0 - 1)).isLt (Nat.sub_le _ _)) :=
          Fin.ext ha
        change 0 < completeStrategyMatrix p a c
        rw [ha0, completeStrategyMatrix_apply_lt]; exact (hIoo c).1
      · have ha1 : a = ⟨binaryFopActions d 0 - 1,
            Nat.sub_one_lt (NeZero.ne (binaryFopActions d 0))⟩ := by
          ext; have hlt : a.val < 2 := by simpa [binaryFopActions_def] using a.isLt
          change a.val = 1; omega
        change 0 < completeStrategyMatrix p a c
        rw [ha1, completeStrategyMatrix_apply_last, hsum]; linarith [(hIoo c).2]
    · exact inv_pos.mpr hd_pos
  exact ⟨hperm, hcol, isPrimitive_peeMatrix_of_pos hpos⟩

private lemma isAvailable_binaryFopUniformOppStrategy {d : ℕ}
    {G : FiniteGame 2 (binaryFopActions d)} {ℓ₀ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ} {μ₀ : ℝ} (hμ₀ : μ₀ ≠ 0)
    (hℓ₀ : evalPayoffLinear G ℓ₀ ≠ 0)
    (hIoo : ∀ c : Fin (∏ m, binaryFopActions d m),
      zdDesignRow G 0 (fun _ ↦ ℓ₀) (fun _ ↦ μ₀) 0 c ∈ Set.Ioo 0 1) :
    let ℓ : Fin (binaryFopActions d 0 - 1) → (Fin 3 → ℝ) →ₗ[ℝ] ℝ := fun _ ↦ ℓ₀
    let μParam : Fin (binaryFopActions d 0 - 1) → ℝ := fun _ ↦ μ₀
    let L := binaryFopUniformOppStrategy d (zdDesignRow G 0 ℓ μParam)
    IsPermissibleZDDesign (zdDesignRow G 0 ℓ μParam) ∧ (∀ τ, IsColRandomMatrix (L τ)) ∧
    IsZDStrategy G 0 (L 0) ∧ (peeMatrix L).IsPrimitive ∧ IsZDAvailable G 0 ℓ L := by
  intro ℓ μParam L
  obtain ⟨hperm, hcol, hprim⟩ := isColRandom_and_isPrimitive_binaryFopUniformOpp hIoo
  have hzd : IsZDStrategy G 0 (L 0) :=
    isZDStrategy_of_zdSingleRow (j := 0) (ℓ₀ := ℓ₀) (μ₀ := μ₀)
      (funext fun c ↦ completeStrategyMatrix_apply_lt (zdDesignRow G 0 ℓ μParam) 0 c) hμ₀ hℓ₀
  exact ⟨hperm, hcol, hzd, hprim,
    isZDAvailable_completeStrategyMatrix_of_isPrimitive G hcol hprim rfl fun _ ↦ hμ₀⟩

/-- General degree-$d$ ($1 \le d \le 4$) Prisoner's Dilemma pinning availability on
$(T, R, P, S) = (5, 3, 1, 0)$ with target $r = 2 d$ and $\mu_0 = -1/50$. -/
theorem pdFopGame_pinning_available_of_le {d : ℕ} (hd1 : 1 ≤ d) (hd4 : d ≤ 4) :
    let G := pdFopGame 5 3 1 0 d
    let ℓ : Fin (binaryFopActions d 0 - 1) → (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      fun _ ↦ fopPinningLinear (2 * (d : ℝ))
    let μParam : Fin (binaryFopActions d 0 - 1) → ℝ := fun _ ↦ -1 / 50
    let L := binaryFopUniformOppStrategy d (zdDesignRow G 0 ℓ μParam)
    IsPrisonersDilemmaParam 5 3 1 0 ∧ IsPermissibleZDDesign (zdDesignRow G 0 ℓ μParam) ∧
    (∀ τ, IsColRandomMatrix (L τ)) ∧ IsZDStrategy G 0 (L 0) ∧
    (peeMatrix L).IsPrimitive ∧ IsZDAvailable G 0 ℓ L := by
  intro G ℓ μParam L
  have hpd : IsPrisonersDilemmaParam 5 3 1 0 := by rw [isPrisonersDilemmaParam_iff]; norm_num
  have hd_lo : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
  have hd_hi : (d : ℝ) ≤ 4 := Nat.cast_le.mpr hd4
  have hcast0 : Fin.castLT (0 : Fin (binaryFopActions d 0 - 1))
      (Nat.lt_of_lt_of_le (0 : Fin (binaryFopActions d 0 - 1)).isLt (Nat.sub_le _ _)) = 0 := rfl
  have hℓ_ne : evalPayoffLinear G (fopPinningLinear (2 * (d : ℝ))) ≠ 0 := fun h0 ↦ by
    have hc := congr_fun h0 (binaryFopEncode d 0 ⟨0, by omega⟩)
    rw [evalPayoffLinear_apply, Pi.zero_apply, fopPinningLinear_snoc,
      (pdFopGame_payoffRowVec_one_encode 5 3 1 0 d ⟨0, by omega⟩).1] at hc
    push_cast [Nat.sub_zero] at hc; linarith
  have hIoo : ∀ c : Fin (∏ m, binaryFopActions d m),
      zdDesignRow G 0 ℓ μParam 0 c ∈ Set.Ioo 0 1 := fun c ↦ by
    have ⟨hdec0, hdec1⟩ := binaryFopSymm_eq_encode d c
    by_cases hc : c.val < d + 1
    · let m : Fin (d + 1) := ⟨c.val, hc⟩
      have hm_le : (m.val : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp hc)
      have hm_nn : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg m.val
      have hpay : G.payoffRowVec 1 c = ((d - m.val : ℕ) : ℝ) * 3 + (m.val : ℝ) * 5 := by
        conv_lhs => rw [hdec0 hc]
        exact (pdFopGame_payoffRowVec_one_encode 5 3 1 0 d m).1
      have hξ : strategyExtractVec (binaryFopActions d) 0 0 c = 1 := by
        rw [strategyExtractVec_binaryFopActions_zero_zero]; simp [hc]
      rw [zdDesignRow_eq_zdSingleRow, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        evalPayoffLinear_apply, fopPinningLinear_snoc, hcast0, hξ, hpay,
        Nat.cast_sub (Nat.lt_succ_iff.mp hc)]
      simp only [μParam, Set.mem_Ioo]; constructor <;> linarith
    · have hge : d + 1 ≤ c.val := by omega
      have hcr : c.val < 2 * (d + 1) := prod_binaryFopActions d ▸ c.isLt
      let m : Fin (d + 1) := ⟨c.val - (d + 1), by omega⟩
      have hm_le : (m.val : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by dsimp [m]; omega)
      have hm_nn : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg m.val
      have hpay : G.payoffRowVec 1 c = ((d - m.val : ℕ) : ℝ) * 0 + (m.val : ℝ) * 1 := by
        conv_lhs => rw [hdec1 hge]
        exact (pdFopGame_payoffRowVec_one_encode 5 3 1 0 d m).2
      have hξ : strategyExtractVec (binaryFopActions d) 0 0 c = 0 := by
        rw [strategyExtractVec_binaryFopActions_zero_zero]; simp [hc]
      rw [zdDesignRow_eq_zdSingleRow, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        evalPayoffLinear_apply, fopPinningLinear_snoc, hcast0, hξ, hpay]
      simp only [μParam, mul_zero, zero_add, mul_one, add_zero, Set.mem_Ioo]
      constructor <;> linarith
  exact ⟨hpd, isAvailable_binaryFopUniformOppStrategy (by norm_num) hℓ_ne hIoo⟩

/-- General degree-$d$ ($1 \le d \le 4$) Prisoner's Dilemma extortion availability on
$(T, R, P, S) = (5, 3, 1, 0)$ with $\ell = 2 > 1$, $r = \frac{6}{5} d$, and $\mu_0 = 1/50$. -/
theorem pdFopGame_extortion_available_of_le {d : ℕ} (hd1 : 1 ≤ d) (hd4 : d ≤ 4) :
    let G := pdFopGame 5 3 1 0 d
    let ℓ : Fin (binaryFopActions d 0 - 1) → (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      fun _ ↦ fopExtortionLinear 2 (6 / 5 * (d : ℝ))
    let μParam : Fin (binaryFopActions d 0 - 1) → ℝ := fun _ ↦ 1 / 50
    let L := binaryFopUniformOppStrategy d (zdDesignRow G 0 ℓ μParam)
    (1 : ℝ) < 2 ∧ IsPrisonersDilemmaParam 5 3 1 0 ∧
    IsPermissibleZDDesign (zdDesignRow G 0 ℓ μParam) ∧ (∀ τ, IsColRandomMatrix (L τ)) ∧
    IsZDStrategy G 0 (L 0) ∧ (peeMatrix L).IsPrimitive ∧ IsZDAvailable G 0 ℓ L := by
  intro G ℓ μParam L
  have hpd : IsPrisonersDilemmaParam 5 3 1 0 := by rw [isPrisonersDilemmaParam_iff]; norm_num
  have hd_lo : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
  have hd_hi : (d : ℝ) ≤ 4 := Nat.cast_le.mpr hd4
  have hcast0 : Fin.castLT (0 : Fin (binaryFopActions d 0 - 1))
      (Nat.lt_of_lt_of_le (0 : Fin (binaryFopActions d 0 - 1)).isLt (Nat.sub_le _ _)) = 0 := rfl
  have hℓ_ne : evalPayoffLinear G (fopExtortionLinear 2 (6 / 5 * (d : ℝ))) ≠ 0 := fun h0 ↦ by
    have hc := congr_fun h0 (binaryFopEncode d 0 ⟨0, by omega⟩)
    rw [evalPayoffLinear_apply, Pi.zero_apply, fopExtortionLinear_snoc,
      (pdFopGame_payoffRowVec_zero_encode 5 3 1 0 d ⟨0, by omega⟩).1,
      (pdFopGame_payoffRowVec_one_encode 5 3 1 0 d ⟨0, by omega⟩).1] at hc
    push_cast [Nat.sub_zero] at hc; linarith
  have hIoo : ∀ c : Fin (∏ m, binaryFopActions d m),
      zdDesignRow G 0 ℓ μParam 0 c ∈ Set.Ioo 0 1 := fun c ↦ by
    have ⟨hdec0, hdec1⟩ := binaryFopSymm_eq_encode d c
    by_cases hc : c.val < d + 1
    · let m : Fin (d + 1) := ⟨c.val, hc⟩
      have hm_le : (m.val : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp hc)
      have hm_nn : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg m.val
      have hp0 : G.payoffRowVec 0 c = ((d - m.val : ℕ) : ℝ) * 3 + (m.val : ℝ) * 0 := by
        conv_lhs => rw [hdec0 hc]
        exact (pdFopGame_payoffRowVec_zero_encode 5 3 1 0 d m).1
      have hp1 : G.payoffRowVec 1 c = ((d - m.val : ℕ) : ℝ) * 3 + (m.val : ℝ) * 5 := by
        conv_lhs => rw [hdec0 hc]
        exact (pdFopGame_payoffRowVec_one_encode 5 3 1 0 d m).1
      have hξ : strategyExtractVec (binaryFopActions d) 0 0 c = 1 := by
        rw [strategyExtractVec_binaryFopActions_zero_zero]; simp [hc]
      rw [zdDesignRow_eq_zdSingleRow, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        evalPayoffLinear_apply, fopExtortionLinear_snoc, hcast0, hξ, hp0, hp1,
        Nat.cast_sub (Nat.lt_succ_iff.mp hc)]
      simp only [μParam, Set.mem_Ioo]; constructor <;> linarith
    · have hge : d + 1 ≤ c.val := by omega
      have hcr : c.val < 2 * (d + 1) := prod_binaryFopActions d ▸ c.isLt
      let m : Fin (d + 1) := ⟨c.val - (d + 1), by omega⟩
      have hm_le : (m.val : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by dsimp [m]; omega)
      have hm_nn : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg m.val
      have hp0 : G.payoffRowVec 0 c = ((d - m.val : ℕ) : ℝ) * 5 + (m.val : ℝ) * 1 := by
        conv_lhs => rw [hdec1 hge]
        exact (pdFopGame_payoffRowVec_zero_encode 5 3 1 0 d m).2
      have hp1 : G.payoffRowVec 1 c = ((d - m.val : ℕ) : ℝ) * 0 + (m.val : ℝ) * 1 := by
        conv_lhs => rw [hdec1 hge]
        exact (pdFopGame_payoffRowVec_one_encode 5 3 1 0 d m).2
      have hξ : strategyExtractVec (binaryFopActions d) 0 0 c = 0 := by
        rw [strategyExtractVec_binaryFopActions_zero_zero]; simp [hc]
      rw [zdDesignRow_eq_zdSingleRow, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        evalPayoffLinear_apply, fopExtortionLinear_snoc, hcast0, hξ, hp0, hp1,
        Nat.cast_sub (by dsimp [m]; omega)]
      simp only [μParam, add_zero, Set.mem_Ioo]; constructor <;> linarith
  exact ⟨by norm_num, hpd, isAvailable_binaryFopUniformOppStrategy (by norm_num) hℓ_ne hIoo⟩

/-! ### 4. Non-homogeneous 9-player network, $-\xi_{1,1}$ sign erratum, and players $A, B, C$ -/

/-- Directed edge pairs of the non-homogeneous 9-vertex network graph `fig1Graph`. -/
def fig1EdgePairs : Finset (Fin 9 × Fin 9) :=
  {(0, 2), (2, 0), (1, 2), (2, 1), (2, 3), (3, 2), (2, 4), (4, 2),
   (3, 5), (5, 3), (4, 5), (5, 4), (4, 6), (6, 4), (5, 8), (8, 5), (6, 7), (7, 6)}

/-- Non-homogeneous 9-vertex network graph with vertices `(1,1)=0, (5,1)=1, C=(3,3)=2, (1,5)=3,
(5,5)=4, B=(3,7)=5, A=(7,7)=6, (5,9)=7, (3,9)=8` and edges `{0,2}, {1,2}, {2,3}, {2,4}, {3,5},
{4,5}, {4,6}, {5,8}, {6,7}`. -/
def fig1Graph : SimpleGraph (Fin 9) where
  Adj u v := (u, v) ∈ fig1EdgePairs
  symm := ⟨by intro u v; revert u v; decide⟩
  loopless := ⟨by intro u; revert u; decide⟩
/-- Canonical `DecidableRel` instance on `fig1Graph.Adj`. -/
instance instDecidableRelFig1GraphAdj : DecidableRel fig1Graph.Adj :=
  fun u v ↦ Finset.decidableMem (u, v) fig1EdgePairs

/-- Highlighted vertex $A = 6$ (coordinates $(7, 7)$) of `fig1Graph`. -/
def fig1PlayerA : Fin 9 := 6
/-- Highlighted vertex $B = 5$ (coordinates $(3, 7)$) of `fig1Graph`. -/
def fig1PlayerB : Fin 9 := 5
/-- Highlighted vertex $C = 2$ (coordinates $(3, 3)$) of `fig1Graph`. -/
def fig1PlayerC : Fin 9 := 2

/-- Concrete networked repeated Prisoner's Dilemma instance on `fig1Graph` with uniform
stochastically valid neighborhood rule. -/
noncomputable def fig1NRG (T R P S : ℝ) : NetworkedRepeatedGame (Fin 9) 2 where
  graph := fig1Graph
  baseGame := prisonersDilemmaSymGame T R P S
  updateRule _ _ _ := 1 / 2
/-- `fig1NRG T R P S` satisfies `IsValidNeighborhoodRule`. -/
theorem fig1NRG_isValidNeighborhoodRule (T R P S : ℝ) :
    (fig1NRG T R P S).IsValidNeighborhoodRule := fun _ _ ↦ by
  rw [ProbabilityTheory.isProbDist_iff]
  exact ⟨fun _ ↦ by dsimp [fig1NRG]; norm_num, by simp [fig1NRG]⟩

/-- Vertex degrees and FOP strategy cardinalities for players $A$ ($\deg = 2, |S_{-A}| = 3$),
$B$ ($\deg = 3, |S_{-B}| = 4$), and $C$ ($\deg = 4, |S_{-C}| = 5$) in `fig1Graph`. -/
theorem fig1Graph_degrees :
    fig1Graph.degree fig1PlayerA = 2 ∧ fig1Graph.degree fig1PlayerB = 3 ∧
    fig1Graph.degree fig1PlayerC = 4 ∧
    Fintype.card (FopStrategy 2 (fig1Graph.degree fig1PlayerA)) = 3 ∧
    Fintype.card (FopStrategy 2 (fig1Graph.degree fig1PlayerB)) = 4 ∧
    Fintype.card (FopStrategy 2 (fig1Graph.degree fig1PlayerC)) = 5 := by
  have hdA : fig1Graph.degree fig1PlayerA = 2 := by decide
  have hdB : fig1Graph.degree fig1PlayerB = 3 := by decide
  have hdC : fig1Graph.degree fig1PlayerC = 4 := by decide
  exact ⟨hdA, hdB, hdC, by rw [hdA, card_fopStrategy_two],
    by rw [hdB, card_fopStrategy_two], by rw [hdC, card_fopStrategy_two]⟩

private lemma pdFopGame_vec_at (T R P S : ℝ) (d : ℕ) (u : Fin (2 * (d + 1))) :
    (u.val < d + 1 →
      (pdFopGame T R P S d).payoffRowVec 0 ((binaryFopProfileEquiv d).symm u) =
        ((d - u.val : ℕ) : ℝ) * R + (u.val : ℝ) * S ∧
      (pdFopGame T R P S d).payoffRowVec 1 ((binaryFopProfileEquiv d).symm u) =
        ((d - u.val : ℕ) : ℝ) * R + (u.val : ℝ) * T ∧
      strategyExtractVec (binaryFopActions d) 0 0 ((binaryFopProfileEquiv d).symm u) = 1) ∧
    (d + 1 ≤ u.val →
      (pdFopGame T R P S d).payoffRowVec 0 ((binaryFopProfileEquiv d).symm u) =
        ((d - (u.val - (d + 1)) : ℕ) : ℝ) * T + ((u.val - (d + 1) : ℕ) : ℝ) * P ∧
      (pdFopGame T R P S d).payoffRowVec 1 ((binaryFopProfileEquiv d).symm u) =
        ((d - (u.val - (d + 1)) : ℕ) : ℝ) * S + ((u.val - (d + 1) : ℕ) : ℝ) * P ∧
      strategyExtractVec (binaryFopActions d) 0 0 ((binaryFopProfileEquiv d).symm u) = 0) := by
  have hcu : ((binaryFopProfileEquiv d).symm u).val = u.val := rfl
  have ⟨h0, h1⟩ := binaryFopSymm_eq_encode d ((binaryFopProfileEquiv d).symm u)
  refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · have hc0 := h0 (hcu ▸ hlt)
    exact ⟨by conv_lhs => rw [hc0]
              exact (pdFopGame_payoffRowVec_zero_encode T R P S d ⟨u.val, hlt⟩).1,
           by conv_lhs => rw [hc0]
              exact (pdFopGame_payoffRowVec_one_encode T R P S d ⟨u.val, hlt⟩).1,
           by rw [strategyExtractVec_binaryFopActions_zero_zero]; simp [hcu, hlt]⟩
  · have hc1 := h1 (hcu ▸ hge)
    have hm : u.val - (d + 1) < d + 1 := by omega
    have hnot_lt : ¬ u.val < d + 1 := by omega
    exact ⟨by conv_lhs => rw [hc1]
              exact (pdFopGame_payoffRowVec_zero_encode T R P S d ⟨u.val - (d + 1), hm⟩).2,
           by conv_lhs => rw [hc1]
              exact (pdFopGame_payoffRowVec_one_encode T R P S d ⟨u.val - (d + 1), hm⟩).2,
           by rw [strategyExtractVec_binaryFopActions_zero_zero]; simp [hcu, hnot_lt]⟩

/-- Exact 6-component payoff vectors $V^c_A, V^c_{-A}$, action slice $\Phi_{1,1}$, and extraction
vector $\xi_{1,1}$ for player $A$ ($\deg(A) = 2, \kappa = 6$). -/
theorem fig1PlayerA_vectors (T R P S : ℝ) :
    (∏ m : Fin 2, binaryFopActions 2 m) = 6 ∧
    (∀ u : Fin 6,
      (pdFopGame T R P S 2).payoffRowVec 0 ((binaryFopProfileEquiv 2).symm u) =
        (![2 * R, R + S, 2 * S, 2 * T, T + P, 2 * P] : Fin 6 → ℝ) u ∧
      (pdFopGame T R P S 2).payoffRowVec 1 ((binaryFopProfileEquiv 2).symm u) =
        (![2 * R, R + T, 2 * T, 2 * S, S + P, 2 * P] : Fin 6 → ℝ) u ∧
      strategyExtractVec (binaryFopActions 2) 0 0 ((binaryFopProfileEquiv 2).symm u) =
        (![1, 1, 1, 0, 0, 0] : Fin 6 → ℝ) u) ∧
    (∀ u : Fin 6, (binaryFopProfileEquiv 2).symm u ∈ actionSlice (binaryFopActions 2) 0 0 ↔
      u ∈ ({0, 1, 2} : Finset (Fin 6))) := by
  refine ⟨prod_binaryFopActions 2, fun u ↦ ?_, fun u ↦ ?_⟩
  · have ⟨h0, h1⟩ := pdFopGame_vec_at T R P S 2 u
    fin_cases u <;>
      first
      | (obtain ⟨a, b, c⟩ := h0 (by decide)
         exact ⟨by norm_num at a ⊢; linarith, by norm_num at b ⊢; linarith, c⟩)
      | (obtain ⟨a, b, c⟩ := h1 (by decide)
         exact ⟨by norm_num at a ⊢; linarith, by norm_num at b ⊢; linarith, c⟩)
  · rw [mem_actionSlice_binaryFopActions_zero_zero]
    change u.val < 3 ↔ u ∈ ({0, 1, 2} : Finset (Fin 6)); fin_cases u <;> decide

/-- Exact 8-component payoff vectors $V^c_B, V^c_{-B}$, action slice $\Phi_{1,1}$, and extraction
vector $\xi_{1,1}$ for player $B$ ($\deg(B) = 3, \kappa = 8$). -/
theorem fig1PlayerB_vectors (T R P S : ℝ) :
    (∏ m : Fin 2, binaryFopActions 3 m) = 8 ∧
    (∀ u : Fin 8,
      (pdFopGame T R P S 3).payoffRowVec 0 ((binaryFopProfileEquiv 3).symm u) =
        (![3 * R, 2 * R + S, R + 2 * S, 3 * S, 3 * T, 2 * T + P, T + 2 * P, 3 * P] :
          Fin 8 → ℝ) u ∧
      (pdFopGame T R P S 3).payoffRowVec 1 ((binaryFopProfileEquiv 3).symm u) =
        (![3 * R, 2 * R + T, R + 2 * T, 3 * T, 3 * S, 2 * S + P, S + 2 * P, 3 * P] :
          Fin 8 → ℝ) u ∧
      strategyExtractVec (binaryFopActions 3) 0 0 ((binaryFopProfileEquiv 3).symm u) =
        (![1, 1, 1, 1, 0, 0, 0, 0] : Fin 8 → ℝ) u) ∧
    (∀ u : Fin 8, (binaryFopProfileEquiv 3).symm u ∈ actionSlice (binaryFopActions 3) 0 0 ↔
      u ∈ ({0, 1, 2, 3} : Finset (Fin 8))) := by
  refine ⟨prod_binaryFopActions 3, fun u ↦ ?_, fun u ↦ ?_⟩
  · have ⟨h0, h1⟩ := pdFopGame_vec_at T R P S 3 u
    fin_cases u <;>
      first
      | (obtain ⟨a, b, c⟩ := h0 (by decide)
         exact ⟨by norm_num at a ⊢; linarith, by norm_num at b ⊢; linarith, c⟩)
      | (obtain ⟨a, b, c⟩ := h1 (by decide)
         exact ⟨by norm_num at a ⊢; linarith, by norm_num at b ⊢; linarith, c⟩)
  · rw [mem_actionSlice_binaryFopActions_zero_zero]
    change u.val < 4 ↔ u ∈ ({0, 1, 2, 3} : Finset (Fin 8)); fin_cases u <;> decide

/-- Exact 10-component payoff vectors $V^c_C, V^c_{-C}$, action slice $\Phi_{1,1}$, and extraction
vector $\xi_{1,1}$ for player $C$ ($\deg(C) = 4, \kappa = 10$). -/
theorem fig1PlayerC_vectors (T R P S : ℝ) :
    (∏ m : Fin 2, binaryFopActions 4 m) = 10 ∧
    (∀ u : Fin 10,
      (pdFopGame T R P S 4).payoffRowVec 0 ((binaryFopProfileEquiv 4).symm u) =
        (![4 * R, 3 * R + S, 2 * R + 2 * S, R + 3 * S, 4 * S,
           4 * T, 3 * T + P, 2 * T + 2 * P, T + 3 * P, 4 * P] : Fin 10 → ℝ) u ∧
      (pdFopGame T R P S 4).payoffRowVec 1 ((binaryFopProfileEquiv 4).symm u) =
        (![4 * R, 3 * R + T, 2 * R + 2 * T, R + 3 * T, 4 * T,
           4 * S, 3 * S + P, 2 * S + 2 * P, S + 3 * P, 4 * P] : Fin 10 → ℝ) u ∧
      strategyExtractVec (binaryFopActions 4) 0 0 ((binaryFopProfileEquiv 4).symm u) =
        (![1, 1, 1, 1, 1, 0, 0, 0, 0, 0] : Fin 10 → ℝ) u) ∧
    (∀ u : Fin 10, (binaryFopProfileEquiv 4).symm u ∈ actionSlice (binaryFopActions 4) 0 0 ↔
      u ∈ ({0, 1, 2, 3, 4} : Finset (Fin 10))) := by
  refine ⟨prod_binaryFopActions 4, fun u ↦ ?_, fun u ↦ ?_⟩
  · have ⟨h0, h1⟩ := pdFopGame_vec_at T R P S 4 u
    fin_cases u <;>
      first
      | (obtain ⟨a, b, c⟩ := h0 (by decide)
         exact ⟨by norm_num at a ⊢; linarith, by norm_num at b ⊢; linarith, c⟩)
      | (obtain ⟨a, b, c⟩ := h1 (by decide)
         exact ⟨by norm_num at a ⊢; linarith, by norm_num at b ⊢; linarith, c⟩)
  · rw [mem_actionSlice_binaryFopActions_zero_zero]
    change u.val < 5 ↔ u ∈ ({0, 1, 2, 3, 4} : Finset (Fin 10)); fin_cases u <;> decide

/-- Sign-discrepancy theorem: if player $0$ in a degree-$d$ binary FOP game $G$ uses the literal
$-\xi_{1,1}$ sign $p_{1,1} = \mu_0 \ell_0(V^c) - \xi_{1,1}$ for any $\mu_0 \in \mathbb{R}$ under
*any* column-random strategy profile $L$ whose `peeMatrix L` is primitive, then the unique
stationary distribution $x^*$ satisfies $\mu_0 \ell_0(E c_i, E c_{-i}, 1) =
2 (\xi_{1,1} \cdot x^*) > 0$, so $\ell_0(E c_i, E c_{-i}, 1) \ne 0$ and `IsZDAvailable` never
holds. -/
theorem errata_sec4_2_minus_xi_sign {d : ℕ} (G : FiniteGame 2 (binaryFopActions d))
    {ℓ₀ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ} {μ₀ : ℝ}
    {L : (τ : Fin 2) → Matrix (Fin (binaryFopActions d τ)) (Fin (∏ m, binaryFopActions d m)) ℝ}
    (hL : ∀ τ, IsColRandomMatrix (L τ)) (hprim : (peeMatrix L).IsPrimitive)
    (hrow : (fun c ↦ L 0 0 c) =
      μ₀ • evalPayoffLinear G ℓ₀ - strategyExtractVec (binaryFopActions d) 0 0) :
    let hκ : NeZero (∏ m, binaryFopActions d m) := ⟨by rw [prod_binaryFopActions]; omega⟩
    let xStar := primitiveStationaryVec (peeMatrix L) (peeMatrix_mem_colStochastic hL) hprim
    0 < strategyExtractVec (binaryFopActions d) 0 0 ⬝ᵥ xStar ∧
    μ₀ * ℓ₀ (Fin.snoc (expectedPayoff G xStar) 1) =
      2 * (strategyExtractVec (binaryFopActions d) 0 0 ⬝ᵥ xStar) ∧
    ℓ₀ (Fin.snoc (expectedPayoff G xStar) 1) ≠ 0 ∧
    ¬ IsZDAvailable G 0 (fun _ ↦ ℓ₀) L := by
  let hκ : NeZero (∏ m, binaryFopActions d m) := ⟨by rw [prod_binaryFopActions]; omega⟩
  have hsto := peeMatrix_mem_colStochastic hL
  let xStar := primitiveStationaryVec (peeMatrix L) hsto hprim
  have hx_prob := isProbDist_primitiveStationaryVec (peeMatrix L) hsto hprim
  have hx_stat := mulVec_primitiveStationaryVec (peeMatrix L) hsto hprim
  have hann := pressDysonDiff_dotProduct_eq_zero hL hx_stat 0 0
  have hdiff : (fun c ↦ L 0 0 c) - strategyExtractVec (binaryFopActions d) 0 0 =
      μ₀ • evalPayoffLinear G ℓ₀ - (2 : ℝ) • strategyExtractVec (binaryFopActions d) 0 0 := by
    rw [hrow]; ext c; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hdiff, sub_dotProduct, smul_dotProduct, smul_dotProduct,
    evalPayoffLinear_dotProduct_of_isProbDist G ℓ₀ hx_prob, smul_eq_mul, smul_eq_mul,
    sub_eq_zero] at hann
  let c₀ := binaryFopEncode d 0 ⟨0, by omega⟩
  have hc₀_val : c₀.val = 0 := by rw [binaryFopEncode_val]; simp
  have hξ_pos : 0 < strategyExtractVec (binaryFopActions d) 0 0 ⬝ᵥ xStar := by
    have hpos_c₀ : 0 < strategyExtractVec (binaryFopActions d) 0 0 c₀ * xStar c₀ := by
      have hξ0 : strategyExtractVec (binaryFopActions d) 0 0 c₀ = 1 := by
        rw [strategyExtractVec_binaryFopActions_zero_zero]; simp [hc₀_val]
      rw [hξ0, one_mul]
      exact primitiveStationaryVec_pos (peeMatrix L) hsto hprim c₀
    exact lt_of_lt_of_le hpos_c₀ <| Finset.single_le_sum
      (fun c _ ↦ mul_nonneg (by rw [strategyExtractVec_apply]; split_ifs <;> norm_num)
        (hx_prob.nonneg c)) (Finset.mem_univ c₀)
  have hℓ_ne : ℓ₀ (Fin.snoc (expectedPayoff G xStar) 1) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hann; linarith
  have hnot_avail : ¬ IsZDAvailable G 0 (fun _ ↦ ℓ₀) L := by
    rw [isZDAvailable_iff]; rintro ⟨Ec, hconv, hrel⟩
    have hEc : Ec = expectedPayoff G xStar := by
      ext m; have ht1 := hconv xStar hx_prob m
      have hev : (fun t : ℕ ↦ expectedPayoff G (peeOrbit L xStar t) m) =
          fun _ ↦ expectedPayoff G xStar m := funext fun t ↦ by
        have horb : peeOrbit L xStar t = xStar := by
          induction t with
          | zero => exact peeOrbit_zero L xStar
          | succ t ih => rw [peeOrbit_succ, ih, hx_stat]
        rw [horb]
      exact tendsto_nhds_unique ht1 (hev ▸ tendsto_const_nhds)
    exact hℓ_ne (hEc ▸ hrel 0)
  exact ⟨hξ_pos, hann, hℓ_ne, hnot_avail⟩

/-- Concrete non-vacuous Prisoner's Dilemma witness for `errata_sec4_2_minus_xi_sign`: for
player $A$ ($\deg(A) = 2$) on Prisoner's Dilemma payoffs $(T, R, P, S) = (6, 4, 2, 1)$ with
$r = 1/2$ and $\mu_0 = 1/7$, the literal $-\xi_{1,1}$ row $p_{1,1} = \mu_0 (V^c_{-A} - r) -
\xi_{1,1}$ lies strictly in $(0, 1)^6$, producing a column-random strategy and primitive PEE
transition matrix under which $E c_{-A} \ne r$ (`¬ IsZDAvailable`). -/
theorem errata_sec4_2_minus_xi_inhabited_witness :
    let G := pdFopGame 6 4 2 1 2
    let ℓ₀ := fopPinningLinear (1 / 2)
    let μ₀ : ℝ := 1 / 7
    let pMinus : Fin (binaryFopActions 2 0 - 1) → Fin (∏ m, binaryFopActions 2 m) → ℝ :=
      fun _ ↦ μ₀ • evalPayoffLinear G ℓ₀ - strategyExtractVec (binaryFopActions 2) 0 0
    let L := binaryFopUniformOppStrategy 2 pMinus
    IsPrisonersDilemmaParam 6 4 2 1 ∧ IsPermissibleZDDesign pMinus ∧
    (∀ τ, IsColRandomMatrix (L τ)) ∧ (peeMatrix L).IsPrimitive ∧
    ¬ IsZDAvailable G 0 (fun _ ↦ ℓ₀) L := by
  intro G ℓ₀ μ₀ pMinus L
  have hpd : IsPrisonersDilemmaParam 6 4 2 1 := by rw [isPrisonersDilemmaParam_iff]; norm_num
  have hIoo : ∀ c : Fin (∏ m, binaryFopActions 2 m), pMinus 0 c ∈ Set.Ioo 0 1 := fun c ↦ by
    obtain ⟨u, rfl⟩ := (binaryFopProfileEquiv 2).symm.surjective c
    obtain ⟨_, hvec, _⟩ := fig1PlayerA_vectors 6 4 2 1
    obtain ⟨_, hv1, hξ⟩ := hvec u
    change (μ₀ * ℓ₀ (Fin.snoc (fun m ↦ G.payoffRowVec m ((binaryFopProfileEquiv 2).symm u)) 1) -
      strategyExtractVec (binaryFopActions 2) 0 0 ((binaryFopProfileEquiv 2).symm u)) ∈ Set.Ioo 0 1
    rw [fopPinningLinear_snoc, hv1, hξ]
    fin_cases u <;> norm_num [μ₀, Set.mem_Ioo]
  obtain ⟨hperm, hcol, hprim⟩ := isColRandom_and_isPrimitive_binaryFopUniformOpp hIoo
  have hrow : (fun c ↦ L 0 0 c) =
      μ₀ • evalPayoffLinear G ℓ₀ - strategyExtractVec (binaryFopActions 2) 0 0 :=
    funext fun c ↦ completeStrategyMatrix_apply_lt pMinus 0 c
  have herr := errata_sec4_2_minus_xi_sign G hcol hprim hrow
  exact ⟨hpd, hperm, hcol, hprim, herr.2.2.2⟩

/-- Repaired $+\xi_{1,1}$ pinning strategy availability for player $A$ ($\deg(A) = 2$) on
$(T, R, P, S) = (5, 3, 1, 0)$ enforcing $E c_{-A} = 4$ with $\mu_0 = -1/50$. -/
theorem fig1PlayerA_pinning_available :
    let d := fig1Graph.degree fig1PlayerA
    let G := pdFopGame 5 3 1 0 d
    let ℓ : Fin (binaryFopActions d 0 - 1) → (Fin 3 → ℝ) →ₗ[ℝ] ℝ := fun _ ↦ fopPinningLinear 4
    let μParam : Fin (binaryFopActions d 0 - 1) → ℝ := fun _ ↦ -1 / 50
    let L := binaryFopUniformOppStrategy d (zdDesignRow G 0 ℓ μParam)
    IsPermissibleZDDesign (zdDesignRow G 0 ℓ μParam) ∧ (∀ τ, IsColRandomMatrix (L τ)) ∧
    IsZDStrategy G 0 (L 0) ∧ (peeMatrix L).IsPrimitive ∧ IsZDAvailable G 0 ℓ L := by
  dsimp only
  rw [fig1Graph_degrees.1, show (4 : ℝ) = 2 * ((2 : ℕ) : ℝ) by norm_num]
  exact (pdFopGame_pinning_available_of_le (d := 2) (by decide) (by decide)).2

/-- Repaired $+\xi_{1,1}$ extortion strategy availability for player $A$ ($\deg(A) = 2$) on
$(T, R, P, S) = (5, 3, 1, 0)$ enforcing $E c_A - \frac{12}{5} = 2 (E c_{-A} - \frac{12}{5})$ with
$\mu_0 = 1/50$. -/
theorem fig1PlayerA_extortion_available :
    let d := fig1Graph.degree fig1PlayerA
    let G := pdFopGame 5 3 1 0 d
    let ℓ : Fin (binaryFopActions d 0 - 1) → (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      fun _ ↦ fopExtortionLinear 2 (12 / 5)
    let μParam : Fin (binaryFopActions d 0 - 1) → ℝ := fun _ ↦ 1 / 50
    let L := binaryFopUniformOppStrategy d (zdDesignRow G 0 ℓ μParam)
    IsPermissibleZDDesign (zdDesignRow G 0 ℓ μParam) ∧ (∀ τ, IsColRandomMatrix (L τ)) ∧
    IsZDStrategy G 0 (L 0) ∧ (peeMatrix L).IsPrimitive ∧ IsZDAvailable G 0 ℓ L := by
  dsimp only
  rw [fig1Graph_degrees.1, show (12 / 5 : ℝ) = 6 / 5 * ((2 : ℕ) : ℝ) by norm_num]
  exact (pdFopGame_extortion_available_of_le (d := 2) (by decide) (by decide)).2.2

/-- Repaired $+\xi_{1,1}$ pinning strategy availability for player $B$ ($\deg(B) = 3$) on
$(T, R, P, S) = (5, 3, 1, 0)$ enforcing $E c_{-B} = 6$ with $\mu_0 = -1/50$. -/
theorem fig1PlayerB_pinning_available :
    let d := fig1Graph.degree fig1PlayerB
    let G := pdFopGame 5 3 1 0 d
    let ℓ : Fin (binaryFopActions d 0 - 1) → (Fin 3 → ℝ) →ₗ[ℝ] ℝ := fun _ ↦ fopPinningLinear 6
    let μParam : Fin (binaryFopActions d 0 - 1) → ℝ := fun _ ↦ -1 / 50
    let L := binaryFopUniformOppStrategy d (zdDesignRow G 0 ℓ μParam)
    IsPermissibleZDDesign (zdDesignRow G 0 ℓ μParam) ∧ (∀ τ, IsColRandomMatrix (L τ)) ∧
    IsZDStrategy G 0 (L 0) ∧ (peeMatrix L).IsPrimitive ∧ IsZDAvailable G 0 ℓ L := by
  dsimp only
  rw [fig1Graph_degrees.2.1, show (6 : ℝ) = 2 * ((3 : ℕ) : ℝ) by norm_num]
  exact (pdFopGame_pinning_available_of_le (d := 3) (by decide) (by decide)).2

/-- Repaired $+\xi_{1,1}$ extortion strategy availability for player $B$ ($\deg(B) = 3$) on
$(T, R, P, S) = (5, 3, 1, 0)$ enforcing $E c_B - \frac{18}{5} = 2 (E c_{-B} - \frac{18}{5})$ with
$\mu_0 = 1/50$. -/
theorem fig1PlayerB_extortion_available :
    let d := fig1Graph.degree fig1PlayerB
    let G := pdFopGame 5 3 1 0 d
    let ℓ : Fin (binaryFopActions d 0 - 1) → (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      fun _ ↦ fopExtortionLinear 2 (18 / 5)
    let μParam : Fin (binaryFopActions d 0 - 1) → ℝ := fun _ ↦ 1 / 50
    let L := binaryFopUniformOppStrategy d (zdDesignRow G 0 ℓ μParam)
    IsPermissibleZDDesign (zdDesignRow G 0 ℓ μParam) ∧ (∀ τ, IsColRandomMatrix (L τ)) ∧
    IsZDStrategy G 0 (L 0) ∧ (peeMatrix L).IsPrimitive ∧ IsZDAvailable G 0 ℓ L := by
  dsimp only
  rw [fig1Graph_degrees.2.1, show (18 / 5 : ℝ) = 6 / 5 * ((3 : ℕ) : ℝ) by norm_num]
  exact (pdFopGame_extortion_available_of_le (d := 3) (by decide) (by decide)).2.2

/-- Repaired $+\xi_{1,1}$ pinning strategy availability for player $C$ ($\deg(C) = 4$) on
$(T, R, P, S) = (5, 3, 1, 0)$ enforcing $E c_{-C} = 8$ with $\mu_0 = -1/50$. -/
theorem fig1PlayerC_pinning_available :
    let d := fig1Graph.degree fig1PlayerC
    let G := pdFopGame 5 3 1 0 d
    let ℓ : Fin (binaryFopActions d 0 - 1) → (Fin 3 → ℝ) →ₗ[ℝ] ℝ := fun _ ↦ fopPinningLinear 8
    let μParam : Fin (binaryFopActions d 0 - 1) → ℝ := fun _ ↦ -1 / 50
    let L := binaryFopUniformOppStrategy d (zdDesignRow G 0 ℓ μParam)
    IsPermissibleZDDesign (zdDesignRow G 0 ℓ μParam) ∧ (∀ τ, IsColRandomMatrix (L τ)) ∧
    IsZDStrategy G 0 (L 0) ∧ (peeMatrix L).IsPrimitive ∧ IsZDAvailable G 0 ℓ L := by
  dsimp only
  rw [fig1Graph_degrees.2.2.1, show (8 : ℝ) = 2 * ((4 : ℕ) : ℝ) by norm_num]
  exact (pdFopGame_pinning_available_of_le (d := 4) (by decide) (by decide)).2

/-- Repaired $+\xi_{1,1}$ extortion strategy availability for player $C$ ($\deg(C) = 4$) on
$(T, R, P, S) = (5, 3, 1, 0)$ enforcing $E c_C - \frac{24}{5} = 2 (E c_{-C} - \frac{24}{5})$ with
$\mu_0 = 1/50$. -/
theorem fig1PlayerC_extortion_available :
    let d := fig1Graph.degree fig1PlayerC
    let G := pdFopGame 5 3 1 0 d
    let ℓ : Fin (binaryFopActions d 0 - 1) → (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      fun _ ↦ fopExtortionLinear 2 (24 / 5)
    let μParam : Fin (binaryFopActions d 0 - 1) → ℝ := fun _ ↦ 1 / 50
    let L := binaryFopUniformOppStrategy d (zdDesignRow G 0 ℓ μParam)
    IsPermissibleZDDesign (zdDesignRow G 0 ℓ μParam) ∧ (∀ τ, IsColRandomMatrix (L τ)) ∧
    IsZDStrategy G 0 (L 0) ∧ (peeMatrix L).IsPrimitive ∧ IsZDAvailable G 0 ℓ L := by
  dsimp only
  rw [fig1Graph_degrees.2.2.1, show (24 / 5 : ℝ) = 6 / 5 * ((4 : ℕ) : ℝ) by norm_num]
  exact (pdFopGame_extortion_available_of_le (d := 4) (by decide) (by decide)).2.2

/-! ### 5. Cycle ring networks of arbitrary size and slope-$1/2$ permissibility obstruction -/

/-- Networked repeated Prisoner's Dilemma on a circular ring `SimpleGraph.cycleGraph (n + 3)` of
$n + 3 \ge 3$ players with uniform stochastically valid neighborhood rule. -/
noncomputable def cycleRingNRG (n : ℕ) (T R P S : ℝ) : NetworkedRepeatedGame (Fin (n + 3)) 2 where
  graph := SimpleGraph.cycleGraph (n + 3)
  baseGame := prisonersDilemmaSymGame T R P S
  updateRule _ _ _ := 1 / 2
/-- `cycleRingNRG n T R P S` satisfies `IsValidNeighborhoodRule` for every $n \in \mathbb{N}$. -/
theorem cycleRingNRG_isValidNeighborhoodRule (n : ℕ) (T R P S : ℝ) :
    (cycleRingNRG n T R P S).IsValidNeighborhoodRule := fun _ _ ↦ by
  rw [ProbabilityTheory.isProbDist_iff]
  exact ⟨fun _ ↦ by dsimp [cycleRingNRG]; norm_num, by simp [cycleRingNRG]⟩

/-- Ring-size-independent FOP reduction on `SimpleGraph.cycleGraph (n + 3)`: for every $n \in
\mathbb{N}$ and every player $i \in \mathrm{Fin}(n + 3)$, $\deg(i) = 2$, $|S_{-i}| = 3$, $\kappa =
6$, and the FOP game `pdFopGame T R P S ((SimpleGraph.cycleGraph (n + 3)).degree i)` coincides with
`pdFopGame T R P S 2` with payoff vectors $(2R, R+S, 2S, 2T, T+P, 2P)$,
$(2R, R+T, 2T, 2S, S+P, 2P)$, and $\xi_{1,1} = (1, 1, 1, 0, 0, 0)$. -/
theorem cycleGraph_fop_reduction (n : ℕ) (i : Fin (n + 3)) (T R P S : ℝ) :
    (SimpleGraph.cycleGraph (n + 3)).degree i = 2 ∧
    Fintype.card (FopStrategy 2 ((SimpleGraph.cycleGraph (n + 3)).degree i)) = 3 ∧
    (∏ m : Fin 2, binaryFopActions ((SimpleGraph.cycleGraph (n + 3)).degree i) m) = 6 ∧
    (∀ u : Fin 6,
      (pdFopGame T R P S 2).payoffRowVec 0 ((binaryFopProfileEquiv 2).symm u) =
        (![2 * R, R + S, 2 * S, 2 * T, T + P, 2 * P] : Fin 6 → ℝ) u ∧
      (pdFopGame T R P S 2).payoffRowVec 1 ((binaryFopProfileEquiv 2).symm u) =
        (![2 * R, R + T, 2 * T, 2 * S, S + P, 2 * P] : Fin 6 → ℝ) u ∧
      strategyExtractVec (binaryFopActions 2) 0 0 ((binaryFopProfileEquiv 2).symm u) =
        (![1, 1, 1, 0, 0, 0] : Fin 6 → ℝ) u) := by
  have hdeg : (SimpleGraph.cycleGraph (n + 3)).degree i = 2 :=
    SimpleGraph.cycleGraph_degree_three_le
  exact ⟨hdeg, by rw [hdeg, card_fopStrategy_two], by rw [hdeg, prod_binaryFopActions],
    (fig1PlayerA_vectors T R P S).2.1⟩

/-- Algebraic orthogonality relation for the repaired $+\xi_{1,1}$ slope-$1/2$ formula
$p_{1,1} = \mu_0 [(V^c_i - r \mathbf{1}_6) - \frac{1}{2}(V^c_{-i} - r \mathbf{1}_6)] + \xi_{1,1}$
($\mu_0 \ne 0$): any vector $x^*$ summing to $1$ with $(p_{1,1} - \xi_{1,1}) \cdot x^* = 0$
satisfies $E c_i - r = \frac{1}{2} (E c_{-i} - r)$. -/
theorem cycle_slope_half_algebraic_relation (T R P S r : ℝ) {μ₀ : ℝ} (hμ₀ : μ₀ ≠ 0)
    {xStar : Fin (∏ m, binaryFopActions 2 m) → ℝ} (hsum : ∑ c, xStar c = 1)
    (horth : (zdSingleRow (pdFopGame T R P S 2) 0 0 (fopExtortionLinear (1 / 2) r) μ₀ -
      strategyExtractVec (binaryFopActions 2) 0 0) ⬝ᵥ xStar = 0) :
    expectedPayoff (pdFopGame T R P S 2) xStar 0 - r =
      (1 / 2) * (expectedPayoff (pdFopGame T R P S 2) xStar 1 - r) := by
  rw [zdSingleRow_sub_strategyExtractVec, smul_dotProduct, evalPayoffLinear_dotProduct,
    hsum, fopExtortionLinear_snoc, smul_eq_mul, mul_eq_zero] at horth
  linarith [horth.resolve_left hμ₀]

/-- Press–Dyson / Hilbe–Nowak–Sigmund permissibility obstruction on the degree-2 cycle ring FOP
game: for *any* Prisoner's Dilemma parameters $S < P < R < T$, there exist no baseline $r \in
\mathbb{R}$ and nonzero scaling $\mu_0 \ne 0$ for which `zdDesignRow` with slope $1/2$
($(E c_i - r) - \frac{1}{2}(E c_{-i} - r) = 0$) is permissible in $[0, 1]^6$. -/
theorem not_isPermissibleZDDesign_cycle_slope_half {T R P S : ℝ}
    (hPD : IsPrisonersDilemmaParam T R P S) (r : ℝ) {μ₀ : ℝ} (hμ₀ : μ₀ ≠ 0) :
    ¬ IsPermissibleZDDesign
      (zdDesignRow (pdFopGame T R P S 2) 0
        (fun _ ↦ fopExtortionLinear (1 / 2) r) (fun _ ↦ μ₀)) := by
  rw [isPrisonersDilemmaParam_iff] at hPD
  obtain ⟨hSP, hPR, hRT⟩ := hPD
  rw [isPermissibleZDDesign_iff]
  rintro ⟨hent, -⟩
  obtain ⟨_, hvec, _⟩ := fig1PlayerA_vectors T R P S
  have eval_at : ∀ u : Fin 6,
      zdDesignRow (pdFopGame T R P S 2) 0 (fun _ ↦ fopExtortionLinear (1 / 2) r)
        (fun _ ↦ μ₀) 0 ((binaryFopProfileEquiv 2).symm u) =
        μ₀ * (((pdFopGame T R P S 2).payoffRowVec 0 ((binaryFopProfileEquiv 2).symm u) - r) -
          (1 / 2) * ((pdFopGame T R P S 2).payoffRowVec 1
            ((binaryFopProfileEquiv 2).symm u) - r)) +
          strategyExtractVec (binaryFopActions 2) 0 0 ((binaryFopProfileEquiv 2).symm u) := by
    intro u
    rw [zdDesignRow_eq_zdSingleRow, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      evalPayoffLinear_apply, fopExtortionLinear_snoc]
    rfl
  have h0_ub := (hent 0 ((binaryFopProfileEquiv 2).symm 0)).2
  rw [eval_at 0, (hvec 0).1, (hvec 0).2.1, (hvec 0).2.2] at h0_ub
  have h3_lb := (hent 0 ((binaryFopProfileEquiv 2).symm 3)).1
  rw [eval_at 3, (hvec 3).1, (hvec 3).2.1, (hvec 3).2.2] at h3_lb
  have h5_lb := (hent 0 ((binaryFopProfileEquiv 2).symm 5)).1
  rw [eval_at 5, (hvec 5).1, (hvec 5).2.1, (hvec 5).2.2] at h5_lb
  norm_num at h0_ub h3_lb h5_lb
  rcases lt_trichotomy μ₀ 0 with hneg | rfl | hpos
  · nlinarith
  · exact hμ₀ rfl
  · nlinarith

/-- Positive resolution on `SimpleGraph.cycleGraph (n + 3)`: for every ring size $n + 3 \ge 3$ and
every player $i \in \mathrm{Fin}(n + 3)$, extortion with slope $\ell = 2 > 1$ on Prisoner's Dilemma
payoffs $(T, R, P, S) = (5, 3, 1, 0)$ yields a permissible, primitive, and unconditionally
available ZD strategy. -/
theorem cycleGraph_extortion_available (n : ℕ) (i : Fin (n + 3)) :
    let d := (SimpleGraph.cycleGraph (n + 3)).degree i
    let G := pdFopGame 5 3 1 0 d
    let ℓ : Fin (binaryFopActions d 0 - 1) → (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      fun _ ↦ fopExtortionLinear 2 (6 / 5 * (d : ℝ))
    let μParam : Fin (binaryFopActions d 0 - 1) → ℝ := fun _ ↦ 1 / 50
    let L := binaryFopUniformOppStrategy d (zdDesignRow G 0 ℓ μParam)
    d = 2 ∧ IsPermissibleZDDesign (zdDesignRow G 0 ℓ μParam) ∧ (∀ τ, IsColRandomMatrix (L τ)) ∧
    IsZDStrategy G 0 (L 0) ∧ (peeMatrix L).IsPrimitive ∧ IsZDAvailable G 0 ℓ L := by
  have hd : (SimpleGraph.cycleGraph (n + 3)).degree i = 2 :=
    SimpleGraph.cycleGraph_degree_three_le
  obtain ⟨_, _, h1, h2, h3, h4, h5⟩ := pdFopGame_extortion_available_of_le
    (d := (SimpleGraph.cycleGraph (n + 3)).degree i) (by omega) (by omega)
  exact ⟨hd, h1, h2, h3, h4, h5⟩

end Papers.arxiv_2311_07124
