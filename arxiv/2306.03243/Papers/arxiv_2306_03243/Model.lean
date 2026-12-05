module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazanin Hasheminejad, Pouria Ramazi,
   "Equilibration of Coordinating Imitation and Best-Response Dynamics", arXiv:2306.03243 (v1),
   https://arxiv.org/abs/2306.03243v1, DOI: https://doi.org/10.1109/LCSYS.2023.3292049. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card
public import PaperLib.Combinatorics.DistanceSpectrum.Starlike
public import PaperLib.Optimization.GameTheory.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Coordinating Imitation and Best-Response Dynamics: Model and Core API

This file formalizes the network game-theoretic model, opponent-coordination payoff condition,
accumulated neighbor utilities, imitation and myopic best-response update rules, asynchronous
trajectories, equilibrium and persistence notions, eventual periodicity, and sparse-tree graph
predicate (`IsSparseTree`) using canonical `SimpleGraph.IsBranchVertex` and `SimpleGraph.IsStarlike`
from `arXiv:2306.03243v1`.

## Main declarations

- `Strategy`, `UpdateRule`: the two strategies ($\mathtt{A}, \mathtt{B}$) and two update rules.
- `IsCoordinatingPayoff`, `utility`, `neighborStrategyCount`: opponent-coordination payoffs and
  accumulated neighbor utilities with affine characterizations.
- `ImitatorPrefers`, `updateAgent`, `step`, `trajectory`: asynchronous coordinating imitation
  and best-response dynamics, including a bridge to `GameTheory.IsBestResponse`.
- `IsEquilibrium`, `IsPersistent`, `Equilibrates`, `IsEventuallyPeriodic`: dynamical properties.
- `IsSparseTree`: sparse-tree network class on `SimpleGraph` built on `SimpleGraph.IsBranchVertex`
  and `SimpleGraph.IsStarlike`.

## Source correspondence

Formalizes Section 2 (`sec_model`), Section 3 graph definitions (`main.tex:231-234,437`), and
Definition `def_eventuallyPeriodicActivationSequence` (`main.tex:452-461`) of
`arXiv:2306.03243v1`.

## Formalization Notes

None in the declarations of this file.
-/

public section

namespace Papers.arxiv_2306_03243

/-- The two binary strategies $\mathtt{A}$ and $\mathtt{B}$ available to each agent. -/
inductive Strategy : Type
  /-- Strategy $\mathtt{A}$. -/
  | A
  /-- Strategy $\mathtt{B}$. -/
  | B
  deriving DecidableEq, Repr

/-- The opposite of a binary strategy. -/
@[expose] def Strategy.other : Strategy → Strategy
  | .A => .B
  | .B => .A

/-- Finiteness of the two-element strategy type. -/
instance instFintypeStrategy : Fintype Strategy where
  elems := {.A, .B}
  complete s := by cases s <;> simp

@[simp] theorem Strategy.other_A : Strategy.A.other = .B := rfl
@[simp] theorem Strategy.other_B : Strategy.B.other = .A := rfl

@[simp] theorem Strategy.other_other (s : Strategy) : s.other.other = s := by
  cases s <;> rfl

@[simp] theorem Strategy.other_ne (s : Strategy) : s.other ≠ s := by
  cases s <;> decide

@[simp] theorem Strategy.ne_other (s : Strategy) : s ≠ s.other := by
  cases s <;> decide

theorem Strategy.other_injective : Function.Injective Strategy.other := by
  intro s t h
  have := congrArg Strategy.other h
  simpa using this

theorem Strategy.eq_or_eq_other (s t : Strategy) : t = s ∨ t = s.other := by
  cases s <;> cases t <;> simp

theorem Strategy.ne_iff_eq_other {s t : Strategy} : t ≠ s ↔ t = s.other := by
  cases s <;> cases t <;> simp

theorem Strategy.other_eq_iff {s t : Strategy} : s.other = t ↔ s = t.other := by
  cases s <;> cases t <;> simp

theorem Strategy.card_eq_two : Fintype.card Strategy = 2 := by
  decide

/-- Conjugating a payoff matrix by swapping strategies $\mathtt{A}$ and $\mathtt{B}$. -/
@[expose] def Strategy.swapMatrix (π : Matrix Strategy Strategy ℝ) :
    Matrix Strategy Strategy ℝ :=
  fun s t ↦ π s.other t.other

theorem Strategy.swapMatrix_def (π : Matrix Strategy Strategy ℝ) :
    Strategy.swapMatrix π = fun s t ↦ π s.other t.other :=
  rfl

@[simp] theorem Strategy.swapMatrix_apply (π : Matrix Strategy Strategy ℝ) (s t : Strategy) :
    Strategy.swapMatrix π s t = π s.other t.other :=
  rfl

@[simp] theorem Strategy.swapMatrix_swapMatrix (π : Matrix Strategy Strategy ℝ) :
    Strategy.swapMatrix (Strategy.swapMatrix π) = π := by
  ext s t
  simp

/-- The update rule followed by an agent: either imitation or myopic best-response. -/
inductive UpdateRule : Type
  /-- Imitator: copies the strategy of its highest-earning neighbor. -/
  | imitator
  /-- Best-responder: maximizes its own utility against its neighbors' current strategies. -/
  | bestResponder
  deriving DecidableEq, Repr

/-- Finiteness of the two-element update-rule type. -/
instance instFintypeUpdateRule : Fintype UpdateRule where
  elems := {.imitator, .bestResponder}
  complete r := by cases r <;> simp

/-- A $2 \times 2$ payoff matrix satisfies the opponent-coordination condition
$\min\{R, P\} > \max\{T, S\}$. -/
def IsCoordinatingPayoff (π : Matrix Strategy Strategy ℝ) : Prop :=
  max (π .B .A) (π .A .B) < min (π .A .A) (π .B .B)

theorem isCoordinatingPayoff_def (π : Matrix Strategy Strategy ℝ) :
    IsCoordinatingPayoff π = (max (π .B .A) (π .A .B) < min (π .A .A) (π .B .B)) :=
  propext Iff.rfl

@[simp] theorem isCoordinatingPayoff_iff {π : Matrix Strategy Strategy ℝ} :
    IsCoordinatingPayoff π ↔ max (π .B .A) (π .A .B) < min (π .A .A) (π .B .B) :=
  Iff.rfl

theorem IsCoordinatingPayoff.lt_diag {π : Matrix Strategy Strategy ℝ}
    (hπ : IsCoordinatingPayoff π) (s : Strategy) :
    π s s.other < π s s := by
  have h : max (π .B .A) (π .A .B) < min (π .A .A) (π .B .B) := hπ
  cases s
  · exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le h (min_le_left _ _))
  · exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le h (min_le_right _ _))

theorem IsCoordinatingPayoff.lt_diag_other {π : Matrix Strategy Strategy ℝ}
    (hπ : IsCoordinatingPayoff π) (s : Strategy) :
    π s.other s < π s s := by
  have h : max (π .B .A) (π .A .B) < min (π .A .A) (π .B .B) := hπ
  cases s
  · exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le h (min_le_left _ _))
  · exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le h (min_le_right _ _))

theorem IsCoordinatingPayoff.swapMatrix {π : Matrix Strategy Strategy ℝ}
    (hπ : IsCoordinatingPayoff π) : IsCoordinatingPayoff (Strategy.swapMatrix π) := by
  rw [isCoordinatingPayoff_iff] at hπ ⊢
  simpa [max_comm, min_comm] using hπ

/-- The accumulated utility $u_i(\bm{x}) = \sum_{j \in \mathcal{N}_i} \bm{\pi}^i_{x_i, x_j}$
of agent $i$ at strategy profile $x$. -/
noncomputable def utility {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (i : V) (x : V → Strategy) : ℝ :=
  ∑ j ∈ @Finset.filter V (G.Adj i) (Classical.decPred _) Finset.univ, π i (x i) (x j)

theorem utility_eq_sum_neighborFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : V → Matrix Strategy Strategy ℝ) (i : V) (x : V → Strategy) :
    utility G π i x = ∑ j ∈ G.neighborFinset i, π i (x i) (x j) := by
  unfold utility
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext j
  simp [SimpleGraph.mem_neighborFinset]

/-- The number of neighbors of agent $i$ currently playing strategy $s$. -/
noncomputable def neighborStrategyCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x : V → Strategy) (i : V) (s : Strategy) : ℕ :=
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  ((G.neighborFinset i).filter fun j ↦ x j = s).card

theorem neighborStrategyCount_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → Strategy) (i : V) (s : Strategy) :
    neighborStrategyCount G x i s = ((G.neighborFinset i).filter fun j ↦ x j = s).card := by
  unfold neighborStrategyCount
  refine congrArg Finset.card ?_
  ext j
  simp [SimpleGraph.mem_neighborFinset]

theorem neighborStrategyCount_add_other {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x : V → Strategy) (i : V) (s : Strategy) :
    neighborStrategyCount G x i s + neighborStrategyCount G x i s.other =
      (G.neighborSet i).ncard := by
  classical
  rw [neighborStrategyCount_eq_card_filter, neighborStrategyCount_eq_card_filter]
  have hcard : (G.neighborSet i).ncard = (G.neighborFinset i).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    exact (G.coe_neighborFinset i).symm
  rw [hcard]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := G.neighborFinset i) (p := fun j ↦ x j = s)
  have hfilt : ((G.neighborFinset i).filter fun j ↦ x j = s.other) =
      ((G.neighborFinset i).filter fun j ↦ ¬ x j = s) := by
    ext j
    simp [Strategy.ne_iff_eq_other]
  rw [hfilt]
  exact hpart

theorem neighborStrategyCount_le_ncard {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x : V → Strategy) (i : V) (s : Strategy) :
    neighborStrategyCount G x i s ≤ (G.neighborSet i).ncard := by
  linarith [neighborStrategyCount_add_other G x i s]

theorem neighborStrategyCount_congr {V : Type*} [Fintype V] (G : SimpleGraph V)
    {x y : V → Strategy} {i : V} {s : Strategy} (h : ∀ j, G.Adj i j → x j = y j) :
    neighborStrategyCount G x i s = neighborStrategyCount G y i s := by
  classical
  rw [neighborStrategyCount_eq_card_filter, neighborStrategyCount_eq_card_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  exact ⟨fun ⟨hadj, hx⟩ ↦ ⟨hadj, h j hadj ▸ hx⟩, fun ⟨hadj, hy⟩ ↦ ⟨hadj, (h j hadj).symm ▸ hy⟩⟩

theorem neighborStrategyCount_update_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : V → Strategy) (i : V) (t s : Strategy) :
    neighborStrategyCount G (Function.update x i t) i s = neighborStrategyCount G x i s := by
  refine neighborStrategyCount_congr G fun j hadj ↦ ?_
  exact Function.update_of_ne (G.ne_of_adj hadj).symm t x

theorem utility_congr {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) {i : V} {x y : V → Strategy}
    (hi : x i = y i) (hn : ∀ j, G.Adj i j → x j = y j) :
    utility G π i x = utility G π i y := by
  classical
  rw [utility_eq_sum_neighborFinset, utility_eq_sum_neighborFinset]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hi, hn j ((G.mem_neighborFinset i j).mp hj)]

theorem utility_eq_affine {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (i : V) (x : V → Strategy) :
    utility G π i x =
      (neighborStrategyCount G x i (x i) : ℝ) * π i (x i) (x i) +
      (neighborStrategyCount G x i (x i).other : ℝ) * π i (x i) (x i).other := by
  classical
  rw [utility_eq_sum_neighborFinset, neighborStrategyCount_eq_card_filter,
    neighborStrategyCount_eq_card_filter]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (G.neighborFinset i)
    (fun j ↦ x j = x i) (fun j ↦ π i (x i) (x j))).symm
  rw [hsplit]
  have h1 : ∑ j ∈ (G.neighborFinset i).filter (fun j ↦ x j = x i), π i (x i) (x j) =
      (((G.neighborFinset i).filter (fun j ↦ x j = x i)).card : ℝ) * π i (x i) (x i) := by
    rw [Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2])]
    simp
  have h2 : ∑ j ∈ (G.neighborFinset i).filter (fun j ↦ ¬ x j = x i), π i (x i) (x j) =
      (((G.neighborFinset i).filter (fun j ↦ x j = (x i).other)).card : ℝ) *
        π i (x i) (x i).other := by
    have hfilt : (G.neighborFinset i).filter (fun j ↦ ¬ x j = x i) =
        (G.neighborFinset i).filter (fun j ↦ x j = (x i).other) := by
      ext j
      simp [Strategy.ne_iff_eq_other]
    rw [hfilt, Finset.sum_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2])]
    simp
  rw [h1, h2]

theorem utility_le_utility_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    {π : V → Matrix Strategy Strategy ℝ} {i : V} (hπ : IsCoordinatingPayoff (π i))
    {x y : V → Strategy} (hxy : x i = y i) :
    utility G π i x ≤ utility G π i y ↔
      neighborStrategyCount G x i (x i) ≤ neighborStrategyCount G y i (y i) := by
  rw [utility_eq_affine, utility_eq_affine, ← hxy]
  have hsum_x : (neighborStrategyCount G x i (x i) : ℝ) +
      (neighborStrategyCount G x i (x i).other : ℝ) = ((G.neighborSet i).ncard : ℝ) := by
    exact_mod_cast neighborStrategyCount_add_other G x i (x i)
  have hsum_y : (neighborStrategyCount G y i (x i) : ℝ) +
      (neighborStrategyCount G y i (x i).other : ℝ) = ((G.neighborSet i).ncard : ℝ) := by
    exact_mod_cast neighborStrategyCount_add_other G y i (x i)
  have hlt : 0 < π i (x i) (x i) - π i (x i) (x i).other := by
    linarith [hπ.lt_diag (x i)]
  have hdiff :
      ((neighborStrategyCount G y i (x i) : ℝ) * π i (x i) (x i) +
        (neighborStrategyCount G y i (x i).other : ℝ) * π i (x i) (x i).other) -
      ((neighborStrategyCount G x i (x i) : ℝ) * π i (x i) (x i) +
        (neighborStrategyCount G x i (x i).other : ℝ) * π i (x i) (x i).other) =
      ((neighborStrategyCount G y i (x i) : ℝ) - (neighborStrategyCount G x i (x i) : ℝ)) *
        (π i (x i) (x i) - π i (x i) (x i).other) := by
    have hoy : (neighborStrategyCount G y i (x i).other : ℝ) -
        (neighborStrategyCount G x i (x i).other : ℝ) =
        -((neighborStrategyCount G y i (x i) : ℝ) - (neighborStrategyCount G x i (x i) : ℝ)) := by
      linarith
    calc
      ((neighborStrategyCount G y i (x i) : ℝ) * π i (x i) (x i) +
          (neighborStrategyCount G y i (x i).other : ℝ) * π i (x i) (x i).other) -
          ((neighborStrategyCount G x i (x i) : ℝ) * π i (x i) (x i) +
          (neighborStrategyCount G x i (x i).other : ℝ) * π i (x i) (x i).other)
        = ((neighborStrategyCount G y i (x i) : ℝ) - (neighborStrategyCount G x i (x i) : ℝ)) *
            π i (x i) (x i) +
          ((neighborStrategyCount G y i (x i).other : ℝ) -
            (neighborStrategyCount G x i (x i).other : ℝ)) * π i (x i) (x i).other := by ring
      _ = ((neighborStrategyCount G y i (x i) : ℝ) - (neighborStrategyCount G x i (x i) : ℝ)) *
            π i (x i) (x i) +
          -((neighborStrategyCount G y i (x i) : ℝ) - (neighborStrategyCount G x i (x i) : ℝ)) *
            π i (x i) (x i).other := by rw [hoy]
      _ = ((neighborStrategyCount G y i (x i) : ℝ) - (neighborStrategyCount G x i (x i) : ℝ)) *
            (π i (x i) (x i) - π i (x i) (x i).other) := by ring
  constructor
  · intro hle
    have hmul : 0 ≤ ((neighborStrategyCount G y i (x i) : ℝ) -
        (neighborStrategyCount G x i (x i) : ℝ)) *
        (π i (x i) (x i) - π i (x i) (x i).other) := by linarith
    have hsub : 0 ≤ (neighborStrategyCount G y i (x i) : ℝ) -
        (neighborStrategyCount G x i (x i) : ℝ) := nonneg_of_mul_nonneg_left hmul hlt
    have hleR : (neighborStrategyCount G x i (x i) : ℝ) ≤
        (neighborStrategyCount G y i (x i) : ℝ) := by linarith
    exact_mod_cast hleR
  · intro hle
    have hleR : (neighborStrategyCount G x i (x i) : ℝ) ≤
        (neighborStrategyCount G y i (x i) : ℝ) := by exact_mod_cast hle
    have hmul : 0 ≤ ((neighborStrategyCount G y i (x i) : ℝ) -
        (neighborStrategyCount G x i (x i) : ℝ)) *
        (π i (x i) (x i) - π i (x i) (x i).other) :=
      mul_nonneg (by linarith) hlt.le
    linarith

theorem utility_lt_utility_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    {π : V → Matrix Strategy Strategy ℝ} {i : V} (hπ : IsCoordinatingPayoff (π i))
    {x y : V → Strategy} (hxy : x i = y i) :
    utility G π i x < utility G π i y ↔
      neighborStrategyCount G x i (x i) < neighborStrategyCount G y i (y i) := by
  rw [← not_le, utility_le_utility_iff G hπ hxy.symm, not_le]

/-- At an agent $v$ of degree at most $2$, if $v$ plays $s$ in both states $x$ and $y$, and a
neighbor $w$ of $v$ plays $s.\mathrm{other}$ in $x$ and $s$ in $y$, then
$u_v(x) \le u_v(y)$. -/
theorem utility_le_of_deg_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    {π : V → Matrix Strategy Strategy ℝ} {v w : V} (hπ : IsCoordinatingPayoff (π v))
    (hdeg : (G.neighborSet v).ncard ≤ 2) (hadj : G.Adj v w)
    {x y : V → Strategy} {s : Strategy}
    (hxv : x v = s) (hyv : y v = s) (hxw : x w = s.other) (hyw : y w = s) :
    utility G π v x ≤ utility G π v y := by
  classical
  rw [utility_le_utility_iff G hπ (hxv.trans hyv.symm), hxv, hyv]
  rw [neighborStrategyCount_eq_card_filter, neighborStrategyCount_eq_card_filter]
  have hw_mem : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hadj
  have h1 : 1 ≤ ((G.neighborFinset v).filter fun j ↦ y j = s).card :=
    Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw_mem, hyw⟩⟩
  have h2 : ((G.neighborFinset v).filter fun j ↦ x j = s).card ≤ 1 := by
    have hsub : (G.neighborFinset v).filter (fun j ↦ x j = s) ⊆
        (G.neighborFinset v).erase w := by
      intro j hj
      rw [Finset.mem_filter] at hj
      refine Finset.mem_erase.mpr ⟨?_, hj.1⟩
      intro hEq
      subst hEq
      exact Strategy.other_ne s (hxw.symm.trans hj.2)
    have hcard_er : ((G.neighborFinset v).erase w).card = (G.neighborFinset v).card - 1 :=
      Finset.card_erase_of_mem hw_mem
    have hdeg' : (G.neighborFinset v).card ≤ 2 := by
      rw [← Set.ncard_coe_finset]
      simpa [SimpleGraph.coe_neighborFinset] using hdeg
    have := Finset.card_le_card hsub
    omega
  omega

/-- Predicate expressing that strategy $s$ uniquely maximizes neighbor utility for agent $i$:
some neighbor playing $s$ earns strictly more than every neighbor playing $s.\mathrm{other}$. -/
def ImitatorPrefers {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (i : V) (x : V → Strategy) (s : Strategy) : Prop :=
  ∃ j, G.Adj i j ∧ x j = s ∧
    ∀ k, G.Adj i k → x k = s.other → utility G π k x < utility G π j x

theorem imitatorPrefers_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (i : V) (x : V → Strategy) (s : Strategy) :
    ImitatorPrefers G π i x s =
      (∃ j, G.Adj i j ∧ x j = s ∧
        ∀ k, G.Adj i k → x k = s.other → utility G π k x < utility G π j x) :=
  propext Iff.rfl

@[simp] theorem imitatorPrefers_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    {π : V → Matrix Strategy Strategy ℝ} {i : V} {x : V → Strategy} {s : Strategy} :
    ImitatorPrefers G π i x s ↔
      ∃ j, G.Adj i j ∧ x j = s ∧
        ∀ k, G.Adj i k → x k = s.other → utility G π k x < utility G π j x :=
  Iff.rfl

/-- Characterization of `ImitatorPrefers` in terms of the maximum neighbor utility
$\max_{j \in \mathcal{N}_i} u_j(\bm{x})$: all maximum-earning neighbors play strategy $s$. -/
theorem imitatorPrefers_iff_argmax {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : V → Matrix Strategy Strategy ℝ) (i : V) (x : V → Strategy)
    (s : Strategy) (hne : (G.neighborFinset i).Nonempty) :
    ImitatorPrefers G π i x s ↔
      ∀ k ∈ G.neighborFinset i,
        utility G π k x = (G.neighborFinset i).sup' hne (fun j ↦ utility G π j x) → x k = s := by
  let M := (G.neighborFinset i).sup' hne (fun j ↦ utility G π j x)
  obtain ⟨m, hm_mem, hm_eq⟩ := Finset.exists_mem_eq_sup' hne (fun j ↦ utility G π j x)
  constructor
  · rintro ⟨j, hj_adj, hj_s, hgt⟩ k hk_mem hk_max
    by_contra hk_ne
    have hk_oth : x k = s.other := Strategy.ne_iff_eq_other.mp hk_ne
    have hlt := hgt k ((G.mem_neighborFinset i k).mp hk_mem) hk_oth
    have hj_le : utility G π j x ≤ M :=
      Finset.le_sup' (f := fun v ↦ utility G π v x) ((G.mem_neighborFinset i j).mpr hj_adj)
    linarith
  · intro hall
    refine ⟨m, (G.mem_neighborFinset i m).mp hm_mem, hall m hm_mem hm_eq.symm, ?_⟩
    intro k hk_adj hk_oth
    have hk_mem : k ∈ G.neighborFinset i := (G.mem_neighborFinset i k).mpr hk_adj
    have hk_le : utility G π k x ≤ M :=
      Finset.le_sup' (f := fun v ↦ utility G π v x) hk_mem
    have hk_ne_M : utility G π k x ≠ M := by
      intro hEq
      exact Strategy.other_ne s (hk_oth.symm.trans (hall k hk_mem hEq))
    rw [← hm_eq]
    exact lt_of_le_of_ne hk_le hk_ne_M

/-- The strategy chosen by agent $i$ when active at strategy profile $x$ under its update rule,
staying with $x_i$ in case of a tie. -/
noncomputable def updateAgent {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) (i : V)
    (x : V → Strategy) : Strategy :=
  match rule i with
  | .bestResponder =>
    let _ : DecidableEq V := Classical.decEq V
    if utility G π i x < utility G π i (Function.update x i (x i).other) then (x i).other else x i
  | .imitator =>
    let _ : Decidable (ImitatorPrefers G π i x (x i).other) := Classical.propDecidable _
    if ImitatorPrefers G π i x (x i).other then (x i).other else x i

theorem updateAgent_bestResponder_ne_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule)
    {i : V} (hr : rule i = .bestResponder) (x : V → Strategy) :
    updateAgent G π rule i x ≠ x i ↔
      utility G π i x < utility G π i (Function.update x i (x i).other) := by
  have hcongr :
      utility G π i (@Function.update V (fun _ ↦ Strategy) (Classical.decEq V) x i (x i).other) =
      utility G π i (Function.update x i (x i).other) := by
    refine utility_congr G π ?_ ?_
    · rw [@Function.update_self V (fun _ ↦ Strategy) (Classical.decEq V), Function.update_self]
    · intro j hadj
      have hne : j ≠ i := (G.ne_of_adj hadj).symm
      rw [@Function.update_of_ne V (fun _ ↦ Strategy) (Classical.decEq V) j i hne (x i).other x,
        Function.update_of_ne hne]
  unfold updateAgent
  simp only [hr]
  rw [hcongr]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ Strategy.other_ne (x i)⟩
  · exact ⟨fun hne ↦ absurd rfl hne, fun hlt ↦ absurd hlt h⟩

theorem updateAgent_bestResponder_eq_self_iff_isBestResponse {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (π : V → Matrix Strategy Strategy ℝ)
    (rule : V → UpdateRule) {i : V} (hr : rule i = .bestResponder) (x : V → Strategy) :
    updateAgent G π rule i x = x i ↔
      GameTheory.IsBestResponse (utility G π) i x (x i) := by
  rw [← not_iff_not, ← ne_eq, updateAgent_bestResponder_ne_iff G π rule hr x,
    GameTheory.isBestResponse_iff]
  push Not
  constructor
  · intro hlt
    exact ⟨(x i).other, by simpa [Function.update_eq_self] using hlt⟩
  · rintro ⟨z, hz⟩
    rcases Strategy.eq_or_eq_other (x i) z with rfl | rfl
    · exact absurd hz (lt_irrefl _)
    · simpa [Function.update_eq_self] using hz

theorem updateAgent_imitator_ne_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule)
    {i : V} (hr : rule i = .imitator) (x : V → Strategy) :
    updateAgent G π rule i x ≠ x i ↔ ImitatorPrefers G π i x (x i).other := by
  unfold updateAgent
  simp only [hr]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ Strategy.other_ne (x i)⟩
  · exact ⟨fun hne ↦ absurd rfl hne, fun hp ↦ absurd hp h⟩

theorem updateAgent_eq_other_iff_ne {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) (i : V) (x : V → Strategy) :
    updateAgent G π rule i x = (x i).other ↔ updateAgent G π rule i x ≠ x i :=
  Strategy.ne_iff_eq_other.symm

theorem utility_update_other_sub_self_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : V → Matrix Strategy Strategy ℝ) (i : V) (x : V → Strategy) :
    utility G π i (Function.update x i (x i).other) - utility G π i x =
      (neighborStrategyCount G x i (x i).other : ℝ) *
        (π i (x i).other (x i).other - π i (x i) (x i).other) -
      (neighborStrategyCount G x i (x i) : ℝ) *
        (π i (x i) (x i) - π i (x i).other (x i)) := by
  rw [utility_eq_affine G π i (Function.update x i (x i).other), utility_eq_affine G π i x]
  simp only [Function.update_self, Strategy.other_other, neighborStrategyCount_update_self]
  ring

/-- A best-responder's strict preference to switch from $s$ to $s.\mathrm{other}$ is monotone
in the number of $s.\mathrm{other}$-playing neighbors. -/
theorem bestResponder_switch_of_neighborCount_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    {π : V → Matrix Strategy Strategy ℝ} {rule : V → UpdateRule} {i : V}
    (hπ : IsCoordinatingPayoff (π i)) (hr : rule i = .bestResponder)
    {x y : V → Strategy} {s : Strategy}
    (hxi : x i = s) (hyi : y i = s)
    (hxsw : updateAgent G π rule i x ≠ x i)
    (hcnt : neighborStrategyCount G x i s.other ≤ neighborStrategyCount G y i s.other) :
    updateAgent G π rule i y ≠ y i := by
  classical
  rw [updateAgent_bestResponder_ne_iff G π rule hr] at hxsw ⊢
  have hsub_x := utility_update_other_sub_self_eq G π i x
  have hsub_y := utility_update_other_sub_self_eq G π i y
  rw [hxi] at hsub_x hxsw
  rw [hyi] at hsub_y ⊢
  have hsum_x : (neighborStrategyCount G x i s : ℝ) +
      (neighborStrategyCount G x i s.other : ℝ) = ((G.neighborSet i).ncard : ℝ) := by
    exact_mod_cast neighborStrategyCount_add_other G x i s
  have hsum_y : (neighborStrategyCount G y i s : ℝ) +
      (neighborStrategyCount G y i s.other : ℝ) = ((G.neighborSet i).ncard : ℝ) := by
    exact_mod_cast neighborStrategyCount_add_other G y i s
  have h1 : 0 < π i s.other s.other - π i s s.other := by
    have := hπ.lt_diag_other s.other
    rw [Strategy.other_other] at this
    linarith
  have h2 : 0 < π i s s - π i s.other s := by
    linarith [hπ.lt_diag_other s]
  have hcntR : (neighborStrategyCount G x i s.other : ℝ) ≤
      (neighborStrategyCount G y i s.other : ℝ) := by exact_mod_cast hcnt
  have hcntS : (neighborStrategyCount G y i s : ℝ) ≤
      (neighborStrategyCount G x i s : ℝ) := by linarith
  have hm1 : (neighborStrategyCount G x i s.other : ℝ) * (π i s.other s.other - π i s s.other) ≤
      (neighborStrategyCount G y i s.other : ℝ) * (π i s.other s.other - π i s s.other) :=
    mul_le_mul_of_nonneg_right hcntR h1.le
  have hm2 : (neighborStrategyCount G y i s : ℝ) * (π i s s - π i s.other s) ≤
      (neighborStrategyCount G x i s : ℝ) * (π i s s - π i s.other s) :=
    mul_le_mul_of_nonneg_right hcntS h2.le
  linarith

/-- A best-responder cannot strictly prefer switching to $s.\mathrm{other}$ at $x$ and also
strictly prefer switching to $s$ at $y$ when $y$ has at most as many $s$-playing neighbors as
$x$. -/
theorem not_bestResponder_opposite_switch {V : Type*} [Fintype V] (G : SimpleGraph V)
    {π : V → Matrix Strategy Strategy ℝ} {rule : V → UpdateRule} {i : V}
    (hπ : IsCoordinatingPayoff (π i)) (hr : rule i = .bestResponder)
    {x y : V → Strategy} {s : Strategy}
    (hxi : x i = s) (hyi : y i = s.other)
    (hxsw : updateAgent G π rule i x ≠ x i)
    (hysw : updateAgent G π rule i y ≠ y i) :
    neighborStrategyCount G x i s < neighborStrategyCount G y i s := by
  classical
  rw [updateAgent_bestResponder_ne_iff G π rule hr] at hxsw hysw
  have hsub_x := utility_update_other_sub_self_eq G π i x
  have hsub_y := utility_update_other_sub_self_eq G π i y
  rw [hxi] at hsub_x hxsw
  rw [hyi, Strategy.other_other] at hsub_y hysw
  have hsum_x : (neighborStrategyCount G x i s : ℝ) +
      (neighborStrategyCount G x i s.other : ℝ) = ((G.neighborSet i).ncard : ℝ) := by
    exact_mod_cast neighborStrategyCount_add_other G x i s
  have hsum_y : (neighborStrategyCount G y i s : ℝ) +
      (neighborStrategyCount G y i s.other : ℝ) = ((G.neighborSet i).ncard : ℝ) := by
    exact_mod_cast neighborStrategyCount_add_other G y i s
  have h1 : 0 < π i s.other s.other - π i s s.other := by
    have := hπ.lt_diag_other s.other
    rw [Strategy.other_other] at this
    linarith
  have h2 : 0 < π i s s - π i s.other s := by
    linarith [hπ.lt_diag_other s]
  by_contra hle
  push Not at hle
  have hleR : (neighborStrategyCount G y i s : ℝ) ≤
      (neighborStrategyCount G x i s : ℝ) := by exact_mod_cast hle
  have hleO : (neighborStrategyCount G x i s.other : ℝ) ≤
      (neighborStrategyCount G y i s.other : ℝ) := by linarith
  have hm1 : (neighborStrategyCount G x i s.other : ℝ) * (π i s.other s.other - π i s s.other) ≤
      (neighborStrategyCount G y i s.other : ℝ) * (π i s.other s.other - π i s s.other) :=
    mul_le_mul_of_nonneg_right hleO h1.le
  have hm2 : (neighborStrategyCount G y i s : ℝ) * (π i s s - π i s.other s) ≤
      (neighborStrategyCount G x i s : ℝ) * (π i s s - π i s.other s) :=
    mul_le_mul_of_nonneg_right hleR h2.le
  linarith

/-- Any agent that switches strategies under a coordinating payoff matrix must have at least one
neighbor currently playing the opposite strategy. -/
theorem exists_adj_eq_other_of_updateAgent_ne {V : Type*} [Fintype V] (G : SimpleGraph V)
    {π : V → Matrix Strategy Strategy ℝ} {rule : V → UpdateRule} {i : V}
    (hπ : IsCoordinatingPayoff (π i)) {x : V → Strategy}
    (hsw : updateAgent G π rule i x ≠ x i) :
    ∃ j, G.Adj i j ∧ x j = (x i).other := by
  classical
  cases hr : rule i with
  | imitator =>
    rw [updateAgent_imitator_ne_iff G π rule hr] at hsw
    obtain ⟨j, hadj, hxj, _⟩ := hsw
    exact ⟨j, hadj, hxj⟩
  | bestResponder =>
    rw [updateAgent_bestResponder_ne_iff G π rule hr] at hsw
    have hsub := utility_update_other_sub_self_eq G π i x
    have h2 : 0 < π i (x i) (x i) - π i (x i).other (x i) := by
      linarith [hπ.lt_diag_other (x i)]
    have hpos : 0 < neighborStrategyCount G x i (x i).other := by
      by_contra hzero
      push Not at hzero
      have hz : neighborStrategyCount G x i (x i).other = 0 := Nat.eq_zero_of_le_zero hzero
      have hnonneg : 0 ≤ (neighborStrategyCount G x i (x i) : ℝ) *
          (π i (x i) (x i) - π i (x i).other (x i)) := by
        positivity
      rw [hz, Nat.cast_zero, zero_mul, zero_sub] at hsub
      linarith
    rw [neighborStrategyCount_eq_card_filter, Finset.card_pos] at hpos
    obtain ⟨j, hj⟩ := hpos
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hj
    exact ⟨j, hj.1, hj.2⟩

/-- An agent whose neighbors all play the same strategy as itself does not switch strategies. -/
theorem updateAgent_eq_self_of_forall_adj_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    {π : V → Matrix Strategy Strategy ℝ} {rule : V → UpdateRule} {i : V}
    (hπ : IsCoordinatingPayoff (π i)) {x : V → Strategy}
    (hall : ∀ j, G.Adj i j → x j = x i) :
    updateAgent G π rule i x = x i := by
  by_contra hne
  obtain ⟨j, hadj, hxj⟩ := exists_adj_eq_other_of_updateAgent_ne G hπ hne
  exact Strategy.other_ne (x i) (hxj.symm.trans (hall j hadj))

/-- One asynchronous step in which only agent $i$ updates its strategy. -/
noncomputable def step {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) (i : V)
    (x : V → Strategy) : V → Strategy :=
  let _ : DecidableEq V := Classical.decEq V
  Function.update x i (updateAgent G π rule i x)

@[simp] theorem step_self {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) (i : V) (x : V → Strategy) :
    step G π rule i x i = updateAgent G π rule i x := by
  unfold step
  simp

@[simp] theorem step_of_ne {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) {i j : V} (h : j ≠ i)
    (x : V → Strategy) :
    step G π rule i x j = x j := by
  unfold step
  simp [h]

theorem step_eq_self_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) (i : V) (x : V → Strategy) :
    step G π rule i x = x ↔ updateAgent G π rule i x = x i := by
  constructor
  · intro h
    simpa using congrFun h i
  · intro h
    funext j
    by_cases hij : j = i
    · subst hij; simp [h]
    · simp [hij]

/-- The state trajectory $\bm{x}(t)$ governed by activation sequence $a$ from initial state
$x_0$. -/
@[expose] noncomputable def trajectory {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) (a : ℕ → V)
    (x₀ : V → Strategy) : ℕ → (V → Strategy)
  | 0 => x₀
  | t + 1 => step G π rule (a t) (trajectory G π rule a x₀ t)

@[simp] theorem trajectory_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) (a : ℕ → V)
    (x₀ : V → Strategy) :
    trajectory G π rule a x₀ 0 = x₀ :=
  rfl

@[simp] theorem trajectory_succ {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) (a : ℕ → V)
    (x₀ : V → Strategy) (t : ℕ) :
    trajectory G π rule a x₀ (t + 1) = step G π rule (a t) (trajectory G π rule a x₀ t) :=
  rfl

theorem trajectory_succ_of_ne {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) (a : ℕ → V)
    (x₀ : V → Strategy) (t : ℕ) {j : V} (hj : j ≠ a t) :
    trajectory G π rule a x₀ (t + 1) j = trajectory G π rule a x₀ t j := by
  simp [hj]

theorem trajectory_succ_self {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) (a : ℕ → V)
    (x₀ : V → Strategy) (t : ℕ) :
    trajectory G π rule a x₀ (t + 1) (a t) =
      updateAgent G π rule (a t) (trajectory G π rule a x₀ t) := by
  simp

theorem eq_active_of_trajectory_succ_ne {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) (a : ℕ → V)
    (x₀ : V → Strategy) {t : ℕ} {j : V}
    (hne : trajectory G π rule a x₀ (t + 1) j ≠ trajectory G π rule a x₀ t j) :
    j = a t := by
  by_contra h
  exact hne (trajectory_succ_of_ne G π rule a x₀ t h)

theorem trajectory_add {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) (a : ℕ → V)
    (x₀ : V → Strategy) (m n : ℕ) :
    trajectory G π rule a x₀ (m + n) =
      trajectory G π rule (fun k ↦ a (m + k)) (trajectory G π rule a x₀ m) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, trajectory_succ, trajectory_succ, ih]

theorem trajectory_congr_prefix {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) {a b : ℕ → V}
    (x₀ : V → Strategy) {n : ℕ} (h : ∀ t < n, a t = b t) :
    trajectory G π rule a x₀ n = trajectory G π rule b x₀ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trajectory_succ, trajectory_succ, h n (Nat.lt_succ_self n),
      ih (fun t ht ↦ h t (Nat.lt_succ_of_lt ht))]

/-- A strategy profile $x^*$ is an equilibrium if under every activation sequence, starting from
$x^*$ leaves the state fixed at $x^*$ for all $t \ge 0$. -/
def IsEquilibrium {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) (x : V → Strategy) : Prop :=
  ∀ (a : ℕ → V) (t : ℕ), trajectory G π rule a x t = x

theorem isEquilibrium_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) (x : V → Strategy) :
    IsEquilibrium G π rule x =
      (∀ (a : ℕ → V) (t : ℕ), trajectory G π rule a x t = x) :=
  propext Iff.rfl

theorem isEquilibrium_iff_forall_updateAgent_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) (x : V → Strategy) :
    IsEquilibrium G π rule x ↔ ∀ i : V, updateAgent G π rule i x = x i := by
  constructor
  · intro heq i
    have h1 := heq (fun _ ↦ i) 1
    simpa [step_eq_self_iff] using h1
  · intro hall a t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [trajectory_succ, ih, (step_eq_self_iff G π rule (a t) x).mpr (hall (a t))]

theorem IsEquilibrium.trajectory_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {π : V → Matrix Strategy Strategy ℝ} {rule : V → UpdateRule} {a : ℕ → V}
    {x₀ : V → Strategy} {T : ℕ}
    (h : IsEquilibrium G π rule (trajectory G π rule a x₀ T)) {t : ℕ} (ht : T ≤ t) :
    trajectory G π rule a x₀ t = trajectory G π rule a x₀ T := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [trajectory_add]
  exact h (fun m ↦ a (T + m)) k

theorem isEquilibrium_const {V : Type*} [Fintype V] (G : SimpleGraph V)
    {π : V → Matrix Strategy Strategy ℝ} (rule : V → UpdateRule)
    (hπ : ∀ i, IsCoordinatingPayoff (π i)) (s : Strategy) :
    IsEquilibrium G π rule (fun _ ↦ s) := by
  rw [isEquilibrium_iff_forall_updateAgent_eq]
  intro i
  exact updateAgent_eq_self_of_forall_adj_eq G (hπ i) (fun _ _ ↦ rfl)

/-- An activation sequence is persistent if every agent becomes active infinitely many times. -/
def IsPersistent {V : Type*} (a : ℕ → V) : Prop :=
  ∀ i : V, ∀ t : ℕ, ∃ t' ≥ t, a t' = i

theorem isPersistent_def {V : Type*} (a : ℕ → V) :
    IsPersistent a = (∀ i : V, ∀ t : ℕ, ∃ t' ≥ t, a t' = i) :=
  propext Iff.rfl

@[simp] theorem isPersistent_iff {V : Type*} {a : ℕ → V} :
    IsPersistent a ↔ ∀ i : V, ∀ t : ℕ, ∃ t' ≥ t, a t' = i :=
  Iff.rfl

theorem isPersistent_iff_infinite {V : Type*} {a : ℕ → V} :
    IsPersistent a ↔ ∀ i : V, {t : ℕ | a t = i}.Infinite := by
  simp only [isPersistent_iff, Set.infinite_iff_exists_gt, Set.mem_ofPred_eq]
  constructor
  · intro h i t
    obtain ⟨t', ht', heq⟩ := h i (t + 1)
    exact ⟨t', heq, by omega⟩
  · intro h i t
    obtain ⟨t', heq, ht'⟩ := h i t
    exact ⟨t', by omega, heq⟩

/-- A network equilibrates under the coordinating best-response and imitation dynamics if from
every initial strategy profile and under every persistent activation sequence, the trajectory
reaches an equilibrium state in finite time. -/
def Equilibrates {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) : Prop :=
  ∀ (x₀ : V → Strategy) (a : ℕ → V),
    IsPersistent a → ∃ T : ℕ, IsEquilibrium G π rule (trajectory G π rule a x₀ T)

theorem equilibrates_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) :
    Equilibrates G π rule =
      (∀ (x₀ : V → Strategy) (a : ℕ → V),
        IsPersistent a → ∃ T : ℕ, IsEquilibrium G π rule (trajectory G π rule a x₀ T)) :=
  propext Iff.rfl

theorem exists_isEquilibrium_iff_eventually_const {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) {a : ℕ → V}
    (ha : IsPersistent a) (x₀ : V → Strategy) :
    (∃ T : ℕ, IsEquilibrium G π rule (trajectory G π rule a x₀ T)) ↔
      (∃ T : ℕ, ∀ t ≥ T, trajectory G π rule a x₀ t = trajectory G π rule a x₀ T) := by
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨T, fun t ht ↦ hT.trajectory_eq ht⟩
  · rintro ⟨T, hT⟩
    refine ⟨T, ?_⟩
    rw [isEquilibrium_iff_forall_updateAgent_eq]
    intro i
    obtain ⟨t', ht', hat'⟩ := ha i T
    have hstep : trajectory G π rule a x₀ (t' + 1) = trajectory G π rule a x₀ T :=
      hT (t' + 1) (by omega)
    have hcur : trajectory G π rule a x₀ t' = trajectory G π rule a x₀ T := hT t' ht'
    have hfun := congrFun hstep i
    rw [trajectory_succ, hat', hcur, step_self] at hfun
    exact hfun

/-- The dynamics are eventually periodic under activation sequence $a$ from initial state $x_0$
if both $a$ and the state trajectory repeat with some positive period $T > 0$ after some finite
time $t_0$. -/
def IsEventuallyPeriodic {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) (a : ℕ → V)
    (x₀ : V → Strategy) : Prop :=
  ∃ T > 0, ∃ t₀ : ℕ, ∀ t : ℕ,
    a (t₀ + t + T) = a (t₀ + t) ∧
      trajectory G π rule a x₀ (t₀ + t + T) = trajectory G π rule a x₀ (t₀ + t)

theorem isEventuallyPeriodic_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) (a : ℕ → V)
    (x₀ : V → Strategy) :
    IsEventuallyPeriodic G π rule a x₀ =
      (∃ T > 0, ∃ t₀ : ℕ, ∀ t : ℕ,
        a (t₀ + t + T) = a (t₀ + t) ∧
          trajectory G π rule a x₀ (t₀ + t + T) = trajectory G π rule a x₀ (t₀ + t)) :=
  propext Iff.rfl

theorem isBranchVertex_iff_two_lt_ncard {V : Type*} {G : SimpleGraph V} {v : V}
    (hfin : (G.neighborSet v).Finite) :
    G.IsBranchVertex v ↔ 2 < (G.neighborSet v).ncard := by
  rw [SimpleGraph.isBranchVertex_iff, Set.two_lt_ncard_iff hfin]
  rfl

/-- A sparse tree is a tree in which every pair of distinct branch vertices (`> 2` neighbors)
has graph distance strictly greater than $2$. -/
def IsSparseTree {V : Type*} (G : SimpleGraph V) : Prop :=
  G.IsTree ∧ ∀ u v, u ≠ v → G.IsBranchVertex u → G.IsBranchVertex v → 2 < G.dist u v

theorem isSparseTree_def {V : Type*} (G : SimpleGraph V) :
    IsSparseTree G =
      (G.IsTree ∧ ∀ u v, u ≠ v → G.IsBranchVertex u → G.IsBranchVertex v → 2 < G.dist u v) :=
  propext Iff.rfl

theorem isStarlike_isSparseTree {V : Type*} {G : SimpleGraph V} (h : G.IsStarlike) :
    IsSparseTree G := by
  rw [SimpleGraph.isStarlike_iff] at h
  exact ⟨h.1, fun u v hne hu hv ↦ absurd (h.2 hu hv) hne⟩

end Papers.arxiv_2306_03243
