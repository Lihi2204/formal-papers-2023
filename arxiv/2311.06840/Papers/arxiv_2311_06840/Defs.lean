module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Mazaheri, Siddharth Jain, Matthew
   Cook, Jehoshua Bruck, "Omitted Labels Induce Nontransitive Paradoxes in Causality",
   arXiv:2311.06840 (v4), https://arxiv.org/abs/2311.06840. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Expert Graphs, Ranking Graphs, and Linear Ordering Graphs

Core definitions and elementary properties for situational expert graphs, aggregate expert graphs,
ranking graphs, and linear ordering graphs (LOGs) on finite label alphabets `Fin n`, built on
Mathlib's canonical `Convexity.StdSimplex ℝ (Fin n)`, `Equiv.Perm (Fin n)`, `convexHull ℝ`,
and `intrinsicInterior ℝ`.

## Main declarations

- `OrderedPair`, `UpperPair`, `upperToOrdered`, `swapOrderedPair`: distinct ordered pairs
  `(i, j)` (`i ≠ j`) and canonical upper-triangular pairs `(i, j)` (`i < j`).
- `mkStdSimplex`, `PosSimplex`: canonical probability distributions in
  `Convexity.StdSimplex ℝ (Fin n)` and strictly positive categorical distributions.
- `closedSoftRanking`, `closedSoftRankingGraph`: literal closed-simplex Definition 4 ratio
  $p_i / (p_i + p_j)$ on `Convexity.StdSimplex ℝ (Fin n)`.
- `situationalOpinion`, `situationalOpinion_mem_Ioo`, `situationalOpinion_flip`,
  `situationalExpertGraph`: pairwise conditional preferences $f_u(y^{(i)}, y^{(j)}) =
  p_u^{(i)} / (p_u^{(i)} + p_u^{(j)})$ and situational expert graphs $G_u^{\vec{p}}$.
- `aggregateOpinion`, `expertGraph`, `expertGraphSet`, `IsExpertGraph`: convex combinations
  $G_d^{\vec{P}} = \sum_{u \in \mathcal{U}} d(u) G_u^{\vec{p}}$ over finite state alphabets.
- `rankingGraph`, `linearOrderingGraph`, `linearOrderingPolytope`, `openLinearOrderingPolytope`,
  `upperRankingGraph`, `upperLinearOrderingPolytope`, `openUpperLinearOrderingPolytope`: ranking
  graphs $H_r$, linear ordering graphs $H_w$, and the linear ordering polytope and its interior.

## Source correspondence

Formalizes the definitions and basic properties of Section 4.2 (Definitions 1–6 and Observation 1)
of `arXiv:2311.06840v4`, excluding diagonal pairs `(y, y)` in accordance with the
$n(n-1)$-dimensional
vector formulation of Theorem 7; see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2311_06840

public section

/-- Distinct ordered pairs `(i, j)` on `Fin n`, indexing directed edges of complete irreflexive
preference graphs. -/
@[nolint defsWithUnderscore]
abbrev OrderedPair (n : ℕ) : Type :=
  {e : Fin n × Fin n // e.1 ≠ e.2}

/-- Strictly ordered pairs `(i, j)` with `i < j` on `Fin n`, providing a minimal coordinate
chart for skew-symmetric pairwise probability graphs with `f(i, j) + f(j, i) = 1`. -/
@[nolint defsWithUnderscore]
abbrev UpperPair (n : ℕ) : Type :=
  {e : Fin n × Fin n // e.1 < e.2}

/-- Embeds an upper-triangular pair `(i, j)` (`i < j`) as a distinct ordered pair `(i, j)`. -/
@[nolint defsWithUnderscore]
def upperToOrdered {n : ℕ} (e : UpperPair n) : OrderedPair n :=
  ⟨e.1, ne_of_lt e.2⟩

@[simp]
theorem upperToOrdered_val {n : ℕ} (e : UpperPair n) : (upperToOrdered e).1 = e.1 := by
  unfold upperToOrdered; rfl

@[simp]
theorem upperToOrdered_mk {n : ℕ} (e : OrderedPair n) (h : e.1.1 < e.1.2) :
    upperToOrdered ⟨e.1, h⟩ = e := by
  ext <;> rfl

/-- Reverses the endpoints of a distinct ordered pair `(i, j)`. -/
@[nolint defsWithUnderscore]
def swapOrderedPair {n : ℕ} (e : OrderedPair n) : OrderedPair n :=
  ⟨(e.1.2, e.1.1), e.2.symm⟩

theorem swapOrderedPair_val {n : ℕ} (e : OrderedPair n) :
    (swapOrderedPair e).1 = (e.1.2, e.1.1) := by
  unfold swapOrderedPair; rfl

@[simp]
theorem swapOrderedPair_eq {n : ℕ} (e : OrderedPair n) :
    swapOrderedPair e = ⟨(e.1.2, e.1.1), e.2.symm⟩ := by
  ext <;> rfl

theorem swapOrderedPair_swapOrderedPair {n : ℕ} (e : OrderedPair n) :
    swapOrderedPair (swapOrderedPair e) = e := by
  ext <;> simp

/-- Constructs a `Convexity.StdSimplex ℝ ι` from a nonnegative weight function summing to `1`
on a finite index type `ι`. -/
@[nolint defsWithUnderscore]
noncomputable def mkStdSimplex {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) : Convexity.StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg := fun i => hw0 i
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact hw1

@[simp]
theorem mkStdSimplex_weights_apply {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (i : ι) :
    (mkStdSimplex w hw0 hw1).weights i = w i := by
  unfold mkStdSimplex; rfl

/-- Strictly positive categorical probability distributions on `Fin n`, encoding strict positivity
($\vec{p}_u \succ 0$ with $\vec{p}_u \in \triangle^n$) for soft rankings (Definition 4). -/
@[nolint defsWithUnderscore]
abbrev PosSimplex (n : ℕ) : Type :=
  {p : Convexity.StdSimplex ℝ (Fin n) // ∀ i : Fin n, 0 < p.weights i}

/-- Positivity of every coordinate of a `PosSimplex n`. -/
theorem posSimplex_pos {n : ℕ} (p : PosSimplex n) (i : Fin n) : 0 < p.1.weights i :=
  p.2 i

/-- Nonnegativity of every coordinate of a `PosSimplex n`. -/
theorem posSimplex_nonneg {n : ℕ} (p : PosSimplex n) (i : Fin n) : 0 ≤ p.1.weights i :=
  le_of_lt (p.2 i)

/-- Total probability mass `∑ i, p.weights i = 1` for a `PosSimplex n`. -/
theorem posSimplex_sum_eq_one {n : ℕ} (p : PosSimplex n) : ∑ i : Fin n, p.1.weights i = 1 :=
  Convexity.StdSimplex.total_of_fintype p.1

/-- Pairwise conditional ratio $B(y^{(i)}, y^{(j)}) = p_i / (p_i + p_j)$ for an arbitrary
categorical distribution `p : Convexity.StdSimplex ℝ (Fin n)` on the closed simplex $\triangle^n$
(Definition 4, `arxiv.tex:305-310`). When $p_i = p_j = 0$, Lean totalizes `0 / 0 = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def closedSoftRanking {n : ℕ} (p : Convexity.StdSimplex ℝ (Fin n))
    (i j : Fin n) : ℝ :=
  p.weights i / (p.weights i + p.weights j)

theorem closedSoftRanking_def {n : ℕ} (p : Convexity.StdSimplex ℝ (Fin n)) (i j : Fin n) :
    closedSoftRanking p i j = p.weights i / (p.weights i + p.weights j) := by
  unfold closedSoftRanking; rfl

theorem closedSoftRanking_mem_Icc {n : ℕ} (p : Convexity.StdSimplex ℝ (Fin n)) (i j : Fin n) :
    closedSoftRanking p i j ∈ Set.Icc (0 : ℝ) 1 := by
  have hi : 0 ≤ p.weights i := Convexity.StdSimplex.weights_nonneg i
  have hj : 0 ≤ p.weights j := Convexity.StdSimplex.weights_nonneg j
  refine ⟨div_nonneg hi (by linarith), ?_⟩
  by_cases h0 : p.weights i + p.weights j = 0
  · simp [closedSoftRanking_def, h0]
  · have hpos : 0 < p.weights i + p.weights j := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    rw [closedSoftRanking_def, div_le_one hpos]
    linarith

theorem closedSoftRanking_flip {n : ℕ} (p : Convexity.StdSimplex ℝ (Fin n)) {i j : Fin n}
    (hne : p.weights i + p.weights j ≠ 0) :
    closedSoftRanking p i j = 1 - closedSoftRanking p j i := by
  have hne' : p.weights j + p.weights i ≠ 0 := by rwa [add_comm]
  simp only [closedSoftRanking_def]
  field_simp [hne, hne']
  ring

/-- Pairwise conditional opinion $f_u(y^{(i)}, y^{(j)}) = p_u^{(i)} / (p_u^{(i)} + p_u^{(j)})$
given a positive categorical distribution `p : PosSimplex n`. -/
@[nolint defsWithUnderscore]
noncomputable def situationalOpinion {n : ℕ} (p : PosSimplex n) (i j : Fin n) : ℝ :=
  p.1.weights i / (p.1.weights i + p.1.weights j)

theorem situationalOpinion_def {n : ℕ} (p : PosSimplex n) (i j : Fin n) :
    situationalOpinion p i j = p.1.weights i / (p.1.weights i + p.1.weights j) := by
  unfold situationalOpinion; rfl

theorem closedSoftRanking_posSimplex {n : ℕ} (p : PosSimplex n) :
    closedSoftRanking p.1 = situationalOpinion p := by
  ext i j
  simp [closedSoftRanking_def, situationalOpinion_def]

/-- Every situational opinion for a strictly positive distribution lies strictly inside `(0, 1)`. -/
theorem situationalOpinion_mem_Ioo {n : ℕ} (p : PosSimplex n) (i j : Fin n) :
    situationalOpinion p i j ∈ Set.Ioo (0 : ℝ) 1 := by
  have hi : 0 < p.1.weights i := p.2 i
  have hj : 0 < p.1.weights j := p.2 j
  refine ⟨div_pos hi (by linarith), ?_⟩
  rw [situationalOpinion_def, div_lt_one (by linarith)]
  linarith

/-- Edge-flipping symmetry:
$f_u(y^{(i)}, y^{(j)}) = 1 - f_u(y^{(j)}, y^{(i)})$. -/
theorem situationalOpinion_flip {n : ℕ} (p : PosSimplex n) (i j : Fin n) :
    situationalOpinion p i j = 1 - situationalOpinion p j i := by
  have hi : 0 < p.1.weights i := p.2 i
  have hj : 0 < p.1.weights j := p.2 j
  have hne : p.1.weights i + p.1.weights j ≠ 0 := by linarith
  have hne' : p.1.weights j + p.1.weights i ≠ 0 := by linarith
  simp only [situationalOpinion_def]
  field_simp [hne, hne']
  ring

/-- The edge-weight vector on `OrderedPair n` generated by a closed-simplex distribution
`p : Convexity.StdSimplex ℝ (Fin n)`. -/
@[nolint defsWithUnderscore]
noncomputable def closedSoftRankingGraph {n : ℕ} (p : Convexity.StdSimplex ℝ (Fin n)) :
    OrderedPair n → ℝ :=
  fun e => closedSoftRanking p e.1.1 e.1.2

@[simp]
theorem closedSoftRankingGraph_apply {n : ℕ} (p : Convexity.StdSimplex ℝ (Fin n))
    (e : OrderedPair n) :
    closedSoftRankingGraph p e = closedSoftRanking p e.1.1 e.1.2 := by
  unfold closedSoftRankingGraph; rfl

/-- The situational expert graph $G_u^{\vec{p}}$ represented by its edge-weight vector on
`OrderedPair n`. -/
@[nolint defsWithUnderscore]
noncomputable def situationalExpertGraph {n : ℕ} (p : PosSimplex n) : OrderedPair n → ℝ :=
  fun e => situationalOpinion p e.1.1 e.1.2

@[simp]
theorem situationalExpertGraph_apply {n : ℕ} (p : PosSimplex n) (e : OrderedPair n) :
    situationalExpertGraph p e = situationalOpinion p e.1.1 e.1.2 := by
  unfold situationalExpertGraph; rfl

theorem closedSoftRankingGraph_posSimplex {n : ℕ} (p : PosSimplex n) :
    closedSoftRankingGraph p.1 = situationalExpertGraph p := by
  ext e
  simp [closedSoftRankingGraph_apply, situationalExpertGraph_apply, closedSoftRanking_posSimplex]

/-- Restriction of a situational expert graph to upper-triangular pairs `UpperPair n`. -/
@[nolint defsWithUnderscore]
noncomputable def upperSituationalExpertGraph {n : ℕ} (p : PosSimplex n) : UpperPair n → ℝ :=
  fun e => situationalExpertGraph p (upperToOrdered e)

@[simp]
theorem upperSituationalExpertGraph_apply {n : ℕ} (p : PosSimplex n) (e : UpperPair n) :
    upperSituationalExpertGraph p e = situationalOpinion p e.1.1 e.1.2 := by
  unfold upperSituationalExpertGraph; simp

/-- Aggregate expert opinion $f_d(e) = \mathbb{E}_d[f_u(e)] = \sum_{u \in \mathcal{U}} d(u) f_u(e)$
over a finite state alphabet `ι`. -/
@[nolint defsWithUnderscore]
noncomputable def aggregateOpinion {n : ℕ} {ι : Type*} [Fintype ι]
    (d : Convexity.StdSimplex ℝ ι) (P : ι → PosSimplex n) (i j : Fin n) : ℝ :=
  ∑ u : ι, d.weights u * situationalOpinion (P u) i j

theorem aggregateOpinion_def {n : ℕ} {ι : Type*} [Fintype ι]
    (d : Convexity.StdSimplex ℝ ι) (P : ι → PosSimplex n) (i j : Fin n) :
    aggregateOpinion d P i j = ∑ u : ι, d.weights u * situationalOpinion (P u) i j := by
  unfold aggregateOpinion; rfl

/-- Edge-flipping symmetry for aggregate expert opinions:
$f_d(y^{(i)}, y^{(j)}) = 1 - f_d(y^{(j)}, y^{(i)})$. -/
theorem aggregateOpinion_flip {n : ℕ} {ι : Type*} [Fintype ι]
    (d : Convexity.StdSimplex ℝ ι) (P : ι → PosSimplex n) (i j : Fin n) :
    aggregateOpinion d P i j = 1 - aggregateOpinion d P j i := by
  simp only [aggregateOpinion_def]
  have hsum :
      (∑ u : ι, d.weights u * situationalOpinion (P u) i j) +
        (∑ u : ι, d.weights u * situationalOpinion (P u) j i) = 1 := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ u : ι,
        d.weights u * situationalOpinion (P u) i j +
          d.weights u * situationalOpinion (P u) j i = d.weights u := by
      intro u
      rw [situationalOpinion_flip (P u) i j]
      ring
    simp_rw [hterm, Convexity.StdSimplex.total_of_fintype]
  linarith

/-- The aggregate expert graph $G_d^{\vec{P}}$ represented by its edge-weight vector on
`OrderedPair n`. -/
@[nolint defsWithUnderscore]
noncomputable def expertGraph {n : ℕ} {ι : Type*} [Fintype ι]
    (d : Convexity.StdSimplex ℝ ι) (P : ι → PosSimplex n) : OrderedPair n → ℝ :=
  fun e => aggregateOpinion d P e.1.1 e.1.2

@[simp]
theorem expertGraph_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (d : Convexity.StdSimplex ℝ ι) (P : ι → PosSimplex n) (e : OrderedPair n) :
    expertGraph d P e = aggregateOpinion d P e.1.1 e.1.2 := by
  unfold expertGraph; rfl

theorem expertGraph_eq_sum {n : ℕ} {ι : Type*} [Fintype ι]
    (d : Convexity.StdSimplex ℝ ι) (P : ι → PosSimplex n) :
    expertGraph d P = ∑ u : ι, d.weights u • situationalExpertGraph (P u) := by
  ext e
  simp [expertGraph_apply, aggregateOpinion_def, situationalExpertGraph_apply, smul_eq_mul]

/-- Predicate characterizing whether an edge-weight vector `f : OrderedPair n → ℝ` arises as an
expert graph $G_d^{\vec{P}}$ over some finite state alphabet `Fin k`. -/
@[nolint defsWithUnderscore]
def IsExpertGraph (n : ℕ) (f : OrderedPair n → ℝ) : Prop :=
  ∃ (k : ℕ) (d : Convexity.StdSimplex ℝ (Fin k)) (P : Fin k → PosSimplex n),
    expertGraph d P = f

theorem isExpertGraph_iff {n : ℕ} {f : OrderedPair n → ℝ} :
    IsExpertGraph n f ↔
      ∃ (k : ℕ) (d : Convexity.StdSimplex ℝ (Fin k)) (P : Fin k → PosSimplex n),
        expertGraph d P = f := by
  unfold IsExpertGraph; rfl

/-- The set $\mathcal{G}$ of all expert graphs on `Fin n`. -/
@[nolint defsWithUnderscore]
def expertGraphSet (n : ℕ) : Set (OrderedPair n → ℝ) :=
  {f | IsExpertGraph n f}

@[simp]
theorem mem_expertGraphSet_iff {n : ℕ} {f : OrderedPair n → ℝ} :
    f ∈ expertGraphSet n ↔ IsExpertGraph n f := by
  unfold expertGraphSet; rfl

/-- Every expert graph is a convex combination of situational expert graphs, and conversely
every finite convex combination of situational expert graphs is an expert graph. -/
theorem isExpertGraph_iff_mem_convexHull {n : ℕ} {f : OrderedPair n → ℝ} :
    IsExpertGraph n f ↔
      f ∈ convexHull ℝ (Set.range (situationalExpertGraph (n := n))) := by
  constructor
  · rintro ⟨k, d, P, rfl⟩
    rw [expertGraph_eq_sum]
    exact mem_convexHull_of_exists_fintype d.weights (fun u => situationalExpertGraph (P u))
      (fun u => Convexity.StdSimplex.weights_nonneg u)
      (Convexity.StdSimplex.total_of_fintype d)
      (fun u => Set.mem_range_self (P u)) rfl
  · intro hf
    rw [mem_convexHull_iff_exists_fintype] at hf
    rcases hf with ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩
    let e := Fintype.equivFin ι
    let d := mkStdSimplex (fun j : Fin (Fintype.card ι) => w (e.symm j))
      (fun j => hw0 (e.symm j)) (by rw [Equiv.sum_comp e.symm w, hw1])
    choose P hP using fun j : Fin (Fintype.card ι) => hz (e.symm j)
    refine ⟨Fintype.card ι, d, P, ?_⟩
    rw [expertGraph_eq_sum]
    have hsum : ∑ j : Fin (Fintype.card ι), d.weights j • situationalExpertGraph (P j) =
        ∑ j : Fin (Fintype.card ι), w (e.symm j) • z (e.symm j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hP j]
      simp [d]
    rw [hsum, Equiv.sum_comp e.symm (fun i => w i • z i)]

/-- The ranking graph $H_r$ associated with a permutation `σ : Equiv.Perm (Fin n)` (where
`σ k` is the `k`-th ranked candidate, so `a` is preferred over `b` iff `σ.symm a < σ.symm b`). -/
@[nolint defsWithUnderscore]
def rankingGraph {n : ℕ} (σ : Equiv.Perm (Fin n)) : OrderedPair n → ℝ :=
  fun e => if σ.symm e.1.1 < σ.symm e.1.2 then 1 else 0

@[simp]
theorem rankingGraph_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : OrderedPair n) :
    rankingGraph σ e = if σ.symm e.1.1 < σ.symm e.1.2 then 1 else 0 := by
  unfold rankingGraph; rfl

/-- Edge-flipping symmetry for ranking graphs:
$f_r(y^{(i)}, y^{(j)}) = 1 - f_r(y^{(j)}, y^{(i)})$ for `i ≠ j`. -/
theorem rankingGraph_flip {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : OrderedPair n) :
    rankingGraph σ e = 1 - rankingGraph σ (swapOrderedPair e) := by
  simp only [rankingGraph_apply, swapOrderedPair_val]
  have hne : σ.symm e.1.1 ≠ σ.symm e.1.2 := σ.symm.injective.ne e.2
  rcases lt_trichotomy (σ.symm e.1.1) (σ.symm e.1.2) with hlt | heq | hgt
  · have hnot : ¬ σ.symm e.1.2 < σ.symm e.1.1 := not_lt.mpr (le_of_lt hlt)
    simp [hlt, hnot]
  · exact absurd heq hne
  · have hnot : ¬ σ.symm e.1.1 < σ.symm e.1.2 := not_lt.mpr (le_of_lt hgt)
    simp [hgt, hnot]

/-- Restriction of a ranking graph to upper-triangular pairs `UpperPair n`. -/
@[nolint defsWithUnderscore]
def upperRankingGraph {n : ℕ} (σ : Equiv.Perm (Fin n)) : UpperPair n → ℝ :=
  fun e => rankingGraph σ (upperToOrdered e)

@[simp]
theorem upperRankingGraph_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : UpperPair n) :
    upperRankingGraph σ e = if σ.symm e.1.1 < σ.symm e.1.2 then 1 else 0 := by
  unfold upperRankingGraph; simp

/-- The linear ordering graph (LOG) $H_w$ associated with a weight function
`w : Equiv.Perm (Fin n) → ℝ`, defined by $f_w(e) = \sum_{r \in \mathcal{R}} w(r) f_r(e)$. -/
@[nolint defsWithUnderscore]
def linearOrderingGraph {n : ℕ} (w : Equiv.Perm (Fin n) → ℝ) : OrderedPair n → ℝ :=
  ∑ σ : Equiv.Perm (Fin n), w σ • rankingGraph σ

theorem linearOrderingGraph_def {n : ℕ} (w : Equiv.Perm (Fin n) → ℝ) :
    linearOrderingGraph w = ∑ σ : Equiv.Perm (Fin n), w σ • rankingGraph σ := by
  unfold linearOrderingGraph; rfl

@[simp]
theorem linearOrderingGraph_apply {n : ℕ} (w : Equiv.Perm (Fin n) → ℝ) (e : OrderedPair n) :
    linearOrderingGraph w e = ∑ σ : Equiv.Perm (Fin n), w σ * rankingGraph σ e := by
  simp [linearOrderingGraph_def, Finset.sum_apply, smul_eq_mul]

/-- The closed linear ordering polytope $\overline{\mathrm{Co}}(\mathcal{H}_{\mathcal{R}})$
in `OrderedPair n → ℝ`. -/
@[nolint defsWithUnderscore]
def linearOrderingPolytope (n : ℕ) : Set (OrderedPair n → ℝ) :=
  convexHull ℝ (Set.range (rankingGraph (n := n)))

theorem linearOrderingPolytope_def (n : ℕ) :
    linearOrderingPolytope n = convexHull ℝ (Set.range (rankingGraph (n := n))) := by
  unfold linearOrderingPolytope; rfl

@[simp]
theorem mem_linearOrderingPolytope_iff {n : ℕ} {f : OrderedPair n → ℝ} :
    f ∈ linearOrderingPolytope n ↔ f ∈ convexHull ℝ (Set.range (rankingGraph (n := n))) := by
  unfold linearOrderingPolytope; rfl

/-- The open linear ordering polytope $\mathrm{Co}(\mathcal{H}_{\mathcal{R}})$, defined as the
relative interior `intrinsicInterior ℝ` of `linearOrderingPolytope n`. -/
@[nolint defsWithUnderscore]
def openLinearOrderingPolytope (n : ℕ) : Set (OrderedPair n → ℝ) :=
  intrinsicInterior ℝ (linearOrderingPolytope n)

@[simp]
theorem mem_openLinearOrderingPolytope_iff {n : ℕ} {f : OrderedPair n → ℝ} :
    f ∈ openLinearOrderingPolytope n ↔ f ∈ intrinsicInterior ℝ (linearOrderingPolytope n) := by
  unfold openLinearOrderingPolytope; rfl

/-- The closed linear ordering polytope projected onto upper-triangular pairs `UpperPair n → ℝ`. -/
@[nolint defsWithUnderscore]
def upperLinearOrderingPolytope (n : ℕ) : Set (UpperPair n → ℝ) :=
  convexHull ℝ (Set.range (upperRankingGraph (n := n)))

theorem upperLinearOrderingPolytope_def (n : ℕ) :
    upperLinearOrderingPolytope n = convexHull ℝ (Set.range (upperRankingGraph (n := n))) := by
  unfold upperLinearOrderingPolytope; rfl

@[simp]
theorem mem_upperLinearOrderingPolytope_iff {n : ℕ} {f : UpperPair n → ℝ} :
    f ∈ upperLinearOrderingPolytope n ↔
      f ∈ convexHull ℝ (Set.range (upperRankingGraph (n := n))) := by
  unfold upperLinearOrderingPolytope; rfl

/-- The topological interior of the upper-triangular linear ordering polytope in
`UpperPair n → ℝ`. -/
@[nolint defsWithUnderscore]
def openUpperLinearOrderingPolytope (n : ℕ) : Set (UpperPair n → ℝ) :=
  interior (upperLinearOrderingPolytope n)

@[simp]
theorem mem_openUpperLinearOrderingPolytope_iff {n : ℕ} {f : UpperPair n → ℝ} :
    f ∈ openUpperLinearOrderingPolytope n ↔ f ∈ interior (upperLinearOrderingPolytope n) := by
  unfold openUpperLinearOrderingPolytope; rfl

end

end Papers.arxiv_2311_06840
