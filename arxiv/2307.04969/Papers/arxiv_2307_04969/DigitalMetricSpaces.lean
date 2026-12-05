module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Remarks on Fixed Point
   Assertions in Digital Topology, 7", arXiv:2307.04969, https://arxiv.org/abs/2307.04969v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Order.Filter.EventuallyConst
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.UniformSpace.DiscreteUniformity
public import Papers.arxiv_2307_04969.DigitalImages

/-!
# Digital Metric Spaces, Uniform Discreteness, Completeness, and Constant-Map Reductions

This module formalizes Section 2.2 of Laurence Boxer, *Remarks on Fixed Point
Assertions in Digital Topology, 7* (`arXiv:2307.04969`), covering $\ell_p$ and shortest-path
metrics on digital images, uniform discreteness, completeness of uniformly discrete metric spaces,
and constant-map reductions under strict contraction relative to a continuous map.

## Main declarations

- `Papers.arxiv_2307_04969.lpDist`, `Papers.arxiv_2307_04969.one_le_lpDist_of_ne`,
  `Papers.arxiv_2307_04969.lpDist_le_one_of_cuGraph_one_adj`: the $\ell_p$ distance on
  $\mathbb{Z}^n$ for $p > 0$ and its unit separation and unit $c_1$-edge bounds.
- `Papers.arxiv_2307_04969.shortestPathMetricSpace`: the shortest-path metric space on a
  connected digital image $(X, \kappa)$.
- `Papers.arxiv_2307_04969.IsUniformlyDiscrete`,
  `Papers.arxiv_2307_04969.isUniformlyDiscrete_iff_discreteUniformity`: uniform discreteness
  of a metric space and its equivalence with Mathlib's `DiscreteUniformity`.
- `Papers.arxiv_2307_04969.isUniformlyDiscrete_of_finite`,
  `Papers.arxiv_2307_04969.isUniformlyDiscrete_shortestPath`: uniform discreteness for finite
  metric spaces and connected shortest-path digital metric spaces (Remark 2.8).
- `Papers.arxiv_2307_04969.IsUniformlyDiscrete.cauchySeq_eventuallyConst`,
  `Papers.arxiv_2307_04969.IsUniformlyDiscrete.completeSpace`: Cauchy sequences in uniformly
  discrete metric spaces are eventually constant and such spaces are complete (Proposition 2.9).
- `Papers.arxiv_2307_04969.const_of_strictly_bounded_by_shortestPath_cont`,
  `Papers.arxiv_2307_04969.const_of_strictly_bounded_by_lp_cont`: constant-map reduction
  theorems (Theorem 2.10, repaired to distinct points $x \ne y$).
- `Papers.arxiv_2307_04969.not_forall_strict_dist_bound_of_nonempty`,
  `Papers.arxiv_2307_04969.boxer2307_thm210_diagonal_counterexample`: counterexample showing
  that requiring $d(fx, fy) < d(gx, gy)$ for all $x, y \in X$ including $x = y$ fails on every
  nonempty space.
- `Papers.arxiv_2307_04969.metricDiam`: diameter of a metric space.

## Source correspondence

- `main.tex` (`arXiv:2307.04969`, Section 2.2):
  - Lines 283–301: `lpDist` ($\ell_p$ metric for $p > 0$) and `shortestPathMetricSpace`
    (shortest-path metric).
  - Remark 2.8 (lines 303–316): `isUniformlyDiscrete_of_finite`, `one_le_lpDist_of_ne`,
    `isUniformlyDiscrete_shortestPath`.
  - Proposition 2.9 (`\label{eventuallyConst}`, lines 327–334):
    `IsUniformlyDiscrete.cauchySeq_eventuallyConst`, `IsUniformlyDiscrete.completeSpace`.
  - Theorem 2.10 (`\label{d-under-1-const}`, lines 338–367):
    `const_of_strictly_bounded_by_shortestPath_cont`, `const_of_strictly_bounded_by_lp_cont`,
    `boxer2307_thm210_diagonal_counterexample`.
  - Lines 413–417: `metricDiam`.

## Formalization Notes

- Theorem 2.10 (`\label{d-under-1-const}`, lines 338–352) states $d(fx, fy) < d(gx, gy)$ for all
  $x, y \in X$, which evaluates to $0 < 0$ at $x = y$ and is therefore unsatisfiable on any
  nonempty space. Restricting to $x \ne y$ (which suffices for the proof's evaluation at
  $\kappa$-adjacent pairs $x \leftrightarrow_\kappa y$) restores satisfiability and preserves the
  proof.
-/

@[expose] public section

namespace Papers.arxiv_2307_04969

section LpDistance

/-- The $\ell_p$ distance on $\mathbb{Z}^n$ for $p > 0$:
$d_p(x, y) = \left(\sum_{i=1}^n |x_i - y_i|^p\right)^{1/p}$. -/
noncomputable def lpDist {n : ℕ} (p : ℝ) (x y : Fin n → ℤ) : ℝ :=
  (∑ i : Fin n, (|(x i - y i : ℤ)| : ℝ) ^ p) ^ (1 / p)

/-- Definitional unfolding of `lpDist`. -/
lemma lpDist_def {n : ℕ} (p : ℝ) (x y : Fin n → ℤ) :
    lpDist p x y = (∑ i : Fin n, (|(x i - y i : ℤ)| : ℝ) ^ p) ^ (1 / p) := rfl

/-- `lpDist` is non-negative. -/
lemma lpDist_nonneg {n : ℕ} (p : ℝ) (x y : Fin n → ℤ) : 0 ≤ lpDist p x y := by
  unfold lpDist
  refine Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) _
  exact Real.rpow_nonneg (by positivity) _

/-- `lpDist p x x = 0` for $p > 0$. -/
@[simp]
lemma lpDist_self {n : ℕ} {p : ℝ} (hp : 0 < p) (x : Fin n → ℤ) : lpDist p x x = 0 := by
  unfold lpDist
  simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

/-- `lpDist` is symmetric. -/
lemma lpDist_comm {n : ℕ} (p : ℝ) (x y : Fin n → ℤ) : lpDist p x y = lpDist p y x := by
  unfold lpDist
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  exact_mod_cast abs_sub_comm (x i) (y i)

/-- For any $p > 0$, distinct points $x \ne y$ in $\mathbb{Z}^n$ satisfy $\ell_p(x, y) \ge 1$. -/
theorem one_le_lpDist_of_ne {n : ℕ} {p : ℝ} (hp : 0 < p) {x y : Fin n → ℤ} (hne : x ≠ y) :
    1 ≤ lpDist p x y := by
  have hex : ∃ i : Fin n, x i ≠ y i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have habs1 : (1 : ℝ) ≤ (|(x i₀ - y i₀ : ℤ)| : ℝ) := by
    have : (1 : ℤ) ≤ |x i₀ - y i₀| := Int.one_le_abs (sub_ne_zero.mpr hi₀)
    exact_mod_cast this
  have hterm : (1 : ℝ) ≤ (|(x i₀ - y i₀ : ℤ)| : ℝ) ^ p := by
    calc (1 : ℝ) = (1 : ℝ) ^ p := (Real.one_rpow p).symm
      _ ≤ (|(x i₀ - y i₀ : ℤ)| : ℝ) ^ p := Real.rpow_le_rpow zero_le_one habs1 hp.le
  have hsum : (1 : ℝ) ≤ ∑ i : Fin n, (|(x i - y i : ℤ)| : ℝ) ^ p := by
    calc (1 : ℝ) ≤ (|(x i₀ - y i₀ : ℤ)| : ℝ) ^ p := hterm
      _ ≤ ∑ i : Fin n, (|(x i - y i : ℤ)| : ℝ) ^ p :=
          Finset.single_le_sum (f := fun i : Fin n ↦ (|(x i - y i : ℤ)| : ℝ) ^ p)
            (fun i _ ↦ Real.rpow_nonneg (by positivity) _) (Finset.mem_univ i₀)
  unfold lpDist
  calc (1 : ℝ) = (1 : ℝ) ^ (1 / p) := (Real.one_rpow _).symm
    _ ≤ (∑ i : Fin n, (|(x i - y i : ℤ)| : ℝ) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow zero_le_one hsum (one_div_nonneg.mpr hp.le)

/-- For any $p > 0$, $c_1$-adjacent points $x \leftrightarrow_{c_1} y$ in $\mathbb{Z}^n$ satisfy
$\ell_p(x, y) \le 1$. -/
theorem lpDist_le_one_of_cuGraph_one_adj {n : ℕ} {p : ℝ} (hp : 0 < p) {x y : Fin n → ℤ}
    (hadj : (cuGraph n 1).Adj x y) : lpDist p x y ≤ 1 := by
  let S := Finset.univ.filter fun i : Fin n ↦ |x i - y i| = 1
  have hcard : S.card ≤ 1 := hadj.2.1
  have hsum_eq :
      (∑ i : Fin n, (|(x i - y i : ℤ)| : ℝ) ^ p) =
        ∑ i ∈ S, (|(x i - y i : ℤ)| : ℝ) ^ p := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hxeq := hadj.2.2 i hi
    simp [hxeq, Real.zero_rpow hp.ne']
  have hsum_le : (∑ i : Fin n, (|(x i - y i : ℤ)| : ℝ) ^ p) ≤ 1 := by
    rw [hsum_eq]
    have h1 : ∑ i ∈ S, (|(x i - y i : ℤ)| : ℝ) ^ p = (S.card : ℝ) := by
      have : ∀ i ∈ S, (|(x i - y i : ℤ)| : ℝ) ^ p = 1 := by
        intro i hi
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have h1 : (|(x i - y i : ℤ)| : ℝ) = 1 := by exact_mod_cast hi
        rw [h1, Real.one_rpow]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1]
    exact_mod_cast hcard
  unfold lpDist
  calc (∑ i : Fin n, (|(x i - y i : ℤ)| : ℝ) ^ p) ^ (1 / p)
      ≤ (1 : ℝ) ^ (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (by positivity) _)
          hsum_le (one_div_nonneg.mpr hp.le)
    _ = 1 := Real.one_rpow _

/-- For any $p > 0$ and $c_1$-adjacent points $x \leftrightarrow_{c_1} y$ in $\mathbb{Z}^n$,
$\ell_p(x, y) = 1$. -/
theorem lpDist_eq_one_of_cuGraph_one_adj {n : ℕ} {p : ℝ} (hp : 0 < p) {x y : Fin n → ℤ}
    (hadj : (cuGraph n 1).Adj x y) : lpDist p x y = 1 :=
  le_antisymm (lpDist_le_one_of_cuGraph_one_adj hp hadj) (one_le_lpDist_of_ne hp hadj.ne)

end LpDistance

section ShortestPathMetric

/-- The shortest-path metric space on a connected digital image $(X, \kappa)$ (Section 2.2),
where $d(x, y)$ is the length of a shortest $\kappa$-path in $X$ from $x$ to $y$. -/
@[instance_reducible]
noncomputable def shortestPathMetricSpace {X : Type*} {G : SimpleGraph X} (hG : G.Connected) :
    MetricSpace X where
  dist x y := (G.dist x y : ℝ)
  dist_self x := by simp
  dist_comm x y := by simp [G.dist_comm]
  dist_triangle x y z := by
    exact_mod_cast hG.dist_triangle (u := x) (v := y) (w := z)
  edist x y := ENNReal.ofReal (G.dist x y : ℝ)
  edist_dist x y := rfl
  eq_of_dist_eq_zero {x y} h := by
    have h0 : G.dist x y = 0 := by exact_mod_cast h
    exact (hG.dist_eq_zero_iff).mp h0

/-- In the shortest-path metric on a connected graph, adjacent vertices have distance $1$. -/
lemma shortestPath_dist_eq_one_of_adj {X : Type*} {G : SimpleGraph X} (hG : G.Connected)
    {x y : X} (hadj : G.Adj x y) :
    @dist X (shortestPathMetricSpace hG).toDist x y = 1 := by
  change (G.dist x y : ℝ) = 1
  exact_mod_cast G.dist_eq_one_iff_adj.mpr hadj

/-- In the shortest-path metric on a connected graph, distinct vertices have distance $\ge 1$. -/
lemma one_le_shortestPath_dist_of_ne {X : Type*} {G : SimpleGraph X} (hG : G.Connected)
    {x y : X} (hne : x ≠ y) :
    1 ≤ @dist X (shortestPathMetricSpace hG).toDist x y := by
  change (1 : ℝ) ≤ (G.dist x y : ℝ)
  exact_mod_cast hG.pos_dist_of_ne hne

end ShortestPathMetric

section UniformDiscreteness

/-- A metric space $(X, d)$ is *uniformly discrete* if there exists $\varepsilon > 0$ such that
$d(x, y) < \varepsilon \implies x = y$ for all $x, y \in X$. -/
def IsUniformlyDiscrete (X : Type*) [MetricSpace X] : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x y : X, dist x y < ε → x = y

/-- Definitional unfolding of `IsUniformlyDiscrete`. -/
lemma isUniformlyDiscrete_def (X : Type*) [MetricSpace X] :
    IsUniformlyDiscrete X = (∃ ε : ℝ, 0 < ε ∧ ∀ x y : X, dist x y < ε → x = y) := rfl

/-- Uniform discreteness of a metric space is equivalent to Mathlib's `DiscreteUniformity`. -/
theorem isUniformlyDiscrete_iff_discreteUniformity (X : Type*) [MetricSpace X] :
    IsUniformlyDiscrete X ↔ DiscreteUniformity X := by
  rw [isUniformlyDiscrete_def, discreteUniformity_iff_setRelId_mem_uniformity,
    Metric.mem_uniformity_dist]
  refine ⟨fun ⟨ε, hε, h⟩ ↦ ⟨ε, hε, fun {a b} hab ↦ h a b hab⟩,
    fun ⟨ε, hε, h⟩ ↦ ⟨ε, hε, fun a b hab ↦ h hab⟩⟩

/-- Remark 2.8 (finite case): Every finite metric space is uniformly discrete. -/
theorem isUniformlyDiscrete_of_finite (X : Type*) [MetricSpace X] [Finite X] :
    IsUniformlyDiscrete X :=
  (isUniformlyDiscrete_iff_discreteUniformity X).mpr inferInstance

/-- Remark 2.8 (shortest-path case): Every connected digital image endowed with its
shortest-path metric is uniformly discrete. -/
theorem isUniformlyDiscrete_shortestPath {X : Type*} {G : SimpleGraph X} (hG : G.Connected) :
    @IsUniformlyDiscrete X (shortestPathMetricSpace hG) := by
  refine ⟨1, zero_lt_one, fun x y hlt ↦ ?_⟩
  by_contra hne
  exact not_lt_of_ge (one_le_shortestPath_dist_of_ne hG hne) hlt

/-- Proposition 2.9 (`\label{eventuallyConst}`, part 1): In a uniformly discrete metric space
$(X, d)$, every Cauchy sequence is eventually constant. -/
theorem IsUniformlyDiscrete.cauchySeq_eventuallyConst {X : Type*} [MetricSpace X]
    (hud : IsUniformlyDiscrete X) {u : ℕ → X} (hu : CauchySeq u) :
    Filter.EventuallyConst u Filter.atTop := by
  obtain ⟨ε, hε, hsep⟩ := hud
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨N, hN⟩ := hu ε hε
  rw [Filter.eventuallyConst_atTop]
  refine ⟨N, fun n hn ↦ hsep (u n) (u N) (hN n hn N le_rfl)⟩

/-- Proposition 2.9 (`\label{eventuallyConst}`, part 2): Every uniformly discrete metric space
$(X, d)$ is complete. -/
theorem IsUniformlyDiscrete.completeSpace {X : Type*} [MetricSpace X]
    (hud : IsUniformlyDiscrete X) : CompleteSpace X := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Filter.eventuallyConst_atTop.mp (hud.cauchySeq_eventuallyConst hu)
  refine ⟨u N, ?_⟩
  rw [tendsto_atTop_nhds]
  intro U hUN _
  exact ⟨N, fun n hn ↦ hN n hn ▸ hUN⟩

/-- Convergent sequences in a uniformly discrete metric space are eventually equal to their
limit. -/
theorem IsUniformlyDiscrete.tendsto_eventuallyEq {X : Type*} [MetricSpace X]
    (hud : IsUniformlyDiscrete X) {u : ℕ → X} {x₀ : X}
    (hu : Filter.Tendsto u Filter.atTop (nhds x₀)) :
    ∀ᶠ n in Filter.atTop, u n = x₀ := by
  obtain ⟨ε, hε, hsep⟩ := hud
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu ε hε
  rw [Filter.eventually_atTop]
  exact ⟨N, fun n hn ↦ hsep (u n) x₀ (hN n hn)⟩

end UniformDiscreteness

section ConstantReduction

/-- Theorem 2.10 (`\label{d-under-1-const}`, shortest-path metric case, repaired to distinct
points $x \ne y$): Let $(X, d, \kappa)$ be a connected digital metric space with the shortest-path
metric $d$. If $f, g : X \to X$ satisfy $d(fx, fy) < d(gx, gy)$ for all $x \ne y$ in $X$ and
$g \in C(X, \kappa)$, then $f$ is constant. -/
theorem const_of_strictly_bounded_by_shortestPath_cont {X : Type*} {G : SimpleGraph X}
    (hG : G.Connected) {f g : X → X}
    (hstrict : ∀ x y : X, x ≠ y → (G.dist (f x) (f y) : ℝ) < (G.dist (g x) (g y) : ℝ))
    (hg : IsDigitallyContinuous G G g) (a b : X) : f a = f b := by
  rw [isDigitallyContinuous_iff] at hg
  have hadj_eq : ∀ x y : X, G.Adj x y → f x = f y := by
    intro x y hadj
    have hlt := hstrict x y hadj.ne
    have hgle : (G.dist (g x) (g y) : ℝ) ≤ 1 := by
      rcases hg x y hadj with h | h
      · exact le_of_eq (by exact_mod_cast G.dist_eq_one_iff_adj.mpr h)
      · simp [h]
    have hflt : G.dist (f x) (f y) < 1 := by
      have : (G.dist (f x) (f y) : ℝ) < 1 := lt_of_lt_of_le hlt hgle
      exact_mod_cast this
    have hf0 : G.dist (f x) (f y) = 0 := Nat.lt_one_iff.mp hflt
    exact (hG.dist_eq_zero_iff).mp hf0
  obtain ⟨w⟩ := hG a b
  induction w with
  | nil => rfl
  | @cons u v z huv _ ih => exact (hadj_eq u v huv).trans ih

/-- Theorem 2.10 (`\label{d-under-1-const}`, $\ell_p$ metric with $c_1$-adjacency case, repaired
to distinct points $x \ne y$): Let $X \subseteq \mathbb{Z}^n$ be $c_1$-connected and let $d$ be
an $\ell_p$ metric ($p > 0$). If $f, g : X \to X$ satisfy $d(fx, fy) < d(gx, gy)$ for all
$x \ne y$ in $X$ and $g \in C(X, c_1)$, then $f$ is constant. -/
theorem const_of_strictly_bounded_by_lp_cont {n : ℕ} {X : Set (Fin n → ℤ)}
    (hconn : IsDigitalConnected ((cuGraph n 1).induce X)) {p : ℝ} (hp : 0 < p)
    {f g : X → X}
    (hstrict : ∀ x y : X, x ≠ y → lpDist p (f x).1 (f y).1 < lpDist p (g x).1 (g y).1)
    (hg : IsDigitallyContinuous ((cuGraph n 1).induce X) ((cuGraph n 1).induce X) g)
    (a b : X) : f a = f b := by
  rw [isDigitallyContinuous_iff] at hg
  have hadj_eq : ∀ x y : X, ((cuGraph n 1).induce X).Adj x y → f x = f y := by
    intro x y hadj
    have hlt := hstrict x y hadj.ne
    have hgle : lpDist p (g x).1 (g y).1 ≤ 1 := by
      rcases hg x y hadj with h | h
      · exact lpDist_le_one_of_cuGraph_one_adj hp h
      · simp [h, lpDist_self hp]
    have hflt : lpDist p (f x).1 (f y).1 < 1 := lt_of_lt_of_le hlt hgle
    by_contra hne
    have hne_val : (f x).1 ≠ (f y).1 := fun h ↦ hne (Subtype.ext h)
    exact not_lt_of_ge (one_le_lpDist_of_ne hp hne_val) hflt
  obtain ⟨m, q, hq0, hqm, hqstep⟩ := hconn a b
  have hind : ∀ k : ℕ, (hk : k ≤ m) → f (q 0) = f (q ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' : k ≤ m := Nat.le_of_succ_le hk
      exact (ih hk').trans (hadj_eq _ _ (hqstep ⟨k, Nat.lt_of_succ_le hk⟩))
  calc f a = f (q 0) := congrArg f hq0.symm
    _ = f (q (Fin.last m)) := hind m le_rfl
    _ = f b := congrArg f hqm

/-- Counterexample showing that the literal unguarded condition
$\forall x, y \in X,\ d(fx, fy) < d(gx, gy)$ in Theorem 2.10 is
unsatisfiable on every nonempty metric space because $x = y$ gives $0 < 0$. -/
theorem not_forall_strict_dist_bound_of_nonempty {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    (f g : X → X) : ¬ ∀ x y : X, dist (f x) (f y) < dist (g x) (g y) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  have := h x x
  simp at this

/-- Concrete witness on the connected digital image $X = \{0, 1\} \subset \mathbb{Z}^1$ with
$c_1$-adjacency and the $\ell_1$ (Manhattan) metric showing both that the unguarded diagonal
inequality fails for all $f, g : X \to X$ and that the repaired inequality for $x \ne y$ is
jointly satisfied by $g = \mathrm{id}_X$ and the constant map $f(x) = 0$. -/
theorem boxer2307_thm210_diagonal_counterexample :
    let X : Set (Fin 1 → ℤ) := {fun _ ↦ 0, fun _ ↦ 1}
    IsDigitalConnected ((cuGraph 1 1).induce X) ∧
    (∀ f g : X → X, ¬ ∀ x y : X, lpDist 1 (f x).1 (f y).1 < lpDist 1 (g x).1 (g y).1) ∧
    (∃ f g : X → X,
      IsDigitallyContinuous ((cuGraph 1 1).induce X) ((cuGraph 1 1).induce X) g ∧
      ∀ x y : X, x ≠ y → lpDist 1 (f x).1 (f y).1 < lpDist 1 (g x).1 (g y).1) := by
  intro X
  let x₀ : X := ⟨fun _ ↦ 0, by simp [X]⟩
  let x₁ : X := ⟨fun _ ↦ 1, by simp [X]⟩
  have hadj01 : ((cuGraph 1 1).induce X).Adj x₀ x₁ := by
    rw [SimpleGraph.comap_adj, cuGraph_one_one_adj_iff]
    simp [x₀, x₁]
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    have ha : a = x₀ ∨ a = x₁ := by
      rcases a.2 with h | h <;> [left; right] <;> exact Subtype.ext h
    have hb : b = x₀ ∨ b = x₁ := by
      rcases b.2 with h | h <;> [left; right] <;> exact Subtype.ext h
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact ⟨0, fun _ ↦ x₀, rfl, rfl, fun i ↦ Fin.elim0 i⟩
    · exact ⟨1, ![x₀, x₁], rfl, rfl, fun i ↦ by fin_cases i; exact hadj01⟩
    · exact ⟨1, ![x₁, x₀], rfl, rfl, fun i ↦ by fin_cases i; exact hadj01.symm⟩
    · exact ⟨0, fun _ ↦ x₁, rfl, rfl, fun i ↦ Fin.elim0 i⟩
  · intro f g h
    have := h x₀ x₀
    simp at this
  · refine ⟨fun _ ↦ x₀, id, isDigitallyContinuous_id _, fun a b hne ↦ ?_⟩
    have hval : a.1 ≠ b.1 := fun h ↦ hne (Subtype.ext h)
    calc lpDist 1 x₀.1 x₀.1 = 0 := lpDist_self zero_lt_one _
      _ < 1 := zero_lt_one
      _ ≤ lpDist 1 a.1 b.1 := one_le_lpDist_of_ne zero_lt_one hval

end ConstantReduction

section Diameter

/-- The diameter $\mathrm{diam}(X) = \sup \{d(x, y) \mid x, y \in X\}$ of a metric space
$(X, d)$ (Section 2.2, lines 413–417). -/
noncomputable def metricDiam (X : Type*) [PseudoMetricSpace X] : ℝ :=
  sSup (Set.range fun p : X × X ↦ dist p.1 p.2)

/-- Definitional unfolding of `metricDiam`. -/
lemma metricDiam_def (X : Type*) [PseudoMetricSpace X] :
    metricDiam X = sSup (Set.range fun p : X × X ↦ dist p.1 p.2) := rfl

/-- Any pairwise distance in a bounded metric space is bounded above by `metricDiam X`. -/
lemma dist_le_metricDiam {X : Type*} [PseudoMetricSpace X]
    (hbdd : BddAbove (Set.range fun p : X × X ↦ dist p.1 p.2)) (x y : X) :
    dist x y ≤ metricDiam X :=
  le_csSup hbdd ⟨(x, y), rfl⟩

end Diameter

end Papers.arxiv_2307_04969
