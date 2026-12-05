module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Blanc, "Percolation with
   invariant Poisson processes of lines in the $3$-regular tree", arXiv:2310.09286 (v1),
   https://arxiv.org/abs/2310.09286. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09286.RoadProcess

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Basic

/-!
# Bounded Driving Distance Probability (`\label{subsubsec:bddp}`)

Formalization of Section 3.2.2 (`\label{subsubsec:bddp}`, lines 655–734 of `3_1.tex`) of Guillaume
Blanc, *Percolation with invariant Poisson processes of lines in the $3$-regular tree*
(`arXiv:2310.09286v1`), under standard Lean axioms:

- **Obvious lower bound (`\eqref{eq:obviouslowerbound}`)**: For $x, y \in \mathbb{T}$ with
  $d(x, y) = n \ge 1$, $\beta > 1$, and $t > 0$,
  $\mathbb{P}(T(x, y) \le t) \ge 1 - \exp(-2^{-n}(t/n)^{\beta - 1})$ and
  $\mathbb{P}(T(\varnothing, 1_n) \le t) \ge (1 + o(1)) 2^{-n}(t/n)^{\beta - 1}$ as $n \to \infty$.
- **Proposition 4 (`\label{prop:kahn}`, `\eqref{eq:kahn}`)**: For every $n \ge 1$, $t > 0$,
  $\beta > 1$, and $x, y \in \mathbb{T}$ with $d(x, y) = n$,
  $\mathbb{P}(T(x, y) \le t) \le 2^{-n} (t/n)^{\beta - 1}
    \exp(\sum_{k=1}^{n-1} (k + 1) k^{-(\beta - 1)} t^{\beta - 1})$,
  proved via Kahn's connected-subset recursion (`\eqref{eq:reckahn}`) using Poisson restriction
  independence (`TauCeti.Probability.IsPoissonRandomMeasure.indepFun_restrict`) and chain counting.
- **Asymptotic upper bound remark (`\label{subsubsec:bddp}`)**: For $\beta > 3$ and $t > 0$,
  $\sum_{k \ge 1} (k + 1) k^{-(\beta - 1)} < \infty$, hence
  $\mathbb{P}(T(x, y) \le t) = O(2^{-n}(t/n)^{\beta - 1})$ as $n \to \infty$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2310_09286

/-! ### 1. Canonical Ray Vertices $1_n$ and Geodesic Path Edges -/

section GeodesicEdges

/-- A canonical infinite geodesic ray $(\varnothing = 1_0, 1_1, 1_2, \dots)$ starting at `root3`. -/
noncomputable def canonicalRay3 : Boundary3 where
  toFun n := SimpleGraph.intLineToRegularTreeEmbedding (d := 3) (by decide) (n : ℤ)
  zero_eq := SimpleGraph.intLineToRegularTreeEmbedding_zero (d := 3) (by decide)
  adj n := (SimpleGraph.intLineToRegularTreeEmbedding (d := 3) (by decide)).map_rel_iff.mpr
    ((SimpleGraph.intLineGraph_adj_iff_eq_add_or_sub _ _).mpr (Or.inl (by omega)))
  injective _ _ h := Int.ofNat.inj
    ((SimpleGraph.intLineToRegularTreeEmbedding (d := 3) (by decide)).injective h)

/-- The canonical vertex $1_n \in \mathbb{T}$ at distance $n$ from `root3` along `canonicalRay3`. -/
noncomputable def canonicalVertex3 (n : ℕ) : Tree3 := canonicalRay3 n

theorem dist_root3_canonicalVertex3 (n : ℕ) :
    tree3.dist root3 (canonicalVertex3 n) = n := by
  rw [canonicalVertex3, ← vertexLength_root3, canonicalRay3.vertexLength_apply]

/-- The `k`-th vertex along the unique geodesic path from `x` to `y` in `tree3`. -/
noncomputable def geodesicVert (x y : Tree3) (k : ℕ) : Tree3 :=
  (isTree_tree3.uniquePath x y).getVert k

@[simp] theorem geodesicVert_zero (x y : Tree3) : geodesicVert x y 0 = x :=
  (isTree_tree3.uniquePath x y).getVert_zero

theorem geodesicVert_dist (x y : Tree3) : geodesicVert x y (tree3.dist x y) = y := by
  rw [geodesicVert, ← isTree_tree3.uniquePath_length_eq_dist x y]
  exact (isTree_tree3.uniquePath x y).getVert_length

theorem adj_geodesicVert_succ {x y : Tree3} {k : ℕ} (hk : k < tree3.dist x y) :
    tree3.Adj (geodesicVert x y k) (geodesicVert x y (k + 1)) :=
  (isTree_tree3.uniquePath x y).adj_getVert_succ
    (by rw [isTree_tree3.uniquePath_length_eq_dist]; exact hk)

private noncomputable def geodesicSubwalk (x y : Tree3) (i : ℕ) :
    ∀ (d : ℕ), i + d ≤ tree3.dist x y → tree3.Walk (geodesicVert x y i) (geodesicVert x y (i + d))
  | 0, _ => Walk.nil
  | d + 1, hd => (geodesicSubwalk x y i d (by omega)).append
      (Walk.cons (adj_geodesicVert_succ (by omega)) Walk.nil)

private lemma geodesicSubwalk_length (x y : Tree3) (i : ℕ) :
    ∀ (d : ℕ) (hd : i + d ≤ tree3.dist x y), (geodesicSubwalk x y i d hd).length = d
  | 0, _ => rfl
  | d + 1, hd => by
    rw [geodesicSubwalk, Walk.length_append, geodesicSubwalk_length x y i d (by omega)]; rfl

private lemma mem_geodesicSubwalk_support (x y : Tree3) (i : ℕ) :
    ∀ (d : ℕ) (hd : i + d ≤ tree3.dist x y) {r : ℕ}, i ≤ r → r ≤ i + d →
      geodesicVert x y r ∈ (geodesicSubwalk x y i d hd).support
  | 0, _, r, hir, hri => by
    have hr : r = i := by omega
    subst hr; exact Walk.start_mem_support _
  | d + 1, hd, r, hir, hri => by
    rw [geodesicSubwalk, Walk.support_append, List.mem_append]; by_cases hlast : r = i + d + 1
    · subst hlast; exact Or.inr (by simp [Walk.support])
    · exact Or.inl (mem_geodesicSubwalk_support x y i d (by omega) hir (by omega))

private lemma dist_geodesicVert_le {x y : Tree3} {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ tree3.dist x y) : tree3.dist (geodesicVert x y i) (geodesicVert x y j) ≤ j - i := by
  let hw := (geodesicSubwalk x y i (j - i) (by omega)).copy rfl
    (congrArg (geodesicVert x y) (by omega : i + (j - i) = j))
  exact (SimpleGraph.dist_le hw).trans_eq
    ((Walk.length_copy _ _ _).trans (geodesicSubwalk_length x y i (j - i) (by omega)))

/-- For `i ≤ j ≤ tree3.dist x y`, `tree3.dist (geodesicVert x y i) (geodesicVert x y j) = j - i`. -/
theorem dist_geodesicVert {x y : Tree3} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ tree3.dist x y) :
    tree3.dist (geodesicVert x y i) (geodesicVert x y j) = j - i := by
  have h1 : tree3.dist x (geodesicVert x y i) ≤ i := by
    nth_rw 1 [← geodesicVert_zero x y]; exact dist_geodesicVert_le (Nat.zero_le i) (by omega)
  have h2 := dist_geodesicVert_le hij hj
  have h3 : tree3.dist (geodesicVert x y j) y ≤ tree3.dist x y - j := by
    nth_rw 2 [← geodesicVert_dist x y]; exact dist_geodesicVert_le hj le_rfl
  have htri1 := isTree_tree3.connected.dist_triangle (u := x) (v := geodesicVert x y i) (w := y)
  have htri2 := isTree_tree3.connected.dist_triangle
    (u := geodesicVert x y i) (v := geodesicVert x y j) (w := y)
  omega

/-- Every intermediate geodesic vertex `geodesicVert x y r` (`i ≤ r ≤ j`) lies on the unique path
between `geodesicVert x y i` and `geodesicVert x y j`. -/
theorem mem_uniquePath_geodesicVert_support {x y : Tree3} {i r j : ℕ}
    (hir : i ≤ r) (hrj : r ≤ j) (hj : j ≤ tree3.dist x y) :
    geodesicVert x y r ∈
      (isTree_tree3.uniquePath (geodesicVert x y i) (geodesicVert x y j)).support := by
  let hw : tree3.Walk (geodesicVert x y i) (geodesicVert x y j) :=
    (geodesicSubwalk x y i (j - i) (by omega)).copy rfl
      (congrArg (geodesicVert x y) (by omega : i + (j - i) = j))
  have hlen : hw.length = tree3.dist (geodesicVert x y i) (geodesicVert x y j) := by
    rw [dist_geodesicVert (by omega) hj]
    exact (Walk.length_copy _ _ _).trans (geodesicSubwalk_length x y i (j - i) (by omega))
  rw [← isTree_tree3.uniquePath_eq_of_isPath (hw.isPath_of_length_eq_dist hlen), Walk.support_copy]
  exact mem_geodesicSubwalk_support x y i (j - i) (by omega) hir (by omega)

/-- Start vertex of the `k`-th edge along the geodesic from `x` to `y`. -/
noncomputable def geoEdgeStart (x y : Tree3) (k : ℕ) : Tree3 := geodesicVert x y k

/-- End vertex of the `k`-th edge along the geodesic from `x` to `y`. -/
noncomputable def geoEdgeEnd (x y : Tree3) (k : ℕ) : Tree3 := geodesicVert x y (k + 1)

theorem adj_geoEdge {x y : Tree3} {k : ℕ} (hk : k < tree3.dist x y) :
    tree3.Adj (geoEdgeStart x y k) (geoEdgeEnd x y k) := adj_geodesicVert_succ hk

theorem ne_geoEdge {x y : Tree3} {k : ℕ} (hk : k < tree3.dist x y) :
    geoEdgeStart x y k ≠ geoEdgeEnd x y k := (adj_geoEdge hk).ne

/-- Set of lines passing through the `k`-th geodesic edge between `x` and `y`. -/
noncomputable def edgeLines (x y : Tree3) (k : ℕ) : Set Line3 :=
  linePassesBoth (geoEdgeStart x y k) (geoEdgeEnd x y k)

theorem measurableSet_edgeLines {x y : Tree3} {k : ℕ} (hk : k < tree3.dist x y) :
    MeasurableSet (edgeLines x y k) :=
  (isClopen_linePassesBoth (ne_geoEdge hk)).isOpen.measurableSet

/-- Fastest speed $V_{e_k}(\pi)$ of a road passing through the `k`-th geodesic edge. -/
noncomputable def edgeSpeed (x y : Tree3) (π : Measure Road3) (k : ℕ) : ℝ≥0∞ :=
  fastestSpeedBetween π (geoEdgeStart x y k) (geoEdgeEnd x y k)

private lemma walkEdrivingDist_copy (π : Measure Road3) {u u' v v' : Tree3}
    (p : tree3.Walk u v) (hu : u = u') (hv : v = v') :
    walkEdrivingDist π (p.copy hu hv) = walkEdrivingDist π p := by subst hu hv; rfl

private lemma walkEdrivingDist_append_edge (π : Measure Road3) {u v w : Tree3} :
    ∀ (p : tree3.Walk u v) (hadj : tree3.Adj v w),
      walkEdrivingDist π (p.append (Walk.cons hadj Walk.nil)) =
        walkEdrivingDist π p + (fastestSpeedBetween π v w)⁻¹
  | .nil, _ => by dsimp only [SimpleGraph.Walk.append]; simp [walkEdrivingDist]
  | .cons _ q, hadj => by
    rw [SimpleGraph.Walk.cons_append, walkEdrivingDist, walkEdrivingDist,
      walkEdrivingDist_append_edge π q hadj, add_assoc]

private lemma walkEdrivingDist_geodesicSubwalk_zero (x y : Tree3) (π : Measure Road3) :
    ∀ (d : ℕ) (hd : d ≤ tree3.dist x y),
      walkEdrivingDist π (geodesicSubwalk x y 0 d (by simpa using hd)) =
        ∑ k ∈ Finset.range d, (edgeSpeed x y π k)⁻¹
  | 0, _ => by simp [geodesicSubwalk, walkEdrivingDist]
  | d + 1, hd => by
    rw [geodesicSubwalk, walkEdrivingDist_append_edge, Finset.sum_range_succ,
      walkEdrivingDist_geodesicSubwalk_zero x y π d (by omega), edgeSpeed, geoEdgeStart, geoEdgeEnd]
    simp only [zero_add]

/-- Decomposition of `edrivingDist π x y` as the sum of reciprocal edge speeds along the
geodesic of length `n = tree3.dist x y`. -/
theorem edrivingDist_eq_sum_edgeSpeed {x y : Tree3} {n : ℕ} (hdist : tree3.dist x y = n)
    (π : Measure Road3) : edrivingDist π x y = ∑ i : Fin n, (edgeSpeed x y π i.1)⁻¹ := by
  have h0 : 0 + n ≤ tree3.dist x y := by omega
  let hw : tree3.Walk x y := (geodesicSubwalk x y 0 n h0).copy (geodesicVert_zero x y)
    (by rw [zero_add, ← hdist]; exact geodesicVert_dist x y)
  have hlen : hw.length = tree3.dist x y :=
    ((Walk.length_copy _ _ _).trans (geodesicSubwalk_length x y 0 n h0)).trans hdist.symm
  change walkEdrivingDist π (isTree_tree3.uniquePath x y) = ∑ i : Fin n, (edgeSpeed x y π i.1)⁻¹
  rw [← isTree_tree3.uniquePath_eq_of_isPath (hw.isPath_of_length_eq_dist hlen),
    walkEdrivingDist_copy, walkEdrivingDist_geodesicSubwalk_zero x y π n (by omega),
    ← Fin.sum_univ_eq_sum_range]

end GeodesicEdges

/-! ### 2. Obvious Lower Bound (`\eqref{eq:obviouslowerbound}`) -/

section ObviousLowerBound

/-- Any road passing through `x` and `y` passes through every edge on `uniquePath x y`, so
$V_{x,y}(\pi) \le V_{e_k}(\pi)$ for every $0 \le k < d(x, y)$. -/
theorem fastestSpeedBetween_le_edgeSpeed {x y : Tree3} {k : ℕ} (hk : k < tree3.dist x y)
    (π : Measure Road3) : fastestSpeedBetween π x y ≤ edgeSpeed x y π k := by
  refine fastestSpeedIn_mono (Set.prod_mono_left fun ℓ hℓ ↦ ?_) π
  rw [mem_linePassesBoth_iff] at hℓ ⊢
  have h1 := mem_uniquePath_geodesicVert_support (x := x) (y := y) (Nat.zero_le k) hk.le le_rfl
  have h2 := mem_uniquePath_geodesicVert_support (x := x) (y := y)
    (Nat.zero_le (k + 1)) (Nat.succ_le_of_lt hk) le_rfl
  rw [geodesicVert_zero, geodesicVert_dist] at h1 h2
  exact ⟨mem_lineVerts_of_mem_uniquePath hℓ.1 hℓ.2 h1,
    mem_lineVerts_of_mem_uniquePath hℓ.1 hℓ.2 h2⟩

/-- Upper bound $T(x, y) \le n / V_{x,y}$ when $d(x, y) = n$. -/
theorem edrivingDist_le_natCast_mul_inv {x y : Tree3} {n : ℕ} (hdist : tree3.dist x y = n)
    (π : Measure Road3) : edrivingDist π x y ≤ (n : ℝ≥0∞) * (fastestSpeedBetween π x y)⁻¹ := by
  rw [edrivingDist_eq_sum_edgeSpeed hdist π]; exact (Finset.sum_le_sum fun i _ ↦
    ENNReal.inv_le_inv.mpr (fastestSpeedBetween_le_edgeSpeed (hdist ▸ i.2) π)).trans_eq (by simp)

/-- On the event $\{V_{x,y} \ge n / t\}$ ($n = d(x, y) \ge 1$, $t > 0$), $T(x, y) \le t$. -/
private lemma drivingDist_le_of_le_fastestSpeedBetween {x y : Tree3} {n : ℕ} (hn : 1 ≤ n)
    (hdist : tree3.dist x y = n) {t : ℝ} (ht : 0 < t) {π : Measure Road3}
    (hv : ENNReal.ofReal ((n : ℝ) / t) ≤ fastestSpeedBetween π x y) :
    drivingDist π x y ≤ t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle_edist : edrivingDist π x y ≤ ENNReal.ofReal t := by
    calc edrivingDist π x y ≤ (n : ℝ≥0∞) * (fastestSpeedBetween π x y)⁻¹ :=
          edrivingDist_le_natCast_mul_inv hdist π
      _ ≤ ENNReal.ofReal (n : ℝ) * (ENNReal.ofReal ((n : ℝ) / t))⁻¹ := by
          rw [ENNReal.ofReal_natCast]; exact mul_le_mul_right (ENNReal.inv_le_inv.mpr hv) _
      _ = ENNReal.ofReal t := by
          rw [ENNReal.ofReal_div_of_pos ht, ENNReal.inv_div (Or.inr ENNReal.ofReal_ne_top)
            (Or.inr (ENNReal.ofReal_pos.mpr hn_pos).ne'), ← ENNReal.ofReal_div_of_pos hn_pos,
            ← ENNReal.ofReal_mul hn_pos.le, mul_div_cancel₀ _ hn_pos.ne']
  change (edrivingDist π x y).toReal ≤ t
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_edist).trans_eq (ENNReal.toReal_ofReal ht.le)

/-- **Obvious lower bound (`\eqref{eq:obviouslowerbound}`, exact form)**:
$\mathbb{P}(T(x, y) \le t) \ge 1 - \exp(-2^{-n} (t / n)^{\beta - 1})$. -/
theorem obvious_lower_bound_exact {β t : ℝ} (hβ : 1 < β) (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n)
    {x y : Tree3} (hdist : tree3.dist x y = n) :
    1 - Real.exp (-((2 : ℝ) ^ (-(n : ℝ)) * (t / (n : ℝ)) ^ (β - 1))) ≤
      (roadPoissonLaw β).real {π | drivingDist π x y ≤ t} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases eq_or_ne x y with rfl | hxy
  · rw [SimpleGraph.dist_self] at hdist; omega
  let v₀ : SpeedPos := ⟨(n : ℝ) / t, div_pos hn_pos ht⟩; have hmeas_lt : MeasurableSet
      {π : Measure Road3 | fastestSpeedBetween π x y < ENNReal.ofReal v₀.1} :=
    measurableSet_lt (measurable_fastestSpeedBetween x y) measurable_const
  have hprob : (roadPoissonLaw β).real
      {π : Measure Road3 | ENNReal.ofReal v₀.1 ≤ fastestSpeedBetween π x y} =
      1 - Real.exp (-((2 : ℝ) ^ (-(n : ℝ)) * (t / (n : ℝ)) ^ (β - 1))) := by
    rw [show {π : Measure Road3 | ENNReal.ofReal v₀.1 ≤ fastestSpeedBetween π x y} =
        {π : Measure Road3 | fastestSpeedBetween π x y < ENNReal.ofReal v₀.1}ᶜ by ext π; simp,
      Measure.real, measure_compl hmeas_lt (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ _)) (measure_ne_top _ _),
      measure_univ, ENNReal.toReal_one, ← Measure.real,
      roadPoissonLaw_real_fastestSpeedBetween_lt hβ hxy v₀, hdist]
    congr 2; dsimp only [v₀]
    rw [Real.rpow_neg (div_nonneg hn_pos.le ht.le), ← Real.inv_rpow (div_nonneg hn_pos.le ht.le),
      inv_div]
  exact hprob ▸ ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun _ hv ↦ drivingDist_le_of_le_fastestSpeedBetween hn hdist ht hv)

/-- Specialization of `obvious_lower_bound_exact` to `root3` and `canonicalVertex3 n` ($1_n$). -/
theorem obvious_lower_bound_canonical {β t : ℝ} (hβ : 1 < β) (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    1 - Real.exp (-((2 : ℝ) ^ (-(n : ℝ)) * (t / (n : ℝ)) ^ (β - 1))) ≤
      (roadPoissonLaw β).real {π | drivingDist π root3 (canonicalVertex3 n) ≤ t} :=
  obvious_lower_bound_exact hβ ht hn (dist_root3_canonicalVertex3 n)

/-- **Obvious lower bound (`\eqref{eq:obviouslowerbound}`, asymptotic form)**:
$\mathbb{P}(T(\varnothing, 1_n) \le t) \ge (1 + o(1)) \cdot 2^{-n} (t / n)^{\beta - 1}$ as
$n \to \infty$. -/
theorem obvious_lower_bound_asymptotic {β t : ℝ} (hβ : 1 < β) (ht : 0 < t) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, (1 - ε) * ((2 : ℝ) ^ (-(n : ℝ)) * (t / (n : ℝ)) ^ (β - 1)) ≤
        (roadPoissonLaw β).real {π | drivingDist π root3 (canonicalVertex3 n) ≤ t} := by
  intro ε hε; have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  let u : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(n : ℝ)) * (t / (n : ℝ)) ^ (β - 1)
  have hu_tend : Tendsto u atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℝ))) atTop (𝓝 0) := by
      have h_eq : (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℝ))) = fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n := by
        ext n; rw [← Real.rpow_natCast, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h_eq]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have htn : Tendsto (fun n : ℕ ↦ (t / (n : ℝ)) ^ (β - 1)) atTop (𝓝 0) := by
      rw [← Real.zero_rpow hβ1.ne']
      exact (Real.continuous_rpow_const hβ1.le).continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := t)).div_atTop tendsto_natCast_atTop_atTop)
    simpa [u] using h2.mul htn
  have h1u : Tendsto (fun n : ℕ ↦ (1 + u n)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hu_tend).inv₀ (by norm_num)
  filter_upwards [eventually_ge_atTop 1,
    h1u.eventually (le_mem_nhds (sub_lt_self 1 hε))] with n hn hinv
  have hu_pos : 0 < u n := by dsimp only [u]; positivity
  have h1u_pos : 0 < 1 + u n := by linarith
  have hexp_bound : 1 - Real.exp (-(u n)) ≥ u n / (1 + u n) := by
    have hinv_le : (Real.exp (u n))⁻¹ ≤ (1 + u n)⁻¹ :=
      inv_anti₀ h1u_pos (by linarith [Real.add_one_le_exp (u n)])
    have halg : 1 - (1 + u n)⁻¹ = u n / (1 + u n) := by field_simp [h1u_pos.ne']; ring
    rw [Real.exp_neg]; linarith
  calc (1 - ε) * u n ≤ (1 + u n)⁻¹ * u n := mul_le_mul_of_nonneg_right hinv hu_pos.le
    _ = u n / (1 + u n) := by rw [div_eq_mul_inv, mul_comm]
    _ ≤ 1 - Real.exp (-(u n)) := hexp_bound
    _ ≤ (roadPoissonLaw β).real {π | drivingDist π root3 (canonicalVertex3 n) ≤ t} :=
        obvious_lower_bound_canonical hβ ht hn

end ObviousLowerBound

/-! ### 3. Kahn's Connected-Subset Recursion (`\eqref{eq:reckahn}`) -/

section KahnRecursion

/-- Sum of reciprocal edge speeds $\sum_{i \in E} V_{e_i}^{-1}$ over $E$. -/
noncomputable def edgePassTimeSum (x y : Tree3) {n : ℕ} (π : Measure Road3)
    (E : Finset (Fin n)) : ℝ≥0∞ := ∑ i ∈ E, (edgeSpeed x y π i.1)⁻¹

/-- The event $\{\sum_{i \in E} V_{e_i}^{-1} \le t\}$ in `ℝ≥0∞`. -/
def bddEvent (x y : Tree3) {n : ℕ} (t : ℝ) (E : Finset (Fin n)) : Set (Measure Road3) :=
  {π | edgePassTimeSum x y π E ≤ ENNReal.ofReal t}

/-- The probability $a(E) = \mathbb{P}(\sum_{i \in E} V_{e_i}^{-1} \le t)$ under
`roadPoissonLaw β`. -/
noncomputable def bddProb (β t : ℝ) (x y : Tree3) {n : ℕ} (E : Finset (Fin n)) : ℝ :=
  (roadPoissonLaw β).real (bddEvent x y t E)

theorem bddProb_nonneg (β t : ℝ) (x y : Tree3) {n : ℕ} (E : Finset (Fin n)) :
    0 ≤ bddProb β t x y E := measureReal_nonneg

theorem measurable_edgePassTimeSum {x y : Tree3} {n : ℕ} (E : Finset (Fin n)) :
    Measurable (fun π : Measure Road3 ↦ edgePassTimeSum x y π E) :=
  Finset.measurable_sum E fun _ _ ↦ (measurable_fastestSpeedBetween _ _).inv

theorem measurableSet_bddEvent {x y : Tree3} {n : ℕ} (t : ℝ) (E : Finset (Fin n)) :
    MeasurableSet (bddEvent x y t E) :=
  measurableSet_le (measurable_edgePassTimeSum E) measurable_const

@[simp] theorem bddProb_empty (β t : ℝ) (x y : Tree3) (n : ℕ) :
    bddProb β t x y (∅ : Finset (Fin n)) = 1 := by
  have huniv : bddEvent x y t (∅ : Finset (Fin n)) = Set.univ := by
    ext π; simp [bddEvent, edgePassTimeSum]
  rw [bddProb, huniv, Measure.real, measure_univ, ENNReal.toReal_one]

/-- When `d(x, y) = n` and `0 ≤ t`, $\mathbb{P}(T(x, y) \le t) = a(\{0, \dots, n-1\})$. -/
theorem prob_drivingDist_le_eq_bddProb_univ {β t : ℝ} (hβ : 1 < β) (ht : 0 ≤ t) {n : ℕ}
    {x y : Tree3} (hdist : tree3.dist x y = n) :
    (roadPoissonLaw β).real {π | drivingDist π x y ≤ t} =
      bddProb β t x y (Finset.univ : Finset (Fin n)) := by
  have hae : {π : Measure Road3 | drivingDist π x y ≤ t} =ᵐ[roadPoissonLaw β]
      bddEvent x y t (Finset.univ : Finset (Fin n)) := by
    filter_upwards [ae_edrivingDist_lt_top hβ] with π hπ
    change (edrivingDist π x y).toReal ≤ t ↔
      ∑ i : Fin n, (edgeSpeed x y π i.1)⁻¹ ≤ ENNReal.ofReal t
    rw [← edrivingDist_eq_sum_edgeSpeed hdist π]
    exact ⟨fun h ↦ (ENNReal.ofReal_toReal (hπ x y).ne) ▸ ENNReal.ofReal_le_ofReal h,
      fun h ↦ (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal ht)⟩
  rw [bddProb, Measure.real, Measure.real, measure_congr hae]

/-- A subset $F \subseteq E$ of `Fin n` is *non-empty and connected in $E$*. -/
def IsConnectedIn {n : ℕ} (E F : Finset (Fin n)) : Prop :=
  F.Nonempty ∧ F ⊆ E ∧ ∀ i ∈ F, ∀ j ∈ F, ∀ k ∈ E, i ≤ k → k ≤ j → k ∈ F

noncomputable instance instDecidableIsConnectedIn {n : ℕ} (E F : Finset (Fin n)) :
    Decidable (IsConnectedIn E F) := by classical exact inferInstance

/-- Set of lines passing through every edge in `F`. -/
noncomputable def linesThroughAll (x y : Tree3) {n : ℕ} (F : Finset (Fin n)) : Set Line3 :=
  ⋂ i ∈ F, edgeLines x y i.1

/-- Set of lines passing through every edge in `F` and no edge in `D`. -/
noncomputable def linesThroughOnly (x y : Tree3) {n : ℕ} (F D : Finset (Fin n)) : Set Line3 :=
  linesThroughAll x y F \ (⋃ i ∈ D, edgeLines x y i.1)

/-- Fastest speed $V_F(\pi)$ of a road passing through every edge of `F`. -/
noncomputable def speedThroughAll (x y : Tree3) {n : ℕ} (π : Measure Road3)
    (F : Finset (Fin n)) : ℝ≥0∞ := fastestSpeedIn π (linesThroughAll x y F ×ˢ Set.univ)

/-- Fastest speed $V_F^D(\pi)$ of a road passing through every edge of `F` and no edge of `D`. -/
noncomputable def speedInOnly (x y : Tree3) {n : ℕ} (π : Measure Road3)
    (F D : Finset (Fin n)) : ℝ≥0∞ := fastestSpeedIn π (linesThroughOnly x y F D ×ˢ Set.univ)

theorem measurableSet_linesThroughAll {x y : Tree3} {n : ℕ} (hdist : tree3.dist x y = n)
    (F : Finset (Fin n)) : MeasurableSet (linesThroughAll x y F) :=
  MeasurableSet.biInter F.countable_toSet fun i _ ↦ measurableSet_edgeLines (hdist ▸ i.2)

theorem measurableSet_linesThroughOnly {x y : Tree3} {n : ℕ} (hdist : tree3.dist x y = n)
    (F D : Finset (Fin n)) : MeasurableSet (linesThroughOnly x y F D) :=
  (measurableSet_linesThroughAll hdist F).diff
    (MeasurableSet.biUnion D.countable_toSet fun i _ ↦ measurableSet_edgeLines (hdist ▸ i.2))

theorem measurable_speedInOnly {x y : Tree3} {n : ℕ} (hdist : tree3.dist x y = n)
    (F D : Finset (Fin n)) : Measurable (fun π : Measure Road3 ↦ speedInOnly x y π F D) :=
  measurable_fastestSpeedIn ((measurableSet_linesThroughOnly hdist F D).prod MeasurableSet.univ)

theorem speedInOnly_le_speedThroughAll (x y : Tree3) {n : ℕ} (π : Measure Road3)
    (F D : Finset (Fin n)) : speedInOnly x y π F D ≤ speedThroughAll x y π F :=
  fastestSpeedIn_mono (Set.prod_mono_left Set.sdiff_subset) π

/-- For every non-empty $F \subseteq \{0, \dots, n-1\}$, $0 < \mu(\text{lines through } F) \le
2^{-\#F}$. -/
theorem lineMeasure_linesThroughAll_bounds {x y : Tree3} {n : ℕ} (hdist : tree3.dist x y = n)
    {F : Finset (Fin n)} (hF : F.Nonempty) :
    0 < lineMeasure (linesThroughAll x y F) ∧
      lineMeasure (linesThroughAll x y F) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(F.card : ℝ))) := by
  let imin := F.min' hF; let imax := F.max' hF
  have himin_lt : imin.1 < tree3.dist x y := hdist ▸ imin.2
  have himax_lt : imax.1 < tree3.dist x y := hdist ▸ imax.2
  have hle_min_max : imin ≤ imax := Finset.min'_le F imax (Finset.max'_mem F hF)
  have hsub_both : linesThroughAll x y F ⊆
      linePassesBoth (geoEdgeStart x y imin.1) (geoEdgeEnd x y imax.1) := by
    intro ℓ hℓ; simp only [linesThroughAll, Set.mem_iInter] at hℓ
    exact mem_linePassesBoth_iff.mpr
      ⟨(mem_linePassesBoth_iff.mp (hℓ imin (Finset.min'_mem F hF))).1,
       (mem_linePassesBoth_iff.mp (hℓ imax (Finset.max'_mem F hF))).2⟩
  have hsub_xy : linePassesBoth x y ⊆ linesThroughAll x y F := by
    intro ℓ hℓ
    simp only [linesThroughAll, Set.mem_iInter, edgeLines, mem_linePassesBoth_iff] at hℓ ⊢
    intro i _; have hi_lt : i.1 < tree3.dist x y := hdist ▸ i.2
    have hi1 := mem_uniquePath_geodesicVert_support (x := x) (y := y)
      (Nat.zero_le i.1) hi_lt.le le_rfl
    have hi2 := mem_uniquePath_geodesicVert_support (x := x) (y := y)
      (Nat.zero_le (i.1 + 1)) (Nat.succ_le_of_lt hi_lt) le_rfl
    rw [geodesicVert_zero, geodesicVert_dist] at hi1 hi2
    exact ⟨mem_lineVerts_of_mem_uniquePath hℓ.1 hℓ.2 hi1,
      mem_lineVerts_of_mem_uniquePath hℓ.1 hℓ.2 hi2⟩
  have hne_endpoints : geoEdgeStart x y imin.1 ≠ geoEdgeEnd x y imax.1 := fun heq ↦ by
    have hd0 : tree3.dist (geoEdgeStart x y imin.1) (geoEdgeEnd x y imax.1) = 0 := by
      rw [heq, SimpleGraph.dist_self]
    rw [geoEdgeStart, geoEdgeEnd, dist_geodesicVert (by omega) (by omega)] at hd0; omega
  rcases eq_or_ne x y with rfl | hxy_ne
  · rw [SimpleGraph.dist_self] at hdist; omega
  have hpos : 0 < lineMeasure (linesThroughAll x y F) := lt_of_lt_of_le
    (by rw [lineMeasure_linePassesBoth hxy_ne]; exact ENNReal.ofReal_pos.mpr (by positivity))
    (measure_mono hsub_xy)
  have hcard_le : F.card ≤ imax.1 + 1 - imin.1 := by
    have himg_sub : F.image Fin.val ⊆ Finset.Icc imin.1 imax.1 := fun m hm ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le F k hk, Finset.le_max' F k hk⟩
    rw [← Finset.card_image_of_injective F Fin.val_injective]
    exact (Finset.card_le_card himg_sub).trans (by simp)
  refine ⟨hpos, (measure_mono hsub_both).trans ?_⟩
  rw [lineMeasure_linePassesBoth hne_endpoints, geoEdgeStart, geoEdgeEnd,
    dist_geodesicVert (by omega) (by omega)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (neg_le_neg (Nat.cast_le.mpr hcard_le)))

/-- Tail bound $\mathbb{P}(V_F \ge v) \le 2^{-\#F} v^{-(\beta - 1)}$ using
$1 - e^{-\lambda} \le \lambda$. -/
theorem roadPoissonLaw_real_le_speedThroughAll {β v : ℝ} (hβ : 1 < β) (hv : 0 < v)
    {x y : Tree3} {n : ℕ} (hdist : tree3.dist x y = n) {F : Finset (Fin n)} (hF : F.Nonempty) :
    (roadPoissonLaw β).real {π | ENNReal.ofReal v ≤ speedThroughAll x y π F} ≤
      (2 : ℝ) ^ (-(F.card : ℝ)) * v ^ (-(β - 1)) := by
  obtain ⟨hpos_μ, hle_μ⟩ := lineMeasure_linesThroughAll_bounds hdist hF
  have hfin_μ : lineMeasure (linesThroughAll x y F) < ⊤ := hle_μ.trans_lt ENNReal.ofReal_lt_top
  set m : ℝ := (lineMeasure (linesThroughAll x y F)).toReal
  have hm_pos : 0 < m := ENNReal.toReal_pos hpos_μ.ne' hfin_μ.ne
  have hm_le : m ≤ (2 : ℝ) ^ (-(F.card : ℝ)) := by
    simpa [m, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(F.card : ℝ)))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_μ
  let v₀ : SpeedPos := ⟨v, hv⟩; have hmeas_lt : MeasurableSet
      {π : Measure Road3 | speedThroughAll x y π F < ENNReal.ofReal v₀.1} :=
    measurableSet_lt (measurable_fastestSpeedIn
      ((measurableSet_linesThroughAll hdist F).prod MeasurableSet.univ)) measurable_const
  rw [show {π : Measure Road3 | ENNReal.ofReal v ≤ speedThroughAll x y π F} =
      {π : Measure Road3 | speedThroughAll x y π F < ENNReal.ofReal v₀.1}ᶜ by ext π; simp [v₀],
    Measure.real, measure_compl hmeas_lt (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ _)) (measure_ne_top _ _),
    measure_univ, ENNReal.toReal_one, ← Measure.real]
  dsimp only [speedThroughAll]
  rw [roadPoissonLaw_real_fastestSpeedIn_lt hβ hm_pos (measurableSet_linesThroughAll hdist F)
    (ENNReal.ofReal_toReal hfin_μ.ne).symm v₀]
  have hexp_le : 1 - Real.exp (-(m * v ^ (-(β - 1)))) ≤ m * v ^ (-(β - 1)) := by
    linarith [Real.add_one_le_exp (-(m * v ^ (-(β - 1))))]
  exact hexp_le.trans (mul_le_mul_of_nonneg_right hm_le (Real.rpow_nonneg hv.le _))

private lemma fastestSpeedIn_restrict_of_subset {A B : Set Road3} (hAB : A ⊆ B)
    (hB : MeasurableSet B) (π : Measure Road3) :
    fastestSpeedIn (π.restrict B) A = fastestSpeedIn π A := by
  change (⨆ (q : ℚ) (hq : 0 < q) (_ : 0 < (π.restrict B) (A ∩ (Set.univ ×ˢ
      Set.Ici (⟨(q : ℝ), Rat.cast_pos.mpr hq⟩ : SpeedPos)))), ENNReal.ofReal (q : ℝ)) =
    ⨆ (q : ℚ) (hq : 0 < q) (_ : 0 < π (A ∩ (Set.univ ×ˢ
      Set.Ici (⟨(q : ℝ), Rat.cast_pos.mpr hq⟩ : SpeedPos)))), ENNReal.ofReal (q : ℝ)
  refine iSup_congr fun q ↦ iSup_congr fun _ ↦ ?_
  rw [Measure.restrict_apply' hB, Set.inter_eq_left.mpr (Set.inter_subset_left.trans hAB)]

/-- Independence of $V_F^{E \setminus F}$ and $\sum_{i \in E \setminus F} V_{e_i}^{-1}$ under
`roadPoissonLaw β`, via `TauCeti.Probability.IsPoissonRandomMeasure.indepFun_restrict`. -/
theorem indepFun_speedInOnly_edgePassTimeSum {β : ℝ} {x y : Tree3} {n : ℕ}
    (hdist : tree3.dist x y = n) (E F : Finset (Fin n)) :
    IndepFun (fun π : Measure Road3 ↦ speedInOnly x y π F (E \ F))
      (fun π : Measure Road3 ↦ edgePassTimeSum x y π (E \ F)) (roadPoissonLaw β) := by
  let B₁ := linesThroughOnly x y F (E \ F) ×ˢ (Set.univ : Set SpeedPos)
  let B₂ := (⋃ i ∈ E \ F, edgeLines x y i.1) ×ˢ (Set.univ : Set SpeedPos)
  have hB₁ : MeasurableSet B₁ :=
    (measurableSet_linesThroughOnly hdist F (E \ F)).prod MeasurableSet.univ
  have hB₂ : MeasurableSet B₂ := (MeasurableSet.biUnion (E \ F).countable_toSet fun i _ ↦
    measurableSet_edgeLines (hdist ▸ i.2)).prod MeasurableSet.univ
  have hdisj : Disjoint B₁ B₂ := by
    rw [Set.disjoint_left]; rintro ⟨ℓ, _⟩ ⟨hℓ1, _⟩ ⟨hℓ2, _⟩; exact hℓ1.2 hℓ2
  let g₁ : Measure Road3 → ℝ≥0∞ := fun μ ↦ fastestSpeedIn μ B₁; let g₂ : Measure Road3 → ℝ≥0∞ :=
    fun μ ↦ ∑ i ∈ E \ F, (fastestSpeedIn μ (edgeLines x y i.1 ×ˢ Set.univ))⁻¹
  have heq₁ : (fun π : Measure Road3 ↦ speedInOnly x y π F (E \ F)) =
      g₁ ∘ (fun π ↦ π.restrict B₁) :=
    funext fun π ↦ (fastestSpeedIn_restrict_of_subset Set.Subset.rfl hB₁ π).symm
  have heq₂ : (fun π : Measure Road3 ↦ edgePassTimeSum x y π (E \ F)) =
      g₂ ∘ (fun π ↦ π.restrict B₂) := by
    ext π
    change ∑ i ∈ E \ F, (fastestSpeedIn π (edgeLines x y i.1 ×ˢ Set.univ))⁻¹ =
      ∑ i ∈ E \ F, (fastestSpeedIn (π.restrict B₂) (edgeLines x y i.1 ×ˢ Set.univ))⁻¹
    exact Finset.sum_congr rfl fun i hi ↦ congrArg Inv.inv (fastestSpeedIn_restrict_of_subset
        (Set.prod_mono_left fun ℓ hℓ ↦ Set.mem_biUnion hi hℓ) hB₂ π).symm
  rw [heq₁, heq₂]
  exact ((isPoissonRandomMeasure_roadPoissonLaw β).indepFun_restrict hB₁ hB₂ hdisj).comp
    (measurable_fastestSpeedIn hB₁) (Finset.measurable_sum (E \ F) fun i _ ↦
      (measurable_fastestSpeedIn ((measurableSet_edgeLines (hdist ▸ i.2)).prod
        MeasurableSet.univ)).inv)

private lemma measurable_restrict_set {A : Set Road3} (hA : MeasurableSet A) :
    Measurable (fun π : Measure Road3 ↦ π.restrict A) :=
  Measure.measurable_of_measurable_coe _ fun S hS ↦ by
    rw [show (fun π : Measure Road3 ↦ (π.restrict A) S) = fun π ↦ π (S ∩ A) from
      funext fun π ↦ Measure.restrict_apply hS]
    exact Measure.measurable_coe (hS.inter hA)

private lemma restrict_roadPoissonLaw_eq_finitePoissonLawOf {β : ℝ} {A : Set Road3}
    (hA : MeasurableSet A) (hνA : roadIntensity β A < ⊤) :
    (roadPoissonLaw β).map (fun π : Measure Road3 ↦ π.restrict A) =
      ((roadIntensity β).restrict A).finitePoissonLawOf := by
  let ΛA : Measure Road3 := (roadIntensity β).restrict A
  have hfin : IsFiniteMeasure ΛA := ⟨by rw [Measure.restrict_apply_univ]; exact hνA⟩
  have hp1 : TauCeti.Probability.IsPoissonRandomMeasure
      ((roadPoissonLaw β).map (fun π : Measure Road3 ↦ π.restrict A)) id ΛA := by
    refine TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
      fun f hf ↦ ?_
    rw [Measure.laplaceFunctional_map _ (measurable_restrict_set hA) measurable_id hf,
      show (roadPoissonLaw β).laplaceFunctional (id ∘ fun π : Measure Road3 ↦ π.restrict A) f =
        (roadPoissonLaw β).laplaceFunctional id (A.indicator f) by
        simp only [Measure.laplaceFunctional_def, Function.comp_apply, id_eq]
        exact lintegral_congr fun π ↦ congrArg (fun z : ℝ≥0 ↦ (z : ℝ≥0∞))
          (congrArg ENNReal.expNeg (lintegral_indicator hA f).symm)]
    change (roadIntensity β).poissonLaw.laplaceFunctional id (A.indicator f) = _
    rw [(roadIntensity β).laplaceFunctional_poissonLaw (hf.indicator hA)]; congr 2
    have hind : (fun x : Road3 ↦ 1 - (ENNReal.expNeg (A.indicator f x) : ℝ≥0∞)) =
        A.indicator (fun x ↦ 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) := by
      ext x; by_cases hx : x ∈ A <;> simp [hx]
    rw [hind, lintegral_indicator hA]
  have hp2 := TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional
    (P := ΛA.finitePoissonLawOf) (Λ := ΛA) measurable_id
    (fun _ hf ↦ ΛA.laplaceFunctional_finitePoissonLawOf hf)
  have hmap_eq := (hp1.identDistrib hp2).map_eq; rwa [Measure.map_id, Measure.map_id] at hmap_eq

private lemma finset_sum_dirac_apply {X : Type*} [MeasurableSpace X] (K : ℕ) (r : ℕ → X)
    (S : Set X) : (∑ a ∈ Finset.range K, Measure.dirac (r a)) S =
      ∑ a ∈ Finset.range K, Measure.dirac (r a) S := by
  induction K with | zero => simp | succ K ih => simp [Finset.sum_range_succ, ih]

private lemma ofReal_le_fastestSpeedIn_of_rat_pos (π : Measure Road3) (E : Set Road3) {u : ℝ}
    (hu : 0 < u) (hrat : ∀ q : ℚ, (hq : 0 < q) → (q : ℝ) < u →
      0 < π (E ∩ (Set.univ ×ˢ Set.Ici (⟨(q : ℝ), Rat.cast_pos.mpr hq⟩ : SpeedPos)))) :
    ENNReal.ofReal u ≤ fastestSpeedIn π E := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn
    (max_lt (half_lt_self hu) (sub_lt_self u (NNReal.coe_pos.mpr hε)))
  have hq_pos : 0 < q :=
    Rat.cast_pos.mp (lt_trans (half_pos hu) (lt_of_le_of_lt (le_max_left _ _) hq_lo))
  have hle_q : ENNReal.ofReal (q : ℝ) ≤ fastestSpeedIn π E :=
    le_iSup₂_of_le q hq_pos (le_iSup (fun _ ↦ ENNReal.ofReal (q : ℝ)) (hrat q hq_pos hq_hi))
  calc ENNReal.ofReal u ≤ ENNReal.ofReal ((q : ℝ) + (ε : ℝ)) :=
        ENNReal.ofReal_le_ofReal (by linarith [le_max_right (u / 2) (u - (ε : ℝ))])
    _ = ENNReal.ofReal (q : ℝ) + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (Rat.cast_nonneg.mpr hq_pos.le) (NNReal.coe_nonneg ε),
          ENNReal.ofReal_coe_nnreal]
    _ ≤ fastestSpeedIn π E + (ε : ℝ≥0∞) := add_le_add_left hle_q _

private lemma dirac_sum_mem_goodMu {x y : Tree3} {n : ℕ} {E : Finset (Fin n)} {v₀ v₁ : SpeedPos}
    (hv1 : v₁.1 = v₀.1 / 2) {A : Set Road3} (hA : A = (⋃ i ∈ E, edgeLines x y i.1) ×ˢ Set.Ici v₁)
    (hA_meas : MeasurableSet A) (hdist : tree3.dist x y = n) (p : ℕ × (ℕ → Road3))
    (hmem : ∀ a : ℕ, p.2 a ∈ A) :
    let μ := ∑ a ∈ Finset.range p.1, Measure.dirac (p.2 a)
    fastestSpeedIn μ A < ENNReal.ofReal v₀.1 ∨ ∃ F ∈ E.powerset.filter (IsConnectedIn E),
      ∀ q : ℚ, (hq : 0 < q) → (q : ℝ) < v₀.1 → 0 < μ (linesThroughOnly x y F (E \ F) ×ˢ
        Set.Ici (⟨(q : ℝ), Rat.cast_pos.mpr hq⟩ : SpeedPos)) := by
  intro μ
  by_cases hK : p.1 = 0
  · refine Or.inl (lt_of_le_of_lt
      (fastestSpeedIn_le_of_measure_eq_zero (v₀ := v₁) (by simp [μ, hK]))
      ((ENNReal.ofReal_lt_ofReal_iff v₀.2).mpr (by rw [hv1]; exact half_lt_self v₀.2)))
  obtain ⟨a_star, ha_mem, ha_max⟩ := Finset.exists_max_image (Finset.range p.1)
    (fun a ↦ (p.2 a).2.1) ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hK)⟩
  let r_star : Road3 := p.2 a_star
  by_cases hlt_v0 : r_star.2.1 < v₀.1
  · refine Or.inl ?_
    have hw_pos : 0 < (max v₁.1 r_star.2.1 + v₀.1) / 2 := by
      have : 0 < v₁.1 := v₁.2; have := le_max_left v₁.1 r_star.2.1; linarith
    let w : SpeedPos := ⟨(max v₁.1 r_star.2.1 + v₀.1) / 2, hw_pos⟩
    refine lt_of_le_of_lt (fastestSpeedIn_le_of_measure_eq_zero (v₀ := w) ?_)
      ((ENNReal.ofReal_lt_ofReal_iff v₀.2).mpr (by
        dsimp only [w]; have hv1lt : v₁.1 < v₀.1 := by rw [hv1]; exact half_lt_self v₀.2
        linarith [max_lt hv1lt hlt_v0]))
    rw [show μ = ∑ a ∈ Finset.range p.1, Measure.dirac (p.2 a) from rfl, finset_sum_dirac_apply]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hnot : p.2 a ∉ A ∩ (Set.univ ×ˢ Set.Ici w) := fun h ↦ by
      have h1 := ha_max a ha; have h2 : w.1 ≤ (p.2 a).2.1 := h.2.2
      dsimp only [w] at h2; linarith [le_max_right v₁.1 r_star.2.1]
    rw [Measure.dirac_apply' _
      (hA_meas.inter (MeasurableSet.univ.prod (measurableSet_Ici_speedPos w))),
      Set.indicator_of_notMem hnot]
  · push Not at hlt_v0; refine Or.inr ?_
    let F : Finset (Fin n) := by classical exact E.filter (fun i ↦ r_star.1 ∈ edgeLines x y i.1)
    have hF_mem : ∀ i, i ∈ F ↔ i ∈ E ∧ r_star.1 ∈ edgeLines x y i.1 := fun i ↦ by simp [F]
    have hF_ne : F.Nonempty := by
      obtain ⟨i, hiE, hiℓ⟩ := Set.mem_iUnion₂.mp (hA ▸ hmem a_star).1
      exact ⟨i, (hF_mem i).mpr ⟨hiE, hiℓ⟩⟩
    have hF_conn : IsConnectedIn E F := by
      refine ⟨hF_ne, fun i hi ↦ ((hF_mem i).mp hi).1, fun i hi j hj k hkE hik hkj ↦ ?_⟩
      rw [hF_mem] at hi hj ⊢; exact ⟨hkE, mem_linePassesBoth_iff.mpr
        ⟨mem_lineVerts_of_mem_uniquePath (mem_linePassesBoth_iff.mp hi.2).1
          (mem_linePassesBoth_iff.mp hj.2).2
          (mem_uniquePath_geodesicVert_support hik (by omega) (by omega)),
        mem_lineVerts_of_mem_uniquePath (mem_linePassesBoth_iff.mp hi.2).1
          (mem_linePassesBoth_iff.mp hj.2).2
          (mem_uniquePath_geodesicVert_support (by omega) (by omega) (by omega))⟩⟩
    refine ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hF_conn.2.1, hF_conn⟩, ?_⟩
    intro q hq hqv; let qsp : SpeedPos := ⟨(q : ℝ), Rat.cast_pos.mpr hq⟩
    have hr_mem : r_star ∈ linesThroughOnly x y F (E \ F) ×ˢ Set.Ici qsp := by
      refine ⟨⟨?_, ?_⟩, hqv.le.trans hlt_v0⟩
      · simp only [linesThroughAll, Set.mem_iInter]; exact fun i hi ↦ ((hF_mem i).mp hi).2
      · simp only [Set.mem_iUnion, Finset.mem_sdiff, not_exists]
        exact fun i hi hiℓ ↦ hi.2 ((hF_mem i).mpr ⟨hi.1, hiℓ⟩)
    rw [show μ = ∑ a ∈ Finset.range p.1, Measure.dirac (p.2 a) from rfl, finset_sum_dirac_apply]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) ha_mem)
    rw [Measure.dirac_apply' _ ((measurableSet_linesThroughOnly hdist F (E \ F)).prod
      (measurableSet_Ici_speedPos qsp)), Set.indicator_of_mem hr_mem]
    exact zero_lt_one

/-- Almost sure decomposition (`3_1.tex:692-696`): on $\{\sum_{i \in E} V_{e_i}^{-1} \le t\}$
($E \neq \emptyset$, $t > 0$), a.s. the fastest road hitting $E$ yields a non-empty connected
subset $F \subseteq E$ with $V_F^{E \setminus F} \ge \#E / t$ and
$\sum_{i \in E \setminus F} V_{e_i}^{-1} \le t$. -/
theorem ae_bddEvent_imp_exists_connected {β t : ℝ} (hβ : 1 < β) (ht : 0 < t) {n : ℕ}
    {x y : Tree3} (hdist : tree3.dist x y = n) {E : Finset (Fin n)} (hE : E.Nonempty) :
    ∀ᵐ π ∂roadPoissonLaw β, π ∈ bddEvent x y t E → ∃ F ∈ E.powerset.filter (IsConnectedIn E),
          ENNReal.ofReal ((E.card : ℝ) / t) ≤ speedInOnly x y π F (E \ F) ∧
            π ∈ bddEvent x y t (E \ F) := by
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE.card_pos
  have hv0_pos : (0 : ℝ) < (E.card : ℝ) / t := div_pos hE_pos ht
  let v₀ : SpeedPos := ⟨(E.card : ℝ) / t, hv0_pos⟩
  let v₁ : SpeedPos := ⟨v₀.1 / 2, half_pos hv0_pos⟩
  let A : Set Road3 := (⋃ i ∈ E, edgeLines x y i.1) ×ˢ Set.Ici v₁
  have hA_meas : MeasurableSet A := (MeasurableSet.biUnion E.countable_toSet fun i _ ↦
    measurableSet_edgeLines (hdist ▸ i.2)).prod (measurableSet_Ici_speedPos v₁)
  have hνA : roadIntensity β A < ⊤ := by
    rw [roadIntensity_def, Measure.prod_prod, speedMeasure_Ici hβ v₁]
    refine ENNReal.mul_lt_top ((measure_biUnion_finset_le E _).trans_lt
      (ENNReal.sum_lt_top.mpr fun i _ ↦ ?_)) ENNReal.ofReal_lt_top
    rw [edgeLines, lineMeasure_linePassesBoth (ne_geoEdge (hdist ▸ i.2))]
    exact ENNReal.ofReal_lt_top
  let ΛA : Measure Road3 := (roadIntensity β).restrict A
  have hfin_ΛA : IsFiniteMeasure ΛA := ⟨by rw [Measure.restrict_apply_univ]; exact hνA⟩
  let GoodMu : Set (Measure Road3) :=
    {μ | fastestSpeedIn μ A < ENNReal.ofReal v₀.1 ∨ ∃ F ∈ E.powerset.filter (IsConnectedIn E),
        ∀ q : ℚ, (hq : 0 < q) → (q : ℝ) < v₀.1 → 0 < μ (linesThroughOnly x y F (E \ F) ×ˢ
            Set.Ici (⟨(q : ℝ), Rat.cast_pos.mpr hq⟩ : SpeedPos))}
  have hGoodMu_meas : MeasurableSet GoodMu := by
    rw [show GoodMu = {μ : Measure Road3 | fastestSpeedIn μ A < ENNReal.ofReal v₀.1} ∪
        ⋃ F ∈ E.powerset.filter (IsConnectedIn E), ⋂ (q : ℚ) (hq : 0 < q) (_ : (q : ℝ) < v₀.1),
          {μ : Measure Road3 | 0 < μ (linesThroughOnly x y F (E \ F) ×ˢ
            Set.Ici (⟨(q : ℝ), Rat.cast_pos.mpr hq⟩ : SpeedPos))} by ext μ; simp [GoodMu]]
    exact (measurableSet_lt (measurable_fastestSpeedIn hA_meas) measurable_const).union
      (MeasurableSet.biUnion (Finset.countable_toSet _) fun F _ ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt measurable_const
          (Measure.measurable_coe ((measurableSet_linesThroughOnly hdist F (E \ F)).prod
            (measurableSet_Ici_speedPos _))))
  have hae_goodMu : ∀ᵐ π ∂roadPoissonLaw β, π.restrict A ∈ GoodMu := by
    rw [ae_iff]
    change (roadPoissonLaw β) ((fun π : Measure Road3 ↦ π.restrict A) ⁻¹' GoodMuᶜ) = 0
    rw [← Measure.map_apply (measurable_restrict_set hA_meas) hGoodMu_meas.compl,
      restrict_roadPoissonLaw_eq_finitePoissonLawOf (β := β) hA_meas hνA]
    by_cases hΛ0 : ΛA = 0
    · dsimp only [ΛA] at hΛ0
      rw [hΛ0, Measure.finitePoissonLawOf_zero, Measure.dirac_apply' _ hGoodMu_meas.compl]
      have h0_mem : (0 : Measure Road3) ∈ GoodMu := Or.inl (lt_of_le_of_lt
        (fastestSpeedIn_le_of_measure_eq_zero (v₀ := v₁) rfl)
        ((ENNReal.ofReal_lt_ofReal_iff hv0_pos).mpr (half_lt_self hv0_pos)))
      simp [h0_mem]
    · have _ : NeZero ΛA := ⟨hΛ0⟩; let Q : Measure Road3 := (ΛA Set.univ)⁻¹ • ΛA
      let φ : ℕ × (ℕ → Road3) → Measure Road3 :=
        fun p ↦ ∑ a ∈ Finset.range p.1, Measure.dirac (p.2 a)
      have hφ_meas : Measurable φ := measurable_from_prod_countable_right fun K ↦
        Finset.measurable_sum (Finset.range K) fun a _ ↦
          Measure.measurable_dirac.comp (measurable_pi_apply a)
      rw [Measure.finitePoissonLawOf_def,
        TauCeti.Probability.finitePoissonLaw_eq_map_prod_infinitePi,
        Measure.map_apply hφ_meas hGoodMu_meas.compl]
      refine measure_mono_null (s := φ ⁻¹' GoodMuᶜ) (t := {p | ∀ a : ℕ, p.2 a ∈ A}ᶜ)
        (fun p hp hmem ↦ hp (dirac_sum_mem_goodMu rfl rfl hA_meas hdist p hmem)) ?_
      have hQ_compl : Q Aᶜ = 0 := by simp [Q, ΛA, Measure.restrict_apply hA_meas.compl]
      rw [show {p : ℕ × (ℕ → Road3) | ∀ a : ℕ, p.2 a ∈ A}ᶜ =
          ⋃ a : ℕ, Set.univ ×ˢ ((fun f : ℕ → Road3 ↦ f a) ⁻¹' Aᶜ) by ext p; simp]
      refine measure_iUnion_null fun a ↦ ?_
      have hmp := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) a).map_eq
      rw [Measure.prod_prod, ← Measure.map_apply (measurable_pi_apply a) hA_meas.compl, hmp]
      exact mul_eq_zero_of_right _ hQ_compl
  have hae_fin : ∀ᵐ π ∂roadPoissonLaw β, ∀ i : Fin n, edgeSpeed x y π i.1 < ⊤ :=
    ae_all_iff.mpr fun i ↦ by
      filter_upwards [ae_fastestSpeedBetween_adj_pos_and_lt_top hβ
        (adj_geoEdge (by omega : i.1 < tree3.dist x y))] with π hπ; exact hπ.2
  filter_upwards [hae_goodMu, hae_fin] with π hgood hfin hbdd
  obtain ⟨i₀, hi₀E, hi₀_max⟩ := Finset.exists_max_image E
    (fun i ↦ (edgeSpeed x y π i.1).toReal) hE
  let M : ℝ≥0∞ := edgeSpeed x y π i₀.1; have hM_lt : M < ⊤ := hfin i₀
  have hle_M : ∀ i ∈ E, edgeSpeed x y π i.1 ≤ M := fun i hi ↦ by
    rw [← ENNReal.ofReal_toReal (hfin i).ne, ← ENNReal.ofReal_toReal hM_lt.ne]
    exact ENNReal.ofReal_le_ofReal (hi₀_max i hi)
  have hM_pos : 0 < M := by
    by_contra h0; push Not at h0
    have htop : edgePassTimeSum x y π E = ⊤ := eq_top_iff.mpr (le_trans
      (by simp [M, nonpos_iff_eq_zero.mp h0]) (Finset.single_le_sum (fun _ _ ↦ zero_le) hi₀E))
    have hle : edgePassTimeSum x y π E ≤ ENNReal.ofReal t := hbdd
    rw [htop] at hle; exact not_lt_of_ge hle ENNReal.ofReal_lt_top
  have hv₀_le_M : ENNReal.ofReal v₀.1 ≤ M := by
    have hsum_ge : (E.card : ℝ≥0∞) * M⁻¹ ≤ ENNReal.ofReal t := calc
      (E.card : ℝ≥0∞) * M⁻¹ = ∑ _i ∈ E, M⁻¹ := by simp
      _ ≤ ∑ i ∈ E, (edgeSpeed x y π i.1)⁻¹ :=
          Finset.sum_le_sum fun i hi ↦ ENNReal.inv_le_inv.mpr (hle_M i hi)
      _ ≤ ENNReal.ofReal t := hbdd
    rw [show ENNReal.ofReal v₀.1 = (E.card : ℝ≥0∞) / ENNReal.ofReal t by
        rw [ENNReal.ofReal_div_of_pos ht, ENNReal.ofReal_natCast],
      ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top]
    have hmul := mul_le_mul_left hsum_ge M
    rwa [mul_assoc, ENNReal.inv_mul_cancel hM_pos.ne' hM_lt.ne, mul_one, mul_comm] at hmul
  have hv₁_le_res : ENNReal.ofReal v₁.1 ≤ fastestSpeedIn (π.restrict A) A := by
    have hpos_v1 : 0 < π (edgeLines x y i₀.1 ×ˢ Set.univ ∩ (Set.univ ×ˢ Set.Ici v₁)) := by
      by_contra h0; push Not at h0
      exact not_lt_of_ge (fastestSpeedIn_le_of_measure_eq_zero (nonpos_iff_eq_zero.mp h0))
        (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hv0_pos).mpr (half_lt_self hv0_pos))
          hv₀_le_M)
    refine ofReal_le_fastestSpeedIn_of_rat_pos (π.restrict A) A (half_pos hv0_pos) fun q hq hh ↦ ?_
    have hsub : edgeLines x y i₀.1 ×ˢ Set.univ ∩ (Set.univ ×ˢ Set.Ici v₁) ⊆
        A ∩ (Set.univ ×ˢ Set.Ici (⟨(q : ℝ), Rat.cast_pos.mpr hq⟩ : SpeedPos)) :=
      fun ⟨_, _⟩ ⟨⟨hℓ, _⟩, ⟨_, hv⟩⟩ ↦ ⟨⟨Set.mem_biUnion hi₀E hℓ, hv⟩, trivial, hh.le.trans hv⟩
    rw [Measure.restrict_apply' hA_meas]
    exact lt_of_lt_of_le hpos_v1 (measure_mono fun r hr ↦ ⟨hsub hr, (hsub hr).1⟩)
  have hM_le_res : M ≤ fastestSpeedIn (π.restrict A) A := by
    refine iSup₂_le fun q hq ↦ iSup_le fun hpos ↦ ?_
    by_cases hqv1 : (q : ℝ) ≤ v₁.1
    · exact (ENNReal.ofReal_le_ofReal hqv1).trans hv₁_le_res
    · push Not at hqv1; refine le_iSup₂_of_le q hq (le_iSup (fun _ ↦ ENNReal.ofReal (q : ℝ)) ?_)
      have hsub : edgeLines x y i₀.1 ×ˢ Set.univ ∩
          (Set.univ ×ˢ Set.Ici (⟨(q : ℝ), Rat.cast_pos.mpr hq⟩ : SpeedPos)) ⊆
          A ∩ (Set.univ ×ˢ Set.Ici (⟨(q : ℝ), Rat.cast_pos.mpr hq⟩ : SpeedPos)) :=
        fun ⟨_, _⟩ ⟨⟨hℓ, _⟩, ⟨_, hv⟩⟩ ↦ ⟨⟨Set.mem_biUnion hi₀E hℓ, hqv1.le.trans hv⟩, trivial, hv⟩
      rw [Measure.restrict_apply' hA_meas]
      exact lt_of_lt_of_le hpos (measure_mono fun r hr ↦ ⟨hsub hr, (hsub hr).1⟩)
  rcases hgood with hlt_res | ⟨F, hF_mem, hF_rat⟩
  · exact False.elim (not_lt_of_ge (hv₀_le_M.trans hM_le_res) hlt_res)
  · refine ⟨F, hF_mem, ?_, ?_⟩
    · refine ofReal_le_fastestSpeedIn_of_rat_pos π _ hv0_pos fun q hq hq_hi ↦ ?_
      have hpos_q := hF_rat q hq hq_hi; rw [Measure.restrict_apply' hA_meas] at hpos_q
      exact lt_of_lt_of_le hpos_q (measure_mono fun r hr ↦ ⟨⟨hr.1.1, trivial⟩, trivial, hr.1.2⟩)
    · dsimp only [bddEvent, Set.mem_ofPred_eq, edgePassTimeSum] at hbdd ⊢
      exact (Finset.sum_le_sum_of_subset Finset.sdiff_subset).trans hbdd

/-- **Kahn's recursion (`\eqref{eq:reckahn}`)**: for non-empty $E \subseteq \{0, \dots, n-1\}$,
$a(E) \le \sum_{F \subseteq E \text{ conn.}} 2^{-\#F} (t / \#E)^{\beta - 1} a(E \setminus F)$. -/
theorem bddProb_recursion {β t : ℝ} (hβ : 1 < β) (ht : 0 < t) {n : ℕ}
    {x y : Tree3} (hdist : tree3.dist x y = n) {E : Finset (Fin n)} (hE : E.Nonempty) :
    bddProb β t x y E ≤ ∑ F ∈ E.powerset.filter (IsConnectedIn E),
        (2 : ℝ) ^ (-(F.card : ℝ)) * (t / (E.card : ℝ)) ^ (β - 1) * bddProb β t x y (E \ F) := by
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE.card_pos
  let S (F : Finset (Fin n)) : Set (Measure Road3) :=
    {π | ENNReal.ofReal ((E.card : ℝ) / t) ≤ speedInOnly x y π F (E \ F)} ∩ bddEvent x y t (E \ F)
  have hsub_ae : bddEvent x y t E ≤ᵐ[roadPoissonLaw β]
      ⋃ F ∈ E.powerset.filter (IsConnectedIn E), S F := by
    filter_upwards [ae_bddEvent_imp_exists_connected hβ ht hdist hE] with π hπ hbdd
    obtain ⟨F, hF, h1, h2⟩ := hπ hbdd; exact Set.mem_biUnion hF ⟨h1, h2⟩
  refine ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)).trans
    (measureReal_biUnion_finset_le _ _)).trans (Finset.sum_le_sum fun F hF ↦ ?_)
  have hF_conn : IsConnectedIn E F := (Finset.mem_filter.mp hF).2; have hinter :=
    (indepFun_speedInOnly_edgePassTimeSum (β := β) hdist E F).measure_inter_preimage_eq_mul
      (Set.Ici (ENNReal.ofReal ((E.card : ℝ) / t))) (Set.Iic (ENNReal.ofReal t))
      measurableSet_Ici measurableSet_Iic
  have hprod : (roadPoissonLaw β).real (S F) = (roadPoissonLaw β).real
        {π | ENNReal.ofReal ((E.card : ℝ) / t) ≤ speedInOnly x y π F (E \ F)} *
        bddProb β t x y (E \ F) := by
    simp only [Measure.real, bddProb, bddEvent]; rw [← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal hinter
  rw [hprod]; refine mul_le_mul_of_nonneg_right ?_ (bddProb_nonneg β t x y (E \ F))
  have hmono_only : (roadPoissonLaw β).real
      {π | ENNReal.ofReal ((E.card : ℝ) / t) ≤ speedInOnly x y π F (E \ F)} ≤
      (roadPoissonLaw β).real
      {π | ENNReal.ofReal ((E.card : ℝ) / t) ≤ speedThroughAll x y π F} :=
    measureReal_mono fun _ h ↦ h.trans (speedInOnly_le_speedThroughAll x y _ F (E \ F))
  refine hmono_only.trans ?_
  have htail := roadPoissonLaw_real_le_speedThroughAll hβ (div_pos hE_pos ht) hdist hF_conn.1
  rwa [Real.rpow_neg (div_nonneg hE_pos.le ht.le),
    ← Real.inv_rpow (div_nonneg hE_pos.le ht.le), inv_div] at htail

/-- Reindexed recursion (`3_1.tex:706`): $E' \subseteq E$ with $E \setminus E'$ connected in $E$. -/
def IsConnectedDiff {n : ℕ} (E E' : Finset (Fin n)) : Prop :=
  E' ⊆ E ∧ IsConnectedIn E (E \ E')

noncomputable instance instDecidableIsConnectedDiff {n : ℕ} (E E' : Finset (Fin n)) :
    Decidable (IsConnectedDiff E E') := by classical exact inferInstance

theorem bddProb_recursion_compl {β t : ℝ} (hβ : 1 < β) (ht : 0 < t) {n : ℕ}
    {x y : Tree3} (hdist : tree3.dist x y = n) {E : Finset (Fin n)} (hE : E.Nonempty) :
    bddProb β t x y E ≤ ∑ E' ∈ E.powerset.filter (IsConnectedDiff E),
        (2 : ℝ) ^ (-((E.card - E'.card : ℕ) : ℝ)) *
          (t / (E.card : ℝ)) ^ (β - 1) * bddProb β t x y E' := by
  refine (bddProb_recursion hβ ht hdist hE).trans (le_of_eq ?_)
  refine Finset.sum_bij (fun F _ ↦ E \ F) ?_ ?_ ?_ ?_
  · intro F hF; have hFE := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
    rw [Finset.mem_filter, Finset.mem_powerset, IsConnectedDiff, Finset.sdiff_sdiff_eq_self hFE]
    exact ⟨Finset.sdiff_subset, Finset.sdiff_subset, (Finset.mem_filter.mp hF).2⟩
  · intro F₁ hF₁ F₂ hF₂ heq
    have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hF₁).1
    have h2 := Finset.mem_powerset.mp (Finset.mem_filter.mp hF₂).1
    rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, heq]
  · intro E' hE'; have hE'E := Finset.mem_powerset.mp (Finset.mem_filter.mp hE').1
    exact ⟨E \ E', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
      (Finset.mem_filter.mp hE').2.2⟩, Finset.sdiff_sdiff_eq_self hE'E⟩
  · intro F hF; have hFE := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFE, Nat.sub_sub_self (Finset.card_le_card hFE)]

end KahnRecursion

/-! ### 4. Chain Expansion & Combinatorial Counting (`\eqref{eq:propquickco}`) -/

section ChainExpansionAndCounting

/-- A valid chain $E = E_0 \supsetneq E_1 \supsetneq \dots \supsetneq E_j = \emptyset$ of length $j$
with $E_i \setminus E_{i+1}$ connected in $E_i$. -/
def IsValidChain {n : ℕ} (E : Finset (Fin n)) (j : ℕ)
    (c : Fin (j + 1) → Finset (Fin n)) : Prop :=
  c 0 = E ∧ c (Fin.last j) = ∅ ∧ ∀ i : Fin j, IsConnectedDiff (c i.castSucc) (c i.succ)

noncomputable instance instDecidableIsValidChain {n : ℕ} (E : Finset (Fin n)) (j : ℕ)
    (c : Fin (j + 1) → Finset (Fin n)) : Decidable (IsValidChain E j c) := by
  classical exact inferInstance

/-- Finset of all valid chains of length `j` starting at `E`. -/
noncomputable def validChains {n : ℕ} (E : Finset (Fin n)) (j : ℕ) :
    Finset (Fin (j + 1) → Finset (Fin n)) :=
  (Fintype.piFinset (fun _ : Fin (j + 1) ↦ E.powerset)).filter (IsValidChain E j)

private lemma isConnectedDiff_card_lt {n : ℕ} {E E' : Finset (Fin n)}
    (h : IsConnectedDiff E E') : E'.card < E.card := by
  have hsd : (E \ E').card = E.card - E'.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h.1]
  have hpos := h.2.1.card_pos; omega

private lemma validChain_card_strictAnti {n j : ℕ} {E : Finset (Fin n)}
    {c : Fin (j + 1) → Finset (Fin n)} (hc : IsValidChain E j c) :
    ∀ {a b : Fin (j + 1)}, a < b → (c b).card < (c a).card := by
  intro a b hab; have hstep : ∀ d : ℕ, ∀ (hd : a.1 + d + 1 < j + 1),
      (c ⟨a.1 + d + 1, hd⟩).card < (c a).card := by
    intro d; induction d with
    | zero => exact fun _ ↦ isConnectedDiff_card_lt (hc.2.2 ⟨a.1, by omega⟩)
    | succ d ih =>
      exact fun _ ↦ lt_trans (isConnectedDiff_card_lt (hc.2.2 ⟨a.1 + d + 1, by omega⟩))
        (ih (by omega))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab; convert hstep d (hd ▸ b.2)

private lemma validChain_subset_start {n j : ℕ} {E : Finset (Fin n)}
    {c : Fin (j + 1) → Finset (Fin n)} (hc : IsValidChain E j c) (a : Fin (j + 1)) :
    c a ⊆ E := by
  obtain ⟨a', ha'⟩ := a; induction a' with
  | zero => rw [show (⟨0, ha'⟩ : Fin (j + 1)) = 0 from rfl, hc.1]
  | succ k ih => exact (hc.2.2 ⟨k, by omega⟩).1.trans (ih (by omega))

private lemma validChain_length_le_card {n j : ℕ} {E : Finset (Fin n)}
    {c : Fin (j + 1) → Finset (Fin n)} (hc : IsValidChain E j c) : j ≤ E.card := by
  have hstep : ∀ k (hk : k ≤ j), (c ⟨k, Nat.lt_succ_of_le hk⟩).card + k ≤ E.card := by
    intro k; induction k with
    | zero => intro _; rw [show (⟨0, _⟩ : Fin (j + 1)) = 0 from rfl, hc.1]; simp
    | succ k ih =>
      intro hk; have h1 := ih (by omega); have h2 := isConnectedDiff_card_lt (hc.2.2 ⟨k, by omega⟩)
      dsimp [Fin.castSucc, Fin.succ] at h2; omega
  have hj := hstep j le_rfl
  rw [show (⟨j, Nat.lt_succ_of_le le_rfl⟩ : Fin (j + 1)) = Fin.last j from rfl, hc.2.1,
    Finset.card_empty] at hj; omega

private noncomputable def chainWeight (β t : ℝ) {n j : ℕ}
    (c : Fin (j + 1) → Finset (Fin n)) : ℝ :=
  ∏ i : Fin j, ((2 : ℝ) ^ (-(((c i.castSucc).card - (c i.succ).card : ℕ) : ℝ)) *
    (t / ((c i.castSucc).card : ℝ)) ^ (β - 1))

private lemma sum_validChains_succ (β t : ℝ) {n : ℕ} (E : Finset (Fin n)) {j' : ℕ}
    (hj' : 1 ≤ j') :
    ∑ E' ∈ (E.powerset.filter (IsConnectedDiff E)).filter (fun E' ↦ E' ≠ ∅),
      ∑ c' ∈ validChains E' j',
        ((2 : ℝ) ^ (-((E.card - E'.card : ℕ) : ℝ)) * (t / (E.card : ℝ)) ^ (β - 1)) *
          chainWeight β t c' =
    ∑ c ∈ validChains E (j' + 1), chainWeight β t c := by
  rw [Finset.sum_sigma']; refine Finset.sum_bij (fun p _ ↦ Fin.cons E p.2) ?_ ?_ ?_ ?_
  · rintro ⟨E', c'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset, validChains,
      Fintype.mem_piFinset, IsValidChain] at hp ⊢
    obtain ⟨⟨⟨hE'E, hconn⟩, _⟩, hc'_sub, hc'0, hc'last, hc'step⟩ := hp
    exact ⟨fun a ↦ Fin.cases Finset.Subset.rfl (fun b ↦ (hc'_sub b).trans hE'E) a,
      rfl, hc'last, fun i ↦ Fin.cases (by simpa [hc'0] using hconn) (fun b ↦ hc'step b) i⟩
  · rintro ⟨E₁, c₁⟩ hp₁ ⟨E₂, c₂⟩ hp₂ heq
    have hc : c₁ = c₂ := funext fun b ↦ by have := congrFun heq b.succ; simpa using this
    subst hc; exact Sigma.ext ((Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2.1.symm.trans
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2.1) (heq_of_eq rfl)
  · intro c hc
    simp only [validChains, Finset.mem_filter, Fintype.mem_piFinset, IsValidChain] at hc
    obtain ⟨_, hc0, hclast, hcstep⟩ := hc; let c' : Fin (j' + 1) → Finset (Fin n) := Fin.tail c
    have hconn1 : IsConnectedDiff E (Fin.tail c 0) := by
      have h0 := hcstep 0; simpa [Fin.tail, hc0] using h0
    have hvc' : IsValidChain (c' 0) j' c' := ⟨rfl, hclast, fun i ↦ hcstep i.succ⟩
    have hc'_ne : c' 0 ≠ ∅ := by
      have hlt := validChain_card_strictAnti hvc' (a := (0 : Fin (j' + 1))) (b := Fin.last j')
        (Fin.lt_def.mpr (by dsimp [Fin.last]; omega))
      rw [show c' (Fin.last j') = ∅ from hclast, Finset.card_empty] at hlt
      intro hemp0; rw [hemp0, Finset.card_empty] at hlt; omega
    refine ⟨⟨c' 0, c'⟩, ?_, funext fun a ↦ Fin.cases hc0.symm (fun _ ↦ rfl) a⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset, validChains,
      Fintype.mem_piFinset]
    exact ⟨⟨⟨hconn1.1, hconn1⟩, hc'_ne⟩, fun b ↦ validChain_subset_start hvc' b, hvc'⟩
  · rintro ⟨E', c'⟩ hp
    have hc'0 : c' 0 = E' := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.1
    dsimp only [chainWeight]; rw [Fin.prod_univ_succ]; simp [hc'0]

private theorem bddProb_le_sum_validChains_aux {β t : ℝ} (hβ : 1 < β) (ht : 0 < t) {n : ℕ}
    {x y : Tree3} (hdist : tree3.dist x y = n) :
    ∀ (m : ℕ) (E : Finset (Fin n)), E.card = m → E.Nonempty →
      bddProb β t x y E ≤ ∑ j ∈ Finset.Icc 1 E.card, ∑ c ∈ validChains E j, chainWeight β t c := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro E hEm hE; refine (bddProb_recursion_compl hβ ht hdist hE).trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun E' ↦ E' = ∅)]; have hterm_empty :
        ∑ E' ∈ (E.powerset.filter (IsConnectedDiff E)).filter (fun E' ↦ E' = ∅),
            (2 : ℝ) ^ (-((E.card - E'.card : ℕ) : ℝ)) *
              (t / (E.card : ℝ)) ^ (β - 1) * bddProb β t x y E' ≤
        ∑ c ∈ validChains E 1, chainWeight β t c := by
      by_cases hemp : IsConnectedDiff E ∅
      · have hS : (E.powerset.filter (IsConnectedDiff E)).filter (fun E' ↦ E' = ∅) = {∅} := by
          ext E'; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h ▸ Finset.empty_subset _, h ▸ hemp⟩, h⟩⟩
        let c₀ : Fin 2 → Finset (Fin n) := ![E, ∅]; have hc₀ : c₀ ∈ validChains E 1 := by
          rw [validChains, Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨fun a ↦ Finset.mem_powerset.mpr (by fin_cases a <;> simp [c₀]),
            rfl, rfl, fun i ↦ by fin_cases i; exact hemp⟩
        rw [hS, Finset.sum_singleton, Finset.card_empty, bddProb_empty, mul_one]
        exact (le_of_eq (by simp [chainWeight, c₀])).trans (Finset.single_le_sum
          (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) hc₀)
      · have hS : (E.powerset.filter (IsConnectedDiff E)).filter (fun E' ↦ E' = ∅) = ∅ := by
          ext E'; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨⟨_, hc⟩, rfl⟩; exact hemp hc
        rw [hS, Finset.sum_empty]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
    let S_ne := (E.powerset.filter (IsConnectedDiff E)).filter (fun E' ↦ E' ≠ ∅)
    have hterm_nonempty : ∑ E' ∈ S_ne, (2 : ℝ) ^ (-((E.card - E'.card : ℕ) : ℝ)) *
            (t / (E.card : ℝ)) ^ (β - 1) * bddProb β t x y E' ≤
        ∑ j ∈ Finset.Icc 2 E.card, ∑ c ∈ validChains E j, chainWeight β t c := by
      have h1 : ∑ E' ∈ S_ne, (2 : ℝ) ^ (-((E.card - E'.card : ℕ) : ℝ)) *
              (t / (E.card : ℝ)) ^ (β - 1) * bddProb β t x y E' ≤
            ∑ E' ∈ S_ne, ∑ j' ∈ Finset.Icc 1 E'.card, ∑ c' ∈ validChains E' j',
              ((2 : ℝ) ^ (-((E.card - E'.card : ℕ) : ℝ)) * (t / (E.card : ℝ)) ^ (β - 1)) *
                chainWeight β t c' := by
        refine Finset.sum_le_sum fun E' hE' ↦ ?_
        obtain ⟨hE'f, hE'_ne⟩ := Finset.mem_filter.mp hE'
        have hih := ih E'.card (hEm ▸ isConnectedDiff_card_lt (Finset.mem_filter.mp hE'f).2) E' rfl
          (Finset.nonempty_iff_ne_empty.mpr hE'_ne)
        exact (mul_le_mul_of_nonneg_left hih (by positivity)).trans_eq
          (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _)
      refine h1.trans (le_of_eq ?_); have hfilter_Icc : ∀ E' ∈ S_ne,
          ∑ j' ∈ Finset.Icc 1 E'.card, ∑ c' ∈ validChains E' j',
              ((2 : ℝ) ^ (-((E.card - E'.card : ℕ) : ℝ)) * (t / (E.card : ℝ)) ^ (β - 1)) *
                chainWeight β t c' =
            ∑ j' ∈ (Finset.Icc 1 (E.card - 1)).filter (fun j' ↦ j' ≤ E'.card),
              ∑ c' ∈ validChains E' j',
                ((2 : ℝ) ^ (-((E.card - E'.card : ℕ) : ℝ)) * (t / (E.card : ℝ)) ^ (β - 1)) *
                  chainWeight β t c' := by
        intro E' hE'
        have hlt := isConnectedDiff_card_lt (Finset.mem_filter.mp (Finset.mem_filter.mp hE').1).2
        congr 1; ext j'; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      rw [Finset.sum_congr rfl hfilter_Icc]; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      have hdrop : ∀ j' ∈ Finset.Icc 1 (E.card - 1),
          ∑ E' ∈ S_ne, (if j' ≤ E'.card then ∑ c' ∈ validChains E' j',
              ((2 : ℝ) ^ (-((E.card - E'.card : ℕ) : ℝ)) * (t / (E.card : ℝ)) ^ (β - 1)) *
                chainWeight β t c' else 0) =
          ∑ E' ∈ S_ne, ∑ c' ∈ validChains E' j',
              ((2 : ℝ) ^ (-((E.card - E'.card : ℕ) : ℝ)) * (t / (E.card : ℝ)) ^ (β - 1)) *
                chainWeight β t c' := by
        intro j' _; refine Finset.sum_congr rfl fun E' _ ↦ ?_; split_ifs with hjle
        · rfl
        · symm; exact Finset.sum_eq_zero fun c' hc' ↦
            False.elim (hjle (validChain_length_le_card (Finset.mem_filter.mp hc').2))
      rw [Finset.sum_congr rfl hdrop]; dsimp only [S_ne]
      rw [Finset.sum_congr rfl fun j' hj' ↦ sum_validChains_succ β t E (Finset.mem_Icc.mp hj').1]
      refine Finset.sum_bij (fun j' _ ↦ j' + 1)
        (fun j' hj' ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj'; omega))
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega),
          by have := Finset.mem_Icc.mp hj; omega⟩) (fun _ _ ↦ rfl)
    have hIcc_split : Finset.Icc 1 E.card = insert 1 (Finset.Icc 2 E.card) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; have := hE.card_pos; omega
    rw [hIcc_split, Finset.sum_insert (by simp)]; exact add_le_add hterm_empty hterm_nonempty

private lemma sum_fin_sub_telescope :
    ∀ (k : ℕ) (f : Fin (k + 1) → ℝ), ∑ i : Fin k, (f i.succ - f i.castSucc) = f (Fin.last k) - f 0
  | 0, f => by simp
  | k + 1, f => by
    have hcs : ∀ i : Fin k, i.succ.castSucc = i.castSucc.succ := fun _ ↦ Fin.ext rfl
    rw [Fin.sum_univ_succ]; simp_rw [hcs]; rw [sum_fin_sub_telescope k (fun a ↦ f a.succ)]
    have h0 : (Fin.succ (0 : Fin (k + 1)) : Fin (k + 1 + 1)) = ⟨1, by omega⟩ := rfl
    have h1 : (Fin.castSucc (0 : Fin (k + 1)) : Fin (k + 1 + 1)) = (0 : Fin (k + 1 + 1)) := rfl
    have h2 : (Fin.succ (Fin.last k) : Fin (k + 1 + 1)) = Fin.last (k + 1) := Fin.ext rfl
    rw [h0, h1, h2]; ring

/-- **Equation `\eqref{eq:propquickco}` (`3_1.tex:719`)**. -/
theorem bddProb_univ_le_propquickco {β t : ℝ} (hβ : 1 < β) (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n)
    {x y : Tree3} (hdist : tree3.dist x y = n) :
    (roadPoissonLaw β).real {π | drivingDist π x y ≤ t} ≤
      (2 : ℝ) ^ (-(n : ℝ)) * (t / (n : ℝ)) ^ (β - 1) *
        ∑ j ∈ Finset.Icc 1 n, ∑ c ∈ validChains (Finset.univ : Finset (Fin n)) j,
          ∏ r : Fin (j - 1), (t / ((c ⟨r.1 + 1, by omega⟩).card : ℝ)) ^ (β - 1) := by
  rw [prob_drivingDist_le_eq_bddProb_univ hβ ht.le hdist]
  have huniv_card : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  refine (bddProb_le_sum_validChains_aux hβ ht hdist n Finset.univ huniv_card huniv_ne).trans
    (le_of_eq ?_)
  rw [huniv_card, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1; set m := j - 1; have hjm : j = m + 1 := by omega
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hvc : IsValidChain (Finset.univ : Finset (Fin n)) j c := (Finset.mem_filter.mp hc).2
  dsimp only [chainWeight]; rw [Finset.prod_mul_distrib]
  have htwo : ∏ i : Fin j, (2 : ℝ) ^ (-(((c i.castSucc).card - (c i.succ).card : ℕ) : ℝ)) =
      (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1
    have hcast : ∀ i : Fin j, -(((c i.castSucc).card - (c i.succ).card : ℕ) : ℝ) =
        ((c i.succ).card : ℝ) - ((c i.castSucc).card : ℝ) := fun i ↦ by
      rw [Nat.cast_sub (Finset.card_le_card (hvc.2.2 i).1)]; ring
    simp_rw [hcast]
    rw [sum_fin_sub_telescope j (fun a : Fin (j + 1) ↦ ((c a).card : ℝ)), hvc.1, hvc.2.1,
      huniv_card, Finset.card_empty, Nat.cast_zero, zero_sub]
  have hprod_t : ∏ i : Fin j, (t / ((c i.castSucc).card : ℝ)) ^ (β - 1) =
      (t / (n : ℝ)) ^ (β - 1) *
        ∏ r : Fin m, (t / ((c ⟨r.1 + 1, by omega⟩).card : ℝ)) ^ (β - 1) := by
    have hshift : ∏ i : Fin j, (t / ((c i.castSucc).card : ℝ)) ^ (β - 1) =
        ∏ i : Fin (m + 1), (t / ((c ⟨i.1, by omega⟩).card : ℝ)) ^ (β - 1) :=
      Finset.prod_bij (fun (i : Fin j) _ ↦ (⟨i.1, by omega⟩ : Fin (m + 1)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (congrArg (fun x : Fin (m + 1) ↦ x.1) h))
        (fun b _ ↦ ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
    rw [hshift, Fin.prod_univ_succ]; have hc0 : c ⟨(0 : Fin (m + 1)).1, by omega⟩ = c 0 := rfl
    rw [hc0, hvc.1, huniv_card]; rfl
  rw [htwo, hprod_t]; ring

/-- Canonical contiguous interval `[s, s + d)` in `Fin k`. -/
def intervalFin (k d : ℕ) (s : Fin (k - d + 1)) : Finset (Fin k) :=
  Finset.univ.filter (fun x : Fin k ↦ s.1 ≤ x.1 ∧ x.1 < s.1 + d)

private lemma card_intervalFin {k d : ℕ} (hd : d ≤ k) (s : Fin (k - d + 1)) :
    (intervalFin k d s).card = d := by
  have hs2 := s.2; refine (Finset.card_bij (fun (x : Fin k) _ ↦ x.1 - s.1)
    (fun x hx ↦ Finset.mem_range.mpr (by
      simp only [intervalFin, Finset.mem_filter, Finset.mem_univ, true_and] at hx; omega))
    (fun x₁ hx₁ x₂ hx₂ heq ↦ by
      simp only [intervalFin, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂; ext; omega)
    (fun r hr ↦ ⟨⟨s.1 + r, by rw [Finset.mem_range] at hr; omega⟩, by
      simp only [intervalFin, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Finset.mem_range] at hr; omega, by dsimp only; omega⟩)).trans (Finset.card_range d)

/-- Combinatorial counting (`3_1.tex:727`): given $\#E = k$ and $1 \le k' < k$, there are $k' + 1$
subsets $E' \subseteq E$ of cardinality $k'$ with $E \setminus E'$ connected in $E$. -/
theorem card_connectedDiff_eq {n : ℕ} (E : Finset (Fin n)) {k' : ℕ}
    (hk'1 : 1 ≤ k') (hk'2 : k' < E.card) :
    (E.powerset.filter (fun E' ↦ IsConnectedDiff E E' ∧ E'.card = k')).card = k' + 1 := by
  set k := E.card; let d := k - k'; have hd_le : d ≤ k := by omega
  have hk_sub : k - d + 1 = k' + 1 := by omega
  let φ : Fin k ≃o E := E.orderIsoOfFin rfl
  let emb : Fin k ↪ Fin n := ⟨fun x ↦ (φ x).1, Subtype.val_injective.comp φ.injective⟩
  let toSub (s : Fin (k' + 1)) : Finset (Fin n) :=
    E \ (intervalFin k d (Fin.cast hk_sub.symm s)).map emb
  have hmap (s : Fin (k' + 1)) : (intervalFin k d (Fin.cast hk_sub.symm s)).map emb ⊆ E :=
    fun x hx ↦ by obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx; exact (φ a).2
  have hmem (s : Fin (k' + 1)) :
      toSub s ∈ E.powerset.filter (fun E' ↦ IsConnectedDiff E E' ∧ E'.card = k') := by
    let S := intervalFin k d (Fin.cast hk_sub.symm s); rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.sdiff_subset, ⟨Finset.sdiff_subset, ?_⟩, ?_⟩
    · rw [Finset.sdiff_sdiff_eq_self (hmap s)]
      have hS_ne : S.Nonempty := ⟨⟨s.1, by omega⟩, by
        simp only [S, intervalFin, Finset.mem_filter, Finset.mem_univ, Fin.val_cast, true_and]
        omega⟩
      refine ⟨hS_ne.map, hmap s, fun i hi j hj u huE hiu huj ↦ ?_⟩
      obtain ⟨ai, hai, rfl⟩ := Finset.mem_map.mp hi; obtain ⟨aj, haj, rfl⟩ := Finset.mem_map.mp hj
      let au : Fin k := φ.symm ⟨u, huE⟩; have hu_eq : (φ au).1 = u := by simp [au]
      rw [← show emb au = u from hu_eq]; refine Finset.mem_map.mpr ⟨au, ?_, rfl⟩
      have h1 : ai.1 ≤ au.1 := φ.le_iff_le.mp (Subtype.coe_le_coe.mp (hu_eq ▸ hiu))
      have h2 : au.1 ≤ aj.1 := φ.le_iff_le.mp (Subtype.coe_le_coe.mp (hu_eq ▸ huj))
      simp only [intervalFin, Finset.mem_filter, Finset.mem_univ, true_and] at hai haj ⊢; omega
    · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hmap s), Finset.card_map,
        card_intervalFin hd_le]; omega
  rw [← Fintype.card_fin (k' + 1)]
  refine (Finset.card_bij (fun (s : Fin (k' + 1)) _ ↦ toSub s) (fun s _ ↦ hmem s) ?_ ?_).symm
  · intro s₁ _ s₂ _ heq
    have hsd1' : E \ toSub s₂ = Finset.map emb (intervalFin k d (Fin.cast hk_sub.symm s₁)) := by
      rw [← heq]; exact Finset.sdiff_sdiff_eq_self (hmap s₁)
    have hS_eq : intervalFin k d (Fin.cast hk_sub.symm s₁) =
        intervalFin k d (Fin.cast hk_sub.symm s₂) := by
      ext a; rw [← Finset.mem_map' emb, ← Finset.mem_map' emb, ← hsd1',
        Finset.sdiff_sdiff_eq_self (hmap s₂)]
    have hm1 : (⟨s₁.1, by omega⟩ : Fin k) ∈ intervalFin k d (Fin.cast hk_sub.symm s₂) :=
      hS_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩
    have hm2 : (⟨s₂.1, by omega⟩ : Fin k) ∈ intervalFin k d (Fin.cast hk_sub.symm s₁) :=
      hS_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩
    simp only [intervalFin, Finset.mem_filter, Finset.mem_univ, Fin.val_cast, true_and] at hm1 hm2
    ext; omega
  · intro E' hE'; obtain ⟨hE'E, ⟨_, _, _, hconv⟩, _⟩ := Finset.mem_filter.mp hE'
    rw [Finset.mem_powerset] at hE'E
    let S : Finset (Fin k) := (E \ E').preimage emb (fun a _ b _ h ↦ emb.injective h)
    have hS_map : S.map emb = E \ E' := by
      ext x; simp only [S, Finset.mem_map]
      refine ⟨by rintro ⟨a, ha, rfl⟩; exact Finset.mem_preimage.mp ha, fun hx ↦ ?_⟩
      exact ⟨φ.symm ⟨x, (Finset.mem_sdiff.mp hx).1⟩,
        Finset.mem_preimage.mpr (by simpa [emb] using hx), by simp [emb]⟩
    have hS_card : S.card = d := by
      rw [← Finset.card_map emb, hS_map, Finset.card_sdiff, Finset.inter_eq_left.mpr hE'E]; omega
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    let a := S.min' hS_ne; let b := S.max' hS_ne
    have hS_icc : S = Finset.Icc a b := by
      ext c; refine ⟨fun hc ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le S c hc, Finset.le_max' S c hc⟩, ?_⟩
      intro hc; obtain ⟨hac, hcb⟩ := Finset.mem_Icc.mp hc
      have hconv_c := hconv (emb a) (hS_map ▸ Finset.mem_map_of_mem emb (Finset.min'_mem S hS_ne))
        (emb b) (hS_map ▸ Finset.mem_map_of_mem emb (Finset.max'_mem S hS_ne)) (emb c) (φ c).2
        (Subtype.coe_le_coe.mpr (φ.le_iff_le.mpr hac))
        (Subtype.coe_le_coe.mpr (φ.le_iff_le.mpr hcb))
      rw [← hS_map] at hconv_c; obtain ⟨c', hc', heq_c⟩ := Finset.mem_map.mp hconv_c
      exact emb.injective heq_c ▸ hc'
    have hIcc_card : (Finset.Icc a b).card = b.1 + 1 - a.1 := by
      have himg : (Finset.Icc a b).image Fin.val = Finset.Icc a.1 b.1 := by
        ext m; simp only [Finset.mem_image, Finset.mem_Icc]
        exact ⟨by rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨m, by omega⟩, ⟨h1, h2⟩, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Icc]
    have hb2 := b.2; have hb_eq : b.1 + 1 = a.1 + d := by rw [hS_icc, hIcc_card] at hS_card; omega
    let s : Fin (k' + 1) := ⟨a.1, by omega⟩
    have hS_int : S = intervalFin k d (Fin.cast hk_sub.symm s) := by
      rw [hS_icc]; ext c
      simp only [Finset.mem_Icc, intervalFin, Finset.mem_filter, Finset.mem_univ, Fin.val_cast,
        true_and, Fin.le_def]; dsimp only [a, b, s] at hb_eq ⊢
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
    exact ⟨s, Finset.mem_univ s,
      by dsimp only [toSub]; rw [← hS_int, hS_map, Finset.sdiff_sdiff_eq_self hE'E]⟩

/-- Strictly decreasing sequences $n - 1 \ge \kappa_0 > \kappa_1 > \dots > \kappa_{m-1} \ge 1$. -/
def IsStrictlyDecreasingBounded (n m : ℕ) (κ : Fin m → ℕ) : Prop :=
  (∀ r : Fin m, 1 ≤ κ r ∧ κ r ≤ n - 1) ∧ (∀ r s : Fin m, r < s → κ s < κ r)

noncomputable instance instDecidableIsStrictlyDecreasingBounded (n m : ℕ) (κ : Fin m → ℕ) :
    Decidable (IsStrictlyDecreasingBounded n m κ) := by classical exact inferInstance

/-- Finset of strictly decreasing sequences of length `m` in `{1, ..., n - 1}`. -/
noncomputable def strictlyDecreasingSeqs (n m : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset (fun _ : Fin m ↦ Finset.univ)).filter
    (fun (u : Fin m → Fin (n - 1)) ↦ IsStrictlyDecreasingBounded n m (fun r ↦ (u r).1 + 1))
  |>.image (fun u r ↦ (u r).1 + 1)

private lemma mem_strictlyDecreasingSeqs_iff {n m : ℕ} {κ : Fin m → ℕ} :
    κ ∈ strictlyDecreasingSeqs n m ↔ IsStrictlyDecreasingBounded n m κ := by
  simp only [strictlyDecreasingSeqs, Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨by rintro ⟨u, hu, rfl⟩; exact hu.2, fun hκ ↦ ?_⟩
  refine ⟨fun r ↦ ⟨κ r - 1, by have := (hκ.1 r).1; have := (hκ.1 r).2; omega⟩,
    ⟨fun _ ↦ Finset.mem_univ _, ?_⟩, funext fun r ↦ Nat.sub_add_cancel (hκ.1 r).1⟩
  have heq : (fun r ↦ (κ r - 1) + 1) = κ := funext fun r ↦ Nat.sub_add_cancel (hκ.1 r).1
  simpa [heq] using hκ

private lemma isStrictlyDecreasingBounded_injective {n m : ℕ} {κ : Fin m → ℕ}
    (hκ : IsStrictlyDecreasingBounded n m κ) : Function.Injective κ := fun r s hrs ↦ by
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · exact False.elim ((hκ.2 r s hlt).ne hrs.symm)
  · rfl
  · exact False.elim ((hκ.2 s r hgt).ne hrs)

private lemma card_validChains_fiber {n : ℕ} :
    ∀ (m : ℕ) (E : Finset (Fin n)), E.Nonempty → ∀ (κ : Fin m → ℕ),
      (∀ r : Fin m, 1 ≤ κ r) → (∀ r s : Fin m, r < s → κ s < κ r) →
      (∀ h : 0 < m, κ ⟨0, h⟩ < E.card) →
      ((validChains E (m + 1)).filter
        (fun c ↦ ∀ r : Fin m, (c ⟨r.1 + 1, by omega⟩).card = κ r)).card =
      ∏ r : Fin m, (κ r + 1)
  | 0, E, hE, κ, _, _, _ => by
    rw [Finset.filter_true_of_mem (fun _ _ r ↦ Fin.elim0 r), Finset.univ_eq_empty,
      Finset.prod_empty]
    have huniq : validChains E 1 = {![E, ∅]} := by
      ext c; simp only [validChains, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset,
        IsValidChain, Finset.mem_singleton]
      refine ⟨fun ⟨_, hc0, hclast, _⟩ ↦ funext fun a ↦ by fin_cases a <;> assumption, ?_⟩
      rintro rfl; refine ⟨fun a ↦ by fin_cases a <;> simp, rfl, rfl, fun i ↦ ?_⟩; fin_cases i
      exact ⟨Finset.empty_subset _, by simpa using hE, Finset.sdiff_subset,
        fun _ _ _ _ k hkE _ _ ↦ by simpa using hkE⟩
    rw [huniq, Finset.card_singleton]
  | m + 1, E, _, κ, hpos, hdec, htop => by
    let S_E' := E.powerset.filter (fun E' ↦ IsConnectedDiff E E' ∧ E'.card = κ 0)
    have hcard_E' : S_E'.card = κ 0 + 1 :=
      card_connectedDiff_eq E (hpos 0) (htop (Nat.zero_lt_succ m))
    let κ' : Fin m → ℕ := fun r ↦ κ r.succ
    have hfiber_E' (E' : Finset (Fin n)) (hE' : E' ∈ S_E') :
        ((validChains E' (m + 1)).filter
          (fun c' ↦ ∀ r : Fin m, (c' ⟨r.1 + 1, by omega⟩).card = κ' r)).card =
        ∏ r : Fin m, (κ' r + 1) := by
      have hcard_eq : E'.card = κ 0 := (Finset.mem_filter.mp hE').2.2
      exact card_validChains_fiber m E' (Finset.card_pos.mp (by have := hpos 0; omega)) κ'
        (fun r ↦ hpos r.succ) (fun r s hrs ↦ hdec r.succ s.succ (Fin.succ_lt_succ_iff.mpr hrs))
        (fun h ↦ by rw [hcard_eq]; exact hdec 0 (Fin.succ ⟨0, h⟩) (Fin.succ_pos _))
    have hbij : ((validChains E (m + 2)).filter
          (fun c ↦ ∀ r : Fin (m + 1), (c ⟨r.1 + 1, by omega⟩).card = κ r)).card =
        (S_E'.sigma fun E' ↦ (validChains E' (m + 1)).filter
          (fun c' ↦ ∀ r : Fin m, (c' ⟨r.1 + 1, by omega⟩).card = κ' r)).card := by
      refine Finset.card_bij (fun c _ ↦ ⟨c 1, Fin.tail c⟩) ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, validChains, Fintype.mem_piFinset, Finset.mem_powerset,
          IsValidChain, Finset.mem_sigma, S_E', κ'] at hc ⊢
        obtain ⟨⟨_, hc0, hclast, hcstep⟩, hκ⟩ := hc
        have hconn1 : IsConnectedDiff E (c 1) := by have h0 := hcstep 0; simpa [hc0] using h0
        have hvc' : IsValidChain (c 1) (m + 1) (Fin.tail c) :=
          ⟨rfl, hclast, fun i ↦ hcstep i.succ⟩
        exact ⟨⟨hconn1.1, hconn1, hκ 0⟩, ⟨fun b ↦ validChain_subset_start hvc' b, hvc'⟩,
          fun r ↦ hκ r.succ⟩
      · intro c₁ hc₁ c₂ hc₂ heq
        have hc0_1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hc₁).1).2.1
        have hc0_2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).1).2.1
        have htail : Fin.tail c₁ = Fin.tail c₂ := eq_of_heq (Sigma.mk.inj heq).2
        funext a; refine Fin.cases (hc0_1.trans hc0_2.symm) (fun b ↦ congrFun htail b) a
      · rintro ⟨E', c'⟩ hp
        simp only [Finset.mem_sigma, S_E', Finset.mem_filter, Finset.mem_powerset,
          validChains, Fintype.mem_piFinset, IsValidChain, κ'] at hp
        obtain ⟨⟨hE'E, hconn, hcard⟩, ⟨hc'_sub, hc'0, hc'last, hc'step⟩, hκ'⟩ := hp
        refine ⟨Fin.cons E c', ?_, Sigma.ext hc'0 (heq_of_eq (funext fun _ ↦ rfl))⟩
        simp only [Finset.mem_filter, validChains, Fintype.mem_piFinset, Finset.mem_powerset,
          IsValidChain]
        exact ⟨⟨fun a ↦ Fin.cases Finset.Subset.rfl (fun b ↦ (hc'_sub b).trans hE'E) a,
          rfl, hc'last, fun i ↦ Fin.cases (by simpa [hc'0] using hconn) (fun b ↦ hc'step b) i⟩,
          fun r ↦ Fin.cases (by simpa [hc'0] using hcard) (fun b ↦ hκ' b) r⟩
    rw [hbij, Finset.card_sigma, Finset.sum_congr rfl hfiber_E', Finset.sum_const,
      hcard_E', smul_eq_mul, Fin.prod_univ_succ]

/-- **Chain grouping identity (`3_1.tex:724-725`)**. -/
theorem sum_validChains_eq_sum_strictlyDecreasing {β t : ℝ} (ht : 0 < t) {n j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    ∑ c ∈ validChains (Finset.univ : Finset (Fin n)) j,
        ∏ r : Fin (j - 1), (t / ((c ⟨r.1 + 1, by omega⟩).card : ℝ)) ^ (β - 1) =
      ∑ κ ∈ strictlyDecreasingSeqs n (j - 1),
        ∏ r : Fin (j - 1), (((κ r : ℝ) + 1) / (κ r : ℝ) ^ (β - 1) * t ^ (β - 1)) := by
  set m := j - 1; have hjm : j = m + 1 := by omega
  clear_value m; subst hjm; have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  let toSeq (c : Fin (m + 1 + 1) → Finset (Fin n)) : Fin m → ℕ :=
    fun r ↦ (c ⟨r.1 + 1, by omega⟩).card
  have hmaps : ∀ c ∈ validChains (Finset.univ : Finset (Fin n)) (m + 1),
      toSeq c ∈ strictlyDecreasingSeqs n m := by
    intro c hc; have hvc := (Finset.mem_filter.mp hc).2; rw [mem_strictlyDecreasingSeqs_iff]
    refine ⟨fun r ↦ ?_, fun r s hrs ↦ validChain_card_strictAnti hvc
      (a := ⟨r.1 + 1, by omega⟩) (b := ⟨s.1 + 1, by omega⟩) (Fin.lt_def.mpr (by dsimp; omega))⟩
    have hlt1 := validChain_card_strictAnti hvc
      (a := ⟨r.1 + 1, by omega⟩) (b := Fin.last (m + 1)) (Fin.lt_def.mpr (by dsimp; omega))
    have hlt2 := validChain_card_strictAnti hvc
      (a := 0) (b := ⟨r.1 + 1, by omega⟩) (Fin.lt_def.mpr (Nat.zero_lt_succ r.1))
    rw [hvc.1, Finset.card_fin] at hlt2; rw [hvc.2.1, Finset.card_empty] at hlt1
    dsimp only [toSeq]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun κ hκ ↦ ?_
  have hκ_spec := mem_strictlyDecreasingSeqs_iff.mp hκ; have hcard_fib :
      ((validChains (Finset.univ : Finset (Fin n)) (m + 1)).filter (fun c ↦ toSeq c = κ)).card =
      ∏ r : Fin m, (κ r + 1) := by
    simp only [toSeq, funext_iff]
    exact card_validChains_fiber m Finset.univ huniv_ne κ (fun r ↦ (hκ_spec.1 r).1) hκ_spec.2
      (fun h ↦ by rw [Finset.card_fin]; have := (hκ_spec.1 ⟨0, h⟩).2; omega)
  calc ∑ c ∈ (validChains (Finset.univ : Finset (Fin n)) (m + 1)).filter (fun c ↦ toSeq c = κ),
          ∏ r : Fin m, (t / ((c ⟨r.1 + 1, by omega⟩).card : ℝ)) ^ (β - 1)
      = ∑ _c ∈ (validChains (Finset.univ : Finset (Fin n)) (m + 1)).filter (fun c ↦ toSeq c = κ),
          ∏ r : Fin m, (t / (κ r : ℝ)) ^ (β - 1) :=
        Finset.sum_congr rfl fun c hc ↦ Finset.prod_congr rfl fun r _ ↦ by
          rw [show (c ⟨r.1 + 1, by omega⟩).card = κ r from congrFun (Finset.mem_filter.mp hc).2 r]
    _ = ((validChains (Finset.univ : Finset (Fin n)) (m + 1)).filter (fun c ↦ toSeq c = κ)).card *
          ∏ r : Fin m, (t / (κ r : ℝ)) ^ (β - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∏ r : Fin m, (((κ r : ℝ) + 1) / (κ r : ℝ) ^ (β - 1) * t ^ (β - 1)) := by
        rw [hcard_fib, Nat.cast_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [Nat.cast_add, Nat.cast_one, Real.div_rpow ht.le (Nat.cast_nonneg _)]; ring

/-- **Combinatorial permutation bound (`3_1.tex:730-731`)**. -/
theorem sum_strictlyDecreasing_le_pow_div_factorial {n m : ℕ} {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) :
    ∑ κ ∈ strictlyDecreasingSeqs n m, ∏ r : Fin m, g (κ r) ≤
      (∑ k ∈ Finset.Ico 1 n, g k) ^ m / (m.factorial : ℝ) := by
  by_cases hn2 : n ≤ 1
  · have h_ico : Finset.Ico 1 n = ∅ := Finset.Ico_eq_empty (by omega)
    cases m with
    | zero =>
      have h_s0 : strictlyDecreasingSeqs n 0 = {Fin.elim0} := by
        ext κ; simp [strictlyDecreasingSeqs, IsStrictlyDecreasingBounded, funext_iff]
      simp [h_s0, h_ico]
    | succ m =>
      have h_seqs : strictlyDecreasingSeqs n (m + 1) = ∅ := by
        ext κ; simp only [strictlyDecreasingSeqs, Finset.mem_image, Finset.mem_filter,
          Finset.notMem_empty, iff_false]
        rintro ⟨u, _, _⟩; have := (u 0).2; omega
      simp [h_seqs, h_ico]
  have hn_sub_pos : 0 < n - 1 := by omega
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [le_div_iff₀ hfact_pos, mul_comm]
  let injTuples := (Fintype.piFinset (fun _ : Fin m ↦ (Finset.univ : Finset (Fin (n - 1))))).filter
    Function.Injective
  have hsum_ico : ∑ k ∈ Finset.Ico 1 n, g k = ∑ x : Fin (n - 1), g (x.1 + 1) :=
    Finset.sum_bij (fun (k : ℕ) hk ↦ ⟨k - 1, by have := Finset.mem_Ico.mp hk; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have := Finset.mem_Ico.mp hk₁; have := Finset.mem_Ico.mp hk₂
        have := congrArg Fin.val heq; dsimp at this; omega)
      (fun x _ ↦ ⟨x.1 + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by ext; simp⟩)
      (fun k hk ↦ by rw [Nat.sub_add_cancel (Finset.mem_Ico.mp hk).1])
  have hprod_sum : (∑ k ∈ Finset.Ico 1 n, g k) ^ m =
      ∑ u ∈ Fintype.piFinset (fun _ : Fin m ↦ (Finset.univ : Finset (Fin (n - 1)))),
        ∏ r : Fin m, g ((u r).1 + 1) := by
    rw [hsum_ico, Fintype.piFinset_univ]
    calc (∑ x : Fin (n - 1), g (x.1 + 1)) ^ m
        = ∏ _ : Fin m, ∑ x : Fin (n - 1), g (x.1 + 1) := by simp
      _ = ∑ u : Fin m → Fin (n - 1), ∏ r : Fin m, g ((u r).1 + 1) :=
          Fintype.prod_sum fun (_ : Fin m) (x : Fin (n - 1)) ↦ g (x.1 + 1)
  have hperm_eq : (m.factorial : ℝ) * ∑ κ ∈ strictlyDecreasingSeqs n m, ∏ r : Fin m, g (κ r) =
      ∑ p ∈ strictlyDecreasingSeqs n m ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin m))),
        ∏ r : Fin m, g (p.1 (p.2 r)) := by
    rw [Finset.sum_product, Finset.mul_sum]; refine Finset.sum_congr rfl fun κ _ ↦ ?_
    simp [fun σ : Equiv.Perm (Fin m) ↦ Equiv.prod_comp σ (fun r ↦ g (κ r)),
      Fintype.card_perm, Fintype.card_fin]
  let embed (p : (Fin m → ℕ) × Equiv.Perm (Fin m)) : Fin m → Fin (n - 1) :=
    fun r ↦ ⟨(p.1 (p.2 r) - 1) % (n - 1), Nat.mod_lt _ hn_sub_pos⟩
  have hemb_val : ∀ p ∈ strictlyDecreasingSeqs n m ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin m))),
      ∀ r : Fin m, (embed p r).1 = p.1 (p.2 r) - 1 := fun p hp r ↦ by
    have hκ := mem_strictlyDecreasingSeqs_iff.mp (Finset.mem_product.mp hp).1
    have := (hκ.1 (p.2 r)).1; have := (hκ.1 (p.2 r)).2; exact Nat.mod_eq_of_lt (by omega)
  have hinj_on : Set.InjOn embed
      ↑(strictlyDecreasingSeqs n m ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin m)))) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hκ₁ := mem_strictlyDecreasingSeqs_iff.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).1
    have hκ₂ := mem_strictlyDecreasingSeqs_iff.mp (Finset.mem_product.mp (Finset.mem_coe.mp hp₂)).1
    have hcomp : p₁.1 ∘ p₁.2 = p₂.1 ∘ p₂.2 := funext fun r ↦ by
      have hv1 := hemb_val p₁ (Finset.mem_coe.mp hp₁) r
      have hv2 := hemb_val p₂ (Finset.mem_coe.mp hp₂) r
      have hval := congrArg Fin.val (congrFun heq r); dsimp at hval ⊢
      have := (hκ₁.1 (p₁.2 r)).1; have := (hκ₂.1 (p₂.2 r)).1; omega
    have himg : ∀ r : Fin m, ∃ s : Fin m, p₁.1 r = p₂.1 s := fun r ↦
      ⟨p₂.2 (p₁.2.symm r), by simpa using congrFun hcomp (p₁.2.symm r)⟩
    have himg' : ∀ s : Fin m, ∃ r : Fin m, p₂.1 s = p₁.1 r := fun s ↦
      ⟨p₁.2 (p₂.2.symm s), by simpa using (congrFun hcomp (p₂.2.symm s)).symm⟩
    have hstrict₁ : StrictAnti p₁.1 := fun a b hab ↦ hκ₁.2 a b hab
    have hstrict₂ : StrictAnti p₂.1 := fun a b hab ↦ hκ₂.2 a b hab
    have hκ_eq : p₁.1 = p₂.1 := by
      funext r; obtain ⟨k, hk⟩ := r; induction k using Nat.strong_induction_on with
      | ind k ih =>
        obtain ⟨s, hs⟩ := himg ⟨k, hk⟩; obtain ⟨t, ht⟩ := himg' ⟨k, hk⟩
        have hks : k ≤ s.1 := by
          by_contra hlt; push Not at hlt
          have h1 := ih s.1 hlt s.2; simp only [Fin.eta] at h1
          exact absurd (congrArg Fin.val (hstrict₁.injective (h1.trans hs.symm))) (by simp; omega)
        have hkt : k ≤ t.1 := by
          by_contra hlt; push Not at hlt
          have h1 := ih t.1 hlt t.2; simp only [Fin.eta] at h1
          exact absurd (congrArg Fin.val (hstrict₂.injective (h1.symm.trans ht.symm)))
            (by simp; omega)
        exact le_antisymm (hs ▸ hstrict₂.antitone (Fin.le_def.mpr hks))
          (ht ▸ hstrict₁.antitone (Fin.le_def.mpr hkt))
    exact Prod.ext hκ_eq (Equiv.ext fun r ↦ hstrict₁.injective (by
      have := congrFun hcomp r; dsimp at this; rw [← hκ_eq] at this; exact this))
  have himg_sub :
      (strictlyDecreasingSeqs n m ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin m)))).image embed ⊆
        injTuples := Finset.image_subset_iff.mpr fun p hp ↦ by
    have hκ := mem_strictlyDecreasingSeqs_iff.mp (Finset.mem_product.mp hp).1
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun _ ↦ Finset.mem_univ _, fun r s hrs ↦ ?_⟩
    have hv1 := hemb_val p hp r; have hv2 := hemb_val p hp s; have := congrArg Fin.val hrs
    have := (hκ.1 (p.2 r)).1; have := (hκ.1 (p.2 s)).1
    exact p.2.injective (isStrictlyDecreasingBounded_injective hκ (by omega))
  have hemb_le : ∑ p ∈ strictlyDecreasingSeqs n m ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin m))),
        ∏ r : Fin m, g (p.1 (p.2 r)) ≤ ∑ u ∈ injTuples, ∏ r : Fin m, g ((u r).1 + 1) := by
    refine Finset.sum_le_sum_of_injOn embed hinj_on himg_sub (fun p hp ↦ ?_)
      (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hg _)
    have hκ := mem_strictlyDecreasingSeqs_iff.mp (Finset.mem_product.mp hp).1
    exact le_of_eq (Finset.prod_congr rfl fun r _ ↦
      by rw [hemb_val p hp r, Nat.sub_add_cancel (hκ.1 (p.2 r)).1])
  rw [hperm_eq, hprod_sum]
  exact hemb_le.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hg _))

end ChainExpansionAndCounting

/-! ### 5. Proposition 4 (`\label{prop:kahn}`) and Remark (`\beta > 3`) -/

section Proposition4AndRemark

/-- **Proposition 4 (`\label{prop:kahn}`, `\eqref{eq:kahn}`)**: for every $n \ge 1$, $t > 0$,
$\beta > 1$, and vertices $x, y \in \mathbb{T}$ with $d(x, y) = n$,
$$\mathbb{P}(T(x, y) \le t) \le 2^{-n} \cdot \left(\frac{t}{n}\right)^{\beta - 1} \cdot
  \exp\!\left(\sum_{k=1}^{n-1} \frac{k + 1}{k^{\beta - 1}} \cdot t^{\beta - 1}\right).$$ -/
theorem prop_4_bounded_driving_distance {β t : ℝ} (hβ : 1 < β) (ht : 0 < t)
    {n : ℕ} (hn : 1 ≤ n) {x y : Tree3} (hdist : tree3.dist x y = n) :
    (roadPoissonLaw β).real {π | drivingDist π x y ≤ t} ≤
      (2 : ℝ) ^ (-(n : ℝ)) * (t / (n : ℝ)) ^ (β - 1) *
        Real.exp (∑ k ∈ Finset.Ico 1 n, ((k : ℝ) + 1) / (k : ℝ) ^ (β - 1) * t ^ (β - 1)) := by
  let g : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) / (k : ℝ) ^ (β - 1) * t ^ (β - 1)
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k ↦ by dsimp only [g]; positivity
  let Z : ℝ := ∑ k ∈ Finset.Ico 1 n, g k
  refine (bddProb_univ_le_propquickco hβ ht hn hdist).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc ∑ j ∈ Finset.Icc 1 n, ∑ c ∈ validChains (Finset.univ : Finset (Fin n)) j,
          ∏ r : Fin (j - 1), (t / ((c ⟨r.1 + 1, by omega⟩).card : ℝ)) ^ (β - 1)
      ≤ ∑ j ∈ Finset.Icc 1 n, Z ^ (j - 1) / ((j - 1).factorial : ℝ) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
        rw [sum_validChains_eq_sum_strictlyDecreasing ht hj1 hjn]
        exact sum_strictlyDecreasing_le_pow_div_factorial hg_nonneg
    _ = ∑ m ∈ Finset.range n, Z ^ m / (m.factorial : ℝ) := by
        refine Finset.sum_bij (fun j _ ↦ j - 1)
          (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
          (fun j₁ hj₁ j₂ hj₂ heq ↦ by
            have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; omega)
          (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega,
            by have := Finset.mem_range.mp hm; omega⟩, Nat.add_sub_cancel m 1⟩)
          (fun _ _ ↦ rfl)
    _ ≤ Real.exp Z := Real.sum_le_exp_of_nonneg (Finset.sum_nonneg fun k _ ↦ hg_nonneg k) n

/-- Specialization of Proposition 4 (`\label{prop:kahn}`) to `root3` and `canonicalVertex3 n`
($1_n$). -/
theorem prop_4_bounded_driving_distance_canonical {β t : ℝ} (hβ : 1 < β) (ht : 0 < t)
    {n : ℕ} (hn : 1 ≤ n) :
    (roadPoissonLaw β).real {π | drivingDist π root3 (canonicalVertex3 n) ≤ t} ≤
      (2 : ℝ) ^ (-(n : ℝ)) * (t / (n : ℝ)) ^ (β - 1) *
        Real.exp (∑ k ∈ Finset.Ico 1 n, ((k : ℝ) + 1) / (k : ℝ) ^ (β - 1) * t ^ (β - 1)) :=
  prop_4_bounded_driving_distance hβ ht hn (dist_root3_canonicalVertex3 n)

/-- Summability of $\sum_{k \ge 1} \frac{k + 1}{k^{\beta - 1}}$ for $\beta > 3$ (`3_1.tex:676`). -/
theorem summable_kahn_exponent_series {β : ℝ} (hβ : 3 < β) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) / (k : ℝ) ^ (β - 1)) := by
  have hsum_p : Summable (fun k : ℕ ↦ 2 * (1 / (k : ℝ) ^ (β - 2))) :=
    (Real.summable_one_div_nat_rpow.mpr (by linarith)).mul_left 2
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsum_p
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Real.zero_rpow (by linarith : β - 1 ≠ 0), Real.zero_rpow (by linarith : β - 2 ≠ 0)]
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hpow : (k : ℝ) ^ (β - 1) = (k : ℝ) * (k : ℝ) ^ (β - 2) := by
      rw [show β - 1 = 1 + (β - 2) by ring, Real.rpow_add hk_pos, Real.rpow_one]
    calc ((k : ℝ) + 1) / (k : ℝ) ^ (β - 1) ≤ (2 * (k : ℝ)) / ((k : ℝ) * (k : ℝ) ^ (β - 2)) := by
          rw [hpow]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * (1 / (k : ℝ) ^ (β - 2)) := by field_simp

/-- **Remark (`3_1.tex:675-680`)**: for $\beta > 3$ and $t > 0$, there exists $C > 0$ independent
of $n$ such that $\mathbb{P}(T(x, y) \le t) \le C \cdot 2^{-n} (t / n)^{\beta - 1}$ for all
$n \ge 1$ and $d(x, y) = n$. -/
theorem remark_bounded_driving_distance_bigO {β t : ℝ} (hβ : 3 < β) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ {x y : Tree3}, tree3.dist x y = n →
      (roadPoissonLaw β).real {π | drivingDist π x y ≤ t} ≤
        C * ((2 : ℝ) ^ (-(n : ℝ)) * (t / (n : ℝ)) ^ (β - 1)) := by
  let f : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) / (k : ℝ) ^ (β - 1) * t ^ (β - 1)
  have hf_sum : Summable f := (summable_kahn_exponent_series hβ).mul_right (t ^ (β - 1))
  refine ⟨Real.exp (∑' k : ℕ, f k), Real.exp_pos _, fun {n} hn {x y} hdist ↦ ?_⟩
  have hpartial : ∑ k ∈ Finset.Ico 1 n, f k ≤ ∑' k : ℕ, f k :=
    hf_sum.sum_le_tsum (Finset.Ico 1 n) fun k _ ↦ by dsimp only [f]; positivity
  calc (roadPoissonLaw β).real {π | drivingDist π x y ≤ t}
      ≤ (2 : ℝ) ^ (-(n : ℝ)) * (t / (n : ℝ)) ^ (β - 1) * Real.exp (∑ k ∈ Finset.Ico 1 n, f k) :=
        prop_4_bounded_driving_distance (by linarith) ht hn hdist
    _ ≤ (2 : ℝ) ^ (-(n : ℝ)) * (t / (n : ℝ)) ^ (β - 1) * Real.exp (∑' k : ℕ, f k) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpartial) (by positivity)
    _ = Real.exp (∑' k : ℕ, f k) * ((2 : ℝ) ^ (-(n : ℝ)) * (t / (n : ℝ)) ^ (β - 1)) := by ring

end Proposition4AndRemark

end Papers.arxiv_2310_09286
