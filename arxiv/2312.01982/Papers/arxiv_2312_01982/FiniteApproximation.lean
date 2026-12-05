module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Curry, Washington Mio, Tom Needham,
   Osman Berat Okutan, Florian Russold, "Stability and Approximations for Decorated Reeb
   Spaces", arXiv:2312.01982, https://arxiv.org/abs/2312.01982. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_01982/README.md.
-/

public import Papers.arxiv_2312_01982.BarcodeStability
public import Papers.arxiv_2312_01982.DecoratedStability
public import Papers.arxiv_2312_01982.GraphAlgorithm
public import Papers.arxiv_2312_01982.MetricFields
public import Papers.arxiv_2312_01982.PersistenceSlice
public import Papers.arxiv_2312_01982.ReebSpace

import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.Compact

/-!
# Finite Approximations of Decorated Reeb Spaces

This module formalizes Section 4.2 of Curry, Mio, Needham, Okutan, and Russold, *Stability and
Approximations for Decorated Reeb Spaces* (`arXiv:2312.01982`), in Lean with standard axioms.

Given a connected, locally path-connected metric field $(X, f)$ with
$(L, \varepsilon)$-connectivity, $\delta > 0$, and a finite $(\delta, \delta)$-net $V \subseteq X$
(satisfying $d_X(x, v) < \delta$ and $d_M(f(x), f(v)) \le \delta$), the proximity graph
$G = \mathrm{proximityGraph}(V, 3\delta)$ with $g = f|_V$ is connected and approximates the
continuous Reeb radius, filtration decoration $D_f$, and barcode decoration $B_{f,k}^{\lambda,c}$.

## Main declarations and source correspondence

In `socg_submission.tex` (`arXiv:2312.01982`, Section 4.2,
lines 563–604):
- `proximityGraph`, `proximityGraph_adj`, `connected_proximityGraph`: $r$-proximity graph on
  $V \subseteq X$ and connectedness of `proximityGraph V (3 * δ)`.
- Proposition 24 (, lines 567–581):
  `graphReebRadius_le_reebRadius_add`, `reebRadius_le_graphReebRadius_add`,
  `abs_reebRadius_sub_graphReebRadius_le`, and `graphReebRadius_stated_bound_counterexample`.
- Theorem 25 (, lines 583–595): `finiteApproxRel`,
  `finiteApproxReebCorrespondence`, `isTripleCorrespondence_finiteApproximation`, and
  `hatGHDist_finiteApproximation_le`.
- Corollary 26 (, lines 597–603):
  `isFieldCorrespondence_finiteBarcodeApproximation` and
  `fieldGHDist_finiteBarcodeApproximation_le`.

## Formalization Notes

- **Proposition 24 (, lines 569, 576–580)**: Line 576 states
  $\rho_f(v_i, v_{i+1}) \le 3L\delta + \varepsilon$ instead of $3L\delta + 2\varepsilon$ from
  Definition 13, giving $|\rho_f(v, w) - \rho_g(v, w)| \le (3L + 1)\delta + \varepsilon$. The
  repaired bound is $(3L + 1)\delta + 2\varepsilon$;
  `graphReebRadius_stated_bound_counterexample` witnesses failure of $(3L + 1)\delta + \varepsilon$
  at $L = 0, \varepsilon = 1, \delta = 1/4$.
- **Theorem 25 (, lines 587–595)**: The source puts only
  $d_X(x, v) \le \delta$ in $R$ and uses Prop. 24; using both $d_X(x, v) \le \delta$ and
  $d_M(f(x), f(v)) \le \delta$ (`finiteApproxRel`) and bypassing the end edges yields
  $|\rho_f(x, y) - \rho_g(v, w)| \le (4L + 1)\delta + 2\varepsilon$, validating the stated
  $((5L + 1)\delta + 3\varepsilon, \delta, (5L + 1)\delta + 3\varepsilon)$-correspondence.
- **Corollary 26 (, line 599)**: The source writes
  $\hat{d}_{\mathrm{GH}}$ by typographical error for $d_{\mathrm{GH}}$ (cf. Theorem 22, line 498).
-/

public section

open CategoryTheory Filter Function Set Topology
open scoped NNReal ENNReal

universe u v v₁ w₁

namespace Papers.arxiv_2312_01982

attribute [local instance] MetricField.instMetricSpace
/-! ### Proximity Graph and Connectedness -/

section ProximityGraph

/-- The $r$-proximity simple graph on a subset $V \subseteq X$, joining distinct points
$v, w \in V$ whenever $d_X(v, w) \le r$. -/
def proximityGraph {X : Type u} [PseudoMetricSpace X] (V : Set X) (r : ℝ) : SimpleGraph V where
  Adj v w := v ≠ w ∧ dist (v : X) (w : X) ≤ r
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unfolding characterization of adjacency in `proximityGraph`. -/
theorem proximityGraph_def {X : Type u} [PseudoMetricSpace X] (V : Set X) (r : ℝ) :
    (proximityGraph V r).Adj = fun v w : V ↦ v ≠ w ∧ dist (v : X) (w : X) ≤ r := by rfl

/-- Adjacency characterization for `proximityGraph`. -/
@[simp, grind =]
theorem proximityGraph_adj {X : Type u} [PseudoMetricSpace X] (V : Set X) (r : ℝ) (v w : V) :
    (proximityGraph V r).Adj v w ↔ v ≠ w ∧ dist (v : X) (w : X) ≤ r := by exact Iff.rfl

private noncomputable def walkFromChain {X : Type u} [PseudoMetricSpace X] {V : Set X} {δ : ℝ}
    (vSeq : ℕ → V) :
    ∀ (m : ℕ), (∀ k < m, dist (vSeq k : X) (vSeq (k + 1) : X) ≤ 3 * δ) →
      {p : (proximityGraph V (3 * δ)).Walk (vSeq 0) (vSeq m) //
        ∀ u ∈ p.support, ∃ k ≤ m, u = vSeq k}
  | 0, _ => ⟨SimpleGraph.Walk.nil, fun u hu ↦ by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
      exact ⟨0, le_rfl, hu⟩⟩
  | m + 1, hdist => by
    let ih := walkFromChain vSeq m fun k hk ↦ hdist k (Nat.lt_succ_of_lt hk)
    by_cases heq : vSeq m = vSeq (m + 1)
    · refine ⟨ih.1.copy rfl heq, fun u hu ↦ ?_⟩
      rw [SimpleGraph.Walk.support_copy] at hu
      obtain ⟨k, hk, rfl⟩ := ih.2 u hu
      exact ⟨k, Nat.le_succ_of_le hk, rfl⟩
    · have hadj : (proximityGraph V (3 * δ)).Adj (vSeq m) (vSeq (m + 1)) :=
        ⟨heq, hdist m (Nat.lt_succ_self m)⟩
      refine ⟨ih.1.concat hadj, fun u hu ↦ ?_⟩
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · obtain ⟨k, hk, rfl⟩ := ih.2 u hu; exact ⟨k, Nat.le_succ_of_le hk, rfl⟩
      · exact ⟨m + 1, le_rfl, rfl⟩

private theorem exists_walk_proximityGraph_of_path {X : Type u} [PseudoMetricSpace X]
    {V : Set X} {δ : ℝ} (hδ : 0 < δ) {P : X → V → Prop}
    (hnet : ∀ z : X, ∃ u : V, dist z u.1 ≤ δ ∧ P z u)
    {x y : X} {v w : V} (hxv : dist x v.1 ≤ δ) (hyw : dist y w.1 ≤ δ) (γ : Path x y) :
    ∃ p : (proximityGraph V (3 * δ)).Walk v w,
      ∀ u ∈ p.support, u = v ∨ u = w ∨ ∃ t : unitInterval, P (γ t) u := by
  classical
  obtain ⟨θ, hθ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) δ hδ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hθ
  let n : ℕ := m + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_step : 1 / (n : ℝ) < θ := by push_cast [n]; exact hm
  let tSeq : ℕ → unitInterval := fun k ↦
    ⟨min ((k : ℝ) / (n : ℝ)) 1, ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩⟩
  have ht0 : tSeq 0 = 0 := Subtype.ext (by simp [tSeq])
  have htn : tSeq n = 1 := Subtype.ext (by dsimp [tSeq]; rw [div_self hn_pos.ne', min_self])
  let vSeq : ℕ → V := fun k ↦
    if k = 0 then v else if k < n then (hnet (γ (tSeq k))).choose else w
  have hv0 : vSeq 0 = v := by simp [vSeq]
  have hvn : vSeq n = w := by simp [vSeq, n]
  have hspec : ∀ k ≤ n, dist (γ (tSeq k)) (vSeq k : X) ≤ δ ∧
      (vSeq k = v ∨ vSeq k = w ∨ ∃ t : unitInterval, P (γ t) (vSeq k)) := fun k hk ↦ by
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨by simpa [vSeq, ht0] using hxv, Or.inl hv0⟩
    · by_cases hkn : k < n
      · simp only [vSeq, hk0, hkn, ↓reduceIte]
        exact ⟨(hnet _).choose_spec.1, Or.inr (Or.inr ⟨tSeq k, (hnet _).choose_spec.2⟩)⟩
      · have hkeq : k = n := le_antisymm hk (not_lt.mp hkn)
        subst hkeq; exact ⟨by simpa [hvn, htn] using hyw, Or.inr (Or.inl hvn)⟩
  have hstep : ∀ k < n, dist (vSeq k : X) (vSeq (k + 1) : X) ≤ 3 * δ := fun k hk ↦ by
    have ht_dist : dist (tSeq k) (tSeq (k + 1)) < θ := by
      change |min ((k : ℝ) / n) 1 - min (((k + 1 : ℕ) : ℝ) / n) 1| < θ
      rw [min_eq_left ((div_le_one hn_pos).mpr (by exact_mod_cast hk.le)),
        min_eq_left ((div_le_one hn_pos).mpr (by exact_mod_cast hk)),
        show (k : ℝ) / n - ((k + 1 : ℕ) : ℝ) / n = -(1 / (n : ℝ)) by push_cast; ring,
        abs_neg, abs_of_pos (by positivity)]
      exact hn_step
    have h1 : dist (vSeq k : X) (γ (tSeq k)) ≤ δ := by
      rw [dist_comm]; exact (hspec k hk.le).1
    linarith [(huc ht_dist).le, (hspec (k + 1) hk).1,
      dist_triangle4 (vSeq k : X) (γ (tSeq k)) (γ (tSeq (k + 1))) (vSeq (k + 1) : X)]
  obtain ⟨p, hp⟩ := walkFromChain vSeq n hstep
  refine ⟨p.copy hv0 hvn, fun u hu ↦ ?_⟩
  rw [SimpleGraph.Walk.support_copy] at hu
  obtain ⟨k, hk, rfl⟩ := hp u hu; exact (hspec k hk).2

/-- If $X$ is a connected, locally path-connected metric space and $V \subseteq X$ is a
$\delta$-net ($\delta > 0$), then the proximity graph `proximityGraph V (3 * δ)` is connected. -/
theorem connected_proximityGraph {X : Type u} [MetricSpace X] [ConnectedSpace X]
    [LocallyPathConnectedSpace X] (V : Set X) {δ : ℝ} (hδ : 0 < δ)
    (hnet : ∀ x : X, ∃ v ∈ V, dist x v ≤ δ) :
    (proximityGraph V (3 * δ)).Connected := by
  have hne : Nonempty V :=
    let ⟨x₀⟩ := (inferInstance : Nonempty X); let ⟨v, hv, _⟩ := hnet x₀; ⟨⟨v, hv⟩⟩
  refine SimpleGraph.Connected.mk fun v w ↦ ?_
  have : PathConnectedSpace X := .of_locallyPathConnectedSpace
  obtain ⟨γ⟩ := PathConnectedSpace.joined (v : X) (w : X)
  have hnet' : ∀ z : X, ∃ u : V, dist z u.1 ≤ δ ∧ True := fun z ↦
    let ⟨u, hu, hd⟩ := hnet z; ⟨⟨u, hu⟩, hd, trivial⟩
  obtain ⟨p, _⟩ := exists_walk_proximityGraph_of_path hδ hnet' (v := v) (w := w)
    (by simpa using hδ.le) (by simpa using hδ.le) γ
  exact ⟨p⟩

end ProximityGraph

/-! ### Proposition 24: Approximation of the Reeb Radius and Stated-Bound Counterexample -/

section Proposition24

private theorem exists_path_of_walk_proximityGraph {X : Type u} [PseudoMetricSpace X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] {M : Type v} [PseudoMetricSpace M]
    {f : C(X, M)} {L ε : ℝ} (hf : HasLEConnectivity f L ε) {V : Set X} {δ : ℝ} (hδ : 0 ≤ δ)
    {x₀ : X} {C : ℝ} {u w : V} (q : (proximityGraph V (3 * δ)).Walk u w)
    (hq : ∀ z ∈ q.support, dist (f x₀) (f z.1) ≤ C) {η : ℝ} (hη : 0 < η) :
    ∃ γ : Path u.1 w.1, ∀ t : unitInterval,
      dist (f x₀) (f (γ t)) ≤ C + (3 * L * δ + 2 * ε + η) := by
  induction q with
  | @nil a =>
    have hL := hf.1; have hε := hf.2.1
    exact ⟨Path.refl a.1, fun _ ↦ (hq a (by simp)).trans (le_add_of_nonneg_right (by positivity))⟩
  | @cons u u' w hadj q' ih =>
    obtain ⟨γ', hγ'⟩ :=
      ih fun z hz ↦ hq z (SimpleGraph.Walk.support_subset_support_cons q' hadj hz)
    have hu_le : dist (f x₀) (f u.1) ≤ C := hq u (SimpleGraph.Walk.start_mem_support _)
    obtain ⟨α, hα⟩ := exists_path_pathReebCost_lt_of_reebRadius_lt
      (by have := hf.2.2 u.1 u'.1; have := mul_le_mul_of_nonneg_left hadj.2 hf.1; linarith :
        reebRadius f u.1 u'.1 < 3 * L * δ + 2 * ε + η)
    refine ⟨α.trans γ', fun t ↦ ?_⟩
    have ht : (α.trans γ') t ∈ range α ∪ range γ' := by rw [← Path.trans_range]; exact ⟨t, rfl⟩
    rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [← hs]
      linarith [(dist_le_pathReebCost f α s).trans hα.le, dist_triangle (f x₀) (f u.1) (f (α s))]
    · rw [← hs]; exact hγ' s

/-- Upper bound $\rho_g(v, w) \le \rho_f(v, w) + \delta$ for the $(\delta, \delta)$-net
proximity graph $G = \mathrm{proximityGraph}(V, 3\delta)$. -/
theorem graphReebRadius_le_reebRadius_add {X : Type u} [MetricSpace X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] {M : Type v} [MetricSpace M]
    {f : C(X, M)} {δ : ℝ} (hδ : 0 < δ) {V : Set X}
    (hnet : ∀ x : X, ∃ v ∈ V, dist x v < δ ∧ dist (f x) (f v) ≤ δ) (v w : V) :
    graphReebRadius (proximityGraph V (3 * δ)) (fun u : V ↦ f u.1) v w ≤
      reebRadius f v.1 w.1 + δ := by
  let g : V → M := fun u ↦ f u.1
  rw [← sub_le_iff_le_add, le_reebRadius_iff]; intro γ; rw [sub_le_iff_le_add]
  have hnet' : ∀ z : X, ∃ u : V, dist z u.1 ≤ δ ∧ dist (f z) (f u.1) ≤ δ := fun z ↦
    let ⟨u, hu, hxd, hfd⟩ := hnet z; ⟨⟨u, hu⟩, hxd.le, hfd⟩
  obtain ⟨p, hp⟩ := exists_walk_proximityGraph_of_path hδ hnet' (v := v) (w := w)
    (by simpa using hδ.le) (by simpa using hδ.le) γ
  refine (graphReebRadius_le_walkReebCost g p).trans ((walkReebCost_le_iff g p).mpr ?_)
  refine ⟨add_nonneg (pathReebCost_nonneg f γ) hδ.le, fun u hu ↦ ?_⟩
  rcases hp u hu with rfl | rfl | ⟨t, ht⟩
  · simp only [g, dist_self]; exact add_nonneg (pathReebCost_nonneg f γ) hδ.le
  · exact (dist_endpoints_le_pathReebCost f γ).trans (le_add_of_nonneg_right hδ.le)
  · linarith [dist_le_pathReebCost f γ t, dist_triangle (f v.1) (f (γ t)) (f u.1)]

/-- Lower bound $\rho_f(v, w) \le \rho_g(v, w) + 3L\delta + 2\varepsilon$ for the
$(\delta, \delta)$-net proximity graph $G = \mathrm{proximityGraph}(V, 3\delta)$. -/
theorem reebRadius_le_graphReebRadius_add {X : Type u} [MetricSpace X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] {M : Type v} [MetricSpace M]
    {f : C(X, M)} {L ε δ : ℝ} (hf : HasLEConnectivity f L ε) (hδ : 0 < δ)
    {V : Set X} (hV_fin : V.Finite)
    (hnet : ∀ x : X, ∃ v ∈ V, dist x v < δ ∧ dist (f x) (f v) ≤ δ) (v w : V) :
    reebRadius f v.1 w.1 ≤
      graphReebRadius (proximityGraph V (3 * δ)) (fun u : V ↦ f u.1) v w +
        (3 * L * δ + 2 * ε) := by
  let g : V → M := fun u ↦ f u.1
  have hG : (proximityGraph V (3 * δ)).Connected :=
    connected_proximityGraph V hδ fun x ↦ let ⟨u, hu, hxd, _⟩ := hnet x; ⟨u, hu, hxd.le⟩
  have : Finite V := hV_fin.to_subtype
  obtain ⟨p, hp⟩ := exists_walk_walkReebCost_eq_graphReebRadius hG g v w
  rw [← hp]
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  obtain ⟨γ, hγ⟩ := exists_path_of_walk_proximityGraph hf hδ.le p
    (fun z hz ↦ dist_le_walkReebCost_of_mem_support g p hz) (half_pos hη)
  linarith [reebRadius_le_pathReebCost f γ, (pathReebCost_le_iff f γ).mpr hγ]

/-- Proximity-graph Reeb-radius approximation: for a finite $(\delta, \delta)$-net
$V \subseteq X$ on an $(L, \varepsilon)$-connected, connected, locally path-connected metric
field $(X, f)$, $|\rho_f(v, w) - \rho_g(v, w)| \le (3L + 1)\delta + 2\varepsilon$ for all
$v, w \in V$. -/
theorem abs_reebRadius_sub_graphReebRadius_le {X : Type u} [MetricSpace X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] {M : Type v} [MetricSpace M]
    {f : C(X, M)} {L ε δ : ℝ} (hf : HasLEConnectivity f L ε) (hδ : 0 < δ)
    {V : Set X} (hV_fin : V.Finite)
    (hnet : ∀ x : X, ∃ v ∈ V, dist x v < δ ∧ dist (f x) (f v) ≤ δ) (v w : V) :
    |reebRadius f v.1 w.1 -
        graphReebRadius (proximityGraph V (3 * δ)) (fun u : V ↦ f u.1) v w| ≤
      (3 * L + 1) * δ + 2 * ε := by
  have hL := hf.1; have hε := hf.2.1; have hLδ : 0 ≤ 3 * L * δ := by positivity
  exact abs_le.mpr ⟨by linarith [graphReebRadius_le_reebRadius_add hδ hnet v w],
    by linarith [reebRadius_le_graphReebRadius_add hf hδ hV_fin hnet v w]⟩

private lemma spikeField_lipschitz (a b : unitInterval) :
    dist (max (0 : ℝ) (2 - 32 * |(a : ℝ) - 1 / 2|))
      (max (0 : ℝ) (2 - 32 * |(b : ℝ) - 1 / 2|)) ≤ 32 * dist a b := by
  have hmax : ∀ u v : ℝ, |max (0 : ℝ) u - max (0 : ℝ) v| ≤ |u - v| := fun u v ↦ by
    rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩ <;> simp only [sub_le_iff_le_add, max_le_iff]
    · exact ⟨by positivity, by linarith [le_max_right 0 v, le_abs_self (u - v)]⟩
    · exact ⟨by positivity, by linarith [le_max_right 0 u, neg_le_abs (u - v)]⟩
  refine (hmax _ _).trans ?_
  rw [show (2 - 32 * |(a : ℝ) - 1 / 2|) - (2 - 32 * |(b : ℝ) - 1 / 2|) =
      32 * (|(b : ℝ) - 1 / 2| - |(a : ℝ) - 1 / 2|) by ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 32)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have htri := abs_abs_sub_abs_le_abs_sub ((b : ℝ) - 1 / 2) ((a : ℝ) - 1 / 2)
  rw [show ((b : ℝ) - 1 / 2) - ((a : ℝ) - 1 / 2) = -((a : ℝ) - (b : ℝ)) by ring, abs_neg] at htri
  exact htri

private lemma mem_spikeSample_of_val {x : unitInterval} {V : Set unitInterval}
    (hV : V = { ⟨0, by norm_num⟩, ⟨7 / 16, by norm_num⟩, ⟨29 / 64, by norm_num⟩,
      ⟨15 / 32, by norm_num⟩, ⟨31 / 64, by norm_num⟩, ⟨1 / 2, by norm_num⟩,
      ⟨33 / 64, by norm_num⟩, ⟨17 / 32, by norm_num⟩, ⟨35 / 64, by norm_num⟩,
      ⟨9 / 16, by norm_num⟩, ⟨1, by norm_num⟩ })
    (hx : (x : ℝ) = 0 ∨ (x : ℝ) = 7 / 16 ∨ (x : ℝ) = 29 / 64 ∨ (x : ℝ) = 15 / 32 ∨
      (x : ℝ) = 31 / 64 ∨ (x : ℝ) = 1 / 2 ∨ (x : ℝ) = 33 / 64 ∨ (x : ℝ) = 17 / 32 ∨
      (x : ℝ) = 35 / 64 ∨ (x : ℝ) = 9 / 16 ∨ (x : ℝ) = 1) :
    x ∈ V := by
  subst hV
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  exact hx

/-- Counterexample refuting the tighter bound $(3L + 1)\delta + \varepsilon$: on $X = [0, 1]$,
$M = \mathbb{R}$, $f(t) = \max(0, 2 - 32|t - 1/2|)$ has $(0, 1)$-connectivity, and the 11-point
sample $V = \{0, 7/16, 29/64, 15/32, 31/64, 1/2, 33/64, 17/32, 35/64, 9/16, 1\}$ satisfies
all $(\delta, \delta)$-net hypotheses for $\delta = 1/4$, yet $\rho_f(0, 1) = 2$ and
$\rho_g(0, 1) = 0$, violating $(3L + 1)\delta + \varepsilon = 5/4$. -/
theorem graphReebRadius_stated_bound_counterexample :
    let f : C(unitInterval, ℝ) :=
      ⟨fun t ↦ max 0 (2 - 32 * |(t : ℝ) - 1 / 2|), by fun_prop⟩
    let V : Set unitInterval :=
      { ⟨0, by norm_num⟩, ⟨7 / 16, by norm_num⟩, ⟨29 / 64, by norm_num⟩,
        ⟨15 / 32, by norm_num⟩, ⟨31 / 64, by norm_num⟩, ⟨1 / 2, by norm_num⟩,
        ⟨33 / 64, by norm_num⟩, ⟨17 / 32, by norm_num⟩, ⟨35 / 64, by norm_num⟩,
        ⟨9 / 16, by norm_num⟩, ⟨1, by norm_num⟩ }
    let G := proximityGraph V (3 * (1 / 4 : ℝ))
    let g : V → ℝ := fun v ↦ f v.1
    ∃ (h0 : (0 : unitInterval) ∈ V) (h1 : (1 : unitInterval) ∈ V),
      HasLEConnectivity f 0 1 ∧
        V.Finite ∧
        (∀ x : unitInterval, ∃ v ∈ V, dist x v < 1 / 4 ∧ dist (f x) (f v) ≤ 1 / 4) ∧
        reebRadius f 0 1 = 2 ∧
        graphReebRadius G g ⟨0, h0⟩ ⟨1, h1⟩ = 0 ∧
        (3 * (0 : ℝ) + 1) * (1 / 4) + 1 <
          |reebRadius f 0 1 - graphReebRadius G g ⟨0, h0⟩ ⟨1, h1⟩| := by
  extract_lets f V G g
  have h0 : (0 : unitInterval) ∈ V :=
    mem_spikeSample_of_val rfl (by change (0 : ℝ) = _ ∨ _; norm_num)
  have h1 : (1 : unitInterval) ∈ V :=
    mem_spikeSample_of_val rfl (by change (1 : ℝ) = _ ∨ _; norm_num)
  have h7 : (⟨7 / 16, by norm_num⟩ : unitInterval) ∈ V :=
    mem_spikeSample_of_val rfl (by dsimp; norm_num)
  have h9 : (⟨9 / 16, by norm_num⟩ : unitInterval) ∈ V :=
    mem_spikeSample_of_val rfl (by dsimp; norm_num)
  have hf_bounds : ∀ t : unitInterval, 0 ≤ f t ∧ f t ≤ 2 := fun t ↦
    ⟨le_max_left _ _, max_le (by norm_num) (by linarith [abs_nonneg ((t : ℝ) - 1 / 2)])⟩
  have hzero : ∀ {t : unitInterval}, (t : ℝ) ≤ 7 / 16 ∨ 9 / 16 ≤ (t : ℝ) → f t = 0 :=
    fun {t} ht ↦ max_eq_left <| by
      rcases ht with ht | ht <;>
        linarith [neg_le_abs ((t : ℝ) - 1 / 2), le_abs_self ((t : ℝ) - 1 / 2)]
  have hf_conn : HasLEConnectivity f 0 1 := by
    refine ⟨le_rfl, zero_le_one, fun x y ↦ ?_⟩
    have : PathConnectedSpace unitInterval := .of_locallyPathConnectedSpace
    obtain ⟨γ⟩ := PathConnectedSpace.joined x y
    refine (reebRadius_le_pathReebCost f γ).trans ((pathReebCost_le_iff f γ).mpr fun t ↦ ?_)
    have hx := hf_bounds x; have ht := hf_bounds (γ t)
    rw [Real.dist_eq, abs_le]; constructor <;> linarith
  have hnet : ∀ x : unitInterval, ∃ v ∈ V, dist x v < 1 / 4 ∧ dist (f x) (f v) ≤ 1 / 4 := by
    intro x
    have hx0 : (0 : ℝ) ≤ (x : ℝ) := x.2.1
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    by_cases hA : (x : ℝ) < 1 / 4
    · exact ⟨0, h0, by change |(x : ℝ) - 0| < 1 / 4; rw [abs_lt]; constructor <;> linarith,
        by rw [hzero (Or.inl (by linarith)), hzero (Or.inl (by norm_num)), dist_self]; norm_num⟩
    · by_cases hB : (x : ℝ) ≤ 7 / 16
      · exact ⟨⟨7 / 16, by norm_num⟩, h7,
          by change |(x : ℝ) - 7 / 16| < 1 / 4; rw [abs_lt]; constructor <;> linarith,
          by rw [hzero (Or.inl hB), hzero (Or.inl (by norm_num)), dist_self]; norm_num⟩
      · by_cases hC : (3 / 4 : ℝ) < (x : ℝ)
        · exact ⟨1, h1, by change |(x : ℝ) - 1| < 1 / 4; rw [abs_lt]; constructor <;> linarith,
            by
              rw [hzero (Or.inr (by linarith)), hzero (Or.inr (by norm_num)), dist_self]
              norm_num⟩
        · by_cases hD : (9 / 16 : ℝ) ≤ (x : ℝ)
          · exact ⟨⟨9 / 16, by norm_num⟩, h9,
              by change |(x : ℝ) - 9 / 16| < 1 / 4; rw [abs_lt]; constructor <;> linarith,
              by rw [hzero (Or.inr hD), hzero (Or.inr (by norm_num)), dist_self]; norm_num⟩
          · let k : ℕ := Nat.floor (64 * (x : ℝ) + 1 / 2)
            have hk_lo := Nat.floor_le (by linarith : 0 ≤ 64 * (x : ℝ) + 1 / 2)
            have hk_hi := Nat.lt_floor_add_one (64 * (x : ℝ) + 1 / 2)
            have hk28 : 28 ≤ k := Nat.le_floor (by linarith)
            have hk36 : k ≤ 36 :=
              Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (k : ℝ) < 37))
            let v : unitInterval := ⟨(k : ℝ) / 64, ⟨by positivity,
              by rw [div_le_one (by norm_num)]; exact_mod_cast hk36.trans (by norm_num)⟩⟩
            have hv_mem : v ∈ V :=
              mem_spikeSample_of_val rfl (by interval_cases k <;> norm_num [v])
            have hdist_x : |(x : ℝ) - (v : ℝ)| ≤ 1 / 128 := by
              change |(x : ℝ) - (k : ℝ) / 64| ≤ 1 / 128; rw [abs_le]; constructor <;> linarith
            exact ⟨v, hv_mem, by rw [Subtype.dist_eq, Real.dist_eq]; linarith,
              (spikeField_lipschitz x v).trans (by rw [Subtype.dist_eq, Real.dist_eq]; linarith)⟩
  have hreeb : reebRadius f 0 1 = 2 := by
    refine le_antisymm (by linarith [hf_conn.2.2 0 1]) ?_
    rw [le_reebRadius_iff]
    intro γ
    have hconn := isPreconnected_range (continuous_subtype_val.comp γ.continuous)
    have hmem0 : (0 : ℝ) ∈ range fun t : unitInterval ↦ (γ t : ℝ) := ⟨0, by simp⟩
    have hmem1 : (1 : ℝ) ∈ range fun t : unitInterval ↦ (γ t : ℝ) := ⟨1, by simp⟩
    have hmid : (1 / 2 : ℝ) ∈ range fun t : unitInterval ↦ (γ t : ℝ) :=
      hconn.Icc_subset hmem0 hmem1 ⟨by norm_num, by norm_num⟩
    obtain ⟨t₀, ht₀⟩ := hmid
    dsimp only at ht₀
    have hval : dist (f 0) (f (γ t₀)) = 2 := by
      change dist (max (0 : ℝ) (2 - 32 * |(0 : ℝ) - 1 / 2|))
        (max (0 : ℝ) (2 - 32 * |(γ t₀ : ℝ) - 1 / 2|)) = 2
      rw [ht₀, Real.dist_eq]; norm_num
    exact hval ▸ dist_le_pathReebCost f γ t₀
  have hgraph : graphReebRadius G g ⟨0, h0⟩ ⟨1, h1⟩ = 0 := by
    let v0 : V := ⟨0, h0⟩; let v7 : V := ⟨⟨7 / 16, by norm_num⟩, h7⟩
    let v9 : V := ⟨⟨9 / 16, by norm_num⟩, h9⟩; let v1 : V := ⟨1, h1⟩
    have hadj : ∀ a b : V, (a : ℝ) ≠ (b : ℝ) → |(a : ℝ) - (b : ℝ)| ≤ 3 / 4 → G.Adj a b :=
      fun a b hne hd ↦ ⟨fun h ↦ hne (congrArg (fun u : V ↦ (u : ℝ)) h), by
        change |(a : ℝ) - (b : ℝ)| ≤ 3 * (1 / 4 : ℝ); linarith⟩
    let p : G.Walk v0 v1 := .cons (hadj v0 v7 (by norm_num [v0, v7]) (by norm_num [v0, v7]))
      (.cons (hadj v7 v9 (by norm_num [v7, v9]) (by norm_num [v7, v9]))
        (.cons (hadj v9 v1 (by norm_num [v9, v1]) (by norm_num [v9, v1])) .nil))
    have hcost : walkReebCost g p = 0 := by
      refine le_antisymm ((walkReebCost_le_iff g p).mpr ⟨le_rfl, fun u hu ↦ ?_⟩)
        (walkReebCost_nonneg g p)
      have hv0 : g v0 = 0 := hzero (Or.inl (by norm_num [v0]))
      have hv7 : g v7 = 0 := hzero (Or.inl (by norm_num [v7]))
      have hv9 : g v9 = 0 := hzero (Or.inr (by norm_num [v9]))
      have hv1 : g v1 = 0 := hzero (Or.inr (by norm_num [v1]))
      simp only [p, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> simp only [hv0, hv7, hv9, hv1, dist_self, le_rfl]
    exact le_antisymm ((graphReebRadius_le_walkReebCost g p).trans_eq hcost)
      (graphReebRadius_nonneg G g v0 v1)
  refine ⟨h0, h1, hf_conn, Set.toFinite V, hnet, hreeb, hgraph, ?_⟩
  rw [hreeb, hgraph]; norm_num

end Proposition24

/-! ### Theorem 25: Finite Approximation of Filtration-Decorated Reeb Spaces -/

section Theorem25

/-- The $(\delta, \delta)$-approximation relation between $X$ and a subset $V \subseteq X$ with
respect to $f : C(X, M)$: $(x, v) \in \mathrm{finiteApproxRel}(V, f, \delta)$ iff
$d_X(x, v) \le \delta$ and $d_M(f(x), f(v)) \le \delta$. -/
def finiteApproxRel {X : Type u} [PseudoMetricSpace X] {M : Type v} [PseudoMetricSpace M]
    (V : Set X) (f : C(X, M)) (δ : ℝ) : Set (X × V) :=
  {p | dist p.1 p.2.1 ≤ δ ∧ dist (f p.1) (f p.2.1) ≤ δ}

/-- Unfolding characterization of `finiteApproxRel`. -/
theorem finiteApproxRel_def {X : Type u} [PseudoMetricSpace X] {M : Type v} [PseudoMetricSpace M]
    (V : Set X) (f : C(X, M)) (δ : ℝ) :
    finiteApproxRel V f δ = {p | dist p.1 p.2.1 ≤ δ ∧ dist (f p.1) (f p.2.1) ≤ δ} := by rfl

/-- Membership characterization for `finiteApproxRel`. -/
@[simp, grind =]
theorem mem_finiteApproxRel_iff {X : Type u} [PseudoMetricSpace X] {M : Type v}
    [PseudoMetricSpace M] {V : Set X} {f : C(X, M)} {δ : ℝ} {p : X × V} :
    p ∈ finiteApproxRel V f δ ↔
      dist p.1 p.2.1 ≤ δ ∧ dist (f p.1) (f p.2.1) ≤ δ := by exact Iff.rfl

/-- The induced correspondence between `ReebSpace f` and
`GraphReebSpace (proximityGraph V (3 * δ)) hG (fun v ↦ f v.1)` arising from
`finiteApproxRel V f δ`. -/
def finiteApproxReebCorrespondence {X : Type u} [PseudoMetricSpace X] {M : Type v} [MetricSpace M]
    {V : Set X} (f : C(X, M)) (δ : ℝ) (hG : (proximityGraph V (3 * δ)).Connected) :
    Set (ReebSpace f × GraphReebSpace (proximityGraph V (3 * δ)) hG fun v : V ↦ f v.1) :=
  {q | ∃ p ∈ finiteApproxRel V f δ,
    reebQuotientMap f p.1 = q.1 ∧
      graphReebQuotientMap (proximityGraph V (3 * δ)) hG (fun v : V ↦ f v.1) p.2 = q.2}

/-- Unfolding characterization of `finiteApproxReebCorrespondence`. -/
theorem finiteApproxReebCorrespondence_def {X : Type u} [PseudoMetricSpace X] {M : Type v}
    [MetricSpace M] {V : Set X} (f : C(X, M)) (δ : ℝ)
    (hG : (proximityGraph V (3 * δ)).Connected) :
    finiteApproxReebCorrespondence f δ hG =
      {q | ∃ p ∈ finiteApproxRel V f δ,
        reebQuotientMap f p.1 = q.1 ∧
          graphReebQuotientMap (proximityGraph V (3 * δ)) hG
            (fun v : V ↦ f v.1) p.2 = q.2} := by rfl

/-- Membership characterization for `finiteApproxReebCorrespondence`. -/
@[simp, grind =]
theorem mem_finiteApproxReebCorrespondence_iff {X : Type u} [PseudoMetricSpace X] {M : Type v}
    [MetricSpace M] {V : Set X} {f : C(X, M)} {δ : ℝ}
    {hG : (proximityGraph V (3 * δ)).Connected}
    {q : ReebSpace f × GraphReebSpace (proximityGraph V (3 * δ)) hG fun v : V ↦ f v.1} :
    q ∈ finiteApproxReebCorrespondence f δ hG ↔
      ∃ p ∈ finiteApproxRel V f δ,
        reebQuotientMap f p.1 = q.1 ∧
          graphReebQuotientMap (proximityGraph V (3 * δ)) hG
            (fun v : V ↦ f v.1) p.2 = q.2 := by exact Iff.rfl

private theorem graphReebRadius_le_reebRadius_add_of_finiteApproxRel
    {X : Type u} [MetricSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    {M : Type v} [MetricSpace M] {f : C(X, M)} {L ε δ : ℝ} (hf : HasLEConnectivity f L ε)
    (hδ : 0 < δ) {V : Set X} (hnet : ∀ x : X, ∃ v ∈ V, dist x v < δ ∧ dist (f x) (f v) ≤ δ)
    {x y : X} {v w : V} (hxv : (x, v) ∈ finiteApproxRel V f δ)
    (hyw : (y, w) ∈ finiteApproxRel V f δ) :
    graphReebRadius (proximityGraph V (3 * δ)) (fun u : V ↦ f u.1) v w ≤
      reebRadius f x y + ((L + 1) * δ + 2 * ε) := by
  let g : V → M := fun u ↦ f u.1
  rw [← sub_le_iff_le_add, le_reebRadius_iff]
  intro γ
  rw [sub_le_iff_le_add]
  have hnet' : ∀ z : X, ∃ u : V, dist z u.1 ≤ δ ∧ dist (f z) (f u.1) ≤ δ := fun z ↦
    let ⟨u, hu, hxd, hfd⟩ := hnet z; ⟨⟨u, hu⟩, hxd.le, hfd⟩
  obtain ⟨p, hp⟩ := exists_walk_proximityGraph_of_path hδ hnet' hxv.1 hyw.1 γ
  refine (graphReebRadius_le_walkReebCost g p).trans ((walkReebCost_le_iff g p).mpr ?_)
  have hL := hf.1; have hε := hf.2.1; have hγ_nn := pathReebCost_nonneg f γ
  have hfxv : dist (f v.1) (f x) ≤ L * δ + 2 * ε := by
    have := dist_map_le_reebRadius f v.1 x; have := hf.2.2 v.1 x
    have := mul_le_mul_of_nonneg_left (by rw [dist_comm]; exact hxv.1 : dist v.1 x ≤ δ) hL
    linarith
  refine ⟨by positivity, fun u hu ↦ ?_⟩
  rcases hp u hu with rfl | huw | ⟨t, ht⟩
  · simp only [g, dist_self]; positivity
  · rw [huw]
    linarith [dist_endpoints_le_pathReebCost f γ, hyw.2,
      dist_triangle4 (f v.1) (f x) (f y) (f w.1)]
  · linarith [dist_le_pathReebCost f γ t, dist_triangle4 (f v.1) (f x) (f (γ t)) (f u.1)]

private theorem reebRadius_le_graphReebRadius_add_of_finiteApproxRel
    {X : Type u} [MetricSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    {M : Type v} [MetricSpace M] {f : C(X, M)} {L ε δ : ℝ} (hf : HasLEConnectivity f L ε)
    (hδ : 0 < δ) {V : Set X} (hV_fin : V.Finite)
    (hG : (proximityGraph V (3 * δ)).Connected)
    {x y : X} {v w : V} (hxv : (x, v) ∈ finiteApproxRel V f δ)
    (hyw : (y, w) ∈ finiteApproxRel V f δ) :
    reebRadius f x y ≤
      graphReebRadius (proximityGraph V (3 * δ)) (fun u : V ↦ f u.1) v w +
        ((4 * L + 1) * δ + 2 * ε) := by
  let g : V → M := fun u ↦ f u.1
  have : Finite V := hV_fin.to_subtype
  obtain ⟨p, hp⟩ := exists_walk_walkReebCost_eq_graphReebRadius hG g v w
  rw [← hp]
  have hL := hf.1; have hε := hf.2.1; have hLδ : 0 ≤ L * δ := by positivity
  cases p with
  | nil =>
    rw [walkReebCost_nil, zero_add]
    have hyw' : dist v.1 y ≤ δ := by rw [dist_comm]; exact hyw.1
    have hdx : dist x y ≤ 2 * δ := by linarith [dist_triangle x v.1 y, hxv.1]
    linarith [hf.2.2 x y, mul_le_mul_of_nonneg_left hdx hL]
  | @cons _ v₁ _ hadj q =>
    set p₀ := SimpleGraph.Walk.cons hadj q
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    have hη3 : 0 < η / 3 := by linarith
    have hdx0 : dist x v₁.1 ≤ 4 * δ := by linarith [dist_triangle x v.1 v₁.1, hxv.1, hadj.2]
    obtain ⟨α₀, hα₀⟩ := exists_path_pathReebCost_lt_of_reebRadius_lt
      (by linarith [hf.2.2 x v₁.1, mul_le_mul_of_nonneg_left hdx0 hL] :
        reebRadius f x v₁.1 < 4 * L * δ + 2 * ε + η / 3)
    have hq_bound : ∀ z ∈ q.support, dist (f x) (f z.1) ≤ δ + walkReebCost g p₀ := fun z hz ↦ by
      have := dist_le_walkReebCost_of_mem_support g p₀
        (SimpleGraph.Walk.support_subset_support_cons q hadj hz)
      linarith [dist_triangle (f x) (f v.1) (f z.1), hxv.2]
    obtain ⟨β, hβ⟩ := exists_path_of_walk_proximityGraph hf hδ.le q hq_bound hη3
    have hdy1 : dist w.1 y ≤ δ := by rw [dist_comm]; exact hyw.1
    obtain ⟨α₁, hα₁⟩ := exists_path_pathReebCost_lt_of_reebRadius_lt
      (by linarith [hf.2.2 w.1 y, mul_le_mul_of_nonneg_left hdy1 hL] :
        reebRadius f w.1 y < L * δ + 2 * ε + η / 3)
    have hxw_f := hq_bound w q.end_mem_support
    let γ : Path x y := (α₀.trans β).trans α₁
    have hcost : pathReebCost f γ ≤ walkReebCost g p₀ + ((4 * L + 1) * δ + 2 * ε) + η / 3 := by
      rw [pathReebCost_le_iff]; intro t
      have hw_nn : 0 ≤ walkReebCost g p₀ := walkReebCost_nonneg g p₀
      have ht : γ t ∈ range (α₀.trans β) ∪ range α₁ := by rw [← Path.trans_range]; exact ⟨t, rfl⟩
      rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
      · have hs' : (α₀.trans β) s ∈ range α₀ ∪ range β := by
          rw [← Path.trans_range]; exact ⟨s, rfl⟩
        rcases hs' with ⟨r, hr⟩ | ⟨r, hr⟩
        · rw [← hs, ← hr]; linarith [(dist_le_pathReebCost f α₀ r).trans hα₀.le]
        · rw [← hs, ← hr]; linarith [hβ r]
      · rw [← hs]; linarith [(dist_le_pathReebCost f α₁ s).trans hα₁.le,
          dist_triangle (f x) (f w.1) (f (α₁ s))]
    linarith [reebRadius_le_pathReebCost f γ]

private theorem abs_reebRadius_sub_graphReebRadius_le_of_finiteApproxRel
    {X : Type u} [MetricSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    {M : Type v} [MetricSpace M] {f : C(X, M)} {L ε δ : ℝ} (hf : HasLEConnectivity f L ε)
    (hδ : 0 < δ) {V : Set X} (hV_fin : V.Finite)
    (hnet : ∀ x : X, ∃ v ∈ V, dist x v < δ ∧ dist (f x) (f v) ≤ δ)
    (hG : (proximityGraph V (3 * δ)).Connected)
    {x y : X} {v w : V} (hxv : (x, v) ∈ finiteApproxRel V f δ)
    (hyw : (y, w) ∈ finiteApproxRel V f δ) :
    |reebRadius f x y - graphReebRadius (proximityGraph V (3 * δ)) (fun u : V ↦ f u.1) v w| ≤
      (5 * L + 1) * δ + 3 * ε := by
  have hL := hf.1; have hε := hf.2.1; have hLδ : 0 ≤ L * δ := by positivity
  have h1 := graphReebRadius_le_reebRadius_add_of_finiteApproxRel hf hδ hnet hxv hyw
  have h2 := reebRadius_le_graphReebRadius_add_of_finiteApproxRel hf hδ hV_fin hG hxv hyw
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem isMetricCorrespondence_finiteApproxRel {X : Type u} [PseudoMetricSpace X]
    {M : Type v} [PseudoMetricSpace M] {V : Set X} {f : C(X, M)} {δ : ℝ} (hδ : 0 < δ)
    (hnet : ∀ x : X, ∃ v ∈ V, dist x v < δ ∧ dist (f x) (f v) ≤ δ) :
    GromovHausdorff.IsMetricCorrespondence (finiteApproxRel V f δ) := by
  refine GromovHausdorff.isMetricCorrespondence_iff.mpr ⟨fun x ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨v, hv, hxd, hfd⟩ := hnet x; exact ⟨⟨v, hv⟩, hxd.le, hfd⟩
  · exact ⟨v.1, by simp [finiteApproxRel, hδ.le]⟩

private theorem isMetricCorrespondence_finiteApproxReebCorrespondence
    {X : Type u} [PseudoMetricSpace X] {M : Type v} [MetricSpace M] {V : Set X}
    {f : C(X, M)} {δ : ℝ} (hδ : 0 < δ)
    (hnet : ∀ x : X, ∃ v ∈ V, dist x v < δ ∧ dist (f x) (f v) ≤ δ)
    (hG : (proximityGraph V (3 * δ)).Connected) :
    GromovHausdorff.IsMetricCorrespondence (finiteApproxReebCorrespondence f δ hG) := by
  rcases GromovHausdorff.isMetricCorrespondence_iff.mp
      (isMetricCorrespondence_finiteApproxRel hδ hnet) with ⟨hL, hR⟩
  refine GromovHausdorff.isMetricCorrespondence_iff.mpr ⟨fun q₁ ↦ ?_, fun q₂ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := reebQuotientMap_surjective f q₁; obtain ⟨v, hxv⟩ := hL x
    exact ⟨graphReebQuotientMap _ hG _ v, (x, v), hxv, rfl, rfl⟩
  · obtain ⟨v, rfl⟩ := surjective_graphReebQuotientMap _ hG _ q₂; obtain ⟨x, hxv⟩ := hR v
    exact ⟨reebQuotientMap f x, (x, v), hxv, rfl, rfl⟩

private theorem exists_isFieldCorrespondence_iff_map_eq {r s : ℝ}
    {F G : MetricField.{u, 0} ℝ} {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    {h₁ : X → ℝ} {h₂ : Y → ℝ} (hF : F = MetricField.ofMap h₁) (hG : G = MetricField.ofMap h₂) :
    (∃ R, IsFieldCorrespondence r s F.map G.map R) ↔
      ∃ R, IsFieldCorrespondence r s h₁ h₂ R := by subst hF hG; rfl

/-- Finite-approximation correspondence: for a finite $(\delta, \delta)$-net $V \subseteq X$
on an $(L, \varepsilon)$-connected compact metric field $(X, f)$,
`finiteApproxReebCorrespondence f δ hG` is a
$((5L + 1)\delta + 3\varepsilon, \delta, (5L + 1)\delta + 3\varepsilon)$-correspondence between
`(ReebSpace f, filtrationDecoration f)` and `graphFiltrationDecoration hG (fun v ↦ f v.1)` on
`GraphReebSpace (proximityGraph V (3 * δ)) hG (fun v ↦ f v.1)`. -/
theorem isTripleCorrespondence_finiteApproximation {X : Type u} [MetricSpace X] [CompactSpace X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] {M : Type v} [MetricSpace M]
    {f : C(X, M)} {L ε δ : ℝ} (hf : HasLEConnectivity f L ε) (hδ : 0 < δ)
    {V : Set X} (hV_fin : V.Finite)
    (hnet : ∀ x : X, ∃ v ∈ V, dist x v < δ ∧ dist (f x) (f v) ≤ δ)
    (hG : (proximityGraph V (3 * δ)).Connected) :
    IsTripleCorrespondence ((5 * L + 1) * δ + 3 * ε) δ ((5 * L + 1) * δ + 3 * ε)
      (filtrationDecoration f) (graphFiltrationDecoration hG fun v : V ↦ f v.1)
      (finiteApproxReebCorrespondence f δ hG) := by
  have hL := hf.1; have hε := hf.2.1; have hΔ : 0 ≤ (5 * L + 1) * δ + 3 * ε := by positivity
  refine ⟨hΔ, hδ.le, hΔ, isMetricCorrespondence_finiteApproxReebCorrespondence hδ hnet hG, ?_, ?_⟩
  · rintro ⟨_, _⟩ ⟨⟨x, v⟩, hxv, rfl, rfl⟩ ⟨_, _⟩ ⟨⟨y, w⟩, hyw, rfl, rfl⟩
    simp only [dist_reebQuotientMap, dist_graphReebQuotientMap]
    have hxy :=
      abs_reebRadius_sub_graphReebRadius_le_of_finiteApproxRel hf hδ hV_fin hnet hG hxv hyw
    have hyx :=
      abs_reebRadius_sub_graphReebRadius_le_of_finiteApproxRel hf hδ hV_fin hnet hG hyw hxv
    have hmax : |max (reebRadius f x y) (reebRadius f y x) -
        max (graphReebRadius (proximityGraph V (3 * δ)) (fun u : V ↦ f u.1) v w)
          (graphReebRadius (proximityGraph V (3 * δ)) (fun u : V ↦ f u.1) w v)| ≤
        (5 * L + 1) * δ + 3 * ε := by
      rcases abs_le.mp hxy with ⟨h1, h2⟩; rcases abs_le.mp hyx with ⟨h3, h4⟩
      rcases le_total (reebRadius f x y) (reebRadius f y x) with ha | ha <;>
        rcases le_total
          (graphReebRadius (proximityGraph V (3 * δ)) (fun u : V ↦ f u.1) v w)
          (graphReebRadius (proximityGraph V (3 * δ)) (fun u : V ↦ f u.1) w v) with hb | hb <;>
        simp only [max_eq_right, max_eq_left, ha, hb] <;>
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← mul_sub, abs_mul, abs_two]; linarith
  · rintro ⟨_, _⟩ ⟨⟨x, v⟩, hxv, rfl, rfl⟩
    refine (exists_isFieldCorrespondence_iff_map_eq
      (filtrationDecoration_reebQuotientMap f x)
      (graphFiltrationDecoration_quotientMap hG (fun u : V ↦ f u.1) v)).mpr
      ⟨finiteApproxRel V f δ, ?_⟩
    rw [isFieldCorrespondence_iff_dist]
    refine ⟨hδ.le, hΔ, isMetricCorrespondence_finiteApproxRel hδ hnet, ?_, ?_⟩
    · rintro ⟨x₁, v₁⟩ hx₁ ⟨x₂, v₂⟩ hx₂
      change |dist x₁ x₂ - dist v₁.1 v₂.1| ≤ 2 * δ
      have htri1 := dist_triangle4 x₁ v₁.1 v₂.1 x₂
      have htri2 := dist_triangle4 v₁.1 x₁ x₂ v₂.1
      rw [dist_comm v₂.1 x₂] at htri1; rw [dist_comm v₁.1 x₁] at htri2
      exact abs_le.mpr ⟨by linarith [hx₁.1, hx₂.1], by linarith [hx₁.1, hx₂.1]⟩
    · rintro ⟨y, w⟩ hyw; rw [Real.dist_eq]
      exact abs_reebRadius_sub_graphReebRadius_le_of_finiteApproxRel hf hδ hV_fin hnet hG hxv hyw

/-- Multiscale Gromov–Hausdorff finite-approximation bound
$\hat{d}_{\mathrm{GH}}((R_f, D_f), (R_g, D_g)) \le (5L + 1)\delta + 3\varepsilon$ for the
$3\delta$-proximity graph on a finite $(\delta, \delta)$-net $V \subseteq X$. -/
theorem hatGHDist_finiteApproximation_le {X : Type u} [MetricSpace X] [CompactSpace X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X] {M : Type v} [MetricSpace M]
    {f : C(X, M)} {L ε δ : ℝ} (hf : HasLEConnectivity f L ε) (hδ : 0 < δ)
    {V : Set X} (hV_fin : V.Finite)
    (hnet : ∀ x : X, ∃ v ∈ V, dist x v < δ ∧ dist (f x) (f v) ≤ δ)
    (hG : (proximityGraph V (3 * δ)).Connected) :
    hatGHDist (filtrationDecoration f) (graphFiltrationDecoration hG fun v : V ↦ f v.1) ≤
      (5 * L + 1) * δ + 3 * ε := by
  have hS := isTripleCorrespondence_finiteApproximation hf hδ hV_fin hnet hG
  have hL := hf.1; have hε := hf.2.1; have h5L : 0 ≤ 5 * L * δ + 3 * ε := by positivity
  exact hatGHDist_le_of_isTripleCorrespondence (hS.mono le_rfl (by linarith) le_rfl)

end Theorem25

/-! ### Corollary 26: Finite Approximation of Barcode-Decorated Reeb Spaces -/

section Corollary26

/-- Correspondence-level barcode approximation bound for a finite $(\delta, \delta)$-net
$V \subseteq X$ and $\lambda > 0$: `finiteApproxReebCorrespondence f δ hG` is a
$((5L + 1)\delta + 3\varepsilon, \max(2\delta, ((5L + 1)\delta + 3\varepsilon)/\lambda))$-
correspondence between `barcodeDecoration C coeff k f lam c` and
`graphBarcodeDecoration C coeff k hG (fun v ↦ f v.1) lam c`. -/
theorem isFieldCorrespondence_finiteBarcodeApproximation
    (C : Type v₁) [Category.{w₁} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
    [CategoryWithHomology C] (coeff : C) (k : ℕ)
    {X : Type u} [MetricSpace X] [CompactSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    {M : Type v} [MetricSpace M] {f : C(X, M)} {L ε δ : ℝ}
    (hf : HasLEConnectivity f L ε) (hδ : 0 < δ) {V : Set X} (hV_fin : V.Finite)
    (hnet : ∀ x : X, ∃ v ∈ V, dist x v < δ ∧ dist (f x) (f v) ≤ δ)
    (hG : (proximityGraph V (3 * δ)).Connected) {lam : ℝ≥0} (hlam : 0 < lam) (c : ℝ≥0) :
    IsFieldCorrespondence ((5 * L + 1) * δ + 3 * ε)
      (max (2 * δ) (((5 * L + 1) * δ + 3 * ε) / (lam : ℝ)))
      (barcodeDecoration C coeff k f lam c)
      (graphBarcodeDecoration C coeff k hG (fun v : V ↦ f v.1) lam c)
      (finiteApproxReebCorrespondence f δ hG) := by
  have hS := isTripleCorrespondence_finiteApproximation hf hδ hV_fin hnet hG
  set Δ : ℝ := (5 * L + 1) * δ + 3 * ε
  have hΔ : 0 ≤ Δ := hS.1
  refine ⟨hΔ, le_max_of_le_left (by positivity), hS.2.2.2.1, hS.2.2.2.2.1, ?_⟩
  rintro ⟨_, _⟩ ⟨p, hp, rfl, rfl⟩
  obtain ⟨R, hR⟩ := (exists_isFieldCorrespondence_iff_map_eq
    (filtrationDecoration_reebQuotientMap f p.1)
    (graphFiltrationDecoration_quotientMap hG (fun u : V ↦ f u.1) p.2)).mp
    (hS.2.2.2.2.2 (reebQuotientMap f p.1,
      graphReebQuotientMap (proximityGraph V (3 * δ)) hG (fun u : V ↦ f u.1) p.2)
      ⟨p, hp, rfl, rfl⟩)
  rw [isFieldCorrespondence_iff_dist] at hR
  simp only [Real.dist_eq, barcodeDecoration_reebQuotientMap,
    graphBarcodeDecoration_quotientMap] at hR ⊢
  exact edist_oneParamVRSublevelPH_le_of_correspondence C coeff k
    (r := ⟨δ, hδ.le⟩) (s := ⟨Δ, hΔ⟩) hR.2.2.1 hR.2.2.2.1 hR.2.2.2.2 hlam c

/-- Field Gromov–Hausdorff stability for barcode-decorated finite proximity approximations: for a
finite $(\delta, \delta)$-net $V \subseteq X$ on an $(L, \varepsilon)$-connected compact metric
field $(X, f)$ and $\lambda > 0$,
$d_{\mathrm{GH}}((R_f, B_{f,k}^{\lambda,c}), (R_g, B_{g,k}^{\lambda,c})) \le
\max(1, 1/\lambda)((5L + 2)\delta + 3\varepsilon)$. -/
theorem fieldGHDist_finiteBarcodeApproximation_le
    (C : Type v₁) [Category.{w₁} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
    [CategoryWithHomology C] (coeff : C) (k : ℕ)
    {X : Type u} [MetricSpace X] [CompactSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    {M : Type v} [MetricSpace M] {f : C(X, M)} {L ε δ : ℝ}
    (hf : HasLEConnectivity f L ε) (hδ : 0 < δ) {V : Set X} (hV_fin : V.Finite)
    (hnet : ∀ x : X, ∃ v ∈ V, dist x v < δ ∧ dist (f x) (f v) ≤ δ)
    (hG : (proximityGraph V (3 * δ)).Connected) {lam : ℝ≥0} (hlam : 0 < lam) (c : ℝ≥0) :
    fieldGHDist (barcodeDecoration C coeff k f lam c)
        (graphBarcodeDecoration C coeff k hG (fun v : V ↦ f v.1) lam c) ≤
      max 1 (1 / (lam : ℝ)) * ((5 * L + 2) * δ + 3 * ε) := by
  have hL := hf.1; have hε := hf.2.1; have hlamR : (0 : ℝ) < (lam : ℝ) := NNReal.coe_pos.mpr hlam
  have hfc :=
    isFieldCorrespondence_finiteBarcodeApproximation C coeff k hf hδ hV_fin hnet hG hlam c
  let Δ : ℝ := (5 * L + 1) * δ + 3 * ε
  let Mbound : ℝ := (5 * L + 2) * δ + 3 * ε
  have hM_nn : 0 ≤ Mbound := by positivity
  have hΔ_le : Δ ≤ Mbound := by dsimp [Δ, Mbound]; linarith
  have h5L : 0 ≤ 5 * L * δ + 3 * ε := by positivity
  have h2δ_le : 2 * δ ≤ Mbound := by dsimp [Mbound]; linarith
  refine (fieldGHDist_le_max_of_isFieldCorrespondence hfc).trans (max_le
    (hΔ_le.trans (le_mul_of_one_le_left hM_nn (le_max_left _ _)))
    (max_le (h2δ_le.trans (le_mul_of_one_le_left hM_nn (le_max_left _ _))) ?_))
  rw [div_eq_mul_one_div, mul_comm]
  exact (mul_le_mul_of_nonneg_left hΔ_le (by positivity)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hM_nn)

end Corollary26

end Papers.arxiv_2312_01982
