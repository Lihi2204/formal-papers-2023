module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krish Matta, Xiaoyuan Liu, Ilya Safro,
   "Decomposition Based Refinement for the Network Interdiction Problem", arXiv:2307.07577,
   https://arxiv.org/abs/2307.07577. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.BellmanFord.Basic
public import Papers.arxiv_2307_07577.Defs
public import TauCeti.Combinatorics.Network.Flow

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Network.Augmentation
import TauCeti.Combinatorics.Network.Decomposition

/-!
# SPNI Biobjective IP, Dual LP Formulation, and Bellman–Ford Bridge

This module formalizes Section 3 (`main.tex:90-110`) of Matta, Liu, and Safro (`arXiv:2307.07577`):
the biobjective integer programming formulation of SPNI via unit `s`–`t` flows, its equivalence to
shortest-path interdiction, strong duality with the single-objective Israeli–Wood dual formulation
(Eq. `(1)`, `eq:dual`), box and slack bounds (`main.tex:110, 116-117`), a counterexample documenting
the `π_t` typographical slip in `main.tex:105`, and a verified bridge to
`Cslib.Algorithms.Lean.BellmanFord.bellmanFord`.

## Main definitions

* `Papers.arxiv_2307_07577.UnitSTFlow`: binary unit `s`–`t` flow (`y ∈ {0, 1}^{|A|}` satisfying
  flow conservation, `main.tex:95-97`), built on `TauCeti.Flow`.
* `Papers.arxiv_2307_07577.flowCost`: linear objective `∑_{k ∈ A} y_k w_k` (`main.tex:94`).
* `Papers.arxiv_2307_07577.IsDualFeasible` / `IsBoundedDualFeasible`: single-objective dual
  constraints `π_j - π_i - d_k x_k ≤ c_k`, `π_s = 0`, and box bounds
  `π_i ∈ [0, |N| max_{k'}(c_{k'} + d_{k'})]` (`main.tex:102-116`).
* `Papers.arxiv_2307_07577.IsLiteralEqDualFeasible`: literal `main.tex:105` constraint with `π_t`
  in place of `π_i`.

## Main results

* `Papers.arxiv_2307_07577.biobjective_inner_min_eq_calcLength`: for fixed interdiction `A'`, the
  inner minimization over binary unit `s`–`t` flows equals `CALC-LENGTH(P, A')` (proved via
  `TauCeti.Flow.exists_paths_card_eq_val`).
* `Papers.arxiv_2307_07577.dual_sink_le_calcLength` and
  `Papers.arxiv_2307_07577.exists_boundedDual_eq_calcLength`: weak and strong duality for the
  single-objective SPNI dual, with explicit box and slack bounds (`main.tex:116-117`).
* `Papers.arxiv_2307_07577.spniOptimum_eq_dual`: the SPNI optimum equals the maximum of `π_t`
  over all feasible `(A', π)`.
* `Papers.arxiv_2307_07577.literal_eq_dual_unbounded_counterexample`: literal `eq:dual` at
  `main.tex:105` (`π_j - π_t - d_k x_k ≤ c_k`) is unbounded above on a 3-node path `s → u → t`.
* `Papers.arxiv_2307_07577.bellmanFord_eq_some_shortestDist`: `Cslib.Algorithms.Lean.BellmanFord`
  returns `some d` agreeing identically with `shortestDist` (and hence `calcLength`).
-/

public section

namespace Papers.arxiv_2307_07577

open TauCeti

universe u v w

/-! ### Biobjective IP Formulation via Binary Unit `s`–`t` Flows (`main.tex:92-100`) -/

section BiobjectiveIP

variable {V : Type u} {Q : V → V → Type v} [Fintype V] [∀ u v, Fintype (Q u v)]

/-- The constant unit capacity assignment `1` on every arc of `Q`. -/
def unitCap (Q : V → V → Type v) : Assignment Q ℤ :=
  fun _ _ _ ↦ 1

/-- A feasible binary unit `s`–`t` flow (`main.tex:95-97`): `y_k ∈ {0, 1}`, flow conservation at
every `i ∉ {s, t}`, net outflow `1` at `s`, and net inflow `1` at `t`. Built directly on
`TauCeti.Flow`. -/
@[ext]
structure UnitSTFlow (Q : V → V → Type v) [∀ u v, Fintype (Q u v)] (s t : V) extends
    Flow (unitCap Q) s t where
  /-- The flow sends exactly one unit from `s` to `t` (`excessAt y t = 1`, `excessAt y s = -1`). -/
  val_eq_one : toFlow.val = 1

/-- Every arc value of a `UnitSTFlow` is binary (`0` or `1`). -/
theorem UnitSTFlow.toFun_eq_zero_or_one {s t : V} (f : UnitSTFlow Q s t)
    {x y : V} (e : Q x y) :
    f.toFun e = 0 ∨ f.toFun e = 1 := by
  have hlo : 0 ≤ f.toFun e := f.nonneg e
  have hhi : f.toFun e ≤ 1 := f.le_upper e
  omega

/-- Net flow conservation at the source `s`: outgoing minus incoming equals `1` (`main.tex:95`). -/
theorem UnitSTFlow.excessAt_source_eq_neg_one {s t : V} (f : UnitSTFlow Q s t) :
    excessAt f.toFun s = -1 := by
  rw [f.toBoundedFlow.excessAt_source, f.val_eq_one]

/-- Net flow conservation at the sink `t`: incoming minus outgoing equals `1` (`main.tex:96`). -/
theorem UnitSTFlow.excessAt_sink_eq_one {s t : V} (f : UnitSTFlow Q s t) :
    excessAt f.toFun t = 1 := by
  rw [← BoundedFlow.val_def, f.val_eq_one]

/-- Linear flow cost `∑_{k ∈ A} y_k w_k` (`main.tex:94`). -/
def flowCost {K : Type w} [CommRing K] (w : Assignment Q K) {s t : V}
    (f : UnitSTFlow Q s t) : K :=
  ∑ a : Arc Q, (f.toFun a.2.2 : K) * w a.2.2

/-- Construct a binary unit `s`–`t` flow from any simple `s`–`t` path (`s ≠ t`). -/
noncomputable def pathToUnitFlow [DecidableEq V] {s t : V} (hst : s ≠ t)
    {p : ArrowWalk Q s t} (hp : p.IsPath) : UnitSTFlow Q s t where
  toFun := walkAssignment p (1 : ℤ)
  mem_Icc := walkAssignment_mem_Icc hp.nodup_arrows zero_le_one
    (fun _ _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)
  conserve v hvs hvt := by
    simp [excessAt_walkAssignment, hvt, hvs]
  excessAt_sink_nonneg := by
    simp [excessAt_walkAssignment, hst.symm]
  val_eq_one := by
    simp [BoundedFlow.val_def, excessAt_walkAssignment, hst.symm]

/-- The flow cost of `pathToUnitFlow` equals the walk length of the path. -/
theorem flowCost_pathToUnitFlow [DecidableEq V] {K : Type w} [CommRing K]
    (w : Assignment Q K) {s t : V} (hst : s ≠ t) {p : ArrowWalk Q s t} (hp : p.IsPath) :
    flowCost w (pathToUnitFlow hst hp) = walkLength w p := by
  classical
  unfold flowCost pathToUnitFlow
  dsimp only
  rw [walkLength_eq_sum_arrows, ← List.sum_toFinset _ hp.nodup_arrows]
  rw [← Finset.sum_subset (Finset.subset_univ p.arrows.toFinset)]
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [walkAssignment_eq_of_mem hp.nodup_arrows (1 : ℤ) (List.mem_toFinset.1 ha)]
    simp
  · intro a _ ha
    rw [walkAssignment_eq_zero_of_notMem p (1 : ℤ) (mt List.mem_toFinset.2 ha)]
    simp

/-- Every binary unit `s`–`t` flow has cost at least the length of some simple `s`–`t` path
(proved via `TauCeti.Flow.exists_paths_card_eq_val`). -/
theorem exists_isPath_walkLength_le_flowCost {K : Type w}
    [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {w : Assignment Q K} (hw : 0 ≤ w) {s t : V} (f : UnitSTFlow Q s t) :
    ∃ p : ArrowWalk Q s t, p.IsPath ∧ walkLength w p ≤ flowCost w f := by
  classical
  obtain ⟨k, P, hk, hpath, hmem, _⟩ :=
    Flow.exists_paths_card_eq_val f.toFlow (fun _ _ e ↦ f.le_upper e)
  have hk1 : k = 1 := by
    rw [f.val_eq_one] at hk
    omega
  subst hk1
  let p : ArrowWalk Q s t := P ⟨0, Nat.zero_lt_one⟩
  have hp : p.IsPath := hpath ⟨0, Nat.zero_lt_one⟩
  refine ⟨p, hp, ?_⟩
  rw [walkLength_eq_sum_arrows, ← List.sum_toFinset _ hp.nodup_arrows]
  unfold flowCost
  have hterm : ∀ a ∈ p.arrows.toFinset, w a.2.2 = (f.toFun a.2.2 : K) * w a.2.2 := by
    intro a ha
    rw [hmem ⟨0, Nat.zero_lt_one⟩ a (List.mem_toFinset.1 ha)]
    simp
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ ↦ ?_
  have hf0 : (0 : K) ≤ (f.toFun a.2.2 : K) := by
    exact_mod_cast f.nonneg a.2.2
  exact mul_nonneg hf0 (hw _ _ a.2.2)

/-- **Biobjective IP Inner Equivalence (`main.tex:92-100`)**: for any SPNI instance with `s ≠ t`
and any fixed interdiction set `A'` whose shortest-path length `CALC-LENGTH(P, A')` is finite
(`val`), `val` is the exact minimum of `∑_{k ∈ A} (c_k + x_k d_k) y_k` over all binary unit
`s`–`t` flows `y`. -/
theorem biobjective_inner_min_eq_calcLength [DecidableEq V] [DecidableEq (Arc Q)]
    {K : Type w} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : SPNIInstance Q K) (A' : InterdictionSet Q) (hst : P.source ≠ P.sink)
    {val : K} (hval : calcLength P A' = (val : WithTop K)) :
    IsLeast (Set.range (flowCost (effectiveWeight P A') :
      UnitSTFlow Q P.source P.sink → K)) val := by
  have hw := effectiveWeight_nonneg P A'
  constructor
  · obtain ⟨p, hp, hlen⟩ := exists_isPath_walkLength_eq_of_calcLength_eq P A' hval
    exact ⟨pathToUnitFlow hst hp, by rw [flowCost_pathToUnitFlow, hlen]⟩
  · rintro _ ⟨f, rfl⟩
    obtain ⟨p, _, hle⟩ := exists_isPath_walkLength_le_flowCost hw f
    have hdist : (val : WithTop K) ≤ ((walkLength (effectiveWeight P A') p : K) : WithTop K) := by
      rw [← hval]
      exact calcLength_le_walkLength P A' p
    exact (WithTop.coe_le_coe.1 hdist).trans hle

end BiobjectiveIP

/-! ### Single-Objective Dual LP Formulation (`eq:dual`, `main.tex:102-117`) -/

section DualLP

variable {V : Type u} {Q : V → V → Type v} {K : Type w}

/-- Feasibility of a node potential vector `π : V → K` for the single-objective SPNI dual
(`eq:dual`, `main.tex:102-108`, with the corrected constraint `π_j - π_i - d_k x_k ≤ c_k` used in
`main.tex:114`). -/
def IsDualFeasible [AddCommGroup K] [LE K] [DecidableEq (Arc Q)]
    (P : SPNIInstance Q K) (A' : InterdictionSet Q) (π : V → K) : Prop :=
  π P.source = 0 ∧ ∀ (i j : V) (e : Q i j), π j - π i ≤ effectiveWeight P A' e

/-- Characterization of `IsDualFeasible`. -/
theorem isDualFeasible_iff [AddCommGroup K] [LE K] [DecidableEq (Arc Q)]
    {P : SPNIInstance Q K} {A' : InterdictionSet Q} {π : V → K} :
    IsDualFeasible P A' π ↔
      π P.source = 0 ∧ ∀ (i j : V) (e : Q i j), π j - π i ≤ effectiveWeight P A' e :=
  Iff.rfl

/-- A dual-feasible potential vanishes at the source. -/
theorem IsDualFeasible.source_eq [AddCommGroup K] [LE K] [DecidableEq (Arc Q)]
    {P : SPNIInstance Q K} {A' : InterdictionSet Q} {π : V → K} (h : IsDualFeasible P A' π) :
    π P.source = 0 :=
  h.1

/-- A dual-feasible potential satisfies the difference constraint on every arc. -/
theorem IsDualFeasible.arc_le [AddCommGroup K] [LE K] [DecidableEq (Arc Q)]
    {P : SPNIInstance Q K} {A' : InterdictionSet Q} {π : V → K} (h : IsDualFeasible P A' π)
    {i j : V} (e : Q i j) :
    π j - π i ≤ effectiveWeight P A' e :=
  h.2 i j e

/-- Box-bounded dual feasibility (`main.tex:110, 116`): `IsDualFeasible` together with
`π_i ∈ [0, |N| max_{k' ∈ A} (c_{k'} + d_{k'})]` for every `i ∈ N`. -/
def IsBoundedDualFeasible [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq (Arc Q)]
    [AddCommGroup K] [LinearOrder K]
    (P : SPNIInstance Q K) (A' : InterdictionSet Q) (π : V → K) : Prop :=
  IsDualFeasible P A' π ∧ ∀ i : V, 0 ≤ π i ∧ π i ≤ maxPotentialBound P

/-- Characterization of `IsBoundedDualFeasible`. -/
theorem isBoundedDualFeasible_iff [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq (Arc Q)]
    [AddCommGroup K] [LinearOrder K]
    {P : SPNIInstance Q K} {A' : InterdictionSet Q} {π : V → K} :
    IsBoundedDualFeasible P A' π ↔
      IsDualFeasible P A' π ∧ ∀ i : V, 0 ≤ π i ∧ π i ≤ maxPotentialBound P :=
  Iff.rfl

/-- Underlying dual feasibility of a box-bounded dual-feasible potential. -/
theorem IsBoundedDualFeasible.toDualFeasible [Fintype V] [∀ u v, Fintype (Q u v)]
    [DecidableEq (Arc Q)] [AddCommGroup K] [LinearOrder K]
    {P : SPNIInstance Q K} {A' : InterdictionSet Q} {π : V → K}
    (h : IsBoundedDualFeasible P A' π) :
    IsDualFeasible P A' π :=
  h.1

/-- Box bounds satisfied by a box-bounded dual-feasible potential. -/
theorem IsBoundedDualFeasible.mem_bounds [Fintype V] [∀ u v, Fintype (Q u v)]
    [DecidableEq (Arc Q)] [AddCommGroup K] [LinearOrder K]
    {P : SPNIInstance Q K} {A' : InterdictionSet Q} {π : V → K}
    (h : IsBoundedDualFeasible P A' π) (i : V) :
    0 ≤ π i ∧ π i ≤ maxPotentialBound P :=
  h.2 i

/-- **Weak Duality**: for any dual-feasible potential `π` and any directed walk `p` from `s` to
`v`, `π v ≤ walkLength (effectiveWeight P A') p`. -/
theorem dual_le_walkLength [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K]
    [DecidableEq (Arc Q)] {P : SPNIInstance Q K} {A' : InterdictionSet Q} {π : V → K}
    (hπ : IsDualFeasible P A' π) {v : V} (p : ArrowWalk Q P.source v) :
    π v ≤ walkLength (effectiveWeight P A') p := by
  induction p with
  | nil =>
    rw [walkLength_nil, hπ.1]
  | @cons u v p e ih =>
    rw [walkLength_cons]
    have harc : π v - π u ≤ effectiveWeight P A' e := hπ.2 u v e
    have hstep : π v ≤ π u + effectiveWeight P A' e := sub_le_iff_le_add'.1 harc
    exact hstep.trans (add_le_add ih le_rfl)

/-- **Weak Duality at Sink**: for any dual-feasible potential `π`, `(π t : WithTop K) ≤
CALC-LENGTH(P, A')`. -/
theorem dual_sink_le_calcLength [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {P : SPNIInstance Q K} {A' : InterdictionSet Q} {π : V → K}
    (hπ : IsDualFeasible P A' π) :
    (π P.sink : WithTop K) ≤ calcLength P A' := by
  cases hd : calcLength P A' with
  | top => exact le_top
  | coe val =>
    obtain ⟨p, _, hlen⟩ := exists_isPath_walkLength_eq_of_calcLength_eq P A' hd
    exact WithTop.coe_le_coe.2 (hlen ▸ dual_le_walkLength hπ p)

/-- Clamped shortest-path potential `π_i = min(dist(s, i), val)` (`val` on unreachable nodes).
This construction yields an optimal dual-feasible potential simultaneously satisfying both the
node potential box bounds (`main.tex:116`) and the slack bounds (`main.tex:117`). -/
def clampedPotential [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V] [DecidableEq (Arc Q)]
    [AddCommMonoid K] [LinearOrder K]
    (P : SPNIInstance Q K) (A' : InterdictionSet Q) (val : K) (i : V) : K :=
  match shortestDist (effectiveWeight P A') P.source i with
  | ⊤ => val
  | (d : K) => min d val

/-- **Strong Duality with Box and Slack Bounds (`eq:dual`, `main.tex:102-117`)**: whenever
`CALC-LENGTH(P, A') = val`, the clamped shortest-path potential `π = clampedPotential P A' val`
is dual-feasible, attains `π_t = val`, satisfies `0 ≤ π_i ≤ (|N| - 1) max(c + d) ≤ |N| max(c + d)`,
and its arc slacks `m_k = c_k + d_k x_k - (π_j - π_i)` satisfy
`0 ≤ m_k ≤ |N| max_{k'}(c_{k'} + d_{k'}) + d_k` (`main.tex:117`). -/
theorem exists_boundedDual_eq_calcLength [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (P : SPNIInstance Q K) (A' : InterdictionSet Q) {val : K}
    (hval : calcLength P A' = (val : WithTop K)) :
    ∃ π : V → K,
      IsBoundedDualFeasible P A' π ∧
      π P.sink = val ∧
      ∀ (i j : V) (e : Q i j),
        0 ≤ effectiveWeight P A' e - (π j - π i) ∧
        effectiveWeight P A' e - (π j - π i) ≤ maxPotentialBound P + P.interdictLength e := by
  have hw := effectiveWeight_nonneg P A'
  have hsd : shortestDist (effectiveWeight P A') P.source P.sink = (val : WithTop K) := by
    rw [← calcLength_eq_shortestDist]
    exact hval
  have hval0 : 0 ≤ val := by
    have h0 := calcLength_nonneg P A'
    rw [hval] at h0
    exact WithTop.coe_le_coe.1 h0
  have hval_pred : val ≤ (Fintype.card V - 1) • maxArcBound P :=
    shortestDist_le_pred_maxPotentialBound P A' hsd
  have hval_bound : val ≤ maxPotentialBound P :=
    shortestDist_le_maxPotentialBound P A' hsd
  have hdual : ∀ (i j : V) (e : Q i j),
      clampedPotential P A' val j - clampedPotential P A' val i ≤ effectiveWeight P A' e := by
    intro i j e
    have htri := shortestDist_triangle hw P.source e
    unfold clampedPotential
    cases hdi : shortestDist (effectiveWeight P A') P.source i with
    | top =>
      have hle : (match shortestDist (effectiveWeight P A') P.source j with
          | ⊤ => val | (d : K) => min d val) ≤ val := by
        cases shortestDist (effectiveWeight P A') P.source j with
        | top => exact le_rfl
        | coe dj => exact min_le_right dj val
      exact (sub_nonpos.2 hle).trans (hw i j e)
    | coe di =>
      rw [hdi] at htri
      cases hdj : shortestDist (effectiveWeight P A') P.source j with
      | top =>
        rw [hdj, ← WithTop.coe_add] at htri
        exact absurd (top_unique htri) WithTop.coe_ne_top
      | coe dj =>
        rw [hdj, ← WithTop.coe_add, WithTop.coe_le_coe] at htri
        have hstep : min dj val ≤ min di val + effectiveWeight P A' e := by
          rcases min_choice di val with hmin | hmin
          · rw [hmin]
            exact (min_le_left dj val).trans htri
          · rw [hmin]
            exact (min_le_right dj val).trans (le_add_of_nonneg_right (hw i j e))
        exact sub_le_iff_le_add'.2 hstep
  refine ⟨clampedPotential P A' val, ?_, ?_, ?_⟩
  · have hsource : clampedPotential P A' val P.source = 0 := by
      unfold clampedPotential
      rw [shortestDist_self hw P.source]
      exact min_eq_left hval0
    have hbox : ∀ i : V,
        0 ≤ clampedPotential P A' val i ∧ clampedPotential P A' val i ≤ maxPotentialBound P := by
      intro i
      unfold clampedPotential
      cases hdi : shortestDist (effectiveWeight P A') P.source i with
      | top => exact ⟨hval0, hval_bound⟩
      | coe di =>
        have hdi0 : 0 ≤ di := by
          have h0 := shortestDist_nonneg hw P.source i
          rw [hdi] at h0
          exact WithTop.coe_le_coe.1 h0
        exact ⟨le_min hdi0 hval0, (min_le_right di val).trans hval_bound⟩
    exact ⟨⟨hsource, hdual⟩, hbox⟩
  · unfold clampedPotential
    rw [hsd]
    exact min_self val
  · intro i j e
    have hi_le : clampedPotential P A' val i ≤ (Fintype.card V - 1) • maxArcBound P := by
      unfold clampedPotential
      cases shortestDist (effectiveWeight P A') P.source i with
      | top => exact hval_pred
      | coe di => exact (min_le_right di val).trans hval_pred
    have hj_nonneg : 0 ≤ clampedPotential P A' val j := by
      unfold clampedPotential
      cases hdj : shortestDist (effectiveWeight P A') P.source j with
      | top => exact hval0
      | coe dj =>
        have hdj0 : 0 ≤ dj := by
          have h0 := shortestDist_nonneg hw P.source j
          rw [hdj] at h0
          exact WithTop.coe_le_coe.1 h0
        exact le_min hdj0 hval0
    have hsum_bound :
        maxArcBound P + (Fintype.card V - 1) • maxArcBound P = maxPotentialBound P :=
      maxArcBound_add_pred_eq_maxPotentialBound P
    refine ⟨sub_nonneg.2 (hdual i j e), ?_⟩
    have hrew : effectiveWeight P A' e -
        (clampedPotential P A' val j - clampedPotential P A' val i) =
        effectiveWeight P A' e + clampedPotential P A' val i - clampedPotential P A' val j := by
      abel
    rw [hrew]
    have h1 : effectiveWeight P A' e + clampedPotential P A' val i ≤ maxPotentialBound P := by
      calc
        effectiveWeight P A' e + clampedPotential P A' val i
            ≤ maxArcBound P + (Fintype.card V - 1) • maxArcBound P :=
          add_le_add ((effectiveWeight_le_add P A' e).trans (add_le_maxArcBound P e)) hi_le
        _ = maxPotentialBound P := hsum_bound
    have h2 : effectiveWeight P A' e + clampedPotential P A' val i - clampedPotential P A' val j ≤
        maxPotentialBound P :=
      (sub_le_self _ hj_nonneg).trans h1
    exact h2.trans (le_add_of_nonneg_right (P.interdictLength_nonneg i j e))

/-- **Single-Objective Dual SPNI Equivalence (`eq:dual`, `main.tex:102-109`)**: whenever
`spniOptimum P = opt`, `opt` is the greatest value of `π_t` over all budget-feasible
interdictions `A'` and dual-feasible (or box-bounded dual-feasible) potentials `π`. -/
theorem spniOptimum_eq_dual [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (P : SPNIInstance Q K) {opt : K} (hopt : spniOptimum P = (opt : WithTop K)) :
    IsGreatest {val : K | ∃ (A' : InterdictionSet Q) (π : V → K),
      IsFeasibleInterdiction P A' ∧ IsBoundedDualFeasible P A' π ∧ π P.sink = val} opt ∧
    IsGreatest {val : K | ∃ (A' : InterdictionSet Q) (π : V → K),
      IsFeasibleInterdiction P A' ∧ IsDualFeasible P A' π ∧ π P.sink = val} opt := by
  obtain ⟨Aopt, hAopt, hlen⟩ := exists_feasible_calcLength_eq_spniOptimum P
  rw [hopt] at hlen
  obtain ⟨πopt, hπopt, hsink, _⟩ := exists_boundedDual_eq_calcLength P Aopt hlen
  have hupper : ∀ (A' : InterdictionSet Q) (π : V → K),
      IsFeasibleInterdiction P A' → IsDualFeasible P A' π → π P.sink ≤ opt := by
    intro A' π hA' hπ
    have h1 : (π P.sink : WithTop K) ≤ calcLength P A' := dual_sink_le_calcLength hπ
    have h2 : calcLength P A' ≤ (opt : WithTop K) := hopt ▸ calcLength_le_spniOptimum hA'
    exact WithTop.coe_le_coe.1 (h1.trans h2)
  refine ⟨⟨⟨Aopt, πopt, hAopt, hπopt, hsink⟩, ?_⟩, ⟨⟨Aopt, πopt, hAopt, hπopt.1, hsink⟩, ?_⟩⟩
  · rintro _ ⟨A', π, hA', hπ, rfl⟩
    exact hupper A' π hA' hπ.1
  · rintro _ ⟨A', π, hA', hπ, rfl⟩
    exact hupper A' π hA' hπ

end DualLP

/-! ### Formalization Note Counterexample: Literal `eq:dual` (`main.tex:105`) -/

section LiteralEqDualCounterexample

/-- Literal constraint written in `eq:dual` at `main.tex:105` (`π_j - π_t - d_k x_k ≤ c_k`),
where `π_t` appears in place of `π_i`. -/
def IsLiteralEqDualFeasible {V : Type u} {Q : V → V → Type v} {K : Type w}
    [AddCommGroup K] [LE K] [DecidableEq (Arc Q)]
    (P : SPNIInstance Q K) (A' : InterdictionSet Q) (π : V → K) : Prop :=
  π P.source = 0 ∧ ∀ (i j : V) (e : Q i j), π j - π P.sink ≤ effectiveWeight P A' e

/-- A 3-node directed path `0 → 1 → 2` used to test the literal `eq:dual` constraint. -/
inductive Path3Arc : Fin 3 → Fin 3 → Type
  | e01 : Path3Arc 0 1
  | e12 : Path3Arc 1 2
deriving DecidableEq

/-- `Fintype` instance on `Path3Arc` arrows. -/
instance instFintypePath3Arc : ∀ u v : Fin 3, Fintype (Path3Arc u v)
  | 0, 1 => ⟨{Path3Arc.e01}, fun | .e01 => Finset.mem_singleton_self _⟩
  | 1, 2 => ⟨{Path3Arc.e12}, fun | .e12 => Finset.mem_singleton_self _⟩
  | 0, 0 | 0, 2 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => ⟨∅, fun e ↦ nomatch e⟩

/-- The 3-node unit-weight SPNI instance `0 → 1 → 2` (`c = 1`, `d = 0`, `s = 0`, `t = 2`,
`budget = 0`). -/
def path3Instance : SPNIInstance Path3Arc ℤ where
  arcLength := fun _ _ _ ↦ 1
  interdictLength := fun _ _ _ ↦ 0
  arcLength_nonneg := fun _ _ _ ↦ by norm_num
  interdictLength_nonneg := fun _ _ _ ↦ le_rfl
  source := 0
  sink := 2
  budget := 0

/-- **Counterexample to Literal `eq:dual` (`main.tex:105`)**: on the 3-node unit-weight path
`0 → 1 → 2` (whose true SPNI shortest-path optimum is `2`), the literal constraint
`π_j - π_t - d_k x_k ≤ c_k` admits feasible potentials with arbitrarily large `π_t = M` for every
`M : ℤ`, making the literal `eq:dual` objective unbounded above. -/
theorem literal_eq_dual_unbounded_counterexample :
    spniOptimum path3Instance = (2 : WithTop ℤ) ∧
    ∀ M : ℤ, ∃ π : Fin 3 → ℤ,
      IsLiteralEqDualFeasible path3Instance ∅ π ∧ π path3Instance.sink = M := by
  constructor
  · have hcalc : calcLength path3Instance ∅ = (2 : WithTop ℤ) := by
      let w : ArrowWalk Path3Arc path3Instance.source path3Instance.sink :=
        ((ArrowWalk.nil (0 : Fin 3)).cons Path3Arc.e01).cons Path3Arc.e12
      apply le_antisymm
      · have hle := calcLength_le_walkLength path3Instance ∅ w
        simpa [w, path3Instance] using hle
      · have hπ : IsDualFeasible path3Instance ∅ (fun i : Fin 3 ↦ (i : ℤ)) := by
          refine ⟨rfl, fun i j e ↦ ?_⟩
          rw [effectiveWeight_empty]
          cases e <;> simp [path3Instance]
        exact dual_sink_le_calcLength hπ
    apply le_antisymm
    · rw [spniOptimum_le_iff]
      intro A' hA'
      have hA0 : A' = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 (isFeasibleInterdiction_iff.1 hA'))
      rw [hA0, hcalc]
    · rw [← hcalc]
      exact calcLength_le_spniOptimum (isFeasibleInterdiction_empty path3Instance)
  · intro M
    let π : Fin 3 → ℤ := fun i ↦ if i = 0 then 0 else M
    refine ⟨π, ⟨rfl, fun i j e ↦ ?_⟩, rfl⟩
    rw [effectiveWeight_empty]
    cases e <;> simp [π, path3Instance]

end LiteralEqDualCounterexample

/-! ### Verified Bridge to `Cslib.Algorithms.Lean.BellmanFord` -/

section BellmanFordBridge

variable {V : Type u} {Q : V → V → Type v} {K : Type w}

/-- Predicate stating that an adjacency list `adj : V → List (V × K)` represents the directed
weighted graph `(Q, w)`: `(v, k) ∈ adj u` holds iff some arrow `e : Q u v` has weight `w e = k`. -/
def RepresentsWeightedGraph (w : Assignment Q K) (adj : V → List (V × K)) : Prop :=
  ∀ u v : V, ∀ k : K, (v, k) ∈ adj u ↔ ∃ e : Q u v, w e = k

/-- Characterization of `RepresentsWeightedGraph`. -/
theorem representsWeightedGraph_iff {w : Assignment Q K} {adj : V → List (V × K)} :
    RepresentsWeightedGraph w adj ↔
      ∀ u v : V, ∀ k : K, (v, k) ∈ adj u ↔ ∃ e : Q u v, w e = k :=
  Iff.rfl

/-- Every walk in `Q` maps to a Bellman–Ford walk of identical weight under a matching adjacency
list. -/
private theorem exists_bfWalk_of_arrowWalk [AddMonoid K] {w : Assignment Q K}
    {adj : V → List (V × K)} (hadj : RepresentsWeightedGraph w adj)
    {s v : V} (p : ArrowWalk Q s v) :
    ∃ q : Cslib.Algorithms.Lean.BellmanFord.Walk adj s v,
      Cslib.Algorithms.Lean.BellmanFord.walkWeight q = walkLength w p := by
  induction p with
  | nil =>
    exact ⟨Quiver.Path.nil, by simp⟩
  | @cons u v p e ih =>
    obtain ⟨q, hq⟩ := ih
    have hmem : (v, w e) ∈ adj u := (hadj u v (w e)).2 ⟨e, rfl⟩
    exact ⟨q.snoc hmem, by simp [hq]⟩

/-- Every Bellman–Ford walk maps back to an `ArrowWalk` in `Q` of identical weight under a
matching adjacency list. -/
private theorem exists_arrowWalk_of_bfWalk [AddMonoid K] {w : Assignment Q K}
    {adj : V → List (V × K)} (hadj : RepresentsWeightedGraph w adj)
    {s v : V} (q : Cslib.Algorithms.Lean.BellmanFord.Walk adj s v) :
    ∃ p : ArrowWalk Q s v, walkLength w p = Cslib.Algorithms.Lean.BellmanFord.walkWeight q := by
  induction q using Cslib.Algorithms.Lean.BellmanFord.Walk.induction with
  | nil =>
    exact ⟨ArrowWalk.nil s, by simp⟩
  | @snoc u v k q hmem ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨e, he⟩ := (hadj u v k).1 hmem
    exact ⟨p.cons e, by simp [hp, he]⟩

/-- A weighted network with nonnegative arc weights has no reachable negative-weight cycle. -/
theorem not_negCycleReachable_of_nonneg [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K]
    {w : Assignment Q K} (hw : 0 ≤ w) {adj : V → List (V × K)}
    (hadj : RepresentsWeightedGraph w adj) (s : V) :
    ¬ Cslib.Algorithms.Lean.BellmanFord.NegCycleReachable adj s := by
  rintro ⟨v, _, c, hlt⟩
  obtain ⟨p, hp⟩ := exists_arrowWalk_of_bfWalk hadj c
  have hnonneg : 0 ≤ walkLength w p := walkLength_nonneg hw p
  rw [hp] at hnonneg
  exact not_lt_of_ge hnonneg hlt

/-- **Verified `CslibFrontier` Bellman–Ford Bridge**: on any SPNI instance with matching adjacency
list `adj` and exhaustive vertex list `vs`, `Cslib.Algorithms.Lean.BellmanFord.bellmanFord`
succeeds with `some d` where `d v = shortestDist (effectiveWeight P A') P.source v` for all `v`,
and in particular `d P.sink = calcLength P A'`. -/
theorem bellmanFord_eq_some_shortestDist [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    [DecidableEq (Arc Q)] [AddCommMonoid K] [LinearOrder K] [IsOrderedCancelAddMonoid K]
    (P : SPNIInstance Q K) (A' : InterdictionSet Q)
    {adj : V → List (V × K)} (hadj : RepresentsWeightedGraph (effectiveWeight P A') adj)
    {vs : List V} (hvs : ∀ v : V, v ∈ vs) :
    ∃ d : V → WithTop K,
      Cslib.Algorithms.Lean.BellmanFord.bellmanFord adj vs P.source = some d ∧
      (∀ v : V, d v = shortestDist (effectiveWeight P A') P.source v) ∧
      d P.sink = calcLength P A' := by
  have hw := effectiveWeight_nonneg P A'
  have hneg : ¬ Cslib.Algorithms.Lean.BellmanFord.NegCycleReachable adj P.source :=
    not_negCycleReachable_of_nonneg hw hadj P.source
  have hbf : Cslib.Algorithms.Lean.BellmanFord.bellmanFord adj vs P.source =
      some (Cslib.Algorithms.Lean.BellmanFord.distances adj vs P.source) :=
    Cslib.Algorithms.Lean.BellmanFord.bellmanFord_eq_some hvs hneg
  have hall : ∀ v : V, Cslib.Algorithms.Lean.BellmanFord.distances adj vs P.source v =
      shortestDist (effectiveWeight P A') P.source v := by
    intro v
    have h1 := Cslib.Algorithms.Lean.BellmanFord.isShortestDist_of_bellmanFord_eq_some hvs hbf v
    have h2 := isShortestDist_shortestDist hw P.source v
    have hset : insert (⊤ : WithTop K)
        (Set.range fun q : Cslib.Algorithms.Lean.BellmanFord.Walk adj P.source v ↦
          ((Cslib.Algorithms.Lean.BellmanFord.walkWeight q : K) : WithTop K)) =
        insert (⊤ : WithTop K)
          (Set.range fun p : ArrowWalk Q P.source v ↦
            ((walkLength (effectiveWeight P A') p : K) : WithTop K)) := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_range]
      constructor
      · rintro (rfl | ⟨q, rfl⟩)
        · exact Or.inl rfl
        · obtain ⟨p, hp⟩ := exists_arrowWalk_of_bfWalk hadj q
          exact Or.inr ⟨p, by rw [hp]⟩
      · rintro (rfl | ⟨p, rfl⟩)
        · exact Or.inl rfl
        · obtain ⟨q, hq⟩ := exists_bfWalk_of_arrowWalk hadj p
          exact Or.inr ⟨q, by rw [hq]⟩
    have h1' : IsShortestDist (effectiveWeight P A') P.source v
        (Cslib.Algorithms.Lean.BellmanFord.distances adj vs P.source v) := by
      rw [isShortestDist_iff, ← hset]
      exact h1
    exact h1'.unique h2
  exact ⟨Cslib.Algorithms.Lean.BellmanFord.distances adj vs P.source, hbf, hall,
    by rw [calcLength_eq_shortestDist, hall P.sink]⟩

end BellmanFordBridge

end Papers.arxiv_2307_07577
