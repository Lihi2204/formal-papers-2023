module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juntong Luo, Scott Sallinen, Matei Ripeanu,
   "Maximum Flow on Highly Dynamic Graphs", arXiv:2311.07016, https://arxiv.org/abs/2311.07016.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import CslibFrontier.Algorithms.Lean.MaxFlow.Preflow
public import CslibFrontier.Algorithms.Lean.MaxFlow.PushRelabel
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Dynamic Push-Relabel Maximum Flow

This module defines the skew-symmetric dynamic preflow carrier, residual capacities, excesses,
vertex-local invariants, and upstream bridges to `Cslib.Algorithms.Lean.MaxFlow` for
Juntong Luo, Scott Sallinen, and Matei Ripeanu, *"Maximum Flow on Highly Dynamic Graphs"*
(`arXiv:2311.07016`, Sections 2 and 4.1–4.2).

## Main definitions

- `Papers.arxiv_2311_07016.IsNormal`: normal vertices `v ≠ N.s ∧ v ≠ N.t` (Section 2.1).
- `Papers.arxiv_2311_07016.DynamicPreflow`: skew-symmetric integral flow/preflow on a
  `Cslib.Algorithms.Lean.MaxFlow.Network` permitting negative excess and transient negative
  residual capacity during dynamic updates (Sections 2.2, 4.1–4.2).
- `Papers.arxiv_2311_07016.Invariant1a`, `Invariant1b`, `Invariant2a`, `Invariant2b`,
  `VertexLocalInvariants`: the four vertex-local invariants of Section 4.1.
- `Papers.arxiv_2311_07016.NegHeightInvariant`: the dual negative-height invariant for
  handling negative excess (Section 4.2, `sec:alg-overview-negative`).
- `Papers.arxiv_2311_07016.effectiveNetwork`: network obtained by zeroing self-loops, edges
  into `s`, and edges out of `t` (Section 4.5, `onEdgeChanged`).

## Main results

- `Papers.arxiv_2311_07016.flow_value_eq_netIn_sink`: flow value equals net inflow at `t`
  (Section 2.1).
- `Papers.arxiv_2311_07016.maxFlow_iff_no_augmentingPath`: augmenting-path characterization
  recalled from `Cslib` (Section 2.2).
- `Papers.arxiv_2311_07016.static_pushRelabel_correct` and
  `Papers.arxiv_2311_07016.static_pushRelabel_ops_bound`: static push-relabel correctness and
  `O(|V|²|E|)` bound recalled from `Cslib` (Section 2.3).
-/

public section

namespace Papers.arxiv_2311_07016

open Cslib.Algorithms.Lean.MaxFlow

section Normal

variable {V : Type*}

/-- A vertex is *normal* if it is neither the source `N.s` nor the sink `N.t`
(`main.tex:129`, Section 2.1). -/
def IsNormal (N : Network V) (v : V) : Prop :=
  v ≠ N.s ∧ v ≠ N.t

/-- Characterization of normal vertices (`main.tex:129`). -/
theorem isNormal_iff {N : Network V} {v : V} :
    IsNormal N v ↔ v ≠ N.s ∧ v ≠ N.t := by
  rfl

/-- A normal vertex is distinct from the source. -/
theorem IsNormal.ne_source {N : Network V} {v : V} (hv : IsNormal N v) : v ≠ N.s :=
  (isNormal_iff.mp hv).1

/-- A normal vertex is distinct from the sink. -/
theorem IsNormal.ne_sink {N : Network V} {v : V} (hv : IsNormal N v) : v ≠ N.t :=
  (isNormal_iff.mp hv).2

/-- Decidability of `IsNormal`. -/
instance instDecidableIsNormal [DecidableEq V] (N : Network V) (v : V) :
    Decidable (IsNormal N v) :=
  inferInstanceAs (Decidable (v ≠ N.s ∧ v ≠ N.t))

end Normal

section Background

variable {V : Type*} [Fintype V]

/-- The value of a valid flow (net flow leaving `s`) equals the net flow entering `t`
(`main.tex:140`, Section 2.1). -/
theorem flow_value_eq_netIn_sink {N : Network V} (f : N.Flow) (hst : N.s ≠ N.t) :
    f.value = (∑ u, (f u N.t : ℤ)) - ∑ w, (f N.t w : ℤ) := by
  classical
  have hsum : ∑ v : V, f.netOut v = 0 := by
    have h1 : ∀ v : V, f.netOut v = ∑ w, (f v w : ℤ) - ∑ u, (f u v : ℤ) := fun _ => rfl
    simp_rw [h1, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun v u => (f u v : ℤ))]
    exact sub_self _
  have hpair : ∑ v : V, f.netOut v = f.netOut N.s + f.netOut N.t := by
    rw [← Finset.sum_subset (Finset.subset_univ ({N.s, N.t} : Finset V))]
    · rw [Finset.sum_pair hst]
    · intro v _ hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact f.netOut_eq_zero hv.1 hv.2
  have hzero : f.netOut N.s + f.netOut N.t = 0 := hpair.symm.trans hsum
  have hval : f.value = f.netOut N.s := rfl
  have hnetT : f.netOut N.t = (∑ w, (f N.t w : ℤ)) - ∑ u, (f u N.t : ℤ) := rfl
  linarith

/-- A valid flow `f` is a maximum flow if and only if there is no augmenting path in its residual
graph (`main.tex:152`, Section 2.2; recalled from `Cslib`). -/
theorem maxFlow_iff_no_augmentingPath {N : Network V} (f : N.Flow) (hst : N.s ≠ N.t) :
    f.IsMaxFlow ↔ ¬ ∃ p, f.IsAugmentingPath p :=
  Network.Flow.isMaxFlow_iff_not_exists_augmentingPath f hst

/-- Static generic push-relabel correctness on `Fin n` networks (`main.tex:160,173`, Section 2.3;
recalled from `Cslib`). -/
theorem static_pushRelabel_correct {n : ℕ} {N : Network (Fin n)} (hst : N.s ≠ N.t) :
    (pushRelabel N).flow.IsMaxFlow ∧
      N.IsMinCut (pushRelabel N).cut ∧
      (pushRelabel N).flow.value = (N.cutCapacity (pushRelabel N).cut : ℤ) ∧
      (Network.PushRelabel.init N).IsRun (pushRelabel N).ops ∧
      (pushRelabel N).ops.length ≤ Network.PushRelabel.maxOps N :=
  pushRelabel_correct hst

/-- Static generic push-relabel operation bound `O(|V|²|E|)` (`main.tex:173`, Section 2.3;
recalled from `Cslib`). -/
theorem static_pushRelabel_ops_bound [DecidableEq V] {N : Network V} (hst : N.s ≠ N.t)
    {os : List (Network.PushRelabel.Op V)} (hos : (Network.PushRelabel.init N).IsRun os) :
    os.length ≤ 4 * Fintype.card V ^ 2 * (1 + N.posArcs.card) :=
  (Network.PushRelabel.length_le hst hos).trans (Network.PushRelabel.maxOps_le N)

end Background

section DynamicPreflow

variable {V : Type*}

/-- A skew-symmetric integral dynamic preflow on `N` (`main.tex:147-149, 163, 252-256`).
Unlike static preflows, both negative vertex excess and transient negative residual capacities
are permitted so that dynamic capacity decreases and asynchronous flow updates can be represented
directly. -/
@[ext]
structure DynamicPreflow (N : Network V) where
  /-- Signed net flow across each ordered vertex pair `(u, v)`. -/
  toFun : V → V → ℤ
  /-- Skew-symmetry: `f(v, u) = -f(u, v)` (`main.tex:149`). -/
  skew_symm : ∀ u v, toFun v u = -toFun u v

/-- Function coercion for `DynamicPreflow`. -/
instance instCoeFunDynamicPreflow {N : Network V} :
    CoeFun (DynamicPreflow N) (fun _ => V → V → ℤ) :=
  ⟨DynamicPreflow.toFun⟩

namespace DynamicPreflow

variable {N : Network V}

/-- Zero dynamic preflow. -/
def zero (N : Network V) : DynamicPreflow N where
  toFun _ _ := 0
  skew_symm _ _ := by simp

@[simp]
theorem zero_apply (u v : V) : DynamicPreflow.zero N u v = 0 := by
  rfl

/-- Diagonal entries of a skew-symmetric flow vanish: `f(u, u) = 0`. -/
@[simp]
theorem self_eq_zero (f : DynamicPreflow N) (u : V) : f u u = 0 := by
  have h := f.skew_symm u u
  omega

/-- Residual capacity `c_f(u, v) = c(u, v) - f(u, v)` (`main.tex:147`). -/
def resCap (f : DynamicPreflow N) (u v : V) : ℤ :=
  (N.cap u v : ℤ) - f u v

/-- Evaluation formula for `resCap`. -/
theorem resCap_eq (f : DynamicPreflow N) (u v : V) :
    f.resCap u v = (N.cap u v : ℤ) - f u v := by
  rfl

/-- Residual capacities on opposite arcs sum to the sum of forward and reverse capacities:
`c_f(u, v) + c_f(v, u) = c(u, v) + c(v, u)`. -/
theorem resCap_add_swap (f : DynamicPreflow N) (u v : V) :
    f.resCap u v + f.resCap v u = (N.cap u v : ℤ) + (N.cap v u : ℤ) := by
  simp only [resCap_eq]
  have h := f.skew_symm u v
  linarith

/-- An edge `(u, v)` is saturated if `c_f(u, v) ≤ 0` (`main.tex:147`). -/
def IsSaturated (f : DynamicPreflow N) (u v : V) : Prop :=
  f.resCap u v ≤ 0

/-- Characterization of saturation. -/
theorem isSaturated_iff (f : DynamicPreflow N) (u v : V) :
    f.IsSaturated u v ↔ f.resCap u v ≤ 0 := by
  rfl

/-- Residual reachability: `v` is reachable from `u` along arcs with strictly positive residual
capacity (`main.tex:152`). -/
def ResReachable (f : DynamicPreflow N) (u v : V) : Prop :=
  Relation.ReflTransGen (fun x y => 0 < f.resCap x y) u v

/-- Characterization of residual reachability. -/
theorem resReachable_iff (f : DynamicPreflow N) (u v : V) :
    f.ResReachable u v ↔ Relation.ReflTransGen (fun x y => 0 < f.resCap x y) u v := by
  rfl

/-- Excess `e(v)` of vertex `v`: total incoming flow minus outgoing flow, which under
skew-symmetry equals `∑ u, f u v` (`main.tex:163`). -/
def excess [Fintype V] (f : DynamicPreflow N) (v : V) : ℤ :=
  ∑ u, f u v

/-- Sum formula for vertex excess. -/
theorem excess_eq_sum_in [Fintype V] (f : DynamicPreflow N) (v : V) :
    f.excess v = ∑ u, f u v := by
  rfl

/-- Under skew-symmetry, excess equals the negation of total outgoing net flow. -/
theorem excess_eq_neg_sum_out [Fintype V] (f : DynamicPreflow N) (v : V) :
    f.excess v = -∑ w, f v w := by
  change ∑ u, f u v = -∑ w, f v w
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h := f.skew_symm v u
  linarith

/-- The sum of excesses over all vertices is zero. -/
theorem sum_excess_eq_zero [Fintype V] (f : DynamicPreflow N) :
    ∑ v : V, f.excess v = 0 := by
  have h1 : ∑ v : V, f.excess v = -∑ v : V, f.excess v := by
    calc ∑ v : V, f.excess v
        = ∑ v : V, ∑ u : V, f u v := rfl
      _ = ∑ u : V, ∑ v : V, f u v := Finset.sum_comm
      _ = ∑ u : V, ∑ v : V, -f v u := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          have h := f.skew_symm u v
          linarith
      _ = -∑ u : V, f.excess u := by
          simp_rw [Finset.sum_neg_distrib]
          rfl
  omega

/-- Excess of the zero dynamic preflow is identically zero. -/
@[simp]
theorem excess_zero [Fintype V] (v : V) : (DynamicPreflow.zero N).excess v = 0 := by
  simp [excess]

/-- Send `δ` units of flow along `(u, v)` (no-op when `u = v`), updating `f(u, v)` by `+δ` and
`f(v, u)` by `-δ` (`main.tex:149`). -/
def addFlow [DecidableEq V] (f : DynamicPreflow N) (u v : V) (δ : ℤ) : DynamicPreflow N where
  toFun x y :=
    if u = v then f x y
    else if x = u ∧ y = v then f x y + δ
    else if x = v ∧ y = u then f x y - δ
    else f x y
  skew_symm x y := by
    have hs := f.skew_symm x y
    split_ifs <;> try linarith
    · exfalso; simp_all
    · exfalso; simp_all
    · exfalso; simp_all
    · exfalso; simp_all
    · exfalso; simp_all
    · exfalso; simp_all

/-- Updating flow by `δ` on `(u, v)` (`u ≠ v`) decreases `c_f(u, v)` by `δ` (`main.tex:149`). -/
theorem resCap_addFlow_self [DecidableEq V] (f : DynamicPreflow N) {u v : V} (huv : u ≠ v)
    (δ : ℤ) : (f.addFlow u v δ).resCap u v = f.resCap u v - δ := by
  change (N.cap u v : ℤ) - (f.addFlow u v δ).toFun u v = (N.cap u v : ℤ) - f.toFun u v - δ
  simp only [addFlow, huv, ↓reduceIte, and_self]
  ring

/-- Updating flow by `δ` on `(u, v)` (`u ≠ v`) increases `c_f(v, u)` by `δ` (`main.tex:149`). -/
theorem resCap_addFlow_swap [DecidableEq V] (f : DynamicPreflow N) {u v : V} (huv : u ≠ v)
    (δ : ℤ) : (f.addFlow u v δ).resCap v u = f.resCap v u + δ := by
  change (N.cap v u : ℤ) - (f.addFlow u v δ).toFun v u = (N.cap v u : ℤ) - f.toFun v u + δ
  have hvu : v ≠ u := huv.symm
  simp only [addFlow, huv, hvu, ↓reduceIte, and_self]
  ring

/-- Residual capacity on arcs unrelated to `{u, v}` is unchanged by `addFlow`. -/
theorem resCap_addFlow_of_ne [DecidableEq V] (f : DynamicPreflow N) {u v x y : V}
    (h1 : ¬(x = u ∧ y = v)) (h2 : ¬(x = v ∧ y = u)) (δ : ℤ) :
    (f.addFlow u v δ).resCap x y = f.resCap x y := by
  change (N.cap x y : ℤ) - (f.addFlow u v δ).toFun x y = (N.cap x y : ℤ) - f.toFun x y
  by_cases huv : u = v
  · simp [addFlow, huv]
  · simp [addFlow, huv, h1, h2]

/-- General residual capacity update formula for `addFlow`. -/
theorem resCap_addFlow [DecidableEq V] (f : DynamicPreflow N) {u v : V} (huv : u ≠ v)
    (δ : ℤ) (x y : V) :
    (f.addFlow u v δ).resCap x y =
      f.resCap x y - (if x = u ∧ y = v then δ else 0) + (if x = v ∧ y = u then δ else 0) := by
  by_cases h1 : x = u ∧ y = v
  · rw [h1.1, h1.2, resCap_addFlow_self f huv]
    simp [huv]
  · by_cases h2 : x = v ∧ y = u
    · rw [h2.1, h2.2, resCap_addFlow_swap f huv]
      simp [huv.symm]
    · rw [resCap_addFlow_of_ne f h1 h2]
      simp [h1, h2]

/-- General excess update formula for `addFlow`. -/
theorem excess_addFlow [Fintype V] [DecidableEq V] (f : DynamicPreflow N) {u v : V} (huv : u ≠ v)
    (δ : ℤ) (x : V) :
    (f.addFlow u v δ).excess x =
      f.excess x - (if x = u then δ else 0) + (if x = v then δ else 0) := by
  unfold excess
  have hterm : ∀ w : V, (f.addFlow u v δ) w x =
      f w x + (if w = u ∧ x = v then δ else 0) - (if w = v ∧ x = u then δ else 0) := by
    intro w
    simp only [addFlow, huv, ↓reduceIte]
    split_ifs <;> simp_all
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs1 : ∑ w : V, (if w = u ∧ x = v then δ else 0) = if x = v then δ else 0 := by
    by_cases hxv : x = v <;> simp [hxv]
  have hs2 : ∑ w : V, (if w = v ∧ x = u then δ else 0) = if x = u then δ else 0 := by
    by_cases hxu : x = u <;> simp [hxu]
  rw [hs1, hs2]
  ring

/-- Pushing `δ` from `u` to `v` (`u ≠ v`) decreases `u`'s excess by `δ`. -/
theorem excess_addFlow_self [Fintype V] [DecidableEq V] (f : DynamicPreflow N) {u v : V}
    (huv : u ≠ v) (δ : ℤ) : (f.addFlow u v δ).excess u = f.excess u - δ := by
  rw [excess_addFlow f huv]
  simp [huv]

/-- Pushing `δ` from `u` to `v` (`u ≠ v`) increases `v`'s excess by `δ`. -/
theorem excess_addFlow_target [Fintype V] [DecidableEq V] (f : DynamicPreflow N) {u v : V}
    (huv : u ≠ v) (δ : ℤ) : (f.addFlow u v δ).excess v = f.excess v + δ := by
  rw [excess_addFlow f huv]
  simp [huv.symm]

/-- Pushing along `(u, v)` leaves excess at other vertices unchanged. -/
theorem excess_addFlow_of_ne [Fintype V] [DecidableEq V] (f : DynamicPreflow N) {u v x : V}
    (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) (δ : ℤ) :
    (f.addFlow u v δ).excess x = f.excess x := by
  rw [excess_addFlow f huv]
  simp [hxu, hxv]

/-- Reinterpret a dynamic preflow on a network with updated capacities `N'` (same vertex type). -/
def onNetwork (f : DynamicPreflow N) (N' : Network V) : DynamicPreflow N' where
  toFun := f.toFun
  skew_symm := f.skew_symm

@[simp]
theorem onNetwork_apply (f : DynamicPreflow N) (N' : Network V) (u v : V) :
    f.onNetwork N' u v = f u v := by
  rfl

@[simp]
theorem excess_onNetwork [Fintype V] (f : DynamicPreflow N) (N' : Network V) (v : V) :
    (f.onNetwork N').excess v = f.excess v := by
  rfl

/-- Convert a valid `Cslib` `Network.Flow` into its skew-symmetric `DynamicPreflow`. -/
def ofFlow [Fintype V] (g : N.Flow) : DynamicPreflow N where
  toFun u v := (g u v : ℤ) - (g v u : ℤ)
  skew_symm u v := by ring

/-- Residual capacity of `ofFlow g` agrees with `g.resCap`. -/
theorem resCap_ofFlow [Fintype V] (g : N.Flow) (u v : V) :
    (ofFlow g).resCap u v = (g.resCap u v : ℤ) := by
  rw [resCap_eq, Network.Flow.resCap_coe]
  rfl

/-- Excess of `ofFlow g` vanishes at every normal vertex. -/
theorem excess_ofFlow_normal [Fintype V] (g : N.Flow) {v : V} (hv : IsNormal N v) :
    (ofFlow g).excess v = 0 := by
  unfold excess ofFlow
  simp only [Finset.sum_sub_distrib]
  have h := g.conserve v hv.1 hv.2
  have h' : ((∑ u, g u v : ℕ) : ℤ) = ((∑ w, g v w : ℕ) : ℤ) := by exact_mod_cast h
  simp only [Nat.cast_sum] at h'
  exact sub_eq_zero.mpr h'

/-- Convert a static `Cslib` `Network.Preflow` into its skew-symmetric `DynamicPreflow`. -/
def ofPreflow [Fintype V] (g : N.Preflow) : DynamicPreflow N where
  toFun u v := (g u v : ℤ) - (g v u : ℤ)
  skew_symm u v := by ring

/-- Residual capacity of `ofPreflow g` agrees with `g.resCap`. -/
theorem resCap_ofPreflow [Fintype V] (g : N.Preflow) (u v : V) :
    (ofPreflow g).resCap u v = (g.resCap u v : ℤ) := by
  rw [resCap_eq, Network.Preflow.resCap_coe]
  rfl

/-- Excess of `ofPreflow g` agrees with `g.excess`. -/
theorem excess_ofPreflow [Fintype V] (g : N.Preflow) (v : V) :
    (ofPreflow g).excess v = g.excess v := by
  unfold excess ofPreflow Network.Preflow.excess
  simp only [Finset.sum_sub_distrib]

end DynamicPreflow

end DynamicPreflow

section BasicInvariants

variable {V : Type*}

/-- **Invariant 1a** (`invar:rescap`, `main.tex:225`): the residual capacity of every edge is
non-negative (`0 ≤ c_f(u, v)`). -/
def Invariant1a {N : Network V} (f : DynamicPreflow N) : Prop :=
  ∀ u v, 0 ≤ f.resCap u v

/-- Characterization of Invariant 1a. -/
theorem invariant1a_iff {N : Network V} {f : DynamicPreflow N} :
    Invariant1a f ↔ ∀ u v, 0 ≤ f.resCap u v := by
  rfl

/-- **Invariant 2b** (`invar:rescap-height`, `main.tex:231`): for any two vertices `v` and `w`,
if `c_f(v, w) > 0`, then `h(v) ≤ h(w) + 1`. -/
def Invariant2b {N : Network V} (f : DynamicPreflow N) (h : V → ℕ∞) : Prop :=
  ∀ v w, 0 < f.resCap v w → h v ≤ h w + 1

/-- Characterization of Invariant 2b. -/
theorem invariant2b_iff {N : Network V} {f : DynamicPreflow N} {h : V → ℕ∞} :
    Invariant2b f h ↔ ∀ v w, 0 < f.resCap v w → h v ≤ h w + 1 := by
  rfl

end BasicInvariants

section VertexLocalInvariants

variable {V : Type*} [Fintype V]

/-- **Invariant 1b** (`invar:zero-excess`, `main.tex:226`): the excess of every normal vertex is
zero (`e(v) = 0` for all `v ∉ {s, t}`). -/
def Invariant1b {N : Network V} (f : DynamicPreflow N) : Prop :=
  ∀ v, IsNormal N v → f.excess v = 0

/-- Characterization of Invariant 1b. -/
theorem invariant1b_iff {N : Network V} {f : DynamicPreflow N} :
    Invariant1b f ↔ ∀ v, IsNormal N v → f.excess v = 0 := by
  rfl

/-- **Invariant 2a** (`invar:st-height`, `main.tex:230`): the height of the sink is `0` and the
height of the source is at least `|V|`. Heights take values in `ℕ∞` to support the initial-height
`∞` and global-relabeling optimizations (Section 4.6). -/
def Invariant2a (N : Network V) (h : V → ℕ∞) : Prop :=
  h N.t = 0 ∧ (Fintype.card V : ℕ∞) ≤ h N.s

/-- Characterization of Invariant 2a. -/
theorem invariant2a_iff {N : Network V} {h : V → ℕ∞} :
    Invariant2a N h ↔ h N.t = 0 ∧ (Fintype.card V : ℕ∞) ≤ h N.s := by
  rfl

/-- Under Invariant 2a, the sink has height `0`. -/
theorem Invariant2a.sink {N : Network V} {h : V → ℕ∞} (h2a : Invariant2a N h) : h N.t = 0 :=
  (invariant2a_iff.mp h2a).1

/-- Under Invariant 2a, the source has height at least `|V|`. -/
theorem Invariant2a.source {N : Network V} {h : V → ℕ∞} (h2a : Invariant2a N h) :
    (Fintype.card V : ℕ∞) ≤ h N.s :=
  (invariant2a_iff.mp h2a).2

/-- Bundled vertex-local invariants 1a, 1b, 2a, 2b of Section 4.1 (`main.tex:222-233`). -/
structure VertexLocalInvariants {N : Network V} (f : DynamicPreflow N) (h : V → ℕ∞) : Prop where
  /-- Invariant 1a: non-negative residual capacity on every arc. -/
  invar1a : Invariant1a f
  /-- Invariant 1b: zero excess at every normal vertex. -/
  invar1b : Invariant1b f
  /-- Invariant 2a: `h(t) = 0` and `h(s) ≥ |V|`. -/
  invar2a : Invariant2a N h
  /-- Invariant 2b: `c_f(v, w) > 0 → h(v) ≤ h(w) + 1`. -/
  invar2b : Invariant2b f h

/-- Characterization of `VertexLocalInvariants`. -/
theorem vertexLocalInvariants_iff {N : Network V} {f : DynamicPreflow N} {h : V → ℕ∞} :
    VertexLocalInvariants f h ↔
      Invariant1a f ∧ Invariant1b f ∧ Invariant2a N h ∧ Invariant2b f h :=
  ⟨fun H => ⟨H.invar1a, H.invar1b, H.invar2a, H.invar2b⟩,
   fun ⟨h1a, h1b, h2a, h2b⟩ => ⟨h1a, h1b, h2a, h2b⟩⟩

/-- Dual negative-height invariant for pushing negative excess (`main.tex:256`,
Section 4.2 `sec:alg-overview-negative`): `h_-(s) = 0`, `h_-(t) ≥ |V|`, and for every
`v ∈ V \ {t}` and `w ∈ V`, if `c_f(w, v) > 0` then `h_-(v) ≤ h_-(w) + 1`. -/
structure NegHeightInvariant {N : Network V} (f : DynamicPreflow N) (hNeg : V → ℕ∞) : Prop where
  /-- Source has negative height `0`. -/
  source_zero : hNeg N.s = 0
  /-- Sink has negative height at least `|V|`. -/
  sink_ge_card : (Fintype.card V : ℕ∞) ≤ hNeg N.t
  /-- For `v ≠ t` and `w`, `c_f(w, v) > 0 → h_-(v) ≤ h_-(w) + 1`. -/
  le_add_one : ∀ v, v ≠ N.t → ∀ w, 0 < f.resCap w v → hNeg v ≤ hNeg w + 1

/-- Characterization of `NegHeightInvariant`. -/
theorem negHeightInvariant_iff {N : Network V} {f : DynamicPreflow N} {hNeg : V → ℕ∞} :
    NegHeightInvariant f hNeg ↔
      hNeg N.s = 0 ∧ (Fintype.card V : ℕ∞) ≤ hNeg N.t ∧
        ∀ v, v ≠ N.t → ∀ w, 0 < f.resCap w v → hNeg v ≤ hNeg w + 1 :=
  ⟨fun H => ⟨H.source_zero, H.sink_ge_card, H.le_add_one⟩,
   fun ⟨hs, ht, hstep⟩ => ⟨hs, ht, hstep⟩⟩

/-- Under Invariant 2a, the source and sink are distinct (since `|V| ≥ 1` whenever `V` is
inhabited by `N.s`). -/
theorem source_ne_sink_of_invariant2a {N : Network V} {h : V → ℕ∞} (h2a : Invariant2a N h) :
    N.s ≠ N.t := by
  intro hst
  have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨N.s⟩
  have hpos : (0 : ℕ∞) < (Fintype.card V : ℕ∞) := by
    rw [← ENat.natCast_zero]
    exact WithTop.coe_lt_coe.mpr hcard
  have hle : (Fintype.card V : ℕ∞) ≤ 0 := by
    calc (Fintype.card V : ℕ∞) ≤ h N.s := h2a.2
      _ = h N.t := by rw [hst]
      _ = 0 := h2a.1
  exact not_lt_of_ge hle hpos

/-- Convert a `DynamicPreflow` satisfying Invariants 1a and 1b into a valid `Cslib` `Network.Flow`
by taking positive parts `max(f(u, v), 0)` (`main.tex:237`, Section 4.1). -/
def DynamicPreflow.toFlow {N : Network V} (f : DynamicPreflow N)
    (h1a : Invariant1a f) (h1b : Invariant1b f) : N.Flow where
  toFun u v := (f u v).toNat
  le_cap u v := by
    have hres : 0 ≤ (N.cap u v : ℤ) - f u v := h1a u v
    omega
  conserve v hvs hvt := by
    have hpos_sub : ∀ x y : V, (((f x y).toNat : ℤ) - ((f y x).toNat : ℤ)) = f x y := by
      intro x y
      have hs := f.skew_symm x y
      omega
    have hexc : ∑ u : V, f u v = 0 := h1b v ⟨hvs, hvt⟩
    have hdiff :
        ((∑ u : V, (f u v).toNat : ℕ) : ℤ) - ((∑ w : V, (f v w).toNat : ℕ) : ℤ) = 0 := by
      simp only [Nat.cast_sum]
      rw [← Finset.sum_sub_distrib]
      simpa only [hpos_sub] using hexc
    omega

/-- Signed flow recovery: `(toFlow f u v : ℤ) - (toFlow f v u : ℤ) = f u v`. -/
theorem DynamicPreflow.toFlow_sub_swap {N : Network V} (f : DynamicPreflow N)
    (h1a : Invariant1a f) (h1b : Invariant1b f) (u v : V) :
    ((f.toFlow h1a h1b u v : ℤ) - (f.toFlow h1a h1b v u : ℤ)) = f u v := by
  change ((f u v).toNat : ℤ) - ((f v u).toNat : ℤ) = f u v
  have hs := f.skew_symm u v
  omega

/-- Residual capacity of `f.toFlow` matches `f.resCap` exactly. -/
theorem DynamicPreflow.resCap_toFlow_coe {N : Network V} (f : DynamicPreflow N)
    (h1a : Invariant1a f) (h1b : Invariant1b f) (u v : V) :
    ((f.toFlow h1a h1b).resCap u v : ℤ) = f.resCap u v := by
  rw [Network.Flow.resCap_coe, toFlow_sub_swap, resCap_eq]

/-- Positivity of residual capacity is preserved by `toFlow`. -/
theorem DynamicPreflow.resCap_toFlow_pos_iff {N : Network V} (f : DynamicPreflow N)
    (h1a : Invariant1a f) (h1b : Invariant1b f) (u v : V) :
    0 < (f.toFlow h1a h1b).resCap u v ↔ 0 < f.resCap u v := by
  rw [← Int.ofNat_lt, Nat.cast_zero, resCap_toFlow_coe]

/-- Residual reachability is preserved by `toFlow`. -/
theorem DynamicPreflow.resReachable_toFlow_iff {N : Network V} (f : DynamicPreflow N)
    (h1a : Invariant1a f) (h1b : Invariant1b f) (u v : V) :
    (f.toFlow h1a h1b).ResReachable u v ↔ f.ResReachable u v := by
  unfold Network.Flow.ResReachable DynamicPreflow.ResReachable
  simp_rw [resCap_toFlow_pos_iff f h1a h1b]

/-- Flow value of `f.toFlow` equals `-f.excess N.s` (total net flow leaving `s`). -/
theorem DynamicPreflow.value_toFlow_eq_neg_excess_source {N : Network V} (f : DynamicPreflow N)
    (h1a : Invariant1a f) (h1b : Invariant1b f) :
    (f.toFlow h1a h1b).value = -f.excess N.s := by
  rw [Network.Flow.value, Network.Flow.netOut_eq_sum_sub, excess_eq_neg_sum_out]
  have h : ∀ v : V, ((f.toFlow h1a h1b N.s v : ℤ) - (f.toFlow h1a h1b v N.s : ℤ)) = f N.s v :=
    fun v => f.toFlow_sub_swap h1a h1b N.s v
  simp_rw [h]
  ring

/-- Flow value of `f.toFlow` equals `f.excess N.t` (total net flow entering `t`) when `s ≠ t`. -/
theorem DynamicPreflow.value_toFlow_eq_excess_sink {N : Network V} (f : DynamicPreflow N)
    (h1a : Invariant1a f) (h1b : Invariant1b f) (hst : N.s ≠ N.t) :
    (f.toFlow h1a h1b).value = f.excess N.t := by
  rw [flow_value_eq_netIn_sink (f.toFlow h1a h1b) hst, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => f.toFlow_sub_swap h1a h1b u N.t

end VertexLocalInvariants

section EffectiveNetwork

variable {V : Type*}

/-- Predicate identifying edges ignored by `onEdgeChanged` (`main.tex:397,408`): self-loops
(`u = v`), edges into the source (`v = N.s`), and edges out of the sink (`u = N.t`). -/
@[expose] def IsIgnoredEdge (N : Network V) (u v : V) : Prop :=
  u = v ∨ v = N.s ∨ u = N.t

/-- Characterization of `IsIgnoredEdge`. -/
theorem isIgnoredEdge_iff (N : Network V) (u v : V) :
    IsIgnoredEdge N u v ↔ u = v ∨ v = N.s ∨ u = N.t := by
  rfl

/-- Decidability of `IsIgnoredEdge`. -/
instance instDecidableIsIgnoredEdge [DecidableEq V] (N : Network V) (u v : V) :
    Decidable (IsIgnoredEdge N u v) :=
  inferInstanceAs (Decidable (u = v ∨ v = N.s ∨ u = N.t))

/-- The effective network obtained by zeroing capacities on self-loops, edges into `s`, and
edges out of `t` (`main.tex:397,408`, Section 4.5). -/
def effectiveNetwork [DecidableEq V] (N : Network V) : Network V where
  cap u v := if IsIgnoredEdge N u v then 0 else N.cap u v
  s := N.s
  t := N.t

@[simp]
theorem effectiveNetwork_s [DecidableEq V] (N : Network V) :
    (effectiveNetwork N).s = N.s := by
  rfl

@[simp]
theorem effectiveNetwork_t [DecidableEq V] (N : Network V) :
    (effectiveNetwork N).t = N.t := by
  rfl

/-- Capacity of `effectiveNetwork N` vanishes on ignored edges and agrees with `N.cap` elsewhere. -/
theorem effectiveNetwork_cap [DecidableEq V] (N : Network V) (u v : V) :
    (effectiveNetwork N).cap u v = if IsIgnoredEdge N u v then 0 else N.cap u v := by
  rfl

/-- Effective capacities are bounded above by original capacities. -/
theorem effectiveNetwork_cap_le [DecidableEq V] (N : Network V) (u v : V) :
    (effectiveNetwork N).cap u v ≤ N.cap u v := by
  by_cases h : IsIgnoredEdge N u v <;> simp [effectiveNetwork_cap, h]

/-- Cuts in `effectiveNetwork N` coincide with cuts in `N`. -/
theorem effectiveNetwork_isCut_iff [DecidableEq V] (N : Network V) (S : Finset V) :
    (effectiveNetwork N).IsCut S ↔ N.IsCut S := by
  simp [Network.IsCut, effectiveNetwork_s, effectiveNetwork_t]

end EffectiveNetwork

end Papers.arxiv_2311_07016
