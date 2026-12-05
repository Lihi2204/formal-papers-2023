module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matti Richter, "Positive Harmonic Functions
   on Graphs with Nilpotent Group Actions", arXiv:2305.01354, https://arxiv.org/abs/2305.01354.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Constructions

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Directed Weighted Graphs and Discrete Schrödinger Operators

This module formalizes the foundational graph and discrete Schrödinger operator definitions from
Section 1.1 of Matti Richter, *Positive Harmonic Functions on Graphs with Nilpotent Group Actions*,
`arXiv:2305.01354v1`, under standard Lean axioms.

## Main declarations

* `WeightedDigraph`: directed weighted graph `(b, c)` over `X` with nonnegative, row-summable edge
  weights `b : X → X → ℝ` (without symmetry or zero-diagonal assumptions) and potential `c : X → ℝ`,
  together with `WeightedDigraph.toDigraph` bridging to Mathlib's `Digraph X`.
* `WeightedDigraph.deg`, `WeightedDigraph.IsNeighbor`, `WeightedDigraph.IsLocallyFinite`,
  `WeightedDigraph.IsConnected`: vertex degree, directed adjacency, local finiteness, and directed
  path-connectedness.
* `WeightedDigraph.schrodingerDom`, `WeightedDigraph.schrodingerOp`,
  `WeightedDigraph.harmonicSet`, `WeightedDigraph.superharmonicSet`,
  `WeightedDigraph.IsSubharmonic`: discrete Schrödinger operator `H_{b, c}` and its harmonic,
  superharmonic, and subharmonic sets.

## Source correspondence

* Section 1.1 (`main.tex` lines 123–149): basic definitions of graphs `(b, c)`, vertex degree,
  neighbours, local finiteness, connectedness, the Schrödinger operator `H_{b, c}`, and harmonic,
  superharmonic, and subharmonic functions.
-/

public section

namespace Papers.arxiv_2305_01354

open Function Set
open scoped Topology

section WeightedDigraph

/-- A directed weighted graph `(b, c)` over a vertex type `X`, consisting of nonnegative,
row-summable edge weights `b : X → X → ℝ` and a real-valued potential `c : X → ℝ`. Symmetry of `b`
and vanishing of diagonal weights `b x x` are not assumed. -/
@[ext]
structure WeightedDigraph (X : Type*) where
  /-- Directed edge weights between vertices. -/
  b : X → X → ℝ
  /-- Real-valued vertex potential. -/
  c : X → ℝ
  /-- Edge weights are nonnegative. -/
  b_nonneg : ∀ x y, 0 ≤ b x y
  /-- Outgoing edge weights from each vertex are summable. -/
  b_summable : ∀ x, Summable (b x)

variable {X : Type*}

namespace WeightedDigraph

/-- Underlying combinatorial support digraph (`Digraph X`) with directed edges `0 < W.b x y`. -/
def toDigraph (W : WeightedDigraph X) : Digraph X where
  Adj x y := 0 < W.b x y

@[simp, grind =]
theorem toDigraph_adj (W : WeightedDigraph X) (x y : X) :
    W.toDigraph.Adj x y ↔ 0 < W.b x y := Iff.rfl

/-- Replace the potential of `W` by `c'` while keeping the edge weights `W.b`. -/
def withPotential (W : WeightedDigraph X) (c' : X → ℝ) : WeightedDigraph X where
  b := W.b
  c := c'
  b_nonneg := W.b_nonneg
  b_summable := W.b_summable

@[simp]
theorem withPotential_b (W : WeightedDigraph X) (c' : X → ℝ) :
    (W.withPotential c').b = W.b := by rfl

@[simp]
theorem withPotential_c (W : WeightedDigraph X) (c' : X → ℝ) :
    (W.withPotential c').c = c' := by rfl

/-- Shift the potential of `W` by `-l` (`c - λ`). -/
def subPotential (W : WeightedDigraph X) (l : ℝ) : WeightedDigraph X :=
  W.withPotential (fun x ↦ W.c x - l)

@[simp]
theorem subPotential_b (W : WeightedDigraph X) (l : ℝ) : (W.subPotential l).b = W.b := by rfl

@[simp]
theorem subPotential_c (W : WeightedDigraph X) (l : ℝ) :
    (W.subPotential l).c = fun x ↦ W.c x - l := by rfl

/-- Zero-diagonal modification of `W`, setting `b x x = 0` while preserving all off-diagonal edge
weights and the potential `c`. -/
noncomputable def offDiag (W : WeightedDigraph X) : WeightedDigraph X where
  b x y := by classical exact if x = y then 0 else W.b x y
  c := W.c
  b_nonneg x y := by
    classical
    split_ifs
    · exact le_rfl
    · exact W.b_nonneg x y
  b_summable x := by
    classical
    refine Summable.of_nonneg_of_le (fun y ↦ ?_) (fun y ↦ ?_) (W.b_summable x)
    · split_ifs
      · exact le_rfl
      · exact W.b_nonneg x y
    · split_ifs
      · exact W.b_nonneg x y
      · exact le_rfl

@[simp]
theorem offDiag_b_self (W : WeightedDigraph X) (x : X) : W.offDiag.b x x = 0 := by
  classical
  change (if x = x then 0 else W.b x x) = 0
  simp

@[simp]
theorem offDiag_b_of_ne (W : WeightedDigraph X) {x y : X} (h : x ≠ y) :
    W.offDiag.b x y = W.b x y := by
  classical
  change (if x = y then 0 else W.b x y) = W.b x y
  simp [h]

@[simp]
theorem offDiag_c (W : WeightedDigraph X) : W.offDiag.c = W.c := by rfl

/-- Vertex degree `deg(x) = (∑' y, b x y) + c x`. -/
noncomputable def deg (W : WeightedDigraph X) (x : X) : ℝ :=
  (∑' y, W.b x y) + W.c x

theorem deg_def (W : WeightedDigraph X) (x : X) : W.deg x = (∑' y, W.b x y) + W.c x := by rfl

@[simp]
theorem deg_withPotential (W : WeightedDigraph X) (c' : X → ℝ) (x : X) :
    (W.withPotential c').deg x = (∑' y, W.b x y) + c' x := by rfl

@[simp]
theorem deg_subPotential (W : WeightedDigraph X) (l : ℝ) (x : X) :
    (W.subPotential l).deg x = W.deg x - l := by
  simp [deg_def, add_sub_assoc]

/-- Directed adjacency: `y` is a neighbour of `x` when `0 < W.b x y`. -/
def IsNeighbor (W : WeightedDigraph X) (x y : X) : Prop :=
  0 < W.b x y

@[simp, grind =]
theorem isNeighbor_iff (W : WeightedDigraph X) (x y : X) :
    W.IsNeighbor x y ↔ 0 < W.b x y := Iff.rfl

/-- Local finiteness: every vertex has only finitely many outgoing neighbours. -/
def IsLocallyFinite (W : WeightedDigraph X) : Prop :=
  ∀ x : X, {y : X | 0 < W.b x y}.Finite

theorem isLocallyFinite_def (W : WeightedDigraph X) :
    W.IsLocallyFinite ↔ ∀ x : X, {y : X | 0 < W.b x y}.Finite := Iff.rfl

@[simp]
theorem isLocallyFinite_withPotential (W : WeightedDigraph X) (c' : X → ℝ) :
    (W.withPotential c').IsLocallyFinite ↔ W.IsLocallyFinite := Iff.rfl

@[simp]
theorem isLocallyFinite_subPotential (W : WeightedDigraph X) (l : ℝ) :
    (W.subPotential l).IsLocallyFinite ↔ W.IsLocallyFinite := Iff.rfl

theorem isLocallyFinite_offDiag (W : WeightedDigraph X) (hLF : W.IsLocallyFinite) :
    W.offDiag.IsLocallyFinite := by
  intro x
  refine (hLF x).subset fun y hy ↦ ?_
  by_cases hxy : x = y
  · subst hxy
    simp at hy
  · simpa [W.offDiag_b_of_ne hxy] using hy

/-- Connectedness of a directed weighted graph: every ordered pair `(x, z)` is joined by a finite
directed path `x = y₀ ~ y₁ ~ ⋯ ~ yₙ = z`. -/
def IsConnected (W : WeightedDigraph X) : Prop :=
  ∀ x z : X, Relation.ReflTransGen (fun u v ↦ 0 < W.b u v) x z

theorem isConnected_def (W : WeightedDigraph X) :
    W.IsConnected ↔ ∀ x z : X, Relation.ReflTransGen (fun u v ↦ 0 < W.b u v) x z := Iff.rfl

/-- Equivalence between `ReflTransGen` connectedness and explicit `Fin`-indexed paths. -/
theorem isConnected_iff_exists_fin_path (W : WeightedDigraph X) :
    W.IsConnected ↔ ∀ x z : X,
      ∃ (n : ℕ) (p : Fin (n + 1) → X),
        p 0 = x ∧ p (Fin.last n) = z ∧ ∀ i : Fin n, 0 < W.b (p i.castSucc) (p i.succ) := by
  rw [isConnected_def]
  constructor
  · intro h x z
    have hxz : Relation.ReflTransGen (fun u v ↦ 0 < W.b u v) x z := h x z
    induction hxz using Relation.ReflTransGen.head_induction_on with
    | refl =>
      exact ⟨0, fun _ ↦ z, rfl, rfl, fun i ↦ Fin.elim0 i⟩
    | @head a c hac _ ih =>
      rcases ih with ⟨n, p, hp0, hpn, hstep⟩
      let q : Fin (n + 2) → X := Fin.cases a p
      refine ⟨n + 1, q, rfl, ?_, fun i ↦ ?_⟩
      · change Fin.cases a p (Fin.last n).succ = z
        rw [Fin.cases_succ]
        exact hpn
      · refine Fin.cases ?_ (fun j ↦ ?_) i
        · change 0 < W.b a (p 0)
          rwa [hp0]
        · change 0 < W.b (p j.castSucc) (p j.succ)
          exact hstep j
  · intro h x z
    rcases h x z with ⟨n, p, rfl, rfl, hstep⟩
    clear h
    induction n with
    | zero =>
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      refine Relation.ReflTransGen.head (hstep 0) ?_
      exact ih (fun i ↦ p i.succ) fun i ↦ hstep i.succ

/-- Induction principle forward along directed edges of a connected graph. -/
theorem IsConnected.induction_to {W : WeightedDigraph X} (hconn : W.IsConnected)
    {P : X → Prop} {x₀ : X} (hx₀ : P x₀)
    (hstep : ∀ {x y : X}, 0 < W.b x y → P x → P y) (z : X) : P z := by
  rw [isConnected_def] at hconn
  have hxz := hconn x₀ z
  induction hxz with
  | refl => exact hx₀
  | tail _ hxy ih => exact hstep hxy ih

/-- On a connected graph with at least two vertices, every ordered pair of vertices is joined by a
positive-length directed path (`Relation.TransGen`). -/
theorem IsConnected.transGen_of_nontrivial {W : WeightedDigraph X} (hconn : W.IsConnected)
    [Nontrivial X] (x z : X) :
    Relation.TransGen (fun u v ↦ 0 < W.b u v) x z := by
  rw [isConnected_def] at hconn
  by_cases hxz : x = z
  · subst hxz
    obtain ⟨y, hy⟩ := exists_ne x
    have hxy : Relation.TransGen (fun u v ↦ 0 < W.b u v) x y :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp (hconn x y)).resolve_left hy
    have hyx : Relation.TransGen (fun u v ↦ 0 < W.b u v) y x :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp (hconn y x)).resolve_left hy.symm
    exact hxy.trans hyx
  · exact (Relation.reflTransGen_iff_eq_or_transGen.mp (hconn x z)).resolve_left (Ne.symm hxz)

@[simp]
theorem isConnected_withPotential (W : WeightedDigraph X) (c' : X → ℝ) :
    (W.withPotential c').IsConnected ↔ W.IsConnected := by
  simp [isConnected_def]

@[simp]
theorem isConnected_subPotential (W : WeightedDigraph X) (l : ℝ) :
    (W.subPotential l).IsConnected ↔ W.IsConnected := by
  simp [isConnected_def]

@[simp]
theorem isConnected_offDiag (W : WeightedDigraph X) :
    W.offDiag.IsConnected ↔ W.IsConnected := by
  rw [isConnected_def, isConnected_def]
  constructor
  · intro h x z
    have hxz := h x z
    induction hxz using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head u v huv _ ih =>
      by_cases heq : u = v
      · subst heq
        simp at huv
      · refine Relation.ReflTransGen.head ?_ ih
        simpa [offDiag_b_of_ne W heq] using huv
  · intro h x z
    have hxz := h x z
    induction hxz using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a c hac _ ih =>
      by_cases heq : a = c
      · subst heq
        exact ih
      · refine Relation.ReflTransGen.head ?_ ih
        simpa [offDiag_b_of_ne W heq] using hac

section Schrodinger

/-- Domain of the discrete Schrödinger operator `H_{b, c}`: functions `f : X → ℝ` such that
`∑' y, W.b x y * |f y|` is summable at every vertex `x : X`. -/
def schrodingerDom (W : WeightedDigraph X) : Set (X → ℝ) :=
  {f | ∀ x, Summable (fun y ↦ W.b x y * |f y|)}

@[simp, grind =]
theorem mem_schrodingerDom_iff (W : WeightedDigraph X) {f : X → ℝ} :
    f ∈ W.schrodingerDom ↔ ∀ x, Summable (fun y ↦ W.b x y * |f y|) := Iff.rfl

theorem summable_b_mul_of_mem_schrodingerDom (W : WeightedDigraph X) {f : X → ℝ}
    (hf : f ∈ W.schrodingerDom) (x : X) :
    Summable (fun y ↦ W.b x y * f y) := by
  refine Summable.of_norm ?_
  simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W.b_nonneg x _)] using hf x

theorem summable_b_mul_sub_of_mem_schrodingerDom (W : WeightedDigraph X) {f : X → ℝ}
    (hf : f ∈ W.schrodingerDom) (x : X) :
    Summable (fun y ↦ W.b x y * (f x - f y)) := by
  have h1 : Summable (fun y ↦ W.b x y * f x) := (W.b_summable x).mul_right (f x)
  have h2 : Summable (fun y ↦ W.b x y * f y) := W.summable_b_mul_of_mem_schrodingerDom hf x
  simpa [mul_sub] using h1.sub h2

theorem zero_mem_schrodingerDom (W : WeightedDigraph X) :
    (0 : X → ℝ) ∈ W.schrodingerDom := fun _ ↦ by simp [summable_zero]

theorem add_mem_schrodingerDom (W : WeightedDigraph X) {f g : X → ℝ}
    (hf : f ∈ W.schrodingerDom) (hg : g ∈ W.schrodingerDom) :
    f + g ∈ W.schrodingerDom := by
  intro x
  refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (W.b_nonneg x y) (abs_nonneg _))
    (fun y ↦ ?_) ((hf x).add (hg x))
  calc
    W.b x y * |f y + g y| ≤ W.b x y * (|f y| + |g y|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (W.b_nonneg x y)
    _ = W.b x y * |f y| + W.b x y * |g y| := mul_add _ _ _

theorem neg_mem_schrodingerDom (W : WeightedDigraph X) {f : X → ℝ}
    (hf : f ∈ W.schrodingerDom) :
    -f ∈ W.schrodingerDom := fun x ↦ by simpa [abs_neg] using hf x

theorem sub_mem_schrodingerDom (W : WeightedDigraph X) {f g : X → ℝ}
    (hf : f ∈ W.schrodingerDom) (hg : g ∈ W.schrodingerDom) :
    f - g ∈ W.schrodingerDom := by
  rw [sub_eq_add_neg]
  exact W.add_mem_schrodingerDom hf (W.neg_mem_schrodingerDom hg)

theorem smul_mem_schrodingerDom (W : WeightedDigraph X) (a : ℝ) {f : X → ℝ}
    (hf : f ∈ W.schrodingerDom) :
    a • f ∈ W.schrodingerDom := by
  intro x
  have hfun : (fun y ↦ W.b x y * |a * f y|) = fun y ↦ |a| * (W.b x y * |f y|) := by
    ext y
    rw [abs_mul]
    ring
  rw [Pi.smul_def]
  simp only [smul_eq_mul]
  rw [hfun]
  exact (hf x).mul_left |a|

theorem const_mem_schrodingerDom (W : WeightedDigraph X) (a : ℝ) :
    (fun _ : X ↦ a) ∈ W.schrodingerDom := fun x ↦ (W.b_summable x).mul_right |a|

theorem mem_schrodingerDom_of_bdd (W : WeightedDigraph X) {f : X → ℝ} {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) :
    f ∈ W.schrodingerDom := by
  intro x
  have hM : 0 ≤ max M 0 := le_max_right M 0
  refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (W.b_nonneg x y) (abs_nonneg _))
    (fun y ↦ mul_le_mul_of_nonneg_left ((hf y).trans (le_max_left M 0)) (W.b_nonneg x y))
    ((W.b_summable x).mul_right (max M 0))

theorem indicator_singleton_mem_schrodingerDom (W : WeightedDigraph X) (z : X) (a : ℝ) :
    Set.indicator {z} (fun _ ↦ a) ∈ W.schrodingerDom := by
  refine W.mem_schrodingerDom_of_bdd (M := |a|) fun y ↦ ?_
  classical
  by_cases hy : y = z <;> simp [hy]

/-- On a locally finite graph, every real-valued function belongs to `Dom(H)`. -/
theorem mem_schrodingerDom_of_isLocallyFinite (W : WeightedDigraph X)
    (hLF : W.IsLocallyFinite) (f : X → ℝ) :
    f ∈ W.schrodingerDom := by
  intro x
  refine summable_of_ne_finset_zero (s := (hLF x).toFinset) fun y hy ↦ ?_
  have hnot : ¬ 0 < W.b x y := by simpa using hy
  have hb0 : W.b x y = 0 := le_antisymm (le_of_not_gt hnot) (W.b_nonneg x y)
  simp [hb0]

/-- The domain of `H_{b, c}` as an `ℝ`-submodule of `X → ℝ`. -/
def schrodingerDomSubmodule (W : WeightedDigraph X) : Submodule ℝ (X → ℝ) where
  carrier := W.schrodingerDom
  zero_mem' := W.zero_mem_schrodingerDom
  add_mem' := W.add_mem_schrodingerDom
  smul_mem' a _ hf := W.smul_mem_schrodingerDom a hf

@[simp]
theorem mem_schrodingerDomSubmodule (W : WeightedDigraph X) {f : X → ℝ} :
    f ∈ W.schrodingerDomSubmodule ↔ f ∈ W.schrodingerDom := Iff.rfl

@[simp]
theorem schrodingerDom_withPotential (W : WeightedDigraph X) (c' : X → ℝ) :
    (W.withPotential c').schrodingerDom = W.schrodingerDom := by
  ext f
  simp

@[simp]
theorem schrodingerDom_subPotential (W : WeightedDigraph X) (l : ℝ) :
    (W.subPotential l).schrodingerDom = W.schrodingerDom := by
  ext f
  simp

@[simp]
theorem schrodingerDom_offDiag (W : WeightedDigraph X) :
    W.offDiag.schrodingerDom = W.schrodingerDom := by
  ext f
  simp only [mem_schrodingerDom_iff]
  constructor
  · intro hf x
    classical
    have hle : ∀ y, W.b x y * |f y| ≤
        W.offDiag.b x y * |f y| + (if y = x then W.b x x * |f x| else 0) := by
      intro y
      by_cases hy : y = x
      · subst hy
        simp
      · simp [hy, W.offDiag_b_of_ne (Ne.symm hy)]
    have hite : Summable (fun y ↦ if y = x then W.b x x * |f x| else 0) :=
      summable_of_ne_finset_zero (s := {x}) fun y hy ↦ by
        simp only [Finset.mem_singleton] at hy
        simp [hy]
    exact Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (W.b_nonneg x y) (abs_nonneg _))
      hle ((hf x).add hite)
  · intro hf x
    refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (W.offDiag.b_nonneg x y) (abs_nonneg _))
      (fun y ↦ ?_) (hf x)
    by_cases hy : x = y
    · subst hy
      simp [mul_nonneg (W.b_nonneg x x) (abs_nonneg _)]
    · simp [W.offDiag_b_of_ne hy]

/-- Discrete Schrödinger operator `H_{b, c} f(x) = (∑' y, b x y * (f x - f y)) + c x * f x`. -/
noncomputable def schrodingerOp (W : WeightedDigraph X) (f : X → ℝ) (x : X) : ℝ :=
  (∑' y, W.b x y * (f x - f y)) + W.c x * f x

theorem schrodingerOp_def (W : WeightedDigraph X) (f : X → ℝ) :
    W.schrodingerOp f = fun x ↦ (∑' y, W.b x y * (f x - f y)) + W.c x * f x := by rfl

@[simp]
theorem schrodingerOp_apply (W : WeightedDigraph X) (f : X → ℝ) (x : X) :
    W.schrodingerOp f x = (∑' y, W.b x y * (f x - f y)) + W.c x * f x := by rfl

theorem schrodingerOp_eq_deg_mul_sub_tsum (W : WeightedDigraph X) {f : X → ℝ}
    (hf : f ∈ W.schrodingerDom) (x : X) :
    W.schrodingerOp f x = W.deg x * f x - ∑' y, W.b x y * f y := by
  have h1 : Summable (fun y ↦ W.b x y * f x) := (W.b_summable x).mul_right (f x)
  have h2 : Summable (fun y ↦ W.b x y * f y) := W.summable_b_mul_of_mem_schrodingerDom hf x
  have hsub : (fun y ↦ W.b x y * (f x - f y)) = fun y ↦ W.b x y * f x - W.b x y * f y := by
    ext y
    ring
  rw [schrodingerOp_apply, hsub, h1.tsum_sub h2, tsum_mul_right, deg_def]
  ring

/-- Whenever outgoing edge weights from `x` vanish outside a finite set `s`, `H_{b, c} f(x)`
reduces to a finite sum over `s`. -/
theorem schrodingerOp_eq_sum_of_zero_off (W : WeightedDigraph X) {x : X} {s : Finset X}
    (hs : ∀ y ∉ s, W.b x y = 0) (f : X → ℝ) :
    W.schrodingerOp f x =
      (∑ y ∈ s, W.b x y * (f x - f y)) + W.c x * f x := by
  rw [schrodingerOp_apply, tsum_eq_sum (s := s)]
  intro y hy
  simp [hs y hy]

/-- On a locally finite graph, `H_{b, c} : (X → ℝ) → (X → ℝ)` is continuous with respect to the
product topology. -/
theorem continuous_schrodingerOp_of_isLocallyFinite (W : WeightedDigraph X)
    (hLF : W.IsLocallyFinite) :
    Continuous W.schrodingerOp := by
  classical
  refine continuous_pi fun x ↦ ?_
  let s : Finset X := (hLF x).toFinset
  have hs : ∀ y ∉ s, W.b x y = 0 := by
    intro y hy
    have hnot : ¬ 0 < W.b x y := by simpa [s] using hy
    exact le_antisymm (le_of_not_gt hnot) (W.b_nonneg x y)
  have hfun : (fun f : X → ℝ ↦ W.schrodingerOp f x) =
      fun f ↦ (∑ y ∈ s, W.b x y * (f x - f y)) + W.c x * f x :=
    funext fun f ↦ W.schrodingerOp_eq_sum_of_zero_off hs f
  rw [hfun]
  have hsum_cont : Continuous (fun f : X → ℝ ↦ ∑ y ∈ s, W.b x y * (f x - f y)) := by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert y t hyt ih =>
      have heq : (fun f : X → ℝ ↦ ∑ z ∈ insert y t, W.b x z * (f x - f z)) =
          fun f ↦ W.b x y * (f x - f y) + ∑ z ∈ t, W.b x z * (f x - f z) :=
        funext fun _ ↦ Finset.sum_insert hyt
      rw [heq]
      exact (continuous_const.mul ((continuous_apply x).sub (continuous_apply y))).add ih
  exact hsum_cont.add (continuous_const.mul (continuous_apply x))

theorem schrodingerOp_add (W : WeightedDigraph X) {f g : X → ℝ}
    (hf : f ∈ W.schrodingerDom) (hg : g ∈ W.schrodingerDom) :
    W.schrodingerOp (f + g) = W.schrodingerOp f + W.schrodingerOp g := by
  ext x
  have hf' := W.summable_b_mul_sub_of_mem_schrodingerDom hf x
  have hg' := W.summable_b_mul_sub_of_mem_schrodingerDom hg x
  have hsplit : (fun y ↦ W.b x y * ((f + g) x - (f + g) y)) =
      fun y ↦ W.b x y * (f x - f y) + W.b x y * (g x - g y) := by
    ext y
    simp only [Pi.add_apply]
    ring
  rw [Pi.add_apply, schrodingerOp_apply, schrodingerOp_apply, schrodingerOp_apply, hsplit,
    hf'.tsum_add hg']
  simp only [Pi.add_apply]
  ring

theorem schrodingerOp_smul (W : WeightedDigraph X) (a : ℝ) (f : X → ℝ) :
    W.schrodingerOp (a • f) = a • W.schrodingerOp f := by
  ext x
  have hsplit : (fun y ↦ W.b x y * ((a • f) x - (a • f) y)) =
      fun y ↦ a * (W.b x y * (f x - f y)) := by
    ext y
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [Pi.smul_apply, smul_eq_mul, schrodingerOp_apply, schrodingerOp_apply, hsplit, tsum_mul_left]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem schrodingerOp_neg (W : WeightedDigraph X) (f : X → ℝ) :
    W.schrodingerOp (-f) = -W.schrodingerOp f := by
  simpa using W.schrodingerOp_smul (-1) f

theorem schrodingerOp_sub (W : WeightedDigraph X) {f g : X → ℝ}
    (hf : f ∈ W.schrodingerDom) (hg : g ∈ W.schrodingerDom) :
    W.schrodingerOp (f - g) = W.schrodingerOp f - W.schrodingerOp g := by
  rw [sub_eq_add_neg, W.schrodingerOp_add hf (W.neg_mem_schrodingerDom hg),
    W.schrodingerOp_neg, sub_eq_add_neg]

@[simp]
theorem schrodingerOp_zero (W : WeightedDigraph X) :
    W.schrodingerOp 0 = 0 := by
  ext x
  simp

@[simp]
theorem schrodingerOp_const (W : WeightedDigraph X) (a : ℝ) :
    W.schrodingerOp (fun _ ↦ a) = fun x ↦ a * W.c x := by
  ext x
  simp [mul_comm]

theorem schrodingerOp_subPotential (W : WeightedDigraph X) (l : ℝ) (f : X → ℝ) :
    (W.subPotential l).schrodingerOp f = W.schrodingerOp f - l • f := by
  ext x
  simp only [schrodingerOp_apply, subPotential_b, subPotential_c, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

@[simp]
theorem schrodingerOp_offDiag (W : WeightedDigraph X) (f : X → ℝ) :
    W.offDiag.schrodingerOp f = W.schrodingerOp f := by
  ext x
  have hfun : (fun y ↦ W.offDiag.b x y * (f x - f y)) = fun y ↦ W.b x y * (f x - f y) := by
    ext y
    by_cases hy : x = y
    · subst hy
      simp
    · simp [W.offDiag_b_of_ne hy]
  rw [schrodingerOp_apply, schrodingerOp_apply, offDiag_c, hfun]

/-- Space `ℋ` of harmonic functions: `f ∈ Dom(H)` satisfying `H f = 0`. -/
def harmonicSet (W : WeightedDigraph X) : Set (X → ℝ) :=
  {f ∈ W.schrodingerDom | ∀ x, W.schrodingerOp f x = 0}

@[simp]
theorem mem_harmonicSet_iff (W : WeightedDigraph X) {f : X → ℝ} :
    f ∈ W.harmonicSet ↔ f ∈ W.schrodingerDom ∧ ∀ x, W.schrodingerOp f x = 0 := Iff.rfl

theorem mem_harmonicSet_iff_tsum_eq (W : WeightedDigraph X) {f : X → ℝ} :
    f ∈ W.harmonicSet ↔
      f ∈ W.schrodingerDom ∧ ∀ x, ∑' y, W.b x y * f y = W.deg x * f x := by
  rw [mem_harmonicSet_iff]
  refine and_congr_right fun hf ↦ forall_congr' fun x ↦ ?_
  rw [W.schrodingerOp_eq_deg_mul_sub_tsum hf x, sub_eq_zero, eq_comm]

theorem zero_mem_harmonicSet (W : WeightedDigraph X) :
    (0 : X → ℝ) ∈ W.harmonicSet :=
  ⟨W.zero_mem_schrodingerDom, fun _ ↦ by simp⟩

theorem add_mem_harmonicSet (W : WeightedDigraph X) {f g : X → ℝ}
    (hf : f ∈ W.harmonicSet) (hg : g ∈ W.harmonicSet) :
    f + g ∈ W.harmonicSet :=
  ⟨W.add_mem_schrodingerDom hf.1 hg.1, fun x ↦ by
    rw [W.schrodingerOp_add hf.1 hg.1, Pi.add_apply, hf.2 x, hg.2 x, add_zero]⟩

theorem smul_mem_harmonicSet (W : WeightedDigraph X) (a : ℝ) {f : X → ℝ}
    (hf : f ∈ W.harmonicSet) :
    a • f ∈ W.harmonicSet :=
  ⟨W.smul_mem_schrodingerDom a hf.1, fun x ↦ by
    rw [W.schrodingerOp_smul, Pi.smul_apply, smul_eq_mul, hf.2 x, mul_zero]⟩

theorem neg_mem_harmonicSet (W : WeightedDigraph X) {f : X → ℝ}
    (hf : f ∈ W.harmonicSet) :
    -f ∈ W.harmonicSet :=
  ⟨W.neg_mem_schrodingerDom hf.1, fun x ↦ by
    rw [W.schrodingerOp_neg, Pi.neg_apply, hf.2 x, neg_zero]⟩

theorem sub_mem_harmonicSet (W : WeightedDigraph X) {f g : X → ℝ}
    (hf : f ∈ W.harmonicSet) (hg : g ∈ W.harmonicSet) :
    f - g ∈ W.harmonicSet :=
  ⟨W.sub_mem_schrodingerDom hf.1 hg.1, fun x ↦ by
    rw [W.schrodingerOp_sub hf.1 hg.1, Pi.sub_apply, hf.2 x, hg.2 x, sub_zero]⟩

theorem convex_harmonicSet (W : WeightedDigraph X) : Convex ℝ W.harmonicSet := by
  intro f hf g hg a b _ _ _
  exact W.add_mem_harmonicSet (W.smul_mem_harmonicSet a hf) (W.smul_mem_harmonicSet b hg)

/-- On a locally finite graph, the subspace `ℋ` of harmonic functions is closed in `X → ℝ`. -/
theorem isClosed_harmonicSet_of_isLocallyFinite (W : WeightedDigraph X)
    (hLF : W.IsLocallyFinite) :
    IsClosed W.harmonicSet := by
  have heq : W.harmonicSet = ⋂ x : X, {f : X → ℝ | W.schrodingerOp f x = 0} := by
    ext f
    simp [W.mem_schrodingerDom_of_isLocallyFinite hLF f]
  rw [heq]
  exact isClosed_iInter fun x ↦
    isClosed_eq ((continuous_apply x).comp (W.continuous_schrodingerOp_of_isLocallyFinite hLF))
      continuous_const

/-- Convex cone `𝒮` of superharmonic functions: `f ∈ Dom(H)` with `H f ≥ 0`. -/
def superharmonicSet (W : WeightedDigraph X) : Set (X → ℝ) :=
  {f ∈ W.schrodingerDom | ∀ x, 0 ≤ W.schrodingerOp f x}

@[simp]
theorem mem_superharmonicSet_iff (W : WeightedDigraph X) {f : X → ℝ} :
    f ∈ W.superharmonicSet ↔ f ∈ W.schrodingerDom ∧ ∀ x, 0 ≤ W.schrodingerOp f x := Iff.rfl

theorem mem_superharmonicSet_iff_tsum_le (W : WeightedDigraph X) {f : X → ℝ} :
    f ∈ W.superharmonicSet ↔
      f ∈ W.schrodingerDom ∧ ∀ x, ∑' y, W.b x y * f y ≤ W.deg x * f x := by
  rw [mem_superharmonicSet_iff]
  refine and_congr_right fun hf ↦ forall_congr' fun x ↦ ?_
  rw [W.schrodingerOp_eq_deg_mul_sub_tsum hf x, sub_nonneg]

theorem harmonicSet_subset_superharmonicSet (W : WeightedDigraph X) :
    W.harmonicSet ⊆ W.superharmonicSet := fun _ hf ↦ ⟨hf.1, fun x ↦ (hf.2 x).ge⟩

theorem zero_mem_superharmonicSet (W : WeightedDigraph X) :
    (0 : X → ℝ) ∈ W.superharmonicSet :=
  W.harmonicSet_subset_superharmonicSet W.zero_mem_harmonicSet

theorem add_mem_superharmonicSet (W : WeightedDigraph X) {f g : X → ℝ}
    (hf : f ∈ W.superharmonicSet) (hg : g ∈ W.superharmonicSet) :
    f + g ∈ W.superharmonicSet :=
  ⟨W.add_mem_schrodingerDom hf.1 hg.1, fun x ↦ by
    rw [W.schrodingerOp_add hf.1 hg.1, Pi.add_apply]
    exact add_nonneg (hf.2 x) (hg.2 x)⟩

theorem smul_mem_superharmonicSet (W : WeightedDigraph X) {a : ℝ} (ha : 0 ≤ a) {f : X → ℝ}
    (hf : f ∈ W.superharmonicSet) :
    a • f ∈ W.superharmonicSet :=
  ⟨W.smul_mem_schrodingerDom a hf.1, fun x ↦ by
    rw [W.schrodingerOp_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg ha (hf.2 x)⟩

theorem convex_superharmonicSet (W : WeightedDigraph X) : Convex ℝ W.superharmonicSet := by
  intro f hf g hg a b ha hb _
  exact W.add_mem_superharmonicSet
    (W.smul_mem_superharmonicSet ha hf) (W.smul_mem_superharmonicSet hb hg)

/-- Subharmonicity: `f` is subharmonic when `-f` belongs to `W.superharmonicSet`. -/
def IsSubharmonic (W : WeightedDigraph X) (f : X → ℝ) : Prop :=
  -f ∈ W.superharmonicSet

theorem isSubharmonic_def (W : WeightedDigraph X) {f : X → ℝ} :
    W.IsSubharmonic f ↔ -f ∈ W.superharmonicSet := Iff.rfl

theorem isSubharmonic_iff (W : WeightedDigraph X) {f : X → ℝ} :
    W.IsSubharmonic f ↔ f ∈ W.schrodingerDom ∧ ∀ x, W.schrodingerOp f x ≤ 0 := by
  rw [IsSubharmonic, mem_superharmonicSet_iff]
  constructor
  · rintro ⟨hf, hle⟩
    refine ⟨by simpa using W.neg_mem_schrodingerDom hf, fun x ↦ ?_⟩
    have hx := hle x
    rwa [W.schrodingerOp_neg, Pi.neg_apply, neg_nonneg] at hx
  · rintro ⟨hf, hle⟩
    refine ⟨W.neg_mem_schrodingerDom hf, fun x ↦ ?_⟩
    rw [W.schrodingerOp_neg, Pi.neg_apply, neg_nonneg]
    exact hle x

theorem mem_harmonicSet_iff_superharmonic_and_subharmonic (W : WeightedDigraph X) {f : X → ℝ} :
    f ∈ W.harmonicSet ↔ f ∈ W.superharmonicSet ∧ W.IsSubharmonic f := by
  rw [mem_harmonicSet_iff, mem_superharmonicSet_iff, W.isSubharmonic_iff]
  exact ⟨fun ⟨hf, h0⟩ ↦ ⟨⟨hf, fun x ↦ (h0 x).ge⟩, ⟨hf, fun x ↦ (h0 x).le⟩⟩,
    fun ⟨⟨hf, hge⟩, ⟨_, hle⟩⟩ ↦ ⟨hf, fun x ↦ le_antisymm (hle x) (hge x)⟩⟩

theorem sub_mem_superharmonicSet_of_isSubharmonic (W : WeightedDigraph X) {f g : X → ℝ}
    (hf : f ∈ W.superharmonicSet) (hg : W.IsSubharmonic g) :
    f - g ∈ W.superharmonicSet := by
  rw [sub_eq_add_neg]
  exact W.add_mem_superharmonicSet hf hg

end Schrodinger

end WeightedDigraph

end WeightedDigraph

end Papers.arxiv_2305_01354
