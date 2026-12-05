module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Meszka, A. Pasotti, M. A. Pellegrini,
   "The seating couple problem in even case", arXiv:2308.16553v1,
   https://arxiv.org/abs/2308.16553v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Matching Builders, and Concatenation API

This module formalizes in Lean with standard axioms the foundational graph-theoretic and modular
definitions for the seating couple problem on complete graphs $K_v$:

- Linear distance $\ell'(u, w) = |u - w|$ and circular distance
  $\ell(u, w) = \min(|u - w|, v - |u - w|)$ on `Fin v` and `Sym2 (Fin v)`.
- Edge-length multisets `edgeLengths` ($\ell(\Gamma)$) and `edgeLinearLengths` ($\ell'(\Gamma)$)
  for subgraphs $\Gamma$ of `SimpleGraph.completeGraph (Fin v)` without decidability or fintype
  predicates on subgraph relations.
- Exponential multiplicity lists $L = \{1^{a_1}, 2^{a_2}, \dots, t^{a_t}\}$ (`multiplicityList`)
  and near $1$-factors (`IsNearOneFactor`) on $K_{2n+1}$.
- An ergonomic indexed matching constructor `subgraphOfDisjointPairs` producing matchings,
  perfect matchings on $K_{2n}$, and near $1$-factors on $K_{2n+1}$ from pairwise-disjoint endpoint
  families.
- Multiplicative unit relabeling `relabelUnit` on $K_v$ for $k$ coprime to $v$.
- Shifted subgraphs $\Gamma + k$ in $K_{\mathbb{N}}$ (`shiftSubgraphNat`), disjoint concatenation
  $F_1 \cup (F_2 + v_1)$ in $K_{v_1 + v_2}$ (`concatSubgraph`), iterated even-block concatenation
  (`concatEvenBlocks`), and concrete examples illustrating coprimality and circular-length
  non-additivity.

## Main declarations

- `Papers.«arxiv-2308.16553».linearDist`, `Papers.«arxiv-2308.16553».edgeLinearLength`
- `Papers.«arxiv-2308.16553».circDist`, `Papers.«arxiv-2308.16553».edgeLength`
- `Papers.«arxiv-2308.16553».edgeLengths`, `Papers.«arxiv-2308.16553».edgeLinearLengths`
- `Papers.«arxiv-2308.16553».multiplicityList`, `Papers.«arxiv-2308.16553».IsNearOneFactor`
- `Papers.«arxiv-2308.16553».subgraphOfDisjointPairs`
- `Papers.«arxiv-2308.16553».relabelUnitEquiv`, `Papers.«arxiv-2308.16553».relabelUnitIso`,
  `Papers.«arxiv-2308.16553».relabelUnit`
- `Papers.«arxiv-2308.16553».shiftSubgraphNat`, `Papers.«arxiv-2308.16553».concatSubgraph`,
  `Papers.«arxiv-2308.16553».concatEvenBlocks`
- `Papers.«arxiv-2308.16553».concatCounterexampleF1`,
  `Papers.«arxiv-2308.16553».concatCounterexampleF2`,
  `Papers.«arxiv-2308.16553».antipodalMatchingK4`

## Source correspondence

- Introduction (`main.tex` lines 100–111, 168–171): `circDist`, `edgeLength`, `edgeLengths`,
  `multiplicityList`, `IsNearOneFactor`, and the antipodal perfect matching example on $K_4$
  (`antipodalMatchingK4_spec`).
- Section 2 preliminaries (`main.tex` lines 214–235, Remark `\label{rem:F1+F2}` and the following
  example): `linearDist`, `edgeLinearLength`, `edgeLinearLengths`, `shiftSubgraphNat`,
  `concatSubgraph`, `isPerfectMatching_concatSubgraph`, `edgeLinearLengths_concatSubgraph`,
  `edgeLengths_concatSubgraph_of_forall_le`, and `edgeLengths_concat_ne_add_counterexample`.
-/

public section

namespace Papers.arxiv_2308_16553

/-! ### 1. Linear and Circular Edge Lengths -/

/-- The linear distance $|u - w|$ between two vertices $u, w$ of $K_v$. -/
def linearDist {v : ℕ} (u w : Fin v) : ℕ :=
  Int.natAbs ((u : ℤ) - (w : ℤ))

/-- Unfolding lemma for `linearDist`. -/
theorem linearDist_def {v : ℕ} (u w : Fin v) :
    linearDist u w = Int.natAbs ((u : ℤ) - (w : ℤ)) := by rfl

/-- The linear distance from any vertex to itself is zero. -/
@[simp, grind =]
theorem linearDist_self {v : ℕ} (u : Fin v) : linearDist u u = 0 := by
  simp [linearDist]

/-- Linear distance is symmetric in its two endpoints. -/
theorem linearDist_comm {v : ℕ} (u w : Fin v) : linearDist u w = linearDist w u := by
  rw [linearDist, linearDist, ← Int.natAbs_neg]
  ring_nf

/-- When $u \le w$, the linear distance between $u$ and $w$ is $w - u$. -/
theorem linearDist_eq_sub_of_le {v : ℕ} {u w : Fin v} (h : u.val ≤ w.val) :
    linearDist u w = w.val - u.val := by
  rw [linearDist]
  omega

/-- Linear distance vanishes if and only if the two vertices are equal. -/
@[simp, grind =]
theorem linearDist_eq_zero_iff {v : ℕ} {u w : Fin v} : linearDist u w = 0 ↔ u = w := by
  rw [linearDist, Fin.ext_iff]
  omega

/-- Linear distance is positive if and only if the two vertices are distinct. -/
@[simp, grind =]
theorem linearDist_pos_iff {v : ℕ} {u w : Fin v} : 0 < linearDist u w ↔ u ≠ w := by
  rw [pos_iff_ne_zero, ne_eq, linearDist_eq_zero_iff]

/-- Every linear distance between vertices of $K_v$ is strictly less than $v$. -/
theorem linearDist_lt {v : ℕ} (u w : Fin v) : linearDist u w < v := by
  have hu := u.isLt
  have hw := w.isLt
  rw [linearDist]
  omega

/-- The linear length $\ell'(e) = |u - w|$ of an unordered vertex pair $e \in \mathrm{Sym}^2(V)$. -/
def edgeLinearLength {v : ℕ} : Sym2 (Fin v) → ℕ :=
  Sym2.lift ⟨linearDist, linearDist_comm⟩

/-- Unfolding lemma for `edgeLinearLength`. -/
theorem edgeLinearLength_def {v : ℕ} :
    (edgeLinearLength : Sym2 (Fin v) → ℕ) = Sym2.lift ⟨linearDist, linearDist_comm⟩ := by rfl

/-- Evaluating `edgeLinearLength` on an unordered pair $s(u, w)$ gives `linearDist u w`. -/
@[simp, grind =]
theorem edgeLinearLength_mk {v : ℕ} (u w : Fin v) :
    edgeLinearLength s(u, w) = linearDist u w := by rfl

/-- The circular distance $\min(|u - w|, v - |u - w|)$ between two vertices $u, w$ of $K_v$. -/
def circDist {v : ℕ} (u w : Fin v) : ℕ :=
  min (linearDist u w) (v - linearDist u w)

/-- Unfolding lemma for `circDist`. -/
theorem circDist_def {v : ℕ} (u w : Fin v) :
    circDist u w = min (linearDist u w) (v - linearDist u w) := by rfl

/-- The circular distance is the minimum of `linearDist u w` and `v - linearDist u w`. -/
theorem circDist_eq_min {v : ℕ} (u w : Fin v) :
    circDist u w = min (linearDist u w) (v - linearDist u w) := by rfl

/-- The circular distance from any vertex to itself is zero. -/
@[simp, grind =]
theorem circDist_self {v : ℕ} (u : Fin v) : circDist u u = 0 := by
  simp [circDist]

/-- Circular distance is symmetric in its two endpoints. -/
theorem circDist_comm {v : ℕ} (u w : Fin v) : circDist u w = circDist w u := by
  simp [circDist, linearDist_comm u w]

/-- Whenever $\ell'(u, w) \le \lfloor v / 2 \rfloor$, circular and linear distances coincide. -/
theorem circDist_eq_linearDist_of_le {v : ℕ} {u w : Fin v} (h : linearDist u w ≤ v / 2) :
    circDist u w = linearDist u w := by
  rw [circDist]
  omega

/-- Circular distance vanishes if and only if the two vertices are equal. -/
@[simp, grind =]
theorem circDist_eq_zero_iff {v : ℕ} {u w : Fin v} : circDist u w = 0 ↔ u = w := by
  have hlt := linearDist_lt u w
  rw [circDist, Fin.ext_iff, linearDist]
  omega

/-- Circular distance is positive if and only if the two vertices are distinct. -/
@[simp, grind =]
theorem circDist_pos_iff {v : ℕ} {u w : Fin v} : 0 < circDist u w ↔ u ≠ w := by
  rw [pos_iff_ne_zero, ne_eq, circDist_eq_zero_iff]

/-- Every circular distance on $K_v$ is bounded above by $\lfloor v / 2 \rfloor$. -/
theorem circDist_le_half {v : ℕ} (u w : Fin v) : circDist u w ≤ v / 2 := by
  rw [circDist]
  omega

/-- For even $v$, the circular distance between $u$ and $w$ is odd if and only if $u$ and $w$
have opposite parities. -/
theorem odd_circDist_iff {v : ℕ} (hv : Even v) (u w : Fin v) :
    Odd (circDist u w) ↔ (Odd u.val ↔ ¬ Odd w.val) := by
  rcases hv with ⟨m, rfl⟩
  have hu := u.isLt
  have hw := w.isLt
  simp only [Nat.odd_iff, circDist, linearDist]
  omega

/-- For even $v$, the circular distance between $u$ and $w$ is even if and only if $u$ and $w$
have the same parity. -/
theorem even_circDist_iff {v : ℕ} (hv : Even v) (u w : Fin v) :
    Even (circDist u w) ↔ (Even u.val ↔ Even w.val) := by
  rcases hv with ⟨m, rfl⟩
  have hu := u.isLt
  have hw := w.isLt
  simp only [Nat.even_iff, circDist, linearDist]
  omega

/-- Stepping by $x \le \lfloor v / 2 \rfloor$ modulo $v$ produces circular distance $x$. -/
theorem circDist_mod_add {v : ℕ} (a : ℕ) {x : ℕ} (hx : x ≤ v / 2)
    {h₁ : a % v < v} {h₂ : (a + x) % v < v} :
    circDist ⟨a % v, h₁⟩ ⟨(a + x) % v, h₂⟩ = x := by
  rw [circDist, linearDist]
  simp only
  by_cases hsum : a % v + x < v
  · have hval : (a + x) % v = a % v + x := by
      rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hsum]
    rw [hval]
    omega
  · have hlt : a % v + x - v < v := by omega
    have hval : (a + x) % v = a % v + x - v := by
      rw [← Nat.mod_add_mod]
      conv_lhs => rw [show a % v + x = (a % v + x - v) + v by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [hval]
    omega

/-- In `ZMod v`, the difference of two vertices equals $\pm \ell(u, w)$. -/
theorem zmod_sub_eq_or_neg_of_circDist {v : ℕ} (u w : Fin v) :
    (u.val : ZMod v) - (w.val : ZMod v) = (circDist u w : ZMod v) ∨
      (w.val : ZMod v) - (u.val : ZMod v) = (circDist u w : ZMod v) := by
  have hu := u.isLt
  have hw := w.isLt
  have hmin : circDist u w = linearDist u w ∨ circDist u w = v - linearDist u w := by
    rw [circDist]
    exact min_choice _ _
  by_cases hle : u.val ≤ w.val
  · have hlin : linearDist u w = w.val - u.val := linearDist_eq_sub_of_le hle
    rcases hmin with hc | hc
    · right
      rw [hc, hlin, sub_eq_iff_eq_add', ← Nat.cast_add]
      exact congrArg Nat.cast (by omega)
    · left
      rw [hc, hlin, sub_eq_iff_eq_add']
      have heq : u.val + v = w.val + (v - (w.val - u.val)) := by omega
      have hcast : ((u.val + v : ℕ) : ZMod v) = ((w.val + (v - (w.val - u.val)) : ℕ) : ZMod v) :=
        congrArg Nat.cast heq
      simpa [Nat.cast_add, ZMod.natCast_self] using hcast
  · push Not at hle
    have hlin : linearDist u w = u.val - w.val := by
      rw [linearDist_comm, linearDist_eq_sub_of_le hle.le]
    rcases hmin with hc | hc
    · left
      rw [hc, hlin, sub_eq_iff_eq_add', ← Nat.cast_add]
      exact congrArg Nat.cast (by omega)
    · right
      rw [hc, hlin, sub_eq_iff_eq_add']
      have heq : w.val + v = u.val + (v - (u.val - w.val)) := by omega
      have hcast : ((w.val + v : ℕ) : ZMod v) = ((u.val + (v - (u.val - w.val)) : ℕ) : ZMod v) :=
        congrArg Nat.cast heq
      simpa [Nat.cast_add, ZMod.natCast_self] using hcast

/-- Signed `ZMod v` characterization of circular distance: for $d \le \lfloor v / 2 \rfloor$,
$\ell(u, w) = d$ if and only if $u - w \equiv \pm d \pmod{v}$. -/
theorem circDist_eq_iff_zmod_sub {v : ℕ} (u w : Fin v) {d : ℕ} (hd : d ≤ v / 2) :
    circDist u w = d ↔
      ((u.val : ZMod v) - (w.val : ZMod v) = (d : ZMod v) ∨
        (w.val : ZMod v) - (u.val : ZMod v) = (d : ZMod v)) := by
  refine ⟨fun h ↦ h ▸ zmod_sub_eq_or_neg_of_circDist u w, fun h ↦ ?_⟩
  have hv : 0 < v := Nat.pos_of_ne_zero (by have := u.isLt; omega)
  rcases h with h | h
  · have hcast : ((u.val : ℕ) : ZMod v) = ((w.val + d : ℕ) : ZMod v) := by
      rw [Nat.cast_add, ← sub_eq_iff_eq_add']
      exact h
    have hmod : u.val % v = (w.val + d) % v := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    have hu_eq : u = ⟨(w.val + d) % v, Nat.mod_lt _ hv⟩ := by
      ext
      simpa [Nat.mod_eq_of_lt u.isLt] using hmod
    have hw_eq : w = ⟨w.val % v, Nat.mod_lt _ hv⟩ := by
      ext
      simp [Nat.mod_eq_of_lt w.isLt]
    exact (congrArg₂ circDist hu_eq hw_eq).trans
      ((circDist_comm _ _).trans (circDist_mod_add w.val hd))
  · have hcast : ((w.val : ℕ) : ZMod v) = ((u.val + d : ℕ) : ZMod v) := by
      rw [Nat.cast_add, ← sub_eq_iff_eq_add']
      exact h
    have hmod : w.val % v = (u.val + d) % v := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    have hw_eq : w = ⟨(u.val + d) % v, Nat.mod_lt _ hv⟩ := by
      ext
      simpa [Nat.mod_eq_of_lt w.isLt] using hmod
    have hu_eq : u = ⟨u.val % v, Nat.mod_lt _ hv⟩ := by
      ext
      simp [Nat.mod_eq_of_lt u.isLt]
    exact (congrArg₂ circDist hu_eq hw_eq).trans (circDist_mod_add u.val hd)

/-- The circular length $\ell(e) = \min(|u - w|, v - |u - w|)$ of an unordered vertex pair
$e \in \mathrm{Sym}^2(V)$. -/
def edgeLength {v : ℕ} : Sym2 (Fin v) → ℕ :=
  Sym2.lift ⟨circDist, circDist_comm⟩

/-- Unfolding lemma for `edgeLength`. -/
theorem edgeLength_def {v : ℕ} :
    (edgeLength : Sym2 (Fin v) → ℕ) = Sym2.lift ⟨circDist, circDist_comm⟩ := by rfl

/-- Evaluating `edgeLength` on an unordered pair $s(u, w)$ gives `circDist u w`. -/
@[simp, grind =]
theorem edgeLength_mk {v : ℕ} (u w : Fin v) : edgeLength s(u, w) = circDist u w := by rfl

/-! ### 2. Subgraph Edge-Length Multisets, Multiplicity Lists, and Near 1-Factors -/

/-- The multiset $\ell(\Gamma)$ of circular edge lengths of a subgraph $\Gamma$ of $K_v$. -/
noncomputable def edgeLengths {v : ℕ}
    (Γ : (SimpleGraph.completeGraph (Fin v)).Subgraph) : Multiset ℕ :=
  (Set.toFinite Γ.edgeSet).toFinset.val.map edgeLength

/-- Unfolding lemma for `edgeLengths`. -/
theorem edgeLengths_def {v : ℕ} (Γ : (SimpleGraph.completeGraph (Fin v)).Subgraph) :
    edgeLengths Γ = (Set.toFinite Γ.edgeSet).toFinset.val.map edgeLength := by rfl

/-- The multiset $\ell'(\Gamma)$ of linear edge lengths of a subgraph $\Gamma$ of $K_v$. -/
noncomputable def edgeLinearLengths {v : ℕ}
    (Γ : (SimpleGraph.completeGraph (Fin v)).Subgraph) : Multiset ℕ :=
  (Set.toFinite Γ.edgeSet).toFinset.val.map edgeLinearLength

/-- Unfolding lemma for `edgeLinearLengths`. -/
theorem edgeLinearLengths_def {v : ℕ} (Γ : (SimpleGraph.completeGraph (Fin v)).Subgraph) :
    edgeLinearLengths Γ = (Set.toFinite Γ.edgeSet).toFinset.val.map edgeLinearLength := by rfl

/-- The empty subgraph has empty circular edge-length multiset. -/
@[simp, grind =]
theorem edgeLengths_bot {v : ℕ} :
    edgeLengths (⊥ : (SimpleGraph.completeGraph (Fin v)).Subgraph) = 0 := by
  simp [edgeLengths]

/-- The empty subgraph has empty linear edge-length multiset. -/
@[simp, grind =]
theorem edgeLinearLengths_bot {v : ℕ} :
    edgeLinearLengths (⊥ : (SimpleGraph.completeGraph (Fin v)).Subgraph) = 0 := by
  simp [edgeLinearLengths]

/-- A single-edge subgraph of $K_v$ has circular edge-length multiset $\{\ell(u, w)\}$. -/
@[simp]
theorem edgeLengths_subgraphOfAdj {v : ℕ} {u w : Fin v}
    (h : (SimpleGraph.completeGraph (Fin v)).Adj u w) :
    edgeLengths ((SimpleGraph.completeGraph (Fin v)).subgraphOfAdj h) = {circDist u w} := by
  simp [edgeLengths]

/-- A single-edge subgraph of $K_v$ has linear edge-length multiset $\{\ell'(u, w)\}$. -/
@[simp]
theorem edgeLinearLengths_subgraphOfAdj {v : ℕ} {u w : Fin v}
    (h : (SimpleGraph.completeGraph (Fin v)).Adj u w) :
    edgeLinearLengths ((SimpleGraph.completeGraph (Fin v)).subgraphOfAdj h) =
      {linearDist u w} := by
  simp [edgeLinearLengths]

private theorem toFinset_val_union_of_disjoint {α : Type*} [Finite α]
    {s t : Set α} (h : Disjoint s t) :
    (Set.toFinite (s ∪ t)).toFinset.val =
      (Set.toFinite s).toFinset.val + (Set.toFinite t).toFinset.val := by
  classical
  have hdisj : Disjoint (Set.toFinite s).toFinset (Set.toFinite t).toFinset := by
    rw [← Finset.disjoint_coe]
    simpa using h
  have hfin : (Set.toFinite (s ∪ t)).toFinset =
      (Set.toFinite s).toFinset.disjUnion (Set.toFinite t).toFinset hdisj := by
    ext x
    simp
  rw [hfin]
  rfl

/-- Circular edge lengths add across edge-disjoint subgraph unions. -/
theorem edgeLengths_sup_of_disjoint_edgeSet {v : ℕ}
    {Γ₁ Γ₂ : (SimpleGraph.completeGraph (Fin v)).Subgraph}
    (h : Disjoint Γ₁.edgeSet Γ₂.edgeSet) :
    edgeLengths (Γ₁ ⊔ Γ₂) = edgeLengths Γ₁ + edgeLengths Γ₂ := by
  simp only [edgeLengths, SimpleGraph.Subgraph.edgeSet_sup]
  rw [toFinset_val_union_of_disjoint h, Multiset.map_add]

/-- Linear edge lengths add across edge-disjoint subgraph unions. -/
theorem edgeLinearLengths_sup_of_disjoint_edgeSet {v : ℕ}
    {Γ₁ Γ₂ : (SimpleGraph.completeGraph (Fin v)).Subgraph}
    (h : Disjoint Γ₁.edgeSet Γ₂.edgeSet) :
    edgeLinearLengths (Γ₁ ⊔ Γ₂) = edgeLinearLengths Γ₁ + edgeLinearLengths Γ₂ := by
  simp only [edgeLinearLengths, SimpleGraph.Subgraph.edgeSet_sup]
  rw [toFinset_val_union_of_disjoint h, Multiset.map_add]

/-- Circular edge lengths add across vertex-disjoint subgraph unions. -/
theorem edgeLengths_sup_of_disjoint {v : ℕ}
    {Γ₁ Γ₂ : (SimpleGraph.completeGraph (Fin v)).Subgraph}
    (h : Disjoint Γ₁ Γ₂) :
    edgeLengths (Γ₁ ⊔ Γ₂) = edgeLengths Γ₁ + edgeLengths Γ₂ :=
  edgeLengths_sup_of_disjoint_edgeSet h.edgeSet

/-- Linear edge lengths add across vertex-disjoint subgraph unions. -/
theorem edgeLinearLengths_sup_of_disjoint {v : ℕ}
    {Γ₁ Γ₂ : (SimpleGraph.completeGraph (Fin v)).Subgraph}
    (h : Disjoint Γ₁ Γ₂) :
    edgeLinearLengths (Γ₁ ⊔ Γ₂) = edgeLinearLengths Γ₁ + edgeLinearLengths Γ₂ :=
  edgeLinearLengths_sup_of_disjoint_edgeSet h.edgeSet

/-- The cardinality of `edgeLengths Γ` equals the number of edges of $\Gamma$. -/
@[simp]
theorem card_edgeLengths_eq_ncard_edgeSet {v : ℕ}
    (Γ : (SimpleGraph.completeGraph (Fin v)).Subgraph) :
    (edgeLengths Γ).card = Γ.edgeSet.ncard := by
  rw [edgeLengths, Multiset.card_map, ← Finset.card_def,
    ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

/-- The cardinality of `edgeLinearLengths Γ` equals the number of edges of $\Gamma$. -/
@[simp]
theorem card_edgeLinearLengths_eq_ncard_edgeSet {v : ℕ}
    (Γ : (SimpleGraph.completeGraph (Fin v)).Subgraph) :
    (edgeLinearLengths Γ).card = Γ.edgeSet.ncard := by
  rw [edgeLinearLengths, Multiset.card_map, ← Finset.card_def,
    ← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

/-- If every linear edge length of $\Gamma$ is at most $\lfloor v / 2 \rfloor$, then the circular
and linear edge-length multisets of $\Gamma$ coincide. -/
theorem edgeLengths_eq_edgeLinearLengths_of_forall_le {v : ℕ}
    {Γ : (SimpleGraph.completeGraph (Fin v)).Subgraph}
    (h : ∀ d ∈ edgeLinearLengths Γ, d ≤ v / 2) :
    edgeLengths Γ = edgeLinearLengths Γ := by
  rw [edgeLengths, edgeLinearLengths]
  refine Multiset.map_congr rfl fun e he ↦ ?_
  have hle : edgeLinearLength e ≤ v / 2 := h _ (Multiset.mem_map.mpr ⟨e, he, rfl⟩)
  induction e using Sym2.ind with
  | _ u w => exact circDist_eq_linearDist_of_le hle

/-- Every circular edge length appearing in `edgeLengths Γ` lies in $[1, \lfloor v / 2 \rfloor]$. -/
theorem mem_edgeLengths_bounds {v : ℕ} {Γ : (SimpleGraph.completeGraph (Fin v)).Subgraph}
    {d : ℕ} (hd : d ∈ edgeLengths Γ) : 1 ≤ d ∧ d ≤ v / 2 := by
  rw [edgeLengths, Multiset.mem_map] at hd
  rcases hd with ⟨e, he, rfl⟩
  have he' : e ∈ Γ.edgeSet := (Set.Finite.mem_toFinset _).mp he
  induction e using Sym2.ind with
  | _ u w =>
    have hadj : Γ.Adj u w := he'
    exact ⟨circDist_pos_iff.mpr hadj.ne, circDist_le_half u w⟩

/-- In any matching of $K_v$, the number of matched vertices is twice the number of edges. -/
theorem ncard_verts_of_isMatching {v : ℕ} {Γ : (SimpleGraph.completeGraph (Fin v)).Subgraph}
    (hΓ : Γ.IsMatching) : Γ.verts.ncard = 2 * Γ.edgeSet.ncard := by
  classical
  let : Fintype Γ.verts := Fintype.ofFinite Γ.verts
  let : Fintype Γ.edgeSet := Fintype.ofFinite Γ.edgeSet
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card',
    Set.toFinset_card, Set.toFinset_card]
  have hfib : ∀ e : Γ.edgeSet, (Finset.univ.filter fun x : Γ.verts ↦ hΓ.toEdge x = e).card = 2 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u w =>
      have hadj : Γ.Adj u w := he
      let u' : Γ.verts := ⟨u, hadj.fst_mem⟩
      let w' : Γ.verts := ⟨w, hadj.snd_mem⟩
      have hne : u' ≠ w' := fun h ↦ hadj.ne (congrArg Subtype.val h)
      have hset : (Finset.univ.filter fun x : Γ.verts ↦ hΓ.toEdge x = ⟨s(u, w), he⟩) =
          {u', w'} := by
        ext x
        have hpre := Set.ext_iff.mp (hΓ.toEdge_preimage_singleton hadj) x
        simpa [u', w'] using hpre
      rw [hset, Finset.card_pair hne]
  calc
    Fintype.card Γ.verts
      = ∑ e : Γ.edgeSet, (Finset.univ.filter fun x : Γ.verts ↦ hΓ.toEdge x = e).card := by
          rw [← Finset.card_univ (α := Γ.verts),
            Finset.card_eq_sum_card_fiberwise (f := hΓ.toEdge) (t := Finset.univ)
              (fun _ _ ↦ Finset.mem_univ _)]
    _ = ∑ _ : Γ.edgeSet, 2 := Finset.sum_congr rfl fun e _ ↦ hfib e
    _ = 2 * Fintype.card Γ.edgeSet := by simp [Nat.mul_comm]

/-- A subgraph of $K_{2n}$ is a perfect matching if and only if it is a matching with $n$ edges. -/
theorem isPerfectMatching_iff_isMatching_and_ncard_edgeSet {n : ℕ}
    {F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph} :
    F.IsPerfectMatching ↔ F.IsMatching ∧ F.edgeSet.ncard = n := by
  refine ⟨fun ⟨hm, hs⟩ ↦ ⟨hm, ?_⟩, fun ⟨hm, hcard⟩ ↦ ⟨hm, ?_⟩⟩
  · have hv : F.verts.ncard = 2 * n := by
      rw [hs.verts_eq_univ, Set.ncard_univ, Nat.card_fin]
    have hm' := ncard_verts_of_isMatching hm
    omega
  · rw [SimpleGraph.Subgraph.isSpanning_iff]
    refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_
    rw [Set.ncard_univ, Nat.card_fin, ncard_verts_of_isMatching hm, hcard]

/-- Any perfect matching of $K_{2n}$ has exactly $n$ edges. -/
theorem ncard_edgeSet_of_isPerfectMatching {n : ℕ}
    {F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph} (hF : F.IsPerfectMatching) :
    F.edgeSet.ncard = n :=
  (isPerfectMatching_iff_isMatching_and_ncard_edgeSet.mp hF).2

/-- Any perfect matching of $K_{2n}$ has circular edge-length multiset of size $n$. -/
theorem card_edgeLengths_of_isPerfectMatching {n : ℕ}
    {F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph} (hF : F.IsPerfectMatching) :
    (edgeLengths F).card = n := by
  rw [card_edgeLengths_eq_ncard_edgeSet, ncard_edgeSet_of_isPerfectMatching hF]

/-- Any perfect matching of $K_{2n}$ has linear edge-length multiset of size $n$. -/
theorem card_edgeLinearLengths_of_isPerfectMatching {n : ℕ}
    {F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph} (hF : F.IsPerfectMatching) :
    (edgeLinearLengths F).card = n := by
  rw [card_edgeLinearLengths_eq_ncard_edgeSet, ncard_edgeSet_of_isPerfectMatching hF]

/-- The multiset $\{1^{a_1}, 2^{a_2}, \dots, t^{a_t}\}$ containing $a_i$ copies of each
$i \in [1, t]$. -/
def multiplicityList (t : ℕ) (a : ℕ → ℕ) : Multiset ℕ :=
  (Finset.Icc 1 t).val.bind fun i ↦ Multiset.replicate (a i) i

/-- Unfolding lemma for `multiplicityList`. -/
theorem multiplicityList_def (t : ℕ) (a : ℕ → ℕ) :
    multiplicityList t a = (Finset.Icc 1 t).val.bind fun i ↦ Multiset.replicate (a i) i := by rfl

/-- Multiplicity of $x$ in `multiplicityList t a`. -/
@[simp, grind =]
theorem count_multiplicityList (t : ℕ) (a : ℕ → ℕ) (x : ℕ) :
    (multiplicityList t a).count x = if 1 ≤ x ∧ x ≤ t then a x else 0 := by
  rw [multiplicityList, Multiset.count_bind]
  change (∑ i ∈ Finset.Icc 1 t, (Multiset.replicate (a i) i).count x) = _
  simp_rw [Multiset.count_replicate]
  rw [Finset.sum_ite_eq' (Finset.Icc 1 t) x a]
  simp only [Finset.mem_Icc]

/-- Total size of `multiplicityList t a`. -/
@[simp, grind =]
theorem card_multiplicityList (t : ℕ) (a : ℕ → ℕ) :
    (multiplicityList t a).card = ∑ i ∈ Finset.Icc 1 t, a i := by
  rw [multiplicityList, Multiset.card_bind]
  simp_rw [Function.comp_def, Multiset.card_replicate]
  rfl

/-- Membership characterization for `multiplicityList t a`. -/
@[simp, grind =]
theorem mem_multiplicityList {t : ℕ} {a : ℕ → ℕ} {x : ℕ} :
    x ∈ multiplicityList t a ↔ (1 ≤ x ∧ x ≤ t) ∧ 0 < a x := by
  rw [← Multiset.count_pos, count_multiplicityList]
  split_ifs with hx <;> simp [hx]

/-- Every multiset supported on $[1, t]$ is uniquely represented as `multiplicityList t L.count`. -/
theorem eq_multiplicityList_count {L : Multiset ℕ} {t : ℕ}
    (h : ∀ x ∈ L, 1 ≤ x ∧ x ≤ t) : L = multiplicityList t L.count := by
  ext x
  rw [count_multiplicityList]
  split_ifs with hx
  · rfl
  · exact Multiset.count_eq_zero.mpr fun hmem ↦ hx (h x hmem)

/-- `multiplicityList` with identically zero multiplicities is empty. -/
@[simp]
theorem multiplicityList_zero (t : ℕ) : multiplicityList t (fun _ ↦ 0) = 0 := by
  ext x
  simp

/-- Pointwise addition of multiplicity functions corresponds to multiset sum. -/
theorem multiplicityList_add (t : ℕ) (a b : ℕ → ℕ) :
    multiplicityList t (fun i ↦ a i + b i) = multiplicityList t a + multiplicityList t b := by
  ext x
  simp only [count_multiplicityList, Multiset.count_add]
  split_ifs <;> simp

/-- A near $1$-factor of $K_{2n+1}$ is a matching consisting of $n$ pairwise-disjoint edges. -/
def IsNearOneFactor {n : ℕ}
    (F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph) : Prop :=
  F.IsMatching ∧ F.edgeSet.ncard = n

/-- Unfolding lemma for `IsNearOneFactor`. -/
theorem isNearOneFactor_def {n : ℕ}
    (F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph) :
    IsNearOneFactor F = (F.IsMatching ∧ F.edgeSet.ncard = n) := by rfl

/-- Equivalence characterization for `IsNearOneFactor`. -/
@[simp, grind =]
theorem isNearOneFactor_iff {n : ℕ}
    {F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph} :
    IsNearOneFactor F ↔ F.IsMatching ∧ F.edgeSet.ncard = n := by rfl

/-- Every near $1$-factor of $K_{2n+1}$ has circular edge-length multiset of size $n$. -/
theorem card_edgeLengths_of_isNearOneFactor {n : ℕ}
    {F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph} (hF : IsNearOneFactor F) :
    (edgeLengths F).card = n := by
  rw [card_edgeLengths_eq_ncard_edgeSet, hF.2]

/-- Every near $1$-factor of $K_{2n+1}$ covers exactly $2n$ vertices. -/
theorem ncard_verts_of_isNearOneFactor {n : ℕ}
    {F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph} (hF : IsNearOneFactor F) :
    F.verts.ncard = 2 * n := by
  rw [ncard_verts_of_isMatching hF.1, hF.2]

/-! ### 3. Indexed Matching and Near-1-Factor Constructors -/

/-- Subgraph of $K_v$ formed by an indexed family of pairwise-disjoint vertex pairs
$\{u_i, w_i\}$. -/
def subgraphOfDisjointPairs {ι : Type*} {v : ℕ} (u w : ι → Fin v)
    (hinj : Function.Injective (Sum.elim u w)) :
    (SimpleGraph.completeGraph (Fin v)).Subgraph where
  verts := Set.range u ∪ Set.range w
  Adj x y := ∃ i, s(u i, w i) = s(x, y)
  adj_sub := by
    rintro x y ⟨i, hi⟩
    have hne : u i ≠ w i := fun h ↦
      Sum.inl_ne_inr (hinj (h : Sum.elim u w (.inl i) = Sum.elim u w (.inr i)))
    intro hxy
    subst hxy
    rcases Sym2.eq_iff.mp hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hne (h1.trans h2.symm)
  edge_vert := by
    rintro x y ⟨i, hi⟩
    rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  symm := ⟨fun _ _ ⟨i, hi⟩ ↦ ⟨i, hi.trans Sym2.eq_swap⟩⟩

/-- Vertex set of `subgraphOfDisjointPairs`. -/
@[simp, grind =]
theorem verts_subgraphOfDisjointPairs {ι : Type*} {v : ℕ} (u w : ι → Fin v)
    (hinj : Function.Injective (Sum.elim u w)) :
    (subgraphOfDisjointPairs u w hinj).verts = Set.range u ∪ Set.range w := by rfl

/-- Adjacency in `subgraphOfDisjointPairs`. -/
@[simp, grind =]
theorem adj_subgraphOfDisjointPairs {ι : Type*} {v : ℕ} (u w : ι → Fin v)
    (hinj : Function.Injective (Sum.elim u w)) (x y : Fin v) :
    (subgraphOfDisjointPairs u w hinj).Adj x y ↔ ∃ i, s(u i, w i) = s(x, y) := by rfl

/-- Edge set of `subgraphOfDisjointPairs`. -/
@[simp]
theorem edgeSet_subgraphOfDisjointPairs {ι : Type*} {v : ℕ} (u w : ι → Fin v)
    (hinj : Function.Injective (Sum.elim u w)) :
    (subgraphOfDisjointPairs u w hinj).edgeSet = Set.range fun i ↦ s(u i, w i) := by
  ext e
  induction e using Sym2.ind with
  | _ x y => rfl

private theorem injective_pair_of_injective_sumElim {ι : Type*} {v : ℕ} {u w : ι → Fin v}
    (hinj : Function.Injective (Sum.elim u w)) :
    Function.Injective fun i ↦ s(u i, w i) := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with ⟨hu, _⟩ | ⟨huw, _⟩
  · exact Sum.inl.inj (hinj (hu : Sum.elim u w (.inl i) = Sum.elim u w (.inl j)))
  · exact False.elim <| Sum.inl_ne_inr <|
      hinj (huw : Sum.elim u w (.inl i) = Sum.elim u w (.inr j))

/-- `subgraphOfDisjointPairs` always defines a matching of $K_v$. -/
theorem isMatching_subgraphOfDisjointPairs {ι : Type*} {v : ℕ} (u w : ι → Fin v)
    (hinj : Function.Injective (Sum.elim u w)) :
    (subgraphOfDisjointPairs u w hinj).IsMatching := by
  rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · refine ⟨w i, ⟨i, rfl⟩, ?_⟩
    rintro y ⟨j, hj⟩
    rcases Sym2.eq_iff.mp hj with ⟨hu, hw⟩ | ⟨_, hwu⟩
    · have hij : j = i :=
        Sum.inl.inj (hinj (hu : Sum.elim u w (.inl j) = Sum.elim u w (.inl i)))
      exact hw.symm.trans (congrArg w hij)
    · exact False.elim <| Sum.inr_ne_inl <|
        hinj (hwu : Sum.elim u w (.inr j) = Sum.elim u w (.inl i))
  · refine ⟨u i, ⟨i, Sym2.eq_swap⟩, ?_⟩
    rintro y ⟨j, hj⟩
    rcases Sym2.eq_iff.mp hj with ⟨huw, _⟩ | ⟨hu, hw⟩
    · exact False.elim <| Sum.inl_ne_inr <|
        hinj (huw : Sum.elim u w (.inl j) = Sum.elim u w (.inr i))
    · have hij : j = i :=
        Sum.inr.inj (hinj (hw : Sum.elim u w (.inr j) = Sum.elim u w (.inr i)))
      exact hu.symm.trans (congrArg u hij)

/-- The edge count of `subgraphOfDisjointPairs` equals `Fintype.card ι`. -/
theorem ncard_edgeSet_subgraphOfDisjointPairs {ι : Type*} [Fintype ι] {v : ℕ}
    (u w : ι → Fin v) (hinj : Function.Injective (Sum.elim u w)) :
    (subgraphOfDisjointPairs u w hinj).edgeSet.ncard = Fintype.card ι := by
  rw [edgeSet_subgraphOfDisjointPairs,
    Set.ncard_range_of_injective (injective_pair_of_injective_sumElim hinj),
    Nat.card_eq_fintype_card]

private theorem toFinset_val_image_of_injective {α β : Type*} [Fintype α]
    {f : α → β} (hf : Function.Injective f) :
    (Set.toFinite (Set.range f)).toFinset.val = (Finset.univ : Finset α).val.map f := by
  classical
  have hfin : (Set.toFinite (Set.range f)).toFinset = Finset.univ.map ⟨f, hf⟩ := by
    ext b
    simp
  rw [hfin, Finset.map_val]
  rfl

/-- The circular edge-length multiset of `subgraphOfDisjointPairs` is obtained by mapping
`circDist (u i) (w i)` across the index type. -/
theorem edgeLengths_subgraphOfDisjointPairs {ι : Type*} [Fintype ι] {v : ℕ}
    (u w : ι → Fin v) (hinj : Function.Injective (Sum.elim u w)) :
    edgeLengths (subgraphOfDisjointPairs u w hinj) =
      (Finset.univ : Finset ι).val.map fun i ↦ circDist (u i) (w i) := by
  rw [edgeLengths]
  simp only [edgeSet_subgraphOfDisjointPairs]
  rw [toFinset_val_image_of_injective (injective_pair_of_injective_sumElim hinj), Multiset.map_map]
  rfl

/-- The linear edge-length multiset of `subgraphOfDisjointPairs` is obtained by mapping
`linearDist (u i) (w i)` across the index type. -/
theorem edgeLinearLengths_subgraphOfDisjointPairs {ι : Type*} [Fintype ι] {v : ℕ}
    (u w : ι → Fin v) (hinj : Function.Injective (Sum.elim u w)) :
    edgeLinearLengths (subgraphOfDisjointPairs u w hinj) =
      (Finset.univ : Finset ι).val.map fun i ↦ linearDist (u i) (w i) := by
  rw [edgeLinearLengths]
  simp only [edgeSet_subgraphOfDisjointPairs]
  rw [toFinset_val_image_of_injective (injective_pair_of_injective_sumElim hinj), Multiset.map_map]
  rfl

/-- On $K_{2n}$, if $n$ endpoint pairs cover all $2n$ vertices via `Sum.elim u w`, then all $2n$
endpoints are automatically pairwise distinct. -/
theorem injective_sumElim_of_surjective {ι : Type*} [Fintype ι] {n : ℕ}
    {u w : ι → Fin (2 * n)} (hcard : Fintype.card ι = n)
    (hsurj : Function.Surjective (Sum.elim u w)) :
    Function.Injective (Sum.elim u w) := by
  have hcard_eq : Fintype.card (ι ⊕ ι) = Fintype.card (Fin (2 * n)) := by
    rw [Fintype.card_sum, Fintype.card_fin, hcard]
    omega
  exact ((Fintype.bijective_iff_surjective_and_card (Sum.elim u w)).mpr ⟨hsurj, hcard_eq⟩).1

/-- On $K_{2n}$, if the union of the ranges of $u$ and $w$ covers `Fin (2 * n)` and $|\iota| = n$,
then `Sum.elim u w` is injective. -/
theorem injective_sumElim_of_range_union_eq_univ {ι : Type*} [Fintype ι] {n : ℕ}
    {u w : ι → Fin (2 * n)} (hcard : Fintype.card ι = n)
    (hcov : Set.range u ∪ Set.range w = Set.univ) :
    Function.Injective (Sum.elim u w) := by
  apply injective_sumElim_of_surjective hcard
  rw [← Set.range_eq_univ]
  have hrng : Set.range (Sum.elim u w) = Set.range u ∪ Set.range w := by
    ext x
    simp
  exact hrng.trans hcov

/-- On $K_{2n}$, `subgraphOfDisjointPairs` indexed by $n$ pairs gives a perfect matching. -/
theorem isPerfectMatching_subgraphOfDisjointPairs {ι : Type*} [Fintype ι] {n : ℕ}
    (u w : ι → Fin (2 * n)) (hinj : Function.Injective (Sum.elim u w))
    (hcard : Fintype.card ι = n) :
    (subgraphOfDisjointPairs u w hinj).IsPerfectMatching := by
  rw [isPerfectMatching_iff_isMatching_and_ncard_edgeSet]
  exact ⟨isMatching_subgraphOfDisjointPairs u w hinj,
    by rw [ncard_edgeSet_subgraphOfDisjointPairs, hcard]⟩

/-- On $K_{2n+1}$, `subgraphOfDisjointPairs` indexed by $n$ pairs gives a near $1$-factor. -/
theorem isNearOneFactor_subgraphOfDisjointPairs {ι : Type*} [Fintype ι] {n : ℕ}
    (u w : ι → Fin (2 * n + 1)) (hinj : Function.Injective (Sum.elim u w))
    (hcard : Fintype.card ι = n) :
    IsNearOneFactor (subgraphOfDisjointPairs u w hinj) :=
  ⟨isMatching_subgraphOfDisjointPairs u w hinj,
    by rw [ncard_edgeSet_subgraphOfDisjointPairs, hcard]⟩

/-! ### 4. Multiplicative Unit Relabeling -/

/-- Multiplication modulo $v$ by $k$ coprime to $v$ as a permutation of `Fin v`. -/
noncomputable def relabelUnitEquiv {v : ℕ} (k : ℕ) (hk : Nat.Coprime k v) : Fin v ≃ Fin v :=
  Equiv.ofBijective
    (fun x ↦ ⟨(k * x.val) % v, Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := x.isLt; omega))⟩)
    (Finite.injective_iff_bijective.mp fun x y hxy ↦ Fin.ext <| by
      have hmod : k * x.val ≡ k * y.val [MOD v] := congrArg Fin.val hxy
      exact (hmod.cancel_left_of_coprime hk.symm).eq_of_lt_of_lt x.isLt y.isLt)

/-- Underlying natural value of `relabelUnitEquiv k hk x`. -/
@[simp, grind =]
theorem val_relabelUnitEquiv {v : ℕ} (k : ℕ) (hk : Nat.Coprime k v) (x : Fin v) :
    (relabelUnitEquiv k hk x).val = (k * x.val) % v := by rfl

/-- Circular distance under multiplicative unit relabeling $x \mapsto kx \bmod v$. -/
theorem circDist_relabelUnitEquiv {v : ℕ} (k : ℕ) (hk : Nat.Coprime k v) (u w : Fin v) :
    circDist (relabelUnitEquiv k hk u) (relabelUnitEquiv k hk w) =
      min ((k * circDist u w) % v) (v - (k * circDist u w) % v) := by
  have hv : 0 < v := Nat.pos_of_ne_zero (by have := u.isLt; omega)
  let d := circDist u w
  let m := (k * d) % v
  have hm_lt : m < v := Nat.mod_lt _ hv
  have hr_le : min m (v - m) ≤ v / 2 := by omega
  rw [circDist_eq_iff_zmod_sub _ _ hr_le]
  simp only [val_relabelUnitEquiv, ZMod.natCast_mod, Nat.cast_mul]
  have hsub :
      (k : ZMod v) * (u.val : ZMod v) - (k : ZMod v) * (w.val : ZMod v) =
        (k : ZMod v) * ((u.val : ZMod v) - (w.val : ZMod v)) :=
    (mul_sub _ _ _).symm
  have hsub' :
      (k : ZMod v) * (w.val : ZMod v) - (k : ZMod v) * (u.val : ZMod v) =
        (k : ZMod v) * ((w.val : ZMod v) - (u.val : ZMod v)) :=
    (mul_sub _ _ _).symm
  rw [hsub, hsub']
  have hm_cast : (m : ZMod v) = (k : ZMod v) * (d : ZMod v) := by
    simp [m, ZMod.natCast_mod, Nat.cast_mul]
  have hsub_m_cast : ((v - m : ℕ) : ZMod v) = -((k : ZMod v) * (d : ZMod v)) := by
    have heq : (v - m) + m = v := by omega
    have hc : (((v - m) + m : ℕ) : ZMod v) = (v : ZMod v) := congrArg Nat.cast heq
    rw [Nat.cast_add, ZMod.natCast_self, add_eq_zero_iff_eq_neg, hm_cast] at hc
    exact hc
  rcases zmod_sub_eq_or_neg_of_circDist u w with huw | hwu
  · rcases min_choice m (v - m) with hmin | hmin
    · left
      rw [huw, hmin, hm_cast]
    · right
      have hneg : (w.val : ZMod v) - (u.val : ZMod v) = -(d : ZMod v) := by
        rw [← neg_sub, huw]
      rw [hneg, hmin, hsub_m_cast, mul_neg]
  · rcases min_choice m (v - m) with hmin | hmin
    · right
      rw [hwu, hmin, hm_cast]
    · left
      have hneg : (u.val : ZMod v) - (w.val : ZMod v) = -(d : ZMod v) := by
        rw [← neg_sub, hwu]
      rw [hneg, hmin, hsub_m_cast, mul_neg]

/-- Graph automorphism of $K_v$ induced by multiplication by $k$ coprime to $v$. -/
noncomputable def relabelUnitIso {v : ℕ} (k : ℕ) (hk : Nat.Coprime k v) :
    SimpleGraph.completeGraph (Fin v) ≃g SimpleGraph.completeGraph (Fin v) where
  toEquiv := relabelUnitEquiv k hk
  map_rel_iff' := by simp

/-- Underlying vertex map of `relabelUnitIso`. -/
@[simp]
theorem coe_relabelUnitIso {v : ℕ} (k : ℕ) (hk : Nat.Coprime k v) :
    ⇑(relabelUnitIso k hk) = relabelUnitEquiv k hk := by rfl

/-- Image of a subgraph $\Gamma$ of $K_v$ under multiplication modulo $v$ by $k$ coprime to $v$. -/
noncomputable def relabelUnit {v : ℕ} (k : ℕ) (hk : Nat.Coprime k v)
    (Γ : (SimpleGraph.completeGraph (Fin v)).Subgraph) :
    (SimpleGraph.completeGraph (Fin v)).Subgraph :=
  Γ.map (relabelUnitIso k hk).toHom

/-- Unfolding lemma for `relabelUnit`. -/
theorem relabelUnit_def {v : ℕ} (k : ℕ) (hk : Nat.Coprime k v)
    (Γ : (SimpleGraph.completeGraph (Fin v)).Subgraph) :
    relabelUnit k hk Γ = Γ.map (relabelUnitIso k hk).toHom := by rfl

/-- Vertex set of `relabelUnit k hk Γ`. -/
@[simp]
theorem verts_relabelUnit {v : ℕ} (k : ℕ) (hk : Nat.Coprime k v)
    (Γ : (SimpleGraph.completeGraph (Fin v)).Subgraph) :
    (relabelUnit k hk Γ).verts = relabelUnitEquiv k hk '' Γ.verts := by rfl

/-- Edge set of `relabelUnit k hk Γ`. -/
@[simp]
theorem edgeSet_relabelUnit {v : ℕ} (k : ℕ) (hk : Nat.Coprime k v)
    (Γ : (SimpleGraph.completeGraph (Fin v)).Subgraph) :
    (relabelUnit k hk Γ).edgeSet = Sym2.map (relabelUnitEquiv k hk) '' Γ.edgeSet :=
  SimpleGraph.Subgraph.edgeSet_map _ _

/-- `relabelUnit` preserves matchings. -/
@[simp]
theorem isMatching_relabelUnit {v : ℕ} (k : ℕ) (hk : Nat.Coprime k v)
    {Γ : (SimpleGraph.completeGraph (Fin v)).Subgraph} :
    (relabelUnit k hk Γ).IsMatching ↔ Γ.IsMatching :=
  SimpleGraph.Subgraph.Iso.isMatching_map (relabelUnitIso k hk)

/-- `relabelUnit` preserves perfect matchings. -/
@[simp]
theorem isPerfectMatching_relabelUnit {v : ℕ} (k : ℕ) (hk : Nat.Coprime k v)
    {Γ : (SimpleGraph.completeGraph (Fin v)).Subgraph} :
    (relabelUnit k hk Γ).IsPerfectMatching ↔ Γ.IsPerfectMatching := by
  simp only [SimpleGraph.Subgraph.IsPerfectMatching, isMatching_relabelUnit]
  refine and_congr_right' ⟨fun hs x ↦ ?_, fun hs y ↦ ?_⟩
  · rcases hs (relabelUnitEquiv k hk x) with ⟨u, hu, heq⟩
    exact (relabelUnitEquiv k hk).injective heq ▸ hu
  · exact ⟨(relabelUnitEquiv k hk).symm y, hs _, (relabelUnitEquiv k hk).apply_symm_apply y⟩

/-- `relabelUnit` preserves near $1$-factors on $K_{2n+1}$. -/
theorem isNearOneFactor_relabelUnit {n : ℕ} (k : ℕ) (hk : Nat.Coprime k (2 * n + 1))
    {F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph} :
    IsNearOneFactor (relabelUnit k hk F) ↔ IsNearOneFactor F := by
  simp only [isNearOneFactor_iff, isMatching_relabelUnit, edgeSet_relabelUnit]
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective (relabelUnitEquiv k hk).injective)]

private theorem toFinset_val_image_set_of_injective {α β : Type*} [Finite α]
    (s : Set α) {f : α → β} (hf : Function.Injective f) :
    (Set.toFinite (f '' s)).toFinset.val = ((Set.toFinite s).toFinset.val).map f := by
  classical
  have hfin : (Set.toFinite (f '' s)).toFinset = (Set.toFinite s).toFinset.map ⟨f, hf⟩ := by
    ext b
    simp
  rw [hfin, Finset.map_val]
  rfl

/-- Effect of `relabelUnit` on the multiset of circular edge lengths. -/
theorem edgeLengths_relabelUnit {v : ℕ} (k : ℕ) (hk : Nat.Coprime k v)
    (Γ : (SimpleGraph.completeGraph (Fin v)).Subgraph) :
    edgeLengths (relabelUnit k hk Γ) =
      (edgeLengths Γ).map fun d ↦ min ((k * d) % v) (v - (k * d) % v) := by
  rw [edgeLengths, edgeLengths]
  simp only [edgeSet_relabelUnit]
  rw [toFinset_val_image_set_of_injective Γ.edgeSet
    (Sym2.map.injective (relabelUnitEquiv k hk).injective)]
  rw [Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u w => exact circDist_relabelUnitEquiv k hk u w

/-! ### 5. Shifted Subgraph, Disjoint Concatenation, Iterated Blocks, and Examples -/

private def shiftHomNat (v k : ℕ) :
    SimpleGraph.completeGraph (Fin v) →g SimpleGraph.completeGraph ℕ where
  toFun u := u.val + k
  map_rel' h heq := h (Fin.ext (by omega))

private theorem injective_shiftHomNat (v k : ℕ) : Function.Injective (shiftHomNat v k) := by
  intro u w h
  change u.val + k = w.val + k at h
  exact Fin.ext (by omega)

/-- The shifted subgraph $\Gamma + k$ inside `SimpleGraph.completeGraph ℕ` with vertex set
$\{u + k : u \in V(\Gamma)\}$ and edge set $\{\{u + k, w + k\} : \{u, w\} \in E(\Gamma)\}$. -/
def shiftSubgraphNat {v : ℕ} (k : ℕ)
    (Γ : (SimpleGraph.completeGraph (Fin v)).Subgraph) :
    (SimpleGraph.completeGraph ℕ).Subgraph :=
  Γ.map (shiftHomNat v k)

/-- Vertex set of `shiftSubgraphNat k Γ`. -/
@[simp]
theorem verts_shiftSubgraphNat {v : ℕ} (k : ℕ)
    (Γ : (SimpleGraph.completeGraph (Fin v)).Subgraph) :
    (shiftSubgraphNat k Γ).verts = {u.val + k | u ∈ Γ.verts} := by rfl

/-- Edge set of `shiftSubgraphNat k Γ`. -/
@[simp]
theorem edgeSet_shiftSubgraphNat {v : ℕ} (k : ℕ)
    (Γ : (SimpleGraph.completeGraph (Fin v)).Subgraph) :
    (shiftSubgraphNat k Γ).edgeSet = Sym2.map (fun u : Fin v ↦ u.val + k) '' Γ.edgeSet :=
  SimpleGraph.Subgraph.edgeSet_map _ _

/-- Shifting a matching into `SimpleGraph.completeGraph ℕ` preserves the matching property. -/
theorem isMatching_shiftSubgraphNat {v : ℕ} (k : ℕ)
    {Γ : (SimpleGraph.completeGraph (Fin v)).Subgraph} (hΓ : Γ.IsMatching) :
    (shiftSubgraphNat k Γ).IsMatching :=
  hΓ.map _ (injective_shiftHomNat v k)

private def leftEmbedHom (v₁ v₂ : ℕ) :
    SimpleGraph.completeGraph (Fin v₁) →g SimpleGraph.completeGraph (Fin (v₁ + v₂)) where
  toFun := Fin.castAdd v₂
  map_rel' h heq := h ((Fin.castAdd_injective v₁ v₂) heq)

private def rightShiftHom (v₁ v₂ : ℕ) :
    SimpleGraph.completeGraph (Fin v₂) →g SimpleGraph.completeGraph (Fin (v₁ + v₂)) where
  toFun u := ⟨u.val + v₁, by omega⟩
  map_rel' {u w} h heq := by
    have hval : u.val + v₁ = w.val + v₁ := congrArg Fin.val heq
    exact h (Fin.ext (by omega))

@[simp]
private theorem val_rightShiftHom (v₁ v₂ : ℕ) (u : Fin v₂) :
    (rightShiftHom v₁ v₂ u).val = u.val + v₁ := rfl

private theorem injective_leftEmbedHom (v₁ v₂ : ℕ) :
    Function.Injective (leftEmbedHom v₁ v₂) :=
  Fin.castAdd_injective v₁ v₂

private theorem injective_rightShiftHom (v₁ v₂ : ℕ) :
    Function.Injective (rightShiftHom v₁ v₂) := by
  intro u w h
  have hval : u.val + v₁ = w.val + v₁ := congrArg Fin.val h
  exact Fin.ext (by omega)

private theorem disjoint_map_left_right {v₁ v₂ : ℕ}
    (F₁ : (SimpleGraph.completeGraph (Fin v₁)).Subgraph)
    (F₂ : (SimpleGraph.completeGraph (Fin v₂)).Subgraph) :
    Disjoint (F₁.map (leftEmbedHom v₁ v₂)) (F₂.map (rightShiftHom v₁ v₂)) := by
  rw [← SimpleGraph.Subgraph.disjoint_verts_iff_disjoint, Set.disjoint_left]
  rintro x ⟨u, _, rfl⟩ ⟨w, _, hw⟩
  have hval : w.val + v₁ = u.val := congrArg Fin.val hw
  have hu := u.isLt
  omega

/-- Disjoint concatenation $F_1 \cup (F_2 + v_1)$ as a subgraph of $K_{v_1 + v_2}$. -/
def concatSubgraph {v₁ v₂ : ℕ}
    (F₁ : (SimpleGraph.completeGraph (Fin v₁)).Subgraph)
    (F₂ : (SimpleGraph.completeGraph (Fin v₂)).Subgraph) :
    (SimpleGraph.completeGraph (Fin (v₁ + v₂))).Subgraph :=
  F₁.map (leftEmbedHom v₁ v₂) ⊔ F₂.map (rightShiftHom v₁ v₂)

/-- Viewing `concatSubgraph F₁ F₂` inside `SimpleGraph.completeGraph ℕ` yields the union
$F_1 \cup (F_2 + v_1)$. -/
theorem shiftSubgraphNat_zero_concatSubgraph {v₁ v₂ : ℕ}
    (F₁ : (SimpleGraph.completeGraph (Fin v₁)).Subgraph)
    (F₂ : (SimpleGraph.completeGraph (Fin v₂)).Subgraph) :
    shiftSubgraphNat 0 (concatSubgraph F₁ F₂) =
      shiftSubgraphNat 0 F₁ ⊔ shiftSubgraphNat v₁ F₂ := by
  rw [shiftSubgraphNat, concatSubgraph, SimpleGraph.Subgraph.map_sup,
    ← SimpleGraph.Subgraph.map_comp, ← SimpleGraph.Subgraph.map_comp]
  congr 2

/-- Concatenating two matchings yields a matching of $K_{v_1 + v_2}$. -/
theorem isMatching_concatSubgraph {v₁ v₂ : ℕ}
    {F₁ : (SimpleGraph.completeGraph (Fin v₁)).Subgraph}
    {F₂ : (SimpleGraph.completeGraph (Fin v₂)).Subgraph}
    (h₁ : F₁.IsMatching) (h₂ : F₂.IsMatching) :
    (concatSubgraph F₁ F₂).IsMatching := by
  refine (h₁.map _ (injective_leftEmbedHom v₁ v₂)).sup
    (h₂.map _ (injective_rightShiftHom v₁ v₂)) ?_
  have hd : Disjoint (F₁.map (leftEmbedHom v₁ v₂)).verts
      (F₂.map (rightShiftHom v₁ v₂)).verts :=
    SimpleGraph.Subgraph.disjoint_verts_iff_disjoint.mpr (disjoint_map_left_right F₁ F₂)
  exact hd.mono (SimpleGraph.Subgraph.support_subset_verts _)
    (SimpleGraph.Subgraph.support_subset_verts _)

/-- Concatenating a perfect matching of $K_{v_1}$ with a perfect matching of $K_{v_2}$ yields a
perfect matching of $K_{v_1 + v_2}$. -/
theorem isPerfectMatching_concatSubgraph {v₁ v₂ : ℕ}
    {F₁ : (SimpleGraph.completeGraph (Fin v₁)).Subgraph}
    {F₂ : (SimpleGraph.completeGraph (Fin v₂)).Subgraph}
    (h₁ : F₁.IsPerfectMatching) (h₂ : F₂.IsPerfectMatching) :
    (concatSubgraph F₁ F₂).IsPerfectMatching := by
  refine ⟨isMatching_concatSubgraph h₁.1 h₂.1, fun x ↦ ?_⟩
  by_cases hx : x.val < v₁
  · exact Or.inl ⟨⟨x.val, hx⟩, h₁.2 _, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨x.val - v₁, by omega⟩, h₂.2 _,
      Fin.ext (by simp only [val_rightShiftHom]; omega)⟩

/-- Linear edge lengths of `concatSubgraph F₁ F₂` equal the multiset sum of the linear edge
lengths of `F₁` and `F₂`. -/
@[simp]
theorem edgeLinearLengths_concatSubgraph {v₁ v₂ : ℕ}
    (F₁ : (SimpleGraph.completeGraph (Fin v₁)).Subgraph)
    (F₂ : (SimpleGraph.completeGraph (Fin v₂)).Subgraph) :
    edgeLinearLengths (concatSubgraph F₁ F₂) =
      edgeLinearLengths F₁ + edgeLinearLengths F₂ := by
  rw [concatSubgraph, edgeLinearLengths_sup_of_disjoint (disjoint_map_left_right F₁ F₂)]
  congr 1
  · rw [edgeLinearLengths, edgeLinearLengths]
    simp only [SimpleGraph.Subgraph.edgeSet_map]
    rw [toFinset_val_image_set_of_injective F₁.edgeSet
        (Sym2.map.injective (injective_leftEmbedHom v₁ v₂)), Multiset.map_map]
    refine Multiset.map_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u w => rfl
  · rw [edgeLinearLengths, edgeLinearLengths]
    simp only [SimpleGraph.Subgraph.edgeSet_map]
    rw [toFinset_val_image_set_of_injective F₂.edgeSet
        (Sym2.map.injective (injective_rightShiftHom v₁ v₂)), Multiset.map_map]
    refine Multiset.map_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u w =>
      simp only [Function.comp_apply, Sym2.map_mk, edgeLinearLength_mk, linearDist]
      change Int.natAbs (((u.val + v₁ : ℕ) : ℤ) - ((w.val + v₁ : ℕ) : ℤ)) = _
      push_cast
      ring_nf

/-- When every linear edge length in $\ell'(F_1) + \ell'(F_2)$ is at most
$\lfloor (v_1 + v_2) / 2 \rfloor$, the circular edge-length multiset of `concatSubgraph F₁ F₂`
equals $\ell'(F_1) + \ell'(F_2)$. -/
theorem edgeLengths_concatSubgraph_of_forall_le {v₁ v₂ : ℕ}
    {F₁ : (SimpleGraph.completeGraph (Fin v₁)).Subgraph}
    {F₂ : (SimpleGraph.completeGraph (Fin v₂)).Subgraph}
    (h : ∀ d ∈ edgeLinearLengths F₁ + edgeLinearLengths F₂, d ≤ (v₁ + v₂) / 2) :
    edgeLengths (concatSubgraph F₁ F₂) = edgeLinearLengths F₁ + edgeLinearLengths F₂ := by
  rw [← edgeLinearLengths_concatSubgraph] at h ⊢
  exact edgeLengths_eq_edgeLinearLengths_of_forall_le h

private def finCastIso {v₁ v₂ : ℕ} (hv : v₁ = v₂) :
    SimpleGraph.completeGraph (Fin v₁) ≃g SimpleGraph.completeGraph (Fin v₂) where
  toEquiv := finCongr hv
  map_rel_iff' := by simp

/-- Transport a subgraph of $K_{v_1}$ to $K_{v_2}$ along an equality $v_1 = v_2$ via the
canonical value-preserving bijection `finCongr`. -/
def castSubgraph {v₁ v₂ : ℕ} (hv : v₁ = v₂)
    (Γ : (SimpleGraph.completeGraph (Fin v₁)).Subgraph) :
    (SimpleGraph.completeGraph (Fin v₂)).Subgraph :=
  Γ.map (finCastIso hv).toHom

/-- Transporting along `rfl` is the identity on subgraphs. -/
@[simp]
theorem castSubgraph_rfl {v : ℕ} (Γ : (SimpleGraph.completeGraph (Fin v)).Subgraph) :
    castSubgraph rfl Γ = Γ := by
  ext <;> simp [castSubgraph, finCastIso]

/-- `castSubgraph` preserves matchings. -/
@[simp]
theorem isMatching_castSubgraph {v₁ v₂ : ℕ} (hv : v₁ = v₂)
    {Γ : (SimpleGraph.completeGraph (Fin v₁)).Subgraph} :
    (castSubgraph hv Γ).IsMatching ↔ Γ.IsMatching :=
  SimpleGraph.Subgraph.Iso.isMatching_map (finCastIso hv)

/-- `castSubgraph` preserves perfect matchings. -/
@[simp]
theorem isPerfectMatching_castSubgraph {v₁ v₂ : ℕ} (hv : v₁ = v₂)
    {Γ : (SimpleGraph.completeGraph (Fin v₁)).Subgraph} :
    (castSubgraph hv Γ).IsPerfectMatching ↔ Γ.IsPerfectMatching := by
  subst hv
  rw [castSubgraph_rfl]

/-- `castSubgraph` preserves linear edge lengths. -/
@[simp]
theorem edgeLinearLengths_castSubgraph {v₁ v₂ : ℕ} (hv : v₁ = v₂)
    (Γ : (SimpleGraph.completeGraph (Fin v₁)).Subgraph) :
    edgeLinearLengths (castSubgraph hv Γ) = edgeLinearLengths Γ := by
  subst hv
  rw [castSubgraph_rfl]

/-- `castSubgraph` preserves circular edge lengths. -/
@[simp]
theorem edgeLengths_castSubgraph {v₁ v₂ : ℕ} (hv : v₁ = v₂)
    (Γ : (SimpleGraph.completeGraph (Fin v₁)).Subgraph) :
    edgeLengths (castSubgraph hv Γ) = edgeLengths Γ := by
  subst hv
  rw [castSubgraph_rfl]

private def concatEvenBlocksAux :
    (bs : List ((m : ℕ) × (SimpleGraph.completeGraph (Fin (2 * m))).Subgraph)) →
      (SimpleGraph.completeGraph (Fin (2 * (bs.map Sigma.fst).sum))).Subgraph
  | [] => ⊥
  | b :: bs =>
    castSubgraph (by simp [Nat.mul_add]) (concatSubgraph b.2 (concatEvenBlocksAux bs))

private theorem isPerfectMatching_concatEvenBlocksAux
    {bs : List ((m : ℕ) × (SimpleGraph.completeGraph (Fin (2 * m))).Subgraph)}
    (hbs : ∀ b ∈ bs, b.2.IsPerfectMatching) :
    (concatEvenBlocksAux bs).IsPerfectMatching := by
  induction bs with
  | nil => exact ⟨fun x hx ↦ hx.elim, fun x ↦ x.elim0⟩
  | cons b bs ih =>
    rw [concatEvenBlocksAux, isPerfectMatching_castSubgraph]
    exact isPerfectMatching_concatSubgraph (hbs b List.mem_cons_self)
      (ih fun b' hb' ↦ hbs b' (List.mem_cons_of_mem b hb'))

private theorem edgeLinearLengths_concatEvenBlocksAux
    (bs : List ((m : ℕ) × (SimpleGraph.completeGraph (Fin (2 * m))).Subgraph)) :
    edgeLinearLengths (concatEvenBlocksAux bs) =
      (bs.map fun b ↦ edgeLinearLengths b.2).sum := by
  induction bs with
  | nil => simp [concatEvenBlocksAux]
  | cons b bs ih => simp [concatEvenBlocksAux, ih]

/-- Iterated disjoint concatenation of a list of even-order blocks $(m_i, F_i)$ on $K_{2 m_i}$
whose half-orders sum to $n$, producing a subgraph of $K_{2n}$. -/
def concatEvenBlocks {n : ℕ}
    (bs : List ((m : ℕ) × (SimpleGraph.completeGraph (Fin (2 * m))).Subgraph))
    (hn : (bs.map Sigma.fst).sum = n) :
    (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph :=
  castSubgraph (congrArg (2 * ·) hn) (concatEvenBlocksAux bs)

/-- If every block in `bs` is a perfect matching on $K_{2 m_i}$ and $\sum_i m_i = n$, then
`concatEvenBlocks bs hn` is a perfect matching of $K_{2n}$. -/
theorem isPerfectMatching_concatEvenBlocks {n : ℕ}
    {bs : List ((m : ℕ) × (SimpleGraph.completeGraph (Fin (2 * m))).Subgraph)}
    (hn : (bs.map Sigma.fst).sum = n)
    (hbs : ∀ b ∈ bs, b.2.IsPerfectMatching) :
    (concatEvenBlocks bs hn).IsPerfectMatching := by
  rw [concatEvenBlocks, isPerfectMatching_castSubgraph]
  exact isPerfectMatching_concatEvenBlocksAux hbs

/-- Linear edge-length multiset of `concatEvenBlocks bs hn`. -/
@[simp]
theorem edgeLinearLengths_concatEvenBlocks {n : ℕ}
    (bs : List ((m : ℕ) × (SimpleGraph.completeGraph (Fin (2 * m))).Subgraph))
    (hn : (bs.map Sigma.fst).sum = n) :
    edgeLinearLengths (concatEvenBlocks bs hn) =
      (bs.map fun b ↦ edgeLinearLengths b.2).sum := by
  rw [concatEvenBlocks, edgeLinearLengths_castSubgraph, edgeLinearLengths_concatEvenBlocksAux]

/-- When all linear edge lengths in the block sum do not exceed $n$, the circular edge-length
multiset of `concatEvenBlocks bs hn` equals the sum of the block linear edge-length multisets. -/
theorem edgeLengths_concatEvenBlocks_of_forall_le {n : ℕ}
    {bs : List ((m : ℕ) × (SimpleGraph.completeGraph (Fin (2 * m))).Subgraph)}
    (hn : (bs.map Sigma.fst).sum = n)
    (hle : ∀ d ∈ (bs.map fun b ↦ edgeLinearLengths b.2).sum, d ≤ n) :
    edgeLengths (concatEvenBlocks bs hn) =
      (bs.map fun b ↦ edgeLinearLengths b.2).sum := by
  rw [← edgeLinearLengths_concatEvenBlocks bs hn]
  apply edgeLengths_eq_edgeLinearLengths_of_forall_le
  intro d hd
  rw [edgeLinearLengths_concatEvenBlocks] at hd
  have hdn := hle d hd
  omega

/-- Blockwise form of `edgeLengths_concatEvenBlocks_of_forall_le`. -/
theorem edgeLengths_concatEvenBlocks_of_forall_mem_le {n : ℕ}
    {bs : List ((m : ℕ) × (SimpleGraph.completeGraph (Fin (2 * m))).Subgraph)}
    (hn : (bs.map Sigma.fst).sum = n)
    (hle : ∀ b ∈ bs, ∀ d ∈ edgeLinearLengths b.2, d ≤ n) :
    edgeLengths (concatEvenBlocks bs hn) =
      (bs.map fun b ↦ edgeLinearLengths b.2).sum := by
  apply edgeLengths_concatEvenBlocks_of_forall_le hn
  have haux : ∀ (l : List ((m : ℕ) × (SimpleGraph.completeGraph (Fin (2 * m))).Subgraph)),
      (∀ b ∈ l, ∀ d ∈ edgeLinearLengths b.2, d ≤ n) →
        ∀ d ∈ (l.map fun b ↦ edgeLinearLengths b.2).sum, d ≤ n := by
    intro l hl
    induction l with
    | nil => simp
    | cons b l ih =>
      intro d hd
      simp only [List.map_cons, List.sum_cons, Multiset.mem_add] at hd
      rcases hd with hd | hd
      · exact hl b List.mem_cons_self d hd
      · exact ih (fun b' hb' ↦ hl b' (List.mem_cons_of_mem b hb')) d hd
  exact haux bs hle

/-! #### Concrete Examples -/

/-- The perfect matching $F_1 = \{\{0, 3\}, \{1, 2\}\}$ of $K_4$. -/
def concatCounterexampleF1 : (SimpleGraph.completeGraph (Fin 4)).Subgraph :=
  subgraphOfDisjointPairs (![0, 1] : Fin 2 → Fin 4) ![3, 2] (by decide)

/-- The perfect matching $F_2 = \{\{0, 4\}, \{1, 2\}, \{3, 5\}\}$ of $K_6$. -/
def concatCounterexampleF2 : (SimpleGraph.completeGraph (Fin 6)).Subgraph :=
  subgraphOfDisjointPairs (![0, 1, 3] : Fin 3 → Fin 6) ![4, 2, 5] (by decide)

/-- Edge set of `concatCounterexampleF1`. -/
theorem edgeSet_concatCounterexampleF1 :
    concatCounterexampleF1.edgeSet = {s(0, 3), s(1, 2)} := by
  ext e
  simp only [concatCounterexampleF1, edgeSet_subgraphOfDisjointPairs, Set.mem_range,
    Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
  simp [eq_comm]

/-- Edge set of `concatCounterexampleF2`. -/
theorem edgeSet_concatCounterexampleF2 :
    concatCounterexampleF2.edgeSet = {s(0, 4), s(1, 2), s(3, 5)} := by
  ext e
  simp only [concatCounterexampleF2, edgeSet_subgraphOfDisjointPairs, Set.mem_range,
    Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  simp [eq_comm]

/-- `concatCounterexampleF1` is a perfect matching of $K_4$. -/
theorem isPerfectMatching_concatCounterexampleF1 : concatCounterexampleF1.IsPerfectMatching :=
  isPerfectMatching_subgraphOfDisjointPairs (n := 2) _ _ _ rfl

/-- `concatCounterexampleF2` is a perfect matching of $K_6$. -/
theorem isPerfectMatching_concatCounterexampleF2 : concatCounterexampleF2.IsPerfectMatching :=
  isPerfectMatching_subgraphOfDisjointPairs (n := 3) _ _ _ rfl

/-- The concatenation $F_1 \cup (F_2 + 4)$ is a perfect matching of $K_{10}$. -/
theorem isPerfectMatching_concat_counterexample :
    (concatSubgraph concatCounterexampleF1 concatCounterexampleF2).IsPerfectMatching :=
  isPerfectMatching_concatSubgraph
    isPerfectMatching_concatCounterexampleF1 isPerfectMatching_concatCounterexampleF2

/-- Linear edge-length multiset of $F_1 \cup (F_2 + 4)$ on $K_{10}$ is $\{1, 1, 2, 3, 4\}$. -/
theorem edgeLinearLengths_concat_counterexample :
    edgeLinearLengths (concatSubgraph concatCounterexampleF1 concatCounterexampleF2) =
      ({1, 1, 2, 3, 4} : Multiset ℕ) := by
  rw [edgeLinearLengths_concatSubgraph, concatCounterexampleF1, concatCounterexampleF2,
    edgeLinearLengths_subgraphOfDisjointPairs, edgeLinearLengths_subgraphOfDisjointPairs]
  decide

/-- Circular edge-length multiset of $F_1 \cup (F_2 + 4)$ on $K_{10}$ is $\{1, 1, 2, 3, 4\}$. -/
theorem edgeLengths_concat_counterexample :
    edgeLengths (concatSubgraph concatCounterexampleF1 concatCounterexampleF2) =
      ({1, 1, 2, 3, 4} : Multiset ℕ) := by
  rw [← edgeLinearLengths_concat_counterexample]
  apply edgeLengths_eq_edgeLinearLengths_of_forall_le
  rw [edgeLinearLengths_concat_counterexample]
  decide

/-- Sum of circular edge-length multisets $\ell(F_1) + \ell(F_2)$ is $\{1, 1, 1, 2, 2\}$. -/
theorem edgeLengths_add_counterexample :
    edgeLengths concatCounterexampleF1 + edgeLengths concatCounterexampleF2 =
      ({1, 1, 1, 2, 2} : Multiset ℕ) := by
  rw [concatCounterexampleF1, concatCounterexampleF2,
    edgeLengths_subgraphOfDisjointPairs, edgeLengths_subgraphOfDisjointPairs]
  decide

/-- Circular edge lengths do not commute with disjoint subgraph concatenation in general:
$\ell(F_1 \cup (F_2 + 4)) \ne \ell(F_1) + \ell(F_2)$. -/
theorem edgeLengths_concat_ne_add_counterexample :
    edgeLengths (concatSubgraph concatCounterexampleF1 concatCounterexampleF2) ≠
      edgeLengths concatCounterexampleF1 + edgeLengths concatCounterexampleF2 := by
  rw [edgeLengths_concat_counterexample, edgeLengths_add_counterexample]
  decide

/-- The antipodal perfect matching $F = \{\{0, 2\}, \{1, 3\}\}$ of $K_4$. -/
def antipodalMatchingK4 : (SimpleGraph.completeGraph (Fin 4)).Subgraph :=
  subgraphOfDisjointPairs (![0, 1] : Fin 2 → Fin 4) ![2, 3] (by decide)

/-- Edge set of `antipodalMatchingK4`. -/
theorem edgeSet_antipodalMatchingK4 :
    antipodalMatchingK4.edgeSet = {s(0, 2), s(1, 3)} := by
  ext e
  simp only [antipodalMatchingK4, edgeSet_subgraphOfDisjointPairs, Set.mem_range,
    Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
  simp [eq_comm]

/-- `antipodalMatchingK4` is a perfect matching of $K_4$. -/
theorem isPerfectMatching_antipodalMatchingK4 : antipodalMatchingK4.IsPerfectMatching :=
  isPerfectMatching_subgraphOfDisjointPairs (n := 2) _ _ _ rfl

/-- The circular edge-length multiset of `antipodalMatchingK4` is $\{2, 2\}$. -/
theorem edgeLengths_antipodalMatchingK4 :
    edgeLengths antipodalMatchingK4 = ({2, 2} : Multiset ℕ) := by
  rw [antipodalMatchingK4, edgeLengths_subgraphOfDisjointPairs]
  decide

/-- On $K_4$, `antipodalMatchingK4` has strictly more than $(4 - 2) / 2$ edges whose circular
length is divisible by the divisor $d = 2$ of $v = 4$. -/
theorem card_filter_dvd_antipodalMatchingK4 :
    ((edgeLengths antipodalMatchingK4).filter (2 ∣ ·)).card > (4 - 2) / 2 := by
  rw [edgeLengths_antipodalMatchingK4]
  decide

/-- Combined witness on $K_4$ showing that $F = \{\{0, 2\}, \{1, 3\}\}$ is a perfect matching with
$\ell(F) = \{2, 2\}$, where $2$ is not coprime to $4$ and the multiplicity of $2$ exceeds
$(4 - 2) / 2$. -/
theorem antipodalMatchingK4_spec :
    antipodalMatchingK4.IsPerfectMatching ∧
      edgeLengths antipodalMatchingK4 = ({2, 2} : Multiset ℕ) ∧
      ¬ Nat.Coprime 2 4 ∧
      ((edgeLengths antipodalMatchingK4).filter (2 ∣ ·)).card > (4 - 2) / 2 :=
  ⟨isPerfectMatching_antipodalMatchingK4, edgeLengths_antipodalMatchingK4, by decide,
    card_filter_dvd_antipodalMatchingK4⟩

end Papers.arxiv_2308_16553
