module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Kozik, "Combinatorial summation of
   Feynman diagrams: Equation of state of the 2D SU(N) Hubbard model", arXiv:2309.13774 (v1),
   https://arxiv.org/abs/2309.13774, DOI: https://doi.org/10.1038/s41467-024-52000-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Core Definitions for Combinatorial Summation of Feynman Diagrams

Foundational definitions for diagrammatic perturbation theory at diagram order `n` and dynamic
programming summation over layered directed acyclic graphs.

## Main declarations

- `Papers.arxiv_2309_13774.Pairing`: Fixed-point-free involution pairing the `2 * n` vertices of
  an order-`n` diagram into `n` interaction lines, with `canonicalPairing` pairing `i` and `i + n`.
- `Papers.arxiv_2309_13774.CycleCover`: Canonical cycle decomposition of a permutation of
  `Fin (2 * n)` into cycles led by their minimum elements in strictly increasing head order,
  together with `CycleCover.sign`, `CycleCover.weight`, `CycleCover.toPerm`, and
  `CycleCover.IsConnected`.
- `Papers.arxiv_2309_13774.spinColorings` and `Papers.arxiv_2309_13774.spinMultiplicity`:
  Spin- and topology-dependent multiplicity factor `M` summing proper `N`-colorings of the
  fermionic loop interaction multigraph.
- `Papers.arxiv_2309_13774.LayeredDAG`: Layered directed acyclic graph with `L` levels,
  `LayeredDAG.totalVal`, path-sum expansion `LayeredDAG.totalVal_eq_sum_paths`, and node-merging
  pruning invariance `LayeredDAG.merge_nodes_invariant`.

## Source correspondence

- `main.tex`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_13774

public section

/-! ### Interaction pairings -/

/-- A fixed-point-free involution on `Fin (2 * n)` representing the `n` pairwise interaction
lines connecting `2 * n` diagram vertices. -/
@[ext]
structure Pairing (n : ℕ) where
  /-- The interaction partner of each vertex. -/
  bar : Fin (2 * n) → Fin (2 * n)
  /-- Pairing is an involution: `bar (bar x) = x`. -/
  involutive : ∀ x, bar (bar x) = x
  /-- No interaction connects a vertex to itself: `bar x ≠ x`. -/
  no_fixed : ∀ x, bar x ≠ x

@[simp]
theorem Pairing.bar_bar {n : ℕ} (P : Pairing n) (x : Fin (2 * n)) : P.bar (P.bar x) = x :=
  P.involutive x

theorem Pairing.bar_ne {n : ℕ} (P : Pairing n) (x : Fin (2 * n)) : P.bar x ≠ x :=
  P.no_fixed x

theorem Pairing.bar_injective {n : ℕ} (P : Pairing n) : Function.Injective P.bar := by
  intro x y h
  have := congrArg P.bar h
  simpa using this

@[simp]
theorem Pairing.bar_eq_iff {n : ℕ} (P : Pairing n) (x y : Fin (2 * n)) :
    P.bar x = y ↔ x = P.bar y := by
  constructor
  · rintro rfl; simp
  · rintro rfl; simp

private def canonicalBarVal (n x : ℕ) : ℕ :=
  if x < n then x + n else x - n

private theorem canonicalBarVal_lt {n x : ℕ} (hx : x < 2 * n) :
    canonicalBarVal n x < 2 * n := by
  dsimp [canonicalBarVal]
  split_ifs <;> omega

private theorem canonicalBarVal_involutive {n x : ℕ} (hx : x < 2 * n) :
    canonicalBarVal n (canonicalBarVal n x) = x := by
  dsimp [canonicalBarVal]
  split_ifs <;> omega

private theorem canonicalBarVal_ne {n x : ℕ} (hx : x < 2 * n) :
    canonicalBarVal n x ≠ x := by
  dsimp [canonicalBarVal]
  split_ifs <;> omega

/-- The canonical order-`n` interaction pairing matching `i ∈ {0, ..., n - 1}` with
`i + n ∈ {n, ..., 2 * n - 1}`. -/
def canonicalPairing (n : ℕ) : Pairing n where
  bar x := ⟨canonicalBarVal n x.val, canonicalBarVal_lt x.isLt⟩
  involutive x := by
    ext
    exact canonicalBarVal_involutive x.isLt
  no_fixed x := by
    intro h
    exact canonicalBarVal_ne x.isLt (congrArg Fin.val h)

theorem canonicalPairing_bar_lt {n : ℕ} (x : Fin (2 * n)) (hx : x.val < n) :
    ((canonicalPairing n).bar x).val = x.val + n := by
  simp [canonicalPairing, canonicalBarVal, hx]

theorem canonicalPairing_bar_ge {n : ℕ} (x : Fin (2 * n)) (hx : n ≤ x.val) :
    ((canonicalPairing n).bar x).val = x.val - n := by
  have hnot : ¬ x.val < n := by omega
  simp [canonicalPairing, canonicalBarVal, hnot]

/-! ### Cycle covers and fermion loop weights -/

/-- Canonical cycle cover of `Fin (2 * n)`: a list of non-empty cycles, each starting with its
minimum element (cycle head), ordered by strictly increasing cycle heads, partitioning
`Fin (2 * n)`. -/
@[ext]
structure CycleCover (n : ℕ) where
  /-- Ordered list of cycles in canonical representation. -/
  cycles : List (List (Fin (2 * n)))
  /-- Every cycle in the cover is non-empty. -/
  cycles_nonempty : ∀ c ∈ cycles, c ≠ []
  /-- Each cycle begins with its minimum element. -/
  head_min : ∀ c ∈ cycles, ∀ x ∈ c, ∀ h : c ≠ [], c.head h ≤ x
  /-- Cycle heads are strictly increasing. -/
  heads_sorted : ∀ i j (hi : i < cycles.length) (hj : j < cycles.length), i < j →
    cycles[i].head (cycles_nonempty _ (List.getElem_mem hi)) <
      cycles[j].head (cycles_nonempty _ (List.getElem_mem hj))
  /-- All vertices across all cycles are distinct. -/
  nodup_flatten : cycles.flatten.Nodup
  /-- Every vertex of `Fin (2 * n)` appears in the flattened cycle list. -/
  length_flatten : cycles.flatten.length = 2 * n

theorem CycleCover.mem_flatten {n : ℕ} (C : CycleCover n) (x : Fin (2 * n)) :
    x ∈ C.cycles.flatten := by
  have hsub : C.cycles.flatten.toFinset ⊆ Finset.univ := Finset.subset_univ _
  have hcard : C.cycles.flatten.toFinset.card = (Finset.univ : Finset (Fin (2 * n))).card := by
    rw [List.toFinset_card_of_nodup C.nodup_flatten, C.length_flatten, Finset.card_univ,
      Fintype.card_fin]
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hx : x ∈ C.cycles.flatten.toFinset := by
    rw [heq]
    exact Finset.mem_univ x
  exact List.mem_toFinset.mp hx

/-- The cyclic permutation `(a₀ a₁ ... a_{k-1})` induced by a list of vertices. -/
def listToCyclePerm {α : Type*} [DecidableEq α] : List α → Equiv.Perm α
  | [] => 1
  | [_] => 1
  | a :: b :: rest => Equiv.swap a b * listToCyclePerm (b :: rest)

theorem listToCyclePerm_nil {α : Type*} [DecidableEq α] :
    listToCyclePerm ([] : List α) = 1 := by rfl

theorem listToCyclePerm_singleton {α : Type*} [DecidableEq α] (a : α) :
    listToCyclePerm [a] = 1 := by rfl

theorem listToCyclePerm_cons_cons {α : Type*} [DecidableEq α] (a b : α) (rest : List α) :
    listToCyclePerm (a :: b :: rest) = Equiv.swap a b * listToCyclePerm (b :: rest) := by rfl

/-- The permutation of `Fin (2 * n)` represented by a `CycleCover`. -/
def CycleCover.toPerm {n : ℕ} (C : CycleCover n) : Equiv.Perm (Fin (2 * n)) :=
  (C.cycles.map listToCyclePerm).prod

theorem CycleCover.toPerm_def {n : ℕ} (C : CycleCover n) :
    C.toPerm = (C.cycles.map listToCyclePerm).prod := by rfl

/-- The sign `(-1)^(2n + m)` of a cycle cover with `m` cycles. -/
def CycleCover.sign {n : ℕ} (C : CycleCover n) : ℤ :=
  (-1 : ℤ) ^ (2 * n + C.cycles.length)

theorem CycleCover.sign_def {n : ℕ} (C : CycleCover n) :
    C.sign = (-1 : ℤ) ^ (2 * n + C.cycles.length) := by rfl

/-- Helper multiplying `g prev b` along a cycle tail and closing back to `head`. -/
def cycleWeightGo {n : ℕ} {R : Type*} [Mul R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (head prev : Fin (2 * n)) :
    List (Fin (2 * n)) → R
  | [] => g prev head
  | b :: bs => g prev b * cycleWeightGo g head b bs

theorem cycleWeightGo_nil {n : ℕ} {R : Type*} [Mul R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (head prev : Fin (2 * n)) :
    cycleWeightGo g head prev [] = g prev head := by rfl

theorem cycleWeightGo_cons {n : ℕ} {R : Type*} [Mul R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (head prev b : Fin (2 * n))
    (bs : List (Fin (2 * n))) :
    cycleWeightGo g head prev (b :: bs) = g prev b * cycleWeightGo g head b bs := by rfl

/-- Product of propagator entries `g_{a_0, a_1} * ... * g_{a_{k-1}, a_0}` along a single cycle. -/
def cycleWeight {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : List (Fin (2 * n)) → R
  | [] => 1
  | a :: rest => cycleWeightGo g a a rest

theorem cycleWeight_nil {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : cycleWeight g [] = 1 := by rfl

theorem cycleWeight_cons {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (a : Fin (2 * n)) (rest : List (Fin (2 * n))) :
    cycleWeight g (a :: rest) = cycleWeightGo g a a rest := by rfl

/-- Total propagator weight of a cycle cover as the product over its cycles. -/
def CycleCover.weight {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (C : CycleCover n) : R :=
  (C.cycles.map (cycleWeight g)).prod

theorem CycleCover.weight_def {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (C : CycleCover n) :
    C.weight g = (C.cycles.map (cycleWeight g)).prod := by rfl

/-- Adjacency relation on cycles of `C` induced by interaction lines of `P`. -/
def CycleCover.cycleAdj {n : ℕ} (P : Pairing n) (C : CycleCover n) :
    SimpleGraph (Fin C.cycles.length) where
  Adj r s := r ≠ s ∧ ∃ x ∈ C.cycles[r.val], P.bar x ∈ C.cycles[s.val]
  symm := ⟨fun {r s} ⟨hne, x, hxr, hxs⟩ ↦ ⟨hne.symm, P.bar x, hxs, by simpa using hxr⟩⟩
  loopless := ⟨fun {r} h ↦ h.1 rfl⟩

theorem CycleCover.cycleAdj_adj {n : ℕ} (P : Pairing n) (C : CycleCover n)
    (r s : Fin C.cycles.length) :
    (C.cycleAdj P).Adj r s ↔ r ≠ s ∧ ∃ x ∈ C.cycles[r.val], P.bar x ∈ C.cycles[s.val] := by rfl

/-- A cycle cover is connected if its fermionic loops form a connected graph under `P`. -/
def CycleCover.IsConnected {n : ℕ} (P : Pairing n) (C : CycleCover n) : Prop :=
  (C.cycleAdj P).Connected

theorem CycleCover.isConnected_def {n : ℕ} (P : Pairing n) (C : CycleCover n) :
    C.IsConnected P = (C.cycleAdj P).Connected := by rfl

/-! ### Spin- and topology-dependent multiplicity factor -/

/-- Number of spin assignments `σ : Fin m → Fin N` with `σ e.1 ≠ σ e.2` for every interaction
edge `e ∈ edges` between fermionic loops. -/
def spinColorings (N m : ℕ) (edges : List (Fin m × Fin m)) : ℕ :=
  (Finset.univ.filter (fun σ : Fin m → Fin N ↦ ∀ e ∈ edges, σ e.1 ≠ σ e.2)).card

theorem spinColorings_def (N m : ℕ) (edges : List (Fin m × Fin m)) :
    spinColorings N m edges =
      (Finset.univ.filter (fun σ : Fin m → Fin N ↦ ∀ e ∈ edges, σ e.1 ≠ σ e.2)).card := by rfl

/-- The spin- and topology-dependent multiplicity factor
`M = ∑_{σ₁,...,σ_m} ∏_{(i,j)} (1 - δ_{σ_i, σ_j}) / 2`. -/
def spinMultiplicity (N m : ℕ) (edges : List (Fin m × Fin m)) : ℚ :=
  (spinColorings N m edges : ℚ) / (2 : ℚ) ^ edges.length

theorem spinMultiplicity_def (N m : ℕ) (edges : List (Fin m × Fin m)) :
    spinMultiplicity N m edges =
      (spinColorings N m edges : ℚ) / (2 : ℚ) ^ edges.length := by rfl

/-! ### Layered directed acyclic graphs and dynamic programming -/

/-- A layered directed acyclic graph with `L` transition steps (`L + 1` levels `0, ..., L`),
state space `Node`, and edge weights in a semiring `R`. -/
structure LayeredDAG (L : ℕ) (Node : Type*) (R : Type*) where
  /-- Initial weight at level `0`. -/
  init : Node → R
  /-- Directed edge weight from level `l` to level `l + 1`. -/
  weight : Fin L → Node → Node → R

/-- Dynamic-programming value at each node and level of a `LayeredDAG`, computed bottom-up from
level `0`. -/
def LayeredDAG.nodeVal {L : ℕ} {Node : Type*} {R : Type*} [Fintype Node] [Semiring R]
    (G : LayeredDAG L Node R) : Fin (L + 1) → Node → R :=
  Fin.induction
    (fun v ↦ G.init v)
    (fun l ih w ↦ ∑ v : Node, ih v * G.weight l v w)

@[simp]
theorem LayeredDAG.nodeVal_zero {L : ℕ} {Node : Type*} {R : Type*} [Fintype Node] [Semiring R]
    (G : LayeredDAG L Node R) (v : Node) : G.nodeVal 0 v = G.init v := by
  simp [LayeredDAG.nodeVal]

@[simp]
theorem LayeredDAG.nodeVal_succ {L : ℕ} {Node : Type*} {R : Type*} [Fintype Node] [Semiring R]
    (G : LayeredDAG L Node R) (l : Fin L) (w : Node) :
    G.nodeVal l.succ w = ∑ v : Node, G.nodeVal l.castSucc v * G.weight l v w := by
  simp [LayeredDAG.nodeVal]

/-- Total value evaluated at the terminal level `L` of a `LayeredDAG`. -/
def LayeredDAG.totalVal {L : ℕ} {Node : Type*} {R : Type*} [Fintype Node] [Semiring R]
    (G : LayeredDAG L Node R) : R :=
  ∑ v : Node, G.nodeVal (Fin.last L) v

theorem LayeredDAG.totalVal_def {L : ℕ} {Node : Type*} {R : Type*} [Fintype Node] [Semiring R]
    (G : LayeredDAG L Node R) :
    G.totalVal = ∑ v : Node, G.nodeVal (Fin.last L) v := by rfl

/-- Weight of a complete path `p : Fin (L + 1) → Node` through a `LayeredDAG`. -/
def LayeredDAG.pathWeight {L : ℕ} {Node : Type*} {R : Type*} [CommSemiring R]
    (G : LayeredDAG L Node R) (p : Fin (L + 1) → Node) : R :=
  G.init (p 0) * ∏ l : Fin L, G.weight l (p l.castSucc) (p l.succ)

theorem LayeredDAG.pathWeight_def {L : ℕ} {Node : Type*} {R : Type*} [CommSemiring R]
    (G : LayeredDAG L Node R) (p : Fin (L + 1) → Node) :
    G.pathWeight p = G.init (p 0) * ∏ l : Fin L, G.weight l (p l.castSucc) (p l.succ) := by rfl

/-- Prefix path weight up to level `k ≤ L`. -/
private def prefixPathWeight {L : ℕ} {Node : Type*} {R : Type*} [CommSemiring R]
    (G : LayeredDAG L Node R) (k : ℕ) (hk : k ≤ L) (p : Fin (k + 1) → Node) : R :=
  G.init (p 0) *
    ∏ j : Fin k, G.weight ⟨j.val, by omega⟩ (p ⟨j.val, by omega⟩) (p ⟨j.val + 1, by omega⟩)

private theorem prefixPathWeight_zero {L : ℕ} {Node : Type*} {R : Type*} [CommSemiring R]
    (G : LayeredDAG L Node R) (h0 : 0 ≤ L) (p : Fin 1 → Node) :
    prefixPathWeight G 0 h0 p = G.init (p 0) := by
  simp [prefixPathWeight]

private theorem prefixPathWeight_succ {L : ℕ} {Node : Type*} {R : Type*} [CommSemiring R]
    (G : LayeredDAG L Node R) (l : Fin L) (p : Fin (l.val + 2) → Node) :
    prefixPathWeight G (l.val + 1) (by omega) p =
      prefixPathWeight G l.val (by omega) (fun j ↦ p ⟨j.val, by omega⟩) *
        G.weight l (p ⟨l.val, by omega⟩) (p ⟨l.val + 1, by omega⟩) := by
  dsimp only [prefixPathWeight]
  rw [mul_assoc, Fin.prod_univ_castSucc]
  rfl

private theorem nodeVal_eq_sum_prefixPaths {L : ℕ} {Node : Type*} {R : Type*}
    [Fintype Node] [DecidableEq Node] [CommSemiring R] (G : LayeredDAG L Node R) :
    ∀ (k : ℕ) (hk : k ≤ L) (v : Node),
      G.nodeVal ⟨k, by omega⟩ v =
        ∑ p : {p : Fin (k + 1) → Node // p ⟨k, by omega⟩ = v},
          prefixPathWeight G k hk p.1 := by
  intro k
  induction k with
  | zero =>
    intro hk v
    have h0 : (⟨0, by omega⟩ : Fin (L + 1)) = 0 := rfl
    rw [h0, LayeredDAG.nodeVal_zero]
    let p0 : {p : Fin 1 → Node // p ⟨0, Nat.zero_lt_one⟩ = v} := ⟨fun _ ↦ v, rfl⟩
    have huniv :
        (Finset.univ : Finset {p : Fin 1 → Node // p ⟨0, Nat.zero_lt_one⟩ = v}) = {p0} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun p _ ↦ ?_⟩
      ext ⟨j, hj⟩
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      exact p.2
    change G.init v = ∑ p : {p : Fin 1 → Node // p ⟨0, by omega⟩ = v},
      prefixPathWeight G 0 hk p.1
    rw [huniv, Finset.sum_singleton, prefixPathWeight_zero]
  | succ k ih =>
    intro hk w
    let l : Fin L := ⟨k, by omega⟩
    have hsucc : (⟨k + 1, by omega⟩ : Fin (L + 1)) = l.succ := rfl
    have hcast : (⟨k, by omega⟩ : Fin (L + 1)) = l.castSucc := rfl
    rw [hsucc, LayeredDAG.nodeVal_succ, ← hcast]
    simp_rw [ih (by omega), Finset.sum_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun s : Σ a : Node, {p : Fin (k + 1) → Node // p ⟨k, by omega⟩ = a} ↦
        (⟨fun j ↦ if h : j.val ≤ k then s.2.1 ⟨j.val, by omega⟩ else w, by simp⟩ :
          {p : Fin (k + 2) → Node // p ⟨k + 1, by omega⟩ = w}))
      (fun p : {p : Fin (k + 2) → Node // p ⟨k + 1, by omega⟩ = w} ↦
        (⟨p.1 ⟨k, by omega⟩, ⟨fun j ↦ p.1 ⟨j.val, by omega⟩, rfl⟩⟩ :
          Σ a : Node, {p : Fin (k + 1) → Node // p ⟨k, by omega⟩ = a}))
      ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _; exact Finset.mem_univ _
    · intro s _
      have h1 : (if h : k ≤ k then s.2.1 ⟨k, by omega⟩ else w) = s.1 := by
        simpa using s.2.2
      refine Sigma.ext h1 ?_
      refine Subtype.heq_iff_coe_eq (fun _ ↦ by simp [s.2.2]) |>.mpr ?_
      ext j
      have hj : j.val ≤ k := by omega
      simp [hj]
    · intro p _
      ext ⟨j, hj⟩
      dsimp only
      split_ifs with h
      · rfl
      · have hjeq : j = k + 1 := by omega
        subst hjeq
        exact p.2.symm
    · intro s _
      rw [prefixPathWeight_succ G l]
      congr 1
      · congr 1
        ext j
        have hj : j.val ≤ k := by omega
        simp [hj]
      · have hnot : ¬ k + 1 ≤ k := by omega
        dsimp only [l]
        simp [hnot, s.2.2]

/-- Dynamic-programming evaluation of a `LayeredDAG` equals the sum of path weights over all
complete paths from level `0` to level `L`. -/
theorem LayeredDAG.totalVal_eq_sum_paths {L : ℕ} {Node : Type*} {R : Type*}
    [Fintype Node] [CommSemiring R] (G : LayeredDAG L Node R) :
    G.totalVal = ∑ p : Fin (L + 1) → Node, G.pathWeight p := by
  classical
  rw [LayeredDAG.totalVal]
  have hlast : Fin.last L = ⟨L, by omega⟩ := rfl
  rw [hlast]
  simp_rw [nodeVal_eq_sum_prefixPaths G L le_rfl]
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun s : Σ v : Node, {p : Fin (L + 1) → Node // p ⟨L, by omega⟩ = v} ↦ s.2.1)
    (fun p : Fin (L + 1) → Node ↦
      (⟨p ⟨L, by omega⟩, ⟨p, rfl⟩⟩ : Σ v : Node, {p : Fin (L + 1) → Node // p ⟨L, by omega⟩ = v}))
    ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro _ _; exact Finset.mem_univ _
  · intro s _
    refine Sigma.ext s.2.2 ?_
    refine Subtype.heq_iff_coe_eq (fun _ ↦ by simp [s.2.2]) |>.mpr rfl
  · intro p _
    rfl
  · intro s _
    rfl

/-- Node-merging invariance (`main.tex:74`): if two distinct nodes `u, v` at level `k` have
identical outgoing edge weights to every node at level `k + 1`, merging `v` into `u` (redirecting
all incoming weight to `u` and zeroing `v`) leaves the total DAG value unchanged. -/
theorem LayeredDAG.merge_nodes_invariant {L : ℕ} {Node : Type*} {R : Type*}
    [Fintype Node] [DecidableEq Node] [CommSemiring R]
    (G : LayeredDAG L Node R) (k : Fin L) (u v : Node) (huv : u ≠ v)
    (hout : ∀ w : Node, G.weight k u w = G.weight k v w) :
    let G' : LayeredDAG L Node R :=
      { init := fun x ↦
          if k.castSucc = 0 then
            if x = u then G.init u + G.init v else if x = v then 0 else G.init x
          else G.init x
        weight := fun l a b ↦
          if l.succ = k.castSucc then
            if b = u then G.weight l a u + G.weight l a v else if b = v then 0 else G.weight l a b
          else G.weight l a b }
    G'.totalVal = G.totalVal := by
  intro G'
  rw [LayeredDAG.totalVal_eq_sum_paths, LayeredDAG.totalVal_eq_sum_paths]
  let P := Fin (L + 1) → Node
  have hsplit :
      ∀ (f : P → R),
        ∑ p : P, f p =
          (∑ p ∈ Finset.univ.filter (fun p : P ↦ p k.castSucc = u),
              (f p + f (Function.update p k.castSucc v))) +
            ∑ p ∈ Finset.univ.filter (fun p : P ↦ p k.castSucc ≠ u ∧ p k.castSucc ≠ v), f p := by
    intro f
    have hpart :
        (Finset.univ : Finset P) =
          Finset.univ.filter (fun p : P ↦ p k.castSucc = u) ∪
            (Finset.univ.filter (fun p : P ↦ p k.castSucc = v) ∪
              Finset.univ.filter (fun p : P ↦ p k.castSucc ≠ u ∧ p k.castSucc ≠ v)) := by
      ext p
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      by_cases h1 : p k.castSucc = u
      · exact Or.inl h1
      · by_cases h2 : p k.castSucc = v
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
    have hdisj1 :
        Disjoint (Finset.univ.filter (fun p : P ↦ p k.castSucc = u))
          (Finset.univ.filter (fun p : P ↦ p k.castSucc = v) ∪
            Finset.univ.filter (fun p : P ↦ p k.castSucc ≠ u ∧ p k.castSucc ≠ v)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hp1 hp2
      rcases hp2 with h2 | ⟨h2, _⟩
      · exact huv (hp1.symm.trans h2)
      · exact h2 hp1
    have hdisj2 :
        Disjoint (Finset.univ.filter (fun p : P ↦ p k.castSucc = v))
          (Finset.univ.filter (fun p : P ↦ p k.castSucc ≠ u ∧ p k.castSucc ≠ v)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact hp2.2 hp1
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, ← add_assoc]
    simp only [Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_nbij'
      (fun p ↦ Function.update p k.castSucc u)
      (fun p ↦ Function.update p k.castSucc v)
      ?_ ?_ ?_ ?_ ?_
    · intro p _
      simp
    · intro p _
      simp
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      ext l
      by_cases hl : l = k.castSucc
      · subst hl; simp [hp]
      · simp [hl]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      ext l
      by_cases hl : l = k.castSucc
      · subst hl; simp [hp]
      · simp [hl]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      congr 1
      ext l
      by_cases hl : l = k.castSucc
      · subst hl; simp [hp]
      · simp [hl]
  have hG'_init_u (hk0 : k.castSucc = 0) : G'.init u = G.init u + G.init v := by
    simp [G', hk0]
  have hG'_init_v (hk0 : k.castSucc = 0) : G'.init v = 0 := by
    simp [G', hk0, huv.symm]
  have hG'_init_other {x : Node} (hxu : x ≠ u) (hxv : x ≠ v) : G'.init x = G.init x := by
    dsimp [G']
    split_ifs <;> tauto
  have hG'_weight_u {l : Fin L} (hl : l.succ = k.castSucc) (a : Node) :
      G'.weight l a u = G.weight l a u + G.weight l a v := by
    simp [G', hl]
  have hG'_weight_v {l : Fin L} (hl : l.succ = k.castSucc) (a : Node) :
      G'.weight l a v = 0 := by
    simp [G', hl, huv.symm]
  have hG'_weight_ne {l : Fin L} (hl : l.succ ≠ k.castSucc) (a b : Node) :
      G'.weight l a b = G.weight l a b := by
    simp [G', hl]
  have hG'_weight_other (l : Fin L) (a : Node) {b : Node} (hbu : b ≠ u) (hbv : b ≠ v) :
      G'.weight l a b = G.weight l a b := by
    dsimp [G']
    split_ifs <;> tauto
  rw [hsplit G'.pathWeight, hsplit G.pathWeight]
  congr 1
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hv_zero : G'.pathWeight (Function.update p k.castSucc v) = 0 := by
      dsimp only [LayeredDAG.pathWeight]
      by_cases hk0 : k.castSucc = 0
      · have h0 : Function.update p k.castSucc v 0 = v := by rw [← hk0]; simp
        rw [h0, hG'_init_v hk0, zero_mul]
      · have hkpos : 0 < k.val := by
          by_contra hle
          apply hk0
          ext; simp [Fin.val_castSucc]; omega
        let l0 : Fin L := ⟨k.val - 1, by omega⟩
        have hl0_succ : l0.succ = k.castSucc := by ext; simp [l0, Fin.val_castSucc]; omega
        have hterm : G'.weight l0 (Function.update p k.castSucc v l0.castSucc)
            (Function.update p k.castSucc v l0.succ) = 0 := by
          rw [hl0_succ, Function.update_self]
          exact hG'_weight_v hl0_succ _
        have hprod0 :
            ∏ l : Fin L, G'.weight l (Function.update p k.castSucc v l.castSucc)
              (Function.update p k.castSucc v l.succ) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ l0) hterm
        rw [hprod0, mul_zero]
    rw [hv_zero, add_zero]
    dsimp only [LayeredDAG.pathWeight]
    by_cases hk0 : k.castSucc = 0
    · have hpu : p 0 = u := hk0 ▸ hp
      have hupd0 : Function.update p k.castSucc v 0 = v := by rw [← hk0]; simp
      have hprod_p :
          (∏ l : Fin L, G'.weight l (p l.castSucc) (p l.succ)) =
            ∏ l : Fin L, G.weight l (p l.castSucc) (p l.succ) := by
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        have hne_succ : l.succ ≠ k.castSucc := by
          rw [hk0]; exact Fin.succ_ne_zero l
        exact hG'_weight_ne hne_succ _ _
      have hprod_upd :
          (∏ l : Fin L, G.weight l (p l.castSucc) (p l.succ)) =
            ∏ l : Fin L, G.weight l (Function.update p k.castSucc v l.castSucc)
              (Function.update p k.castSucc v l.succ) := by
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        have hne_succ : l.succ ≠ k.castSucc := by
          rw [hk0]; exact Fin.succ_ne_zero l
        rw [Function.update_of_ne hne_succ]
        by_cases hcast : l.castSucc = k.castSucc
        · have hlk : l = k := Fin.castSucc_injective _ hcast
          subst hlk
          rw [hp, Function.update_self, hout (p l.succ)]
        · rw [Function.update_of_ne hcast]
      rw [hpu, hG'_init_u hk0, hupd0, add_mul, hprod_p, ← hprod_upd]
    · have hkpos : 0 < k.val := by
        by_contra hle
        apply hk0
        ext; simp [Fin.val_castSucc]; omega
      let l0 : Fin L := ⟨k.val - 1, by omega⟩
      have hl0_succ : l0.succ = k.castSucc := by ext; simp [l0, Fin.val_castSucc]; omega
      have h0_ne : (0 : Fin (L + 1)) ≠ k.castSucc := Ne.symm hk0
      have hinit_eq : G'.init (p 0) = G.init (p 0) := by simp [G', hk0]
      have hl0_cast_ne : l0.castSucc ≠ k.castSucc := by
        intro h; have := congrArg Fin.val h; simp [l0, Fin.val_castSucc] at this; omega
      have hrest_p :
          (∏ l ∈ Finset.univ.erase l0, G'.weight l (p l.castSucc) (p l.succ)) =
            ∏ l ∈ Finset.univ.erase l0, G.weight l (p l.castSucc) (p l.succ) := by
        refine Finset.prod_congr rfl fun l hl ↦ ?_
        have hll0 : l ≠ l0 := (Finset.mem_erase.mp hl).1
        have hne_succ : l.succ ≠ k.castSucc := by
          intro h
          apply hll0
          ext
          have hv := congrArg Fin.val h
          simp [l0, Fin.val_castSucc] at hv ⊢
          omega
        exact hG'_weight_ne hne_succ _ _
      have hrest_upd :
          (∏ l ∈ Finset.univ.erase l0, G.weight l (p l.castSucc) (p l.succ)) =
            ∏ l ∈ Finset.univ.erase l0,
              G.weight l (Function.update p k.castSucc v l.castSucc)
                (Function.update p k.castSucc v l.succ) := by
        refine Finset.prod_congr rfl fun l hl ↦ ?_
        have hll0 : l ≠ l0 := (Finset.mem_erase.mp hl).1
        have hne_succ : l.succ ≠ k.castSucc := by
          intro h
          apply hll0
          ext
          have hv := congrArg Fin.val h
          simp [l0, Fin.val_castSucc] at hv ⊢
          omega
        rw [Function.update_of_ne hne_succ]
        by_cases hcast : l.castSucc = k.castSucc
        · have hlk : l = k := Fin.castSucc_injective _ hcast
          subst hlk
          rw [hp, Function.update_self, hout (p l.succ)]
        · rw [Function.update_of_ne hcast]
      rw [hinit_eq, Function.update_of_ne h0_ne, ← mul_add]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l0),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l0),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l0),
        hl0_succ, hp, Function.update_self, Function.update_of_ne hl0_cast_ne,
        hG'_weight_u hl0_succ, add_mul, hrest_p, ← hrest_upd]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    dsimp only [LayeredDAG.pathWeight]
    congr 1
    · by_cases hk0 : k.castSucc = 0
      · have hpu : p 0 ≠ u := fun h ↦ hp.1 (hk0.symm ▸ h)
        have hpv : p 0 ≠ v := fun h ↦ hp.2 (hk0.symm ▸ h)
        exact hG'_init_other hpu hpv
      · simp [G', hk0]
    · refine Finset.prod_congr rfl fun l _ ↦ ?_
      by_cases hsucc : l.succ = k.castSucc
      · have hpu : p l.succ ≠ u := fun h ↦ hp.1 (hsucc ▸ h)
        have hpv : p l.succ ≠ v := fun h ↦ hp.2 (hsucc ▸ h)
        exact hG'_weight_other l (p l.castSucc) hpu hpv
      · exact hG'_weight_ne hsucc (p l.castSucc) (p l.succ)

end

end Papers.arxiv_2309_13774
