module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keya Prakash, "Checking History-Determinism
   is NP-hard for Parity Automata", arXiv:2310.13498, https://arxiv.org/abs/2310.13498. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Finite Vertex-Labelled Two-Player Game Arenas and Attractors

Finite vertex-labelled two-player game arenas without dead ends, sub-arena restriction, attractor
sets, attractor ranks, and positional attractor strategies. Used in both Rabin game determinacy
(`RabinDeterminacy.lean`) and vertex-priority parity game Zielonka induction
(`ParityGameSolver.lean`).

## Main definitions

* `Papers.arxiv_2310_13498.VertexArena`: finite vertex-labelled game arena without dead ends.
* `Papers.arxiv_2310_13498.VertexArena.attr`: player-`p` attractor of a target set `T`.
* `Papers.arxiv_2310_13498.VertexArena.restrict`: sub-arena restricted to a closed subset `U`.
* `Papers.arxiv_2310_13498.VertexArena.attrStrat`: positional attractor strategy on
  `attr p T \ T`.

## Main results

* `Papers.arxiv_2310_13498.VertexArena.attrStep_attr`: `attr p T` is a fixed point of `attrStep`.
* `Papers.arxiv_2310_13498.VertexArena.attrStrat_reaches`: following `attrStrat p T` from any
  vertex in `attr p T` reaches `T` in finitely many steps while staying inside `attr p T`.
-/

public section

namespace Papers.arxiv_2310_13498

/-- A finite vertex-labelled two-player game arena without dead ends. -/
structure VertexArena (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Ownership of vertices: `true` for Eve, `false` for Adam. -/
  isEve : V → Bool
  /-- Outgoing neighbours of each vertex. -/
  edges : V → Finset V
  /-- Every vertex has at least one outgoing edge. -/
  nonempty_edges : ∀ v, (edges v).Nonempty

namespace VertexArena

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An infinite vertex play starting at `v₀` in arena `A`. -/
@[expose] def IsPlayFrom (A : VertexArena V) (v₀ : V) (π : ℕ → V) : Prop :=
  π 0 = v₀ ∧ ∀ n, π (n + 1) ∈ A.edges (π n)

/-- A globally valid positional strategy for Eve in `A`. -/
@[expose] def IsValidPosEve (A : VertexArena V) (σ : V → V) : Prop :=
  ∀ v, A.isEve v = true → σ v ∈ A.edges v

/-- A play `π` follows Eve's positional strategy `σ`. -/
@[expose] def FollowsPosEve (A : VertexArena V) (σ : V → V) (π : ℕ → V) : Prop :=
  ∀ n, A.isEve (π n) = true → π (n + 1) = σ (π n)

/-- A history-dependent strategy for Adam in `A` takes the strict history prefix `h : List V`
(vertices strictly before the current step) and the current vertex `v : V`, and chooses a
successor in `A.edges v`. -/
@[expose] def IsValidAdam (A : VertexArena V) (τ : List V → V → V) : Prop :=
  ∀ h v, A.isEve v = false → τ h v ∈ A.edges v

/-- A play `π` follows Adam's history-dependent strategy `τ`. -/
@[expose] def FollowsAdam (A : VertexArena V) (τ : List V → V → V) (π : ℕ → V) : Prop :=
  ∀ n, A.isEve (π n) = false → π (n + 1) = τ (List.ofFn fun i : Fin n ↦ π i.1) (π n)

/-- One step of the `p`-attractor operator (`p = true` for Eve, `p = false` for Adam). -/
@[expose] def attrStep (A : VertexArena V) (p : Bool) (S : Finset V) : Finset V :=
  S ∪ Finset.univ.filter fun v ↦
    (A.isEve v = p ∧ ∃ u ∈ A.edges v, u ∈ S) ∨
    (A.isEve v ≠ p ∧ ∀ u ∈ A.edges v, u ∈ S)

/-- `k`-step attractor of target set `T` for player `p`. -/
@[expose] def attrIter (A : VertexArena V) (p : Bool) (T : Finset V) : ℕ → Finset V
  | 0 => T
  | k + 1 => A.attrStep p (A.attrIter p T k)

/-- The full `p`-attractor of `T` in `A`. -/
@[expose] def attr (A : VertexArena V) (p : Bool) (T : Finset V) : Finset V :=
  A.attrIter p T (Fintype.card V)

/-- Monotonicity of `attrStep` with respect to inclusion. -/
theorem subset_attrStep (A : VertexArena V) (p : Bool) (S : Finset V) :
    S ⊆ A.attrStep p S := Finset.subset_union_left

/-- `attrIter` is monotone in the iteration count. -/
theorem attrIter_mono (A : VertexArena V) (p : Bool) (T : Finset V) {i j : ℕ} (hij : i ≤ j) :
    A.attrIter p T i ⊆ A.attrIter p T j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact Finset.Subset.rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact Finset.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (A.subset_attrStep p _)

/-- `T` is contained in `attr p T`. -/
theorem subset_attr (A : VertexArena V) (p : Bool) (T : Finset V) : T ⊆ A.attr p T :=
  A.attrIter_mono p T (Nat.zero_le _)

/-- `attr` is a fixed point of `attrStep`. -/
theorem attrStep_attr (A : VertexArena V) (p : Bool) (T : Finset V) :
    A.attrStep p (A.attr p T) = A.attr p T := by
  have hfixed : ∃ k ≤ Fintype.card V, A.attrStep p (A.attrIter p T k) = A.attrIter p T k := by
    by_contra hall
    push Not at hall
    have hcard : ∀ k ≤ Fintype.card V + 1, k ≤ (A.attrIter p T k).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hss : A.attrIter p T k ⊂ A.attrIter p T (k + 1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨A.subset_attrStep p _, (hall k (by omega)).symm⟩
        have hlt := Finset.card_lt_card hss
        have := ih (by omega)
        omega
    have hbig := hcard (Fintype.card V + 1) le_rfl
    have hle : (A.attrIter p T (Fintype.card V + 1)).card ≤ Fintype.card V :=
      Finset.card_le_univ _
    omega
  obtain ⟨k, hk, hfix⟩ := hfixed
  have heq : ∀ m, A.attrIter p T (k + m) = A.attrIter p T k := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      change A.attrStep p (A.attrIter p T (k + m)) = A.attrIter p T k
      rw [ih, hfix]
  have hcard_eq : A.attr p T = A.attrIter p T k := by
    unfold attr
    rw [← Nat.add_sub_of_le hk, heq]
  rw [hcard_eq, hfix]

/-- Every vertex owned by `p` outside `attr p T` has all outgoing edges outside `attr p T`. -/
theorem edges_subset_compl_attr_of_owner (A : VertexArena V) (p : Bool) (T : Finset V)
    {v : V} (hv : v ∉ A.attr p T) (ho : A.isEve v = p) :
    ∀ u ∈ A.edges v, u ∉ A.attr p T := by
  intro u hu huA
  apply hv
  rw [← A.attrStep_attr p T]
  exact Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ho, u, hu, huA⟩⟩)

/-- Every vertex owned by `!p` outside `attr p T` has at least one outgoing edge outside
`attr p T`. -/
theorem exists_edge_compl_attr_of_not_owner (A : VertexArena V) (p : Bool) (T : Finset V)
    {v : V} (hv : v ∉ A.attr p T) (ho : A.isEve v ≠ p) :
    ∃ u ∈ A.edges v, u ∉ A.attr p T := by
  by_contra hall
  push Not at hall
  apply hv
  rw [← A.attrStep_attr p T]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨ho, hall⟩⟩)

/-- Every vertex outside `attr p T` has at least one outgoing edge staying outside `attr p T`. -/
theorem exists_edge_compl_attr (A : VertexArena V) (p : Bool) (T : Finset V)
    {v : V} (hv : v ∉ A.attr p T) : ∃ u ∈ A.edges v, u ∉ A.attr p T := by
  by_cases ho : A.isEve v = p
  · obtain ⟨u, hu⟩ := A.nonempty_edges v
    exact ⟨u, hu, A.edges_subset_compl_attr_of_owner p T hv ho u hu⟩
  · exact A.exists_edge_compl_attr_of_not_owner p T hv ho

/-- Sub-arena obtained by restricting `A` to a subset `U` in which every vertex has a successor in
`U`. -/
@[expose] def restrict (A : VertexArena V) (U : Finset V)
    (hclosed : ∀ v ∈ U, ∃ u ∈ A.edges v, u ∈ U) : VertexArena { v : V // v ∈ U } where
  isEve v := A.isEve v.1
  edges v := Finset.univ.filter fun u : { x : V // x ∈ U } ↦ u.1 ∈ A.edges v.1
  nonempty_edges v := by
    obtain ⟨u, hu, huU⟩ := hclosed v.1 v.2
    exact ⟨⟨u, huU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩

/-- Membership in `edges` of `A.restrict U`. -/
theorem mem_restrict_edges (A : VertexArena V) (U : Finset V)
    (hclosed : ∀ v ∈ U, ∃ u ∈ A.edges v, u ∈ U) (v u : { v : V // v ∈ U }) :
    u ∈ (A.restrict U hclosed).edges v ↔ u.1 ∈ A.edges v.1 := by
  simp [restrict]

/-- The least iteration index `k` at which `v ∈ attrIter p T k`. -/
@[expose] noncomputable def attrRank (A : VertexArena V) (p : Bool) (T : Finset V) (v : V) : ℕ :=
  Nat.find (show ∃ k, v ∈ A.attrIter p T k ∨ k = Fintype.card V from ⟨Fintype.card V, Or.inr rfl⟩)

/-- If `v ∈ attr p T`, then `v ∈ attrIter p T (attrRank p T v)`. -/
theorem mem_attrIter_attrRank (A : VertexArena V) (p : Bool) (T : Finset V) {v : V}
    (hv : v ∈ A.attr p T) : v ∈ A.attrIter p T (A.attrRank p T v) := by
  have hspec := Nat.find_spec
    (show ∃ k, v ∈ A.attrIter p T k ∨ k = Fintype.card V from ⟨Fintype.card V, Or.inr rfl⟩)
  rcases hspec with h | h
  · exact h
  · unfold attrRank
    rw [h]
    exact hv

/-- `attrRank p T v = 0` iff `v ∈ T` (for `v ∈ attr p T`). -/
theorem attrRank_eq_zero_iff (A : VertexArena V) (p : Bool) (T : Finset V) {v : V}
    (hv : v ∈ A.attr p T) : A.attrRank p T v = 0 ↔ v ∈ T := by
  constructor
  · intro h0
    have := A.mem_attrIter_attrRank p T hv
    rwa [h0] at this
  · intro hvT
    have hle : A.attrRank p T v ≤ 0 := Nat.find_min' _ (Or.inl hvT)
    omega

/-- At any vertex `v ∈ attr p T \ T`, if `isEve v = p` there is a successor of strictly smaller
attractor rank; if `isEve v ≠ p` every successor has strictly smaller attractor rank. -/
theorem attrRank_step (A : VertexArena V) (p : Bool) (T : Finset V) {v : V}
    (hv : v ∈ A.attr p T) (hvT : v ∉ T) :
    (A.isEve v = p → ∃ u ∈ A.edges v, u ∈ A.attr p T ∧ A.attrRank p T u < A.attrRank p T v) ∧
    (A.isEve v ≠ p → ∀ u ∈ A.edges v, u ∈ A.attr p T ∧ A.attrRank p T u < A.attrRank p T v) := by
  have hrpos : 0 < A.attrRank p T v := Nat.pos_of_ne_zero fun h0 ↦
    hvT ((A.attrRank_eq_zero_iff p T hv).mp h0)
  set r := A.attrRank p T v - 1
  have hr_eq : r + 1 = A.attrRank p T v := by omega
  have hr_lt : r < A.attrRank p T v := by omega
  have hnot : v ∉ A.attrIter p T r := by
    have hmin := Nat.find_min
      (show ∃ k, v ∈ A.attrIter p T k ∨ k = Fintype.card V from ⟨Fintype.card V, Or.inr rfl⟩)
      hr_lt
    push Not at hmin
    exact hmin.1
  have hmem : v ∈ A.attrStep p (A.attrIter p T r) := by
    have := A.mem_attrIter_attrRank p T hv
    rw [← hr_eq] at this
    exact this
  have hfilt : v ∈ Finset.univ.filter fun x ↦
      (A.isEve x = p ∧ ∃ u ∈ A.edges x, u ∈ A.attrIter p T r) ∨
      (A.isEve x ≠ p ∧ ∀ u ∈ A.edges x, u ∈ A.attrIter p T r) :=
    (Finset.mem_union.mp hmem).resolve_left hnot
  have hcond := (Finset.mem_filter.mp hfilt).2
  have hle_card : r ≤ Fintype.card V := by
    have : A.attrRank p T v ≤ Fintype.card V := Nat.find_min' _ (Or.inr rfl)
    omega
  constructor
  · intro ho
    rcases hcond with ⟨_, u, hu, huS⟩ | ⟨hne, _⟩
    · refine ⟨u, hu, A.attrIter_mono p T hle_card huS, ?_⟩
      have hur : A.attrRank p T u ≤ r := Nat.find_min' _ (Or.inl huS)
      omega
    · exact absurd ho hne
  · intro hne u hu
    rcases hcond with ⟨ho, _⟩ | ⟨_, hall⟩
    · exact absurd ho hne
    · have huS := hall u hu
      refine ⟨A.attrIter_mono p T hle_card huS, ?_⟩
      have hur : A.attrRank p T u ≤ r := Nat.find_min' _ (Or.inl huS)
      omega

/-- Positional attractor strategy for player `p` on `attr p T \ T`. -/
@[expose] noncomputable def attrStrat (A : VertexArena V) (p : Bool) (T : Finset V) (v : V) :
    V := by
  classical
  exact if h : v ∈ A.attr p T ∧ v ∉ T ∧ A.isEve v = p then
    ((A.attrRank_step p T h.1 h.2.1).1 h.2.2).choose
  else
    (A.nonempty_edges v).choose

/-- `attrStrat` always picks a valid edge from `A.edges v`. -/
theorem attrStrat_mem_edges (A : VertexArena V) (p : Bool) (T : Finset V) (v : V) :
    A.attrStrat p T v ∈ A.edges v := by
  classical
  unfold attrStrat
  split_ifs with h
  · exact ((A.attrRank_step p T h.1 h.2.1).1 h.2.2).choose_spec.1
  · exact (A.nonempty_edges v).choose_spec

/-- `attrStrat` picks a valid edge strictly reducing `attrRank` on `attr p T \ T`. -/
theorem attrStrat_spec (A : VertexArena V) (p : Bool) (T : Finset V) {v : V}
    (hv : v ∈ A.attr p T) (hvT : v ∉ T) (ho : A.isEve v = p) :
    A.attrStrat p T v ∈ A.edges v ∧
      A.attrStrat p T v ∈ A.attr p T ∧
      A.attrRank p T (A.attrStrat p T v) < A.attrRank p T v := by
  classical
  have h : v ∈ A.attr p T ∧ v ∉ T ∧ A.isEve v = p := ⟨hv, hvT, ho⟩
  unfold attrStrat
  rw [dite_eq_left h]
  exact ((A.attrRank_step p T h.1 h.2.1).1 h.2.2).choose_spec

/-- Any play starting in `attr p T` that follows `attrStrat p T` at `p`-vertices outside `T`
reaches `T` in finitely many steps while staying inside `attr p T` until hitting `T`. -/
theorem attrStrat_reaches (A : VertexArena V) (p : Bool) (T : Finset V)
    {π : ℕ → V} (hplay : ∀ n, π (n + 1) ∈ A.edges (π n))
    (hfollow : ∀ n, π n ∈ A.attr p T → π n ∉ T → A.isEve (π n) = p →
      π (n + 1) = A.attrStrat p T (π n))
    {k : ℕ} (hk : π k ∈ A.attr p T) :
    ∃ m, π (k + m) ∈ T ∧ ∀ j ≤ m, π (k + j) ∈ A.attr p T := by
  suffices ∀ r k, π k ∈ A.attr p T → A.attrRank p T (π k) ≤ r →
      ∃ m, π (k + m) ∈ T ∧ ∀ j ≤ m, π (k + j) ∈ A.attr p T from
    this (A.attrRank p T (π k)) k hk le_rfl
  intro r
  induction r with
  | zero =>
    intro k hk hr
    have hT : π k ∈ T := (A.attrRank_eq_zero_iff p T hk).mp (Nat.eq_zero_of_le_zero hr)
    refine ⟨0, by simpa using hT, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := by omega
    simpa using hk
  | succ r ih =>
    intro k hk hr
    by_cases hT : π k ∈ T
    · refine ⟨0, by simpa using hT, fun j hj ↦ ?_⟩
      obtain rfl : j = 0 := by omega
      simpa using hk
    · have hnext : π (k + 1) ∈ A.attr p T ∧
          A.attrRank p T (π (k + 1)) < A.attrRank p T (π k) := by
        by_cases ho : A.isEve (π k) = p
        · rw [hfollow k hk hT ho]
          have hs := A.attrStrat_spec p T hk hT ho
          exact ⟨hs.2.1, hs.2.2⟩
        · exact (A.attrRank_step p T hk hT).2 ho (π (k + 1)) (hplay k)
      obtain ⟨m, hmT, hmA⟩ := ih (k + 1) hnext.1 (by omega)
      refine ⟨m + 1, ?_, fun j hj ↦ ?_⟩
      · rw [show k + (m + 1) = (k + 1) + m by omega]; exact hmT
      · cases j with
        | zero => simpa using hk
        | succ j =>
          rw [show k + (j + 1) = (k + 1) + j by omega]
          exact hmA j (by omega)

end VertexArena

end Papers.arxiv_2310_13498
