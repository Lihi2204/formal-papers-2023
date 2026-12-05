module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keita Mizugaki, Shoei Takahashi,
   Hikaru Manabe, Aoi Murakami, and Ryohei Miyadera, "Games of Nim with Dynamic Restrictions",
   arXiv:2311.18523 (2023-11-30, icjtemplate.tex), https://arxiv.org/abs/2311.18523. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Combinatorics.ImpartialGame.Remoteness

/-!
# Turn-Dependent Restricted Nim

This module formalizes Section 1 (the P/N-position game-digraph bridge) and Section 2 ("When
Restriction Depends on the Turns") of Keita Mizugaki, Shoei Takahashi, Hikaru Manabe, Aoi Murakami,
and Ryohei Miyadera, *Games of Nim with Dynamic Restrictions*
(`icjtemplate.tex`, arXiv:2311.18523).

In the turn-dependent restricted Nim game parametrized by a monotonically increasing function
`f : ℕ+ → ℕ+`, a position is a pair `p = (x, k) : ℕ × ℕ+` consisting of `x ≥ 0` remaining stones
and turn index `k ≥ 1`. At turn `k`, the player to move must remove `t` stones with
`1 ≤ t ≤ min x (f k)`, transitioning to `(x - t, k + 1)`. We model the game directly on Mathlib's
`Digraph (ℕ × ℕ+)` via `turnNimDigraph f`, prove well-foundedness of the reverse move relation and
out-locally finiteness, and classify all P-positions and N-positions via `Digraph.IsPPosition` and
`Digraph.IsNPosition`.

Notation alignment: non-negative integers `ℤ_{≥ 0}` are modeled by `ℕ`, positive integers
`ℕ = {1, 2, ...}` by `ℕ+`, and weak monotonicity `hf : Monotone f` suffices throughout (strictly
generalizing strict monotonicity and covering constant bounds such as Bachet subtraction games). In
`turnPLower` and `turnPUpper`, the shifted index `k.1 + 2 * (t - 1)` agrees with `k.1 + 2 * t - 2`
for all `1 ≤ t` while staying positive on all `t : ℕ`, and `turnPBlock f k 0 = {(0, k)}` fixes the
turn parameter `k : ℕ+`.

## Main declarations

- `turnMove`, `turnMove_def`, `mem_turnMove_iff`, `turnMove_zero`, `turnMove_pair_iff`
- `turnNimDigraph`, `turnNimDigraph_def`, `turnNimDigraph_adj`, `outNeighborSet_turnNimDigraph`,
  `isSink_turnNimDigraph_iff`, `turnNimDigraph_wellFounded_flip`,
  `turnNimDigraph_isOutLocallyFinite`
- `turnPLower`, `turnPUpper`, `turnPLower_le_turnPUpper`, `turnPBlock`, `turnPBlock_zero`,
  `turnPTurn`, `turnPSet`
- `turnPUpper_lt_turnPLower_succ`, `turnPBlock_lt_succ`
- `disjoint_turnMove_turnPTurn`, `turnMove_inter_turnPTurn_eq_empty`,
  `turnMove_inter_turnPSet_eq_empty`
- `nonempty_turnMove_inter_turnPTurn`, `nonempty_turnMove_inter_turnPSet`
- `isPPosition_turnNimDigraph_iff`, `isNPosition_turnNimDigraph_iff`
- `benchmark_id_turnOne_positions`, `benchmark_double_turnTwo_positions`,
  `benchmark_const_two_positions`

## Source correspondence

- `icjtemplate.tex`:
  - Section 1: `Digraph.IsPPosition`, `Digraph.IsNPosition` on
    `turnNimDigraph f`.
  - Section 2, Definitions: `turnMove`, `turnMove_zero`, `turnMove_pair_iff`, `turnNimDigraph`,
    `isSink_turnNimDigraph_iff`, `turnNimDigraph_wellFounded_flip`,
    `turnNimDigraph_isOutLocallyFinite`.
  - Section 2, P-position blocks (`\label{defofpkng}`, Remark 2.1): `turnPLower`, `turnPUpper`,
    `turnPBlock`, `turnPBlock_zero`, `turnPTurn`, `turnPSet`.
  - `\label{comparenn1}`: `turnPUpper_lt_turnPLower_succ`, `turnPBlock_lt_succ`.
  - `\label{fromptononp}`: `disjoint_turnMove_turnPTurn`, `turnMove_inter_turnPTurn_eq_empty`,
    `turnMove_inter_turnPSet_eq_empty`.
  - `\label{fromntopp}`: `nonempty_turnMove_inter_turnPTurn`, `nonempty_turnMove_inter_turnPSet`.
  - `\label{theoremformizugaki}`: `isPPosition_turnNimDigraph_iff`,
    `isNPosition_turnNimDigraph_iff`.
-/

@[expose] public section

open Function Set

namespace Papers.arxiv_2311_18523

section GameDigraph

/-- The set of positions reachable in a single legal move from `p = (x, k)` in the turn-dependent
restricted Nim game governed by `f : ℕ+ → ℕ+`. At turn `k`, between `1` and `min x (f k)` stones
may be removed, advancing the turn to `k + 1`. -/
def turnMove (f : ℕ+ → ℕ+) (p : ℕ × ℕ+) : Set (ℕ × ℕ+) :=
  {q | ∃ t : ℕ, 1 ≤ t ∧ t ≤ p.1 ∧ t ≤ (f p.2 : ℕ) ∧ q = (p.1 - t, p.2 + 1)}

/-- Definitional unfolding of `turnMove`. -/
lemma turnMove_def (f : ℕ+ → ℕ+) (p : ℕ × ℕ+) :
    turnMove f p =
      {q | ∃ t : ℕ, 1 ≤ t ∧ t ≤ p.1 ∧ t ≤ (f p.2 : ℕ) ∧ q = (p.1 - t, p.2 + 1)} := rfl

/-- Membership characterization for `turnMove`. -/
@[simp, grind =] theorem mem_turnMove_iff {f : ℕ+ → ℕ+} {p q : ℕ × ℕ+} :
    q ∈ turnMove f p ↔
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ p.1 ∧ t ≤ (f p.2 : ℕ) ∧ q = (p.1 - t, p.2 + 1) := .rfl

/-- No legal moves are available from a terminal zero-stone position `(0, k)`. -/
@[simp] theorem turnMove_zero (f : ℕ+ → ℕ+) (k : ℕ+) : turnMove f (0, k) = ∅ := by
  ext q
  simp only [mem_turnMove_iff, mem_empty_iff_false, iff_false]
  rintro ⟨t, ht1, ht0, -⟩
  omega

/-- Characterization of legal moves from `(u, k)` in terms of removing `1 ≤ t ≤ min u (f k)`
stones (also covering `u = 0`, where the range `1 ≤ t ≤ 0` is empty). -/
theorem turnMove_pair_iff {f : ℕ+ → ℕ+} {u : ℕ} {k : ℕ+} {q : ℕ × ℕ+} :
    q ∈ turnMove f (u, k) ↔
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ min u (f k : ℕ) ∧ q = (u - t, k + 1) := by
  simp only [mem_turnMove_iff, le_min_iff]
  exact ⟨fun ⟨t, ht1, htu, htf, hq⟩ ↦ ⟨t, ht1, ⟨htu, htf⟩, hq⟩,
    fun ⟨t, ht1, ⟨htu, htf⟩, hq⟩ ↦ ⟨t, ht1, htu, htf, hq⟩⟩

/-- Every legal move from `p` advances the turn coordinate to `p.2 + 1`. -/
theorem snd_eq_of_mem_turnMove {f : ℕ+ → ℕ+} {p q : ℕ × ℕ+} (hq : q ∈ turnMove f p) :
    q.2 = p.2 + 1 := by
  obtain ⟨t, -, -, -, rfl⟩ := (mem_turnMove_iff).mp hq
  rfl

/-- Every legal move from `p` strictly decreases the stone count. -/
theorem fst_lt_of_mem_turnMove {f : ℕ+ → ℕ+} {p q : ℕ × ℕ+} (hq : q ∈ turnMove f p) :
    q.1 < p.1 := by
  obtain ⟨t, ht1, htp, -, rfl⟩ := (mem_turnMove_iff).mp hq
  omega

/-- A position has at least one legal move if and only if its stone count is positive. -/
theorem turnMove_nonempty_iff {f : ℕ+ → ℕ+} {p : ℕ × ℕ+} :
    (turnMove f p).Nonempty ↔ 0 < p.1 := by
  constructor
  · rintro ⟨q, hq⟩
    have hlt := fst_lt_of_mem_turnMove hq
    omega
  · intro hp
    refine ⟨(p.1 - 1, p.2 + 1), (mem_turnMove_iff).mpr ?_⟩
    exact ⟨1, le_rfl, hp, (f p.2).pos, rfl⟩

/-- The impartial game digraph on `ℕ × ℕ+` for turn-dependent restricted Nim governed by
`f : ℕ+ → ℕ+`. -/
def turnNimDigraph (f : ℕ+ → ℕ+) : Digraph (ℕ × ℕ+) where
  Adj p q := q ∈ turnMove f p

/-- Definitional unfolding of `turnNimDigraph`. -/
lemma turnNimDigraph_def (f : ℕ+ → ℕ+) :
    turnNimDigraph f = ⟨fun p q ↦ q ∈ turnMove f p⟩ := rfl

/-- Adjacency in `turnNimDigraph f` coincides with membership in `turnMove f`. -/
@[simp, grind =] theorem turnNimDigraph_adj (f : ℕ+ → ℕ+) (p q : ℕ × ℕ+) :
    (turnNimDigraph f).Adj p q ↔ q ∈ turnMove f p := .rfl

/-- The out-neighborhood of `p` in `turnNimDigraph f` equals `turnMove f p`. -/
@[simp] theorem outNeighborSet_turnNimDigraph (f : ℕ+ → ℕ+) (p : ℕ × ℕ+) :
    (turnNimDigraph f).outNeighborSet p = turnMove f p := by
  ext q
  simp only [Digraph.mem_outNeighborSet_iff, turnNimDigraph_adj]

/-- A position in `turnNimDigraph f` is a terminal sink if and only if zero stones remain. -/
theorem isSink_turnNimDigraph_iff {f : ℕ+ → ℕ+} {p : ℕ × ℕ+} :
    (turnNimDigraph f).IsSink p ↔ p.1 = 0 := by
  rw [Digraph.isSink_iff]
  constructor
  · intro hs
    by_contra hp0
    obtain ⟨q, hq⟩ := turnMove_nonempty_iff.mpr (Nat.pos_of_ne_zero hp0)
    exact hs q ((turnNimDigraph_adj f p q).mpr hq)
  · intro hp0 q hq
    rw [turnNimDigraph_adj] at hq
    have hlt := fst_lt_of_mem_turnMove hq
    omega

/-- The reverse move relation of `turnNimDigraph f` is well-founded, since every legal move
strictly decreases the stone count `p.1`. -/
theorem turnNimDigraph_wellFounded_flip (f : ℕ+ → ℕ+) :
    WellFounded (flip (turnNimDigraph f).Adj) :=
  Digraph.wellFounded_flip_of_measure (f := Prod.fst) fun {_ _} huv ↦
    fst_lt_of_mem_turnMove ((turnNimDigraph_adj f _ _).mp huv)

/-- Every position in `turnNimDigraph f` has finitely many legal moves. -/
theorem turnNimDigraph_isOutLocallyFinite (f : ℕ+ → ℕ+) :
    (turnNimDigraph f).IsOutLocallyFinite := by
  rw [Digraph.isOutLocallyFinite_iff]
  intro p
  rw [outNeighborSet_turnNimDigraph]
  refine (((Finset.Icc 1 (f p.2 : ℕ)).image fun t ↦ (p.1 - t, p.2 + 1)).finite_toSet).subset ?_
  intro q hq
  obtain ⟨t, ht1, -, htf, rfl⟩ := (mem_turnMove_iff).mp hq
  simp only [Finset.coe_image, Finset.coe_Icc, mem_image, mem_Icc]
  exact ⟨t, ⟨ht1, htf⟩, rfl⟩

end GameDigraph

section PSetDefinitions

/-- The lower stone-count endpoint `∑ t ∈ Icc 1 n, (f (k + 2t - 2) + 1)` of the `n`-th block at
turn `k`. Using `k.1 + 2 * (t - 1)` avoids `ℕ` subtraction underflow while matching `k.1 + 2t - 2`
for all `1 ≤ t`. -/
def turnPLower (f : ℕ+ → ℕ+) (k : ℕ+) (n : ℕ) : ℕ :=
  ∑ t ∈ Finset.Icc 1 n, ((f ⟨k.1 + 2 * (t - 1), Nat.add_pos_left k.pos _⟩ : ℕ) + 1)

/-- The upper stone-count endpoint `∑ t ∈ Icc 1 n, (f (k + 2t - 1) + 1)` of the `n`-th block at
turn `k`. Using `k.1 + 2 * (t - 1) + 1` avoids `ℕ` subtraction underflow while matching
`k.1 + 2t - 1` for all `1 ≤ t`. -/
def turnPUpper (f : ℕ+ → ℕ+) (k : ℕ+) (n : ℕ) : ℕ :=
  ∑ t ∈ Finset.Icc 1 n, ((f ⟨k.1 + 2 * (t - 1) + 1, Nat.succ_pos _⟩ : ℕ) + 1)

/-- Definitional unfolding of `turnPLower`. -/
lemma turnPLower_def (f : ℕ+ → ℕ+) (k : ℕ+) (n : ℕ) :
    turnPLower f k n =
      ∑ t ∈ Finset.Icc 1 n, ((f ⟨k.1 + 2 * (t - 1), Nat.add_pos_left k.pos _⟩ : ℕ) + 1) := rfl

/-- Definitional unfolding of `turnPUpper`. -/
lemma turnPUpper_def (f : ℕ+ → ℕ+) (k : ℕ+) (n : ℕ) :
    turnPUpper f k n =
      ∑ t ∈ Finset.Icc 1 n, ((f ⟨k.1 + 2 * (t - 1) + 1, Nat.succ_pos _⟩ : ℕ) + 1) := rfl

/-- At `n = 0`, the lower block endpoint vanishes. -/
@[simp] theorem turnPLower_zero (f : ℕ+ → ℕ+) (k : ℕ+) : turnPLower f k 0 = 0 := by
  simp [turnPLower_def]

/-- At `n = 0`, the upper block endpoint vanishes. -/
@[simp] theorem turnPUpper_zero (f : ℕ+ → ℕ+) (k : ℕ+) : turnPUpper f k 0 = 0 := by
  simp [turnPUpper_def]

/-- Recurrence for `turnPLower` at `n + 1`. -/
@[simp] theorem turnPLower_succ (f : ℕ+ → ℕ+) (k : ℕ+) (n : ℕ) :
    turnPLower f k (n + 1) =
      turnPLower f k n + ((f ⟨k.1 + 2 * n, Nat.add_pos_left k.pos _⟩ : ℕ) + 1) := by
  rw [turnPLower_def, turnPLower_def, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
  simp

/-- Recurrence for `turnPUpper` at `n + 1`. -/
@[simp] theorem turnPUpper_succ (f : ℕ+ → ℕ+) (k : ℕ+) (n : ℕ) :
    turnPUpper f k (n + 1) =
      turnPUpper f k n + ((f ⟨k.1 + 2 * n + 1, Nat.succ_pos _⟩ : ℕ) + 1) := by
  rw [turnPUpper_def, turnPUpper_def, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
  simp

/-- Every block interval `[turnPLower f k n, turnPUpper f k n]` is non-empty when `f` is
monotone. -/
theorem turnPLower_le_turnPUpper {f : ℕ+ → ℕ+} (hf : Monotone f) (k : ℕ+) (n : ℕ) :
    turnPLower f k n ≤ turnPUpper f k n := by
  rw [turnPLower_def, turnPUpper_def]
  refine Finset.sum_le_sum fun t _ ↦ Nat.add_le_add_right ?_ 1
  exact hf (Subtype.mk_le_mk.mpr (by omega))

/-- Shifting the turn parameter from `k` to `k + 1` identifies the lower endpoint at `k + 1`
with the upper endpoint at `k`. -/
theorem turnPLower_add_one (f : ℕ+ → ℕ+) (k : ℕ+) (n : ℕ) :
    turnPLower f (k + 1) n = turnPUpper f k n := by
  rw [turnPLower_def, turnPUpper_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hk1 : (k + 1).1 = k.1 + 1 := rfl
  have hsub : (⟨(k + 1).1 + 2 * (t - 1), Nat.add_pos_left (k + 1).pos _⟩ : ℕ+) =
      ⟨k.1 + 2 * (t - 1) + 1, Nat.succ_pos _⟩ := by
    apply Subtype.ext
    dsimp only
    rw [hk1]
    omega
  exact congrArg (fun x ↦ (f x : ℕ) + 1) hsub

/-- Splitting off the `t = 1` term expresses `turnPLower f k (n + 1)` as
`(f k : ℕ) + 1 + turnPUpper f (k + 1) n`. -/
theorem turnPLower_succ_eq_add_turnPUpper (f : ℕ+ → ℕ+) (k : ℕ+) (n : ℕ) :
    turnPLower f k (n + 1) = (f k : ℕ) + 1 + turnPUpper f (k + 1) n := by
  induction n with
  | zero =>
    simp only [turnPLower_succ, turnPLower_zero, turnPUpper_zero, zero_add, add_zero, mul_zero]
    rfl
  | succ n ih =>
    rw [turnPLower_succ, ih, turnPUpper_succ]
    have hk1 : (k + 1).1 = k.1 + 1 := rfl
    have hidx : (⟨k.1 + 2 * (n + 1), Nat.add_pos_left k.pos _⟩ : ℕ+) =
        ⟨(k + 1).1 + 2 * n + 1, Nat.succ_pos _⟩ := by
      apply Subtype.ext
      dsimp only
      rw [hk1]
      omega
    rw [hidx]
    omega

/-- The lower endpoint `turnPLower f k n` grows by at least `2` per block index `n`. -/
theorem two_mul_le_turnPLower (f : ℕ+ → ℕ+) (k : ℕ+) (n : ℕ) :
    2 * n ≤ turnPLower f k n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [turnPLower_succ]
    have hfpos : 1 ≤ (f ⟨k.1 + 2 * n, Nat.add_pos_left k.pos _⟩ : ℕ) := PNat.pos _
    omega

/-- The `n`-th block of P-positions at turn `k` in the game governed by `f`:
`{(x, k) | turnPLower f k n ≤ x ∧ x ≤ turnPUpper f k n}`. -/
def turnPBlock (f : ℕ+ → ℕ+) (k : ℕ+) (n : ℕ) : Set (ℕ × ℕ+) :=
  {p | p.2 = k ∧ turnPLower f k n ≤ p.1 ∧ p.1 ≤ turnPUpper f k n}

/-- Definitional unfolding of `turnPBlock`. -/
lemma turnPBlock_def (f : ℕ+ → ℕ+) (k : ℕ+) (n : ℕ) :
    turnPBlock f k n = {p | p.2 = k ∧ turnPLower f k n ≤ p.1 ∧ p.1 ≤ turnPUpper f k n} := rfl

/-- Membership characterization for `turnPBlock`. -/
@[simp, grind =] theorem mem_turnPBlock_iff {f : ℕ+ → ℕ+} {k : ℕ+} {n : ℕ} {p : ℕ × ℕ+} :
    p ∈ turnPBlock f k n ↔ p.2 = k ∧ turnPLower f k n ≤ p.1 ∧ p.1 ≤ turnPUpper f k n := .rfl

/-- At block index `n = 0`, `turnPBlock f k 0` consists solely of `(0, k)`. -/
@[simp] theorem turnPBlock_zero (f : ℕ+ → ℕ+) (k : ℕ+) : turnPBlock f k 0 = {(0, k)} := by
  ext p
  rcases p with ⟨x, j⟩
  simp only [mem_turnPBlock_iff, turnPLower_zero, turnPUpper_zero, Nat.zero_le, true_and,
    Nat.le_zero, mem_singleton_iff, Prod.mk.injEq]
  tauto

/-- The set of all P-positions at turn `k` in the game governed by `f`. -/
def turnPTurn (f : ℕ+ → ℕ+) (k : ℕ+) : Set (ℕ × ℕ+) :=
  ⋃ n : ℕ, turnPBlock f k n

/-- Definitional unfolding of `turnPTurn`. -/
lemma turnPTurn_def (f : ℕ+ → ℕ+) (k : ℕ+) :
    turnPTurn f k = ⋃ n : ℕ, turnPBlock f k n := rfl

/-- Membership characterization for `turnPTurn`. -/
@[simp, grind =] theorem mem_turnPTurn_iff {f : ℕ+ → ℕ+} {k : ℕ+} {p : ℕ × ℕ+} :
    p ∈ turnPTurn f k ↔ ∃ n : ℕ, p ∈ turnPBlock f k n :=
  Set.mem_iUnion

/-- Every position in `turnPTurn f k` has turn coordinate `k`. -/
theorem snd_eq_of_mem_turnPTurn {f : ℕ+ → ℕ+} {k : ℕ+} {p : ℕ × ℕ+} (hp : p ∈ turnPTurn f k) :
    p.2 = k := by
  obtain ⟨_, hn⟩ := (mem_turnPTurn_iff).mp hp
  exact ((mem_turnPBlock_iff).mp hn).1

/-- Every terminal zero-stone position `(0, k)` belongs to `turnPTurn f k`. -/
theorem zero_pair_mem_turnPTurn (f : ℕ+ → ℕ+) (k : ℕ+) : (0, k) ∈ turnPTurn f k :=
  (mem_turnPTurn_iff).mpr ⟨0, by simp⟩

/-- The full predicted set `⋃ k, turnPTurn f k` of P-positions across all turns. -/
def turnPSet (f : ℕ+ → ℕ+) : Set (ℕ × ℕ+) :=
  ⋃ k : ℕ+, turnPTurn f k

/-- Definitional unfolding of `turnPSet`. -/
lemma turnPSet_def (f : ℕ+ → ℕ+) :
    turnPSet f = ⋃ k : ℕ+, turnPTurn f k := rfl

/-- Membership characterization for `turnPSet`. -/
@[simp, grind =] theorem mem_turnPSet_iff {f : ℕ+ → ℕ+} {p : ℕ × ℕ+} :
    p ∈ turnPSet f ↔ ∃ k : ℕ+, p ∈ turnPTurn f k :=
  Set.mem_iUnion

/-- A position `p` lies in `turnPSet f` if and only if it lies in `turnPTurn f p.2`. -/
theorem mem_turnPSet_iff_turnPTurn {f : ℕ+ → ℕ+} {p : ℕ × ℕ+} :
    p ∈ turnPSet f ↔ p ∈ turnPTurn f p.2 := by
  rw [mem_turnPSet_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ (snd_eq_of_mem_turnPTurn hk) ▸ hk, fun h ↦ ⟨p.2, h⟩⟩

end PSetDefinitions

section MainResults

/-- Successive P-position blocks at turn `k` are strictly separated:
`turnPUpper f k n < turnPLower f k (n + 1)`. -/
theorem turnPUpper_lt_turnPLower_succ {f : ℕ+ → ℕ+} (hf : Monotone f) (k : ℕ+) (n : ℕ) :
    turnPUpper f k n < turnPLower f k (n + 1) := by
  rw [turnPLower_succ_eq_add_turnPUpper]
  have hle : turnPUpper f k n ≤ turnPUpper f (k + 1) n := by
    rw [turnPUpper_def, turnPUpper_def]
    refine Finset.sum_le_sum fun t _ ↦ Nat.add_le_add_right ?_ 1
    have hk1 : (k + 1).1 = k.1 + 1 := rfl
    exact hf (Subtype.mk_le_mk.mpr (by rw [hk1]; omega))
  omega

/-- Any element of the `n`-th block at turn `k` has strictly fewer stones than any element of the
`(n + 1)`-st block at turn `k`. -/
theorem turnPBlock_lt_succ {f : ℕ+ → ℕ+} (hf : Monotone f) {k : ℕ+} {n u v : ℕ}
    (hu : (u, k) ∈ turnPBlock f k n) (hv : (v, k) ∈ turnPBlock f k (n + 1)) : u < v := by
  have hu_le : u ≤ turnPUpper f k n := ((mem_turnPBlock_iff).mp hu).2.2
  have hv_ge : turnPLower f k (n + 1) ≤ v := ((mem_turnPBlock_iff).mp hv).2.1
  exact lt_of_le_of_lt hu_le (lt_of_lt_of_le (turnPUpper_lt_turnPLower_succ hf k n) hv_ge)

/-- `turnPLower f k` is strictly monotone in the block index `n`. -/
theorem turnPLower_strictMono {f : ℕ+ → ℕ+} (hf : Monotone f) (k : ℕ+) :
    StrictMono (turnPLower f k) :=
  strictMono_nat_of_lt_succ fun n ↦
    lt_of_le_of_lt (turnPLower_le_turnPUpper hf k n) (turnPUpper_lt_turnPLower_succ hf k n)

/-- `turnPUpper f k` is strictly monotone in the block index `n`. -/
theorem turnPUpper_strictMono {f : ℕ+ → ℕ+} (hf : Monotone f) (k : ℕ+) :
    StrictMono (turnPUpper f k) :=
  strictMono_nat_of_lt_succ fun n ↦
    lt_of_lt_of_le (turnPUpper_lt_turnPLower_succ hf k n) (turnPLower_le_turnPUpper hf k (n + 1))

/-- For `m < n`, the upper endpoint of block `m` is strictly below the lower endpoint of block
`n`. -/
theorem turnPUpper_lt_turnPLower_of_lt {f : ℕ+ → ℕ+} (hf : Monotone f) (k : ℕ+) {m n : ℕ}
    (hmn : m < n) : turnPUpper f k m < turnPLower f k n := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = m + 1 + d := ⟨n - (m + 1), by omega⟩
  exact lt_of_lt_of_le (turnPUpper_lt_turnPLower_succ hf k m)
    ((turnPLower_strictMono hf k).monotone (by omega))

/-- Every legal move from a position `(x, k) ∈ turnPTurn f k` lands outside `turnPTurn f (k + 1)`.
-/
theorem disjoint_turnMove_turnPTurn {f : ℕ+ → ℕ+} (hf : Monotone f) {x : ℕ} {k : ℕ+}
    (hx : (x, k) ∈ turnPTurn f k) : Disjoint (turnMove f (x, k)) (turnPTurn f (k + 1)) := by
  rw [Set.disjoint_left]
  intro q hq_move hq_p
  obtain ⟨n, hxn⟩ := (mem_turnPTurn_iff).mp hx
  obtain ⟨-, hx_lo, hx_hi⟩ := (mem_turnPBlock_iff).mp hxn
  obtain ⟨t, ht1, htx, htf, rfl⟩ := (mem_turnMove_iff).mp hq_move
  dsimp only at htx htf
  obtain ⟨m, hqm⟩ := (mem_turnPTurn_iff).mp hq_p
  obtain ⟨-, hq_lo, hq_hi⟩ := (mem_turnPBlock_iff).mp hqm
  cases n with
  | zero =>
    rw [turnPUpper_zero] at hx_hi
    omega
  | succ r =>
    have hshift_lo : turnPLower f k (r + 1) = (f k : ℕ) + 1 + turnPUpper f (k + 1) r :=
      turnPLower_succ_eq_add_turnPUpper f k r
    have hshift_hi : turnPUpper f k (r + 1) = turnPLower f (k + 1) (r + 1) :=
      (turnPLower_add_one f k (r + 1)).symm
    have hgt : turnPUpper f (k + 1) r < x - t := by
      have : (f k : ℕ) + 1 + turnPUpper f (k + 1) r ≤ x := hshift_lo ▸ hx_lo
      omega
    have hlt : x - t < turnPLower f (k + 1) (r + 1) := by
      have : x ≤ turnPLower f (k + 1) (r + 1) := hshift_hi ▸ hx_hi
      omega
    rcases le_or_gt m r with hmr | hmr
    · have hle : turnPUpper f (k + 1) m ≤ turnPUpper f (k + 1) r :=
        (turnPUpper_strictMono hf (k + 1)).monotone hmr
      exact absurd hgt (not_lt_of_ge (hq_hi.trans hle))
    · have hle : turnPLower f (k + 1) (r + 1) ≤ turnPLower f (k + 1) m :=
        (turnPLower_strictMono hf (k + 1)).monotone hmr
      exact absurd hlt (not_lt_of_ge (hle.trans hq_lo))

/-- Intersection formulation of `disjoint_turnMove_turnPTurn`:
`turnMove f (x, k) ∩ turnPTurn f (k + 1) = ∅` whenever `(x, k) ∈ turnPTurn f k`. -/
theorem turnMove_inter_turnPTurn_eq_empty {f : ℕ+ → ℕ+} (hf : Monotone f) {x : ℕ} {k : ℕ+}
    (hx : (x, k) ∈ turnPTurn f k) : turnMove f (x, k) ∩ turnPTurn f (k + 1) = ∅ :=
  (disjoint_turnMove_turnPTurn hf hx).inter_eq

/-- No legal move from a position in `turnPSet f` lands in `turnPSet f`. -/
theorem turnMove_inter_turnPSet_eq_empty {f : ℕ+ → ℕ+} (hf : Monotone f) {p : ℕ × ℕ+}
    (hp : p ∈ turnPSet f) : turnMove f p ∩ turnPSet f = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro q ⟨hq_move, hq_p⟩
  have hp' : (p.1, p.2) ∈ turnPTurn f p.2 := mem_turnPSet_iff_turnPTurn.mp hp
  have hsnd : q.2 = p.2 + 1 := snd_eq_of_mem_turnMove hq_move
  have hq_turn : q ∈ turnPTurn f (p.2 + 1) := hsnd ▸ mem_turnPSet_iff_turnPTurn.mp hq_p
  exact (Set.disjoint_left.mp (disjoint_turnMove_turnPTurn hf hp')) hq_move hq_turn

/-- Every position `(x, k) ∉ turnPTurn f k` admits a legal move into `turnPTurn f (k + 1)`. -/
theorem nonempty_turnMove_inter_turnPTurn {f : ℕ+ → ℕ+} (hf : Monotone f) {x : ℕ} {k : ℕ+}
    (hx : (x, k) ∉ turnPTurn f k) : (turnMove f (x, k) ∩ turnPTurn f (k + 1)).Nonempty := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx (zero_pair_mem_turnPTurn f k)
  have hex : ∃ n : ℕ, x < turnPLower f k n :=
    ⟨x + 1, lt_of_lt_of_le (by omega) (two_mul_le_turnPLower f k (x + 1))⟩
  let n : ℕ := Nat.find hex
  have hn_lt : x < turnPLower f k n := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    rw [h0, turnPLower_zero] at hn_lt
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm_ge : turnPLower f k m ≤ x := by
    have hnot : ¬ x < turnPLower f k m := Nat.find_min hex (by omega)
    omega
  have hm_gt : turnPUpper f k m < x := by
    by_contra hx_le
    exact hx ((mem_turnPTurn_iff).mpr ⟨m, (mem_turnPBlock_iff).mpr ⟨rfl, hm_ge, by omega⟩⟩)
  have hx_lt_succ : x < turnPLower f k (m + 1) := hm ▸ hn_lt
  have hshift_lo : turnPLower f (k + 1) m = turnPUpper f k m := turnPLower_add_one f k m
  have hshift_hi : turnPLower f k (m + 1) = (f k : ℕ) + 1 + turnPUpper f (k + 1) m :=
    turnPLower_succ_eq_add_turnPUpper f k m
  have hlo_le : turnPLower f (k + 1) m ≤ x - 1 := by omega
  have hx_le_hi : x ≤ (f k : ℕ) + turnPUpper f (k + 1) m := by omega
  let y : ℕ := min (x - 1) (turnPUpper f (k + 1) m)
  let t : ℕ := x - y
  have hy_le_x : y ≤ x - 1 := min_le_left _ _
  have hy_le_U : y ≤ turnPUpper f (k + 1) m := min_le_right _ _
  have hL_le_U : turnPLower f (k + 1) m ≤ turnPUpper f (k + 1) m :=
    turnPLower_le_turnPUpper hf (k + 1) m
  have hL_le_y : turnPLower f (k + 1) m ≤ y := le_min hlo_le hL_le_U
  have hx_pos : 1 ≤ x := by omega
  have ht1 : 1 ≤ t := by omega
  have htx : t ≤ x := Nat.sub_le x y
  have htf : t ≤ (f k : ℕ) := by
    rcases le_total (x - 1) (turnPUpper f (k + 1) m) with hmin | hmin
    · have hy_eq : y = x - 1 := min_eq_left hmin
      have ht_eq : t = 1 := by change x - y = 1; omega
      rw [ht_eq]
      exact PNat.pos (f k)
    · have hy_eq : y = turnPUpper f (k + 1) m := min_eq_right hmin
      change x - y ≤ (f k : ℕ)
      omega
  have hxy : x - t = y := by change x - (x - y) = y; omega
  refine ⟨(y, k + 1), ?_, ?_⟩
  · exact (mem_turnMove_iff).mpr ⟨t, ht1, htx, htf, by rw [hxy]⟩
  · exact (mem_turnPTurn_iff).mpr ⟨m, (mem_turnPBlock_iff).mpr ⟨rfl, hL_le_y, hy_le_U⟩⟩

/-- Every position outside `turnPSet f` admits a legal move into `turnPSet f`. -/
theorem nonempty_turnMove_inter_turnPSet {f : ℕ+ → ℕ+} (hf : Monotone f) {p : ℕ × ℕ+}
    (hp : p ∉ turnPSet f) : (turnMove f p ∩ turnPSet f).Nonempty := by
  have hp' : (p.1, p.2) ∉ turnPTurn f p.2 := fun h ↦ hp (mem_turnPSet_iff_turnPTurn.mpr h)
  obtain ⟨q, hq_move, hq_turn⟩ := nonempty_turnMove_inter_turnPTurn hf hp'
  exact ⟨q, hq_move, (mem_turnPSet_iff).mpr ⟨p.2 + 1, hq_turn⟩⟩

/-- **Main classification theorem (P-positions)**: a position `p` is a P-position in
`turnNimDigraph f` if and only if `p ∈ turnPSet f`. -/
theorem isPPosition_turnNimDigraph_iff {f : ℕ+ → ℕ+} (hf : Monotone f) (p : ℕ × ℕ+) :
    (turnNimDigraph f).IsPPosition (turnNimDigraph_wellFounded_flip f) p ↔ p ∈ turnPSet f := by
  induction p using (turnNimDigraph_wellFounded_flip f).induction with
  | h p ih =>
    rw [Digraph.isPPosition_iff]
    constructor
    · intro hP
      by_contra hp
      obtain ⟨q, hq_move, hq_P⟩ := nonempty_turnMove_inter_turnPSet hf hp
      have hadj : (turnNimDigraph f).Adj p q := (turnNimDigraph_adj f p q).mpr hq_move
      exact hP q hadj ((ih q hadj).mpr hq_P)
    · intro hp q hadj
      have hq_move : q ∈ turnMove f p := (turnNimDigraph_adj f p q).mp hadj
      have hq_not_P : q ∉ turnPSet f := by
        intro hq_P
        have hmem : q ∈ turnMove f p ∩ turnPSet f := ⟨hq_move, hq_P⟩
        rw [turnMove_inter_turnPSet_eq_empty hf hp] at hmem
        exact hmem
      exact fun hq ↦ hq_not_P ((ih q hadj).mp hq)

/-- **Main classification theorem (N-positions)**: a position `p` is an N-position in
`turnNimDigraph f` if and only if `p ∉ turnPSet f`. -/
theorem isNPosition_turnNimDigraph_iff {f : ℕ+ → ℕ+} (hf : Monotone f) (p : ℕ × ℕ+) :
    (turnNimDigraph f).IsNPosition (turnNimDigraph_wellFounded_flip f) p ↔ p ∉ turnPSet f := by
  rw [Digraph.isNPosition_iff_not_isPPosition, isPPosition_turnNimDigraph_iff hf p]

end MainResults

section Benchmarks

private lemma mem_turnPSet_pair_iff {f : ℕ+ → ℕ+} {x : ℕ} {k : ℕ+} :
    (x, k) ∈ turnPSet f ↔ ∃ n : ℕ, turnPLower f k n ≤ x ∧ x ≤ turnPUpper f k n := by
  rw [mem_turnPSet_iff_turnPTurn, mem_turnPTurn_iff]
  simp

private lemma not_mem_turnPSet_of_bounds {f : ℕ+ → ℕ+} (hf : Monotone f) {x : ℕ} {k : ℕ+}
    {N : ℕ} (hN : x < turnPLower f k N)
    (hsmall : ∀ n : ℕ, n < N → ¬ (turnPLower f k n ≤ x ∧ x ≤ turnPUpper f k n)) :
    (x, k) ∉ turnPSet f := by
  rw [mem_turnPSet_pair_iff]
  rintro ⟨n, hlo, hhi⟩
  rcases lt_or_ge n N with hlt | hge
  · exact hsmall n hlt ⟨hlo, hhi⟩
  · have hle : turnPLower f k N ≤ turnPLower f k n :=
      (turnPLower_strictMono hf k).monotone hge
    omega

/-- Non-trivial benchmark for `f(k) = k` (`id : ℕ+ → ℕ+`): at turn `1`, `(0, 1)`, `(2, 1)`,
`(3, 1)`, `(6, 1)`, `(7, 1)`, `(8, 1)` are P-positions, while `(1, 1)`, `(4, 1)`, `(5, 1)` are
N-positions with explicit winning moves into `turnPTurn id 2`, and `(2, 1)` only moves outside
`turnPTurn id 2`. -/
theorem benchmark_id_turnOne_positions :
    let f : ℕ+ → ℕ+ := id
    let G := turnNimDigraph f
    let hwf := turnNimDigraph_wellFounded_flip f
    G.IsPPosition hwf (0, 1) ∧ G.IsPPosition hwf (2, 1) ∧ G.IsPPosition hwf (3, 1) ∧
    G.IsPPosition hwf (6, 1) ∧ G.IsPPosition hwf (7, 1) ∧ G.IsPPosition hwf (8, 1) ∧
    G.IsNPosition hwf (1, 1) ∧ G.IsNPosition hwf (4, 1) ∧ G.IsNPosition hwf (5, 1) ∧
    (0, 2) ∈ turnMove f (1, 1) ∩ turnPTurn f 2 ∧
    (3, 2) ∈ turnMove f (4, 1) ∩ turnPTurn f 2 ∧
    (4, 2) ∈ turnMove f (5, 1) ∩ turnPTurn f 2 ∧
    (1, 2) ∈ turnMove f (2, 1) ∧ (1, 2) ∉ turnPTurn f 2 := by
  have hf : Monotone (id : ℕ+ → ℕ+) := monotone_id
  have hL0 : turnPLower id 1 0 = 0 := by simp only [turnPLower_zero]
  have hU0 : turnPUpper id 1 0 = 0 := by simp only [turnPUpper_zero]
  have hL1 : turnPLower id 1 1 = 2 := by
    simp only [turnPLower_succ, turnPLower_zero, zero_add]; rfl
  have hU1 : turnPUpper id 1 1 = 3 := by
    simp only [turnPUpper_succ, turnPUpper_zero, zero_add]; rfl
  have hL2 : turnPLower id 1 2 = 6 := by
    simp only [turnPLower_succ, turnPLower_zero, zero_add]; rfl
  have hU2 : turnPUpper id 1 2 = 8 := by
    simp only [turnPUpper_succ, turnPUpper_zero, zero_add]; rfl
  have hL2_1 : turnPLower id 2 1 = 3 := by
    simp only [turnPLower_succ, turnPLower_zero, zero_add]; rfl
  have hU2_1 : turnPUpper id 2 1 = 4 := by
    simp only [turnPUpper_succ, turnPUpper_zero, zero_add]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isPPosition_turnNimDigraph_iff hf, mem_turnPSet_pair_iff]
    exact ⟨0, by omega, by omega⟩
  · rw [isPPosition_turnNimDigraph_iff hf, mem_turnPSet_pair_iff]
    exact ⟨1, by omega, by omega⟩
  · rw [isPPosition_turnNimDigraph_iff hf, mem_turnPSet_pair_iff]
    exact ⟨1, by omega, by omega⟩
  · rw [isPPosition_turnNimDigraph_iff hf, mem_turnPSet_pair_iff]
    exact ⟨2, by omega, by omega⟩
  · rw [isPPosition_turnNimDigraph_iff hf, mem_turnPSet_pair_iff]
    exact ⟨2, by omega, by omega⟩
  · rw [isPPosition_turnNimDigraph_iff hf, mem_turnPSet_pair_iff]
    exact ⟨2, by omega, by omega⟩
  · rw [isNPosition_turnNimDigraph_iff hf]
    refine not_mem_turnPSet_of_bounds hf (N := 1) (by omega) fun n hn ↦ ?_
    have : n = 0 := by omega
    subst this; omega
  · rw [isNPosition_turnNimDigraph_iff hf]
    refine not_mem_turnPSet_of_bounds hf (N := 2) (by omega) fun n hn ↦ ?_
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> omega
  · rw [isNPosition_turnNimDigraph_iff hf]
    refine not_mem_turnPSet_of_bounds hf (N := 2) (by omega) fun n hn ↦ ?_
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> omega
  · refine ⟨(mem_turnMove_iff).mpr ⟨1, le_rfl, le_rfl, le_rfl, rfl⟩, ?_⟩
    exact (mem_turnPTurn_iff).mpr ⟨0, by simp⟩
  · refine ⟨(mem_turnMove_iff).mpr ⟨1, le_rfl, by omega, le_rfl, rfl⟩, ?_⟩
    exact (mem_turnPTurn_iff).mpr ⟨1, (mem_turnPBlock_iff).mpr ⟨rfl, by omega, by omega⟩⟩
  · refine ⟨(mem_turnMove_iff).mpr ⟨1, le_rfl, by omega, le_rfl, rfl⟩, ?_⟩
    exact (mem_turnPTurn_iff).mpr ⟨1, (mem_turnPBlock_iff).mpr ⟨rfl, by omega, by omega⟩⟩
  · exact (mem_turnMove_iff).mpr ⟨1, le_rfl, by omega, le_rfl, rfl⟩
  · intro hmem
    have hp : (1, (2 : ℕ+)) ∈ turnPSet id := (mem_turnPSet_iff).mpr ⟨2, hmem⟩
    refine not_mem_turnPSet_of_bounds hf (x := 1) (k := 2) (N := 1) (by omega) (fun n hn ↦ ?_) hp
    have : n = 0 := by omega
    subst this
    simp only [turnPLower_zero, turnPUpper_zero]
    omega

/-- Non-trivial benchmark for `f(k) = 2 * k` at turn `k = 2`: `(0, 2)`, `(5, 2)`, `(6, 2)`,
`(7, 2)`, `(14, 2)`, `(18, 2)` are P-positions, while `(4, 2)`, `(8, 2)`, `(10, 2)` are
N-positions with a winning move `(10, 2) → (7, 3) ∈ turnPTurn f 3`, and every move from `(7, 2)`
misses `turnPTurn f 3`. -/
theorem benchmark_double_turnTwo_positions :
    let f : ℕ+ → ℕ+ := fun k ↦ 2 * k
    let G := turnNimDigraph f
    let hwf := turnNimDigraph_wellFounded_flip f
    G.IsPPosition hwf (0, 2) ∧ G.IsPPosition hwf (5, 2) ∧ G.IsPPosition hwf (6, 2) ∧
    G.IsPPosition hwf (7, 2) ∧ G.IsPPosition hwf (14, 2) ∧ G.IsPPosition hwf (18, 2) ∧
    G.IsNPosition hwf (4, 2) ∧ G.IsNPosition hwf (8, 2) ∧ G.IsNPosition hwf (10, 2) ∧
    (7, 3) ∈ turnMove f (10, 2) ∩ turnPTurn f 3 ∧
    turnMove f (7, 2) ∩ turnPTurn f 3 = ∅ := by
  let f : ℕ+ → ℕ+ := fun k ↦ 2 * k
  have hf : Monotone f := fun a b hab ↦ Nat.mul_le_mul_left 2 hab
  have hL0 : turnPLower f 2 0 = 0 := by simp only [turnPLower_zero]
  have hU0 : turnPUpper f 2 0 = 0 := by simp only [turnPUpper_zero]
  have hL1 : turnPLower f 2 1 = 5 := by
    simp only [turnPLower_succ, turnPLower_zero, zero_add, f]; rfl
  have hU1 : turnPUpper f 2 1 = 7 := by
    simp only [turnPUpper_succ, turnPUpper_zero, zero_add, f]; rfl
  have hL2 : turnPLower f 2 2 = 14 := by
    simp only [turnPLower_succ, turnPLower_zero, zero_add, f]; rfl
  have hU2 : turnPUpper f 2 2 = 18 := by
    simp only [turnPUpper_succ, turnPUpper_zero, zero_add, f]; rfl
  have hL3_1 : turnPLower f 3 1 = 7 := by
    simp only [turnPLower_succ, turnPLower_zero, zero_add, f]; rfl
  have hU3_1 : turnPUpper f 3 1 = 9 := by
    simp only [turnPUpper_succ, turnPUpper_zero, zero_add, f]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isPPosition_turnNimDigraph_iff hf, mem_turnPSet_pair_iff]
    exact ⟨0, by omega, by omega⟩
  · rw [isPPosition_turnNimDigraph_iff hf, mem_turnPSet_pair_iff]
    exact ⟨1, by omega, by omega⟩
  · rw [isPPosition_turnNimDigraph_iff hf, mem_turnPSet_pair_iff]
    exact ⟨1, by omega, by omega⟩
  · rw [isPPosition_turnNimDigraph_iff hf, mem_turnPSet_pair_iff]
    exact ⟨1, by omega, by omega⟩
  · rw [isPPosition_turnNimDigraph_iff hf, mem_turnPSet_pair_iff]
    exact ⟨2, by omega, by omega⟩
  · rw [isPPosition_turnNimDigraph_iff hf, mem_turnPSet_pair_iff]
    exact ⟨2, by omega, by omega⟩
  · rw [isNPosition_turnNimDigraph_iff hf]
    refine not_mem_turnPSet_of_bounds hf (N := 1) (by omega) fun n hn ↦ ?_
    have : n = 0 := by omega
    subst this; omega
  · rw [isNPosition_turnNimDigraph_iff hf]
    refine not_mem_turnPSet_of_bounds hf (N := 2) (by omega) fun n hn ↦ ?_
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> omega
  · rw [isNPosition_turnNimDigraph_iff hf]
    refine not_mem_turnPSet_of_bounds hf (N := 2) (by omega) fun n hn ↦ ?_
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> omega
  · refine ⟨(mem_turnMove_iff).mpr ⟨3, by omega, by omega, ?_, rfl⟩, ?_⟩
    · dsimp only [f]; decide
    · refine (mem_turnPTurn_iff).mpr ⟨1, (mem_turnPBlock_iff).mpr ⟨rfl, ?_, ?_⟩⟩
      · rw [hL3_1]
      · rw [hU3_1]; omega
  · refine turnMove_inter_turnPTurn_eq_empty hf
      ((mem_turnPTurn_iff).mpr ⟨1, (mem_turnPBlock_iff).mpr ⟨rfl, ?_, ?_⟩⟩)
    · rw [hL1]; omega
    · rw [hU1]

/-- Benchmark for the constant bound `f(k) = 2` (illustrating weak monotonicity `Monotone f` and
recovering the Bachet subtraction game `3 ∣ x`): `(0, 1)`, `(3, 1)`, `(6, 2)` are P-positions,
while `(1, 1)`, `(2, 1)`, `(4, 1)` are N-positions. -/
theorem benchmark_const_two_positions :
    let f : ℕ+ → ℕ+ := fun _ ↦ 2
    let G := turnNimDigraph f
    let hwf := turnNimDigraph_wellFounded_flip f
    G.IsPPosition hwf (0, 1) ∧ G.IsPPosition hwf (3, 1) ∧ G.IsPPosition hwf (6, 2) ∧
    G.IsNPosition hwf (1, 1) ∧ G.IsNPosition hwf (2, 1) ∧ G.IsNPosition hwf (4, 1) := by
  let f : ℕ+ → ℕ+ := fun _ ↦ 2
  have hf : Monotone f := fun _ _ _ ↦ le_rfl
  have hL : ∀ k n, turnPLower f k n = 3 * n := fun k n ↦ by
    induction n with
    | zero => simp only [turnPLower_zero, mul_zero]
    | succ n ih =>
      rw [turnPLower_succ, ih]
      simp only [f, PNat.val_ofNat]
      omega
  have hU : ∀ k n, turnPUpper f k n = 3 * n := fun k n ↦ by
    induction n with
    | zero => simp only [turnPUpper_zero, mul_zero]
    | succ n ih =>
      rw [turnPUpper_succ, ih]
      simp only [f, PNat.val_ofNat]
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isPPosition_turnNimDigraph_iff hf, mem_turnPSet_pair_iff]
    exact ⟨0, by rw [hL], by rw [hU]⟩
  · rw [isPPosition_turnNimDigraph_iff hf, mem_turnPSet_pair_iff]
    exact ⟨1, by rw [hL], by rw [hU]⟩
  · rw [isPPosition_turnNimDigraph_iff hf, mem_turnPSet_pair_iff]
    exact ⟨2, by rw [hL], by rw [hU]⟩
  · rw [isNPosition_turnNimDigraph_iff hf]
    refine not_mem_turnPSet_of_bounds hf (N := 1) (by rw [hL]; omega) fun n _ ↦ ?_
    rw [hL, hU]; omega
  · rw [isNPosition_turnNimDigraph_iff hf]
    refine not_mem_turnPSet_of_bounds hf (N := 1) (by rw [hL]; omega) fun n _ ↦ ?_
    rw [hL, hU]; omega
  · rw [isNPosition_turnNimDigraph_iff hf]
    refine not_mem_turnPSet_of_bounds hf (N := 2) (by rw [hL]; omega) fun n _ ↦ ?_
    rw [hL, hU]; omega

end Benchmarks

end Papers.arxiv_2311_18523
