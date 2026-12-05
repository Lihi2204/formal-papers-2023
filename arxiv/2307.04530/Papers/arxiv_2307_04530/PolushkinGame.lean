module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Vereshchagin, "On information
   content in certain objects", arXiv:2307.04530 (v1), https://arxiv.org/abs/2307.04530v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Polushkin's `(r, a, b)`-Game on Integer Grid Triangles

This module formalizes Appendix A (Section 4) of Nikolay Vereshchagin, *"On information content
in certain objects"* (`arXiv:2307.04530v1`), giving a complete game-theoretic analysis of the
`(r, a, b)`-game between Alice and Bob on the nonnegative integer grid `ℕ × ℕ`.

In the `(r, a, b)`-game, Alice first chooses a subset `R ⊆ ℕ × ℕ` of at most `r` red cells.
Starting from `(0, 0)`, a token moves at each step from `(i, j)` to `(i + 1, j)` (right) or
`(i, j + 1)` (up): Bob moves when the token is on a red cell (`(i, j) ∈ R`), and Alice moves
when the token is on a white cell (`(i, j) ∉ R`). Alice may make at most `a` moves and Bob at
most `b` moves; the first player unable to move loses.

## Main declarations

* `gameTriangle`: the playing triangle `T_n = {(i, j) | i + j ≤ n}` and `card_gameTriangle`.
* `reachableTriangle`: the subtriangle `T_n(k, l) = {(i, j) ∈ T_n | k ≤ i ∧ l ≤ j}`.
* `BobWinsFrom`, `AliceWinsFrom`, `BobWinsGame`, `AliceWinsGame`: recursive game-value
  predicates for the `(r, a, b)`-game.
* `BobGameStrategy`, `AliceGameStrategy`: explicit constructive strategy types and their
  equivalences `exists_bobGameStrategy_iff_bobWinsGame` and
  `exists_aliceGameStrategy_iff_aliceWinsGame`.
* `aliceWinsGame_succ`, `bobWinsGame_succ`: the Inductive Step Lemma preserving winning
  strategies from `(r, a, b)` to `(r + 1, a + 1, b + 1)`.
* `bobWinsGame_iff`, `aliceWinsGame_iff`, `polushkin_theorem`: Polushkin's characterization
  that Bob wins iff `b ≥ r ∨ (b ≥ a ∧ (b - a + 1) * (b - a + 2) / 2 > r - a)`.
* `polushkin_explicit_strategies`: explicit winning strategies for both players.

## Source correspondence

* Appendix A, Section 4: definition of `T_{a+b}`, `T_{a+b}(k, l)`, and the `(r, a, b)`-game.
* Polushkin's Theorem and Inductive Step Lemma: `bobWinsGame_iff`, `aliceWinsGame_iff`,
  `polushkin_theorem`, `aliceWinsGame_succ`, `bobWinsGame_succ`.
* Remark 1: `bobUpStrategy`, `aliceKiteStrategy`, `bobInductiveStrategy`, and
  `polushkin_explicit_strategies`.

## Formalization Notes

None on the formal statements or proofs. (In Remark 1 of the source prose, the labels `a ≤ b`
and `a ≥ b` are transposed in two informal sentences describing Alice's kite strategy, whereas
the proof and Figure 1(a) use the kite with tail of length `a` and triangle `T_{a+b}(a, a)`
when `a ≤ b`, degenerating to the diagonal for `a > b`.)
-/

@[expose] public section

namespace Papers.arxiv_2307_04530

/-! ### Grid Triangles and Reachable Subtriangles -/

/-- The discrete right triangle `T_n = {(i, j) ∈ ℕ × ℕ | i + j ≤ n}`. -/
def gameTriangle (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter fun p ↦ p.1 + p.2 ≤ n

@[simp, grind =]
theorem mem_gameTriangle {n : ℕ} {p : ℕ × ℕ} :
    p ∈ gameTriangle n ↔ p.1 + p.2 ≤ n := by
  simp only [gameTriangle, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- The subtriangle `T_n(k, l) = {(i, j) ∈ T_n | k ≤ i ∧ l ≤ j}` reachable from `(k, l)`. -/
def reachableTriangle (n k l : ℕ) : Finset (ℕ × ℕ) :=
  (gameTriangle n).filter fun p ↦ k ≤ p.1 ∧ l ≤ p.2

@[simp, grind =]
theorem mem_reachableTriangle {n k l : ℕ} {p : ℕ × ℕ} :
    p ∈ reachableTriangle n k l ↔ p.1 + p.2 ≤ n ∧ k ≤ p.1 ∧ l ≤ p.2 := by
  simp only [reachableTriangle, Finset.mem_filter, mem_gameTriangle]

theorem gameTriangle_eq_biUnion_antidiagonal (n : ℕ) :
    gameTriangle n = (Finset.range (n + 1)).biUnion Finset.antidiagonal := by
  ext ⟨i, j⟩
  simp only [mem_gameTriangle, Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal]
  exact ⟨fun h ↦ ⟨i + j, by omega, rfl⟩, fun ⟨_, _, h⟩ ↦ by omega⟩

/-- The cardinality of `T_n` is `(n + 1) * (n + 2) / 2`. -/
theorem card_gameTriangle (n : ℕ) :
    (gameTriangle n).card = (n + 1) * (n + 2) / 2 := by
  have hdouble : 2 * (gameTriangle n).card = (n + 1) * (n + 2) := by
    rw [gameTriangle_eq_biUnion_antidiagonal, Finset.card_biUnion]
    · simp only [Finset.Nat.card_antidiagonal]
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.mul_add, ih]
        ring
    · intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_antidiagonal] at hp1 hp2
      exact hxy (hp1.symm.trans hp2)
  omega

theorem reachableTriangle_eq_image (n k l : ℕ) (hkl : k + l ≤ n) :
    reachableTriangle n k l =
      (gameTriangle (n - (k + l))).image fun p ↦ (p.1 + k, p.2 + l) := by
  ext ⟨x, y⟩
  simp only [mem_reachableTriangle, Finset.mem_image, mem_gameTriangle, Prod.exists]
  constructor
  · rintro ⟨hsum, hk, hl⟩
    exact ⟨x - k, y - l, by omega, Prod.ext (by omega) (by omega)⟩
  · rintro ⟨u, v, huv, hxy⟩
    simp only [Prod.mk.injEq] at hxy
    rcases hxy with ⟨rfl, rfl⟩
    omega

/-- The cardinality of `T_n(k, l)` for `k + l ≤ n` is `(n - (k + l) + 1) * (n - (k + l) + 2) / 2`.
-/
theorem card_reachableTriangle {n k l : ℕ} (hkl : k + l ≤ n) :
    (reachableTriangle n k l).card = (n - (k + l) + 1) * (n - (k + l) + 2) / 2 := by
  rw [reachableTriangle_eq_image n k l hkl, Finset.card_image_of_injective, card_gameTriangle]
  intro p q hpq
  simp only [Prod.mk.injEq] at hpq
  exact Prod.ext (by omega) (by omega)

/-! ### The `(r, a, b)`-Game and Constructive Strategies -/

/-- A single step of the token on `ℕ × ℕ`: either right `(i + 1, j)` or up `(i, j + 1)`. -/
inductive MoveDir : Type
  | right
  | up
  deriving DecidableEq, Repr

/-- Apply a move direction to a grid cell `(i, j)`. -/
def MoveDir.step (p : ℕ × ℕ) : MoveDir → ℕ × ℕ
  | .right => (p.1 + 1, p.2)
  | .up => (p.1, p.2 + 1)

@[simp]
theorem MoveDir.step_right (p : ℕ × ℕ) : MoveDir.right.step p = (p.1 + 1, p.2) := rfl

@[simp]
theorem MoveDir.step_up (p : ℕ × ℕ) : MoveDir.up.step p = (p.1, p.2 + 1) := rfl

/-- Generic fuel-indexed evaluator for finite-horizon `(r, a, b)`-game trees and strategies. -/
def gameEval (R : Finset (ℕ × ℕ)) (onRedZero onWhiteZero : Prop)
    (onRedStep onWhiteStep : ℕ → ℕ → ℕ → ℕ → Prop → Prop → Prop) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | 0, _, _, _, _ => False
  | fuel + 1, i, j, a, b =>
    if (i, j) ∈ R then
      match b with
      | 0 => onRedZero
      | b' + 1 => onRedStep i j a b'
          (gameEval R onRedZero onWhiteZero onRedStep onWhiteStep fuel (i + 1) j a b')
          (gameEval R onRedZero onWhiteZero onRedStep onWhiteStep fuel i (j + 1) a b')
    else
      match a with
      | 0 => onWhiteZero
      | a' + 1 => onWhiteStep i j a' b
          (gameEval R onRedZero onWhiteZero onRedStep onWhiteStep fuel (i + 1) j a' b)
          (gameEval R onRedZero onWhiteZero onRedStep onWhiteStep fuel i (j + 1) a' b)

private theorem gameEval_succ (R : Finset (ℕ × ℕ)) (onRedZero onWhiteZero : Prop)
    (onRedStep onWhiteStep : ℕ → ℕ → ℕ → ℕ → Prop → Prop → Prop)
    (fuel i j a b : ℕ) :
    gameEval R onRedZero onWhiteZero onRedStep onWhiteStep (fuel + 1) i j a b =
      if (i, j) ∈ R then
        match b with
        | 0 => onRedZero
        | b' + 1 => onRedStep i j a b'
            (gameEval R onRedZero onWhiteZero onRedStep onWhiteStep fuel (i + 1) j a b')
            (gameEval R onRedZero onWhiteZero onRedStep onWhiteStep fuel i (j + 1) a b')
      else
        match a with
        | 0 => onWhiteZero
        | a' + 1 => onWhiteStep i j a' b
            (gameEval R onRedZero onWhiteZero onRedStep onWhiteStep fuel (i + 1) j a' b)
            (gameEval R onRedZero onWhiteZero onRedStep onWhiteStep fuel i (j + 1) a' b) :=
  rfl

private theorem gameEval_mono_aux (R : Finset (ℕ × ℕ)) (onRedZero onWhiteZero : Prop)
    (onRedStep onWhiteStep : ℕ → ℕ → ℕ → ℕ → Prop → Prop → Prop) :
    ∀ k i j a b, a + b < k →
      (gameEval R onRedZero onWhiteZero onRedStep onWhiteStep k i j a b ↔
        gameEval R onRedZero onWhiteZero onRedStep onWhiteStep (a + b + 1) i j a b)
  | 0, _, _, _, _, hk => by omega
  | k + 1, i, j, a, b, hk => by
    by_cases hij : (i, j) ∈ R
    · cases b with
      | zero =>
        rw [gameEval_succ, gameEval_succ]
        split_ifs
        rfl
      | succ b' =>
        have ih1 := gameEval_mono_aux R onRedZero onWhiteZero onRedStep onWhiteStep
          k (i + 1) j a b' (by omega)
        have ih2 := gameEval_mono_aux R onRedZero onWhiteZero onRedStep onWhiteStep
          k i (j + 1) a b' (by omega)
        have heq : a + (b' + 1) + 1 = (a + b' + 1) + 1 := by omega
        rw [heq, gameEval_succ, gameEval_succ]
        split_ifs
        dsimp only
        rw [ih1, ih2]
    · cases a with
      | zero =>
        rw [gameEval_succ, gameEval_succ]
        split_ifs
        rfl
      | succ a' =>
        have ih1 := gameEval_mono_aux R onRedZero onWhiteZero onRedStep onWhiteStep
          k (i + 1) j a' b (by omega)
        have ih2 := gameEval_mono_aux R onRedZero onWhiteZero onRedStep onWhiteStep
          k i (j + 1) a' b (by omega)
        have heq : a' + 1 + b + 1 = (a' + b + 1) + 1 := by omega
        rw [heq, gameEval_succ, gameEval_succ]
        split_ifs
        dsimp only
        rw [ih1, ih2]

private theorem gameEval_unfold (R : Finset (ℕ × ℕ)) (onRedZero onWhiteZero : Prop)
    (onRedStep onWhiteStep : ℕ → ℕ → ℕ → ℕ → Prop → Prop → Prop) (i j a b : ℕ) :
    gameEval R onRedZero onWhiteZero onRedStep onWhiteStep (a + b + 1) i j a b ↔
      if (i, j) ∈ R then
        match b with
        | 0 => onRedZero
        | b' + 1 => onRedStep i j a b'
            (gameEval R onRedZero onWhiteZero onRedStep onWhiteStep
              (a + b' + 1) (i + 1) j a b')
            (gameEval R onRedZero onWhiteZero onRedStep onWhiteStep
              (a + b' + 1) i (j + 1) a b')
      else
        match a with
        | 0 => onWhiteZero
        | a' + 1 => onWhiteStep i j a' b
            (gameEval R onRedZero onWhiteZero onRedStep onWhiteStep
              (a' + b + 1) (i + 1) j a' b)
            (gameEval R onRedZero onWhiteZero onRedStep onWhiteStep
              (a' + b + 1) i (j + 1) a' b) := by
  by_cases hij : (i, j) ∈ R
  · cases b with
    | zero =>
      rw [gameEval_succ]
      split_ifs
      rfl
    | succ b' =>
      have heq : a + (b' + 1) + 1 = (a + b' + 1) + 1 := by omega
      rw [heq, gameEval_succ]
      split_ifs
      rfl
  · cases a with
    | zero =>
      rw [gameEval_succ]
      split_ifs
      rfl
    | succ a' =>
      have h1 := gameEval_mono_aux R onRedZero onWhiteZero onRedStep onWhiteStep
        (a' + 1 + b) (i + 1) j a' b (by omega)
      have h2 := gameEval_mono_aux R onRedZero onWhiteZero onRedStep onWhiteStep
        (a' + 1 + b) i (j + 1) a' b (by omega)
      rw [gameEval_succ]
      split_ifs
      dsimp only
      rw [h1, h2]

/-- `BobWinsFrom R i j a b` holds when Bob has a winning continuation from cell `(i, j)`
with `a` moves remaining for Alice and `b` moves remaining for Bob, given red set `R`. -/
def BobWinsFrom (R : Finset (ℕ × ℕ)) (i j a b : ℕ) : Prop :=
  gameEval R False True
    (fun _ _ _ _ p q ↦ p ∨ q) (fun _ _ _ _ p q ↦ p ∧ q) (a + b + 1) i j a b

theorem bobWinsFrom_def (R : Finset (ℕ × ℕ)) (i j a b : ℕ) :
    BobWinsFrom R i j a b ↔
      if (i, j) ∈ R then
        match b with
        | 0 => False
        | b' + 1 => BobWinsFrom R (i + 1) j a b' ∨ BobWinsFrom R i (j + 1) a b'
      else
        match a with
        | 0 => True
        | a' + 1 => BobWinsFrom R (i + 1) j a' b ∧ BobWinsFrom R i (j + 1) a' b :=
  gameEval_unfold R False True
    (fun _ _ _ _ p q ↦ p ∨ q) (fun _ _ _ _ p q ↦ p ∧ q) i j a b

@[simp]
theorem bobWinsFrom_mem_zero {R : Finset (ℕ × ℕ)} {i j a : ℕ} (h : (i, j) ∈ R) :
    BobWinsFrom R i j a 0 ↔ False := by rw [bobWinsFrom_def]; split_ifs; rfl

@[simp]
theorem bobWinsFrom_mem_succ {R : Finset (ℕ × ℕ)} {i j a b : ℕ} (h : (i, j) ∈ R) :
    BobWinsFrom R i j a (b + 1) ↔
      BobWinsFrom R (i + 1) j a b ∨ BobWinsFrom R i (j + 1) a b := by
  rw [bobWinsFrom_def]; split_ifs; rfl

@[simp]
theorem bobWinsFrom_notMem_zero {R : Finset (ℕ × ℕ)} {i j b : ℕ} (h : (i, j) ∉ R) :
    BobWinsFrom R i j 0 b ↔ True := by rw [bobWinsFrom_def]; split_ifs; rfl

@[simp]
theorem bobWinsFrom_notMem_succ {R : Finset (ℕ × ℕ)} {i j a b : ℕ} (h : (i, j) ∉ R) :
    BobWinsFrom R i j (a + 1) b ↔
      BobWinsFrom R (i + 1) j a b ∧ BobWinsFrom R i (j + 1) a b := by
  rw [bobWinsFrom_def]; split_ifs; rfl

/-- `AliceWinsFrom R i j a b` holds when Alice has a winning continuation from cell `(i, j)`
with `a` moves remaining for Alice and `b` moves remaining for Bob, given red set `R`. -/
def AliceWinsFrom (R : Finset (ℕ × ℕ)) (i j a b : ℕ) : Prop :=
  gameEval R True False
    (fun _ _ _ _ p q ↦ p ∧ q) (fun _ _ _ _ p q ↦ p ∨ q) (a + b + 1) i j a b

theorem aliceWinsFrom_def (R : Finset (ℕ × ℕ)) (i j a b : ℕ) :
    AliceWinsFrom R i j a b ↔
      if (i, j) ∈ R then
        match b with
        | 0 => True
        | b' + 1 => AliceWinsFrom R (i + 1) j a b' ∧ AliceWinsFrom R i (j + 1) a b'
      else
        match a with
        | 0 => False
        | a' + 1 => AliceWinsFrom R (i + 1) j a' b ∨ AliceWinsFrom R i (j + 1) a' b :=
  gameEval_unfold R True False
    (fun _ _ _ _ p q ↦ p ∧ q) (fun _ _ _ _ p q ↦ p ∨ q) i j a b

@[simp]
theorem aliceWinsFrom_mem_zero {R : Finset (ℕ × ℕ)} {i j a : ℕ} (h : (i, j) ∈ R) :
    AliceWinsFrom R i j a 0 ↔ True := by rw [aliceWinsFrom_def]; split_ifs; rfl

@[simp]
theorem aliceWinsFrom_mem_succ {R : Finset (ℕ × ℕ)} {i j a b : ℕ} (h : (i, j) ∈ R) :
    AliceWinsFrom R i j a (b + 1) ↔
      AliceWinsFrom R (i + 1) j a b ∧ AliceWinsFrom R i (j + 1) a b := by
  rw [aliceWinsFrom_def]; split_ifs; rfl

@[simp]
theorem aliceWinsFrom_notMem_zero {R : Finset (ℕ × ℕ)} {i j b : ℕ} (h : (i, j) ∉ R) :
    AliceWinsFrom R i j 0 b ↔ False := by rw [aliceWinsFrom_def]; split_ifs; rfl

@[simp]
theorem aliceWinsFrom_notMem_succ {R : Finset (ℕ × ℕ)} {i j a b : ℕ} (h : (i, j) ∉ R) :
    AliceWinsFrom R i j (a + 1) b ↔
      AliceWinsFrom R (i + 1) j a b ∨ AliceWinsFrom R i (j + 1) a b := by
  rw [aliceWinsFrom_def]; split_ifs; rfl

private theorem bobWinsFrom_iff_not_aliceWinsFrom_aux (R : Finset (ℕ × ℕ)) :
    ∀ n i j a b, a + b = n → (BobWinsFrom R i j a b ↔ ¬ AliceWinsFrom R i j a b)
  | _, i, j, a, b, _ => by
    by_cases hij : (i, j) ∈ R
    · cases b with
      | zero => simp [hij]
      | succ b' =>
        have ih1 := bobWinsFrom_iff_not_aliceWinsFrom_aux R (a + b') (i + 1) j a b' rfl
        have ih2 := bobWinsFrom_iff_not_aliceWinsFrom_aux R (a + b') i (j + 1) a b' rfl
        rw [bobWinsFrom_mem_succ hij, aliceWinsFrom_mem_succ hij, ih1, ih2]
        tauto
    · cases a with
      | zero => simp [hij]
      | succ a' =>
        have ih1 := bobWinsFrom_iff_not_aliceWinsFrom_aux R (a' + b) (i + 1) j a' b rfl
        have ih2 := bobWinsFrom_iff_not_aliceWinsFrom_aux R (a' + b) i (j + 1) a' b rfl
        rw [bobWinsFrom_notMem_succ hij, aliceWinsFrom_notMem_succ hij, ih1, ih2]
        tauto

/-- Finite-horizon Zermelo determinacy: from every state, Bob wins iff Alice does not win. -/
theorem bobWinsFrom_iff_not_aliceWinsFrom (R : Finset (ℕ × ℕ)) (i j a b : ℕ) :
    BobWinsFrom R i j a b ↔ ¬ AliceWinsFrom R i j a b :=
  bobWinsFrom_iff_not_aliceWinsFrom_aux R (a + b) i j a b rfl

theorem aliceWinsFrom_iff_not_bobWinsFrom (R : Finset (ℕ × ℕ)) (i j a b : ℕ) :
    AliceWinsFrom R i j a b ↔ ¬ BobWinsFrom R i j a b := by
  rw [bobWinsFrom_iff_not_aliceWinsFrom]
  tauto

private theorem bobWinsFrom_inter_gameTriangle_aux (R : Finset (ℕ × ℕ)) (N : ℕ) :
    ∀ n i j a b, a + b = n → i + j + a + b ≤ N →
      (BobWinsFrom (R ∩ gameTriangle N) i j a b ↔ BobWinsFrom R i j a b)
  | _, i, j, a, b, _, hN => by
    have hij_tri : (i, j) ∈ gameTriangle N := mem_gameTriangle.mpr (by omega)
    have hij_iff : (i, j) ∈ R ∩ gameTriangle N ↔ (i, j) ∈ R := by
      simp [hij_tri]
    by_cases hij : (i, j) ∈ R
    · have hij' : (i, j) ∈ R ∩ gameTriangle N := hij_iff.mpr hij
      cases b with
      | zero => simp [hij, hij']
      | succ b' =>
        have ih1 := bobWinsFrom_inter_gameTriangle_aux R N (a + b') (i + 1) j a b' rfl (by omega)
        have ih2 := bobWinsFrom_inter_gameTriangle_aux R N (a + b') i (j + 1) a b' rfl (by omega)
        rw [bobWinsFrom_mem_succ hij', bobWinsFrom_mem_succ hij, ih1, ih2]
    · have hij' : (i, j) ∉ R ∩ gameTriangle N := fun h ↦ hij (hij_iff.mp h)
      cases a with
      | zero => simp [hij, hij']
      | succ a' =>
        have ih1 := bobWinsFrom_inter_gameTriangle_aux R N (a' + b) (i + 1) j a' b rfl (by omega)
        have ih2 := bobWinsFrom_inter_gameTriangle_aux R N (a' + b) i (j + 1) a' b rfl (by omega)
        rw [bobWinsFrom_notMem_succ hij', bobWinsFrom_notMem_succ hij, ih1, ih2]

/-- Only cells in `T_{i + j + a + b}` affect the outcome of the game from `(i, j)`. -/
theorem bobWinsFrom_inter_gameTriangle (R : Finset (ℕ × ℕ)) {N i j a b : ℕ}
    (hN : i + j + a + b ≤ N) :
    BobWinsFrom (R ∩ gameTriangle N) i j a b ↔ BobWinsFrom R i j a b :=
  bobWinsFrom_inter_gameTriangle_aux R N (a + b) i j a b rfl hN

/-- Bob has a winning strategy in the `(r, a, b)`-game if for every initial choice `R` of at
most `r` red cells by Alice, Bob wins from `(0, 0)`. -/
def BobWinsGame (r a b : ℕ) : Prop :=
  ∀ R : Finset (ℕ × ℕ), R.card ≤ r → BobWinsFrom R 0 0 a b

/-- Alice has a winning strategy in the `(r, a, b)`-game if there exists an initial choice `R`
of at most `r` red cells from which Alice wins from `(0, 0)`. -/
def AliceWinsGame (r a b : ℕ) : Prop :=
  ∃ R : Finset (ℕ × ℕ), R.card ≤ r ∧ AliceWinsFrom R 0 0 a b

theorem bobWinsGame_iff_not_aliceWinsGame (r a b : ℕ) :
    BobWinsGame r a b ↔ ¬ AliceWinsGame r a b := by
  simp only [BobWinsGame, AliceWinsGame, bobWinsFrom_iff_not_aliceWinsFrom]
  push Not
  rfl

theorem aliceWinsGame_iff_not_bobWinsGame (r a b : ℕ) :
    AliceWinsGame r a b ↔ ¬ BobWinsGame r a b := by
  rw [bobWinsGame_iff_not_aliceWinsGame]
  tauto

/-! ### Constructive Strategy Types and Equivalence with Game Values -/

/-- A constructive strategy for Bob in the `(r, a, b)`-game chooses a move direction
`MoveDir` given Alice's red cell set `R`, current cell `(i, j)`, and remaining move counts
`remA` and `remB`. -/
structure BobGameStrategy (r a b : ℕ) : Type where
  /-- Move chosen by Bob at cell `(i, j)` with remaining moves `(remA, remB)` on red set `R`. -/
  move : Finset (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → MoveDir

/-- `S.IsWinningFrom R i j remA remB` means Bob's constructive strategy `S` wins against every
play of Alice starting from `(i, j)` with remaining moves `(remA, remB)` on red set `R`. -/
def BobGameStrategy.IsWinningFrom {r a b : ℕ} (S : BobGameStrategy r a b)
    (R : Finset (ℕ × ℕ)) (i j remA remB : ℕ) : Prop :=
  gameEval R False True
    (fun x y a' b' p q ↦ match S.move R x y a' (b' + 1) with | .right => p | .up => q)
    (fun _ _ _ _ p q ↦ p ∧ q) (remA + remB + 1) i j remA remB

theorem BobGameStrategy.isWinningFrom_def {r a b : ℕ} (S : BobGameStrategy r a b)
    (R : Finset (ℕ × ℕ)) (i j remA remB : ℕ) :
    S.IsWinningFrom R i j remA remB ↔
      if (i, j) ∈ R then
        match remB with
        | 0 => False
        | remB' + 1 =>
          let next := (S.move R i j remA (remB' + 1)).step (i, j)
          S.IsWinningFrom R next.1 next.2 remA remB'
      else
        match remA with
        | 0 => True
        | remA' + 1 =>
          S.IsWinningFrom R (i + 1) j remA' remB ∧
            S.IsWinningFrom R i (j + 1) remA' remB := by
  have h := gameEval_unfold R False True
    (fun x y a' b' p q ↦ match S.move R x y a' (b' + 1) with | .right => p | .up => q)
    (fun _ _ _ _ p q ↦ p ∧ q) i j remA remB
  refine h.trans ?_
  split_ifs
  · cases remB with
    | zero => rfl
    | succ remB' =>
      dsimp only
      cases S.move R i j remA (remB' + 1) <;> rfl
  · rfl

/-- `S.IsWinning` holds when Bob's constructive strategy `S` wins against every valid initial
red set `R` with `R.card ≤ r`. -/
def BobGameStrategy.IsWinning {r a b : ℕ} (S : BobGameStrategy r a b) : Prop :=
  ∀ R : Finset (ℕ × ℕ), R.card ≤ r → S.IsWinningFrom R 0 0 a b

private theorem bobStratWins_implies_bobWinsFrom {r a b : ℕ} (S : BobGameStrategy r a b)
    (R : Finset (ℕ × ℕ)) :
    ∀ n i j remA remB, remA + remB = n →
      S.IsWinningFrom R i j remA remB → BobWinsFrom R i j remA remB
  | _, i, j, remA, remB, _, hS => by
    rw [BobGameStrategy.isWinningFrom_def] at hS
    split_ifs at hS with hij
    · cases remB with
      | zero => exact False.elim hS
      | succ remB' =>
        rw [bobWinsFrom_mem_succ hij]
        have ih := bobStratWins_implies_bobWinsFrom S R (remA + remB')
          ((S.move R i j remA (remB' + 1)).step (i, j)).1
          ((S.move R i j remA (remB' + 1)).step (i, j)).2 remA remB' rfl hS
        cases hm : S.move R i j remA (remB' + 1) <;> rw [hm] at ih
        · exact Or.inl ih
        · exact Or.inr ih
    · cases remA with
      | zero => exact (bobWinsFrom_notMem_zero hij).mpr trivial
      | succ remA' =>
        rw [bobWinsFrom_notMem_succ hij]
        exact ⟨bobStratWins_implies_bobWinsFrom S R (remA' + remB) (i + 1) j remA' remB rfl hS.1,
          bobStratWins_implies_bobWinsFrom S R (remA' + remB) i (j + 1) remA' remB rfl hS.2⟩

private noncomputable def bobCanonicalStrat (r a b : ℕ) : BobGameStrategy r a b :=
  ⟨fun R' i' j' remA' remB' ↦ by
    classical
    exact if h : ∃ d : MoveDir,
        BobWinsFrom R' (d.step (i', j')).1 (d.step (i', j')).2 remA' (remB' - 1)
      then Classical.choose h else .up⟩

private theorem bobCanonicalStrat_isWinningFrom {r a b : ℕ} (R : Finset (ℕ × ℕ)) :
    ∀ n i j remA remB, remA + remB = n → BobWinsFrom R i j remA remB →
      (bobCanonicalStrat r a b).IsWinningFrom R i j remA remB
  | _, i, j, remA, remB, _, hBob => by
    classical
    rw [BobGameStrategy.isWinningFrom_def]
    split_ifs with hij
    · cases remB with
      | zero => exact (bobWinsFrom_mem_zero hij).mp hBob
      | succ remB' =>
        have hex : ∃ d : MoveDir,
            BobWinsFrom R (d.step (i, j)).1 (d.step (i, j)).2 remA ((remB' + 1) - 1) := by
          rcases (bobWinsFrom_mem_succ hij).mp hBob with hR | hU
          · exact ⟨.right, hR⟩
          · exact ⟨.up, hU⟩
        have hmove : (bobCanonicalStrat r a b).move R i j remA (remB' + 1) =
            Classical.choose hex := by
          dsimp only [bobCanonicalStrat]
          split_ifs
          rfl
        dsimp only
        rw [hmove]
        exact bobCanonicalStrat_isWinningFrom R (remA + remB')
          ((Classical.choose hex).step (i, j)).1 ((Classical.choose hex).step (i, j)).2
          remA remB' rfl (Classical.choose_spec hex)
    · cases remA with
      | zero => trivial
      | succ remA' =>
        rcases (bobWinsFrom_notMem_succ hij).mp hBob with ⟨hR, hU⟩
        exact ⟨bobCanonicalStrat_isWinningFrom R (remA' + remB) (i + 1) j remA' remB rfl hR,
          bobCanonicalStrat_isWinningFrom R (remA' + remB) i (j + 1) remA' remB rfl hU⟩

/-- Existence of a constructive `BobGameStrategy` is equivalent to `BobWinsGame`. -/
theorem exists_bobGameStrategy_iff_bobWinsGame (r a b : ℕ) :
    (∃ S : BobGameStrategy r a b, S.IsWinning) ↔ BobWinsGame r a b :=
  ⟨fun ⟨S, hS⟩ R hR ↦ bobStratWins_implies_bobWinsFrom S R (a + b) 0 0 a b rfl (hS R hR),
   fun hBob ↦ ⟨bobCanonicalStrat r a b, fun R hR ↦
     bobCanonicalStrat_isWinningFrom R (a + b) 0 0 a b rfl (hBob R hR)⟩⟩

/-- A constructive strategy for Alice in the `(r, a, b)`-game consists of her initial red set
`redCells` of cardinality at most `r` together with a move function `move` choosing a direction
at any white cell `(i, j)` with remaining moves `(remA, remB)`. -/
structure AliceGameStrategy (r a b : ℕ) : Type where
  /-- Initial set of red cells chosen by Alice. -/
  redCells : Finset (ℕ × ℕ)
  /-- Cardinality bound `redCells.card ≤ r`. -/
  card_le : redCells.card ≤ r
  /-- Move chosen by Alice at white cell `(i, j)` with remaining moves `(remA, remB)`. -/
  move : ℕ → ℕ → ℕ → ℕ → MoveDir

/-- `S.IsWinningFrom i j remA remB` means Alice's constructive strategy `S` wins against every
play of Bob starting from `(i, j)` with remaining moves `(remA, remB)`. -/
def AliceGameStrategy.IsWinningFrom {r a b : ℕ} (S : AliceGameStrategy r a b)
    (i j remA remB : ℕ) : Prop :=
  gameEval S.redCells True False
    (fun _ _ _ _ p q ↦ p ∧ q)
    (fun x y a' b' p q ↦ match S.move x y (a' + 1) b' with | .right => p | .up => q)
    (remA + remB + 1) i j remA remB

theorem AliceGameStrategy.isWinningFrom_def {r a b : ℕ} (S : AliceGameStrategy r a b)
    (i j remA remB : ℕ) :
    S.IsWinningFrom i j remA remB ↔
      if (i, j) ∈ S.redCells then
        match remB with
        | 0 => True
        | remB' + 1 =>
          S.IsWinningFrom (i + 1) j remA remB' ∧
            S.IsWinningFrom i (j + 1) remA remB'
      else
        match remA with
        | 0 => False
        | remA' + 1 =>
          let next := (S.move i j (remA' + 1) remB).step (i, j)
          S.IsWinningFrom next.1 next.2 remA' remB := by
  have h := gameEval_unfold S.redCells True False
    (fun _ _ _ _ p q ↦ p ∧ q)
    (fun x y a' b' p q ↦ match S.move x y (a' + 1) b' with | .right => p | .up => q)
    i j remA remB
  refine h.trans ?_
  split_ifs
  · rfl
  · cases remA with
    | zero => rfl
    | succ remA' =>
      dsimp only
      cases S.move i j (remA' + 1) remB <;> rfl

/-- `S.IsWinning` holds when Alice's constructive strategy `S` wins from `(0, 0)` with `(a, b)`
moves. -/
def AliceGameStrategy.IsWinning {r a b : ℕ} (S : AliceGameStrategy r a b) : Prop :=
  S.IsWinningFrom 0 0 a b

private theorem aliceStratWins_implies_aliceWinsFrom {r a b : ℕ} (S : AliceGameStrategy r a b) :
    ∀ n i j remA remB, remA + remB = n →
      S.IsWinningFrom i j remA remB → AliceWinsFrom S.redCells i j remA remB
  | _, i, j, remA, remB, _, hS => by
    rw [AliceGameStrategy.isWinningFrom_def] at hS
    split_ifs at hS with hij
    · cases remB with
      | zero => exact (aliceWinsFrom_mem_zero hij).mpr trivial
      | succ remB' =>
        rw [aliceWinsFrom_mem_succ hij]
        exact ⟨aliceStratWins_implies_aliceWinsFrom S (remA + remB') (i + 1) j remA remB' rfl hS.1,
          aliceStratWins_implies_aliceWinsFrom S (remA + remB') i (j + 1) remA remB' rfl hS.2⟩
    · cases remA with
      | zero => exact False.elim hS
      | succ remA' =>
        rw [aliceWinsFrom_notMem_succ hij]
        have ih := aliceStratWins_implies_aliceWinsFrom S (remA' + remB)
          ((S.move i j (remA' + 1) remB).step (i, j)).1
          ((S.move i j (remA' + 1) remB).step (i, j)).2 remA' remB rfl hS
        cases hm : S.move i j (remA' + 1) remB <;> rw [hm] at ih
        · exact Or.inl ih
        · exact Or.inr ih

private noncomputable def aliceCanonicalStrat (r a b : ℕ) (R : Finset (ℕ × ℕ))
    (hR : R.card ≤ r) : AliceGameStrategy r a b :=
  ⟨R, hR, fun i' j' remA' remB' ↦ by
    classical
    exact if h : ∃ d : MoveDir,
        AliceWinsFrom R (d.step (i', j')).1 (d.step (i', j')).2 (remA' - 1) remB'
      then Classical.choose h else .up⟩

private theorem aliceCanonicalStrat_isWinningFrom {r a b : ℕ} (R : Finset (ℕ × ℕ))
    (hR : R.card ≤ r) :
    ∀ n i j remA remB, remA + remB = n → AliceWinsFrom R i j remA remB →
      (aliceCanonicalStrat r a b R hR).IsWinningFrom i j remA remB
  | _, i, j, remA, remB, _, hAlice => by
    classical
    rw [AliceGameStrategy.isWinningFrom_def]
    split_ifs with hij
    · cases remB with
      | zero => trivial
      | succ remB' =>
        rcases (aliceWinsFrom_mem_succ hij).mp hAlice with ⟨hR', hU'⟩
        exact ⟨aliceCanonicalStrat_isWinningFrom R hR (remA + remB') (i + 1) j remA remB' rfl hR',
          aliceCanonicalStrat_isWinningFrom R hR (remA + remB') i (j + 1) remA remB' rfl hU'⟩
    · cases remA with
      | zero => exact (aliceWinsFrom_notMem_zero hij).mp hAlice
      | succ remA' =>
        have hex : ∃ d : MoveDir,
            AliceWinsFrom R (d.step (i, j)).1 (d.step (i, j)).2 ((remA' + 1) - 1) remB := by
          rcases (aliceWinsFrom_notMem_succ hij).mp hAlice with hR' | hU'
          · exact ⟨.right, hR'⟩
          · exact ⟨.up, hU'⟩
        have hmove : (aliceCanonicalStrat r a b R hR).move i j (remA' + 1) remB =
            Classical.choose hex := by
          dsimp only [aliceCanonicalStrat]
          split_ifs
          rfl
        dsimp only
        rw [hmove]
        exact aliceCanonicalStrat_isWinningFrom R hR (remA' + remB)
          ((Classical.choose hex).step (i, j)).1 ((Classical.choose hex).step (i, j)).2
          remA' remB rfl (Classical.choose_spec hex)

/-- Existence of a constructive `AliceGameStrategy` is equivalent to `AliceWinsGame`. -/
theorem exists_aliceGameStrategy_iff_aliceWinsGame (r a b : ℕ) :
    (∃ S : AliceGameStrategy r a b, S.IsWinning) ↔ AliceWinsGame r a b :=
  ⟨fun ⟨S, hS⟩ ↦ ⟨S.redCells, S.card_le,
     aliceStratWins_implies_aliceWinsFrom S (a + b) 0 0 a b rfl hS⟩,
   fun ⟨R, hR, hAlice⟩ ↦ ⟨aliceCanonicalStrat r a b R hR,
     aliceCanonicalStrat_isWinningFrom R hR (a + b) 0 0 a b rfl hAlice⟩⟩

/-! ### Base Cases and Explicit Non-Recursive Winning Strategies -/

/-- Bob's explicit strategy when `b ≥ r`: always move the token up (`(i, j + 1)`). -/
def bobUpStrategy (r a b : ℕ) : BobGameStrategy r a b :=
  ⟨fun _ _ _ _ _ ↦ .up⟩

private theorem bobUpStrategy_isWinningFrom_aux (r a b : ℕ) (R : Finset (ℕ × ℕ)) :
    ∀ n i j remA remB, remA + remB = n →
      (R.filter fun p ↦ i + j ≤ p.1 + p.2).card ≤ remB →
      (bobUpStrategy r a b).IsWinningFrom R i j remA remB
  | _, i, j, remA, remB, _, hcard => by
    rw [BobGameStrategy.isWinningFrom_def]
    split_ifs with hij
    · have hmem : (i, j) ∈ R.filter fun p ↦ i + j ≤ p.1 + p.2 :=
        Finset.mem_filter.mpr ⟨hij, le_rfl⟩
      have hpos : 0 < (R.filter fun p ↦ i + j ≤ p.1 + p.2).card :=
        Finset.card_pos.mpr ⟨(i, j), hmem⟩
      cases remB with
      | zero => omega
      | succ remB' =>
        have hsub : (R.filter fun p ↦ i + (j + 1) ≤ p.1 + p.2) ⊆
            (R.filter fun p ↦ i + j ≤ p.1 + p.2).erase (i, j) := by
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_erase, Finset.mem_filter]
          refine ⟨fun heq ↦ by rw [heq] at hp; omega, hp.1, by omega⟩
        have hle : (R.filter fun p ↦ i + (j + 1) ≤ p.1 + p.2).card ≤ remB' := by
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hmem] at hc
          omega
        exact bobUpStrategy_isWinningFrom_aux r a b R (remA + remB') i (j + 1) remA remB' rfl hle
    · cases remA with
      | zero => trivial
      | succ remA' =>
        have hsub1 : (R.filter fun p ↦ (i + 1) + j ≤ p.1 + p.2) ⊆
            R.filter fun p ↦ i + j ≤ p.1 + p.2 := by
          intro p hp
          simp only [Finset.mem_filter] at hp ⊢
          exact ⟨hp.1, by omega⟩
        have hsub2 : (R.filter fun p ↦ i + (j + 1) ≤ p.1 + p.2) ⊆
            R.filter fun p ↦ i + j ≤ p.1 + p.2 := by
          intro p hp
          simp only [Finset.mem_filter] at hp ⊢
          exact ⟨hp.1, by omega⟩
        exact ⟨bobUpStrategy_isWinningFrom_aux r a b R (remA' + remB) (i + 1) j remA' remB rfl
            ((Finset.card_le_card hsub1).trans hcard),
          bobUpStrategy_isWinningFrom_aux r a b R (remA' + remB) i (j + 1) remA' remB rfl
            ((Finset.card_le_card hsub2).trans hcard)⟩

/-- `bobUpStrategy` is winning whenever `r ≤ b`. -/
theorem bobUpStrategy_isWinning {r a b : ℕ} (h : r ≤ b) :
    (bobUpStrategy r a b).IsWinning := by
  intro R hR
  exact bobUpStrategy_isWinningFrom_aux r a b R (a + b) 0 0 a b rfl
    ((Finset.card_filter_le R _).trans (hR.trans h))

/-- If `r ≤ b`, then Bob has a winning strategy in the `(r, a, b)`-game. -/
theorem bobWinsGame_of_r_le_b {r a b : ℕ} (h : r ≤ b) : BobWinsGame r a b :=
  (exists_bobGameStrategy_iff_bobWinsGame r a b).mp
    ⟨bobUpStrategy r a b, bobUpStrategy_isWinning h⟩

/-- Alice's "kite" red cell set (Remark 1): a diagonal tail `{(k, k) | k < min a (b + 1)}`
together with the reachable triangle `T_{a + b}(a, a)` when `a ≤ b`. -/
def aliceKiteCells (a b : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (min a (b + 1))).image fun k ↦ (k, k)) ∪
    if a ≤ b then reachableTriangle (a + b) a a else ∅

theorem card_aliceKiteCells_of_lt {a b : ℕ} (h : b < a) :
    (aliceKiteCells a b).card = b + 1 := by
  have hmin : min a (b + 1) = b + 1 := by omega
  simp only [aliceKiteCells, hmin]
  split_ifs
  · omega
  · simp only [Finset.union_empty]
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    exact hxy.1

theorem card_aliceKiteCells_of_le {a b : ℕ} (h : a ≤ b) :
    (aliceKiteCells a b).card = a + (b - a + 1) * (b - a + 2) / 2 := by
  have hmin : min a (b + 1) = a := by omega
  simp only [aliceKiteCells, hmin]
  split_ifs
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective, Finset.card_range, card_reachableTriangle (by omega)]
    · have heq : a + b - (a + a) = b - a := by omega
      rw [heq]
    · intro x y hxy
      simp only [Prod.mk.injEq] at hxy
      exact hxy.1
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_image] at hp1
    rw [mem_reachableTriangle] at hp2
    rcases hp1 with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    omega

/-- Alice's explicit kite strategy (Remark 1): play `aliceKiteCells a b` initially, and at any
white cell `(i, j)` return toward the main diagonal (`right` if `i < j`, `up` otherwise). -/
def aliceKiteStrategy (r a b : ℕ) (hr : (aliceKiteCells a b).card ≤ r) :
    AliceGameStrategy r a b :=
  ⟨aliceKiteCells a b, hr, fun i j _ _ ↦ if i < j then .right else .up⟩

private theorem aliceKiteStrat_isWinningFrom_of_triangle {r a b : ℕ}
    (hr : (aliceKiteCells a b).card ≤ r) (hab : a ≤ b) :
    ∀ n i j remA remB, remA + remB = n →
      a ≤ i → a ≤ j → i + j + remA + remB = a + b →
      (aliceKiteStrategy r a b hr).IsWinningFrom i j remA remB
  | _, i, j, remA, remB, _, hi, hj, hsum => by
    have hij : (i, j) ∈ (aliceKiteStrategy r a b hr).redCells := by
      simp only [aliceKiteStrategy, aliceKiteCells, Finset.mem_union]
      right
      split_ifs
      rw [mem_reachableTriangle]
      exact ⟨by omega, hi, hj⟩
    rw [AliceGameStrategy.isWinningFrom_def]
    split_ifs
    cases remB with
    | zero => trivial
    | succ remB' =>
      exact ⟨aliceKiteStrat_isWinningFrom_of_triangle hr hab (remA + remB')
          (i + 1) j remA remB' rfl (by omega) hj (by omega),
        aliceKiteStrat_isWinningFrom_of_triangle hr hab (remA + remB')
          i (j + 1) remA remB' rfl hi (by omega) (by omega)⟩

private theorem aliceKiteStrat_isWinningFrom_diag {r a b : ℕ}
    (hr : (aliceKiteCells a b).card ≤ r) :
    ∀ n i j remA remB, remA + remB = n →
      i + j + remA + remB = a + b →
      ((i = j ∧ i < min a (b + 1) ∧ remB ≤ b - i ∧
          (a ≤ b → remA = a - i) ∧ (b < a → remB < remA)) ∨
       ((i = j + 1 ∨ j = i + 1) ∧ min i j < min a (b + 1) ∧ remB + 1 ≤ b - min i j ∧
          (a ≤ b → remA = a - min i j) ∧ (b < a → remB + 1 < remA))) →
      (aliceKiteStrategy r a b hr).IsWinningFrom i j remA remB
  | _, i, j, remA, remB, _, hsum, hinv => by
    rw [AliceGameStrategy.isWinningFrom_def]
    rcases hinv with ⟨rfl, himin, hremB, hleA, hltA⟩ | ⟨hdiff, hmmin, hremB, hleA, hltA⟩
    · have hij : (i, i) ∈ (aliceKiteStrategy r a b hr).redCells := by
        simp only [aliceKiteStrategy, aliceKiteCells, Finset.mem_union, Finset.mem_image,
          Finset.mem_range]
        exact Or.inl ⟨i, himin, rfl⟩
      split_ifs
      cases remB with
      | zero => trivial
      | succ remB' =>
        refine ⟨aliceKiteStrat_isWinningFrom_diag hr (remA + remB') (i + 1) i remA remB'
            rfl (by omega) (Or.inr ⟨Or.inl rfl, by omega, by omega, fun h ↦ by simp [hleA h],
              fun h ↦ by have := hltA h; omega⟩),
          aliceKiteStrat_isWinningFrom_diag hr (remA + remB') i (i + 1) remA remB'
            rfl (by omega) (Or.inr ⟨Or.inr rfl, by omega, by omega, fun h ↦ by simp [hleA h],
              fun h ↦ by have := hltA h; omega⟩)⟩
    · have hij : (i, j) ∉ (aliceKiteStrategy r a b hr).redCells := by
        simp only [aliceKiteStrategy, aliceKiteCells, Finset.mem_union, Finset.mem_image,
          Finset.mem_range, not_or]
        refine ⟨?_, ?_⟩
        · rintro ⟨k, _, hk⟩
          simp only [Prod.mk.injEq] at hk
          omega
        · split_ifs with hab
          · rw [mem_reachableTriangle]
            omega
          · simp
      cases remA with
      | zero =>
        by_cases hab : a ≤ b
        · have := hleA hab; omega
        · have := hltA (by omega); omega
      | succ remA' =>
        split_ifs
        dsimp only
        have hnext : ((aliceKiteStrategy r a b hr).move i j (remA' + 1) remB).step (i, j) =
            (min i j + 1, min i j + 1) := by
          dsimp only [aliceKiteStrategy]
          split_ifs with hij'
          · rcases hdiff with rfl | rfl <;> simp [MoveDir.step]; omega
          · rcases hdiff with rfl | rfl <;> simp [MoveDir.step]; omega
        rw [hnext]
        by_cases hlt : min i j + 1 < min a (b + 1)
        · exact aliceKiteStrat_isWinningFrom_diag hr (remA' + remB)
            (min i j + 1) (min i j + 1) remA' remB rfl (by omega)
            (Or.inl ⟨rfl, hlt, by omega, fun h ↦ by have := hleA h; omega,
              fun h ↦ by have := hltA h; omega⟩)
        · have h1 : min i j + 1 = min a (b + 1) := by omega
          have hab : a ≤ b := by omega
          have heq : min i j + 1 = a := by omega
          rw [heq]
          exact aliceKiteStrat_isWinningFrom_of_triangle hr hab (remA' + remB) a a remA' remB rfl
            le_rfl le_rfl (by omega)

/-- Alice's explicit kite strategy is winning whenever `(aliceKiteCells a b).card ≤ r`. -/
theorem aliceKiteStrategy_isWinning {r a b : ℕ} (hr : (aliceKiteCells a b).card ≤ r) :
    (aliceKiteStrategy r a b hr).IsWinning := by
  by_cases hab : a ≤ b
  · cases a with
    | zero =>
      exact aliceKiteStrat_isWinningFrom_of_triangle hr hab (0 + b) 0 0 0 b rfl
        le_rfl le_rfl (by omega)
    | succ a' =>
      exact aliceKiteStrat_isWinningFrom_diag hr (a' + 1 + b) 0 0 (a' + 1) b rfl (by omega)
        (Or.inl ⟨rfl, by omega, by omega, fun _ ↦ rfl, fun h ↦ by omega⟩)
  · have hlt : b < a := by omega
    have hcard := hr
    rw [card_aliceKiteCells_of_lt hlt] at hcard
    exact aliceKiteStrat_isWinningFrom_diag hr (a + b) 0 0 a b rfl (by omega)
      (Or.inl ⟨rfl, by omega, by omega, fun h ↦ absurd h hab, fun _ ↦ by omega⟩)

/-- If `b < a` and `b < r`, then Alice has a winning strategy in the `(r, a, b)`-game. -/
theorem aliceWinsGame_of_b_lt_a_of_b_lt_r {r a b : ℕ} (hba : b < a) (hbr : b < r) :
    AliceWinsGame r a b := by
  have hr : (aliceKiteCells a b).card ≤ r := by
    rw [card_aliceKiteCells_of_lt hba]
    omega
  exact (exists_aliceGameStrategy_iff_aliceWinsGame r a b).mp
    ⟨aliceKiteStrategy r a b hr, aliceKiteStrategy_isWinning hr⟩

/-- If `a ≤ b`, `b < r`, and `(b - a + 1) * (b - a + 2) / 2 ≤ r - a`, then Alice has a winning
strategy in the `(r, a, b)`-game. -/
theorem aliceWinsGame_of_le {r a b : ℕ} (hab : a ≤ b) (hbr : b < r)
    (hle : (b - a + 1) * (b - a + 2) / 2 ≤ r - a) :
    AliceWinsGame r a b := by
  have hr : (aliceKiteCells a b).card ≤ r := by
    rw [card_aliceKiteCells_of_le hab]
    omega
  exact (exists_aliceGameStrategy_iff_aliceWinsGame r a b).mp
    ⟨aliceKiteStrategy r a b hr, aliceKiteStrategy_isWinning hr⟩

/-- If Bob can reach a white cell `(u, v) ∉ R` from `(i, j)` within `B` moves when Alice has `0`
moves remaining, then Bob wins from `(i, j)`. -/
theorem bobWinsFrom_zero_left (R : Finset (ℕ × ℕ)) :
    ∀ B i j, (∃ u v, i ≤ u ∧ j ≤ v ∧ u + v ≤ i + j + B ∧ (u, v) ∉ R) →
      BobWinsFrom R i j 0 B
  | B, i, j, ⟨u, v, hiu, hjv, huv, huvR⟩ => by
    by_cases hij : (i, j) ∈ R
    · have hne : u ≠ i ∨ v ≠ j := by
        by_contra h
        push Not at h
        exact huvR ((Prod.ext h.1 h.2 : (u, v) = (i, j)) ▸ hij)
      have hB : 1 ≤ B := by rcases hne with h1 | h2 <;> omega
      obtain ⟨B', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B ≠ 0)
      rw [bobWinsFrom_mem_succ hij]
      by_cases hiu' : i + 1 ≤ u
      · exact Or.inl (bobWinsFrom_zero_left R B' (i + 1) j ⟨u, v, hiu', hjv, by omega, huvR⟩)
      · exact Or.inr (bobWinsFrom_zero_left R B' i (j + 1) ⟨u, v, hiu, by omega, by omega, huvR⟩)
    · exact (bobWinsFrom_notMem_zero hij).mpr trivial

/-- Base case `a = 0`: Alice wins the `(r, 0, b)`-game iff `(b + 1) * (b + 2) / 2 ≤ r`. -/
theorem aliceWinsGame_zero_iff (r b : ℕ) :
    AliceWinsGame r 0 b ↔ (b + 1) * (b + 2) / 2 ≤ r := by
  constructor
  · rintro ⟨R, hR, hAlice⟩
    by_contra hlt
    push Not at hlt
    have hcard : R.card < (reachableTriangle b 0 0).card := by
      rw [card_reachableTriangle (by omega)]
      simp only [Nat.add_zero, Nat.sub_zero]
      omega
    have hnot : ¬ reachableTriangle b 0 0 ⊆ R := fun hsub ↦
      Nat.not_lt_of_ge (Finset.card_le_card hsub) hcard
    rw [Finset.not_subset] at hnot
    rcases hnot with ⟨⟨u, v⟩, huv_tri, huvR⟩
    rw [mem_reachableTriangle] at huv_tri
    have hBob : BobWinsFrom R 0 0 0 b :=
      bobWinsFrom_zero_left R b 0 0 ⟨u, v, huv_tri.2.1, huv_tri.2.2, by omega, huvR⟩
    exact (bobWinsFrom_iff_not_aliceWinsFrom R 0 0 0 b).mp hBob hAlice
  · intro hle
    have h1 : (b + 1) * 2 ≤ (b + 1) * (b + 2) :=
      Nat.mul_le_mul_left (b + 1) (by omega : 2 ≤ b + 2)
    have htri : b < (b + 1) * (b + 2) / 2 := by omega
    exact aliceWinsGame_of_le (Nat.zero_le b) (lt_of_lt_of_le htri hle) (by simpa using hle)

/-- Base case `a = 0`: Bob wins the `(r, 0, b)`-game iff `r < (b + 1) * (b + 2) / 2`. -/
theorem bobWinsGame_zero_iff (r b : ℕ) :
    BobWinsGame r 0 b ↔ r < (b + 1) * (b + 2) / 2 := by
  rw [bobWinsGame_iff_not_aliceWinsGame, aliceWinsGame_zero_iff]
  omega

/-! ### The Inductive Step Lemma -/

/-- Shifted red set `{(0, 0)} ∪ {(i + 1, j + 1) | (i, j) ∈ R}` used in the Alice inductive step.
-/
def aliceShiftCells (R : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  insert (0, 0) (R.image fun p ↦ (p.1 + 1, p.2 + 1))

theorem card_aliceShiftCells_le (R : Finset (ℕ × ℕ)) :
    (aliceShiftCells R).card ≤ R.card + 1 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le)

private theorem mem_aliceShiftCells_succ (R : Finset (ℕ × ℕ)) (i j : ℕ) :
    (i + 1, j + 1) ∈ aliceShiftCells R ↔ (i, j) ∈ R := by
  simp only [aliceShiftCells, Finset.mem_insert, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro (⟨h1, _⟩ | ⟨⟨x, y⟩, hxy, h1, h2⟩)
    · omega
    · obtain ⟨rfl, rfl⟩ : x = i ∧ y = j := ⟨by omega, by omega⟩
      exact hxy
  · intro hij
    exact Or.inr ⟨(i, j), hij, rfl, rfl⟩

private theorem aliceWinsFrom_shift (R : Finset (ℕ × ℕ)) :
    ∀ n i j a' b', a' + b' = n →
      AliceWinsFrom R i j a' b' →
      AliceWinsFrom (aliceShiftCells R) (i + 1) (j + 1) a' b'
  | _, i, j, a', b', _, hAlice => by
    by_cases hij : (i, j) ∈ R
    · have hij' : (i + 1, j + 1) ∈ aliceShiftCells R := (mem_aliceShiftCells_succ R i j).mpr hij
      cases b' with
      | zero => exact (aliceWinsFrom_mem_zero hij').mpr trivial
      | succ b'' =>
        rw [aliceWinsFrom_mem_succ hij] at hAlice
        rw [aliceWinsFrom_mem_succ hij']
        exact ⟨aliceWinsFrom_shift R (a' + b'') (i + 1) j a' b'' rfl hAlice.1,
          aliceWinsFrom_shift R (a' + b'') i (j + 1) a' b'' rfl hAlice.2⟩
    · have hij' : (i + 1, j + 1) ∉ aliceShiftCells R :=
        fun h ↦ hij ((mem_aliceShiftCells_succ R i j).mp h)
      cases a' with
      | zero => exact False.elim ((aliceWinsFrom_notMem_zero hij).mp hAlice)
      | succ a'' =>
        rw [aliceWinsFrom_notMem_succ hij] at hAlice
        rw [aliceWinsFrom_notMem_succ hij']
        rcases hAlice with hR | hU
        · exact Or.inl (aliceWinsFrom_shift R (a'' + b') (i + 1) j a'' b' rfl hR)
        · exact Or.inr (aliceWinsFrom_shift R (a'' + b') i (j + 1) a'' b' rfl hU)

/-- Inductive step for Alice: if Alice has a winning strategy in the `(r, a, b)`-game, then she
has a winning strategy in the `(r + 1, a + 1, b + 1)`-game. -/
theorem aliceWinsGame_succ (r a b : ℕ) :
    AliceWinsGame r a b → AliceWinsGame (r + 1) (a + 1) (b + 1) := by
  rintro ⟨R, hR, hAlice⟩
  refine ⟨aliceShiftCells R, (card_aliceShiftCells_le R).trans (Nat.succ_le_succ hR), ?_⟩
  have h00 : (0, 0) ∈ aliceShiftCells R := Finset.mem_insert_self _ _
  have h10 : (1, 0) ∉ aliceShiftCells R := by
    simp [aliceShiftCells]
  have h01 : (0, 1) ∉ aliceShiftCells R := by
    simp [aliceShiftCells]
  rw [aliceWinsFrom_mem_succ h00, aliceWinsFrom_notMem_succ h10, aliceWinsFrom_notMem_succ h01]
  have h11 := aliceWinsFrom_shift R (a + b) 0 0 a b rfl hAlice
  exact ⟨Or.inr h11, Or.inl h11⟩

/-- Case 1 (no-triangle) reduction for Bob's inductive step: remove from `R` all cells at maximal
taxicab distance `i + j` from the origin. -/
def noTriangleReduction (R : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  if h : R.Nonempty then
    let M := R.sup' h fun p ↦ p.1 + p.2
    R.filter fun p ↦ p.1 + p.2 < M
  else ∅

theorem noTriangleReduction_subset (R : Finset (ℕ × ℕ)) : noTriangleReduction R ⊆ R := by
  by_cases h : R.Nonempty
  · simp only [noTriangleReduction, h, ↓reduceDIte]
    exact Finset.filter_subset _ _
  · simp [noTriangleReduction, h]

theorem card_noTriangleReduction_le (R : Finset (ℕ × ℕ)) :
    (noTriangleReduction R).card ≤ R.card - 1 := by
  by_cases h : R.Nonempty
  · obtain ⟨m, hmR, hmM⟩ := Finset.exists_mem_eq_sup' h fun p ↦ p.1 + p.2
    have hsub : noTriangleReduction R ⊆ R.erase m := by
      intro p hp
      simp only [noTriangleReduction, h, ↓reduceDIte, Finset.mem_filter] at hp
      rw [Finset.mem_erase]
      refine ⟨fun heq ↦ ?_, hp.1⟩
      rw [heq, ← hmM] at hp
      omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hmR] at hc
    exact hc
  · simp [noTriangleReduction, h]

private theorem coordSum_le_of_mem_sdiff_noTriangleReduction {R : Finset (ℕ × ℕ)}
    {p q : ℕ × ℕ} (hp : p ∈ R \ noTriangleReduction R) (hq : q ∈ R) :
    q.1 + q.2 ≤ p.1 + p.2 := by
  rw [Finset.mem_sdiff] at hp
  have hne : R.Nonempty := ⟨q, hq⟩
  have hle : q.1 + q.2 ≤ R.sup' hne fun x ↦ x.1 + x.2 :=
    Finset.le_sup' (fun x ↦ x.1 + x.2) hq
  have hpnot : ¬ p.1 + p.2 < R.sup' hne fun x ↦ x.1 + x.2 := by
    intro hlt
    exact hp.2 (by simp [noTriangleReduction, hne, hp.1, hlt])
  omega

private theorem bobWinsFrom_of_all_coordSum_lt (R : Finset (ℕ × ℕ)) :
    ∀ n i j a' b', a' + b' = n →
      (∀ q ∈ R, q.1 + q.2 < i + j) →
      BobWinsFrom R i j a' b'
  | _, i, j, a', b', _, hlt => by
    have hij : (i, j) ∉ R := fun h ↦ absurd (hlt (i, j) h) (by omega)
    cases a' with
    | zero => exact (bobWinsFrom_notMem_zero hij).mpr trivial
    | succ a'' =>
      rw [bobWinsFrom_notMem_succ hij]
      exact ⟨bobWinsFrom_of_all_coordSum_lt R (a'' + b') (i + 1) j a'' b' rfl
          (fun q hq ↦ by have := hlt q hq; omega),
        bobWinsFrom_of_all_coordSum_lt R (a'' + b') i (j + 1) a'' b' rfl
          (fun q hq ↦ by have := hlt q hq; omega)⟩

private theorem bobWinsFrom_succ_of_noTriangle (R : Finset (ℕ × ℕ)) (a b : ℕ)
    (hno : ∀ q ∈ R, q.1 + q.2 ≤ a + b + 1) :
    ∀ n i j a' b', a' + b' = n → i + j + a' + b' = a + b →
      BobWinsFrom (noTriangleReduction R) i j a' b' →
      BobWinsFrom R i j (a' + 1) (b' + 1)
  | _, i, j, a', b', _, hsum, hBob => by
    set R' := noTriangleReduction R
    by_cases hij_rem : (i, j) ∈ R \ R'
    · have hij : (i, j) ∈ R := (Finset.mem_sdiff.mp hij_rem).1
      rw [bobWinsFrom_mem_succ hij]
      refine Or.inl (bobWinsFrom_of_all_coordSum_lt R (a' + 1 + b') (i + 1) j (a' + 1) b' rfl ?_)
      intro q hq
      have hqle := coordSum_le_of_mem_sdiff_noTriangleReduction hij_rem hq
      omega
    · by_cases hij' : (i, j) ∈ R'
      · have hij : (i, j) ∈ R := noTriangleReduction_subset R hij'
        cases b' with
        | zero => exact False.elim ((bobWinsFrom_mem_zero hij').mp hBob)
        | succ b'' =>
          rw [bobWinsFrom_mem_succ hij'] at hBob
          rw [bobWinsFrom_mem_succ hij]
          rcases hBob with hR | hU
          · exact Or.inl (bobWinsFrom_succ_of_noTriangle R a b hno
              (a' + b'') (i + 1) j a' b'' rfl (by omega) hR)
          · exact Or.inr (bobWinsFrom_succ_of_noTriangle R a b hno
              (a' + b'') i (j + 1) a' b'' rfl (by omega) hU)
      · have hij : (i, j) ∉ R := fun h ↦ hij_rem (Finset.mem_sdiff.mpr ⟨h, hij'⟩)
        cases a' with
        | zero =>
          rw [bobWinsFrom_notMem_succ hij]
          refine ⟨bobWinsFrom_zero_left R (b' + 1) (i + 1) j
              ⟨i + 1 + (b' + 1), j, by omega, le_rfl, by omega, fun hmem ↦ ?_⟩,
            bobWinsFrom_zero_left R (b' + 1) i (j + 1)
              ⟨i + (b' + 1), j + 1, by omega, le_rfl, by omega, fun hmem ↦ ?_⟩⟩
          · have := hno _ hmem
            omega
          · have := hno _ hmem
            omega
        | succ a'' =>
          rw [bobWinsFrom_notMem_succ hij'] at hBob
          rw [bobWinsFrom_notMem_succ hij]
          exact ⟨bobWinsFrom_succ_of_noTriangle R a b hno
              (a'' + b') (i + 1) j a'' b' rfl (by omega) hBob.1,
            bobWinsFrom_succ_of_noTriangle R a b hno
              (a'' + b') i (j + 1) a'' b' rfl (by omega) hBob.2⟩

/-- Pink cells added to `R ∩ T_n` in Case 2 (triangle case) of Bob's inductive step: cells
`(i, j) ∈ T_n \ R` adjacent via `(i + 1, j)` or `(i, j + 1)` to some subtriangle
`T_{n + 2}(q₁, q₂) ⊆ R`. -/
def pinkCells (R : Finset (ℕ × ℕ)) (n : ℕ) : Finset (ℕ × ℕ) :=
  (gameTriangle n \ R).filter fun p ↦
    ∃ q ∈ gameTriangle (n + 2), reachableTriangle (n + 2) q.1 q.2 ⊆ R ∧
      ((p.1 + 1, p.2) ∈ reachableTriangle (n + 2) q.1 q.2 ∨
       (p.1, p.2 + 1) ∈ reachableTriangle (n + 2) q.1 q.2)

/-- Case 2 (triangle case) mental red set `R' = (R ∩ T_n) ∪ pinkCells R n`. -/
def triangleReduction (R : Finset (ℕ × ℕ)) (n : ℕ) : Finset (ℕ × ℕ) :=
  (R ∩ gameTriangle n) ∪ pinkCells R n

/-- Diagonal shift `p ↦ (p.1 + t, p.2 + t)` with `t = (n + 2 - (p.1 + p.2)) / 2` mapping pink
cells into unreachable red cells `R \ T_n`. -/
def diagShift (n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let t := (n + 2 - (p.1 + p.2)) / 2
  (p.1 + t, p.2 + t)

private theorem diagShift_mem_sdiff_of_vertex {R : Finset (ℕ × ℕ)} {n : ℕ} {q : ℕ × ℕ}
    (hq : q ∈ gameTriangle (n + 2)) (hsub : reachableTriangle (n + 2) q.1 q.2 ⊆ R) :
    diagShift n q ∈ R \ gameTriangle n := by
  rw [mem_gameTriangle] at hq
  dsimp only [diagShift]
  set t := (n + 2 - (q.1 + q.2)) / 2
  have hsum1 : n + 1 ≤ (q.1 + t) + (q.2 + t) := by omega
  have hsum2 : (q.1 + t) + (q.2 + t) ≤ n + 2 := by omega
  rw [Finset.mem_sdiff, mem_gameTriangle]
  refine ⟨hsub ?_, by omega⟩
  rw [mem_reachableTriangle]
  exact ⟨hsum2, by omega, by omega⟩

private theorem adj_triangle_coords {n : ℕ} {p q : ℕ × ℕ}
    (h : (p.1 + 1, p.2) ∈ reachableTriangle n q.1 q.2 ∨
         (p.1, p.2 + 1) ∈ reachableTriangle n q.1 q.2) :
    q.1 ≤ p.1 + 1 ∧ q.2 ≤ p.2 + 1 ∧ q.1 + q.2 ≤ p.1 + p.2 + 1 := by
  rcases h with h | h <;> rw [mem_reachableTriangle] at h <;> omega

private theorem diagShift_mem_sdiff_of_pink {R : Finset (ℕ × ℕ)} {n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ pinkCells R n) :
    diagShift n p ∈ R \ gameTriangle n := by
  rw [pinkCells, Finset.mem_filter, Finset.mem_sdiff, mem_gameTriangle] at hp
  rcases hp with ⟨⟨hp_le, _⟩, q, _, hsub, hadj⟩
  obtain ⟨hq1, hq2, _⟩ := adj_triangle_coords hadj
  dsimp only [diagShift]
  set t := (n + 2 - (p.1 + p.2)) / 2
  have ht : 1 ≤ t := by omega
  have hsum1 : n + 1 ≤ (p.1 + t) + (p.2 + t) := by omega
  have hsum2 : (p.1 + t) + (p.2 + t) ≤ n + 2 := by omega
  rw [Finset.mem_sdiff, mem_gameTriangle]
  refine ⟨hsub ?_, by omega⟩
  rw [mem_reachableTriangle]
  exact ⟨hsum2, by omega, by omega⟩

private theorem diagShift_injOn_pinkCells (R : Finset (ℕ × ℕ)) (n : ℕ) :
    Set.InjOn (diagShift n) (pinkCells R n) := by
  intro p₁ hp₁ p₂ hp₂ heq
  rw [Finset.mem_coe, pinkCells, Finset.mem_filter, Finset.mem_sdiff, mem_gameTriangle] at hp₁ hp₂
  rcases hp₁ with ⟨⟨hp₁_le, hp₁R⟩, q₁, _, hsub₁, hadj₁⟩
  rcases hp₂ with ⟨⟨hp₂_le, hp₂R⟩, q₂, _, hsub₂, hadj₂⟩
  obtain ⟨hq₁1, hq₁2, _⟩ := adj_triangle_coords hadj₁
  obtain ⟨hq₂1, hq₂2, _⟩ := adj_triangle_coords hadj₂
  dsimp only [diagShift] at heq
  set t₁ := (n + 2 - (p₁.1 + p₁.2)) / 2
  set t₂ := (n + 2 - (p₂.1 + p₂.2)) / 2
  simp only [Prod.mk.injEq] at heq
  rcases lt_trichotomy t₁ t₂ with hlt | _ | hgt
  · exact False.elim (hp₁R (hsub₂ (mem_reachableTriangle.mpr ⟨by omega, by omega, by omega⟩)))
  · exact Prod.ext (by omega) (by omega)
  · exact False.elim (hp₂R (hsub₁ (mem_reachableTriangle.mpr ⟨by omega, by omega, by omega⟩)))

theorem card_triangleReduction_lt {R : Finset (ℕ × ℕ)} {n : ℕ}
    (hex : ∃ q ∈ gameTriangle (n + 2), reachableTriangle (n + 2) q.1 q.2 ⊆ R) :
    (triangleReduction R n).card < R.card := by
  set Tset := (gameTriangle (n + 2)).filter fun q ↦ reachableTriangle (n + 2) q.1 q.2 ⊆ R
  have hTne : Tset.Nonempty := by
    rcases hex with ⟨q, hq1, hq2⟩
    exact ⟨q, Finset.mem_filter.mpr ⟨hq1, hq2⟩⟩
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := Finset.exists_min_image Tset (fun q ↦ q.1 + q.2) hTne
  rw [Finset.mem_filter, mem_gameTriangle] at hq₀_mem
  set z := diagShift n q₀
  have hz_sdiff : z ∈ R \ gameTriangle n :=
    diagShift_mem_sdiff_of_vertex (mem_gameTriangle.mpr hq₀_mem.1) hq₀_mem.2
  have hz_not_img : z ∉ (pinkCells R n).image (diagShift n) := by
    rw [Finset.mem_image]
    rintro ⟨p, hp, hpz⟩
    rw [pinkCells, Finset.mem_filter, Finset.mem_sdiff, mem_gameTriangle] at hp
    rcases hp with ⟨⟨hp_le, hpR⟩, q₁, hq₁_tri, hsub₁, hadj₁⟩
    obtain ⟨hq₁1, hq₁2, hq₁sum⟩ := adj_triangle_coords hadj₁
    dsimp only [z, diagShift] at hpz
    set t₀ := (n + 2 - (q₀.1 + q₀.2)) / 2
    set t₁ := (n + 2 - (p.1 + p.2)) / 2
    have ht₁ : 1 ≤ t₁ := by omega
    simp only [Prod.mk.injEq] at hpz
    rcases lt_trichotomy t₀ t₁ with hlt | _ | hgt
    · have hmin := hq₀_min q₁ (Finset.mem_filter.mpr ⟨hq₁_tri, hsub₁⟩)
      omega
    · have hp_eq : p = q₀ := Prod.ext (by omega) (by omega)
      exact hpR (hp_eq ▸ hq₀_mem.2 (mem_reachableTriangle.mpr ⟨hq₀_mem.1, le_rfl, le_rfl⟩))
    · exact hpR (hq₀_mem.2 (mem_reachableTriangle.mpr ⟨by omega, by omega, by omega⟩))
  have himg_sub : (pinkCells R n).image (diagShift n) ⊆ R \ gameTriangle n := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨p, hp, rfl⟩
    exact diagShift_mem_sdiff_of_pink hp
  have hpink_lt : (pinkCells R n).card < (R \ gameTriangle n).card := by
    rw [← Finset.card_image_of_injOn (diagShift_injOn_pinkCells R n)]
    exact Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset himg_sub).mpr ⟨z, hz_sdiff, hz_not_img⟩)
  have hdisj1 : Disjoint (R ∩ gameTriangle n) (pinkCells R n) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_inter] at hp1
    rw [pinkCells, Finset.mem_filter, Finset.mem_sdiff] at hp2
    exact hp2.1.2 hp1.1
  rw [triangleReduction, Finset.card_union_of_disjoint hdisj1]
  have hcardR := Finset.card_inter_add_card_sdiff R (gameTriangle n)
  omega

private theorem reachableTriangle_subset_triangleReduction_of_mem_pink {R : Finset (ℕ × ℕ)}
    {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ pinkCells R n) :
    reachableTriangle n p.1 p.2 ⊆ triangleReduction R n := by
  rw [pinkCells, Finset.mem_filter, Finset.mem_sdiff, mem_gameTriangle] at hp
  rcases hp with ⟨_, q, hq_tri, hsub, hadj⟩
  intro x hx
  rw [mem_reachableTriangle] at hx
  rw [triangleReduction, Finset.mem_union]
  by_cases hxR : x ∈ R
  · exact Or.inl (Finset.mem_inter.mpr ⟨hxR, mem_gameTriangle.mpr hx.1⟩)
  · refine Or.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨mem_gameTriangle.mpr hx.1, hxR⟩, q, hq_tri, hsub, ?_⟩)
    rcases hadj with hR | hU
    · rw [mem_reachableTriangle] at hR
      exact Or.inl (mem_reachableTriangle.mpr ⟨by omega, by omega, by omega⟩)
    · rw [mem_reachableTriangle] at hU
      exact Or.inr (mem_reachableTriangle.mpr ⟨by omega, by omega, by omega⟩)

private theorem not_bobWinsFrom_of_triangle (R' : Finset (ℕ × ℕ)) :
    ∀ b' i j a', reachableTriangle (i + j + a' + b') i j ⊆ R' →
      ¬ BobWinsFrom R' i j a' b'
  | b', i, j, a', hsub, hBob => by
    have hij : (i, j) ∈ R' := hsub (mem_reachableTriangle.mpr ⟨by omega, le_rfl, le_rfl⟩)
    cases b' with
    | zero => exact (bobWinsFrom_mem_zero hij).mp hBob
    | succ b'' =>
      rw [bobWinsFrom_mem_succ hij] at hBob
      rcases hBob with hR | hU
      · refine not_bobWinsFrom_of_triangle R' b'' (i + 1) j a' (fun x hx ↦ hsub ?_) hR
        rw [mem_reachableTriangle] at hx ⊢
        exact ⟨by omega, by omega, by omega⟩
      · refine not_bobWinsFrom_of_triangle R' b'' i (j + 1) a' (fun x hx ↦ hsub ?_) hU
        rw [mem_reachableTriangle] at hx ⊢
        exact ⟨by omega, by omega, by omega⟩

private theorem bobWinsFrom_succ_of_triangle (R : Finset (ℕ × ℕ)) (a b : ℕ) :
    ∀ k i j a' b', a' + b' = k → i + j + a' + b' = a + b →
      BobWinsFrom (triangleReduction R (a + b)) i j a' b' →
      BobWinsFrom R i j (a' + 1) (b' + 1)
  | _, i, j, a', b', _, hsum, hBob => by
    set R' := triangleReduction R (a + b)
    have hnot_pink : (i, j) ∉ pinkCells R (a + b) := fun hpink ↦
      not_bobWinsFrom_of_triangle R' b' i j a'
        (by
          have hsub := reachableTriangle_subset_triangleReduction_of_mem_pink hpink
          simpa [hsum] using hsub)
        hBob
    have hij_tri : (i, j) ∈ gameTriangle (a + b) := mem_gameTriangle.mpr (by omega)
    have hij_iff : (i, j) ∈ R' ↔ (i, j) ∈ R := by
      simp only [R', triangleReduction, Finset.mem_union, Finset.mem_inter, hij_tri, and_true]
      tauto
    by_cases hij' : (i, j) ∈ R'
    · have hij : (i, j) ∈ R := hij_iff.mp hij'
      cases b' with
      | zero => exact False.elim ((bobWinsFrom_mem_zero hij').mp hBob)
      | succ b'' =>
        rw [bobWinsFrom_mem_succ hij'] at hBob
        rw [bobWinsFrom_mem_succ hij]
        rcases hBob with hR | hU
        · exact Or.inl (bobWinsFrom_succ_of_triangle R a b (a' + b'') (i + 1) j a' b''
            rfl (by omega) hR)
        · exact Or.inr (bobWinsFrom_succ_of_triangle R a b (a' + b'') i (j + 1) a' b''
            rfl (by omega) hU)
    · have hij : (i, j) ∉ R := fun h ↦ hij' (hij_iff.mpr h)
      cases a' with
      | zero =>
        rw [bobWinsFrom_notMem_succ hij]
        have hnot1 : ¬ reachableTriangle (a + b + 2) (i + 1) j ⊆ R := fun hsub ↦
          hnot_pink (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hij_tri, hij⟩, (i + 1, j),
              mem_gameTriangle.mpr (by omega), hsub,
              Or.inl (mem_reachableTriangle.mpr ⟨by omega, le_rfl, le_rfl⟩)⟩)
        have hnot2 : ¬ reachableTriangle (a + b + 2) i (j + 1) ⊆ R := fun hsub ↦
          hnot_pink (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hij_tri, hij⟩, (i, j + 1),
              mem_gameTriangle.mpr (by omega), hsub,
              Or.inr (mem_reachableTriangle.mpr ⟨by omega, le_rfl, le_rfl⟩)⟩)
        rw [Finset.not_subset] at hnot1 hnot2
        rcases hnot1 with ⟨⟨u₁, v₁⟩, hu₁_tri, hu₁R⟩
        rcases hnot2 with ⟨⟨u₂, v₂⟩, hu₂_tri, hu₂R⟩
        rw [mem_reachableTriangle] at hu₁_tri hu₂_tri
        exact ⟨bobWinsFrom_zero_left R (b' + 1) (i + 1) j
            ⟨u₁, v₁, hu₁_tri.2.1, hu₁_tri.2.2, by omega, hu₁R⟩,
          bobWinsFrom_zero_left R (b' + 1) i (j + 1)
            ⟨u₂, v₂, hu₂_tri.2.1, hu₂_tri.2.2, by omega, hu₂R⟩⟩
      | succ a'' =>
        rw [bobWinsFrom_notMem_succ hij'] at hBob
        rw [bobWinsFrom_notMem_succ hij]
        exact ⟨bobWinsFrom_succ_of_triangle R a b (a'' + b') (i + 1) j a'' b'
            rfl (by omega) hBob.1,
          bobWinsFrom_succ_of_triangle R a b (a'' + b') i (j + 1) a'' b'
            rfl (by omega) hBob.2⟩

/-- Inductive step for Bob: if Bob has a winning strategy in the `(r, a, b)`-game, then he
has a winning strategy in the `(r + 1, a + 1, b + 1)`-game. -/
theorem bobWinsGame_succ (r a b : ℕ) :
    BobWinsGame r a b → BobWinsGame (r + 1) (a + 1) (b + 1) := by
  intro hBob R hR
  set R₀ := R ∩ gameTriangle (a + b + 2)
  have hR₀_card : R₀.card ≤ r + 1 := (Finset.card_le_card Finset.inter_subset_left).trans hR
  rw [← bobWinsFrom_inter_gameTriangle R (N := a + b + 2) (by omega)]
  change BobWinsFrom R₀ 0 0 (a + 1) (b + 1)
  by_cases hex : ∃ q ∈ gameTriangle (a + b + 2), reachableTriangle (a + b + 2) q.1 q.2 ⊆ R₀
  · have hlt : (triangleReduction R₀ (a + b)).card < R₀.card := card_triangleReduction_lt hex
    exact bobWinsFrom_succ_of_triangle R₀ a b (a + b) 0 0 a b rfl (by omega)
      (hBob _ (by omega))
  · have hno : ∀ q ∈ R₀, q.1 + q.2 ≤ a + b + 1 := by
      intro q hq
      have hq_tri := mem_gameTriangle.mp (Finset.mem_inter.mp hq).2
      by_contra hlt
      refine hex ⟨q, mem_gameTriangle.mpr hq_tri, fun x hx ↦ ?_⟩
      rw [mem_reachableTriangle] at hx
      exact (Prod.ext (by omega) (by omega) : x = q) ▸ hq
    exact bobWinsFrom_succ_of_noTriangle R₀ a b hno (a + b) 0 0 a b rfl (by omega)
      (hBob _ ((card_noTriangleReduction_le R₀).trans (by omega)))

/-! ### Polushkin's Theorem and Explicit Computable Strategies -/

/-- Bob has a winning strategy in the `(r, a, b)`-game iff `b ≥ r` or (`b ≥ a` and
`(b - a + 1) * (b - a + 2) / 2 > r - a`). -/
theorem bobWinsGame_iff (r a b : ℕ) :
    BobWinsGame r a b ↔
      b ≥ r ∨ (b ≥ a ∧ (b - a + 1) * (b - a + 2) / 2 > r - a) := by
  induction a generalizing r b with
  | zero =>
    by_cases hrb : r ≤ b
    · exact ⟨fun _ ↦ Or.inl hrb, fun _ ↦ bobWinsGame_of_r_le_b hrb⟩
    · rw [bobWinsGame_zero_iff]
      constructor
      · intro hlt
        exact Or.inr ⟨Nat.zero_le b, by simpa using hlt⟩
      · rintro (hle | ⟨_, hlt⟩)
        · exact absurd hle hrb
        · simpa using hlt
  | succ a' ih =>
    cases b with
    | zero =>
      cases r with
      | zero => exact ⟨fun _ ↦ Or.inl le_rfl, fun _ ↦ bobWinsGame_of_r_le_b le_rfl⟩
      | succ r' =>
        have hAlice : AliceWinsGame (r' + 1) (a' + 1) 0 :=
          aliceWinsGame_of_b_lt_a_of_b_lt_r (Nat.succ_pos a') (Nat.succ_pos r')
        have hnotBob : ¬ BobWinsGame (r' + 1) (a' + 1) 0 :=
          (aliceWinsGame_iff_not_bobWinsGame (r' + 1) (a' + 1) 0).mp hAlice
        constructor
        · intro h
          exact absurd h hnotBob
        · rintro (hle | ⟨hle, _⟩) <;> omega
    | succ b' =>
      cases r with
      | zero =>
        exact ⟨fun _ ↦ Or.inl (Nat.zero_le _), fun _ ↦ bobWinsGame_of_r_le_b (Nat.zero_le _)⟩
      | succ r' =>
        have hrhs : (b' + 1 ≥ r' + 1 ∨
            (b' + 1 ≥ a' + 1 ∧ (b' + 1 - (a' + 1) + 1) * (b' + 1 - (a' + 1) + 2) / 2 >
              r' + 1 - (a' + 1))) ↔
            (b' ≥ r' ∨ (b' ≥ a' ∧ (b' - a' + 1) * (b' - a' + 2) / 2 > r' - a')) := by
          simp only [Nat.succ_sub_succ_eq_sub]
          omega
        rw [hrhs, ← ih r' b']
        constructor
        · intro hBob
          by_contra hnot
          rw [← aliceWinsGame_iff_not_bobWinsGame] at hnot
          exact (bobWinsGame_iff_not_aliceWinsGame _ _ _).mp hBob
            (aliceWinsGame_succ r' a' b' hnot)
        · exact bobWinsGame_succ r' a' b'

/-- Alice has a winning strategy in the `(r, a, b)`-game iff
`¬ (b ≥ r ∨ (b ≥ a ∧ (b - a + 1) * (b - a + 2) / 2 > r - a))`. -/
theorem aliceWinsGame_iff (r a b : ℕ) :
    AliceWinsGame r a b ↔
      ¬ (b ≥ r ∨ (b ≥ a ∧ (b - a + 1) * (b - a + 2) / 2 > r - a)) := by
  rw [aliceWinsGame_iff_not_bobWinsGame, bobWinsGame_iff]

/-- Equivalent positive form of Alice's winning condition: `r > b` and either `b < a` or
`(b - a + 1) * (b - a + 2) / 2 ≤ r - a`. -/
theorem aliceWinsGame_iff_pos (r a b : ℕ) :
    AliceWinsGame r a b ↔
      r > b ∧ (b < a ∨ (b - a + 1) * (b - a + 2) / 2 ≤ r - a) := by
  rw [aliceWinsGame_iff]
  push Not
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_cases hab : a ≤ b
    · exact Or.inr (h2 hab)
    · exact Or.inl (by omega)
  · rintro ⟨h1, hba | hle⟩
    · exact ⟨h1, fun hab ↦ absurd hba (by omega)⟩
    · exact ⟨h1, fun _ ↦ hle⟩

/-- **Polushkin's Theorem** (Theorem 7): Complete characterization of winning conditions in the
`(r, a, b)`-game on `ℕ × ℕ`:
1. Bob has a winning strategy iff `b ≥ r` or (`b ≥ a` and `(b - a + 1) * (b - a + 2) / 2 > r - a`).
2. Alice has a winning strategy iff `r > b` and
   (`b < a` or `(b - a + 1) * (b - a + 2) / 2 ≤ r - a`). -/
theorem polushkin_theorem (r a b : ℕ) :
    (BobWinsGame r a b ↔
      b ≥ r ∨ (b ≥ a ∧ (b - a + 1) * (b - a + 2) / 2 > r - a)) ∧
    (AliceWinsGame r a b ↔
      r > b ∧ (b < a ∨ (b - a + 1) * (b - a + 2) / 2 ≤ r - a)) :=
  ⟨bobWinsGame_iff r a b, aliceWinsGame_iff_pos r a b⟩

/-- Explicit cardinality bound showing Alice's kite set `aliceKiteCells a b` uses at most `r`
red cells whenever Alice wins the `(r, a, b)`-game. -/
theorem card_aliceKiteCells_le_of_win {r a b : ℕ}
    (h : r > b ∧ (b < a ∨ (b - a + 1) * (b - a + 2) / 2 ≤ r - a)) :
    (aliceKiteCells a b).card ≤ r := by
  by_cases hba : b < a
  · rw [card_aliceKiteCells_of_lt hba]
    omega
  · have hab : a ≤ b := by omega
    rw [card_aliceKiteCells_of_le hab]
    rcases h with ⟨hbr, hba' | hle⟩
    · exact absurd hba' hba
    · omega

/-- Explicit winning strategy witnesses for Polushkin's theorem (Remark 1):
- If `b ≥ r`, Bob's always-up strategy `bobUpStrategy r a b` is winning.
- If `r > b ∧ b ≥ a ∧ (b - a + 1) * (b - a + 2) / 2 > r - a`, Bob has a constructive winning
  strategy `S : BobGameStrategy r a b`.
- If `r > b ∧ (b < a ∨ (b - a + 1) * (b - a + 2) / 2 ≤ r - a)`, Alice's explicit kite strategy
  `aliceKiteStrategy r a b hr` is winning. -/
theorem polushkin_explicit_strategies (r a b : ℕ) :
    (b ≥ r → (bobUpStrategy r a b).IsWinning) ∧
    (r > b ∧ b ≥ a ∧ (b - a + 1) * (b - a + 2) / 2 > r - a →
      ∃ S : BobGameStrategy r a b, S.IsWinning) ∧
    (∀ h : r > b ∧ (b < a ∨ (b - a + 1) * (b - a + 2) / 2 ≤ r - a),
      (aliceKiteStrategy r a b (card_aliceKiteCells_le_of_win h)).IsWinning) := by
  refine ⟨fun h ↦ bobUpStrategy_isWinning h, fun h ↦ ?_, fun h ↦ aliceKiteStrategy_isWinning _⟩
  exact (exists_bobGameStrategy_iff_bobWinsGame r a b).mpr
    ((bobWinsGame_iff r a b).mpr (Or.inr ⟨h.2.1, h.2.2⟩))

end Papers.arxiv_2307_04530
