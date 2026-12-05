module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Hahn, Michalis Xefteris, "The
   Covering Canadian Traveller Problem Revisited", arXiv:2304.14319,
   https://arxiv.org/abs/2304.14319. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14319.NearestNeighbor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Hurkens' Triangle-Chain Graph `G_p` and Lemma 1 (`lem:hurkens`)

This module formalizes Hurkens' triangle-chain graph `G_p` (Section 4 of Niklas Hahn and
Michalis Xefteris, *The Covering Canadian Traveller Problem Revisited*, `arXiv:2304.14319`,
Lemma 1 / `lem:hurkens`, based on Hurkens 1992):

* `HurkensVert p`: vertices of `G_p`: `2^p` lower vertices `lower 0, ..., lower (2^p-1)` and
  `2^p - 1` upper apex vertices `upper 0, ..., upper (2^p-2)` (`2^(p+1) - 1` vertices total).
* `hurkensGraph p`, `hurkensInstance p`: the unit-weight chain of `2^p - 1` triangles starting at
  `hurkensLeft p = lower 0`, with right corner `hurkensRight p = lower (2^p - 1)` and middle apex
  `hurkensMid p hp = upper (2^(p-1) - 1)`.
* `hurkensDist p` and `vertexDist_hurkensGraph`: exact closed-form shortest-path distances in `G_p`.
* `hurkensNNSeq p hp`: the recursive Nearest Neighbor visiting sequence starting at `l_p` and
  ending at `m_p`.
* `hurkens_nn_tour` (**Lemma 1**): for every `p ≥ 1`, `hurkensNNSeq p hp` is a Nearest Neighbor
  order on `G_p` starting at `l_p` and visiting `m_p` last before returning to `l_p`, realized by
  an `IsNearestNeighborWalk` of exact length `(p + 4) * 2^(p - 1) - 2`.
-/

public section

namespace Papers.arxiv_2304_14319

open SimpleGraph

/-! ### Vertices and graph structure of Hurkens' triangle chain `G_p` -/

/-- A vertex of Hurkens' triangle-chain graph `G_p` (`2^p - 1` unit-weight triangles):
either a lower base vertex `lower i` (`i < 2^p`) or an upper apex vertex `upper i` (`i < 2^p - 1`)
connected to `lower i` and `lower (i + 1)`. -/
inductive HurkensVert (p : ℕ) where
  | lower (i : Fin (2 ^ p))
  | upper (i : Fin (2 ^ p - 1))
  deriving DecidableEq

/-- Equivalence between `HurkensVert p` and `Fin (2 ^ p) ⊕ Fin (2 ^ p - 1)`. -/
@[expose] def hurkensVertEquivSum (p : ℕ) : HurkensVert p ≃ Fin (2 ^ p) ⊕ Fin (2 ^ p - 1) where
  toFun
    | .lower i => Sum.inl i
    | .upper i => Sum.inr i
  invFun
    | Sum.inl i => .lower i
    | Sum.inr i => .upper i
  left_inv v := by cases v <;> rfl
  right_inv s := by cases s <;> rfl

instance instFintypeHurkensVert (p : ℕ) : Fintype (HurkensVert p) :=
  Fintype.ofEquiv _ (hurkensVertEquivSum p).symm

theorem card_hurkensVert (p : ℕ) : Fintype.card (HurkensVert p) = 2 ^ (p + 1) - 1 := by
  rw [Fintype.card_congr (hurkensVertEquivSum p), Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, pow_succ]
  have hpos : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  omega

/-- The leftmost lower vertex `l_p` of `G_p`. -/
@[expose] def hurkensLeft (p : ℕ) : HurkensVert p :=
  .lower ⟨0, Nat.two_pow_pos p⟩

theorem hurkensLeft_eq_lower (p : ℕ) :
    hurkensLeft p = .lower ⟨0, Nat.two_pow_pos p⟩ :=
  rfl

theorem hurkensLeft_ne_upper (p : ℕ) (i : Fin (2 ^ p - 1)) :
    hurkensLeft p ≠ .upper i := by
  intro h
  cases h

instance instNonemptyHurkensVert (p : ℕ) : Nonempty (HurkensVert p) :=
  ⟨hurkensLeft p⟩

/-- The rightmost lower vertex `r_p` of `G_p`. -/
@[expose] def hurkensRight (p : ℕ) : HurkensVert p :=
  .lower ⟨2 ^ p - 1, Nat.sub_lt (Nat.two_pow_pos p) Nat.one_pos⟩

/-- The middle upper apex vertex `m_p` of `G_p` (for `p ≥ 1`). -/
@[expose] def hurkensMid (p : ℕ) (hp : 1 ≤ p) : HurkensVert p :=
  .upper ⟨2 ^ (p - 1) - 1, by
    have hpow : 2 ^ p = 2 * 2 ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
      ring
    have hpos : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
    omega⟩

/-- Adjacency predicate of Hurkens' triangle-chain graph `G_p`. -/
@[expose] def hurkensAdj (p : ℕ) : HurkensVert p → HurkensVert p → Prop
  | .lower i, .lower j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  | .lower i, .upper j => i.1 = j.1 ∨ i.1 = j.1 + 1
  | .upper i, .lower j => j.1 = i.1 ∨ j.1 = i.1 + 1
  | .upper _, .upper _ => False

/-- Hurkens' triangle-chain graph `G_p` on `2^(p+1) - 1` vertices (`2^p - 1` unit triangles). -/
@[expose] def hurkensGraph (p : ℕ) : SimpleGraph (HurkensVert p) where
  Adj := hurkensAdj p
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> simp only [hurkensAdj] at h ⊢
    · exact h.symm
    · exact h
    · exact h⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | lower i => simp only [hurkensAdj] at h; omega
    | upper i => exact False.elim h⟩

private theorem hurkensAdj_lower_succ (p i : ℕ) (hi : i < 2 ^ p) (hi1 : i + 1 < 2 ^ p) :
    (hurkensGraph p).Adj (.lower ⟨i, hi⟩) (.lower ⟨i + 1, hi1⟩) :=
  Or.inl rfl

private theorem hurkensAdj_upper_lower_left (p : ℕ) (i : Fin (2 ^ p - 1)) :
    (hurkensGraph p).Adj (.upper i) (.lower ⟨i.1, by omega⟩) :=
  Or.inl rfl

private theorem hurkensAdj_upper_lower_right (p : ℕ) (i : Fin (2 ^ p - 1)) :
    (hurkensGraph p).Adj (.upper i) (.lower ⟨i.1 + 1, by omega⟩) :=
  Or.inr rfl

private theorem hurkensAdj_lower_upper_left (p : ℕ) (i : Fin (2 ^ p - 1)) :
    (hurkensGraph p).Adj (.lower ⟨i.1, by omega⟩) (.upper i) :=
  Or.inl rfl

private theorem hurkensAdj_lower_upper_right (p : ℕ) (i : Fin (2 ^ p - 1)) :
    (hurkensGraph p).Adj (.lower ⟨i.1 + 1, by omega⟩) (.upper i) :=
  Or.inr rfl

/-- Closed-form combinatorial shortest-path distance in `G_p`. -/
@[expose] def hurkensDist (p : ℕ) : HurkensVert p → HurkensVert p → ℕ
  | .lower i, .lower j => (i.1 - j.1) + (j.1 - i.1)
  | .lower i, .upper j => if i.1 ≤ j.1 then j.1 - i.1 + 1 else i.1 - j.1
  | .upper i, .lower j => if j.1 ≤ i.1 then i.1 - j.1 + 1 else j.1 - i.1
  | .upper i, .upper j => if i = j then 0 else (i.1 - j.1) + (j.1 - i.1) + 1

theorem hurkensDist_self (p : ℕ) (x : HurkensVert p) : hurkensDist p x x = 0 := by
  cases x <;> simp [hurkensDist]

theorem hurkensDist_right_left (p : ℕ) :
    hurkensDist p (hurkensRight p) (hurkensLeft p) = 2 ^ p - 1 := by
  simp [hurkensRight, hurkensLeft, hurkensDist]

theorem hurkensDist_comm (p : ℕ) (x y : HurkensVert p) :
    hurkensDist p x y = hurkensDist p y x := by
  cases x with
  | lower i =>
    cases y with
    | lower j => simp only [hurkensDist]; omega
    | upper j => rfl
  | upper i =>
    cases y with
    | lower j => rfl
    | upper j =>
      simp only [hurkensDist]
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := Ne.symm h
        rw [ite_eq_right h, ite_eq_right h']; omega

theorem hurkensDist_le_add_one_of_adj (p : ℕ) {x y : HurkensVert p}
    (h : (hurkensGraph p).Adj x y) (z : HurkensVert p) :
    hurkensDist p x z ≤ hurkensDist p y z + 1 := by
  cases x with
  | lower i =>
    cases y with
    | lower j =>
      simp only [hurkensGraph, hurkensAdj] at h
      cases z with
      | lower k => simp only [hurkensDist]; omega
      | upper k => simp only [hurkensDist]; split_ifs <;> omega
    | upper j =>
      simp only [hurkensGraph, hurkensAdj] at h
      cases z with
      | lower k => simp only [hurkensDist]; split_ifs <;> omega
      | upper k =>
        simp only [hurkensDist]
        by_cases hjk : j = k
        · subst hjk; simp only [ite_true]; split_ifs <;> omega
        · rw [ite_eq_right hjk]
          have hne : j.1 ≠ k.1 := fun h1 ↦ hjk (Fin.ext h1)
          split_ifs <;> omega
  | upper i =>
    cases y with
    | lower j =>
      simp only [hurkensGraph, hurkensAdj] at h
      cases z with
      | lower k => simp only [hurkensDist]; split_ifs <;> omega
      | upper k =>
        simp only [hurkensDist]
        by_cases hik : i = k
        · subst hik; simp only [ite_true]; omega
        · rw [ite_eq_right hik]
          have hne : i.1 ≠ k.1 := fun h1 ↦ hik (Fin.ext h1)
          split_ifs <;> omega
    | upper j => exact False.elim h

private theorem hurkensDist_le_walkLength (p : ℕ) {x y : HurkensVert p}
    (W : (hurkensGraph p).Walk x y) :
    (hurkensDist p x y : ℝ) ≤ walkLength (fun _ ↦ (1 : ℝ)) W := by
  induction W with
  | nil => simp [hurkensDist_self]
  | @cons a b c hab q ih =>
    rw [walkLength_cons]
    have hstep : (hurkensDist p a c : ℝ) ≤ (hurkensDist p b c : ℝ) + 1 := by
      exact_mod_cast hurkensDist_le_add_one_of_adj p hab c
    linarith

private def lowerWalkUp (p : ℕ) :
    ∀ (d i : ℕ) (hi : i + d < 2 ^ p),
      (hurkensGraph p).Walk (.lower ⟨i, by omega⟩) (.lower ⟨i + d, hi⟩)
  | 0, _, _ => Walk.nil
  | d + 1, i, hi =>
    Walk.cons (hurkensAdj_lower_succ p i (by omega) (by omega))
      ((lowerWalkUp p d (i + 1) (by omega)).copy rfl
        (congrArg HurkensVert.lower (Fin.ext (by dsimp; omega))))

private theorem walkLength_lowerWalkUp (p : ℕ) :
    ∀ (d i : ℕ) (hi : i + d < 2 ^ p),
      walkLength (fun _ ↦ (1 : ℝ)) (lowerWalkUp p d i hi) = (d : ℝ)
  | 0, _, _ => by simp [lowerWalkUp]
  | d + 1, i, hi => by
    rw [lowerWalkUp, walkLength_cons, walkLength_copy, walkLength_lowerWalkUp]
    push_cast
    ring

private def lowerWalk (p : ℕ) (i j : Fin (2 ^ p)) :
    (hurkensGraph p).Walk (.lower i) (.lower j) :=
  if h : i.1 ≤ j.1 then
    (lowerWalkUp p (j.1 - i.1) i.1 (by omega)).copy rfl
      (congrArg HurkensVert.lower (Fin.ext (by dsimp; omega)))
  else
    ((lowerWalkUp p (i.1 - j.1) j.1 (by omega)).copy rfl
      (congrArg HurkensVert.lower (Fin.ext (by dsimp; omega)))).reverse

private theorem walkLength_lowerWalk (p : ℕ) (i j : Fin (2 ^ p)) :
    walkLength (fun _ ↦ (1 : ℝ)) (lowerWalk p i j) =
      (((i.1 - j.1) + (j.1 - i.1) : ℕ) : ℝ) := by
  unfold lowerWalk
  split_ifs with h
  · rw [walkLength_copy, walkLength_lowerWalkUp]
    have hd : (i.1 - j.1) + (j.1 - i.1) = j.1 - i.1 := by omega
    rw [hd]
  · rw [walkLength_reverse, walkLength_copy, walkLength_lowerWalkUp]
    have hd : (i.1 - j.1) + (j.1 - i.1) = i.1 - j.1 := by omega
    rw [hd]

/-- Explicit shortest walk between any two vertices of `G_p`. -/
def hurkensShortestWalk (p : ℕ) :
    (x y : HurkensVert p) → (hurkensGraph p).Walk x y
  | .lower i, .lower j => lowerWalk p i j
  | .upper i, .lower j =>
    if j.1 ≤ i.1 then
      Walk.cons (hurkensAdj_upper_lower_left p i) (lowerWalk p ⟨i.1, by omega⟩ j)
    else
      Walk.cons (hurkensAdj_upper_lower_right p i) (lowerWalk p ⟨i.1 + 1, by omega⟩ j)
  | .lower i, .upper j =>
    (if i.1 ≤ j.1 then
      Walk.cons (hurkensAdj_upper_lower_left p j) (lowerWalk p ⟨j.1, by omega⟩ i)
    else
      Walk.cons (hurkensAdj_upper_lower_right p j) (lowerWalk p ⟨j.1 + 1, by omega⟩ i)).reverse
  | .upper i, .upper j =>
    if h : i = j then
      h ▸ Walk.nil
    else if i.1 < j.1 then
      Walk.cons (hurkensAdj_upper_lower_right p i)
        ((lowerWalk p ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩).append
          (hurkensAdj_lower_upper_left p j).toWalk)
    else
      Walk.cons (hurkensAdj_upper_lower_left p i)
        ((lowerWalk p ⟨i.1, by omega⟩ ⟨j.1 + 1, by omega⟩).append
          (hurkensAdj_lower_upper_right p j).toWalk)

theorem walkLength_hurkensShortestWalk (p : ℕ) (x y : HurkensVert p) :
    walkLength (fun _ ↦ (1 : ℝ)) (hurkensShortestWalk p x y) = (hurkensDist p x y : ℝ) := by
  cases x with
  | lower i =>
    cases y with
    | lower j => exact walkLength_lowerWalk p i j
    | upper j =>
      simp only [hurkensShortestWalk, hurkensDist]
      split_ifs with h
      · rw [walkLength_reverse, walkLength_cons, walkLength_lowerWalk]
        have hnat : 1 + ((j.1 - i.1) + (i.1 - j.1)) = j.1 - i.1 + 1 := by omega
        exact_mod_cast hnat
      · rw [walkLength_reverse, walkLength_cons, walkLength_lowerWalk]
        have hnat : 1 + ((j.1 + 1 - i.1) + (i.1 - (j.1 + 1))) = i.1 - j.1 := by omega
        exact_mod_cast hnat
  | upper i =>
    cases y with
    | lower j =>
      simp only [hurkensShortestWalk, hurkensDist]
      split_ifs with h
      · rw [walkLength_cons, walkLength_lowerWalk]
        have hnat : 1 + ((i.1 - j.1) + (j.1 - i.1)) = i.1 - j.1 + 1 := by omega
        exact_mod_cast hnat
      · rw [walkLength_cons, walkLength_lowerWalk]
        have hnat : 1 + ((i.1 + 1 - j.1) + (j.1 - (i.1 + 1))) = j.1 - i.1 := by omega
        exact_mod_cast hnat
    | upper j =>
      simp only [hurkensShortestWalk, hurkensDist]
      split_ifs with h1 h2
      · subst h1; simp
      · rw [walkLength_cons, walkLength_append, walkLength_lowerWalk]
        have htw : walkLength (fun _ ↦ (1 : ℝ))
            (hurkensAdj_lower_upper_left p j).toWalk = 1 := by
          simp [SimpleGraph.Adj.toWalk]
        rw [htw]
        have hnat : 1 + (((i.1 + 1 - j.1) + (j.1 - (i.1 + 1))) + 1) =
            (i.1 - j.1) + (j.1 - i.1) + 1 := by omega
        exact_mod_cast hnat
      · rw [walkLength_cons, walkLength_append, walkLength_lowerWalk]
        have htw : walkLength (fun _ ↦ (1 : ℝ))
            (hurkensAdj_lower_upper_right p j).toWalk = 1 := by
          simp [SimpleGraph.Adj.toWalk]
        rw [htw]
        have hne : i.1 ≠ j.1 := fun heq ↦ h1 (Fin.ext heq)
        have hnat : 1 + (((i.1 - (j.1 + 1)) + (j.1 + 1 - i.1)) + 1) =
            (i.1 - j.1) + (j.1 - i.1) + 1 := by omega
        exact_mod_cast hnat

theorem hurkensGraph_connected (p : ℕ) : (hurkensGraph p).Connected :=
  ⟨fun x y ↦ ⟨hurkensShortestWalk p x y⟩⟩

/-- Exact shortest-path distance in `hurkensGraph p` with unit edge weights. -/
theorem vertexDist_hurkensGraph (p : ℕ) (x y : HurkensVert p) :
    vertexDist (hurkensGraph p) (fun _ ↦ (1 : ℝ)) x y = (hurkensDist p x y : ℝ) := by
  have hw : ∀ ⦃a b : HurkensVert p⦄,
      (hurkensGraph p).Adj a b → (0 : ℝ) ≤ (fun _ ↦ (1 : ℝ)) s(a, b) :=
    fun _ _ _ ↦ zero_le_one
  apply le_antisymm
  · rw [← walkLength_hurkensShortestWalk p x y]
    exact vertexDist_le hw (hurkensShortestWalk p x y)
  · obtain ⟨W, -, hW⟩ := exists_isPath_walkLength_eq_vertexDist (w := fun _ ↦ (1 : ℝ)) hw
      (hurkensGraph_connected p x y)
    rw [← hW]
    exact hurkensDist_le_walkLength p W

/-- Hurkens' graph `G_p` packaged as an `ExplorationInstance` with unit edge weights and starting
vertex `l_p`. -/
@[expose] def hurkensInstance (p : ℕ) : ExplorationInstance (HurkensVert p) where
  graph := hurkensGraph p
  weight _ := 1
  weight_nonneg _ _ _ := zero_le_one
  connected := hurkensGraph_connected p
  start := hurkensLeft p

/-! ### Recursive embeddings `G_q^{(l)}, G_q^{(r)} ↪ G_{q+1}` and distance identities -/

/-- Embed the left copy `G_q^{(l)}` into `G_{q+1}`. -/
@[expose] def embedLeft (q : ℕ) : HurkensVert q → HurkensVert (q + 1)
  | .lower i => .lower ⟨i.1, by have := i.2; rw [pow_succ]; omega⟩
  | .upper i => .upper ⟨i.1, by have := i.2; rw [pow_succ]; omega⟩

/-- Embed the right copy `G_q^{(r)}` into `G_{q+1}`. -/
@[expose] def embedRight (q : ℕ) : HurkensVert q → HurkensVert (q + 1)
  | .lower i => .lower ⟨2 ^ q + i.1, by have := i.2; rw [pow_succ]; omega⟩
  | .upper i => .upper ⟨2 ^ q + i.1, by
      have := i.2; have hpos : 1 ≤ 2 ^ q := Nat.one_le_two_pow; rw [pow_succ]; omega⟩

theorem embedLeft_injective (q : ℕ) : Function.Injective (embedLeft q) := by
  intro x y h
  cases x <;> cases y <;> simp only [embedLeft, HurkensVert.lower.injEq,
    HurkensVert.upper.injEq, Fin.ext_iff, reduceCtorEq] at h ⊢
  · exact h
  · exact h

theorem embedRight_injective (q : ℕ) : Function.Injective (embedRight q) := by
  intro x y h
  cases x <;> cases y <;> simp only [embedRight, HurkensVert.lower.injEq,
    HurkensVert.upper.injEq, Fin.ext_iff, reduceCtorEq] at h ⊢
  · omega
  · omega

theorem embedLeft_ne_embedRight (q : ℕ) (x y : HurkensVert q) :
    embedLeft q x ≠ embedRight q y := by
  intro h
  cases x <;> cases y <;> simp only [embedLeft, embedRight, HurkensVert.lower.injEq,
    HurkensVert.upper.injEq, Fin.ext_iff, reduceCtorEq] at h <;> omega

theorem embedLeft_ne_mid (q : ℕ) (x : HurkensVert q) :
    embedLeft q x ≠ hurkensMid (q + 1) (Nat.succ_pos q) := by
  intro h
  cases x with
  | lower _ => exact nomatch h
  | upper i =>
    simp only [embedLeft, hurkensMid, HurkensVert.upper.injEq, Fin.ext_iff, Nat.add_sub_cancel] at h
    omega

theorem embedRight_ne_mid (q : ℕ) (x : HurkensVert q) :
    embedRight q x ≠ hurkensMid (q + 1) (Nat.succ_pos q) := by
  intro h
  cases x with
  | lower _ => exact nomatch h
  | upper i =>
    simp only [embedRight, hurkensMid, HurkensVert.upper.injEq, Fin.ext_iff,
      Nat.add_sub_cancel] at h
    omega

theorem hurkensVert_succ_cases (q : ℕ) (v : HurkensVert (q + 1)) :
    (∃ x, v = embedLeft q x) ∨ (∃ x, v = embedRight q x) ∨
      v = hurkensMid (q + 1) (Nat.succ_pos q) := by
  have hpow : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ]; ring
  cases v with
  | lower i =>
    by_cases h : i.1 < 2 ^ q
    · exact Or.inl ⟨.lower ⟨i.1, h⟩, rfl⟩
    · refine Or.inr (Or.inl ⟨.lower ⟨i.1 - 2 ^ q, by have := i.2; omega⟩, ?_⟩)
      simp only [embedRight, HurkensVert.lower.injEq, Fin.ext_iff]
      omega
  | upper i =>
    by_cases h1 : i.1 < 2 ^ q - 1
    · exact Or.inl ⟨.upper ⟨i.1, h1⟩, rfl⟩
    · by_cases h2 : i.1 = 2 ^ q - 1
      · right; right
        simp only [hurkensMid, HurkensVert.upper.injEq, Fin.ext_iff, Nat.add_sub_cancel]
        exact h2
      · have hpos : 1 ≤ 2 ^ q := Nat.one_le_two_pow
        refine Or.inr (Or.inl ⟨.upper ⟨i.1 - 2 ^ q, by have := i.2; omega⟩, ?_⟩)
        simp only [embedRight, HurkensVert.upper.injEq, Fin.ext_iff]
        omega

theorem hurkensDist_embedLeft (q : ℕ) (x y : HurkensVert q) :
    hurkensDist (q + 1) (embedLeft q x) (embedLeft q y) = hurkensDist q x y := by
  cases x <;> cases y <;> simp [embedLeft, hurkensDist, Fin.ext_iff]

theorem hurkensDist_embedRight (q : ℕ) (x y : HurkensVert q) :
    hurkensDist (q + 1) (embedRight q x) (embedRight q y) = hurkensDist q x y := by
  cases x with
  | lower i =>
    cases y with
    | lower j => simp only [embedRight, hurkensDist]; omega
    | upper j => simp only [embedRight, hurkensDist]; split_ifs <;> omega
  | upper i =>
    cases y with
    | lower j => simp only [embedRight, hurkensDist]; split_ifs <;> omega
    | upper j =>
      simp only [embedRight, hurkensDist, Fin.ext_iff]
      by_cases h : i.1 = j.1
      · simp [h]
      · rw [ite_eq_right (by omega), ite_eq_right h]; omega

theorem hurkensDist_embedLeft_mid (q : ℕ) (x : HurkensVert q) :
    hurkensDist (q + 1) (embedLeft q x) (hurkensMid (q + 1) (Nat.succ_pos q)) =
      hurkensDist q x (hurkensRight q) + 1 := by
  have hpos : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  cases x with
  | lower i =>
    simp only [embedLeft, hurkensMid, hurkensRight, hurkensDist, Nat.add_sub_cancel]
    split_ifs <;> omega
  | upper i =>
    simp only [embedLeft, hurkensMid, hurkensRight, hurkensDist, Nat.add_sub_cancel,
      Fin.ext_iff]
    rw [ite_eq_right (by omega)]
    split_ifs <;> omega

theorem hurkensDist_embedRight_mid (q : ℕ) (x : HurkensVert q) :
    hurkensDist (q + 1) (embedRight q x) (hurkensMid (q + 1) (Nat.succ_pos q)) =
      hurkensDist q x (hurkensLeft q) + 1 := by
  have hpos : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  cases x with
  | lower i =>
    simp only [embedRight, hurkensMid, hurkensLeft, hurkensDist, Nat.add_sub_cancel]
    split_ifs <;> omega
  | upper i =>
    simp only [embedRight, hurkensMid, hurkensLeft, hurkensDist, Nat.add_sub_cancel,
      Fin.ext_iff]
    rw [ite_eq_right (by omega)]
    split_ifs <;> omega

theorem hurkensDist_embedLeft_embedRight (q : ℕ) (x y : HurkensVert q) :
    hurkensDist (q + 1) (embedLeft q x) (embedRight q y) =
      hurkensDist q x (hurkensRight q) + 1 + hurkensDist q (hurkensLeft q) y := by
  have hpos : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  cases x with
  | lower i =>
    cases y with
    | lower j =>
      simp only [embedLeft, embedRight, hurkensRight, hurkensLeft, hurkensDist]; omega
    | upper j =>
      simp only [embedLeft, embedRight, hurkensRight, hurkensLeft, hurkensDist]
      split_ifs <;> omega
  | upper i =>
    cases y with
    | lower j =>
      simp only [embedLeft, embedRight, hurkensRight, hurkensLeft, hurkensDist]
      split_ifs <;> omega
    | upper j =>
      simp only [embedLeft, embedRight, hurkensRight, hurkensLeft, hurkensDist, Fin.ext_iff]
      rw [ite_eq_right (by omega)]
      split_ifs <;> omega

theorem hurkensDist_mid_left (p : ℕ) (hp : 1 ≤ p) :
    hurkensDist p (hurkensMid p hp) (hurkensLeft p) = 2 ^ (p - 1) := by
  have hpos : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  simp only [hurkensMid, hurkensLeft, hurkensDist]
  split_ifs <;> omega

theorem hurkensDist_mid_right (p : ℕ) (hp : 1 ≤ p) :
    hurkensDist p (hurkensMid p hp) (hurkensRight p) = 2 ^ (p - 1) := by
  have hpos : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  have hpow : 2 ^ p = 2 * 2 ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
    ring
  simp only [hurkensMid, hurkensRight, hurkensDist]
  split_ifs <;> omega

theorem embedLeft_left (q : ℕ) : embedLeft q (hurkensLeft q) = hurkensLeft (q + 1) := rfl

theorem embedRight_right (q : ℕ) : embedRight q (hurkensRight q) = hurkensRight (q + 1) := by
  have hpos : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  simp only [embedRight, hurkensRight, HurkensVert.lower.injEq, Fin.ext_iff, pow_succ]
  omega

/-! ### Recursive Nearest Neighbor sequence `hurkensNNSeq` and Lemma 1 -/

/-- Recursive Nearest Neighbor visiting order on `G_p` starting at `l_p` and ending at `m_p`. -/
def hurkensNNSeq : (p : ℕ) → 1 ≤ p → List (HurkensVert p)
  | 0, h => absurd h (by omega)
  | 1, _ => [hurkensLeft 1, hurkensRight 1, hurkensMid 1 le_rfl]
  | q + 2, _ =>
    (hurkensNNSeq (q + 1) (Nat.succ_pos q)).map (embedLeft (q + 1)) ++
    ((hurkensNNSeq (q + 1) (Nat.succ_pos q)).map (embedRight (q + 1)) ++
      [hurkensMid (q + 2) (by omega)])

/-- Sum of combinatorial shortest-path distances along consecutive pairs of a vertex list in `G_p`.
-/
@[expose] def hurkensPathDist (p : ℕ) : List (HurkensVert p) → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => hurkensDist p x y + hurkensPathDist p (y :: rest)

private theorem hurkensPathDist_append (p : ℕ) :
    ∀ (l₁ l₂ : List (HurkensVert p)) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []),
      hurkensPathDist p (l₁ ++ l₂) =
        hurkensPathDist p l₁ + hurkensDist p (l₁.getLast h1) (l₂.head h2) +
        hurkensPathDist p l₂
  | [], _, h1, _ => absurd rfl h1
  | [x], l₂, _, h2 => by
    cases l₂ with
    | nil => exact absurd rfl h2
    | cons y rest => simp [hurkensPathDist]
  | x :: y :: rest, l₂, _, h2 => by
    have ih := hurkensPathDist_append p (y :: rest) l₂ (List.cons_ne_nil y rest) h2
    rw [List.cons_append, List.cons_append, hurkensPathDist, ← List.cons_append, ih]
    simp only [hurkensPathDist, List.getLast_cons (List.cons_ne_nil y rest)]
    omega

private theorem hurkensPathDist_map (q : ℕ) (f : HurkensVert q → HurkensVert (q + 1))
    (hiso : ∀ x y, hurkensDist (q + 1) (f x) (f y) = hurkensDist q x y) :
    ∀ l : List (HurkensVert q), hurkensPathDist (q + 1) (l.map f) = hurkensPathDist q l
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    rw [List.map_cons, List.map_cons, hurkensPathDist, ← List.map_cons,
      hurkensPathDist_map q f hiso (y :: rest), hurkensPathDist, hiso x y]

private theorem tourCost_hurkensInstance_eq (p : ℕ) (l : List (HurkensVert p)) (hne : l ≠ []) :
    tourCost (hurkensInstance p).shortestPathMetric l =
      (hurkensPathDist p l : ℝ) + (hurkensDist p (l.getLast hne) (l.head hne) : ℝ) := by
  have hwc : ∀ (cur : HurkensVert p) (rest : List (HurkensVert p)) (e : HurkensVert p),
      Cslib.Algorithms.Lean.TSP.walkCost (hurkensInstance p).shortestPathMetric.cost cur rest e =
        (hurkensPathDist p (cur :: rest) : ℝ) +
          (hurkensDist p ((cur :: rest).getLast (List.cons_ne_nil cur rest)) e : ℝ) := by
    intro cur rest e
    induction rest generalizing cur with
    | nil =>
      simp only [Cslib.Algorithms.Lean.TSP.walkCost, hurkensPathDist, Nat.cast_zero, zero_add,
        List.getLast_singleton]
      exact vertexDist_hurkensGraph p cur e
    | cons y ys ih =>
      simp only [Cslib.Algorithms.Lean.TSP.walkCost, hurkensPathDist,
        List.getLast_cons (List.cons_ne_nil y ys)]
      rw [ih y]
      have hd : (hurkensInstance p).shortestPathMetric.cost cur y =
          (hurkensDist p cur y : ℝ) := vertexDist_hurkensGraph p cur y
      rw [hd]
      push_cast
      ring
  cases l with
  | nil => exact absurd rfl hne
  | cons a rest =>
    rw [tourCost_cons]
    exact hwc a rest a

/-- Combined inductive invariant for `hurkensNNSeq p hp` (proving Lemma 1 cleanly for all `p ≥ 1`):
1. `Nodup` and covers every vertex of `G_p`;
2. starts at `l_p` (`head? = some (hurkensLeft p)`) and ends at `m_p`;
3. satisfies the Nearest Neighbor property at every step;
4. satisfies the two-sided boundary bound `d(v_i, v_{i+1}) ≤ d(v_i, l_p) + 1` and
   `d(v_i, v_{i+1}) ≤ d(v_i, r_p) + 1`;
5. has forward path distance `(p + 3) * 2^(p - 1) - 2`. -/
private theorem hurkensNNSeq_spec :
    ∀ (p : ℕ) (hp : 1 ≤ p),
      let L := hurkensNNSeq p hp
      L.Nodup ∧
      (∀ v : HurkensVert p, v ∈ L) ∧
      (∃ hne : L ≠ [], L.head hne = hurkensLeft p ∧ L.getLast hne = hurkensMid p hp) ∧
      (∀ (i j : ℕ) (hi : i + 1 < L.length) (hj : j < L.length), i < j →
        hurkensDist p L[i] L[i + 1] ≤ hurkensDist p L[i] L[j]) ∧
      (∀ (i : ℕ) (hi : i + 1 < L.length),
        hurkensDist p L[i] L[i + 1] ≤ hurkensDist p L[i] (hurkensLeft p) + 1 ∧
        hurkensDist p L[i] L[i + 1] ≤ hurkensDist p L[i] (hurkensRight p) + 1) ∧
      hurkensPathDist p L = (p + 3) * 2 ^ (p - 1) - 2
  | 0, hp => absurd hp (by omega)
  | 1, _ => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hurkensNNSeq, hurkensLeft, hurkensRight, hurkensMid]
    · intro v
      cases v with
      | lower i =>
        have hi : i.1 = 0 ∨ i.1 = 1 := by have := i.2; omega
        simp only [hurkensNNSeq, hurkensLeft, hurkensRight, hurkensMid, List.mem_cons,
          List.not_mem_nil, or_false, HurkensVert.lower.injEq, Fin.ext_iff, reduceCtorEq]
        omega
      | upper i =>
        have hi : i.1 = 0 := by have := i.2; omega
        simp only [hurkensNNSeq, hurkensLeft, hurkensRight, hurkensMid, List.mem_cons,
          List.not_mem_nil, or_false, HurkensVert.upper.injEq, Fin.ext_iff, reduceCtorEq]
        omega
    · exact ⟨List.cons_ne_nil _ _, rfl, rfl⟩
    · intro i j hi hj hlt
      have hi' : i = 0 ∨ i = 1 := by simp [hurkensNNSeq] at hi; omega
      rcases hi' with rfl | rfl
      · have hj' : j = 1 ∨ j = 2 := by simp [hurkensNNSeq] at hj; omega
        rcases hj' with rfl | rfl <;>
          simp [hurkensNNSeq, hurkensLeft, hurkensRight, hurkensMid, hurkensDist]
      · have hj' : j = 2 := by simp [hurkensNNSeq] at hj; omega
        subst hj'; exact le_rfl
    · intro i hi
      have hi' : i = 0 ∨ i = 1 := by simp [hurkensNNSeq] at hi; omega
      rcases hi' with rfl | rfl <;>
        simp [hurkensNNSeq, hurkensLeft, hurkensRight, hurkensMid, hurkensDist]
    · simp [hurkensNNSeq, hurkensLeft, hurkensRight, hurkensMid, hurkensPathDist, hurkensDist]
  | q + 2, _ => by
    set p := q + 1
    have hp : 1 ≤ p := Nat.succ_pos q
    let L := hurkensNNSeq p hp
    obtain ⟨hnd, hcov, ⟨hne, hhead, hlast⟩, hnn, hbnd, hdist⟩ :
        L.Nodup ∧
        (∀ v : HurkensVert p, v ∈ L) ∧
        (∃ hne : L ≠ [], L.head hne = hurkensLeft p ∧ L.getLast hne = hurkensMid p hp) ∧
        (∀ (i j : ℕ) (hi : i + 1 < L.length) (hj : j < L.length), i < j →
          hurkensDist p L[i] L[i + 1] ≤ hurkensDist p L[i] L[j]) ∧
        (∀ (i : ℕ) (hi : i + 1 < L.length),
          hurkensDist p L[i] L[i + 1] ≤ hurkensDist p L[i] (hurkensLeft p) + 1 ∧
          hurkensDist p L[i] L[i + 1] ≤ hurkensDist p L[i] (hurkensRight p) + 1) ∧
        hurkensPathDist p L = (p + 3) * 2 ^ (p - 1) - 2 := hurkensNNSeq_spec p hp
    set Ll := L.map (embedLeft p)
    set Lr := L.map (embedRight p)
    set m := hurkensMid (p + 1) (by omega)
    set M := Ll ++ (Lr ++ [m])
    have hL_len : L.length = 2 ^ (p + 1) - 1 := by
      have h1 : L.toFinset = Finset.univ := by ext v; simp [hcov v]
      rw [← List.toFinset_card_of_nodup hnd, h1, Finset.card_univ, card_hurkensVert]
    have hLl_ne : Ll ≠ [] := by simp [Ll, hne]
    have hLr_ne : Lr ≠ [] := by simp [Lr, hne]
    have hLrm_ne : Lr ++ [m] ≠ [] := by simp
    have hLl_len : Ll.length = L.length := List.length_map _
    have hLr_len : Lr.length = L.length := List.length_map _
    have hLpos : 0 < L.length := List.length_pos_iff.mpr hne
    have hnd_all : M.Nodup := by
      dsimp only [M]
      rw [List.nodup_append, List.nodup_append]
      refine ⟨hnd.map (embedLeft_injective p), ⟨hnd.map (embedRight_injective p),
        List.nodup_singleton m, ?_⟩, ?_⟩
      · intro x hx y hy
        rw [List.mem_singleton] at hy; subst hy
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
        exact embedRight_ne_mid p b
      · intro x hx y hy
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
        rcases List.mem_append.mp hy with hyr | hym
        · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hyr
          exact embedLeft_ne_embedRight p a b
        · rw [List.mem_singleton] at hym; subst hym
          exact embedLeft_ne_mid p a
    have hcov_all : ∀ v : HurkensVert (p + 1), v ∈ M := by
      intro v
      rcases hurkensVert_succ_cases p v with ⟨x, rfl⟩ | ⟨x, rfl⟩ | rfl
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨x, hcov x, rfl⟩)
      · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, hcov x, rfl⟩))
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self m))
    have hne_all : M ≠ [] := by simp [M]
    have hhead_all : M.head hne_all = hurkensLeft (p + 1) := by
      dsimp only [M]
      rw [List.head_append_of_ne_nil hLl_ne]
      simp only [Ll, List.head_map, hhead, embedLeft_left]
    have hlast_all : M.getLast hne_all = m := by
      simp [M]
    have hM_len : M.length = L.length + L.length + 1 := by
      simp only [M, List.length_append, List.length_singleton, hLl_len, hLr_len]; omega
    have hM_left : ∀ (i : ℕ) (hi : i < L.length),
        M[i]'(by omega) = embedLeft p (L[i]'hi) := by
      intro i hi
      have h1 : i < Ll.length := by rw [hLl_len]; exact hi
      dsimp only [M]
      rw [List.getElem_append_left h1]
      simp only [Ll, List.getElem_map]
    have hM_right : ∀ (i : ℕ) (h1 : L.length ≤ i) (h2 : i < L.length + L.length),
        M[i]'(by omega) = embedRight p (L[i - L.length]'(by omega)) := by
      intro i h1 h2
      dsimp only [M]
      rw [List.getElem_append_right (by omega),
        List.getElem_append_left (by rw [hLr_len, hLl_len]; omega)]
      simp only [Lr, List.getElem_map, hLl_len]
    have hM_mid : M[L.length + L.length]'(by omega) = m := by
      dsimp only [M]
      rw [List.getElem_append_right (by omega),
        List.getElem_append_right (by rw [hLl_len, hLr_len]; omega)]
      simp [hLl_len, hLr_len]
    have hL_first : L[0]'hLpos = hurkensLeft p := by
      rw [← List.head_eq_getElem_zero hne]; exact hhead
    have hL_last : L[L.length - 1]'(by omega) = hurkensMid p hp := by
      rw [← List.getLast_eq_getElem hne]; exact hlast
    have hbnd_all : ∀ (i : ℕ) (hi : i + 1 < M.length),
        hurkensDist (p + 1) M[i] M[i + 1] ≤ hurkensDist (p + 1) M[i] (hurkensLeft (p + 1)) + 1 ∧
        hurkensDist (p + 1) M[i] M[i + 1] ≤
          hurkensDist (p + 1) M[i] (hurkensRight (p + 1)) + 1 := by
      intro i hi
      by_cases h1 : i + 1 < L.length
      · rw [hM_left i (by omega), hM_left (i + 1) h1, hurkensDist_embedLeft,
          ← embedLeft_left p, hurkensDist_embedLeft, ← embedRight_right p,
          hurkensDist_embedLeft_embedRight]
        obtain ⟨hl, hr⟩ := hbnd i h1
        exact ⟨hl, by omega⟩
      · by_cases h2 : i + 1 = L.length
        · have hL_i : L[i]'(by omega) = hurkensMid p hp := by
            have : L[i]'(by omega) = L[L.length - 1]'(by omega) := by congr 1; omega
            rw [this, hL_last]
          have hL_0 : L[i + 1 - L.length]'(by omega) = hurkensLeft p := by
            have : L[i + 1 - L.length]'(by omega) = L[0]'hLpos := by congr 1; omega
            rw [this, hL_first]
          rw [hM_left i (by omega), hM_right (i + 1) (by omega) (by omega), hL_i, hL_0,
            hurkensDist_embedLeft_embedRight, ← embedLeft_left p, hurkensDist_embedLeft,
            ← embedRight_right p, hurkensDist_embedLeft_embedRight, hurkensDist_self,
            hurkensDist_mid_left p hp, hurkensDist_mid_right p hp]
          omega
        · by_cases h3 : i + 1 < L.length + L.length
          · have hidx : L[i + 1 - L.length]'(by omega) = L[(i - L.length) + 1]'(by omega) := by
              congr 1; omega
            rw [hM_right i (by omega) (by omega), hM_right (i + 1) (by omega) h3, hidx,
              hurkensDist_embedRight, ← embedLeft_left p,
              hurkensDist_comm (p + 1) _ (embedLeft p _), hurkensDist_embedLeft_embedRight,
              ← embedRight_right p, hurkensDist_embedRight,
              hurkensDist_comm p (hurkensLeft p) (L[i - L.length]'(by omega))]
            obtain ⟨hl, hr⟩ := hbnd (i - L.length) (by omega)
            exact ⟨by omega, hr⟩
          · have hM_i1 : M[i + 1]'hi = m := by
              have : M[i + 1]'hi = M[L.length + L.length]'(by omega) := by congr 1; omega
              rw [this, hM_mid]
            have hL_sub : L[i - L.length]'(by omega) = hurkensMid p hp := by
              have : L[i - L.length]'(by omega) = L[L.length - 1]'(by omega) := by congr 1; omega
              rw [this, hL_last]
            rw [hM_right i (by omega) (by omega), hM_i1, hL_sub,
              hurkensDist_embedRight_mid, ← embedLeft_left p,
              hurkensDist_comm (p + 1) _ (embedLeft p _), hurkensDist_embedLeft_embedRight,
              ← embedRight_right p, hurkensDist_embedRight,
              hurkensDist_comm p (hurkensLeft p) (hurkensMid p hp),
              hurkensDist_mid_left p hp, hurkensDist_mid_right p hp]
            omega
    have hnn_all : ∀ (i j : ℕ) (hi : i + 1 < M.length) (hj : j < M.length), i < j →
        hurkensDist (p + 1) M[i] M[i + 1] ≤ hurkensDist (p + 1) M[i] M[j] := by
      intro i j hi hj hlt
      by_cases h1 : i + 1 < L.length
      · rw [hM_left i (by omega), hM_left (i + 1) h1, hurkensDist_embedLeft]
        by_cases hj1 : j < L.length
        · rw [hM_left j hj1, hurkensDist_embedLeft]
          exact hnn i j h1 hj1 hlt
        · by_cases hj2 : j < L.length + L.length
          · rw [hM_right j (by omega) hj2, hurkensDist_embedLeft_embedRight]
            have hr := (hbnd i h1).2
            omega
          · have hM_j : M[j]'hj = m := by
              have : M[j]'hj = M[L.length + L.length]'(by omega) := by congr 1; omega
              rw [this, hM_mid]
            rw [hM_j, hurkensDist_embedLeft_mid]
            exact (hbnd i h1).2
      · by_cases h2 : i + 1 = L.length
        · have hL_i : L[i]'(by omega) = hurkensMid p hp := by
            have : L[i]'(by omega) = L[L.length - 1]'(by omega) := by congr 1; omega
            rw [this, hL_last]
          have hL_0 : L[i + 1 - L.length]'(by omega) = hurkensLeft p := by
            have : L[i + 1 - L.length]'(by omega) = L[0]'hLpos := by congr 1; omega
            rw [this, hL_first]
          rw [hM_left i (by omega), hM_right (i + 1) (by omega) (by omega), hL_i, hL_0,
            hurkensDist_embedLeft_embedRight, hurkensDist_self]
          by_cases hj2 : j < L.length + L.length
          · rw [hM_right j (by omega) hj2, hurkensDist_embedLeft_embedRight]
            omega
          · have hM_j : M[j]'hj = m := by
              have : M[j]'hj = M[L.length + L.length]'(by omega) := by congr 1; omega
              rw [this, hM_mid]
            rw [hM_j, hurkensDist_embedLeft_mid]
        · by_cases h3 : i + 1 < L.length + L.length
          · have hidx : L[i + 1 - L.length]'(by omega) = L[(i - L.length) + 1]'(by omega) := by
              congr 1; omega
            rw [hM_right i (by omega) (by omega), hM_right (i + 1) (by omega) h3, hidx,
              hurkensDist_embedRight]
            by_cases hj2 : j < L.length + L.length
            · rw [hM_right j (by omega) hj2, hurkensDist_embedRight]
              exact hnn (i - L.length) (j - L.length) (by omega) (by omega) (by omega)
            · have hM_j : M[j]'hj = m := by
                have : M[j]'hj = M[L.length + L.length]'(by omega) := by congr 1; omega
                rw [this, hM_mid]
              rw [hM_j, hurkensDist_embedRight_mid]
              exact (hbnd (i - L.length) (by omega)).1
          · have hj_eq : j = i + 1 := by omega
            subst hj_eq
            exact le_rfl
    have hdist_all : hurkensPathDist (p + 1) M = (p + 1 + 3) * 2 ^ (p + 1 - 1) - 2 := by
      have h1 := hurkensPathDist_append (p + 1) Ll (Lr ++ [m]) hLl_ne hLrm_ne
      have h2 := hurkensPathDist_append (p + 1) Lr [m] hLr_ne (List.cons_ne_nil m [])
      have hLl_d : hurkensPathDist (p + 1) Ll = hurkensPathDist p L :=
        hurkensPathDist_map p (embedLeft p) (hurkensDist_embedLeft p) L
      have hLr_d : hurkensPathDist (p + 1) Lr = hurkensPathDist p L :=
        hurkensPathDist_map p (embedRight p) (hurkensDist_embedRight p) L
      have hlast_Ll : Ll.getLast hLl_ne = embedLeft p (hurkensMid p hp) := by
        simp only [Ll, List.getLast_map, hlast]
      have hhead_Lrm : (Lr ++ [m]).head hLrm_ne = embedRight p (hurkensLeft p) := by
        rw [List.head_append_of_ne_nil hLr_ne]
        simp only [Lr, List.head_map, hhead]
      have hlast_Lr : Lr.getLast hLr_ne = embedRight p (hurkensMid p hp) := by
        simp only [Lr, List.getLast_map, hlast]
      have hd1 : hurkensDist (p + 1) (embedLeft p (hurkensMid p hp))
          (embedRight p (hurkensLeft p)) = 2 ^ (p - 1) + 1 := by
        rw [hurkensDist_embedLeft_embedRight, hurkensDist_mid_right p hp, hurkensDist_self]
      have hd2 : hurkensDist (p + 1) (embedRight p (hurkensMid p hp)) m = 2 ^ (p - 1) + 1 := by
        rw [hurkensDist_embedRight_mid, hurkensDist_mid_left p hp]
      have hm0 : hurkensPathDist (p + 1) [m] = 0 := rfl
      have hpow : 2 ^ p = 2 * 2 ^ (p - 1) := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
        ring
      have hpos : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
      have hge : 2 ≤ (p + 3) * 2 ^ (p - 1) := by nlinarith
      have hmul : (p + 1 + 3) * 2 ^ p =
          2 * ((p + 3) * 2 ^ (p - 1)) + 2 ^ (p - 1) + 2 ^ (p - 1) := by
        rw [hpow]; ring
      rw [show M = Ll ++ (Lr ++ [m]) from rfl, h1, h2, hLl_d, hLr_d, hdist, hlast_Ll, hhead_Lrm,
        hlast_Lr, List.head_singleton, hd1, hd2, hm0]
      simp only [Nat.add_sub_cancel]
      omega
    exact ⟨hnd_all, hcov_all, ⟨hne_all, hhead_all, hlast_all⟩, hnn_all, hbnd_all, hdist_all⟩

theorem hurkensNNSeq_nodup (p : ℕ) (hp : 1 ≤ p) : (hurkensNNSeq p hp).Nodup :=
  (hurkensNNSeq_spec p hp).1

theorem hurkensNNSeq_mem (p : ℕ) (hp : 1 ≤ p) (v : HurkensVert p) : v ∈ hurkensNNSeq p hp :=
  (hurkensNNSeq_spec p hp).2.1 v

theorem hurkensNNSeq_length (p : ℕ) (hp : 1 ≤ p) :
    (hurkensNNSeq p hp).length = 2 ^ (p + 1) - 1 := by
  have h1 : (hurkensNNSeq p hp).toFinset = Finset.univ := by
    ext v; simp [hurkensNNSeq_mem p hp v]
  rw [← List.toFinset_card_of_nodup (hurkensNNSeq_nodup p hp), h1, Finset.card_univ,
    card_hurkensVert]

theorem hurkensNNSeq_head? (p : ℕ) (hp : 1 ≤ p) :
    (hurkensNNSeq p hp).head? = some (hurkensLeft p) := by
  obtain ⟨hne, hhead, -⟩ := (hurkensNNSeq_spec p hp).2.2.1
  rw [List.head?_eq_some_head hne, hhead]

theorem hurkensNNSeq_getLast? (p : ℕ) (hp : 1 ≤ p) :
    (hurkensNNSeq p hp).getLast? = some (hurkensMid p hp) := by
  obtain ⟨hne, -, hlast⟩ := (hurkensNNSeq_spec p hp).2.2.1
  rw [List.getLast?_eq_some_getLast hne, hlast]

/-- `hurkensNNSeq p hp` is a Nearest Neighbor visiting order on `hurkensInstance p`. -/
theorem hurkensNNSeq_isNearestNeighborOrder (p : ℕ) (hp : 1 ≤ p) :
    IsNearestNeighborOrder (hurkensInstance p) (hurkensNNSeq p hp) := by
  refine ⟨⟨hurkensNNSeq_nodup p hp, hurkensNNSeq_mem p hp, hurkensNNSeq_head? p hp⟩, ?_⟩
  intro i j hi hj hlt
  change vertexDist (hurkensGraph p) (fun _ ↦ (1 : ℝ)) _ _ ≤
    vertexDist (hurkensGraph p) (fun _ ↦ (1 : ℝ)) _ _
  rw [vertexDist_hurkensGraph, vertexDist_hurkensGraph]
  exact_mod_cast (hurkensNNSeq_spec p hp).2.2.2.1 i j hi hj hlt

/-- Exact tour cost of `hurkensNNSeq p hp` on `hurkensInstance p`:
`(p + 4) * 2^(p - 1) - 2`. -/
theorem tourCost_hurkensNNSeq (p : ℕ) (hp : 1 ≤ p) :
    tourCost (hurkensInstance p).shortestPathMetric (hurkensNNSeq p hp) =
      ((p + 4 : ℝ) * (2 : ℝ) ^ (p - 1) - 2) := by
  obtain ⟨hne, hhead, hlast⟩ := (hurkensNNSeq_spec p hp).2.2.1
  have hpath := (hurkensNNSeq_spec p hp).2.2.2.2.2
  rw [tourCost_hurkensInstance_eq p _ hne, hpath, hlast, hhead, hurkensDist_mid_left p hp]
  have hpos : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  have hge : 2 ≤ (p + 3) * 2 ^ (p - 1) := by nlinarith
  rw [Nat.cast_sub hge]
  push_cast
  ring

/-- Concatenate explicit shortest walks along a list of vertices in `G_p` to a target `e`. -/
private def walkAlongHurkensList (p : ℕ) :
    (cur : HurkensVert p) → (rest : List (HurkensVert p)) → (e : HurkensVert p) →
      (hurkensGraph p).Walk cur e
  | cur, [], e => hurkensShortestWalk p cur e
  | cur, y :: rest, e => (hurkensShortestWalk p cur y).append (walkAlongHurkensList p y rest e)

private theorem walkLength_walkAlongHurkensList (p : ℕ) :
    ∀ (cur : HurkensVert p) (rest : List (HurkensVert p)) (e : HurkensVert p),
      walkLength (fun _ ↦ (1 : ℝ)) (walkAlongHurkensList p cur rest e) =
        Cslib.Algorithms.Lean.TSP.walkCost (hurkensInstance p).shortestPathMetric.cost cur rest e
  | cur, [], e => by
    simp only [walkAlongHurkensList, Cslib.Algorithms.Lean.TSP.walkCost]
    rw [walkLength_hurkensShortestWalk, ← vertexDist_hurkensGraph]
    rfl
  | cur, y :: rest, e => by
    simp only [walkAlongHurkensList, walkLength_append, Cslib.Algorithms.Lean.TSP.walkCost]
    rw [walkLength_hurkensShortestWalk, ← vertexDist_hurkensGraph,
      walkLength_walkAlongHurkensList p y rest e]
    rfl

private theorem mem_support_walkAlongHurkensList (p : ℕ) :
    ∀ (cur : HurkensVert p) (rest : List (HurkensVert p)) (e : HurkensVert p)
      (v : HurkensVert p), v ∈ cur :: rest → v ∈ (walkAlongHurkensList p cur rest e).support
  | cur, [], e, v, hv => by
    simp only [List.mem_singleton] at hv
    subst hv
    exact Walk.start_mem_support _
  | cur, y :: rest, e, v, hv => by
    simp only [walkAlongHurkensList, Walk.mem_support_append_iff]
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact Or.inl (Walk.start_mem_support _)
    · exact Or.inr (mem_support_walkAlongHurkensList p y rest e v hv')

/-- **Lemma 1** (`lem:hurkens`, Hahn–Xefteris `arXiv:2304.14319`, based on Hurkens 1992):
For every `p ≥ 1`, there exists a Nearest Neighbor TSP tour on `G_p` starting at `l_p` and
visiting `m_p` as final vertex before returning to `l_p`, with total length
`(p + 4) * 2^(p - 1) - 2`. -/
theorem hurkens_nn_tour (p : ℕ) (hp : 1 ≤ p) :
    ∃ (ord : List (HurkensVert p))
      (W : (hurkensGraph p).Walk (hurkensLeft p) (hurkensLeft p)),
      IsNearestNeighborOrder (hurkensInstance p) ord ∧
      ord.head? = some (hurkensLeft p) ∧
      ord.getLast? = some (hurkensMid p hp) ∧
      IsNearestNeighborWalk (hurkensInstance p) W ∧
      walkLength (hurkensInstance p).weight W = (p + 4 : ℝ) * (2 : ℝ) ^ (p - 1) - 2 := by
  have hord := hurkensNNSeq_isNearestNeighborOrder p hp
  have hhead := hurkensNNSeq_head? p hp
  have hlast := hurkensNNSeq_getLast? p hp
  cases hseq : hurkensNNSeq p hp with
  | nil => simp [hseq] at hhead
  | cons a rest =>
    rw [hseq, List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    let W := walkAlongHurkensList p (hurkensLeft p) rest (hurkensLeft p)
    have hcov : IsCoveringWalk (hurkensGraph p) (hurkensLeft p) W := fun v ↦
      mem_support_walkAlongHurkensList p (hurkensLeft p) rest (hurkensLeft p) v
        (hseq ▸ hurkensNNSeq_mem p hp v)
    have hWlen : walkLength (hurkensInstance p).weight W =
        tourCost (hurkensInstance p).shortestPathMetric (hurkensNNSeq p hp) := by
      change walkLength (fun _ ↦ (1 : ℝ)) W = _
      rw [walkLength_walkAlongHurkensList, hseq, tourCost_cons]
    refine ⟨hurkensNNSeq p hp, W, hord, hurkensNNSeq_head? p hp, hlast,
      ⟨hcov, hurkensNNSeq p hp, hord, hWlen⟩, ?_⟩
    rw [hWlen, tourCost_hurkensNNSeq p hp]

end Papers.arxiv_2304_14319
