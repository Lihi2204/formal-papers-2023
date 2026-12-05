module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsvi Kopelowitz, Ariel Korin, Liam Roditty,
   "On the Space Usage of Approximate Distance Oracles with Sub-2 Stretch", arXiv:2310.12239,
   https://arxiv.org/abs/2310.12239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12239.LowerBoundGadgets
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant-Degree Tree-Rooted Edge-Split Butterfly Gadget for Theorem 1.6

This module combines the endpoint binary-tree fan-out of `treeButterflyGraph` with the length-`t`
edge-splitting of `edgeSplitGraph` (`main.tex:713-723`). Replacing each merged layer-`0` / layer-`k`
star by a depth-`h` binary tree (`2^h ≥ X`) drops the maximum degree from `max 4 (2 * X)` down to
the **absolute constant `5`**, while preserving the `(2h + 2t + k - 4, 2h + 4t + k - 4)` distance
dichotomy. This allows Theorem 1.6 (`thm:mult lower bound`) to be established for every degree
regime `\Delta_G = \Theta((\log n)^d)` (`d ≥ 0`, including constant degree `d = 0`), with no
coupling to the existential exponent in Hypothesis 1.2.

## Main definitions

- `Papers.arxiv_2310_12239.TreeSplitVert`, `treeSplitLeftRoot`, `treeSplitRightRoot`,
  `treeEdgeSplitGraph`: constant-degree tree-rooted edge-split base-2 butterfly union graph.

## Main results

- `Papers.arxiv_2310_12239.card_treeSplitVert_le`: vertex-count bound
  `≤ (2 * 2^h + (k - 1) * X + 4 * (t - 1) * X) * 2^k`.
- `Papers.arxiv_2310_12239.treeEdgeSplitGraph_edist_eq`: intersecting sets give exact distance
  `2 * h + 2 * t + k - 4`.
- `Papers.arxiv_2310_12239.treeEdgeSplitGraph_edist_ge`: disjoint sets give distance at least
  `2 * h + 4 * t + k - 4`.
- `Papers.arxiv_2310_12239.treeEdgeSplitGraph_degree_le`: every vertex has degree at most `5`.
-/

public section

namespace Papers.arxiv_2310_12239

open SimpleGraph Finset

private theorem tsplit_walk_split_at {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (m : ℕ) (hm : m ≤ p.length) :
    ∃ (p₁ : G.Walk u (p.getVert m)) (p₂ : G.Walk (p.getVert m) v),
      p₁.length = m ∧ p₂.length = p.length - m ∧
      (∀ r ≤ m, p₁.getVert r = p.getVert r) ∧
      (∀ r ≤ p.length - m, p₂.getVert r = p.getVert (m + r)) := by
  induction p generalizing m with
  | nil =>
    have hm0 : m = 0 := by simpa only [SimpleGraph.Walk.length_nil, Nat.le_zero] using hm
    subst hm0
    exact ⟨.nil, .nil, rfl, rfl, fun _ _ => rfl, fun _ _ => by rw [zero_add]; rfl⟩
  | @cons a b c hadj rest ih =>
    cases m with
    | zero =>
      refine ⟨.nil, .cons hadj rest, rfl, rfl, ?_, fun _ _ => by rw [zero_add]; rfl⟩
      intro r hr; obtain rfl : r = 0 := Nat.le_zero.mp hr; rfl
    | succ m =>
      simp only [SimpleGraph.Walk.length_cons] at hm
      obtain ⟨q₁, q₂, h1, h2, hg1, hg2⟩ := ih m (by omega)
      refine ⟨.cons hadj q₁, q₂, by simp [h1], by simp [h2], ?_, ?_⟩
      · intro r hr
        cases r with
        | zero => rfl
        | succ r => exact hg1 r (by omega)
      · intro r hr
        simp only [SimpleGraph.Walk.length_cons] at hr
        have hadd : m + 1 + r = (m + r) + 1 := by omega
        simpa [hadd] using hg2 r (by omega)

private theorem tsplit_exists_first_exit {α : Type*} (f : ℕ → α) (P : α → Prop)
    {n : ℕ} (h0 : P (f 0)) (hn : ¬ P (f n)) :
    ∃ r < n, P (f r) ∧ ¬ P (f (r + 1)) := by
  induction n with
  | zero => exact absurd h0 hn
  | succ n ih =>
    by_cases hPn : P (f n)
    · exact ⟨n, Nat.lt_succ_self n, hPn, hn⟩
    · obtain ⟨r, hr, h1, h2⟩ := ih hPn
      exact ⟨r, by omega, h1, h2⟩

/-- Vertex set of `treeEdgeSplitGraph`: depth-`h` binary trees on the left and right endpoints
connected through length-`t` subdivided edges (`leftSub`, `rightSub`) to the `k - 1` middle layers
(`mid`) of `X` copies of the base-2 butterfly graph. -/
inductive TreeSplitVert (h k t X : ℕ) : Type
  | leftTree (a : Label2 k) (lvl : Fin h) (c : Fin (2 ^ lvl.1))
  | leftSub (s : Fin (t - 1)) (x : Fin X) (b : Label2 k) (bit : Bool)
  | mid (r : Fin (k - 1)) (x : Fin X) (a : Label2 k)
  | rightSub (s : Fin (t - 1)) (x : Fin X) (a : Label2 k) (bit : Bool)
  | rightTree (a : Label2 k) (lvl : Fin h) (c : Fin (2 ^ lvl.1))
  deriving DecidableEq

/-- Explicit equivalence witnessing finiteness of `TreeSplitVert`. -/
def treeSplitVertEquiv (h k t X : ℕ) :
    TreeSplitVert h k t X ≃
      ((Label2 k × Σ lvl : Fin h, Fin (2 ^ lvl.1)) ⊕
       (Label2 k × Σ lvl : Fin h, Fin (2 ^ lvl.1))) ⊕
      (Fin (t - 1) × Fin X × Label2 k × Bool) ⊕
      (Fin (k - 1) × Fin X × Label2 k) ⊕
      (Fin (t - 1) × Fin X × Label2 k × Bool) where
  toFun
    | .leftTree a lvl c => Sum.inl (Sum.inl (a, ⟨lvl, c⟩))
    | .rightTree a lvl c => Sum.inl (Sum.inr (a, ⟨lvl, c⟩))
    | .leftSub s x b bit => Sum.inr (Sum.inl (s, x, b, bit))
    | .mid r x a => Sum.inr (Sum.inr (Sum.inl (r, x, a)))
    | .rightSub s x a bit => Sum.inr (Sum.inr (Sum.inr (s, x, a, bit)))
  invFun
    | Sum.inl (Sum.inl (a, ⟨lvl, c⟩)) => .leftTree a lvl c
    | Sum.inl (Sum.inr (a, ⟨lvl, c⟩)) => .rightTree a lvl c
    | Sum.inr (Sum.inl (s, x, b, bit)) => .leftSub s x b bit
    | Sum.inr (Sum.inr (Sum.inl (r, x, a))) => .mid r x a
    | Sum.inr (Sum.inr (Sum.inr (s, x, a, bit))) => .rightSub s x a bit
  left_inv v := by cases v <;> rfl
  right_inv v := by
    rcases v with ((⟨a, ⟨lvl, c⟩⟩ | ⟨a, ⟨lvl, c⟩⟩) | (⟨s, x, b, bit⟩ | ⟨r, x, a⟩ | ⟨s, x, a, bit⟩))
      <;> rfl

instance instFintypeTreeSplitVert (h k t X : ℕ) : Fintype (TreeSplitVert h k t X) :=
  Fintype.ofEquiv _ (treeSplitVertEquiv h k t X).symm

/-- Upper bound on the number of vertices of `TreeSplitVert h k t X`. -/
theorem card_treeSplitVert_le (h k t X : ℕ) :
    Fintype.card (TreeSplitVert h k t X) ≤
      (2 * 2 ^ h + (k - 1) * X + 4 * (t - 1) * X) * 2 ^ k := by
  rw [Fintype.card_congr (treeSplitVertEquiv h k t X)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin,
    Fintype.card_bool, card_label2]
  have hsum : ∑ lvl : Fin h, 2 ^ lvl.1 ≤ 2 ^ h := by
    induction h with
    | zero => simp
    | succ h ih =>
      rw [Fin.sum_univ_castSucc]
      have hlast : (2 : ℕ) ^ (Fin.last h).1 = 2 ^ h := rfl
      rw [hlast]
      calc (∑ i : Fin h, 2 ^ (Fin.castSucc i).1) + 2 ^ h
          = (∑ i : Fin h, 2 ^ i.1) + 2 ^ h := rfl
        _ ≤ 2 ^ h + 2 ^ h := Nat.add_le_add_right ih _
        _ = 2 ^ (h + 1) := by ring
  have hmul : 2 ^ k * ∑ lvl : Fin h, 2 ^ lvl.1 ≤ 2 ^ k * 2 ^ h := Nat.mul_le_mul_left _ hsum
  have hrhs : (2 * 2 ^ h + (k - 1) * X + 4 * (t - 1) * X) * 2 ^ k =
      2 ^ k * 2 ^ h + 2 ^ k * 2 ^ h +
        ((t - 1) * (X * (2 ^ k * 2)) + ((k - 1) * (X * 2 ^ k) + (t - 1) * (X * (2 ^ k * 2)))) := by
    ring
  rw [hrhs]
  omega

/-- Root of the left binary tree for label `a` (layer `0`). -/
def treeSplitLeftRoot {h k t X : ℕ} (hh : 1 ≤ h) (a : Label2 k) : TreeSplitVert h k t X :=
  .leftTree a ⟨0, hh⟩ ⟨0, by simp⟩

/-- Root of the right binary tree for label `a` (layer `2 * h + 2 * t + k - 4`). -/
def treeSplitRightRoot {h k t X : ℕ} (hh : 1 ≤ h) (a : Label2 k) : TreeSplitVert h k t X :=
  .rightTree a ⟨0, hh⟩ ⟨0, by simp⟩

/-- Layer index of every vertex in `TreeSplitVert h k t X`. -/
def treeSplitLayer {h k t X : ℕ} : TreeSplitVert h k t X → ℕ
  | .leftTree _ lvl _ => lvl.1
  | .leftSub s _ _ _ => h + s.1
  | .mid r _ _ => h + t - 1 + r.1
  | .rightSub s _ _ _ => h + t + k - 2 + s.1
  | .rightTree _ lvl _ => 2 * h + 2 * t + k - 4 - lvl.1

/-- Forward directed adjacency in `treeEdgeSplitGraph`. -/
private def treeSplitStep {N X h k t : ℕ} (hk : 2 ≤ k) (_ht : 2 ≤ t)
    (inst : SetIntersectionInstance N X) (ι : Fin N ↪ Label2 k) :
    TreeSplitVert h k t X → TreeSplitVert h k t X → Prop
  | .leftTree a₁ lvl₁ c₁, .leftTree a₂ lvl₂ c₂ =>
      a₁ = a₂ ∧ lvl₁.1 + 1 = lvl₂.1 ∧ c₂.1 / 2 = c₁.1
  | .leftTree a lvl c, .leftSub s x b bit =>
      lvl.1 + 1 = h ∧ s.1 = 0 ∧ x.1 / 2 = c.1 ∧
        a = Function.update b ⟨0, by omega⟩ bit ∧ ∃ i, ι i = a ∧ x ∈ inst i
  | .leftSub s₁ x₁ b₁ bit₁, .leftSub s₂ x₂ b₂ bit₂ =>
      s₁.1 + 1 = s₂.1 ∧ x₁ = x₂ ∧ b₁ = b₂ ∧ bit₁ = bit₂
  | .leftSub s x₁ b bit, .mid r x₂ a =>
      s.1 + 1 = t - 1 ∧ r.1 = 0 ∧ x₁ = x₂ ∧ b = a
  | .mid r₁ x₁ a₁, .mid r₂ x₂ a₂ =>
      r₁.1 + 1 = r₂.1 ∧ x₁ = x₂ ∧ ∀ m : Fin k, m.1 ≠ r₁.1 + 1 → a₁ m = a₂ m
  | .mid r x₁ a₁, .rightSub s x₂ a₂ _ =>
      r.1 + 1 = k - 1 ∧ s.1 = 0 ∧ x₁ = x₂ ∧ a₁ = a₂
  | .rightSub s₁ x₁ a₁ bit₁, .rightSub s₂ x₂ a₂ bit₂ =>
      s₁.1 + 1 = s₂.1 ∧ x₁ = x₂ ∧ a₁ = a₂ ∧ bit₁ = bit₂
  | .rightSub s x a bit, .rightTree b lvl c =>
      s.1 + 1 = t - 1 ∧ lvl.1 + 1 = h ∧ x.1 / 2 = c.1 ∧
        b = Function.update a ⟨k - 1, by omega⟩ bit ∧ ∃ j, ι j = b ∧ x ∈ inst j
  | .rightTree b₁ lvl₁ c₁, .rightTree b₂ lvl₂ c₂ =>
      b₁ = b₂ ∧ lvl₂.1 + 1 = lvl₁.1 ∧ c₁.1 / 2 = c₂.1
  | _, _ => False

private theorem treeSplitLayer_step {N X h k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (inst : SetIntersectionInstance N X) (ι : Fin N ↪ Label2 k)
    {u v : TreeSplitVert h k t X} (hst : treeSplitStep hk ht inst ι u v) :
    treeSplitLayer u + 1 = treeSplitLayer v := by
  cases u <;> cases v <;> simp only [treeSplitStep] at hst <;>
    simp only [treeSplitLayer] <;> omega

/-- Constant-degree (`≤ 5`) tree-rooted edge-split base-2 butterfly union graph. -/
def treeEdgeSplitGraph {N X h k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (inst : SetIntersectionInstance N X) (ι : Fin N ↪ Label2 k) :
    SimpleGraph (TreeSplitVert h k t X) where
  Adj u v := treeSplitStep hk ht inst ι u v ∨ treeSplitStep hk ht inst ι v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with h | h <;> have := treeSplitLayer_step hk ht inst ι h <;> omega⟩

private theorem treeSplitLayer_adj {N X h k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (inst : SetIntersectionInstance N X) (ι : Fin N ↪ Label2 k)
    (u v : TreeSplitVert h k t X) (hadj : (treeEdgeSplitGraph hk ht inst ι).Adj u v) :
    treeSplitLayer u + 1 = treeSplitLayer v ∨ treeSplitLayer v + 1 = treeSplitLayer u := by
  rcases hadj with h | h
  · exact Or.inl (treeSplitLayer_step hk ht inst ι h)
  · exact Or.inr (treeSplitLayer_step hk ht inst ι h)

/-- When `x ∈ S_i ∩ S_j` and `X ≤ 2 ^ h`, the distance between `treeSplitLeftRoot hh (ι i)` and
`treeSplitRightRoot hh (ι j)` in `treeEdgeSplitGraph` is exactly `2 * h + 2 * t + k - 4`. -/
theorem treeEdgeSplitGraph_edist_eq {N X h k t : ℕ} (hh : 1 ≤ h) (hX : X ≤ 2 ^ h)
    (hk : 2 ≤ k) (ht : 2 ≤ t) (inst : SetIntersectionInstance N X) (ι : Fin N ↪ Label2 k)
    {i j : Fin N} {x : Fin X} (hxi : x ∈ inst i) (hxj : x ∈ inst j) :
    (treeEdgeSplitGraph hk ht inst ι).edist
      (treeSplitLeftRoot hh (ι i)) (treeSplitRightRoot hh (ι j)) =
      ((2 * h + 2 * t + k - 4 : ℕ) : ℕ∞) := by
  let G := treeEdgeSplitGraph (h := h) hk ht inst ι
  have hdiv_lt : ∀ m (hm : m < h), x.1 / 2 ^ (h - m) < 2 ^ m := by
    intro m hm
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    exact lt_of_lt_of_le x.2 hX
  let lbl : ℕ → Label2 k := fun m c => if c.1 < m then ι j c else ι i c
  have hli : ι i = Function.update (lbl 1) ⟨0, by omega⟩ (ι i ⟨0, by omega⟩) := by
    funext c
    by_cases hc : c = ⟨0, by omega⟩
    · subst hc; simp
    · rw [Function.update_of_ne hc]
      have : ¬ c.1 < 1 := fun hlt => hc (Fin.ext (by dsimp only; omega))
      simp [lbl, this]
  have hlj : ι j = Function.update (lbl (k - 1)) ⟨k - 1, by omega⟩ (ι j ⟨k - 1, by omega⟩) := by
    funext c
    by_cases hc : c = ⟨k - 1, by omega⟩
    · subst hc; simp
    · rw [Function.update_of_ne hc]
      have : c.1 < k - 1 := by
        have := c.2; have : c.1 ≠ k - 1 := fun he => hc (Fin.ext he); omega
      simp [lbl, this]
  -- 1. Left tree path from root `0` to leaf `h - 1`
  have hLeftTree : ∀ m (hm : m < h),
      ∃ p : G.Walk (treeSplitLeftRoot hh (ι i))
        (.leftTree (ι i) ⟨m, hm⟩ ⟨x.1 / 2 ^ (h - m), hdiv_lt m hm⟩), p.length = m := by
    intro m hm
    induction m with
    | zero =>
      have h0 : x.1 / 2 ^ (h - 0) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le x.2 hX)
      have hv : TreeSplitVert.leftTree (k := k) (t := t) (X := X) (ι i) ⟨0, hm⟩
          ⟨x.1 / 2 ^ (h - 0), hdiv_lt 0 hm⟩ = treeSplitLeftRoot hh (ι i) := by
        dsimp only [treeSplitLeftRoot]; congr 1; exact Fin.ext h0
      exact ⟨hv ▸ .nil, by rw [walk_length_cast_left hv]; rfl⟩
    | succ m ih =>
      obtain ⟨q, hq⟩ := ih (by omega)
      have hdiv_step : (x.1 / 2 ^ (h - (m + 1))) / 2 = x.1 / 2 ^ (h - m) := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ, Nat.succ_eq_add_one]
        congr 2; omega
      have hadj : G.Adj (.leftTree (ι i) ⟨m, by omega⟩ ⟨x.1 / 2 ^ (h - m), hdiv_lt m (by omega)⟩)
          (.leftTree (ι i) ⟨m + 1, hm⟩ ⟨x.1 / 2 ^ (h - (m + 1)), hdiv_lt (m + 1) hm⟩) :=
        Or.inl ⟨rfl, rfl, hdiv_step⟩
      exact ⟨q.concat hadj, by simp [hq]⟩
  -- 2. Left subdivision chain
  have hLS : ∀ m (hm : m < t - 1),
      ∃ p : G.Walk (.leftSub ⟨0, by omega⟩ x (lbl 1) (ι i ⟨0, by omega⟩))
        (.leftSub ⟨m, hm⟩ x (lbl 1) (ι i ⟨0, by omega⟩)), p.length = m := by
    intro m hm
    induction m with
    | zero => exact ⟨.nil, rfl⟩
    | succ m ih =>
      obtain ⟨q, hq⟩ := ih (by omega)
      have hadj : G.Adj (.leftSub ⟨m, by omega⟩ x (lbl 1) (ι i ⟨0, by omega⟩))
          (.leftSub ⟨m + 1, hm⟩ x (lbl 1) (ι i ⟨0, by omega⟩)) :=
        Or.inl ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨q.concat hadj, by simp [hq]⟩
  -- 3. Middle butterfly chain
  have hMid : ∀ m (hm : m < k - 1),
      ∃ p : G.Walk (.mid ⟨0, by omega⟩ x (lbl 1)) (.mid ⟨m, hm⟩ x (lbl (m + 1))), p.length = m := by
    intro m hm
    induction m with
    | zero => exact ⟨.nil, rfl⟩
    | succ m ih =>
      obtain ⟨q, hq⟩ := ih (by omega)
      have hadj : G.Adj (.mid ⟨m, by omega⟩ x (lbl (m + 1)))
          (.mid ⟨m + 1, hm⟩ x (lbl (m + 2))) := by
        refine Or.inl ⟨rfl, rfl, fun c hc => ?_⟩
        dsimp only at hc
        have hiff : c.1 < m + 1 ↔ c.1 < m + 2 := by omega
        simp [lbl, hiff]
      exact ⟨q.concat hadj, by simp [hq]⟩
  -- 4. Right subdivision chain
  have hRS : ∀ m (hm : m < t - 1),
      ∃ p : G.Walk (.rightSub ⟨0, by omega⟩ x (lbl (k - 1)) (ι j ⟨k - 1, by omega⟩))
        (.rightSub ⟨m, hm⟩ x (lbl (k - 1)) (ι j ⟨k - 1, by omega⟩)), p.length = m := by
    intro m hm
    induction m with
    | zero => exact ⟨.nil, rfl⟩
    | succ m ih =>
      obtain ⟨q, hq⟩ := ih (by omega)
      have hadj : G.Adj (.rightSub ⟨m, by omega⟩ x (lbl (k - 1)) (ι j ⟨k - 1, by omega⟩))
          (.rightSub ⟨m + 1, hm⟩ x (lbl (k - 1)) (ι j ⟨k - 1, by omega⟩)) :=
        Or.inl ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨q.concat hadj, by simp [hq]⟩
  -- 5. Right tree path from leaf `h - 1` up to root `0`
  have hRightTree : ∀ m (hm : m < h),
      ∃ p : G.Walk (.rightTree (ι j) ⟨m, hm⟩ ⟨x.1 / 2 ^ (h - m), hdiv_lt m hm⟩)
        (treeSplitRightRoot hh (ι j)), p.length = m := by
    intro m hm
    induction m with
    | zero =>
      have h0 : x.1 / 2 ^ (h - 0) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le x.2 hX)
      have hv : TreeSplitVert.rightTree (k := k) (t := t) (X := X) (ι j) ⟨0, hm⟩
          ⟨x.1 / 2 ^ (h - 0), hdiv_lt 0 hm⟩ = treeSplitRightRoot hh (ι j) := by
        dsimp only [treeSplitRightRoot]; congr 1; exact Fin.ext h0
      exact ⟨hv ▸ .nil, by rw [walk_length_cast_right hv]; rfl⟩
    | succ m ih =>
      obtain ⟨q, hq⟩ := ih (by omega)
      have hdiv_step : (x.1 / 2 ^ (h - (m + 1))) / 2 = x.1 / 2 ^ (h - m) := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ, Nat.succ_eq_add_one]
        congr 2; omega
      have hadj : G.Adj
          (.rightTree (ι j) ⟨m + 1, hm⟩ ⟨x.1 / 2 ^ (h - (m + 1)), hdiv_lt (m + 1) hm⟩)
          (.rightTree (ι j) ⟨m, by omega⟩ ⟨x.1 / 2 ^ (h - m), hdiv_lt m (by omega)⟩) :=
        Or.inl ⟨rfl, rfl, hdiv_step⟩
      exact ⟨.cons hadj q, by simp [hq]⟩
  obtain ⟨pLT, hpLT⟩ := hLeftTree (h - 1) (by omega)
  obtain ⟨pLS, hpLS⟩ := hLS (t - 2) (by omega)
  obtain ⟨pM, hpM⟩ := hMid (k - 2) (by omega)
  obtain ⟨pRS, hpRS⟩ := hRS (t - 2) (by omega)
  obtain ⟨pRT, hpRT⟩ := hRightTree (h - 1) (by omega)
  have hpow1 : h - (h - 1) = 1 := by omega
  have he1 : G.Adj
      (.leftTree (ι i) ⟨h - 1, by omega⟩ ⟨x.1 / 2 ^ (h - (h - 1)), hdiv_lt (h - 1) (by omega)⟩)
      (.leftSub ⟨0, by omega⟩ x (lbl 1) (ι i ⟨0, by omega⟩)) :=
    Or.inl ⟨by dsimp only; omega, rfl, by simp [hpow1], hli, ⟨i, rfl, hxi⟩⟩
  have he2 : G.Adj
      (.leftSub ⟨t - 2, by omega⟩ x (lbl 1) (ι i ⟨0, by omega⟩))
      (.mid ⟨0, by omega⟩ x (lbl 1)) :=
    Or.inl ⟨by dsimp only; omega, rfl, rfl, rfl⟩
  have hkm : k - 2 + 1 = k - 1 := by omega
  have he3 : G.Adj
      (.mid ⟨k - 2, by omega⟩ x (lbl (k - 2 + 1)))
      (.rightSub ⟨0, by omega⟩ x (lbl (k - 1)) (ι j ⟨k - 1, by omega⟩)) :=
    Or.inl ⟨by dsimp only; omega, rfl, rfl, by rw [hkm]⟩
  have he4 : G.Adj
      (.rightSub ⟨t - 2, by omega⟩ x (lbl (k - 1)) (ι j ⟨k - 1, by omega⟩))
      (.rightTree (ι j) ⟨h - 1, by omega⟩ ⟨x.1 / 2 ^ (h - (h - 1)), hdiv_lt (h - 1) (by omega)⟩) :=
    Or.inl ⟨by dsimp only; omega, by dsimp only; omega, by simp [hpow1], hlj, ⟨j, rfl, hxj⟩⟩
  let pAll : G.Walk (treeSplitLeftRoot hh (ι i)) (treeSplitRightRoot hh (ι j)) :=
    pLT.append (.cons he1 (pLS.append (.cons he2 (pM.append (.cons he3
      (pRS.append (.cons he4 pRT)))))))
  have hlen : pAll.length = 2 * h + 2 * t + k - 4 := by
    simp only [pAll, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      hpLT, hpLS, hpM, hpRS, hpRT]
    omega
  apply le_antisymm
  · calc G.edist (treeSplitLeftRoot hh (ι i)) (treeSplitRightRoot hh (ι j))
        ≤ (pAll.length : ℕ∞) := SimpleGraph.edist_le pAll
      _ = ((2 * h + 2 * t + k - 4 : ℕ) : ℕ∞) := by rw [hlen]
  · refine le_edist_of_forall_walk_length fun q => ?_
    have hL := layered_walk_length_ge_and_parity treeSplitLayer (treeSplitLayer_adj hk ht inst ι) q
    simpa [treeSplitLayer, treeSplitLeftRoot, treeSplitRightRoot] using hL.1

private def inLeftTreeStar {h k t X : ℕ} (hk : 2 ≤ k) (a : Label2 k) :
    TreeSplitVert h k t X → Prop
  | .leftTree a' _ _ => a' = a
  | .leftSub _ _ b bit => a = Function.update b ⟨0, by omega⟩ bit
  | _ => False

private def inRightTreeStar {h k t X : ℕ} (hk : 2 ≤ k) (b : Label2 k) :
    TreeSplitVert h k t X → Prop
  | .rightTree b' _ _ => b' = b
  | .rightSub _ _ a bit => b = Function.update a ⟨k - 1, by omega⟩ bit
  | _ => False

private theorem inLeftTreeStar_exit_layer {N X h k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (inst : SetIntersectionInstance N X) (ι : Fin N ↪ Label2 k) (a : Label2 k)
    {u v : TreeSplitVert h k t X} (hu : inLeftTreeStar hk a u) (hv : ¬ inLeftTreeStar hk a v)
    (hadj : (treeEdgeSplitGraph hk ht inst ι).Adj u v) : treeSplitLayer v = h + t - 1 := by
  rcases hadj with hst | hst
  · cases u <;> cases v <;> simp only [inLeftTreeStar] at hu hv <;>
      simp only [treeSplitStep] at hst
    · exact absurd (hst.1.symm.trans hu) hv
    · exact absurd (hu ▸ hst.2.2.2.1) hv
    · exact absurd (by rw [hu, hst.2.2.1, hst.2.2.2]) hv
    · simp only [treeSplitLayer, hst.2.1, add_zero]
  · cases u <;> cases v <;> simp only [inLeftTreeStar] at hu hv <;>
      simp only [treeSplitStep] at hst
    · exact absurd (hst.1.trans hu) hv
    · exact absurd (hst.2.2.2.1.trans hu.symm) hv
    · exact absurd (by rw [hu, hst.2.2.1, hst.2.2.2]) hv

private theorem inRightTreeStar_exit_layer {N X h k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (inst : SetIntersectionInstance N X) (ι : Fin N ↪ Label2 k) (b : Label2 k)
    {u v : TreeSplitVert h k t X} (hu : inRightTreeStar hk b u) (hv : ¬ inRightTreeStar hk b v)
    (hadj : (treeEdgeSplitGraph hk ht inst ι).Adj u v) : treeSplitLayer v = h + t + k - 3 := by
  rcases hadj with hst | hst
  · cases u <;> cases v <;> simp only [inRightTreeStar] at hu hv <;>
      simp only [treeSplitStep] at hst
    · exact absurd (by rw [hu, hst.2.2.1, hst.2.2.2]) hv
    · exact absurd (hst.2.2.2.1.trans hu.symm) hv
    · exact absurd (hst.1.symm.trans hu) hv
  · cases u <;> cases v <;> simp only [inRightTreeStar] at hu hv <;>
      simp only [treeSplitStep] at hst
    · simp only [treeSplitLayer]; have := hst.1; omega
    · exact absurd (by rw [hu, hst.2.2.1, hst.2.2.2]) hv
    · exact absurd (hu ▸ hst.2.2.2.1) hv
    · exact absurd (hst.1.trans hu) hv

private def treeSplitCopyOf {h k t X : ℕ} : TreeSplitVert h k t X → Option (Fin X)
  | .leftSub _ x _ _ => some x
  | .mid _ x _ => some x
  | .rightSub _ x _ _ => some x
  | _ => none

private theorem treeSplitCopyOf_eq_of_adj {N X h k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (inst : SetIntersectionInstance N X) (ι : Fin N ↪ Label2 k)
    {u v : TreeSplitVert h k t X} {x y : Fin X}
    (hu : treeSplitCopyOf u = some x) (hv : treeSplitCopyOf v = some y)
    (hadj : (treeEdgeSplitGraph hk ht inst ι).Adj u v) : x = y := by
  rcases hadj with hst | hst
  · cases u <;> cases v <;>
      simp only [treeSplitCopyOf, Option.some.injEq, reduceCtorEq] at hu hv <;>
      simp only [treeSplitStep] at hst <;> subst hu <;> subst hv <;> omega
  · cases u <;> cases v <;>
      simp only [treeSplitCopyOf, Option.some.injEq, reduceCtorEq] at hu hv <;>
      simp only [treeSplitStep] at hst <;> subst hu <;> subst hv <;> omega

private def isLeftTreeV {h k t X : ℕ} : TreeSplitVert h k t X → Prop
  | .leftTree _ _ _ => True
  | _ => False

private def isRightTreeV {h k t X : ℕ} : TreeSplitVert h k t X → Prop
  | .rightTree _ _ _ => True
  | _ => False

/-- When `S_i ∩ S_j = ∅`, the distance between `treeSplitLeftRoot hh (ι i)` and
`treeSplitRightRoot hh (ι j)` in `treeEdgeSplitGraph` is at least `2 * h + 4 * t + k - 4`. -/
theorem treeEdgeSplitGraph_edist_ge {N X h k t : ℕ} (hh : 1 ≤ h) (hk : 2 ≤ k) (ht : 2 ≤ t)
    (inst : SetIntersectionInstance N X) (ι : Fin N ↪ Label2 k)
    {i j : Fin N} (hdisj : ¬ (inst i ∩ inst j).Nonempty) :
    ((2 * h + 4 * t + k - 4 : ℕ) : ℕ∞) ≤
      (treeEdgeSplitGraph hk ht inst ι).edist
        (treeSplitLeftRoot hh (ι i)) (treeSplitRightRoot hh (ι j)) := by
  classical
  refine le_edist_of_forall_walk_length fun p => ?_
  -- Case 1: `p` visits some `leftTree a` with `a ≠ ι i`
  by_cases hLother : ∃ m ≤ p.length, ∃ a lvl c,
      p.getVert m = .leftTree a lvl c ∧ a ≠ ι i
  · obtain ⟨m, hm, a, lvl, c, hpm, hane⟩ := hLother
    obtain ⟨q₁, q₂, hq1, hq2, hq1g, _⟩ := tsplit_walk_split_at p m hm
    have h0 : inLeftTreeStar hk (ι i) (q₁.getVert 0) := by
      rw [SimpleGraph.Walk.getVert_zero]
      simp [inLeftTreeStar, treeSplitLeftRoot]
    have hnm : ¬ inLeftTreeStar hk (ι i) (q₁.getVert q₁.length) := by
      rw [SimpleGraph.Walk.getVert_length, hpm]
      simpa [inLeftTreeStar] using hane
    obtain ⟨r, hr, hPr, hPr1⟩ :=
      tsplit_exists_first_exit (fun s => q₁.getVert s) (inLeftTreeStar hk (ι i)) h0 hnm
    have hlayer : treeSplitLayer (q₁.getVert (r + 1)) = h + t - 1 :=
      inLeftTreeStar_exit_layer hk ht inst ι (ι i) hPr hPr1 (q₁.adj_getVert_succ hr)
    obtain ⟨q₁a, q₁b, h1a, h1b, _, _⟩ := tsplit_walk_split_at q₁ (r + 1) (by omega)
    have hLa := layered_walk_length_ge_and_parity treeSplitLayer (treeSplitLayer_adj hk ht inst ι)
      q₁a
    have hLb := layered_walk_length_ge_and_parity treeSplitLayer (treeSplitLayer_adj hk ht inst ι)
      q₁b
    have hL2 := layered_walk_length_ge_and_parity treeSplitLayer (treeSplitLayer_adj hk ht inst ι)
      q₂
    rw [h1a] at hLa
    rw [h1b, hq1] at hLb
    rw [hq2] at hL2
    rw [hlayer] at hLa hLb
    rw [hpm] at hLb hL2
    simp only [treeSplitLayer, treeSplitLeftRoot, treeSplitRightRoot, zero_add,
      Nat.sub_zero] at hLa hLb hL2
    have h1 : h + t - 1 ≤ r + 1 := hLa.1
    have h2 : h + t - 1 ≤ lvl.1 + (m - (r + 1)) := hLb.2.1
    have h3 : 2 * h + 2 * t + k - 4 ≤ lvl.1 + (p.length - m) := hL2.1
    rw [hq1] at hr
    have hsum : (h + t - 1) + (h + t - 1) + (2 * h + 2 * t + k - 4) ≤
        (r + 1) + (lvl.1 + (m - (r + 1))) + (lvl.1 + (p.length - m)) :=
      Nat.add_le_add (Nat.add_le_add h1 h2) h3
    have := lvl.2
    clear hLa hLb hL2 h1 h2 h3
    omega
  -- Case 2: `p` visits some `rightTree b` with `b ≠ ι j`
  by_cases hRother : ∃ m ≤ p.length, ∃ b lvl c,
      p.getVert m = .rightTree b lvl c ∧ b ≠ ι j
  · obtain ⟨m, hm, b, lvl, c, hpm, hbne⟩ := hRother
    obtain ⟨q₁, q₂, hq1, hq2, _, _⟩ := tsplit_walk_split_at p m hm
    -- Apply `tsplit_exists_first_exit` to `q₂.reverse` from `rightRoot (ι j)` to `rightTree b`
    let qR := q₂.reverse
    have h0 : inRightTreeStar hk (ι j) (qR.getVert 0) := by
      rw [SimpleGraph.Walk.getVert_zero]
      simp [inRightTreeStar, treeSplitRightRoot]
    have hnm : ¬ inRightTreeStar hk (ι j) (qR.getVert qR.length) := by
      rw [SimpleGraph.Walk.getVert_length, hpm]
      simpa [inRightTreeStar] using hbne
    obtain ⟨r, hr, hPr, hPr1⟩ :=
      tsplit_exists_first_exit (fun s => qR.getVert s) (inRightTreeStar hk (ι j)) h0 hnm
    have hlayer : treeSplitLayer (qR.getVert (r + 1)) = h + t + k - 3 :=
      inRightTreeStar_exit_layer hk ht inst ι (ι j) hPr hPr1 (qR.adj_getVert_succ hr)
    obtain ⟨qRa, qRb, hRa, hRb, _, _⟩ := tsplit_walk_split_at qR (r + 1) (by omega)
    have hL1 := layered_walk_length_ge_and_parity treeSplitLayer (treeSplitLayer_adj hk ht inst ι)
      q₁
    have hLRa := layered_walk_length_ge_and_parity treeSplitLayer (treeSplitLayer_adj hk ht inst ι)
      qRa
    have hLRb := layered_walk_length_ge_and_parity treeSplitLayer (treeSplitLayer_adj hk ht inst ι)
      qRb
    have hqRlen : qR.length = q₂.length := SimpleGraph.Walk.length_reverse q₂
    rw [hq1] at hL1
    rw [hRa] at hLRa
    rw [hRb, hqRlen, hq2] at hLRb
    rw [hlayer] at hLRa hLRb
    rw [hpm] at hL1 hLRb
    simp only [treeSplitLayer, treeSplitLeftRoot, treeSplitRightRoot, zero_add,
      Nat.sub_zero] at hL1 hLRa hLRb
    have h1 : 2 * h + 2 * t + k - 4 - lvl.1 ≤ m := hL1.1
    have h2 : 2 * h + 2 * t + k - 4 ≤ h + t + k - 3 + (r + 1) := hLRa.2.1
    have h3 : 2 * h + 2 * t + k - 4 - lvl.1 ≤ h + t + k - 3 + (p.length - m - (r + 1)) := hLRb.1
    rw [hqRlen, hq2] at hr
    have hsum : (2 * h + 2 * t + k - 4 - lvl.1) + (2 * h + 2 * t + k - 4) +
        (2 * h + 2 * t + k - 4 - lvl.1) ≤
        m + (h + t + k - 3 + (r + 1)) + (h + t + k - 3 + (p.length - m - (r + 1))) :=
      Nat.add_le_add (Nat.add_le_add h1 h2) h3
    have := lvl.2
    clear hL1 hLRa hLRb h1 h2 h3
    omega
  -- Case 3: every `leftTree` has label `ι i` and every `rightTree` has label `ι j` → contradiction
  exfalso
  push Not at hLother hRother
  -- Find the last index `m₁` with `isLeftTreeV (p.getVert m₁)`
  let leftIdxs := (Finset.range (p.length + 1)).filter fun m => isLeftTreeV (p.getVert m)
  have h0mem : 0 ∈ leftIdxs := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.zero_lt_succ _, by
      rw [SimpleGraph.Walk.getVert_zero]
      simp [isLeftTreeV, treeSplitLeftRoot]⟩
  have hLne : leftIdxs.Nonempty := ⟨0, h0mem⟩
  let m₁ := leftIdxs.max' hLne
  have hm1_mem := Finset.max'_mem leftIdxs hLne
  have hm1_le : m₁ ≤ p.length := by
    have := (Finset.mem_filter.mp hm1_mem).1; rw [Finset.mem_range] at this; omega
  have hm1_isL : isLeftTreeV (p.getVert m₁) := (Finset.mem_filter.mp hm1_mem).2
  have hm1_lt : m₁ < p.length := by
    by_contra hge
    have heq : m₁ = p.length := by omega
    rw [heq, SimpleGraph.Walk.getVert_length] at hm1_isL
    simp [treeSplitRightRoot, isLeftTreeV] at hm1_isL
  have hno_left_after : ∀ m, m₁ < m → m ≤ p.length → ¬ isLeftTreeV (p.getVert m) := by
    intro m hgt hle hL
    have hm_in : m ∈ leftIdxs := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hL⟩
    have := Finset.le_max' leftIdxs m hm_in
    omega
  -- Find the first index `m₁ + d` with `isRightTreeV`
  have hexR : ∃ d, isRightTreeV (p.getVert (m₁ + d)) :=
    ⟨p.length - m₁, by
      rw [Nat.add_sub_of_le hm1_le, SimpleGraph.Walk.getVert_length]
      simp [treeSplitRightRoot, isRightTreeV]⟩
  set d := Nat.find hexR
  have hd_spec : isRightTreeV (p.getVert (m₁ + d)) := Nat.find_spec hexR
  have hd_le : m₁ + d ≤ p.length := by
    have := Nat.find_min' hexR (show isRightTreeV (p.getVert (m₁ + (p.length - m₁))) by
      rw [Nat.add_sub_of_le hm1_le, SimpleGraph.Walk.getVert_length]
      simp [treeSplitRightRoot, isRightTreeV])
    omega
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, add_zero] at hd_spec
    cases hv : p.getVert m₁ <;> rw [hv] at hm1_isL hd_spec <;> simp [isLeftTreeV, isRightTreeV] at *
  have hmid_copy : ∀ m, m₁ < m → m < m₁ + d → treeSplitCopyOf (p.getVert m) ≠ none := by
    intro m hm1m hmlt
    have hnotL := hno_left_after m hm1m (by omega)
    have hnotR : ¬ isRightTreeV (p.getVert m) := by
      have := Nat.find_min hexR (by omega : m - m₁ < d)
      rwa [Nat.add_sub_of_le (by omega)] at this
    cases hv : p.getVert m <;> rw [hv] at hnotL hnotR <;>
      simp [isLeftTreeV, isRightTreeV, treeSplitCopyOf] at hnotL hnotR ⊢
  -- Step `m₁ → m₁ + 1` leaves `leftTree (ι i)` into `leftSub 0 x`, forcing `x ∈ inst i` and `d ≥ 2`
  have hadjL := p.adj_getVert_succ hm1_lt
  cases hvL : p.getVert m₁ with
  | leftTree aL lvlL cL =>
    have haL : aL = ι i := hLother m₁ hm1_le aL lvlL cL hvL
    subst haL
    cases hv1 : p.getVert (m₁ + 1) with
    | leftSub s₁ x b₁ bit₁ =>
      rw [hvL, hv1] at hadjL
      have hxi : x ∈ inst i := by
        rcases hadjL with hst | hst
        · obtain ⟨_, _, _, _, ⟨i', hi', hmem⟩⟩ := hst
          exact (ι.injective hi') ▸ hmem
        · simp [treeSplitStep] at hst
      have hd_ge2 : 2 ≤ d := by
        by_contra hlt
        have hd1 : d = 1 := by omega
        rw [hd1, hv1] at hd_spec
        simp [isRightTreeV] at hd_spec
      have hcopy : ∀ m, m₁ + 1 ≤ m → m < m₁ + d → treeSplitCopyOf (p.getVert m) = some x := by
        intro m hm1m hmlt
        suffices ∀ r, m₁ + 1 + r < m₁ + d → treeSplitCopyOf (p.getVert (m₁ + 1 + r)) = some x by
          simpa [Nat.add_sub_of_le hm1m] using this (m - (m₁ + 1)) (by omega)
        intro r
        induction r with
        | zero => intro _; simp [hv1, treeSplitCopyOf]
        | succ r ih =>
          intro hlt'
          have hprev := ih (by omega)
          obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp
            (hmid_copy (m₁ + 1 + (r + 1)) (by omega) hlt')
          have hxy := treeSplitCopyOf_eq_of_adj hk ht inst ι hprev hy
            (p.adj_getVert_succ (i := m₁ + 1 + r) (by omega))
          rw [hy, ← hxy]
      -- Last step `(m₁ + d - 1) → (m₁ + d)` enters `rightTree (ι j)` from `rightSub` (`x ∈ inst j`)
      have hlast_c := hcopy (m₁ + d - 1) (by omega) (by omega)
      have hadjR : (treeEdgeSplitGraph hk ht inst ι).Adj
          (p.getVert (m₁ + d - 1)) (p.getVert (m₁ + d)) := by
        have h := p.adj_getVert_succ (i := m₁ + d - 1) (by omega)
        have hsub : m₁ + d - 1 + 1 = m₁ + d := by omega
        simpa [hsub] using h
      cases hvR : p.getVert (m₁ + d) with
      | rightTree bR lvlR cR =>
        have hbR : bR = ι j := hRother (m₁ + d) hd_le bR lvlR cR hvR
        subst hbR
        cases hvPrev : p.getVert (m₁ + d - 1) with
        | rightSub sR x' aR bitR =>
          rw [hvPrev] at hlast_c hadjR
          rw [hvR] at hadjR
          simp only [treeSplitCopyOf, Option.some.injEq] at hlast_c
          rcases hlast_c with rfl
          rcases hadjR with hst | hst
          · obtain ⟨_, _, _, _, ⟨j', hj', hmem⟩⟩ := hst
            have hxj : x' ∈ inst j := (ι.injective hj') ▸ hmem
            exact hdisj ⟨x', Finset.mem_inter.mpr ⟨hxi, hxj⟩⟩
          · simp [treeSplitStep] at hst
        | leftTree _ _ _ => rw [hvPrev] at hlast_c; simp [treeSplitCopyOf] at hlast_c
        | rightTree _ _ _ => rw [hvPrev] at hlast_c; simp [treeSplitCopyOf] at hlast_c
        | leftSub _ _ _ _ =>
          rw [hvPrev, hvR] at hadjR; rcases hadjR with hst | hst <;> simp [treeSplitStep] at hst
        | mid _ _ _ =>
          rw [hvPrev, hvR] at hadjR; rcases hadjR with hst | hst <;> simp [treeSplitStep] at hst
      | _ => rw [hvR] at hd_spec; simp [isRightTreeV] at hd_spec
    | leftTree _ _ _ => exact hno_left_after (m₁ + 1) (by omega) (by omega) (by rw [hv1]; trivial)
    | mid _ _ _ =>
      rw [hvL, hv1] at hadjL; rcases hadjL with hst | hst <;> simp [treeSplitStep] at hst
    | rightSub _ _ _ _ =>
      rw [hvL, hv1] at hadjL; rcases hadjL with hst | hst <;> simp [treeSplitStep] at hst
    | rightTree _ _ _ =>
      rw [hvL, hv1] at hadjL; rcases hadjL with hst | hst <;> simp [treeSplitStep] at hst
  | _ => rw [hvL] at hm1_isL; simp [isLeftTreeV] at hm1_isL

/-- Absolute constant degree bound: every vertex of `treeEdgeSplitGraph` has degree at most `5`. -/
theorem treeEdgeSplitGraph_degree_le {N X h k t : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (inst : SetIntersectionInstance N X) (ι : Fin N ↪ Label2 k)
    [DecidableRel (treeEdgeSplitGraph (h := h) hk ht inst ι).Adj]
    (u : TreeSplitVert h k t X) :
    (treeEdgeSplitGraph (h := h) hk ht inst ι).degree u ≤ 5 := by
  classical
  let G := treeEdgeSplitGraph (h := h) hk ht inst ι
  rw [← G.card_neighborFinset_eq_degree u]
  cases u with
  | leftTree a lvl c =>
    let Par : Finset (TreeSplitVert h k t X) :=
      if hp : 0 < lvl.1 then
        {.leftTree a ⟨lvl.1 - 1, by omega⟩ ⟨c.1 / 2, by
          dsimp only
          rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ, Nat.succ_eq_add_one,
            Nat.sub_add_cancel hp]
          exact c.2⟩}
      else ∅
    let Ch : Finset (TreeSplitVert h k t X) :=
      if hch : lvl.1 + 1 < h then
        ({0, 1} : Finset ℕ).image fun b =>
          if hb : 2 * c.1 + b < 2 ^ (lvl.1 + 1) then
            .leftTree a ⟨lvl.1 + 1, hch⟩ ⟨2 * c.1 + b, hb⟩
          else .leftTree a lvl c
      else
        (({0, 1} : Finset ℕ) ×ˢ (Finset.univ : Finset Bool)).image fun p =>
          if hb : 2 * c.1 + p.1 < X then
            .leftSub ⟨0, by omega⟩ ⟨2 * c.1 + p.1, hb⟩
              (Function.update a ⟨0, by omega⟩ p.2) (a ⟨0, by omega⟩)
          else .leftTree a lvl c
    have hsub : G.neighborFinset (.leftTree a lvl c) ⊆ Par ∪ Ch := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases hv with hst | hst
      · cases v with
        | leftTree a₂ lvl₂ c₂ =>
          obtain ⟨rfl, hlvl, hdiv⟩ := hst
          have hch : lvl.1 + 1 < h := by omega
          refine Finset.mem_union_right _ ?_
          simp only [Ch, dite_eq_left hch, Finset.mem_image, Finset.mem_insert,
            Finset.mem_singleton]
          refine ⟨c₂.1 % 2, by omega, ?_⟩
          have hval : 2 * c.1 + c₂.1 % 2 = c₂.1 := by omega
          have hlt : 2 * c.1 + c₂.1 % 2 < 2 ^ (lvl.1 + 1) := by rw [hval, hlvl]; exact c₂.2
          rw [dite_eq_left hlt]
          congr 1
          · exact Fin.ext hlvl
          · exact Fin.heq_ext_iff (by rw [hlvl]) |>.mpr hval
        | leftSub s x b bit =>
          obtain ⟨hlvl, hs0, hdiv, ha, _⟩ := hst
          have hnot : ¬ lvl.1 + 1 < h := by omega
          refine Finset.mem_union_right _ ?_
          simp only [Ch, dite_eq_right hnot, Finset.mem_image, Finset.mem_product,
            Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, and_true]
          refine ⟨(x.1 % 2, b ⟨0, by omega⟩), by omega, ?_⟩
          have hval : 2 * c.1 + x.1 % 2 = x.1 := by omega
          have hlt : 2 * c.1 + x.1 % 2 < X := by rw [hval]; exact x.2
          rw [dite_eq_left hlt]
          have hb_eq : Function.update a ⟨0, by omega⟩ (b ⟨0, by omega⟩) = b := by
            funext m
            by_cases hm : m = ⟨0, by omega⟩
            · subst hm; simp
            · rw [Function.update_of_ne hm, ha, Function.update_of_ne hm]
          have hbit : a ⟨0, by omega⟩ = bit := by rw [ha]; simp
          congr 1
          · exact Fin.ext hs0.symm
          · exact Fin.ext hval
        | _ => simp [treeSplitStep] at hst
      · cases v with
        | leftTree a₁ lvl₁ c₁ =>
          obtain ⟨rfl, hlvl, hdiv⟩ := hst
          have hp : 0 < lvl.1 := by omega
          refine Finset.mem_union_left _ ?_
          simp only [Par, dite_eq_left hp, Finset.mem_singleton]
          congr 1
          · exact Fin.ext (by dsimp only; omega)
          · exact Fin.heq_ext_iff (by congr 1; omega) |>.mpr hdiv.symm
        | _ => simp [treeSplitStep] at hst
    have hP : Par.card ≤ 1 := by dsimp only [Par]; split_ifs <;> simp
    have hC : Ch.card ≤ 4 := by
      dsimp only [Ch]
      split_ifs
      · exact Finset.card_image_le.trans (by decide)
      · exact Finset.card_image_le.trans (by decide)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  | rightTree a lvl c =>
    let Par : Finset (TreeSplitVert h k t X) :=
      if hp : 0 < lvl.1 then
        {.rightTree a ⟨lvl.1 - 1, by omega⟩ ⟨c.1 / 2, by
          dsimp only
          rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ, Nat.succ_eq_add_one,
            Nat.sub_add_cancel hp]
          exact c.2⟩}
      else ∅
    let Ch : Finset (TreeSplitVert h k t X) :=
      if hch : lvl.1 + 1 < h then
        ({0, 1} : Finset ℕ).image fun b =>
          if hb : 2 * c.1 + b < 2 ^ (lvl.1 + 1) then
            .rightTree a ⟨lvl.1 + 1, hch⟩ ⟨2 * c.1 + b, hb⟩
          else .rightTree a lvl c
      else
        (({0, 1} : Finset ℕ) ×ˢ (Finset.univ : Finset Bool)).image fun p =>
          if hb : 2 * c.1 + p.1 < X then
            .rightSub ⟨t - 2, by omega⟩ ⟨2 * c.1 + p.1, hb⟩
              (Function.update a ⟨k - 1, by omega⟩ p.2) (a ⟨k - 1, by omega⟩)
          else .rightTree a lvl c
    have hsub : G.neighborFinset (.rightTree a lvl c) ⊆ Par ∪ Ch := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases hv with hst | hst
      · cases v with
        | rightTree a₂ lvl₂ c₂ =>
          obtain ⟨rfl, hlvl, hdiv⟩ := hst
          have hp : 0 < lvl.1 := by omega
          refine Finset.mem_union_left _ ?_
          simp only [Par, dite_eq_left hp, Finset.mem_singleton]
          congr 1
          · exact Fin.ext (by dsimp only; omega)
          · exact Fin.heq_ext_iff (by congr 1; omega) |>.mpr hdiv.symm
        | _ => simp [treeSplitStep] at hst
      · cases v with
        | rightTree a₁ lvl₁ c₁ =>
          obtain ⟨rfl, hlvl, hdiv⟩ := hst
          have hch : lvl.1 + 1 < h := by omega
          refine Finset.mem_union_right _ ?_
          simp only [Ch, dite_eq_left hch, Finset.mem_image, Finset.mem_insert,
            Finset.mem_singleton]
          refine ⟨c₁.1 % 2, by omega, ?_⟩
          have hval : 2 * c.1 + c₁.1 % 2 = c₁.1 := by omega
          have hlt : 2 * c.1 + c₁.1 % 2 < 2 ^ (lvl.1 + 1) := by rw [hval, hlvl]; exact c₁.2
          rw [dite_eq_left hlt]
          congr 1
          · exact Fin.ext hlvl
          · exact Fin.heq_ext_iff (by rw [hlvl]) |>.mpr hval
        | rightSub s x a₁ bit =>
          obtain ⟨hs, hlvl, hdiv, ha, _⟩ := hst
          have hnot : ¬ lvl.1 + 1 < h := by omega
          refine Finset.mem_union_right _ ?_
          simp only [Ch, dite_eq_right hnot, Finset.mem_image, Finset.mem_product,
            Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, and_true]
          refine ⟨(x.1 % 2, a₁ ⟨k - 1, by omega⟩), by omega, ?_⟩
          have hval : 2 * c.1 + x.1 % 2 = x.1 := by omega
          have hlt : 2 * c.1 + x.1 % 2 < X := by rw [hval]; exact x.2
          rw [dite_eq_left hlt]
          have ha1 : Function.update a ⟨k - 1, by omega⟩ (a₁ ⟨k - 1, by omega⟩) = a₁ := by
            funext m
            by_cases hm : m = ⟨k - 1, by omega⟩
            · subst hm; simp
            · rw [Function.update_of_ne hm, ha, Function.update_of_ne hm]
          have hbit : a ⟨k - 1, by omega⟩ = bit := by rw [ha]; simp
          congr 1
          · exact Fin.ext (by dsimp only; omega)
          · exact Fin.ext hval
        | _ => simp [treeSplitStep] at hst
    have hP : Par.card ≤ 1 := by dsimp only [Par]; split_ifs <;> simp
    have hC : Ch.card ≤ 4 := by
      dsimp only [Ch]
      split_ifs
      · exact Finset.card_image_le.trans (by decide)
      · exact Finset.card_image_le.trans (by decide)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  | leftSub s x b bit =>
    let Prev : Finset (TreeSplitVert h k t X) :=
      if hp : 0 < s.1 then {.leftSub ⟨s.1 - 1, by omega⟩ x b bit}
      else if hh : 1 ≤ h ∧ x.1 / 2 < 2 ^ (h - 1) then
        {.leftTree (Function.update b ⟨0, by omega⟩ bit) ⟨h - 1, by omega⟩ ⟨x.1 / 2, hh.2⟩}
      else ∅
    let Next : Finset (TreeSplitVert h k t X) :=
      if hn : s.1 + 1 < t - 1 then {.leftSub ⟨s.1 + 1, hn⟩ x b bit}
      else {.mid ⟨0, by omega⟩ x b}
    have hsub : G.neighborFinset (.leftSub s x b bit) ⊆ Prev ∪ Next := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases hv with hst | hst
      · cases v with
        | leftSub s₂ x₂ b₂ bit₂ =>
          obtain ⟨hs, rfl, rfl, rfl⟩ := hst
          have hn : s.1 + 1 < t - 1 := by omega
          refine Finset.mem_union_right _ ?_
          simp only [Next, dite_eq_left hn, Finset.mem_singleton]
          congr 1; exact Fin.ext hs.symm
        | mid r x₂ a =>
          obtain ⟨hs, hr, rfl, rfl⟩ := hst
          have hnot : ¬ s.1 + 1 < t - 1 := by omega
          refine Finset.mem_union_right _ ?_
          simp only [Next, dite_eq_right hnot, Finset.mem_singleton]
          congr 1; exact Fin.ext hr
        | _ => simp [treeSplitStep] at hst
      · cases v with
        | leftTree a lvl c =>
          obtain ⟨hlvl, hs0, hdiv, ha, _⟩ := hst
          subst ha
          have hnot : ¬ 0 < s.1 := by omega
          have hl : lvl.1 = h - 1 := by omega
          have hh : 1 ≤ h ∧ x.1 / 2 < 2 ^ (h - 1) :=
            ⟨by omega, by rw [← hl, hdiv]; exact c.2⟩
          refine Finset.mem_union_left _ ?_
          simp only [Prev, dite_eq_right hnot, dite_eq_left hh, Finset.mem_singleton]
          congr 1
          · exact Fin.ext (by dsimp only; omega)
          · exact Fin.heq_ext_iff (congrArg (2 ^ ·) hl) |>.mpr hdiv.symm
        | leftSub s₁ x₁ b₁ bit₁ =>
          obtain ⟨hs, rfl, rfl, rfl⟩ := hst
          have hp : 0 < s.1 := by omega
          refine Finset.mem_union_left _ ?_
          simp only [Prev, dite_eq_left hp, Finset.mem_singleton]
          congr 1; exact Fin.ext (by dsimp only; omega)
        | _ => simp [treeSplitStep] at hst
    have hP : Prev.card ≤ 1 := by dsimp only [Prev]; split_ifs <;> simp
    have hN : Next.card ≤ 1 := by dsimp only [Next]; split_ifs <;> simp
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  | rightSub s x a bit =>
    let Prev : Finset (TreeSplitVert h k t X) :=
      if hp : 0 < s.1 then {.rightSub ⟨s.1 - 1, by omega⟩ x a bit}
      else {.mid ⟨k - 2, by omega⟩ x a}
    let Next : Finset (TreeSplitVert h k t X) :=
      if hn : s.1 + 1 < t - 1 then {.rightSub ⟨s.1 + 1, hn⟩ x a bit}
      else if hh : 1 ≤ h ∧ x.1 / 2 < 2 ^ (h - 1) then
        {.rightTree (Function.update a ⟨k - 1, by omega⟩ bit) ⟨h - 1, by omega⟩ ⟨x.1 / 2, hh.2⟩}
      else ∅
    have hsub : G.neighborFinset (.rightSub s x a bit) ⊆ Prev ∪ Next := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases hv with hst | hst
      · cases v with
        | rightSub s₂ x₂ a₂ bit₂ =>
          obtain ⟨hs, rfl, rfl, rfl⟩ := hst
          have hn : s.1 + 1 < t - 1 := by omega
          refine Finset.mem_union_right _ ?_
          simp only [Next, dite_eq_left hn, Finset.mem_singleton]
          congr 1; exact Fin.ext hs.symm
        | rightTree b lvl c =>
          obtain ⟨hs, hlvl, hdiv, hb, _⟩ := hst
          subst hb
          have hnot : ¬ s.1 + 1 < t - 1 := by omega
          have hl : lvl.1 = h - 1 := by omega
          have hh : 1 ≤ h ∧ x.1 / 2 < 2 ^ (h - 1) :=
            ⟨by omega, by rw [← hl, hdiv]; exact c.2⟩
          refine Finset.mem_union_right _ ?_
          simp only [Next, dite_eq_right hnot, dite_eq_left hh, Finset.mem_singleton]
          congr 1
          · exact Fin.ext (by dsimp only; omega)
          · exact Fin.heq_ext_iff (congrArg (2 ^ ·) hl) |>.mpr hdiv.symm
        | _ => simp [treeSplitStep] at hst
      · cases v with
        | mid r x₁ a₁ =>
          obtain ⟨hr, hs0, rfl, rfl⟩ := hst
          have hnot : ¬ 0 < s.1 := by omega
          refine Finset.mem_union_left _ ?_
          simp only [Prev, dite_eq_right hnot, Finset.mem_singleton]
          congr 1; exact Fin.ext (by dsimp only; omega)
        | rightSub s₁ x₁ a₁ bit₁ =>
          obtain ⟨hs, rfl, rfl, rfl⟩ := hst
          have hp : 0 < s.1 := by omega
          refine Finset.mem_union_left _ ?_
          simp only [Prev, dite_eq_left hp, Finset.mem_singleton]
          congr 1; exact Fin.ext (by dsimp only; omega)
        | _ => simp [treeSplitStep] at hst
    have hP : Prev.card ≤ 1 := by dsimp only [Prev]; split_ifs <;> simp
    have hN : Next.card ≤ 1 := by dsimp only [Next]; split_ifs <;> simp
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  | mid r x a =>
    let Prev : Finset (TreeSplitVert h k t X) :=
      if hp : 0 < r.1 then
        (Finset.univ : Finset Bool).image fun bit =>
          .mid ⟨r.1 - 1, by omega⟩ x (Function.update a ⟨r.1, by omega⟩ bit)
      else
        (Finset.univ : Finset Bool).image fun bit =>
          .leftSub ⟨t - 2, by omega⟩ x a bit
    let Next : Finset (TreeSplitVert h k t X) :=
      if hn : r.1 + 1 < k - 1 then
        (Finset.univ : Finset Bool).image fun bit =>
          .mid ⟨r.1 + 1, hn⟩ x (Function.update a ⟨r.1 + 1, by omega⟩ bit)
      else
        (Finset.univ : Finset Bool).image fun bit =>
          .rightSub ⟨0, by omega⟩ x a bit
    have hsub : G.neighborFinset (.mid r x a) ⊆ Prev ∪ Next := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases hv with hst | hst
      · cases v with
        | mid r₂ x₂ a₂ =>
          obtain ⟨hr, rfl, hagree⟩ := hst
          have hn : r.1 + 1 < k - 1 := by omega
          refine Finset.mem_union_right _ ?_
          simp only [Next, dite_eq_left hn, Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨a₂ ⟨r.1 + 1, by omega⟩, ?_⟩
          have ha2 : Function.update a ⟨r.1 + 1, by omega⟩ (a₂ ⟨r.1 + 1, by omega⟩) = a₂ := by
            funext m
            by_cases hm : m = ⟨r.1 + 1, by omega⟩
            · subst hm; simp
            · rw [Function.update_of_ne hm]
              exact hagree m (fun h => hm (Fin.ext h))
          congr 1; exact Fin.ext hr
        | rightSub s x₂ a₂ bit =>
          obtain ⟨hr, hs, rfl, rfl⟩ := hst
          have hnot : ¬ r.1 + 1 < k - 1 := by omega
          refine Finset.mem_union_right _ ?_
          simp only [Next, dite_eq_right hnot, Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨bit, ?_⟩
          congr 1; exact Fin.ext hs.symm
        | _ => simp [treeSplitStep] at hst
      · cases v with
        | leftSub s x₁ b bit =>
          obtain ⟨hs, hr, rfl, rfl⟩ := hst
          have hnot : ¬ 0 < r.1 := by omega
          refine Finset.mem_union_left _ ?_
          simp only [Prev, dite_eq_right hnot, Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨bit, ?_⟩
          congr 1; exact Fin.ext (by dsimp only; omega)
        | mid r₁ x₁ a₁ =>
          obtain ⟨hr, rfl, hagree⟩ := hst
          have hp : 0 < r.1 := by omega
          refine Finset.mem_union_left _ ?_
          simp only [Prev, dite_eq_left hp, Finset.mem_image, Finset.mem_univ, true_and]
          refine ⟨a₁ ⟨r.1, by omega⟩, ?_⟩
          have ha1 : Function.update a ⟨r.1, by omega⟩ (a₁ ⟨r.1, by omega⟩) = a₁ := by
            funext m
            by_cases hm : m = ⟨r.1, by omega⟩
            · subst hm; simp
            · rw [Function.update_of_ne hm]
              exact (hagree m (fun h => hm (Fin.ext (by dsimp only; omega)))).symm
          congr 1; exact Fin.ext (by dsimp only; omega)
        | _ => simp [treeSplitStep] at hst
    have hP : Prev.card ≤ 2 := by
      dsimp only [Prev]; split_ifs <;> exact Finset.card_image_le.trans (by simp)
    have hN : Next.card ≤ 2 := by
      dsimp only [Next]; split_ifs <;> exact Finset.card_image_le.trans (by simp)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

end Papers.arxiv_2310_12239
