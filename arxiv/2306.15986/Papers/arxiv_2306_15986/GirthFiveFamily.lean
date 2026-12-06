module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Y. Takahashi, F. A. Muntaner-Batle, and R. Ichishima, "Some new results concerning the valences
of (super) edge-magic graphs", arXiv:2306.15986 (v1), https://arxiv.org/abs/2306.15986v1. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.EdgeMagic.Basic
public import Mathlib.Combinatorics.SimpleGraph.Girth

import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic.FinCases

/-!
# Infinite Family of Girth-$5$ Super Edge-Magic Graphs of Size $2|V(G)| - 5$

Explicit construction and verification, under standard Lean axioms, of the infinite family of
super edge-magic simple graphs of size $2|V(G)| - 5$ and girth $5$ stated in Section 2 (lines
342–344) of Y. Takahashi, F. A. Muntaner-Batle, and R. Ichishima, *Some new results concerning the
valences of (super) edge-magic graphs* (`arXiv:2306.15986v1`).

For each `n : ℕ` (with parameter `d = n + 2 ≥ 2`), `girthFiveSuperEdgeMagicGraph n` is defined on
`Fin (10 * (n + 2) + 5)` (order $p_n = 10n + 25$) by combining the canonical $5$-cycle on `Fin 5`
with a directed bipartite tree on `{0, ..., 2d}` whose quotient-and-remainder decomposition
realizes every consecutive 1-indexed sum in `[4, 2p_n - 2]` uniquely while avoiding all $3$-cycles
and $4$-cycles.

## Main declarations

- `Papers.arxiv_2306_15986.girthFiveSuperEdgeMagicGraph`: explicit family of simple graphs on
  `Fin (10 * (n + 2) + 5)`.
- `Papers.arxiv_2306_15986.infinite_family_girth_five_size_two_mul_sub_five`: proof that the
  vertex counts are strictly increasing in `n` and that every member is super edge-magic with
  `|E(G)| = 2|V(G)| - 5`, `G.girth = 5`, and `G.egirth = 5`.

## Source correspondence

Corresponds to Section 2 (lines 342–344) of
`valence_6_28_2023-arxiv.tex` (`arXiv:2306.15986v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_15986

open SimpleGraph

private def c5Arc (a b : Fin 5) : Prop :=
  (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨
  (a.val = 1 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0)

private local instance instDecidableRelC5Arc : DecidableRel c5Arc := fun a b ↦ by
  dsimp [c5Arc]; infer_instance

private def treeArc (d : ℕ) (t₁ t₂ : ℕ) : Prop :=
  (t₁ = 0 ∧ t₂ < d) ∨
  (t₁ = d ∧ t₂ = 0) ∨
  (t₁ = 1 ∧ t₂ = d) ∨
  (1 ≤ t₁ ∧ t₁ < d ∧ t₂ = d + t₁) ∨
  (d < t₁ ∧ t₁ < 2 * d ∧ d + t₂ = t₁ + 1) ∨
  (t₁ = d ∧ t₂ = 2 * d) ∨
  (t₁ = 2 * d ∧ d < t₂ ∧ t₂ ≤ 2 * d)

private lemma treeArc_lt {d t₁ t₂ : ℕ} (hd : 2 ≤ d) (h : treeArc d t₁ t₂) :
    t₁ < 2 * d + 1 ∧ t₂ < 2 * d + 1 := by
  rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ |
    ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega

private lemma treeArc_unique_pair {d a₁ b₁ a₂ b₂ : ℕ} (hd : 2 ≤ d)
    (h1 : treeArc d a₁ b₁) (h2 : treeArc d a₂ b₂) (hsum : a₁ + b₁ = a₂ + b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;>
    rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega

private lemma treeArc_exists_of_sum {d s : ℕ} (hd : 2 ≤ d) (hs : s ≤ 4 * d) :
    ∃ p : ℕ × ℕ, treeArc d p.1 p.2 ∧ p.1 + p.2 = s := by
  by_cases h1 : s < d
  · exact ⟨(0, s), Or.inl ⟨rfl, h1⟩, by omega⟩
  · by_cases h2 : s = d
    · exact ⟨(d, 0), Or.inr (Or.inl ⟨rfl, rfl⟩), by omega⟩
    · by_cases h3 : s = d + 1
      · exact ⟨(1, d), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), by omega⟩
      · by_cases h4 : s < 3 * d
        · by_cases hpar : (s - d) % 2 = 0
          · let k := (s - d) / 2
            exact ⟨(k, d + k),
              Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl⟩))), by omega⟩
          · let k := (s - d - 1) / 2
            exact ⟨(d + k, k + 1),
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))),
              by omega⟩
        · by_cases h5 : s = 3 * d
          · exact ⟨(d, 2 * d),
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))), by omega⟩
          · exact ⟨(2 * d, s - 2 * d),
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩))))),
              by omega⟩

private lemma treeArc_out_diff {d t y₁ y₂ : ℕ} (hd : 2 ≤ d)
    (h1 : treeArc d t y₁) (h2 : treeArc d t y₂) (hlt : y₁ < y₂) :
    y₂ - y₁ < d ∨ y₂ - y₁ = 2 * d := by
  rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;>
    rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega

private lemma treeArc_in_diff {d x₁ x₂ t : ℕ} (hd : 2 ≤ d)
    (h1 : treeArc d x₁ t) (h2 : treeArc d x₂ t) (hlt : x₁ < x₂) :
    d ≤ x₂ - x₁ ∧ x₂ - x₁ < 2 * d := by
  rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;>
    rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega

private lemma treeArc_out_two_cases {d x y₁ y₂ : ℕ} (hd : 2 ≤ d)
    (h1 : treeArc d x y₁) (h2 : treeArc d x y₂) (hlt : y₁ < y₂) :
    (x = 0 ∧ y₁ < d ∧ y₂ < d) ∨
    (x = 1 ∧ y₁ = d ∧ y₂ = d + 1) ∨
    (x = d ∧ y₁ = 0 ∧ y₂ = 2 * d) ∨
    (x = 2 * d ∧ d < y₁ ∧ y₂ ≤ 2 * d) := by
  rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;>
    rcases h2 with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega

private lemma treeArc_no_four_cycle {d x₁ x₂ y₁ y₂ : ℕ} (hd : 2 ≤ d)
    (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂)
    (h11 : treeArc d x₁ y₁) (h12 : treeArc d x₁ y₂)
    (h21 : treeArc d x₂ y₁) (h22 : treeArc d x₂ y₂) : False := by
  rcases lt_or_gt_of_ne hy with hylt | hygt
  · have c1 := treeArc_out_two_cases hd h11 h12 hylt
    have c2 := treeArc_out_two_cases hd h21 h22 hylt
    rcases c1 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
      rcases c2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  · have c1 := treeArc_out_two_cases hd h12 h11 hygt
    have c2 := treeArc_out_two_cases hd h22 h21 hygt
    rcases c1 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
      rcases c2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

/-- Explicit infinite family of simple graphs on `Fin (10 * (n + 2) + 5)` (order
$p_n = 10n + 25$) that are super edge-magic of size $2p_n - 5$ and girth $5$. -/
@[nolint defsWithUnderscore]
def girthFiveSuperEdgeMagicGraph (n : ℕ) : SimpleGraph (Fin (10 * (n + 2) + 5)) :=
  let d := n + 2
  SimpleGraph.fromRel fun u v ↦
    c5Arc ⟨u.val % 5, Nat.mod_lt _ (by decide)⟩ ⟨v.val % 5, Nat.mod_lt _ (by decide)⟩ ∧
      treeArc d (u.val / 5) (v.val / 5)

private lemma c5Arc_irrefl (a : Fin 5) : ¬ c5Arc a a := by
  fin_cases a <;> decide

private lemma c5Arc_asymm {a b : Fin 5} (h : c5Arc a b) : ¬ c5Arc b a := by
  fin_cases a <;> fin_cases b <;> revert h <;> decide

private lemma c5Arc_in_unique {a₁ a₂ b : Fin 5} (h1 : c5Arc a₁ b) (h2 : c5Arc a₂ b) :
    a₁ = a₂ := by
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b <;> revert h1 h2 <;> decide

private lemma c5Arc_out_unique {a b₁ b₂ : Fin 5} (h1 : c5Arc a b₁) (h2 : c5Arc a b₂) :
    b₁ = b₂ := by
  fin_cases a <;> fin_cases b₁ <;> fin_cases b₂ <;> revert h1 h2 <;> decide

private def mod5Fin {m : ℕ} (u : Fin m) : Fin 5 :=
  ⟨u.val % 5, Nat.mod_lt _ (by decide)⟩

private def girthFiveArc (d : ℕ) (u v : Fin (10 * d + 5)) : Prop :=
  c5Arc (mod5Fin u) (mod5Fin v) ∧ treeArc d (u.val / 5) (v.val / 5)

private lemma girthFiveAdj_iff {n : ℕ} {u v : Fin (10 * (n + 2) + 5)} :
    (girthFiveSuperEdgeMagicGraph n).Adj u v ↔
      girthFiveArc (n + 2) u v ∨ girthFiveArc (n + 2) v u := by
  simp only [girthFiveSuperEdgeMagicGraph, fromRel_adj, girthFiveArc, mod5Fin]
  constructor
  · exact And.right
  · intro h
    refine ⟨fun heq ↦ ?_, h⟩
    subst heq
    rcases h with ⟨hc, -⟩ | ⟨hc, -⟩ <;> exact c5Arc_irrefl _ hc

private lemma c5_no_triangle (a b c : Fin 5) :
    ¬ ((c5Arc a b ∨ c5Arc b a) ∧ (c5Arc b c ∨ c5Arc c b) ∧ (c5Arc c a ∨ c5Arc a c)) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma not_cliqueFree_three_of_triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w) : ¬ G.CliqueFree 3 := by
  classical
  refine fun hcf ↦ hcf {u, v, w} ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | exact huv | exact huv.symm
            | exact hvw | exact hvw.symm | exact huw | exact huw.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hvw.ne
    · simp [huv.ne, huw.ne]

private lemma girthFive_cliqueFree_three (n : ℕ) :
    (girthFiveSuperEdgeMagicGraph n).CliqueFree 3 := by
  by_contra hnot
  obtain ⟨t, ht⟩ := by simpa [SimpleGraph.CliqueFree] using hnot
  classical
  obtain ⟨u, v, w, huv_ne, huw_ne, hvw_ne, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
  have huv : (girthFiveSuperEdgeMagicGraph n).Adj u v := ht.isClique (by simp) (by simp) huv_ne
  have hvw : (girthFiveSuperEdgeMagicGraph n).Adj v w := ht.isClique (by simp) (by simp) hvw_ne
  have hwu : (girthFiveSuperEdgeMagicGraph n).Adj w u :=
    ht.isClique (by simp) (by simp) huw_ne.symm
  rw [girthFiveAdj_iff] at huv hvw hwu
  exact c5_no_triangle (mod5Fin u) (mod5Fin v) (mod5Fin w)
    ⟨huv.imp And.left And.left, hvw.imp And.left And.left, hwu.imp And.left And.left⟩

private lemma c5_four_cycle_mod (r₀ r₁ r₂ r₃ : Fin 5) :
    (c5Arc r₀ r₁ ∨ c5Arc r₁ r₀) →
    (c5Arc r₁ r₂ ∨ c5Arc r₂ r₁) →
    (c5Arc r₂ r₃ ∨ c5Arc r₃ r₂) →
    (c5Arc r₃ r₀ ∨ c5Arc r₀ r₃) →
    r₀ = r₂ ∨ r₁ = r₃ := by
  fin_cases r₀ <;> fin_cases r₁ <;> fin_cases r₂ <;> fin_cases r₃ <;> decide

private lemma girthFive_share_two_false {d : ℕ} (hd : 2 ≤ d)
    {x₁ x₂ y₁ y₂ : Fin (10 * d + 5)}
    (hry : mod5Fin y₁ = mod5Fin y₂) (hxx : x₁ ≠ x₂) (hyy : y₁ ≠ y₂)
    (a11 : girthFiveArc d x₁ y₁ ∨ girthFiveArc d y₁ x₁)
    (a12 : girthFiveArc d x₁ y₂ ∨ girthFiveArc d y₂ x₁)
    (a21 : girthFiveArc d x₂ y₁ ∨ girthFiveArc d y₁ x₂)
    (a22 : girthFiveArc d x₂ y₂ ∨ girthFiveArc d y₂ x₂) : False := by
  have eq_of_rq : ∀ {a b : Fin (10 * d + 5)}, mod5Fin a = mod5Fin b →
      a.val / 5 = b.val / 5 → a = b := by
    intro a b hr hq
    have hr' : a.val % 5 = b.val % 5 := congrArg Fin.val hr
    exact Fin.ext (by omega)
  have hqy_ne : y₁.val / 5 ≠ y₂.val / 5 := fun hq ↦ hyy (eq_of_rq hry hq)
  rcases a11 with ⟨c11, t11⟩ | ⟨c11, t11⟩
  · have a12' : treeArc d (x₁.val / 5) (y₂.val / 5) := by
      rcases a12 with ⟨_, t⟩ | ⟨c, _⟩
      · exact t
      · rw [← hry] at c; exact (c5Arc_asymm c11 c).elim
    rcases a21 with ⟨c21, t21⟩ | ⟨c21, t21⟩
    · have hrx : mod5Fin x₁ = mod5Fin x₂ := c5Arc_in_unique c11 c21
      have a22' : treeArc d (x₂.val / 5) (y₂.val / 5) := by
        rcases a22 with ⟨_, t⟩ | ⟨c, _⟩
        · exact t
        · rw [← hrx, ← hry] at c; exact (c5Arc_asymm c11 c).elim
      exact treeArc_no_four_cycle hd (fun hq ↦ hxx (eq_of_rq hrx hq)) hqy_ne t11 a12' t21 a22'
    · have a22' : treeArc d (y₂.val / 5) (x₂.val / 5) := by
        rcases a22 with ⟨c, _⟩ | ⟨_, t⟩
        · rw [← hry] at c; exact (c5Arc_asymm c21 c).elim
        · exact t
      rcases lt_or_gt_of_ne hqy_ne with hlt | hgt
      · have hout := treeArc_out_diff hd t11 a12' hlt
        have hin := treeArc_in_diff hd t21 a22' hlt
        omega
      · have hout := treeArc_out_diff hd a12' t11 hgt
        have hin := treeArc_in_diff hd a22' t21 hgt
        omega
  · have a12' : treeArc d (y₂.val / 5) (x₁.val / 5) := by
      rcases a12 with ⟨c, _⟩ | ⟨_, t⟩
      · rw [← hry] at c; exact (c5Arc_asymm c11 c).elim
      · exact t
    rcases a21 with ⟨c21, t21⟩ | ⟨c21, t21⟩
    · have a22' : treeArc d (x₂.val / 5) (y₂.val / 5) := by
        rcases a22 with ⟨_, t⟩ | ⟨c, _⟩
        · exact t
        · rw [← hry] at c; exact (c5Arc_asymm c21 c).elim
      rcases lt_or_gt_of_ne hqy_ne with hlt | hgt
      · have hout := treeArc_out_diff hd t21 a22' hlt
        have hin := treeArc_in_diff hd t11 a12' hlt
        omega
      · have hout := treeArc_out_diff hd a22' t21 hgt
        have hin := treeArc_in_diff hd a12' t11 hgt
        omega
    · have hrx : mod5Fin x₁ = mod5Fin x₂ := c5Arc_out_unique c11 c21
      have a22' : treeArc d (y₂.val / 5) (x₂.val / 5) := by
        rcases a22 with ⟨c, _⟩ | ⟨_, t⟩
        · rw [← hrx, ← hry] at c; exact (c5Arc_asymm c11 c).elim
        · exact t
      exact treeArc_no_four_cycle hd hqy_ne (fun hq ↦ hxx (eq_of_rq hrx hq)) t11 t21 a12' a22'

private lemma girthFive_no_four_cycle_aux {n : ℕ}
    {v₀ v₁ v₂ v₃ : Fin (10 * (n + 2) + 5)}
    (h02 : v₀ ≠ v₂) (h13 : v₁ ≠ v₃)
    (e01 : (girthFiveSuperEdgeMagicGraph n).Adj v₀ v₁)
    (e12 : (girthFiveSuperEdgeMagicGraph n).Adj v₁ v₂)
    (e23 : (girthFiveSuperEdgeMagicGraph n).Adj v₂ v₃)
    (e30 : (girthFiveSuperEdgeMagicGraph n).Adj v₃ v₀) : False := by
  rw [girthFiveAdj_iff] at e01 e12 e23 e30
  have hmod := c5_four_cycle_mod (mod5Fin v₀) (mod5Fin v₁) (mod5Fin v₂) (mod5Fin v₃)
    (e01.imp And.left And.left) (e12.imp And.left And.left)
    (e23.imp And.left And.left) (e30.imp And.left And.left)
  rcases hmod with hr02 | hr13
  · exact girthFive_share_two_false (by omega) hr02 h13 h02
      e01.symm e12 e30 e23.symm
  · exact girthFive_share_two_false (by omega) hr13 h02 h13
      e01 e30.symm e12.symm e23

private lemma girthFive_egirth_eq_five (n : ℕ) :
    (girthFiveSuperEdgeMagicGraph n).egirth = 5 := by
  let G := girthFiveSuperEdgeMagicGraph n
  refine le_antisymm ?_ ?_
  · let v0 : Fin (10 * (n + 2) + 5) := ⟨0, by omega⟩
    let v2 : Fin (10 * (n + 2) + 5) := ⟨2, by omega⟩
    let v4 : Fin (10 * (n + 2) + 5) := ⟨4, by omega⟩
    let v1 : Fin (10 * (n + 2) + 5) := ⟨1, by omega⟩
    let v3 : Fin (10 * (n + 2) + 5) := ⟨3, by omega⟩
    have ht00 : treeArc (n + 2) 0 0 := Or.inl ⟨rfl, by omega⟩
    have e02 : G.Adj v0 v2 := girthFiveAdj_iff.mpr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩,
      by simpa [v0, v2] using ht00⟩)
    have e24 : G.Adj v2 v4 := girthFiveAdj_iff.mpr (Or.inl ⟨Or.inr (Or.inl ⟨rfl, rfl⟩),
      by simpa [v2, v4] using ht00⟩)
    have e41 : G.Adj v4 v1 :=
      girthFiveAdj_iff.mpr (Or.inl ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
        by simpa [v4, v1] using ht00⟩)
    have e13 : G.Adj v1 v3 :=
      girthFiveAdj_iff.mpr (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
        by simpa [v1, v3] using ht00⟩)
    have e30 : G.Adj v3 v0 :=
      girthFiveAdj_iff.mpr (Or.inl ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))),
        by simpa [v3, v0] using ht00⟩)
    let w : G.Walk v0 v0 := .cons e02 (.cons e24 (.cons e41 (.cons e13 (.cons e30 .nil))))
    have hpath :
        (Walk.cons e24 (Walk.cons e41 (Walk.cons e13 (Walk.cons e30 Walk.nil)))).IsPath :=
      Walk.IsPath.mk' (by
        simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons]
        refine ⟨?_, ?_, ?_, ?_, List.not_mem_nil, List.nodup_nil⟩
        · rintro (h | h | h | h | h) <;>
            first
              | exact absurd (congrArg Fin.val h) (by simp [v0, v1, v2, v3, v4])
              | nomatch h
        · rintro (h | h | h | h) <;>
            first | exact absurd (congrArg Fin.val h) (by simp [v0, v1, v3, v4]) | nomatch h
        · rintro (h | h | h) <;>
            first | exact absurd (congrArg Fin.val h) (by simp [v0, v1, v3]) | nomatch h
        · rintro (h | h) <;>
            first | exact absurd (congrArg Fin.val h) (by simp [v0, v3]) | nomatch h)
    have hed : w.edges.Nodup := by
      dsimp [w]
      refine List.nodup_cons.mpr ⟨?_, hpath.edges_nodup⟩
      simp only [List.mem_cons, Sym2.eq_iff]
      rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩) |
          (⟨h, _⟩ | ⟨_, h⟩) | h) <;>
        first | exact absurd (congrArg Fin.val h) (by simp [v0, v1, v2, v3, v4]) | nomatch h
    exact Walk.IsCycle.egirth_le_length ⟨⟨⟨hed⟩, by simp [w]⟩, hpath.support_nodup⟩
  · rw [le_egirth]
    intro a w hw
    have h3 : 3 ≤ w.length := hw.three_le_length
    by_contra! hlt
    have hlen : w.length < 5 := by exact_mod_cast hlt
    have hlen34 : w.length = 3 ∨ w.length = 4 := by omega
    rcases hlen34 with h3' | h4'
    · rcases w with _ | @⟨_, b, _, e1, w1⟩
      · simp at h3'
      rcases w1 with _ | @⟨_, c, _, e2, w2⟩
      · simp at h3'
      rcases w2 with _ | @⟨_, d, _, e3, w3⟩
      · simp at h3'
      rcases w3 with _ | _
      · exact not_cliqueFree_three_of_triangle e1 e2 e3.symm (girthFive_cliqueFree_three n)
      · simp at h3'
    · have hnd : w.support.tail.Nodup := hw.support_nodup
      rcases w with _ | @⟨_, b, _, e1, w1⟩
      · simp at h4'
      rcases w1 with _ | @⟨_, c, _, e2, w2⟩
      · simp at h4'
      rcases w2 with _ | @⟨_, d, _, e3, w3⟩
      · simp at h4'
      rcases w3 with _ | @⟨_, e, _, e4, w4⟩
      · simp at h4'
      rcases w4 with _ | _
      · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
          List.mem_cons] at hnd
        have hbd : b ≠ d := fun h ↦ hnd.1 (Or.inr (Or.inl h))
        have hca : c ≠ a := fun h ↦ hnd.2.1 (Or.inr (Or.inl h))
        exact girthFive_no_four_cycle_aux hca.symm hbd e1 e2 e3 e4
      · simp at h4'

private lemma c5Arc_exists_of_mod (r : Fin 5) :
    ∃ ab : Fin 5 × Fin 5, c5Arc ab.1 ab.2 ∧ (ab.1.val + ab.2.val + 2) % 5 = r.val := by
  fin_cases r
  · exact ⟨(3, 0), by decide⟩
  · exact ⟨(1, 3), by decide⟩
  · exact ⟨(4, 1), by decide⟩
  · exact ⟨(2, 4), by decide⟩
  · exact ⟨(0, 2), by decide⟩

private lemma c5Arc_unique_mod {a₁ b₁ a₂ b₂ : Fin 5}
    (h1 : c5Arc a₁ b₁) (h2 : c5Arc a₂ b₂)
    (hm : (a₁.val + b₁.val + 2) % 5 = (a₂.val + b₂.val + 2) % 5) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    revert h1 h2 hm <;> decide

private lemma c5Arc_sum_bounds {a b : Fin 5} (hc : c5Arc a b) :
    4 ≤ a.val + b.val + 2 ∧ a.val + b.val + 2 ≤ 8 := by
  fin_cases a <;> fin_cases b <;> revert hc <;> decide

private lemma girthFiveArc_unique_sum {n : ℕ}
    {u₁ v₁ u₂ v₂ : Fin (10 * (n + 2) + 5)}
    (h1 : girthFiveArc (n + 2) u₁ v₁) (h2 : girthFiveArc (n + 2) u₂ v₂)
    (hsum : (u₁.val + 1) + (v₁.val + 1) = (u₂.val + 1) + (v₂.val + 1)) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hmod : ((mod5Fin u₁).val + (mod5Fin v₁).val + 2) % 5 =
      ((mod5Fin u₂).val + (mod5Fin v₂).val + 2) % 5 := by
    dsimp [mod5Fin]; omega
  obtain ⟨ha, hb⟩ := c5Arc_unique_mod h1.1 h2.1 hmod
  have ha' : u₁.val % 5 = u₂.val % 5 := congrArg Fin.val ha
  have hb' : v₁.val % 5 = v₂.val % 5 := congrArg Fin.val hb
  have hqsum : u₁.val / 5 + v₁.val / 5 = u₂.val / 5 + v₂.val / 5 := by omega
  obtain ⟨ht1, ht2⟩ := treeArc_unique_pair (by omega) h1.2 h2.2 hqsum
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private lemma girthFiveArc_exists_of_sum {n s : ℕ}
    (hs1 : 4 ≤ s) (hs2 : s ≤ 2 * (10 * (n + 2) + 5) - 2) :
    ∃ uv : Fin (10 * (n + 2) + 5) × Fin (10 * (n + 2) + 5),
      girthFiveArc (n + 2) uv.1 uv.2 ∧ (uv.1.val + 1) + (uv.2.val + 1) = s := by
  let d := n + 2
  have hd : 2 ≤ d := by omega
  obtain ⟨⟨a, b⟩, hc_ab, hmod_ab⟩ :=
    c5Arc_exists_of_mod ⟨s % 5, Nat.mod_lt _ (by decide)⟩
  dsimp at hc_ab hmod_ab
  obtain ⟨hlo_ab, hhi_ab⟩ := c5Arc_sum_bounds hc_ab
  have hab_le_s : a.val + b.val + 2 ≤ s := by omega
  let qsum := (s - (a.val + b.val + 2)) / 5
  have hqsum_eq : 5 * qsum + (a.val + b.val + 2) = s := by
    dsimp [qsum]; omega
  have hqsum_le : qsum ≤ 4 * d := by omega
  obtain ⟨⟨t₁, t₂⟩, ht_12, ht_sum⟩ := treeArc_exists_of_sum hd hqsum_le
  dsimp at ht_12 ht_sum
  obtain ⟨ht1_lt, ht2_lt⟩ := treeArc_lt hd ht_12
  have ha_lt := a.isLt; have hb_lt := b.isLt
  let u : Fin (10 * d + 5) := ⟨5 * t₁ + a.val, by omega⟩
  let v : Fin (10 * d + 5) := ⟨5 * t₂ + b.val, by omega⟩
  have hu_mod : mod5Fin u = a := Fin.ext (by dsimp [mod5Fin, u]; omega)
  have hv_mod : mod5Fin v = b := Fin.ext (by dsimp [mod5Fin, v]; omega)
  have hu_div : u.val / 5 = t₁ := by dsimp [u]; omega
  have hv_div : v.val / 5 = t₂ := by dsimp [v]; omega
  refine ⟨(u, v), ⟨?_, ?_⟩, ?_⟩
  · rwa [hu_mod, hv_mod]
  · rwa [hu_div, hv_div]
  · change (5 * t₁ + a.val + 1) + (5 * t₂ + b.val + 1) = s
    omega

/-- **Infinite family of girth-$5$ super edge-magic graphs of size $2|V(G)| - 5$**: for every
`n : ℕ`, `girthFiveSuperEdgeMagicGraph n` is a super edge-magic simple graph of order
`10 * (n + 2) + 5` (strictly increasing in `n`), size `2 |V(G)| - 5`, and girth `5`. -/
theorem infinite_family_girth_five_size_two_mul_sub_five :
    StrictMono (fun n ↦ Fintype.card (Fin (10 * (n + 2) + 5))) ∧
    ∀ n : ℕ,
      (girthFiveSuperEdgeMagicGraph n).IsSuperEdgeMagic ∧
      (girthFiveSuperEdgeMagicGraph n).edgeSet.ncard =
        2 * Fintype.card (Fin (10 * (n + 2) + 5)) - 5 ∧
      (girthFiveSuperEdgeMagicGraph n).girth = 5 ∧
      (girthFiveSuperEdgeMagicGraph n).egirth = 5 := by
  refine ⟨fun a b hab ↦ by simp only [Fintype.card_fin]; omega, fun n ↦ ?_⟩
  let p := 10 * (n + 2) + 5
  let G := girthFiveSuperEdgeMagicGraph n
  let v0 : Fin p → ℕ := fun u ↦ u.val + 1
  have hv0 : Set.BijOn v0 Set.univ (Set.Icc 1 (Fintype.card (Fin p))) := by
    refine ⟨fun u _ ↦ ⟨by dsimp [v0]; omega, by rw [Fintype.card_fin]; dsimp [v0]; omega⟩,
      fun u _ w _ h ↦ Fin.ext (by dsimp [v0] at h; omega), fun y hy ↦ ?_⟩
    rw [Fintype.card_fin, Set.mem_Icc] at hy
    exact ⟨⟨y - 1, by omega⟩, trivial, by dsimp [v0]; omega⟩
  have hsums_eq : G.inducedEdgeSums v0 = Set.Icc 4 (2 * p - 2) := by
    ext s; simp only [mem_inducedEdgeSums_iff, Set.mem_Icc]
    constructor
    · rintro ⟨u, w, huw, rfl⟩
      rw [girthFiveAdj_iff] at huw
      rcases huw with ⟨hc, ht⟩ | ⟨hc, ht⟩
      · obtain ⟨h1, h2⟩ := treeArc_lt (by omega) ht
        obtain ⟨c1, c2⟩ := c5Arc_sum_bounds hc
        have hc1 : u.val % 5 = (mod5Fin u).val := rfl
        have hc2 : w.val % 5 = (mod5Fin w).val := rfl
        dsimp [v0, p]; omega
      · obtain ⟨h1, h2⟩ := treeArc_lt (by omega) ht
        obtain ⟨c1, c2⟩ := c5Arc_sum_bounds hc
        have hc1 : w.val % 5 = (mod5Fin w).val := rfl
        have hc2 : u.val % 5 = (mod5Fin u).val := rfl
        dsimp [v0, p]; omega
    · rintro ⟨hs1, hs2⟩
      obtain ⟨⟨u, w⟩, harc, hsum⟩ := girthFiveArc_exists_of_sum hs1 hs2
      exact ⟨u, w, girthFiveAdj_iff.mpr (Or.inl harc), hsum⟩
  have hq : G.edgeSet.ncard = 2 * p - 5 := by
    let edgeSum : G.edgeSet → ℕ := fun e ↦
      Sym2.lift ⟨fun u w ↦ v0 u + v0 w, fun _ _ ↦ Nat.add_comm _ _⟩ e.1
    have hbij : Set.BijOn edgeSum Set.univ (Set.Icc 4 (2 * p - 2)) := by
      refine ⟨fun ⟨e, he⟩ _ ↦ ?_, fun ⟨e₁, h₁⟩ _ ⟨e₂, h₂⟩ _ heq ↦ ?_, fun s hs ↦ ?_⟩
      · induction e using Sym2.ind with | _ u w =>
          rw [← hsums_eq, G.mem_inducedEdgeSums_iff]
          exact ⟨u, w, he, rfl⟩
      · apply Subtype.ext
        induction e₁ using Sym2.ind with | _ u₁ w₁ =>
          induction e₂ using Sym2.ind with | _ u₂ w₂ =>
            change s(u₁, w₁) = s(u₂, w₂)
            have a1 := girthFiveAdj_iff.mp h₁
            have a2 := girthFiveAdj_iff.mp h₂
            have heq' : (u₁.val + 1) + (w₁.val + 1) = (u₂.val + 1) + (w₂.val + 1) := heq
            rcases a1 with c1 | c1 <;> rcases a2 with c2 | c2
            · obtain ⟨rfl, rfl⟩ := girthFiveArc_unique_sum c1 c2 heq'
              rfl
            · obtain ⟨rfl, rfl⟩ := girthFiveArc_unique_sum c1 c2
                (heq'.trans (Nat.add_comm _ _))
              exact Sym2.eq_swap
            · obtain ⟨rfl, rfl⟩ := girthFiveArc_unique_sum c1 c2
                ((Nat.add_comm _ _).trans heq')
              exact Sym2.eq_swap
            · obtain ⟨rfl, rfl⟩ := girthFiveArc_unique_sum c1 c2
                ((Nat.add_comm _ _).trans (heq'.trans (Nat.add_comm _ _)))
              rfl
      · rw [← hsums_eq, G.mem_inducedEdgeSums_iff] at hs
        obtain ⟨u, w, huw, rfl⟩ := hs
        exact ⟨⟨s(u, w), huw⟩, trivial, rfl⟩
    have hc := hbij.injOn.ncard_image
    have hicc : (Set.Icc 4 (2 * p - 2)).ncard = 2 * p - 5 := by
      rw [Set.ncard_Icc_nat]; omega
    rw [hbij.image_eq, hicc, Set.ncard_univ, Nat.card_coe_set_eq] at hc
    exact hc.symm
  have hne : G.edgeSet.Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _), hq]; omega
  have hsem : G.IsSuperEdgeMagic := by
    refine (G.isSuperEdgeMagic_iff_exists_consecutive hne).mpr ⟨v0, 4, hv0, ?_⟩
    rw [hq, hsums_eq]; congr 1; omega
  have heg : G.egirth = 5 := girthFive_egirth_eq_five n
  have hg : G.girth = 5 := by simp [SimpleGraph.girth, heg]
  exact ⟨hsem, by rw [Fintype.card_fin]; exact hq, hg, heg⟩

end Papers.arxiv_2306_15986
