module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiao Ju, Shenwei Huang, "Near Optimal
   Colourability on Hereditary Graph Families", arXiv:2303.18003,
   https://arxiv.org/abs/2303.18003, DOI: https://doi.org/10.1016/j.tcs.2024.114465. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_18003.C5Decomposition

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.ZMod.Basic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# `(2K₂, gem)`-Free Graphs with an Induced `6`-Antihole (`arXiv:2303.18003`)

Helper structural decomposition and `max(3, ω(G))`-colourability for finite `(2K₂, gem)`-free
graphs containing an induced `6`-antihole `(cycleGraph 6)ᶜ`, used in the proof of
Brause–Randerath–Schiermeyer–Vumar's theorem (Theorem 6, `\label{thm:2k2gem}` in
`main.tex`, line 235).

## Main declarations

- `colorable_of_compl_cycleSix`

## Source correspondence

All references are to `main.tex` (`arXiv:2303.18003v2`):
- Theorem 6 (`\label{thm:2k2gem}`, line 235, cited from Brause–Randerath–Schiermeyer–Vumar 2019):
  `colorable_of_compl_cycleSix` handles the `6`-antihole branch of the induction.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_18003

open SimpleGraph

section TwoK2GemAntihole

variable {V : Type*} {G : SimpleGraph V}

private def q6Z (q6 : (cycleGraph 6)ᶜ ↪g G) (j : ZMod 6) : V := q6 ⟨j.val, j.val_lt⟩

private def q6Adj (a b : ZMod 6) : Bool :=
  decide ((cycleGraph 6)ᶜ.Adj ⟨a.val, a.val_lt⟩ ⟨b.val, b.val_lt⟩)

private lemma q6Z_adj_iff (q6 : (cycleGraph 6)ᶜ ↪g G) (a b : ZMod 6) :
    G.Adj (q6Z q6 a) (q6Z q6 b) ↔ q6Adj a b = true := by
  simp [q6Z, q6Adj, q6.map_adj_iff]

private lemma zmod6_adj_add_two (a : ZMod 6) : q6Adj a (a + 2) = true := by revert a; decide

private lemma zmod6_b6_indep_arith (a : ZMod 6) :
    ¬ (a + 1 = a + 3 - 1 ∨ a + 1 = a + 3 ∨ a + 1 = a + 3 + 1) ∧
    ¬ (a + 5 = a + 3 - 1 ∨ a + 5 = a + 3 ∨ a + 5 = a + 3 + 1) ∧
    q6Adj (a + 1) (a + 5) = true := by revert a; decide

private lemma zmod6_b6_ne_a (a : ZMod 6) :
    ¬ (a = a + 3 - 1 ∨ a = a + 3 ∨ a = a + 3 + 1) := by revert a; decide

private lemma zmod6_b6_q_miss (a j : ZMod 6)
    (h : j = a + 3 - 1 ∨ j = a + 3 ∨ j = a + 3 + 1) :
    q6Adj j a = true ∨ q6Adj j (a + 2) = true := by revert a j; decide

private lemma zmod6_i6_partA_cases (a i : ZMod 6)
    (h1 : ¬ (a = i ∨ a = i + 1)) (h2 : ¬ (a + 2 = i ∨ a + 2 = i + 1)) :
    i = a + 3 ∨ i = a + 4 := by revert a i; decide

private lemma zmod6_i6_partB_case (a i : ZMod 6)
    (h1 : ¬ (a = i - 1 ∨ a = i ∨ a = i + 1))
    (h2 : ¬ (a + 2 = i - 1 ∨ a + 2 = i ∨ a + 2 = i + 1)) :
    i = a + 4 := by revert a i; decide

private lemma zmod6_i6_partD_case (a i : ZMod 6)
    (h1 : ¬ (a ≠ i ∧ a ≠ i + 2)) (h2 : ¬ (a + 2 ≠ i ∧ a + 2 ≠ i + 2)) :
    i = a := by revert a i; decide

private lemma zmod6_i6_partJ_false (a : ZMod 6) (k : Fin 3)
    (h1 : ¬ (a ≠ (2 * k.val : ZMod 6) ∧ a ≠ (2 * k.val + 3 : ZMod 6)))
    (h2 : ¬ (a + 2 ≠ (2 * k.val : ZMod 6) ∧ a + 2 ≠ (2 * k.val + 3 : ZMod 6))) :
    False := by revert a k; decide

private lemma zmod6_k6_a3_nadj (a : ZMod 6) :
    ¬ (a + 1 = a + 3 ∨ a + 1 = a + 3 + 1) ∧ ¬ (a + 5 = a + 3 ∨ a + 5 = a + 3 + 1) := by
  revert a; decide

private lemma zmod6_k6_a4_gem_arith (a : ZMod 6) :
    (a + 2 = a + 3 - 1 ∨ a + 2 = a + 3 ∨ a + 2 = a + 3 + 1) ∧
    q6Adj (a + 2) a = true ∧
    ¬ (a + 2 = a + 4 ∨ a + 2 = a + 4 + 1) ∧
    ¬ (a = a + 4 ∨ a = a + 4 + 1) ∧
    ¬ (a = a + 3 - 1 ∨ a = a + 3 ∨ a = a + 3 + 1) ∧
    (a + 4 = a + 4 ∨ a + 4 = a + 4 + 1) ∧
    (a + 4 = a + 3 - 1 ∨ a + 4 = a + 3 ∨ a + 4 = a + 3 + 1) ∧
    q6Adj (a + 4) (a + 2) = true ∧ q6Adj (a + 4) a = true := by revert a; decide

private lemma zmod6_k6_b4_gem_arith (a : ZMod 6) :
    ¬ (a + 2 = a + 4 - 1 ∨ a + 2 = a + 4 ∨ a + 2 = a + 4 + 1) ∧
    ¬ (a = a + 4 - 1 ∨ a = a + 4 ∨ a = a + 4 + 1) ∧
    (a + 4 = a + 4 - 1 ∨ a + 4 = a + 4 ∨ a + 4 = a + 4 + 1) := by revert a; decide

private lemma zmod6_k6_d0_gem_arith (a : ZMod 6) :
    (a + 1 ≠ a ∧ a + 1 ≠ a + 2) ∧
    (a + 2 = a + 3 - 1 ∨ a + 2 = a + 3 ∨ a + 2 = a + 3 + 1) ∧
    ¬ (a + 1 = a + 3 - 1 ∨ a + 1 = a + 3 ∨ a + 1 = a + 3 + 1) ∧
    q6Adj (a + 1) (a + 2) = false ∧
    ¬ (a + 2 ≠ a ∧ a + 2 ≠ a + 2) ∧
    q6Adj (a + 4) (a + 1) = true ∧
    (a + 4 ≠ a ∧ a + 4 ≠ a + 2) ∧
    (a + 4 = a + 3 - 1 ∨ a + 4 = a + 3 ∨ a + 4 = a + 3 + 1) ∧
    q6Adj (a + 4) (a + 2) = true := by revert a; decide

private lemma zmod6_d6_comp_cases (i j : ZMod 6) (hij : i ≠ j) :
    j = i + 1 ∨ j = i - 1 ∨ j = i + 3 ∨ j = i + 2 ∨ j = i - 2 := by
  revert i j; decide

private lemma zmod6_d6_2k2_arith (i : ZMod 6) :
    ((i + 1 ≠ i ∧ i + 1 ≠ i + 2) ∧ ¬ (i + 1 ≠ i + 1 ∧ i + 1 ≠ i + 1 + 2) ∧
      ¬ (i + 2 ≠ i ∧ i + 2 ≠ i + 2) ∧ (i + 2 ≠ i + 1 ∧ i + 2 ≠ i + 1 + 2) ∧
      q6Adj (i + 1) (i + 2) = false) ∧
    ((i - 1 ≠ i ∧ i - 1 ≠ i + 2) ∧ ¬ (i - 1 ≠ i - 1 ∧ i - 1 ≠ i - 1 + 2) ∧
      ¬ (i ≠ i ∧ i ≠ i + 2) ∧ (i ≠ i - 1 ∧ i ≠ i - 1 + 2) ∧
      q6Adj (i - 1) i = false) ∧
    ((i + 3 ≠ i ∧ i + 3 ≠ i + 2) ∧ ¬ (i + 3 ≠ i + 3 ∧ i + 3 ≠ i + 3 + 2) ∧
      ¬ (i + 2 ≠ i ∧ i + 2 ≠ i + 2) ∧ (i + 2 ≠ i + 3 ∧ i + 2 ≠ i + 3 + 2) ∧
      q6Adj (i + 3) (i + 2) = false) := by revert i; decide

private lemma zmod6_d6_gem_arith (i : ZMod 6) :
    (i ≠ i + 2 ∧ i ≠ i + 2 + 2) ∧ ¬ (i ≠ i ∧ i ≠ i + 2) ∧
    (i - 1 ≠ i ∧ i - 1 ≠ i + 2) ∧ (i - 1 ≠ i + 2 ∧ i - 1 ≠ i + 2 + 2) ∧
    (i + 3 ≠ i ∧ i + 3 ≠ i + 2) ∧ (i + 3 ≠ i + 2 ∧ i + 3 ≠ i + 2 + 2) ∧
    q6Adj i (i - 1) = false ∧ q6Adj (i + 3) i = true ∧ q6Adj (i + 3) (i - 1) = true := by
  revert i; decide

private lemma zmod6_triple_ne (i : ZMod 6) :
    i + 1 ≠ i + 3 ∧ i + 1 ≠ i + 5 ∧ i + 3 ≠ i + 5 := by revert i; decide

private lemma zmod6_triple_nadj_i (i : ZMod 6) :
    ((i + 1 ≠ i ∧ i + 1 ≠ i + 2) ∧ (i + 3 ≠ i ∧ i + 3 ≠ i + 2) ∧ (i + 5 ≠ i ∧ i + 5 ≠ i + 2)) ∧
      q6Adj (i + 1) (i + 3) = true ∧ q6Adj (i + 1) (i + 5) = true ∧
      q6Adj (i + 3) (i + 5) = true := by revert i; decide

private lemma zmod5_b_consec_arith (i : ZMod 5) :
    (i - 1 = i + 1 ∨ i - 1 = i + 1 - 2 ∨ i - 1 = i + 1 + 2) ∧
      (i + 2 = i ∨ i + 2 = i - 2 ∨ i + 2 = i + 2) ∧
      ¬ (i - 1 = i ∨ i - 1 = i - 2 ∨ i - 1 = i + 2) ∧
      ¬ (i - 1 = i + 2 + 1 ∨ i - 1 = i + 2 - 1) ∧
      ¬ (i + 2 = i + 1 ∨ i + 2 = i + 1 - 2 ∨ i + 2 = i + 1 + 2) ∧
      (i - 2 = i - 1 + 1 ∨ i - 2 = i - 1 - 1) ∧
      (i - 2 = i + 1 ∨ i - 2 = i + 1 - 2 ∨ i - 2 = i + 1 + 2) ∧
      (i - 2 = i ∨ i - 2 = i - 2 ∨ i - 2 = i + 2) ∧
      (i - 2 = i + 2 + 1 ∨ i - 2 = i + 2 - 1) := by revert i; decide

private lemma zmod5_b_of_ne_pm1 (i₀ j : ZMod 5) (h1 : j ≠ i₀ + 1) (h4 : j ≠ i₀ - 1) :
    i₀ = j ∨ i₀ = j - 2 ∨ i₀ = j + 2 := by revert i₀ j; decide

private lemma zmod5_shift_pos (i₀ : ZMod 5) :
    (1 : ZMod 5) + i₀ = i₀ + 1 ∧ (3 : ZMod 5) + i₀ = i₀ - 2 ∧ (4 : ZMod 5) + i₀ = i₀ - 1 := by
  revert i₀; decide

private lemma zmod5_shift_neg (i₀ : ZMod 5) :
    -(1 : ZMod 5) + i₀ = i₀ - 1 ∧ -(3 : ZMod 5) + i₀ = i₀ + 2 ∧ -(4 : ZMod 5) + i₀ = i₀ + 1 := by
  revert i₀; decide

private lemma zmod6_fiber_bool_cases (b₀ b₁ b₂ b₃ b₄ b₅ : Bool) :
    let g : ZMod 6 → Bool := ![b₀, b₁, b₂, b₃, b₄, b₅] ∘ fun j : ZMod 6 ↦ ⟨j.val, j.val_lt⟩
    (∃ a c d : ZMod 6, g a = true ∧ g c = false ∧ g d = false ∧
      q6Adj c d = true ∧ q6Adj a c = false ∧ q6Adj a d = false) ∨
    (∃ c₀ c₁ c₂ c₃ : ZMod 6, g c₀ = true ∧ g c₁ = true ∧ g c₂ = true ∧ g c₃ = true ∧
      q6Adj c₀ c₁ = true ∧ q6Adj c₁ c₂ = true ∧ q6Adj c₂ c₃ = true ∧
      q6Adj c₀ c₂ = false ∧ q6Adj c₀ c₃ = false ∧ q6Adj c₁ c₃ = false) ∨
    (∀ j : ZMod 6, g j = false) ∨
    (∃ i : ZMod 6,
      (∀ j : ZMod 6, g j = decide (j = i ∨ j = i + 1)) ∨
      (∀ j : ZMod 6, g j = decide (j = i - 1 ∨ j = i ∨ j = i + 1)) ∨
      (∀ j : ZMod 6, g j = decide (j ≠ i ∧ j ≠ i + 2))) ∨
    (∃ k : Fin 3, ∀ j : ZMod 6,
      g j = decide (j ≠ (2 * k.val : ZMod 6) ∧ j ≠ (2 * k.val + 3 : ZMod 6))) := by
  revert b₀ b₁ b₂ b₃ b₄ b₅; decide

private lemma zmod6_d6_no3_triangle_arith :
    ((0 : ZMod 6) ≠ 1 ∧ (0 : ZMod 6) ≠ 1 + 2) ∧
    ((0 : ZMod 6) ≠ 3 ∧ (0 : ZMod 6) ≠ 3 + 2) ∧
    ((0 : ZMod 6) ≠ 5 ∧ (0 : ZMod 6) ≠ 5 + 2) ∧
    ((2 : ZMod 6) ≠ 1 ∧ (2 : ZMod 6) ≠ 1 + 2) ∧
    ((2 : ZMod 6) ≠ 3 ∧ (2 : ZMod 6) ≠ 3 + 2) ∧
    ((2 : ZMod 6) ≠ 5 ∧ (2 : ZMod 6) ≠ 5 + 2) ∧
    ((4 : ZMod 6) ≠ 1 ∧ (4 : ZMod 6) ≠ 1 + 2) ∧
    ((4 : ZMod 6) ≠ 3 ∧ (4 : ZMod 6) ≠ 3 + 2) ∧
    ((4 : ZMod 6) ≠ 5 ∧ (4 : ZMod 6) ≠ 5 + 2) ∧
    q6Adj 0 2 = true ∧ q6Adj 0 4 = true ∧ q6Adj 2 4 = true := by decide

private lemma zmod6_j6_empty_gem_arith (k : Fin 3) :
    let a : ZMod 6 := 2 * k.val
    (a + 4 ≠ a ∧ a + 4 ≠ a + 3) ∧
    (a + 5 ≠ a ∧ a + 5 ≠ a + 3) ∧
    q6Adj (a + 5) (a + 3) = true ∧
    q6Adj (a + 4) (a + 5) = false ∧
    q6Adj (a + 4) (a + 3) = false ∧
    ¬ (a + 3 ≠ a ∧ a + 3 ≠ a + 3) ∧
    q6Adj (a + 1) (a + 4) = true ∧
    (a + 1 ≠ a ∧ a + 1 ≠ a + 3) ∧
    q6Adj (a + 1) (a + 5) = true ∧
    q6Adj (a + 1) (a + 3) = true := by
  revert k; decide

/-- A finite `(2K₂, gem)`-free graph containing an induced `6`-antihole `(cycleGraph 6)ᶜ` is
`max(3, ω(G))`-colorable. -/
theorem colorable_of_compl_cycleSix [Finite V]
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph) (hgem : G.IsInducedSubgraphFree (p4JoinClique 1))
    (q6 : (cycleGraph 6)ᶜ ↪g G) : G.Colorable (max 3 G.cliqueNum) := by
  classical
  let I6 (a : ZMod 6) : Set V :=
    {x | x = q6Z q6 a ∨ (¬ G.Adj x (q6Z q6 a) ∧ ¬ G.Adj x (q6Z q6 (a + 2)))}
  let B6 (i : ZMod 6) : Set V :=
    {x ∉ Set.range q6 | ∀ j : ZMod 6, G.Adj x (q6Z q6 j) ↔ j = i - 1 ∨ j = i ∨ j = i + 1}
  let K6 (m : Fin 3) : Set V := I6 (2 * m.val) ∪ B6 (2 * m.val + 3)
  let D6 (i : ZMod 6) : Set V :=
    {x ∉ Set.range q6 | ∀ j : ZMod 6, G.Adj x (q6Z q6 j) ↔ j ≠ i ∧ j ≠ i + 2}
  let J6 (k : Fin 3) : Set V :=
    {x ∉ Set.range q6 | ∀ j : ZMod 6,
      G.Adj x (q6Z q6 j) ↔ j ≠ (2 * k.val : ZMod 6) ∧ j ≠ (2 * k.val + 3 : ZMod 6)}
  have hI6_indep (a : ZMod 6) : G.IsIndepSet (I6 a) := by
    have ha2 : G.Adj (q6Z q6 a) (q6Z q6 (a + 2)) :=
      (q6Z_adj_iff q6 a (a + 2)).mpr (zmod6_adj_add_two a)
    rintro x (rfl | ⟨hx1, hx2⟩) y (rfl | ⟨hy1, hy2⟩) hne hadj
    exacts [absurd rfl hne, hy1 hadj.symm, hx1 hadj,
      h2k2 ⟨twoK2GraphEmbedding hadj ha2 hx1 hx2 hy1 hy2⟩]
  have hD6_indep (i : ZMod 6) : G.IsIndepSet (D6 i) := by
    have ha2 : G.Adj (q6Z q6 i) (q6Z q6 (i + 2)) :=
      (q6Z_adj_iff q6 i (i + 2)).mpr (zmod6_adj_add_two i)
    intro x hx y hy _ hadj
    exact h2k2 ⟨twoK2GraphEmbedding hadj ha2
      ((hx.2 _).not.mpr (by simp)) ((hx.2 _).not.mpr (by simp))
      ((hy.2 _).not.mpr (by simp)) ((hy.2 _).not.mpr (by simp))⟩
  have zmod6_cases : ∀ i : ZMod 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  have hfib_raw {u : V} (huQ : u ∉ Set.range q6) :
      (∀ j : ZMod 6, ¬ G.Adj u (q6Z q6 j)) ∨
      (∃ i : ZMod 6, (∀ j : ZMod 6, G.Adj u (q6Z q6 j) ↔ j = i ∨ j = i + 1) ∨
        (∀ j : ZMod 6, G.Adj u (q6Z q6 j) ↔ j = i - 1 ∨ j = i ∨ j = i + 1) ∨
        u ∈ D6 i) ∨
      (∃ k : Fin 3, u ∈ J6 k) := by
    let g : ZMod 6 → Bool := fun j ↦ decide (G.Adj u (q6Z q6 j))
    have hg : g = ![g 0, g 1, g 2, g 3, g 4, g 5] ∘ fun j : ZMod 6 ↦ ⟨j.val, j.val_lt⟩ := by
      ext j; rcases zmod6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hcases := zmod6_fiber_bool_cases (g 0) (g 1) (g 2) (g 3) (g 4) (g 5)
    rw [← hg] at hcases
    rcases hcases with ⟨a, c, d, ha, hc, hd, hcd, hac, had⟩ |
      ⟨c₀, c₁, c₂, c₃, h0, h1, h2, h3, h01, h12, h23, h02, h03, h13⟩ | hzero | ⟨i, hi⟩ | ⟨k, hk⟩
    · exact absurd ⟨twoK2GraphEmbedding (of_decide_eq_true ha) ((q6Z_adj_iff q6 c d).mpr hcd)
        (of_decide_eq_false hc) (of_decide_eq_false hd)
        (by rw [q6Z_adj_iff, hac]; decide) (by rw [q6Z_adj_iff, had]; decide)⟩ h2k2
    · let p := inducedPathFourOfFour ((q6Z_adj_iff q6 c₀ c₁).mpr h01)
        ((q6Z_adj_iff q6 c₁ c₂).mpr h12) ((q6Z_adj_iff q6 c₂ c₃).mpr h23)
        (by rw [q6Z_adj_iff, h02]; decide) (by rw [q6Z_adj_iff, h03]; decide)
        (by rw [q6Z_adj_iff, h13]; decide)
      refine absurd (not_isNClique_complete_pathGraph_four hgem p (K := {u})
        ((isNClique_singleton (a := u)).mpr rfl) ?_) id
      intro k u' hu'; rw [Finset.mem_singleton] at hu'; subst hu'; fin_cases k
      exacts [(of_decide_eq_true h0).symm, (of_decide_eq_true h1).symm,
        (of_decide_eq_true h2).symm, (of_decide_eq_true h3).symm]
    · exact Or.inl fun j ↦ of_decide_eq_false (hzero j)
    · refine Or.inr (Or.inl ⟨i, ?_⟩); rcases hi with hA | hB | hD
      · exact Or.inl fun j ↦ iff_of_eq (by
          simpa only [g, decide_eq_true_eq] using congrArg (· = true) (hA j))
      · exact Or.inr (Or.inl fun j ↦ iff_of_eq (by
          simpa only [g, decide_eq_true_eq] using congrArg (· = true) (hB j)))
      · exact Or.inr (Or.inr ⟨huQ, fun j ↦ iff_of_eq (by
          simpa only [g, decide_eq_true_eq] using congrArg (· = true) (hD j))⟩)
    · exact Or.inr (Or.inr ⟨k, ⟨huQ, fun j ↦ iff_of_eq (by
        simpa only [g, decide_eq_true_eq] using congrArg (· = true) (hk j))⟩⟩)
  have hK6_indep (m : Fin 3) : G.IsIndepSet (K6 m) := by
    let a : ZMod 6 := 2 * m.val
    obtain ⟨hn1, hn5, ha15⟩ := zmod6_b6_indep_arith a
    have hadj15 : G.Adj (q6Z q6 (a + 1)) (q6Z q6 (a + 5)) :=
      (q6Z_adj_iff q6 (a + 1) (a + 5)).mpr ha15
    have hB_indep : G.IsIndepSet (B6 (a + 3)) := fun x hx y hy _ hadj ↦
      h2k2 ⟨twoK2GraphEmbedding hadj hadj15
        ((hx.2 (a + 1)).not.mpr hn1) ((hx.2 (a + 5)).not.mpr hn5)
        ((hy.2 (a + 1)).not.mpr hn1) ((hy.2 (a + 5)).not.mpr hn5)⟩
    have hcross : ∀ x ∈ I6 a, ∀ b ∈ B6 (a + 3), ¬ G.Adj x b := by
      rintro x (rfl | ⟨hxa, hxa2⟩) b hb hxb
      · exact zmod6_b6_ne_a a ((hb.2 a).mp hxb.symm)
      · have hxQ : x ∉ Set.range q6 := by
          rintro ⟨j, rfl⟩
          have hj : q6 j = q6Z q6 (j.val : ZMod 6) := by
            simp only [q6Z, ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
          rw [hj] at hxa hxa2 hxb
          rcases zmod6_b6_q_miss a (j.val : ZMod 6) ((hb.2 _).mp hxb.symm) with h1 | h2
          · exact hxa ((q6Z_adj_iff q6 _ a).mpr h1)
          · exact hxa2 ((q6Z_adj_iff q6 _ (a + 2)).mpr h2)
        rcases hfib_raw hxQ with hz | ⟨i, hA | hB | hiD⟩ | ⟨k, hkJ⟩
        · exact h2k2 ⟨twoK2GraphEmbedding hxb hadj15
            (hz (a + 1)) (hz (a + 5))
            ((hb.2 (a + 1)).not.mpr hn1) ((hb.2 (a + 5)).not.mpr hn5)⟩
        · rcases zmod6_i6_partA_cases a i ((hA a).not.mp hxa) ((hA (a + 2)).not.mp hxa2) with
            rfl | rfl
          · obtain ⟨hxn1, hxn5⟩ := zmod6_k6_a3_nadj a
            exact h2k2 ⟨twoK2GraphEmbedding hxb hadj15
              ((hA (a + 1)).not.mpr hxn1) ((hA (a + 5)).not.mpr hxn5)
              ((hb.2 (a + 1)).not.mpr hn1) ((hb.2 (a + 5)).not.mpr hn5)⟩
          · obtain ⟨hb2, ha20, hxn2, hxn0, hbn0, hx4, hb4, ha42, ha40⟩ := zmod6_k6_a4_gem_arith a
            let p := inducedPathFourOfFour hxb ((hb.2 (a + 2)).mpr hb2)
              ((q6Z_adj_iff q6 (a + 2) a).mpr ha20)
              ((hA (a + 2)).not.mpr hxn2) ((hA a).not.mpr hxn0) ((hb.2 a).not.mpr hbn0)
            refine not_isNClique_complete_pathGraph_four hgem p (K := {q6Z q6 (a + 4)})
              (isNClique_singleton.mpr rfl) ?_
            intro idx u' hu'; rw [Finset.mem_singleton] at hu'; subst hu'; fin_cases idx
            exacts [(hA (a + 4)).mpr hx4, (hb.2 (a + 4)).mpr hb4,
              ((q6Z_adj_iff q6 (a + 4) (a + 2)).mpr ha42).symm,
              ((q6Z_adj_iff q6 (a + 4) a).mpr ha40).symm]
        · have hia := zmod6_i6_partB_case a i ((hB a).not.mp hxa) ((hB (a + 2)).not.mp hxa2)
          subst hia
          obtain ⟨hb2, ha20, _, _, hbn0, _, hb4, ha42, ha40⟩ := zmod6_k6_a4_gem_arith a
          obtain ⟨hxn2, hxn0, hx4⟩ := zmod6_k6_b4_gem_arith a
          let p := inducedPathFourOfFour hxb ((hb.2 (a + 2)).mpr hb2)
            ((q6Z_adj_iff q6 (a + 2) a).mpr ha20)
            ((hB (a + 2)).not.mpr hxn2) ((hB a).not.mpr hxn0) ((hb.2 a).not.mpr hbn0)
          refine not_isNClique_complete_pathGraph_four hgem p (K := {q6Z q6 (a + 4)})
            (isNClique_singleton.mpr rfl) ?_
          intro idx u' hu'; rw [Finset.mem_singleton] at hu'; subst hu'; fin_cases idx
          exacts [(hB (a + 4)).mpr hx4, (hb.2 (a + 4)).mpr hb4,
            ((q6Z_adj_iff q6 (a + 4) (a + 2)).mpr ha42).symm,
            ((q6Z_adj_iff q6 (a + 4) a).mpr ha40).symm]
        · have hia := zmod6_i6_partD_case a i ((hiD.2 a).not.mp hxa) ((hiD.2 (a + 2)).not.mp hxa2)
          subst hia
          obtain ⟨hx1, hb2, hbn1, ha12, hxn2, ha41, hx4, hb4, ha42⟩ := zmod6_k6_d0_gem_arith a
          let p := inducedPathFourOfFour ((hiD.2 (a + 1)).mpr hx1).symm hxb
            ((hb.2 (a + 2)).mpr hb2) (fun h ↦ (hb.2 (a + 1)).not.mpr hbn1 h.symm)
            (by rw [q6Z_adj_iff, ha12]; decide) ((hiD.2 (a + 2)).not.mpr hxn2)
          refine not_isNClique_complete_pathGraph_four hgem p (K := {q6Z q6 (a + 4)})
            (isNClique_singleton.mpr rfl) ?_
          intro idx u' hu'; rw [Finset.mem_singleton] at hu'; subst hu'; fin_cases idx
          exacts [((q6Z_adj_iff q6 (a + 4) (a + 1)).mpr ha41).symm, (hiD.2 (a + 4)).mpr hx4,
            (hb.2 (a + 4)).mpr hb4, ((q6Z_adj_iff q6 (a + 4) (a + 2)).mpr ha42).symm]
        · exact zmod6_i6_partJ_false a k ((hkJ.2 a).not.mp hxa) ((hkJ.2 (a + 2)).not.mp hxa2)
    rintro x (hx | hx) y (hy | hy) hne hadj
    exacts [hI6_indep a hx hy hne hadj, hcross x hx y hy hadj,
      hcross y hy x hx hadj.symm, hB_indep hx hy hne hadj]
  have hcl_4_D {i : ZMod 6} (hi : (D6 i).Nonempty) : 4 ≤ G.cliqueNum := by
    obtain ⟨w, hw⟩ := hi
    let S : Finset V := {w, q6Z q6 (i + 1), q6Z q6 (i + 3), q6Z q6 (i + 5)}
    have hinj : ∀ a b : ZMod 6, a ≠ b → q6Z q6 a ≠ q6Z q6 b := fun a b hab h ↦
      hab (by
        have := congrArg (fun x : Fin 6 ↦ (x.val : ZMod 6)) (q6.injective h)
        simpa using this)
    have hcard : S.card = 4 := by
      have hwQ : ∀ k : ZMod 6, w ≠ q6Z q6 k := fun k h ↦ hw.1 ⟨_, h.symm⟩
      obtain ⟨h13, h15, h35⟩ := zmod6_triple_ne i
      simp [S, hwQ, hinj (i + 1) (i + 3) h13, hinj (i + 1) (i + 5) h15, hinj (i + 3) (i + 5) h35]
    have hcl : G.IsClique (S : Set V) := by
      have hadj_w (k : ZMod 6) (hk1 : k ≠ i) (hk2 : k ≠ i + 2) : G.Adj w (q6Z q6 k) :=
        (hw.2 k).mpr ⟨hk1, hk2⟩
      obtain ⟨⟨⟨h1a, h1b⟩, ⟨h3a, h3b⟩, ⟨h5a, h5b⟩⟩, ha13, ha15, ha35⟩ := zmod6_triple_nadj_i i
      simp only [S, Finset.coe_insert, Finset.coe_singleton]; intro a ha b hb hab
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl hab
      exacts [hadj_w _ h1a h1b, hadj_w _ h3a h3b, hadj_w _ h5a h5b,
        (hadj_w _ h1a h1b).symm, (q6Z_adj_iff q6 _ _).mpr ha13, (q6Z_adj_iff q6 _ _).mpr ha15,
        (hadj_w _ h3a h3b).symm, ((q6Z_adj_iff q6 _ _).mpr ha13).symm,
        (q6Z_adj_iff q6 _ _).mpr ha35,
        (hadj_w _ h5a h5b).symm, ((q6Z_adj_iff q6 _ _).mpr ha15).symm,
        ((q6Z_adj_iff q6 _ _).mpr ha35).symm]
    simpa [hcard] using hcl.card_le_cliqueNum
  have hD6_comp {i j : ZMod 6} (hij : i ≠ j) : G.IsCompleteBetween (D6 i) (D6 j) := by
    intro u hu v hv; by_contra hnadj
    obtain ⟨⟨h1a, h1b, h1c, h1d, h1e⟩, ⟨h2a, h2b, h2c, h2d, h2e⟩, ⟨h3a, h3b, h3c, h3d, h3e⟩⟩ :=
      zmod6_d6_2k2_arith i
    rcases zmod6_d6_comp_cases i j hij with rfl | rfl | rfl | rfl | rfl
    · exact h2k2 ⟨twoK2GraphEmbedding ((hu.2 _).mpr h1a) ((hv.2 _).mpr h1d)
        hnadj (by rw [hu.2]; exact h1c)
        (fun h ↦ by have h' := h.symm; rw [hv.2] at h'; exact h1b h')
        (by rw [q6Z_adj_iff, h1e]; decide)⟩
    · exact h2k2 ⟨twoK2GraphEmbedding ((hu.2 _).mpr h2a) ((hv.2 _).mpr h2d)
        hnadj (by rw [hu.2]; exact h2c)
        (fun h ↦ by have h' := h.symm; rw [hv.2] at h'; exact h2b h')
        (by rw [q6Z_adj_iff, h2e]; decide)⟩
    · exact h2k2 ⟨twoK2GraphEmbedding ((hu.2 _).mpr h3a) ((hv.2 _).mpr h3d)
        hnadj (by rw [hu.2]; exact h3c)
        (fun h ↦ by have h' := h.symm; rw [hv.2] at h'; exact h3b h')
        (by rw [q6Z_adj_iff, h3e]; decide)⟩
    · obtain ⟨ga, gb, gc, gd, ge, gf, gg, gh, gk⟩ := zmod6_d6_gem_arith i
      let p := inducedPathFourOfFour ((hv.2 _).mpr ga).symm ((hv.2 _).mpr gd)
        ((hu.2 _).mpr gc).symm
        (by rw [q6Z_adj_iff, gg]; decide)
        (fun h ↦ by have h' := h.symm; rw [hu.2] at h'; exact gb h') (fun h ↦ hnadj h.symm)
      refine not_isNClique_complete_pathGraph_four hgem p (K := {q6Z q6 (i + 3)})
        (isNClique_singleton.mpr rfl) ?_
      intro k u' hu'; rw [Finset.mem_singleton] at hu'; subst hu'; fin_cases k
      exacts [((q6Z_adj_iff q6 _ _).mpr gh).symm, (hv.2 _).mpr gf,
        ((q6Z_adj_iff q6 _ _).mpr gk).symm, (hu.2 _).mpr ge]
    · obtain ⟨ga, gb, gc, gd, ge, gf, gg, gh, gk⟩ := zmod6_d6_gem_arith (i - 2)
      have hi2 : i - 2 + 2 = i := by ring
      rw [hi2] at ga gd ge gf
      let p := inducedPathFourOfFour ((hu.2 _).mpr ga).symm ((hu.2 _).mpr gd)
        ((hv.2 _).mpr gc).symm
        (by rw [q6Z_adj_iff, gg]; decide)
        (fun h ↦ by have h' := h.symm; rw [hv.2] at h'; exact gb h') hnadj
      refine not_isNClique_complete_pathGraph_four hgem p (K := {q6Z q6 (i - 2 + 3)})
        (isNClique_singleton.mpr rfl) ?_
      intro k u' hu'; rw [Finset.mem_singleton] at hu'; subst hu'; fin_cases k
      exacts [((q6Z_adj_iff q6 _ _).mpr gh).symm, (hu.2 _).mpr gf,
        ((q6Z_adj_iff q6 _ _).mpr gk).symm, (hv.2 (i - 2 + 3)).mpr (by rw [hi2]; exact ge)]
  have hJ_all : ∀ k : Fin 3, J6 k = ∅ := by
    intro k; ext w; simp only [Set.mem_empty_iff_false, iff_false]; intro hw
    let a : ZMod 6 := 2 * k.val
    obtain ⟨hw4, hw5, ha53, ha45, ha43, hnw3, ha14, hw1, ha15, ha13⟩ := zmod6_j6_empty_gem_arith k
    let p := inducedPathFourOfFour
      ((hw.2 (a + 4)).mpr hw4).symm ((hw.2 (a + 5)).mpr hw5) ((q6Z_adj_iff q6 _ _).mpr ha53)
      (by rw [q6Z_adj_iff, ha45]; decide) (by rw [q6Z_adj_iff, ha43]; decide)
      ((hw.2 (a + 3)).not.mpr hnw3)
    refine not_isNClique_complete_pathGraph_four hgem p (K := {q6Z q6 (a + 1)})
      (isNClique_singleton.mpr rfl) ?_
    intro idx u' hu'; rw [Finset.mem_singleton] at hu'; subst hu'; fin_cases idx
    exacts [((q6Z_adj_iff q6 _ _).mpr ha14).symm, (hw.2 (a + 1)).mpr hw1,
      ((q6Z_adj_iff q6 _ _).mpr ha15).symm, ((q6Z_adj_iff q6 _ _).mpr ha13).symm]
  let sets6 : Fin 6 → Set V := ![K6 0, K6 1, K6 2, D6 1, D6 3, D6 5]
  have hsets6_indep : ∀ idx : Fin 6, G.IsIndepSet (sets6 idx) := by
    intro idx; fin_cases idx
    exacts [hK6_indep 0, hK6_indep 1, hK6_indep 2, hD6_indep 1, hD6_indep 3, hD6_indep 5]
  have hk6_cov : K6 0 ∪ K6 1 ∪ K6 2 ∪ D6 1 ∪ D6 3 ∪ D6 5 = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hxQ : x ∈ Set.range q6
    · obtain ⟨j, rfl⟩ := hxQ
      have hj : q6 j = q6Z q6 (j.val : ZMod 6) := by
        simp only [q6Z, ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
      rw [hj]
      rcases zmod6_cases (j.val : ZMod 6) with h0 | h1 | h2 | h3 | h4 | h5
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (congrArg (q6Z q6) h0)))))))
      · rw [h1]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (Or.inr ⟨by rw [q6Z_adj_iff]; decide, by rw [q6Z_adj_iff]; decide⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl
          (congrArg (q6Z q6) (h2.trans (by decide)))))))))
      · rw [h3]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl
          (Or.inr ⟨by rw [q6Z_adj_iff]; decide, by rw [q6Z_adj_iff]; decide⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl
          (congrArg (q6Z q6) (h4.trans (by decide))))))))
      · rw [h5]; exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl
          (Or.inr ⟨by rw [q6Z_adj_iff]; decide, by rw [q6Z_adj_iff]; decide⟩)))))
    · rcases hfib_raw hxQ with hz | ⟨i, hA | hB | hiD⟩ | ⟨k, hkJ⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hz 0, hz 2⟩))))))
      · rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl
            (Or.inr ⟨by rw [hA]; decide, by rw [hA]; decide⟩))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl
            (Or.inr ⟨by rw [hA]; decide, by rw [hA]; decide⟩)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl
            (Or.inr ⟨by rw [hA]; decide, by rw [hA]; decide⟩)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inr ⟨by rw [hA]; decide, by rw [hA]; decide⟩))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inr ⟨by rw [hA]; decide, by rw [hA]; decide⟩))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl
            (Or.inr ⟨by rw [hA]; decide, by rw [hA]; decide⟩))))))
      · rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl
            (Or.inr ⟨by rw [hB]; decide, by rw [hB]; decide⟩))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr
            (Or.inr ⟨hxQ, fun j ↦ by rw [hB]; revert j; decide⟩))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl
            (Or.inr ⟨by rw [hB]; decide, by rw [hB]; decide⟩)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inr ⟨hxQ, fun j ↦ by rw [hB]; revert j; decide⟩)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inr ⟨by rw [hB]; decide, by rw [hB]; decide⟩))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (Or.inr ⟨hxQ, fun j ↦ by rw [hB]; revert j; decide⟩)))))
      · rcases zmod6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Or.inr ⟨by rw [hiD.2]; decide, by rw [hiD.2]; decide⟩))))))
        · exact Or.inl (Or.inl (Or.inr hiD))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl
            (Or.inr ⟨by rw [hiD.2]; decide, by rw [hiD.2]; decide⟩))))))
        · exact Or.inl (Or.inr hiD)
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl
            (Or.inr ⟨by rw [hiD.2]; decide, by rw [hiD.2]; decide⟩)))))
        · exact Or.inr hiD
      · rw [hJ_all k] at hkJ; exact hkJ.elim
  let active : Finset (Fin 6) := Finset.univ.filter fun idx ↦
    idx = 0 ∨ idx = 1 ∨ idx = 2 ∨
    (idx = 3 ∧ (D6 1).Nonempty) ∨ (idx = 4 ∧ (D6 3).Nonempty) ∨ (idx = 5 ∧ (D6 5).Nonempty)
  have hact_col : G.Colorable active.card := by
    refine colorable_of_indep_cover active sets6 (fun i _ ↦ hsets6_indep i) ?_
    refine Set.Subset.antisymm (Set.subset_univ _) ?_
    rw [← hk6_cov]
    rintro x (((((hx0 | hx1) | hx2) | hxD1) | hxD3) | hxD5)
    · exact Set.mem_iUnion₂.mpr ⟨(0 : Fin 6), by simp [active], hx0⟩
    · exact Set.mem_iUnion₂.mpr ⟨(1 : Fin 6), by simp [active], hx1⟩
    · exact Set.mem_iUnion₂.mpr ⟨(2 : Fin 6), by simp [active], hx2⟩
    · exact Set.mem_iUnion₂.mpr ⟨(3 : Fin 6),
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ⟨x, hxD1⟩⟩)))⟩, hxD1⟩
    · exact Set.mem_iUnion₂.mpr ⟨(4 : Fin 6),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ⟨x, hxD3⟩⟩))))⟩, hxD3⟩
    · exact Set.mem_iUnion₂.mpr ⟨(5 : Fin 6),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ⟨x, hxD5⟩⟩))))⟩, hxD5⟩
  by_cases hall : ∀ i : ZMod 6, D6 i = ∅
  · have hact3 : active.card ≤ 3 :=
      (Finset.card_le_card (show active ⊆ {0, 1, 2} from fun j hj ↦ by
        simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rcases hj with h | h | h | ⟨rfl, ⟨w, hw⟩⟩ | ⟨rfl, ⟨w, hw⟩⟩ | ⟨rfl, ⟨w, hw⟩⟩
        · simp [h]
        · simp [h]
        · simp [h]
        · rw [hall 1] at hw; exact hw.elim
        · rw [hall 3] at hw; exact hw.elim
        · rw [hall 5] at hw; exact hw.elim)).trans
        (by decide)
    exact (hact_col.mono hact3).mono (le_max_left 3 G.cliqueNum)
  · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
    have h4 : 4 ≤ G.cliqueNum := hcl_4_D hi₀
    by_cases h6 : 6 ≤ G.cliqueNum
    · have hact6 : active.card ≤ 6 :=
        (Finset.card_le_univ active).trans (by decide)
      exact (hact_col.mono hact6).mono (le_trans h6 (le_max_right 3 G.cliqueNum))
    · by_cases h5 : 5 ≤ G.cliqueNum
      · have hact5 : active.card ≤ 5 := by
          by_cases h1 : D6 1 = ∅
          · exact (Finset.card_le_card (show active ⊆ Finset.univ.erase 3 from fun j hj ↦
              Finset.mem_erase.mpr
                ⟨by rintro rfl; simp [active, h1] at hj, Finset.mem_univ j⟩)).trans (by decide)
          · by_cases h3 : D6 3 = ∅
            · exact (Finset.card_le_card (show active ⊆ Finset.univ.erase 4 from fun j hj ↦
                Finset.mem_erase.mpr
                  ⟨by rintro rfl; simp [active, h3] at hj, Finset.mem_univ j⟩)).trans (by decide)
            · by_cases h5' : D6 5 = ∅
              · exact (Finset.card_le_card (show active ⊆ Finset.univ.erase 5 from fun j hj ↦
                  Finset.mem_erase.mpr
                    ⟨by rintro rfl; simp [active, h5'] at hj, Finset.mem_univ j⟩)).trans
                  (by decide)
              · exfalso
                obtain ⟨wa, hwa⟩ := Set.nonempty_iff_ne_empty.mpr h1
                obtain ⟨wb, hwb⟩ := Set.nonempty_iff_ne_empty.mpr h3
                obtain ⟨wc, hwc⟩ := Set.nonempty_iff_ne_empty.mpr h5'
                obtain ⟨⟨h01a, h01b⟩, ⟨h03a, h03b⟩, ⟨h05a, h05b⟩,
                  ⟨h21a, h21b⟩, ⟨h23a, h23b⟩, ⟨h25a, h25b⟩,
                  ⟨h41a, h41b⟩, ⟨h43a, h43b⟩, ⟨h45a, h45b⟩,
                  ha02, ha04, ha24⟩ := zmod6_d6_no3_triangle_arith
                let S : Finset V := {wa, wb, wc, q6Z q6 0, q6Z q6 2, q6Z q6 4}
                have hwQ (w : V) (hw : w ∉ Set.range q6) (k : ZMod 6) : w ≠ q6Z q6 k :=
                  fun h ↦ hw ⟨_, h.symm⟩
                have hinj02 : q6Z q6 0 ≠ q6Z q6 2 := fun h ↦ by
                  have := congrArg (fun z : Fin 6 ↦ (z.val : ZMod 6)) (q6.injective h)
                  revert this; decide
                have hinj04 : q6Z q6 0 ≠ q6Z q6 4 := fun h ↦ by
                  have := congrArg (fun z : Fin 6 ↦ (z.val : ZMod 6)) (q6.injective h)
                  revert this; decide
                have hinj24 : q6Z q6 2 ≠ q6Z q6 4 := fun h ↦ by
                  have := congrArg (fun z : Fin 6 ↦ (z.val : ZMod 6)) (q6.injective h)
                  revert this; decide
                have hcard : S.card = 6 := by
                  have hm1 : q6Z q6 2 ∉ ({q6Z q6 4} : Finset V) :=
                    Finset.notMem_singleton.mpr hinj24
                  have hm2 : q6Z q6 0 ∉ ({q6Z q6 2, q6Z q6 4} : Finset V) := by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨hinj02, hinj04⟩
                  have hm3 : wc ∉ ({q6Z q6 0, q6Z q6 2, q6Z q6 4} : Finset V) := by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨hwQ wc hwc.1 _, hwQ wc hwc.1 _, hwQ wc hwc.1 _⟩
                  have hm4 : wb ∉ ({wc, q6Z q6 0, q6Z q6 2, q6Z q6 4} : Finset V) := by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨G.ne_of_adj (hD6_comp (by decide) hwb hwc),
                      hwQ wb hwb.1 _, hwQ wb hwb.1 _, hwQ wb hwb.1 _⟩
                  have hm5 : wa ∉ ({wb, wc, q6Z q6 0, q6Z q6 2, q6Z q6 4} : Finset V) := by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨G.ne_of_adj (hD6_comp (by decide) hwa hwb),
                      G.ne_of_adj (hD6_comp (by decide) hwa hwc),
                      hwQ wa hwa.1 _, hwQ wa hwa.1 _, hwQ wa hwa.1 _⟩
                  rw [Finset.card_insert_of_notMem hm5, Finset.card_insert_of_notMem hm4,
                    Finset.card_insert_of_notMem hm3, Finset.card_insert_of_notMem hm2,
                    Finset.card_insert_of_notMem hm1, Finset.card_singleton]
                have hcl : G.IsClique (S : Set V) := by
                  simp only [S, Finset.coe_insert, Finset.coe_singleton]
                  intro u hu v hv huv
                  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
                    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
                  all_goals try exact absurd rfl huv
                  exacts [hD6_comp (by decide) hwa hwb, hD6_comp (by decide) hwa hwc,
                    (hwa.2 0).mpr ⟨h01a, h01b⟩, (hwa.2 2).mpr ⟨h21a, h21b⟩,
                    (hwa.2 4).mpr ⟨h41a, h41b⟩,
                    (hD6_comp (by decide) hwa hwb).symm, hD6_comp (by decide) hwb hwc,
                    (hwb.2 0).mpr ⟨h03a, h03b⟩, (hwb.2 2).mpr ⟨h23a, h23b⟩,
                    (hwb.2 4).mpr ⟨h43a, h43b⟩,
                    (hD6_comp (by decide) hwa hwc).symm, (hD6_comp (by decide) hwb hwc).symm,
                    (hwc.2 0).mpr ⟨h05a, h05b⟩, (hwc.2 2).mpr ⟨h25a, h25b⟩,
                    (hwc.2 4).mpr ⟨h45a, h45b⟩,
                    ((hwa.2 0).mpr ⟨h01a, h01b⟩).symm, ((hwb.2 0).mpr ⟨h03a, h03b⟩).symm,
                    ((hwc.2 0).mpr ⟨h05a, h05b⟩).symm,
                    (q6Z_adj_iff q6 0 2).mpr ha02, (q6Z_adj_iff q6 0 4).mpr ha04,
                    ((hwa.2 2).mpr ⟨h21a, h21b⟩).symm, ((hwb.2 2).mpr ⟨h23a, h23b⟩).symm,
                    ((hwc.2 2).mpr ⟨h25a, h25b⟩).symm,
                    ((q6Z_adj_iff q6 0 2).mpr ha02).symm, (q6Z_adj_iff q6 2 4).mpr ha24,
                    ((hwa.2 4).mpr ⟨h41a, h41b⟩).symm, ((hwb.2 4).mpr ⟨h43a, h43b⟩).symm,
                    ((hwc.2 4).mpr ⟨h45a, h45b⟩).symm,
                    ((q6Z_adj_iff q6 0 4).mpr ha04).symm, ((q6Z_adj_iff q6 2 4).mpr ha24).symm]
                have h6_le := hcl.card_le_cliqueNum; rw [hcard] at h6_le; exact h6 h6_le
        exact (hact_col.mono hact5).mono (le_trans h5 (le_max_right 3 G.cliqueNum))
      · push Not at h5
        have hno2 : ∀ a b : ZMod 6, (a = 1 ∨ a = 3 ∨ a = 5) → (b = 1 ∨ b = 3 ∨ b = 5) →
            a ≠ b → ¬ ((D6 a).Nonempty ∧ (D6 b).Nonempty) := by
          intro a b ha hb hab
          rintro ⟨⟨wa, hwa⟩, ⟨wb, hwb⟩⟩
          obtain ⟨⟨h01a, h01b⟩, ⟨h03a, h03b⟩, ⟨h05a, h05b⟩,
            ⟨h21a, h21b⟩, ⟨h23a, h23b⟩, ⟨h25a, h25b⟩,
            ⟨h41a, h41b⟩, ⟨h43a, h43b⟩, ⟨h45a, h45b⟩,
            ha02, ha04, ha24⟩ := zmod6_d6_no3_triangle_arith
          have hadj_even : ∀ c : ZMod 6, c = 1 ∨ c = 3 ∨ c = 5 →
              ∀ w ∈ D6 c, G.Adj w (q6Z q6 0) ∧ G.Adj w (q6Z q6 2) ∧ G.Adj w (q6Z q6 4) := by
            intro c hc w hw
            rcases hc with rfl | rfl | rfl
            · exact ⟨(hw.2 0).mpr ⟨h01a, h01b⟩, (hw.2 2).mpr ⟨h21a, h21b⟩,
                (hw.2 4).mpr ⟨h41a, h41b⟩⟩
            · exact ⟨(hw.2 0).mpr ⟨h03a, h03b⟩, (hw.2 2).mpr ⟨h23a, h23b⟩,
                (hw.2 4).mpr ⟨h43a, h43b⟩⟩
            · exact ⟨(hw.2 0).mpr ⟨h05a, h05b⟩, (hw.2 2).mpr ⟨h25a, h25b⟩,
                (hw.2 4).mpr ⟨h45a, h45b⟩⟩
          obtain ⟨hwa0, hwa2, hwa4⟩ := hadj_even a ha wa hwa
          obtain ⟨hwb0, hwb2, hwb4⟩ := hadj_even b hb wb hwb
          let S : Finset V := {wa, wb, q6Z q6 0, q6Z q6 2, q6Z q6 4}
          have hwQ (w : V) (hw : w ∉ Set.range q6) (k : ZMod 6) : w ≠ q6Z q6 k :=
            fun h ↦ hw ⟨_, h.symm⟩
          have hinj02 : q6Z q6 0 ≠ q6Z q6 2 := fun h ↦ by
            have := congrArg (fun z : Fin 6 ↦ (z.val : ZMod 6)) (q6.injective h)
            revert this; decide
          have hinj04 : q6Z q6 0 ≠ q6Z q6 4 := fun h ↦ by
            have := congrArg (fun z : Fin 6 ↦ (z.val : ZMod 6)) (q6.injective h)
            revert this; decide
          have hinj24 : q6Z q6 2 ≠ q6Z q6 4 := fun h ↦ by
            have := congrArg (fun z : Fin 6 ↦ (z.val : ZMod 6)) (q6.injective h)
            revert this; decide
          have hcard : S.card = 5 := by
            have hm1 : q6Z q6 2 ∉ ({q6Z q6 4} : Finset V) :=
              Finset.notMem_singleton.mpr hinj24
            have hm2 : q6Z q6 0 ∉ ({q6Z q6 2, q6Z q6 4} : Finset V) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hinj02, hinj04⟩
            have hm3 : wb ∉ ({q6Z q6 0, q6Z q6 2, q6Z q6 4} : Finset V) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hwQ wb hwb.1 _, hwQ wb hwb.1 _, hwQ wb hwb.1 _⟩
            have hm4 : wa ∉ ({wb, q6Z q6 0, q6Z q6 2, q6Z q6 4} : Finset V) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨G.ne_of_adj (hD6_comp hab hwa hwb),
                hwQ wa hwa.1 _, hwQ wa hwa.1 _, hwQ wa hwa.1 _⟩
            rw [Finset.card_insert_of_notMem hm4, Finset.card_insert_of_notMem hm3,
              Finset.card_insert_of_notMem hm2, Finset.card_insert_of_notMem hm1,
              Finset.card_singleton]
          have hcl : G.IsClique (S : Set V) := by
            simp only [S, Finset.coe_insert, Finset.coe_singleton]; intro u hu v hv huv
            rcases hu with rfl | rfl | rfl | rfl | rfl <;>
              rcases hv with rfl | rfl | rfl | rfl | rfl
            all_goals try exact absurd rfl huv
            exacts [hD6_comp hab hwa hwb, hwa0, hwa2, hwa4,
              (hD6_comp hab hwa hwb).symm, hwb0, hwb2, hwb4,
              hwa0.symm, hwb0.symm, (q6Z_adj_iff q6 0 2).mpr ha02, (q6Z_adj_iff q6 0 4).mpr ha04,
              hwa2.symm, hwb2.symm, ((q6Z_adj_iff q6 0 2).mpr ha02).symm,
              (q6Z_adj_iff q6 2 4).mpr ha24,
              hwa4.symm, hwb4.symm, ((q6Z_adj_iff q6 0 4).mpr ha04).symm,
              ((q6Z_adj_iff q6 2 4).mpr ha24).symm]
          have h5_le := hcl.card_le_cliqueNum; rw [hcard] at h5_le; omega
        have hact4 : active.card ≤ 4 := by
          by_cases h1 : (D6 1).Nonempty
          · have h3 : ¬ (D6 3).Nonempty :=
              fun h ↦ hno2 1 3 (by simp) (by simp) (by decide) ⟨h1, h⟩
            have h5' : ¬ (D6 5).Nonempty :=
              fun h ↦ hno2 1 5 (by simp) (by simp) (by decide) ⟨h1, h⟩
            exact (Finset.card_le_card (show active ⊆ {0, 1, 2, 3} from fun j hj ↦ by
              simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              rcases hj with rfl | rfl | rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
              all_goals first | exact absurd h h3 | exact absurd h h5' | simp)).trans (by decide)
          · by_cases h3 : (D6 3).Nonempty
            · have h5' : ¬ (D6 5).Nonempty :=
                fun h ↦ hno2 3 5 (by simp) (by simp) (by decide) ⟨h3, h⟩
              exact (Finset.card_le_card (show active ⊆ {0, 1, 2, 4} from fun j hj ↦ by
                simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                rcases hj with rfl | rfl | rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
                all_goals first | exact absurd h h1 | exact absurd h h5' | simp)).trans (by decide)
            · exact (Finset.card_le_card (show active ⊆ {0, 1, 2, 5} from fun j hj ↦ by
                simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                rcases hj with rfl | rfl | rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
                all_goals first | exact absurd h h1 | exact absurd h h3 | simp)).trans (by decide)
        exact (hact_col.mono hact4).mono (le_trans h4 (le_max_right 3 G.cliqueNum))


end TwoK2GemAntihole

end Papers.arxiv_2303_18003
