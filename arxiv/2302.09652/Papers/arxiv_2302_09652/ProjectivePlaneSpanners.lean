module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun Jiang Zhu, "Communication-Efficient
   Distributed Graph Clustering and Sparsification under Duplication Models", arXiv:2302.09652,
   https://arxiv.org/abs/2302.09652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09652.Defs
public import Papers.arxiv_2302_09652.WeightedSpanners
public import Papers.arxiv_2302_09652.BlackboardLowerBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projective-Plane Levi Graph and `+2`/`3`-Spanner Blackboard Lower Bounds (`adx:+2`)

This module formalizes Appendix B.2 (`main.tex:868–908`) of Chun Jiang Zhu (`arXiv:2302.09652`):

1. Explicit construction of the projective-plane incidence (Levi) graph `PG(2, p)` of girth `≥ 6`
   with `(p + 1) * (p ^ 2 + p + 1)` edges, combined with Bertrand's postulate to yield
   `lemma_plus2` (`lemma:+2`, `main.tex:882`).
2. `thm_plus2_lower` (`thm:+2l`, `main.tex:874`) and `thm_plus2_lower_non` (`thm:+2l-non`,
   `main.tex:900`): `Ω(s + n^{3/2} log s)` and `Ω(s + n^{3/2})` blackboard lower bounds for
   `+2`-spanners and `3`-spanners.
3. Formalization-note witness `no_proper_plus_k_spanner_edge_bound` (`main.tex:908`): every graph
   having no proper `+k`-spanner has girth `≥ k + 3` and hence at most
   `mooreEdgeCap n ((k + 2) / 2)` edges.

## Main results

* `Papers.arxiv_2302_09652.leviGraph_egirth_ge_six`
* `Papers.arxiv_2302_09652.leviGraph_card_edges`
* `Papers.arxiv_2302_09652.lemma_plus2`
* `Papers.arxiv_2302_09652.thm_plus2_lower`
* `Papers.arxiv_2302_09652.thm_plus2_lower_non`
* `Papers.arxiv_2302_09652.no_proper_plus_k_spanner_edge_bound`
-/

public section

namespace Papers.arxiv_2302_09652

open Finset SimpleGraph
open scoped BigOperators ENNReal

/-! ### 3. Projective-Plane Levi Graph `PG(2, p)` and `+2`/`3`-Spanner Lower Bounds -/

section ProjectivePlaneLowerBounds

/-- Canonical representative set of the `p^2 + p + 1` points (and lines) of `PG(2, p)`. -/
abbrev ProjPoint (p : ℕ) := (ZMod p × ZMod p) ⊕ ZMod p ⊕ Unit

/-- Homogeneous coordinate vector in `(ZMod p)³ \ {0}` of a point/line of `PG(2, p)`. -/
def projVec {p : ℕ} : ProjPoint p → ZMod p × ZMod p × ZMod p
  | .inl (a, b) => (1, a, b)
  | .inr (.inl c) => (0, 1, c)
  | .inr (.inr ()) => (0, 0, 1)

/-- Bilinear dot product on `(ZMod p)³`. -/
def dot3 {p : ℕ} (u v : ZMod p × ZMod p × ZMod p) : ZMod p :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

private lemma projVec_not_collinear {p : ℕ} [Fact p.Prime] {x y : ProjPoint p} (hxy : x ≠ y) :
    let u := projVec x
    let v := projVec y
    u.2.1 * v.2.2 - u.2.2 * v.2.1 ≠ 0 ∨
    u.2.2 * v.1 - u.1 * v.2.2 ≠ 0 ∨
    u.1 * v.2.1 - u.2.1 * v.1 ≠ 0 := by
  rcases x with ⟨a₁, b₁⟩ | c₁ | ⟨⟩ <;> rcases y with ⟨a₂, b₂⟩ | c₂ | ⟨⟩
  · by_cases ha : a₁ = a₂
    · subst ha
      have hb : b₁ ≠ b₂ := fun h ↦ hxy (by rw [h])
      right; left
      simp only [projVec, mul_one, one_mul]
      exact sub_ne_zero.mpr hb
    · right; right
      simp only [projVec, mul_one, one_mul]
      exact sub_ne_zero.mpr (Ne.symm ha)
  · right; right; simp [projVec]
  · right; left; simp [projVec]
  · right; right; simp [projVec]
  · have hc : c₁ ≠ c₂ := fun h ↦ hxy (by rw [h])
    left
    simp only [projVec, one_mul, mul_one]
    exact sub_ne_zero.mpr (Ne.symm hc)
  · left; simp [projVec]
  · right; left; simp [projVec]
  · left; simp [projVec]
  · exact absurd rfl hxy

private lemma projPoint_unique_ortho {p : ℕ} [Fact p.Prime]
    {x₁ x₂ y₁ y₂ : ProjPoint p} (hx : x₁ ≠ x₂)
    (h11 : dot3 (projVec x₁) (projVec y₁) = 0)
    (h12 : dot3 (projVec x₁) (projVec y₂) = 0)
    (h21 : dot3 (projVec x₂) (projVec y₁) = 0)
    (h22 : dot3 (projVec x₂) (projVec y₂) = 0) :
    y₁ = y₂ := by
  set u := projVec x₁
  set v := projVec x₂
  set w1 := u.2.1 * v.2.2 - u.2.2 * v.2.1
  set w2 := u.2.2 * v.1 - u.1 * v.2.2
  set w3 := u.1 * v.2.1 - u.2.1 * v.1
  -- For ANY `z` orthogonal to both `u` and `v`, `(w1, w2, w3)` is proportional to `z` by pure ring!
  have hprop : ∀ z : ZMod p × ZMod p × ZMod p,
      dot3 u z = 0 → dot3 v z = 0 →
      w1 * z.2.1 = w2 * z.1 ∧ w1 * z.2.2 = w3 * z.1 ∧ w2 * z.2.2 = w3 * z.2.1 := by
    intro z huz hvz
    have e1 : w1 * z.2.1 - w2 * z.1 = v.2.2 * dot3 u z - u.2.2 * dot3 v z := by
      simp only [w1, w2, dot3]; ring
    have e2 : w1 * z.2.2 - w3 * z.1 = u.2.1 * dot3 v z - v.2.1 * dot3 u z := by
      simp only [w1, w3, dot3]; ring
    have e3 : w2 * z.2.2 - w3 * z.2.1 = v.1 * dot3 u z - u.1 * dot3 v z := by
      simp only [w2, w3, dot3]; ring
    rw [huz, hvz] at e1 e2 e3
    exact ⟨sub_eq_zero.mp (by simpa using e1), sub_eq_zero.mp (by simpa using e2),
      sub_eq_zero.mp (by simpa using e3)⟩
  obtain ⟨ha1, hb1, hc1⟩ := hprop (projVec y₁) h11 h21
  obtain ⟨ha2, hb2, hc2⟩ := hprop (projVec y₂) h12 h22
  have hw_nz := projVec_not_collinear hx
  rcases hw_nz with hw1 | hw2 | hw3
  · -- `w1 ≠ 0`: forces first coordinate of `projVec y₁` and `projVec y₂` to be nonzero!
    have hnz1 : (projVec y₁).1 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at ha1 hb1
      have hz2 : (projVec y₁).2.1 = 0 := (mul_eq_zero.mp ha1).resolve_left hw1
      have hz3 : (projVec y₁).2.2 = 0 := (mul_eq_zero.mp hb1).resolve_left hw1
      rcases y₁ with ⟨_, _⟩ | _ | ⟨⟩ <;> simp [projVec] at h0 hz2 hz3
    have hnz2 : (projVec y₂).1 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at ha2 hb2
      have hz2 : (projVec y₂).2.1 = 0 := (mul_eq_zero.mp ha2).resolve_left hw1
      have hz3 : (projVec y₂).2.2 = 0 := (mul_eq_zero.mp hb2).resolve_left hw1
      rcases y₂ with ⟨_, _⟩ | _ | ⟨⟩ <;> simp [projVec] at h0 hz2 hz3
    rcases y₁ with ⟨a₁, b₁⟩ | _ | ⟨⟩
    · rcases y₂ with ⟨a₂, b₂⟩ | _ | ⟨⟩
      · simp only [projVec, mul_one] at ha1 hb1 ha2 hb2
        have ha : a₁ = a₂ := mul_left_cancel₀ hw1 (ha1.trans ha2.symm)
        have hb : b₁ = b₂ := mul_left_cancel₀ hw1 (hb1.trans hb2.symm)
        rw [ha, hb]
      · simp [projVec] at hnz2
      · simp [projVec] at hnz2
    · simp [projVec] at hnz1
    · simp [projVec] at hnz1
  · -- `w2 ≠ 0`: check whether `w1 = 0` or `w1 ≠ 0`.
    by_cases hw1 : w1 = 0
    · rw [hw1, zero_mul] at ha1 ha2
      have hz11 : (projVec y₁).1 = 0 := (mul_eq_zero.mp ha1.symm).resolve_left hw2
      have hz21 : (projVec y₂).1 = 0 := (mul_eq_zero.mp ha2.symm).resolve_left hw2
      have hnz1 : (projVec y₁).2.1 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hc1
        have hz3 : (projVec y₁).2.2 = 0 := (mul_eq_zero.mp hc1).resolve_left hw2
        rcases y₁ with ⟨_, _⟩ | _ | ⟨⟩ <;> simp [projVec] at hz11 h0 hz3
      have hnz2 : (projVec y₂).2.1 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hc2
        have hz3 : (projVec y₂).2.2 = 0 := (mul_eq_zero.mp hc2).resolve_left hw2
        rcases y₂ with ⟨_, _⟩ | _ | ⟨⟩ <;> simp [projVec] at hz21 h0 hz3
      rcases y₁ with ⟨_, _⟩ | c₁ | ⟨⟩
      · simp [projVec] at hz11
      · rcases y₂ with ⟨_, _⟩ | c₂ | ⟨⟩
        · simp [projVec] at hz21
        · simp only [projVec, mul_one] at hc1 hc2
          have hc : c₁ = c₂ := mul_left_cancel₀ hw2 (hc1.trans hc2.symm)
          rw [hc]
        · simp [projVec] at hnz2
      · simp [projVec] at hnz1
    · have hnz1 : (projVec y₁).1 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at ha1 hb1
        have hz2 : (projVec y₁).2.1 = 0 := (mul_eq_zero.mp ha1).resolve_left hw1
        have hz3 : (projVec y₁).2.2 = 0 := (mul_eq_zero.mp hb1).resolve_left hw1
        rcases y₁ with ⟨_, _⟩ | _ | ⟨⟩ <;> simp [projVec] at h0 hz2 hz3
      have hnz2 : (projVec y₂).1 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at ha2 hb2
        have hz2 : (projVec y₂).2.1 = 0 := (mul_eq_zero.mp ha2).resolve_left hw1
        have hz3 : (projVec y₂).2.2 = 0 := (mul_eq_zero.mp hb2).resolve_left hw1
        rcases y₂ with ⟨_, _⟩ | _ | ⟨⟩ <;> simp [projVec] at h0 hz2 hz3
      rcases y₁ with ⟨a₁, b₁⟩ | _ | ⟨⟩
      · rcases y₂ with ⟨a₂, b₂⟩ | _ | ⟨⟩
        · simp only [projVec, mul_one] at ha1 hb1 ha2 hb2
          rw [mul_left_cancel₀ hw1 (ha1.trans ha2.symm),
            mul_left_cancel₀ hw1 (hb1.trans hb2.symm)]
        · simp [projVec] at hnz2
        · simp [projVec] at hnz2
      · simp [projVec] at hnz1
      · simp [projVec] at hnz1
  · -- `w3 ≠ 0`
    by_cases hw1 : w1 = 0
    · by_cases hw2 : w2 = 0
      · rw [hw1, zero_mul] at hb1 hb2
        rw [hw2, zero_mul] at hc1 hc2
        have hz11 : (projVec y₁).1 = 0 := (mul_eq_zero.mp hb1.symm).resolve_left hw3
        have hz12 : (projVec y₁).2.1 = 0 := (mul_eq_zero.mp hc1.symm).resolve_left hw3
        have hz21 : (projVec y₂).1 = 0 := (mul_eq_zero.mp hb2.symm).resolve_left hw3
        have hz22 : (projVec y₂).2.1 = 0 := (mul_eq_zero.mp hc2.symm).resolve_left hw3
        rcases y₁ with ⟨_, _⟩ | _ | ⟨⟩ <;> rcases y₂ with ⟨_, _⟩ | _ | ⟨⟩ <;>
          simp [projVec] at hz11 hz12 hz21 hz22 ⊢
      · rw [hw1, zero_mul] at ha1 ha2
        have hz11 : (projVec y₁).1 = 0 := (mul_eq_zero.mp ha1.symm).resolve_left hw2
        have hz21 : (projVec y₂).1 = 0 := (mul_eq_zero.mp ha2.symm).resolve_left hw2
        have hnz1 : (projVec y₁).2.1 ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hc1
          have hz3 : (projVec y₁).2.2 = 0 := (mul_eq_zero.mp hc1).resolve_left hw2
          rcases y₁ with ⟨_, _⟩ | _ | ⟨⟩ <;> simp [projVec] at hz11 h0 hz3
        have hnz2 : (projVec y₂).2.1 ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hc2
          have hz3 : (projVec y₂).2.2 = 0 := (mul_eq_zero.mp hc2).resolve_left hw2
          rcases y₂ with ⟨_, _⟩ | _ | ⟨⟩ <;> simp [projVec] at hz21 h0 hz3
        rcases y₁ with ⟨_, _⟩ | c₁ | ⟨⟩
        · simp [projVec] at hz11
        · rcases y₂ with ⟨_, _⟩ | c₂ | ⟨⟩
          · simp [projVec] at hz21
          · simp only [projVec, mul_one] at hc1 hc2
            rw [mul_left_cancel₀ hw2 (hc1.trans hc2.symm)]
          · simp [projVec] at hnz2
        · simp [projVec] at hnz1
    · have hnz1 : (projVec y₁).1 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at ha1 hb1
        have hz2 : (projVec y₁).2.1 = 0 := (mul_eq_zero.mp ha1).resolve_left hw1
        have hz3 : (projVec y₁).2.2 = 0 := (mul_eq_zero.mp hb1).resolve_left hw1
        rcases y₁ with ⟨_, _⟩ | _ | ⟨⟩ <;> simp [projVec] at h0 hz2 hz3
      have hnz2 : (projVec y₂).1 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at ha2 hb2
        have hz2 : (projVec y₂).2.1 = 0 := (mul_eq_zero.mp ha2).resolve_left hw1
        have hz3 : (projVec y₂).2.2 = 0 := (mul_eq_zero.mp hb2).resolve_left hw1
        rcases y₂ with ⟨_, _⟩ | _ | ⟨⟩ <;> simp [projVec] at h0 hz2 hz3
      rcases y₁ with ⟨a₁, b₁⟩ | _ | ⟨⟩
      · rcases y₂ with ⟨a₂, b₂⟩ | _ | ⟨⟩
        · simp only [projVec, mul_one] at ha1 hb1 ha2 hb2
          rw [mul_left_cancel₀ hw1 (ha1.trans ha2.symm),
            mul_left_cancel₀ hw1 (hb1.trans hb2.symm)]
        · simp [projVec] at hnz2
        · simp [projVec] at hnz2
      · simp [projVec] at hnz1
      · simp [projVec] at hnz1

/-- The incidence (Levi) bipartite graph of the projective plane `PG(2, p)` on
`2 * (p^2 + p + 1)` vertices. -/
def leviGraph (p : ℕ) : SimpleGraph (ProjPoint p ⊕ ProjPoint p) where
  Adj u v :=
    match u, v with
    | .inl x, .inr y => dot3 (projVec x) (projVec y) = 0
    | .inr y, .inl x => dot3 (projVec x) (projVec y) = 0
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Every cycle in `leviGraph p` (`p` prime) has length at least `6`,
so `(leviGraph p).egirth ≥ 6`. -/
theorem leviGraph_egirth_ge_six (p : ℕ) [Fact p.Prime] :
    ((6 : ℕ) : ℕ∞) ≤ (leviGraph p).egirth := by
  rw [SimpleGraph.le_egirth]
  intro v c hc
  -- First, `leviGraph p` is bipartite (every edge flips `Sum.isLeft`), so every closed walk has
  -- even length.
  have hpar : ∀ {a b : ProjPoint p ⊕ ProjPoint p} (w : (leviGraph p).Walk a b),
      (a.isLeft = b.isLeft) ↔ Even w.length := by
    intro a b w
    induction w with
    | nil => simp
    | @cons a d b had rest ih =>
        have hflip : a.isLeft ≠ d.isLeft := by
          cases a <;> cases d <;> simp [leviGraph] at had ⊢
        simp only [Walk.length_cons, Nat.even_add_one]
        cases ha : a.isLeft <;> cases hd : d.isLeft <;> cases hb : b.isLeft <;>
          simp_all only [Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_true_eq_false,
            not_false_eq_true, true_iff, false_iff]
  have heven : Even c.length := (hpar c).mp rfl
  have hge3 : 3 ≤ c.length := hc.three_le_length
  -- Exclude length 4 directly via `projPoint_unique_ortho`.
  have hne4 : c.length ≠ 4 := by
    intro hlen4
    cases c with
    | nil => simp at hlen4
    | @cons _ v₁ _ h01 c1 =>
      cases c1 with
      | nil => simp at hlen4
      | @cons _ v₂ _ h12 c2 =>
        cases c2 with
        | nil => simp at hlen4
        | @cons _ v₃ _ h23 c3 =>
          cases c3 with
          | nil => simp at hlen4
          | @cons _ v₄ _ h34 c4 =>
            cases c4 with
            | cons _ _ => simp at hlen4
            | nil =>
              have hnodup : [v₁, v₂, v₃, v].Nodup := by
                have := hc.support_nodup
                simpa [Walk.support_cons] using this
              have hv02 : v ≠ v₂ := by
                intro heq; subst heq; simp at hnodup
              have hv13 : v₁ ≠ v₃ := by
                intro heq; subst heq; simp at hnodup
              cases v with
              | inl x₁ =>
                cases v₁ with
                | inl _ => exact h01
                | inr y₁ =>
                  cases v₂ with
                  | inr _ => exact h12
                  | inl x₂ =>
                    cases v₃ with
                    | inl _ => exact h23
                    | inr y₂ =>
                      have hxne : x₁ ≠ x₂ := fun h ↦ hv02 (congrArg Sum.inl h)
                      have hy_eq : y₁ = y₂ :=
                        projPoint_unique_ortho hxne h01 h34 h12 h23
                      exact hv13 (congrArg Sum.inr hy_eq)
              | inr y₁ =>
                cases v₁ with
                | inr _ => exact h01
                | inl x₁ =>
                  cases v₂ with
                  | inl _ => exact h12
                  | inr y₂ =>
                    cases v₃ with
                    | inr _ => exact h23
                    | inl x₂ =>
                      have hcomm : ∀ a b : ZMod p × ZMod p × ZMod p, dot3 a b = dot3 b a :=
                        fun a b ↦ by simp only [dot3, mul_comm]
                      have hyne : y₁ ≠ y₂ := fun h ↦ hv02 (congrArg Sum.inr h)
                      have hx_eq : x₁ = x₂ :=
                        projPoint_unique_ortho hyne
                          (by rw [hcomm]; exact h01) (by rw [hcomm]; exact h34)
                          (by rw [hcomm]; exact h12) (by rw [hcomm]; exact h23)
                      exact hv13 (congrArg Sum.inl hx_eq)
  obtain ⟨r, hr⟩ := heven
  exact_mod_cast (by omega : 6 ≤ c.length)

private lemma card_projPoint (p : ℕ) [NeZero p] :
    Fintype.card (ProjPoint p) = p ^ 2 + p + 1 := by
  simp only [ProjPoint, Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_unit]
  ring

private lemma card_ortho_lines (p : ℕ) [Fact p.Prime] (x : ProjPoint p) :
    (Finset.univ.filter fun y : ProjPoint p ↦ dot3 (projVec x) (projVec y) = 0).card = p + 1 := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rcases x with ⟨a, b⟩ | c | ⟨⟩
  · -- `u = (1, a, b)`: orthogonal `y` are `inl (x₁, x₂)` with `1 + a x₁ + b x₂ = 0` or
    -- `inr (inl c)` with `a + b c = 0` or `inr (inr ())` with `b = 0`.
    by_cases hb : b = 0
    · subst hb
      by_cases ha : a = 0
      · subst ha
        -- `u = (1, 0, 0)`: `dot3 = 0` iff `y` is `inr (inl c)` (`p`) or `inr (inr ())` (`1`).
        let e : {y : ProjPoint p // dot3 (projVec (Sum.inl (0, 0))) (projVec y) = 0} ≃
            ZMod p ⊕ Unit :=
          { toFun := fun ⟨y, hy⟩ ↦
              match y, hy with
              | .inl _, hy => absurd (by simp [projVec, dot3] at hy) (one_ne_zero (α := ZMod p))
              | .inr z, _ => z
            invFun := fun z ↦ ⟨.inr z, by rcases z with c | ⟨⟩ <;> simp [projVec, dot3]⟩
            left_inv := fun ⟨y, hy⟩ ↦ by
              rcases y with ⟨_, _⟩ | c | ⟨⟩
              · exact absurd (by simp [projVec, dot3] at hy) (one_ne_zero (α := ZMod p))
              · rfl
              · rfl
            right_inv := fun z ↦ by rcases z with c | ⟨⟩ <;> rfl }
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_sum, ZMod.card,
          Fintype.card_unit]
      · -- `u = (1, a, 0)` with `a ≠ 0`: `inl (-a⁻¹, t)` (`p` of them) + `inr (inr ())` (`1`).
        let e : {y : ProjPoint p // dot3 (projVec (Sum.inl (a, 0))) (projVec y) = 0} ≃
            ZMod p ⊕ Unit :=
          { toFun := fun ⟨y, hy⟩ ↦
              match y, hy with
              | .inl (_, t), _ => .inl t
              | .inr (.inl _), hy => absurd (by simpa [projVec, dot3] using hy) ha
              | .inr (.inr ()), _ => .inr ()
            invFun := fun z ↦
              match z with
              | .inl t => ⟨.inl (-a⁻¹, t), by simp [projVec, dot3, mul_inv_cancel₀ ha]⟩
              | .inr () => ⟨.inr (.inr ()), by simp [projVec, dot3]⟩
            left_inv := fun ⟨y, hy⟩ ↦ by
              rcases y with ⟨x₁, t⟩ | c | ⟨⟩
              · apply Subtype.ext
                simp only [projVec, dot3, mul_one, zero_mul, add_zero] at hy
                have hx1 : x₁ = -a⁻¹ := by
                  have h1 : a * x₁ = -1 := eq_neg_of_add_eq_zero_right hy
                  calc x₁ = a⁻¹ * (a * x₁) := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
                    _ = a⁻¹ * (-1) := by rw [h1]
                    _ = -a⁻¹ := by ring
                dsimp only
                rw [hx1]
              · exact absurd (by simpa [projVec, dot3] using hy) ha
              · rfl
            right_inv := fun z ↦ by rcases z with t | ⟨⟩ <;> rfl }
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_sum, ZMod.card,
          Fintype.card_unit]
    · -- `u = (1, a, b)`, `b ≠ 0`: `inl (t, -b⁻¹*(1+a*t))` (`p`) + `inr (inl (-b⁻¹*a))` (`1`).
      let e : {y : ProjPoint p // dot3 (projVec (Sum.inl (a, b))) (projVec y) = 0} ≃
          ZMod p ⊕ Unit :=
        { toFun := fun ⟨y, hy⟩ ↦
            match y, hy with
            | .inl (t, _), _ => .inl t
            | .inr (.inl _), _ => .inr ()
            | .inr (.inr ()), hy => absurd (by simpa [projVec, dot3] using hy) hb
          invFun := fun z ↦
            match z with
            | .inl t => ⟨.inl (t, -b⁻¹ * (1 + a * t)), by
                simp only [projVec, dot3, mul_one]
                have : b * (-b⁻¹ * (1 + a * t)) = -(1 + a * t) := by
                  rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hb]; ring
                rw [this]; ring⟩
            | .inr () => ⟨.inr (.inl (-b⁻¹ * a)), by
                simp only [projVec, dot3, mul_zero, zero_add, mul_one]
                have : b * (-b⁻¹ * a) = -a := by
                  rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hb]; ring
                rw [this]; ring⟩
          left_inv := fun ⟨y, hy⟩ ↦ by
            rcases y with ⟨t, x₂⟩ | c | ⟨⟩
            · apply Subtype.ext
              simp only [projVec, dot3, mul_one] at hy
              have hx2 : x₂ = -b⁻¹ * (1 + a * t) := by
                have h1 : b * x₂ = -(1 + a * t) := eq_neg_of_add_eq_zero_right hy
                calc x₂ = b⁻¹ * (b * x₂) := by rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
                  _ = b⁻¹ * (-(1 + a * t)) := by rw [h1]
                  _ = -b⁻¹ * (1 + a * t) := by ring
              dsimp only
              rw [hx2]
            · apply Subtype.ext
              simp only [projVec, dot3, mul_zero, zero_add, mul_one] at hy
              have hc : c = -b⁻¹ * a := by
                have h1 : b * c = -a := eq_neg_of_add_eq_zero_right hy
                calc c = b⁻¹ * (b * c) := by rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
                  _ = b⁻¹ * (-a) := by rw [h1]
                  _ = -b⁻¹ * a := by ring
              dsimp only
              rw [hc]
            · exact absurd (by simpa [projVec, dot3] using hy) hb
          right_inv := fun z ↦ by rcases z with t | ⟨⟩ <;> rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_sum, ZMod.card,
        Fintype.card_unit]
  · -- `u = (0, 1, c)`: `inl (-c * t, t)` (`p`) + `inr (inr ())` or `inr (inl (-c⁻¹))` (`1`).
    by_cases hc : c = 0
    · subst hc
      let e : {y : ProjPoint p // dot3 (projVec (Sum.inr (Sum.inl 0))) (projVec y) = 0} ≃
          ZMod p ⊕ Unit :=
        { toFun := fun ⟨y, hy⟩ ↦
            match y, hy with
            | .inl (_, t), _ => .inl t
            | .inr (.inl _), hy =>
                absurd (by simp [projVec, dot3] at hy) (one_ne_zero (α := ZMod p))
            | .inr (.inr ()), _ => .inr ()
          invFun := fun z ↦
            match z with
            | .inl t => ⟨.inl (0, t), by simp [projVec, dot3]⟩
            | .inr () => ⟨.inr (.inr ()), by simp [projVec, dot3]⟩
          left_inv := fun ⟨y, hy⟩ ↦ by
            rcases y with ⟨a, t⟩ | c' | ⟨⟩
            · apply Subtype.ext
              have ha0 : a = 0 := by simpa [projVec, dot3] using hy
              dsimp only; rw [ha0]
            · exact absurd (by simp [projVec, dot3] at hy) (one_ne_zero (α := ZMod p))
            · rfl
          right_inv := fun z ↦ by rcases z with t | ⟨⟩ <;> rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_sum, ZMod.card,
        Fintype.card_unit]
    · let e : {y : ProjPoint p // dot3 (projVec (Sum.inr (Sum.inl c))) (projVec y) = 0} ≃
          ZMod p ⊕ Unit :=
        { toFun := fun ⟨y, hy⟩ ↦
            match y, hy with
            | .inl (_, t), _ => .inl t
            | .inr (.inl _), _ => .inr ()
            | .inr (.inr ()), hy => absurd (by simpa [projVec, dot3] using hy) hc
          invFun := fun z ↦
            match z with
            | .inl t => ⟨.inl (-c * t, t), by simp [projVec, dot3]⟩
            | .inr () => ⟨.inr (.inl (-c⁻¹)), by
                simp only [projVec, dot3, mul_zero, zero_add, one_mul, mul_neg,
                  mul_inv_cancel₀ hc, add_neg_cancel]⟩
          left_inv := fun ⟨y, hy⟩ ↦ by
            rcases y with ⟨a, t⟩ | c' | ⟨⟩
            · apply Subtype.ext
              simp only [projVec, dot3, zero_mul, zero_add, one_mul] at hy
              have ha : a = -c * t := by
                have := eq_neg_of_add_eq_zero_left hy; linear_combination this
              dsimp only
              rw [ha]
            · apply Subtype.ext
              simp only [projVec, dot3, mul_zero, zero_add, one_mul] at hy
              have hc' : c' = -c⁻¹ := by
                have h1 : c * c' = -1 := eq_neg_of_add_eq_zero_right hy
                calc c' = c⁻¹ * (c * c') := by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
                  _ = c⁻¹ * (-1) := by rw [h1]
                  _ = -c⁻¹ := by ring
              dsimp only
              rw [hc']
            · exact absurd (by simpa [projVec, dot3] using hy) hc
          right_inv := fun z ↦ by rcases z with t | ⟨⟩ <;> rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_sum, ZMod.card,
        Fintype.card_unit]
  · -- `u = (0, 0, 1)`: `inl (t, 0)` (`p`) + `inr (inl 0)` (`1`).
    let e : {y : ProjPoint p // dot3 (projVec (Sum.inr (Sum.inr ()))) (projVec y) = 0} ≃
        ZMod p ⊕ Unit :=
      { toFun := fun ⟨y, hy⟩ ↦
          match y, hy with
          | .inl (t, _), _ => .inl t
          | .inr (.inl _), _ => .inr ()
          | .inr (.inr ()), hy => absurd (by simp [projVec, dot3] at hy) (one_ne_zero (α := ZMod p))
        invFun := fun z ↦
          match z with
          | .inl t => ⟨.inl (t, 0), by simp [projVec, dot3]⟩
          | .inr () => ⟨.inr (.inl 0), by simp [projVec, dot3]⟩
        left_inv := fun ⟨y, hy⟩ ↦ by
          rcases y with ⟨t, b⟩ | c | ⟨⟩
          · apply Subtype.ext
            have hb0 : b = 0 := by simpa [projVec, dot3] using hy
            dsimp only; rw [hb0]
          · apply Subtype.ext
            have hc0 : c = 0 := by simpa [projVec, dot3] using hy
            dsimp only; rw [hc0]
          · exact absurd (by simp [projVec, dot3] at hy) (one_ne_zero (α := ZMod p))
        right_inv := fun z ↦ by rcases z with t | ⟨⟩ <;> rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_sum, ZMod.card,
      Fintype.card_unit]

/-- Exact edge count of the projective-plane Levi graph `PG(2, p)`: `(p + 1) * (p^2 + p + 1)`. -/
theorem leviGraph_card_edges (p : ℕ) [Fact p.Prime] [Fintype (leviGraph p).edgeSet] :
    (leviGraph p).edgeFinset.card = (p + 1) * (p ^ 2 + p + 1) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  -- Bijection between `(leviGraph p).edgeSet` and `Σ x, {y // dot3 (projVec x) (projVec y) = 0}`.
  let S : Finset (ProjPoint p × ProjPoint p) :=
    Finset.univ.filter fun xy ↦ dot3 (projVec xy.1) (projVec xy.2) = 0
  have hS_card : S.card = (p + 1) * (p ^ 2 + p + 1) := by
    have h1 : S.card = ∑ x : ProjPoint p,
        (Finset.univ.filter fun y : ProjPoint p ↦ dot3 (projVec x) (projVec y) = 0).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.card_filter]
    rw [h1]
    simp_rw [card_ortho_lines p]
    rw [Finset.sum_const, Finset.card_univ, card_projPoint p, smul_eq_mul, mul_comm]
  have himg : (leviGraph p).edgeFinset =
      S.image (fun xy ↦ s(Sum.inl xy.1, Sum.inr xy.2)) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image]
      constructor
      · intro hadj
        cases u <;> cases v
        · exact False.elim hadj
        · rename_i x y
          exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
        · rename_i y x
          exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, Sym2.eq_swap⟩
        · exact False.elim hadj
      · rintro ⟨⟨x, y⟩, hmem, heq⟩
        have hdot : dot3 (projVec x) (projVec y) = 0 := (Finset.mem_filter.mp hmem).2
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hdot
        · exact hdot
  have hinj : Set.InjOn (fun xy : ProjPoint p × ProjPoint p ↦ s(Sum.inl xy.1, Sum.inr xy.2))
      (S : Set (ProjPoint p × ProjPoint p)) := by
    rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · exact absurd h1 (by simp)
  rw [himg, Finset.card_image_of_injOn hinj, hS_card]

/-- **Lemma 5 (`lemma:+2`, `main.tex:882`)**:
for every `n ≥ 14`, there exists an `n`-vertex simple graph `F` of girth at least `6` having at
least `(1 / 64) * n ^ (3 / 2)` edges (explicitly embedded from `PG(2, p)` via Bertrand's
postulate). -/
theorem lemma_plus2 {n : ℕ} (hn : 14 ≤ n) :
    ∃ F : SimpleGraph (Fin n),
      ((6 : ℕ) : ℕ∞) ≤ F.egirth ∧
      ∀ [Fintype F.edgeSet], (1 / 64 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) ≤ (F.edgeFinset.card : ℝ) := by
  classical
  -- Find a prime `p` with `2 * (p^2 + p + 1) ≤ n` and `n ≤ 16 * p^2`.
  have hex_prime : ∃ p : ℕ, p.Prime ∧ 2 * (p ^ 2 + p + 1) ≤ n ∧ n ≤ 16 * p ^ 2 := by
    let m := Nat.sqrt (n / 2)
    by_cases hm3 : 3 ≤ m
    · let r := (m - 1) / 2
      have hr : r ≠ 0 := by omega
      obtain ⟨p, hp, hrp, hp2r⟩ := Nat.exists_prime_lt_and_le_two_mul r hr
      refine ⟨p, hp, ?_, ?_⟩
      · have hpm : p + 1 ≤ m := by omega
        have hmsq : m * m ≤ n / 2 := Nat.sqrt_le (n / 2)
        have h1 : p ^ 2 + p + 1 ≤ m * m := by nlinarith
        omega
      · have h2p : m ≤ 2 * p := by omega
        have hn_lt : n / 2 < (m + 1) * (m + 1) := Nat.lt_succ_sqrt (n / 2)
        have hm1 : 3 * (m + 1) ≤ 4 * m := by omega
        have h9 : 9 * ((m + 1) * (m + 1)) ≤ 16 * (m * m) := by nlinarith
        have h2 : n ≤ 2 * ((m + 1) * (m + 1)) := by omega
        nlinarith
    · refine ⟨2, Nat.prime_two, by omega, ?_⟩
      have hn_lt : n / 2 < (m + 1) * (m + 1) := Nat.lt_succ_sqrt (n / 2)
      have hm_le : m ≤ 2 := by omega
      have : n / 2 < 9 := lt_of_lt_of_le hn_lt (by nlinarith)
      omega
  obtain ⟨p, hp, hverts, hnsq⟩ := hex_prime
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let Vp := ProjPoint p ⊕ ProjPoint p
  have hcard_Vp : Fintype.card Vp = 2 * (p ^ 2 + p + 1) := by
    simp only [Vp, Fintype.card_sum, card_projPoint p]; ring
  let emb : Vp ↪ Fin n :=
    (Fintype.equivFinOfCardEq hcard_Vp).toEmbedding.trans (Fin.castLEEmb hverts)
  -- Push `leviGraph p` forward along `emb : Vp ↪ Fin n`.
  let F : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ ∃ a b : Vp, emb a = u ∧ emb b = v ∧ (leviGraph p).Adj a b
      symm := ⟨fun u v ⟨a, b, ha, hb, hadj⟩ ↦ ⟨b, a, hb, ha, hadj.symm⟩⟩
      loopless := ⟨fun u ⟨a, b, ha, hb, hadj⟩ ↦
        (leviGraph p).loopless.irrefl a (emb.injective (ha.trans hb.symm) ▸ hadj)⟩ }
  refine ⟨F, ?_, ?_⟩
  · -- Girth of `F` is `≥ 6` since every cycle pulls back to a cycle in `leviGraph p`.
    rw [SimpleGraph.le_egirth]
    intro v c hc
    have hex_pre : ∃ a : Vp, emb a = v := by
      cases c with
      | nil => exact absurd rfl hc.ne_nil
      | cons hadj _ => obtain ⟨a, _, ha, _, _⟩ := hadj; exact ⟨a, ha⟩
    have hpull : ∀ {x y : Fin n} (w : F.Walk x y) (ax ay : Vp),
        emb ax = x → emb ay = y →
        ∃ w' : (leviGraph p).Walk ax ay,
          w'.support.map emb = w.support ∧ w'.edges.map (Sym2.map emb) = w.edges ∧
          w'.length = w.length := by
      intro x y w
      induction w with
      | nil =>
          intro ax ay hax hay
          have hxy : ax = ay := emb.injective (hax.trans hay.symm)
          subst hxy
          exact ⟨.nil, by simp [hax], rfl, rfl⟩
      | @cons x z y hxz rest ih =>
          intro ax ay hax hay
          obtain ⟨a', b', ha', hb', hadj⟩ := hxz
          have ha_eq : ax = a' := emb.injective (hax.trans ha'.symm)
          subst ha_eq
          obtain ⟨q', hsupp, hedges, hlen⟩ := ih b' ay hb' hay
          refine ⟨.cons hadj q', by simp [Walk.support_cons, hax, hsupp],
            by simp [Walk.edges_cons, hax, hb', hedges], by simp [hlen]⟩
    obtain ⟨a, ha⟩ := hex_pre
    obtain ⟨c', hsupp, hedges, hlen⟩ := hpull c a a ha ha
    have hc'_cyc : c'.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · exact List.Nodup.of_map _ (hedges.symm ▸ hc.edges_nodup)
      · intro hnil
        have hlen0 : c'.length = 0 := by cases c' <;> simp_all
        have hc0 : c.length = 0 := hlen ▸ hlen0
        cases c with
        | nil => exact hc.ne_nil rfl
        | cons _ _ => simp at hc0
      · have htail : c'.support.tail.map emb = c.support.tail := by
          simpa [List.map_tail] using congrArg List.tail hsupp
        exact List.Nodup.of_map _ (htail.symm ▸ hc.support_nodup)
    have hge := (SimpleGraph.le_egirth.mp (leviGraph_egirth_ge_six p)) a c' hc'_cyc
    rwa [hlen] at hge
  · intro _
    -- Edge count of `F` equals `(leviGraph p).edgeFinset.card = (p + 1) * (p^2 + p + 1)`.
    have hcard_eq : F.edgeFinset.card = (p + 1) * (p ^ 2 + p + 1) := by
      have himg : F.edgeFinset = (leviGraph p).edgeFinset.image (Sym2.map emb) := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image]
          constructor
          · rintro ⟨a, b, rfl, rfl, hadj⟩
            exact ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩
          · rintro ⟨e', he', heq⟩
            induction e' using Sym2.ind with
            | _ a b =>
              have hadj : (leviGraph p).Adj a b := SimpleGraph.mem_edgeFinset.mp he'
              change s(emb a, emb b) = s(u, v) at heq
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨a, b, rfl, rfl, hadj⟩
              · exact ⟨b, a, rfl, rfl, hadj.symm⟩
      have hinj : Function.Injective (Sym2.map emb) := Sym2.map.injective emb.injective
      rw [himg, Finset.card_image_of_injective _ hinj, leviGraph_card_edges p]
    rw [hcard_eq]
    have hnR : (n : ℝ) ≤ 16 * (p : ℝ) ^ 2 := by exact_mod_cast hnsq
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hpow : (n : ℝ) ^ (3 / 2 : ℝ) ≤ 64 * (p : ℝ) ^ 3 := by
      calc (n : ℝ) ^ (3 / 2 : ℝ)
          ≤ (16 * (p : ℝ) ^ 2) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg n) hnR (by norm_num)
        _ = (16 : ℝ) ^ (3 / 2 : ℝ) * ((p : ℝ) ^ 2) ^ (3 / 2 : ℝ) :=
            Real.mul_rpow (by norm_num) (sq_nonneg _)
        _ = 64 * (p : ℝ) ^ 3 := by
            have h16 : (16 : ℝ) ^ (3 / 2 : ℝ) = 64 := by
              rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
              norm_num
            have hp3 : ((p : ℝ) ^ 2) ^ (3 / 2 : ℝ) = (p : ℝ) ^ 3 := by
              rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_mul hp_nn]
              norm_num
            rw [h16, hp3]
    have hcard_ge : (p : ℝ) ^ 3 ≤ (((p + 1) * (p ^ 2 + p + 1) : ℕ) : ℝ) := by
      push_cast; nlinarith
    linarith

/-- **Theorem 8 (`thm:+2l`, `main.tex:874`)**:
for every `n ≥ 14`, `s ≥ 2`, and every subgraph-outputting randomized blackboard protocol `P`
computing a `+2`-spanner (or a `3`-spanner) with probability `≥ 2 / 3` under duplication:
`(2 / 3) * s ^ ((1 / 64) * n ^ (3 / 2)) ≤ 2 ^ P.cost` and `(1 / 3) * s ≤ P.cost`
(`Ω(s + n^{3/2} log s)`). -/
theorem thm_plus2_lower {n s : ℕ} (hn : 14 ≤ n) (hs : 2 ≤ s)
    (P : RandomizedBlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)))
    (hsub : ∀ r (D : DistributedGraph s (Fin n)), (P.proto r).run D ≤ D.unionGraph)
    (hsucc : (∀ D : DistributedGraph s (Fin n),
        (2 / 3 : ℝ) ≤ P.probSatisfies D (fun H ↦ D.unionGraph.IsAdditiveSpanner 2 H)) ∨
      (∀ D : DistributedGraph s (Fin n),
        (2 / 3 : ℝ) ≤ P.probSatisfies D (fun H ↦ D.unionGraph.IsMultSpanner 3 H))) :
    (2 / 3 : ℝ) * (s : ℝ) ^ ((1 / 64 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) ≤ (2 : ℝ) ^ P.cost ∧
      (1 / 3 : ℝ) * (s : ℝ) ≤ (P.cost : ℝ) := by
  classical
  obtain ⟨F, hFgirth, hFcard⟩ := lemma_plus2 hn
  have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
  have hpow_mono : (s : ℝ) ^ ((1 / 64 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) ≤
      (s : ℝ) ^ F.edgeFinset.card := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hs1 hFcard
  let E0 : SimpleGraph (Fin n) :=
    SimpleGraph.fromEdgeSet {s((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n))}
  have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; norm_num at this
  have hu_bot : DistributedGraph.unionGraph (fun _ : Fin s ↦ (⊥ : SimpleGraph (Fin n))) = ⊥ := by
    ext a b; simp [DistributedGraph.unionGraph_adj]
  have hu_E0 : ∀ j : Fin s,
      DistributedGraph.unionGraph (fun i : Fin s ↦ if i = j then E0 else ⊥) = E0 := fun j ↦
    unionGraph_single_site j E0
  rcases hsucc with hadd | hmult
  · have hlb := lemma_lb hs F (fun G H ↦ G.IsAdditiveSpanner 2 H)
      (fun H hsp ↦ eq_of_isAdditiveSpanner_of_egirth_ge (k := 2)
        (le_trans (by norm_num) hFgirth) (by simpa using hsp))
      P hsub hadd
    refine ⟨(mul_le_mul_of_nonneg_left hpow_mono (by norm_num)).trans hlb.1, ?_⟩
    have h1 := randomized_bb_cost_ge_sites (by omega : 0 < s) P
      (fun G H ↦ G.IsAdditiveSpanner 2 H) E0
      (spanner_sep_single_edge hne01 (fun G H ↦ G.IsAdditiveSpanner 2 H)
        (fun _ _ h ↦ h.1) (fun _ _ h hr ↦ (h.2 _ _ hr).1)) (q := 2 / 3)
      (by have h := hadd (fun _ ↦ ⊥); rwa [hu_bot] at h)
      (fun j ↦ by have h := hadd (fun i ↦ if i = j then E0 else ⊥); rwa [hu_E0 j] at h)
    linarith
  · have hFg5 : ((2 * 2 + 1 : ℕ) : ℕ∞) ≤ F.egirth := le_trans (by norm_num) hFgirth
    have hlb := lemma_lb hs F (fun G H ↦ G.IsMultSpanner 3 H)
      (fun H hsp ↦ eq_of_isMultSpanner_of_egirth_ge (k := 2) (by omega) hFg5
        (by norm_num; exact hsp))
      P hsub hmult
    refine ⟨(mul_le_mul_of_nonneg_left hpow_mono (by norm_num)).trans hlb.1, ?_⟩
    have h1 := randomized_bb_cost_ge_sites (by omega : 0 < s) P
      (fun G H ↦ G.IsMultSpanner 3 H) E0
      (spanner_sep_single_edge hne01 (fun G H ↦ G.IsMultSpanner 3 H)
        (fun _ _ h ↦ h.1) (fun _ _ h hr ↦ (h.2 _ _ hr).1)) (q := 2 / 3)
      (by have h := hmult (fun _ ↦ ⊥); rwa [hu_bot] at h)
      (fun j ↦ by have h := hmult (fun i ↦ if i = j then E0 else ⊥); rwa [hu_E0 j] at h)
    linarith

/-- **Theorem 9 (`thm:+2l-non`, `main.tex:900`)**:
for every `n ≥ 14`, `s ≥ 1`, and every randomized blackboard protocol `P` (arbitrary two-sided
error) computing a `+2`-spanner (or a `3`-spanner) with probability `≥ 2 / 3` on every
non-duplication instance:
`(2 / 3) * 2 ^ ((1 / 64) * n ^ (3 / 2)) ≤ 2 ^ P.cost` and `(1 / 3) * s ≤ P.cost`
(`Ω(s + n^{3/2})`). -/
theorem thm_plus2_lower_non {n s : ℕ} (hn : 14 ≤ n) (hs : 0 < s)
    (P : RandomizedBlackboardProtocol s (fun _ ↦ SimpleGraph (Fin n)) (SimpleGraph (Fin n)))
    (hsucc : (∀ D : DistributedGraph s (Fin n), D.IsNonDuplication →
        (2 / 3 : ℝ) ≤ P.probSatisfies D (fun H ↦ D.unionGraph.IsAdditiveSpanner 2 H)) ∨
      (∀ D : DistributedGraph s (Fin n), D.IsNonDuplication →
        (2 / 3 : ℝ) ≤ P.probSatisfies D (fun H ↦ D.unionGraph.IsMultSpanner 3 H))) :
    (2 / 3 : ℝ) * (2 : ℝ) ^ ((1 / 64 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) ≤ (2 : ℝ) ^ P.cost ∧
      (1 / 3 : ℝ) * (s : ℝ) ≤ (P.cost : ℝ) := by
  classical
  obtain ⟨F, hFgirth, hFcard⟩ := lemma_plus2 hn
  have hpow_mono : (2 : ℝ) ^ ((1 / 64 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) ≤
      (2 : ℝ) ^ F.edgeFinset.card := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hFcard
  let E0 : SimpleGraph (Fin n) :=
    SimpleGraph.fromEdgeSet {s((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n))}
  have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; norm_num at this
  have hnd_bot : DistributedGraph.IsNonDuplication (fun _ : Fin s ↦ (⊥ : SimpleGraph (Fin n))) := by
    rw [DistributedGraph.isNonDuplication_iff]; intro _ _ _ _ _ h; exact False.elim h
  have hu_bot : DistributedGraph.unionGraph (fun _ : Fin s ↦ (⊥ : SimpleGraph (Fin n))) = ⊥ := by
    ext a b; simp [DistributedGraph.unionGraph_adj]
  have hnd_E0 : ∀ j : Fin s,
      DistributedGraph.IsNonDuplication (fun i : Fin s ↦ if i = j then E0 else ⊥) := fun j ↦ by
    rw [DistributedGraph.isNonDuplication_iff]
    intro i₁ i₂ hij _ _ h1 h2
    split_ifs at h1 h2 with c1 c2
    · exact hij (c1.trans c2.symm)
    · exact h2
    · exact h1
    · exact h1
  have hu_E0 : ∀ j : Fin s,
      DistributedGraph.unionGraph (fun i : Fin s ↦ if i = j then E0 else ⊥) = E0 := fun j ↦
    unionGraph_single_site j E0
  rcases hsucc with hadd | hmult
  · have hlb := lemma_lb_non hs F (fun G H ↦ G.IsAdditiveSpanner 2 H)
      (fun G hGF H hsp ↦ eq_of_isAdditiveSpanner_of_egirth_ge (k := 2)
        (le_trans (by norm_num) (hFgirth.trans (egirth_ge_of_le hGF))) (by simpa using hsp))
      P hadd
    refine ⟨(mul_le_mul_of_nonneg_left hpow_mono (by norm_num)).trans hlb.1, ?_⟩
    have h1 := randomized_bb_cost_ge_sites hs P (fun G H ↦ G.IsAdditiveSpanner 2 H) E0
      (spanner_sep_single_edge hne01 (fun G H ↦ G.IsAdditiveSpanner 2 H)
        (fun _ _ h ↦ h.1) (fun _ _ h hr ↦ (h.2 _ _ hr).1)) (q := 2 / 3)
      (by have h := hadd (fun _ ↦ ⊥) hnd_bot; rwa [hu_bot] at h)
      (fun j ↦ by have h := hadd (fun i ↦ if i = j then E0 else ⊥) (hnd_E0 j); rwa [hu_E0 j] at h)
    linarith
  · have hFg5 : ((2 * 2 + 1 : ℕ) : ℕ∞) ≤ F.egirth := le_trans (by norm_num) hFgirth
    have hlb := lemma_lb_non hs F (fun G H ↦ G.IsMultSpanner 3 H)
      (fun G hGF H hsp ↦ eq_of_isMultSpanner_of_egirth_ge (k := 2) (by omega)
        (hFg5.trans (egirth_ge_of_le hGF)) (by norm_num; exact hsp))
      P hmult
    refine ⟨(mul_le_mul_of_nonneg_left hpow_mono (by norm_num)).trans hlb.1, ?_⟩
    have h1 := randomized_bb_cost_ge_sites hs P (fun G H ↦ G.IsMultSpanner 3 H) E0
      (spanner_sep_single_edge hne01 (fun G H ↦ G.IsMultSpanner 3 H)
        (fun _ _ h ↦ h.1) (fun _ _ h hr ↦ (h.2 _ _ hr).1)) (q := 2 / 3)
      (by have h := hmult (fun _ ↦ ⊥) hnd_bot; rwa [hu_bot] at h)
      (fun j ↦ by have h := hmult (fun i ↦ if i = j then E0 else ⊥) (hnd_E0 j); rwa [hu_E0 j] at h)
    linarith

end ProjectivePlaneLowerBounds

/-! ### 4. Formalization Note Witness (`main.tex:908`): Single-Edge `+k`-Spanners -/

section FormalizationNoteWitness

/-- **Formalization Note Witness (`main.tex:908`)**:
if an `n`-vertex graph `F` has no proper `+k`-spanner (`∀ H, F.IsAdditiveSpanner k H → H = F`),
then `F` must have extended girth at least `k + 3`, and consequently (for `k ≥ 2`) at most
`mooreEdgeCap n ((k + 2) / 2)` edges (`O(n^{1 + 1 / ⌊(k + 2) / 2⌋})`, which is `O(n^{5/4})` for
`k ≥ 6`, strictly below `n^{4/3 - o(1)}`). Hence the `Ω(s + n^{4/3 - o(1)} log s)` lower bound
(`thm:+kl`, `thm:+kl-non`) relies on the bundle generalization (`lemma_lb_bundles`,
`lemma_lb_non_bundles`) applied to the Abboud–Bodwin construction (`AbboudBodwin.lean`) rather than
on a single-edge critical graph. -/
theorem no_proper_plus_k_spanner_edge_bound {n k : ℕ} (F : SimpleGraph (Fin n))
    [Fintype F.edgeSet]
    (huniq : ∀ H : SimpleGraph (Fin n), F.IsAdditiveSpanner (k : ℝ) H → H = F) :
    ((k + 3 : ℕ) : ℕ∞) ≤ F.egirth ∧
      (2 ≤ k → F.edgeFinset.card ≤ mooreEdgeCap n ((k + 2) / 2)) := by
  classical
  have hgirth : ((k + 3 : ℕ) : ℕ∞) ≤ F.egirth := by
    rw [SimpleGraph.le_egirth]
    intro v c hc
    by_contra hlt
    push Not at hlt
    have hclen : c.length ≤ k + 2 := by
      have : c.length < k + 3 := Nat.cast_lt.mp hlt
      omega
    -- Peel the first edge `(v, u)` of the cycle `c = .cons hvu rest`.
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ u _ hvu rest =>
      have hnot_mem : s(v, u) ∉ rest.edges := by
        have hnd := hc.edges_nodup
        rw [Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1
      let H : SimpleGraph (Fin n) := F.deleteEdges {s(v, u)}
      have hHF : H ≤ F := SimpleGraph.deleteEdges_le _
      have hsub : ∀ {a b : Fin n} (w : F.Walk a b), s(v, u) ∉ w.edges →
          ∃ w' : H.Walk a b, w'.length = w.length := by
        intro a b w
        induction w with
        | nil => intro _; exact ⟨.nil, rfl⟩
        | @cons a d b had q ih =>
            intro hnm
            rw [Walk.edges_cons, List.mem_cons, not_or] at hnm
            obtain ⟨q', hq'⟩ := ih hnm.2
            have hadH : H.Adj a d := ⟨had, by simp [Ne.symm hnm.1]⟩
            exact ⟨.cons hadH q', by simp [hq']⟩
      obtain ⟨r', hr'len⟩ := hsub rest hnot_mem
      have hrest_le : rest.length ≤ k + 1 := by
        simp only [Walk.length_cons] at hclen; omega
      have hsp : F.IsAdditiveSpanner (k : ℝ) H := by
        refine ⟨hHF, fun a b hr ↦ ?_⟩
        obtain ⟨p, hplen⟩ := hr.exists_walk_length_eq_dist
        let q := p.toPath
        have hq_len : q.1.length ≤ F.dist a b := hplen ▸ p.length_bypass_le_length
        have hreplace : ∀ {x y : Fin n} (w : F.Walk x y), w.edges.Nodup →
            ∃ w' : H.Walk x y, w'.length ≤ w.length + k := by
          intro x y w
          induction w with
          | nil => intro _; exact ⟨.nil, Nat.le_add_right _ _⟩
          | @cons x d y hxd tl ih =>
              intro hnd
              rw [Walk.edges_cons, List.nodup_cons] at hnd
              by_cases heq : s(x, d) = s(v, u)
              · have hnd1 := hnd.1
                have hnot_tl : s(v, u) ∉ tl.edges := by rwa [heq] at hnd1
                obtain ⟨tl', htl'⟩ := hsub tl hnot_tl
                rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · refine ⟨r'.reverse.append tl', ?_⟩
                  rw [Walk.length_append, Walk.length_reverse, hr'len, htl', Walk.length_cons]
                  omega
                · refine ⟨r'.append tl', ?_⟩
                  rw [Walk.length_append, hr'len, htl', Walk.length_cons]
                  omega
              · obtain ⟨tl', htl'⟩ := ih hnd.2
                have hxdH : H.Adj x d := ⟨hxd, by simp [heq]⟩
                refine ⟨.cons hxdH tl', ?_⟩
                simp only [Walk.length_cons]
                omega
        obtain ⟨w', hw'len⟩ := hreplace q.1 q.2.edges_nodup
        refine ⟨⟨w'⟩, ?_⟩
        have hd_le : H.dist a b ≤ F.dist a b + k :=
          (SimpleGraph.dist_le w').trans (hw'len.trans (Nat.add_le_add_right hq_len k))
        change (H.dist a b : ℝ) ≤ (F.dist a b : ℝ) + (k : ℝ)
        exact_mod_cast hd_le
      have hHF_eq : H = F := huniq H hsp
      have hnot_H : ¬ H.Adj v u := by simp [H, SimpleGraph.deleteEdges_adj]
      rw [hHF_eq] at hnot_H
      exact hnot_H hvu
  refine ⟨hgirth, fun hk2 ↦ ?_⟩
  have hle_g : ((2 * ((k + 2) / 2) + 1 : ℕ) : ℕ∞) ≤ F.egirth :=
    le_trans (by exact_mod_cast (by omega : 2 * ((k + 2) / 2) + 1 ≤ k + 3)) hgirth
  exact card_edgeFinset_le_mooreEdgeCap (by omega : 1 ≤ (k + 2) / 2) F hle_g

end FormalizationNoteWitness

end Papers.arxiv_2302_09652
