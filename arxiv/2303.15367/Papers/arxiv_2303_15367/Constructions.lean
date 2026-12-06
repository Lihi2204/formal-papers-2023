module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoin Hurley, François Pirot, "Uniformly
   Random Colourings of Sparse Graphs", arXiv:2303.15367 (v1), https://arxiv.org/abs/2303.15367,
   DOI: https://doi.org/10.1145/3564246.3585242. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2303_15367.Defs

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# High-Girth Regular Graph Constructions with Frozen Colourings

Formalization of Section 3.4 (`sec:constructions`) of Hurley and Pirot, *Uniformly Random
Colourings of Sparse Graphs* (`arXiv:2303.15367v1`), under standard Lean axioms.

## Main declarations

- `exists_regular_highGirth_frozen_coloring`: for every `d, g ≥ 3`, a nonempty `d`-regular graph
  of extended girth at least `g` with a proper `(d + 1)`-colouring where every vertex is
  `1`-frozen, constructed via a finite congruence quotient of a free subgroup of `SL₂(ℤ)` lifting
  `K_{d+1}`.
- `exists_regular_highGirth_linear_frozen_whp`: for every `g, d ≥ 3` and large admissible `n`
  (`Even (d * n)`), a `d`-regular `n`-vertex `(d + 1)`-colourable graph of extended girth at least
  `g` whose uniform `(d + 1)`-colouring has at least `c * n` `1`-frozen vertices with probability
  at least `1 - exp (-c' * n)`.
- `exists_regular_highGirth_linear_frozen_card_ratio`: counting-ratio form over
  `G.Coloring (Fin (d + 1))`.
- `exists_regular_highGirth_linear_frozen_tendsto`: asymptotic `Filter.Tendsto` w.h.p. corollary.

## Source correspondence

Corresponds to `HuPi23.tex` (`arXiv:2303.15367v1`), Section 3.4
(`\label{sec:constructions}`, L880-901):
- `\label{prop:k-lift}` (L886-889, citing Bonamy-Bousquet-Perarnau 2021):
  `exists_regular_highGirth_frozen_coloring`.
- `\label{prop:frozen}` (L891-901): `exists_regular_highGirth_linear_frozen_whp`,
  `exists_regular_highGirth_linear_frozen_card_ratio`,
  `exists_regular_highGirth_linear_frozen_tendsto`.
-/

public section

open MeasureTheory ProbabilityTheory SimpleGraph Finset
open scoped ProbabilityTheory BigOperators

namespace Papers.arxiv_2303_15367

/-! ### Shared Graph Transfer Helpers -/

section GraphHelpers

private lemma isCycle_of_map_walk {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) {u : V} {w : H.Walk (f u) (f u)} {q : G.Walk u u}
    (hw : w.IsCycle) (hlen : q.length = w.length)
    (hsupp : q.support.map f = w.support) (hedges : q.edges.map (Sym2.map f) = w.edges) :
    q.IsCycle :=
  ⟨⟨⟨List.Nodup.of_map _ (hedges.symm ▸ hw.edges_nodup)⟩, fun hnil ↦ by
      subst hnil; have := hw.three_le_length; simp at hlen; omega⟩,
    List.Nodup.of_map _ ((by rw [← hsupp, List.map_tail] :
      q.support.tail.map f = w.support.tail) ▸ hw.support_nodup)⟩

private lemma lift_walk_of_embed {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (Q : W → Prop) (E : Sym2 W → Prop)
    (hstep : ∀ {u : V} {w : W}, H.Adj (f u) w → Q w → E s(f u, w) →
      ∃ v : V, w = f v ∧ G.Adj u v)
    {x y : W} (p : H.Walk x y) {u : V} (hx : x = f u)
    (hQ : ∀ w ∈ p.support, Q w) (hE : ∀ e ∈ p.edges, E e) :
    ∃ (v : V) (q : G.Walk u v), y = f v ∧ q.length = p.length ∧
      q.support.map f = p.support ∧ q.edges.map (Sym2.map f) = p.edges := by
  induction p generalizing u with
  | nil => exact ⟨u, .nil, hx, rfl, by simp [hx], rfl⟩
  | @cons a b c h rest ih =>
    subst hx
    obtain ⟨u', rfl, hadj⟩ := hstep h (hQ b (List.mem_cons_of_mem _ rest.start_mem_support))
      (hE _ (by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self ..))
    obtain ⟨v, q, hy, hlen, hsupp, hedges⟩ := ih rfl
      (fun w hw ↦ hQ w (List.mem_cons_of_mem _ hw))
      (fun e he ↦ hE e (by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ he))
    exact ⟨v, q.cons hadj, hy,
      by rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons, hlen],
      by rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons, hsupp],
      by rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons, List.map_cons, hedges]; rfl⟩

private def isoOfComapEquiv {U V : Type*} (H : SimpleGraph U) (e : U ≃ V) :
    H ≃g H.comap e.symm :=
  { toEquiv := e, map_rel_iff' := by intro u v; simp }

private lemma isRegularOfDegree_comap_equiv {U V : Type*} [Fintype U] [Fintype V]
    {H : SimpleGraph U} [DecidableRel H.Adj] (e : U ≃ V)
    [DecidableRel (H.comap e.symm).Adj] {d : ℕ} (hreg : H.IsRegularOfDegree d) :
    (H.comap e.symm).IsRegularOfDegree d := fun v ↦ by
  have h := (isoOfComapEquiv H e).degree_eq (e.symm v)
  rw [show (isoOfComapEquiv H e) (e.symm v) = v from e.apply_symm_apply v] at h
  exact h.trans (hreg (e.symm v))
private lemma degree_eq_of_neighborFinset_image {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] {G : SimpleGraph U} {H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {u : U} {v : V} {f : V → U}
    (hf : Function.Injective f) (hset : G.neighborFinset u = (H.neighborFinset v).image f) :
    G.degree u = H.degree v := by
  rw [SimpleGraph.degree, hset, Finset.card_image_of_injective _ hf]; rfl
end GraphHelpers

/-! ### `SL₂(ℤ)` Ping-Pong, Free Subgroup Generators, and Congruence Quotients -/

section SL2PingPong

private abbrev SL2Z := Matrix.SpecialLinearGroup (Fin 2) ℤ
private lemma fin2_zero_ne_one : (0 : Fin 2) ≠ 1 := by decide
private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

private def matT (b : Bool) (k : ℤ) : SL2Z :=
  if b then Matrix.SpecialLinearGroup.transvection fin2_zero_ne_one (3 * k)
  else Matrix.SpecialLinearGroup.transvection fin2_one_ne_zero (3 * k)

private lemma matT_zero (b : Bool) : matT b 0 = 1 := by cases b <;> simp [matT]
private lemma matT_add (b : Bool) (x y : ℤ) : matT b (x + y) = matT b x * matT b y := by
  cases b <;> simp only [matT, mul_add, ↓reduceIte, Bool.false_eq_true,
    Matrix.SpecialLinearGroup.transvection_add]
private lemma matT_inv (b : Bool) (k : ℤ) : (matT b k)⁻¹ = matT b (-k) := by
  cases b <;> simp only [matT, ↓reduceIte, Bool.false_eq_true,
    Matrix.SpecialLinearGroup.transvection_inv, ← mul_neg]
private lemma matT_apply (b : Bool) (k : ℤ) (i j : Fin 2) :
    matT b k i j = (if i = j then (1 : ℤ) else 0) +
      (if (if b then 0 = i ∧ 1 = j else 1 = i ∧ 0 = j) then 3 * k else 0) := by
  cases b <;> simp [matT, Matrix.SpecialLinearGroup.transvection_coe, Matrix.one_apply,
    Matrix.single_apply]

private def slAct (M : SL2Z) (v : ℤ × ℤ) : ℤ × ℤ :=
  (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)
private lemma slAct_one (v : ℤ × ℤ) : slAct 1 v = v := by rcases v with ⟨x, y⟩; simp [slAct]
private lemma slAct_mul (M N : SL2Z) (v : ℤ × ℤ) : slAct (M * N) v = slAct M (slAct N v) := by
  rcases v with ⟨x, y⟩
  simp only [slAct, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Prod.mk.injEq]; constructor <;> ring
private lemma slAct_matT_true (k : ℤ) (v : ℤ × ℤ) :
    slAct (matT true k) v = (v.1 + 3 * k * v.2, v.2) := by
  rcases v with ⟨x, y⟩; simp only [slAct, matT_apply, ↓reduceIte, Prod.mk.injEq]; norm_num
private lemma slAct_matT_false (k : ℤ) (v : ℤ × ℤ) :
    slAct (matT false k) v = (v.1, 3 * k * v.1 + v.2) := by
  rcases v with ⟨x, y⟩
  simp only [slAct, matT_apply, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]; norm_num

private def evalAlt : List (Bool × ℤ) → SL2Z
  | [] => 1
  | (b, k) :: rest => matT b k * evalAlt rest
private lemma evalAlt_append (w₁ w₂ : List (Bool × ℤ)) :
    evalAlt (w₁ ++ w₂) = evalAlt w₁ * evalAlt w₂ := by
  induction w₁ with
  | nil => simp [evalAlt]
  | cons hd tl ih => rcases hd with ⟨b, k⟩; simp [evalAlt, ih, mul_assoc]

private def IsAlt : List (Bool × ℤ) → Prop
  | [] => True
  | [(_, k)] => k ≠ 0
  | (b₁, k₁) :: (b₂, k₂) :: rest => k₁ ≠ 0 ∧ b₁ ≠ b₂ ∧ IsAlt ((b₂, k₂) :: rest)

private lemma isAlt_append_singleton {w : List (Bool × ℤ)} (hw : w ≠ [])
    (halt : IsAlt w) (b : Bool) {k : ℤ} (hk : k ≠ 0) (hb : (w.getLast hw).1 ≠ b) :
    IsAlt (w ++ [(b, k)]) := by
  induction w with
  | nil => exact (hw rfl).elim
  | cons hd tl ih =>
    rcases hd with ⟨b₁, k₁⟩
    cases tl with
    | nil => simp only [List.getLast_singleton] at hb; exact ⟨halt, hb, hk⟩
    | cons hd₂ tl₂ =>
      rcases hd₂ with ⟨b₂, k₂⟩; rcases halt with ⟨hk₁, hb₁₂, halt'⟩
      have hne : (b₂, k₂) :: tl₂ ≠ [] := List.cons_ne_nil _ _
      exact ⟨hk₁, hb₁₂, ih hne halt' (by simpa [List.getLast_cons hne] using hb)⟩

private lemma abs_add_three_mul_gt {x y k : ℤ} (hk : k ≠ 0) (hxy : |x| < |y|) :
    |y| < |x + 3 * k * y| := by
  have hk1 : (1 : ℤ) ≤ |k| := by
    rcases lt_or_gt_of_ne hk with h | h <;> [rw [abs_of_neg h]; rw [abs_of_pos h]] <;> omega
  have hmul : 3 * |y| ≤ |3 * k * y| := by
    rw [abs_mul, abs_mul, show |(3 : ℤ)| = 3 by decide]
    nlinarith [lt_of_le_of_lt (abs_nonneg x) hxy]
  have htri : |3 * k * y| ≤ |x + 3 * k * y| + |x| := by
    simpa [abs_neg, add_assoc] using abs_add_le (x + 3 * k * y) (-x)
  linarith [abs_nonneg y]

private lemma one_lt_abs_one_add_three_mul {k : ℤ} (hk : k ≠ 0) : |(1 : ℤ)| < |1 + 3 * k| := by
  rcases lt_or_gt_of_ne hk with h | h <;>
    [rw [abs_of_pos (by decide : (0 : ℤ) < 1), abs_of_neg (by omega)];
     rw [abs_of_pos (by decide : (0 : ℤ) < 1), abs_of_pos (by omega)]] <;> omega

private lemma slAct_evalAlt_pingPong :
    ∀ (w : List (Bool × ℤ)) (b : Bool) (k : ℤ), IsAlt ((b, k) :: w) →
      let p := slAct (evalAlt ((b, k) :: w)) (1, 1)
      if b then |p.2| < |p.1| else |p.1| < |p.2|
  | [], true, k, hk => by
    simp only [evalAlt, mul_one, slAct_matT_true, ↓reduceIte]; exact one_lt_abs_one_add_three_mul hk
  | [], false, k, hk => by
    simp only [evalAlt, mul_one, slAct_matT_false, Bool.false_eq_true, ↓reduceIte]
    simpa [add_comm] using one_lt_abs_one_add_three_mul hk
  | (b', k') :: rest, true, k, ⟨hk, hbb', halt⟩ => by
    have hb' : b' = false := by cases b' <;> simp_all
    subst hb'; have ih := slAct_evalAlt_pingPong rest false k' halt
    simp only [Bool.false_eq_true, ↓reduceIte] at ih
    dsimp only [↓reduceIte]; rw [evalAlt, slAct_mul, slAct_matT_true]
    exact abs_add_three_mul_gt hk ih
  | (b', k') :: rest, false, k, ⟨hk, hbb', halt⟩ => by
    have hb' : b' = true := by cases b' <;> simp_all
    subst hb'; have ih := slAct_evalAlt_pingPong rest true k' halt
    simp only [↓reduceIte] at ih; dsimp only [Bool.false_eq_true, ↓reduceIte]
    rw [evalAlt, slAct_mul, slAct_matT_false]; simpa [add_comm] using abs_add_three_mul_gt hk ih

private lemma evalAlt_ne_one {w : List (Bool × ℤ)} (hw : w ≠ []) (halt : IsAlt w) :
    evalAlt w ≠ 1 := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons hd tl =>
    rcases hd with ⟨b, k⟩; intro heq
    have hpp := slAct_evalAlt_pingPong tl b k halt
    rw [heq, slAct_one] at hpp; cases b <;> simp at hpp

private def slGen (r : ℕ) : SL2Z := matT false (r + 1 : ℤ) * matT true 1 * matT false (-(r + 1 : ℤ))
private def slLit (p : ℕ × Bool) : SL2Z := if p.2 then slGen p.1 else (slGen p.1)⁻¹

private lemma slLit_eq (r : ℕ) (s : Bool) :
    slLit (r, s) = matT false (r + 1 : ℤ) * matT true (if s then 1 else -1) *
      matT false (-(r + 1 : ℤ)) := by
  cases s <;> simp [slLit, slGen, mul_assoc, matT_inv]

private def evalWord (L : List (ℕ × Bool)) : SL2Z := (L.map slLit).prod

private def IsReduced : List (ℕ × Bool) → Prop
  | [] => True
  | [_] => True
  | (r₁, s₁) :: (r₂, s₂) :: rest => (r₁ ≠ r₂ ∨ s₁ = s₂) ∧ IsReduced ((r₂, s₂) :: rest)

private lemma evalWord_eq_conj_evalAlt :
    ∀ (rest : List (ℕ × Bool)) (r : ℕ) (s : Bool), IsReduced ((r, s) :: rest) →
      ∃ (rLast : ℕ) (c : ℤ) (w : List (Bool × ℤ)),
        evalWord ((r, s) :: rest) =
          matT false (r + 1 : ℤ) * evalAlt ((true, c) :: w) * matT false (-(rLast + 1 : ℤ)) ∧
        IsAlt ((true, c) :: w) ∧ (if s then 0 < c else c < 0) ∧
        (((true, c) :: w).getLast (List.cons_ne_nil _ _)).1 = true
  | [], r, s, _ =>
    ⟨r, if s then 1 else -1, [], by simp [evalWord, slLit_eq, evalAlt],
      by cases s <;> simp [IsAlt], by cases s <;> simp, rfl⟩
  | (r', s') :: tail, r, s, ⟨hred, hred'⟩ => by
    obtain ⟨rLast, c', w', heval', halt', hsign', hlast'⟩ :=
      evalWord_eq_conj_evalAlt tail r' s' hred'
    have hprod : evalWord ((r, s) :: (r', s') :: tail) =
        matT false (r + 1 : ℤ) * (matT true (if s then 1 else -1) *
          matT false ((r' : ℤ) - (r : ℤ)) * evalAlt ((true, c') :: w')) *
          matT false (-(rLast + 1 : ℤ)) := by
      change slLit (r, s) * evalWord ((r', s') :: tail) = _
      rw [slLit_eq, heval']
      have hB : matT false (-(r + 1 : ℤ)) * matT false (r' + 1 : ℤ) =
          matT false ((r' : ℤ) - (r : ℤ)) := by rw [← matT_add]; congr 1; ring
      simp only [mul_assoc]
      rw [← mul_assoc (matT false (-(r + 1 : ℤ))) (matT false (r' + 1 : ℤ)), hB]
    by_cases hrr' : r = r'
    · subst hrr'; have hss' : s = s' := hred.resolve_left (fun h ↦ h rfl); subst hss'
      set d : ℤ := if s then 1 else -1
      have hsign : if s then 0 < d + c' else d + c' < 0 := by
        cases s <;> simp [d] at hsign' ⊢ <;> omega
      have hne0 : d + c' ≠ 0 := by cases s <;> simp at hsign <;> omega
      refine ⟨rLast, d + c', w', by
          rw [hprod, sub_self, matT_zero, mul_one]
          simp only [evalAlt, ← mul_assoc, ← matT_add, d],
        ?_, hsign, ?_⟩
      · cases w' with | nil => exact hne0 | cons _ _ => exact ⟨hne0, halt'.2.1, halt'.2.2⟩
      · cases w' with | nil => rfl | cons _ _ => simpa using hlast'
    · set δ : ℤ := (r' : ℤ) - (r : ℤ)
      have hδ : δ ≠ 0 := fun h ↦ hrr' (Int.ofNat.inj (sub_eq_zero.mp h).symm)
      set d : ℤ := if s then 1 else -1
      exact ⟨rLast, d, (false, δ) :: (true, c') :: w',
        by rw [hprod]; simp only [evalAlt, mul_assoc, d, δ],
        ⟨by cases s <;> simp [d], by decide, hδ, by decide, halt'⟩,
        by cases s <;> simp [d], by simpa using hlast'⟩

private lemma evalWord_ne_one {L : List (ℕ × Bool)} (hL : L ≠ []) (hred : IsReduced L) :
    evalWord L ≠ 1 := by
  cases L with
  | nil => exact (hL rfl).elim
  | cons hd tl =>
    rcases hd with ⟨r, s⟩
    obtain ⟨rLast, c, w, heval, halt, _, hlast⟩ := evalWord_eq_conj_evalAlt tl r s hred
    intro h1; rw [h1] at heval
    have hL1 : matT false (-(r + 1 : ℤ)) * matT false (r + 1 : ℤ) = 1 := by
      rw [← matT_add]; simp [matT_zero]
    have hR1 : matT false (-(rLast + 1 : ℤ)) * matT false (r + 1 : ℤ) =
        matT false ((r : ℤ) - (rLast : ℤ)) := by rw [← matT_add]; congr 1; ring
    have hconj : evalAlt ((true, c) :: w) * matT false ((r : ℤ) - (rLast : ℤ)) = 1 :=
      calc _ = (matT false (-(r + 1 : ℤ)) * matT false (r + 1 : ℤ)) * evalAlt ((true, c) :: w) *
              (matT false (-(rLast + 1 : ℤ)) * matT false (r + 1 : ℤ)) := by rw [hL1, one_mul, hR1]
        _ = matT false (-(r + 1 : ℤ)) *
              (matT false (r + 1 : ℤ) * evalAlt ((true, c) :: w) * matT false (-(rLast + 1 : ℤ))) *
              matT false (r + 1 : ℤ) := by simp [mul_assoc]
        _ = matT false (-(r + 1 : ℤ)) * 1 * matT false (r + 1 : ℤ) := by rw [← heval]
        _ = 1 := by rw [mul_one, hL1]
    by_cases hrl : r = rLast
    · subst hrl; rw [sub_self, matT_zero, mul_one] at hconj
      exact evalAlt_ne_one (List.cons_ne_nil _ _) halt hconj
    · set δ : ℤ := (r : ℤ) - (rLast : ℤ)
      have hδ : δ ≠ 0 := fun h ↦ hrl (Int.ofNat.inj (sub_eq_zero.mp h))
      have halt2 := isAlt_append_singleton (List.cons_ne_nil _ _) halt false hδ (by simp [hlast])
      exact evalAlt_ne_one (by simp) halt2 (by rw [evalAlt_append]; simpa [evalAlt] using hconj)

private def EntryBound (M : Matrix (Fin 2) (Fin 2) ℤ) (B : ℕ) : Prop :=
  ∀ i j : Fin 2, (M i j).natAbs ≤ B

private lemma entryBound_mul {M N : Matrix (Fin 2) (Fin 2) ℤ} {B₁ B₂ : ℕ}
    (hM : EntryBound M B₁) (hN : EntryBound N B₂) : EntryBound (M * N) (2 * B₁ * B₂) := by
  intro i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  calc (M i 0 * N 0 j + M i 1 * N 1 j).natAbs
      ≤ (M i 0 * N 0 j).natAbs + (M i 1 * N 1 j).natAbs := Int.natAbs_add_le _ _
    _ ≤ B₁ * B₂ + B₁ * B₂ := Nat.add_le_add
        (by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hM i 0) (hN 0 j))
        (by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hM i 1) (hN 1 j))
    _ = 2 * B₁ * B₂ := by ring

private lemma entryBound_matT {b : Bool} {k : ℤ} {B : ℕ} (h1 : 1 ≤ B) (hk : 3 * k.natAbs ≤ B) :
    EntryBound (matT b k : Matrix (Fin 2) (Fin 2) ℤ) B := by
  intro i j; rw [matT_apply]; cases b <;> fin_cases i <;> fin_cases j <;> simp <;> omega

private def litBound (m : ℕ) : ℕ := 4 * (3 * m + 3) ^ 3

private lemma entryBound_evalWord {m : ℕ} :
    ∀ (L : List (ℕ × Bool)), (∀ p ∈ L, p.1 < m) →
      EntryBound (evalWord L : Matrix (Fin 2) (Fin 2) ℤ) ((2 * litBound m) ^ L.length)
  | [], _ => by intro i j; fin_cases i <;> fin_cases j <;> simp [evalWord]
  | (r, s) :: rest, hlt => by
    have hr : r < m := hlt (r, s) (List.mem_cons_self ..)
    have hLit : EntryBound (slLit (r, s) : Matrix (Fin 2) (Fin 2) ℤ) (litBound m) := by
      rw [slLit_eq]
      have hEq : 2 * (2 * (3 * m + 3) * (3 * m + 3)) * (3 * m + 3) = litBound m := by
        simp only [litBound]; ring
      simpa [Matrix.SpecialLinearGroup.coe_mul, hEq] using entryBound_mul (entryBound_mul
        (entryBound_matT (b := false) (k := r + 1) (B := 3 * m + 3) (by omega) (by omega))
        (entryBound_matT (b := true) (k := if s then 1 else -1) (B := 3 * m + 3) (by omega)
          (by cases s <;> simp)))
        (entryBound_matT (b := false) (k := -(r + 1 : ℤ)) (B := 3 * m + 3) (by omega) (by omega))
    have hEq : 2 * litBound m * (2 * litBound m) ^ rest.length =
        (2 * litBound m) ^ ((r, s) :: rest).length := by simp [pow_succ']
    simpa [evalWord, Matrix.SpecialLinearGroup.coe_mul, hEq] using entryBound_mul hLit
      (entryBound_evalWord rest (fun q hq ↦ hlt q (List.mem_cons_of_mem _ hq)))

private def modBound (m g : ℕ) : ℕ := (2 * litBound m) ^ g - 1

private lemma four_le_two_mul_litBound (m : ℕ) : 4 ≤ 2 * litBound m := by
  have : 3 ^ 3 ≤ (3 * m + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  unfold litBound; omega

private lemma modBound_pos {m g : ℕ} (hg : 1 ≤ g) : 0 < modBound m g := by
  have hB := four_le_two_mul_litBound m
  have : 4 ≤ (2 * litBound m) ^ g :=
    (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2 * litBound m) hg :
      2 * litBound m ≤ (2 * litBound m) ^ g).trans' hB
  unfold modBound; omega

private lemma map_evalWord_ne_one {m g : ℕ} {L : List (ℕ × Bool)}
    (hL : L ≠ []) (hlen : L.length < g) (hred : IsReduced L) (hlt : ∀ p ∈ L, p.1 < m) :
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (modBound m g))) (evalWord L) ≠ 1 := by
  set N := modBound m g
  have hex : ∃ i j : Fin 2, evalWord L i j ≠ (1 : SL2Z) i j := by
    by_contra hall; push Not at hall
    exact evalWord_ne_one hL hred (Matrix.SpecialLinearGroup.ext _ _ hall)
  obtain ⟨i, j, hij⟩ := hex
  set a : ℤ := evalWord L i j - (1 : SL2Z) i j
  have hba : a.natAbs < N := by
    have hE := entryBound_evalWord L hlt i j
    have h1 : ((1 : SL2Z) i j).natAbs ≤ 1 := by fin_cases i <;> fin_cases j <;> simp
    have hB := four_le_two_mul_litBound m
    have hpow1 : 1 ≤ (2 * litBound m) ^ L.length := Nat.one_le_pow _ _ (by omega)
    have h4 : 4 * (2 * litBound m) ^ L.length ≤ (2 * litBound m) ^ g :=
      calc 4 * (2 * litBound m) ^ L.length
          ≤ (2 * litBound m) * (2 * litBound m) ^ L.length := Nat.mul_le_mul_right _ hB
        _ = (2 * litBound m) ^ (L.length + 1) := by rw [pow_succ']
        _ ≤ (2 * litBound m) ^ g := Nat.pow_le_pow_right (by omega) hlen
    have hsub : a.natAbs ≤ (evalWord L i j).natAbs + ((1 : SL2Z) i j).natAbs := by
      simpa [a, sub_eq_add_neg, Int.natAbs_neg] using
        Int.natAbs_add_le (evalWord L i j) (-((1 : SL2Z) i j))
    simp only [N, modBound]; omega
  have haZ : (a : ZMod N) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; intro hdvd
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hij))
      (Int.natCast_dvd.mp hdvd)).not_gt hba
  intro hmap
  have hcongr :
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (evalWord L)) i j =
        (1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod N)) i j := by rw [hmap]
  change ((evalWord L i j : ℤ) : ZMod N) = (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) i j at hcongr
  have h1cast : (((1 : SL2Z) i j : ℤ) : ZMod N) = (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) i j := by
    fin_cases i <;> fin_cases j <;> simp
  exact haZ (by simp only [a, Int.cast_sub, hcongr, h1cast, sub_self])

end SL2PingPong

/-! ### Group-Lift of `K_{d+1}` and Proposition `prop:k-lift` -/

section KLift

private def pairIdx (d : ℕ) (i j : Fin (d + 1)) : ℕ := (d + 1) * i.1 + j.1

private lemma pairIdx_lt (d : ℕ) (i j : Fin (d + 1)) : pairIdx d i j < (d + 1) * (d + 1) :=
  calc (d + 1) * i.1 + j.1 < (d + 1) * i.1 + (d + 1) := Nat.add_lt_add_left j.2 _
    _ = (d + 1) * (i.1 + 1) := by ring
    _ ≤ (d + 1) * (d + 1) := Nat.mul_le_mul_left (d + 1) i.2

private lemma pairIdx_inj {d : ℕ} {i₁ j₁ i₂ j₂ : Fin (d + 1)}
    (h : pairIdx d i₁ j₁ = pairIdx d i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hdiv := congrArg (· / (d + 1)) h; have hmod := congrArg (· % (d + 1)) h
  simp only [pairIdx, Nat.mul_add_div (Nat.succ_pos d), Nat.div_eq_of_lt j₁.2,
    Nat.div_eq_of_lt j₂.2, add_zero] at hdiv
  simp only [pairIdx, Nat.mul_add_mod, Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hmod
  exact ⟨Fin.ext hdiv, Fin.ext hmod⟩

private def edgeLit (d : ℕ) (i j : Fin (d + 1)) : ℕ × Bool :=
  if i < j then (pairIdx d i j, true) else (pairIdx d j i, false)

private lemma edgeLit_fst_ne_of_ne {d : ℕ} {i j k : Fin (d + 1)}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (edgeLit d i j).1 ≠ (edgeLit d j k).1 := by
  unfold edgeLit
  by_cases h1 : i < j <;> by_cases h2 : j < k <;> simp only [h1, h2, ↓reduceIte] <;>
    intro h <;> [exact hij (pairIdx_inj h).1; exact hik (pairIdx_inj h).1;
      exact hik (pairIdx_inj h).2; exact hjk (pairIdx_inj h).1]

private lemma slLit_edgeLit_swap {d : ℕ} {i j : Fin (d + 1)} (hij : i ≠ j) :
    slLit (edgeLit d j i) = (slLit (edgeLit d i j))⁻¹ := by
  rcases lt_or_gt_of_ne hij with h | h <;> simp [edgeLit, h, not_lt_of_gt h, slLit]

private abbrev LiftGroup (d g : ℕ) :=
  Matrix.SpecialLinearGroup (Fin 2) (ZMod (modBound ((d + 1) * (d + 1)) g))

private def liftHom (d g : ℕ) : SL2Z →* LiftGroup d g :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (modBound ((d + 1) * (d + 1)) g)))

private def liftWeight (d g : ℕ) (i j : Fin (d + 1)) : LiftGroup d g :=
  liftHom d g (slLit (edgeLit d i j))

private lemma liftWeight_swap {d g : ℕ} {i j : Fin (d + 1)} (hij : i ≠ j) :
    liftWeight d g j i = (liftWeight d g i j)⁻¹ := by
  rw [liftWeight, liftWeight, slLit_edgeLit_swap hij, map_inv]

private def liftGraph (d g : ℕ) : SimpleGraph (Fin (d + 1) × LiftGroup d g) where
  Adj u v := u.1 ≠ v.1 ∧ v.2 = u.2 * liftWeight d g u.1 v.1
  symm := ⟨fun _ _ ⟨hij, hy⟩ ↦ ⟨hij.symm, by rw [hy, liftWeight_swap hij, mul_inv_cancel_right]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma liftGraph_isRegularOfDegree (d g : ℕ)
    [NeZero (modBound ((d + 1) * (d + 1)) g)] [DecidableRel (liftGraph d g).Adj] :
    (liftGraph d g).IsRegularOfDegree d := by
  rintro ⟨i, x⟩; rw [SimpleGraph.degree]
  have hbij : ((liftGraph d g).neighborFinset (i, x)).card =
      ((Finset.univ : Finset (Fin (d + 1))).erase i).card :=
    Finset.card_bij (fun v _ ↦ v.1)
      (fun v hv ↦ Finset.mem_erase.mpr
        ⟨((SimpleGraph.mem_neighborFinset _ _ _).mp hv).1.symm, Finset.mem_univ _⟩)
      (fun v₁ hv₁ v₂ hv₂ heq ↦ by
        rw [SimpleGraph.mem_neighborFinset] at hv₁ hv₂
        exact Prod.ext heq (hv₁.2.trans (by rw [heq, hv₂.2])))
      (fun j hj ↦ ⟨(j, x * liftWeight d g i j),
        (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨(Finset.mem_erase.mp hj).1.symm, rfl⟩, rfl⟩)
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega

private def liftColoring (d g : ℕ) : (liftGraph d g).Coloring (Fin (d + 1)) :=
  SimpleGraph.Coloring.mk Prod.fst (fun h ↦ h.1)

private def walkWord {d g : ℕ} :
    ∀ {u v : Fin (d + 1) × LiftGroup d g}, (liftGraph d g).Walk u v → List (ℕ × Bool)
  | _, _, .nil => []
  | u, _, .cons (v := w) _ rest => edgeLit d u.1 w.1 :: walkWord rest

private lemma walkWord_props {d g : ℕ} {u v : Fin (d + 1) × LiftGroup d g}
    (p : (liftGraph d g).Walk u v) :
    (walkWord p).length = p.length ∧ (∀ q ∈ walkWord p, q.1 < (d + 1) * (d + 1)) ∧
    v.2 = u.2 * liftHom d g (evalWord (walkWord p)) := by
  induction p with
  | nil => exact ⟨rfl, fun _ h ↦ by simp [walkWord] at h, by simp [walkWord, evalWord]⟩
  | @cons a b c h rest ih =>
    refine ⟨by simp [walkWord, ih.1], fun q hq ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · unfold edgeLit; split_ifs <;> exact pairIdx_lt d _ _
      · exact ih.2.1 q hq
    · rw [ih.2.2, h.2]
      simp only [walkWord, evalWord, List.map_cons, List.prod_cons, map_mul, mul_assoc]; rfl

private lemma walkWord_isReduced {d g : ℕ} {u v : Fin (d + 1) × LiftGroup d g}
    (p : (liftGraph d g).Walk u v) (hp : p.IsTrail) : IsReduced (walkWord p) := by
  induction p with
  | nil => trivial
  | @cons a b c h₁ rest ih =>
    cases rest with
    | nil => trivial
    | @cons _ w _ h₂ tail =>
      have hne_edge := ((SimpleGraph.Walk.isTrail_cons h₁ (SimpleGraph.Walk.cons h₂ tail)).mp hp).2
      have haw : a ≠ w := fun heq ↦ by subst heq; exact hne_edge (by simp [Sym2.eq_swap])
      have haw1 : a.1 ≠ w.1 := fun heq1 ↦ haw <| Prod.ext heq1 <|
        (by rw [h₂.2, h₁.2, ← heq1, liftWeight_swap h₁.1, mul_inv_cancel_right] : w.2 = a.2).symm
      exact ⟨Or.inl (edgeLit_fst_ne_of_ne h₁.1 h₂.1 haw1), ih hp.of_cons⟩

private lemma liftGraph_egirth_ge (d g : ℕ) : (g : ℕ∞) ≤ (liftGraph d g).egirth := by
  rw [SimpleGraph.le_egirth]; intro a w hw
  have hprops := walkWord_props w; have hlen3 := hw.three_le_length
  have hne : walkWord w ≠ [] := fun hnil ↦ by
    have := hprops.1; rw [hnil] at this; simp at this; omega
  have hprod : liftHom d g (evalWord (walkWord w)) = 1 :=
    (mul_left_cancel (by simpa using hprops.2.2 : a.2 * 1 = a.2 * _)).symm
  exact Nat.cast_le.mpr <| by
    by_contra hlt; push Not at hlt
    exact map_evalWord_ne_one hne (hprops.1 ▸ hlt)
      (walkWord_isReduced w hw.isTrail) hprops.2.1 hprod

/-- **Proposition 3.10** (`prop:k-lift`, Bonamy-Bousquet-Perarnau 2021): for every `d ≥ 3` and
`g ≥ 3`, there exists a nonempty `d`-regular graph on `Fin n₀` of extended girth at least `g`
that admits a proper `(d + 1)`-colouring in which every vertex is `1`-frozen. -/
theorem exists_regular_highGirth_frozen_coloring {d g : ℕ} (hd : 3 ≤ d) (hg : 3 ≤ g) :
    ∃ (n₀ : ℕ) (G : SimpleGraph (Fin n₀)) (_ : DecidableRel G.Adj),
      1 ≤ n₀ ∧ G.IsRegularOfDegree d ∧ (g : ℕ∞) ≤ G.egirth ∧
        ∃ σ : G.Coloring (Fin (d + 1)), ∀ v : Fin n₀, IsFrozenAt G (d + 1) 1 v σ := by
  classical
  have : NeZero (modBound ((d + 1) * (d + 1)) g) := ⟨(modBound_pos (by omega)).ne'⟩
  let V := Fin (d + 1) × LiftGroup d g
  let n₀ := Fintype.card V
  let e : V ≃ Fin n₀ := Fintype.equivFin V
  let G : SimpleGraph (Fin n₀) := (liftGraph d g).comap e.symm
  let iso := isoOfComapEquiv (liftGraph d g) e
  let σ := SimpleGraph.recoloringGraphIso iso (Equiv.refl (Fin (d + 1))) (liftColoring d g)
  have hfrz : σ.IsFrozen :=
    (SimpleGraph.Iso.isFrozen_iff iso (Equiv.refl (Fin (d + 1))) (liftColoring d g)).mpr
      (fun ⟨i, x⟩ j hj ↦ ⟨(j, x * liftWeight d g i j), ⟨hj.symm, rfl⟩, rfl⟩)
  exact ⟨n₀, G, inferInstance, @Fintype.card_pos V _ ⟨(⟨0, by omega⟩, 1)⟩,
    isRegularOfDegree_comap_equiv e (liftGraph_isRegularOfDegree d g),
    by rw [← iso.egirth_eq]; exact liftGraph_egirth_ge d g,
    σ, isFrozen_iff_forall_isFrozenAt_one.mp hfrz⟩

end KLift

/-! ### Remainder Gadgets and Greedy `(d + 1)`-Colouring -/

section RemainderGadgets

private def edgeDel {n₀ : ℕ} (G₀ : SimpleGraph (Fin n₀)) (a₀ b₀ : Fin n₀) :
    SimpleGraph (Fin n₀) :=
  G₀.deleteEdges {s(a₀, b₀)}

private lemma edgeDel_adj {n₀ : ℕ} {G₀ : SimpleGraph (Fin n₀)} {a₀ b₀ u v : Fin n₀} :
    (edgeDel G₀ a₀ b₀).Adj u v ↔ G₀.Adj u v ∧ s(u, v) ≠ s(a₀, b₀) := by
  simp [edgeDel, SimpleGraph.deleteEdges_adj]

private lemma edgeDel_degree_eq {n₀ d : ℕ} {G₀ : SimpleGraph (Fin n₀)} [DecidableRel G₀.Adj]
    {a₀ b₀ : Fin n₀} (hab : G₀.Adj a₀ b₀) (hreg : G₀.IsRegularOfDegree d) (u : Fin n₀)
    [DecidableRel (edgeDel G₀ a₀ b₀).Adj] :
    (edgeDel G₀ a₀ b₀).degree u = if u = a₀ ∨ u = b₀ then d - 1 else d := by
  have hne : a₀ ≠ b₀ := G₀.ne_of_adj hab
  have hcard : ∀ (x y : Fin n₀), G₀.Adj x y →
      (edgeDel G₀ a₀ b₀).neighborFinset x = (G₀.neighborFinset x).erase y →
      (edgeDel G₀ a₀ b₀).degree x = d - 1 := fun x y hxy hset ↦ by
    rw [SimpleGraph.degree, hset,
      Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hxy)]
    exact congrArg (· - 1) (hreg x)
  by_cases hua : u = a₀
  · subst hua; simp only [true_or, ↓reduceIte]
    refine hcard u b₀ hab (Finset.ext fun v ↦ ?_)
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
      edgeDel_adj, ne_eq, Sym2.eq_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun hv ↦ h2 (Or.inl ⟨rfl, hv⟩), h1⟩,
      fun ⟨hv, h1⟩ ↦ ⟨h1, by rintro (⟨_, rfl⟩ | ⟨rfl, _⟩) <;> [exact hv rfl; exact hne rfl]⟩⟩
  · by_cases hub : u = b₀
    · subst hub; simp only [or_true, ↓reduceIte]
      refine hcard u a₀ hab.symm (Finset.ext fun v ↦ ?_)
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, SimpleGraph.mem_neighborFinset,
        edgeDel_adj, ne_eq, Sym2.eq_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun hv ↦ h2 (Or.inr ⟨rfl, hv⟩), h1⟩,
        fun ⟨hv, h1⟩ ↦ ⟨h1, by rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> [exact hne rfl; exact hv rfl]⟩⟩
    · simp only [hua, hub, or_self, ↓reduceIte, SimpleGraph.degree]
      have hset : (edgeDel G₀ a₀ b₀).neighborFinset u = G₀.neighborFinset u := by
        ext v; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, edgeDel_adj,
          ne_eq, Sym2.eq_iff]
        exact ⟨fun h ↦ h.1,
          fun h1 ↦ ⟨h1, by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> [exact hua rfl; exact hub rfl]⟩⟩
      rw [hset]; exact hreg u

private lemma edgeDel_path_length_ge {n₀ g : ℕ} {G₀ : SimpleGraph (Fin n₀)} {a₀ b₀ : Fin n₀}
    (hab : G₀.Adj a₀ b₀) (hgirth : (g : ℕ∞) ≤ G₀.egirth)
    {p : (edgeDel G₀ a₀ b₀).Walk a₀ b₀} (hp : p.IsPath) : g - 1 ≤ p.length := by
  let f : edgeDel G₀ a₀ b₀ →g G₀ := SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _)
  have hf : (f : Fin n₀ → Fin n₀) = id := rfl
  let p₀ : G₀.Walk a₀ b₀ := p.map f
  have hp₀_path : p₀.IsPath := SimpleGraph.Walk.IsPath.mk'
    (by rw [SimpleGraph.Walk.support_map, hf, List.map_id]; exact hp.support_nodup)
  have hnotmem : s(b₀, a₀) ∉ p₀.edges := by
    intro hmem; rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem
    obtain ⟨e, he, heq⟩ := hmem
    have hadj_e := SimpleGraph.Walk.edges_subset_edgeSet p he
    have he' : e = s(a₀, b₀) := by
      simp only [hf, id_eq, Sym2.map_id'] at heq; rw [heq, Sym2.eq_swap]
    rw [he', edgeDel, SimpleGraph.edgeSet_deleteEdges] at hadj_e; exact hadj_e.2 rfl
  have hgeN : g ≤ (SimpleGraph.Walk.cons hab.symm p₀).length := Nat.cast_le.mp <|
    SimpleGraph.le_egirth.mp hgirth b₀ _
      ((SimpleGraph.Walk.cons_isCycle_iff p₀ hab.symm).mpr ⟨hp₀_path, hnotmem⟩)
  simp only [SimpleGraph.Walk.length_cons, p₀, SimpleGraph.Walk.length_map] at hgeN; omega

private def starGadget {n₀ : ℕ} (G₀ : SimpleGraph (Fin n₀)) (a₀ b₀ : Fin n₀) (k : ℕ) :
    SimpleGraph (Unit ⊕ (Fin k × Fin n₀)) where
  Adj u v := match u, v with
    | Sum.inl (), Sum.inr (_, x) => x = a₀ ∨ x = b₀
    | Sum.inr (_, x), Sum.inl () => x = a₀ ∨ x = b₀
    | Sum.inr (j₁, x), Sum.inr (j₂, y) => j₁ = j₂ ∧ (edgeDel G₀ a₀ b₀).Adj x y
    | Sum.inl (), Sum.inl () => False
  symm := ⟨fun u v h ↦ by
    rcases u with ⟨⟩ | ⟨_, _⟩ <;> rcases v with ⟨⟩ | ⟨_, _⟩ <;>
      first | exact h.elim | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases u with ⟨⟩ | ⟨_, x⟩ <;> [exact h; exact (edgeDel G₀ a₀ b₀).loopless.irrefl x h.2]⟩

private lemma starGadget_degree_hub {n₀ : ℕ} {G₀ : SimpleGraph (Fin n₀)}
    {a₀ b₀ : Fin n₀} (hne : a₀ ≠ b₀) (k : ℕ) [DecidableRel (starGadget G₀ a₀ b₀ k).Adj] :
    (starGadget G₀ a₀ b₀ k).degree (Sum.inl ()) = 2 * k := by
  let Sa : Finset (Unit ⊕ (Fin k × Fin n₀)) := Finset.univ.image fun j : Fin k ↦ Sum.inr (j, a₀)
  let Sb : Finset (Unit ⊕ (Fin k × Fin n₀)) := Finset.univ.image fun j : Fin k ↦ Sum.inr (j, b₀)
  have hset : (starGadget G₀ a₀ b₀ k).neighborFinset (Sum.inl ()) = Sa ∪ Sb := by
    ext x; rw [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases x with ⟨⟩ | ⟨j, u⟩
    · simp [starGadget]
    · change (u = a₀ ∨ u = b₀) ↔ _
      exact ⟨fun h ↦ h.elim (fun hu ↦ Or.inl ⟨j, Finset.mem_univ j, by rw [hu]⟩)
          (fun hu ↦ Or.inr ⟨j, Finset.mem_univ j, by rw [hu]⟩),
        by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h <;> [exact Or.inl rfl; exact Or.inr rfl]⟩
  have hdisj : Disjoint Sa Sb := Finset.disjoint_left.mpr fun _ hxa hxb ↦ by
    rcases Finset.mem_image.mp hxa with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hxb with ⟨_, _, heq⟩; cases heq; exact hne rfl
  rw [SimpleGraph.degree, hset, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_univ, Fintype.card_fin]; ring

private lemma starGadget_degree_copy {n₀ d : ℕ} {G₀ : SimpleGraph (Fin n₀)} [DecidableRel G₀.Adj]
    {a₀ b₀ : Fin n₀} (hab : G₀.Adj a₀ b₀) (hreg : G₀.IsRegularOfDegree d) (hd : 1 ≤ d)
    (k : ℕ) (j : Fin k) (u : Fin n₀) [DecidableRel (starGadget G₀ a₀ b₀ k).Adj] :
    (starGadget G₀ a₀ b₀ k).degree (Sum.inr (j, u)) = d := by
  classical
  have hdel := edgeDel_degree_eq hab hreg u
  let emb : Fin n₀ → Unit ⊕ (Fin k × Fin n₀) := fun w ↦ Sum.inr (j, w)
  have hemb : Function.Injective emb := fun _ _ h ↦ by cases h; rfl
  let img := ((edgeDel G₀ a₀ b₀).neighborFinset u).image emb
  have hnot : Sum.inl () ∉ img := by
    simp only [img, emb, Finset.mem_image, not_exists, not_and]; intro _ _ h; cases h
  by_cases hub : u = a₀ ∨ u = b₀
  · have hset : (starGadget G₀ a₀ b₀ k).neighborFinset (Sum.inr (j, u)) =
        insert (Sum.inl ()) img := by
      ext x; rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert]
      rcases x with ⟨⟩ | ⟨j', w⟩
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hub⟩
      · rw [Finset.mem_image]; change (j = j' ∧ (edgeDel G₀ a₀ b₀).Adj u w) ↔ _
        exact ⟨fun ⟨hj, h⟩ ↦ Or.inr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr h,
            by simp [emb, hj]⟩,
          fun h ↦ by rcases h with h | ⟨_, hw', heq⟩; · cases h
                     · cases heq; exact ⟨rfl, (SimpleGraph.mem_neighborFinset _ _ _).mp hw'⟩⟩
    rw [SimpleGraph.degree, hset, Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ hemb, ← SimpleGraph.degree, hdel]
    simp only [hub, ↓reduceIte]; omega
  · have hdeg := degree_eq_of_neighborFinset_image (G := starGadget G₀ a₀ b₀ k)
      (H := edgeDel G₀ a₀ b₀) (u := Sum.inr (j, u)) (v := u) hemb (Finset.ext fun x ↦ by
        rw [SimpleGraph.mem_neighborFinset]
        rcases x with ⟨⟩ | ⟨j', w⟩
        · exact ⟨fun h ↦ (hub h).elim, fun h ↦ (hnot h).elim⟩
        · rw [Finset.mem_image]; change (j = j' ∧ (edgeDel G₀ a₀ b₀).Adj u w) ↔ _
          refine ⟨fun ⟨hj, h⟩ ↦ ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr h, ?_⟩, ?_⟩
          · simp [emb, hj]
          · rintro ⟨_, hw', heq⟩; cases heq
            exact ⟨rfl, (SimpleGraph.mem_neighborFinset _ _ _).mp hw'⟩)
    rw [hdeg, hdel]; simp [hub]

private lemma starGadget_egirth_ge {n₀ g k : ℕ} {G₀ : SimpleGraph (Fin n₀)} {a₀ b₀ : Fin n₀}
    (hab : G₀.Adj a₀ b₀) (hgirth : (g : ℕ∞) ≤ G₀.egirth) :
    (g : ℕ∞) ≤ (starGadget G₀ a₀ b₀ k).egirth := by
  have hstep : ∀ (j : Fin k) {u : Fin n₀} {w : Unit ⊕ (Fin k × Fin n₀)},
      (starGadget G₀ a₀ b₀ k).Adj (Sum.inr (j, u)) w → w ≠ Sum.inl () → True →
        ∃ v : Fin n₀, w = Sum.inr (j, v) ∧ (edgeDel G₀ a₀ b₀).Adj u v :=
    fun j _ w h hQ _ ↦ match w, h with
      | Sum.inl (), _ => (hQ rfl).elim
      | Sum.inr (_, u'), ⟨hj, hadj⟩ => ⟨u', by rw [hj], hadj⟩
  rw [SimpleGraph.le_egirth]; intro x w hw
  by_cases hhub : Sum.inl () ∈ w.support
  · obtain ⟨w', hw', hlen'⟩ :
        ∃ w' : (starGadget G₀ a₀ b₀ k).Walk (Sum.inl ()) (Sum.inl ()),
          w'.IsCycle ∧ w'.length = w.length :=
      ⟨w.rotate (Sum.inl ()) hhub, hw.rotate hhub, by simp⟩
    have hlen3 := hw'.three_le_length
    cases w' with
    | nil => simp at hlen3
    | @cons _ z _ h₁ p =>
      rcases z with ⟨⟩ | ⟨j₁, u₁⟩
      · exact h₁.elim
      · have hpr_path := ((SimpleGraph.Walk.cons_isCycle_iff p h₁).mp hw').1.reverse
        have hpr_len := SimpleGraph.Walk.length_reverse p
        cases hpr : p.reverse with
        | @cons _ z₂ _ h₂ q =>
          rcases z₂ with ⟨⟩ | ⟨j₂, u₂⟩
          · exact h₂.elim
          · rw [hpr, SimpleGraph.Walk.cons_isPath_iff] at hpr_path
            obtain ⟨u₁', q₀, hy, hqlen, hqsupp, _⟩ :=
              lift_walk_of_embed (fun z ↦ Sum.inr (j₂, z)) (· ≠ Sum.inl ()) (fun _ ↦ True)
                (hstep j₂) q rfl (fun _ hw' heq ↦ hpr_path.2 (heq ▸ hw')) (fun _ _ ↦ trivial)
            have hj : j₂ = j₁ := by cases hy; rfl
            have hu : u₁' = u₁ := by cases hy; rfl
            subst hj hu
            have hq0_path : q₀.IsPath := SimpleGraph.Walk.IsPath.mk'
              (List.Nodup.of_map _ (hqsupp.symm ▸ hpr_path.1.support_nodup))
            have hqlen_eq : q₀.length + 2 = w.length := by
              rw [← hlen', SimpleGraph.Walk.length_cons, hqlen, ← hpr_len, hpr,
                SimpleGraph.Walk.length_cons]
            have hu_ne : u₂ ≠ u₁' := fun heq ↦ by
              subst heq; cases SimpleGraph.Walk.isPath_iff_nil.mp hq0_path
              simp at hqlen_eq; omega
            have hge : g - 1 ≤ q₀.length := by
              rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
              · exact (hu_ne rfl).elim
              · simpa [SimpleGraph.Walk.length_reverse] using
                  edgeDel_path_length_ge hab hgirth hq0_path.reverse
              · exact edgeDel_path_length_ge hab hgirth hq0_path
              · exact (hu_ne rfl).elim
            exact Nat.cast_le.mpr (by omega)
  · rcases x with ⟨⟩ | ⟨j, u⟩
    · exact (hhub w.start_mem_support).elim
    · obtain ⟨v, q, hy, hlen, hsupp, hedges⟩ :=
        lift_walk_of_embed (fun z ↦ Sum.inr (j, z)) (· ≠ Sum.inl ()) (fun _ ↦ True)
          (hstep j) w rfl (fun _ hw' heq ↦ hhub (heq ▸ hw')) (fun _ _ ↦ trivial)
      have huv : u = v := by cases hy; rfl
      subst huv; rw [← hlen]
      exact SimpleGraph.le_egirth.mp
        (hgirth.trans (SimpleGraph.egirth_anti (SimpleGraph.deleteEdges_le _)))
        u q (isCycle_of_map_walk (fun z ↦ Sum.inr (j, z)) hw hlen hsupp hedges)

private def oddGadget {n₀ : ℕ} (G₀ : SimpleGraph (Fin n₀)) (a₀ b₀ : Fin n₀) (k : ℕ) :
    SimpleGraph (Bool × (Unit ⊕ (Fin k × Fin n₀))) where
  Adj u v := (u.1 = v.1 ∧ (starGadget G₀ a₀ b₀ k).Adj u.2 v.2) ∨
    (u.1 ≠ v.1 ∧ u.2 = Sum.inl () ∧ v.2 = Sum.inl ())
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hb, hx⟩ ↦ Or.inl ⟨hb.symm, hx.symm⟩)
    (fun ⟨hb, h1, h2⟩ ↦ Or.inr ⟨hb.symm, h2, h1⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, hx⟩ ↦ (starGadget G₀ a₀ b₀ k).loopless.irrefl _ hx)
    (fun ⟨hb, _, _⟩ ↦ hb rfl)⟩

private lemma oddGadget_isRegularOfDegree {n₀ k : ℕ} {G₀ : SimpleGraph (Fin n₀)}
    [DecidableRel G₀.Adj] {a₀ b₀ : Fin n₀} (hab : G₀.Adj a₀ b₀)
    (hreg : G₀.IsRegularOfDegree (2 * k + 1)) [DecidableRel (oddGadget G₀ a₀ b₀ k).Adj] :
    (oddGadget G₀ a₀ b₀ k).IsRegularOfDegree (2 * k + 1) := by
  classical
  rintro ⟨b, x⟩
  have hemb : Function.Injective (Prod.mk b : Unit ⊕ (Fin k × Fin n₀) → _) :=
    fun _ _ h ↦ (Prod.mk.inj h).2
  rcases x with ⟨⟩ | ⟨j, u⟩
  · let img := ((starGadget G₀ a₀ b₀ k).neighborFinset (Sum.inl ())).image (Prod.mk b)
    have hnot : (!b, Sum.inl ()) ∉ img := by
      simp only [img, Finset.mem_image, not_exists, not_and]
      intro _ _ heq; have hb := congrArg Prod.fst heq; cases b <;> simp at hb
    have hset : (oddGadget G₀ a₀ b₀ k).neighborFinset (b, Sum.inl ()) =
        insert (!b, Sum.inl ()) img := by
      ext ⟨b', y⟩; rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
      change ((b = b' ∧ (starGadget G₀ a₀ b₀ k).Adj (Sum.inl ()) y) ∨
        (b ≠ b' ∧ Sum.inl () = Sum.inl () ∧ y = Sum.inl ())) ↔ _
      constructor
      · rintro (⟨rfl, hadj⟩ | ⟨hne, _, rfl⟩)
        · exact Or.inr ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, rfl⟩
        · exact Or.inl (Prod.ext (by cases b <;> cases b' <;> simp_all) rfl)
      · rintro (heq | ⟨_, hy', heq⟩) <;> cases heq
        · exact Or.inr ⟨by cases b <;> decide, rfl, rfl⟩
        · exact Or.inl ⟨rfl, (SimpleGraph.mem_neighborFinset _ _ _).mp hy'⟩
    rw [SimpleGraph.degree, hset, Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ hemb, ← SimpleGraph.degree,
      starGadget_degree_hub (G₀.ne_of_adj hab) k]
  · have hdeg := degree_eq_of_neighborFinset_image (G := oddGadget G₀ a₀ b₀ k)
      (H := starGadget G₀ a₀ b₀ k) (u := (b, Sum.inr (j, u))) (v := Sum.inr (j, u)) hemb
      (Finset.ext fun ⟨b', y⟩ ↦ by
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
        change ((b = b' ∧ (starGadget G₀ a₀ b₀ k).Adj (Sum.inr (j, u)) y) ∨
          (b ≠ b' ∧ Sum.inr (j, u) = Sum.inl () ∧ y = Sum.inl ())) ↔ _
        constructor
        · rintro (⟨rfl, hadj⟩ | ⟨_, h1, _⟩)
          · exact ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, rfl⟩
          · cases h1
        · rintro ⟨_, hy', heq⟩; cases heq
          exact Or.inl ⟨rfl, (SimpleGraph.mem_neighborFinset _ _ _).mp hy'⟩)
    rw [hdeg, starGadget_degree_copy hab hreg (by omega) k j u]

private def oddBridge (n₀ k : ℕ) : Sym2 (Bool × (Unit ⊕ (Fin k × Fin n₀))) :=
  s((false, Sum.inl ()), (true, Sum.inl ()))

private lemma oddGadget_count_bridge_mod_two {n₀ k : ℕ} {G₀ : SimpleGraph (Fin n₀)}
    {a₀ b₀ : Fin n₀} {u v : Bool × (Unit ⊕ (Fin k × Fin n₀))}
    (p : (oddGadget G₀ a₀ b₀ k).Walk u v) :
    p.edges.count (oddBridge n₀ k) % 2 = if u.1 = v.1 then 0 else 1 := by
  induction p with
  | nil => simp
  | @cons x y z h rest ih =>
    rw [SimpleGraph.Walk.edges_cons, List.count_cons]
    have hbr : (s(x, y) == oddBridge n₀ k) = decide (x.1 ≠ y.1) := by
      rcases x with ⟨b₁, x₁⟩; rcases y with ⟨b₂, x₂⟩
      rcases h with ⟨rfl, _⟩ | ⟨hb, hx₁, hx₂⟩
      · have hne : s((b₁, x₁), (b₁, x₂)) ≠ oddBridge n₀ k := by
          simp only [oddBridge, ne_eq, Sym2.eq_iff, Prod.mk.injEq]
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> cases b₁ <;> simp_all
        simp [hne]
      · subst hx₁ hx₂
        have heq : s((b₁, Sum.inl ()), (b₂, Sum.inl ())) = oddBridge n₀ k := by
          cases b₁ <;> cases b₂ <;> simp_all [oddBridge, Sym2.eq_swap]
        simp [heq, hb]
    rw [hbr]; rcases x with ⟨b₁, _⟩; rcases y with ⟨b₂, _⟩; rcases z with ⟨b₃, _⟩
    cases b₁ <;> cases b₂ <;> cases b₃ <;> simp_all <;> omega

private lemma oddGadget_egirth_ge {n₀ g k : ℕ} {G₀ : SimpleGraph (Fin n₀)} {a₀ b₀ : Fin n₀}
    (hab : G₀.Adj a₀ b₀) (hgirth : (g : ℕ∞) ≤ G₀.egirth) :
    (g : ℕ∞) ≤ (oddGadget G₀ a₀ b₀ k).egirth := by
  rw [SimpleGraph.le_egirth]; rintro ⟨b, x⟩ w hw
  have hmod := oddGadget_count_bridge_mod_two w; simp only [↓reduceIte] at hmod
  have hle1 : w.edges.count (oddBridge n₀ k) ≤ 1 := hw.isTrail.count_edges_le_one _
  have hno : oddBridge n₀ k ∉ w.edges := List.count_eq_zero.mp (by omega)
  have hstep : ∀ {u : Unit ⊕ (Fin k × Fin n₀)} {y : Bool × (Unit ⊕ (Fin k × Fin n₀))},
      (oddGadget G₀ a₀ b₀ k).Adj (b, u) y → True → s((b, u), y) ≠ oddBridge n₀ k →
        ∃ v : Unit ⊕ (Fin k × Fin n₀), y = (b, v) ∧ (starGadget G₀ a₀ b₀ k).Adj u v := by
    rintro u ⟨b', x'⟩ (⟨rfl, hadj⟩ | ⟨hb, hx₁, hx₂⟩) _ hE
    · exact ⟨x', rfl, hadj⟩
    · dsimp only at hb hx₁ hx₂; subst hx₁ hx₂
      exact (hE (by cases b <;> cases b' <;> simp_all [oddBridge, Sym2.eq_swap])).elim
  obtain ⟨x', q, hy, hlen, hsupp, hedges⟩ :=
    lift_walk_of_embed (Prod.mk b) (fun _ ↦ True) (· ≠ oddBridge n₀ k) hstep w rfl
      (fun _ _ ↦ trivial) (fun _ he heq ↦ hno (heq ▸ he))
  have hxx' : x = x' := by cases hy; rfl
  subst hxx'; rw [← hlen]
  exact SimpleGraph.le_egirth.mp (starGadget_egirth_ge hab hgirth) x q
    (isCycle_of_map_walk (Prod.mk b) hw hlen hsupp hedges)

private lemma colorable_succ_of_forall_degree_le_fin {d : ℕ} :
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v : Fin n, G.degree v ≤ d) → G.Colorable (d + 1)
  | 0, _, _, _ => ⟨SimpleGraph.Coloring.mk (fun x ↦ x.elim0) (fun {x} ↦ x.elim0)⟩
  | n + 1, G, _, hdeg => by
    obtain ⟨c'⟩ := colorable_succ_of_forall_degree_le_fin (G.comap Fin.castSucc) fun v ↦
      (Finset.card_le_card_of_injOn Fin.castSucc
        (fun u hu ↦ by rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hu ⊢; exact hu)
        (fun _ _ _ _ h ↦ Fin.castSucc_injective n h)).trans (hdeg v.castSucc)
    let nbrs := G.neighborFinset (Fin.last n)
    let used : Finset (Fin (d + 1)) := nbrs.attach.image fun ⟨u, hu⟩ ↦
      c' (u.castPred (G.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hu)).symm)
    have hlt : used.card < (Finset.univ : Finset (Fin (d + 1))).card := by
      have h1 : used.card ≤ nbrs.attach.card := Finset.card_image_le
      have h2 : nbrs.attach.card = G.degree (Fin.last n) := by
        rw [Finset.card_attach, SimpleGraph.degree]
      have h3 := hdeg (Fin.last n); simp only [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨col, _, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨SimpleGraph.Coloring.mk (Fin.lastCases col c') ?_⟩
    intro u v
    refine Fin.lastCases ?_ (fun u' ↦ ?_) u <;>
      refine Fin.lastCases ?_ (fun v' ↦ ?_) v <;> intro huv
    · exact (G.loopless.irrefl _ huv).elim
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]; intro heq
      exact hcol (Finset.mem_image.mpr
        ⟨⟨v'.castSucc, (SimpleGraph.mem_neighborFinset _ _ _).mpr huv⟩,
        Finset.mem_attach _ _, by simpa using heq.symm⟩)
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]; intro heq
      exact hcol (Finset.mem_image.mpr
        ⟨⟨u'.castSucc, (SimpleGraph.mem_neighborFinset _ _ _).mpr huv.symm⟩,
        Finset.mem_attach _ _, by simpa using heq⟩)
    · simp only [Fin.lastCases_castSucc]; exact c'.valid huv

private lemma reindex_regular_girth_colorable {U : Type*} [Fintype U]
    (S : SimpleGraph U) [DecidableRel S.Adj] (nR : ℕ) {d g : ℕ} (hcard : Fintype.card U = nR)
    (hreg : S.IsRegularOfDegree d) (hgirth : (g : ℕ∞) ≤ S.egirth) :
    ∃ (R : SimpleGraph (Fin nR)) (_ : DecidableRel R.Adj),
      R.IsRegularOfDegree d ∧ (g : ℕ∞) ≤ R.egirth ∧ R.Colorable (d + 1) := by
  classical
  let e : U ≃ Fin nR := (Fintype.equivFin U).trans (finCongr hcard)
  let R := S.comap e.symm
  have hregR := isRegularOfDegree_comap_equiv e hreg
  exact ⟨R, inferInstance, hregR, by rw [← (isoOfComapEquiv S e).egirth_eq]; exact hgirth,
    colorable_succ_of_forall_degree_le_fin R (fun v ↦ (hregR v).le)⟩

private lemma exists_decomp_of_mod_one {a b k x : ℕ} (ha : 1 ≤ a) (hb : b = k * a + 1)
    (hx : 2 * a * b ≤ x) : ∃ m r : ℕ, m * a + r * b = x ∧ x ≤ 2 * (m * a) := by
  let r := x % a
  have hrb_lt : r * b < a * b := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt x (by omega)) (by omega)
  have hx2 : 2 * (a * b) ≤ x := by rw [← mul_assoc]; exact hx
  have hdiv : (x / a) * a + r = x := by simpa [r, mul_comm] using Nat.div_add_mod x a
  have hrb_eq : r * b = r * k * a + r := by rw [hb]; ring
  have hrk_le : r * k ≤ x / a :=
    Nat.le_of_mul_le_mul_right (by omega : r * k * a ≤ (x / a) * a) (by omega)
  let m := x / a - r * k
  have hm : m * a + r * k * a = (x / a) * a := by rw [← add_mul, Nat.sub_add_cancel hrk_le]
  exact ⟨m, r, by omega, by omega⟩

private lemma exists_remainder_graph {n₀ d g : ℕ} (hd : 3 ≤ d) (hn₀ : 1 ≤ n₀)
    (G₀ : SimpleGraph (Fin n₀)) [DecidableRel G₀.Adj]
    (hreg₀ : G₀.IsRegularOfDegree d) (hgirth₀ : (g : ℕ∞) ≤ G₀.egirth) :
    ∃ (nR : ℕ) (R : SimpleGraph (Fin nR)) (_ : DecidableRel R.Adj),
      1 ≤ nR ∧ R.IsRegularOfDegree d ∧ (g : ℕ∞) ≤ R.egirth ∧ R.Colorable (d + 1) ∧
      ∀ n ≥ 2 * n₀ * nR, Even (d * n) →
        ∃ m r : ℕ, m * n₀ + r * nR = n ∧ n ≤ 2 * (m * n₀) := by
  classical
  let a₀ : Fin n₀ := ⟨0, by omega⟩
  have hne_nbr : (G₀.neighborFinset a₀).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
    have h0 := hreg₀ a₀; rw [SimpleGraph.degree, hemp] at h0; simp at h0; omega
  obtain ⟨b₀, hb₀⟩ := hne_nbr
  have hab : G₀.Adj a₀ b₀ := (SimpleGraph.mem_neighborFinset _ _ _).mp hb₀
  rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hd2k : d = 2 * k := by omega
    subst hd2k; let nR := k * n₀ + 1
    have hregS : (starGadget G₀ a₀ b₀ k).IsRegularOfDegree (2 * k) := by
      rintro (⟨⟩ | ⟨j, u⟩)
      · exact starGadget_degree_hub (G₀.ne_of_adj hab) k
      · exact starGadget_degree_copy hab hreg₀ (by omega) k j u
    obtain ⟨R, hdecR, hregR, hgirthR, hcolR⟩ :=
      reindex_regular_girth_colorable (starGadget G₀ a₀ b₀ k) nR
        (by simp [nR]; ring) hregS (starGadget_egirth_ge hab hgirth₀)
    exact ⟨nR, R, hdecR, by omega, hregR, hgirthR, hcolR,
      fun n hn _ ↦ exists_decomp_of_mod_one hn₀ rfl hn⟩
  · subst hk; let nR := 2 * (k * n₀ + 1)
    obtain ⟨R, hdecR, hregR, hgirthR, hcolR⟩ :=
      reindex_regular_girth_colorable (oddGadget G₀ a₀ b₀ k) nR
        (by simp [nR]; ring) (oddGadget_isRegularOfDegree hab hreg₀)
        (oddGadget_egirth_ge hab hgirth₀)
    have heven_n₀ : Even n₀ := by
      have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (G := G₀)
      rw [show ∑ v : Fin n₀, G₀.degree v = n₀ * (2 * k + 1) by simp [hreg₀.degree_eq]] at hsum
      have hev : Even (n₀ * (2 * k + 1)) := ⟨G₀.edgeFinset.card, by omega⟩
      exact (Nat.even_mul.mp hev).resolve_right (fun ⟨t, ht⟩ ↦ by omega)
    rcases heven_n₀ with ⟨M, hM⟩; have hn₀_eq : n₀ = 2 * M := by omega
    refine ⟨nR, R, hdecR, by omega, hregR, hgirthR, hcolR, fun n hn heven_dn ↦ ?_⟩
    rcases (Nat.even_mul.mp heven_dn).resolve_left (fun ⟨t, ht⟩ ↦ by omega) with ⟨N, hN⟩
    have hn_eq : n = 2 * N := by omega
    let b := (2 * k) * M + 1
    have hnR_eq : nR = 2 * b := by simp only [nR, b]; rw [hn₀_eq]; ring
    have h2Mb : 2 * (2 * M * b) = n₀ * nR := by rw [hn₀_eq, hnR_eq]; ring
    have hn2 : 2 * (n₀ * nR) ≤ n := by rw [← mul_assoc]; exact hn
    obtain ⟨m, r, hsum, hhalf⟩ :=
      exists_decomp_of_mod_one (a := M) (b := b) (k := 2 * k) (x := N) (by omega) rfl (by omega)
    exact ⟨m, r,
      calc m * n₀ + r * nR = 2 * (m * M + r * b) := by rw [hn₀_eq, hnR_eq]; ring
        _ = n := by rw [hsum, hn_eq],
      by have : 2 * (m * n₀) = 2 * (2 * (m * M)) := by rw [hn₀_eq]; ring
         omega⟩

end RemainderGadgets

/-! ### Disjoint Unions, Exact Binomial Counting, and Proposition `prop:frozen` -/

section DisjointUnionAndFreezing

private def disjointUnionGraph {n₀ nR : ℕ} (G₀ : SimpleGraph (Fin n₀))
    (R : SimpleGraph (Fin nR)) (m r : ℕ) :
    SimpleGraph ((Fin m × Fin n₀) ⊕ (Fin r × Fin nR)) where
  Adj u v := match u, v with
    | Sum.inl (i, a), Sum.inl (j, b) => i = j ∧ G₀.Adj a b
    | Sum.inr (i, a), Sum.inr (j, b) => i = j ∧ R.Adj a b
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases v with ⟨_, _⟩ | ⟨_, _⟩ <;>
      first | exact h.elim | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases u with ⟨_, a⟩ | ⟨_, a⟩
    · exact G₀.loopless.irrefl a h.2
    · exact R.loopless.irrefl a h.2⟩

private lemma disjointUnionGraph_isRegularOfDegree {n₀ nR d m r : ℕ}
    {G₀ : SimpleGraph (Fin n₀)} {R : SimpleGraph (Fin nR)}
    [DecidableRel G₀.Adj] [DecidableRel R.Adj]
    [DecidableRel (disjointUnionGraph G₀ R m r).Adj]
    (hG₀ : G₀.IsRegularOfDegree d) (hR : R.IsRegularOfDegree d) :
    (disjointUnionGraph G₀ R m r).IsRegularOfDegree d := by
  rintro (⟨i, a⟩ | ⟨i, a⟩)
  · refine (degree_eq_of_neighborFinset_image (G := disjointUnionGraph G₀ R m r) (H := G₀)
      (u := Sum.inl (i, a)) (v := a) (f := fun b ↦ Sum.inl (i, b)) (fun _ _ h ↦ by cases h; rfl)
      (Finset.ext fun x ↦ by
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
        rcases x with ⟨j, b⟩ | ⟨j, b⟩
        · change (i = j ∧ G₀.Adj a b) ↔ _
          refine ⟨fun ⟨hj, h⟩ ↦ ⟨b, (SimpleGraph.mem_neighborFinset _ _ _).mpr h, by rw [hj]⟩, ?_⟩
          rintro ⟨_, hb', heq⟩; cases heq
          exact ⟨rfl, (SimpleGraph.mem_neighborFinset _ _ _).mp hb'⟩
        · exact ⟨fun h ↦ h.elim, fun ⟨_, _, heq⟩ ↦ by cases heq⟩)).trans (hG₀ a)
  · refine (degree_eq_of_neighborFinset_image (G := disjointUnionGraph G₀ R m r) (H := R)
      (u := Sum.inr (i, a)) (v := a) (f := fun b ↦ Sum.inr (i, b)) (fun _ _ h ↦ by cases h; rfl)
      (Finset.ext fun x ↦ by
        rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
        rcases x with ⟨j, b⟩ | ⟨j, b⟩
        · exact ⟨fun h ↦ h.elim, fun ⟨_, _, heq⟩ ↦ by cases heq⟩
        · change (i = j ∧ R.Adj a b) ↔ _
          refine ⟨fun ⟨hj, h⟩ ↦ ⟨b, (SimpleGraph.mem_neighborFinset _ _ _).mpr h, by rw [hj]⟩, ?_⟩
          rintro ⟨_, hb', heq⟩; cases heq
          exact ⟨rfl, (SimpleGraph.mem_neighborFinset _ _ _).mp hb'⟩)).trans (hR a)

private lemma disjointUnionGraph_egirth_ge {n₀ nR m r g : ℕ}
    {G₀ : SimpleGraph (Fin n₀)} {R : SimpleGraph (Fin nR)}
    (hG₀ : (g : ℕ∞) ≤ G₀.egirth) (hR : (g : ℕ∞) ≤ R.egirth) :
    (g : ℕ∞) ≤ (disjointUnionGraph G₀ R m r).egirth := by
  rw [SimpleGraph.le_egirth]
  rintro (⟨i, u⟩ | ⟨i, u⟩) w hw
  · obtain ⟨v, q, hy, hlen, hsupp, hedges⟩ :=
      lift_walk_of_embed (G := G₀) (H := disjointUnionGraph G₀ R m r)
        (fun z ↦ Sum.inl (i, z)) (fun _ ↦ True) (fun _ ↦ True)
        (fun {_} w h _ _ ↦ match w, h with | Sum.inl (_, b), ⟨hj, hadj⟩ => ⟨b, by rw [hj], hadj⟩)
        w rfl (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
    have huv : u = v := by cases hy; rfl
    subst huv; rw [← hlen]
    exact SimpleGraph.le_egirth.mp hG₀ u q
      (isCycle_of_map_walk (fun z ↦ Sum.inl (i, z)) hw hlen hsupp hedges)
  · obtain ⟨v, q, hy, hlen, hsupp, hedges⟩ :=
      lift_walk_of_embed (G := R) (H := disjointUnionGraph G₀ R m r)
        (fun z ↦ Sum.inr (i, z)) (fun _ ↦ True) (fun _ ↦ True)
        (fun {_} w h _ _ ↦ match w, h with | Sum.inr (_, b), ⟨hj, hadj⟩ => ⟨b, by rw [hj], hadj⟩)
        w rfl (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
    have huv : u = v := by cases hy; rfl
    subst huv; rw [← hlen]
    exact SimpleGraph.le_egirth.mp hR u q
      (isCycle_of_map_walk (fun z ↦ Sum.inr (i, z)) hw hlen hsupp hedges)

private lemma disjointUnionGraph_colorable {n₀ nR m r k : ℕ}
    {G₀ : SimpleGraph (Fin n₀)} {R : SimpleGraph (Fin nR)}
    (hG₀ : G₀.Colorable k) (hR : R.Colorable k) :
    (disjointUnionGraph G₀ R m r).Colorable k := by
  obtain ⟨c₀⟩ := hG₀; obtain ⟨cR⟩ := hR
  refine ⟨SimpleGraph.Coloring.mk (Sum.elim (fun p ↦ c₀ p.2) (fun p ↦ cR p.2)) ?_⟩
  rintro (⟨_, _⟩ | ⟨_, _⟩) (⟨_, _⟩ | ⟨_, _⟩) h <;>
    first | exact h.elim | exact c₀.valid h.2 | exact cR.valid h.2

private lemma disjointUnionGraph_isFrozenAt_of_agree {n₀ nR m r k : ℕ}
    {G₀ : SimpleGraph (Fin n₀)} {R : SimpleGraph (Fin nR)}
    {σ₀ : G₀.Coloring (Fin k)} (hfrz : σ₀.IsFrozen) {j : Fin m}
    {τ : (disjointUnionGraph G₀ R m r).Coloring (Fin k)}
    (hagree : ∀ u : Fin n₀, τ (Sum.inl (j, u)) = σ₀ u) (u : Fin n₀) :
    IsFrozenAt (disjointUnionGraph G₀ R m r) k 1 (Sum.inl (j, u)) τ := by
  rw [isFrozenAt_iff]; intro σ hreach
  rw [sameCluster_iff, distanceColoringGraph_one_eq] at hreach
  obtain ⟨w⟩ := hreach
  have hall : ∀ v : Fin n₀, σ (Sum.inl (j, v)) = σ₀ v := by
    induction w with
    | nil => exact hagree
    | @cons τ₁ τ₂ _ hadj _ ih =>
      refine ih fun v ↦ ?_
      obtain ⟨vStar, hvStar, huniq⟩ := SimpleGraph.recoloringGraph_adj_iff_existsUnique.mp hadj
      by_cases hvv : vStar = Sum.inl (j, v)
      · subst hvv
        obtain ⟨w₀, hadj₀, hw₀⟩ :=
          hfrz v (τ₂ (Sum.inl (j, v))) (by rw [← hagree v]; exact hvStar.symm)
        have hτ₂w : τ₂ (Sum.inl (j, w₀)) = τ₁ (Sum.inl (j, w₀)) := by_contra fun hdiff ↦
          G₀.ne_of_adj hadj₀ (by cases huniq (Sum.inl (j, w₀)) (Ne.symm hdiff); rfl)
        have hadjH : (disjointUnionGraph G₀ R m r).Adj (Sum.inl (j, v)) (Sum.inl (j, w₀)) :=
          ⟨rfl, hadj₀⟩
        exact (τ₂.valid hadjH (by rw [hτ₂w, hagree w₀, hw₀])).elim
      · have heq : τ₁ (Sum.inl (j, v)) = τ₂ (Sum.inl (j, v)) :=
          by_contra fun hdiff ↦ hvv (huniq (Sum.inl (j, v)) hdiff).symm
        rw [← heq, hagree v]
  rw [hagree u, hall u]

private def splitColoringEquiv (n₀ nR m r k : ℕ) :
    (((Fin m × Fin n₀) ⊕ (Fin r × Fin nR)) → Fin k) ≃
      (Fin m → Fin n₀ → Fin k) × (Fin r → Fin nR → Fin k) where
  toFun c := (fun j u ↦ c (Sum.inl (j, u)), fun j u ↦ c (Sum.inr (j, u)))
  invFun p := Sum.elim (fun ju ↦ p.1 ju.1 ju.2) (fun ju ↦ p.2 ju.1 ju.2)
  left_inv c := by funext x; rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
  right_inv p := by rcases p with ⟨_, _⟩; rfl

private lemma mem_kColoringSet_disjointUnionGraph_iff {n₀ nR m r k : ℕ}
    {G₀ : SimpleGraph (Fin n₀)} {R : SimpleGraph (Fin nR)}
    {c : ((Fin m × Fin n₀) ⊕ (Fin r × Fin nR)) → Fin k} :
    c ∈ kColoringSet (disjointUnionGraph G₀ R m r) k ↔
      (splitColoringEquiv n₀ nR m r k c) ∈
        (Fintype.piFinset (fun _ : Fin m ↦ kColoringSet G₀ k)) ×ˢ
          (Fintype.piFinset (fun _ : Fin r ↦ kColoringSet R k)) := by
  simp only [mem_kColoringSet, Finset.mem_product, Fintype.mem_piFinset, splitColoringEquiv,
    Equiv.coe_fn_mk]
  refine ⟨fun hc ↦ ⟨fun j a b hab ↦ hc (u := Sum.inl (j, a)) (v := Sum.inl (j, b)) ⟨rfl, hab⟩,
      fun j a b hab ↦ hc (u := Sum.inr (j, a)) (v := Sum.inr (j, b)) ⟨rfl, hab⟩⟩,
    fun ⟨h1, h2⟩ u v huv ↦ ?_⟩
  rcases u with ⟨i, a⟩ | ⟨i, a⟩ <;> rcases v with ⟨j, b⟩ | ⟨j, b⟩
  · rcases huv with ⟨rfl, hab⟩; exact h1 i hab
  · exact huv.elim
  · exact huv.elim
  · rcases huv with ⟨rfl, hab⟩; exact h2 i hab

private lemma card_filter_disjointUnionGraph {n₀ nR m r k : ℕ}
    {G₀ : SimpleGraph (Fin n₀)} {R : SimpleGraph (Fin nR)}
    (Q : (Fin m → Fin n₀ → Fin k) → Prop) [DecidablePred Q] :
    ((kColoringSet (disjointUnionGraph G₀ R m r) k).filter
        (fun c ↦ Q (fun j u ↦ c (Sum.inl (j, u))))).card =
      ((Fintype.piFinset (fun _ : Fin m ↦ kColoringSet G₀ k)).filter Q).card *
        (kColoringSet R k).card ^ r := by
  classical
  let P₀ := (Fintype.piFinset (fun _ : Fin m ↦ kColoringSet G₀ k)).filter Q
  let PR := Fintype.piFinset (fun _ : Fin r ↦ kColoringSet R k)
  have hbij : ((kColoringSet (disjointUnionGraph G₀ R m r) k).filter
      (fun c ↦ Q (fun j u ↦ c (Sum.inl (j, u))))).card = (P₀ ×ˢ PR).card := by
    refine Finset.card_bij (fun c _ ↦ splitColoringEquiv n₀ nR m r k c) ?_
      (fun _ _ _ _ h ↦ (splitColoringEquiv n₀ nR m r k).injective h) ?_
    · intro c hc; rw [Finset.mem_filter] at hc
      have hm := Finset.mem_product.mp (mem_kColoringSet_disjointUnionGraph_iff.mp hc.1)
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, hc.2⟩, hm.2⟩
    · intro p hp; rw [Finset.mem_product] at hp; have hp1 := Finset.mem_filter.mp hp.1
      refine ⟨(splitColoringEquiv n₀ nR m r k).symm p, ?_, Equiv.apply_symm_apply _ p⟩
      rw [Finset.mem_filter, mem_kColoringSet_disjointUnionGraph_iff, Equiv.apply_symm_apply]
      exact ⟨Finset.mem_product.mpr ⟨hp1.1, hp.2⟩, hp1.2⟩
  rw [hbij, Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private def goodCopyCount {n₀ nR m r k : ℕ} (c₀ : Fin n₀ → Fin k)
    (c : ((Fin m × Fin n₀) ⊕ (Fin r × Fin nR)) → Fin k) : ℕ :=
  (Finset.univ.filter fun j : Fin m ↦ (fun u : Fin n₀ ↦ c (Sum.inl (j, u))) = c₀).card

private lemma card_filter_goodCopyCount_le_div_eq_binomial {n₀ nR m r k : ℕ}
    {G₀ : SimpleGraph (Fin n₀)} {R : SimpleGraph (Fin nR)}
    {c₀ : Fin n₀ → Fin k} (hc₀ : c₀ ∈ kColoringSet G₀ k) (hR : R.Colorable k)
    {b : ℕ} (hb : b ≤ m) (p₀ : unitInterval)
    (hp₀ : (p₀ : ℝ) = 1 / ((kColoringSet G₀ k).card : ℝ)) :
    ((((kColoringSet (disjointUnionGraph G₀ R m r) k).filter
        (fun c ↦ goodCopyCount c₀ c ≤ b)).card : ℝ) /
        ((kColoringSet (disjointUnionGraph G₀ R m r) k).card : ℝ)) =
      Bin(m, p₀).real (Set.Iic b) := by
  classical
  let H := disjointUnionGraph G₀ R m r
  set s₀ : ℕ := (kColoringSet G₀ k).card
  let S₀ := kColoringSet G₀ k
  have hcardH : (kColoringSet H k).card = s₀ ^ m * (kColoringSet R k).card ^ r := by
    simpa [H, s₀, Fintype.card_piFinset] using
      card_filter_disjointUnionGraph (G₀ := G₀) (R := R) (m := m) (r := r) (k := k) (fun _ ↦ True)
  have hcard_eq : ∀ t ≤ m,
      ((kColoringSet H k).filter (fun c ↦ goodCopyCount c₀ c = t)).card =
        m.choose t * (s₀ - 1) ^ (m - t) * (kColoringSet R k).card ^ r := by
    intro t _
    let Q : (Fin m → Fin n₀ → Fin k) → Prop :=
      fun f ↦ (Finset.univ.filter fun j : Fin m ↦ f j = c₀).card = t
    change ((kColoringSet (disjointUnionGraph G₀ R m r) k).filter
      (fun c ↦ Q (fun j u ↦ c (Sum.inl (j, u))))).card = _
    rw [card_filter_disjointUnionGraph (G₀ := G₀) (R := R) (m := m) (r := r) (k := k) Q]
    congr 1
    let P₀ := (Fintype.piFinset (fun _ : Fin m ↦ S₀)).filter Q
    let g : (Fin m → Fin n₀ → Fin k) → Finset (Fin m) :=
      fun f ↦ Finset.univ.filter fun j ↦ f j = c₀
    have hmaps : ∀ f ∈ P₀, g f ∈ Finset.powersetCard t (Finset.univ : Finset (Fin m)) :=
      fun _ hf ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ A ∈ Finset.powersetCard t (Finset.univ : Finset (Fin m)),
        (P₀.filter fun f ↦ g f = A).card = (s₀ - 1) ^ (m - t) := by
      intro A hA; rw [Finset.mem_powersetCard] at hA
      have heqSet : P₀.filter (fun f ↦ g f = A) =
          Fintype.piFinset (fun j : Fin m ↦ if j ∈ A then ({c₀} : Finset _) else S₀.erase c₀) := by
        ext f; simp only [P₀, Q, g, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun ⟨⟨hfS, _⟩, hgf⟩ j ↦ ?_, fun hf ↦ ?_⟩
        · by_cases hj : j ∈ A
          · simp [hj, (Finset.mem_filter.mp (hgf ▸ hj)).2]
          · have hj' : j ∉ Finset.univ.filter (fun j : Fin m ↦ f j = c₀) := hgf ▸ hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
            simp [hj, Finset.mem_erase, hj', hfS j]
        · have hgf : Finset.univ.filter (fun j : Fin m ↦ f j = c₀) = A := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have hfj := hf j
            by_cases hj : j ∈ A
            · simp only [hj, ↓reduceIte, Finset.mem_singleton] at hfj; simp [hj, hfj]
            · simp only [hj, ↓reduceIte, Finset.mem_erase] at hfj; simp [hj, hfj.1]
          refine ⟨⟨fun j ↦ ?_, by rw [hgf, hA.2]⟩, hgf⟩
          have hfj := hf j
          by_cases hj : j ∈ A
          · simp only [hj, ↓reduceIte, Finset.mem_singleton] at hfj; exact hfj ▸ hc₀
          · simp only [hj, ↓reduceIte, Finset.mem_erase] at hfj; exact hfj.2
      have hprod_card : ∀ j ∈ (Finset.univ : Finset (Fin m)),
          (if j ∈ A then ({c₀} : Finset _) else S₀.erase c₀).card =
            if j ∈ A then 1 else s₀ - 1 := fun j _ ↦ by
        by_cases hj : j ∈ A
        · simp [hj]
        · simp only [hj, ↓reduceIte]; exact Finset.card_erase_of_mem hc₀
      rw [heqSet, Fintype.card_piFinset, Finset.prod_congr rfl hprod_card, Finset.prod_ite,
        Finset.prod_const_one, one_mul, Finset.prod_const,
        show Finset.univ.filter (fun j : Fin m ↦ j ∉ A) = Finset.univ \ A by ext j; simp,
        Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
        hA.2]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hs₀_ge : 1 ≤ s₀ := Finset.one_le_card.mpr ⟨c₀, hc₀⟩
  have hs₀_pos : (0 : ℝ) < (s₀ : ℝ) := by exact_mod_cast (show 0 < s₀ by omega)
  have hsRr_pos : (0 : ℝ) < ((kColoringSet R k).card : ℝ) ^ r :=
    pow_pos (by exact_mod_cast (kColoringSet_nonempty_iff.mpr hR).card_pos) r
  have hsum : ((kColoringSet H k).filter (fun c ↦ goodCopyCount c₀ c ≤ b)).card =
      ∑ t ∈ Finset.range (b + 1),
        ((kColoringSet H k).filter (fun c ↦ goodCopyCount c₀ c = t)).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (fun _ hc ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hc).2))]
    refine Finset.sum_congr rfl fun t ht ↦ ?_; congr 1; ext c; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hc, _⟩, hct⟩ ↦ ⟨hc, hct⟩,
      fun ⟨hc, hct⟩ ↦ ⟨⟨hc, hct ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)⟩, hct⟩⟩
  rw [hsum, Nat.cast_sum, Finset.sum_div, ProbabilityTheory.binomial_real_Iic_eq_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htm : t ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)).trans hb
  rw [hcard_eq t htm, hcardH]
  have hsub : ((s₀ - 1 : ℕ) : ℝ) = (s₀ : ℝ) - 1 := by simpa using Nat.cast_sub hs₀_ge
  have h1mp : (1 : ℝ) - (p₀ : ℝ) = ((s₀ : ℝ) - 1) / (s₀ : ℝ) := by
    rw [hp₀]; field_simp [hs₀_pos.ne']
  have hpow : (s₀ : ℝ) ^ m = (s₀ : ℝ) ^ t * (s₀ : ℝ) ^ (m - t) := by
    rw [← pow_add, Nat.add_sub_of_le htm]
  push_cast; rw [hsub, h1mp, hp₀, div_pow, div_pow, one_pow]
  field_simp [hs₀_pos.ne', hsRr_pos.ne', pow_ne_zero m hs₀_pos.ne',
    pow_ne_zero t hs₀_pos.ne', pow_ne_zero (m - t) hs₀_pos.ne']
  rw [hpow]; ring

private noncomputable def frozenCount {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (σ : G.Coloring (Fin k)) : ℕ :=
  Nat.card {v : V | IsFrozenAt G k 1 v σ}

private lemma uniformKColoringMeasure_iso_frozen_eq {U V : Type*} [Fintype U] [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} (iso : H ≃g G) (k : ℕ) (thresh : ℝ) :
    (uniformKColoringMeasure G k).real
        {σ | ∃ hσ : σ ∈ kColoringSet G k,
          thresh ≤ (frozenCount G k ((coloringEquivKColoringSet G k).symm ⟨σ, hσ⟩) : ℝ)} =
      (uniformKColoringMeasure H k).real
        {σ | ∃ hσ : σ ∈ kColoringSet H k,
          thresh ≤ (frozenCount H k ((coloringEquivKColoringSet H k).symm ⟨σ, hσ⟩) : ℝ)} := by
  classical
  rw [uniformKColoringMeasure_real_setOf, uniformKColoringMeasure_real_setOf]
  let eC : (U → Fin k) ≃ (V → Fin k) :=
    { toFun := fun c v ↦ c (iso.symm v), invFun := fun c u ↦ c (iso u),
      left_inv := fun _ ↦ by funext _; simp, right_inv := fun _ ↦ by funext _; simp }
  have hmem : ∀ c : U → Fin k, c ∈ kColoringSet H k ↔ eC c ∈ kColoringSet G k := fun c ↦ by
    simp only [mem_kColoringSet, eC, Equiv.coe_fn_mk]
    exact ⟨fun hc _ _ huv ↦ hc (iso.symm.map_rel_iff.mpr huv),
      fun hc _ _ huv ↦ by simpa using hc (iso.map_rel_iff.mpr huv)⟩
  have hcard_all : (kColoringSet G k).card = (kColoringSet H k).card :=
    Finset.card_bij (fun c _ ↦ eC.symm c)
      (fun c hc ↦ (hmem (eC.symm c)).mpr (by simpa using hc))
      (fun _ _ _ _ h ↦ eC.symm.injective h)
      (fun c hc ↦ ⟨eC c, (hmem c).mp hc, eC.symm_apply_apply c⟩)
  have hfrz_equiv : ∀ (c : U → Fin k) (hc : c ∈ kColoringSet H k),
      frozenCount G k ((coloringEquivKColoringSet G k).symm ⟨eC c, (hmem c).mp hc⟩) =
        frozenCount H k ((coloringEquivKColoringSet H k).symm ⟨c, hc⟩) := by
    intro c hc
    let τH := (coloringEquivKColoringSet H k).symm ⟨c, hc⟩
    let τG := (coloringEquivKColoringSet G k).symm ⟨eC c, (hmem c).mp hc⟩
    let R := SimpleGraph.recoloringGraphIso iso (Equiv.refl (Fin k))
    have hτG : τG = R τH := by ext v; simp [τG, τH, R, eC]
    refine Nat.card_congr
      { toFun := fun ⟨v, hv⟩ ↦ ⟨iso.symm v, ?_⟩, invFun := fun ⟨u, hu⟩ ↦ ⟨iso u, ?_⟩,
        left_inv := fun ⟨_, _⟩ ↦ by ext; simp, right_inv := fun ⟨_, _⟩ ↦ by ext; simp }
    · simp only [Set.mem_ofPred_eq, isFrozenAt_iff] at hv ⊢
      intro σH hreachH; rw [sameCluster_iff, distanceColoringGraph_one_eq] at hreachH
      have hreachG : SameCluster G k 1 τG (R σH) := by
        rw [sameCluster_iff, distanceColoringGraph_one_eq, hτG]; exact hreachH.map R.toHom
      simpa [τG, τH, R, eC] using hv (R σH) hreachG
    · simp only [Set.mem_ofPred_eq, isFrozenAt_iff] at hu ⊢
      intro σG hreachG
      have hreachG' : (G.recoloringGraph (Fin k)).Reachable (R τH) σG := by
        rw [← hτG]; exact (distanceColoringGraph_one_eq G k ▸ sameCluster_iff.mp hreachG)
      have hreachH : SameCluster H k 1 τH (R.symm σG) := by
        rw [sameCluster_iff, distanceColoringGraph_one_eq]; simpa using hreachG'.map R.symm.toHom
      simpa [τG, τH, R, eC] using hu (R.symm σG) hreachH
  have hcard_filt :
      ((kColoringSet G k).filter fun σ ↦ ∃ hσ : σ ∈ kColoringSet G k,
          thresh ≤ (frozenCount G k ((coloringEquivKColoringSet G k).symm ⟨σ, hσ⟩) : ℝ)).card =
      ((kColoringSet H k).filter fun σ ↦ ∃ hσ : σ ∈ kColoringSet H k,
          thresh ≤ (frozenCount H k ((coloringEquivKColoringSet H k).symm ⟨σ, hσ⟩) : ℝ)).card := by
    refine Finset.card_bij (fun c _ ↦ eC.symm c) ?_ (fun _ _ _ _ h ↦ eC.symm.injective h) ?_
    · intro c hc; rw [Finset.mem_filter] at hc ⊢
      have hc' : eC.symm c ∈ kColoringSet H k := (hmem (eC.symm c)).mpr (by simpa using hc.1)
      refine ⟨hc', hc', ?_⟩
      obtain ⟨_, hth⟩ := hc.2
      have hEq' := hfrz_equiv (eC.symm c) hc'; simp only [eC.apply_symm_apply c] at hEq'
      rwa [← hEq']
    · intro c hc; rw [Finset.mem_filter] at hc
      refine ⟨eC c, Finset.mem_filter.mpr ⟨(hmem c).mp hc.1, (hmem c).mp hc.1, ?_⟩,
        eC.symm_apply_apply c⟩
      obtain ⟨_, hth⟩ := hc.2; rwa [hfrz_equiv c hc.1]
  rw [hcard_filt, hcard_all]

/-- **Proposition 3.11** (`prop:frozen`): for every `g ≥ 3` and `d ≥ 3`, there exist constants
`c, c' > 0` and a threshold `N₀` such that for every admissible `n ≥ N₀` with `Even (d * n)`,
there exists a `d`-regular `n`-vertex `(d + 1)`-colourable graph `G` of extended girth at least
`g` in which a uniformly random proper `(d + 1)`-colouring has at least `c * n` `1`-frozen
vertices with probability at least `1 - exp (-c' * n)`. -/
theorem exists_regular_highGirth_linear_frozen_whp {g d : ℕ} (hg : 3 ≤ g) (hd : 3 ≤ d) :
    ∃ c > 0, ∃ c' > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, Even (d * n) →
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.IsRegularOfDegree d ∧ (g : ℕ∞) ≤ G.egirth ∧ G.Colorable (d + 1) ∧
          1 - Real.exp (-c' * n) ≤
            (uniformKColoringMeasure G (d + 1)).real
              {σ | ∃ hσ : σ ∈ kColoringSet G (d + 1),
                c * (n : ℝ) ≤
                  (Nat.card {v : Fin n |
                    IsFrozenAt G (d + 1) 1 v
                      ((coloringEquivKColoringSet G (d + 1)).symm ⟨σ, hσ⟩)} : ℝ)} := by
  classical
  obtain ⟨n₀, G₀, _, hn₀, hreg₀, hgirth₀, σ₀, hfrz₀_at⟩ :=
    exists_regular_highGirth_frozen_coloring hd hg
  have hfrz₀ : σ₀.IsFrozen := isFrozen_iff_forall_isFrozenAt_one.mpr hfrz₀_at
  obtain ⟨nR, R, _, _, hregR, hgirthR, hcolR, hdecomp⟩ :=
    exists_remainder_graph hd hn₀ G₀ hreg₀ hgirth₀
  let k := d + 1
  let c₀ : Fin n₀ → Fin k := (σ₀ : Fin n₀ → Fin k)
  have hc₀ : c₀ ∈ kColoringSet G₀ k := mem_kColoringSet.mpr fun _ _ h ↦ σ₀.valid h
  let s₀ : ℕ := (kColoringSet G₀ k).card
  have hs₀_ge : 1 ≤ s₀ := Finset.one_le_card.mpr ⟨c₀, hc₀⟩
  have hs₀_le : s₀ ≤ k ^ n₀ := (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
  have hs₀_pos : (0 : ℝ) < (s₀ : ℝ) := by exact_mod_cast (show 0 < s₀ by omega)
  have hkn_pos : (0 : ℝ) < (k : ℝ) ^ n₀ := by positivity
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast (show 0 < n₀ by omega)
  let c : ℝ := 1 / (4 * (k : ℝ) ^ n₀)
  let c' : ℝ := 1 / (16 * (n₀ : ℝ) * (k : ℝ) ^ n₀)
  refine ⟨c, by positivity, c', by positivity, 2 * n₀ * nR, fun n hn heven_n ↦ ?_⟩
  obtain ⟨m, r, hsum_n, hhalf⟩ := hdecomp n hn heven_n
  let H := disjointUnionGraph G₀ R m r
  have hcolH : H.Colorable k := disjointUnionGraph_colorable ⟨σ₀⟩ hcolR
  let U := (Fin m × Fin n₀) ⊕ (Fin r × Fin nR)
  let e : U ≃ Fin n := (Fintype.equivFin U).trans (finCongr (by simp [U, hsum_n]))
  let G := H.comap e.symm
  let iso := isoOfComapEquiv H e
  refine ⟨G, inferInstance,
    isRegularOfDegree_comap_equiv e (disjointUnionGraph_isRegularOfDegree hreg₀ hregR),
    by rw [← iso.egirth_eq]; exact disjointUnionGraph_egirth_ge hgirth₀ hgirthR,
    by obtain ⟨τ⟩ := hcolH; exact ⟨τ.comp iso.symm.toHom⟩, ?_⟩
  change 1 - Real.exp (-c' * n) ≤ (uniformKColoringMeasure G k).real
    {σ | ∃ hσ : σ ∈ kColoringSet G k,
      c * (n : ℝ) ≤ (frozenCount G k ((coloringEquivKColoringSet G k).symm ⟨σ, hσ⟩) : ℝ)}
  rw [uniformKColoringMeasure_iso_frozen_eq iso k (c * (n : ℝ)), uniformKColoringMeasure_real_setOf]
  let p₀ : unitInterval :=
    ⟨1 / (s₀ : ℝ), ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hs₀_ge) hs₀_pos.le⟩⟩
  have hp₀_ge : 1 / (k : ℝ) ^ n₀ ≤ (p₀ : ℝ) :=
    one_div_le_one_div_of_le hs₀_pos (by exact_mod_cast hs₀_le)
  let b : ℕ := Nat.floor ((1 - (1 / 2 : ℝ)) * ((p₀ : ℝ) * m))
  have hpm_nonneg : 0 ≤ (1 - (1 / 2 : ℝ)) * ((p₀ : ℝ) * m) := by
    have := unitInterval.nonneg p₀; positivity
  have hb_le_m : b ≤ m := Nat.floor_le_of_le (by have := unitInterval.le_one p₀; nlinarith)
  have hHcard_pos : (0 : ℝ) < ((kColoringSet H k).card : ℝ) := by
    exact_mod_cast (kColoringSet_nonempty_iff.mpr hcolH).card_pos
  let goodPred : (U → Fin k) → Prop := fun σ ↦
    ∃ hσ : σ ∈ kColoringSet H k,
      c * (n : ℝ) ≤ (frozenCount H k ((coloringEquivKColoringSet H k).symm ⟨σ, hσ⟩) : ℝ)
  have hcompl :
      (((kColoringSet H k).filter goodPred).card : ℝ) / ((kColoringSet H k).card : ℝ) =
        1 - (((kColoringSet H k).filter fun σ ↦ ¬ goodPred σ).card : ℝ) /
          ((kColoringSet H k).card : ℝ) := by
    have haddR : (((kColoringSet H k).filter goodPred).card : ℝ) +
        (((kColoringSet H k).filter fun σ ↦ ¬ goodPred σ).card : ℝ) =
        ((kColoringSet H k).card : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := kColoringSet H k) (p := goodPred)
    field_simp [hHcard_pos.ne']; linarith
  rw [hcompl]
  have hhalfR : (n : ℝ) ≤ 2 * ((m : ℝ) * (n₀ : ℝ)) := by exact_mod_cast hhalf
  have h1 : (1 / (k : ℝ) ^ n₀) * ((n : ℝ) / 2) ≤ (p₀ : ℝ) * ((m : ℝ) * (n₀ : ℝ)) :=
    calc (1 / (k : ℝ) ^ n₀) * ((n : ℝ) / 2)
        ≤ (1 / (k : ℝ) ^ n₀) * ((m : ℝ) * (n₀ : ℝ)) := by gcongr; linarith
      _ ≤ (p₀ : ℝ) * ((m : ℝ) * (n₀ : ℝ)) := by gcongr
  have hsub_bad :
      (kColoringSet H k).filter (fun σ ↦ ¬ goodPred σ) ⊆
        (kColoringSet H k).filter (fun σ ↦ goodCopyCount c₀ σ ≤ b) := by
    intro σ hσ; rw [Finset.mem_filter] at hσ ⊢; refine ⟨hσ.1, ?_⟩
    by_contra hgt; push Not at hgt
    have hgtR : (1 - (1 / 2 : ℝ)) * ((p₀ : ℝ) * m) < (goodCopyCount c₀ σ : ℝ) := by
      have hfloor := Nat.lt_floor_add_one ((1 - (1 / 2 : ℝ)) * ((p₀ : ℝ) * m))
      have hleR : (b : ℝ) + 1 ≤ (goodCopyCount c₀ σ : ℝ) := by exact_mod_cast hgt
      dsimp only [b] at hleR; linarith
    apply hσ.2; refine ⟨hσ.1, ?_⟩
    let τ := (coloringEquivKColoringSet H k).symm ⟨σ, hσ.1⟩
    have hfrz_ge : goodCopyCount c₀ σ * n₀ ≤ frozenCount H k τ := by
      rw [frozenCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
      let A := Finset.univ.filter fun j : Fin m ↦ (fun u : Fin n₀ ↦ σ (Sum.inl (j, u))) = c₀
      rw [show goodCopyCount c₀ σ * n₀ = (A ×ˢ (Finset.univ : Finset (Fin n₀))).card by
        simp [A, goodCopyCount]]
      refine Finset.card_le_card_of_injOn (fun p ↦ Sum.inl p) ?_ (fun _ _ _ _ h ↦ Sum.inl.inj h)
      rintro ⟨j, u⟩ hju; simp only [Finset.mem_coe, Finset.mem_product] at hju
      have hj := (Finset.mem_filter.mp hju.1).2
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, disjointUnionGraph_isFrozenAt_of_agree hfrz₀ (fun w ↦ ?_) u⟩
      rw [coloringEquivKColoringSet_symm_apply]; exact congrFun hj w
    have hfrz_geR : (goodCopyCount c₀ σ : ℝ) * (n₀ : ℝ) ≤ (frozenCount H k τ : ℝ) := by
      exact_mod_cast hfrz_ge
    have hbound : c * (n : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((p₀ : ℝ) * m) * (n₀ : ℝ) :=
      calc c * (n : ℝ) = (1 / 2) * ((1 / (k : ℝ) ^ n₀) * ((n : ℝ) / 2)) := by simp only [c]; ring
        _ ≤ (1 / 2) * ((p₀ : ℝ) * ((m : ℝ) * (n₀ : ℝ))) := by gcongr
        _ = (1 - (1 / 2 : ℝ)) * ((p₀ : ℝ) * m) * (n₀ : ℝ) := by ring
    nlinarith
  have hbad_le :
      (((kColoringSet H k).filter fun σ ↦ ¬ goodPred σ).card : ℝ) /
          ((kColoringSet H k).card : ℝ) ≤ Bin(m, p₀).real (Set.Iic b) := by
    rw [← card_filter_goodCopyCount_le_div_eq_binomial hc₀ hcolR hb_le_m p₀ rfl]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_bad) hHcard_pos.le
  have hchernoff :
      Bin(m, p₀).real (Set.Iic b) ≤ Real.exp (-((p₀ : ℝ) * m) * (1 / 2 : ℝ) ^ 2 / 2) := by
    rw [show (Set.Iic b : Set ℕ) = {t : ℕ | (t : ℝ) ≤ (1 - (1 / 2 : ℝ)) * ((p₀ : ℝ) * m)} by
      ext t; simp only [Set.mem_Iic, Set.mem_ofPred_eq, b]; exact Nat.le_floor_iff hpm_nonneg]
    exact ProbabilityTheory.binomial_real_le_one_sub_mul_le_exp m p₀ (by norm_num)
  have hexp_le : Real.exp (-((p₀ : ℝ) * m) * (1 / 2 : ℝ) ^ 2 / 2) ≤ Real.exp (-c' * n) := by
    refine Real.exp_le_exp.mpr ?_
    have h2 : c' * (n : ℝ) * (n₀ : ℝ) ≤ ((p₀ : ℝ) * m) * (1 / 2 : ℝ) ^ 2 / 2 * (n₀ : ℝ) :=
      calc c' * (n : ℝ) * (n₀ : ℝ)
          = (1 / 8) * ((1 / (k : ℝ) ^ n₀) * ((n : ℝ) / 2)) := by
              simp only [c']; field_simp [hn₀_pos.ne', hkn_pos.ne']; ring
        _ ≤ (1 / 8) * ((p₀ : ℝ) * ((m : ℝ) * (n₀ : ℝ))) := by gcongr
        _ = ((p₀ : ℝ) * m) * (1 / 2 : ℝ) ^ 2 / 2 * (n₀ : ℝ) := by ring
    linarith [le_of_mul_le_mul_right h2 hn₀_pos]
  linarith

/-- Counting-ratio form of Proposition 3.11 (`prop:frozen`): at least a
`1 - exp (-c' * n)` fraction of all proper `(d + 1)`-colourings `σ : G.Coloring (Fin (d + 1))`
have at least `c * n` `1`-frozen vertices. -/
theorem exists_regular_highGirth_linear_frozen_card_ratio {g d : ℕ} (hg : 3 ≤ g) (hd : 3 ≤ d) :
    ∃ c > 0, ∃ c' > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, Even (d * n) →
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.IsRegularOfDegree d ∧ (g : ℕ∞) ≤ G.egirth ∧ G.Colorable (d + 1) ∧
          (1 - Real.exp (-c' * n)) * (Fintype.card (G.Coloring (Fin (d + 1))) : ℝ) ≤
            (Nat.card {σ : G.Coloring (Fin (d + 1)) |
              c * (n : ℝ) ≤ (Nat.card {v : Fin n | IsFrozenAt G (d + 1) 1 v σ} : ℝ)} : ℝ) := by
  classical
  obtain ⟨c, hc, c', hc', N₀, hmain⟩ := exists_regular_highGirth_linear_frozen_whp hg hd
  refine ⟨c, hc, c', hc', N₀, fun n hn heven ↦ ?_⟩
  obtain ⟨G, hdec, hreg, hgirth, hcol, hprob⟩ := hmain n hn heven
  refine ⟨G, hdec, hreg, hgirth, hcol, ?_⟩
  rw [uniformKColoringMeasure_real_setOf] at hprob
  have hpos : (0 : ℝ) < ((kColoringSet G (d + 1)).card : ℝ) := by
    exact_mod_cast (kColoringSet_nonempty_iff.mpr hcol).card_pos
  have hmul := (le_div_iff₀ hpos).mp hprob; rw [card_kColoringSet] at hmul
  have hcard_eq :
      ((kColoringSet G (d + 1)).filter fun σ ↦ ∃ hσ : σ ∈ kColoringSet G (d + 1),
          c * (n : ℝ) ≤ (frozenCount G (d + 1)
            ((coloringEquivKColoringSet G (d + 1)).symm ⟨σ, hσ⟩) : ℝ)).card =
      Nat.card {σ : G.Coloring (Fin (d + 1)) | c * (n : ℝ) ≤ (frozenCount G (d + 1) σ : ℝ)} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij
      (fun σ hσ ↦ (coloringEquivKColoringSet G (d + 1)).symm ⟨σ, (Finset.mem_filter.mp hσ).1⟩)
      (fun _ hσ ↦ by rw [Finset.mem_filter] at hσ ⊢; exact ⟨Finset.mem_univ _, hσ.2.choose_spec⟩)
      (fun _ _ _ _ heq ↦
        congrArg Subtype.val ((coloringEquivKColoringSet G (d + 1)).symm.injective heq))
      (fun τ hτ ↦ ?_)
    have hsymm := (coloringEquivKColoringSet G (d + 1)).symm_apply_apply τ
    refine ⟨(coloringEquivKColoringSet G (d + 1) τ).1,
      Finset.mem_filter.mpr ⟨(coloringEquivKColoringSet G (d + 1) τ).2,
        (coloringEquivKColoringSet G (d + 1) τ).2, ?_⟩, hsymm⟩
    rw [hsymm]; exact (Finset.mem_filter.mp hτ).2
  exact hcard_eq ▸ hmul

/-- Asymptotic w.h.p. form of Proposition 3.11 (`prop:frozen`): as `n → ∞` over admissible orders
(`Even (d * n)`), the probability of having at least `c * n` `1`-frozen vertices converges to
`1`. -/
theorem exists_regular_highGirth_linear_frozen_tendsto {g d : ℕ} (hg : 3 ≤ g) (hd : 3 ≤ d) :
    ∃ c > 0, ∃ N₀ : ℕ, ∃ p : ℕ → ℝ,
      (∀ n ≥ N₀, Even (d * n) →
        ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
          G.IsRegularOfDegree d ∧ (g : ℕ∞) ≤ G.egirth ∧ G.Colorable (d + 1) ∧
            p n = (uniformKColoringMeasure G (d + 1)).real
              {σ | ∃ hσ : σ ∈ kColoringSet G (d + 1),
                c * (n : ℝ) ≤ (Nat.card {v : Fin n | IsFrozenAt G (d + 1) 1 v
                  ((coloringEquivKColoringSet G (d + 1)).symm ⟨σ, hσ⟩)} : ℝ)}) ∧
      Filter.Tendsto p Filter.atTop (nhds 1) := by
  classical
  obtain ⟨c, hc, c', hc', N₀, hmain⟩ := exists_regular_highGirth_linear_frozen_whp hg hd
  let p : ℕ → ℝ := fun n ↦
    if h : n ≥ N₀ ∧ Even (d * n) then
      (uniformKColoringMeasure (hmain n h.1 h.2).choose (d + 1)).real
        {σ | ∃ hσ : σ ∈ kColoringSet (hmain n h.1 h.2).choose (d + 1),
          c * (n : ℝ) ≤ (frozenCount (hmain n h.1 h.2).choose (d + 1)
            ((coloringEquivKColoringSet (hmain n h.1 h.2).choose (d + 1)).symm ⟨σ, hσ⟩) : ℝ)}
    else 1
  refine ⟨c, hc, N₀, p, fun n hn heven ↦ ?_, ?_⟩
  · obtain ⟨hdec, hreg, hgirth, hcol, _⟩ := (hmain n hn heven).choose_spec
    exact ⟨(hmain n hn heven).choose, hdec, hreg, hgirth, hcol,
      by simp only [p, hn, heven, and_self, ↓reduceDIte]; rfl⟩
  · have hlow : Filter.Tendsto (fun n : ℕ ↦ 1 - Real.exp (-c' * (n : ℝ)))
        Filter.atTop (nhds 1) := by
      have hneg : Filter.Tendsto (fun n : ℕ ↦ -c' * (n : ℝ)) Filter.atTop Filter.atBot := by
        simpa only [Function.comp_def, neg_mul] using Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.const_mul_atTop hc' tendsto_natCast_atTop_atTop)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (Real.tendsto_exp_atBot.comp hneg)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
      dsimp only [p]; split_ifs with h
      · obtain ⟨_, _, _, _, hbound⟩ := (hmain n h.1 h.2).choose_spec; exact hbound
      · linarith [Real.exp_pos (-c' * (n : ℝ))]
    · filter_upwards with n
      dsimp only [p]; split_ifs with h
      · rw [uniformKColoringMeasure_real_setOf]
        exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_filter_le _ _) (Nat.cast_nonneg _)
      · exact le_rfl

end DisjointUnionAndFreezing

end Papers.arxiv_2303_15367
