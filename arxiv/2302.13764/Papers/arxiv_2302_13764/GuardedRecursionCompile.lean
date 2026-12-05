module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Florian Chudigiewitsch,
   Sabrina Alexandra Gaube, "Logical Characterization of Algebraic Circuit Classes over Integral
   Domains", arXiv:2302.13764, https://arxiv.org/abs/2302.13764. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13764.GuardedRecursionDefs

import Cslib.Computability.Circuit.Composition
import Cslib.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log

/-!
# Theorem 4.18 (Steps 3 & 4): Compiling `GFR^i` into `AC^i_R` and `GFR^i_bound` into `NC^i_R`

This module proves the logic-to-circuit inclusions for Theorem 4.18 (`arxiv_ringcircs.tex:1606`):

* `gfr_subset_ac`: `FO_R[F] + SUM_R + PROD_R + GFR^i ⊆ AC^i_R` for every `i : ℕ`.
* `gfr_bound_subset_nc`: `FO_R[F] + SUM_R + PROD_R + GFR^i_bound ⊆ NC^i_R` for every `i ≥ 1`.

Each recursion binding is compiled by precomputing all `f`-free `.base` subterms once (depth
`O(1)` for `AC`, `O(log n)` with fan-in `≤ 2` for `NC`) and iterating a constant-depth
`Circuit.iterate` table-update layer `(⌊log₂ (n^c)⌋ + 2)^i = O((log₂ n)^i)` times.
-/

namespace Papers.arxiv_2302_13764

open Cslib Cslib.Circuits PaperLib.OrderedRingCircuit

public section

universe u

/-! ## Precomputing `.base` Subterms via `BaseKey` -/

/-- Syntactic index type of all `.base` subterm occurrences inside a `GFRBodyTerm`. -/
private def BaseKey (n i c kExtra : ℕ) {R : Type u} {L_static : ℕ → Type} {ars : List ℕ}
    {flags : TermFlags} {bounded : Bool} {kFix : ℕ} :
    ∀ {m : ℕ}, GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m → Type
  | _, .base _ => Unit
  | _, .recCall _ => Empty
  | _, .add t₁ t₂ => BaseKey n i c kExtra t₁ ⊕ BaseKey n i c kExtra t₂
  | _, .mul t₁ t₂ => BaseKey n i c kExtra t₁ ⊕ BaseKey n i c kExtra t₂
  | _, .sign t => BaseKey n i c kExtra t
  | _, .cmpLt _ t₁ t₂ => BaseKey n i c kExtra t₁ ⊕ BaseKey n i c kExtra t₂
  | _, .guardedAgg _ _ body => RecCoord n i c kExtra × BaseKey n i c kExtra body

@[instance_reducible]
private def instFintypeBaseKey (n i c kExtra : ℕ) {R : Type u} {L_static : ℕ → Type}
    {ars : List ℕ} {flags : TermFlags} {bounded : Bool} {kFix : ℕ} :
    ∀ {m : ℕ} (t : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m),
      Fintype (BaseKey n i c kExtra t)
  | _, .base _ => inferInstanceAs (Fintype Unit)
  | _, .recCall _ => inferInstanceAs (Fintype Empty)
  | _, .add t₁ t₂ =>
    let _ := instFintypeBaseKey n i c kExtra t₁
    let _ := instFintypeBaseKey n i c kExtra t₂
    inferInstanceAs (Fintype (_ ⊕ _))
  | _, .mul t₁ t₂ =>
    let _ := instFintypeBaseKey n i c kExtra t₁
    let _ := instFintypeBaseKey n i c kExtra t₂
    inferInstanceAs (Fintype (_ ⊕ _))
  | _, .sign t => instFintypeBaseKey n i c kExtra t
  | _, .cmpLt _ t₁ t₂ =>
    let _ := instFintypeBaseKey n i c kExtra t₁
    let _ := instFintypeBaseKey n i c kExtra t₂
    inferInstanceAs (Fintype (_ ⊕ _))
  | _, .guardedAgg _ _ body =>
    let _ := instFintypeBaseKey n i c kExtra body
    inferInstanceAs (Fintype (RecCoord n i c kExtra × _))

private theorem card_recCoord (n i c kExtra : ℕ) :
    Fintype.card (RecCoord n i c kExtra) = n ^ (i * c + kExtra) := by
  rw [Fintype.card_congr (recCoordEquivTuple n i c kExtra)]
  simp

private theorem baseKey_card_poly {R : Type u} {L_static : ℕ → Type} {ars : List ℕ}
    {flags : TermFlags} {i : ℕ} {bounded : Bool} {kFix c kExtra : ℕ} :
    ∀ {m : ℕ} (t : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m),
      ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧
        ∀ n : ℕ, @Fintype.card (BaseKey n i c kExtra t) (instFintypeBaseKey n i c kExtra t) ≤ s n
  | _, .base _ => ⟨fun _ => 1, by fun_prop, fun _ => le_rfl⟩
  | _, .recCall _ => ⟨fun _ => 0, by fun_prop, fun _ => le_rfl⟩
  | _, .add t₁ t₂ => by
    obtain ⟨s₁, hs₁, h₁⟩ := baseKey_card_poly t₁
    obtain ⟨s₂, hs₂, h₂⟩ := baseKey_card_poly t₂
    refine ⟨fun n => s₁ n + s₂ n, by fun_prop, fun n => ?_⟩
    let _ := instFintypeBaseKey n i c kExtra t₁
    let _ := instFintypeBaseKey n i c kExtra t₂
    change Fintype.card (BaseKey n i c kExtra t₁ ⊕ BaseKey n i c kExtra t₂) ≤ s₁ n + s₂ n
    rw [Fintype.card_sum]
    exact Nat.add_le_add (h₁ n) (h₂ n)
  | _, .mul t₁ t₂ => by
    obtain ⟨s₁, hs₁, h₁⟩ := baseKey_card_poly t₁
    obtain ⟨s₂, hs₂, h₂⟩ := baseKey_card_poly t₂
    refine ⟨fun n => s₁ n + s₂ n, by fun_prop, fun n => ?_⟩
    let _ := instFintypeBaseKey n i c kExtra t₁
    let _ := instFintypeBaseKey n i c kExtra t₂
    change Fintype.card (BaseKey n i c kExtra t₁ ⊕ BaseKey n i c kExtra t₂) ≤ s₁ n + s₂ n
    rw [Fintype.card_sum]
    exact Nat.add_le_add (h₁ n) (h₂ n)
  | _, .sign t => baseKey_card_poly t
  | _, .cmpLt _ t₁ t₂ => by
    obtain ⟨s₁, hs₁, h₁⟩ := baseKey_card_poly t₁
    obtain ⟨s₂, hs₂, h₂⟩ := baseKey_card_poly t₂
    refine ⟨fun n => s₁ n + s₂ n, by fun_prop, fun n => ?_⟩
    let _ := instFintypeBaseKey n i c kExtra t₁
    let _ := instFintypeBaseKey n i c kExtra t₂
    change Fintype.card (BaseKey n i c kExtra t₁ ⊕ BaseKey n i c kExtra t₂) ≤ s₁ n + s₂ n
    rw [Fintype.card_sum]
    exact Nat.add_le_add (h₁ n) (h₂ n)
  | _, .guardedAgg _ _ body => by
    obtain ⟨s, hs, hb⟩ := baseKey_card_poly body
    refine ⟨fun n => n ^ (i * c + kExtra) * s n, by fun_prop, fun n => ?_⟩
    let _ := instFintypeBaseKey n i c kExtra body
    change Fintype.card (RecCoord n i c kExtra × BaseKey n i c kExtra body) ≤ _
    rw [Fintype.card_prod, card_recCoord]
    exact Nat.mul_le_mul_left _ (hb n)

/-- Precompile a single `.base` leaf indexed by `BaseKey n i c kExtra t` on `n + extra` wires. -/
private noncomputable def compileBaseLeaf {R : Type u} [CommRing R]
    {L_static : ℕ → Type} {ars : List ℕ} {flags : TermFlags} {i : ℕ} {bounded : Bool}
    {kFix c kExtra n extra : ℕ}
    (spec : WireAuxSpec R n extra (SumAux L_static ars))
    (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra) :
    ∀ {m : ℕ}, (Fin m → RecCoord n i c kExtra) →
      (t : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m) →
      BaseKey n i c kExtra t → AlgebraicCircuit R (n + extra) 1
  | _, zs, .base numT => fun _ => compileNumTermWire bounded spec numT (bodyEnv x y zs)
  | _, _, .recCall _ => fun e => nomatch e
  | _, zs, .add t₁ t₂ => fun
    | .inl k => compileBaseLeaf spec x y zs t₁ k
    | .inr k => compileBaseLeaf spec x y zs t₂ k
  | _, zs, .mul t₁ t₂ => fun
    | .inl k => compileBaseLeaf spec x y zs t₁ k
    | .inr k => compileBaseLeaf spec x y zs t₂ k
  | _, zs, .sign t => fun k => compileBaseLeaf spec x y zs t k
  | _, zs, .cmpLt _ t₁ t₂ => fun
    | .inl k => compileBaseLeaf spec x y zs t₁ k
    | .inr k => compileBaseLeaf spec x y zs t₂ k
  | _, zs, .guardedAgg _ _ body => fun (z, k) =>
    compileBaseLeaf spec x y (Fin.snoc zs z) body k

private theorem compileBaseLeaf_bounds {R : Type u} [CommRing R]
    {L_static : ℕ → Type} {ars : List ℕ} {flags : TermFlags} {i : ℕ} {bounded : Bool}
    {kFix c kExtra : ℕ} :
    ∀ {m : ℕ} (t : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m),
      ∃ (D : ℕ) (s B : ℕ → ℕ), PolynomiallyBounded s ∧ PolynomiallyBounded B ∧
        ∀ (n extra : ℕ) (spec : WireAuxSpec R n extra (SumAux L_static ars))
          (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra)
          (zs : Fin m → RecCoord n i c kExtra) (k : BaseKey n i c kExtra t),
          (compileBaseLeaf spec x y zs t k).depth ≤
            (if bounded then D * (Nat.log 2 n + 1) else D) ∧
          (compileBaseLeaf spec x y zs t k).size ≤ s n ∧
          2 ≤ B n ∧ (compileBaseLeaf spec x y zs t k).FanInAtMost (B n) ∧
          (bounded = true → (compileBaseLeaf spec x y zs t k).FanInAtMost 2)
  | _, .base numT => by
    obtain ⟨D, s, hs, h⟩ := compileNumTermWire_bounds (R := R) bounded numT
    obtain ⟨B, hB, hf⟩ := compileNumTermWire_fanIn_poly (R := R) bounded numT
    refine ⟨D, s, B, hs, hB, fun n extra spec x y zs () => ?_⟩
    obtain ⟨hd, hsz, hf2⟩ := h n extra spec (bodyEnv x y zs)
    obtain ⟨hB2, hfb⟩ := hf n extra spec (bodyEnv x y zs)
    exact ⟨hd, hsz, hB2, hfb, hf2⟩
  | _, .recCall _ =>
    ⟨0, fun _ => 0, fun _ => 2, by fun_prop, by fun_prop, fun _ _ _ _ _ _ e => nomatch e⟩
  | _, .add t₁ t₂ => by
    obtain ⟨D₁, s₁, B₁, hs₁, hB₁, h₁⟩ := compileBaseLeaf_bounds t₁
    obtain ⟨D₂, s₂, B₂, hs₂, hB₂, h₂⟩ := compileBaseLeaf_bounds t₂
    refine ⟨max D₁ D₂, fun n => s₁ n + s₂ n, fun n => B₁ n + B₂ n + 2, by fun_prop, by fun_prop,
      fun n extra spec x y zs k => ?_⟩
    cases k with
    | inl k =>
      obtain ⟨hd, hsz, _, hfb, hf2⟩ := h₁ n extra spec x y zs k
      refine ⟨?_, Nat.le_trans hsz (Nat.le_add_right _ _), by dsimp only; omega,
        hfb.mono (by dsimp only; omega), hf2⟩
      cases bounded
      · simp only [Bool.false_eq_true, ↓reduceIte] at hd ⊢; exact hd.trans (le_max_left D₁ D₂)
      · simp only [↓reduceIte] at hd ⊢; exact hd.trans (Nat.mul_le_mul_right _ (le_max_left D₁ D₂))
    | inr k =>
      obtain ⟨hd, hsz, _, hfb, hf2⟩ := h₂ n extra spec x y zs k
      refine ⟨?_, Nat.le_trans hsz (Nat.le_add_left _ _), by dsimp only; omega,
        hfb.mono (by dsimp only; omega), hf2⟩
      cases bounded
      · simp only [Bool.false_eq_true, ↓reduceIte] at hd ⊢; exact hd.trans (le_max_right D₁ D₂)
      · simp only [↓reduceIte] at hd ⊢; exact hd.trans (Nat.mul_le_mul_right _ (le_max_right D₁ D₂))
  | _, .mul t₁ t₂ => by
    obtain ⟨D₁, s₁, B₁, hs₁, hB₁, h₁⟩ := compileBaseLeaf_bounds t₁
    obtain ⟨D₂, s₂, B₂, hs₂, hB₂, h₂⟩ := compileBaseLeaf_bounds t₂
    refine ⟨max D₁ D₂, fun n => s₁ n + s₂ n, fun n => B₁ n + B₂ n + 2, by fun_prop, by fun_prop,
      fun n extra spec x y zs k => ?_⟩
    cases k with
    | inl k =>
      obtain ⟨hd, hsz, _, hfb, hf2⟩ := h₁ n extra spec x y zs k
      refine ⟨?_, Nat.le_trans hsz (Nat.le_add_right _ _), by dsimp only; omega,
        hfb.mono (by dsimp only; omega), hf2⟩
      cases bounded
      · simp only [Bool.false_eq_true, ↓reduceIte] at hd ⊢; exact hd.trans (le_max_left D₁ D₂)
      · simp only [↓reduceIte] at hd ⊢; exact hd.trans (Nat.mul_le_mul_right _ (le_max_left D₁ D₂))
    | inr k =>
      obtain ⟨hd, hsz, _, hfb, hf2⟩ := h₂ n extra spec x y zs k
      refine ⟨?_, Nat.le_trans hsz (Nat.le_add_left _ _), by dsimp only; omega,
        hfb.mono (by dsimp only; omega), hf2⟩
      cases bounded
      · simp only [Bool.false_eq_true, ↓reduceIte] at hd ⊢; exact hd.trans (le_max_right D₁ D₂)
      · simp only [↓reduceIte] at hd ⊢; exact hd.trans (Nat.mul_le_mul_right _ (le_max_right D₁ D₂))
  | _, .sign t => compileBaseLeaf_bounds t
  | _, .cmpLt _ t₁ t₂ => by
    obtain ⟨D₁, s₁, B₁, hs₁, hB₁, h₁⟩ := compileBaseLeaf_bounds t₁
    obtain ⟨D₂, s₂, B₂, hs₂, hB₂, h₂⟩ := compileBaseLeaf_bounds t₂
    refine ⟨max D₁ D₂, fun n => s₁ n + s₂ n, fun n => B₁ n + B₂ n + 2, by fun_prop, by fun_prop,
      fun n extra spec x y zs k => ?_⟩
    cases k with
    | inl k =>
      obtain ⟨hd, hsz, _, hfb, hf2⟩ := h₁ n extra spec x y zs k
      refine ⟨?_, Nat.le_trans hsz (Nat.le_add_right _ _), by dsimp only; omega,
        hfb.mono (by dsimp only; omega), hf2⟩
      cases bounded
      · simp only [Bool.false_eq_true, ↓reduceIte] at hd ⊢; exact hd.trans (le_max_left D₁ D₂)
      · simp only [↓reduceIte] at hd ⊢; exact hd.trans (Nat.mul_le_mul_right _ (le_max_left D₁ D₂))
    | inr k =>
      obtain ⟨hd, hsz, _, hfb, hf2⟩ := h₂ n extra spec x y zs k
      refine ⟨?_, Nat.le_trans hsz (Nat.le_add_left _ _), by dsimp only; omega,
        hfb.mono (by dsimp only; omega), hf2⟩
      cases bounded
      · simp only [Bool.false_eq_true, ↓reduceIte] at hd ⊢; exact hd.trans (le_max_right D₁ D₂)
      · simp only [↓reduceIte] at hd ⊢; exact hd.trans (Nat.mul_le_mul_right _ (le_max_right D₁ D₂))
  | _, .guardedAgg _ _ body => by
    obtain ⟨D, s, B, hs, hB, h⟩ := compileBaseLeaf_bounds body
    exact ⟨D, s, B, hs, hB, fun n extra spec x y zs ⟨z, k⟩ =>
      h n extra spec x y (Fin.snoc zs z) k⟩

/-! ## Constant-Depth Aggregator Combinators (`aggCircUnbounded` & `aggListTwo`) -/

private noncomputable def aggCircUnbounded {R : Type u} [CommRing R] {W : ℕ} {α : Type}
    (agg : AggKind) (S : Finset α) (cs : α → AlgebraicCircuit R W 1) :
    AlgebraicCircuit R W 1 :=
  match agg with
  | .sum => bigSumCirc (fun a : S => cs a.1)
  | .prod => bigProdCirc (fun a : S => cs a.1)
  | .max =>
    match h : Fintype.card S with
    | 0 => constCirc W 0
    | m + 1 =>
      let e : Fin (m + 1) ≃ S := (Fintype.equivFinOfCardEq h).symm
      bigMaxCirc (fun j : Fin (m + 1) => cs (e j).1)

private theorem eval_aggCircUnbounded {R : Type u} [CommRing R] [LinearOrder R] {W : ℕ} {α : Type}
    (agg : AggKind) (S : Finset α) (cs : α → AlgebraicCircuit R W 1) (v : Fin W → R) :
    (aggCircUnbounded agg S cs).eval (algInterpretation R) v 0 =
      evalAgg agg S (fun a => (cs a).eval (algInterpretation R) v 0) := by
  cases agg
  · simp only [aggCircUnbounded, eval_bigSumCirc, evalAgg_sum]
    exact Finset.sum_coe_sort S fun a => (cs a).eval (algInterpretation R) v 0
  · simp only [aggCircUnbounded, eval_bigProdCirc, evalAgg_prod]
    exact Finset.prod_coe_sort S fun a => (cs a).eval (algInterpretation R) v 0
  · simp only [aggCircUnbounded, evalAgg_max]
    split
    next h =>
      rw [Fintype.card_coe] at h
      have hemp : S = ∅ := Finset.card_eq_zero.mp h
      subst hemp
      simp [eval_constCirc]
    next m h =>
      rw [eval_bigMaxCirc]
      have hne : S.Nonempty := by
        rw [Fintype.card_coe] at h
        exact Finset.card_pos.mp (by omega)
      simp only [hne, ↓reduceDIte]
      let e : Fin (m + 1) ≃ S := (Fintype.equivFinOfCardEq h).symm
      have himg : (Finset.univ.image fun j : Fin (m + 1) =>
          (cs (e j).1).eval (algInterpretation R) v 0) =
          S.image (fun a => (cs a).eval (algInterpretation R) v 0) := by
        ext r
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, rfl⟩; exact ⟨(e j).1, (e j).2, rfl⟩
        · rintro ⟨a, ha, rfl⟩; exact ⟨e.symm ⟨a, ha⟩, by simp⟩
      congr 1

private theorem depth_aggCircUnbounded_le {R : Type u} [CommRing R] {W D : ℕ} {α : Type}
    (agg : AggKind) (S : Finset α) (cs : α → AlgebraicCircuit R W 1)
    (hD : ∀ a ∈ S, (cs a).depth ≤ D) :
    (aggCircUnbounded agg S cs).depth ≤ D + 7 := by
  cases agg
  · exact (depth_bigSumCirc_le (fun a : S => cs a.1) fun a => hD a.1 a.2).trans (by omega)
  · exact (depth_bigProdCirc_le (fun a : S => cs a.1) fun a => hD a.1 a.2).trans (by omega)
  · simp only [aggCircUnbounded]
    split
    next => rw [depth_constCirc]; omega
    next m h => exact depth_bigMaxCirc_le _ fun j => hD _ ((Fintype.equivFinOfCardEq h).symm j).2

private theorem size_aggCircUnbounded_le {R : Type u} [CommRing R] {W sz : ℕ} {α : Type}
    (agg : AggKind) (S : Finset α) (cs : α → AlgebraicCircuit R W 1)
    (hS : ∀ a ∈ S, (cs a).size ≤ sz) :
    (aggCircUnbounded agg S cs).size ≤ S.card * (S.card * (2 * sz + 5) + sz + 2) + 1 := by
  cases agg
  · dsimp only [aggCircUnbounded]
    have h := size_bigSumCirc_le (fun a : S => cs a.1) (fun a => hS a.1 a.2)
    rw [Fintype.card_coe] at h
    have : S.card * sz ≤ S.card * (S.card * (2 * sz + 5) + sz + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · dsimp only [aggCircUnbounded]
    have h := size_bigProdCirc_le (fun a : S => cs a.1) (fun a => hS a.1 a.2)
    rw [Fintype.card_coe] at h
    have : S.card * sz ≤ S.card * (S.card * (2 * sz + 5) + sz + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · simp only [aggCircUnbounded]
    split
    next => simp [size_constCirc]
    next m h =>
      have hm := size_bigMaxCirc_le
        (fun j : Fin (m + 1) => cs ((Fintype.equivFinOfCardEq h).symm j).1)
        (fun j => hS _ ((Fintype.equivFinOfCardEq h).symm j).2)
      rw [Fintype.card_coe] at h
      rw [h]
      exact hm

private theorem fanIn_aggCircUnbounded {R : Type u} [CommRing R] {W r : ℕ} {α : Type}
    (agg : AggKind) (S : Finset α) (cs : α → AlgebraicCircuit R W 1)
    (hF : ∀ a ∈ S, (cs a).FanInAtMost r) (hcard : S.card ≤ r) (hr : 2 ≤ r) :
    (aggCircUnbounded agg S cs).FanInAtMost r := by
  cases agg
  · exact fanIn_bigSumCirc (fun a : S => cs a.1) (fun a => hF a.1 a.2) (by simpa using hcard)
  · exact fanIn_bigProdCirc (fun a : S => cs a.1) (fun a => hF a.1 a.2) (by simpa using hcard)
  · simp only [aggCircUnbounded]
    split
    next => exact fanIn_constCirc _ _ r
    next m h =>
      have hm : m.succ = S.card := by simpa [Fintype.card_coe] using h.symm
      exact fanIn_bigMaxCirc _ (fun j => hF _ ((Fintype.equivFinOfCardEq h).symm j).2)
        (by omega) hr

private def aggListTwo {R : Type u} [CommRing R] {W : ℕ} (agg : AggKind) :
    List (AlgebraicCircuit R W 1) → AlgebraicCircuit R W 1
  | [] => match agg with | .sum => constCirc W 0 | .prod => constCirc W 1 | .max => constCirc W 0
  | [c] => c
  | c₁ :: c₂ :: _ => match agg with
    | .sum => addCirc c₁ c₂
    | .prod => mulCirc c₁ c₂
    | .max => maxCirc c₁ c₂

private theorem eval_aggListTwo_finset {R : Type u} [CommRing R] [LinearOrder R] {W : ℕ} {α : Type}
    (agg : AggKind) (S : Finset α) (hcard : S.card ≤ 2)
    (cs : α → AlgebraicCircuit R W 1) (v : Fin W → R) :
    (aggListTwo agg (S.toList.map cs)).eval (algInterpretation R) v 0 =
      evalAgg agg S (fun a => (cs a).eval (algInterpretation R) v 0) := by
  classical
  have hlen : S.toList.length ≤ 2 := by simpa using hcard
  have hnd : S.toList.Nodup := S.nodup_toList
  match hL : S.toList with
  | [] =>
    have hemp : S = ∅ := Finset.toList_eq_nil.mp hL
    subst hemp
    cases agg <;> simp [aggListTwo, evalAgg_max, eval_constCirc]
  | [a] =>
    have hS : S = {a} := by
      ext x; rw [← Finset.mem_toList, hL, List.mem_singleton, Finset.mem_singleton]
    subst hS
    cases agg <;> simp [aggListTwo, evalAgg_max, Finset.singleton_nonempty]
  | [a, b] =>
    rw [hL] at hnd
    have hne : a ≠ b := by simpa using hnd
    have hS : S = {a, b} := by
      ext x; rw [← Finset.mem_toList, hL]; simp
    subst hS
    cases agg
    · simp [aggListTwo, eval_addCirc, Finset.sum_pair hne]
    · simp [aggListTwo, eval_mulCirc, Finset.prod_pair hne]
    · simp only [List.map_cons, List.map_nil, aggListTwo, eval_maxCirc, evalAgg_max]
      have hneSet : ({a, b} : Finset α).Nonempty := ⟨a, by simp⟩
      simp only [hneSet, ↓reduceDIte]
      apply le_antisymm
      · refine max_le (Finset.le_max' _ _ ?_) (Finset.le_max' _ _ ?_)
        · exact Finset.mem_image.mpr ⟨a, by simp, rfl⟩
        · exact Finset.mem_image.mpr ⟨b, by simp, rfl⟩
      · refine Finset.max'_le _ _ _ fun r hr => ?_
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
  | a :: b :: c :: rest =>
    rw [hL] at hlen; simp at hlen

private theorem depth_aggListTwo_le {R : Type u} [CommRing R] {W D : ℕ}
    (agg : AggKind) (l : List (AlgebraicCircuit R W 1)) (hD : ∀ c ∈ l, c.depth ≤ D) :
    (aggListTwo agg l).depth ≤ D + 5 := by
  match l with
  | [] => cases agg <;> simp [aggListTwo, depth_constCirc]
  | [c] => simp only [aggListTwo]; have := hD c (by simp); omega
  | c₁ :: c₂ :: _ =>
    have h₁ := hD c₁ (by simp)
    have h₂ := hD c₂ (by simp)
    cases agg
    · exact (depth_addCirc_le c₁ c₂ h₁ h₂).trans (by omega)
    · exact (depth_mulCirc_le c₁ c₂ h₁ h₂).trans (by omega)
    · exact depth_maxCirc_le c₁ c₂ h₁ h₂

private theorem size_aggListTwo_le {R : Type u} [CommRing R] {W sz : ℕ}
    (agg : AggKind) (l : List (AlgebraicCircuit R W 1)) (hS : ∀ c ∈ l, c.size ≤ sz) :
    (aggListTwo agg l).size ≤ 5 * sz + 6 := by
  match l with
  | [] => cases agg <;> simp [aggListTwo, size_constCirc]
  | [c] => simp only [aggListTwo]; have := hS c (by simp); omega
  | c₁ :: c₂ :: _ =>
    have h₁ := hS c₁ (by simp)
    have h₂ := hS c₂ (by simp)
    cases agg
    · simp only [aggListTwo, size_addCirc]; omega
    · simp only [aggListTwo, size_mulCirc]; omega
    · simp only [aggListTwo, size_maxCirc]; omega

private theorem fanIn_aggListTwo {R : Type u} [CommRing R] {W r : ℕ}
    (agg : AggKind) (l : List (AlgebraicCircuit R W 1))
    (hF : ∀ c ∈ l, c.FanInAtMost r) (hr : 2 ≤ r) :
    (aggListTwo agg l).FanInAtMost r := by
  match l with
  | [] => cases agg <;> exact fanIn_constCirc _ _ r
  | [c] => exact hF c (by simp)
  | c₁ :: c₂ :: _ =>
    have h₁ := hF c₁ (by simp)
    have h₂ := hF c₂ (by simp)
    cases agg
    · exact fanIn_addCirc c₁ c₂ h₁ h₂ hr
    · exact fanIn_mulCirc c₁ c₂ h₁ h₂ hr
    · exact fanIn_maxCirc c₁ c₂ h₁ h₂ hr

/-! ## Constant-Depth Step Compilation and `Circuit.iterate` Table Compilation -/

private noncomputable def compileBodyStep {R : Type u} [CommRing R] [LinearOrder R]
    {L_static : ℕ → Type} {ars : List ℕ} {flags : TermFlags} {i : ℕ} {bounded : Bool}
    {kFix c kExtra n M_base N_table : ℕ}
    (auxS : AuxInterp R (Fin n) L_static)
    (argWire : (Fin kFix → Fin n) → RecCoord n i c kExtra → Fin N_table)
    (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra) :
    ∀ {m : ℕ}, (Fin m → RecCoord n i c kExtra) →
      (t : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m) →
      (BaseKey n i c kExtra t → Fin M_base) → AlgebraicCircuit R (M_base + N_table) 1
  | _, _, .base _, lk => inputCirc R (M_base + N_table) (Fin.castAdd N_table (lk ()))
  | _, zs, .recCall idx, _ =>
    inputCirc R (M_base + N_table) (Fin.natAdd M_base (argWire x (zs idx)))
  | _, zs, .add t₁ t₂, lk =>
    addCirc (compileBodyStep auxS argWire x y zs t₁ (lk ∘ .inl))
      (compileBodyStep auxS argWire x y zs t₂ (lk ∘ .inr))
  | _, zs, .mul t₁ t₂, lk =>
    mulCirc (compileBodyStep auxS argWire x y zs t₁ (lk ∘ .inl))
      (compileBodyStep auxS argWire x y zs t₂ (lk ∘ .inr))
  | _, zs, .sign t, lk => signCirc (compileBodyStep auxS argWire x y zs t lk)
  | _, zs, .cmpLt _ t₁ t₂, lk =>
    ltCirc (compileBodyStep auxS argWire x y zs t₁ (lk ∘ .inl))
      (compileBodyStep auxS argWire x y zs t₂ (lk ∘ .inr))
  | _, zs, .guardedAgg agg ξ body, lk =>
    let S := activeGuardSet bounded auxS x y zs ξ
    let cs : RecCoord n i c kExtra → AlgebraicCircuit R (M_base + N_table) 1 :=
      fun z => compileBodyStep auxS argWire x y (Fin.snoc zs z) body (fun k => lk (z, k))
    if bounded then aggListTwo agg (S.toList.map cs) else aggCircUnbounded agg S cs

private theorem eval_compileBodyStep {R : Type u} [CommRing R] [LinearOrder R]
    {L_static : ℕ → Type} {ars : List ℕ} {flags : TermFlags} (hmax : flags.hasMax = false)
    {i : ℕ} {bounded : Bool} {kFix c kExtra n extra M_base N_table : ℕ}
    (spec : WireAuxSpec R n extra (SumAux L_static ars))
    (input : Fin n → R) (ext : Fin extra → R)
    (auxS : AuxInterp R (Fin n) L_static) (auxD : AuxInterp R (Fin n) (DynAux ars))
    (hspec : ∀ {k} (g : SumAux L_static ars k) (args : Fin k → Fin n),
      spec.toAuxInterp ext input g args = sumAuxInterp auxS auxD g args)
    (argWire : (Fin kFix → Fin n) → RecCoord n i c kExtra → Fin N_table)
    (baseVals : Fin M_base → R) (tabVals : Fin N_table → R)
    (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra) :
    ∀ {m : ℕ} (zs : Fin m → RecCoord n i c kExtra)
      (t : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m)
      (lk : BaseKey n i c kExtra t → Fin M_base),
      (∀ k, baseVals (lk k) =
        (compileBaseLeaf spec x y zs t k).eval (algInterpretation R) (Fin.append input ext) 0) →
      (compileBodyStep auxS argWire x y zs t lk).eval (algInterpretation R)
          (Fin.append baseVals tabVals) 0 =
        t.eval input auxS auxD x y (fun z => tabVals (argWire x z)) zs
  | _, zs, .base numT, lk, hlk => by
    have hev := eval_compileNumTermWire hmax bounded spec input ext numT (bodyEnv x y zs)
    have hauxEq : (fun {k} (g : SumAux L_static ars k) (args : Fin k → Fin n) =>
        spec.toAuxInterp ext input g args) =
        fun {k} g args => sumAuxInterp auxS auxD g args := by
      funext k g args; exact hspec g args
    simp only [compileBodyStep, eval_inputCirc, Fin.append_left, hlk (), compileBaseLeaf,
      GFRBodyTerm.eval_base]
    rw [hev, hauxEq]
  | _, _, .recCall _, _, _ => by
    simp [compileBodyStep, eval_inputCirc]
  | _, zs, .add t₁ t₂, lk, hlk => by
    simp only [compileBodyStep, eval_addCirc, GFRBodyTerm.eval_add,
      eval_compileBodyStep hmax spec input ext auxS auxD hspec argWire baseVals tabVals x y zs t₁
        (lk ∘ .inl) (fun k => hlk (.inl k)),
      eval_compileBodyStep hmax spec input ext auxS auxD hspec argWire baseVals tabVals x y zs t₂
        (lk ∘ .inr) (fun k => hlk (.inr k))]
  | _, zs, .mul t₁ t₂, lk, hlk => by
    simp only [compileBodyStep, eval_mulCirc, GFRBodyTerm.eval_mul,
      eval_compileBodyStep hmax spec input ext auxS auxD hspec argWire baseVals tabVals x y zs t₁
        (lk ∘ .inl) (fun k => hlk (.inl k)),
      eval_compileBodyStep hmax spec input ext auxS auxD hspec argWire baseVals tabVals x y zs t₂
        (lk ∘ .inr) (fun k => hlk (.inr k))]
  | _, zs, .sign t, lk, hlk => by
    simp only [compileBodyStep, eval_signCirc, GFRBodyTerm.eval_sign,
      eval_compileBodyStep hmax spec input ext auxS auxD hspec argWire baseVals tabVals x y zs t
        lk hlk]
  | _, zs, .cmpLt _ t₁ t₂, lk, hlk => by
    simp only [compileBodyStep, eval_ltCirc, GFRBodyTerm.eval_cmpLt,
      eval_compileBodyStep hmax spec input ext auxS auxD hspec argWire baseVals tabVals x y zs t₁
        (lk ∘ .inl) (fun k => hlk (.inl k)),
      eval_compileBodyStep hmax spec input ext auxS auxD hspec argWire baseVals tabVals x y zs t₂
        (lk ∘ .inr) (fun k => hlk (.inr k))]
    split_ifs <;> rfl
  | _, zs, .guardedAgg agg ξ body, lk, hlk => by
    simp only [compileBodyStep, GFRBodyTerm.eval_guardedAgg]
    have hbody : ∀ z : RecCoord n i c kExtra,
        (compileBodyStep auxS argWire x y (Fin.snoc zs z) body (fun k => lk (z, k))).eval
          (algInterpretation R) (Fin.append baseVals tabVals) 0 =
        body.eval input auxS auxD x y (fun z' => tabVals (argWire x z')) (Fin.snoc zs z) :=
      fun z => eval_compileBodyStep hmax spec input ext auxS auxD hspec argWire baseVals tabVals
        x y (Fin.snoc zs z) body (fun k => lk (z, k)) (fun k => hlk (z, k))
    cases bounded
    · simp only [Bool.false_eq_true, ↓reduceIte, eval_aggCircUnbounded]
      congr 1; funext z; exact hbody z
    · simp only [↓reduceIte]
      rw [eval_aggListTwo_finset agg (activeGuardSet true auxS x y zs ξ)
        (card_activeGuardSet_bounded auxS x y zs ξ)]
      congr 1; funext z; exact hbody z

private theorem compileBodyStep_bounds {R : Type u} [CommRing R] [LinearOrder R]
    {L_static : ℕ → Type} {ars : List ℕ} {flags : TermFlags} {i : ℕ} {bounded : Bool}
    {kFix c kExtra : ℕ} :
    ∀ {m : ℕ} (t : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra m),
      ∃ (D : ℕ) (s B : ℕ → ℕ), PolynomiallyBounded s ∧ PolynomiallyBounded B ∧
        ∀ (n M_base N_table : ℕ) (auxS : AuxInterp R (Fin n) L_static)
          (argWire : (Fin kFix → Fin n) → RecCoord n i c kExtra → Fin N_table)
          (x : Fin kFix → Fin n) (y : RecCoord n i c kExtra)
          (zs : Fin m → RecCoord n i c kExtra) (lk : BaseKey n i c kExtra t → Fin M_base),
          (compileBodyStep auxS argWire x y zs t lk).depth ≤ D ∧
          (compileBodyStep auxS argWire x y zs t lk).size ≤ s n ∧
          2 ≤ B n ∧ (compileBodyStep auxS argWire x y zs t lk).FanInAtMost (B n) ∧
          (bounded = true → (compileBodyStep auxS argWire x y zs t lk).FanInAtMost 2)
  | _, .base _ =>
    ⟨0, fun _ => 0, fun _ => 2, by fun_prop, by fun_prop, fun _ _ _ _ _ _ _ _ _ =>
      ⟨by simp [compileBodyStep, depth_inputCirc],
       by simp [compileBodyStep, size_inputCirc],
       le_rfl, fanIn_inputCirc _ _ _ 2, fun _ => fanIn_inputCirc _ _ _ 2⟩⟩
  | _, .recCall _ =>
    ⟨0, fun _ => 0, fun _ => 2, by fun_prop, by fun_prop, fun _ _ _ _ _ _ _ _ _ =>
      ⟨by simp [compileBodyStep, depth_inputCirc],
       by simp [compileBodyStep, size_inputCirc],
       le_rfl, fanIn_inputCirc _ _ _ 2, fun _ => fanIn_inputCirc _ _ _ 2⟩⟩
  | _, .add t₁ t₂ => by
    obtain ⟨D₁, s₁, B₁, hs₁, hB₁, h₁⟩ := compileBodyStep_bounds t₁
    obtain ⟨D₂, s₂, B₂, hs₂, hB₂, h₂⟩ := compileBodyStep_bounds t₂
    refine ⟨max D₁ D₂ + 1, fun n => s₁ n + s₂ n + 1, fun n => B₁ n + B₂ n + 2,
      by fun_prop, by fun_prop, fun n M N auxS aw x y zs lk => ?_⟩
    obtain ⟨hd₁, hsz₁, _, hfb₁, hf₁⟩ := h₁ n M N auxS aw x y zs (lk ∘ .inl)
    obtain ⟨hd₂, hsz₂, _, hfb₂, hf₂⟩ := h₂ n M N auxS aw x y zs (lk ∘ .inr)
    exact ⟨depth_addCirc_le _ _ (hd₁.trans (le_max_left _ _)) (hd₂.trans (le_max_right _ _)),
      by rw [compileBodyStep, size_addCirc]; dsimp only; omega,
      by dsimp only; omega,
      fanIn_addCirc _ _ (hfb₁.mono (by dsimp only; omega)) (hfb₂.mono (by dsimp only; omega))
        (by dsimp only; omega),
      fun hb => fanIn_addCirc _ _ (hf₁ hb) (hf₂ hb) le_rfl⟩
  | _, .mul t₁ t₂ => by
    obtain ⟨D₁, s₁, B₁, hs₁, hB₁, h₁⟩ := compileBodyStep_bounds t₁
    obtain ⟨D₂, s₂, B₂, hs₂, hB₂, h₂⟩ := compileBodyStep_bounds t₂
    refine ⟨max D₁ D₂ + 1, fun n => s₁ n + s₂ n + 1, fun n => B₁ n + B₂ n + 2,
      by fun_prop, by fun_prop, fun n M N auxS aw x y zs lk => ?_⟩
    obtain ⟨hd₁, hsz₁, _, hfb₁, hf₁⟩ := h₁ n M N auxS aw x y zs (lk ∘ .inl)
    obtain ⟨hd₂, hsz₂, _, hfb₂, hf₂⟩ := h₂ n M N auxS aw x y zs (lk ∘ .inr)
    exact ⟨depth_mulCirc_le _ _ (hd₁.trans (le_max_left _ _)) (hd₂.trans (le_max_right _ _)),
      by rw [compileBodyStep, size_mulCirc]; dsimp only; omega,
      by dsimp only; omega,
      fanIn_mulCirc _ _ (hfb₁.mono (by dsimp only; omega)) (hfb₂.mono (by dsimp only; omega))
        (by dsimp only; omega),
      fun hb => fanIn_mulCirc _ _ (hf₁ hb) (hf₂ hb) le_rfl⟩
  | _, .sign t => by
    obtain ⟨D, s, B, hs, hB, h⟩ := compileBodyStep_bounds t
    refine ⟨D + 2, fun n => s n + 2, B, by fun_prop, hB, fun n M N auxS aw x y zs lk => ?_⟩
    obtain ⟨hd, hsz, hB2, hfb, hf⟩ := h n M N auxS aw x y zs lk
    exact ⟨(depth_signCirc_le _ hd).trans (by omega),
      by rw [compileBodyStep, size_signCirc]; dsimp only; omega,
      hB2, fanIn_signCirc _ hfb hB2, fun hb => fanIn_signCirc _ (hf hb) le_rfl⟩
  | _, .cmpLt _ t₁ t₂ => by
    obtain ⟨D₁, s₁, B₁, hs₁, hB₁, h₁⟩ := compileBodyStep_bounds t₁
    obtain ⟨D₂, s₂, B₂, hs₂, hB₂, h₂⟩ := compileBodyStep_bounds t₂
    refine ⟨max D₁ D₂ + 1, fun n => s₁ n + s₂ n + 1, fun n => B₁ n + B₂ n + 2,
      by fun_prop, by fun_prop, fun n M N auxS aw x y zs lk => ?_⟩
    obtain ⟨hd₁, hsz₁, _, hfb₁, hf₁⟩ := h₁ n M N auxS aw x y zs (lk ∘ .inl)
    obtain ⟨hd₂, hsz₂, _, hfb₂, hf₂⟩ := h₂ n M N auxS aw x y zs (lk ∘ .inr)
    exact ⟨depth_ltCirc_le _ _ (hd₁.trans (le_max_left _ _)) (hd₂.trans (le_max_right _ _)),
      by rw [compileBodyStep, size_ltCirc]; dsimp only; omega,
      by dsimp only; omega,
      fanIn_ltCirc _ _ (hfb₁.mono (by dsimp only; omega)) (hfb₂.mono (by dsimp only; omega))
        (by dsimp only; omega),
      fun hb => fanIn_ltCirc _ _ (hf₁ hb) (hf₂ hb) le_rfl⟩
  | _, .guardedAgg agg ξ body => by
    obtain ⟨D, s, B, hs, hB, h⟩ := compileBodyStep_bounds body
    let p : ℕ → ℕ := fun n =>
      n ^ (i * c + kExtra) * (n ^ (i * c + kExtra) * (2 * s n + 5) + s n + 2) + 5 * s n + 7
    let B' : ℕ → ℕ := fun n => B n + n ^ (i * c + kExtra) + 2
    refine ⟨D + 7, p, B', by dsimp only [p]; fun_prop, by dsimp only [B']; fun_prop,
      fun n M N auxS aw x y zs lk => ?_⟩
    cases bounded
    · simp only [compileBodyStep, Bool.false_eq_true, ↓reduceIte]
      have hcardLe : (activeGuardSet false auxS x y zs ξ).card ≤ n ^ (i * c + kExtra) := by
        calc (activeGuardSet false auxS x y zs ξ).card
            ≤ Fintype.card (RecCoord n i c kExtra) := Finset.card_le_univ _
          _ = n ^ (i * c + kExtra) := card_recCoord n i c kExtra
      refine ⟨depth_aggCircUnbounded_le agg _ _ fun z _ => (h n M N auxS aw x y _ _).1, ?_,
        by dsimp only [B']; omega,
        fanIn_aggCircUnbounded agg _ _ (fun z _ => (h n M N auxS aw x y _ _).2.2.2.1.mono
          (by dsimp only [B']; omega)) (hcardLe.trans (by dsimp only [B']; omega))
          (by dsimp only [B']; omega),
        fun hfalse => nomatch hfalse⟩
      have hsz := size_aggCircUnbounded_le agg (activeGuardSet false auxS x y zs ξ)
        (fun z => compileBodyStep auxS aw x y (Fin.snoc zs z) body (fun k => lk (z, k)))
        (fun z _ => (h n M N auxS aw x y _ _).2.1)
      have h1 : (activeGuardSet false auxS x y zs ξ).card * (2 * s n + 5) ≤
          n ^ (i * c + kExtra) * (2 * s n + 5) := Nat.mul_le_mul_right _ hcardLe
      have h2 : (activeGuardSet false auxS x y zs ξ).card *
            ((activeGuardSet false auxS x y zs ξ).card * (2 * s n + 5) + s n + 2) ≤
          n ^ (i * c + kExtra) * (n ^ (i * c + kExtra) * (2 * s n + 5) + s n + 2) :=
        Nat.mul_le_mul hcardLe (by omega)
      dsimp only [p]
      omega
    · simp only [compileBodyStep, ↓reduceIte]
      let l : List (AlgebraicCircuit R (M + N) 1) :=
        (activeGuardSet true auxS x y zs ξ).toList.map fun z =>
          compileBodyStep auxS aw x y (Fin.snoc zs z) body (fun k => lk (z, k))
      refine ⟨(depth_aggListTwo_le agg l fun c' hc' => by
          obtain ⟨z, _, rfl⟩ := List.mem_map.mp hc'
          exact (h n M N auxS aw x y (Fin.snoc zs z) (fun k => lk (z, k))).1).trans (by omega),
        ?_, by dsimp only [B']; omega,
        fanIn_aggListTwo agg l (fun c' hc' => by
          obtain ⟨z, _, rfl⟩ := List.mem_map.mp hc'
          exact (h n M N auxS aw x y (Fin.snoc zs z) (fun k => lk (z, k))).2.2.2.1.mono
            (by dsimp only [B']; omega)) (by dsimp only [B']; omega),
        fun _ => fanIn_aggListTwo agg l (fun c' hc' => by
          obtain ⟨z, _, rfl⟩ := List.mem_map.mp hc'
          exact (h n M N auxS aw x y (Fin.snoc zs z) (fun k => lk (z, k))).2.2.2.2 rfl) le_rfl⟩
      have hsz := size_aggListTwo_le agg l (sz := s n) fun c' hc' => by
        obtain ⟨z, _, rfl⟩ := List.mem_map.mp hc'
        exact (h n M N auxS aw x y (Fin.snoc zs z) (fun k => lk (z, k))).2.1
      exact hsz.trans (by dsimp only [p]; omega)

private theorem compile_recBind_table {R : Type u} [CommRing R] [LinearOrder R]
    {L_static : ℕ → Type} {ars : List ℕ} {flags : TermFlags} (hmax : flags.hasMax = false)
    {i : ℕ} {bounded : Bool} (hi : bounded = true → 1 ≤ i) {kFix c kExtra : ℕ}
    (body : GFRBodyTerm R L_static ars flags i bounded kFix c kExtra 0) :
    ∃ (cDepth : ℕ) (s B : ℕ → ℕ), PolynomiallyBounded s ∧ PolynomiallyBounded B ∧
      ∀ (n extra : ℕ) (auxS : AuxInterp R (Fin n) L_static)
        (spec : WireAuxSpec R n extra (SumAux L_static ars)),
        let N_table := n ^ (kFix + (i * c + kExtra))
        let argEquiv : Fin N_table ≃ (Fin (kFix + (i * c + kExtra)) → Fin n) :=
          (Fintype.equivFinOfCardEq (by simp [N_table])).symm
        ∃ tabCirc : AlgebraicCircuit R (n + extra) N_table,
          tabCirc.depth ≤ cDepth * (Nat.log 2 n + 1) ^ i ∧
          tabCirc.size ≤ s n ∧
          2 ≤ B n ∧ tabCirc.FanInAtMost (B n) ∧
          (bounded = true → tabCirc.FanInAtMost 2) ∧
          ∀ (input : Fin n → R) (ext : Fin extra → R) (auxD : AuxInterp R (Fin n) (DynAux ars)),
            (∀ {k} (g : SumAux L_static ars k) (args : Fin k → Fin n),
              spec.toAuxInterp ext input g args = sumAuxInterp auxS auxD g args) →
            ∀ j : Fin N_table,
              tabCirc.eval (algInterpretation R) (Fin.append input ext) j =
                gfrRecFun body input auxS auxD (argEquiv j) := by
  obtain ⟨sKey, hsKey, hKey⟩ := baseKey_card_poly body
  obtain ⟨D_base, sBase, B_base, hsBase, hB_base, hBase⟩ := compileBaseLeaf_bounds body
  obtain ⟨D_step, sStep, B_step, hsStep, hB_step, hStep⟩ := compileBodyStep_bounds body
  let ar := kFix + (i * c + kExtra)
  let cDepth := (c + 2) ^ i * D_step + D_base + 1
  let s : ℕ → ℕ := fun n =>
    ((c + 2) * (n + 1)) ^ i * (n ^ ar * sStep n) + n ^ ar * sKey n * sBase n + n ^ ar
  let B : ℕ → ℕ := fun n => B_base n + B_step n + 2
  have hs : PolynomiallyBounded s := by dsimp only [s, ar]; fun_prop
  have hB : PolynomiallyBounded B := by dsimp only [B]; fun_prop
  refine ⟨cDepth, s, B, hs, hB, fun n extra auxS spec => ?_⟩
  let N_table := n ^ ar
  let argEquiv : Fin N_table ≃ (Fin ar → Fin n) :=
    (Fintype.equivFinOfCardEq (by simp [N_table])).symm
  let splitArg : (Fin ar → Fin n) → (Fin kFix → Fin n) × RecCoord n i c kExtra :=
    fun a => (fun j => a (Fin.castAdd (i * c + kExtra) j),
      tupleToRecCoord (fun j => a (Fin.natAdd kFix j)))
  let joinArg : (Fin kFix → Fin n) → RecCoord n i c kExtra → Fin ar → Fin n :=
    fun x y => Fin.append x (recCoordToTuple y)
  have hsplitJoin : ∀ x y, splitArg (joinArg x y) = (x, y) := by
    intro x y
    apply Prod.ext
    · funext j; simp [splitArg, joinArg]
    · simp only [splitArg, joinArg, Fin.append_right]
      exact tupleToRecCoord_recCoordToTuple y
  let argWire : (Fin kFix → Fin n) → RecCoord n i c kExtra → Fin N_table :=
    fun x y => argEquiv.symm (joinArg x y)
  let _ : Fintype (BaseKey n i c kExtra body) := instFintypeBaseKey n i c kExtra body
  let M_base := Fintype.card (Fin N_table × BaseKey n i c kExtra body)
  let baseEquiv : Fin M_base ≃ Fin N_table × BaseKey n i c kExtra body :=
    (Fintype.equivFin _).symm
  let baseCirc : AlgebraicCircuit R (n + extra) M_base :=
    Circuit.pi fun p : Fin M_base =>
      let ab := baseEquiv p
      let xy := splitArg (argEquiv ab.1)
      compileBaseLeaf spec xy.1 xy.2 Fin.elim0 body ab.2
  let stepTable : AlgebraicCircuit R (M_base + N_table) N_table :=
    Circuit.pi fun j : Fin N_table =>
      let xy := splitArg (argEquiv j)
      compileBodyStep auxS argWire xy.1 xy.2 Fin.elim0 body (fun k => baseEquiv.symm (j, k))
  let stepAll : AlgebraicCircuit R (M_base + N_table) (M_base + N_table) :=
    (Circuit.wiring (algSignature R) (Fin.castAdd N_table)).append stepTable
  let initCirc : AlgebraicCircuit R (n + extra) (M_base + N_table) :=
    baseCirc.append (Circuit.pi fun _ : Fin N_table => constCirc (n + extra) 0)
  let T : ℕ := (Nat.log 2 (n ^ c) + 2) ^ i
  let tabCirc : AlgebraicCircuit R (n + extra) N_table :=
    ((stepAll.iterate T).comp initCirc).comapOutputs (Fin.natAdd M_base)
  have hTle : T ≤ (c + 2) ^ i * (Nat.log 2 n + 1) ^ i := by
    have hlog : Nat.log 2 (n ^ c) ≤ c * (Nat.log 2 n + 1) := by
      cases c with
      | zero => simp
      | succ c' =>
        by_cases hn : n = 0
        · subst hn; simp
        · have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
          have hpow : n ^ (c' + 1) < (2 ^ (Nat.log 2 n + 1)) ^ (c' + 1) :=
            Nat.pow_lt_pow_left hlt (Nat.succ_ne_zero c')
          rw [← pow_mul, mul_comm] at hpow
          exact le_of_lt (Nat.log_lt_of_lt_pow (by positivity) hpow)
    have hbase : Nat.log 2 (n ^ c) + 2 ≤ (c + 2) * (Nat.log 2 n + 1) := by
      have : 2 ≤ 2 * (Nat.log 2 n + 1) := by omega
      calc Nat.log 2 (n ^ c) + 2 ≤ c * (Nat.log 2 n + 1) + 2 * (Nat.log 2 n + 1) := by omega
        _ = (c + 2) * (Nat.log 2 n + 1) := by ring
    calc T = (Nat.log 2 (n ^ c) + 2) ^ i := rfl
      _ ≤ ((c + 2) * (Nat.log 2 n + 1)) ^ i := Nat.pow_le_pow_left hbase i
      _ = (c + 2) ^ i * (Nat.log 2 n + 1) ^ i := mul_pow _ _ _
  have hTpoly : T ≤ ((c + 2) * (n + 1)) ^ i := by
    have hlog : Nat.log 2 n + 1 ≤ n + 1 := Nat.add_le_add_right (Nat.log_le_self 2 n) 1
    calc T ≤ (c + 2) ^ i * (Nat.log 2 n + 1) ^ i := hTle
      _ ≤ (c + 2) ^ i * (n + 1) ^ i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog i)
      _ = ((c + 2) * (n + 1)) ^ i := (mul_pow _ _ _).symm
  have hBaseDepth : baseCirc.depth ≤ D_base * (Nat.log 2 n + 1) ^ i := by
    refine Circuit.depth_pi_le _ fun p => ?_
    let xy := splitArg (argEquiv (baseEquiv p).1)
    have hd := (hBase n extra spec xy.1 xy.2 Fin.elim0 (baseEquiv p).2).1
    cases bounded
    · simp only [Bool.false_eq_true, ↓reduceIte] at hd
      exact hd.trans (Nat.le_mul_of_pos_right D_base (pow_pos (Nat.succ_pos _) i))
    · simp only [↓reduceIte] at hd
      have hpow : Nat.log 2 n + 1 ≤ (Nat.log 2 n + 1) ^ i :=
        le_self_pow₀ (Nat.succ_pos _) (by have := hi rfl; omega)
      exact hd.trans (Nat.mul_le_mul_left D_base hpow)
  have hStepDepth : stepAll.depth ≤ D_step := by
    refine (Circuit.depth_append_le _ _).trans (max_le ?_ ?_)
    · rw [Circuit.depth_wiring]; exact Nat.zero_le _
    · refine Circuit.depth_pi_le _ fun j => ?_
      let xy := splitArg (argEquiv j)
      exact (hStep n M_base N_table auxS argWire xy.1 xy.2 Fin.elim0 _).1
  have hInitDepth : initCirc.depth ≤ max (D_base * (Nat.log 2 n + 1) ^ i) 1 := by
    refine (Circuit.depth_append_le _ _).trans (max_le (hBaseDepth.trans (le_max_left _ _)) ?_)
    refine Circuit.depth_pi_le _ fun _ => ?_
    rw [depth_constCirc]
    exact le_max_right _ _
  have hTabDepth : tabCirc.depth ≤ cDepth * (Nat.log 2 n + 1) ^ i := by
    have h1 := depth_comapOutputs_le ((stepAll.iterate T).comp initCirc) (Fin.natAdd M_base)
    have h2 := Circuit.depth_comp_le (stepAll.iterate T) initCirc
    have h3 := (Circuit.depth_iterate_le stepAll T).trans (Nat.mul_le_mul_left T hStepDepth)
    have h4 : T * D_step ≤ (c + 2) ^ i * D_step * (Nat.log 2 n + 1) ^ i := by
      calc T * D_step ≤ (c + 2) ^ i * (Nat.log 2 n + 1) ^ i * D_step :=
            Nat.mul_le_mul_right D_step hTle
        _ = (c + 2) ^ i * D_step * (Nat.log 2 n + 1) ^ i := by ring
    have h1pow : 1 ≤ (Nat.log 2 n + 1) ^ i := Nat.one_le_pow i _ (Nat.succ_pos _)
    have hinit' : initCirc.depth ≤ (D_base + 1) * (Nat.log 2 n + 1) ^ i := by
      have : max (D_base * (Nat.log 2 n + 1) ^ i) 1 ≤ (D_base + 1) * (Nat.log 2 n + 1) ^ i := by
        rw [add_mul, one_mul]
        exact max_le (Nat.le_add_right _ _) (h1pow.trans (Nat.le_add_left _ _))
      exact hInitDepth.trans this
    calc tabCirc.depth
        ≤ ((stepAll.iterate T).comp initCirc).depth := h1
      _ ≤ (stepAll.iterate T).depth + initCirc.depth := h2
      _ ≤ (c + 2) ^ i * D_step * (Nat.log 2 n + 1) ^ i +
            (D_base + 1) * (Nat.log 2 n + 1) ^ i := Nat.add_le_add (h3.trans h4) hinit'
      _ = cDepth * (Nat.log 2 n + 1) ^ i := by dsimp only [cDepth]; ring
  have hTabSize : tabCirc.size ≤ s n := by
    simp only [tabCirc, size_comapOutputs, Circuit.size_comp, Circuit.size_iterate, initCirc,
      Circuit.size_append, stepAll, Circuit.size_wiring, zero_add]
    have hMle : M_base ≤ n ^ ar * sKey n := by
      dsimp only [M_base]
      rw [Fintype.card_prod, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (hKey n)
    have hBaseSz : baseCirc.size ≤ n ^ ar * sKey n * sBase n := by
      rw [Circuit.size_pi]
      calc ∑ p : Fin M_base, _ ≤ ∑ _ : Fin M_base, sBase n :=
            Finset.sum_le_sum fun p _ =>
              (hBase n extra spec (splitArg (argEquiv (baseEquiv p).1)).1
                (splitArg (argEquiv (baseEquiv p).1)).2 Fin.elim0 (baseEquiv p).2).2.1
        _ = M_base * sBase n := by simp
        _ ≤ n ^ ar * sKey n * sBase n := Nat.mul_le_mul_right _ hMle
    have hStepSz : stepTable.size ≤ n ^ ar * sStep n := by
      rw [Circuit.size_pi]
      calc ∑ j : Fin N_table, _ ≤ ∑ _ : Fin N_table, sStep n :=
            Finset.sum_le_sum fun j _ =>
              (hStep n M_base N_table auxS argWire (splitArg (argEquiv j)).1
                (splitArg (argEquiv j)).2 Fin.elim0 _).2.1
        _ = N_table * sStep n := by simp
    have hZeroSz : (Circuit.pi fun _ : Fin N_table => constCirc (n + extra) (0 : R)).size =
        n ^ ar := by
      rw [Circuit.size_pi]
      simp [size_constCirc, N_table]
    have hIterSz : T * stepTable.size ≤ ((c + 2) * (n + 1)) ^ i * (n ^ ar * sStep n) :=
      Nat.mul_le_mul hTpoly hStepSz
    dsimp only [s]
    omega
  have hTabFanB : tabCirc.FanInAtMost (B n) := by
    refine fanInAtMost_comapOutputs ?_ _
    refine (fanInAtMost_iterate ?_ T).comp ?_
    · refine (Circuit.fanInAtMost_wiring _ (B n)).append (Circuit.fanInAtMost_pi fun j => ?_)
      let xy := splitArg (argEquiv j)
      exact (hStep n M_base N_table auxS argWire xy.1 xy.2 Fin.elim0 _).2.2.2.1.mono
        (by dsimp only [B]; omega)
    · refine (Circuit.fanInAtMost_pi fun p => ?_).append
        (Circuit.fanInAtMost_pi fun _ => fanIn_constCirc _ _ (B n))
      let xy := splitArg (argEquiv (baseEquiv p).1)
      exact (hBase n extra spec xy.1 xy.2 Fin.elim0 (baseEquiv p).2).2.2.2.1.mono
        (by dsimp only [B]; omega)
  have hTabFan2 : bounded = true → tabCirc.FanInAtMost 2 := by
    intro hb
    refine fanInAtMost_comapOutputs ?_ _
    refine (fanInAtMost_iterate ?_ T).comp ?_
    · refine (Circuit.fanInAtMost_wiring _ 2).append (Circuit.fanInAtMost_pi fun j => ?_)
      let xy := splitArg (argEquiv j)
      exact (hStep n M_base N_table auxS argWire xy.1 xy.2 Fin.elim0 _).2.2.2.2 hb
    · refine (Circuit.fanInAtMost_pi fun p => ?_).append
        (Circuit.fanInAtMost_pi fun _ => fanIn_constCirc _ _ 2)
      let xy := splitArg (argEquiv (baseEquiv p).1)
      exact (hBase n extra spec xy.1 xy.2 Fin.elim0 (baseEquiv p).2).2.2.2.2 hb
  refine ⟨tabCirc, hTabDepth, hTabSize, by dsimp only [B]; omega, hTabFanB, hTabFan2,
    fun input ext auxD hspec j => ?_⟩
  let baseVals : Fin M_base → R := baseCirc.eval (algInterpretation R) (Fin.append input ext)
  let initVec : Fin (M_base + N_table) → R :=
    initCirc.eval (algInterpretation R) (Fin.append input ext)
  have hstepLeft : ∀ (v : Fin (M_base + N_table) → R) (p : Fin M_base),
      stepAll.eval (algInterpretation R) v (Fin.castAdd N_table p) = v (Fin.castAdd N_table p) := by
    intro v p
    simp [stepAll, Circuit.eval_append, Circuit.eval_wiring]
  have hiterLeft : ∀ (t : ℕ) (p : Fin M_base),
      ((stepAll.eval (algInterpretation R))^[t] initVec) (Fin.castAdd N_table p) = baseVals p := by
    intro t
    induction t with
    | zero => intro p; simp [initVec, initCirc, Circuit.eval_append, baseVals]
    | succ t ih => intro p; rw [Function.iterate_succ_apply', hstepLeft, ih p]
  have hiterRight : ∀ (t : ℕ) (a : Fin ar → Fin n),
      gfrRank (n ^ c) (fun r => tupleVal ((splitArg a).2.1 r)) < t →
      ((stepAll.eval (algInterpretation R))^[t] initVec) (Fin.natAdd M_base (argEquiv.symm a)) =
        gfrRecFun body input auxS auxD a := by
    intro t
    induction t with
    | zero => intro _ hlt; exact absurd hlt (Nat.not_lt_zero _)
    | succ t ih =>
      intro a hlt
      rw [Function.iterate_succ_apply']
      set v := (stepAll.eval (algInterpretation R))^[t] initVec
      have hvEq : v = Fin.append baseVals (fun q => v (Fin.natAdd M_base q)) := by
        funext w
        induction w using Fin.addCases with
        | left p => simp [v, hiterLeft t p]
        | right q => simp
      simp only [stepAll, Circuit.eval_append, Fin.append_right, stepTable, Circuit.eval_pi,
        Equiv.apply_symm_apply]
      rw [hvEq, eval_compileBodyStep hmax spec input ext auxS auxD hspec argWire baseVals
        (fun q => v (Fin.natAdd M_base q)) (splitArg a).1 (splitArg a).2 Fin.elim0 body
        (fun k => baseEquiv.symm (argEquiv.symm a, k)) (fun k => by
          simp [baseVals, baseCirc, Circuit.eval_pi])]
      rw [gfrRecFun_apply]
      change body.eval input auxS auxD (splitArg a).1 (splitArg a).2
        (fun z => v (Fin.natAdd M_base (argWire (splitArg a).1 z))) Fin.elim0 =
        gfrRecVal body input auxS auxD (splitArg a).1 (splitArg a).2
      rw [gfrRecVal_eq]
      refine GFRBodyTerm.eval_congr_table input auxS auxD (splitArg a).1 (splitArg a).2 ?_
        Fin.elim0 (fun idx => idx.elim0) body
      intro z hz
      have hrankLt : gfrRank (n ^ c) (fun r => tupleVal (z.1 r)) <
          gfrRank (n ^ c) (fun r => tupleVal ((splitArg a).2.1 r)) :=
        gfrRank_lt_of_strictLexHalfRel (n ^ c) (fun r => tupleVal_le_pow _)
          (fun r => tupleVal_le_pow _) (recCoordGuard_iff.mp hz)
      have hrankLt' : gfrRank (n ^ c) (fun r =>
          tupleVal ((splitArg (joinArg (splitArg a).1 z)).2.1 r)) < t := by
        rw [hsplitJoin]; dsimp only; omega
      have hih := ih (joinArg (splitArg a).1 z) hrankLt'
      rw [gfrRecFun_apply] at hih
      have hargEq : gfrRecVal body input auxS auxD
          (fun j => joinArg (splitArg a).1 z (Fin.castAdd (i * c + kExtra) j))
          (tupleToRecCoord fun j => joinArg (splitArg a).1 z (Fin.natAdd kFix j)) =
          gfrRecVal body input auxS auxD (splitArg a).1 z := by
        have h1 : (fun j => joinArg (splitArg a).1 z (Fin.castAdd (i * c + kExtra) j)) =
            (splitArg a).1 := by funext j; simp [joinArg]
        have h2 : tupleToRecCoord (fun j => joinArg (splitArg a).1 z (Fin.natAdd kFix j)) = z := by
          simp only [joinArg, Fin.append_right]
          exact tupleToRecCoord_recCoordToTuple z
        rw [h1, h2]
      rw [hargEq] at hih
      exact hih
  have hrankAll : gfrRank (n ^ c) (fun r => tupleVal ((splitArg (argEquiv j)).2.1 r)) < T :=
    gfrRank_lt_pow (n ^ c) (fun r => tupleVal_le_pow _)
  have hfinal := hiterRight T (argEquiv j) hrankAll
  simpa [tabCirc, Circuit.eval_comapOutputs, Circuit.eval_comp, Circuit.eval_iterate, initVec]
    using hfinal

/-- Compile any `GFRFormula` (with arbitrary chained/nested `recBind`s) on `n + extra` wires. -/
private theorem compile_gfrFormula {R : Type u} [CommRing R] [IsDomain R] [LinearOrder R]
    {L_static : ℕ → Type} {flags : TermFlags} (hmax : flags.hasMax = false)
    {i : ℕ} {bounded : Bool} (hi : bounded = true → 1 ≤ i) :
    ∀ {ars : List ℕ} {v : ℕ} (φ : GFRFormula R L_static flags i bounded ars v),
      ∃ (cDepth : ℕ) (s B : ℕ → ℕ), PolynomiallyBounded s ∧ PolynomiallyBounded B ∧
        ∀ (n extra : ℕ) (auxS : AuxInterp R (Fin n) L_static)
          (spec : WireAuxSpec R n extra (SumAux L_static ars)) (env : Fin v → Fin n),
          ∃ C : AlgebraicCircuit R (n + extra) 1,
            C.depth ≤ cDepth * (Nat.log 2 n + 1) ^ i ∧
            C.size ≤ s n ∧
            2 ≤ B n ∧ C.FanInAtMost (B n) ∧
            (bounded = true → C.FanInAtMost 2) ∧
            ∀ (input : Fin n → R) (ext : Fin extra → R) (auxD : AuxInterp R (Fin n) (DynAux ars)),
              (∀ {k} (g : SumAux L_static ars k) (args : Fin k → Fin n),
                spec.toAuxInterp ext input g args = sumAuxInterp auxS auxD g args) →
              C.eval (algInterpretation R) (Fin.append input ext) 0 =
                @ite R (φ.Realize input auxS auxD env) (Classical.propDecidable _) 1 0
  | ars, _, .fo ψ => by
    obtain ⟨D, s, hs, hψ⟩ := compileFormulaWire_bounds (R := R) bounded ψ
    obtain ⟨B, hB, hfanB⟩ := compileFormulaWire_fanIn_poly (R := R) bounded ψ
    refine ⟨D, s, B, hs, hB, fun n extra auxS spec env => ?_⟩
    obtain ⟨hd, hsz, hf2⟩ := hψ n extra spec env
    obtain ⟨hB2, hfb⟩ := hfanB n extra spec env
    refine ⟨compileFormulaWire bounded spec ψ env, ?_, hsz, hB2, hfb, hf2,
      fun input ext auxD hspec => ?_⟩
    · cases bounded
      · simp only [Bool.false_eq_true, ↓reduceIte] at hd
        exact hd.trans (Nat.le_mul_of_pos_right D (pow_pos (Nat.succ_pos _) i))
      · simp only [↓reduceIte] at hd
        have hpow : Nat.log 2 n + 1 ≤ (Nat.log 2 n + 1) ^ i :=
          le_self_pow₀ (Nat.succ_pos _) (by have := hi rfl; omega)
        exact hd.trans (Nat.mul_le_mul_left D hpow)
    · rw [eval_compileFormulaWire hmax bounded spec input ext ψ env]
      have hauxEq : (fun {k} (g : SumAux L_static ars k) (args : Fin k → Fin n) =>
          spec.toAuxInterp ext input g args) =
          fun {k} g args => sumAuxInterp auxS auxD g args := by
        funext k g args; exact hspec g args
      rw [hauxEq]
      by_cases h1 : ψ.Realize (circuitStructure input) (sumAuxInterp auxS auxD) env
      · simp [h1]
      · simp [h1]
  | ars, _, .recBind kFix c kExtra body rest => by
    obtain ⟨cT, sT, BT, hsT, hBT, hT⟩ := compile_recBind_table hmax hi body
    obtain ⟨cR, sR, BR, hsR, hBR, hR⟩ := compile_gfrFormula hmax hi rest
    refine ⟨cR + cT, fun n => sR n + sT n, fun n => BR n + BT n + 2, by fun_prop, by fun_prop,
      fun n extra auxS spec env => ?_⟩
    let ar := kFix + (i * c + kExtra)
    let N_table := n ^ ar
    let argEquiv : Fin N_table ≃ (Fin ar → Fin n) :=
      (Fintype.equivFinOfCardEq (by simp [N_table])).symm
    obtain ⟨tabCirc, hdT, hszT, _, hfbT, hfT, hevalT⟩ := hT n extra auxS spec
    let liftSpec : R ⊕ Fin (n + extra) → R ⊕ Fin (n + (extra + N_table)) := fun
      | .inl r => .inl r
      | .inr w => .inr (Fin.cast (Nat.add_assoc n extra N_table) (Fin.castAdd N_table w))
    let spec' : WireAuxSpec R n (extra + N_table) (SumAux L_static (ar :: ars)) :=
      fun {k} g args =>
        match g with
        | .inl s => liftSpec (spec (.inl s) args)
        | .inr ⟨j, hj⟩ =>
          Fin.cases (motive := fun j : Fin (ars.length + 1) =>
              (ar :: ars)[j] = k → R ⊕ Fin (n + (extra + N_table)))
            (fun h0 => .inr (Fin.cast (Nat.add_assoc n extra N_table)
              (Fin.natAdd (n + extra) (argEquiv.symm (args ∘ Fin.cast h0)))))
            (fun j' hj' => liftSpec (spec (.inr ⟨j', hj'⟩) args))
            j hj
    obtain ⟨restCirc, hdR, hszR, _, hfbR, hfR, hevalR⟩ := hR n (extra + N_table) auxS spec' env
    let wireStage : AlgebraicCircuit R (n + extra) (n + (extra + N_table)) :=
      ((Circuit.wiring (algSignature R) id).append tabCirc).comapOutputs
        (Fin.cast (Nat.add_assoc n extra N_table).symm)
    let C : AlgebraicCircuit R (n + extra) 1 := restCirc.comp wireStage
    have hwd : wireStage.depth ≤ cT * (Nat.log 2 n + 1) ^ i := by
      refine (depth_comapOutputs_le _ _).trans ((Circuit.depth_append_le _ _).trans ?_)
      rw [Circuit.depth_wiring]
      exact max_le (Nat.zero_le _) hdT
    refine ⟨C, ?_, ?_, by dsimp only; omega, ?_, ?_, fun input ext auxD hspec => ?_⟩
    · calc C.depth ≤ restCirc.depth + wireStage.depth := Circuit.depth_comp_le _ _
        _ ≤ cR * (Nat.log 2 n + 1) ^ i + cT * (Nat.log 2 n + 1) ^ i := Nat.add_le_add hdR hwd
        _ = (cR + cT) * (Nat.log 2 n + 1) ^ i := by ring
    · simp only [C, Circuit.size_comp, wireStage, size_comapOutputs, Circuit.size_append,
        Circuit.size_wiring, zero_add]
      omega
    · refine (hfbR.mono (by dsimp only; omega)).comp (fanInAtMost_comapOutputs
        ((Circuit.fanInAtMost_wiring id _).append (hfbT.mono (by dsimp only; omega))) _)
    · intro hb
      exact (hfR hb).comp (fanInAtMost_comapOutputs
        ((Circuit.fanInAtMost_wiring id 2).append (hfT hb)) _)
    · let tabOut : Fin N_table → R := tabCirc.eval (algInterpretation R) (Fin.append input ext)
      let ext' : Fin (extra + N_table) → R := Fin.append ext tabOut
      have hstage : wireStage.eval (algInterpretation R) (Fin.append input ext) =
          Fin.append input ext' := by
        funext p
        simp only [wireStage, Circuit.eval_comapOutputs, Circuit.eval_append, Circuit.eval_wiring,
          Function.comp_apply, Function.comp_id, tabOut, ext']
        induction p using Fin.addCases with
        | left p₀ =>
          have hc : Fin.cast (Nat.add_assoc n extra N_table).symm (Fin.castAdd (extra + N_table) p₀)
              = Fin.castAdd N_table (Fin.castAdd extra p₀) := by ext; simp
          rw [hc, Fin.append_left, Fin.append_left, Fin.append_left]
        | right q =>
          induction q using Fin.addCases with
          | left e =>
            have hc : Fin.cast (Nat.add_assoc n extra N_table).symm
                (Fin.natAdd n (Fin.castAdd N_table e)) =
                Fin.castAdd N_table (Fin.natAdd n e) := by ext; simp
            rw [hc, Fin.append_left, Fin.append_right, Fin.append_right, Fin.append_left]
          | right j =>
            have hc : Fin.cast (Nat.add_assoc n extra N_table).symm
                (Fin.natAdd n (Fin.natAdd extra j)) =
                Fin.natAdd (n + extra) j := by ext; simp [Nat.add_assoc]
            rw [hc, Fin.append_right, Fin.append_right, Fin.append_right]
      have hcastLeft : ∀ w : Fin (n + extra),
          Fin.append input ext' (Fin.cast (Nat.add_assoc n extra N_table) (Fin.castAdd N_table w))
          = Fin.append input ext w := by
        intro w
        induction w using Fin.addCases with
        | left p₀ =>
          have hc : Fin.cast (Nat.add_assoc n extra N_table)
              (Fin.castAdd N_table (Fin.castAdd extra p₀)) =
              Fin.castAdd (extra + N_table) p₀ := by ext; simp
          rw [hc, Fin.append_left, Fin.append_left]
        | right e =>
          have hc : Fin.cast (Nat.add_assoc n extra N_table)
              (Fin.castAdd N_table (Fin.natAdd n e)) =
              Fin.natAdd n (Fin.castAdd N_table e) := by ext; simp
          rw [hc, Fin.append_right, Fin.append_right]
          simp [ext']
      have hcastRight : ∀ j : Fin N_table,
          Fin.append input ext' (Fin.cast (Nat.add_assoc n extra N_table)
            (Fin.natAdd (n + extra) j)) = tabOut j := by
        intro j
        have hc : Fin.cast (Nat.add_assoc n extra N_table) (Fin.natAdd (n + extra) j) =
            Fin.natAdd n (Fin.natAdd extra j) := by ext; simp [Nat.add_assoc]
        rw [hc, Fin.append_right]
        simp [ext']
      have hspec' : ∀ {k} (g : SumAux L_static (ar :: ars) k) (args : Fin k → Fin n),
          spec'.toAuxInterp ext' input g args =
            sumAuxInterp auxS (consDynInterp (gfrRecFun body input auxS auxD) auxD) g args := by
        intro k g args
        cases g with
        | inl s =>
          have h0 := hspec (.inl s) args
          rw [WireAuxSpec.toAuxInterp_apply, sumAuxInterp_inl] at h0 ⊢
          dsimp only [spec']
          cases hval : spec (.inl s) args with
          | inl r => simpa [liftSpec, hval] using h0
          | inr w => simpa [liftSpec, hval, hcastLeft w] using h0
        | inr d =>
          rcases d with ⟨j, hj⟩
          refine Fin.cases (motive := fun j : Fin (ars.length + 1) =>
              ∀ hj : (ar :: ars)[j] = k,
                spec'.toAuxInterp ext' input (.inr ⟨j, hj⟩) args =
                sumAuxInterp auxS (consDynInterp (gfrRecFun body input auxS auxD) auxD)
                  (.inr ⟨j, hj⟩) args)
            (fun h0 => ?_) (fun j' hj' => ?_) j hj
          · rw [WireAuxSpec.toAuxInterp_apply, sumAuxInterp_inr, consDynInterp_zero]
            dsimp only [spec']
            rw [Fin.cases_zero]
            dsimp only
            rw [hcastRight]
            have hT0 := hevalT input ext auxD hspec (argEquiv.symm (args ∘ Fin.cast h0))
            have hEqA : argEquiv (argEquiv.symm (args ∘ Fin.cast h0)) = args ∘ Fin.cast h0 :=
              Equiv.apply_symm_apply argEquiv _
            exact hT0.trans (congrArg (gfrRecFun body input auxS auxD) hEqA)
          · have h0 := hspec (.inr ⟨j', hj'⟩) args
            rw [WireAuxSpec.toAuxInterp_apply, sumAuxInterp_inr] at h0
            rw [WireAuxSpec.toAuxInterp_apply, sumAuxInterp_inr, consDynInterp_succ]
            dsimp only [spec']
            rw [Fin.cases_succ]
            cases hval : spec (.inr ⟨j', hj'⟩) args with
            | inl r => simpa [liftSpec, hval] using h0
            | inr w => simpa [liftSpec, hval, hcastLeft w] using h0
      rw [show C.eval (algInterpretation R) (Fin.append input ext) 0 =
          restCirc.eval (algInterpretation R) (Fin.append input ext') 0 by
        rw [Circuit.eval_comp, hstage]]
      rw [hevalR input ext' (consDynInterp (gfrRecFun body input auxS auxD) auxD) hspec']
      by_cases h1 : rest.Realize input auxS
          (consDynInterp (gfrRecFun body input auxS auxD) auxD) env
      · simp [h1, GFRFormula.realize_recBind]
      · simp [h1, GFRFormula.realize_recBind]

/-- **Theorem 4.18 (Step 3)** (`arxiv_ringcircs.tex:1606-1637`):
`FO_R[F] + SUM_R + PROD_R + GFR^i ⊆ AC^i_R` for all `i : ℕ`. -/
theorem gfr_subset_ac {R : Type u} [CommRing R] [IsDomain R] [LinearOrder R]
    (F : Set (FinFunc R)) {flags : TermFlags} (hmax : flags.hasMax = false) (i : ℕ) :
    GFRClass R F flags i false ⊆ ACRing R i := by
  intro S hS
  rw [mem_gfrClass_iff] at hS
  obtain ⟨L_a, _, _, _, φ, hφ⟩ := hS
  obtain ⟨cDepth, s, B, hs, hB, hcomp⟩ := compile_gfrFormula (R := R) hmax (i := i)
    (bounded := false) (fun h => nomatch h) φ
  rw [ACRing_eq_AC, mem_AC_iff]
  refine ⟨2 * cDepth, fun n => s n * (B n * (2 * s n + 1) + 1), by fun_prop, fun n => ?_⟩
  obtain ⟨idx, interp, _, hdec⟩ := hφ n
  let auxS : AuxInterp R (Fin n) L_a := fun {_} g args => interp g (fun j => idx (args j))
  let spec : WireAuxSpec R n 0 (SumAux L_a []) :=
    fun {_} g args => match g with | .inl s => .inl (auxS s args) | .inr d => d.1.elim0
  obtain ⟨C, hd, hsz, _, hfanB, -, heval⟩ := hcomp n 0 auxS spec Fin.elim0
  obtain ⟨C', hsimp', -, -, hev', hd', hsz', -⟩ := exists_simple_balanced_circuit C hfanB
  refine ⟨C', hsimp', ?_, ?_, ?_⟩
  · rw [decidesSlice_iff]
    intro x
    rw [congrFun (congrFun hev' x) 0]
    have hspec : ∀ {k} (g : SumAux L_a [] k) (args : Fin k → Fin n),
        spec.toAuxInterp Fin.elim0 x g args =
          sumAuxInterp auxS (fun {_} (d : DynAux [] _) => d.1.elim0) g args := by
      intro k g args
      cases g with
      | inl s => rw [WireAuxSpec.toAuxInterp_apply, sumAuxInterp_inl]
      | inr d => exact d.1.elim0
    have hAppend : Fin.append x (Fin.elim0 : Fin 0 → R) = x := by
      funext j; simp
    have hev := heval x Fin.elim0 (fun {_} (d : DynAux [] _) => d.1.elim0) hspec
    rw [hAppend] at hev
    rw [hev]
    by_cases h1 : GFRFormula.Realize x auxS (fun {_} (d : DynAux [] _) => d.1.elim0) Fin.elim0 φ
    · have h2 : S.slice n x = true := Language.slice_eq_true_iff.mpr ((hdec x).mpr h1)
      simp [h1, h2]
    · have h2 : ¬ (S.slice n x = true) := fun hs =>
        h1 ((hdec x).mp (Language.slice_eq_true_iff.mp hs))
      simp [h1, h2]
  · calc C'.depth ≤ 2 * C.depth := hd'
      _ ≤ 2 * (cDepth * (Nat.log 2 n + 1) ^ i) := Nat.mul_le_mul_left 2 hd
      _ = 2 * cDepth * (Nat.log 2 n + 1) ^ i := by ring
  · have hpd : C.program.depth ≤ s n := (program_depth_le_size C.program).trans hsz
    calc C'.size ≤ C.size * (B n * (2 * C.program.depth + 1) + 1) := hsz'
      _ ≤ s n * (B n * (2 * s n + 1) + 1) :=
        Nat.mul_le_mul hsz (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1)

/-- **Theorem 4.18 (Step 4)** (`arxiv_ringcircs.tex:1639-1651`):
`FO_R[F] + SUM_R + PROD_R + GFR^i_bound ⊆ NC^i_R` for all `i ≥ 1`. -/
theorem gfr_bound_subset_nc {R : Type u} [CommRing R] [IsDomain R] [LinearOrder R]
    (F : Set (FinFunc R)) {flags : TermFlags} (hmax : flags.hasMax = false)
    {i : ℕ} (hi : 1 ≤ i) :
    GFRClass R F flags i true ⊆ NCRing R i := by
  intro S hS
  rw [mem_gfrClass_iff] at hS
  obtain ⟨L_a, _, _, _, φ, hφ⟩ := hS
  obtain ⟨cDepth, s, _, hs, -, hcomp⟩ := compile_gfrFormula (R := R) hmax (i := i)
    (bounded := true) (fun _ => hi) φ
  rw [NCRing_eq_NC, mem_NC_iff]
  refine ⟨2 * cDepth, fun n => s n * (2 * (2 * s n + 1) + 1), by fun_prop, fun n => ?_⟩
  obtain ⟨idx, interp, _, hdec⟩ := hφ n
  let auxS : AuxInterp R (Fin n) L_a := fun {_} g args => interp g (fun j => idx (args j))
  let spec : WireAuxSpec R n 0 (SumAux L_a []) :=
    fun {_} g args => match g with | .inl s => .inl (auxS s args) | .inr d => d.1.elim0
  obtain ⟨C, hd, hsz, -, -, hfan2, heval⟩ := hcomp n 0 auxS spec Fin.elim0
  obtain ⟨C', hsimp', -, -, hev', hd', hsz', hfan'⟩ := exists_simple_balanced_circuit C (hfan2 rfl)
  refine ⟨C', hsimp', hfan' 2 (by omega) (hfan2 rfl), ?_, ?_, ?_⟩
  · rw [decidesSlice_iff]
    intro x
    rw [congrFun (congrFun hev' x) 0]
    have hspec : ∀ {k} (g : SumAux L_a [] k) (args : Fin k → Fin n),
        spec.toAuxInterp Fin.elim0 x g args =
          sumAuxInterp auxS (fun {_} (d : DynAux [] _) => d.1.elim0) g args := by
      intro k g args
      cases g with
      | inl s => rw [WireAuxSpec.toAuxInterp_apply, sumAuxInterp_inl]
      | inr d => exact d.1.elim0
    have hAppend : Fin.append x (Fin.elim0 : Fin 0 → R) = x := by
      funext j; simp
    have hev := heval x Fin.elim0 (fun {_} (d : DynAux [] _) => d.1.elim0) hspec
    rw [hAppend] at hev
    rw [hev]
    by_cases h1 : GFRFormula.Realize x auxS (fun {_} (d : DynAux [] _) => d.1.elim0) Fin.elim0 φ
    · have h2 : S.slice n x = true := Language.slice_eq_true_iff.mpr ((hdec x).mpr h1)
      simp [h1, h2]
    · have h2 : ¬ (S.slice n x = true) := fun hs =>
        h1 ((hdec x).mp (Language.slice_eq_true_iff.mp hs))
      simp [h1, h2]
  · calc C'.depth ≤ 2 * C.depth := hd'
      _ ≤ 2 * (cDepth * (Nat.log 2 n + 1) ^ i) := Nat.mul_le_mul_left 2 hd
      _ = 2 * cDepth * (Nat.log 2 n + 1) ^ i := by ring
  · have hpd : C.program.depth ≤ s n := (program_depth_le_size C.program).trans hsz
    calc C'.size ≤ C.size * (2 * (2 * C.program.depth + 1) + 1) := hsz'
      _ ≤ s n * (2 * (2 * s n + 1) + 1) :=
        Nat.mul_le_mul hsz (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1)

end

end Papers.arxiv_2302_13764
