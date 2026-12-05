module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09234.Pebble
public import Papers.arxiv_2301_09234.FactorForest
public import Papers.arxiv_2301_09234.FOInterpretation
public import CslibFrontier.Logics.SecondOrder.WordMSO.Composition
public import CslibFrontier.Logics.SecondOrder.WordMSO.ToRegular
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.FinCases

/-!
# Polyregular Function Combinators and First-Order Regularity Bridge

This module builds the programming combinators for `Pebble k` and `IsPolyregular` together with
the first-order logic / Ehrenfeucht–Fraïssé / regularity bridges needed for the proof of Theorem
`thm:interp-polyreg` (Bojańczyk–Kiefer–Lhote 2019, `main.tex` Section 5.1).

## Main definitions

* `Papers.arxiv_2301_09234.IsPolyregular`: a string-to-string function belongs to `Pebble k` for
  some `k ≥ 1`.
* `Papers.arxiv_2301_09234.annotate`: length-preserving regular position labeling by left and
  right `SimpleDFA`s.
* `Papers.arxiv_2301_09234.wfLetterPred`, `wfPullback`, `wfRelativizeRange`: first-order
  word-formula combinators for letter predicates, alphabet projections, and interval relativization.

## Main results

* `Papers.arxiv_2301_09234.Pebble.const_nil`, `Pebble.flatMap_fin`, `Pebble.append_succ`,
  `Pebble.piecewise_regular_succ`, `Pebble.for_lr`, `Pebble.for_rl`: structural `Pebble`
  combinators.
* `Papers.arxiv_2301_09234.Pebble.comp_annotate`, `Pebble.comp_colcombetFull`,
  `Pebble.comp_regular_mark`: precomposition with regular position labelings and Colcombet's
  two-sided Ramseyan split preserves `Pebble k`.
* `Papers.arxiv_2301_09234.isRegular_wordFO_sentence`, `isRegular_markAt_of_fo`: first-order
  sentences and unary formulas define regular languages.
* `Papers.arxiv_2301_09234.wordDuplicatorWins_slice_eq`: multi-factor Ehrenfeucht–Fraïssé glueing
  over matched word factors.
-/

public section

namespace Papers.arxiv_2301_09234

open FirstOrder FirstOrder.Language Cslib.Logic.WordMSO Cslib.Logic.FO
open scoped FirstOrder

/-! ## Polyregularity predicate and basic `Pebble` combinators -/

/-- A string-to-string function is *polyregular* if it lies in `Pebble k` for some `k ≥ 1`. -/
@[expose] def IsPolyregular {Γ Δ : Type*} (f : List Γ → List Δ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ f ∈ Pebble k

theorem IsPolyregular.of_pebble {Γ Δ : Type*} [Finite Γ] {k : ℕ} {f : List Γ → List Δ}
    (hf : f ∈ Pebble k) : IsPolyregular f := by
  cases k with
  | zero => exact ⟨1, le_refl 1, Pebble.mono hf⟩
  | succ k => exact ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), hf⟩

theorem Pebble.const_nil {Γ Δ : Type*} :
    (fun _ : List Γ => ([] : List Δ)) ∈ Pebble 0 := by
  have hreg : IsRegularFun (fun _ : List Γ => ([] : List Δ)) := by
    have h : (fun _ : List Γ => ([] : List Δ)) = List.flatMap (fun _ => []) := by
      funext w; induction w with | nil => rfl | cons _ _ ih => exact ih
    rw [h]; exact IsRegularFun.flatMap _
  refine ⟨hreg, (Set.finite_singleton ([] : List Δ)).subset ?_⟩
  rintro y ⟨_, rfl⟩; exact Set.mem_singleton _

theorem Pebble.const_of_ne_nil {Γ Δ : Type*} (v : List Δ) :
    (fun w : List Γ => if w = [] then [] else v) ∈ Pebble 0 := by
  refine ⟨IsRegularFun.const_of_ne_nil v,
    ((Set.finite_singleton ([] : List Δ)).union (Set.finite_singleton v)).subset ?_⟩
  rintro y ⟨w, rfl⟩
  by_cases hw : w = [] <;> simp [hw]

/-- Sequential concatenation of finitely many `Pebble k` functions lies in `Pebble (k + 1)`. -/
theorem Pebble.flatMap_fin {Γ Δ : Type*} [Finite Γ] {n k : ℕ}
    {f : Fin n → List Γ → List Δ} (hf : ∀ i, f i ∈ Pebble k) :
    (fun w => (List.finRange n).flatMap fun i => f i w) ∈ Pebble (k + 1) := by
  rcases IsRegularFun.const_of_ne_nil (Γ := Γ) (List.finRange n) with ⟨Q, _, T, htot, hT⟩
  refine ⟨Fin n, inferInstance, T.evalOrigin, fun i u => f i (unmark u),
    ⟨Q, inferInstance, T, htot, fun _ => rfl⟩,
    fun i => Pebble.comp_map (Sum.elim id id) (hf i), ?_⟩
  funext w
  simp only [pebble_eq_flatMap]
  have h1 : (T.evalOrigin w).flatMap (fun p => f p.1 (unmark (markAt w p.2))) =
      (T.eval w).flatMap (fun i => f i w) := by
    rw [T.eval_eq_map_fst, List.flatMap_map]
    exact List.flatMap_congr fun p _ => by rw [unmark_markAt]
  rw [h1, hT w]
  cases w with
  | nil =>
    simp only [↓reduceIte, List.flatMap_nil]
    exact List.flatMap_eq_nil_iff.2 fun i _ => Pebble.map_nil (hf i)
  | cons a ws => simp

/-- Concatenation of two `Pebble k` functions lies in `Pebble (k + 1)`. -/
theorem Pebble.append_succ {Γ Δ : Type*} [Finite Γ] {k : ℕ} {f g : List Γ → List Δ}
    (hf : f ∈ Pebble k) (hg : g ∈ Pebble k) :
    (fun w => f w ++ g w) ∈ Pebble (k + 1) := by
  have h := Pebble.flatMap_fin (f := fun i : Fin 2 => if i = 0 then f else g)
    (fun i => by fin_cases i <;> simpa using ‹_›)
  convert h using 1
  funext w
  simp [List.finRange_succ]

/-- Regular-domain case split of two `Pebble k` functions lies in `Pebble (k + 1)`. -/
theorem Pebble.piecewise_regular_succ {Γ Δ : Type*} [Finite Γ] {k : ℕ}
    {L : Language Γ} [DecidablePred (· ∈ L)] {f g : List Γ → List Δ}
    (hL : L.IsRegular) (hf : f ∈ Pebble k) (hg : g ∈ Pebble k) :
    (fun w => if w ∈ L then f w else g w) ∈ Pebble (k + 1) := by
  have hb : IsRegularFun (fun w : List Γ =>
      if w ∈ L then (if w = [] then [] else [true]) else (if w = [] then [] else [false])) :=
    IsRegularFun.piecewise_regular hL
      (IsRegularFun.const_of_ne_nil [true]) (IsRegularFun.const_of_ne_nil [false])
  rcases hb with ⟨Q, _, T, htot, hT⟩
  refine ⟨Bool, inferInstance, T.evalOrigin, fun b u => if b then f (unmark u) else g (unmark u),
    ⟨Q, inferInstance, T, htot, fun _ => rfl⟩,
    fun b => by cases b <;> exact Pebble.comp_map (Sum.elim id id) (by assumption), ?_⟩
  funext w
  simp only [pebble_eq_flatMap]
  have h1 : (T.evalOrigin w).flatMap
      (fun p => if p.1 then f (unmark (markAt w p.2)) else g (unmark (markAt w p.2))) =
      (T.eval w).flatMap (fun b => if b then f w else g w) := by
    rw [T.eval_eq_map_fst, List.flatMap_map]
    exact List.flatMap_congr fun p _ => by rw [unmark_markAt]
  rw [h1, hT w]
  cases w with
  | nil =>
    by_cases h0 : ([] : List Γ) ∈ L <;>
      simp [h0, Pebble.map_nil hf, Pebble.map_nil hg]
  | cons a ws =>
    by_cases h0 : a :: ws ∈ L <;> simp [h0]

/-! ## Left-to-right and right-to-left position loops (`for_lr`, `for_rl`) -/

private theorem isRegularOriginFun_finRange_lr {Γ : Type*} :
    IsRegularOriginFun (fun w : List Γ => (List.finRange w.length).map ((), ·)) := by
  let T : TwoWayDFT Unit Γ Unit :=
    { start := ()
      deltaLeft := fun _ => .step () .right
      deltaSym := fun _ _ => .step () .right [()]
      deltaRight := fun _ => .halt }
  have hwalk : ∀ (w : List Γ) (d i : ℕ) (hi : i ≤ w.length) (hd : w.length - i = d),
      T.runAux w (d + 1) ((), ⟨i + 1, by omega⟩) =
        some (((List.finRange w.length).drop i).map ((), ·)) := by
    intro w d
    induction d with
    | zero =>
      intro i hi hd
      have hiw : i = w.length := by omega
      subst hiw
      have hlast : (⟨w.length + 1, by omega⟩ : Fin (w.length + 2)) = Fin.last (w.length + 1) := rfl
      rw [hlast, TwoWayDFT.runAux_succ, T.stepCfg_right]
      dsimp only [T]
      simp
    | succ d ih =>
      intro i hi hd
      have hilt : i < w.length := by omega
      let j : Fin w.length := ⟨i, hilt⟩
      have hst : T.stepCfg w ((), ⟨j.1 + 1, by omega⟩) =
          some ((), ⟨i + 2, by omega⟩, [((), j)]) := by
        rw [T.stepCfg_sym]; dsimp only [T]
        rw [movePos_right_of_lt (show (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)).1 + 1 <
          w.length + 2 by simp [j]; omega)]
        rfl
      have hrec := ih (i + 1) (by omega) (by omega)
      rw [show (⟨i + 1, by omega⟩ : Fin (w.length + 2)) = ⟨j.1 + 1, by omega⟩ from rfl,
        TwoWayDFT.runAux_succ, hst]
      dsimp only
      rw [hrec]
      have hdrop : (List.finRange w.length).drop i =
          j :: (List.finRange w.length).drop (i + 1) := by
        have hlt_fr : i < (List.finRange w.length).length := by
          simp only [List.length_finRange]; exact hilt
        rw [List.drop_eq_getElem_cons hlt_fr]
        simp [j]
      rw [hdrop]; rfl
  have hmain : ∀ w : List Γ,
      T.runAux w (w.length + 2) (T.start, 0) = some ((List.finRange w.length).map ((), ·)) := by
    intro w
    have h0 : T.stepCfg w ((), 0) = some ((), ⟨1, by omega⟩, []) := by
      rw [T.stepCfg_left]; dsimp only [T]
      rw [movePos_right_of_lt (show (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 by simp)]; rfl
    have hw := hwalk w w.length 0 (Nat.zero_le _) (Nat.sub_zero _)
    rw [show T.start = () from rfl, TwoWayDFT.runAux_succ, h0]
    dsimp only
    rw [hw]
    simp
  refine ⟨Unit, inferInstance, T, fun w => ⟨w.length + 2, by rw [hmain w]; rfl⟩, fun w => ?_⟩
  exact T.evalOrigin_eq_of_runAux w (hmain w)

/-- Left-to-right loop over all input positions marking each position in turn. -/
theorem Pebble.for_lr {Γ Δ : Type*} {k : ℕ} {g : List (Marked Γ) → List Δ}
    (hg : g ∈ Pebble k) :
    (fun w : List Γ => (List.finRange w.length).flatMap fun j => g (markAt w j)) ∈
      Pebble (k + 1) := by
  refine ⟨Unit, inferInstance, fun w => (List.finRange w.length).map ((), ·), fun _ => g,
    isRegularOriginFun_finRange_lr, fun _ => hg, ?_⟩
  funext w
  simp [pebble_eq_flatMap, List.flatMap_map]

private theorem isRegularOriginFun_finRange_rl {Γ : Type*} :
    IsRegularOriginFun (fun w : List Γ => (List.finRange w.length).reverse.map ((), ·)) := by
  let T : TwoWayDFT Bool Γ Unit :=
    { start := false
      deltaLeft := fun b => if b then .halt else .step false .right
      deltaSym := fun b _ => if b then .step true .left [()] else .step false .right []
      deltaRight := fun _ => .step true .left }
  have hback : ∀ (w : List Γ) (i : ℕ) (hi : i ≤ w.length),
      T.runAux w (i + 1) (true, ⟨i, by omega⟩) =
        some (((List.finRange w.length).take i).reverse.map ((), ·)) := by
    intro w i
    induction i with
    | zero =>
      intro _
      have h0 : (⟨0, by omega⟩ : Fin (w.length + 2)) = 0 := rfl
      rw [h0, TwoWayDFT.runAux_succ, T.stepCfg_left]; simp [T]
    | succ i ih =>
      intro hi
      let j : Fin w.length := ⟨i, by omega⟩
      have hst : T.stepCfg w (true, ⟨j.1 + 1, by omega⟩) =
          some (true, ⟨i, by omega⟩, [((), j)]) := by
        rw [T.stepCfg_sym]; dsimp only [T]; simp only [↓reduceIte]
        rw [movePos_left_of_pos (show 0 < (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)).1 by simp)]
        rfl
      rw [show (⟨i + 1, by omega⟩ : Fin (w.length + 2)) = ⟨j.1 + 1, by omega⟩ from rfl,
        TwoWayDFT.runAux_succ, hst]
      dsimp only
      rw [ih (by omega)]
      have htake : (List.finRange w.length).take (i + 1) =
          (List.finRange w.length).take i ++ [j] := by
        have hilt : i < (List.finRange w.length).length := by simp; omega
        rw [list_take_succ_eq _ hilt]; simp [j]
      rw [htake, List.reverse_append]; rfl
  have hfwd : ∀ (w : List Γ) (d i : ℕ) (hi : i ≤ w.length) (hd : w.length - i = d),
      T.runAux w (d + 1 + (w.length + 1)) (false, ⟨i + 1, by omega⟩) =
        some ((List.finRange w.length).reverse.map ((), ·)) := by
    intro w d
    induction d with
    | zero =>
      intro i hi hd
      have hiw : i = w.length := by omega
      subst hiw
      have hlast : (⟨w.length + 1, by omega⟩ : Fin (w.length + 2)) = Fin.last (w.length + 1) := rfl
      have hst : T.stepCfg w (false, Fin.last (w.length + 1)) =
          some (true, ⟨w.length, by omega⟩, []) := by
        rw [T.stepCfg_right]; dsimp only [T]
        rw [movePos_left_of_pos (show 0 < (Fin.last (w.length + 1)).1 by simp)]
        simp
      rw [hlast, show 0 + 1 + (w.length + 1) = (w.length + 1) + 1 by omega,
        TwoWayDFT.runAux_succ, hst]
      dsimp only
      have hb := hback w w.length (le_refl _)
      rw [List.take_of_length_le (by simp)] at hb
      rw [hb]; rfl
    | succ d ih =>
      intro i hi hd
      have hilt : i < w.length := by omega
      let j : Fin w.length := ⟨i, hilt⟩
      have hst : T.stepCfg w (false, ⟨j.1 + 1, by omega⟩) =
          some (false, ⟨i + 2, by omega⟩, []) := by
        rw [T.stepCfg_sym]; dsimp only [T]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [movePos_right_of_lt (show (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)).1 + 1 <
          w.length + 2 by simp [j]; omega)]
        rfl
      rw [show (⟨i + 1, by omega⟩ : Fin (w.length + 2)) = ⟨j.1 + 1, by omega⟩ from rfl,
        show d + 1 + 1 + (w.length + 1) = (d + 1 + (w.length + 1)) + 1 by omega,
        TwoWayDFT.runAux_succ, hst]
      dsimp only
      rw [ih (i + 1) (by omega) (by omega)]; rfl
  have hmain : ∀ w : List Γ,
      T.runAux w (w.length + 1 + (w.length + 1) + 1) (T.start, 0) =
        some ((List.finRange w.length).reverse.map ((), ·)) := by
    intro w
    have h0 : T.stepCfg w (false, 0) = some (false, ⟨1, by omega⟩, []) := by
      rw [T.stepCfg_left]; dsimp only [T]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [movePos_right_of_lt (show (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 by simp)]; rfl
    rw [show T.start = false from rfl, TwoWayDFT.runAux_succ, h0]
    dsimp only
    rw [hfwd w w.length 0 (Nat.zero_le _) (Nat.sub_zero _)]; rfl
  refine ⟨Bool, inferInstance, T, fun w => ⟨_, by rw [hmain w]; rfl⟩, fun w => ?_⟩
  exact T.evalOrigin_eq_of_runAux w (hmain w)

/-- Right-to-left loop over all input positions marking each position in turn. -/
theorem Pebble.for_rl {Γ Δ : Type*} {k : ℕ} {g : List (Marked Γ) → List Δ}
    (hg : g ∈ Pebble k) :
    (fun w : List Γ => (List.finRange w.length).reverse.flatMap fun j => g (markAt w j)) ∈
      Pebble (k + 1) := by
  refine ⟨Unit, inferInstance, fun w => (List.finRange w.length).reverse.map ((), ·), fun _ => g,
    isRegularOriginFun_finRange_rl, fun _ => hg, ?_⟩
  funext w
  rw [pebble_eq_flatMap, List.flatMap_map]

/-! ## Regular position annotations (`annotate`) and `Pebble` preservation -/

/-- Annotate each position `i` of `w` with the left DFA state before `i` and the right DFA state
after `i`. -/
@[expose] def annotate {Γ QL QR : Type*} (DL : SimpleDFA QL Γ) (DR : SimpleDFA QR Γ)
    (w : List Γ) : List (Γ × QL × QR) :=
  List.ofFn fun i : Fin w.length => (w[i], DL.run (w.take i.1), DR.run (w.drop (i.1 + 1)).reverse)

theorem annotate_length {Γ QL QR : Type*} (DL : SimpleDFA QL Γ) (DR : SimpleDFA QR Γ)
    (w : List Γ) : (annotate DL DR w).length = w.length := by
  simp [annotate]

theorem annotate_getElem {Γ QL QR : Type*} (DL : SimpleDFA QL Γ) (DR : SimpleDFA QR Γ)
    (w : List Γ) {i : ℕ} (hi : i < (annotate DL DR w).length) :
    (annotate DL DR w)[i] =
      (w[i]'(by rw [annotate_length] at hi; exact hi),
        DL.run (w.take i), DR.run (w.drop (i + 1)).reverse) := by
  simp [annotate]

private theorem isRegularOriginFun_comp_annotate {Γ QL QR I : Type*}
    [Finite QL] [Finite QR] (DL : SimpleDFA QL Γ) (DR : SimpleDFA QR Γ)
    {f : (u : List (Γ × QL × QR)) → List (I × Fin u.length)} (hf : IsRegularOriginFun f) :
    IsRegularOriginFun (fun w : List Γ =>
      (f (annotate DL DR w)).map fun p => (p.1, p.2.cast (annotate_length DL DR w))) := by
  rcases hf with ⟨Q, _, T, htot, hT⟩
  let M : Lookahead2DFT Q QL QR Γ I :=
    { lookL := DL
      lookR := DR
      start := T.start
      deltaLeft := fun q _ => T.deltaLeft q
      deltaSym := fun q c qL qR => T.deltaSym q (c, qL, qR)
      deltaRight := fun q _ => T.deltaRight q }
  have hcast_move : ∀ (w : List Γ) (p : Fin (w.length + 2)) (m : Move)
      (hlen : w.length + 2 = (annotate DL DR w).length + 2),
      movePos (p.cast hlen) m = (movePos p m).map (Fin.cast hlen) := by
    intro w p m hlen
    cases m with
    | left =>
      by_cases hp : p.1 = 0
      · have h0 : p = 0 := Fin.ext hp; subst h0
        have h0' : (Fin.cast hlen (0 : Fin (w.length + 2))) = 0 := Fin.ext rfl
        rw [h0', movePos_left_zero, movePos_left_zero]; rfl
      · rw [movePos_left_of_pos (by omega : 0 < p.1),
          movePos_left_of_pos (show 0 < (p.cast hlen).1 by simp only [Fin.val_cast]; omega)]
        rfl
    | stay => rw [movePos_stay, movePos_stay]; rfl
    | right =>
      by_cases hp : p.1 + 1 < w.length + 2
      · rw [movePos_right_of_lt hp, movePos_right_of_lt (show (p.cast hlen).1 + 1 <
          (annotate DL DR w).length + 2 by simp only [Fin.val_cast]; omega)]
        rfl
      · have hlast : p = Fin.last (w.length + 1) := Fin.ext (by simp; omega)
        subst hlast
        have hlast' : (Fin.cast hlen (Fin.last (w.length + 1))) =
            Fin.last ((annotate DL DR w).length + 1) := Fin.ext (by simp [annotate_length])
        rw [hlast', movePos_right_last, movePos_right_last]; rfl
  have hsim : ∀ (w : List Γ) (k : ℕ) (q : Q) (p : Fin (w.length + 2)),
      (T.runAux (annotate DL DR w) k (q, p.cast (by rw [annotate_length]))).map
        (List.map fun x => (x.1, x.2.cast (annotate_length DL DR w))) =
      M.runAux w k (q, p) := by
    intro w k
    have hlen : w.length + 2 = (annotate DL DR w).length + 2 := by rw [annotate_length]
    induction k with
    | zero => intro q p; rfl
    | succ k ih =>
      intro q p
      rw [TwoWayDFT.runAux_succ, Lookahead2DFT.runAux_succ]
      have hst : (T.stepCfg (annotate DL DR w) (q, p.cast hlen)).map
          (fun r => (r.1, r.2.1.cast hlen.symm,
            r.2.2.map fun x => (x.1, x.2.cast (annotate_length DL DR w)))) =
          M.stepCfg w (q, p) := by
        by_cases hp0 : p.1 = 0
        · have h0 : p = 0 := Fin.ext hp0; subst h0
          have h0' : (Fin.cast hlen (0 : Fin (w.length + 2))) = 0 := Fin.ext rfl
          rw [h0', T.stepCfg_left, M.stepCfg_left]; dsimp only [M]
          cases T.deltaLeft q with
          | halt => rfl
          | step q' m =>
            dsimp only
            have hm := hcast_move w 0 m hlen
            rw [h0'] at hm; rw [hm]
            cases movePos (0 : Fin (w.length + 2)) m with
            | none => rfl
            | some p' =>
              simp only [Option.map_some, List.map_nil, Option.some.injEq, Prod.mk.injEq,
                true_and, and_true]
              exact Fin.ext rfl
        · by_cases hp1 : p.1 ≤ w.length
          · let i : Fin w.length := ⟨p.1 - 1, by omega⟩
            have hpeq : p = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp [i]; omega)
            rw [hpeq]
            have hcast_p : (Fin.cast hlen (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2))) =
                ⟨(i.cast (annotate_length DL DR w).symm).1 + 1, by
                  have hi2 := i.2; simp only [Fin.val_cast, annotate_length]; omega⟩ :=
              Fin.ext rfl
            rw [hcast_p, T.stepCfg_sym, M.stepCfg_sym]; dsimp only [M]
            have hqL : DL.stateAt w ⟨i.1 + 1, by omega⟩ = DL.run (w.take i.1) := by
              simp [SimpleDFA.stateAt_eq_ite]
            have hqR : Lookahead2DFT.rightStateAt DR w ⟨i.1 + 1, by omega⟩ =
                DR.run (w.drop (i.1 + 1)).reverse := by
              have hle : i.1 + 1 ≤ w.length := by omega
              simp [Lookahead2DFT.rightStateAt_eq_ite, hle]
            have hget : (annotate DL DR w)[i.cast (annotate_length DL DR w).symm] =
                (w[i], DL.run (w.take i.1), DR.run (w.drop (i.1 + 1)).reverse) := by
              rw [Fin.getElem_fin, annotate_getElem]; rfl
            rw [hget, hqL, hqR]
            cases T.deltaSym q (w[i], DL.run (w.take i.1), DR.run (w.drop (i.1 + 1)).reverse) with
            | halt => rfl
            | step q' m out =>
              dsimp only
              have hm := hcast_move w ⟨i.1 + 1, by omega⟩ m hlen
              rw [hcast_p] at hm; rw [hm]
              cases movePos (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)) m with
              | none => rfl
              | some p' =>
                simp only [Option.map_some, List.map_map, Option.some.injEq, Prod.mk.injEq,
                  true_and]
                refine ⟨Fin.ext rfl, List.map_congr_left fun _ _ => ?_⟩
                exact Prod.ext rfl (Fin.ext rfl)
          · have hlast : p = Fin.last (w.length + 1) :=
              Fin.ext (by simp only [Fin.val_last]; omega)
            subst hlast
            have hlast' : (Fin.cast hlen (Fin.last (w.length + 1))) =
                Fin.last ((annotate DL DR w).length + 1) := Fin.ext (by simp [annotate_length])
            rw [hlast', T.stepCfg_right, M.stepCfg_right]; dsimp only [M]
            cases T.deltaRight q with
            | halt => rfl
            | step q' m =>
              dsimp only
              have hm := hcast_move w (Fin.last (w.length + 1)) m hlen
              rw [hlast'] at hm; rw [hm]
              cases movePos (Fin.last (w.length + 1)) m with
              | none => rfl
              | some p' =>
                simp only [Option.map_some, List.map_nil, Option.some.injEq, Prod.mk.injEq,
                  true_and, and_true]
                exact Fin.ext rfl
      rw [← hst]
      cases hs : T.stepCfg (annotate DL DR w) (q, p.cast hlen) with
      | none => rfl
      | some r =>
        rcases r with ⟨q', p', out⟩
        simp only [Option.map_some]
        have hp_back : (p'.cast hlen.symm).cast hlen = p' := Fin.ext rfl
        have ih' := ih q' (p'.cast hlen.symm)
        rw [hp_back] at ih'; rw [← ih']
        cases T.runAux (annotate DL DR w) k (q', p') with
        | none => rfl
        | some res => simp [List.map_append]
  have hMtot : M.IsTotal := fun w => by
    have hlen : w.length + 2 = (annotate DL DR w).length + 2 := by rw [annotate_length]
    rcases Option.isSome_iff_exists.1 (T.runAux_card_isSome (annotate DL DR w)
      (htot (annotate DL DR w))) with ⟨res, hres⟩
    refine ⟨Fintype.card Q * ((annotate DL DR w).length + 2), ?_⟩
    have hs0 := hsim w (Fintype.card Q * ((annotate DL DR w).length + 2)) T.start 0
    have h0 : (Fin.cast hlen (0 : Fin (w.length + 2))) = 0 := Fin.ext rfl
    rw [h0, hres] at hs0
    rw [show M.start = T.start from rfl, ← hs0]; rfl
  obtain ⟨Q', _, U, hUtot, hUeq⟩ := M.exists_twoWayDFT hMtot
  refine ⟨Q', inferInstance, U, hUtot, fun w => ?_⟩
  have hlen : w.length + 2 = (annotate DL DR w).length + 2 := by rw [annotate_length]
  rcases Option.isSome_iff_exists.1 (T.runAux_card_isSome (annotate DL DR w)
    (htot (annotate DL DR w))) with ⟨res, hres⟩
  have hs0 := hsim w (Fintype.card Q * ((annotate DL DR w).length + 2)) T.start 0
  have h0 : (Fin.cast hlen (0 : Fin (w.length + 2))) = 0 := Fin.ext rfl
  rw [h0, hres] at hs0
  dsimp only
  rw [hUeq w _ _ hs0.symm, ← hT (annotate DL DR w), T.evalOrigin_eq_of_runAux _ hres]

/-- `annotate DL DR` is itself a regular function. -/
theorem IsRegularFun.annotate {Γ QL QR : Type*} [Finite QL] [Finite QR]
    (DL : SimpleDFA QL Γ) (DR : SimpleDFA QR Γ) :
    IsRegularFun (annotate DL DR) := by
  have hid : IsRegularOriginFun (fun u : List (Γ × QL × QR) =>
      (List.finRange u.length).map fun i => (u[i], i)) := by
    let T : TwoWayDFT Unit (Γ × QL × QR) (Γ × QL × QR) :=
      { start := ()
        deltaLeft := fun _ => .step () .right
        deltaSym := fun _ c => .step () .right [c]
        deltaRight := fun _ => .halt }
    have hwalk : ∀ (u : List (Γ × QL × QR)) (d i : ℕ) (hi : i ≤ u.length)
        (hd : u.length - i = d),
        T.runAux u (d + 1) ((), ⟨i + 1, by omega⟩) =
          some (((List.finRange u.length).drop i).map fun j => (u[j], j)) := by
      intro u d
      induction d with
      | zero =>
        intro i hi hd
        have hiw : i = u.length := by omega
        subst hiw
        have hlast : (⟨u.length + 1, by omega⟩ : Fin (u.length + 2)) =
            Fin.last (u.length + 1) := rfl
        rw [hlast, TwoWayDFT.runAux_succ, T.stepCfg_right]
        dsimp only [T]
        simp
      | succ d ih =>
        intro i hi hd
        have hilt : i < u.length := by omega
        let j : Fin u.length := ⟨i, hilt⟩
        have hst : T.stepCfg u ((), ⟨j.1 + 1, by omega⟩) =
            some ((), ⟨i + 2, by omega⟩, [(u[j], j)]) := by
          rw [T.stepCfg_sym]; dsimp only [T]
          rw [movePos_right_of_lt (show (⟨j.1 + 1, by omega⟩ : Fin (u.length + 2)).1 + 1 <
            u.length + 2 by simp [j]; omega)]
          rfl
        rw [show (⟨i + 1, by omega⟩ : Fin (u.length + 2)) = ⟨j.1 + 1, by omega⟩ from rfl,
          TwoWayDFT.runAux_succ, hst]
        dsimp only
        rw [ih (i + 1) (by omega) (by omega)]
        have hdrop : (List.finRange u.length).drop i =
            j :: (List.finRange u.length).drop (i + 1) := by
          have hlt_fr : i < (List.finRange u.length).length := by
            simp only [List.length_finRange]; exact hilt
          rw [List.drop_eq_getElem_cons hlt_fr]; simp [j]
        rw [hdrop]; rfl
    have hmain : ∀ u : List (Γ × QL × QR),
        T.runAux u (u.length + 2) (T.start, 0) =
          some ((List.finRange u.length).map fun i => (u[i], i)) := by
      intro u
      have h0 : T.stepCfg u ((), 0) = some ((), ⟨1, by omega⟩, []) := by
        rw [T.stepCfg_left]; dsimp only [T]
        rw [movePos_right_of_lt (show (0 : Fin (u.length + 2)).1 + 1 < u.length + 2 by simp)]; rfl
      rw [show T.start = () from rfl, TwoWayDFT.runAux_succ, h0]
      dsimp only
      rw [hwalk u u.length 0 (Nat.zero_le _) (Nat.sub_zero _)]; simp
    refine ⟨Unit, inferInstance, T, fun u => ⟨u.length + 2, by rw [hmain u]; rfl⟩, fun u => ?_⟩
    exact T.evalOrigin_eq_of_runAux u (hmain u)
  rcases isRegularOriginFun_comp_annotate DL DR hid with ⟨Q, _, U, hUtot, hU⟩
  refine ⟨Q, inferInstance, U, hUtot, fun w => ?_⟩
  rw [U.eval_eq_map_fst, hU w, List.map_map, List.map_map]
  refine List.ext_getElem (by simp [annotate_length]) fun i hi1 hi2 => ?_
  simp

/-- Precomposition with `annotate DL DR` preserves `Pebble k` at the EXACT same level `k`! -/
theorem Pebble.comp_annotate {Γ QL QR Δ : Type*} [Finite Γ] [Finite QL] [Finite QR] {k : ℕ}
    (DL : SimpleDFA QL Γ) (DR : SimpleDFA QR Γ) {f : List (Γ × QL × QR) → List Δ}
    (hf : f ∈ Pebble k) :
    (fun w => f (annotate DL DR w)) ∈ Pebble k := by
  induction k generalizing Γ QL QR Δ with
  | zero =>
    refine ⟨(IsRegularFun.annotate DL DR).comp hf.1, hf.2.subset ?_⟩
    rintro y ⟨w, rfl⟩; exact ⟨annotate DL DR w, rfl⟩
  | succ k ih =>
    rcases hf with ⟨I, _, fOrigin, g, hfO, hg, rfl⟩
    let DL' : SimpleDFA QL (Marked Γ) :=
      { start := DL.start, step := fun q c => DL.step q (Sum.elim id id c) }
    let DR' : SimpleDFA QR (Marked Γ) :=
      { start := DR.start, step := fun q c => DR.step q (Sum.elim id id c) }
    let π : Marked Γ × QL × QR → Marked (Γ × QL × QR) := fun
      | (.inl c, qL, qR) => .inl (c, qL, qR)
      | (.inr c, qL, qR) => .inr (c, qL, qR)
    have hDL' : ∀ u : List (Marked Γ), DL'.run u = DL.run (unmark u) := by
      intro u
      induction u using List.reverseRecOn with
      | nil => rfl
      | append_singleton u c ihu =>
        simp [unmark_eq_map, ihu, DL']
    have hDR' : ∀ u : List (Marked Γ), DR'.run u = DR.run (unmark u) := by
      intro u
      induction u using List.reverseRecOn with
      | nil => rfl
      | append_singleton u c ihu =>
        simp [unmark_eq_map, ihu, DR']
    have hmark : ∀ (w : List Γ) (j : Fin w.length),
        markAt (annotate DL DR w) (j.cast (annotate_length DL DR w).symm) =
          (annotate DL' DR' (markAt w j)).map π := by
      intro w j
      refine List.ext_getElem (by simp [markAt_length, annotate_length]) fun i hi1 hi2 => ?_
      have hiw : i < w.length := by rw [markAt_length, annotate_length] at hi1; exact hi1
      have hi_ann : i < (annotate DL' DR' (markAt w j)).length := by
        rw [annotate_length, markAt_length]; exact hiw
      rw [markAt_getElem _ _ hi1, List.getElem_map, annotate_getElem DL' DR' (markAt w j) hi_ann]
      have htake_un : unmark ((markAt w j).take i) = w.take i := by
        rw [unmark_eq_map, List.map_take]
        change (unmark (markAt w j)).take i = _; rw [unmark_markAt]
      have hdrop_un : unmark ((markAt w j).drop (i + 1)).reverse = (w.drop (i + 1)).reverse := by
        rw [unmark_eq_map, List.map_reverse, List.map_drop]
        change ((unmark (markAt w j)).drop (i + 1)).reverse = _
        rw [unmark_markAt]
      rw [hDL', htake_un, hDR', hdrop_un, markAt_getElem w j (by rw [markAt_length]; exact hiw)]
      simp only [Fin.val_cast, annotate_getElem DL DR w (by rw [annotate_length]; exact hiw)]
      by_cases hij : i = j.1 <;> simp [hij, π]
    refine ⟨I, inferInstance,
      fun w => (fOrigin (annotate DL DR w)).map fun p => (p.1, p.2.cast (annotate_length DL DR w)),
      fun i u => g i ((annotate DL' DR' u).map π),
      isRegularOriginFun_comp_annotate DL DR hfO,
      fun i => ih DL' DR' (Pebble.comp_map π (hg i)), ?_⟩
    funext w
    simp only [pebble_eq_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun p _ => ?_
    have hmk := hmark w (p.2.cast (annotate_length DL DR w))
    have hcast : (p.2.cast (annotate_length DL DR w)).cast (annotate_length DL DR w).symm = p.2 :=
      Fin.ext rfl
    rw [hcast] at hmk
    rw [hmk]

/-- Precomposition with Colcombet's full two-sided Ramseyan split coloring preserves `Pebble k`. -/
theorem Pebble.comp_colcombetFull {Γ M Δ : Type*} [Finite Γ] [Monoid M] [Fintype M] {k : ℕ}
    (h : Γ → M) {f : List (Γ × FullCol M) → List Δ} (hf : f ∈ Pebble k) :
    (fun w => f (List.ofFn fun i : Fin w.length => (w[i], colcombetFull h w i))) ∈ Pebble k := by
  have _ : Finite (WithBot (FwdCol (RevMonoid M))) :=
    Finite.of_equiv (Option (FwdCol (RevMonoid M))) (Equiv.refl _)
  have _ : Finite (FullCol M) :=
    Finite.of_equiv (FwdCol M × WithBot (FwdCol (RevMonoid M))) toLex
  let U : SimpleDFA Unit Γ := { start := (), step := fun _ _ => () }
  let U₁ : SimpleDFA Unit (Γ × FwdCol M) := { start := (), step := fun _ _ => () }
  let π₁ : Γ × FwdState M × Unit → Γ × FwdCol M :=
    fun x => (x.1, (colcombetFwdStep x.2.1 (h x.1)).2)
  let π₂ : (Γ × FwdCol M) × Unit × BwdState M → Γ × FullCol M :=
    fun x => (x.1.1, toLex (x.1.2, colcombetBwdEmit x.2.2 x.1.2))
  have hf₂ : (fun w₁ : List (Γ × FwdCol M) => f ((annotate U₁ (colcombetBwdDFA h) w₁).map π₂)) ∈
      Pebble k :=
    Pebble.comp_annotate U₁ (colcombetBwdDFA h) (Pebble.comp_map π₂ hf)
  have hf₁ : (fun w : List Γ =>
      f ((annotate U₁ (colcombetBwdDFA h) ((annotate (colcombetFwdDFA h) U w).map π₁)).map π₂)) ∈
      Pebble k :=
    Pebble.comp_annotate (colcombetFwdDFA h) U (Pebble.comp_map π₁ hf₂)
  convert hf₁ using 1
  funext w
  congr 1
  have hw1 : (annotate (colcombetFwdDFA h) U w).map π₁ = colcombetFwdWord h w := by
    refine List.ext_getElem (by simp [annotate_length, colcombetFwdWord_length]) fun i hi1 hi2 => ?_
    have hiw : i < w.length := by rw [colcombetFwdWord_length] at hi2; exact hi2
    rw [List.getElem_map, annotate_getElem _ _ _ (by rw [annotate_length]; exact hiw),
      colcombetFwdWord_getElem, colcombetFwdColor_eq_step]
    rfl
  rw [hw1]
  refine List.ext_getElem (by simp [annotate_length, colcombetFwdWord_length]) fun i hi1 hi2 => ?_
  have hiw : i < w.length := by simpa only [List.length_ofFn] using hi1
  rw [List.getElem_ofFn, List.getElem_map,
    annotate_getElem _ _ _ (by rw [annotate_length, colcombetFwdWord_length]; exact hiw),
    colcombetFwdWord_getElem, colcombetFull_eq_toLex]
  rfl

/-- Precomposition with any finite family of regular position predicates on `markAt w j` preserves
`Pebble k`. -/
theorem Pebble.comp_regular_mark {Γ α Δ : Type*} [Finite Γ] [Finite α] {k : ℕ}
    (L : α → Language (Marked Γ)) (hL : ∀ a, (L a).IsRegular)
    [∀ a, DecidablePred (· ∈ L a)]
    {f : List (Γ × (α → Bool)) → List Δ} (hf : f ∈ Pebble k) :
    (fun w => f (List.ofFn fun j : Fin w.length =>
      (w[j], fun a => decide (markAt w j ∈ L a)))) ∈ Pebble k := by
  classical
  obtain ⟨QL, QR, _, _, DL, DR, dec, hdec⟩ := exists_markAt_lookahead L hL
  let π : Γ × QL × QR → Γ × (α → Bool) := fun x => (x.1, dec x.2.1 x.1 x.2.2)
  have hf' := Pebble.comp_annotate DL DR (Pebble.comp_map π hf)
  convert hf' using 1
  funext w
  congr 1
  refine List.ext_getElem (by simp [annotate_length]) fun i hi1 hi2 => ?_
  have hiw : i < w.length := by simpa only [List.length_ofFn] using hi1
  rw [List.getElem_ofFn, List.getElem_map,
    annotate_getElem DL DR w (by rw [annotate_length]; exact hiw)]
  refine Prod.ext rfl (funext fun a => ?_)
  dsimp only [π]
  by_cases hm : markAt w ⟨i, hiw⟩ ∈ L a
  · have ht := (hdec w ⟨i, hiw⟩ a).2 hm
    simp only [hm, decide_true]
    exact ht.symm
  · have hf_dec : dec (DL.run (w.take i)) w[i] (DR.run (w.drop (i + 1)).reverse) a = false :=
      Bool.eq_false_iff.2 fun ht => hm ((hdec w ⟨i, hiw⟩ a).1 ht)
    simp only [hm, decide_false]
    exact hf_dec.symm

/-! ## `IsPolyregular` closure combinators -/

theorem IsPolyregular.const_nil {Γ Δ : Type*} [Finite Γ] :
    IsPolyregular (fun _ : List Γ => ([] : List Δ)) :=
  IsPolyregular.of_pebble Pebble.const_nil

theorem IsPolyregular.const_of_ne_nil {Γ Δ : Type*} [Finite Γ] (v : List Δ) :
    IsPolyregular (fun w : List Γ => if w = [] then [] else v) :=
  IsPolyregular.of_pebble (Pebble.const_of_ne_nil v)

theorem IsPolyregular.comp_map {Γ Γ' Δ : Type*} [Finite Γ] [Finite Γ'] (π : Γ → Γ')
    {f : List Γ' → List Δ} (hf : IsPolyregular f) :
    IsPolyregular (fun w => f (w.map π)) := by
  rcases hf with ⟨k, hk, hfk⟩
  exact ⟨k, hk, Pebble.comp_map π hfk⟩

theorem IsPolyregular.comp_annotate {Γ QL QR Δ : Type*} [Finite Γ] [Finite QL] [Finite QR]
    (DL : SimpleDFA QL Γ) (DR : SimpleDFA QR Γ) {f : List (Γ × QL × QR) → List Δ}
    (hf : IsPolyregular f) : IsPolyregular (fun w => f (annotate DL DR w)) := by
  rcases hf with ⟨k, hk, hfk⟩
  exact ⟨k, hk, Pebble.comp_annotate DL DR hfk⟩

theorem IsPolyregular.comp_colcombetFull {Γ M Δ : Type*} [Finite Γ] [Monoid M] [Fintype M]
    (h : Γ → M) {f : List (Γ × FullCol M) → List Δ} (hf : IsPolyregular f) :
    IsPolyregular (fun w => f (List.ofFn fun i : Fin w.length => (w[i], colcombetFull h w i))) := by
  rcases hf with ⟨k, hk, hfk⟩
  exact ⟨k, hk, Pebble.comp_colcombetFull h hfk⟩

theorem IsPolyregular.comp_regular_mark {Γ α Δ : Type*} [Finite Γ] [Finite α]
    (L : α → Language (Marked Γ)) (hL : ∀ a, (L a).IsRegular)
    [∀ a, DecidablePred (· ∈ L a)]
    {f : List (Γ × (α → Bool)) → List Δ} (hf : IsPolyregular f) :
    IsPolyregular (fun w => f (List.ofFn fun j : Fin w.length =>
      (w[j], fun a => decide (markAt w j ∈ L a)))) := by
  rcases hf with ⟨k, hk, hfk⟩
  exact ⟨k, hk, Pebble.comp_regular_mark L hL hfk⟩

theorem IsPolyregular.append {Γ Δ : Type*} [Finite Γ] {f g : List Γ → List Δ}
    (hf : IsPolyregular f) (hg : IsPolyregular g) :
    IsPolyregular (fun w => f w ++ g w) := by
  rcases hf with ⟨k₁, _, hf₁⟩
  rcases hg with ⟨k₂, _, hg₂⟩
  exact ⟨max k₁ k₂ + 1, by omega,
    Pebble.append_succ (Pebble.mono_le (le_max_left _ _) hf₁)
      (Pebble.mono_le (le_max_right _ _) hg₂)⟩

theorem IsPolyregular.flatMap_fin {Γ Δ : Type*} [Finite Γ] {n : ℕ}
    {f : Fin n → List Γ → List Δ} (hf : ∀ i, IsPolyregular (f i)) :
    IsPolyregular (fun w => (List.finRange n).flatMap fun i => f i w) := by
  classical
  choose ks _ hfk using hf
  let K := Finset.univ.sup ks
  refine ⟨K + 1, by omega, Pebble.flatMap_fin fun i =>
    Pebble.mono_le (Finset.le_sup (f := ks) (Finset.mem_univ i)) (hfk i)⟩

theorem IsPolyregular.piecewise_regular {Γ Δ : Type*} [Finite Γ]
    {L : Language Γ} [DecidablePred (· ∈ L)] {f g : List Γ → List Δ}
    (hL : L.IsRegular) (hf : IsPolyregular f) (hg : IsPolyregular g) :
    IsPolyregular (fun w => if w ∈ L then f w else g w) := by
  rcases hf with ⟨k₁, _, hf₁⟩
  rcases hg with ⟨k₂, _, hg₂⟩
  exact ⟨max k₁ k₂ + 1, by omega,
    Pebble.piecewise_regular_succ hL (Pebble.mono_le (le_max_left _ _) hf₁)
      (Pebble.mono_le (le_max_right _ _) hg₂)⟩

theorem IsPolyregular.for_lr {Γ Δ : Type*} {g : List (Marked Γ) → List Δ}
    (hg : IsPolyregular g) :
    IsPolyregular (fun w : List Γ => (List.finRange w.length).flatMap fun j => g (markAt w j)) := by
  rcases hg with ⟨k, _, hgk⟩
  exact ⟨k + 1, by omega, Pebble.for_lr hgk⟩

theorem IsPolyregular.for_rl {Γ Δ : Type*} {g : List (Marked Γ) → List Δ}
    (hg : IsPolyregular g) :
    IsPolyregular (fun w : List Γ =>
      (List.finRange w.length).reverse.flatMap fun j => g (markAt w j)) := by
  rcases hg with ⟨k, _, hgk⟩
  exact ⟨k + 1, by omega, Pebble.for_rl hgk⟩

theorem IsPolyregular.for_lr_filter {Γ Δ : Type*} [Finite Γ]
    {L : Language (Marked Γ)} [DecidablePred (· ∈ L)] {g : List (Marked Γ) → List Δ}
    (hL : L.IsRegular) (hg : IsPolyregular g) :
    IsPolyregular (fun w : List Γ =>
      (List.finRange w.length).flatMap fun j => if markAt w j ∈ L then g (markAt w j) else []) :=
  IsPolyregular.for_lr (IsPolyregular.piecewise_regular hL hg IsPolyregular.const_nil)

theorem IsPolyregular.for_rl_filter {Γ Δ : Type*} [Finite Γ]
    {L : Language (Marked Γ)} [DecidablePred (· ∈ L)] {g : List (Marked Γ) → List Δ}
    (hL : L.IsRegular) (hg : IsPolyregular g) :
    IsPolyregular (fun w : List Γ =>
      (List.finRange w.length).reverse.flatMap fun j =>
        if markAt w j ∈ L then g (markAt w j) else []) :=
  IsPolyregular.for_rl (IsPolyregular.piecewise_regular hL hg IsPolyregular.const_nil)

/-- Finite case split over a list of `(L, f)` branches with fallback `dflt`. -/
theorem IsPolyregular.piecewise_list {Γ Δ : Type*} [Finite Γ]
    (cases : List (Language Γ × (List Γ → List Δ)))
    [∀ c : Language Γ × (List Γ → List Δ), DecidablePred (· ∈ c.1)]
    (hL : ∀ c ∈ cases, c.1.IsRegular)
    (hf : ∀ c ∈ cases, IsPolyregular c.2)
    {dflt : List Γ → List Δ} (hdflt : IsPolyregular dflt) :
    IsPolyregular (fun w =>
      match cases.find? (fun c => decide (w ∈ c.1)) with
      | some c => c.2 w
      | none => dflt w) := by
  induction cases with
  | nil => simpa using hdflt
  | cons c cs ih =>
    have h1 := hL c List.mem_cons_self
    have hf1 := hf c List.mem_cons_self
    have hrest := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    have hcomb := IsPolyregular.piecewise_regular h1 hf1 hrest
    convert hcomb using 1
    funext w
    by_cases hw : w ∈ c.1 <;> simp [hw]

/-! ## First-order word-formula combinators and regularity bridge -/

/-- `wfTermEval` agrees with `Term.realize` in `wordStructure w`. -/
theorem wfTermEval_eq_realize {Γ α : Type*} {n : ℕ} (w : List Γ)
    (t : (wordLanguage Γ).Term (α ⊕ Fin n))
    (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfTermEval w t v xs = @Term.realize _ _ (wordStructure w) _ (Sum.elim v xs) t := by
  cases t with
  | func f _ => exact Empty.elim f
  | var x =>
    cases x with
    | inl a => simp [Term.realize]
    | inr i => simp [Term.realize]

/-- `wfEval` agrees with `BoundedFormula.Realize` in `wordStructure w`. -/
theorem wfEval_iff_realize {Γ α : Type*} (w : List Γ) :
    ∀ {n : ℕ} (φ : (wordLanguage Γ).BoundedFormula α n)
      (v : α → Fin w.length) (xs : Fin n → Fin w.length),
      wfEval w φ v xs ↔ @BoundedFormula.Realize _ _ (wordStructure w) _ _ φ v xs
  | _, .falsum, _, _ => by simp only [wfEval_falsum]; rfl
  | _, .equal t₁ t₂, v, xs => by
    simp only [wfEval_equal, wfTermEval_eq_realize]
    rfl
  | _, .rel R ts, v, xs => by
    cases R with
    | lt =>
      change wfEval w (BoundedFormula.rel wordLanguage.ltSymb ts) v xs ↔
        @Structure.RelMap _ _ (wordStructure w) 2 wordLanguage.ltSymb _
      simp only [wfEval_rel_lt, wfTermEval_eq_realize]
      rw [wordStructure.relMap_ltSymb]
    | letter c =>
      change wfEval w (BoundedFormula.rel (wordLanguage.letterSymb c) ts) v xs ↔
        @Structure.RelMap _ _ (wordStructure w) 1 (wordLanguage.letterSymb c) _
      simp only [wfEval_rel_letter, wfTermEval_eq_realize]
      rw [wordStructure.relMap_letterSymb]
  | _, .imp φ ψ, v, xs => by
    simp only [wfEval_imp, wfEval_iff_realize w φ v xs, wfEval_iff_realize w ψ v xs]
    rfl
  | _, .all φ, v, xs => by
    simp only [wfEval_all]
    exact forall_congr' fun a => wfEval_iff_realize w φ v (Fin.snoc xs a)

/-- `wfSat` agrees with `Formula.Realize` in `wordStructure w`. -/
theorem wfSat_iff_realize {Γ α : Type*} (w : List Γ) (φ : (wordLanguage Γ).Formula α)
    (v : α → Fin w.length) :
    wfSat w φ v ↔ @Formula.Realize _ _ (wordStructure w) _ φ v := by
  rw [wfSat_iff_wfEval, wfEval_iff_realize]
  rfl

/-- Every `(wordLanguage Γ).Sentence` defines a regular language. -/
theorem isRegular_wordFO_sentence {Γ : Type*} (φ : (wordLanguage Γ).Sentence) :
    (WordFO.language φ).IsRegular :=
  (WordFO.foDefinable_language φ).isRegular

/-- Predicate atom testing a boolean property `P : Γ → Bool` of the letter at term `t`. -/
noncomputable def wfLetterPred {Γ α : Type*} [Fintype Γ] {n : ℕ} (P : Γ → Bool)
    (t : (wordLanguage Γ).Term (α ⊕ Fin n)) : (wordLanguage Γ).BoundedFormula α n :=
  wfFinDisj (fun c : { c : Γ // P c = true } => wfLetter c.1 t)

@[simp] theorem wfEval_wfLetterPred {Γ α : Type*} [Fintype Γ] {n : ℕ} (w : List Γ) (P : Γ → Bool)
    (t : (wordLanguage Γ).Term (α ⊕ Fin n)) (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfEval w (wfLetterPred P t) v xs ↔ P w[wfTermEval w t v xs] = true := by
  simp only [wfLetterPred, wfEval_wfFinDisj, wfEval_wfLetter, Subtype.exists]
  constructor
  · rintro ⟨c, hc, hwc⟩; rwa [hwc]
  · intro h; exact ⟨w[wfTermEval w t v xs], h, rfl⟩

private def termCast {Γ Γ' α : Type*} {n : ℕ} (t : (wordLanguage Γ).Term (α ⊕ Fin n)) :
    (wordLanguage Γ').Term (α ⊕ Fin n) :=
  Term.var (termVar t)

private theorem wfTermEval_termCast {Γ Γ' α : Type*} {n : ℕ} (π : Γ' → Γ) (w : List Γ')
    (t : (wordLanguage Γ).Term (α ⊕ Fin n))
    (v : α → Fin w.length) (xs : Fin n → Fin w.length) :
    wfTermEval (w.map π) t (fun a => (v a).cast (List.length_map π).symm)
      (fun i => (xs i).cast (List.length_map π).symm) =
      (wfTermEval w (termCast t) v xs).cast (List.length_map π).symm := by
  cases t with
  | func f _ => exact Empty.elim f
  | var x =>
    cases x with
    | inl a => simp [termCast]
    | inr i => simp [termCast]

/-- Pull back a word formula along a letter projection `π : Γ' → Γ`. -/
noncomputable def wfPullback {Γ Γ' α : Type*} [Fintype Γ'] (π : Γ' → Γ) :
    ∀ {n : ℕ}, (wordLanguage Γ).BoundedFormula α n → (wordLanguage Γ').BoundedFormula α n
  | _, .falsum => ⊥
  | _, .equal t₁ t₂ => wfEq (termCast t₁) (termCast t₂)
  | _, .rel .lt ts => wfLt (termCast (ts 0)) (termCast (ts 1))
  | _, .rel (.letter a) ts =>
    let _ := Classical.decEq Γ
    wfFinDisj (fun c : { c : Γ' // π c = a } => wfLetter c.1 (termCast (ts 0)))
  | _, .imp φ ψ => wfPullback π φ ⟹ wfPullback π ψ
  | _, .all φ => ∀' (wfPullback π φ)

theorem wfEval_wfPullback {Γ Γ' α : Type*} [Fintype Γ'] (π : Γ' → Γ) (w : List Γ') :
    ∀ {n : ℕ} (φ : (wordLanguage Γ).BoundedFormula α n)
      (v : α → Fin w.length) (xs : Fin n → Fin w.length),
      wfEval w (wfPullback π φ) v xs ↔
        wfEval (w.map π) φ (fun a => (v a).cast (List.length_map π).symm)
          (fun i => (xs i).cast (List.length_map π).symm)
  | _, .falsum, _, _ => by simp only [wfPullback, wfEval_bot, wfEval_falsum]
  | _, .equal t₁ t₂, v, xs => by
    simp only [wfPullback, wfEval_wfEq, wfEval_equal, wfTermEval_termCast]
    exact ⟨fun h => by rw [h], fun h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  | _, .rel .lt ts, v, xs => by
    simp only [wfPullback, wfEval_wfLt]
    change wfTermEval w (termCast (ts 0)) v xs < wfTermEval w (termCast (ts 1)) v xs ↔
      wfEval (w.map π) (BoundedFormula.rel wordLanguage.ltSymb ts) _ _
    rw [wfEval_rel_lt, wfTermEval_termCast, wfTermEval_termCast]
    rfl
  | _, .rel (.letter a) ts, v, xs => by
    let _ := Classical.decEq Γ
    change wfEval w (wfFinDisj (fun c : { c : Γ' // π c = a } =>
        wfLetter c.1 (termCast (ts 0)))) v xs ↔
      wfEval (w.map π) (BoundedFormula.rel (wordLanguage.letterSymb a) ts) _ _
    simp only [wfEval_wfFinDisj, wfEval_wfLetter, wfEval_rel_letter, wfTermEval_termCast,
      Subtype.exists]
    conv_rhs => rw [Fin.getElem_fin]; simp only [Fin.val_cast, List.getElem_map]
    constructor
    · rintro ⟨c, rfl, hwc⟩; exact congrArg π hwc
    · intro h; exact ⟨w[wfTermEval w (termCast (ts 0)) v xs], h, rfl⟩
  | _, .imp φ ψ, v, xs => by
    simp only [wfPullback, wfEval_imp, wfEval_wfPullback π w φ v xs, wfEval_wfPullback π w ψ v xs]
  | _, .all φ, v, xs => by
    simp only [wfPullback, wfEval_all]
    constructor
    · intro h a
      have ha := h (a.cast (List.length_map π))
      rw [wfEval_wfPullback π w φ] at ha
      have hsnoc : (fun i => Fin.cast (List.length_map π).symm
          (Fin.snoc (α := fun _ => Fin w.length) xs (a.cast (List.length_map π)) i)) =
          Fin.snoc (α := fun _ => Fin (w.map π).length)
            (fun i => (xs i).cast (List.length_map π).symm) a := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rwa [hsnoc] at ha
    · intro h a
      rw [wfEval_wfPullback π w φ]
      have hsnoc : (fun i => Fin.cast (List.length_map π).symm
          (Fin.snoc (α := fun _ => Fin w.length) xs a i)) =
          Fin.snoc (α := fun _ => Fin (w.map π).length)
            (fun i => (xs i).cast (List.length_map π).symm)
            (a.cast (List.length_map π).symm) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hsnoc]
      exact h (a.cast (List.length_map π).symm)

/-- Relativize a bounded formula with no free variables to the interval `[a, b]` (free variables
`0` and `1` of `Fin 2`). -/
def wfRelativizeRange {Γ : Type*} :
    ∀ {n : ℕ}, (wordLanguage Γ).BoundedFormula Empty n → (wordLanguage Γ).BoundedFormula (Fin 2) n
  | _, .falsum => ⊥
  | _, .equal t₁ t₂ =>
    wfEq (t₁.relabel (Sum.map Empty.elim id)) (t₂.relabel (Sum.map Empty.elim id))
  | _, .rel R ts => BoundedFormula.rel R (fun i => (ts i).relabel (Sum.map Empty.elim id))
  | _, .imp φ ψ => wfRelativizeRange φ ⟹ wfRelativizeRange ψ
  | n, .all φ =>
    ∀' ((wfLe (wfVar 0) (wfBVar (Fin.last n)) ⊓ wfLe (wfBVar (Fin.last n)) (wfVar 1)) ⟹
      wfRelativizeRange φ)

theorem wfEval_wfRelativizeRange {Γ : Type*} (w : List Γ) {a b : Fin w.length} (hab : a ≤ b) :
    ∀ {n : ℕ} (φ : (wordLanguage Γ).BoundedFormula Empty n)
      (xs : Fin n → Fin ((w.drop a.1).take (b.1 + 1 - a.1)).length),
      let sub := (w.drop a.1).take (b.1 + 1 - a.1)
      let liftIdx : Fin sub.length → Fin w.length := fun i =>
        ⟨a.1 + i.1, by
          have hi : i.1 < sub.length := i.2
          have hlen : sub.length = b.1 + 1 - a.1 := by
            rw [List.length_take, List.length_drop, Nat.min_eq_left]; omega
          omega⟩
      wfEval w (wfRelativizeRange φ) (fun i => if i = 0 then a else b) (liftIdx ∘ xs) ↔
        wfEval sub φ Empty.elim xs := by
  intro n φ xs sub liftIdx
  have hsub_len : sub.length = b.1 + 1 - a.1 := by
    dsimp only [sub]
    rw [List.length_take, List.length_drop, Nat.min_eq_left]
    omega
  have ht : ∀ {m : ℕ} (v : Fin 2 → Fin w.length) (ys : Fin m → Fin sub.length)
      (t : (wordLanguage Γ).Term (Empty ⊕ Fin m)),
      wfTermEval w (t.relabel (Sum.map Empty.elim id)) v (liftIdx ∘ ys) =
        liftIdx (wfTermEval sub t Empty.elim ys) := by
    intro m v ys t
    cases t with
    | func f _ => exact Empty.elim f
    | var x =>
      cases x with
      | inl e => exact Empty.elim e
      | inr i =>
        simp only [Term.relabel, Sum.map_inr, id_eq, wfTermEval_var_inr, Function.comp_apply]
  revert xs
  induction φ with
  | falsum =>
    intro _
    simp only [wfRelativizeRange, wfEval_bot, wfEval_falsum]
  | equal t₁ t₂ =>
    intro ys
    simp only [wfRelativizeRange, wfEval_wfEq, wfEval_equal]
    rw [ht _ ys t₁, ht _ ys t₂]
    exact ⟨fun h => Fin.ext (by have := congrArg Fin.val h; dsimp only [liftIdx] at this; omega),
      fun h => by rw [h]⟩
  | rel R ts =>
    intro ys
    cases R with
    | lt =>
      change wfEval w (BoundedFormula.rel wordLanguage.ltSymb _) _ _ ↔
        wfEval sub (BoundedFormula.rel wordLanguage.ltSymb ts) _ _
      simp only [wfEval_rel_lt]
      rw [ht _ ys (ts 0), ht _ ys (ts 1)]
      exact ⟨fun h => Fin.mk_lt_mk.2 (by have : a.1 + _ < a.1 + _ := h; omega),
        fun h => Fin.mk_lt_mk.2 (by have : (wfTermEval sub (ts 0) Empty.elim ys).1 <
          (wfTermEval sub (ts 1) Empty.elim ys).1 := h; omega)⟩
    | letter c =>
      change wfEval w (BoundedFormula.rel (wordLanguage.letterSymb c) _) _ _ ↔
        wfEval sub (BoundedFormula.rel (wordLanguage.letterSymb c) ts) _ _
      simp only [wfEval_rel_letter, ht _ ys (ts 0)]
      simp only [sub, liftIdx, Fin.getElem_fin, List.getElem_take, List.getElem_drop]
  | imp φ ψ ih1 ih2 =>
    intro ys
    simp only [wfRelativizeRange, wfEval_imp, ih1 ys, ih2 ys]
  | all φ ih =>
    intro ys
    simp only [wfRelativizeRange, wfEval_all, wfEval_imp, wfEval_inf, wfEval_wfLe,
      wfTermEval_wfVar, wfTermEval_wfBVar, Fin.snoc_last]
    constructor
    · intro h z
      have hz2 := z.2
      have habv : a.1 ≤ b.1 := hab
      have hz := h (liftIdx z) ⟨by simp [liftIdx, Fin.le_def], by
        simp only [liftIdx, Fin.le_def, one_ne_zero, ↓reduceIte]; omega⟩
      have hsnoc : Fin.snoc (liftIdx ∘ ys) (liftIdx z) = liftIdx ∘ Fin.snoc ys z := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hsnoc] at hz
      exact (ih (Fin.snoc ys z)).1 hz
    · intro h z ⟨hlo, hhi⟩
      have hlo' : a.1 ≤ z.1 := by simpa using hlo
      have hhi' : z.1 ≤ b.1 := by simpa using hhi
      let z' : Fin sub.length := ⟨z.1 - a.1, by omega⟩
      have hz_eq : liftIdx z' = z := Fin.ext (by simp [liftIdx, z']; omega)
      have hsnoc : Fin.snoc (liftIdx ∘ ys) z = liftIdx ∘ Fin.snoc ys z' := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [hz_eq]
        · simp
      rw [hsnoc]
      exact (ih (Fin.snoc ys z')).2 (h z')

/-- Any language defined by a first-order sentence over `wordLanguage Γ` is regular. -/
theorem isRegular_of_wfSat_sentence {Γ : Type*} {L : Language Γ}
    (φ : (wordLanguage Γ).Sentence) (h : ∀ w, w ∈ L ↔ wfSat w φ Empty.elim) :
    L.IsRegular := by
  have heq : L = WordFO.language φ := by
    ext w
    rw [h w, wfSat_iff_realize]
    change (@BoundedFormula.Realize _ _ (wordStructure w) _ _ φ Empty.elim Fin.elim0) ↔
      @BoundedFormula.Realize _ _ (wordStructure w) _ _ φ default default
    rw [Subsingleton.elim (default : Empty → Fin w.length) Empty.elim,
      Subsingleton.elim (default : Fin 0 → Fin w.length) Fin.elim0]
  rw [heq]
  exact isRegular_wordFO_sentence φ

/-- Any unary first-order property `ψ(x)` defines a regular language on `Marked Γ` matching
`markAt w j` iff `wfEval w ψ Empty.elim (fun _ => j)`. -/
theorem isRegular_markAt_of_fo {Γ : Type*} [Finite Γ]
    (ψ : (wordLanguage Γ).BoundedFormula Empty 1) :
    Language.IsRegular { u : List (Marked Γ) |
      ∃ j : Fin u.length, u[j].isRight = true ∧
        wfEval (unmark u) ψ Empty.elim (fun _ => j.cast (by simp [unmark])) } := by
  have _ := Fintype.ofFinite Γ
  let φ : (wordLanguage (Marked Γ)).Sentence :=
    ∃' (wfLetterPred Sum.isRight (wfBVar 0) ⊓ wfPullback (Sum.elim id id) ψ)
  refine isRegular_of_wfSat_sentence φ fun u => ?_
  rw [wfSat_iff_wfEval]
  change (∃ j : Fin u.length, u[j].isRight = true ∧ _) ↔ wfEval u φ Empty.elim Fin.elim0
  simp only [φ, wfEval_ex, wfEval_inf, wfEval_wfLetterPred, wfTermEval_wfBVar]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  rw [wfEval_wfPullback (Sum.elim id id) u ψ]
  have h1 : (fun a : Empty => (Empty.elim a : Fin u.length).cast
      (List.length_map (Sum.elim id id)).symm) = Empty.elim :=
    funext fun a => Empty.elim a
  have h2 : (fun i : Fin 1 => Fin.cast (List.length_map (Sum.elim id id)).symm
      (Fin.snoc (α := fun _ => Fin u.length) Fin.elim0 j i)) =
      (fun _ : Fin 1 => j.cast (by simp)) := by
    funext i; fin_cases i
    exact Fin.ext rfl
  change wfEval (u.map (Sum.elim id id)) ψ _ _ ↔ _
  rw [h1, h2]
  rfl

/-! ## Multi-factor Ehrenfeucht–Fraïssé glueing and idempotent power invariance -/

/-- Any positive concatenation of words in the same idempotent class of `wordCon Γ n` has the same
`wordCon Γ n` class. -/
theorem wordCon_idempotent_concat {Γ : Type*} (n : ℕ) (e : (wordCon Γ n).Quotient)
    (hidem : e * e = e) :
    ∀ (l : List (List Γ)), l ≠ [] →
      (∀ w ∈ l, (wordCon Γ n).mk' (FreeMonoid.ofList w) = e) →
      (wordCon Γ n).mk' (FreeMonoid.ofList l.flatten) = e := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons w ws ih =>
    intro _ hall
    have hw : (wordCon Γ n).mk' (FreeMonoid.ofList w) = e := hall w List.mem_cons_self
    cases ws with
    | nil => simpa using hw
    | cons w' ws' =>
      have hrest := ih (List.cons_ne_nil _ _) (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      have hcat : FreeMonoid.ofList (w :: w' :: ws').flatten =
          FreeMonoid.ofList w * FreeMonoid.ofList (w' :: ws').flatten := rfl
      rw [hcat, map_mul, hw, hrest, hidem]

/-- Two words with equal image in `(wordCon Γ n).Quotient` are `n`-round EF equivalent. -/
theorem wordDuplicatorWins_of_wordCon_mk_eq {Γ : Type*} {n : ℕ} {u v : List Γ}
    (h : (wordCon Γ n).mk' (FreeMonoid.ofList u) = (wordCon Γ n).mk' (FreeMonoid.ofList v)) :
    WordDuplicatorWins n u v Fin.elim0 Fin.elim0 :=
  wordCon_iff.1 ((Con.eq (wordCon Γ n)).1 h)

/-- Glue `WordDuplicatorWins` across a list of matched factor pairs with no pebbles. -/
theorem wordDuplicatorWins_flatten_elim0 {Γ : Type*} (n : ℕ) :
    ∀ (pairs : List (List Γ × List Γ)),
      (∀ p ∈ pairs, WordDuplicatorWins n p.1 p.2 Fin.elim0 Fin.elim0) →
      WordDuplicatorWins n (pairs.map Prod.fst).flatten (pairs.map Prod.snd).flatten
        Fin.elim0 Fin.elim0
  | [], _ => WordDuplicatorWins.refl n [] Fin.elim0
  | p :: ps, hall =>
    WordDuplicatorWins.append_elim0 (hall p List.mem_cons_self)
      (wordDuplicatorWins_flatten_elim0 n ps fun q hq => hall q (List.mem_cons_of_mem _ hq))

private theorem sum_finRange_eq {m : ℕ} (f : Fin m → ℕ) {a b : ℕ} (hab : a = b)
    (ha : a ≤ m) (hb : b ≤ m) :
    ((List.finRange a).map fun j => f ⟨j.1, by omega⟩).sum =
      ((List.finRange b).map fun j => f ⟨j.1, by omega⟩).sum := by
  subst hab; rfl

private theorem sum_finRange_succ {m : ℕ} (f : Fin (m + 1) → ℕ) (k : ℕ) (hk : k ≤ m) :
    ((List.finRange (k + 1)).map fun j => f ⟨j.1, by omega⟩).sum =
      f 0 + ((List.finRange k).map fun j => f ⟨j.1 + 1, by omega⟩).sum := by
  rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
  rfl

private theorem depFn_val_eq {α : Type*} {k : α → ℕ} {L : α → ℕ}
    (f : ∀ a, Fin (k a) → Fin (L a)) {a b : α} (hab : a = b) (j : Fin (k a)) :
    (f a j).1 = (f b (j.cast (congrArg k hab))).1 := by
  subst hab; rfl

/-- Glue `WordDuplicatorWins` across an arbitrary list of matched factors carrying pebbles. -/
theorem wordDuplicatorWins_list_append {Γ : Type*} (n : ℕ) :
    ∀ (m : ℕ) (u v : Fin m → List Γ) (ks : Fin m → ℕ)
      (as : ∀ i, Fin (ks i) → Fin (u i).length)
      (bs : ∀ i, Fin (ks i) → Fin (v i).length)
      {K : ℕ} (loc : Fin K → Σ i : Fin m, Fin (ks i))
      (A : Fin K → Fin ((List.ofFn u).flatten).length)
      (B : Fin K → Fin ((List.ofFn v).flatten).length),
      (∀ i, WordDuplicatorWins n (u i) (v i) (as i) (bs i)) →
      (∀ p : Fin K, (A p).1 =
        ((List.finRange (loc p).1.1).map fun j => (u ⟨j.1, by omega⟩).length).sum +
          (as (loc p).1 (loc p).2).1) →
      (∀ p : Fin K, (B p).1 =
        ((List.finRange (loc p).1.1).map fun j => (v ⟨j.1, by omega⟩).length).sum +
          (bs (loc p).1 (loc p).2).1) →
      WordDuplicatorWins n (List.ofFn u).flatten (List.ofFn v).flatten A B
  | 0, u, v, ks, as, bs, K, loc, A, B, _, _, _ => by
    have hK : K = 0 := by
      by_contra h
      exact (loc ⟨0, Nat.pos_of_ne_zero h⟩).1.elim0
    subst hK
    have hA : A = Fin.elim0 := funext fun x => x.elim0
    have hB : B = Fin.elim0 := funext fun x => x.elim0
    rw [hA, hB]
    exact WordDuplicatorWins.refl n [] Fin.elim0
  | m + 1, u, v, ks, as, bs, K, loc, A, B, hwin, hA, hB => by
    let u0 := u 0
    let v0 := v 0
    let uRest : Fin m → List Γ := fun i => u i.succ
    let vRest : Fin m → List Γ := fun i => v i.succ
    let ksRest : Fin m → ℕ := fun i => ks i.succ
    let asRest : ∀ i, Fin (ksRest i) → Fin (uRest i).length := fun i => as i.succ
    let bsRest : ∀ i, Fin (ksRest i) → Fin (vRest i).length := fun i => bs i.succ
    let restIdx : List (Fin K) := (List.finRange K).filter fun p => decide ((loc p).1 ≠ 0)
    let locRest : Fin restIdx.length → Σ i : Fin m, Fin (ksRest i) := fun q =>
      let p := restIdx[q]
      have hp : (loc p).1 ≠ 0 :=
        of_decide_eq_true (List.mem_filter.1 (List.getElem_mem q.2)).2
      ⟨(loc p).1.pred hp, (loc p).2.cast (by simp [ksRest, Fin.succ_pred])⟩
    have hflat_u : (List.ofFn u).flatten = u0 ++ (List.ofFn uRest).flatten := by
      simp [List.ofFn_succ, u0, uRest]
    have hflat_v : (List.ofFn v).flatten = v0 ++ (List.ofFn vRest).flatten := by
      simp [List.ofFn_succ, v0, vRest]
    have hsum_nz : ∀ (f : Fin (m + 1) → ℕ) (i : Fin (m + 1)) (hi : i ≠ 0),
        ((List.finRange i.1).map fun j => f ⟨j.1, by omega⟩).sum =
          f 0 + ((List.finRange (i.pred hi).1).map fun j => f ⟨j.1 + 1, by omega⟩).sum := by
      intro f i hi
      have hpred_val : i.1 = (i.pred hi).1 + 1 :=
        (congrArg Fin.val (Fin.succ_pred i hi)).symm
      rw [sum_finRange_eq f hpred_val (by omega) (by omega)]
      exact sum_finRange_succ f (i.pred hi).1 (by omega)
    have hu0 : u0.length = (u 0).length := rfl
    have hv0 : v0.length = (v 0).length := rfl
    let ARest : Fin restIdx.length → Fin ((List.ofFn uRest).flatten).length := fun q =>
      let p := restIdx[q]
      have hp : (loc p).1 ≠ 0 :=
        of_decide_eq_true (List.mem_filter.1 (List.getElem_mem q.2)).2
      ⟨(A p).1 - u0.length, by
        have hAp : (A p).1 < u0.length + (List.ofFn uRest).flatten.length := by
          have h := (A p).2; rw [← List.length_append, ← hflat_u]; exact h
        have hval := hA p
        have hs := hsum_nz (fun i => (u i).length) (loc p).1 hp
        omega⟩
    let BRest : Fin restIdx.length → Fin ((List.ofFn vRest).flatten).length := fun q =>
      let p := restIdx[q]
      have hp : (loc p).1 ≠ 0 :=
        of_decide_eq_true (List.mem_filter.1 (List.getElem_mem q.2)).2
      ⟨(B p).1 - v0.length, by
        have hBp : (B p).1 < v0.length + (List.ofFn vRest).flatten.length := by
          have h := (B p).2; rw [← List.length_append, ← hflat_v]; exact h
        have hval := hB p
        have hs := hsum_nz (fun i => (v i).length) (loc p).1 hp
        omega⟩
    have hwinRest : WordDuplicatorWins n (List.ofFn uRest).flatten (List.ofFn vRest).flatten
        ARest BRest := by
      refine wordDuplicatorWins_list_append n m uRest vRest ksRest asRest bsRest locRest
        ARest BRest (fun i => hwin i.succ) (fun q => ?_) (fun q => ?_)
      · let p := restIdx[q]
        have hp : (loc p).1 ≠ 0 :=
          of_decide_eq_true (List.mem_filter.1 (List.getElem_mem q.2)).2
        have hval := hA p
        have hs := hsum_nz (fun i => (u i).length) (loc p).1 hp
        have has_eq : (asRest (locRest q).1 (locRest q).2).1 = (as (loc p).1 (loc p).2).1 :=
          (depFn_val_eq (L := fun i => (u i).length) as (Fin.succ_pred (loc p).1 hp).symm
            (loc p).2).symm
        have hsum_eq : ((List.finRange (locRest q).1.1).map
            fun j => (uRest ⟨j.1, by omega⟩).length).sum =
            ((List.finRange ((loc p).1.pred hp).1).map
              fun j => (u ⟨j.1 + 1, by omega⟩).length).sum := rfl
        change (A p).1 - u0.length = _
        rw [hval, hs, has_eq, hsum_eq]
        omega
      · let p := restIdx[q]
        have hp : (loc p).1 ≠ 0 :=
          of_decide_eq_true (List.mem_filter.1 (List.getElem_mem q.2)).2
        have hval := hB p
        have hs := hsum_nz (fun i => (v i).length) (loc p).1 hp
        have hbs_eq : (bsRest (locRest q).1 (locRest q).2).1 = (bs (loc p).1 (loc p).2).1 :=
          (depFn_val_eq (L := fun i => (v i).length) bs (Fin.succ_pred (loc p).1 hp).symm
            (loc p).2).symm
        have hsum_eq : ((List.finRange (locRest q).1.1).map
            fun j => (vRest ⟨j.1, by omega⟩).length).sum =
            ((List.finRange ((loc p).1.pred hp).1).map
              fun j => (v ⟨j.1 + 1, by omega⟩).length).sum := rfl
        change (B p).1 - v0.length = _
        rw [hval, hs, hbs_eq, hsum_eq]
        omega
    let σ : Fin K → Fin (ks 0) ⊕ Fin restIdx.length := fun p =>
      if h0 : (loc p).1 = 0 then
        .inl ((loc p).2.cast (by rw [h0]))
      else
        have hmem : p ∈ restIdx :=
          List.mem_filter.2 ⟨List.mem_finRange p, decide_eq_true h0⟩
        .inr ⟨restIdx.idxOf p, List.idxOf_lt_length_iff.2 hmem⟩
    have hcomb := WordDuplicatorWins.append n (a₁ := as 0) (b₁ := bs 0) (a₂ := ARest) (b₂ := BRest)
      σ (A := fun p => (A p).cast (by rw [hflat_u]))
      (B := fun p => (B p).cast (by rw [hflat_v]))
      (fun p => by
        apply Fin.ext
        by_cases h0 : (loc p).1 = 0
        · simp only [σ, h0, ↓reduceDIte, Sum.map_inl, List.val_appendIndexEquiv_inl, Fin.val_cast]
          have hval := hA p
          have h0val : (loc p).1.1 = 0 := by simp [h0]
          rw [hval, sum_finRange_eq (fun i => (u i).length) h0val (by omega) (by omega)]
          simp only [List.finRange_zero, List.map_nil, List.sum_nil, zero_add]
          exact depFn_val_eq (L := fun i => (u i).length) as h0 (loc p).2
        · simp only [σ, h0, ↓reduceDIte, Sum.map_inr, List.val_appendIndexEquiv_inr, Fin.val_cast]
          have hmem : p ∈ restIdx :=
            List.mem_filter.2 ⟨List.mem_finRange p, decide_eq_true h0⟩
          have hget : restIdx[restIdx.idxOf p]'(List.idxOf_lt_length_iff.2 hmem) = p :=
            List.getElem_idxOf (List.idxOf_lt_length_iff.2 hmem)
          have hval := hA p
          have hs := hsum_nz (fun i => (u i).length) (loc p).1 h0
          change (A p).1 = u0.length +
            ((A (restIdx[restIdx.idxOf p]'(List.idxOf_lt_length_iff.2 hmem))).1 - u0.length)
          rw [hget]
          omega)
      (fun p => by
        apply Fin.ext
        by_cases h0 : (loc p).1 = 0
        · simp only [σ, h0, ↓reduceDIte, Sum.map_inl, List.val_appendIndexEquiv_inl, Fin.val_cast]
          have hval := hB p
          have h0val : (loc p).1.1 = 0 := by simp [h0]
          rw [hval, sum_finRange_eq (fun i => (v i).length) h0val (by omega) (by omega)]
          simp only [List.finRange_zero, List.map_nil, List.sum_nil, zero_add]
          exact depFn_val_eq (L := fun i => (v i).length) bs h0 (loc p).2
        · simp only [σ, h0, ↓reduceDIte, Sum.map_inr, List.val_appendIndexEquiv_inr, Fin.val_cast]
          have hmem : p ∈ restIdx :=
            List.mem_filter.2 ⟨List.mem_finRange p, decide_eq_true h0⟩
          have hget : restIdx[restIdx.idxOf p]'(List.idxOf_lt_length_iff.2 hmem) = p :=
            List.getElem_idxOf (List.idxOf_lt_length_iff.2 hmem)
          have hval := hB p
          have hs := hsum_nz (fun i => (v i).length) (loc p).1 h0
          change (B p).1 = v0.length +
            ((B (restIdx[restIdx.idxOf p]'(List.idxOf_lt_length_iff.2 hmem))).1 - v0.length)
          rw [hget]
          omega)
      (hwin 0) hwinRest
    exact ((WordDuplicatorWins.of_eq hflat_u n A).trans hcomb).trans
      (WordDuplicatorWins.of_eq hflat_v n B).symm

end Papers.arxiv_2301_09234
