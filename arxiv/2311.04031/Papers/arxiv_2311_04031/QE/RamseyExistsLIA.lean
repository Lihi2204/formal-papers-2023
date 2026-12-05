module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Moses Ganardi, Anthony
   W. Lin, Georg Zetzsche, "Ramsey Quantifiers in Linear Arithmetics", arXiv:2311.04031,
   https://arxiv.org/abs/2311.04031. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04031.QE.PresburgerQE
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eliminating Existential Quantifiers under Ramsey in Presburger Arithmetic

This module formalizes the Presburger portion of Section 3 (`sec:qe`, `main.tex:864-968`):

* **Lemma `lem:qe-simple`** (`main.tex:890-898`): eliminating a single existential variable `w`
  under a Ramsey quantifier for `w`-simple Presburger formulas.
* **Lemma `lem:qe-presburger-single`** (`main.tex:874-882`): eliminating a single existential
  variable `w` for arbitrary existential (and first-order) Presburger formulas via Cooper QE and
  `w`-simplification (`PresburgerQE.simplifyVar`).
* **Theorem `thm:qe-presburger`** (`main.tex:866-871`): eliminating an arbitrary block `∃ w`
  of existential variables under a Ramsey quantifier in Presburger arithmetic.

It also exports general linear-decomposition helpers (`LinExpr.xPart`, `LinExpr.yPart`,
`LinExpr.zPart`, `LinExpr.eval_extend4_one`) and positive-formula monotonicity helpers reused in
`QE/RamseyExistsLRA.lean` and the main Ramsey elimination modules.

## Main definitions

* `Papers.arxiv_2311_04031.LinExpr.xPart`, `yPart`, `zPart`: linear coordinate projections for
  4-block valuations `extend4 x y z w`.
* `Papers.arxiv_2311_04031.IsSimpleVar`: `w`-simple Presburger formulas (`main.tex:885-889`).

## Main results

* `Papers.arxiv_2311_04031.ramsey_exists_presburger_simple`: **Lemma `lem:qe-simple`**.
* `Papers.arxiv_2311_04031.ramsey_exists_presburger_single`: **Lemma `lem:qe-presburger-single`**.
* `Papers.arxiv_2311_04031.ramsey_exists_presburger`: **Theorem `thm:qe-presburger`**.
* `Papers.arxiv_2311_04031.ramsey_exists_presburger_ex`: specialization to `RamseyLinInput`.
-/

public section

namespace Papers.arxiv_2311_04031

/-! ### Reusable Linear Decomposition Helpers for `extend4` -/

namespace LinExpr

/-- Linear combination of the `x`-variables `0 .. d - 1` in `e`. -/
@[expose] def xPart {R : Type*} [CommRing R] (d : ℕ) (e : LinExpr) (x : Fin d → R) : R :=
  ∑ i : Fin d, (e.coeff i.val : R) * x i

/-- Linear combination of the `y`-variables `d .. 2 * d - 1` in `e`. -/
@[expose] def yPart {R : Type*} [CommRing R] (d : ℕ) (e : LinExpr) (y : Fin d → R) : R :=
  ∑ i : Fin d, (e.coeff (d + i.val) : R) * y i

/-- Constant plus linear combination of the `z`-variables `2 * d .. 2 * d + m - 1` in `e`. -/
@[expose] def zPart {R : Type*} [CommRing R] (d m : ℕ) (e : LinExpr) (z : Fin m → R) : R :=
  (e.const : R) + ∑ i : Fin m, (e.coeff (2 * d + i.val) : R) * z i

/-- Evaluating `e` on a finite valuation `extendFin x` splits into `const` plus the sum over
`Fin n`. -/
theorem eval_extendFin {R : Type*} [CommRing R] {n : ℕ} (e : LinExpr) (x : Fin n → R) :
    e.eval (extendFin x) = (e.const : R) + ∑ i : Fin n, (e.coeff i.val : R) * x i := by
  simp only [LinExpr.eval_eq_const_add_sum]
  congr 1
  have hsplit := LinExpr.eval_eq_const_add_filter (extendFin x) e (fun p => decide (p.2 < n))
  have hzero : ((e.terms.filter fun p => !decide (p.2 < n)).map
      fun q => (q.1 : R) * extendFin x q.2).sum = 0 := by
    have h0 : ∀ l : List (ℤ × ℕ), (∀ p ∈ l, n ≤ p.2) →
        (l.map fun q => (q.1 : R) * extendFin x q.2).sum = 0 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons p rest ih =>
        simp only [List.map_cons, List.sum_cons,
          extendFin_of_ge x (hl p (by simp)), mul_zero, zero_add]
        exact ih fun q hq => hl q (by simp [hq])
    apply h0
    intro p hp
    simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hp
    exact hp.2
  have hfilt_eq : LinExpr.eval (extendFin x) ⟨0, e.terms.filter fun p => decide (p.2 < n)⟩ =
      ∑ j : Fin n, (e.coeff j.val : R) * x j := by
    have hsub := LinExpr.eval_eq_const_add_sum_fin (extendFin x)
      ⟨0, e.terms.filter fun p => decide (p.2 < n)⟩
      (fun p hp => (decide_eq_true_eq.mp (List.mem_filter.mp hp).2))
    simp only [Int.cast_zero, zero_add, extendFin_of_lt _ (Fin.isLt _)] at hsub
    rw [hsub]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    simp only [LinExpr.coeff_eq_sum_filter]
    have hff : (e.terms.filter fun p => decide (p.2 < n)).filter (fun p => p.2 == j.val) =
        e.terms.filter (fun p => p.2 == j.val) := by
      rw [List.filter_filter]
      refine List.filter_congr fun p _ => ?_
      by_cases hp : p.2 = j.val
      · simp [hp, j.isLt]
      · simp [hp]
    rw [hff]
  simp only [LinExpr.eval_eq_const_add_sum, Int.cast_zero, zero_add] at hsplit hfilt_eq
  rw [hzero, add_zero] at hsplit
  rw [← hfilt_eq]
  exact add_left_cancel hsplit

/-- Decomposition of `e.eval (extend4 x y z (fun _ : Fin 1 => w))` into `x`-, `y`-, `z`-, and
`w`-parts (requires no variable bound on `e` because `extend4` vanishes above `2 * d + m`). -/
theorem eval_extend4_one {R : Type*} [CommRing R] {d m : ℕ}
    (e : LinExpr) (x y : Fin d → R) (z : Fin m → R) (w : R) :
    e.eval (extend4 x y z (fun _ : Fin 1 => w)) =
      e.xPart d x + e.yPart d y + e.zPart d m z + (e.coeff (2 * d + m) : R) * w := by
  let v : Fin ((d + d) + m + 1) → R := fun k => extend4 x y z (fun _ : Fin 1 => w) k.val
  have hv : extend4 x y z (fun _ : Fin 1 => w) = extendFin v := by
    funext i
    by_cases hi : i < (d + d) + m + 1
    · simp [hi, v]
    · rw [extendFin_of_ge v (Nat.not_lt.mp hi), extend4_ge _ _ _ _ (by omega)]
  rw [hv, eval_extendFin]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_add, Fin.sum_univ_add]
  have hx : ∑ i : Fin d, (e.coeff i.val : R) *
      v ((Fin.castAdd d i).castAdd m).castSucc = e.xPart d x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [v]
  have hy : ∑ i : Fin d, (e.coeff (d + i.val) : R) *
      v ((Fin.natAdd d i).castAdd m).castSucc = e.yPart d y := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hidx : ((Fin.natAdd d i).castAdd m).castSucc.val = d + i.val := by
      simp [Fin.val_castSucc, Fin.val_castAdd, add_comm]
    simp only [v, hidx, extend4_y _ _ _ _ i.isLt]
  have hz : ∑ i : Fin m, (e.coeff ((d + d) + i.val) : R) *
      v (Fin.natAdd (d + d) i).castSucc =
      ∑ i : Fin m, (e.coeff (2 * d + i.val) : R) * z i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2d : d + d = 2 * d := by omega
    simp [v, h2d, extend4_z _ _ _ _ i.isLt]
  have hw : (e.coeff ((d + d) + m) : R) * v (Fin.last ((d + d) + m)) =
      (e.coeff (2 * d + m) : R) * w := by
    have h2d : d + d = 2 * d := by omega
    have hvlast : v (Fin.last ((d + d) + m)) = w := by
      have h0 : 2 * d + m + 0 = 2 * d + m := by omega
      simp only [v, Fin.val_last, h2d]
      conv_lhs => rw [← h0]
      rw [extend4_w _ _ _ _ (by omega : 0 < 1)]
    rw [hvlast, h2d]
  simp only [Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd, Fin.val_last] at hx hy hz ⊢
  rw [hx, hy, hz, hw]
  simp only [zPart]
  ring

/-- Substitute a linear expression `t` for every variable using a map `σ : ℕ → LinExpr`. -/
@[expose] def substMap (σ : ℕ → LinExpr) (e : LinExpr) : LinExpr :=
  ⟨e.const, e.terms.flatMap fun p => ((σ p.2).smul p.1).terms⟩

/-- Constant plus `substMap` evaluated correctly when `σ` has zero constants (or general
`LinExpr.substAll` including constants). -/
@[expose] def substAll (σ : ℕ → LinExpr) (e : LinExpr) : LinExpr :=
  e.terms.foldl (fun acc p => acc.add ((σ p.2).smul p.1)) (.ofConst e.const)

/-- Evaluation of `LinExpr.substAll`. -/
theorem eval_substAll {R : Type*} [CommRing R] (val : ℕ → R) (σ : ℕ → LinExpr) (e : LinExpr) :
    (e.substAll σ).eval val = e.eval (fun v => (σ v).eval val) := by
  have hfold : ∀ (l : List (ℤ × ℕ)) (acc : LinExpr),
      (l.foldl (fun a p => a.add ((σ p.2).smul p.1)) acc).eval val =
        acc.eval val + (l.map fun p => (p.1 : R) * (σ p.2).eval val).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons p rest ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, LinExpr.eval_add,
        LinExpr.eval_smul]
      ring
  rw [substAll, hfold, eval_ofConst, eval]

end LinExpr

/-- Updating `extend4 x y z (fun _ : Fin 1 => w)` at index `2 * d + m` replaces `w`. -/
theorem update_extend4_one {R : Type*} [Zero R] {d m : ℕ}
    (x y : Fin d → R) (z : Fin m → R) (w w' : R) :
    Function.update (extend4 x y z (fun _ : Fin 1 => w)) (2 * d + m) w' =
      extend4 x y z (fun _ : Fin 1 => w') := by
  funext i
  by_cases hi : i = 2 * d + m
  · subst hi
    rw [Function.update_self]
    have h0 : 2 * d + m + 0 = 2 * d + m := by omega
    conv_rhs => rw [← h0]
    rw [extend4_w _ _ _ _ (by omega : 0 < 1)]
  · rw [Function.update_of_ne hi]
    by_cases h1 : i < d
    · simp [h1]
    · by_cases h2 : i < 2 * d
      · rw [extend4_of_y _ _ _ _ (by omega) (by omega), extend4_of_y _ _ _ _ (by omega) (by omega)]
      · by_cases h3 : i < 2 * d + m
        · rw [extend4_of_z _ _ _ _ (by omega) (by omega),
            extend4_of_z _ _ _ _ (by omega) (by omega)]
        · rw [extend4_ge _ _ _ _ (by omega), extend4_ge _ _ _ _ (by omega)]

/-! ### First-Order Substitution and Quantifier Block Helpers -/

/-- Substitute linear expressions `σ : ℕ → LinExpr` into a `LinAtom`. -/
@[expose] def LinAtom.substAll (σ : ℕ → LinExpr) : LinAtom → LinAtom
  | .lt e => .lt (e.substAll σ)
  | .eq e => .eq (e.substAll σ)

@[simp]
theorem LinAtom.eval_substAll {R : Type*} [CommRing R] [LT R]
    (val : ℕ → R) (σ : ℕ → LinExpr) (a : LinAtom) :
    (a.substAll σ).eval val ↔ a.eval (fun v => (σ v).eval val) := by
  cases a <;> simp [substAll, eval, LinExpr.eval_substAll]

/-- Substitute linear expressions `σ : ℕ → LinExpr` into a `LIAModAtom`. -/
@[expose] def LIAModAtom.substAll (σ : ℕ → LinExpr) : LIAModAtom → LIAModAtom
  | .lt e => .lt (e.substAll σ)
  | .eq e => .eq (e.substAll σ)
  | .dvd m e => .dvd m (e.substAll σ)

@[simp]
theorem LIAModAtom.eval_substAll (val : ℕ → ℤ) (σ : ℕ → LinExpr) (a : LIAModAtom) :
    (a.substAll σ).eval val ↔ a.eval (fun v => (σ v).eval val) := by
  cases a <;> simp [substAll, eval, LinExpr.eval_substAll]

/-- Wrap `n` existential quantifiers at variables `start, start + 1, ..., start + n - 1`. -/
@[expose] def FOFormula.exRange {α : Type} (start : ℕ) : ℕ → FOFormula α → FOFormula α
  | 0, φ => φ
  | n + 1, φ => .ex (start + n) (exRange start n φ)

/-- Semantics of `FOFormula.exRange`. -/
theorem FOFormula.eval_exRange {α : Type} {D : Type*} (evalAtom : (ℕ → D) → α → Prop)
    (start n : ℕ) (φ : FOFormula α) (val : ℕ → D) :
    (FOFormula.exRange start n φ).eval evalAtom val ↔
      ∃ u : Fin n → D, φ.eval evalAtom
        (fun i => if h : start ≤ i ∧ i < start + n then u ⟨i - start, by omega⟩ else val i) := by
  induction n generalizing val with
  | zero =>
    simp only [exRange]
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      convert h using 1
      funext i
      split_ifs <;> first | rfl | omega
    · rintro ⟨_, h⟩
      convert h using 1
      funext i
      split_ifs <;> first | rfl | omega
  | succ k ih =>
    simp only [exRange, FOFormula.eval_ex, ih]
    constructor
    · rintro ⟨a, u, hu⟩
      refine ⟨Fin.snoc u a, ?_⟩
      convert hu using 1
      funext i
      split_ifs with h2 h1 h1'
      · have hidx : (⟨i - start, by omega⟩ : Fin (k + 1)) =
            (⟨i - start, by omega⟩ : Fin k).castSucc := rfl
        rw [hidx, Fin.snoc_castSucc]
      · have hi : i = start + k := by omega
        subst hi
        rw [Function.update_self]
        have hidx : (⟨start + k - start, by omega⟩ : Fin (k + 1)) = Fin.last k := by
          ext; simp
        rw [hidx, Fin.snoc_last]
      · omega
      · rw [Function.update_of_ne (by omega)]
    · rintro ⟨u, hu⟩
      refine ⟨u (Fin.last k), fun j => u j.castSucc, ?_⟩
      convert hu using 1
      funext i
      split_ifs with h1 h2 h2'
      · rfl
      · omega
      · have hi : i = start + k := by omega
        subst hi
        rw [Function.update_self]
        congr 1; ext; simp
      · rw [Function.update_of_ne (by omega)]

/-! ### Finite-List Extrema & Positive Formula Monotonicity -/

private theorem exists_max_fin_nat {R : Type*} [LinearOrder R] :
    ∀ (n : ℕ) (f : Fin (n + 1) → R), ∃ k : Fin (n + 1), ∀ j : Fin (n + 1), f j ≤ f k
  | 0, f => ⟨0, fun j => by rw [Fin.eq_zero j]⟩
  | n + 1, f => by
    obtain ⟨k, hk⟩ := exists_max_fin_nat n (fun j => f j.castSucc)
    by_cases h : f (Fin.last (n + 1)) ≤ f k.castSucc
    · refine ⟨k.castSucc, fun j => Fin.lastCases h (fun j' => hk j') j⟩
    · have hlt : f k.castSucc ≤ f (Fin.last (n + 1)) := le_of_not_ge h
      refine ⟨Fin.last (n + 1), fun j => Fin.lastCases (le_refl _) (fun j' => (hk j').trans hlt) j⟩

private theorem exists_min_fin_nat {R : Type*} [LinearOrder R] :
    ∀ (n : ℕ) (f : Fin (n + 1) → R), ∃ k : Fin (n + 1), ∀ j : Fin (n + 1), f k ≤ f j
  | 0, f => ⟨0, fun j => by rw [Fin.eq_zero j]⟩
  | n + 1, f => by
    obtain ⟨k, hk⟩ := exists_min_fin_nat n (fun j => f j.castSucc)
    by_cases h : f k.castSucc ≤ f (Fin.last (n + 1))
    · refine ⟨k.castSucc, fun j => Fin.lastCases h (fun j' => hk j') j⟩
    · have hlt : f (Fin.last (n + 1)) ≤ f k.castSucc := le_of_not_ge h
      refine ⟨Fin.last (n + 1), fun j => Fin.lastCases (le_refl _) (fun j' => hlt.trans (hk j')) j⟩

/-- Every nonempty list has an index maximizing `f : Fin l.length → R`. -/
theorem exists_max_fin {α R : Type*} [LinearOrder R] {l : List α} (hne : l ≠ [])
    (f : Fin l.length → R) :
    ∃ k : Fin l.length, ∀ j : Fin l.length, f j ≤ f k := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a rest => exact exists_max_fin_nat rest.length f

/-- Every nonempty list has an index minimizing `f : Fin l.length → R`. -/
theorem exists_min_fin {α R : Type*} [LinearOrder R] {l : List α} (hne : l ≠ [])
    (f : Fin l.length → R) :
    ∃ k : Fin l.length, ∀ j : Fin l.length, f k ≤ f j := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a rest => exact exists_min_fin_nat rest.length f

/-- Predicate asserting a `BoolFormula` contains no `.not` nodes. -/
@[expose] def BoolFormula.NoNot {α : Type} : BoolFormula α → Prop
  | .atom _ => True
  | .tt => True
  | .ff => True
  | .not _ => False
  | .and φ ψ => φ.NoNot ∧ ψ.NoNot
  | .or φ ψ => φ.NoNot ∧ ψ.NoNot

/-- A `NoNot` Boolean formula is monotone in its atom interpretation. -/
theorem BoolFormula.NoNot.eval_mono {α : Type} {P Q : α → Prop} :
    ∀ {φ : BoolFormula α}, φ.NoNot → (∀ a ∈ φ.atoms, P a → Q a) → φ.eval P → φ.eval Q
  | .atom a, _, himp, h => himp a (by simp [BoolFormula.atoms]) h
  | .tt, _, _, _ => trivial
  | .ff, _, _, h => h
  | .not _, hno, _, _ => False.elim hno
  | .and φ ψ, ⟨h1, h2⟩, himp, ⟨hp1, hp2⟩ =>
    ⟨h1.eval_mono (fun a ha => himp a (by simp [BoolFormula.atoms, ha])) hp1,
     h2.eval_mono (fun a ha => himp a (by simp [BoolFormula.atoms, ha])) hp2⟩
  | .or φ ψ, ⟨h1, h2⟩, himp, h =>
    h.elim
      (fun hp => Or.inl (h1.eval_mono (fun a ha => himp a (by simp [BoolFormula.atoms, ha])) hp))
      (fun hp => Or.inr (h2.eval_mono (fun a ha => himp a (by simp [BoolFormula.atoms, ha])) hp))

/-- Every `IsPosLtDvd` formula has `NoNot`. -/
theorem isPosLtDvd_noNot : ∀ {φ : BoolFormula LIAModAtom}, PresburgerQE.IsPosLtDvd φ → φ.NoNot
  | .atom _, _ => trivial
  | .tt, _ => trivial
  | .ff, _ => trivial
  | .not _, h => False.elim h
  | .and _ _, ⟨h1, h2⟩ => ⟨isPosLtDvd_noNot h1, isPosLtDvd_noNot h2⟩
  | .or _ _, ⟨h1, h2⟩ => ⟨isPosLtDvd_noNot h1, isPosLtDvd_noNot h2⟩

/-! ### `w`-Simple Presburger Formulas (`lem:qe-simple`) -/

/-- A `BoolFormula LIAModAtom` is `v`-simple (`main.tex:885-889`) if every `.lt` atom has
`v`-coefficient in `{-1, 0, 1}` and no `.eq` atom has nonzero `v`-coefficient. -/
@[expose] def IsSimpleVar (v : ℕ) (φ : BoolFormula LIAModAtom) : Prop :=
  ∀ a ∈ φ.atoms, match a with
    | .lt e => e.coeff v = 1 ∨ e.coeff v = -1 ∨ e.coeff v = 0
    | .eq e => e.coeff v = 0
    | .dvd _ _ => True

private theorem isSimpleVar_toPosMod (v : ℕ) (pol : Bool) (φ : BoolFormula LIAModAtom)
    (h : IsSimpleVar v φ) : IsSimpleVar v (PresburgerQE.toPosMod pol φ) :=
  PresburgerQE.toPosMod_atoms_simple v pol φ h

private theorem ramsey_exists_simple_conj {d m : ℕ} (z : Fin m → ℤ) (conj : List LIAModAtom)
    (hsimple : ∀ a ∈ conj, match a with
      | .lt e => e.coeff (2 * d + m) = 1 ∨ e.coeff (2 * d + m) = -1 ∨ e.coeff (2 * d + m) = 0
      | .eq _ => False
      | .dvd _ _ => True)
    (hclique : HasInfiniteClique fun x y : Fin d → ℤ =>
      ∃ w : ℤ, ∀ a ∈ conj, a.eval (extend4 x y z (fun _ : Fin 1 => w))) :
    HasInfiniteClique fun p q : (Fin d → ℤ) × ℤ × ℤ =>
      (∀ a ∈ conj, a.eval (extend4 p.1 q.1 z (fun _ : Fin 1 => p.2.1 + q.2.2))) ∧ p.1 ≠ q.1 := by
  classical
  set v := 2 * d + m
  let lower : List LinExpr := conj.filterMap fun
    | .lt e => if e.coeff v = -1 then some e else none
    | _ => none
  let upper : List LinExpr := conj.filterMap fun
    | .lt e => if e.coeff v = 1 then some e else none
    | _ => none
  let mods : List (ℕ × LinExpr) := conj.filterMap fun
    | .dvd k e => some (k, e)
    | _ => none
  let N : ℕ := mods.foldl (fun acc p => acc * (p.1 + 1)) 1
  have hN_aux : ∀ (l : List (ℕ × LinExpr)) (init : ℕ), 0 < init →
      0 < l.foldl (fun acc p => acc * (p.1 + 1)) init ∧
      init ∣ l.foldl (fun acc p => acc * (p.1 + 1)) init ∧
      ∀ p ∈ l, (p.1 + 1) ∣ l.foldl (fun acc p => acc * (p.1 + 1)) init := by
    intro l
    induction l with
    | nil => intro init hi; exact ⟨hi, dvd_refl _, fun _ h => by simp at h⟩
    | cons p rest ih =>
      intro init hi
      simp only [List.foldl_cons, List.mem_cons]
      have hpos : 0 < init * (p.1 + 1) := Nat.mul_pos hi (by omega)
      obtain ⟨h1, h2, h3⟩ := ih (init * (p.1 + 1)) hpos
      refine ⟨h1, dvd_trans (dvd_mul_right _ _) h2, fun q hq => ?_⟩
      rcases hq with rfl | hq'
      · exact dvd_trans (dvd_mul_left _ _) h2
      · exact h3 q hq'
  obtain ⟨hN_pos, _, hmod_dvd_N⟩ := hN_aux mods 1 (by omega)
  have hN_posZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN_pos
  have hmod_shift : ∀ (k : ℕ) (e : LinExpr) (x y : Fin d → ℤ) (w w' : ℤ),
      ((k + 1 : ℕ) : ℤ) ∣ (w' - w) →
      (LIAModAtom.dvd k e).eval (extend4 x y z (fun _ : Fin 1 => w)) →
      (LIAModAtom.dvd k e).eval (extend4 x y z (fun _ : Fin 1 => w')) := by
    intro k e x y w w' hdvd h
    simp only [LIAModAtom.eval_dvd, LinExpr.eval_extend4_one, Int.cast_id] at h ⊢
    have hdiff : e.xPart d x + e.yPart d y + e.zPart d m z + e.coeff v * w' =
        (e.xPart d x + e.yPart d y + e.zPart d m z + e.coeff v * w) + e.coeff v * (w' - w) := by
      ring
    rw [hdiff]
    exact dvd_add h (dvd_mul_of_dvd_right hdvd _)
  have hmem_lower : ∀ e : LinExpr, LIAModAtom.lt e ∈ conj → e.coeff v = -1 → e ∈ lower := by
    intro e he hc
    exact List.mem_filterMap.mpr ⟨.lt e, he, by simp [hc]⟩
  have hmem_upper : ∀ e : LinExpr, LIAModAtom.lt e ∈ conj → e.coeff v = 1 → e ∈ upper := by
    intro e he hc
    exact List.mem_filterMap.mpr ⟨.lt e, he, by simp [hc]⟩
  have hmem_mods : ∀ (k : ℕ) (e : LinExpr), LIAModAtom.dvd k e ∈ conj → (k, e) ∈ mods := by
    intro k e he
    exact List.mem_filterMap.mpr ⟨.dvd k e, he, rfl⟩
  -- Helper to verify all atoms in `conj` at `w'` given a witness `w` with `w' ≡ w (mod N)`
  -- and bounds satisfied
  have hcheck_conj : ∀ (x y : Fin d → ℤ) (w w' : ℤ),
      (∀ a ∈ conj, a.eval (extend4 x y z (fun _ : Fin 1 => w))) →
      ((N : ℤ) ∣ (w' - w)) →
      (∀ e ∈ lower, e.xPart d x + e.yPart d y + e.zPart d m z < w') →
      (∀ e ∈ upper, w' < -(e.xPart d x + e.yPart d y + e.zPart d m z)) →
      ∀ a ∈ conj, a.eval (extend4 x y z (fun _ : Fin 1 => w')) := by
    intro x y w w' hw hmod hlo hup a ha
    have hs := hsimple a ha
    cases a with
    | lt e =>
      simp only [LIAModAtom.eval_lt, LinExpr.eval_extend4_one, Int.cast_id]
      rcases hs with h1 | h2 | h3
      · have hu := hup e (hmem_upper e ha h1)
        rw [h1]; linarith
      · have hl := hlo e (hmem_lower e ha h2)
        rw [h2]; linarith
      · have h0 := hw (.lt e) ha
        simp only [LIAModAtom.eval_lt, LinExpr.eval_extend4_one, Int.cast_id] at h0 ⊢
        dsimp only [v] at h3
        rw [h3] at h0 ⊢
        simpa only [zero_mul, add_zero] using h0
    | eq _ => exact False.elim hs
    | dvd k e =>
      have hk : ((k + 1 : ℕ) : ℤ) ∣ (N : ℤ) := by
        exact_mod_cast hmod_dvd_N (k, e) (hmem_mods k e ha)
      exact hmod_shift k e x y w w' (dvd_trans hk hmod) (hw (.dvd k e) ha)
  obtain ⟨a, ha_inj, ha_edge⟩ := hclique
  by_cases hlo_ne : lower ≠ []
  · -- Case 1: At least one lower bound `f_e < w`
    let fVal : Fin lower.length → (Fin d → ℤ) → (Fin d → ℤ) → ℤ := fun k x y =>
      (lower[k.val]'k.isLt).xPart d x + (lower[k.val]'k.isLt).yPart d y +
        (lower[k.val]'k.isLt).zPart d m z
    let colMax : ℕ → ℕ → Fin lower.length := fun i j =>
      Classical.choose (exists_max_fin hlo_ne fun k => fVal k (a i) (a j))
    obtain ⟨kMax, φ₁, hφ₁_mono, hkMax⟩ := ramsey_subseq colMax
    let eMax : LinExpr := lower[kMax.val]'kMax.isLt
    have hmax_spec : ∀ i j, i < j → ∀ e ∈ lower,
        e.xPart d (a (φ₁ i)) + e.yPart d (a (φ₁ j)) + e.zPart d m z ≤
          eMax.xPart d (a (φ₁ i)) + eMax.yPart d (a (φ₁ j)) + eMax.zPart d m z := by
      intro i j hij e he
      rw [List.mem_iff_getElem] at he
      obtain ⟨idx, hidx, rfl⟩ := he
      have hspec := Classical.choose_spec
        (exists_max_fin hlo_ne fun k => fVal k (a (φ₁ i)) (a (φ₁ j)))
      have hk := hkMax hij
      dsimp only [colMax] at hk
      have hle := hspec ⟨idx, hidx⟩
      rw [hk] at hle
      exact hle
    have heMax_mem : LIAModAtom.lt eMax ∈ conj := by
      have hmem : eMax ∈ lower := List.getElem_mem kMax.isLt
      obtain ⟨atom, hatom, hsome⟩ := List.mem_filterMap.mp hmem
      cases atom with
      | lt e' =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hsome
        rcases hsome with ⟨_, rfl⟩
        exact hatom
      | eq _ => simp at hsome
      | dvd _ _ => simp at hsome
    have heMax_coeff : eMax.coeff v = -1 := by
      have hmem : eMax ∈ lower := List.getElem_mem kMax.isLt
      obtain ⟨atom, _, hsome⟩ := List.mem_filterMap.mp hmem
      cases atom with
      | lt e' =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hsome
        rcases hsome with ⟨hc, rfl⟩
        exact hc
      | eq _ => simp at hsome
      | dvd _ _ => simp at hsome
    let F : ℕ → ℕ → ℤ := fun i j =>
      eMax.xPart d (a (φ₁ i)) + eMax.yPart d (a (φ₁ j)) + eMax.zPart d m z
    let wit : ∀ i j, i < j → ℤ := fun i j hij =>
      Classical.choose (ha_edge (hφ₁_mono hij))
    let colRem : ℕ → ℕ → Fin N := fun i j =>
      if h : i < j then
        ⟨((wit i j h - F i j - 1) % (N : ℤ)).toNat, by
          have h1 := Int.emod_nonneg (wit i j h - F i j - 1) (ne_of_gt hN_posZ)
          have h2 := Int.emod_lt_of_pos (wit i j h - F i j - 1) hN_posZ
          omega⟩
      else ⟨0, hN_pos⟩
    obtain ⟨r, φ₂, hφ₂_mono, hr⟩ := ramsey_subseq colRem
    let a' : ℕ → Fin d → ℤ := fun i => a (φ₁ (φ₂ i))
    let b1 : ℕ → ℤ := fun i => eMax.xPart d (a' i)
    let b2 : ℕ → ℤ := fun i => eMax.yPart d (a' i) + eMax.zPart d m z + 1 + (r.val : ℤ)
    refine ⟨fun i => (a' i, b1 i, b2 i), ?_, ?_⟩
    · intro i j h
      have h1 : a' i = a' j := congrArg Prod.fst h
      exact hφ₂_mono.injective (hφ₁_mono.injective (ha_inj h1))
    · intro i j hij
      have hij2 : φ₂ i < φ₂ j := hφ₂_mono hij
      have hij1 : φ₁ (φ₂ i) < φ₁ (φ₂ j) := hφ₁_mono hij2
      have hne : a' i ≠ a' j := fun h => ne_of_lt hij1 (ha_inj h)
      refine ⟨?_, hne⟩
      set w := wit (φ₂ i) (φ₂ j) hij2
      have hw : ∀ atom ∈ conj, atom.eval (extend4 (a' i) (a' j) z (fun _ : Fin 1 => w)) :=
        Classical.choose_spec (ha_edge hij1)
      have hrem_eq : ((w - F (φ₂ i) (φ₂ j) - 1) % (N : ℤ)) = (r.val : ℤ) := by
        have hcr := hr hij
        simp only [colRem, hij2, ↓reduceDIte] at hcr
        have hv : ((w - F (φ₂ i) (φ₂ j) - 1) % (N : ℤ)).toNat = r.val := congrArg Fin.val hcr
        have hnn := Int.emod_nonneg (w - F (φ₂ i) (φ₂ j) - 1) (ne_of_gt hN_posZ)
        omega
      have hw_gt_F : F (φ₂ i) (φ₂ j) < w := by
        have h0 := hw (.lt eMax) heMax_mem
        dsimp only [v] at heMax_coeff
        simp only [LIAModAtom.eval_lt, LinExpr.eval_extend4_one, Int.cast_id, heMax_coeff] at h0
        dsimp only [F, a']
        linarith
      have hle_w : b1 i + b2 j ≤ w := by
        have hmod_le : (w - F (φ₂ i) (φ₂ j) - 1) % (N : ℤ) ≤ w - F (φ₂ i) (φ₂ j) - 1 := by
          have hdiv := Int.ediv_mul_add_emod (w - F (φ₂ i) (φ₂ j) - 1) (N : ℤ)
          have hq : 0 ≤ (w - F (φ₂ i) (φ₂ j) - 1) / (N : ℤ) :=
            Int.ediv_nonneg (by omega) (le_of_lt hN_posZ)
          nlinarith
        dsimp only [b1, b2, F, a'] at hrem_eq hmod_le ⊢
        linarith
      have hmod_dvd : (N : ℤ) ∣ ((b1 i + b2 j) - w) := by
        have hdiv := Int.ediv_mul_add_emod (w - F (φ₂ i) (φ₂ j) - 1) (N : ℤ)
        refine ⟨-((w - F (φ₂ i) (φ₂ j) - 1) / (N : ℤ)), ?_⟩
        dsimp only [b1, b2, F, a'] at hrem_eq hdiv ⊢
        linarith
      refine hcheck_conj (a' i) (a' j) w (b1 i + b2 j) hw hmod_dvd ?_ ?_
      · intro e he
        have hle := hmax_spec (φ₂ i) (φ₂ j) hij2 e he
        dsimp only [b1, b2, a']
        have hr0 : (0 : ℤ) ≤ (r.val : ℤ) := by omega
        linarith
      · intro e he
        have he_mem : LIAModAtom.lt e ∈ conj := by
          obtain ⟨atom, hatom, hsome⟩ := List.mem_filterMap.mp he
          cases atom with
          | lt e' =>
            simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hsome
            rcases hsome with ⟨_, rfl⟩; exact hatom
          | eq _ => simp at hsome
          | dvd _ _ => simp at hsome
        have he_coeff : e.coeff v = 1 := by
          obtain ⟨atom, _, hsome⟩ := List.mem_filterMap.mp he
          cases atom with
          | lt e' =>
            simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hsome
            rcases hsome with ⟨hc, rfl⟩; exact hc
          | eq _ => simp at hsome
          | dvd _ _ => simp at hsome
        have h0 := hw (.lt e) he_mem
        dsimp only [v] at he_coeff
        simp only [LIAModAtom.eval_lt, LinExpr.eval_extend4_one, Int.cast_id, he_coeff] at h0
        linarith
  · push Not at hlo_ne
    by_cases hup_ne : upper ≠ []
    · -- Case 2: No lower bounds, at least one upper bound `w < g_e`
      let gVal : Fin upper.length → (Fin d → ℤ) → (Fin d → ℤ) → ℤ := fun k x y =>
        -((upper[k.val]'k.isLt).xPart d x + (upper[k.val]'k.isLt).yPart d y +
          (upper[k.val]'k.isLt).zPart d m z)
      let colMin : ℕ → ℕ → Fin upper.length := fun i j =>
        Classical.choose (exists_min_fin hup_ne fun k => gVal k (a i) (a j))
      obtain ⟨kMin, φ₁, hφ₁_mono, hkMin⟩ := ramsey_subseq colMin
      let eMin : LinExpr := upper[kMin.val]'kMin.isLt
      have hmin_spec : ∀ i j, i < j → ∀ e ∈ upper,
          -(eMin.xPart d (a (φ₁ i)) + eMin.yPart d (a (φ₁ j)) + eMin.zPart d m z) ≤
            -(e.xPart d (a (φ₁ i)) + e.yPart d (a (φ₁ j)) + e.zPart d m z) := by
        intro i j hij e he
        rw [List.mem_iff_getElem] at he
        obtain ⟨idx, hidx, rfl⟩ := he
        have hspec := Classical.choose_spec
          (exists_min_fin hup_ne fun k => gVal k (a (φ₁ i)) (a (φ₁ j)))
        have hk := hkMin hij
        dsimp only [colMin] at hk
        have hle := hspec ⟨idx, hidx⟩
        rw [hk] at hle
        exact hle
      have heMin_mem : LIAModAtom.lt eMin ∈ conj := by
        have hmem : eMin ∈ upper := List.getElem_mem kMin.isLt
        obtain ⟨atom, hatom, hsome⟩ := List.mem_filterMap.mp hmem
        cases atom with
        | lt e' =>
          simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hsome
          rcases hsome with ⟨_, rfl⟩; exact hatom
        | eq _ => simp at hsome
        | dvd _ _ => simp at hsome
      have heMin_coeff : eMin.coeff v = 1 := by
        have hmem : eMin ∈ upper := List.getElem_mem kMin.isLt
        obtain ⟨atom, _, hsome⟩ := List.mem_filterMap.mp hmem
        cases atom with
        | lt e' =>
          simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hsome
          rcases hsome with ⟨hc, rfl⟩; exact hc
        | eq _ => simp at hsome
        | dvd _ _ => simp at hsome
      let G : ℕ → ℕ → ℤ := fun i j =>
        -(eMin.xPart d (a (φ₁ i)) + eMin.yPart d (a (φ₁ j)) + eMin.zPart d m z)
      let wit : ∀ i j, i < j → ℤ := fun i j hij =>
        Classical.choose (ha_edge (hφ₁_mono hij))
      let colRem : ℕ → ℕ → Fin N := fun i j =>
        if h : i < j then
          ⟨((G i j - 1 - wit i j h) % (N : ℤ)).toNat, by
            have h1 := Int.emod_nonneg (G i j - 1 - wit i j h) (ne_of_gt hN_posZ)
            have h2 := Int.emod_lt_of_pos (G i j - 1 - wit i j h) hN_posZ
            omega⟩
        else ⟨0, hN_pos⟩
      obtain ⟨r, φ₂, hφ₂_mono, hr⟩ := ramsey_subseq colRem
      let a' : ℕ → Fin d → ℤ := fun i => a (φ₁ (φ₂ i))
      let b1 : ℕ → ℤ := fun i => -eMin.xPart d (a' i)
      let b2 : ℕ → ℤ := fun i => -(eMin.yPart d (a' i) + eMin.zPart d m z) - 1 - (r.val : ℤ)
      refine ⟨fun i => (a' i, b1 i, b2 i), ?_, ?_⟩
      · intro i j h
        exact hφ₂_mono.injective (hφ₁_mono.injective (ha_inj (congrArg Prod.fst h)))
      · intro i j hij
        have hij2 : φ₂ i < φ₂ j := hφ₂_mono hij
        have hij1 : φ₁ (φ₂ i) < φ₁ (φ₂ j) := hφ₁_mono hij2
        have hne : a' i ≠ a' j := fun h => ne_of_lt hij1 (ha_inj h)
        refine ⟨?_, hne⟩
        set w := wit (φ₂ i) (φ₂ j) hij2
        have hw : ∀ atom ∈ conj, atom.eval (extend4 (a' i) (a' j) z (fun _ : Fin 1 => w)) :=
          Classical.choose_spec (ha_edge hij1)
        have hrem_eq : ((G (φ₂ i) (φ₂ j) - 1 - w) % (N : ℤ)) = (r.val : ℤ) := by
          have hcr := hr hij
          simp only [colRem, hij2, ↓reduceDIte] at hcr
          have hv : ((G (φ₂ i) (φ₂ j) - 1 - w) % (N : ℤ)).toNat = r.val := congrArg Fin.val hcr
          have hnn := Int.emod_nonneg (G (φ₂ i) (φ₂ j) - 1 - w) (ne_of_gt hN_posZ)
          omega
        have hmod_dvd : (N : ℤ) ∣ ((b1 i + b2 j) - w) := by
          have hdiv := Int.ediv_mul_add_emod (G (φ₂ i) (φ₂ j) - 1 - w) (N : ℤ)
          refine ⟨(G (φ₂ i) (φ₂ j) - 1 - w) / (N : ℤ), ?_⟩
          dsimp only [b1, b2, G, a'] at hrem_eq hdiv ⊢
          linarith
        refine hcheck_conj (a' i) (a' j) w (b1 i + b2 j) hw hmod_dvd ?_ ?_
        · intro e he; rw [hlo_ne] at he; simp at he
        · intro e he
          have hle := hmin_spec (φ₂ i) (φ₂ j) hij2 e he
          dsimp only [b1, b2, a']
          have hr0 : (0 : ℤ) ≤ (r.val : ℤ) := by omega
          linarith
    · -- Case 3: Neither lower nor upper bounds on `w`
      push Not at hup_ne
      let wit : ∀ i j, i < j → ℤ := fun i j hij => Classical.choose (ha_edge hij)
      let colRem : ℕ → ℕ → Fin N := fun i j =>
        if h : i < j then
          ⟨(wit i j h % (N : ℤ)).toNat, by
            have h1 := Int.emod_nonneg (wit i j h) (ne_of_gt hN_posZ)
            have h2 := Int.emod_lt_of_pos (wit i j h) hN_posZ
            omega⟩
        else ⟨0, hN_pos⟩
      obtain ⟨r, φ₁, hφ₁_mono, hr⟩ := ramsey_subseq colRem
      let a' : ℕ → Fin d → ℤ := fun i => a (φ₁ i)
      refine ⟨fun i => (a' i, 0, (r.val : ℤ)), ?_, ?_⟩
      · intro i j h
        exact hφ₁_mono.injective (ha_inj (congrArg Prod.fst h))
      · intro i j hij
        have hij1 : φ₁ i < φ₁ j := hφ₁_mono hij
        have hne : a' i ≠ a' j := fun h => ne_of_lt hij1 (ha_inj h)
        refine ⟨?_, hne⟩
        set w := wit (φ₁ i) (φ₁ j) hij1
        have hw : ∀ atom ∈ conj, atom.eval (extend4 (a' i) (a' j) z (fun _ : Fin 1 => w)) :=
          Classical.choose_spec (ha_edge hij1)
        have hrem_eq : w % (N : ℤ) = (r.val : ℤ) := by
          have hcr := hr hij
          simp only [colRem, hij1, ↓reduceDIte] at hcr
          have hv : (w % (N : ℤ)).toNat = r.val := congrArg Fin.val hcr
          have hnn := Int.emod_nonneg w (ne_of_gt hN_posZ)
          omega
        have hmod_dvd : (N : ℤ) ∣ ((0 + (r.val : ℤ)) - w) := by
          have hdiv := Int.ediv_mul_add_emod w (N : ℤ)
          refine ⟨-(w / (N : ℤ)), ?_⟩
          linarith
        refine hcheck_conj (a' i) (a' j) w (0 + (r.val : ℤ)) hw hmod_dvd ?_ ?_
        · intro e he; rw [hlo_ne] at he; simp at he
        · intro e he; rw [hup_ne] at he; simp at he

/-- **Lemma `lem:qe-simple`** (`main.tex:890-898`):
For a `w`-simple Presburger formula `φ(x, y, w, z)`, eliminating the single existential variable
`w` under a Ramsey quantifier by splitting `w = v₁ + w₂` is equivalent. -/
theorem ramsey_exists_presburger_simple {d m : ℕ} {φ : BoolFormula LIAModAtom}
    (hsimple : IsSimpleVar (2 * d + m) φ) (z : Fin m → ℤ) :
    HasInfiniteClique (fun x y : Fin d → ℤ =>
      ∃ w : ℤ, φ.eval (LIAModAtom.eval (extend4 x y z (fun _ : Fin 1 => w)))) ↔
    HasInfiniteClique (fun p q : (Fin d → ℤ) × ℤ × ℤ =>
      φ.eval (LIAModAtom.eval (extend4 p.1 q.1 z (fun _ : Fin 1 => p.2.1 + q.2.2))) ∧
        p.1 ≠ q.1) := by
  classical
  constructor
  · intro hcl
    let φ' := PresburgerQE.toPosMod true φ
    have heqv : ∀ val, φ'.eval (LIAModAtom.eval val) ↔ φ.eval (LIAModAtom.eval val) := fun val => by
      simpa [φ'] using PresburgerQE.eval_toPosMod val true φ
    have hpos : PresburgerQE.IsPosLtDvd φ' := PresburgerQE.isPosLtDvd_toPosMod true φ
    have hsimp' : IsSimpleVar (2 * d + m) φ' := isSimpleVar_toPosMod (2 * d + m) true φ hsimple
    obtain ⟨a, ha_inj, ha_edge⟩ := hcl
    have ha_edge' : ∀ ⦃i j⦄, i < j →
        ∃ w : ℤ, φ'.eval (LIAModAtom.eval (extend4 (a i) (a j) z (fun _ : Fin 1 => w))) :=
      fun _ _ hij => by
        obtain ⟨w, hw⟩ := ha_edge hij
        exact ⟨w, (heqv _).mpr hw⟩
    let wit : ∀ i j, i < j → ℤ := fun i j hij => Classical.choose (ha_edge' hij)
    let col : ℕ → ℕ → (Fin φ'.atoms.length → Bool) := fun i j =>
      if h : i < j then
        fun k => decide ((φ'.atoms[k.val]'k.isLt).eval
          (extend4 (a i) (a j) z (fun _ : Fin 1 => wit i j h)))
      else fun _ => false
    obtain ⟨τ, sub, hsub_mono, hτ⟩ := ramsey_subseq col
    let conj : List LIAModAtom :=
      (List.finRange φ'.atoms.length).filterMap fun k =>
        if τ k = true then some (φ'.atoms[k.val]'k.isLt) else none
    have hconj_sub : ∀ atom ∈ conj, atom ∈ φ'.atoms := by
      intro atom hatom
      obtain ⟨k, _, hsome⟩ := List.mem_filterMap.mp hatom
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hsome
      rcases hsome with ⟨_, rfl⟩
      exact List.getElem_mem k.isLt
    have hconj_simple : ∀ atom ∈ conj, match atom with
        | .lt e => e.coeff (2 * d + m) = 1 ∨ e.coeff (2 * d + m) = -1 ∨ e.coeff (2 * d + m) = 0
        | .eq _ => False
        | .dvd _ _ => True := by
      intro atom hatom
      have hmem := hconj_sub atom hatom
      have hs := hsimp' atom hmem
      have hlt_dvd : ∀ {ψ : BoolFormula LIAModAtom}, PresburgerQE.IsPosLtDvd ψ →
          ∀ b ∈ ψ.atoms, match b with | .eq _ => False | _ => True := by
        intro ψ
        induction ψ with
        | atom b =>
          intro hp b' hb'
          simp only [BoolFormula.atoms_atom, List.mem_singleton] at hb'; subst hb'
          cases b'
          · trivial
          · exact hp
          · trivial
        | tt => intro _ _ h; simp at h
        | ff => intro _ _ h; simp at h
        | not _ => intro hp; exact False.elim hp
        | and _ _ ih₁ ih₂ =>
          intro ⟨h1, h2⟩ b' hb'
          simp only [BoolFormula.atoms_and, List.mem_append] at hb'
          exact hb'.elim (ih₁ h1 b') (ih₂ h2 b')
        | or _ _ ih₁ ih₂ =>
          intro ⟨h1, h2⟩ b' hb'
          simp only [BoolFormula.atoms_or, List.mem_append] at hb'
          exact hb'.elim (ih₁ h1 b') (ih₂ h2 b')
      cases atom with
      | lt e => exact hs
      | eq e => exact hlt_dvd hpos (.eq e) hmem
      | dvd _ _ => trivial
    have hconj_cl : HasInfiniteClique fun x y : Fin d → ℤ =>
        ∃ w : ℤ, ∀ atom ∈ conj, atom.eval (extend4 x y z (fun _ : Fin 1 => w)) := by
      refine ⟨fun i => a (sub i), fun i j h => hsub_mono.injective (ha_inj h), fun i j hij => ?_⟩
      have hij' : sub i < sub j := hsub_mono hij
      refine ⟨wit (sub i) (sub j) hij', fun atom hatom => ?_⟩
      obtain ⟨k, _, hsome⟩ := List.mem_filterMap.mp hatom
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hsome
      rcases hsome with ⟨hk_true, rfl⟩
      have hc := congrFun (hτ hij) k
      simp only [col, hij', ↓reduceDIte, hk_true, decide_eq_true_eq] at hc
      exact hc
    -- At `(sub 0, sub 1)`, every true atom in `φ'.atoms` belongs to `conj`, so `φ'` holds
    -- whenever all atoms in `conj` hold
    have hconj_implies_φ' : ∀ val : ℕ → ℤ,
        (∀ atom ∈ conj, atom.eval val) → φ'.eval (LIAModAtom.eval val) := by
      intro val hval
      have h01 : sub 0 < sub 1 := hsub_mono (by omega : (0 : ℕ) < 1)
      have hsat01 : φ'.eval (LIAModAtom.eval
          (extend4 (a (sub 0)) (a (sub 1)) z (fun _ : Fin 1 => wit (sub 0) (sub 1) h01))) :=
        Classical.choose_spec (ha_edge' h01)
      refine (isPosLtDvd_noNot hpos).eval_mono (fun atom hatom hsat_atom => ?_) hsat01
      rw [List.mem_iff_getElem] at hatom
      obtain ⟨k, hk, rfl⟩ := hatom
      have hc := congrFun (hτ (by omega : (0 : ℕ) < 1)) ⟨k, hk⟩
      simp only [col, h01, ↓reduceDIte] at hc
      have hτk : τ ⟨k, hk⟩ = true := by rw [← hc, decide_eq_true_eq]; exact hsat_atom
      exact hval _ (List.mem_filterMap.mpr ⟨⟨k, hk⟩, List.mem_finRange _, by simp [hτk]⟩)
    obtain ⟨seq, hseq_inj, hseq_edge⟩ := ramsey_exists_simple_conj z conj hconj_simple hconj_cl
    refine ⟨seq, hseq_inj, fun i j hij => ?_⟩
    obtain ⟨hconj_ij, hne_ij⟩ := hseq_edge hij
    exact ⟨(heqv _).mp (hconj_implies_φ' _ hconj_ij), hne_ij⟩
  · rintro ⟨seq, _, hseq_edge⟩
    refine ⟨fun i => (seq i).1, ?_, fun i j hij => ?_⟩
    · intro i j heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hseq_edge hlt).2 heq
      · exact (hseq_edge hgt).2 heq.symm
    · exact ⟨(seq i).2.1 + (seq j).2.2, (hseq_edge hij).1⟩

/-! ### General Single-Variable Elimination (`lem:qe-presburger-single`) -/

/-- **Lemma `lem:qe-presburger-single`** (`main.tex:874-882`):
For any first-order (in particular, existential) Presburger formula `φ(x, y, w, z)`, eliminating a
single existential variable `w` under a Ramsey quantifier by splitting `w = v₁ + w₂` is equivalent.
-/
theorem ramsey_exists_presburger_single {d m : ℕ} (φ : FOFormula LIAModAtom) (z : Fin m → ℤ) :
    HasInfiniteClique (fun x y : Fin d → ℤ =>
      ∃ w : ℤ, φ.eval LIAModAtom.eval (extend4 x y z (fun _ : Fin 1 => w))) ↔
    HasInfiniteClique (fun p q : (Fin d → ℤ) × ℤ × ℤ =>
      φ.eval LIAModAtom.eval (extend4 p.1 q.1 z (fun _ : Fin 1 => p.2.1 + q.2.2)) ∧
        p.1 ≠ q.1) := by
  constructor
  · intro hcl
    obtain ⟨θ, hθ⟩ := qe_presburger φ
    let θ₁ := PresburgerQE.toPosMod true θ
    have hθ₁ : ∀ val, θ₁.eval (LIAModAtom.eval val) ↔ φ.eval LIAModAtom.eval val := fun val => by
      rw [← hθ val]
      simpa [θ₁] using PresburgerQE.eval_toPosMod val true θ
    have hpos₁ : PresburgerQE.IsPosLtDvd θ₁ := PresburgerQE.isPosLtDvd_toPosMod true θ
    set v := 2 * d + m
    set simpPair := PresburgerQE.simplifyVar v θ₁
    set ψ := simpPair.1
    set N := simpPair.2
    have hspec : ∀ x y : Fin d → ℤ,
        0 < N ∧
        (∀ w : ℤ, ψ.eval (LIAModAtom.eval (extend4 x y z (fun _ : Fin 1 => (N : ℤ) * w))) ↔
          θ₁.eval (LIAModAtom.eval (extend4 x y z (fun _ : Fin 1 => w)))) ∧
        (∀ w : ℤ, ψ.eval (LIAModAtom.eval (extend4 x y z (fun _ : Fin 1 => w))) → (N : ℤ) ∣ w) := by
      intro x y
      have hs := PresburgerQE.simplifyVar_spec (extend4 x y z (fun _ : Fin 1 => 0)) v θ₁
      dsimp only [v] at hs ⊢
      simpa only [simpPair, ψ, N, update_extend4_one] using hs
    have hN_pos : 0 < N := (hspec (fun _ => 0) (fun _ => 0)).1
    have hN_ne : (N : ℤ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    have hψ_simple : IsSimpleVar v ψ := by
      intro a ha
      have h := PresburgerQE.simplifyVar_atoms_simple v hpos₁ a ha
      cases a with
      | lt e => exact h
      | eq _ => exact False.elim h
      | dvd _ _ => trivial
    have hcl_ψ : HasInfiniteClique (fun x y : Fin d → ℤ =>
        ∃ w : ℤ, ψ.eval (LIAModAtom.eval (extend4 x y z (fun _ : Fin 1 => w)))) := by
      obtain ⟨a, ha_inj, ha_edge⟩ := hcl
      refine ⟨a, ha_inj, fun i j hij => ?_⟩
      obtain ⟨w, hw⟩ := ha_edge hij
      exact ⟨(N : ℤ) * w, ((hspec (a i) (a j)).2.1 w).mpr ((hθ₁ _).mpr hw)⟩
    obtain ⟨seq, _, hseq_edge⟩ := (ramsey_exists_presburger_simple hψ_simple z).mp hcl_ψ
    -- Shift index by `+1` so every `b'_j` (`j ≥ 1`) is congruent to `-b_0 (mod N)` (`main.tex:963`)
    let r : ℤ := (seq 0).2.1
    have hdiv_all : ∀ i j, i < j → (N : ℤ) ∣ ((seq i).2.1 + (seq j).2.2) := fun i j hij =>
      (hspec (seq i).1 (seq j).1).2.2 _ (hseq_edge hij).1
    have hdiv_b2 : ∀ k : ℕ, (N : ℤ) ∣ ((seq (k + 1)).2.2 + r) := fun k => by
      have h := hdiv_all 0 (k + 1) (by omega)
      simpa [r, add_comm] using h
    have hdiv_b1 : ∀ k : ℕ, (N : ℤ) ∣ ((seq (k + 1)).2.1 - r) := fun k => by
      have h1 := hdiv_all (k + 1) (k + 2) (by omega)
      have h2 := hdiv_b2 (k + 1)
      have hsub : (seq (k + 1)).2.1 - r =
          ((seq (k + 1)).2.1 + (seq (k + 2)).2.2) - ((seq (k + 2)).2.2 + r) := by ring
      rw [hsub]
      exact dvd_sub h1 h2
    let b1 : ℕ → ℤ := fun k => ((seq (k + 1)).2.1 - r) / (N : ℤ)
    let b2 : ℕ → ℤ := fun k => ((seq (k + 1)).2.2 + r) / (N : ℤ)
    refine ⟨fun k => ((seq (k + 1)).1, b1 k, b2 k), ?_, ?_⟩
    · intro i j heq
      have h1 : (seq (i + 1)).1 = (seq (j + 1)).1 := by simpa using congrArg Prod.fst heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hseq_edge (by omega : i + 1 < j + 1)).2 h1
      · exact (hseq_edge (by omega : j + 1 < i + 1)).2 h1.symm
    · intro i j hij
      have hmul1 : (N : ℤ) * b1 i = (seq (i + 1)).2.1 - r :=
        Int.mul_ediv_cancel' (hdiv_b1 i)
      have hmul2 : (N : ℤ) * b2 j = (seq (j + 1)).2.2 + r :=
        Int.mul_ediv_cancel' (hdiv_b2 j)
      have hsum : (N : ℤ) * (b1 i + b2 j) = (seq (i + 1)).2.1 + (seq (j + 1)).2.2 := by
        linarith
      have hψ_ij := (hseq_edge (by omega : i + 1 < j + 1)).1
      rw [← hsum] at hψ_ij
      exact ⟨(hθ₁ _).mp (((hspec _ _).2.1 (b1 i + b2 j)).mp hψ_ij),
        (hseq_edge (by omega : i + 1 < j + 1)).2⟩
  · rintro ⟨seq, _, hseq_edge⟩
    refine ⟨fun i => (seq i).1, ?_, fun i j hij => ?_⟩
    · intro i j heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hseq_edge hlt).2 heq
      · exact (hseq_edge hgt).2 heq.symm
    · exact ⟨(seq i).2.1 + (seq j).2.2, (hseq_edge hij).1⟩

/-! ### Block Existential Elimination (`thm:qe-presburger`) -/

/-- **Theorem `thm:qe-presburger`** (`main.tex:866-871`):
For any first-order (in particular, existential) Presburger formula `φ(x, y, w, z)` with
`w : Fin n → ℤ`, eliminating `∃ w` under a Ramsey quantifier by splitting `w = v₁ + w₂` is
equivalent. -/
theorem ramsey_exists_presburger {d m n : ℕ} (φ : FOFormula LIAModAtom) (z : Fin m → ℤ) :
    HasInfiniteClique (fun x y : Fin d → ℤ =>
      ∃ w : Fin n → ℤ, φ.eval LIAModAtom.eval (extend4 x y z w)) ↔
    HasInfiniteClique (fun p q : (Fin d → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) =>
      φ.eval LIAModAtom.eval (extend4 p.1 q.1 z (p.2.1 + q.2.2)) ∧ p.1 ≠ q.1) := by
  induction n generalizing d φ with
  | zero =>
    constructor
    · rintro ⟨a, ha_inj, ha_edge⟩
      refine ⟨fun i => (a i, Fin.elim0, Fin.elim0), fun i j h => ha_inj (congrArg Prod.fst h),
        fun i j hij => ?_⟩
      obtain ⟨w, hw⟩ := ha_edge hij
      have hw0 : Fin.elim0 + Fin.elim0 = w := by funext k; exact Fin.elim0 k
      rw [hw0]
      exact ⟨hw, fun h => ne_of_lt hij (ha_inj h)⟩
    · rintro ⟨seq, _, hseq_edge⟩
      refine ⟨fun i => (seq i).1, ?_, fun i j hij => ⟨_, (hseq_edge hij).1⟩⟩
      intro i j heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hseq_edge hlt).2 heq
      · exact (hseq_edge hgt).2 heq.symm
  | succ k ih =>
    constructor
    · intro hcl
      obtain ⟨θ, hθ⟩ := qe_presburger φ
      let rot : ℕ → ℕ := fun i =>
        if i < 2 * d + m then i
        else if i < 2 * d + m + k then i + 1
        else if i = 2 * d + m + k then 2 * d + m
        else i
      let φ₁ : FOFormula LIAModAtom :=
        FOFormula.exRange (2 * d + m + 1) k (.qf (θ.map (LIAModAtom.rename rot)))
      have hφ₁_eval : ∀ (x y : Fin d → ℤ) (wLast : ℤ),
          φ₁.eval LIAModAtom.eval (extend4 x y z (fun _ : Fin 1 => wLast)) ↔
            ∃ wInit : Fin k → ℤ,
              φ.eval LIAModAtom.eval (extend4 x y z (Fin.snoc wInit wLast)) := by
        intro x y wLast
        simp only [φ₁, FOFormula.eval_exRange, FOFormula.eval_qf, BoolFormula.eval_map]
        have hfun : ∀ wInit : Fin k → ℤ,
            (fun i => if h : 2 * d + m + 1 ≤ rot i ∧ rot i < 2 * d + m + 1 + k then
              wInit ⟨rot i - (2 * d + m + 1), by omega⟩
              else extend4 x y z (fun _ : Fin 1 => wLast) (rot i)) =
            extend4 x y z (Fin.snoc wInit wLast) := by
          intro wInit
          funext i
          simp only [rot]
          by_cases h1 : i < d
          · have hlt : i < 2 * d + m := by omega
            have hnot : ¬(2 * d + m + 1 ≤ i ∧ i < 2 * d + m + 1 + k) := by omega
            simp [hlt, hnot, extend4_x _ _ _ _ h1]
          · by_cases h2 : i - d < d
            · have hlt : i < 2 * d + m := by omega
              have hnot : ¬(2 * d + m + 1 ≤ i ∧ i < 2 * d + m + 1 + k) := by omega
              have hi : d + (i - d) = i := by omega
              simp only [hlt, hnot, ↓reduceIte, ↓reduceDIte]
              conv_lhs => rw [← hi]
              conv_rhs => rw [← hi]
              rw [extend4_y _ _ _ _ h2, extend4_y _ _ _ _ h2]
            · by_cases h3 : i - 2 * d < m
              · have hlt : i < 2 * d + m := by omega
                have hnot : ¬(2 * d + m + 1 ≤ i ∧ i < 2 * d + m + 1 + k) := by omega
                have hi : 2 * d + (i - 2 * d) = i := by omega
                simp only [hlt, hnot, ↓reduceIte, ↓reduceDIte]
                conv_lhs => rw [← hi]
                conv_rhs => rw [← hi]
                rw [extend4_z _ _ _ _ h3, extend4_z _ _ _ _ h3]
              · by_cases h4 : i - (2 * d + m) < k
                · have hlt1 : ¬i < 2 * d + m := by omega
                  have hlt2 : i < 2 * d + m + k := by omega
                  have hrng : 2 * d + m + 1 ≤ i + 1 ∧ i + 1 < 2 * d + m + 1 + k := by omega
                  have hi : 2 * d + m + (i - (2 * d + m)) = i := by omega
                  simp only [hlt1, hlt2, ↓reduceIte]
                  rw [dite_eq_left_of_eq_true (eq_true hrng)]
                  conv_rhs => rw [← hi]
                  rw [extend4_w _ _ _ _ (by omega : i - (2 * d + m) < k + 1)]
                  have hidx : (⟨i - (2 * d + m), by omega⟩ : Fin (k + 1)) =
                      (⟨i - (2 * d + m), h4⟩ : Fin k).castSucc := rfl
                  rw [hidx, Fin.snoc_castSucc]
                  congr 1; ext; dsimp; omega
                · by_cases h5 : i = 2 * d + m + k
                  · subst h5
                    have hlt1 : ¬2 * d + m + k < 2 * d + m := by omega
                    have hlt2 : ¬2 * d + m + k < 2 * d + m + k := by omega
                    have hnot : ¬(2 * d + m + 1 ≤ 2 * d + m ∧ 2 * d + m < 2 * d + m + 1 + k) := by
                      omega
                    simp only [hlt1, hlt2, hnot, ↓reduceIte, ↓reduceDIte]
                    rw [extend4_w _ _ _ _ (by omega : k < k + 1)]
                    have h0 : 2 * d + m + 0 = 2 * d + m := by omega
                    conv_lhs => rw [← h0]
                    rw [extend4_w _ _ _ _ (by omega : 0 < 1)]
                    have hlast : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
                    rw [hlast, Fin.snoc_last]
                  · have hlt1 : ¬i < 2 * d + m := by omega
                    have hlt2 : ¬i < 2 * d + m + k := by omega
                    have hnot : ¬(2 * d + m + 1 ≤ i ∧ i < 2 * d + m + 1 + k) := by omega
                    simp only [hlt1, hlt2, h5, hnot, ↓reduceIte, ↓reduceDIte]
                    rw [extend4_ge _ _ _ _ (by omega), extend4_ge _ _ _ _ (by omega)]
        have hcomp : ∀ wInit : Fin k → ℤ,
            (LIAModAtom.eval (fun i =>
              if h : 2 * d + m + 1 ≤ i ∧ i < 2 * d + m + 1 + k then
                wInit ⟨i - (2 * d + m + 1), by omega⟩
              else extend4 x y z (fun _ : Fin 1 => wLast) i) ∘ LIAModAtom.rename rot) =
            LIAModAtom.eval (extend4 x y z (Fin.snoc wInit wLast)) := fun wInit => by
          funext atom
          simp only [Function.comp_apply, LIAModAtom.eval_rename]
          exact congrArg (fun f => atom.eval f) (hfun wInit)
        constructor <;> rintro ⟨wInit, hw⟩ <;> refine ⟨wInit, ?_⟩
        · rw [← hθ, ← hcomp wInit]; exact hw
        · rw [← hθ] at hw; rw [hcomp wInit]; exact hw
      have hcl₁ : HasInfiniteClique (fun x y : Fin d → ℤ =>
          ∃ wLast : ℤ, φ₁.eval LIAModAtom.eval (extend4 x y z (fun _ : Fin 1 => wLast))) := by
        obtain ⟨a, ha_inj, ha_edge⟩ := hcl
        refine ⟨a, ha_inj, fun i j hij => ?_⟩
        obtain ⟨w, hw⟩ := ha_edge hij
        refine ⟨w (Fin.last k), (hφ₁_eval _ _ _).mpr ⟨Fin.init w, ?_⟩⟩
        rwa [Fin.snoc_init_self]
      obtain ⟨seq1, hseq1_inj, hseq1_edge⟩ := (ramsey_exists_presburger_single φ₁ z).mp hcl₁
      let pack : (Fin d → ℤ) × ℤ × ℤ → (Fin (d + 2) → ℤ) := fun p i =>
        if h : i.val < d then p.1 ⟨i.val, h⟩
        else if i.val = d then p.2.1
        else p.2.2
      let σ : ℕ → LinExpr := fun i =>
        if i < d then .var i
        else if i < 2 * d then .var ((d + 2) + (i - d))
        else if i < 2 * d + m then .var (2 * (d + 2) + (i - 2 * d))
        else if i < 2 * d + m + k then .var (2 * (d + 2) + m + (i - (2 * d + m)))
        else if i = 2 * d + m + k then (LinExpr.var d).add (LinExpr.var ((d + 2) + (d + 1)))
        else .ofConst 0
      let neqXY : BoolFormula LIAModAtom :=
        BoolFormula.disjList ((List.finRange d).map fun i =>
          .not (.atom (.eq ((LinExpr.var i.val).sub (.var ((d + 2) + i.val))))))
      let φ₂ : FOFormula LIAModAtom :=
        .qf (.and (θ.map (LIAModAtom.substAll σ)) neqXY)
      have hφ₂_eval : ∀ (x' y' : Fin (d + 2) → ℤ) (wInit : Fin k → ℤ),
          φ₂.eval LIAModAtom.eval (extend4 x' y' z wInit) ↔
            φ.eval LIAModAtom.eval (extend4 (fun i : Fin d => x' ⟨i.val, by omega⟩)
              (fun i : Fin d => y' ⟨i.val, by omega⟩) z
              (Fin.snoc wInit (x' ⟨d, by omega⟩ + y' ⟨d + 1, by omega⟩))) ∧
              (fun i : Fin d => x' ⟨i.val, by omega⟩) ≠
                (fun i : Fin d => y' ⟨i.val, by omega⟩) := by
        intro x' y' wInit
        simp only [φ₂, FOFormula.eval_qf, BoolFormula.eval_and, BoolFormula.eval_map, ← hθ]
        refine and_congr ?_ ?_
        · have hsub : (fun v => (σ v).eval (extend4 x' y' z wInit)) =
              extend4 (fun i : Fin d => x' ⟨i.val, by omega⟩)
                (fun i : Fin d => y' ⟨i.val, by omega⟩) z
                (Fin.snoc wInit (x' ⟨d, by omega⟩ + y' ⟨d + 1, by omega⟩)) := by
            funext i
            simp only [σ]
            by_cases h1 : i < d
            · simp [h1, extend4_x _ _ _ _ (by omega : i < d + 2)]
            · by_cases h2 : i < 2 * d
              · have h2' : i - d < d := by omega
                have hi : d + (i - d) = i := by omega
                simp only [h1, h2, ↓reduceIte, LinExpr.eval_var]
                rw [extend4_y _ _ _ _ (by omega : i - d < d + 2)]
                conv_rhs => rw [← hi]
                rw [extend4_y _ _ _ _ h2']
              · by_cases h3 : i < 2 * d + m
                · have h3' : i - 2 * d < m := by omega
                  have hi : 2 * d + (i - 2 * d) = i := by omega
                  simp only [h1, h2, h3, ↓reduceIte, LinExpr.eval_var]
                  rw [extend4_z _ _ _ _ h3']
                  conv_rhs => rw [← hi]
                  rw [extend4_z _ _ _ _ h3']
                · by_cases h4 : i < 2 * d + m + k
                  · have h4' : i - (2 * d + m) < k := by omega
                    have hi : 2 * d + m + (i - (2 * d + m)) = i := by omega
                    simp only [h1, h2, h3, h4, ↓reduceIte, LinExpr.eval_var]
                    rw [extend4_w _ _ _ _ h4']
                    conv_rhs => rw [← hi]
                    rw [extend4_w _ _ _ _ (by omega : i - (2 * d + m) < k + 1)]
                    have hidx : (⟨i - (2 * d + m), by omega⟩ : Fin (k + 1)) =
                        (⟨i - (2 * d + m), h4'⟩ : Fin k).castSucc := rfl
                    rw [hidx, Fin.snoc_castSucc]
                  · by_cases h5 : i = 2 * d + m + k
                    · subst h5
                      simp only [h1, h2, h3, h4, ↓reduceIte, LinExpr.eval_add, LinExpr.eval_var]
                      rw [extend4_x _ _ _ _ (by omega : d < d + 2),
                        extend4_y _ _ _ _ (by omega : d + 1 < d + 2),
                        extend4_w _ _ _ _ (by omega : k < k + 1)]
                      have hlast : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
                      rw [hlast, Fin.snoc_last]
                    · simp only [h1, h2, h3, h4, h5, ↓reduceIte, LinExpr.eval_ofConst,
                      Int.cast_zero]
                      rw [extend4_ge _ _ _ _ (by omega)]
          have hcomp : (LIAModAtom.eval (extend4 x' y' z wInit) ∘ LIAModAtom.substAll σ) =
              LIAModAtom.eval (extend4 (fun i : Fin d => x' ⟨i.val, by omega⟩)
                (fun i : Fin d => y' ⟨i.val, by omega⟩) z
                (Fin.snoc wInit (x' ⟨d, by omega⟩ + y' ⟨d + 1, by omega⟩))) := by
            funext atom
            simp only [Function.comp_apply, LIAModAtom.eval_substAll, hsub]
          rw [hcomp]
        · simp only [neqXY, BoolFormula.eval_disjList, List.mem_map, List.mem_finRange, true_and]
          constructor
          · rintro ⟨_, ⟨i, rfl⟩, hi⟩ heq
            simp only [BoolFormula.eval_atom, BoolFormula.eval_not, LIAModAtom.eval_eq,
              LinExpr.eval_sub, LinExpr.eval_var,
              extend4_x _ _ _ _ (by omega : i.val < d + 2),
              extend4_y _ _ _ _ (by omega : i.val < d + 2), sub_eq_zero] at hi
            exact hi (congrFun heq i)
          · intro hne
            have hex : ∃ i : Fin d, x' ⟨i.val, by omega⟩ ≠ y' ⟨i.val, by omega⟩ := by
              by_contra hall
              push Not at hall
              exact hne (funext hall)
            obtain ⟨i, hi⟩ := hex
            refine ⟨_, ⟨i, rfl⟩, ?_⟩
            simp [LinExpr.eval_sub, LinExpr.eval_var,
              extend4_x _ _ _ _ (by omega : i.val < d + 2),
              extend4_y _ _ _ _ (by omega : i.val < d + 2), sub_eq_zero, hi]
      have hcl₂ : HasInfiniteClique (fun x' y' : Fin (d + 2) → ℤ =>
          ∃ wInit : Fin k → ℤ, φ₂.eval LIAModAtom.eval (extend4 x' y' z wInit)) := by
        refine ⟨fun i => pack (seq1 i), ?_, fun i j hij => ?_⟩
        · intro i j heq
          apply hseq1_inj
          ext1
          · funext l
            have h := congrFun heq ⟨l.val, by omega⟩
            simpa [pack, l.isLt] using h
          · ext1
            · have h := congrFun heq ⟨d, by omega⟩
              simpa [pack] using h
            · have h := congrFun heq ⟨d + 1, by omega⟩
              simpa [pack] using h
        · obtain ⟨hφ₁_ij, hne_ij⟩ := hseq1_edge hij
          obtain ⟨wInit, hwInit⟩ := (hφ₁_eval _ _ _).mp hφ₁_ij
          refine ⟨wInit, (hφ₂_eval _ _ _).mpr ?_⟩
          have hp1 : (fun l : Fin d => pack (seq1 i) ⟨l.val, by omega⟩) = (seq1 i).1 := by
            funext l; simp [pack, l.isLt]
          have hp2 : (fun l : Fin d => pack (seq1 j) ⟨l.val, by omega⟩) = (seq1 j).1 := by
            funext l; simp [pack, l.isLt]
          have hpd1 : pack (seq1 i) ⟨d, by omega⟩ = (seq1 i).2.1 := by simp [pack]
          have hpd2 : pack (seq1 j) ⟨d + 1, by omega⟩ = (seq1 j).2.2 := by simp [pack]
          dsimp only
          rw [hp1, hp2, hpd1, hpd2]
          exact ⟨hwInit, hne_ij⟩
      obtain ⟨seq2, _, hseq2_edge⟩ := (ih φ₂).mp hcl₂
      let unpack : (Fin (d + 2) → ℤ) × (Fin k → ℤ) × (Fin k → ℤ) →
          (Fin d → ℤ) × (Fin (k + 1) → ℤ) × (Fin (k + 1) → ℤ) := fun p =>
        (fun i => p.1 ⟨i.val, by omega⟩,
         Fin.snoc (α := fun _ => ℤ) p.2.1 (p.1 ⟨d, by omega⟩),
         Fin.snoc (α := fun _ => ℤ) p.2.2 (p.1 ⟨d + 1, by omega⟩))
      refine ⟨fun i => unpack (seq2 i), ?_, fun i j hij => ?_⟩
      · intro i j heq
        have h1 : (unpack (seq2 i)).1 = (unpack (seq2 j)).1 := congrArg Prod.fst heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ((hφ₂_eval _ _ _).mp (hseq2_edge hlt).1).2 h1
        · exact ((hφ₂_eval _ _ _).mp (hseq2_edge hgt).1).2 h1.symm
      · obtain ⟨hφ₂_ij, _⟩ := hseq2_edge hij
        obtain ⟨hφ_ij, hne_ij⟩ := (hφ₂_eval _ _ _).mp hφ₂_ij
        refine ⟨?_, hne_ij⟩
        have hsnoc_add :
            Fin.snoc (α := fun _ => ℤ) (seq2 i).2.1 ((seq2 i).1 ⟨d, by omega⟩) +
            Fin.snoc (α := fun _ => ℤ) (seq2 j).2.2 ((seq2 j).1 ⟨d + 1, by omega⟩) =
            Fin.snoc (α := fun _ => ℤ) ((seq2 i).2.1 + (seq2 j).2.2)
              ((seq2 i).1 ⟨d, by omega⟩ + (seq2 j).1 ⟨d + 1, by omega⟩) := by
          funext l
          refine Fin.lastCases ?_ (fun r => ?_) l <;> simp
        simpa only [unpack, hsnoc_add] using hφ_ij
    · rintro ⟨seq, _, hseq_edge⟩
      refine ⟨fun i => (seq i).1, ?_, fun i j hij => ⟨(seq i).2.1 + (seq j).2.2,
        (hseq_edge hij).1⟩⟩
      intro i j heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hseq_edge hlt).2 heq
      · exact (hseq_edge hgt).2 heq.symm

/-- Specialization of **Theorem `thm:qe-presburger`** (`main.tex:866-871`) to `RamseyLinInput`
over `ℤ`. -/
theorem ramsey_exists_presburger_ex (inp : RamseyLinInput) (z : Fin inp.numFree → ℤ) :
    inp.Holds ℤ z ↔
    HasInfiniteClique (fun p q : (Fin inp.dim → ℤ) × (Fin inp.numBound → ℤ) ×
        (Fin inp.numBound → ℤ) =>
      inp.body.eval (LinAtom.eval (extend4 p.1 q.1 z (p.2.1 + q.2.2))) ∧ p.1 ≠ q.1) := by
  have h := ramsey_exists_presburger (d := inp.dim) (m := inp.numFree) (n := inp.numBound)
    (.qf (inp.body.map LIAModAtom.ofLinAtom)) z
  have hcomp : ∀ val : ℕ → ℤ,
      LIAModAtom.eval val ∘ LIAModAtom.ofLinAtom = LinAtom.eval val := fun val =>
    funext fun a => propext (LIAModAtom.eval_ofLinAtom val a)
  simpa only [RamseyLinInput.holds_iff, FOFormula.eval_qf, BoolFormula.eval_map, hcomp] using h

end Papers.arxiv_2311_04031
