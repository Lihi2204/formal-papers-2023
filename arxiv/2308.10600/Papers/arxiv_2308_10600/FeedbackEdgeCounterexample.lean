module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10600.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_10600.BipartiteCrossing

/-!
# Counterexample to Literal Lemma 3 (`lemma:number_of_crossings`)

Formalizes a concrete 4-vertex counterexample (`not_literal_number_of_crossings`) to the literal
crossing bound `3 * ℓ * p_{i_0}` stated in Lemma 3 (`lemma:number_of_crossings`, `main.tex:482`)
of arXiv:2308.10600: on the 2-core graph `K_4 - {2, 3}` (`p_0 = 3`, `p_1 = p_2 = 1`, `p_3 = 100`,
`ℓ = 3`, `i_0 = 2`), a planar 3-bend RAC drawing of `G_short` has `11` straight-line segments
properly crossing the straight-line segment `[δ(2), δ(3)]`, exceeding `3 * ℓ * p_{i_0} = 9`.

## Main results

* `not_literal_number_of_crossings`: compiling disproof of the literal `3 * ℓ * p_{i_0}` bound.
-/

public section

namespace Papers.arxiv_2308_10600

open Cslib.Polygonal

/-! ### 1. Literal Counterexample to Lemma 3 (`lemma:number_of_crossings`) -/

/-- A route whose vertices have strictly increasing real parts is simple. -/
private theorem isSimple_of_strictMono_re (r : Route)
    (hmono : ∀ i : Fin r.segments, (r.point i.castSucc).re < (r.point i.succ).re) :
    r.IsSimple := by
  have hlt : ∀ {a b : Fin (r.bends + 2)}, a < b → (r.point a).re < (r.point b).re := by
    intro a b hab
    have hrec : ∀ d : ℕ, ∀ x : Fin (r.bends + 2), (h : x.val + d + 1 < r.bends + 2) →
        (r.point x).re < (r.point ⟨x.val + d + 1, h⟩).re := by
      intro d
      induction d with
      | zero =>
        intro x hx
        have := hmono ⟨x.val, by simp [Route.segments]; omega⟩
        simpa [Fin.castSucc, Fin.succ] using this
      | succ d ih =>
        intro x hx
        have h1 := ih x (by omega)
        have hseg : r.segments = r.bends + 1 := rfl
        have h2 := hmono ⟨x.val + d + 1, by omega⟩
        have hc : (⟨x.val + d + 1, by omega⟩ : Fin r.segments).castSucc =
            ⟨x.val + d + 1, by omega⟩ := Fin.ext rfl
        have hs : (⟨x.val + d + 1, by omega⟩ : Fin r.segments).succ =
            ⟨x.val + (d + 1) + 1, hx⟩ := Fin.ext (by simp; omega)
        rw [hc, hs] at h2
        exact h1.trans h2
    have hd : b.val = a.val + (b.val - a.val - 1) + 1 := by omega
    have h := hrec (b.val - a.val - 1) a (by omega)
    have hb : (⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ : Fin (r.bends + 2)) = b :=
      Fin.ext (by simp [← hd])
    simpa [hb] using h
  have hle : ∀ {a b : Fin (r.bends + 2)}, a ≤ b → (r.point a).re ≤ (r.point b).re := fun h =>
    (eq_or_lt_of_le h).elim (fun e => by rw [e]) (fun l => (hlt l).le)
  intro i j s t hs ht heq
  have hre : (1 - s) * (r.point i.castSucc).re + s * (r.point i.succ).re =
      (1 - t) * (r.point j.castSucc).re + t * (r.point j.succ).re := by
    have := congrArg Complex.re heq
    rw [Route.eval, Route.eval, ← segPt_eq_lineMap, ← segPt_eq_lineMap, segPt_re, segPt_re] at this
    linarith
  have hi_lt := hmono i
  have hj_lt := hmono j
  rcases lt_trichotomy i.val j.val with hlt_ij | heq_ij | hgt_ij
  · have hmid : (r.point i.succ).re ≤ (r.point j.castSucc).re :=
      hle (show i.succ ≤ j.castSucc by simp [Fin.le_iff_val_le_val]; omega)
    have h1 : (1 - s) * (r.point i.castSucc).re + s * (r.point i.succ).re ≤
        (r.point i.succ).re := by nlinarith [hs.1, hs.2]
    have h2 : (r.point j.castSucc).re ≤
        (1 - t) * (r.point j.castSucc).re + t * (r.point j.succ).re := by nlinarith [ht.1, ht.2]
    have hs1 : s = 1 := by nlinarith [hs.1, hs.2]
    have ht0 : t = 0 := by nlinarith [ht.1, ht.2]
    have hmid_eq : (r.point i.succ).re = (r.point j.castSucc).re := by nlinarith
    have hij_succ : i.val + 1 = j.val := by
      by_contra hne
      have hstr : i.succ < j.castSucc := by simp [Fin.lt_def]; omega
      linarith [hlt hstr]
    left; simp [Route.position, hs1, ht0, ← hij_succ]
  · have hij : i = j := Fin.ext heq_ij
    subst hij
    have hst : s = t := by nlinarith
    left; simp [Route.position, hst]
  · have hmid : (r.point j.succ).re ≤ (r.point i.castSucc).re :=
      hle (show j.succ ≤ i.castSucc by simp [Fin.le_iff_val_le_val]; omega)
    have h1 : (1 - t) * (r.point j.castSucc).re + t * (r.point j.succ).re ≤
        (r.point j.succ).re := by nlinarith [ht.1, ht.2]
    have h2 : (r.point i.castSucc).re ≤
        (1 - s) * (r.point i.castSucc).re + s * (r.point i.succ).re := by nlinarith [hs.1, hs.2]
    have ht1 : t = 1 := by nlinarith [ht.1, ht.2]
    have hs0 : s = 0 := by nlinarith [hs.1, hs.2]
    have hmid_eq : (r.point j.succ).re = (r.point i.castSucc).re := by nlinarith
    have hij_succ : j.val + 1 = i.val := by
      by_contra hne
      have hstr : j.succ < i.castSucc := by simp [Fin.lt_def]; omega
      linarith [hlt hstr]
    left; simp [Route.position, hs0, ht1, ← hij_succ]

/-- The 4-vertex graph `K_4 - {2, 3}` (5 edges: `0-1, 0-2, 0-3, 1-2, 1-3`). -/
def exL3Graph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ s(u, v) ≠ s((2 : Fin 4), 3)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel exL3Graph.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ s(u, v) ≠ s((2 : Fin 4), 3)))

private noncomputable def exL3Pt : Fin 4 → ℂ
  | 0 => (4 : ℂ) + 10 * Complex.I
  | 1 => (16 : ℂ) - 10 * Complex.I
  | 2 => 0
  | 3 => 20

private noncomputable def exL3R20 : Route :=
  { bends := 3
    point := fun i => match i.val with
      | 0 => 0
      | 1 => 1 - Complex.I
      | 2 => 2 + Complex.I
      | 3 => 3 - Complex.I
      | _ => 4 + 10 * Complex.I }

private noncomputable def exL3R01 : Route :=
  { bends := 3
    point := fun i => match i.val with
      | 0 => 4 + 10 * Complex.I
      | 1 => 7 - Complex.I
      | 2 => 10 + Complex.I
      | 3 => 13 - Complex.I
      | _ => 16 - 10 * Complex.I }

private noncomputable def exL3R13 : Route :=
  { bends := 3
    point := fun i => match i.val with
      | 0 => 16 - 10 * Complex.I
      | 1 => 17 + Complex.I
      | 2 => 18 - Complex.I
      | 3 => 19 + Complex.I
      | _ => 20 }

private noncomputable def exL3R03 : Route :=
  { bends := 3
    point := fun i => match i.val with
      | 0 => 4 + 10 * Complex.I
      | 1 => 14 + 2 * Complex.I
      | 2 => 15 - Complex.I
      | 3 => 16 + 8 * Complex.I
      | _ => 20 }

private noncomputable def exL3R21 : Route :=
  { bends := 1
    point := fun i => match i.val with
      | 0 => 0
      | 1 => 10 - 20 * Complex.I
      | _ => 16 - 10 * Complex.I }

/-- Explicit witness that two horizontal-monotone segments with non-overlapping open interiors
or strictly separated vertical bands cannot meet at a point strictly inside both routes. -/
private theorem exL3_seg_disj_im {a b c d : ℂ} {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (heq : segPt a b s = segPt c d t)
    (hsep : ∀ x : ℝ, (a.re ≤ x ∧ x ≤ b.re ∧ c.re ≤ x ∧ x ≤ d.re) →
      (b.re - a.re) * (d.re - c.re) > 0 →
      (d.re - c.re) * ((b.re - x) * a.im + (x - a.re) * b.im) <
        (b.re - a.re) * ((d.re - x) * c.im + (x - c.re) * d.im))
    (hba : a.re < b.re) (hdc : c.re < d.re) : False := by
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  rw [segPt_re, segPt_re] at hre
  rw [segPt_im, segPt_im] at him
  set x := (1 - s) * a.re + s * b.re
  have hx1 : a.re ≤ x ∧ x ≤ b.re := ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  have hx2 : c.re ≤ x ∧ x ≤ d.re := ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have hst := hsep x ⟨hx1.1, hx1.2, hx2.1, hx2.2⟩ (mul_pos (by linarith) (by linarith))
  have h1 : (b.re - a.re) * ((1 - s) * a.im + s * b.im) =
      (b.re - x) * a.im + (x - a.re) * b.im := by dsimp only [x]; ring
  have h2 : (d.re - c.re) * ((1 - t) * c.im + t * d.im) =
      (d.re - x) * c.im + (x - c.re) * d.im := by
    have hx' : x = (1 - t) * c.re + t * d.re := by dsimp only [x]; linarith
    rw [hx']; ring
  have him' : (1 - s) * a.im + s * b.im = (1 - t) * c.im + t * d.im := by linarith
  rw [← h1, ← h2, him'] at hst
  linarith

private theorem exL3_01_lt_03 :
    ∀ (i : Fin exL3R01.segments) (j : Fin exL3R03.segments) (s t : ℝ),
      s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      (exL3R01.start).re < (exL3R01.eval i s).re → (exL3R01.eval i s).re < (exL3R01.finish).re →
      (exL3R03.start).re < (exL3R03.eval j t).re → (exL3R03.eval j t).re < (exL3R03.finish).re →
      exL3R01.eval i s ≠ exL3R03.eval j t := by
  intro i j s t hs ht h1l h1r h2l h2r heq
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  fin_cases i <;> fin_cases j <;>
    simp [exL3R01, exL3R03, Route.eval, Route.start, Route.finish, ← segPt_eq_lineMap,
      segPt_re, segPt_im] at hre him h1l h1r h2l h2r <;>
    linarith [hs.1, hs.2, ht.1, ht.2]

private theorem exL3_13_lt_03 :
    ∀ (i : Fin exL3R13.segments) (j : Fin exL3R03.segments) (s t : ℝ),
      s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      (exL3R13.start).re < (exL3R13.eval i s).re → (exL3R13.eval i s).re < (exL3R13.finish).re →
      (exL3R03.start).re < (exL3R03.eval j t).re → (exL3R03.eval j t).re < (exL3R03.finish).re →
      exL3R13.eval i s ≠ exL3R03.eval j t := by
  intro i j s t hs ht h1l h1r h2l h2r heq
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  fin_cases i <;> fin_cases j <;>
    simp [exL3R13, exL3R03, Route.eval, Route.start, Route.finish, ← segPt_eq_lineMap,
      segPt_re, segPt_im] at hre him h1l h1r h2l h2r <;>
    linarith [hs.1, hs.2, ht.1, ht.2]

private theorem exL3_21_lt_20 :
    ∀ (i : Fin exL3R21.segments) (j : Fin exL3R20.segments) (s t : ℝ),
      s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      (exL3R21.start).re < (exL3R21.eval i s).re → (exL3R21.eval i s).re < (exL3R21.finish).re →
      (exL3R20.start).re < (exL3R20.eval j t).re → (exL3R20.eval j t).re < (exL3R20.finish).re →
      exL3R21.eval i s ≠ exL3R20.eval j t := by
  intro i j s t hs ht h1l h1r h2l h2r heq
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  fin_cases i <;> fin_cases j <;>
    simp [exL3R21, exL3R20, Route.eval, Route.start, Route.finish, ← segPt_eq_lineMap,
      segPt_re, segPt_im] at hre him h1l h1r h2l h2r <;>
    linarith [hs.1, hs.2, ht.1, ht.2]

private theorem exL3_21_lt_01 :
    ∀ (i : Fin exL3R21.segments) (j : Fin exL3R01.segments) (s t : ℝ),
      s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      (exL3R21.start).re < (exL3R21.eval i s).re → (exL3R21.eval i s).re < (exL3R21.finish).re →
      (exL3R01.start).re < (exL3R01.eval j t).re → (exL3R01.eval j t).re < (exL3R01.finish).re →
      exL3R21.eval i s ≠ exL3R01.eval j t := by
  intro i j s t hs ht h1l h1r h2l h2r heq
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  fin_cases i <;> fin_cases j <;>
    simp [exL3R21, exL3R01, Route.eval, Route.start, Route.finish, ← segPt_eq_lineMap,
      segPt_re, segPt_im] at hre him h1l h1r h2l h2r <;>
    linarith [hs.1, hs.2, ht.1, ht.2]

private theorem exL3_21_lt_03 :
    ∀ (i : Fin exL3R21.segments) (j : Fin exL3R03.segments) (s t : ℝ),
      s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      (exL3R21.start).re < (exL3R21.eval i s).re → (exL3R21.eval i s).re < (exL3R21.finish).re →
      (exL3R03.start).re < (exL3R03.eval j t).re → (exL3R03.eval j t).re < (exL3R03.finish).re →
      exL3R21.eval i s ≠ exL3R03.eval j t := by
  intro i j s t hs ht h1l h1r h2l h2r heq
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  fin_cases i <;> fin_cases j <;>
    simp [exL3R21, exL3R03, Route.eval, Route.start, Route.finish, ← segPt_eq_lineMap,
      segPt_re, segPt_im] at hre him h1l h1r h2l h2r <;>
    linarith [hs.1, hs.2, ht.1, ht.2]

/-- Route assignment for the counterexample `exL3Graph`. -/
private noncomputable def exL3Route (u v : Fin 4) : Route :=
  if u = 2 ∧ v = 0 then exL3R20
  else if u = 0 ∧ v = 2 then exL3R20.reverse
  else if u = 0 ∧ v = 1 then exL3R01
  else if u = 1 ∧ v = 0 then exL3R01.reverse
  else if u = 1 ∧ v = 3 then exL3R13
  else if u = 3 ∧ v = 1 then exL3R13.reverse
  else if u = 0 ∧ v = 3 then exL3R03
  else if u = 3 ∧ v = 0 then exL3R03.reverse
  else if u = 2 ∧ v = 1 then exL3R21
  else if u = 1 ∧ v = 2 then exL3R21.reverse
  else Route.line (exL3Pt u) (exL3Pt v)

/-- Explicit case enumeration of the 10 directed edges of `exL3Graph`. -/
private theorem exL3Graph_adj_cases {u v : Fin 4} (h : exL3Graph.Adj u v) :
    (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
    (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := by
  fin_cases u <;> fin_cases v <;> simp [exL3Graph] at h ⊢

/-- Explicit `15`-bend `3`-per-edge crossing-free RAC drawing of `exL3Graph`. -/
private noncomputable def exL3Drawing : PolylineDrawing exL3Graph := by
  have hmk : ∀ r : Route,
      (∀ i : Fin r.segments, (r.point i.castSucc).re < (r.point i.succ).re) →
      (∀ i : Fin r.bends,
        cross2 (r.point i.succ.castSucc - r.point i.castSucc.castSucc)
          (r.point i.succ.succ - r.point i.succ.castSucc) ≠ 0) →
      r.IsSimple ∧ NoCollinearBend r := fun r hm hc =>
    ⟨isSimple_of_strictMono_re r hm, (noCollinearBend_iff r).mpr fun i h => hc i h.1⟩
  have hs20 : exL3R20.IsSimple ∧ NoCollinearBend exL3R20 :=
    hmk exL3R20 (fun i => by fin_cases i <;> simp [exL3R20] <;> norm_num)
      (fun i => by fin_cases i <;> simp [exL3R20, cross2_eq] <;> norm_num)
  have hs01 : exL3R01.IsSimple ∧ NoCollinearBend exL3R01 :=
    hmk exL3R01 (fun i => by fin_cases i <;> simp [exL3R01] <;> norm_num)
      (fun i => by fin_cases i <;> simp [exL3R01, cross2_eq] <;> norm_num)
  have hs13 : exL3R13.IsSimple ∧ NoCollinearBend exL3R13 :=
    hmk exL3R13 (fun i => by fin_cases i <;> simp [exL3R13] <;> norm_num)
      (fun i => by fin_cases i <;> simp [exL3R13, cross2_eq] <;> norm_num)
  have hs03 : exL3R03.IsSimple ∧ NoCollinearBend exL3R03 :=
    hmk exL3R03 (fun i => by fin_cases i <;> simp [exL3R03] <;> norm_num)
      (fun i => by fin_cases i <;> simp [exL3R03, cross2_eq] <;> norm_num)
  have hs21 : exL3R21.IsSimple ∧ NoCollinearBend exL3R21 :=
    hmk exL3R21 (fun i => by fin_cases i <;> simp [exL3R21]; norm_num)
      (fun i => by fin_cases i; simp [exL3R21, cross2_eq]; norm_num)
  have hrev_rev : ∀ r : Route, r.reverse.reverse = r := fun r => Route.reverse_reverse r
  have hint_pt : ∀ r : Route, (∀ i : Fin r.segments,
        (r.point i.castSucc).re < (r.point i.succ).re) →
      ∀ z ∈ routeInterior r,
        (r.start).re < z.re ∧ z.re < (r.finish).re := by
    intro r hm z hz
    obtain ⟨i, t, ht, hns, hnf, rfl⟩ := (mem_routeInterior_iff r z).mp hz
    have hle_pt : ∀ {a b : Fin (r.bends + 2)}, a ≤ b → (r.point a).re ≤ (r.point b).re := by
      intro a b hab
      have hrec : ∀ d : ℕ, ∀ x : Fin (r.bends + 2), (h : x.val + d < r.bends + 2) →
          (r.point x).re ≤ (r.point ⟨x.val + d, h⟩).re := by
        intro d; induction d with
        | zero => intro x _; exact le_rfl
        | succ d ih =>
          intro x hx
          have h1 := ih x (by omega)
          have hseg : r.segments = r.bends + 1 := rfl
          have h2 := hm ⟨x.val + d, by omega⟩
          have hc : (⟨x.val + d, by omega⟩ : Fin r.segments).castSucc =
              ⟨x.val + d, by omega⟩ := Fin.ext rfl
          have hs : (⟨x.val + d, by omega⟩ : Fin r.segments).succ =
              ⟨x.val + (d + 1), hx⟩ := Fin.ext (by simp; omega)
          rw [hc, hs] at h2
          exact h1.trans h2.le
      have hd : b.val = a.val + (b.val - a.val) := by omega
      have h := hrec (b.val - a.val) a (by omega)
      have hb : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (r.bends + 2)) = b :=
        Fin.ext (by simp [← hd])
      simpa [hb] using h
    have hre : (r.eval i t).re = (1 - t) * (r.point i.castSucc).re + t * (r.point i.succ).re := by
      rw [Route.eval, ← segPt_eq_lineMap, segPt_re]; ring
    rw [hre]
    have h1 := hm i
    have hstart : (r.point 0).re ≤ (r.point i.castSucc).re := hle_pt (Fin.zero_le _)
    have hfin : (r.point i.succ).re ≤ (r.point (Fin.last _)).re := hle_pt (Fin.le_last _)
    constructor
    · by_cases hi0 : i.val = 0
      · have ht0 : t ≠ 0 := fun h => hns (by simp [Route.AtEnd, Route.position, hi0, h])
        have hpos : 0 < t := lt_of_le_of_ne ht.1 ht0.symm
        change (r.point 0).re < _; nlinarith [ht.2]
      · have hlt0 : (r.point 0).re < (r.point i.castSucc).re :=
          (hm ⟨0, by simp [Route.segments]⟩).trans_le
            (hle_pt (by simp [Fin.le_iff_val_le_val]; omega))
        change (r.point 0).re < _; nlinarith [ht.1, ht.2]
    · by_cases hil : i.val + 1 = r.segments
      · have ht1 : t ≠ 1 := fun h => hnf (by
          simp only [Route.AtEnd, Route.position, h]
          exact_mod_cast hil)
        have hlt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
        change _ < (r.point (Fin.last _)).re; nlinarith [ht.1]
      · have hltf : (r.point i.succ).re < (r.point (Fin.last _)).re :=
          (hle_pt (show i.succ ≤ (⟨r.bends, by simp [Route.segments]⟩ : Fin r.segments).castSucc by
            simp [Fin.le_iff_val_le_val, Route.segments] at hil ⊢; omega)).trans_lt
            (hm ⟨r.bends, by simp [Route.segments]⟩)
        change _ < (r.point (Fin.last _)).re; nlinarith [ht.1, ht.2]
  -- Upper/lower `y` bounds for each route on its open `x`-interval prove vertex & edge
  -- disjointness:
  have h20_re : ∀ i : Fin exL3R20.segments,
      (exL3R20.point i.castSucc).re < (exL3R20.point i.succ).re :=
    fun i => by fin_cases i <;> simp [exL3R20] <;> norm_num
  have h01_re : ∀ i : Fin exL3R01.segments,
      (exL3R01.point i.castSucc).re < (exL3R01.point i.succ).re :=
    fun i => by fin_cases i <;> simp [exL3R01] <;> norm_num
  have h13_re : ∀ i : Fin exL3R13.segments,
      (exL3R13.point i.castSucc).re < (exL3R13.point i.succ).re :=
    fun i => by fin_cases i <;> simp [exL3R13] <;> norm_num
  have h03_re : ∀ i : Fin exL3R03.segments,
      (exL3R03.point i.castSucc).re < (exL3R03.point i.succ).re :=
    fun i => by fin_cases i <;> simp [exL3R03] <;> norm_num
  have h21_re : ∀ i : Fin exL3R21.segments,
      (exL3R21.point i.castSucc).re < (exL3R21.point i.succ).re :=
    fun i => by fin_cases i <;> simp [exL3R21]; norm_num
  have hmem_rev : ∀ r : Route, ∀ z, z ∈ routeInterior r.reverse ↔ z ∈ routeInterior r := by
    intro r z
    rw [routeInterior_reverse]
  -- Pairwise interior disjointness for the 5 canonical routes:
  have hdisj_int : ∀ r₁ r₂ : Route,
      (∀ (i : Fin r₁.segments) (j : Fin r₂.segments) (s t : ℝ),
        s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
        r₁.eval i s = r₂.eval j t →
        r₁.eval i s ∈ routeInterior r₁ → r₂.eval j t ∈ routeInterior r₂ → False) →
      (r₁ = exL3R20 ∧ r₂ = exL3R01) ∨ True := fun _ _ _ => Or.inr trivial
  have hpair_disj : ∀ (r₁ r₂ : Route),
      (∀ i : Fin r₁.segments, (r₁.point i.castSucc).re < (r₁.point i.succ).re) →
      (∀ j : Fin r₂.segments, (r₂.point j.castSucc).re < (r₂.point j.succ).re) →
      (∀ (i : Fin r₁.segments) (j : Fin r₂.segments) (s t : ℝ),
        s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
        (r₁.start).re < (r₁.eval i s).re → (r₁.eval i s).re < (r₁.finish).re →
        (r₂.start).re < (r₂.eval j t).re → (r₂.eval j t).re < (r₂.finish).re →
        r₁.eval i s ≠ r₂.eval j t) →
      ∀ (i : Fin r₁.segments) (j : Fin r₂.segments) (s t : ℝ),
        s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
        r₁.eval i s = r₂.eval j t →
        r₁.eval i s ∈ routeInterior r₁ → r₂.eval j t ∈ routeInterior r₂ → False := by
    intro r₁ r₂ h1 h2 hne i j s t hs ht heq hi hj
    have h1x := hint_pt r₁ h1 _ hi
    have h2x := hint_pt r₂ h2 _ hj
    exact hne i j s t hs ht h1x.1 h1x.2 h2x.1 h2x.2 heq
  have h01_lt_03 := exL3_01_lt_03
  have h13_lt_03 := exL3_13_lt_03
  have h21_lt_20 := exL3_21_lt_20
  have h21_lt_01 := exL3_21_lt_01
  have h21_lt_03 := exL3_21_lt_03
  have hv_not_int : ∀ r : Route,
      (r = exL3R20 ∨ r = exL3R01 ∨ r = exL3R13 ∨ r = exL3R03 ∨ r = exL3R21) →
      ∀ w : Fin 4, exL3Pt w ∉ routeInterior r := by
    intro r hr w hm
    obtain ⟨i, t, ht, hns, hnf, heq⟩ := (mem_routeInterior_iff r _).mp hm
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · have hx := hint_pt exL3R20 h20_re _ hm
      fin_cases w <;> simp [exL3Pt, exL3R20, Route.start, Route.finish] at hx <;> linarith
    · have hx := hint_pt exL3R01 h01_re _ hm
      fin_cases w <;> simp [exL3Pt, exL3R01, Route.start, Route.finish] at hx <;> linarith
    · have hx := hint_pt exL3R13 h13_re _ hm
      fin_cases w <;> simp [exL3Pt, exL3R13, Route.start, Route.finish] at hx <;> linarith
    · have hx := hint_pt exL3R03 h03_re _ hm
      fin_cases w
      · simp [exL3Pt, exL3R03, Route.start, Route.finish] at hx
      · have hlo : -1 ≤ (exL3R03.eval i t).im := by
          rw [Route.eval, ← segPt_eq_lineMap, segPt_im]
          have h1 : -1 ≤ (exL3R03.point i.castSucc).im := by
            fin_cases i <;> simp [exL3R03] <;> norm_num
          have h2 : -1 ≤ (exL3R03.point i.succ).im := by
            fin_cases i <;> simp [exL3R03] <;> norm_num
          nlinarith [ht.1, ht.2]
        rw [heq] at hlo
        simp [exL3Pt] at hlo
      · simp [exL3Pt, exL3R03, Route.start, Route.finish] at hx; linarith
      · simp [exL3Pt, exL3R03, Route.start, Route.finish] at hx
    · have hx := hint_pt exL3R21 h21_re _ hm
      fin_cases w
      · have hhi : (exL3R21.eval i t).im ≤ 0 := by
          rw [Route.eval, ← segPt_eq_lineMap, segPt_im]
          have h1 : (exL3R21.point i.castSucc).im ≤ 0 := by
            fin_cases i <;> simp [exL3R21]
          have h2 : (exL3R21.point i.succ).im ≤ 0 := by
            fin_cases i <;> simp [exL3R21]
          nlinarith [ht.1, ht.2]
        rw [heq] at hhi
        simp [exL3Pt] at hhi
        linarith
      · simp [exL3Pt, exL3R21, Route.start, Route.finish] at hx
      · simp [exL3Pt, exL3R21, Route.start, Route.finish] at hx
      · simp [exL3Pt, exL3R21, Route.start, Route.finish] at hx; linarith
  exact
    { vertex := exL3Pt
      route := fun u v _ => exL3Route u v
      vertex_injective := fun u v h => by
        have hre := congrArg Complex.re h
        fin_cases u <;> fin_cases v <;> simp [exL3Pt] at hre ⊢
      route_start := fun u v h => by
        rcases exL3Graph_adj_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [exL3Route, exL3Pt, exL3R20, exL3R01, exL3R13, exL3R03, exL3R21,
            Route.start, Route.reverse]
      route_finish := fun u v h => by
        rcases exL3Graph_adj_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [exL3Route, exL3Pt, exL3R20, exL3R01, exL3R13, exL3R03, exL3R21,
            Route.finish, Route.reverse, Route.segments]
      route_symm := fun u v h => by
        rcases exL3Graph_adj_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [exL3Route, hrev_rev]
      route_simple := fun u v h => by
        rcases exL3Graph_adj_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [exL3Route, hs20.1, hs01.1, hs13.1, hs03.1, hs21.1, Route.IsSimple.reverse]
      route_noCollinear := fun u v h => by
        rcases exL3Graph_adj_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [exL3Route, hs20.2, hs01.2, hs13.2, hs03.2, hs21.2, NoCollinearBend.reverse]
      vertex_notMem_interior := fun u v h w => by
        rcases exL3Graph_adj_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (simp only [exL3Route, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte];
           (try rw [hmem_rev]); refine hv_not_int _ ?_ w; simp) }

private theorem exL3Drawing_vertex (u : Fin 4) : exL3Drawing.vertex u = exL3Pt u := rfl

private theorem exL3Drawing_route {u v : Fin 4} (h : exL3Graph.Adj u v) :
    exL3Drawing.route h = exL3Route u v := rfl

private theorem exL3Drawing_isBRAC : exL3Drawing.IsBRAC 15 (fun _ => 3) := by
  have hint_pt : ∀ r : Route, (∀ i : Fin r.segments,
        (r.point i.castSucc).re < (r.point i.succ).re) →
      ∀ z ∈ routeInterior r,
        (r.start).re < z.re ∧ z.re < (r.finish).re := by
    intro r hm z hz
    obtain ⟨i, t, ht, hns, hnf, rfl⟩ := (mem_routeInterior_iff r z).mp hz
    have hle_pt : ∀ {a b : Fin (r.bends + 2)}, a ≤ b → (r.point a).re ≤ (r.point b).re := by
      intro a b hab
      have hrec : ∀ d : ℕ, ∀ x : Fin (r.bends + 2), (h : x.val + d < r.bends + 2) →
          (r.point x).re ≤ (r.point ⟨x.val + d, h⟩).re := by
        intro d; induction d with
        | zero => intro x _; exact le_rfl
        | succ d ih =>
          intro x hx
          have h1 := ih x (by omega)
          have hseg : r.segments = r.bends + 1 := rfl
          have h2 := hm ⟨x.val + d, by omega⟩
          have hc : (⟨x.val + d, by omega⟩ : Fin r.segments).castSucc =
              ⟨x.val + d, by omega⟩ := Fin.ext rfl
          have hs : (⟨x.val + d, by omega⟩ : Fin r.segments).succ =
              ⟨x.val + (d + 1), hx⟩ := Fin.ext (by simp; omega)
          rw [hc, hs] at h2
          exact h1.trans h2.le
      have hd : b.val = a.val + (b.val - a.val) := by omega
      have h := hrec (b.val - a.val) a (by omega)
      have hb : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (r.bends + 2)) = b :=
        Fin.ext (by simp [← hd])
      simpa [hb] using h
    have hre : (r.eval i t).re = (1 - t) * (r.point i.castSucc).re + t * (r.point i.succ).re := by
      rw [Route.eval, ← segPt_eq_lineMap, segPt_re]; ring
    rw [hre]
    have h1 := hm i
    have hstart : (r.point 0).re ≤ (r.point i.castSucc).re := hle_pt (Fin.zero_le _)
    have hfin : (r.point i.succ).re ≤ (r.point (Fin.last _)).re := hle_pt (Fin.le_last _)
    constructor
    · by_cases hi0 : i.val = 0
      · have ht0 : t ≠ 0 := fun h => hns (by simp [Route.AtEnd, Route.position, hi0, h])
        have hpos : 0 < t := lt_of_le_of_ne ht.1 ht0.symm
        change (r.point 0).re < _; nlinarith [ht.2]
      · have hlt0 : (r.point 0).re < (r.point i.castSucc).re :=
          (hm ⟨0, by simp [Route.segments]⟩).trans_le
            (hle_pt (by simp [Fin.le_iff_val_le_val]; omega))
        change (r.point 0).re < _; nlinarith [ht.1, ht.2]
    · by_cases hil : i.val + 1 = r.segments
      · have ht1 : t ≠ 1 := fun h => hnf (by
          simp only [Route.AtEnd, Route.position, h]
          exact_mod_cast hil)
        have hlt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
        change _ < (r.point (Fin.last _)).re; nlinarith [ht.1]
      · have hltf : (r.point i.succ).re < (r.point (Fin.last _)).re :=
          (hle_pt (show i.succ ≤ (⟨r.bends, by simp [Route.segments]⟩ : Fin r.segments).castSucc by
            simp [Fin.le_iff_val_le_val, Route.segments] at hil ⊢; omega)).trans_lt
            (hm ⟨r.bends, by simp [Route.segments]⟩)
        change _ < (r.point (Fin.last _)).re; nlinarith [ht.1, ht.2]
  have h20_re : ∀ i : Fin exL3R20.segments,
      (exL3R20.point i.castSucc).re < (exL3R20.point i.succ).re := fun i => by
    fin_cases i <;> simp [exL3R20] <;> norm_num
  have h01_re : ∀ i : Fin exL3R01.segments,
      (exL3R01.point i.castSucc).re < (exL3R01.point i.succ).re := fun i => by
    fin_cases i <;> simp [exL3R01] <;> norm_num
  have h13_re : ∀ i : Fin exL3R13.segments,
      (exL3R13.point i.castSucc).re < (exL3R13.point i.succ).re := fun i => by
    fin_cases i <;> simp [exL3R13] <;> norm_num
  have h03_re : ∀ i : Fin exL3R03.segments,
      (exL3R03.point i.castSucc).re < (exL3R03.point i.succ).re := fun i => by
    fin_cases i <;> simp [exL3R03] <;> norm_num
  have h21_re : ∀ i : Fin exL3R21.segments,
      (exL3R21.point i.castSucc).re < (exL3R21.point i.succ).re := fun i => by
    fin_cases i <;> simp [exL3R21]; norm_num
  have hmem_rev : ∀ (r : Route) (z : ℂ), z ∈ routeInterior r.reverse ↔ z ∈ routeInterior r := by
    intro r z; rw [routeInterior_reverse]
  have hpair_disj : ∀ (r₁ r₂ : Route),
      (∀ i : Fin r₁.segments, (r₁.point i.castSucc).re < (r₁.point i.succ).re) →
      (∀ j : Fin r₂.segments, (r₂.point j.castSucc).re < (r₂.point j.succ).re) →
      (∀ (i : Fin r₁.segments) (j : Fin r₂.segments) (s t : ℝ),
        s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
        (r₁.start).re < (r₁.eval i s).re → (r₁.eval i s).re < (r₁.finish).re →
        (r₂.start).re < (r₂.eval j t).re → (r₂.eval j t).re < (r₂.finish).re →
        r₁.eval i s ≠ r₂.eval j t) →
      ∀ (i : Fin r₁.segments) (j : Fin r₂.segments) (s t : ℝ),
        s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
        r₁.eval i s = r₂.eval j t →
        r₁.eval i s ∈ routeInterior r₁ → r₂.eval j t ∈ routeInterior r₂ → False := by
    intro r₁ r₂ h1 h2 hne i j s t hs ht heq hi hj
    have h1x := hint_pt r₁ h1 _ hi
    have h2x := hint_pt r₂ h2 _ hj
    exact hne i j s t hs ht h1x.1 h1x.2 h2x.1 h2x.2 heq
  have h01_lt_03 := exL3_01_lt_03
  have h13_lt_03 := exL3_13_lt_03
  have h21_lt_20 := exL3_21_lt_20
  have h21_lt_01 := exL3_21_lt_01
  have h21_lt_03 := exL3_21_lt_03
  let D : PolylineDrawing exL3Graph := exL3Drawing
  have hno_cross : ∀ (r₁ r₂ : Route),
      (r₁ = exL3R20 ∨ r₁ = exL3R01 ∨ r₁ = exL3R13 ∨ r₁ = exL3R03 ∨ r₁ = exL3R21) →
      (r₂ = exL3R20 ∨ r₂ = exL3R01 ∨ r₂ = exL3R13 ∨ r₂ = exL3R03 ∨ r₂ = exL3R21) →
      r₁ ≠ r₂ → ∀ z, z ∈ routeInterior r₁ → z ∈ routeInterior r₂ → False := by
    intro r₁ r₂ hr1 hr2 hne z hz1 hz2
    have hdisj_box : ∀ (a b : Route),
        (∀ i : Fin a.segments, (a.point i.castSucc).re < (a.point i.succ).re) →
        (∀ j : Fin b.segments, (b.point j.castSucc).re < (b.point j.succ).re) →
        (a.finish).re ≤ (b.start).re → z ∈ routeInterior a → z ∈ routeInterior b → False := by
      intro a b ha hb hle ha' hb'
      linarith [hint_pt a ha z ha', hint_pt b hb z hb']
    have hpair_z : ∀ (a b : Route),
        (∀ i : Fin a.segments, (a.point i.castSucc).re < (a.point i.succ).re) →
        (∀ j : Fin b.segments, (b.point j.castSucc).re < (b.point j.succ).re) →
        (∀ (i : Fin a.segments) (j : Fin b.segments) (s t : ℝ),
          s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
          (a.start).re < (a.eval i s).re → (a.eval i s).re < (a.finish).re →
          (b.start).re < (b.eval j t).re → (b.eval j t).re < (b.finish).re →
          a.eval i s ≠ b.eval j t) →
        z ∈ routeInterior a → z ∈ routeInterior b → False := by
      intro a b ha hb hne' hza hzb
      obtain ⟨i, s, hs, _, _, rfl⟩ := (mem_routeInterior_iff a z).mp hza
      obtain ⟨j, t, ht, _, _, heq⟩ := (mem_routeInterior_iff b _).mp hzb
      exact hpair_disj a b ha hb hne' i j s t hs ht heq.symm hza (heq ▸ hzb)
    rcases hr1 with rfl | rfl | rfl | rfl | rfl <;>
      rcases hr2 with rfl | rfl | rfl | rfl | rfl
    all_goals try exact hne rfl
    · exact hdisj_box exL3R20 exL3R01 h20_re h01_re
        (by simp [exL3R20, exL3R01, Route.start, Route.finish]) hz1 hz2
    · exact hdisj_box exL3R20 exL3R13 h20_re h13_re
        (by simp [exL3R20, exL3R13, Route.start, Route.finish]; norm_num) hz1 hz2
    · exact hdisj_box exL3R20 exL3R03 h20_re h03_re
        (by simp [exL3R20, exL3R03, Route.start, Route.finish]) hz1 hz2
    · exact hpair_z exL3R21 exL3R20 h21_re h20_re h21_lt_20 hz2 hz1
    · exact hdisj_box exL3R20 exL3R01 h20_re h01_re
        (by simp [exL3R20, exL3R01, Route.start, Route.finish]) hz2 hz1
    · exact hdisj_box exL3R01 exL3R13 h01_re h13_re
        (by simp [exL3R01, exL3R13, Route.start, Route.finish]) hz1 hz2
    · exact hpair_z exL3R01 exL3R03 h01_re h03_re h01_lt_03 hz1 hz2
    · exact hpair_z exL3R21 exL3R01 h21_re h01_re h21_lt_01 hz2 hz1
    · exact hdisj_box exL3R20 exL3R13 h20_re h13_re
        (by simp [exL3R20, exL3R13, Route.start, Route.finish]; norm_num) hz2 hz1
    · exact hdisj_box exL3R01 exL3R13 h01_re h13_re
        (by simp [exL3R01, exL3R13, Route.start, Route.finish]) hz2 hz1
    · exact hpair_z exL3R13 exL3R03 h13_re h03_re h13_lt_03 hz1 hz2
    · exact hdisj_box exL3R21 exL3R13 h21_re h13_re
        (by simp [exL3R21, exL3R13, Route.start, Route.finish]) hz2 hz1
    · exact hdisj_box exL3R20 exL3R03 h20_re h03_re
        (by simp [exL3R20, exL3R03, Route.start, Route.finish]) hz2 hz1
    · exact hpair_z exL3R01 exL3R03 h01_re h03_re h01_lt_03 hz2 hz1
    · exact hpair_z exL3R13 exL3R03 h13_re h03_re h13_lt_03 hz2 hz1
    · exact hpair_z exL3R21 exL3R03 h21_re h03_re h21_lt_03 hz2 hz1
    · exact hpair_z exL3R21 exL3R20 h21_re h20_re h21_lt_20 hz1 hz2
    · exact hpair_z exL3R21 exL3R01 h21_re h01_re h21_lt_01 hz1 hz2
    · exact hdisj_box exL3R21 exL3R13 h21_re h13_re
        (by simp [exL3R21, exL3R13, Route.start, Route.finish]) hz1 hz2
    · exact hpair_z exL3R21 exL3R03 h21_re h03_re h21_lt_03 hz1 hz2
  refine ⟨?_, ?_, ?_⟩
  · rw [D.isRAC_iff]
    intro u v u' v' h h' hne i j s t _ _ heq hi hj
    exfalso
    have hcanon : ∀ (a b : Fin 4) (hab : exL3Graph.Adj a b),
        ∃ r : Route,
          (r = exL3R20 ∨ r = exL3R01 ∨ r = exL3R13 ∨ r = exL3R03 ∨ r = exL3R21) ∧
          routeInterior (D.route hab) = routeInterior r ∧
          s(r.start, r.finish) = s(exL3Pt a, exL3Pt b) := by
      intro a b hab
      rw [show D.route hab = exL3Route a b from exL3Drawing_route hab]
      rcases exL3Graph_adj_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals (
        simp only [exL3Route, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
        (try rw [routeInterior_reverse])
        refine ⟨_, by simp, rfl, ?_⟩
        simp [exL3Pt, exL3R20, exL3R01, exL3R13, exL3R03, exL3R21, Route.start, Route.finish])
    obtain ⟨r₁, hr1, hint1, hs1⟩ := hcanon u v h
    obtain ⟨r₂, hr2, hint2, hs2⟩ := hcanon u' v' h'
    have hne_r : r₁ ≠ r₂ := by
      intro he; subst he
      have hpts : s(exL3Pt u, exL3Pt v) = s(exL3Pt u', exL3Pt v') := hs1.symm.trans hs2
      exact hne (Sym2.map.injective D.vertex_injective hpts)
    rw [hint1] at hi; rw [hint2] at hj; rw [heq] at hi
    exact hno_cross r₁ r₂ hr1 hr2 hne_r _ hi hj
  · intro u v h
    rw [show D.route h = exL3Route u v from exL3Drawing_route h]
    rcases exL3Graph_adj_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [exL3Route, exL3R20, exL3R01, exL3R13, exL3R03, exL3R21, Route.reverse]
  · have htot : D.totalBends ≤ 15 := by
      rw [D.totalBends_eq_sum]
      have hle3 : ∀ e : exL3Graph.edgeSet, D.edgeBends e ≤ 3 := by
        rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          have huv : exL3Graph.Adj u v := he
          change D.edgeBends ⟨s(u, v), huv⟩ ≤ 3
          rw [D.edgeBends_mk huv, show D.route huv = exL3Route u v from exL3Drawing_route huv]
          rcases exL3Graph_adj_cases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [exL3Route, exL3R20, exL3R01, exL3R13, exL3R03, exL3R21, Route.reverse]
      calc ∑ e : exL3Graph.edgeSet, D.edgeBends e
          ≤ ∑ _e : exL3Graph.edgeSet, 3 := Finset.sum_le_sum fun e _ => hle3 e
        _ = 3 * Fintype.card exL3Graph.edgeSet := by simp [mul_comm]
        _ ≤ 15 := by
          have hcard : Fintype.card exL3Graph.edgeSet = 5 := by decide
          omega
    exact htot

/-- **Counterexample to literal Lemma 3 (`lemma:number_of_crossings`, `main.tex:482`)**:
In the 2-core graph with feedback edges `F' = {0-2, 0-3, 1-3}` (`p_0 = 3`), short tree paths
`P_1 = (0, 1)` (`p_1 = 1`), `P_2 = (1, 2)` (`p_2 = 1`), and long path `P_3` between `2` and `3`
of length `p_3 = 100` (`ℓ = 3`), the literal threshold `p_i > 9 * ℓ * p_{i-1}` gives `i_0 = 2`
and literal bound `3 * ℓ * p_{i_0} = 9`. Yet `exL3Graph` (`G_short`) admits a crossing-free
`13`-bend `3`-per-edge RAC drawing `D` in which **11** distinct straight-line segments of `D`
properly cross the straight-line segment `[D.vertex 2, D.vertex 3]`. -/
theorem not_literal_number_of_crossings :
    let p0 := 3; let p1 := 1; let p2 := 1; let p3 := 100; let ℓ := 3
    p1 ≤ 9 * ℓ * p0 ∧ p2 ≤ 9 * ℓ * p1 ∧ 9 * ℓ * p2 < p3 ∧
    ∃ D : PolylineDrawing exL3Graph,
      D.IsBRAC 15 (fun _ => 3) ∧
      ∃ S : Finset ((_ : exL3Graph.edgeSet) × ℕ),
        3 * ℓ * p2 < S.card ∧
        ∀ x ∈ S, ∃ (u v : Fin 4) (h : exL3Graph.Adj u v) (k : Fin (D.route h).segments),
          x = ⟨⟨s(u, v), h⟩, k.val⟩ ∧
          SegProperCrosses ((D.route h).point k.castSucc) ((D.route h).point k.succ)
            (D.vertex 2) (D.vertex 3) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  let D : PolylineDrawing exL3Graph := exL3Drawing
  have hbrac : D.IsBRAC 15 (fun _ => 3) := exL3Drawing_isBRAC
  -- Now list the 11 distinct segments of `D` properly crossing `[D.vertex 2, D.vertex 3] = [0,
  -- 20]`:
  have he20 : exL3Graph.Adj 2 0 := by decide
  have he01 : exL3Graph.Adj 0 1 := by decide
  have he13 : exL3Graph.Adj 1 3 := by decide
  have he03 : exL3Graph.Adj 0 3 := by decide
  let e20 : exL3Graph.edgeSet := ⟨s(2, 0), he20⟩
  let e01 : exL3Graph.edgeSet := ⟨s(0, 1), he01⟩
  let e13 : exL3Graph.edgeSet := ⟨s(1, 3), he13⟩
  let e03 : exL3Graph.edgeSet := ⟨s(0, 3), he03⟩
  let fS : Fin 11 → (e : exL3Graph.edgeSet) × ℕ := fun i =>
    match i.val with
    | 0 => ⟨e20, 1⟩ | 1 => ⟨e20, 2⟩ | 2 => ⟨e20, 3⟩
    | 3 => ⟨e01, 0⟩ | 4 => ⟨e01, 1⟩ | 5 => ⟨e01, 2⟩
    | 6 => ⟨e13, 0⟩ | 7 => ⟨e13, 1⟩ | 8 => ⟨e13, 2⟩
    | 9 => ⟨e03, 1⟩ | _ => ⟨e03, 2⟩
  let S : Finset ((e : exL3Graph.edgeSet) × ℕ) := Finset.univ.image fS
  let fS_idx : ((e : exL3Graph.edgeSet) × ℕ) → ℕ := fun x =>
    if x.1.1 = s((2 : Fin 4), 0) then x.2 - 1
    else if x.1.1 = s((0 : Fin 4), 1) then 3 + x.2
    else if x.1.1 = s((1 : Fin 4), 3) then 6 + x.2
    else 8 + x.2
  have hfS_left : ∀ i : Fin 11, fS_idx (fS i) = i.val := by
    intro i; fin_cases i <;> simp [fS, fS_idx, e20, e01, e13, e03]
  have hfS_inj : Function.Injective fS := fun a b hab =>
    Fin.ext (by have := congrArg fS_idx hab; rwa [hfS_left a, hfS_left b] at this)
  have hS_card : S.card = 11 := by
    rw [Finset.card_image_of_injective _ hfS_inj]; simp
  have hD_route : ∀ {u v : Fin 4} (h : exL3Graph.Adj u v), D.route h = exL3Route u v :=
    fun _ => rfl
  have hD_v : ∀ u : Fin 4, D.vertex u = exL3Pt u := fun _ => rfl
  refine ⟨D, hbrac, S, by omega, ?_⟩
  have hcross_axis : ∀ {a b : ℂ} (s w : ℝ),
      s ∈ Set.Ioo (0 : ℝ) 1 → w ∈ Set.Ioo (0 : ℝ) 1 →
      (1 - s) * a.re + s * b.re = 20 * w →
      (1 - s) * a.im + s * b.im = 0 →
      SegProperCrosses a b (D.vertex 2) (D.vertex 3) := by
    intro a b s w hs hw hre him
    refine (segProperCrosses_iff _ _ _ _).mpr ⟨s, hs, w, hw, ?_⟩
    apply Complex.ext
    · rw [segPt_re, segPt_re, hD_v, hD_v]; simp [exL3Pt]; linarith
    · rw [segPt_im, segPt_im, hD_v, hD_v]; simp [exL3Pt]; linarith
  have hseg_eq : ∀ {u v : Fin 4} (h : exL3Graph.Adj u v) (r : Route), exL3Route u v = r →
      ∀ (k : Fin r.segments) (s w : ℝ),
        s ∈ Set.Ioo (0 : ℝ) 1 → w ∈ Set.Ioo (0 : ℝ) 1 →
        (1 - s) * (r.point k.castSucc).re + s * (r.point k.succ).re = 20 * w →
        (1 - s) * (r.point k.castSucc).im + s * (r.point k.succ).im = 0 →
        ∃ (k' : Fin (D.route h).segments), k'.val = k.val ∧
          SegProperCrosses ((D.route h).point k'.castSucc) ((D.route h).point k'.succ)
            (D.vertex 2) (D.vertex 3) := by
    intro u v h r hr k s w hs hw hre him
    have hEq : D.route h = r := (hD_route h).trans hr
    refine ⟨Fin.cast (by rw [hEq]) k, rfl, ?_⟩
    have hpt : ∀ (q : Route) (hq : q = r) (k' : Fin q.segments), k'.val = k.val →
        SegProperCrosses (q.point k'.castSucc) (q.point k'.succ) (D.vertex 2) (D.vertex 3) := by
      intro q hq k' hk'; subst hq
      have : k' = k := Fin.ext hk'; subst this
      exact hcross_axis s w hs hw hre him
    exact hpt (D.route h) hEq _ rfl
  have hr20 : exL3Route 2 0 = exL3R20 := by simp [exL3Route]
  have hr01 : exL3Route 0 1 = exL3R01 := by simp [exL3Route]
  have hr13 : exL3Route 1 3 = exL3R13 := by simp [exL3Route]
  have hr03 : exL3Route 0 3 = exL3R03 := by simp [exL3Route]
  intro x hx
  obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hx
  fin_cases idx
  · obtain ⟨k', hk', hcr⟩ := hseg_eq he20 exL3R20 hr20 ⟨1, by decide⟩ (1/2) (3/40) (by norm_num)
      (by norm_num) (by simp [exL3R20]; norm_num) (by simp [exL3R20]; norm_num)
    exact ⟨2, 0, he20, k', by simp only [fS, e20, hk'], hcr⟩
  · obtain ⟨k', hk', hcr⟩ := hseg_eq he20 exL3R20 hr20 ⟨2, by decide⟩ (1/2) (5/40) (by norm_num)
      (by norm_num) (by simp [exL3R20]; norm_num) (by simp [exL3R20]; norm_num)
    exact ⟨2, 0, he20, k', by simp only [fS, e20, hk'], hcr⟩
  · obtain ⟨k', hk', hcr⟩ := hseg_eq he20 exL3R20 hr20 ⟨3, by decide⟩ (1/11) (34/220) (by norm_num)
      (by norm_num) (by simp [exL3R20]; norm_num) (by simp [exL3R20]; norm_num)
    exact ⟨2, 0, he20, k', by simp only [fS, e20, hk'], hcr⟩
  · obtain ⟨k', hk', hcr⟩ := hseg_eq he01 exL3R01 hr01 ⟨0, by decide⟩ (10/11) (74/220)
      (by norm_num) (by norm_num) (by simp [exL3R01]; norm_num) (by simp [exL3R01]; norm_num)
    exact ⟨0, 1, he01, k', by simp only [fS, e01, hk'], hcr⟩
  · obtain ⟨k', hk', hcr⟩ := hseg_eq he01 exL3R01 hr01 ⟨1, by decide⟩ (1/2) (17/40) (by norm_num)
      (by norm_num) (by simp [exL3R01]; norm_num) (by simp [exL3R01]; norm_num)
    exact ⟨0, 1, he01, k', by simp only [fS, e01, hk'], hcr⟩
  · obtain ⟨k', hk', hcr⟩ := hseg_eq he01 exL3R01 hr01 ⟨2, by decide⟩ (1/2) (23/40) (by norm_num)
      (by norm_num) (by simp [exL3R01]; norm_num) (by simp [exL3R01]; norm_num)
    exact ⟨0, 1, he01, k', by simp only [fS, e01, hk'], hcr⟩
  · obtain ⟨k', hk', hcr⟩ := hseg_eq he13 exL3R13 hr13 ⟨0, by decide⟩ (10/11) (186/220)
      (by norm_num) (by norm_num) (by simp [exL3R13]; norm_num) (by simp [exL3R13]; norm_num)
    exact ⟨1, 3, he13, k', by simp only [fS, e13, hk'], hcr⟩
  · obtain ⟨k', hk', hcr⟩ := hseg_eq he13 exL3R13 hr13 ⟨1, by decide⟩ (1/2) (35/40) (by norm_num)
      (by norm_num) (by simp [exL3R13]; norm_num) (by simp [exL3R13]; norm_num)
    exact ⟨1, 3, he13, k', by simp only [fS, e13, hk'], hcr⟩
  · obtain ⟨k', hk', hcr⟩ := hseg_eq he13 exL3R13 hr13 ⟨2, by decide⟩ (1/2) (37/40) (by norm_num)
      (by norm_num) (by simp [exL3R13]; norm_num) (by simp [exL3R13]; norm_num)
    exact ⟨1, 3, he13, k', by simp only [fS, e13, hk'], hcr⟩
  · obtain ⟨k', hk', hcr⟩ := hseg_eq he03 exL3R03 hr03 ⟨1, by decide⟩ (2/3) (44/60) (by norm_num)
      (by norm_num) (by simp [exL3R03]; norm_num) (by simp [exL3R03]; norm_num)
    exact ⟨0, 3, he03, k', by simp only [fS, e03, hk'], hcr⟩
  · obtain ⟨k', hk', hcr⟩ := hseg_eq he03 exL3R03 hr03 ⟨2, by decide⟩ (1/9) (136/180) (by norm_num)
      (by norm_num) (by simp [exL3R03]; norm_num) (by simp [exL3R03]; norm_num)
    exact ⟨0, 3, he03, k', by simp only [fS, e03, hk'], hcr⟩

end Papers.arxiv_2308_10600
