module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Sara Ugolini, "Encoding
   de Finetti's coherence within Lukasiewicz logic and MV-algebras", arXiv:2303.06963,
   https://arxiv.org/abs/2303.06963. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06963.CoherenceGeometry

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable Defining Formulas for Coherent Sets

Provides a completely computable construction of a Łukasiewicz defining formula
`computeChi vs es : MVTerm (Fin es.length)` whose oneset coincides with the coherent set
`coherentSetCube (fun i ↦ freeOfEvent vs (es.get i))` from `arXiv:2303.06963`:
- Computable Mundici integer-affine truncation compiler `sharpTerm` realizing `h.sharp` as an
  explicit `MVTerm (Fin k)`.
- Computable non-strict rational Fourier–Motzkin quantifier elimination `fmStepNonStrict` and
  `fmElimVars` over `ℚ`, proved exact over `ℝ`.
- Computable homogenized piecewise-linear convex-hull system for finite event tuples and
  denominator-clearing compiler `computeChi` with `(computeChi vs es).oneset = coherentSetCube ...`.

## Main declarations

- `Papers.arxiv_2303_06963.sharpTerm`, `Papers.arxiv_2303_06963.sharpTerm_def`,
  `Papers.arxiv_2303_06963.sharpTerm_eval`
- `Papers.arxiv_2303_06963.evalRatAffine`, `Papers.arxiv_2303_06963.fmStepNonStrict`,
  `Papers.arxiv_2303_06963.fmElimVars`, `Papers.arxiv_2303_06963.fmElimVars_iff`
- `Papers.arxiv_2303_06963.eventToFin`, `Papers.arxiv_2303_06963.mk_eventToFin`,
  `Papers.arxiv_2303_06963.eval_eventToFin`
- `Papers.arxiv_2303_06963.computeChi`, `Papers.arxiv_2303_06963.computeChi_def`,
  `Papers.arxiv_2303_06963.computeChi_oneset`

## Source correspondence

- Remark 3.9 (, `main.tex:700-705`): `computeChi`, `computeChi_oneset`.
- Corollary 4.4 (`main.tex:786-792`): algorithmic construction of `χ_ℰ` feeding the computable
  decision procedure for `FP(Ł, Ł)` deducibility.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06963

/-! ### Part 1: Computable `MVTerm` Realization of Truncated Integer Affine Forms -/

section SharpTerm

/-- Sum of absolute values of the linear coefficients of an integer affine form. -/
def intAffineL1Norm {k : ℕ} (h : McNaughton.IntAffineForm k) : ℕ :=
  ∑ i : Fin k, (h.coeffs i).natAbs

/-- Fuel-bounded computable recursion compiling an integer affine form into an `MVTerm (Fin k)`. -/
def sharpTermAux {k : ℕ} : ℕ → McNaughton.IntAffineForm k → MVTerm (Fin k)
  | 0, h => if h.const ≤ 0 then .zero else .one
  | fuel + 1, h =>
    match (List.finRange k).find? (fun i ↦ decide (h.coeffs i ≠ 0)) with
    | none => if h.const ≤ 0 then .zero else .one
    | some i₀ =>
      if h.coeffs i₀ < 0 then
        let g := h.oneSub.sub (.varForm i₀)
        .neg (.add (sharpTermAux fuel g) (MVTerm.mul (sharpTermAux fuel (g.add .one)) (.var i₀)))
      else
        let g := h.sub (.varForm i₀)
        .add (sharpTermAux fuel g) (MVTerm.mul (sharpTermAux fuel (g.add .one)) (.var i₀))

/-- Computable Łukasiewicz term realizing the unit-interval truncation of an integer affine
form. -/
def sharpTerm {k : ℕ} (h : McNaughton.IntAffineForm k) : MVTerm (Fin k) :=
  sharpTermAux (intAffineL1Norm h) h

/-- Definitional unfolding of `sharpTerm`. -/
theorem sharpTerm_def {k : ℕ} (h : McNaughton.IntAffineForm k) :
    sharpTerm h = sharpTermAux (intAffineL1Norm h) h := by rfl

private lemma sharp_add_unit_eq (r t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    max 0 (min 1 (r + t)) =
      min (max 0 (min 1 r) + max ((max 0 (min 1 (r + 1)) + t) - 1) 0) 1 := by
  rcases le_total r (-1) with hr1 | hr1
  · have hrt : r + t ≤ 0 := by linarith
    have hr1' : r + 1 ≤ 0 := by linarith
    have hr0 : r ≤ 0 := by linarith
    rw [min_eq_right (hrt.trans zero_le_one), max_eq_left hrt,
      min_eq_right (hr0.trans zero_le_one), max_eq_left hr0,
      min_eq_right (hr1'.trans zero_le_one), max_eq_left hr1']
    simp only [zero_add]
    rw [max_eq_right (by linarith : t - 1 ≤ 0), min_eq_left zero_le_one]
  · rcases le_total r 0 with hr0 | hr0
    · have hr1_lo : 0 ≤ r + 1 := by linarith
      have hr1_hi : r + 1 ≤ 1 := by linarith
      have hrt1 : r + t ≤ 1 := by linarith
      rw [min_eq_right (hr0.trans zero_le_one), max_eq_left hr0,
        min_eq_right hr1_hi, max_eq_right hr1_lo, zero_add,
        show r + 1 + t - 1 = r + t by ring,
        min_eq_right hrt1, min_eq_left (max_le hrt1 zero_le_one), max_comm]
    · rcases le_total r 1 with hr1' | hr1'
      · have hr1_ge : 1 ≤ r + 1 := by linarith
        have hrt0 : 0 ≤ r + t := by linarith
        rw [min_eq_right hr1', max_eq_right hr0,
          min_eq_left hr1_ge, max_eq_right zero_le_one,
          show 1 + t - 1 = t by ring, max_eq_left ht0,
          max_eq_right (le_min zero_le_one hrt0), min_comm]
      · have hr1_ge : 1 ≤ r + 1 := by linarith
        have hrt_ge : 1 ≤ r + t := by linarith
        rw [min_eq_left hr1', max_eq_right zero_le_one,
          min_eq_left hr1_ge, max_eq_right zero_le_one,
          show 1 + t - 1 = t by ring, max_eq_left ht0,
          min_eq_left hrt_ge, max_eq_right zero_le_one,
          min_eq_right (by linarith : 1 ≤ 1 + t)]

private lemma sharp_oneSub_eq (r : ℝ) :
    1 - max 0 (min 1 r) = max 0 (min 1 (1 - r)) := by
  rcases le_total r 0 with hr0 | hr0
  · rw [min_eq_right (hr0.trans zero_le_one), max_eq_left hr0, sub_zero,
      min_eq_left (by linarith : 1 ≤ 1 - r), max_eq_right zero_le_one]
  · rcases le_total r 1 with hr1 | hr1
    · rw [min_eq_right hr1, max_eq_right hr0,
        min_eq_right (by linarith : 1 - r ≤ 1), max_eq_right (by linarith : 0 ≤ 1 - r)]
    · rw [min_eq_left hr1, max_eq_right zero_le_one, sub_self,
        min_eq_right (by linarith : 1 - r ≤ 1), max_eq_left (by linarith : 1 - r ≤ 0)]

private lemma sharp_const_eval {k : ℕ} (h : McNaughton.IntAffineForm k)
    (hcoeff : ∀ i : Fin k, h.coeffs i = 0) (x : Fin k → unitInterval) :
    (((if h.const ≤ 0 then (.zero : MVTerm (Fin k)) else .one).eval x : unitInterval) : ℝ) =
      h.sharp (fun i ↦ (x i : ℝ)) := by
  have hsum : ∑ i : Fin k, (h.coeffs i : ℝ) * (x i : ℝ) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [hcoeff i]
  by_cases hc : h.const ≤ 0
  · simp only [hc, ↓reduceIte, MVTerm.eval_zero, coe_mvZero_icc,
      McNaughton.IntAffineForm.sharp_apply, McNaughton.IntAffineForm.evalReal_def, hsum, add_zero]
    have hcr : (h.const : ℝ) ≤ 0 := Int.cast_nonpos.mpr hc
    rw [min_eq_right (hcr.trans zero_le_one), max_eq_left hcr]
  · simp only [hc, ↓reduceIte, MVTerm.eval_one, coe_mvOne_icc,
      McNaughton.IntAffineForm.sharp_apply, McNaughton.IntAffineForm.evalReal_def, hsum, add_zero]
    have hcr : (1 : ℝ) ≤ (h.const : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ h.const)
    rw [min_eq_left hcr, max_eq_right zero_le_one]

private lemma sharpTermAux_eval {k : ℕ} :
    ∀ (fuel : ℕ) (h : McNaughton.IntAffineForm k), intAffineL1Norm h = fuel →
      ∀ x : Fin k → unitInterval,
        (((sharpTermAux fuel h).eval x : unitInterval) : ℝ) = h.sharp (fun i ↦ (x i : ℝ))
  | 0, h, hk, x => by
    apply sharp_const_eval h
    intro i
    have hi : (h.coeffs i).natAbs = 0 := by
      have hle := Finset.single_le_sum (f := fun j : Fin k ↦ (h.coeffs j).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      dsimp only [intAffineL1Norm] at hk
      omega
    exact Int.natAbs_eq_zero.mp hi
  | fuel + 1, h, hk, x => by
    dsimp only [sharpTermAux]
    cases hfind : (List.finRange k).find? (fun i ↦ decide (h.coeffs i ≠ 0)) with
    | none =>
      refine sharp_const_eval h (fun i ↦ ?_) x
      have hnone := List.find?_eq_none.mp hfind i (List.mem_finRange i)
      simpa using hnone
    | some i₀ =>
      dsimp only
      have hi₀ : h.coeffs i₀ ≠ 0 :=
        of_decide_eq_true (@List.find?_some _ (fun i ↦ decide (h.coeffs i ≠ 0)) _ _ hfind)
      split_ifs with hneg
      · let g := h.oneSub.sub (.varForm i₀)
        let g1 := g.add .one
        have hl1_g : intAffineL1Norm g = fuel := by
          have hs1 : intAffineL1Norm h = (h.coeffs i₀).natAbs +
              ∑ j ∈ Finset.univ.erase i₀, (h.coeffs j).natAbs :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
          have hs2 : intAffineL1Norm g = (g.coeffs i₀).natAbs +
              ∑ j ∈ Finset.univ.erase i₀, (g.coeffs j).natAbs :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
          have herase : ∑ j ∈ Finset.univ.erase i₀, (g.coeffs j).natAbs =
              ∑ j ∈ Finset.univ.erase i₀, (h.coeffs j).natAbs :=
            Finset.sum_congr rfl fun j hj ↦ by
              simp [g, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
          have hi_g : g.coeffs i₀ = -h.coeffs i₀ - 1 := by simp [g]
          rw [hs2, herase, hi_g]; rw [hs1] at hk; omega
        have hl1_g1 : intAffineL1Norm g1 = fuel := by
          have hc : g1.coeffs = g.coeffs := by ext j; simp [g1]
          simpa [intAffineL1Norm, hc] using hl1_g
        rw [MVTerm.eval_neg, coe_mvNeg_icc, MVTerm.eval_add, coe_mvAdd_icc,
          MVTerm.eval_mul, coe_mvMul_icc, MVTerm.eval_var,
          sharpTermAux_eval fuel g hl1_g x, sharpTermAux_eval fuel g1 hl1_g1 x]
        have hg1 : g1.evalReal (fun i ↦ (x i : ℝ)) = g.evalReal (fun i ↦ (x i : ℝ)) + 1 := by
          simp [g1]
        have hg : h.oneSub.evalReal (fun i ↦ (x i : ℝ)) =
            g.evalReal (fun i ↦ (x i : ℝ)) + (x i₀ : ℝ) := by simp [g]
        rw [McNaughton.IntAffineForm.sharp_apply, McNaughton.IntAffineForm.sharp_apply, hg1]
        have hstep := sharp_add_unit_eq (g.evalReal (fun i ↦ (x i : ℝ))) (x i₀ : ℝ)
          (x i₀).2.1 (x i₀).2.2
        rw [← hg] at hstep
        change 1 - min _ 1 = _
        rw [← hstep, McNaughton.IntAffineForm.evalReal_oneSub, sharp_oneSub_eq,
          McNaughton.IntAffineForm.sharp_apply]
        ring_nf
      · have hpos : 0 < h.coeffs i₀ := by omega
        let g := h.sub (.varForm i₀)
        let g1 := g.add .one
        have hl1_g : intAffineL1Norm g = fuel := by
          have hs1 : intAffineL1Norm h = (h.coeffs i₀).natAbs +
              ∑ j ∈ Finset.univ.erase i₀, (h.coeffs j).natAbs :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
          have hs2 : intAffineL1Norm g = (g.coeffs i₀).natAbs +
              ∑ j ∈ Finset.univ.erase i₀, (g.coeffs j).natAbs :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
          have herase : ∑ j ∈ Finset.univ.erase i₀, (g.coeffs j).natAbs =
              ∑ j ∈ Finset.univ.erase i₀, (h.coeffs j).natAbs :=
            Finset.sum_congr rfl fun j hj ↦ by
              simp [g, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
          have hi_g : g.coeffs i₀ = h.coeffs i₀ - 1 := by simp [g]
          rw [hs2, herase, hi_g]; rw [hs1] at hk; omega
        have hl1_g1 : intAffineL1Norm g1 = fuel := by
          have hc : g1.coeffs = g.coeffs := by ext j; simp [g1]
          simpa [intAffineL1Norm, hc] using hl1_g
        rw [MVTerm.eval_add, coe_mvAdd_icc, MVTerm.eval_mul, coe_mvMul_icc, MVTerm.eval_var,
          sharpTermAux_eval fuel g hl1_g x, sharpTermAux_eval fuel g1 hl1_g1 x]
        have hg1 : g1.evalReal (fun i ↦ (x i : ℝ)) = g.evalReal (fun i ↦ (x i : ℝ)) + 1 := by
          simp [g1]
        have hg : h.evalReal (fun i ↦ (x i : ℝ)) =
            g.evalReal (fun i ↦ (x i : ℝ)) + (x i₀ : ℝ) := by simp [g]
        rw [McNaughton.IntAffineForm.sharp_apply, McNaughton.IntAffineForm.sharp_apply, hg1,
          McNaughton.IntAffineForm.sharp_apply, hg]
        exact (sharp_add_unit_eq (g.evalReal (fun i ↦ (x i : ℝ))) (x i₀ : ℝ)
          (x i₀).2.1 (x i₀).2.2).symm

/-- Evaluating `sharpTerm h` at any `x : Fin k → unitInterval` equals `h.sharp x`. -/
theorem sharpTerm_eval {k : ℕ} (h : McNaughton.IntAffineForm k) (x : Fin k → unitInterval) :
    (((sharpTerm h).eval x : unitInterval) : ℝ) = h.sharp (fun i ↦ (x i : ℝ)) :=
  sharpTermAux_eval (intAffineL1Norm h) h rfl x

end SharpTerm

/-! ### Part 2: Computable Non-Strict Rational Fourier–Motzkin Quantifier Elimination -/

section FourierMotzkin

private lemma list_getD_eq_getElem {α : Type*} :
    ∀ (l : List α) (d : α) (i : ℕ) (h : i < l.length), l.getD i d = l[i]'h
  | [], _, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: _, _, 0, _ => rfl
  | _ :: l, d, i + 1, h => by
    simpa [List.getD] using list_getD_eq_getElem l d i (Nat.lt_of_succ_lt_succ h)

private lemma list_getD_eq_default {α : Type*} :
    ∀ (l : List α) (d : α) (i : ℕ) (_ : l.length ≤ i), l.getD i d = d
  | [], _, _, _ => rfl
  | _ :: _, _, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | _ :: l, d, i + 1, h => by
    simpa [List.getD] using list_getD_eq_default l d i (Nat.le_of_succ_le_succ h)

/-- Evaluate a rational affine form `(c₀, as)` on `x : Fin N → ℝ` as
`c₀ + ∑ j : Fin N, as[j] * x j` (zero-padding `as` past its length). -/
def evalRatAffine {N : ℕ} (c : ℚ × List ℚ) (x : Fin N → ℝ) : ℝ :=
  (c.1 : ℝ) + ∑ j : Fin N, ((c.2.getD j.1 0 : ℚ) : ℝ) * x j

/-- Head of a rational coefficient list, defaulting to `0`. -/
def headRat : List ℚ → ℚ
  | [] => 0
  | a :: _ => a

/-- Componentwise sum of two zero-padded rational coefficient lists. -/
def zipAddRat : List ℚ → List ℚ → List ℚ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: zipAddRat as bs

/-- One non-strict rational Fourier–Motzkin elimination step eliminating variable `0`. -/
def fmStepNonStrict (cs : List (ℚ × List ℚ)) : List (ℚ × List ℚ) :=
  let zeros := cs.filterMap fun (k, as) ↦
    if headRat as = 0 then some (k, as.tail) else none
  let lows := cs.filterMap fun (k, as) ↦
    let a := headRat as
    if 0 < a then some (k / a, as.tail.map (· / a)) else none
  let highs := cs.filterMap fun (k, as) ↦
    let a := headRat as
    if a < 0 then some (k / (-a), as.tail.map (· / (-a))) else none
  zeros ++ lows.flatMap fun (kl, tl) ↦
    highs.map fun (ku, tu) ↦ (kl + ku, zipAddRat tl tu)

/-- Iterated non-strict rational Fourier–Motzkin elimination of the first `M` variables. -/
def fmElimVars : ℕ → List (ℚ × List ℚ) → List (ℚ × List ℚ)
  | 0, cs => cs
  | m + 1, cs => fmElimVars m (fmStepNonStrict cs)

private lemma getD_zero_eq_headRat (as : List ℚ) : as.getD 0 0 = headRat as := by
  cases as <;> rfl

private lemma getD_tail_rat (as : List ℚ) (i : ℕ) : as.tail.getD i 0 = as.getD (i + 1) 0 := by
  cases as <;> rfl

private lemma getD_zipAddRat (as bs : List ℚ) (i : ℕ) :
    (zipAddRat as bs).getD i 0 = as.getD i 0 + bs.getD i 0 := by
  induction as generalizing bs i with
  | nil => simp [zipAddRat]
  | cons a as ih =>
    cases bs with
    | nil => simp [zipAddRat]
    | cons b bs =>
      cases i with
      | zero => rfl
      | succ i => exact ih bs i

private lemma getD_map_div_rat (as : List ℚ) (a : ℚ) (i : ℕ) :
    (as.map (· / a)).getD i 0 = as.getD i 0 / a := by
  induction as generalizing i with
  | nil => simp
  | cons b bs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private lemma evalRatAffine_cons {m : ℕ} (c : ℚ × List ℚ) (x₀ : ℝ) (x' : Fin m → ℝ) :
    evalRatAffine c (Fin.cons x₀ x') =
      (headRat c.2 : ℝ) * x₀ + evalRatAffine (c.1, c.2.tail) x' := by
  simp only [evalRatAffine, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
    Fin.val_succ, getD_zero_eq_headRat, getD_tail_rat]
  ring

private lemma evalRatAffine_zipAddRat {m : ℕ} (k₁ k₂ : ℚ) (as bs : List ℚ) (x : Fin m → ℝ) :
    evalRatAffine (k₁ + k₂, zipAddRat as bs) x =
      evalRatAffine (k₁, as) x + evalRatAffine (k₂, bs) x := by
  simp only [evalRatAffine, getD_zipAddRat, Rat.cast_add, add_mul, Finset.sum_add_distrib]
  ring

private lemma evalRatAffine_div {m : ℕ} (k : ℚ) (as : List ℚ) (a : ℚ) (x : Fin m → ℝ) :
    evalRatAffine (k / a, as.map (· / a)) x = evalRatAffine (k, as) x / (a : ℝ) := by
  dsimp only [evalRatAffine]
  rw [add_div, div_eq_mul_inv (∑ _, _), Finset.sum_mul]
  simp only [getD_map_div_rat, Rat.cast_div]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma foldr_max_mem_and_ge (l₀ : ℝ) :
    ∀ l : List ℝ, l.foldr max l₀ ∈ l₀ :: l ∧ ∀ z ∈ l₀ :: l, z ≤ l.foldr max l₀
  | [] => ⟨List.mem_cons_self, fun _ hz ↦ (List.mem_singleton.mp hz).le⟩
  | a :: t => by
    obtain ⟨hm, hge⟩ := foldr_max_mem_and_ge l₀ t
    refine ⟨?_, fun z hz ↦ ?_⟩
    · dsimp only [List.foldr]
      rcases le_total a (t.foldr max l₀) with h | h
      · rw [max_eq_right h]
        rcases List.mem_cons.mp hm with heq | ht
        · rw [heq]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)
      · rw [max_eq_left h]
        exact List.mem_cons_of_mem _ List.mem_cons_self
    · dsimp only [List.foldr]
      rcases List.mem_cons.mp hz with heq | hzt
      · rw [heq]; exact (hge l₀ List.mem_cons_self).trans (le_max_right _ _)
      · rcases List.mem_cons.mp hzt with heq | hzt'
        · rw [heq]; exact le_max_left _ _
        · exact (hge z (List.mem_cons_of_mem _ hzt')).trans (le_max_right _ _)

private lemma foldr_min_le (u₀ : ℝ) :
    ∀ l : List ℝ, ∀ z ∈ u₀ :: l, l.foldr min u₀ ≤ z
  | [], z, hz => (List.mem_singleton.mp hz).ge
  | a :: t, z, hz => by
    dsimp only [List.foldr]
    rcases List.mem_cons.mp hz with heq | hzt
    · rw [heq]; exact (min_le_right _ _).trans (foldr_min_le u₀ t u₀ List.mem_cons_self)
    · rcases List.mem_cons.mp hzt with heq | hzt'
      · rw [heq]; exact min_le_left _ _
      · exact (min_le_right _ _).trans (foldr_min_le u₀ t z (List.mem_cons_of_mem _ hzt'))

private lemma exists_real_between_lists (ls us : List ℝ)
    (h : ∀ l ∈ ls, ∀ u ∈ us, l ≤ u) :
    ∃ x₀ : ℝ, (∀ l ∈ ls, l ≤ x₀) ∧ (∀ u ∈ us, x₀ ≤ u) := by
  cases ls with
  | nil =>
    cases us with
    | nil => exact ⟨0, by simp, by simp⟩
    | cons u₀ urest => exact ⟨urest.foldr min u₀, by simp, foldr_min_le u₀ urest⟩
  | cons l₀ lrest =>
    obtain ⟨hm, hge⟩ := foldr_max_mem_and_ge l₀ lrest
    exact ⟨lrest.foldr max l₀, hge, fun u hu ↦ h _ hm u hu⟩

private lemma fmStepNonStrict_iff {m : ℕ} (cs : List (ℚ × List ℚ)) (x' : Fin m → ℝ) :
    (∃ x₀ : ℝ, ∀ c ∈ cs, 0 ≤ evalRatAffine c (Fin.cons x₀ x')) ↔
      ∀ c' ∈ fmStepNonStrict cs, 0 ≤ evalRatAffine c' x' := by
  constructor
  · rintro ⟨x₀, hx₀⟩ c' hc'
    dsimp only [fmStepNonStrict] at hc'
    rcases List.mem_append.mp hc' with hz | hpair
    · obtain ⟨⟨k, as⟩, hm, hs⟩ := List.mem_filterMap.mp hz
      dsimp only at hs; split_ifs at hs with ha
      obtain rfl := Option.some.inj hs
      have hsat := hx₀ (k, as) hm
      rwa [evalRatAffine_cons, ha, Rat.cast_zero, zero_mul, zero_add] at hsat
    · obtain ⟨⟨kl, tl⟩, hlm, hmap⟩ := List.mem_flatMap.mp hpair
      obtain ⟨⟨ku, tu⟩, hum, rfl⟩ := List.mem_map.mp hmap
      obtain ⟨⟨k₁, as₁⟩, hm₁, hs₁⟩ := List.mem_filterMap.mp hlm
      obtain ⟨⟨k₂, as₂⟩, hm₂, hs₂⟩ := List.mem_filterMap.mp hum
      dsimp only at hs₁ hs₂; split_ifs at hs₁ with ha₁; split_ifs at hs₂ with ha₂
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs₁)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs₂)
      have hsat₁ := hx₀ (k₁, as₁) hm₁
      have hsat₂ := hx₀ (k₂, as₂) hm₂
      rw [evalRatAffine_cons] at hsat₁ hsat₂
      dsimp only at hsat₁ hsat₂
      have ha₁r : (0 : ℝ) < (headRat as₁ : ℝ) := Rat.cast_pos.mpr ha₁
      have ha₂r : (0 : ℝ) < ((-headRat as₂ : ℚ) : ℝ) :=
        Rat.cast_pos.mpr (neg_pos.mpr ha₂)
      have hlo : 0 ≤ x₀ + evalRatAffine (k₁, as₁.tail) x' / (headRat as₁ : ℝ) := by
        have hd := div_nonneg hsat₁ ha₁r.le
        rwa [add_div, mul_div_cancel_left₀ _ ha₁r.ne'] at hd
      have hhi : 0 ≤ -x₀ + evalRatAffine (k₂, as₂.tail) x' / ((-headRat as₂ : ℚ) : ℝ) := by
        have hd := div_nonneg hsat₂ ha₂r.le
        have heq : (headRat as₂ : ℝ) * x₀ / ((-headRat as₂ : ℚ) : ℝ) = -x₀ := by
          rw [Rat.cast_neg, div_neg, mul_div_cancel_left₀ _ (Rat.cast_ne_zero.mpr ha₂.ne)]
        rwa [add_div, heq] at hd
      rw [evalRatAffine_zipAddRat, evalRatAffine_div, evalRatAffine_div]
      linarith
  · intro hall
    let lows := cs.filterMap fun (k, as) ↦
      let a := headRat as
      if 0 < a then some (k / a, as.tail.map (· / a)) else none
    let highs := cs.filterMap fun (k, as) ↦
      let a := headRat as
      if a < 0 then some (k / (-a), as.tail.map (· / (-a))) else none
    let ls : List ℝ := lows.map fun l ↦ -evalRatAffine l x'
    let us : List ℝ := highs.map fun u ↦ evalRatAffine u x'
    have hcompat : ∀ l ∈ ls, ∀ u ∈ us, l ≤ u := by
      intro l hl u hu
      obtain ⟨pl, hpl, rfl⟩ := List.mem_map.mp hl
      obtain ⟨pu, hpu, rfl⟩ := List.mem_map.mp hu
      have hsat := hall (pl.1 + pu.1, zipAddRat pl.2 pu.2) (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨pl, hpl, List.mem_map.mpr ⟨pu, hpu, rfl⟩⟩))
      rw [evalRatAffine_zipAddRat] at hsat
      linarith
    obtain ⟨x₀, hlo, hhi⟩ := exists_real_between_lists ls us hcompat
    refine ⟨x₀, fun ⟨k, as⟩ hc ↦ ?_⟩
    rw [evalRatAffine_cons]
    dsimp only
    rcases lt_trichotomy (headRat as) 0 with ha | ha | ha
    · have hu := hhi (evalRatAffine (k / (-headRat as), as.tail.map (· / (-headRat as))) x')
        (List.mem_map.mpr ⟨_, List.mem_filterMap.mpr ⟨(k, as), hc, by simp [ha]⟩, rfl⟩)
      rw [evalRatAffine_div] at hu
      have hpos : (0 : ℝ) < ((-headRat as : ℚ) : ℝ) := Rat.cast_pos.mpr (neg_pos.mpr ha)
      have hm := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hu) hpos.le
      rw [mul_zero, mul_sub, mul_div_cancel₀ _ hpos.ne', Rat.cast_neg] at hm
      linarith
    · have hz := hall (k, as.tail) (List.mem_append_left _
        (List.mem_filterMap.mpr ⟨(k, as), hc, by simp [ha]⟩))
      rwa [ha, Rat.cast_zero, zero_mul, zero_add]
    · have hl := hlo (-evalRatAffine (k / headRat as, as.tail.map (· / headRat as)) x')
        (List.mem_map.mpr ⟨_, List.mem_filterMap.mpr ⟨(k, as), hc, by simp [ha]⟩, rfl⟩)
      rw [evalRatAffine_div] at hl
      have hpos : (0 : ℝ) < (headRat as : ℝ) := Rat.cast_pos.mpr ha
      have hsum : 0 ≤ x₀ + evalRatAffine (k, as.tail) x' / (headRat as : ℝ) := by linarith
      have hm := mul_le_mul_of_nonneg_left hsum hpos.le
      rwa [mul_zero, mul_add, mul_div_cancel₀ _ hpos.ne'] at hm

private lemma evalRatAffine_congr {N₁ N₂ : ℕ} (hN : N₁ = N₂) (c : ℚ × List ℚ)
    (x₁ : Fin N₁ → ℝ) (x₂ : Fin N₂ → ℝ)
    (hx : ∀ (i : ℕ) (h₁ : i < N₁) (h₂ : i < N₂), x₁ ⟨i, h₁⟩ = x₂ ⟨i, h₂⟩) :
    evalRatAffine c x₁ = evalRatAffine c x₂ := by
  dsimp only [evalRatAffine]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ finCongr hN j) (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ h ↦ (finCongr hN).injective h)
    (fun j _ ↦ ⟨(finCongr hN).symm j, Finset.mem_univ _, (finCongr hN).apply_symm_apply j⟩)
    fun j _ ↦ ?_
  simp only [finCongr_apply, Fin.val_cast]
  rw [hx j.1 j.2 (hN ▸ j.2)]
  rfl

/-- Exactness of `fmElimVars` over `ℝ`: eliminating `M` variables from a finite system of
non-strict rational affine inequalities yields a finite system equivalent to the existential
projection over `Fin M → ℝ`. -/
theorem fmElimVars_iff {M k : ℕ} (cs : List (ℚ × List ℚ)) (y : Fin k → ℝ) :
    (∃ w : Fin M → ℝ, ∀ c ∈ cs, 0 ≤ evalRatAffine c (Fin.append w y)) ↔
      ∀ c' ∈ fmElimVars M cs, 0 ≤ evalRatAffine c' y := by
  induction M generalizing cs with
  | zero =>
    dsimp only [fmElimVars]
    have heval (w : Fin 0 → ℝ) (c : ℚ × List ℚ) :
        evalRatAffine c (Fin.append w y) = evalRatAffine c y :=
      evalRatAffine_congr (Nat.zero_add k) c (Fin.append w y) y fun i h₁ h₂ ↦ by
        have hi : Fin.append w y ⟨i, h₁⟩ =
            Fin.append w y (Fin.natAdd 0 ⟨i, h₂⟩) := congrArg (Fin.append w y) (Fin.ext (by simp))
        rw [hi, Fin.append_right]
    exact ⟨fun ⟨w, hw⟩ c hc ↦ heval w c ▸ hw c hc,
      fun h ↦ ⟨Fin.elim0, fun c hc ↦ (heval Fin.elim0 c).symm ▸ h c hc⟩⟩
  | succ m ih =>
    dsimp only [fmElimVars]
    rw [← ih (fmStepNonStrict cs)]
    have hstep (w₀ : ℝ) (w' : Fin m → ℝ) (c : ℚ × List ℚ) :
        evalRatAffine c (Fin.append (Fin.cons w₀ w') y) =
          evalRatAffine c (Fin.cons w₀ (Fin.append w' y)) :=
      evalRatAffine_congr (by omega) c _ _ fun i h₁ h₂ ↦ by
        cases i with
        | zero =>
          have hL : (⟨0, h₁⟩ : Fin ((m + 1) + k)) = Fin.castAdd k (0 : Fin (m + 1)) :=
            Fin.ext rfl
          rw [hL, Fin.append_left, Fin.cons_zero]; rfl
        | succ r =>
          change Fin.append (Fin.cons w₀ w') y ⟨r + 1, h₁⟩ =
            Fin.append w' y ⟨r, Nat.lt_of_succ_lt_succ h₂⟩
          by_cases hr : r < m
          · have hL : (⟨r + 1, h₁⟩ : Fin ((m + 1) + k)) =
                Fin.castAdd k (⟨r, hr⟩ : Fin m).succ := Fin.ext rfl
            have hR : (⟨r, Nat.lt_of_succ_lt_succ h₂⟩ : Fin (m + k)) =
                Fin.castAdd k ⟨r, hr⟩ := Fin.ext rfl
            rw [hL, hR, Fin.append_left, Fin.append_left, Fin.cons_succ]
          · have hlt_k : r - m < k := by omega
            have hL : (⟨r + 1, h₁⟩ : Fin ((m + 1) + k)) =
                Fin.natAdd (m + 1) ⟨r - m, hlt_k⟩ := Fin.ext (by simp; omega)
            have hR : (⟨r, Nat.lt_of_succ_lt_succ h₂⟩ : Fin (m + k)) =
                Fin.natAdd m ⟨r - m, hlt_k⟩ := Fin.ext (by simp; omega)
            rw [hL, hR, Fin.append_right, Fin.append_right]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨Fin.tail w, (fmStepNonStrict_iff cs (Fin.append (Fin.tail w) y)).mp ⟨w 0, ?_⟩⟩
      intro c hc
      rw [← hstep, Fin.cons_self_tail]
      exact hw c hc
    · rintro ⟨w', hw'⟩
      obtain ⟨w₀, hw₀⟩ := (fmStepNonStrict_iff cs (Fin.append w' y)).mpr hw'
      exact ⟨Fin.cons w₀ w', fun c hc ↦ (hstep w₀ w' c).symm ▸ hw₀ c hc⟩

end FourierMotzkin

/-! ### Part 3: Homogenized Piecewise-Linear Convex-Hull System and `computeChi` -/

section ComputeChi

/-- Map an `EventForm` into `MVTerm (Fin vs.length)` along `vs`, sending variables outside `vs`
to `.zero`. -/
def eventToFin (vs : List ℕ) (φ : EventForm) : MVTerm (Fin vs.length) :=
  φ.bind fun m ↦
    if h : m ∈ vs then .var ⟨vs.idxOf m, List.idxOf_lt_length_iff.mpr h⟩ else .zero

/-- `eventToFin vs φ` represents `freeOfEvent vs φ` in `FreeMVAlgebra (Fin vs.length)`. -/
theorem mk_eventToFin (vs : List ℕ) (φ : EventForm) :
    MVAlgebra.FreeMVAlgebra.mk (eventToFin vs φ) = freeOfEvent vs φ := by
  induction φ with
  | var m =>
    by_cases hm : m ∈ vs
    · have h1 : eventToFin vs (.var m) =
          .var ⟨vs.idxOf m, List.idxOf_lt_length_iff.mpr hm⟩ := by
        change (if h : m ∈ vs then _ else _) = _; simp only [hm, ↓reduceDIte]
      have h2 : freeOfEvent vs (.var m) =
          MVAlgebra.FreeMVAlgebra.var ⟨vs.idxOf m, List.idxOf_lt_length_iff.mpr hm⟩ := by
        change (if h : m ∈ vs then _ else _) = _; simp only [hm, ↓reduceDIte]
      rw [h1, h2]; rfl
    · have h1 : eventToFin vs (.var m) = .zero := by
        change (if h : m ∈ vs then _ else _) = _; simp only [hm, ↓reduceDIte]
      have h2 : freeOfEvent vs (.var m) = MVAlgebra.mvZero := by
        change (if h : m ∈ vs then _ else _) = _; simp only [hm, ↓reduceDIte]
      rw [h1, h2]; rfl
  | zero => rfl
  | neg ψ ih =>
    change MVAlgebra.mvNeg (MVAlgebra.FreeMVAlgebra.mk (eventToFin vs ψ)) =
      MVAlgebra.mvNeg (freeOfEvent vs ψ)
    rw [ih]
  | add ψ₁ ψ₂ ih₁ ih₂ =>
    change MVAlgebra.mvAdd (MVAlgebra.FreeMVAlgebra.mk (eventToFin vs ψ₁))
        (MVAlgebra.FreeMVAlgebra.mk (eventToFin vs ψ₂)) =
      MVAlgebra.mvAdd (freeOfEvent vs ψ₁) (freeOfEvent vs ψ₂)
    rw [ih₁, ih₂]

/-- Evaluating `eventToFin vs φ` on the unit cube agrees with `freeOfEvent vs φ`. -/
theorem eval_eventToFin (vs : List ℕ) (φ : EventForm) (x : Fin vs.length → unitInterval) :
    (eventToFin vs φ).eval x = MVAlgebra.FreeMVAlgebra.evalCube (freeOfEvent vs φ) x := by
  rw [← mk_eventToFin, MVAlgebra.FreeMVAlgebra.evalCube_mk]

/-- Basis vector `q • e_i` as a `List ℚ`. -/
def singleRatList : ℕ → ℚ → List ℚ
  | 0, q => [q]
  | i + 1, q => 0 :: singleRatList i q

/-- Non-strict rational unit-cube constraints `0 ≤ x_j ≤ 1` for `j : Fin n`. -/
def unitCubeIneqs : ℕ → List (ℚ × List ℚ)
  | 0 => []
  | m + 1 => (0, [1]) :: (1, [-1]) :: (unitCubeIneqs m).map fun (k, as) ↦ (k, 0 :: as)

/-- Piecewise-affine compilation of `MVTerm (Fin n)` into `(expr, constraints)` branches with
non-strict rational affine side constraints. -/
def termBranches {n : ℕ} : MVTerm (Fin n) → List ((ℚ × List ℚ) × List (ℚ × List ℚ))
  | .var i => [((0, singleRatList i.1 1), [])]
  | .zero => [((0, []), [])]
  | .neg a => (termBranches a).map fun (e, cs) ↦ ((1 - e.1, e.2.map (-·)), cs)
  | .add a b =>
    (termBranches a).flatMap fun (ea, csa) ↦
      (termBranches b).flatMap fun (eb, csb) ↦
        let sConst := ea.1 + eb.1
        let sCoeffs := zipAddRat ea.2 eb.2
        [ ((sConst, sCoeffs), (1 - sConst, sCoeffs.map (-·)) :: (csa ++ csb)),
          ((1, []), (sConst - 1, sCoeffs) :: (csa ++ csb)) ]

/-- Joint piecewise-affine branches `(exprs, cs)` for a list of terms `ts : List (MVTerm (Fin n))`,
incorporating `unitCubeIneqs n` into every branch. -/
def jointBranches {n : ℕ} : List (MVTerm (Fin n)) → List (List (ℚ × List ℚ) × List (ℚ × List ℚ))
  | [] => [([], unitCubeIneqs n)]
  | t :: ts =>
    (termBranches t).flatMap fun (e, cs) ↦
      (jointBranches ts).map fun (es', cs') ↦ (e :: es', cs ++ cs')

/-- Zero-pad or truncate a rational list to exact length `len`. -/
def padRatList (len : ℕ) (l : List ℚ) : List ℚ :=
  l.take len ++ List.replicate (len - l.length) 0

/-- Homogenized linear inequality system over `B * (n + 1) + k` variables encoding the convex hull
of the joint piecewise-affine branches `bs` of `k` formulas in `n` variables. -/
def homogBranchSys (n k : ℕ) (bs : List (List (ℚ × List ℚ) × List (ℚ × List ℚ))) :
    List (ℚ × List ℚ) :=
  let B := bs.length
  let zeroBlk := List.replicate (n + 1) (0 : ℚ)
  let mkSingle (r : Fin B) (blk : List ℚ) : List ℚ :=
    (List.finRange B).flatMap fun r' ↦ if r' = r then padRatList (n + 1) blk else zeroBlk
  let lamNonneg : List (ℚ × List ℚ) :=
    (List.finRange B).map fun r ↦ (0, mkSingle r [1])
  let lamSum : List (ℚ × List ℚ) :=
    [ (-1, (List.finRange B).flatMap fun _ ↦ padRatList (n + 1) [1]),
      (1, (List.finRange B).flatMap fun _ ↦ padRatList (n + 1) [-1]) ]
  let branchIneqs : List (ℚ × List ℚ) :=
    (List.finRange B).flatMap fun r ↦
      (bs[r.1]'r.2).2.map fun (c₀, c_as) ↦ (0, mkSingle r (c₀ :: c_as))
  let coordEqs : List (ℚ × List ℚ) :=
    (List.finRange k).flatMap fun i ↦
      [ (0, ((List.finRange B).flatMap fun r ↦
            let e := (bs[r.1]'r.2).1.getD i.1 (0, [])
            padRatList (n + 1) (e.1 :: e.2)) ++ singleRatList i.1 (-1)),
        (0, ((List.finRange B).flatMap fun r ↦
            let e := (bs[r.1]'r.2).1.getD i.1 (0, [])
            padRatList (n + 1) (-e.1 :: e.2.map (-·))) ++ singleRatList i.1 1) ]
  lamNonneg ++ lamSum ++ branchIneqs ++ coordEqs

/-- Convert a non-strict rational affine inequality `0 ≤ c₀ + ∑_i as_i y_i` into a `sharpTerm`
whose oneset on `Fin k → unitInterval` equals its solution set. -/
def ratIneqToSharpTerm {k : ℕ} (c : ℚ × List ℚ) : MVTerm (Fin k) :=
  let D : ℕ := c.2.foldr (fun q d ↦ Nat.lcm q.den d) c.1.den
  let scale (q : ℚ) : ℤ := q.num * ((D / q.den : ℕ) : ℤ)
  sharpTerm ⟨1 + scale c.1, fun i : Fin k ↦ scale (c.2.getD i.1 0)⟩

/-- Computable Łukasiewicz formula `χ_{vs, es}` whose oneset on `Fin es.length → unitInterval`
equals `coherentSetCube (fun i ↦ freeOfEvent vs (es.get i))`. -/
def computeChi (vs : List ℕ) (es : List EventForm) : MVTerm (Fin es.length) :=
  let n := vs.length
  let k := es.length
  let bs := jointBranches (es.map (eventToFin vs))
  let ineqs := fmElimVars (bs.length * (n + 1)) (homogBranchSys n k bs)
  MVTerm.conjList (ineqs.map ratIneqToSharpTerm)

/-- Definitional unfolding of `computeChi`. -/
theorem computeChi_def (vs : List ℕ) (es : List EventForm) :
    computeChi vs es =
      let n := vs.length
      let k := es.length
      let bs := jointBranches (es.map (eventToFin vs))
      let ineqs := fmElimVars (bs.length * (n + 1)) (homogBranchSys n k bs)
      MVTerm.conjList (ineqs.map ratIneqToSharpTerm) := by rfl

private lemma getD_singleRatList (i m : ℕ) (q : ℚ) :
    (singleRatList i q).getD m 0 = if m = i then q else 0 := by
  induction i generalizing m with
  | zero => cases m with | zero => rfl | succ _ => simp [singleRatList]
  | succ i ih =>
    cases m with
    | zero => rfl
    | succ m' => simpa [singleRatList] using ih m'

private lemma getD_map_neg (as : List ℚ) (i : ℕ) : (as.map (-·)).getD i 0 = -as.getD i 0 := by
  induction as generalizing i with
  | nil => simp
  | cons _ _ ih => cases i with | zero => rfl | succ j => exact ih j

private lemma evalRatAffine_sub_neg {n : ℕ} (c k : ℚ) (as : List ℚ) (x : Fin n → ℝ) :
    evalRatAffine (c - k, as.map (-·)) x = (c : ℝ) - evalRatAffine (k, as) x := by
  simp only [evalRatAffine, getD_map_neg, Rat.cast_sub, Rat.cast_neg, neg_mul,
    Finset.sum_neg_distrib]
  ring

private lemma termBranches_sound {n : ℕ} (t : MVTerm (Fin n)) (x : Fin n → unitInterval) :
    ∀ p ∈ termBranches t,
      (∀ c ∈ p.2, 0 ≤ evalRatAffine c (fun i ↦ (x i : ℝ))) →
      ((t.eval x : unitInterval) : ℝ) = evalRatAffine p.1 (fun i ↦ (x i : ℝ)) := by
  induction t with
  | var i =>
    intro p hp _; rcases List.mem_singleton.mp hp with rfl
    rw [evalRatAffine, Rat.cast_zero, zero_add]; simp_rw [getD_singleRatList]
    rw [Finset.sum_eq_single i] <;> simp (config := { contextual := true }) [Fin.val_ne_of_ne]
  | zero =>
    intro p hp _; rcases List.mem_singleton.mp hp with rfl
    simp [evalRatAffine, MVTerm.eval_zero, coe_mvZero_icc]
  | neg a ih =>
    intro p hp hcs; obtain ⟨pa, hpa, rfl⟩ := List.mem_map.mp hp
    rw [MVTerm.eval_neg, coe_mvNeg_icc, ih pa hpa hcs, evalRatAffine_sub_neg, Rat.cast_one]
  | add a b iha ihb =>
    intro p hp hcs
    obtain ⟨⟨ea, csa⟩, hpa, hp1⟩ := List.mem_flatMap.mp hp
    obtain ⟨⟨eb, csb⟩, hpb, hp2⟩ := List.mem_flatMap.mp hp1
    rcases List.mem_cons.mp hp2 with rfl | hp3
    · have ha := iha _ hpa fun c hc ↦
        hcs c (List.mem_cons_of_mem _ (List.mem_append_left _ hc))
      have hb := ihb _ hpb fun c hc ↦
        hcs c (List.mem_cons_of_mem _ (List.mem_append_right _ hc))
      have hself := hcs _ List.mem_cons_self
      rw [evalRatAffine_sub_neg, evalRatAffine_zipAddRat, Rat.cast_one, sub_nonneg,
        ← ha, ← hb] at hself
      rw [MVTerm.eval_add, coe_mvAdd_icc, inf_eq_left.mpr hself, evalRatAffine_zipAddRat, ha, hb]
    · rcases List.mem_singleton.mp hp3 with rfl
      have ha := iha _ hpa fun c hc ↦
        hcs c (List.mem_cons_of_mem _ (List.mem_append_left _ hc))
      have hb := ihb _ hpb fun c hc ↦
        hcs c (List.mem_cons_of_mem _ (List.mem_append_right _ hc))
      have hself := hcs _ List.mem_cons_self
      have hsub1 : evalRatAffine (ea.1 + eb.1 - 1, zipAddRat ea.2 eb.2) (fun i ↦ (x i : ℝ)) =
          evalRatAffine ea (fun i ↦ (x i : ℝ)) + evalRatAffine eb (fun i ↦ (x i : ℝ)) - 1 := by
        simp only [evalRatAffine, getD_zipAddRat, Rat.cast_sub, Rat.cast_add, Rat.cast_one,
          add_mul, Finset.sum_add_distrib]; ring
      rw [hsub1, sub_nonneg, ← ha, ← hb] at hself
      rw [MVTerm.eval_add, coe_mvAdd_icc, inf_eq_right.mpr hself]
      simp [evalRatAffine]

private lemma termBranches_complete {n : ℕ} (t : MVTerm (Fin n)) (x : Fin n → unitInterval) :
    ∃ p ∈ termBranches t, ∀ c ∈ p.2, 0 ≤ evalRatAffine c (fun i ↦ (x i : ℝ)) := by
  induction t with
  | var _ | zero => exact ⟨_, List.mem_singleton.mpr rfl, by simp⟩
  | neg _ ih => obtain ⟨pa, hpa, hcs⟩ := ih; exact ⟨_, List.mem_map.mpr ⟨pa, hpa, rfl⟩, hcs⟩
  | add a b iha ihb =>
    obtain ⟨⟨ea, csa⟩, hpa, hcsa⟩ := iha
    obtain ⟨⟨eb, csb⟩, hpb, hcsb⟩ := ihb
    have ha := termBranches_sound a x (ea, csa) hpa hcsa
    have hb := termBranches_sound b x (eb, csb) hpb hcsb
    rcases le_total (((a.eval x : unitInterval) : ℝ) + ((b.eval x : unitInterval) : ℝ)) 1 with
      hle | hge
    · refine ⟨_, List.mem_flatMap.mpr ⟨(ea, csa), hpa, List.mem_flatMap.mpr ⟨(eb, csb), hpb,
        List.mem_cons_self⟩⟩, fun c hc ↦ ?_⟩
      rcases List.mem_cons.mp hc with rfl | hm
      · rw [evalRatAffine_sub_neg, evalRatAffine_zipAddRat, Rat.cast_one, ← ha, ← hb]
        exact sub_nonneg.mpr hle
      · exact (List.mem_append.mp hm).elim (hcsa c) (hcsb c)
    · refine ⟨_, List.mem_flatMap.mpr ⟨(ea, csa), hpa, List.mem_flatMap.mpr ⟨(eb, csb), hpb,
        List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)⟩⟩, fun c hc ↦ ?_⟩
      rcases List.mem_cons.mp hc with rfl | hm
      · simp only [evalRatAffine, getD_zipAddRat, Rat.cast_sub, Rat.cast_add, Rat.cast_one,
          add_mul, Finset.sum_add_distrib]
        dsimp only [evalRatAffine] at ha hb
        linarith
      · exact (List.mem_append.mp hm).elim (hcsa c) (hcsb c)

private def homogAffine {n : ℕ} (c : ℚ × List ℚ) (lam : ℝ) (z : Fin n → ℝ) : ℝ :=
  (c.1 : ℝ) * lam + ∑ j : Fin n, ((c.2.getD j.1 0 : ℚ) : ℝ) * z j

private lemma unitCubeIneqs_homog :
    ∀ {n : ℕ} (lam : ℝ) (z : Fin n → ℝ),
      (∀ c ∈ unitCubeIneqs n, 0 ≤ homogAffine c lam z) ↔
        ∀ j : Fin n, 0 ≤ z j ∧ z j ≤ lam
  | 0, _, _ => by simp [unitCubeIneqs]
  | m + 1, lam, z => by
    have h0 : 0 ≤ homogAffine (0, [1]) lam z ↔ 0 ≤ z 0 := by
      simp [homogAffine, Fin.sum_univ_succ]
    have h1 : 0 ≤ homogAffine (1, [-1]) lam z ↔ z 0 ≤ lam := by
      simp only [homogAffine, Fin.sum_univ_succ, Rat.cast_one, one_mul, Fin.val_zero,
        Fin.val_succ, List.getD_cons_zero, Rat.cast_neg, neg_one_mul, List.getD_cons_succ,
        List.getD_nil, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hshift (k : ℚ) (as : List ℚ) :
        homogAffine (k, 0 :: as) lam z = homogAffine (k, as) lam (fun i ↦ z i.succ) := by
      simp [homogAffine, Fin.sum_univ_succ]
    have ih := unitCubeIneqs_homog lam (fun i : Fin m ↦ z i.succ)
    refine ⟨fun hall j ↦ ?_, fun hz c hc ↦ ?_⟩
    · cases j using Fin.cases with
      | zero =>
        exact ⟨h0.mp (hall _ List.mem_cons_self),
          h1.mp (hall _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
      | succ i =>
        refine ih.mp (fun ⟨k, as⟩ hc ↦ ?_) i
        have hm := hall (k, 0 :: as) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨(k, as), hc, rfl⟩)))
        rwa [hshift] at hm
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact h0.mpr (hz 0).1
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact h1.mpr (hz 0).2
        · obtain ⟨⟨k, as⟩, hc0, rfl⟩ := List.mem_map.mp hc
          rw [hshift]
          exact ih.mpr (fun i ↦ hz i.succ) (k, as) hc0

private lemma unitCubeIneqs_iff {n : ℕ} (x : Fin n → ℝ) :
    (∀ c ∈ unitCubeIneqs n, 0 ≤ evalRatAffine c x) ↔ ∀ j : Fin n, 0 ≤ x j ∧ x j ≤ 1 := by
  have heq (c : ℚ × List ℚ) : evalRatAffine c x = homogAffine c 1 x := by
    simp [evalRatAffine, homogAffine]
  simp_rw [heq]
  exact unitCubeIneqs_homog 1 x

private lemma jointBranches_unitCubeIneqs {n : ℕ} (ts : List (MVTerm (Fin n))) :
    ∀ p ∈ jointBranches ts, ∀ c ∈ unitCubeIneqs n, c ∈ p.2 := by
  induction ts with
  | nil =>
    intro p hp c hc
    rcases List.mem_singleton.mp hp with rfl
    exact hc
  | cons t ts ih =>
    intro p hp c hc
    obtain ⟨⟨e, cs⟩, _, hp1⟩ := List.mem_flatMap.mp hp
    obtain ⟨⟨es', cs'⟩, hps, rfl⟩ := List.mem_map.mp hp1
    exact List.mem_append_right _ (ih _ hps c hc)

private lemma jointBranches_sound {n : ℕ} :
    ∀ (ts : List (MVTerm (Fin n))) (x : Fin n → unitInterval)
      (p : List (ℚ × List ℚ) × List (ℚ × List ℚ)),
      p ∈ jointBranches ts →
      (∀ c ∈ p.2, 0 ≤ evalRatAffine c (fun j ↦ (x j : ℝ))) →
      ∀ (i : ℕ) (hi : i < ts.length),
        (((ts[i]'hi).eval x : unitInterval) : ℝ) =
          evalRatAffine (p.1.getD i (0, [])) (fun j ↦ (x j : ℝ))
  | [], _, _, _, _, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | t :: ts, x, p, hp, hcs, i, hi => by
    obtain ⟨⟨e, cs⟩, he, hp1⟩ := List.mem_flatMap.mp hp
    obtain ⟨⟨es', cs'⟩, hps, rfl⟩ := List.mem_map.mp hp1
    cases i with
    | zero =>
      exact termBranches_sound t x (e, cs) he fun c hc ↦
        hcs c (List.mem_append_left _ hc)
    | succ i' =>
      exact jointBranches_sound ts x (es', cs') hps
        (fun c hc ↦ hcs c (List.mem_append_right _ hc)) i' (Nat.lt_of_succ_lt_succ hi)

private lemma jointBranches_complete {n : ℕ} (ts : List (MVTerm (Fin n)))
    (x : Fin n → unitInterval) :
    ∃ p ∈ jointBranches ts, ∀ c ∈ p.2, 0 ≤ evalRatAffine c (fun j ↦ (x j : ℝ)) := by
  induction ts with
  | nil =>
    exact ⟨([], unitCubeIneqs n), List.mem_singleton.mpr rfl,
      (unitCubeIneqs_iff (fun j ↦ (x j : ℝ))).mpr fun j ↦ (x j).2⟩
  | cons t ts ih =>
    obtain ⟨⟨e, cs⟩, he, hcs⟩ := termBranches_complete t x
    obtain ⟨⟨es', cs'⟩, hps, hcs'⟩ := ih
    refine ⟨(e :: es', cs ++ cs'),
      List.mem_flatMap.mpr ⟨(e, cs), he, List.mem_map.mpr ⟨(es', cs'), hps, rfl⟩⟩,
      fun c hc ↦ (List.mem_append.mp hc).elim (hcs c) (hcs' c)⟩

private lemma length_padRatList (len : ℕ) (l : List ℚ) : (padRatList len l).length = len := by
  simp only [padRatList, List.length_append, List.length_take, List.length_replicate]; omega

private lemma getD_padRatList (len : ℕ) (l : List ℚ) {i : ℕ} (hi : i < len) :
    (padRatList len l).getD i 0 = l.getD i 0 := by
  dsimp only [padRatList]
  by_cases hlt : i < l.length
  · have htake : i < (l.take len).length := by simp [hi, hlt]
    rw [list_getD_eq_getElem _ 0 i (Nat.lt_of_lt_of_le htake (by simp)),
      List.getElem_append_left htake, List.getElem_take, list_getD_eq_getElem _ 0 i hlt]
  · have hge : (l.take len).length ≤ i := by simp; omega
    have hall : i < (l.take len ++ List.replicate (len - l.length) 0).length := by simp; omega
    rw [list_getD_eq_getElem _ 0 i hall, List.getElem_append_right hge, List.getElem_replicate,
      list_getD_eq_default _ 0 i (Nat.le_of_not_lt hlt)]

private lemma length_flatMap_blocks {α : Type*} (s : ℕ) :
    ∀ (l : List α) (f : α → List ℚ), (∀ a ∈ l, (f a).length = s) →
      (l.flatMap f).length = l.length * s
  | [], _, _ => by simp
  | a :: rest, f, hf => by
    rw [List.flatMap_cons, List.length_append, hf a List.mem_cons_self,
      length_flatMap_blocks s rest f fun b hb ↦ hf b (List.mem_cons_of_mem _ hb),
      List.length_cons, Nat.succ_mul, Nat.add_comm]

private lemma getD_flatMap_blocks {α : Type*} (s : ℕ) :
    ∀ (l : List α) (f : α → List ℚ), (∀ a ∈ l, (f a).length = s) →
      ∀ (p : ℕ) (hp : p < l.length) (u : ℕ) (_ : u < s),
        (l.flatMap f).getD (p * s + u) 0 = (f (l[p]'hp)).getD u 0
  | [], _, _, _, hp, _, _ => False.elim (Nat.not_lt_zero _ hp)
  | a :: rest, f, hf, p, hp, u, hu => by
    have hfa : (f a).length = s := hf a List.mem_cons_self
    have hrest : ∀ b ∈ rest, (f b).length = s := fun b hb ↦ hf b (List.mem_cons_of_mem _ hb)
    have hlen_rest : (rest.flatMap f).length = rest.length * s :=
      length_flatMap_blocks s rest f hrest
    rw [List.flatMap_cons]
    cases p with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have hu_fa : u < (f a).length := hfa ▸ hu
      rw [list_getD_eq_getElem _ 0 u (Nat.lt_of_lt_of_le hu_fa (by simp)),
        List.getElem_append_left hu_fa, list_getD_eq_getElem _ 0 u hu_fa]
    | succ p' =>
      have hp' : p' < rest.length := Nat.lt_of_succ_lt_succ hp
      have hidx : (p' + 1) * s + u = s + (p' * s + u) := by ring
      rw [hidx, List.getElem_cons_succ]
      have hlt_rest : p' * s + u < (rest.flatMap f).length := by
        rw [hlen_rest]
        calc p' * s + u < p' * s + s := by omega
          _ = (p' + 1) * s := by ring
          _ ≤ rest.length * s := Nat.mul_le_mul_right s hp'
      have hge_fa : (f a).length ≤ s + (p' * s + u) := by omega
      have hall : s + (p' * s + u) < (f a ++ rest.flatMap f).length := by
        rw [List.length_append, hfa]; omega
      rw [list_getD_eq_getElem _ 0 _ hall, List.getElem_append_right hge_fa]
      have hsub : s + (p' * s + u) - (f a).length = p' * s + u := by omega
      simp only [hsub, ← list_getD_eq_getElem _ 0 _ hlt_rest]
      exact getD_flatMap_blocks s rest f hrest p' hp' u hu

private def unpackLam {B n : ℕ} (w : Fin (B * (n + 1)) → ℝ) (r : Fin B) : ℝ :=
  w ⟨r.1 * (n + 1),
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self r.1) (Nat.succ_pos n)).trans_le
      (Nat.mul_le_mul_right (n + 1) r.2)⟩

private def unpackZ {B n : ℕ} (w : Fin (B * (n + 1)) → ℝ) (r : Fin B) (j : Fin n) : ℝ :=
  w ⟨r.1 * (n + 1) + (j.1 + 1), by
    calc r.1 * (n + 1) + (j.1 + 1) < r.1 * (n + 1) + (n + 1) := by omega
      _ = (r.1 + 1) * (n + 1) := by ring
      _ ≤ B * (n + 1) := Nat.mul_le_mul_right (n + 1) r.2⟩

private def packWitness {B n : ℕ} (lam : Fin B → ℝ) (z : Fin B → Fin n → ℝ) :
    Fin (B * (n + 1)) → ℝ := fun idx ↦
  let r : Fin B := ⟨idx.1 / (n + 1), Nat.div_lt_of_lt_mul (by linarith [idx.2])⟩
  let rem := idx.1 % (n + 1)
  if h0 : rem = 0 then lam r
  else z r ⟨rem - 1, by
    have hlt : rem < n + 1 := Nat.mod_lt idx.1 (by omega)
    omega⟩

private lemma unpackLam_pack {B n : ℕ} (lam : Fin B → ℝ) (z : Fin B → Fin n → ℝ) (r : Fin B) :
    unpackLam (packWitness lam z) r = lam r := by
  dsimp only [unpackLam, packWitness]
  have hdiv : r.1 * (n + 1) / (n + 1) = r.1 := Nat.mul_div_left r.1 (Nat.succ_pos n)
  have hmod : r.1 * (n + 1) % (n + 1) = 0 := Nat.mul_mod_left r.1 (n + 1)
  simp only [hdiv, hmod, ↓reduceDIte]

private lemma unpackZ_pack {B n : ℕ} (lam : Fin B → ℝ) (z : Fin B → Fin n → ℝ)
    (r : Fin B) (j : Fin n) :
    unpackZ (packWitness lam z) r j = z r j := by
  dsimp only [unpackZ, packWitness]
  have hlt : j.1 + 1 < n + 1 := Nat.succ_lt_succ j.2
  have hdiv : (r.1 * (n + 1) + (j.1 + 1)) / (n + 1) = r.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos n), Nat.div_eq_of_lt hlt,
      Nat.zero_add]
  have hmod : (r.1 * (n + 1) + (j.1 + 1)) % (n + 1) = j.1 + 1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  simp only [hdiv, hmod, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]

private lemma sum_fin_mul_succ {B n : ℕ} (F : Fin (B * (n + 1)) → ℝ) :
    ∑ idx : Fin (B * (n + 1)), F idx =
      ∑ r : Fin B,
        (F ⟨r.1 * (n + 1),
            (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self r.1) (Nat.succ_pos n)).trans_le
              (Nat.mul_le_mul_right (n + 1) r.2)⟩ +
          ∑ j : Fin n, F ⟨r.1 * (n + 1) + (j.1 + 1), by
            calc r.1 * (n + 1) + (j.1 + 1) < r.1 * (n + 1) + (n + 1) := by omega
              _ = (r.1 + 1) * (n + 1) := by ring
              _ ≤ B * (n + 1) := Nat.mul_le_mul_right (n + 1) r.2⟩) := by
  let e : Fin B × Fin (n + 1) ≃ Fin (B * (n + 1)) :=
    { toFun := fun ⟨r, u⟩ ↦ ⟨r.1 * (n + 1) + u.1, by
        calc r.1 * (n + 1) + u.1 < r.1 * (n + 1) + (n + 1) := by omega
          _ = (r.1 + 1) * (n + 1) := by ring
          _ ≤ B * (n + 1) := Nat.mul_le_mul_right (n + 1) r.2⟩
      invFun := fun idx ↦ (⟨idx.1 / (n + 1), Nat.div_lt_of_lt_mul (by linarith [idx.2])⟩,
        ⟨idx.1 % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)
      left_inv := fun ⟨r, u⟩ ↦ by
        ext
        · dsimp only
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos n),
            Nat.div_eq_of_lt u.2, Nat.zero_add]
        · dsimp only
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.2]
      right_inv := fun idx ↦ Fin.ext (by
        dsimp only
        have h := Nat.div_add_mod idx.1 (n + 1)
        linarith) }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fin.sum_univ_succ]
  rfl

private lemma evalRatAffine_blockRow {B n k : ℕ} (c₀ : ℚ) (blk : Fin B → List ℚ)
    (hblk : ∀ r : Fin B, (blk r).length = n + 1) (yCoeffs : List ℚ)
    (w : Fin (B * (n + 1)) → ℝ) (y : Fin k → ℝ) :
    evalRatAffine (c₀, ((List.finRange B).flatMap blk) ++ yCoeffs) (Fin.append w y) =
      (c₀ : ℝ) +
        (∑ r : Fin B, (((blk r).getD 0 0 : ℝ) * unpackLam w r +
          ∑ j : Fin n, ((blk r).getD (j.1 + 1) 0 : ℝ) * unpackZ w r j)) +
        ∑ i : Fin k, (yCoeffs.getD i.1 0 : ℝ) * y i := by
  let flat := (List.finRange B).flatMap blk
  have hflat_len : flat.length = B * (n + 1) := by
    have h := length_flatMap_blocks (n + 1) (List.finRange B) blk fun r _ ↦ hblk r
    simpa [flat] using h
  dsimp only [evalRatAffine]
  rw [Fin.sum_univ_add, add_assoc]
  congr 1
  congr 1
  · have hleft : ∑ idx : Fin (B * (n + 1)),
        (((flat ++ yCoeffs).getD (Fin.castAdd k idx).1 0 : ℚ) : ℝ) *
          Fin.append w y (Fin.castAdd k idx) =
        ∑ idx : Fin (B * (n + 1)), ((flat.getD idx.1 0 : ℚ) : ℝ) * w idx := by
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [Fin.append_left, Fin.val_castAdd]
      have hlt : idx.1 < flat.length := by omega
      rw [list_getD_eq_getElem _ 0 idx.1 (Nat.lt_of_lt_of_le hlt (by simp)),
        List.getElem_append_left hlt, list_getD_eq_getElem _ 0 idx.1 hlt]
    rw [hleft, sum_fin_mul_succ]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hget (u : ℕ) (hu : u < n + 1) :
        flat.getD (r.1 * (n + 1) + u) 0 = (blk r).getD u 0 := by
      have hm := getD_flatMap_blocks (n + 1) (List.finRange B) blk (fun r' _ ↦ hblk r')
        r.1 (by simp [r.2]) u hu
      simpa [flat] using hm
    have h0 := hget 0 (Nat.succ_pos n)
    simp only [Nat.add_zero] at h0
    rw [h0]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [hget (j.1 + 1) (Nat.succ_lt_succ j.2)]; rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.append_right, Fin.val_natAdd]
    congr 2
    by_cases hi : i.1 < yCoeffs.length
    · have hall : B * (n + 1) + i.1 < (flat ++ yCoeffs).length := by simp [hflat_len, hi]
      have hge : flat.length ≤ B * (n + 1) + i.1 := by omega
      rw [list_getD_eq_getElem _ 0 _ hall, List.getElem_append_right hge,
        list_getD_eq_getElem _ 0 _ hi]
      congr 1; omega
    · have hall : (flat ++ yCoeffs).length ≤ B * (n + 1) + i.1 := by simp [hflat_len]; omega
      rw [list_getD_eq_default _ 0 _ hall, list_getD_eq_default _ 0 _ (Nat.le_of_not_lt hi)]

private lemma padRatList_homog {n : ℕ} (c : ℚ × List ℚ) (lam : ℝ) (z : Fin n → ℝ) :
    ((padRatList (n + 1) (c.1 :: c.2)).getD 0 0 : ℝ) * lam +
        ∑ j : Fin n, ((padRatList (n + 1) (c.1 :: c.2)).getD (j.1 + 1) 0 : ℝ) * z j =
      homogAffine c lam z := by
  rw [getD_padRatList (n + 1) _ (Nat.succ_pos n)]
  dsimp only [homogAffine]
  have h0 : (c.1 :: c.2).getD 0 0 = c.1 := rfl
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [getD_padRatList (n + 1) _ (Nat.succ_lt_succ j.2)]
  rfl

private lemma homogBranchSys_holds_iff {n k : ℕ}
    (bs : List (List (ℚ × List ℚ) × List (ℚ × List ℚ)))
    (w : Fin (bs.length * (n + 1)) → ℝ) (y : Fin k → ℝ) :
    (∀ c ∈ homogBranchSys n k bs, 0 ≤ evalRatAffine c (Fin.append w y)) ↔
      (∀ r : Fin bs.length, 0 ≤ unpackLam w r) ∧
      (∑ r : Fin bs.length, unpackLam w r = 1) ∧
      (∀ r : Fin bs.length, ∀ c ∈ (bs[r.1]'r.2).2,
        0 ≤ homogAffine c (unpackLam w r) (unpackZ w r)) ∧
      (∀ i : Fin k, y i = ∑ r : Fin bs.length,
        homogAffine ((bs[r.1]'r.2).1.getD i.1 (0, [])) (unpackLam w r) (unpackZ w r)) := by
  let B := bs.length
  let zeroBlk := List.replicate (n + 1) (0 : ℚ)
  let mkSingle (r : Fin B) (blk : List ℚ) : Fin B → List ℚ :=
    fun r' ↦ if r' = r then padRatList (n + 1) blk else zeroBlk
  have hmk_len (r : Fin B) (blk : List ℚ) (r' : Fin B) : (mkSingle r blk r').length = n + 1 := by
    dsimp only [mkSingle]; split_ifs <;> simp [length_padRatList, zeroBlk]
  have hzero_homog (z : Fin n → ℝ) (lam : ℝ) :
      ((zeroBlk.getD 0 0 : ℚ) : ℝ) * lam +
        ∑ j : Fin n, ((zeroBlk.getD (j.1 + 1) 0 : ℚ) : ℝ) * z j = 0 := by
    have h0 : zeroBlk.getD 0 0 = 0 := by
      rw [list_getD_eq_getElem _ 0 0 (by simp [zeroBlk]), List.getElem_replicate]
    have hj (j : Fin n) : zeroBlk.getD (j.1 + 1) 0 = 0 := by
      rw [list_getD_eq_getElem _ 0 (j.1 + 1) (by simp [zeroBlk, j.2]), List.getElem_replicate]
    simp only [h0, hj, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have heval_single (r : Fin B) (c : ℚ × List ℚ) :
      evalRatAffine (0, ((List.finRange B).flatMap (mkSingle r (c.1 :: c.2)))) (Fin.append w y) =
        homogAffine c (unpackLam w r) (unpackZ w r) := by
    have happ : (List.finRange B).flatMap (mkSingle r (c.1 :: c.2)) =
        (List.finRange B).flatMap (mkSingle r (c.1 :: c.2)) ++ [] := (List.append_nil _).symm
    rw [happ, evalRatAffine_blockRow 0 _ (hmk_len r _) [] w y]
    simp only [Rat.cast_zero, zero_add, List.getD_nil, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single r]
    · simp only [mkSingle, ↓reduceIte]; exact padRatList_homog c _ _
    · intro r' _ hr'; simp only [mkSingle, hr', ↓reduceIte]; exact hzero_homog _ _
    · intro hr; exact False.elim (hr (Finset.mem_univ r))
  have heval_lamSum (q : ℚ) (c₀ : ℚ) :
      evalRatAffine (c₀, (List.finRange B).flatMap fun _ ↦ padRatList (n + 1) [q])
        (Fin.append w y) = (c₀ : ℝ) + ∑ r : Fin B, (q : ℝ) * unpackLam w r := by
    have happ : ((List.finRange B).flatMap fun _ ↦ padRatList (n + 1) [q]) =
        ((List.finRange B).flatMap fun _ ↦ padRatList (n + 1) [q]) ++ [] :=
      (List.append_nil _).symm
    rw [happ, evalRatAffine_blockRow c₀ _ (fun _ ↦ length_padRatList _ _) [] w y]
    simp only [List.getD_nil, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hp := padRatList_homog (q, []) (unpackLam w r) (unpackZ w r)
    simpa [homogAffine] using hp
  have heval_coordPos (i : Fin k) :
      evalRatAffine (0, ((List.finRange B).flatMap fun r : Fin B ↦
            let e := (bs[r.1]'r.2).1.getD i.1 (0, [])
            padRatList (n + 1) (e.1 :: e.2)) ++ singleRatList i.1 (-1)) (Fin.append w y) =
        (∑ r : Fin B, homogAffine ((bs[r.1]'r.2).1.getD i.1 (0, []))
          (unpackLam w r) (unpackZ w r)) - y i := by
    rw [evalRatAffine_blockRow 0 _ (fun _ ↦ length_padRatList _ _) _ w y]
    simp only [Rat.cast_zero, zero_add, getD_singleRatList]
    have hy : ∑ m : Fin k, ((if m.1 = i.1 then (-1 : ℚ) else 0 : ℚ) : ℝ) * y m = -y i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro m _ hm; simp [Fin.val_ne_of_ne hm]
      · intro hi'; exact False.elim (hi' (Finset.mem_univ i))
    rw [hy]
    have hsum : ∑ r : Fin B,
        ((((padRatList (n + 1) (((bs[r.1]'r.2).1.getD i.1 (0, [])).1 ::
            ((bs[r.1]'r.2).1.getD i.1 (0, [])).2)).getD 0 0 : ℚ) : ℝ) * unpackLam w r +
          ∑ j : Fin n,
            (((padRatList (n + 1) (((bs[r.1]'r.2).1.getD i.1 (0, [])).1 ::
              ((bs[r.1]'r.2).1.getD i.1 (0, [])).2)).getD (j.1 + 1) 0 : ℚ) : ℝ) *
              unpackZ w r j) =
        ∑ r : Fin B, homogAffine ((bs[r.1]'r.2).1.getD i.1 (0, []))
          (unpackLam w r) (unpackZ w r) :=
      Finset.sum_congr rfl fun r _ ↦ padRatList_homog _ _ _
    rw [hsum]; ring
  have heval_coordNeg (i : Fin k) :
      evalRatAffine (0, ((List.finRange B).flatMap fun r : Fin B ↦
            let e := (bs[r.1]'r.2).1.getD i.1 (0, [])
            padRatList (n + 1) (-e.1 :: e.2.map (-·))) ++ singleRatList i.1 1) (Fin.append w y) =
        y i - ∑ r : Fin B, homogAffine ((bs[r.1]'r.2).1.getD i.1 (0, []))
          (unpackLam w r) (unpackZ w r) := by
    rw [evalRatAffine_blockRow 0 _ (fun _ ↦ length_padRatList _ _) _ w y]
    simp only [Rat.cast_zero, zero_add, getD_singleRatList]
    have hy : ∑ m : Fin k, ((if m.1 = i.1 then (1 : ℚ) else 0 : ℚ) : ℝ) * y m = y i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro m _ hm; simp [Fin.val_ne_of_ne hm]
      · intro hi'; exact False.elim (hi' (Finset.mem_univ i))
    rw [hy]
    have hsum : ∑ r : Fin B,
        ((((padRatList (n + 1) (-((bs[r.1]'r.2).1.getD i.1 (0, [])).1 ::
            ((bs[r.1]'r.2).1.getD i.1 (0, [])).2.map (-·))).getD 0 0 : ℚ) : ℝ) * unpackLam w r +
          ∑ j : Fin n,
            (((padRatList (n + 1) (-((bs[r.1]'r.2).1.getD i.1 (0, [])).1 ::
              ((bs[r.1]'r.2).1.getD i.1 (0, [])).2.map (-·))).getD (j.1 + 1) 0 : ℚ) : ℝ) *
              unpackZ w r j) =
        -∑ r : Fin B, homogAffine ((bs[r.1]'r.2).1.getD i.1 (0, []))
          (unpackLam w r) (unpackZ w r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      let e := (bs[r.1]'r.2).1.getD i.1 (0, [])
      have hp := padRatList_homog (-e.1, e.2.map (-·)) (unpackLam w r) (unpackZ w r)
      have hneg : homogAffine (-e.1, e.2.map (-·)) (unpackLam w r) (unpackZ w r) =
          -homogAffine e (unpackLam w r) (unpackZ w r) := by
        simp only [homogAffine, getD_map_neg, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]; ring
      exact hp.trans hneg
    rw [hsum]; ring
  constructor
  · intro hall
    have h1 : ∀ r : Fin B, 0 ≤ unpackLam w r := fun r ↦ by
      have hm := hall (0, (List.finRange B).flatMap (mkSingle r [1])) (by
        dsimp only [homogBranchSys]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩))))
      have hs := heval_single r (1, [])
      simp only [homogAffine, Rat.cast_one, one_mul, List.getD_nil, Rat.cast_zero, zero_mul,
        Finset.sum_const_zero, add_zero] at hs
      linarith
    have h2 : ∑ r : Fin B, unpackLam w r = 1 := by
      have hlo := hall (-1, (List.finRange B).flatMap fun _ ↦ padRatList (n + 1) [1]) (by
        dsimp only [homogBranchSys]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          List.mem_cons_self)))
      have hhi := hall (1, (List.finRange B).flatMap fun _ ↦ padRatList (n + 1) [-1]) (by
        dsimp only [homogBranchSys]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))))
      rw [heval_lamSum 1 (-1)] at hlo
      rw [heval_lamSum (-1) 1] at hhi
      simp only [Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul, Finset.sum_neg_distrib]
        at hlo hhi
      linarith
    have h3 : ∀ r : Fin B, ∀ c ∈ (bs[r.1]'r.2).2,
        0 ≤ homogAffine c (unpackLam w r) (unpackZ w r) := fun r ⟨c₀, c_as⟩ hc ↦ by
      have hm := hall (0, (List.finRange B).flatMap (mkSingle r (c₀ :: c_as))) (by
        dsimp only [homogBranchSys]
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨r, List.mem_finRange r,
            List.mem_map.mpr ⟨(c₀, c_as), hc, rfl⟩⟩)))
      rwa [heval_single r (c₀, c_as)] at hm
    have h4 : ∀ i : Fin k, y i = ∑ r : Fin B,
        homogAffine ((bs[r.1]'r.2).1.getD i.1 (0, [])) (unpackLam w r) (unpackZ w r) := fun i ↦ by
      have hge := hall _ (by
        dsimp only [homogBranchSys]
        exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨i, List.mem_finRange i, List.mem_cons_self⟩))
      have hle := hall _ (by
        dsimp only [homogBranchSys]
        exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨i, List.mem_finRange i, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)⟩))
      rw [heval_coordPos i] at hge
      rw [heval_coordNeg i] at hle
      linarith
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩ c hc
    dsimp only [homogBranchSys] at hc
    rcases List.mem_append.mp hc with hleft | hcoord
    · rcases List.mem_append.mp hleft with hleft2 | hbranch
      · rcases List.mem_append.mp hleft2 with hlam0 | hsum1
        · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hlam0
          have hs := heval_single r (1, [])
          simp only [homogAffine, Rat.cast_one, one_mul, List.getD_nil, Rat.cast_zero, zero_mul,
            Finset.sum_const_zero, add_zero] at hs
          dsimp only [B, mkSingle, zeroBlk] at hs
          rw [hs]; exact h1 r
        · rcases List.mem_cons.mp hsum1 with rfl | hsum2
          · rw [heval_lamSum 1 (-1)]
            simp only [Rat.cast_neg, Rat.cast_one, one_mul]
            linarith [h2]
          · rcases List.mem_singleton.mp hsum2 with rfl
            rw [heval_lamSum (-1) 1]
            simp only [Rat.cast_one, Rat.cast_neg, neg_one_mul, Finset.sum_neg_distrib]
            linarith [h2]
      · obtain ⟨r, _, hcmap⟩ := List.mem_flatMap.mp hbranch
        obtain ⟨⟨c₀, c_as⟩, hcm, rfl⟩ := List.mem_map.mp hcmap
        have hs := heval_single r (c₀, c_as)
        dsimp only [B, mkSingle, zeroBlk] at hs
        rw [hs]; exact h3 r (c₀, c_as) hcm
    · obtain ⟨i, _, him⟩ := List.mem_flatMap.mp hcoord
      rcases List.mem_cons.mp him with rfl | him2
      · rw [heval_coordPos i, h4 i]; linarith
      · rcases List.mem_singleton.mp him2 with rfl
        rw [heval_coordNeg i, h4 i]; linarith

private lemma homogBranchSys_proj_eq_coherentSet (vs : List ℕ) (es : List EventForm) :
    let n := vs.length
    let k := es.length
    let bs := jointBranches (es.map (eventToFin vs))
    {y : Fin k → ℝ |
      ∃ w : Fin (bs.length * (n + 1)) → ℝ,
        ∀ c ∈ homogBranchSys n k bs, 0 ≤ evalRatAffine c (Fin.append w y)} =
      coherentSet (fun i : Fin es.length ↦ freeOfEvent vs (es.get i)) := by
  intro n k bs
  let ts := es.map (eventToFin vs)
  let f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n) := fun i ↦ freeOfEvent vs (es.get i)
  have hconv_lhs : Convex ℝ {y : Fin k → ℝ |
      ∃ w : Fin (bs.length * (n + 1)) → ℝ,
        ∀ c ∈ homogBranchSys n k bs, 0 ≤ evalRatAffine c (Fin.append w y)} := by
    rintro y₁ ⟨w₁, hw₁⟩ y₂ ⟨w₂, hw₂⟩ a b ha hb hab
    refine ⟨a • w₁ + b • w₂, fun c hc ↦ ?_⟩
    have hlin : evalRatAffine c (Fin.append (a • w₁ + b • w₂) (a • y₁ + b • y₂)) =
        a * evalRatAffine c (Fin.append w₁ y₁) + b * evalRatAffine c (Fin.append w₂ y₂) := by
      have happ (idx : Fin (bs.length * (n + 1) + k)) :
          Fin.append (a • w₁ + b • w₂) (a • y₁ + b • y₂) idx =
            a * Fin.append w₁ y₁ idx + b * Fin.append w₂ y₂ idx := by
        refine Fin.addCases (fun l ↦ ?_) (fun r ↦ ?_) idx
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      simp only [evalRatAffine, happ]
      have hsum : ∑ j : Fin (bs.length * (n + 1) + k),
          ((c.2.getD j.1 0 : ℚ) : ℝ) * (a * Fin.append w₁ y₁ j + b * Fin.append w₂ y₂ j) =
          a * ∑ j, ((c.2.getD j.1 0 : ℚ) : ℝ) * Fin.append w₁ y₁ j +
          b * ∑ j, ((c.2.getD j.1 0 : ℚ) : ℝ) * Fin.append w₂ y₂ j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum]; linear_combination -(c.1 : ℝ) * hab
    rw [hlin]
    exact add_nonneg (mul_nonneg ha (hw₁ c hc)) (mul_nonneg hb (hw₂ c hc))
  refine Set.Subset.antisymm ?_ ?_
  · rintro y ⟨w, hw⟩
    obtain ⟨hlam, hsum1, hbranch, hy⟩ := (homogBranchSys_holds_iff bs w y).mp hw
    let lam := unpackLam w
    let z := unpackZ w
    have hcube (r : Fin bs.length) (j : Fin n) : 0 ≤ z r j ∧ z r j ≤ lam r :=
      (unitCubeIneqs_homog (lam r) (z r)).mp (fun c hc ↦
        hbranch r c (jointBranches_unitCubeIneqs ts (bs[r.1]'r.2) (List.getElem_mem _) c hc)) j
    let xPt (r : Fin bs.length) : Fin n → unitInterval := fun j ↦
      if hr : 0 < lam r then
        ⟨z r j / lam r, div_nonneg (hcube r j).1 hr.le, (div_le_one hr).mpr (hcube r j).2⟩
      else MVAlgebra.mvZero
    have hterm (r : Fin bs.length) (i : Fin k) :
        homogAffine ((bs[r.1]'r.2).1.getD i.1 (0, [])) (lam r) (z r) =
          lam r * tupleEvalCube f (xPt r) i := by
      by_cases hr : 0 < lam r
      · have hx_val (j : Fin n) : ((xPt r j : unitInterval) : ℝ) = z r j / lam r := by
          simp [xPt, hr]
        have hcs_x : ∀ c ∈ (bs[r.1]'r.2).2, 0 ≤ evalRatAffine c (fun j ↦ (xPt r j : ℝ)) := by
          intro c hc
          have hhc := hbranch r c hc
          have hdiv : evalRatAffine c (fun j ↦ (xPt r j : ℝ)) =
              homogAffine c (lam r) (z r) / lam r := by
            dsimp only [evalRatAffine, homogAffine]
            simp_rw [hx_val]
            rw [add_div, mul_div_cancel_right₀ _ hr.ne', div_eq_mul_inv (∑ _, _), Finset.sum_mul]
            congr 1
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hdiv]; exact div_nonneg hhc hr.le
        have hlen_ts : i.1 < ts.length := by simp [ts, k]
        have hjs := jointBranches_sound ts (xPt r) (bs[r.1]'r.2) (List.getElem_mem _) hcs_x i.1
          hlen_ts
        have hts_eq : ts[i.1]'hlen_ts = eventToFin vs (es.get i) := by simp [ts]
        rw [hts_eq, eval_eventToFin] at hjs
        change ((MVAlgebra.FreeMVAlgebra.evalCube (f i) (xPt r) : unitInterval) : ℝ) = _ at hjs
        change _ = lam r * ((MVAlgebra.FreeMVAlgebra.evalCube (f i) (xPt r) : unitInterval) : ℝ)
        rw [hjs]
        simp only [evalRatAffine, homogAffine, hx_val, mul_add, Finset.mul_sum]
        rw [mul_comm (lam r)]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmul_div : lam r * (z r j / lam r) = z r j := mul_div_cancel₀ (z r j) hr.ne'
        rw [← mul_assoc, mul_comm (lam r), mul_assoc, hmul_div]
      · have hlam0 : lam r = 0 := le_antisymm (le_of_not_gt hr) (hlam r)
        have hz0 (j : Fin n) : z r j = 0 :=
          le_antisymm ((hcube r j).2.trans_eq hlam0) (hcube r j).1
        simp [homogAffine, hlam0, hz0]
    have hy_comb : y = ∑ r : Fin bs.length, lam r • tupleEvalCube f (xPt r) := by
      ext i
      rw [hy i, Finset.sum_apply]
      exact Finset.sum_congr rfl fun r _ ↦ hterm r i
    rw [coherentSet_def, hy_comb]
    exact (convex_convexHull ℝ (Set.range (tupleEvalCube f))).sum_mem
      (fun r _ ↦ hlam r) hsum1 fun r _ ↦ subset_convexHull ℝ _ ⟨xPt r, rfl⟩
  · rw [coherentSet_def]
    refine convexHull_min ?_ hconv_lhs
    rintro _ ⟨x, rfl⟩
    obtain ⟨p, hp, hcs⟩ := jointBranches_complete ts x
    obtain ⟨r₀, hr₀, hp_eq⟩ := List.mem_iff_getElem.mp hp
    let rFin : Fin bs.length := ⟨r₀, hr₀⟩
    let lam : Fin bs.length → ℝ := Pi.single rFin 1
    let z : Fin bs.length → Fin n → ℝ := Pi.single rFin (fun j ↦ (x j : ℝ))
    let w := packWitness lam z
    have hlam_w (r : Fin bs.length) : unpackLam w r = lam r := unpackLam_pack lam z r
    have hz_w (r : Fin bs.length) : unpackZ w r = z r := funext (unpackZ_pack lam z r)
    refine ⟨w, (homogBranchSys_holds_iff bs w (tupleEvalCube f x)).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · intro r; rw [hlam_w]
      dsimp only [lam]; by_cases h : r = rFin <;> simp [h]
    · simp_rw [hlam_w]
      rw [Finset.sum_eq_single rFin]
      · exact Pi.single_eq_same rFin 1
      · intro r _ hr; exact Pi.single_eq_of_ne hr 1
      · intro hm; exact False.elim (hm (Finset.mem_univ rFin))
    · intro r c hc
      rw [hlam_w, hz_w]
      by_cases hr : r = rFin
      · subst hr
        have h1 : lam rFin = 1 := Pi.single_eq_same rFin 1
        have h2 : z rFin = fun j ↦ (x j : ℝ) := Pi.single_eq_same rFin _
        rw [h1, h2]
        have heq : homogAffine c 1 (fun j ↦ (x j : ℝ)) = evalRatAffine c (fun j ↦ (x j : ℝ)) := by
          simp [homogAffine, evalRatAffine]
        rw [heq]
        exact hcs c (hp_eq ▸ hc)
      · have h1 : lam r = 0 := Pi.single_eq_of_ne hr 1
        have h2 : z r = 0 := Pi.single_eq_of_ne hr _
        simp [homogAffine, h1, h2]
    · intro i
      simp_rw [hlam_w, hz_w]
      rw [Finset.sum_eq_single rFin]
      · have h1 : lam rFin = 1 := Pi.single_eq_same rFin 1
        have h2 : z rFin = fun j ↦ (x j : ℝ) := Pi.single_eq_same rFin _
        rw [h1, h2]
        have hbs_eq : bs[rFin.1]'rFin.2 = p := hp_eq
        have heq : homogAffine ((bs[rFin.1]'rFin.2).1.getD i.1 (0, [])) 1 (fun j ↦ (x j : ℝ)) =
            evalRatAffine (p.1.getD i.1 (0, [])) (fun j ↦ (x j : ℝ)) := by
          simp only [homogAffine, evalRatAffine, hbs_eq, mul_one]
        rw [heq]
        have hlen_ts : i.1 < ts.length := by simp [ts, k]
        have hjs := jointBranches_sound ts x p hp hcs i.1 hlen_ts
        have hts_eq : ts[i.1]'hlen_ts = eventToFin vs (es.get i) := by simp [ts]
        rw [hts_eq, eval_eventToFin] at hjs
        exact hjs
      · intro r _ hr
        have h1 : lam r = 0 := Pi.single_eq_of_ne hr 1
        have h2 : z r = 0 := Pi.single_eq_of_ne hr _
        simp [homogAffine, h1, h2]
      · intro hm; exact False.elim (hm (Finset.mem_univ rFin))

private lemma lcm_foldr_pos_and_dvd (d₀ : ℕ) (hd₀ : 0 < d₀) :
    ∀ l : List ℚ,
      let D := l.foldr (fun q d ↦ Nat.lcm q.den d) d₀
      0 < D ∧ d₀ ∣ D ∧ ∀ q ∈ l, q.den ∣ D
  | [] => ⟨hd₀, dvd_rfl, by simp⟩
  | q :: rest => by
    obtain ⟨hpos, hdvd0, hdvd_rest⟩ := lcm_foldr_pos_and_dvd d₀ hd₀ rest
    refine ⟨Nat.lcm_pos q.den_pos hpos, dvd_trans hdvd0 (Nat.dvd_lcm_right _ _), fun r hr ↦ ?_⟩
    rcases List.mem_cons.mp hr with rfl | hrm
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (hdvd_rest r hrm) (Nat.dvd_lcm_right _ _)

private lemma scale_rat_eq_mul {D : ℕ} {q : ℚ} (hdvd : q.den ∣ D) :
    ((q.num * ((D / q.den : ℕ) : ℤ) : ℤ) : ℝ) = (D : ℝ) * (q : ℝ) := by
  have hmul : (q.den : ℝ) * ((D / q.den : ℕ) : ℝ) = (D : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    simp
  rw [Int.cast_mul, Int.cast_natCast, hq, ← hmul]
  field_simp

private lemma ratIneqToSharpTerm_eval_eq_one_iff {k : ℕ} (c : ℚ × List ℚ)
    (x : Fin k → unitInterval) :
    (ratIneqToSharpTerm c).eval x = MVAlgebra.mvOne ↔
      0 ≤ evalRatAffine c (fun i ↦ (x i : ℝ)) := by
  let D : ℕ := c.2.foldr (fun q d ↦ Nat.lcm q.den d) c.1.den
  obtain ⟨hD_pos, hdvd0, hdvd_list⟩ := lcm_foldr_pos_and_dvd c.1.den c.1.den_pos c.2
  let scale (q : ℚ) : ℤ := q.num * ((D / q.den : ℕ) : ℤ)
  let g : McNaughton.IntAffineForm k := ⟨1 + scale c.1, fun i : Fin k ↦ scale (c.2.getD i.1 0)⟩
  have hgeval : g.evalReal (fun i ↦ (x i : ℝ)) =
      1 + (D : ℝ) * evalRatAffine c (fun i ↦ (x i : ℝ)) := by
    rw [McNaughton.IntAffineForm.evalReal_def]
    change ((1 + scale c.1 : ℤ) : ℝ) +
        ∑ i : Fin k, (scale (c.2.getD i.1 0) : ℝ) * (x i : ℝ) = _
    have hc0 : (scale c.1 : ℝ) = (D : ℝ) * (c.1 : ℝ) := scale_rat_eq_mul hdvd0
    have hci (i : Fin k) : (scale (c.2.getD i.1 0) : ℝ) = (D : ℝ) * (c.2.getD i.1 0 : ℝ) := by
      apply scale_rat_eq_mul
      by_cases hi : i.1 < c.2.length
      · rw [list_getD_eq_getElem _ 0 i.1 hi]; exact hdvd_list _ (List.getElem_mem hi)
      · rw [list_getD_eq_default _ 0 i.1 (Nat.le_of_not_lt hi)]; exact one_dvd D
    simp only [Int.cast_add, Int.cast_one, hc0, hci, evalRatAffine, mul_add, Finset.mul_sum,
      mul_assoc]
    ring
  have h1 : (ratIneqToSharpTerm c).eval x = MVAlgebra.mvOne ↔
      (((sharpTerm g).eval x : unitInterval) : ℝ) = 1 :=
    ⟨fun h ↦ by change (sharpTerm g).eval x = _ at h; rw [h, coe_mvOne_icc],
      fun h ↦ Subtype.ext (h.trans coe_mvOne_icc.symm)⟩
  rw [h1, sharpTerm_eval, McNaughton.IntAffineForm.sharp_apply, hgeval]
  have hD_r : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  constructor
  · intro hmax
    have hle1 : 1 ≤ 1 + (D : ℝ) * evalRatAffine c (fun i ↦ (x i : ℝ)) := by
      by_contra hlt; push Not at hlt
      rw [min_eq_right hlt.le] at hmax
      rcases le_total 0 (1 + (D : ℝ) * evalRatAffine c (fun i ↦ (x i : ℝ))) with h0 | h0
      · rw [max_eq_right h0] at hmax; linarith
      · rw [max_eq_left h0] at hmax; linarith
    have hmul : 0 ≤ (D : ℝ) * evalRatAffine c (fun i ↦ (x i : ℝ)) := by linarith
    exact nonneg_of_mul_nonneg_right hmul hD_r
  · intro hnn
    have hge1 : 1 ≤ 1 + (D : ℝ) * evalRatAffine c (fun i ↦ (x i : ℝ)) := by
      linarith [mul_nonneg hD_r.le hnn]
    rw [min_eq_left hge1, max_eq_right zero_le_one]

/-- The oneset of `computeChi vs es` on `[0, 1]^{es.length}` equals the coherent set
`coherentSetCube (fun i ↦ freeOfEvent vs (es.get i))`. -/
theorem computeChi_oneset (vs : List ℕ) (es : List EventForm) :
    (computeChi vs es).oneset =
      coherentSetCube (fun i : Fin es.length ↦ freeOfEvent vs (es.get i)) := by
  ext x
  rw [MVTerm.mem_oneset_iff, computeChi_def]
  dsimp only
  rw [MVTerm.eval_conjList]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    ratIneqToSharpTerm_eval_eq_one_iff]
  rw [← fmElimVars_iff, mem_coherentSetCube_iff, ← homogBranchSys_proj_eq_coherentSet vs es]
  rfl

end ComputeChi

end Papers.arxiv_2303_06963
