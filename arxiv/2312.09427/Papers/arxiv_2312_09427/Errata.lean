module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhan Jiang, "The doubly asymmetric simple
   exclusion process, the colored Boolean process, and the restricted random growth model",
   arXiv:2312.09427 (arXiv:2312.09427v2), https://arxiv.org/abs/2312.09427v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2312_09427.Stationary

/-!
# Overlapping-Bond Discrepancy and Cyclic-Sum Resolution at `n = 2`

Under standard Lean axioms, this module analyzes the boundary $n = 2 > q = 1$, $p = 2$,
$(u, t) \in [0, 1]^2$ in `dasep.tex` (`arXiv:2312.09427v2`), where
the interior and wrap-around swap clauses address the same pair of sites:
1. Explicit states `state01`, `state10`, `state02`, `state20 : DASEPState 2 2 1`, binary words
   `word01`, `word10 : BinaryWord 2 1`, and simultaneous interior/wrap-around bond witnesses.
2. First-clause piecewise matrix `dasepPiecewiseFirstMatrix` (`= dasepMatrix` for $3 \le n$, and
   matching the eight off-diagonal weights of Figure 1 left at $n = 2, p = 2, q = 1$).
3. Proof at $(u, t) = (1, 1/2)$ that `dasepPiecewiseFirstMatrix` is stochastic and irreducible,
   fails cyclic-shift invariance, admits primitive polynomial stationary vector $(t, 1, u t, u)$,
   and satisfies $\pi(\mathtt{state01}) \ne \pi(\mathtt{state10})$ for all nonzero $\pi \ge 0$.
4. Verification that cyclic-bond `dasepMatrix` on `DASEPState 2 2 1` has `dasepStationaryPoly`
   equal to $(1, 1, u, u)$, restoring Remark 1.2 and Theorem 1.4 at $n = 2$.

## Main declarations (in `Papers.arxiv_2312_09427`)
* States & overlap: `word01`, `word10`, `state01`, `state10`, `state02`, `state20`,
  `word01_toDASEPState`, `word10_toDASEPState`, `cycShift_state01`, `cycShift_state10`,
  `cycShift_state02`, `cycShift_state20`, `state10_swapBondDASEP_zero_and_one`,
  `word10_swapBondWord_zero_and_one`.
* Piecewise matrix: `dasepPiecewiseFirstOffDiag`, `dasepPiecewiseFirstMatrix`,
  `sum_dasepPiecewiseFirstMatrix_row`, `dasepPiecewiseFirstMatrix_eq_dasepMatrix_of_three_le`,
  `dasepPiecewiseFirstMatrix_221_offDiag`.
* Counterexample & repair: `isStochasticMatrix_dasepPiecewiseFirstMatrix_221`,
  `isIrreducible_dasepPiecewiseFirstMatrix_221`,
  `not_cycShift_invariant_dasepPiecewiseFirstMatrix_221`, `dasepPiecewiseFirstVec`,
  `isStationaryMeasure_dasepPiecewiseFirstVec`, `dasepPiecewiseFirstPoly`,
  `isPrimitiveStationaryPoly_dasepPiecewiseFirstPoly`,
  `dasepPiecewiseFirstPoly_state01_ne_state10`, `stationary_dasepPiecewiseFirstMatrix_221_ne`,
  `dasepStationaryPoly_221`, `dasepStationaryPoly_221_state01_eq_state10`.

## Source correspondence
`dasep.tex` (`arXiv:2312.09427v2`):
* Definition 1.1 (`dasep.tex:116–127`), Remark 1.2, Figure 1 left, Theorem 1.4(1):
  `dasepPiecewiseFirstMatrix`,
  `dasepPiecewiseFirstMatrix_eq_dasepMatrix_of_three_le`, `dasepPiecewiseFirstMatrix_221_offDiag`,
  `not_cycShift_invariant_dasepPiecewiseFirstMatrix_221`,
  `stationary_dasepPiecewiseFirstMatrix_221_ne`, `dasepStationaryPoly_221`.
* Definition 2.1 (, `dasep.tex:313–324`): `word10_swapBondWord_zero_and_one`.

## Formalization Notes
At $n = 2, q = 1$, the interior and wrap-around swap clauses in Definitions 1.1 and 2.1 overlap;
keeping only the interior swap (Figure 1 left) breaks Remark 1.2 and Theorem 1.4(1) for $t \ne 1$,
whereas summing uniformly over all $n$ cyclic bonds (`dasepMatrix`, `cbpMatrix`) agrees for all
$n \ge 3$ and preserves cyclic symmetry and Theorem 1.4 at $n = 2$.
-/

public section

namespace Papers.arxiv_2312_09427

open scoped BigOperators Matrix
open Finset ProbabilityTheory

/-! ### 1. Explicit configurations on `DASEPState 2 2 1` and `BinaryWord 2 1` -/

/-- Binary occupancy word `01` in `BinaryWord 2 1`. -/
def word01 : BinaryWord 2 1 := ⟨![0, 1], by decide⟩
/-- Binary occupancy word `10` in `BinaryWord 2 1`. -/
def word10 : BinaryWord 2 1 := ⟨![1, 0], by decide⟩
/-- Configuration `01` in `DASEPState 2 2 1`. -/
def state01 : DASEPState 2 2 1 := ⟨![0, 1], by decide⟩
/-- Configuration `10` in `DASEPState 2 2 1`. -/
def state10 : DASEPState 2 2 1 := ⟨![1, 0], by decide⟩
/-- Configuration `02` in `DASEPState 2 2 1`. -/
def state02 : DASEPState 2 2 1 := ⟨![0, 2], by decide⟩
/-- Configuration `20` in `DASEPState 2 2 1`. -/
def state20 : DASEPState 2 2 1 := ⟨![2, 0], by decide⟩

lemma word01_def : word01.1 = ![0, 1] := by rfl
lemma word10_def : word10.1 = ![1, 0] := by rfl
lemma state01_def : state01.1 = ![0, 1] := by rfl
lemma state10_def : state10.1 = ![1, 0] := by rfl
lemma state02_def : state02.1 = ![0, 2] := by rfl
lemma state20_def : state20.1 = ![2, 0] := by rfl

@[simp, grind =]
lemma word01_toDASEPState (hp : 1 ≤ 2) : word01.toDASEPState hp = state01 := by ext i; rfl
@[simp, grind =]
lemma word10_toDASEPState (hp : 1 ≤ 2) : word10.toDASEPState hp = state10 := by ext i; rfl
@[simp, grind =] lemma cycShift_state01 : cycShift state01 = state10 := by decide
@[simp, grind =] lemma cycShift_state10 : cycShift state10 = state01 := by decide
@[simp, grind =] lemma cycShift_state02 : cycShift state02 = state20 := by decide
@[simp, grind =] lemma cycShift_state20 : cycShift state20 = state02 := by decide

private lemma univ_dasepState_221 :
    (univ : Finset (DASEPState 2 2 1)) = {state01, state10, state02, state20} := by decide
private lemma eq_state_of_dasepState_221 (μ : DASEPState 2 2 1) :
    μ = state01 ∨ μ = state10 ∨ μ = state02 ∨ μ = state20 := by
  have h : μ ∈ (univ : Finset (DASEPState 2 2 1)) := mem_univ μ
  rw [univ_dasepState_221] at h; simpa only [mem_insert, mem_singleton] using h
private lemma sum_dasepState_221 {M : Type*} [AddCommMonoid M] (f : DASEPState 2 2 1 → M) :
    ∑ μ : DASEPState 2 2 1, f μ = f state01 + f state10 + f state02 + f state20 := by
  rw [univ_dasepState_221, sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]; abel
private lemma isStationaryMeasure_of_balance {R : Type*} [CommRing R]
    {P : Matrix (DASEPState 2 2 1) (DASEPState 2 2 1) R} (hrow : ∀ μ, ∑ ν, P μ ν = 1)
    {π : DASEPState 2 2 1 → R} (hbal : ∀ ν, ∑ μ, (π μ * P μ ν - π ν * P ν μ) = 0) :
    IsStationaryMeasure P π := by
  rw [isStationaryMeasure_iff]; ext ν; simp only [Matrix.vecMul, dotProduct]
  have hsub : ∑ μ, π μ * P μ ν - π ν * ∑ μ, P ν μ = ∑ μ, (π μ * P μ ν - π ν * P ν μ) := by
    rw [mul_sum, ← sum_sub_distrib]
  rw [hrow ν, mul_one, hbal ν, sub_eq_zero] at hsub; exact hsub

/-- On `DASEPState 2 2 1`, `state10` arises from `state01` both via the interior swap at bond `0`
and via the wrap-around swap at bond `1`. -/
theorem state10_swapBondDASEP_zero_and_one :
    (state10 = swapBondDASEP 0 state01 ∧ state01.1 0 < state01.1 (cycNext 0)) ∧
      (state10 = swapBondDASEP 1 state01 ∧ state01.1 (cycNext 1) < state01.1 1) := by decide

/-- On `BinaryWord 2 1`, `word10` arises from `word01` simultaneously as a `01 → 10` swap at bond
`0` and as a wrap-around `10 → 01` swap at bond `1`. -/
theorem word10_swapBondWord_zero_and_one :
    (word10 = swapBondWord 0 word01 ∧ word01.1 0 = 0 ∧ word01.1 (cycNext 0) = 1) ∧
      (word10 = swapBondWord 1 word01 ∧ word01.1 1 = 1 ∧ word01.1 (cycNext 1) = 0) := by decide

/-! ### 2. First-clause piecewise DASEP matrix and `(2, 2, 1)` off-diagonal weights -/

/-- Off-diagonal transition weight giving priority to the interior adjacent-swap clause over the
wrap-around $(1, n)$-swap clause. -/
noncomputable def dasepPiecewiseFirstOffDiag (R : Type*) [CommRing R] [Algebra ℚ R] (u t : R)
    (n p q : ℕ) (μ ν : DASEPState n p q) : R :=
  if ∃ r : Fin n, r.1 + 1 < n ∧ ν = swapBondDASEP r μ ∧ μ.1 r ≠ μ.1 (cycNext r) then
    if ∃ r : Fin n, r.1 + 1 < n ∧ ν = swapBondDASEP r μ ∧ μ.1 (cycNext r) < μ.1 r then
      stepScale R n * t else stepScale R n
  else if ∃ r : Fin n, r.1 + 1 = n ∧ ν = swapBondDASEP r μ ∧ μ.1 r ≠ μ.1 (cycNext r) then
    if ∃ r : Fin n, r.1 + 1 = n ∧ ν = swapBondDASEP r μ ∧ μ.1 (cycNext r) < μ.1 r then
      stepScale R n * t else stepScale R n
  else if ∃ r : Fin n, ∃ (hpos : 0 < μ.1 r) (hle : μ.1 r ≤ p - 1),
      ν = upgradeSiteDASEP r μ hpos hle then stepScale R n * u
  else if ∃ r : Fin n, ∃ (hge : 2 ≤ μ.1 r), ν = downgradeSiteDASEP r μ hge then stepScale R n
  else 0

/-- Transition matrix of $\mathrm{DASEP}(n, p, q)$ over $R$ built from the first-match piecewise
off-diagonal clauses `dasepPiecewiseFirstOffDiag`. -/
noncomputable def dasepPiecewiseFirstMatrix (R : Type*) [CommRing R] [Algebra ℚ R] (u t : R)
    (n p q : ℕ) : Matrix (DASEPState n p q) (DASEPState n p q) R :=
  fun μ ν ↦
    if μ = ν then 1 - ∑ ν' ∈ univ.erase μ, dasepPiecewiseFirstOffDiag R u t n p q μ ν'
    else dasepPiecewiseFirstOffDiag R u t n p q μ ν

lemma dasepPiecewiseFirstMatrix_def (R : Type*) [CommRing R] [Algebra ℚ R] (u t : R) (n p q : ℕ) :
    dasepPiecewiseFirstMatrix R u t n p q = fun μ ν ↦
      if μ = ν then 1 - ∑ ν' ∈ univ.erase μ, dasepPiecewiseFirstOffDiag R u t n p q μ ν'
      else dasepPiecewiseFirstOffDiag R u t n p q μ ν := by rfl
@[simp, grind =]
lemma dasepPiecewiseFirstMatrix_apply_self (R : Type*) [CommRing R] [Algebra ℚ R] (u t : R)
    (n p q : ℕ) (μ : DASEPState n p q) :
    dasepPiecewiseFirstMatrix R u t n p q μ μ =
      1 - ∑ ν' ∈ univ.erase μ, dasepPiecewiseFirstOffDiag R u t n p q μ ν' := by
  simp [dasepPiecewiseFirstMatrix_def]
lemma dasepPiecewiseFirstMatrix_apply_ne (R : Type*) [CommRing R] [Algebra ℚ R] {u t : R}
    {n p q : ℕ} {μ ν : DASEPState n p q} (h : μ ≠ ν) :
    dasepPiecewiseFirstMatrix R u t n p q μ ν = dasepPiecewiseFirstOffDiag R u t n p q μ ν := by
  simp [dasepPiecewiseFirstMatrix_def, h]

/-- Every row of `dasepPiecewiseFirstMatrix` sums to $1$ in $R$. -/
theorem sum_dasepPiecewiseFirstMatrix_row (R : Type*) [CommRing R] [Algebra ℚ R] (u t : R)
    (n p q : ℕ) (μ : DASEPState n p q) :
    ∑ ν : DASEPState n p q, dasepPiecewiseFirstMatrix R u t n p q μ ν = 1 := by
  rw [← add_sum_erase univ (fun ν ↦ dasepPiecewiseFirstMatrix R u t n p q μ ν) (mem_univ μ),
    dasepPiecewiseFirstMatrix_apply_self]
  rw [sum_congr rfl fun ν hν ↦ dasepPiecewiseFirstMatrix_apply_ne R (ne_of_mem_erase hν).symm]
  ring

/-- When $3 \le n$, `dasepPiecewiseFirstMatrix` coincides identically with `dasepMatrix`. -/
theorem dasepPiecewiseFirstMatrix_eq_dasepMatrix_of_three_le (R : Type*) [CommRing R]
    [Algebra ℚ R] (u t : R) {n p q : ℕ} (hn : 3 ≤ n) :
    dasepPiecewiseFirstMatrix R u t n p q = dasepMatrix R u t n p q := by
  ext μ ν; by_cases hμν : μ = ν
  · subst hμν; rw [dasepPiecewiseFirstMatrix_apply_self, dasepMatrix_apply_self]
    refine congrArg (1 - ·) (sum_congr rfl fun ν' hν' ↦ ?_)
    have hne : μ ≠ ν' := (ne_of_mem_erase hν').symm
    rw [← dasepMatrix_apply_ne R hne, dasepMatrix_eq_piecewise_of_three_le R u t hn μ ν' hne,
      dasepPiecewiseFirstOffDiag]
  · rw [dasepPiecewiseFirstMatrix_apply_ne R hμν,
      dasepMatrix_eq_piecewise_of_three_le R u t hn μ ν hμν, dasepPiecewiseFirstOffDiag]

private lemma pwFirst_221_offDiag_all (R : Type*) [CommRing R] [Algebra ℚ R] (u t : R) :
    let P := dasepPiecewiseFirstMatrix R u t 2 2 1; let s := stepScale R 2
    P state01 state10 = s ∧ P state10 state01 = s * t ∧ P state02 state20 = s ∧
      P state20 state02 = s * t ∧ P state01 state02 = s * u ∧ P state02 state01 = s ∧
      P state10 state20 = s * u ∧ P state20 state10 = s ∧ P state01 state20 = 0 ∧
      P state20 state01 = 0 ∧ P state10 state02 = 0 ∧ P state02 state10 = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [dasepPiecewiseFirstMatrix_apply_ne R (by decide), dasepPiecewiseFirstOffDiag] <;>
    repeat first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]

private lemma stepScale_real_two : stepScale ℝ 2 = 1 / 6 := by rw [stepScale_def]; norm_num

/-- Real off-diagonal transition weights of `dasepPiecewiseFirstMatrix ℝ u t 2 2 1` on `state01`,
`state10`, `state02`, `state20`. -/
theorem dasepPiecewiseFirstMatrix_221_offDiag (u t : ℝ) :
    (dasepPiecewiseFirstMatrix ℝ u t 2 2 1 state01 state10 = 1 / 6 ∧
        dasepPiecewiseFirstMatrix ℝ u t 2 2 1 state10 state01 = t / 6) ∧
      (dasepPiecewiseFirstMatrix ℝ u t 2 2 1 state02 state20 = 1 / 6 ∧
        dasepPiecewiseFirstMatrix ℝ u t 2 2 1 state20 state02 = t / 6) ∧
      (dasepPiecewiseFirstMatrix ℝ u t 2 2 1 state01 state02 = u / 6 ∧
        dasepPiecewiseFirstMatrix ℝ u t 2 2 1 state02 state01 = 1 / 6) ∧
      (dasepPiecewiseFirstMatrix ℝ u t 2 2 1 state10 state20 = u / 6 ∧
        dasepPiecewiseFirstMatrix ℝ u t 2 2 1 state20 state10 = 1 / 6) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := pwFirst_221_offDiag_all ℝ u t
  rw [stepScale_real_two] at h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨⟨h1, by linear_combination h2⟩, ⟨h3, by linear_combination h4⟩,
    ⟨by linear_combination h5, h6⟩, ⟨by linear_combination h7, h8⟩⟩

/-! ### 3. Counterexample at `n = 2, p = 2, q = 1` and `(u, t) = (1, 1 / 2)` -/

private lemma dasepPiecewiseFirstMatrix_221_nonneg :
    ∀ μ ν : DASEPState 2 2 1, 0 ≤ dasepPiecewiseFirstMatrix ℝ 1 (1 / 2) 2 2 1 μ ν := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    pwFirst_221_offDiag_all ℝ 1 (1 / 2)
  have hs (μ : DASEPState 2 2 1) :=
    (sum_dasepState_221 (dasepPiecewiseFirstMatrix ℝ 1 (1 / 2) 2 2 1 μ)).symm.trans
      (sum_dasepPiecewiseFirstMatrix_row ℝ 1 (1 / 2) 2 2 1 μ)
  intro μ ν
  rcases eq_state_of_dasepState_221 μ with rfl | rfl | rfl | rfl <;>
    rcases eq_state_of_dasepState_221 ν with rfl | rfl | rfl | rfl <;>
    linarith [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, stepScale_real_two,
      hs state01, hs state10, hs state02, hs state20]

/-- Row-stochasticity of `dasepPiecewiseFirstMatrix ℝ 1 (1 / 2) 2 2 1`. -/
theorem isStochasticMatrix_dasepPiecewiseFirstMatrix_221 :
    IsStochasticMatrix (dasepPiecewiseFirstMatrix ℝ 1 (1 / 2) 2 2 1) :=
  ⟨dasepPiecewiseFirstMatrix_221_nonneg, sum_dasepPiecewiseFirstMatrix_row ℝ 1 (1 / 2) 2 2 1⟩

/-- Irreducibility of `dasepPiecewiseFirstMatrix ℝ 1 (1 / 2) 2 2 1`. -/
theorem isIrreducible_dasepPiecewiseFirstMatrix_221 :
    (dasepPiecewiseFirstMatrix ℝ 1 (1 / 2) 2 2 1).IsIrreducible := by
  let P := dasepPiecewiseFirstMatrix ℝ 1 (1 / 2) 2 2 1
  have hnn := dasepPiecewiseFirstMatrix_221_nonneg
  rw [Matrix.isIrreducible_iff_forall_hasAccess hnn]
  obtain ⟨⟨h1, -⟩, ⟨-, h4⟩, ⟨-, h6⟩, ⟨h7, -⟩⟩ := dasepPiecewiseFirstMatrix_221_offDiag 1 (1 / 2)
  have e1 : P.HasAccess state01 state10 := Matrix.hasAccess_of_pos (by linarith)
  have e2 : P.HasAccess state10 state20 := Matrix.hasAccess_of_pos (by linarith)
  have e3 : P.HasAccess state20 state02 := Matrix.hasAccess_of_pos (by linarith)
  have e4 : P.HasAccess state02 state01 := Matrix.hasAccess_of_pos (by linarith)
  intro μ ν
  rcases eq_state_of_dasepState_221 μ with rfl | rfl | rfl | rfl <;>
    rcases eq_state_of_dasepState_221 ν with rfl | rfl | rfl | rfl
  exacts [((e1.trans hnn e2).trans hnn e3).trans hnn e4, e1, (e1.trans hnn e2).trans hnn e3,
    e1.trans hnn e2, (e2.trans hnn e3).trans hnn e4,
    ((e2.trans hnn e3).trans hnn e4).trans hnn e1, e2.trans hnn e3, e2, e4, e4.trans hnn e1,
    ((e4.trans hnn e1).trans hnn e2).trans hnn e3, (e4.trans hnn e1).trans hnn e2,
    e3.trans hnn e4, (e3.trans hnn e4).trans hnn e1, e3,
    ((e3.trans hnn e4).trans hnn e1).trans hnn e2]

/-- Failure of cyclic-shift invariance for `dasepPiecewiseFirstMatrix` at $(n, p, q) = (2, 2, 1)$
and $(u, t) = (1, 1 / 2)$. -/
theorem not_cycShift_invariant_dasepPiecewiseFirstMatrix_221 :
    dasepPiecewiseFirstMatrix ℝ 1 (1 / 2) 2 2 1 (cycShift state01) (cycShift state10) ≠
      dasepPiecewiseFirstMatrix ℝ 1 (1 / 2) 2 2 1 state01 state10 := by
  rw [cycShift_state01, cycShift_state10]
  obtain ⟨⟨h1, h2⟩, -⟩ := dasepPiecewiseFirstMatrix_221_offDiag 1 (1 / 2)
  rw [h2, h1]; norm_num

/-- Explicit stationary vector $(t, 1, u t, u)$ on `DASEPState 2 2 1` for
`dasepPiecewiseFirstMatrix`. -/
def dasepPiecewiseFirstVec (R : Type*) [CommRing R] (u t : R) (μ : DASEPState 2 2 1) : R :=
  if μ = state01 then t else if μ = state10 then 1 else if μ = state02 then u * t else u

lemma dasepPiecewiseFirstVec_def (R : Type*) [CommRing R] (u t : R) (μ : DASEPState 2 2 1) :
    dasepPiecewiseFirstVec R u t μ =
      if μ = state01 then t else if μ = state10 then 1 else if μ = state02 then u * t else u := by
  rfl
@[simp, grind =] lemma dasepPiecewiseFirstVec_state01 (R : Type*) [CommRing R] (u t : R) :
    dasepPiecewiseFirstVec R u t state01 = t := by simp [dasepPiecewiseFirstVec_def]
@[simp, grind =] lemma dasepPiecewiseFirstVec_state10 (R : Type*) [CommRing R] (u t : R) :
    dasepPiecewiseFirstVec R u t state10 = 1 := by
  rw [dasepPiecewiseFirstVec_def, ite_eq_right (by decide), ite_eq_left rfl]
@[simp, grind =] lemma dasepPiecewiseFirstVec_state02 (R : Type*) [CommRing R] (u t : R) :
    dasepPiecewiseFirstVec R u t state02 = u * t := by
  rw [dasepPiecewiseFirstVec_def, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_left rfl]
@[simp, grind =] lemma dasepPiecewiseFirstVec_state20 (R : Type*) [CommRing R] (u t : R) :
    dasepPiecewiseFirstVec R u t state20 = u := by
  rw [dasepPiecewiseFirstVec_def, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide)]

/-- Over any commutative $\mathbb{Q}$-algebra $R$, `dasepPiecewiseFirstVec R u t` is stationary
for `dasepPiecewiseFirstMatrix R u t 2 2 1`. -/
theorem isStationaryMeasure_dasepPiecewiseFirstVec (R : Type*) [CommRing R] [Algebra ℚ R]
    (u t : R) :
    IsStationaryMeasure (dasepPiecewiseFirstMatrix R u t 2 2 1)
      (dasepPiecewiseFirstVec R u t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := pwFirst_221_offDiag_all R u t
  refine isStationaryMeasure_of_balance (sum_dasepPiecewiseFirstMatrix_row R u t 2 2 1) fun ν ↦ ?_
  rw [sum_dasepState_221]
  rcases eq_state_of_dasepState_221 ν with rfl | rfl | rfl | rfl <;>
    simp only [dasepPiecewiseFirstVec_state01, dasepPiecewiseFirstVec_state10,
      dasepPiecewiseFirstVec_state02, dasepPiecewiseFirstVec_state20,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] <;> ring

/-- Primitive integer-polynomial stationary vector $(t, 1, u t, u) \in \mathbb{Z}[u, t]^4$ for
`dasepPiecewiseFirstMatrix` on `DASEPState 2 2 1`. -/
noncomputable def dasepPiecewiseFirstPoly : DASEPState 2 2 1 → MvPolynomial (Fin 2) ℤ :=
  dasepPiecewiseFirstVec (MvPolynomial (Fin 2) ℤ) dasepUℤ dasepTℤ

lemma dasepPiecewiseFirstPoly_def :
    dasepPiecewiseFirstPoly =
      dasepPiecewiseFirstVec (MvPolynomial (Fin 2) ℤ) dasepUℤ dasepTℤ := by rfl

/-- `dasepPiecewiseFirstPoly` is a primitive ($\gcd = 1$) stationary polynomial vector for
`dasepPiecewiseFirstMatrix` on `DASEPState 2 2 1`, strictly positive at `(1 / 2, 1 / 2)`. -/
theorem isPrimitiveStationaryPoly_dasepPiecewiseFirstPoly :
    MvPolynomial.IsPrimitiveStationaryPoly
      (dasepPiecewiseFirstMatrix (MvPolynomial (Fin 2) ℚ) dasepUℚ dasepTℚ 2 2 1)
      dasepBasePt dasepPiecewiseFirstPoly := by
  rw [MvPolynomial.isPrimitiveStationaryPoly_iff]; refine ⟨?_, fun d hd ↦ ?_, fun μ ↦ ?_⟩
  · have hmap : (fun s ↦ (dasepPiecewiseFirstPoly s).map (algebraMap ℤ ℚ)) =
        dasepPiecewiseFirstVec (MvPolynomial (Fin 2) ℚ) dasepUℚ dasepTℚ := by
      funext s; rcases eq_state_of_dasepState_221 s with rfl | rfl | rfl | rfl <;>
        simp [dasepPiecewiseFirstPoly_def]
    rw [hmap]; exact isStationaryMeasure_dasepPiecewiseFirstVec _ dasepUℚ dasepTℚ
  · have h1 := hd state10; rw [dasepPiecewiseFirstPoly_def, dasepPiecewiseFirstVec_state10] at h1
    exact isUnit_of_dvd_one h1
  · rcases eq_state_of_dasepState_221 μ with rfl | rfl | rfl | rfl <;>
      simp only [dasepPiecewiseFirstPoly_def, dasepPiecewiseFirstVec_state01,
        dasepPiecewiseFirstVec_state10, dasepPiecewiseFirstVec_state02,
        dasepPiecewiseFirstVec_state20, dasepUℤ_def, dasepTℤ_def, map_one, map_mul,
        MvPolynomial.map_X, MvPolynomial.eval_X, dasepBasePt_apply] <;> norm_num

/-- Unequal primitive polynomial stationary weights of `state01` and `state10` under
`dasepPiecewiseFirstMatrix` in $\mathbb{Z}[u, t]$. -/
theorem dasepPiecewiseFirstPoly_state01_ne_state10 :
    dasepPiecewiseFirstPoly state01 ≠ dasepPiecewiseFirstPoly state10 := by
  intro h; have hev := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℤ)) h
  simp [dasepPiecewiseFirstPoly_def, dasepTℤ_def] at hev

/-- Every nonzero nonnegative stationary measure $\pi$ of
`dasepPiecewiseFirstMatrix ℝ 1 (1 / 2) 2 2 1` satisfies $0 < \pi(\mathtt{state01})$,
$2 \pi(\mathtt{state01}) = \pi(\mathtt{state10})$, and
$\pi(\mathtt{state01}) \ne \pi(\mathtt{state10})$. -/
theorem stationary_dasepPiecewiseFirstMatrix_221_ne {π : DASEPState 2 2 1 → ℝ}
    (hstat : IsStationaryMeasure (dasepPiecewiseFirstMatrix ℝ 1 (1 / 2) 2 2 1) π)
    (hnn : 0 ≤ π) (hne : π ≠ 0) :
    0 < π state01 ∧ 2 * π state01 = π state10 ∧ π state01 ≠ π state10 ∧
      ∀ hp : 1 ≤ 2, π (word01.toDASEPState hp) ≠ π (word10.toDASEPState hp) := by
  obtain ⟨hpos, ⟨c, hc⟩⟩ :=
    isIrreducible_dasepPiecewiseFirstMatrix_221.exists_smul_eq_of_isStationaryMeasure
      hstat hnn hne (isStationaryMeasure_dasepPiecewiseFirstVec ℝ 1 (1 / 2))
  have hc01 := congrFun hc state01; have hc10 := congrFun hc state10
  simp only [dasepPiecewiseFirstVec_state01, dasepPiecewiseFirstVec_state10, Pi.smul_apply,
    smul_eq_mul] at hc01 hc10
  have hp01 : 0 < π state01 := hpos state01
  have hdbl : 2 * π state01 = π state10 := by nlinarith
  have hne01 : π state01 ≠ π state10 := by linarith
  exact ⟨hp01, hdbl, hne01, fun hp ↦ by
    simpa only [word01_toDASEPState, word10_toDASEPState] using hne01⟩

/-! ### 4. Sharp repair verification for cyclic-bond `dasepMatrix` at `n = 2` -/

private lemma dasepOffDiag_eq (R : Type*) [CommRing R] [Algebra ℚ R] (u t : R) (n p q : ℕ)
    (μ ν : DASEPState n p q) :
    dasepOffDiag R u t n p q μ ν = stepScale R n *
      ((∑ r : Fin n, if ν = swapBondDASEP r μ ∧ μ.1 r ≠ μ.1 (cycNext r) then
          if μ.1 (cycNext r) < μ.1 r then t else 1 else 0) +
        (∑ r : Fin n, if ∃ (hpos : 0 < μ.1 r) (hle : μ.1 r ≤ p - 1),
            ν = upgradeSiteDASEP r μ hpos hle then u else 0) +
        (∑ r : Fin n,
          if ∃ (hge : 2 ≤ μ.1 r), ν = downgradeSiteDASEP r μ hge then 1 else 0)) := rfl

private lemma dasepMatrix_221_offDiag_all (R : Type*) [CommRing R] [Algebra ℚ R] (u t : R) :
    let P := dasepMatrix R u t 2 2 1; let s := stepScale R 2
    P state01 state10 = s * (1 + t) ∧ P state10 state01 = s * (1 + t) ∧
      P state02 state20 = s * (1 + t) ∧ P state20 state02 = s * (1 + t) ∧
      P state01 state02 = s * u ∧ P state02 state01 = s ∧
      P state10 state20 = s * u ∧ P state20 state10 = s ∧
      P state01 state20 = 0 ∧ P state20 state01 = 0 ∧
      P state10 state02 = 0 ∧ P state02 state10 = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [dasepMatrix_apply_ne R (by decide), dasepOffDiag_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two];
     (repeat first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]); ring)

private lemma isStationaryMeasure_dasepMatrix_221_vec (R : Type*) [CommRing R] [Algebra ℚ R]
    (u t : R) :
    IsStationaryMeasure (dasepMatrix R u t 2 2 1)
      (fun μ ↦ if μ = state01 ∨ μ = state10 then 1 else u) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := dasepMatrix_221_offDiag_all R u t
  have h02ne : ¬ (state02 = state01 ∨ state02 = state10) := by decide
  have h20ne : ¬ (state20 = state01 ∨ state20 = state10) := by decide
  refine isStationaryMeasure_of_balance (sum_dasepMatrix_row R u t 2 2 1) fun ν ↦ ?_
  rw [sum_dasepState_221]
  rcases eq_state_of_dasepState_221 ν with rfl | rfl | rfl | rfl <;>
    simp only [true_or, or_true, ↓reduceIte, h02ne, h20ne,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] <;> ring

/-- Explicit computation of the canonical primitive stationary polynomial vector
`dasepStationaryPoly` for the cyclic-bond `dasepMatrix` on `DASEPState 2 2 1`:
$\pi(\mathtt{state01}) = \pi(\mathtt{state10}) = 1$ and
$\pi(\mathtt{state02}) = \pi(\mathtt{state20}) = u$. -/
theorem dasepStationaryPoly_221 (hp : 1 ≤ 2) (hqn : 1 < 2) :
    dasepStationaryPoly hp hqn state01 = 1 ∧ dasepStationaryPoly hp hqn state10 = 1 ∧
      dasepStationaryPoly hp hqn state02 = dasepUℤ ∧
      dasepStationaryPoly hp hqn state20 = dasepUℤ := by
  let π₀ : DASEPState 2 2 1 → MvPolynomial (Fin 2) ℤ :=
    fun μ ↦ if μ = state01 ∨ μ = state10 then 1 else dasepUℤ
  have h02ne : ¬ (state02 = state01 ∨ state02 = state10) := by decide
  have h20ne : ¬ (state20 = state01 ∨ state20 = state10) := by decide
  have hprim : MvPolynomial.IsPrimitiveStationaryPoly (dasepMatrixPoly 2 2 1) dasepBasePt π₀ := by
    rw [MvPolynomial.isPrimitiveStationaryPoly_iff]; refine ⟨?_, fun d hd ↦ ?_, fun μ ↦ ?_⟩
    · have hmap : (fun s ↦ (π₀ s).map (algebraMap ℤ ℚ)) =
          fun s ↦ if s = state01 ∨ s = state10 then 1 else dasepUℚ := by
        funext s; simp only [π₀, apply_ite (MvPolynomial.map (algebraMap ℤ ℚ)), map_one,
          map_dasepUℤ]
      rw [hmap, dasepMatrixPoly_def]
      exact isStationaryMeasure_dasepMatrix_221_vec (MvPolynomial (Fin 2) ℚ) dasepUℚ dasepTℚ
    · have h1 := hd state01; simp only [π₀, true_or, ↓reduceIte] at h1; exact isUnit_of_dvd_one h1
    · rcases eq_state_of_dasepState_221 μ with rfl | rfl | rfl | rfl <;>
        simp only [π₀, true_or, or_true, ↓reduceIte, h02ne, h20ne, dasepUℤ_def, map_one,
          MvPolynomial.map_X, MvPolynomial.eval_X, dasepBasePt_apply] <;> norm_num
  have heq := (dasepStationaryPoly_eq_of hp hqn hprim).symm
  exact ⟨by simpa [π₀] using congrFun heq state01, by simpa [π₀] using congrFun heq state10,
    by simpa [π₀, h02ne] using congrFun heq state02,
    by simpa [π₀, h20ne] using congrFun heq state20⟩

/-- Under the cyclic-bond `dasepMatrix` on `DASEPState 2 2 1`, cyclic invariance gives equal
primitive stationary polynomial weights on `state01` and `state10` (and hence on `word01` and
`word10`). -/
theorem dasepStationaryPoly_221_state01_eq_state10 (hp : 1 ≤ 2) (hqn : 1 < 2) :
    dasepStationaryPoly hp hqn state01 = dasepStationaryPoly hp hqn state10 ∧
      dasepStationaryPoly hp hqn (word01.toDASEPState hp) =
        dasepStationaryPoly hp hqn (word10.toDASEPState hp) := by
  have heq : dasepStationaryPoly hp hqn state01 = dasepStationaryPoly hp hqn state10 := by
    rw [← cycShift_state01, dasepStationaryPoly_cycShift hp hqn state01]
  exact ⟨heq, by simpa only [word01_toDASEPState, word10_toDASEPState] using heq⟩

end Papers.arxiv_2312_09427
