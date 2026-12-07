module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bär, Jasper Nalbach, Erika Ábrahám,
   Christopher W. Brown, "Exploiting Strict Constraints in the Cylindrical Algebraic Covering",
   arXiv:2306.16757, https://arxiv.org/abs/2306.16757. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16757.StrictCovering
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Worked Examples and Joint Non-Vacuity Witnesses

This module formalizes the concrete mathematical examples from Bär, Nalbach, Ábrahám, and Brown,
*Exploiting Strict Constraints in the Cylindrical Algebraic Covering* (`arXiv:2306.16757`),
which simultaneously serve as non-degenerate intended-domain joint non-vacuity witnesses for
Theorems 1, 2, and 3:

* **Examples 2 & 3** (`ex:calc`, `ex:strict`, `main.tex:463-479, 506-515`): the 2D formula
  `φ = (p₁ < 0) ∧ (p₂ > 0) ∧ (p₃ ≥ 0) ∧ (p₄ ≥ 0)`, satisfiability at `(3/2, 0)`, exact
  characterization of the open cells `S({p₁}, ·)` and `S({p₂}, ·)` and their closures, and joint
  non-vacuity witnesses for Theorem 1 (`nonvacuity_calc_unsat`), Theorem 2
  (`nonvacuity_thm_intervals`), and Theorem 3 (`nonvacuity_calc_ext_unsat`, at `s = 1` where
  the open cells do not cover `{1} × ℝ` while their closures do);
* **Example 4** (`ex:strict-potential`, `main.tex:522-526`): mixed weak/strict 2D covering of
  `[-1, 1] × ℝ`;
* **Appendix A 3D example** (`sec:3dexample`, `main.tex:774-1025`): pairwise satisfiability and
  global unsatisfiability of `c₁ ∧ c₂ ∧ c₃`, the closed interval `I₁ = [-27/20, √3]` over
  `x = 0` (`main.tex:1013`), and the 4-interval mixed open/closed covering
  (`ex3D_mixed_covering_unsat`, `main.tex:1016-1022`) via
  `isUnsat_flaggedCell_propagation_of_dim_le_one`.
-/

public section

open Set Topology MvPolynomial

namespace Papers.arxiv_2306_16757

/-! ### Examples 2, 3, and 4 (`ex:calc`, `ex:strict`, `ex:strict-potential`) -/

/-- `p₁(x₁, x₂) = -x₁² - x₂ + 1` (`main.tex:415, 466`). -/
noncomputable def exPoly1 : MvPolynomial (Fin 2) ℚ :=
  -(X 0 ^ 2) - X 1 + 1

/-- `p₂(x₁, x₂) = x₁² - x₂ - 1` (`main.tex:415, 466`). -/
noncomputable def exPoly2 : MvPolynomial (Fin 2) ℚ :=
  X 0 ^ 2 - X 1 - 1

/-- `p₃(x₁, x₂) = (x₁ - 1/2)² + (x₂ + 3/2)² - 1/4` (`main.tex:415, 466`). -/
noncomputable def exPoly3 : MvPolynomial (Fin 2) ℚ :=
  (X 0 - C (1 / 2)) ^ 2 + (X 1 + C (3 / 2)) ^ 2 - C (1 / 4)

/-- `p₄(x₁, x₂) = x₁ + 1/2` (`main.tex:415, 466`). -/
noncomputable def exPoly4 : MvPolynomial (Fin 2) ℚ :=
  X 0 + C (1 / 2)

/-- The formula `φ := (p₁ < 0) ∧ (p₂ > 0) ∧ (p₃ ≥ 0) ∧ (p₄ ≥ 0)` (`main.tex:466`). -/
noncomputable def exFormula : Formula 2 :=
  .and (.atom ⟨exPoly1, .lt⟩)
    (.and (.atom ⟨exPoly2, .gt⟩)
      (.and (.atom ⟨exPoly3, .ge⟩) (.atom ⟨exPoly4, .ge⟩)))

private theorem snoc1_ex_zero (s : Fin 1 → ℝ) (t : ℝ) :
    Fin.snoc (α := fun _ ↦ ℝ) s t 0 = s 0 :=
  Fin.snoc_castSucc (α := fun _ ↦ ℝ) t s 0

private theorem snoc1_ex_one (s : Fin 1 → ℝ) (t : ℝ) :
    Fin.snoc (α := fun _ ↦ ℝ) s t 1 = t :=
  Fin.snoc_last (α := fun _ ↦ ℝ) t s

private theorem evalRat_exPoly1 (z : Fin 2 → ℝ) :
    evalRat z exPoly1 = -(z 0 ^ 2) - z 1 + 1 := by
  simp only [exPoly1, evalRat_add, evalRat_sub, evalRat_neg, evalRat_pow, evalRat_one, evalRat_X]

private theorem evalRat_exPoly2 (z : Fin 2 → ℝ) :
    evalRat z exPoly2 = z 0 ^ 2 - z 1 - 1 := by
  simp only [exPoly2, evalRat_sub, evalRat_pow, evalRat_one, evalRat_X]

private theorem evalRat_exPoly3 (z : Fin 2 → ℝ) :
    evalRat z exPoly3 = (z 0 - 1 / 2) ^ 2 + (z 1 + 3 / 2) ^ 2 - 1 / 4 := by
  simp only [exPoly3, evalRat_sub, evalRat_add, evalRat_pow, evalRat_C, evalRat_X]
  norm_num

private theorem evalRat_exPoly4 (z : Fin 2 → ℝ) :
    evalRat z exPoly4 = z 0 + 1 / 2 := by
  simp only [exPoly4, evalRat_add, evalRat_C, evalRat_X]
  norm_num

/-- **Example 2 (`main.tex:474`).** The sample `(3/2, 0)` satisfies `exFormula`, confirming that
`exFormula` is satisfiable (non-vacuously). -/
theorem exFormula_holds_witness : exFormula.Holds ![3 / 2, 0] := by
  simp only [exFormula, Formula.holds_and, Formula.holds_atom, Constraint.holds_iff,
    ConstraintRel.holds_lt, ConstraintRel.holds_gt, ConstraintRel.holds_ge,
    evalRat_exPoly1, evalRat_exPoly2, evalRat_exPoly3, evalRat_exPoly4,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private theorem exCell1_isCell : IsCell {z : Fin 2 → ℝ | z 1 < 1 - z 0 ^ 2} := by
  have himg : {z : Fin 2 → ℝ | z 1 < 1 - z 0 ^ 2} =
      (fun p : ℝ × ℝ ↦ (![p.1, 1 - p.1 ^ 2 + p.2] : Fin 2 → ℝ)) '' (univ ×ˢ Iio 0) := by
    ext z
    simp only [mem_ofPred_eq, mem_image, mem_prod, mem_univ, true_and, mem_Iio, Prod.exists]
    constructor
    · intro hz
      refine ⟨z 0, z 1 - (1 - z 0 ^ 2), by linarith, ?_⟩
      funext k
      fin_cases k
      · rfl
      · change 1 - z 0 ^ 2 + (z 1 - (1 - z 0 ^ 2)) = z 1
        ring
    · rintro ⟨a, b, hb, rfl⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
  rw [himg]
  refine isCell_of_isConnected
    ((isConnected_univ.prod isConnected_Iio).image _ (continuous_pi fun k ↦ ?_).continuousOn)
  fin_cases k
  · exact continuous_fst
  · exact (continuous_const.sub (continuous_fst.pow 2)).add continuous_snd

private theorem exCell2_isCell : IsCell {z : Fin 2 → ℝ | z 0 ^ 2 - 1 < z 1} := by
  have himg : {z : Fin 2 → ℝ | z 0 ^ 2 - 1 < z 1} =
      (fun p : ℝ × ℝ ↦ (![p.1, p.1 ^ 2 - 1 + p.2] : Fin 2 → ℝ)) '' (univ ×ˢ Ioi 0) := by
    ext z
    simp only [mem_ofPred_eq, mem_image, mem_prod, mem_univ, true_and, mem_Ioi, Prod.exists]
    constructor
    · intro hz
      refine ⟨z 0, z 1 - (z 0 ^ 2 - 1), by linarith, ?_⟩
      funext k
      fin_cases k
      · rfl
      · change z 0 ^ 2 - 1 + (z 1 - (z 0 ^ 2 - 1)) = z 1
        ring
    · rintro ⟨a, b, hb, rfl⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
  rw [himg]
  refine isCell_of_isConnected
    ((isConnected_univ.prod isConnected_Ioi).image _ (continuous_pi fun k ↦ ?_).continuousOn)
  fin_cases k
  · exact continuous_fst
  · exact ((continuous_fst.pow 2).sub continuous_const).add continuous_snd

/-- For any sample `z₀` with `z₀ 1 < 1 - z₀ 0 ^ 2`, the maximal sign-invariant cell
`S({p₁}, z₀)` equals `{(x₁, x₂) | x₂ < 1 - x₁²}` (`main.tex:511`). -/
theorem exCell1_eq {z₀ : Fin 2 → ℝ} (hz₀ : z₀ 1 < 1 - z₀ 0 ^ 2) :
    maxSignInvariantCell ({exPoly1} : Set _) z₀ = {z : Fin 2 → ℝ | z 1 < 1 - z 0 ^ 2} := by
  have hpos0 : 0 < evalRat z₀ exPoly1 := by rw [evalRat_exPoly1]; linarith
  have hinv : IsSignInvariantFor ({exPoly1} : Set _) {z : Fin 2 → ℝ | z 1 < 1 - z 0 ^ 2} := by
    rw [isSignInvariantFor_iff]
    intro q hq
    refine TauCeti.signInvariant_def.2 fun x hx y hy ↦ ?_
    rw [mem_singleton_iff] at hq
    subst hq
    rw [mem_ofPred_eq] at hx hy
    have hx' : 0 < evalRat x exPoly1 := by rw [evalRat_exPoly1]; linarith
    have hy' : 0 < evalRat y exPoly1 := by rw [evalRat_exPoly1]; linarith
    rw [sign_eq_one_iff.2 hx', sign_eq_one_iff.2 hy']
  refine Subset.antisymm (fun z hz ↦ ?_) (subset_maxSignInvariantCell exCell1_isCell hz₀ hinv)
  have hsign := mem_signClass.1 (maxSignInvariantCell_subset_signClass ({exPoly1} : Set _) z₀ hz)
    exPoly1 (mem_singleton exPoly1)
  have hpos : 0 < evalRat z exPoly1 := sign_eq_one_iff.1 (hsign.trans (sign_eq_one_iff.2 hpos0))
  rw [evalRat_exPoly1] at hpos
  change z 1 < 1 - z 0 ^ 2
  linarith

/-- For any sample `z₀` with `z₀ 0 ^ 2 - 1 < z₀ 1`, the maximal sign-invariant cell
`S({p₂}, z₀)` equals `{(x₁, x₂) | x₂ > x₁² - 1}` (`main.tex:511`). -/
theorem exCell2_eq {z₀ : Fin 2 → ℝ} (hz₀ : z₀ 0 ^ 2 - 1 < z₀ 1) :
    maxSignInvariantCell ({exPoly2} : Set _) z₀ = {z : Fin 2 → ℝ | z 0 ^ 2 - 1 < z 1} := by
  have hneg0 : evalRat z₀ exPoly2 < 0 := by rw [evalRat_exPoly2]; linarith
  have hinv : IsSignInvariantFor ({exPoly2} : Set _) {z : Fin 2 → ℝ | z 0 ^ 2 - 1 < z 1} := by
    rw [isSignInvariantFor_iff]
    intro q hq
    refine TauCeti.signInvariant_def.2 fun x hx y hy ↦ ?_
    rw [mem_singleton_iff] at hq
    subst hq
    rw [mem_ofPred_eq] at hx hy
    have hx' : evalRat x exPoly2 < 0 := by rw [evalRat_exPoly2]; linarith
    have hy' : evalRat y exPoly2 < 0 := by rw [evalRat_exPoly2]; linarith
    rw [sign_eq_neg_one_iff.2 hx', sign_eq_neg_one_iff.2 hy']
  refine Subset.antisymm (fun z hz ↦ ?_) (subset_maxSignInvariantCell exCell2_isCell hz₀ hinv)
  have hsign := mem_signClass.1 (maxSignInvariantCell_subset_signClass ({exPoly2} : Set _) z₀ hz)
    exPoly2 (mem_singleton exPoly2)
  have hneg : evalRat z exPoly2 < 0 :=
    sign_eq_neg_one_iff.1 (hsign.trans (sign_eq_neg_one_iff.2 hneg0))
  rw [evalRat_exPoly2] at hneg
  change z 0 ^ 2 - 1 < z 1
  linarith

/-- The closure of `{z | z 1 < 1 - z 0 ^ 2}` equals `{z | z 1 ≤ 1 - z 0 ^ 2}` (`main.tex:513`). -/
theorem closure_exCell1_eq :
    closure {z : Fin 2 → ℝ | z 1 < 1 - z 0 ^ 2} = {z : Fin 2 → ℝ | z 1 ≤ 1 - z 0 ^ 2} := by
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal (fun z hz ↦ ?_)
      (isClosed_le (continuous_apply 1) (continuous_const.sub ((continuous_apply 0).pow 2)))
    rw [mem_ofPred_eq] at hz ⊢
    exact le_of_lt hz
  · intro z hz
    rw [mem_ofPred_eq] at hz
    have hlim : Filter.Tendsto (fun n : ℕ ↦ ![z 0, z 1 - 1 / ((n : ℝ) + 1)])
        Filter.atTop (𝓝 z) := by
      rw [tendsto_pi_nhds]
      intro k
      fin_cases k
      · exact tendsto_const_nhds
      · change Filter.Tendsto (fun n : ℕ ↦ z 1 - 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 (z 1))
        have hsub := tendsto_const_nhds (x := z 1) |>.sub
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa only [sub_zero] using hsub
    refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

/-- The closure of `{z | z 0 ^ 2 - 1 < z 1}` equals `{z | z 0 ^ 2 - 1 ≤ z 1}` (`main.tex:513`). -/
theorem closure_exCell2_eq :
    closure {z : Fin 2 → ℝ | z 0 ^ 2 - 1 < z 1} = {z : Fin 2 → ℝ | z 0 ^ 2 - 1 ≤ z 1} := by
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal (fun z hz ↦ ?_)
      (isClosed_le (((continuous_apply 0).pow 2).sub continuous_const) (continuous_apply 1))
    rw [mem_ofPred_eq] at hz ⊢
    exact le_of_lt hz
  · intro z hz
    rw [mem_ofPred_eq] at hz
    have hlim : Filter.Tendsto (fun n : ℕ ↦ ![z 0, z 1 + 1 / ((n : ℝ) + 1)])
        Filter.atTop (𝓝 z) := by
      rw [tendsto_pi_nhds]
      intro k
      fin_cases k
      · exact tendsto_const_nhds
      · change Filter.Tendsto (fun n : ℕ ↦ z 1 + 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 (z 1))
        have hadd := tendsto_const_nhds (x := z 1) |>.add
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa only [add_zero] using hadd
    refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

/-- **Joint non-vacuity witness for Theorem 1 (`thm:calc`) on Example 2 (`main.tex:468-470`).**
At `s = (1/4)`, the open cells `S({p₁}, (1/4, 0))` and `S({p₂}, (1/4, 0))` cover `{1/4} × ℝ`
and are UNSAT for the satisfiable formula `exFormula`, certifying via `calc_unsat` that the
projected base cell `S(collinsCoveringProj P, (1/4))` is UNSAT for `exFormula`. -/
theorem nonvacuity_calc_unsat :
    let P : Fin 2 → Finset (MvPolynomial (Fin 2) ℚ) := ![{exPoly1}, {exPoly2}]
    let s : Fin 1 → ℝ := ![1 / 4]
    let s' : Fin 2 → ℝ := ![0, 0]
    (∃ x, exFormula.Holds x) ∧
    (cylinderSet ({s} : Set (Fin 1 → ℝ)) ⊆
      ⋃ j, maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))) ∧
    (∀ j, IsUnsat exFormula (le_refl 2)
      (maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)))) ∧
    IsUnsat exFormula (Nat.le_of_succ_le (le_refl 2))
      (maxSignInvariantCell (collinsCoveringProj P : Set _) s) := by
  let P : Fin 2 → Finset (MvPolynomial (Fin 2) ℚ) := ![{exPoly1}, {exPoly2}]
  let s : Fin 1 → ℝ := ![1 / 4]
  let s' : Fin 2 → ℝ := ![0, 0]
  have hS0 : maxSignInvariantCell (P 0 : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' 0)) =
      {z : Fin 2 → ℝ | z 1 < 1 - z 0 ^ 2} := by
    have h0 : Fin.snoc (α := fun _ ↦ ℝ) s (s' 0) 1 <
        1 - Fin.snoc (α := fun _ ↦ ℝ) s (s' 0) 0 ^ 2 := by
      rw [snoc1_ex_zero, snoc1_ex_one]
      simp only [s, s', Matrix.cons_val_zero]
      norm_num
    simpa only [P, Matrix.cons_val_zero, Finset.coe_singleton] using exCell1_eq h0
  have hS1 : maxSignInvariantCell (P 1 : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' 1)) =
      {z : Fin 2 → ℝ | z 0 ^ 2 - 1 < z 1} := by
    have h1 : Fin.snoc (α := fun _ ↦ ℝ) s (s' 1) 0 ^ 2 - 1 <
        Fin.snoc (α := fun _ ↦ ℝ) s (s' 1) 1 := by
      rw [snoc1_ex_zero, snoc1_ex_one]
      simp only [s, s', Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    simpa only [P, Matrix.cons_val_one, Matrix.cons_val_zero, Finset.coe_singleton] using
      exCell2_eq h1
  have hcov : cylinderSet ({s} : Set (Fin 1 → ℝ)) ⊆
      ⋃ j, maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) := by
    intro z hz
    have hz0 : z 0 = 1 / 4 := by
      have hinit : Fin.init z = s := mem_singleton_iff.1 (mem_cylinderSet.1 hz)
      simpa only [Fin.init, Fin.castSucc_zero, s, Matrix.cons_val_zero] using congrFun hinit 0
    rcases lt_or_ge (z 1) (15 / 16 : ℝ) with hlt | hge
    · refine mem_iUnion.2 ⟨0, ?_⟩
      rw [hS0]
      simp only [mem_ofPred_eq, hz0]
      linarith
    · refine mem_iUnion.2 ⟨1, ?_⟩
      rw [hS1]
      simp only [mem_ofPred_eq, hz0]
      linarith
  have hunsat : ∀ j, IsUnsat exFormula (le_refl 2)
      (maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))) := by
    intro j
    rw [isUnsat_full_iff]
    fin_cases j
    · change ∀ z ∈ maxSignInvariantCell (P 0 : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' 0)),
        ¬ exFormula.Holds z
      rw [hS0]
      intro z hz hholds
      rw [mem_ofPred_eq] at hz
      simp only [exFormula, Formula.holds_and, Formula.holds_atom, Constraint.holds_iff,
        ConstraintRel.holds_lt] at hholds
      have hlt : evalRat z exPoly1 < 0 := hholds.1
      rw [evalRat_exPoly1] at hlt
      linarith
    · change ∀ z ∈ maxSignInvariantCell (P 1 : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' 1)),
        ¬ exFormula.Holds z
      rw [hS1]
      intro z hz hholds
      rw [mem_ofPred_eq] at hz
      simp only [exFormula, Formula.holds_and, Formula.holds_atom, Constraint.holds_iff,
        ConstraintRel.holds_gt] at hholds
      have hgt : 0 < evalRat z exPoly2 := hholds.2.1
      rw [evalRat_exPoly2] at hgt
      linarith
  exact ⟨⟨![3 / 2, 0], exFormula_holds_witness⟩, hcov, hunsat,
    calc_unsat (le_refl 2) exFormula P s s' hcov hunsat⟩

/-- **Joint non-vacuity witness for Theorem 2 (`thm:intervals`) on Example 3 (`main.tex:513`).**
The closed cells `T₀ = {z | z₁ ≤ 1 - z₀²}` and `T₁ = {z | z₀² - 1 ≤ z₁}` cover `(-1, 1) × ℝ`,
hence by Theorem 2 they cover `cl((-1, 1)) × ℝ = [-1, 1] × ℝ`, including the endpoints `s₁ = ±1`. -/
theorem nonvacuity_thm_intervals :
    let T : Fin 2 → Set (Fin 2 → ℝ) :=
      ![{z : Fin 2 → ℝ | z 1 ≤ 1 - z 0 ^ 2}, {z : Fin 2 → ℝ | z 0 ^ 2 - 1 ≤ z 1}]
    let S : Set (Fin 1 → ℝ) := {y | -1 < y 0 ∧ y 0 < 1}
    (∀ j, IsClosed (T j) ∧ IsCell (T j)) ∧
    IsCell S ∧
    (cylinderSet S ⊆ ⋃ j, T j) ∧
    (cylinderSet (closure S) ⊆ ⋃ j, T j) ∧
    (cylinderSet ({y : Fin 1 → ℝ | -1 ≤ y 0 ∧ y 0 ≤ 1}) ⊆ ⋃ j, T j) := by
  let T : Fin 2 → Set (Fin 2 → ℝ) :=
    ![{z : Fin 2 → ℝ | z 1 ≤ 1 - z 0 ^ 2}, {z : Fin 2 → ℝ | z 0 ^ 2 - 1 ≤ z 1}]
  let S : Set (Fin 1 → ℝ) := {y | -1 < y 0 ∧ y 0 < 1}
  have hT : ∀ j, IsClosed (T j) ∧ IsCell (T j) := by
    intro j
    fin_cases j
    · refine ⟨?_, ?_⟩
      · exact isClosed_le (continuous_apply 1) (continuous_const.sub ((continuous_apply 0).pow 2))
      · change IsCell {z : Fin 2 → ℝ | z 1 ≤ 1 - z 0 ^ 2}
        rw [← closure_exCell1_eq]
        exact exCell1_isCell.closure
    · refine ⟨?_, ?_⟩
      · exact isClosed_le (((continuous_apply 0).pow 2).sub continuous_const) (continuous_apply 1)
      · change IsCell {z : Fin 2 → ℝ | z 0 ^ 2 - 1 ≤ z 1}
        rw [← closure_exCell2_eq]
        exact exCell2_isCell.closure
  have hS : IsCell S := by
    have himg : S = (fun t : ℝ ↦ (![t] : Fin 1 → ℝ)) '' Ioo (-1) 1 := by
      ext y
      simp only [S, mem_ofPred_eq, mem_image, mem_Ioo]
      constructor
      · intro hy
        exact ⟨y 0, hy, by funext k; fin_cases k; rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ht
    rw [himg]
    refine isCell_of_isConnected
      ((isConnected_Ioo (by norm_num : (-1 : ℝ) < 1)).image _
        (continuous_pi fun k ↦ ?_).continuousOn)
    fin_cases k
    exact continuous_id
  have hcov : cylinderSet S ⊆ ⋃ j, T j := by
    intro z hz
    have hzS : Fin.init z ∈ S := mem_cylinderSet.1 hz
    have h1 : -1 < z 0 := hzS.1
    have h2 : z 0 < 1 := hzS.2
    have hlt1 : z 0 ^ 2 < 1 := by nlinarith
    rcases le_or_gt (z 1) (1 - z 0 ^ 2) with hle | hgt
    · exact mem_iUnion.2 ⟨0, hle⟩
    · refine mem_iUnion.2 ⟨1, ?_⟩
      change z 0 ^ 2 - 1 ≤ z 1
      linarith
  have hcl_cov := closure_cylinderSet_subset_iUnion_of_isClosed (fun j ↦ (hT j).1) hcov
  have hIcc_sub : {y : Fin 1 → ℝ | -1 ≤ y 0 ∧ y 0 ≤ 1} ⊆ closure S := by
    intro y hy
    rw [mem_ofPred_eq] at hy
    have hlim : Filter.Tendsto (fun n : ℕ ↦ ![y 0 * (1 - 1 / ((n : ℝ) + 2))])
        Filter.atTop (𝓝 y) := by
      rw [tendsto_pi_nhds]
      intro k
      fin_cases k
      change Filter.Tendsto (fun n : ℕ ↦ y 0 * (1 - 1 / ((n : ℝ) + 2))) Filter.atTop (𝓝 (y 0))
      have hzero : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) := by
        have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (Filter.tendsto_add_atTop_nat 1)
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
          one_add_one_eq_two] using h1
      have h1 : Filter.Tendsto (fun n : ℕ ↦ y 0 * (1 - 1 / ((n : ℝ) + 2)))
          Filter.atTop (𝓝 (y 0 * (1 - 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.sub hzero)
      simpa only [sub_zero, mul_one] using h1
    refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hlt1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
      have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact (div_lt_one (by positivity)).2 h2
    simp only [S, mem_ofPred_eq, Matrix.cons_val_zero]
    constructor <;> nlinarith [hy.1, hy.2]
  exact ⟨hT, hS, hcov, hcl_cov,
    (fun z hz ↦ hcl_cov (mem_cylinderSet.2 (hIcc_sub (mem_cylinderSet.1 hz))))⟩

/-- **Joint non-vacuity witness for Theorem 3 (`thm:calc-ext`) strictly improving on Theorem 1.**
At `s = (1)` in Example 3 (`main.tex:513`), the open cells `S({p₁}, (1, -1))` and
`S({p₂}, (1, 1))` miss `(1, 0)` and do NOT cover `{1} × ℝ`, whereas their closures
`{x₂ ≤ 1 - x₁²}` and `{x₂ ≥ x₁² - 1}` DO cover `{1} × ℝ` and are UNSAT for the satisfiable
formula `exFormula`, certifying via `calc_ext_unsat` that `cl(S(collinsCoveringProj P, (1)))` is
UNSAT for `exFormula`. -/
theorem nonvacuity_calc_ext_unsat :
    let P : Fin 2 → Finset (MvPolynomial (Fin 2) ℚ) := ![{exPoly1}, {exPoly2}]
    let s : Fin 1 → ℝ := ![1]
    let s' : Fin 2 → ℝ := ![-1, 1]
    (∃ x, exFormula.Holds x) ∧
    ¬ (cylinderSet ({s} : Set (Fin 1 → ℝ)) ⊆
      ⋃ j, maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))) ∧
    (cylinderSet ({s} : Set (Fin 1 → ℝ)) ⊆
      ⋃ j, closure (maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)))) ∧
    (∀ j, IsUnsat exFormula (le_refl 2)
      (closure (maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))))) ∧
    IsUnsat exFormula (Nat.le_of_succ_le (le_refl 2))
      (closure (maxSignInvariantCell (collinsCoveringProj P : Set _) s)) := by
  let P : Fin 2 → Finset (MvPolynomial (Fin 2) ℚ) := ![{exPoly1}, {exPoly2}]
  let s : Fin 1 → ℝ := ![1]
  let s' : Fin 2 → ℝ := ![-1, 1]
  have hS0 : maxSignInvariantCell (P 0 : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' 0)) =
      {z : Fin 2 → ℝ | z 1 < 1 - z 0 ^ 2} := by
    have h0 : Fin.snoc (α := fun _ ↦ ℝ) s (s' 0) 1 <
        1 - Fin.snoc (α := fun _ ↦ ℝ) s (s' 0) 0 ^ 2 := by
      rw [snoc1_ex_zero, snoc1_ex_one]
      simp only [s, s', Matrix.cons_val_zero]
      norm_num
    simpa only [P, Matrix.cons_val_zero, Finset.coe_singleton] using exCell1_eq h0
  have hS1 : maxSignInvariantCell (P 1 : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' 1)) =
      {z : Fin 2 → ℝ | z 0 ^ 2 - 1 < z 1} := by
    have h1 : Fin.snoc (α := fun _ ↦ ℝ) s (s' 1) 0 ^ 2 - 1 <
        Fin.snoc (α := fun _ ↦ ℝ) s (s' 1) 1 := by
      rw [snoc1_ex_zero, snoc1_ex_one]
      simp only [s, s', Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    simpa only [P, Matrix.cons_val_one, Matrix.cons_val_zero, Finset.coe_singleton] using
      exCell2_eq h1
  have hnot_open : ¬ (cylinderSet ({s} : Set (Fin 1 → ℝ)) ⊆
      ⋃ j, maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))) := by
    intro h
    have h10 : Fin.snoc (α := fun _ ↦ ℝ) s 0 ∈
        ⋃ j, maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) :=
      h (by simp only [snoc_mem_cylinderSet, mem_singleton_iff])
    rcases mem_iUnion.1 h10 with ⟨j, hj⟩
    fin_cases j
    · change Fin.snoc (α := fun _ ↦ ℝ) s 0 ∈
        maxSignInvariantCell (P 0 : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' 0)) at hj
      rw [hS0] at hj
      simp only [mem_ofPred_eq, snoc1_ex_zero, snoc1_ex_one, s, Matrix.cons_val_zero] at hj
      norm_num at hj
    · change Fin.snoc (α := fun _ ↦ ℝ) s 0 ∈
        maxSignInvariantCell (P 1 : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' 1)) at hj
      rw [hS1] at hj
      simp only [mem_ofPred_eq, snoc1_ex_zero, snoc1_ex_one, s, Matrix.cons_val_zero] at hj
      norm_num at hj
  have hcov : cylinderSet ({s} : Set (Fin 1 → ℝ)) ⊆
      ⋃ j, closure (maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))) := by
    intro z hz
    have hz0 : z 0 = 1 := by
      have hinit : Fin.init z = s := mem_singleton_iff.1 (mem_cylinderSet.1 hz)
      simpa only [Fin.init, Fin.castSucc_zero, s, Matrix.cons_val_zero] using congrFun hinit 0
    rcases le_or_gt (z 1) 0 with hle | hgt
    · refine mem_iUnion.2 ⟨0, ?_⟩
      rw [hS0, closure_exCell1_eq]
      simp only [mem_ofPred_eq, hz0]
      linarith
    · refine mem_iUnion.2 ⟨1, ?_⟩
      rw [hS1, closure_exCell2_eq]
      simp only [mem_ofPred_eq, hz0]
      linarith
  have hunsat : ∀ j, IsUnsat exFormula (le_refl 2)
      (closure (maxSignInvariantCell (P j : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)))) := by
    intro j
    fin_cases j
    · change IsUnsat exFormula (le_refl 2)
        (closure (maxSignInvariantCell (P 0 : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' 0))))
      rw [hS0]
      refine isUnsat_closure_of_violates_strict_constraint
        (c := ⟨exPoly1, .lt⟩) ((Constraint.isStrict_iff _).2 ConstraintRel.isStrict_lt)
        (fun x hx ↦ by
          rw [projCoords_refl]
          simp only [exFormula, Formula.holds_and, Formula.holds_atom] at hx
          exact hx.1)
        fun z hz hholds ↦ ?_
      rw [mem_ofPred_eq] at hz
      have hlt : evalRat z exPoly1 < 0 := by
        simpa only [Constraint.holds_iff, ConstraintRel.holds_lt] using hholds
      rw [evalRat_exPoly1] at hlt
      linarith
    · change IsUnsat exFormula (le_refl 2)
        (closure (maxSignInvariantCell (P 1 : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' 1))))
      rw [hS1]
      refine isUnsat_closure_of_violates_strict_constraint
        (c := ⟨exPoly2, .gt⟩) ((Constraint.isStrict_iff _).2 ConstraintRel.isStrict_gt)
        (fun x hx ↦ by
          rw [projCoords_refl]
          simp only [exFormula, Formula.holds_and, Formula.holds_atom] at hx
          exact hx.2.1)
        fun z hz hholds ↦ ?_
      rw [mem_ofPred_eq] at hz
      have hgt : 0 < evalRat z exPoly2 := by
        simpa only [Constraint.holds_iff, ConstraintRel.holds_gt] using hholds
      rw [evalRat_exPoly2] at hgt
      linarith
  exact ⟨⟨![3 / 2, 0], exFormula_holds_witness⟩, hnot_open, hcov, hunsat,
    calc_ext_unsat (le_refl 2) exFormula P s s' hcov hunsat⟩

/-- **Example 4 (`ex:strict-potential`, `main.tex:522-526`).**
When `p₁ < 0` is relaxed to the non-strict constraint `p₁ ≤ 0` while `p₂ > 0` remains strict,
the open violation cell `{z | z₁ < 1 - z₀²}` together with the closed violation cell
`{z | z₀² - 1 ≤ z₁}` still covers `[-1, 1] × ℝ`, including the endpoints `s₁ = ±1`. -/
theorem exStrictPotential_cover :
    cylinderSet {y : Fin 1 → ℝ | -1 ≤ y 0 ∧ y 0 ≤ 1} ⊆
      {z : Fin 2 → ℝ | z 1 < 1 - z 0 ^ 2} ∪ {z : Fin 2 → ℝ | z 0 ^ 2 - 1 ≤ z 1} := by
  intro z hz
  have hzS := mem_cylinderSet.1 hz
  have h1 : -1 ≤ z 0 := hzS.1
  have h2 : z 0 ≤ 1 := hzS.2
  have hle1 : z 0 ^ 2 ≤ 1 := by nlinarith
  rcases lt_or_ge (z 1) (1 - z 0 ^ 2) with hlt | hge
  · exact Or.inl hlt
  · refine Or.inr ?_
    change z 0 ^ 2 - 1 ≤ z 1
    linarith

/-! ### Appendix A: 3D example (`sec:3dexample`, `main.tex:774-1025`) -/

/-- `p₁(x, y, z) = z - y² - x²` (`main.tex:782`). -/
noncomputable def ex3DPoly1 : MvPolynomial (Fin 3) ℚ :=
  X 2 - X 1 ^ 2 - X 0 ^ 2

/-- `p₂(x, y, z) = z² + y² + x² - 3` (`main.tex:782`). -/
noncomputable def ex3DPoly2 : MvPolynomial (Fin 3) ℚ :=
  X 2 ^ 2 + X 1 ^ 2 + X 0 ^ 2 - C 3

/-- `p₃(x, y, z) = z² + (y - 5/2)² + x² - 16` (`main.tex:782`). -/
noncomputable def ex3DPoly3 : MvPolynomial (Fin 3) ℚ :=
  X 2 ^ 2 + (X 1 - C (5 / 2)) ^ 2 + X 0 ^ 2 - C 16

/-- Constraint `c₁ : z - y² - x² ≥ 0` (`main.tex:782`). -/
noncomputable def ex3Dc1 : Constraint 3 := ⟨ex3DPoly1, .ge⟩

/-- Constraint `c₂ : z² + y² + x² - 3 < 0` (`main.tex:782`). -/
noncomputable def ex3Dc2 : Constraint 3 := ⟨ex3DPoly2, .lt⟩

/-- Constraint `c₃ : z² + (y - 5/2)² + x² - 16 > 0` (`main.tex:782`). -/
noncomputable def ex3Dc3 : Constraint 3 := ⟨ex3DPoly3, .gt⟩

/-- The 3D conjunction `φ := c₁ ∧ c₂ ∧ c₃` from Appendix A (`main.tex:782`). -/
noncomputable def ex3DFormula : Formula 3 :=
  .and (.atom ex3Dc1) (.and (.atom ex3Dc2) (.atom ex3Dc3))

private theorem evalRat_ex3DPoly1 (w : Fin 3 → ℝ) :
    evalRat w ex3DPoly1 = w 2 - w 1 ^ 2 - w 0 ^ 2 := by
  simp only [ex3DPoly1, evalRat_sub, evalRat_pow, evalRat_X]

private theorem evalRat_ex3DPoly2 (w : Fin 3 → ℝ) :
    evalRat w ex3DPoly2 = w 2 ^ 2 + w 1 ^ 2 + w 0 ^ 2 - 3 := by
  simp only [ex3DPoly2, evalRat_sub, evalRat_add, evalRat_pow, evalRat_C, evalRat_X,
    Rat.cast_ofNat]

private theorem evalRat_ex3DPoly3 (w : Fin 3 → ℝ) :
    evalRat w ex3DPoly3 = w 2 ^ 2 + (w 1 - 5 / 2) ^ 2 + w 0 ^ 2 - 16 := by
  simp only [ex3DPoly3, evalRat_sub, evalRat_add, evalRat_pow, evalRat_C, evalRat_X]
  norm_num

/-- **Appendix A (`main.tex:785`).** Every pair of constraints from `{c₁, c₂, c₃}` is
satisfiable. -/
theorem ex3D_pairwise_sat :
    (∃ w, ex3Dc1.Holds w ∧ ex3Dc2.Holds w) ∧
    (∃ w, ex3Dc1.Holds w ∧ ex3Dc3.Holds w) ∧
    (∃ w, ex3Dc2.Holds w ∧ ex3Dc3.Holds w) := by
  refine ⟨⟨![0, 0, 1], ?_⟩, ⟨![0, 0, 5], ?_⟩, ⟨![0, -(8 / 5), 0], ?_⟩⟩ <;>
    simp only [ex3Dc1, ex3Dc2, ex3Dc3, Constraint.holds_iff, ConstraintRel.holds_ge,
      ConstraintRel.holds_lt, ConstraintRel.holds_gt,
      evalRat_ex3DPoly1, evalRat_ex3DPoly2, evalRat_ex3DPoly3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
    norm_num

/-- **Appendix A (`main.tex:785, 1001`).** The full 3D conjunction `c₁ ∧ c₂ ∧ c₃` is
unsatisfiable over `ℝ³`. -/
theorem ex3D_unsat (w : Fin 3 → ℝ) : ¬ ex3DFormula.Holds w := by
  intro h
  simp only [ex3DFormula, Formula.holds_and, Formula.holds_atom, ex3Dc1, ex3Dc2, ex3Dc3,
    Constraint.holds_iff, ConstraintRel.holds_ge, ConstraintRel.holds_lt, ConstraintRel.holds_gt,
    evalRat_ex3DPoly1, evalRat_ex3DPoly2, evalRat_ex3DPoly3] at h
  rcases h with ⟨h1, h2, h3⟩
  have hy : w 1 < -(27 / 20 : ℝ) := by linarith
  have hy2 : (27 / 20 : ℝ) ^ 2 < w 1 ^ 2 := by nlinarith
  have hz : (27 / 20 : ℝ) ^ 2 < w 2 := by nlinarith [sq_nonneg (w 0)]
  nlinarith [sq_nonneg (w 0)]

/-- **Appendix A (`main.tex:1013`).** The closed interval `I₁ = [-27/20, √3]` for `y` over
`x = 0` deduced by the modified CAlC method is UNSAT for `c₂ ∧ c₃` (and hence for
`ex3DFormula`). -/
theorem ex3D_closed_interval_I1_unsat :
    IsUnsat (.and (.atom ex3Dc2) (.atom ex3Dc3)) (by omega : 2 ≤ 3)
      {u : Fin 2 → ℝ | u 0 = 0 ∧ -(27 / 20 : ℝ) ≤ u 1 ∧ u 1 ≤ Real.sqrt 3} := by
  rw [isUnsat_iff]
  intro u hu w hwu hholds
  have hw1 : w 1 = u 1 := by
    have h1 := congrFun hwu 1
    rw [projCoords_apply] at h1
    exact h1
  simp only [Formula.holds_and, Formula.holds_atom, ex3Dc2, ex3Dc3, Constraint.holds_iff,
    ConstraintRel.holds_lt, ConstraintRel.holds_gt, evalRat_ex3DPoly2, evalRat_ex3DPoly3] at hholds
  rcases hholds with ⟨h2, h3⟩
  linarith [hu.2.1, hw1]

/-- Projection polynomial `p₄(x, y) = y² + x² - 3` (`disc(p₂)`, `main.tex:928`). -/
noncomputable def ex3Dp4 : MvPolynomial (Fin 2) ℚ :=
  X 1 ^ 2 + X 0 ^ 2 - C 3

/-- Projection polynomial `p₆(x, y) = y + 27/20` (`res(p₂, p₃)` normalized, `main.tex:930`). -/
noncomputable def ex3Dp6 : MvPolynomial (Fin 2) ℚ :=
  X 1 + C (27 / 20)

/-- Resultant `q₁₂(x, y) = (y² + x²)² + y² + x² - 3` eliminating `z` between `p₁` and `p₂`
(`main.tex:859, 1016`), defining the right endpoint `y ≈ -1.14` of `I₂`. -/
noncomputable def ex3Dq12 : MvPolynomial (Fin 2) ℚ :=
  (X 1 ^ 2 + X 0 ^ 2) ^ 2 + X 1 ^ 2 + X 0 ^ 2 - C 3

private theorem evalRat_ex3Dp4 (u : Fin 2 → ℝ) :
    evalRat u ex3Dp4 = u 1 ^ 2 + u 0 ^ 2 - 3 := by
  simp only [ex3Dp4, evalRat_sub, evalRat_add, evalRat_pow, evalRat_C, evalRat_X, Rat.cast_ofNat]

private theorem evalRat_ex3Dp6 (u : Fin 2 → ℝ) :
    evalRat u ex3Dp6 = u 1 + 27 / 20 := by
  simp only [ex3Dp6, evalRat_add, evalRat_C, evalRat_X]
  norm_num

private theorem evalRat_ex3Dq12 (u : Fin 2 → ℝ) :
    evalRat u ex3Dq12 = (u 1 ^ 2 + u 0 ^ 2) ^ 2 + u 1 ^ 2 + u 0 ^ 2 - 3 := by
  simp only [ex3Dq12, evalRat_sub, evalRat_add, evalRat_pow, evalRat_C, evalRat_X, Rat.cast_ofNat]

/-- **Appendix A (`main.tex:997, 1016-1022`).**
Formalization of the modified CAlC method's four-interval mixed open/closed covering over
`s = (0)` using samples `a₁ = 0`, `a₂ = -3/2`, `a₃ = -2`, `a₄ = 2` and flags
`closed = ![true, false, true, true]`.
1. The four flagged cells `I₁, I₂, I₃, I₄` cover `{0} × ℝ` (with `I₂` unclosed because `c₁` is
   non-strict) and each is UNSAT for `ex3DFormula`.
2. By `isUnsat_flaggedCell_propagation_of_dim_le_one` (`m = 1 ≤ 1`), the derived base cell at
   `x = 0` is UNSAT for `ex3DFormula`, with propagated flag `decide (∀ j, closed j = true) = false`
   (since `closed 1 = false`, matching `main.tex:1020-1022`). -/
theorem ex3D_mixed_covering_unsat :
    let P : Fin 4 → Finset (MvPolynomial (Fin 2) ℚ) :=
      ![{ex3Dp4, ex3Dp6}, {ex3Dp4, ex3Dq12}, {ex3Dp4}, {ex3Dp4}]
    let s : Fin 1 → ℝ := ![0]
    let s' : Fin 4 → ℝ := ![0, -(3 / 2), -2, 2]
    let closed : Fin 4 → Bool := ![true, false, true, true]
    (cylinderSet ({s} : Set (Fin 1 → ℝ)) ⊆
      ⋃ j, flaggedCell (closed j) (P j) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))) ∧
    (∀ j, IsUnsat ex3DFormula (by omega : 2 ≤ 3)
      (flaggedCell (closed j) (P j) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)))) ∧
    decide (∀ j, closed j = true) = false ∧
    IsUnsat ex3DFormula (Nat.le_of_succ_le (by omega : 2 ≤ 3))
      (flaggedCell (decide (∀ j, closed j = true)) (collinsCoveringProj P) s) := by
  let P : Fin 4 → Finset (MvPolynomial (Fin 2) ℚ) :=
    ![{ex3Dp4, ex3Dp6}, {ex3Dp4, ex3Dq12}, {ex3Dp4}, {ex3Dp4}]
  let s : Fin 1 → ℝ := ![0]
  let s' : Fin 4 → ℝ := ![0, -(3 / 2), -2, 2]
  let closed : Fin 4 → Bool := ![true, false, true, true]
  have hP0 : P 0 = {ex3Dp4, ex3Dp6} := rfl
  have hP1 : P 1 = {ex3Dp4, ex3Dq12} := rfl
  have hP2 : P 2 = {ex3Dp4} := rfl
  have hP3 : P 3 = {ex3Dp4} := rfl
  have hc0 : closed 0 = true := rfl
  have hc1 : closed 1 = false := rfl
  have hc2 : closed 2 = true := rfl
  have hc3 : closed 3 = true := rfl
  have hv0 (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 0 = a := rfl
  have hv1 (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 1 = b := rfl
  have hsnoc (t : ℝ) : Fin.snoc (α := fun _ ↦ ℝ) s t = ![0, t] := by
    funext k
    fin_cases k
    · exact snoc1_ex_zero s t
    · exact snoc1_ex_one s t
  -- Cell `I₁`: `{x² + y² < 3 ∧ y > -27/20}` ⊆ `S(P 0, (0, 0))` ⊆ `{x² + y² < 3 ∧ y > -27/20}`.
  let K0 : Set (Fin 2 → ℝ) := {u | u 0 ^ 2 + u 1 ^ 2 < 3 ∧ -(27 / 20 : ℝ) < u 1}
  have hK0_isCell : IsCell K0 := by
    refine isCell_of_isConnected ⟨⟨0, by norm_num [K0]⟩, fun U V hU hV hUV hKU hKV ↦ ?_⟩
    have h0K : (0 : Fin 2 → ℝ) ∈ K0 := by norm_num [K0]
    have hS_pre (u : Fin 2 → ℝ) (hu : u ∈ K0) :
        IsPreconnected ((fun t : ℝ ↦ t • u) '' Icc (0 : ℝ) 1) ∧
          ((fun t : ℝ ↦ t • u) '' Icc (0 : ℝ) 1 ⊆ K0) := by
      refine ⟨(isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).isPreconnected.image _
        (continuous_id.smul continuous_const).continuousOn, ?_⟩
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      constructor
      · change (t * u 0) ^ 2 + (t * u 1) ^ 2 < 3
        have : (t * u 0) ^ 2 + (t * u 1) ^ 2 = t ^ 2 * (u 0 ^ 2 + u 1 ^ 2) := by ring
        rw [this]
        have hnn : 0 ≤ u 0 ^ 2 + u 1 ^ 2 := by positivity
        nlinarith [hu.1]
      · change -(27 / 20 : ℝ) < t * u 1
        rcases le_or_gt 0 (u 1) with hu1 | hu1
        · have : 0 ≤ t * u 1 := mul_nonneg ht0 hu1
          linarith
        · nlinarith [hu.2]
    by_cases h0U : (0 : Fin 2 → ℝ) ∈ U
    · rcases hKV with ⟨u, huK, huV⟩
      obtain ⟨hS_conn, hS_sub⟩ := hS_pre u huK
      rcases hS_conn U V hU hV (hS_sub.trans hUV)
          ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, zero_smul ℝ u⟩, h0U⟩
          ⟨u, ⟨1, ⟨zero_le_one, le_rfl⟩, one_smul ℝ u⟩, huV⟩ with ⟨w, hwS, hwU, hwV⟩
      exact ⟨w, hS_sub hwS, hwU, hwV⟩
    · have h0V : (0 : Fin 2 → ℝ) ∈ V := (hUV h0K).resolve_left h0U
      rcases hKU with ⟨u, huK, huU⟩
      obtain ⟨hS_conn, hS_sub⟩ := hS_pre u huK
      rcases hS_conn U V hU hV (hS_sub.trans hUV)
          ⟨u, ⟨1, ⟨zero_le_one, le_rfl⟩, one_smul ℝ u⟩, huU⟩
          ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, zero_smul ℝ u⟩, h0V⟩ with ⟨w, hwS, hwU, hwV⟩
      exact ⟨w, hS_sub hwS, hwU, hwV⟩
  have hK0_eq : maxSignInvariantCell (P 0 : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' 0)) = K0 := by
    have hmem : Fin.snoc (α := fun _ ↦ ℝ) s (s' 0) ∈ K0 := by
      rw [hsnoc]; norm_num [K0, s', hv0, hv1]
    have hinv : IsSignInvariantFor (P 0 : Set _) K0 := by
      rw [isSignInvariantFor_iff]
      intro q hq
      rw [hP0] at hq
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hq
      refine TauCeti.signInvariant_def.2 fun x hx y hy ↦ ?_
      rcases hq with rfl | rfl
      · have hxneg : evalRat x ex3Dp4 < 0 := by rw [evalRat_ex3Dp4]; linarith [hx.1]
        have hyneg : evalRat y ex3Dp4 < 0 := by rw [evalRat_ex3Dp4]; linarith [hy.1]
        rw [sign_eq_neg_one_iff.2 hxneg, sign_eq_neg_one_iff.2 hyneg]
      · have hxpos : 0 < evalRat x ex3Dp6 := by rw [evalRat_ex3Dp6]; linarith [hx.2]
        have hypos : 0 < evalRat y ex3Dp6 := by rw [evalRat_ex3Dp6]; linarith [hy.2]
        rw [sign_eq_one_iff.2 hxpos, sign_eq_one_iff.2 hypos]
    refine Subset.antisymm (fun u hu ↦ ?_) (subset_maxSignInvariantCell hK0_isCell hmem hinv)
    have hsc := mem_signClass.1
      (maxSignInvariantCell_subset_signClass (P 0 : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' 0)) hu)
    have hp4 := hsc ex3Dp4 (by rw [hP0]; simp)
    have hp6 := hsc ex3Dp6 (by rw [hP0]; simp)
    have h0_p4 : evalRat (Fin.snoc (α := fun _ ↦ ℝ) s (s' 0)) ex3Dp4 < 0 := by
      rw [hsnoc, evalRat_ex3Dp4, hv0, hv1]; norm_num [s']
    have h0_p6 : 0 < evalRat (Fin.snoc (α := fun _ ↦ ℝ) s (s' 0)) ex3Dp6 := by
      rw [hsnoc, evalRat_ex3Dp6, hv1]; norm_num [s']
    have hu4 : evalRat u ex3Dp4 < 0 :=
      sign_eq_neg_one_iff.1 (hp4.trans (sign_eq_neg_one_iff.2 h0_p4))
    have hu6 : 0 < evalRat u ex3Dp6 := sign_eq_one_iff.1 (hp6.trans (sign_eq_one_iff.2 h0_p6))
    rw [evalRat_ex3Dp4] at hu4
    rw [evalRat_ex3Dp6] at hu6
    exact ⟨by linarith, by linarith⟩
  -- Segment `J₁` inside `I₂ = S(P 1, (0, -3/2))`: `{0} × (-√3, -5/4)`.
  let J1 : Set (Fin 2 → ℝ) := (fun t : ℝ ↦ (![0, t] : Fin 2 → ℝ)) '' Ioo (-Real.sqrt 3) (-(5 / 4))
  have hsqrt3_gt : (5 / 4 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hsqrt3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hJ1_sub : J1 ⊆ maxSignInvariantCell (P 1 : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' 1)) := by
    have hcell : IsCell J1 :=
      isCell_of_isConnected ((isConnected_Ioo (by linarith : -Real.sqrt 3 < -(5 / 4))).image _
        (continuous_pi fun k ↦ by
          fin_cases k <;> [exact continuous_const; exact continuous_id]).continuousOn)
    have hmem : Fin.snoc (α := fun _ ↦ ℝ) s (s' 1) ∈ J1 := by
      refine ⟨-(3 / 2), ⟨?_, by norm_num⟩, ?_⟩
      · rw [neg_lt, neg_neg]
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
      · rw [hsnoc]; rfl
    have hinv : IsSignInvariantFor (P 1 : Set _) J1 := by
      rw [isSignInvariantFor_iff]
      intro q hq
      rw [hP1] at hq
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hq
      refine TauCeti.signInvariant_def.2 fun x hx y hy ↦ ?_
      rcases hx with ⟨a, ⟨ha1, ha2⟩, rfl⟩
      rcases hy with ⟨b, ⟨hb1, hb2⟩, rfl⟩
      have hsq_lt (t : ℝ) (ht1 : -Real.sqrt 3 < t) (ht2 : t < -(5 / 4)) : t ^ 2 < 3 := by
        have ht_neg : t < 0 := by linarith
        have hpos : -t < Real.sqrt 3 := by linarith
        have hsq : (-t) ^ 2 < (Real.sqrt 3) ^ 2 := by nlinarith
        rw [neg_sq, Real.sq_sqrt (by norm_num)] at hsq
        exact hsq
      have hsq_gt (t : ℝ) (ht2 : t < -(5 / 4)) : (25 / 16 : ℝ) < t ^ 2 := by nlinarith
      rcases hq with rfl | rfl
      · have hax : evalRat ![0, a] ex3Dp4 < 0 := by
          rw [evalRat_ex3Dp4, hv0, hv1]; linarith [hsq_lt a ha1 ha2]
        have hby : evalRat ![0, b] ex3Dp4 < 0 := by
          rw [evalRat_ex3Dp4, hv0, hv1]; linarith [hsq_lt b hb1 hb2]
        rw [sign_eq_neg_one_iff.2 hax, sign_eq_neg_one_iff.2 hby]
      · have hax : 0 < evalRat ![0, a] ex3Dq12 := by
          rw [evalRat_ex3Dq12, hv0, hv1]
          have ha_gt := hsq_gt a ha2
          nlinarith
        have hby : 0 < evalRat ![0, b] ex3Dq12 := by
          rw [evalRat_ex3Dq12, hv0, hv1]
          have hb_gt := hsq_gt b hb2
          nlinarith
        rw [sign_eq_one_iff.2 hax, sign_eq_one_iff.2 hby]
    exact subset_maxSignInvariantCell hcell hmem hinv
  -- Segment `J₂` inside `I₃ = S(P 2, (0, -2))`: `{0} × (-∞, -√3)`.
  let J2 : Set (Fin 2 → ℝ) := (fun t : ℝ ↦ (![0, t] : Fin 2 → ℝ)) '' Iio (-Real.sqrt 3)
  have hJ2_sub : J2 ⊆ maxSignInvariantCell (P 2 : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' 2)) := by
    have hcell : IsCell J2 :=
      isCell_of_isConnected (isConnected_Iio.image _ (continuous_pi fun k ↦ by
        fin_cases k <;> [exact continuous_const; exact continuous_id]).continuousOn)
    have hmem : Fin.snoc (α := fun _ ↦ ℝ) s (s' 2) ∈ J2 :=
      ⟨-2, by change (-2 : ℝ) < -Real.sqrt 3; linarith, by rw [hsnoc]; rfl⟩
    have hinv : IsSignInvariantFor (P 2 : Set _) J2 := by
      rw [isSignInvariantFor_iff]
      intro q hq
      rw [hP2] at hq
      rw [Finset.coe_singleton, mem_singleton_iff] at hq
      subst hq
      refine TauCeti.signInvariant_def.2 fun x hx y hy ↦ ?_
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      have ha3 : 3 < a ^ 2 := by
        have h1 : Real.sqrt 3 < -a := by linarith [mem_Iio.1 ha]
        have h2 : (Real.sqrt 3) ^ 2 < (-a) ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
        rwa [Real.sq_sqrt (by norm_num), neg_sq] at h2
      have hb3 : 3 < b ^ 2 := by
        have h1 : Real.sqrt 3 < -b := by linarith [mem_Iio.1 hb]
        have h2 : (Real.sqrt 3) ^ 2 < (-b) ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
        rwa [Real.sq_sqrt (by norm_num), neg_sq] at h2
      have hax : 0 < evalRat ![0, a] ex3Dp4 := by rw [evalRat_ex3Dp4, hv0, hv1]; linarith
      have hby : 0 < evalRat ![0, b] ex3Dp4 := by rw [evalRat_ex3Dp4, hv0, hv1]; linarith
      rw [sign_eq_one_iff.2 hax, sign_eq_one_iff.2 hby]
    exact subset_maxSignInvariantCell hcell hmem hinv
  -- Segment `J₃` inside `I₄ = S(P 3, (0, 2))`: `{0} × (√3, ∞)`.
  let J3 : Set (Fin 2 → ℝ) := (fun t : ℝ ↦ (![0, t] : Fin 2 → ℝ)) '' Ioi (Real.sqrt 3)
  have hJ3_sub : J3 ⊆ maxSignInvariantCell (P 3 : Set _) (Fin.snoc (α := fun _ ↦ ℝ) s (s' 3)) := by
    have hcell : IsCell J3 :=
      isCell_of_isConnected (isConnected_Ioi.image _ (continuous_pi fun k ↦ by
        fin_cases k <;> [exact continuous_const; exact continuous_id]).continuousOn)
    have hmem : Fin.snoc (α := fun _ ↦ ℝ) s (s' 3) ∈ J3 :=
      ⟨2, by change Real.sqrt 3 < 2; exact hsqrt3_lt2, by rw [hsnoc]; rfl⟩
    have hinv : IsSignInvariantFor (P 3 : Set _) J3 := by
      rw [isSignInvariantFor_iff]
      intro q hq
      rw [hP3] at hq
      rw [Finset.coe_singleton, mem_singleton_iff] at hq
      subst hq
      refine TauCeti.signInvariant_def.2 fun x hx y hy ↦ ?_
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      have ha3 : 3 < a ^ 2 := by
        have h1 : Real.sqrt 3 < a := mem_Ioi.1 ha
        have h2 : (Real.sqrt 3) ^ 2 < a ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
        rwa [Real.sq_sqrt (by norm_num)] at h2
      have hb3 : 3 < b ^ 2 := by
        have h1 : Real.sqrt 3 < b := mem_Ioi.1 hb
        have h2 : (Real.sqrt 3) ^ 2 < b ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
        rwa [Real.sq_sqrt (by norm_num)] at h2
      have hax : 0 < evalRat ![0, a] ex3Dp4 := by rw [evalRat_ex3Dp4, hv0, hv1]; linarith
      have hby : 0 < evalRat ![0, b] ex3Dp4 := by rw [evalRat_ex3Dp4, hv0, hv1]; linarith
      rw [sign_eq_one_iff.2 hax, sign_eq_one_iff.2 hby]
    exact subset_maxSignInvariantCell hcell hmem hinv
  -- 1. Covering of `{s} × ℝ` by the mixed flagged cells.
  have hcov : cylinderSet ({s} : Set (Fin 1 → ℝ)) ⊆
      ⋃ j, flaggedCell (closed j) (P j) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j)) := by
    intro u hu
    have hu_init : Fin.init u = s := mem_singleton_iff.1 (mem_cylinderSet.1 hu)
    have hu0 : u 0 = 0 := by
      have h0 : Fin.init u 0 = s 0 := congrFun hu_init 0
      simpa [Fin.init_def, s] using h0
    have hu_eq : u = ![0, u 1] := by
      funext k
      fin_cases k <;> [exact hu0; rfl]
    rcases le_or_gt (u 1) (-Real.sqrt 3) with hle_neg | hgt_neg
    · refine mem_iUnion.2 ⟨2, ?_⟩
      rw [hc2, flaggedCell_true]
      have hlim : Filter.Tendsto (fun n : ℕ ↦ (![0, u 1 - 1 / ((n : ℝ) + 1)] : Fin 2 → ℝ))
          Filter.atTop (𝓝 u) := by
        rw [tendsto_pi_nhds]
        intro k
        rcases (by fin_cases k <;> decide : k = 0 ∨ k = 1) with rfl | rfl
        · change Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop (𝓝 (u 0))
          simpa only [hu0] using tendsto_const_nhds
        · have hsub : Filter.Tendsto (fun n : ℕ ↦ u 1 - 1 / ((n : ℝ) + 1))
              Filter.atTop (𝓝 (u 1 - 0)) :=
            tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
          change Filter.Tendsto (fun n : ℕ ↦ u 1 - 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 (u 1))
          simpa only [sub_zero] using hsub
      refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ hJ2_sub ?_)
      refine ⟨u 1 - 1 / ((n : ℝ) + 1), ?_, rfl⟩
      rw [mem_Iio]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · rcases le_or_gt (u 1) (-(27 / 20 : ℝ)) with hle_mid | hgt_mid
      · refine mem_iUnion.2 ⟨1, ?_⟩
        rw [hc1, flaggedCell_false]
        exact hJ1_sub ⟨u 1, ⟨hgt_neg, by linarith⟩, hu_eq.symm⟩
      · rcases le_or_gt (u 1) (Real.sqrt 3) with hle_pos | hgt_pos
        · refine mem_iUnion.2 ⟨0, ?_⟩
          rw [hc0, flaggedCell_true, hK0_eq]
          rcases lt_or_eq_of_le hle_pos with hlt_pos | heq_pos
          · refine subset_closure ⟨?_, hgt_mid⟩
            rw [hu0, zero_pow two_ne_zero, zero_add]
            have h1 : -Real.sqrt 3 < u 1 := hgt_neg
            nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          · have hlim : Filter.Tendsto
                (fun n : ℕ ↦ (![0, Real.sqrt 3 - 1 / ((n : ℝ) + 2)] : Fin 2 → ℝ))
                Filter.atTop (𝓝 u) := by
              rw [tendsto_pi_nhds]
              intro k
              rcases (by fin_cases k <;> decide : k = 0 ∨ k = 1) with rfl | rfl
              · change Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop (𝓝 (u 0))
                simpa only [hu0] using tendsto_const_nhds
              · have hzero : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2))
                    Filter.atTop (𝓝 0) := by
                  have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
                    (Filter.tendsto_add_atTop_nat 1)
                  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
                    one_add_one_eq_two] using h1
                have hsub : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt 3 - 1 / ((n : ℝ) + 2))
                    Filter.atTop (𝓝 (Real.sqrt 3 - 0)) := tendsto_const_nhds.sub hzero
                change Filter.Tendsto (fun n : ℕ ↦ Real.sqrt 3 - 1 / ((n : ℝ) + 2))
                  Filter.atTop (𝓝 (u 1))
                simpa only [sub_zero, heq_pos] using hsub
            refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
            have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
            have hle_half : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := by
              have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
              exact one_div_le_one_div_of_le zero_lt_two h2
            refine ⟨?_, ?_⟩
            · rw [hv0, hv1, zero_pow two_ne_zero, zero_add]
              have hle_sqrt : Real.sqrt 3 - 1 / ((n : ℝ) + 2) < Real.sqrt 3 := by linarith
              have hnn : 0 ≤ Real.sqrt 3 - 1 / ((n : ℝ) + 2) := by linarith
              have hsq : (Real.sqrt 3 - 1 / ((n : ℝ) + 2)) ^ 2 < (Real.sqrt 3) ^ 2 := by nlinarith
              rwa [Real.sq_sqrt (by norm_num)] at hsq
            · rw [hv1]; linarith
        · refine mem_iUnion.2 ⟨3, ?_⟩
          rw [hc3, flaggedCell_true]
          exact subset_closure (hJ3_sub ⟨u 1, hgt_pos, hu_eq.symm⟩)
  -- 2. Each parent flagged cell is UNSAT for `ex3DFormula`.
  have hunsat : ∀ j, IsUnsat ex3DFormula (by omega : 2 ≤ 3)
      (flaggedCell (closed j) (P j) (Fin.snoc (α := fun _ ↦ ℝ) s (s' j))) := by
    intro j
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · rw [hc0, flaggedCell_true, hK0_eq]
      rw [isUnsat_iff]
      intro u hu w hwu hholds
      have hw0 : w 0 = u 0 := by have h := congrFun hwu 0; rw [projCoords_apply] at h; exact h
      have hw1 : w 1 = u 1 := by have h := congrFun hwu 1; rw [projCoords_apply] at h; exact h
      have hK0_cl : closure K0 ⊆ {v : Fin 2 → ℝ | v 0 ^ 2 + v 1 ^ 2 ≤ 3 ∧ -(27 / 20 : ℝ) ≤ v 1} :=
        closure_minimal (fun v hv ↦ ⟨le_of_lt hv.1, le_of_lt hv.2⟩)
          ((isClosed_le (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
            continuous_const).inter (isClosed_le continuous_const (continuous_apply 1)))
      have hu_cl := hK0_cl hu
      simp only [ex3DFormula, Formula.holds_and, Formula.holds_atom, ex3Dc1, ex3Dc2, ex3Dc3,
        Constraint.holds_iff, ConstraintRel.holds_ge, ConstraintRel.holds_lt,
        ConstraintRel.holds_gt, evalRat_ex3DPoly1, evalRat_ex3DPoly2, evalRat_ex3DPoly3] at hholds
      rcases hholds with ⟨-, h2, h3⟩
      rw [hw0, hw1] at h2 h3
      linarith [hu_cl.2]
    · rw [hc1, flaggedCell_false]
      rw [isUnsat_iff]
      intro u hu w hwu hholds
      have hw0 : w 0 = u 0 := by have h := congrFun hwu 0; rw [projCoords_apply] at h; exact h
      have hw1 : w 1 = u 1 := by have h := congrFun hwu 1; rw [projCoords_apply] at h; exact h
      have hsc := mem_signClass.1
        (maxSignInvariantCell_subset_signClass (P 1 : Set _)
          (Fin.snoc (α := fun _ ↦ ℝ) s (s' 1)) hu)
        ex3Dq12 (by rw [hP1]; simp)
      have h0_pos : 0 < evalRat (Fin.snoc (α := fun _ ↦ ℝ) s (s' 1)) ex3Dq12 := by
        rw [hsnoc, evalRat_ex3Dq12, hv0, hv1]; norm_num [s']
      have hu_pos : 0 < evalRat u ex3Dq12 :=
        sign_eq_one_iff.1 (hsc.trans (sign_eq_one_iff.2 h0_pos))
      rw [evalRat_ex3Dq12] at hu_pos
      simp only [ex3DFormula, Formula.holds_and, Formula.holds_atom, ex3Dc1, ex3Dc2, ex3Dc3,
        Constraint.holds_iff, ConstraintRel.holds_ge, ConstraintRel.holds_lt,
        ConstraintRel.holds_gt, evalRat_ex3DPoly1, evalRat_ex3DPoly2, evalRat_ex3DPoly3] at hholds
      rcases hholds with ⟨h1, h2, -⟩
      rw [hw0, hw1] at h1 h2
      have hnn : 0 ≤ u 1 ^ 2 + u 0 ^ 2 := by positivity
      have hz2 : (u 1 ^ 2 + u 0 ^ 2) ^ 2 ≤ w 2 ^ 2 := by nlinarith
      linarith
    · rw [hc2, flaggedCell_true]
      refine isUnsat_closure_of_violates_strict_constraint (c := ⟨ex3Dp4, .lt⟩)
        ((Constraint.isStrict_iff _).2 ConstraintRel.isStrict_lt)
        (fun w hw ↦ ?_) fun u hu hholds ↦ ?_
      · simp only [ex3DFormula, Formula.holds_and, Formula.holds_atom, ex3Dc2,
          Constraint.holds_iff, ConstraintRel.holds_lt, evalRat_ex3DPoly2, evalRat_ex3Dp4] at hw ⊢
        have h2 := hw.2.1
        have hw0 : projCoords (by omega : 2 ≤ 3) w 0 = w 0 := by rw [projCoords_apply]; rfl
        have hw1 : projCoords (by omega : 2 ≤ 3) w 1 = w 1 := by rw [projCoords_apply]; rfl
        rw [hw0, hw1]
        nlinarith [sq_nonneg (w 2)]
      · have hsc := mem_signClass.1
          (maxSignInvariantCell_subset_signClass (P 2 : Set _)
            (Fin.snoc (α := fun _ ↦ ℝ) s (s' 2)) hu)
          ex3Dp4 (by rw [hP2]; simp)
        have h0_pos : 0 < evalRat (Fin.snoc (α := fun _ ↦ ℝ) s (s' 2)) ex3Dp4 := by
          rw [hsnoc, evalRat_ex3Dp4, hv0, hv1]; norm_num [s']
        have hu_pos : 0 < evalRat u ex3Dp4 :=
          sign_eq_one_iff.1 (hsc.trans (sign_eq_one_iff.2 h0_pos))
        simp only [Constraint.holds_iff, ConstraintRel.holds_lt] at hholds
        linarith
    · rw [hc3, flaggedCell_true]
      refine isUnsat_closure_of_violates_strict_constraint (c := ⟨ex3Dp4, .lt⟩)
        ((Constraint.isStrict_iff _).2 ConstraintRel.isStrict_lt)
        (fun w hw ↦ ?_) fun u hu hholds ↦ ?_
      · simp only [ex3DFormula, Formula.holds_and, Formula.holds_atom, ex3Dc2,
          Constraint.holds_iff, ConstraintRel.holds_lt, evalRat_ex3DPoly2, evalRat_ex3Dp4] at hw ⊢
        have h2 := hw.2.1
        have hw0 : projCoords (by omega : 2 ≤ 3) w 0 = w 0 := by rw [projCoords_apply]; rfl
        have hw1 : projCoords (by omega : 2 ≤ 3) w 1 = w 1 := by rw [projCoords_apply]; rfl
        rw [hw0, hw1]
        nlinarith [sq_nonneg (w 2)]
      · have hsc := mem_signClass.1
          (maxSignInvariantCell_subset_signClass (P 3 : Set _)
            (Fin.snoc (α := fun _ ↦ ℝ) s (s' 3)) hu)
          ex3Dp4 (by rw [hP3]; simp)
        have h0_pos : 0 < evalRat (Fin.snoc (α := fun _ ↦ ℝ) s (s' 3)) ex3Dp4 := by
          rw [hsnoc, evalRat_ex3Dp4, hv0, hv1]; norm_num [s']
        have hu_pos : 0 < evalRat u ex3Dp4 :=
          sign_eq_one_iff.1 (hsc.trans (sign_eq_one_iff.2 h0_pos))
        simp only [Constraint.holds_iff, ConstraintRel.holds_lt] at hholds
        linarith
  have hdec : decide (∀ j, closed j = true) = false := by
    refine decide_eq_false fun h ↦ ?_
    have h1 := h 1
    simp [hc1] at h1
  exact ⟨hcov, hunsat, hdec, isUnsat_flaggedCell_propagation_of_dim_le_one
    (by omega : 1 + 1 ≤ 3) (by omega : 1 ≤ 1) ex3DFormula P s s' closed hcov hunsat⟩

end Papers.arxiv_2306_16757
