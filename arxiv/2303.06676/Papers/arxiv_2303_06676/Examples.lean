module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Li, Shaowei Cai, "Local Search For
   SMT On Linear and Multilinear Real Arithmetic", arXiv:2303.06676,
   https://arxiv.org/abs/2303.06676. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06676.Algorithm

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Verified Paper Examples and Non-Vacuity Witnesses (`arXiv:2303.06676`)

Formalizes and verifies all four worked examples from Bohan Li and Shaowei Cai,
*Local Search For SMT On Linear and Multilinear Real Arithmetic* (`arXiv:2303.06676`,
`main.tex`), together with non-degenerate multilinear and
Algorithm 1 (`LS-real`) execution witnesses confirming joint satisfiability of all headline
theorem hypotheses.

## Main definitions

* `Papers.arxiv_2303_06676.ex1FLRA`, `ex1FMRA`: Example 1 (`main.tex:141-148`).
* `Papers.arxiv_2303_06676.ex2Clause`: Example 2 (`main.tex:226-228`).
* `Papers.arxiv_2303_06676.ex3Formula`: Example 3 (`main.tex:244-247`).
* `Papers.arxiv_2303_06676.ex4Formula`: Example 4 (`main.tex:297-308`).
* `Papers.arxiv_2303_06676.multilinearWitnessFormula`: genuine non-linear multilinear SMT(MRA)
  formula used for joint non-vacuity and Algorithm 1 solving witnesses.

## Main results

* `Papers.arxiv_2303_06676.example1_verified`: `ex1FLRA` is LRA (and MRA), while `ex1FMRA` is
  MRA and strictly non-linear (`main.tex:141-148`).
* `Papers.arxiv_2303_06676.example2_verified`: `SD_l`, `SD_c = (-∞, -2.5] ∪ [3.5, ∞)`,
  `UB = -2.5`, and `LB = 3.5` for Example 2 (`main.tex:226-228`).
* `Papers.arxiv_2303_06676.example3_verified`: equi-make intervals `(-∞, 3)`, `[3, 5)`,
  `[5, ∞)` with make values `0, 1, 2` for Example 3 (`main.tex:244-247`).
* `Papers.arxiv_2303_06676.example4_verified`: bounds `UB¹ = -2.5 < UB² = -1 < LB² = 2 <
  LB¹ = 3.5` and make values `2, 1, 0, 1, 2` across all five intervals of `IP(a)`
  (`main.tex:297-308`).
* `Papers.arxiv_2303_06676.multilinear_nonvacuity_and_lsReal_witness`: joint non-vacuity of
  `IsMRA ∧ ¬IsLRA ∧ IsRayFormula`, equi-make partition, tie-breaking Selection Rules, and
  Algorithm 1 (`lsRealMode`) returning a verified satisfying assignment.
-/

public section

namespace Papers.arxiv_2303_06676

/-! ### Example 1 (`main.tex:141-148`) -/

private noncomputable def vx {n : ℕ} (i : Fin n) : MvPolynomial (Fin n) ℚ :=
  MvPolynomial.X i

private noncomputable def cPoly {n : ℕ} (q : ℚ) : MvPolynomial (Fin n) ℚ :=
  MvPolynomial.C q

/-- Formula `F_LRA` from Example 1 (`main.tex:145`):
`(p₁ ∨ (x₁ + 2x₂ ≤ 2)) ∧ (p₂ ∨ (3x₃ + 4x₄ = 2) ∨ (-x₂ - x₃ < 3))`. -/
noncomputable def ex1FLRA : Formula (Fin 5) (Fin 2) :=
  [ [ .prop 0 true
    , .arith ⟨vx 0 + cPoly 2 * vx 1, .le, 2⟩ true ]
  , [ .prop 1 true
    , .arith ⟨cPoly 3 * vx 2 + cPoly 4 * vx 3, .eq, 2⟩ true
    , .arith ⟨-(vx 1) - vx 2, .lt, 3⟩ true ] ]

/-- Formula `F_MRA` from Example 1 (`main.tex:147`):
`(p₁ ∨ (x₁x₂ ≤ 2)) ∧ (p₂ ∨ (3x₃x₄ + 4x₄ = 2) ∨ (-x₂ - x₃ < 3))`. -/
noncomputable def ex1FMRA : Formula (Fin 5) (Fin 2) :=
  [ [ .prop 0 true
    , .arith ⟨vx 0 * vx 1, .le, 2⟩ true ]
  , [ .prop 1 true
    , .arith ⟨cPoly 3 * (vx 2 * vx 3) + cPoly 4 * vx 3, .eq, 2⟩ true
    , .arith ⟨-(vx 1) - vx 2, .lt, 3⟩ true ] ]

private theorem totalDegree_C_mul_X_le {n : ℕ} (q : ℚ) (i : Fin n) :
    (MvPolynomial.C q * MvPolynomial.X i).totalDegree ≤ 1 := by
  calc
    (MvPolynomial.C q * MvPolynomial.X i).totalDegree
      ≤ (MvPolynomial.C q : MvPolynomial (Fin n) ℚ).totalDegree +
        (MvPolynomial.X i : MvPolynomial (Fin n) ℚ).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ = 1 := by simp

private theorem degreeOf_X_mul_X_le {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Fin n) :
    ((MvPolynomial.X i : MvPolynomial (Fin n) ℚ) * MvPolynomial.X j).degreeOf x ≤ 1 := by
  have hle := MvPolynomial.degreeOf_mul_le x
    (MvPolynomial.X i : MvPolynomial (Fin n) ℚ) (MvPolynomial.X j)
  by_cases hxi : x = i
  · subst hxi
    have h1 : (MvPolynomial.X x : MvPolynomial (Fin n) ℚ).degreeOf x = 1 := by simp
    have h2 : (MvPolynomial.X j : MvPolynomial (Fin n) ℚ).degreeOf x = 0 := by
      rw [MvPolynomial.degreeOf_X]
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      exact hij
    omega
  · by_cases hxj : x = j
    · subst hxj
      have h1 : (MvPolynomial.X i : MvPolynomial (Fin n) ℚ).degreeOf x = 0 := by
        rw [MvPolynomial.degreeOf_X]
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        exact hxi
      have h2 : (MvPolynomial.X x : MvPolynomial (Fin n) ℚ).degreeOf x = 1 := by simp
      omega
    · have h1 : (MvPolynomial.X i : MvPolynomial (Fin n) ℚ).degreeOf x = 0 := by
        rw [MvPolynomial.degreeOf_X]
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        exact hxi
      have h2 : (MvPolynomial.X j : MvPolynomial (Fin n) ℚ).degreeOf x = 0 := by
        rw [MvPolynomial.degreeOf_X]
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        exact hxj
      omega

/-- Verification of Example 1 (`main.tex:141-148`): `F_LRA` is linear (hence multilinear),
whereas `F_MRA` is multilinear and strictly non-linear (`totalDegree(x₁ x₂) = 2`). -/
theorem example1_verified :
    ex1FLRA.IsLRA ∧ ex1FLRA.IsMRA ∧ ex1FMRA.IsMRA ∧ ¬ ex1FMRA.IsLRA := by
  have hLRA : ex1FLRA.IsLRA := by
    rw [Formula.isLRA_iff]
    intro c hc
    simp only [ex1FLRA, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [Clause.isLinear_iff]
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · simp
      · rw [Literal.isLinear_arith, Atom.isLinear_iff, isLinearPoly_iff]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · simp [vx]
        · exact totalDegree_C_mul_X_le 2 1
    · rw [Clause.isLinear_iff]
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · simp
      · rw [Literal.isLinear_arith, Atom.isLinear_iff, isLinearPoly_iff]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · exact totalDegree_C_mul_X_le 3 2
        · exact totalDegree_C_mul_X_le 4 3
      · rw [Literal.isLinear_arith, Atom.isLinear_iff, isLinearPoly_iff]
        rw [sub_eq_add_neg]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_neg]; simp [vx]
        · rw [MvPolynomial.totalDegree_neg]; simp [vx]
  have hMRA : ex1FMRA.IsMRA := by
    rw [Formula.isMRA_iff]
    intro c hc
    simp only [ex1FMRA, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [Clause.isMultilinear_iff]
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · simp
      · rw [Literal.isMultilinear_arith, Atom.isMultilinear_iff, isMultilinearPoly_iff]
        intro x
        exact degreeOf_X_mul_X_le (by decide) x
    · rw [Clause.isMultilinear_iff]
      intro l hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · simp
      · rw [Literal.isMultilinear_arith, Atom.isMultilinear_iff, isMultilinearPoly_iff]
        intro x
        refine le_trans (MvPolynomial.degreeOf_add_le x _ _) (max_le ?_ ?_)
        · exact le_trans (MvPolynomial.degreeOf_C_mul_le _ x 3)
            (degreeOf_X_mul_X_le (by decide) x)
        · exact le_trans (MvPolynomial.degreeOf_C_mul_le _ x 4)
            (le_trans (MvPolynomial.degreeOf_le_totalDegree _ x) (by simp [vx]))
      · rw [Literal.isMultilinear_arith, Atom.isMultilinear_iff, isMultilinearPoly_iff]
        intro x
        have hlin : IsLinearPoly (-(vx (n := 5) 1) - vx 2) := by
          rw [isLinearPoly_iff, sub_eq_add_neg]
          refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
          · rw [MvPolynomial.totalDegree_neg]; simp [vx]
          · rw [MvPolynomial.totalDegree_neg]; simp [vx]
        exact (isLinearPoly_imp_isMultilinearPoly hlin).degreeOf_le_one x
  have hnotLRA : ¬ ex1FMRA.IsLRA := by
    intro h
    have hc := (Formula.isLRA_iff.mp h) _ (List.mem_cons_self ..)
    have hl := (Clause.isLinear_iff.mp hc) _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [Literal.isLinear_arith, Atom.isLinear_iff, isLinearPoly_iff] at hl
    have hmon : vx (n := 5) 0 * vx 1 =
        MvPolynomial.monomial (Finsupp.single (0 : Fin 5) 1 + Finsupp.single (1 : Fin 5) 1)
          (1 : ℚ) := by
      simp [vx, MvPolynomial.X]
    rw [hmon, MvPolynomial.totalDegree_monomial _ (one_ne_zero)] at hl
    have hsum : ((Finsupp.single (0 : Fin 5) 1 + Finsupp.single (1 : Fin 5) 1).sum
        fun _ e ↦ e) = 2 := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      simp
    omega
  exact ⟨hLRA, Formula.isLRA_imp_isMRA hLRA, hMRA, hnotLRA⟩

/-! ### Examples 2 and 4 (`main.tex:226-228, 297-308`) -/

/-- Zero assignment on four real variables `(a, b, c, d)` (`main.tex:227, 298`). -/
def zeroAssign4 : Assignment (Fin 4) Empty where
  realVal := fun _ ↦ 0
  boolVal := Empty.elim

/-- First literal `a - b > 4` of Example 2 (`main.tex:227`). -/
noncomputable def ex2Lit1 : Literal (Fin 4) Empty :=
  .arith ⟨vx 0 - vx 1, .gt, 4⟩ true

/-- Second literal `2a - b ≥ 7` of Example 2 (`main.tex:227`). -/
noncomputable def ex2Lit2 : Literal (Fin 4) Empty :=
  .arith ⟨cPoly 2 * vx 0 - vx 1, .ge, 7⟩ true

/-- Third literal `2a - c ≤ -5` of Example 2 (`main.tex:227`). -/
noncomputable def ex2Lit3 : Literal (Fin 4) Empty :=
  .arith ⟨cPoly 2 * vx 0 - vx 2, .le, -5⟩ true

/-- Clause `c₁ = (a - b > 4) ∨ (2a - b ≥ 7) ∨ (2a - c ≤ -5)` from Examples 2 and 4
(`main.tex:227, 298`). -/
noncomputable def ex2Clause : Clause (Fin 4) Empty :=
  [ex2Lit1, ex2Lit2, ex2Lit3]

/-- Second clause `c₂ = (a - c ≥ 2) ∨ (a - d ≤ -1)` from Example 4 (`main.tex:298`). -/
noncomputable def ex4Clause2 : Clause (Fin 4) Empty :=
  [ .arith ⟨vx 0 - vx 2, .ge, 2⟩ true
  , .arith ⟨vx 0 - vx 3, .le, -1⟩ true ]

/-- Formula `F = c₁ ∧ c₂` from Example 4 (`main.tex:298`). -/
noncomputable def ex4Formula : Formula (Fin 4) Empty :=
  [ex2Clause, ex4Clause2]

/-- Verification of Example 2 (`main.tex:226-228`): literal satisfying domains `(4, ∞)`,
`[3.5, ∞)`, `(-∞, -2.5]`, clause satisfying domain `(-∞, -2.5] ∪ [3.5, ∞)`, and exact bounds
`UB(a, c) = -2.5`, `LB(a, c) = 3.5`. -/
theorem example2_verified :
    litSatDomain zeroAssign4 0 ex2Lit1 = Set.Ioi 4 ∧
      litSatDomain zeroAssign4 0 ex2Lit2 = Set.Ici (7 / 2) ∧
      litSatDomain zeroAssign4 0 ex2Lit3 = Set.Iic (-5 / 2) ∧
      clauseSatDomain zeroAssign4 0 ex2Clause = Set.Iic (-5 / 2) ∪ Set.Ici (7 / 2) ∧
      clauseUB zeroAssign4 0 ex2Clause = some ⟨-5 / 2, .zero⟩ ∧
      clauseLB zeroAssign4 0 ex2Clause = some ⟨7 / 2, .zero⟩ := by
  have hd1 : litSatDomain zeroAssign4 0 ex2Lit1 = Set.Ioi 4 := by
    ext v
    simp [ex2Lit1, vx, zeroAssign4, mem_litSatDomain_iff, Atom.holds_iff]
  have hd2 : litSatDomain zeroAssign4 0 ex2Lit2 = Set.Ici (7 / 2) := by
    ext v
    simp only [ex2Lit2, vx, cPoly, zeroAssign4, mem_litSatDomain_iff, Literal.holds_arith_true,
      Atom.holds_iff, evalReal_sub, evalReal_mul, evalReal_C, evalReal_X,
      Assignment.updateReal_realVal_self,
      Assignment.updateReal_realVal_ne _ (by decide : (1 : Fin 4) ≠ 0),
      RelOp.eval_ge, Set.mem_Ici]
    norm_num
    constructor <;> intro h <;> linarith
  have hd3 : litSatDomain zeroAssign4 0 ex2Lit3 = Set.Iic (-5 / 2) := by
    ext v
    simp only [ex2Lit3, vx, cPoly, zeroAssign4, mem_litSatDomain_iff, Literal.holds_arith_true,
      Atom.holds_iff, evalReal_sub, evalReal_mul, evalReal_C, evalReal_X,
      Assignment.updateReal_realVal_self,
      Assignment.updateReal_realVal_ne _ (by decide : (2 : Fin 4) ≠ 0),
      RelOp.eval_le, Set.mem_Iic]
    norm_num
    constructor <;> intro h <;> linarith
  have hdc : clauseSatDomain zeroAssign4 0 ex2Clause = Set.Iic (-5 / 2) ∪ Set.Ici (7 / 2) := by
    ext v
    simp only [ex2Clause, mem_clauseSatDomain_iff, Clause.holds_cons, Clause.holds_nil, or_false,
      ← mem_litSatDomain_iff, hd1, hd2, hd3, Set.mem_union, Set.mem_Ioi, Set.mem_Ici, Set.mem_Iic]
    constructor
    · rintro (h | h | h)
      · right; linarith
      · right; exact h
      · left; exact h
    · rintro (h | h)
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  have hs1 : polySlope (vx (n := 4) 0 - vx 1) 0 zeroAssign4.realVal = 1 := by
    rw [polySlope_eq]
    simp [vx, zeroAssign4]
  have hs2 : polySlope (cPoly 2 * vx (n := 4) 0 - vx 1) 0 zeroAssign4.realVal = 2 := by
    rw [polySlope_eq]
    simp [vx, cPoly, zeroAssign4]
  have hs3 : polySlope (cPoly 2 * vx (n := 4) 0 - vx 2) 0 zeroAssign4.realVal = 2 := by
    rw [polySlope_eq]
    simp [vx, cPoly, zeroAssign4]
  have ht1 : atomThreshold ⟨vx 0 - vx 1, .gt, 4⟩ 0 zeroAssign4.realVal = 4 := by
    rw [atomThreshold_eq, polyIntercept_eq, hs1]
    simp [vx, zeroAssign4]
  have ht2 : atomThreshold ⟨cPoly 2 * vx 0 - vx 1, .ge, 7⟩ 0 zeroAssign4.realVal = 7 / 2 := by
    rw [atomThreshold_eq, polyIntercept_eq, hs2]
    simp [vx, cPoly, zeroAssign4]
  have ht3 : atomThreshold ⟨cPoly 2 * vx 0 - vx 2, .le, -5⟩ 0 zeroAssign4.realVal = -5 / 2 := by
    rw [atomThreshold_eq, polyIntercept_eq, hs3]
    simp [vx, cPoly, zeroAssign4]
  have hub : clauseUB zeroAssign4 0 ex2Clause = some ⟨-5 / 2, .zero⟩ := by
    simp only [ex2Clause, ex2Lit1, ex2Lit2, ex2Lit3, clauseUB_cons, clauseUB_nil]
    rw [litUB_arith_gt_of_pos rfl (by rw [hs1]; norm_num),
      litUB_arith_ge_of_pos rfl (by rw [hs2]; norm_num),
      litUB_arith_le_of_pos rfl (by rw [hs3]; norm_num), ht3]
    simp
  have hlb : clauseLB zeroAssign4 0 ex2Clause = some ⟨7 / 2, .zero⟩ := by
    simp only [ex2Clause, ex2Lit1, ex2Lit2, ex2Lit3, clauseLB_cons, clauseLB_nil]
    rw [litLB_arith_gt_of_pos rfl (by rw [hs1]; norm_num),
      litLB_arith_ge_of_pos rfl (by rw [hs2]; norm_num),
      litLB_arith_le_of_pos rfl (by rw [hs3]; norm_num), ht1, ht2]
    simp only [mergeLB_none_right, mergeLB_some, Option.some.injEq]
    refine min_eq_right (le_of_lt ?_)
    rw [InfBound.lt_iff]
    left
    norm_num
  exact ⟨hd1, hd2, hd3, hdc, hub, hlb⟩

/-! ### Example 3 (`main.tex:244-247`) -/

/-- Formula `F = (a ≥ 3) ∧ (a ≥ 5)` realizing Example 3 (`main.tex:244-247`). -/
noncomputable def ex3Formula : Formula Unit Empty :=
  [ [.arith ⟨MvPolynomial.X (), .ge, 3⟩ true]
  , [.arith ⟨MvPolynomial.X (), .ge, 5⟩ true] ]

/-- Zero assignment on a single variable `a` for Example 3 (`main.tex:245`). -/
def zeroAssign1 : Assignment Unit Empty where
  realVal := fun _ ↦ 0
  boolVal := Empty.elim

/-- Verification of Example 3 (`main.tex:244-247`): `make` equals `0` on `(-∞, 3)`, `1` on
`[3, 5)`, and `2` on `[5, ∞)`. -/
theorem example3_verified :
    (∀ v < 3, make ex3Formula zeroAssign1 ⟨(), v⟩ = 0) ∧
      (∀ v, 3 ≤ v → v < 5 → make ex3Formula zeroAssign1 ⟨(), v⟩ = 1) ∧
      (∀ v, 5 ≤ v → make ex3Formula zeroAssign1 ⟨(), v⟩ = 2) := by
  have hf1 : ¬ Clause.Holds zeroAssign1 [.arith ⟨MvPolynomial.X (), .ge, 3⟩ true] := by
    simp [zeroAssign1, Clause.holds_iff, Atom.holds_iff]
  have hf2 : ¬ Clause.Holds zeroAssign1 [.arith ⟨MvPolynomial.X (), .ge, 5⟩ true] := by
    simp [zeroAssign1, Clause.holds_iff, Atom.holds_iff]
  have hs1 : ∀ v : ℝ,
      Clause.Holds (applyRealOp zeroAssign1 ⟨(), v⟩) [.arith ⟨MvPolynomial.X (), .ge, 3⟩ true] ↔
        3 ≤ v := by
    intro v
    rw [applyRealOp_eq]
    simp [Clause.holds_iff, Atom.holds_iff]
  have hs2 : ∀ v : ℝ,
      Clause.Holds (applyRealOp zeroAssign1 ⟨(), v⟩) [.arith ⟨MvPolynomial.X (), .ge, 5⟩ true] ↔
        5 ≤ v := by
    intro v
    rw [applyRealOp_eq]
    simp [Clause.holds_iff, Atom.holds_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    unfold ex3Formula
    rw [make_cons_of_not_made (fun h ↦ by linarith [(hs1 v).mp h.2]),
      make_singleton_eq_zero (fun h ↦ by linarith [(hs2 v).mp h])]
  · intro v hv1 hv2
    unfold ex3Formula
    rw [make_cons_of_made hf1 ((hs1 v).mpr hv1),
      make_singleton_eq_zero (fun h ↦ by linarith [(hs2 v).mp h])]
  · intro v hv
    unfold ex3Formula
    rw [make_cons_of_made hf1 ((hs1 v).mpr (by linarith)),
      make_singleton_eq_one hf2 ((hs2 v).mpr hv)]

/-! ### Example 4 (`main.tex:297-308`) -/

/-- Verification of Example 4 (`main.tex:297-308`): exact bounds `UB(a, c₁) = -2.5`,
`UB(a, c₂) = -1`, `LB(a, c₂) = 2`, `LB(a, c₁) = 3.5`, and make values `2, 1, 0, 1, 2` on the
five intervals `(-∞, -2.5]`, `(-2.5, -1]`, `(-1, 2)`, `[2, 3.5)`, `[3.5, ∞)`. -/
theorem example4_verified :
    clauseUB zeroAssign4 0 ex2Clause = some ⟨-5 / 2, .zero⟩ ∧
      clauseLB zeroAssign4 0 ex2Clause = some ⟨7 / 2, .zero⟩ ∧
      clauseUB zeroAssign4 0 ex4Clause2 = some ⟨-1, .zero⟩ ∧
      clauseLB zeroAssign4 0 ex4Clause2 = some ⟨2, .zero⟩ ∧
      (∀ v ≤ -5 / 2, make ex4Formula zeroAssign4 ⟨0, v⟩ = 2) ∧
      (∀ v, -5 / 2 < v → v ≤ -1 → make ex4Formula zeroAssign4 ⟨0, v⟩ = 1) ∧
      (∀ v, -1 < v → v < 2 → make ex4Formula zeroAssign4 ⟨0, v⟩ = 0) ∧
      (∀ v, 2 ≤ v → v < 7 / 2 → make ex4Formula zeroAssign4 ⟨0, v⟩ = 1) ∧
      (∀ v, 7 / 2 ≤ v → make ex4Formula zeroAssign4 ⟨0, v⟩ = 2) := by
  have hex2 := example2_verified
  have hc1_dom := hex2.2.2.2.1
  have hs1 : polySlope (vx (n := 4) 0 - vx 2) 0 zeroAssign4.realVal = 1 := by
    rw [polySlope_eq]
    simp [vx, zeroAssign4]
  have hs2 : polySlope (vx (n := 4) 0 - vx 3) 0 zeroAssign4.realVal = 1 := by
    rw [polySlope_eq]
    simp [vx, zeroAssign4]
  have ht1 : atomThreshold ⟨vx 0 - vx 2, .ge, 2⟩ 0 zeroAssign4.realVal = 2 := by
    rw [atomThreshold_eq, polyIntercept_eq, hs1]
    simp [vx, zeroAssign4]
  have ht2 : atomThreshold ⟨vx 0 - vx 3, .le, -1⟩ 0 zeroAssign4.realVal = -1 := by
    rw [atomThreshold_eq, polyIntercept_eq, hs2]
    simp [vx, zeroAssign4]
  have hub2 : clauseUB zeroAssign4 0 ex4Clause2 = some ⟨-1, .zero⟩ := by
    simp only [ex4Clause2, clauseUB_cons, clauseUB_nil]
    rw [litUB_arith_ge_of_pos rfl (by rw [hs1]; norm_num),
      litUB_arith_le_of_pos rfl (by rw [hs2]; norm_num), ht2]
    simp
  have hlb2 : clauseLB zeroAssign4 0 ex4Clause2 = some ⟨2, .zero⟩ := by
    simp only [ex4Clause2, clauseLB_cons, clauseLB_nil]
    rw [litLB_arith_ge_of_pos rfl (by rw [hs1]; norm_num),
      litLB_arith_le_of_pos rfl (by rw [hs2]; norm_num), ht1]
    simp
  have hc1_iff : ∀ v : ℝ,
      ex2Clause.Holds (applyRealOp zeroAssign4 ⟨0, v⟩) ↔ v ≤ -5 / 2 ∨ 7 / 2 ≤ v := by
    intro v
    rw [applyRealOp_eq, ← mem_clauseSatDomain_iff, hc1_dom]
    simp
  have hc2_iff : ∀ v : ℝ,
      ex4Clause2.Holds (applyRealOp zeroAssign4 ⟨0, v⟩) ↔ v ≤ -1 ∨ 2 ≤ v := by
    intro v
    rw [applyRealOp_eq]
    simp only [ex4Clause2, Clause.holds_cons, Clause.holds_nil, or_false, Literal.holds_arith_true,
      Atom.holds_iff, vx, zeroAssign4, evalReal_sub, evalReal_X,
      Assignment.updateReal_realVal_self,
      Assignment.updateReal_realVal_ne _ (by decide : (2 : Fin 4) ≠ 0),
      Assignment.updateReal_realVal_ne _ (by decide : (3 : Fin 4) ≠ 0),
      RelOp.eval_ge, RelOp.eval_le]
    norm_num
    tauto
  have hf1 : ¬ ex2Clause.Holds zeroAssign4 := by
    intro h
    have h0 : ex2Clause.Holds (applyRealOp zeroAssign4 ⟨0, 0⟩) := by
      rw [applyRealOp_eq]
      change ex2Clause.Holds (zeroAssign4.updateReal 0 (zeroAssign4.realVal 0))
      rwa [Assignment.updateReal_self]
    rcases (hc1_iff 0).mp h0 with hle | hge <;> linarith
  have hf2 : ¬ ex4Clause2.Holds zeroAssign4 := by
    intro h
    have h0 : ex4Clause2.Holds (applyRealOp zeroAssign4 ⟨0, 0⟩) := by
      rw [applyRealOp_eq]
      change ex4Clause2.Holds (zeroAssign4.updateReal 0 (zeroAssign4.realVal 0))
      rwa [Assignment.updateReal_self]
    rcases (hc2_iff 0).mp h0 with hle | hge <;> linarith
  refine ⟨hex2.2.2.2.2.1, hex2.2.2.2.2.2, hub2, hlb2, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    unfold ex4Formula
    rw [make_cons_of_made hf1 ((hc1_iff v).mpr (Or.inl hv)),
      make_singleton_eq_one hf2 ((hc2_iff v).mpr (Or.inl (by linarith)))]
  · intro v hv1 hv2
    unfold ex4Formula
    rw [make_cons_of_not_made (fun h ↦ by rcases (hc1_iff v).mp h.2 with h1 | h2 <;> linarith),
      make_singleton_eq_one hf2 ((hc2_iff v).mpr (Or.inl hv2))]
  · intro v hv1 hv2
    unfold ex4Formula
    rw [make_cons_of_not_made (fun h ↦ by rcases (hc1_iff v).mp h.2 with h1 | h2 <;> linarith),
      make_singleton_eq_zero (fun h ↦ by rcases (hc2_iff v).mp h with h1 | h2 <;> linarith)]
  · intro v hv1 hv2
    unfold ex4Formula
    rw [make_cons_of_not_made (fun h ↦ by rcases (hc1_iff v).mp h.2 with h1 | h2 <;> linarith),
      make_singleton_eq_one hf2 ((hc2_iff v).mpr (Or.inr hv1))]
  · intro v hv
    unfold ex4Formula
    rw [make_cons_of_made hf1 ((hc1_iff v).mpr (Or.inr hv)),
      make_singleton_eq_one hf2 ((hc2_iff v).mpr (Or.inr (by linarith)))]

/-! ### Non-Degenerate Multilinear Witness, Tie-Breaking, and Algorithm 1 Execution -/

/-- Genuine non-linear multilinear SMT(MRA) formula `F = (x₀ x₁ ≥ 6) ∧ (x₀ x₁ - x₁ ≥ 4)`
with no positive equalities, serving as an intended-domain witness for all headline theorems. -/
noncomputable def multilinearWitnessFormula : Formula (Fin 2) Empty :=
  [ [.arith ⟨vx 0 * vx 1, .ge, 6⟩ true]
  , [.arith ⟨vx 0 * vx 1 - vx 1, .ge, 4⟩ true] ]

/-- Initial assignment `α₀ = (x₀ = 0, x₁ = 2)` falsifying both clauses of
`multilinearWitnessFormula`. -/
def multilinearInitAssign : Assignment (Fin 2) Empty where
  realVal := fun i ↦ if i = 0 then 0 else 2
  boolVal := Empty.elim

/-- Joint non-vacuity and end-to-end execution witness on the non-linear multilinear formula
`F = (x₀ x₁ ≥ 6) ∧ (x₀ x₁ - x₁ ≥ 4)`:
1. `F` is `IsMRA`, `IsRayFormula`, and strictly non-linear (`¬ F.IsLRA`).
2. `F` is falsified at `α₀ = (0, 2)` (`unweightedCost = 2`), and at `x₀ = 3` (the threshold
   candidate `LB¹ = 3` in the positive-make interval `[3, ∞)`) `make = 2` and `F` is satisfied.
3. Under Selection Rules (`PreferOp`), `op(x₀, 3)` is preferred over the equal-score fractional
   operation `op(x₀, 7/2)` (`den 3 = 1 < 2 = den (7/2)`) and over `op(x₀, 4)` (`|3| < |4|`).
4. Algorithm 1 (`lsRealMode`) on unit weights solves `F` in one step and returns a verified
   solution `α*` satisfying `F.Holds α*`. -/
theorem multilinear_nonvacuity_and_lsReal_witness :
    multilinearWitnessFormula.IsMRA ∧
      ¬ multilinearWitnessFormula.IsLRA ∧
      multilinearWitnessFormula.IsRayFormula ∧
      ¬ multilinearWitnessFormula.Holds multilinearInitAssign ∧
      make multilinearWitnessFormula multilinearInitAssign ⟨0, 3⟩ = 2 ∧
      PreferOp multilinearWitnessFormula (fun _ ↦ 1) multilinearInitAssign ⟨0, 3⟩ ⟨0, 7 / 2⟩ ∧
      PreferOp multilinearWitnessFormula (fun _ ↦ 1) multilinearInitAssign ⟨0, 3⟩ ⟨0, 4⟩ ∧
      ∃ αStar,
        lsRealMode multilinearWitnessFormula 2 3
            (fun _ _ ↦ ([⟨0, 7 / 2⟩, ⟨0, 4⟩, ⟨0, 3⟩], false, [⟨0, 3⟩]))
            multilinearInitAssign (fun _ ↦ 1) = some αStar ∧
          multilinearWitnessFormula.Holds αStar := by
  set F := multilinearWitnessFormula
  set α₀ := multilinearInitAssign
  have hMRA : F.IsMRA := by
    rw [Formula.isMRA_iff]
    intro c hc
    simp only [F, multilinearWitnessFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [Clause.isMultilinear_iff]
      intro l hl
      simp only [List.mem_singleton] at hl
      subst hl
      rw [Literal.isMultilinear_arith, Atom.isMultilinear_iff, isMultilinearPoly_iff]
      intro x
      exact degreeOf_X_mul_X_le (by decide) x
    · rw [Clause.isMultilinear_iff]
      intro l hl
      simp only [List.mem_singleton] at hl
      subst hl
      rw [Literal.isMultilinear_arith, Atom.isMultilinear_iff, isMultilinearPoly_iff]
      intro x
      rw [sub_eq_add_neg]
      refine le_trans (MvPolynomial.degreeOf_add_le x _ _) (max_le ?_ ?_)
      · exact degreeOf_X_mul_X_le (by decide) x
      · rw [MvPolynomial.degreeOf_neg]
        exact le_trans (MvPolynomial.degreeOf_le_totalDegree _ x) (by simp [vx])
  have hnotLRA : ¬ F.IsLRA := by
    intro h
    have hc := (Formula.isLRA_iff.mp h) _ (List.mem_cons_self ..)
    have hl := (Clause.isLinear_iff.mp hc) _ (List.mem_cons_self ..)
    rw [Literal.isLinear_arith, Atom.isLinear_iff, isLinearPoly_iff] at hl
    have hmon : vx (n := 2) 0 * vx 1 =
        MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1)
          (1 : ℚ) := by
      simp [vx, MvPolynomial.X]
    rw [hmon, MvPolynomial.totalDegree_monomial _ (one_ne_zero)] at hl
    have hsum : ((Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1).sum
        fun _ e ↦ e) = 2 := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
      simp
    omega
  have hRay : F.IsRayFormula := by
    rw [Formula.isRayFormula_iff]
    intro c hc
    simp only [F, multilinearWitnessFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;>
      · rw [Clause.isRayClause_iff]
        intro l hl
        simp only [List.mem_singleton] at hl
        subst hl
        rw [Literal.isRayLiteral_arith_true, Atom.isInequality_iff]
        decide
  have hf1 : ¬ Clause.Holds α₀ [.arith ⟨vx 0 * vx 1, .ge, 6⟩ true] := by
    simp [α₀, multilinearInitAssign, vx, Clause.holds_iff, Atom.holds_iff]
  have hf2 : ¬ Clause.Holds α₀ [.arith ⟨vx 0 * vx 1 - vx 1, .ge, 4⟩ true] := by
    simp [α₀, multilinearInitAssign, vx, Clause.holds_iff, Atom.holds_iff]
    norm_num
  have hunsat : ¬ F.Holds α₀ := fun h ↦
    hf1 ((Formula.holds_iff α₀ F).mp h _ (List.mem_cons_self ..))
  have hsat_ge3 : ∀ v : ℝ, 3 ≤ v → F.Holds (α₀.updateReal 0 v) := by
    intro v hv
    rw [Formula.holds_iff]
    intro c hc
    simp only [F, multilinearWitnessFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · simp only [Clause.holds_iff, List.mem_singleton, exists_eq_left, Literal.holds_arith_true,
        Atom.holds_iff, vx, evalReal_mul, evalReal_X, Assignment.updateReal_realVal_self,
        Assignment.updateReal_realVal_ne _ (by decide : (1 : Fin 2) ≠ 0), α₀,
        multilinearInitAssign, RelOp.eval_ge]
      norm_num
      linarith
    · simp only [Clause.holds_iff, List.mem_singleton, exists_eq_left, Literal.holds_arith_true,
        Atom.holds_iff, vx, evalReal_sub, evalReal_mul, evalReal_X,
        Assignment.updateReal_realVal_self,
        Assignment.updateReal_realVal_ne _ (by decide : (1 : Fin 2) ≠ 0), α₀,
        multilinearInitAssign, RelOp.eval_ge]
      norm_num
      linarith
  have hmake3 : make F α₀ ⟨0, 3⟩ = 2 := by
    have hsat3 := hsat_ge3 3 le_rfl
    have hc1 : Clause.Holds (applyRealOp α₀ ⟨0, 3⟩) [.arith ⟨vx 0 * vx 1, .ge, 6⟩ true] := by
      rw [applyRealOp_eq]
      exact (Formula.holds_iff _ F).mp hsat3 _ (List.mem_cons_self ..)
    have hc2 : Clause.Holds (applyRealOp α₀ ⟨0, 3⟩)
        [.arith ⟨vx 0 * vx 1 - vx 1, .ge, 4⟩ true] := by
      rw [applyRealOp_eq]
      exact (Formula.holds_iff _ F).mp hsat3 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    change make multilinearWitnessFormula α₀ ⟨0, 3⟩ = 2
    unfold multilinearWitnessFormula
    rw [make_cons_of_made hf1 hc1, make_singleton_eq_one hf2 hc2]
  have hvalid : ValidWeights F (fun _ ↦ 1) := validWeights_iff.mpr fun _ ↦ le_rfl
  have hscore_eq : ∀ q : ℚ, (3 : ℝ) ≤ (q : ℝ) →
      score F (fun _ ↦ 1) α₀ (RatRealOp.mk 0 q).toRealOp =
        (weightedCost F (fun _ ↦ 1) α₀ : ℤ) := by
    intro q hq
    have hzero : weightedCost F (fun _ ↦ 1) (applyRealOp α₀ (RatRealOp.mk 0 q).toRealOp) = 0 := by
      rw [weightedCost_eq_zero_iff hvalid, applyRealOp_eq,
        RatRealOp.toRealOp_var, RatRealOp.toRealOp_val]
      exact hsat_ge3 (q : ℝ) hq
    rw [score_eq_sub, hzero]
    omega
  have hpref1 : PreferOp F (fun _ ↦ 1) α₀ ⟨0, 3⟩ ⟨0, 7 / 2⟩ := by
    rw [preferOp_iff]
    right
    refine ⟨?_, Or.inl ?_⟩
    · rw [hscore_eq 3 (by norm_num), hscore_eq (7 / 2) (by norm_num)]
    · have h72 : (7 / 2 : ℚ) = mkRat 7 2 := by norm_num [mkRat]
      have hden : (7 / 2 : ℚ).den = 2 := by rw [h72]; decide
      simp [hden]
  have hpref2 : PreferOp F (fun _ ↦ 1) α₀ ⟨0, 3⟩ ⟨0, 4⟩ := by
    rw [preferOp_iff]
    right
    refine ⟨?_, Or.inr ⟨by norm_num, by norm_num⟩⟩
    rw [hscore_eq 3 (by norm_num), hscore_eq 4 (by norm_num)]
  have hcost0_pos : 0 < weightedCost F (fun _ ↦ 1) α₀ := by
    by_contra h0
    have hz : weightedCost F (fun _ ↦ 1) α₀ = 0 := by omega
    exact hunsat ((weightedCost_eq_zero_iff hvalid α₀).mp hz)
  have hdec3 : IsDecreasing F (fun _ ↦ 1) α₀ (RatRealOp.mk 0 3).toRealOp := by
    rw [isDecreasing_iff_score_pos, hscore_eq 3 (by norm_num)]
    omega
  have hls : ∃ αStar,
      lsRealMode F 2 3 (fun _ _ ↦ ([⟨0, 7 / 2⟩, ⟨0, 4⟩, ⟨0, 3⟩], false, [⟨0, 3⟩]))
          α₀ (fun _ ↦ 1) = some αStar ∧ F.Holds αStar := by
    set st₀ : LSRealState (Fin 2) Empty F := ⟨α₀, fun _ ↦ 1, 0, unweightedCost F α₀⟩
    obtain ⟨opStar, hopStar_mem, _, hassign_eq, _, _⟩ :=
      lsRealStep_decreasing_cost_lt (st := st₀) false [⟨0, 3⟩]
        ⟨⟨0, 3⟩, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), hdec3⟩
    have hsat_star :
        F.Holds (lsRealStep F [⟨0, 7 / 2⟩, ⟨0, 4⟩, ⟨0, 3⟩] false [⟨0, 3⟩] st₀).1.assign := by
      rw [hassign_eq, applyRealOp_eq, RatRealOp.toRealOp_var, RatRealOp.toRealOp_val]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hopStar_mem
      rcases hopStar_mem with rfl | rfl | rfl
      · exact hsat_ge3 _ (by norm_num)
      · exact hsat_ge3 _ (by norm_num)
      · exact hsat_ge3 _ (by norm_num)
    refine ⟨(lsRealStep F [⟨0, 7 / 2⟩, ⟨0, 4⟩, ⟨0, 3⟩] false [⟨0, 3⟩] st₀).1.assign, ?_,
      hsat_star⟩
    exact lsRealMode_eq_some_of_one_step (by decide) (by decide) hunsat hsat_star
  exact ⟨hMRA, hnotLRA, hRay, hunsat, hmake3, hpref1, hpref2, hls⟩

end Papers.arxiv_2303_06676
