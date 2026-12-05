module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasper Nalbach, Valentin Promies, Erika
   Ábrahám, Paul Kobialka, "FMplex: A Novel Method for Solving Linear Real Arithmetic Problems",
   arXiv:2310.00995, https://arxiv.org/abs/2310.00995, DOI: https://doi.org/10.4204/EPTCS.390.2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00995.Defs
public import Papers.arxiv_2310_00995.VarElim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Redundancy Pruning (Theorem 8): Counterexamples, Sharp Repairs, and Example 3

Formalizes Theorem 8 (`thm:redundancies`, `main.tex:726-736`) and Example 3 (`main.tex:738-747`)
of *FMplex: A Novel Method for Solving Linear Real Arithmetic Problems* (`arXiv:2310.00995`).

## Formalization Note on Theorem 8 (`main.tex:726-729`)

As stated literally in `main.tex:728`, Theorem 8 asserts that if `P_{j,i}(A x ≤ b)` is
unsatisfiable then `P_{j,i'}(A x ≤ b) ∧ (a_i x = b_i)` is unsatisfiable. Because `P_{j,i'}`
eliminates variable `x_j` while `a_i x = b_i` still depends on `x_j` (with `a_{i,j} ≠ 0`), any
solution of `P_{j,i'}` can be updated at coordinate `x_j` to satisfy `a_i x = b_i`. Both
`redundancies_literal_counterexample` (a minimal 3×1 system) and
`redundancies_example3_counterexample` (the paper's own Example 3) witness this discrepancy under
all standing hypotheses.

## Main results

- `redundancies_literal_counterexample`, `redundancies_example3_counterexample`: public disproofs
  of the literal statement in `main.tex:728`.
- `redundancies_projected`: sharp repair setting the projected row corresponding to `i` inside
  `P_{j,i'}(A x ≤ b)` to equality (matching `main.tex:731-732` and Example 3, `main.tex:745`).
- `redundancies_with_pivot`: equivalent sharp repair conjoining the pivot equality
  `a_{i'} x = b_{i'}`.
- `redundancies_nonbasis_pruning`: downstream non-basis monotonicity used by Algorithm 1b.
- `example3_nonbasis_15_unsat`: verification of Example 3 (`main.tex:738-747`).
-/

public section

namespace Papers.arxiv_2310_00995

open Matrix

/-- Minimal 3×1 system (`-x₁ ≤ 0, -x₁ ≤ -1, x₁ ≤ 2`) demonstrating that the literal statement of
Theorem 8 (`main.tex:726-729`) fails because `P_{j,i'}(A x ≤ b)` eliminates `x_j` while
`a_i x = b_i` retains `x_j`. -/
def redundanciesCounterMat : Matrix (Fin 3) (Fin 1) ℚ :=
  Matrix.of fun i _ => match i.1 with
    | 0 => -1
    | 1 => -1
    | 2 => 1
    | _ => 0

/-- Right-hand side `(0, -1, 2)^T` for the minimal counterexample to literal Theorem 8. -/
def redundanciesCounterRhs : Fin 3 → ℚ :=
  fun i => match i.1 with
    | 0 => 0
    | 1 => -1
    | 2 => 2
    | _ => 0

/-- Public disproof of the literal statement of Theorem 8 (`thm:redundancies`, `main.tex:726-729`):
under all standing and local hypotheses (`m = 3 > 0`, `n = 1 > 0`, `I_0^-(A) ≠ ∅`, `I_0^+(A) ≠ ∅`,
`a_{0,0} ≠ 0`, `a_{1,0} ≠ 0`, `0 ≠ 1`), `P_{0,0}(A x ≤ b)` is unsatisfiable, yet
`P_{0,1}(A x ≤ b) ∧ (a_0 x = b_0)` is satisfiable (by `x_1 = 0`). -/
theorem redundancies_literal_counterexample :
    (lowerBounds redundanciesCounterMat 0).Nonempty ∧
    (upperBounds redundanciesCounterMat 0).Nonempty ∧
    redundanciesCounterMat 0 0 ≠ 0 ∧
    redundanciesCounterMat 1 0 ≠ 0 ∧
    ¬ IsSatisfiable (restrictedProj redundanciesCounterMat redundanciesCounterRhs 0 0).mat
      (restrictedProj redundanciesCounterMat redundanciesCounterRhs 0 0).rhs ∧
    ∃ α : Fin 1 → ℝ,
      SatisfiesReal (restrictedProj redundanciesCounterMat redundanciesCounterRhs 0 1).mat
        (restrictedProj redundanciesCounterMat redundanciesCounterRhs 0 1).rhs α ∧
      evalMat redundanciesCounterMat α 0 = evalRhs redundanciesCounterRhs 0 := by
  refine ⟨⟨0, by rw [mem_lowerBounds]; decide⟩, ⟨2, by rw [mem_upperBounds]; decide⟩,
    by decide, by decide, ?_, ?_⟩
  · intro hsat
    obtain ⟨α, hα⟩ := isSatisfiable_iff.mp hsat
    rw [satisfiesReal_restrictedProj,
      restrictedProj_satisfies_iff (by decide : redundanciesCounterMat 0 0 ≠ 0)] at hα
    obtain ⟨r, hsatr, htight⟩ := hα
    have hsatr' := satisfiesReal_iff.mp hsatr
    have h0 : -r = 0 := by
      simpa [evalMat_apply, redundanciesCounterMat, redundanciesCounterRhs] using htight
    have h1 : -r ≤ -1 := by
      simpa [evalMat_apply, redundanciesCounterMat, redundanciesCounterRhs] using hsatr' 1
    linarith
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · rw [satisfiesReal_restrictedProj,
        restrictedProj_satisfies_iff (by decide : redundanciesCounterMat 1 0 ≠ 0)]
      refine ⟨1, satisfiesReal_iff.mpr fun t => ?_, ?_⟩
      · fin_cases t <;>
          simp [evalMat_apply, redundanciesCounterMat, redundanciesCounterRhs]
      · simp [evalMat_apply, redundanciesCounterMat, redundanciesCounterRhs]
    · simp [evalMat_apply, redundanciesCounterMat, redundanciesCounterRhs]

/-- Coefficient matrix `A ∈ ℚ^{5 × 2}` from Example 3 (`main.tex:738-747`): Example 1 augmented
with `c_5 : -x_2 ≤ 0`. -/
def example3Mat : Matrix (Fin 5) (Fin 2) ℚ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => -1 | 0, 1 => -1
    | 1, 0 => 0  | 1, 1 => -2
    | 2, 0 => -2 | 2, 1 => 1
    | 3, 0 => 0  | 3, 1 => 1
    | 4, 0 => 0  | 4, 1 => -1
    | _, _ => 0

/-- Right-hand side vector `(-4, -2, 1, 5, 0)^T` from Example 3 (`main.tex:738-747`). -/
def example3Rhs : Fin 5 → ℚ :=
  fun i => match i.1 with
    | 0 => -4
    | 1 => -2
    | 2 => 1
    | 3 => 5
    | 4 => 0
    | _ => 0

/-- Even the paper's own Example 3 (`main.tex:738-747`, with `j = x_2`, `i = c_5`, `i' = c_1`)
refutes the literal statement of Theorem 8 (`main.tex:728`): `P_{2,5}(A x ≤ b)` is unsatisfiable,
yet `(x_1, x_2) = (2, 0)` satisfies `P_{2,1}(A x ≤ b) ∧ (-x_2 = 0)`. -/
theorem redundancies_example3_counterexample :
    example3Mat 4 1 ≠ 0 ∧
    example3Mat 0 1 ≠ 0 ∧
    ¬ IsSatisfiable (restrictedProj example3Mat example3Rhs 1 4).mat
      (restrictedProj example3Mat example3Rhs 1 4).rhs ∧
    ∃ α : Fin 2 → ℝ,
      SatisfiesReal (restrictedProj example3Mat example3Rhs 1 0).mat
        (restrictedProj example3Mat example3Rhs 1 0).rhs α ∧
      evalMat example3Mat α 4 = evalRhs example3Rhs 4 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro hsat
    obtain ⟨α, hα⟩ := isSatisfiable_iff.mp hsat
    rw [satisfiesReal_restrictedProj,
      restrictedProj_satisfies_iff (by decide : example3Mat 4 1 ≠ 0)] at hα
    obtain ⟨r, hsatr, htight⟩ := hα
    have hsatr' := satisfiesReal_iff.mp hsatr
    have h4 : -r = 0 := by
      simpa [evalMat_apply, Fin.sum_univ_two, example3Mat, example3Rhs] using htight
    have h1 : -2 * r ≤ -2 := by
      simpa [evalMat_apply, Fin.sum_univ_two, example3Mat, example3Rhs] using hsatr' 1
    linarith
  · refine ⟨fun k => if k.1 = 0 then 2 else 0, ?_, ?_⟩
    · rw [satisfiesReal_restrictedProj,
        restrictedProj_satisfies_iff (by decide : example3Mat 0 1 ≠ 0)]
      refine ⟨2, satisfiesReal_iff.mpr fun t => ?_, ?_⟩
      · fin_cases t <;>
          simp [evalMat_apply, Fin.sum_univ_two, example3Mat, example3Rhs] <;> norm_num
      · simp [evalMat_apply, Fin.sum_univ_two, example3Mat, example3Rhs]; norm_num
    · simp [evalMat_apply, example3Mat, example3Rhs]

/-- **Theorem 8 (Sharp Repair A — projected row equality)** (`thm:redundancies`,
`main.tex:726-733`):
For `i ≠ i'` with `a_{i,j} ≠ 0` and `a_{i',j} ≠ 0`, if `P_{j,i}(A x ≤ b)` is unsatisfiable, then
setting the projected row corresponding to `i` inside `P_{j,i'}(A x ≤ b)` to equality yields an
unsatisfiable system (matching `main.tex:731-732` and Example 3, `main.tex:745`). -/
theorem redundancies_projected {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {j : Fin n} {i i' : Fin m} (hi : A i j ≠ 0) (hi' : A i' j ≠ 0) (hne : i ≠ i')
    (hunsat : ¬ IsSatisfiable (restrictedProj A b j i).mat (restrictedProj A b j i).rhs) :
    ¬ ∃ α : Fin n → ℝ,
        SatisfiesReal (restrictedProj A b j i').mat (restrictedProj A b j i').rhs α ∧
        evalMat (restrictedProj A b j i').mat α (projRowOfNe i' i hne) =
          evalRhs (restrictedProj A b j i').rhs (projRowOfNe i' i hne) := by
  rintro ⟨α, hsat, htight_proj⟩
  rw [satisfiesReal_restrictedProj, restrictedProj_satisfies_iff hi' α] at hsat
  obtain ⟨r, hsat_r, htight_i'⟩ := hsat
  let α' : Fin n → ℝ := Function.update α j r
  have hcol0 : (projMatrix A j i' * A) (projRowOfNe i' i hne) j = 0 :=
    projMatrix_mul_col_self hi' (projRowOfNe i' i hne)
  have htight_α' : evalMat (projMatrix A j i' * A) α' (projRowOfNe i' i hne) =
      evalRhs (projMatrix A j i' *ᵥ b) (projRowOfNe i' i hne) := by
    rw [evalMat_update_of_eq_zero α hcol0 r]
    exact htight_proj
  have hrow_sub : evalMat (projMatrix A j i' * A) α' (projRowOfNe i' i hne) -
      evalRhs (projMatrix A j i' *ᵥ b) (projRowOfNe i' i hne) =
      (projMatrix A j i' (projRowOfNe i' i hne) i : ℝ) *
        (evalMat A α' i - evalRhs b i) := by
    rw [evalMat_mul, evalRhs_mulVec]
    change (∑ t : Fin m, (projMatrix A j i' (projRowOfNe i' i hne) t : ℝ) * evalMat A α' t) -
        (∑ t : Fin m, (projMatrix A j i' (projRowOfNe i' i hne) t : ℝ) * evalRhs b t) = _
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ t : Fin m,
        (projMatrix A j i' (projRowOfNe i' i hne) t : ℝ) * evalMat A α' t -
          (projMatrix A j i' (projRowOfNe i' i hne) t : ℝ) * evalRhs b t =
        (projMatrix A j i' (projRowOfNe i' i hne) t : ℝ) * (evalMat A α' t - evalRhs b t) :=
      fun t => by ring
    simp_rw [hterm]
    rw [Finset.sum_eq_single i]
    · intro t _ hti
      by_cases hti' : t = i'
      · subst hti'
        rw [htight_i', sub_self, mul_zero]
      · have htne : t ≠ projParentRow i' (projRowOfNe i' i hne) := by
          simpa using hti
        rw [projMatrix_eq_zero_of_ne A j i' (projRowOfNe i' i hne) hti' htne, Rat.cast_zero,
          zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [htight_α', sub_self] at hrow_sub
  have hpos : (0 : ℝ) < (projMatrix A j i' (projRowOfNe i' i hne) i : ℝ) := by
    have := projMatrix_self_pos A j i' (projRowOfNe i' i hne)
    rw [projParentRow_projRowOfNe] at this
    exact Rat.cast_pos.mpr this
  have htight_i : evalMat A α' i = evalRhs b i := by
    have := (mul_eq_zero.mp hrow_sub.symm).resolve_left hpos.ne'
    linarith
  have hsat_i : SatisfiesReal (restrictedProj A b j i).mat (restrictedProj A b j i).rhs α := by
    rw [satisfiesReal_restrictedProj, restrictedProj_satisfies_iff hi α]
    exact ⟨r, hsat_r, htight_i⟩
  exact hunsat (isSatisfiable_iff.mpr ⟨α, hsat_i⟩)

/-- **Theorem 8 (Sharp Repair B — conjoining the pivot equality)** (`thm:redundancies`,
`main.tex:726-733`):
For any `i, i'` with `a_{i,j} ≠ 0` and `a_{i',j} ≠ 0`, if `P_{j,i}(A x ≤ b)` is unsatisfiable,
then `P_{j,i'}(A x ≤ b) ∧ (a_{i'} x = b_{i'}) ∧ (a_i x = b_i)` is unsatisfiable. -/
theorem redundancies_with_pivot {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {j : Fin n} {i i' : Fin m} (hi : A i j ≠ 0) (hi' : A i' j ≠ 0)
    (hunsat : ¬ IsSatisfiable (restrictedProj A b j i).mat (restrictedProj A b j i).rhs) :
    ¬ ∃ α : Fin n → ℝ,
        SatisfiesReal (restrictedProj A b j i').mat (restrictedProj A b j i').rhs α ∧
        evalMat A α i' = evalRhs b i' ∧
        evalMat A α i = evalRhs b i := by
  rintro ⟨α, hsat, htight_i', htight_i⟩
  rw [satisfiesReal_restrictedProj, restrictedProj_satisfies_iff hi' α] at hsat
  obtain ⟨r, hsat_r, htight_r⟩ := hsat
  have hr : r = α j := by
    have h1 := (evalMat_eq_iff_eq_boundVal hi' (Function.update α j r)).mp htight_r
    have h2 := (evalMat_eq_iff_eq_boundVal hi' α).mp htight_i'
    simp only [Function.update_self, boundVal_update_self] at h1
    linarith
  have hupd : Function.update α j r = α := by rw [hr, Function.update_eq_self]
  rw [hupd] at hsat_r
  have hsat_i : SatisfiesReal (restrictedProj A b j i).mat (restrictedProj A b j i).rhs α := by
    rw [satisfiesReal_restrictedProj, restrictedProj_satisfies_iff hi α]
    exact ⟨α j, by rwa [Function.update_eq_self], by rwa [Function.update_eq_self]⟩
  exact hunsat (isSatisfiable_iff.mpr ⟨α, hsat_i⟩)

/-- Downstream non-basis pruning principle used by Algorithm 1b (`main.tex:735-736`):
if `(A₀ x ≤ b₀) ∧ (A₀[N ∪ {k}] x = b₀[N ∪ {k}])` is unsatisfiable, then so is any extension with
non-basis `N' ⊇ N ∪ {k}`. -/
theorem redundancies_nonbasis_pruning {m₀ n : ℕ} {A₀ : Matrix (Fin m₀) (Fin n) ℚ}
    {b₀ : Fin m₀ → ℚ} {N N' : Finset (Fin m₀)} {k : Fin m₀}
    (hunsat : ¬ ∃ α : Fin n → ℝ, SatisfiesReal A₀ b₀ α ∧ SatisfiesEqReal A₀ b₀ (insert k N) α)
    (hsub : N ⊆ N') (hk : k ∈ N') :
    ¬ ∃ α : Fin n → ℝ, SatisfiesReal A₀ b₀ α ∧ SatisfiesEqReal A₀ b₀ N' α := by
  rintro ⟨α, hsat, heq⟩
  refine hunsat ⟨α, hsat, satisfiesEqReal_iff.mpr fun t ht => ?_⟩
  rcases Finset.mem_insert.mp ht with rfl | htN
  · exact satisfiesEqReal_iff.mp heq t hk
  · exact satisfiesEqReal_iff.mp heq t (hsub htN)

/-- Verification of Example 3 (`main.tex:745-747`): extending non-basis `{1}` by row `5`
(i.e. `{0, 4}` in 0-based indexing) yields an unsatisfiable system. -/
theorem example3_nonbasis_15_unsat :
    ¬ ∃ α : Fin 2 → ℝ,
        SatisfiesReal example3Mat example3Rhs α ∧
        SatisfiesEqReal example3Mat example3Rhs ({0, 4} : Finset (Fin 5)) α := by
  have h5_unsat : ¬ ∃ α : Fin 2 → ℝ,
      SatisfiesReal example3Mat example3Rhs α ∧
      SatisfiesEqReal example3Mat example3Rhs ({4} : Finset (Fin 5)) α := by
    rintro ⟨α, hsat, heq⟩
    have h4 : -α 1 = 0 := by
      have := satisfiesEqReal_iff.mp heq 4 (Finset.mem_singleton_self 4)
      simpa [evalMat_apply, Fin.sum_univ_two, example3Mat, example3Rhs] using this
    have h1 : -2 * α 1 ≤ -2 := by
      have := satisfiesReal_iff.mp hsat 1
      simpa [evalMat_apply, Fin.sum_univ_two, example3Mat, example3Rhs] using this
    linarith
  exact redundancies_nonbasis_pruning h5_unsat (Finset.empty_subset _) (by decide)

end Papers.arxiv_2310_00995
