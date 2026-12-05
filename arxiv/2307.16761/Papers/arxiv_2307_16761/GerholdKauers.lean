module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali K. Uncu, James H. Davenport, Matthew
   England, "SMT-Solving Induction Proofs of Inequalities", arXiv:2307.16761,
   https://arxiv.org/abs/2307.16761. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.RealArithmetic.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2307_16761.QFNRA
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Gerhold–Kauers Induction Principle and Section 2.2 SMT Refutations

Formalizes Section 2.1 (`eq:basicInduction`, `eq:neg_induction`, `main.tex:152-172`) and the
difference-ring SMT refutation formulas of Section 2.2 (`eq:lf` and analogues for `eq:2`, `eq:3`,
`eq:4`, `main.tex:180-225`) of Uncu, Davenport, and England,
*"SMT-Solving Induction Proofs of Inequalities"* (`arXiv:2307.16761`).

## Main results

* `Papers.arxiv_2307_16761.gerholdKauers_induction`: general `r`-step complete induction from
  starting index `t` (`eq:basicInduction`, `main.tex:162`).
* `Papers.arxiv_2307_16761.gerholdKauers_step_iff_unsat` and
  `Papers.arxiv_2307_16761.gerholdKauers_induction_of_unsat`: equivalence with unsatisfiability
  of the negated induction step (`eq:neg_induction`, `main.tex:169`).
* `Papers.arxiv_2307_16761.gerholdKauers_induction_of_state_unsat`: state-space / difference-ring
  transfer theorem deriving `∀ n ≥ t, Φ (F n)` from unsatisfiability over abstract shifted states.
* `Papers.arxiv_2307_16761.eq1_refutation_unsat` and
  `Papers.arxiv_2307_16761.eq1RefutationFormula_solutionSet_empty`: unsatisfiability of `eq:lf`
  (Equation `(6)`, `main.tex:181-184`), both directly over `ℝ` and as a
  `Cslib.Logic.RealArithmetic.Formula 5`.
* `Papers.arxiv_2307_16761.eq2_refutation_unsat`,
  `Papers.arxiv_2307_16761.eq3_refutation_unsat`, and
  `Papers.arxiv_2307_16761.eq4_refutation_unsat`: unsatisfiability of the shift-system formulas
  for `(7)`, `(8)`, and the corrected `(9)`.
* `Papers.arxiv_2307_16761.literal_eq4_formula_satisfiable` and
  `Papers.arxiv_2307_16761.prefix_sum_eq_index_iff_const_one`: formalization-note witnesses
  documenting the typographical formula at `main.tex:221` and the prefix-sum scope of the
  shift-system encoding in `main.tex:180-224`.
-/

public section

namespace Papers.arxiv_2307_16761

/-! ### Section 2.1: General Gerhold–Kauers Induction Principle -/

/-- **Gerhold–Kauers `r`-step induction (`eq:basicInduction`, `main.tex:160-164`)**:
if the parameter assumptions `ψ n` hold for all `n ≥ t`, the initial conditions `φ k` hold for
`k ∈ [t, t + r - 1]`, and `ψ n ∧ (⋀_{j < r} φ (n + j)) → φ (n + r)` holds for all `n ≥ t`,
then `φ n` holds for all `n ≥ t`. -/
theorem gerholdKauers_induction (φ ψ : ℕ → Prop) (t r : ℕ)
    (hψ : ∀ n, t ≤ n → ψ n)
    (hbase : ∀ k, t ≤ k → k < t + r → φ k)
    (hstep : ∀ n, t ≤ n → (ψ n ∧ ∀ j < r, φ (n + j)) → φ (n + r)) :
    ∀ n, t ≤ n → φ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro htn
    by_cases hlt : n < t + r
    · exact hbase n htn hlt
    · have hle : t + r ≤ n := Nat.le_of_not_lt hlt
      let m := n - r
      have hm_ge : t ≤ m := Nat.le_sub_of_add_le hle
      have hmr : m + r = n := Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left r t) hle)
      have hrec : ∀ j < r, φ (m + j) := by
        intro j hj
        have hlt_n : m + j < n := by omega
        have hge_t : t ≤ m + j := Nat.le_trans hm_ge (Nat.le_add_right m j)
        exact ih (m + j) hlt_n hge_t
      rw [← hmr]
      exact hstep m hm_ge ⟨hψ m hm_ge, hrec⟩

/-- **Refutation equivalence (`eq:neg_induction`, `main.tex:166-170`)**:
the induction implication `(ψ n ∧ ⋀_{j < r} φ (n + j)) → φ (n + r)` holds iff its negation
`ψ n ∧ (⋀_{j < r} φ (n + j)) ∧ ¬φ (n + r)` is false. -/
theorem gerholdKauers_step_iff_unsat (φ ψ : ℕ → Prop) (n r : ℕ) :
    ((ψ n ∧ ∀ j < r, φ (n + j)) → φ (n + r)) ↔
      ¬(ψ n ∧ (∀ j < r, φ (n + j)) ∧ ¬φ (n + r)) := by
  tauto

/-- **Gerhold–Kauers induction via refutation (`eq:neg_induction`, `main.tex:166-171`)**:
proving the initial conditions `φ k` for `t ≤ k < t + r` together with unsatisfiability of the
negated step yields `∀ n ≥ t, φ n`. -/
theorem gerholdKauers_induction_of_unsat (φ ψ : ℕ → Prop) (t r : ℕ)
    (hψ : ∀ n, t ≤ n → ψ n)
    (hbase : ∀ k, t ≤ k → k < t + r → φ k)
    (hunsat : ∀ n, t ≤ n → ¬(ψ n ∧ (∀ j < r, φ (n + j)) ∧ ¬φ (n + r))) :
    ∀ n, t ≤ n → φ n :=
  gerholdKauers_induction φ ψ t r hψ hbase fun n hn ↦
    (gerholdKauers_step_iff_unsat φ ψ n r).mpr (hunsat n hn)

/-- **Difference-ring / abstract-state Gerhold–Kauers transfer (`main.tex:157-171`)**:
if a concrete sequence of states `F : ℕ → α` satisfies the shift equations and parameter
constraints `Step` on every `(r + 1)`-window starting at `n ≥ t`, satisfies the `r` initial
conditions `Φ (F k)` for `t ≤ k < t + r`, and the existentially quantified negated induction step
over abstract shifted states `s : Fin (r + 1) → α` is unsatisfiable, then `Φ (F n)` holds for
every `n ≥ t`. -/
theorem gerholdKauers_induction_of_state_unsat {α : Type*}
    (F : ℕ → α) (Φ : α → Prop) (t r : ℕ)
    (Step : (Fin (r + 1) → α) → Prop)
    (hvalid : ∀ n, t ≤ n → Step (fun j : Fin (r + 1) ↦ F (n + j.1)))
    (hbase : ∀ k, t ≤ k → k < t + r → Φ (F k))
    (hunsat : ¬∃ s : Fin (r + 1) → α,
      Step s ∧ (∀ j : Fin r, Φ (s j.castSucc)) ∧ ¬Φ (s (Fin.last r))) :
    ∀ n, t ≤ n → Φ (F n) := by
  refine gerholdKauers_induction_of_unsat (fun n ↦ Φ (F n))
    (fun n ↦ Step (fun j : Fin (r + 1) ↦ F (n + j.1))) t r hvalid hbase ?_
  intro n _ ⟨hstep, hind, hnot⟩
  refine hunsat ⟨fun j : Fin (r + 1) ↦ F (n + j.1), hstep, ?_, ?_⟩
  · intro j
    exact hind j.1 j.2
  · simpa [Fin.last] using hnot

/-- **Window monotonicity (`main.tex:171`)**: if an `r`-step Gerhold–Kauers induction step holds
at every `n ≥ t`, then any larger window `r' ≥ r` also admits a valid induction step. -/
theorem gerholdKauers_window_mono (φ ψ : ℕ → Prop) (t r r' : ℕ) (hrr' : r ≤ r')
    (hψ : ∀ n, t ≤ n → ψ n)
    (hstep : ∀ n, t ≤ n → (ψ n ∧ ∀ j < r, φ (n + j)) → φ (n + r)) :
    ∀ n, t ≤ n → (ψ n ∧ ∀ j < r', φ (n + j)) → φ (n + r') := by
  intro n hn ⟨_, hall⟩
  let m := n + (r' - r)
  have hm_ge : t ≤ m := Nat.le_trans hn (Nat.le_add_right n _)
  have hmr : m + r = n + r' := by omega
  have hrec : ∀ j < r, φ (m + j) := by
    intro j hj
    have hidx : (r' - r) + j < r' := by omega
    have hEq : m + j = n + ((r' - r) + j) := by omega
    rw [hEq]
    exact hall ((r' - r) + j) hidx
  rw [← hmr]
  exact hstep m hm_ge ⟨hψ m hm_ge, hrec⟩

/-- Fibonacci-like positive recurrence `fibOne 0 = 1`, `fibOne 1 = 1`,
`fibOne (n + 2) = fibOne (n + 1) + fibOne n`. -/
def fibOne : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => fibOne (n + 1) + fibOne n

/-- Non-degenerate window-extension witness (`main.tex:171`): for the order-2 recurrence
`fibOne (n + 2) = fibOne (n + 1) + fibOne n` and target `Φ(y) := 1 ≤ y`, the `r = 1` shift query
(with no order-1 recurrence constraint) is satisfiable, whereas the `r = 2` shift query is
unsatisfiable and yields `∀ n, 1 ≤ fibOne n` via `gerholdKauers_induction_of_state_unsat`. -/
theorem witness_window_two_succeeds_where_one_fails :
    (∃ s : Fin 2 → ℝ, (∀ j : Fin 1, 1 ≤ s j.castSucc) ∧ ¬(1 ≤ s (Fin.last 1))) ∧
    (¬∃ s : Fin 3 → ℝ,
      s 2 = s 1 + s 0 ∧ (∀ j : Fin 2, 1 ≤ s j.castSucc) ∧ ¬(1 ≤ s (Fin.last 2))) ∧
    (∀ n, 1 ≤ fibOne n) := by
  have hsat1 : ∃ s : Fin 2 → ℝ,
      (∀ j : Fin 1, 1 ≤ s j.castSucc) ∧ ¬(1 ≤ s (Fin.last 1)) := by
    refine ⟨![1, 0], ?_, by simp⟩
    intro j
    fin_cases j
    norm_num
  have hunsat2 : ¬∃ s : Fin 3 → ℝ,
      s 2 = s 1 + s 0 ∧ (∀ j : Fin 2, 1 ≤ s j.castSucc) ∧ ¬(1 ≤ s (Fin.last 2)) := by
    rintro ⟨s, hrec, hind, hnot⟩
    have h0 : 1 ≤ s 0 := hind 0
    have h1 : 1 ≤ s 1 := hind 1
    have h2 : ¬(1 ≤ s 2) := hnot
    linarith
  have hall : ∀ n, 1 ≤ fibOne n := by
    have h := gerholdKauers_induction_of_state_unsat fibOne (fun y ↦ 1 ≤ y) 0 2
      (fun s ↦ s 2 = s 1 + s 0)
      (fun n _ ↦ rfl)
      (fun k _ hk ↦ by
        rcases k with _ | _ | k
        · simp [fibOne]
        · simp [fibOne]
        · omega)
      hunsat2
    exact fun n ↦ h n (Nat.zero_le n)
  exact ⟨hsat1, hunsat2, hall⟩

/-! ### Section 2.2: Unsatisfiability of the Shift-System Formulas -/

/-- **Equation `(6)` (`eq:lf`, `main.tex:181-184`)**: the `QF_NRA` refutation formula for `eq:1`
`(x > 0 ∧ s(x) > 0 ∧ X = Y ∧ X + 1 = Y + s(x)) ∧ Z ≤ 1 ∧ Z * s(x) > 1` is unsatisfiable over
`ℝ`. -/
theorem eq1_refutation_unsat :
    ¬∃ (x sx X Y Z : ℝ),
      (x > 0 ∧ sx > 0 ∧ X = Y ∧ X + 1 = Y + sx) ∧ Z ≤ 1 ∧ Z * sx > 1 := by
  rintro ⟨_, sx, X, Y, Z, ⟨_, _, hXY, hshift⟩, hZ, hZgt⟩
  have hsx : sx = 1 := by linarith
  rw [hsx, mul_one] at hZgt
  linarith

/-- Explicit encoding of Equation `(6)` (`eq:lf`, `main.tex:181-184`) as a
`Cslib.Logic.RealArithmetic.Formula 5` with variables `(x, s(x), X, Y, Z)` at indices `0..4`. -/
def eq1RefutationFormula : Cslib.Logic.RealArithmetic.Formula 5 :=
  conjFormula [
    ComparisonOp.gt.toFormula (.var 0),
    ComparisonOp.gt.toFormula (.var 1),
    ComparisonOp.eq.toFormula (.add (.var 2) (.mul (.const (-1)) (.var 3))),
    ComparisonOp.eq.toFormula
      (.add (.add (.var 2) (.const 1)) (.mul (.const (-1)) (.add (.var 3) (.var 1)))),
    ComparisonOp.le.toFormula (.add (.var 4) (.const (-1))),
    ComparisonOp.gt.toFormula (.add (.mul (.var 4) (.var 1)) (.const (-1)))
  ]

/-- The `Cslib.Logic.RealArithmetic.Formula 5` encoding of `eq:lf` (`main.tex:181-184`) has empty
real solution set. -/
theorem eq1RefutationFormula_solutionSet_empty :
    eq1RefutationFormula.solutionSet = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro v hv
  rw [eq1RefutationFormula, solutionSet_conjFormula] at hv
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hv
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hv
  rw [ComparisonOp.solutionSet_toFormula] at h0 h1 h2 h3 h4 h5
  simp only [Set.mem_ofPred_eq, ComparisonOp.eval_gt, ComparisonOp.eval_eq, ComparisonOp.eval_le,
    Cslib.Logic.RealArithmetic.Term.eval, Int.cast_neg, Int.cast_one] at h0 h1 h2 h3 h4 h5
  have hXY : v 2 = v 3 := by linarith
  have hshift : v 2 + 1 = v 3 + v 1 := by linarith
  have hZ : v 4 ≤ 1 := by linarith
  have hZgt : v 4 * v 1 > 1 := by linarith
  exact eq1_refutation_unsat ⟨v 0, v 1, v 2, v 3, v 4, ⟨h0, h1, hXY, hshift⟩, hZ, hZgt⟩

/-- Shift-system refutation formula for Equation `(7)` (`eq:2`, `main.tex:192-193`) with
`s(Zhat) = Zhat + (s(x)⁴ + s(x)² + 1) / (s(x)² + s(x) + 1)`: unsatisfiable over `ℝ`. -/
theorem eq2_refutation_unsat :
    ¬∃ (x sx X Y Zhat : ℝ),
      (x > 0 ∧ sx > 0 ∧ X = Y ∧ X + 1 = Y + sx) ∧ Zhat ≥ X ∧
        ¬(Zhat + (sx ^ 4 + sx ^ 2 + 1) / (sx ^ 2 + sx + 1) ≥ X + 1) := by
  rintro ⟨_, sx, X, Y, Zhat, ⟨_, _, hXY, hshift⟩, hZhat, hnot⟩
  have hsx : sx = 1 := by linarith
  rw [hsx] at hnot
  have hval : ((1 : ℝ) ^ 4 + (1 : ℝ) ^ 2 + 1) / ((1 : ℝ) ^ 2 + 1 + 1) = 1 := by norm_num
  rw [hval] at hnot
  linarith

/-- Shift-system refutation formula for Equation `(8)` (`eq:3`, `main.tex:206`) with
`s(Ztilde) = Ztilde + (s(x) - 1) * (s(x)⁴ + s(x)² + 1) / (s(x)² + s(x) + 1)`:
unsatisfiable over `ℝ`. -/
theorem eq3_refutation_unsat :
    ¬∃ (x sx X Y Ztilde : ℝ),
      (x > 0 ∧ sx > 0 ∧ X = Y ∧ X + 1 = Y + sx) ∧ Ztilde ≥ 0 ∧
        ¬(Ztilde + (sx - 1) * ((sx ^ 4 + sx ^ 2 + 1) / (sx ^ 2 + sx + 1)) ≥ 0) := by
  rintro ⟨_, sx, X, Y, Ztilde, ⟨_, _, hXY, hshift⟩, hZtilde, hnot⟩
  have hsx : sx = 1 := by linarith
  rw [hsx] at hnot
  norm_num at hnot
  linarith

/-- Corrected shift-system refutation formula for Equation `(9)` (`eq:4`, `main.tex:218-224`) for
any exponent `m : ℕ` (`m = j - 1`): unsatisfiable over `ℝ`. -/
theorem eq4_refutation_unsat (m : ℕ) :
    ¬∃ (x sx X Y Zbar : ℝ),
      (x > 0 ∧ sx > 0 ∧ X = Y ∧ X + 1 = Y + sx) ∧ Zbar ≥ 0 ∧
        ¬(Zbar + sx ^ m * (sx - 1) * ((sx ^ 4 + sx ^ 2 + 1) / (sx ^ 2 + sx + 1)) ≥ 0) := by
  rintro ⟨_, sx, X, Y, Zbar, ⟨_, _, hXY, hshift⟩, hZbar, hnot⟩
  have hsx : sx = 1 := by linarith
  rw [hsx] at hnot
  norm_num at hnot
  linarith

/-! ### Formalization Note Witnesses for Section 2.2 -/

/-- **Formalization note counterexample (`main.tex:221`)**: the literal displayed formula at
`main.tex:221` — `Zbar ≥ 0 ∧ Zbar > s(x)^j * (s(x)^3 - 2*s(x)^2 + 2*s(x) + 1)` — is satisfiable
for every `j : ℕ` (witnessed by `x = s(x) = X = Y = 1, Zbar = 3`), whereas the intended negated
shift `¬(Zbar + s(x)^(j-1) * (s(x)^3 - 2*s(x)^2 + 2*s(x) - 1) ≥ 0)` is unsatisfiable by
`eq4_refutation_unsat`. -/
theorem literal_eq4_formula_satisfiable (j : ℕ) :
    ∃ (x sx X Y Zbar : ℝ),
      x > 0 ∧ sx > 0 ∧ X = Y ∧ X + 1 = Y + sx ∧ Zbar ≥ 0 ∧
        Zbar > sx ^ j * (sx ^ 3 - 2 * sx ^ 2 + 2 * sx + 1) := by
  refine ⟨1, 1, 1, 1, 3, by norm_num, by norm_num, rfl, by norm_num, by norm_num, ?_⟩
  norm_num

/-- **Formalization note (`main.tex:180-224`)**: an infinite sequence `x : ℕ → ℝ` satisfies the
prefix-sum invariant `∑_{i < m} x i = m` for every `m ≥ 1` (needed to supply both `X = Y` and
`s(X) = s(Y)` at every induction step) if and only if `x` is identically `1`. -/
theorem prefix_sum_eq_index_iff_const_one (x : ℕ → ℝ) :
    (∀ m, 1 ≤ m → ∑ i ∈ Finset.range m, x i = (m : ℝ)) ↔ ∀ i, x i = 1 := by
  constructor
  · intro h i
    cases i with
    | zero =>
      have h1 := h 1 le_rfl
      simpa using h1
    | succ i =>
      have h1 := h (i + 1) (Nat.succ_le_succ (Nat.zero_le i))
      have h2 := h (i + 2) (Nat.succ_le_succ (Nat.zero_le (i + 1)))
      rw [Finset.sum_range_succ, h1] at h2
      push_cast at h2
      linarith
  · intro h m _
    simp [h]

/-- **Formalization note witness (`main.tex:180-185`)**: the non-constant tuple `(1/2, 3/2)`
satisfies `x₀ + x₁ = 2` without satisfying the length-1 prefix constraint `x₀ = 1`, and omitting
`X + 1 = Y + s(x)` from `eq:lf` renders the remaining formula satisfiable. -/
theorem witness_prefix_invariant_gap :
    let x : Fin 2 → ℝ := ![1 / 2, 3 / 2]
    ((∀ i, 0 < x i) ∧ (∑ i, x i = (2 : ℕ)) ∧ x 0 ≠ 1) ∧
      (∃ (x0 sx X Y Z : ℝ), (x0 > 0 ∧ sx > 0 ∧ X = Y) ∧ Z ≤ 1 ∧ Z * sx > 1) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]
    norm_num
  · norm_num
  · exact ⟨1 / 2, 3 / 2, 1, 1, 1, ⟨by norm_num, by norm_num, rfl⟩, le_rfl, by norm_num⟩

end Papers.arxiv_2307_16761
