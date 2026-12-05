module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philip Kennerberg and Ernst C. Wit, "Optimal worst-risk minimization in structural equation models
with random coefficients", arXiv:2307.15350 (v1), https://arxiv.org/abs/2307.15350. Original paper
copyright (c) 2023 Philip Kennerberg and Ernst C. Wit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_15350/README.md. -/

public import Papers.arxiv_2307_15350.BisectionEstimator
public import Papers.arxiv_2307_15350.Counterexamples

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Counterexamples for Section 4.2 Mesh and Bisection-Step Formulas

Formalization of genuine polynomial and regular SEM counterexamples for the Section 4.2 statement
discrepancies in Kennerberg and Wit (2023), *Optimal worst-risk minimization in structural equation
models with random coefficients* (`arXiv:2307.15350v1`):

1. **Section 4.2 grid-mesh formula `m_n = 2 * ⌈R_n / (Δ̂ + ε)⌉` failure**:
   - `mesh_formula_misses_roots_counterexample`: explicit quadratic
     `(X - C (1 / 4)) * (X - C (1 / 2))` whose two real roots are both missed by `gridRootApprox`
     (`0` roots returned) under the printed mesh count `2 * ⌈R / (Δ + ε)⌉` for
     `R = lagrangeBound P` (`ε = 1`) and `R' = lagrangeBound P + 1` (`ε' = 2`).
2. **Section 4.2 / Theorem 2 bisection-bound `(p - 1) * min n₁ n₂` failure at `p = 1`**:
   - `sem_bisection_bound_p_one_counterexample`: genuine `p = 1`, `k = 2` regular SEM on
     `Fin 3 → Bool` whose cleared Lagrange polynomial `93 X² + 124 X + 33` has degree `2 > 0`,
     two distinct irrational real roots, and `totalBisectStepCount = 2 * c > 0 = (1 - 1) *
     min n₁ n₂` for every `c > 0`.

## Source correspondence

From `arXiv_version.tex` (`arXiv:2307.15350v1`):
- Section 4.2 (`m_n = 2 ⌈R_n / (Δ̂ + ε)⌉` and `Theorem 2` `(p - 1)(n₁ ∧ n₂)`, lines 568–577):
  `mesh_formula_misses_roots_counterexample`, `sem_bisection_bound_p_one_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_15350

open Filter MeasureTheory Matrix Polynomial ProbabilityTheory
open scoped Topology ENNReal NNReal

private lemma sum_fin3_bool (f : (Fin 3 → Bool) → ℝ) :
    (∑ ω : Fin 3 → Bool, f ω) =
      f ![true, true, true] + f ![true, true, false] +
      f ![true, false, true] + f ![true, false, false] +
      f ![false, true, true] + f ![false, true, false] +
      f ![false, false, true] + f ![false, false, false] := by
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun ω ↦ (ω 0, ω 1, ω 2)
      invFun := fun t ↦ ![t.1, t.2.1, t.2.2]
      left_inv := fun ω ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun t ↦ f ![t.1, t.2.1, t.2.2]) (fun ω ↦ by
    congr 1; ext i; fin_cases i <;> rfl)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

private lemma posDef_diagonal_of_pos {p : ℕ} (d : Fin p → ℝ) (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal d)) fun x hx ↦ ?_
  simp only [star_trivial, dotProduct, Matrix.mulVec_diagonal]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · rw [← mul_assoc, mul_comm (x j) (d j), mul_assoc, ← sq]
    exact mul_nonneg (hd j).le (sq_nonneg _)
  · rw [← mul_assoc, mul_comm (x i) (d i), mul_assoc, ← sq]
    exact mul_pos (hd i) (sq_pos_of_ne_zero hi)

/-! ### Section 4.2 Mesh and Bisection-Count Counterexamples -/

section Section42Counterexamples

/-- **Counterexample to the Section 4.2 mesh count `m_n = 2 * ⌈R_n / (Δ̂ + ε)⌉`**: for the
separable quadratic `P = (X - C (1 / 4)) * (X - C (1 / 2))` (`sortedRealRoots P = [1 / 4, 1 / 2]`),
with exact Lagrange bound `R = lagrangeBound P = 1` and Mahler root separation
`Δ = realRootSepBound P` (and also with `R' = lagrangeBound P + 1 = 2`, `ε' = 2`), the printed mesh
count `m_n = 2 * ⌈R / (Δ + 1)⌉` evaluates to `2`, gives step size `2 * R / m_n ≥ Δ`, and misses
both roots (`gridRootApprox P R m_n c = []` for all `c : ℕ`). -/
theorem mesh_formula_misses_roots_counterexample :
    let P : ℝ[X] := (X - C (1 / 4 : ℝ)) * (X - C (1 / 2 : ℝ))
    let R := lagrangeBound P
    let Δ := realRootSepBound P
    let m_n := 2 * Nat.ceil (R / (Δ + 1))
    let R' := lagrangeBound P + 1
    let m_n' := 2 * Nat.ceil (R' / (Δ + 2))
    P ≠ 0 ∧ P.Separable ∧ (sortedRealRoots P).length = 2 ∧
      R = 1 ∧ 0 < Δ ∧ Δ ≤ 1 / 4 ∧
      m_n = 2 ∧ Δ < 2 * R / m_n ∧ (∀ c : ℕ, gridRootApprox P R m_n c = []) ∧
      m_n' = 2 ∧ Δ < 2 * R' / m_n' ∧ (∀ c : ℕ, gridRootApprox P R' m_n' c = []) := by
  intro P R Δ m_n R' m_n'
  have hP_eq : P = X ^ 2 - C (3 / 4 : ℝ) * X + C (1 / 8 : ℝ) := by
    refine Polynomial.funext fun x ↦ ?_
    dsimp [P]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    ring
  have hP_ne : P ≠ 0 :=
    mul_ne_zero (X_sub_C_ne_zero (1 / 4 : ℝ)) (X_sub_C_ne_zero (1 / 2 : ℝ))
  have hr1 : P.IsRoot (1 / 4 : ℝ) := by simp [P]
  have hr2 : P.IsRoot (1 / 2 : ℝ) := by simp [P]
  have hdeg : P.natDegree = 2 := by rw [hP_eq]; compute_degree!
  have hroots_list : sortedRealRoots P = [1 / 4, 1 / 2] := by
    refine (sortedRealRoots_eq_iff_sortedLT_and_mem ?_ fun x ↦ ?_).symm
    · simp only [List.sortedLT_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, List.sortedLT_nil, and_true]
      norm_num
    · rw [mem_roots hP_ne, IsRoot.def]
      simp [P, mul_eq_zero, sub_eq_zero]
  have hlen : (sortedRealRoots P).length = 2 := by rw [hroots_list]; rfl
  have hdiscr_pos : P.discr ≠ 0 := by
    have hdeg2 : P.degree = 2 := by rw [degree_eq_natDegree hP_ne, hdeg]; rfl
    rw [discr_of_degree_eq_two hdeg2, hP_eq]
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    norm_num
  have hsep : P.Separable := (discr_ne_zero_iff hP_ne).mp hdiscr_pos
  have hΔ_pos : 0 < Δ := realRootSepBound_pos hP_ne hsep
  have hΔ_le : Δ ≤ 1 / 4 := by
    have h := realRootSepBound_le_abs_sub hP_ne hr1 hr2 (by norm_num)
    norm_num at h; exact h
  have hR_eq : R = 1 := by
    have hlead : P.leadingCoeff = 1 := by
      rw [leadingCoeff, hdeg, hP_eq]; simp
    have hc0 : P.coeff 0 = 1 / 8 := by rw [hP_eq]; simp
    have hc1 : P.coeff 1 = -(3 / 4 : ℝ) := by rw [hP_eq]; simp
    rw [show R = lagrangeBound P from rfl, lagrangeBound_def, hdeg, hlead,
      Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1]
    norm_num
  have hm_eq : m_n = 2 := by
    have hceil : Nat.ceil (R / (Δ + 1)) = 1 := by
      rw [Nat.ceil_eq_iff (by norm_num : 1 ≠ 0)]
      simp only [Nat.sub_self, Nat.cast_zero, Nat.cast_one]
      rw [hR_eq]
      exact ⟨div_pos zero_lt_one (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    dsimp [m_n]; rw [hceil]
  have hm'_eq : m_n' = 2 := by
    have hR' : R' = 2 := by change R + 1 = 2; rw [hR_eq]; norm_num
    have hceil : Nat.ceil (R' / (Δ + 2)) = 1 := by
      rw [Nat.ceil_eq_iff (by norm_num : 1 ≠ 0)]
      simp only [Nat.sub_self, Nat.cast_zero, Nat.cast_one]
      rw [hR']
      exact ⟨div_pos two_pos (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    dsimp [m_n']; rw [hceil]
  have hmiss (rval : ℝ) (hgrid0 : 0 < P.eval (-rval)) (hgrid1 : 0 < P.eval 0)
      (hgrid2 : 0 < P.eval rval) (c : ℕ) :
      gridRootApprox P rval 2 c = [] := by
    rw [gridRootApprox_def, ite_eq_right hgrid2.ne']
    have hfilt : (List.range 2).filterMap (gridSubintervalApprox P rval 2 c) = [] := by
      rw [show List.range 2 = [0, 1] by decide]
      have hsub0 : gridSubintervalApprox P rval 2 c 0 = none := by
        rw [gridSubintervalApprox_def]
        have ha : gridPoint rval 2 0 = -rval := gridPoint_zero rval 2
        have hb : gridPoint rval 2 1 = 0 := by simp [gridPoint_def]
        rw [ha, hb, ite_eq_right hgrid0.ne', ite_eq_right (not_lt.mpr (mul_pos hgrid0 hgrid1).le)]
      have hsub1 : gridSubintervalApprox P rval 2 c 1 = none := by
        rw [gridSubintervalApprox_def]
        have ha : gridPoint rval 2 1 = 0 := by simp [gridPoint_def]
        have hb : gridPoint rval 2 2 = rval := by
          simp only [gridPoint_def, Nat.cast_ofNat]; ring
        rw [ha, hb, ite_eq_right hgrid1.ne', ite_eq_right (not_lt.mpr (mul_pos hgrid1 hgrid2).le)]
      simp [hsub0, hsub1]
    simp [hfilt]
  have hp_m1 : 0 < P.eval (-1 : ℝ) := by dsimp [P]; norm_num
  have hp_0 : 0 < P.eval (0 : ℝ) := by dsimp [P]; norm_num
  have hp_1 : 0 < P.eval (1 : ℝ) := by dsimp [P]; norm_num
  have hp_m2 : 0 < P.eval (-2 : ℝ) := by dsimp [P]; norm_num
  have hp_2 : 0 < P.eval (2 : ℝ) := by dsimp [P]; norm_num
  have hR' : R' = 2 := by change R + 1 = 2; rw [hR_eq]; norm_num
  refine ⟨hP_ne, hsep, hlen, hR_eq, hΔ_pos, hΔ_le, hm_eq, ?_, fun c ↦ ?_, hm'_eq, ?_, fun c ↦ ?_⟩
  · rw [hR_eq, hm_eq]; norm_num; linarith
  · rw [hR_eq, hm_eq]; exact hmiss 1 hp_m1 hp_0 hp_1 c
  · rw [hR', hm'_eq]; norm_num; linarith
  · rw [hR', hm'_eq]; exact hmiss 2 hp_m2 hp_0 hp_2 c

/-- Constant transfer matrix `2⁻¹ I_2` for the `p = 1, k = 2` bisection counterexample. -/
def pOneB (_ : Fin 3 → Bool) : Matrix (Fin 2) (Fin 2) ℝ := (2⁻¹ : ℝ) • 1

/-- Observational noise vector for the `p = 1, k = 2` bisection counterexample. -/
def pOneEps (ω : Fin 3 → Bool) : Fin 2 → ℝ :=
  (2⁻¹ : ℝ) • ![bx0 ω, bx1 ω]

/-- Interventional shift vectors for the `p = 1, k = 2` bisection counterexample. -/
noncomputable def pOneA : Fin 2 → (Fin 3 → Bool) → Fin 2 → ℝ :=
  ![fun ω ↦ (2⁻¹ : ℝ) • ![3 * bz2 ω - bz1 ω, -bz1 ω],
    fun ω ↦ (2⁻¹ : ℝ) • ![0, 2 * bz1 ω]]

private lemma pOne_moments :
    let X₀ := semCovariate (semSolution pOneB pOneEps 0)
    let Y₀ := semTarget (semSolution pOneB pOneEps 0)
    let X₁ := semCovariate (semSolution pOneB pOneEps (pOneA 0))
    let Y₁ := semTarget (semSolution pOneB pOneEps (pOneA 0))
    let X₂ := semCovariate (semSolution pOneB pOneEps (pOneA 1))
    let Y₂ := semTarget (semSolution pOneB pOneEps (pOneA 1))
    (covSecondMoment unifBool3 X₀ = Matrix.diagonal ![1] ∧
      crossMoment unifBool3 X₀ Y₀ = ![0] ∧
      ∫ ω, Y₀ ω ^ 2 ∂unifBool3 = 1) ∧
    (covSecondMoment unifBool3 X₁ = Matrix.diagonal ![2] ∧
      crossMoment unifBool3 X₁ Y₁ = ![1] ∧
      ∫ ω, Y₁ ω ^ 2 ∂unifBool3 = 11) ∧
    (covSecondMoment unifBool3 X₂ = Matrix.diagonal ![5] ∧
      crossMoment unifBool3 X₂ Y₂ = ![0] ∧
      ∫ ω, Y₂ ω ^ 2 ∂unifBool3 = 1) := by
  have hpOneB : pOneB = halfIdB 1 := by
    ext ω i j; simp only [pOneB, halfIdB_def]
  have hinv := (halfIdB_ok 1).2
  have h21 : (2 : ℝ) * 2⁻¹ = 1 := by norm_num
  have h0 (ω : Fin 3 → Bool) : semSolution pOneB pOneEps 0 ω = ![bx0 ω, bx1 ω] := by
    rw [semSolution_def, hpOneB, hinv ω, pOneEps, Pi.zero_apply, add_zero,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, h21, one_smul]
  have h1 (ω : Fin 3 → Bool) : semSolution pOneB pOneEps (pOneA 0) ω =
      ![bx0 ω + (3 * bz2 ω - bz1 ω), bx1 ω - bz1 ω] := by
    rw [semSolution_def, hpOneB, hinv ω, pOneEps, pOneA, Matrix.cons_val_zero,
      ← smul_add, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, h21, one_smul]
    ext r; fin_cases r
    · rfl
    · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, sub_eq_add_neg]
  have h2 (ω : Fin 3 → Bool) : semSolution pOneB pOneEps (pOneA 1) ω =
      ![bx0 ω, bx1 ω + 2 * bz1 ω] := by
    rw [semSolution_def, hpOneB, hinv ω, pOneEps, pOneA, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ← smul_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_smul, h21, one_smul]
    ext r; fin_cases r
    · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · rfl
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · ext i j; fin_cases i; fin_cases j
    rw [covSecondMoment_apply, integral_unifBool3, sum_fin3_bool]
    simp only [semCovariate_apply, h0]
    norm_num [bx1_def, sgnBool_def]
  · ext i; fin_cases i; rw [crossMoment_apply, integral_unifBool3, sum_fin3_bool]
    simp only [semCovariate_apply, semTarget_apply, h0]
    norm_num [bx0_def, bx1_def, sgnBool_def]
  · rw [integral_unifBool3, sum_fin3_bool]
    simp only [semTarget_apply, h0]
    norm_num [bx0_def, sgnBool_def]
  · ext i j; fin_cases i; fin_cases j
    rw [covSecondMoment_apply, integral_unifBool3, sum_fin3_bool]
    simp only [semCovariate_apply, h1]
    norm_num [bz1_def, bx0_def, bx1_def, sgnBool_def]
  · ext i; fin_cases i; rw [crossMoment_apply, integral_unifBool3, sum_fin3_bool]
    simp only [semCovariate_apply, semTarget_apply, h1]
    norm_num [bz1_def, bz2_def, bx0_def, bx1_def, bx2_def, sgnBool_def]
  · rw [integral_unifBool3, sum_fin3_bool]
    simp only [semTarget_apply, h1]
    norm_num [bz1_def, bz2_def, bx0_def, bx1_def, bx2_def, sgnBool_def]
  · ext i j; fin_cases i; fin_cases j
    rw [covSecondMoment_apply, integral_unifBool3, sum_fin3_bool]
    simp only [semCovariate_apply, h2]
    norm_num [bz1_def, bx0_def, bx1_def, sgnBool_def]
  · ext i; fin_cases i; rw [crossMoment_apply, integral_unifBool3, sum_fin3_bool]
    simp only [semCovariate_apply, semTarget_apply, h2]
    norm_num [bz1_def, bx0_def, bx1_def, sgnBool_def]
  · rw [integral_unifBool3, sum_fin3_bool]
    simp only [semTarget_apply, h2]
    norm_num [bx0_def, sgnBool_def]

/-- **Counterexample to the Theorem 2 bisection-step bound `(p - 1)(n₁ ∧ n₂)` at `p = 1`**:
on a genuine regular `p = 1, k = 2` SEM over `Fin 3 → Bool`, the cleared Lagrange polynomial equals
`93 X² + 124 X + 33` (degree `2 > 0 = p - 1`), has two distinct irrational real roots in
`(-1, 0)`, so no grid point hits a root and Algorithm 1 executes `2 * c > 0 = (1 - 1) * min n₁ n₂`
bisection steps for every `c > 0` and every `M > 0` satisfying `2 * R / M < realRootSepBound P`
(in particular `M = adaptiveGridCount P`). -/
theorem sem_bisection_bound_p_one_counterexample :
    let X₀ := semCovariate (semSolution pOneB pOneEps 0)
    let X_env := fun i : Fin 2 ↦ semCovariate (semSolution pOneB pOneEps (pOneA i))
    let Y_env := fun i : Fin 2 ↦ semTarget (semSolution pOneB pOneEps (pOneA i))
    let θ := fun i : Fin 2 ↦ popEnvParam unifBool3 (X_env i) (Y_env i)
    let φ := pairParamOf (θ 0) (θ 1)
    let P := lagrangePolyAt φ
    IsProbabilityMeasure unifBool3 ∧
      (∀ ω, pOneB ω ≠ 0 ∧ IsUnit (1 - pOneB ω).det) ∧
      (∀ i r s, unifBool3[fun ω ↦ pOneEps ω r * pOneA i ω s | sigmaMatrix pOneB] =ᵐ[unifBool3] 0) ∧
      (∀ i : Fin 2, (covSecondMoment unifBool3 (X_env i) -
        covSecondMoment unifBool3 X₀).PosDef) ∧
      IsRegularPairParam Nat.one_pos φ ∧
      P = C 93 * X ^ 2 + C 124 * X + C 33 ∧
      P.natDegree = 2 ∧ (sortedRealRoots P).length = 2 ∧
      ∀ (n₁ n₂ c M : ℕ), 0 < c → 0 < M →
        2 * (lagrangeBound P + 1) / M < realRootSepBound P →
        totalBisectStepCount θ (fun _ _ ↦ M) c = 2 * c ∧
          (1 - 1) * min n₁ n₂ < totalBisectStepCount θ (fun _ _ ↦ M) c := by
  intro X₀ X_env Y_env θ φ P
  have := isProbabilityMeasure_unifBool3
  have hm := pOne_moments
  have hpOneB : pOneB = halfIdB 1 := by
    ext ω i j; simp only [pOneB, halfIdB_def]
  have hB_ok : ∀ ω, pOneB ω ≠ 0 ∧ IsUnit (1 - pOneB ω).det := by
    rw [hpOneB]; exact (halfIdB_ok 1).1
  have hce (i : Fin 2) (r s : Fin 2) :
      unifBool3[fun ω ↦ pOneEps ω r * pOneA i ω s | sigmaMatrix pOneB] =ᵐ[unifBool3] 0 := by
    rw [hpOneB]
    refine condExp_bot_unifBool3 1 _ ?_
    rw [integral_unifBool3, sum_fin3_bool]
    fin_cases i <;> fin_cases r <;> fin_cases s <;>
      norm_num [pOneEps, pOneA, bz1_def, bz2_def, bx0_def, bx1_def, bx2_def, sgnBool_def]
  have hdiff_pd (i : Fin 2) :
      (covSecondMoment unifBool3 (X_env i) - covSecondMoment unifBool3 X₀).PosDef := by
    fin_cases i
    · change (covSecondMoment unifBool3 (X_env 0) - covSecondMoment unifBool3 X₀).PosDef
      have hmat : covSecondMoment unifBool3 (X_env 0) - covSecondMoment unifBool3 X₀ =
          Matrix.diagonal ![1] := by
        dsimp only [X_env, X₀]; rw [hm.2.1.1, hm.1.1]
        ext a b; fin_cases a; fin_cases b; norm_num
      rw [hmat]; exact posDef_diagonal_of_pos ![1] fun j ↦ by fin_cases j; norm_num
    · change (covSecondMoment unifBool3 (X_env 1) - covSecondMoment unifBool3 X₀).PosDef
      have hmat : covSecondMoment unifBool3 (X_env 1) - covSecondMoment unifBool3 X₀ =
          Matrix.diagonal ![4] := by
        dsimp only [X_env, X₀]; rw [hm.2.2.1, hm.1.1]
        ext a b; fin_cases a; fin_cases b; norm_num
      rw [hmat]; exact posDef_diagonal_of_pos ![4] fun j ↦ by fin_cases j; norm_num
  have hθ0 : θ 0 = envParamOf (Matrix.diagonal ![2]) ![1] 11 := by
    dsimp only [θ, X_env, Y_env]; rw [popEnvParam_def, hm.2.1.1, hm.2.1.2.1, hm.2.1.2.2]
  have hθ1 : θ 1 = envParamOf (Matrix.diagonal ![5]) ![0] 1 := by
    dsimp only [θ, X_env, Y_env]; rw [popEnvParam_def, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2]
  have hφ_eq : φ = pairParamOf (envParamOf (Matrix.diagonal ![2]) ![1] 11)
      (envParamOf (Matrix.diagonal ![5]) ![0] 1) := by dsimp [φ]; rw [hθ0, hθ1]
  have hdet_pencil : detPencilAt φ = C 3 * X + C 2 := by
    refine Polynomial.funext fun lam ↦ ?_
    rw [eval_detPencilAt, hφ_eq,
      affineCovMatrixAt_pairParamOf (Matrix.isSymm_diagonal _) (Matrix.isSymm_diagonal _)]
    simp only [Matrix.det_fin_one, affineCovMatrix_apply, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero, eval_add, eval_mul, eval_C, eval_X]
    ring
  have hP_eq : P = C 93 * X ^ 2 + C 124 * X + C 33 := by
    refine Polynomial.funext fun lam ↦ ?_
    have hM (lam : ℝ) : affineCovMatrixAt φ lam = Matrix.diagonal ![2 + 3 * lam] := by
      rw [hφ_eq,
        affineCovMatrixAt_pairParamOf (Matrix.isSymm_diagonal _) (Matrix.isSymm_diagonal _)]
      ext i j; fin_cases i; fin_cases j
      simp only [affineCovMatrix_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_fin_one]; ring
    have hC (lam : ℝ) : affineTargetVecAt φ lam = ![1 - lam] := by
      rw [hφ_eq, affineTargetVecAt_pairParamOf]
      ext i; fin_cases i
      simp only [affineTargetVec_apply, Matrix.cons_val_fin_one]; ring
    have hadj (lam : ℝ) : (affineCovMatrixAt φ lam).adjugate = 1 := by
      rw [hM lam]; exact Matrix.adjugate_fin_one _
    have hdet_v (lam : ℝ) : (affineCovMatrixAt φ lam).det = 2 + 3 * lam := by
      rw [hM lam, Matrix.det_diagonal]; simp
    have hG : symMatrixOf (pairLeft φ) - symMatrixOf (pairRight φ) =
        Matrix.diagonal ![(-3 : ℝ)] := by
      rw [hφ_eq, pairLeft_pairParamOf, pairRight_pairParamOf,
        symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
        symMatrixOf_envParamOf (Matrix.isSymm_diagonal _)]
      ext i j; fin_cases i; fin_cases j; norm_num
    have hb : crossVecOf (pairLeft φ) - crossVecOf (pairRight φ) = ![1] := by
      rw [hφ_eq, pairLeft_pairParamOf, pairRight_pairParamOf, crossVecOf_envParamOf,
        crossVecOf_envParamOf]
      ext i; fin_cases i; norm_num
    have hc : targetSqOf (pairLeft φ) - targetSqOf (pairRight φ) = 10 := by
      rw [hφ_eq, pairLeft_pairParamOf, pairRight_pairParamOf, targetSqOf_envParamOf,
        targetSqOf_envParamOf]
      norm_num
    dsimp [P]; rw [eval_lagrangePolyAt, hadj lam, hC lam, hdet_v lam, hG, hb, hc]
    simp only [Matrix.one_mulVec, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_one,
      Matrix.cons_val_zero, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    ring
  have hP_deg : P.natDegree = 2 := by rw [hP_eq]; compute_degree!
  have hP_ne : P ≠ 0 := by
    intro h0; have := congrArg (eval 0) h0; rw [hP_eq] at this; norm_num at this
  have hP_deg2 : P.degree = 2 := by rw [degree_eq_natDegree hP_ne, hP_deg]; rfl
  have hP_discr : P.discr = 3100 := by
    rw [discr_of_degree_eq_two hP_deg2, hP_eq]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hP_sep : P.Separable := (discr_ne_zero_iff hP_ne).mp (by rw [hP_discr]; norm_num)
  have hreg : IsRegularPairParam Nat.one_pos φ := by
    have hdet_deg : (detPencilAt φ).natDegree = 1 := by rw [hdet_pencil]; compute_degree!
    have hdet_ne : detPencilAt φ ≠ 0 := fun h ↦ by
      have := congrArg (eval 0) h; rw [hdet_pencil] at this; norm_num at this
    have hdet_sep : (detPencilAt φ).Separable := by
      have hdeg1 : (C (3 : ℝ) * X + C 2).degree = 1 := by compute_degree!
      have hd_ne : (detPencilAt φ).discr ≠ 0 := by
        rw [hdet_pencil, Polynomial.discr_of_degree_eq_one hdeg1]
        exact one_ne_zero
      exact (discr_ne_zero_iff hdet_ne).mp hd_ne
    refine ⟨hdet_deg, hdet_sep, fun lam hdet_lam ↦ ?_, hP_deg, hP_sep,
      fun lam hlag_lam ↦ ?_, ?_, ?_⟩
    · have hlam : lam = -(2 / 3) := by
        rw [← eval_detPencilAt, hdet_pencil] at hdet_lam
        simp only [eval_add, eval_mul, eval_C, eval_X] at hdet_lam; linarith
      have hinc : (inconsistencyAt φ Nat.one_pos).eval lam ≠ 0 := by
        rw [eval_inconsistencyAt, hφ_eq,
          affineCovMatrixAt_pairParamOf (Matrix.isSymm_diagonal _) (Matrix.isSymm_diagonal _),
          affineTargetVecAt_pairParamOf]
        have hadj1 : (affineCovMatrix (Matrix.diagonal ![2]) (Matrix.diagonal ![5]) lam).adjugate =
            1 := Matrix.adjugate_fin_one _
        rw [hadj1, Matrix.one_mulVec]
        simp only [affineTargetVec_apply, hlam]
        norm_num
      refine ⟨hinc, ?_⟩
      rintro ⟨β, hβ⟩
      have hc0 := congrFun hβ 0
      rw [hφ_eq,
        affineCovMatrixAt_pairParamOf (Matrix.isSymm_diagonal _) (Matrix.isSymm_diagonal _),
        affineTargetVecAt_pairParamOf] at hc0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, affineCovMatrix_apply,
        Matrix.diagonal_apply_eq, Matrix.cons_val_zero, affineTargetVec_apply] at hc0
      rw [hlam] at hc0; norm_num at hc0
    · change P.eval lam = 0 at hlag_lam
      rw [hdet_pencil]; simp only [eval_add, eval_mul, eval_C, eval_X]
      intro h0
      have hlam : lam = -(2 / 3) := by linarith
      rw [hP_eq, hlam] at hlag_lam
      simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X] at hlag_lam
      norm_num at hlag_lam
    · rw [eval_detDiffPoly, hφ_eq, pairLeft_pairParamOf, pairRight_pairParamOf,
        symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
        symMatrixOf_envParamOf (Matrix.isSymm_diagonal _)]
      norm_num [Matrix.det_fin_one]
    · rw [eval_critIncompatPoly, hφ_eq, pairLeft_pairParamOf, pairRight_pairParamOf,
        symMatrixOf_envParamOf (Matrix.isSymm_diagonal _),
        symMatrixOf_envParamOf (Matrix.isSymm_diagonal _), crossVecOf_envParamOf,
        crossVecOf_envParamOf, targetSqOf_envParamOf, targetSqOf_envParamOf]
      rw [Matrix.adjugate_fin_one, Matrix.det_fin_one, Matrix.one_mulVec]
      norm_num [dotProduct, Fin.sum_univ_one]
  have hroot1 : ∃ r₁ ∈ Set.Ioo (-1 : ℝ) (-2 / 3), P.IsRoot r₁ := by
    have hm : P.eval (-1 : ℝ) = 2 := by rw [hP_eq]; norm_num
    have hp : P.eval (-2 / 3 : ℝ) = -25 / 3 := by rw [hP_eq]; norm_num
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (P.eval (-2 / 3 : ℝ)) (P.eval (-1 : ℝ)) :=
      ⟨by linarith [hp], by linarith [hm]⟩
    obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ -2 / 3)
      P.continuous.continuousOn h0_mem
    exact ⟨r₁, hr₁_mem, hr₁_eq⟩
  have hroot2 : ∃ r₂ ∈ Set.Ioo (-2 / 3 : ℝ) 0, P.IsRoot r₂ := by
    have hm : P.eval (-2 / 3 : ℝ) = -25 / 3 := by rw [hP_eq]; norm_num
    have hp : P.eval (0 : ℝ) = 33 := by rw [hP_eq]; norm_num
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (P.eval (-2 / 3 : ℝ)) (P.eval (0 : ℝ)) :=
      ⟨by linarith [hm], by linarith [hp]⟩
    obtain ⟨r₂, hr₂_mem, hr₂_eq⟩ := intermediate_value_Ioo (by norm_num : (-2 / 3 : ℝ) ≤ 0)
      P.continuous.continuousOn h0_mem
    exact ⟨r₂, hr₂_mem, hr₂_eq⟩
  obtain ⟨r₁, hr₁_Ioo, hr₁⟩ := hroot1
  obtain ⟨r₂, hr₂_Ioo, hr₂⟩ := hroot2
  have hP_vieta (x : ℝ) : P.eval x = 93 * (x - r₁) * (x - r₂) := by
    have hev (y : ℝ) : P.eval y = 93 * y ^ 2 + 124 * y + 33 := by
      rw [hP_eq]; simp
    have h1 : 93 * r₁ ^ 2 + 124 * r₁ + 33 = 0 := hev r₁ ▸ hr₁.eq_zero
    have h2 : 93 * r₂ ^ 2 + 124 * r₂ + 33 = 0 := hev r₂ ▸ hr₂.eq_zero
    have hdiff_r : r₁ - r₂ ≠ 0 := by linarith [hr₁_Ioo.2, hr₂_Ioo.1]
    have hfac : (r₁ - r₂) * (93 * (r₁ + r₂) + 124) = 0 := by linear_combination h1 - h2
    have hsum : 93 * (r₁ + r₂) + 124 = 0 := (mul_eq_zero.mp hfac).resolve_left hdiff_r
    rw [hev x]; linear_combination (x - r₁) * hsum + h1
  have hroots_len : (sortedRealRoots P).length = 2 := by
    have h2 : 2 ≤ (sortedRealRoots P).length := by
      have hsub : ({r₁, r₂} : Finset ℝ) ⊆ P.roots.toFinset := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Multiset.mem_toFinset.mpr ((mem_roots hP_ne).mpr hr₁)
        · rw [Finset.mem_singleton.mp hx]
          exact Multiset.mem_toFinset.mpr ((mem_roots hP_ne).mpr hr₂)
      have hne : r₁ ≠ r₂ := by linarith [hr₁_Ioo.2, hr₂_Ioo.1]
      rw [length_sortedRealRoots, ← Finset.card_pair hne]
      exact Finset.card_le_card hsub
    exact le_antisymm ((length_sortedRealRoots_le_natDegree P).trans_eq hP_deg) h2
  have hno_rat : ∀ q : ℚ, P.eval (q : ℝ) ≠ 0 := fun q hq ↦ by
    rw [hP_eq] at hq
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hq
    have hsq : (((93 * q + 62) / 5 : ℚ) : ℝ) ^ 2 = 31 := by push_cast; linarith
    have hirr : Irrational (√31) := Nat.Prime.irrational_sqrt (by decide : Nat.Prime 31)
    have hsq' : (((93 * q + 62) / 5 : ℚ) : ℝ) ^ 2 = (√31) ^ 2 :=
      hsq.trans (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 31)).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with hpos | hneg
    · exact hirr ⟨(93 * q + 62) / 5, hpos⟩
    · exact hirr ⟨-((93 * q + 62) / 5), by push_cast at hneg ⊢; linarith⟩
  have hR_rat : ∃ qR : ℚ, lagrangeBound P + 1 = (qR : ℝ) := by
    have hlead : P.leadingCoeff = 93 := by rw [leadingCoeff, hP_deg, hP_eq]; simp
    have hc0 : P.coeff 0 = 33 := by rw [hP_eq]; simp
    have hc1 : P.coeff 1 = 124 := by rw [hP_eq]; simp
    have hval : lagrangeBound P = max 1 (|124 / 93| + |33 / 93|) := by
      rw [lagrangeBound_def, hP_deg, hlead, Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1,
        add_comm (|33 / 93|)]
    have hmax : lagrangeBound P = 157 / 93 := by rw [hval]; norm_num
    refine ⟨157 / 93 + 1, ?_⟩
    rw [hmax]; push_cast; norm_num
  refine ⟨isProbabilityMeasure_unifBool3, hB_ok, hce, hdiff_pd, hreg, hP_eq, hP_deg,
    hroots_len, fun n₁ n₂ c M hc hM hstep ↦ ?_⟩
  have hspec := gridRootApprox_lagrange_mahler hP_sep hM hstep c
  let R := lagrangeBound P + 1
  obtain ⟨qR, hqR⟩ := hR_rat
  have hgrid_ne (k : ℕ) : P.eval (gridPoint R M k) ≠ 0 := by
    rw [gridPoint_def]; dsimp only [R]; rw [hqR]
    exact_mod_cast hno_rat (-qR + (k : ℚ) * (2 * qR / M))
  have hcount_ge : 2 ≤ (List.range M).countP (fun k ↦
      P.eval (gridPoint R M k) ≠ 0 ∧
        P.eval (gridPoint R M k) * P.eval (gridPoint R M (k + 1)) < 0) := by
    have hsep_roots := realRootSepBound_le_abs_sub hP_ne hr₁ hr₂
      (by linarith [hr₁_Ioo.2, hr₂_Ioo.1])
    have hr_sub_ge : realRootSepBound P ≤ r₂ - r₁ := by
      have hr12 : r₁ < r₂ := by linarith [hr₁_Ioo.2, hr₂_Ioo.1]
      rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hr12)] at hsep_roots
    have hr1_Ico : r₁ ∈ Set.Ico (-R) R := by
      have h := abs_le.mp (abs_le_lagrangeBound hP_ne hr₁)
      exact ⟨by dsimp [R]; linarith [h.1], by dsimp [R]; linarith [h.2]⟩
    have hr2_Ico : r₂ ∈ Set.Ico (-R) R := by
      have h := abs_le.mp (abs_le_lagrangeBound hP_ne hr₂)
      exact ⟨by dsimp [R]; linarith [h.1], by dsimp [R]; linarith [h.2]⟩
    have hex_k (r : ℝ) (hr_mem : r ∈ Set.Ico (-R) R) (hr_root : P.IsRoot r) :
        ∃ k < M, r ∈ Set.Ioo (gridPoint R M k) (gridPoint R M (k + 1)) := by
      let S : Finset ℕ := (Finset.range M).filter fun k ↦ gridPoint R M k ≤ r
      have h0_mem : 0 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hM, by rw [gridPoint_zero]; exact hr_mem.1⟩
      let k₀ := S.max' ⟨0, h0_mem⟩
      have hk₀_mem := Finset.mem_filter.mp (S.max'_mem ⟨0, h0_mem⟩)
      have hk₀_lt : k₀ < M := Finset.mem_range.mp hk₀_mem.1
      have hk₀_succ : r < gridPoint R M (k₀ + 1) := by
        by_contra hge
        have hlt : k₀ + 1 < M := by
          by_contra hm_ge
          have heq : k₀ + 1 = M := by omega
          have hR_eq : gridPoint R M (k₀ + 1) = R := by rw [heq]; exact gridPoint_self R hM
          linarith [hr_mem.2, not_lt.mp hge]
        exact Nat.not_succ_le_self k₀
          (S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, not_lt.mp hge⟩))
      have hne_a : r ≠ gridPoint R M k₀ := fun heq ↦ hgrid_ne k₀ (heq ▸ hr_root.eq_zero)
      exact ⟨k₀, hk₀_lt, lt_of_le_of_ne hk₀_mem.2 hne_a.symm, hk₀_succ⟩
    obtain ⟨k₁, hk₁_lt, hk₁_Ioo⟩ := hex_k r₁ hr1_Ico hr₁
    obtain ⟨k₂, hk₂_lt, hk₂_Ioo⟩ := hex_k r₂ hr2_Ico hr₂
    have hlen (k : ℕ) : gridPoint R M (k + 1) - gridPoint R M k = 2 * R / M := by
      simp only [gridPoint_def, Nat.cast_add, Nat.cast_one]; ring
    have hsign₁ : P.eval (gridPoint R M k₁) * P.eval (gridPoint R M (k₁ + 1)) < 0 := by
      have ha_r1 : gridPoint R M k₁ < r₁ := hk₁_Ioo.1
      have hb_r1 : r₁ < gridPoint R M (k₁ + 1) := hk₁_Ioo.2
      have hb_r2 : gridPoint R M (k₁ + 1) < r₂ := by linarith [hlen k₁, hstep, hr_sub_ge]
      have ha_r2 : gridPoint R M k₁ < r₂ := ha_r1.trans (by linarith [hr₁_Ioo.2, hr₂_Ioo.1])
      rw [hP_vieta, hP_vieta]
      have ha_pos : 0 < 93 * (gridPoint R M k₁ - r₁) * (gridPoint R M k₁ - r₂) := by
        nlinarith
      have hb_neg : 93 * (gridPoint R M (k₁ + 1) - r₁) * (gridPoint R M (k₁ + 1) - r₂) < 0 := by
        nlinarith
      nlinarith
    have hsign₂ : P.eval (gridPoint R M k₂) * P.eval (gridPoint R M (k₂ + 1)) < 0 := by
      have ha_r2 : gridPoint R M k₂ < r₂ := hk₂_Ioo.1
      have hb_r2 : r₂ < gridPoint R M (k₂ + 1) := hk₂_Ioo.2
      have hr1_a : r₁ < gridPoint R M k₂ := by linarith [hlen k₂, hstep, hr_sub_ge]
      have hr1_b : r₁ < gridPoint R M (k₂ + 1) := hr1_a.trans (ha_r2.trans hb_r2)
      rw [hP_vieta, hP_vieta]
      have ha_neg : 93 * (gridPoint R M k₂ - r₁) * (gridPoint R M k₂ - r₂) < 0 := by nlinarith
      have hb_pos : 0 < 93 * (gridPoint R M (k₂ + 1) - r₁) * (gridPoint R M (k₂ + 1) - r₂) := by
        nlinarith
      nlinarith
    have hk_ne : k₁ ≠ k₂ := by
      rintro rfl
      linarith [hlen k₁, hk₁_Ioo.1, hk₂_Ioo.2, hstep, hr_sub_ge]
    have hnodup : ((List.range M).filter (fun k ↦
        decide (P.eval (gridPoint R M k) ≠ 0 ∧
          P.eval (gridPoint R M k) * P.eval (gridPoint R M (k + 1)) < 0))).Nodup :=
      List.nodup_range.filter _
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnodup]
    refine (Finset.card_pair hk_ne).symm.trans_le (Finset.card_le_card ?_)
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨⟨hk₁_lt, hgrid_ne k₁, hsign₁⟩, ⟨hk₂_lt, hgrid_ne k₂, hsign₂⟩⟩
  have hcount_le : (List.range M).countP (fun k ↦
      P.eval (gridPoint R M k) ≠ 0 ∧
        P.eval (gridPoint R M k) * P.eval (gridPoint R M (k + 1)) < 0) ≤ 2 := by
    have h := hspec.2.2.1
    rw [gridBisectStepCount_def, hroots_len] at h
    exact Nat.le_of_mul_le_mul_right h hc
  have hcount_eq : (List.range M).countP (fun k ↦
      P.eval (gridPoint R M k) ≠ 0 ∧
        P.eval (gridPoint R M k) * P.eval (gridPoint R M (k + 1)) < 0) = 2 :=
    le_antisymm hcount_le hcount_ge
  have htot : totalBisectStepCount θ (fun _ _ ↦ M) c = 2 * c := by
    rw [totalBisectStepCount_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have hpair01 : pairBisectStepCount φ M c = 2 * c := by
      have hex : ∃ β : Fin 1 → ℝ, quadRiskDiffAt φ β = 0 := by
        have hdet1 : (affineCovMatrixAt φ r₁).det ≠ 0 := by
          rw [← eval_detPencilAt]; exact hreg.2.2.2.2.2.1 r₁ hr₁.eq_zero
        have hev := hr₁.eq_zero
        rw [eval_lagrangePolyAt_eq_det_sq_mul_quadRiskDiff φ hdet1] at hev
        exact ⟨_, (mul_eq_zero.mp hev).resolve_left (pow_ne_zero 2 hdet1)⟩
      classical
      change (if ∃ β : Fin 1 → ℝ, quadRiskDiffAt φ β = 0 then
        gridBisectStepCount P R M c else 0) = 2 * c
      rw [ite_eq_left hex, gridBisectStepCount_def, hcount_eq]
    have h00 : ¬ ((0 : Fin 2) < 0) := lt_irrefl 0
    have h01 : (0 : Fin 2) < 1 := Fin.zero_lt_one
    simp only [h00, h01, ↓reduceIte, zero_add]
    exact hpair01
  refine ⟨htot, ?_⟩
  rw [htot, Nat.sub_self, zero_mul]
  exact Nat.mul_pos two_pos hc

end Section42Counterexamples

end Papers.arxiv_2307_15350

end
