module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunbochen Tang, Anuradha M. Annaswamy,
   "Indirect Adaptive Optimal Control in the Presence of Input Saturation", arXiv:2303.06221,
   https://arxiv.org/abs/2303.06221. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06221.ProblemFormulation
public import Papers.arxiv_2303_06221.ConstrainedLQTOptimality
public import Papers.arxiv_2303_06221.PersistentExcitation
public import Papers.arxiv_2303_06221.MSACStability
public import Papers.arxiv_2303_06221.MSACBoundedness
public import Papers.arxiv_2303_06221.ParameterConvergence
public import Papers.arxiv_2303_06221.NumericalBenchmark

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.GlobalRay
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2303_06221.ConstrainedLQT
import Papers.arxiv_2303_06221.ConstrainedLQTNecessity
import Papers.arxiv_2303_06221.HOTStability
import Papers.arxiv_2303_06221.MSACExistence
import Papers.arxiv_2303_06221.PolicyEvalExistence

/-!
# End-to-End Joint Non-Vacuity Witnesses (`arXiv:2303.06221`)

Non-degenerate joint satisfiability witnesses (under standard Lean axioms) instantiating the
headline theorems of Sections II–V of Sunbochen Tang and Anuradha M. Annaswamy, *Indirect
Adaptive Optimal Control in the Presence of Input Saturation*, `arXiv:2303.06221`:

- `Papers.arxiv_2303_06221.witness_msac_stability_and_barbalat`: unstable `Fin 2 × Fin 2`
  plant instantiating `exists_isMSACHOTClosedLoopSol_of_gains`, `msac_stability`, and
  `msac_stability_with_barbalat`.
- `Papers.arxiv_2303_06221.witness_policyEval_and_quadValue_sensitivity`: Section V benchmark
  instantiation of `IsKnownDesiredTrajectory`, `exists_isUnconstrainedLQTSol`,
  `exists_isPolicyEvalSol`, and `quadValue_sub_quadValue_uc_le_sq`.
- `Papers.arxiv_2303_06221.witness_constrainedLQT_necessity_saturated`: strictly saturated
  `Fin 2 × Fin 2` LQT witness instantiating `lqtCost_sub_lqtCost_ge_of_isAdjointSol` and
  `isAdjointSol_and_weightedProj_of_isMinOn_lqtCost`.
- `Papers.arxiv_2303_06221.witness_mpc_optGap_plantRHS_of_unsaturated`: closed-loop Section V
  MPC Carathéodory trajectory witness instantiating `mpc_optGap_le_sq_plantRHS_of_unsaturated`
  and `quadValue_le_lqtCost_of_isUnconstrainedLQTSol`.
- `Papers.arxiv_2303_06221.witness_hot_finiteTime_paramErr_peSubinterval`: `Fin 2 × Fin 1`
  High-Order Tuner PE witness instantiating
  `exists_frobNormSq_msac_augParamErr_le_of_peSubinterval` and
  `isUniformlyAsymptoticallyStable_msac_augOrigin_of_peSubinterval` on a nonzero `IsHOTPESystem`
  trajectory for `benchRefRegressor`.
-/

public section

namespace Papers.arxiv_2303_06221

open Filter MeasureTheory Matrix Set Topology
open scoped InnerProductSpace MatrixOrder

section PrivateHelpers

private def augColEquiv' {n_x n_u : ℕ} :
    Fin (n_x + 2 * n_u) ≃ (Fin n_x ⊕ Fin n_u) ⊕ Fin n_u :=
  ((finCongr (by omega : n_x + 2 * n_u = (n_x + n_u) + n_u)).trans
    finSumFinEquiv.symm).trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))

private theorem splitAugCol_augColEquiv'_symm {n_x n_u : ℕ}
    (s : (Fin n_x ⊕ Fin n_u) ⊕ Fin n_u) : splitAugCol (augColEquiv'.symm s) = s := by
  cases s with
  | inl s1 => cases s1 <;> simp [splitAugCol_def, augColEquiv']
  | inr _ => simp [splitAugCol_def, augColEquiv']

private theorem hasDerivAt_fst' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {f' : E × F} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ (f s).1) f'.1 t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt t hf

private theorem hasDerivAt_snd' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {f' : E × F} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ (f s).2) f'.2 t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt t hf

private theorem hasDerivAt_const_weightedNormSq {n_x : ℕ} {P : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hSym : P.IsSymm) {x : ℝ → EuclideanSpace ℝ (Fin n_x)} {dx : EuclideanSpace ℝ (Fin n_x)}
    {t : ℝ} (hx : HasDerivAt x dx t) :
    HasDerivAt (fun s ↦ Optimization.weightedNormSq P (x s))
      (2 * ⟪P.toEuclideanLin (x t), dx⟫_ℝ) t := by
  refine (hx.inner ℝ ((matCLM P).hasFDerivAt.comp_hasDerivAt t hx)).congr_deriv ?_
  dsimp only [Function.comp_apply, matCLM_apply]
  rw [real_inner_comm (P.toEuclideanLin dx) (x t),
    Optimization.isAdjointPair_toEuclideanLin_transpose, hSym.eq,
    real_inner_comm (P.toEuclideanLin (x t)) dx, ← two_mul]

private theorem two_inner_P_A_eq_neg_Q {n_x : ℕ} {A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hSym : P.IsSymm) (hLyap : A_mᵀ * P + P * A_m = -Q) (v : EuclideanSpace ℝ (Fin n_x)) :
    2 * ⟪P.toEuclideanLin v, A_m.toEuclideanLin v⟫_ℝ = -Optimization.weightedNormSq Q v := by
  have h1 : ⟪v, (A_mᵀ * P).toEuclideanLin v⟫_ℝ = ⟪P.toEuclideanLin v, A_m.toEuclideanLin v⟫_ℝ := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [← Optimization.isAdjointPair_toEuclideanLin_transpose, real_inner_comm]
  have h2 : ⟪v, (P * A_m).toEuclideanLin v⟫_ℝ = ⟪P.toEuclideanLin v, A_m.toEuclideanLin v⟫_ℝ := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [Optimization.isAdjointPair_toEuclideanLin_transpose, hSym.eq]
  have hsum : Optimization.weightedNormSq (A_mᵀ * P + P * A_m) v =
      2 * ⟪P.toEuclideanLin v, A_m.toEuclideanLin v⟫_ℝ := by
    rw [Optimization.weightedNormSq_def, map_add Matrix.toEuclideanLin, LinearMap.add_apply,
      inner_add_right]; linarith
  rw [hLyap, Optimization.weightedNormSq_def, map_neg Matrix.toEuclideanLin,
    LinearMap.neg_apply, inner_neg_right] at hsum; exact hsum.symm

private theorem inner_P_Bp_eq {n_x n_u : ℕ} (B_p : Matrix (Fin n_x) (Fin n_u) ℝ)
    (P : Matrix (Fin n_x) (Fin n_x) ℝ) (u : EuclideanSpace ℝ (Fin n_x))
    (v : EuclideanSpace ℝ (Fin n_u)) :
    ⟪P.toEuclideanLin u, B_p.toEuclideanLin v⟫_ℝ = ⟪(B_pᵀ * P).toEuclideanLin u, v⟫_ℝ := by
  rw [real_inner_comm, Optimization.isAdjointPair_toEuclideanLin_transpose, real_inner_comm]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private theorem norm_vec2_fst (a : ℝ) :
    ‖(!₂[a, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ = |a| := by
  have h0 : (!₂[a, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 0 = a := by simp
  have h1 : (!₂[a, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, h0, h1, Real.norm_eq_abs, norm_zero,
    zero_pow two_ne_zero, add_zero, Real.sqrt_sq (abs_nonneg a)]

private theorem hasDerivAt_vec2_fst {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (!₂[f s, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))) !₂[f', (0 : ℝ)] t := by
  have hpi : HasDerivAt (fun s ↦ (EuclideanSpace.equiv (Fin 2) ℝ) !₂[f s, (0 : ℝ)])
      (EuclideanSpace.equiv (Fin 2) ℝ !₂[f', (0 : ℝ)]) t := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [EuclideanSpace.equiv] using hf
    · simpa [EuclideanSpace.equiv] using hasDerivAt_const t (0 : ℝ)
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    hpi).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp [EuclideanSpace.equiv])

private theorem norm_matCLM_one_fin2 : ‖matCLM (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
  have hid : matCLM (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    ext v i; simp [matCLM_apply]
  rw [hid, ContinuousLinearMap.norm_id]

private theorem norm_matCLM_smul_one_fin2_le {c : ℝ} (hc : 0 ≤ c) :
    ‖matCLM (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v ↦ ?_
  have h : matCLM (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) v = c • v := by
    ext i; fin_cases i <;> simp [matCLM_apply]
  rw [h, norm_smul, Real.norm_of_nonneg hc]

private theorem inv_one_fin2 : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 := by
  simpa only [one_mul] using Matrix.mul_nonsing_inv (1 : Matrix (Fin 2) (Fin 2) ℝ) (by simp)

private theorem continuousOn_const_matrix_mul_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ)
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {s : Set ℝ} (hM : ContinuousOn M s) :
    ContinuousOn (fun t ↦ A * M t) s := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  have heq : (fun t ↦ (A * M t) i j) = fun t ↦ A i 0 * M t 0 j + A i 1 * M t 1 j :=
    funext fun t ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [heq]
  exact (continuousOn_const.mul ((continuousOn_pi.mp (continuousOn_pi.mp hM 0)) j)).add
    (continuousOn_const.mul ((continuousOn_pi.mp (continuousOn_pi.mp hM 1)) j))

private theorem frobNormSq_nonneg' {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobNormSq A := by
  rw [frobNormSq_def]; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem eq_zero_of_frobNormSq_eq_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (h : frobNormSq A = 0) : A = 0 := by
  rw [frobNormSq_def] at h; ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ sq_nonneg (A a b))).mp h i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦
    sq_nonneg (A i b))).mp h1 j (Finset.mem_univ j))

private theorem norm_matCLM_benchAm_le : ‖matCLM benchAm‖ ≤ 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  have hsq : ‖matCLM benchAm v‖ ^ 2 ≤ (3 * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [matCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      benchAm_def, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
  nlinarith [norm_nonneg (matCLM benchAm v), norm_nonneg v]

private noncomputable def benchXdDeriv2 (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-(Real.sin t + 9 * Real.sin (3 * t) + 25 * Real.sin (5 * t) + 49 * Real.sin (7 * t)),
     -(4 * Real.sin (2 * t) + 16 * Real.sin (4 * t) + 36 * Real.sin (6 * t))]

private noncomputable def benchRefInputDeriv (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  -(benchAm.toEuclideanLin (benchXdDeriv t)) + benchXdDeriv2 t

private noncomputable def benchRefRegressorDeriv' (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(benchXdDeriv t) 0, (benchXdDeriv t) 1, (benchRefInputDeriv t) 0, (benchRefInputDeriv t) 1]

private theorem hasDerivAt_benchRefRegressor' (t : ℝ) :
    HasDerivAt benchRefRegressor (benchRefRegressorDeriv' t) t := by
  have hcos : ∀ k : ℝ, HasDerivAt (fun s ↦ Real.cos (k * s)) (-(k * Real.sin (k * t))) t :=
    fun k ↦ by
      have h := (Real.hasDerivAt_cos (k * t)).comp t ((hasDerivAt_id t).const_mul k)
      dsimp only [Function.comp_def] at h; convert h using 1; ring
  have hd2 : HasDerivAt benchXdDeriv (benchXdDeriv2 t) t := by
    have hpi : HasDerivAt (fun s ↦ (EuclideanSpace.equiv (Fin 2) ℝ) (benchXdDeriv s))
        (EuclideanSpace.equiv (Fin 2) ℝ (benchXdDeriv2 t)) t := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · have heq : (fun s ↦ benchXdDeriv s 0) = fun s ↦
            Real.cos s + 3 * Real.cos (3 * s) + 5 * Real.cos (5 * s) + 7 * Real.cos (7 * s) :=
          funext fun s ↦ by simp [benchXdDeriv_def]
        change HasDerivAt (fun s ↦ benchXdDeriv s 0) (benchXdDeriv2 t 0) t; rw [heq]
        refine ((((Real.hasDerivAt_cos t).add ((hcos 3).const_mul 3)).add
          ((hcos 5).const_mul 5)).add ((hcos 7).const_mul 7)).congr_deriv ?_
        simp [benchXdDeriv2]; ring
      · have heq : (fun s ↦ benchXdDeriv s 1) = fun s ↦
            2 * Real.cos (2 * s) + 4 * Real.cos (4 * s) + 6 * Real.cos (6 * s) :=
          funext fun s ↦ by simp [benchXdDeriv_def]
        change HasDerivAt (fun s ↦ benchXdDeriv s 1) (benchXdDeriv2 t 1) t; rw [heq]
        refine ((((hcos 2).const_mul 2).add ((hcos 4).const_mul 4)).add
          ((hcos 6).const_mul 6)).congr_deriv ?_
        simp [benchXdDeriv2]; ring
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt t
      hpi).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [EuclideanSpace.equiv])
  have hrin : HasDerivAt benchRefInput (benchRefInputDeriv t) t := by
    have heq : benchRefInput = fun s ↦ -(benchAm.toEuclideanLin (benchXd s)) + benchXdDeriv s :=
      funext fun s ↦ by simpa [benchBm_def] using bench_refSystem_apply s
    rw [heq]
    exact (((matCLM benchAm).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_benchXd t)).neg).add hd2
  have hpi : HasDerivAt (fun s ↦ (EuclideanSpace.equiv (Fin 4) ℝ) (benchRefRegressor s))
      (EuclideanSpace.equiv (Fin 4) ℝ (benchRefRegressorDeriv' t)) t := by
    rw [hasDerivAt_pi]; intro k; fin_cases k
    · exact ((EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_benchXd t)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [benchRefRegressor_def, EuclideanSpace.equiv])
        |>.congr_deriv (by simp [benchRefRegressorDeriv'])
    · exact ((EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_benchXd t)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [benchRefRegressor_def, EuclideanSpace.equiv])
        |>.congr_deriv (by simp [benchRefRegressorDeriv'])
    · exact ((EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
        hrin).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [benchRefRegressor_def, EuclideanSpace.equiv])
        |>.congr_deriv (by simp [benchRefRegressorDeriv'])
    · exact ((EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt t
        hrin).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp [benchRefRegressor_def, EuclideanSpace.equiv])
        |>.congr_deriv (by simp [benchRefRegressorDeriv'])
  exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    hpi).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp [EuclideanSpace.equiv])

private theorem norm_benchRefRegressorDeriv'_le (t : ℝ) : ‖benchRefRegressorDeriv' t‖ ≤ 210 := by
  have hd2_0 : |benchXdDeriv2 t 0| ≤ 84 := by
    have h0 : benchXdDeriv2 t 0 =
        -(Real.sin t + 9 * Real.sin (3 * t) + 25 * Real.sin (5 * t) + 49 * Real.sin (7 * t)) := by
      simp [benchXdDeriv2]
    rw [h0, abs_neg]
    have ha := abs_add_le
      (Real.sin t + 9 * Real.sin (3 * t) + 25 * Real.sin (5 * t)) (49 * Real.sin (7 * t))
    have hb := abs_add_le (Real.sin t + 9 * Real.sin (3 * t)) (25 * Real.sin (5 * t))
    have hc := abs_add_le (Real.sin t) (9 * Real.sin (3 * t))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9)] at hc
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 25)] at hb
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 49)] at ha
    linarith [Real.abs_sin_le_one t, Real.abs_sin_le_one (3 * t),
      Real.abs_sin_le_one (5 * t), Real.abs_sin_le_one (7 * t)]
  have hd2_1 : |benchXdDeriv2 t 1| ≤ 56 := by
    have h1 : benchXdDeriv2 t 1 =
        -(4 * Real.sin (2 * t) + 16 * Real.sin (4 * t) + 36 * Real.sin (6 * t)) := by
      simp [benchXdDeriv2]
    rw [h1, abs_neg]
    have ha := abs_add_le (4 * Real.sin (2 * t) + 16 * Real.sin (4 * t)) (36 * Real.sin (6 * t))
    have hb := abs_add_le (4 * Real.sin (2 * t)) (16 * Real.sin (4 * t))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)] at hb
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 36)] at ha
    linarith [Real.abs_sin_le_one (2 * t), Real.abs_sin_le_one (4 * t),
      Real.abs_sin_le_one (6 * t)]
  have hd2_le : ‖benchXdDeriv2 t‖ ≤ 140 := by
    have hsq : ‖benchXdDeriv2 t‖ ^ 2 ≤ 140 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
      nlinarith [abs_nonneg (benchXdDeriv2 t 0), abs_nonneg (benchXdDeriv2 t 1)]
    nlinarith [norm_nonneg (benchXdDeriv2 t)]
  have hrin_le : ‖benchRefInputDeriv t‖ ≤ 200 := by
    rw [benchRefInputDeriv]
    have h1 := (norm_add_le _ _).trans (add_le_add ((norm_neg _).le.trans
      ((norm_toEuclideanLin_le benchAm (benchXdDeriv t)).trans (mul_le_mul norm_matCLM_benchAm_le
        (norm_benchXdDeriv_le t) (norm_nonneg _) (by norm_num)))) hd2_le)
    linarith
  have hsq : ‖benchRefRegressorDeriv' t‖ ^ 2 ≤ 210 ^ 2 := by
    have hsum : ‖benchRefRegressorDeriv' t‖ ^ 2 =
        ‖benchXdDeriv t‖ ^ 2 + ‖benchRefInputDeriv t‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [benchRefRegressorDeriv']; ring
    rw [hsum]; nlinarith [norm_benchXdDeriv_le t, hrin_le, norm_nonneg (benchXdDeriv t),
      norm_nonneg (benchRefInputDeriv t)]
  nlinarith [norm_nonneg (benchRefRegressorDeriv' t)]

private theorem norm_benchRefRegressor_le (t : ℝ) : ‖benchRefRegressor t‖ ≤ 40 := by
  have hsum : ‖benchRefRegressor t‖ ^ 2 = ‖benchXd t‖ ^ 2 + ‖benchRefInput t‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [benchRefRegressor_def]; ring
  nlinarith [norm_benchXd_le t, norm_benchRefInput_le t, norm_nonneg (benchXd t),
    norm_nonneg (benchRefInput t), norm_nonneg (benchRefRegressor t)]

private abbrev HOTPEState :=
  EuclideanSpace ℝ (Fin 2) × (Fin 1 → Fin 4 → ℝ) × (Fin 1 → Fin 4 → ℝ)

private def hotBp : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
private def hotLam : Fin 1 → ℝ := ![(1 : ℝ)]

private theorem hotAugParamMask_eq_true (i : Fin 1) (j : Fin (2 + 2 * 1)) :
    augParamMask (n_x := 2) (n_u := 1) i j = true := by
  rw [augParamMask_def]; cases splitAugCol j with
  | inl _ => rfl | inr iu => simp [Subsingleton.elim i iu]

private theorem hotAugBlockWeight_eq_one (i : Fin 1) (j : Fin (2 + 2 * 1)) :
    augBlockWeight (n_x := 2) hotLam i j = 1 := by
  rw [augBlockWeight_def]; cases splitAugCol j with
  | inl _ => fin_cases i; rfl | inr _ => rfl

private theorem hotBp_fullColumnRank (v : EuclideanSpace ℝ (Fin 1)) :
    (1 : ℝ) * ‖v‖ ≤ ‖hotBp.toEuclideanLin v‖ := by
  have heq : ‖hotBp.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [hotBp, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  nlinarith [norm_nonneg (hotBp.toEuclideanLin v), norm_nonneg v]

private theorem norm_matCLM_hotBpT_benchLyapP_le : ‖matCLM (hotBpᵀ * benchLyapP)‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  have hsq : ‖matCLM (hotBpᵀ * benchLyapP) v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
      Fin.sum_univ_two]
    have h0 : (matCLM (hotBpᵀ * benchLyapP) v) 0 = v 0 + (1 / 3 : ℝ) * v 1 := by
      simp [matCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.mul_apply, hotBp, benchLyapP_def]
    rw [h0]; simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
  nlinarith [norm_nonneg (matCLM (hotBpᵀ * benchLyapP) v), norm_nonneg v]

private noncomputable def hotPEField (s : ℝ) (z : HOTPEState) : HOTPEState :=
  let Φ := benchRefRegressor (s - 1)
  (benchAm.toEuclideanLin z.1 + hotBp.toEuclideanLin ((Matrix.of z.2.2).toEuclideanLin Φ),
    fun i j ↦ (-1 : ℝ) * ((hotBpᵀ * benchLyapP).toEuclideanLin z.1 i) * Φ j,
    fun i j ↦ (-1 * (1 + 10 * ‖Φ‖ ^ 2)) * (z.2.2 i j - z.2.1 i j))

private theorem hotPEField_zero (s : ℝ) : hotPEField s 0 = 0 :=
  Prod.ext (by simp [hotPEField]) (Prod.ext (by ext i j; simp [hotPEField])
    (by ext i j; simp [hotPEField]))

private theorem continuous_hotPEField (z : HOTPEState) : Continuous (fun s ↦ hotPEField s z) := by
  have hΦ : Continuous (fun s : ℝ ↦ benchRefRegressor (s - 1)) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_benchRefRegressor' t).continuousAt).comp
      (continuous_id.sub continuous_const)
  exact (continuous_const.add
    ((matCLM hotBp).continuous.comp ((matCLM (Matrix.of z.2.2)).continuous.comp hΦ))).prodMk
    ((continuous_pi fun _ ↦ continuous_pi fun j ↦
      continuous_const.mul ((EuclideanSpace.proj j).continuous.comp hΦ)).prodMk
      (continuous_pi fun _ ↦ continuous_pi fun _ ↦
        (continuous_const.mul (continuous_const.add
          (continuous_const.mul (hΦ.norm.pow 2)))).mul continuous_const))

private theorem norm_hotPEField_sub_le (s : ℝ) (z₁ z₂ : HOTPEState) :
    ‖hotPEField s z₁ - hotPEField s z₂‖ ≤ 32002 * ‖z₁ - z₂‖ := by
  set d : ℝ := ‖z₁ - z₂‖; have hd : 0 ≤ d := norm_nonneg _
  have he : ‖z₁.1 - z₂.1‖ ≤ d := le_max_left _ _
  have hΞ : ‖z₁.2.1 - z₂.2.1‖ ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have hΘ : ‖z₁.2.2 - z₂.2.2‖ ≤ d := (le_max_right _ _).trans (le_max_right _ _)
  set Φ := benchRefRegressor (s - 1); have hΦ_le : ‖Φ‖ ≤ 40 := norm_benchRefRegressor_le (s - 1)
  have h1 : ‖(hotPEField s z₁).1 - (hotPEField s z₂).1‖ ≤ 32002 * d := by
    rw [show (hotPEField s z₁).1 - (hotPEField s z₂).1 = benchAm.toEuclideanLin (z₁.1 - z₂.1) +
        hotBp.toEuclideanLin ((Matrix.of (z₁.2.2 - z₂.2.2)).toEuclideanLin Φ) by
      ext i; simp only [hotPEField, Φ, PiLp.sub_apply, PiLp.add_apply, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Fin.sum_univ_two,
        Fin.sum_univ_four, Fin.sum_univ_one]; ring]
    have ha : ‖benchAm.toEuclideanLin (z₁.1 - z₂.1)‖ ≤ 3 * d :=
      (norm_toEuclideanLin_le benchAm _).trans
        (mul_le_mul norm_matCLM_benchAm_le he (norm_nonneg _) (by norm_num))
    have hb : ‖hotBp.toEuclideanLin ((Matrix.of (z₁.2.2 - z₂.2.2)).toEuclideanLin Φ)‖ ≤
      160 * d := by
      have hcoord : ‖hotBp.toEuclideanLin ((Matrix.of (z₁.2.2 - z₂.2.2)).toEuclideanLin Φ)‖ =
          |∑ j : Fin 4, (z₁.2.2 0 j - z₂.2.2 0 j) * Φ j| := by
        have hsq : ‖hotBp.toEuclideanLin ((Matrix.of (z₁.2.2 - z₂.2.2)).toEuclideanLin Φ)‖ ^ 2 =
            |∑ j : Fin 4, (z₁.2.2 0 j - z₂.2.2 0 j) * Φ j| ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [hotBp, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
            Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg
            (hotBp.toEuclideanLin ((Matrix.of (z₁.2.2 - z₂.2.2)).toEuclideanLin Φ)),
          abs_nonneg (∑ j : Fin 4, (z₁.2.2 0 j - z₂.2.2 0 j) * Φ j)]
      rw [hcoord]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j : Fin 4, |(z₁.2.2 0 j - z₂.2.2 0 j) * Φ j| ≤ d * 40 := fun j ↦ by
        rw [abs_mul]
        have hM : |z₁.2.2 0 j - z₂.2.2 0 j| ≤ d :=
          ((Real.norm_eq_abs _).symm.trans_le
            ((norm_le_pi_norm ((z₁.2.2 - z₂.2.2) 0) j).trans
              (norm_le_pi_norm (z₁.2.2 - z₂.2.2) 0))).trans hΘ
        exact mul_le_mul hM ((PiLp.norm_apply_le Φ j).trans hΦ_le) (abs_nonneg _) hd
      exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        linarith)
    linarith [(norm_add_le _ _).trans (add_le_add ha hb)]
  have h2 : ‖(hotPEField s z₁).2.1 - (hotPEField s z₂).2.1‖ ≤ 32002 * d :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ by
        rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs,
          show (hotPEField s z₁).2.1 i j - (hotPEField s z₂).2.1 i j =
            -((hotBpᵀ * benchLyapP).toEuclideanLin (z₁.1 - z₂.1) i * Φ j) by
          simp only [hotPEField, map_sub, PiLp.sub_apply]; ring, abs_neg, abs_mul]
        have hbp : |(hotBpᵀ * benchLyapP).toEuclideanLin (z₁.1 - z₂.1) i| ≤ 2 * d :=
          (PiLp.norm_apply_le _ i).trans ((norm_toEuclideanLin_le _ _).trans
            (mul_le_mul norm_matCLM_hotBpT_benchLyapP_le he (norm_nonneg _) (by norm_num)))
        have hmul := mul_le_mul hbp ((PiLp.norm_apply_le Φ j).trans hΦ_le) (abs_nonneg _)
          (by positivity)
        rw [Real.norm_eq_abs] at hmul
        linarith
  have h3 : ‖(hotPEField s z₁).2.2 - (hotPEField s z₂).2.2‖ ≤ 32002 * d :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ by
        rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs,
          show (hotPEField s z₁).2.2 i j - (hotPEField s z₂).2.2 i j =
            -(1 + 10 * ‖Φ‖ ^ 2) * ((z₁.2.2 i j - z₂.2.2 i j) - (z₁.2.1 i j - z₂.2.1 i j)) by
          simp only [hotPEField]; ring, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
        have hN : 1 + 10 * ‖Φ‖ ^ 2 ≤ 16001 := by nlinarith [norm_nonneg Φ]
        have hth : |z₁.2.2 i j - z₂.2.2 i j| ≤ d := ((Real.norm_eq_abs _).symm.trans_le
          ((norm_le_pi_norm ((z₁.2.2 - z₂.2.2) i) j).trans (norm_le_pi_norm (z₁.2.2 -
            z₂.2.2) i))).trans hΘ
        have hxi : |z₁.2.1 i j - z₂.2.1 i j| ≤ d := ((Real.norm_eq_abs _).symm.trans_le
          ((norm_le_pi_norm ((z₁.2.1 - z₂.2.1) i) j).trans (norm_le_pi_norm (z₁.2.1 -
            z₂.2.1) i))).trans hΞ
        have hsub : |(z₁.2.2 i j - z₂.2.2 i j) - (z₁.2.1 i j - z₂.2.1 i j)| ≤ 2 * d :=
          (abs_sub _ _).trans (by linarith)
        nlinarith [abs_nonneg ((z₁.2.2 i j - z₂.2.2 i j) - (z₁.2.1 i j - z₂.2.1 i j))]
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  exact max_le h1 (max_le h2 h3)

private theorem continuousOn_blockFrobSq_1_4 (w : Fin 1 → Fin 4 → ℝ)
    {M : ℝ → Matrix (Fin 1) (Fin 4) ℝ} {s : Set ℝ} (hM : ContinuousOn M s) :
    ContinuousOn (fun t ↦ blockFrobSq w (M t)) s := by
  have heq : (fun t ↦ blockFrobSq w (M t)) = fun t ↦
      w 0 0 * (M t 0 0) ^ 2 + w 0 1 * (M t 0 1) ^ 2 +
        w 0 2 * (M t 0 2) ^ 2 + w 0 3 * (M t 0 3) ^ 2 := by
    ext t; simp only [blockFrobSq_def, Fin.sum_univ_one, Fin.sum_univ_four]
  rw [heq]
  have hc : ∀ j : Fin 4, ContinuousOn (fun t ↦ w 0 j * (M t 0 j) ^ 2) s := fun j ↦
    continuousOn_const.mul (((continuousOn_pi.mp (continuousOn_pi.mp hM 0)) j).pow 2)
  exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)

end PrivateHelpers

/-! ### Witness 1: MSAC Closed-Loop Stability and Barbalat Convergence on an Unstable Plant -/

/-- Non-degenerate joint witness for `exists_isMSACHOTClosedLoopSol_of_gains`, `msac_stability`,
and `msac_stability_with_barbalat` on the open-loop unstable
`Fin 2 × Fin 2` plant `A_p = diag(1/50, -1)` in the regime `q_min < 2 P_B ‖K_x‖`, with nonzero
initial state `x_p(0) = !₂[1/15, 0]` and nonzero initial gain error `K̂_x(0) ≠ K_x`. -/
theorem witness_msac_stability_and_barbalat :
    let A_p : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 / 50 : ℝ), -1]
    let A_m : Matrix (Fin 2) (Fin 2) ℝ := (-1 : Matrix (Fin 2) (Fin 2) ℝ)
    let B_p : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B_m : Matrix (Fin 2) (Fin 2) ℝ := 1
    let lam : Fin 2 → ℝ := ![(1 : ℝ), 1]
    let K_x : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(-51 / 50 : ℝ), 0]
    let K_r : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let u_max : ℝ := 8
    let r_max : ℝ := 1
    let K_max : ℝ := 1 / 5
    let γ : ℝ := 1
    let β : ℝ := 1
    let μ : ℝ := 3
    let t₀ : ℝ := 0
    let r : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[(1 : ℝ), 0]
    let x_p0 : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 15 : ℝ), 0]
    let x_m0 : EuclideanSpace ℝ (Fin 2) := 0
    let e_Δ0 : EuclideanSpace ℝ (Fin 2) := 0
    let K_x0 : Matrix (Fin 2) (Fin 2) ℝ := K_x + (1 / 20 : ℝ) • 1
    let K_r0 : Matrix (Fin 2) (Fin 2) ℝ := K_r
    let lam0 : Fin 2 → ℝ := lam
    let Ξ_a0 : Matrix (Fin 2) (Fin (2 + 2 * 2)) ℝ := augParamTrue K_x K_r lam
    0 < ⟪(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)), A_p.toEuclideanLin !₂[(1 : ℝ), 0]⟫_ℝ ∧
      IsHurwitzLyapunov A_m P Q ∧ IsPlantMatched A_p B_p lam A_m B_m K_x K_r ∧
      ‖matCLM K_x‖ = 51 / 50 ∧ (2 : ℝ) < 2 * msacPB P B_p lam * ‖matCLM K_x‖ ∧
      K_max < msacKBarMax 2 (msacPB P B_p lam) ‖matCLM K_x‖ ‖matCLM K_r‖
        (msacRho 1 1) (msacA0 u_max ‖matCLM K_x‖ K_max) r_max u_max ∧
      ‖x_p0‖ < msacXMax 2 (msacPB P B_p lam) ‖matCLM K_x‖
        (msacA0 u_max ‖matCLM K_x‖ K_max) / msacRho 1 1 ∧
      msacLyapunov P γ lam ((x_p0 - x_m0) - e_Δ0) Ξ_a0
          (augParamTrue K_x K_r lam) (augParamEst K_x0 K_r0 lam0) ≤
        (min (1 : ℝ) 1 / (2 * γ)) * K_max ^ 2 ∧
      ∃ (x_p x_m e_Δ : ℝ → EuclideanSpace ℝ (Fin 2))
        (K_x_hat K_r_hat : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (lam_hat : ℝ → Fin 2 → ℝ)
        (Ξ_a : ℝ → Matrix (Fin 2) (Fin (2 + 2 * 2)) ℝ),
        x_p t₀ ≠ 0 ∧ K_x_hat t₀ ≠ K_x ∧
        IsMSACHOTSol B_p P γ β μ t₀ (fun s ↦ (x_p s - x_m s) - e_Δ s)
          (fun s ↦ augRegressor (x_p s) (r s)
            (satDiscrepancy u_max (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (r s))))
          Ξ_a (fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s)) ∧
        (∀ t ≥ t₀, ‖x_p t‖ < msacXMax 2 (msacPB P B_p lam) ‖matCLM K_x‖
          (msacA0 u_max ‖matCLM K_x‖ K_max)) ∧
        (∀ t ≥ t₀, ‖x_p t - x_m t‖ ≤ ‖(x_p t - x_m t) - e_Δ t‖ + msacRho 1 1 * ‖e_Δ t₀‖ +
          (2 * msacRho 1 1 * 1 * (‖matCLM B_p‖ * (1 + K_max)) / 2) *
            sSup ((fun τ ↦ ‖satDiscrepancy u_max
              (msacControl (K_x_hat τ) (K_r_hat τ) (x_p τ) (r τ))‖) '' Icc t₀ t)) ∧
        (∀ t ≥ t₀, ‖x_p t - x_m t‖ ≤ ‖(x_p t - x_m t) - e_Δ t‖ +
          msacRho 1 1 * ‖e_Δ t₀‖ * Real.exp (-(2 / (2 * 1)) * (t - t₀)) +
          (2 * msacRho 1 1 * 1 * (‖matCLM B_p‖ * (1 + K_max)) / 2) *
            sSup ((fun τ ↦ ‖satDiscrepancy u_max
              (msacControl (K_x_hat τ) (K_r_hat τ) (x_p τ) (r τ))‖) '' Icc t₀ t)) ∧
        Tendsto (fun t ↦ ‖(x_p t - x_m t) - e_Δ t‖) atTop (𝓝 0) ∧
        Tendsto (fun t ↦
          frobNormSq (augParamEst (K_x_hat t) (K_r_hat t) (lam_hat t) - Ξ_a t))
          atTop (𝓝 0) := by
  intro A_p A_m B_p B_m lam K_x K_r P Q u_max r_max K_max γ β μ t₀ r x_p0 x_m0 e_Δ0
    K_x0 K_r0 lam0 Ξ_a0
  have hunstable :
      0 < ⟪(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)), A_p.toEuclideanLin !₂[(1 : ℝ), 0]⟫_ℝ := by
    rw [show A_p.toEuclideanLin !₂[(1 : ℝ), 0] = !₂[(1 / 50 : ℝ), 0] by
      ext i; fin_cases i <;>
        simp [A_p, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      PiLp.inner_apply, Fin.sum_univ_two]; simp
  have hLyap : IsHurwitzLyapunov A_m P Q :=
    ⟨by simp [P, Matrix.IsSymm], Matrix.PosDef.one, by simp [Q, Matrix.IsSymm],
      Matrix.PosDef.one.smul (by norm_num),
      by ext i j; fin_cases i <;> fin_cases j <;> simp [A_m, P, Q] <;> norm_num⟩
  have hMatch : IsPlantMatched A_p B_p lam A_m B_m K_x K_r := by
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A_p, A_m, B_p, lam, K_x, effInputMatrix_def]
      norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [B_p, B_m, lam, K_r, effInputMatrix_def]
  have hKx_norm : ‖matCLM K_x‖ = 51 / 50 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_) ?_
    · have h0 : (matCLM K_x v) 0 = (-51 / 50 : ℝ) * v 0 := by
        simp [matCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, K_x]
      have h1 : (matCLM K_x v) 1 = 0 := by
        simp [matCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, K_x]
      have hsq : ‖matCLM K_x v‖ ^ 2 ≤ ((51 / 50 : ℝ) * ‖v‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two, h0, h1]; simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      nlinarith [norm_nonneg (matCLM K_x v), norm_nonneg v]
    · have hKe0 : matCLM K_x !₂[(1 : ℝ), 0] = !₂[(-51 / 50 : ℝ), 0] := by
        ext i; fin_cases i <;>
          simp [matCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            K_x]
      have hbound := (matCLM K_x).le_opNorm !₂[(1 : ℝ), 0]
      rw [hKe0, norm_vec2_fst, norm_vec2_fst] at hbound; norm_num at hbound; exact hbound
  have hPB : msacPB P B_p lam = 1 := by
    rw [msacPB_def, show P * effInputMatrix B_p lam = (1 : Matrix (Fin 2) (Fin 2) ℝ) by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, B_p, lam, effInputMatrix_def, Matrix.mul_apply, Fin.sum_univ_two],
      norm_matCLM_one_fin2]
  have hKr_norm : ‖matCLM K_r‖ = 1 := norm_matCLM_one_fin2
  have hrho : msacRho 1 1 = 1 := by rw [msacRho_def]; norm_num
  have hregime : (2 : ℝ) < 2 * msacPB P B_p lam * ‖matCLM K_x‖ := by rw [hPB, hKx_norm]; norm_num
  have hKmax_lt : K_max < msacKBarMax 2 (msacPB P B_p lam) ‖matCLM K_x‖ ‖matCLM K_r‖
      (msacRho 1 1) (msacA0 u_max ‖matCLM K_x‖ K_max) r_max u_max := by
    rw [msacKBarMax_def, msacA0_def, hPB, hKx_norm, hKr_norm, hrho]
    dsimp only [K_max, u_max, r_max]; norm_num
  have hx0_lt : ‖x_p0‖ < msacXMax 2 (msacPB P B_p lam) ‖matCLM K_x‖
      (msacA0 u_max ‖matCLM K_x‖ K_max) / msacRho 1 1 := by
    rw [msacXMax_def, msacA0_def, hPB, hKx_norm, hrho, norm_vec2_fst]
    dsimp only [K_max, u_max]; norm_num
  have hV0_init : msacLyapunov P γ lam ((x_p0 - x_m0) - e_Δ0) Ξ_a0
      (augParamTrue K_x K_r lam) (augParamEst K_x0 K_r0 lam0) ≤
      (min (1 : ℝ) 1 / (2 * γ)) * K_max ^ 2 := by
    rw [msacLyapunov_def]
    have h1 : Optimization.weightedNormSq P ((x_p0 - x_m0) - e_Δ0) = 1 / 225 := by
      simp only [x_m0, e_Δ0, sub_zero, P, Optimization.weightedNormSq_one, x_p0, norm_vec2_fst]
      norm_num
    have h2 : ∑ i : Fin 2, ∑ j : Fin (2 + 2 * 2),
        augBlockWeight lam i j * (Ξ_a0 i j - augParamTrue K_x K_r lam i j) ^ 2 = 0 := by simp [Ξ_a0]
    have h3 : ∑ i : Fin 2, ∑ j : Fin (2 + 2 * 2),
        augBlockWeight lam i j * (augParamEst K_x0 K_r0 lam0 i j - Ξ_a0 i j) ^ 2 = 1 / 200 := by
      have hi : ∀ i : Fin 2, ∑ j : Fin (2 + 2 * 2),
          augBlockWeight lam i j * (augParamEst K_x0 K_r0 lam0 i j - Ξ_a0 i j) ^ 2 =
          ∑ ix : Fin 2, lam i * (K_x0 i ix - K_x i ix) ^ 2 := fun i ↦ by
        rw [← Equiv.sum_comp (augColEquiv' (n_x := 2) (n_u := 2)).symm]
        dsimp only [Ξ_a0]
        simp_rw [augBlockWeight_def, augParamEst_def, augParamTrue_def, Matrix.of_apply,
          splitAugCol_augColEquiv'_symm (n_x := 2) (n_u := 2)]
        simp [Fintype.sum_sum_type, K_r0, lam0]
      simp_rw [hi]; rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [lam, K_x0, K_x]; norm_num
    rw [h1, h2, h3]; dsimp only [γ, K_max]; norm_num
  have hμ : 4 * γ * max (1 : ℝ) 1 * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (β * 2) ≤ μ := by
    rw [show B_pᵀ * P = (1 : Matrix (Fin 2) (Fin 2) ℝ) by simp [B_p, P], norm_matCLM_one_fin2]
    dsimp only [γ, β, μ]; norm_num
  have hμ2 : 2 * γ * max (1 : ℝ) 1 * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (β * 2) ≤ μ := by
    rw [show B_pᵀ * P = (1 : Matrix (Fin 2) (Fin 2) ℝ) by simp [B_p, P], norm_matCLM_one_fin2]
    dsimp only [γ, β, μ]; norm_num
  have hlam_b : ∀ i : Fin 2, (1 : ℝ) ≤ lam i ∧ lam i ≤ 1 := fun i ↦ by fin_cases i <;> simp [lam]
  have hP_b : ∀ v : EuclideanSpace ℝ (Fin 2), (1 : ℝ) * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq P v ∧
      Optimization.weightedNormSq P v ≤ (1 : ℝ) * ‖v‖ ^ 2 := fun v ↦ by
    simp [P, Optimization.weightedNormSq_one]
  have hQ_lo : ∀ v : EuclideanSpace ℝ (Fin 2), (2 : ℝ) * ‖v‖ ^ 2 ≤
    Optimization.weightedNormSq Q v :=
    fun v ↦ by simp [Q, Optimization.weightedNormSq_smul_matrix, Optimization.weightedNormSq_one]
  have hr_b : ∀ t ≥ t₀, ‖r t‖ ≤ r_max := fun _ _ ↦ by
    dsimp only [r, r_max]; rw [norm_vec2_fst]; norm_num
  obtain ⟨x_p, x_m, e_Δ, K_x_hat, K_r_hat, lam_hat, Ξ_a,
      hxp0, hxm0, heΔ0, hxi0, hkx0, hkr0, hlam0, hxp, hxm, heΔ, hHOT⟩ :=
    exists_isMSACHOTClosedLoopSol_of_gains (q_min := 2) (lam_min := 1) (lam_max := 1)
      (γ := γ) (β := β) (μ := μ) (u_max := u_max) (r_max := r_max) (t₀ := t₀)
      hLyap hMatch (by norm_num) zero_lt_one hlam_b zero_lt_one zero_lt_one
      (by norm_num [u_max]) hμ hQ_lo continuousOn_const hr_b x_p0 x_m0 e_Δ0 K_x0 K_r0 lam0 Ξ_a0
      (fun _ _ hm ↦ augParamTrue_eq_zero_of_mask_false K_x K_r lam hm)
  have hV0' : msacLyapunov P γ lam ((x_p t₀ - x_m t₀) - e_Δ t₀) (Ξ_a t₀)
      (augParamTrue K_x K_r lam) (augParamEst (K_x_hat t₀) (K_r_hat t₀) (lam_hat t₀)) ≤
      (min (1 : ℝ) 1 / (2 * γ)) * K_max ^ 2 := by
    simpa only [hxp0, hxm0, heΔ0, hxi0, hkx0, hkr0, hlam0] using hV0_init
  have hstab := msac_stability (p_min := 1) (p_max := 1) (q_min := 2) (lam_min := 1) (lam_max := 1)
    hLyap hMatch zero_lt_one le_rfl (by norm_num) zero_lt_one hlam_b zero_lt_one zero_lt_one
    (by norm_num [u_max]) (by norm_num [r_max]) (by norm_num [K_max]) hμ2 hP_b hQ_lo hKmax_lt
    (hxp0.symm ▸ hx0_lt) hV0' hxp hxm heΔ hHOT hr_b continuousOn_const
  have hbarb := msac_stability_with_barbalat (p_min := 1) (p_max := 1) (q_min := 2) (lam_min := 1)
    (lam_max := 1) hLyap hMatch zero_lt_one le_rfl (by norm_num) zero_lt_one hlam_b zero_lt_one
    zero_lt_one (by norm_num [u_max]) (by norm_num [r_max]) (by norm_num [K_max]) hμ hP_b hQ_lo
    hKmax_lt (hxp0.symm ▸ hx0_lt) hV0' hxp hxm heΔ hHOT hr_b continuousOn_const
  have hxp_ne : x_p t₀ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hxp0.symm.trans h0)
    have hval : x_p0 0 = 1 / 15 := by simp [x_p0]
    rw [hval] at hc; simp only [PiLp.zero_apply] at hc; norm_num at hc
  have hkx_ne : K_x_hat t₀ ≠ K_x := fun h0 ↦ by
    have hc := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) (hkx0.symm.trans h0)
    simp only [K_x0, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at hc; linarith
  exact ⟨hunstable, hLyap, hMatch, hKx_norm, hregime, hKmax_lt, hx0_lt, hV0_init,
    x_p, x_m, e_Δ, K_x_hat, K_r_hat, lam_hat, Ξ_a,
    hxp_ne, hkx_ne, hHOT, hstab.1, hstab.2, hbarb.2.1, hbarb.2.2.1, hbarb.2.2.2⟩

/-! ### Witness 2: Known Desired Trajectory, Policy Evaluation, and `O(δ^2)` Value Sensitivity -/

/-- Non-degenerate Section V benchmark witness certifying `IsKnownDesiredTrajectory`
(`Assumption 2`), `exists_isUnconstrainedLQTSol`, `exists_isPolicyEvalSol`, and
`quadValue_sub_quadValue_uc_le_sq` (`Proposition 2`) for `x₀ = !₂[1, 0]` and `δ = 1 / 10`. -/
theorem witness_policyEval_and_quadValue_sensitivity :
    let δ : ℝ := 1 / 10
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    IsKnownDesiredTrajectory benchXd benchXdDeriv ∧
      ∃ (S₂ S₂_hat : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
        (S₁ S₁_hat : ℝ → EuclideanSpace ℝ (Fin 2)) (S₀ S₀_hat : ℝ → ℝ) (C : ℝ),
        let K₁_hat : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
          fun τ ↦ ucGainK1 benchR benchBp benchLam S₂ τ + δ • 1
        let K₀_hat : ℝ → EuclideanSpace ℝ (Fin 2) :=
          fun τ ↦ ucGainK0 benchR benchBp benchLam S₁ τ
        IsUnconstrainedLQTSol benchQ benchQ benchR benchAp benchBp benchLam benchXd 0 benchTMPC
          S₂ S₁ S₀ ∧
        (∀ τ ∈ Icc (0 : ℝ) benchTMPC, K₁_hat τ ≠ ucGainK1 benchR benchBp benchLam S₂ τ) ∧
        (∀ τ ∈ Icc (0 : ℝ) benchTMPC, (S₂_hat τ).IsSymm) ∧
        IsPolicyEvalSol benchQ benchQ benchR benchAp benchBp benchLam benchXd 0 benchTMPC
          K₁_hat K₀_hat S₂_hat S₁_hat S₀_hat ∧
        0 ≤ C ∧
        0 ≤ quadValue S₂_hat S₁_hat S₀_hat x₀ 0 - quadValue S₂ S₁ S₀ x₀ 0 ∧
        |quadValue S₂_hat S₁_hat S₀_hat x₀ 0 - quadValue S₂ S₁ S₀ x₀ 0| ≤ C * δ ^ 2 := by
  intro δ x₀
  have hknown : IsKnownDesiredTrajectory benchXd benchXdDeriv := by
    rw [isKnownDesiredTrajectory_iff]; refine ⟨?_, hasDerivAt_benchXd⟩
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_benchXd t).differentiableAt, ?_⟩
    rw [show deriv benchXd = benchXdDeriv from funext fun t ↦ (hasDerivAt_benchXd t).deriv]
    have hcos : ∀ k : ℝ, Continuous (fun t : ℝ ↦ k * Real.cos (k * t)) := fun k ↦
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hpi : Continuous (fun t (i : Fin 2) ↦ benchXdDeriv t i) := continuous_pi fun i ↦ by
      fin_cases i
      · have h0 : (fun t : ℝ ↦ benchXdDeriv t 0) = fun t ↦
            Real.cos t + 3 * Real.cos (3 * t) + 5 * Real.cos (5 * t) + 7 * Real.cos (7 * t) :=
          funext fun t ↦ by simp [benchXdDeriv_def]
        exact (((Real.continuous_cos.add (hcos 3)).add (hcos 5)).add (hcos 7)).congr fun t ↦
          (congrFun h0 t).symm
      · have h1 : (fun t : ℝ ↦ benchXdDeriv t 1) = fun t ↦
            2 * Real.cos (2 * t) + 4 * Real.cos (4 * t) + 6 * Real.cos (6 * t) :=
          funext fun t ↦ by simp [benchXdDeriv_def]
        exact (((hcos 2).add (hcos 4)).add (hcos 6)).congr fun t ↦ (congrFun h1 t).symm
    exact (PiLp.continuous_toLp 2 _).comp hpi
  have ht08 : (0 : ℝ) ≤ benchTMPC := by norm_num [benchTMPC_def]
  have hQ_psd : benchQ.PosSemidef := by
    rw [benchQ_def]; exact (Matrix.PosDef.one.smul (by norm_num)).posSemidef
  have hQ_symm : benchQ.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [benchQ_def]
  have hR_pos : benchR.PosDef := bench_isIsotropicControlWeight.posDef
  have hxd_cont : ContinuousOn benchXd (Icc (0 : ℝ) benchTMPC) := hknown.continuousOn _
  obtain ⟨S₂, S₁, S₀, hSol⟩ :=
    exists_isUnconstrainedLQTSol (A_p := benchAp) ht08 hQ_psd hQ_psd hR_pos hxd_cont
  have hS₂_cont : ContinuousOn S₂ (Icc (0 : ℝ) benchTMPC) :=
    continuousOn_matrix_of_hasDerivAt hSol.2.1
  have hS₁_cont : ContinuousOn S₁ (Icc (0 : ℝ) benchTMPC) :=
    fun τ hτ ↦ (hSol.2.2.1 τ hτ).continuousAt.continuousWithinAt
  let K₁_hat : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun τ ↦ ucGainK1 benchR benchBp benchLam S₂ τ + δ • 1
  let K₀_hat : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ ucGainK0 benchR benchBp benchLam S₁ τ
  have hK₁_cont : ContinuousOn K₁_hat (Icc (0 : ℝ) benchTMPC) := by
    have huc : ContinuousOn (ucGainK1 benchR benchBp benchLam S₂) (Icc (0 : ℝ) benchTMPC) := by
      rw [show ucGainK1 benchR benchBp benchLam S₂ =
          fun τ ↦ -(benchR⁻¹ * (effInputMatrix benchBp benchLam)ᵀ * S₂ τ) from
        funext fun τ ↦ ucGainK1_def benchR benchBp benchLam S₂ τ]
      exact (continuousOn_const_matrix_mul_fin2 _ hS₂_cont).neg
    exact huc.add continuousOn_const
  have hK₀_cont : ContinuousOn K₀_hat (Icc (0 : ℝ) benchTMPC) := by
    rw [show K₀_hat =
        fun τ ↦ -((benchR⁻¹ * (effInputMatrix benchBp benchLam)ᵀ).toEuclideanLin (S₁ τ)) from
      funext fun τ ↦ ucGainK0_def benchR benchBp benchLam S₁ τ]
    exact ((matCLM (benchR⁻¹ * (effInputMatrix benchBp benchLam)ᵀ)).continuous.comp_continuousOn
      hS₁_cont).neg
  have hK₁_ne : ∀ τ ∈ Icc (0 : ℝ) benchTMPC,
      K₁_hat τ ≠ ucGainK1 benchR benchBp benchLam S₂ τ := fun τ _ heq ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    simp only [K₁_hat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, δ] at h00; linarith
  obtain ⟨S₂_hat, S₁_hat, S₀_hat, hS₂_hat_symm, hSol_hat⟩ :=
    exists_isPolicyEvalSol (A_p := benchAp) ht08
      hQ_symm hQ_symm bench_isIsotropicControlWeight.isSymm hxd_cont hK₁_cont hK₀_cont
  obtain ⟨M_S2, hM_S2⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuous_matCLM.comp_continuousOn hS₂_cont)
  obtain ⟨M_S1, hM_S1⟩ := isCompact_Icc.exists_bound_of_continuousOn hS₁_cont
  have hK₁_b : ∀ τ ∈ Icc (0 : ℝ) benchTMPC,
      ‖matCLM (K₁_hat τ - ucGainK1 benchR benchBp benchLam S₂ τ)‖ ≤ (1 : ℝ) * δ := fun τ _ ↦ by
    rw [show K₁_hat τ - ucGainK1 benchR benchBp benchLam S₂ τ = δ • 1 by simp [K₁_hat], one_mul]
    exact norm_matCLM_smul_one_fin2_le (by norm_num [δ])
  have hsens := quadValue_sub_quadValue_uc_le_sq (M_S2 := M_S2) (M_S1 := M_S1)
    (C₁ := 1) (C₀ := 0) (M_x0 := 1) (δ := δ) ht08 (by norm_num [δ]) (by norm_num [δ])
    zero_le_one le_rfl zero_le_one hR_pos hQ_symm hSol hSol_hat hxd_cont ⟨le_rfl, ht08⟩
    hK₁_cont hK₀_cont hM_S2 hM_S1 hK₁_b (fun τ _ ↦ by simp [K₀_hat])
  dsimp only at hsens
  obtain ⟨h0le, habs⟩ := hsens.2 x₀ (by dsimp only [x₀]; rw [norm_vec2_fst]; norm_num)
  exact ⟨hknown, S₂, S₂_hat, S₁, S₁_hat, S₀, S₀_hat, _, hSol, hK₁_ne, hS₂_hat_symm, hSol_hat,
    hsens.1, h0le, habs⟩

/-! ### Witness 3: Constrained LQT Pontryagin Necessity in the Strictly Saturated Regime -/

/-- Non-degenerate saturated witness for `lqtCost_sub_lqtCost_ge_of_isAdjointSol` and
`isAdjointSol_and_weightedProj_of_isMinOn_lqtCost` (`Theorem 1`) on `[0, 1]` with `u_max = 1`:
`pmpUnconstrainedControl = !₂[4 - 2 * τ, 0]` strictly saturates `u_max = 1` on `[0, 1]`. -/
theorem witness_constrainedLQT_necessity_saturated :
    let Q_f : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A_p : Matrix (Fin 2) (Fin 2) ℝ := 0
    let B_p : Matrix (Fin 2) (Fin 2) ℝ := 1
    let lam : Fin 2 → ℝ := ![(1 : ℝ), 1]
    let x_d : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ !₂[τ + 2, (0 : ℝ)]
    let x_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ !₂[τ, (0 : ℝ)]
    let u_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[(1 : ℝ), 0]
    (∀ (x : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ → EuclideanSpace ℝ (Fin 2)),
      x 0 = x_star 0 →
      (∀ τ ∈ Icc (0 : ℝ) 1, u τ ∈ admissibleBall 2 1) →
      ContinuousOn u (Icc (0 : ℝ) 1) →
      (∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt x (plantRHS A_p B_p lam 1 (x τ) (u τ)) τ) →
      lqtCost Q_f Q R x_d 0 1 x_star u_star ≤ lqtCost Q_f Q R x_d 0 1 x u) ∧
    ∃ p : ℝ → EuclideanSpace ℝ (Fin 2),
      IsAdjointSol Q_f Q A_p x_d 0 1 x_star p ∧
      (∀ τ ∈ Icc (0 : ℝ) 1,
        u_star τ = Optimization.weightedProj (admissibleBall 2 1) R
          (pmpUnconstrainedControl R B_p lam (p τ))) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1,
        pmpUnconstrainedControl R B_p lam (p τ) = !₂[4 - 2 * τ, (0 : ℝ)] ∧
        1 < ‖pmpUnconstrainedControl R B_p lam (p τ)‖ ∧
        u_star τ ≠ pmpUnconstrainedControl R B_p lam (p τ)) := by
  intro Q_f Q R A_p B_p lam x_d x_star u_star
  let p_wit : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ !₂[4 * τ - 8, (0 : ℝ)]
  have hxd_cont : ContinuousOn x_d (Icc (0 : ℝ) 1) :=
    fun τ _ ↦ (hasDerivAt_vec2_fst ((hasDerivAt_id τ).add_const 2)).continuousAt.continuousWithinAt
  have hu_adm : ∀ τ ∈ Icc (0 : ℝ) 1, u_star τ ∈ admissibleBall 2 1 := fun _ _ ↦ by
    rw [mem_admissibleBall_iff]; dsimp only [u_star]; rw [norm_vec2_fst]; norm_num
  have hBeff : effInputMatrix B_p lam = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [effInputMatrix_def, B_p, lam, Matrix.mul_apply, Fin.sum_univ_two]
  have hx_star_d : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivAt x_star (plantRHS A_p B_p lam 1 (x_star τ) (u_star τ)) τ := fun τ hτ ↦ by
    refine (hasDerivAt_vec2_fst (hasDerivAt_id τ)).congr_deriv ?_
    rw [plantRHS_eq_linearPlantRHS_of_mem_admissibleBall A_p B_p lam (x_star τ) (hu_adm τ hτ),
      linearPlantRHS_def, hBeff]; simp [A_p, u_star]
  have hp_wit_adj : IsAdjointSol Q_f Q A_p x_d 0 1 x_star p_wit := by
    rw [isAdjointSol_iff]
    refine ⟨fun τ _ ↦ ?_, ?_⟩
    · have hd : HasDerivAt (fun s : ℝ ↦ 4 * s - 8) 4 τ := by
        simpa using ((hasDerivAt_id τ).const_mul 4).sub_const 8
      refine (hasDerivAt_vec2_fst hd).congr_deriv ?_
      ext i; fin_cases i
      · simp [A_p, Q, x_star, x_d]; ring
      · simp [A_p, Q, x_star, x_d]
    · ext i; fin_cases i
      · simp [p_wit, Q_f, x_star, x_d]; norm_num
      · simp [p_wit, Q_f, x_star, x_d]
  have huc_wit : ∀ τ : ℝ, pmpUnconstrainedControl R B_p lam (p_wit τ) = !₂[4 - 2 * τ, (0 : ℝ)] :=
    fun τ ↦ by
      rw [pmpUnconstrainedControl_def, hBeff, show R⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) from
        inv_one_fin2]
      ext i; fin_cases i
      · simp [p_wit]; ring
      · simp [p_wit]
  have hu_proj : ∀ τ ∈ Icc (0 : ℝ) 1, u_star τ = Optimization.weightedProj (admissibleBall 2 1) R
      (pmpUnconstrainedControl R B_p lam (p_wit τ)) := fun τ hτ ↦ by
    rw [huc_wit τ, ← ballSat_eq_weightedProj zero_le_one]
    have hnorm : ‖(!₂[4 - 2 * τ, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ = 4 - 2 * τ := by
      rw [norm_vec2_fst, abs_of_pos (by linarith [hτ.2])]
    rw [ballSat_of_lt_norm (by linarith [hτ.2, hnorm]), hnorm]
    ext i; fin_cases i
    · simp [u_star]; field_simp [show (4 - 2 * τ : ℝ) ≠ 0 by linarith [hτ.2]]
    · simp [u_star]
  have hmin : ∀ (x : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ → EuclideanSpace ℝ (Fin 2)),
      x 0 = x_star 0 → (∀ τ ∈ Icc (0 : ℝ) 1, u τ ∈ admissibleBall 2 1) →
      ContinuousOn u (Icc (0 : ℝ) 1) →
      (∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt x (plantRHS A_p B_p lam 1 (x τ) (u τ)) τ) →
      lqtCost Q_f Q R x_d 0 1 x_star u_star ≤ lqtCost Q_f Q R x_d 0 1 x u :=
    fun _ _ hx0 ha hc hd ↦ lqtCost_sub_lqtCost_ge_of_isAdjointSol zero_le_one zero_le_one
      Matrix.PosDef.one.posSemidef Matrix.PosDef.one.posSemidef Matrix.PosDef.one hxd_cont
      continuousOn_const hx_star_d hp_wit_adj hu_proj hx0 ha hc hd
  obtain ⟨p, hp_adj, hp_proj⟩ := isAdjointSol_and_weightedProj_of_isMinOn_lqtCost zero_lt_one
    zero_le_one (by simp [Q_f, Matrix.IsSymm]) (by simp [Q, Matrix.IsSymm]) Matrix.PosDef.one
    hxd_cont continuousOn_const hu_adm hx_star_d hmin
  have hp_eq : ∀ τ ∈ Icc (0 : ℝ) 1, p τ = p_wit τ := fun τ hτ ↦ by
    have hd : ∀ s ∈ uIcc τ 1, HasDerivAt (fun r ↦ p r - p_wit r) 0 s := fun s hs ↦ by
      rw [uIcc_of_le hτ.2] at hs
      refine ((hp_adj.1 s ⟨hτ.1.trans hs.1, hs.2⟩).sub
        (hp_wit_adj.1 s ⟨hτ.1.trans hs.1, hs.2⟩)).congr_deriv (by simp [A_p])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
    rw [intervalIntegral.integral_zero, hp_adj.2, ← hp_wit_adj.2, sub_self, zero_sub, eq_comm,
      neg_eq_zero, sub_eq_zero] at hftc
    exact hftc
  refine ⟨hmin, p, hp_adj, hp_proj, fun τ hτ ↦ ?_⟩
  have huc : pmpUnconstrainedControl R B_p lam (p τ) = !₂[4 - 2 * τ, (0 : ℝ)] := by
    rw [hp_eq τ hτ, huc_wit τ]
  have hnorm : ‖pmpUnconstrainedControl R B_p lam (p τ)‖ = 4 - 2 * τ := by
    rw [huc, norm_vec2_fst, abs_of_pos (by linarith [hτ.2])]
  refine ⟨huc, by linarith [hτ.2, hnorm], fun heq ↦ ?_⟩
  have hn := congrArg norm heq; rw [hnorm] at hn; dsimp only [u_star] at hn
  rw [norm_vec2_fst] at hn; norm_num at hn; linarith [hτ.2]

/-! ### Witness 4: Closed-Loop MPC Quadratic Optimality Gap on the Section V Benchmark -/

/-- Non-degenerate Section V closed-loop MPC witness instantiating
`mpc_optGap_le_sq_plantRHS_of_unsaturated` and `quadValue_le_lqtCost_of_isUnconstrainedLQTSol`
on `[1, 1 + benchTMPC]` (`= [1, 9]`) with `δ = 1 / 10` and a provably nonzero trajectory `x_mpc`. -/
theorem witness_mpc_optGap_plantRHS_of_unsaturated :
    let δ : ℝ := 1 / 10
    let K_x_hat : Matrix (Fin 2) (Fin 2) ℝ := benchKx + (1 / 10 : ℝ) • 1
    let lam_hat : Fin 2 → ℝ := benchLam - fun _ ↦ (1 / 10 : ℝ)
    ∃ (S₂ S₂_hat : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (S₁ S₁_hat : ℝ → EuclideanSpace ℝ (Fin 2)) (S₀ S₀_hat : ℝ → ℝ)
      (x_mpc : ℝ → EuclideanSpace ℝ (Fin 2)) (u_max C_gap : ℝ),
      0 < u_max ∧ 0 ≤ C_gap ∧
      IsUnconstrainedLQTSol benchQ benchQ benchR benchAp benchBp benchLam benchXd 0
        (1 + benchTMPC) S₂ S₁ S₀ ∧
      IsUnconstrainedLQTSol benchQ benchQ benchR
        (estPlantA benchAm benchBp lam_hat K_x_hat) benchBp lam_hat benchXd 0
        (1 + benchTMPC) S₂_hat S₁_hat S₀_hat ∧
      (∃ τ ∈ Icc (1 : ℝ) (1 + benchTMPC), x_mpc τ ≠ 0) ∧
      (∀ τ ∈ Icc (1 : ℝ) (1 + benchTMPC),
        HasDerivAt x_mpc
          (plantRHS benchAp benchBp benchLam u_max (x_mpc τ)
            (ballSat u_max
              (ucOptControl benchR benchBp lam_hat S₂_hat S₁_hat (x_mpc τ) τ))) τ) ∧
      (∀ τ ∈ Icc (1 : ℝ) (1 + benchTMPC),
        ballSat u_max (ucOptControl benchR benchBp lam_hat S₂_hat S₁_hat (x_mpc τ) τ) =
          ucOptControl benchR benchBp lam_hat S₂_hat S₁_hat (x_mpc τ) τ) ∧
      0 ≤ lqtCost benchQ benchQ benchR benchXd 1 (1 + benchTMPC) x_mpc
            (fun s ↦ ballSat u_max
              (ucOptControl benchR benchBp lam_hat S₂_hat S₁_hat (x_mpc s) s)) -
          quadValue S₂ S₁ S₀ (x_mpc 1) 1 ∧
      lqtCost benchQ benchQ benchR benchXd 1 (1 + benchTMPC) x_mpc
            (fun s ↦ ballSat u_max
              (ucOptControl benchR benchBp lam_hat S₂_hat S₁_hat (x_mpc s) s)) -
          quadValue S₂ S₁ S₀ (x_mpc 1) 1 ≤ C_gap * δ ^ 2 ∧
      ∀ (x_cmp : ℝ → EuclideanSpace ℝ (Fin 2)) (u_cmp : ℝ → EuclideanSpace ℝ (Fin 2)),
        x_cmp 1 = x_mpc 1 →
        (∀ τ ∈ Icc (1 : ℝ) (1 + benchTMPC), u_cmp τ ∈ admissibleBall 2 u_max) →
        ContinuousOn u_cmp (Icc (1 : ℝ) (1 + benchTMPC)) →
        (∀ τ ∈ Icc (1 : ℝ) (1 + benchTMPC),
          HasDerivAt x_cmp (plantRHS benchAp benchBp benchLam u_max (x_cmp τ) (u_cmp τ)) τ) →
        quadValue S₂ S₁ S₀ (x_mpc 1) 1 ≤
          lqtCost benchQ benchQ benchR benchXd 1 (1 + benchTMPC) x_cmp u_cmp := by
  intro δ K_x_hat lam_hat
  have h09 : (0 : ℝ) ≤ 1 + benchTMPC := by norm_num [benchTMPC_def]
  have hQ_psd : benchQ.PosSemidef := by
    rw [benchQ_def]; exact (Matrix.PosDef.one.smul (by norm_num)).posSemidef
  have hQ_symm : benchQ.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [benchQ_def]
  have hR_pos : benchR.PosDef := bench_isIsotropicControlWeight.posDef
  have hxd_cont : ContinuousOn benchXd (Icc (0 : ℝ) (1 + benchTMPC)) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_benchXd s).continuousAt).continuousOn
  obtain ⟨S₂, S₁, S₀, hSol⟩ := exists_isUnconstrainedLQTSol h09 hQ_psd hQ_psd hR_pos hxd_cont
  obtain ⟨S₂_hat, S₁_hat, S₀_hat, hSol_hat⟩ :=
    exists_isUnconstrainedLQTSol (A_p := estPlantA benchAm benchBp lam_hat K_x_hat)
      (lam := lam_hat) h09 hQ_psd hQ_psd hR_pos hxd_cont
  have hS₂_c : ContinuousOn S₂ (Icc (0 : ℝ) (1 + benchTMPC)) :=
    continuousOn_matrix_of_hasDerivAt hSol.2.1
  have hS₂h_c : ContinuousOn S₂_hat (Icc (0 : ℝ) (1 + benchTMPC)) :=
    continuousOn_matrix_of_hasDerivAt hSol_hat.2.1
  have hS₁_c : ContinuousOn S₁ (Icc (0 : ℝ) (1 + benchTMPC)) :=
    fun τ hτ ↦ (hSol.2.2.1 τ hτ).continuousAt.continuousWithinAt
  have hS₁h_c : ContinuousOn S₁_hat (Icc (0 : ℝ) (1 + benchTMPC)) :=
    fun τ hτ ↦ (hSol_hat.2.2.1 τ hτ).continuousAt.continuousWithinAt
  let S₂E := IccExtend h09 (fun t : Icc (0 : ℝ) (1 + benchTMPC) ↦ S₂_hat t)
  let S₁E := IccExtend h09 (fun t : Icc (0 : ℝ) (1 + benchTMPC) ↦ S₁_hat t)
  have hS₂E_c : Continuous S₂E := (continuousOn_iff_continuous_domRestrict.mp hS₂h_c).Icc_extend'
  have hS₁E_c : Continuous S₁E := (continuousOn_iff_continuous_domRestrict.mp hS₁h_c).Icc_extend'
  have hK₁E_c : Continuous (ucGainK1 benchR benchBp lam_hat S₂E) := by
    rw [show ucGainK1 benchR benchBp lam_hat S₂E =
        fun t ↦ -(benchR⁻¹ * (effInputMatrix benchBp lam_hat)ᵀ * S₂E t) from
      funext fun t ↦ ucGainK1_def benchR benchBp lam_hat S₂E t]
    exact (continuous_const.matrix_mul hS₂E_c).neg
  let A_mpc : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ matCLM (closedLoopMatrix benchAp benchBp benchLam
      (ucGainK1 benchR benchBp lam_hat S₂E) t)
  let g_mpc : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ (effInputMatrix benchBp benchLam).toEuclideanLin (ucGainK0 benchR benchBp lam_hat S₁E t)
  have hA_c : Continuous A_mpc :=
    continuous_matCLM.comp (continuous_const.add (continuous_const.matrix_mul hK₁E_c))
  have hg_c : Continuous g_mpc := by
    have hK₀E : Continuous (ucGainK0 benchR benchBp lam_hat S₁E) := by
      rw [show ucGainK0 benchR benchBp lam_hat S₁E =
          fun t ↦ -((benchR⁻¹ * (effInputMatrix benchBp lam_hat)ᵀ).toEuclideanLin (S₁E t)) from
        funext fun t ↦ ucGainK0_def benchR benchBp lam_hat S₁E t]
      exact ((matCLM (benchR⁻¹ * (effInputMatrix benchBp lam_hat)ᵀ)).continuous.comp hS₁E_c).neg
    exact (matCLM (effInputMatrix benchBp benchLam)).continuous.comp hK₀E
  have hf : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ A_mpc t x + g_mpc t) 0 10
      (fun t ↦ ‖A_mpc t‖) :=
    ODE.isCaratheodoryLipschitzOn_linear (by norm_num)
      (hA_c.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      hA_c.norm.continuousOn.integrableOn_Icc hg_c.continuousOn.integrableOn_Icc
  let x_mpc : ℝ → EuclideanSpace ℝ (Fin 2) := hf.forwardSol !₂[(1 : ℝ), 0]
  have hfx_c : ContinuousOn (fun s ↦ A_mpc s (x_mpc s) + g_mpc s) (Icc (0 : ℝ) 10) :=
    (hA_c.continuousOn.clm_apply (hf.continuousOn_forwardSol _)).add hg_c.continuousOn
  have hint_all : IntervalIntegrable (fun s ↦ A_mpc s (x_mpc s) + g_mpc s) volume 0 10 :=
    ((uIcc_of_le (by norm_num : (0 : ℝ) ≤ 10)).symm ▸ hfx_c).intervalIntegrable
  have hx_lin : ∀ τ ∈ Icc (1 : ℝ) (1 + benchTMPC),
      HasDerivAt x_mpc (linearPlantRHS benchAp benchBp benchLam (x_mpc τ)
        (ucOptControl benchR benchBp lam_hat S₂_hat S₁_hat (x_mpc τ) τ)) τ := fun τ hτ ↦ by
    have hτ_int : τ ∈ Ioo (0 : ℝ) 10 :=
      ⟨by linarith [hτ.1], by rw [benchTMPC_def] at hτ; linarith [hτ.2]⟩
    have hF_d := (intervalIntegral.integral_hasDerivAt_right
      (hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc
        ((uIcc_of_le (by norm_num : (0 : ℝ) ≤ 10)).symm ▸ Ioo_subset_Icc_self hτ_int)))
      ⟨Ioo 0 10, Ioo_mem_nhds hτ_int.1 hτ_int.2,
        (hfx_c.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      ((hfx_c τ (Ioo_subset_Icc_self hτ_int)).continuousAt
        (mem_of_superset (Ioo_mem_nhds hτ_int.1 hτ_int.2) Ioo_subset_Icc_self))).const_add
      !₂[(1 : ℝ), 0]
    have hd_raw : HasDerivAt x_mpc (A_mpc τ (x_mpc τ) + g_mpc τ) τ :=
      hF_d.congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hτ_int.1 hτ_int.2] with t ht
        exact hf.forwardSol_eq_add_intervalIntegral !₂[(1 : ℝ), 0] t (Ioo_subset_Icc_self ht))
    refine hd_raw.congr_deriv ?_
    have hτ09 : τ ∈ Icc (0 : ℝ) (1 + benchTMPC) := ⟨by linarith [hτ.1], hτ.2⟩
    have hS₂E_eq : S₂E τ = S₂_hat τ := IccExtend_of_mem h09 _ hτ09
    have hS₁E_eq : S₁E τ = S₁_hat τ := IccExtend_of_mem h09 _ hτ09
    simp only [A_mpc, g_mpc, closedLoopMatrix_def, linearPlantRHS_def, ucOptControl_def,
      linearFeedback_def, ucGainK1_def, ucGainK0_def, hS₂E_eq, hS₁E_eq, matCLM_apply,
      map_add, LinearMap.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply]; abel
  have hx_nonzero : ∃ τ ∈ Icc (1 : ℝ) (1 + benchTMPC), x_mpc τ ≠ 0 := by
    by_contra! hzero
    have hBeff : effInputMatrix benchBp benchLam = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [effInputMatrix_def, benchBp_def, benchLam_def, Matrix.mul_apply, Fin.sum_univ_two]
    have hBhat : benchR⁻¹ * (effInputMatrix benchBp lam_hat)ᵀ =
        (9 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [benchR_def, inv_one_fin2, one_mul]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [effInputMatrix_def, benchBp_def, benchLam_def, lam_hat, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.one_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
          Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply,
          smul_eq_mul, ite_true] <;> norm_num
    have hS₁_zero : ∀ τ ∈ Ioo (1 : ℝ) (1 + benchTMPC), S₁_hat τ = 0 := fun τ hτ ↦ by
      have hx0_d : HasDerivAt x_mpc 0 τ :=
        (hasDerivAt_const τ (0 : EuclideanSpace ℝ (Fin 2))).congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with t ht; exact hzero t (Ioo_subset_Icc_self ht))
      have heq := (hx_lin τ (Ioo_subset_Icc_self hτ)).unique hx0_d
      rw [hzero τ (Ioo_subset_Icc_self hτ), linearPlantRHS_def, ucOptControl_def,
        linearFeedback_def, ucGainK0_def, hBeff, hBhat] at heq
      have heq' : -((9 / 10 : ℝ) • S₁_hat τ) = 0 := by
        simpa only [map_zero, zero_add, Matrix.toEuclideanLin, Matrix.toLpLin_one,
          LinearMap.id_apply, map_neg, map_smul, LinearMap.smul_apply] using heq
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) heq'
      simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi
      rw [PiLp.zero_apply]; linarith
    let τ₀ : ℝ := 2 * Real.pi + Real.pi / 6
    have hτ₀ : τ₀ ∈ Ioo (1 : ℝ) (1 + benchTMPC) :=
      ⟨by dsimp only [τ₀]; linarith [Real.pi_gt_three],
        by dsimp only [τ₀]; rw [benchTMPC_def]; linarith [Real.pi_lt_four]⟩
    have hS₁_0d : HasDerivAt S₁_hat 0 τ₀ :=
      (hasDerivAt_const τ₀ (0 : EuclideanSpace ℝ (Fin 2))).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hτ₀.1 hτ₀.2] with t ht; exact hS₁_zero t ht)
    have hode := (hSol_hat.2.2.1 τ₀ ⟨by linarith [hτ₀.1], hτ₀.2.le⟩).unique hS₁_0d
    rw [policyEvalS1RHS_def, ucGainK0_def, hS₁_zero τ₀ hτ₀] at hode
    simp only [map_zero, neg_zero, add_zero, sub_zero] at hode
    have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hode
    rw [show (benchQ.toEuclideanLin (benchXd τ₀)) 1 = 20 * benchXd τ₀ 1 by
      simp [benchQ_def]] at hc1
    have hxd1 : benchXd τ₀ 1 = 2 * Real.sin (Real.pi / 3) := by
      have h2 : Real.sin (2 * τ₀) = Real.sin (Real.pi / 3) := by
        rw [show 2 * τ₀ = Real.pi / 3 + (2 : ℤ) * (2 * Real.pi) by dsimp only [τ₀]; push_cast; ring]
        exact Real.sin_add_int_mul_two_pi _ 2
      have h4 : Real.sin (4 * τ₀) = Real.sin (Real.pi / 3) := by
        rw [show 4 * τ₀ = (Real.pi - Real.pi / 3) + (4 : ℤ) * (2 * Real.pi) by
          dsimp only [τ₀]; push_cast; ring]
        rw [Real.sin_add_int_mul_two_pi _ 4, Real.sin_pi_sub]
      have h6 : Real.sin (6 * τ₀) = 0 := by
        rw [show 6 * τ₀ = Real.pi + (6 : ℤ) * (2 * Real.pi) by dsimp only [τ₀]; push_cast; ring]
        rw [Real.sin_add_int_mul_two_pi _ 6, Real.sin_pi]
      rw [show benchXd τ₀ 1 = Real.sin (2 * τ₀) + Real.sin (4 * τ₀) + Real.sin (6 * τ₀) by
        simp [benchXd_def], h2, h4, h6]; ring
    have hsp : 0 < Real.sin (Real.pi / 3) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    rw [hxd1] at hc1; simp only [PiLp.zero_apply] at hc1; linarith
  have hx_c19 : ContinuousOn x_mpc (Icc (1 : ℝ) (1 + benchTMPC)) :=
    fun τ hτ ↦ (hx_lin τ hτ).continuousAt.continuousWithinAt
  have hu_c19 : ContinuousOn
      (fun τ ↦ ucOptControl benchR benchBp lam_hat S₂_hat S₁_hat (x_mpc τ) τ)
      (Icc (1 : ℝ) (1 + benchTMPC)) := by
    have hsub : Icc (1 : ℝ) (1 + benchTMPC) ⊆ Icc (0 : ℝ) (1 + benchTMPC) :=
      Icc_subset_Icc_left zero_le_one
    exact ((matCLM (benchR⁻¹ * (effInputMatrix benchBp lam_hat)ᵀ)).continuous.comp_continuousOn
      ((hS₁h_c.mono hsub).add
        ((continuous_matCLM.comp_continuousOn (hS₂h_c.mono hsub)).clm_apply hx_c19))).neg.congr
      fun τ _ ↦ ucOptControl_eq_neg_inv_mul benchR benchBp lam_hat S₂_hat S₁_hat (x_mpc τ) τ
  obtain ⟨M_u, hM_u⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_c19
  let u_max : ℝ := max M_u 1
  have hu_pos : 0 < u_max := lt_of_lt_of_le zero_lt_one (le_max_right M_u 1)
  have hunsat : ∀ τ ∈ Icc (1 : ℝ) (1 + benchTMPC),
      ‖ucOptControl benchR benchBp lam_hat S₂_hat S₁_hat (x_mpc τ) τ‖ ≤ u_max :=
    fun τ hτ ↦ (hM_u τ hτ).trans (le_max_left M_u 1)
  have hx_d : ∀ τ ∈ Icc (1 : ℝ) (1 + benchTMPC),
      HasDerivAt x_mpc (plantRHS benchAp benchBp benchLam u_max (x_mpc τ)
        (ballSat u_max (ucOptControl benchR benchBp lam_hat S₂_hat S₁_hat (x_mpc τ) τ))) τ :=
    fun τ hτ ↦ by
      simpa only [plantRHS_eq_linearPlantRHS_ballSat, ballSat_of_norm_le (hunsat τ hτ)] using
        hx_lin τ hτ
  obtain ⟨M_S2a, hM_S2a⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuous_matCLM.comp_continuousOn hS₂_c)
  obtain ⟨M_S2b, hM_S2b⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuous_matCLM.comp_continuousOn hS₂h_c)
  obtain ⟨M_S1, hM_S1⟩ := isCompact_Icc.exists_bound_of_continuousOn hS₁_c
  obtain ⟨M_x, hM_x⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_c19
  have hKx_err : ‖matCLM (K_x_hat - benchKx)‖ ≤ δ := by
    rw [show K_x_hat - benchKx = δ • 1 by simp [K_x_hat, δ]]
    exact norm_matCLM_smul_one_fin2_le (by norm_num [δ])
  have hlam_err : ∀ i : Fin 2, |lam_hat i - benchLam i| ≤ δ := fun i ↦ by
    simp only [lam_hat, Pi.sub_apply, sub_sub_cancel_left, abs_neg, δ]; norm_num
  have hgap := mpc_optGap_le_sq_plantRHS_of_unsaturated
    (M_S2 := max M_S2a M_S2b) (M_S1 := M_S1) (M_x := M_x) (u_max := u_max) (δ := δ)
    zero_le_one (by norm_num [benchTMPC_def]) (by norm_num [δ]) (by norm_num [δ])
    hR_pos hQ_symm bench_isPlantMatched.1 hKx_err hlam_err hSol hSol_hat
    (fun τ hτ ↦ (hM_S2a τ hτ).trans (le_max_left _ _))
    (fun τ hτ ↦ (hM_S2b τ hτ).trans (le_max_right _ _)) hM_S1 hxd_cont hunsat hx_d hM_x
  dsimp only at hgap
  have hC_ex : ∃ C_gap : ℝ,
      lqtCost benchQ benchQ benchR benchXd 1 (1 + benchTMPC) x_mpc
          (fun s ↦ ballSat u_max
            (ucOptControl benchR benchBp lam_hat S₂_hat S₁_hat (x_mpc s) s)) -
        quadValue S₂ S₁ S₀ (x_mpc 1) 1 ≤ C_gap * δ ^ 2 ∧ 0 ≤ C_gap :=
    ⟨_, hgap.2.2, by rw [benchTMPC_def]; positivity⟩
  obtain ⟨C_gap, hC_le, hC_nn⟩ := hC_ex
  refine ⟨S₂, S₂_hat, S₁, S₁_hat, S₀, S₀_hat, x_mpc, u_max, C_gap, hu_pos, hC_nn, hSol, hSol_hat,
    hx_nonzero, hx_d, hgap.1, hgap.2.1, hC_le, fun x_cmp u_cmp hx1 hu_adm hu_c hx_cd ↦ ?_⟩
  have hlow := quadValue_le_lqtCost_of_isUnconstrainedLQTSol h09 hR_pos hQ_symm hSol hxd_cont
    ⟨zero_le_one, by norm_num [benchTMPC_def]⟩ hu_c fun τ hτ ↦ by
      simpa only [plantRHS_eq_linearPlantRHS_of_mem_admissibleBall benchAp benchBp benchLam
        (x_cmp τ) (hu_adm τ hτ)] using hx_cd τ hτ
  rwa [hx1] at hlow

/-! ### Witness 5: High-Order Tuner Finite-Time Parameter Accuracy and UAS under Subinterval PE -/

/-- Non-degenerate `Fin 2 × Fin 1` (`n_x + 2 * n_u = 4`) witness instantiating
`isUniformlyAsymptoticallyStable_msac_augOrigin_of_peSubinterval` (`Theorem 3`) and
`exists_frobNormSq_msac_augParamErr_le_of_peSubinterval` (`Lemma 1`) for `benchRefRegressor`,
with a strictly nonzero `IsHOTPESystem` trajectory achieving `frobNormSq (Θ_tilde t₂) ≤ (1/10)^2`
within the certified horizon `[0, T]`. -/
theorem witness_hot_finiteTime_paramErr_peSubinterval :
    let B_p : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    let lam : Fin 1 → ℝ := ![(1 : ℝ)]
    IsUniformlyAsymptoticallyStableOrigin benchAm benchLyapP benchLyapQ B_p
      augParamMask (augBlockWeight lam) (min (1 : ℝ) 1) 1 1 10 ((2 : ℝ) / 2)
      (2 * 1 * min (1 : ℝ) 1 / 1) 0 benchRefRegressor ∧
    ∃ T > 0,
      (∀ (e_u : ℝ → EuclideanSpace ℝ (Fin 2))
          (Ξ_a Θ_tilde : ℝ → Matrix (Fin 1) (Fin (2 + 2 * 1)) ℝ),
        IsHOTPESystem benchAm benchLyapP benchLyapQ B_p augParamMask (augBlockWeight lam)
          (min (1 : ℝ) 1) 1 1 10 ((2 : ℝ) / 2) (2 * 1 * min (1 : ℝ) 1 / 1) 0
          benchRefRegressor e_u Ξ_a Θ_tilde →
        ∀ t₁ ≥ (0 : ℝ), adaptiveErrorNormSq (e_u t₁) (Ξ_a t₁) (Θ_tilde t₁) ≤ (1 : ℝ) ^ 2 →
        ∃ t₂ ∈ Icc t₁ (t₁ + T), frobNormSq (Θ_tilde t₂) ≤ (1 / 10 : ℝ) ^ 2) ∧
      ∃ (e_u : ℝ → EuclideanSpace ℝ (Fin 2))
        (Ξ_a Θ_tilde : ℝ → Matrix (Fin 1) (Fin (2 + 2 * 1)) ℝ),
        IsHOTPESystem benchAm benchLyapP benchLyapQ B_p augParamMask (augBlockWeight lam)
          (min (1 : ℝ) 1) 1 1 10 ((2 : ℝ) / 2) (2 * 1 * min (1 : ℝ) 1 / 1) 0
          benchRefRegressor e_u Ξ_a Θ_tilde ∧
        0 < adaptiveErrorNormSq (e_u 0) (Ξ_a 0) (Θ_tilde 0) ∧
        adaptiveErrorNormSq (e_u 0) (Ξ_a 0) (Θ_tilde 0) ≤ (1 : ℝ) ^ 2 ∧
        ∃ t₂ ∈ Icc (0 : ℝ) T, frobNormSq (Θ_tilde t₂) ≤ (1 / 10 : ℝ) ^ 2 := by
  dsimp only
  rcases bench_isHurwitzLyapunov with ⟨hPsymm, hPpos, hQsymm, hQpos, hlyap⟩
  have hlam_ge : ∀ i : Fin 1, (1 : ℝ) ≤ hotLam i := fun i ↦ by fin_cases i; rfl
  have hlam_b : ∀ i : Fin 1, (1 : ℝ) ≤ hotLam i ∧ hotLam i ≤ 1 := fun i ↦ by
    fin_cases i; exact ⟨le_rfl, le_rfl⟩
  have hΦ' : ∀ t ≥ (0 : ℝ), HasDerivAt benchRefRegressor (benchRefRegressorDeriv' t) t ∧
      ‖benchRefRegressorDeriv' t‖ ≤ 210 :=
    fun t _ ↦ ⟨hasDerivAt_benchRefRegressor' t, norm_benchRefRegressorDeriv'_le t⟩
  have huas := isUniformlyAsymptoticallyStable_msac_augOrigin_of_peSubinterval
    (A_m := benchAm) (Q := benchLyapQ) (B_p := hotBp) (lam := hotLam) (q_min := 2) (lam_min := 1)
    (γ := 1) (β := 1) (μ := 10) (t₀ := 0) hPpos (by norm_num) zero_lt_one hlam_ge zero_lt_one
    zero_lt_one (by norm_num) benchRefRegressor_isPersistentlyExcitingSubinterval hΦ' zero_lt_one
    hotBp_fullColumnRank
  obtain ⟨T, hT, hfin⟩ := exists_frobNormSq_msac_augParamErr_le_of_peSubinterval
    (A_m := benchAm) (Q := benchLyapQ) (B_p := hotBp) (lam := hotLam) (q_min := 2) (lam_min := 1)
    (γ := 1) (β := 1) (μ := 10) (t₀ := 0) (ε₁ := 1) (δ := 1 / 10) hPpos (by norm_num) zero_lt_one
    hlam_ge zero_lt_one zero_lt_one (by norm_num)
    benchRefRegressor_isPersistentlyExcitingSubinterval hΦ' zero_lt_one hotBp_fullColumnRank
    zero_lt_one (by norm_num)
  let z_init : HOTPEState := (!₂[(1 / 4 : ℝ), 0], 0, 0)
  obtain ⟨z_sol, hz_sol⟩ := ODE.exists_isGlobalODESolutionIci
    (L := fun _ ↦ (32002 : ℝ)) continuousOn_const
    (fun z ↦ (continuous_hotPEField z).continuousOn)
    (fun s _ z₁ z₂ ↦ norm_hotPEField_sub_le s z₁ z₂) z_init
  let e_u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (z_sol (t + 1)).1
  let Ξ_a : ℝ → Matrix (Fin 1) (Fin (2 + 2 * 1)) ℝ := fun t ↦ Matrix.of (z_sol (t + 1)).2.1
  let Θ_tilde : ℝ → Matrix (Fin 1) (Fin (2 + 2 * 1)) ℝ := fun t ↦ Matrix.of (z_sol (t + 1)).2.2
  have hz_d : ∀ t > (-1 : ℝ),
      HasDerivAt (fun s ↦ z_sol (s + 1)) (hotPEField (t + 1) (z_sol (t + 1))) t := fun t ht ↦ by
    simpa only [Function.comp_def, one_smul] using
      (hz_sol.hasDerivAt (by linarith : (0 : ℝ) < t + 1)).scomp t ((hasDerivAt_id' t).add_const 1)
  have he_u_d : ∀ t > (-1 : ℝ), HasDerivAt e_u (benchAm.toEuclideanLin (e_u t) +
      hotBp.toEuclideanLin ((blockWeightMul (augBlockWeight hotLam) (Θ_tilde t)).toEuclideanLin
        (benchRefRegressor t))) t := fun t ht ↦ by
    refine (hasDerivAt_fst' (hz_d t ht)).congr_deriv ?_
    have hbw : blockWeightMul (augBlockWeight hotLam) (Θ_tilde t) = Θ_tilde t := by
      ext i j; simp [blockWeightMul_apply, hotAugBlockWeight_eq_one]
    simp only [hotPEField, add_sub_cancel_right, hbw, e_u, Θ_tilde]
  have hΞ_d : ∀ t > (-1 : ℝ), ∀ (i : Fin 1) (j : Fin (2 + 2 * 1)),
      HasDerivAt (fun s ↦ Ξ_a s i j)
        ((-1 : ℝ) * ((hotBpᵀ * benchLyapP).toEuclideanLin (e_u t) i) * benchRefRegressor t j) t :=
    fun t ht i j ↦ (hasDerivAt_pi.mp (hasDerivAt_pi.mp
      (hasDerivAt_fst' (hasDerivAt_snd' (hz_d t ht))) i) j).congr_deriv (by
        simp only [hotPEField, add_sub_cancel_right, e_u])
  have hΘ_d : ∀ t > (-1 : ℝ), ∀ (i : Fin 1) (j : Fin (2 + 2 * 1)),
      HasDerivAt (fun s ↦ Θ_tilde s i j)
        ((-1 * (1 + 10 * ‖benchRefRegressor t‖ ^ 2)) * (Θ_tilde t i j - Ξ_a t i j)) t :=
    fun t ht i j ↦ (hasDerivAt_pi.mp (hasDerivAt_pi.mp
      (hasDerivAt_snd' (hasDerivAt_snd' (hz_d t ht))) i) j).congr_deriv (by
        simp only [hotPEField, add_sub_cancel_right, Θ_tilde, Ξ_a, Matrix.of_apply])
  have hμ_hot : 4 * (1 : ℝ) * max 1 1 * ‖matCLM (hotBpᵀ * benchLyapP)‖ ^ 2 / (1 * 2) ≤ 10 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) norm_matCLM_hotBpT_benchLyapP_le 2
    rw [show max (1 : ℝ) 1 = 1 by norm_num]; linarith
  have hlyap_all : ∀ t > (-1 : ℝ), ∃ dV : ℝ,
      HasDerivAt (fun s ↦ blockHotLyapunov benchLyapP (augBlockWeight hotLam) 1
          (e_u s) (Ξ_a s) (Θ_tilde s)) dV t ∧
        dV ≤ -((2 : ℝ) / 2) * ‖e_u t‖ ^ 2 -
          (2 * 1 * min (1 : ℝ) 1 / 1) * frobNormSq (Θ_tilde t - Ξ_a t) := fun t ht ↦ by
    let w := augBlockWeight (n_x := 2) hotLam
    let bp : Fin 1 → ℝ := fun i ↦ (hotBpᵀ * benchLyapP).toEuclideanLin (e_u t) i
    let Φ := benchRefRegressor t
    have hV1 : HasDerivAt (fun s ↦ Optimization.weightedNormSq benchLyapP (e_u s))
        (-Optimization.weightedNormSq benchLyapQ (e_u t) +
          2 * ∑ i : Fin 1, ∑ j : Fin (2 + 2 * 1), w i j * Θ_tilde t i j * bp i * Φ j) t := by
      refine (hasDerivAt_const_weightedNormSq hPsymm (he_u_d t ht)).congr_deriv ?_
      rw [inner_add_right, mul_add, two_inner_P_A_eq_neg_Q hPsymm hlyap (e_u t),
        inner_P_Bp_eq hotBp benchLyapP]
      congr 2; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        blockWeightMul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [w, bp, Φ]
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        ring
    have hV2 : HasDerivAt (fun s ↦ (1 / (1 : ℝ)) * blockFrobSq w (Ξ_a s))
        ((1 / (1 : ℝ)) * ∑ i : Fin 1, ∑ j : Fin (2 + 2 * 1),
          w i j * (2 * Ξ_a t i j * ((-1 : ℝ) * bp i * Φ j))) t :=
      HasDerivAt.const_mul (1 / (1 : ℝ)) (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        HasDerivAt.const_mul (w i j)
          (((hΞ_d t ht i j).pow 2).congr_deriv (by simp only [Nat.add_one_sub_one, pow_one]; ring)))
    have hV3 : HasDerivAt (fun s ↦ (1 / (1 : ℝ)) * blockFrobSq w (Θ_tilde s - Ξ_a s))
        ((1 / (1 : ℝ)) * ∑ i : Fin 1, ∑ j : Fin (2 + 2 * 1),
          w i j * (2 * (Θ_tilde t i j - Ξ_a t i j) *
            ((-1 * hotNormFactor 10 Φ) * (Θ_tilde t i j - Ξ_a t i j) -
              (-1 : ℝ) * bp i * Φ j))) t :=
      HasDerivAt.const_mul (1 / (1 : ℝ)) (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        HasDerivAt.const_mul (w i j) ((((hΘ_d t ht i j).sub (hΞ_d t ht i j)).pow 2).congr_deriv
          (by
            simp only [Nat.add_one_sub_one, pow_one, Pi.sub_apply, hotNormFactor_def, Φ, bp]
            ring)))
    let dV : ℝ := -Optimization.weightedNormSq benchLyapQ (e_u t) +
      4 * ∑ i : Fin 1, ∑ j : Fin (2 + 2 * 1), w i j * (Θ_tilde t i j - Ξ_a t i j) * bp i * Φ j -
      (2 * 1 / 1) * hotNormFactor 10 Φ *
        ∑ i : Fin 1, ∑ j : Fin (2 + 2 * 1), w i j * (Θ_tilde t i j - Ξ_a t i j) ^ 2
    refine ⟨dV, ((hV1.add hV2).add hV3).congr_deriv ?_, ?_⟩
    · have hsum_id :
          2 * ∑ i : Fin 1, ∑ j : Fin (2 + 2 * 1), w i j * Θ_tilde t i j * bp i * Φ j +
            (1 / (1 : ℝ)) * ∑ i : Fin 1, ∑ j : Fin (2 + 2 * 1),
              w i j * (2 * Ξ_a t i j * ((-1 : ℝ) * bp i * Φ j)) +
            (1 / (1 : ℝ)) * ∑ i : Fin 1, ∑ j : Fin (2 + 2 * 1),
              w i j * (2 * (Θ_tilde t i j - Ξ_a t i j) *
                ((-1 * hotNormFactor 10 Φ) * (Θ_tilde t i j - Ξ_a t i j) -
                  (-1 : ℝ) * bp i * Φ j)) =
          4 * ∑ i : Fin 1, ∑ j : Fin (2 + 2 * 1),
              w i j * (Θ_tilde t i j - Ξ_a t i j) * bp i * Φ j -
            (2 * 1 / 1) * hotNormFactor 10 Φ *
              ∑ i : Fin 1, ∑ j : Fin (2 + 2 * 1), w i j * (Θ_tilde t i j - Ξ_a t i j) ^ 2 := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      dsimp only [dV]; linarith
    · have hdec := deriv_msacLyapunov_le_zero (B_p := hotBp) (P := benchLyapP) (Q := benchLyapQ)
        (lam := hotLam) (q_min := 2) (lam_min := 1) (lam_max := 1) (γ := 1) (β := 1) (μ := 10)
        (by norm_num) zero_lt_one hlam_b zero_lt_one zero_lt_one hμ_hot
        benchLyapQ_quad_lower (e_u t) Φ (Ξ_a t) (Θ_tilde t)
      rw [frobNormSq_def]; dsimp only [dV, w, bp]; simpa only [Matrix.sub_apply] using hdec
  have hsys : IsHOTPESystem benchAm benchLyapP benchLyapQ hotBp augParamMask
      (augBlockWeight hotLam) (min (1 : ℝ) 1) 1 1 10 ((2 : ℝ) / 2)
      (2 * 1 * min (1 : ℝ) 1 / 1) 0 benchRefRegressor e_u Ξ_a Θ_tilde :=
    { P_symm := hPsymm, P_posDef := hPpos, Q_symm := hQsymm, Q_posDef := hQpos, lyap_eq := hlyap
      w_min_pos := by norm_num, w_ge := fun i j _ ↦ by rw [hotAugBlockWeight_eq_one i j]; norm_num
      γ_pos := zero_lt_one, β_pos := zero_lt_one, μ_nonneg := by norm_num
      c_e_pos := by norm_num, c_θ_pos := by norm_num
      mask_Ξ := fun _ i j hm ↦ by simp [hotAugParamMask_eq_true] at hm
      mask_Θ := fun _ i j hm ↦ by simp [hotAugParamMask_eq_true] at hm
      hasDerivAt_e_u := fun t ht ↦ he_u_d t (by linarith)
      hasDerivAt_Ξ_a := fun t ht i j _ ↦ hΞ_d t (by linarith) i j
      hasDerivAt_Θ_tilde := fun t ht i j _ ↦ hΘ_d t (by linarith) i j
      lyap_decay := fun t ht ↦ hlyap_all t (by linarith) }
  have hV_le : blockHotLyapunov benchLyapP (augBlockWeight hotLam) 1
      (e_u 0) (Ξ_a 0) (Θ_tilde 0) ≤ 1 / 12 := by
    let V : ℝ → ℝ := fun t ↦
      blockHotLyapunov benchLyapP (augBlockWeight hotLam) 1 (e_u t) (Ξ_a t) (Θ_tilde t)
    have hz_sc : ContinuousOn (fun t : ℝ ↦ z_sol (t + 1)) (Ici (-1 : ℝ)) :=
      hz_sol.continuousOn.comp (continuous_id.add continuous_const).continuousOn
        fun t ht ↦ by simp only [mem_Ici] at ht ⊢; linarith
    have he_c : ContinuousOn e_u (Ici (-1 : ℝ)) := continuous_fst.comp_continuousOn hz_sc
    have hΞ_c : ContinuousOn Ξ_a (Ici (-1 : ℝ)) :=
      continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn hz_sc)
    have hΘ_c : ContinuousOn Θ_tilde (Ici (-1 : ℝ)) :=
      continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn hz_sc)
    have hV_c : ContinuousOn V (Ici (-1 : ℝ)) :=
      ((he_c.inner ((matCLM benchLyapP).continuous.comp_continuousOn he_c)).add
        (continuousOn_const.mul (continuousOn_blockFrobSq_1_4 (augBlockWeight hotLam) hΞ_c))).add
        (continuousOn_const.mul
          (continuousOn_blockFrobSq_1_4 (augBlockWeight hotLam) (hΘ_c.sub hΞ_c)))
    have hV_ant : AntitoneOn V (Ici (-1 : ℝ)) :=
      antitoneOn_of_deriv_nonpos (convex_Ici (-1 : ℝ)) hV_c
        (fun t ht ↦ by
          rw [interior_Ici] at ht
          exact (hlyap_all t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Ici] at ht
          obtain ⟨dV, hdV, hdec⟩ := hlyap_all t ht
          rw [hdV.deriv]; rw [show min (1 : ℝ) 1 = 1 by norm_num] at hdec
          nlinarith [sq_nonneg ‖e_u t‖, frobNormSq_nonneg' (Θ_tilde t - Ξ_a t)])
    have hVm1 : V (-1) ≤ 1 / 12 := by
      have hm1 : (-1 : ℝ) + 1 = 0 := by norm_num
      have hz0 : z_sol 0 = z_init := hz_sol.apply_zero
      have hVeq : V (-1) = Optimization.weightedNormSq benchLyapP !₂[(1 / 4 : ℝ), 0] := by
        simp [V, blockHotLyapunov_def, e_u, Ξ_a, Θ_tilde, hm1, hz0, z_init, blockFrobSq_def]
      rw [hVeq]; have hup := (benchLyapP_quad_bounds !₂[(1 / 4 : ℝ), 0]).2
      rw [norm_vec2_fst] at hup; norm_num at hup; linarith
    exact (hV_ant le_rfl (by norm_num) (by norm_num)).trans hVm1
  have hnorm_le : adaptiveErrorNormSq (e_u 0) (Ξ_a 0) (Θ_tilde 0) ≤ (1 : ℝ) ^ 2 := by
    have hP_lo := (benchLyapP_quad_bounds (e_u 0)).1
    have hbf1 : blockFrobSq (augBlockWeight hotLam) (Ξ_a 0) = frobNormSq (Ξ_a 0) := by
      simp [blockFrobSq_def, frobNormSq_def, hotAugBlockWeight_eq_one]
    have hbf2 : blockFrobSq (augBlockWeight hotLam) (Θ_tilde 0 - Ξ_a 0) =
        frobNormSq (Θ_tilde 0 - Ξ_a 0) := by
      simp [blockFrobSq_def, frobNormSq_def, hotAugBlockWeight_eq_one]
    have htri : frobNormSq (Θ_tilde 0) ≤
        2 * frobNormSq (Ξ_a 0) + 2 * frobNormSq (Θ_tilde 0 - Ξ_a 0) := by
      rw [frobNormSq_def, frobNormSq_def, frobNormSq_def, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ by
        simp only [Matrix.sub_apply]; nlinarith [sq_nonneg (Θ_tilde 0 i j - 2 * Ξ_a 0 i j)]
    rw [adaptiveErrorNormSq_def]
    rw [blockHotLyapunov_def, hbf1, hbf2] at hV_le
    linarith [frobNormSq_nonneg' (Ξ_a 0), frobNormSq_nonneg' (Θ_tilde 0 - Ξ_a 0)]
  have hnorm_pos : 0 < adaptiveErrorNormSq (e_u 0) (Ξ_a 0) (Θ_tilde 0) := by
    by_contra hle; push Not at hle; rw [adaptiveErrorNormSq_def] at hle
    have hxi_nn := frobNormSq_nonneg' (Ξ_a 0); have hth_nn := frobNormSq_nonneg' (Θ_tilde 0)
    have he0 : e_u 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖e_u 0‖]))
    have hΞ0 : Ξ_a 0 = 0 := eq_zero_of_frobNormSq_eq_zero (by nlinarith [sq_nonneg ‖e_u 0‖])
    have hΘ0 : Θ_tilde 0 = 0 := eq_zero_of_frobNormSq_eq_zero (by nlinarith [sq_nonneg ‖e_u 0‖])
    have hz1 : z_sol 1 = 0 := Prod.ext (by simpa [e_u] using he0)
      (Prod.ext
        (by ext i j; simpa [Ξ_a] using congrArg (fun M : Matrix (Fin 1) (Fin 4) ℝ ↦ M i j) hΞ0)
        (by ext i j; simpa [Θ_tilde] using
          congrArg (fun M : Matrix (Fin 1) (Fin 4) ℝ ↦ M i j) hΘ0))
    have hfz_c : ContinuousOn (fun u ↦ hotPEField u (z_sol u)) (Ici (0 : ℝ)) := by
      have hreg : Continuous benchRefRegressor :=
        continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_benchRefRegressor' t).continuousAt
      have hΦ : ContinuousOn (fun u : ℝ ↦ benchRefRegressor (u - 1)) (Ici (0 : ℝ)) :=
        (hreg.comp (continuous_id.sub continuous_const)).continuousOn
      have hz1_c : ContinuousOn (fun u ↦ (z_sol u).1) (Ici (0 : ℝ)) :=
        continuous_fst.comp_continuousOn hz_sol.continuousOn
      have hz2_c : ContinuousOn (fun u ↦ (z_sol u).2.1) (Ici (0 : ℝ)) :=
        continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn hz_sol.continuousOn)
      have hz3_c : ContinuousOn (fun u ↦ (z_sol u).2.2) (Ici (0 : ℝ)) :=
        continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn hz_sol.continuousOn)
      exact (((matCLM benchAm).continuous.comp_continuousOn hz1_c).add
        ((matCLM hotBp).continuous.comp_continuousOn
          (((continuous_matCLM (m := 1) (n := 4)).comp_continuousOn hz3_c).clm_apply hΦ))).prodMk
        ((continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
          (continuousOn_const.mul ((EuclideanSpace.proj i).continuous.comp_continuousOn
            ((matCLM (hotBpᵀ * benchLyapP)).continuous.comp_continuousOn hz1_c))).mul
            ((EuclideanSpace.proj j).continuous.comp_continuousOn hΦ)).prodMk
          (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
            (continuousOn_const.mul (continuousOn_const.add
              (continuousOn_const.mul (hΦ.norm.pow 2)))).mul
              (((continuousOn_pi.mp (continuousOn_pi.mp hz3_c i)) j).sub
                ((continuousOn_pi.mp (continuousOn_pi.mp hz2_c i)) j))))
    have hzero_field : (fun s : ℝ ↦ hotPEField s (0 : HOTPEState)) = fun _ ↦ 0 :=
      funext hotPEField_zero
    have hcar : ODE.IsCaratheodoryLipschitzOn hotPEField 0 1 (fun _ ↦ (32002 : ℝ)) := by
      rw [ODE.isCaratheodoryLipschitzOn_iff]
      exact ⟨zero_le_one, continuousOn_const.integrableOn_Icc,
        Filter.Eventually.of_forall fun _ ↦ by norm_num,
        fun z ↦ (continuous_hotPEField z).aestronglyMeasurable.mono_measure
          Measure.restrict_le_self,
        by rw [hzero_field]; exact continuousOn_const.integrableOn_Icc,
        Filter.Eventually.of_forall fun s u v ↦ norm_hotPEField_sub_le s u v⟩
    have hbwd1 : ∀ s ∈ Icc (0 : ℝ) 1,
        z_sol s = z_sol 1 - ∫ u in s..1, hotPEField u (z_sol u) := fun s hs ↦ by
      have h0s := hz_sol.eq_add_intervalIntegral hfz_c hs.1
      have h01 := hz_sol.eq_add_intervalIntegral hfz_c zero_le_one
      have hi1 : IntervalIntegrable (fun u ↦ hotPEField u (z_sol u)) volume 0 s :=
        (hfz_c.mono (fun x hx ↦ by rw [uIcc_of_le hs.1] at hx; exact hx.1)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun u ↦ hotPEField u (z_sol u)) volume s 1 :=
        (hfz_c.mono (fun x hx ↦ by
          rw [uIcc_of_le hs.2] at hx; exact hs.1.trans hx.1)).intervalIntegrable
      have hadj := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      rw [h01, ← hadj, h0s]; abel
    have hgron := ODE.norm_sub_le_of_eq_sub_intervalIntegral hcar (hz_sol.continuousOn_Icc 1)
      continuousOn_const
      (by rw [hzero_field]; exact continuousOn_const.integrableOn_Icc)
      hbwd1 (fun s _ ↦ by simp [hotPEField_zero]) 0 ⟨le_rfl, zero_le_one⟩
    rw [hz1, sub_self, norm_zero, zero_add] at hgron
    simp only [sub_zero, sub_self, norm_zero, intervalIntegral.integral_zero, zero_mul] at hgron
    have hc := congrArg (fun z : HOTPEState ↦ z.1 0)
      (hz_sol.apply_zero.symm.trans (norm_le_zero_iff.mp hgron))
    have hval : z_init.1 0 = 1 / 4 := by simp [z_init]
    rw [hval] at hc; simp only [Prod.fst_zero, PiLp.zero_apply] at hc; norm_num at hc
  obtain ⟨t₂, ht₂, hfrob_le⟩ := hfin e_u Ξ_a Θ_tilde hsys 0 le_rfl hnorm_le
  rw [zero_add] at ht₂
  exact ⟨huas, T, hT, hfin, e_u, Ξ_a, Θ_tilde, hsys, hnorm_pos, hnorm_le, t₂, ht₂, hfrob_le⟩

end Papers.arxiv_2303_06221
