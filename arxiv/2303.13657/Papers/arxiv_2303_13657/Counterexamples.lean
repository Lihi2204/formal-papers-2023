module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zifan Wang, Yulong Gao, Siyi Wang, Michael
   M. Zavlanos, Alessandro Abate, Karl H. Johansson, "Policy Evaluation in Distributional LQR",
   arXiv:2303.13657, https://arxiv.org/abs/2303.13657. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13657.ApproxBound
public import Papers.arxiv_2303_13657.ExactReturn
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Counterexamples and Independence Witness (`2_Proble.tex` line 33 & `3_Main.tex` Eqs. (10)–(12))

This module formalizes counterexamples to two unstated steps in the proof of Theorem 2 in
Z. Wang, Y. Gao, S. Wang, M. M. Zavlanos, A. Abate, and K. H. Johansson, *Policy Evaluation
in Distributional LQR* (`arXiv:2303.13657v1`), a counterexample to the missing $B^\top$ factor in
`2_Proble.tex` line 33, and a genuine joint non-vacuity witness for the repaired bound
`theorem2_iSup_cdf_approx_bound_of_indepFun`:

1. `uniform_fin_one_returnApprox_one_counterexample`: 1D algebraic counterexample showing that
   for $A = 1/2, B = 1, Q = 1, R = 1, K = -1/2$ ($A_K = 0$), $P = 5/4$, $\gamma = 1/2$, $x = 0$,
   $G^K_1(0) = \frac{5}{8} w_0(0)^2$, whose CDF $\sqrt{8z/5}$ is not $L_0$-Lipschitz.
2. `uniform_infinitePi_returnApproxCDF_not_lipschitz`: realization of that counterexample on the
   infinite product space `ℕ → Fin 1 → ℝ` with i.i.d. `uniformMeasure (-1) 1` coordinates
   (having bounded PDF $\le 1/2$), showing `returnApproxCDF` is not globally Lipschitz.
3. `uniform_infinitePi_returnApprox_not_indep_returnTail`: counterexample on `ℕ → Fin 1 → ℝ` with
   i.i.d. `uniformMeasure 0 1` coordinates and $A = 1, B = 1, K = -1/2$ ($A_K = 1/2$), $P = 10/7$,
   $\gamma = 1/2$, $x = 0$, proving $\mathrm{Cov}(G^K_1(0), Y_1) > 0$ and hence
   `¬ IndepFun (returnApprox ...) (returnTail ...) μ` (`3_Main.tex` Eq. (11)).
4. `nonvacuity_theorem2_indep_of_zero_closedLoop`: genuine joint non-vacuity witness for
   `theorem2_iSup_cdf_approx_bound_of_indepFun` using $A_K = 0$ and `uniformMeasure 1 2`
   disturbances (where `L₀ = 4 / 5` and `IndepFun` holds via `iIndepFun.indepFun_set`).
5. `literalOptimalGain_2_Proble_ne_discountedOptimalGain`: $1 \times 1$ Riccati counterexample
   ($A = 1, B = 2, Q = 5/6, R = 1, \gamma = 1/2, P = 1$) refuting the literal `2_Proble.tex`
   line 33 gain formula $-\gamma(R + \gamma B^\top P B)^{-1} P A$.

All results are proved inside `namespace Papers.arxiv_2303_13657` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_13657

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Private Helpers for `Fin 1` Matrices and Infinite-Product Uniform Noise -/

section Helpers

private lemma fin1_matrix_eq_of (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M = Matrix.of ![![M 0 0]] := by
  ext i j
  fin_cases i
  fin_cases j
  rfl

private lemma fin1_matrix_one_eq_of :
    (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of ![![(1 : ℝ)]] := by
  ext i j
  fin_cases i
  fin_cases j
  simp

private lemma fin1_l2_opNorm_one : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
  refine le_antisymm Matrix.l2_opNorm_one_le ?_
  set e : Fin 1 → ℝ := fun _ ↦ 1
  have hnorm_e : ‖WithLp.toLp 2 e‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_toLp_sq_eq_dotProduct]
    simp [e, dotProduct]
  have hmul := (1 : Matrix (Fin 1) (Fin 1) ℝ).l2_opNorm_mulVec (WithLp.toLp 2 e)
  rw [one_mulVec] at hmul
  change ‖WithLp.toLp 2 e‖ ≤ ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ * ‖WithLp.toLp 2 e‖ at hmul
  rw [hnorm_e, mul_one] at hmul
  exact hmul

private lemma fin1_posDef_of_pos {c : ℝ} (hc : 0 < c) :
    (Matrix.of ![![c]] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  have hdiag : (Matrix.of ![![c]] : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal ![c] := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  rw [hdiag]
  exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i; exact hc

private lemma fin1_pow_apply (M : Matrix (Fin 1) (Fin 1) ℝ) (k : ℕ) :
    (M ^ k) 0 0 = (M 0 0) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, ih, pow_succ]

private lemma fin1_mulVec_apply (M : Matrix (Fin 1) (Fin 1) ℝ) (v : Fin 1 → ℝ) :
    (M *ᵥ v) 0 = M 0 0 * v 0 := by
  simp [Matrix.mulVec, dotProduct]

private lemma fin1_dotProduct (u v : Fin 1 → ℝ) : u ⬝ᵥ v = u 0 * v 0 := by
  simp [dotProduct]

private lemma fin1_norm_toLp (v : Fin 1 → ℝ) : ‖WithLp.toLp 2 v‖ = |v 0| := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_toLp_sq_eq_dotProduct, fin1_dotProduct, ← sq,
    Real.sqrt_sq_eq_abs]

private lemma isProbabilityMeasure_fin1_uniform {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure
      ((TauCeti.Probability.uniformMeasure a b).map (fun u (_ : Fin 1) ↦ u)) := by
  have hP : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  infer_instance

private lemma isProbabilityMeasure_infinitePi_uniform {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure
      (Measure.infinitePi fun _ : ℕ ↦
        (TauCeti.Probability.uniformMeasure a b).map (fun u (_ : Fin 1) ↦ u)) := by
  have hD := isProbabilityMeasure_fin1_uniform hab
  infer_instance

private lemma iIndepFun_infinitePi_coord (D : Measure (Fin 1 → ℝ)) [IsProbabilityMeasure D] :
    iIndepFun (fun (k : ℕ) (ω : ℕ → Fin 1 → ℝ) ↦ ω k) (Measure.infinitePi fun _ : ℕ ↦ D) :=
  iIndepFun_infinitePi (P := fun _ : ℕ ↦ D) (X := fun _ v ↦ v) (fun _ ↦ measurable_id)

private lemma hasLaw_infinitePi_coord (D : Measure (Fin 1 → ℝ)) [IsProbabilityMeasure D] (k : ℕ) :
    HasLaw (fun (ω : ℕ → Fin 1 → ℝ) ↦ ω k) D (Measure.infinitePi fun _ : ℕ ↦ D) :=
  ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ D) k⟩

private lemma hasLaw_coord_zero_uniform {a b : ℝ} (hab : a < b) (k : ℕ) :
    HasLaw (fun (ω : ℕ → Fin 1 → ℝ) ↦ ω k 0) (TauCeti.Probability.uniformMeasure a b)
      (Measure.infinitePi fun _ : ℕ ↦
        (TauCeti.Probability.uniformMeasure a b).map (fun u (_ : Fin 1) ↦ u)) := by
  have hD := isProbabilityMeasure_fin1_uniform hab
  have hm0 : Measurable (fun v : Fin 1 → ℝ ↦ v 0) := measurable_pi_apply 0
  have hm1 : Measurable (fun u : ℝ ↦ fun (_ : Fin 1) ↦ u) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  refine ⟨(hm0.comp (measurable_pi_apply k)).aemeasurable, ?_⟩
  change ((Measure.infinitePi fun _ : ℕ ↦
      (TauCeti.Probability.uniformMeasure a b).map (fun u (_ : Fin 1) ↦ u)).map
    ((fun v : Fin 1 → ℝ ↦ v 0) ∘ (fun ω : ℕ → Fin 1 → ℝ ↦ ω k))) =
    TauCeti.Probability.uniformMeasure a b
  rw [← Measure.map_map hm0 (measurable_pi_apply k), Measure.infinitePi_map_eval,
    Measure.map_map hm0 hm1]
  simp [Function.comp_def]

private lemma ae_mem_Ioc_coord_zero {a b : ℝ} (hab : a < b) (k : ℕ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦
      (TauCeti.Probability.uniformMeasure a b).map (fun u (_ : Fin 1) ↦ u)),
      ω k 0 ∈ Set.Ioc a b := by
  have hlaw := hasLaw_coord_zero_uniform hab k
  have hm : Measurable (fun ω : ℕ → Fin 1 → ℝ ↦ ω k 0) :=
    (measurable_pi_apply 0).comp (measurable_pi_apply k)
  rw [ae_iff]
  have hpre : {ω : ℕ → Fin 1 → ℝ | ¬ ω k 0 ∈ Set.Ioc a b} =
      (fun ω : ℕ → Fin 1 → ℝ ↦ ω k 0) ⁻¹' (Set.Ioc a b)ᶜ := rfl
  rw [hpre, ← Measure.map_apply hm measurableSet_Ioc.compl, hlaw.map_eq]
  exact ae_iff.mp TauCeti.Probability.ae_mem_Ioc_uniformMeasure

private lemma uniform_integrable_and_integral_pow {a b : ℝ} (hab : a < b) (m : ℕ) :
    Integrable (fun u : ℝ ↦ u ^ m) (TauCeti.Probability.uniformMeasure a b) ∧
      (∫ u : ℝ, u ^ m ∂TauCeti.Probability.uniformMeasure a b) =
        (b ^ (m + 1) - a ^ (m + 1)) / ((b - a) * (m + 1)) := by
  have hint_on : IntegrableOn (fun u : ℝ ↦ u ^ m) (Set.Ioc a b) :=
    (continuous_pow m).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  refine ⟨TauCeti.Probability.integrable_uniformMeasure hint_on, ?_⟩
  rw [TauCeti.Probability.integral_uniformMeasure hab.le, smul_eq_mul, integral_pow]
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [inv_mul_eq_div, div_div, mul_comm ((m : ℝ) + 1)]

private lemma uniform_dotProduct_integrable_and_integral {a b : ℝ} (hab : a < b) (k : ℕ) :
    let D := (TauCeti.Probability.uniformMeasure a b).map (fun u (_ : Fin 1) ↦ u)
    let μ := Measure.infinitePi fun _ : ℕ ↦ D
    Integrable (fun ω : ℕ → Fin 1 → ℝ ↦ ω k ⬝ᵥ ω k) μ ∧
      (∫ ω : ℕ → Fin 1 → ℝ, ω k ⬝ᵥ ω k ∂μ) =
        (b ^ 3 - a ^ 3) / ((b - a) * 3) := by
  intro D μ
  have hlaw := hasLaw_coord_zero_uniform hab k
  have hm : Measurable (fun ω : ℕ → Fin 1 → ℝ ↦ ω k 0) :=
    (measurable_pi_apply 0).comp (measurable_pi_apply k)
  obtain ⟨hint_u, heq_u⟩ := uniform_integrable_and_integral_pow hab 2
  have hdot : (fun ω : ℕ → Fin 1 → ℝ ↦ ω k ⬝ᵥ ω k) = fun ω ↦ (ω k 0) ^ 2 := by
    ext ω
    rw [fin1_dotProduct, sq]
  rw [hdot]
  have hint : Integrable (fun ω : ℕ → Fin 1 → ℝ ↦ (ω k 0) ^ 2) μ := by
    refine (integrable_map_measure (continuous_pow 2).aestronglyMeasurable hm.aemeasurable).mp ?_
    rwa [hlaw.map_eq]
  have heq : (∫ ω : ℕ → Fin 1 → ℝ, (ω k 0) ^ 2 ∂μ) = (b ^ 3 - a ^ 3) / ((b - a) * 3) := by
    change ∫ ω : ℕ → Fin 1 → ℝ, (fun u : ℝ ↦ u ^ 2) (ω k 0) ∂μ = _
    rw [← integral_map hm.aemeasurable (continuous_pow 2).aestronglyMeasurable, hlaw.map_eq, heq_u]
    norm_num
  exact ⟨hint, heq⟩

private lemma uniform_norm_toLp_integrable {a b : ℝ} (hab : a < b) (k : ℕ) :
    let D := (TauCeti.Probability.uniformMeasure a b).map (fun u (_ : Fin 1) ↦ u)
    let μ := Measure.infinitePi fun _ : ℕ ↦ D
    Integrable (fun ω : ℕ → Fin 1 → ℝ ↦ ‖WithLp.toLp 2 (ω k)‖) μ := by
  intro D μ
  have hlaw := hasLaw_coord_zero_uniform hab k
  have hm : Measurable (fun ω : ℕ → Fin 1 → ℝ ↦ ω k 0) :=
    (measurable_pi_apply 0).comp (measurable_pi_apply k)
  have hint_on : IntegrableOn (fun u : ℝ ↦ |u|) (Set.Ioc a b) :=
    continuous_abs.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_u : Integrable (fun u : ℝ ↦ |u|) (TauCeti.Probability.uniformMeasure a b) :=
    TauCeti.Probability.integrable_uniformMeasure hint_on
  have hnorm : (fun ω : ℕ → Fin 1 → ℝ ↦ ‖WithLp.toLp 2 (ω k)‖) = fun ω ↦ |ω k 0| := by
    ext ω
    exact fin1_norm_toLp (ω k)
  rw [hnorm]
  refine (integrable_map_measure continuous_abs.aestronglyMeasurable hm.aemeasurable).mp ?_
  rwa [hlaw.map_eq]

private lemma uniform_norm_toLp_integral_of_nonneg {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) (k : ℕ) :
    let D := (TauCeti.Probability.uniformMeasure a b).map (fun u (_ : Fin 1) ↦ u)
    let μ := Measure.infinitePi fun _ : ℕ ↦ D
    (∫ ω : ℕ → Fin 1 → ℝ, ‖WithLp.toLp 2 (ω k)‖ ∂μ) = (a + b) / 2 := by
  intro D μ
  have hlaw := hasLaw_coord_zero_uniform hab k
  have hm : Measurable (fun ω : ℕ → Fin 1 → ℝ ↦ ω k 0) :=
    (measurable_pi_apply 0).comp (measurable_pi_apply k)
  have hnorm : (fun ω : ℕ → Fin 1 → ℝ ↦ ‖WithLp.toLp 2 (ω k)‖) = fun ω ↦ |ω k 0| := by
    ext ω
    exact fin1_norm_toLp (ω k)
  have hae : (fun ω : ℕ → Fin 1 → ℝ ↦ |ω k 0|) =ᵐ[μ] fun ω ↦ ω k 0 := by
    filter_upwards [ae_mem_Ioc_coord_zero hab k] with ω hω
    exact abs_of_pos (ha.trans_lt hω.1)
  rw [hnorm, integral_congr_ae hae]
  change (∫ ω : ℕ → Fin 1 → ℝ, id (ω k 0) ∂μ) = (a + b) / 2
  rw [← integral_map hm.aemeasurable continuous_id.aestronglyMeasurable, hlaw.map_eq]
  exact TauCeti.Probability.integral_id_uniformMeasure hab

end Helpers

/-! ### 2. 1D Counterexample to Unconditional Lipschitzness of $F^K_{x,N}$
(`README.md#formalization-notes`) -/

section LipschitzCounterexamples

/-- In the 1D LQR system on `Fin 1` with $A = 1/2, B = 1, Q = 1, R = 1$, stabilizing feedback gain
$K = -1/2$ ($A_K = A + B K = 0$), discount factor $\gamma = 1/2$, Lyapunov matrix $P = 5/4 > 0$,
and initial state $x = 0$:
1. $P = 5/4$ satisfies the discounted Lyapunov equation $P = Q_K + \gamma A_K^T P A_K$ and is
   positive definite;
2. for $N = 1$, the truncated return is $G^K_1(0) = \frac{5}{8} (w_0(0))^2$;
3. the resulting CDF formula $\sqrt{8z/5}$ on $[0, 5/8]$ is **not Lipschitz** for any constant
   $L_0 \ge 0$ because its slope blows up at $z = 0^+$. -/
theorem uniform_fin_one_returnApprox_one_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 / 2 : ℝ)]]
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
    let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
    let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
    let K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(-1 / 2 : ℝ)]]
    let P : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(5 / 4 : ℝ)]]
    let γ : ℝ := 1 / 2
    let x : Fin 1 → ℝ := 0
    closedLoopMatrix A B K = 0 ∧ ‖closedLoopMatrix A B K‖ = 0 ∧
      IsDiscountedLyapunovSol (closedLoopCostMatrix Q R K) (closedLoopMatrix A B K) γ P ∧
      P.PosDef ∧
      (∀ w : ℕ → Fin 1 → ℝ,
        returnApproxPath P (closedLoopMatrix A B K) γ 1 w x = (5 / 8 : ℝ) * (w 0 0) ^ 2) ∧
      (∀ L₀ : ℝ, 0 ≤ L₀ → ∃ z ∈ Set.Ioc (0 : ℝ) (5 / 8),
        L₀ * |z - 0| < |Real.sqrt (8 * z / 5) - Real.sqrt (8 * 0 / 5)|) := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 / 2 : ℝ)]]
  set B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
  set Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
  set R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
  set K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(-1 / 2 : ℝ)]]
  set P : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(5 / 4 : ℝ)]]
  have hAK : closedLoopMatrix A B K = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    rw [closedLoopMatrix_def]
    simp [A, B, K]
    norm_num
  have hAK_norm : ‖closedLoopMatrix A B K‖ = 0 := by rw [hAK, norm_zero]
  have hLyap :
      IsDiscountedLyapunovSol (closedLoopCostMatrix Q R K) (closedLoopMatrix A B K) (1 / 2) P := by
    rw [isDiscountedLyapunovSol_iff, hAK]
    ext i j
    fin_cases i
    fin_cases j
    rw [closedLoopCostMatrix_def]
    simp [P, Q, R, K, Matrix.mul_apply]
    norm_num
  have hP_posDef : P.PosDef := fin1_posDef_of_pos (by norm_num)
  have hG1 : ∀ w : ℕ → Fin 1 → ℝ,
      returnApproxPath P (closedLoopMatrix A B K) (1 / 2) 1 w 0 = (5 / 8 : ℝ) * (w 0 0) ^ 2 := by
    intro w
    rw [returnApproxPath_succ, returnApproxPath_zero, quadNoiseTerm_def, linearStateTerm_def]
    simp [crossNoiseTerm_zero, P, dotProduct, Matrix.mulVec]
    ring
  have hnot_lip : ∀ L₀ : ℝ, 0 ≤ L₀ → ∃ z ∈ Set.Ioc (0 : ℝ) (5 / 8),
      L₀ * |z - 0| < |Real.sqrt (8 * z / 5) - Real.sqrt (8 * 0 / 5)| := by
    intro L₀ hL₀
    set z : ℝ := min (5 / 8) (2 / (5 * (L₀ + 1) ^ 2))
    have hL1_pos : 0 < L₀ + 1 := by linarith
    have hz_pos : 0 < z :=
      lt_min (by norm_num) (div_pos zero_lt_two (mul_pos (by norm_num) (sq_pos_of_pos hL1_pos)))
    have hz_bound : z ≤ 2 / (5 * (L₀ + 1) ^ 2) := min_le_right _ _
    refine ⟨z, ⟨hz_pos, min_le_left _ _⟩, ?_⟩
    rw [mul_zero, zero_div, Real.sqrt_zero, sub_zero, sub_zero,
      abs_of_pos hz_pos, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    have hsq_lt : (L₀ * z) ^ 2 < (Real.sqrt (8 * z / 5)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have h1 : z * (5 * (L₀ + 1) ^ 2) ≤ 2 :=
        (le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hL1_pos))).mp hz_bound
      have h2 : L₀ ^ 2 < (L₀ + 1) ^ 2 := pow_lt_pow_left₀ (by linarith) hL₀ two_ne_zero
      have h3 : L₀ ^ 2 * z < (L₀ + 1) ^ 2 * z := mul_lt_mul_of_pos_right h2 hz_pos
      calc (L₀ * z) ^ 2 = (L₀ ^ 2 * z) * z := by ring
        _ < ((L₀ + 1) ^ 2 * z) * z := mul_lt_mul_of_pos_right h3 hz_pos
        _ ≤ (2 / 5) * z := mul_le_mul_of_nonneg_right (by linarith) hz_pos.le
        _ < 8 * z / 5 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq_lt
  exact ⟨hAK, hAK_norm, hLyap, hP_posDef, hG1, hnot_lip⟩

/-- **Genuine probability-space counterexample to unconditional Lipschitzness of $F^K_{x,N}$**:
On `Ω₀ := ℕ → Fin 1 → ℝ` equipped with `μ := Measure.infinitePi` of i.i.d. `uniformMeasure (-1) 1`
disturbances (which admit bounded densities $\le 1/2$ and satisfy all moment hypotheses of
Theorem 2), with $A = 1/2, B = Q = R = 1, K = -1/2, P = 5/4, \gamma = 1/2, x = 0, N = 1$, the
actual CDF `returnApproxCDF P (closedLoopMatrix A B K) γ 1 w x μ` equals $0$ at $0$ and
$\sqrt{8z/5}$ on $(0, 5/8)$, and therefore fails to be globally Lipschitz. -/
theorem uniform_infinitePi_returnApproxCDF_not_lipschitz :
    let Ω₀ := ℕ → Fin 1 → ℝ
    let D : Measure (Fin 1 → ℝ) :=
      (TauCeti.Probability.uniformMeasure (-1) 1).map (fun u (_ : Fin 1) ↦ u)
    let μ : Measure Ω₀ := Measure.infinitePi fun _ : ℕ ↦ D
    let w : ℕ → Ω₀ → Fin 1 → ℝ := fun k ω ↦ ω k
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 / 2 : ℝ)]]
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(-1 / 2 : ℝ)]]
    let P : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(5 / 4 : ℝ)]]
    let γ : ℝ := 1 / 2
    let x : Fin 1 → ℝ := 0
    Q.PosDef ∧ R.PosDef ∧ 0 < γ ∧ γ < 1 ∧
      IsDiscountedLyapunovSol (closedLoopCostMatrix Q R K) (closedLoopMatrix A B K) γ P ∧
      P.PosDef ∧ closedLoopMatrix A B K = 0 ∧ (closedLoopMatrix A B K).IsSchurStable ∧
      ‖closedLoopMatrix A B K‖ = 0 ∧ ‖closedLoopMatrix A B K‖ < 1 ∧
      (∀ k, Measurable (w k)) ∧ iIndepFun w μ ∧ (∀ k, HasLaw (w k) D μ) ∧
      (∀ k, HasPDF (fun ω ↦ w k ω 0) μ volume) ∧
      (∀ u, TauCeti.Probability.uniformPDFReal (-1) 1 u ≤ 1 / 2) ∧
      (∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ) ∧
      (∀ k, (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) = 1 / 3) ∧
      (∀ k, Integrable (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖) μ) ∧
      (∀ k, (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ ∂μ) ≤ 1) ∧
      returnApproxCDF P (closedLoopMatrix A B K) γ 1 w x μ 0 = 0 ∧
      (∀ z ∈ Set.Ioo (0 : ℝ) (5 / 8),
        returnApproxCDF P (closedLoopMatrix A B K) γ 1 w x μ z = Real.sqrt (8 * z / 5)) ∧
      ¬ ∃ L₀ : ℝ, ∀ a b : ℝ,
        |returnApproxCDF P (closedLoopMatrix A B K) γ 1 w x μ a -
          returnApproxCDF P (closedLoopMatrix A B K) γ 1 w x μ b| ≤ L₀ * |a - b| := by
  dsimp only
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hD_prob := isProbabilityMeasure_fin1_uniform hab
  have hμ_prob := isProbabilityMeasure_infinitePi_uniform hab
  obtain ⟨hAK, hAK_norm, hLyap, hP_posDef, hG1_path, _⟩ :=
    uniform_fin_one_returnApprox_one_counterexample
  rw [← fin1_matrix_one_eq_of] at hAK hAK_norm hLyap hG1_path
  have hAK_stable : (closedLoopMatrix (Matrix.of ![![(1 / 2 : ℝ)]])
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.of ![![(-1 / 2 : ℝ)]])).IsSchurStable := by
    rw [hAK, ← zero_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ)]
    exact Matrix.isSchurStable_smul_one (by norm_num)
  have hAK_lt : ‖closedLoopMatrix (Matrix.of ![![(1 / 2 : ℝ)]])
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.of ![![(-1 / 2 : ℝ)]])‖ < 1 := by
    rw [hAK_norm]; norm_num
  set D : Measure (Fin 1 → ℝ) :=
    (TauCeti.Probability.uniformMeasure (-1) 1).map (fun u (_ : Fin 1) ↦ u)
  set μ : Measure (ℕ → Fin 1 → ℝ) := Measure.infinitePi fun _ : ℕ ↦ D
  set w : ℕ → (ℕ → Fin 1 → ℝ) → Fin 1 → ℝ := fun k ω ↦ ω k
  have hw_meas : ∀ k, Measurable (w k) := fun k ↦ measurable_pi_apply k
  have hindep : iIndepFun w μ := iIndepFun_infinitePi_coord D
  have hw_law : ∀ k, HasLaw (w k) D μ := fun k ↦ hasLaw_infinitePi_coord D k
  have hw0_law : ∀ k, HasLaw (fun ω ↦ w k ω 0) (TauCeti.Probability.uniformMeasure (-1) 1) μ :=
    fun k ↦ hasLaw_coord_zero_uniform hab k
  have hw_pdf : ∀ k, HasPDF (fun ω ↦ w k ω 0) μ volume :=
    fun k ↦ TauCeti.Probability.hasPDF_of_hasLaw_uniformMeasure (hw0_law k)
  have hpdf_le : ∀ u, TauCeti.Probability.uniformPDFReal (-1) 1 u ≤ 1 / 2 := by
    intro u
    by_cases hu : u ∈ Set.Ioc (-1 : ℝ) 1
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hu]; norm_num
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hu]; norm_num
  have hsq : ∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ ∧
      (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) = 1 / 3 := by
    intro k
    obtain ⟨hint, heq⟩ := uniform_dotProduct_integrable_and_integral hab k
    refine ⟨hint, ?_⟩
    rw [heq]
    norm_num
  have hnorm_int : ∀ k, Integrable (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖) μ :=
    fun k ↦ uniform_norm_toLp_integrable hab k
  have hnorm_le : ∀ k, (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ ∂μ) ≤ 1 := by
    intro k
    refine (integral_mono_ae (hnorm_int k) (integrable_const (1 : ℝ)) ?_).trans_eq (by simp)
    filter_upwards [ae_mem_Ioc_coord_zero hab k] with ω hω
    rw [fin1_norm_toLp, abs_le]
    exact ⟨hω.1.le, hω.2⟩
  set A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 / 2 : ℝ)]]
  set K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(-1 / 2 : ℝ)]]
  set P : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(5 / 4 : ℝ)]]
  set A_K := closedLoopMatrix A (1 : Matrix (Fin 1) (Fin 1) ℝ) K
  have hcdf_eq : ∀ z : ℝ,
      returnApproxCDF P A_K (1 / 2) 1 w 0 μ z =
        (TauCeti.Probability.uniformMeasure (-1) 1).real {u : ℝ | (5 / 8 : ℝ) * u ^ 2 ≤ z} := by
    intro z
    rw [returnApproxCDF_apply P A_K (1 / 2) 1 0 μ hw_meas z]
    have hset : {ω : ℕ → Fin 1 → ℝ | returnApprox P A_K (1 / 2) 1 w 0 ω ≤ z} =
        (fun ω ↦ w 0 ω 0) ⁻¹' {u : ℝ | (5 / 8 : ℝ) * u ^ 2 ≤ z} := by
      ext ω
      rw [Set.mem_ofPred_eq, returnApprox_apply, hG1_path (fun k ↦ w k ω)]
      rfl
    have hmeas0 : Measurable (fun ω : ℕ → Fin 1 → ℝ ↦ w 0 ω 0) :=
      (measurable_pi_apply 0).comp (hw_meas 0)
    have hs_meas : MeasurableSet {u : ℝ | (5 / 8 : ℝ) * u ^ 2 ≤ z} :=
      measurableSet_le (measurable_const.mul (measurable_id.pow_const 2)) measurable_const
    rw [hset, ← map_measureReal_apply hmeas0 hs_meas, (hw0_law 0).map_eq]
  have hcdf_zero : returnApproxCDF P A_K (1 / 2) 1 w 0 μ 0 = 0 := by
    rw [hcdf_eq 0, measureReal_def, TauCeti.Probability.uniformMeasure_apply]
    have hsub : {u : ℝ | (5 / 8 : ℝ) * u ^ 2 ≤ 0} ∩ Set.Ioc (-1 : ℝ) 1 = {0} := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hu, _⟩
        nlinarith [sq_nonneg u]
      · rintro rfl
        norm_num
    rw [hsub, Real.volume_singleton, mul_zero, ENNReal.toReal_zero]
  have hcdf_Ioo : ∀ z ∈ Set.Ioo (0 : ℝ) (5 / 8),
      returnApproxCDF P A_K (1 / 2) 1 w 0 μ z = Real.sqrt (8 * z / 5) := by
    intro z hz
    set r : ℝ := Real.sqrt (8 * z / 5)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith [hz.1])
    have hr_sq : r ^ 2 = 8 * z / 5 := Real.sq_sqrt (by linarith [hz.1])
    have hr_lt : r < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by linarith [hz.1]) (by linarith [hz.2])
    have hinter : {u : ℝ | (5 / 8 : ℝ) * u ^ 2 ≤ z} ∩ Set.Ioc (-1 : ℝ) 1 = Set.Icc (-r) r := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · rintro ⟨hu, _⟩
        have hu_sq : u ^ 2 ≤ r ^ 2 := by rw [hr_sq]; linarith
        have habs : |u| ≤ |r| := sq_le_sq.mp hu_sq
        rw [abs_of_pos hr_pos] at habs
        exact abs_le.mp habs
      · rintro ⟨h1, h2⟩
        have hu_abs : |u| ≤ |r| := by rw [abs_of_pos hr_pos]; exact abs_le.mpr ⟨h1, h2⟩
        have hu_sq : u ^ 2 ≤ r ^ 2 := sq_le_sq.mpr hu_abs
        refine ⟨by rw [hr_sq] at hu_sq; linarith, ⟨by linarith, by linarith⟩⟩
    rw [hcdf_eq z, measureReal_def, TauCeti.Probability.uniformMeasure_apply, hinter,
      Real.volume_Icc, show r - -r = 2 * r by ring,
      show (1 : ℝ) - (-1) = 2 by norm_num, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by positivity)]
    ring
  have hnot_lip : ¬ ∃ L₀ : ℝ, ∀ a b : ℝ,
      |returnApproxCDF P A_K (1 / 2) 1 w 0 μ a -
        returnApproxCDF P A_K (1 / 2) 1 w 0 μ b| ≤ L₀ * |a - b| := by
    rintro ⟨L₀, hLip⟩
    by_cases hL0 : 0 ≤ L₀
    · set z : ℝ := 2 / (5 * (L₀ + 1) ^ 2)
      have hL1_pos : 0 < L₀ + 1 := by linarith
      have hz_pos : 0 < z :=
        div_pos zero_lt_two (mul_pos (by norm_num) (sq_pos_of_pos hL1_pos))
      have hden : (5 : ℝ) ≤ 5 * (L₀ + 1) ^ 2 := by nlinarith
      have hz_le : z ≤ 2 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
      have hz_lt : z < 5 / 8 := by linarith
      have hz_mem : z ∈ Set.Ioo (0 : ℝ) (5 / 8) := ⟨hz_pos, hz_lt⟩
      have hLip_z := hLip z 0
      rw [hcdf_Ioo z hz_mem, hcdf_zero, sub_zero, sub_zero, abs_of_pos hz_pos,
        abs_of_pos (Real.sqrt_pos.mpr (by linarith))] at hLip_z
      have hsq_lt : (L₀ * z) ^ 2 < (Real.sqrt (8 * z / 5)) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]
        have h1 : z * (5 * (L₀ + 1) ^ 2) = 2 := by
          dsimp [z]
          field_simp [hL1_pos.ne']
        have h2 : L₀ ^ 2 < (L₀ + 1) ^ 2 := pow_lt_pow_left₀ (by linarith) hL0 two_ne_zero
        have h3 : L₀ ^ 2 * z < (L₀ + 1) ^ 2 * z := mul_lt_mul_of_pos_right h2 hz_pos
        calc (L₀ * z) ^ 2 = (L₀ ^ 2 * z) * z := by ring
          _ < ((L₀ + 1) ^ 2 * z) * z := mul_lt_mul_of_pos_right h3 hz_pos
          _ = (z * (5 * (L₀ + 1) ^ 2)) / 5 * z := by ring
          _ = (2 / 5) * z := by rw [h1]
          _ < 8 * z / 5 := by linarith
      have hlt := lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq_lt
      linarith
    · have hz_mem : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (5 / 8) := ⟨by norm_num, by norm_num⟩
      have hLip_z := hLip (1 / 4) 0
      have hneg : L₀ * |(1 / 4 : ℝ) - 0| < 0 := by
        rw [sub_zero, abs_of_pos (by norm_num)]
        linarith [not_le.mp hL0]
      linarith [abs_nonneg (returnApproxCDF P A_K (1 / 2) 1 w 0 μ (1 / 4) -
        returnApproxCDF P A_K (1 / 2) 1 w 0 μ 0)]
  exact ⟨Matrix.PosDef.one, Matrix.PosDef.one, by norm_num, by norm_num,
    hLyap, hP_posDef, hAK, hAK_stable, hAK_norm, hAK_lt, hw_meas, hindep, hw_law, hw_pdf,
    hpdf_le, fun k ↦ (hsq k).1, fun k ↦ (hsq k).2, hnorm_int, hnorm_le, hcdf_zero, hcdf_Ioo,
    hnot_lip⟩

end LipschitzCounterexamples

/-! ### 3. Counterexample to Eq. (11) Independence of $G^K_N(x)$ and $Y_N$ (`3_Main.tex:104–110`) -/

section IndependenceCounterexample

/-- **Counterexample closing Eq. (11)'s independence gap (`3_Main.tex`, lines 104–110)**:
On `Ω₀ := ℕ → Fin 1 → ℝ` with i.i.d. `uniformMeasure 0 1` disturbances and
$A = B = Q = R = 1$, $K = -1/2$ ($A_K = 1/2$, $\|A_K\|_2 = 1/2 < 1$), $P = 10/7 > 0$,
$\gamma = 1/2$, $x = 0$, $N = 1$, all standing hypotheses of Theorem 2 hold, yet
$G^K_1(0) = \frac{5}{7} w_0(0)^2$ and $Y_1$ are **not independent** because
$\mathrm{Cov}(G^K_1(0), Y_1) = \frac{5}{84} \mathbb{E}[Z] > 0$. -/
theorem uniform_infinitePi_returnApprox_not_indep_returnTail :
    let Ω₀ := ℕ → Fin 1 → ℝ
    let D : Measure (Fin 1 → ℝ) :=
      (TauCeti.Probability.uniformMeasure 0 1).map (fun u (_ : Fin 1) ↦ u)
    let μ : Measure Ω₀ := Measure.infinitePi fun _ : ℕ ↦ D
    let w : ℕ → Ω₀ → Fin 1 → ℝ := fun k ω ↦ ω k
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(-1 / 2 : ℝ)]]
    let P : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(10 / 7 : ℝ)]]
    let γ : ℝ := 1 / 2
    let x : Fin 1 → ℝ := 0
    Q.PosDef ∧ R.PosDef ∧ 0 < γ ∧ γ < 1 ∧ P.PosDef ∧
      IsDiscountedLyapunovSol (closedLoopCostMatrix Q R K) (closedLoopMatrix A B K) γ P ∧
      (closedLoopMatrix A B K).IsSchurStable ∧ ‖closedLoopMatrix A B K‖ = 1 / 2 ∧
      (∀ k, HasLaw (fun ω ↦ w k ω 0) (TauCeti.Probability.uniformMeasure 0 1) μ) ∧
      (∀ k, HasPDF (fun ω ↦ w k ω 0) μ volume) ∧
      (∀ u, TauCeti.Probability.uniformPDFReal 0 1 u ≤ 1) ∧
      (∀ k, Measurable (w k)) ∧ iIndepFun w μ ∧
      (∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ) ∧
      (∀ k, (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) = 1 / 3) ∧
      (∀ k, Integrable (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖) μ) ∧
      (∀ k, (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ ∂μ) = 1 / 2) ∧
      ¬ IndepFun (returnApprox P (closedLoopMatrix A B K) γ 1 w x)
          (returnTail P (closedLoopMatrix A B K) γ 1 w x) μ := by
  dsimp only
  have hab : (0 : ℝ) < 1 := zero_lt_one
  have hD_prob := isProbabilityMeasure_fin1_uniform hab
  have hμ_prob := isProbabilityMeasure_infinitePi_uniform hab
  set D : Measure (Fin 1 → ℝ) :=
    (TauCeti.Probability.uniformMeasure 0 1).map (fun u (_ : Fin 1) ↦ u)
  set μ : Measure (ℕ → Fin 1 → ℝ) := Measure.infinitePi fun _ : ℕ ↦ D
  set w : ℕ → (ℕ → Fin 1 → ℝ) → Fin 1 → ℝ := fun k ω ↦ ω k
  set K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(-1 / 2 : ℝ)]]
  set P : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(10 / 7 : ℝ)]]
  set A_K := closedLoopMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) K
  have hAK_eq : A_K = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    dsimp [A_K]
    rw [closedLoopMatrix_def]
    simp [K]
    norm_num
  have hAK_stable : A_K.IsSchurStable := by
    rw [hAK_eq]
    exact Matrix.isSchurStable_smul_one (by norm_num)
  have hAK_norm : ‖A_K‖ = 1 / 2 := by
    rw [hAK_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), fin1_l2_opNorm_one, mul_one]
  have hP_posDef : P.PosDef := fin1_posDef_of_pos (by norm_num)
  have hLyap : IsDiscountedLyapunovSol
      (closedLoopCostMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) K)
      A_K (1 / 2) P := by
    rw [isDiscountedLyapunovSol_iff]
    ext i j
    fin_cases i
    fin_cases j
    dsimp [A_K]
    rw [closedLoopCostMatrix_def, closedLoopMatrix_def]
    simp [K, P, Matrix.mul_apply]
    norm_num
  have hw_meas : ∀ k, Measurable (w k) := fun k ↦ measurable_pi_apply k
  have hindep : iIndepFun w μ := iIndepFun_infinitePi_coord D
  have hw0_law : ∀ k, HasLaw (fun ω ↦ w k ω 0) (TauCeti.Probability.uniformMeasure 0 1) μ :=
    fun k ↦ hasLaw_coord_zero_uniform hab k
  have hw_pdf : ∀ k, HasPDF (fun ω ↦ w k ω 0) μ volume :=
    fun k ↦ TauCeti.Probability.hasPDF_of_hasLaw_uniformMeasure (hw0_law k)
  have hpdf_le : ∀ u, TauCeti.Probability.uniformPDFReal 0 1 u ≤ 1 := by
    intro u
    by_cases hu : u ∈ Set.Ioc (0 : ℝ) 1
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hu]; norm_num
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hu]; norm_num
  have hsq : ∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ ∧
      (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) = 1 / 3 := by
    intro k
    obtain ⟨hint, heq⟩ := uniform_dotProduct_integrable_and_integral hab k
    refine ⟨hint, ?_⟩
    rw [heq]
    norm_num
  have hnorm_int : ∀ k, Integrable (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖) μ :=
    fun k ↦ uniform_norm_toLp_integrable hab k
  have hnorm_eq : ∀ k, (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ ∂μ) = 1 / 2 := by
    intro k
    rw [uniform_norm_toLp_integral_of_nonneg hab le_rfl k]
    norm_num
  set u : ℕ → (ℕ → Fin 1 → ℝ) → ℝ := fun k ω ↦ w k ω 0
  set u₀ : (ℕ → Fin 1 → ℝ) → ℝ := u 0
  set Z : (ℕ → Fin 1 → ℝ) → ℝ :=
    fun ω ↦ (10 / 7 : ℝ) * ∑' t : ℕ, (1 / 4 : ℝ) ^ (t + 1) * u (t + 1) ω
  set Rquad : (ℕ → Fin 1 → ℝ) → ℝ :=
    fun ω ↦ ∑' t : ℕ, (1 / 2 : ℝ) ^ (t + 2) * (10 / 7 : ℝ) * (u (t + 1) ω) ^ 2
  set Rcross : (ℕ → Fin 1 → ℝ) → ℝ :=
    fun ω ↦ ∑' t : ℕ, (1 / 2 : ℝ) ^ (t + 2) * (10 / 7 : ℝ) * u (t + 1) ω *
      ∑ s ∈ Finset.range t, (1 / 2 : ℝ) ^ (t - s) * u (s + 1) ω
  set R : (ℕ → Fin 1 → ℝ) → ℝ := fun ω ↦ Rquad ω + 2 * Rcross ω
  have hu_meas : ∀ k, Measurable (u k) := fun k ↦ (measurable_pi_apply 0).comp (hw_meas k)
  have hZ_meas : Measurable Z :=
    measurable_const.mul (Measurable.tsum fun t ↦ measurable_const.mul (hu_meas (t + 1)))
  have hR_meas : Measurable R := by
    refine (Measurable.tsum fun t ↦ measurable_const.mul ((hu_meas (t + 1)).pow_const 2)).add ?_
    refine measurable_const.mul (Measurable.tsum fun t ↦ ?_)
    refine (measurable_const.mul (hu_meas (t + 1))).mul ?_
    exact Finset.measurable_sum (Finset.range t) fun s _ ↦ measurable_const.mul (hu_meas (s + 1))
  have hae_mem : ∀ᵐ ω ∂μ, ∀ k : ℕ, u k ω ∈ Set.Ioc (0 : ℝ) 1 :=
    ae_all_iff.mpr fun k ↦ ae_mem_Ioc_coord_zero hab k
  have hP_00 : P 0 0 = 10 / 7 := rfl
  have hX_eq : ∀ ω, returnApprox P A_K (1 / 2) 1 w 0 ω = (5 / 7 : ℝ) * (u₀ ω) ^ 2 := by
    intro ω
    rw [returnApprox_apply, returnApproxPath_succ, returnApproxPath_zero, quadNoiseTerm_def,
      linearStateTerm_def, crossNoiseTerm_zero]
    simp_rw [fin1_dotProduct, fin1_mulVec_apply]
    rw [hP_00]
    dsimp only [u₀, u]
    simp only [Pi.zero_apply, mul_zero, add_zero, zero_add]
    ring
  have hAK_00 : A_K 0 0 = 1 / 2 := by simp [hAK_eq]
  have hae_tail : ∀ᵐ ω ∂μ, returnTail P A_K (1 / 2) 1 w 0 ω = u₀ ω * Z ω + R ω := by
    filter_upwards [hae_mem] with ω hω
    have hu_01 : ∀ k, 0 ≤ u k ω ∧ u k ω ≤ 1 := fun k ↦ ⟨(hω k).1.le, (hω k).2⟩
    have hsum_Z : Summable (fun t : ℕ ↦ (1 / 4 : ℝ) ^ (t + 1) * u (t + 1) ω) := by
      refine Summable.of_norm_bounded (g := fun t : ℕ ↦ (1 / 4 : ℝ) ^ (t + 1))
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
          Nat.succ_injective)
        fun t ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) _),
        abs_of_nonneg (hu_01 (t + 1)).1]
      exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (hu_01 (t + 1)).2
    have hsum_Z0 : Summable (fun t : ℕ ↦
        (1 / 2 : ℝ) * (10 / 7 : ℝ) * (1 / 4 : ℝ) ^ (t + 1) * u (t + 1) ω * u₀ ω) := by
      have hrew : (fun t : ℕ ↦
          (1 / 2 : ℝ) * (10 / 7 : ℝ) * (1 / 4 : ℝ) ^ (t + 1) * u (t + 1) ω * u₀ ω) =
          fun t ↦ ((1 / 2 : ℝ) * (10 / 7 : ℝ) * u₀ ω) *
            ((1 / 4 : ℝ) ^ (t + 1) * u (t + 1) ω) := by
        ext t; ring
      rw [hrew]
      exact hsum_Z.mul_left _
    have hsum_Rcross : Summable (fun t : ℕ ↦ (1 / 2 : ℝ) ^ (t + 2) * (10 / 7 : ℝ) * u (t + 1) ω *
        ∑ s ∈ Finset.range t, (1 / 2 : ℝ) ^ (t - s) * u (s + 1) ω) := by
      refine Summable.of_norm_bounded (g := fun t : ℕ ↦ (1 / 2 : ℝ) ^ (t + 2) * (10 / 7 : ℝ))
        (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
          (fun _ _ h ↦ by omega)).mul_right _) fun t ↦ ?_
      have hinner_nonneg : 0 ≤ ∑ s ∈ Finset.range t, (1 / 2 : ℝ) ^ (t - s) * u (s + 1) ω :=
        Finset.sum_nonneg fun s _ ↦ mul_nonneg (pow_nonneg (by norm_num) _) (hu_01 (s + 1)).1
      have hinner_le : (∑ s ∈ Finset.range t, (1 / 2 : ℝ) ^ (t - s) * u (s + 1) ω) ≤ 1 := by
        calc ∑ s ∈ Finset.range t, (1 / 2 : ℝ) ^ (t - s) * u (s + 1) ω
            ≤ ∑ s ∈ Finset.range t, (1 / 2 : ℝ) ^ (t - s) := Finset.sum_le_sum fun s _ ↦
              mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (hu_01 (s + 1)).2
          _ ≤ (1 / 2 : ℝ) / (1 - 1 / 2) :=
              sum_pow_sub_le_div (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) t
          _ = 1 := by norm_num
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num)) (hu_01 (t + 1)).1)
        hinner_nonneg)]
      calc (1 / 2 : ℝ) ^ (t + 2) * (10 / 7) * u (t + 1) ω *
            ∑ s ∈ Finset.range t, (1 / 2 : ℝ) ^ (t - s) * u (s + 1) ω
          ≤ (1 / 2 : ℝ) ^ (t + 2) * (10 / 7) * 1 * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hu_01 (t + 1)).2
              (mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num)))
              hinner_le hinner_nonneg (by positivity)
        _ = (1 / 2 : ℝ) ^ (t + 2) * (10 / 7) := by ring
    have hq_eq : ∀ t : ℕ, quadNoiseTerm P (1 / 2) (fun k ↦ w k ω) (t + 1) =
        (1 / 2 : ℝ) ^ (t + 2) * (10 / 7 : ℝ) * (u (t + 1) ω) ^ 2 := fun t ↦ by
      rw [quadNoiseTerm_def, fin1_dotProduct, fin1_mulVec_apply, hP_00]
      simp only [u]
      ring
    have hl_eq : ∀ t : ℕ, linearStateTerm P A_K (1 / 2) (fun k ↦ w k ω) 0 (t + 1) = 0 :=
      fun t ↦ by simp [linearStateTerm_def]
    have hc_eq : ∀ t : ℕ, crossNoiseTerm P A_K (1 / 2) (fun k ↦ w k ω) (t + 1) =
        (1 / 2 : ℝ) * (10 / 7 : ℝ) * (1 / 4 : ℝ) ^ (t + 1) * u (t + 1) ω * u₀ ω +
          (1 / 2 : ℝ) ^ (t + 2) * (10 / 7 : ℝ) * u (t + 1) ω *
            ∑ s ∈ Finset.range t, (1 / 2 : ℝ) ^ (t - s) * u (s + 1) ω := by
      intro t
      rw [crossNoiseTerm_def, crossNoiseInnerSum_def, Finset.sum_range_succ']
      simp only [Nat.sub_zero, show ∀ s : ℕ, t + 1 - (s + 1) = t - s by intro s; omega]
      rw [mulVec_add, mulVec_sum, dotProduct_add, dotProduct_sum, mul_add]
      have hpow4 : (1 / 2 : ℝ) ^ (t + 1 + 1) * (1 / 2 : ℝ) ^ (t + 1) =
          (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (t + 1) := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num, mul_pow, pow_succ']
        ring
      have hhead : (1 / 2 : ℝ) ^ (t + 1 + 1) *
          (w (t + 1) ω ⬝ᵥ (P *ᵥ ((A_K ^ (t + 1)) *ᵥ w 0 ω))) =
          (1 / 2 : ℝ) * (10 / 7 : ℝ) * (1 / 4 : ℝ) ^ (t + 1) * u (t + 1) ω * u₀ ω := by
        rw [fin1_dotProduct, fin1_mulVec_apply, fin1_mulVec_apply, fin1_pow_apply, hP_00, hAK_00]
        calc (1 / 2 : ℝ) ^ (t + 1 + 1) *
              (u (t + 1) ω * (10 / 7 * ((1 / 2) ^ (t + 1) * u₀ ω)))
            = ((1 / 2 : ℝ) ^ (t + 1 + 1) * (1 / 2 : ℝ) ^ (t + 1)) *
                ((10 / 7 : ℝ) * u (t + 1) ω * u₀ ω) := by ring
          _ = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ (t + 1) * ((10 / 7 : ℝ) * u (t + 1) ω * u₀ ω) := by
              rw [hpow4]
          _ = _ := by ring
      have htail : (1 / 2 : ℝ) ^ (t + 1 + 1) *
          ∑ s ∈ Finset.range t, w (t + 1) ω ⬝ᵥ (P *ᵥ ((A_K ^ (t - s)) *ᵥ w (s + 1) ω)) =
          (1 / 2 : ℝ) ^ (t + 2) * (10 / 7 : ℝ) * u (t + 1) ω *
            ∑ s ∈ Finset.range t, (1 / 2 : ℝ) ^ (t - s) * u (s + 1) ω := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [fin1_dotProduct, fin1_mulVec_apply, fin1_mulVec_apply, fin1_pow_apply, hP_00, hAK_00]
        change (1 / 2 : ℝ) ^ (t + 1 + 1) *
          (u (t + 1) ω * (10 / 7 * ((1 / 2) ^ (t - s) * u (s + 1) ω))) = _
        ring
      rw [hhead, htail, add_comm]
    rw [returnTail_apply, returnTailPath_def]
    simp_rw [hq_eq, hl_eq, tsum_zero, mul_zero, add_zero, hc_eq]
    rw [hsum_Z0.tsum_add hsum_Rcross]
    have hZ_term : 2 * ∑' t : ℕ,
        (1 / 2 : ℝ) * (10 / 7 : ℝ) * (1 / 4 : ℝ) ^ (t + 1) * u (t + 1) ω * u₀ ω =
        u₀ ω * Z ω := by
      have hrew : (fun t : ℕ ↦
          (1 / 2 : ℝ) * (10 / 7 : ℝ) * (1 / 4 : ℝ) ^ (t + 1) * u (t + 1) ω * u₀ ω) =
          fun t ↦ ((1 / 2 : ℝ) * (10 / 7 : ℝ) * u₀ ω) *
            ((1 / 4 : ℝ) ^ (t + 1) * u (t + 1) ω) := by
        ext t; ring
      rw [hrew, tsum_mul_left]
      dsimp [Z]
      ring
    dsimp [R, Rquad, Rcross]
    linarith [hZ_term]
  have hu_pow_int : ∀ m : ℕ, Integrable (fun ω ↦ (u₀ ω) ^ m) μ := fun m ↦ by
    refine Integrable.of_bound ((hu_meas 0).pow_const m).aestronglyMeasurable 1 ?_
    filter_upwards [hae_mem] with ω hω
    rw [Real.norm_eq_abs, abs_pow, abs_of_pos (hω 0).1]
    exact pow_le_one₀ (hω 0).1.le (hω 0).2
  have hZ_bound : ∀ᵐ ω ∂μ, 0 ≤ Z ω ∧ Z ω ≤ 1 ∧ (5 / 14 : ℝ) * u 1 ω ≤ Z ω := by
    filter_upwards [hae_mem] with ω hω
    have hu_01 : ∀ k, 0 ≤ u k ω ∧ u k ω ≤ 1 := fun k ↦ ⟨(hω k).1.le, (hω k).2⟩
    have hsum_Z : Summable (fun t : ℕ ↦ (1 / 4 : ℝ) ^ (t + 1) * u (t + 1) ω) := by
      refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg (by norm_num) _) (hu_01 _).1)
        (fun t ↦ mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (hu_01 _).2)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
          Nat.succ_injective)
    have hsum_geom : (∑' t : ℕ, (1 / 4 : ℝ) ^ (t + 1)) = 1 / 3 := by
      have h1 : (fun t : ℕ ↦ (1 / 4 : ℝ) ^ (t + 1)) = fun t ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ t := by
        ext t; rw [pow_succ']
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have htsum_nonneg : 0 ≤ ∑' t : ℕ, (1 / 4 : ℝ) ^ (t + 1) * u (t + 1) ω :=
      tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg (by norm_num) _) (hu_01 _).1
    have htsum_le : (∑' t : ℕ, (1 / 4 : ℝ) ^ (t + 1) * u (t + 1) ω) ≤ 1 / 3 := by
      calc ∑' t : ℕ, (1 / 4 : ℝ) ^ (t + 1) * u (t + 1) ω
          ≤ ∑' t : ℕ, (1 / 4 : ℝ) ^ (t + 1) :=
            hsum_Z.tsum_le_tsum
              (fun t ↦ mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (hu_01 _).2)
              ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
                Nat.succ_injective)
        _ = 1 / 3 := hsum_geom
    have ht0 : (1 / 4 : ℝ) * u 1 ω ≤ ∑' t : ℕ, (1 / 4 : ℝ) ^ (t + 1) * u (t + 1) ω := by
      have h := hsum_Z.le_tsum 0 (fun t _ ↦ mul_nonneg (pow_nonneg (by norm_num) _) (hu_01 _).1)
      simpa using h
    refine ⟨mul_nonneg (by norm_num) htsum_nonneg, ?_, ?_⟩
    · dsimp [Z]; linarith
    · dsimp [Z]; linarith
  have hZ_int : Integrable Z μ := by
    refine Integrable.of_bound hZ_meas.aestronglyMeasurable 1 ?_
    filter_upwards [hZ_bound] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
    exact hω.2.1
  have hR_bound : ∀ᵐ ω ∂μ, 0 ≤ R ω ∧ R ω ≤ 3 := by
    filter_upwards [hae_mem] with ω hω
    have hu_01 : ∀ k, 0 ≤ u k ω ∧ u k ω ≤ 1 := fun k ↦ ⟨(hω k).1.le, (hω k).2⟩
    have hgeom : Summable (fun t : ℕ ↦ (1 / 2 : ℝ) ^ (t + 2) * (10 / 7 : ℝ)) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (fun (a b : ℕ) (h : a + 2 = b + 2) ↦ Nat.add_right_cancel h)).mul_right _
    have hgeom_sum : (∑' t : ℕ, (1 / 2 : ℝ) ^ (t + 2) * (10 / 7 : ℝ)) = 5 / 7 := by
      have h1 : (fun t : ℕ ↦ (1 / 2 : ℝ) ^ (t + 2) * (10 / 7 : ℝ)) =
          fun t ↦ (5 / 14 : ℝ) * (1 / 2 : ℝ) ^ t := by
        ext t; rw [pow_add]; ring
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hsum_q : Summable (fun t : ℕ ↦ (1 / 2 : ℝ) ^ (t + 2) * (10 / 7 : ℝ) * (u (t + 1) ω) ^ 2) :=
      Summable.of_nonneg_of_le
        (fun t ↦ mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num)) (sq_nonneg _))
        (fun t ↦ mul_le_of_le_one_right
          (mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num))
          (pow_le_one₀ (hu_01 _).1 (hu_01 _).2))
        hgeom
    have hq_nonneg : 0 ≤ Rquad ω :=
      tsum_nonneg fun t ↦
        mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num)) (sq_nonneg _)
    have hq_le : Rquad ω ≤ 5 / 7 := by
      calc Rquad ω ≤ ∑' t : ℕ, (1 / 2 : ℝ) ^ (t + 2) * (10 / 7 : ℝ) :=
            hsum_q.tsum_le_tsum
              (fun t ↦ mul_le_of_le_one_right
                (mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num))
                (pow_le_one₀ (hu_01 _).1 (hu_01 _).2))
              hgeom
        _ = 5 / 7 := hgeom_sum
    have hc_term_nonneg : ∀ t : ℕ, 0 ≤ (1 / 2 : ℝ) ^ (t + 2) * (10 / 7 : ℝ) * u (t + 1) ω *
        ∑ s ∈ Finset.range t, (1 / 2 : ℝ) ^ (t - s) * u (s + 1) ω := fun t ↦
      mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num)) (hu_01 _).1)
        (Finset.sum_nonneg fun s _ ↦ mul_nonneg (pow_nonneg (by norm_num) _) (hu_01 _).1)
    have hc_term_le : ∀ t : ℕ, (1 / 2 : ℝ) ^ (t + 2) * (10 / 7 : ℝ) * u (t + 1) ω *
        (∑ s ∈ Finset.range t, (1 / 2 : ℝ) ^ (t - s) * u (s + 1) ω) ≤
        (1 / 2 : ℝ) ^ (t + 2) * (10 / 7 : ℝ) := by
      intro t
      have hinner_nonneg : 0 ≤ ∑ s ∈ Finset.range t, (1 / 2 : ℝ) ^ (t - s) * u (s + 1) ω :=
        Finset.sum_nonneg fun s _ ↦ mul_nonneg (pow_nonneg (by norm_num) _) (hu_01 _).1
      have hinner_le : (∑ s ∈ Finset.range t, (1 / 2 : ℝ) ^ (t - s) * u (s + 1) ω) ≤ 1 := by
        calc ∑ s ∈ Finset.range t, (1 / 2 : ℝ) ^ (t - s) * u (s + 1) ω
            ≤ ∑ s ∈ Finset.range t, (1 / 2 : ℝ) ^ (t - s) := Finset.sum_le_sum fun s _ ↦
              mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (hu_01 _).2
          _ ≤ (1 / 2 : ℝ) / (1 - 1 / 2) :=
              sum_pow_sub_le_div (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) t
          _ = 1 := by norm_num
      calc (1 / 2 : ℝ) ^ (t + 2) * (10 / 7) * u (t + 1) ω *
            ∑ s ∈ Finset.range t, (1 / 2 : ℝ) ^ (t - s) * u (s + 1) ω
          ≤ (1 / 2 : ℝ) ^ (t + 2) * (10 / 7) * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hu_01 _).2
              (mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num)))
              hinner_le hinner_nonneg (by positivity)
        _ = (1 / 2 : ℝ) ^ (t + 2) * (10 / 7) := by ring
    have hsum_c := Summable.of_nonneg_of_le hc_term_nonneg hc_term_le hgeom
    have hc_nonneg : 0 ≤ Rcross ω := tsum_nonneg hc_term_nonneg
    have hc_le : Rcross ω ≤ 5 / 7 :=
      (hsum_c.tsum_le_tsum hc_term_le hgeom).trans_eq hgeom_sum
    dsimp [R]
    exact ⟨by linarith, by linarith⟩
  have hR_int : Integrable R μ := by
    refine Integrable.of_bound hR_meas.aestronglyMeasurable 3 ?_
    filter_upwards [hR_bound] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
    exact hω.2
  have hind_pair : IndepFun u₀ (fun ω ↦ (Z ω, R ω)) μ := by
    have hdisj : Disjoint ({0} : Set ℕ) (Set.Ici 1) :=
      Set.disjoint_singleton_left.mpr (by simp)
    have hset := hindep.indepFun_set ({0} : Set ℕ) (Set.Ici 1) hdisj hw_meas
    set φ₀ : (({0} : Set ℕ) → Fin 1 → ℝ) → ℝ := fun f ↦ f ⟨0, rfl⟩ 0
    set φ₁ : (Set.Ici (1 : ℕ) → Fin 1 → ℝ) → ℝ × ℝ := fun g ↦
      ((10 / 7 : ℝ) * ∑' t : ℕ, (1 / 4 : ℝ) ^ (t + 1) * g ⟨t + 1, Nat.le_add_left 1 t⟩ 0,
       (∑' t : ℕ, (1 / 2 : ℝ) ^ (t + 2) * (10 / 7 : ℝ) *
          (g ⟨t + 1, Nat.le_add_left 1 t⟩ 0) ^ 2) +
        2 * ∑' t : ℕ, (1 / 2 : ℝ) ^ (t + 2) * (10 / 7 : ℝ) *
          g ⟨t + 1, Nat.le_add_left 1 t⟩ 0 *
          ∑ s ∈ Finset.range t, (1 / 2 : ℝ) ^ (t - s) * g ⟨s + 1, Nat.le_add_left 1 s⟩ 0)
    have hφ₀ : Measurable φ₀ :=
      (measurable_pi_apply 0).comp (measurable_pi_apply (⟨0, rfl⟩ : ({0} : Set ℕ)))
    have hg : ∀ k : ℕ, Measurable (fun g : Set.Ici (1 : ℕ) → Fin 1 → ℝ ↦
        g ⟨k + 1, Nat.le_add_left 1 k⟩ 0) :=
      fun k ↦ (measurable_pi_apply 0).comp
        (measurable_pi_apply (⟨k + 1, Nat.le_add_left 1 k⟩ : Set.Ici (1 : ℕ)))
    have hφ₁ : Measurable φ₁ := by
      refine Measurable.prodMk
        (measurable_const.mul (Measurable.tsum fun t ↦ measurable_const.mul (hg t))) ?_
      refine (Measurable.tsum fun t ↦ measurable_const.mul ((hg t).pow_const 2)).add ?_
      refine measurable_const.mul (Measurable.tsum fun t ↦ ?_)
      exact (measurable_const.mul (hg t)).mul
        (Finset.measurable_sum (Finset.range t) fun s _ ↦ measurable_const.mul (hg s))
    exact hset.comp hφ₀ hφ₁
  have h_u0_Z : IndepFun u₀ Z μ := hind_pair.comp measurable_id measurable_fst
  have h_u2_R : IndepFun (fun ω ↦ (u₀ ω) ^ 2) R μ :=
    hind_pair.comp (measurable_id.pow_const 2) measurable_snd
  have h_u3_Z : IndepFun (fun ω ↦ (u₀ ω) ^ 3) Z μ :=
    hind_pair.comp (measurable_id.pow_const 3) measurable_fst
  have hu_moment : ∀ m : ℕ, (∫ ω, (u₀ ω) ^ m ∂μ) = 1 / ((m : ℝ) + 1) := by
    intro m
    obtain ⟨_, heq⟩ := uniform_integrable_and_integral_pow hab m
    have hm0 : Measurable u₀ := hu_meas 0
    change ∫ ω, (fun y : ℝ ↦ y ^ m) (u₀ ω) ∂μ = _
    rw [← integral_map hm0.aemeasurable (continuous_pow m).aestronglyMeasurable,
      (hw0_law 0).map_eq, heq]
    simp
  have hZ_pos : 0 < ∫ ω, Z ω ∂μ := by
    have hu1_int : Integrable (fun ω ↦ (5 / 14 : ℝ) * u 1 ω) μ := by
      refine Integrable.of_bound ((hu_meas 1).const_mul _).aestronglyMeasurable (5 / 14) ?_
      filter_upwards [hae_mem] with ω hω
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num), abs_of_pos (hω 1).1]
      exact mul_le_of_le_one_right (by norm_num) (hω 1).2
    have hle := integral_mono_ae hu1_int hZ_int (hZ_bound.mono fun _ h ↦ h.2.2)
    have hu1_eq : (∫ ω, u 1 ω ∂μ) = 1 / 2 := by
      change (∫ ω : ℕ → Fin 1 → ℝ, id (u 1 ω) ∂μ) = 1 / 2
      rw [← integral_map (hu_meas 1).aemeasurable continuous_id.aestronglyMeasurable,
        (hw0_law 1).map_eq]
      dsimp only [id]
      rw [TauCeti.Probability.integral_id_uniformMeasure hab]
      norm_num
    rw [integral_const_mul, hu1_eq] at hle
    linarith
  have hu0Z_int : Integrable (fun ω ↦ u₀ ω * Z ω) μ :=
    h_u0_Z.integrable_mul (by simpa using hu_pow_int 1) hZ_int
  have hu2R_int : Integrable (fun ω ↦ (u₀ ω) ^ 2 * R ω) μ :=
    h_u2_R.integrable_mul (hu_pow_int 2) hR_int
  have hu3Z_int : Integrable (fun ω ↦ (u₀ ω) ^ 3 * Z ω) μ :=
    h_u3_Z.integrable_mul (hu_pow_int 3) hZ_int
  have hX_meas : Measurable (returnApprox P A_K (1 / 2) 1 w 0) :=
    measurable_returnApprox P A_K (1 / 2) 1 hw_meas 0
  have hY_meas : Measurable (returnTail P A_K (1 / 2) 1 w 0) :=
    measurable_returnTail P A_K (1 / 2) 1 hw_meas 0
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one, by norm_num, by norm_num, hP_posDef, hLyap,
    hAK_stable, hAK_norm, hw0_law, hw_pdf, hpdf_le, hw_meas, hindep, fun k ↦ (hsq k).1,
    fun k ↦ (hsq k).2, hnorm_int, hnorm_eq, ?_⟩
  intro h_ind
  have hmul_eq := h_ind.integral_fun_mul_eq_mul_integral
    hX_meas.aestronglyMeasurable hY_meas.aestronglyMeasurable
  have hLHS : (∫ ω, returnApprox P A_K (1 / 2) 1 w 0 ω * returnTail P A_K (1 / 2) 1 w 0 ω ∂μ) =
      (5 / 7 : ℝ) * (1 / 4 : ℝ) * (∫ ω, Z ω ∂μ) +
        (5 / 7 : ℝ) * (1 / 3 : ℝ) * (∫ ω, R ω ∂μ) := by
    have hae_prod : (fun ω ↦ returnApprox P A_K (1 / 2) 1 w 0 ω *
        returnTail P A_K (1 / 2) 1 w 0 ω) =ᵐ[μ]
        fun ω ↦ (5 / 7 : ℝ) * ((u₀ ω) ^ 3 * Z ω) + (5 / 7 : ℝ) * ((u₀ ω) ^ 2 * R ω) := by
      filter_upwards [hae_tail] with ω hω
      rw [hX_eq, hω]
      ring
    rw [integral_congr_ae hae_prod,
      integral_add (hu3Z_int.const_mul _) (hu2R_int.const_mul _),
      integral_const_mul, integral_const_mul,
      h_u3_Z.integral_fun_mul_eq_mul_integral
        ((hu_meas 0).pow_const 3).aestronglyMeasurable hZ_meas.aestronglyMeasurable,
      h_u2_R.integral_fun_mul_eq_mul_integral
        ((hu_meas 0).pow_const 2).aestronglyMeasurable hR_meas.aestronglyMeasurable,
      hu_moment 3, hu_moment 2]
    norm_num
    ring
  have hEX : (∫ ω, returnApprox P A_K (1 / 2) 1 w 0 ω ∂μ) = (5 / 7 : ℝ) * (1 / 3 : ℝ) := by
    simp_rw [hX_eq]
    rw [integral_const_mul, hu_moment 2]
    norm_num
  have hEY : (∫ ω, returnTail P A_K (1 / 2) 1 w 0 ω ∂μ) =
      (1 / 2 : ℝ) * (∫ ω, Z ω ∂μ) + (∫ ω, R ω ∂μ) := by
    rw [integral_congr_ae hae_tail, integral_add hu0Z_int hR_int,
      h_u0_Z.integral_fun_mul_eq_mul_integral (hu_meas 0).aestronglyMeasurable
        hZ_meas.aestronglyMeasurable]
    have hu1 : (∫ ω, u₀ ω ∂μ) = 1 / 2 := by
      have h := hu_moment 1
      simp only [pow_one] at h
      rw [h]
      norm_num
    rw [hu1]
  rw [hLHS, hEX, hEY] at hmul_eq
  linarith

end IndependenceCounterexample

/-! ### 4. Joint Non-Vacuity Witness for `theorem2_iSup_cdf_approx_bound_of_indepFun` -/

section NonVacuity

/-- **Genuine joint non-vacuity witness for `theorem2_iSup_cdf_approx_bound_of_indepFun`**:
With $A = 1/2, B = Q = R = 1, K = -1/2$ ($A_K = 0$), $P = 5/4 > 0$, $\gamma = 1/2$, $x = 0$,
$N = 1$, and i.i.d. `uniformMeasure 1 2` disturbances on `ℕ → Fin 1 → ℝ`, the truncated return
$G^K_1(0) = \frac{5}{8} w_0(0)^2$ is supported away from $0$ on $[5/8, 5/2]$ so its CDF
`returnApproxCDF` is $L_0$-Lipschitz with $L_0 = 4/5$, and `IndepFun returnApprox returnTail μ`
holds via `iIndepFun.indepFun_set` because $A_K = 0$ eliminates cross-noise coupling. -/
theorem nonvacuity_theorem2_indep_of_zero_closedLoop :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (μ : Measure Ω₀) (_ : IsProbabilityMeasure μ)
      (D : Measure (Fin 1 → ℝ))
      (A B Q R K P : Matrix (Fin 1) (Fin 1) ℝ) (γ ρ_K σ₀ μ₀ L₀ : ℝ)
      (w : ℕ → Ω₀ → Fin 1 → ℝ) (x : Fin 1 → ℝ) (N : ℕ),
      Q.PosDef ∧ R.PosDef ∧ P.PosDef ∧ P.IsSymm ∧
      0 < γ ∧ γ < 1 ∧
      IsDiscountedLyapunovSol (closedLoopCostMatrix Q R K) (closedLoopMatrix A B K) γ P ∧
      closedLoopMatrix A B K = 0 ∧
      ‖closedLoopMatrix A B K‖ ≤ ρ_K ∧ ρ_K < 1 ∧ 0 ≤ μ₀ ∧ 0 ≤ L₀ ∧ 0 < N ∧
      (∀ k, HasLaw (w k) D μ) ∧
      (∀ k, HasLaw (fun ω ↦ w k ω 0) (TauCeti.Probability.uniformMeasure 1 2) μ) ∧
      (∀ k, HasPDF (fun ω ↦ w k ω 0) μ volume) ∧
      (∀ u, TauCeti.Probability.uniformPDFReal 1 2 u ≤ 1) ∧
      (∀ k, Measurable (w k)) ∧ iIndepFun w μ ∧
      (∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ) ∧
      (∀ k, 0 < ∫ ω, w k ω ⬝ᵥ w k ω ∂μ) ∧
      (∀ k, (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) ≤ σ₀ ^ 2) ∧
      (∀ k, Integrable (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖) μ) ∧
      (∀ k, (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ ∂μ) ≤ μ₀) ∧
      IndepFun (returnApprox P (closedLoopMatrix A B K) γ N w x)
        (returnTail P (closedLoopMatrix A B K) γ N w x) μ ∧
      (∀ a b : ℝ,
        |returnApproxCDF P (closedLoopMatrix A B K) γ N w x μ a -
          returnApproxCDF P (closedLoopMatrix A B K) γ N w x μ b| ≤ L₀ * |a - b|) ∧
      (⨆ z : ℝ,
        |returnExactCDF P (closedLoopMatrix A B K) γ w x μ z -
          returnApproxCDF P (closedLoopMatrix A B K) γ N w x μ z|) ≤
        approxBoundConst P γ ρ_K σ₀ μ₀ L₀ x * γ ^ N := by
  have hab : (1 : ℝ) < 2 := by norm_num
  have hD_prob := isProbabilityMeasure_fin1_uniform hab
  have hμ_prob := isProbabilityMeasure_infinitePi_uniform hab
  obtain ⟨hAK, hAK_norm, hLyap, hP_posDef, hG1_path, _⟩ :=
    uniform_fin_one_returnApprox_one_counterexample
  rw [← fin1_matrix_one_eq_of] at hAK hAK_norm hLyap hG1_path
  set D : Measure (Fin 1 → ℝ) :=
    (TauCeti.Probability.uniformMeasure 1 2).map (fun u (_ : Fin 1) ↦ u)
  set μ : Measure (ℕ → Fin 1 → ℝ) := Measure.infinitePi fun _ : ℕ ↦ D
  set w : ℕ → (ℕ → Fin 1 → ℝ) → Fin 1 → ℝ := fun k ω ↦ ω k
  set A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 / 2 : ℝ)]]
  set K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(-1 / 2 : ℝ)]]
  set P : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(5 / 4 : ℝ)]]
  set A_K := closedLoopMatrix A (1 : Matrix (Fin 1) (Fin 1) ℝ) K
  have hP_symm : P.IsSymm := hP_posDef.isHermitian
  have hw_meas : ∀ k, Measurable (w k) := fun k ↦ measurable_pi_apply k
  have hindep : iIndepFun w μ := iIndepFun_infinitePi_coord D
  have hw_law : ∀ k, HasLaw (w k) D μ := fun k ↦ hasLaw_infinitePi_coord D k
  have hw0_law : ∀ k, HasLaw (fun ω ↦ w k ω 0) (TauCeti.Probability.uniformMeasure 1 2) μ :=
    fun k ↦ hasLaw_coord_zero_uniform hab k
  have hw_pdf : ∀ k, HasPDF (fun ω ↦ w k ω 0) μ volume :=
    fun k ↦ TauCeti.Probability.hasPDF_of_hasLaw_uniformMeasure (hw0_law k)
  have hpdf_le : ∀ u, TauCeti.Probability.uniformPDFReal 1 2 u ≤ 1 := by
    intro u
    by_cases hu : u ∈ Set.Ioc (1 : ℝ) 2
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hu]; norm_num
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hu]; norm_num
  have hsq : ∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ ∧
      (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) = 7 / 3 := by
    intro k
    obtain ⟨hint, heq⟩ := uniform_dotProduct_integrable_and_integral hab k
    refine ⟨hint, ?_⟩
    rw [heq]
    norm_num
  have hsq_pos : ∀ k, 0 < ∫ ω, w k ω ⬝ᵥ w k ω ∂μ := fun k ↦ by rw [(hsq k).2]; norm_num
  have hsq_le : ∀ k, (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) ≤ (2 : ℝ) ^ 2 := fun k ↦ by
    rw [(hsq k).2]; norm_num
  have hnorm_int : ∀ k, Integrable (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖) μ :=
    fun k ↦ uniform_norm_toLp_integrable hab k
  have hnorm_le : ∀ k, (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ ∂μ) ≤ (3 / 2 : ℝ) := fun k ↦ by
    rw [uniform_norm_toLp_integral_of_nonneg hab zero_le_one k]
    norm_num
  have hind_tail : IndepFun (returnApprox P A_K (1 / 2) 1 w 0)
      (returnTail P A_K (1 / 2) 1 w 0) μ := by
    have hdisj : Disjoint ({0} : Set ℕ) (Set.Ici 1) :=
      Set.disjoint_singleton_left.mpr (by simp)
    have hset := hindep.indepFun_set ({0} : Set ℕ) (Set.Ici 1) hdisj hw_meas
    set φ₀ : (({0} : Set ℕ) → Fin 1 → ℝ) → ℝ := fun f ↦ (5 / 8 : ℝ) * (f ⟨0, rfl⟩ 0) ^ 2
    set φ₁ : (Set.Ici (1 : ℕ) → Fin 1 → ℝ) → ℝ := fun g ↦
      ∑' t : ℕ, (1 / 2 : ℝ) * quadNoiseTerm P (1 / 2) (fun k ↦ g ⟨k + 1, Nat.le_add_left 1 k⟩) t
    have hφ₀ : Measurable φ₀ :=
      measurable_const.mul
        (((measurable_pi_apply 0).comp
          (measurable_pi_apply (⟨0, rfl⟩ : ({0} : Set ℕ)))).pow_const 2)
    have hφ₁ : Measurable φ₁ := by
      refine Measurable.tsum fun t ↦ ?_
      have hcoord : Measurable (fun g : Set.Ici (1 : ℕ) → Fin 1 → ℝ ↦
          g ⟨t + 1, Nat.le_add_left 1 t⟩ 0) :=
        (measurable_pi_apply 0).comp
          (measurable_pi_apply (⟨t + 1, Nat.le_add_left 1 t⟩ : Set.Ici (1 : ℕ)))
      simp_rw [quadNoiseTerm_def, fin1_dotProduct, fin1_mulVec_apply]
      exact measurable_const.mul
        (measurable_const.mul (hcoord.mul (measurable_const.mul hcoord)))
    have h_approx_eq : returnApprox P A_K (1 / 2) 1 w 0 =
        φ₀ ∘ (fun ω (i : ({0} : Set ℕ)) ↦ w i ω) := by
      ext ω
      rw [Function.comp_apply, returnApprox_apply, hG1_path (fun k ↦ w k ω)]
    have h_tail_eq : returnTail P A_K (1 / 2) 1 w 0 =
        φ₁ ∘ (fun ω (i : Set.Ici (1 : ℕ)) ↦ w i ω) := by
      ext ω
      rw [Function.comp_apply, returnTail_apply, returnTailPath_def]
      have hlin0 : ∀ t : ℕ, linearStateTerm P A_K (1 / 2) (fun k ↦ w k ω) 0 (t + 1) = 0 :=
        fun t ↦ by simp [linearStateTerm_def]
      have hcross0 : ∀ t : ℕ, crossNoiseTerm P A_K (1 / 2) (fun k ↦ w k ω) (t + 1) = 0 := by
        intro t
        rw [crossNoiseTerm_def, crossNoiseInnerSum_def]
        have hinner0 : (∑ τ ∈ Finset.range (t + 1), (A_K ^ (t + 1 - τ)) *ᵥ w τ ω) = 0 := by
          refine Finset.sum_eq_zero fun τ hτ ↦ ?_
          have hpos : 0 < t + 1 - τ := Nat.sub_pos_of_lt (Finset.mem_range.mp hτ)
          rw [hAK, zero_pow hpos.ne', zero_mulVec]
        rw [hinner0, mulVec_zero, dotProduct_zero, mul_zero]
      simp_rw [hlin0, hcross0, tsum_zero, mul_zero, add_zero]
      refine tsum_congr fun t ↦ ?_
      simp only [quadNoiseTerm_def]
      rw [pow_succ' (1 / 2 : ℝ) (t + 1), mul_assoc]
    rw [h_approx_eq, h_tail_eq]
    exact hset.comp hφ₀ hφ₁
  have hLip : ∀ a b : ℝ,
      |returnApproxCDF P A_K (1 / 2) 1 w 0 μ a -
        returnApproxCDF P A_K (1 / 2) 1 w 0 μ b| ≤ (4 / 5 : ℝ) * |a - b| := by
    have hcdf_eq : ∀ z : ℝ,
        returnApproxCDF P A_K (1 / 2) 1 w 0 μ z =
          Real.sqrt (8 * max (5 / 8 : ℝ) (min (5 / 2 : ℝ) z) / 5) - 1 := by
      intro z
      rw [returnApproxCDF_apply P A_K (1 / 2) 1 0 μ hw_meas z]
      have hset : {ω : ℕ → Fin 1 → ℝ | returnApprox P A_K (1 / 2) 1 w 0 ω ≤ z} =
          (fun ω ↦ w 0 ω 0) ⁻¹' {u : ℝ | (5 / 8 : ℝ) * u ^ 2 ≤ z} := by
        ext ω
        rw [Set.mem_ofPred_eq, returnApprox_apply, hG1_path (fun k ↦ w k ω)]
        rfl
      have hmeas0 : Measurable (fun ω : ℕ → Fin 1 → ℝ ↦ w 0 ω 0) :=
        (measurable_pi_apply 0).comp (hw_meas 0)
      have hs_meas : MeasurableSet {u : ℝ | (5 / 8 : ℝ) * u ^ 2 ≤ z} :=
        measurableSet_le (measurable_const.mul (measurable_id.pow_const 2)) measurable_const
      rw [hset, ← map_measureReal_apply hmeas0 hs_meas, (hw0_law 0).map_eq,
        measureReal_def, TauCeti.Probability.uniformMeasure_apply]
      set c : ℝ := max (5 / 8 : ℝ) (min (5 / 2 : ℝ) z)
      set r : ℝ := Real.sqrt (8 * c / 5)
      have hc_mem : c ∈ Set.Icc (5 / 8 : ℝ) (5 / 2) :=
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith [hc_mem.1])
      have hr_sq : r ^ 2 = 8 * c / 5 := Real.sq_sqrt (by linarith [hc_mem.1])
      have hr_ge : 1 ≤ r := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [hc_mem.1])
      have hr_le : r ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith [hc_mem.2])
      have hinter : {u : ℝ | (5 / 8 : ℝ) * u ^ 2 ≤ z} ∩ Set.Ioc (1 : ℝ) 2 = Set.Ioc 1 r := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
        constructor
        · rintro ⟨hu, hu1, hu2⟩
          refine ⟨hu1, ?_⟩
          have hc_eq : c = z ∨ c = 5 / 2 := by
            rcases le_total z (5 / 8) with hz1 | hz1
            · exfalso
              have hu_gt : 1 < u ^ 2 := by nlinarith
              linarith
            · rcases le_total (5 / 2) z with hz2 | hz2
              · right; dsimp [c]; rw [min_eq_left hz2, max_eq_right (by norm_num)]
              · left; dsimp [c]; rw [min_eq_right hz2, max_eq_right hz1]
          rcases hc_eq with hcz | hcz
          · have hu_sq : u ^ 2 ≤ r ^ 2 := by rw [hr_sq, hcz]; linarith
            have habs : |u| ≤ |r| := sq_le_sq.mp hu_sq
            rw [abs_of_pos hr_pos] at habs
            exact (le_abs_self u).trans habs
          · have hr2 : r = 2 := by
              rw [← sq_eq_sq₀ hr_pos.le (by norm_num : (0 : ℝ) ≤ 2), hr_sq, hcz]; norm_num
            rw [hr2]
            exact hu2
        · rintro ⟨hu1, hur⟩
          have hz_ge : c ≤ z := by
            rcases le_total z (5 / 8) with hz1 | hz1
            · have hc1 : c = 5 / 8 := by dsimp [c]; rw [min_eq_right (by linarith), max_eq_left hz1]
              exfalso; linarith [show r = 1 by
                rw [← sq_eq_sq₀ hr_pos.le zero_le_one, hr_sq, hc1]; norm_num]
            · rcases le_total (5 / 2) z with hz2 | hz2
              · exact max_le (by linarith) (min_le_right _ _)
              · exact max_le hz1 (min_le_right _ _)
          have hu_sq : u ^ 2 ≤ r ^ 2 := by nlinarith [hu1, hur]
          rw [hr_sq] at hu_sq
          exact ⟨by linarith, hu1, hur.trans hr_le⟩
      rw [hinter, Real.volume_Ioc, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one,
        inv_one, one_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hr_ge)]
    intro a b
    rw [hcdf_eq a, hcdf_eq b, sub_sub_sub_cancel_right]
    set ca : ℝ := max (5 / 8 : ℝ) (min (5 / 2 : ℝ) a)
    set cb : ℝ := max (5 / 8 : ℝ) (min (5 / 2 : ℝ) b)
    set ra : ℝ := Real.sqrt (8 * ca / 5)
    set rb : ℝ := Real.sqrt (8 * cb / 5)
    have hca : 5 / 8 ≤ ca := le_max_left _ _
    have hcb : 5 / 8 ≤ cb := le_max_left _ _
    have hra : 1 ≤ ra := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hrb : 1 ≤ rb := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hsum_pos : 2 ≤ ra + rb := by linarith
    have hsq_diff : ra ^ 2 - rb ^ 2 = (8 / 5 : ℝ) * (ca - cb) := by
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      ring
    have hmul_diff : (ra - rb) * (ra + rb) = (8 / 5 : ℝ) * (ca - cb) := by
      linarith [hsq_diff]
    have habs_r : |ra - rb| ≤ (4 / 5 : ℝ) * |ca - cb| := by
      have h1 : |ra - rb| * (ra + rb) = (8 / 5 : ℝ) * |ca - cb| := by
        rw [← abs_of_pos (by linarith : 0 < ra + rb), ← abs_mul, hmul_diff, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 8 / 5)]
      have h2 : 2 * |ra - rb| ≤ |ra - rb| * (ra + rb) := by
        rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left hsum_pos (abs_nonneg _)
      linarith
    have hclamp : |ca - cb| ≤ |a - b| := by
      have hmin : |min (5 / 2 : ℝ) a - min (5 / 2 : ℝ) b| ≤ |a - b| := by
        rw [abs_sub_le_iff]
        rcases le_total (5 / 2 : ℝ) a with ha | ha <;>
          rcases le_total (5 / 2 : ℝ) b with hb | hb
        · simp [min_eq_left ha, min_eq_left hb, abs_nonneg]
        · simp only [min_eq_left ha, min_eq_right hb]
          exact ⟨by linarith [le_abs_self (a - b)], by linarith [abs_nonneg (a - b)]⟩
        · simp only [min_eq_right ha, min_eq_left hb]
          exact ⟨by linarith [abs_nonneg (a - b)], by linarith [neg_le_abs (a - b)]⟩
        · simp only [min_eq_right ha, min_eq_right hb]
          exact ⟨le_abs_self (a - b), by linarith [neg_le_abs (a - b)]⟩
      dsimp [ca, cb]
      rw [max_comm (5 / 8 : ℝ), max_comm (5 / 8 : ℝ)]
      exact (abs_max_sub_max_le_abs _ _ (5 / 8 : ℝ)).trans hmin
    exact habs_r.trans (mul_le_mul_of_nonneg_left hclamp (by norm_num))
  exact ⟨ℕ → Fin 1 → ℝ, inferInstance, μ, hμ_prob, D,
    A, 1, 1, 1, K, P, 1 / 2, 0, 2, 3 / 2, 4 / 5, w, 0, 1,
    Matrix.PosDef.one, Matrix.PosDef.one, hP_posDef, hP_symm,
    by norm_num, by norm_num, hLyap, hAK,
    by rw [hAK_norm], by norm_num, by norm_num, by norm_num, Nat.zero_lt_one,
    hw_law, hw0_law, hw_pdf, hpdf_le, hw_meas, hindep,
    fun k ↦ (hsq k).1, hsq_pos, hsq_le, hnorm_int, hnorm_le, hind_tail, hLip,
    theorem2_iSup_cdf_approx_bound_of_indepFun P A_K 0
      (by norm_num) (by norm_num) (by rw [hAK_norm]) (by norm_num)
      (by norm_num) (by norm_num) hw_meas hindep
      (fun k ↦ (hsq k).1) hsq_le hnorm_int hnorm_le 1 hind_tail hLip⟩

end NonVacuity

/-! ### 5. Counterexample to Missing $B^\top$ Factor in `2_Proble.tex` Line 33 -/

section OptimalGainCounterexample

/-- **Counterexample to the literal optimal feedback gain formula in `2_Proble.tex` line 33**:
`2_Proble.tex` line 33 writes $K^* = -\gamma (R + \gamma B^\top P B)^{-1} P A$, omitting the
$B^\top$ factor required for matrix dimension compatibility when $p \ne n$ and for numerical
equality even when $p = n$. On the $1 \times 1$ LQR system $A = 1$, $B = 2$, $Q = 5/6 > 0$,
$R = 1 > 0$, $\gamma = 1/2 \in (0, 1)$, and $P = 1 > 0$:
1. $P$ solves the discounted algebraic Riccati equation `P = discountedRiccatiRHS A B Q R γ P`;
2. the conformable gain `K_star := discountedOptimalGain A B R γ P` equals $-1/3$, yields
   Schur-stable closed-loop matrix `A + B * K_star = 1/3`, and solves the discounted Lyapunov
   equation;
3. the literal `2_Proble.tex:33` formula `K_lit := (-γ) • ((R + γ • (Bᵀ * P * B))⁻¹ * (P * A))`
   evaluates to $-1/6 \ne -1/3$ and fails the Riccati/Lyapunov identity (`13/12 ≠ 1`). -/
theorem literalOptimalGain_2_Proble_ne_discountedOptimalGain :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(2 : ℝ)]]
    let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(5 / 6 : ℝ)]]
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let γ : ℝ := 1 / 2
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K_lit : Matrix (Fin 1) (Fin 1) ℝ :=
      (-γ) • ((discountedControlHessian B R γ P)⁻¹ * (P * A))
    let K_star : Matrix (Fin 1) (Fin 1) ℝ := discountedOptimalGain A B R γ P
    Q.PosDef ∧ R.PosDef ∧ P.PosDef ∧ P.IsSymm ∧ 0 < γ ∧ γ < 1 ∧
      P = discountedRiccatiRHS A B Q R γ P ∧
      IsDiscountedLyapunovSol (closedLoopCostMatrix Q R K_star)
        (closedLoopMatrix A B K_star) γ P ∧
      (closedLoopMatrix A B K_star).IsSchurStable ∧
      K_lit ≠ K_star ∧
      closedLoopCostMatrix Q R K_lit +
        γ • ((closedLoopMatrix A B K_lit)ᵀ * P * closedLoopMatrix A B K_lit) ≠
        discountedRiccatiRHS A B Q R γ P := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 1) ℝ := 1
  set B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(2 : ℝ)]]
  set Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(5 / 6 : ℝ)]]
  set R : Matrix (Fin 1) (Fin 1) ℝ := 1
  set γ : ℝ := 1 / 2
  set P : Matrix (Fin 1) (Fin 1) ℝ := 1
  set K_lit : Matrix (Fin 1) (Fin 1) ℝ :=
    (-γ) • ((discountedControlHessian B R γ P)⁻¹ * (P * A))
  set K_star : Matrix (Fin 1) (Fin 1) ℝ := discountedOptimalGain A B R γ P
  have hQ : Q.PosDef := fin1_posDef_of_pos (by norm_num)
  have hBT : Bᵀ = B := by
    ext i j; fin_cases i; fin_cases j; rfl
  have hH_inv : (discountedControlHessian B R γ P)⁻¹ = Matrix.of ![![(1 / 3 : ℝ)]] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j
    simp [discountedControlHessian_def, B, R, γ, P, Matrix.mul_apply]
    norm_num
  have hK_star_eq : K_star = Matrix.of ![![(-1 / 3 : ℝ)]] := by
    dsimp [K_star]
    rw [discountedOptimalGain_def, hH_inv, hBT]
    ext i j; fin_cases i; fin_cases j
    simp [A, B, γ, P]
    norm_num
  have hK_lit_eq : K_lit = Matrix.of ![![(-1 / 6 : ℝ)]] := by
    dsimp [K_lit]
    rw [hH_inv]
    ext i j; fin_cases i; fin_cases j
    simp [A, γ, P]
    norm_num
  have hRiccati : P = discountedRiccatiRHS A B Q R γ P := by
    rw [discountedRiccatiRHS_def, hH_inv, hBT]
    ext i j; fin_cases i; fin_cases j
    simp [A, B, Q, γ, P]
    norm_num
  have hAK_star : closedLoopMatrix A B K_star = (1 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [closedLoopMatrix_def, hK_star_eq]
    ext i j; fin_cases i; fin_cases j
    simp [A, B]
    norm_num
  have hAK_stable : (closedLoopMatrix A B K_star).IsSchurStable := by
    rw [hAK_star]
    exact Matrix.isSchurStable_smul_one (by norm_num : |(1 / 3 : ℝ)| < 1)
  have hLyap : IsDiscountedLyapunovSol (closedLoopCostMatrix Q R K_star)
      (closedLoopMatrix A B K_star) γ P := by
    have hLyap_eq := hRiccati
    rw [← discountedLyapunov_optimalGain_eq_discountedRiccatiRHS A B Q γ
      Matrix.transpose_one Matrix.transpose_one
      ((posDef_discountedControlHessian B Matrix.PosDef.one (by norm_num)
        Matrix.PosDef.one.posSemidef).isUnit)] at hLyap_eq
    exact isDiscountedLyapunovSol_iff.mpr hLyap_eq
  have hK_ne : K_lit ≠ K_star := by
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) heq
    rw [hK_lit_eq, hK_star_eq] at h00
    simp at h00
    norm_num at h00
  have hfail : closedLoopCostMatrix Q R K_lit +
      γ • ((closedLoopMatrix A B K_lit)ᵀ * P * closedLoopMatrix A B K_lit) ≠
      discountedRiccatiRHS A B Q R γ P := by
    intro heq
    rw [← hRiccati] at heq
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) heq
    rw [closedLoopCostMatrix_def, closedLoopMatrix_def, hK_lit_eq] at h00
    simp [A, B, Q, R, γ, P, Matrix.mul_apply] at h00
    norm_num at h00
  exact ⟨hQ, Matrix.PosDef.one, Matrix.PosDef.one, Matrix.transpose_one,
    by norm_num, by norm_num, hRiccati, hLyap, hAK_stable, hK_ne, hfail⟩

end OptimalGainCounterexample

end Papers.arxiv_2303_13657
