module
/- Source paper attribution (adapted work):
   Title: Sliding Mode Observer for Set-valued Lur'e Systems and Chattering Removing
   Authors: Samir Adly, Ba Khiet Le — arXiv:2303.18052 (v2), https://arxiv.org/abs/2303.18052
   Copyright © 2023 Samir Adly, Ba Khiet Le. Licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   Legal code & disclaimer of warranties (Sec. 5):
   https://creativecommons.org/licenses/by/4.0/legalcode — provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Neither the authors nor licensors endorse this adaptation. -/

public import Papers.arxiv_2303_18052.ConstantGainObserver
public import Papers.arxiv_2303_18052.FullOrderExistence
public import Papers.arxiv_2303_18052.ReducedOrderObserver

import Papers.arxiv_2303_18052.FullOrderObserver

/-!
# Three-Dimensional Set-Valued Lur'e System Benchmarks (Examples 2 and 3)

Complete formalization of Section 6, Examples 2 and 3 of Samir Adly and Ba Khiet Le, *Sliding Mode
Observer for Set-valued Lur'e Systems and Chattering Removing* (`arXiv:2303.18052v2`):

1. **Concrete plant, passivity, and observer data**
   (`example2A`, `example3A`, `example2B`, `example2C`, `example2F`, `example2F1`, `example2F2`,
   `example2Feedback`, `example2Theta`, `example3Theta`, `example2Control`, `example2Q`,
   `example2P`, `example2L`, `example2K`, `example2H`, `example2X0`, `example2XTilde0`,
   `example3XTilde0`): three-dimensional state-space matrices for Examples 2 and 3, scalar
   set-valued relay-plus-linear feedback $\mathcal{F}(x) = 2x + 5\,\mathrm{Sign}(x)$, perturbation
   and control inputs, well-posedness passivity matrix $Q = \mathrm{diag}(5/2, 1, 1)$, and observer
   gains.
2. **Set-valued feedback regularity, maximal monotonicity, and unboundedness**
   (`mem_example2Feedback_iff`, `isLureFeedbackAssump1_example2Feedback`,
   `isMaximalMonotone_example2Feedback`, `norm_mem_example2Feedback_le`,
   `not_exists_uniform_bound_example2Feedback`): representation of $\mathcal{F}$ as
   $2I + 5\,\mathrm{Sign}$, verification of Assumption 1 and maximal monotonicity, affine growth
   $\|w\| \le 5 + 2\|z\|$, and absence of a uniform global bound.
3. **Shared Lipschitz, passivity, and full-row-rank properties**
   (`isLureLipschitzAssump2_example2F1`, `nine_tenths_le_of_isLureLipschitzAssump2_example2F1`,
   `isLureUncertaintyAssump3_example2Theta`, `isLureUncertaintyAssump3_example3Theta`,
   `hasFullRowRank_example2F`, `not_range_example2B_subset`, `norm_example2H_le_three`,
   `posDef_example2Q`, `transpose_example2B_mul_example2Q_eq_example2C`): sharp state-Lipschitz
   bound $L_1 = 9/10$ and $L_2 = 3$, uniform uncertainty bounds $L_3 = 3$, uniform gain bound
   $L_4 = 3$, and $B^{\mathrm{T}} Q = C$ for Theorem 3(iii) uniqueness.
4. **Example 2 (full-order, constant-gain, and reduced-order feasibility)**
   (`isLureObserverLMIAssump4_example2`, `isLureObserverLMIAssump4With_example2_reduced`,
   `exists_unique_example2_plant_and_observers_exp_converge`,
   `isLureReducedObserverAssump4Prime_example2`): verification of Assumptions 1–4 at
   $\gamma = 9.9$, $\varepsilon = 0.2$ with $P = I_3$, $L = (0, 14, 0)^{\mathrm{T}}$, $K = 3$,
   global existence and uniqueness of plant and full-order observer trajectories (Theorem 3),
   exponential convergence of both Eqs. (9) and (15) with bound $\sqrt{728}\,e^{-t/10}$, and
   reduced-order Assumption 4'' verification.
5. **Example 3 (full-order LMI infeasibility vs. constant-gain and reduced-order feasibility)**
   (`not_exists_lmiAssump4With_example3_of_eleven_tenths_le`, `not_exists_lmiAssump4_example3`,
   `isLureObserverLMIAssump4With_example3`, `exists_example3_plant_and_observer_exp_converges`,
   `isLureReducedObserverAssump4Prime_example3`): proof that no $(\varepsilon, P, L, K, h)$
   satisfies Assumption 4 for `example3A` at any $\gamma \ge 11/10$ (in particular $\gamma = 9.9$),
   verification of Assumption 4' at $\gamma' = 9/10$ and $\varepsilon = 1/5$, global existence and
   plant uniqueness with constant-gain observer bound $\sqrt{994}\,e^{-t/10}$ ($\beta = 10$), and
   verification of reduced-order Assumption 4'' with $K = 0$, $Q = I_2$, $\varepsilon = 1/5$
   (Eq. (26), Theorem 6).

## Main declarations

- System and observer definitions (`Papers.arxiv_2303_18052` namespace): `example2A`, `example3A`,
  `example2B`, `example2C`, `example2F`, `example2F1`, `example2F2`, `example2Feedback`,
  `example2Theta`, `example3Theta`, `example2Control`, `example2Q`, `example2P`, `example2L`,
  `example2K`, `example2H`, `example2X0`, `example2XTilde0`, `example3XTilde0`.
- Feedback operator properties: `mem_example2Feedback_iff`,
  `isLureFeedbackAssump1_example2Feedback`, `isMaximalMonotone_example2Feedback`,
  `norm_mem_example2Feedback_le`, `not_exists_uniform_bound_example2Feedback`.
- Shared regularity and passivity: `isLureLipschitzAssump2_example2F1`,
  `nine_tenths_le_of_isLureLipschitzAssump2_example2F1`, `isLureUncertaintyAssump3_example2Theta`,
  `isLureUncertaintyAssump3_example3Theta`, `hasFullRowRank_example2F`,
  `not_range_example2B_subset`, `norm_example2H_le_three`, `posDef_example2Q`,
  `transpose_example2B_mul_example2Q_eq_example2C`.
- Example 2: `isLureObserverLMIAssump4_example2`, `isLureObserverLMIAssump4With_example2_reduced`,
  `exists_unique_example2_plant_and_observers_exp_converge`,
  `isLureReducedObserverAssump4Prime_example2`.
- Example 3: `not_exists_lmiAssump4With_example3_of_eleven_tenths_le`,
  `not_exists_lmiAssump4_example3`, `isLureObserverLMIAssump4With_example3`,
  `exists_example3_plant_and_observer_exp_converges`,
  `isLureReducedObserverAssump4Prime_example3`.

## Source correspondence

- `arXiv:2303.18052v2` (`Adly_Le_R1.tex`, Section 6):
  - Example 2 (lines 853–918) and line 1012: `example2A`, `example2B`, `example2C`, `example2F`,
    `example2F1`, `example2F2`, `example2Feedback`, `example2Theta`, `example2Control`,
    `example2Q`, `example2P`, `example2L`, `example2K`, `example2H`, `example2X0`,
    `example2XTilde0`, `isLureObserverLMIAssump4_example2`,
    `exists_unique_example2_plant_and_observers_exp_converge`,
    `isLureReducedObserverAssump4Prime_example2`.
  - Example 3 (lines 920–1013) and Eq. (26) (lines 989–1010): `example3A`, `example3Theta`,
    `example3XTilde0`, `not_exists_lmiAssump4With_example3_of_eleven_tenths_le`,
    `not_exists_lmiAssump4_example3`, `isLureObserverLMIAssump4With_example3`,
    `exists_example3_plant_and_observer_exp_converges`,
    `isLureReducedObserverAssump4Prime_example3`.
-/

public section

open Filter Metric Set ODE
open scoped Matrix MatrixOrder InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2303_18052

/-! ### 1. Concrete Three-Dimensional Lur'e System and Observer Definitions -/

section ExampleDefinitions

/-- Linear state matrix $A \in \mathbb{R}^{3 \times 3}$ for Example 2 (`Adly_Le_R1.tex:856-860`),
with entries $A_{11} = -11$, $A_{12} = 5$, $A_{21} = 9$, $A_{22} = -10$, $A_{33} = -11$. -/
noncomputable def example2A : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-11, 5, 0], ![9, -10, 0], ![0, 0, -11]]

/-- Definitional unfolding of `example2A`. -/
theorem example2A_def :
    example2A = Matrix.of ![![-11, 5, 0], ![9, -10, 0], ![0, 0, -11]] := by rfl

/-- Linear state matrix $A \in \mathbb{R}^{3 \times 3}$ for Example 3 (`Adly_Le_R1.tex:925-929`),
with entries $A_{11} = -1.1$, $A_{12} = 5$, $A_{21} = 9$, $A_{22} = -1$, $A_{33} = -1.1$. -/
noncomputable def example3A : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-(11 / 10), 5, 0], ![9, -1, 0], ![0, 0, -(11 / 10)]]

/-- Definitional unfolding of `example3A`. -/
theorem example3A_def :
    example3A = Matrix.of ![![-(11 / 10), 5, 0], ![9, -1, 0], ![0, 0, -(11 / 10)]] := by rfl

/-- Feedback input matrix $B = (2, -3, 4)^{\mathrm{T}} \in \mathbb{R}^{3 \times 1}$ shared by
Examples 2 and 3. -/
noncomputable def example2B : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![2], ![-3], ![4]]

/-- Definitional unfolding of `example2B`. -/
theorem example2B_def : example2B = Matrix.of ![![2], ![-3], ![4]] := by rfl

/-- Feedback output matrix $C = (5, -3, 4) \in \mathbb{R}^{1 \times 3}$ shared by Examples 2 and 3.
-/
noncomputable def example2C : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![5, -3, 4]]

/-- Definitional unfolding of `example2C`. -/
theorem example2C_def : example2C = Matrix.of ![![5, -3, 4]] := by rfl

/-- Measurable linear output matrix $F = (1, 0, 0) \in \mathbb{R}^{1 \times 3}$ shared by
Examples 2 and 3. -/
noncomputable def example2F : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 0, 0]]

/-- Definitional unfolding of `example2F`. -/
theorem example2F_def : example2F = Matrix.of ![![1, 0, 0]] := by rfl

/-- Smooth state-and-control nonlinearity
$(x, u) \mapsto (3 u_1 + 0.8 \sin x_2,\; 2 u_1 + 0.9 \cos x_1,\; -u_1 + 0.8 \sin x_3)^{\mathrm{T}}$
shared by Examples 2 and 3 with sharp state-Lipschitz constant $L_1 = 9/10$. -/
noncomputable def example2F1 :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3) :=
  fun x u ↦ WithLp.toLp 2
    ![3 * u 0 + (4 / 5) * Real.sin (x 1),
      2 * u 0 + (9 / 10) * Real.cos (x 0),
      -u 0 + (4 / 5) * Real.sin (x 2)]

/-- Definitional unfolding of `example2F1`. -/
theorem example2F1_def :
    example2F1 = fun x u ↦ WithLp.toLp 2
      ![3 * u 0 + (4 / 5) * Real.sin (x 1),
        2 * u 0 + (9 / 10) * Real.cos (x 0),
        -u 0 + (4 / 5) * Real.sin (x 2)] := by rfl

@[simp, grind =]
theorem example2F1_apply (x : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 1)) :
    example2F1 x u = WithLp.toLp 2
      ![3 * u 0 + (4 / 5) * Real.sin (x 1),
        2 * u 0 + (9 / 10) * Real.cos (x 0),
        -u 0 + (4 / 5) * Real.sin (x 2)] := by rfl

/-- Uncertainty input matrix map $(x, u) \mapsto (3 \sin x_2, 0, 0)^{\mathrm{T}} \in
\mathbb{R}^{3 \times 1}$ shared by Examples 2 and 3. -/
noncomputable def example2F2 :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 3) (Fin 1) ℝ :=
  fun x _ ↦ Matrix.of ![![3 * Real.sin (x 1)], ![0], ![0]]

/-- Definitional unfolding of `example2F2`. -/
theorem example2F2_def :
    example2F2 = fun x _ ↦ Matrix.of ![![3 * Real.sin (x 1)], ![0], ![0]] := by rfl

@[simp, grind =]
theorem example2F2_apply (x : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 1)) :
    example2F2 x u = Matrix.of ![![3 * Real.sin (x 1)], ![0], ![0]] := by rfl

/-- Set-valued relay-plus-linear feedback operator on `EuclideanSpace ℝ (Fin 1)` taking value
$[-5, 5]$ at $x_1 = 0$ and $\{\mathrm{sign}(x_1)(2|x_1| + 5)\}$ for $x_1 \neq 0$. -/
noncomputable def example2Feedback (x : EuclideanSpace ℝ (Fin 1)) :
    Set (EuclideanSpace ℝ (Fin 1)) := by
  classical
  exact if x 0 = 0 then {w | |w 0| ≤ 5}
    else {WithLp.toLp 2 ![scalarSgn (x 0) * (2 * |x 0| + 5)]}

/-- Definitional unfolding of `example2Feedback`. -/
theorem example2Feedback_def (x : EuclideanSpace ℝ (Fin 1)) :
    example2Feedback x = by
      classical
      exact if x 0 = 0 then {w | |w 0| ≤ 5}
        else {WithLp.toLp 2 ![scalarSgn (x 0) * (2 * |x 0| + 5)]} := by rfl

@[simp]
theorem example2Feedback_zero :
    example2Feedback 0 = {w : EuclideanSpace ℝ (Fin 1) | |w 0| ≤ 5} := by
  classical simp [example2Feedback_def]

/-- Evaluation of `example2Feedback` when $x_1 \neq 0$. -/
theorem example2Feedback_of_ne_zero {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ≠ 0) :
    example2Feedback x = {WithLp.toLp 2 ![scalarSgn (x 0) * (2 * |x 0| + 5)]} := by
  classical rw [example2Feedback_def, ite_eq_right hx]

/-- Constant unknown parameter $\theta(t) = 3$ for Example 2 (`Adly_Le_R1.tex:882`). -/
noncomputable def example2Theta :
    ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun _ _ _ ↦ WithLp.toLp 2 ![3]

/-- Definitional unfolding of `example2Theta`. -/
theorem example2Theta_def : example2Theta = fun _ _ _ ↦ WithLp.toLp 2 ![3] := by rfl

@[simp, grind =]
theorem example2Theta_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 1)) :
    example2Theta t x u = WithLp.toLp 2 ![3] := by rfl

/-- Bounded sinusoidal unknown disturbance $\theta(t) = 3 \sin t$ for Example 3
(`Adly_Le_R1.tex:930`). -/
noncomputable def example3Theta :
    ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun t _ _ ↦ WithLp.toLp 2 ![3 * Real.sin t]

/-- Definitional unfolding of `example3Theta`. -/
theorem example3Theta_def : example3Theta = fun t _ _ ↦ WithLp.toLp 2 ![3 * Real.sin t] := by rfl

@[simp, grind =]
theorem example3Theta_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 1)) :
    example3Theta t x u = WithLp.toLp 2 ![3 * Real.sin t] := by rfl

/-- Smooth sinusoidal control input $u(t) = 8 \cos t$ shared by Examples 2 and 3. -/
noncomputable def example2Control : ℝ → EuclideanSpace ℝ (Fin 1) :=
  fun t ↦ WithLp.toLp 2 ![8 * Real.cos t]

/-- Definitional unfolding of `example2Control`. -/
theorem example2Control_def : example2Control = fun t ↦ WithLp.toLp 2 ![8 * Real.cos t] := by rfl

@[simp, grind =]
theorem example2Control_apply (t : ℝ) :
    example2Control t = WithLp.toLp 2 ![8 * Real.cos t] := by rfl

/-- Symmetric positive-definite passivity matrix $Q = \mathrm{diag}(5/2, 1, 1)$ satisfying
$B^{\mathrm{T}} Q = C$ for Theorem 3(iii) uniqueness (`Adly_Le_R1.tex:891-898`). -/
noncomputable def example2Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![5 / 2, 1, 1]

/-- Definitional unfolding of `example2Q`. -/
theorem example2Q_def : example2Q = Matrix.diagonal ![5 / 2, 1, 1] := by rfl

/-- Symmetric positive-definite Lyapunov matrix $P = I_3 \in \mathbb{R}^{3 \times 3}$ shared by
Examples 2 and 3. -/
noncomputable def example2P : Matrix (Fin 3) (Fin 3) ℝ := 1

/-- Definitional unfolding of `example2P`. -/
theorem example2P_def : example2P = 1 := by rfl

/-- Linear output-injection gain matrix $L = (0, 14, 0)^{\mathrm{T}} \in \mathbb{R}^{3 \times 1}$
shared by Examples 2 and 3. -/
noncomputable def example2L : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![0], ![14], ![0]]

/-- Definitional unfolding of `example2L`. -/
theorem example2L_def : example2L = Matrix.of ![![0], ![14], ![0]] := by rfl

/-- Passivity output-injection gain matrix $K = (3) \in \mathbb{R}^{1 \times 1}$ satisfying
$B^{\mathrm{T}} P = C - K F$. -/
noncomputable def example2K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![3]]

/-- Definitional unfolding of `example2K`. -/
theorem example2K_def : example2K = Matrix.of ![![3]] := by rfl

/-- Uncertainty matching matrix map $h(x, u) = (3 \sin x_2) \in \mathbb{R}^{1 \times 1}$ satisfying
$f_2(x, u)^{\mathrm{T}} P = h(x, u) F$. -/
noncomputable def example2H :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ :=
  fun x _ ↦ Matrix.of ![![3 * Real.sin (x 1)]]

/-- Definitional unfolding of `example2H`. -/
theorem example2H_def : example2H = fun x _ ↦ Matrix.of ![![3 * Real.sin (x 1)]] := by rfl

@[simp, grind =]
theorem example2H_apply (x : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 1)) :
    example2H x u = Matrix.of ![![3 * Real.sin (x 1)]] := by rfl

/-- Plant initial state $x_0 = (3, 2, 1)^{\mathrm{T}}$ shared by Examples 2 and 3. -/
noncomputable def example2X0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 2, 1]

/-- Definitional unfolding of `example2X0`. -/
theorem example2X0_def : example2X0 = WithLp.toLp 2 ![3, 2, 1] := by rfl

/-- Observer initial state $\tilde{x}_0 = (15, -20, 11)^{\mathrm{T}}$ for Example 2
(`Adly_Le_R1.tex:911`). -/
noncomputable def example2XTilde0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![15, -20, 11]

/-- Definitional unfolding of `example2XTilde0`. -/
theorem example2XTilde0_def : example2XTilde0 = WithLp.toLp 2 ![15, -20, 11] := by rfl

/-- Observer initial state $\tilde{x}_0 = (15, 27, 16)^{\mathrm{T}}$ for Example 3
(`Adly_Le_R1.tex:979`). -/
noncomputable def example3XTilde0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![15, 27, 16]

/-- Definitional unfolding of `example3XTilde0`. -/
theorem example3XTilde0_def : example3XTilde0 = WithLp.toLp 2 ![15, 27, 16] := by rfl

end ExampleDefinitions

/-! ### 2. Set-Valued Feedback Operator Properties -/

section FeedbackProperties

private lemma fin1_ext {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) : x = y := by
  apply WithLp.ofLp_injective; ext i; fin_cases i; exact h

private lemma fin1_norm (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

/-- Decomposition of `example2Feedback` as the sum $2x + 5\,\mathrm{Sign}(x)$ in terms of the
isotropic unit-ball signum `ODE.unitBallSgn`. -/
theorem mem_example2Feedback_iff {x w : EuclideanSpace ℝ (Fin 1)} :
    w ∈ example2Feedback x ↔ ∃ η ∈ unitBallSgn x, w = (2 : ℝ) • x + (5 : ℝ) • η := by
  classical
  by_cases hx0 : x 0 = 0
  · have hx : x = 0 := fin1_ext hx0
    subst hx
    rw [example2Feedback_zero, unitBallSgn_zero]
    simp only [Set.mem_ofPred_eq, smul_zero, zero_add, mem_closedBall, dist_zero_right]
    refine ⟨fun hw ↦ ⟨(5⁻¹ : ℝ) • w, ?_, by rw [smul_inv_smul₀ (by norm_num : (5 : ℝ) ≠ 0)]⟩,
      fun ⟨η, hη, hw⟩ ↦ ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 5⁻¹), fin1_norm]
      linarith
    · subst hw
      rw [fin1_norm] at hη
      change |5 * η 0| ≤ 5
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]
      linarith
  · have hx : x ≠ 0 := fun h ↦ hx0 (by simp [h])
    rw [example2Feedback_of_ne_zero hx0, unitBallSgn_of_ne_zero hx, mem_singleton_iff]
    simp only [mem_singleton_iff, exists_eq_left]
    have htarget : WithLp.toLp 2 ![scalarSgn (x 0) * (2 * |x 0| + 5)] =
        (2 : ℝ) • x + (5 : ℝ) • (‖x‖⁻¹ • x) := by
      apply fin1_ext
      rw [fin1_norm]
      change scalarSgn (x 0) * (2 * |x 0| + 5) = 2 * x 0 + 5 * (|x 0|⁻¹ * x 0)
      rcases lt_trichotomy (x 0) 0 with hlt | heq | hgt
      · rw [scalarSgn_of_neg hlt, abs_of_neg hlt]; field_simp [hx0]; ring
      · exact False.elim (hx0 heq)
      · rw [scalarSgn_of_pos hgt, abs_of_pos hgt]; field_simp [hx0]
    rw [htarget]

/-- Affine linear growth bound $\|w\| \le 5 + 2\|z\|$ for all $w \in \mathcal{F}(z)$. -/
theorem norm_mem_example2Feedback_le (z w : EuclideanSpace ℝ (Fin 1))
    (hw : w ∈ example2Feedback z) :
    ‖w‖ ≤ 5 + 2 * ‖z‖ := by
  obtain ⟨η, hη, rfl⟩ := mem_example2Feedback_iff.mp hw
  have hη1 : ‖η‖ ≤ 1 := norm_le_one_of_mem_unitBallSgn hη
  have htri := norm_add_le ((2 : ℝ) • z) ((5 : ℝ) • η)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)] at htri
  linarith

/-- The set-valued feedback operator `example2Feedback` is maximally monotone on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem isMaximalMonotone_example2Feedback :
    MonotoneOperator.IsMaximalMonotone example2Feedback := by
  let S : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  have h5 : MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.opSmul 5 (unitBallSgn (E := EuclideanSpace ℝ (Fin 1)))) :=
    isMaximalMonotone_unitBallSgn.opSmul (by norm_num)
  have hS : ∀ x : EuclideanSpace ℝ (Fin 1), 0 ≤ ⟪x, S x⟫_ℝ := fun x ↦ by
    simp only [S, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    positivity
  have hmax := h5.add_continuousLinearMap hS
  have heq : example2Feedback =
      MonotoneOperator.opAdd
        (MonotoneOperator.opSmul 5 (unitBallSgn (E := EuclideanSpace ℝ (Fin 1))))
        (MonotoneOperator.ofFun S) := by
    funext x; ext w
    rw [mem_example2Feedback_iff, MonotoneOperator.mem_opAdd_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨η, hη, rfl⟩
      exact ⟨(5 : ℝ) • η, MonotoneOperator.mem_opSmul_iff.mpr ⟨η, hη, rfl⟩,
        (2 : ℝ) • x, MonotoneOperator.mem_ofFun_iff.mpr rfl, add_comm _ _⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨η, hη, rfl⟩ := MonotoneOperator.mem_opSmul_iff.mp hu
      rw [MonotoneOperator.mem_ofFun_iff] at hv; subst hv
      exact ⟨η, hη, add_comm _ _⟩
  rwa [heq]

/-- The set-valued feedback operator `example2Feedback` satisfies `IsLureFeedbackAssump1`. -/
theorem isLureFeedbackAssump1_example2Feedback :
    IsLureFeedbackAssump1 example2Feedback := by
  rw [isLureFeedbackAssump1_iff_isSetMonotone_and_isMarchaudMap]
  refine ⟨isMaximalMonotone_example2Feedback.isSetMonotone, ?_⟩
  rw [isMarchaudMap_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨η, hη⟩ := nonempty_unitBallSgn x
    exact ⟨(2 : ℝ) • x + (5 : ℝ) • η, mem_example2Feedback_iff.mpr ⟨η, hη, rfl⟩⟩
  · intro x w₁ hw₁ w₂ hw₂ a b ha hb hab
    obtain ⟨η₁, hη₁, rfl⟩ := mem_example2Feedback_iff.mp hw₁
    obtain ⟨η₂, hη₂, rfl⟩ := mem_example2Feedback_iff.mp hw₂
    refine mem_example2Feedback_iff.mpr
      ⟨a • η₁ + b • η₂, convex_unitBallSgn x hη₁ hη₂ ha hb hab, ?_⟩
    have hx_ab : a • (2 : ℝ) • x + b • (2 : ℝ) • x = (2 : ℝ) • x := by
      rw [← add_smul, hab, one_smul]
    calc a • ((2 : ℝ) • x + (5 : ℝ) • η₁) + b • ((2 : ℝ) • x + (5 : ℝ) • η₂)
        = (a • (2 : ℝ) • x + b • (2 : ℝ) • x) +
            ((5 : ℝ) • (a • η₁) + (5 : ℝ) • (b • η₂)) := by
          simp only [smul_add]; rw [smul_comm a (5 : ℝ), smul_comm b (5 : ℝ)]; abel
      _ = (2 : ℝ) • x + (5 : ℝ) • (a • η₁ + b • η₂) := by rw [hx_ab, smul_add]
  · rw [hasClosedGraphSetValued_iff]
    let g : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
      fun p ↦ (p.1, (5⁻¹ : ℝ) • (p.2 - (2 : ℝ) • p.1))
    have hg_cont : Continuous g :=
      continuous_fst.prodMk
        ((continuous_snd.sub (continuous_fst.const_smul (2 : ℝ))).const_smul (5⁻¹ : ℝ))
    have hpre : {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
        p.2 ∈ example2Feedback p.1} =
        g ⁻¹' {q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
          q.2 ∈ unitBallSgn q.1} := by
      ext ⟨x, w⟩
      simp only [Set.mem_ofPred_eq, mem_preimage, g, mem_example2Feedback_iff]
      refine ⟨?_, fun hmem ↦ ⟨(5⁻¹ : ℝ) • (w - (2 : ℝ) • x), hmem,
        by rw [smul_inv_smul₀ (by norm_num : (5 : ℝ) ≠ 0), add_sub_cancel]⟩⟩
      rintro ⟨η, hη, rfl⟩
      rwa [add_sub_cancel_left, inv_smul_smul₀ (by norm_num : (5 : ℝ) ≠ 0)]
    rw [hpre]
    exact (hasClosedGraphSetValued_iff.mp hasClosedGraphSetValued_unitBallSgn).preimage hg_cont
  · rw [isLocallyBoundedSetValued_iff]
    intro z
    refine ⟨ball z 1, ball_mem_nhds z zero_lt_one, 5 + 2 * (‖z‖ + 1), fun y hy w hw ↦ ?_⟩
    have hyz : ‖y‖ ≤ ‖z‖ + 1 := by
      have hdist : ‖y - z‖ < 1 := mem_ball_iff_norm.mp hy
      linarith [norm_sub_norm_le y z]
    linarith [norm_mem_example2Feedback_le y w hw]

/-- No uniform constant $M \in \mathbb{R}$ bounds $\|w\|$ across all $z \in \mathbb{R}$ and
$w \in \mathcal{F}(z)$. -/
theorem not_exists_uniform_bound_example2Feedback :
    ¬ ∃ M : ℝ, ∀ z, ∀ w ∈ example2Feedback z, ‖w‖ ≤ M := by
  rintro ⟨M, hM⟩
  let c : ℝ := max 1 M
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  have hc_ge : M ≤ c := le_max_right 1 M
  let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![c]
  let η : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hη : η ∈ unitBallSgn z := by
    rw [mem_unitBallSgn_normed_iff]
    refine ⟨by rw [fin1_norm]; norm_num [η], ?_⟩
    apply fin1_ext; rw [fin1_norm]; change |c| * 1 = c
    rw [abs_of_pos hc_pos, mul_one]
  let w : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • z + (5 : ℝ) • η
  have hw_le : ‖w‖ ≤ M := hM z w (mem_example2Feedback_iff.mpr ⟨η, hη, rfl⟩)
  have hw_norm : ‖w‖ = 2 * c + 5 := by
    rw [fin1_norm]; change |2 * c + 5 * 1| = 2 * c + 5
    rw [mul_one, abs_of_pos (by positivity)]
  linarith

end FeedbackProperties

/-! ### 3. Shared Regularity, Passivity, and Output-Rank Properties -/

section SharedProperties

private lemma opNorm_col_fin1_le {n : ℕ} (M : Matrix (Fin n) (Fin 1) ℝ) :
    ‖euclideanCLM M‖ ≤ ‖(euclideanCLM M) (WithLp.toLp 2 ![1])‖ := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  refine ContinuousLinearMap.opNorm_le_bound (euclideanCLM M) (norm_nonneg _) fun v ↦ ?_
  have hv_eq : v = (v 0) • e₀ := by apply fin1_ext; change v 0 = v 0 * 1; ring
  exact (calc ‖(euclideanCLM M) v‖
      = ‖(euclideanCLM M) ((v 0) • e₀)‖ := by rw [← hv_eq]
    _ = ‖(v 0) • euclideanCLM M e₀‖ := by rw [map_smul]
    _ = |v 0| * ‖(euclideanCLM M) e₀‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = ‖(euclideanCLM M) e₀‖ * ‖v‖ := by rw [fin1_norm, mul_comm]).le

/-- The nonlinearity pair `(example2F1, example2F2)` satisfies `IsLureLipschitzAssump2` with
state-Lipschitz constants $L_1 = 9/10$ and $L_2 = 3$. -/
theorem isLureLipschitzAssump2_example2F1 :
    IsLureLipschitzAssump2 example2F1 example2F2 (9 / 10) 3 := by
  rw [isLureLipschitzAssump2_iff]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro x₁ x₂ u
    have hsin1 : (Real.sin (x₁ 1) - Real.sin (x₂ 1)) ^ 2 ≤ (x₁ 1 - x₂ 1) ^ 2 :=
      sq_le_sq.mpr (Real.abs_sin_sub_sin_le (x₁ 1) (x₂ 1))
    have hcos0 : (Real.cos (x₁ 0) - Real.cos (x₂ 0)) ^ 2 ≤ (x₁ 0 - x₂ 0) ^ 2 :=
      sq_le_sq.mpr (Real.abs_cos_sub_cos_le (x₁ 0) (x₂ 0))
    have hsin2 : (Real.sin (x₁ 2) - Real.sin (x₂ 2)) ^ 2 ≤ (x₁ 2 - x₂ 2) ^ 2 :=
      sq_le_sq.mpr (Real.abs_sin_sub_sin_le (x₁ 2) (x₂ 2))
    have hsq : ‖example2F1 x₁ u - example2F1 x₂ u‖ ^ 2 ≤ ((9 / 10) * ‖x₁ - x₂‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_three, Fin.sum_univ_three]
      have hc0 : (example2F1 x₁ u - example2F1 x₂ u) 0 =
          (4 / 5) * (Real.sin (x₁ 1) - Real.sin (x₂ 1)) := by
        change (3 * u 0 + (4 / 5) * Real.sin (x₁ 1)) -
            (3 * u 0 + (4 / 5) * Real.sin (x₂ 1)) = _; ring
      have hc1 : (example2F1 x₁ u - example2F1 x₂ u) 1 =
          (9 / 10) * (Real.cos (x₁ 0) - Real.cos (x₂ 0)) := by
        change (2 * u 0 + (9 / 10) * Real.cos (x₁ 0)) -
            (2 * u 0 + (9 / 10) * Real.cos (x₂ 0)) = _; ring
      have hc2 : (example2F1 x₁ u - example2F1 x₂ u) 2 =
          (4 / 5) * (Real.sin (x₁ 2) - Real.sin (x₂ 2)) := by
        change (-u 0 + (4 / 5) * Real.sin (x₁ 2)) -
            (-u 0 + (4 / 5) * Real.sin (x₂ 2)) = _; ring
      rw [hc0, hc1, hc2]
      simp only [Real.norm_eq_abs, sq_abs]
      change ((4 / 5) * (Real.sin (x₁ 1) - Real.sin (x₂ 1))) ^ 2 +
          ((9 / 10) * (Real.cos (x₁ 0) - Real.cos (x₂ 0))) ^ 2 +
          ((4 / 5) * (Real.sin (x₁ 2) - Real.sin (x₂ 2))) ^ 2 ≤
          (9 / 10) ^ 2 * ((x₁ 0 - x₂ 0) ^ 2 + (x₁ 1 - x₂ 1) ^ 2 + (x₁ 2 - x₂ 2) ^ 2)
      nlinarith [sq_nonneg (x₁ 1 - x₂ 1), sq_nonneg (x₁ 2 - x₂ 2)]
    nlinarith [norm_nonneg (example2F1 x₁ u - example2F1 x₂ u), norm_nonneg (x₁ - x₂)]
  · intro x₁ x₂ u
    refine (opNorm_col_fin1_le (example2F2 x₁ u - example2F2 x₂ u)).trans ?_
    let c : ℝ := 3 * (Real.sin (x₁ 1) - Real.sin (x₂ 1))
    have hvec : (euclideanCLM (example2F2 x₁ u - example2F2 x₂ u)) (WithLp.toLp 2 ![1]) =
        WithLp.toLp 2 ![c, 0, 0] := by
      apply WithLp.ofLp_injective; ext i
      fin_cases i <;> simp [c, example2F2_apply]; ring
    have hnorm_v : ‖WithLp.toLp 2 (![c, 0, 0] : Fin 3 → ℝ)‖ = |c| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      change Real.sqrt (‖c‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2) = |c|
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rw [hvec, hnorm_v]
    dsimp only [c]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hsin := Real.abs_sin_sub_sin_le (x₁ 1) (x₂ 1)
    have hproj : |x₁ 1 - x₂ 1| ≤ ‖x₁ - x₂‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x₁ - x₂) 1
    linarith

/-- Sharpness of $L_1 = 9/10$: every state-Lipschitz constant $L_1$ valid for `example2F1`
under `IsLureLipschitzAssump2` satisfies $9/10 \le L_1$. -/
theorem nine_tenths_le_of_isLureLipschitzAssump2_example2F1 {L₁ L₂ : ℝ}
    (h : IsLureLipschitzAssump2 example2F1 example2F2 L₁ L₂) :
    9 / 10 ≤ L₁ := by
  obtain ⟨_, _, hf₁, _⟩ := isLureLipschitzAssump2_iff.mp h
  have hbound : ∀ δ : ℝ, 0 < δ → (9 / 10) * (δ⁻¹ * Real.sin δ) ≤ L₁ := fun δ hδ ↦ by
    let x₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Real.pi / 2 - δ, 0, 0]
    let x₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Real.pi / 2 + δ, 0, 0]
    have hx_norm : ‖x₁ - x₂‖ = 2 * δ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      have h0 : (x₁ - x₂) 0 = -(2 * δ) := by
        change (Real.pi / 2 - δ) - (Real.pi / 2 + δ) = -(2 * δ); ring
      have h1 : (x₁ - x₂) 1 = 0 := sub_self 0
      have h2 : (x₁ - x₂) 2 = 0 := sub_self 0
      rw [h0, h1, h2]
      simp only [Real.norm_eq_abs, abs_neg, abs_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
        Real.sqrt_sq_eq_abs, abs_abs]
      exact abs_of_pos (by positivity)
    have hf_coord : (example2F1 x₁ 0 - example2F1 x₂ 0) 1 = (9 / 5) * Real.sin δ := by
      change (2 * (0 : EuclideanSpace ℝ (Fin 1)) 0 + (9 / 10) * Real.cos (Real.pi / 2 - δ)) -
          (2 * (0 : EuclideanSpace ℝ (Fin 1)) 0 + (9 / 10) * Real.cos (Real.pi / 2 + δ)) =
          (9 / 5) * Real.sin δ
      have hcos_add : Real.cos (Real.pi / 2 + δ) = -Real.sin δ := by
        rw [show Real.pi / 2 + δ = Real.pi / 2 - (-δ) by ring,
          Real.cos_pi_div_two_sub, Real.sin_neg]
      rw [Real.cos_pi_div_two_sub, hcos_add]
      simp only [WithLp.ofLp_zero, Pi.zero_apply, mul_zero, zero_add]; ring
    have hf_ge : (9 / 5) * Real.sin δ ≤ ‖example2F1 x₁ 0 - example2F1 x₂ 0‖ := by
      refine (le_abs_self _).trans ?_
      have hle := PiLp.norm_apply_le (example2F1 x₁ 0 - example2F1 x₂ 0) 1
      rwa [hf_coord, Real.norm_eq_abs] at hle
    have hlip := hf_ge.trans (hf₁ x₁ x₂ 0)
    rw [hx_norm] at hlip
    have hmul := mul_le_mul_of_nonneg_left hlip (by positivity : 0 ≤ (2 * δ)⁻¹)
    have hlhs : (2 * δ)⁻¹ * ((9 / 5) * Real.sin δ) = (9 / 10) * (δ⁻¹ * Real.sin δ) := by
      field_simp [hδ.ne']; ring
    have hrhs : (2 * δ)⁻¹ * (L₁ * (2 * δ)) = L₁ := by field_simp [hδ.ne']
    linarith
  let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hseq_pos : ∀ n, 0 < seq n := fun n ↦ by positivity
  have hseq_nhds : Tendsto seq atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n ↦ (hseq_pos n).ne'⟩
  have hslope : Tendsto (fun δ : ℝ ↦ δ⁻¹ * Real.sin δ) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [zero_add, Real.sin_zero, sub_zero, Real.cos_zero, smul_eq_mul] using
      (Real.hasDerivAt_sin 0).tendsto_slope_zero
  have hlim : Tendsto (fun n ↦ (9 / 10) * ((seq n)⁻¹ * Real.sin (seq n))) atTop (𝓝 (9 / 10)) := by
    simpa only [Function.comp_apply, mul_one] using (hslope.comp hseq_nhds).const_mul (9 / 10 : ℝ)
  exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ hbound (seq n) (hseq_pos n))

/-- The constant parameter `example2Theta` satisfies `IsLureUncertaintyAssump3` with $L_3 = 3$. -/
theorem isLureUncertaintyAssump3_example2Theta :
    IsLureUncertaintyAssump3 example2Theta 3 := by
  rw [isLureUncertaintyAssump3_iff]
  refine ⟨by norm_num, fun _ _ _ ↦ ?_⟩
  rw [example2Theta_apply, fin1_norm]
  norm_num

/-- The sinusoidal perturbation `example3Theta` satisfies `IsLureUncertaintyAssump3` with
uniform bound $L_3 = 3$. -/
theorem isLureUncertaintyAssump3_example3Theta :
    IsLureUncertaintyAssump3 example3Theta 3 := by
  rw [isLureUncertaintyAssump3_iff]
  refine ⟨by norm_num, fun t _ _ ↦ ?_⟩
  rw [example3Theta_apply, fin1_norm]
  change |3 * Real.sin t| ≤ 3
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith [Real.abs_sin_le_one t]

/-- The measurable output matrix `example2F` has full row rank. -/
theorem hasFullRowRank_example2F : example2F.HasFullRowRank := by
  rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
  intro y; refine ⟨![y 0, 0, 0], ?_⟩; ext i; fin_cases i
  simp [example2F_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The range inclusion $\mathrm{im}(B) \subseteq \mathrm{im}(P^{-1} F^{\mathrm{T}})$ required by
Part 2 of Theorem 5 fails for Examples 2 and 3 because $B = (2, -3, 4)^{\mathrm{T}}$ has nonzero
second coordinate $-3$ whereas $P^{-1} F^{\mathrm{T}} = (1, 0, 0)^{\mathrm{T}}$ has second
coordinate $0$. -/
theorem not_range_example2B_subset :
    ¬ (Set.range (euclideanCLM example2B) ⊆
      Set.range (euclideanCLM (example2P⁻¹ * example2Fᵀ))) := by
  intro hsub
  obtain ⟨w, hw⟩ := hsub ⟨WithLp.toLp 2 ![1], rfl⟩
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hw
  simp only [example2P_def, inv_one, Matrix.one_mul, example2B_def, example2F_def,
    euclideanCLM_apply_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, zero_mul] at h1
  norm_num at h1

/-- Uniform operator-norm bound $\|h(x, u)\| \le 3$ for `example2H`. -/
theorem norm_example2H_le_three (x : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 1)) :
    ‖euclideanCLM (example2H x u)‖ ≤ 3 := by
  refine (opNorm_col_fin1_le (example2H x u)).trans ?_
  rw [example2H_apply, euclideanCLM_toLp, fin1_norm]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
    Matrix.cons_val_zero, mul_one]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith [Real.abs_sin_le_one (x 1)]

/-- The passivity matrix `example2Q = diag(5/2, 1, 1)` is symmetric positive definite. -/
theorem posDef_example2Q : example2Q.PosDef := by
  rw [example2Q_def, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i <;> norm_num

/-- The passivity identity $B^{\mathrm{T}} Q = C$ for Examples 2 and 3 (`Adly_Le_R1.tex:891-898`).
-/
theorem transpose_example2B_mul_example2Q_eq_example2C :
    example2Bᵀ * example2Q = example2C := by
  ext i j; fin_cases i; fin_cases j <;>
    simp [example2B_def, example2Q_def, example2C_def, Matrix.mul_apply, Fin.sum_univ_three];
    norm_num

private lemma continuous_example2F1 : Continuous (Function.uncurry example2F1) := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  have hx0 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0) :=
    (EuclideanSpace.proj 0).continuous.comp continuous_fst
  have hx1 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) ↦ p.1 1) :=
    (EuclideanSpace.proj 1).continuous.comp continuous_fst
  have hx2 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) ↦ p.1 2) :=
    (EuclideanSpace.proj 2).continuous.comp continuous_fst
  have hu0 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) :=
    (EuclideanSpace.proj 0).continuous.comp continuous_snd
  fin_cases i
  · exact (continuous_const.mul hu0).add (continuous_const.mul (Real.continuous_sin.comp hx1))
  · exact (continuous_const.mul hu0).add (continuous_const.mul (Real.continuous_cos.comp hx0))
  · exact hu0.neg.add (continuous_const.mul (Real.continuous_sin.comp hx2))

private lemma continuous_example2F2 : Continuous (Function.uncurry example2F2) := by
  refine continuous_matrix fun i j ↦ ?_
  have hx1 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) ↦ p.1 1) :=
    (EuclideanSpace.proj 1).continuous.comp continuous_fst
  fin_cases j; fin_cases i
  · exact continuous_const.mul (Real.continuous_sin.comp hx1)
  · exact continuous_const
  · exact continuous_const

private lemma continuous_example2H : Continuous (Function.uncurry example2H) := by
  refine continuous_matrix fun i j ↦ ?_
  have hx1 : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) ↦ p.1 1) :=
    (EuclideanSpace.proj 1).continuous.comp continuous_fst
  fin_cases j; fin_cases i
  exact continuous_const.mul (Real.continuous_sin.comp hx1)

private lemma continuousOn_example2Control : ContinuousOn example2Control (Set.Ici 0) := by
  refine ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ ?_)).continuousOn
  fin_cases i; exact continuous_const.mul Real.continuous_cos

private lemma example2P_eigenvalues :
    (Matrix.PosDef.one (n := Fin 3) (R := ℝ)).isHermitian.isSymm.minEigenvalue = 1 ∧
      (Matrix.PosDef.one (n := Fin 3) (R := ℝ)).isHermitian.isSymm.maxEigenvalue = 1 := by
  have hPsymm := (Matrix.PosDef.one (n := Fin 3) (R := ℝ)).isHermitian.isSymm
  have hmin_ge : 1 ≤ hPsymm.minEigenvalue :=
    hPsymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by simp
  have hmax_le : hPsymm.maxEigenvalue ≤ 1 :=
    hPsymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by simp
  have hmin_le_max : hPsymm.minEigenvalue ≤ hPsymm.maxEigenvalue :=
    hPsymm.minEigenvalue_le_maxEigenvalue
  exact ⟨le_antisymm (hmin_le_max.trans hmax_le) hmin_ge,
    le_antisymm hmax_le (hmin_ge.trans hmin_le_max)⟩

private lemma blockColsFin_zero_one_mul_example2F2 (x : EuclideanSpace ℝ (Fin (1 + 2)))
    (u : EuclideanSpace ℝ (Fin 1)) :
    blockColsFin (0 : Matrix (Fin 2) (Fin 1) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) *
      example2F2 x u = 0 := by
  have hrow : example2F2 x u =
      blockRowsFin (Matrix.of ![![3 * Real.sin (x 1)]]) (0 : Matrix (Fin 2) (Fin 1) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [example2F2_apply, blockRowsFin_def, Matrix.reindex_apply, finSumFinEquiv] <;> rfl
  rw [hrow, blockColsFin_mul_blockRowsFin]
  simp

private lemma neg_diagonal_le_zero {k : ℕ} {d : Fin k → ℝ} (hd : ∀ i, 0 ≤ d i) :
    -Matrix.diagonal d ≤ 0 := by
  rw [Matrix.le_iff, zero_sub, neg_neg]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _)) fun c ↦ ?_
  rw [star_trivial, dotProduct]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simp only [Matrix.mulVec_diagonal]
  nlinarith [hd i, sq_nonneg (c i)]

end SharedProperties

/-! ### 4. Example 2: Full-Order, Constant-Gain, and Reduced-Order Feasibility -/

section Example2Analysis

/-- Full-order Assumption 4 (`IsLureObserverLMIAssump4`) holds for Example 2 at $L_1 = 9/10$,
$L_2 = L_3 = 3$ ($\gamma = 9.9$) and $\varepsilon = 1/5$ with $P = I_3$,
$L = (0, 14, 0)^{\mathrm{T}}$, $K = 3$ (`Adly_Le_R1.tex:899-910`). -/
theorem isLureObserverLMIAssump4_example2 :
    IsLureObserverLMIAssump4 example2A example2B example2C example2F example2F2
      (9 / 10) 3 3 (1 / 5) example2P example2L example2K example2H := by
  rw [isLureObserverLMIAssump4_iff, isLureObserverLMIAssump4With_iff]
  refine ⟨by norm_num, by rw [example2P_def]; exact Matrix.PosDef.one, ?_, ?_, ?_⟩
  · have hEq : example2P * (example2A - example2L * example2F) +
        (example2A - example2L * example2F)ᵀ * example2P +
        (9 / 10 + 3 * 3 : ℝ) • example2P ^ 2 + (9 / 10 + 3 * 3 : ℝ) • 1 + (1 / 5 : ℝ) • 1 =
        -Matrix.diagonal ![2, 0, 2] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [example2P_def, example2A_def, example2L_def, example2F_def,
          Matrix.vecHead, Matrix.vecTail, Function.swap] <;>
        norm_num
    rw [hEq]
    exact neg_diagonal_le_zero fun i ↦ by fin_cases i <;> norm_num
  · rw [example2P_def, Matrix.mul_one]
    ext i j; fin_cases i; fin_cases j <;>
      simp [example2B_def, example2C_def, example2K_def, example2F_def]; norm_num
  · intro x u
    rw [example2P_def, Matrix.mul_one]
    ext i j; fin_cases i; fin_cases j <;>
      simp [example2F2_apply, example2H_apply, example2F_def, Matrix.mul_apply]

/-- Reduced-$\gamma$ Assumption 4' (`IsLureObserverLMIAssump4With` at $\gamma' = 9/10$) holds for
Example 2 with $P = I_3$, $L = (0, 14, 0)^{\mathrm{T}}$, $K = 3$, $\varepsilon = 1/5$. -/
theorem isLureObserverLMIAssump4With_example2_reduced :
    IsLureObserverLMIAssump4With example2A example2B example2C example2F example2F2
      (9 / 10) (1 / 5) example2P example2L example2K example2H := by
  rw [isLureObserverLMIAssump4With_iff]
  have hEx2 := isLureObserverLMIAssump4With_iff.mp
    (isLureObserverLMIAssump4_iff.mp isLureObserverLMIAssump4_example2)
  refine ⟨by norm_num, by rw [example2P_def]; exact Matrix.PosDef.one, ?_,
    hEx2.2.2.2.1, hEx2.2.2.2.2⟩
  have hEq : example2P * (example2A - example2L * example2F) +
      (example2A - example2L * example2F)ᵀ * example2P +
      (9 / 10 : ℝ) • example2P ^ 2 + (9 / 10 : ℝ) • 1 + (1 / 5 : ℝ) • 1 =
      -Matrix.diagonal ![20, 18, 20] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [example2P_def, example2A_def, example2L_def, example2F_def,
        Matrix.vecHead, Matrix.vecTail, Function.swap] <;>
      norm_num
  rw [hEq]
  exact neg_diagonal_le_zero fun i ↦ by fin_cases i <;> norm_num

/-- Well-posedness (global existence and uniqueness by Theorem 3(i)–(iii)) and exponential
convergence (Theorems 4 and 5) for Example 2 (`Adly_Le_R1.tex:853-918`) from
$x_0 = (3, 2, 1)^{\mathrm{T}}$ and $\tilde{x}_0 = (15, -20, 11)^{\mathrm{T}}$: both the full-order
observer (Eq. (9), $\beta = 3$) and the constant-gain observer (Eq. (15), $\beta = 10$) satisfy
$\|\tilde{x}(t) - x(t)\| \le \sqrt{728}\,e^{-t/10}$ and converge to $x(t)$. -/
theorem exists_unique_example2_plant_and_observers_exp_converge :
    ∃ x xFull xConst : ℝ → EuclideanSpace ℝ (Fin 3),
      x 0 = example2X0 ∧
      xFull 0 = example2XTilde0 ∧
      xConst 0 = example2XTilde0 ∧
      IsLurePlantSolFrom example2A example2B example2C example2Feedback example2F1 example2F2
        example2Control example2Theta 0 x ∧
      (∀ x', x' 0 = example2X0 →
        IsLurePlantSolFrom example2A example2B example2C example2Feedback example2F1 example2F2
          example2Control example2Theta 0 x' → ∀ t ≥ 0, x' t = x t) ∧
      IsLureFullObserverSolFrom example2A example2B example2C example2F example2P example2L
        example2K example2Feedback example2F1 example2H 3 example2Control (lureOutput example2F x)
        0 xFull ∧
      (∀ xF', xF' 0 = example2XTilde0 →
        IsLureFullObserverSolFrom example2A example2B example2C example2F example2P example2L
          example2K example2Feedback example2F1 example2H 3 example2Control
          (lureOutput example2F x) 0 xF' → ∀ t ≥ 0, xF' t = xFull t) ∧
      IsLureConstGainObserverSolFrom example2A example2B example2C example2F example2P example2L
        example2K example2Feedback example2F1 10 example2Control (lureOutput example2F x)
        0 xConst ∧
      (∀ t ≥ 0, ‖xFull t - x t‖ ≤ Real.sqrt 728 * Real.exp (-(1 / 10) * t)) ∧
      (∀ t ≥ 0, ‖xConst t - x t‖ ≤ Real.sqrt 728 * Real.exp (-(1 / 10) * t)) ∧
      Tendsto (fun t ↦ xFull t - x t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ xConst t - x t) atTop (𝓝 0) := by
  have hF_growth : ∃ aF ≥ 0, ∃ bF ≥ 0, ∀ z, ∀ w ∈ example2Feedback z, ‖w‖ ≤ aF + bF * ‖z‖ :=
    ⟨5, by norm_num, 2, by norm_num, norm_mem_example2Feedback_le⟩
  obtain ⟨x, hx0, hx_sol⟩ := exists_isLurePlantSolFrom
    isLureFeedbackAssump1_example2Feedback hF_growth continuous_example2F1 continuous_example2F2
    isLureLipschitzAssump2_example2F1 isLureUncertaintyAssump3_example2Theta continuous_const
    continuousOn_example2Control example2X0
  have hx_cont : ContinuousOn x (Set.Ici 0) :=
    (isNonautDiffInclusionSolFrom_iff.mp (isLurePlantSolFrom_iff.mp hx_sol)).1
  have hy_cont : ContinuousOn (lureOutput example2F x) (Set.Ici 0) := by
    rw [lureOutput_def]; exact (euclideanCLM example2F).continuous.comp_continuousOn hx_cont
  obtain ⟨xFull, hxF0, hxF_sol⟩ := exists_isLureFullObserverSolFrom_of_plantSol
    isLureFeedbackAssump1_example2Feedback isLureLipschitzAssump2_example2F1
    isLureUncertaintyAssump3_example2Theta isLureObserverLMIAssump4_example2 le_rfl
    continuous_example2F1 continuous_example2H continuousOn_example2Control hx_sol example2XTilde0
  obtain ⟨xConst, hxC0, hxC_sol⟩ := exists_isLureConstGainObserverSolFrom
    isLureFeedbackAssump1_example2Feedback hF_growth continuous_example2F1
    isLureLipschitzAssump2_example2F1 continuousOn_example2Control hy_cont example2XTilde0
    (P := example2P) (L := example2L) (K := example2K) (β := 10)
  have hA4 := isLureObserverLMIAssump4_example2
  have hA4' := isLureObserverLMIAssump4With_example2_reduced
  obtain ⟨_, _, _, _, _, htendF⟩ := fullOrderObserver_exp_converges
    isLureFeedbackAssump1_example2Feedback isLureLipschitzAssump2_example2F1
    isLureUncertaintyAssump3_example2Theta hA4 le_rfl hx_sol hxF_sol
  obtain ⟨_, _, _, _, _, htendC⟩ := constGainObserver_exp_converges
    isLureFeedbackAssump1_example2Feedback isLureLipschitzAssump2_example2F1
    isLureUncertaintyAssump3_example2Theta (by norm_num : (0 : ℝ) < 3) norm_example2H_le_three
    hA4' (by norm_num : (3 : ℝ) * 3 < 10) hx_sol hxC_sol
  obtain ⟨hmin_eq, hmax_eq⟩ := example2P_eigenvalues
  have hinit_inner : ∀ y : ℝ → EuclideanSpace ℝ (Fin 3), y 0 = example2XTilde0 →
      inner ℝ (euclideanCLM example2P (y 0 - x 0)) (y 0 - x 0) = 728 := fun y hy0 ↦ by
    rw [hy0, hx0, example2P_def, euclideanCLM_one, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [example2XTilde0_def, example2X0_def, Real.norm_eq_abs, sq_abs]
    change (15 - 3 : ℝ) ^ 2 + (-20 - 2) ^ 2 + (11 - 1) ^ 2 = 728
    norm_num
  refine ⟨x, xFull, xConst, hx0, hxF0, hxC0, hx_sol, ?_, hxF_sol, ?_, hxC_sol, ?_, ?_, htendF,
    htendC⟩
  · intro x' hx'0 hx'_sol
    exact lurePlant_unique isLureFeedbackAssump1_example2Feedback
      isLureLipschitzAssump2_example2F1 isLureUncertaintyAssump3_example2Theta
      posDef_example2Q transpose_example2B_mul_example2Q_eq_example2C hx'_sol hx_sol
      (hx'0.trans hx0.symm)
  · intro xF' hxF'0 hxF'_sol
    exact fullOrderObserver_unique isLureFeedbackAssump1_example2Feedback
      isLureLipschitzAssump2_example2F1 isLureUncertaintyAssump3_example2Theta hA4 le_rfl
      hasFullRowRank_example2F hxF'_sol hxF_sol (hxF'0.trans hxF0.symm)
  · intro t ht
    have hb := fullOrderObserver_exp_bound isLureFeedbackAssump1_example2Feedback.isSetMonotone
      isLureLipschitzAssump2_example2F1 isLureUncertaintyAssump3_example2Theta hA4 le_rfl
      hx_sol hxF_sol t ht
    rw [hinit_inner xFull hxF0, show hA4.2.1.isHermitian.isSymm.maxEigenvalue = 1 from hmax_eq,
      show hA4.2.1.isHermitian.isSymm.minEigenvalue = 1 from hmin_eq, div_one, sub_zero,
      show -((1 / 5 : ℝ) * t) / (2 * 1) = -(1 / 10) * t by ring, mul_comm] at hb
    exact hb
  · intro t ht
    have hb := constGainObserver_exp_bound isLureFeedbackAssump1_example2Feedback.isSetMonotone
      isLureLipschitzAssump2_example2F1 isLureUncertaintyAssump3_example2Theta
      (by norm_num : (0 : ℝ) < 3) norm_example2H_le_three hA4' (by norm_num : (3 : ℝ) * 3 < 10)
      hx_sol hxC_sol t ht
    rw [hinit_inner xConst hxC0, show hA4'.2.1.isHermitian.isSymm.maxEigenvalue = 1 from hmax_eq,
      show hA4'.2.1.isHermitian.isSymm.minEigenvalue = 1 from hmin_eq, div_one, sub_zero,
      show -((1 / 5 : ℝ) * t) / (2 * 1) = -(1 / 10) * t by ring, mul_comm] at hb
    exact hb

/-- Reduced-order Assumption 4'' (`IsLureReducedObserverAssump4Prime`) holds for Example 2 with
$P_{21} = 0$, $P_{22} = I_2$ ($K = 0$), $Q = I_2$, $L_1 = 9/10$, and $\varepsilon = 1/5$
(`Adly_Le_R1.tex:1012`). -/
theorem isLureReducedObserverAssump4Prime_example2 :
    IsLureReducedObserverAssump4Prime (q := 1) (d := 2)
      (Matrix.of ![![5, 0]]) (Matrix.of ![![-10, 0], ![0, -11]])
      (Matrix.of ![![2]]) (Matrix.of ![![-3], ![4]]) (Matrix.of ![![-3, 4]])
      example2F2 (9 / 10) (1 / 5) 1 1 0 := by
  rw [isLureReducedObserverAssump4Prime_iff]
  refine ⟨by norm_num, Matrix.PosDef.one, isUnit_one, ?_, ?_,
    blockColsFin_zero_one_mul_example2F2⟩
  · simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      Matrix.one_mul]
    have hEq : (Matrix.of ![![(-10 : ℝ), 0], ![0, -11]]) +
        (Matrix.of ![![(-10 : ℝ), 0], ![0, -11]])ᵀ +
        (9 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (9 / 10 + 1 / 5 : ℝ) • 1 =
        -Matrix.diagonal ![18, 20] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.vecHead, Matrix.vecTail, Function.swap] <;> norm_num
    rw [hEq]
    exact neg_diagonal_le_zero fun i ↦ by fin_cases i <;> norm_num
  · ext i j; fin_cases i; fin_cases j <;> simp

end Example2Analysis

/-! ### 5. Example 3: Full-Order LMI Infeasibility vs. Constant-Gain and Reduced-Order Observers -/

section Example3Analysis

/-- For every scalar weight $\gamma \ge 11/10$, no tuple $(\varepsilon, P, L, K, h)$ satisfies
`IsLureObserverLMIAssump4With` for Example 3 (`Adly_Le_R1.tex:964-967`). -/
theorem not_exists_lmiAssump4With_example3_of_eleven_tenths_le {γ : ℝ} (hγ : 11 / 10 ≤ γ) :
    ¬ ∃ ε P L K h,
      IsLureObserverLMIAssump4With example3A example2B example2C example2F example2F2
        γ ε P L K h := by
  rintro ⟨ε, P, L, K, h, hAssump⟩
  obtain ⟨hε, hP, hLMI, _, _⟩ := isLureObserverLMIAssump4With_iff.mp hAssump
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  let e₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have he₃_norm : ‖e₃‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [e₃]
  have he₃_sq : ‖e₃‖ ^ 2 = 1 := by rw [he₃_norm, one_pow]
  have hAe₃ : (euclideanCLM (example3A - L * example2F)) e₃ = (-(11 / 10) : ℝ) • e₃ := by
    apply WithLp.ofLp_injective; ext i
    fin_cases i <;> simp [e₃, example3A_def, example2F_def, Matrix.mulVec, dotProduct]
  have hlmi := lmi_quadratic_bound hPsymm hLMI e₃
  rw [hAe₃, map_smul, real_inner_smul_left, he₃_sq, mul_one] at hlmi
  have hcs : inner ℝ (euclideanCLM P e₃) e₃ ≤ ‖(euclideanCLM P) e₃‖ := by
    simpa only [he₃_norm, mul_one] using real_inner_le_norm (euclideanCLM P e₃) e₃
  have hγ_le : (11 / 10) * (1 + ‖(euclideanCLM P) e₃‖ ^ 2) ≤
      γ * (1 + ‖(euclideanCLM P) e₃‖ ^ 2) := by
    nlinarith [sq_nonneg ‖(euclideanCLM P) e₃‖]
  nlinarith [sq_nonneg (‖(euclideanCLM P) e₃‖ - 1)]

/-- At $L_1 = 9/10$ and $L_2 = L_3 = 3$ ($\gamma = 9.9$), no tuple $(\varepsilon, P, L, K, h)$
satisfies full-order Assumption 4 for Example 3 (`Adly_Le_R1.tex:964-967`). -/
theorem not_exists_lmiAssump4_example3 :
    ¬ ∃ ε P L K h,
      IsLureObserverLMIAssump4 example3A example2B example2C example2F example2F2
        (9 / 10) 3 3 ε P L K h := by
  rintro ⟨ε, P, L, K, h, hAssump⟩
  rw [isLureObserverLMIAssump4_iff] at hAssump
  exact not_exists_lmiAssump4With_example3_of_eleven_tenths_le
    (by norm_num : (11 / 10 : ℝ) ≤ 9 / 10 + 3 * 3) ⟨ε, P, L, K, h, hAssump⟩

/-- Assumption 4' (`IsLureObserverLMIAssump4With` at $\gamma' = L_1 = 9/10$) holds for Example 3
at $\varepsilon = 1/5$ with $P = I_3$, $L = (0, 14, 0)^{\mathrm{T}}$, $K = 3$
(`Adly_Le_R1.tex:967`). -/
theorem isLureObserverLMIAssump4With_example3 :
    IsLureObserverLMIAssump4With example3A example2B example2C example2F example2F2
      (9 / 10) (1 / 5) example2P example2L example2K example2H := by
  rw [isLureObserverLMIAssump4With_iff]
  have hEx2 := isLureObserverLMIAssump4With_iff.mp
    (isLureObserverLMIAssump4_iff.mp isLureObserverLMIAssump4_example2)
  refine ⟨by norm_num, by rw [example2P_def]; exact Matrix.PosDef.one, ?_,
    hEx2.2.2.2.1, hEx2.2.2.2.2⟩
  have hEq : example2P * (example3A - example2L * example2F) +
      (example3A - example2L * example2F)ᵀ * example2P +
      (9 / 10 : ℝ) • example2P ^ 2 + (9 / 10 : ℝ) • 1 + (1 / 5 : ℝ) • 1 =
      -Matrix.diagonal ![1 / 5, 0, 1 / 5] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [example2P_def, example3A_def, example2L_def, example2F_def,
        Matrix.vecHead, Matrix.vecTail, Function.swap] <;>
      norm_num
  rw [hEq]
  exact neg_diagonal_le_zero fun i ↦ by fin_cases i <;> norm_num

/-- Global forward existence, plant uniqueness (Theorem 3(iii)), and quantitative exponential
convergence (Theorem 5) for Example 3 (`Adly_Le_R1.tex:920-986`) from
$x_0 = (3, 2, 1)^{\mathrm{T}}$ and $\tilde{x}_0 = (15, 27, 16)^{\mathrm{T}}$ under constant
sliding-mode gain $\beta = 10$, achieving $\|\tilde{x}(t) - x(t)\| \le \sqrt{994}\,e^{-t/10}$ and
$\tilde{x}(t) - x(t) \to 0$ as $t \to \infty$. -/
theorem exists_example3_plant_and_observer_exp_converges :
    ∃ x xTilde : ℝ → EuclideanSpace ℝ (Fin 3),
      x 0 = example2X0 ∧
      xTilde 0 = example3XTilde0 ∧
      IsLurePlantSolFrom example3A example2B example2C example2Feedback example2F1 example2F2
        example2Control example3Theta 0 x ∧
      (∀ x', x' 0 = example2X0 →
        IsLurePlantSolFrom example3A example2B example2C example2Feedback example2F1 example2F2
          example2Control example3Theta 0 x' → ∀ t ≥ 0, x' t = x t) ∧
      IsLureConstGainObserverSolFrom example3A example2B example2C example2F example2P example2L
        example2K example2Feedback example2F1 10 example2Control (lureOutput example2F x)
        0 xTilde ∧
      (∀ t ≥ 0, ‖xTilde t - x t‖ ≤ Real.sqrt 994 * Real.exp (-(1 / 10) * t)) ∧
      Tendsto (fun t ↦ xTilde t - x t) atTop (𝓝 0) := by
  have hF_growth : ∃ aF ≥ 0, ∃ bF ≥ 0, ∀ z, ∀ w ∈ example2Feedback z, ‖w‖ ≤ aF + bF * ‖z‖ :=
    ⟨5, by norm_num, 2, by norm_num, norm_mem_example2Feedback_le⟩
  have hθ_cont :
      Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        example3Theta p.1 p.2 (example2Control p.1)) := by
    refine (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i; exact continuous_const.mul (Real.continuous_sin.comp continuous_fst)
  obtain ⟨x, hx0, hx_sol⟩ := exists_isLurePlantSolFrom
    isLureFeedbackAssump1_example2Feedback hF_growth continuous_example2F1 continuous_example2F2
    isLureLipschitzAssump2_example2F1 isLureUncertaintyAssump3_example3Theta hθ_cont
    continuousOn_example2Control example2X0
  have hx_cont : ContinuousOn x (Set.Ici 0) :=
    (isNonautDiffInclusionSolFrom_iff.mp (isLurePlantSolFrom_iff.mp hx_sol)).1
  have hy_cont : ContinuousOn (lureOutput example2F x) (Set.Ici 0) := by
    rw [lureOutput_def]; exact (euclideanCLM example2F).continuous.comp_continuousOn hx_cont
  obtain ⟨xTilde, hxT0, hxT_sol⟩ := exists_isLureConstGainObserverSolFrom
    isLureFeedbackAssump1_example2Feedback hF_growth continuous_example2F1
    isLureLipschitzAssump2_example2F1 continuousOn_example2Control hy_cont example3XTilde0
    (P := example2P) (L := example2L) (K := example2K) (β := 10)
  have hA4' := isLureObserverLMIAssump4With_example3
  have hβ : (3 : ℝ) * 3 < 10 := by norm_num
  obtain ⟨_, _, _, _, _, htend⟩ := constGainObserver_exp_converges
    isLureFeedbackAssump1_example2Feedback isLureLipschitzAssump2_example2F1
    isLureUncertaintyAssump3_example3Theta (by norm_num : (0 : ℝ) < 3) norm_example2H_le_three
    hA4' hβ hx_sol hxT_sol
  obtain ⟨hmin_eq, hmax_eq⟩ := example2P_eigenvalues
  have hinit_inner :
      inner ℝ (euclideanCLM example2P (xTilde 0 - x 0)) (xTilde 0 - x 0) = 994 := by
    rw [hxT0, hx0, example2P_def, euclideanCLM_one, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [example3XTilde0_def, example2X0_def, Real.norm_eq_abs, sq_abs]
    change (15 - 3 : ℝ) ^ 2 + (27 - 2) ^ 2 + (16 - 1) ^ 2 = 994
    norm_num
  refine ⟨x, xTilde, hx0, hxT0, hx_sol, ?_, hxT_sol, fun t ht ↦ ?_, htend⟩
  · intro x' hx'0 hx'_sol
    exact lurePlant_unique isLureFeedbackAssump1_example2Feedback
      isLureLipschitzAssump2_example2F1 isLureUncertaintyAssump3_example3Theta
      posDef_example2Q transpose_example2B_mul_example2Q_eq_example2C hx'_sol hx_sol
      (hx'0.trans hx0.symm)
  · have hb := constGainObserver_exp_bound
      isLureFeedbackAssump1_example2Feedback.isSetMonotone isLureLipschitzAssump2_example2F1
      isLureUncertaintyAssump3_example3Theta (by norm_num : (0 : ℝ) < 3) norm_example2H_le_three
      hA4' hβ hx_sol hxT_sol t ht
    rw [show hA4'.2.1.isHermitian.isSymm.maxEigenvalue = 1 from hmax_eq,
      show hA4'.2.1.isHermitian.isSymm.minEigenvalue = 1 from hmin_eq, hinit_inner, div_one,
      sub_zero, show -((1 / 5 : ℝ) * t) / (2 * 1) = -(1 / 10) * t by ring, mul_comm] at hb
    exact hb

/-- Reduced-order Assumption 4'' (`IsLureReducedObserverAssump4Prime`) holds for Example 3 with
$P_{21} = 0$, $P_{22} = I_2$ ($K = 0$), $Q = I_2$, $L_1 = 9/10$, and $\varepsilon = 1/5$,
validating Theorem 6 and Eq. (26) (`Adly_Le_R1.tex:988-1010`). -/
theorem isLureReducedObserverAssump4Prime_example3 :
    IsLureReducedObserverAssump4Prime (q := 1) (d := 2)
      (Matrix.of ![![5, 0]]) (Matrix.of ![![-1, 0], ![0, -(11 / 10)]])
      (Matrix.of ![![2]]) (Matrix.of ![![-3], ![4]]) (Matrix.of ![![-3, 4]])
      example2F2 (9 / 10) (1 / 5) 1 1 0 := by
  rw [isLureReducedObserverAssump4Prime_iff]
  refine ⟨by norm_num, Matrix.PosDef.one, isUnit_one, ?_, ?_,
    blockColsFin_zero_one_mul_example2F2⟩
  · simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      Matrix.one_mul]
    have hEq : (Matrix.of ![![(-1 : ℝ), 0], ![0, -(11 / 10)]]) +
        (Matrix.of ![![(-1 : ℝ), 0], ![0, -(11 / 10)]])ᵀ +
        (9 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (9 / 10 + 1 / 5 : ℝ) • 1 =
        -Matrix.diagonal ![0, 1 / 5] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.vecHead, Matrix.vecTail, Function.swap] <;> norm_num
    rw [hEq]
    exact neg_diagonal_le_zero fun i ↦ by fin_cases i <;> norm_num
  · ext i j; fin_cases i; fin_cases j <;> simp

end Example3Analysis

end Papers.arxiv_2303_18052
