module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Mei, Muhammad Nadeem, MirSaleh
   Bahavarnia, Ahmad F. Taha, "Learning for System Identification of NDAE-modeled Power
   Systems", arXiv:2312.07707 (v1), https://arxiv.org/abs/2312.07707v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07707.ErrorAnalysis
public import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Eq. (7) Counterexample and Nonlinear IEEE 9-Bus Power System Case Study

This module formalizes:
1. Section 4 of Wenjie Mei, Muhammad Nadeem, MirSaleh Bahavarnia, and
   Ahmad F. Taha, *Learning for System Identification of NDAE-modeled Power Systems*
   (`arXiv:2312.07707v1`), including the percentage relative error metric $e^r(t)\,(\%)$,
   coordinatewise error bounds (for $x_{d,4}$ and $x_{d,5}$), asymptotic relative error decay,
   the two-step FNN-substituted dynamic vector field `PowerSystemNDAE.fnnSubstitutedField`, a
   genuinely nonlinear 12-dynamic-state, 24-algebraic-state IEEE 9-bus power system NDAE instance
   with nonzero synchronous speed $w_0 \ne 0$, $h \ne 0$, $f(0, 0) = 0$, $g(0, 0) = 0$, and global
   trajectories constructed via `TauCeti.flowOfLipschitz` jointly satisfying all hypotheses and the
   conclusion of `proposition_1_identification_error_bound`, and a Figure 1 `CoupledDNNArchitecture`
   instantiation built from two-layer `NeuralNetwork.ANN` blocks.
2. A genuinely nonlinear multi-dimensional ($n_d = 12, n_a = 24$) counterexample
   (`final_ineq_uniform_bound_counterexample`) to the unguarded second inequality of Equation
   (7) when $V(e(0)) > c^0 / \lambda_{\min}(\tilde{W})$, showing that the
   middle-to-right inequality fails for every $t \ge 0$, the outer inequality fails both at $t = 0$
   and at a strictly positive time $t > 0$, and the strict lower bound $0 < e^{-\alpha t}
   (e^{\alpha t} - 1)$ fails at $t = 0$.

## Main declarations

* `Papers.arxiv_2312_07707.relativeErrorPercent`,
  `Papers.arxiv_2312_07707.abs_coord_sub_le_norm_sub`, and
  `Papers.arxiv_2312_07707.limsup_relativeErrorPercent_le`: relative identification error
  $e^r(t)\,(\%) = 100 \times \|x(t) - \hat{x}(t)\| / \|x(t)\|$, coordinatewise bounds, and
  asymptotic upper bound.
* `Papers.arxiv_2312_07707.PowerSystemNDAE.fnnSubstitutedField` and
  `Papers.arxiv_2312_07707.PowerSystemNDAE.norm_reducedNODEField_sub_fnnSubstitutedField_le`:
  FNN-substituted dynamic equation and Lipschitz approximation error estimate.
* `Papers.arxiv_2312_07707.ieee9BusDynamicDim`,
  `Papers.arxiv_2312_07707.ieee9BusAlgebraicDim`, `Papers.arxiv_2312_07707.ieee9BusNDAE`,
  `Papers.arxiv_2312_07707.ieee9BusSolver`, `Papers.arxiv_2312_07707.ieee9BusDNN`,
  `Papers.arxiv_2312_07707.ieee9Bus_joint_nonvacuity`, and
  `Papers.arxiv_2312_07707.coupledANN_joint_nonvacuity`: nonlinear IEEE 9-bus
  ($n_d = 12, n_a = 24$) power system NDAE/DNN and Figure 1 `NeuralNetwork.ANN` joint non-vacuity
  witnesses.
* `Papers.arxiv_2312_07707.final_ineq_uniform_bound_counterexample`: genuinely nonlinear
  12-state/24-algebraic-state counterexample to the unguarded second inequality of Eq. (7).

## Source correspondence

* Section 3.4, Eq. (7) (`\label{eq:final_ineq}`, `l4dc2024-sample.tex`, lines 377–381):
  `final_ineq_uniform_bound_counterexample`.
* Section 4, Case Study (`\label{sec:Example}`, `l4dc2024-sample.tex`, lines 388–423):
  `relativeErrorPercent`, `relativeErrorPercent_nonneg`, `relativeErrorPercent_self`,
  `relativeErrorPercent_eq_zero_iff`, `abs_coord_sub_le_norm_sub`,
  `limsup_relativeErrorPercent_le`, `PowerSystemNDAE.fnnSubstitutedField`,
  `PowerSystemNDAE.norm_reducedNODEField_sub_fnnSubstitutedField_le`, `ieee9BusDynamicDim`,
  `ieee9BusAlgebraicDim`, `ieee9BusNDAE`, `ieee9BusSolver`, `ieee9BusDNN`,
  `ieee9Bus_joint_nonvacuity`, `coupledANN_joint_nonvacuity`.

## Formalization Notes

* Equation (7) (`\label{eq:final_ineq}`, `l4dc2024-sample.tex`, lines 377–381): formalized by
  `final_ineq_uniform_bound_counterexample` below and `final_ineq_uniform_bound_of_init_le` in
  `ErrorAnalysis`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_07707

open Filter Matrix PaperLib Set Topology
open scoped RealInnerProductSpace MatrixOrder

/-! ### Section 4: Relative Error Metric, Coordinate Bounds, and FNN-Substituted Dynamics -/

/-- Relative identification error in percent:
$e^r(t)\,(\%) := 100 \times \frac{\|x(t) - \hat{x}(t)\|}{\|x(t)\|}$. -/
noncomputable def relativeErrorPercent {n : ℕ}
    (x x_hat : EuclideanSpace ℝ (Fin n)) : ℝ := 100 * (‖x - x_hat‖ / ‖x‖)

theorem relativeErrorPercent_def {n : ℕ} (x x_hat : EuclideanSpace ℝ (Fin n)) :
    relativeErrorPercent x x_hat = 100 * (‖x - x_hat‖ / ‖x‖) := by rfl

/-- The percentage relative error is always non-negative. -/
theorem relativeErrorPercent_nonneg {n : ℕ} (x x_hat : EuclideanSpace ℝ (Fin n)) :
    0 ≤ relativeErrorPercent x x_hat := by rw [relativeErrorPercent_def]; positivity

/-- The percentage relative error vanishes when the prediction matches the true state. -/
@[simp] theorem relativeErrorPercent_self {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    relativeErrorPercent x x = 0 := by simp [relativeErrorPercent_def]

/-- For $x \ne 0$, the percentage relative error vanishes if and only if $\hat{x} = x$. -/
theorem relativeErrorPercent_eq_zero_iff {n : ℕ}
    {x x_hat : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    relativeErrorPercent x x_hat = 0 ↔ x_hat = x := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h100 : (100 : ℝ) ≠ 0 := by norm_num
  rw [relativeErrorPercent_def, mul_eq_zero, div_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]
  tauto

/-- Every individual coordinate identification error $|x_{d,i} - \hat{x}_{d,i}|$ (in particular
for $x_{d,4}$ and $x_{d,5}$) is bounded by the Euclidean state error norm $\|x_d - \hat{x}_d\|$. -/
theorem abs_coord_sub_le_norm_sub {n : ℕ} (x x_hat : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i - x_hat i| ≤ ‖x - x_hat‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - x_hat) i

/-- Asymptotic $\limsup$ upper bound on $e_d^r(t)\,(\%)$ when $\|x_d(t)\| \ge m_x > 0$ for
$t \ge 0$. -/
theorem limsup_relativeErrorPercent_le {n_d n_a m n_f n_g n_B n_C : ℕ} [NeZero n_d]
    {sys : PowerSystemNDAE n_d n_a m n_f n_g} {dnn : DifferentialNN n_d m n_B n_C}
    {ℓ : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a)}
    {A L K P W : Matrix (Fin n_d) (Fin n_d) ℝ}
    {c_0 c_1 : (ℝ → EuclideanSpace ℝ (Fin n_d)) → (ℝ → EuclideanSpace ℝ (Fin m)) → ℝ → ℝ}
    {c0_sup c1_sup : ℝ}
    (hA1 : Assumption1 sys dnn ℓ A L K c_0 c_1 c0_sup c1_sup)
    (hA3 : Assumption3 A L K P W c1_sup)
    {x_d x_nn : ℝ → EuclideanSpace ℝ (Fin n_d)} {x_a : ℝ → EuclideanSpace ℝ (Fin n_a)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hxd_c1 : IsC1OnNonneg x_d) (hu_c1 : IsC1OnNonneg u)
    (hndae : sys.IsNDAESolutionOn (Set.Ici 0) x_d x_a u) (hxa : ∀ t ≥ 0, x_a t = ℓ (x_d t))
    (hdnn : dnn.IsSolutionOn (Set.Ici 0) x_nn u)
    {m_x : ℝ} (hmx_pos : 0 < m_x) (hmx : ∀ t ≥ 0, m_x ≤ ‖x_d t‖) :
    Filter.limsup (fun t ↦ relativeErrorPercent (x_d t) (x_nn t)) Filter.atTop ≤
      100 *
        (Real.sqrt
          (c0_sup /
            (hA3.posDef_P.isHermitian.minEigenvalue *
              (isHermitian_tildeW hA3.posDef_P hA3.posDef_W).minEigenvalue)) /
          m_x) := by
  let α := (isHermitian_tildeW hA3.posDef_P hA3.posDef_W).minEigenvalue
  let lam := hA3.posDef_P.isHermitian.minEigenvalue
  have hα : 0 < α := minEigenvalue_tildeW_pos hA3.posDef_P hA3.posDef_W
  have hlam : 0 < lam := hA3.posDef_P.minEigenvalue_pos
  have hdecay : ∀ t ≥ 0,
      Matrix.quadForm P (idError (x_d t) (x_nn t)) ≤
        Matrix.quadForm P (idError (x_d 0) (x_nn 0)) * Real.exp (-α * t) +
          (c0_sup / α) * (1 - Real.exp (-α * t)) :=
    fun _ ht ↦ quadForm_idError_exp_decay_of_assumptions hA1 hA3 hxd_c1 hu_c1 hndae hxa hdnn ht
  let env : ℝ → ℝ := fun t ↦
    100 * (Real.sqrt ((Matrix.quadForm P (idError (x_d 0) (x_nn 0)) * Real.exp (-α * t) +
      (c0_sup / α) * (1 - Real.exp (-α * t))) / lam) / m_x)
  have henv_tendsto : Tendsto env atTop (𝓝 (100 * (Real.sqrt (c0_sup / (lam * α)) / m_x))) :=
    ((tendsto_sqrt_quadForm_decay_envelope hα hlam).div_const m_x).const_mul 100
  have hle : ∀ᶠ t in atTop, relativeErrorPercent (x_d t) (x_nn t) ≤ env t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hnorm_le := norm_le_sqrt_of_quadForm_exp_decay hA3.posDef_P hdecay ht
    rw [idError_def] at hnorm_le
    have hdiv1 := div_le_div_of_nonneg_left (norm_nonneg (x_d t - x_nn t)) hmx_pos (hmx t ht)
    have hdiv2 := div_le_div_of_nonneg_right hnorm_le hmx_pos.le
    dsimp [relativeErrorPercent, env] at hdiv1 hdiv2 ⊢
    linarith [hdiv1.trans hdiv2]
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ relativeErrorPercent (x_d t) (x_nn t)) :=
    isCoboundedUnder_le_of_le atTop fun t ↦ relativeErrorPercent_nonneg (x_d t) (x_nn t)
  exact (limsup_le_limsup hle hcob henv_tendsto.isBoundedUnder_le).trans henv_tendsto.limsup_eq.le

namespace PowerSystemNDAE

variable {n_d n_a m n_f n_g : ℕ} (sys : PowerSystemNDAE n_d n_a m n_f n_g)

/-- Dynamic vector field with trained FNN algebraic estimator $x_a = \hat{\ell}(x_d)$:
$\dot{x}_d = A_d x_d + C_d f(x_d, \hat{\ell}(x_d)) + B u + w_0 h$. -/
noncomputable def fnnSubstitutedField
    (ellHat : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a))
    (x_d : EuclideanSpace ℝ (Fin n_d)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n_d) := sys.tildeF x_d (ellHat x_d) u

theorem fnnSubstitutedField_def
    (ellHat : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a))
    (x_d : EuclideanSpace ℝ (Fin n_d)) (u : EuclideanSpace ℝ (Fin m)) :
    sys.fnnSubstitutedField ellHat x_d u =
      Matrix.toEuclideanLin sys.matAd x_d +
        Matrix.toEuclideanLin sys.matCd (sys.f x_d (ellHat x_d)) +
        Matrix.toEuclideanLin sys.matB u + sys.w0 • sys.h := by
  rw [fnnSubstitutedField, tildeF_apply]

@[simp, grind =] theorem fnnSubstitutedField_apply
    (ellHat : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a))
    (x_d : EuclideanSpace ℝ (Fin n_d)) (u : EuclideanSpace ℝ (Fin m)) :
    sys.fnnSubstitutedField ellHat x_d u =
      Matrix.toEuclideanLin sys.matAd x_d +
        Matrix.toEuclideanLin sys.matCd (sys.f x_d (ellHat x_d)) +
        Matrix.toEuclideanLin sys.matB u + sys.w0 • sys.h := by
  rw [fnnSubstitutedField_def]

/-- Discrepancy between the exact reduced NODE ($x_a = \ell(x_d)$) and the FNN-substituted dynamic
equation ($x_a = \hat{\ell}(x_d)$) when $x_a \mapsto f(x_d, x_a)$ is $K_f$-Lipschitz. -/
theorem norm_reducedNODEField_sub_fnnSubstitutedField_le
    (ℓ ellHat : EuclideanSpace ℝ (Fin n_d) → EuclideanSpace ℝ (Fin n_a))
    (x_d : EuclideanSpace ℝ (Fin n_d)) (u : EuclideanSpace ℝ (Fin m))
    {K_f : NNReal} (hf : LipschitzWith K_f (sys.f x_d)) :
    ‖sys.reducedNODEField ℓ x_d u - sys.fnnSubstitutedField ellHat x_d u‖ ≤
      ‖(Matrix.toEuclideanLin sys.matCd).toContinuousLinearMap‖ * (K_f : ℝ) *
        ‖ℓ x_d - ellHat x_d‖ := by
  have hsub : sys.reducedNODEField ℓ x_d u - sys.fnnSubstitutedField ellHat x_d u =
      Matrix.toEuclideanLin sys.matCd (sys.f x_d (ℓ x_d) - sys.f x_d (ellHat x_d)) := by
    simp only [reducedNODEField_apply, fnnSubstitutedField_apply, tildeF_apply, map_sub]; abel
  rw [hsub]
  have h1 := norm_toEuclideanLin_le sys.matCd (sys.f x_d (ℓ x_d) - sys.f x_d (ellHat x_d))
  have h2 := mul_le_mul_of_nonneg_left (hf.norm_sub_le (ℓ x_d) (ellHat x_d))
    (norm_nonneg (Matrix.toEuclideanLin sys.matCd).toContinuousLinearMap)
  linarith [h1.trans h2]

end PowerSystemNDAE

/-! ### Section 4: Nonlinear IEEE 9-Bus Benchmark ($n_d = 12, n_a = 24$) -/

/-- Dynamic state dimension $n_d = 12$ of the IEEE 9-bus power system model. -/
abbrev ieee9BusDynamicDim : ℕ := 12

/-- Algebraic state dimension $n_a = 24$ of the IEEE 9-bus power system model. -/
abbrev ieee9BusAlgebraicDim : ℕ := 24

private noncomputable def ieee9BusAlgNonlin (x_d : EuclideanSpace ℝ (Fin 12)) :
    EuclideanSpace ℝ (Fin 24) :=
  WithLp.toLp 2 (fun j : Fin 24 ↦ Fin.addCases (fun i : Fin 12 ↦ Real.sin (x_d i))
    (fun _ : Fin 12 ↦ (0 : ℝ)) j)

private noncomputable def ieee9BusDynNonlin (x_d : EuclideanSpace ℝ (Fin 12))
    (x_a : EuclideanSpace ℝ (Fin 24)) : EuclideanSpace ℝ (Fin 12) :=
  WithLp.toLp 2 (fun i : Fin 12 ↦ Real.sin (x_d i) + Real.sin (x_a (Fin.castAdd 12 i)))

/-- Nonlinear IEEE 9-bus ($n_d = 12, n_a = 24$) power system NDAE with sinusoidal swing-angle
dynamic coupling $f(x_d, x_a)$, nonlinear power-flow equations $g(x_d, x_a)$, $f(0, 0) = 0$,
$g(0, 0) = 0$, and nonzero synchronous speed $w_0 = 1$, $h \ne 0$. -/
noncomputable def ieee9BusNDAE : PowerSystemNDAE 12 24 3 12 24 where
  matAd := -((3 : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ))
  matCd := (1 / 4 : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ)
  matB := 0
  matAa := 1
  matCa := (1 / 4 : ℝ) • (1 : Matrix (Fin 24) (Fin 24) ℝ)
  w0 := 1
  h := (1 / 4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  f := ieee9BusDynNonlin
  g x_d _ := ieee9BusAlgNonlin x_d

/-- Explicit index-1 algebraic solver $\ell(x_d) = -A_a^{-1} C_a g_0(x_d)$ for `ieee9BusNDAE`. -/
noncomputable def ieee9BusSolver : EuclideanSpace ℝ (Fin 12) → EuclideanSpace ℝ (Fin 24) :=
  ieee9BusNDAE.explicitAlgebraicSolver ieee9BusAlgNonlin

/-- `ieee9BusSolver` satisfies $\tilde{g}(x_d, \ell(x_d)) = 0$ for all
$x_d \in \mathbb{R}^{12}$. -/
theorem isAlgebraicSolver_ieee9BusSolver :
    ieee9BusNDAE.IsAlgebraicSolver ieee9BusSolver :=
  ieee9BusNDAE.isAlgebraicSolver_explicitAlgebraicSolver ieee9BusAlgNonlin
    (fun _ _ ↦ rfl) isUnit_one

/-- Concrete nonlinear 12-state DNN model with sinusoidal activation $\rho$ and input map $\gamma$
on the IEEE 9-bus dynamic state space $\mathbb{R}^{12}$. -/
noncomputable def ieee9BusDNN : DifferentialNN 12 3 12 3 where
  matAnn := -((3 : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ))
  matBnn := (1 / 4 : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ)
  matCnn := Matrix.of fun (_ : Fin 12) (_ : Fin 3) ↦ (1 / 4 : ℝ)
  rho x := WithLp.toLp 2 (fun i : Fin 12 ↦ Real.sin (x i))
  gamma u := WithLp.toLp 2 (fun j : Fin 3 ↦ Real.sin (u j))

private theorem lipschitzWith_sin_euclid (n : ℕ) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 (fun i : Fin n ↦ Real.sin (x i))) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  rw [NNReal.coe_one, one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsin := Real.abs_sin_sub_sin_le (x i) (y i)
  have hsq : |Real.sin (x i) - Real.sin (y i)| ^ 2 ≤ |x i - y i| ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hsin 2
  simpa only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs] using hsq

private theorem norm_sin_euclid_le (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (fun i : Fin n ↦ Real.sin (x i))‖ ≤ Real.sqrt n := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  have hsum : (∑ i : Fin n, ‖Real.sin (x i)‖ ^ 2) ≤ ∑ _i : Fin n, (1 : ℝ) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : |Real.sin (x i)| ^ 2 ≤ 1 := by
      nlinarith [Real.abs_sin_le_one (x i), abs_nonneg (Real.sin (x i))]
    simpa only [Real.norm_eq_abs, sq_abs] using h1
  simpa using hsum

private theorem norm_ieee9BusDynNonlin_le (x_d : EuclideanSpace ℝ (Fin 12))
    (x_a : EuclideanSpace ℝ (Fin 24)) :
    ‖ieee9BusDynNonlin x_d x_a‖ ≤ 8 := by
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ i : Fin 12, ‖(ieee9BusDynNonlin x_d x_a) i‖ ^ 2)
    _ ≤ Real.sqrt (12 * 4) := by
      apply Real.sqrt_le_sqrt
      have hsum : (∑ i : Fin 12, ‖(ieee9BusDynNonlin x_d x_a) i‖ ^ 2) ≤
          ∑ _i : Fin 12, (4 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have htri : |Real.sin (x_d i) + Real.sin (x_a (Fin.castAdd 12 i))| ≤ 2 := by
          linarith [abs_add_le (Real.sin (x_d i)) (Real.sin (x_a (Fin.castAdd 12 i))),
            Real.abs_sin_le_one (x_d i), Real.abs_sin_le_one (x_a (Fin.castAdd 12 i))]
        have h4 : |Real.sin (x_d i) + Real.sin (x_a (Fin.castAdd 12 i))| ^ 2 ≤ 4 := by
          nlinarith [abs_nonneg (Real.sin (x_d i) + Real.sin (x_a (Fin.castAdd 12 i)))]
        simpa only [ieee9BusDynNonlin, Real.norm_eq_abs, sq_abs] using h4
      simpa using hsum
    _ ≤ Real.sqrt 64 := Real.sqrt_le_sqrt (by norm_num)
    _ = 8 := by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem lipschitzWith_ieee9BusReducedField :
    LipschitzWith 4 (fun x : EuclideanSpace ℝ (Fin 12) ↦
      ieee9BusNDAE.reducedNODEField ieee9BusSolver x 0) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  rw [NNReal.coe_ofNat]
  have hdiff : ieee9BusNDAE.reducedNODEField ieee9BusSolver x 0 -
      ieee9BusNDAE.reducedNODEField ieee9BusSolver y 0 =
      -((3 : ℝ) • (x - y)) + (1 / 4 : ℝ) •
        (ieee9BusDynNonlin x (ieee9BusSolver x) - ieee9BusDynNonlin y (ieee9BusSolver y)) := by
    ext i
    simp [PowerSystemNDAE.reducedNODEField_apply, PowerSystemNDAE.tildeF_apply, ieee9BusNDAE,
      Matrix.toEuclideanLin]
    ring
  have hnonlin : ‖ieee9BusDynNonlin x (ieee9BusSolver x) -
      ieee9BusDynNonlin y (ieee9BusSolver y)‖ ≤ 4 * ‖x - y‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    have hmul : 4 * Real.sqrt (∑ i : Fin 12, ‖(x - y) i‖ ^ 2) =
        Real.sqrt (16 * ∑ i : Fin 12, ‖(x - y) i‖ ^ 2) := by
      rw [Real.sqrt_mul (by norm_num),
        show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [hmul]
    apply Real.sqrt_le_sqrt
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsolver : ∀ z : EuclideanSpace ℝ (Fin 12),
        ieee9BusSolver z (Fin.castAdd 12 i) = -(1 / 4 : ℝ) * Real.sin (z i) := by
      intro z
      simp [ieee9BusSolver, PowerSystemNDAE.explicitAlgebraicSolver_apply, ieee9BusNDAE,
        ieee9BusAlgNonlin, Matrix.toEuclideanLin]
    have hs1 := Real.abs_sin_sub_sin_le (x i) (y i)
    have hs2 := Real.abs_sin_sub_sin_le (ieee9BusSolver x (Fin.castAdd 12 i))
      (ieee9BusSolver y (Fin.castAdd 12 i))
    rw [hsolver x, hsolver y] at hs2
    have harg : |-(1 / 4 : ℝ) * Real.sin (x i) - -(1 / 4 : ℝ) * Real.sin (y i)| ≤
        (1 / 4 : ℝ) * |x i - y i| := by
      have : -(1 / 4 : ℝ) * Real.sin (x i) - -(1 / 4 : ℝ) * Real.sin (y i) =
          -(1 / 4 : ℝ) * (Real.sin (x i) - Real.sin (y i)) := by ring
      rw [this, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact mul_le_mul_of_nonneg_left hs1 (by norm_num)
    have hs2' : |Real.sin (-(1 / 4 : ℝ) * Real.sin (x i)) -
        Real.sin (-(1 / 4 : ℝ) * Real.sin (y i))| ≤ (1 / 4 : ℝ) * |x i - y i| :=
      hs2.trans harg
    have hcoord : |(ieee9BusDynNonlin x (ieee9BusSolver x) -
        ieee9BusDynNonlin y (ieee9BusSolver y)) i| ≤ 2 * |(x - y) i| := by
      calc
        |(ieee9BusDynNonlin x (ieee9BusSolver x) -
            ieee9BusDynNonlin y (ieee9BusSolver y)) i|
          = |(Real.sin (x.ofLp i) - Real.sin (y.ofLp i)) +
              (Real.sin (-(1 / 4 : ℝ) * Real.sin (x.ofLp i)) -
                Real.sin (-(1 / 4 : ℝ) * Real.sin (y.ofLp i)))| := by
              simp only [ieee9BusDynNonlin, WithLp.ofLp_sub, Pi.sub_apply, hsolver x, hsolver y]
              congr 1; ring
        _ ≤ |Real.sin (x.ofLp i) - Real.sin (y.ofLp i)| +
              |Real.sin (-(1 / 4 : ℝ) * Real.sin (x.ofLp i)) -
                Real.sin (-(1 / 4 : ℝ) * Real.sin (y.ofLp i))| := abs_add_le _ _
        _ ≤ |x.ofLp i - y.ofLp i| + (1 / 4 : ℝ) * |x.ofLp i - y.ofLp i| := add_le_add hs1 hs2'
        _ ≤ 2 * |x.ofLp i - y.ofLp i| := by linarith [abs_nonneg (x.ofLp i - y.ofLp i)]
        _ = 2 * |(x - y) i| := rfl
    have hsq : |(ieee9BusDynNonlin x (ieee9BusSolver x) -
        ieee9BusDynNonlin y (ieee9BusSolver y)) i| ^ 2 ≤ (2 * |(x - y) i|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hcoord 2
    simp only [Real.norm_eq_abs, sq_abs] at hsq ⊢
    linarith [show (2 * |(x - y) i|) ^ 2 = 4 * |(x - y) i| ^ 2 by ring, sq_abs ((x - y) i),
      sq_nonneg ((x - y) i)]
  rw [hdiff]
  have htri := norm_add_le (-((3 : ℝ) • (x - y)))
    ((1 / 4 : ℝ) • (ieee9BusDynNonlin x (ieee9BusSolver x) -
      ieee9BusDynNonlin y (ieee9BusSolver y)))
  rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at htri
  linarith

private theorem ieee9Bus_f_zero : ieee9BusNDAE.f 0 0 = 0 := by
  ext i; simp [ieee9BusNDAE, ieee9BusDynNonlin]

private theorem ieee9Bus_g_zero : ieee9BusNDAE.g 0 0 = 0 := by
  ext j
  simp only [ieee9BusNDAE, ieee9BusAlgNonlin, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply,
    Real.sin_zero, Fin.addCases]
  split_ifs <;> simp

private theorem norm_ieee9Bus_matCnn_gamma_le (u : EuclideanSpace ℝ (Fin 3)) :
    ‖Matrix.toEuclideanLin ieee9BusDNN.matCnn (ieee9BusDNN.gamma u)‖ ≤ 3 := by
  have hvec : Matrix.toEuclideanLin ieee9BusDNN.matCnn (ieee9BusDNN.gamma u) =
      (1 / 4 : ℝ) • WithLp.toLp 2 (fun _i : Fin 12 ↦
        ∑ j : Fin 3, Real.sin (u j)) := by
    ext i
    simp [ieee9BusDNN, Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec, dotProduct,
      Finset.mul_sum]
  rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
    EuclideanSpace.norm_eq]
  have hsq : Real.sqrt (∑ _i : Fin 12, ‖∑ j : Fin 3, Real.sin (u j)‖ ^ 2) ≤ 12 := by
    rw [show (12 : ℝ) = Real.sqrt 144 by
      rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    have hsum : (∑ _i : Fin 12, ‖∑ j : Fin 3, Real.sin (u j)‖ ^ 2) ≤
        ∑ _i : Fin 12, (9 : ℝ) := by
      refine Finset.sum_le_sum fun _ _ ↦ ?_
      have habs : |∑ j : Fin 3, Real.sin (u j)| ≤ 3 := by
        rw [Fin.sum_univ_three]
        linarith [abs_add_le (Real.sin (u 0) + Real.sin (u 1)) (Real.sin (u 2)),
          abs_add_le (Real.sin (u 0)) (Real.sin (u 1)),
          Real.abs_sin_le_one (u 0), Real.abs_sin_le_one (u 1),
          Real.abs_sin_le_one (u 2)]
      have hsq9 : |∑ j : Fin 3, Real.sin (u j)| ^ 2 ≤ 9 := by
        nlinarith [abs_nonneg (∑ j : Fin 3, Real.sin (u j))]
      simpa only [Real.norm_eq_abs, sq_abs] using hsq9
    have h12 : (∑ _i : Fin 12, (9 : ℝ)) = 108 := by norm_num
    linarith
  linarith

private theorem ieee9Bus_assumption1 :
    Assumption1 ieee9BusNDAE ieee9BusDNN ieee9BusSolver
      (-((3 : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ))) 1 1
      (fun _ _ _ ↦ 98) (fun _ _ _ ↦ 1) 98 1 := by
  let A : Matrix (Fin 12) (Fin 12) ℝ := -((3 : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ))
  let I12 : Matrix (Fin 12) (Fin 12) ℝ := 1
  have hphi_bound : ∀ (x : ℝ → EuclideanSpace ℝ (Fin 12)) (u : ℝ → EuclideanSpace ℝ (Fin 3))
      (t : ℝ) (e : EuclideanSpace ℝ (Fin 12)),
      Matrix.quadForm I12 (phi ieee9BusNDAE ieee9BusDNN ieee9BusSolver A e (x t) (u t)) ≤
        98 + 1 * Matrix.quadForm I12 e := by
    intro x u t e
    have hphi0 : ‖phi0 ieee9BusNDAE ieee9BusDNN ieee9BusSolver (x t) (u t)‖ ≤ 7 := by
      have heq : phi0 ieee9BusNDAE ieee9BusDNN ieee9BusSolver (x t) (u t) =
          (1 / 4 : ℝ) • ieee9BusDynNonlin (x t) (ieee9BusSolver (x t)) +
            ieee9BusNDAE.w0 • ieee9BusNDAE.h -
            (1 / 4 : ℝ) • ieee9BusDNN.rho (x t) -
            Matrix.toEuclideanLin ieee9BusDNN.matCnn (ieee9BusDNN.gamma (u t)) := by
        ext i
        simp [phi0_def, ieee9BusNDAE, ieee9BusDNN, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          mulVec, dotProduct]
      have h1 : ‖(1 / 4 : ℝ) • ieee9BusDynNonlin (x t) (ieee9BusSolver (x t))‖ ≤ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        linarith [norm_ieee9BusDynNonlin_le (x t) (ieee9BusSolver (x t))]
      have hwh : ‖ieee9BusNDAE.w0 • ieee9BusNDAE.h‖ ≤ 1 := by
        simp [ieee9BusNDAE, norm_smul, PiLp.norm_single]
        norm_num
      have h2 : ‖(1 / 4 : ℝ) • ieee9BusDNN.rho (x t)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        have hsq : Real.sqrt 12 ≤ 4 := by
          rw [show (4 : ℝ) = Real.sqrt 16 by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num)
        have hrho := norm_sin_euclid_le 12 (x t)
        dsimp [ieee9BusDNN] at hrho ⊢
        linarith
      have h3 := norm_ieee9Bus_matCnn_gamma_le (u t)
      rw [heq]
      linarith [norm_sub_le ((1 / 4 : ℝ) • ieee9BusDynNonlin (x t) (ieee9BusSolver (x t)) +
        ieee9BusNDAE.w0 • ieee9BusNDAE.h - (1 / 4 : ℝ) • ieee9BusDNN.rho (x t))
        (Matrix.toEuclideanLin ieee9BusDNN.matCnn (ieee9BusDNN.gamma (u t))),
        norm_sub_le ((1 / 4 : ℝ) • ieee9BusDynNonlin (x t) (ieee9BusSolver (x t)) +
          ieee9BusNDAE.w0 • ieee9BusNDAE.h) ((1 / 4 : ℝ) • ieee9BusDNN.rho (x t)),
        norm_add_le ((1 / 4 : ℝ) • ieee9BusDynNonlin (x t) (ieee9BusSolver (x t)))
          (ieee9BusNDAE.w0 • ieee9BusNDAE.h)]
    have hphi1 : ‖phi1 ieee9BusDNN A e (x t)‖ ≤ (1 / 4 : ℝ) * ‖e‖ := by
      have heq : phi1 ieee9BusDNN A e (x t) =
          (1 / 4 : ℝ) • (ieee9BusDNN.rho (x t) - ieee9BusDNN.rho (x t - e)) := by
        ext i; simp [phi1_def, ieee9BusDNN, A, Matrix.toEuclideanLin]; ring
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have hlip := (lipschitzWith_sin_euclid 12).norm_sub_le (x t) (x t - e)
      rw [NNReal.coe_one, one_mul, sub_sub_cancel] at hlip
      exact mul_le_mul_of_nonneg_left hlip (by norm_num)
    have hbase := quadForm_phi_le ieee9BusNDAE ieee9BusDNN ieee9BusSolver A I12 e (x t) (u t)
    have hnormI : ‖(Matrix.toEuclideanLin I12).toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simp [I12, Matrix.toEuclideanLin]
    have hphi0_sq : ‖phi0 ieee9BusNDAE ieee9BusDNN ieee9BusSolver (x t) (u t)‖ ^ 2 ≤ 49 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hphi0 2; linarith
    have hphi1_sq : ‖phi1 ieee9BusDNN A e (x t)‖ ^ 2 ≤ (1 / 16 : ℝ) * ‖e‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hphi1 2
      linarith [show ((1 / 4 : ℝ) * ‖e‖) ^ 2 = (1 / 16 : ℝ) * ‖e‖ ^ 2 by ring]
    have hKe : Matrix.quadForm I12 e = ‖e‖ ^ 2 := quadForm_one e
    have hnnL : 0 ≤ ‖(Matrix.toEuclideanLin I12).toContinuousLinearMap‖ := norm_nonneg _
    have h1 : 2 * ‖(Matrix.toEuclideanLin I12).toContinuousLinearMap‖ *
        ‖phi0 ieee9BusNDAE ieee9BusDNN ieee9BusSolver (x t) (u t)‖ ^ 2 ≤ 98 := by nlinarith
    have h2 : 2 * ‖(Matrix.toEuclideanLin I12).toContinuousLinearMap‖ *
        ‖phi1 ieee9BusDNN A e (x t)‖ ^ 2 ≤ 1 * Matrix.quadForm I12 e := by
      rw [hKe]; nlinarith [sq_nonneg ‖e‖]
    linarith
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one, fun _ _ _ _ _ _ ↦ by norm_num,
    fun _ _ _ _ _ _ ↦ zero_lt_one, ?_, ?_, fun x u t e _ _ _ ↦ hphi_bound x u t e⟩
  · exact ⟨fun r ⟨_, _, _, _, _, _, hr⟩ ↦ hr.le, fun b hb ↦ hb ⟨_, _, 0,
      isC1OnNonneg_zero 12, isC1OnNonneg_zero 3, le_rfl, rfl⟩⟩
  · exact ⟨fun r ⟨_, _, _, _, _, _, hr⟩ ↦ hr.le, fun b hb ↦ hb ⟨_, _, 0,
      isC1OnNonneg_zero 12, isC1OnNonneg_zero 3, le_rfl, rfl⟩⟩

private theorem ieee9Bus_assumption2 :
    Assumption2 ieee9BusNDAE ieee9BusDNN ieee9BusSolver :=
  { lipschitz_rho := ⟨1, lipschitzWith_sin_euclid 12⟩
    bounded_gamma := fun u _ _ ↦
      ⟨Real.sqrt 3, Real.sqrt_nonneg _, fun t _ ↦ norm_sin_euclid_le 3 (u t)⟩
    bounded_f_on_c1 := bounded_f_on_c1_of_global_bound ieee9BusNDAE ieee9BusSolver
      ⟨8, by norm_num, fun x ↦ norm_ieee9BusDynNonlin_le x (ieee9BusSolver x)⟩ }

private theorem ieee9Bus_assumption3 :
    Assumption3 (-((3 : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ))) 1 1 1 1 1 := by
  let A : Matrix (Fin 12) (Fin 12) ℝ := -((3 : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ))
  let I12 : Matrix (Fin 12) (Fin 12) ℝ := 1
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one, ?_⟩
  have hmat : -(Aᵀ * I12 + I12 * A + I12 * I12⁻¹ * I12 + (1 : ℝ) • I12 + I12) =
      (3 : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ) := by ext i j; simp [A, I12]; ring
  rw [hmat]; exact Matrix.PosSemidef.one.smul (by norm_num)

private theorem ieee9Bus_dnn_zero_sol :
    ieee9BusDNN.IsSolutionOn (Set.Ici 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  rw [DifferentialNN.isSolutionOn_iff]; intro t _
  have hvf : ieee9BusDNN.vectorField 0 0 = 0 := by
    ext i; simp [DifferentialNN.vectorField_apply, ieee9BusDNN, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, mulVec, dotProduct]
  rw [hvf]; exact hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 12))

private noncomputable def ieee9BusFlow (x₀ : EuclideanSpace ℝ (Fin 12)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 12) :=
  TauCeti.flowOfLipschitz
    (fun x ↦ ieee9BusNDAE.reducedNODEField ieee9BusSolver x 0)
    lipschitzWith_ieee9BusReducedField t x₀

private theorem ieee9BusFlow_props (x₀ : EuclideanSpace ℝ (Fin 12)) :
    Continuous (ieee9BusFlow x₀) ∧
    ieee9BusFlow x₀ 0 = x₀ ∧
    IsC1OnNonneg (ieee9BusFlow x₀) ∧
    ieee9BusNDAE.IsNDAESolutionOn (Set.Ici 0) (ieee9BusFlow x₀)
      (fun t ↦ ieee9BusSolver (ieee9BusFlow x₀ t)) (fun _ ↦ 0) := by
  have hcont : Continuous (ieee9BusFlow x₀) :=
    (TauCeti.isIntegralCurve_flowOfLipschitz lipschitzWith_ieee9BusReducedField x₀).continuous
  have hderiv : ∀ t : ℝ, HasDerivAt (ieee9BusFlow x₀)
      (ieee9BusNDAE.reducedNODEField ieee9BusSolver (ieee9BusFlow x₀ t) 0) t := fun t ↦
    TauCeti.hasDerivAt_flowOfLipschitz lipschitzWith_ieee9BusReducedField x₀ t
  have hc1 : IsC1OnNonneg (ieee9BusFlow x₀) :=
    isC1OnNonneg_of_hasDerivAt hderiv (lipschitzWith_ieee9BusReducedField.continuous.comp hcont)
  have hred : ieee9BusNDAE.IsReducedNODESolutionOn ieee9BusSolver (Set.Ici 0)
      (ieee9BusFlow x₀) (fun _ ↦ 0) := by
    rw [PowerSystemNDAE.isReducedNODESolutionOn_iff]; intro t _; exact hderiv t
  have hndae : ieee9BusNDAE.IsNDAESolutionOn (Set.Ici 0) (ieee9BusFlow x₀)
      (fun t ↦ ieee9BusSolver (ieee9BusFlow x₀ t)) (fun _ ↦ 0) :=
    (ieee9BusNDAE.isNDAESolutionOn_iff_isReducedNODESolutionOn isAlgebraicSolver_ieee9BusSolver
      (fun _ _ ↦ rfl)).mpr hred
  exact ⟨hcont, by simp [ieee9BusFlow], hc1, hndae⟩

/-! ### Section 3.4 (Errata): Nonlinear Counterexample to Unguarded Eq. (7) -/

/-- **Counterexample to the Unconditional Second Inequality of Eq. (7)**:
There exist a genuinely nonlinear multi-dimensional ($n_d = 12, n_a = 24$) power-system NDAE
(satisfying $f(0, 0) = 0$, $g(0, 0) = 0$, $w_0 \ne 0$, $h \ne 0$), a nonlinear DNN model, an
index-1 algebraic solver $\ell$, trajectories $(x_d, x_a, x_{nn}, u)$, and matrices (with $A$
Hurwitz-stable) satisfying all of `Assumption1`, `Assumption2`, and `Assumption3`, for which:
1. the middle-to-right inequality of Eq. (7) fails for **every** $t \ge 0$,
2. the outer inequality $\lambda_{\min}(P)\|e(t)\|^2 \le c^0 / \lambda_{\min}(\tilde{W})$ fails
   both at $t = 0$ and at a strictly positive time $t > 0$, and
3. the strict lower bound $0 < e^{-\alpha \cdot 0}(e^{\alpha \cdot 0} - 1)$ fails at $t = 0$. -/
theorem final_ineq_uniform_bound_counterexample :
    ∃ (sys : PowerSystemNDAE 12 24 3 12 24) (dnn : DifferentialNN 12 3 12 3)
      (ℓ : EuclideanSpace ℝ (Fin 12) → EuclideanSpace ℝ (Fin 24))
      (A L K P W : Matrix (Fin 12) (Fin 12) ℝ)
      (c_0 c_1 : (ℝ → EuclideanSpace ℝ (Fin 12)) → (ℝ → EuclideanSpace ℝ (Fin 3)) → ℝ → ℝ)
      (c0_sup c1_sup : ℝ)
      (x_d x_nn : ℝ → EuclideanSpace ℝ (Fin 12)) (x_a : ℝ → EuclideanSpace ℝ (Fin 24))
      (u : ℝ → EuclideanSpace ℝ (Fin 3))
      (_ : Assumption1 sys dnn ℓ A L K c_0 c_1 c0_sup c1_sup)
      (_ : Assumption2 sys dnn ℓ) (hA3 : Assumption3 A L K P W c1_sup),
      let α := (isHermitian_tildeW hA3.posDef_P hA3.posDef_W).minEigenvalue
      sys.f 0 0 = 0 ∧ sys.g 0 0 = 0 ∧ A.IsHurwitzStable ∧
      sys.IsAlgebraicSolver ℓ ∧ IsC1OnNonneg x_d ∧ IsC1OnNonneg u ∧
      sys.IsNDAESolutionOn (Set.Ici 0) x_d x_a u ∧ (∀ t ≥ 0, x_a t = ℓ (x_d t)) ∧
      dnn.IsSolutionOn (Set.Ici 0) x_nn u ∧
      (∀ t ≥ 0, ¬ (lyapunovV P (idError (x_d 0) (x_nn 0)) * Real.exp (-α * t) +
          (c0_sup / α) * Real.exp (-α * t) * (Real.exp (α * t) - 1) ≤ c0_sup / α)) ∧
      ¬ (hA3.posDef_P.isHermitian.minEigenvalue * ‖idError (x_d 0) (x_nn 0)‖ ^ 2 ≤ c0_sup / α) ∧
      (∃ t > 0, ¬ (hA3.posDef_P.isHermitian.minEigenvalue * ‖idError (x_d t) (x_nn t)‖ ^ 2 ≤
          c0_sup / α)) ∧
      ¬ (0 < Real.exp (-(α * 0)) * (Real.exp (α * 0) - 1)) := by
  let A : Matrix (Fin 12) (Fin 12) ℝ := -((3 : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ))
  let I12 : Matrix (Fin 12) (Fin 12) ℝ := 1
  let x₀ : EuclideanSpace ℝ (Fin 12) := (10 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  let x_d : ℝ → EuclideanSpace ℝ (Fin 12) := ieee9BusFlow x₀
  let x_a : ℝ → EuclideanSpace ℝ (Fin 24) := fun t ↦ ieee9BusSolver (x_d t)
  obtain ⟨hxd_cont, hx0, hxd_c1, hndae⟩ := ieee9BusFlow_props x₀
  have hA1 := ieee9Bus_assumption1
  have hA2 := ieee9Bus_assumption2
  have hA3 := ieee9Bus_assumption3
  have hHurwitz : A.IsHurwitzStable :=
    hA3.isHurwitzStable Matrix.PosDef.one Matrix.PosDef.one (by norm_num)
  have hlamP : hA3.posDef_P.isHermitian.minEigenvalue = 1 := Matrix.IsHermitian.minEigenvalue_one
  have htildeW_eq : tildeW I12 I12 = I12 := by
    rw [tildeW_def, show I12⁻¹ = I12 from inv_one, show CFC.sqrt I12 = I12 from CFC.sqrt_one]
    simp [I12]
  have hlamW : (isHermitian_tildeW hA3.posDef_P hA3.posDef_W).minEigenvalue = 1 := by
    rw [Matrix.IsHermitian.minEigenvalue_congr htildeW_eq _ Matrix.isHermitian_one]
    exact Matrix.IsHermitian.minEigenvalue_one
  have hnorm0 : ‖idError (x_d 0) (0 : EuclideanSpace ℝ (Fin 12))‖ = 10 := by
    rw [idError_def, sub_zero]
    change ‖ieee9BusFlow x₀ 0‖ = 10
    rw [hx0, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 10), PiLp.norm_single]
    norm_num
  have hV0 : lyapunovV I12 (idError (x_d 0) (0 : EuclideanSpace ℝ (Fin 12))) = 100 := by
    rw [lyapunovV_def, quadForm_one, hnorm0]; norm_num
  have hpos_t :
      ∃ t > 0, ¬ (1 * ‖idError (x_d t) (0 : EuclideanSpace ℝ (Fin 12))‖ ^ 2 ≤ 98 / 1) := by
    have hcont_f :
        Continuous (fun t : ℝ ↦ ‖idError (x_d t) (0 : EuclideanSpace ℝ (Fin 12))‖ ^ 2) := by
      simp only [idError_def, sub_zero]
      exact hxd_cont.norm.pow 2
    have htend : Tendsto (fun t : ℝ ↦ ‖idError (x_d t) (0 : EuclideanSpace ℝ (Fin 12))‖ ^ 2)
        (𝓝 0) (𝓝 100) := by
      have h0 := hcont_f.tendsto 0
      rwa [hnorm0, show (10 : ℝ) ^ 2 = 100 by norm_num] at h0
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
        (98 : ℝ) < ‖idError (x_d t) (0 : EuclideanSpace ℝ (Fin 12))‖ ^ 2 :=
      htend.eventually (Ioi_mem_nhds (by norm_num))
    rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
    refine ⟨δ / 2, half_pos hδ, ?_⟩
    have hgt := hball (y := δ / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
    linarith
  refine ⟨ieee9BusNDAE, ieee9BusDNN, ieee9BusSolver, A, I12, I12, I12, I12,
    (fun _ _ _ ↦ 98), (fun _ _ _ ↦ 1), 98, 1, x_d, (fun _ ↦ 0), x_a, (fun _ ↦ 0),
    hA1, hA2, hA3, ieee9Bus_f_zero, ieee9Bus_g_zero, hHurwitz,
    isAlgebraicSolver_ieee9BusSolver, hxd_c1, isC1OnNonneg_zero 3,
    hndae, (fun _ _ ↦ rfl), ieee9Bus_dnn_zero_sol, ?_, ?_, ?_, ?_⟩
  · intro t _
    rw [hlamW, hV0]
    have hmul : Real.exp (-(1 : ℝ) * t) * Real.exp ((1 : ℝ) * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have heq : 100 * Real.exp (-(1 : ℝ) * t) +
        98 / 1 * Real.exp (-(1 : ℝ) * t) * (Real.exp ((1 : ℝ) * t) - 1) =
        98 + 2 * Real.exp (-t) := by
      calc 100 * Real.exp (-(1 : ℝ) * t) +
          98 / 1 * Real.exp (-(1 : ℝ) * t) * (Real.exp ((1 : ℝ) * t) - 1)
        _ = 100 * Real.exp (-(1 : ℝ) * t) +
            98 * (Real.exp (-(1 : ℝ) * t) * Real.exp ((1 : ℝ) * t) - Real.exp (-(1 : ℝ) * t)) := by
              ring
        _ = 100 * Real.exp (-(1 : ℝ) * t) + 98 * (1 - Real.exp (-(1 : ℝ) * t)) := by rw [hmul]
        _ = 98 + 2 * Real.exp (-t) := by simp; ring
    rw [heq]; linarith [Real.exp_pos (-t)]
  · rw [hlamP, hlamW, hnorm0]; norm_num
  · simpa only [hlamP, hlamW] using hpos_t
  · simp

/-! ### Section 4: Joint Intended-Domain Non-Vacuity Witnesses -/

/-- **Joint Intended-Domain Non-Vacuity on the IEEE 9-Bus Dimensions ($n_d = 12, n_a = 24$)**:
There exist a genuinely nonlinear 12-dynamic-state, 24-algebraic-state power system NDAE
(with $f(0, 0) = 0$, $g(0, 0) = 0$, $w_0 \ne 0$, $h \ne 0$), an index-1 nonlinear algebraic solver
$\ell$, a 12-state nonlinear DNN model, positive-definite matrices $L, K, P, W$, a Hurwitz matrix
$A$, and global trajectories constructed via `TauCeti.flowOfLipschitz` with $x_d(0) \ne 0$ and
$e(0) \ne 0$ jointly satisfying all hypotheses, non-degenerate `Filter.IsBoundedUnder` error norm,
and the conclusion of `proposition_1_identification_error_bound`. -/
theorem ieee9Bus_joint_nonvacuity :
    ∃ (sys : PowerSystemNDAE 12 24 3 12 24) (dnn : DifferentialNN 12 3 12 3)
      (ℓ : EuclideanSpace ℝ (Fin 12) → EuclideanSpace ℝ (Fin 24))
      (A L K P W : Matrix (Fin 12) (Fin 12) ℝ)
      (c_0 c_1 : (ℝ → EuclideanSpace ℝ (Fin 12)) → (ℝ → EuclideanSpace ℝ (Fin 3)) → ℝ → ℝ)
      (c0_sup c1_sup : ℝ)
      (x_d x_nn : ℝ → EuclideanSpace ℝ (Fin 12)) (x_a : ℝ → EuclideanSpace ℝ (Fin 24))
      (u : ℝ → EuclideanSpace ℝ (Fin 3))
      (_ : Assumption1 sys dnn ℓ A L K c_0 c_1 c0_sup c1_sup)
      (_ : Assumption2 sys dnn ℓ) (hA3 : Assumption3 A L K P W c1_sup),
      sys.f 0 0 = 0 ∧ sys.g 0 0 = 0 ∧ sys.w0 ≠ 0 ∧ sys.h ≠ 0 ∧ A.IsHurwitzStable ∧
      sys.IsAlgebraicSolver ℓ ∧ IsC1OnNonneg x_d ∧ IsC1OnNonneg u ∧
      sys.IsNDAESolutionOn (Set.Ici 0) x_d x_a u ∧ (∀ t ≥ 0, x_a t = ℓ (x_d t)) ∧
      dnn.IsSolutionOn (Set.Ici 0) x_nn u ∧ x_d 0 ≠ 0 ∧ idError (x_d 0) (x_nn 0) ≠ 0 ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun t ↦ ‖idError (x_d t) (x_nn t)‖) ∧
      Filter.limsup (fun t ↦ ‖idError (x_d t) (x_nn t)‖) Filter.atTop ≤
        Real.sqrt
          (c0_sup /
            (hA3.posDef_P.isHermitian.minEigenvalue *
              (isHermitian_tildeW hA3.posDef_P hA3.posDef_W).minEigenvalue)) := by
  let A : Matrix (Fin 12) (Fin 12) ℝ := -((3 : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ))
  let I12 : Matrix (Fin 12) (Fin 12) ℝ := 1
  let x₀ : EuclideanSpace ℝ (Fin 12) := EuclideanSpace.single 0 (1 : ℝ)
  let x_d : ℝ → EuclideanSpace ℝ (Fin 12) := ieee9BusFlow x₀
  let x_a : ℝ → EuclideanSpace ℝ (Fin 24) := fun t ↦ ieee9BusSolver (x_d t)
  obtain ⟨_, hx0, hxd_c1, hndae⟩ := ieee9BusFlow_props x₀
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by
    have h0 : x₀ 0 = 0 := by rw [h]; rfl
    simp [x₀] at h0
  have hh_ne : ieee9BusNDAE.h ≠ 0 := fun h ↦ by
    have h0 : ieee9BusNDAE.h 0 = 0 := by rw [h]; rfl
    simp [ieee9BusNDAE] at h0
  have hA1 := ieee9Bus_assumption1
  have hA2 := ieee9Bus_assumption2
  have hA3 := ieee9Bus_assumption3
  have hHurwitz : A.IsHurwitzStable :=
    hA3.isHurwitzStable Matrix.PosDef.one Matrix.PosDef.one (by norm_num)
  refine ⟨ieee9BusNDAE, ieee9BusDNN, ieee9BusSolver,
    A, I12, I12, I12, I12, (fun _ _ _ ↦ 98), (fun _ _ _ ↦ 1), 98, 1,
    x_d, (fun _ ↦ 0), x_a, (fun _ ↦ 0),
    hA1, hA2, hA3, ieee9Bus_f_zero, ieee9Bus_g_zero, one_ne_zero, hh_ne, hHurwitz,
    isAlgebraicSolver_ieee9BusSolver, hxd_c1, isC1OnNonneg_zero 3,
    hndae, (fun _ _ ↦ rfl), ieee9Bus_dnn_zero_sol,
    by simpa [x_d, hx0] using hx₀_ne,
    by simpa [idError_def, x_d, hx0] using hx₀_ne,
    isBoundedUnder_norm_idError hA1 hA3 hxd_c1 (isC1OnNonneg_zero 3)
      hndae (fun _ _ ↦ rfl) ieee9Bus_dnn_zero_sol,
    proposition_1_identification_error_bound hA1 hA3
      hxd_c1 (isC1OnNonneg_zero 3) hndae (fun _ _ ↦ rfl) ieee9Bus_dnn_zero_sol⟩

private noncomputable def coupledLowerFNN : NeuralNetwork.ANN :=
  ⟨12, 24, NeuralNetwork.ANNChain.cons
    { weight := Matrix.of fun (j : Fin 24) (i : Fin 12) ↦ if (j : ℕ) = (i : ℕ) then 1 else 0
      bias := 0 }
    (NeuralNetwork.ANNChain.single
      { weight := (1 / 2 : ℝ) • (1 : Matrix (Fin 24) (Fin 24) ℝ)
        bias := 0 })⟩

private noncomputable def coupledUpperFNN : NeuralNetwork.ANN :=
  ⟨12 + 24, 12, NeuralNetwork.ANNChain.cons
    { weight := Matrix.of fun (i : Fin 12) (k : Fin (12 + 24)) ↦
        if (k : ℕ) = (i : ℕ) ∨ (k : ℕ) = 12 + (i : ℕ) then 1 else 0
      bias := 0 }
    (NeuralNetwork.ANNChain.single
      { weight := 1
        bias := 0 })⟩

private theorem coupledLowerFNN_inDim : coupledLowerFNN.inDim = 12 := rfl
private theorem coupledLowerFNN_outDim : coupledLowerFNN.outDim = 24 := rfl
private theorem coupledUpperFNN_inDim : coupledUpperFNN.inDim = 12 + 24 := rfl
private theorem coupledUpperFNN_outDim : coupledUpperFNN.outDim = 12 := rfl

private noncomputable def coupledArch : CoupledDNNArchitecture 12 24 3 12 3 :=
  CoupledDNNArchitecture.ofANN
    (-((3 : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ)))
    ((1 / 4 : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ))
    (Matrix.of fun (_ : Fin 12) (_ : Fin 3) ↦ (1 / 4 : ℝ))
    ((1 / 4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ))
    1
    coupledLowerFNN coupledUpperFNN Real.sin
    coupledLowerFNN_inDim coupledLowerFNN_outDim
    coupledUpperFNN_inDim coupledUpperFNN_outDim
    (fun u ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ Real.sin (u j)))

private theorem coupledArch_ellHat_castAdd (x : EuclideanSpace ℝ (Fin 12)) (i : Fin 12) :
    coupledArch.ellHat x (Fin.castAdd 12 i) = (1 / 2 : ℝ) * Real.sin (x i) := by
  simp only [coupledArch, CoupledDNNArchitecture.ofANN_ellHat_apply, coupledLowerFNN,
    NeuralNetwork.ANN.realizeAt_rfl, NeuralNetwork.ANN.realize_mk,
    NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_apply, NeuralNetwork.multidimAct_apply,
    Matrix.smul_mulVec, one_mulVec, Pi.smul_apply, Pi.zero_apply, add_zero, smul_eq_mul,
    WithLp.ofLp_toLp]
  congr 2
  simp only [mulVec, dotProduct, Matrix.of_apply, Fin.val_castAdd]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hbi
    simp [show (i : ℕ) ≠ (b : ℕ) from fun h ↦ hbi (Fin.ext h.symm)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem coupledArch_rhoUpper_apply (x : EuclideanSpace ℝ (Fin 12))
    (y : EuclideanSpace ℝ (Fin 24)) (i : Fin 12) :
    coupledArch.rhoUpper x y i = Real.sin (x i + y (Fin.castAdd 12 i)) := by
  simp only [coupledArch, CoupledDNNArchitecture.ofANN_rhoUpper_apply, coupledUpperFNN,
    NeuralNetwork.ANN.realizeAt_rfl, NeuralNetwork.ANN.realize_mk,
    NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    NeuralNetwork.AffineLayer.eval_apply, NeuralNetwork.multidimAct_apply,
    one_mulVec, Pi.zero_apply, add_zero, WithLp.ofLp_toLp]
  congr 1
  simp only [mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_add, Fin.val_castAdd,
    Fin.val_natAdd]
  have hleft :
      ∑ b : Fin 12,
        (if (b : ℕ) = (i : ℕ) ∨ (b : ℕ) = 12 + (i : ℕ) then (1 : ℝ) else 0) *
          Fin.append x.ofLp y.ofLp (Fin.castAdd 24 b) = x i := by
    rw [Finset.sum_eq_single i]
    · simp [Fin.append_left]
    · intro b _ hbi
      have hne : ¬ ((b : ℕ) = (i : ℕ) ∨ (b : ℕ) = 12 + (i : ℕ)) := by
        rintro (h | h)
        · exact hbi (Fin.ext h)
        · omega
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hright :
      ∑ j : Fin 24,
        (if 12 + (j : ℕ) = (i : ℕ) ∨ 12 + (j : ℕ) = 12 + (i : ℕ) then (1 : ℝ) else 0) *
          Fin.append x.ofLp y.ofLp (Fin.natAdd 12 j) = y (Fin.castAdd 12 i) := by
    rw [Finset.sum_eq_single (Fin.castAdd 12 i : Fin 24)]
    · simp [Fin.append_right]
    · intro j _ hji
      simp only [Fin.append_right, ite_mul, one_mul, zero_mul, ite_eq_right_iff]
      rintro (h | h)
      · omega
      · exact absurd (Fin.ext (by simp; omega)) hji
    · intro hi; exact absurd (Finset.mem_univ (Fin.castAdd 12 i : Fin 24)) hi
  rw [hleft, hright]

private theorem coupledArch_rhoHat_apply (x : EuclideanSpace ℝ (Fin 12)) (i : Fin 12) :
    coupledArch.rhoHat x i = Real.sin (x i + (1 / 2 : ℝ) * Real.sin (x i)) := by
  rw [CoupledDNNArchitecture.rhoHat_apply, coupledArch_rhoUpper_apply,
    coupledArch_ellHat_castAdd]

private theorem norm_coupledArch_rhoHat_le (x : EuclideanSpace ℝ (Fin 12)) :
    ‖coupledArch.rhoHat x‖ ≤ 4 := by
  rw [EuclideanSpace.norm_eq]
  have hsq : Real.sqrt (∑ i : Fin 12, ‖coupledArch.rhoHat x i‖ ^ 2) ≤ Real.sqrt 16 := by
    apply Real.sqrt_le_sqrt
    have hsum : (∑ i : Fin 12, ‖coupledArch.rhoHat x i‖ ^ 2) ≤ ∑ _i : Fin 12, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [coupledArch_rhoHat_apply, Real.norm_eq_abs, sq_abs]
      exact Real.sin_sq_le_one _
    have h12 : (∑ _i : Fin 12, (1 : ℝ)) = 12 := by norm_num
    linarith
  have h4 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

private theorem lipschitzWith_coupledArch_rhoHat :
    LipschitzWith (3 / 2 : NNReal) coupledArch.rhoHat := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have h32 : ((3 / 2 : NNReal) : ℝ) = 3 / 2 := by norm_num
  rw [h32, show (3 / 2 : ℝ) = Real.sqrt (9 / 4) by
    rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9 / 4)]
  apply Real.sqrt_le_sqrt
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord : |(coupledArch.rhoHat x - coupledArch.rhoHat y) i| ≤
      (3 / 2 : ℝ) * |(x - y) i| := by
    change |coupledArch.rhoHat x i - coupledArch.rhoHat y i| ≤ (3 / 2 : ℝ) * |x i - y i|
    rw [coupledArch_rhoHat_apply, coupledArch_rhoHat_apply]
    have hs1 := Real.lipschitzWith_sin.norm_sub_le
      (x i + (1 / 2 : ℝ) * Real.sin (x i)) (y i + (1 / 2 : ℝ) * Real.sin (y i))
    have hs2 := Real.lipschitzWith_sin.norm_sub_le (x i) (y i)
    simp only [NNReal.coe_one, one_mul, Real.norm_eq_abs] at hs1 hs2
    have htri := abs_add_le (x i - y i) ((1 / 2 : ℝ) * (Real.sin (x i) - Real.sin (y i)))
    have harg : (x i + (1 / 2 : ℝ) * Real.sin (x i)) - (y i + (1 / 2 : ℝ) * Real.sin (y i)) =
        (x i - y i) + (1 / 2 : ℝ) * (Real.sin (x i) - Real.sin (y i)) := by ring
    rw [harg] at hs1
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
    linarith
  have hsq : |(coupledArch.rhoHat x - coupledArch.rhoHat y) i| ^ 2 ≤
      ((3 / 2 : ℝ) * |(x - y) i|) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hcoord 2
  simp only [Real.norm_eq_abs, sq_abs] at hsq ⊢
  linarith [show ((3 / 2 : ℝ) * |(x - y) i|) ^ 2 = (9 / 4 : ℝ) * |(x - y) i| ^ 2 by ring,
    sq_abs ((x - y) i)]

private theorem lipschitzWith_coupledArch_vectorField :
    LipschitzWith 4 (fun x ↦ coupledArch.vectorField x 0) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : coupledArch.vectorField x 0 - coupledArch.vectorField y 0 =
      -((3 : ℝ) • (x - y)) + (1 / 4 : ℝ) • (coupledArch.rhoHat x - coupledArch.rhoHat y) := by
    ext i
    simp [CoupledDNNArchitecture.vectorField_apply, coupledArch, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply]
    ring
  rw [hdiff]
  have htri := norm_add_le (-((3 : ℝ) • (x - y)))
    ((1 / 4 : ℝ) • (coupledArch.rhoHat x - coupledArch.rhoHat y))
  have hlip := lipschitzWith_coupledArch_rhoHat.norm_sub_le x y
  have h32 : ((3 / 2 : NNReal) : ℝ) = 3 / 2 := by norm_num
  rw [h32] at hlip
  rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at htri
  rw [show ((4 : NNReal) : ℝ) = 4 by norm_num]
  linarith [norm_nonneg (x - y)]

private theorem coupledArch_assumption1 :
    Assumption1 ieee9BusNDAE coupledArch.toAugmentedDNN ieee9BusSolver
      (-((3 : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ))) 1 1
      (fun _ _ _ ↦ 98) (fun _ _ _ ↦ 1) 98 1 := by
  let A : Matrix (Fin 12) (Fin 12) ℝ := -((3 : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ))
  let I12 : Matrix (Fin 12) (Fin 12) ℝ := 1
  have hC_eq : ∀ u : EuclideanSpace ℝ (Fin 3),
      Matrix.toEuclideanLin coupledArch.toAugmentedDNN.matCnn
          (coupledArch.toAugmentedDNN.gamma u) =
        Matrix.toEuclideanLin ieee9BusDNN.matCnn (ieee9BusDNN.gamma u) +
          ieee9BusNDAE.w0 • ieee9BusNDAE.h := by
    intro u
    ext i
    simp only [coupledArch, ieee9BusDNN, ieee9BusNDAE,
      CoupledDNNArchitecture.toAugmentedDNN_matCnn_apply,
      CoupledDNNArchitecture.toAugmentedDNN_gamma, CoupledDNNArchitecture.ofANN_matCnn,
      CoupledDNNArchitecture.ofANN_h, CoupledDNNArchitecture.ofANN_w0,
      CoupledDNNArchitecture.ofANN_gamma, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      mulVec, dotProduct, WithLp.ofLp_toLp, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Fin.sum_univ_castSucc, Fin.lastCases_castSucc,
      Fin.lastCases_last, Fin.snoc_castSucc, Fin.snoc_last]
    ring
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one, fun _ _ _ _ _ _ ↦ by norm_num,
    fun _ _ _ _ _ _ ↦ zero_lt_one, ieee9Bus_assumption1.isLUB_c0,
    ieee9Bus_assumption1.isLUB_c1, fun x u t e _ _ _ ↦ ?_⟩
  have hphi0 :
      ‖phi0 ieee9BusNDAE coupledArch.toAugmentedDNN ieee9BusSolver (x t) (u t)‖ ≤ 7 := by
    have heq : phi0 ieee9BusNDAE coupledArch.toAugmentedDNN ieee9BusSolver (x t) (u t) =
        (1 / 4 : ℝ) • ieee9BusDynNonlin (x t) (ieee9BusSolver (x t)) -
          (1 / 4 : ℝ) • coupledArch.rhoHat (x t) -
          Matrix.toEuclideanLin ieee9BusDNN.matCnn (ieee9BusDNN.gamma (u t)) := by
      rw [phi0_def, hC_eq]
      ext i
      simp [coupledArch, ieee9BusNDAE, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        mulVec, dotProduct]
      ring
    have h1 : ‖(1 / 4 : ℝ) • ieee9BusDynNonlin (x t) (ieee9BusSolver (x t))‖ ≤ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith [norm_ieee9BusDynNonlin_le (x t) (ieee9BusSolver (x t))]
    have h2 : ‖(1 / 4 : ℝ) • coupledArch.rhoHat (x t)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith [norm_coupledArch_rhoHat_le (x t)]
    have h3 := norm_ieee9Bus_matCnn_gamma_le (u t)
    rw [heq]
    linarith [norm_sub_le ((1 / 4 : ℝ) • ieee9BusDynNonlin (x t) (ieee9BusSolver (x t)) -
      (1 / 4 : ℝ) • coupledArch.rhoHat (x t))
      (Matrix.toEuclideanLin ieee9BusDNN.matCnn (ieee9BusDNN.gamma (u t))),
      norm_sub_le ((1 / 4 : ℝ) • ieee9BusDynNonlin (x t) (ieee9BusSolver (x t)))
        ((1 / 4 : ℝ) • coupledArch.rhoHat (x t))]
  have hphi1 : ‖phi1 coupledArch.toAugmentedDNN A e (x t)‖ ≤ (3 / 8 : ℝ) * ‖e‖ := by
    have heq : phi1 coupledArch.toAugmentedDNN A e (x t) =
        (1 / 4 : ℝ) • (coupledArch.rhoHat (x t) - coupledArch.rhoHat (x t - e)) := by
      ext i; simp [phi1_def, coupledArch, A, Matrix.toEuclideanLin]; ring
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have hlip := lipschitzWith_coupledArch_rhoHat.norm_sub_le (x t) (x t - e)
    have h32 : ((3 / 2 : NNReal) : ℝ) = 3 / 2 := by norm_num
    rw [h32, sub_sub_cancel] at hlip
    linarith
  have hbase := quadForm_phi_le ieee9BusNDAE coupledArch.toAugmentedDNN ieee9BusSolver A I12
    e (x t) (u t)
  have hnormI : ‖(Matrix.toEuclideanLin I12).toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simp [I12, Matrix.toEuclideanLin]
  have hphi0_sq :
      ‖phi0 ieee9BusNDAE coupledArch.toAugmentedDNN ieee9BusSolver (x t) (u t)‖ ^ 2 ≤ 49 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hphi0 2; linarith
  have hphi1_sq :
      ‖phi1 coupledArch.toAugmentedDNN A e (x t)‖ ^ 2 ≤ (9 / 64 : ℝ) * ‖e‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hphi1 2
    linarith [show ((3 / 8 : ℝ) * ‖e‖) ^ 2 = (9 / 64 : ℝ) * ‖e‖ ^ 2 by ring]
  have hKe : Matrix.quadForm I12 e = ‖e‖ ^ 2 := quadForm_one e
  have hnnL : 0 ≤ ‖(Matrix.toEuclideanLin I12).toContinuousLinearMap‖ := norm_nonneg _
  have hb1 : 2 * ‖(Matrix.toEuclideanLin I12).toContinuousLinearMap‖ *
      ‖phi0 ieee9BusNDAE coupledArch.toAugmentedDNN ieee9BusSolver (x t) (u t)‖ ^ 2 ≤ 98 := by
    nlinarith
  have hb2 : 2 * ‖(Matrix.toEuclideanLin I12).toContinuousLinearMap‖ *
      ‖phi1 coupledArch.toAugmentedDNN A e (x t)‖ ^ 2 ≤ 1 * Matrix.quadForm I12 e := by
    rw [hKe]; nlinarith [sq_nonneg ‖e‖]
  linarith

/-- **Joint Non-Vacuity for Figure 1's Coupled `NeuralNetwork.ANN` Architecture**:
Instantiates `CoupledDNNArchitecture.ofANN` on two concrete 2-layer `NeuralNetwork.ANN` blocks with
`Real.sin` hidden activation for the IEEE 9-bus dimensions ($n_d = 12, n_a = 24$), nonzero
synchronous speed ($w_0 \ne 0$, $h \ne 0$), genuinely nonzero lower algebraic estimator
`ellHat`, and genuinely algebraic-state-dependent upper nonlinearity `rhoUpper`, and proves that
the coupled architecture jointly satisfies `Assumption1`, `Assumption2`, `Assumption3`, and
`CoupledDNNArchitecture.proposition_1_identification_error_bound` along nonlinear flows. -/
theorem coupledANN_joint_nonvacuity :
    ∃ (lowerFNN upperFNN : NeuralNetwork.ANN)
      (hlow_in : lowerFNN.inDim = 12) (hlow_out : lowerFNN.outDim = 24)
      (hup_in : upperFNN.inDim = 12 + 24) (hup_out : upperFNN.outDim = 12)
      (matAnn : Matrix (Fin 12) (Fin 12) ℝ) (matBnn : Matrix (Fin 12) (Fin 12) ℝ)
      (matCnn : Matrix (Fin 12) (Fin 3) ℝ) (h : EuclideanSpace ℝ (Fin 12)) (w0 : ℝ)
      (gamma : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (A L K P W : Matrix (Fin 12) (Fin 12) ℝ)
      (c_0 c_1 : (ℝ → EuclideanSpace ℝ (Fin 12)) → (ℝ → EuclideanSpace ℝ (Fin 3)) → ℝ → ℝ)
      (c0_sup c1_sup : ℝ)
      (x_d x_nn : ℝ → EuclideanSpace ℝ (Fin 12)) (x_a : ℝ → EuclideanSpace ℝ (Fin 24))
      (u : ℝ → EuclideanSpace ℝ (Fin 3)),
      let arch := CoupledDNNArchitecture.ofANN matAnn matBnn matCnn h w0
        lowerFNN upperFNN Real.sin hlow_in hlow_out hup_in hup_out gamma
      ∃ (_ : Assumption1 ieee9BusNDAE arch.toAugmentedDNN ieee9BusSolver
          A L K c_0 c_1 c0_sup c1_sup)
        (_ : Assumption2 ieee9BusNDAE arch.toAugmentedDNN ieee9BusSolver)
        (hA3 : Assumption3 A L K P W c1_sup),
        arch.w0 ≠ 0 ∧ arch.h ≠ 0 ∧
        (∃ x, arch.ellHat x ≠ 0) ∧
        (∃ x y₁ y₂, arch.rhoUpper x y₁ ≠ arch.rhoUpper x y₂) ∧
        IsC1OnNonneg x_d ∧ IsC1OnNonneg u ∧
        ieee9BusNDAE.IsNDAESolutionOn (Set.Ici 0) x_d x_a u ∧
        (∀ t ≥ 0, x_a t = ieee9BusSolver (x_d t)) ∧
        arch.IsSolutionOn (Set.Ici 0) x_nn u ∧
        x_d 0 ≠ 0 ∧ idError (x_d 0) (x_nn 0) ≠ 0 ∧
        Filter.limsup (fun t ↦ ‖idError (x_d t) (x_nn t)‖) Filter.atTop ≤
          Real.sqrt
            (c0_sup /
              (hA3.posDef_P.isHermitian.minEigenvalue *
                (isHermitian_tildeW hA3.posDef_P hA3.posDef_W).minEigenvalue)) := by
  let A : Matrix (Fin 12) (Fin 12) ℝ := -((3 : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ))
  let I12 : Matrix (Fin 12) (Fin 12) ℝ := 1
  have hA1 := coupledArch_assumption1
  have hA2 : Assumption2 ieee9BusNDAE coupledArch.toAugmentedDNN ieee9BusSolver :=
    { lipschitz_rho := ⟨3 / 2, by
        rw [CoupledDNNArchitecture.toAugmentedDNN_rho]
        exact lipschitzWith_coupledArch_rhoHat⟩
      bounded_gamma := fun u _ _ ↦ ⟨2, by norm_num, fun t _ ↦ by
        rw [EuclideanSpace.norm_eq, show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        apply Real.sqrt_le_sqrt
        rw [Fin.sum_univ_castSucc]
        simp only [coupledArch, CoupledDNNArchitecture.toAugmentedDNN_gamma,
          CoupledDNNArchitecture.ofANN_gamma, CoupledDNNArchitecture.ofANN_w0,
          WithLp.ofLp_toLp, Fin.snoc_castSucc, Fin.snoc_last, norm_one, one_pow]
        have hsin3 : (∑ j : Fin 3, ‖Real.sin ((u t) j)‖ ^ 2) ≤ ∑ _j : Fin 3, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
          exact Real.sin_sq_le_one _
        have h3 : (∑ _j : Fin 3, (1 : ℝ)) = 3 := by norm_num
        linarith⟩
      bounded_f_on_c1 := ieee9Bus_assumption2.bounded_f_on_c1 }
  have hA3 := ieee9Bus_assumption3
  let x₀ : EuclideanSpace ℝ (Fin 12) := EuclideanSpace.single 0 (1 : ℝ)
  let x_d : ℝ → EuclideanSpace ℝ (Fin 12) := ieee9BusFlow x₀
  let x_a : ℝ → EuclideanSpace ℝ (Fin 24) := fun t ↦ ieee9BusSolver (x_d t)
  obtain ⟨_, hx0, hxd_c1, hndae⟩ := ieee9BusFlow_props x₀
  let x_nn : ℝ → EuclideanSpace ℝ (Fin 12) :=
    fun t ↦ TauCeti.flowOfLipschitz (fun x ↦ coupledArch.vectorField x 0)
      lipschitzWith_coupledArch_vectorField t 0
  have hxnn0 : x_nn 0 = 0 := by simp [x_nn]
  have harch_sol : coupledArch.IsSolutionOn (Set.Ici 0) x_nn (fun _ ↦ 0) := by
    rw [CoupledDNNArchitecture.isSolutionOn_iff]
    intro t _
    exact TauCeti.hasDerivAt_flowOfLipschitz lipschitzWith_coupledArch_vectorField 0 t
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by
    have h0 : x₀ 0 = 0 := by rw [h]; rfl
    simp [x₀] at h0
  have hh_ne : coupledArch.h ≠ 0 := fun h ↦ by
    have h0 : coupledArch.h 0 = 0 := by rw [h]; rfl
    simp [coupledArch] at h0
  have hell_ne : ∃ x, coupledArch.ellHat x ≠ 0 := by
    refine ⟨EuclideanSpace.single 0 (Real.pi / 2), fun h ↦ ?_⟩
    have h0 :
        coupledArch.ellHat (EuclideanSpace.single 0 (Real.pi / 2)) (Fin.castAdd 12 0) = 0 := by
      rw [h]; rfl
    rw [coupledArch_ellHat_castAdd] at h0
    simp [Real.sin_pi_div_two] at h0
  have hrho_dep : ∃ x y₁ y₂, coupledArch.rhoUpper x y₁ ≠ coupledArch.rhoUpper x y₂ := by
    refine ⟨0, 0, EuclideanSpace.single (Fin.castAdd 12 0) (Real.pi / 2), fun h ↦ ?_⟩
    have h0 : coupledArch.rhoUpper 0 0 0 =
        coupledArch.rhoUpper 0 (EuclideanSpace.single (Fin.castAdd 12 0) (Real.pi / 2)) 0 := by
      rw [h]
    rw [coupledArch_rhoUpper_apply, coupledArch_rhoUpper_apply] at h0
    simp [Real.sin_pi_div_two] at h0
  exact ⟨coupledLowerFNN, coupledUpperFNN,
    coupledLowerFNN_inDim, coupledLowerFNN_outDim,
    coupledUpperFNN_inDim, coupledUpperFNN_outDim,
    -((3 : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ)),
    ((1 / 4 : ℝ) • (1 : Matrix (Fin 12) (Fin 12) ℝ)),
    (Matrix.of fun (_ : Fin 12) (_ : Fin 3) ↦ (1 / 4 : ℝ)),
    ((1 / 4 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)),
    1, (fun u ↦ WithLp.toLp 2 (fun j : Fin 3 ↦ Real.sin (u j))),
    A, I12, I12, I12, I12, (fun _ _ _ ↦ 98), (fun _ _ _ ↦ 1), 98, 1,
    x_d, x_nn, x_a, (fun _ ↦ 0), hA1, hA2, hA3,
    by rw [CoupledDNNArchitecture.ofANN_w0]; exact one_ne_zero,
    hh_ne, hell_ne, hrho_dep,
    hxd_c1, isC1OnNonneg_zero 3, hndae, (fun _ _ ↦ rfl), harch_sol,
    by simpa [x_d, hx0] using hx₀_ne,
    by rw [idError_def, hxnn0, sub_zero]; simpa [x_d, hx0] using hx₀_ne,
    coupledArch.proposition_1_identification_error_bound hA1 hA3 hxd_c1 (isC1OnNonneg_zero 3)
      hndae (fun _ _ ↦ rfl) harch_sol⟩

end Papers.arxiv_2312_07707
