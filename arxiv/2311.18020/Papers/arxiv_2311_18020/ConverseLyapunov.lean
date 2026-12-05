module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Chen, Liliaokeawawa Cothren, Jorge
   Cortes, Emiliano Dall'Anese, "Online Regulation of Dynamical Systems to Solutions of
   Constrained Optimization Problems", arXiv:2311.18020 (v2), https://arxiv.org/abs/2311.18020.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18020.Defs

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.InitialCondition

/-!
# Converse Lyapunov Function for the Uniformly Exponentially Stable Plant (`arXiv:2311.18020v2`)

Formalization of Lemma 2.1 (`\label{lem:converse_plant}`) and the trajectory Lie-derivative
chain-rule bound along solutions of the interconnected closed-loop system from Chen, Cothren,
Cortés, and Dall'Anese (`arXiv:2311.18020v2`), using standard Lean axioms:

1. **Extended autonomous plant flow (`plantFlow`)**: coupling the state equation
   $\dot{x} = f(x, u, w)$ with $\dot{u} = 0$ on $\mathbb{R}^n \times \mathbb{R}^{n_u}$ for fixed
   $w \in \mathcal{W}_c$, yielding a globally defined $C^1$ semigroup $\varphi(x, u, \tau)$ via
   `ODE.globalSolution` and `ODE.contDiff_globalSolution`.
2. **Converse Lyapunov function (`ConverseLyapunovData`, `converseLyapunov`,
   `exists_converseLyapunov`)**: the finite-horizon quadratic integral
   $$W(x, u) = \int_0^T \|\varphi(x, u, \tau) - h(u, w)\|^2 \, d\tau$$
   with $T = \frac{\log(2k^2 + 1)}{2a} + 1 > 0$, satisfying quadratic upper and lower bounds,
   strict exponential Lie-derivative decay along $f(x, u, w)$, and linear gradient bounds in
   $\|x - h(u, w)\|$.
3. **Closed-loop trajectory derivative bound (`deriv_converseLyapunov_le`)**: chain-rule bound
   for $\frac{d}{dt} W(x(t), u(t))$ along classical solutions of Eq. (5).

## Main declarations

* `Papers.«arxiv-2311.18020».ConverseLyapunovData`: structure bundling $W(x, u)$ and positive
  constants $d_1 \le d_2, d_3, d_4, d_5$ with the $C^1$ regularity, quadratic bounds, Lie
  derivative decay, and partial derivative norm estimates.
* `Papers.«arxiv-2311.18020».converseLyapunov`, `Papers.«arxiv-2311.18020».exists_converseLyapunov`:
  constructive existence of `ConverseLyapunovData` for every $w \in \mathcal{W}_c$ (Lemma 2.1).
* `Papers.«arxiv-2311.18020».deriv_converseLyapunov_le`: trajectory derivative bound along
  `IsInterconnectedSolOn` solutions.

## Source correspondence

* `main_final.tex`:
  - Lemma 2.1 (`\label{lem:converse_plant}`): `ConverseLyapunovData`, `converseLyapunov`,
    `exists_converseLyapunov`.
  - Section III-B, Eq. (430)–(440) (proof of Lemma 3.3, `\label{forward-invariant-X}`):
    `deriv_converseLyapunov_le`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Interval NNReal Real

namespace Papers.arxiv_2311_18020

section Helpers

variable {n n_u n_w : ℕ}

private noncomputable def plantLipConst (plant : PlantModel n n_u n_w) : ℝ≥0 :=
  Classical.choose plant.lipschitz_f

private theorem lipschitzWith_plant_f (plant : PlantModel n n_u n_w) :
    LipschitzWith (plantLipConst plant)
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u) ×
        EuclideanSpace ℝ (Fin n_w) ↦ plant.f p.1 p.2.1 p.2.2) :=
  Classical.choose_spec plant.lipschitz_f

private noncomputable def extField (plant : PlantModel n n_u n_w)
    (w : EuclideanSpace ℝ (Fin n_w))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u) :=
  (plant.f p.1 p.2 w, 0)

private theorem lipschitzWith_extField (plant : PlantModel n n_u n_w)
    (w : EuclideanSpace ℝ (Fin n_w)) :
    LipschitzWith (plantLipConst plant) (extField plant w) := by
  intro p₁ p₂
  have h1 : edist (extField plant w p₁) (extField plant w p₂) =
      edist (plant.f p₁.1 p₁.2 w) (plant.f p₂.1 p₂.2 w) := by
    simp [extField, Prod.edist_eq]
  have h2 : edist (p₁.1, (p₁.2, w)) (p₂.1, (p₂.2, w)) = edist p₁ p₂ := by
    simp [Prod.edist_eq]
  rw [h1, ← h2]
  exact lipschitzWith_plant_f plant (p₁.1, (p₁.2, w)) (p₂.1, (p₂.2, w))

private theorem contDiff_extField (plant : PlantModel n n_u n_w)
    (w : EuclideanSpace ℝ (Fin n_w)) :
    ContDiff ℝ 1 (extField plant w) := by
  have hpair : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u) ↦
        (p.1, (p.2, w))) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  exact (plant.contDiff_f.comp hpair).prodMk contDiff_const

private noncomputable def plantFlow (plant : PlantModel n n_u n_w)
    (w : EuclideanSpace ℝ (Fin n_w)) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n_u)) (τ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (ODE.globalSolution (extField plant w) (lipschitzWith_extField plant w) (x, u) τ).1

private theorem globalSolution_extField_snd (plant : PlantModel n n_u n_w)
    (w : EuclideanSpace ℝ (Fin n_w)) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n_u)) (τ : ℝ) :
    (ODE.globalSolution (extField plant w) (lipschitzWith_extField plant w) (x, u) τ).2 = u := by
  have hderiv : ∀ t : ℝ, HasDerivAt
      (fun s ↦ (ODE.globalSolution (extField plant w)
        (lipschitzWith_extField plant w) (x, u) s).2) 0 t := by
    intro t
    exact (ODE.hasDerivAt_globalSolution (extField plant w)
      (lipschitzWith_extField plant w) (x, u) t).snd
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := τ)
    (fun s _ ↦ hderiv s) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, ODE.globalSolution_zero] at hint
  exact sub_eq_zero.mp hint.symm

private theorem globalSolution_extField_eq (plant : PlantModel n n_u n_w)
    (w : EuclideanSpace ℝ (Fin n_w)) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n_u)) (τ : ℝ) :
    ODE.globalSolution (extField plant w) (lipschitzWith_extField plant w) (x, u) τ =
      (plantFlow plant w x u τ, u) :=
  Prod.ext rfl (globalSolution_extField_snd plant w x u τ)

private theorem plantFlow_zero (plant : PlantModel n n_u n_w)
    (w : EuclideanSpace ℝ (Fin n_w)) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n_u)) :
    plantFlow plant w x u 0 = x := by
  simp [plantFlow, ODE.globalSolution_zero]

private theorem hasDerivAt_plantFlow (plant : PlantModel n n_u n_w)
    (w : EuclideanSpace ℝ (Fin n_w)) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n_u)) (τ : ℝ) :
    HasDerivAt (plantFlow plant w x u) (plant.f (plantFlow plant w x u τ) u w) τ := by
  have h := (ODE.hasDerivAt_globalSolution (extField plant w)
    (lipschitzWith_extField plant w) (x, u) τ).fst
  rw [extField, globalSolution_extField_snd] at h
  exact h

private theorem plantFlow_add (plant : PlantModel n n_u n_w)
    (w : EuclideanSpace ℝ (Fin n_w)) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n_u)) (s τ : ℝ) :
    plantFlow plant w x u (s + τ) = plantFlow plant w (plantFlow plant w x u s) u τ := by
  have h1 := ODE.globalSolution_add (extField plant w)
    (lipschitzWith_extField plant w) (x, u) s τ
  have h2 := globalSolution_extField_eq plant w x u s
  rw [h2] at h1
  exact congrArg Prod.fst h1

private theorem plantFlow_eq_self_of_equilibrium (plant : PlantModel n n_u n_w)
    (ss : HasSteadyStateMap plant) {u : EuclideanSpace ℝ (Fin n_u)} (hu : u ∈ plant.U)
    {w : EuclideanSpace ℝ (Fin n_w)} (hw : w ∈ plant.W) (τ : ℝ) :
    plantFlow plant w (ss.h u w) u τ = ss.h u w := by
  have hγ : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ (ss.h u w, u))
      (extField plant w (ss.h u w, u)) t := by
    intro t
    have heq : extField plant w (ss.h u w, u) = 0 := by
      simp [extField, ss.is_equilibrium u hu w hw]
    rw [heq]
    exact hasDerivAt_const t (ss.h u w, u)
  have hsol := ODE.eq_globalSolution (extField plant w) (lipschitzWith_extField plant w) hγ
  have hval := congrFun hsol τ
  exact congrArg Prod.fst hval.symm

private theorem contDiff_plantFlow (plant : PlantModel n n_u n_w)
    (w : EuclideanSpace ℝ (Fin n_w)) :
    ContDiff ℝ 1 (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u)) × ℝ ↦
      plantFlow plant w q.1.1 q.1.2 q.2) :=
  contDiff_fst.comp (ODE.contDiff_globalSolution (n := 0) (extField plant w)
    (lipschitzWith_extField plant w) (contDiff_extField plant w))

private theorem dist_plantFlow_le (plant : PlantModel n n_u n_w)
    (w : EuclideanSpace ℝ (Fin n_w)) (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (u₁ u₂ : EuclideanSpace ℝ (Fin n_u)) (τ : ℝ) :
    ‖plantFlow plant w x₁ u₁ τ - plantFlow plant w x₂ u₂ τ‖ ≤
      max ‖x₁ - x₂‖ ‖u₁ - u₂‖ * Real.exp ((plantLipConst plant : ℝ) * |τ|) := by
  have h := ODE.dist_globalSolution_le (extField plant w) (lipschitzWith_extField plant w)
    (x₁, u₁) (x₂, u₂) τ
  have h1 : ‖plantFlow plant w x₁ u₁ τ - plantFlow plant w x₂ u₂ τ‖ ≤
      dist (ODE.globalSolution (extField plant w)
        (lipschitzWith_extField plant w) (x₁, u₁) τ)
        (ODE.globalSolution (extField plant w)
        (lipschitzWith_extField plant w) (x₂, u₂) τ) := by
    rw [← dist_eq_norm]
    exact le_max_left _ _
  have h2 : dist (x₁, u₁) (x₂, u₂) = max ‖x₁ - x₂‖ ‖u₁ - u₂‖ := by
    simp [dist_eq_norm]
  exact h1.trans (h2 ▸ h)

private theorem norm_sub_le_flow_mul_exp (plant : PlantModel n n_u n_w)
    (w : EuclideanSpace ℝ (Fin n_w)) (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n_u)) (τ : ℝ) :
    ‖x₁ - x₂‖ ≤ ‖plantFlow plant w x₁ u τ - plantFlow plant w x₂ u τ‖ *
      Real.exp ((plantLipConst plant : ℝ) * |τ|) := by
  have hx₁ : x₁ = plantFlow plant w (plantFlow plant w x₁ u τ) u (-τ) := by
    rw [← plantFlow_add, add_neg_cancel, plantFlow_zero]
  have hx₂ : x₂ = plantFlow plant w (plantFlow plant w x₂ u τ) u (-τ) := by
    rw [← plantFlow_add, add_neg_cancel, plantFlow_zero]
  conv_lhs => rw [hx₁, hx₂]
  have h := dist_plantFlow_le plant w (plantFlow plant w x₁ u τ)
    (plantFlow plant w x₂ u τ) u u (-τ)
  simpa [abs_neg] using h

private theorem plantFlow_eq_of_isPlantTrajectoryOn (plant : PlantModel n n_u n_w)
    {u : EuclideanSpace ℝ (Fin n_u)} {w : EuclideanSpace ℝ (Fin n_w)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx0 : x 0 = x₀) (htraj : IsPlantTrajectoryOn plant u w x (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    x t = plantFlow plant w x₀ u t := by
  have hlip : ∀ s : ℝ, LipschitzWith (plantLipConst plant) (fun y ↦ plant.f y u w) := by
    intro s y₁ y₂
    have h := lipschitzWith_plant_f plant (y₁, (u, w)) (y₂, (u, w))
    simpa [Prod.edist_eq] using h
  have hcx : ContinuousOn x (Icc 0 t) :=
    fun s hs ↦ (htraj.2 s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hdx : ∀ s ∈ Ico 0 t, HasDerivWithinAt x (plant.f (x s) u w) (Ici s) s :=
    fun s hs ↦ (htraj.2 s hs.1).mono (Ici_subset_Ici.mpr hs.1)
  have hcφ : ContinuousOn (plantFlow plant w x₀ u) (Icc 0 t) :=
    fun s _ ↦ (hasDerivAt_plantFlow plant w x₀ u s).continuousAt.continuousWithinAt
  have hdφ : ∀ s ∈ Ico 0 t, HasDerivWithinAt (plantFlow plant w x₀ u)
      (plant.f (plantFlow plant w x₀ u s) u w) (Ici s) s :=
    fun s _ ↦ (hasDerivAt_plantFlow plant w x₀ u s).hasDerivWithinAt
  have h0 : dist (x 0) (plantFlow plant w x₀ u 0) ≤ 0 := by
    simp [hx0, plantFlow_zero]
  have hdist := dist_le_of_trajectories_ODE hlip hcx hdx hcφ hdφ h0 t (right_mem_Icc.mpr ht)
  rw [zero_mul, dist_le_zero] at hdist
  exact hdist

private noncomputable def lyapHorizon {n n_u n_w : ℕ} {plant : PlantModel n n_u n_w}
    {ss : HasSteadyStateMap plant} (stab : IsPlantExpStable plant ss) : ℝ :=
  Real.log (2 * stab.k ^ 2 + 1) / (2 * stab.a) + 1

private theorem lyapHorizon_pos {n n_u n_w : ℕ} {plant : PlantModel n n_u n_w}
    {ss : HasSteadyStateMap plant} (stab : IsPlantExpStable plant ss) :
    0 < lyapHorizon stab := by
  have hk : 1 < 2 * stab.k ^ 2 + 1 := by nlinarith [stab.k_pos, sq_pos_of_pos stab.k_pos]
  have hlog : 0 < Real.log (2 * stab.k ^ 2 + 1) := Real.log_pos hk
  have ha : 0 < 2 * stab.a := by linarith [stab.a_pos]
  have hdiv : 0 < Real.log (2 * stab.k ^ 2 + 1) / (2 * stab.a) := div_pos hlog ha
  unfold lyapHorizon
  linarith

private theorem k_sq_mul_exp_lyapHorizon_le {n n_u n_w : ℕ} {plant : PlantModel n n_u n_w}
    {ss : HasSteadyStateMap plant} (stab : IsPlantExpStable plant ss) :
    stab.k ^ 2 * Real.exp (-2 * stab.a * lyapHorizon stab) ≤ 1 / 2 := by
  have ha : 0 < 2 * stab.a := by linarith [stab.a_pos]
  have ha_ne : 2 * stab.a ≠ 0 := ha.ne'
  have hk1 : 0 < 2 * stab.k ^ 2 + 1 := by nlinarith [stab.k_pos, sq_pos_of_pos stab.k_pos]
  have hexp_eq : 2 * stab.a * lyapHorizon stab =
      Real.log (2 * stab.k ^ 2 + 1) + 2 * stab.a := by
    unfold lyapHorizon
    rw [mul_add, mul_div_cancel₀ _ ha_ne, mul_one]
  have hle : Real.log (2 * stab.k ^ 2 + 1) ≤ 2 * stab.a * lyapHorizon stab := by
    linarith
  have hexp_ge : 2 * stab.k ^ 2 + 1 ≤ Real.exp (2 * stab.a * lyapHorizon stab) := by
    calc 2 * stab.k ^ 2 + 1 = Real.exp (Real.log (2 * stab.k ^ 2 + 1)) :=
          (Real.exp_log hk1).symm
      _ ≤ Real.exp (2 * stab.a * lyapHorizon stab) := Real.exp_le_exp.mpr hle
  have hexp_neg : Real.exp (-2 * stab.a * lyapHorizon stab) ≤ (2 * stab.k ^ 2 + 1)⁻¹ := by
    have hneg : -2 * stab.a * lyapHorizon stab = -(2 * stab.a * lyapHorizon stab) := by ring
    rw [hneg, Real.exp_neg]
    exact inv_anti₀ hk1 hexp_ge
  calc stab.k ^ 2 * Real.exp (-2 * stab.a * lyapHorizon stab)
      ≤ stab.k ^ 2 * (2 * stab.k ^ 2 + 1)⁻¹ :=
        mul_le_mul_of_nonneg_left hexp_neg (sq_nonneg _)
    _ ≤ 1 / 2 := by
        rw [div_eq_mul_inv, mul_comm, inv_mul_le_iff₀ hk1]
        linarith

private noncomputable def lyapCandidate {n n_u n_w : ℕ} (plant : PlantModel n n_u n_w)
    (ss : HasSteadyStateMap plant) (stab : IsPlantExpStable plant ss)
    (w : EuclideanSpace ℝ (Fin n_w))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n_u)) : ℝ :=
  ∫ τ in (0 : ℝ)..lyapHorizon stab, ‖plantFlow plant w x u τ - ss.h u w‖ ^ 2

end Helpers

/-- Converse Lyapunov function $W(x, u)$ and positive constants $d_1 \le d_2, d_3, d_4, d_5$
guaranteed by Lemma 2.1 (`\label{lem:converse_plant}`) for a fixed disturbance
$w \in \mathcal{W}_c$. -/
structure ConverseLyapunovData {n n_u n_w : ℕ} (plant : PlantModel n n_u n_w)
    (ss : HasSteadyStateMap plant) (stab : IsPlantExpStable plant ss)
    (w : EuclideanSpace ℝ (Fin n_w)) where
  /-- Lyapunov function $W : \mathbb{R}^n \times \mathbb{R}^{n_u} \to \mathbb{R}$. -/
  W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n_u) → ℝ
  /-- Lower quadratic coefficient $d_1 > 0$. -/
  d₁ : ℝ
  /-- Upper quadratic coefficient $d_2 \ge d_1$. -/
  d₂ : ℝ
  /-- Lie-derivative decay rate $d_3 > 0$. -/
  d₃ : ℝ
  /-- State-gradient Lipschitz coefficient $d_4 > 0$. -/
  d₄ : ℝ
  /-- Input-gradient Lipschitz coefficient $d_5 > 0$. -/
  d₅ : ℝ
  d₁_pos : 0 < d₁
  d₁_le_d₂ : d₁ ≤ d₂
  d₃_pos : 0 < d₃
  d₄_pos : 0 < d₄
  d₅_pos : 0 < d₅
  /-- Continuous differentiability of $W$ on $\mathcal{X} \times \mathcal{U}$. -/
  contDiffOn_W : ContDiffOn ℝ 1
    (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u) ↦ W p.1 p.2)
    (plant.X ×ˢ plant.U)
  /-- Quadratic lower bound $d_1 \|x - h(u, w)\|^2 \le W(x, u)$ on
  $\mathcal{X}_0 \times \mathcal{U}_c$. -/
  lower_bound : ∀ x ∈ xeqThickening plant ss stab.r0, ∀ u ∈ plant.Uc,
    d₁ * ‖x - ss.h u w‖ ^ 2 ≤ W x u
  /-- Quadratic upper bound $W(x, u) \le d_2 \|x - h(u, w)\|^2$ on
  $\mathcal{X}_0 \times \mathcal{U}_c$. -/
  upper_bound : ∀ x ∈ xeqThickening plant ss stab.r0, ∀ u ∈ plant.Uc,
    W x u ≤ d₂ * ‖x - ss.h u w‖ ^ 2
  /-- Lie derivative decay $\frac{\partial W}{\partial x}(x, u) f(x, u, w) \le
  -d_3 \|x - h(u, w)\|^2$. -/
  lie_deriv_le : ∀ x ∈ xeqThickening plant ss stab.r0, ∀ u ∈ plant.Uc,
    fderiv ℝ (fun y ↦ W y u) x (plant.f x u w) ≤ -d₃ * ‖x - ss.h u w‖ ^ 2
  /-- Partial derivative norm bound
  $\|\frac{\partial W}{\partial x}(x, u)\| \le d_4 \|x - h(u, w)\|$. -/
  norm_fderiv_x_le : ∀ x ∈ xeqThickening plant ss stab.r0, ∀ u ∈ plant.Uc,
    ‖fderiv ℝ (fun y ↦ W y u) x‖ ≤ d₄ * ‖x - ss.h u w‖
  /-- Partial derivative norm bound
  $\|\frac{\partial W}{\partial u}(x, u)\| \le d_5 \|x - h(u, w)\|$. -/
  norm_fderiv_u_le : ∀ x ∈ xeqThickening plant ss stab.r0, ∀ u ∈ plant.Uc,
    ‖fderiv ℝ (fun v ↦ W x v) u‖ ≤ d₅ * ‖x - ss.h u w‖

section Proofs

variable {n n_u n_w : ℕ}

private theorem contDiffOn_lyapCandidate (plant : PlantModel n n_u n_w)
    (ss : HasSteadyStateMap plant) (stab : IsPlantExpStable plant ss)
    (w : EuclideanSpace ℝ (Fin n_w)) :
    ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u) ↦
        lyapCandidate plant ss stab w p.1 p.2)
      (plant.X ×ˢ plant.U) := by
  have hflow : ContDiffOn ℝ 1
      (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u)) × ℝ ↦
        plantFlow plant w q.1.1 q.1.2 q.2)
      ((plant.X ×ˢ plant.U) ×ˢ [[0, lyapHorizon stab]]) :=
    (contDiff_plantFlow plant w).contDiffOn
  have hhu : ContDiffOn ℝ 1
      (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u)) × ℝ ↦
        ss.hu q.1.2)
      ((plant.X ×ˢ plant.U) ×ˢ [[0, lyapHorizon stab]]) :=
    ss.contDiffOn_hu.comp (contDiff_snd.comp contDiff_fst).contDiffOn fun _ hq ↦ hq.1.2
  have hdiff : ContDiffOn ℝ 1
      (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u)) × ℝ ↦
        plantFlow plant w q.1.1 q.1.2 q.2 - ss.h q.1.2 w)
      ((plant.X ×ˢ plant.U) ×ˢ [[0, lyapHorizon stab]]) := by
    have heq : (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u)) × ℝ ↦
        plantFlow plant w q.1.1 q.1.2 q.2 - ss.h q.1.2 w) =
        fun q ↦ plantFlow plant w q.1.1 q.1.2 q.2 - (ss.hu q.1.2 + ss.hw w) := by
      ext q; simp [ss.h_eq_add]
    rw [heq]
    exact hflow.sub (hhu.add contDiffOn_const)
  exact (hdiff.norm_sq ℝ).parametric_intervalIntegral (plant.isOpen_X.prod plant.isOpen_U)

private theorem plantFlow_exp_decay (plant : PlantModel n n_u n_w)
    (ss : HasSteadyStateMap plant) (stab : IsPlantExpStable plant ss)
    (h_complete : ∀ uBar ∈ plant.Uc, ∀ wBar ∈ plant.Wc,
      ∀ x₀ ∈ xeqThickening plant ss stab.r0,
        ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
          x 0 = x₀ ∧ IsPlantTrajectoryOn plant uBar wBar x (Ici 0))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ xeqThickening plant ss stab.r0)
    {u : EuclideanSpace ℝ (Fin n_u)} (hu : u ∈ plant.Uc)
    {w : EuclideanSpace ℝ (Fin n_w)} (hw : w ∈ plant.Wc)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖plantFlow plant w x u τ - ss.h u w‖ ≤
      stab.k * ‖x - ss.h u w‖ * Real.exp (-stab.a * τ) := by
  obtain ⟨y, hy0, hytraj⟩ := h_complete u hu w hw x hx
  have hdec := stab.exp_decay u hu w hw 0 y (hy0.symm ▸ hx) hytraj τ hτ
  rw [hy0, sub_zero, plantFlow_eq_of_isPlantTrajectoryOn plant hy0 hytraj hτ] at hdec
  exact hdec

private theorem plantFlow_norm_le_mul (plant : PlantModel n n_u n_w)
    (ss : HasSteadyStateMap plant) (stab : IsPlantExpStable plant ss)
    (h_complete : ∀ uBar ∈ plant.Uc, ∀ wBar ∈ plant.Wc,
      ∀ x₀ ∈ xeqThickening plant ss stab.r0,
        ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
          x 0 = x₀ ∧ IsPlantTrajectoryOn plant uBar wBar x (Ici 0))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ xeqThickening plant ss stab.r0)
    {u : EuclideanSpace ℝ (Fin n_u)} (hu : u ∈ plant.Uc)
    {w : EuclideanSpace ℝ (Fin n_w)} (hw : w ∈ plant.Wc)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖plantFlow plant w x u τ - ss.h u w‖ ≤ stab.k * ‖x - ss.h u w‖ := by
  have hdec := plantFlow_exp_decay plant ss stab h_complete hx hu hw hτ
  have hexp : Real.exp (-stab.a * τ) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [stab.a_pos]
  calc ‖plantFlow plant w x u τ - ss.h u w‖
      ≤ stab.k * ‖x - ss.h u w‖ * Real.exp (-stab.a * τ) := hdec
    _ ≤ stab.k * ‖x - ss.h u w‖ * 1 :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg stab.k_pos.le (norm_nonneg _))
    _ = stab.k * ‖x - ss.h u w‖ := mul_one _

private theorem lyapCandidate_upper_bound (plant : PlantModel n n_u n_w)
    (ss : HasSteadyStateMap plant) (stab : IsPlantExpStable plant ss)
    (h_complete : ∀ uBar ∈ plant.Uc, ∀ wBar ∈ plant.Wc,
      ∀ x₀ ∈ xeqThickening plant ss stab.r0,
        ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
          x 0 = x₀ ∧ IsPlantTrajectoryOn plant uBar wBar x (Ici 0))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ xeqThickening plant ss stab.r0)
    {u : EuclideanSpace ℝ (Fin n_u)} (hu : u ∈ plant.Uc)
    {w : EuclideanSpace ℝ (Fin n_w)} (hw : w ∈ plant.Wc) :
    lyapCandidate plant ss stab w x u ≤
      lyapHorizon stab * stab.k ^ 2 * ‖x - ss.h u w‖ ^ 2 := by
  have hT : 0 < lyapHorizon stab := lyapHorizon_pos stab
  have hcont : Continuous (fun τ : ℝ ↦ ‖plantFlow plant w x u τ - ss.h u w‖ ^ 2) :=
    Continuous.pow (Continuous.norm ((ODE.continuous_globalSolution_apply (extField plant w)
      (lipschitzWith_extField plant w) (x, u)).fst.sub continuous_const)) 2
  have hle : ∀ τ ∈ Icc (0 : ℝ) (lyapHorizon stab),
      ‖plantFlow plant w x u τ - ss.h u w‖ ^ 2 ≤ stab.k ^ 2 * ‖x - ss.h u w‖ ^ 2 := by
    intro τ hτ
    have h1 := plantFlow_norm_le_mul plant ss stab h_complete hx hu hw hτ.1
    calc ‖plantFlow plant w x u τ - ss.h u w‖ ^ 2
        ≤ (stab.k * ‖x - ss.h u w‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = stab.k ^ 2 * ‖x - ss.h u w‖ ^ 2 := by ring
  have hint := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := lyapHorizon stab)
    hT.le (hcont.intervalIntegrable 0 (lyapHorizon stab)) intervalIntegrable_const hle
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  exact hint.trans_eq (by ring)

private theorem lyapCandidate_lower_bound (plant : PlantModel n n_u n_w)
    (ss : HasSteadyStateMap plant) (stab : IsPlantExpStable plant ss)
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin n_u)} (hu : u ∈ plant.Uc)
    {w : EuclideanSpace ℝ (Fin n_w)} (hw : w ∈ plant.Wc) :
    lyapHorizon stab * Real.exp (-2 * (plantLipConst plant : ℝ) * lyapHorizon stab) *
        ‖x - ss.h u w‖ ^ 2 ≤
      lyapCandidate plant ss stab w x u := by
  have hT : 0 < lyapHorizon stab := lyapHorizon_pos stab
  have huU : u ∈ plant.U := plant.Uc_subset_U hu
  have hwW : w ∈ plant.W := plant.Wc_subset_W hw
  have hcont : Continuous (fun τ : ℝ ↦ ‖plantFlow plant w x u τ - ss.h u w‖ ^ 2) :=
    Continuous.pow (Continuous.norm ((ODE.continuous_globalSolution_apply (extField plant w)
      (lipschitzWith_extField plant w) (x, u)).fst.sub continuous_const)) 2
  have hge : ∀ τ ∈ Icc (0 : ℝ) (lyapHorizon stab),
      Real.exp (-2 * (plantLipConst plant : ℝ) * lyapHorizon stab) * ‖x - ss.h u w‖ ^ 2 ≤
        ‖plantFlow plant w x u τ - ss.h u w‖ ^ 2 := by
    intro τ hτ
    have hback := norm_sub_le_flow_mul_exp plant w x (ss.h u w) u τ
    rw [plantFlow_eq_self_of_equilibrium plant ss huU hwW τ, abs_of_nonneg hτ.1] at hback
    have hexp_le : Real.exp ((plantLipConst plant : ℝ) * τ) ≤
        Real.exp ((plantLipConst plant : ℝ) * lyapHorizon stab) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 (NNReal.coe_nonneg _))
    have h1 : ‖x - ss.h u w‖ ≤
        ‖plantFlow plant w x u τ - ss.h u w‖ *
          Real.exp ((plantLipConst plant : ℝ) * lyapHorizon stab) :=
      hback.trans (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _))
    have h2 : Real.exp (-(plantLipConst plant : ℝ) * lyapHorizon stab) * ‖x - ss.h u w‖ ≤
        ‖plantFlow plant w x u τ - ss.h u w‖ := by
      have hneg : -(plantLipConst plant : ℝ) * lyapHorizon stab =
          -((plantLipConst plant : ℝ) * lyapHorizon stab) := by ring
      rw [hneg, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm]
      exact h1
    calc Real.exp (-2 * (plantLipConst plant : ℝ) * lyapHorizon stab) * ‖x - ss.h u w‖ ^ 2
        = (Real.exp (-(plantLipConst plant : ℝ) * lyapHorizon stab) * ‖x - ss.h u w‖) ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul]
            ring_nf
      _ ≤ ‖plantFlow plant w x u τ - ss.h u w‖ ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) h2 2
  have hint := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := lyapHorizon stab)
    hT.le intervalIntegrable_const (hcont.intervalIntegrable 0 (lyapHorizon stab)) hge
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  have hassoc : lyapHorizon stab *
      Real.exp (-2 * (plantLipConst plant : ℝ) * lyapHorizon stab) * ‖x - ss.h u w‖ ^ 2 =
    lyapHorizon stab *
      (Real.exp (-2 * (plantLipConst plant : ℝ) * lyapHorizon stab) * ‖x - ss.h u w‖ ^ 2) := by
    ring
  exact hassoc.trans_le hint

private theorem lyapCandidate_lie_deriv_le (plant : PlantModel n n_u n_w)
    (ss : HasSteadyStateMap plant) (stab : IsPlantExpStable plant ss)
    (h_complete : ∀ uBar ∈ plant.Uc, ∀ wBar ∈ plant.Wc,
      ∀ x₀ ∈ xeqThickening plant ss stab.r0,
        ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
          x 0 = x₀ ∧ IsPlantTrajectoryOn plant uBar wBar x (Ici 0))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ xeqThickening plant ss stab.r0)
    {u : EuclideanSpace ℝ (Fin n_u)} (hu : u ∈ plant.Uc)
    {w : EuclideanSpace ℝ (Fin n_w)} (hw : w ∈ plant.Wc) :
    fderiv ℝ (fun y ↦ lyapCandidate plant ss stab w y u) x (plant.f x u w) ≤
      -(1 / 2 : ℝ) * ‖x - ss.h u w‖ ^ 2 := by
  obtain ⟨xtraj, hx0, htraj⟩ := h_complete u hu w hw x hx
  have hxX : x ∈ plant.X := hx0 ▸ htraj.1 0 self_mem_Ici
  have huU : u ∈ plant.U := plant.Uc_subset_U hu
  have hW_cd : ContDiffAt ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u) ↦
        lyapCandidate plant ss stab w p.1 p.2) (x, u) :=
    (contDiffOn_lyapCandidate plant ss stab w).contDiffAt
      ((plant.isOpen_X.prod plant.isOpen_U).mem_nhds ⟨hxX, huU⟩)
  have hWx_cd : ContDiffAt ℝ 1 (fun y ↦ lyapCandidate plant ss stab w y u) x :=
    hW_cd.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hWx : HasFDerivAt (fun y ↦ lyapCandidate plant ss stab w y u)
      (fderiv ℝ (fun y ↦ lyapCandidate plant ss stab w y u) x) x :=
    (hWx_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hφ0 : HasDerivAt (plantFlow plant w x u) (plant.f x u w) 0 := by
    simpa [plantFlow_zero] using hasDerivAt_plantFlow plant w x u 0
  have hd1 : HasDerivAt (fun s ↦ lyapCandidate plant ss stab w (plantFlow plant w x u s) u)
      (fderiv ℝ (fun y ↦ lyapCandidate plant ss stab w y u) x (plant.f x u w)) 0 := by
    have h := HasFDerivAt.comp_hasDerivAt 0 (plantFlow_zero plant w x u ▸ hWx) hφ0
    rw [plantFlow_zero] at h
    exact h
  let ψ : ℝ → ℝ := fun σ ↦ ‖plantFlow plant w x u σ - ss.h u w‖ ^ 2
  have hψ_cont : Continuous ψ :=
    Continuous.pow (Continuous.norm ((ODE.continuous_globalSolution_apply (extField plant w)
      (lipschitzWith_extField plant w) (x, u)).fst.sub continuous_const)) 2
  have hg_eq : (fun s ↦ lyapCandidate plant ss stab w (plantFlow plant w x u s) u) =
      fun s ↦ (∫ σ in (0 : ℝ)..(s + lyapHorizon stab), ψ σ) - ∫ σ in (0 : ℝ)..s, ψ σ := by
    ext s
    have h1 : lyapCandidate plant ss stab w (plantFlow plant w x u s) u =
        ∫ τ in (0 : ℝ)..lyapHorizon stab, ψ (τ + s) := by
      simp only [lyapCandidate, ψ, ← plantFlow_add, add_comm s]
    rw [h1, intervalIntegral.integral_comp_add_right ψ s, zero_add,
      add_comm (lyapHorizon stab) s,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hψ_cont.intervalIntegrable 0 s) (hψ_cont.intervalIntegrable s (s + lyapHorizon stab))]
    ring
  have hd2a : HasDerivAt (fun s ↦ ∫ σ in (0 : ℝ)..(s + lyapHorizon stab), ψ σ)
      (ψ (lyapHorizon stab)) 0 := by
    have h := (intervalIntegral.integral_hasDerivAt_right
      (hψ_cont.intervalIntegrable 0 (0 + lyapHorizon stab))
      (hψ_cont.stronglyMeasurableAtFilter _ _) hψ_cont.continuousAt).comp 0
      ((hasDerivAt_id 0).add_const (lyapHorizon stab))
    simpa [Function.comp_def] using h
  have hd2b : HasDerivAt (fun s ↦ ∫ σ in (0 : ℝ)..s, ψ σ) (ψ 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hψ_cont.intervalIntegrable 0 0)
      (hψ_cont.stronglyMeasurableAtFilter _ _) hψ_cont.continuousAt
  have hd2 : HasDerivAt (fun s ↦ lyapCandidate plant ss stab w (plantFlow plant w x u s) u)
      (ψ (lyapHorizon stab) - ψ 0) 0 := by
    rw [hg_eq]
    exact hd2a.sub hd2b
  have heq_deriv : fderiv ℝ (fun y ↦ lyapCandidate plant ss stab w y u) x (plant.f x u w) =
      ψ (lyapHorizon stab) - ψ 0 :=
    hd1.unique hd2
  rw [heq_deriv]
  have hT_nonneg : 0 ≤ lyapHorizon stab := (lyapHorizon_pos stab).le
  have hdec := plantFlow_exp_decay plant ss stab h_complete hx hu hw hT_nonneg
  have hψT : ψ (lyapHorizon stab) ≤ (1 / 2 : ℝ) * ‖x - ss.h u w‖ ^ 2 := by
    calc ψ (lyapHorizon stab)
        ≤ (stab.k * ‖x - ss.h u w‖ * Real.exp (-stab.a * lyapHorizon stab)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hdec 2
      _ = (stab.k ^ 2 * Real.exp (-2 * stab.a * lyapHorizon stab)) * ‖x - ss.h u w‖ ^ 2 := by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
          ring_nf
      _ ≤ (1 / 2 : ℝ) * ‖x - ss.h u w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (k_sq_mul_exp_lyapHorizon_le stab) (sq_nonneg _)
  have hψ0 : ψ 0 = ‖x - ss.h u w‖ ^ 2 := by
    simp [ψ, plantFlow_zero]
  linarith

private theorem lyapCandidate_norm_fderiv_x_le (plant : PlantModel n n_u n_w)
    (ss : HasSteadyStateMap plant) (stab : IsPlantExpStable plant ss)
    (h_complete : ∀ uBar ∈ plant.Uc, ∀ wBar ∈ plant.Wc,
      ∀ x₀ ∈ xeqThickening plant ss stab.r0,
        ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
          x 0 = x₀ ∧ IsPlantTrajectoryOn plant uBar wBar x (Ici 0))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ xeqThickening plant ss stab.r0)
    {u : EuclideanSpace ℝ (Fin n_u)} (hu : u ∈ plant.Uc)
    {w : EuclideanSpace ℝ (Fin n_w)} (hw : w ∈ plant.Wc) :
    ‖fderiv ℝ (fun y ↦ lyapCandidate plant ss stab w y u) x‖ ≤
      (2 * lyapHorizon stab * stab.k *
        Real.exp ((plantLipConst plant : ℝ) * lyapHorizon stab)) * ‖x - ss.h u w‖ := by
  have hT : 0 < lyapHorizon stab := lyapHorizon_pos stab
  let F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun y τ ↦ ‖plantFlow plant w y u τ - ss.h u w‖ ^ 2
  have hF_cd : ContDiffOn ℝ 1 F.uncurry (univ ×ˢ [[0, lyapHorizon stab]]) := by
    have hfl : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ plantFlow plant w p.1 u p.2) :=
      (contDiff_plantFlow plant w).comp
        ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
    exact ((hfl.sub contDiff_const).norm_sq ℝ).contDiffOn
  have hhas := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := x)
    univ_mem hF_cd
  have hfd_eq : fderiv ℝ (fun y ↦ lyapCandidate plant ss stab w y u) x =
      ∫ τ in (0 : ℝ)..lyapHorizon stab, fderiv ℝ (fun y ↦ F y τ) x := hhas.fderiv
  rw [hfd_eq]
  have hbound : ∀ τ ∈ Ι (0 : ℝ) (lyapHorizon stab),
      ‖fderiv ℝ (fun y ↦ F y τ) x‖ ≤
        (2 * stab.k * Real.exp ((plantLipConst plant : ℝ) * lyapHorizon stab)) *
          ‖x - ss.h u w‖ := by
    intro τ hτ
    rw [uIoc_of_le hT.le] at hτ
    have hτ0 : 0 ≤ τ := hτ.1.le
    have hτT : τ ≤ lyapHorizon stab := hτ.2
    have hfl_diff : DifferentiableAt ℝ (fun y ↦ plantFlow plant w y u τ) x := by
      have hcd : ContDiff ℝ 1 (fun y ↦ plantFlow plant w y u τ) :=
        (contDiff_plantFlow plant w).comp
          ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)
      exact (hcd.differentiable one_ne_zero) x
    have hsub_diff : HasFDerivAt (fun y ↦ plantFlow plant w y u τ - ss.h u w)
        (fderiv ℝ (fun y ↦ plantFlow plant w y u τ) x) x :=
      hfl_diff.hasFDerivAt.sub_const (ss.h u w)
    rw [(hsub_diff.norm_sq).fderiv, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have hlip_y : LipschitzWith (Real.nnabs (Real.exp ((plantLipConst plant : ℝ) * τ)))
        (fun y ↦ plantFlow plant w y u τ) := by
      refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
      rw [Real.coe_nnabs, abs_of_pos (Real.exp_pos _), dist_eq_norm, dist_eq_norm]
      have h := dist_plantFlow_le plant w y₁ y₂ u u τ
      simpa [abs_of_nonneg hτ0, mul_comm] using h
    have hnorm_df : ‖fderiv ℝ (fun y ↦ plantFlow plant w y u τ) x‖ ≤
        Real.exp ((plantLipConst plant : ℝ) * lyapHorizon stab) := by
      have h1 := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x) hlip_y
      rw [Real.coe_nnabs, abs_of_pos (Real.exp_pos _)] at h1
      exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτT (NNReal.coe_nonneg _)))
    have hnorm_z : ‖plantFlow plant w x u τ - ss.h u w‖ ≤ stab.k * ‖x - ss.h u w‖ :=
      plantFlow_norm_le_mul plant ss stab h_complete hx hu hw hτ0
    calc (2 : ℝ) * ‖(innerSL ℝ (plantFlow plant w x u τ - ss.h u w)).comp
            (fderiv ℝ (fun y ↦ plantFlow plant w y u τ) x)‖
        ≤ 2 * (‖innerSL ℝ (plantFlow plant w x u τ - ss.h u w)‖ *
            ‖fderiv ℝ (fun y ↦ plantFlow plant w y u τ) x‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
      _ ≤ 2 * ((stab.k * ‖x - ss.h u w‖) *
            Real.exp ((plantLipConst plant : ℝ) * lyapHorizon stab)) := by
          rw [innerSL_apply_norm]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hnorm_z hnorm_df (norm_nonneg _)
              (mul_nonneg stab.k_pos.le (norm_nonneg _))) (by positivity)
      _ = (2 * stab.k * Real.exp ((plantLipConst plant : ℝ) * lyapHorizon stab)) *
            ‖x - ss.h u w‖ := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [sub_zero, abs_of_pos hT] at hint
  calc ‖∫ τ in (0 : ℝ)..lyapHorizon stab, fderiv ℝ (fun y ↦ F y τ) x‖
      ≤ (2 * stab.k * Real.exp ((plantLipConst plant : ℝ) * lyapHorizon stab)) *
          ‖x - ss.h u w‖ * lyapHorizon stab := hint
    _ = (2 * lyapHorizon stab * stab.k *
          Real.exp ((plantLipConst plant : ℝ) * lyapHorizon stab)) * ‖x - ss.h u w‖ := by ring

private theorem lyapCandidate_norm_fderiv_u_le (plant : PlantModel n n_u n_w)
    (ss : HasSteadyStateMap plant) (stab : IsPlantExpStable plant ss)
    (h_complete : ∀ uBar ∈ plant.Uc, ∀ wBar ∈ plant.Wc,
      ∀ x₀ ∈ xeqThickening plant ss stab.r0,
        ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
          x 0 = x₀ ∧ IsPlantTrajectoryOn plant uBar wBar x (Ici 0))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ xeqThickening plant ss stab.r0)
    {u : EuclideanSpace ℝ (Fin n_u)} (hu : u ∈ plant.Uc)
    {w : EuclideanSpace ℝ (Fin n_w)} (hw : w ∈ plant.Wc) :
    ‖fderiv ℝ (fun v ↦ lyapCandidate plant ss stab w x v) u‖ ≤
      (2 * lyapHorizon stab * stab.k *
        (Real.exp ((plantLipConst plant : ℝ) * lyapHorizon stab) + ss.l_hu)) *
        ‖x - ss.h u w‖ := by
  have hT : 0 < lyapHorizon stab := lyapHorizon_pos stab
  have huU : u ∈ plant.U := plant.Uc_subset_U hu
  let F : EuclideanSpace ℝ (Fin n_u) → ℝ → ℝ :=
    fun v τ ↦ ‖plantFlow plant w x v τ - ss.h v w‖ ^ 2
  have hF_cd : ContDiffOn ℝ 1 F.uncurry (plant.U ×ˢ [[0, lyapHorizon stab]]) := by
    have hfl : ContDiff ℝ 1
        (fun p : EuclideanSpace ℝ (Fin n_u) × ℝ ↦ plantFlow plant w x p.1 p.2) :=
      (contDiff_plantFlow plant w).comp
        ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
    have hh : ContDiffOn ℝ 1 (fun p : EuclideanSpace ℝ (Fin n_u) × ℝ ↦ ss.h p.1 w)
        (plant.U ×ˢ [[0, lyapHorizon stab]]) := by
      have heq : (fun p : EuclideanSpace ℝ (Fin n_u) × ℝ ↦ ss.h p.1 w) =
          fun p ↦ ss.hu p.1 + ss.hw w := by
        ext p; simp [ss.h_eq_add]
      rw [heq]
      have hfst : MapsTo (Prod.fst : EuclideanSpace ℝ (Fin n_u) × ℝ → EuclideanSpace ℝ (Fin n_u))
          (plant.U ×ˢ [[0, lyapHorizon stab]]) plant.U := fun _ hp ↦ hp.1
      exact (ss.contDiffOn_hu.comp contDiff_fst.contDiffOn hfst).add contDiffOn_const
    exact (hfl.contDiffOn.sub hh).norm_sq ℝ
  have hhas := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := u)
    (plant.isOpen_U.mem_nhds huU) hF_cd
  have hfd_eq : fderiv ℝ (fun v ↦ lyapCandidate plant ss stab w x v) u =
      ∫ τ in (0 : ℝ)..lyapHorizon stab, fderiv ℝ (fun v ↦ F v τ) u := hhas.fderiv
  rw [hfd_eq]
  have hbound : ∀ τ ∈ Ι (0 : ℝ) (lyapHorizon stab),
      ‖fderiv ℝ (fun v ↦ F v τ) u‖ ≤
        (2 * stab.k * (Real.exp ((plantLipConst plant : ℝ) * lyapHorizon stab) + ss.l_hu)) *
          ‖x - ss.h u w‖ := by
    intro τ hτ
    rw [uIoc_of_le hT.le] at hτ
    have hτ0 : 0 ≤ τ := hτ.1.le
    have hτT : τ ≤ lyapHorizon stab := hτ.2
    have hfl_diff : DifferentiableAt ℝ (fun v ↦ plantFlow plant w x v τ) u := by
      have hcd : ContDiff ℝ 1 (fun v ↦ plantFlow plant w x v τ) :=
        (contDiff_plantFlow plant w).comp
          ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)
      exact (hcd.differentiable one_ne_zero) u
    have hh_diff : DifferentiableAt ℝ (fun v ↦ ss.h v w) u := by
      have heq : (fun v ↦ ss.h v w) = fun v ↦ ss.hu v + ss.hw w := by
        ext v; simp [ss.h_eq_add]
      rw [heq]
      exact ((ss.contDiffOn_hu.contDiffAt (plant.isOpen_U.mem_nhds huU)).differentiableAt
        one_ne_zero).add_const (ss.hw w)
    have hsub_diff : HasFDerivAt (fun v ↦ plantFlow plant w x v τ - ss.h v w)
        (fderiv ℝ (fun v ↦ plantFlow plant w x v τ) u - fderiv ℝ (fun v ↦ ss.h v w) u) u :=
      hfl_diff.hasFDerivAt.sub hh_diff.hasFDerivAt
    rw [(hsub_diff.norm_sq).fderiv, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have hlip_v : LipschitzWith (Real.nnabs (Real.exp ((plantLipConst plant : ℝ) * τ)))
        (fun v ↦ plantFlow plant w x v τ) := by
      refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
      rw [Real.coe_nnabs, abs_of_pos (Real.exp_pos _), dist_eq_norm, dist_eq_norm]
      have h := dist_plantFlow_le plant w x x v₁ v₂ τ
      simpa [abs_of_nonneg hτ0, mul_comm] using h
    have hnorm_df : ‖fderiv ℝ (fun v ↦ plantFlow plant w x v τ) u‖ ≤
        Real.exp ((plantLipConst plant : ℝ) * lyapHorizon stab) := by
      have h1 := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := u) hlip_v
      rw [Real.coe_nnabs, abs_of_pos (Real.exp_pos _)] at h1
      exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτT (NNReal.coe_nonneg _)))
    have hnorm_dh : ‖fderiv ℝ (fun v ↦ ss.h v w) u‖ ≤ ss.l_hu := by
      have heq : (fun v ↦ ss.h v w) = fun v ↦ ss.hu v + ss.hw w := by
        ext v; simp [ss.h_eq_add]
      rw [heq, fderiv_add_const]
      exact ss.norm_jac_le u hu
    have hnorm_sub_df :
        ‖fderiv ℝ (fun v ↦ plantFlow plant w x v τ) u - fderiv ℝ (fun v ↦ ss.h v w) u‖ ≤
          Real.exp ((plantLipConst plant : ℝ) * lyapHorizon stab) + ss.l_hu :=
      (norm_sub_le _ _).trans (add_le_add hnorm_df hnorm_dh)
    have hnorm_z : ‖plantFlow plant w x u τ - ss.h u w‖ ≤ stab.k * ‖x - ss.h u w‖ :=
      plantFlow_norm_le_mul plant ss stab h_complete hx hu hw hτ0
    calc (2 : ℝ) * ‖(innerSL ℝ (plantFlow plant w x u τ - ss.h u w)).comp
            (fderiv ℝ (fun v ↦ plantFlow plant w x v τ) u - fderiv ℝ (fun v ↦ ss.h v w) u)‖
        ≤ 2 * (‖innerSL ℝ (plantFlow plant w x u τ - ss.h u w)‖ *
            ‖fderiv ℝ (fun v ↦ plantFlow plant w x v τ) u - fderiv ℝ (fun v ↦ ss.h v w) u‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
      _ ≤ 2 * ((stab.k * ‖x - ss.h u w‖) *
            (Real.exp ((plantLipConst plant : ℝ) * lyapHorizon stab) + ss.l_hu)) := by
          rw [innerSL_apply_norm]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hnorm_z hnorm_sub_df (norm_nonneg _)
              (mul_nonneg stab.k_pos.le (norm_nonneg _))) (by positivity)
      _ = (2 * stab.k * (Real.exp ((plantLipConst plant : ℝ) * lyapHorizon stab) + ss.l_hu)) *
            ‖x - ss.h u w‖ := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [sub_zero, abs_of_pos hT] at hint
  calc ‖∫ τ in (0 : ℝ)..lyapHorizon stab, fderiv ℝ (fun v ↦ F v τ) u‖
      ≤ (2 * stab.k * (Real.exp ((plantLipConst plant : ℝ) * lyapHorizon stab) + ss.l_hu)) *
          ‖x - ss.h u w‖ * lyapHorizon stab := hint
    _ = (2 * lyapHorizon stab * stab.k *
          (Real.exp ((plantLipConst plant : ℝ) * lyapHorizon stab) + ss.l_hu)) *
          ‖x - ss.h u w‖ := by ring

end Proofs

/-- Explicit converse Lyapunov witness constructed from the finite-horizon quadratic flow integral
(Lemma 2.1, `\label{lem:converse_plant}`). -/
noncomputable def converseLyapunov {n n_u n_w : ℕ} (plant : PlantModel n n_u n_w)
    (ss : HasSteadyStateMap plant) (stab : IsPlantExpStable plant ss)
    (h_complete : ∀ uBar ∈ plant.Uc, ∀ wBar ∈ plant.Wc,
      ∀ x₀ ∈ xeqThickening plant ss stab.r0,
        ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
          x 0 = x₀ ∧ IsPlantTrajectoryOn plant uBar wBar x (Ici 0))
    {w : EuclideanSpace ℝ (Fin n_w)} (hw : w ∈ plant.Wc) :
    ConverseLyapunovData plant ss stab w where
  W := lyapCandidate plant ss stab w
  d₁ := min
    (lyapHorizon stab * Real.exp (-2 * (plantLipConst plant : ℝ) * lyapHorizon stab))
    (lyapHorizon stab * stab.k ^ 2)
  d₂ := lyapHorizon stab * stab.k ^ 2
  d₃ := 1 / 2
  d₄ := 2 * lyapHorizon stab * stab.k *
    Real.exp ((plantLipConst plant : ℝ) * lyapHorizon stab)
  d₅ := 2 * lyapHorizon stab * stab.k *
    (Real.exp ((plantLipConst plant : ℝ) * lyapHorizon stab) + ss.l_hu)
  d₁_pos := lt_min
    (mul_pos (lyapHorizon_pos stab) (Real.exp_pos _))
    (mul_pos (lyapHorizon_pos stab) (sq_pos_of_pos stab.k_pos))
  d₁_le_d₂ := min_le_right _ _
  d₃_pos := by norm_num
  d₄_pos := mul_pos (mul_pos (mul_pos (by norm_num) (lyapHorizon_pos stab)) stab.k_pos)
    (Real.exp_pos _)
  d₅_pos := mul_pos (mul_pos (mul_pos (by norm_num) (lyapHorizon_pos stab)) stab.k_pos)
    (add_pos_of_pos_of_nonneg (Real.exp_pos _) ss.l_hu_nonneg)
  contDiffOn_W := contDiffOn_lyapCandidate plant ss stab w
  lower_bound := fun _ _ u hu ↦
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (lyapCandidate_lower_bound plant ss stab hu hw)
  upper_bound := fun x hx u hu ↦
    lyapCandidate_upper_bound plant ss stab h_complete hx hu hw
  lie_deriv_le := fun x hx u hu ↦
    lyapCandidate_lie_deriv_le plant ss stab h_complete hx hu hw
  norm_fderiv_x_le := fun x hx u hu ↦
    lyapCandidate_norm_fderiv_x_le plant ss stab h_complete hx hu hw
  norm_fderiv_u_le := fun x hx u hu ↦
    lyapCandidate_norm_fderiv_u_le plant ss stab h_complete hx hu hw

/-- **Lemma 2.1 (`\label{lem:converse_plant}`)**: For every fixed $w \in \mathcal{W}_c$, there
exists a $C^1$ converse Lyapunov function $W(x, u)$ with positive constants $d_1 \le d_2, d_3, d_4,
d_5$ satisfying the quadratic bounds, exponential Lie-derivative decay, and partial derivative
bounds on $\mathcal{X}_0 \times \mathcal{U}_c$. -/
theorem exists_converseLyapunov {n n_u n_w : ℕ} (plant : PlantModel n n_u n_w)
    (ss : HasSteadyStateMap plant) (stab : IsPlantExpStable plant ss)
    (h_complete : ∀ uBar ∈ plant.Uc, ∀ wBar ∈ plant.Wc,
      ∀ x₀ ∈ xeqThickening plant ss stab.r0,
        ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
          x 0 = x₀ ∧ IsPlantTrajectoryOn plant uBar wBar x (Ici 0))
    {w : EuclideanSpace ℝ (Fin n_w)} (hw : w ∈ plant.Wc) :
    Nonempty (ConverseLyapunovData plant ss stab w) :=
  ⟨converseLyapunov plant ss stab h_complete hw⟩

/-- **Trajectory Lie-derivative chain-rule bound (Eq. 430–440)**: Along any classical solution
`(x(t), u(t))` of the interconnected closed-loop system (Eq. 5) with $x(t) \in \mathcal{X}_0$ and
$u(t) \in \mathcal{U}_c$, the composite $t \mapsto W(x(t), u(t))$ has within-derivative on `I`
bounded by
$$\frac{d}{dt} W(x(t), u(t)) \le -d_3 \|x(t) - h(u(t), w)\|^2 +
  (d_4 \ell_{h_u} + d_5) \|\dot{u}(t)\| \|x(t) - h(u(t), w)\|.$$ -/
theorem deriv_converseLyapunov_le {n n_u n_w p m : ℕ} {plant : PlantModel n n_u n_w}
    {ss : HasSteadyStateMap plant} {stab : IsPlantExpStable plant ss}
    {prob : ControlProblem n n_u p m} {β η : ℝ} {w : EuclideanSpace ℝ (Fin n_w)}
    (data : ConverseLyapunovData plant ss stab w)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {I : Set ℝ}
    (hsol : IsInterconnectedSolOn plant ss prob β η w x u I)
    {t : ℝ} (ht : t ∈ I) (hx : x t ∈ xeqThickening plant ss stab.r0) (hu : u t ∈ plant.Uc) :
    ∃ dW : ℝ,
      HasDerivWithinAt (fun s ↦ data.W (x s) (u s)) dW I t ∧
      dW ≤ -data.d₃ * ‖x t - ss.h (u t) w‖ ^ 2 +
        (data.d₄ * ss.l_hu + data.d₅) *
          ‖η • safeGradientController ss prob β (x t) (u t)‖ * ‖x t - ss.h (u t) w‖ := by
  have hxX : x t ∈ plant.X := hsol.1 t ht
  have huU : u t ∈ plant.U := plant.Uc_subset_U hu
  have hW_cd : ContDiffAt ℝ 1
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u) ↦ data.W q.1 q.2)
      (x t, u t) :=
    data.contDiffOn_W.contDiffAt ((plant.isOpen_X.prod plant.isOpen_U).mem_nhds ⟨hxX, huU⟩)
  have hW_fderiv : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u) ↦ data.W q.1 q.2)
      (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u) ↦
        data.W q.1 q.2) (x t, u t)) (x t, u t) :=
    (hW_cd.differentiableAt one_ne_zero).hasFDerivAt
  have hpair : HasDerivWithinAt (fun s ↦ (x s, u s))
      (plant.f (x t) (u t) w, η • safeGradientController ss prob β (x t) (u t)) I t :=
    (hsol.2.1 t ht).prodMk (hsol.2.2 t ht)
  let dW := fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u) ↦
      data.W q.1 q.2) (x t, u t)
    (plant.f (x t) (u t) w, η • safeGradientController ss prob β (x t) (u t))
  have hdW : HasDerivWithinAt (fun s ↦ data.W (x s) (u s)) dW I t := by
    simpa [Function.comp_def] using hW_fderiv.comp_hasDerivWithinAt t hpair
  refine ⟨dW, hdW, ?_⟩
  have hWx : HasFDerivAt (fun y ↦ data.W y (u t))
      ((fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u) ↦
        data.W q.1 q.2) (x t, u t)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n_u))))
      (x t) := by
    simpa [Function.comp_def] using
      (hW_fderiv.comp (x t)
        ((hasFDerivAt_id (𝕜 := ℝ) (x t)).prodMk (hasFDerivAt_const (u t) (x t)))).congr_fderiv
        (by ext v; simp)
  have hWu : HasFDerivAt (fun v ↦ data.W (x t) v)
      ((fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u) ↦
        data.W q.1 q.2) (x t, u t)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n_u))))
      (u t) := by
    simpa [Function.comp_def] using
      (hW_fderiv.comp (u t)
        ((hasFDerivAt_const (x t) (u t)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (u t)))).congr_fderiv
        (by ext v; simp)
  have hsplit : dW =
      fderiv ℝ (fun y ↦ data.W y (u t)) (x t) (plant.f (x t) (u t) w) +
      fderiv ℝ (fun v ↦ data.W (x t) v) (u t)
        (η • safeGradientController ss prob β (x t) (u t)) := by
    rw [hWx.fderiv, hWu.fderiv]
    simp only [dW, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [hsplit]
  have hterm1 : fderiv ℝ (fun y ↦ data.W y (u t)) (x t) (plant.f (x t) (u t) w) ≤
      -data.d₃ * ‖x t - ss.h (u t) w‖ ^ 2 :=
    data.lie_deriv_le (x t) hx (u t) hu
  have hterm2 : fderiv ℝ (fun v ↦ data.W (x t) v) (u t)
      (η • safeGradientController ss prob β (x t) (u t)) ≤
      data.d₅ * ‖η • safeGradientController ss prob β (x t) (u t)‖ * ‖x t - ss.h (u t) w‖ := by
    calc fderiv ℝ (fun v ↦ data.W (x t) v) (u t)
          (η • safeGradientController ss prob β (x t) (u t))
        ≤ ‖fderiv ℝ (fun v ↦ data.W (x t) v) (u t)
            (η • safeGradientController ss prob β (x t) (u t))‖ := Real.le_norm_self _
      _ ≤ ‖fderiv ℝ (fun v ↦ data.W (x t) v) (u t)‖ *
            ‖η • safeGradientController ss prob β (x t) (u t)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (data.d₅ * ‖x t - ss.h (u t) w‖) *
            ‖η • safeGradientController ss prob β (x t) (u t)‖ :=
          mul_le_mul_of_nonneg_right (data.norm_fderiv_u_le (x t) hx (u t) hu) (norm_nonneg _)
      _ = data.d₅ * ‖η • safeGradientController ss prob β (x t) (u t)‖ *
            ‖x t - ss.h (u t) w‖ := by ring
  have hextra : 0 ≤ data.d₄ * ss.l_hu *
      ‖η • safeGradientController ss prob β (x t) (u t)‖ * ‖x t - ss.h (u t) w‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg data.d₄_pos.le ss.l_hu_nonneg) (norm_nonneg _))
      (norm_nonneg _)
  linarith

end Papers.arxiv_2311_18020
