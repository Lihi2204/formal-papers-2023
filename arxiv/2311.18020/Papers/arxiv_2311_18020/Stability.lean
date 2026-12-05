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

public import Papers.arxiv_2311_18020.ConverseLyapunov
public import Papers.arxiv_2311_18020.ControllerProperties
public import Papers.arxiv_2311_18020.ControllerJacobian
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Forward Invariance of State Domain and Local Exponential Stability (`arXiv:2311.18020v2`)

Main stability analysis for the interconnected plant-controller closed-loop system from
Section III-B and Section IV-(c)–(d) of Chen, Cothren, Cortés, and Dall'Anese
(`arXiv:2311.18020v2`):

1. **Forward invariance of $\mathcal{X}_1 \subseteq \mathcal{X}_0$ (Lemma 3.3,
   `\label{forward-invariant-X}`)**:
   Defines the invariant state neighborhood
   $\mathcal{X}_1 = \{x \mid \mathrm{dist}(x, \mathcal{X}_{\mathrm{eq}}) <
   \sqrt{d_2 / d_1}(d_0 + \mathrm{diam}(\mathcal{X}_{\mathrm{eq}}))\}$, proves
   $\mathcal{X}_1 \subseteq \mathcal{X}_0$ (`xeqThickening_X1_subset_X0`), and establishes forward
   invariance of $\mathcal{X}_1$ along interconnected closed-loop trajectories
   (`forwardInvariant_X1`).
2. **Stability parameters and positive definiteness of the $2 \times 2$ coupling matrix $M$**:
   Defines $\theta$, $\eta^*_1$, $\eta^*_2$, $M \in \mathbb{R}^{2 \times 2}$, $r_1$, $r_2$, and
   $\bar{r}$, and proves that $M$ is symmetric positive definite with an explicit positive
   quadratic coercivity constant $\lambda_M > 0$ (`matrixM_posDef`) whenever
   $0 < \eta < \min\{\eta^*_1, \eta^*_2\}$.
3. **Local exponential stability (Theorem 3.5, `\label{thm:stability}`)**:
   Combines forward invariance of $\mathcal{U}_c$ (Proposition 3.1), forward invariance of
   $\mathcal{X}_1$ (Lemma 3.3), the composite Lyapunov function
   $v(\tilde{x}, u) = \frac{\theta}{\eta} W(\tilde{x}, u) + \frac{1 - \theta}{\eta} V_\kappa(u)$,
   and right-derivative Lyapunov comparison to prove exponential convergence of
   $\tilde{z}(t) = (x(t) - h(u^*, w), u(t) - u^*)$ (`local_exponential_stability`).

## Main declarations

* `Papers.«arxiv-2311.18020».d0Const`, `x1Radius`, `x1Set`, `xeqThickening_X1_subset_X0`,
  `forwardInvariant_X1`.
* `Papers.«arxiv-2311.18020».thetaParam`, `etaStar1`, `etaStar2`, `stabilityMatrixM`, `r1Param`,
  `r2Param`, `rBarParam`, `matrixM_posDef`.
* `Papers.«arxiv-2311.18020».local_exponential_stability`.

## Source correspondence

* `main_final.tex`:
  - Eq. at lines 321–326: `d0Const`, `x1Radius`, `x1Set`.
  - Lemma 3.3 (`\label{forward-invariant-X}`, lines 330–338, proof lines 428–483):
    `xeqThickening_X1_subset_X0`, `forwardInvariant_X1`.
  - Lines 364, 373, 379–382, 533–548: `thetaParam`, `etaStar1`, `etaStar2`, `stabilityMatrixM`,
    `r1Param`, `r2Param`, `rBarParam`, `matrixM_posDef`.
  - Theorem 3.5 (`\label{thm:stability}`, lines 369–385, proof lines 487–571):
    `local_exponential_stability`.
  - Note on repairs: `xeqThickening_X1_subset_X0` and `forwardInvariant_X1` use the repaired
    factor $(d_4 \ell_{h_u} + d_5)$ in the $\alpha_0$ denominator, and
    `local_exponential_stability` requires the joint initial sublevel bound
    $\bar{r} \|\tilde{z}(t_0)\| < \frac{e_1}{L}(1 - s)$. See `README.md#formalization-notes`.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2311_18020

/-! ### 1. Forward Invariance of $\mathcal{X}_1$ (Lemma 3.3) -/

section ForwardInvariantX1

variable {n n_u n_w p m : ℕ}

/-- Radius parameter $d_0$ in `main_final.tex` Eq. (323):
$d_0 := \max\{\mathrm{dist}(x_0, \mathcal{X}_{\mathrm{eq}}),
\frac{2 (d_4 \ell_{h_u} + d_5) \ell_{F_u} M_u}{d_3} \alpha_0\}$. -/
@[expose] noncomputable def d0Const (plant : PlantModel n n_u n_w) (ss : HasSteadyStateMap plant)
    (d₃ d₄ d₅ l_hu l_Fu M_u α₀ : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max (Metric.infDist x0 (xeq plant ss))
    ((2 * (d₄ * l_hu + d₅) * l_Fu * M_u / d₃) * α₀)

/-- Definitional unfolding of `d0Const`. -/
theorem d0Const_def :
    d0Const (n := n) (n_u := n_u) (n_w := n_w) =
      fun plant ss d₃ d₄ d₅ l_hu l_Fu M_u α₀ x0 ↦
        max (Metric.infDist x0 (xeq plant ss))
          ((2 * (d₄ * l_hu + d₅) * l_Fu * M_u / d₃) * α₀) := rfl

/-- Evaluation of `d0Const`. -/
@[simp, grind =]
theorem d0Const_apply (plant : PlantModel n n_u n_w) (ss : HasSteadyStateMap plant)
    (d₃ d₄ d₅ l_hu l_Fu M_u α₀ : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) :
    d0Const plant ss d₃ d₄ d₅ l_hu l_Fu M_u α₀ x0 =
      max (Metric.infDist x0 (xeq plant ss))
        ((2 * (d₄ * l_hu + d₅) * l_Fu * M_u / d₃) * α₀) := rfl

/-- Invariant neighborhood radius
$R_1 := \sqrt{d_2 / d_1} (d_0 + \mathrm{diam}(\mathcal{X}_{\mathrm{eq}}))$ in
`main_final.tex` line 321. -/
@[expose] noncomputable def x1Radius (plant : PlantModel n n_u n_w) (ss : HasSteadyStateMap plant)
    (d₁ d₂ d₃ d₄ d₅ l_hu l_Fu M_u α₀ : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (d₂ / d₁) *
    (d0Const plant ss d₃ d₄ d₅ l_hu l_Fu M_u α₀ x0 + Metric.diam (xeq plant ss))

/-- Definitional unfolding of `x1Radius`. -/
theorem x1Radius_def :
    x1Radius (n := n) (n_u := n_u) (n_w := n_w) =
      fun plant ss d₁ d₂ d₃ d₄ d₅ l_hu l_Fu M_u α₀ x0 ↦
        Real.sqrt (d₂ / d₁) *
          (d0Const plant ss d₃ d₄ d₅ l_hu l_Fu M_u α₀ x0 + Metric.diam (xeq plant ss)) := rfl

/-- Evaluation of `x1Radius`. -/
@[simp, grind =]
theorem x1Radius_apply (plant : PlantModel n n_u n_w) (ss : HasSteadyStateMap plant)
    (d₁ d₂ d₃ d₄ d₅ l_hu l_Fu M_u α₀ : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) :
    x1Radius plant ss d₁ d₂ d₃ d₄ d₅ l_hu l_Fu M_u α₀ x0 =
      Real.sqrt (d₂ / d₁) *
        (d0Const plant ss d₃ d₄ d₅ l_hu l_Fu M_u α₀ x0 + Metric.diam (xeq plant ss)) := rfl

/-- Forward-invariant state set
$\mathcal{X}_1 := \{x \mid \mathrm{dist}(x, \mathcal{X}_{\mathrm{eq}}) <
\sqrt{d_2 / d_1}(d_0 + \mathrm{diam}(\mathcal{X}_{\mathrm{eq}}))\}$ in
`main_final.tex` line 321. -/
@[expose] noncomputable def x1Set (plant : PlantModel n n_u n_w) (ss : HasSteadyStateMap plant)
    (d₁ d₂ d₃ d₄ d₅ l_hu l_Fu M_u α₀ : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | Metric.infDist x (xeq plant ss) <
    x1Radius plant ss d₁ d₂ d₃ d₄ d₅ l_hu l_Fu M_u α₀ x0}

/-- Definitional unfolding of `x1Set`. -/
theorem x1Set_def :
    x1Set (n := n) (n_u := n_u) (n_w := n_w) =
      fun plant ss d₁ d₂ d₃ d₄ d₅ l_hu l_Fu M_u α₀ x0 ↦
        {x | Metric.infDist x (xeq plant ss) <
          x1Radius plant ss d₁ d₂ d₃ d₄ d₅ l_hu l_Fu M_u α₀ x0} := rfl

/-- Membership characterization for `x1Set`. -/
@[simp, grind =]
theorem mem_x1Set_iff (plant : PlantModel n n_u n_w) (ss : HasSteadyStateMap plant)
    (d₁ d₂ d₃ d₄ d₅ l_hu l_Fu M_u α₀ : ℝ) (x0 x : EuclideanSpace ℝ (Fin n)) :
    x ∈ x1Set plant ss d₁ d₂ d₃ d₄ d₅ l_hu l_Fu M_u α₀ x0 ↔
      Metric.infDist x (xeq plant ss) <
        x1Radius plant ss d₁ d₂ d₃ d₄ d₅ l_hu l_Fu M_u α₀ x0 := Iff.rfl

private lemma xeq_nonempty (plant : PlantModel n n_u n_w) (ss : HasSteadyStateMap plant) :
    (xeq plant ss).Nonempty := by
  obtain ⟨u, hu⟩ := plant.Uc_nonempty
  obtain ⟨w, hw⟩ := plant.Wc_nonempty
  exact ⟨ss.h u w, u, hu, w, hw, rfl⟩

private lemma isCompact_xeq (plant : PlantModel n n_u n_w) (ss : HasSteadyStateMap plant) :
    IsCompact (xeq plant ss) := by
  have himg : xeq plant ss =
      (fun q : EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_w) ↦ ss.h q.1 q.2) ''
        (plant.Uc ×ˢ plant.Wc) := by
    ext x
    exact ⟨fun ⟨u, hu, w, hw, h⟩ ↦ ⟨(u, w), ⟨hu, hw⟩, h⟩,
      fun ⟨⟨u, w⟩, ⟨hu, hw⟩, h⟩ ↦ ⟨u, hu, w, hw, h⟩⟩
  rw [himg]
  refine (plant.isCompact_Uc.prod plant.isCompact_Wc).image_of_continuousOn ?_
  have heq : (fun q : EuclideanSpace ℝ (Fin n_u) × EuclideanSpace ℝ (Fin n_w) ↦ ss.h q.1 q.2) =
      fun q ↦ ss.hu q.1 + ss.hw q.2 := funext fun q ↦ ss.h_eq_add q.1 q.2
  rw [heq]
  exact (ss.contDiffOn_hu.continuousOn.comp continuous_fst.continuousOn
    fun _ hq ↦ plant.Uc_subset_U (Set.mem_prod.mp hq).1).add
    (ss.contDiffOn_hw.continuousOn.comp continuous_snd.continuousOn
      fun _ hq ↦ plant.Wc_subset_W (Set.mem_prod.mp hq).2)

private lemma infDist_le_norm_sub_h {plant : PlantModel n n_u n_w} {ss : HasSteadyStateMap plant}
    {u : EuclideanSpace ℝ (Fin n_u)} (hu : u ∈ plant.Uc)
    {w : EuclideanSpace ℝ (Fin n_w)} (hw : w ∈ plant.Wc)
    (x : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist x (xeq plant ss) ≤ ‖x - ss.h u w‖ := by
  rw [← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem ⟨u, hu, w, hw, rfl⟩

private lemma norm_sub_h_le_infDist_add_diam {plant : PlantModel n n_u n_w}
    {ss : HasSteadyStateMap plant} {u : EuclideanSpace ℝ (Fin n_u)} (hu : u ∈ plant.Uc)
    {w : EuclideanSpace ℝ (Fin n_w)} (hw : w ∈ plant.Wc)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x - ss.h u w‖ ≤ Metric.infDist x (xeq plant ss) + Metric.diam (xeq plant ss) := by
  rw [← dist_eq_norm, ← sub_le_iff_le_add]
  refine (Metric.le_infDist (xeq_nonempty plant ss)).mpr fun y hy ↦ ?_
  have hdiam : dist y (ss.h u w) ≤ Metric.diam (xeq plant ss) :=
    Metric.dist_le_diam_of_mem (isCompact_xeq plant ss).isBounded hy ⟨u, hu, w, hw, rfl⟩
  linarith [dist_triangle x y (ss.h u w)]

private lemma x1Radius_le_r0 {plant : PlantModel n n_u n_w} {ss : HasSteadyStateMap plant}
    {d₁ d₂ d₃ d₄ d₅ l_hu l_Fu M_u α₀ r0 : ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂) (hd₃ : 0 < d₃) (hd₄ : 0 < d₄) (hd₅ : 0 < d₅)
    (hl_hu : 0 ≤ l_hu) (hl_Fu : 0 < l_Fu) (hMu : 0 < M_u)
    (hx0 : Metric.infDist x0 (xeq plant ss) ≤
      Real.sqrt (d₁ / d₂) * r0 - Metric.diam (xeq plant ss))
    (hα₀_le : α₀ ≤ (d₃ / (2 * (d₄ * l_hu + d₅) * l_Fu * M_u)) *
      (Real.sqrt (d₁ / d₂) * r0 - Metric.diam (xeq plant ss))) :
    x1Radius plant ss d₁ d₂ d₃ d₄ d₅ l_hu l_Fu M_u α₀ x0 ≤ r0 := by
  have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ hd₁₂
  let B := Real.sqrt (d₁ / d₂) * r0 - Metric.diam (xeq plant ss)
  let C := 2 * (d₄ * l_hu + d₅) * l_Fu * M_u
  have hC_pos : 0 < C := by positivity
  have hd0_le : d0Const plant ss d₃ d₄ d₅ l_hu l_Fu M_u α₀ x0 ≤ B := by
    rw [d0Const_apply]
    refine max_le hx0 ?_
    have h1 : (C / d₃) * α₀ ≤ (C / d₃) * ((d₃ / C) * B) :=
      mul_le_mul_of_nonneg_left hα₀_le (by positivity)
    have h2 : (C / d₃) * ((d₃ / C) * B) = B := by field_simp [hd₃.ne', hC_pos.ne']
    linarith
  have hsum : d0Const plant ss d₃ d₄ d₅ l_hu l_Fu M_u α₀ x0 + Metric.diam (xeq plant ss) ≤
      Real.sqrt (d₁ / d₂) * r0 := by
    dsimp [B] at hd0_le
    rw [d0Const_apply]
    linarith
  have hsqrt_prod : Real.sqrt (d₂ / d₁) * Real.sqrt (d₁ / d₂) = 1 := by
    rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hd₁.ne', div_self hd₂.ne',
      Real.sqrt_one]
  calc x1Radius plant ss d₁ d₂ d₃ d₄ d₅ l_hu l_Fu M_u α₀ x0
      = Real.sqrt (d₂ / d₁) *
          (d0Const plant ss d₃ d₄ d₅ l_hu l_Fu M_u α₀ x0 + Metric.diam (xeq plant ss)) := rfl
    _ ≤ Real.sqrt (d₂ / d₁) * (Real.sqrt (d₁ / d₂) * r0) :=
        mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
    _ = (Real.sqrt (d₂ / d₁) * Real.sqrt (d₁ / d₂)) * r0 := by ring
    _ = r0 := by rw [hsqrt_prod, one_mul]

/-- **Lemma 3.3(a) (`\label{forward-invariant-X}`)**: under the initial state distance bound and
the repaired $\alpha_0$ upper bound, $\mathcal{X}_1 \subseteq \mathcal{X}_0$. -/
theorem xeqThickening_X1_subset_X0 (plant : PlantModel n n_u n_w) (ss : HasSteadyStateMap plant)
    {d₁ d₂ d₃ d₄ d₅ l_hu l_Fu M_u α₀ r0 : ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂) (hd₃ : 0 < d₃) (hd₄ : 0 < d₄) (hd₅ : 0 < d₅)
    (hl_hu : 0 ≤ l_hu) (hl_Fu : 0 < l_Fu) (hMu : 0 < M_u)
    (_hr0 : Real.sqrt (d₂ / d₁) * Metric.diam (xeq plant ss) < r0)
    (hx0 : Metric.infDist x0 (xeq plant ss) ≤
      Real.sqrt (d₁ / d₂) * r0 - Metric.diam (xeq plant ss))
    (hα₀_le : α₀ ≤ (d₃ / (2 * (d₄ * l_hu + d₅) * l_Fu * M_u)) *
      (Real.sqrt (d₁ / d₂) * r0 - Metric.diam (xeq plant ss))) :
    x1Set plant ss d₁ d₂ d₃ d₄ d₅ l_hu l_Fu M_u α₀ x0 ⊆ xeqThickening plant ss r0 := by
  intro x hx
  have hR1_le := x1Radius_le_r0 (plant := plant) (ss := ss) (x0 := x0)
    hd₁ hd₁₂ hd₃ hd₄ hd₅ hl_hu hl_Fu hMu hx0 hα₀_le
  have hlt : Metric.infDist x (xeq plant ss) < r0 := lt_of_lt_of_le hx hR1_le
  obtain ⟨x_eq, hx_eq, hdist⟩ := (Metric.infDist_lt_iff (xeq_nonempty plant ss)).mp hlt
  exact ⟨x_eq, hx_eq, by rwa [← dist_eq_norm]⟩

private lemma deriv_converseLyapunov_neg_outside_d0 {plant : PlantModel n n_u n_w}
    {ss : HasSteadyStateMap plant} {stab : IsPlantExpStable plant ss}
    {prob : ControlProblem n n_u p m} {β η : ℝ} {w : EuclideanSpace ℝ (Fin n_w)}
    (data : ConverseLyapunovData plant ss stab w)
    {uStar : EuclideanSpace ℝ (Fin n_u)} {l_Fu l_Fx M_u α₀ : ℝ}
    (hl_Fu : 0 < l_Fu) (hl_Fx : 0 < l_Fx) (hMu : 0 < M_u) (hη_pos : 0 < η)
    (hη_le : η ≤ min (data.d₃ / (2 * (data.d₄ * ss.l_hu + data.d₅) * l_Fx)) α₀)
    (hMu_bound : ∀ u ∈ plant.Uc, ‖u - uStar‖ ≤ M_u)
    (hFuStar : safeGradientController ss prob β (ss.h uStar w) uStar = 0)
    (hFu_lip : ∀ u ∈ plant.Uc,
      ‖safeGradientController ss prob β (ss.h u w) u -
        safeGradientController ss prob β (ss.h uStar w) uStar‖ ≤ l_Fu * ‖u - uStar‖)
    (hFx_lip : ∀ x ∈ xeqThickening plant ss stab.r0, ∀ u ∈ plant.Uc,
      ‖safeGradientController ss prob β x u -
        safeGradientController ss prob β (ss.h u w) u‖ ≤ l_Fx * ‖x - ss.h u w‖)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {t0 : ℝ}
    (hsol : IsInterconnectedSolOn plant ss prob β η w x u (Ici t0))
    {t : ℝ} (ht : t ∈ Ici t0) (hx : x t ∈ xeqThickening plant ss stab.r0) (hu : u t ∈ plant.Uc) :
    ∃ dW : ℝ,
      HasDerivWithinAt (fun s ↦ data.W (x s) (u s)) dW (Ici t0) t ∧
      dW ≤ -(data.d₃ / 2) * ‖x t - ss.h (u t) w‖ *
        (‖x t - ss.h (u t) w‖ -
          d0Const plant ss data.d₃ data.d₄ data.d₅ ss.l_hu l_Fu M_u α₀ (x t0)) := by
  obtain ⟨dW, hdW, hdW_le⟩ := deriv_converseLyapunov_le data hsol ht hx hu
  refine ⟨dW, hdW, ?_⟩
  let C := data.d₄ * ss.l_hu + data.d₅
  have hC_pos : 0 < C := by
    have := data.d₄_pos; have := ss.l_hu_nonneg; have := data.d₅_pos; positivity
  let xTil := ‖x t - ss.h (u t) w‖
  have huDot_le : ‖η • safeGradientController ss prob β (x t) (u t)‖ ≤
      η * (l_Fx * xTil + l_Fu * M_u) := by
    rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ hη_pos.le
    have hsplit : safeGradientController ss prob β (x t) (u t) =
        (safeGradientController ss prob β (x t) (u t) -
          safeGradientController ss prob β (ss.h (u t) w) (u t)) +
        (safeGradientController ss prob β (ss.h (u t) w) (u t) -
          safeGradientController ss prob β (ss.h uStar w) uStar) := by
      rw [hFuStar, sub_zero, sub_add_cancel]
    calc ‖safeGradientController ss prob β (x t) (u t)‖
        ≤ ‖safeGradientController ss prob β (x t) (u t) -
            safeGradientController ss prob β (ss.h (u t) w) (u t)‖ +
          ‖safeGradientController ss prob β (ss.h (u t) w) (u t) -
            safeGradientController ss prob β (ss.h uStar w) uStar‖ := by
          conv_lhs => rw [hsplit]
          exact norm_add_le _ _
      _ ≤ l_Fx * xTil + l_Fu * ‖u t - uStar‖ :=
          add_le_add (hFx_lip (x t) hx (u t) hu) (hFu_lip (u t) hu)
      _ ≤ l_Fx * xTil + l_Fu * M_u := by
          have := hMu_bound (u t) hu
          gcongr
  have hη1 : η ≤ data.d₃ / (2 * C * l_Fx) := hη_le.trans (min_le_left _ _)
  have hη2 : η ≤ α₀ := hη_le.trans (min_le_right _ _)
  have hquad_coeff : C * l_Fx * η ≤ data.d₃ / 2 := by
    rw [le_div_iff₀ (by positivity)] at hη1
    linarith
  have hlin_coeff : C * l_Fu * η * M_u ≤
      (data.d₃ / 2) * d0Const plant ss data.d₃ data.d₄ data.d₅ ss.l_hu l_Fu M_u α₀ (x t0) := by
    have hd0_ge : (2 * C * l_Fu * M_u / data.d₃) * α₀ ≤
        d0Const plant ss data.d₃ data.d₄ data.d₅ ss.l_hu l_Fu M_u α₀ (x t0) :=
      le_max_right _ _
    have hmul : (data.d₃ / 2) * ((2 * C * l_Fu * M_u / data.d₃) * α₀) =
        C * l_Fu * α₀ * M_u := by
      have := data.d₃_pos
      field_simp [data.d₃_pos.ne']
    have hnonneg : 0 ≤ C * l_Fu * M_u := by positivity
    calc C * l_Fu * η * M_u = (C * l_Fu * M_u) * η := by ring
      _ ≤ (C * l_Fu * M_u) * α₀ := mul_le_mul_of_nonneg_left hη2 hnonneg
      _ = (data.d₃ / 2) * ((2 * C * l_Fu * M_u / data.d₃) * α₀) := by linarith
      _ ≤ (data.d₃ / 2) *
            d0Const plant ss data.d₃ data.d₄ data.d₅ ss.l_hu l_Fu M_u α₀ (x t0) :=
          mul_le_mul_of_nonneg_left hd0_ge (by have := data.d₃_pos; positivity)
  have hxTil_nn : 0 ≤ xTil := norm_nonneg _
  calc dW ≤ -data.d₃ * xTil ^ 2 + C * ‖η • safeGradientController ss prob β (x t) (u t)‖ * xTil :=
        hdW_le
    _ ≤ -data.d₃ * xTil ^ 2 + C * (η * (l_Fx * xTil + l_Fu * M_u)) * xTil := by
        gcongr
    _ = (-data.d₃ + C * l_Fx * η) * xTil ^ 2 + (C * l_Fu * η * M_u) * xTil := by ring
    _ ≤ (-data.d₃ + data.d₃ / 2) * xTil ^ 2 +
          ((data.d₃ / 2) *
            d0Const plant ss data.d₃ data.d₄ data.d₅ ss.l_hu l_Fu M_u α₀ (x t0)) * xTil := by
        gcongr
    _ = -(data.d₃ / 2) * xTil *
          (xTil - d0Const plant ss data.d₃ data.d₄ data.d₅ ss.l_hu l_Fu M_u α₀ (x t0)) := by ring

/-- **Lemma 3.3(b) (`\label{forward-invariant-X}`)**: along any interconnected closed-loop
trajectory with $u(t) \in \mathcal{U}_c$ for all $t \ge t_0$,
$0 < \eta \le \min\big\{\frac{d_3}{2(d_4 \ell_{h_u} + d_5)\ell_{F_x}}, \alpha_0\big\}$, and
$0 < \mathrm{diam}(\mathcal{X}_{eq}) \lor d_1 < d_2$ (ensuring
$\mathcal{X}_2 \subsetneqq \mathcal{X}_1$), any trajectory initialized in $\mathcal{X}_1$ remains in
$\mathcal{X}_1$ for all $t \ge t_0$. -/
theorem forwardInvariant_X1 {plant : PlantModel n n_u n_w} {ss : HasSteadyStateMap plant}
    {stab : IsPlantExpStable plant ss} {prob : ControlProblem n n_u p m} {β η : ℝ}
    {w : EuclideanSpace ℝ (Fin n_w)} (hw : w ∈ plant.Wc)
    (data : ConverseLyapunovData plant ss stab w)
    {uStar : EuclideanSpace ℝ (Fin n_u)} (_huStar : uStar ∈ plant.Uc)
    {l_Fu l_Fx M_u α₀ : ℝ}
    (hl_Fu : 0 < l_Fu) (hl_Fx : 0 < l_Fx) (hMu : 0 < M_u) (hα₀ : 0 < α₀)
    (hr0 : Real.sqrt (data.d₂ / data.d₁) * Metric.diam (xeq plant ss) < stab.r0)
    (hnondeg : 0 < Metric.diam (xeq plant ss) ∨ data.d₁ < data.d₂)
    (hα₀_le : α₀ ≤ (data.d₃ / (2 * (data.d₄ * ss.l_hu + data.d₅) * l_Fu * M_u)) *
      (Real.sqrt (data.d₁ / data.d₂) * stab.r0 - Metric.diam (xeq plant ss)))
    (hη_pos : 0 < η)
    (hη_le : η ≤ min (data.d₃ / (2 * (data.d₄ * ss.l_hu + data.d₅) * l_Fx)) α₀)
    (hMu_bound : ∀ u ∈ plant.Uc, ‖u - uStar‖ ≤ M_u)
    (hFuStar : safeGradientController ss prob β (ss.h uStar w) uStar = 0)
    (hFu_lip : ∀ u ∈ plant.Uc,
      ‖safeGradientController ss prob β (ss.h u w) u -
        safeGradientController ss prob β (ss.h uStar w) uStar‖ ≤ l_Fu * ‖u - uStar‖)
    (hFx_lip : ∀ x ∈ xeqThickening plant ss stab.r0, ∀ u ∈ plant.Uc,
      ‖safeGradientController ss prob β x u -
        safeGradientController ss prob β (ss.h u w) u‖ ≤ l_Fx * ‖x - ss.h u w‖)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {t0 : ℝ}
    (hsol : IsInterconnectedSolOn plant ss prob β η w x u (Ici t0))
    (hu : ∀ t ≥ t0, u t ∈ plant.Uc)
    (hx0 : Metric.infDist (x t0) (xeq plant ss) ≤
      Real.sqrt (data.d₁ / data.d₂) * stab.r0 - Metric.diam (xeq plant ss))
    (hx0_X1 : x t0 ∈
      x1Set plant ss data.d₁ data.d₂ data.d₃ data.d₄ data.d₅ ss.l_hu l_Fu M_u α₀ (x t0)) :
    ∀ t ≥ t0, x t ∈
      x1Set plant ss data.d₁ data.d₂ data.d₃ data.d₄ data.d₅ ss.l_hu l_Fu M_u α₀ (x t0) := by
  let d₀ := d0Const plant ss data.d₃ data.d₄ data.d₅ ss.l_hu l_Fu M_u α₀ (x t0)
  let R₁ := x1Radius plant ss data.d₁ data.d₂ data.d₃ data.d₄ data.d₅ ss.l_hu l_Fu M_u α₀ (x t0)
  let X₁ := x1Set plant ss data.d₁ data.d₂ data.d₃ data.d₄ data.d₅ ss.l_hu l_Fu M_u α₀ (x t0)
  have hX₁_sub : X₁ ⊆ xeqThickening plant ss stab.r0 :=
    xeqThickening_X1_subset_X0 plant ss data.d₁_pos data.d₁_le_d₂ data.d₃_pos data.d₄_pos
      data.d₅_pos ss.l_hu_nonneg hl_Fu hMu hr0 hx0 hα₀_le
  have hd₂_pos : 0 < data.d₂ := lt_of_lt_of_le data.d₁_pos data.d₁_le_d₂
  have hd₀_pos : 0 < d₀ := by
    have h1 : 0 < (2 * (data.d₄ * ss.l_hu + data.d₅) * l_Fu * M_u / data.d₃) * α₀ := by
      have := data.d₃_pos; have := data.d₄_pos; have := data.d₅_pos; have := ss.l_hu_nonneg
      positivity
    exact lt_of_lt_of_le h1 (le_max_right _ _)
  have hd₀_lt_R₁ : d₀ < R₁ := by
    rcases hnondeg with hdiam | hd12
    · have hsqrt_ge : 1 ≤ Real.sqrt (data.d₂ / data.d₁) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt ((one_le_div data.d₁_pos).mpr data.d₁_le_d₂)
      calc d₀ < d₀ + Metric.diam (xeq plant ss) := by linarith
        _ = 1 * (d₀ + Metric.diam (xeq plant ss)) := by ring
        _ ≤ Real.sqrt (data.d₂ / data.d₁) * (d₀ + Metric.diam (xeq plant ss)) :=
            mul_le_mul_of_nonneg_right hsqrt_ge (by linarith)
    · have hsqrt_gt : 1 < Real.sqrt (data.d₂ / data.d₁) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one ((one_lt_div data.d₁_pos).mpr hd12)
      have hdiam_nn : 0 ≤ Metric.diam (xeq plant ss) := Metric.diam_nonneg
      calc d₀ = 1 * d₀ := by ring
        _ < Real.sqrt (data.d₂ / data.d₁) * d₀ := mul_lt_mul_of_pos_right hsqrt_gt hd₀_pos
        _ ≤ Real.sqrt (data.d₂ / data.d₁) * (d₀ + Metric.diam (xeq plant ss)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
  let g : ℝ → ℝ := fun t ↦ Metric.infDist (x t) (xeq plant ss)
  let V : ℝ → ℝ := fun t ↦ data.W (x t) (u t)
  have hx_cont : ContinuousOn x (Ici t0) := fun t ht ↦ (hsol.2.1 t ht).continuousWithinAt
  have hu_cont : ContinuousOn u (Ici t0) := fun t ht ↦ (hsol.2.2 t ht).continuousWithinAt
  have hg_cont : ContinuousOn g (Ici t0) :=
    (Metric.continuous_infDist_pt (xeq plant ss)).continuousOn.comp hx_cont (mapsTo_univ _ _)
  have hV_cont : ContinuousOn V (Ici t0) := by
    refine data.contDiffOn_W.continuousOn.comp (hx_cont.prodMk hu_cont) ?_
    intro t ht
    exact ⟨hsol.1 t ht, plant.Uc_subset_U (hu t ht)⟩
  let B : ℝ := data.d₂ * (d₀ + Metric.diam (xeq plant ss)) ^ 2
  have hB_eq : B = data.d₁ * R₁ ^ 2 := by
    dsimp [B, R₁, x1Radius, d₀]
    rw [mul_pow, Real.sq_sqrt (div_nonneg hd₂_pos.le data.d₁_pos.le)]
    field_simp [data.d₁_pos.ne']
  by_contra hnot
  push Not at hnot
  obtain ⟨t_bad, ht_bad, hx_bad⟩ := hnot
  have hg_bad : R₁ ≤ g t_bad := not_lt.mp hx_bad
  have hg_t0 : g t0 < R₁ := hx0_X1
  have ht0_lt_bad : t0 < t_bad := lt_of_le_of_ne ht_bad (fun h ↦ by linarith [h ▸ hg_bad])
  let S_exit : Set ℝ := {s ∈ Icc t0 t_bad | R₁ ≤ g s}
  have hS_closed : IsClosed S_exit :=
    (hg_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tStar := sInf S_exit
  have htStar_mem : tStar ∈ S_exit :=
    hS_closed.csInf_mem ⟨t_bad, ⟨ht_bad, le_rfl⟩, hg_bad⟩ ⟨t0, fun _ hs ↦ hs.1.1⟩
  have ht0_lt_Star : t0 < tStar :=
    lt_of_le_of_ne htStar_mem.1.1 (fun h ↦ by linarith [h ▸ htStar_mem.2])
  have hg_lt_Star : ∀ s ∈ Ico t0 tStar, g s < R₁ := fun s hs ↦ by
    by_contra hnot_s
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨t0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans htStar_mem.1.2⟩, not_lt.mp hnot_s⟩)
  have hgStar_eq : g tStar = R₁ := by
    refine le_antisymm ?_ htStar_mem.2
    have hcont : ContinuousWithinAt g (Ico t0 tStar) tStar :=
      (hg_cont tStar htStar_mem.1.1).mono (fun s hs ↦ hs.1)
    have hne : (𝓝[Ico t0 tStar] tStar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT ht0_lt_Star]; infer_instance
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hg_lt_Star s hs).le)
  have hg_t0_le_d0 : g t0 ≤ d₀ := le_max_left _ _
  let S_in : Set ℝ := {s ∈ Icc t0 tStar | g s ≤ d₀}
  have hSin_closed : IsClosed S_in :=
    (hg_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let t1 := sSup S_in
  have ht1_mem : t1 ∈ S_in :=
    hSin_closed.csSup_mem ⟨t0, ⟨le_rfl, ht0_lt_Star.le⟩, hg_t0_le_d0⟩ ⟨tStar, fun _ hs ↦ hs.1.2⟩
  have ht1_lt_Star : t1 < tStar :=
    lt_of_le_of_ne ht1_mem.1.2 (fun h ↦ by linarith [h ▸ ht1_mem.2, hgStar_eq])
  have hg_gt_d0 : ∀ s ∈ Ioc t1 tStar, d₀ < g s := fun s hs ↦ by
    by_contra hnot_s
    exact (not_le_of_gt hs.1)
      (le_csSup ⟨tStar, fun _ h ↦ h.1.2⟩ ⟨⟨ht1_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hnot_s⟩)
  have hg_t1_eq : g t1 = d₀ := by
    refine le_antisymm ht1_mem.2 ?_
    have hcont : ContinuousWithinAt g (Ioc t1 tStar) t1 :=
      (hg_cont t1 ht1_mem.1.1).mono (fun s hs ↦ ht1_mem.1.1.trans hs.1.le)
    have hne : (𝓝[Ioc t1 tStar] t1).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT ht1_lt_Star]; infer_instance
    exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hg_gt_d0 s hs).le)
  have hVt1_le_B : V t1 ≤ B := by
    have hx1_X0 : x t1 ∈ xeqThickening plant ss stab.r0 :=
      hX₁_sub (hg_lt_Star t1 ⟨ht1_mem.1.1, ht1_lt_Star⟩)
    have hnorm : ‖x t1 - ss.h (u t1) w‖ ≤ d₀ + Metric.diam (xeq plant ss) := by
      linarith [norm_sub_h_le_infDist_add_diam (ss := ss) (w := w) (hu t1 ht1_mem.1.1) hw (x t1),
        hg_t1_eq]
    calc V t1 ≤ data.d₂ * ‖x t1 - ss.h (u t1) w‖ ^ 2 :=
          data.upper_bound (x t1) hx1_X0 (u t1) (hu t1 ht1_mem.1.1)
      _ ≤ data.d₂ * (d₀ + Metric.diam (xeq plant ss)) ^ 2 := by
          gcongr
  have hderiv_nonpos : ∀ s ∈ Ico t1 tStar,
      ∃ dW : ℝ, HasDerivWithinAt V dW (Ici s) s ∧ dW ≤ 0 ∧ (t1 < s → dW < 0) := by
    intro s hs
    have hs_t0 : t0 ≤ s := ht1_mem.1.1.trans hs.1
    have hxs_X0 : x s ∈ xeqThickening plant ss stab.r0 := hX₁_sub (hg_lt_Star s ⟨hs_t0, hs.2⟩)
    obtain ⟨dW, hdW, hdW_le⟩ := deriv_converseLyapunov_neg_outside_d0 data hl_Fu hl_Fx hMu hη_pos
      hη_le hMu_bound hFuStar hFu_lip hFx_lip hsol hs_t0 hxs_X0 (hu s hs_t0)
    have hgs_le : g s ≤ ‖x s - ss.h (u s) w‖ :=
      infDist_le_norm_sub_h (ss := ss) (w := w) (hu s hs_t0) hw (x s)
    have hgs_ge : d₀ ≤ g s := by
      rcases hs.1.eq_or_lt with rfl | hgt
      · exact hg_t1_eq.ge
      · exact (hg_gt_d0 s ⟨hgt, hs.2.le⟩).le
    have hxTil_ge : d₀ ≤ ‖x s - ss.h (u s) w‖ := hgs_ge.trans hgs_le
    refine ⟨dW, hdW.mono (Ici_subset_Ici.mpr hs_t0), ?_, ?_⟩
    · have h1 : 0 ≤ (data.d₃ / 2) * ‖x s - ss.h (u s) w‖ *
          (‖x s - ss.h (u s) w‖ - d₀) := by
        have := data.d₃_pos
        have : 0 ≤ ‖x s - ss.h (u s) w‖ - d₀ := sub_nonneg.mpr hxTil_ge
        positivity
      linarith
    · intro hgt
      have hgs_gt : d₀ < g s := hg_gt_d0 s ⟨hgt, hs.2.le⟩
      have h1 : 0 < (data.d₃ / 2) * ‖x s - ss.h (u s) w‖ *
          (‖x s - ss.h (u s) w‖ - d₀) := by
        have := data.d₃_pos
        have : 0 < ‖x s - ss.h (u s) w‖ := lt_of_lt_of_le hd₀_pos hxTil_ge
        have : 0 < ‖x s - ss.h (u s) w‖ - d₀ := by linarith
        positivity
      linarith
  choose V' hVd hV'le hV'lt using fun s (hs : s ∈ Ico t1 tStar) ↦ hderiv_nonpos s hs
  classical
  let V'_tot : ℝ → ℝ := fun s ↦ if hs : s ∈ Ico t1 tStar then V' s hs else 0
  let mMid := (t1 + tStar) / 2
  have ht1_lt_m : t1 < mMid := by dsimp [mMid]; linarith
  have hm_lt_Star : mMid < tStar := by dsimp [mMid]; linarith
  have hVm_le_B : V mMid ≤ B := by
    have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V' := V'_tot) (lam := 0)
      (hV_cont.mono fun s hs ↦ ht1_mem.1.1.trans hs.1)
      (fun s hs ↦ by
        have hs' : s ∈ Ico t1 tStar := ⟨hs.1, hs.2.trans hm_lt_Star⟩
        dsimp [V'_tot]
        rw [dite_eq_left hs']
        exact hVd s hs')
      (fun s hs ↦ by
        have hs' : s ∈ Ico t1 tStar := ⟨hs.1, hs.2.trans hm_lt_Star⟩
        dsimp [V'_tot]
        rw [dite_eq_left hs']
        simpa using hV'le s hs')
      ⟨ht1_lt_m.le, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle
    exact hle.trans hVt1_le_B
  have hVm'_neg : V' mMid ⟨ht1_lt_m.le, hm_lt_Star⟩ < 0 :=
    hV'lt mMid ⟨ht1_lt_m.le, hm_lt_Star⟩ ht1_lt_m
  have hslope : Tendsto (slope V mMid) (𝓝[>] mMid) (𝓝 (V' mMid ⟨ht1_lt_m.le, hm_lt_Star⟩)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp (hVd mMid ⟨ht1_lt_m.le, hm_lt_Star⟩)).mono_left
      (nhdsWithin_mono mMid fun _ (hs : mMid < _) ↦ ⟨hs.le, hs.ne'⟩)
  obtain ⟨m', hm'_neg, hm'_mem⟩ :=
    ((hslope.eventually (Iio_mem_nhds hVm'_neg)).and (Ioo_mem_nhdsGT hm_lt_Star)).exists
  have hm'_lt : V m' < B := by
    have hdiv : (V m' - V mMid) / (m' - mMid) < 0 := by
      simpa [slope_def_field] using hm'_neg
    have hpos : 0 < m' - mMid := sub_pos.mpr hm'_mem.1
    rw [div_lt_iff₀ hpos, zero_mul] at hdiv
    linarith
  have hVtStar_lt_B : V tStar < B := by
    have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V' := V'_tot) (lam := 0)
      (hV_cont.mono fun s hs ↦ ht1_mem.1.1.trans (ht1_lt_m.le.trans (hm'_mem.1.le.trans hs.1)))
      (fun s hs ↦ by
        have hs' : s ∈ Ico t1 tStar := ⟨ht1_lt_m.le.trans (hm'_mem.1.le.trans hs.1), hs.2⟩
        dsimp [V'_tot]
        rw [dite_eq_left hs']
        exact hVd s hs')
      (fun s hs ↦ by
        have hs' : s ∈ Ico t1 tStar := ⟨ht1_lt_m.le.trans (hm'_mem.1.le.trans hs.1), hs.2⟩
        dsimp [V'_tot]
        rw [dite_eq_left hs']
        simpa using hV'le s hs')
      ⟨hm'_mem.2.le, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle
    exact hle.trans_lt hm'_lt
  have hB_le_VtStar : B ≤ V tStar := by
    have hlow : ∀ s ∈ Ico t0 tStar, data.d₁ * g s ^ 2 ≤ V s := fun s hs ↦ by
      have hxs_X0 := hX₁_sub (hg_lt_Star s hs)
      have hgs_le := infDist_le_norm_sub_h (ss := ss) (w := w) (hu s hs.1) hw (x s)
      have hsq : g s ^ 2 ≤ ‖x s - ss.h (u s) w‖ ^ 2 :=
        pow_le_pow_left₀ Metric.infDist_nonneg hgs_le 2
      calc data.d₁ * g s ^ 2
          ≤ data.d₁ * ‖x s - ss.h (u s) w‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsq data.d₁_pos.le
        _ ≤ V s := data.lower_bound (x s) hxs_X0 (u s) (hu s hs.1)
    have hcont_lhs : ContinuousWithinAt (fun s ↦ data.d₁ * g s ^ 2) (Ico t0 tStar) tStar :=
      continuousWithinAt_const.mul
        (((hg_cont tStar htStar_mem.1.1).mono Ico_subset_Ici_self).pow 2)
    have hcont_rhs : ContinuousWithinAt V (Ico t0 tStar) tStar :=
      (hV_cont tStar ht0_lt_Star.le).mono Ico_subset_Ici_self
    have hne : (𝓝[Ico t0 tStar] tStar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT ht0_lt_Star]; infer_instance
    have hlim := le_of_tendsto_of_tendsto hcont_lhs hcont_rhs (eventually_nhdsWithin_of_forall hlow)
    dsimp at hlim
    rw [hgStar_eq, ← hB_eq] at hlim
    exact hlim
  linarith

end ForwardInvariantX1

/-! ### 2. Stability Parameters and Positive Definiteness of $M$ -/

section CouplingMatrix

/-- Optimal Lyapunov weight parameter $\theta$ in `main_final.tex` line 364:
$\theta = \kappa \ell_{F_x} (e_1 \ell_{F_u} (d_4 \ell_{h_u} + d_5) + \kappa \ell_{F_x})^{-1}$. -/
@[expose] noncomputable def thetaParam (d₄ d₅ l_hu l_Fu l_Fx e₁ κ : ℝ) : ℝ :=
  (κ * l_Fx) / (e₁ * l_Fu * (d₄ * l_hu + d₅) + κ * l_Fx)

/-- Definitional unfolding of `thetaParam`. -/
theorem thetaParam_def :
    thetaParam = fun d₄ d₅ l_hu l_Fu l_Fx e₁ κ ↦
      (κ * l_Fx) / (e₁ * l_Fu * (d₄ * l_hu + d₅) + κ * l_Fx) := rfl

/-- Evaluation of `thetaParam`. -/
@[simp, grind =]
theorem thetaParam_apply (d₄ d₅ l_hu l_Fu l_Fx e₁ κ : ℝ) :
    thetaParam d₄ d₅ l_hu l_Fu l_Fx e₁ κ =
      (κ * l_Fx) / (e₁ * l_Fu * (d₄ * l_hu + d₅) + κ * l_Fx) := rfl

/-- First step-size upper bound $\eta^*_1$ in `main_final.tex` line 373:
$\eta^*_1 := \frac{s d_3 e_1}{\ell_{F_x} (d_4 \ell_{h_u} + d_5) (\ell_{F_u} + e_1 s)}$. -/
@[expose] noncomputable def etaStar1 (d₃ d₄ d₅ l_hu l_Fu l_Fx e₁ s : ℝ) : ℝ :=
  (s * d₃ * e₁) / (l_Fx * (d₄ * l_hu + d₅) * (l_Fu + e₁ * s))

/-- Definitional unfolding of `etaStar1`. -/
theorem etaStar1_def :
    etaStar1 = fun d₃ d₄ d₅ l_hu l_Fu l_Fx e₁ s ↦
      (s * d₃ * e₁) / (l_Fx * (d₄ * l_hu + d₅) * (l_Fu + e₁ * s)) := rfl

/-- Evaluation of `etaStar1`. -/
@[simp, grind =]
theorem etaStar1_apply (d₃ d₄ d₅ l_hu l_Fu l_Fx e₁ s : ℝ) :
    etaStar1 d₃ d₄ d₅ l_hu l_Fu l_Fx e₁ s =
      (s * d₃ * e₁) / (l_Fx * (d₄ * l_hu + d₅) * (l_Fu + e₁ * s)) := rfl

/-- Second step-size upper bound $\eta^*_2$ in `main_final.tex` line 373:
$\eta^*_2 := \frac{d_3}{2 (d_4 \ell_{h_u} + d_5) \ell_{F_x}}$. -/
@[expose] noncomputable def etaStar2 (d₃ d₄ d₅ l_hu l_Fx : ℝ) : ℝ :=
  d₃ / (2 * (d₄ * l_hu + d₅) * l_Fx)

/-- Definitional unfolding of `etaStar2`. -/
theorem etaStar2_def :
    etaStar2 = fun d₃ d₄ d₅ l_hu l_Fx ↦
      d₃ / (2 * (d₄ * l_hu + d₅) * l_Fx) := rfl

/-- Evaluation of `etaStar2`. -/
@[simp, grind =]
theorem etaStar2_apply (d₃ d₄ d₅ l_hu l_Fx : ℝ) :
    etaStar2 d₃ d₄ d₅ l_hu l_Fx =
      d₃ / (2 * (d₄ * l_hu + d₅) * l_Fx) := rfl

/-- Symmetric $2 \times 2$ coupling matrix $M \in \mathbb{R}^{2 \times 2}$ in `main_final.tex`
line 364 governing the quadratic Lyapunov derivative bound $-\zeta^\top M \zeta$. -/
@[expose] noncomputable def stabilityMatrixM
    (d₃ d₄ d₅ l_hu l_Fu l_Fx e₁ κ s η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let θ := thetaParam d₄ d₅ l_hu l_Fu l_Fx e₁ κ
  let m11 := (θ / η) * (d₃ - d₄ * l_hu * l_Fx * η - d₅ * l_Fx * η)
  let m12 := -(1 / 2 : ℝ) * (θ * (d₄ * l_hu + d₅) * l_Fu + (1 - θ) * (κ * l_Fx / e₁))
  let m22 := (1 - θ) * κ * s
  !![m11, m12; m12, m22]

/-- Definitional unfolding of `stabilityMatrixM`. -/
theorem stabilityMatrixM_def :
    stabilityMatrixM = fun d₃ d₄ d₅ l_hu l_Fu l_Fx e₁ κ s η ↦
      let θ := thetaParam d₄ d₅ l_hu l_Fu l_Fx e₁ κ
      let m11 := (θ / η) * (d₃ - d₄ * l_hu * l_Fx * η - d₅ * l_Fx * η)
      let m12 := -(1 / 2 : ℝ) * (θ * (d₄ * l_hu + d₅) * l_Fu + (1 - θ) * (κ * l_Fx / e₁))
      let m22 := (1 - θ) * κ * s
      !![m11, m12; m12, m22] := rfl

/-- Evaluation of `stabilityMatrixM`. -/
@[simp, grind =]
theorem stabilityMatrixM_apply (d₃ d₄ d₅ l_hu l_Fu l_Fx e₁ κ s η : ℝ) :
    stabilityMatrixM d₃ d₄ d₅ l_hu l_Fu l_Fx e₁ κ s η =
      let θ := thetaParam d₄ d₅ l_hu l_Fu l_Fx e₁ κ
      let m11 := (θ / η) * (d₃ - d₄ * l_hu * l_Fx * η - d₅ * l_Fx * η)
      let m12 := -(1 / 2 : ℝ) * (θ * (d₄ * l_hu + d₅) * l_Fu + (1 - θ) * (κ * l_Fx / e₁))
      let m22 := (1 - θ) * κ * s
      !![m11, m12; m12, m22] := rfl

/-- Upper comparison constant $r_1 := \max\big\{\frac{\eta}{\theta d_1},
\frac{2 e_2 \eta}{\kappa (1 - \theta)}\big\}$ in `main_final.tex` line 381. -/
@[expose] noncomputable def r1Param (d₁ d₄ d₅ l_hu l_Fu l_Fx e₁ e₂ κ η : ℝ) : ℝ :=
  let θ := thetaParam d₄ d₅ l_hu l_Fu l_Fx e₁ κ
  max (η / (θ * d₁)) (2 * e₂ * η / (κ * (1 - θ)))

/-- Definitional unfolding of `r1Param`. -/
theorem r1Param_def :
    r1Param = fun d₁ d₄ d₅ l_hu l_Fu l_Fx e₁ e₂ κ η ↦
      let θ := thetaParam d₄ d₅ l_hu l_Fu l_Fx e₁ κ
      max (η / (θ * d₁)) (2 * e₂ * η / (κ * (1 - θ))) := rfl

/-- Evaluation of `r1Param`. -/
@[simp, grind =]
theorem r1Param_apply (d₁ d₄ d₅ l_hu l_Fu l_Fx e₁ e₂ κ η : ℝ) :
    r1Param d₁ d₄ d₅ l_hu l_Fu l_Fx e₁ e₂ κ η =
      let θ := thetaParam d₄ d₅ l_hu l_Fu l_Fx e₁ κ
      max (η / (θ * d₁)) (2 * e₂ * η / (κ * (1 - θ))) := rfl

/-- Lower comparison constant $r_2 := \min\big\{\frac{\eta}{\theta d_2},
\frac{2 e_1 \eta}{\kappa (1 - \theta)}\big\}$ in `main_final.tex` line 381. -/
@[expose] noncomputable def r2Param (d₂ d₄ d₅ l_hu l_Fu l_Fx e₁ κ η : ℝ) : ℝ :=
  let θ := thetaParam d₄ d₅ l_hu l_Fu l_Fx e₁ κ
  min (η / (θ * d₂)) (2 * e₁ * η / (κ * (1 - θ)))

/-- Definitional unfolding of `r2Param`. -/
theorem r2Param_def :
    r2Param = fun d₂ d₄ d₅ l_hu l_Fu l_Fx e₁ κ η ↦
      let θ := thetaParam d₄ d₅ l_hu l_Fu l_Fx e₁ κ
      min (η / (θ * d₂)) (2 * e₁ * η / (κ * (1 - θ))) := rfl

/-- Evaluation of `r2Param`. -/
@[simp, grind =]
theorem r2Param_apply (d₂ d₄ d₅ l_hu l_Fu l_Fx e₁ κ η : ℝ) :
    r2Param d₂ d₄ d₅ l_hu l_Fu l_Fx e₁ κ η =
      let θ := thetaParam d₄ d₅ l_hu l_Fu l_Fx e₁ κ
      min (η / (θ * d₂)) (2 * e₁ * η / (κ * (1 - θ))) := rfl

/-- Overshoot multiplier $\bar{r} := \sqrt{\frac{r_1}{r_2}} (1 + \ell_{h_u}^2 + \ell_{h_u})$
in `main_final.tex` line 379. -/
@[expose] noncomputable def rBarParam (d₁ d₂ d₄ d₅ l_hu l_Fu l_Fx e₁ e₂ κ η : ℝ) : ℝ :=
  Real.sqrt (r1Param d₁ d₄ d₅ l_hu l_Fu l_Fx e₁ e₂ κ η /
    r2Param d₂ d₄ d₅ l_hu l_Fu l_Fx e₁ κ η) * (1 + l_hu ^ 2 + l_hu)

/-- Definitional unfolding of `rBarParam`. -/
theorem rBarParam_def :
    rBarParam = fun d₁ d₂ d₄ d₅ l_hu l_Fu l_Fx e₁ e₂ κ η ↦
      Real.sqrt (r1Param d₁ d₄ d₅ l_hu l_Fu l_Fx e₁ e₂ κ η /
        r2Param d₂ d₄ d₅ l_hu l_Fu l_Fx e₁ κ η) * (1 + l_hu ^ 2 + l_hu) := rfl

/-- Evaluation of `rBarParam`. -/
@[simp, grind =]
theorem rBarParam_apply (d₁ d₂ d₄ d₅ l_hu l_Fu l_Fx e₁ e₂ κ η : ℝ) :
    rBarParam d₁ d₂ d₄ d₅ l_hu l_Fu l_Fx e₁ e₂ κ η =
      Real.sqrt (r1Param d₁ d₄ d₅ l_hu l_Fu l_Fx e₁ e₂ κ η /
        r2Param d₂ d₄ d₅ l_hu l_Fu l_Fx e₁ κ η) * (1 + l_hu ^ 2 + l_hu) := rfl

private lemma thetaParam_pos_and_lt_one {d₄ d₅ l_hu l_Fu l_Fx e₁ κ : ℝ}
    (hd₄ : 0 < d₄) (hd₅ : 0 < d₅) (hl_hu : 0 ≤ l_hu)
    (hl_Fu : 0 < l_Fu) (hl_Fx : 0 < l_Fx) (he₁ : 0 < e₁) (hκ : 0 < κ) :
    0 < thetaParam d₄ d₅ l_hu l_Fu l_Fx e₁ κ ∧
      thetaParam d₄ d₅ l_hu l_Fu l_Fx e₁ κ < 1 := by
  have hden : 0 < e₁ * l_Fu * (d₄ * l_hu + d₅) + κ * l_Fx := by positivity
  refine ⟨div_pos (by positivity) hden, ?_⟩
  rw [thetaParam_apply, div_lt_one hden]
  have : 0 < e₁ * l_Fu * (d₄ * l_hu + d₅) := by positivity
  linarith

private lemma twoByTwo_posDef_and_coercive {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      ∃ lamM : ℝ, 0 < lamM ∧
        ∀ ζ : Fin 2 → ℝ,
          lamM * (ζ 0 ^ 2 + ζ 1 ^ 2) ≤
            dotProduct ζ ((!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).mulVec ζ) := by
  have hc : 0 < c := by
    have : 0 < a * c := by linarith [sq_nonneg b]
    exact pos_of_mul_pos_right this ha.le
  have hac : 0 < a + c := by linarith
  let ε : ℝ := (a * c - b ^ 2) / (a + c)
  have hε_pos : 0 < ε := div_pos hdet hac
  have ha_sub_ε : 0 < a - ε := by
    have heq : a - ε = (a ^ 2 + b ^ 2) / (a + c) := by
      dsimp [ε]
      field_simp [hac.ne']
      ring
    rw [heq]
    positivity
  have hquad_eq : ∀ ζ : Fin 2 → ℝ,
      dotProduct ζ ((!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).mulVec ζ) =
        a * ζ 0 ^ 2 + 2 * b * ζ 0 * ζ 1 + c * ζ 1 ^ 2 := by
    intro ζ
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  have hcoerc : ∀ ζ : Fin 2 → ℝ,
      ε * (ζ 0 ^ 2 + ζ 1 ^ 2) ≤
        dotProduct ζ ((!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).mulVec ζ) := by
    intro ζ
    rw [hquad_eq]
    have hε_id : ε * (a + c) = a * c - b ^ 2 := div_mul_cancel₀ _ hac.ne'
    have hsq : 0 ≤ ((a - ε) * ζ 0 + b * ζ 1) ^ 2 + ε ^ 2 * ζ 1 ^ 2 := by positivity
    have hmul : (a - ε) * ((a * ζ 0 ^ 2 + 2 * b * ζ 0 * ζ 1 + c * ζ 1 ^ 2) -
        ε * (ζ 0 ^ 2 + ζ 1 ^ 2)) =
        ((a - ε) * ζ 0 + b * ζ 1) ^ 2 + ε ^ 2 * ζ 1 ^ 2 := by
      calc (a - ε) * ((a * ζ 0 ^ 2 + 2 * b * ζ 0 * ζ 1 + c * ζ 1 ^ 2) -
              ε * (ζ 0 ^ 2 + ζ 1 ^ 2))
          = (a - ε) ^ 2 * ζ 0 ^ 2 + 2 * (a - ε) * b * ζ 0 * ζ 1 +
              (a * c - ε * (a + c) + ε ^ 2) * ζ 1 ^ 2 := by ring
        _ = (a - ε) ^ 2 * ζ 0 ^ 2 + 2 * (a - ε) * b * ζ 0 * ζ 1 +
              (a * c - (a * c - b ^ 2) + ε ^ 2) * ζ 1 ^ 2 := by rw [hε_id]
        _ = ((a - ε) * ζ 0 + b * ζ 1) ^ 2 + ε ^ 2 * ζ 1 ^ 2 := by ring
    have hdiff_nn : 0 ≤ (a * ζ 0 ^ 2 + 2 * b * ζ 0 * ζ 1 + c * ζ 1 ^ 2) -
        ε * (ζ 0 ^ 2 + ζ 1 ^ 2) :=
      nonneg_of_mul_nonneg_right (hmul ▸ hsq) ha_sub_ε
    linarith
  refine ⟨?_, ε, hε_pos, hcoerc⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun ζ hζ ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp only [star_trivial]
    have hne : ζ 0 ≠ 0 ∨ ζ 1 ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hζ (funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2])
    have hsum_pos : 0 < ζ 0 ^ 2 + ζ 1 ^ 2 := by
      rcases hne with h0 | h1
      · have : 0 < ζ 0 ^ 2 := sq_pos_of_ne_zero h0
        have : 0 ≤ ζ 1 ^ 2 := sq_nonneg _
        linarith
      · have : 0 ≤ ζ 0 ^ 2 := sq_nonneg _
        have : 0 < ζ 1 ^ 2 := sq_pos_of_ne_zero h1
        linarith
    exact lt_of_lt_of_le (mul_pos hε_pos hsum_pos) (hcoerc ζ)

/-- **Positive definiteness of the $2 \times 2$ coupling matrix $M$** (`main_final.tex` lines 364,
373–374, 535–548): whenever $0 < \eta < \min\{\eta^*_1, \eta^*_2\}$, the matrix $M$ is symmetric
positive definite and admits a positive coercivity constant $\lambda_M > 0$ with
$\lambda_M (\zeta_0^2 + \zeta_1^2) \le \zeta^\top M \zeta$ for all $\zeta \in \mathbb{R}^2$. -/
theorem matrixM_posDef {d₃ d₄ d₅ l_hu l_Fu l_Fx e₁ κ s η : ℝ}
    (hd₃ : 0 < d₃) (hd₄ : 0 < d₄) (hd₅ : 0 < d₅) (hl_hu : 0 ≤ l_hu)
    (hl_Fu : 0 < l_Fu) (hl_Fx : 0 < l_Fx) (he₁ : 0 < e₁) (hκ : 0 < κ) (hs : 0 < s)
    (hη_pos : 0 < η)
    (hη_lt : η < min (etaStar1 d₃ d₄ d₅ l_hu l_Fu l_Fx e₁ s)
      (etaStar2 d₃ d₄ d₅ l_hu l_Fx)) :
    (stabilityMatrixM d₃ d₄ d₅ l_hu l_Fu l_Fx e₁ κ s η).PosDef ∧
      ∃ lamM : ℝ, 0 < lamM ∧
        ∀ ζ : Fin 2 → ℝ,
          lamM * (ζ 0 ^ 2 + ζ 1 ^ 2) ≤
            dotProduct ζ
              ((stabilityMatrixM d₃ d₄ d₅ l_hu l_Fu l_Fx e₁ κ s η).mulVec ζ) := by
  let C := d₄ * l_hu + d₅
  have hC_pos : 0 < C := by positivity
  obtain ⟨hθ_pos, hθ_lt1⟩ := thetaParam_pos_and_lt_one hd₄ hd₅ hl_hu hl_Fu hl_Fx he₁ hκ
  let θ := thetaParam d₄ d₅ l_hu l_Fu l_Fx e₁ κ
  let m11 := (θ / η) * (d₃ - d₄ * l_hu * l_Fx * η - d₅ * l_Fx * η)
  let m12 := -(1 / 2 : ℝ) * (θ * (d₄ * l_hu + d₅) * l_Fu + (1 - θ) * (κ * l_Fx / e₁))
  let m22 := (1 - θ) * κ * s
  have hη1 : η < etaStar1 d₃ d₄ d₅ l_hu l_Fu l_Fx e₁ s := lt_of_lt_of_le hη_lt (min_le_left _ _)
  have hη2 : η < etaStar2 d₃ d₄ d₅ l_hu l_Fx := lt_of_lt_of_le hη_lt (min_le_right _ _)
  have hm11_pos : 0 < m11 := by
    rw [etaStar2_apply] at hη2
    rw [lt_div_iff₀ (by positivity)] at hη2
    have hfac : 0 < d₃ - d₄ * l_hu * l_Fx * η - d₅ * l_Fx * η := by
      have : (d₄ * l_hu + d₅) * l_Fx * η < d₃ := by linarith
      linarith
    exact mul_pos (div_pos hθ_pos hη_pos) hfac
  have hdet_pos : 0 < m11 * m22 - m12 ^ 2 := by
    rw [etaStar1_apply] at hη1
    rw [lt_div_iff₀ (by positivity)] at hη1
    have hnum_pos : 0 < s * d₃ * e₁ - η * (l_Fx * C * (l_Fu + e₁ * s)) := by linarith
    let D := e₁ * l_Fu * C + κ * l_Fx
    have hD_pos : 0 < D := by positivity
    have hθ_eq : θ = (κ * l_Fx) / D := rfl
    have h1θ_eq : 1 - θ = (e₁ * l_Fu * C) / D := by
      rw [hθ_eq]
      field_simp [hD_pos.ne']
      ring
    have hdet_id : m11 * m22 - m12 ^ 2 =
        (κ ^ 2 * l_Fx * l_Fu * C / (D ^ 2 * η)) *
          (s * d₃ * e₁ - η * (l_Fx * C * (l_Fu + e₁ * s))) := by
      dsimp [m11, m12, m22]
      rw [hθ_eq, show 1 - (κ * l_Fx) / D = (e₁ * l_Fu * C) / D from hθ_eq ▸ h1θ_eq]
      field_simp [hD_pos.ne', hη_pos.ne', he₁.ne']
      ring
    rw [hdet_id]
    exact mul_pos (by positivity) hnum_pos
  simpa [stabilityMatrixM_apply, θ, m11, m12, m22] using
    twoByTwo_posDef_and_coercive hm11_pos hdet_pos

end CouplingMatrix

/-! ### 3. Local Exponential Stability (Theorem 3.5) -/

section MainStability

variable {n n_u n_w p m : ℕ}

private lemma combinedLyapunov_sandwich
    {d₁ d₂ e₁ e₂ κ η θ r1 r2 W V a b : ℝ}
    (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂) (he₁ : 0 < e₁) (he₁₂ : e₁ ≤ e₂)
    (hκ : 0 < κ) (hη : 0 < η) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hr1_eq : r1 = max (η / (θ * d₁)) (2 * e₂ * η / (κ * (1 - θ))))
    (hr2_eq : r2 = min (η / (θ * d₂)) (2 * e₁ * η / (κ * (1 - θ))))
    (hW_low : d₁ * a ^ 2 ≤ W) (hW_up : W ≤ d₂ * a ^ 2)
    (hV_low : (κ / (2 * e₂)) * b ^ 2 ≤ V) (hV_up : V ≤ (κ / (2 * e₁)) * b ^ 2) :
    0 < r2 ∧ r2 ≤ r1 ∧
      r2 * ((θ / η) * W + (1 - θ) * ((1 / η) * V)) ≤ a ^ 2 + b ^ 2 ∧
      a ^ 2 + b ^ 2 ≤ r1 * ((θ / η) * W + (1 - θ) * ((1 / η) * V)) := by
  have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ hd₁₂
  have he₂ : 0 < e₂ := lt_of_lt_of_le he₁ he₁₂
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hr2_pos : 0 < r2 := by
    rw [hr2_eq]
    exact lt_min (div_pos hη (mul_pos hθ hd₂)) (div_pos (by positivity) (mul_pos hκ h1θ))
  have hr2_le_r1 : r2 ≤ r1 := by
    rw [hr2_eq, hr1_eq]
    have hleft : η / (θ * d₂) ≤ η / (θ * d₁) := by gcongr
    exact (min_le_left _ _).trans (hleft.trans (le_max_left _ _))
  have hr1_pos : 0 < r1 := lt_of_lt_of_le hr2_pos hr2_le_r1
  let vVal := (θ / η) * W + (1 - θ) * ((1 / η) * V)
  refine ⟨hr2_pos, hr2_le_r1, ?_, ?_⟩
  · have hr2_1 : r2 * (θ * d₂ / η) ≤ 1 := by
      have hle : r2 ≤ η / (θ * d₂) := by rw [hr2_eq]; exact min_le_left _ _
      rw [le_div_iff₀ (mul_pos hθ hd₂)] at hle
      calc r2 * (θ * d₂ / η) = (r2 * (θ * d₂)) / η := by ring
        _ ≤ η / η := div_le_div_of_nonneg_right hle hη.le
        _ = 1 := div_self hη.ne'
    have hr2_2 : r2 * ((1 - θ) * κ / (2 * e₁ * η)) ≤ 1 := by
      have hle : r2 ≤ 2 * e₁ * η / (κ * (1 - θ)) := by rw [hr2_eq]; exact min_le_right _ _
      rw [le_div_iff₀ (mul_pos hκ h1θ)] at hle
      have hden : 0 < 2 * e₁ * η := by positivity
      calc r2 * ((1 - θ) * κ / (2 * e₁ * η))
          = (r2 * (κ * (1 - θ))) / (2 * e₁ * η) := by ring
        _ ≤ (2 * e₁ * η) / (2 * e₁ * η) := div_le_div_of_nonneg_right hle hden.le
        _ = 1 := div_self hden.ne'
    have hv_up : vVal ≤ (θ * d₂ / η) * a ^ 2 + ((1 - θ) * κ / (2 * e₁ * η)) * b ^ 2 := by
      dsimp [vVal]
      have h1 : (θ / η) * W ≤ (θ * d₂ / η) * a ^ 2 := by
        calc (θ / η) * W ≤ (θ / η) * (d₂ * a ^ 2) :=
              mul_le_mul_of_nonneg_left hW_up (div_nonneg hθ.le hη.le)
          _ = (θ * d₂ / η) * a ^ 2 := by ring
      have h2 : (1 - θ) * ((1 / η) * V) ≤ ((1 - θ) * κ / (2 * e₁ * η)) * b ^ 2 := by
        calc (1 - θ) * ((1 / η) * V)
            ≤ (1 - θ) * ((1 / η) * ((κ / (2 * e₁)) * b ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hV_up (one_div_nonneg.mpr hη.le)) h1θ.le
          _ = ((1 - θ) * κ / (2 * e₁ * η)) * b ^ 2 := by ring
      linarith
    calc r2 * vVal
        ≤ r2 * ((θ * d₂ / η) * a ^ 2 + ((1 - θ) * κ / (2 * e₁ * η)) * b ^ 2) :=
          mul_le_mul_of_nonneg_left hv_up hr2_pos.le
      _ = (r2 * (θ * d₂ / η)) * a ^ 2 + (r2 * ((1 - θ) * κ / (2 * e₁ * η))) * b ^ 2 := by ring
      _ ≤ 1 * a ^ 2 + 1 * b ^ 2 := by gcongr
      _ = a ^ 2 + b ^ 2 := by ring
  · have hr1_1 : 1 ≤ r1 * (θ * d₁ / η) := by
      have hle : η / (θ * d₁) ≤ r1 := by rw [hr1_eq]; exact le_max_left _ _
      rw [div_le_iff₀ (mul_pos hθ hd₁)] at hle
      calc 1 = η / η := (div_self hη.ne').symm
        _ ≤ (r1 * (θ * d₁)) / η := div_le_div_of_nonneg_right hle hη.le
        _ = r1 * (θ * d₁ / η) := by ring
    have hr1_2 : 1 ≤ r1 * ((1 - θ) * κ / (2 * e₂ * η)) := by
      have hle : 2 * e₂ * η / (κ * (1 - θ)) ≤ r1 := by rw [hr1_eq]; exact le_max_right _ _
      rw [div_le_iff₀ (mul_pos hκ h1θ)] at hle
      have hden : 0 < 2 * e₂ * η := by positivity
      calc 1 = (2 * e₂ * η) / (2 * e₂ * η) := (div_self hden.ne').symm
        _ ≤ (r1 * (κ * (1 - θ))) / (2 * e₂ * η) := div_le_div_of_nonneg_right hle hden.le
        _ = r1 * ((1 - θ) * κ / (2 * e₂ * η)) := by ring
    have hv_low : (θ * d₁ / η) * a ^ 2 + ((1 - θ) * κ / (2 * e₂ * η)) * b ^ 2 ≤ vVal := by
      dsimp [vVal]
      have h1 : (θ * d₁ / η) * a ^ 2 ≤ (θ / η) * W := by
        calc (θ * d₁ / η) * a ^ 2 = (θ / η) * (d₁ * a ^ 2) := by ring
          _ ≤ (θ / η) * W := mul_le_mul_of_nonneg_left hW_low (div_nonneg hθ.le hη.le)
      have h2 : ((1 - θ) * κ / (2 * e₂ * η)) * b ^ 2 ≤ (1 - θ) * ((1 / η) * V) := by
        calc ((1 - θ) * κ / (2 * e₂ * η)) * b ^ 2
            = (1 - θ) * ((1 / η) * ((κ / (2 * e₂)) * b ^ 2)) := by ring
          _ ≤ (1 - θ) * ((1 / η) * V) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hV_low (one_div_nonneg.mpr hη.le)) h1θ.le
      linarith
    calc a ^ 2 + b ^ 2
        = 1 * a ^ 2 + 1 * b ^ 2 := by ring
      _ ≤ (r1 * (θ * d₁ / η)) * a ^ 2 + (r1 * ((1 - θ) * κ / (2 * e₂ * η))) * b ^ 2 := by gcongr
      _ = r1 * ((θ * d₁ / η) * a ^ 2 + ((1 - θ) * κ / (2 * e₂ * η)) * b ^ 2) := by ring
      _ ≤ r1 * vVal := mul_le_mul_of_nonneg_left hv_low hr1_pos.le

private lemma combinedLyapunov_deriv_le
    {d₃ d₄ d₅ l_hu l_Fu l_Fx e₁ κ s η dW dV a b : ℝ}
    (hθ_pos : 0 < thetaParam d₄ d₅ l_hu l_Fu l_Fx e₁ κ)
    (hθ_lt1 : thetaParam d₄ d₅ l_hu l_Fu l_Fx e₁ κ < 1)
    (hη_pos : 0 < η)
    (hW_step : dW ≤ (-d₃ + d₄ * l_hu * l_Fx * η + d₅ * l_Fx * η) * a ^ 2 +
      ((d₄ * l_hu + d₅) * l_Fu * η) * a * b)
    (hV_step : dV ≤ -κ * s * b ^ 2 + (κ * l_Fx / e₁) * b * a) :
    (thetaParam d₄ d₅ l_hu l_Fu l_Fx e₁ κ / η) * dW +
        (1 - thetaParam d₄ d₅ l_hu l_Fu l_Fx e₁ κ) * dV ≤
      -dotProduct ![a, b]
        ((stabilityMatrixM d₃ d₄ d₅ l_hu l_Fu l_Fx e₁ κ s η).mulVec ![a, b]) := by
  let θ := thetaParam d₄ d₅ l_hu l_Fu l_Fx e₁ κ
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  have hdot : dotProduct ![a, b]
      ((stabilityMatrixM d₃ d₄ d₅ l_hu l_Fu l_Fx e₁ κ s η).mulVec ![a, b]) =
      ((θ / η) * (d₃ - d₄ * l_hu * l_Fx * η - d₅ * l_Fx * η)) * a ^ 2 +
      (-(θ * (d₄ * l_hu + d₅) * l_Fu + (1 - θ) * (κ * l_Fx / e₁))) * a * b +
      ((1 - θ) * κ * s) * b ^ 2 := by
    simp [stabilityMatrixM_apply, θ, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [hdot]
  have h1 : (θ / η) * dW ≤ (θ / η) * ((-d₃ + d₄ * l_hu * l_Fx * η + d₅ * l_Fx * η) * a ^ 2 +
      ((d₄ * l_hu + d₅) * l_Fu * η) * a * b) :=
    mul_le_mul_of_nonneg_left hW_step (div_nonneg hθ_pos.le hη_pos.le)
  have h2 : (1 - θ) * dV ≤ (1 - θ) * (-κ * s * b ^ 2 + (κ * l_Fx / e₁) * b * a) :=
    mul_le_mul_of_nonneg_left hV_step h1θ.le
  have hid : (θ / η) * ((-d₃ + d₄ * l_hu * l_Fx * η + d₅ * l_Fx * η) * a ^ 2 +
      ((d₄ * l_hu + d₅) * l_Fu * η) * a * b) +
      (1 - θ) * (-κ * s * b ^ 2 + (κ * l_Fx / e₁) * b * a) =
      -(((θ / η) * (d₃ - d₄ * l_hu * l_Fx * η - d₅ * l_Fx * η)) * a ^ 2 +
      (-(θ * (d₄ * l_hu + d₅) * l_Fu + (1 - θ) * (κ * l_Fx / e₁))) * a * b +
      ((1 - θ) * κ * s) * b ^ 2) := by
    field_simp [hη_pos.ne']
    ring
  linarith

private lemma zTilde_zeta_norm_sq_equiv {plant : PlantModel n n_u n_w}
    {ss : HasSteadyStateMap plant} {w : EuclideanSpace ℝ (Fin n_w)}
    {uStar : EuclideanSpace ℝ (Fin n_u)}
    (hhu_lip : ∀ u ∈ plant.Uc, ‖ss.h u w - ss.h uStar w‖ ≤ ss.l_hu * ‖u - uStar‖)
    {u : EuclideanSpace ℝ (Fin n_u)} (hu : u ∈ plant.Uc)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x - ss.h uStar w‖ ^ 2 + ‖u - uStar‖ ^ 2 ≤
      (1 + ss.l_hu ^ 2 + ss.l_hu) * (‖x - ss.h u w‖ ^ 2 + ‖u - uStar‖ ^ 2) ∧
    ‖x - ss.h u w‖ ^ 2 + ‖u - uStar‖ ^ 2 ≤
      (1 + ss.l_hu ^ 2 + ss.l_hu) * (‖x - ss.h uStar w‖ ^ 2 + ‖u - uStar‖ ^ 2) := by
  have hl_nn : 0 ≤ ss.l_hu := ss.l_hu_nonneg
  have hh_dist : ‖ss.h u w - ss.h uStar w‖ ≤ ss.l_hu * ‖u - uStar‖ := hhu_lip u hu
  have hstep : ∀ a c b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ c + ss.l_hu * b →
      a ^ 2 + b ^ 2 ≤ (1 + ss.l_hu ^ 2 + ss.l_hu) * (c ^ 2 + b ^ 2) := by
    intro a c b ha hb hac
    have ha2 : a ^ 2 ≤ (c + ss.l_hu * b) ^ 2 := by nlinarith
    have h2cb : 2 * c * b ≤ c ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (c - b)]
    nlinarith [sq_nonneg ss.l_hu, sq_nonneg c, sq_nonneg b]
  refine ⟨hstep _ _ _ (norm_nonneg _) (norm_nonneg _) ?_,
    hstep _ _ _ (norm_nonneg _) (norm_nonneg _) ?_⟩
  · calc ‖x - ss.h uStar w‖
        = ‖(x - ss.h u w) + (ss.h u w - ss.h uStar w)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x - ss.h u w‖ + ‖ss.h u w - ss.h uStar w‖ := norm_add_le _ _
      _ ≤ ‖x - ss.h u w‖ + ss.l_hu * ‖u - uStar‖ := by linarith
  · calc ‖x - ss.h u w‖
        = ‖(x - ss.h uStar w) - (ss.h u w - ss.h uStar w)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖x - ss.h uStar w‖ + ‖ss.h u w - ss.h uStar w‖ := norm_sub_le _ _
      _ ≤ ‖x - ss.h uStar w‖ + ss.l_hu * ‖u - uStar‖ := by linarith

/-- **Theorem 3.5 (`\label{thm:stability}`, local exponential stability)**:
Under Assumptions 1–5 (`HasSteadyStateMap`, `IsPlantExpStable`, `HasInputSetRegularity`,
`HasOptimizerRegularity`, `HasControllerFeasibility`), input MFCQ, local Lipschitz regularity of
$F_\beta$, and initial conditions in $\mathcal{X}_1 \times \mathcal{U}_c$ inside the joint Lyapunov
sublevel set $\bar{r} \|\tilde{z}(t_0)\| < \frac{e_1}{L}(1 - s)$, the coupling matrix $M$ is
positive definite and the closed-loop error $\tilde{z}(t) = (x(t) - h(u^*, w), u(t) - u^*)$
satisfies
$$\|\tilde{z}(t)\|_2 \le \bar{r} \|\tilde{z}(t_0)\|_2
  \exp\left(-\frac{1}{2} \lambda_M r_2 (t - t_0)\right) \qquad \forall t \ge t_0.$$ -/
theorem local_exponential_stability
    {plant : PlantModel n n_u n_w} {ss : HasSteadyStateMap plant}
    {stab : IsPlantExpStable plant ss} {prob : ControlProblem n n_u p m} {β : ℝ}
    {w : EuclideanSpace ℝ (Fin n_w)} {uStar : EuclideanSpace ℝ (Fin n_u)}
    (hw : w ∈ plant.Wc) (huStar : uStar ∈ plant.Uc)
    (hreg : HasInputSetRegularity plant prob)
    (hfeas : HasControllerFeasibility ss prob β)
    (hmfcq : ∀ u ∈ plant.Uc, ∃ d : EuclideanSpace ℝ (Fin n_u),
      ∀ i : Fin m, prob.γ u i = 0 → inner ℝ (gradient (fun v ↦ prob.γ v i) u) d < 0)
    (hFlip : ∀ x₀ ∈ plant.X, ∀ u₀ ∈ plant.Uc,
      ∃ r > 0, ∃ L : ℝ≥0,
        LipschitzOnWith L
          (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n_u) ↦
            safeGradientController ss prob β z.1 z.2)
          (Metric.ball (x₀, u₀) r))
    (plantData : ConverseLyapunovData plant ss stab w)
    (ctrlData : ControllerLyapunovData ss prob β w uStar)
    {l_Fu l_Fx M_u α₀ : ℝ}
    (hl_Fu : 0 < l_Fu) (hl_Fx : 0 < l_Fx) (hMu : 0 < M_u) (hα₀ : 0 < α₀)
    (hhu_lip : ∀ u ∈ plant.Uc, ‖ss.h u w - ss.h uStar w‖ ≤ ss.l_hu * ‖u - uStar‖)
    (hMu_bound : ∀ u ∈ plant.Uc, ‖u - uStar‖ ≤ M_u)
    (hFu_lip : ∀ u ∈ plant.Uc,
      ‖safeGradientController ss prob β (ss.h u w) u -
        safeGradientController ss prob β (ss.h uStar w) uStar‖ ≤ l_Fu * ‖u - uStar‖)
    (hFx_lip : ∀ x ∈ xeqThickening plant ss stab.r0, ∀ u ∈ plant.Uc,
      ‖safeGradientController ss prob β x u -
        safeGradientController ss prob β (ss.h u w) u‖ ≤ l_Fx * ‖x - ss.h u w‖)
    (hr0 : Real.sqrt (plantData.d₂ / plantData.d₁) * Metric.diam (xeq plant ss) < stab.r0)
    (hnondeg : 0 < Metric.diam (xeq plant ss) ∨ plantData.d₁ < plantData.d₂)
    (hα₀_le : α₀ ≤ (plantData.d₃ / (2 * (plantData.d₄ * ss.l_hu + plantData.d₅) * l_Fu * M_u)) *
      (Real.sqrt (plantData.d₁ / plantData.d₂) * stab.r0 - Metric.diam (xeq plant ss)))
    {κ s η : ℝ} (hκ : 0 < κ)
    (hs : s ∈ Set.Ioc (sMin ctrlData.e1 ctrlData.L ctrlData.δ) 1)
    (hη_pos : 0 < η)
    (hη_lt : η < min (etaStar1 plantData.d₃ plantData.d₄ plantData.d₅ ss.l_hu l_Fu l_Fx
        ctrlData.e1 s)
      (min (etaStar2 plantData.d₃ plantData.d₄ plantData.d₅ ss.l_hu l_Fx) α₀))
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {t0 : ℝ}
    (hsol : IsInterconnectedSolOn plant ss prob β η w x u (Ici t0))
    (hu0 : u t0 ∈ plant.Uc)
    (hx0 : Metric.infDist (x t0) (xeq plant ss) ≤
      Real.sqrt (plantData.d₁ / plantData.d₂) * stab.r0 - Metric.diam (xeq plant ss))
    (hx0_X1 : x t0 ∈ x1Set plant ss plantData.d₁ plantData.d₂ plantData.d₃ plantData.d₄
      plantData.d₅ ss.l_hu l_Fu M_u α₀ (x t0))
    (hz0 : rBarParam plantData.d₁ plantData.d₂ plantData.d₄ plantData.d₅ ss.l_hu l_Fu l_Fx
        ctrlData.e1 ctrlData.e2 κ η *
      ‖WithLp.toLp 2 (x t0 - ss.h uStar w, u t0 - uStar)‖ <
        (ctrlData.e1 / ctrlData.L) * (1 - s)) :
    let M := stabilityMatrixM plantData.d₃ plantData.d₄ plantData.d₅
      ss.l_hu l_Fu l_Fx ctrlData.e1 κ s η
    let r2 := r2Param plantData.d₂ plantData.d₄ plantData.d₅
      ss.l_hu l_Fu l_Fx ctrlData.e1 κ η
    let rBar := rBarParam plantData.d₁ plantData.d₂ plantData.d₄ plantData.d₅
      ss.l_hu l_Fu l_Fx ctrlData.e1 ctrlData.e2 κ η
    M.PosDef ∧
      ∃ lamM : ℝ, 0 < lamM ∧
        (∀ ζ : Fin 2 → ℝ, lamM * (ζ 0 ^ 2 + ζ 1 ^ 2) ≤ dotProduct ζ (M.mulVec ζ)) ∧
        ∀ t ≥ t0,
          ‖WithLp.toLp 2 (x t - ss.h uStar w, u t - uStar)‖ ≤
            rBar * ‖WithLp.toLp 2 (x t0 - ss.h uStar w, u t0 - uStar)‖ *
              Real.exp (-(1 / 2 : ℝ) * lamM * r2 * (t - t0)) := by
  have hs_pos : 0 < s := by
    have hsMin_nn : 0 ≤ sMin ctrlData.e1 ctrlData.L ctrlData.δ := by
      rw [sMin_apply]
      split_ifs with h
      · exact le_rfl
      · push Not at h
        have : ctrlData.δ * ctrlData.L / ctrlData.e1 < 1 := by
          rw [div_lt_one ctrlData.e1_pos]
          rw [lt_div_iff₀ ctrlData.L_pos] at h
          exact h
        linarith
    exact lt_of_le_of_lt hsMin_nn hs.1
  have hη_M : η < min (etaStar1 plantData.d₃ plantData.d₄ plantData.d₅ ss.l_hu l_Fu l_Fx
      ctrlData.e1 s) (etaStar2 plantData.d₃ plantData.d₄ plantData.d₅ ss.l_hu l_Fx) :=
    lt_min (lt_of_lt_of_le hη_lt (min_le_left _ _))
      (lt_of_lt_of_le (lt_of_lt_of_le hη_lt (min_le_right _ _)) (min_le_left _ _))
  obtain ⟨hM_posDef, lamM, hlamM_pos, hlamM_coerc⟩ :=
    matrixM_posDef plantData.d₃_pos plantData.d₄_pos
      plantData.d₅_pos ss.l_hu_nonneg hl_Fu hl_Fx ctrlData.e1_pos hκ hs_pos hη_pos hη_M
  refine ⟨hM_posDef, lamM, hlamM_pos, hlamM_coerc, ?_⟩
  have hFuStar : safeGradientController ss prob β (ss.h uStar w) uStar = 0 := by
    have htb := ctrlData.taylor_bound uStar (Metric.mem_ball_self ctrlData.δ_pos)
    simpa using htb
  have hu_inv : ∀ t ≥ t0, u t ∈ plant.Uc :=
    forwardInvariant_Uc hreg hfeas hη_pos hmfcq hFlip hsol hu0
  have hη_X1 : η ≤ min (plantData.d₃ / (2 * (plantData.d₄ * ss.l_hu + plantData.d₅) * l_Fx)) α₀ :=
    le_min (lt_of_lt_of_le (lt_of_lt_of_le hη_lt (min_le_right _ _)) (min_le_left _ _)).le
      (lt_of_lt_of_le (lt_of_lt_of_le hη_lt (min_le_right _ _)) (min_le_right _ _)).le
  have hx_X1 : ∀ t ≥ t0, x t ∈ x1Set plant ss plantData.d₁ plantData.d₂ plantData.d₃
      plantData.d₄ plantData.d₅ ss.l_hu l_Fu M_u α₀ (x t0) :=
    forwardInvariant_X1 hw plantData huStar hl_Fu hl_Fx hMu hα₀ hr0 hnondeg hα₀_le hη_pos hη_X1
      hMu_bound hFuStar hFu_lip hFx_lip hsol hu_inv hx0 hx0_X1
  have hX1_sub : x1Set plant ss plantData.d₁ plantData.d₂ plantData.d₃ plantData.d₄ plantData.d₅
      ss.l_hu l_Fu M_u α₀ (x t0) ⊆ xeqThickening plant ss stab.r0 :=
    xeqThickening_X1_subset_X0 plant ss plantData.d₁_pos plantData.d₁_le_d₂ plantData.d₃_pos
      plantData.d₄_pos plantData.d₅_pos ss.l_hu_nonneg hl_Fu hMu hr0 hx0 hα₀_le
  have hx_X0 : ∀ t ≥ t0, x t ∈ xeqThickening plant ss stab.r0 := fun t ht ↦ hX1_sub (hx_X1 t ht)
  obtain ⟨hθ_pos, hθ_lt1⟩ := thetaParam_pos_and_lt_one plantData.d₄_pos plantData.d₅_pos
    ss.l_hu_nonneg hl_Fu hl_Fx ctrlData.e1_pos hκ
  let θ := thetaParam plantData.d₄ plantData.d₅ ss.l_hu l_Fu l_Fx ctrlData.e1 κ
  let r1 := r1Param plantData.d₁ plantData.d₄ plantData.d₅ ss.l_hu l_Fu l_Fx
    ctrlData.e1 ctrlData.e2 κ η
  let r2 := r2Param plantData.d₂ plantData.d₄ plantData.d₅ ss.l_hu l_Fu l_Fx
    ctrlData.e1 κ η
  let rBar := rBarParam plantData.d₁ plantData.d₂ plantData.d₄ plantData.d₅ ss.l_hu l_Fu l_Fx
    ctrlData.e1 ctrlData.e2 κ η
  let v : ℝ → ℝ := fun t ↦
    (θ / η) * plantData.W (x t) (u t) + (1 - θ) * ((1 / η) * ctrlData.V κ (u t))
  have hv_all : ∀ t ≥ t0,
      0 < r2 ∧ r2 ≤ r1 ∧
      r2 * v t ≤ ‖x t - ss.h (u t) w‖ ^ 2 + ‖u t - uStar‖ ^ 2 ∧
      ‖x t - ss.h (u t) w‖ ^ 2 + ‖u t - uStar‖ ^ 2 ≤ r1 * v t := by
    intro t ht
    exact combinedLyapunov_sandwich plantData.d₁_pos plantData.d₁_le_d₂ ctrlData.e1_pos
      ctrlData.e1_le_e2 hκ hη_pos hθ_pos hθ_lt1 (r1Param_apply _ _ _ _ _ _ _ _ _ _)
      (r2Param_apply _ _ _ _ _ _ _ _ _)
      (plantData.lower_bound (x t) (hx_X0 t ht) (u t) (hu_inv t ht))
      (plantData.upper_bound (x t) (hx_X0 t ht) (u t) (hu_inv t ht))
      (by simpa using ctrlData.quad_lower hκ (u t))
      (by simpa using ctrlData.quad_upper hκ (u t))
  obtain ⟨hr2_pos, hr2_le_r1, _, _⟩ := hv_all t0 le_rfl
  have hr1_pos : 0 < r1 := lt_of_lt_of_le hr2_pos hr2_le_r1
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  have hv_cont : ContinuousOn v (Ici t0) := by
    have hx_cont : ContinuousOn x (Ici t0) := fun t ht ↦ (hsol.2.1 t ht).continuousWithinAt
    have hu_cont : ContinuousOn u (Ici t0) := fun t ht ↦ (hsol.2.2 t ht).continuousWithinAt
    have hW_c : ContinuousOn (fun t ↦ plantData.W (x t) (u t)) (Ici t0) :=
      plantData.contDiffOn_W.continuousOn.comp (hx_cont.prodMk hu_cont)
        fun t ht ↦ ⟨hsol.1 t ht, plant.Uc_subset_U (hu_inv t ht)⟩
    have hV_c : ContinuousOn (fun t ↦ ctrlData.V κ (u t)) (Ici t0) := by
      intro t ht
      have hu_shift : HasDerivWithinAt (fun τ ↦ u τ - uStar)
          (η • safeGradientController ss prob β (x t) (u t)) (Ici t0) t :=
        (hsol.2.2 t ht).sub_const uStar
      have hquad := ctrlData.isHurwitzStable.hasDerivWithinAt_lyapunovQuadratic_comp hu_shift
      simpa [ControllerLyapunovData.V_apply] using (hquad.const_mul κ).continuousWithinAt
    exact (continuousOn_const.mul hW_c).add
      (continuousOn_const.mul (continuousOn_const.mul hV_c))
  have hrBar_nn : 0 ≤ rBar := mul_nonneg (Real.sqrt_nonneg _)
    (by have := ss.l_hu_nonneg; positivity)
  have hs_lt_one : s < 1 := by
    by_contra hge
    push Not at hge
    have h1s : 1 - s ≤ 0 := by linarith
    have hrhs_np : (ctrlData.e1 / ctrlData.L) * (1 - s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg ctrlData.e1_pos.le ctrlData.L_pos.le) h1s
    have hlhs_nn : 0 ≤ rBar * ‖WithLp.toLp 2 (x t0 - ss.h uStar w, u t0 - uStar)‖ :=
      mul_nonneg hrBar_nn (norm_nonneg _)
    linarith [hz0]
  let B_u : ℝ := (ctrlData.e1 / ctrlData.L) * (1 - s)
  have hBu_pos : 0 < B_u := mul_pos (div_pos ctrlData.e1_pos ctrlData.L_pos) (sub_pos.mpr hs_lt_one)
  let B_v : ℝ := B_u ^ 2 / r1
  have hBv_pos : 0 < B_v := div_pos (sq_pos_of_pos hBu_pos) hr1_pos
  have hv_deriv_exists : ∀ t ∈ Ici t0,
      ∃ dv : ℝ, HasDerivWithinAt v dv (Ici t) t ∧
        (v t ≤ B_v → dv ≤ -(lamM * r2) * v t) := by
    intro t ht
    obtain ⟨dW, hdW, hdW_le⟩ :=
      deriv_converseLyapunov_le plantData hsol ht (hx_X0 t ht) (hu_inv t ht)
    have hV_always : ∃ dV : ℝ,
        HasDerivWithinAt (fun τ ↦ (1 / η) * ctrlData.V κ (u τ)) dV (Ici t0) t := by
      have hu_shift : HasDerivWithinAt (fun τ ↦ u τ - uStar)
          (η • safeGradientController ss prob β (x t) (u t)) (Ici t0) t :=
        (hsol.2.2 t ht).sub_const uStar
      have hquad := ctrlData.isHurwitzStable.hasDerivWithinAt_lyapunovQuadratic_comp hu_shift
      exact ⟨_, by
        simpa [ControllerLyapunovData.V_apply] using (hquad.const_mul κ).const_mul (1 / η)⟩
    by_cases hv_le : v t ≤ B_v
    · have hu_ball : ‖u t - uStar‖ ≤ B_u := by
        have hsq : ‖u t - uStar‖ ^ 2 ≤ B_u ^ 2 := by
          have hr1v : r1 * v t ≤ B_u ^ 2 := by
            have := mul_le_mul_of_nonneg_left hv_le hr1_pos.le
            rwa [mul_div_cancel₀ _ hr1_pos.ne'] at this
          linarith [(hv_all t ht).2.2.2, sq_nonneg ‖x t - ss.h (u t) w‖]
        nlinarith [norm_nonneg (u t - uStar), hBu_pos]
      obtain ⟨dV, hdV, hdV_le⟩ := deriv_controllerLyapunov_le ctrlData hη_pos hκ hs
        (hsol.2.2 t ht) hu_ball (hFx_lip (x t) (hx_X0 t ht) (u t) (hu_inv t ht))
      refine ⟨(θ / η) * dW + (1 - θ) * dV,
        ((hdW.const_mul (θ / η)).add (hdV.const_mul (1 - θ))).mono (Ici_subset_Ici.mpr ht),
        fun _ ↦ ?_⟩
      let C := plantData.d₄ * ss.l_hu + plantData.d₅
      have hC_pos : 0 < C := by
        have := plantData.d₄_pos; have := plantData.d₅_pos; have := ss.l_hu_nonneg; positivity
      have huDot_le : ‖η • safeGradientController ss prob β (x t) (u t)‖ ≤
          η * (l_Fx * ‖x t - ss.h (u t) w‖ + l_Fu * ‖u t - uStar‖) := by
        rw [norm_smul, Real.norm_of_nonneg hη_pos.le]
        refine mul_le_mul_of_nonneg_left ?_ hη_pos.le
        have hsplit : safeGradientController ss prob β (x t) (u t) =
            (safeGradientController ss prob β (x t) (u t) -
              safeGradientController ss prob β (ss.h (u t) w) (u t)) +
            (safeGradientController ss prob β (ss.h (u t) w) (u t) -
              safeGradientController ss prob β (ss.h uStar w) uStar) := by
          rw [hFuStar, sub_zero, sub_add_cancel]
        calc ‖safeGradientController ss prob β (x t) (u t)‖
            ≤ ‖safeGradientController ss prob β (x t) (u t) -
                safeGradientController ss prob β (ss.h (u t) w) (u t)‖ +
              ‖safeGradientController ss prob β (ss.h (u t) w) (u t) -
                safeGradientController ss prob β (ss.h uStar w) uStar‖ := by
              conv_lhs => rw [hsplit]
              exact norm_add_le _ _
          _ ≤ l_Fx * ‖x t - ss.h (u t) w‖ + l_Fu * ‖u t - uStar‖ :=
              add_le_add (hFx_lip (x t) (hx_X0 t ht) (u t) (hu_inv t ht))
                (hFu_lip (u t) (hu_inv t ht))
      have hW_step : dW ≤ (-plantData.d₃ + plantData.d₄ * ss.l_hu * l_Fx * η +
          plantData.d₅ * l_Fx * η) * ‖x t - ss.h (u t) w‖ ^ 2 +
          ((plantData.d₄ * ss.l_hu + plantData.d₅) * l_Fu * η) *
            ‖x t - ss.h (u t) w‖ * ‖u t - uStar‖ := by
        have : C * ‖η • safeGradientController ss prob β (x t) (u t)‖ * ‖x t - ss.h (u t) w‖ ≤
            C * (η * (l_Fx * ‖x t - ss.h (u t) w‖ + l_Fu * ‖u t - uStar‖)) *
              ‖x t - ss.h (u t) w‖ := by gcongr
        dsimp [C] at this
        linarith
      have hcomb := combinedLyapunov_deriv_le hθ_pos hθ_lt1 hη_pos hW_step hdV_le
      let ζ : Fin 2 → ℝ := ![‖x t - ss.h (u t) w‖, ‖u t - uStar‖]
      have hcoerc_t := hlamM_coerc ζ
      have hr2_t : r2 * v t ≤ ζ 0 ^ 2 + ζ 1 ^ 2 := by
        simpa [ζ] using (hv_all t ht).2.2.1
      calc (θ / η) * dW + (1 - θ) * dV
          ≤ -dotProduct ζ
              ((stabilityMatrixM plantData.d₃ plantData.d₄ plantData.d₅
                ss.l_hu l_Fu l_Fx ctrlData.e1 κ s η).mulVec ζ) := hcomb
        _ ≤ -(lamM * (ζ 0 ^ 2 + ζ 1 ^ 2)) := neg_le_neg hcoerc_t
        _ ≤ -(lamM * (r2 * v t)) := neg_le_neg (mul_le_mul_of_nonneg_left hr2_t hlamM_pos.le)
        _ = -(lamM * r2) * v t := by ring
    · obtain ⟨dV, hdV⟩ := hV_always
      refine ⟨(θ / η) * dW + (1 - θ) * dV,
        ((hdW.const_mul (θ / η)).add (hdV.const_mul (1 - θ))).mono (Ici_subset_Ici.mpr ht),
        fun h ↦ absurd h hv_le⟩
  choose v' hv'_deriv hv'_le using fun t (ht : t ∈ Ici t0) ↦ hv_deriv_exists t ht
  have hzNorm_sq : ∀ (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n_u)),
      ‖WithLp.toLp 2 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := fun a b ↦ by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    rfl
  let z0Norm := ‖WithLp.toLp 2 (x t0 - ss.h uStar w, u t0 - uStar)‖
  have hfac_ge : 1 ≤ 1 + ss.l_hu ^ 2 + ss.l_hu := by
    have := ss.l_hu_nonneg; nlinarith [sq_nonneg ss.l_hu]
  have hfac_sq : 1 + ss.l_hu ^ 2 + ss.l_hu ≤ (1 + ss.l_hu ^ 2 + ss.l_hu) ^ 2 := by
    nlinarith [sq_nonneg (1 + ss.l_hu ^ 2 + ss.l_hu)]
  have hrBar_sq : rBar ^ 2 = (r1 / r2) * (1 + ss.l_hu ^ 2 + ss.l_hu) ^ 2 := by
    change (rBarParam plantData.d₁ plantData.d₂ plantData.d₄ plantData.d₅
      ss.l_hu l_Fu l_Fx ctrlData.e1 ctrlData.e2 κ η) ^ 2 = _
    rw [rBarParam_apply, mul_pow, Real.sq_sqrt (div_nonneg hr1_pos.le hr2_pos.le)]
  have hvt0_le_Bv : v t0 ≤ B_v := by
    have heq1 := (zTilde_zeta_norm_sq_equiv hhu_lip hu0 (x t0)).2
    have h1 : r1 * v t0 ≤ (rBar * z0Norm) ^ 2 := by
      calc r1 * v t0 = (r1 / r2) * (r2 * v t0) := by field_simp [hr2_pos.ne']
        _ ≤ (r1 / r2) * (‖x t0 - ss.h (u t0) w‖ ^ 2 + ‖u t0 - uStar‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hv_all t0 le_rfl).2.2.1 (div_nonneg hr1_pos.le hr2_pos.le)
        _ ≤ (r1 / r2) * ((1 + ss.l_hu ^ 2 + ss.l_hu) *
              (‖x t0 - ss.h uStar w‖ ^ 2 + ‖u t0 - uStar‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left heq1 (div_nonneg hr1_pos.le hr2_pos.le)
        _ ≤ (r1 / r2) * ((1 + ss.l_hu ^ 2 + ss.l_hu) ^ 2 * z0Norm ^ 2) := by
            dsimp [z0Norm]
            rw [hzNorm_sq]
            gcongr
        _ = (rBar * z0Norm) ^ 2 := by
            rw [mul_pow, hrBar_sq]
            ring
    have hz0' : rBar * z0Norm < B_u := hz0
    have hsq_lt : (rBar * z0Norm) ^ 2 ≤ B_u ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hrBar_nn (norm_nonneg _)) hz0'.le 2
    rw [le_div_iff₀ hr1_pos, mul_comm]
    exact h1.trans hsq_lt
  classical
  let v'_tot : ℝ → ℝ := fun t ↦ if ht : t ∈ Ici t0 then v' t ht else 0
  intro t ht
  have hv_exp : v t ≤ v t0 * Real.exp (-(lamM * r2) * (t - t0)) :=
    (ODE.le_of_hasDerivWithinAt_le_neg_below_barrier (V' := v'_tot)
      (mul_pos hlamM_pos hr2_pos) hBv_pos hv_cont
      (fun s hs ↦ by
        dsimp [v'_tot]
        rw [dite_eq_left hs]
        exact hv'_deriv s hs)
      hvt0_le_Bv
      (fun s hs hvs ↦ by
        dsimp [v'_tot]
        rw [dite_eq_left hs]
        exact hv'_le s hs hvs)
      ht).2
  refine le_of_sq_le_sq ?_ (by positivity)
  have hzt_sq : ‖WithLp.toLp 2 (x t - ss.h uStar w, u t - uStar)‖ ^ 2 ≤
      (1 + ss.l_hu ^ 2 + ss.l_hu) * r1 * v t := by
    rw [hzNorm_sq]
    have h1 := (zTilde_zeta_norm_sq_equiv hhu_lip (hu_inv t ht) (x t)).1
    have h2 := (hv_all t ht).2.2.2
    have hfac_nn : 0 ≤ 1 + ss.l_hu ^ 2 + ss.l_hu := by
      have := ss.l_hu_nonneg; positivity
    calc ‖x t - ss.h uStar w‖ ^ 2 + ‖u t - uStar‖ ^ 2
        ≤ (1 + ss.l_hu ^ 2 + ss.l_hu) * (‖x t - ss.h (u t) w‖ ^ 2 + ‖u t - uStar‖ ^ 2) := h1
      _ ≤ (1 + ss.l_hu ^ 2 + ss.l_hu) * (r1 * v t) :=
          mul_le_mul_of_nonneg_left h2 hfac_nn
      _ = (1 + ss.l_hu ^ 2 + ss.l_hu) * r1 * v t := by ring
  have hvt0_sq : r2 * v t0 ≤ (1 + ss.l_hu ^ 2 + ss.l_hu) * z0Norm ^ 2 := by
    dsimp [z0Norm]
    rw [hzNorm_sq]
    exact (hv_all t0 le_rfl).2.2.1.trans (zTilde_zeta_norm_sq_equiv hhu_lip hu0 (x t0)).2
  have hsq_exp : (Real.exp (-(1 / 2 : ℝ) * lamM * r2 * (t - t0))) ^ 2 =
      Real.exp (-(lamM * r2) * (t - t0)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hfac_nn : 0 ≤ 1 + ss.l_hu ^ 2 + ss.l_hu := by have := ss.l_hu_nonneg; positivity
  calc ‖WithLp.toLp 2 (x t - ss.h uStar w, u t - uStar)‖ ^ 2
      ≤ (1 + ss.l_hu ^ 2 + ss.l_hu) * r1 * v t := hzt_sq
    _ ≤ (1 + ss.l_hu ^ 2 + ss.l_hu) * r1 * (v t0 * Real.exp (-(lamM * r2) * (t - t0))) := by
        gcongr
    _ = (1 + ss.l_hu ^ 2 + ss.l_hu) * (r1 / r2) * (r2 * v t0) *
          Real.exp (-(lamM * r2) * (t - t0)) := by
        field_simp [hr2_pos.ne']
    _ ≤ (1 + ss.l_hu ^ 2 + ss.l_hu) * (r1 / r2) *
          ((1 + ss.l_hu ^ 2 + ss.l_hu) * z0Norm ^ 2) *
          Real.exp (-(lamM * r2) * (t - t0)) := by
        gcongr
    _ = (rBar * z0Norm * Real.exp (-(1 / 2 : ℝ) * lamM * r2 * (t - t0))) ^ 2 := by
        dsimp [z0Norm]
        rw [mul_pow, mul_pow, hrBar_sq, hsq_exp]
        ring

end MainStability

end Papers.arxiv_2311_18020
