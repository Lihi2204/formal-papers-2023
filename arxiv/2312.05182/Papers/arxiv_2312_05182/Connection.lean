module

/- Source paper attribution (adapted work):
   Adapted from: Lukas Schoug, "Scaling properties of a random Yule tree embedded in R^D",
   arXiv:2312.05182, https://arxiv.org/abs/2312.05182. Copyright (c) 2023 Lukas Schoug,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original author is implied.
-/

public import Papers.arxiv_2312_05182.LeavesScaling

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Connection and Avoidance Probabilities of the Euclidean Yule Tree

This module formalizes Section 4.2 (`\label{sec:connection}`, lines 446–492) of Lukas Schoug,
*Scaling properties of a random Yule tree embedded in $\mathbb{R}^{\mathfrak{D}}$*
(`arXiv:2312.05182`), studying the connection probability
$p_r^\lambda(t, x) = \mathbb{P}(\mathrm{dist}(\mathcal{T}_\lambda(t), x) \le r)$ and avoidance
probability $q_r^\lambda(t, x) = \mathbb{P}(\mathrm{dist}(\mathcal{T}_\lambda(t), x) > r)$.

## Main declarations

- `Papers.arxiv_2312_05182.yuleConnectProb`, `Papers.arxiv_2312_05182.yuleAvoidProb`,
  `Papers.arxiv_2312_05182.yuleConnectProbRadial`,
  `Papers.arxiv_2312_05182.yuleAvoidProbRadial`:
  connection and avoidance probabilities, complementarity
  $q_r^\lambda(t, x) = 1 - p_r^\lambda(t, x)$, orthogonal invariance via `mapYuleIsometry`,
  radial symmetry via Householder reflection, and radial profiles $p_r^\lambda(t, d)$,
  $q_r^\lambda(t, d)$.
- `Papers.arxiv_2312_05182.yuleAvoidProb_eq_zero_of_norm_le`,
  `Papers.arxiv_2312_05182.yuleAvoidProb_eq_one_of_lt_norm_sub`:
  boundary conditions $q_r^\lambda(t, d) = 0$ for $d \le r$, $t \ge 0$ and
  $q_r^\lambda(t, d) = 1$ for $d > r$, $0 \le t < d - r$.
- `Papers.arxiv_2312_05182.exp_neg_mul_yuleConnectProb_zero_le`,
  `Papers.arxiv_2312_05182.yuleConnectProb_mono`,
  `Papers.arxiv_2312_05182.yuleConnectProb_scaling`,
  `Papers.arxiv_2312_05182.yuleConnectProb_le_mul_intensity`:
  general-$D$ exponential no-branching lower bound
  $p_r^\lambda(t, x) \ge e^{-\lambda t} p_r^0(t, x)$, monotonicity in $(r, t)$, space-time scaling
  identities `\eqref{eq:scaling_probabilities}`, and the rescaled intensity inequality
  $p_r^\lambda(t, x) \le p_r^{a\lambda}(t, x / a)$ for $a \ge 1$.
- `Papers.arxiv_2312_05182.planarNoBranchAvoidProb`,
  `Papers.arxiv_2312_05182.yuleAvoidProb_two_zero_eq`,
  `Papers.arxiv_2312_05182.yuleAvoidProb_two_functional_eq`:
  explicit planar no-branching avoidance probability $f_r^\lambda(t, d)$ and the planar renewal
  functional equation `\eqref{eq:connection_equation}` in dimension $D = 2$ (noting that for
  $d - r < t < \sqrt{d^2 - r^2}$ the first inner radial integral has upper limit
  $\min(t, s_0(\alpha))$, coinciding with $s_0(\alpha)$ once $t \ge \sqrt{d^2 - r^2}$).

## Source correspondence

- `random_tree_mprf_revised.tex` (`arXiv:2312.05182`):
  Section 4.2 (`\label{sec:connection}`, lines 446–492).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

namespace Papers.arxiv_2312_05182

/-! ### 1. Connection and avoidance probabilities, orthogonal invariance, and radial symmetry -/

section ConnectionBasic

/-- Connection probability $p_r^\lambda(t, x) = \mathbb{P}(\mathrm{dist}(\mathcal{T}_\lambda(t), x)
\le r)$ of the Euclidean Yule tree started at the origin. -/
def yuleConnectProb (D : ℕ) (lam r t : ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (yuleMeasure D lam).real {ω | Metric.infDist x (yuleTreeSet 0 t ω) ≤ r}

/-- Avoidance probability $q_r^\lambda(t, x) = \mathbb{P}(\mathrm{dist}(\mathcal{T}_\lambda(t), x)
> r)$ of the Euclidean Yule tree started at the origin. -/
def yuleAvoidProb (D : ℕ) (lam r t : ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (yuleMeasure D lam).real {ω | r < Metric.infDist x (yuleTreeSet 0 t ω)}

theorem yuleConnectProb_def (D : ℕ) (lam r t : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    yuleConnectProb D lam r t x =
      (yuleMeasure D lam).real {ω | Metric.infDist x (yuleTreeSet 0 t ω) ≤ r} := rfl

theorem yuleAvoidProb_def (D : ℕ) (lam r t : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    yuleAvoidProb D lam r t x =
      (yuleMeasure D lam).real {ω | r < Metric.infDist x (yuleTreeSet 0 t ω)} := rfl

theorem yuleConnectProb_nonneg (D : ℕ) (lam r t : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    0 ≤ yuleConnectProb D lam r t x := measureReal_nonneg

theorem yuleAvoidProb_nonneg (D : ℕ) (lam r t : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    0 ≤ yuleAvoidProb D lam r t x := measureReal_nonneg

theorem yuleConnectProb_le_one (D : ℕ) [NeZero D] (lam r t : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    yuleConnectProb D lam r t x ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ

theorem yuleAvoidProb_le_one (D : ℕ) [NeZero D] (lam r t : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    yuleAvoidProb D lam r t x ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ

/-- Complementarity $q_r^\lambda(t, x) = 1 - p_r^\lambda(t, x)$. -/
theorem yuleAvoidProb_eq_one_sub (D : ℕ) [NeZero D] (lam r t : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    yuleAvoidProb D lam r t x = 1 - yuleConnectProb D lam r t x := by
  have hmeas : MeasurableSet {ω : YuleSampleSpace D | Metric.infDist x (yuleTreeSet 0 t ω) ≤ r} :=
    measurableSet_le (measurable_infDist_yuleTreeSet 0 x t) measurable_const
  rw [yuleAvoidProb_def, yuleConnectProb_def,
    show {ω : YuleSampleSpace D | r < Metric.infDist x (yuleTreeSet 0 t ω)} =
      {ω : YuleSampleSpace D | Metric.infDist x (yuleTreeSet 0 t ω) ≤ r}ᶜ by
      ext ω; simp only [Set.mem_ofPred_eq, mem_compl_iff, not_le],
    measureReal_def, measureReal_def, prob_compl_eq_one_sub hmeas,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

theorem yuleConnectProb_eq_one_sub (D : ℕ) [NeZero D] (lam r t : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    yuleConnectProb D lam r t x = 1 - yuleAvoidProb D lam r t x := by
  linarith [yuleAvoidProb_eq_one_sub D lam r t x]

private lemma infDist_image_isometry {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {f : E → F} (hf : Isometry f) (x : E) (S : Set E) :
    Metric.infDist (f x) (f '' S) = Metric.infDist x S := by
  rw [Metric.infDist, Metric.infDist, Metric.infEDist_image hf]

/-- Orthogonal invariance of `yuleConnectProb` under any linear isometric equivalence `g`. -/
theorem yuleConnectProb_map_isometry (D : ℕ) [NeZero D] (lam r t : ℝ)
    (g : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) :
    yuleConnectProb D lam r t (g x) = yuleConnectProb D lam r t x := by
  have hmeas : MeasurableSet {ω : YuleSampleSpace D | Metric.infDist x (yuleTreeSet 0 t ω) ≤ r} :=
    measurableSet_le (measurable_infDist_yuleTreeSet 0 x t) measurable_const
  have hpre : mapYuleIsometry g.symm ⁻¹'
      {ω : YuleSampleSpace D | Metric.infDist x (yuleTreeSet 0 t ω) ≤ r} =
      {ω : YuleSampleSpace D | Metric.infDist (g x) (yuleTreeSet 0 t ω) ≤ r} := by
    ext ω
    have htree : yuleTreeSet 0 t (mapYuleIsometry g.symm ω) = g.symm '' yuleTreeSet 0 t ω := by
      simpa using yuleTreeSet_mapYuleIsometry g.symm 0 t ω
    simp only [mem_preimage, Set.mem_ofPred_eq]
    rw [htree, ← infDist_image_isometry g.symm.isometry (g x) (yuleTreeSet 0 t ω),
      LinearIsometryEquiv.symm_apply_apply]
  rw [yuleConnectProb_def, yuleConnectProb_def, ← hpre, measureReal_def,
    (measurePreserving_mapYuleIsometry D lam g.symm).measure_preimage hmeas.nullMeasurableSet,
    ← measureReal_def]

/-- Orthogonal invariance of `yuleAvoidProb` under any linear isometric equivalence `g`. -/
theorem yuleAvoidProb_map_isometry (D : ℕ) [NeZero D] (lam r t : ℝ)
    (g : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) :
    yuleAvoidProb D lam r t (g x) = yuleAvoidProb D lam r t x := by
  rw [yuleAvoidProb_eq_one_sub, yuleAvoidProb_eq_one_sub, yuleConnectProb_map_isometry]

/-- Radial symmetry of `yuleConnectProb`: `yuleConnectProb D lam r t x` depends only on `‖x‖`. -/
theorem yuleConnectProb_eq_of_norm_eq (D : ℕ) [NeZero D] (lam r t : ℝ)
    {x₁ x₂ : EuclideanSpace ℝ (Fin D)} (hx : ‖x₁‖ = ‖x₂‖) :
    yuleConnectProb D lam r t x₁ = yuleConnectProb D lam r t x₂ := by
  rw [← Submodule.reflection_sub hx, yuleConnectProb_map_isometry]

/-- Radial symmetry of `yuleAvoidProb`: `yuleAvoidProb D lam r t x` depends only on `‖x‖`. -/
theorem yuleAvoidProb_eq_of_norm_eq (D : ℕ) [NeZero D] (lam r t : ℝ)
    {x₁ x₂ : EuclideanSpace ℝ (Fin D)} (hx : ‖x₁‖ = ‖x₂‖) :
    yuleAvoidProb D lam r t x₁ = yuleAvoidProb D lam r t x₂ := by
  rw [yuleAvoidProb_eq_one_sub, yuleAvoidProb_eq_one_sub,
    yuleConnectProb_eq_of_norm_eq D lam r t hx]

/-- Radial connection probability $p_r^\lambda(t, d)$ at radius $d \ge 0$. -/
def yuleConnectProbRadial (D : ℕ) (lam r t d : ℝ) : ℝ :=
  if hD : 0 < D then yuleConnectProb D lam r t (EuclideanSpace.single ⟨0, hD⟩ d) else 0

/-- Radial avoidance probability $q_r^\lambda(t, d)$ at radius $d \ge 0$. -/
def yuleAvoidProbRadial (D : ℕ) (lam r t d : ℝ) : ℝ :=
  if hD : 0 < D then yuleAvoidProb D lam r t (EuclideanSpace.single ⟨0, hD⟩ d) else 0

theorem yuleConnectProbRadial_def (D : ℕ) (lam r t d : ℝ) : yuleConnectProbRadial D lam r t d =
    if hD : 0 < D then yuleConnectProb D lam r t (EuclideanSpace.single ⟨0, hD⟩ d) else 0 := rfl

theorem yuleAvoidProbRadial_def (D : ℕ) (lam r t d : ℝ) : yuleAvoidProbRadial D lam r t d =
    if hD : 0 < D then yuleAvoidProb D lam r t (EuclideanSpace.single ⟨0, hD⟩ d) else 0 := rfl

theorem yuleConnectProb_eq_radial (D : ℕ) [NeZero D] (lam r t : ℝ)
    {x : EuclideanSpace ℝ (Fin D)} {d : ℝ} (hx : ‖x‖ = d) :
    yuleConnectProb D lam r t x = yuleConnectProbRadial D lam r t d := by
  simp only [yuleConnectProbRadial_def, NeZero.pos D, ↓reduceDIte]
  exact yuleConnectProb_eq_of_norm_eq D lam r t
    (by rw [hx, PiLp.norm_single, Real.norm_of_nonneg (hx ▸ norm_nonneg x)])

theorem yuleAvoidProb_eq_radial (D : ℕ) [NeZero D] (lam r t : ℝ)
    {x : EuclideanSpace ℝ (Fin D)} {d : ℝ} (hx : ‖x‖ = d) :
    yuleAvoidProb D lam r t x = yuleAvoidProbRadial D lam r t d := by
  simp only [yuleAvoidProbRadial_def, NeZero.pos D, ↓reduceDIte]
  exact yuleAvoidProb_eq_of_norm_eq D lam r t
    (by rw [hx, PiLp.norm_single, Real.norm_of_nonneg (hx ▸ norm_nonneg x)])

theorem yuleAvoidProbRadial_eq_one_sub (D : ℕ) [NeZero D] (lam r t d : ℝ) :
    yuleAvoidProbRadial D lam r t d = 1 - yuleConnectProbRadial D lam r t d := by
  simp only [yuleAvoidProbRadial_def, yuleConnectProbRadial_def, NeZero.pos D, ↓reduceDIte,
    yuleAvoidProb_eq_one_sub]

theorem yuleAvoidProbRadial_nonneg (D : ℕ) (lam r t d : ℝ) :
    0 ≤ yuleAvoidProbRadial D lam r t d := by
  rw [yuleAvoidProbRadial_def]; split_ifs; exacts [yuleAvoidProb_nonneg _ _ _ _ _, le_rfl]

theorem yuleAvoidProbRadial_le_one (D : ℕ) [NeZero D] (lam r t d : ℝ) :
    yuleAvoidProbRadial D lam r t d ≤ 1 := by
  rw [yuleAvoidProbRadial_def]; split_ifs; exacts [yuleAvoidProb_le_one _ _ _ _ _, zero_le_one]

end ConnectionBasic

/-! ### 2. Boundary conditions -/

section BoundaryConditions

/-- Boundary condition: $q_r^\lambda(t, x) = 0$ whenever $\|x\| \le r$ and $0 \le t$, because
$0 \in \mathcal{T}_\lambda(t)$ always lies within distance $r$ of $x$. -/
theorem yuleAvoidProb_eq_zero_of_norm_le (D : ℕ) (lam : ℝ) {r t : ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hxr : ‖x‖ ≤ r) (_ht : 0 ≤ t) :
    yuleAvoidProb D lam r t x = 0 := by
  rw [yuleAvoidProb_def,
    show {ω : YuleSampleSpace D | r < Metric.infDist x (yuleTreeSet 0 t ω)} = ∅ by
      ext ω; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (Metric.infDist_le_dist_of_mem (mem_yuleTreeSet_self 0 t ω)).trans
        (by simpa [dist_zero_right] using hxr),
    measureReal_empty]

theorem yuleConnectProb_eq_one_of_norm_le (D : ℕ) [NeZero D] (lam : ℝ) {r t : ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hxr : ‖x‖ ≤ r) (ht : 0 ≤ t) :
    yuleConnectProb D lam r t x = 1 := by
  rw [yuleConnectProb_eq_one_sub, yuleAvoidProb_eq_zero_of_norm_le D lam hxr ht, sub_zero]

/-- Boundary condition: $q_r^\lambda(t, x) = 1$ whenever $0 \le t < \|x\| - r$, because
$\mathcal{T}_\lambda(t) \subseteq \overline{B}(0, t)$ stays at distance $> r$ from $x$. -/
theorem yuleAvoidProb_eq_one_of_lt_norm_sub (D : ℕ) [NeZero D] (lam : ℝ) {r t : ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (ht0 : 0 ≤ t) (ht : t < ‖x‖ - r) :
    yuleAvoidProb D lam r t x = 1 := by
  have huniv : {ω : YuleSampleSpace D | r < Metric.infDist x (yuleTreeSet 0 t ω)} = Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_univ, iff_true]
    have hle : ‖x‖ - t ≤ Metric.infDist x (yuleTreeSet 0 t ω) := by
      refine (Metric.le_infDist ⟨0, mem_yuleTreeSet_self 0 t ω⟩).mpr fun y hy ↦ ?_
      have hynorm : ‖y‖ ≤ t := by
        have hmem := yuleTreeSet_subset_closedBall 0 t ω hy
        rwa [max_eq_left ht0, mem_closedBall, dist_zero_right] at hmem
      have htri : ‖x‖ ≤ dist x y + ‖y‖ := by simpa [dist_eq_norm] using norm_add_le (x - y) y
      linarith
    linarith
  rw [yuleAvoidProb_def, huniv, probReal_univ]

theorem yuleConnectProb_eq_zero_of_lt_norm_sub (D : ℕ) [NeZero D] (lam : ℝ) {r t : ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (ht0 : 0 ≤ t) (ht : t < ‖x‖ - r) :
    yuleConnectProb D lam r t x = 0 := by
  rw [yuleConnectProb_eq_one_sub, yuleAvoidProb_eq_one_of_lt_norm_sub D lam ht0 ht, sub_self]

end BoundaryConditions

/-! ### 3. General-$D$ inequalities, monotonicity, and scaling identities -/

section GeneralInequalities

/-- Exponential no-branching lower bound: for `0 ≤ lam` and `0 ≤ t`,
$p_r^\lambda(t, x) \ge e^{-\lambda t} p_r^0(t, x)$. -/
theorem exp_neg_mul_yuleConnectProb_zero_le (D : ℕ) [NeZero D] {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) (r : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    Real.exp (-lam * t) * yuleConnectProb D 0 r t x ≤ yuleConnectProb D lam r t x := by
  let raySet : Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 →
      Set (EuclideanSpace ℝ (Fin D)) := fun u ↦
    (fun s : ℝ ↦ (0 : EuclideanSpace ℝ (Fin D)) + s • (u : EuclideanSpace ℝ (Fin D))) '' Icc 0 t
  let B : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1) :=
    {u | Metric.infDist x (raySet u) ≤ r}
  let E : Set (YuleSampleSpace D) :=
    (fun ω : YuleSampleSpace D ↦ ω []) ⁻¹' (Ioi (ENNReal.ofReal t) ×ˢ B)
  have hmeasA : MeasurableSet {ω : YuleSampleSpace D | Metric.infDist x (yuleTreeSet 0 t ω) ≤ r} :=
    measurableSet_le (measurable_infDist_yuleTreeSet 0 x t) measurable_const
  let ω₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1 → YuleSampleSpace D := fun u _ ↦ (⊤, u)
  have hB_eq : B = ω₀ ⁻¹' {ω : YuleSampleSpace D | Metric.infDist x (yuleTreeSet 0 t ω) ≤ r} := by
    ext u; simp only [B, mem_preimage, Set.mem_ofPred_eq]
    rw [yuleTreeSet_of_lt_root_wait 0 ht ENNReal.ofReal_lt_top]
  have hB_meas : MeasurableSet B :=
    hB_eq ▸ (measurable_pi_iff.mpr fun _ ↦ measurable_const.prodMk measurable_id) hmeasA
  have hE_eq : ∀ {μ_lam : ℝ}, 0 ≤ μ_lam →
      yuleMeasure D μ_lam E =
        ENNReal.ofReal (Real.exp (-μ_lam * t)) *
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin D)) B := by
    intro μ_lam hμ
    rw [(measurePreserving_eval_yuleMeasure D μ_lam []).measure_preimage
      (measurableSet_Ioi.prod hB_meas).nullMeasurableSet, Measure.prod_prod,
      expWaitingMeasure_Ioi_ofReal hμ ht]
  have hsub_lam : E ⊆ {ω : YuleSampleSpace D | Metric.infDist x (yuleTreeSet 0 t ω) ≤ r} := by
    intro ω ⟨hwait, hdir⟩; simp only [mem_Ioi] at hwait; simp only [B, Set.mem_ofPred_eq] at hdir ⊢
    rwa [yuleTreeSet_of_lt_root_wait 0 ht hwait]
  have hzero_le :
      yuleMeasure D 0 {ω : YuleSampleSpace D | Metric.infDist x (yuleTreeSet 0 t ω) ≤ r} ≤
        yuleMeasure D 0 E := by
    let A := {ω : YuleSampleSpace D | Metric.infDist x (yuleTreeSet 0 t ω) ≤ r}
    have hdiff_null : yuleMeasure D 0 (A \ E) = 0 := by
      refine measure_mono_null (t := {ω : YuleSampleSpace D | (ω []).1 ≤ ENNReal.ofReal t})
        (fun ω ⟨hA, hnE⟩ ↦ ?_) ?_
      · simp only [Set.mem_ofPred_eq]; by_contra! hwait; apply hnE; refine ⟨hwait, ?_⟩
        simp only [B, raySet, Set.mem_ofPred_eq]
        rwa [← yuleTreeSet_of_lt_root_wait 0 ht hwait]
      · rw [show {ω : YuleSampleSpace D | (ω []).1 ≤ ENNReal.ofReal t} =
            (fun ω : YuleSampleSpace D ↦ (ω []).1) ⁻¹' Iic (ENNReal.ofReal t) from rfl,
          (measurePreserving_fst_eval_yuleMeasure D 0 []).measure_preimage
            measurableSet_Iic.nullMeasurableSet, expWaitingMeasure_Iic_ofReal le_rfl ht]; simp
    calc yuleMeasure D 0 A
        = yuleMeasure D 0 ((A ∩ E) ∪ (A \ E)) := by rw [inter_union_sdiff]
      _ ≤ yuleMeasure D 0 (A ∩ E) + yuleMeasure D 0 (A \ E) := measure_union_le _ _
      _ ≤ yuleMeasure D 0 E + yuleMeasure D 0 (A \ E) := by gcongr; exact inter_subset_right
      _ = yuleMeasure D 0 E := by rw [hdiff_null, add_zero]
  have henn :
      ENNReal.ofReal (Real.exp (-lam * t)) *
        yuleMeasure D 0 {ω : YuleSampleSpace D | Metric.infDist x (yuleTreeSet 0 t ω) ≤ r} ≤
        yuleMeasure D lam {ω : YuleSampleSpace D | Metric.infDist x (yuleTreeSet 0 t ω) ≤ r} := by
    calc ENNReal.ofReal (Real.exp (-lam * t)) *
          yuleMeasure D 0 {ω : YuleSampleSpace D | Metric.infDist x (yuleTreeSet 0 t ω) ≤ r}
        ≤ ENNReal.ofReal (Real.exp (-lam * t)) * yuleMeasure D 0 E := mul_le_mul_right hzero_le _
      _ = yuleMeasure D lam E := by rw [hE_eq le_rfl, hE_eq hlam]; simp
      _ ≤ yuleMeasure D lam
            {ω : YuleSampleSpace D | Metric.infDist x (yuleTreeSet 0 t ω) ≤ r} :=
          measure_mono hsub_lam
  rw [yuleConnectProb_def, yuleConnectProb_def, measureReal_def, measureReal_def,
    ← ENNReal.toReal_ofReal (Real.exp_nonneg (-lam * t)), ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (measure_ne_top _ _) henn

/-- Monotonicity (`\eqref{eq:monotonicity}`): if $r_1 \le r_2$ and $t_1 \le t_2$, then
$p_{r_1}^\lambda(t_1, x) \le p_{r_2}^\lambda(t_2, x)$. -/
theorem yuleConnectProb_mono (D : ℕ) [NeZero D] (lam : ℝ) {r₁ r₂ t₁ t₂ : ℝ}
    (hr : r₁ ≤ r₂) (ht : t₁ ≤ t₂) (x : EuclideanSpace ℝ (Fin D)) :
    yuleConnectProb D lam r₁ t₁ x ≤ yuleConnectProb D lam r₂ t₂ x := by
  refine measureReal_mono fun ω hω ↦ ?_
  exact (Metric.infDist_le_infDist_of_subset (yuleTreeSet_mono 0 ht ω)
    ⟨0, mem_yuleTreeSet_self 0 t₁ ω⟩).trans (hω.trans hr)

theorem yuleAvoidProb_anti (D : ℕ) [NeZero D] (lam : ℝ) {r₁ r₂ t₁ t₂ : ℝ}
    (hr : r₁ ≤ r₂) (ht : t₁ ≤ t₂) (x : EuclideanSpace ℝ (Fin D)) :
    yuleAvoidProb D lam r₂ t₂ x ≤ yuleAvoidProb D lam r₁ t₁ x := by
  rw [yuleAvoidProb_eq_one_sub, yuleAvoidProb_eq_one_sub]
  linarith [yuleConnectProb_mono D lam hr ht x]

private lemma infDist_smul_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (x : E) (S : Set E) :
    Metric.infDist (c • x) (c • S) = c * Metric.infDist x S := by
  rw [Metric.infDist, Metric.infDist]
  conv_rhs => rw [← ENNReal.toReal_ofReal hc.le, ← ENNReal.toReal_mul]
  congr 1
  rw [Metric.infEDist, Metric.infEDist, ← image_smul, iInf_image]
  have hterm : ∀ y ∈ S, edist (c • x) (c • y) = ENNReal.ofReal c * edist x y := fun y _ ↦ by
    rw [edist_dist, edist_dist, dist_smul₀, Real.norm_of_nonneg hc.le, ENNReal.ofReal_mul hc.le]
  calc ⨅ y ∈ S, edist (c • x) (c • y)
      = ⨅ y ∈ S, ENNReal.ofReal c * edist x y := iInf_congr fun y ↦ iInf_congr fun hy ↦ hterm y hy
    _ = ENNReal.ofReal c * ⨅ y ∈ S, edist x y := by
        rw [ENNReal.mul_iInf (fun h ↦ absurd h ENNReal.ofReal_ne_top)]
        refine iInf_congr fun y ↦ ?_
        by_cases hy : y ∈ S <;> simp [hy, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']

private lemma yuleConnectProb_scale_param (D : ℕ) [NeZero D] {lam c : ℝ}
    (hlam : 0 ≤ lam) (hc : 0 < c) (r t : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    yuleConnectProb D lam r t x =
      yuleConnectProb D (lam * c) (r / c) (t / c) (c⁻¹ • x) := by
  have hmeas : MeasurableSet
      {ω : YuleSampleSpace D | Metric.infDist (c⁻¹ • x) (yuleTreeSet 0 (t / c) ω) ≤ r / c} :=
    measurableSet_le (measurable_infDist_yuleTreeSet 0 (c⁻¹ • x) (t / c)) measurable_const
  have hpre : scaleYuleSample c ⁻¹'
      {ω : YuleSampleSpace D | Metric.infDist (c⁻¹ • x) (yuleTreeSet 0 (t / c) ω) ≤ r / c} =
      {ω : YuleSampleSpace D | Metric.infDist x (yuleTreeSet 0 t ω) ≤ r} := by
    ext ω
    have htree : yuleTreeSet 0 (t / c) (scaleYuleSample c ω) = c⁻¹ • yuleTreeSet 0 t ω := by
      simpa using yuleTreeSet_scaleYuleSample (0 : EuclideanSpace ℝ (Fin D)) t hc ω
    simp only [mem_preimage, Set.mem_ofPred_eq]
    rw [htree, infDist_smul_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc, mul_div_cancel₀ _ hc.ne']
  rw [yuleConnectProb_def, yuleConnectProb_def, measureReal_def, measureReal_def,
    ← (measurePreserving_scaleYuleSample D hlam hc).measure_preimage hmeas.nullMeasurableSet,
    hpre]

/-- Space-time scaling identity (`\eqref{eq:scaling_probabilities}`, first equality): for
`0 ≤ lam`, `0 < t`, and `0 < s`,
$p_r^\lambda(t, x) = p_{r s / t}^{\lambda t / s}(s, (s / t) x)$. -/
theorem yuleConnectProb_scaling (D : ℕ) [NeZero D] {lam t s : ℝ}
    (hlam : 0 ≤ lam) (ht : 0 < t) (hs : 0 < s) (r : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    yuleConnectProb D lam r t x =
      yuleConnectProb D (lam * t / s) (r * s / t) s ((s / t) • x) := by
  have h := yuleConnectProb_scale_param D hlam (div_pos ht hs) r t x
  rw [div_div_cancel₀ ht.ne', show r / (t / s) = r * s / t by field_simp [ht.ne', hs.ne'],
    show lam * (t / s) = lam * t / s by ring, inv_div] at h
  exact h

/-- Space-time scaling to unit time (`\eqref{eq:scaling_probabilities}`, second equality):
$p_r^\lambda(t, x) = p_{r / t}^{\lambda t}(1, (1 / t) x)$ for `0 ≤ lam` and `0 < t`. -/
theorem yuleConnectProb_scaling_one (D : ℕ) [NeZero D] {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht : 0 < t) (r : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    yuleConnectProb D lam r t x =
      yuleConnectProb D (lam * t) (r / t) 1 ((1 / t) • x) := by
  simpa using yuleConnectProb_scaling D hlam ht zero_lt_one r x

/-- Space-time scaling to unit radius (`\eqref{eq:scaling_probabilities}`, third equality):
$p_r^\lambda(t, x) = p_{r / \|x\|}^{\lambda \|x\|}(t / \|x\|, e)$ for `0 ≤ lam`, `x ≠ 0`, and
`‖e‖ = 1`. -/
theorem yuleConnectProb_scaling_unit (D : ℕ) [NeZero D] {lam : ℝ} (hlam : 0 ≤ lam)
    (r t : ℝ) {x e : EuclideanSpace ℝ (Fin D)} (hx : x ≠ 0) (he : ‖e‖ = 1) :
    yuleConnectProb D lam r t x =
      yuleConnectProb D (lam * ‖x‖) (r / ‖x‖) (t / ‖x‖) e := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [yuleConnectProb_scale_param D hlam hnx r t x]
  refine yuleConnectProb_eq_of_norm_eq D (lam * ‖x‖) (r / ‖x‖) (t / ‖x‖) ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne', he]

theorem yuleConnectProb_scaling_radial_one (D : ℕ) [NeZero D] {lam : ℝ} (hlam : 0 ≤ lam)
    (r t : ℝ) {x : EuclideanSpace ℝ (Fin D)} (hx : x ≠ 0) :
    yuleConnectProb D lam r t x =
      yuleConnectProbRadial D (lam * ‖x‖) (r / ‖x‖) (t / ‖x‖) 1 := by
  have he : ‖(EuclideanSpace.single ⟨0, NeZero.pos D⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin D))‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  rw [yuleConnectProb_scaling_unit D hlam r t hx he, yuleConnectProbRadial_def]
  split_ifs with hD
  · rfl
  · exact absurd (NeZero.pos D) hD

/-- Intensity comparison inequality (line 489): for `0 ≤ lam`, `1 ≤ a`, `0 ≤ r`, and `0 ≤ t`,
$p_r^\lambda(t, x) \le p_r^{a\lambda}(t, a^{-1} x)$. -/
theorem yuleConnectProb_le_mul_intensity (D : ℕ) [NeZero D] {lam a r t : ℝ}
    (hlam : 0 ≤ lam) (ha : 1 ≤ a) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin D)) :
    yuleConnectProb D lam r t x ≤ yuleConnectProb D (a * lam) r t ((1 / a) • x) := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · by_cases hxr : ‖x‖ ≤ r
    · have hax : ‖(1 / a) • x‖ ≤ r := by
        rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr ha_pos.le), one_div]
        exact (inv_mul_le_iff₀ ha_pos).mpr (hxr.trans (le_mul_of_one_le_left hr ha))
      rw [yuleConnectProb_eq_one_of_norm_le D lam hxr le_rfl,
        yuleConnectProb_eq_one_of_norm_le D (a * lam) hax le_rfl]
    · push Not at hxr
      rw [yuleConnectProb_eq_zero_of_lt_norm_sub D lam le_rfl (sub_pos.mpr hxr)]
      exact yuleConnectProb_nonneg D (a * lam) r 0 ((1 / a) • x)
  · have hat : t ≤ a * t := le_mul_of_one_le_left ht_pos.le ha
    have hat_pos : 0 < a * t := mul_pos ha_pos ht_pos
    calc yuleConnectProb D lam r t x
        ≤ yuleConnectProb D lam r (a * t) x := yuleConnectProb_mono D lam le_rfl hat x
      _ = yuleConnectProb D (lam * (a * t) / t) (r * t / (a * t)) t ((t / (a * t)) • x) :=
          yuleConnectProb_scaling D hlam hat_pos ht_pos r x
      _ = yuleConnectProb D (a * lam) (r / a) t ((1 / a) • x) := by
          rw [show lam * (a * t) / t = a * lam by field_simp [ht_pos.ne'],
            show r * t / (a * t) = r / a by field_simp [ht_pos.ne', ha_pos.ne'],
            show t / (a * t) = 1 / a by field_simp [ht_pos.ne', ha_pos.ne']]
      _ ≤ yuleConnectProb D (a * lam) r t ((1 / a) • x) :=
          yuleConnectProb_mono D (a * lam) (div_le_self hr ha) le_rfl ((1 / a) • x)

end GeneralInequalities

/-! ### 4. Planar ($D = 2$) no-branching probability and functional equation -/

section PlanarFunctionalEquation

/-- Planar ($D = 2$) no-branching avoidance probability $f_r^\lambda(t, d)$ (lines 461–466)
for $\|x\| = d > r \ge 0$ and $t \ge d - r$. -/
def planarNoBranchAvoidProb (r t d : ℝ) : ℝ :=
  if t ≤ Real.sqrt (d ^ 2 - r ^ 2) then
    1 - Real.arccos ((d ^ 2 + t ^ 2 - r ^ 2) / (2 * t * d)) / Real.pi
  else
    1 - Real.arcsin (r / d) / Real.pi

theorem planarNoBranchAvoidProb_def (r t d : ℝ) :
    planarNoBranchAvoidProb r t d =
      if t ≤ Real.sqrt (d ^ 2 - r ^ 2) then
        1 - Real.arccos ((d ^ 2 + t ^ 2 - r ^ 2) / (2 * t * d)) / Real.pi
      else 1 - Real.arcsin (r / d) / Real.pi := rfl

theorem planarNoBranchAvoidProb_of_le_sqrt {r t d : ℝ} (ht : t ≤ Real.sqrt (d ^ 2 - r ^ 2)) :
    planarNoBranchAvoidProb r t d =
      1 - Real.arccos ((d ^ 2 + t ^ 2 - r ^ 2) / (2 * t * d)) / Real.pi :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

theorem planarNoBranchAvoidProb_of_sqrt_lt {r t d : ℝ} (ht : Real.sqrt (d ^ 2 - r ^ 2) < t) :
    planarNoBranchAvoidProb r t d = 1 - Real.arcsin (r / d) / Real.pi :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)

private def planarBasePt (d : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![d, 0]

private lemma norm_planarBasePt {d : ℝ} (hd : 0 ≤ d) : ‖planarBasePt d‖ = d := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [planarBasePt, Real.sqrt_sq hd]

private def planarDir (θ : ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi))

private lemma coe_planarDir (θ : ℝ) :
    (planarDir θ : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] :=
  TauCeti.circleSphereHomeomorph_coe θ

private def planarRay (L θ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun s : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2)) + s • (planarDir θ : EuclideanSpace ℝ (Fin 2))) ''
    Icc 0 L

private lemma dist_sq_planarBasePt_smul_planarDir (d s θ : ℝ) :
    dist (planarBasePt d) (s • (planarDir θ : EuclideanSpace ℝ (Fin 2))) ^ 2 =
      d ^ 2 + s ^ 2 - 2 * d * s * Real.cos θ := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp only [planarBasePt, coe_planarDir, PiLp.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, Real.dist_eq, sq_abs]
  have hcs := Real.cos_sq_add_sin_sq θ
  calc (d - s * Real.cos θ) ^ 2 + (0 - s * Real.sin θ) ^ 2
      = d ^ 2 - 2 * d * s * Real.cos θ + s ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = d ^ 2 + s ^ 2 - 2 * d * s * Real.cos θ := by rw [hcs]; ring

private lemma norm_planarBasePt_sub_smul_planarDir (d s θ : ℝ) :
    ‖planarBasePt d - s • (planarDir θ : EuclideanSpace ℝ (Fin 2))‖ =
      Real.sqrt (d ^ 2 + s ^ 2 - 2 * d * s * Real.cos θ) := by
  rw [← dist_eq_norm, ← Real.sqrt_sq dist_nonneg, dist_sq_planarBasePt_smul_planarDir]

private lemma lt_infDist_planarRay_iff {d r L θ : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L) :
    r < Metric.infDist (planarBasePt d) (planarRay L θ) ↔
      ∀ s ∈ Icc 0 L, r ^ 2 < d ^ 2 + s ^ 2 - 2 * d * s * Real.cos θ := by
  have hcomp : IsCompact (planarRay L θ) := isCompact_Icc.image (by fun_prop)
  have hne : (planarRay L θ).Nonempty := ⟨0, ⟨0, ⟨le_rfl, hL⟩, by simp⟩⟩
  constructor
  · intro hinf s hs
    have hmem : s • (planarDir θ : EuclideanSpace ℝ (Fin 2)) ∈ planarRay L θ :=
      ⟨s, hs, by simp⟩
    have hlt : r < dist (planarBasePt d) (s • (planarDir θ : EuclideanSpace ℝ (Fin 2))) :=
      hinf.trans_le (Metric.infDist_le_dist_of_mem hmem)
    rw [← dist_sq_planarBasePt_smul_planarDir]
    exact (sq_lt_sq₀ hr dist_nonneg).mpr hlt
  · intro hall
    obtain ⟨y₀, hy₀, hmin⟩ := hcomp.exists_isMinOn hne
      (continuous_const.dist continuous_id).continuousOn
    have hle_inf : dist (planarBasePt d) y₀ ≤ Metric.infDist (planarBasePt d) (planarRay L θ) :=
      (Metric.le_infDist hne).mpr fun y hy ↦ hmin hy
    rcases hy₀ with ⟨s, hs, rfl⟩
    simp only [zero_add] at hle_inf
    have hsq : r ^ 2 <
        dist (planarBasePt d) (s • (planarDir θ : EuclideanSpace ℝ (Fin 2))) ^ 2 := by
      rw [dist_sq_planarBasePt_smul_planarDir]; exact hall s hs
    exact ((sq_lt_sq₀ hr dist_nonneg).mp hsq).trans_le hle_inf

private lemma arcsin_div_bounds {r d : ℝ} (hr : 0 ≤ r) (hrd : r < d) :
    0 ≤ Real.arcsin (r / d) ∧ Real.arcsin (r / d) < Real.pi / 2 ∧
      Real.sin (Real.arcsin (r / d)) = r / d ∧
      Real.cos (Real.arcsin (r / d)) = Real.sqrt (d ^ 2 - r ^ 2) / d := by
  have hd : 0 < d := lt_of_le_of_lt hr hrd
  have hdiv_lt : r / d < 1 := (div_lt_one hd).mpr hrd
  refine ⟨Real.arcsin_nonneg.mpr (div_nonneg hr hd.le), Real.arcsin_lt_pi_div_two.mpr hdiv_lt,
    Real.sin_arcsin (by linarith [div_nonneg hr hd.le]) hdiv_lt.le, ?_⟩
  rw [Real.cos_arcsin, show 1 - (r / d) ^ 2 = (d ^ 2 - r ^ 2) / d ^ 2 by field_simp [hd.ne'],
    Real.sqrt_div (by nlinarith), Real.sqrt_sq hd.le]

private lemma planarRay_root_bounds {r d θ : ℝ} (hr : 0 ≤ r) (hrd : r < d)
    (hθ : θ ∈ Ioo (-Real.arcsin (r / d)) (Real.arcsin (r / d))) :
    0 < r ^ 2 - d ^ 2 * Real.sin θ ^ 2 ∧
      0 < d * Real.cos θ - Real.sqrt (r ^ 2 - d ^ 2 * Real.sin θ ^ 2) ∧
      d * Real.cos θ - Real.sqrt (r ^ 2 - d ^ 2 * Real.sin θ ^ 2) ≤ Real.sqrt (d ^ 2 - r ^ 2) ∧
      ∀ s : ℝ, (s - (d * Real.cos θ - Real.sqrt (r ^ 2 - d ^ 2 * Real.sin θ ^ 2))) *
        (s - (d * Real.cos θ + Real.sqrt (r ^ 2 - d ^ 2 * Real.sin θ ^ 2))) =
        d ^ 2 + s ^ 2 - 2 * d * s * Real.cos θ - r ^ 2 := by
  obtain ⟨_, hα0_lt, hsin_α0, _⟩ := arcsin_div_bounds hr hrd
  have hd : 0 < d := lt_of_le_of_lt hr hrd
  have hθ_lo : -(Real.pi / 2) < θ := by linarith [hθ.1]
  have hθ_hi : θ < Real.pi / 2 := by linarith [hθ.2]
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hθ_lo, hθ_hi⟩
  have hsin_lt : Real.sin θ < r / d := by
    rw [← hsin_α0]; exact Real.sin_lt_sin_of_lt_of_le_pi_div_two hθ_lo.le hα0_lt.le hθ.2
  have hsin_gt : -(r / d) < Real.sin θ := by
    rw [← hsin_α0, ← Real.sin_neg]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hθ_hi.le hθ.1
  have hdisc_pos : 0 < r ^ 2 - d ^ 2 * Real.sin θ ^ 2 := by
    have habs : |Real.sin θ| < r / d := abs_lt.mpr ⟨hsin_gt, hsin_lt⟩
    have hsq : Real.sin θ ^ 2 < (r / d) ^ 2 := by
      nlinarith [abs_nonneg (Real.sin θ), sq_abs (Real.sin θ)]
    have := mul_lt_mul_of_pos_left hsq (sq_pos_of_pos hd)
    have hrw : d ^ 2 * (r / d) ^ 2 = r ^ 2 := by field_simp [hd.ne']
    linarith
  let Δ := Real.sqrt (r ^ 2 - d ^ 2 * Real.sin θ ^ 2)
  let s₀ := d * Real.cos θ - Δ
  let s₁ := d * Real.cos θ + Δ
  have hΔ_sq : Δ ^ 2 = r ^ 2 - d ^ 2 * Real.sin θ ^ 2 := Real.sq_sqrt hdisc_pos.le
  have hcs := Real.cos_sq_add_sin_sq θ
  have hprod : s₀ * s₁ = d ^ 2 - r ^ 2 := by dsimp [s₀, s₁]; linear_combination -hΔ_sq + d ^ 2 * hcs
  have hs₁_pos : 0 < s₁ := by
    linarith [mul_pos hd hcos_pos, Real.sqrt_nonneg (r ^ 2 - d ^ 2 * Real.sin θ ^ 2)]
  have hs₀_pos : 0 < s₀ := (mul_pos_iff_of_pos_right hs₁_pos).mp (by rw [hprod]; nlinarith)
  have hs₀_le_s₁ : s₀ ≤ s₁ := by
    dsimp [s₀, s₁]; linarith [Real.sqrt_nonneg (r ^ 2 - d ^ 2 * Real.sin θ ^ 2)]
  refine ⟨hdisc_pos, hs₀_pos,
    Real.le_sqrt_of_sq_le (by
      rw [sq]; exact (mul_le_mul_of_nonneg_left hs₀_le_s₁ hs₀_pos.le).trans_eq hprod),
    fun s ↦ ?_⟩
  linear_combination -hΔ_sq + d ^ 2 * hcs

private lemma lt_infDist_planarRay_of_mem_Ioo_abs {r d L θ : ℝ}
    (hr : 0 ≤ r) (hrd : r < d) (hL : 0 ≤ L)
    (hθ : θ ∈ Ioo (-Real.arcsin (r / d)) (Real.arcsin (r / d))) :
    r < Metric.infDist (planarBasePt d) (planarRay L θ) ↔
      L < d * Real.cos θ - Real.sqrt (r ^ 2 - d ^ 2 * Real.sin θ ^ 2) := by
  obtain ⟨hdisc_pos, hs₀_pos, _, hquad⟩ := planarRay_root_bounds hr hrd hθ
  let s₀ := d * Real.cos θ - Real.sqrt (r ^ 2 - d ^ 2 * Real.sin θ ^ 2)
  let s₁ := d * Real.cos θ + Real.sqrt (r ^ 2 - d ^ 2 * Real.sin θ ^ 2)
  have hs₀_lt_s₁ : s₀ < s₁ := by dsimp [s₀, s₁]; linarith [Real.sqrt_pos.mpr hdisc_pos]
  rw [lt_infDist_planarRay_iff hr hL]
  constructor
  · intro hall; by_contra! hle
    have h0 := hall s₀ ⟨hs₀_pos.le, hle⟩
    have hq0 := hquad s₀; rw [sub_self, zero_mul] at hq0; linarith
  · intro hLs s hs
    have hs_lt₀ : s < s₀ := lt_of_le_of_lt hs.2 hLs
    have hpos : 0 < (s - s₀) * (s - s₁) :=
      mul_pos_of_neg_of_neg (sub_neg.mpr hs_lt₀) (sub_neg.mpr (hs_lt₀.trans hs₀_lt_s₁))
    linarith [hquad s]

private lemma lt_infDist_planarRay_of_mem_Ioo_outer {r d L θ : ℝ}
    (hr : 0 ≤ r) (hrd : r < d) (hL : 0 ≤ L)
    (hθ : θ ∈ Ioo (Real.arcsin (r / d)) (2 * Real.pi - Real.arcsin (r / d))) :
    r < Metric.infDist (planarBasePt d) (planarRay L θ) := by
  obtain ⟨_, _, hsin_α0, _⟩ := arcsin_div_bounds hr hrd
  have hd : 0 < d := lt_of_le_of_lt hr hrd
  rw [lt_infDist_planarRay_iff hr hL]
  intro s hs
  by_cases hcos : Real.cos θ ≤ 0
  · have hnonneg : 0 ≤ -2 * d * s * Real.cos θ :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.1) hcos
    nlinarith [sq_nonneg s]
  · push Not at hcos
    have hsin_gt : (r / d) ^ 2 < Real.sin θ ^ 2 := by
      by_cases hle_pi : θ ≤ Real.pi / 2
      · have hlt : r / d < Real.sin θ := by
          rw [← hsin_α0]; exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hle_pi hθ.1
        nlinarith [div_nonneg hr hd.le]
      · push Not at hle_pi
        have hgt_3pi2 : 3 * Real.pi / 2 < θ := by
          by_contra! hle_3pi2
          have hcos_le : Real.cos θ ≤ 0 := by
            have hpos' : 0 ≤ Real.cos (θ - Real.pi) :=
              Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
            rw [Real.cos_sub_pi] at hpos'; linarith
          linarith
        have hlt_neg : Real.sin θ < -(r / d) := by
          rw [← Real.sin_sub_two_pi, ← hsin_α0, ← Real.sin_neg]
          exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
            (by linarith) (by linarith) (by linarith [hθ.2])
        nlinarith [div_nonneg hr hd.le]
    have hcs := Real.cos_sq_add_sin_sq θ
    have hdecomp : d ^ 2 + s ^ 2 - 2 * d * s * Real.cos θ =
        (s - d * Real.cos θ) ^ 2 + d ^ 2 * Real.sin θ ^ 2 := by linear_combination -d ^ 2 * hcs
    have hmul : r ^ 2 < d ^ 2 * Real.sin θ ^ 2 := by
      have := mul_lt_mul_of_pos_left hsin_gt (sq_pos_of_pos hd)
      have hrw : d ^ 2 * (r / d) ^ 2 = r ^ 2 := by field_simp [hd.ne']
      linarith
    linarith [sq_nonneg (s - d * Real.cos θ)]

private lemma lt_sub_sqrt_iff_arccos_lt {r d t θ : ℝ}
    (hr : 0 ≤ r) (hrd : r < d) (ht_lo : d - r ≤ t) (ht_hi : t ≤ Real.sqrt (d ^ 2 - r ^ 2))
    (hθ : θ ∈ Ioo (-Real.arcsin (r / d)) (Real.arcsin (r / d))) :
    t < d * Real.cos θ - Real.sqrt (r ^ 2 - d ^ 2 * Real.sin θ ^ 2) ↔
      Real.arccos ((d ^ 2 + t ^ 2 - r ^ 2) / (2 * t * d)) < |θ| := by
  obtain ⟨_, _, _, hcos_α0⟩ := arcsin_div_bounds hr hrd
  obtain ⟨hdisc_pos, _, _, _⟩ := planarRay_root_bounds hr hrd hθ
  have hd : 0 < d := lt_of_le_of_lt hr hrd
  have ht_pos : 0 < t := by linarith
  have hθ_lo : -(Real.pi / 2) < θ := by linarith [hθ.1]
  have hθ_hi : θ < Real.pi / 2 := by linarith [hθ.2]
  have hcos_α0_le : Real.cos (Real.arcsin (r / d)) ≤ Real.cos θ := by
    rw [← Real.cos_abs θ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ)
      (by linarith [abs_lt.mpr ⟨hθ_lo, hθ_hi⟩]) (le_of_lt (abs_lt.mpr hθ))
  have hdcos_ge : t ≤ d * Real.cos θ := by
    have h1 : Real.sqrt (d ^ 2 - r ^ 2) ≤ d * Real.cos θ := by
      have := mul_le_mul_of_nonneg_left hcos_α0_le hd.le
      rwa [hcos_α0, mul_div_cancel₀ _ hd.ne'] at this
    linarith
  let c := (d ^ 2 + t ^ 2 - r ^ 2) / (2 * t * d)
  have hc_ge_cos : Real.cos (Real.arcsin (r / d)) ≤ c := by
    rw [hcos_α0]; dsimp only [c]
    have hdiff : (d ^ 2 + t ^ 2 - r ^ 2) / (2 * t * d) - Real.sqrt (d ^ 2 - r ^ 2) / d =
        (t - Real.sqrt (d ^ 2 - r ^ 2)) ^ 2 / (2 * t * d) := by
      have hsq : Real.sqrt (d ^ 2 - r ^ 2) ^ 2 = d ^ 2 - r ^ 2 := Real.sq_sqrt (by nlinarith)
      field_simp [ht_pos.ne', hd.ne']; linarith
    linarith [show 0 ≤ (t - Real.sqrt (d ^ 2 - r ^ 2)) ^ 2 / (2 * t * d) by positivity]
  have hc_le_one : c ≤ 1 := by
    have hsqrt_le_d : Real.sqrt (d ^ 2 - r ^ 2) ≤ d := Real.sqrt_le_iff.mpr ⟨hd.le, by nlinarith⟩
    exact (div_le_one (by positivity)).mpr (by nlinarith)
  have hc_ge_neg_one : -1 ≤ c := by linarith [Real.neg_one_le_cos (Real.arcsin (r / d))]
  have harccos_lt_iff : Real.arccos c < |θ| ↔ Real.cos |θ| < c := by
    constructor
    · intro hlt
      have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg c)
        (by linarith [abs_lt.mpr ⟨hθ_lo, hθ_hi⟩]) hlt
      rwa [Real.cos_arccos hc_ge_neg_one hc_le_one] at h1
    · intro hlt; by_contra! hle
      have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (Real.arccos_le_pi c) hle
      rw [Real.cos_arccos hc_ge_neg_one hc_le_one] at h1; linarith
  rw [harccos_lt_iff, Real.cos_abs]
  have hcs := Real.cos_sq_add_sin_sq θ
  have hcs_d : d ^ 2 * Real.cos θ ^ 2 + d ^ 2 * Real.sin θ ^ 2 = d ^ 2 := by
    linear_combination d ^ 2 * hcs
  constructor
  · intro hlt
    have hpos_lhs : 0 < d * Real.cos θ - t :=
      by linarith [Real.sqrt_nonneg (r ^ 2 - d ^ 2 * Real.sin θ ^ 2)]
    have hsq : r ^ 2 - d ^ 2 * Real.sin θ ^ 2 < (d * Real.cos θ - t) ^ 2 := by
      rw [← Real.sq_sqrt hdisc_pos.le]
      exact (sq_lt_sq₀ (Real.sqrt_nonneg _) hpos_lhs.le).mpr (by linarith)
    exact (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
  · intro hlt
    have h2 : Real.cos θ * (2 * t * d) < d ^ 2 + t ^ 2 - r ^ 2 :=
      (lt_div_iff₀ (by positivity)).mp hlt
    have hsq : Real.sqrt (r ^ 2 - d ^ 2 * Real.sin θ ^ 2) ^ 2 < (d * Real.cos θ - t) ^ 2 := by
      rw [Real.sq_sqrt hdisc_pos.le]; nlinarith
    linarith [(sq_lt_sq₀ (Real.sqrt_nonneg _) (sub_nonneg.mpr hdcos_ge)).mp hsq]

private lemma integral_uniformSphere_two {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ}
    (hg : Measurable g) (a : ℝ) :
    ∫ u, g u ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) =
      (2 * Real.pi)⁻¹ * ∫ θ in a..(a + 2 * Real.pi), g (planarDir θ) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hmeas_c : Measurable (TauCeti.circleSphereHomeomorph :
      AddCircle (2 * Real.pi) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    TauCeti.circleSphereHomeomorph.measurable
  rw [← TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
    integral_map hmeas_c.aemeasurable hg.aestronglyMeasurable, AddCircle.integral_haarAddCircle,
    smul_eq_mul, ← AddCircle.intervalIntegral_preimage (2 * Real.pi) a
      (fun b : AddCircle (2 * Real.pi) ↦ g (TauCeti.circleSphereHomeomorph b))]
  rfl

private lemma yuleMeasure_zero_eq_of_wait_gt {D : ℕ} [NeZero D] {t : ℝ} (ht : 0 ≤ t)
    {E F : Set (YuleSampleSpace D)}
    (heq : ∀ ω : YuleSampleSpace D, ENNReal.ofReal t < (ω []).1 → (ω ∈ E ↔ ω ∈ F)) :
    yuleMeasure D 0 E = yuleMeasure D 0 F := by
  have hnull : yuleMeasure D 0 {ω : YuleSampleSpace D | (ω []).1 ≤ ENNReal.ofReal t} = 0 := by
    rw [show {ω : YuleSampleSpace D | (ω []).1 ≤ ENNReal.ofReal t} =
          (fun ω : YuleSampleSpace D ↦ (ω []).1) ⁻¹' Iic (ENNReal.ofReal t) from rfl,
      (measurePreserving_fst_eval_yuleMeasure D 0 []).measure_preimage
        measurableSet_Iic.nullMeasurableSet, expWaitingMeasure_Iic_ofReal le_rfl ht]; simp
  have hstep : ∀ A B : Set (YuleSampleSpace D),
      (∀ ω, ENNReal.ofReal t < (ω []).1 → ω ∈ A → ω ∈ B) →
      yuleMeasure D 0 A ≤ yuleMeasure D 0 B := fun A B hAB ↦ by
    have hd0 : yuleMeasure D 0 (A \ B) = 0 := measure_mono_null (fun ω ⟨hA, hnB⟩ ↦ by
      simp only [Set.mem_ofPred_eq]; by_contra! hw; exact hnB (hAB ω hw hA)) hnull
    calc yuleMeasure D 0 A = yuleMeasure D 0 ((A ∩ B) ∪ (A \ B)) := by rw [inter_union_sdiff]
      _ ≤ yuleMeasure D 0 (A ∩ B) + yuleMeasure D 0 (A \ B) := measure_union_le _ _
      _ ≤ yuleMeasure D 0 B + yuleMeasure D 0 (A \ B) :=
          add_le_add (measure_mono inter_subset_right) le_rfl
      _ = yuleMeasure D 0 B := by rw [hd0, add_zero]
  exact le_antisymm (hstep E F fun ω hw ↦ (heq ω hw).mp) (hstep F E fun ω hw ↦ (heq ω hw).mpr)

/-- Explicit planar ($D = 2$) zero-intensity avoidance probability (lines 461–466): for
$\|x\| = d > r \ge 0$ and $t \ge d - r$, $q_r^0(t, x) = f_r^\lambda(t, d)$. -/
theorem yuleAvoidProb_two_zero_eq {r t d : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ = d) (hr : 0 ≤ r) (hrd : r < d) (ht : d - r ≤ t) :
    yuleAvoidProb 2 0 r t x = planarNoBranchAvoidProb r t d := by
  have hd : 0 < d := lt_of_le_of_lt hr hrd
  have ht0 : 0 ≤ t := by linarith
  rw [yuleAvoidProb_eq_of_norm_eq 2 0 r t (hx.trans (norm_planarBasePt hd.le).symm)]
  let x₀ := planarBasePt d
  let B : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {u | r < Metric.infDist x₀
      ((fun s : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2)) + s • (u : EuclideanSpace ℝ (Fin 2))) ''
        Icc 0 t)}
  have hB_meas : MeasurableSet B := by
    have hpre : B = (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (fun _ : List Bool ↦ (⊤, u))) ⁻¹'
        {ω : YuleSampleSpace 2 | r < Metric.infDist x₀ (yuleTreeSet 0 t ω)} := by
      ext u; simp only [B, mem_preimage, Set.mem_ofPred_eq]
      rw [yuleTreeSet_of_lt_root_wait 0 ht0 ENNReal.ofReal_lt_top]
    exact hpre ▸ (measurable_pi_iff.mpr fun _ ↦ measurable_const.prodMk measurable_id)
      (measurableSet_lt measurable_const (measurable_infDist_yuleTreeSet 0 x₀ t))
  have hprob_eq : yuleAvoidProb 2 0 r t x₀ =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real B := by
    have hmeas_eq := yuleMeasure_zero_eq_of_wait_gt (D := 2) ht0
      (E := {ω : YuleSampleSpace 2 | r < Metric.infDist x₀ (yuleTreeSet 0 t ω)})
      (F := (fun ω : YuleSampleSpace 2 ↦ ω []) ⁻¹' (univ ×ˢ B)) fun ω hw ↦ by
        simp only [B, mem_preimage, mem_prod, mem_univ, true_and, Set.mem_ofPred_eq]
        rw [yuleTreeSet_of_lt_root_wait 0 ht0 hw]
    rw [yuleAvoidProb_def, measureReal_def, hmeas_eq,
      (measurePreserving_eval_yuleMeasure 2 0 []).measure_preimage
        (MeasurableSet.univ.prod hB_meas).nullMeasurableSet,
      Measure.prod_prod, measure_univ, one_mul, measureReal_def]
  rw [hprob_eq, ← integral_indicator_one hB_meas,
    integral_uniformSphere_two (measurable_one.indicator hB_meas) (-Real.arcsin (r / d)),
    show -Real.arcsin (r / d) + 2 * Real.pi = 2 * Real.pi - Real.arcsin (r / d) by ring]
  obtain ⟨hα0_nn, _, _, hcos_α0⟩ := arcsin_div_bounds hr hrd
  set α₀ := Real.arcsin (r / d)
  by_cases ht_sqrt : t ≤ Real.sqrt (d ^ 2 - r ^ 2)
  · rw [planarNoBranchAvoidProb_of_le_sqrt ht_sqrt]
    let β := Real.arccos ((d ^ 2 + t ^ 2 - r ^ 2) / (2 * t * d))
    have ht_pos : 0 < t := by linarith
    have hc_ge_cos : Real.cos α₀ ≤ (d ^ 2 + t ^ 2 - r ^ 2) / (2 * t * d) := by
      rw [hcos_α0]
      have hdiff : (d ^ 2 + t ^ 2 - r ^ 2) / (2 * t * d) - Real.sqrt (d ^ 2 - r ^ 2) / d =
          (t - Real.sqrt (d ^ 2 - r ^ 2)) ^ 2 / (2 * t * d) := by
        have hsq : Real.sqrt (d ^ 2 - r ^ 2) ^ 2 = d ^ 2 - r ^ 2 := Real.sq_sqrt (by nlinarith)
        field_simp [ht_pos.ne', hd.ne']; linarith
      linarith [show 0 ≤ (t - Real.sqrt (d ^ 2 - r ^ 2)) ^ 2 / (2 * t * d) by positivity]
    have hc_le_one : (d ^ 2 + t ^ 2 - r ^ 2) / (2 * t * d) ≤ 1 := by
      have hsqrt_le_d : Real.sqrt (d ^ 2 - r ^ 2) ≤ d := Real.sqrt_le_iff.mpr ⟨hd.le, by nlinarith⟩
      exact (div_le_one (by positivity)).mpr (by nlinarith)
    have hβ_nn : 0 ≤ β := Real.arccos_nonneg _
    have hβ_le_α0 : β ≤ α₀ := by
      by_contra! hlt
      have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi hα0_nn (Real.arccos_le_pi _) hlt
      rw [Real.cos_arccos (by linarith [Real.neg_one_le_cos α₀]) hc_le_one] at h1; linarith
    let J := Ioo (-α₀) (-β) ∪ Ioo β (2 * Real.pi - α₀)
    have hJ_meas : MeasurableSet J := measurableSet_Ioo.union measurableSet_Ioo
    have hae_ioc : ∀ᵐ θ, θ ∈ Set.uIoc (-α₀) (2 * Real.pi - α₀) →
        B.indicator (1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ) (planarDir θ) =
          J.indicator (1 : ℝ → ℝ) θ := by
      have hnull : volume ({-α₀, -β, β, α₀, 2 * Real.pi - α₀} : Set ℝ) = 0 :=
        (Set.toFinite _).measure_zero volume
      filter_upwards [compl_mem_ae_iff.mpr hnull] with θ hθ_not hθ_mem
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ_mem
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hθ_not
      have hθ_gt_negα0 : -α₀ < θ := hθ_mem.1
      have hθ_lt_top : θ < 2 * Real.pi - α₀ := lt_of_le_of_ne hθ_mem.2 hθ_not.2.2.2.2
      by_cases hlt_α0 : θ < α₀
      · have hiff := (lt_infDist_planarRay_of_mem_Ioo_abs hr hrd ht0 ⟨hθ_gt_negα0, hlt_α0⟩).trans
          (lt_sub_sqrt_iff_arccos_lt hr hrd ht ht_sqrt ⟨hθ_gt_negα0, hlt_α0⟩)
        by_cases hβ_abs : β < |θ|
        · have hmemB : planarDir θ ∈ B := hiff.mpr hβ_abs
          have hmemJ : θ ∈ J := by
            rcases lt_or_ge θ 0 with hneg | hpos
            · rw [abs_of_neg hneg] at hβ_abs; exact Or.inl ⟨hθ_gt_negα0, by linarith⟩
            · rw [abs_of_nonneg hpos] at hβ_abs; exact Or.inr ⟨hβ_abs, hθ_lt_top⟩
          simp [hmemB, hmemJ]
        · push Not at hβ_abs
          have hnmemB : planarDir θ ∉ B := mt hiff.mp (not_lt.mpr hβ_abs)
          have hnmemJ : θ ∉ J := by
            rintro (⟨_, hlt⟩ | ⟨hgt, _⟩)
            · have hneg : θ < 0 := by linarith
              rw [abs_of_neg hneg] at hβ_abs; linarith
            · have hpos : 0 ≤ θ := by linarith
              rw [abs_of_nonneg hpos] at hβ_abs; linarith
          simp [hnmemB, hnmemJ]
      · push Not at hlt_α0
        have hgt_α0 : α₀ < θ := lt_of_le_of_ne hlt_α0 (Ne.symm hθ_not.2.2.2.1)
        have hmemB : planarDir θ ∈ B :=
          lt_infDist_planarRay_of_mem_Ioo_outer hr hrd ht0 ⟨hgt_α0, hθ_lt_top⟩
        simp [hmemB, show θ ∈ J from Or.inr ⟨by linarith, hθ_lt_top⟩]
    rw [intervalIntegral.integral_congr_ae hae_ioc,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_indicator hJ_meas]
    simp only [Pi.one_apply, integral_const, smul_eq_mul, mul_one]
    rw [measureReal_def, Measure.restrict_apply_univ, Measure.restrict_apply hJ_meas,
      show J ∩ Ioc (-α₀) (2 * Real.pi - α₀) = J by
        ext θ; simp only [J, mem_inter_iff, mem_union, mem_Ioo, mem_Ioc]
        exact ⟨fun h ↦ h.1,
          fun h ↦ by rcases h with h | h <;> exact ⟨by tauto, by linarith, by linarith⟩⟩,
      measure_union
        (Set.disjoint_left.mpr fun θ h1 h2 ↦ by linarith [h1.2, h2.1]) measurableSet_Ioo,
      Real.volume_Ioo, Real.volume_Ioo,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    rw [show (2 * Real.pi)⁻¹ * (-β - -α₀ + (2 * Real.pi - α₀ - β)) = 1 - β / Real.pi by
      field_simp [Real.pi_ne_zero]; ring]
  · push Not at ht_sqrt
    rw [planarNoBranchAvoidProb_of_sqrt_lt ht_sqrt]
    have hae_ioc : ∀ᵐ θ, θ ∈ Set.uIoc (-α₀) (2 * Real.pi - α₀) →
        B.indicator (1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ) (planarDir θ) =
          (Ioo α₀ (2 * Real.pi - α₀)).indicator (1 : ℝ → ℝ) θ := by
      have hnull : volume ({-α₀, α₀, 2 * Real.pi - α₀} : Set ℝ) = 0 :=
        (Set.toFinite _).measure_zero volume
      filter_upwards [compl_mem_ae_iff.mpr hnull] with θ hθ_not hθ_mem
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ_mem
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hθ_not
      have hθ_gt_negα0 : -α₀ < θ := hθ_mem.1
      have hθ_lt_top : θ < 2 * Real.pi - α₀ := lt_of_le_of_ne hθ_mem.2 hθ_not.2.2
      by_cases hlt_α0 : θ < α₀
      · have hiff := lt_infDist_planarRay_of_mem_Ioo_abs hr hrd ht0 ⟨hθ_gt_negα0, hlt_α0⟩
        obtain ⟨_, _, hs₀_le_sqrt, _⟩ := planarRay_root_bounds hr hrd ⟨hθ_gt_negα0, hlt_α0⟩
        have hnmemB : planarDir θ ∉ B := mt hiff.mp (not_lt.mpr (hs₀_le_sqrt.trans ht_sqrt.le))
        have hnmemI : θ ∉ Ioo α₀ (2 * Real.pi - α₀) := fun h ↦ not_lt.mpr hlt_α0.le h.1
        simp [hnmemB, hnmemI]
      · push Not at hlt_α0
        have hgt_α0 : α₀ < θ := lt_of_le_of_ne hlt_α0 (Ne.symm hθ_not.2.1)
        have hmemB : planarDir θ ∈ B :=
          lt_infDist_planarRay_of_mem_Ioo_outer hr hrd ht0 ⟨hgt_α0, hθ_lt_top⟩
        simp [hmemB, show θ ∈ Ioo α₀ (2 * Real.pi - α₀) from ⟨hgt_α0, hθ_lt_top⟩]
    rw [intervalIntegral.integral_congr_ae hae_ioc,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_indicator measurableSet_Ioo]
    simp only [Pi.one_apply, integral_const, smul_eq_mul, mul_one]
    rw [measureReal_def, Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Ioo,
      show Ioo α₀ (2 * Real.pi - α₀) ∩ Ioc (-α₀) (2 * Real.pi - α₀) =
          Ioo α₀ (2 * Real.pi - α₀) by
        ext θ; simp only [mem_inter_iff, mem_Ioo, mem_Ioc]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith, by linarith⟩⟩,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    field_simp [Real.pi_ne_zero]; ring

private lemma infEDist_segment_eq_iInf {E : Type*} [PseudoMetricSpace E]
    (y : E) {γ : ℝ → E} (hγ : Continuous γ) {L : ℝ} (hL : 0 ≤ L) :
    Metric.infEDist y (γ '' Icc 0 L) =
      ⨅ p : ℕ × ℕ, if p.1 ≤ p.2 + 1 then
        edist y (γ (((p.1 : ℝ) / ((p.2 + 1 : ℕ) : ℝ)) * L)) else ⊤ := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ⟨k, m⟩ ↦ ?_
    split_ifs with hkm
    · refine Metric.infEDist_le_edist_of_mem
        ⟨((k : ℝ) / ((m + 1 : ℕ) : ℝ)) * L, ⟨by positivity, ?_⟩, rfl⟩
      exact mul_le_of_le_one_left hL ((div_le_one (by positivity)).mpr (by exact_mod_cast hkm))
    · exact le_top
  · rw [Metric.infEDist]
    refine le_iInf fun z ↦ le_iInf fun ⟨τ, hτ, hz⟩ ↦ ?_
    subst hz
    rcases eq_or_lt_of_le hL with rfl | hL_pos
    · have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
      subst hτ0; refine (iInf_le _ (0, 0)).trans ?_; simp
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hγ.continuousAt ε hε
      obtain ⟨m, hm⟩ := exists_nat_gt (L / δ)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have harg_nn : 0 ≤ (τ / L) * ((m + 1 : ℕ) : ℝ) :=
        mul_nonneg (div_nonneg hτ.1 hL_pos.le) hm1_pos.le
      let k := Nat.floor ((τ / L) * ((m + 1 : ℕ) : ℝ))
      have hk_le : k ≤ m + 1 := Nat.floor_le_of_le (by
        have h1 : τ / L ≤ 1 := (div_le_one hL_pos).mpr hτ.2; nlinarith)
      let τ' : ℝ := ((k : ℝ) / ((m + 1 : ℕ) : ℝ)) * L
      have hk_hi : (τ / L) * ((m + 1 : ℕ) : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hτ'_le : τ' ≤ τ := by
        dsimp only [τ']; rw [div_mul_eq_mul_div, div_le_iff₀ hm1_pos]
        have := mul_le_mul_of_nonneg_right (Nat.floor_le harg_nn) hL_pos.le
        rwa [mul_right_comm, div_mul_cancel₀ _ hL_pos.ne'] at this
      have hτ_sub : τ - τ' < δ := by
        have hstep : τ - τ' < L / ((m + 1 : ℕ) : ℝ) := by
          dsimp only [τ']
          rw [div_mul_eq_mul_div, sub_div' hm1_pos.ne', div_lt_div_iff₀ hm1_pos hm1_pos]
          have := mul_lt_mul_of_pos_right hk_hi hL_pos
          rw [mul_right_comm, div_mul_cancel₀ _ hL_pos.ne'] at this; nlinarith
        have hLδ : L / ((m + 1 : ℕ) : ℝ) < δ := by
          rw [div_lt_iff₀ hm1_pos]; have hm' : L < (m : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hm
          push_cast; nlinarith
        linarith
      have hdist_lt : dist τ' τ < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hτ'_le), neg_sub]; exact hτ_sub
      calc (⨅ p : ℕ × ℕ, if p.1 ≤ p.2 + 1 then
              edist y (γ (((p.1 : ℝ) / ((p.2 + 1 : ℕ) : ℝ)) * L)) else ⊤)
          ≤ edist y (γ τ') := by convert iInf_le _ (k, m); simp [hk_le, τ']
        _ ≤ edist y (γ τ) + edist (γ τ) (γ τ') := edist_triangle _ _ _
        _ ≤ edist y (γ τ) + (ε : ℝ≥0∞) := by
            gcongr; rw [edist_comm, edist_dist]
            exact (ENNReal.ofReal_le_ofReal (hδ hdist_lt).le).trans_eq ENNReal.ofReal_coe_nnreal

private lemma measurable_infDist_yuleTreeSet_comp {α : Type*} [MeasurableSpace α] (D : ℕ)
    {fy : α → EuclideanSpace ℝ (Fin D)} (hfy : Measurable fy)
    {ft : α → ℝ} (hft : Measurable ft) {fω : α → YuleSampleSpace D} (hfω : Measurable fω) :
    Measurable (fun a : α ↦ Metric.infDist (fy a) (yuleTreeSet 0 (ft a) (fω a))) := by
  have hm_node : ∀ u : List Bool, Measurable
      (fun a : α ↦ Metric.infEDist (fy a) (yuleNodeSeg 0 (ft a) u (fω a))) := fun u ↦ by
    have hm_seg : Measurable (fun a : α ↦ yuleSegLen (ft a) u (fω a)) := by
      simp only [yuleSegLen_def]
      exact Measurable.ite
        (measurableSet_le hft (measurable_const : Measurable fun _ : α ↦ (0 : ℝ)))
        measurable_const (ENNReal.measurable_toReal.comp
          (((ENNReal.continuous_ofReal.measurable.comp hft).min
            ((measurable_yuleSplitTime u).comp hfω)).sub ((measurable_yuleBirthTime u).comp hfω)))
    have hm_ray : Measurable (fun a : α ↦
        Metric.infEDist (fy a) ((fun τ : ℝ ↦ yuleBirthPos 0 u (fω a) +
          τ • ((fω a u).2 : EuclideanSpace ℝ (Fin D))) '' Icc 0 (yuleSegLen (ft a) u (fω a)))) := by
      rw [show (fun a : α ↦ Metric.infEDist (fy a) ((fun τ : ℝ ↦ yuleBirthPos 0 u (fω a) +
          τ • ((fω a u).2 : EuclideanSpace ℝ (Fin D))) '' Icc 0 (yuleSegLen (ft a) u (fω a)))) =
          fun a ↦ ⨅ p : ℕ × ℕ, if p.1 ≤ p.2 + 1 then
            edist (fy a) (yuleBirthPos 0 u (fω a) +
              (((p.1 : ℝ) / ((p.2 + 1 : ℕ) : ℝ)) * yuleSegLen (ft a) u (fω a)) •
                ((fω a u).2 : EuclideanSpace ℝ (Fin D))) else ⊤ by
        ext a; exact infEDist_segment_eq_iInf _ (by fun_prop) (yuleSegLen_nonneg _ _ _)]
      refine Measurable.iInf fun p ↦ ?_
      by_cases hkm : p.1 ≤ p.2 + 1
      · simp only [hkm, ↓reduceIte]
        exact continuous_edist.measurable.comp (hfy.prodMk
          (((measurable_yuleBirthPos 0 u).comp hfω).add ((measurable_const.mul hm_seg).smul
            (measurable_subtype_coe.comp
              (measurable_snd.comp ((measurable_pi_apply u).comp hfω))))))
      · simp [hkm]
    rw [show (fun a : α ↦ Metric.infEDist (fy a) (yuleNodeSeg 0 (ft a) u (fω a))) =
        fun a ↦ if yuleBirthTime u (fω a) ≤ ENNReal.ofReal (max (ft a) 0) then
          Metric.infEDist (fy a) ((fun τ : ℝ ↦ yuleBirthPos 0 u (fω a) +
            τ • ((fω a u).2 : EuclideanSpace ℝ (Fin D))) '' Icc 0 (yuleSegLen (ft a) u (fω a)))
        else ⊤ by ext a; simp only [yuleNodeSeg_def]; split_ifs <;> simp]
    exact Measurable.ite (measurableSet_le ((measurable_yuleBirthTime u).comp hfω)
      (ENNReal.continuous_ofReal.measurable.comp (hft.max measurable_const)))
      hm_ray measurable_const
  rw [show (fun a : α ↦ Metric.infDist (fy a) (yuleTreeSet 0 (ft a) (fω a))) =
      fun a ↦ (min (edist (fy a) 0)
        (⨅ u : List Bool, Metric.infEDist (fy a) (yuleNodeSeg 0 (ft a) u (fω a)))).toReal by
    ext a; rw [Metric.infDist, yuleTreeSet_def, Metric.infEDist_union, Metric.infEDist_singleton,
      Metric.infEDist_iUnion]]
  exact ENNReal.measurable_toReal.comp
    ((continuous_edist.measurable.comp (hfy.prodMk measurable_const)).min (Measurable.iInf hm_node))

private lemma measurable_yuleAvoidProbRadial (D : ℕ) [NeZero D] (lam r : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ yuleAvoidProbRadial D lam r q.1 q.2) := by
  simp only [yuleAvoidProbRadial_def, NeZero.pos D, ↓reduceDIte]
  let S : Set ((ℝ × ℝ) × YuleSampleSpace D) :=
    {z | r < Metric.infDist (EuclideanSpace.single ⟨0, NeZero.pos D⟩ z.1.2)
      (yuleTreeSet 0 z.1.1 z.2)}
  have hm_single : Measurable (fun z : (ℝ × ℝ) × YuleSampleSpace D ↦
      (EuclideanSpace.single ⟨0, NeZero.pos D⟩ z.1.2 : EuclideanSpace ℝ (Fin D))) := by
    rw [show (fun z : (ℝ × ℝ) × YuleSampleSpace D ↦
        (EuclideanSpace.single ⟨0, NeZero.pos D⟩ z.1.2 : EuclideanSpace ℝ (Fin D))) =
        fun z ↦ z.1.2 •
          (EuclideanSpace.single ⟨0, NeZero.pos D⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin D)) by
      ext z j; simp]
    exact (measurable_snd.comp measurable_fst).smul measurable_const
  have hS : MeasurableSet S := measurableSet_lt
    (measurable_const : Measurable fun _ : (ℝ × ℝ) × YuleSampleSpace D ↦ r)
    (measurable_infDist_yuleTreeSet_comp D hm_single (measurable_fst.comp measurable_fst)
      measurable_snd)
  rw [show (fun q : ℝ × ℝ ↦
      yuleAvoidProb D lam r q.1 (EuclideanSpace.single ⟨0, NeZero.pos D⟩ q.2)) =
      fun q : ℝ × ℝ ↦ ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) (q, ω) ∂(yuleMeasure D lam) by
    ext q; rw [yuleAvoidProb_def]
    exact (integral_indicator_one (μ := yuleMeasure D lam)
      (hS.preimage (measurable_prodMk_left (x := q)))).symm]
  exact (stronglyMeasurable_const.indicator hS).integral_prod_right'.measurable

private lemma measurableSet_lt_infDist_ray {α : Type*} [MeasurableSpace α] {D : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin D)) {u : α → EuclideanSpace ℝ (Fin D)} (hu : Measurable u)
    {L : α → ℝ} (hL : Measurable L) (r : ℝ) :
    MeasurableSet {a : α | r < Metric.infDist x₀
      ((fun τ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin D)) + τ • u a) '' Icc 0 (L a))} := by
  have hm_nonneg : Measurable (fun a : α ↦
      (⨅ p : ℕ × ℕ, if p.1 ≤ p.2 + 1 then
        edist x₀ ((0 : EuclideanSpace ℝ (Fin D)) +
          (((p.1 : ℝ) / ((p.2 + 1 : ℕ) : ℝ)) * L a) • u a) else ⊤).toReal) := by
    refine ENNReal.measurable_toReal.comp (Measurable.iInf fun p ↦ ?_)
    by_cases hkm : p.1 ≤ p.2 + 1
    · simp only [hkm, ↓reduceIte]
      exact continuous_edist.measurable.comp
        ((measurable_const : Measurable fun _ : α ↦ x₀).prodMk
          ((measurable_const : Measurable fun _ : α ↦ (0 : EuclideanSpace ℝ (Fin D))).add
            ((measurable_const.mul hL).smul hu)))
    · simp [hkm]
  have hm_fn : Measurable (fun a : α ↦ Metric.infDist x₀
      ((fun τ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin D)) + τ • u a) '' Icc 0 (L a))) := by
    rw [show (fun a : α ↦ Metric.infDist x₀
        ((fun τ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin D)) + τ • u a) '' Icc 0 (L a))) =
        fun a ↦ if 0 ≤ L a then
          (⨅ p : ℕ × ℕ, if p.1 ≤ p.2 + 1 then
            edist x₀ ((0 : EuclideanSpace ℝ (Fin D)) +
              (((p.1 : ℝ) / ((p.2 + 1 : ℕ) : ℝ)) * L a) • u a) else ⊤).toReal
        else 0 by
      ext a; by_cases ha : 0 ≤ L a
      · rw [ite_eq_left ha, Metric.infDist, infEDist_segment_eq_iInf _ (by fun_prop) ha]
      · rw [ite_eq_right ha, Icc_eq_empty_of_lt (not_le.mp ha), image_empty, Metric.infDist_empty]]
    exact Measurable.ite (measurableSet_le measurable_const hL) hm_nonneg measurable_const
  exact measurableSet_lt measurable_const hm_fn

private lemma measurable_infDist_segment_len {D : ℕ} (x₀ u : EuclideanSpace ℝ (Fin D)) (r : ℝ) :
    MeasurableSet {s : ℝ | r < Metric.infDist x₀
      ((fun τ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin D)) + τ • u) '' Icc 0 s)} :=
  measurableSet_lt_infDist_ray x₀ measurable_const measurable_id r

private lemma measurable_infDist_planarRay (d r : ℝ) :
    MeasurableSet {q : ℝ × ℝ | r < Metric.infDist (planarBasePt d) (planarRay q.2 q.1)} := by
  have hm_dir : Measurable planarDir :=
    (by simp_rw [coe_planarDir]; fun_prop :
      Measurable fun θ : ℝ ↦ (planarDir θ : EuclideanSpace ℝ (Fin 2))).subtype_mk
  exact measurableSet_lt_infDist_ray (planarBasePt d)
    (measurable_subtype_coe.comp (hm_dir.comp measurable_fst)) measurable_snd r

private lemma yuleAvoidProb_two_noBranch_part {lam r t d : ℝ} (hlam : 0 < lam) (hr : 0 ≤ r)
    (hrd : r < d) (ht : d - r ≤ t) :
    (yuleMeasure 2 lam).real
        {ω : YuleSampleSpace 2 |
          r < Metric.infDist (planarBasePt d) (yuleTreeSet 0 t ω) ∧ ENNReal.ofReal t < (ω []).1} =
      Real.exp (-lam * t) * planarNoBranchAvoidProb r t d := by
  have hd : 0 < d := lt_of_le_of_lt hr hrd
  have ht0 : 0 ≤ t := by linarith
  let B : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {u | r < Metric.infDist (planarBasePt d)
      ((fun s : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2)) + s • (u : EuclideanSpace ℝ (Fin 2))) ''
        Icc 0 t)}
  have hB_meas : MeasurableSet B :=
    measurableSet_lt_infDist_ray (planarBasePt d) measurable_subtype_coe measurable_const r
  have hpre_eq : ∀ μ_lam : ℝ,
      {ω : YuleSampleSpace 2 |
        r < Metric.infDist (planarBasePt d) (yuleTreeSet 0 t ω) ∧ ENNReal.ofReal t < (ω []).1} =
      (fun ω : YuleSampleSpace 2 ↦ ω []) ⁻¹' (Ioi (ENNReal.ofReal t) ×ˢ B) := by
    intro _; ext ω; simp only [B, mem_preimage, mem_prod, mem_Ioi, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hE, hw⟩ ↦ ⟨hw, by rwa [← yuleTreeSet_of_lt_root_wait 0 ht0 hw]⟩,
      fun ⟨hw, hB⟩ ↦ ⟨by rwa [yuleTreeSet_of_lt_root_wait 0 ht0 hw], hw⟩⟩
  have h0_eq : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real B =
      planarNoBranchAvoidProb r t d := by
    have heq0 := yuleMeasure_zero_eq_of_wait_gt (D := 2) ht0
      (E := {ω : YuleSampleSpace 2 | r < Metric.infDist (planarBasePt d) (yuleTreeSet 0 t ω)})
      (F := {ω : YuleSampleSpace 2 |
        r < Metric.infDist (planarBasePt d) (yuleTreeSet 0 t ω) ∧ ENNReal.ofReal t < (ω []).1})
      fun ω hw ↦ by simp [hw]
    rw [← yuleAvoidProb_two_zero_eq (norm_planarBasePt hd.le) hr hrd ht, yuleAvoidProb_def,
      Measure.real, Measure.real, heq0, hpre_eq 0,
      (measurePreserving_eval_yuleMeasure 2 0 []).measure_preimage
        (measurableSet_Ioi.prod hB_meas).nullMeasurableSet,
      Measure.prod_prod, expWaitingMeasure_Ioi_ofReal le_rfl ht0]; simp
  rw [hpre_eq lam, measureReal_def,
    (measurePreserving_eval_yuleMeasure 2 lam []).measure_preimage
      (measurableSet_Ioi.prod hB_meas).nullMeasurableSet,
    Measure.prod_prod, expWaitingMeasure_Ioi_ofReal hlam.le ht0,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), ← measureReal_def, h0_eq]

private lemma lt_infDist_union_iff {E : Type*} [PseudoMetricSpace E] {x : E} {r : ℝ}
    {A B : Set E} (hA : A.Nonempty) (hB : B.Nonempty) :
    r < Metric.infDist x (A ∪ B) ↔ r < Metric.infDist x A ∧ r < Metric.infDist x B := by
  rw [Metric.infDist, Metric.infEDist_union,
    ENNReal.toReal_min (Metric.infEDist_ne_top hA) (Metric.infEDist_ne_top hB),
    lt_min_iff, ← Metric.infDist, ← Metric.infDist]

private lemma infDist_yuleTreeSet_gt_of_root_wait_le {D : ℕ} (x₀ : EuclideanSpace ℝ (Fin D))
    {r t : ℝ} (ht : 0 ≤ t) {ω : YuleSampleSpace D} (hw : (ω []).1 ≤ ENNReal.ofReal t) :
    r < Metric.infDist x₀ (yuleTreeSet 0 t ω) ↔
      (r < Metric.infDist x₀ ((fun τ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin D)) +
        τ • ((ω []).2 : EuclideanSpace ℝ (Fin D))) '' Icc 0 ((ω []).1).toReal)) ∧
      (r < Metric.infDist (x₀ - ((ω []).1).toReal • ((ω []).2 : EuclideanSpace ℝ (Fin D)))
        (yuleTreeSet 0 (t - ((ω []).1).toReal) (yuleShift [false] ω))) ∧
      (r < Metric.infDist (x₀ - ((ω []).1).toReal • ((ω []).2 : EuclideanSpace ℝ (Fin D)))
        (yuleTreeSet 0 (t - ((ω []).1).toReal) (yuleShift [true] ω))) := by
  rw [yuleTreeSet_of_root_wait_le 0 ht hw]
  have hne1 : ((fun τ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin D)) +
      τ • ((ω []).2 : EuclideanSpace ℝ (Fin D))) '' Icc 0 ((ω []).1).toReal).Nonempty :=
    ⟨0, ⟨0, ⟨le_rfl, ENNReal.toReal_nonneg⟩, by simp⟩⟩
  have hne2 : (yuleTreeSet ((0 : EuclideanSpace ℝ (Fin D)) +
      ((ω []).1).toReal • ((ω []).2 : EuclideanSpace ℝ (Fin D)))
      (t - ((ω []).1).toReal) (yuleShift [false] ω)).Nonempty :=
    ⟨_, mem_yuleTreeSet_self _ _ _⟩
  have hne3 : (yuleTreeSet ((0 : EuclideanSpace ℝ (Fin D)) +
      ((ω []).1).toReal • ((ω []).2 : EuclideanSpace ℝ (Fin D)))
      (t - ((ω []).1).toReal) (yuleShift [true] ω)).Nonempty :=
    ⟨_, mem_yuleTreeSet_self _ _ _⟩
  rw [lt_infDist_union_iff (hne1.mono subset_union_left) hne3,
    lt_infDist_union_iff hne1 hne2, and_assoc]
  have htrans : ∀ ω' : YuleSampleSpace D,
      Metric.infDist x₀ (yuleTreeSet ((0 : EuclideanSpace ℝ (Fin D)) +
        ((ω []).1).toReal • ((ω []).2 : EuclideanSpace ℝ (Fin D)))
        (t - ((ω []).1).toReal) ω') =
      Metric.infDist (x₀ - ((ω []).1).toReal • ((ω []).2 : EuclideanSpace ℝ (Fin D)))
        (yuleTreeSet 0 (t - ((ω []).1).toReal) ω') := fun ω' ↦ by
    let v := ((ω []).1).toReal • ((ω []).2 : EuclideanSpace ℝ (Fin D))
    rw [zero_add, yuleTreeSet_eq_translate,
      ← infDist_image_isometry (isometry_add_left v) (x₀ - v), add_sub_cancel]
  rw [htrans (yuleShift [false] ω), htrans (yuleShift [true] ω)]

private def planarBranchSliceFn (lam r t d : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (s : ℝ) : ℝ :=
  (if r < Metric.infDist (planarBasePt d) ((fun τ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2)) +
    τ • (u : EuclideanSpace ℝ (Fin 2))) '' Icc 0 s) then (1 : ℝ) else 0) *
    (yuleAvoidProbRadial 2 lam r (t - s)
      ‖planarBasePt d - s • (u : EuclideanSpace ℝ (Fin 2))‖) ^ 2

private lemma measurable_planarBranchSliceFn (lam r t d : ℝ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Measurable (planarBranchSliceFn lam r t d u) :=
  (measurable_const.ite (measurable_infDist_segment_len (planarBasePt d) u r) measurable_const).mul
    (((measurable_yuleAvoidProbRadial 2 lam r).comp
      ((measurable_const.sub measurable_id).prodMk
        (continuous_norm.measurable.comp
          ((measurable_const : Measurable fun _ : ℝ ↦ planarBasePt d).sub
            (measurable_id.smul (measurable_const : Measurable fun _ : ℝ ↦
              (u : EuclideanSpace ℝ (Fin 2)))))))).pow_const 2)

private def planarBranchRootFn (lam r t d : ℝ)
    (p : ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℝ :=
  (if p.1 ≤ ENNReal.ofReal t then (1 : ℝ) else 0) *
    planarBranchSliceFn lam r t d p.2 p.1.toReal

private lemma measurable_planarBranchRootFn (lam r t d : ℝ) :
    Measurable (planarBranchRootFn lam r t d) := by
  let RootSpace := ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hseg : MeasurableSet {p : RootSpace | r < Metric.infDist (planarBasePt d)
      ((fun τ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2)) +
        τ • (p.2 : EuclideanSpace ℝ (Fin 2))) '' Icc 0 p.1.toReal)} :=
    measurableSet_lt_infDist_ray (planarBasePt d)
      (measurable_subtype_coe.comp measurable_snd)
      (ENNReal.measurable_toReal.comp measurable_fst) r
  have hle_t : MeasurableSet {p : RootSpace | p.1 ≤ ENNReal.ofReal t} :=
    measurableSet_le measurable_fst
      (measurable_const : Measurable fun _ : RootSpace ↦ ENNReal.ofReal t)
  exact (measurable_const.ite hle_t measurable_const).mul
    ((measurable_const.ite hseg measurable_const).mul
      (((measurable_yuleAvoidProbRadial 2 lam r).comp
        (((measurable_const : Measurable fun _ : RootSpace ↦ t).sub
          (ENNReal.measurable_toReal.comp measurable_fst)).prodMk
          (continuous_norm.measurable.comp
            ((measurable_const : Measurable fun _ : RootSpace ↦ planarBasePt d).sub
              ((ENNReal.measurable_toReal.comp measurable_fst).smul
                (measurable_subtype_coe.comp measurable_snd)))))).pow_const 2))

private lemma integral_planarBranchRootFn_expWaitingMeasure {lam r t d : ℝ}
    (hlam : 0 < lam) (ht0 : 0 ≤ t) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∫ w, planarBranchRootFn lam r t d (w, u) ∂(expWaitingMeasure lam) =
      lam * ∫ s in Ioc 0 t, Real.exp (-lam * s) * planarBranchSliceFn lam r t d u s := by
  have hsupp : (fun w : ℝ≥0∞ ↦ planarBranchRootFn lam r t d (w, u)) =
      (Iic (ENNReal.ofReal t)).indicator
        (fun w : ℝ≥0∞ ↦ planarBranchSliceFn lam r t d u w.toReal) := by
    ext w; by_cases hw : w ≤ ENNReal.ofReal t <;> simp [planarBranchRootFn, hw]
  rw [hsupp, integral_indicator measurableSet_Iic,
    setIntegral_Iic_expWaitingMeasure hlam.le ht0 (measurable_planarBranchSliceFn lam r t d u),
    intervalIntegral.integral_of_le ht0, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_; ring

private def planarChildAvoidSet (r t d : ℝ)
    (p : ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : Set (YuleSampleSpace 2) :=
  {ω' | r < Metric.infDist (planarBasePt d - p.1.toReal • (p.2 : EuclideanSpace ℝ (Fin 2)))
    (yuleTreeSet 0 (t - p.1.toReal) ω')}

private lemma measurableSet_planarChildAvoidSet_prod (r t d : ℝ) :
    MeasurableSet {q : (ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ×
      YuleSampleSpace 2 | q.2 ∈ planarChildAvoidSet r t d q.1} :=
  measurableSet_lt measurable_const
    (measurable_infDist_yuleTreeSet_comp 2
      (measurable_const.sub
        ((ENNReal.measurable_toReal.comp (measurable_fst.comp measurable_fst)).smul
          (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst))))
      (measurable_const.sub (ENNReal.measurable_toReal.comp (measurable_fst.comp measurable_fst)))
      measurable_snd)

private lemma yuleAvoidProb_two_branch_part {lam r t d : ℝ} (hlam : 0 < lam) (ht0 : 0 ≤ t) :
    (yuleMeasure 2 lam).real
        {ω : YuleSampleSpace 2 |
          r < Metric.infDist (planarBasePt d) (yuleTreeSet 0 t ω) ∧ (ω []).1 ≤ ENNReal.ofReal t} =
      (lam / (2 * Real.pi)) *
        ∫ α in (-Real.arcsin (r / d))..(2 * Real.pi - Real.arcsin (r / d)),
          ∫ s in Ioc 0 t,
            (if r < Metric.infDist (planarBasePt d) (planarRay s α) then (1 : ℝ) else 0) *
              (Real.exp (-lam * s) *
                (yuleAvoidProbRadial 2 lam r (t - s)
                  (Real.sqrt (d ^ 2 + s ^ 2 - 2 * d * s * Real.cos α))) ^ 2) := by
  let RootSpace := ℝ≥0∞ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let P_root : RootSpace → Prop := fun p ↦
    p.1 ≤ ENNReal.ofReal t ∧
      r < Metric.infDist (planarBasePt d) ((fun τ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2)) +
        τ • (p.2 : EuclideanSpace ℝ (Fin 2))) '' Icc 0 p.1.toReal)
  let S : Set (RootSpace × (YuleSampleSpace 2 × YuleSampleSpace 2)) :=
    {z | P_root z.1 ∧ z.2.1 ∈ planarChildAvoidSet r t d z.1 ∧
      z.2.2 ∈ planarChildAvoidSet r t d z.1}
  have hP_child := measurableSet_planarChildAvoidSet_prod r t d
  let Φ : YuleSampleSpace 2 → RootSpace × (YuleSampleSpace 2 × YuleSampleSpace 2) :=
    fun ω ↦ (ω [], (yuleShift [false] ω, yuleShift [true] ω))
  have hΦ_mp : MeasurePreserving Φ (yuleMeasure 2 lam)
      (((expWaitingMeasure lam).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))).prod
        ((yuleMeasure 2 lam).prod (yuleMeasure 2 lam))) :=
    ⟨(measurable_pi_apply []).prodMk
      ((measurable_yuleShift [false]).prodMk (measurable_yuleShift [true])),
      yuleMeasure_map_root_children 2 lam⟩
  have hΦ_pre : Φ ⁻¹' S = {ω : YuleSampleSpace 2 |
      r < Metric.infDist (planarBasePt d) (yuleTreeSet 0 t ω) ∧ (ω []).1 ≤ ENNReal.ofReal t} := by
    ext ω; simp only [Φ, S, P_root, planarChildAvoidSet, mem_preimage, Set.mem_ofPred_eq]
    by_cases hw : (ω []).1 ≤ ENNReal.ofReal t
    · simp only [hw, true_and, and_true,
        infDist_yuleTreeSet_gt_of_root_wait_le (planarBasePt d) ht0 hw]
    · simp [hw]
  have hS : MeasurableSet S := by
    have hP_root : MeasurableSet {p : RootSpace | P_root p} :=
      (measurableSet_le measurable_fst
        (measurable_const : Measurable fun _ : RootSpace ↦ ENNReal.ofReal t)).inter
        (measurableSet_lt_infDist_ray (planarBasePt d) (measurable_subtype_coe.comp measurable_snd)
          (ENNReal.measurable_toReal.comp measurable_fst) r)
    exact (hP_root.preimage measurable_fst).inter
      ((hP_child.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
        (hP_child.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  have hG_meas := measurable_planarBranchRootFn lam r t d
  have hG_int : Integrable (planarBranchRootFn lam r t d) ((expWaitingMeasure lam).prod
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))) := by
    refine Integrable.of_bound hG_meas.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ ?_)
    have hnn := yuleAvoidProbRadial_nonneg 2 lam r (t - p.1.toReal)
      ‖planarBasePt d - p.1.toReal • (p.2 : EuclideanSpace ℝ (Fin 2))‖
    have hle := yuleAvoidProbRadial_le_one 2 lam r (t - p.1.toReal)
      ‖planarBasePt d - p.1.toReal • (p.2 : EuclideanSpace ℝ (Fin 2))‖
    dsimp only [planarBranchRootFn, planarBranchSliceFn]
    split_ifs <;>
      simp only [zero_mul, one_mul, norm_zero, zero_le_one, Real.norm_of_nonneg (sq_nonneg _)];
      nlinarith
  have hE₂_eq_G : (yuleMeasure 2 lam).real
      {ω : YuleSampleSpace 2 |
        r < Metric.infDist (planarBasePt d) (yuleTreeSet 0 t ω) ∧ (ω []).1 ≤ ENNReal.ofReal t} =
      ∫ p, planarBranchRootFn lam r t d p ∂((expWaitingMeasure lam).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))) := by
    rw [← hΦ_pre, measureReal_def, hΦ_mp.measure_preimage hS.nullMeasurableSet,
      ← measureReal_def, ← integral_indicator_one hS]
    have hint_S : Integrable (fun z ↦ S.indicator (fun _ ↦ (1 : ℝ)) z)
        (((expWaitingMeasure lam).prod
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))).prod
          ((yuleMeasure 2 lam).prod (yuleMeasure 2 lam))) :=
      Integrable.of_bound (stronglyMeasurable_const.indicator hS).aestronglyMeasurable 1
        (ae_of_all _ fun z ↦ by by_cases hz : z ∈ S <;> simp [hz])
    rw [show (S.indicator (1 : RootSpace × (YuleSampleSpace 2 × YuleSampleSpace 2) → ℝ)) =
        fun z ↦ S.indicator (fun _ ↦ (1 : ℝ)) z from rfl, integral_prod _ hint_S]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have hAp : MeasurableSet (planarChildAvoidSet r t d p) :=
      measurableSet_lt measurable_const (measurable_infDist_yuleTreeSet 0 _ _)
    have hslice : (fun q : YuleSampleSpace 2 × YuleSampleSpace 2 ↦
        S.indicator (fun _ ↦ (1 : ℝ)) (p, q)) =
        fun q ↦ (if P_root p then (1 : ℝ) else 0) *
          (planarChildAvoidSet r t d p ×ˢ planarChildAvoidSet r t d p).indicator 1 q := by
      ext q; by_cases hp : P_root p
      · by_cases hq : q ∈ planarChildAvoidSet r t d p ×ˢ planarChildAvoidSet r t d p
        · have hmem : (p, q) ∈ S := ⟨hp, hq.1, hq.2⟩; simp [hmem, hq, hp]
        · have hnot : (p, q) ∉ S := fun ⟨_, h1, h2⟩ ↦ hq ⟨h1, h2⟩; simp [hnot, hq]
      · have hnot : (p, q) ∉ S := fun ⟨h, _⟩ ↦ hp h; simp [hp, hnot]
    dsimp only; rw [hslice, integral_const_mul, integral_indicator_one (hAp.prod hAp),
      Measure.real, Measure.prod_prod, ENNReal.toReal_mul, ← sq, ← measureReal_def]
    dsimp only [planarBranchRootFn, planarBranchSliceFn, P_root, planarChildAvoidSet]
    by_cases hw : p.1 ≤ ENNReal.ofReal t
    · simp only [hw, true_and, ↓reduceIte, one_mul, sq, ← yuleAvoidProb_def,
        yuleAvoidProb_eq_radial 2 lam r (t - p.1.toReal) rfl]
    · simp [hw]
  rw [hE₂_eq_G, integral_prod_symm _ hG_int]
  simp_rw [integral_planarBranchRootFn_expWaitingMeasure hlam ht0]; rw [integral_const_mul]
  have hm_outer : Measurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      ∫ s in Ioc 0 t, Real.exp (-lam * s) * planarBranchSliceFn lam r t d u s) := by
    have hm_mul : Measurable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        lam * ∫ s in Ioc 0 t, Real.exp (-lam * s) * planarBranchSliceFn lam r t d u s) := by
      simpa only [integral_planarBranchRootFn_expWaitingMeasure hlam ht0] using
        (hG_meas.stronglyMeasurable.integral_prod_left' (μ := expWaitingMeasure lam)).measurable
    simpa [inv_mul_cancel_left₀ hlam.ne'] using hm_mul.const_mul lam⁻¹
  rw [integral_uniformSphere_two hm_outer (-Real.arcsin (r / d)),
    show -Real.arcsin (r / d) + 2 * Real.pi = 2 * Real.pi - Real.arcsin (r / d) by ring,
    ← mul_assoc, div_eq_mul_inv]
  congr 1; refine intervalIntegral.integral_congr fun α _ ↦
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  simp only [planarBranchSliceFn, planarRay, norm_planarBasePt_sub_smul_planarDir]
  exact mul_left_comm _ _ _

/-- Planar ($D = 2$) renewal functional equation (`\eqref{eq:connection_equation}`, lines 456–459):
for $\lambda > 0$, $\|x\| = d > r \ge 0$, and $t \ge d - r$, expresses $q_r^\lambda(t, x)$ in terms
of $f_r^\lambda(t, d)$ and the two angular integrals over $(-\alpha_0, \alpha_0)$ (with upper radial
limit $\min(t, s_0(\alpha))$) and $(\alpha_0, 2\pi - \alpha_0)$ (with upper radial limit $t$). -/
theorem yuleAvoidProb_two_functional_eq {lam r t d : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hlam : 0 < lam) (hx : ‖x‖ = d) (hr : 0 ≤ r) (hrd : r < d) (ht : d - r ≤ t) :
    yuleAvoidProb 2 lam r t x =
      Real.exp (-lam * t) * planarNoBranchAvoidProb r t d +
        (lam / (2 * Real.pi)) *
          (∫ α in (-Real.arcsin (r / d))..(Real.arcsin (r / d)),
            ∫ s in (0 : ℝ)..(min t (d * Real.cos α - Real.sqrt (r ^ 2 - d ^ 2 * Real.sin α ^ 2))),
              Real.exp (-lam * s) *
                (yuleAvoidProbRadial 2 lam r (t - s)
                  (Real.sqrt (d ^ 2 + s ^ 2 - 2 * d * s * Real.cos α))) ^ 2) +
        (lam / (2 * Real.pi)) *
          (∫ α in (Real.arcsin (r / d))..(2 * Real.pi - Real.arcsin (r / d)),
            ∫ s in (0 : ℝ)..t,
              Real.exp (-lam * s) *
                (yuleAvoidProbRadial 2 lam r (t - s)
                  (Real.sqrt (d ^ 2 + s ^ 2 - 2 * d * s * Real.cos α))) ^ 2) := by
  have hd : 0 < d := lt_of_le_of_lt hr hrd
  have ht0 : 0 ≤ t := by linarith
  rw [yuleAvoidProb_eq_of_norm_eq 2 lam r t (hx.trans (norm_planarBasePt hd.le).symm)]
  let x₀ := planarBasePt d
  let E₁ := {ω : YuleSampleSpace 2 |
    r < Metric.infDist x₀ (yuleTreeSet 0 t ω) ∧ ENNReal.ofReal t < (ω []).1}
  let E₂ := {ω : YuleSampleSpace 2 |
    r < Metric.infDist x₀ (yuleTreeSet 0 t ω) ∧ (ω []).1 ≤ ENNReal.ofReal t}
  have hE₂_meas : MeasurableSet E₂ :=
    (measurableSet_lt measurable_const (measurable_infDist_yuleTreeSet 0 x₀ t)).inter
      (measurableSet_le (measurable_fst.comp (measurable_pi_apply [])) measurable_const)
  have hsplit : yuleAvoidProb 2 lam r t x₀ =
      (yuleMeasure 2 lam).real E₁ + (yuleMeasure 2 lam).real E₂ := by
    have hunion :
        {ω : YuleSampleSpace 2 | r < Metric.infDist x₀ (yuleTreeSet 0 t ω)} = E₁ ∪ E₂ := by
      ext ω; simp only [E₁, E₂, mem_union, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ (lt_or_ge (ENNReal.ofReal t) (ω []).1).imp (And.intro h) (And.intro h),
        fun h ↦ h.elim And.left And.left⟩
    have hdisj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.2 h1.2
    rw [yuleAvoidProb_def, hunion, measureReal_def, measure_union hdisj hE₂_meas,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
      ← measureReal_def]
  let F_rad : ℝ → ℝ → ℝ := fun α s ↦ Real.exp (-lam * s) *
    (yuleAvoidProbRadial 2 lam r (t - s) (Real.sqrt (d ^ 2 + s ^ 2 - 2 * d * s * Real.cos α))) ^ 2
  have hF_meas : Measurable (fun q : ℝ × ℝ ↦ F_rad q.1 q.2) :=
    ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)).mul
      (((measurable_yuleAvoidProbRadial 2 lam r).comp
        ((measurable_const.sub measurable_snd).prodMk
          (Real.continuous_sqrt.measurable.comp (by fun_prop)))).pow_const 2))
  have hF_bound : ∀ (α : ℝ) {s : ℝ}, 0 ≤ s → ‖F_rad α s‖ ≤ 1 := by
    intro α s hs; rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
    exact (mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith))
      (pow_le_pow_left₀ (yuleAvoidProbRadial_nonneg _ _ _ _ _)
        (yuleAvoidProbRadial_le_one _ _ _ _ _) 2) (sq_nonneg _) zero_le_one).trans_eq (by norm_num)
  obtain ⟨hα0_nn, _, _, _⟩ := arcsin_div_bounds hr hrd
  set α₀ := Real.arcsin (r / d)
  have hint_all : IntervalIntegrable
      (fun α ↦ ∫ s in Ioc 0 t,
        (if r < Metric.infDist x₀ (planarRay s α) then (1 : ℝ) else 0) * F_rad α s)
      volume (-α₀) (2 * Real.pi - α₀) := by
    refine IntervalIntegrable.mono_fun' (g := fun _ ↦ t) intervalIntegrable_const
      (((measurable_const.ite (measurable_infDist_planarRay d r) measurable_const).mul
        hF_meas).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
      (ae_of_all _ fun α ↦ ?_)
    dsimp only; rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun s _ ↦
      mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)))]
    calc ∫ s in Ioc 0 t, (if r < Metric.infDist x₀ (planarRay s α) then (1 : ℝ) else 0) * F_rad α s
        ≤ ∫ _ in Ioc 0 t, (1 : ℝ) := by
          refine setIntegral_mono_on ?_ (integrableOn_const (by simp))
            measurableSet_Ioc fun s hs ↦ ?_
          · refine Integrable.of_bound
              (((measurable_const.ite ((measurable_infDist_planarRay d r).preimage
                measurable_prodMk_left) measurable_const).mul
                (hF_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
              1 (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_)
            by_cases h1 : r < Metric.infDist x₀ (planarRay s α)
            · simp only [h1, ↓reduceIte, one_mul]; exact hF_bound α hs.1.le
            · simp [h1]
          · by_cases h1 : r < Metric.infDist x₀ (planarRay s α)
            · simp only [h1, ↓reduceIte, one_mul]; exact le_of_abs_le (hF_bound α hs.1.le)
            · simp [h1]
      _ = t := by simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal ht0]
  have hα0_in : α₀ ∈ Set.uIcc (-α₀) (2 * Real.pi - α₀) := by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
    exact ⟨by linarith [hα0_nn], by linarith [Real.pi_pos, hα0_nn]⟩
  have hint1 := hint_all.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hα0_in)
  have hint2 := hint_all.mono_set (Set.uIcc_subset_uIcc hα0_in Set.right_mem_uIcc)
  have hI1 :
      (∫ α in (-α₀)..α₀, ∫ s in Ioc 0 t,
        (if r < Metric.infDist x₀ (planarRay s α) then (1 : ℝ) else 0) * F_rad α s) =
      ∫ α in (-α₀)..α₀,
        ∫ s in (0 : ℝ)..(min t (d * Real.cos α - Real.sqrt (r ^ 2 - d ^ 2 * Real.sin α ^ 2))),
          F_rad α s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr ((Set.toFinite ({-α₀, α₀} : Set ℝ)).measure_zero volume)]
      with α hα_not hα_mem
    rw [uIoc_of_le (by linarith [hα0_nn])] at hα_mem
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hα_not
    have hα_ioo : α ∈ Ioo (-α₀) α₀ := ⟨hα_mem.1, lt_of_le_of_ne hα_mem.2 hα_not.2⟩
    obtain ⟨_, hs₀_pos, _, _⟩ := planarRay_root_bounds hr hrd hα_ioo
    rw [intervalIntegral.integral_of_le (le_min ht0 hs₀_pos.le),
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr
        (measure_singleton (d * Real.cos α - Real.sqrt (r ^ 2 - d ^ 2 * Real.sin α ^ 2)))]
      with s hs_ne
    dsimp only [x₀]
    by_cases hs1 : s ∈ Ioc 0 t <;>
      by_cases hs2 : s ∈ Ioc 0 (min t (d * Real.cos α - Real.sqrt (r ^ 2 - d ^ 2 * Real.sin α ^ 2)))
    · have hiff := lt_infDist_planarRay_of_mem_Ioo_abs hr hrd hs1.1.le hα_ioo
      simp [hs1, hs2, hiff.mpr (lt_of_le_of_ne (hs2.2.trans (min_le_right t _)) hs_ne)]
    · simp only [mem_Ioc, not_and_or, not_le] at hs1 hs2
      rcases hs2 with hle0 | hgt; · linarith [hs1.1]
      rw [min_lt_iff] at hgt
      rcases hgt with h | h; · linarith [hs1.2]
      have hiff := lt_infDist_planarRay_of_mem_Ioo_abs hr hrd hs1.1.le hα_ioo
      have hnot : ¬(r < Metric.infDist (planarBasePt d) (planarRay s α)) :=
        mt hiff.mp (not_lt.mpr h.le)
      simp [mem_Ioc, hs1.1, hs1.2, not_le.mpr h, hnot]
    · simp only [mem_Ioc, not_and_or, not_le] at hs1 hs2
      rcases hs1 with hle0 | hgt <;> linarith [hs2.1, hs2.2.trans (min_le_left t _)]
    · simp [hs1, hs2]
  have hI2 :
      (∫ α in α₀..(2 * Real.pi - α₀), ∫ s in Ioc 0 t,
        (if r < Metric.infDist x₀ (planarRay s α) then (1 : ℝ) else 0) * F_rad α s) =
      ∫ α in α₀..(2 * Real.pi - α₀), ∫ s in (0 : ℝ)..t, F_rad α s := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr
        ((Set.toFinite ({α₀, 2 * Real.pi - α₀} : Set ℝ)).measure_zero volume)]
      with α hα_not hα_mem
    rw [uIoc_of_le (by linarith [Real.pi_pos])] at hα_mem
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hα_not
    have hα_ioo : α ∈ Ioo α₀ (2 * Real.pi - α₀) := ⟨hα_mem.1, lt_of_le_of_ne hα_mem.2 hα_not.2⟩
    rw [intervalIntegral.integral_of_le ht0]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    dsimp only [x₀]; simp [lt_infDist_planarRay_of_mem_Ioo_outer hr hrd hs.1.le hα_ioo]
  rw [hsplit, yuleAvoidProb_two_noBranch_part hlam hr hrd ht,
    yuleAvoidProb_two_branch_part hlam ht0,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hI1, hI2, mul_add]
  dsimp only [α₀, F_rad]; rw [← add_assoc (G := ℝ)]

/-- Special case of `yuleAvoidProb_two_functional_eq` when $t \ge \sqrt{d^2 - r^2}$, where
$\min(t, s_0(\alpha)) = s_0(\alpha)$ (`\eqref{eq:connection_equation}`). -/
theorem yuleAvoidProb_two_functional_eq_of_sqrt_sub_sq_le {lam r t d : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hlam : 0 < lam) (hx : ‖x‖ = d) (hr : 0 ≤ r) (hrd : r < d)
    (ht : Real.sqrt (d ^ 2 - r ^ 2) ≤ t) :
    yuleAvoidProb 2 lam r t x =
      Real.exp (-lam * t) * planarNoBranchAvoidProb r t d +
        (lam / (2 * Real.pi)) * (∫ α in (-Real.arcsin (r / d))..(Real.arcsin (r / d)),
          ∫ s in (0 : ℝ)..(d * Real.cos α - Real.sqrt (r ^ 2 - d ^ 2 * Real.sin α ^ 2)),
            Real.exp (-lam * s) * (yuleAvoidProbRadial 2 lam r (t - s)
              (Real.sqrt (d ^ 2 + s ^ 2 - 2 * d * s * Real.cos α))) ^ 2) +
        (lam / (2 * Real.pi)) * (∫ α in (Real.arcsin (r / d))..(2 * Real.pi - Real.arcsin (r / d)),
          ∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * (yuleAvoidProbRadial 2 lam r (t - s)
            (Real.sqrt (d ^ 2 + s ^ 2 - 2 * d * s * Real.cos α))) ^ 2) := by
  have hle_dr : d - r ≤ t :=
    (Real.le_sqrt_of_sq_le (by nlinarith : (d - r) ^ 2 ≤ d ^ 2 - r ^ 2)).trans ht
  rw [yuleAvoidProb_two_functional_eq hlam hx hr hrd hle_dr]; congr 3
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr
      ((Set.toFinite ({-Real.arcsin (r / d), Real.arcsin (r / d)} : Set ℝ)).measure_zero volume)]
    with α hα_not hα_mem
  rw [uIoc_of_le (by linarith [(arcsin_div_bounds hr hrd).1])] at hα_mem
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hα_not
  obtain ⟨_, _, hs₀_le_sqrt, _⟩ := planarRay_root_bounds hr hrd
    ⟨hα_mem.1, lt_of_le_of_ne hα_mem.2 hα_not.2⟩
  rw [min_eq_right (hs₀_le_sqrt.trans ht)]

end PlanarFunctionalEquation

end Papers.arxiv_2312_05182
