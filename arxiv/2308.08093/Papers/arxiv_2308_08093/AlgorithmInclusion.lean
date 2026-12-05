module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Emilio Vilches,
   "Catching-up Algorithm with Approximate Projections for Moreau's Sweeping Processes",
   arXiv:2308.08093, https://arxiv.org/abs/2308.08093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08093.AlgorithmBasic
public import Papers.arxiv_2308_08093.ProximalApprox

/-!
# Differential Inclusion for the Catching-Up Algorithm (Theorem 1(d) and Bundled Theorem 1)

This module proves Theorem 1(d) (`\label{prop1_d}`, eq. `\eqref{inclusion1}`) and the bundled
Theorem 1 of Garrido and Vilches (`arXiv:2308.08093`), together with a
global piecewise-constant auxiliary curve `v_n(t) = v_{k+1}^n` used in Theorems 2, 3, and 4.
-/

namespace Papers.arxiv_2308_08093

open scoped ENNReal InnerProductSpace Pointwise
open Filter Metric Set Topology MeasureTheory PaperLib

public section

section AlgorithmInclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Scaling factor `λ_n(t) := 4√ε_n + (L_C + h(x_n(δ_n(t))) + √γ) μ_n` in Theorem 1(d). -/
noncomputable def thm1Lambda (T L_C γ : ℝ) (h : H → ℝ) (f : ℝ → H → H) (ε : ℕ → ℝ)
    (nodes : ℕ → ℕ → H) (n : ℕ) (t : ℝ) : ℝ :=
  4 * Real.sqrt (ε n) +
    (L_C + h (catchingUpCurve T f nodes n (deltaStep T n t)) + Real.sqrt γ) * stepSize T n

omit [CompleteSpace H] in
theorem thm1Lambda_def (T L_C γ : ℝ) (h : H → ℝ) (f : ℝ → H → H) (ε : ℕ → ℝ)
    (nodes : ℕ → ℕ → H) (n : ℕ) (t : ℝ) :
    thm1Lambda T L_C γ h f ε nodes n t =
      4 * Real.sqrt (ε n) +
        (L_C + h (catchingUpCurve T f nodes n (deltaStep T n t)) + Real.sqrt γ) *
          stepSize T n := by
  rw [thm1Lambda]

omit [CompleteSpace H] in
/-- Helper: proximal subdifferential of `d_S` at `v ∈ S` is star-shaped around `0`, so scaling by
a larger nonnegative factor enlarges `α • ∂_P d_S(v)`. -/
private theorem smul_proximalSubdiff_infDist_mono {S : Set H} {v : H} (hv : v ∈ S)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a • proximalSubdiff (fun y ↦ Metric.infDist y S) v ⊆
      b • proximalSubdiff (fun y ↦ Metric.infDist y S) v := by
  intro w hw
  rcases Set.mem_smul_set.mp hw with ⟨u, hu, rfl⟩
  rw [← proximalNormalCone_inter_ball_eq_proximalSubdiff_infDist hv] at hu
  rcases hu with ⟨huN, huB⟩
  rw [Metric.mem_closedBall, dist_zero_right] at huB
  by_cases hb : b = 0
  · have ha0 : a = 0 := le_antisymm (hb ▸ hab) ha
    refine Set.mem_smul_set.mpr ⟨0, ?_, by simp [ha0, hb]⟩
    rw [← proximalNormalCone_inter_ball_eq_proximalSubdiff_infDist hv]
    exact ⟨Optimization.zero_mem_proximalNormalCone hv, by simp⟩
  · have hb_pos : 0 < b := lt_of_le_of_ne (ha.trans hab) (Ne.symm hb)
    refine Set.mem_smul_set.mpr ⟨(a / b) • u, ?_, ?_⟩
    · rw [← proximalNormalCone_inter_ball_eq_proximalSubdiff_infDist hv]
      refine ⟨Optimization.smul_mem_proximalNormalCone (div_nonneg ha hb_pos.le) huN, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
        (div_nonneg ha hb_pos.le)]
      have hdiv : a / b ≤ 1 := (div_le_one hb_pos).mpr hab
      nlinarith [norm_nonneg u]
    · rw [smul_smul, mul_div_cancel₀ _ hb]

/-- One-step approximate-projection inclusion from Lemma 1 combined with Theorem 1(a)(i). -/
theorem exists_step_prox_point {T L_C L_h γ : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hε_pos : ∀ n : ℕ, 0 < ε n) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) (n k : ℕ) (hk : k < n + 1) :
    ∃ v ∈ C (gridPoint T n (k + 1)),
      ‖v - nodes n (k + 1)‖ < 2 * Real.sqrt (ε n) ∧
        (nodes n k + ∫ s in gridPoint T n k..gridPoint T n (k + 1), f s (nodes n k)) -
            nodes n (k + 1) ∈
          (4 * Real.sqrt (ε n) + (L_C + h (nodes n k) + Real.sqrt γ) * stepSize T n) •
              proximalSubdiff (fun y ↦ Metric.infDist y (C (gridPoint T n (k + 1)))) v +
            Metric.closedBall 0 (3 * Real.sqrt (ε n)) := by
  have htk1_mem : gridPoint T n (k + 1) ∈ Set.Icc (0 : ℝ) T :=
    gridPoint_mem_Icc hT n (k + 1) (Nat.succ_le_of_lt hk)
  have hC_cl : IsClosed (C (gridPoint T n (k + 1))) :=
    ((isHausdorffLipschitz_iff.mp hC).2.1 _ htk1_mem).2
  have hmem_approx : nodes n (k + 1) ∈
      approxProjSet (C (gridPoint T n (k + 1))) (ε n)
        (nodes n k + ∫ s in gridPoint T n k..gridPoint T n (k + 1), f s (nodes n k)) :=
    ((isCatchingUpNodes_iff.mp hnodes) n).2 k hk
  obtain ⟨v, hv_approx, hzv, hinc⟩ :=
    lemma1_proximal_approx hC_cl (hε_pos n) hmem_approx
  have hvC : v ∈ C (gridPoint T n (k + 1)) := (mem_approxProjSet_iff.mp hv_approx).1
  refine ⟨v, hvC, by rwa [norm_sub_rev], ?_⟩
  have htk_mem : gridPoint T n k ∈ Set.Icc (0 : ℝ) T := gridPoint_mem_Icc hT n k hk.le
  have hidx_tk : stepIndex T n (gridPoint T n k) = k :=
    stepIndex_eq_of_mem_Ico hT n k hk ⟨le_rfl, by rw [gridPoint_succ]; linarith [stepSize_pos hT n]⟩
  have hd_le : Metric.infDist
      (nodes n k + ∫ s in gridPoint T n k..gridPoint T n (k + 1), f s (nodes n k))
      (C (gridPoint T n (k + 1))) ≤
      (L_C + h (nodes n k) + Real.sqrt γ) * stepSize T n := by
    have h1 := thm1_a_i hT hC hH2 hH3 hx₀ hnodes n htk_mem
    rwa [deltaStep_def, thetaStep_def, hidx_tk, catchingUpCurve_gridPoint hT f nodes n k hk.le]
      at h1
  have ha_nn : 0 ≤ 4 * Real.sqrt (ε n) +
      Metric.infDist
        (nodes n k + ∫ s in gridPoint T n k..gridPoint T n (k + 1), f s (nodes n k))
        (C (gridPoint T n (k + 1))) :=
    add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) Metric.infDist_nonneg
  have hab : 4 * Real.sqrt (ε n) +
      Metric.infDist
        (nodes n k + ∫ s in gridPoint T n k..gridPoint T n (k + 1), f s (nodes n k))
        (C (gridPoint T n (k + 1))) ≤
      4 * Real.sqrt (ε n) + (L_C + h (nodes n k) + Real.sqrt γ) * stepSize T n := by
    linarith
  rcases Set.mem_add.mp hinc with ⟨p, hp, q, hq, hpq⟩
  exact Set.mem_add.mpr ⟨p, smul_proximalSubdiff_infDist_mono hvC ha_nn hab hp, q, hq, hpq⟩

/-- Theorem 1(d) (`\label{prop1_d}`, eq. `\eqref{inclusion1}`): on each open subinterval
`(t_k^n, t_{k+1}^n)`, there exists `v_{k+1}^n ∈ C(t_{k+1}^n)` with `‖v_{k+1}^n - x_{k+1}^n‖ < 2√ε_n`
such that the catching-up derivative satisfies the approximate proximal differential inclusion
almost everywhere on `(t_k^n, t_{k+1}^n)`. -/
theorem thm1_d {T L_C L_h γ : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hε : IsAdmissibleTolerance T ε) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) (n k : ℕ) (hk : k < n + 1) :
    ∃ v ∈ C (gridPoint T n (k + 1)),
      ‖v - nodes n (k + 1)‖ < 2 * Real.sqrt (ε n) ∧
        ∀ᵐ t ∂volume.restrict (Set.Ioo (gridPoint T n k) (gridPoint T n (k + 1))),
          deriv (catchingUpCurve T f nodes n) t ∈
            -((thm1Lambda T L_C γ h f ε nodes n t / stepSize T n) •
                proximalSubdiff (fun y ↦ Metric.infDist y (C (thetaStep T n t))) v) +
              {f t (catchingUpCurve T f nodes n (deltaStep T n t))} +
              Metric.closedBall 0 (3 * Real.sqrt (ε n) / stepSize T n) := by
  have hμ : 0 < stepSize T n := stepSize_pos hT n
  obtain ⟨v, hvC, hvn, hinc⟩ :=
    exists_step_prox_point hT hC hH2 hH3 (isAdmissibleTolerance_iff.mp hε).1 hx₀ hnodes n k hk
  refine ⟨v, hvC, hvn, ?_⟩
  have hderiv := catchingUpCurve_ae_hasDerivAt_on_Ioo hT hH2 hH3 nodes n k hk
  filter_upwards [hderiv, ae_restrict_mem measurableSet_Ioo] with t ht_deriv ht_oo
  have hidx : stepIndex T n t = k := stepIndex_eq_of_mem_Ico hT n k hk ⟨ht_oo.1.le, ht_oo.2⟩
  have htheta : thetaStep T n t = gridPoint T n (k + 1) := by rw [thetaStep_def, hidx]
  have hdelta : deltaStep T n t = gridPoint T n k := by rw [deltaStep_def, hidx]
  have hx_delta : catchingUpCurve T f nodes n (deltaStep T n t) = nodes n k := by
    rw [hdelta, catchingUpCurve_gridPoint hT f nodes n k hk.le]
  have hlam : thm1Lambda T L_C γ h f ε nodes n t =
      4 * Real.sqrt (ε n) + (L_C + h (nodes n k) + Real.sqrt γ) * stepSize T n := by
    rw [thm1Lambda_def, hx_delta]
  rcases Set.mem_add.mp hinc with ⟨p, hp, q, hq, hpq⟩
  rcases Set.mem_smul_set.mp hp with ⟨u, hu, rfl⟩
  rw [ht_deriv.deriv, htheta, hx_delta, hlam]
  refine Set.mem_add.mpr ⟨-((thm1Lambda T L_C γ h f ε nodes n t / stepSize T n) • u) +
      f t (nodes n k), ?_, -((stepSize T n)⁻¹ • q), ?_, ?_⟩
  · rw [hlam]
    refine Set.mem_add.mpr ⟨-(((4 * Real.sqrt (ε n) +
        (L_C + h (nodes n k) + Real.sqrt γ) * stepSize T n) / stepSize T n) • u), ?_,
      f t (nodes n k), Set.mem_singleton _, rfl⟩
    exact Set.mem_neg.mpr (by simpa using Set.mem_smul_set.mpr ⟨u, hu, rfl⟩)
  · rw [Metric.mem_closedBall, dist_zero_right] at hq ⊢
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hμ.le)
  · rw [hlam]
    have hneg : nodes n (k + 1) - nodes n k -
        ∫ s in gridPoint T n k..gridPoint T n (k + 1), f s (nodes n k) =
        -((nodes n k + ∫ s in gridPoint T n k..gridPoint T n (k + 1), f s (nodes n k)) -
          nodes n (k + 1)) := by abel
    rw [hneg, ← hpq, smul_neg, smul_add, smul_smul, div_eq_inv_mul, mul_comm (stepSize T n)⁻¹]
    abel

/-- Global piecewise-constant proximal curve `v_n : [0, T] → H` (taking value `v_{k+1}^n` on
`[t_k^n, t_{k+1}^n)` and `v_{n+1}^n` at `T`) satisfying `v_n(t) ∈ C(θ_n(t))`,
`‖v_n(t) - x_n(θ_n(t))‖ < 2√ε_n`, and the global a.e. differential inclusion on `[0, T]`. -/
theorem exists_thm1_d_curve {T L_C L_h γ : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hε : IsAdmissibleTolerance T ε) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) :
    ∃ vseq : ℕ → ℝ → H,
      (∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T, vseq n t ∈ C (thetaStep T n t)) ∧
      (∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖vseq n t - catchingUpCurve T f nodes n (thetaStep T n t)‖ < 2 * Real.sqrt (ε n)) ∧
      ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
        ∃ u ∈ proximalSubdiff (fun y ↦ Metric.infDist y (C (thetaStep T n t))) (vseq n t),
          ∃ b ∈ Metric.closedBall (0 : H) 1,
            deriv (catchingUpCurve T f nodes n) t =
              -((thm1Lambda T L_C γ h f ε nodes n t / stepSize T n) • u) +
                f t (catchingUpCurve T f nodes n (deltaStep T n t)) +
                (3 * Real.sqrt (ε n) / stepSize T n) • b := by
  have hstep : ∀ n : ℕ, ∀ k : Fin (n + 1),
      ∃ v ∈ C (gridPoint T n (k.1 + 1)),
        ‖v - nodes n (k.1 + 1)‖ < 2 * Real.sqrt (ε n) ∧
          (nodes n k.1 + ∫ s in gridPoint T n k.1..gridPoint T n (k.1 + 1), f s (nodes n k.1)) -
              nodes n (k.1 + 1) ∈
            (4 * Real.sqrt (ε n) + (L_C + h (nodes n k.1) + Real.sqrt γ) * stepSize T n) •
                proximalSubdiff (fun y ↦ Metric.infDist y (C (gridPoint T n (k.1 + 1)))) v +
              Metric.closedBall 0 (3 * Real.sqrt (ε n)) :=
    fun n k ↦ exists_step_prox_point hT hC hH2 hH3 (isAdmissibleTolerance_iff.mp hε).1 hx₀
      hnodes n k.1 k.2
  let vnode : (n : ℕ) → Fin (n + 1) → H := fun n k ↦ (hstep n k).choose
  have hvnode_spec : ∀ n (k : Fin (n + 1)),
      vnode n k ∈ C (gridPoint T n (k.1 + 1)) ∧
        ‖vnode n k - nodes n (k.1 + 1)‖ < 2 * Real.sqrt (ε n) ∧
        (nodes n k.1 + ∫ s in gridPoint T n k.1..gridPoint T n (k.1 + 1), f s (nodes n k.1)) -
            nodes n (k.1 + 1) ∈
          (4 * Real.sqrt (ε n) + (L_C + h (nodes n k.1) + Real.sqrt γ) * stepSize T n) •
              proximalSubdiff (fun y ↦ Metric.infDist y (C (gridPoint T n (k.1 + 1))))
                (vnode n k) +
            Metric.closedBall 0 (3 * Real.sqrt (ε n)) :=
    fun n k ↦ (hstep n k).choose_spec
  let vseq : ℕ → ℝ → H := fun n t ↦ vnode n ⟨stepIndex T n t, stepIndex_lt_succ T n t⟩
  refine ⟨vseq, ?_, ?_, ?_⟩
  · intro n t _
    rw [thetaStep_def]
    exact (hvnode_spec n ⟨stepIndex T n t, stepIndex_lt_succ T n t⟩).1
  · intro n t _
    rw [catchingUpCurve_thetaStep hT]
    exact (hvnode_spec n ⟨stepIndex T n t, stepIndex_lt_succ T n t⟩).2.1
  · intro n
    have hμ : 0 < stepSize T n := stepSize_pos hT n
    have hεn_pos : 0 < ε n := (isAdmissibleTolerance_iff.mp hε).1 n
    have h3sq_pos : 0 < 3 * Real.sqrt (ε n) := by positivity
    have hderiv := catchingUpCurve_ae_deriv_formula hT hH2 hH3 nodes n
    filter_upwards [hderiv] with t ht_deriv
    let k : Fin (n + 1) := ⟨stepIndex T n t, stepIndex_lt_succ T n t⟩
    have hinc := (hvnode_spec n k).2.2
    rcases Set.mem_add.mp hinc with ⟨p, hp, q, hq, hpq⟩
    rcases Set.mem_smul_set.mp hp with ⟨u, hu, rfl⟩
    refine ⟨u, ?_, -((3 * Real.sqrt (ε n))⁻¹ • q), ?_, ?_⟩
    · simpa only [thetaStep_def, vseq] using hu
    · rw [Metric.mem_closedBall, dist_zero_right] at hq ⊢
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h3sq_pos.le)]
      calc (3 * Real.sqrt (ε n))⁻¹ * ‖q‖
          ≤ (3 * Real.sqrt (ε n))⁻¹ * (3 * Real.sqrt (ε n)) :=
            mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr h3sq_pos.le)
        _ = 1 := inv_mul_cancel₀ h3sq_pos.ne'
    · have hx_delta : catchingUpCurve T f nodes n (deltaStep T n t) = nodes n k.1 :=
        catchingUpCurve_deltaStep hT f nodes n t
      have hlam : thm1Lambda T L_C γ h f ε nodes n t =
          4 * Real.sqrt (ε n) + (L_C + h (nodes n k.1) + Real.sqrt γ) * stepSize T n := by
        rw [thm1Lambda_def, hx_delta]
      have hneg : nodes n (k.1 + 1) - nodes n k.1 -
          ∫ s in gridPoint T n k.1..gridPoint T n (k.1 + 1), f s (nodes n k.1) =
          -((nodes n k.1 + ∫ s in gridPoint T n k.1..gridPoint T n (k.1 + 1), f s (nodes n k.1)) -
            nodes n (k.1 + 1)) := by abel
      rw [ht_deriv, hx_delta, hlam, deltaStep_def, thetaStep_def]
      change (stepSize T n)⁻¹ • (nodes n (k.1 + 1) - nodes n k.1 -
          ∫ s in gridPoint T n k.1..gridPoint T n (k.1 + 1), f s (nodes n k.1)) +
          f t (nodes n k.1) = _
      rw [hneg, ← hpq, smul_neg, smul_add, smul_smul, div_eq_inv_mul,
        mul_comm (stepSize T n)⁻¹, smul_neg, smul_smul]
      have hcoeff : (3 * Real.sqrt (ε n) / stepSize T n) * (3 * Real.sqrt (ε n))⁻¹ =
          (stepSize T n)⁻¹ := by
        field_simp [h3sq_pos.ne', hμ.ne']
      rw [hcoeff]
      abel

/-- Bundled Theorem 1: collects parts (a)(i)–(v), (b), (c), and (d)
for the catching-up algorithm with approximate projections. -/
theorem thm1_properties_alg {T L_C L_h γ : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hε : IsAdmissibleTolerance T ε) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) :
    (∃ K₁ K₂ K₃ K₄ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ 0 ≤ K₃ ∧ 0 ≤ K₄ ∧
      (∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
        Metric.infDist
          (catchingUpCurve T f nodes n (deltaStep T n t) +
            ∫ s in deltaStep T n t..thetaStep T n t,
              f s (catchingUpCurve T f nodes n (deltaStep T n t)))
          (C (thetaStep T n t)) ≤
          (L_C + h (catchingUpCurve T f nodes n (deltaStep T n t)) + Real.sqrt γ) *
            stepSize T n) ∧
      (∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖catchingUpCurve T f nodes n (thetaStep T n t) - x₀‖ ≤ K₁) ∧
      (∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T, ‖catchingUpCurve T f nodes n t‖ ≤ K₂) ∧
      (∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖catchingUpCurve T f nodes n (thetaStep T n t) -
            catchingUpCurve T f nodes n (deltaStep T n t)‖ ≤
          K₃ * stepSize T n + Real.sqrt (ε n)) ∧
      (∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖catchingUpCurve T f nodes n t - catchingUpCurve T f nodes n (thetaStep T n t)‖ ≤
          K₄ * stepSize T n + 2 * Real.sqrt (ε n))) ∧
    (∃ K₅ : ℝ, 0 < K₅ ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ m n : ℕ,
      Metric.infDist (catchingUpCurve T f nodes m t) (C (thetaStep T n t)) ≤
        K₅ * stepSize T m + L_C * stepSize T n + 2 * Real.sqrt (ε m)) ∧
    (∃ K₆ : ℝ, 0 < K₆ ∧ ∀ n : ℕ,
      ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
        ‖deriv (catchingUpCurve T f nodes n) t‖ ≤ K₆) ∧
    (∀ n k : ℕ, k < n + 1 →
      ∃ v ∈ C (gridPoint T n (k + 1)),
        ‖v - nodes n (k + 1)‖ < 2 * Real.sqrt (ε n) ∧
          ∀ᵐ t ∂volume.restrict (Set.Ioo (gridPoint T n k) (gridPoint T n (k + 1))),
            deriv (catchingUpCurve T f nodes n) t ∈
              -((thm1Lambda T L_C γ h f ε nodes n t / stepSize T n) •
                  proximalSubdiff (fun y ↦ Metric.infDist y (C (thetaStep T n t))) v) +
                {f t (catchingUpCurve T f nodes n (deltaStep T n t))} +
                Metric.closedBall 0 (3 * Real.sqrt (ε n) / stepSize T n)) := by
  obtain ⟨_, K₁, K₂, K₃, K₄, K₅, K₆, _, hK₁, hK₂, hK₃, hK₄, hK₅, hK₆, _, _, _,
    hii, hiii, hiv, hv, _, hb, _, _, hc⟩ :=
    thm1_constants hT hC hH2 hH3 hε hx₀ hnodes
  refine ⟨⟨K₁, K₂, K₃, K₄, hK₁.le, hK₂.le, hK₃.le, hK₄.le,
      fun n _ ht ↦ thm1_a_i hT hC hH2 hH3 hx₀ hnodes n ht, hii, hiii, hiv, hv⟩,
    ⟨K₅, hK₅, hb⟩, ⟨K₆, hK₆, hc⟩,
    fun n k hk ↦ thm1_d hT hC hH2 hH3 hε hx₀ hnodes n k hk⟩

end AlgorithmInclusion

end

end Papers.arxiv_2308_08093
