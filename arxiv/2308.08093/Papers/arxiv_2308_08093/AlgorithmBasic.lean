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

public import Papers.arxiv_2308_08093.Defs
public import PaperLib.Analysis.ODE.HilbertAC
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Catching-Up Algorithm Estimates and Piecewise Absolute Continuity

This module establishes the existence of catching-up nodes, integrable selection bounds,
discrete Gronwall estimates, the uniform a priori bounds for the catching-up trajectories with
approximate projections, and their piecewise differentiability, Lipschitz continuity, and
absolute continuity on `[0, T]`, using only standard Lean axioms.
-/

namespace Papers.arxiv_2308_08093

open scoped ENNReal InnerProductSpace Pointwise
open Filter Metric Set Topology MeasureTheory

public section

section NodesAndSelection

variable {H : Type*} [NormedAddCommGroup H]

/-- Existence of a catching-up node sequence with approximate projections whenever every `C t`
for `t ∈ [0, T]` is nonempty and every tolerance `ε n` is positive. -/
theorem exists_isCatchingUpNodes [NormedSpace ℝ H] {T : ℝ} (hT : 0 < T) {C : ℝ → Set H}
    (hC : ∀ t ∈ Set.Icc (0 : ℝ) T, (C t).Nonempty) (f : ℝ → H → H) {ε : ℕ → ℝ}
    (hε : ∀ n : ℕ, 0 < ε n) (x₀ : H) :
    ∃ nodes : ℕ → ℕ → H, IsCatchingUpNodes T C f ε x₀ nodes := by
  let build : ℕ → ℕ → H := fun n ↦
    Nat.rec x₀ fun k prev ↦
      if hk : k < n + 1 then
        (approxProjSet_nonempty
          (hC _ (gridPoint_mem_Icc hT n (k + 1) (Nat.succ_le_of_lt hk)))
          (hε n)
          (prev + ∫ s in gridPoint T n k..gridPoint T n (k + 1), f s prev)).choose
      else x₀
  refine ⟨build, isCatchingUpNodes_iff.mpr fun n ↦ ⟨rfl, fun k hk ↦ ?_⟩⟩
  change (if h : k < n + 1 then _ else x₀) ∈ _
  simp only [hk, ↓reduceDIte]
  exact (approxProjSet_nonempty
    (hC _ (gridPoint_mem_Icc hT n (k + 1) (Nat.succ_le_of_lt hk)))
    (hε n)
    (build n k +
      ∫ s in gridPoint T n k..gridPoint T n (k + 1), f s (build n k))).choose_spec

/-- Every catching-up node `x_k^n` (`k ≤ n + 1`) belongs to `C(t_k^n)`. -/
theorem nodes_mem_C [NormedSpace ℝ H] {T : ℝ} {C : ℝ → Set H} {f : ℝ → H → H} {ε : ℕ → ℝ}
    {x₀ : H} {nodes : ℕ → ℕ → H} (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) (n k : ℕ) (hk : k ≤ n + 1) :
    nodes n k ∈ C (gridPoint T n k) := by
  rw [isCatchingUpNodes_iff] at hnodes
  cases k with
  | zero =>
    rw [(hnodes n).1, gridPoint_zero]
    exact hx₀
  | succ j =>
    exact (mem_approxProjSet_iff.mp ((hnodes n).2 j (Nat.lt_of_succ_le hk))).1

/-- Evaluation of `catchingUpCurve` at `δ_n(t)` equals the left grid node `nodes n (stepIndex)`. -/
theorem catchingUpCurve_deltaStep [NormedSpace ℝ H] {T : ℝ} (hT : 0 < T) (f : ℝ → H → H)
    (nodes : ℕ → ℕ → H) (n : ℕ) (t : ℝ) :
    catchingUpCurve T f nodes n (deltaStep T n t) = nodes n (stepIndex T n t) := by
  rw [deltaStep_def]
  exact catchingUpCurve_gridPoint hT f nodes n _ (Nat.le_succ_of_le (stepIndex_le T n t))

/-- Evaluation of `catchingUpCurve` at `θ_n(t)` equals the right grid node
`nodes n (stepIndex + 1)`. -/
theorem catchingUpCurve_thetaStep [NormedSpace ℝ H] {T : ℝ} (hT : 0 < T) (f : ℝ → H → H)
    (nodes : ℕ → ℕ → H) (n : ℕ) (t : ℝ) :
    catchingUpCurve T f nodes n (thetaStep T n t) = nodes n (stepIndex T n t + 1) := by
  rw [thetaStep_def]
  exact catchingUpCurve_gridPoint hT f nodes n _ (Nat.succ_le_succ (stepIndex_le T n t))

/-- Almost-everywhere norm bound on the approximate-projection selection `f(s, x)` on `[0, T]`. -/
theorem ae_norm_f_le {T L_h γ : ℝ} {F : ℝ → H → Set H} {h : H → ℝ} {f : ℝ → H → H}
    (hH2 : HypH2 T F h L_h) (hH3 : HypH3 T F γ f) (x : H) :
    ∀ᵐ s ∂volume.restrict (Set.Icc (0 : ℝ) T), ‖f s x‖ ≤ h x + Real.sqrt γ := by
  rw [hypH2_iff] at hH2
  rw [hypH3_iff] at hH3
  filter_upwards [hH2.2.2.2, ae_restrict_mem measurableSet_Icc] with s hs_h hs_Icc
  have hmem : f s x ∈ approxProjSet (F s x) γ 0 := hH3.2.1 s hs_Icc x
  have hle := norm_sub_le_of_mem_approxProjSet hH3.1.le hmem
  rw [zero_sub, norm_neg] at hle
  linarith [hs_h x]

private theorem integrableOn_f_Icc {T L_h γ : ℝ} {F : ℝ → H → Set H} {h : H → ℝ} {f : ℝ → H → H}
    (hH2 : HypH2 T F h L_h) (hH3 : HypH3 T F γ f) (x : H) :
    IntegrableOn (fun s ↦ f s x) (Set.Icc (0 : ℝ) T) volume := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  exact Integrable.of_bound ((hypH3_iff.mp hH3).2.2 x) (h x + Real.sqrt γ)
    (ae_norm_f_le hH2 hH3 x)

/-- Interval integrability of `s ↦ f(s, x)` on every subinterval `[a, b] ⊆ [0, T]`. -/
theorem intervalIntegrable_f {T L_h γ : ℝ} {F : ℝ → H → Set H} {h : H → ℝ} {f : ℝ → H → H}
    (hH2 : HypH2 T F h L_h) (hH3 : HypH3 T F γ f) (x : H)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) T) (hb : b ∈ Set.Icc (0 : ℝ) T) :
    IntervalIntegrable (fun s ↦ f s x) volume a b := by
  have hIcc := integrableOn_f_Icc hH2 hH3 x
  refine ⟨hIcc.mono_set fun s hs ↦ ⟨le_trans ha.1 hs.1.le, le_trans hs.2 hb.2⟩,
    hIcc.mono_set fun s hs ↦ ⟨le_trans hb.1 hs.1.le, le_trans hs.2 ha.2⟩⟩

/-- Integral norm bound `‖∫_a^b f(s, x) ds‖ ≤ (h(x) + √γ)(b - a)` for `0 ≤ a ≤ b ≤ T`. -/
theorem norm_integral_f_le [NormedSpace ℝ H] {T L_h γ : ℝ} {F : ℝ → H → Set H} {h : H → ℝ}
    {f : ℝ → H → H} (hH2 : HypH2 T F h L_h) (hH3 : HypH3 T F γ f) (x : H)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) T) (hb : b ∈ Set.Icc (0 : ℝ) T) (hab : a ≤ b) :
    ‖∫ s in a..b, f s x‖ ≤ (h x + Real.sqrt γ) * (b - a) := by
  have hae : ∀ᵐ s ∂volume, s ∈ Set.Ioc a b → ‖f s x‖ ≤ h x + Real.sqrt γ := by
    have hsub : Set.Ioc a b ⊆ Set.Icc (0 : ℝ) T :=
      fun s hs ↦ ⟨le_trans ha.1 hs.1.le, le_trans hs.2 hb.2⟩
    have hres := ae_norm_f_le hH2 hH3 x
    rw [ae_restrict_iff' measurableSet_Icc] at hres
    filter_upwards [hres] with s hs hsu
    exact hs (hsub hsu)
  have hle := intervalIntegral.norm_integral_le_of_norm_le hab hae intervalIntegrable_const
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

end NodesAndSelection

section ToleranceAndGronwall

/-- For an admissible tolerance sequence, `√(ε_n) / μ_n → 0` as `n → ∞`. -/
theorem tendsto_sqrt_eps_div_stepSize {T : ℝ} (hT : 0 < T) {ε : ℕ → ℝ}
    (hε : IsAdmissibleTolerance T ε) :
    Tendsto (fun n : ℕ ↦ Real.sqrt (ε n) / stepSize T n) atTop (𝓝 0) := by
  rw [isAdmissibleTolerance_iff] at hε
  have heq : (fun n : ℕ ↦ Real.sqrt (ε n) / stepSize T n) =
      (fun n : ℕ ↦ Real.sqrt (ε n / stepSize T n ^ 2)) := by
    ext n
    rw [Real.sqrt_div (hε.1 n).le, Real.sqrt_sq (stepSize_pos hT n).le]
  rw [heq]
  have hcont : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt
  rw [Real.sqrt_zero] at hcont
  exact hcont.comp hε.2

/-- For an admissible tolerance sequence, `√(ε_n) → 0` as `n → ∞`. -/
theorem tendsto_sqrt_eps {T : ℝ} (hT : 0 < T) {ε : ℕ → ℝ}
    (hε : IsAdmissibleTolerance T ε) :
    Tendsto (fun n : ℕ ↦ Real.sqrt (ε n)) atTop (𝓝 0) := by
  have hmul : Tendsto (fun n : ℕ ↦ (Real.sqrt (ε n) / stepSize T n) * T) atTop (𝓝 0) := by
    simpa using (tendsto_sqrt_eps_div_stepSize hT hε).mul_const T
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
    (fun n ↦ Real.sqrt_nonneg (ε n)) (fun n ↦ ?_)
  have hμ_pos : 0 < stepSize T n := stepSize_pos hT n
  have hμ_le : stepSize T n ≤ T := stepSize_le_T hT.le n
  calc Real.sqrt (ε n) = (Real.sqrt (ε n) / stepSize T n) * stepSize T n := by
        field_simp [hμ_pos.ne']
    _ ≤ (Real.sqrt (ε n) / stepSize T n) * T :=
        mul_le_mul_of_nonneg_left hμ_le (div_nonneg (Real.sqrt_nonneg _) hμ_pos.le)

/-- For an admissible tolerance sequence, the ratios `√(ε_n) / μ_n` are uniformly bounded above
by a nonnegative constant `c`. -/
theorem exists_bound_sqrt_eps_div_stepSize {T : ℝ} (hT : 0 < T) {ε : ℕ → ℝ}
    (hε : IsAdmissibleTolerance T ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, Real.sqrt (ε n) / stepSize T n ≤ c := by
  have hbd := Metric.isBounded_range_of_tendsto _ (tendsto_sqrt_eps_div_stepSize hT hε)
  obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : ℝ)
  refine ⟨max R 0, le_max_right R 0, fun n ↦ ?_⟩
  have hn : Real.sqrt (ε n) / stepSize T n ∈ Metric.closedBall (0 : ℝ) R := hR ⟨n, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hn
  exact (le_abs_self _).trans (hn.trans (le_max_left R 0))

/-- Discrete Gronwall inequality: if `u 0 = 0` and `u (k + 1) ≤ (1 + a) * u k + b` for `k < N`
with `a, b ≥ 0`, then `u k ≤ k * b * exp (k * a)` for every `k ≤ N`. -/
theorem discrete_gronwall_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {N : ℕ} {u : ℕ → ℝ}
    (hu0 : u 0 = 0) (hstep : ∀ k < N, u (k + 1) ≤ (1 + a) * u k + b) :
    ∀ k ≤ N, u k ≤ (k : ℝ) * b * Real.exp ((k : ℝ) * a) := by
  intro k hk
  induction k with
  | zero =>
    simp [hu0]
  | succ k ih =>
    have hklt : k < N := Nat.lt_of_succ_le hk
    have huk : u k ≤ (k : ℝ) * b * Real.exp ((k : ℝ) * a) := ih hklt.le
    have hexp_a : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    have hexp_ge1 : 1 ≤ Real.exp (((k + 1 : ℕ) : ℝ) * a) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) ha)
    have hnn : 0 ≤ (k : ℝ) * b * Real.exp ((k : ℝ) * a) := by positivity
    calc u (k + 1)
        ≤ (1 + a) * u k + b := hstep k hklt
      _ ≤ (1 + a) * ((k : ℝ) * b * Real.exp ((k : ℝ) * a)) + b := by
          gcongr
      _ ≤ Real.exp a * ((k : ℝ) * b * Real.exp ((k : ℝ) * a)) +
            b * Real.exp (((k + 1 : ℕ) : ℝ) * a) := by
          have h1 : (1 + a) * ((k : ℝ) * b * Real.exp ((k : ℝ) * a)) ≤
              Real.exp a * ((k : ℝ) * b * Real.exp ((k : ℝ) * a)) :=
            mul_le_mul_of_nonneg_right hexp_a hnn
          have h2 : b ≤ b * Real.exp (((k + 1 : ℕ) : ℝ) * a) := by nlinarith
          linarith
      _ = ((k + 1 : ℕ) : ℝ) * b * Real.exp (((k + 1 : ℕ) : ℝ) * a) := by
          have hexp_mul : Real.exp a * Real.exp ((k : ℝ) * a) =
              Real.exp (((k + 1 : ℕ) : ℝ) * a) := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring
          calc Real.exp a * ((k : ℝ) * b * Real.exp ((k : ℝ) * a)) +
                b * Real.exp (((k + 1 : ℕ) : ℝ) * a)
              = (k : ℝ) * b * (Real.exp a * Real.exp ((k : ℝ) * a)) +
                  b * Real.exp (((k + 1 : ℕ) : ℝ) * a) := by ring
            _ = (k : ℝ) * b * Real.exp (((k + 1 : ℕ) : ℝ) * a) +
                  b * Real.exp (((k + 1 : ℕ) : ℝ) * a) := by rw [hexp_mul]
            _ = ((k + 1 : ℕ) : ℝ) * b * Real.exp (((k + 1 : ℕ) : ℝ) * a) := by
                push_cast; ring

end ToleranceAndGronwall

section ExplicitConstants

/-- Explicit constant `K₁` for the uniform node bound `‖x_k^n - x₀‖ ≤ K₁`. -/
noncomputable def thm1K1 (T L_C L_h γ c hx0 : ℝ) : ℝ :=
  T * (L_C + 2 * hx0 + 2 * Real.sqrt γ + c) * Real.exp (2 * L_h * T)

theorem thm1K1_def (T L_C L_h γ c hx0 : ℝ) :
    thm1K1 T L_C L_h γ c hx0 =
      T * (L_C + 2 * hx0 + 2 * Real.sqrt γ + c) * Real.exp (2 * L_h * T) := by
  rw [thm1K1]

/-- Explicit constant `K₃` for the step-increment bound
`‖x_n(θ_n(t)) - x_n(δ_n(t))‖ ≤ K₃ μ_n + √ε_n`. -/
noncomputable def thm1K3 (T L_C L_h γ c hx0 : ℝ) : ℝ :=
  L_C + 2 * (hx0 + L_h * thm1K1 T L_C L_h γ c hx0) + 2 * Real.sqrt γ

theorem thm1K3_def (T L_C L_h γ c hx0 : ℝ) :
    thm1K3 T L_C L_h γ c hx0 =
      L_C + 2 * (hx0 + L_h * thm1K1 T L_C L_h γ c hx0) + 2 * Real.sqrt γ := by
  rw [thm1K3]

/-- Explicit constant `K₂` for the uniform trajectory bound `‖x_n(t)‖ ≤ K₂`. -/
noncomputable def thm1K2 (T L_C L_h γ c hx0 nx0 : ℝ) : ℝ :=
  thm1K1 T L_C L_h γ c hx0 + nx0 + T * (thm1K3 T L_C L_h γ c hx0 + c)

theorem thm1K2_def (T L_C L_h γ c hx0 nx0 : ℝ) :
    thm1K2 T L_C L_h γ c hx0 nx0 =
      thm1K1 T L_C L_h γ c hx0 + nx0 + T * (thm1K3 T L_C L_h γ c hx0 + c) := by
  rw [thm1K2]

/-- Explicit constant `K₄` for the interpolation-error bound
`‖x_n(t) - x_n(θ_n(t))‖ ≤ K₄ μ_n + 2 √ε_n`. -/
noncomputable def thm1K4 (T L_C L_h γ c hx0 : ℝ) : ℝ :=
  2 * thm1K3 T L_C L_h γ c hx0

theorem thm1K4_def (T L_C L_h γ c hx0 : ℝ) :
    thm1K4 T L_C L_h γ c hx0 = 2 * thm1K3 T L_C L_h γ c hx0 := by
  rw [thm1K4]

/-- Explicit constant `K₅` for the cross-grid distance bound
`d_{C(θ_n(t))}(x_m(t)) ≤ K₅ μ_m + L_C μ_n + 2 √ε_m`. -/
noncomputable def thm1K5 (T L_C L_h γ c hx0 : ℝ) : ℝ :=
  thm1K4 T L_C L_h γ c hx0 + L_C

theorem thm1K5_def (T L_C L_h γ c hx0 : ℝ) :
    thm1K5 T L_C L_h γ c hx0 = thm1K4 T L_C L_h γ c hx0 + L_C := by
  rw [thm1K5]

/-- Explicit constant `K₆` for the uniform velocity and Lipschitz bound `‖ẋ_n(t)‖ ≤ K₆`. -/
noncomputable def thm1K6 (T L_C L_h γ c hx0 : ℝ) : ℝ :=
  thm1K3 T L_C L_h γ c hx0 + c

theorem thm1K6_def (T L_C L_h γ c hx0 : ℝ) :
    thm1K6 T L_C L_h γ c hx0 = thm1K3 T L_C L_h γ c hx0 + c := by
  rw [thm1K6]

theorem thm1K1_pos {T L_C L_h γ c hx0 : ℝ} (hT : 0 < T) (hLC : 0 ≤ L_C) (hγ : 0 < γ)
    (hc : 0 ≤ c) (hhx0 : 0 ≤ hx0) : 0 < thm1K1 T L_C L_h γ c hx0 := by
  rw [thm1K1_def]
  have hsq : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  have hsum : 0 < L_C + 2 * hx0 + 2 * Real.sqrt γ + c := by linarith
  exact mul_pos (mul_pos hT hsum) (Real.exp_pos _)

theorem thm1K3_pos {T L_C L_h γ c hx0 : ℝ} (hT : 0 < T) (hLC : 0 ≤ L_C) (hLh : 0 ≤ L_h)
    (hγ : 0 < γ) (hc : 0 ≤ c) (hhx0 : 0 ≤ hx0) : 0 < thm1K3 T L_C L_h γ c hx0 := by
  rw [thm1K3_def]
  have h1 : 0 < thm1K1 T L_C L_h γ c hx0 := thm1K1_pos hT hLC hγ hc hhx0
  have hsq : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
  nlinarith

theorem thm1K2_pos {T L_C L_h γ c hx0 nx0 : ℝ} (hT : 0 < T) (hLC : 0 ≤ L_C) (hLh : 0 ≤ L_h)
    (hγ : 0 < γ) (hc : 0 ≤ c) (hhx0 : 0 ≤ hx0) (hnx0 : 0 ≤ nx0) :
    0 < thm1K2 T L_C L_h γ c hx0 nx0 := by
  rw [thm1K2_def]
  have h1 : 0 < thm1K1 T L_C L_h γ c hx0 := thm1K1_pos hT hLC hγ hc hhx0
  have h3 := thm1K3_pos hT hLC hLh hγ hc hhx0
  nlinarith

theorem thm1K4_pos {T L_C L_h γ c hx0 : ℝ} (hT : 0 < T) (hLC : 0 ≤ L_C) (hLh : 0 ≤ L_h)
    (hγ : 0 < γ) (hc : 0 ≤ c) (hhx0 : 0 ≤ hx0) : 0 < thm1K4 T L_C L_h γ c hx0 := by
  rw [thm1K4_def]
  linarith [thm1K3_pos hT hLC hLh hγ hc hhx0]

theorem thm1K5_pos {T L_C L_h γ c hx0 : ℝ} (hT : 0 < T) (hLC : 0 ≤ L_C) (hLh : 0 ≤ L_h)
    (hγ : 0 < γ) (hc : 0 ≤ c) (hhx0 : 0 ≤ hx0) : 0 < thm1K5 T L_C L_h γ c hx0 := by
  rw [thm1K5_def]
  linarith [thm1K4_pos hT hLC hLh hγ hc hhx0]

theorem thm1K6_pos {T L_C L_h γ c hx0 : ℝ} (hT : 0 < T) (hLC : 0 ≤ L_C) (hLh : 0 ≤ L_h)
    (hγ : 0 < γ) (hc : 0 ≤ c) (hhx0 : 0 ≤ hx0) : 0 < thm1K6 T L_C L_h γ c hx0 := by
  rw [thm1K6_def]
  linarith [thm1K3_pos hT hLC hLh hγ hc hhx0]

end ExplicitConstants

section A_Priori_Estimates

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem infDist_step_target_le {T L_C L_h γ : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hx₀ : x₀ ∈ C 0) (hnodes : IsCatchingUpNodes T C f ε x₀ nodes)
    (n k : ℕ) (hk : k < n + 1) :
    Metric.infDist
      (nodes n k + ∫ s in gridPoint T n k..gridPoint T n (k + 1), f s (nodes n k))
      (C (gridPoint T n (k + 1))) ≤
      (L_C + h (nodes n k) + Real.sqrt γ) * stepSize T n := by
  set tk := gridPoint T n k
  set tk1 := gridPoint T n (k + 1)
  set I := ∫ s in tk..tk1, f s (nodes n k)
  have htk : tk ∈ Set.Icc (0 : ℝ) T := gridPoint_mem_Icc hT n k hk.le
  have htk1 : tk1 ∈ Set.Icc (0 : ℝ) T := gridPoint_mem_Icc hT n (k + 1) (Nat.succ_le_of_lt hk)
  have htk_le : tk ≤ tk1 := by
    rw [show tk1 = tk + stepSize T n from gridPoint_succ T n k]
    linarith [stepSize_pos hT n]
  have hsub : tk1 - tk = stepSize T n := by
    rw [show tk1 = tk + stepSize T n from gridPoint_succ T n k]; ring
  have htri : Metric.infDist (nodes n k + I) (C tk1) ≤
      Metric.infDist (nodes n k) (C tk1) + dist (nodes n k + I) (nodes n k) :=
    Metric.infDist_le_infDist_add_dist
  have hdC : Metric.infDist (nodes n k) (C tk1) ≤ L_C * stepSize T n := by
    have hmem : nodes n k ∈ C tk := nodes_mem_C hx₀ hnodes n k hk.le
    have h1 := hC.infDist_le_of_mem htk1 htk hmem
    rwa [hsub, abs_of_pos (stepSize_pos hT n)] at h1
  have hdist : dist (nodes n k + I) (nodes n k) = ‖I‖ := by
    rw [dist_eq_norm, add_sub_cancel_left]
  have hI : ‖I‖ ≤ (h (nodes n k) + Real.sqrt γ) * stepSize T n := by
    have h1 := norm_integral_f_le hH2 hH3 (nodes n k) htk htk1 htk_le
    rwa [hsub] at h1
  linarith

private theorem norm_node_sub_target_le {T L_C L_h γ : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hε_nn : ∀ n : ℕ, 0 ≤ ε n) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) (n k : ℕ) (hk : k < n + 1) :
    ‖nodes n (k + 1) -
        (nodes n k + ∫ s in gridPoint T n k..gridPoint T n (k + 1), f s (nodes n k))‖ ≤
      (L_C + h (nodes n k) + Real.sqrt γ) * stepSize T n + Real.sqrt (ε n) := by
  have hmem := ((isCatchingUpNodes_iff.mp hnodes) n).2 k hk
  have h1 := norm_sub_le_of_mem_approxProjSet (hε_nn n) hmem
  rw [norm_sub_rev] at h1
  have h2 := infDist_step_target_le hT hC hH2 hH3 hx₀ hnodes n k hk
  linarith

private theorem norm_node_succ_sub_le {T L_C L_h γ : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hε_nn : ∀ n : ℕ, 0 ≤ ε n) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) (n k : ℕ) (hk : k < n + 1) :
    ‖nodes n (k + 1) - nodes n k‖ ≤
      (L_C + 2 * h (nodes n k) + 2 * Real.sqrt γ) * stepSize T n + Real.sqrt (ε n) := by
  set tk := gridPoint T n k
  set tk1 := gridPoint T n (k + 1)
  set I := ∫ s in tk..tk1, f s (nodes n k)
  have htk : tk ∈ Set.Icc (0 : ℝ) T := gridPoint_mem_Icc hT n k hk.le
  have htk1 : tk1 ∈ Set.Icc (0 : ℝ) T := gridPoint_mem_Icc hT n (k + 1) (Nat.succ_le_of_lt hk)
  have hsub : tk1 - tk = stepSize T n := by
    rw [show tk1 = tk + stepSize T n from gridPoint_succ T n k]; ring
  have htk_le : tk ≤ tk1 := by linarith [stepSize_pos hT n]
  have hI : ‖I‖ ≤ (h (nodes n k) + Real.sqrt γ) * stepSize T n := by
    have h1 := norm_integral_f_le hH2 hH3 (nodes n k) htk htk1 htk_le
    rwa [hsub] at h1
  have htarget := norm_node_sub_target_le hT hC hH2 hH3 hε_nn hx₀ hnodes n k hk
  have htri : ‖nodes n (k + 1) - nodes n k‖ ≤
      ‖nodes n (k + 1) - (nodes n k + I)‖ + ‖I‖ := by
    have heq : nodes n (k + 1) - nodes n k = (nodes n (k + 1) - (nodes n k + I)) + I := by abel
    rw [heq]
    exact norm_add_le _ _
  linarith

/-- One-step distance estimate for the perturbed predictor before approximate projection. -/
theorem thm1_a_i {T L_C L_h γ : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hx₀ : x₀ ∈ C 0) (hnodes : IsCatchingUpNodes T C f ε x₀ nodes)
    (n : ℕ) {t : ℝ} (_ht : t ∈ Set.Icc (0 : ℝ) T) :
    Metric.infDist
      (catchingUpCurve T f nodes n (deltaStep T n t) +
        ∫ s in deltaStep T n t..thetaStep T n t,
          f s (catchingUpCurve T f nodes n (deltaStep T n t)))
      (C (thetaStep T n t)) ≤
      (L_C + h (catchingUpCurve T f nodes n (deltaStep T n t)) + Real.sqrt γ) * stepSize T n := by
  rw [catchingUpCurve_deltaStep hT, deltaStep_def, thetaStep_def]
  exact infDist_step_target_le hT hC hH2 hH3 hx₀ hnodes n (stepIndex T n t)
    (stepIndex_lt_succ T n t)

/-- Explicit uniform node displacement bound `‖x_k^n - x₀‖ ≤ K₁` for all `k ≤ n + 1`. -/
theorem node_norm_sub_le {T L_C L_h γ c : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hε_nn : ∀ n : ℕ, 0 ≤ ε n) (hc : 0 ≤ c)
    (hεc : ∀ n : ℕ, Real.sqrt (ε n) / stepSize T n ≤ c) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) (n k : ℕ) (hk : k ≤ n + 1) :
    ‖nodes n k - x₀‖ ≤ thm1K1 T L_C L_h γ c (h x₀) := by
  have hLC : 0 ≤ L_C := (isHausdorffLipschitz_iff.mp hC).1
  have ⟨hLh, hh_nn, hh_lip, _⟩ := hypH2_iff.mp hH2
  have hnodes0 : nodes n 0 = x₀ := ((isCatchingUpNodes_iff.mp hnodes) n).1
  have hμ : 0 < stepSize T n := stepSize_pos hT n
  have ha : 0 ≤ 2 * L_h * stepSize T n := by nlinarith
  have hb : 0 ≤ (L_C + 2 * h x₀ + 2 * Real.sqrt γ) * stepSize T n + Real.sqrt (ε n) := by
    have := hh_nn x₀
    have := Real.sqrt_nonneg γ
    have := Real.sqrt_nonneg (ε n)
    nlinarith
  have hu0 : ‖nodes n 0 - x₀‖ = 0 := by rw [hnodes0, sub_self, norm_zero]
  have hstep : ∀ j < n + 1,
      ‖nodes n (j + 1) - x₀‖ ≤
        (1 + 2 * L_h * stepSize T n) * ‖nodes n j - x₀‖ +
          ((L_C + 2 * h x₀ + 2 * Real.sqrt γ) * stepSize T n + Real.sqrt (ε n)) := by
    intro j hj
    have hdiff := norm_node_succ_sub_le hT hC hH2 hH3 hε_nn hx₀ hnodes n j hj
    have hlip : h (nodes n j) ≤ h x₀ + L_h * ‖nodes n j - x₀‖ := by
      have habs := hh_lip (nodes n j) x₀
      linarith [(abs_sub_le_iff.mp habs).1]
    have htri : ‖nodes n (j + 1) - x₀‖ ≤
        ‖nodes n j - x₀‖ + ‖nodes n (j + 1) - nodes n j‖ := by
      have heq : nodes n (j + 1) - x₀ = (nodes n j - x₀) + (nodes n (j + 1) - nodes n j) := by
        abel
      rw [heq]
      exact norm_add_le _ _
    nlinarith
  have hgron := discrete_gronwall_le (u := fun j ↦ ‖nodes n j - x₀‖) ha hb hu0 hstep k hk
  have hkμ : (k : ℝ) * stepSize T n ≤ T := by
    calc (k : ℝ) * stepSize T n ≤ ((n + 1 : ℕ) : ℝ) * stepSize T n :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hμ.le
      _ = gridPoint T n (n + 1) := (gridPoint_def T n (n + 1)).symm
      _ = T := gridPoint_succ_self T n
  have hsqrt_le : Real.sqrt (ε n) ≤ c * stepSize T n :=
    (div_le_iff₀ hμ).mp (hεc n)
  have hbase : (L_C + 2 * h x₀ + 2 * Real.sqrt γ) * stepSize T n + Real.sqrt (ε n) ≤
      (L_C + 2 * h x₀ + 2 * Real.sqrt γ + c) * stepSize T n := by linarith
  have hexp : Real.exp ((k : ℝ) * (2 * L_h * stepSize T n)) ≤ Real.exp (2 * L_h * T) := by
    apply Real.exp_le_exp.mpr
    have : (k : ℝ) * (2 * L_h * stepSize T n) = 2 * L_h * ((k : ℝ) * stepSize T n) := by ring
    rw [this]
    nlinarith
  have hsum_nn : 0 ≤ L_C + 2 * h x₀ + 2 * Real.sqrt γ + c := by
    have := hh_nn x₀; have := Real.sqrt_nonneg γ; linarith
  rw [thm1K1_def]
  calc ‖nodes n k - x₀‖
      ≤ (k : ℝ) * ((L_C + 2 * h x₀ + 2 * Real.sqrt γ) * stepSize T n + Real.sqrt (ε n)) *
          Real.exp ((k : ℝ) * (2 * L_h * stepSize T n)) := hgron
    _ ≤ (k : ℝ) * ((L_C + 2 * h x₀ + 2 * Real.sqrt γ + c) * stepSize T n) *
          Real.exp (2 * L_h * T) := by
        gcongr
    _ = ((k : ℝ) * stepSize T n) * (L_C + 2 * h x₀ + 2 * Real.sqrt γ + c) *
          Real.exp (2 * L_h * T) := by ring
    _ ≤ T * (L_C + 2 * h x₀ + 2 * Real.sqrt γ + c) * Real.exp (2 * L_h * T) := by
        gcongr

/-- Explicit uniform bound on `h(x_k^n)` along all catching-up nodes `k ≤ n + 1`. -/
theorem node_h_bound {T L_C L_h γ c : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hε_nn : ∀ n : ℕ, 0 ≤ ε n) (hc : 0 ≤ c)
    (hεc : ∀ n : ℕ, Real.sqrt (ε n) / stepSize T n ≤ c) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) (n k : ℕ) (hk : k ≤ n + 1) :
    h (nodes n k) ≤ h x₀ + L_h * thm1K1 T L_C L_h γ c (h x₀) := by
  have ⟨hLh, _, hh_lip, _⟩ := hypH2_iff.mp hH2
  have hlip : h (nodes n k) - h x₀ ≤ L_h * ‖nodes n k - x₀‖ :=
    (abs_sub_le_iff.mp (hh_lip (nodes n k) x₀)).1
  have hnode := node_norm_sub_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n k hk
  nlinarith

/-- Explicit uniform bound `‖x_n(θ_n(t)) - x₀‖ ≤ K₁`. -/
theorem thm1_a_ii_le {T L_C L_h γ c : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hε_nn : ∀ n : ℕ, 0 ≤ ε n) (hc : 0 ≤ c)
    (hεc : ∀ n : ℕ, Real.sqrt (ε n) / stepSize T n ≤ c) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) (n : ℕ) (t : ℝ) :
    ‖catchingUpCurve T f nodes n (thetaStep T n t) - x₀‖ ≤
      thm1K1 T L_C L_h γ c (h x₀) := by
  rw [catchingUpCurve_thetaStep hT]
  exact node_norm_sub_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n _
    (Nat.succ_le_succ (stepIndex_le T n t))

/-- Explicit uniform bound `‖x_n(t)‖ ≤ K₂` for all `t ∈ [0, T]`. -/
theorem thm1_a_iii_le {T L_C L_h γ c : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hε_nn : ∀ n : ℕ, 0 ≤ ε n) (hc : 0 ≤ c)
    (hεc : ∀ n : ℕ, Real.sqrt (ε n) / stepSize T n ≤ c) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖catchingUpCurve T f nodes n t‖ ≤ thm1K2 T L_C L_h γ c (h x₀) ‖x₀‖ := by
  have hLC : 0 ≤ L_C := (isHausdorffLipschitz_iff.mp hC).1
  have ⟨hLh, hh_nn, _⟩ := hypH2_iff.mp hH2
  have hγ : 0 < γ := (hypH3_iff.mp hH3).1
  set k := stepIndex T n t
  set tk := gridPoint T n k
  set tk1 := gridPoint T n (k + 1)
  have hk : k < n + 1 := stepIndex_lt_succ T n t
  have hμ : 0 < stepSize T n := stepSize_pos hT n
  have hμ_le : stepSize T n ≤ T := stepSize_le_T hT.le n
  have hbounds := deltaStep_le_and_le_thetaStep hT n ht
  rw [deltaStep_def, thetaStep_def] at hbounds
  have hdiff : tk1 - tk = stepSize T n := by
    rw [show tk1 = tk + stepSize T n from gridPoint_succ T n k]; ring
  have hfrac_nn : 0 ≤ (t - tk) / stepSize T n := div_nonneg (sub_nonneg.mpr hbounds.1) hμ.le
  have hfrac_le : (t - tk) / stepSize T n ≤ 1 :=
    (div_le_one hμ).mpr (by linarith [hbounds.2, hdiff])
  have htk : tk ∈ Set.Icc (0 : ℝ) T := gridPoint_mem_Icc hT n k hk.le
  have hnode : ‖nodes n k‖ ≤ thm1K1 T L_C L_h γ c (h x₀) + ‖x₀‖ := by
    have h1 := node_norm_sub_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n k hk.le
    have htri : ‖nodes n k‖ ≤ ‖nodes n k - x₀‖ + ‖x₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (nodes n k - x₀) x₀
    linarith
  have hh : h (nodes n k) ≤ h x₀ + L_h * thm1K1 T L_C L_h γ c (h x₀) :=
    node_h_bound hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n k hk.le
  have htarget := norm_node_sub_target_le hT hC hH2 hH3 hε_nn hx₀ hnodes n k hk
  have htarget' : ‖nodes n (k + 1) - nodes n k - ∫ s in tk..tk1, f s (nodes n k)‖ ≤
      (L_C + h (nodes n k) + Real.sqrt γ) * stepSize T n + Real.sqrt (ε n) := by
    have heq : nodes n (k + 1) - nodes n k - ∫ s in tk..tk1, f s (nodes n k) =
        nodes n (k + 1) - (nodes n k + ∫ s in tk..tk1, f s (nodes n k)) := by abel
    rwa [heq]
  have hI : ‖∫ s in tk..t, f s (nodes n k)‖ ≤
      (h (nodes n k) + Real.sqrt γ) * stepSize T n := by
    have h1 := norm_integral_f_le hH2 hH3 (nodes n k) htk ht hbounds.1
    have hnn : 0 ≤ h (nodes n k) + Real.sqrt γ := add_nonneg (hh_nn _) (Real.sqrt_nonneg _)
    have htle : t - tk ≤ stepSize T n := by linarith [hbounds.2, hdiff]
    nlinarith
  have hsqrt_le : Real.sqrt (ε n) ≤ c * stepSize T n := (div_le_iff₀ hμ).mp (hεc n)
  rw [catchingUpCurve_def]
  dsimp only
  have hnorm_smul : ‖((t - tk) / stepSize T n) •
      (nodes n (k + 1) - nodes n k - ∫ s in tk..tk1, f s (nodes n k))‖ ≤
      ‖nodes n (k + 1) - nodes n k - ∫ s in tk..tk1, f s (nodes n k)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hfrac_nn]
    exact mul_le_of_le_one_left (norm_nonneg _) hfrac_le
  have htri1 := norm_add_le
    (nodes n k + ((t - tk) / stepSize T n) •
      (nodes n (k + 1) - nodes n k - ∫ s in tk..tk1, f s (nodes n k)))
    (∫ s in tk..t, f s (nodes n k))
  have htri2 := norm_add_le (nodes n k)
    (((t - tk) / stepSize T n) •
      (nodes n (k + 1) - nodes n k - ∫ s in tk..tk1, f s (nodes n k)))
  have hK3_nn : 0 ≤ thm1K3 T L_C L_h γ c (h x₀) + c := by
    linarith [thm1K3_pos hT hLC hLh hγ hc (hh_nn x₀)]
  rw [thm1K2_def, thm1K3_def]
  have hstep_le : (L_C + 2 * (h x₀ + L_h * thm1K1 T L_C L_h γ c (h x₀)) +
      2 * Real.sqrt γ + c) * stepSize T n ≤
      T * (L_C + 2 * (h x₀ + L_h * thm1K1 T L_C L_h γ c (h x₀)) + 2 * Real.sqrt γ + c) := by
    rw [thm1K3_def] at hK3_nn
    nlinarith
  nlinarith

/-- Explicit step-increment bound `‖x_n(θ_n(t)) - x_n(δ_n(t))‖ ≤ K₃ μ_n + √ε_n`. -/
theorem thm1_a_iv_le {T L_C L_h γ c : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hε_nn : ∀ n : ℕ, 0 ≤ ε n) (hc : 0 ≤ c)
    (hεc : ∀ n : ℕ, Real.sqrt (ε n) / stepSize T n ≤ c) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) (n : ℕ) (t : ℝ) :
    ‖catchingUpCurve T f nodes n (thetaStep T n t) -
        catchingUpCurve T f nodes n (deltaStep T n t)‖ ≤
      thm1K3 T L_C L_h γ c (h x₀) * stepSize T n + Real.sqrt (ε n) := by
  rw [catchingUpCurve_thetaStep hT, catchingUpCurve_deltaStep hT, thm1K3_def]
  have hk := stepIndex_lt_succ T n t
  have hdiff := norm_node_succ_sub_le hT hC hH2 hH3 hε_nn hx₀ hnodes n _ hk
  have hh := node_h_bound hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n _ hk.le
  nlinarith [stepSize_pos hT n]

/-- Explicit interpolation-error bound `‖x_n(t) - x_n(θ_n(t))‖ ≤ K₄ μ_n + 2 √ε_n`. -/
theorem thm1_a_v_le {T L_C L_h γ c : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hε_nn : ∀ n : ℕ, 0 ≤ ε n) (hc : 0 ≤ c)
    (hεc : ∀ n : ℕ, Real.sqrt (ε n) / stepSize T n ≤ c) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖catchingUpCurve T f nodes n t - catchingUpCurve T f nodes n (thetaStep T n t)‖ ≤
      thm1K4 T L_C L_h γ c (h x₀) * stepSize T n + 2 * Real.sqrt (ε n) := by
  have hh_nn : ∀ x : H, 0 ≤ h x := (hypH2_iff.mp hH2).2.1
  set k := stepIndex T n t
  set tk := gridPoint T n k
  set tk1 := gridPoint T n (k + 1)
  have hk : k < n + 1 := stepIndex_lt_succ T n t
  have hμ : 0 < stepSize T n := stepSize_pos hT n
  have hbounds := deltaStep_le_and_le_thetaStep hT n ht
  rw [deltaStep_def, thetaStep_def] at hbounds
  have hdiff : tk1 - tk = stepSize T n := by
    rw [show tk1 = tk + stepSize T n from gridPoint_succ T n k]; ring
  have hfrac_nn : 0 ≤ (t - tk) / stepSize T n := div_nonneg (sub_nonneg.mpr hbounds.1) hμ.le
  have hfrac_le : (t - tk) / stepSize T n ≤ 1 :=
    (div_le_one hμ).mpr (by linarith [hbounds.2, hdiff])
  have htk : tk ∈ Set.Icc (0 : ℝ) T := gridPoint_mem_Icc hT n k hk.le
  have hh := node_h_bound hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n k hk.le
  have hstep := thm1_a_iv_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n t
  rw [catchingUpCurve_thetaStep hT, catchingUpCurve_deltaStep hT] at hstep
  have htarget := norm_node_sub_target_le hT hC hH2 hH3 hε_nn hx₀ hnodes n k hk
  have htarget' : ‖nodes n (k + 1) - nodes n k - ∫ s in tk..tk1, f s (nodes n k)‖ ≤
      (L_C + h (nodes n k) + Real.sqrt γ) * stepSize T n + Real.sqrt (ε n) := by
    have heq : nodes n (k + 1) - nodes n k - ∫ s in tk..tk1, f s (nodes n k) =
        nodes n (k + 1) - (nodes n k + ∫ s in tk..tk1, f s (nodes n k)) := by abel
    rwa [heq]
  have hI : ‖∫ s in tk..t, f s (nodes n k)‖ ≤
      (h (nodes n k) + Real.sqrt γ) * stepSize T n := by
    have h1 := norm_integral_f_le hH2 hH3 (nodes n k) htk ht hbounds.1
    have hnn : 0 ≤ h (nodes n k) + Real.sqrt γ := add_nonneg (hh_nn _) (Real.sqrt_nonneg _)
    have htle : t - tk ≤ stepSize T n := by linarith [hbounds.2, hdiff]
    nlinarith
  rw [catchingUpCurve_thetaStep hT, catchingUpCurve_def]
  dsimp only
  have hdecomp :
      (nodes n k + ((t - tk) / stepSize T n) •
          (nodes n (k + 1) - nodes n k - ∫ s in tk..tk1, f s (nodes n k)) +
        ∫ s in tk..t, f s (nodes n k)) - nodes n (k + 1) =
      (nodes n k - nodes n (k + 1)) +
        ((t - tk) / stepSize T n) •
          (nodes n (k + 1) - nodes n k - ∫ s in tk..tk1, f s (nodes n k)) +
        ∫ s in tk..t, f s (nodes n k) := by abel
  change ‖(nodes n k + ((t - tk) / stepSize T n) •
      (nodes n (k + 1) - nodes n k - ∫ s in tk..tk1, f s (nodes n k)) +
      ∫ s in tk..t, f s (nodes n k)) - nodes n (k + 1)‖ ≤ _
  rw [hdecomp]
  have htri1 := norm_add_le
    ((nodes n k - nodes n (k + 1)) + ((t - tk) / stepSize T n) •
      (nodes n (k + 1) - nodes n k - ∫ s in tk..tk1, f s (nodes n k)))
    (∫ s in tk..t, f s (nodes n k))
  have htri2 := norm_add_le (nodes n k - nodes n (k + 1))
    (((t - tk) / stepSize T n) •
      (nodes n (k + 1) - nodes n k - ∫ s in tk..tk1, f s (nodes n k)))
  have hnorm_smul : ‖((t - tk) / stepSize T n) •
      (nodes n (k + 1) - nodes n k - ∫ s in tk..tk1, f s (nodes n k))‖ ≤
      ‖nodes n (k + 1) - nodes n k - ∫ s in tk..tk1, f s (nodes n k)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hfrac_nn]
    exact mul_le_of_le_one_left (norm_nonneg _) hfrac_le
  rw [norm_sub_rev (nodes n k) (nodes n (k + 1))] at htri2
  rw [thm1K4_def, thm1K3_def] at *
  nlinarith

/-- Explicit interpolation-error bound relative to `δ_n(t)`:
`‖x_n(t) - x_n(δ_n(t))‖ ≤ (K₃ + K₄) μ_n + 3 √ε_n`. -/
theorem norm_x_sub_x_deltaStep_le {T L_C L_h γ c : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hε_nn : ∀ n : ℕ, 0 ≤ ε n) (hc : 0 ≤ c)
    (hεc : ∀ n : ℕ, Real.sqrt (ε n) / stepSize T n ≤ c) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖catchingUpCurve T f nodes n t - catchingUpCurve T f nodes n (deltaStep T n t)‖ ≤
      (thm1K3 T L_C L_h γ c (h x₀) + thm1K4 T L_C L_h γ c (h x₀)) * stepSize T n +
        3 * Real.sqrt (ε n) := by
  have h4 := thm1_a_iv_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n t
  have h5 := thm1_a_v_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n ht
  have htri : ‖catchingUpCurve T f nodes n t - catchingUpCurve T f nodes n (deltaStep T n t)‖ ≤
      ‖catchingUpCurve T f nodes n t - catchingUpCurve T f nodes n (thetaStep T n t)‖ +
        ‖catchingUpCurve T f nodes n (thetaStep T n t) -
          catchingUpCurve T f nodes n (deltaStep T n t)‖ := by
    have heq : catchingUpCurve T f nodes n t - catchingUpCurve T f nodes n (deltaStep T n t) =
        (catchingUpCurve T f nodes n t - catchingUpCurve T f nodes n (thetaStep T n t)) +
        (catchingUpCurve T f nodes n (thetaStep T n t) -
          catchingUpCurve T f nodes n (deltaStep T n t)) := by abel
    rw [heq]
    exact norm_add_le _ _
  linarith

omit [NormedSpace ℝ H] in
private theorem thm1_setup {T L_C L_h γ : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hε : IsAdmissibleTolerance T ε) :
    ∃ c : ℝ, 0 ≤ c ∧ (∀ n : ℕ, 0 ≤ ε n) ∧
      (∀ n : ℕ, Real.sqrt (ε n) / stepSize T n ≤ c) ∧
      0 ≤ L_C ∧ 0 ≤ L_h ∧ 0 ≤ h x₀ ∧ 0 < γ := by
  obtain ⟨c, hc, hεc⟩ := exists_bound_sqrt_eps_div_stepSize hT hε
  exact ⟨c, hc, fun n ↦ ((isAdmissibleTolerance_iff.mp hε).1 n).le, hεc,
    (isHausdorffLipschitz_iff.mp hC).1, (hypH2_iff.mp hH2).1,
    (hypH2_iff.mp hH2).2.1 x₀, (hypH3_iff.mp hH3).1⟩

/-- Existential form of the uniform node displacement bound. -/
theorem thm1_a_ii {T L_C L_h γ : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hε : IsAdmissibleTolerance T ε) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧
      (∀ n : ℕ, ∀ k ≤ n + 1, ‖nodes n k - x₀‖ ≤ K₁) ∧
      ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖catchingUpCurve T f nodes n (thetaStep T n t) - x₀‖ ≤ K₁ := by
  obtain ⟨c, hc, hε_nn, hεc, hLC, _, hhx0, hγ⟩ := thm1_setup (x₀ := x₀) hT hC hH2 hH3 hε
  refine ⟨thm1K1 T L_C L_h γ c (h x₀),
    (thm1K1_pos hT hLC hγ hc hhx0).le,
    fun n k hk ↦ node_norm_sub_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n k hk,
    fun n t _ ↦ thm1_a_ii_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n t⟩

/-- Existential form of the uniform trajectory bound. -/
theorem thm1_a_iii {T L_C L_h γ : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hε : IsAdmissibleTolerance T ε) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) :
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖catchingUpCurve T f nodes n t‖ ≤ K₂ := by
  obtain ⟨c, hc, hε_nn, hεc, hLC, hLh, hhx0, hγ⟩ := thm1_setup (x₀ := x₀) hT hC hH2 hH3 hε
  exact ⟨thm1K2 T L_C L_h γ c (h x₀) ‖x₀‖,
    (thm1K2_pos hT hLC hLh hγ hc hhx0 (norm_nonneg x₀)).le,
    fun n t ht ↦ thm1_a_iii_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n ht⟩

/-- Existential form of the step-increment bound. -/
theorem thm1_a_iv {T L_C L_h γ : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hε : IsAdmissibleTolerance T ε) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) :
    ∃ K₃ : ℝ, 0 ≤ K₃ ∧ ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖catchingUpCurve T f nodes n (thetaStep T n t) -
          catchingUpCurve T f nodes n (deltaStep T n t)‖ ≤
        K₃ * stepSize T n + Real.sqrt (ε n) := by
  obtain ⟨c, hc, hε_nn, hεc, hLC, hLh, hhx0, hγ⟩ := thm1_setup (x₀ := x₀) hT hC hH2 hH3 hε
  exact ⟨thm1K3 T L_C L_h γ c (h x₀),
    (thm1K3_pos hT hLC hLh hγ hc hhx0).le,
    fun n t _ ↦ thm1_a_iv_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n t⟩

/-- Existential form of the interpolation-error bound. -/
theorem thm1_a_v {T L_C L_h γ : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hε : IsAdmissibleTolerance T ε) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) :
    ∃ K₄ : ℝ, 0 ≤ K₄ ∧ ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖catchingUpCurve T f nodes n t - catchingUpCurve T f nodes n (thetaStep T n t)‖ ≤
        K₄ * stepSize T n + 2 * Real.sqrt (ε n) := by
  obtain ⟨c, hc, hε_nn, hεc, hLC, hLh, hhx0, hγ⟩ := thm1_setup (x₀ := x₀) hT hC hH2 hH3 hε
  exact ⟨thm1K4 T L_C L_h γ c (h x₀),
    (thm1K4_pos hT hLC hLh hγ hc hhx0).le,
    fun n t ht ↦ thm1_a_v_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n ht⟩

/-- Explicit cross-grid distance bound
`d_{C(θ_n(t))}(x_m(t)) ≤ K₅ μ_m + L_C μ_n + 2 √ε_m`. -/
theorem thm1_b_le {T L_C L_h γ c : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hε_nn : ∀ n : ℕ, 0 ≤ ε n) (hc : 0 ≤ c)
    (hεc : ∀ n : ℕ, Real.sqrt (ε n) / stepSize T n ≤ c) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (m n : ℕ) :
    Metric.infDist (catchingUpCurve T f nodes m t) (C (thetaStep T n t)) ≤
      thm1K5 T L_C L_h γ c (h x₀) * stepSize T m + L_C * stepSize T n +
        2 * Real.sqrt (ε m) := by
  have hLC := (isHausdorffLipschitz_iff.mp hC).1
  have hmem : catchingUpCurve T f nodes m (thetaStep T m t) ∈ C (thetaStep T m t) := by
    rw [catchingUpCurve_thetaStep hT, thetaStep_def]
    exact nodes_mem_C hx₀ hnodes m _ (Nat.succ_le_succ (stepIndex_le T m t))
  have htri : Metric.infDist (catchingUpCurve T f nodes m t) (C (thetaStep T n t)) ≤
      Metric.infDist (catchingUpCurve T f nodes m (thetaStep T m t)) (C (thetaStep T n t)) +
        dist (catchingUpCurve T f nodes m t)
          (catchingUpCurve T f nodes m (thetaStep T m t)) :=
    Metric.infDist_le_infDist_add_dist
  have hdC := hC.infDist_le_of_mem (thetaStep_mem_Icc hT n t) (thetaStep_mem_Icc hT m t) hmem
  have habs : |thetaStep T n t - thetaStep T m t| ≤ stepSize T n + stepSize T m := by
    have heq : thetaStep T n t - thetaStep T m t =
        (thetaStep T n t - t) - (thetaStep T m t - t) := by ring
    rw [heq]
    calc |(thetaStep T n t - t) - (thetaStep T m t - t)|
        ≤ |thetaStep T n t - t| + |thetaStep T m t - t| := abs_sub _ _
      _ ≤ stepSize T n + stepSize T m :=
          add_le_add (abs_thetaStep_sub_le hT n ht) (abs_thetaStep_sub_le hT m ht)
  have hdist : dist (catchingUpCurve T f nodes m t)
      (catchingUpCurve T f nodes m (thetaStep T m t)) ≤
      thm1K4 T L_C L_h γ c (h x₀) * stepSize T m + 2 * Real.sqrt (ε m) := by
    rw [dist_eq_norm]
    exact thm1_a_v_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes m ht
  rw [thm1K5_def]
  nlinarith

/-- Cross-grid distance bound to `C(θ_n(t))` with positive constant `K₅`. -/
theorem thm1_b {T L_C L_h γ : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hε : IsAdmissibleTolerance T ε) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) :
    ∃ K₅ : ℝ, 0 < K₅ ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ m n : ℕ,
      Metric.infDist (catchingUpCurve T f nodes m t) (C (thetaStep T n t)) ≤
        K₅ * stepSize T m + L_C * stepSize T n + 2 * Real.sqrt (ε m) := by
  obtain ⟨c, hc, hε_nn, hεc, hLC, hLh, hhx0, hγ⟩ := thm1_setup (x₀ := x₀) hT hC hH2 hH3 hε
  exact ⟨thm1K5 T L_C L_h γ c (h x₀),
    thm1K5_pos hT hLC hLh hγ hc hhx0,
    fun t ht m n ↦ thm1_b_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes ht m n⟩

/-- Distance from `x_n(t)` to `C(t)` bounded by `(K₅ + 2 L_C) μ_n + 2 √ε_n`. -/
theorem infDist_C_catchingUpCurve_le {T L_C L_h γ c : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hε_nn : ∀ n : ℕ, 0 ≤ ε n) (hc : 0 ≤ c)
    (hεc : ∀ n : ℕ, Real.sqrt (ε n) / stepSize T n ≤ c) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Metric.infDist (catchingUpCurve T f nodes n t) (C t) ≤
      (thm1K5 T L_C L_h γ c (h x₀) + 2 * L_C) * stepSize T n + 2 * Real.sqrt (ε n) := by
  have hLC := (isHausdorffLipschitz_iff.mp hC).1
  have h1 := hC.infDist_le_infDist_add ht (thetaStep_mem_Icc hT n t)
    (catchingUpCurve T f nodes n t)
  have h2 := thm1_b_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes ht n n
  have h3 : |t - thetaStep T n t| ≤ stepSize T n := by
    rw [abs_sub_comm]; exact abs_thetaStep_sub_le hT n ht
  nlinarith

end A_Priori_Estimates

section PiecewiseDifferentiability

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Piecewise formula for `catchingUpCurve` on every closed subinterval `[t_k^n, t_{k+1}^n]`. -/
theorem catchingUpCurve_eq_on_Icc {T : ℝ} (hT : 0 < T) (f : ℝ → H → H) (nodes : ℕ → ℕ → H)
    (n k : ℕ) (hk : k < n + 1) {t : ℝ}
    (ht : t ∈ Set.Icc (gridPoint T n k) (gridPoint T n (k + 1))) :
    catchingUpCurve T f nodes n t =
      nodes n k +
        ((t - gridPoint T n k) / stepSize T n) •
          (nodes n (k + 1) - nodes n k -
            ∫ s in gridPoint T n k..gridPoint T n (k + 1), f s (nodes n k)) +
        ∫ s in gridPoint T n k..t, f s (nodes n k) := by
  by_cases hlt : t < gridPoint T n (k + 1)
  · have hidx : stepIndex T n t = k :=
      stepIndex_eq_of_mem_Ico hT n k hk ⟨ht.1, hlt⟩
    rw [catchingUpCurve_def]
    simp only [hidx]
  · have hteq : t = gridPoint T n (k + 1) := le_antisymm ht.2 (not_lt.mp hlt)
    subst hteq
    rw [catchingUpCurve_gridPoint hT f nodes n (k + 1) (Nat.succ_le_of_lt hk)]
    have hsub : gridPoint T n (k + 1) - gridPoint T n k = stepSize T n := by
      rw [gridPoint_succ]; ring
    rw [hsub, div_self (stepSize_pos hT n).ne', one_smul]
    abel

private noncomputable def catchingUpVel (T : ℝ) (f : ℝ → H → H) (nodes : ℕ → ℕ → H) (n : ℕ)
    (t : ℝ) : H :=
  let k := stepIndex T n t
  let tk := gridPoint T n k
  let tk1 := gridPoint T n (k + 1)
  (stepSize T n)⁻¹ •
    (nodes n (k + 1) - nodes n k - ∫ s in tk..tk1, f s (nodes n k)) +
    f t (nodes n k)

private theorem catchingUpVel_ae_eq_on_subinterval {T : ℝ} (hT : 0 < T) (f : ℝ → H → H)
    (nodes : ℕ → ℕ → H) (n k : ℕ) (hk : k < n + 1) {t : ℝ}
    (ht : t ∈ Set.Icc (gridPoint T n k) (gridPoint T n (k + 1))) :
    ∀ᵐ s ∂volume, s ∈ Set.uIoc (gridPoint T n k) t →
      catchingUpVel T f nodes n s =
        (stepSize T n)⁻¹ •
          (nodes n (k + 1) - nodes n k -
            ∫ u in gridPoint T n k..gridPoint T n (k + 1), f u (nodes n k)) +
          f s (nodes n k) := by
  have hne : ∀ᵐ s ∂volume, s ≠ gridPoint T n (k + 1) := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with s hs_ne hsu
  rw [Set.uIoc_of_le ht.1] at hsu
  have hs_lt : s < gridPoint T n (k + 1) :=
    lt_of_le_of_ne (le_trans hsu.2 ht.2) hs_ne
  have hidx : stepIndex T n s = k :=
    stepIndex_eq_of_mem_Ico hT n k hk ⟨hsu.1.le, hs_lt⟩
  simp only [catchingUpVel, hidx]

private theorem intervalIntegrable_catchingUpVel_subinterval {T L_h γ : ℝ} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} (hT : 0 < T) (hH2 : HypH2 T F h L_h) (hH3 : HypH3 T F γ f)
    (nodes : ℕ → ℕ → H) (n k : ℕ) (hk : k < n + 1) :
    IntervalIntegrable (catchingUpVel T f nodes n) volume
      (gridPoint T n k) (gridPoint T n (k + 1)) := by
  have htk := gridPoint_mem_Icc hT n k hk.le
  have htk1 := gridPoint_mem_Icc hT n (k + 1) (Nat.succ_le_of_lt hk)
  have hint_const : IntervalIntegrable
      (fun _ : ℝ ↦ (stepSize T n)⁻¹ •
        (nodes n (k + 1) - nodes n k -
          ∫ u in gridPoint T n k..gridPoint T n (k + 1), f u (nodes n k)))
      volume (gridPoint T n k) (gridPoint T n (k + 1)) :=
    intervalIntegrable_const
  have hint_f : IntervalIntegrable (fun s ↦ f s (nodes n k)) volume
      (gridPoint T n k) (gridPoint T n (k + 1)) :=
    intervalIntegrable_f hH2 hH3 (nodes n k) htk htk1
  have hle : gridPoint T n k ≤ gridPoint T n (k + 1) := by
    rw [gridPoint_succ]; linarith [stepSize_pos hT n]
  have hae := catchingUpVel_ae_eq_on_subinterval hT f nodes n k hk ⟨hle, le_rfl⟩
  exact (hint_const.add hint_f).congr_ae
    (by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hae] with s hs hsu
      exact (hs hsu).symm)

private theorem intervalIntegrable_catchingUpVel_prefix {T L_h γ : ℝ} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} (hT : 0 < T) (hH2 : HypH2 T F h L_h) (hH3 : HypH3 T F γ f)
    (nodes : ℕ → ℕ → H) (n : ℕ) :
    ∀ m ≤ n + 1, IntervalIntegrable (catchingUpVel T f nodes n) volume 0 (gridPoint T n m) := by
  intro m hm
  induction m with
  | zero =>
    rw [gridPoint_zero]
  | succ j ih =>
    exact (ih (Nat.le_of_succ_le hm)).trans
      (intervalIntegrable_catchingUpVel_subinterval hT hH2 hH3 nodes n j (Nat.lt_of_succ_le hm))

private theorem intervalIntegrable_catchingUpVel {T L_h γ : ℝ} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} (hT : 0 < T) (hH2 : HypH2 T F h L_h) (hH3 : HypH3 T F γ f)
    (nodes : ℕ → ℕ → H) (n : ℕ) :
    IntervalIntegrable (catchingUpVel T f nodes n) volume 0 T := by
  have h := intervalIntegrable_catchingUpVel_prefix hT hH2 hH3 nodes n (n + 1) le_rfl
  rwa [gridPoint_succ_self] at h

private theorem integral_catchingUpVel_subinterval [CompleteSpace H] {T L_h γ : ℝ}
    {F : ℝ → H → Set H} {h : H → ℝ} {f : ℝ → H → H} (hT : 0 < T) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (nodes : ℕ → ℕ → H) (n k : ℕ) (hk : k < n + 1) {t : ℝ}
    (ht : t ∈ Set.Icc (gridPoint T n k) (gridPoint T n (k + 1))) :
    ∫ s in gridPoint T n k..t, catchingUpVel T f nodes n s =
      ((t - gridPoint T n k) / stepSize T n) •
        (nodes n (k + 1) - nodes n k -
          ∫ u in gridPoint T n k..gridPoint T n (k + 1), f u (nodes n k)) +
        ∫ s in gridPoint T n k..t, f s (nodes n k) := by
  have hae := catchingUpVel_ae_eq_on_subinterval hT f nodes n k hk ht
  rw [intervalIntegral.integral_congr_ae hae]
  have htk := gridPoint_mem_Icc hT n k hk.le
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) T :=
    ⟨le_trans htk.1 ht.1, le_trans ht.2 (gridPoint_mem_Icc hT n (k + 1) (Nat.succ_le_of_lt hk)).2⟩
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (intervalIntegrable_f hH2 hH3 (nodes n k) htk ht_Icc)]
  rw [intervalIntegral.integral_const, smul_smul, div_eq_mul_inv]

private theorem integral_catchingUpVel_gridPoint [CompleteSpace H] {T L_h γ : ℝ}
    {F : ℝ → H → Set H} {h : H → ℝ} {f : ℝ → H → H} (hT : 0 < T) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (nodes : ℕ → ℕ → H) (n : ℕ) :
    ∀ m ≤ n + 1,
      ∫ s in (0 : ℝ)..gridPoint T n m, catchingUpVel T f nodes n s =
        nodes n m - nodes n 0 := by
  intro m hm
  induction m with
  | zero =>
    simp
  | succ j ih =>
    have hj : j < n + 1 := Nat.lt_of_succ_le hm
    have h1 := intervalIntegrable_catchingUpVel_prefix hT hH2 hH3 nodes n j hj.le
    have h2 := intervalIntegrable_catchingUpVel_subinterval hT hH2 hH3 nodes n j hj
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, ih hj.le]
    have hle : gridPoint T n j ≤ gridPoint T n (j + 1) := by
      rw [gridPoint_succ]; linarith [stepSize_pos hT n]
    rw [integral_catchingUpVel_subinterval hT hH2 hH3 nodes n j hj ⟨hle, le_rfl⟩]
    have hsub : gridPoint T n (j + 1) - gridPoint T n j = stepSize T n := by
      rw [gridPoint_succ]; ring
    rw [hsub, div_self (stepSize_pos hT n).ne', one_smul]
    abel

private theorem catchingUpCurve_eq_add_integral_vel [CompleteSpace H] {T L_h γ : ℝ}
    {F : ℝ → H → Set H} {h : H → ℝ} {f : ℝ → H → H} (hT : 0 < T) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (nodes : ℕ → ℕ → H) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    catchingUpCurve T f nodes n t =
      catchingUpCurve T f nodes n 0 +
        ∫ s in (0 : ℝ)..t, catchingUpVel T f nodes n s := by
  set k := stepIndex T n t
  have hk : k < n + 1 := stepIndex_lt_succ T n t
  have hbounds := deltaStep_le_and_le_thetaStep hT n ht
  rw [deltaStep_def, thetaStep_def] at hbounds
  have h1 := intervalIntegrable_catchingUpVel_prefix hT hH2 hH3 nodes n k hk.le
  have h2_full := intervalIntegrable_catchingUpVel_subinterval hT hH2 hH3 nodes n k hk
  have h2 : IntervalIntegrable (catchingUpVel T f nodes n) volume (gridPoint T n k) t :=
    h2_full.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (by rw [Set.uIcc_of_le (le_trans hbounds.1 hbounds.2)]; exact hbounds))
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  rw [integral_catchingUpVel_gridPoint hT hH2 hH3 nodes n k hk.le]
  rw [integral_catchingUpVel_subinterval hT hH2 hH3 nodes n k hk hbounds]
  rw [catchingUpCurve_eq_on_Icc hT f nodes n k hk hbounds]
  have h0 : catchingUpCurve T f nodes n 0 = nodes n 0 := by
    rw [← gridPoint_zero T n]
    exact catchingUpCurve_gridPoint hT f nodes n 0 (Nat.zero_le _)
  rw [h0]
  abel

private theorem ae_norm_catchingUpVel_le {T L_C L_h γ c : ℝ} {C : ℝ → Set H}
    {F : ℝ → H → Set H} {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H}
    {nodes : ℕ → ℕ → H} (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C)
    (hH2 : HypH2 T F h L_h) (hH3 : HypH3 T F γ f) (hε_nn : ∀ n : ℕ, 0 ≤ ε n) (hc : 0 ≤ c)
    (hεc : ∀ n : ℕ, Real.sqrt (ε n) / stepSize T n ≤ c) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) (n : ℕ) :
    ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
      ‖catchingUpVel T f nodes n t‖ ≤ thm1K6 T L_C L_h γ c (h x₀) := by
  have hall : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
      ∀ k ∈ Finset.range (n + 1), ‖f t (nodes n k)‖ ≤ h (nodes n k) + Real.sqrt γ :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ ae_norm_f_le hH2 hH3 (nodes n k)
  filter_upwards [hall] with t ht
  set k := stepIndex T n t
  have hk : k < n + 1 := stepIndex_lt_succ T n t
  have hμ : 0 < stepSize T n := stepSize_pos hT n
  have htarget := norm_node_sub_target_le hT hC hH2 hH3 hε_nn hx₀ hnodes n k hk
  have htarget' :
      ‖nodes n (k + 1) - nodes n k -
          ∫ s in gridPoint T n k..gridPoint T n (k + 1), f s (nodes n k)‖ ≤
        (L_C + h (nodes n k) + Real.sqrt γ) * stepSize T n + Real.sqrt (ε n) := by
    have heq : nodes n (k + 1) - nodes n k -
        ∫ s in gridPoint T n k..gridPoint T n (k + 1), f s (nodes n k) =
        nodes n (k + 1) - (nodes n k +
          ∫ s in gridPoint T n k..gridPoint T n (k + 1), f s (nodes n k)) := by abel
    rwa [heq]
  have hf_bd := ht k (Finset.mem_range.mpr hk)
  have hh := node_h_bound hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n k hk.le
  have hdiv := hεc n
  have hsmul : ‖(stepSize T n)⁻¹ •
      (nodes n (k + 1) - nodes n k -
        ∫ s in gridPoint T n k..gridPoint T n (k + 1), f s (nodes n k))‖ ≤
      L_C + h (nodes n k) + Real.sqrt γ + c := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ.le)]
    calc (stepSize T n)⁻¹ *
          ‖nodes n (k + 1) - nodes n k -
            ∫ s in gridPoint T n k..gridPoint T n (k + 1), f s (nodes n k)‖
        ≤ (stepSize T n)⁻¹ *
          ((L_C + h (nodes n k) + Real.sqrt γ) * stepSize T n + Real.sqrt (ε n)) :=
            mul_le_mul_of_nonneg_left htarget' (inv_nonneg.mpr hμ.le)
      _ = L_C + h (nodes n k) + Real.sqrt γ + Real.sqrt (ε n) / stepSize T n := by
          field_simp [hμ.ne']
      _ ≤ L_C + h (nodes n k) + Real.sqrt γ + c := by linarith
  have htri : ‖catchingUpVel T f nodes n t‖ ≤
      ‖(stepSize T n)⁻¹ •
        (nodes n (k + 1) - nodes n k -
          ∫ s in gridPoint T n k..gridPoint T n (k + 1), f s (nodes n k))‖ +
      ‖f t (nodes n k)‖ :=
    norm_add_le _ _
  rw [thm1K6_def, thm1K3_def]
  linarith

/-- Absolute continuity of every catching-up approximation `x_n` on `[0, T]`. -/
theorem catchingUpCurve_isAbsolutelyContinuousOn [CompleteSpace H] {T L_h γ : ℝ}
    {F : ℝ → H → Set H} {h : H → ℝ} {f : ℝ → H → H} (hT : 0 < T) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (nodes : ℕ → ℕ → H) (n : ℕ) :
    ODE.IsAbsolutelyContinuousOn (catchingUpCurve T f nodes n) 0 T := by
  rw [ODE.isAbsolutelyContinuousOn_iff]
  exact ⟨catchingUpVel T f nodes n, intervalIntegrable_catchingUpVel hT hH2 hH3 nodes n,
    fun _ ht ↦ catchingUpCurve_eq_add_integral_vel hT hH2 hH3 nodes n ht⟩

/-- Uniform Lipschitz continuity of `x_n` on `[0, T]` with constant `K₆`. -/
theorem catchingUpCurve_lipschitzOnWith [CompleteSpace H] {T L_C L_h γ c : ℝ}
    {C : ℝ → Set H} {F : ℝ → H → Set H} {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H}
    {nodes : ℕ → ℕ → H} (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C)
    (hH2 : HypH2 T F h L_h) (hH3 : HypH3 T F γ f) (hε_nn : ∀ n : ℕ, 0 ≤ ε n) (hc : 0 ≤ c)
    (hεc : ∀ n : ℕ, Real.sqrt (ε n) / stepSize T n ≤ c) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) (n : ℕ) :
    LipschitzOnWith
      ⟨thm1K6 T L_C L_h γ c (h x₀),
        (thm1K6_pos hT (isHausdorffLipschitz_iff.mp hC).1 (hypH2_iff.mp hH2).1
          (hypH3_iff.mp hH3).1 hc ((hypH2_iff.mp hH2).2.1 x₀)).le⟩
      (catchingUpCurve T f nodes n) (Set.Icc (0 : ℝ) T) :=
  ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le
    (intervalIntegrable_catchingUpVel hT hH2 hH3 nodes n)
    (fun _ ht ↦ catchingUpCurve_eq_add_integral_vel hT hH2 hH3 nodes n ht)
    (ae_norm_catchingUpVel_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n)

/-- Almost-everywhere differentiability of `x_n` on each open subinterval `(t_k^n, t_{k+1}^n)`
with the explicit catching-up velocity. -/
theorem catchingUpCurve_ae_hasDerivAt_on_Ioo [CompleteSpace H] {T L_h γ : ℝ}
    {F : ℝ → H → Set H} {h : H → ℝ} {f : ℝ → H → H} (hT : 0 < T) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (nodes : ℕ → ℕ → H) (n k : ℕ) (hk : k < n + 1) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo (gridPoint T n k) (gridPoint T n (k + 1))),
      HasDerivAt (catchingUpCurve T f nodes n)
        ((stepSize T n)⁻¹ •
          (nodes n (k + 1) - nodes n k -
            ∫ s in gridPoint T n k..gridPoint T n (k + 1), f s (nodes n k)) +
          f t (nodes n k)) t := by
  have hae := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le
    (intervalIntegrable_catchingUpVel hT hH2 hH3 nodes n)
    (fun _ ht ↦ catchingUpCurve_eq_add_integral_vel hT hH2 hH3 nodes n ht)
  have hsub : Set.Ioo (gridPoint T n k) (gridPoint T n (k + 1)) ⊆ Set.Icc (0 : ℝ) T := by
    intro t ht
    exact ⟨le_trans (gridPoint_mem_Icc hT n k hk.le).1 ht.1.le,
      le_trans ht.2.le (gridPoint_mem_Icc hT n (k + 1) (Nat.succ_le_of_lt hk)).2⟩
  have hae_oo := ae_restrict_of_ae_restrict_of_subset hsub hae
  filter_upwards [hae_oo, ae_restrict_mem measurableSet_Ioo] with t ht_deriv ht_oo
  have hidx : stepIndex T n t = k :=
    stepIndex_eq_of_mem_Ico hT n k hk ⟨ht_oo.1.le, ht_oo.2⟩
  simpa only [catchingUpVel, hidx] using ht_deriv

/-- Almost-everywhere derivative formula for `x_n` on `[0, T]`. -/
theorem catchingUpCurve_ae_deriv_formula [CompleteSpace H] {T L_h γ : ℝ}
    {F : ℝ → H → Set H} {h : H → ℝ} {f : ℝ → H → H} (hT : 0 < T) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (nodes : ℕ → ℕ → H) (n : ℕ) :
    ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
      deriv (catchingUpCurve T f nodes n) t =
        (stepSize T n)⁻¹ •
          (nodes n (stepIndex T n t + 1) - nodes n (stepIndex T n t) -
            ∫ s in deltaStep T n t..thetaStep T n t, f s (nodes n (stepIndex T n t))) +
          f t (nodes n (stepIndex T n t)) := by
  have hae := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le
    (intervalIntegrable_catchingUpVel hT hH2 hH3 nodes n)
    (fun _ ht ↦ catchingUpCurve_eq_add_integral_vel hT hH2 hH3 nodes n ht)
  filter_upwards [hae] with t ht
  simpa only [catchingUpVel, deltaStep_def, thetaStep_def] using ht.deriv

/-- Explicit uniform a.e. derivative norm bound `‖ẋ_n(t)‖ ≤ K₆` on `[0, T]`. -/
theorem thm1_c_le [CompleteSpace H] {T L_C L_h γ c : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hε_nn : ∀ n : ℕ, 0 ≤ ε n) (hc : 0 ≤ c)
    (hεc : ∀ n : ℕ, Real.sqrt (ε n) / stepSize T n ≤ c) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) (n : ℕ) :
    ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
      ‖deriv (catchingUpCurve T f nodes n) t‖ ≤ thm1K6 T L_C L_h γ c (h x₀) := by
  have hae_d := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le
    (intervalIntegrable_catchingUpVel hT hH2 hH3 nodes n)
    (fun _ ht ↦ catchingUpCurve_eq_add_integral_vel hT hH2 hH3 nodes n ht)
  have hae_n := ae_norm_catchingUpVel_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n
  filter_upwards [hae_d, hae_n] with t hd hn
  rwa [hd.deriv]

/-- Uniform a.e. velocity bound `‖ẋ_n(t)‖ ≤ K₆` on `[0, T]` with positive constant `K₆`. -/
theorem thm1_c [CompleteSpace H] {T L_C L_h γ : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hε : IsAdmissibleTolerance T ε) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) :
    ∃ K₆ : ℝ, 0 < K₆ ∧ ∀ n : ℕ,
      ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
        ‖deriv (catchingUpCurve T f nodes n) t‖ ≤ K₆ := by
  obtain ⟨c, hc, hε_nn, hεc, hLC, hLh, hhx0, hγ⟩ := thm1_setup (x₀ := x₀) hT hC hH2 hH3 hε
  exact ⟨thm1K6 T L_C L_h γ c (h x₀),
    thm1K6_pos hT hLC hLh hγ hc hhx0,
    fun n ↦ thm1_c_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n⟩

/-- Bundled uniform constants and a priori bounds for the catching-up algorithm with approximate
projections, providing all estimates simultaneously for downstream convergence proofs. -/
theorem thm1_constants [CompleteSpace H] {T L_C L_h γ : ℝ} {C : ℝ → Set H} {F : ℝ → H → Set H}
    {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hC : IsHausdorffLipschitz T L_C C) (hH2 : HypH2 T F h L_h)
    (hH3 : HypH3 T F γ f) (hε : IsAdmissibleTolerance T ε) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes) :
    ∃ c K₁ K₂ K₃ K₄ K₅ K₆ : ℝ,
      0 ≤ c ∧ 0 < K₁ ∧ 0 < K₂ ∧ 0 < K₃ ∧ 0 < K₄ ∧ 0 < K₅ ∧ 0 < K₆ ∧
      (∀ n : ℕ, Real.sqrt (ε n) / stepSize T n ≤ c) ∧
      (∀ n : ℕ, ∀ k ≤ n + 1, ‖nodes n k - x₀‖ ≤ K₁) ∧
      (∀ n : ℕ, ∀ k ≤ n + 1, h (nodes n k) ≤ h x₀ + L_h * K₁) ∧
      (∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖catchingUpCurve T f nodes n (thetaStep T n t) - x₀‖ ≤ K₁) ∧
      (∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T, ‖catchingUpCurve T f nodes n t‖ ≤ K₂) ∧
      (∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖catchingUpCurve T f nodes n (thetaStep T n t) -
            catchingUpCurve T f nodes n (deltaStep T n t)‖ ≤
          K₃ * stepSize T n + Real.sqrt (ε n)) ∧
      (∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖catchingUpCurve T f nodes n t - catchingUpCurve T f nodes n (thetaStep T n t)‖ ≤
          K₄ * stepSize T n + 2 * Real.sqrt (ε n)) ∧
      (∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
        ‖catchingUpCurve T f nodes n t - catchingUpCurve T f nodes n (deltaStep T n t)‖ ≤
          (K₃ + K₄) * stepSize T n + 3 * Real.sqrt (ε n)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ m n : ℕ,
        Metric.infDist (catchingUpCurve T f nodes m t) (C (thetaStep T n t)) ≤
          K₅ * stepSize T m + L_C * stepSize T n + 2 * Real.sqrt (ε m)) ∧
      (∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
        Metric.infDist (catchingUpCurve T f nodes n t) (C t) ≤
          (K₅ + 2 * L_C) * stepSize T n + 2 * Real.sqrt (ε n)) ∧
      (∀ n : ℕ, ODE.IsAbsolutelyContinuousOn (catchingUpCurve T f nodes n) 0 T) ∧
      (∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
        ‖deriv (catchingUpCurve T f nodes n) t‖ ≤ K₆) := by
  obtain ⟨c, hc, hε_nn, hεc, hLC, hLh, hhx0, hγ⟩ := thm1_setup (x₀ := x₀) hT hC hH2 hH3 hε
  refine ⟨c, thm1K1 T L_C L_h γ c (h x₀), thm1K2 T L_C L_h γ c (h x₀) ‖x₀‖,
    thm1K3 T L_C L_h γ c (h x₀), thm1K4 T L_C L_h γ c (h x₀),
    thm1K5 T L_C L_h γ c (h x₀), thm1K6 T L_C L_h γ c (h x₀),
    hc,
    thm1K1_pos hT hLC hγ hc hhx0,
    thm1K2_pos hT hLC hLh hγ hc hhx0 (norm_nonneg x₀),
    thm1K3_pos hT hLC hLh hγ hc hhx0,
    thm1K4_pos hT hLC hLh hγ hc hhx0,
    thm1K5_pos hT hLC hLh hγ hc hhx0,
    thm1K6_pos hT hLC hLh hγ hc hhx0,
    hεc,
    fun n k hk ↦ node_norm_sub_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n k hk,
    fun n k hk ↦ node_h_bound hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n k hk,
    fun n t _ ↦ thm1_a_ii_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n t,
    fun n t ht ↦ thm1_a_iii_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n ht,
    fun n t _ ↦ thm1_a_iv_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n t,
    fun n t ht ↦ thm1_a_v_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n ht,
    fun n t ht ↦ norm_x_sub_x_deltaStep_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n ht,
    fun t ht m n ↦ thm1_b_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes ht m n,
    fun n t ht ↦ infDist_C_catchingUpCurve_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n ht,
    fun n ↦ catchingUpCurve_isAbsolutelyContinuousOn hT hH2 hH3 nodes n,
    fun n ↦ thm1_c_le hT hC hH2 hH3 hε_nn hc hεc hx₀ hnodes n⟩

end PiecewiseDifferentiability

end

end Papers.arxiv_2308_08093
