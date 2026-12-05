module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragičević, Xiao Tang,
   "Parameterized shadowing for nonautonomous dynamics", arXiv:2302.12603,
   https://arxiv.org/abs/2302.12603, DOI: https://doi.org/10.1016/j.jmaa.2023.127584. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12603.ContinuousRegularity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Continuous-Time Examples, Infinite-Dimensional Witness, and Counterexamples

Formalizes Sections 3.2–3.3 of `arXiv:2302.12603` (`\label{y-differ}` and Section 3.3 slow-growth
non-hyperbolic dynamics), an infinite-dimensional Banach-space witness on
`(ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)`, and formal witnesses for the continuous-time statement discrepancies
recorded in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2302_12603.example1Gen`, `Papers.arxiv_2302_12603.example1Nonlin`,
  `Papers.arxiv_2302_12603.example1Approx`, `Papers.arxiv_2302_12603.example1_dichotomy`,
  `Papers.arxiv_2302_12603.example1_residual_eq`,
  `Papers.arxiv_2302_12603.example1_contDiffOn_odeShadowedSol`.
- `Papers.arxiv_2302_12603.InfDimState`, `Papers.arxiv_2302_12603.infDimWitnessGen`,
  `Papers.arxiv_2302_12603.infDimWitnessProj`, `Papers.arxiv_2302_12603.infDimWitnessNonlin`,
  `Papers.arxiv_2302_12603.infDimWitnessApprox`,
  `Papers.arxiv_2302_12603.infDimWitness_contDiffOn_odeShadowedSol`.
- `Papers.arxiv_2302_12603.IsSlowGrowthRate`, `Papers.arxiv_2302_12603.slowGrowthGen`,
  `Papers.arxiv_2302_12603.slowGrowth_linearODEEvol`,
  `Papers.arxiv_2302_12603.slowGrowth_hasNoNonzeroBoundedLinearODESol`,
  `Papers.arxiv_2302_12603.slowGrowth_norm_odeGreenKernel_le_one`,
  `Papers.arxiv_2302_12603.slowGrowth_contractionConst_lt_one`,
  `Papers.arxiv_2302_12603.ratGrowthRate`,
  `Papers.arxiv_2302_12603.isSlowGrowthRate_ratGrowthRate`,
  `Papers.arxiv_2302_12603.not_hasODEExponentialDichotomy_ratGrowth`,
  `Papers.arxiv_2302_12603.example2_paper_approx_violates_locBound`,
  `Papers.arxiv_2302_12603.example2Repaired_contDiffOn_odeShadowedSol`.
- `Papers.arxiv_2302_12603.lemma5CounterexNonlin`,
  `Papers.arxiv_2302_12603.lemma5Counterex_satisfies_hyps`,
  `Papers.arxiv_2302_12603.lemma5Counterex_violates_topOrder`.
- `Papers.arxiv_2302_12603.remark1CounterexSet`,
  `Papers.arxiv_2302_12603.remark1CounterexNonlin`,
  `Papers.arxiv_2302_12603.remark1Counterex_violates_global_firstDeriv`,
  `Papers.arxiv_2302_12603.remark1Counterex_contDiffOn_odeShadowedSol`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.12603`) Section 3.1
(Remark lines 267–269 and `\label{estimate-high-deriva}`, lines 616–654), Section 3.2 Example 1
(`\label{y-differ}`, lines 873–903), and Section 3.3 Example 2 (lines 905–950).

## Formalization notes

See `README.md#formalization-notes` for (1) the top-order $i = k + 1$ Lipschitz vs. boundedness
distinction in `\label{estimate-high-deriva}` (`lemma5Counterex_violates_topOrder`), (2) the
unboundedness of $\partial_\lambda y_\lambda$ for $y_\lambda(t) = \lambda / (2 \rho(t))$ as
$t \to -\infty$ in Section 3.3 (`example2_paper_approx_violates_locBound` and
`example2Repaired_contDiffOn_odeShadowedSol`), and (3) the local vs. global $i = 1$ bound for
constant $y_\lambda$ in the Section 3.1 remark (`remark1Counterex_violates_global_firstDeriv` and
`remark1Counterex_contDiffOn_odeShadowedSol`).
-/

public section
noncomputable section

namespace Papers.arxiv_2302_12603

open BoundedContinuousFunction Dynamics Filter Function MeasureTheory Set
open scoped ContDiff NNReal Topology

/-! ### 1. Shared calculus helpers -/

section SharedHelpers
private lemma iteratedFDeriv_clm_eq_zero {Z₁ Z₂ : Type*}
    [NormedAddCommGroup Z₁] [NormedSpace ℝ Z₁] [NormedAddCommGroup Z₂] [NormedSpace ℝ Z₂]
    (L : Z₁ →L[ℝ] Z₂) {i : ℕ} (hi : 2 ≤ i) (x : Z₁) : iteratedFDeriv ℝ i L x = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  exact L.iteratedFDeriv_add_two j x
private lemma iteratedFDeriv_smul_id_eq_zero {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (v : Z) {i : ℕ} (hi : 2 ≤ i) (lam : ℝ) :
    iteratedFDeriv ℝ i (fun μ : ℝ ↦ μ • v) lam = 0 := by
  have hlin : (fun μ : ℝ ↦ μ • v) =
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v : ℝ → Z) := by ext μ; simp
  rw [hlin]; exact iteratedFDeriv_clm_eq_zero _ hi lam
private lemma norm_iteratedFDeriv_one_smul_id {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (v : Z) (lam : ℝ) :
    ‖iteratedFDeriv ℝ 1 (fun μ : ℝ ↦ μ • v) lam‖ = ‖v‖ := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one]
  have hd : HasDerivAt (fun μ : ℝ ↦ μ • v) ((1 : ℝ) • v) lam := (hasDerivAt_id lam).smul_const v
  rw [hd.deriv, one_smul]
private lemma mixedPartialFDeriv_of_fst_linear {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (v : Z) (a b : ℕ) (hge : 2 ≤ a + b) (lam : ℝ)
    (x : Z) : mixedPartialFDeriv a b (fun p : ℝ × Z ↦ p.1 • v) lam x = 0 := by
  rw [mixedPartialFDeriv_def]
  rcases eq_or_ne b 0 with rfl | hb
  · have hlin : (fun μ : ℝ ↦ iteratedFDeriv ℝ 0 (fun _ : Z ↦ μ • v) x) =
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 ↦ Z) v) : ℝ → _) := by
      ext μ u; simp
    rw [hlin]; exact iteratedFDeriv_clm_eq_zero _ (by omega) lam
  · have hzero : (fun μ : ℝ ↦ iteratedFDeriv ℝ b (fun _ : Z ↦ μ • v) x) =
        fun _ : ℝ ↦ (0 : Z [×b]→L[ℝ] Z) := by
      ext μ u; rw [iteratedFDeriv_const_of_ne hb]; rfl
    rw [hzero]
    rcases eq_or_ne a 0 with rfl | ha
    · ext u; simp
    · exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := ℝ) ha (0 : Z [×b]→L[ℝ] Z)) lam
private lemma iteratedFDeriv_sub_linear_eq {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {A₀ : Z →L[ℝ] Z} {S : Set ℝ} (hS : IsOpen S)
    {F : ℝ × Z → Z} {y₀ w₀ : ℝ → Z} {k i : ℕ} (hik : i ≤ k + 1) {lam : ℝ} (hlam : lam ∈ S)
    (hF_cd : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) F (S ×ˢ univ))
    (hy_cd : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) y₀ S)
    (hw_cd : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) w₀ S) :
    iteratedFDeriv ℝ i w₀ lam - A₀.compContinuousMultilinearMap (iteratedFDeriv ℝ i y₀ lam) -
      iteratedFDeriv ℝ i (fun μ ↦ F (μ, y₀ μ)) lam =
      iteratedFDeriv ℝ i (fun μ ↦ w₀ μ - A₀ (y₀ μ) - F (μ, y₀ μ)) lam := by
  have hy_at : ContDiffAt ℝ (i : ℕ∞) y₀ lam :=
    (hy_cd.contDiffAt (hS.mem_nhds hlam)).of_le (by norm_cast)
  have hw_at : ContDiffAt ℝ (i : ℕ∞) w₀ lam :=
    (hw_cd.contDiffAt (hS.mem_nhds hlam)).of_le (by norm_cast)
  have hAy_at : ContDiffAt ℝ (i : ℕ∞) (fun μ ↦ A₀ (y₀ μ)) lam :=
    A₀.contDiff.contDiffAt.comp lam hy_at
  have hFy_at : ContDiffAt ℝ (i : ℕ∞) (fun μ ↦ F (μ, y₀ μ)) lam :=
    ((hF_cd.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hlam, mem_univ _⟩)).of_le
      (by norm_cast)).comp lam (contDiffAt_id.prodMk hy_at)
  have h1 := iteratedFDeriv_sub_apply (f := fun μ ↦ w₀ μ - A₀ (y₀ μ))
    (g := fun μ ↦ F (μ, y₀ μ)) (hw_at.sub hAy_at) hFy_at
  have h2 := iteratedFDeriv_sub_apply (f := w₀) (g := fun μ ↦ A₀ (y₀ μ)) hw_at hAy_at
  have h3 := A₀.iteratedFDeriv_comp_left hy_at (le_rfl : (i : ℕ∞ω) ≤ (i : ℕ∞))
  change iteratedFDeriv ℝ i (fun μ ↦ w₀ μ - A₀ (y₀ μ) - F (μ, y₀ μ)) lam = _ at h1
  change iteratedFDeriv ℝ i (fun μ ↦ w₀ μ - A₀ (y₀ μ)) lam = _ at h2
  change iteratedFDeriv ℝ i (fun μ ↦ A₀ (y₀ μ)) lam = _ at h3
  rw [h1, h2, h3]
private lemma integrable_and_integral_exp_neg_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun s : ℝ ↦ Real.exp (-a * |s|)) ∧ ∫ s : ℝ, Real.exp (-a * |s|) = 2 / a := by
  have hiic : EqOn (fun s : ℝ ↦ Real.exp (-a * |s|)) (fun s : ℝ ↦ Real.exp (a * s)) (Iic 0) :=
    fun s hs ↦ by dsimp only; rw [abs_of_nonpos hs]; ring_nf
  have hioi : EqOn (fun s : ℝ ↦ Real.exp (-a * |s|)) (fun s : ℝ ↦ Real.exp (-a * s)) (Ioi 0) :=
    fun s hs ↦ by dsimp only; rw [abs_of_pos hs]
  have hint : Integrable (fun s : ℝ ↦ Real.exp (-a * |s|)) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact ((integrableOn_congr_fun hiic measurableSet_Iic).mpr
      (integrableOn_exp_mul_Iic ha 0)).union
      ((integrableOn_congr_fun hioi measurableSet_Ioi).mpr
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0))
  refine ⟨hint, ?_⟩
  rw [← integral_add_compl measurableSet_Iic hint, compl_Iic,
    setIntegral_congr_fun measurableSet_Iic hiic, setIntegral_congr_fun measurableSet_Ioi hioi,
    integral_exp_mul_Iic ha 0, integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0]
  simp only [mul_zero, Real.exp_zero]; ring
end SharedHelpers

/-! ### 2. Scalar sinusoidal Hyers–Ulam example (`\label{y-differ}`) -/
section Example1
/-- Scalar autonomous generator $A(t) = -\mathrm{Id}$ on $\mathbb{R}$. -/
def example1Gen : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ -(ContinuousLinearMap.id ℝ ℝ)
/-- Parameterized sinusoidal forcing $f_\lambda(t, x) = \lambda \sin t$. -/
def example1Nonlin : ℝ → ℝ × ℝ → ℝ := fun lam p ↦ lam * Real.sin p.1
/-- Trigonometric pseudo-trajectory $y_\lambda(t) = \frac{\lambda}{2}(\sin t - \cos t) +
\frac{\lambda \varepsilon_0}{2}(\sin t + \cos t)$. -/
def example1Approx (ε₀ : ℝ) : ℝ → ℝ → ℝ :=
  fun lam t ↦ lam / 2 * (Real.sin t - Real.cos t) + lam * ε₀ / 2 * (Real.sin t + Real.cos t)

/-- The scalar linear ODE $x'(t) = -x(t)$ admits an exponential dichotomy with $P(t) = \mathrm{Id}$
and $D = \rho = 1$. -/
theorem example1_dichotomy :
    HasODEExponentialDichotomy example1Gen (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) 1 1 := by
  let T : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun t s ↦ Real.exp (-(t - s)) • ContinuousLinearMap.id ℝ ℝ
  have hT_evol : IsLinearODEEvol example1Gen T := by
    refine ⟨fun t ↦ ContinuousLinearMap.ext fun x ↦ by simp [T], fun t s ↦ ?_⟩
    have hd : HasDerivAt (fun τ ↦ Real.exp (-(τ - s))) (-Real.exp (-(t - s))) t := by
      simpa using (((hasDerivAt_id t).sub_const s).neg).exp
    exact (hd.smul_const (ContinuousLinearMap.id ℝ ℝ)).congr_deriv
      (ContinuousLinearMap.ext fun x ↦ by simp [example1Gen, T])
  have hTeq : linearODEEvol example1Gen = T := (hT_evol.eq_linearODEEvol continuous_const).symm
  refine ⟨zero_lt_one, zero_lt_one, fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl,
    fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl, fun t s ↦ ?_⟩
  by_cases hst : s ≤ t
  · rw [odeGreenKernel_of_le _ _ hst, hTeq, ContinuousLinearMap.comp_id, one_mul, neg_one_mul,
      abs_of_nonneg (sub_nonneg.mpr hst), norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      ContinuousLinearMap.norm_id, mul_one]
  · rw [odeGreenKernel_of_lt _ _ (lt_of_not_ge hst), sub_self, ContinuousLinearMap.comp_zero,
      neg_zero, norm_zero]; positivity

/-- Exact time derivative of `example1Approx ε₀ lam`. -/
theorem example1Approx_hasDerivAt (ε₀ lam t : ℝ) :
    HasDerivAt (example1Approx ε₀ lam)
      (lam / 2 * (Real.cos t + Real.sin t) + lam * ε₀ / 2 * (Real.cos t - Real.sin t)) t :=
  (((Real.hasDerivAt_sin t).sub (Real.hasDerivAt_cos t)).congr_deriv
    (sub_neg_eq_add _ _) |>.const_mul (lam / 2)).add
    (((Real.hasDerivAt_sin t).add (Real.hasDerivAt_cos t)).congr_deriv
      (sub_eq_add_neg _ _).symm |>.const_mul (lam * ε₀ / 2))

/-- Exact residual identity $y_\lambda'(t) + y_\lambda(t) - f_\lambda(t, y_\lambda(t)) =
\lambda \varepsilon_0 \cos t$. -/
theorem example1_residual_eq (ε₀ lam t : ℝ) :
    deriv (example1Approx ε₀ lam) t - example1Gen t (example1Approx ε₀ lam t) -
      example1Nonlin lam (t, example1Approx ε₀ lam t) = lam * ε₀ * Real.cos t := by
  rw [(example1Approx_hasDerivAt ε₀ lam t).deriv]
  simp only [example1Gen, example1Approx, example1Nonlin, neg_apply, ContinuousLinearMap.id_apply]
  ring

/-- For every $\varepsilon_0 > 0$, $k \ge 1$, and $t \in \mathbb{R}$, the shadowed solution map
$\lambda \mapsto x_\lambda(t)$ associated with `example1Approx ε₀` is $C^k$ on $(0, 1)$. -/
theorem example1_contDiffOn_odeShadowedSol {ε₀ : ℝ} (hε₀ : 0 < ε₀) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    ContDiffOn ℝ (k : ℕ∞)
      (fun lam ↦ odeShadowedSol example1Gen (fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
        example1Nonlin (example1Approx ε₀) lam t) (Ioo 0 1) := by
  have hy_lin : ∀ τ : ℝ, (fun lam : ℝ ↦ example1Approx ε₀ lam τ) =
      fun lam : ℝ ↦ lam • ((Real.sin τ - Real.cos τ) / 2 + ε₀ * (Real.sin τ + Real.cos τ) / 2) :=
    fun τ ↦ funext fun lam ↦ by simp only [example1Approx, smul_eq_mul]; ring
  have hy'_lin : ∀ τ : ℝ, (fun lam : ℝ ↦ deriv (example1Approx ε₀ lam) τ) =
      fun lam : ℝ ↦ lam • ((Real.cos τ + Real.sin τ) / 2 + ε₀ * (Real.cos τ - Real.sin τ) / 2) :=
    fun τ ↦ funext fun lam ↦ by
      rw [(example1Approx_hasDerivAt ε₀ lam τ).deriv]; simp only [smul_eq_mul]; ring
  have hres_lin : ∀ τ : ℝ, (fun lam : ℝ ↦ deriv (example1Approx ε₀ lam) τ -
      example1Gen τ (example1Approx ε₀ lam τ) - example1Nonlin lam (τ, example1Approx ε₀ lam τ)) =
      fun lam : ℝ ↦ lam • (ε₀ * Real.cos τ) := fun τ ↦ funext fun lam ↦ by
    rw [example1_residual_eq]; simp only [smul_eq_mul]; ring
  have hF_cd : ∀ τ : ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞)
      (fun p : ℝ × ℝ ↦ example1Nonlin p.1 (τ, p.2)) (Ioo (0 : ℝ) 1 ×ˢ univ) := fun τ ↦
    (contDiff_fst.mul (contDiff_const (c := Real.sin τ))).contDiffOn
  have hy_cd : ∀ τ : ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞)
      (fun lam ↦ example1Approx ε₀ lam τ) (Ioo 0 1) := fun τ ↦ by
    rw [hy_lin τ]; exact (contDiff_id.smul contDiff_const).contDiffOn
  have hy'_cd : ∀ τ : ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞)
      (fun lam ↦ deriv (example1Approx ε₀ lam) τ) (Ioo 0 1) := fun τ ↦ by
    rw [hy'_lin τ]; exact (contDiff_id.smul contDiff_const).contDiffOn
  refine contDiffOn_odeShadowedSol_of_exponentialDichotomy (A := example1Gen)
    (P := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (f := example1Nonlin) (y := example1Approx ε₀)
    isOpen_Ioo hk continuous_const example1_dichotomy
    (fun lam _ ↦ continuous_const.mul (Real.continuous_sin.comp continuous_fst))
    le_rfl (fun _ _ _ _ _ ↦ by simp [example1Nonlin]) (by norm_num) hε₀
    (fun lam _ τ ↦ (example1Approx_hasDerivAt ε₀ lam τ).differentiableAt)
    (fun lam hlam τ ↦ ?_) hε₀ hF_cd (fun i j hi2 _ hji lam _ τ x ↦ ?_) hy_cd hy'_cd
    (fun i hi1 hik τ lam hlam ↦ ?_) (fun lam₀ hlam₀ ↦ ?_) t
  · rw [example1_residual_eq, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hlam.1, abs_of_pos hε₀]
    calc lam * ε₀ * |Real.cos τ| ≤ 1 * ε₀ * 1 := by
          gcongr; exacts [hlam.2.le, Real.abs_cos_le_one τ]
      _ = ε₀ := by ring
  · have hfeq : (fun p : ℝ × ℝ ↦ example1Nonlin p.1 (τ, p.2)) = fun p : ℝ × ℝ ↦ p.1 • Real.sin τ :=
      funext fun p ↦ by simp [example1Nonlin]
    rw [hfeq, mixedPartialFDeriv_of_fst_linear (Real.sin τ) (i - j) j (by omega) lam x, norm_zero]
    exact hε₀.le
  · rw [iteratedFDeriv_sub_linear_eq isOpen_Ioo hik hlam (hF_cd τ) (hy_cd τ) (hy'_cd τ), hres_lin τ]
    rcases eq_or_ne i 1 with rfl | hi_ne1
    · rw [norm_iteratedFDeriv_one_smul_id, Real.norm_eq_abs, abs_mul, abs_of_pos hε₀]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one τ) hε₀.le).trans_eq (mul_one _)
    · rw [iteratedFDeriv_smul_id_eq_zero _ (by omega), norm_zero]; exact hε₀.le
  · refine ⟨2 + ε₀, by linarith, Ioo 0 1, isOpen_Ioo.mem_nhds hlam₀, fun lam _ i hi1 _ τ ↦ ?_⟩
    rw [hy_lin τ]
    rcases eq_or_ne i 1 with rfl | hi_ne1
    · rw [norm_iteratedFDeriv_one_smul_id, Real.norm_eq_abs]
      have hs := Real.abs_sin_le_one τ; have hc := Real.abs_cos_le_one τ
      calc |(Real.sin τ - Real.cos τ) / 2 + ε₀ * (Real.sin τ + Real.cos τ) / 2|
          ≤ |(Real.sin τ - Real.cos τ) / 2| + |ε₀ * (Real.sin τ + Real.cos τ) / 2| := abs_add_le _ _
        _ = |Real.sin τ - Real.cos τ| / 2 + ε₀ * |Real.sin τ + Real.cos τ| / 2 := by
            rw [abs_div, abs_div, abs_mul, abs_of_pos hε₀, abs_of_pos (zero_lt_two (α := ℝ))]
        _ ≤ (1 + 1) / 2 + ε₀ * (1 + 1) / 2 := by
            gcongr; exacts [(abs_sub _ _).trans (add_le_add hs hc),
              (abs_add_le _ _).trans (add_le_add hs hc)]
        _ ≤ 2 + ε₀ := by linarith
    · rw [iteratedFDeriv_smul_id_eq_zero _ (by omega), norm_zero]; linarith
end Example1

/-! ### 3. Infinite-dimensional Banach-space witness on `(ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)` -/
section InfiniteDimWitness
/-- Canonical infinite-dimensional Banach state space $X = (\mathbb{N} \to_b \mathbb{R}) \times
(\mathbb{N} \to_b \mathbb{R})$. -/
abbrev InfDimState : Type := (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)
/-- Two-sided hyperbolic generator $(u, v) \mapsto (-u, v)$ on `InfDimState`. -/
def infDimWitnessGen : ℝ → InfDimState →L[ℝ] InfDimState :=
  fun _ ↦ (-(ContinuousLinearMap.fst ℝ (ℕ →ᵇ ℝ) (ℕ →ᵇ ℝ))).prod
    (ContinuousLinearMap.snd ℝ (ℕ →ᵇ ℝ) (ℕ →ᵇ ℝ))
/-- Dichotomy projection $(u, v) \mapsto (u, 0)$ on `InfDimState`. -/
def infDimWitnessProj : ℝ → InfDimState →L[ℝ] InfDimState :=
  fun _ ↦ (ContinuousLinearMap.fst ℝ (ℕ →ᵇ ℝ) (ℕ →ᵇ ℝ)).prod 0
/-- Unit direction $e_0 = (1, 1) \in (\mathbb{N} \to_b \mathbb{R}) \times
(\mathbb{N} \to_b \mathbb{R})$. -/
def infDimWitnessDir : InfDimState :=
  (BoundedContinuousFunction.const ℕ (1 : ℝ), BoundedContinuousFunction.const ℕ (1 : ℝ))
/-- Parameterized nonlinearity $f_\lambda(t, x) = (\lambda \sin t) \cdot e_0$ on `InfDimState`. -/
def infDimWitnessNonlin : ℝ → ℝ × InfDimState → InfDimState :=
  fun lam p ↦ (lam * Real.sin p.1) • infDimWitnessDir
/-- Nonzero pseudo-trajectory $y_\lambda(t) = (\lambda \cos t) \cdot e_0$ on `InfDimState`. -/
def infDimWitnessApprox : ℝ → ℝ → InfDimState :=
  fun lam t ↦ (lam * Real.cos t) • infDimWitnessDir
private lemma norm_const_nat_one : ‖BoundedContinuousFunction.const ℕ (1 : ℝ)‖ = 1 := by
  refine le_antisymm ((BoundedContinuousFunction.norm_le zero_le_one).mpr fun _ ↦ by simp) ?_
  have h := (BoundedContinuousFunction.const ℕ (1 : ℝ)).norm_coe_le_norm 0
  rw [BoundedContinuousFunction.const_apply, norm_one] at h; exact h
private lemma norm_infDimWitnessDir : ‖infDimWitnessDir‖ = 1 := by
  change max ‖BoundedContinuousFunction.const ℕ (1 : ℝ)‖
    ‖BoundedContinuousFunction.const ℕ (1 : ℝ)‖ = 1
  rw [norm_const_nat_one, max_self]

/-- Non-vacuity witness on the genuine infinite-dimensional Banach space
$(\mathbb{N} \to_b \mathbb{R}) \times (\mathbb{N} \to_b \mathbb{R})$: for every $k \ge 1$ and
$t \in \mathbb{R}$, $\lambda \mapsto x_\lambda(t)$ is $C^k$ on $(-1, 1)$ with nonzero hyperbolic
generator, nonzero nonlinearity, and nonzero pseudo-trajectory. -/
theorem infDimWitness_contDiffOn_odeShadowedSol {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    ContDiffOn ℝ (k : ℕ∞)
      (fun lam ↦ odeShadowedSol infDimWitnessGen infDimWitnessProj
        infDimWitnessNonlin infDimWitnessApprox lam t) (Ioo (-1 : ℝ) 1) := by
  have hdich : HasODEExponentialDichotomy infDimWitnessGen infDimWitnessProj 1 1 :=
    hasODEExponentialDichotomy_prodMap_neg_id_id (X := ℕ →ᵇ ℝ)
  have hy_hd : ∀ lam τ : ℝ, HasDerivAt (infDimWitnessApprox lam)
      ((-(lam * Real.sin τ)) • infDimWitnessDir) τ := fun lam τ ↦
    ((Real.hasDerivAt_cos τ).const_mul lam |>.congr_deriv (mul_neg lam (Real.sin τ))).smul_const _
  have hy_lin : ∀ τ : ℝ, (fun lam : ℝ ↦ infDimWitnessApprox lam τ) =
      fun lam : ℝ ↦ lam • (Real.cos τ • infDimWitnessDir) :=
    fun τ ↦ funext fun lam ↦ by simp [infDimWitnessApprox, mul_smul]
  have hy'_lin : ∀ τ : ℝ, (fun lam : ℝ ↦ deriv (infDimWitnessApprox lam) τ) =
      fun lam : ℝ ↦ lam • ((-(Real.sin τ)) • infDimWitnessDir) :=
    fun τ ↦ funext fun lam ↦ by rw [(hy_hd lam τ).deriv]; simp [mul_smul, neg_smul]
  have hres_lin : ∀ τ : ℝ, (fun lam : ℝ ↦ deriv (infDimWitnessApprox lam) τ -
      infDimWitnessGen τ (infDimWitnessApprox lam τ) -
      infDimWitnessNonlin lam (τ, infDimWitnessApprox lam τ)) =
      fun lam : ℝ ↦ lam • ((-(2 * Real.sin τ)) • infDimWitnessDir -
        Real.cos τ • infDimWitnessGen τ infDimWitnessDir) := fun τ ↦ funext fun lam ↦ by
    rw [(hy_hd lam τ).deriv]
    simp only [infDimWitnessApprox, infDimWitnessNonlin, map_smul, smul_sub, smul_smul]
    rw [show lam * -(2 * Real.sin τ) = -(lam * Real.sin τ) - lam * Real.sin τ by ring, sub_smul]
    abel
  have hnorm_Ae : ‖infDimWitnessGen 0 infDimWitnessDir‖ = 1 := by
    change max ‖-(BoundedContinuousFunction.const ℕ (1 : ℝ))‖
      ‖BoundedContinuousFunction.const ℕ (1 : ℝ)‖ = 1
    rw [norm_neg, norm_const_nat_one, max_self]
  have hnorm_vec : ∀ τ : ℝ, ‖(-(2 * Real.sin τ)) • infDimWitnessDir -
      Real.cos τ • infDimWitnessGen τ infDimWitnessDir‖ ≤ 3 := fun τ ↦ by
    calc ‖(-(2 * Real.sin τ)) • infDimWitnessDir -
            Real.cos τ • infDimWitnessGen τ infDimWitnessDir‖
        ≤ ‖(-(2 * Real.sin τ)) • infDimWitnessDir‖ +
            ‖Real.cos τ • infDimWitnessGen τ infDimWitnessDir‖ := norm_sub_le _ _
      _ = |-(2 * Real.sin τ)| * ‖infDimWitnessDir‖ +
            |Real.cos τ| * ‖infDimWitnessGen 0 infDimWitnessDir‖ := by
          simp only [norm_smul, Real.norm_eq_abs]; rfl
      _ = 2 * |Real.sin τ| + |Real.cos τ| := by
          rw [norm_infDimWitnessDir, hnorm_Ae, abs_neg, abs_mul, abs_of_pos zero_lt_two]; ring
      _ ≤ 2 * 1 + 1 := by gcongr; exacts [Real.abs_sin_le_one τ, Real.abs_cos_le_one τ]
      _ = 3 := by norm_num
  have hF_cd : ∀ τ : ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞)
      (fun p : ℝ × InfDimState ↦ infDimWitnessNonlin p.1 (τ, p.2))
      (Ioo (-1 : ℝ) 1 ×ˢ univ) := fun τ ↦
    ((contDiff_fst.mul (contDiff_const (c := Real.sin τ))).smul
      (contDiff_const (c := infDimWitnessDir))).contDiffOn
  have hy_cd : ∀ τ : ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞)
      (fun lam ↦ infDimWitnessApprox lam τ) (Ioo (-1 : ℝ) 1) := fun τ ↦ by
    rw [hy_lin τ]; exact (contDiff_id.smul contDiff_const).contDiffOn
  have hy'_cd : ∀ τ : ℝ, ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞)
      (fun lam ↦ deriv (infDimWitnessApprox lam) τ) (Ioo (-1 : ℝ) 1) := fun τ ↦ by
    rw [hy'_lin τ]; exact (contDiff_id.smul contDiff_const).contDiffOn
  refine contDiffOn_odeShadowedSol_of_exponentialDichotomy (A := infDimWitnessGen)
    (P := infDimWitnessProj) (f := infDimWitnessNonlin) (y := infDimWitnessApprox)
    isOpen_Ioo hk continuous_const hdich
    (fun lam _ ↦ (continuous_const.mul (Real.continuous_sin.comp continuous_fst)).smul
      continuous_const)
    le_rfl (fun _ _ _ _ _ ↦ by simp [infDimWitnessNonlin]) (by norm_num) (by norm_num : (0 : ℝ) < 3)
    (fun lam _ τ ↦ (hy_hd lam τ).differentiableAt) (fun lam hlam τ ↦ ?_)
    (by norm_num : (0 : ℝ) < 3) hF_cd (fun i j hi2 _ hji lam _ τ x ↦ ?_) hy_cd hy'_cd
    (fun i hi1 hik τ lam hlam ↦ ?_) (fun lam₀ hlam₀ ↦ ?_) t
  · rw [congrFun (hres_lin τ) lam, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (abs_lt.mpr ⟨hlam.1, hlam.2⟩).le (hnorm_vec τ) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 3)
  · have hfeq : (fun p : ℝ × InfDimState ↦ infDimWitnessNonlin p.1 (τ, p.2)) =
        fun p : ℝ × InfDimState ↦ p.1 • (Real.sin τ • infDimWitnessDir) :=
      funext fun p ↦ by simp [infDimWitnessNonlin, mul_smul]
    rw [hfeq, mixedPartialFDeriv_of_fst_linear (Real.sin τ • infDimWitnessDir) (i - j) j
      (by omega) lam x, norm_zero]; norm_num
  · rw [iteratedFDeriv_sub_linear_eq isOpen_Ioo hik hlam (hF_cd τ) (hy_cd τ) (hy'_cd τ), hres_lin τ]
    rcases eq_or_ne i 1 with rfl | hi_ne1
    · rw [norm_iteratedFDeriv_one_smul_id]; exact hnorm_vec τ
    · rw [iteratedFDeriv_smul_id_eq_zero _ (by omega), norm_zero]; norm_num
  · refine ⟨2, one_lt_two, Ioo (-1 : ℝ) 1, isOpen_Ioo.mem_nhds hlam₀, fun lam _ i hi1 _ τ ↦ ?_⟩
    rw [hy_lin τ]
    rcases eq_or_ne i 1 with rfl | hi_ne1
    · rw [norm_iteratedFDeriv_one_smul_id, norm_smul, Real.norm_eq_abs, norm_infDimWitnessDir,
        mul_one]; exact (Real.abs_cos_le_one τ).trans (by norm_num)
    · rw [iteratedFDeriv_smul_id_eq_zero _ (by omega), norm_zero]; norm_num
end InfiniteDimWitness

/-! ### 4. Non-hyperbolic slow-growth system, disproof, and repair -/
section Example2
/-- Slow growth rate conditions: $\rho \in C^1(\mathbb{R}, (0, \infty))$, $\rho(0) = 1$, $\rho$
monotone increasing, $\lim_{t \to +\infty} \rho(t) = +\infty$, and
$\lim_{t \to -\infty} \rho(t) = 0$. -/
@[expose] def IsSlowGrowthRate (ρ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 ρ ∧ (∀ t : ℝ, 0 < ρ t) ∧ ρ 0 = 1 ∧ Monotone ρ ∧
    Tendsto ρ atTop atTop ∧ Tendsto ρ atBot (𝓝 0)
lemma isSlowGrowthRate_def (ρ : ℝ → ℝ) :
    IsSlowGrowthRate ρ = (ContDiff ℝ 1 ρ ∧ (∀ t : ℝ, 0 < ρ t) ∧ ρ 0 = 1 ∧ Monotone ρ ∧
      Tendsto ρ atTop atTop ∧ Tendsto ρ atBot (𝓝 0)) := rfl
@[simp, grind =] lemma isSlowGrowthRate_iff {ρ : ℝ → ℝ} :
    IsSlowGrowthRate ρ ↔ ContDiff ℝ 1 ρ ∧ (∀ t : ℝ, 0 < ρ t) ∧ ρ 0 = 1 ∧ Monotone ρ ∧
      Tendsto ρ atTop atTop ∧ Tendsto ρ atBot (𝓝 0) := Iff.rfl
/-- Scalar nonautonomous generator $A(t) = -(\rho'(t)/\rho(t))\,\mathrm{Id}$. -/
def slowGrowthGen (ρ : ℝ → ℝ) : ℝ → ℝ →L[ℝ] ℝ :=
  fun t ↦ (-(deriv ρ t / ρ t)) • ContinuousLinearMap.id ℝ ℝ
/-- Parameterized nonlinearity $f_\lambda(t, x) = \lambda e^{-a |t|} \rho(-|t|) x$. -/
def slowGrowthNonlin (ρ : ℝ → ℝ) (a : ℝ) : ℝ → ℝ × ℝ → ℝ :=
  fun lam p ↦ lam * Real.exp (-a * |p.1|) * ρ (-|p.1|) * p.2
/-- State Lipschitz weight $c(t) = e^{-a |t|} \rho(-|t|)$. -/
def slowGrowthLipWeight (ρ : ℝ → ℝ) (a : ℝ) : ℝ → ℝ :=
  fun t ↦ Real.exp (-a * |t|) * ρ (-|t|)
/-- Parameter-scaled pseudo-trajectory $y_\lambda(t) = \lambda / (2 \rho(t))$. -/
def example2PaperApprox (ρ : ℝ → ℝ) : ℝ → ℝ → ℝ := fun lam t ↦ lam / (2 * ρ t)
/-- Parameter-independent pseudo-trajectory $y_\lambda(t) = 1 / (2 \rho(t))$. -/
def example2RepairedApprox (ρ : ℝ → ℝ) : ℝ → ℝ → ℝ := fun _ t ↦ 1 / (2 * ρ t)
lemma continuous_slowGrowthGen {ρ : ℝ → ℝ} (hρ : IsSlowGrowthRate ρ) :
    Continuous (slowGrowthGen ρ) :=
  (((contDiff_one_iff_deriv.mp hρ.1).2.div hρ.1.continuous
    fun t ↦ (hρ.2.1 t).ne').neg).smul continuous_const

/-- Explicit propagator $T(t, s) = (\rho(s)/\rho(t))\,\mathrm{Id}$ of `slowGrowthGen ρ`. -/
theorem slowGrowth_linearODEEvol {ρ : ℝ → ℝ} (hρ : IsSlowGrowthRate ρ) (t s : ℝ) :
    linearODEEvol (slowGrowthGen ρ) t s = (ρ s / ρ t) • ContinuousLinearMap.id ℝ ℝ := by
  let T : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun t s ↦ (ρ s / ρ t) • ContinuousLinearMap.id ℝ ℝ
  have hT_evol : IsLinearODEEvol (slowGrowthGen ρ) T := by
    refine ⟨fun τ ↦ ContinuousLinearMap.ext fun x ↦ by simp [T, div_self (hρ.2.1 τ).ne'],
      fun τ σ ↦ ?_⟩
    have hd_inv : HasDerivAt (fun u ↦ (ρ u)⁻¹) (-(deriv ρ τ) / (ρ τ) ^ 2) τ :=
      (hρ.1.differentiable one_ne_zero τ).hasDerivAt.inv (hρ.2.1 τ).ne'
    have hd_div : HasDerivAt (fun u ↦ ρ σ / ρ u) (-(deriv ρ τ / ρ τ) * (ρ σ / ρ τ)) τ := by
      refine ((hd_inv.const_mul (ρ σ)).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ (div_eq_mul_inv (ρ σ) (ρ u)).symm)).congr_deriv ?_
      have hne : ρ τ ≠ 0 := (hρ.2.1 τ).ne'; field_simp [hne]
    exact (hd_div.smul_const (ContinuousLinearMap.id ℝ ℝ)).congr_deriv
      (ContinuousLinearMap.ext fun x ↦ by simp [slowGrowthGen, T]; ring)
  exact congrFun (congrFun (hT_evol.eq_linearODEEvol (continuous_slowGrowthGen hρ)).symm t) s

/-- The linear equation $x'(t) = -(\rho'(t)/\rho(t)) x(t)$ has no nonzero bounded solutions
(`main.tex` line 917). -/
theorem slowGrowth_hasNoNonzeroBoundedLinearODESol {ρ : ℝ → ℝ} (hρ : IsSlowGrowthRate ρ) :
    HasNoNonzeroBoundedLinearODESol (slowGrowthGen ρ) := by
  intro x hx hbdd; obtain ⟨M₀, hM₀⟩ := hbdd.exists_norm_le
  have hevol := (isLinearODESol_iff_linearODEEvol (continuous_slowGrowthGen hρ)).mp hx
  have hx0 : x 0 = 0 := by
    by_contra hne; have hpos : 0 < |x 0| := abs_pos.mpr hne
    obtain ⟨s, hs⟩ := (hρ.2.2.2.2.2.eventually (gt_mem_nhds (by positivity :
      (0 : ℝ) < |x 0| / (max M₀ 0 + 1)))).exists
    have hxs : x s = x 0 / ρ s := by
      have h := hevol s 0; rw [slowGrowth_linearODEEvol hρ s 0, hρ.2.2.1] at h
      simpa [div_eq_mul_inv, mul_comm] using h
    have hbd_s : |x s| ≤ max M₀ 0 := by
      simpa [Real.norm_eq_abs] using (hM₀ _ (mem_range_self s)).trans (le_max_left M₀ 0)
    have hlt_s : max M₀ 0 + 1 < |x s| := by
      rw [hxs, abs_div, abs_of_pos (hρ.2.1 s)]
      have hden : 0 < max M₀ 0 + 1 := by positivity
      exact (lt_div_iff₀ (hρ.2.1 s)).mpr (by simpa [mul_comm] using (lt_div_iff₀ hden).mp hs)
    linarith
  ext t; rw [hevol t 0, hx0, map_zero]; rfl

/-- Uniform bound $\|\mathcal{G}(t, s)\| \le 1$ for $P(t) = \mathrm{Id}$ (`main.tex` line 920). -/
theorem slowGrowth_norm_odeGreenKernel_le_one {ρ : ℝ → ℝ} (hρ : IsSlowGrowthRate ρ) (t s : ℝ) :
    ‖odeGreenKernel (slowGrowthGen ρ) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) t s‖ ≤ 1 := by
  by_cases hst : s ≤ t
  · rw [odeGreenKernel_of_le _ _ hst, slowGrowth_linearODEEvol hρ t s,
      ContinuousLinearMap.comp_id, norm_smul, ContinuousLinearMap.norm_id, mul_one,
      Real.norm_eq_abs, abs_of_pos (div_pos (hρ.2.1 s) (hρ.2.1 t))]
    exact (div_le_one (hρ.2.1 t)).mpr (hρ.2.2.2.1 hst)
  · rw [odeGreenKernel_of_lt _ _ (lt_of_not_ge hst), sub_self, ContinuousLinearMap.comp_zero,
      neg_zero, norm_zero]; exact zero_le_one

/-- Contraction bound $q \le 2/a < 1$ for $a > 2$ (`main.tex` line 930). -/
theorem slowGrowth_contractionConst_lt_one {ρ : ℝ → ℝ} (hρ : IsSlowGrowthRate ρ)
    {a : ℝ} (ha : 2 < a) :
    (∀ t : ℝ, Integrable (fun s ↦ slowGrowthLipWeight ρ a s *
        ‖odeGreenKernel (slowGrowthGen ρ) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) t s‖)) ∧
      BddAbove (Set.range fun t : ℝ ↦ ∫ s, slowGrowthLipWeight ρ a s *
        ‖odeGreenKernel (slowGrowthGen ρ) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) t s‖) ∧
      odeContractionConst (slowGrowthGen ρ) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
        (slowGrowthLipWeight ρ a) ≤ 2 / a ∧
      odeContractionConst (slowGrowthGen ρ) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
        (slowGrowthLipWeight ρ a) < 1 := by
  have ha0 : 0 < a := by linarith
  obtain ⟨hexp_int, hexp_val⟩ := integrable_and_integral_exp_neg_abs ha0
  have hc_le : ∀ s : ℝ, slowGrowthLipWeight ρ a s ≤ Real.exp (-a * |s|) := fun s ↦
    (mul_le_mul_of_nonneg_left (hρ.2.2.1 ▸ hρ.2.2.2.1 (neg_nonpos.mpr (abs_nonneg s)))
      (Real.exp_nonneg _)).trans_eq (mul_one _)
  have hc_nonneg : ∀ s : ℝ, 0 ≤ slowGrowthLipWeight ρ a s := fun s ↦
    mul_nonneg (Real.exp_nonneg _) (hρ.2.1 _).le
  have hcont_c : Continuous (slowGrowthLipWeight ρ a) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      (hρ.1.continuous.comp continuous_abs.neg)
  have hint_t : ∀ t : ℝ, Integrable (fun s ↦ slowGrowthLipWeight ρ a s *
      ‖odeGreenKernel (slowGrowthGen ρ) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) t s‖) ∧
      ∫ s, slowGrowthLipWeight ρ a s *
        ‖odeGreenKernel (slowGrowthGen ρ) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) t s‖ ≤ 2 / a := by
    intro t
    have hmeas : StronglyMeasurable (fun s ↦ slowGrowthLipWeight ρ a s *
        ‖odeGreenKernel (slowGrowthGen ρ) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) t s‖) :=
      hcont_c.stronglyMeasurable.mul
        (stronglyMeasurable_odeGreenKernel (continuous_slowGrowthGen hρ) continuous_const t).norm
    have hpw : ∀ s : ℝ, slowGrowthLipWeight ρ a s *
        ‖odeGreenKernel (slowGrowthGen ρ) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) t s‖ ≤
        Real.exp (-a * |s|) := fun s ↦
      ((mul_le_mul_of_nonneg_left (slowGrowth_norm_odeGreenKernel_le_one hρ t s)
        (hc_nonneg s)).trans_eq (mul_one _)).trans (hc_le s)
    have hdom : ∀ᵐ s ∂volume, ‖slowGrowthLipWeight ρ a s *
        ‖odeGreenKernel (slowGrowthGen ρ) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) t s‖‖ ≤
        Real.exp (-a * |s|) := Eventually.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hc_nonneg s) (norm_nonneg _))]; exact hpw s
    have hi := hexp_int.mono' hmeas.aestronglyMeasurable hdom
    exact ⟨hi, (integral_mono_ae hi hexp_int (Eventually.of_forall hpw)).trans_eq hexp_val⟩
  have hbdd : BddAbove (Set.range fun t : ℝ ↦ ∫ s, slowGrowthLipWeight ρ a s *
      ‖odeGreenKernel (slowGrowthGen ρ) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) t s‖) :=
    ⟨2 / a, by rintro _ ⟨t, rfl⟩; exact (hint_t t).2⟩
  have hle : odeContractionConst (slowGrowthGen ρ) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
      (slowGrowthLipWeight ρ a) ≤ 2 / a := ciSup_le fun t ↦ (hint_t t).2
  exact ⟨fun t ↦ (hint_t t).1, hbdd, hle, hle.trans_lt ((div_lt_one ha0).mpr ha)⟩

/-- Concrete rational slow growth rate (`main.tex` lines 944–947):
$\rho_{\mathrm{rat}}(t) = 1 + t$ for $t \ge 0$ and $(1 - t)^{-1}$ for $t < 0$. -/
def ratGrowthRate (t : ℝ) : ℝ := if 0 ≤ t then 1 + t else (1 - t)⁻¹

private lemma hasDerivAt_ratGrowthRate (t : ℝ) :
    HasDerivAt ratGrowthRate (if 0 ≤ t then 1 else (1 - t) ^ (-2 : ℤ)) t := by
  have hd_pos : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ 1 + u) 1 x := fun x ↦
    ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).congr_deriv (zero_add 1)
  have hd_neg : ∀ x < (1 : ℝ), HasDerivAt (fun u : ℝ ↦ (1 - u)⁻¹) ((1 - x) ^ (-2 : ℤ)) x := by
    intro x hx
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1 : ℝ) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (zero_sub 1)
    have hne : 1 - x ≠ 0 := sub_ne_zero.mpr hx.ne'
    refine (h1.inv hne).congr_deriv ?_; rw [zpow_neg, zpow_two]; field_simp [hne]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h_ev : ratGrowthRate =ᶠ[𝓝 t] fun u : ℝ ↦ (1 - u)⁻¹ :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds ht) fun u hu ↦ by simp [ratGrowthRate, not_le.mpr hu]
    simpa [not_le.mpr ht] using (hd_neg t (by linarith)).congr_of_eventuallyEq h_ev
  · have hright : HasDerivWithinAt ratGrowthRate 1 (Ici (0 : ℝ)) 0 :=
      (hd_pos 0).hasDerivWithinAt.congr (fun u hu ↦ by simp [ratGrowthRate, show 0 ≤ u from hu])
        (by simp [ratGrowthRate])
    have hleft : HasDerivWithinAt ratGrowthRate 1 (Iic (0 : ℝ)) 0 := by
      refine (show HasDerivAt (fun u : ℝ ↦ (1 - u)⁻¹) 1 0 by
        simpa using hd_neg 0 zero_lt_one).hasDerivWithinAt.congr (fun u hu ↦ ?_)
        (by simp [ratGrowthRate])
      rcases eq_or_lt_of_le (show u ≤ 0 from hu) with rfl | hu_lt
      · simp [ratGrowthRate]
      · simp [ratGrowthRate, not_le.mpr hu_lt]
    have hunion := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion; simpa using hunion
  · have h_ev : ratGrowthRate =ᶠ[𝓝 t] fun u : ℝ ↦ 1 + u :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun u hu ↦ by
        simp [ratGrowthRate, (show 0 < u from hu).le]
    simpa [ht.le] using (hd_pos t).congr_of_eventuallyEq h_ev

/-- The concrete rational growth rate $\rho_{\mathrm{rat}}$ satisfies `IsSlowGrowthRate`
(`main.tex` lines 944–947). -/
theorem isSlowGrowthRate_ratGrowthRate : IsSlowGrowthRate ratGrowthRate := by
  have hd_eq : deriv ratGrowthRate = fun t : ℝ ↦ if 0 ≤ t then 1 else (1 - t) ^ (-2 : ℤ) :=
    funext fun t ↦ (hasDerivAt_ratGrowthRate t).deriv
  have hcd1 : ContDiff ℝ 1 ratGrowthRate := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_ratGrowthRate t).differentiableAt, ?_⟩; rw [hd_eq]
    refine continuous_if_le continuous_const continuous_id continuous_const.continuousOn ?_
      fun x hx ↦ by simp [← hx]
    exact ContinuousOn.zpow₀ (continuous_const.sub continuous_id).continuousOn (-2) fun x hx ↦
      Or.inl (by change 1 - x ≠ 0; linarith [show x ≤ 0 from hx])
  have hpos : ∀ t : ℝ, 0 < ratGrowthRate t := fun t ↦ by
    dsimp only [ratGrowthRate]; split_ifs with h; · linarith
    exact inv_pos.mpr (by linarith)
  have hmono : Monotone ratGrowthRate := fun a b hab ↦ by
    dsimp only [ratGrowthRate]; split_ifs with ha hb hb
    · linarith
    · linarith
    · exact (inv_le_one_of_one_le₀ (by linarith)).trans (by linarith)
    · exact inv_anti₀ (by linarith) (by linarith)
  have htop : Tendsto ratGrowthRate atTop atTop :=
    (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id).congr'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; simp [ratGrowthRate, ht])
  have hbot : Tendsto ratGrowthRate atBot (𝓝 0) := by
    have hden : Tendsto (fun t : ℝ ↦ 1 - t) atBot atTop :=
      (tendsto_atTop_add_const_left atBot (1 : ℝ) tendsto_neg_atBot_atTop).congr fun t ↦ by ring
    refine (tendsto_inv_atTop_zero.comp hden).congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht; simp [ratGrowthRate, not_le.mpr ht]
  exact ⟨hcd1, hpos, by simp [ratGrowthRate], hmono, htop, hbot⟩

/-- Absence of exponential dichotomy for the rational growth rate (`main.tex` lines 942–949). -/
theorem not_hasODEExponentialDichotomy_ratGrowth :
    ¬ ∃ (P : ℝ → ℝ →L[ℝ] ℝ) (D r : ℝ),
      HasODEExponentialDichotomy (slowGrowthGen ratGrowthRate) P D r := by
  rintro ⟨P, D, r, hD, hr, hidem, hcomm, hbound⟩; have hρ := isSlowGrowthRate_ratGrowthRate
  have hp0_sq : P 0 1 * P 0 1 = P 0 1 := by
    have h := DFunLike.congr_fun (hidem 0) (1 : ℝ); change (P 0) (P 0 1) = P 0 1 at h
    rwa [show (P 0) (P 0 1) = P 0 1 * P 0 1 by
      simpa [smul_eq_mul, mul_one] using (P 0).map_smul (P 0 1) (1 : ℝ)] at h
  have hp0_or : P 0 1 = 0 ∨ P 0 1 = 1 :=
    (mul_eq_zero.mp (show P 0 1 * (P 0 1 - 1) = 0 by linarith)).imp id sub_eq_zero.mp
  set t : ℝ := max 1 (4 * D / r ^ 2 + 1)
  have ht_ge1 : 1 ≤ t := le_max_left _ _; have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  have hlb : (r * t) ^ 2 / 2 ≤ Real.exp (r * t) := by
    have hrt : 0 ≤ r * t := (mul_pos hr ht_pos).le; linarith [Real.quadratic_le_exp_of_nonneg hrt]
  have h4 : 4 * D < r ^ 2 * t := by
    have hmul := mul_lt_mul_of_pos_left
      (lt_of_lt_of_le (lt_add_one _) (le_max_right (1 : ℝ) (4 * D / r ^ 2 + 1))) (sq_pos_of_pos hr)
    rwa [mul_div_cancel₀ _ (sq_pos_of_pos hr).ne'] at hmul
  rcases hp0_or with hP0 | hP1
  · have hP0_eq : P 0 = 0 := ContinuousLinearMap.ext fun x ↦ by
      simpa [smul_eq_mul, hP0] using (P 0).map_smul x (1 : ℝ)
    have hbd := hbound (-t) 0
    rw [odeGreenKernel_of_lt _ _ (neg_lt_zero.mpr ht_pos), hP0_eq, sub_zero,
      ContinuousLinearMap.comp_id, slowGrowth_linearODEEvol hρ (-t) 0] at hbd
    have hLHS : ‖-((ratGrowthRate 0 / ratGrowthRate (-t)) • ContinuousLinearMap.id ℝ ℝ)‖ =
        1 + t := by
      rw [norm_neg, norm_smul, ContinuousLinearMap.norm_id, mul_one, hρ.2.2.1,
        show ratGrowthRate (-t) = (1 + t)⁻¹ by
          simp [ratGrowthRate, not_le.mpr (neg_lt_zero.mpr ht_pos), sub_neg_eq_add],
        div_inv_eq_mul, one_mul, Real.norm_of_nonneg (by linarith)]
    rw [hLHS, sub_zero, abs_neg, abs_of_pos ht_pos, neg_mul, Real.exp_neg, ← div_eq_mul_inv,
      le_div_iff₀ (Real.exp_pos _)] at hbd
    have hD_lt : D < (1 + t) * ((r * t) ^ 2 / 2) := by nlinarith [sq_pos_of_pos hr]
    linarith [mul_le_mul_of_nonneg_left hlb (by linarith : 0 ≤ 1 + t)]
  · have hP1_eq : P 0 = ContinuousLinearMap.id ℝ ℝ := ContinuousLinearMap.ext fun x ↦ by
      simpa [smul_eq_mul, hP1] using (P 0).map_smul x (1 : ℝ)
    have hbd := hbound t 0
    rw [odeGreenKernel_of_le _ _ ht_pos.le, hP1_eq, ContinuousLinearMap.comp_id,
      slowGrowth_linearODEEvol hρ t 0] at hbd
    have hLHS : ‖(ratGrowthRate 0 / ratGrowthRate t) • ContinuousLinearMap.id ℝ ℝ‖ =
        (1 + t)⁻¹ := by
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, hρ.2.2.1,
        show ratGrowthRate t = 1 + t by simp [ratGrowthRate, ht_pos.le], one_div,
        Real.norm_of_nonneg (by positivity)]
    rw [hLHS, sub_zero, abs_of_pos ht_pos, neg_mul, Real.exp_neg, ← div_eq_mul_inv,
      le_div_iff₀ (Real.exp_pos _), inv_mul_le_iff₀ (by linarith)] at hbd
    have hprod : (1 + t) * D < (r * t) ^ 2 / 2 := by nlinarith [sq_pos_of_pos hr]
    linarith

/-- For any positive $\rho$ with $\lim_{t \to -\infty} \rho(t) = 0$, the parameter-scaled
pseudo-trajectory $y_\lambda(t) = \lambda / (2 \rho(t))$ has unbounded first parameter derivative
in $t \in \mathbb{R}$ on every neighborhood of $\lambda_0 = 0$. -/
theorem example2_paper_approx_violates_locBound {ρ : ℝ → ℝ} (hpos : ∀ t : ℝ, 0 < ρ t)
    (hbot : Tendsto ρ atBot (𝓝 0)) :
    ¬ ∃ M > (1 : ℝ), ∃ S₀ ∈ 𝓝 (0 : ℝ), ∀ lam ∈ S₀, ∀ t : ℝ,
      ‖fderiv ℝ (fun μ : ℝ ↦ example2PaperApprox ρ μ t) lam‖ ≤ M := by
  rintro ⟨M, hM, S₀, hS₀, hbd⟩; have h2M : 0 < 2 * (M + 1) := by linarith
  obtain ⟨t, ht⟩ := (hbot.eventually (gt_mem_nhds (inv_pos.mpr h2M))).exists
  have hle := hbd 0 (mem_of_mem_nhds hS₀) t
  rw [← norm_iteratedFDeriv_one, show (fun μ : ℝ ↦ example2PaperApprox ρ μ t) =
      fun μ : ℝ ↦ μ • (2 * ρ t)⁻¹ from funext fun μ ↦ by simp [example2PaperApprox, div_eq_mul_inv],
    norm_iteratedFDeriv_one_smul_id,
    Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos zero_lt_two (hpos t)).le)] at hle
  have h1 : 1 ≤ M * (2 * ρ t) := by
    have hmul := mul_le_mul_of_nonneg_right hle (mul_pos zero_lt_two (hpos t)).le
    rwa [inv_mul_cancel₀ (mul_pos zero_lt_two (hpos t)).ne'] at hmul
  have h2 : (M + 1) * (2 * ρ t) < 1 := by
    have hmul := mul_lt_mul_of_pos_left ht h2M; rw [mul_inv_cancel₀ h2M.ne'] at hmul; linarith
  nlinarith [hpos t]

/-- Replacing $y_\lambda(t) = \lambda / (2 \rho(t))$ by the parameter-independent pseudo-trajectory
$y_\lambda(t) = 1 / (2 \rho(t))$ yields $C^k$ dependence of $\lambda \mapsto x_\lambda(t)$ on
$(-1, 1)$ for every $k \ge 1$ and $a > 2$, even when `slowGrowthGen ρ` admits no exponential
dichotomy. -/
theorem example2Repaired_contDiffOn_odeShadowedSol {ρ : ℝ → ℝ} (hρ : IsSlowGrowthRate ρ)
    {a : ℝ} (ha : 2 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    ContDiffOn ℝ (k : ℕ∞)
      (fun lam ↦ odeShadowedSol (slowGrowthGen ρ) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
        (slowGrowthNonlin ρ a) (example2RepairedApprox ρ) lam t) (Ioo (-1 : ℝ) 1) := by
  have ha0 : 0 < a := by linarith
  have hA := continuous_slowGrowthGen hρ
  obtain ⟨hc_int, hq_bdd, -, hq_lt⟩ := slowGrowth_contractionConst_lt_one hρ ha
  obtain ⟨hexp_int, hexp_val⟩ := integrable_and_integral_exp_neg_abs ha0
  let ε : ℝ → ℝ := fun s ↦ Real.exp (-a * |s|)
  have hε_cont : Continuous ε := Real.continuous_exp.comp (continuous_const.mul continuous_abs)
  have hε_pos : ∀ s : ℝ, 0 < ε s := fun s ↦ Real.exp_pos _
  have hε_int : ∀ τ : ℝ, Integrable (fun s ↦ ε s *
      ‖odeGreenKernel (slowGrowthGen ρ) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) τ s‖) := fun τ ↦ by
    have hmeas : StronglyMeasurable (fun s ↦ ε s *
        ‖odeGreenKernel (slowGrowthGen ρ) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) τ s‖) :=
      hε_cont.stronglyMeasurable.mul
        (stronglyMeasurable_odeGreenKernel hA continuous_const τ).norm
    refine hexp_int.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hε_pos s).le (norm_nonneg _))]
    exact (mul_le_mul_of_nonneg_left (slowGrowth_norm_odeGreenKernel_le_one hρ τ s)
      (hε_pos s).le).trans_eq (mul_one _)
  have hL_bdd : BddAbove (Set.range fun τ : ℝ ↦ ∫ s, ε s *
      ‖odeGreenKernel (slowGrowthGen ρ) (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) τ s‖) := by
    refine ⟨2 / a, ?_⟩; rintro _ ⟨τ, rfl⟩
    refine (integral_mono_ae (hε_int τ) hexp_int (Eventually.of_forall fun s ↦ ?_)).trans_eq
      hexp_val
    exact (mul_le_mul_of_nonneg_left (slowGrowth_norm_odeGreenKernel_le_one hρ τ s)
      (hε_pos s).le).trans_eq (mul_one _)
  have hy₀_hd : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ 1 / (2 * ρ u))
      (slowGrowthGen ρ s (1 / (2 * ρ s))) s := fun s ↦ by
    have hd_inv : HasDerivAt (fun u ↦ (ρ u)⁻¹) (-(deriv ρ s) / (ρ s) ^ 2) s :=
      (hρ.1.differentiable one_ne_zero s).hasDerivAt.inv (hρ.2.1 s).ne'
    rw [show (fun u : ℝ ↦ 1 / (2 * ρ u)) = fun u ↦ (2 : ℝ)⁻¹ * (ρ u)⁻¹ from
      funext fun u ↦ by ring]
    refine (hd_inv.const_mul (2 : ℝ)⁻¹).congr_deriv ?_
    simp only [slowGrowthGen, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    have hne : ρ s ≠ 0 := (hρ.2.1 s).ne'; field_simp [hne]
  have hρ_neg_le : ∀ s : ℝ, ρ (-|s|) / ρ s ≤ 1 := fun s ↦
    (div_le_one (hρ.2.1 s)).mpr (hρ.2.2.2.1 (neg_abs_le s))
  have hρ_neg_le1 : ∀ s : ℝ, ρ (-|s|) ≤ 1 := fun s ↦
    hρ.2.2.1 ▸ hρ.2.2.2.1 (neg_nonpos.mpr (abs_nonneg s))
  refine contDiffOn_odeShadowedSol_of_const_y (A := slowGrowthGen ρ)
    (P := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (f := slowGrowthNonlin ρ a)
    (c := slowGrowthLipWeight ρ a) (ε := ε) (y := example2RepairedApprox ρ)
    (y₀ := fun s ↦ 1 / (2 * ρ s)) isOpen_Ioo hk zero_lt_one (fun _ _ ↦ rfl) hA continuous_const
    (fun lam _ ↦ (((continuous_const.mul (hε_cont.comp continuous_fst)).mul
      (hρ.1.continuous.comp (continuous_abs.comp continuous_fst).neg)).mul continuous_snd))
    (hε_cont.mul (hρ.1.continuous.comp continuous_abs.neg))
    (fun s ↦ mul_nonneg (hε_pos s).le (hρ.2.1 _).le) (fun lam hlam s x₁ x₂ ↦ ?_)
    hc_int hq_bdd hq_lt hε_cont hε_pos hε_int hL_bdd
    (fun s ↦ (hy₀_hd s).differentiableAt) (fun lam hlam s ↦ ?_) (fun s ↦ ?_)
    (fun i j hi2 hik hji lam _ s x ↦ ?_) t
  · have hlam1 : |lam| ≤ 1 := (abs_lt.mpr ⟨hlam.1, hlam.2⟩).le
    have hc_nn : 0 ≤ slowGrowthLipWeight ρ a s := mul_nonneg (hε_pos s).le (hρ.2.1 _).le
    have hsub : slowGrowthNonlin ρ a lam (s, x₁) - slowGrowthNonlin ρ a lam (s, x₂) =
        lam * (slowGrowthLipWeight ρ a s * (x₁ - x₂)) := by
      simp only [slowGrowthNonlin, slowGrowthLipWeight]; ring
    rw [hsub, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hc_nn]
    calc |lam| * (slowGrowthLipWeight ρ a s * |x₁ - x₂|)
        ≤ 1 * (slowGrowthLipWeight ρ a s * |x₁ - x₂|) :=
          mul_le_mul_of_nonneg_right hlam1 (mul_nonneg hc_nn (abs_nonneg _))
      _ = slowGrowthLipWeight ρ a s * ‖x₁ - x₂‖ := by rw [one_mul, Real.norm_eq_abs]
  · rw [(hy₀_hd s).deriv, sub_self, zero_sub, norm_neg, Real.norm_eq_abs]
    have hlam1 : |lam| ≤ 1 := (abs_lt.mpr ⟨hlam.1, hlam.2⟩).le
    have hval : |slowGrowthNonlin ρ a lam (s, 1 / (2 * ρ s))| =
        |lam| * (ε s * (ρ (-|s|) / ρ s) / 2) := by
      simp only [slowGrowthNonlin, ε]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (hε_pos s), abs_of_pos (hρ.2.1 _),
        abs_of_pos (div_pos zero_lt_one (mul_pos zero_lt_two (hρ.2.1 s)))]; ring
    have hnn_term : 0 ≤ ε s * (ρ (-|s|) / ρ s) / 2 :=
      div_nonneg (mul_nonneg (hε_pos s).le (div_nonneg (hρ.2.1 _).le (hρ.2.1 s).le)) zero_le_two
    rw [hval]
    calc |lam| * (ε s * (ρ (-|s|) / ρ s) / 2)
        ≤ 1 * (ε s * 1 / 2) := mul_le_mul hlam1 (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hρ_neg_le s) (hε_pos s).le) zero_le_two)
            hnn_term zero_le_one
      _ ≤ ε s := by linarith [hε_pos s]
  · exact (((contDiff_fst.mul (contDiff_const (c := ε s))).mul
      (contDiff_const (c := ρ (-|s|)))).mul contDiff_snd).contDiffOn
  · set w : ℝ := ε s * ρ (-|s|)
    have hw_nonneg : 0 ≤ w := mul_nonneg (hε_pos s).le (hρ.2.1 _).le
    have hbil : (fun p : ℝ × ℝ ↦ slowGrowthNonlin ρ a p.1 (s, p.2)) =
        fun p : ℝ × ℝ ↦ w * (p.1 * p.2) :=
      funext fun p ↦ by simp only [slowGrowthNonlin, w, ε]; ring
    rw [hbil, mixedPartialFDeriv_def]
    by_cases hj2 : 2 ≤ j
    · have hfn : (fun μ : ℝ ↦ iteratedFDeriv ℝ j (fun y : ℝ ↦ w * (μ * y)) x) =
          fun _ : ℝ ↦ (0 : ℝ [×j]→L[ℝ] ℝ) := by
        ext μ
        have hlin : (fun y : ℝ ↦ w * (μ * y)) =
            (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (w * μ) : ℝ → ℝ) := by
          ext y; simp [mul_assoc, mul_comm, mul_left_comm]
        rw [hlin, iteratedFDeriv_clm_eq_zero _ hj2 x]
      rw [hfn]
      rcases eq_or_ne (i - j) 0 with h0 | hne
      · rw [h0]; simp [(hε_pos s).le]
      · rw [iteratedFDeriv_const_of_ne hne, Pi.zero_apply, norm_zero]
        exact mul_nonneg zero_le_one (hε_pos s).le
    · have hj_or : j = 0 ∨ j = 1 := by omega
      rcases hj_or with rfl | rfl
      · have hfn : (fun μ : ℝ ↦ iteratedFDeriv ℝ 0 (fun y : ℝ ↦ w * (μ * y)) x) =
            (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
              (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 ↦ ℝ) (w * x)) :
              ℝ → _) := by ext μ; simp [mul_left_comm]
        rw [hfn, iteratedFDeriv_clm_eq_zero _ (by omega) lam, norm_zero]
        exact mul_nonneg zero_le_one (hε_pos s).le
      · have hfn : (fun μ : ℝ ↦ iteratedFDeriv ℝ 1 (fun y : ℝ ↦ w * (μ * y)) x) =
            fun μ : ℝ ↦ μ • ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 1) ℝ w := by
          ext μ
          have hd : HasDerivAt (fun y : ℝ ↦ w * (μ * y)) (w * μ) x := by
            simpa [mul_assoc] using (hasDerivAt_id x).const_mul (w * μ)
          rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_one, hd.deriv]
          simp [ContinuousMultilinearMap.piFieldEquiv, smul_eq_mul, mul_comm]
        rw [hfn]
        rcases eq_or_ne (i - 1) 1 with h1 | hne1
        · rw [h1, norm_iteratedFDeriv_one_smul_id, LinearIsometryEquiv.norm_map,
            Real.norm_of_nonneg hw_nonneg, one_mul]
          exact (mul_le_mul_of_nonneg_left (hρ_neg_le1 s) (hε_pos s).le).trans_eq (mul_one _)
        · rw [iteratedFDeriv_smul_id_eq_zero _ (by omega) lam, norm_zero]
          exact mul_nonneg zero_le_one (hε_pos s).le
end Example2

/-! ### 5. Top-order counterexample for Lemma 5 (`\label{estimate-high-deriva}`, $k = 1, i = 2$) -/
section Lemma5Counterexample
private def lemma5Omega (τ : ℝ) : ℝ := Real.sqrt |τ| / (1 + τ ^ 2)
private def lemma5H1 (s : ℝ) : ℝ := ∫ τ in (0 : ℝ)..s, lemma5Omega τ
private def lemma5H (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, lemma5H1 s
private lemma continuous_lemma5Omega : Continuous lemma5Omega :=
  (Real.continuous_sqrt.comp continuous_abs).div
    (continuous_const.add (continuous_pow 2)) fun τ ↦ by positivity
private lemma lemma5Omega_nonneg (τ : ℝ) : 0 ≤ lemma5Omega τ := by
  dsimp only [lemma5Omega]; positivity
private lemma lemma5Omega_le_one (τ : ℝ) : lemma5Omega τ ≤ 1 := by
  dsimp only [lemma5Omega]; rw [div_le_one (by positivity)]
  have h1 : Real.sqrt |τ| ≤ 1 + |τ| ^ 2 := by
    by_cases h : |τ| ≤ 1
    · exact (Real.sqrt_le_one.mpr h).trans (by nlinarith [sq_nonneg |τ|])
    · push Not at h
      have hsq : Real.sqrt |τ| ≤ |τ| := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      nlinarith
  simpa [sq_abs] using h1
private lemma hasDerivAt_lemma5H1 (s : ℝ) : HasDerivAt lemma5H1 (lemma5Omega s) s :=
  intervalIntegral.integral_hasDerivAt_right (continuous_lemma5Omega.intervalIntegrable 0 s)
    (continuous_lemma5Omega.stronglyMeasurableAtFilter volume (𝓝 s))
    continuous_lemma5Omega.continuousAt
private lemma hasDerivAt_lemma5H (u : ℝ) : HasDerivAt lemma5H (lemma5H1 u) u := by
  have hc : Continuous lemma5H1 :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_lemma5H1 s).continuousAt
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
    (hc.stronglyMeasurableAtFilter volume (𝓝 u)) hc.continuousAt
private lemma contDiff_two_lemma5H : ContDiff ℝ (2 : ℕ∞ω) lemma5H := by
  have h1 : ContDiff ℝ (1 : ℕ∞ω) lemma5H1 := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_lemma5H1 s).differentiableAt, ?_⟩
    rw [show deriv lemma5H1 = lemma5Omega from funext fun s ↦ (hasDerivAt_lemma5H1 s).deriv]
    exact continuous_lemma5Omega
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_lemma5H u).differentiableAt, by simp, ?_⟩
  rwa [show deriv lemma5H = lemma5H1 from funext fun u ↦ (hasDerivAt_lemma5H u).deriv]
private lemma iteratedDeriv_two_lemma5H (u : ℝ) : iteratedDeriv 2 lemma5H u = lemma5Omega u := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv lemma5H = lemma5H1 from funext fun s ↦ (hasDerivAt_lemma5H s).deriv,
    (hasDerivAt_lemma5H1 u).deriv]
private lemma abs_lemma5H1_le (s : ℝ) : |lemma5H1 s| ≤ 4 := by
  have hbd_nonneg : ∀ x : ℝ, 0 ≤ x → ∫ τ in (0 : ℝ)..x, lemma5Omega τ ≤ 4 := by
    intro x hx; by_cases hx1 : x ≤ 1
    · calc ∫ τ in (0 : ℝ)..x, lemma5Omega τ
          ≤ ∫ _ in (0 : ℝ)..x, (1 : ℝ) := intervalIntegral.integral_mono_on hx
              (continuous_lemma5Omega.intervalIntegrable 0 x) intervalIntegrable_const
              fun τ _ ↦ lemma5Omega_le_one τ
        _ = x := by simp
        _ ≤ 4 := by linarith
    · push Not at hx1
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (continuous_lemma5Omega.intervalIntegrable 0 1)
        (continuous_lemma5Omega.intervalIntegrable 1 x)]
      have hpart1 : ∫ τ in (0 : ℝ)..1, lemma5Omega τ ≤ 1 :=
        (intervalIntegral.integral_mono_on zero_le_one
          (continuous_lemma5Omega.intervalIntegrable 0 1) intervalIntegrable_const
          fun τ _ ↦ lemma5Omega_le_one τ).trans_eq (by simp)
      have hpart2 : ∫ τ in (1 : ℝ)..x, lemma5Omega τ ≤ 2 := by
        have hdom : ∀ τ ∈ Icc (1 : ℝ) x, lemma5Omega τ ≤ τ ^ (-(3 : ℝ) / 2) := fun τ hτ ↦ by
          have hτ0 : 0 < τ := lt_of_lt_of_le zero_lt_one hτ.1
          have hle1 : lemma5Omega τ ≤ Real.sqrt τ / τ ^ 2 := by
            dsimp only [lemma5Omega]; rw [abs_of_pos hτ0]
            exact div_le_div_of_nonneg_left (Real.sqrt_nonneg τ) (sq_pos_of_pos hτ0) (by linarith)
          refine hle1.trans_eq ?_
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast τ 2, ← Real.rpow_sub hτ0]; congr 1; norm_num
        have hpow_int : IntervalIntegrable (fun τ : ℝ ↦ τ ^ (-(3 : ℝ) / 2)) volume 1 x :=
          (ContinuousOn.rpow_const (fun τ _ ↦ continuousWithinAt_id) fun τ hτ ↦ Or.inl (by
            rw [uIcc_of_le hx1.le] at hτ; change τ ≠ 0; linarith [hτ.1])).intervalIntegrable
        have hmono := intervalIntegral.integral_mono_on hx1.le
          (continuous_lemma5Omega.intervalIntegrable 1 x) hpow_int hdom
        have hcalc : ∫ τ in (1 : ℝ)..x, τ ^ (-(3 : ℝ) / 2) = 2 - 2 * x ^ (-(1 : ℝ) / 2) := by
          have h0 : (0 : ℝ) ∉ uIcc 1 x := by rw [uIcc_of_le hx1.le]; intro h0; linarith [h0.1]
          rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩),
            show -(3 : ℝ) / 2 + 1 = -(1 : ℝ) / 2 by norm_num, Real.one_rpow]; ring
        linarith [Real.rpow_nonneg (show 0 ≤ x by linarith) (-(1 : ℝ) / 2)]
      linarith
  rcases le_total 0 s with hs | hs
  · dsimp only [lemma5H1]
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg hs fun τ _ ↦ lemma5Omega_nonneg τ)]
    exact hbd_nonneg s hs
  · have hodd : lemma5H1 s = -lemma5H1 (-s) := by
      dsimp only [lemma5H1]
      have hsub := intervalIntegral.integral_comp_neg (f := lemma5Omega) (a := (0 : ℝ)) (b := -s)
      have heven : (fun τ : ℝ ↦ lemma5Omega (-τ)) = lemma5Omega := funext fun τ ↦ by
        simp [lemma5Omega]
      rw [neg_zero, neg_neg, heven] at hsub; rw [intervalIntegral.integral_symm s 0, ← hsub]
    rw [hodd, abs_neg]; dsimp only [lemma5H1]
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg (neg_nonneg.mpr hs)
      fun τ _ ↦ lemma5Omega_nonneg τ)]
    exact hbd_nonneg (-s) (neg_nonneg.mpr hs)

/-- Counterexample nonlinearity $f_\lambda(t, x) = \delta e^{-|t|} H(\lambda + x)$ with
$H''(u) = \sqrt{|u|} / (1 + u^2)$. -/
def lemma5CounterexNonlin (δ : ℝ) : ℝ → ℝ × ℝ → ℝ :=
  fun lam p ↦ δ * Real.exp (-|p.1|) * lemma5H (lam + p.2)

/-- For every $\delta > 0$, `lemma5CounterexNonlin δ` is $C^2$ on $(-1, 1) \times \mathbb{R}$,
globally Lipschitz in $x$ with weight $4 \delta e^{-|t|}$, and has all second mixed partial
derivatives bounded by $\delta e^{-|t|}$. -/
theorem lemma5Counterex_satisfies_hyps {δ : ℝ} (hδ : 0 < δ) :
    (∀ t : ℝ, ContDiffOn ℝ ((1 + 1 : ℕ) : ℕ∞)
      (fun p : ℝ × ℝ ↦ lemma5CounterexNonlin δ p.1 (t, p.2)) (Ioo (-1 : ℝ) 1 ×ˢ univ)) ∧
    (∀ lam t x₁ x₂ : ℝ, ‖lemma5CounterexNonlin δ lam (t, x₁) -
        lemma5CounterexNonlin δ lam (t, x₂)‖ ≤ (4 * δ * Real.exp (-|t|)) * ‖x₁ - x₂‖) ∧
    (∀ i j : ℕ, 2 ≤ i → i ≤ 1 + 1 → j ≤ i → ∀ lam ∈ Ioo (-1 : ℝ) 1, ∀ t x : ℝ,
      ‖mixedPartialFDeriv (i - j) j (fun p : ℝ × ℝ ↦ lemma5CounterexNonlin δ p.1 (t, p.2))
        lam x‖ ≤ δ * Real.exp (-|t|)) := by
  have hadd_cd : ContDiff ℝ (2 : ℕ∞ω) (fun p : ℝ × ℝ ↦ lemma5H (p.1 + p.2)) :=
    contDiff_two_lemma5H.comp (contDiff_fst.add contDiff_snd)
  refine ⟨fun t ↦ (contDiff_const (c := δ * Real.exp (-|t|)) |>.mul hadd_cd).contDiffOn,
    fun lam t x₁ x₂ ↦ ?_, fun i j hi2 hik hji lam _ t x ↦ ?_⟩
  · have hH_lip : |lemma5H (lam + x₁) - lemma5H (lam + x₂)| ≤ 4 * |x₁ - x₂| := by
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (f := lemma5H)
        (fun u _ ↦ (hasDerivAt_lemma5H u).differentiableAt)
        (fun u _ ↦ by rw [(hasDerivAt_lemma5H u).deriv, Real.norm_eq_abs]; exact abs_lemma5H1_le u)
        convex_univ (mem_univ (lam + x₂)) (mem_univ (lam + x₁))
      simpa [Real.norm_eq_abs, add_sub_add_left_eq_sub] using hmv
    have hsub : lemma5CounterexNonlin δ lam (t, x₁) - lemma5CounterexNonlin δ lam (t, x₂) =
        (δ * Real.exp (-|t|)) * (lemma5H (lam + x₁) - lemma5H (lam + x₂)) := by
      simp only [lemma5CounterexNonlin]; ring
    rw [hsub, Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hδ (Real.exp_pos _)), Real.norm_eq_abs]
    calc δ * Real.exp (-|t|) * |lemma5H (lam + x₁) - lemma5H (lam + x₂)|
        ≤ δ * Real.exp (-|t|) * (4 * |x₁ - x₂|) :=
          mul_le_mul_of_nonneg_left hH_lip (mul_pos hδ (Real.exp_pos _)).le
      _ = 4 * δ * Real.exp (-|t|) * |x₁ - x₂| := by ring
  · have hi_eq : i = 2 := by omega
    subst hi_eq
    have hΦ_at : ContDiffAt ℝ ((2 - j + j : ℕ) : ℕ∞)
        (fun p : ℝ × ℝ ↦ lemma5CounterexNonlin δ p.1 (t, p.2)) (lam, x) := by
      rw [Nat.sub_add_cancel hji]
      exact ((contDiff_const (c := δ * Real.exp (-|t|))).mul hadd_cd).contDiffAt
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u ↦
      ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
    rw [mixedPartialFDeriv_apply hΦ_at u v]
    let L : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
    have hfun : (fun p : ℝ × ℝ ↦ lemma5CounterexNonlin δ p.1 (t, p.2)) =
        (fun w : ℝ ↦ δ * Real.exp (-|t|) * lemma5H w) ∘ L := by
      ext ⟨a, b⟩; simp [lemma5CounterexNonlin, L]
    rw [hfun, L.iteratedFDeriv_comp_right (contDiff_const.mul contDiff_two_lemma5H) (lam, x)
      (by rw [Nat.sub_add_cancel hji]; rfl), ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have h2 : 2 - j + j = 2 := Nat.sub_add_cancel hji
    have hprod_eq : ‖∏ r : Fin (2 - j + j),
        L (Fin.append (fun a ↦ (u a, (0 : ℝ))) (fun b ↦ ((0 : ℝ), v b)) r)‖ =
        (∏ a, ‖u a‖) * ∏ b, ‖v b‖ := by
      rw [Fin.prod_univ_add, norm_mul, norm_prod, norm_prod]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ _ ↦ by simp [L])
        (Finset.prod_congr rfl fun _ _ ↦ by simp [L])
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, norm_smul, hprod_eq]
    have hd2 : iteratedDeriv (2 - j + j) (fun w : ℝ ↦ δ * Real.exp (-|t|) * lemma5H w)
        (L (lam, x)) = δ * Real.exp (-|t|) * lemma5Omega (lam + x) := by
      rw [h2, iteratedDeriv_const_mul_field, iteratedDeriv_two_lemma5H]; rfl
    rw [hd2, Real.norm_of_nonneg (mul_nonneg (mul_pos hδ (Real.exp_pos _)).le
      (lemma5Omega_nonneg _))]
    calc (∏ a, ‖u a‖) * (∏ b, ‖v b‖) * (δ * Real.exp (-|t|) * lemma5Omega (lam + x))
        ≤ (∏ a, ‖u a‖) * (∏ b, ‖v b‖) * (δ * Real.exp (-|t|) * 1) := by
          gcongr; exact lemma5Omega_le_one _
      _ = δ * Real.exp (-|t|) * (∏ a, ‖u a‖) * ∏ b, ‖v b‖ := by ring

/-- At $k = 1$, $i = k + 1 = 2$, $\lambda_* = 0$, $y_\lambda \equiv 0$, $\varepsilon(t) = e^{-|t|}$,
and $C_0 = \delta > 0$, `lemma5CounterexNonlin δ` admits no Lipschitz bound in $\|z\|_\infty$ for
the second parameter-derivative difference on any neighborhood $U_0 \in \mathcal{N}(0)$. -/
theorem lemma5Counterex_violates_topOrder {δ : ℝ} (hδ : 0 < δ) {M : ℝ} (hM : 1 < M) :
    ¬ ∃ N > (0 : ℝ), ∃ U₀ ∈ 𝓝 (0 : ℝ), ∀ μ ∈ U₀, ∀ (z : ℝ →ᵇ ℝ) (τ : ℝ),
      ‖iteratedFDeriv ℝ 2 (fun lam ↦ lemma5CounterexNonlin δ lam (τ, (0 : ℝ) + z τ)) (0 + μ) -
          iteratedFDeriv ℝ 2 (fun lam ↦ lemma5CounterexNonlin δ lam (τ, 0)) (0 + μ)‖ ≤
        δ * Real.exp (-|τ|) * N * M ^ 2 * ‖z‖ := by
  rintro ⟨N, hN, U₀, hU₀, hbd⟩
  set K : ℝ := N * M ^ 2; have hK : 0 < K := by positivity
  set r : ℝ := min 1 ((4 * K)⁻¹ ^ 2); have hr_pos : 0 < r := lt_min zero_lt_one (by positivity)
  let z : ℝ →ᵇ ℝ := BoundedContinuousFunction.const ℝ r
  have hz_norm : ‖z‖ = r := by
    refine le_antisymm ((BoundedContinuousFunction.norm_le hr_pos.le).mpr fun _ ↦ by
      simp [z, Real.norm_of_nonneg hr_pos.le]) ?_
    have h := z.norm_coe_le_norm 0
    rw [BoundedContinuousFunction.const_apply, Real.norm_of_nonneg hr_pos.le] at h; exact h
  have hineq := hbd 0 (mem_of_mem_nhds hU₀) z 0
  have hcd1 : ContDiff ℝ (2 : ℕ∞ω) (fun lam : ℝ ↦ δ * lemma5H (lam + r)) :=
    contDiff_const.mul (contDiff_two_lemma5H.comp (contDiff_id.add contDiff_const))
  have hcd2 : ContDiff ℝ (2 : ℕ∞ω) (fun lam : ℝ ↦ δ * lemma5H lam) :=
    contDiff_const.mul contDiff_two_lemma5H
  have hsub_eq : iteratedFDeriv ℝ 2 (fun lam ↦ lemma5CounterexNonlin δ lam (0, (0 : ℝ) + z 0)) 0 -
      iteratedFDeriv ℝ 2 (fun lam ↦ lemma5CounterexNonlin δ lam (0, 0)) 0 =
      iteratedFDeriv ℝ 2 (fun lam ↦ δ * lemma5H (lam + r) - δ * lemma5H lam) 0 := by
    rw [show (fun lam : ℝ ↦ lemma5CounterexNonlin δ lam (0, (0 : ℝ) + z 0)) =
          fun lam ↦ δ * lemma5H (lam + r) from funext fun lam ↦ by simp [lemma5CounterexNonlin, z],
      show (fun lam : ℝ ↦ lemma5CounterexNonlin δ lam (0, 0)) =
          fun lam ↦ δ * lemma5H lam from funext fun lam ↦ by simp [lemma5CounterexNonlin],
      ← Pi.sub_def, iteratedFDeriv_sub hcd1 hcd2]; rfl
  rw [add_zero, hsub_eq, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hineq
  have hd_sub : iteratedDeriv 2 (fun lam ↦ δ * lemma5H (lam + r) - δ * lemma5H lam) 0 =
      δ * lemma5Omega r := by
    have heq_s : iteratedDeriv 2 (fun lam ↦ δ * lemma5H (lam + r) - δ * lemma5H lam) 0 =
        iteratedDeriv 2 (fun lam ↦ δ * lemma5H (lam + r)) 0 -
          iteratedDeriv 2 (fun lam ↦ δ * lemma5H lam) 0 := by
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
        iteratedDeriv_eq_iteratedFDeriv, ← Pi.sub_def, iteratedFDeriv_sub hcd1 hcd2]; rfl
    rw [heq_s, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_add_const, iteratedDeriv_two_lemma5H]
    dsimp only; rw [zero_add, iteratedDeriv_two_lemma5H]; simp [lemma5Omega]
  rw [hd_sub, Real.norm_of_nonneg (mul_nonneg hδ.le (lemma5Omega_nonneg r)), hz_norm] at hineq
  simp only [abs_zero, neg_zero, Real.exp_zero, mul_one] at hineq
  have hsqrt_le : Real.sqrt r ≤ (4 * K)⁻¹ :=
    (Real.sqrt_le_left (by positivity)).mpr (min_le_right _ _)
  have hlow : Real.sqrt r / 2 ≤ lemma5Omega r := by
    dsimp only [lemma5Omega]; rw [abs_of_pos hr_pos]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg r) (by positivity)
      (by nlinarith [min_le_left (1 : ℝ) ((4 * K)⁻¹ ^ 2)])
  have hle_K : Real.sqrt r / 2 ≤ K * r :=
    hlow.trans (le_of_mul_le_mul_left (by simpa only [K, mul_assoc] using hineq) hδ)
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hmul_sr : Real.sqrt r / 2 ≤ K * Real.sqrt r * Real.sqrt r := by
    rwa [mul_assoc, Real.mul_self_sqrt hr_pos.le]
  have hdiv_sr : (2 : ℝ)⁻¹ ≤ K * Real.sqrt r :=
    le_of_mul_le_mul_left (by linarith : Real.sqrt r * (2 : ℝ)⁻¹ ≤ Real.sqrt r * (K * Real.sqrt r))
      hsr_pos
  linarith [(mul_le_mul_of_nonneg_left hsqrt_le hK.le).trans_eq (by field_simp [hK.ne'] :
    K * (4 * K)⁻¹ = (4 : ℝ)⁻¹)]
end Lemma5Counterexample

/-! ### 6. Constant-$y_\lambda$ global-vs-local first-derivative counterexample -/
section Remark1Counterexample
/-- Connected open cusp domain $S = \{(\lambda_1, \lambda_2) \in \mathbb{R}^2 :
1 < \lambda_1 \text{ and } 2 \lambda_1 |\lambda_2| < 1\}$. -/
def remark1CounterexSet : Set (ℝ × ℝ) := {p | 1 < p.1 ∧ 2 * p.1 * |p.2| < 1}

/-- Smooth quadratic-in-$\lambda$ forcing $f_{(\lambda_1, \lambda_2)}(t, x) =
\lambda_1 \lambda_2 e^{-|t|}$. -/
def remark1CounterexNonlin : (ℝ × ℝ) → ℝ × ℝ → ℝ :=
  fun p q ↦ p.1 * p.2 * Real.exp (-|q.1|)

private lemma isOpen_remark1CounterexSet : IsOpen remark1CounterexSet :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt ((continuous_const.mul continuous_fst).mul continuous_snd.abs) continuous_const)

private lemma isConnected_remark1CounterexSet : IsConnected remark1CounterexSet := by
  let U : Set (ℝ × ℝ) := Ioi (1 : ℝ) ×ˢ Ioo (-1 : ℝ) 1
  let φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, q.2 / (2 * q.1))
  have hU_conn : IsConnected U :=
    ((convex_Ioi (1 : ℝ)).prod (convex_Ioo (-1 : ℝ) 1)).isConnected
      ⟨(2, 0), by norm_num, by norm_num⟩
  have hφ_cont : ContinuousOn φ U :=
    continuousOn_fst.prodMk (continuousOn_snd.div
      (continuousOn_const.mul continuousOn_fst) fun q hq ↦ by
        have hq1 : 1 < q.1 := hq.1; linarith)
  have himg : φ '' U = remark1CounterexSet := by
    ext ⟨a, b⟩; constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy1, hy2⟩, hxy⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      refine ⟨hx, ?_⟩
      have hx' : 1 < x := hx
      have h2x : 0 < 2 * x := by linarith
      rw [abs_div, abs_of_pos h2x, mul_div_cancel₀ _ h2x.ne']
      exact abs_lt.mpr ⟨hy1, hy2⟩
    · rintro ⟨ha, hab⟩
      have h2a : 0 < 2 * a := by linarith
      have hab' : |2 * a * b| < 1 := by
        rwa [abs_mul, abs_of_pos h2a]
      exact ⟨(a, 2 * a * b), ⟨ha, (abs_lt.mp hab').1, (abs_lt.mp hab').2⟩,
        Prod.ext rfl (mul_div_cancel_left₀ b h2a.ne')⟩
  rw [← himg]
  exact hU_conn.image φ hφ_cont

private lemma mixedPartialFDeriv_remark1CounterexNonlin_le (i j : ℕ) (hi2 : 2 ≤ i) (hji : j ≤ i)
    (p : ℝ × ℝ) (t x : ℝ) :
    ‖mixedPartialFDeriv (i - j) j
        (fun q : (ℝ × ℝ) × ℝ ↦ remark1CounterexNonlin q.1 (t, q.2)) p x‖ ≤
      4 * Real.exp (-|t|) := by
  by_cases hj : 1 ≤ j
  · have hzero : (fun q : ℝ × ℝ ↦ iteratedFDeriv ℝ j
        (fun z : ℝ ↦ remark1CounterexNonlin q (t, z)) x) = fun _ ↦ 0 := by
      funext q; simp [remark1CounterexNonlin, iteratedFDeriv_const_of_ne (by omega : j ≠ 0)]
    have hit0 : iteratedFDeriv ℝ (i - j)
        (fun _ : ℝ × ℝ ↦ (0 : ℝ [×j]→L[ℝ] ℝ)) p = 0 := by
      rcases eq_or_ne (i - j) 0 with hm | hm
      · rw [hm]; ext u; simp
      · exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) hm (0 : ℝ [×j]→L[ℝ] ℝ)) p
    rw [mixedPartialFDeriv_def, hzero, hit0, norm_zero]; positivity
  · push Not at hj
    have hj0 : j = 0 := by omega
    subst hj0; rw [Nat.sub_zero]
    have hΦ_cd : ContDiff ℝ ((i + 0 : ℕ) : ℕ∞)
        (fun q : (ℝ × ℝ) × ℝ ↦ remark1CounterexNonlin q.1 (t, q.2)) := by
      dsimp only [remark1CounterexNonlin]
      exact ((contDiff_fst.comp contDiff_fst).mul (contDiff_snd.comp contDiff_fst)).mul
        contDiff_const
    refine (norm_mixedPartialFDeriv_le hΦ_cd.contDiffAt).trans ?_
    let L1 : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
    let L2 : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
    let sqScale : ℝ → ℝ := fun u ↦ (Real.exp (-|t|) / 4) * u ^ 2
    have hsq_cd : ContDiff ℝ (i : ℕ∞) sqScale := contDiff_const.mul (contDiff_id.pow 2)
    have hpol : (fun q : (ℝ × ℝ) × ℝ ↦ remark1CounterexNonlin q.1 (t, q.2)) =
        (sqScale ∘ L1) - (sqScale ∘ L2) := by
      ext ⟨⟨a, b⟩, _⟩; simp [remark1CounterexNonlin, sqScale, L1, L2]; ring
    have hL1_le : ‖L1‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun q ↦ by
      change ‖q.1.1 + q.1.2‖ ≤ 2 * ‖q‖
      exact (norm_add_le _ _).trans ((add_le_add
        ((norm_fst_le q.1).trans (norm_fst_le q))
        ((norm_snd_le q.1).trans (norm_fst_le q))).trans_eq (by ring))
    have hL2_le : ‖L2‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun q ↦ by
      change ‖q.1.1 - q.1.2‖ ≤ 2 * ‖q‖
      exact (norm_sub_le _ _).trans ((add_le_add
        ((norm_fst_le q.1).trans (norm_fst_le q))
        ((norm_snd_le q.1).trans (norm_fst_le q))).trans_eq (by ring))
    have hiter2 : iteratedDeriv 2 (fun w : ℝ ↦ w ^ 2) = fun _ ↦ (2 : ℝ) := by
      ext w; rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : deriv (fun v : ℝ ↦ v ^ 2) = fun v ↦ 2 * v := by ext v; simp
      rw [hd1]; simp
    have hiter_gt : ∀ m : ℕ, iteratedDeriv (m + 3) (fun w : ℝ ↦ w ^ 2) = fun _ ↦ (0 : ℝ) := by
      intro m; induction m with
      | zero =>
        ext w; rw [show (0 : ℕ) + 3 = 2 + 1 from rfl, iteratedDeriv_succ, hiter2, deriv_const]
      | succ m ih =>
        ext w; rw [show m + 1 + 3 = (m + 3) + 1 by omega, iteratedDeriv_succ, ih, deriv_const]
    rw [Nat.add_zero, hpol, iteratedFDeriv_sub_apply
      (hsq_cd.comp L1.contDiff).contDiffAt
      (hsq_cd.comp L2.contDiff).contDiffAt]
    rcases eq_or_ne i 2 with rfl | hi_ne2
    · have hsq2 : ∀ u : ℝ, ‖iteratedFDeriv ℝ 2 sqScale u‖ ≤ Real.exp (-|t|) / 2 := fun u ↦ by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        dsimp only [sqScale]
        rw [iteratedDeriv_const_mul_field, congrFun hiter2 u, Real.norm_eq_abs, abs_mul,
          abs_of_pos (div_pos (Real.exp_pos _) (by norm_num))]
        norm_num; linarith
      have hb1 := (L1.norm_iteratedFDeriv_comp_right_le hsq_cd (p, x)
        (le_rfl : (2 : ℕ∞ω) ≤ ((2 : ℕ) : ℕ∞))).trans
        (mul_le_mul (hsq2 (L1 (p, x))) (pow_le_pow_left₀ (norm_nonneg _) hL1_le 2)
          (by positivity) (by positivity))
      have hb2 := (L2.norm_iteratedFDeriv_comp_right_le hsq_cd (p, x)
        (le_rfl : (2 : ℕ∞ω) ≤ ((2 : ℕ) : ℕ∞))).trans
        (mul_le_mul (hsq2 (L2 (p, x))) (pow_le_pow_left₀ (norm_nonneg _) hL2_le 2)
          (by positivity) (by positivity))
      exact (norm_sub_le _ _).trans (by linarith)
    · have hsq0 : ∀ u : ℝ, ‖iteratedFDeriv ℝ i sqScale u‖ = 0 := fun u ↦ by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        dsimp only [sqScale]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt (by omega : 2 < i)
        rw [iteratedDeriv_const_mul_field, show 2 + m + 1 = m + 3 by omega,
          congrFun (hiter_gt m) u, mul_zero, norm_zero]
      have hb1 : ‖iteratedFDeriv ℝ i (sqScale ∘ L1) (p, x)‖ ≤ 0 := by
        simpa [hsq0] using L1.norm_iteratedFDeriv_comp_right_le hsq_cd (p, x)
          (le_rfl : (i : ℕ∞ω) ≤ (i : ℕ∞))
      have hb2 : ‖iteratedFDeriv ℝ i (sqScale ∘ L2) (p, x)‖ ≤ 0 := by
        simpa [hsq0] using L2.norm_iteratedFDeriv_comp_right_le hsq_cd (p, x)
          (le_rfl : (i : ℕ∞ω) ≤ (i : ℕ∞))
      exact (norm_sub_le _ _).trans (by linarith [Real.exp_pos (-|t|)])

/-- On the connected open domain `remark1CounterexSet`, the constant pseudo-trajectory
$y_\lambda \equiv 0$ and quadratic forcing `remark1CounterexNonlin` satisfy the pseudo-trajectory
residual bound and all mixed partial bounds of order $i \ge 2$, yet admit no single global constant
$C > 0$ bounding the first parameter-derivative residual across all $\lambda \in S$. -/
theorem remark1Counterex_violates_global_firstDeriv :
    IsOpen remark1CounterexSet ∧ IsConnected remark1CounterexSet ∧
      (∀ p ∈ remark1CounterexSet, ∀ s : ℝ,
        ‖deriv (fun _ : ℝ ↦ (0 : ℝ)) s - example1Gen s 0 -
            remark1CounterexNonlin p (s, 0)‖ ≤ Real.exp (-|s|)) ∧
      (∀ k i j : ℕ, 2 ≤ i → i ≤ k + 1 → j ≤ i → ∀ p ∈ remark1CounterexSet, ∀ t x : ℝ,
        ‖mixedPartialFDeriv (i - j) j
            (fun q : (ℝ × ℝ) × ℝ ↦ remark1CounterexNonlin q.1 (t, q.2)) p x‖ ≤
          4 * Real.exp (-|t|)) ∧
      ¬ ∃ C > (0 : ℝ), ∀ t : ℝ, ∀ p ∈ remark1CounterexSet,
        ‖iteratedFDeriv ℝ 1 (fun _ : ℝ × ℝ ↦ deriv (fun _ : ℝ ↦ (0 : ℝ)) t) p -
            (example1Gen t).compContinuousMultilinearMap
              (iteratedFDeriv ℝ 1 (fun _ : ℝ × ℝ ↦ (0 : ℝ)) p) -
            iteratedFDeriv ℝ 1 (fun μ : ℝ × ℝ ↦ remark1CounterexNonlin μ (t, 0)) p‖ ≤
          C * Real.exp (-|t|) := by
  refine ⟨isOpen_remark1CounterexSet, isConnected_remark1CounterexSet, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨ha, hab⟩ s
    simp only [deriv_const, map_zero, sub_zero, zero_sub, norm_neg, remark1CounterexNonlin,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (zero_lt_one.trans ha)]
    have hab_le : a * |b| ≤ 1 := by linarith
    exact (mul_le_mul_of_nonneg_right hab_le (Real.exp_pos _).le).trans_eq (one_mul _)
  · intro _ i j hi2 _ hji p _ t x
    exact mixedPartialFDeriv_remark1CounterexNonlin_le i j hi2 hji p t x
  · rintro ⟨C, _, hbd⟩
    let R : ℝ := max 2 (C + 1)
    have hR_mem : (R, (0 : ℝ)) ∈ remark1CounterexSet :=
      ⟨by dsimp [R]; linarith [le_max_left 2 (C + 1)], by simp⟩
    have hspec := hbd 0 (R, 0) hR_mem
    have hA0 : (example1Gen 0).compContinuousMultilinearMap (0 : (ℝ × ℝ) [×1]→L[ℝ] ℝ) = 0 := by
      ext; simp
    simp only [deriv_const, iteratedFDeriv_const_of_ne one_ne_zero, Pi.zero_apply] at hspec
    rw [hA0, sub_zero, zero_sub, norm_neg, norm_iteratedFDeriv_one, abs_zero, neg_zero,
      Real.exp_zero, mul_one] at hspec
    have hfeq : (fun μ : ℝ × ℝ ↦ remark1CounterexNonlin μ (0, 0)) =
        (Prod.fst : ℝ × ℝ → ℝ) * Prod.snd := by
      ext μ; simp [remark1CounterexNonlin]
    have hfd : HasFDerivAt ((Prod.fst : ℝ × ℝ → ℝ) * Prod.snd)
        ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + R • ContinuousLinearMap.snd ℝ ℝ ℝ) (R, 0) := by
      rw [add_comm]
      exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (R, (0 : ℝ)))).mul
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (R, (0 : ℝ))))
    rw [hfeq, hfd.fderiv] at hspec
    have hev := ContinuousLinearMap.le_opNorm
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + R • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1)
    have hnorm01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    have hap : ‖((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + R • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (0, 1)‖ = R := by
      simp [Real.norm_of_nonneg (by dsimp [R]; positivity : 0 ≤ R)]
    rw [hap, hnorm01, mul_one] at hev
    have hCR : C + 1 ≤ R := le_max_right 2 (C + 1)
    linarith

/-- Despite the failure of a single global constant at $i = 1$ on `remark1CounterexSet`,
`contDiffOn_odeShadowedSol_of_const_y` yields $C^k$ regularity of $\lambda \mapsto x_\lambda(t)$
on `remark1CounterexSet` for all $k \ge 1$ and $t \in \mathbb{R}$. -/
theorem remark1Counterex_contDiffOn_odeShadowedSol {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    ContDiffOn ℝ (k : ℕ∞)
      (fun p ↦ odeShadowedSol example1Gen (fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
        remark1CounterexNonlin (fun _ _ ↦ 0) p t) remark1CounterexSet := by
  have hG_int := example1_dichotomy.integral_norm_odeGreenKernel_le continuous_const
  have hε_cont : Continuous (fun s : ℝ ↦ Real.exp (-|s|)) :=
    Real.continuous_exp.comp continuous_abs.neg
  have hε_le : ∀ s : ℝ, Real.exp (-|s|) ≤ 1 := fun s ↦
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg s))
  have hε_int : ∀ τ : ℝ, Integrable (fun s ↦ Real.exp (-|s|) *
      ‖odeGreenKernel example1Gen (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) τ s‖) := fun τ ↦
    (hG_int τ).1.mono' (hε_cont.aestronglyMeasurable.mul (hG_int τ).1.aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
        exact (mul_le_mul_of_nonneg_right (hε_le s) (norm_nonneg _)).trans_eq (one_mul _))
  have hL_bdd : BddAbove (Set.range fun τ : ℝ ↦ ∫ s, Real.exp (-|s|) *
      ‖odeGreenKernel example1Gen (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) τ s‖) :=
    ⟨2 * 1 / 1, by
      rintro _ ⟨τ, rfl⟩
      exact (integral_mono (hε_int τ) (hG_int τ).1 fun s ↦
        (mul_le_mul_of_nonneg_right (hε_le s) (norm_nonneg _)).trans_eq (one_mul _)).trans
          (hG_int τ).2⟩
  have hq : odeContractionConst example1Gen (fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
      (fun _ ↦ 0) < 1 := by
    have h0 : odeContractionConst example1Gen (fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
        (fun _ ↦ 0) ≤ 0 := ciSup_le fun _ ↦ by simp
    linarith
  obtain ⟨hopen, -, hpse, hfbd, -⟩ := remark1Counterex_violates_global_firstDeriv
  exact contDiffOn_odeShadowedSol_of_const_y (A := example1Gen)
    (P := fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (f := remark1CounterexNonlin)
    (c := fun _ ↦ 0) (ε := fun s ↦ Real.exp (-|s|)) (y := fun _ _ ↦ 0) (y₀ := fun _ ↦ 0)
    hopen hk (by norm_num : (0 : ℝ) < 4) (fun _ _ ↦ rfl) continuous_const continuous_const
    (fun p _ ↦ continuous_const.mul (Real.continuous_exp.comp (continuous_fst.abs.neg)))
    continuous_const (fun _ ↦ le_rfl) (fun _ _ _ _ _ ↦ by simp [remark1CounterexNonlin])
    (fun _ ↦ by simp) ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩ hq hε_cont (fun _ ↦ Real.exp_pos _)
    hε_int hL_bdd (differentiable_const 0) hpse
    (fun τ ↦ by
      dsimp only [remark1CounterexNonlin]
      exact (((contDiff_fst.comp contDiff_fst).mul
        (contDiff_snd.comp contDiff_fst)).mul contDiff_const).contDiffOn)
    (fun i j hi2 hik hji p hp τ x ↦ hfbd k i j hi2 hik hji p hp τ x) t
end Remark1Counterexample
end Papers.arxiv_2302_12603
end
