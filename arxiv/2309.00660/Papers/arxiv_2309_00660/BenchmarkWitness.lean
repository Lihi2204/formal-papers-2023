module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Giovanni Mascali,
   "Forest fire spreading: a nonlinear stochastic model continuous in space and time",
   arXiv:2309.00660 (v1), https://arxiv.org/abs/2309.00660. Original paper copyright (c) 2023
   Roberto Beneduci, Giovanni Mascali, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2309_00660.SpottingKernel
public import Papers.arxiv_2309_00660.GlobalMemorylessExistence
public import Papers.arxiv_2309_00660.GlobalMemorylessUniqueness
public import Papers.arxiv_2309_00660.GlobalMemorySolution
public import Papers.arxiv_2309_00660.AsymptoticBehaviour
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Planar Wildland Benchmark Domain, Survival Profiles, and Global Solution Instantiations

Formalization in Lean 4 (under standard Lean axioms) of planar wildland instantiations of the
memoryless and memory forest-fire spreading models of Roberto Beneduci and Giovanni Mascali,
*Forest fire spreading: a nonlinear stochastic model continuous in space and time*
(`arXiv:2309.00660v1`), equipped with `table1KernelCoefficients.totalKernel` and normalized
initial sub-probability densities satisfying $\int_\Sigma (\psi^F_0 + \psi^G_0)\,d\mu = 1$.

## Main declarations

* `Papers.arxiv_2309_00660.planarWildlandMeasure`, `table1PlanarKernel`, `planarUniformSubprob`:
  2D disk measure, total kernel $W = W_1 + W_2$, and normalized initial sub-probability densities.
* `Papers.arxiv_2309_00660.table1MemorylessGlobalAssumptions`,
  `table1MemorylessWindowAssumptions`, `table1_memoryless_global_benchmark`: memoryless witnesses,
  integral systems, and probability conservation $\int (\psi^F + \psi^G + \psi^B)\,d\mu = 1$.
* `Papers.arxiv_2309_00660.clampedExpSurvival`, `erlang2Survival`,
  `table1MemoryGlobalAssumptions_exp`, `table1MemoryGlobalAssumptions_rawExp`,
  `table1MemoryGlobalAssumptions_erlang2`, `table1MemoryWindowAssumptions_exp`,
  `table1MemoryWindowAssumptions_erlang2`, `table1_memory_global_benchmark`,
  `table1_memory_global_benchmark_exp`, `table1_memory_global_benchmark_erlang2`: exponential and
  non-memoryless Erlang-2 survival laws, global/window instantiations, and mass conservation.

## Source correspondence

- `Beneduci_Mascali_Manuscript_Arxiv.tex` (`arXiv:2309.00660v1`), Section 2,
  Section 3 (`\label{numsim}`, Table `\ref{tab:1}`, lines 548–576), and Appendix Subsections I–II.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_00660

open MeasureTheory Filter Set
open scoped Topology Interval RealInnerProductSpace

/-! ### 1. Planar 2D Wildland Measure and Benchmark Kernel Regularity -/

/-- Restricted two-dimensional Lebesgue measure on $\overline{B}(0, R) \subset \mathbb{R}^2$. -/
noncomputable def planarWildlandMeasure (R : ℝ) : Measure (Fin 2 → ℝ) :=
  volume.restrict (Metric.closedBall (0 : Fin 2 → ℝ) R)

/-- Definitional unfolding of `planarWildlandMeasure`. -/
theorem planarWildlandMeasure_def (R : ℝ) :
    planarWildlandMeasure R = volume.restrict (Metric.closedBall (0 : Fin 2 → ℝ) R) := by rfl

/-- The restricted Lebesgue measure on any closed planar disk $\overline{B}(0, R)$ is finite. -/
instance isFiniteMeasure_planarWildlandMeasure (R : ℝ) :
    IsFiniteMeasure (planarWildlandMeasure R) :=
  ⟨by simpa [planarWildlandMeasure_def] using measure_closedBall_lt_top⟩

/-- Finiteness of total wildland measure `planarWildlandMeasure R Set.univ ≠ ⊤`. -/
theorem planarWildlandMeasure_univ_ne_top (R : ℝ) : planarWildlandMeasure R Set.univ ≠ ⊤ :=
  measure_ne_top (planarWildlandMeasure R) Set.univ

/-- Strict positivity of `(planarWildlandMeasure R).real Set.univ` whenever $R > 0$. -/
theorem planarWildlandMeasure_real_univ_pos {R : ℝ} (hR : 0 < R) :
    0 < (planarWildlandMeasure R).real Set.univ := by
  rw [planarWildlandMeasure_def, Measure.real_def, Measure.restrict_apply_univ]
  exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 hR).ne'
    measure_closedBall_lt_top.ne

/-- Time-homogeneous planar total spreading kernel $W = W_1 + W_2$ on `Fin 2 → ℝ`. -/
noncomputable def table1PlanarKernel : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ :=
  fun _ x y ↦ table1KernelCoefficients.totalKernel (WithLp.toLp 2 x) (WithLp.toLp 2 y)

/-- Unapplied definitional unfolding of `table1PlanarKernel`. -/
theorem table1PlanarKernel_def : table1PlanarKernel =
    fun _ x y ↦ table1KernelCoefficients.totalKernel (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by rfl

/-- Pointwise evaluation of `table1PlanarKernel`. -/
@[simp, grind =] theorem table1PlanarKernel_apply (t : ℝ) (x y : Fin 2 → ℝ) :
    table1PlanarKernel t x y =
      table1KernelCoefficients.totalKernel (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by rfl

/-- Uniform bounds $0 \le W(t, x, y) \le \overline{W}$ on `table1PlanarKernel`. -/
theorem table1PlanarKernel_bounds (t : ℝ) (x y : Fin 2 → ℝ) :
    0 ≤ table1PlanarKernel t x y ∧
      table1PlanarKernel t x y ≤ table1KernelCoefficients.totalUpperBound :=
  table1KernelCoefficients_totalKernel_bounds (WithLp.toLp 2 x) (WithLp.toLp 2 y)

/-- Joint Borel measurability of `table1PlanarKernel` on $\mathbb{R} \times (\mathbb{R}^2)^2$. -/
theorem measurable_table1PlanarKernel :
    Measurable (fun p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ table1PlanarKernel p.1 p.2.1 p.2.2) := by
  have hcont_sub : Continuous (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      WithLp.toLp 2 q.1 - WithLp.toLp 2 q.2) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp continuous_fst).sub
      ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp continuous_snd)
  have hmeas_norm : Measurable (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      fireDistance (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)) := by
    simpa only [fireDistance_def] using hcont_sub.norm.measurable
  have hmeas_ang : Measurable (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      displacementAngle (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)) := by
    have hcomp : (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        displacementAngle (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)) = fun q ↦ Complex.arg
          (Complex.ofReal (q.1 0 - q.2 0) + Complex.ofReal (q.1 1 - q.2 1) * Complex.I) := by
      ext q; rw [displacementAngle_def, planarAngle_def]; congr 1; apply Complex.ext <;> simp
    rw [hcomp]; exact Complex.measurable_arg.comp (by fun_prop)
  have hrad_m : Measurable (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      table1KernelCoefficients.radiationKernel (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)) := by
    simp_rw [SpreadingKernelCoefficients.radiationKernel_def, radiationKernel_def,
      radiationKernelPolar_def]; fun_prop
  have hspot_m : Measurable (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      table1KernelCoefficients.spottingKernel (WithLp.toLp 2 q.1) (WithLp.toLp 2 q.2)) := by
    simp_rw [SpreadingKernelCoefficients.spottingKernel_def, spottingKernel_def,
      firebrandLandingRadial_def, firebrandAngularFactor_def, firebrandIgnitionGaussian_def]
    refine ((measurable_const.mul (Measurable.ite
      (measurableSet_lt measurable_const hmeas_norm) (by fun_prop) measurable_const)).mul
      (Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
        (by fun_prop) measurable_const)).mul ?_
    have h1 : Continuous (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        ⟪WithLp.toLp 2 q.1 - WithLp.toLp 2 q.2, table1KernelCoefficients.windUnitVector⟫) :=
      continuous_inner.comp (hcont_sub.prodMk continuous_const)
    have h2 : Continuous (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        ⟪WithLp.toLp 2 q.1 - WithLp.toLp 2 q.2, table1KernelCoefficients.windOrthogonalUnit⟫) :=
      continuous_inner.comp (hcont_sub.prodMk continuous_const)
    fun_prop
  simp_rw [table1PlanarKernel_apply, SpreadingKernelCoefficients.totalKernel_apply]
  exact (hrad_m.comp measurable_snd).add (hspot_m.comp measurable_snd)

/-- Continuity of `t ↦ table1PlanarKernel t x y` on $[0, \infty)$ for all planar points. -/
theorem continuousOn_table1PlanarKernel_time (x y : Fin 2 → ℝ) :
    ContinuousOn (fun t ↦ table1PlanarKernel t x y) (Ici 0) := continuousOn_const

/-! ### 2. Normalized Sub-Probability Initial Densities on the 2D Wildland -/

/-- Constant spatial sub-probability density equal to half the reciprocal of the wildland area. -/
noncomputable def planarUniformSubprob (R : ℝ) : (Fin 2 → ℝ) → ℝ :=
  fun _ ↦ 1 / (2 * (planarWildlandMeasure R).real Set.univ)

/-- Definitional unfolding of `planarUniformSubprob`. -/
theorem planarUniformSubprob_def (R : ℝ) (x : Fin 2 → ℝ) :
    planarUniformSubprob R x = 1 / (2 * (planarWildlandMeasure R).real Set.univ) := by rfl

/-- Non-negativity of `planarUniformSubprob R x`. -/
theorem planarUniformSubprob_nonneg (R : ℝ) (x : Fin 2 → ℝ) : 0 ≤ planarUniformSubprob R x := by
  rw [planarUniformSubprob_def]; positivity

/-- Strict positivity of `planarUniformSubprob R x` whenever $R > 0$. -/
theorem planarUniformSubprob_pos {R : ℝ} (hR : 0 < R) (x : Fin 2 → ℝ) :
    0 < planarUniformSubprob R x :=
  div_pos zero_lt_one (mul_pos zero_lt_two (planarWildlandMeasure_real_univ_pos hR))

/-- Pointwise sum identity for `planarUniformSubprob R`. -/
theorem planarUniformSubprob_add_self (R : ℝ) (x : Fin 2 → ℝ) :
    planarUniformSubprob R x + planarUniformSubprob R x =
      1 / (planarWildlandMeasure R).real Set.univ := by rw [planarUniformSubprob_def]; ring

/-- Spatial Borel measurability of `planarUniformSubprob R`. -/
theorem measurable_planarUniformSubprob (R : ℝ) : Measurable (planarUniformSubprob R) :=
  measurable_const

/-- Total initial probability normalization $\int (f + g)\,d\mu = 1$ for $R > 0$. -/
theorem integral_planarUniformSubprob_add_self {R : ℝ} (hR : 0 < R) :
    ∫ x, (planarUniformSubprob R x + planarUniformSubprob R x) ∂planarWildlandMeasure R = 1 := by
  simp_rw [planarUniformSubprob_add_self]; rw [integral_const, smul_eq_mul]
  exact mul_one_div_cancel (planarWildlandMeasure_real_univ_pos hR).ne'

/-! ### 3. Concrete Instantiation of the Memoryless Hypotheses and Global Benchmark Solution -/

/-- Total spatial density cap $M = 1 / |\overline{B}(0, 1)|$ on `planarWildlandMeasure 1`. -/
noncomputable def table1PlanarDensityCap : ℝ := 1 / (planarWildlandMeasure 1).real Set.univ

/-- Definitional unfolding of `table1PlanarDensityCap`. -/
theorem table1PlanarDensityCap_def :
    table1PlanarDensityCap = 1 / (planarWildlandMeasure 1).real Set.univ := by rfl

/-- Strict positivity of `table1PlanarDensityCap`. -/
theorem table1PlanarDensityCap_pos : 0 < table1PlanarDensityCap :=
  one_div_pos.mpr (planarWildlandMeasure_real_univ_pos zero_lt_one)

/-- Explicit contraction time step $T > 0$ on `planarWildlandMeasure 1` for unit burning rate. -/
noncomputable def table1MemorylessStep : ℝ :=
  min (1 / 2) (1 / (8 * table1PlanarDensityCap * (planarWildlandMeasure 1).real Set.univ *
    table1KernelCoefficients.totalUpperBound))

/-- Definitional unfolding of `table1MemorylessStep`. -/
theorem table1MemorylessStep_def : table1MemorylessStep = min (1 / 2)
    (1 / (8 * table1PlanarDensityCap * (planarWildlandMeasure 1).real Set.univ *
      table1KernelCoefficients.totalUpperBound)) := by rfl

/-- Strict positivity of `table1MemorylessStep`. -/
theorem table1MemorylessStep_pos : 0 < table1MemorylessStep := by
  rw [table1MemorylessStep_def]
  have := table1PlanarDensityCap_pos; have := planarWildlandMeasure_real_univ_pos zero_lt_one
  have := table1KernelCoefficients_totalUpperBound_pos; exact lt_min (by norm_num) (by positivity)

/-- Concrete joint instantiation of `MemorylessGlobalAssumptions` on `planarWildlandMeasure 1`. -/
theorem table1MemorylessGlobalAssumptions :
    MemorylessGlobalAssumptions (planarWildlandMeasure 1) (fun _ _ ↦ (1 : ℝ)) table1PlanarKernel
      table1MemorylessStep table1PlanarDensityCap table1KernelCoefficients.totalUpperBound
      (planarUniformSubprob 1) (planarUniformSubprob 1) := by
  have hM := table1PlanarDensityCap_pos; have hW := table1KernelCoefficients_totalUpperBound_pos
  have hμ := planarWildlandMeasure_real_univ_pos zero_lt_one
  have hden : 0 < 8 * table1PlanarDensityCap * (planarWildlandMeasure 1).real Set.univ *
      table1KernelCoefficients.totalUpperBound := by positivity
  have hstep : 2 * table1PlanarDensityCap * (planarWildlandMeasure 1).real Set.univ *
      table1KernelCoefficients.totalUpperBound * table1MemorylessStep ≤ 1 / 4 := by
    have hle : table1MemorylessStep ≤ 1 / (8 * table1PlanarDensityCap *
        (planarWildlandMeasure 1).real Set.univ * table1KernelCoefficients.totalUpperBound) :=
      min_le_right (1 / 2) _
    linarith [(mul_le_mul_of_nonneg_left hle hden.le).trans_eq (mul_one_div_cancel hden.ne')]
  exact MemorylessGlobalAssumptions.of_alpha_le (alpha_bar := 1) table1MemorylessStep_pos hM hW.le
    (planarWildlandMeasure_univ_ne_top 1) (planarUniformSubprob_nonneg 1)
    (planarUniformSubprob_nonneg 1)
    (fun x ↦ by rw [planarUniformSubprob_add_self, table1PlanarDensityCap_def])
    (measurable_planarUniformSubprob 1) (measurable_planarUniformSubprob 1)
    (fun t _ x y ↦ (table1PlanarKernel_bounds t x y).1)
    (fun t _ x y ↦ (table1PlanarKernel_bounds t x y).2) measurable_table1PlanarKernel
    (fun _ _ _ ↦ zero_le_one) (fun _ _ _ ↦ le_rfl) measurable_const
    (by rw [one_mul, table1MemorylessStep_def]; exact min_le_left _ _) hstep

/-- Concrete instantiation of `MemorylessWindowAssumptions` on $[0, T]$. -/
theorem table1MemorylessWindowAssumptions :
    MemorylessWindowAssumptions (planarWildlandMeasure 1) (fun _ _ ↦ (1 : ℝ)) table1PlanarKernel
      0 table1MemorylessStep table1PlanarDensityCap table1KernelCoefficients.totalUpperBound
      (planarUniformSubprob 1) (planarUniformSubprob 1) := by
  simpa using table1MemorylessGlobalAssumptions.toWindowAssumptions 0
    (planarUniformSubprob_nonneg 1) (planarUniformSubprob_nonneg 1)
    (fun x ↦ by rw [planarUniformSubprob_add_self, table1PlanarDensityCap_def])
    (measurable_planarUniformSubprob 1) (measurable_planarUniformSubprob 1)

/-- Global planar wildland benchmark theorem for the memoryless model: strict initial positivity,
global bounds, $|\psi^F|$ and signed systems, and $\int (\psi^F + \psi^G + \psi^B)\,d\mu = 1$. -/
theorem table1_memoryless_global_benchmark :
    let hg := table1MemorylessGlobalAssumptions; let f0 := planarUniformSubprob 1
    let μ1 := planarWildlandMeasure 1
    (∀ x, 0 < memorylessGlobalSolF hg 0 x ∧ 0 < memorylessGlobalSolG hg 0 x) ∧
    (∀ t ≥ 0, ∀ x, 0 ≤ memorylessGlobalSolF hg t x ∧ 0 ≤ memorylessGlobalSolG hg t x ∧
      memorylessGlobalSolF hg t x + memorylessGlobalSolG hg t x ≤ table1PlanarDensityCap) ∧
    (∀ t ≥ 0, ∀ x,
      memorylessGlobalSolF hg t x = f0 x - burntDensity (fun _ _ ↦ (1 : ℝ))
        (memorylessGlobalSolF hg) t x + cumulativeIgnitedDensity μ1 (memorylessGlobalSolG hg)
          table1PlanarKernel (fun s y ↦ |memorylessGlobalSolF hg s y|) t x ∧
      memorylessGlobalSolG hg t x = f0 x - cumulativeIgnitedDensity μ1 (memorylessGlobalSolG hg)
        table1PlanarKernel (fun s y ↦ |memorylessGlobalSolF hg s y|) t x) ∧
    (∀ t ≥ 0, ∀ x,
      memorylessGlobalSolF hg t x = f0 x - burntDensity (fun _ _ ↦ (1 : ℝ))
        (memorylessGlobalSolF hg) t x + cumulativeIgnitedDensity μ1 (memorylessGlobalSolG hg)
          table1PlanarKernel (memorylessGlobalSolF hg) t x ∧
      memorylessGlobalSolG hg t x = f0 x - cumulativeIgnitedDensity μ1 (memorylessGlobalSolG hg)
        table1PlanarKernel (memorylessGlobalSolF hg) t x) ∧
    (∀ t ≥ 0, ∫ x, (memorylessGlobalSolF hg t x + memorylessGlobalSolG hg t x +
      burntDensity (fun _ _ ↦ (1 : ℝ)) (memorylessGlobalSolF hg) t x) ∂μ1 = 1) := by
  dsimp only; set hg := table1MemorylessGlobalAssumptions
  refine ⟨fun x ↦ ?_, fun t ht x ↦ memorylessGlobalSol_bounds hg ht x,
    memorylessGlobalSol_solves_system1 hg, memorylessGlobalSol_solves_signed_system hg,
    fun t ht ↦ ?_⟩
  · rw [memorylessGlobalSolF_zero, memorylessGlobalSolG_zero]
    exact ⟨planarUniformSubprob_pos zero_lt_one x, planarUniformSubprob_pos zero_lt_one x⟩
  · have hsys := memorylessGlobalSol_solves_signed_system hg t ht
    refine integral_total_density_eq_one
      (fun x ↦ by rw [memorylessGlobalSolF_zero]; exact (hsys x).1)
      (fun x ↦ by rw [memorylessGlobalSolG_zero]; exact (hsys x).2) ?_
    simp_rw [memorylessGlobalSolG_zero, memorylessGlobalSolF_zero]
    exact integral_planarUniformSubprob_add_self zero_lt_one

/-! ### 4. Memory Survival Profiles and Global Memory Benchmark Solutions -/

/-- Clamped exponential burning survival probability $\pi(s) = \exp(-\beta \max(s, 0))$. -/
noncomputable def clampedExpSurvival (beta s : ℝ) : ℝ := Real.exp (-beta * max s 0)

/-- Definitional unfolding of `clampedExpSurvival`. -/
theorem clampedExpSurvival_def (beta s : ℝ) :
    clampedExpSurvival beta s = Real.exp (-beta * max s 0) := by rfl

/-- Normalization `clampedExpSurvival beta 0 = 1`. -/
@[simp, grind =] theorem clampedExpSurvival_zero (beta : ℝ) : clampedExpSurvival beta 0 = 1 := by
  simp [clampedExpSurvival_def]

/-- Agreement of `clampedExpSurvival beta s` with `Real.exp (-beta * s)` for $s \ge 0$. -/
theorem clampedExpSurvival_of_nonneg (beta : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    clampedExpSurvival beta s = Real.exp (-beta * s) := by
  rw [clampedExpSurvival_def, max_eq_left hs]

/-- Continuity of `clampedExpSurvival beta` on $\mathbb{R}$. -/
theorem continuous_clampedExpSurvival (beta : ℝ) : Continuous (clampedExpSurvival beta) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const))

/-- Survival bounds $0 \le \mathrm{clampedExpSurvival}\,\beta\,s \le 1$ for $\beta \ge 0$. -/
theorem clampedExpSurvival_bounds {beta : ℝ} (hbeta : 0 ≤ beta) (s : ℝ) :
    0 ≤ clampedExpSurvival beta s ∧ clampedExpSurvival beta s ≤ 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [le_max_right s 0])⟩

/-- Non-memoryless Erlang-2 burning survival $\pi(s) = (1 + \max(s, 0))\exp(-\max(s, 0))$. -/
noncomputable def erlang2Survival (s : ℝ) : ℝ := (1 + max s 0) * Real.exp (-max s 0)

/-- Definitional unfolding of `erlang2Survival`. -/
theorem erlang2Survival_def (s : ℝ) :
    erlang2Survival s = (1 + max s 0) * Real.exp (-max s 0) := by rfl

/-- Normalization `erlang2Survival 0 = 1`. -/
@[simp, grind =] theorem erlang2Survival_zero : erlang2Survival 0 = 1 := by
  simp [erlang2Survival_def]

/-- For $s \ge 0$, `erlang2Survival s = (1 + s) * Real.exp (-s)`. -/
theorem erlang2Survival_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    erlang2Survival s = (1 + s) * Real.exp (-s) := by rw [erlang2Survival_def, max_eq_left hs]

/-- Continuity of `erlang2Survival` on $\mathbb{R}$. -/
theorem continuous_erlang2Survival : Continuous erlang2Survival :=
  (continuous_const.add (continuous_id.max continuous_const)).mul
    (Real.continuous_exp.comp (continuous_id.max continuous_const).neg)

/-- Survival probability bounds $0 \le \mathrm{erlang2Survival}(s) \le 1$ on $\mathbb{R}$. -/
theorem erlang2Survival_bounds (s : ℝ) : 0 ≤ erlang2Survival s ∧ erlang2Survival s ≤ 1 := by
  rw [erlang2Survival_def]; set u := max s 0; have hu : 0 ≤ u := le_max_right s 0
  refine ⟨mul_nonneg (by linarith) (Real.exp_pos _).le, ?_⟩
  exact (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp u])
    (Real.exp_pos _).le).trans_eq ((Real.exp_add u (-u)).symm.trans (by simp))

/-- `erlang2Survival` violates $\pi(s + u) = \pi(s)\pi(u)$ on $[0, \infty)$. -/
theorem erlang2Survival_not_multiplicative :
    ¬ ∀ s ≥ 0, ∀ u ≥ 0, erlang2Survival (s + u) = erlang2Survival s * erlang2Survival u := by
  intro h; have h11 := h 1 zero_le_one 1 zero_le_one
  rw [erlang2Survival_of_nonneg (by norm_num), erlang2Survival_of_nonneg zero_le_one] at h11
  have hexp : Real.exp (-(1 : ℝ)) * Real.exp (-(1 : ℝ)) = Real.exp (-(1 + 1 : ℝ)) := by
    rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_pos (-(1 + 1 : ℝ))]

private theorem table1MemoryGlobalAssumptions_of_survival {pi : ℝ → ℝ} (hpi_cont : Continuous pi)
    (hpi_zero : pi 0 = 1) (hpi_bounds : ∀ s ≥ 0, 0 ≤ pi s ∧ pi s ≤ 1) :
    MemoryGlobalAssumptions (planarWildlandMeasure 1) table1PlanarKernel pi
      (fun x ↦ planarUniformSubprob 1 x + planarUniformSubprob 1 x)
      table1PlanarDensityCap table1KernelCoefficients.totalUpperBound
      (planarUniformSubprob 1) (planarUniformSubprob 1) :=
  ⟨table1PlanarDensityCap_pos.le, table1KernelCoefficients_totalUpperBound_pos.le,
    planarWildlandMeasure_univ_ne_top 1,
    fun x ↦ add_nonneg (planarUniformSubprob_nonneg 1 x) (planarUniformSubprob_nonneg 1 x),
    fun x ↦ by rw [planarUniformSubprob_add_self, table1PlanarDensityCap_def],
    (measurable_planarUniformSubprob 1).add (measurable_planarUniformSubprob 1),
    planarUniformSubprob_nonneg 1, planarUniformSubprob_nonneg 1, fun _ ↦ rfl,
    measurable_planarUniformSubprob 1, measurable_planarUniformSubprob 1,
    fun t _ x y ↦ table1PlanarKernel_bounds t x y,
    measurable_table1PlanarKernel, hpi_cont, hpi_zero, hpi_bounds⟩

/-- Concrete `MemoryGlobalAssumptions` witness for `clampedExpSurvival 1`. -/
theorem table1MemoryGlobalAssumptions_exp :
    MemoryGlobalAssumptions (planarWildlandMeasure 1) table1PlanarKernel (clampedExpSurvival 1)
      (fun x ↦ planarUniformSubprob 1 x + planarUniformSubprob 1 x)
      table1PlanarDensityCap table1KernelCoefficients.totalUpperBound
      (planarUniformSubprob 1) (planarUniformSubprob 1) :=
  table1MemoryGlobalAssumptions_of_survival (continuous_clampedExpSurvival 1)
    (clampedExpSurvival_zero 1) (fun s _ ↦ clampedExpSurvival_bounds zero_le_one s)

/-- Concrete `MemoryGlobalAssumptions` witness directly for `fun s ↦ Real.exp (-s)`. -/
theorem table1MemoryGlobalAssumptions_rawExp :
    MemoryGlobalAssumptions (planarWildlandMeasure 1) table1PlanarKernel (fun s ↦ Real.exp (-s))
      (fun x ↦ planarUniformSubprob 1 x + planarUniformSubprob 1 x)
      table1PlanarDensityCap table1KernelCoefficients.totalUpperBound
      (planarUniformSubprob 1) (planarUniformSubprob 1) :=
  table1MemoryGlobalAssumptions_of_survival (Real.continuous_exp.comp continuous_neg) (by simp)
    (fun _ hs ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩)

/-- Concrete `MemoryGlobalAssumptions` witness for non-memoryless `erlang2Survival`. -/
theorem table1MemoryGlobalAssumptions_erlang2 :
    MemoryGlobalAssumptions (planarWildlandMeasure 1) table1PlanarKernel erlang2Survival
      (fun x ↦ planarUniformSubprob 1 x + planarUniformSubprob 1 x)
      table1PlanarDensityCap table1KernelCoefficients.totalUpperBound
      (planarUniformSubprob 1) (planarUniformSubprob 1) :=
  table1MemoryGlobalAssumptions_of_survival continuous_erlang2Survival erlang2Survival_zero
    (fun s _ ↦ erlang2Survival_bounds s)

private theorem memoryWindowAssumptions_of_global {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {W : ℝ → X → X → ℝ} {pi : ℝ → ℝ} {M : X → ℝ} {M_bar W_bar : ℝ} {psiF0 psiG0 : X → ℝ}
    (hg : MemoryGlobalAssumptions μ W pi M M_bar W_bar psiF0 psiG0) :
    MemoryWindowAssumptions μ W pi M 0 (memoryGlobalStep hg) M_bar W_bar
      (fun t x ↦ psiF0 x * pi t) psiG0 :=
  ⟨le_rfl, memoryGlobalStep_pos hg, hg.M_bar_nonneg, hg.W_bar_nonneg, hg.univ_ne_top, hg.M_nonneg,
    hg.M_le, hg.M_meas, hg.psiG0_nonneg, hg.psiG0_meas,
    fun _ ↦ continuousOn_const.mul hg.pi_cont.continuousOn,
    fun _ _ ↦ hg.psiF0_meas.mul measurable_const,
    fun t ht x ↦ mul_nonneg (hg.psiF0_nonneg x) (hg.pi_bounds t ht.1).1,
    fun t h x ↦ by
      linarith [mul_le_of_le_one_right (hg.psiF0_nonneg x) (hg.pi_bounds t h.1).2, hg.init_sum x],
    fun t ht x y ↦ (hg.W_bounds t ht.1 x y).1, fun t ht x y ↦ (hg.W_bounds t ht.1 x y).2,
    hg.W_meas, hg.pi_cont, hg.pi_zero, hg.pi_bounds,
    by rw [sub_zero]; exact memoryGlobalStep_contraction hg⟩

/-- Concrete `MemoryWindowAssumptions` witness for `clampedExpSurvival 1`. -/
theorem table1MemoryWindowAssumptions_exp :
    MemoryWindowAssumptions (planarWildlandMeasure 1) table1PlanarKernel (clampedExpSurvival 1)
      (fun x ↦ planarUniformSubprob 1 x + planarUniformSubprob 1 x) 0
      (memoryGlobalStep table1MemoryGlobalAssumptions_exp) table1PlanarDensityCap
      table1KernelCoefficients.totalUpperBound
      (fun t x ↦ planarUniformSubprob 1 x * clampedExpSurvival 1 t) (planarUniformSubprob 1) :=
  memoryWindowAssumptions_of_global table1MemoryGlobalAssumptions_exp

/-- Concrete `MemoryWindowAssumptions` witness for `erlang2Survival`. -/
theorem table1MemoryWindowAssumptions_erlang2 :
    MemoryWindowAssumptions (planarWildlandMeasure 1) table1PlanarKernel erlang2Survival
      (fun x ↦ planarUniformSubprob 1 x + planarUniformSubprob 1 x) 0
      (memoryGlobalStep table1MemoryGlobalAssumptions_erlang2) table1PlanarDensityCap
      table1KernelCoefficients.totalUpperBound
      (fun t x ↦ planarUniformSubprob 1 x * erlang2Survival t) (planarUniformSubprob 1) :=
  memoryWindowAssumptions_of_global table1MemoryGlobalAssumptions_erlang2

/-- Planar wildland global memory benchmark theorem for any valid survival profile `pi`:
`memoryGlobalSol hg` belongs to `memoryAdmissibleSet` (`IsMemoryAdmissible`), uniquely solves
`IsMemoryIntegralSolution` in $S$, is a fixed point of `memoryOperatorT`, has strictly positive
initial densities, and conserves total probability $\int (\psi^G + \psi^F + \psi^B)\,d\mu = 1$. -/
theorem table1_memory_global_benchmark {pi : ℝ → ℝ}
    (hg : MemoryGlobalAssumptions (planarWildlandMeasure 1) table1PlanarKernel pi
      (fun x ↦ planarUniformSubprob 1 x + planarUniformSubprob 1 x)
      table1PlanarDensityCap table1KernelCoefficients.totalUpperBound
      (planarUniformSubprob 1) (planarUniformSubprob 1)) :
    let f0 := planarUniformSubprob 1; let M : (Fin 2 → ℝ) → ℝ := fun x ↦ f0 x + f0 x
    IsMemoryAdmissible M f0 f0 (memoryGlobalSolF hg) (memoryGlobalSolG hg) ∧
    memoryGlobalSol hg ∈ memoryAdmissibleSet M f0 f0 ∧
    IsMemoryIntegralSolution (planarWildlandMeasure 1) table1PlanarKernel pi f0 f0
      (memoryGlobalSolF hg) (memoryGlobalSolG hg) ∧
    (∀ phi ∈ memoryAdmissibleSet M f0 f0,
      IsMemoryIntegralSolution (planarWildlandMeasure 1) table1PlanarKernel pi f0 f0 phi.1 phi.2 →
      ∀ t ≥ 0, ∀ x, phi.1 t x = memoryGlobalSolF hg t x ∧ phi.2 t x = memoryGlobalSolG hg t x) ∧
    (∀ t ≥ 0, ∀ x,
      (memoryOperatorT (planarWildlandMeasure 1) table1PlanarKernel pi
        (memoryGlobalSol hg)).1 t x = (memoryGlobalSol hg).1 t x ∧
      (memoryOperatorT (planarWildlandMeasure 1) table1PlanarKernel pi
        (memoryGlobalSol hg)).2 t x = (memoryGlobalSol hg).2 t x) ∧
    (∀ x, 0 < memoryGlobalSolF hg 0 x ∧ 0 < memoryGlobalSolG hg 0 x) ∧
    (∀ t ≥ 0, ∫ x, (memoryGlobalSolG hg t x + memoryGlobalSolF hg t x +
      memoryBurntDensity (memoryGlobalSolG hg) (memoryGlobalSolF hg) t x)
      ∂(planarWildlandMeasure 1) = 1) := by
  dsimp only; let f0 := planarUniformSubprob 1; let M : (Fin 2 → ℝ) → ℝ := fun x ↦ f0 x + f0 x
  have hadm := memoryGlobalSol_admissible hg
  have hmem : memoryGlobalSol hg ∈ memoryAdmissibleSet M f0 f0 := by
    rw [mem_memoryAdmissibleSet_iff, memoryGlobalSol_fst, memoryGlobalSol_snd]; exact hadm
  refine ⟨hadm, hmem, memoryGlobalSol_isSolution hg, fun phi hS hsol t ht x ↦
    memoryGlobalSol_unique hg ((mem_memoryAdmissibleSet_iff M f0 f0 phi).mp hS) hsol ht x,
    fun t ht x ↦ ?_, fun x ↦ ?_, fun t _ ↦ integral_memory_total_density_eq_one ?_ t⟩
  · simpa only [memoryOperatorT_fst, memoryOperatorT_snd, memoryGlobalSol_fst,
      memoryGlobalSol_snd] using memoryGlobalSol_isFixedPt_memoryOperatorT hg t ht x
  · rw [(memoryGlobalSol_zero hg x).1, (memoryGlobalSol_zero hg x).2]
    exact ⟨planarUniformSubprob_pos zero_lt_one x, planarUniformSubprob_pos zero_lt_one x⟩
  · simp_rw [show ∀ x, memoryGlobalSolG hg 0 x + memoryGlobalSolF hg 0 x = f0 x + f0 x from
      fun x ↦ congrArg₂ (· + ·) (memoryGlobalSol_zero hg x).2 (memoryGlobalSol_zero hg x).1]
    exact integral_planarUniformSubprob_add_self zero_lt_one

/-- Unconditional global memory benchmark instantiation for exponential survival
(`clampedExpSurvival 1` and `fun s ↦ Real.exp (-s)`), proving both global solutions coincide on
$[0, \infty)$, solve the exponential memory integral system, and conserve unit probability. -/
theorem table1_memory_global_benchmark_exp :
    let hg := table1MemoryGlobalAssumptions_exp
    let f0 := planarUniformSubprob 1
    IsMemoryAdmissible (fun x ↦ f0 x + f0 x) f0 f0 (memoryGlobalSolF hg) (memoryGlobalSolG hg) ∧
    IsMemoryIntegralSolution (planarWildlandMeasure 1) table1PlanarKernel (clampedExpSurvival 1)
      f0 f0 (memoryGlobalSolF hg) (memoryGlobalSolG hg) ∧
    IsMemoryIntegralSolution (planarWildlandMeasure 1) table1PlanarKernel (fun s ↦ Real.exp (-s))
      f0 f0 (memoryGlobalSolF hg) (memoryGlobalSolG hg) ∧
    (∀ t ≥ 0, ∀ x,
      memoryGlobalSolF hg t x = memoryGlobalSolF table1MemoryGlobalAssumptions_rawExp t x ∧
      memoryGlobalSolG hg t x = memoryGlobalSolG table1MemoryGlobalAssumptions_rawExp t x) ∧
    (∀ t ≥ 0, ∫ x, (memoryGlobalSolG hg t x + memoryGlobalSolF hg t x +
      memoryBurntDensity (memoryGlobalSolG hg) (memoryGlobalSolF hg) t x)
      ∂(planarWildlandMeasure 1) = 1) := by
  dsimp only; set hg := table1MemoryGlobalAssumptions_exp
  have hb := table1_memory_global_benchmark hg
  have hraw : IsMemoryIntegralSolution (planarWildlandMeasure 1) table1PlanarKernel
      (fun s ↦ Real.exp (-s)) (planarUniformSubprob 1) (planarUniformSubprob 1)
      (memoryGlobalSolF hg) (memoryGlobalSolG hg) := by
    refine ⟨hb.2.2.1.init_F, hb.2.2.1.init_G, fun t ht x ↦ ?_, hb.2.2.1.eq_G⟩
    rw [hb.2.2.1.eq_F t ht x, clampedExpSurvival_of_nonneg 1 ht, neg_one_mul]; congr 1
    rw [memorySurvivingIgnited_def, memorySurvivingIgnited_def]
    refine intervalIntegral.integral_congr fun tau htau ↦ ?_
    rw [uIcc_of_le ht] at htau
    rw [clampedExpSurvival_of_nonneg 1 (sub_nonneg.mpr htau.2), neg_one_mul]
  exact ⟨hb.1, hb.2.2.1, hraw,
    fun t ht x ↦ memoryGlobalSol_unique table1MemoryGlobalAssumptions_rawExp hb.1 hraw ht x,
    hb.2.2.2.2.2.2⟩

/-- Unconditional global memory benchmark instantiation on `planarWildlandMeasure 1` for genuinely
non-memoryless Erlang-2 survival `erlang2Survival`. -/
theorem table1_memory_global_benchmark_erlang2 :
    let hg := table1MemoryGlobalAssumptions_erlang2
    let f0 := planarUniformSubprob 1
    memoryGlobalSol hg ∈ memoryAdmissibleSet (fun x ↦ f0 x + f0 x) f0 f0 ∧
    IsMemoryIntegralSolution (planarWildlandMeasure 1) table1PlanarKernel erlang2Survival
      f0 f0 (memoryGlobalSolF hg) (memoryGlobalSolG hg) ∧
    (∀ t ≥ 0, ∀ x,
      (memoryOperatorT (planarWildlandMeasure 1) table1PlanarKernel erlang2Survival
        (memoryGlobalSol hg)).1 t x = (memoryGlobalSol hg).1 t x ∧
      (memoryOperatorT (planarWildlandMeasure 1) table1PlanarKernel erlang2Survival
        (memoryGlobalSol hg)).2 t x = (memoryGlobalSol hg).2 t x) ∧
    (∀ x, 0 < memoryGlobalSolF hg 0 x ∧ 0 < memoryGlobalSolG hg 0 x) ∧
    (∀ t ≥ 0, ∫ x, (memoryGlobalSolG hg t x + memoryGlobalSolF hg t x +
      memoryBurntDensity (memoryGlobalSolG hg) (memoryGlobalSolF hg) t x)
      ∂(planarWildlandMeasure 1) = 1) := by
  dsimp only; have hb := table1_memory_global_benchmark table1MemoryGlobalAssumptions_erlang2
  exact ⟨hb.2.1, hb.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2⟩

/-! ### 5. Uniqueness and Asymptotic Extinction on the Planar Wildland Benchmarks -/

/-- Global uniqueness and asymptotic extinction $\lim_{t \to \infty} \psi^F(t, \mathbf{x}) = 0$
for the planar wildland memoryless benchmark `table1MemorylessGlobalAssumptions`. -/
theorem table1_memoryless_uniqueness_and_decay :
    let hg := table1MemorylessGlobalAssumptions
    let f0 := planarUniformSubprob 1
    let μ1 := planarWildlandMeasure 1
    (∀ phiF phiG : ℝ → (Fin 2 → ℝ) → ℝ,
      (∀ x, ContinuousOn (fun t ↦ phiF t x) (Ici 0)) →
      (∀ x, ContinuousOn (fun t ↦ phiG t x) (Ici 0)) →
      (∀ t, 0 ≤ t → Measurable (phiF t)) →
      (∀ t, 0 ≤ t → Measurable (phiG t)) →
      (∀ t, 0 ≤ t → ∀ x, 0 ≤ phiF t x) →
      (∀ t, 0 ≤ t → ∀ x, 0 ≤ phiG t x) →
      (∀ t, 0 ≤ t → ∀ x,
        phiF t x = f0 x - burntDensity (fun _ _ ↦ (1 : ℝ)) phiF t x +
          cumulativeIgnitedDensity μ1 phiG table1PlanarKernel phiF t x ∧
        phiG t x = f0 x - cumulativeIgnitedDensity μ1 phiG table1PlanarKernel phiF t x) →
      ∀ t, 0 ≤ t → ∀ x,
        phiF t x = memorylessGlobalSolF hg t x ∧ phiG t x = memorylessGlobalSolG hg t x) ∧
    (∀ x, Tendsto (fun t ↦ memorylessGlobalSolF hg t x) atTop (𝓝 0)) := by
  dsimp only; set hg := table1MemorylessGlobalAssumptions
  refine ⟨fun phiF phiG hFc hGc hFm hGm hFnn hGnn hsol ↦ ?_, fun x ↦
    tendsto_memorylessGlobalSolF_atTop_nhds_zero_of_lower_bound hg zero_lt_one (fun _ _ ↦ le_rfl)⟩
  have hsum_le : ∀ t, 0 ≤ t → ∀ x, phiF t x + phiG t x ≤ table1PlanarDensityCap := fun t ht x ↦ by
    have hB_nn : 0 ≤ burntDensity (fun _ _ ↦ (1 : ℝ)) phiF t x := by
      rw [burntDensity_def]
      exact intervalIntegral.integral_nonneg ht fun s hs ↦
        mul_nonneg zero_le_one (hFnn s hs.1 x)
    linarith [(hsol t ht x).1, (hsol t ht x).2, hB_nn, hg.f_add_g_le x]
  exact memorylessGlobalSol_unique_signed hg hFc hGc hFnn
    (fun t ht x ↦ by linarith [hsum_le t ht x, hGnn t ht x, hg.M_pos])
    hGnn (fun t ht x ↦ by linarith [hsum_le t ht x, hFnn t ht x]) hFm hGm hsol

/-- Asymptotic extinction $\lim_{t \to \infty} \psi^F(t, \mathbf{x}) = 0$ for both planar wildland
exponential memory benchmark solutions (`table1MemoryGlobalAssumptions_rawExp` and
`table1MemoryGlobalAssumptions_exp`). -/
theorem table1_memory_exp_decay :
    (∀ x, Tendsto (fun t ↦ memoryGlobalSolF table1MemoryGlobalAssumptions_rawExp t x)
      atTop (𝓝 0)) ∧
    (∀ x, Tendsto (fun t ↦ memoryGlobalSolF table1MemoryGlobalAssumptions_exp t x)
      atTop (𝓝 0)) := by
  have hraw : ∀ x, Tendsto (fun t ↦ memoryGlobalSolF table1MemoryGlobalAssumptions_rawExp t x)
      atTop (𝓝 0) := by
    have hg1 : MemoryGlobalAssumptions (planarWildlandMeasure 1) table1PlanarKernel
        (fun s ↦ Real.exp (-(1 : ℝ) * s))
        (fun x ↦ planarUniformSubprob 1 x + planarUniformSubprob 1 x)
        table1PlanarDensityCap table1KernelCoefficients.totalUpperBound
        (planarUniformSubprob 1) (planarUniformSubprob 1) := by
      simpa only [neg_one_mul] using table1MemoryGlobalAssumptions_rawExp
    intro x
    refine (tendsto_memoryGlobalSolF_exp_atTop_nhds_zero hg1 zero_lt_one x).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (memoryGlobalSol_unique hg1
      (memoryGlobalSol_admissible table1MemoryGlobalAssumptions_rawExp)
      (by simpa only [neg_one_mul] using
        memoryGlobalSol_isSolution table1MemoryGlobalAssumptions_rawExp) ht x).1.symm
  refine ⟨hraw, fun x ↦ (hraw x).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (table1_memory_global_benchmark_exp.2.2.2.1 t ht x).1.symm

end Papers.arxiv_2309_00660

end
