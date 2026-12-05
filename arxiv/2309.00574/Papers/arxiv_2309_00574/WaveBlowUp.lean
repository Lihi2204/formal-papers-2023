module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On blow-up
   conditions for nonlinear higher order evolution inequalities", arXiv:2309.00574,
   https://arxiv.org/abs/2309.00574, DOI: https://doi.org/10.1007/s00028-024-01027-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00574.StationaryLiouville

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Semilinear Wave Blow-Up Corollaries, General ODE Converse, and Kato Condition

Corollaries 1 and 2 for the semilinear wave inequality and equation $u_{tt} - \Delta u \ge f(|u|)$
in $\mathbb{R}_+^{n+1}$, the general-$f$ positive spatially homogeneous global weak-solution
converse when the upper integral condition fails, the exact 1D wave triviality dichotomy, and the
Kato power-law blow-up criterion and exactness under standard Lean axioms for A. A. Kon'kov and
A. E. Shishkov, *On blow-up conditions for nonlinear higher order evolution inequalities*
(`sn-konkov-shishkov.tex`, `arXiv:2309.00574`).

## Main declarations
- **Corollary 1 (1D semilinear wave)**:
  `globalWeakSolution_wave_one_dim_trivial_of_eventually_ballIntegral_nonneg`,
  `globalWeakSolution_wave_one_dim_trivial_of_monotone_ballIntegral`,
  `globalWeakSolution_wave_one_dim_trivial`, `globalWeakEquationSolution_wave_one_dim_trivial`,
  `not_exists_globalWeakSolution_wave_one_dim_of_ne_zero`.
- **Corollary 2 ($n \ge 2$ semilinear wave)**:
  `globalWeakSolution_wave_high_dim_trivial_of_eventually_ballIntegral_nonneg`,
  `globalWeakSolution_wave_high_dim_trivial_of_monotone_ballIntegral`,
  `globalWeakSolution_wave_high_dim_trivial`, `globalWeakEquationSolution_wave_high_dim_trivial`,
  `not_exists_globalWeakSolution_wave_high_dim_of_ne_zero`.
- **General-$f$ ODE converse and exact 1D dichotomy**:
  `exists_positive_wave_solution_of_not_hasFiniteWaveUpperIntegral`,
  `wave_one_dim_trivial_iff_hasFiniteWaveUpperIntegral`.
- **Kato power-law blow-up and exactness**:
  `hasFiniteWaveUpperIntegral_rpow_iff`, `hasInfiniteWaveLowerIntegral_rpow_iff`,
  `globalWeakSolution_wave_rpow_one_dim_trivial`, `globalWeakSolution_wave_rpow_kato_trivial`,
  `exists_positive_globalWeakSolution_wave_rpow_of_le_one`.

## Source correspondence (`sn-konkov-shishkov.tex`)
- Section 2 (`\label{main}`, lines 612–696): `\label{WE}`, `\label{R2.2.1}`.
- Section 4, Remark 3 (`\label{R3.1}`, lines 4012–4035): concentric open-ball initial-trace
  variants `*_of_eventually_ballIntegral_nonneg` and `*_of_monotone_ballIntegral`.

## Formalization Notes
None.
-/

public section

open Filter Finset Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ContDiff

namespace Papers.arxiv_2309_00574

/-! ### 1. Corollaries 1 & 2: Triviality and Blow-Up for the Semilinear Wave Problem -/

section WaveCorollaries

private lemma hasFiniteUpperTimeAndSpace_of_wave {f : ℝ → ℝ} (hf : IsAdmissibleNonlinearity 1 f)
    (hw : HasFiniteWaveUpperIntegral f) :
    HasFiniteUpperTimeIntegral 2 f ∧ HasFiniteUpperSpaceIntegral 2 1 f :=
  (hasFiniteWaveUpperIntegral_iff_time_and_space fun _ hζ ↦
    hf.nonneg (zero_le_one.trans hζ.le)).mp hw

private lemma wave_high_dim_conds {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ n ∧ ((2 : ℕ) : ℝ) * (1 - 1 / ((2 : ℕ) : ℝ)) < (n : ℝ) ∧
      1 - ((2 : ℕ) : ℝ) / n < 1 :=
  ⟨by omega, by norm_num; omega,
    sub_lt_self 1 (div_pos (by norm_num) (by positivity))⟩

/-- Corollary 1 (`\label{C2.2}`, ball-integral form): for $n = 1$, if $f$ satisfies
`IsAdmissibleNonlinearity 1 f` and $\int_1^\infty (f(\zeta)\zeta)^{-1/2}\,d\zeta < \infty$, and
$u_1$ has eventually nonnegative concentric ball integrals, then every global weak solution of
$u_{tt} - \Delta u \ge f(|u|)$ is a.e. zero on $\mathbb{R}_+^2$. -/
theorem globalWeakSolution_wave_one_dim_trivial_of_eventually_ballIntegral_nonneg
    {f : ℝ → ℝ} {uInit : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ}
    {u : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity 1 f)
    (huInit : ∀ i : Fin 2, MemLocLpSpace 1 1 (uInit i))
    (hball : HasEventuallyNonnegBallIntegral 1 (uInit 1))
    (hw : HasFiniteWaveUpperIntegral f)
    (hu : IsGlobalWeakSolution 1 2 2 1 (waveCoeff 1) uInit f u) :
    IsTrivialOnHalfSpace 1 u := by
  obtain ⟨ht, hsp⟩ := hasFiniteUpperTimeAndSpace_of_wave hf hw
  exact globalWeakSolution_trivial_low_dim_of_eventually_ballIntegral_nonneg
    le_rfl (by norm_num) (by norm_num) zero_lt_one zero_lt_one (by norm_num)
    (isAdmissibleOperator_waveCoeff 1) huInit hball hf ht hsp hu

/-- Corollary 1 (`\label{C2.2}`, monotone ball-integral form): for $n = 1$, if
$r \mapsto \int_{B_r(0)} u_1(x)\,dx$ is nondecreasing and nonnegative near infinity and
$\int_1^\infty (f(\zeta)\zeta)^{-1/2}\,d\zeta < \infty$, then every global weak solution of
$u_{tt} - \Delta u \ge f(|u|)$ is a.e. zero on $\mathbb{R}_+^2$. -/
theorem globalWeakSolution_wave_one_dim_trivial_of_monotone_ballIntegral
    {f : ℝ → ℝ} {uInit : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ}
    {u : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity 1 f)
    (huInit : ∀ i : Fin 2, MemLocLpSpace 1 1 (uInit i))
    (hball : HasEventuallyMonotoneNonnegBallIntegral 1 (uInit 1))
    (hw : HasFiniteWaveUpperIntegral f)
    (hu : IsGlobalWeakSolution 1 2 2 1 (waveCoeff 1) uInit f u) :
    IsTrivialOnHalfSpace 1 u :=
  globalWeakSolution_wave_one_dim_trivial_of_eventually_ballIntegral_nonneg hf huInit
    hball.hasEventuallyNonnegBallIntegral hw hu

/-- Corollary 1: for $n = 1$, if $u_1 \ge 0$ a.e. and
$\int_1^\infty (f(\zeta)\zeta)^{-1/2}\,d\zeta < \infty$, then every global weak solution of
$u_{tt} - \Delta u \ge f(|u|)$ is a.e. zero on $\mathbb{R}_+^2$. -/
theorem globalWeakSolution_wave_one_dim_trivial
    {f : ℝ → ℝ} {uInit : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ}
    {u : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity 1 f)
    (huInit : ∀ i : Fin 2, MemLocLpSpace 1 1 (uInit i))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit 1 x)
    (hw : HasFiniteWaveUpperIntegral f)
    (hu : IsGlobalWeakSolution 1 2 2 1 (waveCoeff 1) uInit f u) :
    IsTrivialOnHalfSpace 1 u := by
  obtain ⟨ht, hsp⟩ := hasFiniteUpperTimeAndSpace_of_wave hf hw
  exact globalWeakSolution_trivial_low_dim
    le_rfl (by norm_num) (by norm_num) zero_lt_one zero_lt_one (by norm_num)
    (isAdmissibleOperator_waveCoeff 1) huInit huInit_nn hf ht hsp hu

/-- Corollary 1 (`\label{C2.2}`, equation form): for $n = 1$, if $u_1 \ge 0$ a.e. and
$\int_1^\infty (f(\zeta)\zeta)^{-1/2}\,d\zeta < \infty$, then every global weak solution of
$u_{tt} - \Delta u = f(|u|)$ is a.e. zero on $\mathbb{R}_+^2$. -/
theorem globalWeakEquationSolution_wave_one_dim_trivial
    {f : ℝ → ℝ} {uInit : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ}
    {u : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity 1 f)
    (huInit : ∀ i : Fin 2, MemLocLpSpace 1 1 (uInit i))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit 1 x)
    (hw : HasFiniteWaveUpperIntegral f)
    (hu : IsGlobalWeakEquationSolution 1 2 2 1 (waveCoeff 1) uInit f u) :
    IsTrivialOnHalfSpace 1 u :=
  globalWeakSolution_wave_one_dim_trivial hf huInit huInit_nn hw hu.isGlobalWeakSolution

/-- Finite-time blow-up for the 1D semilinear wave inequality when $u_1 \ge 0$ a.e.,
$u_1 \neq 0$ a.e., and $\int_1^\infty (f(\zeta)\zeta)^{-1/2}\,d\zeta < \infty$. -/
theorem not_exists_globalWeakSolution_wave_one_dim_of_ne_zero
    {f : ℝ → ℝ} {uInit : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : IsAdmissibleNonlinearity 1 f)
    (huInit : ∀ i : Fin 2, MemLocLpSpace 1 1 (uInit i))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit 1 x)
    (huInit_ne : ¬ (uInit 1 =ᵐ[volume] 0))
    (hw : HasFiniteWaveUpperIntegral f) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ,
      IsGlobalWeakSolution 1 2 2 1 (waveCoeff 1) uInit f u := by
  obtain ⟨ht, hsp⟩ := hasFiniteUpperTimeAndSpace_of_wave hf hw
  exact not_exists_globalWeakSolution_low_dim_of_ne_zero
    le_rfl (by norm_num) (by norm_num) zero_lt_one zero_lt_one (by norm_num)
    (isAdmissibleOperator_waveCoeff 1) huInit huInit_nn huInit_ne hf ht hsp

/-- Corollary 2 (`\label{C2.3}`, ball-integral form): for $n \ge 2$, under
$\int_1^\infty (f(\zeta)\zeta)^{-1/2}\,d\zeta < \infty$,
$\int_0^1 f(r) r^{-(2 + 2 / (n - 1))}\,dr = \infty$, and eventual nonnegativity of concentric ball
integrals of $u_1$, every global weak solution of $u_{tt} - \Delta u \ge f(|u|)$ is a.e. zero on
$\mathbb{R}_+^{n+1}$. -/
theorem globalWeakSolution_wave_high_dim_trivial_of_eventually_ballIntegral_nonneg
    {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    {uInit : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity 1 f)
    (huInit : ∀ i : Fin 2, MemLocLpSpace n 1 (uInit i))
    (hball : HasEventuallyNonnegBallIntegral n (uInit 1))
    (hw : HasFiniteWaveUpperIntegral f)
    (hlow : HasInfiniteWaveLowerIntegral n f)
    (hu : IsGlobalWeakSolution n 2 2 1 (waveCoeff n) uInit f u) :
    IsTrivialOnHalfSpace n u := by
  obtain ⟨hn1, hdim, hp_gt⟩ := wave_high_dim_conds hn
  obtain ⟨ht, hsp⟩ := hasFiniteUpperTimeAndSpace_of_wave hf hw
  exact globalWeakSolution_trivial_supercritical_of_eventually_ballIntegral_nonneg
    hn1 (by norm_num) (by norm_num) zero_lt_one zero_lt_one hdim hp_gt
    (isAdmissibleOperator_waveCoeff n) huInit hball hf ht hsp
    ((hasInfiniteWaveLowerIntegral_iff_critical hn).mp hlow) hu

/-- Corollary 2 (`\label{C2.3}`, monotone ball-integral form): for $n \ge 2$, under the upper and
lower wave integral conditions and eventual monotonicity and nonnegativity of concentric ball
integrals of $u_1$, every global weak solution of $u_{tt} - \Delta u \ge f(|u|)$ is a.e. zero on
$\mathbb{R}_+^{n+1}$. -/
theorem globalWeakSolution_wave_high_dim_trivial_of_monotone_ballIntegral
    {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    {uInit : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity 1 f)
    (huInit : ∀ i : Fin 2, MemLocLpSpace n 1 (uInit i))
    (hball : HasEventuallyMonotoneNonnegBallIntegral n (uInit 1))
    (hw : HasFiniteWaveUpperIntegral f)
    (hlow : HasInfiniteWaveLowerIntegral n f)
    (hu : IsGlobalWeakSolution n 2 2 1 (waveCoeff n) uInit f u) :
    IsTrivialOnHalfSpace n u :=
  globalWeakSolution_wave_high_dim_trivial_of_eventually_ballIntegral_nonneg hn hf huInit
    hball.hasEventuallyNonnegBallIntegral hw hlow hu

/-- Corollary 2: for $n \ge 2$, if $u_1 \ge 0$ a.e.,
$\int_1^\infty (f(\zeta)\zeta)^{-1/2}\,d\zeta < \infty$, and
$\int_0^1 f(r) r^{-(2 + 2 / (n - 1))}\,dr = \infty$, then every global weak solution of
$u_{tt} - \Delta u \ge f(|u|)$ is a.e. zero on $\mathbb{R}_+^{n+1}$. -/
theorem globalWeakSolution_wave_high_dim_trivial
    {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    {uInit : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity 1 f)
    (huInit : ∀ i : Fin 2, MemLocLpSpace n 1 (uInit i))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit 1 x)
    (hw : HasFiniteWaveUpperIntegral f)
    (hlow : HasInfiniteWaveLowerIntegral n f)
    (hu : IsGlobalWeakSolution n 2 2 1 (waveCoeff n) uInit f u) :
    IsTrivialOnHalfSpace n u := by
  obtain ⟨hn1, hdim, hp_gt⟩ := wave_high_dim_conds hn
  obtain ⟨ht, hsp⟩ := hasFiniteUpperTimeAndSpace_of_wave hf hw
  exact globalWeakSolution_trivial_supercritical
    hn1 (by norm_num) (by norm_num) zero_lt_one zero_lt_one hdim hp_gt
    (isAdmissibleOperator_waveCoeff n) huInit huInit_nn hf ht hsp
    ((hasInfiniteWaveLowerIntegral_iff_critical hn).mp hlow) hu

/-- Corollary 2 (`\label{C2.3}`, equation form): for $n \ge 2$, if $u_1 \ge 0$ a.e.,
$\int_1^\infty (f(\zeta)\zeta)^{-1/2}\,d\zeta < \infty$, and
$\int_0^1 f(r) r^{-(2 + 2 / (n - 1))}\,dr = \infty$, then every global weak solution of
$u_{tt} - \Delta u = f(|u|)$ is a.e. zero on $\mathbb{R}_+^{n+1}$. -/
theorem globalWeakEquationSolution_wave_high_dim_trivial
    {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    {uInit : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity 1 f)
    (huInit : ∀ i : Fin 2, MemLocLpSpace n 1 (uInit i))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit 1 x)
    (hw : HasFiniteWaveUpperIntegral f)
    (hlow : HasInfiniteWaveLowerIntegral n f)
    (hu : IsGlobalWeakEquationSolution n 2 2 1 (waveCoeff n) uInit f u) :
    IsTrivialOnHalfSpace n u :=
  globalWeakSolution_wave_high_dim_trivial hn hf huInit huInit_nn hw hlow hu.isGlobalWeakSolution

/-- Finite-time blow-up for the $n$-dimensional ($n \ge 2$) semilinear wave inequality when
$u_1 \ge 0$ a.e., $u_1 \neq 0$ a.e., $\int_1^\infty (f(\zeta)\zeta)^{-1/2}\,d\zeta < \infty$, and
$\int_0^1 f(r) r^{-(2 + 2 / (n - 1))}\,dr = \infty$. -/
theorem not_exists_globalWeakSolution_wave_high_dim_of_ne_zero
    {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    {uInit : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsAdmissibleNonlinearity 1 f)
    (huInit : ∀ i : Fin 2, MemLocLpSpace n 1 (uInit i))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit 1 x)
    (huInit_ne : ¬ (uInit 1 =ᵐ[volume] 0))
    (hw : HasFiniteWaveUpperIntegral f)
    (hlow : HasInfiniteWaveLowerIntegral n f) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      IsGlobalWeakSolution n 2 2 1 (waveCoeff n) uInit f u := by
  obtain ⟨hn1, hdim, hp_gt⟩ := wave_high_dim_conds hn
  obtain ⟨ht, hsp⟩ := hasFiniteUpperTimeAndSpace_of_wave hf hw
  exact not_exists_globalWeakSolution_supercritical_of_ne_zero
    hn1 (by norm_num) (by norm_num) zero_lt_one zero_lt_one hdim hp_gt
    (isAdmissibleOperator_waveCoeff n) huInit huInit_nn huInit_ne hf ht hsp
    ((hasInfiniteWaveLowerIntegral_iff_critical hn).mp hlow)

end WaveCorollaries

/-! ### 2. Remark 2: General-$f$ ODE Converse and Exact 1D Wave Dichotomy -/

section GeneralWaveConverse

private lemma memLocLpHalfSpace_of_continuous_wave (n : ℕ) (q : ℝ≥0∞)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hu : Continuous u) : MemLocLpHalfSpace n q u := by
  rw [memLocLpHalfSpace_iff]; intro r _
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n) × ℝ) r).exists_bound_of_continuousOn
      hu.continuousOn
  have hsub : scaledCylinder n r 1 ⊆ Metric.closedBall 0 r := fun z hz ↦ by
    rcases mem_scaledCylinder.mp hz with ⟨hz1, hz2_pos, hz2_lt⟩; rw [Real.rpow_one] at hz2_lt
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le hz1.le ((abs_of_pos hz2_pos).trans_le hz2_lt.le)
  have : IsFiniteMeasure (volume.restrict (scaledCylinder n r 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_scaledCylinder_lt_top n r 1⟩
  exact (memLp_top_of_bound hu.aestronglyMeasurable C (ae_restrict_of_forall_mem
    (measurableSet_scaledCylinder n r 1) fun z hz ↦ hC z (hsub hz))).mono_exponent le_top

private lemma restrict_upperHalfSpace_eq_prod_wave (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)).restrict (upperHalfSpace n) =
      volume.prod (volume.restrict (Set.Ioi (0 : ℝ))) := by
  rw [upperHalfSpace_def, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

private lemma contDiff_iteratedDeriv_top_wave (k : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k g) :=
  contDiff_of_differentiable_iteratedDeriv fun m _ ↦ by
    rw [show iteratedDeriv m (iteratedDeriv k g) = iteratedDeriv (m + k) g from
      funext fun _ ↦ by simp [iteratedDeriv_eq_iterate, Function.iterate_add_apply]]
    exact hg.differentiable_iteratedDeriv (m + k) (mod_cast ENat.natCast_lt_top (m + k))

private lemma setIntegral_Ioi_eq_intervalIntegral_zero_gt {h : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hint : IntegrableOn h (Set.Ioc 0 R) volume) (hsupp : ∀ r : ℝ, R < r → h r = 0) :
    (∫ r in Set.Ioi (0 : ℝ), h r) = ∫ r in (0 : ℝ)..R, h r := by
  have hIoi0 : ∫ r in Set.Ioi R, h r = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ hsupp r hr
  have hsplit : (∫ r in Set.Ioi (0 : ℝ), h r) =
      (∫ r in Set.Ioc 0 R, h r) + ∫ r in Set.Ioi R, h r := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hR,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint
        (integrableOn_zero.congr_fun (fun r hr ↦ (hsupp r hr).symm) measurableSet_Ioi)]
  rw [hsplit, hIoi0, add_zero, intervalIntegral.integral_of_le hR]

private lemma continuousOn_inverse_of_strictMonoOn_Ici {Φ : ℝ → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_mono : StrictMono Φ) (hΦ_atTop : Tendsto Φ Filter.atTop Filter.atTop) (hΦ1 : Φ 1 = 0) :
    ∃ w : ℝ → ℝ, Continuous w ∧ (∀ t : ℝ, 1 ≤ w t) ∧ w 0 = 1 ∧ (∀ t : ℝ, 0 ≤ t → Φ (w t) = t) := by
  have hIci_sub : Set.Ici (0 : ℝ) ⊆ Φ '' Set.Ici 1 := by
    simpa only [hΦ1] using intermediate_value_Ici (a := (1 : ℝ)) hΦ_cont.continuousOn hΦ_atTop
  have hsurj : ∀ t : ℝ, 0 ≤ t → ∃ s ∈ Set.Ici (1 : ℝ), Φ s = t := fun t ht ↦ hIci_sub ht
  choose w₀ hw₀_mem hw₀_eq using fun t : Set.Ici (0 : ℝ) ↦ hsurj t.1 t.2
  have hw₀_cont : Continuous w₀ := by
    refine continuous_iff_continuousAt.mpr fun t ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    let s := w₀ t
    have hs1 : 1 ≤ s := hw₀_mem t
    have hst : Φ s = t.1 := hw₀_eq t
    have hlt_right : t.1 < Φ (s + ε) := hst ▸ hΦ_mono (by linarith)
    rcases eq_or_lt_of_le hs1 with hs_eq | hs_gt
    · refine ⟨Φ (s + ε) - t.1, sub_pos.mpr hlt_right, fun y hy ↦ ?_⟩
      have hwy_ge1 : s ≤ w₀ y := by simpa only [← hs_eq] using Set.mem_Ici.mp (hw₀_mem y)
      have hwy_lt : w₀ y < s + ε := by
        by_contra! hge
        have h1 := (hw₀_eq y) ▸ hΦ_mono.monotone hge
        have hdy : y.1 - t.1 < Φ (s + ε) - t.1 :=
          (le_abs_self _).trans_lt (by simpa [Real.dist_eq, Subtype.dist_eq] using hy)
        linarith
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    · let δ₁ := min ε ((s - 1) / 2)
      have hδ₁ : 0 < δ₁ := lt_min hε (half_pos (sub_pos.mpr hs_gt))
      have hlt_left : Φ (s - δ₁) < t.1 := hst ▸ hΦ_mono (by linarith)
      refine ⟨min (t.1 - Φ (s - δ₁)) (Φ (s + ε) - t.1),
        lt_min (sub_pos.mpr hlt_left) (sub_pos.mpr hlt_right), fun y hy ↦ ?_⟩
      have hdist : |y.1 - t.1| < min (t.1 - Φ (s - δ₁)) (Φ (s + ε) - t.1) := by
        simpa [Real.dist_eq, Subtype.dist_eq] using hy
      have hleft_lt : Φ (s - δ₁) < y.1 := by
        linarith [(abs_lt.mp (hdist.trans_le (min_le_left _ _))).1]
      have hright_lt : y.1 < Φ (s + ε) := by
        linarith [(abs_lt.mp (hdist.trans_le (min_le_right _ _))).2]
      have hwy_gt : s - δ₁ < w₀ y := by
        by_contra! hle
        have h1 := (hw₀_eq y) ▸ hΦ_mono.monotone hle
        linarith
      have hwy_lt : w₀ y < s + ε := by
        by_contra! hge
        have h1 := (hw₀_eq y) ▸ hΦ_mono.monotone hge
        linarith
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_left ε ((s - 1) / 2)]
  let w : ℝ → ℝ := fun t ↦ w₀ ⟨max t 0, le_max_right t 0⟩
  refine ⟨w, hw₀_cont.comp (Continuous.subtype_mk (continuous_id.max continuous_const) _),
    fun t ↦ hw₀_mem _, ?_, fun t ht ↦ ?_⟩
  · apply hΦ_mono.injective
    dsimp [w]; rw [hw₀_eq ⟨max 0 0, le_max_right 0 0⟩, hΦ1]; exact max_self 0
  · dsimp [w]; rw [hw₀_eq ⟨max t 0, le_max_right t 0⟩]; exact max_eq_left ht

private lemma wave_const_space_weak_eq {n : ℕ} {f w w₁ : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity 1 f) (hw_cont : Continuous w) (hw_ge : ∀ t : ℝ, 1 ≤ w t)
    (hw_zero : w 0 = 1) (hw₁_cont : Continuous w₁) (hw₁_zero : w₁ 0 = 1)
    (hw_d : ∀ {t : ℝ}, 0 < t → HasDerivAt w (w₁ t) t)
    (hw₁_d : ∀ {t : ℝ}, 0 < t → HasDerivAt w₁ (f (w t)) t) :
    IsGlobalWeakEquationSolution n 2 2 1 (waveCoeff n) (fun _ _ ↦ 1) f (fun z ↦ w z.2) := by
  have hu_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ w z.2) :=
    hw_cont.comp continuous_snd
  have hu1 : MemLocLpHalfSpace n 1 (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ w z.2) :=
    memLocLpHalfSpace_of_continuous_wave n 1 hu_cont
  have hup : MemLocLpHalfSpace n (ENNReal.ofReal 1)
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ w z.2) := by
    simpa only [ENNReal.ofReal_one] using hu1
  have huf : MemLocLpHalfSpace n 1 (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ f |w z.2|) :=
    memLocLpHalfSpace_of_continuous_wave n 1
      (hf.continuousOn.comp_continuous hu_cont.abs fun _ ↦ abs_nonneg _)
  refine isGlobalWeakEquationSolution_iff.mpr ⟨hu1, hup, huf, fun φ hφ_cd hφ_supp ↦ ?_⟩
  have ha := isAdmissibleOperator_waveCoeff n
  have hspatial_zero : (∫ z in upperHalfSpace n,
      ∑ α ∈ multiIndexFinset n 2, (-1 : ℝ) ^ 2 * waveCoeff n α z (w z.2) *
        spatialMultiDeriv α φ z) = 0 := by
    have hint_α : ∀ α ∈ multiIndexFinset n 2, IntegrableOn
        (fun z ↦ (-1 : ℝ) ^ 2 * waveCoeff n α z (w z.2) * spatialMultiDeriv α φ z)
        (upperHalfSpace n) volume := fun α hα ↦
      ((ha.integrableOn_mul_of_hasCompactSupport zero_lt_one hα hup
        (continuous_spatialMultiDeriv α hφ_cd)
        (hasCompactSupport_spatialMultiDeriv α hφ_supp)).const_mul ((-1 : ℝ) ^ 2)).congr
        (Eventually.of_forall fun _ ↦ by ring)
    rw [integral_finsetSum _ hint_α]; refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hα_sum : 1 ≤ ∑ j, α j := by rw [mem_multiIndexFinset.mp hα]; norm_num
    rw [restrict_upperHalfSpace_eq_prod_wave n,
      integral_prod_symm _ (by rw [← restrict_upperHalfSpace_eq_prod_wave n]; exact hint_α α hα)]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_); dsimp only
    rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦
          (-1 : ℝ) ^ 2 * waveCoeff n α (x, t) (w t) * spatialMultiDeriv α φ (x, t)) =
        fun x ↦ ((-1 : ℝ) ^ 2 * waveCoeff n α (0, t) (w t)) *
          spatialPartialDeriv α (fun y ↦ φ (y, t)) x from
      funext fun x ↦ by simp [waveCoeff_apply, spatialMultiDeriv_def], integral_const_mul]
    have hslice_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin n) ↦ φ (y, t)) :=
      hφ_cd.comp (contDiff_id.prodMk contDiff_const)
    have hslice_supp : HasCompactSupport (fun y : EuclideanSpace ℝ (Fin n) ↦ φ (y, t)) :=
      HasCompactSupport.of_support_subset_isCompact (hφ_supp.image continuous_fst) fun x hx ↦
        ⟨(x, t), subset_tsupport _ hx, rfl⟩
    rw [integral_spatialPartialDeriv_eq_zero hα_sum hslice_cd hslice_supp, mul_zero]; rfl
  rw [hspatial_zero, sub_zero]
  have hint_lhs : IntegrableOn (fun z ↦ (-1 : ℝ) ^ 2 * w z.2 * timeIteratedDeriv 2 φ z)
      (upperHalfSpace n) volume :=
    ((hu1.integrableOn_mul_of_hasCompactSupport (continuous_timeIteratedDeriv 2 hφ_cd)
      (hasCompactSupport_timeIteratedDeriv 2 hφ_supp)).const_mul ((-1 : ℝ) ^ 2)).congr
      (Eventually.of_forall fun _ ↦ by ring)
  have hint_rhs : IntegrableOn (fun z ↦ f |w z.2| * φ z) (upperHalfSpace n) volume :=
    huf.integrableOn_mul_of_hasCompactSupport hφ_cd.continuous hφ_supp
  have hlhs_prod : (∫ z in upperHalfSpace n, (-1 : ℝ) ^ 2 * w z.2 * timeIteratedDeriv 2 φ z) =
      ∫ x, ∫ t in Set.Ioi (0 : ℝ), w t * iteratedDeriv 2 (fun s ↦ φ (x, s)) t := by
    rw [restrict_upperHalfSpace_eq_prod_wave n,
      integral_prod _ (by rwa [← restrict_upperHalfSpace_eq_prod_wave n])]
    refine integral_congr_ae (Eventually.of_forall fun x ↦
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_)
    rw [timeIteratedDeriv_def]; ring
  have hrhs_prod : (∫ z in upperHalfSpace n, f |w z.2| * φ z) =
      ∫ x, ∫ t in Set.Ioi (0 : ℝ), f (w t) * φ (x, t) := by
    rw [restrict_upperHalfSpace_eq_prod_wave n,
      integral_prod _ (by rwa [← restrict_upperHalfSpace_eq_prod_wave n])]
    exact integral_congr_ae (Eventually.of_forall fun x ↦
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [abs_of_pos (zero_lt_one.trans_le (hw_ge t))])
  have hint_init : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin 2,
      (-1 : ℝ) ^ (i : ℕ) * (1 : ℝ) * timeIteratedDeriv (i : ℕ) φ (x, 0)) volume :=
    integrable_finsetSum _ fun i _ ↦
      ((continuous_timeIteratedDeriv_zero_slice (i : ℕ) hφ_cd).integrable_of_hasCompactSupport
        (hasCompactSupport_timeIteratedDeriv_zero_slice (i : ℕ) hφ_supp)).const_mul _
  have hint_fw_x : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∫ t in Set.Ioi (0 : ℝ), f (w t) * φ (x, t)) volume :=
    (show Integrable (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ f |w z.2| * φ z)
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) by
        rwa [← restrict_upperHalfSpace_eq_prod_wave n]).integral_prod_left.congr
      (Eventually.of_forall fun x ↦ setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [abs_of_pos (zero_lt_one.trans_le (hw_ge t))])
  rw [hlhs_prod, hrhs_prod, ← integral_add hint_init hint_fw_x]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  let ψ : ℝ → ℝ := fun s ↦ φ (x, s)
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ_cd.comp (contDiff_const.prodMk contDiff_id)
  have hψ_supp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (hφ_supp.image continuous_snd) fun t ht ↦
      ⟨(x, t), subset_tsupport _ ht, rfl⟩
  obtain ⟨r_b, hr_b⟩ := hψ_supp.isBounded.subset_ball (0 : ℝ)
  let R : ℝ := max r_b 1
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_right r_b 1)
  have hψ_zero_ge : ∀ t : ℝ, R ≤ t → ψ t = 0 := fun t ht ↦ by
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have hlt : |t| < r_b := by simpa [Real.norm_eq_abs] using hr_b hmem
    linarith [le_abs_self t, le_max_left r_b 1]
  have hψ'_zero_gt : ∀ t : ℝ, R < t → deriv ψ t = 0 := fun t ht ↦ by
    have hev : ψ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using hψ_zero_ge s hs.le
    rw [hev.deriv_eq, deriv_const]
  have hψ''_zero_gt : ∀ t : ℝ, R < t → iteratedDeriv 2 ψ t = 0 := fun t ht ↦ by
    have hev : deriv ψ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using hψ'_zero_gt s hs
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, deriv_const]
  have hψ'_cont : Continuous (deriv ψ) := by
    simpa only [iteratedDeriv_one] using (contDiff_iteratedDeriv_top_wave 1 hψ_cd).continuous
  have hψ''_cont : Continuous (iteratedDeriv 2 ψ) :=
    (contDiff_iteratedDeriv_top_wave 2 hψ_cd).continuous
  have hψ'R : deriv ψ R = 0 := tendsto_nhds_unique
    (hψ'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin (s := Set.Ioi R)] with t ht using
        (hψ'_zero_gt t ht).symm))
  have hfw_cont : Continuous (fun t : ℝ ↦ f (w t)) :=
    hf.continuousOn.comp_continuous hw_cont fun t ↦ zero_le_one.trans (hw_ge t)
  have hLHS_eq : (∫ t in Set.Ioi (0 : ℝ), w t * iteratedDeriv 2 ψ t) =
      ∫ t in (0 : ℝ)..R, w t * iteratedDeriv 2 ψ t :=
    setIntegral_Ioi_eq_intervalIntegral_zero_gt hR_pos.le
      (((hw_cont.mul hψ''_cont).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self) fun t ht ↦ by rw [hψ''_zero_gt t ht, mul_zero]
  have hRHS_eq : (∫ t in Set.Ioi (0 : ℝ), f (w t) * ψ t) = ∫ t in (0 : ℝ)..R, f (w t) * ψ t :=
    setIntegral_Ioi_eq_intervalIntegral_zero_gt hR_pos.le
      (((hfw_cont.mul hψ_cd.continuous).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self) fun t ht ↦ by rw [hψ_zero_ge t ht.le, mul_zero]
  have hibp1 : (∫ t in (0 : ℝ)..R, w t * iteratedDeriv 2 ψ t + w₁ t * deriv ψ t) =
      w R * deriv ψ R - w 0 * deriv ψ 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR_pos.le
      (hw_cont.mul hψ'_cont).continuousOn (fun t ht ↦ ?_)
      (((hw_cont.mul hψ''_cont).add (hw₁_cont.mul hψ'_cont)).intervalIntegrable 0 R)
    have hψ'_d : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ t) t := by
      have h1eq : deriv ψ = iteratedDeriv 1 ψ := by rw [iteratedDeriv_one]
      rw [iteratedDeriv_succ, h1eq]
      exact ((contDiff_iteratedDeriv_top_wave 1 hψ_cd).differentiable (by simp) t).hasDerivAt
    simpa only [add_comm] using (hw_d ht.1).mul hψ'_d
  have hibp2 : (∫ t in (0 : ℝ)..R, w₁ t * deriv ψ t + f (w t) * ψ t) =
      w₁ R * ψ R - w₁ 0 * ψ 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR_pos.le
      (hw₁_cont.mul hψ_cd.continuous).continuousOn (fun t ht ↦ ?_)
      (((hw₁_cont.mul hψ'_cont).add (hfw_cont.mul hψ_cd.continuous)).intervalIntegrable 0 R)
    simpa only [add_comm] using (hw₁_d ht.1).mul (hψ_cd.differentiable (by simp) t).hasDerivAt
  have hadd1 : (∫ t in (0 : ℝ)..R, w t * iteratedDeriv 2 ψ t + w₁ t * deriv ψ t) =
      (∫ t in (0 : ℝ)..R, w t * iteratedDeriv 2 ψ t) + ∫ t in (0 : ℝ)..R, w₁ t * deriv ψ t :=
    intervalIntegral.integral_add ((hw_cont.mul hψ''_cont).intervalIntegrable 0 R)
      ((hw₁_cont.mul hψ'_cont).intervalIntegrable 0 R)
  have hadd2 : (∫ t in (0 : ℝ)..R, w₁ t * deriv ψ t + f (w t) * ψ t) =
      (∫ t in (0 : ℝ)..R, w₁ t * deriv ψ t) + ∫ t in (0 : ℝ)..R, f (w t) * ψ t :=
    intervalIntegral.integral_add ((hw₁_cont.mul hψ'_cont).intervalIntegrable 0 R)
      ((hfw_cont.mul hψ_cd.continuous).intervalIntegrable 0 R)
  have hsum_init : (∑ i : Fin 2, (-1 : ℝ) ^ (i : ℕ) * (1 : ℝ) *
      timeIteratedDeriv (i : ℕ) φ (x, 0)) = ψ 0 - deriv ψ 0 := by
    rw [Fin.sum_univ_two]; simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one,
      neg_mul, timeIteratedDeriv_def, iteratedDeriv_zero, iteratedDeriv_one]; dsimp [ψ]; ring
  rw [hLHS_eq, hRHS_eq, hsum_init]
  rw [hψ'R, mul_zero, zero_sub, hw_zero, one_mul] at hibp1
  rw [hψ_zero_ge R le_rfl, mul_zero, zero_sub, hw₁_zero, one_mul] at hibp2
  change (∫ t in (0 : ℝ)..R, w t * iteratedDeriv 2 ψ t) =
    ψ 0 - deriv ψ 0 + ∫ t in (0 : ℝ)..R, f (w t) * ψ t
  linarith

/-- Remark 2: whenever the upper wave integral condition
$\int_1^\infty (f(\zeta)\zeta)^{-1/2}\,d\zeta < \infty$ fails for an admissible nonlinearity $f$,
the Cauchy problem for $u_{tt} - \Delta u = f(|u|)$ with initial data $u_0 = u_1 = 1$ admits a
globally defined, strictly positive spatially homogeneous weak solution $u(x, t) = w(t)$ with
$w \ge 1$ continuous on $\mathbb{R}$. -/
theorem exists_positive_wave_solution_of_not_hasFiniteWaveUpperIntegral
    (n : ℕ) {f : ℝ → ℝ} (hf : IsAdmissibleNonlinearity 1 f)
    (hnot : ¬ HasFiniteWaveUpperIntegral f) :
    ∃ w : ℝ → ℝ, Continuous w ∧ (∀ t : ℝ, 1 ≤ w t) ∧
      (∀ _ : Fin 2, MemLocLpSpace n 1 (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))) ∧
      IsGlobalWeakEquationSolution n 2 2 1 (waveCoeff n) (fun _ _ ↦ 1) f (fun z ↦ w z.2) ∧
      IsGlobalWeakSolution n 2 2 1 (waveCoeff n) (fun _ _ ↦ 1) f (fun z ↦ w z.2) ∧
      (∀ z ∈ upperHalfSpace n, 0 < w z.2) ∧ ¬ IsTrivialOnHalfSpace n (fun z ↦ w z.2) := by
  let g : ℝ → ℝ := fun ξ ↦ f (max ξ 1)
  have hg_cont : Continuous g := hf.continuousOn.comp_continuous
    (continuous_id.max continuous_const) fun _ ↦ zero_le_one.trans (le_max_right _ _)
  have hg_pos : ∀ ξ : ℝ, 0 < g ξ := fun ξ ↦ hf.pos (zero_lt_one.trans_le (le_max_right ξ 1))
  let G : ℝ → ℝ := fun s ↦ 1 + 2 * ∫ ξ in (1 : ℝ)..s, g ξ
  have hG1 : G 1 = 1 := by simp [G]
  have hG_ge_one : ∀ s : ℝ, 1 ≤ s → 1 ≤ G s := fun s hs ↦ by
    have hint_nn : 0 ≤ ∫ ξ in (1 : ℝ)..s, g ξ :=
      intervalIntegral.integral_nonneg hs fun ξ _ ↦ (hg_pos ξ).le
    dsimp [G]; linarith
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (2 * g s) s := fun s ↦ by
    have hstr := intervalIntegral.integral_hasStrictDerivAt_right (hg_cont.intervalIntegrable 1 s)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
    simpa only [G, one_mul, zero_add] using ((hstr.hasDerivAt).const_mul 2).const_add 1
  have hG_cont : Continuous G := continuous_const.add (continuous_const.mul
    (intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) 1))
  let q : ℝ → ℝ := fun r ↦ (max (G r) 1) ^ (-(1 / 2 : ℝ))
  have hq_cont : Continuous q := (hG_cont.max continuous_const).rpow_const fun r ↦
    Or.inl (zero_lt_one.trans_le (le_max_right (G r) 1)).ne'
  have hq_pos : ∀ r : ℝ, 0 < q r := fun r ↦
    Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_right (G r) 1)) _
  let Φ : ℝ → ℝ := fun s ↦ ∫ r in (1 : ℝ)..s, q r
  have hΦ1 : Φ 1 = 0 := by simp [Φ]
  have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ (q s) s := fun s ↦
    (intervalIntegral.integral_hasStrictDerivAt_right (hq_cont.intervalIntegrable 1 s)
      hq_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hq_cont.continuousAt).hasDerivAt
  have hΦ_cont : Continuous Φ :=
    intervalIntegral.continuous_primitive (fun a b ↦ hq_cont.intervalIntegrable a b) 1
  have hΦ_strictMono : StrictMono Φ :=
    strictMono_of_deriv_pos fun s ↦ by rw [(hΦ_deriv s).deriv]; exact hq_pos s
  have hΦ_atTop : Tendsto Φ Filter.atTop Filter.atTop := by
    by_contra hnot_top
    have hnot_bdd : ¬ ∀ B : ℝ, ∃ s : ℝ, B < Φ s := fun h ↦ hnot_top <|
      tendsto_atTop_atTop.mpr fun B ↦ let ⟨s₀, hs₀⟩ := h B
        ⟨s₀, fun s hs ↦ hs₀.le.trans (hΦ_strictMono.monotone hs)⟩
    push Not at hnot_bdd
    obtain ⟨B, hB⟩ := hnot_bdd
    let C₀ : ℝ := 1 / f 1 + 2
    have hf1_pos : 0 < f 1 := hf.pos zero_lt_one
    have hC₀_pos : 0 < C₀ := by positivity
    have hG_le : ∀ r : ℝ, 1 ≤ r → G r ≤ C₀ * (f r * r) := fun r hr ↦ by
      have hr0 : 0 < r := zero_lt_one.trans_le hr
      have hint_le : ∫ ξ in (1 : ℝ)..r, g ξ ≤ (r - 1) * f r := by
        calc ∫ ξ in (1 : ℝ)..r, g ξ
          _ ≤ ∫ _ in (1 : ℝ)..r, f r := intervalIntegral.integral_mono_on hr
              (hg_cont.intervalIntegrable 1 r) intervalIntegrable_const fun ξ hξ ↦ by
                simpa [g, max_eq_left hξ.1] using
                  hf.monotoneOn (zero_le_one.trans hξ.1) hr0.le hξ.2
          _ = (r - 1) * f r := by simp [smul_eq_mul]
      have h1_le : 1 ≤ (1 / f 1) * (f r * r) := by
        calc (1 : ℝ) = (1 / f 1) * f 1 := by field_simp [hf1_pos.ne']
          _ ≤ (1 / f 1) * (f r * 1) := mul_le_mul_of_nonneg_left
              (by simpa using hf.monotoneOn (by norm_num) hr0.le hr) (by positivity)
          _ ≤ (1 / f 1) * (f r * r) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hr (hf.pos hr0).le) (by positivity)
      have hfr_nn : 0 ≤ f r := (hf.pos hr0).le
      dsimp [G, C₀]; nlinarith
    let c₀ : ℝ := C₀ ^ (-(1 / 2 : ℝ))
    have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos hC₀_pos _
    let k : ℝ → ℝ := fun r ↦ (f r * r) ^ (-(1 / 2 : ℝ))
    have hk_le : ∀ r : ℝ, 1 ≤ r → ‖k r‖ ≤ (1 / c₀) * q r := fun r hr ↦ by
      have hr0 : 0 < r := zero_lt_one.trans_le hr
      have hfr_pos : 0 < f r := hf.pos hr0
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (mul_pos hfr_pos hr0).le _)]
      have hGr1 : 1 ≤ G r := hG_ge_one r hr
      have hpow_le : (C₀ * (f r * r)) ^ (-(1 / 2 : ℝ)) ≤ (G r) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hGr1) (hG_le r hr) (by norm_num)
      rw [Real.mul_rpow hC₀_pos.le (mul_pos hfr_pos hr0).le] at hpow_le
      calc k r = (1 / c₀) * (c₀ * k r) := by field_simp [hc₀_pos.ne']
        _ ≤ (1 / c₀) * q r := by
            rw [show q r = (G r) ^ (-(1 / 2 : ℝ)) by simp [q, max_eq_left hGr1]]
            exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have hk_int_Ioc : ∀ s : ℝ, IntegrableOn k (Set.Ioc 1 s) volume := fun s ↦ by
      rcases le_or_gt s 1 with hs | hs
      · simp [Set.Ioc_eq_empty_of_le hs]
      · refine (integrableOn_Ioc_iff_integrableOn_Ioo).mpr ?_
        have hk_Icc : ContinuousOn k (Set.Icc 1 s) :=
          ((hf.continuousOn.mono fun (r : ℝ) (hr : r ∈ Set.Icc (1 : ℝ) s) ↦
            zero_le_one.trans hr.1).mul continuousOn_id).rpow_const fun (r : ℝ)
              (hr : r ∈ Set.Icc (1 : ℝ) s) ↦
            Or.inl (mul_pos (hf.pos (zero_lt_one.trans_le hr.1))
              (zero_lt_one.trans_le hr.1)).ne'
        exact hk_Icc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hk_bound : ∀ᶠ s in Filter.atTop, (∫ r in (1 : ℝ)..s, ‖k r‖) ≤ (1 / c₀) * B := by
      filter_upwards [Filter.Ici_mem_atTop (1 : ℝ)] with s hs
      calc ∫ r in (1 : ℝ)..s, ‖k r‖
        _ ≤ ∫ r in (1 : ℝ)..s, (1 / c₀) * q r := intervalIntegral.integral_mono_on hs
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mpr (hk_int_Ioc s).norm)
            ((hq_cont.const_mul _).intervalIntegrable 1 s) fun r hr ↦ hk_le r hr.1
        _ = (1 / c₀) * Φ s := by rw [intervalIntegral.integral_const_mul]
        _ ≤ (1 / c₀) * B := mul_le_mul_of_nonneg_left (hB s) (by positivity)
    have hk_int_Ioi := MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
      ((1 / c₀) * B) 1 hk_int_Ioc tendsto_id hk_bound
    exact hnot (hasFiniteWaveUpperIntegral_iff.mpr <|
      (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun ζ hζ ↦
        Real.rpow_nonneg (mul_pos (hf.pos (zero_lt_one.trans hζ))
          (zero_lt_one.trans hζ)).le _)).mp hk_int_Ioi.2)
  obtain ⟨w, hw_cont, hw_ge, hw_zero, hΦ_w_eq⟩ :=
    continuousOn_inverse_of_strictMonoOn_Ici hΦ_cont hΦ_strictMono hΦ_atTop hΦ1
  let w₁ : ℝ → ℝ := fun t ↦ (G (w t)) ^ (1 / 2 : ℝ)
  have hw₁_cont : Continuous w₁ := (hG_cont.comp hw_cont).rpow_const fun t ↦
    Or.inl (zero_lt_one.trans_le (hG_ge_one (w t) (hw_ge t))).ne'
  have hw₁_zero : w₁ 0 = 1 := by simp [w₁, hw_zero, hG1]
  have hw_d : ∀ {t : ℝ}, 0 < t → HasDerivAt w (w₁ t) t := fun {t} ht ↦ by
    have hGw_ge : 1 ≤ G (w t) := hG_ge_one (w t) (hw_ge t)
    have hev : ∀ᶠ y in 𝓝 t, Φ (w y) = y := by
      filter_upwards [Ioi_mem_nhds ht] with y hy using hΦ_w_eq y (Set.mem_Ioi.mp hy).le
    refine ((hΦ_deriv (w t)).of_local_left_inverse hw_cont.continuousAt (hq_pos (w t)).ne'
      hev).congr_deriv ?_
    simp [q, max_eq_left hGw_ge, w₁, ← Real.rpow_neg (zero_lt_one.trans_le hGw_ge).le]
  have hw₁_d : ∀ {t : ℝ}, 0 < t → HasDerivAt w₁ (f (w t)) t := fun {t} ht ↦ by
    have hGw_pos : 0 < G (w t) := zero_lt_one.trans_le (hG_ge_one (w t) (hw_ge t))
    refine (((hG_deriv (w t)).comp t (hw_d ht)).rpow_const (Or.inl hGw_pos.ne')).congr_deriv ?_
    have hmul_pow : (G (w t)) ^ ((1 / 2 : ℝ) - 1) * w₁ t = 1 := by
      dsimp [w₁]; rw [← Real.rpow_add hGw_pos]; norm_num
    rw [show g (w t) = f (w t) by simp [g, max_eq_left (hw_ge t)]]
    calc (2 * f (w t) * w₁ t) * (1 / 2 : ℝ) * (G (w t)) ^ ((1 / 2 : ℝ) - 1)
      _ = ((G (w t)) ^ ((1 / 2 : ℝ) - 1) * w₁ t) * f (w t) := by ring
      _ = f (w t) := by rw [hmul_pow, one_mul]
  have hu_init_lp : ∀ _ : Fin 2, MemLocLpSpace n 1 (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) :=
    fun _ ↦ memLocLpSpace_one_iff_locallyIntegrable.mpr continuous_const.locallyIntegrable
  have heq_sol :=
    wave_const_space_weak_eq (n := n) hf hw_cont hw_ge hw_zero hw₁_cont hw₁_zero hw_d hw₁_d
  exact ⟨w, hw_cont, hw_ge, hu_init_lp, heq_sol, heq_sol.isGlobalWeakSolution,
    fun z _ ↦ zero_lt_one.trans_le (hw_ge z.2),
    not_isTrivialOnHalfSpace_const_space_of_pos hw_cont
      ⟨1, zero_lt_one, (zero_lt_one.trans_le (hw_ge 1)).ne'⟩⟩

/-- Exact 1D semilinear wave triviality dichotomy: for any admissible nonlinearity $f$ with
exponent $p = 1$, every global weak solution of $u_{tt} - \Delta u \ge f(|u|)$ with
$L_{1,\mathrm{loc}}$ initial data satisfying $u_1 \ge 0$ a.e. is trivial on $\mathbb{R}_+^2$ if and
only if $\int_1^\infty (f(\zeta)\zeta)^{-1/2}\,d\zeta < \infty$. -/
theorem wave_one_dim_trivial_iff_hasFiniteWaveUpperIntegral
    {f : ℝ → ℝ} (hf : IsAdmissibleNonlinearity 1 f) :
    (∀ (uInit : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
       (u : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ),
       (∀ i : Fin 2, MemLocLpSpace 1 1 (uInit i)) →
       (∀ᵐ x ∂volume, 0 ≤ uInit 1 x) →
       IsGlobalWeakSolution 1 2 2 1 (waveCoeff 1) uInit f u →
       IsTrivialOnHalfSpace 1 u) ↔
    HasFiniteWaveUpperIntegral f := by
  refine ⟨fun hall ↦ ?_, fun hw uInit u huInit huInit_nn hu ↦
    globalWeakSolution_wave_one_dim_trivial hf huInit huInit_nn hw hu⟩
  by_contra hnot
  obtain ⟨w, _, _, hu_init_lp, _, hu_sol, _, hnt⟩ :=
    exists_positive_wave_solution_of_not_hasFiniteWaveUpperIntegral 1 hf hnot
  exact hnt (hall (fun _ _ ↦ 1) (fun z ↦ w z.2) hu_init_lp
    (Eventually.of_forall fun _ ↦ zero_le_one) hu_sol)

end GeneralWaveConverse

/-! ### 3. Remark 2: Kato Power-Law Wave Blow-Up Condition and Exactness -/

section KatoPowerLaw

/-- Equivalence $\int_1^\infty (\zeta^q \cdot \zeta)^{-1/2}\,d\zeta < \infty \iff 1 < q$. -/
theorem hasFiniteWaveUpperIntegral_rpow_iff {q : ℝ} :
    HasFiniteWaveUpperIntegral (fun ζ : ℝ ↦ ζ ^ q) ↔ 1 < q :=
  ⟨fun h ↦ lt_of_not_ge fun hq1 ↦ not_hasFiniteWaveUpperIntegral_rpow_of_le_one hq1 h,
    hasFiniteWaveUpperIntegral_rpow⟩

/-- Equivalence $\int_0^1 r^q \, r^{-(2 + 2/(n-1))}\,dr = \infty \iff q \le 1 + 2/(n - 1)$ for
$n \ge 2$. -/
theorem hasInfiniteWaveLowerIntegral_rpow_iff {n : ℕ} (hn : 2 ≤ n) {q : ℝ} :
    HasInfiniteWaveLowerIntegral n (fun ζ : ℝ ↦ ζ ^ q) ↔ q ≤ 1 + 2 / ((n : ℝ) - 1) := by
  refine ⟨fun hlow ↦ le_of_not_gt fun hq_gt ↦ ?_, hasInfiniteWaveLowerIntegral_rpow hn⟩
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ (q - (2 + 2 / ((n : ℝ) - 1))))
      (Set.Ioo (0 : ℝ) 1) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
  have heq : (∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r ^ q / r ^ (2 + 2 / ((n : ℝ) - 1)))) =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (q - (2 + 2 / ((n : ℝ) - 1)))) :=
    setLIntegral_congr_fun measurableSet_Ioo fun _ hr ↦ by rw [← Real.rpow_sub hr.1]
  have hfin : (∫⁻ r in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (r ^ (q - (2 + 2 / ((n : ℝ) - 1))))) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hr ↦
      Real.rpow_nonneg hr.1.le _)).mp hint.2
  rw [hasInfiniteWaveLowerIntegral_iff, heq] at hlow
  exact hfin.ne hlow

/-- Kato 1D power-law wave blow-up: for $n = 1$ and $q > 1$, every global weak solution of
$u_{tt} - \Delta u \ge |u|^q$ with $u_1 \ge 0$ a.e. is a.e. zero on $\mathbb{R}_+^2$. -/
theorem globalWeakSolution_wave_rpow_one_dim_trivial
    {q : ℝ} (hq : 1 < q)
    {uInit : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ}
    {u : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ}
    (huInit : ∀ i : Fin 2, MemLocLpSpace 1 1 (uInit i))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit 1 x)
    (hu : IsGlobalWeakSolution 1 2 2 1 (waveCoeff 1) uInit (fun ζ : ℝ ↦ ζ ^ q) u) :
    IsTrivialOnHalfSpace 1 u :=
  globalWeakSolution_wave_one_dim_trivial (isAdmissibleNonlinearity_rpow zero_lt_one hq.le hq.le)
    huInit huInit_nn (hasFiniteWaveUpperIntegral_rpow hq) hu

/-- Kato higher-dimensional power-law wave blow-up: for $n \ge 2$ and
$1 < q \le 1 + 2 / (n - 1)$, every global weak solution of $u_{tt} - \Delta u \ge |u|^q$ with
$u_1 \ge 0$ a.e. is a.e. zero on $\mathbb{R}_+^{n+1}$. -/
theorem globalWeakSolution_wave_rpow_kato_trivial
    {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 1 + 2 / ((n : ℝ) - 1))
    {uInit : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (huInit : ∀ i : Fin 2, MemLocLpSpace n 1 (uInit i))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit 1 x)
    (hu : IsGlobalWeakSolution n 2 2 1 (waveCoeff n) uInit (fun ζ : ℝ ↦ ζ ^ q) u) :
    IsTrivialOnHalfSpace n u :=
  globalWeakSolution_wave_high_dim_trivial hn
    (isAdmissibleNonlinearity_rpow zero_lt_one hq1.le hq1.le) huInit huInit_nn
    (hasFiniteWaveUpperIntegral_rpow hq1) (hasInfiniteWaveLowerIntegral_rpow hn hq2) hu

/-- Exactness of the lower Kato exponent bound $1 < q$: for every
$n \in \mathbb{N}$ and $q \le 1$, $\zeta \mapsto \zeta^q$ fails `HasFiniteWaveUpperIntegral`, and
$u(x, t) = e^t$ is a strictly positive, non-trivial global weak solution of
$u_{tt} - \Delta u \ge |u|^q$ with initial data $u_0 = u_1 = 1$. -/
theorem exists_positive_globalWeakSolution_wave_rpow_of_le_one
    (n : ℕ) {q : ℝ} (hq : q ≤ 1) :
    ¬ HasFiniteWaveUpperIntegral (fun ζ : ℝ ↦ ζ ^ q) ∧
      (∀ _ : Fin 2, MemLocLpSpace n 1 (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))) ∧
      IsGlobalWeakSolution n 2 2 1 (waveCoeff n) (fun _ _ ↦ 1) (fun ζ : ℝ ↦ ζ ^ q)
        (fun z ↦ Real.exp z.2) ∧
      (∀ z ∈ upperHalfSpace n, 0 < Real.exp z.2) ∧
      ¬ IsTrivialOnHalfSpace n (fun z ↦ Real.exp z.2) :=
  ⟨not_hasFiniteWaveUpperIntegral_rpow_of_le_one hq,
    fun _ ↦ memLocLpSpace_one_iff_locallyIntegrable.mpr continuous_const.locallyIntegrable,
    isGlobalWeakSolution_wave_exp_of_le_one hq,
    fun z _ ↦ Real.exp_pos z.2,
    not_isTrivialOnHalfSpace_exp n⟩

end KatoPowerLaw

end Papers.arxiv_2309_00574
