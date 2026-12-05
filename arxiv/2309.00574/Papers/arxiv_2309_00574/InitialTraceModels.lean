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

public import Papers.arxiv_2309_00574.Cutoff
public import Papers.arxiv_2309_00574.SpatialLifting

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Concentric Ball-Integral Initial Traces, Stationary Lifting, and Temporal Sharpness

Concentric open-ball initial-trace functionals, an explicit sign-changing initial datum strictly
separating concentric ball-integral monotonicity and nonnegativity from pointwise a.e.
nonnegativity, zero-solution existence and non-triviality from nonzero initial traces, general
$n$-dimensional stationary weak-solution lifting, and a spatially homogeneous exponential sharpness
witness for the temporal Kiguradze–Kvinikadze blow-up condition under standard Lean axioms for
A. A. Kon'kov and A. E. Shishkov, *On blow-up conditions for nonlinear higher order evolution
inequalities* (`sn-konkov-shishkov.tex`, `arXiv:2309.00574`).

## Main declarations

- **Concentric ball-integral initial-trace API and sign-changing model**:
  `ballIntegral`, `HasEventuallyNonnegBallIntegral`, `HasEventuallyMonotoneNonnegBallIntegral`,
  `ballIntegral_nonneg_of_ae_nonneg`, `monotoneOn_ballIntegral_of_ae_nonneg`,
  `hasEventuallyMonotoneNonnegBallIntegral_of_ae_nonneg`,
  `HasEventuallyMonotoneNonnegBallIntegral.hasEventuallyNonnegBallIntegral`,
  `HasEventuallyNonnegBallIntegral.exists_pos_forall_ge`, `signChangingTrace`,
  `memLocLpSpace_signChangingTrace`, `ballIntegral_signChangingTrace_of_one_le`,
  `hasEventuallyMonotoneNonnegBallIntegral_signChangingTrace`, `not_ae_nonneg_signChangingTrace`.
- **Zero weak solutions and non-existence of trivial solutions for nonzero initial traces**:
  `isGlobalWeakEquationSolution_zero`, `isGlobalWeakSolution_zero`,
  `not_isGlobalWeakSolution_of_isTrivialOnHalfSpace_of_ballIntegral_pos`,
  `not_isGlobalWeakSolution_of_isTrivialOnHalfSpace_of_ae_nonneg_ne_zero`.
- **General $n$-dimensional stationary weak solutions and time-independent lifting**:
  `IsAdmissibleStationaryOperator`, `IsStationaryWeakSolution`,
  `IsAdmissibleStationaryOperator.isAdmissibleOperator`,
  `IsStationaryWeakSolution.memLocLpSpace_const_time_init`,
  `IsStationaryWeakSolution.isGlobalWeakSolution_const_time`,
  `isTrivialOnHalfSpace_const_time_iff`.
- **Temporal ODE upper-integral sharpness witness**:
  `isGlobalWeakSolution_porousMedium_exp_of_le_one`,
  `exists_nontrivial_globalWeakSolution_time_borderline`.

## Source correspondence

- `sn-konkov-shishkov.tex`:
  - Section 1 (`\label{sec1}`, lines 186–272, 389–398): `isGlobalWeakEquationSolution_zero`,
    `isGlobalWeakSolution_zero`,
    `not_isGlobalWeakSolution_of_isTrivialOnHalfSpace_of_ae_nonneg_ne_zero`,
    `IsAdmissibleStationaryOperator`, `IsStationaryWeakSolution`,
    `IsAdmissibleStationaryOperator.isAdmissibleOperator`,
    `IsStationaryWeakSolution.memLocLpSpace_const_time_init`,
    `IsStationaryWeakSolution.isGlobalWeakSolution_const_time`,
    `isTrivialOnHalfSpace_const_time_iff`.
  - Section 2, Remark 1 (`\label{R2.1}`, lines 558–572):
    `isGlobalWeakSolution_porousMedium_exp_of_le_one`,
    `exists_nontrivial_globalWeakSolution_time_borderline`.
  - Section 4, Remark 3 (`\label{R3.1}`, lines 4012–4035): `ballIntegral`,
    `HasEventuallyNonnegBallIntegral`, `HasEventuallyMonotoneNonnegBallIntegral`,
    `ballIntegral_nonneg_of_ae_nonneg`, `monotoneOn_ballIntegral_of_ae_nonneg`,
    `hasEventuallyMonotoneNonnegBallIntegral_of_ae_nonneg`, `signChangingTrace`,
    `hasEventuallyMonotoneNonnegBallIntegral_signChangingTrace`, `not_ae_nonneg_signChangingTrace`,
    `not_isGlobalWeakSolution_of_isTrivialOnHalfSpace_of_ballIntegral_pos`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ContDiff

namespace Papers.arxiv_2309_00574

/-! ### 1. Concentric Ball-Integral Initial-Trace Conditions and Sign-Changing Model -/

section BallIntegralTraces

/-- Concentric open-ball integral $U(r) = \int_{B_r(0)} v(x) \, dx$ of a spatial profile
$v : \mathbb{R}^n \to \mathbb{R}$. -/
noncomputable def ballIntegral (n : ℕ) (v : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) : ℝ :=
  ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, v x

lemma ballIntegral_def (n : ℕ) (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    ballIntegral n v = fun r ↦ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, v x := by rfl

@[simp, grind =]
lemma ballIntegral_apply (n : ℕ) (v : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) :
    ballIntegral n v r = ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, v x := by rfl

/-- Eventual nonnegativity of concentric open-ball integrals $\int_{B_r(0)} v(x) \, dx \ge 0$ for
all sufficiently large radii $r$. -/
def HasEventuallyNonnegBallIntegral (n : ℕ) (v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ᶠ r in Filter.atTop, 0 ≤ ballIntegral n v r

lemma hasEventuallyNonnegBallIntegral_def (n : ℕ) (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasEventuallyNonnegBallIntegral n v = (∀ᶠ r in Filter.atTop, 0 ≤ ballIntegral n v r) := by rfl

@[simp, grind =]
lemma hasEventuallyNonnegBallIntegral_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasEventuallyNonnegBallIntegral n v ↔ ∀ᶠ r in Filter.atTop, 0 ≤ ballIntegral n v r := by rfl

/-- Concentric open-ball monotonicity and nonnegativity near infinity: there exists $R_0 > 0$ such
that $r \mapsto \int_{B_r(0)} v(x) \, dx$ is nondecreasing and nonnegative on $[R_0, \infty)$. -/
def HasEventuallyMonotoneNonnegBallIntegral (n : ℕ) (v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ R₀ : ℝ, 0 < R₀ ∧ MonotoneOn (ballIntegral n v) (Set.Ici R₀) ∧
    ∀ r : ℝ, R₀ ≤ r → 0 ≤ ballIntegral n v r

lemma hasEventuallyMonotoneNonnegBallIntegral_def (n : ℕ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasEventuallyMonotoneNonnegBallIntegral n v =
      (∃ R₀ : ℝ, 0 < R₀ ∧ MonotoneOn (ballIntegral n v) (Set.Ici R₀) ∧
        ∀ r : ℝ, R₀ ≤ r → 0 ≤ ballIntegral n v r) := by rfl

@[simp, grind =]
lemma hasEventuallyMonotoneNonnegBallIntegral_iff {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasEventuallyMonotoneNonnegBallIntegral n v ↔
      ∃ R₀ : ℝ, 0 < R₀ ∧ MonotoneOn (ballIntegral n v) (Set.Ici R₀) ∧
        ∀ r : ℝ, R₀ ≤ r → 0 ≤ ballIntegral n v r := by rfl

/-- Every a.e. nonnegative profile $v : \mathbb{R}^n \to \mathbb{R}$ has nonnegative concentric
ball integrals for all radii $r \in \mathbb{R}$. -/
lemma ballIntegral_nonneg_of_ae_nonneg {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_nn : ∀ᵐ x ∂volume, 0 ≤ v x) (r : ℝ) : 0 ≤ ballIntegral n v r := by
  rw [ballIntegral_apply]
  exact setIntegral_nonneg_of_ae hv_nn

/-- For an a.e. nonnegative profile $v \in L_{1,\mathrm{loc}}(\mathbb{R}^n)$, the concentric ball
integral $r \mapsto \int_{B_r(0)} v(x) \, dx$ is nondecreasing on $[0, \infty)$. -/
lemma monotoneOn_ballIntegral_of_ae_nonneg {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : MemLocLpSpace n 1 v) (hv_nn : ∀ᵐ x ∂volume, 0 ≤ v x) :
    MonotoneOn (ballIntegral n v) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hr₂) with rfl | hr₂_pos
  · rw [le_antisymm hr₁₂ (Set.mem_Ici.mp hr₁)]
  · rw [ballIntegral_apply, ballIntegral_apply]
    exact setIntegral_mono_set (memLocLpSpace_one_iff_integrableOn.mp hv r₂ hr₂_pos)
      (ae_restrict_of_ae hv_nn)
      (Filter.Eventually.of_forall fun _ hx ↦ Metric.ball_subset_ball hr₁₂ hx)

/-- Pointwise a.e. nonnegativity of $v \in L_{1,\mathrm{loc}}(\mathbb{R}^n)$ implies eventual
monotonicity and nonnegativity of concentric open-ball integrals. -/
lemma hasEventuallyMonotoneNonnegBallIntegral_of_ae_nonneg {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : MemLocLpSpace n 1 v)
    (hv_nn : ∀ᵐ x ∂volume, 0 ≤ v x) : HasEventuallyMonotoneNonnegBallIntegral n v :=
  hasEventuallyMonotoneNonnegBallIntegral_iff.mpr
    ⟨1, zero_lt_one, (monotoneOn_ballIntegral_of_ae_nonneg hv hv_nn).mono
      (Set.Ici_subset_Ici.mpr zero_le_one), fun r _ ↦ ballIntegral_nonneg_of_ae_nonneg hv_nn r⟩

/-- Eventual monotonicity and nonnegativity of concentric open-ball integrals implies eventual
nonnegativity of concentric open-ball integrals. -/
lemma HasEventuallyMonotoneNonnegBallIntegral.hasEventuallyNonnegBallIntegral {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (h : HasEventuallyMonotoneNonnegBallIntegral n v) :
    HasEventuallyNonnegBallIntegral n v := by
  rcases hasEventuallyMonotoneNonnegBallIntegral_iff.mp h with ⟨R₀, _, _, hnn⟩
  exact hasEventuallyNonnegBallIntegral_iff.mpr (Filter.eventually_atTop.mpr ⟨R₀, hnn⟩)

/-- Characterization of `HasEventuallyNonnegBallIntegral` via a strictly positive threshold radius
$R_0 > 0$. -/
lemma HasEventuallyNonnegBallIntegral.exists_pos_forall_ge {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasEventuallyNonnegBallIntegral n v ↔
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ r : ℝ, R₀ ≤ r → 0 ≤ ballIntegral n v r := by
  rw [hasEventuallyNonnegBallIntegral_iff, Filter.eventually_atTop]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨max a 1, lt_of_lt_of_le zero_lt_one (le_max_right a 1),
    fun r hr ↦ ha r ((le_max_left a 1).trans hr)⟩, fun ⟨R₀, _, hR₀⟩ ↦ ⟨R₀, hR₀⟩⟩

/-- Radial step profile taking value $-1$ on the open unit ball $B_1(0)$ and $2$ on
$\mathbb{R}^n \setminus B_1(0)$, providing a sign-changing initial trace with eventually
increasing positive concentric ball integrals. -/
noncomputable def signChangingTrace (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ‖x‖ < 1 then -1 else 2

lemma signChangingTrace_def (n : ℕ) :
    signChangingTrace n = fun x ↦ if ‖x‖ < 1 then -1 else 2 := by rfl

@[simp, grind =]
lemma signChangingTrace_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    signChangingTrace n x = if ‖x‖ < 1 then -1 else 2 := by rfl

/-- The radial step profile `signChangingTrace n` belongs to $L_{1,\mathrm{loc}}(\mathbb{R}^n)$. -/
lemma memLocLpSpace_signChangingTrace (n : ℕ) : MemLocLpSpace n 1 (signChangingTrace n) := by
  rw [memLocLpSpace_iff]; intro r _
  have hmeas : Measurable (signChangingTrace n) :=
    Measurable.ite (isOpen_lt continuous_norm continuous_const).measurableSet
      measurable_const measurable_const
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine (memLp_top_of_bound hmeas.aestronglyMeasurable 2
    (Filter.Eventually.of_forall fun x ↦ ?_)).mono_exponent le_top
  rw [signChangingTrace_apply]; split_ifs <;> norm_num

/-- Explicit concentric ball-integral formula $\int_{B_r(0)} \mathrm{signChangingTrace}_n(x) \, dx =
|B_1(0)| (2 r^n - 3)$ for all $r \ge 1$. -/
lemma ballIntegral_signChangingTrace_of_one_le {n : ℕ} {r : ℝ} (hr : 1 ≤ r) :
    ballIntegral n (signChangingTrace n) r =
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal * (2 * r ^ n - 3) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hdecomp : signChangingTrace n = fun x : EuclideanSpace ℝ (Fin n) ↦
      (2 : ℝ) - (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator (fun _ ↦ (3 : ℝ)) x := by
    ext x; by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1
    · have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
      simp [signChangingTrace_apply, hx, hx_lt]; norm_num
    · have hx_nlt : ¬ ‖x‖ < 1 := fun h ↦ hx (mem_ball_zero_iff.mpr h)
      simp [signChangingTrace_apply, hx, hx_nlt]
  have hint_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ (2 : ℝ))
      (Metric.ball 0 r) volume := integrableOn_const (hs := measure_ball_lt_top.ne)
  have hint_ind : IntegrableOn
      ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1).indicator fun _ ↦ (3 : ℝ))
      (Metric.ball 0 r) volume :=
    ((integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator
      measurableSet_ball).integrableOn
  have hvol_r : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)).toReal =
      r ^ n * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
    rw [Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin n)) hr0,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr0.le n)]
  rw [ballIntegral_apply, hdecomp, integral_sub hint_const hint_ind, setIntegral_const,
    setIntegral_indicator measurableSet_ball, Set.inter_eq_right.mpr (Metric.ball_subset_ball hr),
    setIntegral_const, Measure.real_def, Measure.real_def, smul_eq_mul, smul_eq_mul, hvol_r]
  ring

/-- For $n \ge 1$, `signChangingTrace n` has nondecreasing and nonnegative concentric open-ball
integrals on $[2, \infty)$. -/
lemma hasEventuallyMonotoneNonnegBallIntegral_signChangingTrace {n : ℕ} (hn : 1 ≤ n) :
    HasEventuallyMonotoneNonnegBallIntegral n (signChangingTrace n) := by
  refine hasEventuallyMonotoneNonnegBallIntegral_iff.mpr ⟨2, by norm_num, ?_, ?_⟩
  · intro r₁ hr₁ r₂ hr₂ hr₁₂
    have hr₁_one : 1 ≤ r₁ := by linarith [Set.mem_Ici.mp hr₁]
    have hr₂_one : 1 ≤ r₂ := by linarith [Set.mem_Ici.mp hr₂]
    rw [ballIntegral_signChangingTrace_of_one_le hr₁_one,
      ballIntegral_signChangingTrace_of_one_le hr₂_one]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    linarith [pow_le_pow_left₀ (by linarith : 0 ≤ r₁) hr₁₂ n]
  · intro r hr
    rw [ballIntegral_signChangingTrace_of_one_le (by linarith : 1 ≤ r)]
    have hr_pow : 2 ≤ r ^ n := by
      calc (2 : ℝ) ≤ r ^ 1 := by simpa using hr
        _ ≤ r ^ n := pow_le_pow_right₀ (by linarith) hn
    exact mul_nonneg ENNReal.toReal_nonneg (by linarith)

/-- `signChangingTrace n` is not a.e. nonnegative with respect to Lebesgue volume on
$\mathbb{R}^n$, strictly separating concentric ball-integral positivity from pointwise a.e.
nonnegativity. -/
lemma not_ae_nonneg_signChangingTrace (n : ℕ) :
    ¬ (∀ᵐ x ∂volume, 0 ≤ signChangingTrace n x) := by
  intro h_ae
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆
      {x | ¬ 0 ≤ signChangingTrace n x} := fun x hx ↦ by
    have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    simp [signChangingTrace_apply, hx_lt]
  have hzero : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) = 0 :=
    measure_mono_null hsub (ae_iff.mp h_ae)
  exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one).ne' hzero

end BallIntegralTraces

/-! ### 2. Zero Weak Solutions and Non-Triviality from Nonzero Initial Traces -/

section ZeroAndNontrivialTraces

private lemma ae_admissibleOperator_zero_eq_zero {n m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hp : 0 < p) (ha : IsAdmissibleOperator n m A p a)
    (htriv : IsTrivialOnHalfSpace n u) :
    ∀ᵐ z ∂(volume.restrict (upperHalfSpace n)),
      ∀ α ∈ multiIndexFinset n m, a α z (u z) = 0 := by
  have hall : ∀ᵐ z ∂(volume.restrict (upperHalfSpace n)),
      ∀ α ∈ multiIndexFinset n m, ∀ ζ : ℝ, |a α z ζ| ≤ A * |ζ| ^ p :=
    (Filter.eventually_all_finset (multiIndexFinset n m)).mpr fun α hα ↦
      (isAdmissibleOperator_iff.mp ha α hα).2.2
  filter_upwards [hall, isTrivialOnHalfSpace_iff.mp htriv] with z hz huz α hα
  have hle : |a α z (u z)| ≤ 0 := by
    simpa [Pi.zero_apply, huz, Real.zero_rpow hp.ne'] using hz α hα (u z)
  exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))

/-- If $p > 0$, $a$ is an admissible operator, and $f(0) = 0$, then the identically zero function
is a global weak solution of the homogeneous evolution equation with zero initial traces. -/
lemma isGlobalWeakEquationSolution_zero {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ} {f : ℝ → ℝ}
    (hp : 0 < p) (ha : IsAdmissibleOperator n m A p a) (hf0 : f 0 = 0) :
    IsGlobalWeakEquationSolution n k m p a (fun _ _ ↦ 0) f 0 := by
  have hzero1 : MemLocLpHalfSpace n 1 (0 : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :=
    memLocLpHalfSpace_iff.mpr fun _ _ ↦ MemLp.zero
  have hzerop : MemLocLpHalfSpace n (ENNReal.ofReal p) (0 : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :=
    memLocLpHalfSpace_iff.mpr fun _ _ ↦ MemLp.zero
  have hf_zero : (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
      f |(0 : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) z|) = 0 :=
    funext fun _ ↦ by simp [hf0]
  have hzero_f : MemLocLpHalfSpace n 1
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ f |(0 : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) z|) := by
    rwa [hf_zero]
  refine isGlobalWeakEquationSolution_iff.mpr ⟨hzero1, hzerop, hzero_f, fun φ _ _ ↦ ?_⟩
  have ha0 :=
    ae_admissibleOperator_zero_eq_zero hp ha (isTrivialOnHalfSpace_iff.mpr Filter.EventuallyEq.rfl)
  have hspat : (∫ z in upperHalfSpace n, ∑ α ∈ multiIndexFinset n m,
      (-1 : ℝ) ^ m * a α z 0 * spatialMultiDeriv α φ z) = 0 :=
    integral_eq_zero_of_ae (by
      filter_upwards [ha0] with z hz
      exact Finset.sum_eq_zero fun α hα ↦ by
        have hz0 : a α z 0 = 0 := hz α hα
        rw [hz0, mul_zero, zero_mul])
  simp [hspat, hf0]

/-- If $p > 0$, $a$ is an admissible operator, and $f(0) = 0$, then the identically zero function
is a global weak solution of the evolution inequality with zero initial traces. -/
lemma isGlobalWeakSolution_zero {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ} {f : ℝ → ℝ}
    (hp : 0 < p) (ha : IsAdmissibleOperator n m A p a) (hf0 : f 0 = 0) :
    IsGlobalWeakSolution n k m p a (fun _ _ ↦ 0) f 0 :=
  (isGlobalWeakEquationSolution_zero hp ha hf0).isGlobalWeakSolution

private lemma integral_mul_spatialCutoff_ge_of_ballIntegral_ge {n : ℕ} {r₁ r₂ c : ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : MemLocLpSpace n 1 v) (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hball : ∀ ρ ∈ Set.Ioo r₁ r₂, c ≤ ballIntegral n v ρ) :
    c ≤ ∫ x, v x * spatialCutoff n r₁ r₂ x := by
  let δ : ℝ := r₂ - r₁
  let K : ℝ → ℝ := fun ρ ↦ deriv Real.smoothTransition ((r₂ - ρ) / δ) / δ
  have hd_cont : Continuous (deriv Real.smoothTransition) := by
    simpa only [iteratedDeriv_one] using
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedDeriv 1 (by simp)
  have hK_cont : Continuous K :=
    (hd_cont.comp ((continuous_const.sub continuous_id).div_const δ)).div_const δ
  have hK_int : IntegrableOn K (Set.Ioo r₁ r₂) volume :=
    (hK_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hK_one : ∫ ρ in Set.Ioo r₁ r₂, K ρ = 1 := by
    have h0 := spatialCutoff_eq_setIntegral_Ioo (n := n) hr 0
    rw [spatialCutoff_eq_one_of_le hr (by simp [hr₁.le])] at h0
    refine (setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_).symm.trans h0.symm
    have hmem : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 ρ :=
      mem_ball_zero_iff.mpr (by simpa using hr₁.trans hρ.1)
    simp [K, δ, hmem]
  have hv_ball := memLocLpSpace_one_iff_integrableOn.mp hv r₂ (hr₁.trans hr)
  let U : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {q | q.1 ∈ Metric.ball 0 q.2}
  have hU : MeasurableSet U := (show U = {q | ‖q.1‖ < q.2} by ext q; simp [U]) ▸
    (isOpen_lt continuous_fst.norm continuous_snd).measurableSet
  have hF_right := ((hv_ball.mul_prod hK_int).indicator hU).integral_prod_right
  have hint_prod : IntegrableOn (fun ρ ↦ K ρ * (∫ x in Metric.ball 0 ρ, v x))
      (Set.Ioo r₁ r₂) volume := by
    refine hF_right.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦ ?_)
    dsimp only
    have hpt : (fun x : EuclideanSpace ℝ (Fin n) ↦ U.indicator (fun q ↦ v q.1 * K q.2) (x, ρ)) =
        (Metric.ball 0 ρ).indicator (fun x ↦ K ρ * v x) := by
      ext x; by_cases hxρ : x ∈ Metric.ball 0 ρ
      · rw [Set.indicator_of_mem (show (x, ρ) ∈ U from hxρ), Set.indicator_of_mem hxρ, mul_comm]
      · rw [Set.indicator_of_notMem (show (x, ρ) ∉ U from hxρ), Set.indicator_of_notMem hxρ]
    rw [hpt, setIntegral_indicator measurableSet_ball,
      Set.inter_eq_right.mpr (Metric.ball_subset_ball hρ.2.le), integral_const_mul]
  rw [integral_mul_spatialCutoff_eq_ballIntegral hv hr₁ hr]
  calc c = (∫ ρ in Set.Ioo r₁ r₂, K ρ) * c := by rw [hK_one, one_mul]
    _ = ∫ ρ in Set.Ioo r₁ r₂, K ρ * c := (integral_mul_const c K).symm
    _ ≤ ∫ ρ in Set.Ioo r₁ r₂, K ρ * (∫ x in Metric.ball 0 ρ, v x) := by
      refine setIntegral_mono_on (hK_int.mul_const c) hint_prod measurableSet_Ioo fun ρ hρ ↦ ?_
      exact mul_le_mul_of_nonneg_left (by simpa only [ballIntegral_apply] using hball ρ hρ)
        (div_nonneg Real.smoothTransition.monotone.deriv_nonneg (sub_pos.mpr hr).le)

/-- No global weak solution can be a.e. zero on $\mathbb{R}_+^{n+1}$ when the highest-order initial
trace $u_{k-1}$ has a strictly positive concentric ball integral on an interval $(R, 2 R)$ ($R > 0$)
bounded away from zero. -/
theorem not_isGlobalWeakSolution_of_isTrivialOnHalfSpace_of_ballIntegral_pos {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hk : 1 ≤ k) (hp : 0 < p) (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) (hf : IsAdmissibleNonlinearity p f)
    (hball_pos : ∃ R c : ℝ, 0 < R ∧ 0 < c ∧
      ∀ ρ ∈ Set.Ioo R (2 * R), c ≤ ballIntegral n (uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) ρ)
    (htriv : IsTrivialOnHalfSpace n u) :
    ¬ IsGlobalWeakSolution n k m p a uInit f u := by
  rcases hball_pos with ⟨R, c, hR, hc, hball⟩
  intro hu
  have hr₁₂ : R < 2 * R := by linarith
  let φ := cylinderCutoff n 1 R (2 * R)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_cylinderCutoff hR hr₁₂
  have hφ_supp : HasCompactSupport φ := hasCompactSupport_cylinderCutoff hR hr₁₂ zero_lt_one
  have hφ_nn : ∀ z, 0 ≤ φ z := cylinderCutoff_nonneg n 1 R (2 * R)
  have hineq := (isGlobalWeakSolution_iff.mp hu).2.2.2 φ hφ_cd hφ_supp hφ_nn
  have hlhs1 : (∫ z in upperHalfSpace n, (-1 : ℝ) ^ k * u z * timeIteratedDeriv k φ z) = 0 :=
    integral_eq_zero_of_ae (by
      filter_upwards [isTrivialOnHalfSpace_iff.mp htriv] with z hz
      simp [hz])
  have hlhs2 : (∫ z in upperHalfSpace n,
      ∑ α ∈ multiIndexFinset n m, (-1 : ℝ) ^ m * a α z (u z) * spatialMultiDeriv α φ z) = 0 :=
    integral_eq_zero_of_ae (by
      filter_upwards [ae_admissibleOperator_zero_eq_zero hp ha htriv] with z hz
      exact Finset.sum_eq_zero fun α hα ↦ by rw [hz α hα, mul_zero, zero_mul])
  have hrhs_f : 0 ≤ ∫ z in upperHalfSpace n, f |u z| * φ z :=
    integral_nonneg fun z ↦ mul_nonneg (hf.nonneg (abs_nonneg (u z))) (hφ_nn z)
  have hrhs_init : (∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin k,
      (-1 : ℝ) ^ (i : ℕ) * uInit ⟨k - 1 - (i : ℕ), by omega⟩ x *
        timeIteratedDeriv (i : ℕ) φ (x, 0)) =
      ∫ x, uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x * spatialCutoff n R (2 * R) x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
    · simp [φ, cylinderCutoff_def, timeIteratedDeriv_mul_sep,
        temporalCutoff_zero hR hr₁₂ zero_lt_one]
    · intro i _ hi_ne
      have hi_pos : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hi_ne (Fin.ext h0)
      simp [φ, cylinderCutoff_def, timeIteratedDeriv_mul_sep,
        iteratedDeriv_temporalCutoff_zero hi_pos hR hr₁₂ zero_lt_one]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hc_le := integral_mul_spatialCutoff_ge_of_ballIntegral_ge
    (huInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) hR hr₁₂ hball
  linarith

private lemma exists_pos_ballIntegral_of_ae_nonneg_ne_zero {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : MemLocLpSpace n 1 v)
    (hv_nn : ∀ᵐ x ∂volume, 0 ≤ v x) (hv_ne : ¬ (v =ᵐ[volume] 0)) :
    ∃ R : ℝ, 0 < R ∧ 0 < ballIntegral n v R := by
  by_contra! hle
  apply hv_ne
  have hcover : (⋃ j : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((j : ℝ) + 1)) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, mem_ball_zero_iff, Set.mem_univ, iff_true]
    obtain ⟨j, hj⟩ := exists_nat_gt ‖x‖; exact ⟨j, hj.trans (by linarith)⟩
  have hae_ball : ∀ j : ℕ,
      v =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((j : ℝ) + 1))] 0 := by
    intro j
    have hR : 0 < (j : ℝ) + 1 := by positivity
    have hint := memLocLpSpace_one_iff_integrableOn.mp hv ((j : ℝ) + 1) hR
    have hzero : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((j : ℝ) + 1), v x = 0 :=
      le_antisymm (by simpa only [ballIntegral_apply] using hle ((j : ℝ) + 1) hR)
        (setIntegral_nonneg_of_ae hv_nn)
    exact (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hv_nn) hint).mp hzero
  rw [Filter.EventuallyEq, ← Measure.restrict_univ (μ := volume), ← hcover, ae_restrict_iUnion_iff]
  exact hae_ball

/-- No global weak solution can be a.e. zero on $\mathbb{R}_+^{n+1}$ when the highest-order initial
trace $u_{k-1} \in L_{1,\mathrm{loc}}(\mathbb{R}^n)$ is a.e. nonnegative and not a.e. zero. -/
theorem not_isGlobalWeakSolution_of_isTrivialOnHalfSpace_of_ae_nonneg_ne_zero {n k m : ℕ}
    {A p : ℝ} {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hk : 1 ≤ k) (hp : 0 < p) (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) (hf : IsAdmissibleNonlinearity p f)
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x)
    (huInit_ne : ¬ (uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ =ᵐ[volume] 0))
    (htriv : IsTrivialOnHalfSpace n u) :
    ¬ IsGlobalWeakSolution n k m p a uInit f u := by
  let v := uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  have hv : MemLocLpSpace n 1 v := huInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
  obtain ⟨R, hR, hR_pos⟩ := exists_pos_ballIntegral_of_ae_nonneg_ne_zero hv huInit_nn huInit_ne
  have hmono := monotoneOn_ballIntegral_of_ae_nonneg hv huInit_nn
  exact not_isGlobalWeakSolution_of_isTrivialOnHalfSpace_of_ballIntegral_pos hk hp ha huInit hf
    ⟨R, ballIntegral n v R, hR, hR_pos, fun ρ hρ ↦ hmono hR.le (hR.trans hρ.1).le hρ.1.le⟩ htriv

end ZeroAndNontrivialTraces

/-! ### 3. General $n$-Dimensional Stationary Weak Solutions and Time-Independent Lifting -/

section StationaryLifting

/-- Admissibility of stationary $m$-th order Carathéodory operator coefficients $a_{0,\alpha}$
($|\alpha| = m$) on $\mathbb{R}^n$: measurability in $x$, a.e. continuity in $\zeta$, and power
growth $|a_{0,\alpha}(x, \zeta)| \le A |\zeta|^p$ a.e. on $\mathbb{R}^n$. -/
def IsAdmissibleStationaryOperator (n m : ℕ) (A p : ℝ)
    (a₀ : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ∀ α ∈ multiIndexFinset n m,
    (∀ ζ : ℝ, AEStronglyMeasurable (fun x ↦ a₀ α x ζ) volume) ∧
    (∀ᵐ x ∂volume, Continuous (a₀ α x)) ∧
    (∀ᵐ x ∂volume, ∀ ζ : ℝ, |a₀ α x ζ| ≤ A * |ζ| ^ p)

lemma isAdmissibleStationaryOperator_def (n m : ℕ) (A p : ℝ)
    (a₀ : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    IsAdmissibleStationaryOperator n m A p a₀ =
      (∀ α ∈ multiIndexFinset n m,
        (∀ ζ : ℝ, AEStronglyMeasurable (fun x ↦ a₀ α x ζ) volume) ∧
        (∀ᵐ x ∂volume, Continuous (a₀ α x)) ∧
        (∀ᵐ x ∂volume, ∀ ζ : ℝ, |a₀ α x ζ| ≤ A * |ζ| ^ p)) := by rfl

@[simp, grind =]
lemma isAdmissibleStationaryOperator_iff {n m : ℕ} {A p : ℝ}
    {a₀ : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} :
    IsAdmissibleStationaryOperator n m A p a₀ ↔
      ∀ α ∈ multiIndexFinset n m,
        (∀ ζ : ℝ, AEStronglyMeasurable (fun x ↦ a₀ α x ζ) volume) ∧
        (∀ᵐ x ∂volume, Continuous (a₀ α x)) ∧
        (∀ᵐ x ∂volume, ∀ ζ : ℝ, |a₀ α x ζ| ≤ A * |ζ| ^ p) := by rfl

/-- Weak solution $v \in L_{1,\mathrm{loc}}(\mathbb{R}^n) \cap L_{p,\mathrm{loc}}(\mathbb{R}^n)$
of the stationary $m$-th order differential inequality
$- \sum_{|\alpha|=m} \partial^\alpha a_{0,\alpha}(x, v) \ge f(|v|)$ in $\mathbb{R}^n$. -/
def IsStationaryWeakSolution (n m : ℕ) (p : ℝ)
    (a₀ : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (f : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemLocLpSpace n 1 v ∧ MemLocLpSpace n (ENNReal.ofReal p) v ∧
  MemLocLpSpace n 1 (fun x ↦ f |v x|) ∧
  ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → (∀ x, 0 ≤ ψ x) →
      -(∫ x, ∑ α ∈ multiIndexFinset n m,
          (-1 : ℝ) ^ m * a₀ α x (v x) * spatialPartialDeriv α ψ x) ≥
        ∫ x, f |v x| * ψ x

lemma isStationaryWeakSolution_def (n m : ℕ) (p : ℝ)
    (a₀ : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (f : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsStationaryWeakSolution n m p a₀ f v =
      (MemLocLpSpace n 1 v ∧ MemLocLpSpace n (ENNReal.ofReal p) v ∧
        MemLocLpSpace n 1 (fun x ↦ f |v x|) ∧
        ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → (∀ x, 0 ≤ ψ x) →
            -(∫ x, ∑ α ∈ multiIndexFinset n m,
                (-1 : ℝ) ^ m * a₀ α x (v x) * spatialPartialDeriv α ψ x) ≥
              ∫ x, f |v x| * ψ x) := by rfl

@[simp, grind =]
lemma isStationaryWeakSolution_iff {n m : ℕ} {p : ℝ}
    {a₀ : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {f : ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStationaryWeakSolution n m p a₀ f v ↔
      MemLocLpSpace n 1 v ∧ MemLocLpSpace n (ENNReal.ofReal p) v ∧
        MemLocLpSpace n 1 (fun x ↦ f |v x|) ∧
        ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → (∀ x, 0 ≤ ψ x) →
            -(∫ x, ∑ α ∈ multiIndexFinset n m,
                (-1 : ℝ) ^ m * a₀ α x (v x) * spatialPartialDeriv α ψ x) ≥
              ∫ x, f |v x| * ψ x := by rfl

private lemma restrict_upperHalfSpace_eq_prod (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)).restrict (upperHalfSpace n) =
      volume.prod (volume.restrict (Set.Ioi (0 : ℝ))) := by
  rw [upperHalfSpace_def, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

private lemma restrict_scaledCylinder_eq_prod (n : ℕ) (r κ : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)).restrict (scaledCylinder n r κ) =
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)).prod
        (volume.restrict (Set.Ioo (0 : ℝ) (r ^ κ))) := by
  rw [scaledCylinder_def, Measure.volume_eq_prod, Measure.prod_restrict]

/-- Every admissible stationary Carathéodory operator $a_0$ on $\mathbb{R}^n$ lifts to a
time-independent admissible operator $(x, t, \zeta) \mapsto a_{0,\alpha}(x, \zeta)$ on
$\mathbb{R}_+^{n+1}$. -/
lemma IsAdmissibleStationaryOperator.isAdmissibleOperator {n m : ℕ} {A p : ℝ}
    {a₀ : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (ha₀ : IsAdmissibleStationaryOperator n m A p a₀) :
    IsAdmissibleOperator n m A p (fun α z ↦ a₀ α z.1) := by
  rw [isAdmissibleOperator_iff]
  intro α hα
  rcases isAdmissibleStationaryOperator_iff.mp ha₀ α hα with ⟨hmeas, hcont, hbound⟩
  rw [restrict_upperHalfSpace_eq_prod n]
  exact ⟨fun ζ ↦ (hmeas ζ).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst,
    Measure.quasiMeasurePreserving_fst.ae hcont,
    Measure.quasiMeasurePreserving_fst.ae hbound⟩

private lemma memLocLpHalfSpace_comp_fst_of_ne {n : ℕ} {q : ℝ≥0∞}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hq0 : q ≠ 0) (hq_top : q ≠ ⊤) (hw : MemLocLpSpace n q w) :
    MemLocLpHalfSpace n q (fun z ↦ w z.1) := by
  rw [memLocLpHalfSpace_iff]
  intro r hr
  rw [restrict_scaledCylinder_eq_prod n r 1]
  have hmeas : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ w z.1)
      ((volume.restrict (Metric.ball 0 r)).prod (volume.restrict (Set.Ioo 0 (r ^ (1 : ℝ))))) :=
    (memLocLpSpace_iff.mp hw r hr).aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  rw [← integrable_norm_rpow_iff hmeas hq0 hq_top]
  have hw_rpow : Integrable (fun x ↦ ‖w x‖ ^ q.toReal) (volume.restrict (Metric.ball 0 r)) :=
    (memLocLpSpace_iff.mp hw r hr).integrable_norm_rpow hq0 hq_top
  have hconst_t : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.Ioo 0 (r ^ (1 : ℝ)))) :=
    integrableOn_const (hs := by simp [Real.volume_Ioo])
  simpa only [mul_one] using hw_rpow.mul_prod hconst_t

private lemma contDiff_iteratedDeriv_top (k : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k g) :=
  contDiff_of_differentiable_iteratedDeriv fun m _ ↦ by
    rw [show iteratedDeriv m (iteratedDeriv k g) = iteratedDeriv (m + k) g from
      funext fun _ ↦ by simp [iteratedDeriv_eq_iterate, Function.iterate_add_apply]]
    exact hg.differentiable_iteratedDeriv (m + k) (mod_cast ENat.natCast_lt_top (m + k))

private lemma hasCompactSupport_iteratedDeriv :
    ∀ (k : ℕ) {g : ℝ → ℝ}, HasCompactSupport g → HasCompactSupport (iteratedDeriv k g)
  | 0, _, hg => by simpa only [iteratedDeriv_zero] using hg
  | k + 1, _, hg => by rw [iteratedDeriv_succ]; exact (hasCompactSupport_iteratedDeriv k hg).deriv

private lemma integral_Ioi_const_mul_iteratedDeriv :
    ∀ (k : ℕ), 1 ≤ k → ∀ (c : ℝ) {g : ℝ → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      (∫ t in Set.Ioi (0 : ℝ), (-1 : ℝ) ^ k * c * iteratedDeriv k g t) =
        (-1 : ℝ) ^ (k - 1) * c * iteratedDeriv (k - 1) g 0
  | 0, hk, _, _, _, _ => by omega
  | k + 1, _, c, g, hg_cd, hg_supp => by
    let G : ℝ → ℝ := iteratedDeriv k g
    have hG_cd : ContDiff ℝ 1 G :=
      (contDiff_iteratedDeriv_top k hg_cd).of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))
    have hG_supp : HasCompactSupport G := hasCompactSupport_iteratedDeriv k hg_supp
    have hftc := hG_supp.integral_Ioi_deriv_eq hG_cd 0
    have hlhs : (∫ t in Set.Ioi (0 : ℝ), (-1 : ℝ) ^ (k + 1) * c * iteratedDeriv (k + 1) g t) =
        ((-1 : ℝ) ^ k * c) * (-∫ t in Set.Ioi (0 : ℝ), deriv G t) := by
      rw [← integral_neg, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
        dsimp [G]; rw [iteratedDeriv_succ, pow_succ]; ring
    rw [hlhs, show -∫ t in Set.Ioi (0 : ℝ), deriv G t = G 0 by linarith, Nat.add_sub_cancel]

/-- Initial traces $u_0(x) = v(x)$ and $u_i(x) = 0$ ($i \ge 1$) of any stationary weak solution
$v$ belong to $L_{1,\mathrm{loc}}(\mathbb{R}^n)$. -/
lemma IsStationaryWeakSolution.memLocLpSpace_const_time_init {n k m : ℕ} {p : ℝ}
    {a₀ : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {f : ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : IsStationaryWeakSolution n m p a₀ f v)
    (i : Fin k) :
    MemLocLpSpace n 1 (fun x ↦ if (i : ℕ) = 0 then v x else 0) := by
  by_cases hi : (i : ℕ) = 0
  · simpa [hi] using (isStationaryWeakSolution_iff.mp hv).1
  · simp only [hi, ↓reduceIte]
    exact memLocLpSpace_iff.mpr fun _ _ ↦ MemLp.zero

/-- Time-independent lifting of stationary weak solutions: for $k \ge 1$ and $p > 0$, every
stationary weak solution $v$ on $\mathbb{R}^n$ lifts to a global weak solution
$u(x, t) = v(x)$ on $\mathbb{R}_+^{n+1}$ with initial traces $u_0 = v$ and $u_i = 0$ ($i \ge 1$). -/
theorem IsStationaryWeakSolution.isGlobalWeakSolution_const_time {n k m : ℕ} {A p : ℝ}
    {a₀ : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {f : ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hk : 1 ≤ k) (hp : 0 < p) (ha₀ : IsAdmissibleStationaryOperator n m A p a₀)
    (hv : IsStationaryWeakSolution n m p a₀ f v) :
    IsGlobalWeakSolution n k m p (fun α z ↦ a₀ α z.1)
      (fun i x ↦ if (i : ℕ) = 0 then v x else 0) f (fun z ↦ v z.1) := by
  rcases isStationaryWeakSolution_iff.mp hv with ⟨hv1, hvp, hvf, hstat⟩
  have hu1 := memLocLpHalfSpace_comp_fst_of_ne one_ne_zero ENNReal.one_ne_top hv1
  have hup := memLocLpHalfSpace_comp_fst_of_ne
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hvp
  have huf := memLocLpHalfSpace_comp_fst_of_ne one_ne_zero ENNReal.one_ne_top hvf
  refine isGlobalWeakSolution_iff.mpr ⟨hu1, hup, huf, fun φ hφ_cd hφ_supp hφ_nn ↦ ?_⟩
  have htemp : (∫ z in upperHalfSpace n, (-1 : ℝ) ^ k * v z.1 * timeIteratedDeriv k φ z) =
      ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin k,
        (-1 : ℝ) ^ (i : ℕ) * (if k - 1 - (i : ℕ) = 0 then v x else 0) *
          timeIteratedDeriv (i : ℕ) φ (x, 0) := by
    have hint_t : IntegrableOn (fun z ↦ (-1 : ℝ) ^ k * v z.1 * timeIteratedDeriv k φ z)
        (upperHalfSpace n) volume :=
      ((hu1.integrableOn_mul_of_hasCompactSupport (continuous_timeIteratedDeriv k hφ_cd)
        (hasCompactSupport_timeIteratedDeriv k hφ_supp)).const_mul ((-1 : ℝ) ^ k)).congr
          (Filter.Eventually.of_forall fun _ ↦ by ring)
    rw [restrict_upperHalfSpace_eq_prod n,
      integral_prod _ (by rwa [← restrict_upperHalfSpace_eq_prod n])]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
    have htslice_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ φ (x, s)) :=
      hφ_cd.comp (contDiff_const.prodMk contDiff_id)
    have htslice_supp : HasCompactSupport (fun s : ℝ ↦ φ (x, s)) :=
      HasCompactSupport.of_support_subset_isCompact (hφ_supp.image continuous_snd) fun t ht ↦
        ⟨(x, t), subset_tsupport _ ht, rfl⟩
    rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ show
        (-1 : ℝ) ^ k * v x * timeIteratedDeriv k φ (x, t) =
          (-1 : ℝ) ^ k * v x * iteratedDeriv k (fun s ↦ φ (x, s)) t by rw [timeIteratedDeriv_def],
      integral_Ioi_const_mul_iteratedDeriv k hk (v x) htslice_cd htslice_supp,
      Finset.sum_eq_single ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩]
    · simp [timeIteratedDeriv_def]
    · intro i _ hi_ne
      have hi_lt : (i : ℕ) < k := i.isLt
      have hsub_ne : k - 1 - (i : ℕ) ≠ 0 := fun h0 ↦ hi_ne (Fin.ext (by dsimp; omega))
      simp [hsub_ne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have ha := ha₀.isAdmissibleOperator
  have hint_spat : IntegrableOn (fun z ↦ ∑ α ∈ multiIndexFinset n m,
      (-1 : ℝ) ^ m * a₀ α z.1 (v z.1) * spatialMultiDeriv α φ z) (upperHalfSpace n) volume :=
    integrable_finsetSum _ fun α hα ↦
      ((ha.integrableOn_mul_of_hasCompactSupport hp hα hup
        (continuous_spatialMultiDeriv α hφ_cd)
        (hasCompactSupport_spatialMultiDeriv α hφ_supp)).const_mul ((-1 : ℝ) ^ m)).congr
          (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hint_rhs : IntegrableOn (fun z ↦ f |v z.1| * φ z) (upperHalfSpace n) volume :=
    huf.integrableOn_mul_of_hasCompactSupport hφ_cd.continuous hφ_supp
  have hspat_prod : -(∫ z in upperHalfSpace n, ∑ α ∈ multiIndexFinset n m,
      (-1 : ℝ) ^ m * a₀ α z.1 (v z.1) * spatialMultiDeriv α φ z) =
      ∫ t in Set.Ioi (0 : ℝ), -(∫ x, ∑ α ∈ multiIndexFinset n m,
        (-1 : ℝ) ^ m * a₀ α x (v x) * spatialPartialDeriv α (fun y ↦ φ (y, t)) x) := by
    rw [restrict_upperHalfSpace_eq_prod n,
      integral_prod_symm _ (by rwa [← restrict_upperHalfSpace_eq_prod n]), ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      simp only [spatialMultiDeriv_def]
  have hrhs_prod : (∫ z in upperHalfSpace n, f |v z.1| * φ z) =
      ∫ t in Set.Ioi (0 : ℝ), ∫ x, f |v x| * φ (x, t) := by
    rw [restrict_upperHalfSpace_eq_prod n,
      integral_prod_symm _ (by rwa [← restrict_upperHalfSpace_eq_prod n])]
  have hint_spat_t : IntegrableOn (fun t : ℝ ↦ -(∫ x, ∑ α ∈ multiIndexFinset n m,
      (-1 : ℝ) ^ m * a₀ α x (v x) * spatialPartialDeriv α (fun y ↦ φ (y, t)) x))
      (Set.Ioi (0 : ℝ)) volume := by
    have hprod : Integrable (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ ∑ α ∈ multiIndexFinset n m,
        (-1 : ℝ) ^ m * a₀ α z.1 (v z.1) * spatialMultiDeriv α φ z)
        (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      rwa [← restrict_upperHalfSpace_eq_prod n]
    exact hprod.integral_prod_right.neg.congr (Filter.Eventually.of_forall fun t ↦ by
      simp only [Pi.neg_apply, spatialMultiDeriv_def])
  have hint_rhs_t : IntegrableOn (fun t : ℝ ↦ ∫ x, f |v x| * φ (x, t))
      (Set.Ioi (0 : ℝ)) volume := by
    have hprod : Integrable (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ f |v z.1| * φ z)
        (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      rwa [← restrict_upperHalfSpace_eq_prod n]
    exact hprod.integral_prod_right
  have hmono : (∫ z in upperHalfSpace n, f |v z.1| * φ z) ≤
      -(∫ z in upperHalfSpace n, ∑ α ∈ multiIndexFinset n m,
        (-1 : ℝ) ^ m * a₀ α z.1 (v z.1) * spatialMultiDeriv α φ z) := by
    rw [hrhs_prod, hspat_prod]
    refine setIntegral_mono hint_rhs_t hint_spat_t fun t ↦ ?_
    have hslice_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ φ (x, t)) :=
      hφ_cd.comp (contDiff_id.prodMk contDiff_const)
    have hslice_supp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦ φ (x, t)) :=
      HasCompactSupport.of_support_subset_isCompact (hφ_supp.image continuous_fst) fun x hx ↦
        ⟨(x, t), subset_tsupport _ hx, rfl⟩
    exact hstat (fun x ↦ φ (x, t)) hslice_cd hslice_supp fun x ↦ hφ_nn (x, t)
  linarith

/-- A time-independent profile $(x, t) \mapsto v(x)$ is a.e. zero on $\mathbb{R}_+^{n+1}$ if and
only if $v$ is a.e. zero on $\mathbb{R}^n$. -/
lemma isTrivialOnHalfSpace_const_time_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsTrivialOnHalfSpace n (fun z ↦ v z.1) ↔ v =ᵐ[volume] 0 := by
  rw [isTrivialOnHalfSpace_iff]
  refine ⟨fun htriv ↦ ?_, fun hv0 ↦ ?_⟩
  · rw [Filter.EventuallyEq, ae_iff] at htriv ⊢
    rw [Measure.restrict_apply' (measurableSet_upperHalfSpace n)] at htriv
    let S : Set (EuclideanSpace ℝ (Fin n)) := {x | ¬ v x = 0}
    have hsub : S ×ˢ Set.Ioo (0 : ℝ) 1 ⊆
        {a : EuclideanSpace ℝ (Fin n) × ℝ | ¬ v a.1 = 0} ∩ upperHalfSpace n :=
      fun z ⟨hz1, hz2⟩ ↦ ⟨hz1, mem_upperHalfSpace.mpr hz2.1⟩
    have hprod_zero : (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ))
        (S ×ˢ Set.Ioo (0 : ℝ) 1) = 0 := measure_mono_null hsub htriv
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
      mul_one] at hprod_zero
    exact hprod_zero
  · rw [restrict_upperHalfSpace_eq_prod n]
    exact Measure.quasiMeasurePreserving_fst.ae hv0

end StationaryLifting

/-! ### 4. Temporal ODE Upper-Integral Sharpness Witness -/

section TemporalSharpnessWitness

private lemma iteratedDeriv_exp_eq (i : ℕ) : iteratedDeriv i Real.exp = Real.exp := by
  rw [iteratedDeriv_eq_iterate]; induction i with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply', ih, Real.deriv_exp]

/-- For $m \ge 1$, $p > 0$, and $0 \le q \le 1$, the spatially homogeneous exponential profile
$u(x, t) = e^t$ is a global weak solution for `porousMediumCoeff n m p` and $\zeta \mapsto \zeta^q$
with constant unit initial traces $u_i(x) = 1$. -/
lemma isGlobalWeakSolution_porousMedium_exp_of_le_one {n k m : ℕ} (hm : 1 ≤ m) {p q : ℝ}
    (hp : 0 < p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsGlobalWeakSolution n k m p (porousMediumCoeff n m p) (fun _ _ ↦ 1) (fun ζ ↦ ζ ^ q)
      (fun z ↦ Real.exp z.2) := by
  have hsol := isGlobalWeakSolution_const_space_of_ode (n := n) (k := k) hm hp
    (isAdmissibleOperator_porousMediumCoeff hp)
    (fun α _ _ _ _ ζ ↦ by simp [porousMediumCoeff_apply]) Real.contDiff_exp
    (Real.continuous_rpow_const hq0).continuousOn (fun t ht ↦ by
      rw [iteratedDeriv_exp_eq, abs_of_pos (Real.exp_pos t)]
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp ht.le) hq1)
  simpa only [iteratedDeriv_exp_eq, Real.exp_zero] using hsol

/-- Temporal upper-integral sharpness witness at $q = 1$ ($k, m \ge 1$, $0 < p \le 1$):
$\zeta \mapsto \zeta^1$ is an admissible nonlinearity and fails `HasFiniteUpperTimeIntegral k`, yet
admits a non-trivial global weak solution for an admissible $m$-th order operator and
$L_{1,\mathrm{loc}}$ initial data with $u_{k-1} \ge 0$. -/
theorem exists_nontrivial_globalWeakSolution_time_borderline (n : ℕ) {k m : ℕ} (hk : 1 ≤ k)
    (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsAdmissibleNonlinearity p (fun ζ : ℝ ↦ ζ ^ (1 : ℝ)) ∧
      ¬ HasFiniteUpperTimeIntegral k (fun ζ : ℝ ↦ ζ ^ (1 : ℝ)) ∧
      ∃ (a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ)
        (uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
        (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
        IsAdmissibleOperator n m 1 p a ∧
        (∀ i : Fin k, MemLocLpSpace n 1 (uInit i)) ∧
        (∀ x, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x) ∧
        IsGlobalWeakSolution n k m p a uInit (fun ζ : ℝ ↦ ζ ^ (1 : ℝ)) u ∧
          ¬ IsTrivialOnHalfSpace n u := by
  refine ⟨isAdmissibleNonlinearity_rpow hp0 le_rfl hp1,
    fun h ↦ lt_irrefl (1 : ℝ) ((hasFiniteUpperTimeIntegral_rpow_iff hk).mp h),
    porousMediumCoeff n m p, fun _ _ ↦ 1, fun z ↦ Real.exp z.2,
    isAdmissibleOperator_porousMediumCoeff hp0,
    fun _ ↦ memLocLpSpace_one_iff_locallyIntegrable.mpr continuous_const.locallyIntegrable,
    fun _ ↦ zero_le_one,
    isGlobalWeakSolution_porousMedium_exp_of_le_one hm hp0 zero_le_one le_rfl,
    not_isTrivialOnHalfSpace_exp n⟩

end TemporalSharpnessWitness

end Papers.arxiv_2309_00574
