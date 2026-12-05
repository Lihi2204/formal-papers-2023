module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, "Some attempts on $L^{2}$
   boundedness for 1-D wave equations with time variable coeffecients", arXiv:2309.05986v1,
   https://arxiv.org/abs/2309.05986v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Problem Setup, Wave-Speed Hypotheses, and Spatial Antiderivatives

Formalizes the Cauchy problem setup, wave-speed assumptions **(A.1)**–**(A.4)**, total wave
energy, classical and strong Sobolev solution predicates, and spatial antiderivative definitions
from Section 1 and Section 2 of Ryo Ikehata (`arXiv:2309.05986v1`).

## Main declarations

* `Papers.arxiv_2309_05986.WaveSpeedA1`, `WaveSpeedA2`, `WaveSpeedA3`, `WaveSpeedA4`
* `Papers.arxiv_2309_05986.waveSpeedSup`, `Papers.arxiv_2309_05986.waveSpeedInf`
* `Papers.arxiv_2309_05986.IsTestFunction`, `Papers.arxiv_2309_05986.l2NormSq`,
  `Papers.arxiv_2309_05986.totalEnergy`
* `Papers.arxiv_2309_05986.IsClassicalWaveSolution`,
  `Papers.arxiv_2309_05986.IsStrongWaveSolution`
* `Papers.arxiv_2309_05986.spatialAntideriv`, `Papers.arxiv_2309_05986.antiderivWave`,
  `Papers.arxiv_2309_05986.initialEnergyConst`

## Source correspondence

* `main.tex`: Section 1 ((1.1), (1.2), (1.3), assumptions
  **(A.1)**–**(A.4)**, strong solution class, $v_1$, $I_0$) and Section 2 ($v(t, x)$, $v_0(x)$,
  $v_1(x)$, (2.6)).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2309_05986

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal Interval

/-! ### 1. Wave-Speed Assumptions `(A.1)`–`(A.4)` -/

/-- Assumption **(A.1)**: `a ∈ C¹([0, ∞))`, `a(t) > 0` for all `t ≥ 0`, and
`a_m := sup {a(t) : t ≥ 0} < +∞`. -/
def WaveSpeedA1 (a : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 a (Ici 0) ∧ (∀ t ≥ 0, 0 < a t) ∧ BddAbove (a '' Ici 0)

/-- Finite upper bound `a_m := sup {a(t) : t ≥ 0}` from **(A.1)**. -/
def waveSpeedSup (a : ℝ → ℝ) : ℝ := sSup (a '' Ici 0)

/-- Defining equality for `waveSpeedSup`. -/
theorem waveSpeedSup_def (a : ℝ → ℝ) : waveSpeedSup a = sSup (a '' Ici 0) := rfl

/-- Under **(A.1)**, `a t ≤ waveSpeedSup a` for every `t ≥ 0`. -/
theorem le_waveSpeedSup {a : ℝ → ℝ} (ha : WaveSpeedA1 a) {t : ℝ} (ht : 0 ≤ t) :
    a t ≤ waveSpeedSup a :=
  le_csSup ha.2.2 (mem_image_of_mem a ht)

/-- Under **(A.1)**, `0 < waveSpeedSup a`. -/
theorem waveSpeedSup_pos {a : ℝ → ℝ} (ha : WaveSpeedA1 a) : 0 < waveSpeedSup a :=
  lt_of_lt_of_le (ha.2.1 0 le_rfl) (le_waveSpeedSup ha le_rfl)

/-- Assumption **(A.2)**: `a'(t) ≥ 0` for all `t ≥ 0`. -/
def WaveSpeedA2 (a : ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, 0 ≤ derivWithin a (Ici 0) t

/-- Lower infimum `A₀ := inf {a(t) : t ≥ 0}` from **(A.3)** and **(A.4)**. -/
def waveSpeedInf (a : ℝ → ℝ) : ℝ := sInf (a '' Ici 0)

/-- Defining equality for `waveSpeedInf`. -/
theorem waveSpeedInf_def (a : ℝ → ℝ) : waveSpeedInf a = sInf (a '' Ici 0) := rfl

/-- When `0 < a t` for all `t ≥ 0`, `waveSpeedInf a ≤ a t` for every `t ≥ 0`. -/
theorem waveSpeedInf_le {a : ℝ → ℝ} (ha_pos : ∀ t ≥ 0, 0 < a t) {t : ℝ} (ht : 0 ≤ t) :
    waveSpeedInf a ≤ a t :=
  csInf_le ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact (ha_pos s hs).le⟩ (mem_image_of_mem a ht)

/-- Assumption **(A.3)**: `a'(t) ≤ 0` for all `t ≥ 0` and `A₀ := inf {a(t) : t ≥ 0} > 0`. -/
def WaveSpeedA3 (a : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, derivWithin a (Ici 0) t ≤ 0) ∧ 0 < waveSpeedInf a

/-- Assumption **(A.4)**: `A₀ > 0` and `a' ∈ L¹(0, ∞)`. -/
def WaveSpeedA4 (a : ℝ → ℝ) : Prop :=
  0 < waveSpeedInf a ∧ IntegrableOn (derivWithin a (Ici 0)) (Ioi 0) volume

/-! ### 2. Test Functions, `L²` Norm, Total Energy, and Wave Solutions -/

/-- Test-function initial data class `f ∈ C₀^∞(ℝ)`. -/
def IsTestFunction (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f

/-- Smoothness of a test function. -/
theorem IsTestFunction.contDiff {f : ℝ → ℝ} (hf : IsTestFunction f) : ContDiff ℝ ∞ f := hf.1

/-- Compact support of a test function. -/
theorem IsTestFunction.hasCompactSupport {f : ℝ → ℝ} (hf : IsTestFunction f) :
    HasCompactSupport f := hf.2

/-- Integrability of a test function on `ℝ`. -/
theorem IsTestFunction.integrable {f : ℝ → ℝ} (hf : IsTestFunction f) : Integrable f volume :=
  hf.1.continuous.integrable_of_hasCompactSupport hf.2

/-- Square-integrability (`L²(ℝ)`) of a test function. -/
theorem IsTestFunction.memLp_two {f : ℝ → ℝ} (hf : IsTestFunction f) : MemLp f 2 volume :=
  hf.1.continuous.memLp_of_hasCompactSupport hf.2

/-- Spatial derivative of a test function is again a test function. -/
theorem IsTestFunction.deriv {f : ℝ → ℝ} (hf : IsTestFunction f) : IsTestFunction (deriv f) :=
  ⟨contDiff_infty.mpr fun n ↦ (contDiff_succ_iff_deriv.mp
    (hf.1.of_le (mod_cast le_top) : ContDiff ℝ ((n + 1 : ℕ) : ℕ∞ω) f)).2.2, hf.2.deriv⟩

/-- Every test function has support contained in `[-L, L]` for some `L ≥ 0`. -/
theorem IsTestFunction.exists_support_subset_Icc {f : ℝ → ℝ} (hf : IsTestFunction f) :
    ∃ L : ℝ, 0 ≤ L ∧ support f ⊆ Icc (-L) L := by
  obtain ⟨R, hR⟩ := hf.2.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max R 0, le_max_right R 0, fun x hx ↦ ?_⟩
  have hx' : |x| ≤ R := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hR (subset_tsupport f hx)
  exact ⟨by linarith [neg_le_abs x, le_max_left R 0], by linarith [le_abs_self x, le_max_left R 0]⟩

/-- Squared `L²(ℝ)` norm `‖f‖² = ∫ x, f(x)² dx`. -/
def l2NormSq (f : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, f x ^ 2

/-- Defining equality for `l2NormSq`. -/
theorem l2NormSq_def (f : ℝ → ℝ) : l2NormSq f = ∫ x : ℝ, f x ^ 2 := rfl

/-- Nonnegativity of `l2NormSq f`. -/
theorem l2NormSq_nonneg (f : ℝ → ℝ) : 0 ≤ l2NormSq f :=
  integral_nonneg fun x ↦ sq_nonneg (f x)

/-- Total energy `E_u(t) = 2⁻¹ * (‖u_t(t, ·)‖² + a(t)² ‖u_x(t, ·)‖²)` from `(1.3)`. -/
def totalEnergy (a : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  2⁻¹ * (l2NormSq (fun x ↦ deriv (fun s ↦ u s x) t) + a t ^ 2 * l2NormSq (deriv (u t)))

/-- Defining equality for `totalEnergy`. -/
theorem totalEnergy_def (a : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    totalEnergy a u t =
      2⁻¹ * (l2NormSq (fun x ↦ deriv (fun s ↦ u s x) t) + a t ^ 2 * l2NormSq (deriv (u t))) := rfl

/-- Nonnegativity of `totalEnergy a u t`. -/
theorem totalEnergy_nonneg (a : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : 0 ≤ totalEnergy a u t := by
  rw [totalEnergy_def]
  have h1 := l2NormSq_nonneg (fun x ↦ deriv (fun s ↦ u s x) t)
  have h2 := l2NormSq_nonneg (deriv (u t))
  positivity

/-- Classical `C²` solution to `u_{tt} - a(t)² u_{xx} = 0` on `(0, ∞) × ℝ` with initial data
`u(0, x) = u₀(x)` and `u_t(0, x) = u₁(x)`. -/
def IsClassicalWaveSolution (a : ℝ → ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry u) ∧
    (∀ t > 0, ∀ x : ℝ,
      deriv (fun s ↦ deriv (fun r ↦ u r x) s) t - a t ^ 2 * deriv (deriv (u t)) x = 0) ∧
    (∀ x : ℝ, u 0 x = u₀ x) ∧
    (∀ x : ℝ, deriv (fun s ↦ u s x) 0 = u₁ x)

/-- Strong Sobolev solution `u ∈ C([0, ∞); H²(ℝ)) ∩ C¹([0, ∞); H¹(ℝ)) ∩ C²([0, ∞); L²(ℝ))` to
`u_{tt} - a(t)² u_{xx} = 0` with `u(0) = u₀` and `u_t(0) = u₁`. -/
def IsStrongWaveSolution (a : ℝ → ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ (h0 : ∀ k ≤ 2, ∀ t ≥ 0, MemLp (iteratedDeriv k (u t)) 2 volume)
    (h1 : ∀ k ≤ 1, ∀ t ≥ 0,
      MemLp (iteratedDeriv k (fun x ↦ deriv (fun s ↦ u s x) t)) 2 volume)
    (h2 : ∀ t ≥ 0,
      MemLp (fun x ↦ deriv (fun s ↦ deriv (fun r ↦ u r x) s) t) 2 volume),
    (∀ k (hk : k ≤ 2),
      ContinuousOn (fun t : ℝ ↦ if ht : 0 ≤ t then (h0 k hk t ht).toLp _ else 0) (Ici 0)) ∧
    (∀ k (hk : k ≤ 1),
      ContinuousOn (fun t : ℝ ↦ if ht : 0 ≤ t then (h1 k hk t ht).toLp _ else 0) (Ici 0)) ∧
    ContinuousOn (fun t : ℝ ↦ if ht : 0 ≤ t then (h2 t ht).toLp _ else 0) (Ici 0) ∧
    (∀ k (hk : k ≤ 1), ∀ (t : ℝ) (ht : 0 ≤ t),
      HasDerivWithinAt (fun s : ℝ ↦ if hs : 0 ≤ s then (h0 k (by omega) s hs).toLp _ else 0)
        ((h1 k hk t ht).toLp _) (Ici 0) t) ∧
    (∀ (t : ℝ) (ht : 0 ≤ t),
      HasDerivWithinAt (fun s : ℝ ↦ if hs : 0 ≤ s then (h1 0 zero_le_one s hs).toLp _ else 0)
        ((h2 t ht).toLp _) (Ici 0) t) ∧
    (∀ (t : ℝ) (ht : 0 < t),
      (h2 t (le_of_lt ht)).toLp _ - a t ^ 2 • (h0 2 le_rfl t (le_of_lt ht)).toLp _ = 0) ∧
    (∀ x : ℝ, u 0 x = u₀ x) ∧
    (∀ x : ℝ, deriv (fun s ↦ u s x) 0 = u₁ x)

/-! ### 3. Spatial Antiderivatives and Initial Constant `I₀` -/

/-- Spatial antiderivative `∫_{-∞}^x f(y) dy` modeled via `∫ y in Iic x, f y`. -/
def spatialAntideriv (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Iic x, f y

/-- Defining equality for `spatialAntideriv`. -/
theorem spatialAntideriv_def (f : ℝ → ℝ) (x : ℝ) :
    spatialAntideriv f x = ∫ y in Iic x, f y := rfl

/-- Spatial antiderivative `v(t, x) := ∫_{-∞}^x u(t, y) dy` of a wave solution `u`. -/
def antiderivWave (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  spatialAntideriv (u t) x

/-- Defining equality for `antiderivWave`. -/
theorem antiderivWave_def (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    antiderivWave u t x = spatialAntideriv (u t) x := rfl

/-- Initial energy constant `I₀ := (‖v₁‖² + a(0)² ‖u₀‖²)^{1/2}` from Theorem 1.1 and (2.6). -/
def initialEnergyConst (a : ℝ → ℝ) (u₀ u₁ : ℝ → ℝ) : ℝ :=
  Real.sqrt (l2NormSq (spatialAntideriv u₁) + a 0 ^ 2 * l2NormSq u₀)

/-- Defining equality for `initialEnergyConst`. -/
theorem initialEnergyConst_def (a : ℝ → ℝ) (u₀ u₁ : ℝ → ℝ) :
    initialEnergyConst a u₀ u₁ =
      Real.sqrt (l2NormSq (spatialAntideriv u₁) + a 0 ^ 2 * l2NormSq u₀) := rfl

/-- Nonnegativity of `initialEnergyConst a u₀ u₁`. -/
theorem initialEnergyConst_nonneg (a : ℝ → ℝ) (u₀ u₁ : ℝ → ℝ) :
    0 ≤ initialEnergyConst a u₀ u₁ :=
  Real.sqrt_nonneg _

/-- Square of `initialEnergyConst a u₀ u₁`. -/
theorem initialEnergyConst_sq (a : ℝ → ℝ) (u₀ u₁ : ℝ → ℝ) :
    initialEnergyConst a u₀ u₁ ^ 2 = l2NormSq (spatialAntideriv u₁) + a 0 ^ 2 * l2NormSq u₀ := by
  rw [initialEnergyConst_def]
  have h1 := l2NormSq_nonneg (spatialAntideriv u₁)
  have h2 := l2NormSq_nonneg u₀
  exact Real.sq_sqrt (by positivity)

/-- If `support f ⊆ Icc (-L) L`, then `spatialAntideriv f x = 0` for all `x < -L`. -/
theorem spatialAntideriv_eq_zero_of_lt {f : ℝ → ℝ} {L x : ℝ}
    (hsupp : support f ⊆ Icc (-L) L) (hx : x < -L) :
    spatialAntideriv f x = 0 := by
  rw [spatialAntideriv_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
  by_contra hfy
  have hmem := hsupp (mem_support.mpr hfy)
  linarith [mem_Iic.mp hy, hmem.1]

/-- If `support f ⊆ Icc (-L) L` and `Integrable f`, then `spatialAntideriv f x = ∫ y in a..x, f y`
for every `a < -L`. -/
theorem spatialAntideriv_eq_intervalIntegral {f : ℝ → ℝ} (hf : Integrable f volume)
    {L a x : ℝ} (hsupp : support f ⊆ Icc (-L) L) (ha : a < -L) :
    spatialAntideriv f x = ∫ y in a..x, f y := by
  rw [spatialAntideriv_def, ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn
    hf.integrableOn]
  have hzero : ∫ y in Iic a, f y = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    by_contra hfy
    have hmem := hsupp (mem_support.mpr hfy)
    linarith [mem_Iic.mp hy, hmem.1]
  rw [hzero, sub_zero]

/-- For a continuous integrable function `f : ℝ → ℝ`, `spatialAntideriv f` has derivative `f x`
at every `x : ℝ`. -/
theorem hasDerivAt_spatialAntideriv {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (x : ℝ) :
    HasDerivAt (spatialAntideriv f) (f x) x := by
  have hdiff := (intervalIntegral.integral_hasDerivAt_right
    (hf_cont.intervalIntegrable (x - 1) x)
    (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt).const_add
    (∫ t in Iic (x - 1), f t)
  refine hdiff.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds
    (a := x - 1) (b := x + 1) (by linarith) (by linarith)) fun y _ ↦ ?_)
  dsimp only
  rw [spatialAntideriv_def, ← intervalIntegral.integral_Iic_sub_Iic hf_int.integrableOn
    hf_int.integrableOn, add_sub_cancel]

/-- Pointwise derivative `deriv (spatialAntideriv f) x = f x` for continuous integrable `f`. -/
theorem deriv_spatialAntideriv {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (x : ℝ) :
    deriv (spatialAntideriv f) x = f x :=
  (hasDerivAt_spatialAntideriv hf_cont hf_int x).deriv

/-- For a test function `f`, `spatialAntideriv f` is smooth (`C^∞(ℝ)`). -/
theorem contDiff_spatialAntideriv {f : ℝ → ℝ} (hf : IsTestFunction f) :
    ContDiff ℝ ∞ (spatialAntideriv f) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_spatialAntideriv hf.1.continuous hf.integrable x).differentiableAt,
    ?_⟩
  rw [show deriv (spatialAntideriv f) = f from funext (deriv_spatialAntideriv hf.1.continuous
    hf.integrable)]
  exact hf.1

/-- Fundamental theorem of calculus for `spatialAntideriv (deriv f)` on compactly supported `C¹`
functions. -/
theorem spatialAntideriv_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) :
    spatialAntideriv (deriv f) = f :=
  funext fun x ↦ hsupp.integral_Iic_deriv_eq hf x

end Papers.arxiv_2309_05986
