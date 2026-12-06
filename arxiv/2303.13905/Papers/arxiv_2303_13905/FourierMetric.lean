module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Ott, "A note on the
   renormalization group approach to the Central Limit Theorem", arXiv:2303.13905,
   https://arxiv.org/abs/2303.13905. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sequences
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Fourier-Based Metrics on Centered Unit-Variance Probability Measures

Formalization of the framework, Lemma 1.1 / Appendix A, and the Section 2 metric structure of
`d_2` on `Q_2` from
Sébastien Ott, *"A note on the renormalization group approach to the Central Limit Theorem"*
(`arXiv:2303.13905`).

## Main declarations

* `Papers.arxiv_2303_13905.QSpace`: centered, unit-variance probability measures on `ℝ` with
  finite `r`-th absolute moment.
* `Papers.arxiv_2303_13905.stdGaussian`, `Papers.arxiv_2303_13905.stdGaussianQ`: the
  standard normal distribution `𝒩(0, 1)` as a `ProbabilityMeasure ℝ` and in `QSpace r`.
* `Papers.arxiv_2303_13905.fourierEDist`, `Papers.arxiv_2303_13905.fourierDist`: the
  Fourier-based extended distance and real-valued distance `d_r(ν, μ)`.
* `Papers.arxiv_2303_13905.fourierEDist_three_lt_top`,
  `Papers.arxiv_2303_13905.fourierDist_three_nonneg`,
  `Papers.arxiv_2303_13905.fourierDist_three_comm`,
  `Papers.arxiv_2303_13905.fourierDist_three_triangle`,
  `Papers.arxiv_2303_13905.fourierDist_three_eq_zero_iff`,
  `Papers.arxiv_2303_13905.tendsto_of_tendsto_fourierDist_three`: Lemma 1.1 and Appendix A.
* `Papers.arxiv_2303_13905.instMetricSpaceQSpaceTwo`: `MetricSpace (QSpace 2)` induced by
  `d_2` and agreeing definitionally with the weak convergence topology on `QSpace 2`.

## Source correspondence

* Section 1.1 (Lemma 1.1, Appendix A):
  `QSpace`, `stdGaussian`, `stdGaussianQ`, `fourierEDist`, `fourierDist`,
  `fourierEDist_three_lt_top`, `fourierDist_three_eq_zero_iff`,
  `fourierDist_three_triangle`, `tendsto_of_tendsto_fourierDist_three`.
* Section 2 (`Q_2` and `d_2`): `fourierDist_two_le_two`,
  `tendsto_iff_tendsto_fourierDist_two`, `instMetricSpaceQSpaceTwo`.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal NNReal Topology

namespace Papers.arxiv_2303_13905

/-! ### 1. Spaces `QSpace r` and Standard Gaussian -/

/-- The space `Q_r` of centered, unit-variance probability measures on `ℝ` with finite `r`-th
absolute moment: `∫ |x|^r dν < ∞`, `∫ x dν = 0`, and `∫ x^2 dν = 1`. -/
@[ext]
structure QSpace (r : ℝ) : Type where
  /-- Underlying probability measure on `ℝ`. -/
  toProb : ProbabilityMeasure ℝ
  /-- Finite `r`-th absolute moment. -/
  integrable_abs_rpow : Integrable (fun x : ℝ ↦ |x| ^ r) (toProb : Measure ℝ)
  /-- Zero mean. -/
  integral_id : ∫ x : ℝ, x ∂(toProb : Measure ℝ) = 0
  /-- Unit second moment. -/
  integral_sq : ∫ x : ℝ, x ^ 2 ∂(toProb : Measure ℝ) = 1

/-- Coercion from `QSpace r` to its underlying `ProbabilityMeasure ℝ`. -/
instance (r : ℝ) : CoeOut (QSpace r) (ProbabilityMeasure ℝ) := ⟨QSpace.toProb⟩

/-- Weak convergence topology on `QSpace r`, induced from `ProbabilityMeasure ℝ`. -/
noncomputable instance (r : ℝ) : TopologicalSpace (QSpace r) :=
  TopologicalSpace.induced QSpace.toProb inferInstance

/-- Unfolding the topology on `QSpace r` as induced from weak convergence on
`ProbabilityMeasure ℝ`. -/
theorem isInducing_toProb (r : ℝ) :
    Topology.IsInducing (QSpace.toProb : QSpace r → ProbabilityMeasure ℝ) :=
  ⟨rfl⟩

/-- `QSpace.toProb` is injective. -/
theorem toProb_injective (r : ℝ) :
    Function.Injective (QSpace.toProb : QSpace r → ProbabilityMeasure ℝ) :=
  fun _ _ h ↦ QSpace.ext h

/-- `QSpace.toProb` is a topological embedding. -/
theorem isEmbedding_toProb (r : ℝ) :
    Topology.IsEmbedding (QSpace.toProb : QSpace r → ProbabilityMeasure ℝ) :=
  ⟨isInducing_toProb r, toProb_injective r⟩

/-- Hausdorff separation on `QSpace r` inherited from `ProbabilityMeasure ℝ`. -/
noncomputable instance (r : ℝ) : T2Space (QSpace r) :=
  (isEmbedding_toProb r).t2Space

/-- First-countability of `QSpace r` inherited from `ProbabilityMeasure ℝ`. -/
noncomputable instance (r : ℝ) : FirstCountableTopology (QSpace r) :=
  (isInducing_toProb r).firstCountableTopology

/-- Weak convergence in `QSpace r` is equivalent to weak convergence of underlying probability
measures. -/
@[simp, grind =]
theorem tendsto_iff_toProb {r : ℝ} {ι : Type*} {l : Filter ι} {νs : ι → QSpace r}
    {ν : QSpace r} :
    Tendsto νs l (𝓝 ν) ↔ Tendsto (fun i ↦ (νs i).toProb) l (𝓝 ν.toProb) :=
  (isInducing_toProb r).tendsto_nhds_iff

/-- Every `ν : QSpace r` has `x ↦ x ^ 2` integrable. -/
theorem QSpace.integrable_sq {r : ℝ} (ν : QSpace r) :
    Integrable (fun x : ℝ ↦ x ^ 2) (ν.toProb : Measure ℝ) :=
  .of_integral_ne_zero (by rw [ν.integral_sq]; exact one_ne_zero)

/-- Every `ν : QSpace r` has `x ↦ x` integrable. -/
theorem QSpace.integrable_id {r : ℝ} (ν : QSpace r) :
    Integrable (fun x : ℝ ↦ x) (ν.toProb : Measure ℝ) := by
  refine ((integrable_const (1 : ℝ)).add ν.integrable_sq).mono' (by fun_prop)
    (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [abs_nonneg x, sq_abs x]

/-- Every `ν : QSpace r` with `r = 3` has `x ↦ |x| ^ 3` integrable. -/
theorem QSpace.integrable_abs_pow_three (ν : QSpace 3) :
    Integrable (fun x : ℝ ↦ |x| ^ 3) (ν.toProb : Measure ℝ) := by
  simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using ν.integrable_abs_rpow

/-- Coercion from `QSpace 3` to `QSpace 2`. -/
def QSpace.toTwo (ν : QSpace 3) : QSpace 2 where
  toProb := ν.toProb
  integrable_abs_rpow := by
    simpa only [Real.rpow_two, sq_abs] using ν.integrable_sq
  integral_id := ν.integral_id
  integral_sq := ν.integral_sq

@[simp]
theorem QSpace.toProb_toTwo (ν : QSpace 3) : ν.toTwo.toProb = ν.toProb := by
  rw [QSpace.toTwo]

/-- The standard normal distribution `𝒩(0, 1)` as a `ProbabilityMeasure ℝ`. -/
noncomputable def stdGaussian : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 1, inferInstance⟩

/-- Unfolding `stdGaussian` to `gaussianReal 0 1`. -/
theorem stdGaussian_def : (stdGaussian : Measure ℝ) = gaussianReal 0 1 := by
  rw [stdGaussian]; rfl

/-- The characteristic function of the standard normal distribution `𝒩(0, 1)`. -/
@[simp]
theorem charFun_stdGaussian (ξ : ℝ) :
    charFun (stdGaussian : Measure ℝ) ξ = Complex.exp (-(ξ ^ 2 : ℂ) / 2) := by
  rw [stdGaussian_def, charFun_gaussianReal]
  simp [neg_div]

/-- The standard normal distribution belongs to `QSpace r` for every `0 ≤ r`. -/
noncomputable def stdGaussianQ (r : ℝ) (hr : 0 ≤ r) : QSpace r where
  toProb := stdGaussian
  integrable_abs_rpow := by
    have hmem : MemLp id (ENNReal.ofReal r).toNNReal (gaussianReal 0 1) :=
      memLp_id_gaussianReal _
    rcases eq_or_lt_of_le hr with rfl | hrpos
    · simp
    · have hne : ((ENNReal.ofReal r).toNNReal : ℝ≥0∞) ≠ 0 := by
        simp [hrpos]
      have htop : ((ENNReal.ofReal r).toNNReal : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
      have hint := hmem.integrable_norm_rpow hne htop
      simpa [stdGaussian_def, Real.norm_eq_abs, ENNReal.toReal_ofReal hr] using hint
  integral_id := by
    rw [stdGaussian_def]
    exact integral_id_gaussianReal
  integral_sq := by
    rw [stdGaussian_def]
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1

@[simp]
theorem stdGaussianQ_toProb (r : ℝ) (hr : 0 ≤ r) :
    (stdGaussianQ r hr).toProb = stdGaussian := by
  rw [stdGaussianQ]

/-! ### 2. Fourier-Based Extended Distance and Distance -/

/-- The Fourier-based extended distance `d_r(μ, ν) = sup_{ξ ≠ 0} |φ_μ(ξ) - φ_ν(ξ)| / |ξ|^r`
taking values in `ℝ≥0∞`. -/
noncomputable def fourierEDist (r : ℝ) (μ ν : Measure ℝ) : ℝ≥0∞ :=
  ⨆ ξ : {ξ : ℝ // ξ ≠ 0}, ENNReal.ofReal (‖charFun μ ξ.1 - charFun ν ξ.1‖ / |ξ.1| ^ r)

/-- Unfolding equation for `fourierEDist`. -/
theorem fourierEDist_def (r : ℝ) (μ ν : Measure ℝ) :
    fourierEDist r μ ν =
      ⨆ ξ : {ξ : ℝ // ξ ≠ 0}, ENNReal.ofReal (‖charFun μ ξ.1 - charFun ν ξ.1‖ / |ξ.1| ^ r) := by
  rw [fourierEDist]

/-- The real-valued Fourier-based distance `d_r(μ, ν)`. -/
noncomputable def fourierDist (r : ℝ) (μ ν : Measure ℝ) : ℝ :=
  (fourierEDist r μ ν).toReal

/-- Unfolding equation for `fourierDist`. -/
theorem fourierDist_def (r : ℝ) (μ ν : Measure ℝ) :
    fourierDist r μ ν = (fourierEDist r μ ν).toReal := by
  rw [fourierDist]

@[simp]
theorem fourierEDist_self (r : ℝ) (μ : Measure ℝ) : fourierEDist r μ μ = 0 := by
  simp [fourierEDist_def]

@[simp]
theorem fourierDist_self (r : ℝ) (μ : Measure ℝ) : fourierDist r μ μ = 0 := by
  simp [fourierDist_def]

/-- Nonnegativity of `fourierDist`. -/
theorem fourierDist_nonneg (r : ℝ) (μ ν : Measure ℝ) : 0 ≤ fourierDist r μ ν :=
  ENNReal.toReal_nonneg

/-- Symmetry of `fourierEDist`. -/
theorem fourierEDist_comm (r : ℝ) (μ ν : Measure ℝ) :
    fourierEDist r μ ν = fourierEDist r ν μ := by
  simp only [fourierEDist_def, norm_sub_rev]

/-- Symmetry of `fourierDist`. -/
theorem fourierDist_comm (r : ℝ) (μ ν : Measure ℝ) :
    fourierDist r μ ν = fourierDist r ν μ := by
  rw [fourierDist_def, fourierEDist_comm, fourierDist_def]

/-- Triangle inequality for `fourierEDist`. -/
theorem fourierEDist_triangle (r : ℝ) (μ ν ρ : Measure ℝ) :
    fourierEDist r μ ρ ≤ fourierEDist r μ ν + fourierEDist r ν ρ := by
  rw [fourierEDist_def]
  refine iSup_le fun ξ ↦ ?_
  have htri : ‖charFun μ ξ.1 - charFun ρ ξ.1‖ / |ξ.1| ^ r ≤
      ‖charFun μ ξ.1 - charFun ν ξ.1‖ / |ξ.1| ^ r +
      ‖charFun ν ξ.1 - charFun ρ ξ.1‖ / |ξ.1| ^ r := by
    rw [← add_div]
    gcongr
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  calc ENNReal.ofReal (‖charFun μ ξ.1 - charFun ρ ξ.1‖ / |ξ.1| ^ r)
      ≤ ENNReal.ofReal (‖charFun μ ξ.1 - charFun ν ξ.1‖ / |ξ.1| ^ r +
          ‖charFun ν ξ.1 - charFun ρ ξ.1‖ / |ξ.1| ^ r) := ENNReal.ofReal_le_ofReal htri
    _ ≤ ENNReal.ofReal (‖charFun μ ξ.1 - charFun ν ξ.1‖ / |ξ.1| ^ r) +
          ENNReal.ofReal (‖charFun ν ξ.1 - charFun ρ ξ.1‖ / |ξ.1| ^ r) := ENNReal.ofReal_add_le
    _ ≤ fourierEDist r μ ν + fourierEDist r ν ρ :=
          add_le_add (le_iSup (fun η : {x : ℝ // x ≠ 0} ↦
            ENNReal.ofReal (‖charFun μ η.1 - charFun ν η.1‖ / |η.1| ^ r)) ξ)
            (le_iSup (fun η : {x : ℝ // x ≠ 0} ↦
              ENNReal.ofReal (‖charFun ν η.1 - charFun ρ η.1‖ / |η.1| ^ r)) ξ)

/-- Upper bound on `fourierEDist` from a uniform pointwise frequency bound. -/
theorem fourierEDist_le_of_forall {r : ℝ} {μ ν : Measure ℝ} {C : ℝ}
    (h : ∀ ξ : ℝ, ξ ≠ 0 → ‖charFun μ ξ - charFun ν ξ‖ / |ξ| ^ r ≤ C) :
    fourierEDist r μ ν ≤ ENNReal.ofReal C := by
  rw [fourierEDist_def]
  exact iSup_le fun ξ ↦ ENNReal.ofReal_le_ofReal (h ξ.1 ξ.2)

/-- Upper bound on `fourierDist` from a uniform nonnegative pointwise frequency bound. -/
theorem fourierDist_le_of_forall {r : ℝ} {μ ν : Measure ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ξ : ℝ, ξ ≠ 0 → ‖charFun μ ξ - charFun ν ξ‖ / |ξ| ^ r ≤ C) :
    fourierDist r μ ν ≤ C := by
  rw [fourierDist_def]
  exact ENNReal.toReal_le_of_le_ofReal hC (fourierEDist_le_of_forall h)

/-- Pointwise characteristic function difference bound in terms of `fourierDist`. -/
theorem norm_charFun_sub_le_fourierDist {r : ℝ} {μ ν : Measure ℝ}
    (hfin : fourierEDist r μ ν ≠ ⊤) (ξ : ℝ) (hξ : ξ ≠ 0) :
    ‖charFun μ ξ - charFun ν ξ‖ ≤ |ξ| ^ r * fourierDist r μ ν := by
  have hle : ENNReal.ofReal (‖charFun μ ξ - charFun ν ξ‖ / |ξ| ^ r) ≤ fourierEDist r μ ν :=
    le_iSup (fun η : {x : ℝ // x ≠ 0} ↦
      ENNReal.ofReal (‖charFun μ η.1 - charFun ν η.1‖ / |η.1| ^ r)) ⟨ξ, hξ⟩
  have hle' : ‖charFun μ ξ - charFun ν ξ‖ / |ξ| ^ r ≤ fourierDist r μ ν := by
    rw [fourierDist_def]
    exact ENNReal.ofReal_le_iff_le_toReal hfin |>.mp hle
  have hpos : 0 < |ξ| ^ r := Real.rpow_pos_of_pos (abs_pos.mpr hξ) r
  rwa [div_le_iff₀' hpos] at hle'

/-- Triangle inequality for `fourierDist` when the constituent extended distances are finite. -/
theorem fourierDist_triangle {r : ℝ} {μ ν ρ : Measure ℝ}
    (hμν : fourierEDist r μ ν ≠ ⊤) (hνρ : fourierEDist r ν ρ ≠ ⊤) :
    fourierDist r μ ρ ≤ fourierDist r μ ν + fourierDist r ν ρ := by
  rw [fourierDist_def, fourierDist_def, fourierDist_def, ← ENNReal.toReal_add hμν hνρ]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hμν, hνρ⟩) (fourierEDist_triangle r μ ν ρ)

/-- Separation of probability measures with finite `fourierEDist` by `fourierDist`. -/
theorem fourierDist_eq_zero_iff_measure {r : ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : fourierEDist r μ ν ≠ ⊤) :
    fourierDist r μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ Measure.ext_of_charFun (funext fun ξ ↦ ?_), fun h ↦ by subst h; simp⟩
  by_cases hξ : ξ = 0
  · subst hξ
    simp
  · have hnorm := norm_charFun_sub_le_fourierDist hfin ξ hξ
    rw [h, mul_zero] at hnorm
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

/-! ### 3. Lemma 1.1 & Appendix A: Finiteness, Metric Structure, and Weak Convergence for `d_3` -/

/-- For any `ν : QSpace 3`, the quadratic characteristic Taylor polynomial equals
`1 - ξ ^ 2 / 2`. -/
private lemma charFunTaylorPoly_two_qSpaceThree (ν : QSpace 3) (ξ : ℝ) :
    charFunTaylorPoly (ν.toProb : Measure ℝ) 2 ξ = 1 - (ξ : ℂ) ^ 2 / 2 := by
  rw [charFunTaylorPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, integral_const,
    probReal_univ, smul_eq_mul, Complex.ofReal_one, pow_one, Nat.factorial_one, ν.integral_id,
    Complex.ofReal_zero, mul_zero, add_zero, Nat.factorial_two, Nat.cast_ofNat, ν.integral_sq]
  rw [mul_pow, Complex.I_sq]
  ring

private lemma fourierEDist_three_le_ofReal (ν μ : QSpace 3) :
    fourierEDist 3 (ν.toProb : Measure ℝ) (μ.toProb : Measure ℝ) ≤
      ENNReal.ofReal (((∫ x : ℝ, |x| ^ 3 ∂(ν.toProb : Measure ℝ)) +
        (∫ x : ℝ, |x| ^ 3 ∂(μ.toProb : Measure ℝ))) / 6) := by
  refine fourierEDist_le_of_forall fun ξ hξ ↦ ?_
  have hν := norm_charFun_sub_charFunTaylorPoly_le (n := 2) ν.integrable_abs_pow_three ξ
  have hμ := norm_charFun_sub_charFunTaylorPoly_le (n := 2) μ.integrable_abs_pow_three ξ
  rw [charFunTaylorPoly_two_qSpaceThree] at hν hμ
  have hpos : 0 < |ξ| ^ (3 : ℝ) := Real.rpow_pos_of_pos (abs_pos.mpr hξ) 3
  rw [div_le_iff₀ hpos, show |ξ| ^ (3 : ℝ) = |ξ| ^ (3 : ℕ) from Real.rpow_natCast |ξ| 3]
  calc ‖charFun (ν.toProb : Measure ℝ) ξ - charFun (μ.toProb : Measure ℝ) ξ‖
      = ‖(charFun (ν.toProb : Measure ℝ) ξ - (1 - (ξ : ℂ) ^ 2 / 2)) -
          (charFun (μ.toProb : Measure ℝ) ξ - (1 - (ξ : ℂ) ^ 2 / 2))‖ := by ring_nf
    _ ≤ ‖charFun (ν.toProb : Measure ℝ) ξ - (1 - (ξ : ℂ) ^ 2 / 2)‖ +
          ‖charFun (μ.toProb : Measure ℝ) ξ - (1 - (ξ : ℂ) ^ 2 / 2)‖ := norm_sub_le _ _
    _ ≤ |ξ| ^ 3 / 6 * (∫ x : ℝ, |x| ^ 3 ∂(ν.toProb : Measure ℝ)) +
          |ξ| ^ 3 / 6 * (∫ x : ℝ, |x| ^ 3 ∂(μ.toProb : Measure ℝ)) := by
        simpa [Nat.factorial] using add_le_add hν hμ
    _ = ((∫ x : ℝ, |x| ^ 3 ∂(ν.toProb : Measure ℝ)) +
          (∫ x : ℝ, |x| ^ 3 ∂(μ.toProb : Measure ℝ))) / 6 * |ξ| ^ 3 := by ring

/-- **Finiteness bound for `d_3` on `QSpace 3`**:
`d_3(ν, μ) ≤ (∫ |x|^3 dν + ∫ |x|^3 dμ) / 6`. -/
theorem fourierDist_three_le (ν μ : QSpace 3) :
    fourierDist 3 (ν.toProb : Measure ℝ) (μ.toProb : Measure ℝ) ≤
      ((∫ x : ℝ, |x| ^ 3 ∂(ν.toProb : Measure ℝ)) +
        (∫ x : ℝ, |x| ^ 3 ∂(μ.toProb : Measure ℝ))) / 6 := by
  have hν_nonneg : 0 ≤ ∫ x : ℝ, |x| ^ 3 ∂(ν.toProb : Measure ℝ) :=
    integral_nonneg fun x ↦ pow_nonneg (abs_nonneg x) 3
  have hμ_nonneg : 0 ≤ ∫ x : ℝ, |x| ^ 3 ∂(μ.toProb : Measure ℝ) :=
    integral_nonneg fun x ↦ pow_nonneg (abs_nonneg x) 3
  have hC : 0 ≤ ((∫ x : ℝ, |x| ^ 3 ∂(ν.toProb : Measure ℝ)) +
      (∫ x : ℝ, |x| ^ 3 ∂(μ.toProb : Measure ℝ))) / 6 := by positivity
  rw [fourierDist_def]
  exact ENNReal.toReal_le_of_le_ofReal hC (fourierEDist_three_le_ofReal ν μ)

/-- Finiteness of `d_3` on `QSpace 3`. -/
theorem fourierEDist_three_lt_top (ν μ : QSpace 3) :
    fourierEDist 3 (ν.toProb : Measure ℝ) (μ.toProb : Measure ℝ) < ⊤ :=
  (fourierEDist_three_le_ofReal ν μ).trans_lt ENNReal.ofReal_lt_top

/-- Extended `d_3` distance on `QSpace 3` is not `⊤`. -/
theorem fourierEDist_three_ne_top (ν μ : QSpace 3) :
    fourierEDist 3 (ν.toProb : Measure ℝ) (μ.toProb : Measure ℝ) ≠ ⊤ :=
  (fourierEDist_three_lt_top ν μ).ne

/-- Nonnegativity of `d_3` on `QSpace 3`: `0 ≤ d_3(ν, μ)`. -/
theorem fourierDist_three_nonneg (ν μ : QSpace 3) :
    0 ≤ fourierDist 3 (ν.toProb : Measure ℝ) (μ.toProb : Measure ℝ) :=
  fourierDist_nonneg 3 _ _

/-- Symmetry of `d_3` on `QSpace 3`: `d_3(ν, μ) = d_3(μ, ν)`. -/
theorem fourierDist_three_comm (ν μ : QSpace 3) :
    fourierDist 3 (ν.toProb : Measure ℝ) (μ.toProb : Measure ℝ) =
      fourierDist 3 (μ.toProb : Measure ℝ) (ν.toProb : Measure ℝ) :=
  fourierDist_comm 3 _ _

/-- Triangle inequality for `d_3` on `QSpace 3`: `d_3(ν, ρ) ≤ d_3(ν, μ) + d_3(μ, ρ)`. -/
theorem fourierDist_three_triangle (ν μ ρ : QSpace 3) :
    fourierDist 3 (ν.toProb : Measure ℝ) (ρ.toProb : Measure ℝ) ≤
      fourierDist 3 (ν.toProb : Measure ℝ) (μ.toProb : Measure ℝ) +
      fourierDist 3 (μ.toProb : Measure ℝ) (ρ.toProb : Measure ℝ) :=
  fourierDist_triangle (fourierEDist_three_ne_top ν μ) (fourierEDist_three_ne_top μ ρ)

/-- Point separation of `d_3` on `QSpace 3`: `d_3(ν, μ) = 0 ↔ ν = μ`. -/
theorem fourierDist_three_eq_zero_iff (ν μ : QSpace 3) :
    fourierDist 3 (ν.toProb : Measure ℝ) (μ.toProb : Measure ℝ) = 0 ↔ ν = μ := by
  rw [fourierDist_eq_zero_iff_measure (fourierEDist_three_ne_top ν μ)]
  exact ⟨fun h ↦ QSpace.ext (ProbabilityMeasure.toMeasure_injective h),
    fun h ↦ congrArg (fun x : QSpace 3 ↦ (x.toProb : Measure ℝ)) h⟩

/-- Convergence in `d_3` along any filter implies weak convergence in `QSpace 3`. -/
theorem tendsto_of_tendsto_fourierDist_three {ι : Type*} {l : Filter ι}
    {νs : ι → QSpace 3} {ν : QSpace 3}
    (h : Tendsto (fun i ↦ fourierDist 3 (νs i).toProb (ν.toProb : Measure ℝ)) l (𝓝 0)) :
    Tendsto νs l (𝓝 ν) := by
  rw [tendsto_iff_toProb, tendsto_nhds]
  intro U hUopen hνU
  by_contra hnot
  change ¬ (∀ᶠ i in l, (νs i).toProb ∈ U) at hnot
  have hfreq : ∃ᶠ i in l, (νs i).toProb ∉ U := by
    rwa [Filter.not_eventually] at hnot
  have hseq : ∀ n : ℕ, ∃ i : ι,
      (νs i).toProb ∉ U ∧
      fourierDist 3 (νs i).toProb (ν.toProb : Measure ℝ) < 1 / ((n : ℝ) + 1) := by
    intro n
    have hev : ∀ᶠ i in l,
        fourierDist 3 (νs i).toProb (ν.toProb : Measure ℝ) < 1 / ((n : ℝ) + 1) :=
      h.eventually (Iio_mem_nhds (by positivity))
    exact (hfreq.and_eventually hev).exists
  choose idx hidx_not hidx_dist using hseq
  have hchar : ∀ ξ : ℝ,
      Tendsto (fun n ↦ charFun ((νs (idx n)).toProb : Measure ℝ) ξ) atTop
        (𝓝 (charFun (ν.toProb : Measure ℝ) ξ)) := by
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      simp
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 : Tendsto (fun n : ℕ ↦ |ξ| ^ (3 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := |ξ| ^ (3 : ℝ))).mul
          tendsto_one_div_add_atTop_nhds_zero_nat
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h0
      have hle := norm_charFun_sub_le_fourierDist
        (fourierEDist_three_ne_top (νs (idx n)) ν) ξ hξ
      exact hle.trans (mul_le_mul_of_nonneg_left (hidx_dist n).le (by positivity))
  have hweak : Tendsto (fun n ↦ (νs (idx n)).toProb) atTop (𝓝 ν.toProb) :=
    ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr hchar
  have hevU : ∀ᶠ n in atTop, (νs (idx n)).toProb ∈ U := hweak.eventually (hUopen.mem_nhds hνU)
  obtain ⟨n, hn⟩ := hevU.exists
  exact hidx_not n hn

/-! ### 4. Section 2: `d_2` on `QSpace 2` and Metrization of Weak Convergence -/

/-- Pointwise quadratic exponential Taylor bound:
`‖exp (I * u) - (1 + I * u - u ^ 2 / 2)‖ ≤ u ^ 2`. -/
private lemma norm_exp_I_mul_sub_quad_le (u : ℝ) :
    ‖Complex.exp (Complex.I * u) - (1 + Complex.I * u - (u : ℂ) ^ 2 / 2)‖ ≤ u ^ 2 := by
  have h1 := norm_exp_I_mul_sub_sum_range_le 1 u
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at h1
  calc ‖Complex.exp (Complex.I * u) - (1 + Complex.I * u - (u : ℂ) ^ 2 / 2)‖
      = ‖(Complex.exp (Complex.I * u) - (1 + Complex.I * u)) + (u : ℂ) ^ 2 / 2‖ := by ring_nf
    _ ≤ ‖Complex.exp (Complex.I * u) - (1 + Complex.I * u)‖ + ‖(u : ℂ) ^ 2 / 2‖ :=
        norm_add_le _ _
    _ ≤ |u| ^ 2 / 2 + u ^ 2 / 2 := by
        refine add_le_add (by simpa [Nat.factorial] using h1) ?_
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat, sq_abs]
    _ = u ^ 2 := by rw [sq_abs]; ring

private lemma charFun_sub_quad_eq_integral (ν : QSpace 2) (ξ : ℝ) :
    charFun (ν.toProb : Measure ℝ) ξ - (1 - (ξ : ℂ) ^ 2 / 2) =
      ∫ x : ℝ, (Complex.exp (Complex.I * ((ξ * x : ℝ) : ℂ)) -
        (1 + Complex.I * ((ξ * x : ℝ) : ℂ) - ((ξ * x : ℝ) : ℂ) ^ 2 / 2))
        ∂(ν.toProb : Measure ℝ) := by
  have hexp : Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * ((ξ * x : ℝ) : ℂ)))
      (ν.toProb : Measure ℝ) :=
    Integrable.of_bound (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by
        rw [show Complex.I * ((ξ * x : ℝ) : ℂ) = ((ξ * x : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I])
  have hx1 : Integrable (fun x : ℝ ↦ Complex.I * ((ξ * x : ℝ) : ℂ)) (ν.toProb : Measure ℝ) :=
    (ν.integrable_id.ofReal.const_mul (Complex.I * ξ)).congr
      (ae_of_all _ fun x ↦ by change (Complex.I * ↑ξ) * ↑x = Complex.I * ↑(ξ * x); simp; ring)
  have hx2 : Integrable (fun x : ℝ ↦ ((ξ * x : ℝ) : ℂ) ^ 2 / 2) (ν.toProb : Measure ℝ) :=
    (ν.integrable_sq.ofReal.const_mul ((ξ : ℂ) ^ 2 / 2)).congr
      (ae_of_all _ fun x ↦ by
        change ((ξ : ℂ) ^ 2 / 2) * ↑(x ^ 2) = ↑(ξ * x) ^ 2 / 2; simp; ring)
  have hquad : Integrable (fun x : ℝ ↦ 1 + Complex.I * ((ξ * x : ℝ) : ℂ) -
      ((ξ * x : ℝ) : ℂ) ^ 2 / 2) (ν.toProb : Measure ℝ) :=
    ((integrable_const _).add hx1).sub hx2
  rw [integral_sub hexp hquad, charFun_apply_real]
  have hfirst : (∫ x : ℝ, Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) ∂(ν.toProb : Measure ℝ)) =
      ∫ x : ℝ, Complex.exp (Complex.I * ((ξ * x : ℝ) : ℂ)) ∂(ν.toProb : Measure ℝ) :=
    integral_congr_ae (ae_of_all _ fun x ↦ congrArg Complex.exp (by push_cast; ring))
  have hsecond : ∫ x : ℝ, (1 + Complex.I * ((ξ * x : ℝ) : ℂ) -
      ((ξ * x : ℝ) : ℂ) ^ 2 / 2) ∂(ν.toProb : Measure ℝ) = 1 - (ξ : ℂ) ^ 2 / 2 := by
    have hint_sub := integral_sub
      (f := fun x : ℝ ↦ (1 : ℂ) + Complex.I * ((ξ * x : ℝ) : ℂ))
      (g := fun x : ℝ ↦ ((ξ * x : ℝ) : ℂ) ^ 2 / 2)
      ((integrable_const _).add hx1) hx2
    have hadd : ∫ x : ℝ, ((1 : ℂ) + Complex.I * ((ξ * x : ℝ) : ℂ)) ∂(ν.toProb : Measure ℝ) = 1 := by
      have hint_add := integral_add (f := fun _ : ℝ ↦ (1 : ℂ))
        (g := fun x : ℝ ↦ Complex.I * ((ξ * x : ℝ) : ℂ)) (integrable_const _) hx1
      rw [hint_add, integral_const, probReal_univ, one_smul]
      have hint1 : ∫ x : ℝ, Complex.I * ((ξ * x : ℝ) : ℂ) ∂(ν.toProb : Measure ℝ) = 0 := by
        calc ∫ x : ℝ, Complex.I * ((ξ * x : ℝ) : ℂ) ∂(ν.toProb : Measure ℝ)
            = (Complex.I * ξ) * ∫ x : ℝ, (x : ℂ) ∂(ν.toProb : Measure ℝ) := by
              rw [← integral_const_mul]
              exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [Complex.ofReal_mul]; ring)
          _ = 0 := by rw [integral_complex_ofReal, ν.integral_id, Complex.ofReal_zero, mul_zero]
      rw [hint1, add_zero]
    have hint2 : ∫ x : ℝ, ((ξ * x : ℝ) : ℂ) ^ 2 / 2 ∂(ν.toProb : Measure ℝ) =
        (ξ : ℂ) ^ 2 / 2 := by
      calc ∫ x : ℝ, ((ξ * x : ℝ) : ℂ) ^ 2 / 2 ∂(ν.toProb : Measure ℝ)
          = ((ξ : ℂ) ^ 2 / 2) * ∫ x : ℝ, ((x ^ 2 : ℝ) : ℂ) ∂(ν.toProb : Measure ℝ) := by
            rw [← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun x ↦ by
              simp only [Complex.ofReal_mul, Complex.ofReal_pow]; ring)
        _ = (ξ : ℂ) ^ 2 / 2 := by
            rw [integral_complex_ofReal, ν.integral_sq, Complex.ofReal_one, mul_one]
    rw [hint_sub, hadd, hint2]
  rw [hfirst, hsecond]

/-- For any `ν : QSpace 2` and `ξ : ℝ`, `‖charFun ν ξ - (1 - ξ ^ 2 / 2)‖ ≤ ξ ^ 2`. -/
private lemma norm_charFun_sub_quad_le_sq (ν : QSpace 2) (ξ : ℝ) :
    ‖charFun (ν.toProb : Measure ℝ) ξ - (1 - (ξ : ℂ) ^ 2 / 2)‖ ≤ ξ ^ 2 := by
  rw [charFun_sub_quad_eq_integral]
  have hbd := norm_integral_le_of_norm_le (ν.integrable_sq.const_mul (ξ ^ 2))
    (ae_of_all _ fun x ↦ (norm_exp_I_mul_sub_quad_le (ξ * x)).trans_eq (by ring))
  refine hbd.trans_eq ?_
  rw [integral_const_mul, ν.integral_sq, mul_one]

private lemma fourierEDist_two_le_ofReal_two (ν μ : QSpace 2) :
    fourierEDist 2 (ν.toProb : Measure ℝ) (μ.toProb : Measure ℝ) ≤ ENNReal.ofReal 2 := by
  refine fourierEDist_le_of_forall fun ξ hξ ↦ ?_
  have hpos : 0 < |ξ| ^ (2 : ℝ) := Real.rpow_pos_of_pos (abs_pos.mpr hξ) 2
  rw [div_le_iff₀ hpos, show |ξ| ^ (2 : ℝ) = ξ ^ 2 by rw [Real.rpow_two, sq_abs]]
  calc ‖charFun (ν.toProb : Measure ℝ) ξ - charFun (μ.toProb : Measure ℝ) ξ‖
      = ‖(charFun (ν.toProb : Measure ℝ) ξ - (1 - (ξ : ℂ) ^ 2 / 2)) -
          (charFun (μ.toProb : Measure ℝ) ξ - (1 - (ξ : ℂ) ^ 2 / 2))‖ := by ring_nf
    _ ≤ ‖charFun (ν.toProb : Measure ℝ) ξ - (1 - (ξ : ℂ) ^ 2 / 2)‖ +
          ‖charFun (μ.toProb : Measure ℝ) ξ - (1 - (ξ : ℂ) ^ 2 / 2)‖ := norm_sub_le _ _
    _ ≤ ξ ^ 2 + ξ ^ 2 := add_le_add (norm_charFun_sub_quad_le_sq ν ξ)
        (norm_charFun_sub_quad_le_sq μ ξ)
    _ = 2 * ξ ^ 2 := by ring

/-- `d_2(ν, μ) ≤ 2` for all `ν, μ ∈ QSpace 2`. -/
theorem fourierDist_two_le_two (ν μ : QSpace 2) :
    fourierDist 2 (ν.toProb : Measure ℝ) (μ.toProb : Measure ℝ) ≤ 2 := by
  rw [fourierDist_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_two (fourierEDist_two_le_ofReal_two ν μ)

/-- Finiteness of `d_2` on `QSpace 2`. -/
theorem fourierEDist_two_lt_top (ν μ : QSpace 2) :
    fourierEDist 2 (ν.toProb : Measure ℝ) (μ.toProb : Measure ℝ) < ⊤ :=
  (fourierEDist_two_le_ofReal_two ν μ).trans_lt ENNReal.ofReal_lt_top

/-- Extended `d_2` distance on `QSpace 2` is not `⊤`. -/
theorem fourierEDist_two_ne_top (ν μ : QSpace 2) :
    fourierEDist 2 (ν.toProb : Measure ℝ) (μ.toProb : Measure ℝ) ≠ ⊤ :=
  (fourierEDist_two_lt_top ν μ).ne

/-- Point separation of `d_2` on `QSpace 2`: `d_2(ν, μ) = 0 ↔ ν = μ`. -/
theorem fourierDist_two_eq_zero_iff (ν μ : QSpace 2) :
    fourierDist 2 (ν.toProb : Measure ℝ) (μ.toProb : Measure ℝ) = 0 ↔ ν = μ := by
  rw [fourierDist_eq_zero_iff_measure (fourierEDist_two_ne_top ν μ)]
  exact ⟨fun h ↦ QSpace.ext (ProbabilityMeasure.toMeasure_injective h),
    fun h ↦ congrArg (fun x : QSpace 2 ↦ (x.toProb : Measure ℝ)) h⟩

/-- Characteristic functions of measures in `QSpace 2` are `1`-Lipschitz. -/
private lemma norm_charFun_sub_charFun_le_abs (ν : QSpace 2) (ξ₁ ξ₂ : ℝ) :
    ‖charFun (ν.toProb : Measure ℝ) ξ₁ - charFun (ν.toProb : Measure ℝ) ξ₂‖ ≤ |ξ₁ - ξ₂| := by
  have hint1 : Integrable (fun x : ℝ ↦ Complex.exp ((ξ₁ : ℂ) * x * Complex.I))
      (ν.toProb : Measure ℝ) :=
    Integrable.of_bound (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by
        rw [show (ξ₁ : ℂ) * (x : ℂ) * Complex.I = ((ξ₁ * x : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I])
  have hint2 : Integrable (fun x : ℝ ↦ Complex.exp ((ξ₂ : ℂ) * x * Complex.I))
      (ν.toProb : Measure ℝ) :=
    Integrable.of_bound (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by
        rw [show (ξ₂ : ℂ) * (x : ℂ) * Complex.I = ((ξ₂ * x : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I])
  rw [charFun_apply_real, charFun_apply_real, ← integral_sub hint1 hint2]
  have hint_abs : Integrable (fun x : ℝ ↦ |ξ₁ - ξ₂| * |x|) (ν.toProb : Measure ℝ) :=
    ν.integrable_id.abs.const_mul _
  refine (norm_integral_le_of_norm_le hint_abs (ae_of_all _ fun x ↦ ?_)).trans ?_
  · have hdiff : ‖Complex.exp ((ξ₁ : ℂ) * x * Complex.I) -
        Complex.exp ((ξ₂ : ℂ) * x * Complex.I)‖ =
        ‖Complex.exp (Complex.I * ((ξ₁ - ξ₂) * x : ℝ)) - 1‖ := by
      rw [show Complex.exp ((ξ₁ : ℂ) * x * Complex.I) -
          Complex.exp ((ξ₂ : ℂ) * x * Complex.I) =
          Complex.exp ((ξ₂ : ℂ) * x * Complex.I) *
            (Complex.exp (Complex.I * ((ξ₁ - ξ₂) * x : ℝ)) - 1) by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2; push_cast; ring]
      rw [norm_mul, show (ξ₂ : ℂ) * x * Complex.I = ((ξ₂ * x : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hdiff]
    have h0 := norm_exp_I_mul_sub_sum_range_le 0 ((ξ₁ - ξ₂) * x)
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, zero_add, pow_one, Nat.factorial_one] at h0
    exact h0.trans_eq (abs_mul _ _)
  · rw [integral_const_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    have hbd : ∫ x : ℝ, |x| ∂(ν.toProb : Measure ℝ) ≤
        ∫ x : ℝ, ((1 : ℝ) / 2 + x ^ 2 / 2) ∂(ν.toProb : Measure ℝ) := by
      refine integral_mono ν.integrable_id.abs
        ((integrable_const _).add (ν.integrable_sq.div_const 2)) (fun x ↦ ?_)
      nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    refine hbd.trans_eq ?_
    rw [integral_add (integrable_const _) (ν.integrable_sq.div_const 2), integral_const,
      probReal_univ, one_smul, integral_div, ν.integral_sq]
    norm_num

/-- Small-frequency remainder estimate for `ν ∈ QSpace 2` with truncation level `R ≥ 1`. -/
theorem norm_charFun_sub_quad_div_sq_le (ν : QSpace 2) {R : ℝ} (hR : 1 ≤ R)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖charFun (ν.toProb : Measure ℝ) ξ - (1 - (ξ : ℂ) ^ 2 / 2)‖ / ξ ^ 2 ≤
      |ξ| * R / 6 + ∫ x in {x : ℝ | R ≤ x ^ 2}, x ^ 2 ∂(ν.toProb : Measure ℝ) := by
  have hξ2 : 0 < ξ ^ 2 := sq_pos_of_ne_zero hξ
  rw [div_le_iff₀ hξ2, charFun_sub_quad_eq_integral]
  let g : ℝ → ℝ := fun x ↦
    (|ξ| * R / 6) * (x ^ 2 * ξ ^ 2) +
      {x : ℝ | R ≤ x ^ 2}.indicator (fun y : ℝ ↦ y ^ 2 * ξ ^ 2) x
  have hg_int : Integrable g (ν.toProb : Measure ℝ) := by
    refine ((ν.integrable_sq.mul_const (ξ ^ 2)).const_mul _).add ?_
    rw [integrable_indicator_iff (measurableSet_le measurable_const (by fun_prop))]
    exact (ν.integrable_sq.mul_const (ξ ^ 2)).integrableOn
  refine (norm_integral_le_of_norm_le hg_int (ae_of_all _ fun x ↦ ?_)).trans_eq ?_
  · by_cases hx : R ≤ x ^ 2
    · simp only [g, mem_ofPred_eq, hx, indicator_of_mem]
      calc ‖Complex.exp (Complex.I * ((ξ * x : ℝ) : ℂ)) -
            (1 + Complex.I * ((ξ * x : ℝ) : ℂ) - ((ξ * x : ℝ) : ℂ) ^ 2 / 2)‖
          ≤ (ξ * x) ^ 2 := by
            simpa [Complex.ofReal_mul] using norm_exp_I_mul_sub_quad_le (ξ * x)
        _ = x ^ 2 * ξ ^ 2 := by ring
        _ ≤ |ξ| * R / 6 * (x ^ 2 * ξ ^ 2) + x ^ 2 * ξ ^ 2 :=
            le_add_of_nonneg_left (by positivity)
    · have h2 := norm_exp_I_mul_sub_sum_range_le 2 (ξ * x)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h2
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at h2
      have hsub : Complex.exp (Complex.I * ((ξ * x : ℝ) : ℂ)) -
          (1 + Complex.I * ((ξ * x : ℝ) : ℂ) - ((ξ * x : ℝ) : ℂ) ^ 2 / 2) =
          Complex.exp (Complex.I * ((ξ * x : ℝ) : ℂ)) -
            (1 + Complex.I * ((ξ * x : ℝ) : ℂ) +
              (Complex.I * ((ξ * x : ℝ) : ℂ)) ^ 2 / 2) := by
        rw [mul_pow, Complex.I_sq]; ring
      have hxlt : x ^ 2 < R := lt_of_not_ge hx
      have habsx : |x| ≤ R := by
        by_cases h1 : |x| ≤ 1
        · exact h1.trans hR
        · have hx1 : 1 < |x| := lt_of_not_ge h1
          have hsq : |x| ≤ x ^ 2 := by nlinarith [sq_abs x]
          exact hsq.trans hxlt.le
      simp only [g, mem_ofPred_eq, hx, not_false_eq_true, indicator_of_notMem, add_zero]
      rw [hsub]
      have h2' : ‖Complex.exp (Complex.I * ↑(ξ * x)) -
          (1 + Complex.I * ↑(ξ * x) + (Complex.I * ↑(ξ * x)) ^ 2 / 2)‖ ≤
          |ξ * x| ^ 3 / 6 := by
        simpa [Nat.factorial, Complex.ofReal_mul] using h2
      refine h2'.trans ?_
      have hmul_eq : |ξ| ^ 3 * |x| ^ 3 / 6 = (|ξ| * |x| / 6) * (x ^ 2 * ξ ^ 2) := by
        rw [show x ^ 2 = |x| ^ 2 from (sq_abs x).symm,
          show ξ ^ 2 = |ξ| ^ 2 from (sq_abs ξ).symm]
        ring
      rw [abs_mul, mul_pow, hmul_eq]
      gcongr
  · rw [integral_add ((ν.integrable_sq.mul_const (ξ ^ 2)).const_mul _)
      ((integrable_indicator_iff (measurableSet_le measurable_const (by fun_prop))).mpr
        (ν.integrable_sq.mul_const (ξ ^ 2)).integrableOn)]
    have hind : ∫ x : ℝ, {x : ℝ | R ≤ x ^ 2}.indicator (fun y : ℝ ↦ y ^ 2 * ξ ^ 2) x
        ∂(ν.toProb : Measure ℝ) =
        (∫ x in {x : ℝ | R ≤ x ^ 2}, x ^ 2 ∂(ν.toProb : Measure ℝ)) * ξ ^ 2 := by
      have hind_fn : {x : ℝ | R ≤ x ^ 2}.indicator (fun y : ℝ ↦ y ^ 2 * ξ ^ 2) =
          fun y ↦ {x : ℝ | R ≤ x ^ 2}.indicator (fun z : ℝ ↦ z ^ 2) y * ξ ^ 2 := by
        ext y
        by_cases hy : R ≤ y ^ 2 <;> simp [Set.indicator, hy]
      rw [hind_fn, integral_mul_const,
        integral_indicator (measurableSet_le measurable_const (by fun_prop))]
    rw [integral_const_mul, integral_mul_const, ν.integral_sq, one_mul, hind]
    ring

/-- Tail second-moment vanishing for any `ν : QSpace 2`: for every `ε > 0`, there exists
`R ≥ 1` such that `∫ x in {x : ℝ | R ≤ x ^ 2}, x ^ 2 ∂(ν.toProb : Measure ℝ) < ε`. -/
theorem exists_tail_sq_integral_lt (ν : QSpace 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧
      ∫ x in {x : ℝ | R ≤ x ^ 2}, x ^ 2 ∂(ν.toProb : Measure ℝ) < ε := by
  have hind_meas : ∀ R : ℕ, MeasurableSet {x : ℝ | (R : ℝ) ≤ x ^ 2} :=
    fun R ↦ measurableSet_le measurable_const (by fun_prop)
  have hvanish : Tendsto (fun R : ℕ ↦
      ∫ x in {x : ℝ | (R : ℝ) ≤ x ^ 2}, x ^ 2 ∂(ν.toProb : Measure ℝ)) atTop (𝓝 0) := by
    have hrew_int : (fun R : ℕ ↦
        ∫ x in {x : ℝ | (R : ℝ) ≤ x ^ 2}, x ^ 2 ∂(ν.toProb : Measure ℝ)) =
        fun R : ℕ ↦ ∫ x : ℝ, {x : ℝ | (R : ℝ) ≤ x ^ 2}.indicator (fun y : ℝ ↦ y ^ 2) x
          ∂(ν.toProb : Measure ℝ) := by
      ext R; rw [integral_indicator (hind_meas R)]
    rw [hrew_int, show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂(ν.toProb : Measure ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ x ^ 2)
      (fun R ↦ (Measurable.indicator (by fun_prop) (hind_meas R)).aestronglyMeasurable)
      ν.integrable_sq (fun R ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
      by_cases hx : (R : ℝ) ≤ x ^ 2 <;> simp [Set.indicator, hx, sq_nonneg]
    · obtain ⟨R₀, hR₀⟩ := exists_nat_gt (x ^ 2)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop R₀] with R hR
      have hnot : ¬ (R : ℝ) ≤ x ^ 2 := by
        have : (R₀ : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hR
        linarith
      simp [Set.indicator_of_notMem, hnot]
  obtain ⟨R₀, hR₀⟩ :=
    ((hvanish.eventually (Iio_mem_nhds hε)).and (eventually_ge_atTop 1)).exists
  exact ⟨(R₀ : ℝ), by exact_mod_cast hR₀.2, hR₀.1⟩

/-- **Metrization of weak convergence on `QSpace 2`**: convergence in `d_2` is equivalent to weak
convergence in `QSpace 2` (for any sequence `νs : ℕ → QSpace 2`). -/
theorem tendsto_iff_tendsto_fourierDist_two {νs : ℕ → QSpace 2} {ν : QSpace 2} :
    Tendsto νs atTop (𝓝 ν) ↔
      Tendsto (fun n ↦ fourierDist 2 (νs n).toProb (ν.toProb : Measure ℝ)) atTop (𝓝 0) := by
  constructor
  · intro hweak
    rw [tendsto_iff_toProb] at hweak
    rw [Metric.tendsto_nhds]
    intro ε hε
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg (fourierDist_nonneg _ _ _)]
    -- 1. Tail cutoff M: for |ξ| ≥ M, 2 / ξ^2 ≤ ε / 2
    obtain ⟨M, hMpos, hM⟩ : ∃ M : ℝ, 0 < M ∧ 2 / M ^ 2 < ε / 2 := by
      refine ⟨Real.sqrt (8 / ε) + 1, by positivity, ?_⟩
      have h8 : 8 / ε < (Real.sqrt (8 / ε) + 1) ^ 2 := by
        have hs := Real.sq_sqrt (by positivity : 0 ≤ 8 / ε)
        nlinarith [Real.sqrt_nonneg (8 / ε)]
      have h4 : (4 : ℝ) = (ε / 2) * (8 / ε) := by field_simp; norm_num
      rw [div_lt_iff₀ (by positivity)]
      have hlt : 4 < (ε / 2) * (Real.sqrt (8 / ε) + 1) ^ 2 := by
        calc (4 : ℝ) = (ε / 2) * (8 / ε) := h4
          _ < (ε / 2) * (Real.sqrt (8 / ε) + 1) ^ 2 :=
              mul_lt_mul_of_pos_left h8 (by positivity)
      linarith
    -- 2. Uniform integrability of x^2 along νs and tail of ν
    let g2 : ℝ → ℝ≥0 := fun x ↦ ⟨x ^ 2, sq_nonneg x⟩
    have hg2_cont : Continuous g2 := Continuous.subtype_mk (by fun_prop) _
    have hcoe_g2 : (fun x : ℝ ↦ (g2 x : ℝ≥0∞)) = fun x : ℝ ↦ ENNReal.ofReal (x ^ 2) := by
      ext x
      rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg x)]
      rfl
    have hμ_fin : ∫⁻ x : ℝ, (g2 x : ℝ≥0∞) ∂(ν.toProb : Measure ℝ) ≠ ⊤ := by
      rw [hcoe_g2, ← ofReal_integral_eq_lintegral_ofReal ν.integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_ne_top
    have hlim : Tendsto (fun n ↦ ∫⁻ x : ℝ, (g2 x : ℝ≥0∞) ∂((νs n).toProb : Measure ℝ)) atTop
        (𝓝 (∫⁻ x : ℝ, (g2 x : ℝ≥0∞) ∂(ν.toProb : Measure ℝ))) := by
      have heq : ∀ μ : QSpace 2, ∫⁻ x : ℝ, (g2 x : ℝ≥0∞) ∂(μ.toProb : Measure ℝ) = 1 := by
        intro μ
        rw [hcoe_g2, ← ofReal_integral_eq_lintegral_ofReal μ.integrable_sq
          (ae_of_all _ fun _ ↦ sq_nonneg _), μ.integral_sq, ENNReal.ofReal_one]
      simp_rw [heq]
      exact tendsto_const_nhds
    have hweak_fin : Tendsto (fun n ↦ (νs n).toProb.toFiniteMeasure) atTop
        (𝓝 ν.toProb.toFiniteMeasure) :=
      (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto ν.toProb).comp hweak
    obtain ⟨R₁, hR₁⟩ := TauCeti.exists_setLIntegral_le_of_tendsto_lintegral hg2_cont hweak_fin
      hμ_fin hlim (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 8))
    obtain ⟨R₂, hR₂_one, hR₂⟩ := exists_tail_sq_integral_lt ν (by positivity : (0 : ℝ) < ε / 8)
    let R : ℝ := max (R₁ : ℝ) R₂
    have hRone : 1 ≤ R := hR₂_one.trans (le_max_right _ _)
    have hR₁_le : (R₁ : ℝ) ≤ R := le_max_left _ _
    have hR₂_le : R₂ ≤ R := le_max_right _ _
    have htail_ν_R : ∫ x in {x : ℝ | R ≤ x ^ 2}, x ^ 2 ∂(ν.toProb : Measure ℝ) ≤ ε / 8 := by
      refine (setIntegral_mono_set ν.integrable_sq.integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun x hx ↦ hR₂_le.trans hx)).trans hR₂.le
    let δ : ℝ := min (3 * ε / (4 * R)) (M / 2)
    have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
    let η : ℝ := ε * δ ^ 2 / 8
    have hηpos : 0 < η := by positivity
    obtain ⟨t, ht_fin, ht_cov⟩ :=
      Metric.totallyBounded_iff.mp (isCompact_Icc (a := -M) (b := M)).totallyBounded η hηpos
    have hchar_conv : ∀ y : ℝ,
        Tendsto (fun n ↦ charFun ((νs n).toProb : Measure ℝ) y) atTop
          (𝓝 (charFun (ν.toProb : Measure ℝ) y)) :=
      ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hweak
    have hgrid_ev : ∀ᶠ n in atTop, ∀ y ∈ t,
        ‖charFun ((νs n).toProb : Measure ℝ) y - charFun (ν.toProb : Measure ℝ) y‖ <
          ε * δ ^ 2 / 4 := by
      refine ht_fin.eventually_all.mpr fun y _ ↦ ?_
      exact (tendsto_iff_norm_sub_tendsto_zero.mp (hchar_conv y)).eventually
        (Iio_mem_nhds (by positivity))
    filter_upwards [hR₁, hgrid_ev] with n hnR₁ hn_grid
    have htail_n_R :
        ∫ x in {x : ℝ | R ≤ x ^ 2}, x ^ 2 ∂((νs n).toProb : Measure ℝ) ≤ ε / 8 := by
      have hset : {x : ℝ | R ≤ x ^ 2} ⊆ {x : ℝ | R₁ ≤ g2 x} := fun x hx ↦ by
        exact_mod_cast hR₁_le.trans hx
      have hsub : ∫ x in {x : ℝ | R ≤ x ^ 2}, x ^ 2 ∂((νs n).toProb : Measure ℝ) ≤
          ∫ x in {x : ℝ | R₁ ≤ g2 x}, x ^ 2 ∂((νs n).toProb : Measure ℝ) :=
        setIntegral_mono_set (νs n).integrable_sq.integrableOn
          (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall hset)
      refine hsub.trans ?_
      have heq : ENNReal.ofReal (∫ x in {x : ℝ | R₁ ≤ g2 x}, x ^ 2 ∂((νs n).toProb : Measure ℝ)) =
          ∫⁻ x in {x : ℝ | R₁ ≤ g2 x}, (g2 x : ℝ≥0∞) ∂((νs n).toProb : Measure ℝ) := by
        have hg2' : ∫⁻ x in {x : ℝ | R₁ ≤ g2 x}, (g2 x : ℝ≥0∞) ∂((νs n).toProb : Measure ℝ) =
            ∫⁻ x in {x : ℝ | R₁ ≤ g2 x}, ENNReal.ofReal (x ^ 2) ∂((νs n).toProb : Measure ℝ) := by
          rw [← hcoe_g2]
        rw [hg2']
        exact ofReal_integral_eq_lintegral_ofReal (νs n).integrable_sq.integrableOn
          (ae_of_all _ fun _ ↦ sq_nonneg _)
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), heq]
      exact hnR₁
    have hbd_le : fourierDist 2 (νs n).toProb (ν.toProb : Measure ℝ) ≤ ε / 2 := by
      refine fourierDist_le_of_forall (by positivity) fun ξ hξ ↦ ?_
      rw [show |ξ| ^ (2 : ℝ) = ξ ^ 2 by rw [Real.rpow_two, sq_abs]]
      rcases le_or_gt |ξ| δ with hsmall | hnot_small
      · have h1 := norm_charFun_sub_quad_div_sq_le (νs n) hRone hξ
        have h2 := norm_charFun_sub_quad_div_sq_le ν hRone hξ
        have hξR : |ξ| * R / 6 ≤ ε / 8 := by
          have hξ_le : |ξ| ≤ 3 * ε / (4 * R) := hsmall.trans (min_le_left _ _)
          calc |ξ| * R / 6 ≤ (3 * ε / (4 * R)) * R / 6 := by gcongr
            _ = ε / 8 := by field_simp; ring
        have htri : ‖charFun ((νs n).toProb : Measure ℝ) ξ -
            charFun (ν.toProb : Measure ℝ) ξ‖ / ξ ^ 2 ≤
            ‖charFun ((νs n).toProb : Measure ℝ) ξ - (1 - (ξ : ℂ) ^ 2 / 2)‖ / ξ ^ 2 +
            ‖charFun (ν.toProb : Measure ℝ) ξ - (1 - (ξ : ℂ) ^ 2 / 2)‖ / ξ ^ 2 := by
          rw [← add_div]
          gcongr
          calc ‖charFun ((νs n).toProb : Measure ℝ) ξ - charFun (ν.toProb : Measure ℝ) ξ‖
              = ‖(charFun ((νs n).toProb : Measure ℝ) ξ - (1 - (ξ : ℂ) ^ 2 / 2)) -
                  (charFun (ν.toProb : Measure ℝ) ξ - (1 - (ξ : ℂ) ^ 2 / 2))‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        linarith
      · rcases le_or_gt |ξ| M with hmid | hbig
        · have hξIcc : ξ ∈ Set.Icc (-M) M := abs_le.mp hmid
          have hcov := ht_cov hξIcc
          simp only [Set.mem_iUnion, exists_prop] at hcov
          obtain ⟨y, hyt, hyball⟩ := hcov
          rw [Metric.mem_ball, Real.dist_eq] at hyball
          have hnum : ‖charFun ((νs n).toProb : Measure ℝ) ξ -
              charFun (ν.toProb : Measure ℝ) ξ‖ < ε * δ ^ 2 / 2 := by
            have h1 := norm_charFun_sub_charFun_le_abs (νs n) ξ y
            have h2 := hn_grid y hyt
            have h3 := norm_charFun_sub_charFun_le_abs ν y ξ
            rw [abs_sub_comm y ξ] at h3
            have htri1 : ‖charFun ((νs n).toProb : Measure ℝ) ξ -
                charFun (ν.toProb : Measure ℝ) ξ‖ ≤
                ‖charFun ((νs n).toProb : Measure ℝ) ξ -
                  charFun ((νs n).toProb : Measure ℝ) y‖ +
                ‖charFun ((νs n).toProb : Measure ℝ) y -
                  charFun (ν.toProb : Measure ℝ) y‖ +
                ‖charFun (ν.toProb : Measure ℝ) y -
                  charFun (ν.toProb : Measure ℝ) ξ‖ :=
              (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
                (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
            have hηeq : η + ε * δ ^ 2 / 4 + η = ε * δ ^ 2 / 2 := by
              simp only [η]
              ring
            linarith
          have hδ2 : δ ^ 2 ≤ ξ ^ 2 := by
            rw [← sq_abs ξ]
            nlinarith [hδpos, hnot_small]
          calc ‖charFun ((νs n).toProb : Measure ℝ) ξ -
                charFun (ν.toProb : Measure ℝ) ξ‖ / ξ ^ 2
              ≤ (ε * δ ^ 2 / 2) / ξ ^ 2 := by gcongr
            _ ≤ (ε * δ ^ 2 / 2) / δ ^ 2 := by gcongr
            _ = ε / 2 := by field_simp
        · have hnorm2 : ‖charFun ((νs n).toProb : Measure ℝ) ξ -
              charFun (ν.toProb : Measure ℝ) ξ‖ ≤ 2 := by
            calc _ ≤ ‖charFun ((νs n).toProb : Measure ℝ) ξ‖ +
                    ‖charFun (ν.toProb : Measure ℝ) ξ‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := add_le_add (norm_charFun_le_one ξ) (norm_charFun_le_one ξ)
              _ = 2 := by norm_num
          have hM2 : M ^ 2 ≤ ξ ^ 2 := by
            rw [← sq_abs ξ]
            nlinarith [hMpos, hbig]
          calc ‖charFun ((νs n).toProb : Measure ℝ) ξ -
                charFun (ν.toProb : Measure ℝ) ξ‖ / ξ ^ 2
              ≤ 2 / ξ ^ 2 := by gcongr
            _ ≤ 2 / M ^ 2 := by gcongr
            _ ≤ ε / 2 := hM.le
    linarith
  · intro hdist
    rw [tendsto_iff_toProb, ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      simp
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 : Tendsto (fun n ↦ |ξ| ^ (2 : ℝ) *
          fourierDist 2 (νs n).toProb (ν.toProb : Measure ℝ)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := |ξ| ^ (2 : ℝ))).mul hdist
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ norm_charFun_sub_le_fourierDist (fourierEDist_two_ne_top (νs n) ν) ξ hξ) h0

/-- The metric space structure on `QSpace 2` given by `d_2`, whose induced topology coincides
definitionally with the weak convergence topology on `QSpace 2`. -/
noncomputable instance instMetricSpaceQSpaceTwo : MetricSpace (QSpace 2) :=
  MetricSpace.ofDistTopology
    (fun ν μ ↦ fourierDist 2 (ν.toProb : Measure ℝ) (μ.toProb : Measure ℝ))
    (fun ν ↦ fourierDist_self 2 _)
    (fun ν μ ↦ fourierDist_comm 2 _ _)
    (fun ν μ ρ ↦ fourierDist_triangle (fourierEDist_two_ne_top ν μ) (fourierEDist_two_ne_top μ ρ))
    (fun s ↦ by
      refine ⟨fun hs x hx ↦ ?_, fun h ↦ ?_⟩
      · by_contra hno
        push Not at hno
        have hseq : ∀ n : ℕ, ∃ y : QSpace 2,
            fourierDist 2 (x.toProb : Measure ℝ) (y.toProb : Measure ℝ) < 1 / ((n : ℝ) + 1) ∧
            y ∉ s := fun n ↦ hno (1 / ((n : ℝ) + 1)) (by positivity)
        choose ys hys_dist hys_not using hseq
        have hlim : Tendsto (fun n ↦ fourierDist 2 (ys n).toProb (x.toProb : Measure ℝ))
            atTop (𝓝 0) := by
          simp_rw [fourierDist_comm 2 _ (x.toProb : Measure ℝ)]
          exact squeeze_zero (fun _ ↦ fourierDist_nonneg _ _ _) (fun n ↦ (hys_dist n).le)
            tendsto_one_div_add_atTop_nhds_zero_nat
        have hweak : Tendsto ys atTop (𝓝 x) := tendsto_iff_tendsto_fourierDist_two.mpr hlim
        obtain ⟨n, hn⟩ := (hweak.eventually (hs.mem_nhds hx)).exists
        exact hys_not n hn
      · rw [← isClosed_compl_iff, ← isSeqClosed_iff_isClosed]
        intro ys x hys hweak
        have hlim : Tendsto (fun n ↦ fourierDist 2 (ys n).toProb (x.toProb : Measure ℝ))
            atTop (𝓝 0) := tendsto_iff_tendsto_fourierDist_two.mp hweak
        by_contra hxnot
        have hxmem : x ∈ s := by simpa using hxnot
        obtain ⟨ε, hε, hεball⟩ := h x hxmem
        rw [Metric.tendsto_nhds] at hlim
        obtain ⟨n, hn⟩ := (hlim ε hε).exists
        simp only [Real.dist_eq, sub_zero, abs_of_nonneg (fourierDist_nonneg _ _ _)] at hn
        rw [fourierDist_comm] at hn
        exact hys n (hεball (ys n) hn))
    (fun ν μ h ↦ (fourierDist_two_eq_zero_iff ν μ).mp h)

@[simp]
theorem dist_qSpaceTwo_eq (ν μ : QSpace 2) :
    dist ν μ = fourierDist 2 (ν.toProb : Measure ℝ) (μ.toProb : Measure ℝ) := by
  unfold dist instMetricSpaceQSpaceTwo; rfl

end Papers.arxiv_2303_13905
