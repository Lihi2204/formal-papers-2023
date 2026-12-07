module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Chi Lee, Yun-Feng Lo, Jen-Ming Wu,
   Min-Hsiu Hsieh, "Characterizing First Arrival Position Channels: Noise Distribution and
   Capacity Analysis", arXiv:2306.08353 (v3), https://arxiv.org/abs/2306.08353. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.InformationTheory.Entropy.Euclidean
public import Papers.arxiv_2306_08353.SystemModel
public import TauCeti.Probability.Distributions.InverseGaussian.Basic
public import TauCeti.Probability.Distributions.Levy.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.InverseGaussian.Transforms

/-!
# FAP Noise Kernel and VDFAP Probability Law (`arXiv:2306.08353v3`, Section II-B & II-C)

This module formalizes Sections II-B and II-C (`section2-2.tex`) of Lee, Lo, Wu, and Hsieh
(`arXiv:2306.08353v3`) under standard Lean axioms (re-exporting Section II-A from
`Papers.arxiv_2306_08353.SystemModel`):

- Ambient `EuclideanSpace ℝ (Fin (d + 1))` vs planar `EuclideanSpace ℝ (Fin d)` coordinates,
  parallel/vertical decomposition, transmitter/receiver hyperplanes, normalized drift `u = v/σ²`,
  and additive FAP channel `Y = X + N`,
- Elementary `K_{3/2}` formula, general `d`-dimensional FAP noise kernel `fapDensity`,
  hitting-time Gaussian mixture representation, exact total mass `exp (-(u_D + |u_D|) * λ)`,
  sharp probability-density characterization `u_D ≤ 0` (with outward-drift counterexamples),
- Zero-drift Cauchy/Poisson limit, vertically-drifted FAP density `vdfapPDF`, and probability
  measure `vdfapMeasure`.

## Main declarations

- `Papers.arxiv_2306_08353.parallelPart`, `Papers.arxiv_2306_08353.verticalPart`,
  `Papers.arxiv_2306_08353.joinAmbient`, `Papers.arxiv_2306_08353.verticalDriftVec`
- `Papers.arxiv_2306_08353.txHyperplane`, `Papers.arxiv_2306_08353.rxHyperplane`,
  `Papers.arxiv_2306_08353.channelHalfSpace`, `Papers.arxiv_2306_08353.normalizedDrift`,
  `Papers.arxiv_2306_08353.fapChannelOutput`
- `Papers.arxiv_2306_08353.besselK_three_halves_elementary`,
  `Papers.arxiv_2306_08353.fapDensity`, `Papers.arxiv_2306_08353.vdfapPDF`,
  `Papers.arxiv_2306_08353.vdfapPDF_eq_fapDensity`,
  `Papers.arxiv_2306_08353.tendsto_fapDensity_zero_drift`
- `Papers.arxiv_2306_08353.hittingTimeKernel`,
  `Papers.arxiv_2306_08353.fapDensity_eq_hittingTime_mixture`,
  `Papers.arxiv_2306_08353.vdfapPDF_eq_inverseGaussian_mixture`
- `Papers.arxiv_2306_08353.integral_fapDensity`,
  `Papers.arxiv_2306_08353.isProbabilityDensity_fapDensity_iff`,
  `Papers.arxiv_2306_08353.not_isProbabilityDensity_fapDensity_outward_one`,
  `Papers.arxiv_2306_08353.not_isProbabilityDensity_fapDensity_outward_two`
- `Papers.arxiv_2306_08353.isProbabilityDensity_vdfapPDF`,
  `Papers.arxiv_2306_08353.vdfapMeasure`,
  `Papers.arxiv_2306_08353.isProbabilityMeasure_vdfapMeasure`

## Source correspondence

- `section2-2.tex`, lines 1–62 (FAP communication channel geometry): `parallelPart`, `verticalPart`,
  `joinAmbient`, `txHyperplane`, `rxHyperplane`, `channelHalfSpace`, `fapChannelOutput`.
- `section2-2.tex`, lines 63–147 (`K_{3/2}` identity and general `d`-dimensional FAP density):
  `normalizedDrift`, `besselK_three_halves_elementary`, `fapDensity`,
  `tendsto_fapDensity_zero_drift`, `hittingTimeKernel`, `fapDensity_eq_hittingTime_mixture`,
  `integral_fapDensity`, `isProbabilityDensity_fapDensity_iff`. Note: `fapDensity d u lam` has
  total mass `exp (-(u_D + |u_D|) * lam)` and is a probability density iff `u_D ≤ 0` (see
  `README.md#formalization-notes` §1).
- `section2-2.tex`, lines 148–169 (VDFAP density and measure): `verticalDriftVec`, `vdfapPDF`,
  `vdfapPDF_eq_fapDensity`, `vdfapPDF_eq_inverseGaussian_mixture`, `isProbabilityDensity_vdfapPDF`,
  `vdfapMeasure`, `isProbabilityMeasure_vdfapMeasure`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_08353

open Filter InformationTheory InnerProductSpace MeasureTheory ProbabilityTheory Real Set
  TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### Section II-B & II-C: Planar Geometry, FAP Kernel, and VDFAP Density & Law -/

section FAPDistributions

/-- Parallel component `[x₁, …, x_d]ᵀ ∈ ℝ^d` of an ambient vector `x ∈ ℝ^{d+1}` (`D = d + 1`). -/
def parallelPart {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ x i.castSucc)

/-- Vertical (perpendicular) component `x_{d+1} ∈ ℝ` of an ambient vector `x ∈ ℝ^{d+1}`. -/
def verticalPart {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ := x (Fin.last d)

/-- Combines a parallel vector `xPar ∈ ℝ^d` and vertical coordinate `xVert ∈ ℝ` into an ambient
vector `[xParᵀ, xVert]ᵀ ∈ ℝ^{d+1}`. -/
def joinAmbient {d : ℕ} (xPar : EuclideanSpace ℝ (Fin d)) (xVert : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun i : Fin d ↦ xPar i) xVert)

/-- Purely vertical ambient drift vector `[0, …, 0, u]ᵀ ∈ ℝ^{d+1}`. -/
def verticalDriftVec (d : ℕ) (u : ℝ) : EuclideanSpace ℝ (Fin (d + 1)) := joinAmbient 0 u

@[simp, grind =] theorem parallelPart_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1)))
    (i : Fin d) : parallelPart x i = x i.castSucc := rfl

/-- Pointwise evaluation of `verticalPart` at the last ambient coordinate `Fin.last d`. -/
theorem verticalPart_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1))) :
    verticalPart x = x (Fin.last d) := rfl

@[simp, grind =] theorem parallelPart_joinAmbient {d : ℕ} (xPar : EuclideanSpace ℝ (Fin d))
    (xVert : ℝ) : parallelPart (joinAmbient xPar xVert) = xPar := by
  ext i; simp [parallelPart, joinAmbient]

@[simp, grind =] theorem verticalPart_joinAmbient {d : ℕ} (xPar : EuclideanSpace ℝ (Fin d))
    (xVert : ℝ) : verticalPart (joinAmbient xPar xVert) = xVert := by
  simp [verticalPart, joinAmbient]

@[simp, grind =] theorem joinAmbient_parallelPart_verticalPart {d : ℕ}
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    joinAmbient (parallelPart x) (verticalPart x) = x := by
  ext i; refine Fin.lastCases (by simp [joinAmbient, verticalPart])
    (fun j ↦ by simp [joinAmbient, parallelPart]) i

@[simp] theorem parallelPart_zero (d : ℕ) :
    parallelPart (0 : EuclideanSpace ℝ (Fin (d + 1))) = 0 := by ext i; simp

@[simp] theorem verticalPart_zero (d : ℕ) :
    verticalPart (0 : EuclideanSpace ℝ (Fin (d + 1))) = 0 := rfl

/-- Euclidean inner product of ambient vectors constructed via `joinAmbient`. -/
theorem inner_joinAmbient {d : ℕ} (xPar yPar : EuclideanSpace ℝ (Fin d)) (xVert yVert : ℝ) :
    ⟪joinAmbient xPar xVert, joinAmbient yPar yVert⟫_ℝ = ⟪xPar, yPar⟫_ℝ + xVert * yVert := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, joinAmbient,
    Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]; ring_nf

/-- Squared Euclidean norm of `joinAmbient xPar xVert`. -/
theorem norm_sq_joinAmbient {d : ℕ} (xPar : EuclideanSpace ℝ (Fin d)) (xVert : ℝ) :
    ‖joinAmbient xPar xVert‖ ^ 2 = ‖xPar‖ ^ 2 + xVert ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_joinAmbient, real_inner_self_eq_norm_sq]; ring

/-- Orthogonal decomposition `‖x‖² = ‖parallelPart x‖² + (verticalPart x)²` on `ℝ^{d+1}`. -/
theorem norm_sq_eq_parallelPart_add_verticalPart {d : ℕ} (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖x‖ ^ 2 = ‖parallelPart x‖ ^ 2 + verticalPart x ^ 2 := by
  conv_lhs => rw [← joinAmbient_parallelPart_verticalPart x]
  exact norm_sq_joinAmbient _ _

@[simp, grind =] theorem parallelPart_verticalDriftVec (d : ℕ) (u : ℝ) :
    parallelPart (verticalDriftVec d u) = 0 := parallelPart_joinAmbient 0 u

@[simp, grind =] theorem verticalPart_verticalDriftVec (d : ℕ) (u : ℝ) :
    verticalPart (verticalDriftVec d u) = u := verticalPart_joinAmbient 0 u

@[simp, grind =] theorem norm_verticalDriftVec (d : ℕ) (u : ℝ) :
    ‖verticalDriftVec d u‖ = |u| := by
  have hsq : ‖verticalDriftVec d u‖ ^ 2 = u ^ 2 := by
    rw [verticalDriftVec, norm_sq_joinAmbient, norm_zero, zero_pow two_ne_zero, zero_add]
  rw [← sqrt_sq (norm_nonneg _), hsq, sqrt_sq_eq_abs]

/-- Transmitter hyperplane `{x ∈ ℝ^{d+1} | x_{d+1} = λ}`. -/
def txHyperplane (d : ℕ) (lam : ℝ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {x | verticalPart x = lam}

/-- Receiver absorbing hyperplane `{x ∈ ℝ^{d+1} | x_{d+1} = 0}`. -/
def rxHyperplane (d : ℕ) : Set (EuclideanSpace ℝ (Fin (d + 1))) := {x | verticalPart x = 0}

/-- Upper half-space domain `{x ∈ ℝ^{d+1} | x_{d+1} > 0}` above the receiver plane. -/
def channelHalfSpace (d : ℕ) : Set (EuclideanSpace ℝ (Fin (d + 1))) := {x | 0 < verticalPart x}

/-- Normalized drift vector `u = v / σ²`. -/
def normalizedDrift {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) (σ : ℝ) : EuclideanSpace ℝ (Fin D) :=
  (σ ^ 2)⁻¹ • v

@[simp, grind =] theorem normalizedDrift_apply {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) (σ : ℝ)
    (i : Fin D) : normalizedDrift v σ i = v i / σ ^ 2 := by simp [normalizedDrift, div_eq_inv_mul]

/-- Additive First Arrival Position (FAP) channel `Y = X + N` on `ℝ^d`. -/
def fapChannelOutput {d : ℕ} (x n : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := x + n

@[simp, grind =] theorem fapChannelOutput_apply {d : ℕ} (x n : EuclideanSpace ℝ (Fin d)) :
    fapChannelOutput x n = x + n := rfl

/-- Elementary closed form of the order-`3/2` modified Bessel function of the second kind:
`K_{3/2}(x) = √(π / 2) * exp (-x) * ((1 + x) / x^(3/2))` for `x > 0`. -/
theorem besselK_three_halves_elementary {x : ℝ} (hx : 0 < x) :
    Real.besselK (3 / 2) x = √(π / 2) * Real.exp (-x) * ((1 + x) / x ^ (3 / 2 : ℝ)) := by
  rw [Real.besselK_three_halves hx]
  have h1 : √(π / (2 * x)) = √(π / 2) / √x := by
    rw [show π / (2 * x) = (π / 2) / x by ring, sqrt_div (by positivity)]
  have h2 : x ^ (3 / 2 : ℝ) = x * √x := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hx, rpow_one, sqrt_eq_rpow]
  rw [h1, h2]; field_simp [hx.ne', (sqrt_pos.mpr hx).ne']; ring

/-- General `d`-dimensional FAP noise kernel `f_N^{(d)}(n; u, λ)` on `EuclideanSpace ℝ (Fin d)`. -/
def fapDensity (d : ℕ) (u : EuclideanSpace ℝ (Fin (d + 1))) (lam : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * lam * (‖u‖ ^ (((d : ℝ) + 1) / 2) / (2 * π) ^ (((d : ℝ) + 1) / 2)) *
    Real.exp (⟪parallelPart u, n⟫_ℝ - verticalPart u * lam) *
    (Real.besselK (((d : ℝ) + 1) / 2) (‖u‖ * √(‖n‖ ^ 2 + lam ^ 2)) /
      (√(‖n‖ ^ 2 + lam ^ 2)) ^ (((d : ℝ) + 1) / 2))

/-- Definitional unfolding of `fapDensity`. -/
theorem fapDensity_def (d : ℕ) (u : EuclideanSpace ℝ (Fin (d + 1))) (lam : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) :
    fapDensity d u lam n =
      2 * lam * (‖u‖ ^ (((d : ℝ) + 1) / 2) / (2 * π) ^ (((d : ℝ) + 1) / 2)) *
        Real.exp (⟪parallelPart u, n⟫_ℝ - verticalPart u * lam) *
        (Real.besselK (((d : ℝ) + 1) / 2) (‖u‖ * √(‖n‖ ^ 2 + lam ^ 2)) /
          (√(‖n‖ ^ 2 + lam ^ 2)) ^ (((d : ℝ) + 1) / 2)) := rfl

/-- Vertically-drifted FAP (VDFAP) probability density `f_N^{(d)}(n; u, λ)` on
`EuclideanSpace ℝ (Fin d)`. -/
def vdfapPDF (d : ℕ) (u lam : ℝ) (n : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * lam * (|u| / √(2 * π)) ^ (d + 1) * Real.exp (lam * |u|) *
    (Real.besselK (((d : ℝ) + 1) / 2) (|u| * √(‖n‖ ^ 2 + lam ^ 2)) /
      (|u| * √(‖n‖ ^ 2 + lam ^ 2)) ^ (((d : ℝ) + 1) / 2))

/-- Definitional unfolding of `vdfapPDF`. -/
theorem vdfapPDF_def (d : ℕ) (u lam : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    vdfapPDF d u lam n =
      2 * lam * (|u| / √(2 * π)) ^ (d + 1) * Real.exp (lam * |u|) *
        (Real.besselK (((d : ℝ) + 1) / 2) (|u| * √(‖n‖ ^ 2 + lam ^ 2)) /
          (|u| * √(‖n‖ ^ 2 + lam ^ 2)) ^ (((d : ℝ) + 1) / 2)) := rfl

/-- When the parallel drift is zero and the vertical drift satisfies `u ≤ 0` (`u ≠ 0`, in particular
`u < 0`), `vdfapPDF` coincides with `fapDensity` at `verticalDriftVec d u`. -/
theorem vdfapPDF_eq_fapDensity (d : ℕ) {u lam : ℝ} (hu : u ≤ 0) (hne : u ≠ 0) (hlam : 0 < lam)
    (n : EuclideanSpace ℝ (Fin d)) :
    vdfapPDF d u lam n = fapDensity d (verticalDriftVec d u) lam n := by
  have hau : 0 < |u| := abs_pos.mpr hne
  have hr : 0 < √(‖n‖ ^ 2 + lam ^ 2) := sqrt_pos.mpr (by positivity)
  rw [vdfapPDF_def, fapDensity_def, parallelPart_verticalDriftVec, verticalPart_verticalDriftVec,
    norm_verticalDriftVec, inner_zero_left, zero_sub, show -(u * lam) = lam * |u| by
      rw [abs_of_nonpos hu]; ring]
  set ν : ℝ := ((d : ℝ) + 1) / 2
  set r : ℝ := √(‖n‖ ^ 2 + lam ^ 2)
  have h2pi : (√(2 * π)) ^ (d + 1) = (2 * π) ^ ν := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (by positivity : 0 ≤ 2 * π)]
    congr 1; push_cast [ν]; ring
  have hu_pow : |u| ^ (d + 1) = |u| ^ ν * |u| ^ ν := by
    rw [← rpow_add hau, show ν + ν = ((d + 1 : ℕ) : ℝ) by dsimp [ν]; push_cast; ring, rpow_natCast]
  rw [div_pow, h2pi, mul_rpow hau.le hr.le, hu_pow]
  field_simp [(rpow_pos_of_pos hau ν).ne', (rpow_pos_of_pos hr ν).ne',
    (rpow_pos_of_pos (by positivity : 0 < 2 * π) ν).ne']

/-- Radial symmetry of `vdfapPDF`: `vdfapPDF d u lam n` depends on `n` only through `‖n‖`. -/
theorem vdfapPDF_eq_of_norm_eq (d : ℕ) (u lam : ℝ) {n₁ n₂ : EuclideanSpace ℝ (Fin d)}
    (h : ‖n₁‖ = ‖n₂‖) :
    vdfapPDF d u lam n₁ = vdfapPDF d u lam n₂ := by
  simp only [vdfapPDF_def, h]

@[simp]
theorem vdfapPDF_neg_drift (d : ℕ) (u lam : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    vdfapPDF d (-u) lam n = vdfapPDF d u lam n := by
  simp [vdfapPDF_def]

@[simp]
theorem vdfapPDF_abs_drift (d : ℕ) (u lam : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    vdfapPDF d |u| lam n = vdfapPDF d u lam n := by
  simp [vdfapPDF_def]

@[simp]
theorem vdfapPDF_neg (d : ℕ) (u lam : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    vdfapPDF d u lam (-n) = vdfapPDF d u lam n :=
  vdfapPDF_eq_of_norm_eq d u lam (norm_neg n)

/-- Strict positivity of `fapDensity` when `u ≠ 0` and `lam > 0`. -/
theorem fapDensity_pos (d : ℕ) {u : EuclideanSpace ℝ (Fin (d + 1))} {lam : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (n : EuclideanSpace ℝ (Fin d)) :
    0 < fapDensity d u lam n := by
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hr : 0 < √(‖n‖ ^ 2 + lam ^ 2) := sqrt_pos.mpr (by positivity)
  rw [fapDensity_def]
  have hk : 0 < Real.besselK (((d : ℝ) + 1) / 2) (‖u‖ * √(‖n‖ ^ 2 + lam ^ 2)) :=
    Real.besselK_pos _ (mul_pos hun hr)
  positivity

/-- Strict positivity of `vdfapPDF` when `u ≠ 0` and `lam > 0`. -/
theorem vdfapPDF_pos (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (n : EuclideanSpace ℝ (Fin d)) :
    0 < vdfapPDF d u lam n := by
  have hau : 0 < |u| := abs_pos.mpr hu
  have hr : 0 < √(‖n‖ ^ 2 + lam ^ 2) := sqrt_pos.mpr (by positivity)
  rw [vdfapPDF_def]
  have hk : 0 < Real.besselK (((d : ℝ) + 1) / 2) (|u| * √(‖n‖ ^ 2 + lam ^ 2)) :=
    Real.besselK_pos _ (mul_pos hau hr)
  positivity

theorem vdfapPDF_nonneg (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (n : EuclideanSpace ℝ (Fin d)) :
    0 ≤ vdfapPDF d u lam n :=
  (vdfapPDF_pos d hu hlam n).le

/-- Global peak bound: `vdfapPDF d u lam` attains its global maximum at `n = 0`. -/
theorem vdfapPDF_le_zero (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (n : EuclideanSpace ℝ (Fin d)) :
    vdfapPDF d u lam n ≤ vdfapPDF d u lam 0 := by
  have hau : 0 < |u| := abs_pos.mpr hu
  have hr0 : √(‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2 + lam ^ 2) = lam := by
    simp [sqrt_sq hlam.le]
  have hr_ge : lam ≤ √(‖n‖ ^ 2 + lam ^ 2) := by
    conv_lhs => rw [← sqrt_sq hlam.le]
    exact sqrt_le_sqrt (by nlinarith [sq_nonneg ‖n‖])
  have hx0 : 0 < |u| * lam := mul_pos hau hlam
  have hx_ge : |u| * lam ≤ |u| * √(‖n‖ ^ 2 + lam ^ 2) :=
    mul_le_mul_of_nonneg_left hr_ge hau.le
  rw [vdfapPDF_def, vdfapPDF_def, hr0]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hk_le : Real.besselK (((d : ℝ) + 1) / 2) (|u| * √(‖n‖ ^ 2 + lam ^ 2)) ≤
      Real.besselK (((d : ℝ) + 1) / 2) (|u| * lam) :=
    Real.besselK_anti_right _ hx0 hx_ge
  have hpow_le : (|u| * lam) ^ (((d : ℝ) + 1) / 2) ≤
      (|u| * √(‖n‖ ^ 2 + lam ^ 2)) ^ (((d : ℝ) + 1) / 2) :=
    rpow_le_rpow hx0.le hx_ge (by positivity)
  exact div_le_div₀ (Real.besselK_pos _ hx0).le hk_le (rpow_pos_of_pos hx0 _) hpow_le

/-- Continuity of `fapDensity d u lam` on `EuclideanSpace ℝ (Fin d)` for `u ≠ 0` and `lam > 0`. -/
theorem continuous_fapDensity (d : ℕ) {u : EuclideanSpace ℝ (Fin (d + 1))} {lam : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) :
    Continuous (fapDensity d u lam) := by
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have harg_cont : Continuous (fun n : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ * √(‖n‖ ^ 2 + lam ^ 2)) := by
    fun_prop
  have harg_mem : ∀ n : EuclideanSpace ℝ (Fin d), ‖u‖ * √(‖n‖ ^ 2 + lam ^ 2) ∈ Ioi (0 : ℝ) :=
    fun n ↦ mul_pos hun (sqrt_pos.mpr (by positivity))
  have hk_cont : Continuous (fun n : EuclideanSpace ℝ (Fin d) ↦
      Real.besselK (((d : ℝ) + 1) / 2) (‖u‖ * √(‖n‖ ^ 2 + lam ^ 2))) :=
    (Real.contDiffOn_besselK_Ioi (((d : ℝ) + 1) / 2)).continuousOn.comp_continuous harg_cont
      harg_mem
  have hpow_cont : Continuous (fun n : EuclideanSpace ℝ (Fin d) ↦
      (√(‖n‖ ^ 2 + lam ^ 2)) ^ (((d : ℝ) + 1) / 2)) :=
    (continuous_sqrt.comp (by fun_prop)).rpow_const fun _ ↦ Or.inr (by positivity)
  have hpow_ne : ∀ n : EuclideanSpace ℝ (Fin d),
      (√(‖n‖ ^ 2 + lam ^ 2)) ^ (((d : ℝ) + 1) / 2) ≠ 0 :=
    fun n ↦ (rpow_pos_of_pos (sqrt_pos.mpr (by positivity)) _).ne'
  have hexp_cont : Continuous (fun n : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (⟪parallelPart u, n⟫_ℝ - verticalPart u * lam)) :=
    Real.continuous_exp.comp ((continuous_const.inner continuous_id).sub continuous_const)
  exact (continuous_const.mul hexp_cont).mul (hk_cont.div hpow_cont hpow_ne)

/-- Continuity of `vdfapPDF d u lam` on `EuclideanSpace ℝ (Fin d)` for `u ≠ 0` and `lam > 0`. -/
theorem continuous_vdfapPDF (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    Continuous (vdfapPDF d u lam) := by
  have h := continuous_fapDensity d (u := verticalDriftVec d (-|u|))
    (by
      intro h0
      have := congrArg norm h0
      rw [norm_verticalDriftVec, norm_zero, abs_neg, abs_abs] at this
      exact hu (abs_eq_zero.mp this)) hlam
  have heq : vdfapPDF d u lam = fapDensity d (verticalDriftVec d (-|u|)) lam := by
    ext n
    have h1 := vdfapPDF_eq_fapDensity d (u := -|u|) (neg_nonpos.mpr (abs_nonneg u))
      (neg_ne_zero.mpr (abs_ne_zero.mpr hu)) hlam n
    simpa using h1
  rwa [heq]

/-- Zero-drift Cauchy / half-space Poisson limit of `fapDensity`: as `u → 0` (`u ≠ 0`),
`fapDensity d u lam n → (Γ((d + 1)/2) / π^((d + 1)/2)) * lam / (‖n‖² + lam²)^((d + 1)/2)`. -/
theorem tendsto_fapDensity_zero_drift (d : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (n : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun u : EuclideanSpace ℝ (Fin (d + 1)) ↦ fapDensity d u lam n) (𝓝[≠] 0)
      (𝓝 (Real.Gamma (((d : ℝ) + 1) / 2) / π ^ (((d : ℝ) + 1) / 2) *
        (lam / (‖n‖ ^ 2 + lam ^ 2) ^ (((d : ℝ) + 1) / 2)))) := by
  set ν : ℝ := ((d : ℝ) + 1) / 2
  have hν : 0 < ν := by dsimp [ν]; positivity
  set r : ℝ := √(‖n‖ ^ 2 + lam ^ 2)
  have hr : 0 < r := sqrt_pos.mpr (by positivity)
  have harg : Tendsto (fun u : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖u‖ * r) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun u : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖u‖ * r)
          (𝓝 0) (𝓝 (‖(0 : EuclideanSpace ℝ (Fin (d + 1)))‖ * r)) :=
        (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin (d + 1)))).mul_const r
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact mul_pos (norm_pos_iff.mpr hu) hr
  have hbessel := (Real.tendsto_rpow_mul_besselK_nhdsGT_zero hν).comp harg
  have hexp : Tendsto (fun u : EuclideanSpace ℝ (Fin (d + 1)) ↦
      Real.exp (⟪parallelPart u, n⟫_ℝ - verticalPart u * lam)) (𝓝[≠] 0) (𝓝 1) := by
    have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin (d + 1)) ↦
        Real.exp (⟪parallelPart u, n⟫_ℝ - verticalPart u * lam)) := by
      have hp : Continuous (parallelPart (d := d)) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
          (continuous_apply i.castSucc).comp (PiLp.continuous_ofLp 2 _))
      have hv : Continuous (verticalPart (d := d)) :=
        (continuous_apply (Fin.last d)).comp (PiLp.continuous_ofLp 2 _)
      exact Real.continuous_exp.comp ((hp.inner continuous_const).sub (hv.mul continuous_const))
    have h0 : Real.exp (⟪parallelPart (0 : EuclideanSpace ℝ (Fin (d + 1))), n⟫_ℝ -
        verticalPart (0 : EuclideanSpace ℝ (Fin (d + 1))) * lam) = 1 := by simp
    exact h0 ▸ (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcomb := (hbessel.mul hexp).const_mul (2 * lam / ((2 * π) ^ ν * r ^ (2 * ν)))
  have htarget : 2 * lam / ((2 * π) ^ ν * r ^ (2 * ν)) * ((2 ^ (ν - 1) * Real.Gamma ν) * 1) =
      Real.Gamma ν / π ^ ν * (lam / (‖n‖ ^ 2 + lam ^ 2) ^ ν) := by
    have hr2 : r ^ (2 * ν) = (‖n‖ ^ 2 + lam ^ 2) ^ ν := by
      dsimp [r]
      rw [sqrt_eq_rpow, ← rpow_mul (by positivity : 0 ≤ ‖n‖ ^ 2 + lam ^ 2)]
      congr 1; ring
    have h2ν : (2 : ℝ) ^ ν = 2 * (2 : ℝ) ^ (ν - 1) := by
      conv_lhs => rw [show ν = 1 + (ν - 1) by ring]
      rw [rpow_add two_pos, rpow_one]
    rw [mul_rpow two_pos.le pi_pos.le, hr2, h2ν]
    field_simp [(rpow_pos_of_pos two_pos (ν - 1)).ne', (rpow_pos_of_pos pi_pos ν).ne',
      (rpow_pos_of_pos (by positivity : 0 < ‖n‖ ^ 2 + lam ^ 2) ν).ne']
  rw [← htarget]
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  dsimp only [Function.comp_def, fapDensity_def]
  change 2 * lam / ((2 * π) ^ ν * r ^ (2 * ν)) *
      (((‖u‖ * r) ^ ν * Real.besselK ν (‖u‖ * r)) *
        Real.exp (⟪parallelPart u, n⟫_ℝ - verticalPart u * lam)) =
    2 * lam * (‖u‖ ^ ν / (2 * π) ^ ν) *
      Real.exp (⟪parallelPart u, n⟫_ℝ - verticalPart u * lam) *
      (Real.besselK ν (‖u‖ * r) / r ^ ν)
  have hr2 : r ^ (2 * ν) = r ^ ν * r ^ ν := by rw [← rpow_add hr, two_mul]
  rw [mul_rpow hun.le hr.le, hr2]
  field_simp [(rpow_pos_of_pos hr ν).ne', (rpow_pos_of_pos (by positivity : 0 < 2 * π) ν).ne']

/-- First-passage vertical hitting-time kernel `h(τ; u_D, λ)` for 1D drifted Brownian motion
starting at `λ > 0` toward `0`, supported on `(0, ∞)`. -/
def hittingTimeKernel (uVert lam τ : ℝ) : ℝ :=
  Real.exp (-uVert * lam - uVert ^ 2 * τ / 2) * levyPDFReal 0 (lam ^ 2) τ

/-- Definitional unfolding of `hittingTimeKernel`. -/
theorem hittingTimeKernel_def (uVert lam τ : ℝ) :
    hittingTimeKernel uVert lam τ =
      Real.exp (-uVert * lam - uVert ^ 2 * τ / 2) * levyPDFReal 0 (lam ^ 2) τ := rfl

theorem hittingTimeKernel_nonneg (uVert lam τ : ℝ) : 0 ≤ hittingTimeKernel uVert lam τ :=
  mul_nonneg (exp_pos _).le (levyPDFReal_nonneg 0 (lam ^ 2) τ)

theorem hittingTimeKernel_of_nonpos {τ : ℝ} (hτ : τ ≤ 0) (uVert lam : ℝ) :
    hittingTimeKernel uVert lam τ = 0 := by
  rw [hittingTimeKernel_def, levyPDFReal_of_le hτ, mul_zero]

/-- For nonzero vertical drift `uVert ≠ 0` and `lam > 0`, `hittingTimeKernel` is
`exp (-(u_D + |u_D|) * λ)` times the inverse Gaussian density `IG(λ / |u_D|, λ²)`. -/
theorem hittingTimeKernel_eq_exp_mul_inverseGaussianPDFReal {uVert lam : ℝ}
    (hu : uVert ≠ 0) (hlam : 0 < lam) (τ : ℝ) :
    hittingTimeKernel uVert lam τ =
      Real.exp (-(uVert + |uVert|) * lam) *
        inverseGaussianPDFReal (lam / |uVert|) (lam ^ 2) τ := by
  have hau : 0 < |uVert| := abs_pos.mpr hu
  have hμ : 0 < lam / |uVert| := div_pos hlam hau
  have hig := inverseGaussianPDFReal_mul_exp_eq_levyPDFReal_mul_exp (lam := lam ^ 2) hμ 0 τ
  have h1 : lam ^ 2 / (lam / |uVert|) = |uVert| * lam := by field_simp [hlam.ne', hau.ne']
  have h2 : 0 - lam ^ 2 / (2 * (lam / |uVert|) ^ 2) = -(uVert ^ 2 / 2) := by
    have hsq : |uVert| ^ 2 = uVert ^ 2 := sq_abs uVert
    field_simp [hlam.ne', hau.ne']
    nlinarith [hsq]
  rw [zero_mul, exp_zero, mul_one, h1, h2] at hig
  rw [hig, hittingTimeKernel_def, ← mul_assoc, ← exp_add]
  have hexp : -(uVert + |uVert|) * lam + |uVert| * lam = -uVert * lam := by ring
  rw [hexp]
  have hexp2 : -uVert * lam - uVert ^ 2 * τ / 2 = -uVert * lam + -(uVert ^ 2 / 2) * τ := by ring
  rw [hexp2, exp_add]
  ring

theorem integrable_hittingTimeKernel (uVert : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (hittingTimeKernel uVert lam) volume := by
  by_cases hu : uVert = 0
  · subst hu
    have heq : hittingTimeKernel 0 lam = levyPDFReal 0 (lam ^ 2) := by
      ext τ; rw [hittingTimeKernel_def]; norm_num
    rw [heq]
    exact integrable_of_integral_eq_one (integral_levyPDFReal_eq_one (sq_pos_of_pos hlam) 0)
  · change Integrable (fun τ ↦ hittingTimeKernel uVert lam τ) volume
    simp_rw [hittingTimeKernel_eq_exp_mul_inverseGaussianPDFReal hu hlam]
    exact (integrable_inverseGaussianPDFReal _ _).const_mul _

theorem integral_hittingTimeKernel (uVert : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ τ : ℝ, hittingTimeKernel uVert lam τ = Real.exp (-(uVert + |uVert|) * lam) := by
  by_cases hu : uVert = 0
  · subst hu
    have heq : hittingTimeKernel 0 lam = levyPDFReal 0 (lam ^ 2) := by
      ext τ; rw [hittingTimeKernel_def]; norm_num
    rw [heq, integral_levyPDFReal_eq_one (sq_pos_of_pos hlam) 0]
    norm_num
  · simp_rw [hittingTimeKernel_eq_exp_mul_inverseGaussianPDFReal hu hlam]
    rw [integral_const_mul,
      integral_inverseGaussianPDFReal (div_pos hlam (abs_pos.mpr hu)) (sq_pos_of_pos hlam),
      mul_one]

/-- Hitting-time Gaussian mixture representation of `fapDensity`: integrating the planar Gaussian
kernel `isotropicGaussianPDF τ (n - τ • parallelPart u)` against `hittingTimeKernel` recovers
`fapDensity` via Basset's integral for `K_ν`. -/
theorem fapDensity_eq_hittingTime_mixture (d : ℕ) {u : EuclideanSpace ℝ (Fin (d + 1))} {lam : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (n : EuclideanSpace ℝ (Fin d)) :
    fapDensity d u lam n =
      ∫ τ : ℝ, hittingTimeKernel (verticalPart u) lam τ *
        isotropicGaussianPDF τ (n - τ • parallelPart u) := by
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set ν : ℝ := ((d : ℝ) + 1) / 2
  set r : ℝ := √(‖n‖ ^ 2 + lam ^ 2)
  have hr : 0 < r := sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = ‖n‖ ^ 2 + lam ^ 2 := sq_sqrt (by positivity)
  set b : ℝ := ‖u‖ / r
  have hb : 0 < b := div_pos hun hr
  have hsupp : (∫ τ : ℝ, hittingTimeKernel (verticalPart u) lam τ *
        isotropicGaussianPDF τ (n - τ • parallelPart u)) =
      ∫ τ in Ioi (0 : ℝ), hittingTimeKernel (verticalPart u) lam τ *
        isotropicGaussianPDF τ (n - τ • parallelPart u) := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ ↦ ?_
    rw [hittingTimeKernel_of_nonpos (not_lt.mp hτ), zero_mul]
  rw [hsupp]
  set g : ℝ → ℝ := fun w ↦ w ^ (-ν - 1) * Real.exp (-(‖u‖ * r / 2) * (w + w⁻¹))
  have hpoint : EqOn (fun τ : ℝ ↦ hittingTimeKernel (verticalPart u) lam τ *
        isotropicGaussianPDF τ (n - τ • parallelPart u))
      (fun τ : ℝ ↦ lam * (‖u‖ ^ ν / ((2 * π) ^ ν * r ^ ν)) *
        Real.exp (⟪parallelPart u, n⟫_ℝ - verticalPart u * lam) * (b * g (b * τ))) (Ioi 0) := by
    intro τ hτ
    have hτ' : 0 < τ := hτ
    change hittingTimeKernel (verticalPart u) lam τ *
        isotropicGaussianPDF τ (n - τ • parallelPart u) =
      lam * (‖u‖ ^ ν / ((2 * π) ^ ν * r ^ ν)) *
        Real.exp (⟪parallelPart u, n⟫_ℝ - verticalPart u * lam) * (b * g (b * τ))
    rw [hittingTimeKernel_def, levyPDFReal_of_lt hτ', sub_zero, isotropicGaussianPDF_apply hτ']
    have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by simp
    rw [hfin]
    have hsqrt_lam : √(lam ^ 2 / (2 * π)) = lam * (2 * π) ^ (-(1 / 2 : ℝ)) := by
      rw [sqrt_div (by positivity), sqrt_sq hlam.le, div_eq_mul_inv, sqrt_eq_rpow,
        rpow_neg (by positivity)]
    have h2pi_tau : (2 * π * τ) ^ (-(d : ℝ) / 2) =
        (2 * π) ^ (-(d : ℝ) / 2) * τ ^ (-(d : ℝ) / 2) := by
      rw [mul_rpow (by positivity) hτ'.le]
    have h2pi_comb : (2 * π) ^ (-(1 / 2 : ℝ)) * (2 * π) ^ (-(d : ℝ) / 2) =
        ((2 * π) ^ ν)⁻¹ := by
      rw [← rpow_add (by positivity : 0 < 2 * π), ← rpow_neg (by positivity : 0 ≤ 2 * π)]
      congr 1; dsimp [ν]; ring
    have htau_comb : τ ^ (-(3 / 2 : ℝ)) * τ ^ (-(d : ℝ) / 2) = τ ^ (-ν - 1) := by
      rw [← rpow_add hτ']; congr 1; dsimp [ν]; ring
    have hbtau : (b * τ) ^ (-ν - 1) = b ^ (-ν - 1) * τ ^ (-ν - 1) :=
      mul_rpow hb.le hτ'.le
    have hb_pow : (‖u‖ ^ ν / ((2 * π) ^ ν * r ^ ν)) * b * b ^ (-ν - 1) = ((2 * π) ^ ν)⁻¹ := by
      have hbν : b ^ ν = ‖u‖ ^ ν / r ^ ν := div_rpow hun.le hr.le ν
      have hb1 : b ^ ν * b * b ^ (-ν - 1) = 1 := by
        have : b ^ ν * b = b ^ (ν + 1) := by rw [rpow_add hb, rpow_one]
        rw [this, ← rpow_add hb, show ν + 1 + (-ν - 1) = 0 by ring, rpow_zero]
      calc (‖u‖ ^ ν / ((2 * π) ^ ν * r ^ ν)) * b * b ^ (-ν - 1)
          = ((2 * π) ^ ν)⁻¹ * (b ^ ν * b * b ^ (-ν - 1)) := by rw [hbν]; ring
        _ = ((2 * π) ^ ν)⁻¹ := by rw [hb1, mul_one]
    have hexp_eq : (-verticalPart u * lam - verticalPart u ^ 2 * τ / 2) + (-lam ^ 2 / (2 * τ)) +
          (-‖n - τ • parallelPart u‖ ^ 2 / (2 * τ)) =
        (⟪parallelPart u, n⟫_ℝ - verticalPart u * lam) +
          (-(‖u‖ * r / 2) * (b * τ + (b * τ)⁻¹)) := by
      have hnorm_sub : ‖n - τ • parallelPart u‖ ^ 2 =
          ‖n‖ ^ 2 - 2 * τ * ⟪parallelPart u, n⟫_ℝ + τ ^ 2 * ‖parallelPart u‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right, real_inner_comm]
        ring
      have hu_norm : ‖u‖ ^ 2 = ‖parallelPart u‖ ^ 2 + verticalPart u ^ 2 :=
        norm_sq_eq_parallelPart_add_verticalPart u
      dsimp only [b]
      rw [hnorm_sub]
      field_simp [hτ'.ne', hun.ne', hr.ne']
      rw [hr_sq, hu_norm]
      ring
    dsimp only [g]
    rw [hsqrt_lam, h2pi_tau, hbtau]
    have hexp_lhs : Real.exp (-verticalPart u * lam - verticalPart u ^ 2 * τ / 2) *
        (lam * (2 * π) ^ (-(1 / 2 : ℝ)) * τ ^ (-(3 / 2 : ℝ)) * Real.exp (-lam ^ 2 / (2 * τ))) *
        ((2 * π) ^ (-(d : ℝ) / 2) * τ ^ (-(d : ℝ) / 2) *
          Real.exp (-‖n - τ • parallelPart u‖ ^ 2 / (2 * τ))) =
        lam * ((2 * π) ^ (-(1 / 2 : ℝ)) * (2 * π) ^ (-(d : ℝ) / 2)) *
          (τ ^ (-(3 / 2 : ℝ)) * τ ^ (-(d : ℝ) / 2)) *
          (Real.exp (-verticalPart u * lam - verticalPart u ^ 2 * τ / 2) *
            Real.exp (-lam ^ 2 / (2 * τ)) *
            Real.exp (-‖n - τ • parallelPart u‖ ^ 2 / (2 * τ))) := by ring
    rw [hexp_lhs, h2pi_comb, htau_comb, ← exp_add, ← exp_add, hexp_eq, exp_add]
    calc lam * ((2 * π) ^ ν)⁻¹ * τ ^ (-ν - 1) *
          (Real.exp (⟪parallelPart u, n⟫_ℝ - verticalPart u * lam) *
            Real.exp (-(‖u‖ * r / 2) * (b * τ + (b * τ)⁻¹)))
        = lam * (((‖u‖ ^ ν / ((2 * π) ^ ν * r ^ ν)) * b * b ^ (-ν - 1))) * τ ^ (-ν - 1) *
          (Real.exp (⟪parallelPart u, n⟫_ℝ - verticalPart u * lam) *
            Real.exp (-(‖u‖ * r / 2) * (b * τ + (b * τ)⁻¹))) := by rw [hb_pow]
      _ = lam * (‖u‖ ^ ν / ((2 * π) ^ ν * r ^ ν)) *
          Real.exp (⟪parallelPart u, n⟫_ℝ - verticalPart u * lam) *
          (b * (b ^ (-ν - 1) * τ ^ (-ν - 1) *
            Real.exp (-(‖u‖ * r / 2) * (b * τ + (b * τ)⁻¹)))) := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul]
  have hsub : (∫ τ in Ioi (0 : ℝ), b * g (b * τ)) = ∫ w in Ioi (0 : ℝ), g w := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi' g 0 hb
    simp only [mul_zero, smul_eq_mul] at hcomp
    rw [← integral_const_mul] at hcomp
    exact hcomp
  rw [hsub]
  have hbasset : (∫ w in Ioi (0 : ℝ), g w) = 2 * Real.besselK ν (‖u‖ * r) := by
    have hb1 := Real.besselK_eq_basset_integral (-ν) (mul_pos hun hr)
    rw [Real.besselK_neg_left] at hb1
    dsimp [g]
    linarith
  rw [hbasset, fapDensity_def]
  dsimp [ν, r]
  ring

/-- Inverse-Gaussian scale-mixture representation of `vdfapPDF`: `N` has the law of `√T Z` where
`T ~ IG(λ / |u|, λ²)` is independent of `Z ~ N(0, I_d)`. -/
theorem vdfapPDF_eq_inverseGaussian_mixture (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (n : EuclideanSpace ℝ (Fin d)) :
    vdfapPDF d u lam n =
      ∫ τ : ℝ, inverseGaussianPDFReal (lam / |u|) (lam ^ 2) τ * isotropicGaussianPDF τ n := by
  have hneg : -|u| ≤ 0 := neg_nonpos.mpr (abs_nonneg u)
  have hne : -|u| ≠ 0 := neg_ne_zero.mpr (abs_ne_zero.mpr hu)
  have hvec_ne : verticalDriftVec d (-|u|) ≠ 0 := by
    intro h0
    have := congrArg norm h0
    simp [hu] at this
  have h1 := vdfapPDF_eq_fapDensity d hneg hne hlam n
  rw [vdfapPDF_neg_drift, vdfapPDF_abs_drift] at h1
  rw [h1, fapDensity_eq_hittingTime_mixture d hvec_ne hlam n]
  congr 1; ext τ
  rw [verticalPart_verticalDriftVec, parallelPart_verticalDriftVec, smul_zero, sub_zero,
    hittingTimeKernel_eq_exp_mul_inverseGaussianPDFReal hne hlam τ]
  simp [abs_neg, abs_abs]

private lemma measurable_uncurry_shiftedGaussian {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      isotropicGaussianPDF p.1 (p.2 - p.1 • v)) := by
  have hpos : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (2 * π * p.1) ^ (-(d : ℝ) / 2) * Real.exp (-‖p.2 - p.1 • v‖ ^ 2 / (2 * p.1))) := by
    refine Measurable.mul ?_ ?_
    · exact ((measurable_const.mul measurable_fst).pow_const _)
    · refine Real.measurable_exp.comp ?_
      exact ((measurable_snd.sub (measurable_fst.smul measurable_const)).norm.pow_const 2).neg.div
        (measurable_const.mul measurable_fst)
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ isotropicGaussianPDF p.1 (p.2 - p.1 • v)) =
      (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d)))).piecewise
        (fun p ↦ (2 * π * p.1) ^ (-(d : ℝ) / 2) * Real.exp (-‖p.2 - p.1 • v‖ ^ 2 / (2 * p.1)))
        0 := by
    ext ⟨τ, n⟩
    by_cases hτ : 0 < τ
    · have hm : (τ, n) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) := ⟨hτ, trivial⟩
      simp [Set.piecewise_eq_of_mem _ _ _ hm, isotropicGaussianPDF_apply hτ]
    · have hm : (τ, n) ∉ Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) :=
        fun h ↦ hτ h.1
      rw [Set.piecewise_eq_of_notMem _ _ _ hm, isotropicGaussianPDF_of_nonpos (not_lt.mp hτ)]
      rfl
  rw [heq]
  exact Measurable.piecewise (measurableSet_Ioi.prod MeasurableSet.univ) hpos measurable_const

private lemma integrable_hittingTime_prod (d : ℕ) (u : EuclideanSpace ℝ (Fin (d + 1)))
    {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      hittingTimeKernel (verticalPart u) lam p.1 *
        isotropicGaussianPDF p.1 (p.2 - p.1 • parallelPart u)) (volume.prod volume) := by
  have hmeas_ht : Measurable (hittingTimeKernel (verticalPart u) lam) := by
    rw [funext (hittingTimeKernel_def (verticalPart u) lam)]
    exact (Real.measurable_exp.comp
      (measurable_const.sub ((measurable_const.mul measurable_id).div_const 2))).mul
      (measurable_levyPDFReal 0 (lam ^ 2))
  have hmeas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      hittingTimeKernel (verticalPart u) lam p.1 *
        isotropicGaussianPDF p.1 (p.2 - p.1 • parallelPart u)) :=
    (hmeas_ht.comp measurable_fst).mul (measurable_uncurry_shiftedGaussian (parallelPart u))
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun τ ↦
      ((integrable_isotropicGaussianPDF τ).comp_sub_right (τ • parallelPart u)).const_mul
        (hittingTimeKernel (verticalPart u) lam τ), ?_⟩
  have hnorm_eq : (fun τ : ℝ ↦ ∫ n : EuclideanSpace ℝ (Fin d),
      ‖hittingTimeKernel (verticalPart u) lam τ *
        isotropicGaussianPDF τ (n - τ • parallelPart u)‖) =
      hittingTimeKernel (verticalPart u) lam := by
    ext τ
    simp_rw [Real.norm_of_nonneg (mul_nonneg (hittingTimeKernel_nonneg _ _ _)
      (isotropicGaussianPDF_nonneg _ _))]
    by_cases hτ : 0 < τ
    · rw [integral_const_mul, integral_sub_right_eq_self (isotropicGaussianPDF τ),
        integral_isotropicGaussianPDF hτ, mul_one]
    · simp [hittingTimeKernel_of_nonpos (not_lt.mp hτ)]
  rw [hnorm_eq]; exact integrable_hittingTimeKernel (verticalPart u) hlam

/-- `fapDensity d u lam` is Lebesgue integrable on `ℝ^d` for every `u ≠ 0` and `lam > 0`. -/
theorem integrable_fapDensity (d : ℕ) {u : EuclideanSpace ℝ (Fin (d + 1))} {lam : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) :
    Integrable (fapDensity d u lam) volume := by
  rw [funext (fapDensity_eq_hittingTime_mixture d hu hlam)]
  exact (integrable_hittingTime_prod d u hlam).integral_prod_right

/-- Exact total mass of the general FAP kernel over `ℝ^d`:
`∫ n, fapDensity d u lam n = exp (-(u_D + |u_D|) * lam)`.
In particular, the integral equals `1` when `u_D ≤ 0` and `exp (-2 u_D lam) < 1` when `u_D > 0`
(because particles drifting away from the receiver escape to `+∞` with positive probability). -/
theorem integral_fapDensity (d : ℕ) {u : EuclideanSpace ℝ (Fin (d + 1))} {lam : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) :
    ∫ n : EuclideanSpace ℝ (Fin d), fapDensity d u lam n =
      Real.exp (-(verticalPart u + |verticalPart u|) * lam) := by
  simp_rw [fapDensity_eq_hittingTime_mixture d hu hlam]
  rw [← integral_integral_swap (integrable_hittingTime_prod d u hlam)]
  have hinner : (fun τ : ℝ ↦ ∫ n : EuclideanSpace ℝ (Fin d),
      hittingTimeKernel (verticalPart u) lam τ *
        isotropicGaussianPDF τ (n - τ • parallelPart u)) =
      hittingTimeKernel (verticalPart u) lam := by
    ext τ; by_cases hτ : 0 < τ
    · rw [integral_const_mul, integral_sub_right_eq_self (isotropicGaussianPDF τ),
        integral_isotropicGaussianPDF hτ, mul_one]
    · simp [hittingTimeKernel_of_nonpos (not_lt.mp hτ)]
  rw [hinner, integral_hittingTimeKernel (verticalPart u) hlam]

/-- Sharp probability-density characterization for the general FAP kernel: for `u ≠ 0` and
`lam > 0`, `fapDensity d u lam` is a valid probability density on `ℝ^d` if and only if the vertical
drift points toward or parallel to the receiver (`verticalPart u ≤ 0`). -/
theorem isProbabilityDensity_fapDensity_iff (d : ℕ) {u : EuclideanSpace ℝ (Fin (d + 1))}
    {lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    IsProbabilityDensity (fapDensity d u lam) ↔ verticalPart u ≤ 0 := by
  rw [isProbabilityDensity_iff]
  refine ⟨fun ⟨_, _, hint1⟩ ↦ ?_, fun hle ↦ ?_⟩
  · rw [integral_fapDensity d hu hlam, Real.exp_eq_one_iff, mul_eq_zero] at hint1
    rcases hint1 with hsum | hlam0
    · by_contra hgt; push Not at hgt
      have habs : |verticalPart u| = verticalPart u := abs_of_pos hgt
      linarith
    · exact absurd hlam0 hlam.ne'
  · refine ⟨fun n ↦ (fapDensity_pos d hu hlam n).le, integrable_fapDensity d hu hlam, ?_⟩
    rw [integral_fapDensity d hu hlam, abs_of_nonpos hle]; simp

/-- Concrete 2D (`d = 1`, `D = 2`) counterexample to unqualified probability normalization of
`fapDensity` when vertical drift points away from the receiver (`u = [0, 1]ᵀ`, `lam = 1`). -/
theorem not_isProbabilityDensity_fapDensity_outward_one :
    ¬ IsProbabilityDensity (fapDensity 1 (verticalDriftVec 1 1) 1) := by
  have hu : verticalDriftVec 1 1 ≠ 0 := fun h0 ↦ by have := congrArg norm h0; simp at this
  rw [isProbabilityDensity_fapDensity_iff 1 hu one_pos, verticalPart_verticalDriftVec]; norm_num

/-- Concrete 3D (`d = 2`, `D = 3`) counterexample to unqualified probability normalization of
`fapDensity` when vertical drift points away from the receiver (`u = [0, 0, 1]ᵀ`, `lam = 1`). -/
theorem not_isProbabilityDensity_fapDensity_outward_two :
    ¬ IsProbabilityDensity (fapDensity 2 (verticalDriftVec 2 1) 1) := by
  have hu : verticalDriftVec 2 1 ≠ 0 := fun h0 ↦ by have := congrArg norm h0; simp at this
  rw [isProbabilityDensity_fapDensity_iff 2 hu one_pos, verticalPart_verticalDriftVec]; norm_num

/-- `vdfapPDF d u lam` is Lebesgue integrable on `ℝ^d` for `u ≠ 0` and `lam > 0`. -/
theorem integrable_vdfapPDF (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    Integrable (vdfapPDF d u lam) volume := by
  have hvec_ne : verticalDriftVec d (-|u|) ≠ 0 := fun h0 ↦ by
    have := congrArg norm h0; simp [hu] at this
  have heq : vdfapPDF d u lam = fapDensity d (verticalDriftVec d (-|u|)) lam := by
    ext n; simpa using vdfapPDF_eq_fapDensity d (u := -|u|) (neg_nonpos.mpr (abs_nonneg u))
      (neg_ne_zero.mpr (abs_ne_zero.mpr hu)) hlam n
  rw [heq]; exact integrable_fapDensity d hvec_ne hlam

/-- `vdfapPDF d u lam` integrates to `1` over `ℝ^d` for `u ≠ 0` and `lam > 0`. -/
theorem integral_vdfapPDF (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    ∫ n : EuclideanSpace ℝ (Fin d), vdfapPDF d u lam n = 1 := by
  have hvec_ne : verticalDriftVec d (-|u|) ≠ 0 := fun h0 ↦ by
    have := congrArg norm h0; simp [hu] at this
  have heq : vdfapPDF d u lam = fapDensity d (verticalDriftVec d (-|u|)) lam := by
    ext n; simpa using vdfapPDF_eq_fapDensity d (u := -|u|) (neg_nonpos.mpr (abs_nonneg u))
      (neg_ne_zero.mpr (abs_ne_zero.mpr hu)) hlam n
  rw [heq, integral_fapDensity d hvec_ne hlam, verticalPart_verticalDriftVec]
  simp [abs_neg, abs_abs]

/-- `vdfapPDF d u lam` is a genuine probability density on `EuclideanSpace ℝ (Fin d)` for `u ≠ 0`
and `lam > 0`. -/
theorem isProbabilityDensity_vdfapPDF (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    IsProbabilityDensity (vdfapPDF d u lam) :=
  isProbabilityDensity_iff.mpr
    ⟨vdfapPDF_nonneg d hu hlam, integrable_vdfapPDF d hu hlam, integral_vdfapPDF d hu hlam⟩

/-- Probability measure of `d`-dimensional VDFAP noise on `EuclideanSpace ℝ (Fin d)` with density
`vdfapPDF d u lam`. -/
def vdfapMeasure (d : ℕ) (u lam : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun n ↦ ENNReal.ofReal (vdfapPDF d u lam n)

/-- Definitional unfolding of `vdfapMeasure`. -/
theorem vdfapMeasure_def (d : ℕ) (u lam : ℝ) :
    vdfapMeasure d u lam = volume.withDensity fun n ↦ ENNReal.ofReal (vdfapPDF d u lam n) := rfl

/-- `vdfapMeasure d u lam` is a probability measure whenever `u ≠ 0` and `lam > 0`. -/
theorem isProbabilityMeasure_vdfapMeasure (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    IsProbabilityMeasure (vdfapMeasure d u lam) :=
  (isProbabilityDensity_vdfapPDF d hu hlam).isProbabilityMeasure_withDensity

end FAPDistributions

end Papers.arxiv_2306_08353
end
