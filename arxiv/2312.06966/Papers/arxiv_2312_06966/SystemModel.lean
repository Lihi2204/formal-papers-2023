module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoli Xu, Yong Zeng, "How Much Data is
   Needed for Channel Knowledge Map Construction?", arXiv:2312.06966 (v1),
   https://arxiv.org/abs/2312.06966. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_06966/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# System Model and Model-Based Spatial Channel Gain Prediction

This module formalizes the spatial geometry, three-component wireless channel gain model, and
linear minimum mean square error (MMSE) spatial channel prediction framework from Section II and
Section III-A of *How Much Data is Needed for Channel Knowledge Map Construction?* by Xiaoli Xu
and Yong Zeng (`arXiv:2312.06966v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_06966.Location`: two-dimensional Euclidean plane $\mathbb{R}^2$ representing
  transceiver coordinates relative to the base station at the origin.
* `Papers.arxiv_2312_06966.cellSquare`: the square macro-cell region
  $\mathcal{A} = [-D/2, D/2]^2 \subset \mathbb{R}^2$ of side length $D$, together with its area
  `cellArea` and Lebesgue volume theorem `volume_real_cellSquare`.
* `Papers.arxiv_2312_06966.randomSampleCount` and `Papers.arxiv_2312_06966.gridSampleCount`:
  spatial sample counts $\lambda D^2$ and $(D/d)^2$ for random and grid channel gain maps.
* `Papers.arxiv_2312_06966.spatialAMSE`: spatial average mean square error
  $\frac{1}{|\mathcal{A}|} \int_{\mathbf{q} \in \mathcal{A}}
  (\Upsilon_{\mathrm{dB}}(\mathbf{q}) - \tilde{\Upsilon}_{\mathrm{dB}}(\mathbf{q}))^2 \,
  \mathrm{d}\mathcal{A}$.
* `Papers.arxiv_2312_06966.linearChannelGain`, `Papers.arxiv_2312_06966.toDecibel`,
  `Papers.arxiv_2312_06966.pathLossDb`, and `Papers.arxiv_2312_06966.channelGainDb`:
  multiplicative and decibel wireless channel gain decompositions into deterministic path loss,
  correlated shadowing, and small-scale multipath fading.
* `Papers.arxiv_2312_06966.shadowingCorr`: Gudmundson exponential spatial correlation function
  $\varepsilon(h) = \alpha \exp(-h/\beta)$.
* `Papers.arxiv_2312_06966.distDbVec`, `Papers.arxiv_2312_06966.corrVec`,
  `Papers.arxiv_2312_06966.corrMatrix`, and `Papers.arxiv_2312_06966.obsCovMatrix`:
  the distance regressor vector $\mathbf{h}$, target-to-sample correlation vector
  $\phi_Q(\mathbf{q})$, sample correlation matrix $\mathbf{R}_Q$, and regularized observation
  covariance matrix $\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k}$.
* `Papers.arxiv_2312_06966.estShadowing`, `Papers.arxiv_2312_06966.estChannelGainDb`, and
  `Papers.arxiv_2312_06966.predictionMSE`: the $k$-nearest-neighbor linear MMSE shadowing
  estimator $\tilde{v}(\mathbf{q})$, channel gain predictor
  $\tilde{\Upsilon}_{\mathrm{dB}}(\mathbf{q})$, and analytical MMSE formula
  $\xi_{\mathrm{dB}}(\mathbf{q}) = \alpha + \sigma^2 -
  \phi_Q^T(\mathbf{q})(\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k})^{-1}\phi_Q(\mathbf{q})$.
* `Papers.arxiv_2312_06966.expected_sq_err_linear_estimator`,
  `Papers.arxiv_2312_06966.expected_sq_err_eq_predictionMSE_add_quadForm`, and
  `Papers.arxiv_2312_06966.expected_sq_err_mmse_eq_predictionMSE`: second-moment derivation and
  quadratic optimality of the linear MMSE spatial predictor.

## Source correspondence

* Section II (System Model): macro-cell square domain `cellSquare`, sample counts
  `randomSampleCount` and `gridSampleCount`, and spatial average mean square error `spatialAMSE`.
* Section III (CGM-based Channel Prediction with Known Parameters): channel gain decomposition
  `linearChannelGain` and `channelGainDb`, and Gudmundson exponential shadowing correlation
  `shadowingCorr`.
* Section III-A (Spatial Prediction of Channel Gain): $k$-nearest-neighbor MMSE shadowing
  prediction `estShadowing`, channel gain prediction `estChannelGainDb`, and prediction mean
  square error `predictionMSE`.
* Section V (Numerical Results): benchmark parameter configuration `benchmarkNPL`, `benchmarkKdB`,
  `benchmarkAlpha`, `benchmarkBeta`, and `benchmarkSigmaSq`.
-/

@[expose] public section

namespace Papers.arxiv_2312_06966

open MeasureTheory Matrix
open scoped BigOperators Matrix

/-! ### Section II: Spatial carrier, cell geometry, and spatial AMSE -/

/-- A point $\mathbf{q} \in \mathbb{R}^2$ in the two-dimensional horizontal plane, where the base
station is located at the origin $0$. -/
abbrev Location : Type := EuclideanSpace ℝ (Fin 2)

/-- The square macro-cell service region $\mathcal{A} = [-D/2, D/2]^2 \subset \mathbb{R}^2$ of side
length $D$ centered at the base station at the origin. -/
def cellSquare (D : ℝ) : Set Location :=
  {q : Location | |q 0| ≤ D / 2 ∧ |q 1| ≤ D / 2}

/-- The Euclidean area $|\mathcal{A}| = D^2$ of a square macro-cell of side length $D$. -/
def cellArea (D : ℝ) : ℝ := D ^ 2

@[simp, grind =]
theorem mem_cellSquare_iff (D : ℝ) (q : Location) :
    q ∈ cellSquare D ↔ |q 0| ≤ D / 2 ∧ |q 1| ≤ D / 2 := Iff.rfl

theorem mem_cellSquare_iff_Icc (D : ℝ) (q : Location) :
    q ∈ cellSquare D ↔
      q 0 ∈ Set.Icc (-D / 2) (D / 2) ∧ q 1 ∈ Set.Icc (-D / 2) (D / 2) := by
  rw [mem_cellSquare_iff, Set.mem_Icc, Set.mem_Icc, neg_div, abs_le, abs_le]

@[grind =]
theorem cellArea_def (D : ℝ) : cellArea D = D ^ 2 := rfl

@[simp]
theorem cellArea_nonneg (D : ℝ) : 0 ≤ cellArea D := sq_nonneg D

theorem cellArea_pos {D : ℝ} (hD : 0 < D) : 0 < cellArea D := sq_pos_of_pos hD

/-- The base station at the origin belongs to the cell square $\mathcal{A}$ whenever $0 \le D$. -/
theorem zero_mem_cellSquare {D : ℝ} (hD : 0 ≤ D) : (0 : Location) ∈ cellSquare D := by
  have hD2 : 0 ≤ D / 2 := by linarith
  simp [cellSquare, hD2]

/-- The macro-cell square $\mathcal{A}$ is nonempty whenever $0 \le D$. -/
theorem cellSquare_nonempty {D : ℝ} (hD : 0 ≤ D) : (cellSquare D).Nonempty :=
  ⟨0, zero_mem_cellSquare hD⟩

/-- Larger side length yields a larger macro-cell square. -/
theorem cellSquare_mono {D₁ D₂ : ℝ} (h : D₁ ≤ D₂) : cellSquare D₁ ⊆ cellSquare D₂ := by
  intro q hq
  rw [mem_cellSquare_iff] at hq ⊢
  exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

private theorem cellSquare_eq_preimage_pi_Icc (D : ℝ) :
    cellSquare D =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹'
        Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (-D / 2) (D / 2)) := by
  ext q
  simp only [mem_cellSquare_iff_Icc, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
    forall_true_left, Fin.forall_fin_two]

/-- The macro-cell square $\mathcal{A}$ is a closed subset of $\mathbb{R}^2$. -/
theorem isClosed_cellSquare (D : ℝ) : IsClosed (cellSquare D) := by
  have h0 : Continuous fun q : Location ↦ |q 0| :=
    continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have h1 : Continuous fun q : Location ↦ |q 1| :=
    continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  exact (isClosed_le h0 continuous_const).inter (isClosed_le h1 continuous_const)

/-- Every point $\mathbf{q} \in \mathcal{A}$ has Euclidean distance at most $\frac{\sqrt{2}}{2} D$
from the base station at the origin. -/
theorem norm_le_of_mem_cellSquare {D : ℝ} {q : Location} (hD : 0 ≤ D) (hq : q ∈ cellSquare D) :
    ‖q‖ ≤ Real.sqrt 2 * (D / 2) := by
  rw [mem_cellSquare_iff] at hq
  have hD2 : 0 ≤ D / 2 := by linarith
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : ‖q 0‖ ^ 2 ≤ (D / 2) ^ 2 := by
    rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (q 0), hq.1]
  have h1 : ‖q 1‖ ^ 2 ≤ (D / 2) ^ 2 := by
    rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (q 1), hq.2]
  calc
    Real.sqrt (‖q 0‖ ^ 2 + ‖q 1‖ ^ 2) ≤ Real.sqrt (2 * (D / 2) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt 2 * Real.sqrt ((D / 2) ^ 2) := Real.sqrt_mul (by norm_num) ((D / 2) ^ 2)
    _ = Real.sqrt 2 * (D / 2) := by rw [Real.sqrt_sq hD2]

/-- The macro-cell square $\mathcal{A}$ is bounded in $\mathbb{R}^2$. -/
theorem isBounded_cellSquare (D : ℝ) : Bornology.IsBounded (cellSquare D) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Location)]
  refine ⟨Real.sqrt 2 * (|D| / 2), fun q hq ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_of_mem_cellSquare (abs_nonneg D) (cellSquare_mono (le_abs_self D) hq)

/-- The macro-cell square $\mathcal{A}$ is compact in $\mathbb{R}^2$. -/
@[simp]
theorem isCompact_cellSquare (D : ℝ) : IsCompact (cellSquare D) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_cellSquare D) (isBounded_cellSquare D)

/-- The macro-cell square $\mathcal{A}$ is Lebesgue measurable. -/
@[simp]
theorem measurableSet_cellSquare (D : ℝ) : MeasurableSet (cellSquare D) :=
  (isClosed_cellSquare D).measurableSet

/-- The Lebesgue measure of the macro-cell square $\mathcal{A}$ is $\mathrm{ofReal}(D^2)$ for
$0 \le D$. -/
theorem volume_cellSquare {D : ℝ} (hD : 0 ≤ D) :
    volume (cellSquare D) = ENNReal.ofReal (D ^ 2) := by
  rw [cellSquare_eq_preimage_pi_Icc,
    (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ : Fin 2 ↦ measurableSet_Icc).nullMeasurableSet,
    volume_pi_pi]
  simp only [Fin.prod_univ_two, Real.volume_Icc]
  have hsub : D / 2 - -D / 2 = D := by ring
  rw [hsub, ← ENNReal.ofReal_mul hD, sq]

/-- The real-valued Lebesgue area $|\mathcal{A}|$ of the macro-cell square is $D^2$ whenever
$0 \le D$. -/
@[simp]
theorem volume_real_cellSquare {D : ℝ} (hD : 0 ≤ D) :
    volume.real (cellSquare D) = D ^ 2 := by
  rw [Measure.real, volume_cellSquare hD, ENNReal.toReal_ofReal (sq_nonneg D)]

/-- The real-valued Lebesgue area of `cellSquare D` agrees with `cellArea D` for $0 \le D$. -/
theorem volume_real_cellSquare_eq_cellArea {D : ℝ} (hD : 0 ≤ D) :
    volume.real (cellSquare D) = cellArea D :=
  volume_real_cellSquare hD

/-- The expected number of measurement points $\lambda D^2$ in a random channel gain map
$\mathcal{M}_r$ constructed from a homogeneous Poisson point process of spatial density $\lambda$
over a square cell of side length $D$. -/
def randomSampleCount (lam D : ℝ) : ℝ := lam * D ^ 2

/-- The number of measurement points $(D/d)^2$ in a grid channel gain map $\mathcal{M}_g$ with
grid spacing $d$ over a square cell of side length $D$. -/
noncomputable def gridSampleCount (D d : ℝ) : ℝ := (D / d) ^ 2

@[grind =]
theorem randomSampleCount_def (lam D : ℝ) : randomSampleCount lam D = lam * D ^ 2 := rfl

@[grind =]
theorem gridSampleCount_def (D d : ℝ) : gridSampleCount D d = (D / d) ^ 2 := rfl

theorem randomSampleCount_eq_mul_cellArea (lam D : ℝ) :
    randomSampleCount lam D = lam * cellArea D := rfl

theorem randomSampleCount_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (D : ℝ) :
    0 ≤ randomSampleCount lam D :=
  mul_nonneg hlam (sq_nonneg D)

theorem randomSampleCount_pos {lam D : ℝ} (hlam : 0 < lam) (hD : 0 < D) :
    0 < randomSampleCount lam D :=
  mul_pos hlam (sq_pos_of_pos hD)

@[simp]
theorem gridSampleCount_nonneg (D d : ℝ) : 0 ≤ gridSampleCount D d :=
  sq_nonneg (D / d)

theorem gridSampleCount_pos {D d : ℝ} (hD : 0 < D) (hd : 0 < d) :
    0 < gridSampleCount D d :=
  sq_pos_of_pos (div_pos hD hd)

/-- Under the equal-density calibration $\lambda = 1 / d^2$ (or $d = 1 / \sqrt{\lambda}$) with
$d \ne 0$, the random CGM sample count $\lambda D^2$ equals the grid CGM sample count $(D/d)^2$. -/
theorem randomSampleCount_inv_sq_eq_gridSampleCount {D d : ℝ} (hd : d ≠ 0) :
    randomSampleCount (1 / d ^ 2) D = gridSampleCount D d := by
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  apply mul_right_cancel₀ hd2
  calc
    randomSampleCount (1 / d ^ 2) D * d ^ 2 = (1 / d ^ 2 * d ^ 2) * D ^ 2 := by
      simp only [randomSampleCount_def]; ring
    _ = D ^ 2 := by rw [one_div_mul_cancel hd2, one_mul]
    _ = (D / d) ^ 2 * d ^ 2 := by rw [div_pow, div_mul_cancel₀ _ hd2]
    _ = gridSampleCount D d * d ^ 2 := rfl

theorem randomSampleCount_eq_gridSampleCount_of_eq_inv_sq {lam D d : ℝ} (hd : d ≠ 0)
    (hlam : lam = 1 / d ^ 2) :
    randomSampleCount lam D = gridSampleCount D d := by
  rw [hlam]
  exact randomSampleCount_inv_sq_eq_gridSampleCount hd

/-- The spatial average mean square error (AMSE) of a channel gain predictor
$\tilde{\Upsilon}_{\mathrm{dB}}$ relative to the true channel gain $\Upsilon_{\mathrm{dB}}$ over a
region $\mathcal{A} \subset \mathbb{R}^2$:
$$\mathrm{AMSE} = \frac{1}{|\mathcal{A}|} \int_{\mathbf{q} \in \mathcal{A}}
  \left(\Upsilon_{\mathrm{dB}}(\mathbf{q}) - \tilde{\Upsilon}_{\mathrm{dB}}(\mathbf{q})\right)^2
  \mathrm{d}\mathcal{A}.$$ -/
noncomputable def spatialAMSE (A : Set Location) (upsilon upsilonHat : Location → ℝ) : ℝ :=
  (1 / volume.real A) * ∫ q in A, (upsilon q - upsilonHat q) ^ 2

@[grind =]
theorem spatialAMSE_def (A : Set Location) (upsilon upsilonHat : Location → ℝ) :
    spatialAMSE A upsilon upsilonHat =
      (1 / volume.real A) * ∫ q in A, (upsilon q - upsilonHat q) ^ 2 := rfl

/-- The spatial AMSE of a perfect predictor
($\tilde{\Upsilon}_{\mathrm{dB}} = \Upsilon_{\mathrm{dB}}$) vanishes identically. -/
@[simp]
theorem spatialAMSE_self (A : Set Location) (upsilon : Location → ℝ) :
    spatialAMSE A upsilon upsilon = 0 := by
  simp [spatialAMSE]

/-- The spatial AMSE is always nonnegative. -/
theorem spatialAMSE_nonneg (A : Set Location) (upsilon upsilonHat : Location → ℝ) :
    0 ≤ spatialAMSE A upsilon upsilonHat := by
  unfold spatialAMSE
  exact mul_nonneg (one_div_nonneg.mpr ENNReal.toReal_nonneg)
    (integral_nonneg fun q ↦ sq_nonneg (upsilon q - upsilonHat q))

/-- The spatial AMSE is symmetric in the true and predicted channel gain maps. -/
theorem spatialAMSE_comm (A : Set Location) (upsilon upsilonHat : Location → ℝ) :
    spatialAMSE A upsilon upsilonHat = spatialAMSE A upsilonHat upsilon := by
  unfold spatialAMSE
  have hfun : (fun q ↦ (upsilon q - upsilonHat q) ^ 2) =
      (fun q ↦ (upsilonHat q - upsilon q) ^ 2) := by ext q; ring
  rw [hfun]

/-- When the pointwise squared prediction error $(\Upsilon_{\mathrm{dB}}(\mathbf{q}) -
\tilde{\Upsilon}_{\mathrm{dB}}(\mathbf{q}))^2$ is constant equal to $c$ on a measurable region
$\mathcal{A}$ of positive finite area, the spatial AMSE equals $c$. -/
theorem spatialAMSE_of_const_sq_err {A : Set Location} {upsilon upsilonHat : Location → ℝ} {c : ℝ}
    (hAm : MeasurableSet A) (hA : 0 < volume.real A)
    (hc : ∀ q ∈ A, (upsilon q - upsilonHat q) ^ 2 = c) :
    spatialAMSE A upsilon upsilonHat = c := by
  unfold spatialAMSE
  rw [setIntegral_congr_fun hAm hc, setIntegral_const, smul_eq_mul, one_div]
  exact inv_mul_cancel_left₀ (ne_of_gt hA) c

/-- Over the macro-cell square $\mathcal{A}$ of positive side length $D > 0$, a constant squared
prediction error $c$ integrates to $\mathrm{AMSE} = c$. -/
theorem spatialAMSE_cellSquare_of_const_sq_err {D : ℝ} {upsilon upsilonHat : Location → ℝ} {c : ℝ}
    (hD : 0 < D) (hc : ∀ q ∈ cellSquare D, (upsilon q - upsilonHat q) ^ 2 = c) :
    spatialAMSE (cellSquare D) upsilon upsilonHat = c := by
  refine spatialAMSE_of_const_sq_err (measurableSet_cellSquare D) ?_ hc
  rw [volume_real_cellSquare (le_of_lt hD)]
  exact sq_pos_of_pos hD

/-! ### Section III: Three-component wireless channel gain model and Gudmundson shadowing -/

/-- Multiplicative linear-scale wireless channel gain
$\Upsilon(\mathbf{q}) = \Upsilon_{\mathrm{PL}}(\mathbf{q}) \Upsilon_{\mathrm{SH}}(\mathbf{q})
\Upsilon_{\mathrm{MP}}(\mathbf{q})$ combining path loss, shadowing, and multipath fading. -/
def linearChannelGain (upsilonPL upsilonSH upsilonMP : Location → ℝ) (q : Location) : ℝ :=
  upsilonPL q * upsilonSH q * upsilonMP q

/-- Conversion of a positive linear-scale power gain $x$ to decibels:
$x_{\mathrm{dB}} = 10 \log_{10}(x)$. -/
noncomputable def toDecibel (x : ℝ) : ℝ := 10 * Real.logb 10 x

@[grind =]
theorem linearChannelGain_def (upsilonPL upsilonSH upsilonMP : Location → ℝ) (q : Location) :
    linearChannelGain upsilonPL upsilonSH upsilonMP q =
      upsilonPL q * upsilonSH q * upsilonMP q := rfl

@[grind =]
theorem toDecibel_def (x : ℝ) : toDecibel x = 10 * Real.logb 10 x := rfl

@[simp]
theorem toDecibel_one : toDecibel 1 = 0 := by simp [toDecibel]

@[simp]
theorem toDecibel_ten : toDecibel 10 = 10 := by
  unfold toDecibel
  rw [Real.logb_self_eq_one (by norm_num), mul_one]

/-- Decibel conversion turns multiplication of nonzero gains into addition. -/
theorem toDecibel_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    toDecibel (x * y) = toDecibel x + toDecibel y := by
  unfold toDecibel; rw [Real.logb_mul hx hy]; ring

/-- Decibel conversion turns real powers of positive gains into scalar multiplication. -/
theorem toDecibel_rpow {x : ℝ} (hx : 0 < x) (p : ℝ) :
    toDecibel (x ^ p) = p * toDecibel x := by
  unfold toDecibel; rw [Real.logb_rpow_eq_mul_logb_of_pos hx]; ring

/-- Positivity of the linear channel gain when all three multiplicative factors are positive. -/
theorem linearChannelGain_pos {upsilonPL upsilonSH upsilonMP : Location → ℝ} {q : Location}
    (hPL : 0 < upsilonPL q) (hSH : 0 < upsilonSH q) (hMP : 0 < upsilonMP q) :
    0 < linearChannelGain upsilonPL upsilonSH upsilonMP q :=
  mul_pos (mul_pos hPL hSH) hMP

/-- In decibels, the multiplicative three-component channel gain
$\Upsilon(\mathbf{q}) = \Upsilon_{\mathrm{PL}}(\mathbf{q}) \Upsilon_{\mathrm{SH}}(\mathbf{q})
\Upsilon_{\mathrm{MP}}(\mathbf{q})$ decomposes into the sum of the decibel path loss, shadowing,
and multipath fading components. -/
theorem toDecibel_linearChannelGain {upsilonPL upsilonSH upsilonMP : Location → ℝ} {q : Location}
    (hPL : 0 < upsilonPL q) (hSH : 0 < upsilonSH q) (hMP : 0 < upsilonMP q) :
    toDecibel (linearChannelGain upsilonPL upsilonSH upsilonMP q) =
      toDecibel (upsilonPL q) + toDecibel (upsilonSH q) + toDecibel (upsilonMP q) := by
  unfold linearChannelGain
  rw [toDecibel_mul (ne_of_gt (mul_pos hPL hSH)) (ne_of_gt hMP),
    toDecibel_mul (ne_of_gt hPL) (ne_of_gt hSH)]

/-- Deterministic distance-dependent path loss in decibels:
$\Upsilon_{\mathrm{PL,dB}}(\mathbf{q}) = K_{\mathrm{dB}} -
10 n_{\mathrm{PL}} \log_{10}(\|\mathbf{q}\|)$, where $K_{\mathrm{dB}}$ is the path-loss intercept
and $n_{\mathrm{PL}}$ is the path-loss exponent. -/
noncomputable def pathLossDb (K_dB n_PL : ℝ) (q : Location) : ℝ :=
  K_dB - 10 * n_PL * Real.logb 10 ‖q‖

/-- Full wireless channel gain in decibels:
$$\Upsilon_{\mathrm{dB}}(\mathbf{q}) =
  K_{\mathrm{dB}} - 10 n_{\mathrm{PL}} \log_{10}(\|\mathbf{q}\|) +
  v(\mathbf{q}) + \omega(\mathbf{q}),$$
where $v(\mathbf{q})$ is the shadowing component and $\omega(\mathbf{q})$ is the multipath fading
component. -/
noncomputable def channelGainDb (K_dB n_PL : ℝ) (v omega : Location → ℝ) (q : Location) : ℝ :=
  K_dB - 10 * n_PL * Real.logb 10 ‖q‖ + v q + omega q

@[grind =]
theorem pathLossDb_def (K_dB n_PL : ℝ) (q : Location) :
    pathLossDb K_dB n_PL q = K_dB - 10 * n_PL * Real.logb 10 ‖q‖ := rfl

@[grind =]
theorem channelGainDb_def (K_dB n_PL : ℝ) (v omega : Location → ℝ) (q : Location) :
    channelGainDb K_dB n_PL v omega q =
      K_dB - 10 * n_PL * Real.logb 10 ‖q‖ + v q + omega q := rfl

/-- At unit reference distance $\|\mathbf{q}\| = 1$, the deterministic path loss in dB equals the
intercept $K_{\mathrm{dB}}$. -/
@[simp]
theorem pathLossDb_at_unit_norm (K_dB n_PL : ℝ) {q : Location} (hq : ‖q‖ = 1) :
    pathLossDb K_dB n_PL q = K_dB := by
  simp [pathLossDb, hq]

/-- If the linear-scale path-loss factor is $\Upsilon_{\mathrm{PL}}(\mathbf{q}) =
10^{K_{\mathrm{dB}} / 10} \|\mathbf{q}\|^{-n_{\mathrm{PL}}}$ for $\mathbf{q} \ne 0$, its decibel
value equals `pathLossDb K_dB n_PL q`. -/
theorem toDecibel_powerLaw_pathLoss (K_dB n_PL : ℝ) {q : Location} (hq : q ≠ 0) :
    toDecibel ((10 : ℝ) ^ (K_dB / 10) * ‖q‖ ^ (-n_PL)) = pathLossDb K_dB n_PL q := by
  have h10 : (0 : ℝ) < (10 : ℝ) ^ (K_dB / 10) := Real.rpow_pos_of_pos (by norm_num) _
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hqr : 0 < ‖q‖ ^ (-n_PL) := Real.rpow_pos_of_pos hq_pos _
  rw [toDecibel_mul (ne_of_gt h10) (ne_of_gt hqr), toDecibel_rpow (by norm_num),
    toDecibel_rpow hq_pos, toDecibel_ten]
  unfold toDecibel pathLossDb
  ring

/-- The decibel channel gain decomposes as the deterministic path loss plus shadowing and multipath
fading. -/
theorem channelGainDb_eq_pathLossDb_add (K_dB n_PL : ℝ) (v omega : Location → ℝ) (q : Location) :
    channelGainDb K_dB n_PL v omega q = pathLossDb K_dB n_PL q + v q + omega q := rfl

/-- Subtracting the deterministic path loss from the measured channel gain isolates the composite
stochastic component $v(\mathbf{q}) + \omega(\mathbf{q})$. -/
@[simp]
theorem channelGainDb_sub_pathLossDb (K_dB n_PL : ℝ) (v omega : Location → ℝ) (q : Location) :
    channelGainDb K_dB n_PL v omega q - pathLossDb K_dB n_PL q = v q + omega q := by
  unfold channelGainDb pathLossDb; ring

/-- Gudmundson exponential spatial correlation function for large-scale shadowing:
$$\varepsilon(h) = \alpha \exp\left(-\frac{h}{\beta}\right),$$
where $\alpha$ is the shadowing variance, $h$ is the separation distance, and $\beta$ is the
shadowing correlation distance. -/
noncomputable def shadowingCorr (alpha beta h : ℝ) : ℝ :=
  alpha * Real.exp (-h / beta)

@[grind =]
theorem shadowingCorr_def (alpha beta h : ℝ) :
    shadowingCorr alpha beta h = alpha * Real.exp (-h / beta) := rfl

/-- At zero separation distance $h = 0$, the shadowing correlation equals the shadowing variance
$\alpha$. -/
@[simp]
theorem shadowingCorr_zero (alpha beta : ℝ) : shadowingCorr alpha beta 0 = alpha := by
  simp [shadowingCorr]

/-- For nonnegative shadowing variance $\alpha \ge 0$, the spatial correlation $\varepsilon(h)$ is
nonnegative for all $h$. -/
theorem shadowingCorr_nonneg {alpha : ℝ} (halpha : 0 ≤ alpha) (beta h : ℝ) :
    0 ≤ shadowingCorr alpha beta h :=
  mul_nonneg halpha (Real.exp_nonneg _)

/-- For positive shadowing variance $\alpha > 0$, the spatial correlation $\varepsilon(h)$ is
strictly positive for all $h$. -/
theorem shadowingCorr_pos {alpha : ℝ} (halpha : 0 < alpha) (beta h : ℝ) :
    0 < shadowingCorr alpha beta h :=
  mul_pos halpha (Real.exp_pos _)

/-- The Gudmundson shadowing correlation is decreasing in the separation distance $h$ when
$\alpha \ge 0$ and $\beta > 0$. -/
theorem shadowingCorr_le_shadowingCorr {alpha beta h₁ h₂ : ℝ} (halpha : 0 ≤ alpha)
    (hbeta : 0 < beta) (h : h₁ ≤ h₂) :
    shadowingCorr alpha beta h₂ ≤ shadowingCorr alpha beta h₁ := by
  unfold shadowingCorr
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) halpha
  exact div_le_div_of_nonneg_right (neg_le_neg h) (le_of_lt hbeta)

/-- The Gudmundson shadowing correlation function is antitone on $\mathbb{R}$ for $\alpha \ge 0$
and $\beta > 0$. -/
theorem shadowingCorr_antitone {alpha beta : ℝ} (halpha : 0 ≤ alpha) (hbeta : 0 < beta) :
    Antitone (shadowingCorr alpha beta) :=
  fun _ _ h ↦ shadowingCorr_le_shadowingCorr halpha hbeta h

/-- For nonnegative separation distance $h \ge 0$, positive correlation distance $\beta > 0$, and
nonnegative variance $\alpha \ge 0$, the shadowing correlation is bounded above by $\alpha$. -/
theorem shadowingCorr_le_alpha {alpha beta h : ℝ} (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (hh : 0 ≤ h) :
    shadowingCorr alpha beta h ≤ alpha := by
  simpa only [shadowingCorr_zero] using shadowingCorr_le_shadowingCorr halpha hbeta hh

/-- The pairwise shadowing correlation between two locations $\mathbf{q}_1$ and $\mathbf{q}_2$ is
symmetric. -/
theorem shadowingCorr_dist_comm (alpha beta : ℝ) (q₁ q₂ : Location) :
    shadowingCorr alpha beta ‖q₁ - q₂‖ = shadowingCorr alpha beta ‖q₂ - q₁‖ := by
  rw [norm_sub_rev]

/-! ### Section III-A: Model-based linear MMSE spatial channel prediction -/

/-- The $k$-dimensional distance regressor vector
$\mathbf{h} = [-10 \log_{10}(\|\mathbf{q}_1\|), \dots, -10 \log_{10}(\|\mathbf{q}_k\|)]^T$ for $k$
neighboring sample locations $\mathcal{Q}_k = \{\mathbf{q}_1, \dots, \mathbf{q}_k\}$. -/
noncomputable def distDbVec {k : ℕ} (Q : Fin k → Location) (i : Fin k) : ℝ :=
  -10 * Real.logb 10 ‖Q i‖

@[simp, grind =]
theorem distDbVec_apply {k : ℕ} (Q : Fin k → Location) (i : Fin k) :
    distDbVec Q i = -10 * Real.logb 10 ‖Q i‖ := rfl

/-- Combining the path-loss intercept $K_{\mathrm{dB}}$ and $n_{\mathrm{PL}} \mathbf{h}_i$ recovers
the deterministic path loss at the $i$-th sample location $\mathbf{q}_i$. -/
theorem add_mul_distDbVec_eq_pathLossDb (K_dB n_PL : ℝ) {k : ℕ} (Q : Fin k → Location)
    (i : Fin k) :
    K_dB + n_PL * distDbVec Q i = pathLossDb K_dB n_PL (Q i) := by
  unfold distDbVec pathLossDb; ring

/-- The target-to-sample shadowing correlation vector
$\phi_Q(\mathbf{q}) = [\varepsilon(\|\mathbf{q} - \mathbf{q}_1\|), \dots,
\varepsilon(\|\mathbf{q} - \mathbf{q}_k\|)]^T \in \mathbb{R}^k$. -/
noncomputable def corrVec {k : ℕ} (alpha beta : ℝ) (Q : Fin k → Location) (q : Location)
    (i : Fin k) : ℝ :=
  shadowingCorr alpha beta ‖q - Q i‖

@[simp, grind =]
theorem corrVec_apply {k : ℕ} (alpha beta : ℝ) (Q : Fin k → Location) (q : Location) (i : Fin k) :
    corrVec alpha beta Q q i = shadowingCorr alpha beta ‖q - Q i‖ := rfl

/-- When the target location coincides with the $i$-th sample location $\mathbf{q}_i$, the $i$-th
component of $\phi_Q(\mathbf{q}_i)$ equals $\alpha$. -/
theorem corrVec_self {k : ℕ} (alpha beta : ℝ) (Q : Fin k → Location) (i : Fin k) :
    corrVec alpha beta Q (Q i) i = alpha := by
  simp [corrVec]

/-- Each entry of the correlation vector $\phi_Q(\mathbf{q})$ lies in $[0, \alpha]$ whenever
$\alpha \ge 0$ and $\beta > 0$. -/
theorem corrVec_nonneg {k : ℕ} {alpha : ℝ} (halpha : 0 ≤ alpha) (beta : ℝ) (Q : Fin k → Location)
    (q : Location) (i : Fin k) :
    0 ≤ corrVec alpha beta Q q i :=
  shadowingCorr_nonneg halpha beta ‖q - Q i‖

theorem corrVec_le_alpha {k : ℕ} {alpha beta : ℝ} (halpha : 0 ≤ alpha) (hbeta : 0 < beta)
    (Q : Fin k → Location) (q : Location) (i : Fin k) :
    corrVec alpha beta Q q i ≤ alpha :=
  shadowingCorr_le_alpha halpha hbeta (norm_nonneg (q - Q i))

/-- The $k \times k$ sample-to-sample shadowing correlation matrix $\mathbf{R}_Q$ with entries
$[\mathbf{R}_Q]_{ij} = \varepsilon(\|\mathbf{q}_i - \mathbf{q}_j\|)$. -/
noncomputable def corrMatrix {k : ℕ} (alpha beta : ℝ) (Q : Fin k → Location) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ shadowingCorr alpha beta ‖Q i - Q j‖

@[simp, grind =]
theorem corrMatrix_apply {k : ℕ} (alpha beta : ℝ) (Q : Fin k → Location) (i j : Fin k) :
    corrMatrix alpha beta Q i j = shadowingCorr alpha beta ‖Q i - Q j‖ := rfl

/-- The $(i, j)$ entry of $\mathbf{R}_Q$ equals the $j$-th entry of the correlation vector
$\phi_Q(\mathbf{q}_i)$. -/
theorem corrMatrix_eq_corrVec {k : ℕ} (alpha beta : ℝ) (Q : Fin k → Location) (i j : Fin k) :
    corrMatrix alpha beta Q i j = corrVec alpha beta Q (Q i) j := rfl

/-- Symmetry of the entries of the shadowing correlation matrix $\mathbf{R}_Q$. -/
theorem corrMatrix_symm_entry {k : ℕ} (alpha beta : ℝ) (Q : Fin k → Location) (i j : Fin k) :
    corrMatrix alpha beta Q i j = corrMatrix alpha beta Q j i := by
  simp only [corrMatrix_apply, shadowingCorr_dist_comm]

/-- The shadowing correlation matrix $\mathbf{R}_Q$ is symmetric. -/
theorem corrMatrix_isSymm {k : ℕ} (alpha beta : ℝ) (Q : Fin k → Location) :
    (corrMatrix alpha beta Q).IsSymm := by
  ext i j; exact corrMatrix_symm_entry alpha beta Q j i

@[simp]
theorem corrMatrix_transpose {k : ℕ} (alpha beta : ℝ) (Q : Fin k → Location) :
    (corrMatrix alpha beta Q)ᵀ = corrMatrix alpha beta Q :=
  corrMatrix_isSymm alpha beta Q

/-- Every diagonal entry of $\mathbf{R}_Q$ equals the shadowing variance $\alpha$. -/
theorem corrMatrix_diag {k : ℕ} (alpha beta : ℝ) (Q : Fin k → Location) (i : Fin k) :
    corrMatrix alpha beta Q i i = alpha := by
  simp [corrMatrix]

/-- The regularized observation covariance matrix
$\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k} \in \mathbb{R}^{k \times k}$ of the path-loss
subtracted measurements $v(\mathbf{q}_i) + \omega(\mathbf{q}_i)$. -/
noncomputable def obsCovMatrix {k : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin k → Location) :
    Matrix (Fin k) (Fin k) ℝ :=
  corrMatrix alpha beta Q + sigmaSq • (1 : Matrix (Fin k) (Fin k) ℝ)

@[grind =]
theorem obsCovMatrix_def {k : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin k → Location) :
    obsCovMatrix alpha beta sigmaSq Q =
      corrMatrix alpha beta Q + sigmaSq • (1 : Matrix (Fin k) (Fin k) ℝ) := rfl

theorem obsCovMatrix_apply {k : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin k → Location) (i j : Fin k) :
    obsCovMatrix alpha beta sigmaSq Q i j =
      shadowingCorr alpha beta ‖Q i - Q j‖ + sigmaSq * (1 : Matrix (Fin k) (Fin k) ℝ) i j := rfl

/-- The observation covariance matrix $\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k}$ is
symmetric. -/
theorem obsCovMatrix_isSymm {k : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin k → Location) :
    (obsCovMatrix alpha beta sigmaSq Q).IsSymm :=
  (corrMatrix_isSymm alpha beta Q).add (isSymm_one.smul sigmaSq)

@[simp]
theorem obsCovMatrix_transpose {k : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin k → Location) :
    (obsCovMatrix alpha beta sigmaSq Q)ᵀ = obsCovMatrix alpha beta sigmaSq Q :=
  obsCovMatrix_isSymm alpha beta sigmaSq Q

/-- The inverse of the symmetric observation covariance matrix
$\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k}$ is also symmetric. -/
theorem obsCovMatrix_inv_isSymm {k : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin k → Location) :
    (obsCovMatrix alpha beta sigmaSq Q)⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, obsCovMatrix_transpose]

@[simp]
theorem obsCovMatrix_inv_transpose {k : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin k → Location) :
    ((obsCovMatrix alpha beta sigmaSq Q)⁻¹)ᵀ = (obsCovMatrix alpha beta sigmaSq Q)⁻¹ :=
  obsCovMatrix_inv_isSymm alpha beta sigmaSq Q

/-- Every diagonal entry of $\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k}$ equals the total
single-sample variance $\alpha + \sigma^2$. -/
@[simp]
theorem obsCovMatrix_diag {k : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin k → Location) (i : Fin k) :
    obsCovMatrix alpha beta sigmaSq Q i i = alpha + sigmaSq := by
  simp [obsCovMatrix]

/-- Off-diagonal entries ($i \ne j$) of $\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k}$ equal the
pairwise shadowing correlation $\varepsilon(\|\mathbf{q}_i - \mathbf{q}_j\|)$. -/
theorem obsCovMatrix_offDiag {k : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin k → Location)
    {i j : Fin k} (hij : i ≠ j) :
    obsCovMatrix alpha beta sigmaSq Q i j = shadowingCorr alpha beta ‖Q i - Q j‖ := by
  simp [obsCovMatrix, Matrix.one_apply_ne hij]

/-- The linear MMSE spatial predictor weight vector
$\mathbf{w}(\mathbf{q}) = (\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k})^{-1} \phi_Q(\mathbf{q})
\in \mathbb{R}^k$. -/
noncomputable def mmseWeightVec {k : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin k → Location)
    (q : Location) : Fin k → ℝ :=
  (obsCovMatrix alpha beta sigmaSq Q)⁻¹ *ᵥ corrVec alpha beta Q q

@[grind =]
theorem mmseWeightVec_def {k : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin k → Location) (q : Location) :
    mmseWeightVec alpha beta sigmaSq Q q =
      (obsCovMatrix alpha beta sigmaSq Q)⁻¹ *ᵥ corrVec alpha beta Q q := rfl

/-- When $\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k}$ is invertible, the MMSE weight vector
$\mathbf{w}(\mathbf{q})$ satisfies the normal equation
$(\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k}) \mathbf{w}(\mathbf{q}) = \phi_Q(\mathbf{q})$. -/
theorem obsCovMatrix_mulVec_mmseWeightVec {k : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin k → Location)
    (q : Location) (hInv : IsUnit (obsCovMatrix alpha beta sigmaSq Q).det) :
    obsCovMatrix alpha beta sigmaSq Q *ᵥ mmseWeightVec alpha beta sigmaSq Q q =
      corrVec alpha beta Q q := by
  unfold mmseWeightVec
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hInv, Matrix.one_mulVec]

/-- The model-based linear MMSE shadowing estimator at target location $\mathbf{q}$ from $k$
neighboring CGM measurements $\mathbf{y}_Q = [\Upsilon_{\mathrm{dB}}(\mathbf{q}_1), \dots,
\Upsilon_{\mathrm{dB}}(\mathbf{q}_k)]^T$:
$$\tilde{v}(\mathbf{q}) = \phi_Q^T(\mathbf{q})
  (\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k})^{-1}
  (\mathbf{y}_Q - K_{\mathrm{dB}} - n_{\mathrm{PL}} \mathbf{h}).$$ -/
noncomputable def estShadowing {k : ℕ} (K_dB n_PL alpha beta sigmaSq : ℝ) (Q : Fin k → Location)
    (y_Q : Fin k → ℝ) (q : Location) : ℝ :=
  corrVec alpha beta Q q ⬝ᵥ
    ((obsCovMatrix alpha beta sigmaSq Q)⁻¹ *ᵥ
      fun i ↦ y_Q i - K_dB - n_PL * distDbVec Q i)

@[grind =]
theorem estShadowing_def {k : ℕ} (K_dB n_PL alpha beta sigmaSq : ℝ) (Q : Fin k → Location)
    (y_Q : Fin k → ℝ) (q : Location) :
    estShadowing K_dB n_PL alpha beta sigmaSq Q y_Q q =
      corrVec alpha beta Q q ⬝ᵥ
        ((obsCovMatrix alpha beta sigmaSq Q)⁻¹ *ᵥ
          fun i ↦ y_Q i - K_dB - n_PL * distDbVec Q i) := rfl

/-- By symmetry of $(\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k})^{-1}$, the MMSE shadowing
estimator is the inner product of `mmseWeightVec` with the path-loss residual vector. -/
theorem estShadowing_eq_mmseWeightVec_dotProduct {k : ℕ} (K_dB n_PL alpha beta sigmaSq : ℝ)
    (Q : Fin k → Location) (y_Q : Fin k → ℝ) (q : Location) :
    estShadowing K_dB n_PL alpha beta sigmaSq Q y_Q q =
      mmseWeightVec alpha beta sigmaSq Q q ⬝ᵥ
        fun i ↦ y_Q i - K_dB - n_PL * distDbVec Q i := by
  unfold estShadowing mmseWeightVec
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, obsCovMatrix_inv_transpose]

/-- The model-based estimated channel gain in decibels at target location $\mathbf{q}$:
$$\tilde{\Upsilon}_{\mathrm{dB}}(\mathbf{q}) =
  K_{\mathrm{dB}} - 10 n_{\mathrm{PL}} \log_{10}(\|\mathbf{q}\|) + \tilde{v}(\mathbf{q}).$$ -/
noncomputable def estChannelGainDb {k : ℕ} (K_dB n_PL alpha beta sigmaSq : ℝ)
    (Q : Fin k → Location) (y_Q : Fin k → ℝ) (q : Location) : ℝ :=
  K_dB - 10 * n_PL * Real.logb 10 ‖q‖ + estShadowing K_dB n_PL alpha beta sigmaSq Q y_Q q

@[grind =]
theorem estChannelGainDb_def {k : ℕ} (K_dB n_PL alpha beta sigmaSq : ℝ) (Q : Fin k → Location)
    (y_Q : Fin k → ℝ) (q : Location) :
    estChannelGainDb K_dB n_PL alpha beta sigmaSq Q y_Q q =
      K_dB - 10 * n_PL * Real.logb 10 ‖q‖ + estShadowing K_dB n_PL alpha beta sigmaSq Q y_Q q :=
  rfl

/-- The estimated channel gain decomposes as the deterministic path loss at $\mathbf{q}$ plus the
estimated shadowing $\tilde{v}(\mathbf{q})$. -/
theorem estChannelGainDb_eq_pathLossDb_add_estShadowing {k : ℕ} (K_dB n_PL alpha beta sigmaSq : ℝ)
    (Q : Fin k → Location) (y_Q : Fin k → ℝ) (q : Location) :
    estChannelGainDb K_dB n_PL alpha beta sigmaSq Q y_Q q =
      pathLossDb K_dB n_PL q + estShadowing K_dB n_PL alpha beta sigmaSq Q y_Q q := rfl

/-- When the CGM measurements $\mathbf{y}_Q$ are generated by the channel gain model with known
path-loss parameters $(K_{\mathrm{dB}}, n_{\mathrm{PL}})$, the $i$-th path-loss residual
$y_{Q,i} - K_{\mathrm{dB}} - n_{\mathrm{PL}} h_i$ equals
$v(\mathbf{q}_i) + \omega(\mathbf{q}_i)$. -/
theorem obs_residual_eq_shadowing_add_fading (K_dB n_PL : ℝ) (v omega : Location → ℝ) {k : ℕ}
    (Q : Fin k → Location) (i : Fin k) :
    channelGainDb K_dB n_PL v omega (Q i) - K_dB - n_PL * distDbVec Q i =
      v (Q i) + omega (Q i) := by
  unfold channelGainDb distDbVec; ring

/-- When evaluated on true CGM measurements $y_{Q,i} = \Upsilon_{\mathrm{dB}}(\mathbf{q}_i)$ with
known parameters, the MMSE shadowing estimator depends only on the sample shadowing plus multipath
fading values $v(\mathbf{q}_i) + \omega(\mathbf{q}_i)$. -/
theorem estShadowing_on_channelGainDb {k : ℕ} (K_dB n_PL alpha beta sigmaSq : ℝ)
    (v omega : Location → ℝ) (Q : Fin k → Location) (q : Location) :
    estShadowing K_dB n_PL alpha beta sigmaSq Q
        (fun i ↦ channelGainDb K_dB n_PL v omega (Q i)) q =
      corrVec alpha beta Q q ⬝ᵥ
        ((obsCovMatrix alpha beta sigmaSq Q)⁻¹ *ᵥ fun i ↦ v (Q i) + omega (Q i)) := by
  unfold estShadowing
  congr 2; ext i
  exact obs_residual_eq_shadowing_add_fading K_dB n_PL v omega Q i

/-- With known path-loss parameters $(K_{\mathrm{dB}}, n_{\mathrm{PL}})$, the deterministic path
loss cancels identically from the channel gain prediction error:
$\Upsilon_{\mathrm{dB}}(\mathbf{q}) - \tilde{\Upsilon}_{\mathrm{dB}}(\mathbf{q}) =
v(\mathbf{q}) + \omega(\mathbf{q}) - \tilde{v}(\mathbf{q})$. -/
theorem channelGainDb_sub_estChannelGainDb {k : ℕ} (K_dB n_PL alpha beta sigmaSq : ℝ)
    (v omega : Location → ℝ) (Q : Fin k → Location) (y_Q : Fin k → ℝ) (q : Location) :
    channelGainDb K_dB n_PL v omega q -
        estChannelGainDb K_dB n_PL alpha beta sigmaSq Q y_Q q =
      v q + omega q - estShadowing K_dB n_PL alpha beta sigmaSq Q y_Q q := by
  unfold channelGainDb estChannelGainDb; ring

/-- On true CGM measurements $y_{Q,i} = \Upsilon_{\mathrm{dB}}(\mathbf{q}_i)$, the channel gain
prediction error equals $v(\mathbf{q}) + \omega(\mathbf{q}) -
\mathbf{w}(\mathbf{q})^T (\mathbf{v}_Q + \boldsymbol{\omega}_Q)$. -/
theorem channelGainDb_sub_estChannelGainDb_eq_mmse_residual {k : ℕ}
    (K_dB n_PL alpha beta sigmaSq : ℝ) (v omega : Location → ℝ) (Q : Fin k → Location)
    (q : Location) :
    channelGainDb K_dB n_PL v omega q -
        estChannelGainDb K_dB n_PL alpha beta sigmaSq Q
          (fun i ↦ channelGainDb K_dB n_PL v omega (Q i)) q =
      v q + omega q -
        mmseWeightVec alpha beta sigmaSq Q q ⬝ᵥ fun i ↦ v (Q i) + omega (Q i) := by
  rw [channelGainDb_sub_estChannelGainDb, estShadowing_eq_mmseWeightVec_dotProduct]
  congr 2; ext i
  exact obs_residual_eq_shadowing_add_fading K_dB n_PL v omega Q i

/-- Analytical minimum mean square prediction error (MMSE) at target location $\mathbf{q}$ using
$k$ neighboring CGM sample locations $\mathcal{Q}_k$:
$$\xi_{\mathrm{dB}}(\mathbf{q}) = \alpha + \sigma^2 -
  \phi_Q^T(\mathbf{q}) (\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k})^{-1}
  \phi_Q(\mathbf{q}).$$ -/
noncomputable def predictionMSE {k : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin k → Location)
    (q : Location) : ℝ :=
  alpha + sigmaSq -
    corrVec alpha beta Q q ⬝ᵥ ((obsCovMatrix alpha beta sigmaSq Q)⁻¹ *ᵥ corrVec alpha beta Q q)

@[grind =]
theorem predictionMSE_def {k : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin k → Location) (q : Location) :
    predictionMSE alpha beta sigmaSq Q q =
      alpha + sigmaSq -
        corrVec alpha beta Q q ⬝ᵥ
          ((obsCovMatrix alpha beta sigmaSq Q)⁻¹ *ᵥ corrVec alpha beta Q q) := rfl

/-- The analytical prediction MSE in terms of the MMSE weight vector $\mathbf{w}(\mathbf{q})$. -/
theorem predictionMSE_eq_sub_dotProduct_mmseWeightVec {k : ℕ} (alpha beta sigmaSq : ℝ)
    (Q : Fin k → Location) (q : Location) :
    predictionMSE alpha beta sigmaSq Q q =
      alpha + sigmaSq - corrVec alpha beta Q q ⬝ᵥ mmseWeightVec alpha beta sigmaSq Q q := rfl

/-- When $k = 0$ (no neighboring CGM measurements are used for online prediction, so only the
deterministic path loss is predicted), the shadowing estimate is zero and the prediction MSE
reduces to the unconditioned variance $\alpha + \sigma^2$. -/
@[simp]
theorem estShadowing_fin_zero (K_dB n_PL alpha beta sigmaSq : ℝ) (Q : Fin 0 → Location)
    (y_Q : Fin 0 → ℝ) (q : Location) :
    estShadowing K_dB n_PL alpha beta sigmaSq Q y_Q q = 0 := by
  simp [estShadowing]

@[simp]
theorem predictionMSE_fin_zero (alpha beta sigmaSq : ℝ) (Q : Fin 0 → Location) (q : Location) :
    predictionMSE alpha beta sigmaSq Q q = alpha + sigmaSq := by
  simp [predictionMSE]

/-! ### Second-moment derivation and quadratic optimality of the linear MMSE predictor -/

/-- The quadratic mean square prediction error functional
$\mathcal{J}(\mathbf{u}) = \alpha + \sigma^2 - 2 \mathbf{u}^T \phi_Q(\mathbf{q}) +
\mathbf{u}^T (\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k}) \mathbf{u}$ of an arbitrary linear
estimator $\mathbf{u}^T (\mathbf{v}_Q + \boldsymbol{\omega}_Q)$ with weight vector
$\mathbf{u} \in \mathbb{R}^k$. -/
noncomputable def linearEstimatorMSE {k : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin k → Location)
    (q : Location) (u : Fin k → ℝ) : ℝ :=
  alpha + sigmaSq - 2 * (u ⬝ᵥ corrVec alpha beta Q q) +
    u ⬝ᵥ (obsCovMatrix alpha beta sigmaSq Q *ᵥ u)

@[grind =]
theorem linearEstimatorMSE_def {k : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin k → Location)
    (q : Location) (u : Fin k → ℝ) :
    linearEstimatorMSE alpha beta sigmaSq Q q u =
      alpha + sigmaSq - 2 * (u ⬝ᵥ corrVec alpha beta Q q) +
        u ⬝ᵥ (obsCovMatrix alpha beta sigmaSq Q *ᵥ u) := rfl

/-- At $\mathbf{u} = 0$ (predicting path loss only), the linear estimator MSE equals the prior
variance $\alpha + \sigma^2$. -/
@[simp]
theorem linearEstimatorMSE_zero {k : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin k → Location)
    (q : Location) :
    linearEstimatorMSE alpha beta sigmaSq Q q 0 = alpha + sigmaSq := by
  simp [linearEstimatorMSE]

/-- When $\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k}$ is invertible, the quadratic form of the
MMSE weight vector $\mathbf{w} = (\mathbf{R}_Q + \sigma^2 \mathbf{I})^{-1} \phi_Q(\mathbf{q})$
satisfies $\mathbf{w}^T (\mathbf{R}_Q + \sigma^2 \mathbf{I}) \mathbf{w} =
\phi_Q(\mathbf{q})^T \mathbf{w}$. -/
theorem mmseWeightVec_quadForm_eq {k : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin k → Location)
    (q : Location) (hInv : IsUnit (obsCovMatrix alpha beta sigmaSq Q).det) :
    mmseWeightVec alpha beta sigmaSq Q q ⬝ᵥ
        (obsCovMatrix alpha beta sigmaSq Q *ᵥ mmseWeightVec alpha beta sigmaSq Q q) =
      corrVec alpha beta Q q ⬝ᵥ mmseWeightVec alpha beta sigmaSq Q q := by
  rw [obsCovMatrix_mulVec_mmseWeightVec alpha beta sigmaSq Q q hInv, dotProduct_comm]

/-- Evaluating the linear estimator MSE functional at the MMSE weight vector
$\mathbf{w}(\mathbf{q}) = (\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k})^{-1} \phi_Q(\mathbf{q})$
yields the analytical MMSE formula
$\xi_{\mathrm{dB}}(\mathbf{q}) = \alpha + \sigma^2 -
\phi_Q^T(\mathbf{q}) (\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k})^{-1} \phi_Q(\mathbf{q})$. -/
theorem linearEstimatorMSE_mmseWeightVec {k : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin k → Location)
    (q : Location) (hInv : IsUnit (obsCovMatrix alpha beta sigmaSq Q).det) :
    linearEstimatorMSE alpha beta sigmaSq Q q (mmseWeightVec alpha beta sigmaSq Q q) =
      predictionMSE alpha beta sigmaSq Q q := by
  unfold linearEstimatorMSE predictionMSE
  rw [mmseWeightVec_quadForm_eq alpha beta sigmaSq Q q hInv,
    dotProduct_comm (mmseWeightVec alpha beta sigmaSq Q q) (corrVec alpha beta Q q)]
  unfold mmseWeightVec; ring

/-- Completion-of-the-square identity for linear spatial channel prediction: for any weight vector
$\mathbf{u} \in \mathbb{R}^k$ and invertible covariance matrix
$\mathbf{M} = \mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k}$,
$$\mathcal{J}(\mathbf{u}) = \xi_{\mathrm{dB}}(\mathbf{q}) +
  (\mathbf{u} - \mathbf{w}(\mathbf{q}))^T
  (\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k})
  (\mathbf{u} - \mathbf{w}(\mathbf{q})).$$ -/
theorem linearEstimatorMSE_eq_predictionMSE_add_quadForm {k : ℕ} (alpha beta sigmaSq : ℝ)
    (Q : Fin k → Location) (q : Location) (u : Fin k → ℝ)
    (hInv : IsUnit (obsCovMatrix alpha beta sigmaSq Q).det) :
    linearEstimatorMSE alpha beta sigmaSq Q q u =
      predictionMSE alpha beta sigmaSq Q q +
        (u - mmseWeightVec alpha beta sigmaSq Q q) ⬝ᵥ
          (obsCovMatrix alpha beta sigmaSq Q *ᵥ (u - mmseWeightVec alpha beta sigmaSq Q q)) := by
  set M := obsCovMatrix alpha beta sigmaSq Q
  set w := mmseWeightVec alpha beta sigmaSq Q q
  set phi := corrVec alpha beta Q q
  have hMw : M *ᵥ w = phi := obsCovMatrix_mulVec_mmseWeightVec alpha beta sigmaSq Q q hInv
  have hSymm : u ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ (M *ᵥ u) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, obsCovMatrix_transpose,
      dotProduct_comm]
  have hexpand :
      (u - w) ⬝ᵥ (M *ᵥ (u - w)) = u ⬝ᵥ (M *ᵥ u) - 2 * (u ⬝ᵥ phi) + phi ⬝ᵥ w := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, ← hSymm, hMw,
      dotProduct_comm w phi]
    ring
  unfold linearEstimatorMSE predictionMSE
  change alpha + sigmaSq - 2 * (u ⬝ᵥ phi) + u ⬝ᵥ (M *ᵥ u) =
    alpha + sigmaSq - phi ⬝ᵥ w + (u - w) ⬝ᵥ (M *ᵥ (u - w))
  rw [hexpand]; ring

/-- When the observation covariance matrix $\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k}$ is
positive definite, the MMSE weight vector $\mathbf{w}(\mathbf{q})$ achieves the global minimum
`predictionMSE alpha beta sigmaSq Q q` over all linear estimators $\mathbf{u} \in \mathbb{R}^k$. -/
theorem predictionMSE_le_linearEstimatorMSE {k : ℕ} (alpha beta sigmaSq : ℝ)
    (Q : Fin k → Location) (q : Location) (u : Fin k → ℝ)
    (hPos : (obsCovMatrix alpha beta sigmaSq Q).PosDef) :
    predictionMSE alpha beta sigmaSq Q q ≤ linearEstimatorMSE alpha beta sigmaSq Q q u := by
  have hInv : IsUnit (obsCovMatrix alpha beta sigmaSq Q).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hPos.det_pos)
  rw [linearEstimatorMSE_eq_predictionMSE_add_quadForm alpha beta sigmaSq Q q u hInv]
  have hnn : 0 ≤ (u - mmseWeightVec alpha beta sigmaSq Q q) ⬝ᵥ
      (obsCovMatrix alpha beta sigmaSq Q *ᵥ (u - mmseWeightVec alpha beta sigmaSq Q q)) := by
    simpa using hPos.posSemidef.dotProduct_mulVec_nonneg (u - mmseWeightVec alpha beta sigmaSq Q q)
  linarith

/-- Strict optimality of the MMSE weight vector $\mathbf{w}(\mathbf{q})$ when the observation
covariance matrix $\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k}$ is positive definite: any
distinct weight vector $\mathbf{u} \ne \mathbf{w}(\mathbf{q})$ has strictly larger mean square
prediction error. -/
theorem predictionMSE_lt_linearEstimatorMSE_of_ne {k : ℕ} (alpha beta sigmaSq : ℝ)
    (Q : Fin k → Location) (q : Location) {u : Fin k → ℝ}
    (hPos : (obsCovMatrix alpha beta sigmaSq Q).PosDef)
    (hu : u ≠ mmseWeightVec alpha beta sigmaSq Q q) :
    predictionMSE alpha beta sigmaSq Q q < linearEstimatorMSE alpha beta sigmaSq Q q u := by
  have hInv : IsUnit (obsCovMatrix alpha beta sigmaSq Q).det :=
    isUnit_iff_ne_zero.mpr (ne_of_gt hPos.det_pos)
  rw [linearEstimatorMSE_eq_predictionMSE_add_quadForm alpha beta sigmaSq Q q u hInv]
  have hpos : 0 < (u - mmseWeightVec alpha beta sigmaSq Q q) ⬝ᵥ
      (obsCovMatrix alpha beta sigmaSq Q *ᵥ (u - mmseWeightVec alpha beta sigmaSq Q q)) := by
    simpa using hPos.dotProduct_mulVec_pos (sub_ne_zero.mpr hu)
  linarith

/-- When the observation covariance matrix $\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k}$ is
positive definite, the analytical MMSE is at most the prior variance $\alpha + \sigma^2$ achieved
by predicting deterministic path loss alone ($\mathbf{u} = 0$). -/
theorem predictionMSE_le_alpha_add_sigmaSq {k : ℕ} (alpha beta sigmaSq : ℝ)
    (Q : Fin k → Location) (q : Location)
    (hPos : (obsCovMatrix alpha beta sigmaSq Q).PosDef) :
    predictionMSE alpha beta sigmaSq Q q ≤ alpha + sigmaSq := by
  simpa only [linearEstimatorMSE_zero] using
    predictionMSE_le_linearEstimatorMSE alpha beta sigmaSq Q q 0 hPos

/-- Pointwise algebraic expansion of the squared residual of a linear estimator
$e - \sum_i u_i z_i$:
$$(e - \sum_i u_i z_i)^2 = e^2 - 2 \sum_i u_i (e z_i) + \sum_i \sum_j u_i u_j (z_i z_j).$$ -/
theorem sq_sub_linear_combination_eq {k : ℕ} (e : ℝ) (z u : Fin k → ℝ) :
    (e - ∑ i : Fin k, u i * z i) ^ 2 =
      e ^ 2 - 2 * ∑ i : Fin k, u i * (e * z i) +
        ∑ i : Fin k, ∑ j : Fin k, u i * u j * (z i * z j) := by
  have h1 : 2 * e * ∑ i : Fin k, u i * z i = 2 * ∑ i : Fin k, u i * (e * z i) := by
    rw [mul_assoc, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (∑ i : Fin k, u i * z i) ^ 2 =
      ∑ i : Fin k, ∑ j : Fin k, u i * u j * (z i * z j) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  calc
    (e - ∑ i : Fin k, u i * z i) ^ 2 =
        e ^ 2 - 2 * e * (∑ i : Fin k, u i * z i) + (∑ i : Fin k, u i * z i) ^ 2 := by ring
    _ = e ^ 2 - 2 * ∑ i : Fin k, u i * (e * z i) +
          ∑ i : Fin k, ∑ j : Fin k, u i * u j * (z i * z j) := by rw [h1, h2]

/-- Under the uncorrelated zero-mean second-moment conditions
$\mathbb{E}[v(\mathbf{q})^2] = \alpha$, $\mathbb{E}[\omega(\mathbf{q})^2] = \sigma^2$,
$\mathbb{E}[v(\mathbf{q})\omega(\mathbf{q})] = 0$,
$\mathbb{E}[v(\mathbf{q})(v(\mathbf{q}_i) + \omega(\mathbf{q}_i))] = \phi_Q(\mathbf{q})_i$,
$\mathbb{E}[\omega(\mathbf{q})(v(\mathbf{q}_i) + \omega(\mathbf{q}_i))] = 0$, and
$\mathbb{E}[(v(\mathbf{q}_i) + \omega(\mathbf{q}_i))(v(\mathbf{q}_j) + \omega(\mathbf{q}_j))] =
[\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k}]_{ij}$, the expected squared prediction error of
any linear estimator $\mathbf{u} \in \mathbb{R}^k$ equals
`linearEstimatorMSE alpha beta sigmaSq Q q u`. -/
theorem expected_sq_err_linear_estimator {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {k : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin k → Location) (q : Location)
    (v_q omega_q : Ω → ℝ) (v_Q omega_Q : Fin k → Ω → ℝ)
    (hInt_vq : Integrable (fun ω ↦ (v_q ω) ^ 2) μ)
    (hInt_oq : Integrable (fun ω ↦ (omega_q ω) ^ 2) μ)
    (hInt_vo : Integrable (fun ω ↦ v_q ω * omega_q ω) μ)
    (hInt_vz : ∀ i : Fin k, Integrable (fun ω ↦ v_q ω * (v_Q i ω + omega_Q i ω)) μ)
    (hInt_oz : ∀ i : Fin k, Integrable (fun ω ↦ omega_q ω * (v_Q i ω + omega_Q i ω)) μ)
    (hInt_zz : ∀ i j : Fin k,
      Integrable (fun ω ↦ (v_Q i ω + omega_Q i ω) * (v_Q j ω + omega_Q j ω)) μ)
    (hMom_vq : (∫ ω, (v_q ω) ^ 2 ∂μ) = alpha)
    (hMom_oq : (∫ ω, (omega_q ω) ^ 2 ∂μ) = sigmaSq)
    (hMom_vo : (∫ ω, v_q ω * omega_q ω ∂μ) = 0)
    (hMom_vz : ∀ i : Fin k, (∫ ω, v_q ω * (v_Q i ω + omega_Q i ω) ∂μ) = corrVec alpha beta Q q i)
    (hMom_oz : ∀ i : Fin k, (∫ ω, omega_q ω * (v_Q i ω + omega_Q i ω) ∂μ) = 0)
    (hMom_zz : ∀ i j : Fin k,
      (∫ ω, (v_Q i ω + omega_Q i ω) * (v_Q j ω + omega_Q j ω) ∂μ) =
        obsCovMatrix alpha beta sigmaSq Q i j)
    (u : Fin k → ℝ) :
    (∫ ω, (v_q ω + omega_q ω - ∑ i : Fin k, u i * (v_Q i ω + omega_Q i ω)) ^ 2 ∂μ) =
      linearEstimatorMSE alpha beta sigmaSq Q q u := by
  have hTargetSq_eq : (fun ω ↦ (v_q ω + omega_q ω) ^ 2) =
      fun ω ↦ ((v_q ω) ^ 2 + (omega_q ω) ^ 2) + 2 * (v_q ω * omega_q ω) := by ext ω; ring
  have hTargetSq : Integrable (fun ω ↦ (v_q ω + omega_q ω) ^ 2) μ := by
    rw [hTargetSq_eq]; exact (hInt_vq.fun_add hInt_oq).fun_add (hInt_vo.const_mul 2)
  have hTargetSq_int : (∫ ω, (v_q ω + omega_q ω) ^ 2 ∂μ) = alpha + sigmaSq := by
    rw [hTargetSq_eq, integral_add (hInt_vq.fun_add hInt_oq) (hInt_vo.const_mul 2),
      integral_add hInt_vq hInt_oq, integral_const_mul, hMom_vq, hMom_oq, hMom_vo]
    ring
  have hTargetZ_eq : ∀ i : Fin k,
      (fun ω ↦ (v_q ω + omega_q ω) * (v_Q i ω + omega_Q i ω)) =
        fun ω ↦ v_q ω * (v_Q i ω + omega_Q i ω) + omega_q ω * (v_Q i ω + omega_Q i ω) := by
    intro i; ext ω; ring
  have hTargetZ : ∀ i : Fin k,
      Integrable (fun ω ↦ (v_q ω + omega_q ω) * (v_Q i ω + omega_Q i ω)) μ := by
    intro i; rw [hTargetZ_eq i]; exact (hInt_vz i).fun_add (hInt_oz i)
  have hTargetZ_int : ∀ i : Fin k,
      (∫ ω, (v_q ω + omega_q ω) * (v_Q i ω + omega_Q i ω) ∂μ) = corrVec alpha beta Q q i := by
    intro i
    rw [hTargetZ_eq i, integral_add (hInt_vz i) (hInt_oz i), hMom_vz i, hMom_oz i, add_zero]
  have hCrossSum : Integrable
      (fun ω ↦ ∑ i : Fin k, u i * ((v_q ω + omega_q ω) * (v_Q i ω + omega_Q i ω))) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hTargetZ i).const_mul (u i)
  have hQuadInner : ∀ i : Fin k, Integrable
      (fun ω ↦ ∑ j : Fin k, u i * u j * ((v_Q i ω + omega_Q i ω) * (v_Q j ω + omega_Q j ω))) μ :=
    fun i ↦ integrable_finsetSum Finset.univ fun j _ ↦
      (hInt_zz i j).const_mul (u i * u j)
  have hQuadSum : Integrable
      (fun ω ↦ ∑ i : Fin k, ∑ j : Fin k,
        u i * u j * ((v_Q i ω + omega_Q i ω) * (v_Q j ω + omega_Q j ω))) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hQuadInner i
  have hfun :
      (fun ω ↦ (v_q ω + omega_q ω - ∑ i : Fin k, u i * (v_Q i ω + omega_Q i ω)) ^ 2) =
        fun ω ↦
          ((v_q ω + omega_q ω) ^ 2 -
            2 * ∑ i : Fin k, u i * ((v_q ω + omega_q ω) * (v_Q i ω + omega_Q i ω))) +
          ∑ i : Fin k, ∑ j : Fin k,
            u i * u j * ((v_Q i ω + omega_Q i ω) * (v_Q j ω + omega_Q j ω)) := by
    ext ω
    exact sq_sub_linear_combination_eq (v_q ω + omega_q ω) (fun i ↦ v_Q i ω + omega_Q i ω) u
  rw [hfun,
    integral_add (hTargetSq.sub' (hCrossSum.const_mul 2)) hQuadSum,
    integral_sub hTargetSq (hCrossSum.const_mul 2),
    integral_const_mul, hTargetSq_int,
    integral_finsetSum Finset.univ (fun i _ ↦ (hTargetZ i).const_mul (u i)),
    integral_finsetSum Finset.univ (fun i _ ↦ hQuadInner i)]
  have hCrossEval :
      (∑ i : Fin k, ∫ ω, u i * ((v_q ω + omega_q ω) * (v_Q i ω + omega_Q i ω)) ∂μ) =
        u ⬝ᵥ corrVec alpha beta Q q := by
    unfold dotProduct
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, hTargetZ_int i]
  have hQuadEval :
      (∑ i : Fin k, ∫ ω, ∑ j : Fin k,
        u i * u j * ((v_Q i ω + omega_Q i ω) * (v_Q j ω + omega_Q j ω)) ∂μ) =
        u ⬝ᵥ (obsCovMatrix alpha beta sigmaSq Q *ᵥ u) := by
    unfold dotProduct Matrix.mulVec
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ (fun j _ ↦ (hInt_zz i j).const_mul (u i * u j))]
    unfold dotProduct
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, hMom_zz i j]; ring
  rw [hCrossEval, hQuadEval]; rfl

/-- General linear MMSE orthogonal decomposition theorem: for any invertible observation covariance
matrix $\mathbf{M} = \mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k}$ and any linear estimator
$\mathbf{u} \in \mathbb{R}^k$, the expected squared prediction error decomposes as
$$\mathbb{E}\left[\left(v(\mathbf{q}) + \omega(\mathbf{q}) -
  \mathbf{u}^T (\mathbf{v}_Q + \boldsymbol{\omega}_Q)\right)^2\right] =
  \xi_{\mathrm{dB}}(\mathbf{q}) +
  (\mathbf{u} - \mathbf{w}(\mathbf{q}))^T \mathbf{M} (\mathbf{u} - \mathbf{w}(\mathbf{q})).$$ -/
theorem expected_sq_err_eq_predictionMSE_add_quadForm {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {k : ℕ} (alpha beta sigmaSq : ℝ) (Q : Fin k → Location) (q : Location)
    (v_q omega_q : Ω → ℝ) (v_Q omega_Q : Fin k → Ω → ℝ)
    (hInt_vq : Integrable (fun ω ↦ (v_q ω) ^ 2) μ)
    (hInt_oq : Integrable (fun ω ↦ (omega_q ω) ^ 2) μ)
    (hInt_vo : Integrable (fun ω ↦ v_q ω * omega_q ω) μ)
    (hInt_vz : ∀ i : Fin k, Integrable (fun ω ↦ v_q ω * (v_Q i ω + omega_Q i ω)) μ)
    (hInt_oz : ∀ i : Fin k, Integrable (fun ω ↦ omega_q ω * (v_Q i ω + omega_Q i ω)) μ)
    (hInt_zz : ∀ i j : Fin k,
      Integrable (fun ω ↦ (v_Q i ω + omega_Q i ω) * (v_Q j ω + omega_Q j ω)) μ)
    (hMom_vq : (∫ ω, (v_q ω) ^ 2 ∂μ) = alpha)
    (hMom_oq : (∫ ω, (omega_q ω) ^ 2 ∂μ) = sigmaSq)
    (hMom_vo : (∫ ω, v_q ω * omega_q ω ∂μ) = 0)
    (hMom_vz : ∀ i : Fin k, (∫ ω, v_q ω * (v_Q i ω + omega_Q i ω) ∂μ) = corrVec alpha beta Q q i)
    (hMom_oz : ∀ i : Fin k, (∫ ω, omega_q ω * (v_Q i ω + omega_Q i ω) ∂μ) = 0)
    (hMom_zz : ∀ i j : Fin k,
      (∫ ω, (v_Q i ω + omega_Q i ω) * (v_Q j ω + omega_Q j ω) ∂μ) =
        obsCovMatrix alpha beta sigmaSq Q i j)
    (hInv : IsUnit (obsCovMatrix alpha beta sigmaSq Q).det) (u : Fin k → ℝ) :
    (∫ ω, (v_q ω + omega_q ω - ∑ i : Fin k, u i * (v_Q i ω + omega_Q i ω)) ^ 2 ∂μ) =
      predictionMSE alpha beta sigmaSq Q q +
        (u - mmseWeightVec alpha beta sigmaSq Q q) ⬝ᵥ
          (obsCovMatrix alpha beta sigmaSq Q *ᵥ (u - mmseWeightVec alpha beta sigmaSq Q q)) := by
  rw [expected_sq_err_linear_estimator μ alpha beta sigmaSq Q q v_q omega_q v_Q omega_Q
      hInt_vq hInt_oq hInt_vo hInt_vz hInt_oz hInt_zz
      hMom_vq hMom_oq hMom_vo hMom_vz hMom_oz hMom_zz u,
    linearEstimatorMSE_eq_predictionMSE_add_quadForm alpha beta sigmaSq Q q u hInv]

/-- Main expected squared prediction error theorem for Section III-A: when the observation
covariance matrix $\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k}$ is invertible, the expected
squared channel gain prediction error $\mathbb{E}[(\Upsilon_{\mathrm{dB}}(\mathbf{q}) -
\tilde{\Upsilon}_{\mathrm{dB}}(\mathbf{q}))^2]$ equals the analytical MMSE formula
$$\xi_{\mathrm{dB}}(\mathbf{q}) = \alpha + \sigma^2 -
  \phi_Q^T(\mathbf{q}) (\mathbf{R}_Q + \sigma^2 \mathbf{I}_{k \times k})^{-1} \phi_Q(\mathbf{q}).$$
-/
theorem expected_sq_err_mmse_eq_predictionMSE {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {k : ℕ} (K_dB n_PL alpha beta sigmaSq : ℝ) (Q : Fin k → Location) (q : Location)
    (v omega : Ω → Location → ℝ)
    (hInt_vq : Integrable (fun ω ↦ (v ω q) ^ 2) μ)
    (hInt_oq : Integrable (fun ω ↦ (omega ω q) ^ 2) μ)
    (hInt_vo : Integrable (fun ω ↦ v ω q * omega ω q) μ)
    (hInt_vz : ∀ i : Fin k, Integrable (fun ω ↦ v ω q * (v ω (Q i) + omega ω (Q i))) μ)
    (hInt_oz : ∀ i : Fin k, Integrable (fun ω ↦ omega ω q * (v ω (Q i) + omega ω (Q i))) μ)
    (hInt_zz : ∀ i j : Fin k,
      Integrable (fun ω ↦ (v ω (Q i) + omega ω (Q i)) * (v ω (Q j) + omega ω (Q j))) μ)
    (hMom_vq : (∫ ω, (v ω q) ^ 2 ∂μ) = alpha)
    (hMom_oq : (∫ ω, (omega ω q) ^ 2 ∂μ) = sigmaSq)
    (hMom_vo : (∫ ω, v ω q * omega ω q ∂μ) = 0)
    (hMom_vz : ∀ i : Fin k,
      (∫ ω, v ω q * (v ω (Q i) + omega ω (Q i)) ∂μ) = corrVec alpha beta Q q i)
    (hMom_oz : ∀ i : Fin k, (∫ ω, omega ω q * (v ω (Q i) + omega ω (Q i)) ∂μ) = 0)
    (hMom_zz : ∀ i j : Fin k,
      (∫ ω, (v ω (Q i) + omega ω (Q i)) * (v ω (Q j) + omega ω (Q j)) ∂μ) =
        obsCovMatrix alpha beta sigmaSq Q i j)
    (hInv : IsUnit (obsCovMatrix alpha beta sigmaSq Q).det) :
    (∫ ω,
      (channelGainDb K_dB n_PL (v ω) (omega ω) q -
        estChannelGainDb K_dB n_PL alpha beta sigmaSq Q
          (fun i ↦ channelGainDb K_dB n_PL (v ω) (omega ω) (Q i)) q) ^ 2 ∂μ) =
      predictionMSE alpha beta sigmaSq Q q := by
  have hfun :
      (fun ω ↦
        (channelGainDb K_dB n_PL (v ω) (omega ω) q -
          estChannelGainDb K_dB n_PL alpha beta sigmaSq Q
            (fun i ↦ channelGainDb K_dB n_PL (v ω) (omega ω) (Q i)) q) ^ 2) =
      fun ω ↦
        (v ω q + omega ω q -
          ∑ i : Fin k,
            mmseWeightVec alpha beta sigmaSq Q q i * (v ω (Q i) + omega ω (Q i))) ^ 2 := by
    ext ω; congr 1
    rw [channelGainDb_sub_estChannelGainDb_eq_mmse_residual]; rfl
  rw [hfun,
    expected_sq_err_linear_estimator μ alpha beta sigmaSq Q q
      (fun ω ↦ v ω q) (fun ω ↦ omega ω q) (fun i ω ↦ v ω (Q i)) (fun i ω ↦ omega ω (Q i))
      hInt_vq hInt_oq hInt_vo hInt_vz hInt_oz hInt_zz
      hMom_vq hMom_oq hMom_vo hMom_vz hMom_oz hMom_zz
      (mmseWeightVec alpha beta sigmaSq Q q),
    linearEstimatorMSE_mmseWeightVec alpha beta sigmaSq Q q hInv]

/-! ### Section V: Numerical benchmark parameter configuration and non-vacuity witnesses -/

/-- Benchmark path-loss exponent $n_{\mathrm{PL}} = 2.2$ from Section V. -/
noncomputable def benchmarkNPL : ℝ := 2.2

/-- Benchmark path-loss intercept $K_{\mathrm{dB}} = -80\;\mathrm{dB}$ from Section V. -/
def benchmarkKdB : ℝ := -80

/-- Benchmark shadowing variance $\alpha = 8\;\mathrm{dB}^2$ from Section V. -/
def benchmarkAlpha : ℝ := 8

/-- Benchmark shadowing correlation distance $\beta = 30\;\mathrm{m}$ from Section V. -/
def benchmarkBeta : ℝ := 30

/-- Benchmark multipath fading variance $\sigma^2 = 2\;\mathrm{dB}^2$ from Section V. -/
def benchmarkSigmaSq : ℝ := 2

/-- Benchmark macro-cell side length $D = 1000\;\mathrm{m}$ ($1\;\mathrm{km}$) from Section II and
Section V. -/
def benchmarkCellSide : ℝ := 1000

@[simp]
theorem benchmarkAlpha_pos : 0 < benchmarkAlpha := by unfold benchmarkAlpha; norm_num

@[simp]
theorem benchmarkBeta_pos : 0 < benchmarkBeta := by unfold benchmarkBeta; norm_num

@[simp]
theorem benchmarkSigmaSq_pos : 0 < benchmarkSigmaSq := by unfold benchmarkSigmaSq; norm_num

@[simp]
theorem benchmarkCellSide_pos : 0 < benchmarkCellSide := by unfold benchmarkCellSide; norm_num

/-- Under the Section V benchmark configuration, the macro-cell square has area
$D^2 = 10^6\;\mathrm{m}^2$. -/
theorem volume_real_benchmarkCellSquare :
    volume.real (cellSquare benchmarkCellSide) = 1000000 := by
  rw [volume_real_cellSquare (le_of_lt benchmarkCellSide_pos)]
  unfold benchmarkCellSide; norm_num

/-- Under the Section V benchmark configuration, the total unconditioned variance is
$\alpha + \sigma^2 = 10\;\mathrm{dB}^2$. -/
@[simp]
theorem benchmarkAlpha_add_benchmarkSigmaSq :
    benchmarkAlpha + benchmarkSigmaSq = 10 := by
  unfold benchmarkAlpha benchmarkSigmaSq; norm_num

/-- Under the Section V benchmark configuration with $k = 0$ neighboring samples (path-loss only
prediction), the prediction MSE at any target location $\mathbf{q}$ is $10\;\mathrm{dB}^2$. -/
theorem benchmark_predictionMSE_fin_zero (q : Location) :
    predictionMSE benchmarkAlpha benchmarkBeta benchmarkSigmaSq Fin.elim0 q = 10 := by
  rw [predictionMSE_fin_zero, benchmarkAlpha_add_benchmarkSigmaSq]

/-- Every diagonal entry of the observation covariance matrix under the Section V benchmark
parameters equals $10\;\mathrm{dB}^2$. -/
theorem benchmark_obsCovMatrix_diag {k : ℕ} (Q : Fin k → Location) (i : Fin k) :
    obsCovMatrix benchmarkAlpha benchmarkBeta benchmarkSigmaSq Q i i = 10 := by
  rw [obsCovMatrix_diag, benchmarkAlpha_add_benchmarkSigmaSq]

end Papers.arxiv_2312_06966

end
