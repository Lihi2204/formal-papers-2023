/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Swati
Bhattacharya, K. V. S. Hari, and Yonina C. Eldar, "Unfolding for Joint Channel Estimation and Symbol
Detection in MIMO Communication Systems", arXiv:2308.08917 (v1), https://arxiv.org/abs/2308.08917v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2308_08917/README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixLeastSquares
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Shared Definitions for Joint Channel Estimation and Symbol Detection

Shared mathematical carriers, rectangular QAM constellations, uplink MIMO observations, objective
functions, augmented Lagrangians, and algorithm state representations for the formalization of
`arXiv:2308.08917v1` (Bhattacharya, Hari, and Eldar).

## Main declarations

- `Papers.arxiv_2308_08917.pamLevel`, `Papers.arxiv_2308_08917.qamAxis`,
  `Papers.arxiv_2308_08917.qamConstellation`, `Papers.arxiv_2308_08917.qamMatrixSet`,
  `Papers.arxiv_2308_08917.qamAvgEnergy`, `Papers.arxiv_2308_08917.qamConvexHull`,
  `Papers.arxiv_2308_08917.qamProj`, `Papers.arxiv_2308_08917.paperInfBallProj`,
  `Papers.arxiv_2308_08917.pamHardSlice`, `Papers.arxiv_2308_08917.qamHardSlice`: rectangular
  QAM constellation, convex hull, box projection, and hard slicing.
- `Papers.arxiv_2308_08917.UplinkObservation`, `Papers.arxiv_2308_08917.UplinkRealization`:
  narrow-band uplink block-fading MIMO pilot and data observations and realizations.
- `Papers.arxiv_2308_08917.adminObjective`, `Papers.arxiv_2308_08917.adminAugLagrangian`,
  `Papers.arxiv_2308_08917.jedObjective`, `Papers.arxiv_2308_08917.jedUnscaledLagrangianRaw`,
  `Papers.arxiv_2308_08917.jedUnscaledLagrangian`,
  `Papers.arxiv_2308_08917.jedScaledLagrangian`: detection and joint estimation/detection
  objectives and Lagrangians.
- `Papers.arxiv_2308_08917.JedAmState`, `Papers.arxiv_2308_08917.JedAdmmState`,
  `Papers.arxiv_2308_08917.UnfoldedLayerWeights`,
  `Papers.arxiv_2308_08917.UnfoldedNetworkWeights`, `Papers.arxiv_2308_08917.RealJedState`:
  state and trainable scalar weight types for JED-AM, JED-ADMM, and JED-U-ADMM.

## Source correspondence

- `arXiv:2308.08917v1` (`doubleColumn_finalJournal_ver1.tex`), Sections II–V:
  - Rectangular $\beta$-QAM constellation $\mathbb{S}_\beta$ ($\beta = m^2$), convex hull
    $\mathcal{C}$ in Eq. (3), hard slicing $\mathbb{S}_\beta(\cdot)$, and projection
    $\mathcal{P}_{\infty, \sqrt{\beta}}$.
  - Uplink block system model Eq. (1) ($\mathbf{Y} = \mathbf{H}[\mathbf{X}_t \;\; \mathbf{X}_d] +
    [\mathbf{V}_t \;\; \mathbf{V}_d] = [\mathbf{Y}_t \;\; \mathbf{Y}_d]$).
  - ADMIN objective Eq. (2) and augmented Lagrangian Eq. (6).
  - MAP-JED / relaxed JED objective Eqs. (7)–(8), unscaled Lagrangian Eq. (10), and scaled
    Lagrangian Eq. (11).
  - Iterate and layer weight structures for JED-AM, JED-ADMM, and JED-U-ADMM.

## Formalization Notes

- Defines both `Papers.arxiv_2308_08917.paperInfBallProj` (radius $\sqrt{\beta}$ per line 149 of
  the source) and `Papers.arxiv_2308_08917.qamProj` (repaired radius $\sqrt{\beta} - 1$ matching
  the convex hull $\mathcal{C}$ in Eq. (3)), and both
  `Papers.arxiv_2308_08917.jedUnscaledLagrangianRaw` (complex trace in Eq. (10)) and
  `Papers.arxiv_2308_08917.jedUnscaledLagrangian` (real-part trace repair).

Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2308_08917

/-! ### Rectangular QAM constellation, convex hull, projection, and hard slicing -/

/-- The `k`-th one-dimensional PAM level `2 * k + 1 - m` for a constellation of side `m`. -/
def pamLevel (m k : ℕ) : ℝ :=
  2 * (k : ℝ) + 1 - (m : ℝ)

/-- Definitional formula for `pamLevel`. -/
theorem pamLevel_def (m k : ℕ) :
    pamLevel m k = 2 * (k : ℝ) + 1 - (m : ℝ) := by rfl

@[simp]
theorem pamLevel_apply (m k : ℕ) :
    pamLevel m k = 2 * (k : ℝ) + 1 - (m : ℝ) := by rfl

/-- The finite set of one-dimensional PAM levels `{-m + 1, -m + 3, ..., m - 1}` for `m = √β`. -/
noncomputable def qamAxis (m : ℕ) : Finset ℝ :=
  (Finset.range m).image (pamLevel m)

/-- Definitional formula for `qamAxis`. -/
theorem qamAxis_def (m : ℕ) :
    qamAxis m = (Finset.range m).image (pamLevel m) := by rfl

/-- Rectangular `β`-QAM constellation `𝕊_β` (`β = m ^ 2`) with real and imaginary coordinates in
`qamAxis m`. -/
noncomputable def qamConstellation (m : ℕ) : Finset ℂ :=
  (qamAxis m ×ˢ qamAxis m).image fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

/-- Definitional formula for `qamConstellation`. -/
theorem qamConstellation_def (m : ℕ) :
    qamConstellation m =
      (qamAxis m ×ˢ qamAxis m).image fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by rfl

/-- The set `𝕊_β^{K × T_d}` of `K × T_d` complex matrices whose entries lie in
`qamConstellation m`. -/
def qamMatrixSet (K T_d m : ℕ) : Set (Matrix (Fin K) (Fin T_d) ℂ) :=
  {X | ∀ i j, X i j ∈ qamConstellation m}

/-- Definitional formula for `qamMatrixSet`. -/
theorem qamMatrixSet_def (K T_d m : ℕ) :
    qamMatrixSet K T_d m = {X | ∀ i j, X i j ∈ qamConstellation m} := by rfl

/-- Definitional membership characterization for `qamMatrixSet`. -/
@[simp]
theorem mem_qamMatrixSet (K T_d m : ℕ) (X : Matrix (Fin K) (Fin T_d) ℂ) :
    X ∈ qamMatrixSet K T_d m ↔ ∀ i j, X i j ∈ qamConstellation m := by rfl

/-- Empirical average symbol energy `E_s = (1 / β) * ∑ z ∈ 𝕊_β, ‖z‖ ^ 2` for `β = m ^ 2`. -/
noncomputable def qamAvgEnergy (m : ℕ) : ℝ :=
  ((m : ℝ) ^ 2)⁻¹ * ∑ z ∈ qamConstellation m, ‖z‖ ^ 2

/-- Definitional formula for `qamAvgEnergy`. -/
theorem qamAvgEnergy_def (m : ℕ) :
    qamAvgEnergy m = ((m : ℝ) ^ 2)⁻¹ * ∑ z ∈ qamConstellation m, ‖z‖ ^ 2 := by rfl

/-- The convex hull `𝒞` of `𝕊_β^{K × T_d}` (`β = m ^ 2`), consisting of all `K × T_d` complex
matrices whose entrywise real and imaginary parts have magnitude at most `m - 1`. -/
def qamConvexHull (K T_d m : ℕ) : Set (Matrix (Fin K) (Fin T_d) ℂ) :=
  {X | ∀ i j, |(X i j).re| ≤ (m : ℝ) - 1 ∧ |(X i j).im| ≤ (m : ℝ) - 1}

/-- Definitional formula for `qamConvexHull`. -/
theorem qamConvexHull_def (K T_d m : ℕ) :
    qamConvexHull K T_d m =
      {X | ∀ i j, |(X i j).re| ≤ (m : ℝ) - 1 ∧ |(X i j).im| ≤ (m : ℝ) - 1} := by rfl

/-- Definitional membership characterization for `qamConvexHull`. -/
@[simp]
theorem mem_qamConvexHull (K T_d m : ℕ) (X : Matrix (Fin K) (Fin T_d) ℂ) :
    X ∈ qamConvexHull K T_d m ↔
      ∀ i j, |(X i j).re| ≤ (m : ℝ) - 1 ∧ |(X i j).im| ≤ (m : ℝ) - 1 := by rfl

/-- Element-wise Frobenius projection onto the QAM convex hull `qamConvexHull K T_d m` (entrywise
`ℓ_∞` box of radius `√β - 1 = m - 1`). -/
noncomputable def qamProj (K T_d m : ℕ) (W : Matrix (Fin K) (Fin T_d) ℂ) :
    Matrix (Fin K) (Fin T_d) ℂ :=
  Matrix.complexBoxClamp ((m : ℝ) - 1) W

/-- Definitional formula for `qamProj`. -/
theorem qamProj_def (K T_d m : ℕ) (W : Matrix (Fin K) (Fin T_d) ℂ) :
    qamProj K T_d m W = Matrix.complexBoxClamp ((m : ℝ) - 1) W := by rfl

/-- Element-wise projection onto the `ℓ_∞` ball of radius `√β` (`𝒫_{∞, √β}`). -/
noncomputable def paperInfBallProj (K T_d : ℕ) (β : ℝ) (W : Matrix (Fin K) (Fin T_d) ℂ) :
    Matrix (Fin K) (Fin T_d) ℂ :=
  Matrix.complexBoxClamp (Real.sqrt β) W

/-- Definitional formula for `paperInfBallProj`. -/
theorem paperInfBallProj_def (K T_d : ℕ) (β : ℝ) (W : Matrix (Fin K) (Fin T_d) ℂ) :
    paperInfBallProj K T_d β W = Matrix.complexBoxClamp (Real.sqrt β) W := by rfl

/-- Nearest-level one-dimensional PAM hard slicer onto `qamAxis m` (returning `0` if `m = 0`). -/
noncomputable def pamHardSlice (m : ℕ) (x : ℝ) : ℝ :=
  if m = 0 then 0 else pamLevel m (Nat.min (m - 1) (Int.toNat ⌊(x + (m : ℝ)) / 2⌋))

/-- Definitional formula for `pamHardSlice`. -/
theorem pamHardSlice_def (m : ℕ) (x : ℝ) :
    pamHardSlice m x =
      if m = 0 then 0 else pamLevel m (Nat.min (m - 1) (Int.toNat ⌊(x + (m : ℝ)) / 2⌋)) := by rfl

/-- Entrywise hard-decision symbol slicer `𝕊_β(W)` mapping each complex entry of `W` to its
nearest point in `qamConstellation m` (`β = m ^ 2`). -/
noncomputable def qamHardSlice (K T_d m : ℕ) (W : Matrix (Fin K) (Fin T_d) ℂ) :
    Matrix (Fin K) (Fin T_d) ℂ :=
  Matrix.of fun i j ↦ (pamHardSlice m (W i j).re : ℂ) + (pamHardSlice m (W i j).im : ℂ) * Complex.I

/-- Definitional formula for `qamHardSlice`. -/
theorem qamHardSlice_def (K T_d m : ℕ) (W : Matrix (Fin K) (Fin T_d) ℂ) :
    qamHardSlice K T_d m W =
      Matrix.of fun i j ↦
        (pamHardSlice m (W i j).re : ℂ) + (pamHardSlice m (W i j).im : ℂ) * Complex.I := by rfl

@[simp]
theorem qamHardSlice_apply (K T_d m : ℕ) (W : Matrix (Fin K) (Fin T_d) ℂ) (i : Fin K)
    (j : Fin T_d) :
    qamHardSlice K T_d m W i j =
      (pamHardSlice m (W i j).re : ℂ) + (pamHardSlice m (W i j).im : ℂ) * Complex.I := by rfl

/-! ### Uplink MIMO observations and realizations -/

/-- Receiver-side observation and noise/channel variance parameters for narrow-band uplink block
MIMO transmission with `N` base-station antennas, `K` single-antenna users, `T_t` pilot symbols,
and `T_d` data symbols. -/
@[ext]
structure UplinkObservation (N K T_t T_d : ℕ) where
  /-- Known transmitted pilot matrix `X_t ∈ ℂ^{K × T_t}`. -/
  pilotTx : Matrix (Fin K) (Fin T_t) ℂ
  /-- Received pilot matrix `Y_t ∈ ℂ^{N × T_t}`. -/
  pilotRx : Matrix (Fin N) (Fin T_t) ℂ
  /-- Received data matrix `Y_d ∈ ℂ^{N × T_d}`. -/
  dataRx : Matrix (Fin N) (Fin T_d) ℂ
  /-- Prior channel entry variance `σ_h^2`. -/
  channelVar : ℝ
  /-- Receiver additive noise variance `σ_v^2`. -/
  noiseVar : ℝ

/-- Complete uplink block-fading MIMO transmission realization extending `UplinkObservation` with
the ground-truth channel matrix `H`, transmitted data matrix `X_d`, and additive noise blocks `V_t`
and `V_d`. -/
@[ext]
structure UplinkRealization (N K T_t T_d : ℕ) extends UplinkObservation N K T_t T_d where
  /-- Narrow-band block-fading channel matrix `H ∈ ℂ^{N × K}`. -/
  channel : Matrix (Fin N) (Fin K) ℂ
  /-- Transmitted QAM data matrix `X_d ∈ ℂ^{K × T_d}`. -/
  dataTx : Matrix (Fin K) (Fin T_d) ℂ
  /-- Additive noise during the pilot phase `V_t ∈ ℂ^{N × T_t}`. -/
  pilotNoise : Matrix (Fin N) (Fin T_t) ℂ
  /-- Additive noise during the data phase `V_d ∈ ℂ^{N × T_d}`. -/
  dataNoise : Matrix (Fin N) (Fin T_d) ℂ

/-- Concatenated transmitted signal matrix `X = [X_t  X_d] ∈ ℂ^{K × (T_t + T_d)}`. -/
def UplinkRealization.fullTx {N K T_t T_d : ℕ} (r : UplinkRealization N K T_t T_d) :
    Matrix (Fin K) (Fin T_t ⊕ Fin T_d) ℂ :=
  Matrix.fromCols r.pilotTx r.dataTx

/-- Definitional formula for `UplinkRealization.fullTx`. -/
theorem UplinkRealization.fullTx_def {N K T_t T_d : ℕ} (r : UplinkRealization N K T_t T_d) :
    r.fullTx = Matrix.fromCols r.pilotTx r.dataTx := by rfl

/-- Concatenated receiver noise matrix `V = [V_t  V_d] ∈ ℂ^{N × (T_t + T_d)}`. -/
def UplinkRealization.fullNoise {N K T_t T_d : ℕ} (r : UplinkRealization N K T_t T_d) :
    Matrix (Fin N) (Fin T_t ⊕ Fin T_d) ℂ :=
  Matrix.fromCols r.pilotNoise r.dataNoise

/-- Definitional formula for `UplinkRealization.fullNoise`. -/
theorem UplinkRealization.fullNoise_def {N K T_t T_d : ℕ} (r : UplinkRealization N K T_t T_d) :
    r.fullNoise = Matrix.fromCols r.pilotNoise r.dataNoise := by rfl

/-- Concatenated received signal matrix `Y = [Y_t  Y_d] ∈ ℂ^{N × (T_t + T_d)}`. -/
def UplinkRealization.fullRx {N K T_t T_d : ℕ} (r : UplinkRealization N K T_t T_d) :
    Matrix (Fin N) (Fin T_t ⊕ Fin T_d) ℂ :=
  Matrix.fromCols r.pilotRx r.dataRx

/-- Definitional formula for `UplinkRealization.fullRx`. -/
theorem UplinkRealization.fullRx_def {N K T_t T_d : ℕ} (r : UplinkRealization N K T_t T_d) :
    r.fullRx = Matrix.fromCols r.pilotRx r.dataRx := by rfl

/-- Consistency predicate asserting that an `UplinkRealization` obeys the linear additive-noise
MIMO channel equations `Y_t = H * X_t + V_t` and `Y_d = H * X_d + V_d`. -/
def UplinkRealization.IsConsistent {N K T_t T_d : ℕ} (r : UplinkRealization N K T_t T_d) : Prop :=
  r.pilotRx = r.channel * r.pilotTx + r.pilotNoise ∧
    r.dataRx = r.channel * r.dataTx + r.dataNoise

/-- Definitional unfolding of `UplinkRealization.IsConsistent`. -/
@[simp]
theorem UplinkRealization.isConsistent_iff {N K T_t T_d : ℕ} (r : UplinkRealization N K T_t T_d) :
    r.IsConsistent ↔
      r.pilotRx = r.channel * r.pilotTx + r.pilotNoise ∧
        r.dataRx = r.channel * r.dataTx + r.dataNoise := by rfl

/-- Definitional equivalence for `UplinkRealization.IsConsistent`. -/
theorem UplinkRealization.isConsistent_def {N K T_t T_d : ℕ} (r : UplinkRealization N K T_t T_d) :
    r.IsConsistent ↔
      r.pilotRx = r.channel * r.pilotTx + r.pilotNoise ∧
        r.dataRx = r.channel * r.dataTx + r.dataNoise := by rfl

/-! ### Detection and joint estimation/detection objectives and Lagrangians -/

/-- Coherent symbol detection least-squares objective `(1 / 2) * ‖y - H * x‖ ^ 2`. -/
noncomputable def adminObjective (N K : ℕ) (y : Matrix (Fin N) (Fin 1) ℂ)
    (H : Matrix (Fin N) (Fin K) ℂ) (x : Matrix (Fin K) (Fin 1) ℂ) : ℝ :=
  (1 / 2 : ℝ) * ‖y - H * x‖ ^ 2

/-- Definitional formula for `adminObjective`. -/
theorem adminObjective_def (N K : ℕ) (y : Matrix (Fin N) (Fin 1) ℂ)
    (H : Matrix (Fin N) (Fin K) ℂ) (x : Matrix (Fin K) (Fin 1) ℂ) :
    adminObjective N K y H x = (1 / 2 : ℝ) * ‖y - H * x‖ ^ 2 := by rfl

/-- Scaled augmented Lagrangian `(1 / 2) * ‖y - H * x‖ ^ 2 + (ρ / 2) * ‖z - x - λ‖ ^ 2` for
feasible `z ∈ 𝒞`. -/
noncomputable def adminAugLagrangian (N K : ℕ) (y : Matrix (Fin N) (Fin 1) ℂ)
    (H : Matrix (Fin N) (Fin K) ℂ) (ρ : ℝ) (x z dual : Matrix (Fin K) (Fin 1) ℂ) : ℝ :=
  (1 / 2 : ℝ) * ‖y - H * x‖ ^ 2 + (ρ / 2) * ‖z - x - dual‖ ^ 2

/-- Definitional formula for `adminAugLagrangian`. -/
theorem adminAugLagrangian_def (N K : ℕ) (y : Matrix (Fin N) (Fin 1) ℂ)
    (H : Matrix (Fin N) (Fin K) ℂ) (ρ : ℝ) (x z dual : Matrix (Fin K) (Fin 1) ℂ) :
    adminAugLagrangian N K y H ρ x z dual =
      (1 / 2 : ℝ) * ‖y - H * x‖ ^ 2 + (ρ / 2) * ‖z - x - dual‖ ^ 2 := by rfl

/-- Joint channel estimation and symbol detection (JED) regularized objective
`‖Y_t - H * X_t‖_F^2 + ‖Y_d - H * X_d‖_F^2 + (σ_v^2 / σ_h^2) * ‖H‖_F^2`. -/
noncomputable def jedObjective {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (H : Matrix (Fin N) (Fin K) ℂ) (X_d : Matrix (Fin K) (Fin T_d) ℂ) : ℝ :=
  ‖obs.pilotRx - H * obs.pilotTx‖ ^ 2 + ‖obs.dataRx - H * X_d‖ ^ 2 +
    (obs.noiseVar / obs.channelVar) * ‖H‖ ^ 2

/-- Definitional formula for `jedObjective`. -/
theorem jedObjective_def {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (H : Matrix (Fin N) (Fin K) ℂ) (X_d : Matrix (Fin K) (Fin T_d) ℂ) :
    jedObjective obs H X_d =
      ‖obs.pilotRx - H * obs.pilotTx‖ ^ 2 + ‖obs.dataRx - H * X_d‖ ^ 2 +
        (obs.noiseVar / obs.channelVar) * ‖H‖ ^ 2 := by rfl

/-- Complex-valued unscaled augmented Lagrangian `L̃_ρ` with the unprojected complex trace
`tr(Λ'ᴴ * (X_d - Z_d))`. -/
noncomputable def jedUnscaledLagrangianRaw {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (ρ : ℝ) (X_d Z_d dualPrime : Matrix (Fin K) (Fin T_d) ℂ) (H : Matrix (Fin N) (Fin K) ℂ) : ℂ :=
  ((‖obs.pilotRx - H * obs.pilotTx‖ ^ 2 + ‖obs.dataRx - H * X_d‖ ^ 2 +
      (ρ / 2) * ‖X_d - Z_d‖ ^ 2 : ℝ) : ℂ) +
    (dualPrimeᴴ * (X_d - Z_d)).trace +
    (((obs.noiseVar / obs.channelVar) * ‖H‖ ^ 2 : ℝ) : ℂ)

/-- Definitional formula for `jedUnscaledLagrangianRaw`. -/
theorem jedUnscaledLagrangianRaw_def {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (ρ : ℝ) (X_d Z_d dualPrime : Matrix (Fin K) (Fin T_d) ℂ) (H : Matrix (Fin N) (Fin K) ℂ) :
    jedUnscaledLagrangianRaw obs ρ X_d Z_d dualPrime H =
      ((‖obs.pilotRx - H * obs.pilotTx‖ ^ 2 + ‖obs.dataRx - H * X_d‖ ^ 2 +
          (ρ / 2) * ‖X_d - Z_d‖ ^ 2 : ℝ) : ℂ) +
        (dualPrimeᴴ * (X_d - Z_d)).trace +
        (((obs.noiseVar / obs.channelVar) * ‖H‖ ^ 2 : ℝ) : ℂ) := by rfl

/-- Real-valued repaired unscaled augmented Lagrangian using `Re(tr(Λ'ᴴ * (X_d - Z_d)))` so that
completing the square recovers `jedScaledLagrangian` identically. -/
noncomputable def jedUnscaledLagrangian {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (ρ : ℝ) (X_d Z_d dualPrime : Matrix (Fin K) (Fin T_d) ℂ) (H : Matrix (Fin N) (Fin K) ℂ) : ℝ :=
  ‖obs.pilotRx - H * obs.pilotTx‖ ^ 2 + ‖obs.dataRx - H * X_d‖ ^ 2 +
    (ρ / 2) * ‖X_d - Z_d‖ ^ 2 + (dualPrimeᴴ * (X_d - Z_d)).trace.re +
    (obs.noiseVar / obs.channelVar) * ‖H‖ ^ 2

/-- Definitional formula for `jedUnscaledLagrangian`. -/
theorem jedUnscaledLagrangian_def {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (ρ : ℝ) (X_d Z_d dualPrime : Matrix (Fin K) (Fin T_d) ℂ) (H : Matrix (Fin N) (Fin K) ℂ) :
    jedUnscaledLagrangian obs ρ X_d Z_d dualPrime H =
      ‖obs.pilotRx - H * obs.pilotTx‖ ^ 2 + ‖obs.dataRx - H * X_d‖ ^ 2 +
        (ρ / 2) * ‖X_d - Z_d‖ ^ 2 + (dualPrimeᴴ * (X_d - Z_d)).trace.re +
        (obs.noiseVar / obs.channelVar) * ‖H‖ ^ 2 := by rfl

/-- Scaled augmented Lagrangian `ℒ_ρ(X_d, Z_d, Λ, H)` for `Z_d ∈ 𝒞`. -/
noncomputable def jedScaledLagrangian {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (ρ : ℝ) (X_d Z_d dual : Matrix (Fin K) (Fin T_d) ℂ) (H : Matrix (Fin N) (Fin K) ℂ) : ℝ :=
  ‖obs.pilotRx - H * obs.pilotTx‖ ^ 2 + ‖obs.dataRx - H * X_d‖ ^ 2 -
    (ρ / 2) * ‖dual‖ ^ 2 + (ρ / 2) * ‖X_d - Z_d + dual‖ ^ 2 +
    (obs.noiseVar / obs.channelVar) * ‖H‖ ^ 2

/-- Definitional formula for `jedScaledLagrangian`. -/
theorem jedScaledLagrangian_def {N K T_t T_d : ℕ} (obs : UplinkObservation N K T_t T_d)
    (ρ : ℝ) (X_d Z_d dual : Matrix (Fin K) (Fin T_d) ℂ) (H : Matrix (Fin N) (Fin K) ℂ) :
    jedScaledLagrangian obs ρ X_d Z_d dual H =
      ‖obs.pilotRx - H * obs.pilotTx‖ ^ 2 + ‖obs.dataRx - H * X_d‖ ^ 2 -
        (ρ / 2) * ‖dual‖ ^ 2 + (ρ / 2) * ‖X_d - Z_d + dual‖ ^ 2 +
        (obs.noiseVar / obs.channelVar) * ‖H‖ ^ 2 := by rfl

/-! ### Algorithm state and trainable scalar weight structures -/

/-- Iterate pair `(H̃^{(l)}, X̃_d^{(l)})` maintained by JED-AM. -/
@[ext]
structure JedAmState (N K T_d : ℕ) where
  /-- Current channel matrix estimate `H̃^{(l)} ∈ ℂ^{N × K}`. -/
  channelEst : Matrix (Fin N) (Fin K) ℂ
  /-- Current soft data symbol estimate `X̃_d^{(l)} ∈ ℂ^{K × T_d}`. -/
  dataEst : Matrix (Fin K) (Fin T_d) ℂ

/-- Iterate quadruple `(H̃^{(l)}, X̃_d^{(l)}, Z̃_d^{(l)}, Λ̃^{(l)})` maintained by JED-ADMM. -/
@[ext]
structure JedAdmmState (N K T_d : ℕ) where
  /-- Current channel matrix estimate `H̃^{(l)} ∈ ℂ^{N × K}`. -/
  channelEst : Matrix (Fin N) (Fin K) ℂ
  /-- Current primal data symbol estimate `X̃_d^{(l)} ∈ ℂ^{K × T_d}`. -/
  dataEst : Matrix (Fin K) (Fin T_d) ℂ
  /-- Current box-constrained auxiliary estimate `Z̃_d^{(l)} ∈ ℂ^{K × T_d}`. -/
  auxEst : Matrix (Fin K) (Fin T_d) ℂ
  /-- Current scaled ADMM dual multiplier `Λ̃^{(l)} ∈ ℂ^{K × T_d}`. -/
  dualEst : Matrix (Fin K) (Fin T_d) ℂ

/-- Four scalar trainable weights `Θ_l = {ρ_l, θ_l, α_l, γ_l}` in layer `l` of JED-U-ADMM. -/
@[ext]
structure UnfoldedLayerWeights where
  /-- MMSE-like data penalty weight `ρ_l`. -/
  penalty : ℝ
  /-- Temperature scale `θ_l` inside the `tanh` activation. -/
  temp : ℝ
  /-- Dual residual step size `α_l`. -/
  dualStep : ℝ
  /-- Channel regularization weight `γ_l`. -/
  regWeight : ℝ

/-- Complete trainable scalar weight collection `(γ_0, Θ_1, ..., Θ_L)` for an `L`-layer
JED-U-ADMM network. -/
@[ext]
structure UnfoldedNetworkWeights (L : ℕ) where
  /-- Initial channel estimation regularization weight `γ_0`. -/
  initReg : ℝ
  /-- Per-layer scalar weight quadruples `Θ_l` for `l = 1, ..., L`. -/
  layers : Fin L → UnfoldedLayerWeights

/-- Real-valued state quadruple `(H̃̄^{(l)}, X̃̄_d^{(l)}, Z̃̄_d^{(l)}, Λ̃̄^{(l)})` maintained by a
layer of JED-U-ADMM. -/
@[ext]
structure RealJedState (N K T_d : ℕ) where
  /-- Current real-valued channel estimate `H̃̄^{(l)} ∈ ℝ^{2N × 2K}`. -/
  channelEst : Matrix (Fin N ⊕ Fin N) (Fin K ⊕ Fin K) ℝ
  /-- Current real-valued primal data estimate `X̃̄_d^{(l)} ∈ ℝ^{2K × T_d}`. -/
  dataEst : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ
  /-- Current real-valued auxiliary data estimate `Z̃̄_d^{(l)} ∈ ℝ^{2K × T_d}`. -/
  auxEst : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ
  /-- Current real-valued scaled dual estimate `Λ̃̄^{(l)} ∈ ℝ^{2K × T_d}`. -/
  dualEst : Matrix (Fin K ⊕ Fin K) (Fin T_d) ℝ

/-! ### Non-degenerate intended-domain witnesses -/

/-- Non-degenerate `2 × 2` uplink MIMO realization over `4`-QAM (`m = 2`) with identity pilots,
nonzero channel `diag(1, 1 + i)`, nonzero `4`-QAM data symbols, and exact linear consistency. -/
noncomputable def sampleUplinkRealizationFinTwo : UplinkRealization 2 2 2 2 where
  pilotTx := 1
  channel := Matrix.diagonal ![1, 1 + Complex.I]
  dataTx := Matrix.of ![![1 + Complex.I, 1 - Complex.I], ![-1 + Complex.I, -1 - Complex.I]]
  pilotNoise := 0
  dataNoise := 0
  pilotRx := Matrix.diagonal ![1, 1 + Complex.I] * 1 + 0
  dataRx :=
    Matrix.diagonal ![1, 1 + Complex.I] *
        Matrix.of ![![1 + Complex.I, 1 - Complex.I], ![-1 + Complex.I, -1 - Complex.I]] + 0
  channelVar := 1 / 2
  noiseVar := 1 / 10

/-- `sampleUplinkRealizationFinTwo` satisfies `UplinkRealization.IsConsistent` and has nonzero
channel variance and noise variance. -/
theorem sampleUplinkRealizationFinTwo_consistent :
    sampleUplinkRealizationFinTwo.IsConsistent ∧
      0 < sampleUplinkRealizationFinTwo.channelVar ∧
      0 < sampleUplinkRealizationFinTwo.noiseVar := by
  refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
  · dsimp [sampleUplinkRealizationFinTwo]
    norm_num
  · dsimp [sampleUplinkRealizationFinTwo]
    norm_num

/-- Non-degenerate `L`-layer unfolded network weight configuration with positive weights. -/
noncomputable def sampleUnfoldedNetworkWeights (L : ℕ) : UnfoldedNetworkWeights L where
  initReg := 1 / 5
  layers := fun _ ↦ ⟨1 / 10, 1, 1, 1 / 5⟩

/-- Every layer in `sampleUnfoldedNetworkWeights L` has strictly positive penalty, temperature,
dual step, and regularization weights. -/
theorem sampleUnfoldedNetworkWeights_pos (L : ℕ) (l : Fin L) :
    0 < (sampleUnfoldedNetworkWeights L).initReg ∧
      0 < ((sampleUnfoldedNetworkWeights L).layers l).penalty ∧
      0 < ((sampleUnfoldedNetworkWeights L).layers l).temp ∧
      0 < ((sampleUnfoldedNetworkWeights L).layers l).dualStep ∧
      0 < ((sampleUnfoldedNetworkWeights L).layers l).regWeight := by
  dsimp [sampleUnfoldedNetworkWeights]
  norm_num

end Papers.arxiv_2308_08917
