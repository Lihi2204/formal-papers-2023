module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Wendel, John Baillieul, Joseph
   Hollmann, "On the complexity of linear systems: an approach via rate distortion theory and
   emulating systems", arXiv:2306.02435 (v1), https://arxiv.org/abs/2306.02435v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.InformationTheory.RateDistortion.BasicExtra
public import PaperLib.InformationTheory.RateDistortion.CodingTheoremExtra
public import PaperLib.InformationTheory.RateDistortion.GaussianExt
public import Papers.arxiv_2306_02435.StochasticLinearSystem

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Rate–Distortion Theory and Complexity of Stochastic Linear Systems

Formalization of Sections II–III of Wendel, Baillieul, and Hollmann (`arXiv:2306.02435v1`),
linking rate–distortion coding theorems and Gaussian reverse water-filling in `PaperLib`
to continuous-time stochastic linear system increments in `StochasticLinearSystem`.

## Main declarations
- **Section II (`thm:code-rate`, `lem:gaussian-source`)**: `sourceReproduction`,
  `reconstruct_eq_sourceReproduction`, `converse_source_coding_{bits,nats}`,
  `direct_source_coding_{bits,nats}`, `integrable_squaredEuclideanDistortion_multivariateGaussian`,
  `rateDistortion{,Bits}_multivariateGaussian_{ne_top,eq_zero_mean}`,
  `sInf_isAchievableRate{Nats,Bits}_multivariateGaussian`, `gaussian_source_rateDistortion_*`,
  `not_isAdmissible_zero_multivariateGaussian`.
- **Section III (`prop:lti-code-rate-dx`, `defn:complexity`, `prop:max-code-rate`,
  `cor:sampling-rate-capacity`)**: `systemComplexity{Nats,Bits}`, `ltiSystemComplexity{Nats,Bits}`,
  `ltiEquilibriumComplexity{Nats,Bits}`, `smallDistortionApproxNats`, Proposition III.1 and
  Definition III.1 theorems, Proposition III.2 equilibrium bound and convergence (`R_{Δt} → R_∞`),
  Lyapunov stability converse (`isHurwitzStable_iff_exists_posSemidef_lyapunov`), unbounded growth,
  and `cor_sampling_rate_capacity`.

## Source correspondence & errata
Sections II–III of `rate-distortion-final.tex` (`arXiv:2306.02435v1`): direct coding needs
finite reference distortion and `D > 0` (`R = ∞` at `D = 0` for `N.PosDef`, `Δt > 0`);
`R_{Δt}(D) = max 0 (\tilde{R}_{Δt}(D))` holds generally only in dimension `1`, while
`R_{Δt} ≤ R_∞` and `R_{Δt}(D) → R_∞(D)` (`D > 0`) hold in all dimensions; Hurwitz stability
equals existence of a `PosSemidef` Lyapunov solution.
-/

public section

namespace Papers.arxiv_2306_02435

open Filter InformationTheory InformationTheory.RateDistortion MeasureTheory ProbabilityTheory
open Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Source Reproductions, Theorem II.1, and Lemma II.2 -/

section RateDistortionReview

/-- Reproduction map `g ∘ f` formed by composing compressor `f` and decompressor `g`. -/
def sourceReproduction {α β γ : Type*} (f : α → γ) (g : γ → β) (x : α) : β := g (f x)
theorem sourceReproduction_def {α β γ : Type*} (f : α → γ) (g : γ → β) :
    sourceReproduction f g = fun x ↦ g (f x) := by rfl
@[simp] theorem sourceReproduction_apply {α β γ : Type*} (f : α → γ) (g : γ → β) (x : α) :
    sourceReproduction f g x = g (f x) := by rfl

/-- The reconstruction map of a block source code equals `sourceReproduction C.encode C.decode`. -/
theorem reconstruct_eq_sourceReproduction {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {K L : ℕ} (C : BlockSourceCode α β K L) :
    C.reconstruct = sourceReproduction C.encode C.decode :=
  funext fun x ↦ by rw [C.reconstruct_apply, sourceReproduction_apply]

/-- **Rate–distortion coding converse (bits)**. -/
theorem converse_source_coding_bits {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ρ : α → β → ℝ) {D : ℝ} (hD : 0 ≤ D)
    {K L : ℕ} (hK : 0 < K) (hL : 0 < L) (C : BlockSourceCode α β K L)
    (hlt : ENNReal.ofReal C.rateBits < rateDistortionBits μ ρ D) :
    ENNReal.ofReal D < C.expectedDistortion μ ρ ∧ ¬ C.IsAdmissible μ ρ D :=
  let h := C.lt_expectedDistortion_of_rateBits_lt hK hL μ ρ hD hlt
  ⟨h, fun hadm ↦ not_le_of_gt h ((C.isAdmissible_iff μ ρ D).mp hadm)⟩

/-- **Rate–distortion coding converse (nats)**. -/
theorem converse_source_coding_nats {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ρ : α → β → ℝ) {D : ℝ} (hD : 0 ≤ D)
    {K L : ℕ} (hK : 0 < K) (hL : 0 < L) (C : BlockSourceCode α β K L)
    (hlt : ENNReal.ofReal C.rateNats < rateDistortion μ ρ D) :
    ENNReal.ofReal D < C.expectedDistortion μ ρ ∧ ¬ C.IsAdmissible μ ρ D :=
  let h := C.lt_expectedDistortion_of_rateNats_lt hK hL μ ρ hD hlt
  ⟨h, fun hadm ↦ not_le_of_gt h ((C.isAdmissible_iff μ ρ D).mp hadm)⟩

/-- **Rate–distortion coding direct theorem (bits)**. -/
theorem direct_source_coding_bits {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ρ : α → β → ℝ)
    (hρ_meas : Measurable (Function.uncurry ρ)) (hρ_nonneg : ∀ x y, 0 ≤ ρ x y)
    (href : ∃ y₀ : β, Integrable (fun x ↦ ρ x y₀) μ) {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε)
    (hfin : rateDistortionBits μ ρ D ≠ ∞) :
    ∃ K L : ℕ, 0 < K ∧ 0 < L ∧ ∃ C : BlockSourceCode α β K L,
      C.rateBits < (rateDistortionBits μ ρ D).toReal + ε ∧ C.IsAdmissible μ ρ (D + ε) :=
  exists_blockSourceCode_rateBits_lt_and_isAdmissible μ ρ hρ_meas hρ_nonneg href hD hε hfin

/-- **Rate–distortion coding direct theorem (nats)**. -/
theorem direct_source_coding_nats {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ρ : α → β → ℝ)
    (hρ_meas : Measurable (Function.uncurry ρ)) (hρ_nonneg : ∀ x y, 0 ≤ ρ x y)
    (href : ∃ y₀ : β, Integrable (fun x ↦ ρ x y₀) μ) {D ε : ℝ} (hD : 0 ≤ D) (hε : 0 < ε)
    (hfin : rateDistortion μ ρ D ≠ ∞) :
    ∃ K L : ℕ, 0 < K ∧ 0 < L ∧ ∃ C : BlockSourceCode α β K L,
      C.rateNats < (rateDistortion μ ρ D).toReal + ε ∧ C.IsAdmissible μ ρ (D + ε) :=
  exists_blockSourceCode_rateNats_lt_and_isAdmissible μ ρ hρ_meas hρ_nonneg href hD hε hfin

end RateDistortionReview

section MultivariateGaussianRD

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared Euclidean distortion to `y₀` is integrable under any multivariate Gaussian measure. -/
theorem integrable_squaredEuclideanDistortion_multivariateGaussian
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (y₀ : EuclideanSpace ℝ ι) :
    Integrable (fun x ↦ squaredEuclideanDistortion x y₀) (multivariateGaussian μ S) := by
  simpa only [squaredEuclideanDistortion_apply, Pi.sub_apply, id_eq] using
    ((IsGaussian.memLp_two_id (μ := multivariateGaussian μ S)).sub
      (memLp_const y₀)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)

/-- Finiteness (nats) of the multivariate Gaussian rate–distortion function for `D > 0`. -/
theorem rateDistortion_multivariateGaussian_ne_top (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {D : ℝ} (hD : 0 < D) :
    rateDistortion (multivariateGaussian μ S) squaredEuclideanDistortion D ≠ ∞ :=
  (rateDistortion_multivariateGaussian μ hS hD).symm ▸ ENNReal.ofReal_ne_top

/-- Finiteness (bits) of the multivariate Gaussian rate–distortion function for `D > 0`. -/
theorem rateDistortionBits_multivariateGaussian_ne_top (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {D : ℝ} (hD : 0 < D) :
    rateDistortionBits (multivariateGaussian μ S) squaredEuclideanDistortion D ≠ ∞ := by
  rw [rateDistortionBits_def]; exact ENNReal.div_ne_top
    (rateDistortion_multivariateGaussian_ne_top μ hS hD)
    (ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num))).ne'

/-- Mean-invariance (nats) of the multivariate Gaussian rate–distortion function. -/
theorem rateDistortion_multivariateGaussian_eq_zero_mean (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (D : ℝ) :
    rateDistortion (multivariateGaussian μ S) squaredEuclideanDistortion D =
      rateDistortion (multivariateGaussian 0 S) squaredEuclideanDistortion D :=
  le_antisymm
    (rateDistortion_multivariateGaussian_mono μ 0 hS hS (by simpa using Matrix.PosSemidef.zero) D)
    (rateDistortion_multivariateGaussian_mono 0 μ hS hS (by simpa using Matrix.PosSemidef.zero) D)

/-- Mean-invariance (bits) of the multivariate Gaussian rate–distortion function. -/
theorem rateDistortionBits_multivariateGaussian_eq_zero_mean (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (D : ℝ) :
    rateDistortionBits (multivariateGaussian μ S) squaredEuclideanDistortion D =
      rateDistortionBits (multivariateGaussian 0 S) squaredEuclideanDistortion D := by
  simp only [rateDistortionBits_def, rateDistortion_multivariateGaussian_eq_zero_mean μ hS D]

/-- Operational infimum of achievable nat rates equals `rateDistortion` for Gaussians (`D > 0`). -/
theorem sInf_isAchievableRateNats_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {D : ℝ} (hD : 0 < D) :
    sInf {R : ℝ | IsAchievableRateNats (multivariateGaussian μ S) squaredEuclideanDistortion D R} =
      (rateDistortion (multivariateGaussian μ S) squaredEuclideanDistortion D).toReal :=
  sInf_isAchievableRateNats (multivariateGaussian μ S) squaredEuclideanDistortion
    measurable_squaredEuclideanDistortion squaredEuclideanDistortion_nonneg
    ⟨0, integrable_squaredEuclideanDistortion_multivariateGaussian μ S 0⟩
    ⟨D / 2, by positivity, half_lt_self hD,
      rateDistortion_multivariateGaussian_ne_top μ hS (half_pos hD)⟩

/-- Operational infimum of achievable bit rates equals `rateDistortionBits` (`D > 0`). -/
theorem sInf_isAchievableRateBits_multivariateGaussian (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {D : ℝ} (hD : 0 < D) :
    sInf {R : ℝ | IsAchievableRateBits (multivariateGaussian μ S) squaredEuclideanDistortion D R} =
      (rateDistortionBits (multivariateGaussian μ S) squaredEuclideanDistortion D).toReal :=
  sInf_isAchievableRateBits (multivariateGaussian μ S) squaredEuclideanDistortion
    measurable_squaredEuclideanDistortion squaredEuclideanDistortion_nonneg
    ⟨0, integrable_squaredEuclideanDistortion_multivariateGaussian μ S 0⟩
    ⟨D / 2, by positivity, half_lt_self hD,
      rateDistortionBits_multivariateGaussian_ne_top μ hS (half_pos hD)⟩

/-- **Gaussian reverse water-filling (explicit water level)** (`D > 0`). -/
theorem gaussian_source_rateDistortion_waterFill (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {D θ : ℝ} (hD : 0 < D)
    (hθ : ∑ i, waterFillDistortion hS.isHermitian.eigenvalues θ i = D) :
    rateDistortion (multivariateGaussian μ S) squaredEuclideanDistortion D =
      ENNReal.ofReal (2⁻¹ * ∑ i : ι, posLog (hS.isHermitian.eigenvalues i /
        waterFillDistortion hS.isHermitian.eigenvalues θ i)) :=
  rateDistortion_multivariateGaussian_of_waterFill μ hS hD hθ

/-- **Gaussian reverse water-filling (canonical water level)** (`D > 0`). -/
theorem gaussian_source_rateDistortion_waterFillLevel (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {D : ℝ} (hD : 0 < D) :
    rateDistortion (multivariateGaussian μ S) squaredEuclideanDistortion D =
      ENNReal.ofReal (2⁻¹ * ∑ i : ι, posLog (hS.isHermitian.eigenvalues i /
        waterFillDistortion hS.isHermitian.eigenvalues
          (waterFillLevel hS.isHermitian.eigenvalues D) i)) :=
  rateDistortion_multivariateGaussian μ hS hD

/-- **Small-distortion Gaussian log-determinant formula** when `D / |ι| ≤ λ_i(S)`. -/
theorem gaussian_source_rateDistortion_small_distortion [Nonempty ι] (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {D : ℝ} (hD : 0 < D)
    (hsmall : ∀ i : ι, D / (Fintype.card ι : ℝ) ≤ hS.isHermitian.eigenvalues i) :
    rateDistortion (multivariateGaussian μ S) squaredEuclideanDistortion D =
      ENNReal.ofReal (2⁻¹ * Real.log S.det -
        2⁻¹ * Real.log (((D / (Fintype.card ι : ℝ)) • (1 : Matrix ι ι ℝ)).det)) :=
  rateDistortion_multivariateGaussian_of_div_le_det μ hS hD hsmall

/-- At `D = 0`, any positive definite multivariate Gaussian on nonempty `ι` has rate `∞` (nats). -/
theorem gaussian_source_rateDistortion_zero [Nonempty ι] (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    rateDistortion (multivariateGaussian μ S) squaredEuclideanDistortion 0 = ∞ :=
  rateDistortion_multivariateGaussian_zero μ hS

/-- At `D = 0`, any positive definite multivariate Gaussian on nonempty `ι` has rate `∞` (bits). -/
theorem gaussian_source_rateDistortionBits_zero [Nonempty ι] (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    rateDistortionBits (multivariateGaussian μ S) squaredEuclideanDistortion 0 = ∞ := by
  rw [rateDistortionBits_def, gaussian_source_rateDistortion_zero μ hS,
    ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]

/-- No finite `(K, L)` block source code (`K, L ≥ 1`) is `0`-admissible for a `PosDef` Gaussian. -/
theorem not_isAdmissible_zero_multivariateGaussian [Nonempty ι] (μ : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {K L : ℕ} (hK : 0 < K) (hL : 0 < L)
    (C : BlockSourceCode (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) K L) :
    ¬ C.IsAdmissible (multivariateGaussian μ S) squaredEuclideanDistortion 0 :=
  (converse_source_coding_nats (multivariateGaussian μ S) squaredEuclideanDistortion le_rfl hK hL C
    ((gaussian_source_rateDistortion_zero μ hS).symm ▸ ENNReal.ofReal_lt_top)).2

end MultivariateGaussianRD

/-! ### 2. System Complexity, Proposition III.1, and Definition III.1 -/

section ComplexityDefinitionsAndPropIII1

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- System complexity (in nats per sample) of `dx = A(t)x dt + dw` at `(t, Δt, D)`. -/
noncomputable def systemComplexityNats (A : ℝ → Matrix n n ℝ) (N : Matrix n n ℝ) (t Δt D : ℝ) :
    ℝ≥0∞ :=
  rateDistortion (multivariateGaussian 0 (processNoiseGramian A N t Δt))
    squaredEuclideanDistortion D
theorem systemComplexityNats_def : (systemComplexityNats (n := n)) = fun A N t Δt D ↦
    rateDistortion (multivariateGaussian 0 (processNoiseGramian A N t Δt))
      squaredEuclideanDistortion D := by rfl
@[simp] theorem systemComplexityNats_apply (A : ℝ → Matrix n n ℝ) (N : Matrix n n ℝ) (t Δt D : ℝ) :
    systemComplexityNats A N t Δt D = rateDistortion
      (multivariateGaussian 0 (processNoiseGramian A N t Δt)) squaredEuclideanDistortion D := by
  rfl

/-- System complexity (in bits per sample) of `dx = A(t)x dt + dw` at `(t, Δt, D)`. -/
noncomputable def systemComplexityBits (A : ℝ → Matrix n n ℝ) (N : Matrix n n ℝ) (t Δt D : ℝ) :
    ℝ≥0∞ :=
  rateDistortionBits (multivariateGaussian 0 (processNoiseGramian A N t Δt))
    squaredEuclideanDistortion D
theorem systemComplexityBits_def : (systemComplexityBits (n := n)) = fun A N t Δt D ↦
    rateDistortionBits (multivariateGaussian 0 (processNoiseGramian A N t Δt))
      squaredEuclideanDistortion D := by rfl
@[simp] theorem systemComplexityBits_apply (A : ℝ → Matrix n n ℝ) (N : Matrix n n ℝ) (t Δt D : ℝ) :
    systemComplexityBits A N t Δt D = rateDistortionBits
      (multivariateGaussian 0 (processNoiseGramian A N t Δt)) squaredEuclideanDistortion D := by
  rfl

/-- Time-invariant LTI system complexity (in nats per sample) at `(Δt, D)`. -/
noncomputable def ltiSystemComplexityNats (A N : Matrix n n ℝ) (Δt D : ℝ) : ℝ≥0∞ :=
  rateDistortion (multivariateGaussian 0 (ltiNoiseGramian A N Δt)) squaredEuclideanDistortion D
theorem ltiSystemComplexityNats_def : (ltiSystemComplexityNats (n := n)) = fun A N Δt D ↦
    rateDistortion (multivariateGaussian 0 (ltiNoiseGramian A N Δt))
      squaredEuclideanDistortion D := by rfl
@[simp] theorem ltiSystemComplexityNats_apply (A N : Matrix n n ℝ) (Δt D : ℝ) :
    ltiSystemComplexityNats A N Δt D = rateDistortion
      (multivariateGaussian 0 (ltiNoiseGramian A N Δt)) squaredEuclideanDistortion D := by rfl

/-- Time-invariant LTI system complexity (in bits per sample) at `(Δt, D)`. -/
noncomputable def ltiSystemComplexityBits (A N : Matrix n n ℝ) (Δt D : ℝ) : ℝ≥0∞ :=
  rateDistortionBits (multivariateGaussian 0 (ltiNoiseGramian A N Δt)) squaredEuclideanDistortion D
theorem ltiSystemComplexityBits_def : (ltiSystemComplexityBits (n := n)) = fun A N Δt D ↦
    rateDistortionBits (multivariateGaussian 0 (ltiNoiseGramian A N Δt))
      squaredEuclideanDistortion D := by rfl
@[simp] theorem ltiSystemComplexityBits_apply (A N : Matrix n n ℝ) (Δt D : ℝ) :
    ltiSystemComplexityBits A N Δt D = rateDistortionBits
      (multivariateGaussian 0 (ltiNoiseGramian A N Δt)) squaredEuclideanDistortion D := by rfl

/-- Equilibrium complexity `R_∞(D)` (nats) evaluated at `ltiInfiniteGramian A N`. -/
noncomputable def ltiEquilibriumComplexityNats (A N : Matrix n n ℝ) (D : ℝ) : ℝ≥0∞ :=
  rateDistortion (multivariateGaussian 0 (ltiInfiniteGramian A N)) squaredEuclideanDistortion D
theorem ltiEquilibriumComplexityNats_def : (ltiEquilibriumComplexityNats (n := n)) = fun A N D ↦
    rateDistortion (multivariateGaussian 0 (ltiInfiniteGramian A N))
      squaredEuclideanDistortion D := by rfl
@[simp] theorem ltiEquilibriumComplexityNats_apply (A N : Matrix n n ℝ) (D : ℝ) :
    ltiEquilibriumComplexityNats A N D = rateDistortion
      (multivariateGaussian 0 (ltiInfiniteGramian A N)) squaredEuclideanDistortion D := by rfl

/-- Equilibrium complexity `R_∞(D)` (bits) evaluated at `ltiInfiniteGramian A N`. -/
noncomputable def ltiEquilibriumComplexityBits (A N : Matrix n n ℝ) (D : ℝ) : ℝ≥0∞ :=
  rateDistortionBits (multivariateGaussian 0 (ltiInfiniteGramian A N)) squaredEuclideanDistortion D
theorem ltiEquilibriumComplexityBits_def : (ltiEquilibriumComplexityBits (n := n)) = fun A N D ↦
    rateDistortionBits (multivariateGaussian 0 (ltiInfiniteGramian A N))
      squaredEuclideanDistortion D := by rfl
@[simp] theorem ltiEquilibriumComplexityBits_apply (A N : Matrix n n ℝ) (D : ℝ) :
    ltiEquilibriumComplexityBits A N D = rateDistortionBits
      (multivariateGaussian 0 (ltiInfiniteGramian A N)) squaredEuclideanDistortion D := by rfl

/-- Smooth small-distortion auxiliary curve `\tilde{R}_{Δt}(D)`. -/
noncomputable def smallDistortionApproxNats (A N : Matrix n n ℝ) (Δt D : ℝ) : ℝ :=
  2⁻¹ * Real.log (ltiNoiseGramian A N Δt).det -
    2⁻¹ * Real.log (((D / (Fintype.card n : ℝ)) • (1 : Matrix n n ℝ)).det)
theorem smallDistortionApproxNats_def : (smallDistortionApproxNats (n := n)) = fun A N Δt D ↦
    2⁻¹ * Real.log (ltiNoiseGramian A N Δt).det -
      2⁻¹ * Real.log (((D / (Fintype.card n : ℝ)) • (1 : Matrix n n ℝ)).det) := by rfl
@[simp] theorem smallDistortionApproxNats_apply (A N : Matrix n n ℝ) (Δt D : ℝ) :
    smallDistortionApproxNats A N Δt D = 2⁻¹ * Real.log (ltiNoiseGramian A N Δt).det -
      2⁻¹ * Real.log (((D / (Fintype.card n : ℝ)) • (1 : Matrix n n ℝ)).det) := by rfl

omit [Fintype n] [DecidableEq n] in
private lemma posSemidef_mul_transpose {m : Type*} [Finite n] [Fintype m] (G : Matrix n m ℝ) :
    (G * Gᵀ).PosSemidef := by
  cases nonempty_fintype n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial], fun v ↦ ?_⟩
  rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Rate–distortion function (nats) of `stateIncrement` equals `systemComplexityNats`. -/
theorem rateDistortion_stateIncrement_eq_systemComplexity {m Ω : Type*} [Fintype m]
    [MeasurableSpace Ω] {P : Measure Ω} {B : m → ℝ≥0 → Ω → ℝ}
    (hB : ∀ k, IsPreBrownianReal (B k) P) (hB_indep : iIndepFun (fun k ω t ↦ B k t ω) P)
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (G : Matrix n m ℝ)
    (x_t : EuclideanSpace ℝ n) (t Δt : ℝ≥0) (D : ℝ) :
    rateDistortion (P.map (stateIncrement hB hA G x_t t Δt)) squaredEuclideanDistortion D =
      systemComplexityNats A (G * Gᵀ) (t : ℝ) (Δt : ℝ) D :=
  (hasLaw_stateIncrement hB hB_indep hA G x_t t Δt).map_eq ▸
    rateDistortion_multivariateGaussian_eq_zero_mean _
      (posSemidef_processNoiseGramian hA (posSemidef_mul_transpose G) (t : ℝ) Δt.coe_nonneg) D

/-- Bit-rate counterpart of `rateDistortion_stateIncrement_eq_systemComplexity`. -/
theorem rateDistortionBits_stateIncrement_eq_systemComplexityBits {m Ω : Type*} [Fintype m]
    [MeasurableSpace Ω] {P : Measure Ω} {B : m → ℝ≥0 → Ω → ℝ}
    (hB : ∀ k, IsPreBrownianReal (B k) P) (hB_indep : iIndepFun (fun k ω t ↦ B k t ω) P)
    {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (G : Matrix n m ℝ)
    (x_t : EuclideanSpace ℝ n) (t Δt : ℝ≥0) (D : ℝ) :
    rateDistortionBits (P.map (stateIncrement hB hA G x_t t Δt)) squaredEuclideanDistortion D =
      systemComplexityBits A (G * Gᵀ) (t : ℝ) (Δt : ℝ) D := by
  simp only [systemComplexityBits_apply, rateDistortionBits_def, ← systemComplexityNats_apply,
    ← rateDistortion_stateIncrement_eq_systemComplexity hB hB_indep hA G x_t t Δt D]

omit [DecidableEq n] in
private lemma half_sum_posLog_nonneg (f : n → ℝ) : 0 ≤ 2⁻¹ * ∑ i : n, posLog (f i) :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ posLog_nonneg _)

private lemma small_distortion_nonneg [Nonempty n] {S : Matrix n n ℝ} (hS : S.PosDef) {D : ℝ}
    (hD : 0 < D) (hsm : ∀ i : n, D / (Fintype.card n : ℝ) ≤ hS.isHermitian.eigenvalues i) :
    0 ≤ 2⁻¹ * Real.log S.det -
      2⁻¹ * Real.log (((D / (Fintype.card n : ℝ)) • (1 : Matrix n n ℝ)).det) := by
  have hθ : 0 < D / (Fintype.card n : ℝ) := div_pos hD (Nat.cast_pos.mpr Fintype.card_pos)
  have hdet : Real.log S.det = ∑ i : n, Real.log (hS.isHermitian.eigenvalues i) := by
    rw [show S.det = ∏ i, hS.isHermitian.eigenvalues i by
      simpa using hS.isHermitian.det_eq_prod_eigenvalues]
    exact Real.log_prod fun i _ ↦ (hS.eigenvalues_pos i).ne'
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ Real.log_le_log hθ (hsm i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hdet] at hsum
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Real.log_pow]; linarith

private lemma prop_increment_nats_sInf {A : ℝ → Matrix n n ℝ} {N : Matrix n n ℝ}
    (x_t : EuclideanSpace ℝ n) {t Δt D val : ℝ} (hD : 0 < D) (hval : 0 ≤ val)
    (hW : (processNoiseGramian A N t Δt).PosSemidef)
    (hnats : systemComplexityNats A N t Δt D = ENNReal.ofReal val) :
    systemComplexityNats A N t Δt D = ENNReal.ofReal val ∧ sInf {R : ℝ | IsAchievableRateNats
      (multivariateGaussian (stateIncrementMean A x_t t Δt) (processNoiseGramian A N t Δt))
      squaredEuclideanDistortion D R} = val :=
  ⟨hnats, by rw [sInf_isAchievableRateNats_multivariateGaussian _ hW hD,
    rateDistortion_multivariateGaussian_eq_zero_mean _ hW D, ← systemComplexityNats_apply, hnats,
    ENNReal.toReal_ofReal hval]⟩

private lemma prop_increment_bits_of_nats {A : ℝ → Matrix n n ℝ} {N : Matrix n n ℝ}
    (x_t : EuclideanSpace ℝ n) {t Δt D val : ℝ} (hD : 0 < D) (hval : 0 ≤ val)
    (hW : (processNoiseGramian A N t Δt).PosSemidef)
    (hnats : systemComplexityNats A N t Δt D = ENNReal.ofReal val) :
    systemComplexityBits A N t Δt D = ENNReal.ofReal (val / Real.log 2) ∧
      sInf {R : ℝ | IsAchievableRateBits
        (multivariateGaussian (stateIncrementMean A x_t t Δt) (processNoiseGramian A N t Δt))
        squaredEuclideanDistortion D R} = val / Real.log 2 :=
  ⟨by rw [systemComplexityBits_apply, rateDistortionBits_def, ← systemComplexityNats_apply, hnats,
      ENNReal.ofReal_div_of_pos (Real.log_pos (by norm_num))],
   by rw [sInf_isAchievableRateBits_multivariateGaussian _ hW hD,
      rateDistortionBits_multivariateGaussian_eq_zero_mean _ hW D, ← systemComplexityBits_apply,
      systemComplexityBits_apply, toReal_rateDistortionBits, ← systemComplexityNats_apply, hnats,
      ENNReal.toReal_ofReal hval]⟩

/-- **Proposition III.1 (small-distortion formula and operational rate, nats)**. -/
theorem prop_increment_code_rate_small_distortion [Nonempty n] {A : ℝ → Matrix n n ℝ}
    (hA : Continuous A) {N : Matrix n n ℝ} (hN : N.PosDef) (x_t : EuclideanSpace ℝ n)
    {t Δt D : ℝ} (hΔt : 0 < Δt) (hD : 0 < D)
    (hsmall : ∀ i : n, D / (Fintype.card n : ℝ) ≤
      (posDef_processNoiseGramian hA hN t hΔt).isHermitian.eigenvalues i) :
    let val := 2⁻¹ * Real.log (processNoiseGramian A N t Δt).det -
      2⁻¹ * Real.log (((D / (Fintype.card n : ℝ)) • (1 : Matrix n n ℝ)).det)
    systemComplexityNats A N t Δt D = ENNReal.ofReal val ∧
      sInf {R : ℝ | IsAchievableRateNats
        (multivariateGaussian (stateIncrementMean A x_t t Δt) (processNoiseGramian A N t Δt))
        squaredEuclideanDistortion D R} = val :=
  have hW := posDef_processNoiseGramian hA hN t hΔt
  prop_increment_nats_sInf x_t hD (small_distortion_nonneg hW hD hsmall) hW.posSemidef
    ((systemComplexityNats_apply A N t Δt D).symm ▸
      gaussian_source_rateDistortion_small_distortion 0 hW hD hsmall)

/-- **Proposition III.1 (small-distortion formula and operational rate, bits)**. -/
theorem prop_increment_code_rate_small_distortion_bits [Nonempty n] {A : ℝ → Matrix n n ℝ}
    (hA : Continuous A) {N : Matrix n n ℝ} (hN : N.PosDef) (x_t : EuclideanSpace ℝ n)
    {t Δt D : ℝ} (hΔt : 0 < Δt) (hD : 0 < D)
    (hsmall : ∀ i : n, D / (Fintype.card n : ℝ) ≤
      (posDef_processNoiseGramian hA hN t hΔt).isHermitian.eigenvalues i) :
    let val := (2⁻¹ * Real.log (processNoiseGramian A N t Δt).det -
      2⁻¹ * Real.log (((D / (Fintype.card n : ℝ)) • (1 : Matrix n n ℝ)).det)) / Real.log 2
    systemComplexityBits A N t Δt D = ENNReal.ofReal val ∧
      sInf {R : ℝ | IsAchievableRateBits
        (multivariateGaussian (stateIncrementMean A x_t t Δt) (processNoiseGramian A N t Δt))
        squaredEuclideanDistortion D R} = val :=
  have hW := posDef_processNoiseGramian hA hN t hΔt
  prop_increment_bits_of_nats x_t hD (small_distortion_nonneg hW hD hsmall) hW.posSemidef
    (prop_increment_code_rate_small_distortion hA hN x_t hΔt hD hsmall).1

/-- **Proposition III.1 (general reverse water-filling, nats)**. -/
theorem prop_increment_code_rate_waterFill {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    {N : Matrix n n ℝ} (hN : N.PosSemidef) (x_t : EuclideanSpace ℝ n) {t Δt D : ℝ}
    (hΔt : 0 ≤ Δt) (hD : 0 < D) :
    let hW := posSemidef_processNoiseGramian hA hN t hΔt
    let val := 2⁻¹ * ∑ i : n, posLog (hW.isHermitian.eigenvalues i /
      waterFillDistortion hW.isHermitian.eigenvalues
        (waterFillLevel hW.isHermitian.eigenvalues D) i)
    systemComplexityNats A N t Δt D = ENNReal.ofReal val ∧
      sInf {R : ℝ | IsAchievableRateNats
        (multivariateGaussian (stateIncrementMean A x_t t Δt) (processNoiseGramian A N t Δt))
        squaredEuclideanDistortion D R} = val :=
  have hW := posSemidef_processNoiseGramian hA hN t hΔt
  prop_increment_nats_sInf x_t hD (half_sum_posLog_nonneg _) hW
    ((systemComplexityNats_apply A N t Δt D).symm ▸
      gaussian_source_rateDistortion_waterFillLevel 0 hW hD)

/-- **Proposition III.1 (general reverse water-filling, bits)**. -/
theorem prop_increment_code_rate_waterFill_bits {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    {N : Matrix n n ℝ} (hN : N.PosSemidef) (x_t : EuclideanSpace ℝ n) {t Δt D : ℝ}
    (hΔt : 0 ≤ Δt) (hD : 0 < D) :
    let hW := posSemidef_processNoiseGramian hA hN t hΔt
    let val := (2⁻¹ * ∑ i : n, posLog (hW.isHermitian.eigenvalues i /
      waterFillDistortion hW.isHermitian.eigenvalues
        (waterFillLevel hW.isHermitian.eigenvalues D) i)) / Real.log 2
    systemComplexityBits A N t Δt D = ENNReal.ofReal val ∧
      sInf {R : ℝ | IsAchievableRateBits
        (multivariateGaussian (stateIncrementMean A x_t t Δt) (processNoiseGramian A N t Δt))
        squaredEuclideanDistortion D R} = val :=
  prop_increment_bits_of_nats x_t hD (half_sum_posLog_nonneg _)
    (posSemidef_processNoiseGramian hA hN t hΔt)
    (prop_increment_code_rate_waterFill hA hN x_t hΔt hD).1

/-- At `D = 0`, `systemComplexityNats = ∞` for `N.PosDef` and `Δt > 0`. -/
theorem systemComplexityNats_zero_of_posDef [Nonempty n] {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    {N : Matrix n n ℝ} (hN : N.PosDef) (t : ℝ) {Δt : ℝ} (hΔt : 0 < Δt) :
    systemComplexityNats A N t Δt 0 = ∞ :=
  (systemComplexityNats_apply A N t Δt 0).symm ▸
    gaussian_source_rateDistortion_zero 0 (posDef_processNoiseGramian hA hN t hΔt)

/-- At `D = 0`, `systemComplexityBits = ∞` for `N.PosDef` and `Δt > 0`. -/
theorem systemComplexityBits_zero_of_posDef [Nonempty n] {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    {N : Matrix n n ℝ} (hN : N.PosDef) (t : ℝ) {Δt : ℝ} (hΔt : 0 < Δt) :
    systemComplexityBits A N t Δt 0 = ∞ :=
  (systemComplexityBits_apply A N t Δt 0).symm ▸
    gaussian_source_rateDistortionBits_zero 0 (posDef_processNoiseGramian hA hN t hΔt)

/-- **Definition III.1 (time invariance, nats)**. -/
theorem systemComplexityNats_const_eq_lti (A N : Matrix n n ℝ) (t Δt D : ℝ) :
    systemComplexityNats (fun _ ↦ A) N t Δt D = ltiSystemComplexityNats A N Δt D := by
  simp [processNoiseGramian_const_eq_ltiNoiseGramian]

/-- **Definition III.1 (time invariance, bits)**. -/
theorem systemComplexityBits_const_eq_lti (A N : Matrix n n ℝ) (t Δt D : ℝ) :
    systemComplexityBits (fun _ ↦ A) N t Δt D = ltiSystemComplexityBits A N Δt D := by
  simp [processNoiseGramian_const_eq_ltiNoiseGramian]

/-- **Definition III.1 (time invariance)** in both nats and bits. -/
theorem systemComplexity_const_eq_lti (A N : Matrix n n ℝ) (t Δt D : ℝ) :
    systemComplexityNats (fun _ ↦ A) N t Δt D = ltiSystemComplexityNats A N Δt D ∧
      systemComplexityBits (fun _ ↦ A) N t Δt D = ltiSystemComplexityBits A N Δt D :=
  ⟨systemComplexityNats_const_eq_lti A N t Δt D, systemComplexityBits_const_eq_lti A N t Δt D⟩

/-- **Definition III.1 (fidelity antitonicity, nats)**. -/
theorem systemComplexityNats_antitone_distortion (A : ℝ → Matrix n n ℝ) (N : Matrix n n ℝ)
    (t Δt : ℝ) {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) :
    systemComplexityNats A N t Δt D₂ ≤ systemComplexityNats A N t Δt D₁ :=
  rateDistortion_antitone _ _ hD

/-- **Definition III.1 (fidelity antitonicity, bits)**. -/
theorem systemComplexityBits_antitone_distortion (A : ℝ → Matrix n n ℝ) (N : Matrix n n ℝ)
    (t Δt : ℝ) {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) :
    systemComplexityBits A N t Δt D₂ ≤ systemComplexityBits A N t Δt D₁ :=
  rateDistortionBits_antitone _ _ hD

/-- Fidelity antitonicity (nats) for `ltiSystemComplexityNats`. -/
theorem ltiSystemComplexityNats_antitone_distortion (A N : Matrix n n ℝ) (Δt : ℝ)
    {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) :
    ltiSystemComplexityNats A N Δt D₂ ≤ ltiSystemComplexityNats A N Δt D₁ :=
  rateDistortion_antitone _ _ hD

/-- Fidelity antitonicity (bits) for `ltiSystemComplexityBits`. -/
theorem ltiSystemComplexityBits_antitone_distortion (A N : Matrix n n ℝ) (Δt : ℝ)
    {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) :
    ltiSystemComplexityBits A N Δt D₂ ≤ ltiSystemComplexityBits A N Δt D₁ :=
  rateDistortionBits_antitone _ _ hD

/-- **Definition III.1 (sampling-interval monotonicity, nats)**. -/
theorem ltiSystemComplexityNats_mono_interval (A : Matrix n n ℝ) {N : Matrix n n ℝ}
    (hN : N.PosSemidef) {Δt₁ Δt₂ : ℝ} (h₁ : 0 ≤ Δt₁) (h₁₂ : Δt₁ ≤ Δt₂) (D : ℝ) :
    ltiSystemComplexityNats A N Δt₁ D ≤ ltiSystemComplexityNats A N Δt₂ D :=
  rateDistortion_multivariateGaussian_mono 0 0 (posSemidef_ltiNoiseGramian A hN h₁)
    (posSemidef_ltiNoiseGramian A hN (h₁.trans h₁₂))
    (posSemidef_ltiNoiseGramian_sub_of_le A hN h₁₂) D

/-- **Definition III.1 (sampling-interval monotonicity, bits)**. -/
theorem ltiSystemComplexityBits_mono_interval (A : Matrix n n ℝ) {N : Matrix n n ℝ}
    (hN : N.PosSemidef) {Δt₁ Δt₂ : ℝ} (h₁ : 0 ≤ Δt₁) (h₁₂ : Δt₁ ≤ Δt₂) (D : ℝ) :
    ltiSystemComplexityBits A N Δt₁ D ≤ ltiSystemComplexityBits A N Δt₂ D := by
  rw [ltiSystemComplexityBits_apply, ltiSystemComplexityBits_apply, rateDistortionBits_def,
    rateDistortionBits_def]
  exact ENNReal.div_le_div_right (ltiSystemComplexityNats_mono_interval A hN h₁ h₁₂ D) _

/-- **Definition III.1 (attention / sampling-rate antitonicity, nats)**. -/
theorem ltiSystemComplexityNats_antitone_samplingRate (A : Matrix n n ℝ) {N : Matrix n n ℝ}
    (hN : N.PosSemidef) {fs₁ fs₂ : ℝ} (h₁ : 0 < fs₁) (h₁₂ : fs₁ ≤ fs₂) (D : ℝ) :
    ltiSystemComplexityNats A N (1 / fs₂) D ≤ ltiSystemComplexityNats A N (1 / fs₁) D :=
  ltiSystemComplexityNats_mono_interval A hN (div_nonneg zero_le_one (h₁.le.trans h₁₂))
    (one_div_le_one_div_of_le h₁ h₁₂) D

/-- **Definition III.1 (attention / sampling-rate antitonicity, bits)**. -/
theorem ltiSystemComplexityBits_antitone_samplingRate (A : Matrix n n ℝ) {N : Matrix n n ℝ}
    (hN : N.PosSemidef) {fs₁ fs₂ : ℝ} (h₁ : 0 < fs₁) (h₁₂ : fs₁ ≤ fs₂) (D : ℝ) :
    ltiSystemComplexityBits A N (1 / fs₂) D ≤ ltiSystemComplexityBits A N (1 / fs₁) D :=
  ltiSystemComplexityBits_mono_interval A hN (div_nonneg zero_le_one (h₁.le.trans h₁₂))
    (one_div_le_one_div_of_le h₁ h₁₂) D

end ComplexityDefinitionsAndPropIII1

/-! ### 3. Proposition III.2, Lyapunov Converse, Unbounded Growth, and Corollary III.3 -/

section PropositionIII2AndCorollaryIII3

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma posSemidef_ltiInfiniteGramian (A : Matrix n n ℝ) {N : Matrix n n ℝ}
    (hN : N.PosSemidef) : (ltiInfiniteGramian A N).PosSemidef :=
  (ltiInfiniteGramian_eq_infiniteControllabilityGramian_sqrt A hN).symm ▸
    Matrix.posSemidef_infiniteControllabilityGramian A (CFC.sqrt N)

/-- **Proposition III.2 (equilibrium upper bound, nats)** for all `0 ≤ Δt` and `D : ℝ`. -/
theorem ltiSystemComplexityNats_le_equilibrium {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    {N : Matrix n n ℝ} (hN : N.PosSemidef) {Δt : ℝ} (hΔt : 0 ≤ Δt) (D : ℝ) :
    ltiSystemComplexityNats A N Δt D ≤ ltiEquilibriumComplexityNats A N D :=
  rateDistortion_multivariateGaussian_mono 0 0 (posSemidef_ltiNoiseGramian A hN hΔt)
    (posSemidef_ltiInfiniteGramian A hN) (posSemidef_ltiInfiniteGramian_sub hA hN Δt) D

/-- **Proposition III.2 (equilibrium upper bound, bits)** for all `0 ≤ Δt` and `D : ℝ`. -/
theorem ltiSystemComplexityBits_le_equilibrium {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    {N : Matrix n n ℝ} (hN : N.PosSemidef) {Δt : ℝ} (hΔt : 0 ≤ Δt) (D : ℝ) :
    ltiSystemComplexityBits A N Δt D ≤ ltiEquilibriumComplexityBits A N D := by
  rw [ltiSystemComplexityBits_apply, ltiEquilibriumComplexityBits_apply, rateDistortionBits_def,
    rateDistortionBits_def]
  exact ENNReal.div_le_div_right (ltiSystemComplexityNats_le_equilibrium hA hN hΔt D) _

/-- Exact derivative of `smallDistortionApproxNats` when `ltiNoiseGramian A N Δt` is `PosDef`. -/
theorem hasDerivAt_smallDistortionApproxNats (A N : Matrix n n ℝ) {Δt : ℝ}
    (hW : (ltiNoiseGramian A N Δt).PosDef) (D : ℝ) :
    HasDerivAt (fun s ↦ smallDistortionApproxNats A N s D)
      ((2⁻¹ : ℝ) * ((ltiNoiseGramian A N Δt)⁻¹ *
        (A * ltiNoiseGramian A N Δt + ltiNoiseGramian A N Δt * Aᵀ + N)).trace) Δt := by
  simpa only [smallDistortionApproxNats_def] using
    (hasDerivAt_half_log_det_ltiNoiseGramian A N hW).sub_const _

/-- Asymptotic limit of `smallDistortionApproxNats` as `Δt → +∞` for Hurwitz `A` and `N.PosDef`.
-/
theorem tendsto_smallDistortionApproxNats_atTop {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    {N : Matrix n n ℝ} (hN : N.PosDef) (D : ℝ) :
    Tendsto (fun Δt ↦ smallDistortionApproxNats A N Δt D) atTop
      (𝓝 (2⁻¹ * Real.log (ltiInfiniteGramian A N).det -
        2⁻¹ * Real.log (((D / (Fintype.card n : ℝ)) • (1 : Matrix n n ℝ)).det))) := by
  have hlog := (Real.continuousAt_log (posDef_ltiInfiniteGramian hA hN).det_pos.ne').tendsto.comp
    ((Continuous.matrix_det continuous_id).continuousAt.tendsto.comp
      (tendsto_ltiNoiseGramian_atTop hA N))
  simpa only [smallDistortionApproxNats_def, Function.comp_apply, id_eq] using
    (hlog.const_mul (2⁻¹ : ℝ)).sub_const _

/-- Small-interval limit `Δt → 0⁺` of `smallDistortionApproxNats` to `-∞`. -/
theorem tendsto_smallDistortionApproxNats_nhdsGT_zero [Nonempty n] (A : Matrix n n ℝ)
    {N : Matrix n n ℝ} (hN : N.PosDef) (D : ℝ) :
    Tendsto (fun Δt ↦ smallDistortionApproxNats A N Δt D) (𝓝[>] 0) atBot := by
  have hcont : Continuous (ltiNoiseGramian A N) :=
    (funext (ltiNoiseGramian_eq_continuousControllabilityGramian_sqrt A hN.posSemidef)).symm ▸
      Matrix.continuous_continuousControllabilityGramian A (CFC.sqrt N)
  have htend0 : Tendsto (fun Δt ↦ (ltiNoiseGramian A N Δt).det) (𝓝[>] 0) (𝓝 0) := by
    have h0 := ((Continuous.matrix_det hcont).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [ltiNoiseGramian_zero, Matrix.det_zero] at h0
  simpa only [smallDistortionApproxNats_def, sub_eq_add_neg, Function.comp_apply] using
    ((Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨htend0, eventually_nhdsWithin_of_forall fun _ hΔt ↦
        (posDef_ltiNoiseGramian A hN hΔt).det_pos⟩)).const_mul_atBot
          (by positivity : (0 : ℝ) < 2⁻¹)).atBot_add tendsto_const_nhds

/-- Exact `1`-dimensional identity `R_{Δt}(D) = max 0 (\tilde{R}_{Δt}(D))`. -/
theorem ltiSystemComplexityNats_eq_max_smallDistortionApprox_of_card_one (A : Matrix n n ℝ)
    {N : Matrix n n ℝ} (hN : N.PosDef) (hcard : Fintype.card n = 1) {Δt D : ℝ}
    (hΔt : 0 < Δt) (hD : 0 < D) :
    ltiSystemComplexityNats A N Δt D =
      ENNReal.ofReal (max 0 (smallDistortionApproxNats A N Δt D)) := by
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  have : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  obtain ⟨i₀⟩ := (inferInstance : Nonempty n); have hW := posDef_ltiNoiseGramian A hN hΔt
  have hev (i : n) : hW.isHermitian.eigenvalues i = (ltiNoiseGramian A N Δt).det := by
    simpa [Fintype.prod_subsingleton _ i] using hW.isHermitian.det_eq_prod_eigenvalues.symm
  have htr : (ltiNoiseGramian A N Δt).trace = (ltiNoiseGramian A N Δt).det := by
    rw [hW.isHermitian.trace_eq_sum_eigenvalues, Fintype.sum_subsingleton _ i₀]; exact hev i₀
  have happrox : smallDistortionApproxNats A N Δt D =
      2⁻¹ * Real.log ((ltiNoiseGramian A N Δt).det / D) := by
    rw [smallDistortionApproxNats_apply, Matrix.det_smul, Matrix.det_one, mul_one, hcard,
      Nat.cast_one, div_one, pow_one, ← mul_sub, ← Real.log_div hW.det_pos.ne' hD.ne']
  rw [ltiSystemComplexityNats_apply]; by_cases hle : (ltiNoiseGramian A N Δt).det ≤ D
  · rw [rateDistortion_multivariateGaussian_eq_zero_of_trace_le 0 hW.posSemidef (htr ▸ hle),
      happrox, max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Real.log_nonpos (div_pos hW.det_pos hD).le ((div_le_one hD).mpr hle))),
      ENNReal.ofReal_zero]
  · have hlt := not_le.mp hle
    have hsm (i : n) : D / (Fintype.card n : ℝ) ≤ hW.isHermitian.eigenvalues i := by
      rw [hcard, Nat.cast_one, div_one, hev i]; exact hlt.le
    rw [rateDistortion_multivariateGaussian_of_div_le_det 0 hW hD hsm,
      ← smallDistortionApproxNats_apply, max_eq_right]
    rw [happrox]; exact mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hD).mpr hlt.le))

private lemma tendsto_finset_sum' {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma posLog_div_waterFill_eq {u θ : ℝ} (hu : 0 ≤ u) (hθ : 0 < θ) :
    posLog (u / min θ u) = posLog (u / θ) := by
  by_cases h : u ≤ θ
  · rw [min_eq_right h]; rcases eq_or_lt_of_le hu with rfl | hpos
    · simp
    · rw [div_self hpos.ne', posLog_of_le_one zero_le_one le_rfl,
        posLog_of_le_one (div_nonneg hpos.le hθ.le) ((div_le_one hθ).mpr h)]
  · rw [min_eq_left (not_le.mp h).le]

omit [DecidableEq n] in
private lemma trace_nonneg_of_posSemidef {M : Matrix n n ℝ} (hM : M.PosSemidef) : 0 ≤ M.trace := by
  classical
  rw [show M.trace = ∑ i, hM.isHermitian.eigenvalues i by
    simpa using hM.isHermitian.trace_eq_sum_eigenvalues]
  exact Finset.sum_nonneg fun i _ ↦ hM.eigenvalues_nonneg i

private lemma tendsto_eigenvalues_atTop {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    {N : Matrix n n ℝ} (hN : N.PosSemidef) (i : n) :
    Tendsto (fun Δt ↦ if h : 0 ≤ Δt then
        (posSemidef_ltiNoiseGramian A hN h).isHermitian.eigenvalues i else 0)
      atTop (𝓝 ((posSemidef_ltiInfiniteGramian A hN).isHermitian.eigenvalues i)) := by
  let W := ltiNoiseGramian A N; let Winf := ltiInfiniteGramian A N
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let ε : ℝ → ℝ := fun Δt ↦ ∑ r : n, ∑ c : n, |W Δt r c - Winf r c|
  have hε : Tendsto ε atTop (𝓝 0) := by
    have hs := tendsto_finset_sum' Finset.univ fun r _ ↦ tendsto_finset_sum' Finset.univ
      fun c _ ↦ ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
        (tendsto_ltiNoiseGramian_atTop hA N) r) c).sub_const (Winf r c)).norm
    simpa [ε, W, Winf, Real.norm_eq_abs] using hs
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) ?_ (by simpa [mul_zero] using hε.const_mul (Fintype.card n : ℝ)))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with Δt hΔt
  have hW := (posSemidef_ltiNoiseGramian A hN hΔt).isHermitian
  have hI := (posSemidef_ltiInfiniteGramian A hN).isHermitian
  have heig := hW.abs_eigenvalues₀_sub_le_of_entry_le hI (ε := ε Δt) (fun r c ↦ by
    rw [Real.norm_eq_abs]
    exact (Finset.single_le_sum (f := fun c' ↦ |W Δt r c' - Winf r c'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ c)).trans
      (Finset.single_le_sum (f := fun r' ↦ ∑ c' : n, |W Δt r' c' - Winf r' c'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r))) (e.symm i)
  simp only [hΔt, ↓reduceDIte, Real.norm_eq_abs]
  rwa [show hW.eigenvalues₀ (e.symm i) = hW.eigenvalues i by
      simpa [e] using (hW.eigenvalues_apply_equivOfCardEq (e.symm i)).symm,
    show hI.eigenvalues₀ (e.symm i) = hI.eigenvalues i by
      simpa [e] using (hI.eigenvalues_apply_equivOfCardEq (e.symm i)).symm] at heig

omit [DecidableEq n] in
private lemma tendsto_waterFillLevel_of_tendsto {σ : ℝ → n → ℝ} {σinf : n → ℝ}
    (hσ_tend : ∀ i, Tendsto (fun s ↦ σ s i) atTop (𝓝 (σinf i)))
    (hσ_nn : ∀ᶠ s in atTop, ∀ i, 0 ≤ σ s i) (hσinf : ∀ i, 0 ≤ σinf i)
    {D : ℝ} (hD : 0 < D) (hlt : D < ∑ i, σinf i) :
    Tendsto (fun s ↦ waterFillLevel (σ s) D) atTop (𝓝 (waterFillLevel σinf D)) := by
  let θinf := waterFillLevel σinf D; let F : (n → ℝ) → ℝ → ℝ := fun v t ↦ ∑ i, min t (v i)
  have hF_inf : F σinf θinf = D := by
    simpa [F, waterFillDistortion_apply] using
      sum_waterFillDistortion_waterFillLevel hσinf hD.le hlt.le
  obtain ⟨i₀, hi₀⟩ : ∃ i, θinf < σinf i := by
    by_contra h; push Not at h
    linarith [show F σinf θinf = ∑ i, σinf i from Finset.sum_congr rfl fun i _ ↦ min_eq_right (h i)]
  have hF_tend (t : ℝ) : Tendsto (fun s ↦ F (σ s) t) atTop (𝓝 (F σinf t)) :=
    tendsto_finset_sum' Finset.univ fun i _ ↦ tendsto_const_nhds.min (hσ_tend i)
  have hsum_gt : ∀ᶠ s in atTop, D < ∑ i, σ s i :=
    (tendsto_finset_sum' Finset.univ fun i _ ↦ hσ_tend i).eventually (Ioi_mem_nhds hlt)
  rw [Metric.tendsto_nhds]; intro ε hε
  have ha_lt : F σinf (θinf - ε) < D := hF_inf ▸ Finset.sum_lt_sum (fun i _ ↦
    min_le_min_right _ (by linarith)) ⟨i₀, Finset.mem_univ i₀, by
      rw [min_eq_left (by linarith), min_eq_left hi₀.le]; linarith⟩
  have hb_gt : D < F σinf (θinf + ε) := hF_inf ▸ Finset.sum_lt_sum (fun i _ ↦
    min_le_min_right _ (by linarith)) ⟨i₀, Finset.mem_univ i₀, by
      rw [min_eq_left hi₀.le, lt_min_iff]; exact ⟨by linarith, hi₀⟩⟩
  filter_upwards [hσ_nn, hsum_gt, (hF_tend (θinf - ε)).eventually (Iio_mem_nhds ha_lt),
    (hF_tend (θinf + ε)).eventually (Ioi_mem_nhds hb_gt)] with s hs_nn hs_gt hsa hsb
  have hF_s : F (σ s) (waterFillLevel (σ s) D) = D := by
    simpa [F, waterFillDistortion_apply] using
      sum_waterFillDistortion_waterFillLevel hs_nn hD.le hs_gt.le
  have hF_mono : Monotone (F (σ s)) := fun _ _ hxy ↦
    Finset.sum_le_sum fun i _ ↦ min_le_min_right _ hxy
  have h_lo : θinf - ε < waterFillLevel (σ s) D := by
    by_contra hle; push Not at hle; exact absurd (hF_s.symm.trans_le (hF_mono hle)) hsa.not_ge
  have h_hi : waterFillLevel (σ s) D < θinf + ε := by
    by_contra hle; push Not at hle
    exact absurd (hsb.trans_le ((hF_mono hle).trans_eq hF_s)) (lt_irrefl _)
  rw [Real.dist_eq]; exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- **Proposition III.2 (asymptotic convergence, nats)** for all `D > 0`. -/
theorem tendsto_ltiSystemComplexityNats_atTop {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    {N : Matrix n n ℝ} (hN : N.PosSemidef) {D : ℝ} (hD : 0 < D) :
    Tendsto (fun Δt ↦ (ltiSystemComplexityNats A N Δt D).toReal) atTop
      (𝓝 (ltiEquilibriumComplexityNats A N D).toReal) := by
  by_cases htr : (ltiInfiniteGramian A N).trace ≤ D
  · rw [ltiEquilibriumComplexityNats_apply, rateDistortion_multivariateGaussian_eq_zero_of_trace_le
      0 (posSemidef_ltiInfiniteGramian A hN) htr, ENNReal.toReal_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with Δt hΔt
    have hsub := trace_nonneg_of_posSemidef (posSemidef_ltiInfiniteGramian_sub hA hN Δt)
    rw [Matrix.trace_sub, sub_nonneg] at hsub
    rw [ltiSystemComplexityNats_apply, rateDistortion_multivariateGaussian_eq_zero_of_trace_le 0
      (posSemidef_ltiNoiseGramian A hN hΔt) (hsub.trans htr), ENNReal.toReal_zero]
  · have hlt := not_le.mp htr
    let σ : ℝ → n → ℝ := fun Δt i ↦
      if h : 0 ≤ Δt then (posSemidef_ltiNoiseGramian A hN h).isHermitian.eigenvalues i else 0
    let σinf : n → ℝ := (posSemidef_ltiInfiniteGramian A hN).isHermitian.eigenvalues
    have hσ_tend := tendsto_eigenvalues_atTop hA hN
    have hσ_nn : ∀ᶠ Δt in atTop, ∀ i, 0 ≤ σ Δt i := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with Δt hΔt i
      simpa [σ, hΔt] using (posSemidef_ltiNoiseGramian A hN hΔt).eigenvalues_nonneg i
    have hσinf_nn : ∀ i, 0 ≤ σinf i := (posSemidef_ltiInfiniteGramian A hN).eigenvalues_nonneg
    have hsum_inf : D < ∑ i, σinf i := by
      rwa [show ∑ i, σinf i = (ltiInfiniteGramian A N).trace by simpa [σinf] using
        (posSemidef_ltiInfiniteGramian A hN).isHermitian.trace_eq_sum_eigenvalues.symm]
    have hθ_tend := tendsto_waterFillLevel_of_tendsto hσ_tend hσ_nn hσinf_nn hD hsum_inf
    have hθinf_pos := waterFillLevel_pos hσinf_nn hD (hD.trans hsum_inf)
    have hθ_pos := hθ_tend.eventually (Ioi_mem_nhds hθinf_pos)
    have hterm (i : n) : Tendsto (fun Δt ↦ posLog (σ Δt i / waterFillLevel (σ Δt) D))
        atTop (𝓝 (posLog (σinf i / waterFillLevel σinf D))) := by
      have hdiv : Tendsto (fun Δt ↦ σ Δt i / waterFillLevel (σ Δt) D) atTop
          (𝓝 (σinf i / waterFillLevel σinf D)) := (hσ_tend i).div hθ_tend hθinf_pos.ne'
      rcases eq_or_lt_of_le (hσinf_nn i) with h0 | hpos
      · have h0' : σinf i = 0 := h0.symm; rw [h0', zero_div, show posLog 0 = 0 by simp]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hσ_nn, hθ_pos, hdiv.eventually (Iic_mem_nhds (by
          rw [h0', zero_div]; exact zero_lt_one))] with Δt hnn hθp hle1
        exact (posLog_of_le_one (div_nonneg (hnn i) hθp.le) hle1).symm
      · simpa only [posLog_apply, Function.comp_apply] using tendsto_const_nhds.max
          ((Real.continuousAt_log (div_pos hpos hθinf_pos).ne').tendsto.comp hdiv)
    have hsum_tend := (tendsto_finset_sum' Finset.univ fun i _ ↦ hterm i).const_mul (2⁻¹ : ℝ)
    rw [show (ltiEquilibriumComplexityNats A N D).toReal =
        2⁻¹ * ∑ i : n, posLog (σinf i / waterFillLevel σinf D) by
      rw [ltiEquilibriumComplexityNats_apply,
        rateDistortion_multivariateGaussian 0 (posSemidef_ltiInfiniteGramian A hN) hD,
        ENNReal.toReal_ofReal (half_sum_posLog_nonneg _)]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [waterFillDistortion_apply]; exact posLog_div_waterFill_eq (hσinf_nn i) hθinf_pos]
    refine hsum_tend.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ), hθ_pos] with Δt hΔt hθp
    have hW := posSemidef_ltiNoiseGramian A hN hΔt
    have hσ_eq : σ Δt = hW.isHermitian.eigenvalues := funext fun i ↦ by simp [σ, hΔt]
    rw [ltiSystemComplexityNats_apply, rateDistortion_multivariateGaussian 0 hW hD,
      ENNReal.toReal_ofReal (half_sum_posLog_nonneg _)]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hσ_eq, waterFillDistortion_apply]
      exact (posLog_div_waterFill_eq (hW.eigenvalues_nonneg i) (hσ_eq ▸ hθp)).symm

/-- **Proposition III.2 (asymptotic convergence, bits)** for all `D > 0`. -/
theorem tendsto_ltiSystemComplexityBits_atTop {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    {N : Matrix n n ℝ} (hN : N.PosSemidef) {D : ℝ} (hD : 0 < D) :
    Tendsto (fun Δt ↦ (ltiSystemComplexityBits A N Δt D).toReal) atTop
      (𝓝 (ltiEquilibriumComplexityBits A N D).toReal) := by
  simp only [ltiSystemComplexityBits_apply, ltiEquilibriumComplexityBits_apply,
    toReal_rateDistortionBits, ← ltiSystemComplexityNats_apply,
    ← ltiEquilibriumComplexityNats_apply]
  exact (tendsto_ltiSystemComplexityNats_atTop hA hN hD).div_const (Real.log 2)

private lemma tendsto_ennreal_of_toReal {f : ℝ → ℝ≥0∞} {l : ℝ≥0∞}
    (ht : Tendsto (fun x ↦ (f x).toReal) atTop (𝓝 l.toReal))
    (hl : l ≠ ∞) (hf : ∀ x ≥ 0, f x ≠ ∞) : Tendsto f atTop (𝓝 l) := by
  have hcomp := (ENNReal.continuous_ofReal.tendsto _).comp ht
  rw [ENNReal.ofReal_toReal hl] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; exact ENNReal.ofReal_toReal (hf x hx)

/-- **Proposition III.2 (asymptotic convergence in `ℝ≥0∞`, nats)**. -/
theorem tendsto_ltiSystemComplexityNats_ennreal_atTop {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    {N : Matrix n n ℝ} (hN : N.PosSemidef) {D : ℝ} (hD : 0 < D) :
    Tendsto (fun Δt ↦ ltiSystemComplexityNats A N Δt D) atTop
      (𝓝 (ltiEquilibriumComplexityNats A N D)) :=
  tendsto_ennreal_of_toReal (tendsto_ltiSystemComplexityNats_atTop hA hN hD)
    (ltiEquilibriumComplexityNats_apply A N D ▸
      rateDistortion_multivariateGaussian_ne_top 0 (posSemidef_ltiInfiniteGramian A hN) hD)
    fun _ hΔt ↦
      rateDistortion_multivariateGaussian_ne_top 0 (posSemidef_ltiNoiseGramian A hN hΔt) hD

/-- **Proposition III.2 (asymptotic convergence in `ℝ≥0∞`, bits)**. -/
theorem tendsto_ltiSystemComplexityBits_ennreal_atTop {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    {N : Matrix n n ℝ} (hN : N.PosSemidef) {D : ℝ} (hD : 0 < D) :
    Tendsto (fun Δt ↦ ltiSystemComplexityBits A N Δt D) atTop
      (𝓝 (ltiEquilibriumComplexityBits A N D)) :=
  tendsto_ennreal_of_toReal (tendsto_ltiSystemComplexityBits_atTop hA hN hD)
    (ltiEquilibriumComplexityBits_apply A N D ▸
      rateDistortionBits_multivariateGaussian_ne_top 0 (posSemidef_ltiInfiniteGramian A hN) hD)
    fun _ hΔt ↦
      rateDistortionBits_multivariateGaussian_ne_top 0 (posSemidef_ltiNoiseGramian A hN hΔt) hD

/-- **Hurwitz low-attention regime**: every `fs > 0` keeps bit complexity below `C`. -/
theorem ltiSystemComplexityBits_lt_capacity_of_hurwitz {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    {N : Matrix n n ℝ} (hN : N.PosSemidef) {D C fs : ℝ}
    (hcap : ltiEquilibriumComplexityBits A N D < ENNReal.ofReal C) (hfs : 0 < fs) :
    ltiSystemComplexityBits A N (1 / fs) D < ENNReal.ofReal C :=
  (ltiSystemComplexityBits_le_equilibrium hA hN (div_nonneg zero_le_one hfs.le) D).trans_lt hcap

omit [Fintype n] [DecidableEq n] in
private lemma re_or_im_ne_zero {v : n → ℂ} (hv : v ≠ 0) :
    (fun i ↦ (v i).re) ≠ 0 ∨ (fun i ↦ (v i).im) ≠ 0 := by
  by_contra h; push Not at h; apply hv; ext i; exact Complex.ext (congrFun h.1 i) (congrFun h.2 i)

omit [DecidableEq n] in
private lemma re_star_dotProduct_map_mulVec (M : Matrix n n ℝ) (v : n → ℂ) :
    (star v ⬝ᵥ ((M.map (algebraMap ℝ ℂ)) *ᵥ v)).re =
      (fun i ↦ (v i).re) ⬝ᵥ (M *ᵥ fun i ↦ (v i).re) +
        (fun i ↦ (v i).im) ⬝ᵥ (M *ᵥ fun i ↦ (v i).im) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum, Matrix.map_apply]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Pi.star_apply, Complex.coe_algebraMap]

/-- **Lyapunov stability converse**: for `N.PosDef`, `A.IsHurwitzStable` iff there exists a
positive semidefinite `W` with `A * W + W * Aᵀ + N = 0`. -/
theorem isHurwitzStable_iff_exists_posSemidef_lyapunov (A : Matrix n n ℝ) {N : Matrix n n ℝ}
    (hN : N.PosDef) :
    A.IsHurwitzStable ↔ ∃ W : Matrix n n ℝ, W.PosSemidef ∧ A * W + W * Aᵀ + N = 0 := by
  refine ⟨fun hA ↦ ⟨ltiInfiniteGramian A N, (posDef_ltiInfiniteGramian hA hN).posSemidef,
      mul_ltiInfiniteGramian_add_mul_transpose_add_eq_zero hA N⟩, ?_⟩
  rintro ⟨W, hW, hlyap⟩
  rw [← Matrix.isHurwitzStable_transpose_iff, Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv heig
  let Ac := A.map (algebraMap ℝ ℂ); let Wc := W.map (algebraMap ℝ ℂ)
  let Nc := N.map (algebraMap ℝ ℂ)
  have hlyap_c : Ac * Wc + Wc * Acᵀ + Nc = 0 := by
    ext i j; simpa [Ac, Wc, Nc, Matrix.mul_apply] using
      congrArg (fun M : Matrix n n ℝ ↦ ((M i j : ℝ) : ℂ)) hlyap
  have heig_conj : star v ᵥ* Ac = star z • star v := by
    ext j; simpa [Ac, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      mul_comm, Pi.star_apply, Pi.smul_apply, smul_eq_mul] using congrArg star (congrFun heig j)
  have hquad_c : (star z + z) * (star v ⬝ᵥ (Wc *ᵥ v)) + star v ⬝ᵥ (Nc *ᵥ v) = 0 := by
    have h0 : star v ⬝ᵥ ((Ac * Wc + Wc * Acᵀ + Nc) *ᵥ v) = 0 := by
      rw [hlyap_c, Matrix.zero_mulVec, dotProduct_zero]
    rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, heig_conj,
      smul_dotProduct, smul_eq_mul, ← Matrix.transpose_map, heig, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul] at h0
    linear_combination h0
  let u : n → ℝ := fun i ↦ (v i).re; let w : n → ℝ := fun i ↦ (v i).im
  have hre_eq := congrArg Complex.re hquad_c
  rw [show star z + z = ((2 * z.re : ℝ) : ℂ) by apply Complex.ext <;> simp [two_mul],
    Complex.add_re, Complex.re_ofReal_mul, re_star_dotProduct_map_mulVec W v,
    re_star_dotProduct_map_mulVec N v, Complex.zero_re] at hre_eq
  have hW_nn : 0 ≤ u ⬝ᵥ (W *ᵥ u) + w ⬝ᵥ (W *ᵥ w) := add_nonneg
    (by simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hW).2 u)
    (by simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hW).2 w)
  have hN_pos : 0 < u ⬝ᵥ (N *ᵥ u) + w ⬝ᵥ (N *ᵥ w) := by
    have hp := Matrix.posSemidef_iff_dotProduct_mulVec.mp hN.posSemidef
    rcases re_or_im_ne_zero hv with hu | hw
    · exact add_pos_of_pos_of_nonneg (by simpa [star_trivial] using hN.dotProduct_mulVec_pos hu)
        (by simpa [star_trivial] using hp.2 w)
    · exact add_pos_of_nonneg_of_pos (by simpa [star_trivial] using hp.2 u)
        (by simpa [star_trivial] using hN.dotProduct_mulVec_pos hw)
  nlinarith

private lemma exp_smul_map_complex_mulVec_eq {A : Matrix n n ℝ} {z : ℂ} {v : n → ℂ}
    (heig : (A.map (algebraMap ℝ ℂ)) *ᵥ v = z • v) (s : ℝ) :
    open scoped Matrix.Norms.L2Operator in
    ((NormedSpace.exp (s • A)).map (algebraMap ℝ ℂ)) *ᵥ v = Complex.exp ((s : ℂ) * z) • v := by
  open scoped Matrix.Norms.L2Operator in
  let φ : ℝ → (n → ℂ) := fun r ↦
    Complex.exp (-(r : ℂ) * z) • (((NormedSpace.exp (r • A)).map (algebraMap ℝ ℂ)) *ᵥ v)
  have hφ_deriv (r : ℝ) : HasDerivAt φ 0 r := by
    let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
    let L : Matrix n n ℝ →ₗ[ℝ] (n → ℂ) :=
      { toFun := fun M ↦ (M.map (algebraMap ℝ ℂ)) *ᵥ v
        map_add' := fun M₁ M₂ ↦ by rw [Matrix.map_add _ (algebraMap ℝ ℂ).map_add, Matrix.add_mulVec]
        map_smul' := fun c M ↦ by
          ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] }
    have hL : Continuous L := (continuous_pi fun i ↦ continuous_pi fun j ↦
      Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))).matrix_mulVec
        continuous_const
    have h2 : HasDerivAt (fun r : ℝ ↦ ((NormedSpace.exp (r • A)).map (algebraMap ℝ ℂ)) *ᵥ v)
        (z • (((NormedSpace.exp (r • A)).map (algebraMap ℝ ℂ)) *ᵥ v)) r := by
      refine ((⟨L, hL⟩ : Matrix n n ℝ →L[ℝ] (n → ℂ)).hasFDerivAt.comp_hasDerivAt r
        (hasDerivAt_exp_smul_const A r)).congr_deriv ?_
      change ((NormedSpace.exp (r • A) * A).map (algebraMap ℝ ℂ)) *ᵥ v = _
      rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]
    have h1 : HasDerivAt (fun r : ℝ ↦ Complex.exp (-(r : ℂ) * z))
        ((-z) * Complex.exp (-(r : ℂ) * z)) r := by
      simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := r)).neg.mul_const z).cexp
    refine (h1.smul h2).congr_deriv ?_
    rw [smul_smul, ← add_smul,
      show Complex.exp (-(r : ℂ) * z) * z + -z * Complex.exp (-(r : ℂ) * z) = 0 by ring, zero_smul]
  have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hφ_deriv r).differentiableAt)
    (fun r ↦ (hφ_deriv r).deriv) s 0
  rw [show φ 0 = v by simp [φ]] at hconst
  simpa [φ, smul_smul, ← Complex.exp_add] using
    congrArg (fun x ↦ Complex.exp ((s : ℂ) * z) • x) hconst

private lemma dotProduct_mulVec_spectral {M : Matrix n n ℝ} (hM : M.IsHermitian) (x : n → ℝ) :
    let c := (hM.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ x
    x ⬝ᵥ x = ∑ i : n, c i ^ 2 ∧ x ⬝ᵥ (M *ᵥ x) = ∑ i : n, hM.eigenvalues i * c i ^ 2 := by
  let U : Matrix n n ℝ := (hM.eigenvectorUnitary : Matrix n n ℝ); let c : n → ℝ := Uᵀ *ᵥ x
  have hU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2
  have hx : U *ᵥ c = x := by
    change U *ᵥ (Uᵀ *ᵥ x) = x; rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have hdiag : Uᵀ * M * U = Matrix.diagonal hM.eigenvalues := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hM.conjStarAlgAut_star_eigenvectorUnitary
  have hswap (z : n → ℝ) : x ⬝ᵥ z = c ⬝ᵥ (Uᵀ *ᵥ z) := by
    conv_lhs =>
      rw [← hx, ← Matrix.transpose_transpose U, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  refine ⟨by rw [hswap x]; exact Finset.sum_congr rfl fun i _ ↦ (sq (c i)).symm, ?_⟩
  conv_lhs => rw [hswap (M *ᵥ x)]; arg 2; arg 2; rw [← hx]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hdiag]
  simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ ↦ by ring

omit [DecidableEq n] in
private lemma exists_rayleigh_lower_posDef [Nonempty n] {N : Matrix n n ℝ} (hN : N.PosDef) :
    ∃ c_min : ℝ, 0 < c_min ∧ ∀ x : n → ℝ, c_min * (x ⬝ᵥ x) ≤ x ⬝ᵥ (N *ᵥ x) := by
  classical
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hN.isHermitian.eigenvalues
  refine ⟨_, hi₀ ▸ hN.eigenvalues_pos i₀, fun x ↦ ?_⟩
  obtain ⟨h1, h2⟩ := dotProduct_mulVec_spectral hN.isHermitian x; rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (Finset.inf'_le hN.isHermitian.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)

private lemma exists_rayleigh_upper_posSemidef [Nonempty n] {W : Matrix n n ℝ}
    (hW : W.PosSemidef) :
    ∃ i_max : n, ∀ x : n → ℝ, x ⬝ᵥ (W *ᵥ x) ≤ hW.isHermitian.eigenvalues i_max * (x ⬝ᵥ x) := by
  obtain ⟨i_max, _, hi_max⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty hW.isHermitian.eigenvalues
  refine ⟨i_max, fun x ↦ ?_⟩
  obtain ⟨h1, h2⟩ := dotProduct_mulVec_spectral hW.isHermitian x; rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
    (hi_max ▸ Finset.le_sup' hW.isHermitian.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)

private lemma exists_unstable_gramian_linear_lower [Nonempty n] {A N : Matrix n n ℝ}
    (hN : N.PosDef) (hnot : ¬ A.IsHurwitzStable) :
    ∃ c_min : ℝ, 0 < c_min ∧ ∃ u w : n → ℝ, 0 < u ⬝ᵥ u + w ⬝ᵥ w ∧ ∀ Δt : ℝ, 0 ≤ Δt →
      c_min * (u ⬝ᵥ u + w ⬝ᵥ w) * Δt ≤
        u ⬝ᵥ (ltiNoiseGramian A N Δt *ᵥ u) + w ⬝ᵥ (ltiNoiseGramian A N Δt *ᵥ w) := by
  have hnotT : ¬ Aᵀ.IsHurwitzStable :=
    fun hT ↦ hnot ((Matrix.isHurwitzStable_transpose_iff A).mp hT)
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector] at hnotT; push Not at hnotT
  obtain ⟨z, v, hv, heig, hz_re⟩ := hnotT
  let u : n → ℝ := fun i ↦ (v i).re; let w : n → ℝ := fun i ↦ (v i).im; let M₀ := u ⬝ᵥ u + w ⬝ᵥ w
  have hM₀_pos : 0 < M₀ := by
    have hpos {x : n → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    have hnn (x : n → ℝ) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    rcases re_or_im_ne_zero hv with h | h <;> linarith [hpos h, hnn u, hnn w]
  obtain ⟨c_min, hc_min_pos, hN_lb⟩ := exists_rayleigh_lower_posDef hN
  refine ⟨c_min, hc_min_pos, u, w, hM₀_pos, fun Δt hΔt ↦ ?_⟩
  have hexp_norm (s : ℝ) (hs : 0 ≤ s) : open scoped Matrix.Norms.L2Operator in
      M₀ ≤ (NormedSpace.exp (s • Aᵀ) *ᵥ u) ⬝ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ u) +
        (NormedSpace.exp (s • Aᵀ) *ᵥ w) ⬝ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ w) := by
    open scoped Matrix.Norms.L2Operator in
    let vs := ((NormedSpace.exp (s • Aᵀ)).map (algebraMap ℝ ℂ)) *ᵥ v
    have hvs : vs = Complex.exp ((s : ℂ) * z) • v := exp_smul_map_complex_mulVec_eq heig s
    have hdot_id (x : n → ℂ) : (star x ⬝ᵥ x).re =
        (fun i ↦ (x i).re) ⬝ᵥ (fun i ↦ (x i).re) +
          (fun i ↦ (x i).im) ⬝ᵥ (fun i ↦ (x i).im) := by
      have h := re_star_dotProduct_map_mulVec 1 x
      rwa [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec, Matrix.one_mulVec,
        Matrix.one_mulVec] at h
    have hre : (fun i ↦ (vs i).re) = NormedSpace.exp (s • Aᵀ) *ᵥ u :=
      funext fun i ↦ by simp [vs, Matrix.mulVec, dotProduct, u]
    have him : (fun i ↦ (vs i).im) = NormedSpace.exp (s • Aᵀ) *ᵥ w :=
      funext fun i ↦ by simp [vs, Matrix.mulVec, dotProduct, w]
    rw [← hre, ← him, ← hdot_id vs, hvs, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, Complex.star_def, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_ofReal_mul, ← Real.exp_nat_mul, hdot_id v]
    exact le_mul_of_one_le_left hM₀_pos.le (Real.one_le_exp (by positivity))
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  rw [ltiNoiseGramian_eq_continuousControllabilityGramian_sqrt A hN.posSemidef,
    Matrix.dotProduct_continuousControllabilityGramian_mulVec,
    Matrix.dotProduct_continuousControllabilityGramian_mulVec]
  have hsqrt_symm : (CFC.sqrt N)ᵀ = CFC.sqrt N := by
    simpa [IsSelfAdjoint, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using (CFC.sqrt_nonneg N).isSelfAdjoint
  have hsqrt_sq (r : n → ℝ) : ((CFC.sqrt N)ᵀ *ᵥ r) ⬝ᵥ ((CFC.sqrt N)ᵀ *ᵥ r) = r ⬝ᵥ (N *ᵥ r) := by
    rw [hsqrt_symm]; symm; conv_lhs => rw [← CFC.sqrt_mul_sqrt_self N hN.posSemidef.nonneg]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsqrt_symm]
  simp_rw [hsqrt_sq]
  have hcont (p : n → ℝ) : Continuous fun s : ℝ ↦
      (NormedSpace.exp (s • Aᵀ) *ᵥ p) ⬝ᵥ (N *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ p)) :=
    ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).matrix_mulVec
      continuous_const).dotProduct (continuous_const.matrix_mulVec
        ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).matrix_mulVec
          continuous_const))
  rw [← intervalIntegral.integral_add ((hcont u).intervalIntegrable 0 Δt)
      ((hcont w).intervalIntegrable 0 Δt),
    ← show ∫ _ in (0 : ℝ)..Δt, c_min * M₀ = c_min * M₀ * Δt by
      simp [intervalIntegral.integral_const, smul_eq_mul]; ring]
  refine intervalIntegral.integral_mono_on hΔt intervalIntegrable_const
    (((hcont u).add (hcont w)).intervalIntegrable 0 Δt) fun s hs ↦ ?_
  nlinarith [hN_lb (NormedSpace.exp (s • Aᵀ) *ᵥ u), hN_lb (NormedSpace.exp (s • Aᵀ) *ᵥ w),
    hexp_norm s hs.1]

/-- **Unbounded complexity growth without Hurwitz stability (nats)**. -/
theorem tendsto_ltiSystemComplexityNats_atTop_of_not_hurwitz [Nonempty n] {A N : Matrix n n ℝ}
    (hN : N.PosDef) {D : ℝ} (hD : 0 < D) (hnot : ¬ A.IsHurwitzStable) :
    Tendsto (fun Δt ↦ (ltiSystemComplexityNats A N Δt D).toReal) atTop atTop := by
  obtain ⟨c_min, hc_min_pos, u, w, hM₀_pos, hgram_lb⟩ :=
    exists_unstable_gramian_linear_lower hN hnot
  let M₀ := u ⬝ᵥ u + w ⬝ᵥ w
  have hlog_tend : Tendsto (fun Δt ↦ (2⁻¹ : ℝ) * Real.log (c_min * Δt / D)) atTop atTop := by
    simpa only [Function.comp_apply, id_eq] using (Real.tendsto_log_atTop.comp
      ((tendsto_id.const_mul_atTop hc_min_pos).atTop_div_const hD)).const_mul_atTop
        (by positivity : (0 : ℝ) < 2⁻¹)
  refine tendsto_atTop_mono' atTop ?_ hlog_tend
  filter_upwards [eventually_gt_atTop (D / c_min), eventually_gt_atTop (0 : ℝ)] with Δt hΔt_D hΔt
  have hW := posDef_ltiNoiseGramian A hN hΔt
  obtain ⟨i_max, hW_ub⟩ := exists_rayleigh_upper_posSemidef hW.posSemidef
  have hlam_lb : c_min * Δt ≤ hW.isHermitian.eigenvalues i_max := by
    have h3 : (c_min * Δt) * M₀ ≤ hW.isHermitian.eigenvalues i_max * M₀ := by
      rw [mul_right_comm]; dsimp only [M₀]; linarith [hgram_lb Δt hΔt.le, hW_ub u, hW_ub w]
    exact le_of_mul_le_mul_right h3 hM₀_pos
  have hcΔ_gt : D < c_min * Δt := (div_lt_iff₀' hc_min_pos).mp hΔt_D
  have hsum_gt : D < ∑ i : n, hW.isHermitian.eigenvalues i :=
    lt_of_lt_of_le (hcΔ_gt.trans_le hlam_lb)
      (Finset.single_le_sum (fun i _ ↦ (hW.eigenvalues_pos i).le) (Finset.mem_univ i_max))
  let θ := waterFillLevel hW.isHermitian.eigenvalues D
  have hθ_pos := waterFillLevel_pos hW.posSemidef.eigenvalues_nonneg hD (lt_trans hD hsum_gt)
  have hmin_le : min θ (hW.isHermitian.eigenvalues i_max) ≤ D := by
    rw [← sum_waterFillDistortion_waterFillLevel hW.posSemidef.eigenvalues_nonneg hD.le hsum_gt.le]
    simpa only [waterFillDistortion_apply] using Finset.single_le_sum
      (f := fun i ↦ waterFillDistortion hW.isHermitian.eigenvalues θ i) (fun i _ ↦ by
        rw [waterFillDistortion_apply]; exact le_min hθ_pos.le (hW.posSemidef.eigenvalues_nonneg i))
      (Finset.mem_univ i_max)
  have hθ_le : θ ≤ D := by
    have hlt_max : min θ (hW.isHermitian.eigenvalues i_max) < hW.isHermitian.eigenvalues i_max :=
      lt_of_le_of_lt hmin_le (hcΔ_gt.trans_le hlam_lb)
    have hle_eig : θ ≤ hW.isHermitian.eigenvalues i_max := by
      by_contra h; push Not at h; rw [min_eq_right h.le] at hlt_max; exact lt_irrefl _ hlt_max
    rwa [min_eq_left hle_eig] at hmin_le
  rw [ltiSystemComplexityNats_apply, rateDistortion_multivariateGaussian 0 hW.posSemidef hD,
    ENNReal.toReal_ofReal (half_sum_posLog_nonneg _)]
  have hterm : Real.log (c_min * Δt / D) ≤ posLog (hW.isHermitian.eigenvalues i_max /
      waterFillDistortion hW.isHermitian.eigenvalues θ i_max) := by
    rw [waterFillDistortion_apply, posLog_div_waterFill_eq (hW.eigenvalues_pos i_max).le hθ_pos,
      posLog_apply]
    exact (Real.log_le_log (div_pos (mul_pos hc_min_pos hΔt) hD)
      (div_le_div₀ (hW.eigenvalues_pos i_max).le hlam_lb hθ_pos hθ_le)).trans (le_max_right 0 _)
  linarith [Finset.single_le_sum (f := fun i ↦ posLog (hW.isHermitian.eigenvalues i /
    waterFillDistortion hW.isHermitian.eigenvalues θ i))
      (fun _ _ ↦ posLog_nonneg _) (Finset.mem_univ i_max)]

/-- **Unbounded complexity growth without Hurwitz stability (bits)**. -/
theorem tendsto_ltiSystemComplexityBits_atTop_of_not_hurwitz [Nonempty n] {A N : Matrix n n ℝ}
    (hN : N.PosDef) {D : ℝ} (hD : 0 < D) (hnot : ¬ A.IsHurwitzStable) :
    Tendsto (fun Δt ↦ (ltiSystemComplexityBits A N Δt D).toReal) atTop atTop := by
  simp only [ltiSystemComplexityBits_apply, toReal_rateDistortionBits,
    ← ltiSystemComplexityNats_apply]
  exact (tendsto_ltiSystemComplexityNats_atTop_of_not_hurwitz hN hD hnot).atTop_div_const
    (Real.log_pos (by norm_num))

/-- **Unbounded complexity growth without a PSD Lyapunov equilibrium (bits)**. -/
theorem tendsto_ltiSystemComplexityBits_atTop_of_no_posSemidef_lyapunov [Nonempty n]
    {A N : Matrix n n ℝ} (hN : N.PosDef) {D : ℝ} (hD : 0 < D)
    (hno : ¬ ∃ W : Matrix n n ℝ, W.PosSemidef ∧ A * W + W * Aᵀ + N = 0) :
    Tendsto (fun Δt ↦ (ltiSystemComplexityBits A N Δt D).toReal) atTop atTop :=
  tendsto_ltiSystemComplexityBits_atTop_of_not_hurwitz hN hD
    (mt (isHurwitzStable_iff_exists_posSemidef_lyapunov A hN).mp hno)

/-- **Unbounded complexity growth without any Lyapunov equilibrium (bits)**. -/
theorem tendsto_ltiSystemComplexityBits_atTop_of_no_lyapunov [Nonempty n]
    {A N : Matrix n n ℝ} (hN : N.PosDef) {D : ℝ} (hD : 0 < D)
    (hno : ¬ ∃ W : Matrix n n ℝ, A * W + W * Aᵀ + N = 0) :
    Tendsto (fun Δt ↦ (ltiSystemComplexityBits A N Δt D).toReal) atTop atTop :=
  tendsto_ltiSystemComplexityBits_atTop_of_no_posSemidef_lyapunov hN hD fun ⟨W, _, hW⟩ ↦ hno ⟨W, hW⟩

/-- **Corollary III.3 (fast-sampling sufficiency)** for all `N.PosSemidef`, `C > 0`, `D > 0`. -/
theorem exists_fast_samplingRate_lt_capacity (A : Matrix n n ℝ) {N : Matrix n n ℝ}
    (hN : N.PosSemidef) {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    ∃ fs_hi : ℝ, 0 < fs_hi ∧ ∀ fs : ℝ, fs_hi ≤ fs →
      ltiSystemComplexityBits A N (1 / fs) D = 0 ∧
        ltiSystemComplexityBits A N (1 / fs) D < ENNReal.ofReal C := by
  have hcont : Continuous fun Δt : ℝ ↦ (ltiNoiseGramian A N Δt).trace := by
    rw [show ltiNoiseGramian A N = Matrix.continuousControllabilityGramian A (CFC.sqrt N) from
      funext (ltiNoiseGramian_eq_continuousControllabilityGramian_sqrt A hN)]
    exact continuous_iff_continuousAt.mpr fun x ↦ tendsto_finset_sum' Finset.univ fun i _ ↦
      ((continuous_apply i).comp ((continuous_apply i).comp
        (Matrix.continuous_continuousControllabilityGramian A (CFC.sqrt N)))).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp (hcont.tendsto 0) D hD
  refine ⟨2 / δ, by positivity, fun fs hfs ↦ ?_⟩
  have hfs_pos : 0 < fs := lt_of_lt_of_le (by positivity) hfs
  have hΔt_pos : 0 < 1 / fs := by positivity
  have hΔt_lt : 1 / fs < δ := (one_div_le_one_div_of_le (by positivity) hfs).trans_lt
    (by rw [show (1 : ℝ) / (2 / δ) = δ / 2 by field_simp [hδ.ne']]; exact half_lt_self hδ)
  have htr_le : (ltiNoiseGramian A N (1 / fs)).trace ≤ D := by
    have hdist := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hΔt_pos]; exact hΔt_lt)
    rw [show (ltiNoiseGramian A N 0).trace = 0 by simp [ltiNoiseGramian_zero], Real.dist_eq,
      sub_zero, abs_of_nonneg (trace_nonneg_of_posSemidef
        (posSemidef_ltiNoiseGramian A hN hΔt_pos.le))] at hdist
    exact hdist.le
  have hzero : ltiSystemComplexityBits A N (1 / fs) D = 0 := by
    rw [ltiSystemComplexityBits_apply, rateDistortionBits_def,
      rateDistortion_multivariateGaussian_eq_zero_of_trace_le 0
        (posSemidef_ltiNoiseGramian A hN hΔt_pos.le) htr_le, ENNReal.zero_div]
  exact ⟨hzero, hzero.symm ▸ ENNReal.ofReal_pos.mpr hC⟩

/-- **Corollary III.3 (minimum sampling-rate threshold without PSD Lyapunov equilibrium)**. -/
theorem exists_min_samplingRate_gt_capacity_of_no_posSemidef_lyapunov [Nonempty n]
    {A N : Matrix n n ℝ} (hN : N.PosDef) {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hno : ¬ ∃ W : Matrix n n ℝ, W.PosSemidef ∧ A * W + W * Aᵀ + N = 0) :
    ∃ fs_lo : ℝ, 0 < fs_lo ∧ ∀ fs : ℝ, 0 < fs → fs ≤ fs_lo →
      ENNReal.ofReal C < ltiSystemComplexityBits A N (1 / fs) D := by
  obtain ⟨Δt₀, hΔt₀⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp
    (tendsto_ltiSystemComplexityBits_atTop_of_no_posSemidef_lyapunov hN hD hno)) (C + 1))
  refine ⟨1 / max Δt₀ 1, by positivity, fun fs hfs_pos hfs_le ↦ ?_⟩
  have hinv := (one_div_one_div (max Δt₀ 1)).symm.trans_le (one_div_le_one_div_of_le hfs_pos hfs_le)
  have hgt : C < (ltiSystemComplexityBits A N (1 / fs) D).toReal :=
    lt_of_lt_of_le (by linarith) (hΔt₀ (1 / fs) ((le_max_left Δt₀ 1).trans hinv))
  have hne := rateDistortionBits_multivariateGaussian_ne_top 0
    (posSemidef_ltiNoiseGramian A hN.posSemidef (by positivity : 0 ≤ 1 / fs)) hD
  rw [← ltiSystemComplexityBits_apply] at hne; rw [← ENNReal.ofReal_toReal hne]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hC.le).mpr hgt

/-- **Corollary III.3 (minimum sampling-rate threshold without Lyapunov equilibrium)**. -/
theorem exists_min_samplingRate_gt_capacity_of_no_lyapunov [Nonempty n]
    {A N : Matrix n n ℝ} (hN : N.PosDef) {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hno : ¬ ∃ W : Matrix n n ℝ, A * W + W * Aᵀ + N = 0) :
    ∃ fs_lo : ℝ, 0 < fs_lo ∧ ∀ fs : ℝ, 0 < fs → fs ≤ fs_lo →
      ENNReal.ofReal C < ltiSystemComplexityBits A N (1 / fs) D :=
  exists_min_samplingRate_gt_capacity_of_no_posSemidef_lyapunov hN hC hD
    fun ⟨W, _, hW⟩ ↦ hno ⟨W, hW⟩

/-- **Corollary III.3 (complete sampling-rate dichotomy under no Lyapunov solution)**. -/
theorem cor_sampling_rate_capacity [Nonempty n] {A N : Matrix n n ℝ} (hN : N.PosDef) {C D : ℝ}
    (hC : 0 < C) (hD : 0 < D) (hno : ¬ ∃ W : Matrix n n ℝ, A * W + W * Aᵀ + N = 0) :
    (∃ fs_hi : ℝ, 0 < fs_hi ∧ ∀ fs : ℝ, fs_hi ≤ fs →
        ltiSystemComplexityBits A N (1 / fs) D = 0 ∧
          ltiSystemComplexityBits A N (1 / fs) D < ENNReal.ofReal C) ∧
      (∃ fs_lo : ℝ, 0 < fs_lo ∧ ∀ fs : ℝ, 0 < fs → fs ≤ fs_lo →
        ENNReal.ofReal C < ltiSystemComplexityBits A N (1 / fs) D) :=
  ⟨exists_fast_samplingRate_lt_capacity A hN.posSemidef hC hD,
    exists_min_samplingRate_gt_capacity_of_no_lyapunov hN hC hD hno⟩

end PropositionIII2AndCorollaryIII3

end Papers.arxiv_2306_02435
