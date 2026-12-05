module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adrian Agustin and Xavier Mestre, "Near-Field Beamfocusing with Polarized Antennas",
arXiv:2311.18334 (v1), https://arxiv.org/abs/2311.18334. Original paper copyright (c) 2023
Adrian Agustin and Xavier Mestre, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.InformationTheory.MimoCapacity.Waterfilling
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2311_18334.GramianRank
public import Papers.arxiv_2311_18334.HighSnrCapacity
public import Papers.arxiv_2311_18334.SystemModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import Mathlib.MeasureTheory.Group.Convolution
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Complex Gaussian MIMO Channel Model, Matched-Filter Precoding, and Capacity Bridge

This module bridges the baseband AWGN signal model of Section II (`eq:signal_model`), the exact
channel Gramian diagonalizations of Section III (`eq:W_matrix`, `eq:HH_ULA_tripole_tripole`,
`eq:HH_ULA_tripole_dipole`, `lm:dipole_dipole`), and the equal-power and water-filling capacity
formulas of Section IV of Agustin and Mestre, *Near-Field Beamfocusing with Polarized Antennas*
(`arXiv:2311.18334v1`, 2023), using canonical `TauCeti` and `PaperLib` carriers and standard
Lean axioms only.

## Main declarations

* `awgnMeasure`, `awgnMeasure_def`, `instIsProbabilityMeasure_awgnMeasure`: canonical standard
  circularly symmetric complex Gaussian distribution $\mathcal{CN}(\mathbf{0}, \mathbf{I})$ for
  the AWGN vector $\mathbf{w}$ and independent unit-variance input symbol stream $\mathbf{x}$.
* `receivedSignal_hasLaw`, `receivedSignal_cov_eq_smul`, `receivedSignal_hasLaw_of_nonneg`: exact
  complex Gaussian output distribution of $\mathbf{y} = \sqrt{\rho}\mathbf{H}_{\mathrm{eq}}
  \mathbf{F}\mathbf{x} + \mathbf{w}$ (`eq:signal_model`).
* `gaussianMimoRate`, `gaussianMimoRate_def`, `gaussianMimoRate_eq_sum_eigenvalues`: instantaneous
  complex Gaussian MIMO rate $\log_2 \det(\mathbf{I} + \mathbf{\Gamma})$ in bits per channel use.
* `matchedFilterPrecoder`, `equivChannelMatrix_mul_matchedFilterPrecoder`,
  `matchedFilterPrecoder_conjTranspose_mul_self`,
  `trace_matchedFilterPrecoder_conjTranspose_mul_self`,
  `trace_matchedFilterPrecoder_mul_conjTranspose`, `gaussianMimoRate_matchedFilterPrecoder`:
  matched-filter precoder $\mathbf{F} = \mathbf{H}_{\mathrm{eq}}^H \mathrm{diag}(\sqrt{q_i / d_i})$,
  transmit power trace identity, and exact instantaneous MIMO rate.
* `trace_matchedFilterPrecoder_equalPower`, `gaussianMimoRate_matchedFilterPrecoder_equalPower`,
  `trace_matchedFilterPrecoder_waterfill`, `gaussianMimoRate_matchedFilterPrecoder_waterfill`:
  unit-power equal-power and water-filling precoders achieving `equalPowerRate` and
  `InformationTheory.waterfillCapacity`.
* `gaussianMimoRate_channelGramian_three_three`, `gaussianMimoRate_channelGramian_three_two`,
  `gaussianMimoRate_channelGramian_two_two`: physical near-field instantiations for $(3, 3)$,
  $(3, 2)$, and $(2, 2)$ polarized ULA configurations.
-/

public section

namespace Papers.arxiv_2311_18334

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix

/-! ### Part 1: Canonical AWGN measure and received signal Gaussian law -/

/-- Canonical standard circularly symmetric complex Gaussian distribution
$\mathcal{CN}(\mathbf{0}, \mathbf{I}_{r_{\mathrm{pol}}})$ on $\mathbb{C}^{r_{\mathrm{pol}}}$
modeling the additive white Gaussian noise vector $\mathbf{w}$ in `eq:signal_model`. -/
noncomputable def awgnMeasure (r_pol : ℕ) : Measure (Fin r_pol → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0 1

/-- Definitional expansion of `awgnMeasure`. -/
lemma awgnMeasure_def (r_pol : ℕ) :
    awgnMeasure r_pol = TauCeti.Probability.properComplexGaussianMeasure 0 1 := by rfl

/-- The canonical AWGN measure $\mathcal{CN}(\mathbf{0}, \mathbf{I}_{r_{\mathrm{pol}}})$ is a
probability measure. -/
instance instIsProbabilityMeasure_awgnMeasure (r_pol : ℕ) :
    IsProbabilityMeasure (awgnMeasure r_pol) := by
  rw [awgnMeasure_def]
  infer_instance

private lemma properComplexGaussianMeasure_conv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : ι → ℂ) {C₁ C₂ : Matrix ι ι ℂ} (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef) :
    TauCeti.Probability.properComplexGaussianMeasure m₁ C₁ ∗
      TauCeti.Probability.properComplexGaussianMeasure m₂ C₂ =
      TauCeti.Probability.properComplexGaussianMeasure (m₁ + m₂) (C₁ + C₂) := by
  let L : (ι → ℂ) →L[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
    (TauCeti.complexToRealEuclidean ι : (ι → ℂ) →L[ℝ] EuclideanSpace ℝ (ι ⊕ ι))
  apply
    (TauCeti.complexToRealEuclidean ι).toHomeomorph.toMeasurableEquiv.map_measurableEquiv_injective
  have hL_conv :
      (TauCeti.Probability.properComplexGaussianMeasure m₁ C₁ ∗
        TauCeti.Probability.properComplexGaussianMeasure m₂ C₂).map L =
      (TauCeti.Probability.properComplexGaussianMeasure m₁ C₁).map L ∗
        (TauCeti.Probability.properComplexGaussianMeasure m₂ C₂).map L :=
    Measure.map_conv_continuousLinearMap L
  have hmap (m : ι → ℂ) (C : Matrix ι ι ℂ) :
      (TauCeti.Probability.properComplexGaussianMeasure m C).map L =
        multivariateGaussian (TauCeti.complexToRealEuclidean ι m)
          (TauCeti.Probability.complexGaussianRealCovariance C) :=
    TauCeti.Probability.map_complexToRealEuclidean_properComplexGaussianMeasure m C
  change (TauCeti.Probability.properComplexGaussianMeasure m₁ C₁ ∗
      TauCeti.Probability.properComplexGaussianMeasure m₂ C₂).map L =
    (TauCeti.Probability.properComplexGaussianMeasure (m₁ + m₂) (C₁ + C₂)).map L
  rw [hL_conv, hmap, hmap, hmap,
    TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian _ _
      ((TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff C₁).2 hC₁)
      ((TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff C₂).2 hC₂), map_add]
  congr 1; ext a b; cases a <;> cases b <;> simp [add_div, add_comm]

private lemma hasLaw_add_mulVec_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {nR nT : ℕ} (A : Matrix (Fin nR) (Fin nT) ℂ)
    {X : Ω → Fin nT → ℂ} {W : Ω → Fin nR → ℂ}
    (hX : HasLaw X (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (hW : HasLaw W (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (hXW : IndepFun X W P) :
    HasLaw (fun ω ↦ A *ᵥ X ω + W ω)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 + A * Aᴴ)) P := by
  have hAX : HasLaw (fun ω ↦ A *ᵥ X ω)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (A * Aᴴ)) P := by
    simpa only [Matrix.mulVec_zero, add_zero, Matrix.mul_one] using
      hX.affine_properComplexGaussianMeasure Matrix.PosSemidef.one A 0
  have hmul_meas : Measurable (fun x : Fin nT → ℂ ↦ A *ᵥ x) := by fun_prop
  have hind : IndepFun (fun ω ↦ A *ᵥ X ω) W P := hXW.comp hmul_meas measurable_id
  refine ⟨(hind.hasLaw_add hAX hW).aemeasurable, ?_⟩
  change Measure.map ((fun ω ↦ A *ᵥ X ω) + W) P =
    TauCeti.Probability.properComplexGaussianMeasure 0 (1 + A * Aᴴ)
  have hPSD : (A * Aᴴ).PosSemidef := by
    simpa using Matrix.PosSemidef.one.mul_mul_conjTranspose_same A
  rw [(hind.hasLaw_add hAX hW).map_eq,
    properComplexGaussianMeasure_conv 0 0 hPSD Matrix.PosSemidef.one]
  simp [add_comm (A * Aᴴ) 1]

/-- Exact output distribution of the baseband received signal
$\mathbf{y} = \sqrt{\rho}\mathbf{H}_{\mathrm{eq}}\mathbf{F}\mathbf{x} + \mathbf{w}$
(`eq:signal_model`): for independent $\mathbf{x} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_{n_s})$
and $\mathbf{w} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_{r_{\mathrm{pol}}})$, $\mathbf{y}$ is
proper complex Gaussian with mean $\mathbf{0}$ and covariance
$\mathbf{I}_{r_{\mathrm{pol}}} + \mathbf{A}\mathbf{A}^H$, where
$\mathbf{A} = \sqrt{\rho}\mathbf{H}_{\mathrm{eq}}\mathbf{F}$. -/
theorem receivedSignal_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M r_pol t_pol n_s : ℕ}
    (hr : r_pol ≤ 3) (ht : t_pol ≤ 3) (η lam Δ_T D ρ : ℝ)
    (F : Matrix (ulaIndexSet M × Fin t_pol) (Fin n_s) ℂ)
    {X : Ω → Fin n_s → ℂ} {W : Ω → Fin r_pol → ℂ}
    (hX : HasLaw X (awgnMeasure n_s) P)
    (hW : HasLaw W (awgnMeasure r_pol) P)
    (hXW : IndepFun X W P) :
    HasLaw
      (fun ω ↦ receivedSignal hr ht η lam Δ_T D ρ F (X ω) (W ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 + (((Real.sqrt ρ : ℝ) : ℂ) •
          (equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D * F)) *
          (((Real.sqrt ρ : ℝ) : ℂ) •
            (equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D * F))ᴴ))
      P := by
  have heq :
      (fun ω ↦ receivedSignal hr ht η lam Δ_T D ρ F (X ω) (W ω)) =
        fun ω ↦
          (((Real.sqrt ρ : ℝ) : ℂ) •
            (equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D * F)).mulVec (X ω) + W ω := by
    funext ω
    rw [receivedSignal_def, Matrix.smul_mulVec]
  rw [heq]
  rw [awgnMeasure_def] at hX hW
  exact hasLaw_add_mulVec_properComplexGaussian
    (((Real.sqrt ρ : ℝ) : ℂ) • (equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D * F))
    hX hW hXW

/-- Covariance simplification for the signal contribution when $\rho \ge 0$:
$(\sqrt{\rho}\mathbf{H}_{\mathrm{eq}}\mathbf{F})(\sqrt{\rho}\mathbf{H}_{\mathrm{eq}}\mathbf{F})^H
= \rho (\mathbf{H}_{\mathrm{eq}}\mathbf{F})(\mathbf{H}_{\mathrm{eq}}\mathbf{F})^H$. -/
theorem receivedSignal_cov_eq_smul {M r_pol t_pol n_s : ℕ}
    (hr : r_pol ≤ 3) (ht : t_pol ≤ 3) (η lam Δ_T D : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (F : Matrix (ulaIndexSet M × Fin t_pol) (Fin n_s) ℂ) :
    (((Real.sqrt ρ : ℝ) : ℂ) •
      (equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D * F)) *
      (((Real.sqrt ρ : ℝ) : ℂ) •
        (equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D * F))ᴴ =
      (ρ : ℂ) • ((equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D * F) *
        (equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D * F)ᴴ) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  simp only [Complex.star_def, Complex.conj_ofReal]
  exact_mod_cast Real.mul_self_sqrt hρ

/-- Simplified received signal distribution for $\rho \ge 0$:
$\mathbf{y} \sim \mathcal{CN}\!\left(\mathbf{0},\, \mathbf{I}_{r_{\mathrm{pol}}} +
\rho (\mathbf{H}_{\mathrm{eq}}\mathbf{F})(\mathbf{H}_{\mathrm{eq}}\mathbf{F})^H\right)$. -/
theorem receivedSignal_hasLaw_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M r_pol t_pol n_s : ℕ}
    (hr : r_pol ≤ 3) (ht : t_pol ≤ 3) (η lam Δ_T D : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (F : Matrix (ulaIndexSet M × Fin t_pol) (Fin n_s) ℂ)
    {X : Ω → Fin n_s → ℂ} {W : Ω → Fin r_pol → ℂ}
    (hX : HasLaw X (awgnMeasure n_s) P)
    (hW : HasLaw W (awgnMeasure r_pol) P)
    (hXW : IndepFun X W P) :
    HasLaw
      (fun ω ↦ receivedSignal hr ht η lam Δ_T D ρ F (X ω) (W ω))
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 + (ρ : ℂ) • ((equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D * F) *
          (equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D * F)ᴴ)))
      P := by
  rw [← receivedSignal_cov_eq_smul hr ht η lam Δ_T D hρ F]
  exact receivedSignal_hasLaw hr ht η lam Δ_T D ρ F hX hW hXW

/-! ### Part 2: Instantaneous Gaussian MIMO rate and matched-filter precoder -/

/-- Instantaneous complex Gaussian MIMO mutual information / achievable rate in bits per channel
use for post-processing SNR matrix $\mathbf{\Gamma} \in \mathbb{C}^{n_R \times n_R}$:
$\log_2 \mathrm{Re}(\det(\mathbf{I}_{n_R} + \mathbf{\Gamma}))$. -/
noncomputable def gaussianMimoRate {nR : ℕ} (Γ : Matrix (Fin nR) (Fin nR) ℂ) : ℝ :=
  Real.logb 2 (Complex.re (1 + Γ).det)

/-- Definitional expansion of `gaussianMimoRate`. -/
lemma gaussianMimoRate_def {nR : ℕ} (Γ : Matrix (Fin nR) (Fin nR) ℂ) :
    gaussianMimoRate Γ = Real.logb 2 (Complex.re (1 + Γ).det) := by rfl

/-- Spectral eigenvalue expansion of `gaussianMimoRate` for any positive-semidefinite matrix
$\mathbf{\Gamma}$: $\log_2 \det(\mathbf{I} + \mathbf{\Gamma}) =
\sum_i \log_2(1 + \lambda_i(\mathbf{\Gamma}))$. -/
theorem gaussianMimoRate_eq_sum_eigenvalues {nR : ℕ} {Γ : Matrix (Fin nR) (Fin nR) ℂ}
    (hΓ : Γ.PosSemidef) :
    gaussianMimoRate Γ = ∑ i : Fin nR, Real.logb 2 (1 + hΓ.isHermitian.eigenvalues i) := by
  let U : Matrix (Fin nR) (Fin nR) ℂ := hΓ.isHermitian.eigenvectorUnitary
  have hU : U * star U = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hΓ.isHermitian.eigenvectorUnitary.prop
  have hU' : star U * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hΓ.isHermitian.eigenvectorUnitary.prop
  have hspec : Γ = U * Matrix.diagonal (RCLike.ofReal ∘ hΓ.isHermitian.eigenvalues) * star U :=
    hΓ.isHermitian.spectral_theorem
  have hone :
      (1 : Matrix (Fin nR) (Fin nR) ℂ) + Γ =
        U * Matrix.diagonal (fun i : Fin nR ↦ ((1 + hΓ.isHermitian.eigenvalues i : ℝ) : ℂ)) *
          star U := by
    rw [show Matrix.diagonal (fun i : Fin nR ↦ ((1 + hΓ.isHermitian.eigenvalues i : ℝ) : ℂ)) =
        (1 : Matrix (Fin nR) (Fin nR) ℂ) +
          Matrix.diagonal (RCLike.ofReal ∘ hΓ.isHermitian.eigenvalues) by
        ext i j; by_cases hij : i = j <;> simp [hij],
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU, ← hspec]
  have hdet :
      (1 + Γ).det = ∏ i : Fin nR, ((1 + hΓ.isHermitian.eigenvalues i : ℝ) : ℂ) := by
    rw [hone, Matrix.det_mul, Matrix.det_mul, mul_comm (U.det * _), ← mul_assoc,
      ← Matrix.det_mul, hU', Matrix.det_one, one_mul, Matrix.det_diagonal]
  rw [gaussianMimoRate_def, hdet, ← Complex.ofReal_prod, Complex.ofReal_re, Real.logb,
    Real.log_prod fun i _ ↦ by linarith [hΓ.eigenvalues_nonneg i], Finset.sum_div]
  rfl

/-- Matched-filter / right singular-vector precoder
$\mathbf{F} = \mathbf{H}_{\mathrm{eq}}^H \mathrm{diag}(\sqrt{\max(0, q_i)/d_i})$ for a
diagonal channel Gramian $\mathbf{W} = \mathrm{diag}(d_i)$ and modal power weights $q_i$,
putting zero on any nonpositive mode $d_i \le 0$. -/
noncomputable def matchedFilterPrecoder (M r_pol t_pol : ℕ) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3)
    (η lam Δ_T D : ℝ) (d q : Fin r_pol → ℝ) :
    Matrix (ulaIndexSet M × Fin t_pol) (Fin r_pol) ℂ :=
  (equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D).conjTranspose *
    Matrix.diagonal fun i : Fin r_pol ↦
      if d i ≤ 0 then 0 else ((Real.sqrt (max 0 (q i) / d i) : ℝ) : ℂ)

/-- Definitional expansion of `matchedFilterPrecoder`. -/
lemma matchedFilterPrecoder_def (M r_pol t_pol : ℕ) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3)
    (η lam Δ_T D : ℝ) (d q : Fin r_pol → ℝ) :
    matchedFilterPrecoder M r_pol t_pol hr ht η lam Δ_T D d q =
      (equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D).conjTranspose *
        Matrix.diagonal fun i : Fin r_pol ↦
          if d i ≤ 0 then 0 else ((Real.sqrt (max 0 (q i) / d i) : ℝ) : ℂ) := by rfl

/-- When the channel Gramian $\mathbf{W} = \mathbf{H}_{\mathrm{eq}}\mathbf{H}_{\mathrm{eq}}^H$ is
real diagonal with positive entries $d_i > 0$ and modal weights $q_i \ge 0$, the effective channel
$\mathbf{H}_{\mathrm{eq}}\mathbf{F}$ under `matchedFilterPrecoder` is diagonal with entries
$\sqrt{q_i d_i}$. -/
theorem equivChannelMatrix_mul_matchedFilterPrecoder (M r_pol t_pol : ℕ)
    (hr : r_pol ≤ 3) (ht : t_pol ≤ 3) (η lam Δ_T D : ℝ) {d q : Fin r_pol → ℝ}
    (hdiag :
      channelGramian M r_pol t_pol hr ht η lam Δ_T D = (Matrix.diagonal d).map Complex.ofReal)
    (hd : ∀ i, 0 < d i) (hq : ∀ i, 0 ≤ q i) :
    equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D *
        matchedFilterPrecoder M r_pol t_pol hr ht η lam Δ_T D d q =
      Matrix.diagonal (fun i : Fin r_pol ↦ ((Real.sqrt (q i * d i) : ℝ) : ℂ)) := by
  rw [matchedFilterPrecoder_def, ← Matrix.mul_assoc, ← channelGramian_def, hdiag,
    Matrix.diagonal_map Complex.ofReal_zero, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  have hdi : ¬ d i ≤ 0 := not_le.mpr (hd i)
  simp only [hdi, ↓reduceIte, max_eq_right (hq i)]
  rw [← Complex.ofReal_mul]
  congr 1
  have hsq : Real.sqrt (d i ^ 2) = d i := Real.sqrt_sq (hd i).le
  calc d i * Real.sqrt (q i / d i)
      = Real.sqrt (d i ^ 2) * Real.sqrt (q i / d i) := by rw [hsq]
    _ = Real.sqrt (d i ^ 2 * (q i / d i)) := (Real.sqrt_mul (sq_nonneg (d i)) _).symm
    _ = Real.sqrt (q i * d i) := by
        congr 1
        field_simp [(hd i).ne']

/-- Gram matrix of `matchedFilterPrecoder`: when $\mathbf{W} = \mathrm{diag}(d_i)$ with
$d_i > 0$ and $q_i \ge 0$, $\mathbf{F}^H \mathbf{F} = \mathrm{diag}(q_i)$. -/
theorem matchedFilterPrecoder_conjTranspose_mul_self (M r_pol t_pol : ℕ)
    (hr : r_pol ≤ 3) (ht : t_pol ≤ 3) (η lam Δ_T D : ℝ) {d q : Fin r_pol → ℝ}
    (hdiag :
      channelGramian M r_pol t_pol hr ht η lam Δ_T D = (Matrix.diagonal d).map Complex.ofReal)
    (hd : ∀ i, 0 < d i) (hq : ∀ i, 0 ≤ q i) :
    (matchedFilterPrecoder M r_pol t_pol hr ht η lam Δ_T D d q)ᴴ *
        matchedFilterPrecoder M r_pol t_pol hr ht η lam Δ_T D d q =
      Matrix.diagonal (fun i : Fin r_pol ↦ ((q i : ℝ) : ℂ)) := by
  set S : Matrix (Fin r_pol) (Fin r_pol) ℂ :=
    Matrix.diagonal fun i : Fin r_pol ↦
      if d i ≤ 0 then 0 else ((Real.sqrt (max 0 (q i) / d i) : ℝ) : ℂ)
  have hS : Sᴴ = S := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [S, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
      split_ifs <;> simp
    · simp [S, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  rw [matchedFilterPrecoder_def]
  change ((equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D)ᴴ * S)ᴴ *
      ((equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D)ᴴ * S) = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS, Matrix.mul_assoc,
    ← Matrix.mul_assoc (equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D), ← channelGramian_def,
    hdiag, Matrix.diagonal_map Complex.ofReal_zero]
  dsimp only [S]
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  have hdi : ¬ d i ≤ 0 := not_le.mpr (hd i)
  simp only [hdi, ↓reduceIte, max_eq_right (hq i)]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hqdiv : 0 ≤ q i / d i := div_nonneg (hq i) (hd i).le
  calc Real.sqrt (q i / d i) * (d i * Real.sqrt (q i / d i))
      = (Real.sqrt (q i / d i) * Real.sqrt (q i / d i)) * d i := by ring
    _ = (q i / d i) * d i := by rw [Real.mul_self_sqrt hqdiv]
    _ = q i := div_mul_cancel₀ (q i) (hd i).ne'

/-- Transmit power trace $\mathrm{Tr}(\mathbf{F}^H \mathbf{F}) = \sum_i q_i$ of
`matchedFilterPrecoder`. -/
theorem trace_matchedFilterPrecoder_conjTranspose_mul_self (M r_pol t_pol : ℕ)
    (hr : r_pol ≤ 3) (ht : t_pol ≤ 3) (η lam Δ_T D : ℝ) {d q : Fin r_pol → ℝ}
    (hdiag :
      channelGramian M r_pol t_pol hr ht η lam Δ_T D = (Matrix.diagonal d).map Complex.ofReal)
    (hd : ∀ i, 0 < d i) (hq : ∀ i, 0 ≤ q i) :
    Matrix.trace
        ((matchedFilterPrecoder M r_pol t_pol hr ht η lam Δ_T D d q)ᴴ *
          matchedFilterPrecoder M r_pol t_pol hr ht η lam Δ_T D d q) =
      ((∑ i : Fin r_pol, q i : ℝ) : ℂ) := by
  rw [matchedFilterPrecoder_conjTranspose_mul_self M r_pol t_pol hr ht η lam Δ_T D hdiag hd hq,
    Matrix.trace_diagonal, Complex.ofReal_sum]

/-- Transmit power trace $\mathrm{Tr}(\mathbf{F}\mathbf{F}^H) = \sum_i q_i$ of
`matchedFilterPrecoder`. -/
theorem trace_matchedFilterPrecoder_mul_conjTranspose (M r_pol t_pol : ℕ)
    (hr : r_pol ≤ 3) (ht : t_pol ≤ 3) (η lam Δ_T D : ℝ) {d q : Fin r_pol → ℝ}
    (hdiag :
      channelGramian M r_pol t_pol hr ht η lam Δ_T D = (Matrix.diagonal d).map Complex.ofReal)
    (hd : ∀ i, 0 < d i) (hq : ∀ i, 0 ≤ q i) :
    Matrix.trace
        (matchedFilterPrecoder M r_pol t_pol hr ht η lam Δ_T D d q *
          (matchedFilterPrecoder M r_pol t_pol hr ht η lam Δ_T D d q)ᴴ) =
      ((∑ i : Fin r_pol, q i : ℝ) : ℂ) := by
  rw [Matrix.trace_mul_comm,
    trace_matchedFilterPrecoder_conjTranspose_mul_self M r_pol t_pol hr ht η lam Δ_T D hdiag hd hq]

/-- Instantaneous MIMO rate in bits achieved by `matchedFilterPrecoder`: for $\rho \ge 0$,
positive diagonal Gramian eigenvalues $d_i > 0$, and modal weights $q_i \ge 0$, the effective
channel $\mathbf{A} = \sqrt{\rho}\mathbf{H}_{\mathrm{eq}}\mathbf{F}$ satisfies
`gaussianMimoRate (A * Aᴴ) = ∑ i, Real.logb 2 (1 + ρ * q i * d i)`. -/
theorem gaussianMimoRate_matchedFilterPrecoder (M r_pol t_pol : ℕ)
    (hr : r_pol ≤ 3) (ht : t_pol ≤ 3) (η lam Δ_T D : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {d q : Fin r_pol → ℝ}
    (hdiag :
      channelGramian M r_pol t_pol hr ht η lam Δ_T D = (Matrix.diagonal d).map Complex.ofReal)
    (hd : ∀ i, 0 < d i) (hq : ∀ i, 0 ≤ q i) :
    let A := ((Real.sqrt ρ : ℝ) : ℂ) •
      (equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D *
        matchedFilterPrecoder M r_pol t_pol hr ht η lam Δ_T D d q)
    gaussianMimoRate (A * Aᴴ) =
      ∑ i : Fin r_pol, Real.logb 2 (1 + ρ * q i * d i) := by
  intro A
  have hcov :
      A * Aᴴ = Matrix.diagonal (fun i : Fin r_pol ↦ ((ρ * q i * d i : ℝ) : ℂ)) := by
    dsimp only [A]
    rw [receivedSignal_cov_eq_smul hr ht η lam Δ_T D hρ
      (matchedFilterPrecoder M r_pol t_pol hr ht η lam Δ_T D d q),
      equivChannelMatrix_mul_matchedFilterPrecoder M r_pol t_pol hr ht η lam Δ_T D hdiag hd hq]
    have hdiagH :
        (Matrix.diagonal (fun i : Fin r_pol ↦ ((Real.sqrt (q i * d i) : ℝ) : ℂ)))ᴴ =
          Matrix.diagonal (fun i : Fin r_pol ↦ ((Real.sqrt (q i * d i) : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
    rw [hdiagH, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (mul_nonneg (hq i) (hd i).le), mul_assoc]
    · simp [Matrix.smul_apply, hij]
  have hone :
      (1 : Matrix (Fin r_pol) (Fin r_pol) ℂ) + A * Aᴴ =
        Matrix.diagonal (fun i : Fin r_pol ↦ ((1 + ρ * q i * d i : ℝ) : ℂ)) := by
    rw [hcov]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [gaussianMimoRate_def, hone, Matrix.det_diagonal, ← Complex.ofReal_prod,
    Complex.ofReal_re, Real.logb, Real.log_prod (fun i _ ↦ by
      have hpos : 0 < 1 + ρ * q i * d i := by
        have : 0 ≤ ρ * q i * d i := mul_nonneg (mul_nonneg hρ (hq i)) (hd i).le
        linarith
      exact hpos.ne'), Finset.sum_div]
  rfl

/-! ### Part 3: Equal-power and water-filling precoder capacity equivalences -/

/-- Equal-power matched-filter precoder has unit transmit power trace
$\mathrm{Tr}(\mathbf{F}\mathbf{F}^H) = 1$ whenever $r_{\mathrm{pol}} > 0$. -/
theorem trace_matchedFilterPrecoder_equalPower (M r_pol t_pol : ℕ)
    (hr_pos : 0 < r_pol) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3) (η lam Δ_T D : ℝ)
    {d : Fin r_pol → ℝ}
    (hdiag :
      channelGramian M r_pol t_pol hr ht η lam Δ_T D = (Matrix.diagonal d).map Complex.ofReal)
    (hd : ∀ i, 0 < d i) :
    let q : Fin r_pol → ℝ := fun _ ↦ 1 / (r_pol : ℝ)
    let F := matchedFilterPrecoder M r_pol t_pol hr ht η lam Δ_T D d q
    Matrix.trace (F * Fᴴ) = 1 := by
  intro q F
  have hr_r : (0 : ℝ) < (r_pol : ℝ) := Nat.cast_pos.mpr hr_pos
  have hq : ∀ i, 0 ≤ q i := fun _ ↦ div_nonneg zero_le_one hr_r.le
  rw [trace_matchedFilterPrecoder_mul_conjTranspose M r_pol t_pol hr ht η lam Δ_T D hdiag hd hq]
  simp only [q, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one_div_cancel hr_r.ne', Complex.ofReal_one]

/-- Equal-power matched-filter precoding achieves `equalPowerRate ρ d` directly as the
instantaneous Gaussian MIMO rate of the physical `receivedSignal` covariance. -/
theorem gaussianMimoRate_matchedFilterPrecoder_equalPower (M r_pol t_pol : ℕ)
    (hr_pos : 0 < r_pol) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3) (η lam Δ_T D : ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {d : Fin r_pol → ℝ}
    (hdiag :
      channelGramian M r_pol t_pol hr ht η lam Δ_T D = (Matrix.diagonal d).map Complex.ofReal)
    (hd : ∀ i, 0 < d i) :
    let q : Fin r_pol → ℝ := fun _ ↦ 1 / (r_pol : ℝ)
    let A := ((Real.sqrt ρ : ℝ) : ℂ) •
      (equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D *
        matchedFilterPrecoder M r_pol t_pol hr ht η lam Δ_T D d q)
    gaussianMimoRate (A * Aᴴ) = equalPowerRate ρ d := by
  intro q A
  have hr_r : (0 : ℝ) < (r_pol : ℝ) := Nat.cast_pos.mpr hr_pos
  have hq : ∀ i, 0 ≤ q i := fun _ ↦ div_nonneg zero_le_one hr_r.le
  rw [gaussianMimoRate_matchedFilterPrecoder M r_pol t_pol hr ht η lam Δ_T D hρ hdiag hd hq,
    equalPowerRate_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [q, mul_one_div]

/-- Water-filling matched-filter precoder has unit transmit power trace
$\mathrm{Tr}(\mathbf{F}\mathbf{F}^H) = 1$ whenever $r_{\mathrm{pol}} > 0$ and $\rho > 0$. -/
theorem trace_matchedFilterPrecoder_waterfill (M r_pol t_pol : ℕ)
    (hr_pos : 0 < r_pol) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3) (η lam Δ_T D : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) {d : Fin r_pol → ℝ}
    (hdiag :
      channelGramian M r_pol t_pol hr ht η lam Δ_T D = (Matrix.diagonal d).map Complex.ofReal)
    (hd : ∀ i, 0 < d i) :
    let q : Fin r_pol → ℝ :=
      fun i ↦ InformationTheory.waterfillPower (InformationTheory.waterfillLevel d ρ) (d i) / ρ
    let F := matchedFilterPrecoder M r_pol t_pol hr ht η lam Δ_T D d q
    Matrix.trace (F * Fᴴ) = 1 := by
  intro q F
  have hwf := waterfillCapacity_eq_unitPower_achievableRate
    (fun i ↦ (hd i).le) ⟨⟨0, hr_pos⟩, hd ⟨0, hr_pos⟩⟩ hρ
  rcases hwf with ⟨hq_nonneg, hq_sum, _, _, _, _⟩
  rw [trace_matchedFilterPrecoder_mul_conjTranspose M r_pol t_pol hr ht η lam Δ_T D hdiag hd
    hq_nonneg, hq_sum, Complex.ofReal_one]

/-- Water-filling matched-filter precoding achieves `InformationTheory.waterfillCapacity d ρ`
directly as the instantaneous Gaussian MIMO rate of the physical `receivedSignal` covariance. -/
theorem gaussianMimoRate_matchedFilterPrecoder_waterfill (M r_pol t_pol : ℕ)
    (hr_pos : 0 < r_pol) (hr : r_pol ≤ 3) (ht : t_pol ≤ 3) (η lam Δ_T D : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) {d : Fin r_pol → ℝ}
    (hdiag :
      channelGramian M r_pol t_pol hr ht η lam Δ_T D = (Matrix.diagonal d).map Complex.ofReal)
    (hd : ∀ i, 0 < d i) :
    let q : Fin r_pol → ℝ :=
      fun i ↦ InformationTheory.waterfillPower (InformationTheory.waterfillLevel d ρ) (d i) / ρ
    let A := ((Real.sqrt ρ : ℝ) : ℂ) •
      (equivChannelMatrix M r_pol t_pol hr ht η lam Δ_T D *
        matchedFilterPrecoder M r_pol t_pol hr ht η lam Δ_T D d q)
    gaussianMimoRate (A * Aᴴ) = InformationTheory.waterfillCapacity d ρ := by
  intro q A
  have hwf := waterfillCapacity_eq_unitPower_achievableRate
    (fun i ↦ (hd i).le) ⟨⟨0, hr_pos⟩, hd ⟨0, hr_pos⟩⟩ hρ
  rcases hwf with ⟨hq_nonneg, _, _, hq_rate, _, _⟩
  rw [gaussianMimoRate_matchedFilterPrecoder M r_pol t_pol hr ht η lam Δ_T D hρ.le hdiag hd
    hq_nonneg, hq_rate]

/-! ### Part 4: Physical $(3, 3)$, $(3, 2)$, and $(2, 2)$ capacity bridge corollaries -/

/-- Near-field $(3, 3)$ tripole-tripole physical capacity bridge: for $M \ge 1$, $\eta \ne 0$,
$\lambda \ne 0$, $\Delta_T \ne 0$, $D > 0$, and $\rho > 0$, the water-filling matched-filter
precoder $\mathbf{F}$ has unit transmit power trace $\mathrm{Tr}(\mathbf{F}\mathbf{F}^H) = 1$ and
its instantaneous MIMO rate `gaussianMimoRate (A * Aᴴ)` equals
`InformationTheory.waterfillCapacity (channelGramian_isHermitian ...).eigenvalues ρ`. -/
theorem gaussianMimoRate_channelGramian_three_three {M : ℕ} (hM : 1 ≤ M)
    {η lam Δ_T D ρ : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0) (hΔ : Δ_T ≠ 0)
    (hD : 0 < D) (hρ : 0 < ρ) :
    let d := gramian3x3Diag M η lam Δ_T D
    let q : Fin 3 → ℝ :=
      fun i ↦ InformationTheory.waterfillPower (InformationTheory.waterfillLevel d ρ) (d i) / ρ
    let F := matchedFilterPrecoder M 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D d q
    let A := ((Real.sqrt ρ : ℝ) : ℂ) •
      (equivChannelMatrix M 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D * F)
    Matrix.trace (F * Fᴴ) = 1 ∧
      gaussianMimoRate (A * Aᴴ) =
        InformationTheory.waterfillCapacity
          (channelGramian_isHermitian M 3 3 (le_refl 3) (le_refl 3) η lam Δ_T D).eigenvalues ρ := by
  intro d q F A
  have hdiag := channelGramian_three_three_eq_diagonal M η lam Δ_T hD
  have hd := gramian3x3Diag_pos hM hη hlam hΔ hD
  refine ⟨trace_matchedFilterPrecoder_waterfill M 3 3 (by decide) (le_refl 3) (le_refl 3)
      η lam Δ_T D hρ hdiag hd, ?_⟩
  rw [gaussianMimoRate_matchedFilterPrecoder_waterfill M 3 3 (by decide) (le_refl 3) (le_refl 3)
      η lam Δ_T D hρ hdiag hd,
    waterfillCapacity_channelGramian_three_three M η lam Δ_T hD ρ]

/-- Near-field $(3, 2)$ receive-tripole / transmit-dipole physical capacity bridge: for $M \ge 1$,
$\eta \ne 0$, $\lambda \ne 0$, $\Delta_T \ne 0$, $D > 0$, and $\rho > 0$, the water-filling
matched-filter precoder $\mathbf{F}$ has unit transmit power trace
$\mathrm{Tr}(\mathbf{F}\mathbf{F}^H) = 1$ and its instantaneous MIMO rate equals
`InformationTheory.waterfillCapacity (channelGramian_isHermitian ...).eigenvalues ρ`. -/
theorem gaussianMimoRate_channelGramian_three_two {M : ℕ} (hM : 1 ≤ M)
    {η lam Δ_T D ρ : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0) (hΔ : Δ_T ≠ 0)
    (hD : 0 < D) (hρ : 0 < ρ) :
    let d := gramian3x2Diag M η lam Δ_T D
    let q : Fin 3 → ℝ :=
      fun i ↦ InformationTheory.waterfillPower (InformationTheory.waterfillLevel d ρ) (d i) / ρ
    let F := matchedFilterPrecoder M 3 2 (le_refl 3) (by decide) η lam Δ_T D d q
    let A := ((Real.sqrt ρ : ℝ) : ℂ) •
      (equivChannelMatrix M 3 2 (le_refl 3) (by decide) η lam Δ_T D * F)
    Matrix.trace (F * Fᴴ) = 1 ∧
      gaussianMimoRate (A * Aᴴ) =
        InformationTheory.waterfillCapacity
          (channelGramian_isHermitian M 3 2 (le_refl 3) (by decide) η lam Δ_T D).eigenvalues ρ := by
  intro d q F A
  have hdiag := channelGramian_three_two_eq_diagonal M η lam Δ_T hD
  have hd := gramian3x2Diag_pos hM hη hlam hΔ hD
  refine ⟨trace_matchedFilterPrecoder_waterfill M 3 2 (by decide) (le_refl 3) (by decide)
      η lam Δ_T D hρ hdiag hd, ?_⟩
  rw [gaussianMimoRate_matchedFilterPrecoder_waterfill M 3 2 (by decide) (le_refl 3) (by decide)
      η lam Δ_T D hρ hdiag hd,
    waterfillCapacity_channelGramian_three_two M η lam Δ_T hD ρ]

/-- Near-field $(2, 2)$ dipole-dipole physical capacity bridge: for every $M \in \mathbb{N}$,
$\eta \ne 0$, $\lambda \ne 0$, $D > 0$, and $\rho > 0$, the water-filling matched-filter precoder
$\mathbf{F}$ has unit transmit power trace $\mathrm{Tr}(\mathbf{F}\mathbf{F}^H) = 1$ and its
instantaneous MIMO rate equals
`InformationTheory.waterfillCapacity (channelGramian_isHermitian ...).eigenvalues ρ`. -/
theorem gaussianMimoRate_channelGramian_two_two (M : ℕ)
    {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0) (Δ_T : ℝ) {D ρ : ℝ}
    (hD : 0 < D) (hρ : 0 < ρ) :
    let d := gramian2x2Diag M η lam Δ_T D
    let q : Fin 2 → ℝ :=
      fun i ↦ InformationTheory.waterfillPower (InformationTheory.waterfillLevel d ρ) (d i) / ρ
    let F := matchedFilterPrecoder M 2 2 (by decide) (by decide) η lam Δ_T D d q
    let A := ((Real.sqrt ρ : ℝ) : ℂ) •
      (equivChannelMatrix M 2 2 (by decide) (by decide) η lam Δ_T D * F)
    Matrix.trace (F * Fᴴ) = 1 ∧
      gaussianMimoRate (A * Aᴴ) =
        InformationTheory.waterfillCapacity
          (channelGramian_isHermitian M 2 2 (by decide) (by decide) η lam Δ_T D).eigenvalues ρ := by
  intro d q F A
  have hdiag := channelGramian_two_two_eq_diagonal M η lam Δ_T hD
  have hd := gramian2x2Diag_pos M hη hlam Δ_T hD
  refine ⟨trace_matchedFilterPrecoder_waterfill M 2 2 (by decide) (by decide) (by decide)
      η lam Δ_T D hρ hdiag hd, ?_⟩
  rw [gaussianMimoRate_matchedFilterPrecoder_waterfill M 2 2 (by decide) (by decide) (by decide)
      η lam Δ_T D hρ hdiag hd,
    waterfillCapacity_channelGramian_two_two M η lam Δ_T hD ρ]

end Papers.arxiv_2311_18334
