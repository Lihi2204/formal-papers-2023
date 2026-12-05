module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sapna Thapar, Deepak Mishra, Derrick Wing
   Kwan Ng, Ravikant Saini, "Secrecy Outage Probability Analysis for Downlink Untrusted NOMA
   Under Practical SIC Error", arXiv:2308.08804 (v1), https://arxiv.org/abs/2308.08804. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Probability.HasLaw
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Channel Statistics, Decoding Orders, and Achievable Secrecy Rates for Untrusted NOMA

Formalizes Section 2 of `arXiv:2308.08804v1`: the downlink two-user untrusted power-domain NOMA
system model, circularly symmetric complex Gaussian Rayleigh-fading channel law, independent
exponential channel power gains, two-stage decoding-order matrix enumeration, and Shannon
achievable and physical-layer secrecy rates.

## Main declarations

* `Papers.«arxiv-2308.08804».pathLossMean`, `Papers.«arxiv-2308.08804».transmitSNR`: large-scale
  path-loss mean channel gain $\lambda_n = L_c d_n^{-e}$ and transmit SNR $\rho_t = P_t / \sigma^2$.
* `Papers.«arxiv-2308.08804».rayleighChannelCov`, `Papers.«arxiv-2308.08804».rayleighChannelLaw`:
  proper complex Gaussian joint channel law for $(h_1, h_2)$ with Rayleigh envelopes, independent
  exponential power gains $|h_1|^2, |h_2|^2$, and joint product law
  `hasLaw_prod_norm_sq_rayleighChannelLaw`.
* `Papers.«arxiv-2308.08804».DecodingOrder`, `Papers.«arxiv-2308.08804».decodingOrderEquivPermProd`,
  `Papers.«arxiv-2308.08804».card_decodingOrder`, `Papers.«arxiv-2308.08804».decodingOrderOne`,
  `Papers.«arxiv-2308.08804».decodingOrderTwo`, `Papers.«arxiv-2308.08804».decodingOrderThree`,
  `Papers.«arxiv-2308.08804».decodingOrderFour`,
  `Papers.«arxiv-2308.08804».decodingOrder_eq_four_cases`: the $2 \times 2$ decoding-order matrices
  for two untrusted users and their four-element classification.
* `Papers.«arxiv-2308.08804».achievableRate`, `Papers.«arxiv-2308.08804».secrecyRate`,
  `Papers.«arxiv-2308.08804».secrecyRate_pos_iff`,
  `Papers.«arxiv-2308.08804».secrecyRate_lt_iff_ratio_lt`: Shannon achievable rate and
  physical-layer secrecy rate.

## Source correspondence

`arXiv:2308.08804v1` (`R3.tex`, Section `\label{section2}`):

* Section 2.1 (`\label{system_model}`): `pathLossMean`, `transmitSNR`, `rayleighChannelCov`,
  `rayleighChannelLaw`, `hasLaw_norm_rayleighChannelLaw_zero`,
  `hasLaw_norm_rayleighChannelLaw_one`, `hasLaw_norm_sq_rayleighChannelLaw_zero`,
  `hasLaw_norm_sq_rayleighChannelLaw_one`, `indepFun_norm_sq_rayleighChannelLaw`,
  `hasLaw_prod_norm_sq_rayleighChannelLaw`.
* Section 2.2 (`\label{DO}`, `\label{info_rate}`, `\label{secrecy_rate}`): `DecodingOrder`,
  `decodingOrderEquivPermProd`, `card_decodingOrder`, `decodingOrderOne`–`decodingOrderFour`,
  `decodingOrder_eq_four_cases`, `achievableRate`, `secrecyRate`, `secrecyRate_pos_iff`,
  `secrecyRate_lt_iff_ratio_lt`.

-/

public section

namespace Papers.arxiv_2308_08804

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix

section SystemModel

/-- Mean channel power gain $\lambda_n = L_c d_n^{-e}$ between the base station and user $U_n$
at link distance $d_n$, with path-loss constant $L_c$ and path-loss exponent $e$. -/
noncomputable def pathLossMean (Lc e d : ℝ) : ℝ := Lc * d ^ (-e)

theorem pathLossMean_def (Lc e d : ℝ) : pathLossMean Lc e d = Lc * d ^ (-e) := by rfl

/-- The mean channel power gain is strictly positive for positive path-loss constant and
positive link distance. -/
theorem pathLossMean_pos {Lc e d : ℝ} (hLc : 0 < Lc) (hd : 0 < d) :
    0 < pathLossMean Lc e d := by
  exact mul_pos hLc (Real.rpow_pos_of_pos hd (-e))

/-- For positive path-loss constant and nonnegative path-loss exponent, the mean channel power
gain is antitone in the link distance. -/
theorem pathLossMean_antitone_dist {Lc e d₁ d₂ : ℝ} (hLc : 0 < Lc) (he : 0 ≤ e)
    (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) :
    pathLossMean Lc e d₂ ≤ pathLossMean Lc e d₁ := by
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hd₁ hd (neg_nonpos.mpr he)) hLc.le

/-- Strict antitonicity of the mean channel power gain in link distance for $L_c > 0$ and
$e > 0$. -/
theorem pathLossMean_strictAnti_dist {Lc e d₁ d₂ : ℝ} (hLc : 0 < Lc) (he : 0 < e)
    (hd₁ : 0 < d₁) (hd : d₁ < d₂) :
    pathLossMean Lc e d₂ < pathLossMean Lc e d₁ := by
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hd₁ hd (neg_neg_of_pos he)) hLc

/-- Base-station transmit signal-to-noise ratio $\rho_t = P_t / \sigma^2$ for total transmit power
$P_t$ and receiver AWGN variance $\sigma^2$. -/
noncomputable def transmitSNR (Pt σSq : ℝ) : ℝ := Pt / σSq

theorem transmitSNR_def (Pt σSq : ℝ) : transmitSNR Pt σSq = Pt / σSq := by rfl

/-- The transmit SNR is strictly positive for positive transmit power and positive noise
variance. -/
theorem transmitSNR_pos {Pt σSq : ℝ} (hPt : 0 < Pt) (hσ : 0 < σSq) :
    0 < transmitSNR Pt σSq := by
  exact div_pos hPt hσ

/-- Diagonal covariance matrix $\mathrm{diag}(\lambda_1, \lambda_2)$ of the two-user
Rayleigh-fading channel coefficient vector $(h_1, h_2) \in \mathbb{C}^2$. -/
noncomputable def rayleighChannelCov (lam₁ lam₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (lam₁ : ℂ) else (lam₂ : ℂ))

theorem rayleighChannelCov_def (lam₁ lam₂ : ℝ) :
    rayleighChannelCov lam₁ lam₂ =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (lam₁ : ℂ) else (lam₂ : ℂ)) := by rfl

@[simp]
theorem rayleighChannelCov_apply_zero_zero (lam₁ lam₂ : ℝ) :
    rayleighChannelCov lam₁ lam₂ 0 0 = lam₁ := by
  simp [rayleighChannelCov]

@[simp]
theorem rayleighChannelCov_apply_one_one (lam₁ lam₂ : ℝ) :
    rayleighChannelCov lam₁ lam₂ 1 1 = lam₂ := by
  simp [rayleighChannelCov]

@[simp]
theorem rayleighChannelCov_apply_zero_one (lam₁ lam₂ : ℝ) :
    rayleighChannelCov lam₁ lam₂ 0 1 = 0 := by
  simp [rayleighChannelCov]

@[simp]
theorem rayleighChannelCov_apply_one_zero (lam₁ lam₂ : ℝ) :
    rayleighChannelCov lam₁ lam₂ 1 0 = 0 := by
  simp [rayleighChannelCov]

/-- The two-user channel covariance matrix is Hermitian positive semidefinite whenever both mean
channel power gains are nonnegative. -/
theorem rayleighChannelCov_posSemidef {lam₁ lam₂ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) :
    (rayleighChannelCov lam₁ lam₂).PosSemidef := by
  rw [rayleighChannelCov, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i
  · simpa using h₁
  · simpa using h₂

/-- Joint circularly symmetric complex Gaussian distribution of the two-user Rayleigh-fading
channel vector $(h_1, h_2) \in \mathbb{C}^2$ with mean $0$ and covariance
$\mathrm{diag}(\lambda_1, \lambda_2)$. -/
noncomputable def rayleighChannelLaw (lam₁ lam₂ : ℝ) : Measure (Fin 2 → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0 (rayleighChannelCov lam₁ lam₂)

theorem rayleighChannelLaw_def (lam₁ lam₂ : ℝ) :
    rayleighChannelLaw lam₁ lam₂ =
      TauCeti.Probability.properComplexGaussianMeasure 0 (rayleighChannelCov lam₁ lam₂) := by rfl

/-- The two-user Rayleigh channel law is a probability measure. -/
instance instIsProbabilityMeasureRayleighChannelLaw (lam₁ lam₂ : ℝ) :
    IsProbabilityMeasure (rayleighChannelLaw lam₁ lam₂) := by
  rw [rayleighChannelLaw_def]
  infer_instance

/-- Theorem alias for probability-measure structure of `rayleighChannelLaw`. -/
theorem isProbabilityMeasure_rayleighChannelLaw (lam₁ lam₂ : ℝ) :
    IsProbabilityMeasure (rayleighChannelLaw lam₁ lam₂) :=
  inferInstance

/-- Under the two-user Rayleigh channel law with $\lambda_1 > 0$ and $\lambda_2 \ge 0$, the
channel envelope $|h_1|$ follows a Rayleigh distribution (two-degree chi law with scale
$\sqrt{\lambda_1 / 2}$). -/
theorem hasLaw_norm_rayleighChannelLaw_zero {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 ≤ lam₂) :
    HasLaw (fun z : Fin 2 → ℂ ↦ ‖z 0‖)
      (TauCeti.Probability.chiMeasure 2 (Real.sqrt (lam₁ / 2)))
      (rayleighChannelLaw lam₁ lam₂) := by
  have hC := rayleighChannelCov_posSemidef h₁.le h₂
  have hmap := TauCeti.Probability.map_norm_sub_eval_properComplexGaussianMeasure
    (0 : Fin 2 → ℂ) hC 0 (by simpa using h₁)
  simp only [Pi.zero_apply, sub_zero, rayleighChannelCov_apply_zero_zero,
    Complex.ofReal_re] at hmap
  rw [ ← rayleighChannelLaw_def] at hmap
  exact ⟨(by fun_prop : Measurable (fun z : Fin 2 → ℂ ↦ ‖z 0‖)).aemeasurable, hmap⟩

/-- Under the two-user Rayleigh channel law with $\lambda_1 \ge 0$ and $\lambda_2 > 0$, the
channel envelope $|h_2|$ follows a Rayleigh distribution (two-degree chi law with scale
$\sqrt{\lambda_2 / 2}$). -/
theorem hasLaw_norm_rayleighChannelLaw_one {lam₁ lam₂ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 < lam₂) :
    HasLaw (fun z : Fin 2 → ℂ ↦ ‖z 1‖)
      (TauCeti.Probability.chiMeasure 2 (Real.sqrt (lam₂ / 2)))
      (rayleighChannelLaw lam₁ lam₂) := by
  have hC := rayleighChannelCov_posSemidef h₁ h₂.le
  have hmap := TauCeti.Probability.map_norm_sub_eval_properComplexGaussianMeasure
    (0 : Fin 2 → ℂ) hC 1 (by simpa using h₂)
  simp only [Pi.zero_apply, sub_zero, rayleighChannelCov_apply_one_one,
    Complex.ofReal_re] at hmap
  rw [← rayleighChannelLaw_def] at hmap
  exact ⟨(by fun_prop : Measurable (fun z : Fin 2 → ℂ ↦ ‖z 1‖)).aemeasurable, hmap⟩

/-- Under the two-user Rayleigh channel law with $\lambda_1 > 0$ and $\lambda_2 \ge 0$, the
channel power gain $|h_1|^2$ follows an exponential distribution with rate $\lambda_1^{-1}$
(mean $\lambda_1$). -/
theorem hasLaw_norm_sq_rayleighChannelLaw_zero {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 ≤ lam₂) :
    HasLaw (fun z : Fin 2 → ℂ ↦ ‖z 0‖ ^ 2)
      (ProbabilityTheory.expMeasure lam₁⁻¹) (rayleighChannelLaw lam₁ lam₂) := by
  have hC := rayleighChannelCov_posSemidef h₁.le h₂
  have hmap := TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin 2 → ℂ) hC 0
  simp only [Pi.zero_apply, sub_zero, rayleighChannelCov_apply_zero_zero,
    Complex.ofReal_re] at hmap
  rw [TauCeti.Probability.expMeasure_map_const_mul h₁, one_div, ← rayleighChannelLaw_def] at hmap
  exact ⟨(by fun_prop : Measurable (fun z : Fin 2 → ℂ ↦ ‖z 0‖ ^ 2)).aemeasurable, hmap⟩

/-- Under the two-user Rayleigh channel law with $\lambda_1 \ge 0$ and $\lambda_2 > 0$, the
channel power gain $|h_2|^2$ follows an exponential distribution with rate $\lambda_2^{-1}$
(mean $\lambda_2$). -/
theorem hasLaw_norm_sq_rayleighChannelLaw_one {lam₁ lam₂ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 < lam₂) :
    HasLaw (fun z : Fin 2 → ℂ ↦ ‖z 1‖ ^ 2)
      (ProbabilityTheory.expMeasure lam₂⁻¹) (rayleighChannelLaw lam₁ lam₂) := by
  have hC := rayleighChannelCov_posSemidef h₁ h₂.le
  have hmap := TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin 2 → ℂ) hC 1
  simp only [Pi.zero_apply, sub_zero, rayleighChannelCov_apply_one_one,
    Complex.ofReal_re] at hmap
  rw [TauCeti.Probability.expMeasure_map_const_mul h₂, one_div, ← rayleighChannelLaw_def] at hmap
  exact ⟨(by fun_prop : Measurable (fun z : Fin 2 → ℂ ↦ ‖z 1‖ ^ 2)).aemeasurable, hmap⟩

private noncomputable def coordSelectMatrix (i : Fin 2) : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.of (fun a k ↦ if a = 0 then (if k = Sum.inl i then 1 else 0)
    else (if k = Sum.inr i then 1 else 0))

private lemma coordSelectMatrix_mulVec_normSq (i : Fin 2) (z : Fin 2 → ℂ) :
    ((coordSelectMatrix i).toEuclideanLin (TauCeti.complexToRealEuclidean (Fin 2) z)) 0 ^ 2 +
      ((coordSelectMatrix i).toEuclideanLin (TauCeti.complexToRealEuclidean (Fin 2) z)) 1 ^ 2 =
      ‖z i‖ ^ 2 := by
  have h0 :
      ((coordSelectMatrix i).toEuclideanLin (TauCeti.complexToRealEuclidean (Fin 2) z)) 0 =
        (z i).re := by
    change ((coordSelectMatrix i) *ᵥ (TauCeti.complexToRealEuclidean (Fin 2) z).ofLp) 0 =
      (z i).re
    simp [coordSelectMatrix, Matrix.mulVec, dotProduct]
  have h1 :
      ((coordSelectMatrix i).toEuclideanLin (TauCeti.complexToRealEuclidean (Fin 2) z)) 1 =
        (z i).im := by
    change ((coordSelectMatrix i) *ᵥ (TauCeti.complexToRealEuclidean (Fin 2) z).ofLp) 1 =
      (z i).im
    simp [coordSelectMatrix, Matrix.mulVec, dotProduct]
  rw [h0, h1, Complex.sq_norm, Complex.normSq_apply, sq, sq]

/-- Under the two-user Rayleigh channel law with nonnegative mean gains $\lambda_1, \lambda_2$,
the channel power gains $|h_1|^2$ and $|h_2|^2$ are independent random variables. -/
theorem indepFun_norm_sq_rayleighChannelLaw {lam₁ lam₂ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) :
    ProbabilityTheory.IndepFun
      (fun z : Fin 2 → ℂ ↦ ‖z 0‖ ^ 2)
      (fun z : Fin 2 → ℂ ↦ ‖z 1‖ ^ 2)
      (rayleighChannelLaw lam₁ lam₂) := by
  have hC := rayleighChannelCov_posSemidef h₁ h₂
  have hS := (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff
    (rayleighChannelCov lam₁ lam₂)).2 hC
  have hZ : HasLaw id
      (TauCeti.Probability.properComplexGaussianMeasure 0 (rayleighChannelCov lam₁ lam₂))
      (rayleighChannelLaw lam₁ lam₂) :=
    ⟨aemeasurable_id, by rw [Measure.map_id, rayleighChannelLaw_def]⟩
  have hX := hZ.complexToRealEuclidean_properComplexGaussianMeasure
  have hcross : coordSelectMatrix 0 *
      TauCeti.Probability.complexGaussianRealCovariance (rayleighChannelCov lam₁ lam₂) *
      (coordSelectMatrix 1)ᵀ = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [coordSelectMatrix, Matrix.mul_apply, rayleighChannelCov]
  have hind := (TauCeti.Probability.indepFun_matrix_of_hasLaw_multivariateGaussian_iff
    hS hX (coordSelectMatrix 0) (coordSelectMatrix 1)).2 hcross
  let sqNorm : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ v 0 ^ 2 + v 1 ^ 2
  have hindSq := hind.comp (by fun_prop : Measurable sqNorm) (by fun_prop : Measurable sqNorm)
  have hfun0 : (fun z : Fin 2 → ℂ ↦ ‖z 0‖ ^ 2) =
      sqNorm ∘ fun z ↦ (coordSelectMatrix 0).toEuclideanLin
        (TauCeti.complexToRealEuclidean (Fin 2) z) := by
    funext z
    exact (coordSelectMatrix_mulVec_normSq 0 z).symm
  have hfun1 : (fun z : Fin 2 → ℂ ↦ ‖z 1‖ ^ 2) =
      sqNorm ∘ fun z ↦ (coordSelectMatrix 1).toEuclideanLin
        (TauCeti.complexToRealEuclidean (Fin 2) z) := by
    funext z
    exact (coordSelectMatrix_mulVec_normSq 1 z).symm
  rw [hfun0, hfun1]
  exact hindSq

/-- Joint product exponential law of the channel power gain pair $(|h_1|^2, |h_2|^2)$ under
`rayleighChannelLaw lam₁ lam₂` for $\lambda_1, \lambda_2 > 0$. -/
theorem hasLaw_prod_norm_sq_rayleighChannelLaw {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    HasLaw (fun z : Fin 2 → ℂ ↦ (‖z 0‖ ^ 2, ‖z 1‖ ^ 2))
      ((ProbabilityTheory.expMeasure lam₁⁻¹).prod (ProbabilityTheory.expMeasure lam₂⁻¹))
      (rayleighChannelLaw lam₁ lam₂) :=
  (ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod
    (hasLaw_norm_sq_rayleighChannelLaw_zero h₁ h₂.le)
    (hasLaw_norm_sq_rayleighChannelLaw_one h₁.le h₂)).mp
    (indepFun_norm_sq_rayleighChannelLaw h₁.le h₂.le)

end SystemModel

section DecodingOrdersAndRates

/-- Decoding order matrix $\mathbf{D}_o$ for a two-user untrusted NOMA system, where entry
`toMatrix k m` specifies the user index decoded by user $U_m$ at SIC stage $k$, with distinct
decoded users across the two stages of each column. -/
@[ext]
structure DecodingOrder where
  /-- Underlying $2 \times 2$ matrix of decoded user indices in `Fin 2`. -/
  toMatrix : Matrix (Fin 2) (Fin 2) (Fin 2)
  /-- Each user decodes two distinct users across the two SIC stages. -/
  col_ne : ∀ m : Fin 2, toMatrix 0 m ≠ toMatrix 1 m

/-- Decidable equality for two-user decoding orders via underlying $2 \times 2$ matrices. -/
instance instDecidableEqDecodingOrder : DecidableEq DecodingOrder :=
  fun D₁ D₂ ↦ decidable_of_iff (D₁.toMatrix = D₂.toMatrix) DecodingOrder.ext_iff.symm

/-- Equivalence between two-user decoding orders and pairs of column permutations
$\mathrm{Sym}(2) \times \mathrm{Sym}(2)$. -/
def decodingOrderEquivPermProd :
    DecodingOrder ≃ Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) :=
  let mkPerm (a b : Fin 2) (hab : a ≠ b) : Equiv.Perm (Fin 2) :=
    { toFun := fun k ↦ if k = 0 then a else b
      invFun := fun x ↦ if x = a then 0 else 1
      left_inv := fun k ↦ by fin_cases k <;> simp [hab.symm]
      right_inv := fun x ↦ by fin_cases x <;> fin_cases a <;> fin_cases b <;> simp_all }
  { toFun := fun D ↦
      (mkPerm (D.toMatrix 0 0) (D.toMatrix 1 0) (D.col_ne 0),
       mkPerm (D.toMatrix 0 1) (D.toMatrix 1 1) (D.col_ne 1))
    invFun := fun σ ↦
      { toMatrix := Matrix.of (fun k m ↦ if m = 0 then σ.1 k else σ.2 k)
        col_ne := fun m ↦ by
          fin_cases m
          · exact σ.1.injective.ne (by decide)
          · exact σ.2.injective.ne (by decide) }
    left_inv := fun D ↦ by
      ext k m
      fin_cases k <;> fin_cases m <;> rfl
    right_inv := fun σ ↦ by
      ext k <;> fin_cases k <;> rfl }

@[simp]
theorem decodingOrderEquivPermProd_apply_fst (D : DecodingOrder) (k : Fin 2) :
    (decodingOrderEquivPermProd D).1 k = D.toMatrix k 0 := by
  fin_cases k <;> simp [decodingOrderEquivPermProd]

@[simp]
theorem decodingOrderEquivPermProd_apply_snd (D : DecodingOrder) (k : Fin 2) :
    (decodingOrderEquivPermProd D).2 k = D.toMatrix k 1 := by
  fin_cases k <;> simp [decodingOrderEquivPermProd]

@[simp]
theorem decodingOrderEquivPermProd_symm_apply (σ : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2))
    (k m : Fin 2) :
    (decodingOrderEquivPermProd.symm σ).toMatrix k m =
      if m = 0 then σ.1 k else σ.2 k := by rfl

/-- Finite type instance for two-user decoding orders. -/
instance instFintypeDecodingOrder : Fintype DecodingOrder :=
  Fintype.ofEquiv (Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2))
    decodingOrderEquivPermProd.symm

/-- There are $2! \times 2! = 4$ possible decoding orders in a two-user untrusted NOMA system. -/
theorem card_decodingOrder : Fintype.card DecodingOrder = 4 := by
  rw [Fintype.card_congr decodingOrderEquivPermProd, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_fin]
  decide

/-- Decoding order $\mathbf{D}_1 = [2, 2; 1, 1]$: both users decode $U_2$ first and $U_1$
second. -/
def decodingOrderOne : DecodingOrder where
  toMatrix := Matrix.of (fun k _ : Fin 2 ↦ if k = 0 then 1 else 0)
  col_ne m := by fin_cases m <;> decide

@[simp]
theorem decodingOrderOne_toMatrix (k m : Fin 2) :
    decodingOrderOne.toMatrix k m = if k = 0 then 1 else 0 := by rfl

/-- Decoding order $\mathbf{D}_2 = [2, 1; 1, 2]$: each user first decodes the counterpart's
signal and then decodes its own signal. -/
def decodingOrderTwo : DecodingOrder where
  toMatrix := Matrix.of (fun k m : Fin 2 ↦ if k = m then 1 else 0)
  col_ne m := by fin_cases m <;> decide

@[simp]
theorem decodingOrderTwo_toMatrix (k m : Fin 2) :
    decodingOrderTwo.toMatrix k m = if k = m then 1 else 0 := by rfl

/-- Decoding order $\mathbf{D}_3 = [1, 2; 2, 1]$: each user first decodes its own signal and
then decodes the counterpart's signal. -/
def decodingOrderThree : DecodingOrder where
  toMatrix := Matrix.of (fun k m : Fin 2 ↦ if k = m then 0 else 1)
  col_ne m := by fin_cases m <;> decide

@[simp]
theorem decodingOrderThree_toMatrix (k m : Fin 2) :
    decodingOrderThree.toMatrix k m = if k = m then 0 else 1 := by rfl

/-- Decoding order $\mathbf{D}_4 = [1, 1; 2, 2]$: both users decode $U_1$ first and $U_2$
second. -/
def decodingOrderFour : DecodingOrder where
  toMatrix := Matrix.of (fun k _ : Fin 2 ↦ if k = 0 then 0 else 1)
  col_ne m := by fin_cases m <;> decide

@[simp]
theorem decodingOrderFour_toMatrix (k m : Fin 2) :
    decodingOrderFour.toMatrix k m = if k = 0 then 0 else 1 := by rfl

/-- Every decoding order in a two-user untrusted NOMA system equals one of the four canonical
orders $\mathbf{D}_1, \mathbf{D}_2, \mathbf{D}_3, \mathbf{D}_4$. -/
theorem decodingOrder_eq_four_cases (D : DecodingOrder) :
    D = decodingOrderOne ∨ D = decodingOrderTwo ∨
      D = decodingOrderThree ∨ D = decodingOrderFour := by
  have h0 := D.col_ne 0
  have h1 := D.col_ne 1
  obtain ⟨a, ha⟩ : ∃ a : Fin 2, D.toMatrix 0 0 = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin 2, D.toMatrix 1 0 = b := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin 2, D.toMatrix 0 1 = c := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin 2, D.toMatrix 1 1 = d := ⟨_, rfl⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
  all_goals
    try (exfalso; exact h0 (ha.trans hb.symm))
    try (exfalso; exact h1 (hc.trans hd.symm))
  · right; right; right; ext k m
    fin_cases k <;> fin_cases m <;> simp [ha, hb, hc, hd]
  · right; right; left; ext k m
    fin_cases k <;> fin_cases m <;> simp [ha, hb, hc, hd]
  · right; left; ext k m
    fin_cases k <;> fin_cases m <;> simp [ha, hb, hc, hd]
  · left; ext k m
    fin_cases k <;> fin_cases m <;> simp [ha, hb, hc, hd]

/-- Achievable Shannon capacity rate $R_{nm} = \log_2(1 + \gamma_{nm})$ at SINR $\gamma_{nm}$. -/
noncomputable def achievableRate (γ : ℝ) : ℝ := Real.logb 2 (1 + γ)

theorem achievableRate_def (γ : ℝ) : achievableRate γ = Real.logb 2 (1 + γ) := by rfl

@[simp]
theorem achievableRate_zero : achievableRate 0 = 0 := by
  simp [achievableRate]

/-- The achievable rate is nonnegative for nonnegative SINR. -/
theorem achievableRate_nonneg {γ : ℝ} (hγ : 0 ≤ γ) : 0 ≤ achievableRate γ := by
  exact Real.logb_nonneg (by norm_num) (by linarith)

/-- The achievable rate is strictly positive for strictly positive SINR. -/
theorem achievableRate_pos {γ : ℝ} (hγ : 0 < γ) : 0 < achievableRate γ := by
  exact Real.logb_pos (by norm_num) (by linarith)

/-- Monotonicity equivalence of the achievable rate on $(-1, \infty)$. -/
theorem achievableRate_le_iff {γ₁ γ₂ : ℝ} (h₁ : -1 < γ₁) (h₂ : -1 < γ₂) :
    achievableRate γ₁ ≤ achievableRate γ₂ ↔ γ₁ ≤ γ₂ := by
  rw [achievableRate_def, achievableRate_def,
    Real.logb_le_logb (by norm_num) (by linarith) (by linarith)]
  exact add_le_add_iff_left 1

/-- Strict monotonicity equivalence of the achievable rate on $(-1, \infty)$. -/
theorem achievableRate_lt_iff {γ₁ γ₂ : ℝ} (h₁ : -1 < γ₁) (h₂ : -1 < γ₂) :
    achievableRate γ₁ < achievableRate γ₂ ↔ γ₁ < γ₂ := by
  rw [← not_le, achievableRate_le_iff h₂ h₁, not_le]

/-- The achievable rate is strictly increasing on $(-1, \infty)$. -/
theorem achievableRate_strictMono {γ₁ γ₂ : ℝ} (h₁ : -1 < γ₁) (h : γ₁ < γ₂) :
    achievableRate γ₁ < achievableRate γ₂ :=
  (achievableRate_lt_iff h₁ (by linarith)).2 h

/-- The achievable rate is monotone nondecreasing on $(-1, \infty)$. -/
theorem achievableRate_mono {γ₁ γ₂ : ℝ} (h₁ : -1 < γ₁) (h : γ₁ ≤ γ₂) :
    achievableRate γ₁ ≤ achievableRate γ₂ :=
  (achievableRate_le_iff h₁ (by linarith)).2 h

/-- Borel measurability of the Shannon achievable rate function. -/
@[fun_prop]
theorem measurable_achievableRate : Measurable achievableRate := by
  have h : achievableRate = fun γ ↦ Real.log (1 + γ) / Real.log 2 := rfl
  rw [h]
  fun_prop

/-- Achievable physical-layer secrecy rate $R_{sn} = R_{nn} - R_{nm}$ at user $U_n$ against
untrusted counterpart $U_m$ ($n \neq m$), given legitimate SINR $\gamma_{nn}$ and counterpart
decoding SINR $\gamma_{nm}$. -/
noncomputable def secrecyRate (γ_nn γ_nm : ℝ) : ℝ :=
  achievableRate γ_nn - achievableRate γ_nm

theorem secrecyRate_def (γ_nn γ_nm : ℝ) :
    secrecyRate γ_nn γ_nm = achievableRate γ_nn - achievableRate γ_nm := by rfl

/-- Positive secrecy rate $R_{sn} > 0$ holds if and only if $R_{nn} > R_{nm}$. -/
theorem secrecyRate_pos_iff_achievableRate_lt {γ_nn γ_nm : ℝ} :
    0 < secrecyRate γ_nn γ_nm ↔ achievableRate γ_nm < achievableRate γ_nn := by
  exact sub_pos

/-- The achievable secrecy rate $R_{sn}$ is strictly positive if and only if the legitimate SINR
$\gamma_{nn}$ strictly exceeds the counterpart's decoding SINR $\gamma_{nm}$. -/
theorem secrecyRate_pos_iff {γ_nn γ_nm : ℝ} (h_nm : -1 < γ_nm) (h_nn : -1 < γ_nn) :
    0 < secrecyRate γ_nn γ_nm ↔ γ_nm < γ_nn := by
  rw [secrecyRate_def, sub_pos, achievableRate_lt_iff h_nm h_nn]

/-- Logarithmic ratio form of the achievable secrecy rate,
$R_{sn} = \log_2\!\left(\frac{1 + \gamma_{nn}}{1 + \gamma_{nm}}\right)$, for
$\gamma_{nm}, \gamma_{nn} > -1$. -/
theorem secrecyRate_eq_logb_ratio {γ_nn γ_nm : ℝ} (h_nm : -1 < γ_nm) (h_nn : -1 < γ_nn) :
    secrecyRate γ_nn γ_nm = Real.logb 2 ((1 + γ_nn) / (1 + γ_nm)) := by
  rw [secrecyRate_def, achievableRate_def, achievableRate_def, Real.logb, Real.logb,
    ← sub_div, ← Real.log_div (by linarith) (by linarith), Real.logb]

/-- The secrecy outage inequality $R_{sn} < R_{\mathrm{th}}$ is equivalent to the SINR ratio
condition $\frac{1 + \gamma_{nn}}{1 + \gamma_{nm}} < 2^{R_{\mathrm{th}}}$. -/
theorem secrecyRate_lt_iff_ratio_lt {γ_nn γ_nm R_th : ℝ}
    (h_nm : -1 < γ_nm) (h_nn : -1 < γ_nn) :
    secrecyRate γ_nn γ_nm < R_th ↔ (1 + γ_nn) / (1 + γ_nm) < 2 ^ R_th := by
  rw [secrecyRate_eq_logb_ratio h_nm h_nn]
  exact Real.logb_lt_iff_lt_rpow (by norm_num) (div_pos (by linarith) (by linarith))

/-- Borel measurability of the physical-layer secrecy rate function. -/
@[fun_prop]
theorem measurable_secrecyRate : Measurable fun p : ℝ × ℝ ↦ secrecyRate p.1 p.2 := by
  have h : (fun p : ℝ × ℝ ↦ secrecyRate p.1 p.2) =
      fun p : ℝ × ℝ ↦ achievableRate p.1 - achievableRate p.2 := rfl
  rw [h]
  fun_prop

end DecodingOrdersAndRates

end Papers.arxiv_2308_08804

end
