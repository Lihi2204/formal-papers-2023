module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Yumeng Zhang, Bruno Clerckx,
   "Channel Estimation for Beyond Diagonal Reconfigurable Intelligent Surfaces with
   Group-Connected Architectures", arXiv:2307.06129 (v1), https://arxiv.org/abs/2307.06129v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06129.SystemModel
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Least-Squares Channel Estimation and MSE Derivation

Formalization of Section III-A (LS Based Channel Estimation, equations `(3)`–`(6)`) of
`arXiv:2307.06129v1`.

## Main declarations

- `uplinkReceivedSlot`, `uplinkReceivedSlot_eq_sum_cascaded`, `uplinkReceivedSlot_eq_cascaded`,
  `uplinkReceivedMatrix`, `uplinkReceivedMatrix_col_eq_of_pilots`,
  `uplinkReceivedMatrix_col_eq`: per-slot and matrix uplink pilot reception model `(3)`.
- `scaleTrainingCols`, `scaleTrainingCols_mul_conjTranspose_of_norm_eq_one`,
  `rank_scaleTrainingCols_of_norm_eq_one`, `isGroupUnitaryCols_scaleTrainingCols_iff`,
  `assembleTrainingPattern_eq_scaleTrainingCols`: invariance of the Gram matrix, rank, and
  group-unitary constraint under unit-modulus pilot symbols `|x_t| = 1`, justifying `x_t = 1`
  without loss of optimality.
- `isUnit_mul_conjTranspose_iff_rank`, `le_cols_of_fullRowRank`,
  `pinv_eq_conjTranspose_mul_inv_of_fullRowRank`, `mul_pinv_eq_one_of_fullRowRank`: full row
  rank characterization, pilot overhead lower bound `T ≥ G * Mbar^2`, and closed-form
  Moore–Penrose pseudoinverse `\widehat{\mathbf{\Phi}}^\dagger =
  \widehat{\mathbf{\Phi}}^H (\widehat{\mathbf{\Phi}}\widehat{\mathbf{\Phi}}^H)^{-1}`.
- `lsChannelEstimate`, `lsChannelEstimate_eq_pinv`, `lsChannelEstimate_sub_eq_noise`:
  least-squares cascaded channel estimator `(4)` and its estimation error decomposition.
- `slotNoiseMeasure`, `uplinkNoiseMeasure`, `integrable_noise_entry_mul_conj`,
  `integral_noise_entry_mul_conj`, `isHermitian_inv_mul_conjTranspose`,
  `im_trace_inv_mul_conjTranspose_eq_zero`, `integrable_lsEstimationErrorSq`,
  `expected_lsEstimationErrorSq`: proper complex Gaussian noise model
  `\mathbf{n}_t \sim \mathcal{CN}(\mathbf{0}, \widehat{\sigma}^2 \mathbf{I}_N)` and exact
  MSE derivation `(5)`.
- `IsTrainingFeasible`, `lsMSE`, `expected_lsEstimationErrorSq_eq_lsMSE`: feasibility predicate
  and objective function of the BD-RIS training design optimization problem `(6)`.

## Source correspondence

- `V5.tex`, Section III-A (`V5.tex:171-212`,
  equations `(3)`–`(6)`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_06129

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder Matrix.Norms.Frobenius

/-! ### Uplink Pilot Reception Signal Model (3) -/

section SignalModel

/-- Received uplink pilot vector `\mathbf{y}_t \in \mathbb{C}^N` at time slot `t` in `(3)`:
`\mathbf{y}_t = \sqrt{P_\mathrm{u}} x_t \mathbf{G} \mathbf{\Phi}_t \mathbf{h} + \mathbf{n}_t`. -/
def uplinkReceivedSlot {N G Mbar : ℕ} (P_u : ℝ)
    (Gmat : Matrix (Fin N) (Fin (G * Mbar)) ℂ)
    (Φ_t : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ)
    (h : Fin (G * Mbar) → ℂ) (x_t : ℂ) (n_t : Fin N → ℂ) : Fin N → ℂ :=
  ((Real.sqrt P_u : ℂ) * x_t) • uplinkChannel Gmat Φ_t h + n_t

theorem uplinkReceivedSlot_def {N G Mbar : ℕ} (P_u : ℝ)
    (Gmat : Matrix (Fin N) (Fin (G * Mbar)) ℂ)
    (Φ_t : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ)
    (h : Fin (G * Mbar) → ℂ) (x_t : ℂ) (n_t : Fin N → ℂ) :
    uplinkReceivedSlot P_u Gmat Φ_t h x_t n_t =
      ((Real.sqrt P_u : ℂ) * x_t) • uplinkChannel Gmat Φ_t h + n_t := by
  rfl

@[simp]
theorem uplinkReceivedSlot_apply {N G Mbar : ℕ} (P_u : ℝ)
    (Gmat : Matrix (Fin N) (Fin (G * Mbar)) ℂ)
    (Φ_t : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ)
    (h : Fin (G * Mbar) → ℂ) (x_t : ℂ) (n_t : Fin N → ℂ) (i : Fin N) :
    uplinkReceivedSlot P_u Gmat Φ_t h x_t n_t i =
      (Real.sqrt P_u : ℂ) * x_t * uplinkChannel Gmat Φ_t h i + n_t i := by
  rfl

/-- Group-sum form of `(3)`: `\mathbf{y}_t = \sqrt{P_\mathrm{u}} \sum_{g \in \mathcal{G}}
\mathbf{Q}_g \mathsf{vec}(\mathbf{\Phi}_{t,g}) x_t + \mathbf{n}_t`. -/
theorem uplinkReceivedSlot_eq_sum_cascaded {N G Mbar : ℕ} (P_u : ℝ)
    (Gmat : Matrix (Fin N) (Fin (G * Mbar)) ℂ)
    (Φ_t : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ)
    (h : Fin (G * Mbar) → ℂ) (x_t : ℂ) (n_t : Fin N → ℂ) :
    uplinkReceivedSlot P_u Gmat Φ_t h x_t n_t =
      (Real.sqrt P_u : ℂ) •
        ∑ g : Fin G,
          cascadedChannelBlock (bsRisChannelBlock Gmat g) (userRisChannelBlock h g) *ᵥ
            (x_t • vecFin (Φ_t g)) +
        n_t := by
  rw [uplinkReceivedSlot_def, uplinkChannel_eq_sum_cascaded, mul_smul, Finset.smul_sum]
  congr 2
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  exact (Matrix.mulVec_smul _ x_t _).symm

/-- Cascaded form of `(3)`:
`\mathbf{y}_t = \sqrt{P_\mathrm{u}} \mathbf{Q} \widehat{\bm{\phi}}_t + \mathbf{n}_t`
with `\widehat{\bm{\phi}}_t = x_t \widehat{\bm{\phi}}(\mathbf{\Phi}_t)`. -/
theorem uplinkReceivedSlot_eq_cascaded {N G Mbar : ℕ} (P_u : ℝ)
    (Gmat : Matrix (Fin N) (Fin (G * Mbar)) ℂ)
    (Φ_t : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ)
    (h : Fin (G * Mbar) → ℂ) (x_t : ℂ) (n_t : Fin N → ℂ) :
    uplinkReceivedSlot P_u Gmat Φ_t h x_t n_t =
      (Real.sqrt P_u : ℂ) • (cascadedChannel Gmat h *ᵥ (x_t • stackedRisVector Φ_t)) +
        n_t := by
  rw [uplinkReceivedSlot_def, uplinkChannel_eq_cascadedChannel_mulVec, mul_smul,
    Matrix.mulVec_smul]

/-- Stacked uplink received pilot matrix `\mathbf{Y} = [\mathbf{y}_1, \dots, \mathbf{y}_T]
= \sqrt{P_\mathrm{u}} \mathbf{Q} \widehat{\mathbf{\Phi}} + \mathbf{N}` of size `N × T`. -/
def uplinkReceivedMatrix {N K T : ℕ} (P_u : ℝ)
    (Q : Matrix (Fin N) (Fin K) ℂ) (Φhat : Matrix (Fin K) (Fin T) ℂ)
    (noiseCols : Fin T → Fin N → ℂ) : Matrix (Fin N) (Fin T) ℂ :=
  (Real.sqrt P_u : ℂ) • (Q * Φhat) + Matrix.of fun i t ↦ noiseCols t i

theorem uplinkReceivedMatrix_def {N K T : ℕ} (P_u : ℝ)
    (Q : Matrix (Fin N) (Fin K) ℂ) (Φhat : Matrix (Fin K) (Fin T) ℂ)
    (noiseCols : Fin T → Fin N → ℂ) :
    uplinkReceivedMatrix P_u Q Φhat noiseCols =
      (Real.sqrt P_u : ℂ) • (Q * Φhat) + Matrix.of fun i t ↦ noiseCols t i := by
  rfl

@[simp]
theorem uplinkReceivedMatrix_apply {N K T : ℕ} (P_u : ℝ)
    (Q : Matrix (Fin N) (Fin K) ℂ) (Φhat : Matrix (Fin K) (Fin T) ℂ)
    (noiseCols : Fin T → Fin N → ℂ) (i : Fin N) (t : Fin T) :
    uplinkReceivedMatrix P_u Q Φhat noiseCols i t =
      (Real.sqrt P_u : ℂ) * (Q * Φhat) i t + noiseCols t i := by
  rfl

/-- Column `t` of `uplinkReceivedMatrix` for an arbitrary pilot sequence `x` equals the
per-slot received vector `uplinkReceivedSlot`. -/
theorem uplinkReceivedMatrix_col_eq_of_pilots {N G Mbar T : ℕ} (P_u : ℝ)
    (Gmat : Matrix (Fin N) (Fin (G * Mbar)) ℂ)
    (Φseq : Fin T → Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ)
    (h : Fin (G * Mbar) → ℂ) (x : Fin T → ℂ) (noiseCols : Fin T → Fin N → ℂ) (t : Fin T) :
    (uplinkReceivedMatrix P_u (cascadedChannel Gmat h)
        (assembleTrainingPattern Φseq x) noiseCols).col t =
      uplinkReceivedSlot P_u Gmat (Φseq t) h (x t) (noiseCols t) := by
  ext i
  rw [Matrix.col_apply, uplinkReceivedMatrix_apply, uplinkReceivedSlot_eq_cascaded]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, assembleTrainingPattern_apply]

/-- Column `t` of `uplinkReceivedMatrix` under `x_t = 1` matches `uplinkReceivedSlot` with unit
pilot symbol. -/
theorem uplinkReceivedMatrix_col_eq {N G Mbar T : ℕ} (P_u : ℝ)
    (Gmat : Matrix (Fin N) (Fin (G * Mbar)) ℂ)
    (Φseq : Fin T → Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ)
    (h : Fin (G * Mbar) → ℂ) (noiseCols : Fin T → Fin N → ℂ) (t : Fin T) :
    (uplinkReceivedMatrix P_u (cascadedChannel Gmat h)
        (assembleTrainingPattern Φseq (fun _ ↦ 1)) noiseCols).col t =
      uplinkReceivedSlot P_u Gmat (Φseq t) h 1 (noiseCols t) :=
  uplinkReceivedMatrix_col_eq_of_pilots P_u Gmat Φseq h (fun _ ↦ 1) noiseCols t

end SignalModel

/-! ### Unit-Modulus Pilot Invariance (V5.tex:183) -/

section PilotInvariance

/-- Right-scaling the columns of a training matrix `\widehat{\mathbf{\Phi}}` by pilot symbols
`x : Fin T → ℂ`: `\widehat{\mathbf{\Phi}} \mathrm{diag}(x)`. -/
def scaleTrainingCols {K T : ℕ} (Φhat : Matrix (Fin K) (Fin T) ℂ) (x : Fin T → ℂ) :
    Matrix (Fin K) (Fin T) ℂ :=
  Φhat * Matrix.diagonal x

theorem scaleTrainingCols_def {K T : ℕ} (Φhat : Matrix (Fin K) (Fin T) ℂ) (x : Fin T → ℂ) :
    scaleTrainingCols Φhat x = Φhat * Matrix.diagonal x := by
  rfl

@[simp]
theorem scaleTrainingCols_apply {K T : ℕ} (Φhat : Matrix (Fin K) (Fin T) ℂ) (x : Fin T → ℂ)
    (k : Fin K) (t : Fin T) :
    scaleTrainingCols Φhat x k t = Φhat k t * x t := by
  rw [scaleTrainingCols_def, Matrix.mul_diagonal]

private lemma diagonal_mul_conjTranspose_of_norm_eq_one {T : ℕ} {x : Fin T → ℂ}
    (hx : ∀ t, ‖x t‖ = 1) :
    Matrix.diagonal x * (Matrix.diagonal x)ᴴ = 1 := by
  ext t s
  by_cases hts : t = s
  · subst hts
    simp [Matrix.mul_apply, Matrix.diagonal_apply, RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hx t]
  · simp [Matrix.mul_apply, Matrix.diagonal_apply, hts]

/-- Scaling columns by unit-modulus pilot symbols `|x_t| = 1` leaves
`\widehat{\mathbf{\Phi}}\widehat{\mathbf{\Phi}}^H` invariant. -/
theorem scaleTrainingCols_mul_conjTranspose_of_norm_eq_one {K T : ℕ}
    (Φhat : Matrix (Fin K) (Fin T) ℂ) {x : Fin T → ℂ} (hx : ∀ t, ‖x t‖ = 1) :
    scaleTrainingCols Φhat x * (scaleTrainingCols Φhat x)ᴴ = Φhat * Φhatᴴ := by
  rw [scaleTrainingCols_def, Matrix.conjTranspose_mul, Matrix.mul_assoc Φhat,
    ← Matrix.mul_assoc (Matrix.diagonal x), diagonal_mul_conjTranspose_of_norm_eq_one hx,
    Matrix.one_mul]

/-- Scaling columns by unit-modulus pilot symbols preserves matrix rank. -/
theorem rank_scaleTrainingCols_of_norm_eq_one {K T : ℕ}
    (Φhat : Matrix (Fin K) (Fin T) ℂ) {x : Fin T → ℂ} (hx : ∀ t, ‖x t‖ = 1) :
    (scaleTrainingCols Φhat x).rank = Φhat.rank := by
  have hL : (scaleTrainingCols Φhat x).rank ≤ Φhat.rank := by
    rw [scaleTrainingCols_def]
    exact Matrix.rank_mul_le_left Φhat (Matrix.diagonal x)
  have hR : Φhat.rank ≤ (scaleTrainingCols Φhat x).rank := by
    have hmul : scaleTrainingCols Φhat x * (Matrix.diagonal x)ᴴ = Φhat := by
      rw [scaleTrainingCols_def, Matrix.mul_assoc, diagonal_mul_conjTranspose_of_norm_eq_one hx,
        Matrix.mul_one]
    simpa only [hmul] using
      Matrix.rank_mul_le_left (scaleTrainingCols Φhat x) (Matrix.diagonal x)ᴴ
  exact le_antisymm hL hR

@[simp]
theorem extractTimeGroupBlock_scaleTrainingCols {G Mbar T : ℕ}
    (Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ) (x : Fin T → ℂ)
    (t : Fin T) (g : Fin G) :
    extractTimeGroupBlock (scaleTrainingCols Φhat x) t g =
      x t • extractTimeGroupBlock Φhat t g := by
  ext i j
  simp [mul_comm]

/-- Unit-modulus column scaling preserves the group-connected unitary constraint `(6b)`. -/
theorem isGroupUnitaryCols_scaleTrainingCols_iff {G Mbar T : ℕ}
    (Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ) {x : Fin T → ℂ}
    (hx : ∀ t, ‖x t‖ = 1) :
    IsGroupUnitaryCols (scaleTrainingCols Φhat x) ↔ IsGroupUnitaryCols Φhat := by
  simp only [isGroupUnitaryCols_iff, extractTimeGroupBlock_scaleTrainingCols,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  refine forall₂_congr fun t _ ↦ ?_
  have hunit : x t * star (x t) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hx t, one_pow,
      Complex.ofReal_one]
  rw [hunit, one_smul]

/-- Assembling a training pattern with pilot sequence `x` factors as column-scaling the
all-ones pilot pattern `x_t = 1` by `x`. -/
theorem assembleTrainingPattern_eq_scaleTrainingCols {G Mbar T : ℕ}
    (Φseq : Fin T → Fin G → Matrix (Fin Mbar) (Fin Mbar) ℂ) (x : Fin T → ℂ) :
    assembleTrainingPattern Φseq x =
      scaleTrainingCols (assembleTrainingPattern Φseq 1) x := by
  ext gp t
  simp [mul_comm]

end PilotInvariance

/-! ### Full Row Rank and Moore–Penrose Pseudoinverse (V5.tex:192-194) -/

section Pseudoinverse

/-- `\widehat{\mathbf{\Phi}}\widehat{\mathbf{\Phi}}^H` is invertible if and only if
`\widehat{\mathbf{\Phi}}` has full row rank `G \bar{M}^2`. -/
theorem isUnit_mul_conjTranspose_iff_rank {G Mbar T : ℕ}
    (Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ) :
    IsUnit (Φhat * Φhatᴴ) ↔ Φhat.rank = G * (Mbar * Mbar) := by
  simpa only [Fintype.card_fin] using Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card Φhat

/-- Full row rank `\mathsf{rank}(\widehat{\mathbf{\Phi}}) = G \bar{M}^2` requires at least
`T \ge G \bar{M}^2` pilot time slots (`V5.tex:194`). -/
theorem le_cols_of_fullRowRank {G Mbar T : ℕ}
    {Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ}
    (hrank : Φhat.rank = G * (Mbar * Mbar)) :
    G * (Mbar * Mbar) ≤ T := by
  calc
    G * (Mbar * Mbar) = Φhat.rank := hrank.symm
    _ ≤ Fintype.card (Fin T) := Matrix.rank_le_card_width Φhat
    _ = T := Fintype.card_fin T

private lemma mul_conjTranspose_mul_inv_eq_one_of_fullRowRank {G Mbar T : ℕ}
    {Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ}
    (hrank : Φhat.rank = G * (Mbar * Mbar)) :
    (Φhat * Φhatᴴ) * (Φhat * Φhatᴴ)⁻¹ = 1 := by
  have hu : IsUnit (Φhat * Φhatᴴ) := (isUnit_mul_conjTranspose_iff_rank Φhat).mpr hrank
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)

/-- Under full row rank `\mathsf{rank}(\widehat{\mathbf{\Phi}}) = G \bar{M}^2`, the
Moore–Penrose pseudoinverse admits the right-inverse formula
`\widehat{\mathbf{\Phi}}^\dagger = \widehat{\mathbf{\Phi}}^H
(\widehat{\mathbf{\Phi}}\widehat{\mathbf{\Phi}}^H)^{-1}`. -/
theorem pinv_eq_conjTranspose_mul_inv_of_fullRowRank {G Mbar T : ℕ}
    {Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ}
    (hrank : Φhat.rank = G * (Mbar * Mbar)) :
    Φhat.pinv = Φhatᴴ * (Φhat * Φhatᴴ)⁻¹ := by
  refine Matrix.pinv_eq_of_vecMul_injective ?_
  exact (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective Φhat).mp
    ((isUnit_mul_conjTranspose_iff_rank Φhat).mpr hrank)

/-- Under full row rank `\mathsf{rank}(\widehat{\mathbf{\Phi}}) = G \bar{M}^2`,
`\widehat{\mathbf{\Phi}} \widehat{\mathbf{\Phi}}^\dagger = \mathbf{I}_{G \bar{M}^2}`. -/
theorem mul_pinv_eq_one_of_fullRowRank {G Mbar T : ℕ}
    {Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ}
    (hrank : Φhat.rank = G * (Mbar * Mbar)) :
    Φhat * Φhat.pinv = 1 := by
  rw [pinv_eq_conjTranspose_mul_inv_of_fullRowRank hrank, ← Matrix.mul_assoc]
  exact mul_conjTranspose_mul_inv_eq_one_of_fullRowRank hrank

end Pseudoinverse

/-! ### Least-Squares Cascaded Channel Estimator (4) -/

section LeastSquaresEstimator

/-- Least-squares estimator `(4)` of the cascaded channel `\mathbf{Q}`:
`\widehat{\mathbf{Q}} = (\sqrt{P_\mathrm{u}})^{-1} \mathbf{Y} \widehat{\mathbf{\Phi}}^H
(\widehat{\mathbf{\Phi}} \widehat{\mathbf{\Phi}}^H)^{-1}`. -/
def lsChannelEstimate {N K T : ℕ} (P_u : ℝ)
    (Y : Matrix (Fin N) (Fin T) ℂ) (Φhat : Matrix (Fin K) (Fin T) ℂ) :
    Matrix (Fin N) (Fin K) ℂ :=
  ((Real.sqrt P_u)⁻¹ : ℂ) • (Y * Φhatᴴ * (Φhat * Φhatᴴ)⁻¹)

theorem lsChannelEstimate_def {N K T : ℕ} (P_u : ℝ)
    (Y : Matrix (Fin N) (Fin T) ℂ) (Φhat : Matrix (Fin K) (Fin T) ℂ) :
    lsChannelEstimate P_u Y Φhat =
      ((Real.sqrt P_u)⁻¹ : ℂ) • (Y * Φhatᴴ * (Φhat * Φhatᴴ)⁻¹) := by
  rfl

@[simp]
theorem lsChannelEstimate_apply {N K T : ℕ} (P_u : ℝ)
    (Y : Matrix (Fin N) (Fin T) ℂ) (Φhat : Matrix (Fin K) (Fin T) ℂ)
    (i : Fin N) (k : Fin K) :
    lsChannelEstimate P_u Y Φhat i k =
      ((Real.sqrt P_u)⁻¹ : ℂ) * (Y * Φhatᴴ * (Φhat * Φhatᴴ)⁻¹) i k := by
  rfl

/-- Equivalence `\widehat{\mathbf{Q}} = (\sqrt{P_\mathrm{u}})^{-1} \mathbf{Y}
\widehat{\mathbf{\Phi}}^\dagger` in `(4)` when `\widehat{\mathbf{\Phi}}` has full row rank. -/
theorem lsChannelEstimate_eq_pinv {N G Mbar T : ℕ} (P_u : ℝ)
    (Y : Matrix (Fin N) (Fin T) ℂ)
    {Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ}
    (hrank : Φhat.rank = G * (Mbar * Mbar)) :
    lsChannelEstimate P_u Y Φhat = ((Real.sqrt P_u)⁻¹ : ℂ) • (Y * Φhat.pinv) := by
  rw [lsChannelEstimate_def, pinv_eq_conjTranspose_mul_inv_of_fullRowRank hrank, Matrix.mul_assoc]

/-- Estimation error decomposition `\widehat{\mathbf{Q}} - \mathbf{Q} =
(\sqrt{P_\mathrm{u}})^{-1} \mathbf{N} \widehat{\mathbf{\Phi}}^H
(\widehat{\mathbf{\Phi}} \widehat{\mathbf{\Phi}}^H)^{-1}` when `P_\mathrm{u} > 0` and
`\widehat{\mathbf{\Phi}}` has full row rank. -/
theorem lsChannelEstimate_sub_eq_noise {N G Mbar T : ℕ} {P_u : ℝ} (hP : 0 < P_u)
    (Q : Matrix (Fin N) (Fin (G * (Mbar * Mbar))) ℂ)
    {Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ}
    (hrank : Φhat.rank = G * (Mbar * Mbar))
    (noiseCols : Fin T → Fin N → ℂ) :
    lsChannelEstimate P_u (uplinkReceivedMatrix P_u Q Φhat noiseCols) Φhat - Q =
      ((Real.sqrt P_u)⁻¹ : ℂ) •
        ((Matrix.of fun i t ↦ noiseCols t i) * Φhatᴴ * (Φhat * Φhatᴴ)⁻¹) := by
  have hsqrt : (Real.sqrt P_u : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hP))
  rw [lsChannelEstimate_def, uplinkReceivedMatrix_def, Matrix.add_mul, Matrix.add_mul,
    smul_add, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
    inv_mul_cancel₀ hsqrt, one_smul, Matrix.mul_assoc Q Φhat,
    Matrix.mul_assoc Q (Φhat * Φhatᴴ) (Φhat * Φhatᴴ)⁻¹,
    mul_conjTranspose_mul_inv_eq_one_of_fullRowRank hrank, Matrix.mul_one, add_sub_cancel_left]

end LeastSquaresEstimator

/-! ### Proper Complex Gaussian Noise Model and MSE Derivation (5) -/

section NoiseAndMSE

/-- Per-slot proper complex Gaussian noise law `\mathcal{CN}(\mathbf{0}, \widehat{\sigma}^2
\mathbf{I}_N)` on `Fin N → ℂ`. -/
def slotNoiseMeasure (N : ℕ) (σSq : ℝ) : Measure (Fin N → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure
    (0 : Fin N → ℂ) (σSq • (1 : Matrix (Fin N) (Fin N) ℂ))

theorem slotNoiseMeasure_def (N : ℕ) (σSq : ℝ) :
    slotNoiseMeasure N σSq =
      TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin N → ℂ) (σSq • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  rfl

instance isProbabilityMeasure_slotNoiseMeasure (N : ℕ) (σSq : ℝ) :
    IsProbabilityMeasure (slotNoiseMeasure N σSq) := by
  rw [slotNoiseMeasure_def]
  infer_instance

/-- Joint noise measure across `T` independent pilot time slots on `Fin T → Fin N → ℂ`. -/
def uplinkNoiseMeasure (N T : ℕ) (σSq : ℝ) : Measure (Fin T → Fin N → ℂ) :=
  Measure.pi (fun _ : Fin T ↦ slotNoiseMeasure N σSq)

theorem uplinkNoiseMeasure_def (N T : ℕ) (σSq : ℝ) :
    uplinkNoiseMeasure N T σSq = Measure.pi (fun _ : Fin T ↦ slotNoiseMeasure N σSq) := by
  rfl

instance isProbabilityMeasure_uplinkNoiseMeasure (N T : ℕ) (σSq : ℝ) :
    IsProbabilityMeasure (uplinkNoiseMeasure N T σSq) := by
  rw [uplinkNoiseMeasure_def]
  infer_instance

private lemma posSemidef_smul_one_complex (N : ℕ) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    (σSq • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef :=
  Matrix.PosSemidef.one.smul hσ

private lemma integral_comp_of_measurePreserving {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {f : α → β} (hmp : MeasurePreserving f μ ν) {g : β → E}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have hg' : AEStronglyMeasurable g (Measure.map f μ) := by rwa [hmp.map_eq]
  rw [← integral_map hmp.measurable.aemeasurable hg', hmp.map_eq]

private lemma memLp_uplinkNoise_entry (N T : ℕ) (σSq : ℝ) (t : Fin T) (i : Fin N) :
    MemLp (fun ω : Fin T → Fin N → ℂ ↦ ω t i) 2 (uplinkNoiseMeasure N T σSq) := by
  rw [uplinkNoiseMeasure_def, slotNoiseMeasure_def]
  have h1 := TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
    (0 : Fin N → ℂ) (σSq • (1 : Matrix (Fin N) (Fin N) ℂ)) i 2 (by simp)
  exact h1.comp_measurePreserving (measurePreserving_eval _ t)

private lemma integral_slotNoise_entry (N : ℕ) (σSq : ℝ) (i : Fin N) :
    ∫ z : Fin N → ℂ, z i ∂slotNoiseMeasure N σSq = 0 := by
  rw [slotNoiseMeasure_def]
  have hint : Integrable (id : (Fin N → ℂ) → (Fin N → ℂ))
      (TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin N → ℂ) (σSq • (1 : Matrix (Fin N) (Fin N) ℂ))) :=
    integrable_pi_iff.mpr fun j ↦
      (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
        (0 : Fin N → ℂ) (σSq • (1 : Matrix (Fin N) (Fin N) ℂ)) j 1 (by simp)).integrable le_rfl
  have hproj : (fun z : Fin N → ℂ ↦ z i) =
      ⇑(ContinuousLinearMap.proj i : (Fin N → ℂ) →L[ℝ] ℂ) := rfl
  rw [hproj, (ContinuousLinearMap.proj i : (Fin N → ℂ) →L[ℝ] ℂ).integral_comp_id_comm hint,
    TauCeti.Probability.integral_id_properComplexGaussianMeasure]
  rfl

/-- Entrywise noise products `\omega_{t,i} \overline{\omega_{s,i}}` are integrable under
`uplinkNoiseMeasure`. -/
theorem integrable_noise_entry_mul_conj (N T : ℕ) (σSq : ℝ) (t s : Fin T) (i : Fin N) :
    Integrable (fun ω : Fin T → Fin N → ℂ ↦ ω t i * star (ω s i))
      (uplinkNoiseMeasure N T σSq) :=
  (memLp_uplinkNoise_entry N T σSq t i).integrable_mul
    (memLp_uplinkNoise_entry N T σSq s i).star

/-- Uncorrelated i.i.d. complex Gaussian noise covariance across pilot slots:
`\mathbb{E}[\omega_{t,i} \overline{\omega_{s,i}}] = \delta_{t,s} \widehat{\sigma}^2`. -/
theorem integral_noise_entry_mul_conj (N T : ℕ) {σSq : ℝ} (hσ : 0 ≤ σSq)
    (t s : Fin T) (i : Fin N) :
    ∫ ω : Fin T → Fin N → ℂ, ω t i * star (ω s i) ∂uplinkNoiseMeasure N T σSq =
      if t = s then (σSq : ℂ) else 0 := by
  by_cases hts : t = s
  · subst hts
    simp only [↓reduceIte, uplinkNoiseMeasure_def]
    have hmp := measurePreserving_eval (fun _ : Fin T ↦ slotNoiseMeasure N σSq) t
    have hae : AEStronglyMeasurable (fun z : Fin N → ℂ ↦ z i * star (z i))
        (slotNoiseMeasure N σSq) := by
      rw [slotNoiseMeasure_def]
      exact (TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure
        (0 : Fin N → ℂ) (σSq • (1 : Matrix (Fin N) (Fin N) ℂ)) i i).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun z ↦ by simp)
    rw [integral_comp_of_measurePreserving hmp hae, slotNoiseMeasure_def]
    have h2 := TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure
      (0 : Fin N → ℂ) (posSemidef_smul_one_complex N hσ) i i
    simpa [Complex.real_smul] using h2
  · simp only [hts, ↓reduceIte]
    have hmp := TauCeti.measurePreserving_eval_pair
      (fun _ : Fin T ↦ slotNoiseMeasure N σSq) hts
    have hae : AEStronglyMeasurable (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ p.1 i * star (p.2 i))
        ((slotNoiseMeasure N σSq).prod (slotNoiseMeasure N σSq)) :=
      by fun_prop
    have hpair :
        ∫ ω : Fin T → Fin N → ℂ, ω t i * star (ω s i) ∂uplinkNoiseMeasure N T σSq =
          ∫ p : (Fin N → ℂ) × (Fin N → ℂ), p.1 i * star (p.2 i)
            ∂(slotNoiseMeasure N σSq).prod (slotNoiseMeasure N σSq) := by
      rw [uplinkNoiseMeasure_def]
      exact integral_comp_of_measurePreserving hmp hae
    rw [hpair, integral_prod_mul (fun z : Fin N → ℂ ↦ z i) (fun z : Fin N → ℂ ↦ star (z i)),
      integral_slotNoise_entry, zero_mul]

/-- The inverse Gram matrix `(\widehat{\mathbf{\Phi}}\widehat{\mathbf{\Phi}}^H)^{-1}` is
Hermitian. -/
theorem isHermitian_inv_mul_conjTranspose {K T : ℕ} (Φhat : Matrix (Fin K) (Fin T) ℂ) :
    ((Φhat * Φhatᴴ)⁻¹).IsHermitian :=
  (Matrix.isHermitian_mul_conjTranspose_self Φhat).inv

/-- The trace of `(\widehat{\mathbf{\Phi}}\widehat{\mathbf{\Phi}}^H)^{-1}` has zero imaginary
part. -/
theorem im_trace_inv_mul_conjTranspose_eq_zero {K T : ℕ} (Φhat : Matrix (Fin K) (Fin T) ℂ) :
    (((Φhat * Φhatᴴ)⁻¹).trace).im = 0 := by
  have hH : ((Φhat * Φhatᴴ)⁻¹)ᴴ = (Φhat * Φhatᴴ)⁻¹ :=
    (isHermitian_inv_mul_conjTranspose Φhat).eq
  have hconj : star ((Φhat * Φhatᴴ)⁻¹).trace = ((Φhat * Φhatᴴ)⁻¹).trace := by
    rw [← Matrix.trace_conjTranspose, hH]
  have him : -(((Φhat * Φhatᴴ)⁻¹).trace).im = (((Φhat * Φhatᴴ)⁻¹).trace).im := by
    simpa [RCLike.star_def] using congrArg Complex.im hconj
  linarith

private lemma conjTranspose_mul_self_of_pinv_right {K T : ℕ}
    (Φhat : Matrix (Fin K) (Fin T) ℂ)
    (hright : (Φhat * Φhatᴴ) * (Φhat * Φhatᴴ)⁻¹ = 1) :
    (Φhatᴴ * (Φhat * Φhatᴴ)⁻¹)ᴴ * (Φhatᴴ * (Φhat * Φhatᴴ)⁻¹) = (Φhat * Φhatᴴ)⁻¹ := by
  calc
    (Φhatᴴ * (Φhat * Φhatᴴ)⁻¹)ᴴ * (Φhatᴴ * (Φhat * Φhatᴴ)⁻¹)
      = ((Φhat * Φhatᴴ)⁻¹)ᴴ * Φhat * (Φhatᴴ * (Φhat * Φhatᴴ)⁻¹) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = (Φhat * Φhatᴴ)⁻¹ * ((Φhat * Φhatᴴ) * (Φhat * Φhatᴴ)⁻¹) := by
          rw [(isHermitian_inv_mul_conjTranspose Φhat).eq,
            Matrix.mul_assoc (Φhat * Φhatᴴ)⁻¹ Φhat, ← Matrix.mul_assoc Φhat Φhatᴴ]
    _ = (Φhat * Φhatᴴ)⁻¹ := by
          rw [hright, Matrix.mul_one]

private lemma norm_sq_noiseMat_mul_eq_re_sum {N K T : ℕ}
    (A : Matrix (Fin T) (Fin K) ℂ) (ω : Fin T → Fin N → ℂ) :
    ‖(Matrix.of fun i t ↦ ω t i) * A‖ ^ 2 =
      (∑ i : Fin N, ∑ k : Fin K, ∑ t : Fin T, ∑ s : Fin T,
        (ω t i * star (ω s i)) * (A t k * star (A s k))).re := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj, ← RCLike.star_def,
    Matrix.mul_apply, star_sum, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Matrix.of_apply, star_mul']
  ring_nf

private lemma integrable_noiseMat_sum {N K T : ℕ} (σSq : ℝ)
    (A : Matrix (Fin T) (Fin K) ℂ) :
    Integrable (fun ω : Fin T → Fin N → ℂ ↦
      ∑ i : Fin N, ∑ k : Fin K, ∑ t : Fin T, ∑ s : Fin T,
        (ω t i * star (ω s i)) * (A t k * star (A s k)))
      (uplinkNoiseMeasure N T σSq) :=
  integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun _ _ ↦
    integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun s _ ↦
      (integrable_noise_entry_mul_conj N T σSq t s i).mul_const _

private lemma integrable_noiseMat_mul_norm_sq {N K T : ℕ} (σSq : ℝ)
    (A : Matrix (Fin T) (Fin K) ℂ) :
    Integrable (fun ω : Fin T → Fin N → ℂ ↦ ‖(Matrix.of fun i t ↦ ω t i) * A‖ ^ 2)
      (uplinkNoiseMeasure N T σSq) := by
  rw [show (fun ω : Fin T → Fin N → ℂ ↦ ‖(Matrix.of fun i t ↦ ω t i) * A‖ ^ 2) =
    fun ω ↦ (∑ i : Fin N, ∑ k : Fin K, ∑ t : Fin T, ∑ s : Fin T,
      (ω t i * star (ω s i)) * (A t k * star (A s k))).re from
    funext (norm_sq_noiseMat_mul_eq_re_sum A)]
  exact (integrable_noiseMat_sum σSq A).re

private lemma integral_noiseMat_mul_norm_sq {N K T : ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (A : Matrix (Fin T) (Fin K) ℂ) :
    ∫ ω : Fin T → Fin N → ℂ, ‖(Matrix.of fun i t ↦ ω t i) * A‖ ^ 2
      ∂uplinkNoiseMeasure N T σSq =
      (N : ℝ) * σSq * ((Aᴴ * A).trace).re := by
  have hterm (i : Fin N) (k : Fin K) (t s : Fin T) :
      Integrable (fun ω : Fin T → Fin N → ℂ ↦
        (ω t i * star (ω s i)) * (A t k * star (A s k)))
        (uplinkNoiseMeasure N T σSq) :=
    (integrable_noise_entry_mul_conj N T σSq t s i).mul_const _
  have hcollapse (i : Fin N) (k : Fin K) :
      (∑ t : Fin T, ∑ s : Fin T,
        ∫ ω : Fin T → Fin N → ℂ, (ω t i * star (ω s i)) * (A t k * star (A s k))
          ∂uplinkNoiseMeasure N T σSq) =
        (σSq : ℂ) * (Aᴴ * A) k k := by
    calc
      (∑ t : Fin T, ∑ s : Fin T,
          ∫ ω : Fin T → Fin N → ℂ, (ω t i * star (ω s i)) * (A t k * star (A s k))
            ∂uplinkNoiseMeasure N T σSq)
        = ∑ t : Fin T, ∑ s : Fin T,
            if t = s then (σSq : ℂ) * (A t k * star (A s k)) else 0 := by
            refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
            rw [integral_mul_const, integral_noise_entry_mul_conj N T hσ t s i, ite_mul, zero_mul]
      _ = ∑ t : Fin T, (σSq : ℂ) * (A t k * star (A t k)) :=
            Finset.sum_congr rfl fun t _ ↦ by simp
      _ = (σSq : ℂ) * (Aᴴ * A) k k := by
            rw [← Finset.mul_sum, Matrix.mul_apply]
            congr 1
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Matrix.conjTranspose_apply]
            ring
  have htotal :
      (∫ ω : Fin T → Fin N → ℂ,
        ∑ i : Fin N, ∑ k : Fin K, ∑ t : Fin T, ∑ s : Fin T,
          (ω t i * star (ω s i)) * (A t k * star (A s k))
        ∂uplinkNoiseMeasure N T σSq) =
        (N : ℂ) * (σSq : ℂ) * (Aᴴ * A).trace := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun s _ ↦ hterm i k t s]
    calc
      (∑ i : Fin N, ∫ ω : Fin T → Fin N → ℂ,
          ∑ k : Fin K, ∑ t : Fin T, ∑ s : Fin T,
            (ω t i * star (ω s i)) * (A t k * star (A s k))
          ∂uplinkNoiseMeasure N T σSq)
        = ∑ i : Fin N, ∑ k : Fin K, ∑ t : Fin T, ∑ s : Fin T,
            ∫ ω : Fin T → Fin N → ℂ, (ω t i * star (ω s i)) * (A t k * star (A s k))
              ∂uplinkNoiseMeasure N T σSq := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [integral_finsetSum _ fun k _ ↦
              integrable_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun s _ ↦ hterm i k t s]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [integral_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun s _ ↦ hterm i k t s]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            exact integral_finsetSum _ fun s _ ↦ hterm i k t s
      _ = ∑ i : Fin N, ∑ k : Fin K, (σSq : ℂ) * (Aᴴ * A) k k :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ hcollapse i k
      _ = (N : ℂ) * (σSq : ℂ) * (Aᴴ * A).trace := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum, Matrix.trace, Matrix.diag, mul_assoc]
  rw [show (fun ω : Fin T → Fin N → ℂ ↦ ‖(Matrix.of fun i t ↦ ω t i) * A‖ ^ 2) =
    fun ω ↦ (∑ i : Fin N, ∑ k : Fin K, ∑ t : Fin T, ∑ s : Fin T,
      (ω t i * star (ω s i)) * (A t k * star (A s k))).re from
    funext (norm_sq_noiseMat_mul_eq_re_sum A), ← RCLike.re_eq_complex_re,
    integral_re (integrable_noiseMat_sum σSq A), RCLike.re_eq_complex_re, htotal]
  simp [Complex.mul_re]

private lemma norm_sq_lsChannelEstimate_sub_eq {N G Mbar T : ℕ} {P_u : ℝ} (hP : 0 < P_u)
    (Q : Matrix (Fin N) (Fin (G * (Mbar * Mbar))) ℂ)
    {Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ}
    (hrank : Φhat.rank = G * (Mbar * Mbar)) (ω : Fin T → Fin N → ℂ) :
    ‖lsChannelEstimate P_u (uplinkReceivedMatrix P_u Q Φhat ω) Φhat - Q‖ ^ 2 =
      P_u⁻¹ * ‖(Matrix.of fun i t ↦ ω t i) * (Φhatᴴ * (Φhat * Φhatᴴ)⁻¹)‖ ^ 2 := by
  rw [lsChannelEstimate_sub_eq_noise hP Q hrank ω, norm_smul, mul_pow, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg P_u),
    inv_pow, Real.sq_sqrt hP.le, Matrix.mul_assoc]

/-- Integrability of the squared Frobenius estimation error
`\lVert \widehat{\mathbf{Q}} - \mathbf{Q} \rVert_F^2` under `uplinkNoiseMeasure`. -/
theorem integrable_lsEstimationErrorSq {N G Mbar T : ℕ} {P_u σSq : ℝ} (hP : 0 < P_u)
    (Q : Matrix (Fin N) (Fin (G * (Mbar * Mbar))) ℂ)
    {Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ}
    (hrank : Φhat.rank = G * (Mbar * Mbar)) :
    Integrable
      (fun ω : Fin T → Fin N → ℂ ↦
        ‖lsChannelEstimate P_u (uplinkReceivedMatrix P_u Q Φhat ω) Φhat - Q‖ ^ 2)
      (uplinkNoiseMeasure N T σSq) := by
  simp_rw [norm_sq_lsChannelEstimate_sub_eq hP Q hrank]
  exact (integrable_noiseMat_mul_norm_sq σSq _).const_mul _

/-- **Equation `(5)`**: exact MSE of the LS estimator `\widehat{\mathbf{Q}}`:
`\mathbb{E}\{\lVert \widehat{\mathbf{Q}} - \mathbf{Q} \rVert_F^2\} =
\frac{N \widehat{\sigma}^2}{P_\mathrm{u}} \mathsf{tr}((\widehat{\mathbf{\Phi}}
\widehat{\mathbf{\Phi}}^H)^{-1})`. -/
theorem expected_lsEstimationErrorSq {N G Mbar T : ℕ} {P_u σSq : ℝ}
    (hP : 0 < P_u) (hσ : 0 ≤ σSq)
    (Q : Matrix (Fin N) (Fin (G * (Mbar * Mbar))) ℂ)
    {Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ}
    (hrank : Φhat.rank = G * (Mbar * Mbar)) :
    ∫ ω : Fin T → Fin N → ℂ,
        ‖lsChannelEstimate P_u (uplinkReceivedMatrix P_u Q Φhat ω) Φhat - Q‖ ^ 2
        ∂uplinkNoiseMeasure N T σSq =
      (N : ℝ) * σSq / P_u * (((Φhat * Φhatᴴ)⁻¹).trace).re := by
  simp_rw [norm_sq_lsChannelEstimate_sub_eq hP Q hrank]
  rw [integral_const_mul, integral_noiseMat_mul_norm_sq hσ,
    conjTranspose_mul_self_of_pinv_right Φhat
      (mul_conjTranspose_mul_inv_eq_one_of_fullRowRank hrank)]
  ring

end NoiseAndMSE

/-! ### Problem (6) Feasibility and Objective -/

section ProblemSix

/-- Feasibility predicate of the MSE minimization problem `(6)`: group-connected unitary
blocks `(6b)` and full row rank `\mathsf{rank}(\widehat{\mathbf{\Phi}}) = G \bar{M}^2` `(6c)`.
-/
def IsTrainingFeasible {G Mbar T : ℕ}
    (Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ) : Prop :=
  IsGroupUnitaryCols Φhat ∧ Φhat.rank = G * (Mbar * Mbar)

@[simp]
theorem isTrainingFeasible_iff {G Mbar T : ℕ}
    (Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ) :
    IsTrainingFeasible Φhat ↔ IsGroupUnitaryCols Φhat ∧ Φhat.rank = G * (Mbar * Mbar) := by
  rfl

/-- Unit-modulus column scaling preserves training feasibility `(6b)`–`(6c)`. -/
theorem isTrainingFeasible_scaleTrainingCols_iff {G Mbar T : ℕ}
    (Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ) {x : Fin T → ℂ}
    (hx : ∀ t, ‖x t‖ = 1) :
    IsTrainingFeasible (scaleTrainingCols Φhat x) ↔ IsTrainingFeasible Φhat := by
  rw [isTrainingFeasible_iff, isTrainingFeasible_iff,
    isGroupUnitaryCols_scaleTrainingCols_iff Φhat hx,
    rank_scaleTrainingCols_of_norm_eq_one Φhat hx]

/-- Closed-form MSE objective `(5)`–`(6a)` of the LS estimator as a function of the training
pattern `\widehat{\mathbf{\Phi}}`:
`\mathrm{e}_{\widehat{\mathbf{Q}}} = \frac{N \widehat{\sigma}^2}{P_\mathrm{u}}
\mathsf{tr}((\widehat{\mathbf{\Phi}}\widehat{\mathbf{\Phi}}^H)^{-1})`. -/
def lsMSE (N G Mbar : ℕ) {T : ℕ} (P_u σSq : ℝ)
    (Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ) : ℝ :=
  (N : ℝ) * σSq / P_u * (((Φhat * Φhatᴴ)⁻¹).trace).re

theorem lsMSE_def (N G Mbar : ℕ) {T : ℕ} (P_u σSq : ℝ)
    (Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ) :
    lsMSE N G Mbar P_u σSq Φhat =
      (N : ℝ) * σSq / P_u * (((Φhat * Φhatᴴ)⁻¹).trace).re := by
  rfl

/-- Unit-modulus pilot symbols leave `lsMSE` invariant. -/
theorem lsMSE_scaleTrainingCols_of_norm_eq_one (N G Mbar : ℕ) {T : ℕ} (P_u σSq : ℝ)
    (Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ) {x : Fin T → ℂ}
    (hx : ∀ t, ‖x t‖ = 1) :
    lsMSE N G Mbar P_u σSq (scaleTrainingCols Φhat x) = lsMSE N G Mbar P_u σSq Φhat := by
  rw [lsMSE_def, lsMSE_def, scaleTrainingCols_mul_conjTranspose_of_norm_eq_one Φhat hx]

/-- Expected squared Frobenius estimation error under `uplinkNoiseMeasure` equals `lsMSE`
whenever `P_\mathrm{u} > 0`, `\widehat{\sigma}^2 \ge 0`, and `\widehat{\mathbf{\Phi}}` has full
row rank. -/
theorem expected_lsEstimationErrorSq_eq_lsMSE {N G Mbar T : ℕ} {P_u σSq : ℝ}
    (hP : 0 < P_u) (hσ : 0 ≤ σSq)
    (Q : Matrix (Fin N) (Fin (G * (Mbar * Mbar))) ℂ)
    {Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ}
    (hrank : Φhat.rank = G * (Mbar * Mbar)) :
    ∫ ω : Fin T → Fin N → ℂ,
        ‖lsChannelEstimate P_u (uplinkReceivedMatrix P_u Q Φhat ω) Φhat - Q‖ ^ 2
        ∂uplinkNoiseMeasure N T σSq =
      lsMSE N G Mbar P_u σSq Φhat :=
  expected_lsEstimationErrorSq hP hσ Q hrank

end ProblemSix

end Papers.arxiv_2307_06129
