module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Damaschke, Volker Kühn, Holger Nobach,
   "Bias-Free Estimation of the Auto- and Cross-Covariance and the Corresponding Power Spectral
   Densities from Gappy Data", arXiv:2304.13997 (v1), https://arxiv.org/abs/2304.13997. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Estimators for Gappy Time Series: Definitions and Algebraic Identities

This module defines the non-parametric sample-weight estimators for the mean, variance,
autocovariance, cross-covariance, and discrete power spectral densities of equidistantly sampled
time series with missing observations (data gaps), and proves their deterministic algebraic
identities.

## Main declarations

- `Papers.arxiv_2304_13997.IsBinaryWeights`: predicate that a weight sequence takes values in
  `{0, 1}`.
- `Papers.arxiv_2304_13997.IsMaskedObservation`: predicate that an observation agrees with the
  underlying signal at every valid sample (`w i = 1`).
- `Papers.arxiv_2304_13997.totalWeight`, `Papers.arxiv_2304_13997.gappyMean`,
  `Papers.arxiv_2304_13997.gappySampleVariance`: total weight `D`, weighted mean `\bar{z}`, and
  weighted sample variance `s^2`.
- `Papers.arxiv_2304_13997.autoCrossProductSum`, `Papers.arxiv_2304_13997.autoPairWeightSum`,
  `Papers.arxiv_2304_13997.gappyAutocovariance`: lag-`k` numerator `Z_k`, weight denominator
  `W_k`, and empirical autocovariance `C_k = Z_k / W_k`.
- `Papers.arxiv_2304_13997.crossProductSum`, `Papers.arxiv_2304_13997.crossPairWeightSum`,
  `Papers.arxiv_2304_13997.gappyCrossCovariance`: lag-`k` cross-covariance numerator `Z_{xy,k}`,
  weight denominator `W_{xy,k}`, and empirical cross-covariance `C_{xy,k}`.
- `Papers.arxiv_2304_13997.gappyPSD`, `Papers.arxiv_2304_13997.gappyCrossPSD`: empirical auto-
  and cross-power spectral densities via discrete Fourier transform over symmetric lag windows.
- `Papers.arxiv_2304_13997.gappySampleVariance_eq_double_sum`,
  `Papers.arxiv_2304_13997.gappyAutocovariance_eq_expand`,
  `Papers.arxiv_2304_13997.gappyCrossCovariance_eq_expand`: algebraic expansions used in the
  finite-sample expectation derivations.

## Source correspondence

Corresponds to `Gappy_BiasFree_arXiv.tex` (`arXiv:2304.13997v1`):

- Section 2 (`\label{sec:gappy}`, Eqs. (2)–(3), (6)): `totalWeight`, `gappyMean`,
  `gappySampleVariance`.
- Section 2.2 (Eqs. (8)–(10), (13)–(14)): `autoCrossProductSum`, `autoPairWeightSum`,
  `gappyAutocovariance`, `gappyPSD`.
- Section 2.3 (Eqs. (16)–(18), (21)–(22)): `crossProductSum`, `crossPairWeightSum`,
  `gappyCrossCovariance`, `gappyCrossPSD`.
- Section 3.2 (line 648): `gappyAutocovariance_zero_eq_gappySampleVariance`.
- Appendix A (`\label{sec:appexpvari}`, Eqs. (47)–(52)): `gappySampleVariance_eq_double_sum`.
- Appendix B (`\label{sec:appcov}`, Eqs. (56)–(58)): `gappyAutocovariance_eq_expand`.
- Appendix C (`\label{sec:appcovx}`, Eqs. (62)–(64)): `gappyCrossCovariance_eq_expand`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2304_13997

/-! ### Binary weights and masked observations -/

section Masking

/-- Predicate stating that a weight sequence `w` takes binary values in `{0, 1}`. -/
def IsBinaryWeights {N : ℕ} (w : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, w i = 0 ∨ w i = 1

/-- Definitional equality for `IsBinaryWeights`. -/
lemma isBinaryWeights_def {N : ℕ} (w : Fin N → ℝ) :
    IsBinaryWeights w = ∀ i : Fin N, w i = 0 ∨ w i = 1 := by
  unfold IsBinaryWeights
  rfl

/-- Unfolding equivalence for `IsBinaryWeights`. -/
@[simp, grind =]
lemma isBinaryWeights_iff {N : ℕ} {w : Fin N → ℝ} :
    IsBinaryWeights w ↔ ∀ i : Fin N, w i = 0 ∨ w i = 1 := by
  unfold IsBinaryWeights
  exact Iff.rfl

/-- Binary weights are idempotent (`w i ^ 2 = w i`). -/
lemma IsBinaryWeights.sq_eq {N : ℕ} {w : Fin N → ℝ} (hw : IsBinaryWeights w) (i : Fin N) :
    w i ^ 2 = w i := by
  rcases hw i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Binary weights are multiplicative idempotents (`w i * w i = w i`). -/
lemma IsBinaryWeights.mul_self_eq {N : ℕ} {w : Fin N → ℝ} (hw : IsBinaryWeights w) (i : Fin N) :
    w i * w i = w i := by
  simpa [sq] using hw.sq_eq i

/-- Binary weights are nonnegative. -/
lemma IsBinaryWeights.nonneg {N : ℕ} {w : Fin N → ℝ} (hw : IsBinaryWeights w) (i : Fin N) :
    0 ≤ w i := by
  rcases hw i with h0 | h1
  · linarith
  · linarith

/-- Binary weights are bounded above by `1`. -/
lemma IsBinaryWeights.le_one {N : ℕ} {w : Fin N → ℝ} (hw : IsBinaryWeights w) (i : Fin N) :
    w i ≤ 1 := by
  rcases hw i with h0 | h1
  · linarith
  · linarith

/-- Predicate stating that `w` is a binary validity mask and `z i = x i` whenever `w i = 1`. -/
def IsMaskedObservation {N : ℕ} (w x z : Fin N → ℝ) : Prop :=
  IsBinaryWeights w ∧ ∀ i : Fin N, w i = 1 → z i = x i

/-- Definitional equality for `IsMaskedObservation`. -/
lemma isMaskedObservation_def {N : ℕ} (w x z : Fin N → ℝ) :
    IsMaskedObservation w x z = (IsBinaryWeights w ∧ ∀ i : Fin N, w i = 1 → z i = x i) := by
  unfold IsMaskedObservation
  rfl

/-- Unfolding equivalence for `IsMaskedObservation`. -/
@[simp, grind =]
lemma isMaskedObservation_iff {N : ℕ} {w x z : Fin N → ℝ} :
    IsMaskedObservation w x z ↔ IsBinaryWeights w ∧ ∀ i : Fin N, w i = 1 → z i = x i := by
  unfold IsMaskedObservation
  exact Iff.rfl

/-- Under a valid masked observation, `w i * z i = w i * x i` holds at every sample `i`. -/
lemma IsMaskedObservation.mul_eq {N : ℕ} {w x z : Fin N → ℝ}
    (h : IsMaskedObservation w x z) (i : Fin N) :
    w i * z i = w i * x i := by
  rcases h.1 i with h0 | h1
  · simp [h0]
  · simp [h1, h.2 i h1]

end Masking

/-! ### Mean value and sample variance estimators -/

section MeanAndVariance

/-- Total weight `D = ∑_{i=0}^{N-1} w_i`. -/
def totalWeight {N : ℕ} (w : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, w i

/-- Definitional equality for `totalWeight`. -/
lemma totalWeight_def {N : ℕ} (w : Fin N → ℝ) :
    totalWeight w = ∑ i : Fin N, w i := by
  unfold totalWeight
  rfl

/-- Total weight of the all-ones sequence of length `N` equals `N`. -/
@[simp]
lemma totalWeight_one (N : ℕ) :
    totalWeight (fun _ : Fin N ↦ (1 : ℝ)) = N := by
  simp [totalWeight_def]

/-- Total weight of binary weights is nonnegative. -/
lemma IsBinaryWeights.totalWeight_nonneg {N : ℕ} {w : Fin N → ℝ} (hw : IsBinaryWeights w) :
    0 ≤ totalWeight w :=
  Finset.sum_nonneg fun i _ ↦ hw.nonneg i

/-- Weighted mean estimator `\bar{z} = (1 / D) ∑_{i=0}^{N-1} w_i z_i`. -/
noncomputable def gappyMean {N : ℕ} (w z : Fin N → ℝ) : ℝ :=
  (totalWeight w)⁻¹ * ∑ i : Fin N, w i * z i

/-- Definitional equality for `gappyMean`. -/
lemma gappyMean_def {N : ℕ} (w z : Fin N → ℝ) :
    gappyMean w z = (totalWeight w)⁻¹ * ∑ i : Fin N, w i * z i := by
  unfold gappyMean
  rfl

/-- Division form of `gappyMean`. -/
lemma gappyMean_eq_div {N : ℕ} (w z : Fin N → ℝ) :
    gappyMean w z = (∑ i : Fin N, w i * z i) / totalWeight w := by
  rw [gappyMean_def, div_eq_inv_mul]

/-- The weighted mean of a constant sequence `c` equals `c` whenever `totalWeight w ≠ 0`. -/
lemma gappyMean_const {N : ℕ} {w : Fin N → ℝ} (hD : totalWeight w ≠ 0) (c : ℝ) :
    gappyMean w (fun _ ↦ c) = c := by
  rw [gappyMean_def, ← Finset.sum_mul, ← totalWeight_def, inv_mul_cancel_left₀ hD]

/-- Weighted sample variance estimator `s^2 = (1 / D) ∑_{i=0}^{N-1} w_i (z_i - \bar{z})^2`. -/
noncomputable def gappySampleVariance {N : ℕ} (w z : Fin N → ℝ) : ℝ :=
  (totalWeight w)⁻¹ * ∑ i : Fin N, w i * (z i - gappyMean w z) ^ 2

/-- Definitional equality for `gappySampleVariance`. -/
lemma gappySampleVariance_def {N : ℕ} (w z : Fin N → ℝ) :
    gappySampleVariance w z =
      (totalWeight w)⁻¹ * ∑ i : Fin N, w i * (z i - gappyMean w z) ^ 2 := by
  unfold gappySampleVariance
  rfl

/-- Division form of `gappySampleVariance`. -/
lemma gappySampleVariance_eq_div {N : ℕ} (w z : Fin N → ℝ) :
    gappySampleVariance w z =
      (∑ i : Fin N, w i * (z i - gappyMean w z) ^ 2) / totalWeight w := by
  rw [gappySampleVariance_def, div_eq_inv_mul]

/-- Algebraic expansion of `s^2` into a double sum over sample pairs `(i, j)`
(Appendix A, Eqs. (47)–(52)):
`s^2 = D^{-2} ∑_{i=0}^{N-1} ∑_{j=0}^{N-1} w_i w_j (z_i^2 - z_i z_j)`. -/
theorem gappySampleVariance_eq_double_sum {N : ℕ} (w z : Fin N → ℝ)
    (hD : totalWeight w ≠ 0) :
    gappySampleVariance w z =
      (totalWeight w ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, w i * w j * (z i ^ 2 - z i * z j) := by
  set D := totalWeight w
  set S₁ := ∑ i : Fin N, w i * z i
  set S₂ := ∑ i : Fin N, w i * z i ^ 2
  have h1 : ∑ i : Fin N, w i * (z i - gappyMean w z) ^ 2 =
      S₂ - 2 * gappyMean w z * S₁ + D * gappyMean w z ^ 2 := by
    calc ∑ i : Fin N, w i * (z i - gappyMean w z) ^ 2
        = ∑ i : Fin N, (w i * z i ^ 2 - 2 * gappyMean w z * (w i * z i) +
            gappyMean w z ^ 2 * w i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = S₂ - 2 * gappyMean w z * S₁ + D * gappyMean w z ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            S₁, S₂, D, totalWeight_def]
          ring
  have h2 : ∑ i : Fin N, ∑ j : Fin N, w i * w j * (z i ^ 2 - z i * z j) =
      D * S₂ - S₁ ^ 2 := by
    calc ∑ i : Fin N, ∑ j : Fin N, w i * w j * (z i ^ 2 - z i * z j)
        = ∑ i : Fin N, ∑ j : Fin N, ((w i * z i ^ 2) * w j - (w i * z i) * (w j * z j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = (∑ i : Fin N, w i * z i ^ 2) * (∑ j : Fin N, w j) -
            (∑ i : Fin N, w i * z i) * (∑ j : Fin N, w j * z j) := by
          simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = D * S₂ - S₁ ^ 2 := by
          simp only [S₁, S₂, D, totalWeight_def, sq]
          ring
  rw [gappySampleVariance_def, h1, h2, gappyMean_def]
  change D⁻¹ * (S₂ - 2 * (D⁻¹ * S₁) * S₁ + D * (D⁻¹ * S₁) ^ 2) = (D ^ 2)⁻¹ * (D * S₂ - S₁ ^ 2)
  field_simp [hD]
  ring

end MeanAndVariance

/-! ### Empirical autocovariance and cross-covariance estimators -/

section Covariance

/-- Index validity predicate for lag `k : ℤ` on a length-`N` sequence:
`0 ≤ i < N` and `0 ≤ i + k < N`. -/
def validAutoLag (N : ℕ) (k : ℤ) (i : ℕ) : Prop :=
  i < N ∧ 0 ≤ (i : ℤ) + k ∧ (i : ℤ) + k < N

/-- Definitional equality for `validAutoLag`. -/
lemma validAutoLag_def (N : ℕ) (k : ℤ) (i : ℕ) :
    validAutoLag N k i = (i < N ∧ 0 ≤ (i : ℤ) + k ∧ (i : ℤ) + k < N) := by
  unfold validAutoLag
  rfl

instance instDecidableValidAutoLag (N : ℕ) (k : ℤ) (i : ℕ) : Decidable (validAutoLag N k i) :=
  decidable_of_iff (i < N ∧ 0 ≤ (i : ℤ) + k ∧ (i : ℤ) + k < N) (by rw [validAutoLag_def])

/-- Lower bound `0 ≤ (i : ℤ) + k` extracted from `validAutoLag N k i`. -/
lemma validAutoLag.nonneg {N : ℕ} {k : ℤ} {i : ℕ} (h : validAutoLag N k i) :
    0 ≤ (i : ℤ) + k := by
  rw [validAutoLag_def] at h
  exact h.2.1

/-- Upper bound `(i : ℤ) + k < N` extracted from `validAutoLag N k i`. -/
lemma validAutoLag.lt {N : ℕ} {k : ℤ} {i : ℕ} (h : validAutoLag N k i) :
    (i : ℤ) + k < N := by
  rw [validAutoLag_def] at h
  exact h.2.2

/-- Equivalence between `validAutoLag N k i` and the explicit summation limits
`I₁ = max 0 (-k)` and `I₂ = min N (N - k) - 1` (Eq. (10)). -/
theorem validAutoLag_iff_bounds (N : ℕ) (k : ℤ) (i : ℕ) :
    validAutoLag N k i ↔ max 0 (-k) ≤ (i : ℤ) ∧ (i : ℤ) ≤ min (N : ℤ) ((N : ℤ) - k) - 1 := by
  rw [validAutoLag_def]
  omega

/-- Index validity predicate for lag `k : ℤ` between a length-`N_x` sequence and a length-`N_y`
sequence: `0 ≤ i < N_x` and `0 ≤ i + k < N_y`. -/
def validCrossLag (N_x N_y : ℕ) (k : ℤ) (i : ℕ) : Prop :=
  i < N_x ∧ 0 ≤ (i : ℤ) + k ∧ (i : ℤ) + k < N_y

/-- Definitional equality for `validCrossLag`. -/
lemma validCrossLag_def (N_x N_y : ℕ) (k : ℤ) (i : ℕ) :
    validCrossLag N_x N_y k i = (i < N_x ∧ 0 ≤ (i : ℤ) + k ∧ (i : ℤ) + k < N_y) := by
  unfold validCrossLag
  rfl

instance instDecidableValidCrossLag (N_x N_y : ℕ) (k : ℤ) (i : ℕ) :
    Decidable (validCrossLag N_x N_y k i) :=
  decidable_of_iff (i < N_x ∧ 0 ≤ (i : ℤ) + k ∧ (i : ℤ) + k < N_y) (by rw [validCrossLag_def])

/-- Lower bound `0 ≤ (i : ℤ) + k` extracted from `validCrossLag N_x N_y k i`. -/
lemma validCrossLag.nonneg {N_x N_y : ℕ} {k : ℤ} {i : ℕ} (h : validCrossLag N_x N_y k i) :
    0 ≤ (i : ℤ) + k := by
  rw [validCrossLag_def] at h
  exact h.2.1

/-- Upper bound `(i : ℤ) + k < N_y` extracted from `validCrossLag N_x N_y k i`. -/
lemma validCrossLag.lt {N_x N_y : ℕ} {k : ℤ} {i : ℕ} (h : validCrossLag N_x N_y k i) :
    (i : ℤ) + k < N_y := by
  rw [validCrossLag_def] at h
  exact h.2.2

/-- Equivalence between `validCrossLag N_x N_y k i` and the explicit summation limits
`I₁ = max 0 (-k)` and `I₂ = min N_x (N_y - k) - 1` (Eq. (18)). -/
theorem validCrossLag_iff_bounds (N_x N_y : ℕ) (k : ℤ) (i : ℕ) :
    validCrossLag N_x N_y k i ↔
      max 0 (-k) ≤ (i : ℤ) ∧ (i : ℤ) ≤ min (N_x : ℤ) ((N_y : ℤ) - k) - 1 := by
  rw [validCrossLag_def]
  omega

/-- Shifted index in `Fin M` when `0 ≤ (i : ℤ) + k < M`. -/
def shiftFin {M : ℕ} (i : ℕ) (k : ℤ) (h0 : 0 ≤ (i : ℤ) + k) (hM : (i : ℤ) + k < M) : Fin M :=
  ⟨((i : ℤ) + k).toNat, by omega⟩

/-- Value of `shiftFin` in `ℤ` equals `(i : ℤ) + k`. -/
@[simp]
lemma coe_shiftFin {M : ℕ} (i : ℕ) (k : ℤ) (h0 : 0 ≤ (i : ℤ) + k) (hM : (i : ℤ) + k < M) :
    ((shiftFin i k h0 hM : Fin M).1 : ℤ) = (i : ℤ) + k := by
  unfold shiftFin
  dsimp only
  omega

/-- Rewriting a lag-`k` sum over `i : Fin N_x` with `validCrossLag N_x N_y k i` as a sum over pairs
`(i, j) : Fin N_x × Fin N_y` satisfying `(j : ℤ) - (i : ℤ) = k`. -/
theorem sum_validCrossLag_eq_sum_pairs {N_x N_y : ℕ} (k : ℤ) (f : Fin N_x → Fin N_y → ℝ) :
    (∑ i : Fin N_x, if h : validCrossLag N_x N_y k i.1 then
      f i (shiftFin i.1 k h.nonneg h.lt) else 0) =
    ∑ p : Fin N_x × Fin N_y, if (p.2.1 : ℤ) - (p.1.1 : ℤ) = k then f p.1 p.2 else 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · have hj : ∀ j : Fin N_y,
        ((j.1 : ℤ) - (i.1 : ℤ) = k) ↔ j = shiftFin i.1 k h.nonneg h.lt := by
      intro j
      constructor
      · intro hjk
        ext
        have : (j.1 : ℤ) = (i.1 : ℤ) + k := by omega
        unfold shiftFin
        dsimp only
        omega
      · rintro rfl
        simp only [coe_shiftFin]
        ring
    simp_rw [hj]
    rw [Finset.sum_ite_eq' Finset.univ (shiftFin i.1 k h.nonneg h.lt)]
    simp
  · symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hjk
    · dsimp only at hjk
      exfalso
      apply h
      rw [validCrossLag_def]
      exact ⟨i.2, by omega, by omega⟩
    · rfl

/-- Rewriting a lag-`k` sum over `i : Fin N` with `validAutoLag N k i` as a sum over pairs
`(i, j) : Fin N × Fin N` satisfying `(j : ℤ) - (i : ℤ) = k`. -/
theorem sum_validAutoLag_eq_sum_pairs {N : ℕ} (k : ℤ) (f : Fin N → Fin N → ℝ) :
    (∑ i : Fin N, if h : validAutoLag N k i.1 then
      f i (shiftFin i.1 k h.nonneg h.lt) else 0) =
    ∑ p : Fin N × Fin N, if (p.2.1 : ℤ) - (p.1.1 : ℤ) = k then f p.1 p.2 else 0 :=
  sum_validCrossLag_eq_sum_pairs k f

/-- Autocovariance numerator `Z_k = ∑_{i=I_1}^{I_2} w_i w_{i+k} (z_i - \bar{z})(z_{i+k} - \bar{z})`
(Eq. (9)). -/
noncomputable def autoCrossProductSum {N : ℕ} (w z : Fin N → ℝ) (k : ℤ) : ℝ :=
  ∑ i : Fin N, if h : validAutoLag N k i.1 then
    w i * w (shiftFin i.1 k h.nonneg h.lt) *
      (z i - gappyMean w z) * (z (shiftFin i.1 k h.nonneg h.lt) - gappyMean w z)
  else 0

/-- Definitional equality for `autoCrossProductSum`. -/
lemma autoCrossProductSum_def {N : ℕ} (w z : Fin N → ℝ) (k : ℤ) :
    autoCrossProductSum w z k =
      ∑ i : Fin N, if h : validAutoLag N k i.1 then
        w i * w (shiftFin i.1 k h.nonneg h.lt) *
          (z i - gappyMean w z) * (z (shiftFin i.1 k h.nonneg h.lt) - gappyMean w z)
      else 0 := by
  unfold autoCrossProductSum
  rfl

/-- Pair-sum representation of `autoCrossProductSum`. -/
theorem autoCrossProductSum_eq_sum_pairs {N : ℕ} (w z : Fin N → ℝ) (k : ℤ) :
    autoCrossProductSum w z k =
      ∑ p : Fin N × Fin N, if (p.2.1 : ℤ) - (p.1.1 : ℤ) = k then
        w p.1 * w p.2 * (z p.1 - gappyMean w z) * (z p.2 - gappyMean w z) else 0 :=
  sum_validAutoLag_eq_sum_pairs k fun i j ↦
    w i * w j * (z i - gappyMean w z) * (z j - gappyMean w z)

/-- Autocovariance weight denominator `W_k = ∑_{i=I_1}^{I_2} w_i w_{i+k}` (Eq. (10)). -/
def autoPairWeightSum {N : ℕ} (w : Fin N → ℝ) (k : ℤ) : ℝ :=
  ∑ i : Fin N, if h : validAutoLag N k i.1 then
    w i * w (shiftFin i.1 k h.nonneg h.lt)
  else 0

/-- Definitional equality for `autoPairWeightSum`. -/
lemma autoPairWeightSum_def {N : ℕ} (w : Fin N → ℝ) (k : ℤ) :
    autoPairWeightSum w k =
      ∑ i : Fin N, if h : validAutoLag N k i.1 then
        w i * w (shiftFin i.1 k h.nonneg h.lt)
      else 0 := by
  unfold autoPairWeightSum
  rfl

/-- Pair-sum representation of `autoPairWeightSum`. -/
theorem autoPairWeightSum_eq_sum_pairs {N : ℕ} (w : Fin N → ℝ) (k : ℤ) :
    autoPairWeightSum w k =
      ∑ p : Fin N × Fin N, if (p.2.1 : ℤ) - (p.1.1 : ℤ) = k then w p.1 * w p.2 else 0 :=
  sum_validAutoLag_eq_sum_pairs k fun i j ↦ w i * w j

/-- Symmetry of `autoPairWeightSum`: `W_{-k} = W_k`. -/
theorem autoPairWeightSum_neg {N : ℕ} (w : Fin N → ℝ) (k : ℤ) :
    autoPairWeightSum w (-k) = autoPairWeightSum w k := by
  rw [autoPairWeightSum_eq_sum_pairs, autoPairWeightSum_eq_sum_pairs]
  refine Fintype.sum_equiv (Equiv.prodComm (Fin N) (Fin N)) _ _ fun ⟨i, j⟩ ↦ ?_
  dsimp only [Equiv.coe_prodComm, Prod.swap_prod_mk]
  by_cases h1 : (j.1 : ℤ) - (i.1 : ℤ) = -k
  · have h2 : (i.1 : ℤ) - (j.1 : ℤ) = k := by omega
    simp [h1, h2, mul_comm]
  · have h2 : ¬((i.1 : ℤ) - (j.1 : ℤ) = k) := by omega
    simp [h1, h2]

/-- Symmetry of `autoCrossProductSum`: `Z_{-k} = Z_k`. -/
theorem autoCrossProductSum_neg {N : ℕ} (w z : Fin N → ℝ) (k : ℤ) :
    autoCrossProductSum w z (-k) = autoCrossProductSum w z k := by
  rw [autoCrossProductSum_eq_sum_pairs, autoCrossProductSum_eq_sum_pairs]
  refine Fintype.sum_equiv (Equiv.prodComm (Fin N) (Fin N)) _ _ fun ⟨i, j⟩ ↦ ?_
  dsimp only [Equiv.coe_prodComm, Prod.swap_prod_mk]
  by_cases h1 : (j.1 : ℤ) - (i.1 : ℤ) = -k
  · have h2 : (i.1 : ℤ) - (j.1 : ℤ) = k := by omega
    simp only [h1, h2, ↓reduceIte]
    ring
  · have h2 : ¬((i.1 : ℤ) - (j.1 : ℤ) = k) := by omega
    simp [h1, h2]

/-- Empirical autocovariance estimator `C_k = Z_k / W_k` (Eq. (8)). -/
noncomputable def gappyAutocovariance {N : ℕ} (w z : Fin N → ℝ) (k : ℤ) : ℝ :=
  autoCrossProductSum w z k / autoPairWeightSum w k

/-- Definitional equality for `gappyAutocovariance`. -/
lemma gappyAutocovariance_def {N : ℕ} (w z : Fin N → ℝ) (k : ℤ) :
    gappyAutocovariance w z k = autoCrossProductSum w z k / autoPairWeightSum w k := by
  unfold gappyAutocovariance
  rfl

/-- Symmetry of the empirical autocovariance estimator: `C_{-k} = C_k`. -/
theorem gappyAutocovariance_neg {N : ℕ} (w z : Fin N → ℝ) (k : ℤ) :
    gappyAutocovariance w z (-k) = gappyAutocovariance w z k := by
  rw [gappyAutocovariance_def, gappyAutocovariance_def, autoCrossProductSum_neg,
    autoPairWeightSum_neg]

/-- For binary weights `w_i ∈ {0, 1}`, `W_0 = D` and `C_0 = s^2` (Section 3.2, line 648). -/
theorem gappyAutocovariance_zero_eq_gappySampleVariance {N : ℕ} {w : Fin N → ℝ}
    (hw : IsBinaryWeights w) (z : Fin N → ℝ) :
    gappyAutocovariance w z 0 = gappySampleVariance w z := by
  have hW0 : autoPairWeightSum w 0 = totalWeight w := by
    rw [autoPairWeightSum_def, totalWeight_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · have hshift : shiftFin i.1 0 h.nonneg h.lt = i := by
        ext
        simp [shiftFin]
      rw [hshift, hw.mul_self_eq]
    · exfalso
      apply h
      rw [validAutoLag_def]
      exact ⟨i.2, by omega, by omega⟩
  have hZ0 : autoCrossProductSum w z 0 = ∑ i : Fin N, w i * (z i - gappyMean w z) ^ 2 := by
    rw [autoCrossProductSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · have hshift : shiftFin i.1 0 h.nonneg h.lt = i := by
        ext
        simp [shiftFin]
      rw [hshift]
      calc w i * w i * (z i - gappyMean w z) * (z i - gappyMean w z)
          = (w i * w i) * (z i - gappyMean w z) ^ 2 := by ring
        _ = w i * (z i - gappyMean w z) ^ 2 := by rw [hw.mul_self_eq]
    · exfalso
      apply h
      rw [validAutoLag_def]
      exact ⟨i.2, by omega, by omega⟩
  rw [gappyAutocovariance_def, hZ0, hW0, gappySampleVariance_eq_div]

/-- Algebraic expansion of `C_k` used to compute its expectation (Appendix B, Eqs. (56)–(58)). -/
theorem gappyAutocovariance_eq_expand {N : ℕ} (w z : Fin N → ℝ) (k : ℤ)
    (hD : totalWeight w ≠ 0) (hWk : autoPairWeightSum w k ≠ 0) :
    gappyAutocovariance w z k =
      (autoPairWeightSum w k)⁻¹ *
        (∑ i : Fin N, if h : validAutoLag N k i.1 then
          w i * w (shiftFin i.1 k h.nonneg h.lt) * z i * z (shiftFin i.1 k h.nonneg h.lt) else 0) -
      (totalWeight w * autoPairWeightSum w k)⁻¹ *
        (∑ i : Fin N, ∑ j : Fin N, if h : validAutoLag N k i.1 then
          w i * w (shiftFin i.1 k h.nonneg h.lt) * w j *
            (z i + z (shiftFin i.1 k h.nonneg h.lt)) * z j else 0) +
      (totalWeight w ^ 2)⁻¹ *
        (∑ i : Fin N, ∑ j : Fin N, w i * w j * z i * z j) := by
  set D := totalWeight w
  set Wk := autoPairWeightSum w k
  set mbar := gappyMean w z
  have hZk : autoCrossProductSum w z k =
      (∑ i : Fin N, if h : validAutoLag N k i.1 then
        w i * w (shiftFin i.1 k h.nonneg h.lt) * z i * z (shiftFin i.1 k h.nonneg h.lt) else 0) -
      mbar * (∑ i : Fin N, if h : validAutoLag N k i.1 then
        w i * w (shiftFin i.1 k h.nonneg h.lt) * (z i + z (shiftFin i.1 k h.nonneg h.lt)) else 0) +
      Wk * mbar ^ 2 := by
    have hZk0 : autoCrossProductSum w z k =
        ∑ i : Fin N, if h : validAutoLag N k i.1 then
          w i * w (shiftFin i.1 k h.nonneg h.lt) *
            (z i - mbar) * (z (shiftFin i.1 k h.nonneg h.lt) - mbar)
        else 0 := rfl
    have hsplit : ∀ i : Fin N,
        (if h : validAutoLag N k i.1 then
          w i * w (shiftFin i.1 k h.nonneg h.lt) *
            (z i - mbar) * (z (shiftFin i.1 k h.nonneg h.lt) - mbar) else 0) =
        (if h : validAutoLag N k i.1 then
          w i * w (shiftFin i.1 k h.nonneg h.lt) * z i * z (shiftFin i.1 k h.nonneg h.lt) else 0) -
        mbar * (if h : validAutoLag N k i.1 then
          w i * w (shiftFin i.1 k h.nonneg h.lt) *
            (z i + z (shiftFin i.1 k h.nonneg h.lt)) else 0) +
        (if h : validAutoLag N k i.1 then
          w i * w (shiftFin i.1 k h.nonneg h.lt) else 0) * mbar ^ 2 := by
      intro i
      split_ifs <;> ring
    rw [hZk0]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    rfl
  have hcross : mbar * (∑ i : Fin N, if h : validAutoLag N k i.1 then
        w i * w (shiftFin i.1 k h.nonneg h.lt) * (z i + z (shiftFin i.1 k h.nonneg h.lt)) else 0) =
      D⁻¹ * (∑ i : Fin N, ∑ j : Fin N, if h : validAutoLag N k i.1 then
        w i * w (shiftFin i.1 k h.nonneg h.lt) * w j *
          (z i + z (shiftFin i.1 k h.nonneg h.lt)) * z j else 0) := by
    have hmbar : mbar = D⁻¹ * ∑ j : Fin N, w j * z j := rfl
    rw [hmbar, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hsq : mbar ^ 2 = (D ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, w i * w j * z i * z j := by
    have hmbar : mbar = D⁻¹ * ∑ i : Fin N, w i * z i := rfl
    have hprod : (∑ i : Fin N, w i * z i) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, w i * w j * z i * z j := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmbar, mul_pow, inv_pow, hprod]
  rw [gappyAutocovariance_def, div_eq_inv_mul, hZk, hcross, hsq]
  change Wk⁻¹ * (_ - _ + Wk * _) = _
  field_simp [hD, hWk]

/-- Cross-covariance numerator
`Z_{xy,k} = ∑_{i=I_1}^{I_2} w_{x,i} w_{y,i+k} (z_{x,i} - \bar{z}_x)(z_{y,i+k} - \bar{z}_y)`
(Eq. (17)). -/
noncomputable def crossProductSum {N_x N_y : ℕ}
    (w_x z_x : Fin N_x → ℝ) (w_y z_y : Fin N_y → ℝ) (k : ℤ) : ℝ :=
  ∑ i : Fin N_x, if h : validCrossLag N_x N_y k i.1 then
    w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) *
      (z_x i - gappyMean w_x z_x) * (z_y (shiftFin i.1 k h.nonneg h.lt) - gappyMean w_y z_y)
  else 0

/-- Definitional equality for `crossProductSum`. -/
lemma crossProductSum_def {N_x N_y : ℕ} (w_x z_x : Fin N_x → ℝ) (w_y z_y : Fin N_y → ℝ) (k : ℤ) :
    crossProductSum w_x z_x w_y z_y k =
      ∑ i : Fin N_x, if h : validCrossLag N_x N_y k i.1 then
        w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) *
          (z_x i - gappyMean w_x z_x) * (z_y (shiftFin i.1 k h.nonneg h.lt) - gappyMean w_y z_y)
      else 0 := by
  unfold crossProductSum
  rfl

/-- Pair-sum representation of `crossProductSum`. -/
theorem crossProductSum_eq_sum_pairs {N_x N_y : ℕ}
    (w_x z_x : Fin N_x → ℝ) (w_y z_y : Fin N_y → ℝ) (k : ℤ) :
    crossProductSum w_x z_x w_y z_y k =
      ∑ p : Fin N_x × Fin N_y, if (p.2.1 : ℤ) - (p.1.1 : ℤ) = k then
        w_x p.1 * w_y p.2 * (z_x p.1 - gappyMean w_x z_x) * (z_y p.2 - gappyMean w_y z_y) else 0 :=
  sum_validCrossLag_eq_sum_pairs k fun i j ↦
    w_x i * w_y j * (z_x i - gappyMean w_x z_x) * (z_y j - gappyMean w_y z_y)

/-- Cross-covariance weight denominator `W_{xy,k} = ∑_{i=I_1}^{I_2} w_{x,i} w_{y,i+k}`
(Eq. (18)). -/
def crossPairWeightSum {N_x N_y : ℕ} (w_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (k : ℤ) : ℝ :=
  ∑ i : Fin N_x, if h : validCrossLag N_x N_y k i.1 then
    w_x i * w_y (shiftFin i.1 k h.nonneg h.lt)
  else 0

/-- Definitional equality for `crossPairWeightSum`. -/
lemma crossPairWeightSum_def {N_x N_y : ℕ} (w_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (k : ℤ) :
    crossPairWeightSum w_x w_y k =
      ∑ i : Fin N_x, if h : validCrossLag N_x N_y k i.1 then
        w_x i * w_y (shiftFin i.1 k h.nonneg h.lt)
      else 0 := by
  unfold crossPairWeightSum
  rfl

/-- Pair-sum representation of `crossPairWeightSum`. -/
theorem crossPairWeightSum_eq_sum_pairs {N_x N_y : ℕ}
    (w_x : Fin N_x → ℝ) (w_y : Fin N_y → ℝ) (k : ℤ) :
    crossPairWeightSum w_x w_y k =
      ∑ p : Fin N_x × Fin N_y, if (p.2.1 : ℤ) - (p.1.1 : ℤ) = k then w_x p.1 * w_y p.2 else 0 :=
  sum_validCrossLag_eq_sum_pairs k fun i j ↦ w_x i * w_y j

/-- Empirical cross-covariance estimator `C_{xy,k} = Z_{xy,k} / W_{xy,k}` (Eq. (16)). -/
noncomputable def gappyCrossCovariance {N_x N_y : ℕ}
    (w_x z_x : Fin N_x → ℝ) (w_y z_y : Fin N_y → ℝ) (k : ℤ) : ℝ :=
  crossProductSum w_x z_x w_y z_y k / crossPairWeightSum w_x w_y k

/-- Definitional equality for `gappyCrossCovariance`. -/
lemma gappyCrossCovariance_def {N_x N_y : ℕ}
    (w_x z_x : Fin N_x → ℝ) (w_y z_y : Fin N_y → ℝ) (k : ℤ) :
    gappyCrossCovariance w_x z_x w_y z_y k =
      crossProductSum w_x z_x w_y z_y k / crossPairWeightSum w_x w_y k := by
  unfold gappyCrossCovariance
  rfl

/-- Algebraic expansion of `C_{xy,k}` used to compute its expectation
(Appendix C, Eqs. (62)–(64)). -/
theorem gappyCrossCovariance_eq_expand {N_x N_y : ℕ}
    (w_x z_x : Fin N_x → ℝ) (w_y z_y : Fin N_y → ℝ) (k : ℤ)
    (hDx : totalWeight w_x ≠ 0) (hDy : totalWeight w_y ≠ 0)
    (hWk : crossPairWeightSum w_x w_y k ≠ 0) :
    gappyCrossCovariance w_x z_x w_y z_y k =
      (crossPairWeightSum w_x w_y k)⁻¹ *
        (∑ i : Fin N_x, if h : validCrossLag N_x N_y k i.1 then
          w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) *
            z_x i * z_y (shiftFin i.1 k h.nonneg h.lt) else 0) -
      (totalWeight w_y * crossPairWeightSum w_x w_y k)⁻¹ *
        (∑ i : Fin N_x, ∑ j : Fin N_y, if h : validCrossLag N_x N_y k i.1 then
          w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) * w_y j * z_x i * z_y j else 0) -
      (totalWeight w_x * crossPairWeightSum w_x w_y k)⁻¹ *
        (∑ i : Fin N_x, ∑ j : Fin N_x, if h : validCrossLag N_x N_y k i.1 then
          w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) * w_x j *
            z_y (shiftFin i.1 k h.nonneg h.lt) * z_x j else 0) +
      (totalWeight w_x * totalWeight w_y)⁻¹ *
        (∑ i : Fin N_x, ∑ j : Fin N_y, w_x i * w_y j * z_x i * z_y j) := by
  set Dx := totalWeight w_x
  set Dy := totalWeight w_y
  set Wk := crossPairWeightSum w_x w_y k
  set mx := gappyMean w_x z_x
  set my := gappyMean w_y z_y
  have hZk : crossProductSum w_x z_x w_y z_y k =
      (∑ i : Fin N_x, if h : validCrossLag N_x N_y k i.1 then
        w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) *
          z_x i * z_y (shiftFin i.1 k h.nonneg h.lt) else 0) -
      my * (∑ i : Fin N_x, if h : validCrossLag N_x N_y k i.1 then
        w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) * z_x i else 0) -
      mx * (∑ i : Fin N_x, if h : validCrossLag N_x N_y k i.1 then
        w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) * z_y (shiftFin i.1 k h.nonneg h.lt) else 0) +
      Wk * (mx * my) := by
    have hZk0 : crossProductSum w_x z_x w_y z_y k =
        ∑ i : Fin N_x, if h : validCrossLag N_x N_y k i.1 then
          w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) *
            (z_x i - mx) * (z_y (shiftFin i.1 k h.nonneg h.lt) - my)
        else 0 := rfl
    have hsplit : ∀ i : Fin N_x,
        (if h : validCrossLag N_x N_y k i.1 then
          w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) *
            (z_x i - mx) * (z_y (shiftFin i.1 k h.nonneg h.lt) - my) else 0) =
        (if h : validCrossLag N_x N_y k i.1 then
          w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) *
            z_x i * z_y (shiftFin i.1 k h.nonneg h.lt) else 0) -
        my * (if h : validCrossLag N_x N_y k i.1 then
          w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) * z_x i else 0) -
        mx * (if h : validCrossLag N_x N_y k i.1 then
          w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) * z_y (shiftFin i.1 k h.nonneg h.lt) else 0) +
        (if h : validCrossLag N_x N_y k i.1 then
          w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) else 0) * (mx * my) := by
      intro i
      split_ifs <;> ring
    rw [hZk0]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    rfl
  have h1 : my * (∑ i : Fin N_x, if h : validCrossLag N_x N_y k i.1 then
        w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) * z_x i else 0) =
      Dy⁻¹ * (∑ i : Fin N_x, ∑ j : Fin N_y, if h : validCrossLag N_x N_y k i.1 then
        w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) * w_y j * z_x i * z_y j else 0) := by
    have hmy : my = Dy⁻¹ * ∑ j : Fin N_y, w_y j * z_y j := rfl
    rw [hmy, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have h2 : mx * (∑ i : Fin N_x, if h : validCrossLag N_x N_y k i.1 then
        w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) * z_y (shiftFin i.1 k h.nonneg h.lt) else 0) =
      Dx⁻¹ * (∑ i : Fin N_x, ∑ j : Fin N_x, if h : validCrossLag N_x N_y k i.1 then
        w_x i * w_y (shiftFin i.1 k h.nonneg h.lt) * w_x j *
          z_y (shiftFin i.1 k h.nonneg h.lt) * z_x j else 0) := by
    have hmx : mx = Dx⁻¹ * ∑ j : Fin N_x, w_x j * z_x j := rfl
    rw [hmx, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have h3 : mx * my =
      (Dx * Dy)⁻¹ * ∑ i : Fin N_x, ∑ j : Fin N_y, w_x i * w_y j * z_x i * z_y j := by
    have hmx : mx = Dx⁻¹ * ∑ i : Fin N_x, w_x i * z_x i := rfl
    have hmy : my = Dy⁻¹ * ∑ j : Fin N_y, w_y j * z_y j := rfl
    have hprod : (∑ i : Fin N_x, w_x i * z_x i) * (∑ j : Fin N_y, w_y j * z_y j) =
        ∑ i : Fin N_x, ∑ j : Fin N_y, w_x i * w_y j * z_x i * z_y j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmx, hmy]
    calc (Dx⁻¹ * ∑ i : Fin N_x, w_x i * z_x i) * (Dy⁻¹ * ∑ j : Fin N_y, w_y j * z_y j)
        = (Dx * Dy)⁻¹ * ((∑ i : Fin N_x, w_x i * z_x i) * (∑ j : Fin N_y, w_y j * z_y j)) := by
          rw [mul_inv_rev]
          ring
      _ = (Dx * Dy)⁻¹ * ∑ i : Fin N_x, ∑ j : Fin N_y, w_x i * w_y j * z_x i * z_y j := by
          rw [hprod]
  rw [gappyCrossCovariance_def, div_eq_inv_mul, hZk, h1, h2, h3]
  change Wk⁻¹ * (_ - _ - _ + Wk * _) = _
  field_simp [hDx, hDy, hWk]

end Covariance

/-! ### Empirical power spectral density and cross-spectral density -/

section PowerSpectralDensity

/-- Empirical power spectral density `S_j = Δτ ∑_{k = K₁}^{K₂} C_k exp(-2π i f_j τ_k)`
at frequency index `j : ℤ` on a lag window `Icc K₁ K₂` of `K = K₂ - K₁ + 1` lags, where
`τ_k = k Δτ` and `f_j = j / (K Δτ)` (Eqs. (13)–(14), (21)–(22); note `f_j τ_k = j k / K`). -/
noncomputable def spectralDensityFromCov (dt : ℝ) (K₁ K₂ : ℤ) (C : ℤ → ℝ) (j : ℤ) : ℂ :=
  let K : ℤ := K₂ - K₁ + 1
  (dt : ℂ) * ∑ k ∈ Finset.Icc K₁ K₂,
    (C k : ℂ) * Complex.exp (-2 * ↑Real.pi * Complex.I * ((j * k : ℤ) : ℂ) / (K : ℂ))

/-- Definitional equality for `spectralDensityFromCov`. -/
lemma spectralDensityFromCov_def (dt : ℝ) (K₁ K₂ : ℤ) (C : ℤ → ℝ) (j : ℤ) :
    spectralDensityFromCov dt K₁ K₂ C j =
      (dt : ℂ) * ∑ k ∈ Finset.Icc K₁ K₂,
        (C k : ℂ) * Complex.exp
          (-2 * ↑Real.pi * Complex.I * ((j * k : ℤ) : ℂ) / ((K₂ - K₁ + 1 : ℤ) : ℂ)) := by
  unfold spectralDensityFromCov
  rfl

/-- Empirical power spectral density `S_j` from gappy observations `(w, z)` on the symmetric lag
window `[-⌊K/2⌋, ⌊(K-1)/2⌋]` (Eqs. (13)–(14)). -/
noncomputable def gappyPSD {N : ℕ} (dt : ℝ) (K : ℕ) (w z : Fin N → ℝ) (j : ℤ) : ℂ :=
  spectralDensityFromCov dt (-((K / 2 : ℕ) : ℤ)) (((K - 1) / 2 : ℕ) : ℤ)
    (gappyAutocovariance w z) j

/-- Definitional equality for `gappyPSD`. -/
lemma gappyPSD_def {N : ℕ} (dt : ℝ) (K : ℕ) (w z : Fin N → ℝ) (j : ℤ) :
    gappyPSD dt K w z j =
      spectralDensityFromCov dt (-((K / 2 : ℕ) : ℤ)) (((K - 1) / 2 : ℕ) : ℤ)
        (gappyAutocovariance w z) j := by
  unfold gappyPSD
  rfl

/-- Empirical cross-power spectral density `S_{xy,j}` from gappy observations `(w_x, z_x)` and
`(w_y, z_y)` on the lag window `[K₁, K₂]` (Eqs. (21)–(22)). -/
noncomputable def gappyCrossPSD {N_x N_y : ℕ} (dt : ℝ) (K₁ K₂ : ℤ)
    (w_x z_x : Fin N_x → ℝ) (w_y z_y : Fin N_y → ℝ) (j : ℤ) : ℂ :=
  spectralDensityFromCov dt K₁ K₂ (gappyCrossCovariance w_x z_x w_y z_y) j

/-- Definitional equality for `gappyCrossPSD`. -/
lemma gappyCrossPSD_def {N_x N_y : ℕ} (dt : ℝ) (K₁ K₂ : ℤ)
    (w_x z_x : Fin N_x → ℝ) (w_y z_y : Fin N_y → ℝ) (j : ℤ) :
    gappyCrossPSD dt K₁ K₂ w_x z_x w_y z_y j =
      spectralDensityFromCov dt K₁ K₂ (gappyCrossCovariance w_x z_x w_y z_y) j := by
  unfold gappyCrossPSD
  rfl

end PowerSpectralDensity

end Papers.arxiv_2304_13997
