module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qu Luo, Zilong Liu, Gaojie Chen, Pei Xiao,
   "Enhancing Signal Space Diversity for SCMA Over Rayleigh Fading Channels", arXiv:2308.13330
   (v1), https://arxiv.org/abs/2308.13330v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Gaussian.CraigIntegral
public import Papers.arxiv_2308_13330.SystemModel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Pairwise Error Probability, Taricco–Biglieri Bounds, and ABER Union Bound of SSD-SCMA

Formalizes downlink `SSD-SCMA` error-performance analysis (`arXiv:2308.13330v1`,
Section II-C Eq. (6) and Section III-B Eqs. (13)–(20)):
1. Element-wise metrics `pairElemDist`, `pairElemSnr`, `pairActiveCoords`, `pairDiversityOrder`,
   `pairDeltaCoord`, `pairDeltaMin`.
2. Conditional/unconditional PEP `condPairwiseErrorProb`, `pairwiseErrorProb`, Craig integral
   Eq. (14), AWGN ML equivalence `condPairwiseErrorProb_eq_mlPairwiseErrorProb`, and Eq. (6)
   normalization (`integral_mpaLikelihood_eq_one` vs. `not_integral_paperMpaLikelihood_eq_one`).
3. Repaired Taricco–Biglieri & Chernoff bounds, `pairCodingGain`, global bound, high-SNR limits,
   and Case-1 source-note repairs (`paperPepUpperBoundEq15`, `paperTariccoBiglieriB`, line 654,
   `paperPairCodingGainEq19`).
4. ABER union bound `aberUnionBound`, `aberUnionBoundLog2`, `mlDecode`, `mlBitErrorRate`, and
   `mlBitErrorRate_le_aberUnionBound`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped Topology ENNReal NNReal BigOperators

namespace Papers.arxiv_2308_13330

/-! ### 1. Element-Wise Distance, Normalized SNR, Active Support, and Diversity Order -/
section PairMetrics
variable {K J N M : ℕ}

/-- Element-wise squared Euclidean distance `\tau_{w \to \hat{w}}(p) = |w_p - \hat{w}_p|^2`. -/
def ScmaCodebookSystem.pairElemDist (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) (p : Fin K × Bool) : ℝ := (S.iqVec m p - S.iqVec mHat p) ^ 2
/-- Definitional unfolding of `ScmaCodebookSystem.pairElemDist`. -/
theorem ScmaCodebookSystem.pairElemDist_def (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) (p : Fin K × Bool) :
    S.pairElemDist m mHat p = (S.iqVec m p - S.iqVec mHat p) ^ 2 := by rfl
/-- Coordinatewise evaluation of `ScmaCodebookSystem.pairElemDist`. -/
@[simp] theorem ScmaCodebookSystem.pairElemDist_apply (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) (p : Fin K × Bool) :
    S.pairElemDist m mHat p = (S.iqVec m p - S.iqVec mHat p) ^ 2 := by rfl
/-- Element-wise squared distance is nonnegative. -/
theorem ScmaCodebookSystem.pairElemDist_nonneg (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) (p : Fin K × Bool) : 0 ≤ S.pairElemDist m mHat p := sq_nonneg _
/-- Element-wise squared distance is symmetric in `m` and `mHat`. -/
theorem ScmaCodebookSystem.pairElemDist_comm (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) (p : Fin K × Bool) :
    S.pairElemDist m mHat p = S.pairElemDist mHat m p := by simp only [pairElemDist_def]; ring
/-- Element-wise squared distance from a message to itself vanishes. -/
theorem ScmaCodebookSystem.pairElemDist_self (S : ScmaCodebookSystem K J N M)
    (m : Fin J → Fin M) (p : Fin K × Bool) : S.pairElemDist m m p = 0 := by simp
/-- Sum of I and Q element-wise distances at resource `k` equals complex squared distance. -/
theorem ScmaCodebookSystem.pairElemDist_add_bool (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) (k : Fin K) :
    S.pairElemDist m mHat (k, false) + S.pairElemDist m mHat (k, true) =
      ‖S.superimposedComplex m k - S.superimposedComplex mHat k‖ ^ 2 := by
  simp only [pairElemDist_def, iqVec_apply, Bool.false_eq_true, ↓reduceIte]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
/-- Sum of `pairElemDist` over all `2K` coordinates equals complex squared Euclidean distance. -/
theorem ScmaCodebookSystem.sum_pairElemDist_eq (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) :
    ∑ p : Fin K × Bool, S.pairElemDist m mHat p =
      ∑ k : Fin K, ‖S.superimposedComplex m k - S.superimposedComplex mHat k‖ ^ 2 :=
  S.sum_sq_sub_iqVec m mHat

/-- Normalized per-coordinate pairwise SNR `\gamma_{w \to \hat{w}}(p) = \tau(p) / (4 N_0)`. -/
def ScmaCodebookSystem.pairElemSnr (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (m mHat : Fin J → Fin M) (p : Fin K × Bool) : ℝ :=
  S.pairElemDist m mHat p / (4 * N0)
/-- Definitional unfolding of `ScmaCodebookSystem.pairElemSnr`. -/
theorem ScmaCodebookSystem.pairElemSnr_def (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (m mHat : Fin J → Fin M) (p : Fin K × Bool) :
    S.pairElemSnr N0 m mHat p = S.pairElemDist m mHat p / (4 * N0) := by rfl
/-- Coordinatewise evaluation of `ScmaCodebookSystem.pairElemSnr`. -/
@[simp] theorem ScmaCodebookSystem.pairElemSnr_apply (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (m mHat : Fin J → Fin M) (p : Fin K × Bool) :
    S.pairElemSnr N0 m mHat p = S.pairElemDist m mHat p / (4 * N0) := by rfl
/-- Normalized per-coordinate SNR is nonnegative whenever `0 ≤ N0`. -/
theorem ScmaCodebookSystem.pairElemSnr_nonneg (S : ScmaCodebookSystem K J N M)
    {N0 : ℝ} (hN0 : 0 ≤ N0) (m mHat : Fin J → Fin M) (p : Fin K × Bool) :
    0 ≤ S.pairElemSnr N0 m mHat p := div_nonneg (S.pairElemDist_nonneg m mHat p) (by linarith)
/-- Normalized per-coordinate SNR is symmetric in `m` and `mHat`. -/
theorem ScmaCodebookSystem.pairElemSnr_comm (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (m mHat : Fin J → Fin M) (p : Fin K × Bool) :
    S.pairElemSnr N0 m mHat p = S.pairElemSnr N0 mHat m p := by
  simp only [pairElemSnr_def, S.pairElemDist_comm]
/-- Normalized per-coordinate SNR from a message to itself vanishes. -/
theorem ScmaCodebookSystem.pairElemSnr_self (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (m : Fin J → Fin M) (p : Fin K × Bool) : S.pairElemSnr N0 m m p = 0 := by simp

/-- Active I/Q coordinate support `\eta_{w \to \hat{w}} = \{p : \tau_{w \to \hat{w}}(p) \ne 0\}`. -/
def ScmaCodebookSystem.pairActiveCoords (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) : Finset (Fin K × Bool) :=
  Finset.univ.filter fun p ↦ S.pairElemDist m mHat p ≠ 0
/-- Definitional unfolding of `ScmaCodebookSystem.pairActiveCoords`. -/
theorem ScmaCodebookSystem.pairActiveCoords_def (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) :
    S.pairActiveCoords m mHat = Finset.univ.filter fun p ↦ S.pairElemDist m mHat p ≠ 0 := by rfl
/-- Membership characterization for `ScmaCodebookSystem.pairActiveCoords`. -/
@[simp] theorem ScmaCodebookSystem.mem_pairActiveCoords (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) (p : Fin K × Bool) :
    p ∈ S.pairActiveCoords m mHat ↔ S.pairElemDist m mHat p ≠ 0 := by simp [pairActiveCoords_def]
/-- Active coordinates have strictly positive element-wise squared distance. -/
theorem ScmaCodebookSystem.pairElemDist_pos_of_mem_pairActiveCoords
    (S : ScmaCodebookSystem K J N M) {m mHat : Fin J → Fin M} {p : Fin K × Bool}
    (hp : p ∈ S.pairActiveCoords m mHat) : 0 < S.pairElemDist m mHat p :=
  lt_of_le_of_ne (S.pairElemDist_nonneg m mHat p) ((S.mem_pairActiveCoords m mHat p).mp hp).symm
/-- Active coordinates have strictly positive normalized SNR whenever `0 < N0`. -/
theorem ScmaCodebookSystem.pairElemSnr_pos_of_mem_pairActiveCoords
    (S : ScmaCodebookSystem K J N M) {N0 : ℝ} (hN0 : 0 < N0) {m mHat : Fin J → Fin M}
    {p : Fin K × Bool} (hp : p ∈ S.pairActiveCoords m mHat) : 0 < S.pairElemSnr N0 m mHat p :=
  div_pos (S.pairElemDist_pos_of_mem_pairActiveCoords hp) (by linarith)
/-- Inactive coordinates have zero element-wise squared distance. -/
theorem ScmaCodebookSystem.pairElemDist_eq_zero_of_notMem_pairActiveCoords
    (S : ScmaCodebookSystem K J N M) {m mHat : Fin J → Fin M} {p : Fin K × Bool}
    (hp : p ∉ S.pairActiveCoords m mHat) : S.pairElemDist m mHat p = 0 := by
  simpa [pairActiveCoords_def] using hp
/-- Inactive coordinates have zero normalized SNR. -/
theorem ScmaCodebookSystem.pairElemSnr_eq_zero_of_notMem_pairActiveCoords
    (S : ScmaCodebookSystem K J N M) (N0 : ℝ) {m mHat : Fin J → Fin M} {p : Fin K × Bool}
    (hp : p ∉ S.pairActiveCoords m mHat) : S.pairElemSnr N0 m mHat p = 0 := by
  rw [pairElemSnr_def, S.pairElemDist_eq_zero_of_notMem_pairActiveCoords hp, zero_div]
/-- Active coordinate support is symmetric in `m` and `mHat`. -/
theorem ScmaCodebookSystem.pairActiveCoords_comm (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) : S.pairActiveCoords m mHat = S.pairActiveCoords mHat m := by
  ext p; simp only [mem_pairActiveCoords, S.pairElemDist_comm]

/-- Pairwise diversity order `G_{w \to \hat{w}} = |\eta_{w \to \hat{w}}|`. -/
def ScmaCodebookSystem.pairDiversityOrder (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) : ℕ := (S.pairActiveCoords m mHat).card
/-- Definitional unfolding of `ScmaCodebookSystem.pairDiversityOrder`. -/
theorem ScmaCodebookSystem.pairDiversityOrder_def (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) :
    S.pairDiversityOrder m mHat = (S.pairActiveCoords m mHat).card := by rfl
/-- Pairwise diversity order is positive iff the active support is nonempty. -/
theorem ScmaCodebookSystem.pairDiversityOrder_pos_iff (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) :
    0 < S.pairDiversityOrder m mHat ↔ (S.pairActiveCoords m mHat).Nonempty := Finset.card_pos
/-- Pairwise diversity order is bounded above by `2 * K`. -/
theorem ScmaCodebookSystem.pairDiversityOrder_le_two_mul_K (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) : S.pairDiversityOrder m mHat ≤ 2 * K :=
  (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_prod, Fintype.card_bool, mul_comm])
/-- Pairwise diversity order is symmetric in `m` and `mHat`. -/
theorem ScmaCodebookSystem.pairDiversityOrder_comm (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) : S.pairDiversityOrder m mHat = S.pairDiversityOrder mHat m := by
  simp only [pairDiversityOrder_def, S.pairActiveCoords_comm]

/-- Per-coordinate Taricco–Biglieri weight `\delta_p = \gamma_p / (1 + \gamma_p)`. -/
def ScmaCodebookSystem.pairDeltaCoord (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (m mHat : Fin J → Fin M) (p : Fin K × Bool) : ℝ :=
  S.pairElemSnr N0 m mHat p / (1 + S.pairElemSnr N0 m mHat p)
/-- Definitional unfolding of `ScmaCodebookSystem.pairDeltaCoord`. -/
theorem ScmaCodebookSystem.pairDeltaCoord_def (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (m mHat : Fin J → Fin M) (p : Fin K × Bool) :
    S.pairDeltaCoord N0 m mHat p =
      S.pairElemSnr N0 m mHat p / (1 + S.pairElemSnr N0 m mHat p) := by rfl
/-- Coordinatewise evaluation of `ScmaCodebookSystem.pairDeltaCoord`. -/
@[simp] theorem ScmaCodebookSystem.pairDeltaCoord_apply (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (m mHat : Fin J → Fin M) (p : Fin K × Bool) :
    S.pairDeltaCoord N0 m mHat p =
      S.pairElemSnr N0 m mHat p / (1 + S.pairElemSnr N0 m mHat p) := by rfl
/-- `pairDeltaCoord` is nonnegative whenever `0 ≤ N0`. -/
theorem ScmaCodebookSystem.pairDeltaCoord_nonneg (S : ScmaCodebookSystem K J N M)
    {N0 : ℝ} (hN0 : 0 ≤ N0) (m mHat : Fin J → Fin M) (p : Fin K × Bool) :
    0 ≤ S.pairDeltaCoord N0 m mHat p :=
  div_nonneg (S.pairElemSnr_nonneg hN0 m mHat p) (by linarith [S.pairElemSnr_nonneg hN0 m mHat p])
/-- `pairDeltaCoord` is strictly positive on active coordinates whenever `0 < N0`. -/
theorem ScmaCodebookSystem.pairDeltaCoord_pos (S : ScmaCodebookSystem K J N M)
    {N0 : ℝ} (hN0 : 0 < N0) {m mHat : Fin J → Fin M} {p : Fin K × Bool}
    (hp : p ∈ S.pairActiveCoords m mHat) : 0 < S.pairDeltaCoord N0 m mHat p :=
  div_pos (S.pairElemSnr_pos_of_mem_pairActiveCoords hN0 hp)
    (by linarith [S.pairElemSnr_pos_of_mem_pairActiveCoords hN0 hp])
/-- `pairDeltaCoord` is strictly less than `1` whenever `0 ≤ N0`. -/
theorem ScmaCodebookSystem.pairDeltaCoord_lt_one (S : ScmaCodebookSystem K J N M)
    {N0 : ℝ} (hN0 : 0 ≤ N0) (m mHat : Fin J → Fin M) (p : Fin K × Bool) :
    S.pairDeltaCoord N0 m mHat p < 1 := by
  have hγ := S.pairElemSnr_nonneg hN0 m mHat p
  rw [pairDeltaCoord_def, div_lt_one (by linarith)]; linarith

/-- Minimum active-coordinate Taricco–Biglieri weight `\delta_{\min} = \min_{p\in\eta} \delta_p`. -/
def ScmaCodebookSystem.pairDeltaMin (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (m mHat : Fin J → Fin M) (h : (S.pairActiveCoords m mHat).Nonempty) : ℝ :=
  (S.pairActiveCoords m mHat).inf' h (S.pairDeltaCoord N0 m mHat)
/-- Definitional unfolding of `ScmaCodebookSystem.pairDeltaMin`. -/
theorem ScmaCodebookSystem.pairDeltaMin_def (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (m mHat : Fin J → Fin M) (h : (S.pairActiveCoords m mHat).Nonempty) :
    S.pairDeltaMin N0 m mHat h =
      (S.pairActiveCoords m mHat).inf' h (S.pairDeltaCoord N0 m mHat) := by rfl
/-- `pairDeltaMin` is nonnegative whenever `0 ≤ N0`. -/
theorem ScmaCodebookSystem.pairDeltaMin_nonneg (S : ScmaCodebookSystem K J N M)
    {N0 : ℝ} (hN0 : 0 ≤ N0) (m mHat : Fin J → Fin M)
    (h : (S.pairActiveCoords m mHat).Nonempty) : 0 ≤ S.pairDeltaMin N0 m mHat h :=
  Finset.le_inf' h _ fun p _ ↦ S.pairDeltaCoord_nonneg hN0 m mHat p
/-- `pairDeltaMin` is strictly positive whenever `0 < N0`. -/
theorem ScmaCodebookSystem.pairDeltaMin_pos (S : ScmaCodebookSystem K J N M)
    {N0 : ℝ} (hN0 : 0 < N0) (m mHat : Fin J → Fin M)
    (h : (S.pairActiveCoords m mHat).Nonempty) : 0 < S.pairDeltaMin N0 m mHat h :=
  (Finset.lt_inf'_iff h).mpr fun _ hp ↦ S.pairDeltaCoord_pos hN0 hp
/-- `pairDeltaMin` is strictly less than `1` whenever `0 ≤ N0`. -/
theorem ScmaCodebookSystem.pairDeltaMin_lt_one (S : ScmaCodebookSystem K J N M)
    {N0 : ℝ} (hN0 : 0 ≤ N0) (m mHat : Fin J → Fin M)
    (h : (S.pairActiveCoords m mHat).Nonempty) : S.pairDeltaMin N0 m mHat h < 1 := by
  obtain ⟨p₀, hp₀⟩ := h
  exact (Finset.inf'_le (S.pairDeltaCoord N0 m mHat) hp₀).trans_lt
    (S.pairDeltaCoord_lt_one hN0 m mHat p₀)
/-- `pairDeltaMin` is at most `1` whenever `0 ≤ N0`. -/
theorem ScmaCodebookSystem.pairDeltaMin_le_one (S : ScmaCodebookSystem K J N M)
    {N0 : ℝ} (hN0 : 0 ≤ N0) (m mHat : Fin J → Fin M)
    (h : (S.pairActiveCoords m mHat).Nonempty) : S.pairDeltaMin N0 m mHat h ≤ 1 :=
  (S.pairDeltaMin_lt_one hN0 m mHat h).le

end PairMetrics

/-! ### 2. Conditional and Unconditional Pairwise Error Probability (Eqs. (13)–(14), Eq. (6)) -/
section PairwiseErrorProbability
variable {K J N M : ℕ}

/-- Conditional PEP `\Pr\{w \to \hat{w} \mid H\}` given squared Rayleigh gains `s` (Eq. (13)). -/
def ScmaCodebookSystem.condPairwiseErrorProb (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s : Fin K × Bool → ℝ) (m mHat : Fin J → Fin M) : ℝ :=
  ProbabilityTheory.gaussianQ
    (Real.sqrt ((∑ p : Fin K × Bool, s p * S.pairElemDist m mHat p) / (2 * N0)))
/-- Definitional unfolding of `ScmaCodebookSystem.condPairwiseErrorProb`. -/
theorem ScmaCodebookSystem.condPairwiseErrorProb_def (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s : Fin K × Bool → ℝ) (m mHat : Fin J → Fin M) :
    S.condPairwiseErrorProb N0 s m mHat = ProbabilityTheory.gaussianQ
      (Real.sqrt ((∑ p : Fin K × Bool, s p * S.pairElemDist m mHat p) / (2 * N0))) := by rfl
/-- Evaluation of `ScmaCodebookSystem.condPairwiseErrorProb`. -/
@[simp] theorem ScmaCodebookSystem.condPairwiseErrorProb_apply (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s : Fin K × Bool → ℝ) (m mHat : Fin J → Fin M) :
    S.condPairwiseErrorProb N0 s m mHat = ProbabilityTheory.gaussianQ
      (Real.sqrt ((∑ p : Fin K × Bool, s p * S.pairElemDist m mHat p) / (2 * N0))) := by rfl
/-- Conditional pairwise error probability is strictly positive. -/
theorem ScmaCodebookSystem.condPairwiseErrorProb_pos (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s : Fin K × Bool → ℝ) (m mHat : Fin J → Fin M) :
    0 < S.condPairwiseErrorProb N0 s m mHat := ProbabilityTheory.gaussianQ_pos _
/-- Conditional pairwise error probability is nonnegative. -/
theorem ScmaCodebookSystem.condPairwiseErrorProb_nonneg (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s : Fin K × Bool → ℝ) (m mHat : Fin J → Fin M) :
    0 ≤ S.condPairwiseErrorProb N0 s m mHat := ProbabilityTheory.gaussianQ_nonneg _
/-- Conditional pairwise error probability is at most `1 / 2`. -/
theorem ScmaCodebookSystem.condPairwiseErrorProb_le_half (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s : Fin K × Bool → ℝ) (m mHat : Fin J → Fin M) :
    S.condPairwiseErrorProb N0 s m mHat ≤ 1 / 2 :=
  (ProbabilityTheory.antitone_gaussianQ (Real.sqrt_nonneg _)).trans_eq
    ProbabilityTheory.gaussianQ_zero
/-- Craig's rational-substitution integral representation for `condPairwiseErrorProb`. -/
theorem ScmaCodebookSystem.condPairwiseErrorProb_eq_craigIntegral
    (S : ScmaCodebookSystem K J N M) {N0 : ℝ} (hN0 : 0 ≤ N0)
    {s : Fin K × Bool → ℝ} (hs : ∀ p, 0 ≤ s p) (m mHat : Fin J → Fin M) :
    S.condPairwiseErrorProb N0 s m mHat = (Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
      (t ^ 2 + 1)⁻¹ * ∏ p : Fin K × Bool,
        Real.exp (-((t ^ 2 + 1) * S.pairElemSnr N0 m mHat p * s p)) := by
  have hsum_nn : 0 ≤ (∑ p : Fin K × Bool, s p * S.pairElemDist m mHat p) / (2 * N0) :=
    div_nonneg (Finset.sum_nonneg fun p _ ↦ mul_nonneg (hs p) (S.pairElemDist_nonneg m mHat p))
      (by linarith)
  rw [condPairwiseErrorProb_def,
    ProbabilityTheory.gaussianQ_eq_rationalCraigIntegral (Real.sqrt_nonneg _), Real.sq_sqrt hsum_nn]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hexp_arg :
      -((∑ p : Fin K × Bool, s p * S.pairElemDist m mHat p) / (2 * N0) / 2) * (t ^ 2 + 1) =
        ∑ p : Fin K × Bool, -((t ^ 2 + 1) * S.pairElemSnr N0 m mHat p * s p) := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [pairElemSnr_def, div_div]; rw [show (2 : ℝ) * N0 * 2 = 4 * N0 by ring]; ring
  rw [hexp_arg, Real.exp_sum, div_eq_mul_inv, mul_comm]

/-- Unconditional Rayleigh-fading PEP `\Pr\{w \to \hat{w}\}` (Eq. (14)). -/
def ScmaCodebookSystem.pairwiseErrorProb (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (m mHat : Fin J → Fin M) : ℝ :=
  ∫ s : Fin K × Bool → ℝ, S.condPairwiseErrorProb N0 s m mHat ∂rayleighGainMeasure K
/-- Definitional unfolding of `ScmaCodebookSystem.pairwiseErrorProb`. -/
theorem ScmaCodebookSystem.pairwiseErrorProb_def (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (m mHat : Fin J → Fin M) :
    S.pairwiseErrorProb N0 m mHat =
      ∫ s : Fin K × Bool → ℝ, S.condPairwiseErrorProb N0 s m mHat ∂rayleighGainMeasure K := by rfl

private lemma integrableOn_Ioi_inv_sq_add_one :
    IntegrableOn (fun t : ℝ ↦ (t ^ 2 + 1)⁻¹) (Set.Ioi 0) := by
  simpa only [add_comm] using integrable_inv_one_add_sq.integrableOn

private lemma integrable_condPairwiseErrorProb (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (m mHat : Fin J → Fin M) :
    Integrable (fun s : Fin K × Bool → ℝ ↦ S.condPairwiseErrorProb N0 s m mHat)
      (rayleighGainMeasure K) := by
  have hcont : Continuous fun s : Fin K × Bool → ℝ ↦ S.condPairwiseErrorProb N0 s m mHat := by
    unfold ScmaCodebookSystem.condPairwiseErrorProb
    exact ProbabilityTheory.continuous_gaussianQ.comp
      (Continuous.sqrt (Continuous.div_const (by fun_prop) _))
  refine (integrable_const (1 / 2 : ℝ)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_of_nonneg (S.condPairwiseErrorProb_nonneg N0 s m mHat)]
  exact S.condPairwiseErrorProb_le_half N0 s m mHat

private lemma integrable_craigProd_prodMeasure {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ s ∂μ, ∀ i : ι, 0 ≤ s i) :
    Integrable
      (Function.uncurry fun (s : ι → ℝ) (t : ℝ) ↦
        (t ^ 2 + 1)⁻¹ * ∏ i : ι, Real.exp (-((t ^ 2 + 1) * c i * s i)))
      (μ.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  let F : (ι → ℝ) → ℝ → ℝ := fun s t ↦
    (t ^ 2 + 1)⁻¹ * ∏ i : ι, Real.exp (-((t ^ 2 + 1) * c i * s i))
  have hcont : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F
    exact (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity).mul
      (continuous_finsetProd Finset.univ fun i _ ↦ by fun_prop)
  refine ((integrable_const (1 : ℝ)).mul_prod integrableOn_Ioi_inv_sq_add_one).mono'
    hcont.aestronglyMeasurable ?_
  have hmeas : MeasurableSet {z : (ι → ℝ) × ℝ | ∀ i : ι, 0 ≤ z.1 i} := by
    rw [show {z : (ι → ℝ) × ℝ | ∀ i : ι, 0 ≤ z.1 i} =
      ⋂ i : ι, {z : (ι → ℝ) × ℝ | 0 ≤ z.1 i} by ext; simp]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (by fun_prop)
  filter_upwards [(Measure.ae_prod_iff_ae_ae hmeas).mpr
    (hμ.mono fun _ hs ↦ ae_of_all _ fun _ ↦ hs)] with p hp
  dsimp only [Function.uncurry, F]
  have hexp_le : ∏ i : ι, Real.exp (-((p.2 ^ 2 + 1) * c i * p.1 i)) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ ↦ (Real.exp_pos _).le) fun i _ ↦ Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by positivity) (hc i)) (hp i)))
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))]
  simpa only [one_mul, mul_comm (p.2 ^ 2 + 1)⁻¹] using
    mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ (p.2 ^ 2 + 1)⁻¹)

/-- Craig's rational-substitution integral representation for `pairwiseErrorProb` (Eq. (14)). -/
theorem ScmaCodebookSystem.pairwiseErrorProb_eq_craigIntegral
    (S : ScmaCodebookSystem K J N M) {N0 : ℝ} (hN0 : 0 ≤ N0) (m mHat : Fin J → Fin M) :
    S.pairwiseErrorProb N0 m mHat = (Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
      (t ^ 2 + 1)⁻¹ * ∏ p : Fin K × Bool, (1 + S.pairElemSnr N0 m mHat p * (t ^ 2 + 1))⁻¹ := by
  rw [pairwiseErrorProb_def]
  have hae : ∀ᵐ s ∂rayleighGainMeasure K, S.condPairwiseErrorProb N0 s m mHat =
      (Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), (t ^ 2 + 1)⁻¹ *
        ∏ p : Fin K × Bool, Real.exp (-((t ^ 2 + 1) * S.pairElemSnr N0 m mHat p * s p)) :=
    (ae_nonneg_rayleighGainMeasure K).mono fun _ hs ↦
      S.condPairwiseErrorProb_eq_craigIntegral hN0 hs m mHat
  rw [integral_congr_ae hae, integral_const_mul]; congr 1
  rw [MeasureTheory.integral_integral_swap (integrable_craigProd_prodMeasure
    (S.pairElemSnr N0 m mHat) (S.pairElemSnr_nonneg hN0 m mHat)
    (rayleighGainMeasure K) (ae_nonneg_rayleighGainMeasure K))]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [integral_const_mul]; congr 1
  change ∫ s : Fin K × Bool → ℝ,
      (∏ p : Fin K × Bool, Real.exp (-(((t ^ 2 + 1) * S.pairElemSnr N0 m mHat p) * s p)))
      ∂rayleighGainMeasure K = _
  rw [integral_prod_exp_neg_mul_rayleighGainMeasure
    (fun p ↦ (t ^ 2 + 1) * S.pairElemSnr N0 m mHat p)
    (fun p ↦ mul_nonneg (by positivity) (S.pairElemSnr_nonneg hN0 m mHat p))]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [mul_comm (t ^ 2 + 1)]

/-- Active-coordinate product reduction of `∏ p, (1 + γ_p * c)⁻¹`. -/
theorem ScmaCodebookSystem.prod_inv_one_add_pairElemSnr_mul_eq_active
    (S : ScmaCodebookSystem K J N M) (N0 : ℝ) (m mHat : Fin J → Fin M) (c : ℝ) :
    (∏ p : Fin K × Bool, (1 + S.pairElemSnr N0 m mHat p * c)⁻¹) =
      ∏ p ∈ S.pairActiveCoords m mHat, (1 + S.pairElemSnr N0 m mHat p * c)⁻¹ := by
  symm; refine Finset.prod_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
  rw [S.pairElemSnr_eq_zero_of_notMem_pairActiveCoords N0 hp, zero_mul, add_zero, inv_one]

/-- Craig's integral representation for `pairwiseErrorProb` restricted to active coordinates. -/
theorem ScmaCodebookSystem.pairwiseErrorProb_eq_craigIntegral_active
    (S : ScmaCodebookSystem K J N M) {N0 : ℝ} (hN0 : 0 ≤ N0) (m mHat : Fin J → Fin M) :
    S.pairwiseErrorProb N0 m mHat = (Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), (t ^ 2 + 1)⁻¹ *
      ∏ p ∈ S.pairActiveCoords m mHat, (1 + S.pairElemSnr N0 m mHat p * (t ^ 2 + 1))⁻¹ := by
  rw [S.pairwiseErrorProb_eq_craigIntegral hN0 m mHat]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [S.prod_inv_one_add_pairElemSnr_mul_eq_active N0 m mHat (t ^ 2 + 1)]

/-- Unconditional pairwise error probability is strictly positive. -/
theorem ScmaCodebookSystem.pairwiseErrorProb_pos (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (m mHat : Fin J → Fin M) : 0 < S.pairwiseErrorProb N0 m mHat := by
  have hsupp : Function.support (fun s ↦ S.condPairwiseErrorProb N0 s m mHat) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun s ↦ (S.condPairwiseErrorProb_pos N0 s m mHat).ne'
  rw [pairwiseErrorProb_def, MeasureTheory.integral_pos_iff_support_of_nonneg
    (fun s ↦ S.condPairwiseErrorProb_nonneg N0 s m mHat)
    (integrable_condPairwiseErrorProb S N0 m mHat), hsupp, measure_univ]
  exact zero_lt_one

/-- Unconditional pairwise error probability is nonnegative. -/
theorem ScmaCodebookSystem.pairwiseErrorProb_nonneg (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (m mHat : Fin J → Fin M) : 0 ≤ S.pairwiseErrorProb N0 m mHat :=
  (S.pairwiseErrorProb_pos N0 m mHat).le

/-- Unconditional pairwise error probability is at most `1 / 2`. -/
theorem ScmaCodebookSystem.pairwiseErrorProb_le_half (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (m mHat : Fin J → Fin M) : S.pairwiseErrorProb N0 m mHat ≤ 1 / 2 := by
  rw [pairwiseErrorProb_def]
  calc ∫ s, S.condPairwiseErrorProb N0 s m mHat ∂rayleighGainMeasure K
      ≤ ∫ _s, (1 / 2 : ℝ) ∂rayleighGainMeasure K := integral_mono
        (integrable_condPairwiseErrorProb S N0 m mHat) (integrable_const _)
        fun s ↦ S.condPairwiseErrorProb_le_half N0 s m mHat
    _ = 1 / 2 := by simp

/-- Unconditional pairwise error probability is symmetric in `m` and `mHat`. -/
theorem ScmaCodebookSystem.pairwiseErrorProb_comm (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (m mHat : Fin J → Fin M) :
    S.pairwiseErrorProb N0 m mHat = S.pairwiseErrorProb N0 mHat m := by
  simp only [pairwiseErrorProb_def, condPairwiseErrorProb_def, S.pairElemDist_comm]

private lemma map_sum_mul_awgnRealMeasure {K : ℕ} (N0 : ℝ) (a : Fin K × Bool → ℝ) :
    (awgnRealMeasure K N0).map (fun n ↦ ∑ p : Fin K × Bool, a p * n p) =
      ProbabilityTheory.gaussianReal 0
        (∑ p : Fin K × Bool, NNReal.mk (a p ^ 2) (sq_nonneg _) * (N0 / 2).toNNReal) := by
  have hm : Measurable (fun n : Fin K × Bool → ℝ ↦ ∑ p : Fin K × Bool, a p * n p) := by fun_prop
  have : IsProbabilityMeasure
      ((awgnRealMeasure K N0).map (fun n ↦ ∑ p : Fin K × Bool, a p * n p)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_charFun ?_; ext t
  rw [MeasureTheory.charFun_apply_real, MeasureTheory.integral_map hm.aemeasurable (by fun_prop)]
  have hlin : (fun n : Fin K × Bool → ℝ ↦
      Complex.exp ((t : ℂ) * ((∑ p : Fin K × Bool, a p * n p : ℝ) : ℂ) * Complex.I)) =
      fun n ↦ ∏ p : Fin K × Bool, Complex.exp (((t * a p : ℝ) : ℂ) * (n p : ℂ) * Complex.I) := by
    ext n; rw [← Complex.exp_sum]; congr 1; push_cast
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [awgnRealMeasure_def, hlin, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (p : Fin K × Bool) (x : ℝ) ↦
      Complex.exp (((t * a p : ℝ) : ℂ) * (x : ℂ) * Complex.I))]
  have hcf : ∀ p : Fin K × Bool,
      ∫ x : ℝ, Complex.exp (((t * a p : ℝ) : ℂ) * (x : ℂ) * Complex.I)
        ∂ProbabilityTheory.gaussianReal 0 (N0 / 2).toNNReal =
      Complex.exp (-((N0 / 2).toNNReal : ℂ) * ((t * a p : ℝ) : ℂ) ^ 2 / 2) := fun p ↦ by
    have h1 := ProbabilityTheory.charFun_gaussianReal (μ := 0) (v := (N0 / 2).toNNReal) (t * a p)
    rw [MeasureTheory.charFun_apply_real] at h1; rw [h1]; congr 1; push_cast; ring
  simp_rw [hcf, ← Complex.exp_sum, ProbabilityTheory.charFun_gaussianReal]; congr 1; push_cast
  rw [mul_zero, zero_mul, zero_sub, Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- AWGN half-space probability of the ML pairwise error event equals `condPairwiseErrorProb`. -/
theorem ScmaCodebookSystem.condPairwiseErrorProb_eq_awgnMlProb
    (S : ScmaCodebookSystem K J N M) {N0 : ℝ} (hN0 : 0 < N0)
    {s : Fin K × Bool → ℝ} (hs : ∀ p, 0 ≤ s p) {m mHat : Fin J → Fin M}
    (hpos : 0 < ∑ p : Fin K × Bool, s p * S.pairElemDist m mHat p) :
    (awgnRealMeasure K N0).real
        {n | ∑ p : Fin K × Bool, (Real.sqrt (s p) * (S.iqVec m p - S.iqVec mHat p) + n p) ^ 2 ≤
          ∑ p : Fin K × Bool, n p ^ 2} = S.condPairwiseErrorProb N0 s m mHat := by
  let a : Fin K × Bool → ℝ := fun p ↦ Real.sqrt (s p) * (S.iqVec m p - S.iqVec mHat p)
  let D : ℝ := ∑ p : Fin K × Bool, s p * S.pairElemDist m mHat p
  have ha_sq : ∑ p : Fin K × Bool, a p ^ 2 = D := Finset.sum_congr rfl fun p _ ↦ by
    dsimp only [a]; rw [mul_pow, Real.sq_sqrt (hs p), pairElemDist_def]
  have hset_eq : {n : Fin K × Bool → ℝ | ∑ p, (a p + n p) ^ 2 ≤ ∑ p, n p ^ 2} =
      Neg.neg ⁻¹' {n | D / 2 ≤ ∑ p : Fin K × Bool, a p * n p} := by
    ext n; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hexp : ∑ p, (a p + n p) ^ 2 = D + 2 * (∑ p, a p * n p) + ∑ p, n p ^ 2 := by
      have h : ∀ p, (a p + n p) ^ 2 = a p ^ 2 + 2 * (a p * n p) + n p ^ 2 := fun _ ↦ by ring
      simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, ha_sq]
    have hneg : ∑ p, a p * (-n) p = -∑ p, a p * n p := by simp [mul_neg]
    rw [hexp, hneg]; constructor <;> intro h <;> linarith
  have hm_sum : Measurable (fun n : Fin K × Bool → ℝ ↦ ∑ p : Fin K × Bool, a p * n p) := by
    fun_prop
  have hneg_pre :
      (awgnRealMeasure K N0).real (Neg.neg ⁻¹' {n | D / 2 ≤ ∑ p : Fin K × Bool, a p * n p}) =
        (awgnRealMeasure K N0).real {n | D / 2 ≤ ∑ p : Fin K × Bool, a p * n p} := by
    conv_rhs => rw [← awgnRealMeasure_map_neg K N0]
    rw [Measure.real_def, Measure.real_def,
      Measure.map_apply measurable_neg (measurableSet_le measurable_const hm_sum)]
  let v : ℝ≥0 := ∑ p : Fin K × Bool, NNReal.mk (a p ^ 2) (sq_nonneg _) * (N0 / 2).toNNReal
  have hv_coe : (v : ℝ) = D * (N0 / 2) := by
    dsimp only [v]; push_cast
    rw [← Finset.sum_mul, ha_sq, Real.coe_toNNReal (N0 / 2) (by linarith)]
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h0' : (v : ℝ) = 0 := by rw [h0, NNReal.coe_zero]
    rw [hv_coe] at h0'; nlinarith
  have : NullSingletonClass (ProbabilityTheory.gaussianReal 0 v) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal hv_ne
  change (awgnRealMeasure K N0).real {n | ∑ p, (a p + n p) ^ 2 ≤ ∑ p, n p ^ 2} = _
  rw [hset_eq, hneg_pre, show (awgnRealMeasure K N0).real {n | D / 2 ≤ ∑ p, a p * n p} =
      (ProbabilityTheory.gaussianReal 0 v).real (Set.Ici (D / 2)) from by
    rw [← map_sum_mul_awgnRealMeasure N0 a, Measure.real_def, Measure.real_def,
      Measure.map_apply hm_sum measurableSet_Ici]; rfl]
  rw [show (ProbabilityTheory.gaussianReal 0 v).real (Set.Ici (D / 2)) =
      (ProbabilityTheory.gaussianReal 0 v).real (Set.Ioi (D / 2)) from by
    rw [Measure.real_def, Measure.real_def, ← Set.Ioi_union_left,
      measure_union (Set.disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton _),
      measure_singleton, add_zero],
    TauCeti.Probability.measureReal_Ioi_gaussianReal 0 hv_ne (D / 2),
    condPairwiseErrorProb_def, ProbabilityTheory.gaussianQ_eq_erfc_div_two]
  congr 2; have hD_ne : D ≠ 0 := hpos.ne'
  refine (sq_eq_sq₀ (div_nonneg (by linarith) (Real.sqrt_nonneg _))
    (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
  rw [div_pow, div_pow, Real.sq_sqrt (by rw [hv_coe]; positivity),
    Real.sq_sqrt (div_nonneg hpos.le (by positivity)), Real.sq_sqrt (by norm_num), hv_coe]
  field_simp [hN0.ne', hD_ne]; ring

/-- Conditional PEP equals ML pairwise error probability under `ssdConditionalMeasure` when
`0 < ∑ p, s p * pairElemDist m mHat p`. -/
theorem ScmaCodebookSystem.condPairwiseErrorProb_eq_mlPairwiseErrorProb_of_sum_pos
    (S : ScmaCodebookSystem K J N M) {N0 : ℝ} (hN0 : 0 < N0)
    {s : Fin K × Bool → ℝ} (hs : ∀ p, 0 ≤ s p) {m mHat : Fin J → Fin M}
    (hpos : 0 < ∑ p : Fin K × Bool, s p * S.pairElemDist m mHat p) :
    (ssdConditionalMeasure N0 s (S.iqVec m)).real
        {y | ∑ p : Fin K × Bool, (y p - Real.sqrt (s p) * S.iqVec mHat p) ^ 2 ≤
          ∑ p : Fin K × Bool, (y p - Real.sqrt (s p) * S.iqVec m p) ^ 2} =
      S.condPairwiseErrorProb N0 s m mHat := by
  have hm_set : MeasurableSet {y : Fin K × Bool → ℝ |
      ∑ p, (y p - Real.sqrt (s p) * S.iqVec mHat p) ^ 2 ≤
        ∑ p, (y p - Real.sqrt (s p) * S.iqVec m p) ^ 2} :=
    measurableSet_le (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop))
  have hm_add : Measurable (fun (n : Fin K × Bool → ℝ) (p : Fin K × Bool) ↦
      Real.sqrt (s p) * S.iqVec m p + n p) :=
    Measurable.of_eval fun p ↦ measurable_const.add (measurable_pi_apply p)
  rw [ssdConditionalMeasure_eq_map_add, Measure.real_def, Measure.map_apply hm_add hm_set]
  have hpre : (fun (n : Fin K × Bool → ℝ) (p : Fin K × Bool) ↦
      Real.sqrt (s p) * S.iqVec m p + n p) ⁻¹' {y |
        ∑ p, (y p - Real.sqrt (s p) * S.iqVec mHat p) ^ 2 ≤
          ∑ p, (y p - Real.sqrt (s p) * S.iqVec m p) ^ 2} =
      {n | ∑ p, (Real.sqrt (s p) * (S.iqVec m p - S.iqVec mHat p) + n p) ^ 2 ≤
        ∑ p, n p ^ 2} := by
    ext n; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have h1 : ∀ p, Real.sqrt (s p) * S.iqVec m p + n p - Real.sqrt (s p) * S.iqVec mHat p =
        Real.sqrt (s p) * (S.iqVec m p - S.iqVec mHat p) + n p := fun _ ↦ by ring
    have h2 : ∀ p, Real.sqrt (s p) * S.iqVec m p + n p - Real.sqrt (s p) * S.iqVec m p = n p :=
      fun _ ↦ by ring
    simp_rw [h1, h2]
  rw [hpre, ← Measure.real_def]; exact S.condPairwiseErrorProb_eq_awgnMlProb hN0 hs hpos

/-- Conditional PEP equals the ML pairwise error probability for strictly positive gains and an
active error pair `(S.pairActiveCoords m mHat).Nonempty`. -/
theorem ScmaCodebookSystem.condPairwiseErrorProb_eq_mlPairwiseErrorProb
    (S : ScmaCodebookSystem K J N M) {N0 : ℝ} (hN0 : 0 < N0)
    {s : Fin K × Bool → ℝ} (hs : ∀ p, 0 < s p) {m mHat : Fin J → Fin M}
    (hact : (S.pairActiveCoords m mHat).Nonempty) :
    (ssdConditionalMeasure N0 s (S.iqVec m)).real
        {y | ∑ p : Fin K × Bool, (y p - Real.sqrt (s p) * S.iqVec mHat p) ^ 2 ≤
          ∑ p : Fin K × Bool, (y p - Real.sqrt (s p) * S.iqVec m p) ^ 2} =
      S.condPairwiseErrorProb N0 s m mHat := by
  obtain ⟨p₀, hp₀⟩ := hact
  exact S.condPairwiseErrorProb_eq_mlPairwiseErrorProb_of_sum_pos hN0 (fun p ↦ (hs p).le)
    (lt_of_lt_of_le (mul_pos (hs p₀) (S.pairElemDist_pos_of_mem_pairActiveCoords hp₀))
      (Finset.single_le_sum (fun p _ ↦ mul_nonneg (hs p).le (S.pairElemDist_nonneg m mHat p))
        (Finset.mem_univ p₀)))

/-- The bivariate MPA resource-node likelihood `S.mpaLikelihood` integrates to `1` over
`(y_I, y_Q)` for every `0 < N0`. -/
theorem ScmaCodebookSystem.integral_mpaLikelihood_eq_one (S : ScmaCodebookSystem K J N M)
    {N0 : ℝ} (hN0 : 0 < N0) (s : Fin K × Bool → ℝ) (k : Fin K) (m : Fin J → Fin M) :
    ∫ z : ℝ × ℝ, S.mpaLikelihood N0 s (fun p ↦ if p.2 then z.2 else z.1) k m = 1 := by
  have hv : (N0 / 2).toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  have hfun : (fun z : ℝ × ℝ ↦ S.mpaLikelihood N0 s (fun p ↦ if p.2 then z.2 else z.1) k m) =
      fun z : ℝ × ℝ ↦ ProbabilityTheory.gaussianPDFReal
          (Real.sqrt (s (k, false)) * S.iqVec m (k, false)) (N0 / 2).toNNReal z.1 *
        ProbabilityTheory.gaussianPDFReal
          (Real.sqrt (s (k, true)) * S.iqVec m (k, true)) (N0 / 2).toNNReal z.2 := by
    ext z; simp [mpaLikelihood_def, mul_comm]
  rw [hfun, Measure.volume_eq_prod, MeasureTheory.integral_prod_mul,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one _ hv,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one _ hv, mul_one]

/-- Literal Eq. (6) likelihood formula (`main.tex:342`), with prefactor `(√(2 * π * N0))⁻¹`. -/
def ScmaCodebookSystem.paperMpaLikelihood (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s y : Fin K × Bool → ℝ) (k : Fin K) (m : Fin J → Fin M) : ℝ :=
  (Real.sqrt (2 * Real.pi * N0))⁻¹ *
    Real.exp (-(∑ l : Bool, (y (k, l) - Real.sqrt (s (k, l)) * S.iqVec m (k, l)) ^ 2) /
      (2 * N0))
/-- Definitional unfolding of `ScmaCodebookSystem.paperMpaLikelihood`. -/
theorem ScmaCodebookSystem.paperMpaLikelihood_def (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (s y : Fin K × Bool → ℝ) (k : Fin K) (m : Fin J → Fin M) :
    S.paperMpaLikelihood N0 s y k m = (Real.sqrt (2 * Real.pi * N0))⁻¹ *
      Real.exp (-(∑ l : Bool, (y (k, l) - Real.sqrt (s (k, l)) * S.iqVec m (k, l)) ^ 2) /
        (2 * N0)) := by rfl

/-- Literal Eq. (6) integrates over `(y_I, y_Q) : ℝ × ℝ` to `√(2 * π * N0)` for `0 < N0`. -/
theorem ScmaCodebookSystem.integral_paperMpaLikelihood_eq (S : ScmaCodebookSystem K J N M)
    {N0 : ℝ} (hN0 : 0 < N0) (s : Fin K × Bool → ℝ) (k : Fin K) (m : Fin J → Fin M) :
    ∫ z : ℝ × ℝ, S.paperMpaLikelihood N0 s (fun p ↦ if p.2 then z.2 else z.1) k m =
      Real.sqrt (2 * Real.pi * N0) := by
  let μ0 := Real.sqrt (s (k, false)) * S.iqVec m (k, false)
  let μ1 := Real.sqrt (s (k, true)) * S.iqVec m (k, true)
  have hsq_pos : 0 < Real.sqrt (2 * Real.pi * N0) := Real.sqrt_pos.mpr (by positivity)
  have hv : N0.toNNReal ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero]; linarith
  have hv_coe : (N0.toNNReal : ℝ) = N0 := Real.coe_toNNReal N0 hN0.le
  have hfun : (fun z : ℝ × ℝ ↦
      S.paperMpaLikelihood N0 s (fun p ↦ if p.2 then z.2 else z.1) k m) = fun z : ℝ × ℝ ↦
        Real.sqrt (2 * Real.pi * N0) * (ProbabilityTheory.gaussianPDFReal μ0 N0.toNNReal z.1 *
          ProbabilityTheory.gaussianPDFReal μ1 N0.toNNReal z.2) := by
    ext z; simp only [paperMpaLikelihood_def, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
      ProbabilityTheory.gaussianPDFReal_def, hv_coe, μ0, μ1]
    rw [show -((z.2 - μ1) ^ 2 + (z.1 - μ0) ^ 2) / (2 * N0) =
        -(z.1 - μ0) ^ 2 / (2 * N0) + -(z.2 - μ1) ^ 2 / (2 * N0) by ring, Real.exp_add]
    have hinv : Real.sqrt (2 * Real.pi * N0) * (Real.sqrt (2 * Real.pi * N0))⁻¹ = 1 :=
      mul_inv_cancel₀ hsq_pos.ne'
    linear_combination (Real.sqrt (2 * Real.pi * N0))⁻¹ *
      Real.exp (-(z.1 - μ0) ^ 2 / (2 * N0)) * Real.exp (-(z.2 - μ1) ^ 2 / (2 * N0)) * hinv.symm
  rw [hfun, integral_const_mul, Measure.volume_eq_prod, MeasureTheory.integral_prod_mul,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one _ hv,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one _ hv, mul_one, mul_one]

/-- At `N0 = 1`, literal Eq. (6) `paperMpaLikelihood` fails to integrate to `1` (`√(2π) ≠ 1`). -/
theorem ScmaCodebookSystem.not_integral_paperMpaLikelihood_eq_one
    (S : ScmaCodebookSystem K J N M) (s : Fin K × Bool → ℝ) (k : Fin K) (m : Fin J → Fin M) :
    (∫ z : ℝ × ℝ, S.paperMpaLikelihood 1 s (fun p ↦ if p.2 then z.2 else z.1) k m) ≠ 1 := by
  rw [S.integral_paperMpaLikelihood_eq zero_lt_one, mul_one]; intro h
  have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h
  rw [Real.sq_sqrt (by positivity), one_pow] at hsq; linarith [Real.pi_gt_three]

end PairwiseErrorProbability

/-! ### 3. Taricco–Biglieri & Chernoff Bounds, Coding Gain, and Case-1 Repairs -/
section PepBounds
variable {K J N M : ℕ}

/-- Repaired Taricco–Biglieri PEP upper bound (Eq. (15) with `(1 + γ_p)⁻¹`). -/
def ScmaCodebookSystem.pepUpperBound (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (m mHat : Fin J → Fin M) (h : (S.pairActiveCoords m mHat).Nonempty) : ℝ :=
  ProbabilityTheory.tariccoBiglieriB (S.pairDiversityOrder m mHat) (S.pairDeltaMin N0 m mHat h) *
    ∏ p ∈ S.pairActiveCoords m mHat, (1 + S.pairElemSnr N0 m mHat p)⁻¹
/-- Definitional unfolding of `ScmaCodebookSystem.pepUpperBound`. -/
theorem ScmaCodebookSystem.pepUpperBound_def (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (m mHat : Fin J → Fin M) (h : (S.pairActiveCoords m mHat).Nonempty) :
    S.pepUpperBound N0 m mHat h = ProbabilityTheory.tariccoBiglieriB (S.pairDiversityOrder m mHat)
      (S.pairDeltaMin N0 m mHat h) *
      ∏ p ∈ S.pairActiveCoords m mHat, (1 + S.pairElemSnr N0 m mHat p)⁻¹ := by rfl

/-- Chernoff PEP upper bound `(1 / 2) * ∏ p, (1 + γ_p)⁻¹` (Section III-B footnote 1). -/
def ScmaCodebookSystem.chernoffPepBound (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (m mHat : Fin J → Fin M) : ℝ :=
  (1 / 2) * ∏ p : Fin K × Bool, (1 + S.pairElemSnr N0 m mHat p)⁻¹
/-- Definitional unfolding of `ScmaCodebookSystem.chernoffPepBound`. -/
theorem ScmaCodebookSystem.chernoffPepBound_def (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (m mHat : Fin J → Fin M) :
    S.chernoffPepBound N0 m mHat =
      (1 / 2) * ∏ p : Fin K × Bool, (1 + S.pairElemSnr N0 m mHat p)⁻¹ := by rfl

/-- Repaired Taricco–Biglieri PEP upper bound (Eq. (15)). -/
theorem ScmaCodebookSystem.pairwiseErrorProb_le_pepUpperBound (S : ScmaCodebookSystem K J N M)
    {N0 : ℝ} (hN0 : 0 < N0) {m mHat : Fin J → Fin M}
    (h : (S.pairActiveCoords m mHat).Nonempty) :
    S.pairwiseErrorProb N0 m mHat ≤ S.pepUpperBound N0 m mHat h := by
  rw [S.pairwiseErrorProb_eq_craigIntegral_active hN0.le m mHat]
  exact ProbabilityTheory.rayleighProduct_craigIntegral_le (S.pairActiveCoords m mHat) h
    (S.pairElemSnr N0 m mHat) fun _ hp ↦ S.pairElemSnr_pos_of_mem_pairActiveCoords hN0 hp

/-- Chernoff PEP upper bound (`0 ≤ N0`). -/
theorem ScmaCodebookSystem.pairwiseErrorProb_le_chernoff (S : ScmaCodebookSystem K J N M)
    {N0 : ℝ} (hN0 : 0 ≤ N0) (m mHat : Fin J → Fin M) :
    S.pairwiseErrorProb N0 m mHat ≤ S.chernoffPepBound N0 m mHat := by
  rw [S.pairwiseErrorProb_eq_craigIntegral hN0 m mHat]
  exact ProbabilityTheory.rayleighProduct_craigIntegral_le_chernoff Finset.univ
    (S.pairElemSnr N0 m mHat) fun p _ ↦ S.pairElemSnr_nonneg hN0 m mHat p

/-- Repaired Taricco–Biglieri PEP bound is everywhere tighter than the Chernoff PEP bound. -/
theorem ScmaCodebookSystem.pepUpperBound_le_chernoff (S : ScmaCodebookSystem K J N M)
    {N0 : ℝ} (hN0 : 0 ≤ N0) {m mHat : Fin J → Fin M}
    (h : (S.pairActiveCoords m mHat).Nonempty) :
    S.pepUpperBound N0 m mHat h ≤ S.chernoffPepBound N0 m mHat := by
  rw [pepUpperBound_def, chernoffPepBound_def]
  have hB := ProbabilityTheory.tariccoBiglieriB_le_half h.card_pos
    (S.pairDeltaMin_nonneg hN0 m mHat h)
  have hP : ∏ p ∈ S.pairActiveCoords m mHat, (1 + S.pairElemSnr N0 m mHat p)⁻¹ =
      ∏ p : Fin K × Bool, (1 + S.pairElemSnr N0 m mHat p)⁻¹ := by
    simpa only [mul_one] using (S.prod_inv_one_add_pairElemSnr_mul_eq_active N0 m mHat 1).symm
  rw [← hP]
  exact mul_le_mul_of_nonneg_right hB
    (Finset.prod_nonneg fun p _ ↦ inv_nonneg.mpr (by linarith [S.pairElemSnr_nonneg hN0 m mHat p]))

/-- Repaired pairwise coding-gain coefficient `\binom{2G-1}{G} \prod_{p\in\eta} \tau_p^{-1}`. -/
def ScmaCodebookSystem.pairCodingGain (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) : ℝ :=
  (Nat.choose (2 * S.pairDiversityOrder m mHat - 1) (S.pairDiversityOrder m mHat) : ℝ) *
    ∏ p ∈ S.pairActiveCoords m mHat, (S.pairElemDist m mHat p)⁻¹
/-- Definitional unfolding of `ScmaCodebookSystem.pairCodingGain`. -/
theorem ScmaCodebookSystem.pairCodingGain_def (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) :
    S.pairCodingGain m mHat =
      (Nat.choose (2 * S.pairDiversityOrder m mHat - 1) (S.pairDiversityOrder m mHat) : ℝ) *
        ∏ p ∈ S.pairActiveCoords m mHat, (S.pairElemDist m mHat p)⁻¹ := by rfl
/-- `pairCodingGain` is nonnegative. -/
theorem ScmaCodebookSystem.pairCodingGain_nonneg (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) : 0 ≤ S.pairCodingGain m mHat :=
  mul_nonneg (Nat.cast_nonneg _)
    (Finset.prod_nonneg fun p _ ↦ inv_nonneg.mpr (S.pairElemDist_nonneg m mHat p))
/-- `pairCodingGain` is strictly positive whenever the active support is nonempty. -/
theorem ScmaCodebookSystem.pairCodingGain_pos (S : ScmaCodebookSystem K J N M)
    {m mHat : Fin J → Fin M} (h : (S.pairActiveCoords m mHat).Nonempty) :
    0 < S.pairCodingGain m mHat := by
  have hG : 1 ≤ S.pairDiversityOrder m mHat := h.card_pos
  exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    (Finset.prod_pos fun _ hp ↦ inv_pos.mpr (S.pairElemDist_pos_of_mem_pairActiveCoords hp))

private lemma integrableOn_Ioi_rayleigh_prod (S : ScmaCodebookSystem K J N M)
    {N0 : ℝ} (hN0 : 0 ≤ N0) (m mHat : Fin J → Fin M) :
    IntegrableOn (fun t : ℝ ↦ (t ^ 2 + 1)⁻¹ *
      ∏ p ∈ S.pairActiveCoords m mHat, (1 + S.pairElemSnr N0 m mHat p * (t ^ 2 + 1))⁻¹)
      (Set.Ioi 0) := by
  have hcont : Continuous fun t : ℝ ↦ (t ^ 2 + 1)⁻¹ *
      ∏ p ∈ S.pairActiveCoords m mHat, (1 + S.pairElemSnr N0 m mHat p * (t ^ 2 + 1))⁻¹ :=
    (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity).mul
      (continuous_finsetProd _ fun p _ ↦ Continuous.inv₀ (by fun_prop) fun t ↦ by
        have := S.pairElemSnr_nonneg hN0 m mHat p; positivity)
  refine integrableOn_Ioi_inv_sq_add_one.mono' hcont.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  have hnn : ∀ p, 0 ≤ 1 + S.pairElemSnr N0 m mHat p * (t ^ 2 + 1) := fun p ↦
    by linarith [mul_nonneg (S.pairElemSnr_nonneg hN0 m mHat p) (by positivity : 0 ≤ t ^ 2 + 1)]
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun p _ ↦ inv_nonneg.mpr (hnn p)))]
  exact mul_le_of_le_one_right (by positivity)
    (Finset.prod_le_one₀ (fun p _ ↦ inv_nonneg.mpr (hnn p)) fun p _ ↦ inv_le_one_of_one_le₀
      (by linarith [mul_nonneg (S.pairElemSnr_nonneg hN0 m mHat p) (by positivity : 0 ≤
        t ^ 2 + 1)]))

private lemma integrableOn_Ioi_inv_one_add_sq_mul (G : ℕ) :
    IntegrableOn (fun t : ℝ ↦ ((t ^ 2 + 1) * (1 + 1 * t ^ 2) ^ G)⁻¹) (Set.Ioi 0) := by
  have hcont : Continuous fun t : ℝ ↦ ((t ^ 2 + 1) * (1 + 1 * t ^ 2) ^ G)⁻¹ :=
    Continuous.inv₀ ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 + 1).mul
      ((by fun_prop : Continuous fun t : ℝ ↦ 1 + 1 * t ^ 2).pow G)) fun _ ↦ by positivity
  refine integrableOn_Ioi_inv_sq_add_one.mono' hcont.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ (by positivity) (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by linarith [sq_nonneg t])))

/-- Global non-asymptotic power bound: `Pr{w → ŵ} ≤ G_c(w → ŵ) * N0^G` for `0 < N0` (Eq. (18)). -/
theorem ScmaCodebookSystem.pairwiseErrorProb_le_pairCodingGain_mul_pow
    (S : ScmaCodebookSystem K J N M) {N0 : ℝ} (hN0 : 0 < N0) {m mHat : Fin J → Fin M}
    (h : (S.pairActiveCoords m mHat).Nonempty) :
    S.pairwiseErrorProb N0 m mHat ≤
      S.pairCodingGain m mHat * N0 ^ S.pairDiversityOrder m mHat := by
  rw [S.pairwiseErrorProb_eq_craigIntegral_active hN0.le m mHat]
  set η := S.pairActiveCoords m mHat; set G := S.pairDiversityOrder m mHat
  have hcard : η.card = G := by rfl
  have hpt : ∀ t : ℝ, (t ^ 2 + 1)⁻¹ * ∏ p ∈ η, (1 + S.pairElemSnr N0 m mHat p * (t ^ 2 + 1))⁻¹ ≤
      (∏ p ∈ η, (S.pairElemSnr N0 m mHat p)⁻¹) * ((t ^ 2 + 1) * (1 + 1 * t ^ 2) ^ G)⁻¹ := fun t ↦ by
    have hprod_le : ∏ p ∈ η, (1 + S.pairElemSnr N0 m mHat p * (t ^ 2 + 1))⁻¹ ≤
        (∏ p ∈ η, (S.pairElemSnr N0 m mHat p)⁻¹) * (t ^ 2 + 1)⁻¹ ^ G := by
      rw [show (t ^ 2 + 1)⁻¹ ^ G = ∏ _p ∈ η, (t ^ 2 + 1)⁻¹ from (Finset.prod_const _).symm,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun p hp ↦ by
        have := S.pairElemSnr_pos_of_mem_pairActiveCoords hN0 hp; positivity) fun p hp ↦ ?_
      have hγ := S.pairElemSnr_pos_of_mem_pairActiveCoords hN0 hp
      rw [← mul_inv]; exact inv_anti₀ (by positivity) (by linarith)
    calc (t ^ 2 + 1)⁻¹ * ∏ p ∈ η, (1 + S.pairElemSnr N0 m mHat p * (t ^ 2 + 1))⁻¹
        ≤ (t ^ 2 + 1)⁻¹ * ((∏ p ∈ η, (S.pairElemSnr N0 m mHat p)⁻¹) * (t ^ 2 + 1)⁻¹ ^ G) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = (∏ p ∈ η, (S.pairElemSnr N0 m mHat p)⁻¹) * ((t ^ 2 + 1) * (1 + 1 * t ^ 2) ^ G)⁻¹ := by
          rw [inv_pow, mul_left_comm, ← mul_inv]; congr 2; ring
  have hint := setIntegral_mono_on (integrableOn_Ioi_rayleigh_prod S hN0.le m mHat)
    ((integrableOn_Ioi_inv_one_add_sq_mul G).const_mul _) measurableSet_Ioi fun t _ ↦ hpt t
  rw [integral_const_mul] at hint
  have hAS := ProbabilityTheory.alouiniSimon_integral_eq (G := G) h.card_pos zero_lt_one
  rw [Real.sqrt_one, ProbabilityTheory.tariccoBiglieriB_one_right (G := G) h.card_pos] at hAS
  have hC_eq : ∏ p ∈ η, (S.pairElemSnr N0 m mHat p)⁻¹ =
      (4 : ℝ) ^ G * N0 ^ G * ∏ p ∈ η, (S.pairElemDist m mHat p)⁻¹ := by
    have hpt_eq : ∀ p ∈ η, (S.pairElemSnr N0 m mHat p)⁻¹ =
        (4 * N0) * (S.pairElemDist m mHat p)⁻¹ := fun p _ ↦ by
      rw [pairElemSnr_def, inv_div, div_eq_mul_inv]
    rw [Finset.prod_congr rfl hpt_eq, Finset.prod_mul_distrib, Finset.prod_const, hcard, mul_pow]
  calc (Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
        (t ^ 2 + 1)⁻¹ * ∏ p ∈ η, (1 + S.pairElemSnr N0 m mHat p * (t ^ 2 + 1))⁻¹
      ≤ (∏ p ∈ η, (S.pairElemSnr N0 m mHat p)⁻¹) *
          ((Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), ((t ^ 2 + 1) * (1 + 1 * t ^ 2) ^ G)⁻¹) := by
        linarith [mul_le_mul_of_nonneg_left hint (by positivity : 0 ≤ (Real.pi)⁻¹)]
    _ = (∏ p ∈ η, (S.pairElemSnr N0 m mHat p)⁻¹) *
          ((4 : ℝ)⁻¹ ^ G * (Nat.choose (2 * G - 1) G : ℝ)) := by rw [hAS]
    _ = S.pairCodingGain m mHat * N0 ^ G := by
        rw [hC_eq, pairCodingGain_def]
        have h4 : (4 : ℝ) ^ G * (4 : ℝ)⁻¹ ^ G = 1 :=
          by rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
        linear_combination ((Nat.choose (2 * G - 1) G : ℝ) *
          (∏ p ∈ η, (S.pairElemDist m mHat p)⁻¹) * N0 ^ G) * h4

/-- High-SNR asymptotic limit of `pepUpperBound / N0 ^ G` equals `pairCodingGain`
(`N0 → 𝓝[>] 0`). -/
theorem ScmaCodebookSystem.tendsto_pepUpperBound_div_N0_pow (S : ScmaCodebookSystem K J N M)
    {m mHat : Fin J → Fin M} (h : (S.pairActiveCoords m mHat).Nonempty) :
    Tendsto (fun N0 ↦ S.pepUpperBound N0 m mHat h / N0 ^ S.pairDiversityOrder m mHat)
      (𝓝[>] 0) (𝓝 (S.pairCodingGain m mHat)) := by
  set η := S.pairActiveCoords m mHat; set G := S.pairDiversityOrder m mHat
  have hcard : η.card = G := by rfl
  have hdelta : Tendsto (fun N0 ↦ S.pairDeltaMin N0 m mHat h) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hpt : ∀ p ∈ η, Tendsto (fun N0 ↦ S.pairDeltaCoord N0 m mHat p) (𝓝[>] 0) (𝓝 1) := by
        intro p hp
        have hτ : 0 < S.pairElemDist m mHat p := S.pairElemDist_pos_of_mem_pairActiveCoords hp
        have heq : (fun N0 : ℝ ↦ S.pairDeltaCoord N0 m mHat p) =ᶠ[𝓝[>] 0]
            fun N0 ↦ S.pairElemDist m mHat p / (4 * N0 + S.pairElemDist m mHat p) := by
          filter_upwards [self_mem_nhdsWithin] with N0 (hN0 : 0 < N0)
          simp only [pairDeltaCoord_def, pairElemSnr_def]; field_simp [hN0.ne']
        have hden : ContinuousAt (fun N0 : ℝ ↦ 4 * N0 + S.pairElemDist m mHat p) 0 :=
          (continuousAt_const.mul continuousAt_id).add continuousAt_const
        have hp0 : Tendsto (fun N0 : ℝ ↦ S.pairElemDist m mHat p /
            (4 * N0 + S.pairElemDist m mHat p)) (𝓝[>] 0) (𝓝 1) := by
          have hcont : ContinuousAt
              (fun N0 : ℝ ↦ S.pairElemDist m mHat p / (4 * N0 + S.pairElemDist m mHat p)) 0 :=
            continuousAt_const.div hden (by linarith)
          simpa only [mul_zero, zero_add, div_self hτ.ne'] using
            tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) hcont.tendsto
        exact hp0.congr' heq.symm
      filter_upwards [(Filter.eventually_all_finset η).mpr fun p hp ↦
        (hpt p hp).eventually (lt_mem_nhds ha)] with N0 hN0
      exact (Finset.lt_inf'_iff h).mpr hN0
    · filter_upwards [self_mem_nhdsWithin] with N0 (hN0 : 0 < N0)
      exact (S.pairDeltaMin_lt_one hN0.le m mHat h).trans hb
  have hB_cont : ContinuousAt (ProbabilityTheory.tariccoBiglieriB G) 1 := by
    rw [show ProbabilityTheory.tariccoBiglieriB G = fun δ ↦ (4 : ℝ)⁻¹ ^ G *
        ∑ l ∈ Finset.range G, (Nat.choose (G - 1 + l) l : ℝ) * (2 / (1 + δ)) ^ (G - l) from
      funext (ProbabilityTheory.tariccoBiglieriB_def G)]
    refine ContinuousAt.mul continuousAt_const (tendsto_finsetSum _ fun l _ ↦
      ContinuousAt.mul continuousAt_const ((ContinuousAt.div continuousAt_const
        (by fun_prop) (by norm_num)).pow _))
  have hP_lim : Tendsto (fun N0 ↦ (∏ p ∈ η, (1 + S.pairElemSnr N0 m mHat p)⁻¹) / N0 ^ G)
      (𝓝[>] 0) (𝓝 (∏ p ∈ η, 4 * (S.pairElemDist m mHat p)⁻¹)) := by
    have hprod : Tendsto (fun N0 : ℝ ↦ ∏ p ∈ η, (N0 + S.pairElemDist m mHat p / 4)⁻¹)
        (𝓝[>] 0) (𝓝 (∏ p ∈ η, 4 * (S.pairElemDist m mHat p)⁻¹)) := by
      refine tendsto_finsetProd η fun p hp ↦ ?_
      have hτ : 0 < S.pairElemDist m mHat p := S.pairElemDist_pos_of_mem_pairActiveCoords hp
      have hcont : ContinuousAt (fun N0 : ℝ ↦ (N0 + S.pairElemDist m mHat p / 4)⁻¹) 0 :=
        ContinuousAt.inv₀ (by fun_prop) (by positivity)
      have hlim := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) hcont.tendsto
      rwa [zero_add, inv_div, div_eq_mul_inv] at hlim
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with N0 (hN0 : 0 < N0)
    rw [show N0 ^ G = ∏ _p ∈ η, N0 from (Finset.prod_const _).symm, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp only [pairElemSnr_def]; field_simp [hN0.ne']
  have hlim_eq : ProbabilityTheory.tariccoBiglieriB G 1 * ∏ p ∈ η, 4 * (S.pairElemDist m mHat p)⁻¹ =
      S.pairCodingGain m mHat := by
    rw [ProbabilityTheory.tariccoBiglieriB_one_right (G := G) h.card_pos, pairCodingGain_def,
      Finset.prod_mul_distrib, Finset.prod_const, hcard]
    have h4 : (4 : ℝ)⁻¹ ^ G * (4 : ℝ) ^ G = 1 :=
      by rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
    linear_combination ((Nat.choose (2 * G - 1) G : ℝ) *
      ∏ p ∈ η, (S.pairElemDist m mHat p)⁻¹) * h4
  have hmul := (hB_cont.tendsto.comp hdelta).mul hP_lim
  rw [hlim_eq] at hmul; exact hmul.congr fun N0 ↦ (mul_div_assoc _ _ _).symm

/-- Exact high-SNR asymptotic limit of `pairwiseErrorProb / N0 ^ G` equals `pairCodingGain`. -/
theorem ScmaCodebookSystem.tendsto_pairwiseErrorProb_div_N0_pow (S : ScmaCodebookSystem K J N M)
    {m mHat : Fin J → Fin M} (h : (S.pairActiveCoords m mHat).Nonempty) :
    Tendsto (fun N0 ↦ S.pairwiseErrorProb N0 m mHat / N0 ^ S.pairDiversityOrder m mHat)
      (𝓝[>] 0) (𝓝 (S.pairCodingGain m mHat)) := by
  set η := S.pairActiveCoords m mHat; set G := S.pairDiversityOrder m mHat
  have hcard : η.card = G := by rfl
  let F : ℝ → ℝ → ℝ := fun N0 t ↦
    (t ^ 2 + 1)⁻¹ * ∏ p ∈ η, (N0 + (S.pairElemDist m mHat p / 4) * (t ^ 2 + 1))⁻¹
  let C : ℝ := 4 ^ G * ∏ p ∈ η, (S.pairElemDist m mHat p)⁻¹
  let bound : ℝ → ℝ := fun t ↦ C * ((t ^ 2 + 1) * (1 + 1 * t ^ 2) ^ G)⁻¹
  have hdom : Tendsto (fun N0 ↦ ∫ t in Set.Ioi (0 : ℝ), F N0 t) (𝓝[>] 0)
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), bound t)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_
      ((integrableOn_Ioi_inv_one_add_sq_mul G).const_mul C) ?_
    · filter_upwards [self_mem_nhdsWithin] with N0 (hN0 : 0 < N0)
      exact ((Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity).mul
        (continuous_finsetProd _ fun p hp ↦ Continuous.inv₀ (by fun_prop) fun _ ↦ by
          have := S.pairElemDist_pos_of_mem_pairActiveCoords hp; positivity)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with N0 (hN0 : 0 < N0)
      refine ae_of_all _ fun t ↦ ?_
      have hnn : 0 ≤ F N0 t := mul_nonneg (by positivity) (Finset.prod_nonneg fun p hp ↦ by
        have := S.pairElemDist_pos_of_mem_pairActiveCoords hp; positivity)
      rw [Real.norm_of_nonneg hnn]
      have hprod : ∏ p ∈ η, (N0 + S.pairElemDist m mHat p / 4 * (t ^ 2 + 1))⁻¹ ≤
          C * (t ^ 2 + 1)⁻¹ ^ G := by
        have hC : C = ∏ p ∈ η, 4 * (S.pairElemDist m mHat p)⁻¹ := by
          simp only [C, Finset.prod_mul_distrib, Finset.prod_const, hcard]
        rw [hC, show (t ^ 2 + 1)⁻¹ ^ G = ∏ _p ∈ η, (t ^ 2 + 1)⁻¹ from (Finset.prod_const _).symm,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun p hp ↦ by
          have := S.pairElemDist_pos_of_mem_pairActiveCoords hp; positivity) fun p hp ↦ ?_
        have hτ := S.pairElemDist_pos_of_mem_pairActiveCoords hp
        rw [show 4 * (S.pairElemDist m mHat p)⁻¹ * (t ^ 2 + 1)⁻¹ =
          (S.pairElemDist m mHat p / 4 * (t ^ 2 + 1))⁻¹ by field_simp]
        exact inv_anti₀ (by positivity) (by linarith)
      calc F N0 t ≤ (t ^ 2 + 1)⁻¹ * (C * (t ^ 2 + 1)⁻¹ ^ G) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = bound t := by dsimp only [bound]; rw [inv_pow, mul_left_comm, ← mul_inv]; congr 2; ring
    · refine ae_of_all _ fun t ↦ ?_
      have ht_lim : Tendsto (fun N0 ↦ F N0 t) (𝓝[>] 0) (𝓝 (F 0 t)) :=
        tendsto_nhdsWithin_of_tendsto_nhds ((ContinuousAt.mul continuousAt_const
          (tendsto_finsetProd η fun p hp ↦ ContinuousAt.inv₀ (by fun_prop) (by
            have := S.pairElemDist_pos_of_mem_pairActiveCoords hp; positivity))).tendsto)
      have hbound_eq : bound t = F 0 t := by
        dsimp only [bound, F]
        have hpow : ((t ^ 2 + 1) * (1 + 1 * t ^ 2) ^ G)⁻¹ =
            (t ^ 2 + 1)⁻¹ * ∏ _p ∈ η, (t ^ 2 + 1)⁻¹ := by
          rw [Finset.prod_const, hcard, inv_pow, ← mul_inv]; congr 1; ring
        have hC : C = ∏ p ∈ η, 4 * (S.pairElemDist m mHat p)⁻¹ := by
          simp only [C, Finset.prod_mul_distrib, Finset.prod_const, hcard]
        rw [hpow, mul_left_comm C, hC, ← Finset.prod_mul_distrib]
        congr 1; refine Finset.prod_congr rfl fun p _ ↦ ?_
        rw [zero_add, show 4 * (S.pairElemDist m mHat p)⁻¹ = (S.pairElemDist m mHat p / 4)⁻¹ by
          rw [inv_div, div_eq_mul_inv, mul_comm], ← mul_inv]
      exact hbound_eq ▸ ht_lim
  have hAS := ProbabilityTheory.alouiniSimon_integral_eq (G := G) h.card_pos zero_lt_one
  rw [Real.sqrt_one, ProbabilityTheory.tariccoBiglieriB_one_right (G := G) h.card_pos] at hAS
  have hlim_eq : (Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), bound t = S.pairCodingGain m mHat := by
    dsimp only [bound]; rw [integral_const_mul, mul_left_comm, hAS, pairCodingGain_def]
    have h4 : (4 : ℝ) ^ G * (4 : ℝ)⁻¹ ^ G = 1 :=
      by rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
    linear_combination ((Nat.choose (2 * G - 1) G : ℝ) *
      ∏ p ∈ η, (S.pairElemDist m mHat p)⁻¹) * h4
  have hdom' := hdom.const_mul (Real.pi)⁻¹; rw [hlim_eq] at hdom'; refine hdom'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with N0 (hN0 : 0 < N0)
  rw [S.pairwiseErrorProb_eq_craigIntegral_active hN0.le m mHat, mul_div_assoc, ← integral_div]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  dsimp only [F]
  rw [mul_div_assoc, show N0 ^ G = ∏ _p ∈ η, N0 from (Finset.prod_const _).symm,
    ← Finset.prod_div_distrib]
  congr 1; refine Finset.prod_congr rfl fun p _ ↦ ?_
  simp only [pairElemSnr_def]; field_simp [hN0.ne']

/-! #### Section III-B Counterexamples (Case-1 Source-Note Repairs) -/

/-- Literal Eq. (15) PEP upper bound (`main.tex:631`) with `(1 + γ_p ^ 2)⁻¹`. -/
def ScmaCodebookSystem.paperPepUpperBoundEq15 (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (m mHat : Fin J → Fin M) (h : (S.pairActiveCoords m mHat).Nonempty) : ℝ :=
  ProbabilityTheory.tariccoBiglieriB (S.pairDiversityOrder m mHat)
    (S.pairDeltaMin N0 m mHat h) * ∏ p : Fin K × Bool, (1 + S.pairElemSnr N0 m mHat p ^ 2)⁻¹
/-- Definitional unfolding of `ScmaCodebookSystem.paperPepUpperBoundEq15`. -/
theorem ScmaCodebookSystem.paperPepUpperBoundEq15_def (S : ScmaCodebookSystem K J N M)
    (N0 : ℝ) (m mHat : Fin J → Fin M) (h : (S.pairActiveCoords m mHat).Nonempty) :
    S.paperPepUpperBoundEq15 N0 m mHat h =
      ProbabilityTheory.tariccoBiglieriB (S.pairDiversityOrder m mHat)
        (S.pairDeltaMin N0 m mHat h) *
        ∏ p : Fin K × Bool, (1 + S.pairElemSnr N0 m mHat p ^ 2)⁻¹ := by rfl

/-- Literal Eq. (16) Taricco–Biglieri weight (`main.tex:639-643`) with
`Nat.choose (G - 1 + l) G`. -/
def paperTariccoBiglieriB (G : ℕ) (δ : ℝ) : ℝ :=
  (4 : ℝ)⁻¹ ^ G *
    ∑ l ∈ Finset.range G, (Nat.choose (G - 1 + l) G : ℝ) * (2 / (1 + δ)) ^ (G - l)
/-- Definitional unfolding of `paperTariccoBiglieriB`. -/
theorem paperTariccoBiglieriB_def (G : ℕ) (δ : ℝ) :
    paperTariccoBiglieriB G δ = (4 : ℝ)⁻¹ ^ G *
      ∑ l ∈ Finset.range G, (Nat.choose (G - 1 + l) G : ℝ) * (2 / (1 + δ)) ^ (G - l) := by rfl
/-- Literal Eq. (16) vanishes identically at `G = 1`. -/
theorem paperTariccoBiglieriB_one_eq_zero (δ : ℝ) : paperTariccoBiglieriB 1 δ = 0 := by
  simp [paperTariccoBiglieriB_def]
/-- Counterexample refuting Eq. (16) `paperTariccoBiglieriB` at `G = 1, δ = 0` (`1/2 ≠ 0`). -/
theorem not_tariccoBiglieriB_eq_paper :
    ProbabilityTheory.tariccoBiglieriB 1 0 ≠ paperTariccoBiglieriB 1 0 := by
  rw [ProbabilityTheory.tariccoBiglieriB_one, paperTariccoBiglieriB_one_eq_zero]; norm_num
/-- Counterexample refuting `main.tex:654`: for `1 ≤ G` and `0 ≤ δ < 1`,
`tariccoBiglieriB G δ > 4^{-G} * Nat.choose (2 * G - 1) G`. -/
theorem not_tariccoBiglieriB_le_one_right {G : ℕ} (hG : 1 ≤ G) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ¬ ProbabilityTheory.tariccoBiglieriB G δ ≤
      (4 : ℝ)⁻¹ ^ G * (Nat.choose (2 * G - 1) G : ℝ) := by
  rw [← ProbabilityTheory.tariccoBiglieriB_one_right hG, not_le,
    ProbabilityTheory.tariccoBiglieriB_def, ProbabilityTheory.tariccoBiglieriB_def]
  refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun l _ ↦ ?_) ⟨0, Finset.mem_range.mpr hG, ?_⟩)
    (by positivity)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
      (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)) _) (Nat.cast_nonneg _)
  · simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, tsub_zero]
    rw [show (2 : ℝ) / (1 + 1) = 1 by norm_num, one_pow]
    exact one_lt_pow₀ ((one_lt_div (by linarith)).mpr (by linarith)) (Nat.ne_of_gt hG)

/-- Literal Eq. (19) coding gain (`main.tex:671`) with `(S.pairElemDist m mHat p)⁻¹ ^ 2`. -/
def ScmaCodebookSystem.paperPairCodingGainEq19 (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) : ℝ :=
  (Nat.choose (2 * S.pairDiversityOrder m mHat - 1) (S.pairDiversityOrder m mHat) : ℝ) *
    ∏ p ∈ S.pairActiveCoords m mHat, (S.pairElemDist m mHat p)⁻¹ ^ 2
/-- Definitional unfolding of `ScmaCodebookSystem.paperPairCodingGainEq19`. -/
theorem ScmaCodebookSystem.paperPairCodingGainEq19_def (S : ScmaCodebookSystem K J N M)
    (m mHat : Fin J → Fin M) :
    S.paperPairCodingGainEq19 m mHat =
      (Nat.choose (2 * S.pairDiversityOrder m mHat - 1) (S.pairDiversityOrder m mHat) : ℝ) *
        ∏ p ∈ S.pairActiveCoords m mHat, (S.pairElemDist m mHat p)⁻¹ ^ 2 := by rfl

private def counterExCodebook (a : ℝ) : ScmaCodebookSystem 1 1 1 2 where
  graph := ⟨fun _ ↦ ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  userCode _ m _ := if m = 0 then 0 else (a : ℂ)

private lemma counterEx_sparseCodeword (a : ℝ) (m : Fin 2) :
    (counterExCodebook a).sparseCodeword 0 m 0 = if m = 0 then 0 else (a : ℂ) := by
  rw [ScmaCodebookSystem.sparseCodeword_apply, Fin.sum_univ_one]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

private lemma counterEx_pairElemDist (a : ℝ) (p : Fin 1 × Bool) :
    (counterExCodebook a).pairElemDist (fun _ ↦ 0) (fun _ ↦ 1) p =
      if p = (0, false) then a ^ 2 else 0 := by
  rcases p with ⟨i, l⟩; fin_cases i
  cases l <;> simp [ScmaCodebookSystem.iqVec_apply, counterEx_sparseCodeword]

private lemma counterEx_active {a : ℝ} (ha : a ≠ 0) :
    (counterExCodebook a).pairActiveCoords (fun _ ↦ 0) (fun _ ↦ 1) = {(0, false)} := by
  ext ⟨i, l⟩; fin_cases i
  simp only [ScmaCodebookSystem.pairActiveCoords_def, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_singleton, counterEx_pairElemDist]
  cases l
  · simp [ha]
  · simp

private lemma counterEx_lt_pep {a N0 : ℝ} (ha : a ≠ 0) (hN0 : 0 < N0) :
    (4 * (1 + a ^ 2 / (4 * N0)))⁻¹ <
      (counterExCodebook a).pairwiseErrorProb N0 (fun _ ↦ 0) (fun _ ↦ 1) := by
  set γ : ℝ := a ^ 2 / (4 * N0); have hγ : 0 < γ := by positivity
  rw [(counterExCodebook a).pairwiseErrorProb_eq_craigIntegral_active hN0.le, counterEx_active ha]
  simp only [Finset.prod_singleton, ScmaCodebookSystem.pairElemSnr_def,
    counterEx_pairElemDist, ↓reduceIte]
  have hfun : (fun t : ℝ ↦ (t ^ 2 + 1)⁻¹ * (1 + γ * (t ^ 2 + 1))⁻¹) =
      fun t : ℝ ↦ (1 + γ)⁻¹ * ((t ^ 2 + 1) * (1 + (γ / (1 + γ)) * t ^ 2) ^ 1)⁻¹ := by
    ext t; have : 1 + γ ≠ 0 := by positivity
    rw [pow_one, ← mul_inv]; field_simp; ring
  rw [hfun, integral_const_mul, mul_left_comm,
    ProbabilityTheory.alouiniSimon_integral_eq (G := 1) le_rfl (by positivity),
    ProbabilityTheory.tariccoBiglieriB_one]
  have hsq : Real.sqrt (γ / (1 + γ)) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow, div_lt_one (by positivity)]; linarith)
  have h2 : (1 / 4 : ℝ) < (1 / 2) * (1 + Real.sqrt (γ / (1 + γ)))⁻¹ := by
    have : (2 : ℝ)⁻¹ < (1 + Real.sqrt (γ / (1 + γ)))⁻¹ :=
      (inv_lt_inv₀ (by norm_num) (by positivity)).mpr (by linarith)
    linarith
  rw [mul_inv, mul_comm (4 : ℝ)⁻¹, show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
  exact mul_lt_mul_of_pos_left h2 (inv_pos.mpr (by positivity))

/-- Counterexample refuting literal Eq. (15) `paperPepUpperBoundEq15` at `N0 = 1 / 40`. -/
theorem not_pairwiseErrorProb_le_paperPepUpperBoundEq15 :
    ∃ (S : ScmaCodebookSystem 1 1 1 2) (N0 : ℝ) (_ : 0 < N0) (m mHat : Fin 1 → Fin 2)
      (h : (S.pairActiveCoords m mHat).Nonempty),
      ¬ S.pairwiseErrorProb N0 m mHat ≤ S.paperPepUpperBoundEq15 N0 m mHat h := by
  have hact : ((counterExCodebook 1).pairActiveCoords (fun _ ↦ 0) (fun _ ↦ 1)).Nonempty :=
    by rw [counterEx_active one_ne_zero]; exact Finset.singleton_nonempty _
  refine ⟨counterExCodebook 1, 1 / 40, by norm_num, fun _ ↦ 0, fun _ ↦ 1, hact, not_le.mpr ?_⟩
  have hlb := counterEx_lt_pep (a := 1) (N0 := 1 / 40) one_ne_zero (by norm_num)
  have hub : (counterExCodebook 1).paperPepUpperBoundEq15 (1 / 40) (fun _ ↦ 0) (fun _ ↦ 1) hact =
      11 / 4242 := by
    simp only [ScmaCodebookSystem.paperPepUpperBoundEq15_def,
      ScmaCodebookSystem.pairDiversityOrder_def, ScmaCodebookSystem.pairDeltaMin_def,
      counterEx_active one_ne_zero, Finset.card_singleton, Finset.inf'_singleton,
      ScmaCodebookSystem.pairDeltaCoord_def, ScmaCodebookSystem.pairElemSnr_def,
      counterEx_pairElemDist, ↓reduceIte, ProbabilityTheory.tariccoBiglieriB_one,
      Fintype.prod_prod_type, Fin.prod_univ_one, Fintype.prod_bool]
    norm_num
  linarith [hlb, hub]

/-- Counterexample showing `paperPairCodingGainEq19 ≠ pairCodingGain`. -/
theorem not_paperPairCodingGainEq19_eq_pairCodingGain :
    ∃ (S : ScmaCodebookSystem 1 1 1 2) (m mHat : Fin 1 → Fin 2),
      (S.pairActiveCoords m mHat).Nonempty ∧
        S.paperPairCodingGainEq19 m mHat ≠ S.pairCodingGain m mHat := by
  refine ⟨counterExCodebook 2, fun _ ↦ 0, fun _ ↦ 1, ?_, ?_⟩
  · rw [counterEx_active (by norm_num)]; exact Finset.singleton_nonempty _
  · simp only [ScmaCodebookSystem.paperPairCodingGainEq19_def,
    ScmaCodebookSystem.pairCodingGain_def,
      ScmaCodebookSystem.pairDiversityOrder_def, counterEx_active (by norm_num : (2 : ℝ) ≠ 0),
      Finset.card_singleton, Finset.prod_singleton, counterEx_pairElemDist, ↓reduceIte]
    norm_num

/-- Counterexample refuting the Eq. (19) `|τ|⁻²` power bound at `τ = 4, N0 = 1 / 100`. -/
theorem not_pairwiseErrorProb_le_paperPairCodingGainEq19_mul_pow :
    ∃ (S : ScmaCodebookSystem 1 1 1 2) (N0 : ℝ) (_ : 0 < N0) (m mHat : Fin 1 → Fin 2),
      (S.pairActiveCoords m mHat).Nonempty ∧
        ¬ S.pairwiseErrorProb N0 m mHat ≤
          S.paperPairCodingGainEq19 m mHat * N0 ^ S.pairDiversityOrder m mHat := by
  refine ⟨counterExCodebook 2, 1 / 100, by norm_num, fun _ ↦ 0, fun _ ↦ 1, ?_, not_le.mpr ?_⟩
  · rw [counterEx_active (by norm_num)]; exact Finset.singleton_nonempty _
  · have hlb := counterEx_lt_pep (a := 2) (N0 := 1 / 100) (by norm_num) (by norm_num)
    simp only [ScmaCodebookSystem.paperPairCodingGainEq19_def,
      ScmaCodebookSystem.pairDiversityOrder_def, counterEx_active (by norm_num : (2 : ℝ) ≠ 0),
      Finset.card_singleton, Finset.prod_singleton, counterEx_pairElemDist, ↓reduceIte]
    norm_num at hlb ⊢; linarith

end PepBounds

/-! ### 4. Average Bit Error Rate (ABER) Union Bound (Eq. (20)) -/
section AberUnionBound
variable {K J N M b : ℕ}

/-- ABER union bound (Eq. (20)) with `b` bits per user symbol. -/
def aberUnionBound (B : BitCodebookSystem K J N M b) (N0 : ℝ) : ℝ :=
  ((M ^ J : ℝ) * (J : ℝ) * (b : ℝ))⁻¹ *
    ∑ m : Fin J → Fin M, ∑ mHat ∈ Finset.univ.erase m,
      (B.msgHammingDist m mHat : ℝ) * B.toScmaCodebookSystem.pairwiseErrorProb N0 m mHat
/-- Definitional unfolding of `aberUnionBound`. -/
theorem aberUnionBound_def (B : BitCodebookSystem K J N M b) (N0 : ℝ) :
    aberUnionBound B N0 = ((M ^ J : ℝ) * (J : ℝ) * (b : ℝ))⁻¹ *
      ∑ m : Fin J → Fin M, ∑ mHat ∈ Finset.univ.erase m,
        (B.msgHammingDist m mHat : ℝ) * B.toScmaCodebookSystem.pairwiseErrorProb N0 m mHat := by rfl

/-- ABER union bound written literally with `Real.log M / Real.log 2` (Eq. (20)). -/
def aberUnionBoundLog2 (B : BitCodebookSystem K J N M b) (N0 : ℝ) : ℝ :=
  ((M ^ J : ℝ) * (J : ℝ) * (Real.log (M : ℝ) / Real.log 2))⁻¹ *
    ∑ m : Fin J → Fin M, ∑ mHat ∈ Finset.univ.erase m,
      (B.msgHammingDist m mHat : ℝ) * B.toScmaCodebookSystem.pairwiseErrorProb N0 m mHat
/-- Definitional unfolding of `aberUnionBoundLog2`. -/
theorem aberUnionBoundLog2_def (B : BitCodebookSystem K J N M b) (N0 : ℝ) :
    aberUnionBoundLog2 B N0 = ((M ^ J : ℝ) * (J : ℝ) * (Real.log (M : ℝ) / Real.log 2))⁻¹ *
      ∑ m : Fin J → Fin M, ∑ mHat ∈ Finset.univ.erase m,
        (B.msgHammingDist m mHat : ℝ) * B.toScmaCodebookSystem.pairwiseErrorProb N0 m mHat := by rfl

/-- `aberUnionBoundLog2` agrees with `aberUnionBound` whenever `M = 2 ^ b`. -/
theorem aberUnionBoundLog2_eq_aberUnionBound (B : BitCodebookSystem K J N M b)
    (hM : M = 2 ^ b) (N0 : ℝ) : aberUnionBoundLog2 B N0 = aberUnionBound B N0 := by
  have hlog : Real.log (M : ℝ) / Real.log 2 = (b : ℝ) := by
    rw [hM]; push_cast
    rw [Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  rw [aberUnionBoundLog2_def, aberUnionBound_def, hlog]

/-- Maximum-likelihood squared-distance metric `∑ p, (y p - √(s p) * w_hat p)^2`. -/
def ScmaCodebookSystem.mlMetric (S : ScmaCodebookSystem K J N M)
    (s y : Fin K × Bool → ℝ) (mHat : Fin J → Fin M) : ℝ :=
  ∑ p : Fin K × Bool, (y p - Real.sqrt (s p) * S.iqVec mHat p) ^ 2
/-- Definitional unfolding of `ScmaCodebookSystem.mlMetric`. -/
theorem ScmaCodebookSystem.mlMetric_def (S : ScmaCodebookSystem K J N M)
    (s y : Fin K × Bool → ℝ) (mHat : Fin J → Fin M) :
    S.mlMetric s y mHat =
      ∑ p : Fin K × Bool, (y p - Real.sqrt (s p) * S.iqVec mHat p) ^ 2 := by rfl

private def mlCands (S : ScmaCodebookSystem K J N M) [NeZero M] (s y : Fin K × Bool → ℝ) :
    Finset (Fin (Fintype.card (Fin J → Fin M))) :=
  let e := Fintype.equivFin (Fin J → Fin M)
  Finset.univ.filter fun idx ↦ S.mlMetric s y (e.symm idx) =
    Finset.univ.inf' Finset.univ_nonempty (S.mlMetric s y)

private lemma mlCands_nonempty (S : ScmaCodebookSystem K J N M) [NeZero M]
    (s y : Fin K × Bool → ℝ) : (mlCands S s y).Nonempty := by
  let e := Fintype.equivFin (Fin J → Fin M)
  obtain ⟨m₀, _, hm₀⟩ := Finset.exists_min_image Finset.univ (S.mlMetric s y) Finset.univ_nonempty
  refine ⟨e m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [e.symm_apply_apply]
  exact le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun m' _ ↦ hm₀ m' (Finset.mem_univ _))
    (Finset.inf'_le _ (Finset.mem_univ m₀))

/-- Deterministic maximum-likelihood decoder selecting a global minimizer of `S.mlMetric s y`. -/
def ScmaCodebookSystem.mlDecode (S : ScmaCodebookSystem K J N M) [NeZero M]
    (s y : Fin K × Bool → ℝ) : Fin J → Fin M :=
  (Fintype.equivFin (Fin J → Fin M)).symm ((mlCands S s y).min' (mlCands_nonempty S s y))

/-- Every decoded candidate `mlDecode S s y` minimizes `mlMetric s y`. -/
theorem ScmaCodebookSystem.mlMetric_mlDecode_le (S : ScmaCodebookSystem K J N M) [NeZero M]
    (s y : Fin K × Bool → ℝ) (m' : Fin J → Fin M) :
    S.mlMetric s y (S.mlDecode s y) ≤ S.mlMetric s y m' := by
  have hmem := Finset.min'_mem (mlCands S s y) (mlCands_nonempty S s y)
  simp only [mlCands, Finset.mem_filter] at hmem
  exact hmem.2.trans_le (Finset.inf'_le _ (Finset.mem_univ m'))

private lemma mlDecode_eq_iff (S : ScmaCodebookSystem K J N M) [NeZero M]
    (s y : Fin K × Bool → ℝ) (mHat : Fin J → Fin M) :
    S.mlDecode s y = mHat ↔ (∀ m', S.mlMetric s y mHat ≤ S.mlMetric s y m') ∧
      ∀ m', Fintype.equivFin (Fin J → Fin M) m' < Fintype.equivFin (Fin J → Fin M) mHat →
        S.mlMetric s y mHat < S.mlMetric s y m' := by
  let e := Fintype.equivFin (Fin J → Fin M)
  constructor
  · intro hdec
    refine ⟨fun m' ↦ hdec ▸ S.mlMetric_mlDecode_le s y m', fun m' hlt ↦ ?_⟩
    refine lt_of_le_of_ne (hdec ▸ S.mlMetric_mlDecode_le s y m') fun heq ↦ ?_
    have hm' := Finset.min'_mem (mlCands S s y) (mlCands_nonempty S s y)
    simp only [mlCands, Finset.mem_filter] at hm'
    have hmem : e m' ∈ mlCands S s y := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [e.symm_apply_apply, ← heq, ← hdec]; exact hm'.2
    have hmin : (mlCands S s y).min' (mlCands_nonempty S s y) = e mHat := by
      rw [← hdec]; unfold ScmaCodebookSystem.mlDecode; exact (e.apply_symm_apply _).symm
    exact absurd (Finset.min'_le _ _ hmem) (not_le.mpr (hmin ▸ hlt))
  · rintro ⟨hle, hlt⟩
    have hopt : S.mlMetric s y mHat =
        Finset.univ.inf' Finset.univ_nonempty (S.mlMetric s y) :=
      le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun m' _ ↦ hle m')
        (Finset.inf'_le _ (Finset.mem_univ mHat))
    have hmem : e mHat ∈ mlCands S s y := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [e.symm_apply_apply]; exact hopt
    have hmin_eq : (mlCands S s y).min' (mlCands_nonempty S s y) = e mHat := by
      refine le_antisymm (Finset.min'_le _ _ hmem) (Finset.le_min' _ _ _ fun idx hidx ↦ ?_)
      by_contra! hlt_idx
      have hidx_eq : S.mlMetric s y (e.symm idx) =
          Finset.univ.inf' Finset.univ_nonempty (S.mlMetric s y) := (Finset.mem_filter.mp hidx).2
      have := hlt (e.symm idx) (show e (e.symm idx) < e mHat by rwa [e.apply_symm_apply])
      linarith
    unfold ScmaCodebookSystem.mlDecode; rw [hmin_eq, e.symm_apply_apply]

private lemma measurable_comp_mlDecode (S : ScmaCodebookSystem K J N M) [NeZero M]
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {fs fy : α → Fin K × Bool → ℝ}
    (hfs : Measurable fs) (hfy : Measurable fy) (g : (Fin J → Fin M) → β) :
    Measurable fun a ↦ g (S.mlDecode (fs a) (fy a)) := by
  classical
  let e := Fintype.equivFin (Fin J → Fin M)
  have hm : ∀ m' : Fin J → Fin M, Measurable fun a ↦ S.mlMetric (fs a) (fy a) m' := fun m' ↦ by
    unfold ScmaCodebookSystem.mlMetric
    exact Finset.measurable_sum _ fun p _ ↦ (((measurable_pi_apply p).comp hfy).sub
      ((Real.continuous_sqrt.measurable.comp ((measurable_pi_apply p).comp hfs)).mul
        measurable_const)).pow_const 2
  have hfib : ∀ mHat, MeasurableSet {a | S.mlDecode (fs a) (fy a) = mHat} := fun mHat ↦ by
    have heq : {a | S.mlDecode (fs a) (fy a) = mHat} =
        (⋂ m', {a | S.mlMetric (fs a) (fy a) mHat ≤ S.mlMetric (fs a) (fy a) m'}) ∩
          ⋂ m', ⋂ _ : e m' < e mHat,
            {a | S.mlMetric (fs a) (fy a) mHat < S.mlMetric (fs a) (fy a) m'} := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, mlDecode_eq_iff]; rfl
    rw [heq]
    exact (MeasurableSet.iInter fun m' ↦ measurableSet_le (hm mHat) (hm m')).inter
      (MeasurableSet.iInter fun m' ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt (hm mHat)
        (hm m'))
  intro s _
  have hpre : (fun a ↦ g (S.mlDecode (fs a) (fy a))) ⁻¹' s =
      ⋃ mHat ∈ (Finset.univ.filter fun mHat ↦ g mHat ∈ s),
        {a | S.mlDecode (fs a) (fy a) = mHat} := by ext a; simp
  rw [hpre]; exact Finset.measurableSet_biUnion _ fun mHat _ ↦ hfib mHat

/-- Average bit error rate (ABER) of the deterministic maximum-likelihood receiver `mlDecode`. -/
def BitCodebookSystem.mlBitErrorRate (B : BitCodebookSystem K J N M b) [NeZero M] (N0 : ℝ) : ℝ :=
  ((M ^ J : ℝ) * (J : ℝ) * (b : ℝ))⁻¹ * ∑ m : Fin J → Fin M,
    ∫ s : Fin K × Bool → ℝ, ∫ y : Fin K × Bool → ℝ,
      (B.msgHammingDist m (B.toScmaCodebookSystem.mlDecode s y) : ℝ)
        ∂ssdConditionalMeasure N0 s (B.iqVec m) ∂rayleighGainMeasure K
/-- Definitional unfolding of `BitCodebookSystem.mlBitErrorRate`. -/
theorem BitCodebookSystem.mlBitErrorRate_def (B : BitCodebookSystem K J N M b) [NeZero M]
    (N0 : ℝ) :
    B.mlBitErrorRate N0 = ((M ^ J : ℝ) * (J : ℝ) * (b : ℝ))⁻¹ * ∑ m : Fin J → Fin M,
      ∫ s : Fin K × Bool → ℝ, ∫ y : Fin K × Bool → ℝ,
        (B.msgHammingDist m (B.toScmaCodebookSystem.mlDecode s y) : ℝ)
          ∂ssdConditionalMeasure N0 s (B.iqVec m) ∂rayleighGainMeasure K := by rfl

/-- ABER union bound (Eq. (20)): for `0 < N0` and injective `iqVec`,
`B.mlBitErrorRate N0 ≤ aberUnionBound B N0`. -/
theorem BitCodebookSystem.mlBitErrorRate_le_aberUnionBound (B : BitCodebookSystem K J N M b)
    [NeZero M] {N0 : ℝ} (hN0 : 0 < N0) (hInj : Function.Injective B.toScmaCodebookSystem.iqVec) :
    B.mlBitErrorRate N0 ≤ aberUnionBound B N0 := by
  rw [mlBitErrorRate_def, aberUnionBound_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (by positivity)
  let S := B.toScmaCodebookSystem
  let d : (Fin J → Fin M) → ℝ := fun m' ↦ (B.msgHammingDist m m' : ℝ)
  have hint_s : Integrable (fun s : Fin K × Bool → ℝ ↦ ∫ y : Fin K × Bool → ℝ,
      d (S.mlDecode s y) ∂ssdConditionalMeasure N0 s (S.iqVec m)) (rayleighGainMeasure K) := by
    have hrew : (fun s : Fin K × Bool → ℝ ↦ ∫ y : Fin K × Bool → ℝ,
        d (S.mlDecode s y) ∂ssdConditionalMeasure N0 s (S.iqVec m)) =
        fun s ↦ ∫ n : Fin K × Bool → ℝ, d (S.mlDecode s
          (fun p ↦ Real.sqrt (s p) * S.iqVec m p + n p)) ∂awgnRealMeasure K N0 := by
      ext s
      have hm_add : Measurable (fun (n : Fin K × Bool → ℝ) p ↦
          Real.sqrt (s p) * S.iqVec m p + n p) :=
        Measurable.of_eval fun p ↦ measurable_const.add (measurable_pi_apply p)
      have hm_d : Measurable (fun y ↦ d (S.mlDecode s y)) :=
        measurable_comp_mlDecode S measurable_const (measurable_id : Measurable fun y ↦ y) d
      rw [ssdConditionalMeasure_eq_map_add,
        MeasureTheory.integral_map hm_add.aemeasurable hm_d.stronglyMeasurable.aestronglyMeasurable]
    rw [hrew]
    have hm_prod : StronglyMeasurable (Function.uncurry fun s n : Fin K × Bool → ℝ ↦
        d (S.mlDecode s (fun p ↦ Real.sqrt (s p) * S.iqVec m p + n p))) :=
      (measurable_comp_mlDecode S measurable_fst (Measurable.of_eval fun p ↦
        ((Real.continuous_sqrt.measurable.comp ((measurable_pi_apply p).comp measurable_fst)).mul
          measurable_const).add ((measurable_pi_apply p).comp measurable_snd)) d).stronglyMeasurable
    refine (integrable_const ((J * b : ℕ) : ℝ)).mono'
      hm_prod.integral_prod_right.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
    have hnn : 0 ≤ ∫ n, d (S.mlDecode s (fun p ↦ Real.sqrt (s p) * S.iqVec m p + n p))
        ∂awgnRealMeasure K N0 := integral_nonneg fun _ ↦ Nat.cast_nonneg _
    rw [Real.norm_of_nonneg hnn]
    calc ∫ n, d (S.mlDecode s (fun p ↦ Real.sqrt (s p) * S.iqVec m p + n p))
          ∂awgnRealMeasure K N0
        ≤ ∫ _n, ((J * b : ℕ) : ℝ) ∂awgnRealMeasure K N0 :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Nat.cast_nonneg _) (integrable_const _)
            (ae_of_all _ fun n ↦ Nat.cast_le.mpr (B.msgHammingDist_le m _))
      _ = ((J * b : ℕ) : ℝ) := by simp
  have hint_rhs : Integrable (fun s : Fin K × Bool → ℝ ↦ ∑ mHat ∈ Finset.univ.erase m,
      d mHat * S.condPairwiseErrorProb N0 s m mHat) (rayleighGainMeasure K) :=
    MeasureTheory.integrable_finsetSum _ fun mHat _ ↦
      (integrable_condPairwiseErrorProb S N0 m mHat).const_mul _
  have hpt : ∀ᵐ s ∂rayleighGainMeasure K,
      (∫ y, d (S.mlDecode s y) ∂ssdConditionalMeasure N0 s (S.iqVec m)) ≤
        ∑ mHat ∈ Finset.univ.erase m, d mHat * S.condPairwiseErrorProb N0 s m mHat := by
    refine (ae_pos_rayleighGainMeasure K).mono fun s hs ↦ ?_
    let μ := ssdConditionalMeasure N0 s (S.iqVec m)
    have hint_y : Integrable (fun y ↦ d (S.mlDecode s y)) μ :=
      (integrable_const ((J * b : ℕ) : ℝ)).mono'
        (measurable_comp_mlDecode S measurable_const (measurable_id : Measurable fun y ↦ y) d
          ).stronglyMeasurable.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact Nat.cast_le.mpr (B.msgHammingDist_le _ _))
    have hbound_y : ∀ y : Fin K × Bool → ℝ, d (S.mlDecode s y) ≤
        ∑ mHat ∈ Finset.univ.erase m, d mHat *
          Set.indicator {y' | S.mlMetric s y' mHat ≤ S.mlMetric s y' m} (fun _ ↦ 1) y := fun y ↦ by
      by_cases hdec : S.mlDecode s y = m
      · rw [hdec]; simp only [d, B.msgHammingDist_self, Nat.cast_zero]
        exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      · have hmem := Finset.mem_erase.mpr ⟨hdec, Finset.mem_univ _⟩
        have hle : y ∈ {y' | S.mlMetric s y' (S.mlDecode s y) ≤ S.mlMetric s y' m} :=
          S.mlMetric_mlDecode_le s y m
        calc d (S.mlDecode s y)
            = d (S.mlDecode s y) * Set.indicator
                {y' | S.mlMetric s y' (S.mlDecode s y) ≤ S.mlMetric s y' m} (fun _ ↦ 1) y := by
              rw [Set.indicator_of_mem hle, mul_one]
          _ ≤ ∑ mHat ∈ Finset.univ.erase m, d mHat *
                Set.indicator {y' | S.mlMetric s y' mHat ≤ S.mlMetric s y' m} (fun _ ↦ 1) y :=
              Finset.single_le_sum
                (f := fun mHat ↦ d mHat * Set.indicator
                  {y' | S.mlMetric s y' mHat ≤ S.mlMetric s y' m} (fun _ ↦ 1) y)
                (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
                  (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)) hmem
    have hmeas_y : ∀ mHat : Fin J → Fin M,
        MeasurableSet {y' : Fin K × Bool → ℝ | S.mlMetric s y' mHat ≤ S.mlMetric s y' m} :=
      fun mHat ↦ measurableSet_le
        (Continuous.measurable (by unfold ScmaCodebookSystem.mlMetric; fun_prop))
        (Continuous.measurable (by unfold ScmaCodebookSystem.mlMetric; fun_prop))
    have hint_ind : ∀ mHat ∈ Finset.univ.erase m, Integrable (fun y ↦ d mHat *
        Set.indicator {y' | S.mlMetric s y' mHat ≤ S.mlMetric s y' m} (fun _ ↦ 1) y) μ :=
      fun mHat _ ↦ (integrable_const (1 : ℝ) |>.indicator (hmeas_y mHat)).const_mul _
    calc ∫ y, d (S.mlDecode s y) ∂μ
        ≤ ∫ y, (∑ mHat ∈ Finset.univ.erase m, d mHat *
            Set.indicator {y' | S.mlMetric s y' mHat ≤ S.mlMetric s y' m} (fun _ ↦ 1) y) ∂μ :=
          integral_mono hint_y (MeasureTheory.integrable_finsetSum _ hint_ind) hbound_y
      _ = ∑ mHat ∈ Finset.univ.erase m,
            d mHat * μ.real {y' | S.mlMetric s y' mHat ≤ S.mlMetric s y' m} := by
          rw [MeasureTheory.integral_finsetSum _ hint_ind]
          refine Finset.sum_congr rfl fun mHat _ ↦ ?_
          rw [integral_const_mul, integral_indicator (hmeas_y mHat), setIntegral_const,
            smul_eq_mul, mul_one, Measure.real_def]
      _ = ∑ mHat ∈ Finset.univ.erase m, d mHat * S.condPairwiseErrorProb N0 s m mHat := by
          refine Finset.sum_congr rfl fun mHat hmHat ↦ ?_
          have hne : mHat ≠ m := (Finset.mem_erase.mp hmHat).1
          have hact : (S.pairActiveCoords m mHat).Nonempty := by
            by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hiq : S.iqVec m = S.iqVec mHat := funext fun p ↦ by
              have h0 := S.pairElemDist_eq_zero_of_notMem_pairActiveCoords
                (hempty ▸ Finset.notMem_empty p)
              rw [ScmaCodebookSystem.pairElemDist_def, sq_eq_zero_iff, sub_eq_zero] at h0; exact h0
            exact hne (hInj hiq).symm
          simp only [ScmaCodebookSystem.mlMetric_def]
          rw [S.condPairwiseErrorProb_eq_mlPairwiseErrorProb hN0 hs hact]
  calc ∫ s, ∫ y, d (S.mlDecode s y) ∂ssdConditionalMeasure N0 s (S.iqVec m) ∂rayleighGainMeasure K
      ≤ ∫ s, ∑ mHat ∈ Finset.univ.erase m, d mHat * S.condPairwiseErrorProb N0 s m mHat
          ∂rayleighGainMeasure K := integral_mono_ae hint_s hint_rhs hpt
    _ = ∑ mHat ∈ Finset.univ.erase m, d mHat * S.pairwiseErrorProb N0 m mHat := by
        rw [MeasureTheory.integral_finsetSum _ fun mHat _ ↦
          (integrable_condPairwiseErrorProb S N0 m mHat).const_mul _]
        refine Finset.sum_congr rfl fun mHat _ ↦ ?_
        rw [integral_const_mul, ScmaCodebookSystem.pairwiseErrorProb_def]

end AberUnionBound
end Papers.arxiv_2308_13330
end
