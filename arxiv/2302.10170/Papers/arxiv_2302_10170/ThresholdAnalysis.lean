module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sravan Kumar Ankireddy, S. Ashwin Hebbar,
Yihan Jiang, Hyeji Kim, Pramod Viswanath, "Compressed Error HARQ: Feedback Communication on
Noise-Asymmetric Channels", arXiv:2302.10170 (v1), https://arxiv.org/abs/2302.10170v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Papers.arxiv_2302_10170.CompressedErrorHARQ

import TauCeti.InformationTheory.Hamming

/-!
# Optimal Sparsity Threshold and Chase Combining Analysis

This module formalizes Appendix A (`Appendix.tex`, Equations (6)–(9)) of Ankireddy et al.,
*"Compressed Error HARQ: Feedback Communication on Noise-Asymmetric Channels"*
(`arXiv:2302.10170v1`):

1. **Chase combining effective SNR** (`Appendix.tex` lines 7–18, Equations (6)–(8)):
   round-$i$ effective SNR $S_i = S + 10 \log_{10} i$ (`chaseCombiningSnr`, Eq. (6)) and strict
   monotonicity, maximum HARQ effective SNR $S_H = S + 10 \log_{10} D$ (`harqMaxSnr`, Eq. (7)),
   maximum CE-HARQ round-$i$ effective SNR $S_i = S + 10 \log_{10}(D - i + 1)$
   (`ceHarqRoundMaxSnr`, Eq. (8)), strict SNR gap $S_i < S_H$ for $1 < i \le D$, and strict
   antitonicity in the round index $i$.
2. **i.i.d. Bernoulli error entropy and lowest FEC rate** (`Appendix.tex` lines 18–24,
   Equation (9)): length-$K$ error entropy
   $H(\mathbf{e}^{(i)}) = -K(\tau_i \log_2 \tau_i + (1 - \tau_i) \log_2(1 - \tau_i))$
   (`bernoulliErrorEntropy`), bridge to `Real.qaryEntropyBase 2` and to the base-$2$ Shannon
   entropy `pmfEntropyBase 2` of the $K$-fold i.i.d. Bernoulli($\tau$) product PMF
   `PMF.pi (fun _ : Fin K ↦ bernoulliBitPMF τ h0 h1)`, lowest FEC rate
   $R_i = H(\mathbf{e}^{(i)}) / N$ (`ceHarqLowestFecRate`), continuity, and strict monotonicity
   on $[0, 1/2]$.
3. **Analytical optimal sparsity threshold $\tau_i^\star$** (`Appendix.tex` line 26):
   favourable sparsity set `ceHarqFavorableSparsitySet`, optimal threshold
   `optimalSparsityThreshold`, downward closure, analytical optimality
   (`mem_ceHarqFavorableSparsitySet_of_ceHarqSelectMode`,
   `ceHarqSelectMode_optimalSparsityThreshold_iff`), and formal justifications for restricting
   $\tau \in [0, 1/2]$ and using `sSup` instead of `max`
   (`one_mem_unrestricted_favorable_of_nonempty`, `ceHarqFavorableSparsitySet_no_max`).
4. **Grid search threshold selection** (`Appendix.tex` lines 28–30):
   the 21-point candidate grid $\{0, 0.005, \dots, 0.1\} = \{\frac{5 k}{1000} \mid k \in
   \mathrm{Fin}\,21\}$ (`gridSearchThresholdCandidate`, `gridSearchThresholdGrid`) and grid-optimal
   threshold selection (`gridSearchBestThreshold`) minimizing simulated decoding error probability.

## Main declarations

* `Papers.arxiv_2302_10170.chaseCombiningSnr`, `Papers.arxiv_2302_10170.harqMaxSnr`,
  `Papers.arxiv_2302_10170.ceHarqRoundMaxSnr`,
  `Papers.arxiv_2302_10170.ceHarqRoundMaxSnr_lt_harqMaxSnr`,
  `Papers.arxiv_2302_10170.ceHarqRoundMaxSnr_strictAnti`
* `Papers.arxiv_2302_10170.bernoulliErrorEntropy`,
  `Papers.arxiv_2302_10170.ceHarqLowestFecRate`, `Papers.arxiv_2302_10170.bernoulliBitPMF`,
  `Papers.arxiv_2302_10170.pmfEntropyBase_pi_bernoulliBitPMF`,
  `Papers.arxiv_2302_10170.bernoulliErrorEntropy_eq_mul_qaryEntropyBase`,
  `Papers.arxiv_2302_10170.ceHarqLowestFecRate_eq_phyRate_mul_qaryEntropyBase`,
  `Papers.arxiv_2302_10170.continuous_ceHarqLowestFecRate`
* `Papers.arxiv_2302_10170.ceHarqFavorableSparsitySet`,
  `Papers.arxiv_2302_10170.optimalSparsityThreshold`,
  `Papers.arxiv_2302_10170.mem_ceHarqFavorableSparsitySet_of_le`,
  `Papers.arxiv_2302_10170.mem_ceHarqFavorableSparsitySet_of_ceHarqSelectMode`,
  `Papers.arxiv_2302_10170.one_mem_unrestricted_favorable_of_nonempty`,
  `Papers.arxiv_2302_10170.optimalSparsityThreshold_not_mem`,
  `Papers.arxiv_2302_10170.ceHarqFavorableSparsitySet_no_max`,
  `Papers.arxiv_2302_10170.ceHarqSelectMode_optimalSparsityThreshold_iff`
* `Papers.arxiv_2302_10170.gridSearchThresholdCandidate`,
  `Papers.arxiv_2302_10170.gridSearchThresholdGrid`,
  `Papers.arxiv_2302_10170.gridSearchBestThreshold`,
  `Papers.arxiv_2302_10170.gridSearchBestThreshold_mem_gridSearchThresholdGrid`,
  `Papers.arxiv_2302_10170.gridSearchBestThreshold_le`

## Source correspondence

* `Appendix.tex`, Appendix A (lines 2–30):
  - Equation (6) (line 9): `chaseCombiningSnr`, `chaseCombiningSnr_one`,
    `chaseCombiningSnr_strictMono`.
  - Equation (7) (line 15): `harqMaxSnr`.
  - Equation (8) (line 16): `ceHarqRoundMaxSnr`, `ceHarqRoundMaxSnr_one`,
    `ceHarqRoundMaxSnr_last`, `ceHarqRoundMaxSnr_lt_harqMaxSnr`, `ceHarqRoundMaxSnr_strictAnti`.
  - Equation (9) (lines 18–24): `bernoulliErrorEntropy`, `ceHarqLowestFecRate`,
    `bernoulliBitPMF`, `pmfEntropyBase_pi_bernoulliBitPMF`,
    `bernoulliErrorEntropy_eq_mul_qaryEntropyBase`,
    `ceHarqLowestFecRate_eq_phyRate_mul_qaryEntropyBase`, `continuous_ceHarqLowestFecRate`.
  - Analytical optimal threshold $\tau_i^\star$ (line 26): `ceHarqFavorableSparsitySet`,
    `optimalSparsityThreshold`, `mem_ceHarqFavorableSparsitySet_of_le`,
    `mem_ceHarqFavorableSparsitySet_of_ceHarqSelectMode`,
    `one_mem_unrestricted_favorable_of_nonempty`, `optimalSparsityThreshold_not_mem`,
    `ceHarqFavorableSparsitySet_no_max`, `ceHarqSelectMode_optimalSparsityThreshold_iff`.
  - Grid search threshold selection (lines 28–30): `gridSearchThresholdCandidate`,
    `gridSearchThresholdGrid`, `gridSearchBestThreshold`,
    `gridSearchBestThreshold_mem_gridSearchThresholdGrid`, `gridSearchBestThreshold_le`.

## Formalization Notes

* `Appendix.tex` (line 26) defines $\tau_i^\star$ as the "maximum value of sparsity $\tau_i$ such
  that $P_e(S_i, R_i) < P_e(S_H, R)$". Two clarifications are mathematically required and proved
  explicitly:
  1. **Symmetry domain $\tau \in [0, 1/2]$**: Since $H_2(\tau) = H_2(1 - \tau)$
     (`ceHarqLowestFecRate_one_sub`), without restricting to $[0, 1/2]$ every favourable $\tau$ has
     symmetric image $1 - \tau \in [1/2, 1]$, and $\tau = 1$ ($R_i = 0$) satisfies the strict
     inequality whenever the favourable set is nonempty and $P_e(S_i, \cdot)$ is monotone
     (`one_mem_unrestricted_favorable_of_nonempty`).
  2. **Supremum `sSup` vs. `max`**: Because $P_e(S_i, R_i) < P_e(S_H, R)$ is a strict inequality,
     under continuity of $R \mapsto P_e(S_i, R)$ and $P_e(S_H, R) \le P_e(S_i, K/N)$ (which holds
     for $1 < i \le D$ whenever $P_e$ is antitone in SNR), the favourable set is half-open on the
     right and has no maximum element (`ceHarqFavorableSparsitySet_no_max`), so `sSup` is
     strictly necessary.
-/

public section

noncomputable section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2302_10170

open InformationTheory

/-! ### Section 1: Chase Combining Effective SNR (Equations (6)–(8)) -/

section ChaseCombiningSnr

/-- **Equation (6)** (`Appendix.tex` line 9): effective SNR at the receiver at round $i$ under
Chase combining, $S_i = S + 10 \log_{10} i$, where $S$ is the SNR in the first round. -/
def chaseCombiningSnr (S : ℝ) (i : ℕ) : ℝ := S + 10 * Real.logb 10 (i : ℝ)

/-- Definitional unfolding of `chaseCombiningSnr`. -/
lemma chaseCombiningSnr_def (S : ℝ) (i : ℕ) :
    chaseCombiningSnr S i = S + 10 * Real.logb 10 (i : ℝ) := by rfl

/-- **Equation (7)** (`Appendix.tex` line 15): maximum possible effective SNR achieved by
conventional HARQ over a maximum of $D$ rounds, $S_H = S + 10 \log_{10} D$. -/
def harqMaxSnr (S : ℝ) (D : ℕ) : ℝ := S + 10 * Real.logb 10 (D : ℝ)

/-- Definitional unfolding of `harqMaxSnr`. -/
lemma harqMaxSnr_def (S : ℝ) (D : ℕ) :
    harqMaxSnr S D = S + 10 * Real.logb 10 (D : ℝ) := by rfl

/-- `harqMaxSnr S D` coincides with `chaseCombiningSnr S D`. -/
lemma harqMaxSnr_eq_chaseCombiningSnr (S : ℝ) (D : ℕ) :
    harqMaxSnr S D = chaseCombiningSnr S D := by rfl

/-- **Equation (8)** (`Appendix.tex` line 16): maximum possible effective SNR achieved by CE-HARQ
starting from round $i$ up to the maximum number of rounds $D$,
$S_i = S + 10 \log_{10}(D - i + 1)$. -/
def ceHarqRoundMaxSnr (S : ℝ) (D i : ℕ) : ℝ :=
  S + 10 * Real.logb 10 ((D - i + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `ceHarqRoundMaxSnr`. -/
lemma ceHarqRoundMaxSnr_def (S : ℝ) (D i : ℕ) :
    ceHarqRoundMaxSnr S D i = S + 10 * Real.logb 10 ((D - i + 1 : ℕ) : ℝ) := by rfl

/-- `ceHarqRoundMaxSnr S D i` coincides with `chaseCombiningSnr S (D - i + 1)`. -/
lemma ceHarqRoundMaxSnr_eq_chaseCombiningSnr (S : ℝ) (D i : ℕ) :
    ceHarqRoundMaxSnr S D i = chaseCombiningSnr S (D - i + 1) := by rfl

@[simp, grind =] theorem chaseCombiningSnr_one (S : ℝ) :
    chaseCombiningSnr S 1 = S := by simp [chaseCombiningSnr_def]

@[simp, grind =] theorem ceHarqRoundMaxSnr_one {D : ℕ} (hD : 1 ≤ D) (S : ℝ) :
    ceHarqRoundMaxSnr S D 1 = harqMaxSnr S D := by
  rw [ceHarqRoundMaxSnr_def, harqMaxSnr_def, Nat.sub_add_cancel hD]

@[simp, grind =] theorem ceHarqRoundMaxSnr_last (S : ℝ) (D : ℕ) :
    ceHarqRoundMaxSnr S D D = S := by simp [ceHarqRoundMaxSnr_def]

/-- Chase combining effective SNR $S_i = S + 10 \log_{10} i$ is strictly increasing in the round
count $i \ge 1$. -/
theorem chaseCombiningSnr_strictMono {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (S : ℝ) :
    chaseCombiningSnr S i < chaseCombiningSnr S j := by
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
  have hij_cast : (i : ℝ) < j := by exact_mod_cast hij
  rw [chaseCombiningSnr_def, chaseCombiningSnr_def]
  have hlog : Real.logb 10 (i : ℝ) < Real.logb 10 (j : ℝ) :=
    Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 10) (Set.mem_Ioi.mpr hi_pos)
      (Set.mem_Ioi.mpr (hi_pos.trans hij_cast)) hij_cast
  linarith

/-- **SNR gain loss when switching from HARQ to CE-HARQ in round $i > 1$**: for $1 < i \le D$,
the maximum effective SNR $S_i = S + 10 \log_{10}(D - i + 1)$ available to CE-HARQ is strictly
smaller than the full-horizon HARQ effective SNR $S_H = S + 10 \log_{10} D$. -/
theorem ceHarqRoundMaxSnr_lt_harqMaxSnr {D i : ℕ} (hi : 1 < i) (hiD : i ≤ D) (S : ℝ) :
    ceHarqRoundMaxSnr S D i < harqMaxSnr S D := by
  rw [ceHarqRoundMaxSnr_eq_chaseCombiningSnr, harqMaxSnr_eq_chaseCombiningSnr]
  exact chaseCombiningSnr_strictMono (by omega) (by omega) S

/-- For every round $1 \le i \le D$, $S_i \le S_H$. -/
theorem ceHarqRoundMaxSnr_le_harqMaxSnr {D i : ℕ} (hi : 1 ≤ i) (hiD : i ≤ D) (S : ℝ) :
    ceHarqRoundMaxSnr S D i ≤ harqMaxSnr S D := by
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rw [ceHarqRoundMaxSnr_one hiD]
  · exact (ceHarqRoundMaxSnr_lt_harqMaxSnr hlt hiD S).le

/-- The maximum remaining effective SNR $S_i = S + 10 \log_{10}(D - i + 1)$ strictly decreases as
the round index $i$ advances ($i < j \le D$). -/
theorem ceHarqRoundMaxSnr_strictAnti {D i j : ℕ} (hij : i < j) (hjD : j ≤ D) (S : ℝ) :
    ceHarqRoundMaxSnr S D j < ceHarqRoundMaxSnr S D i := by
  rw [ceHarqRoundMaxSnr_eq_chaseCombiningSnr, ceHarqRoundMaxSnr_eq_chaseCombiningSnr]
  exact chaseCombiningSnr_strictMono (by omega) (by omega) S

end ChaseCombiningSnr

/-! ### Section 2: i.i.d. Bernoulli Error Entropy and Lowest FEC Rate (Equation (9)) -/

section BernoulliErrorEntropy

private lemma sum_zmod_two {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]

/-- **Equation (9)** (`Appendix.tex` line 22): entropy of a length-$K$ error vector
$\mathbf{e}^{(i)}$ with i.i.d. bit errors of sparsity $\tau_i = |\mathbf{e}^{(i)}| / K$,
$H(\mathbf{e}^{(i)}) = -K(\tau \log_2 \tau + (1 - \tau) \log_2(1 - \tau))$. -/
def bernoulliErrorEntropy (K : ℕ) (τ : ℝ) : ℝ :=
  -(K : ℝ) * (τ * Real.logb 2 τ + (1 - τ) * Real.logb 2 (1 - τ))

/-- Definitional unfolding of `bernoulliErrorEntropy`. -/
lemma bernoulliErrorEntropy_def (K : ℕ) (τ : ℝ) :
    bernoulliErrorEntropy K τ =
      -(K : ℝ) * (τ * Real.logb 2 τ + (1 - τ) * Real.logb 2 (1 - τ)) := by rfl

/-- Lowest FEC rate $R_i = H(\mathbf{e}^{(i)}) / N$ achievable by CE-HARQ in round $i$ for a
length-$K$ error vector of sparsity $\tau$ transmitted over $N$ channel uses (`Appendix.tex`
line 18). -/
def ceHarqLowestFecRate (K N : ℕ) (τ : ℝ) : ℝ := bernoulliErrorEntropy K τ / (N : ℝ)

/-- Definitional unfolding of `ceHarqLowestFecRate`. -/
lemma ceHarqLowestFecRate_def (K N : ℕ) (τ : ℝ) :
    ceHarqLowestFecRate K N τ = bernoulliErrorEntropy K τ / (N : ℝ) := by rfl

/-- `ceHarqLowestFecRate K N τ` is `ceHarqEffectiveRate (bernoulliErrorEntropy K τ) N`. -/
lemma ceHarqLowestFecRate_eq_ceHarqEffectiveRate (K N : ℕ) (τ : ℝ) :
    ceHarqLowestFecRate K N τ = ceHarqEffectiveRate (bernoulliErrorEntropy K τ) N := by
  rw [ceHarqLowestFecRate_def, ceHarqEffectiveRate_def]

/-- Bridge to `Real.qaryEntropyBase 2 τ`: the i.i.d. error entropy `bernoulliErrorEntropy K τ`
equals $K \cdot H_2(\tau)$. -/
theorem bernoulliErrorEntropy_eq_mul_qaryEntropyBase (K : ℕ) (τ : ℝ) :
    bernoulliErrorEntropy K τ = (K : ℝ) * Real.qaryEntropyBase 2 τ := by
  rw [bernoulliErrorEntropy_def, Real.qaryEntropyBase_eq_logb]; norm_num; ring

/-- Bridge from `ceHarqLowestFecRate` to `ceHarqPhyRate` and `Real.qaryEntropyBase 2 τ`:
$R_i = (K / N) \cdot H_2(\tau) = R_{\mathrm{PHY}} \cdot H_2(\tau)$. -/
theorem ceHarqLowestFecRate_eq_phyRate_mul_qaryEntropyBase (K N : ℕ) (τ : ℝ) :
    ceHarqLowestFecRate K N τ = ceHarqPhyRate K N * Real.qaryEntropyBase 2 τ := by
  rw [ceHarqLowestFecRate_def, bernoulliErrorEntropy_eq_mul_qaryEntropyBase, ceHarqPhyRate_def,
    mul_div_right_comm]

/-- Single-bit Bernoulli($\tau$) probability mass function on `ZMod 2`, assigning probability
$1 - \tau$ to $0$ (no error) and probability $\tau$ to $1$ (bit error). -/
def bernoulliBitPMF (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) : PMF (ZMod 2) :=
  PMF.ofFintype
    (fun x : ZMod 2 ↦ if x = 0 then ENNReal.ofReal (1 - τ) else ENNReal.ofReal τ)
    (by
      rw [sum_zmod_two]
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [↓reduceIte, h10]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0, sub_add_cancel, ENNReal.ofReal_one])

/-- Definitional unfolding of `bernoulliBitPMF`. -/
lemma bernoulliBitPMF_def (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    (bernoulliBitPMF τ h0 h1 : ZMod 2 → ℝ≥0∞) =
      fun x : ZMod 2 ↦ if x = 0 then ENNReal.ofReal (1 - τ) else ENNReal.ofReal τ := by rfl

/-- Pointwise evaluation of `bernoulliBitPMF τ h0 h1`. -/
@[grind =] lemma bernoulliBitPMF_apply (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (x : ZMod 2) :
    bernoulliBitPMF τ h0 h1 x =
      if x = 0 then ENNReal.ofReal (1 - τ) else ENNReal.ofReal τ := by rfl

@[simp, grind =] lemma bernoulliBitPMF_apply_zero (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    bernoulliBitPMF τ h0 h1 0 = ENNReal.ofReal (1 - τ) := by rfl

@[simp, grind =] lemma bernoulliBitPMF_apply_one (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    bernoulliBitPMF τ h0 h1 1 = ENNReal.ofReal τ := by rfl

/-- Under the $K$-fold i.i.d. Bernoulli($\tau$) product distribution on `Fin K → ZMod 2`, the
probability mass of any error vector $\mathbf{e} \in \{0, 1\}^K$ is
$(1 - \tau)^{K - |\mathbf{e}|} \tau^{|\mathbf{e}|}$. -/
theorem toReal_pi_bernoulliBitPMF_apply {K : ℕ} (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (e : Fin K → ZMod 2) :
    (PMF.pi (fun _ : Fin K ↦ bernoulliBitPMF τ h0 h1) e).toReal =
      (1 - τ) ^ (K - hammingNorm e) * τ ^ hammingNorm e := by
  rw [PMF.pi_apply, ENNReal.toReal_prod]
  have hcongr : ∀ k : Fin K,
      (bernoulliBitPMF τ h0 h1 (e k)).toReal = if e k = 0 then 1 - τ else τ := fun k ↦ by
    by_cases hk : e k = 0 <;>
      simp [bernoulliBitPMF_apply, hk, ENNReal.toReal_ofReal, sub_nonneg.mpr h1, h0]
  simp_rw [hcongr]; simp

/-- The base-$2$ discrete Shannon entropy `pmfEntropyBase 2 (bernoulliBitPMF τ h0 h1)` of a single
Bernoulli($\tau$) error bit equals `Real.qaryEntropyBase 2 τ`. -/
theorem pmfEntropyBase_bernoulliBitPMF (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    pmfEntropyBase 2 (bernoulliBitPMF τ h0 h1) = Real.qaryEntropyBase 2 τ := by
  rw [pmfEntropyBase_def, sum_zmod_two, bernoulliBitPMF_apply_zero, bernoulliBitPMF_apply_one,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h1), ENNReal.toReal_ofReal h0,
    Real.qaryEntropyBase_eq_logb]
  norm_num; simp only [Real.negMulLog_def, Real.logb]; ring

/-- **Justification of Equation (9)** (`Appendix.tex` lines 20–24): the base-$2$ discrete Shannon
entropy `pmfEntropyBase 2` of an i.i.d. Bernoulli($\tau$) error vector
$\mathbf{e}^{(i)} \sim \mathrm{Bernoulli}(\tau)^{\otimes K}$ on `Fin K → ZMod 2` equals
`bernoulliErrorEntropy K τ`. -/
theorem pmfEntropyBase_pi_bernoulliBitPMF (K : ℕ) (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    pmfEntropyBase 2 (PMF.pi (fun _ : Fin K ↦ bernoulliBitPMF τ h0 h1)) =
      bernoulliErrorEntropy K τ := by
  rw [pmfEntropyBase_pi_const, pmfEntropyBase_bernoulliBitPMF,
    bernoulliErrorEntropy_eq_mul_qaryEntropyBase]

@[simp, grind =] theorem bernoulliErrorEntropy_zero (K : ℕ) :
    bernoulliErrorEntropy K 0 = 0 := by
  rw [bernoulliErrorEntropy_eq_mul_qaryEntropyBase, Real.qaryEntropyBase_zero, mul_zero]

@[simp, grind =] theorem bernoulliErrorEntropy_one (K : ℕ) :
    bernoulliErrorEntropy K 1 = 0 := by
  rw [bernoulliErrorEntropy_eq_mul_qaryEntropyBase, Real.qaryEntropyBase_one]; norm_num

/-- At maximum bit-error uncertainty $\tau = 1 / 2$, `bernoulliErrorEntropy K (1 / 2) = K`. -/
@[grind =] theorem bernoulliErrorEntropy_half (K : ℕ) :
    bernoulliErrorEntropy K (1 / 2) = K := by
  rw [bernoulliErrorEntropy_eq_mul_qaryEntropyBase, Real.qaryEntropyBase_two_half, mul_one]

/-- Symmetry of i.i.d. binary error entropy under $\tau \mapsto 1 - \tau$. -/
theorem bernoulliErrorEntropy_one_sub (K : ℕ) (τ : ℝ) :
    bernoulliErrorEntropy K (1 - τ) = bernoulliErrorEntropy K τ := by
  rw [bernoulliErrorEntropy_def, bernoulliErrorEntropy_def, sub_sub_cancel, add_comm]

@[simp, grind =] theorem ceHarqLowestFecRate_zero (K N : ℕ) :
    ceHarqLowestFecRate K N 0 = 0 := by simp [ceHarqLowestFecRate_def]

@[simp, grind =] theorem ceHarqLowestFecRate_one (K N : ℕ) :
    ceHarqLowestFecRate K N 1 = 0 := by simp [ceHarqLowestFecRate_def]

/-- At $\tau = 1 / 2$, the lowest CE-HARQ FEC rate equals the full HARQ PHY rate $K / N$. -/
@[grind =] theorem ceHarqLowestFecRate_half (K N : ℕ) :
    ceHarqLowestFecRate K N (1 / 2) = ceHarqPhyRate K N := by
  rw [ceHarqLowestFecRate_def, bernoulliErrorEntropy_half, ceHarqPhyRate_def]

/-- Symmetry of the lowest CE-HARQ FEC rate under $\tau \mapsto 1 - \tau$. -/
theorem ceHarqLowestFecRate_one_sub (K N : ℕ) (τ : ℝ) :
    ceHarqLowestFecRate K N (1 - τ) = ceHarqLowestFecRate K N τ := by
  rw [ceHarqLowestFecRate_def, bernoulliErrorEntropy_one_sub, ceHarqLowestFecRate_def]

/-- For $\tau \in [0, 1]$, the i.i.d. error entropy `bernoulliErrorEntropy K τ` is nonnegative. -/
theorem bernoulliErrorEntropy_nonneg (K : ℕ) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    0 ≤ bernoulliErrorEntropy K τ := by
  rw [bernoulliErrorEntropy_eq_mul_qaryEntropyBase]
  exact mul_nonneg (Nat.cast_nonneg K) (Real.qaryEntropyBase_nonneg 2 h0 h1)

/-- For $\tau \in [0, 1]$, the i.i.d. error entropy `bernoulliErrorEntropy K τ` is at most $K$. -/
theorem bernoulliErrorEntropy_le (K : ℕ) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    bernoulliErrorEntropy K τ ≤ K := by
  rw [bernoulliErrorEntropy_eq_mul_qaryEntropyBase]
  exact mul_le_of_le_one_right (Nat.cast_nonneg K)
    (Real.qaryEntropyBase_le_one (by decide : 2 ≤ 2) h0 h1)

/-- For $\tau \in [0, 1]$ with $\tau \neq 1 / 2$ and $0 < K$, the error entropy is strictly less
than $K$ bits. -/
theorem bernoulliErrorEntropy_lt {K : ℕ} (hK : 0 < K) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    (hne : τ ≠ 1 / 2) : bernoulliErrorEntropy K τ < K := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  rw [bernoulliErrorEntropy_eq_mul_qaryEntropyBase]
  have hlt : Real.qaryEntropyBase 2 τ < 1 :=
    Real.qaryEntropyBase_lt_one (by decide : 2 ≤ 2) h0 h1 (by norm_num; exact hne)
  exact (mul_lt_iff_lt_one_right hK_pos).mpr hlt

/-- For $\tau \in [0, 1]$, the CE-HARQ lowest FEC rate $R_i$ is nonnegative. -/
theorem ceHarqLowestFecRate_nonneg (K N : ℕ) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    0 ≤ ceHarqLowestFecRate K N τ := by
  rw [ceHarqLowestFecRate_def]
  exact div_nonneg (bernoulliErrorEntropy_nonneg K h0 h1) (Nat.cast_nonneg N)

/-- For $\tau \in [0, 1]$, the CE-HARQ lowest FEC rate $R_i = H(\mathbf{e}^{(i)}) / N$ never exceeds
the HARQ PHY rate $R = K / N$. -/
theorem ceHarqLowestFecRate_le_ceHarqPhyRate (K N : ℕ) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    ceHarqLowestFecRate K N τ ≤ ceHarqPhyRate K N := by
  rw [ceHarqLowestFecRate_def, ceHarqPhyRate_def]
  exact div_le_div_of_nonneg_right (bernoulliErrorEntropy_le K h0 h1) (Nat.cast_nonneg N)

/-- **Strict FEC rate reduction via error compression**: for every $\tau \in [0, 1]$ with
$\tau \neq 1 / 2$ and $0 < K, 0 < N$, the CE-HARQ lowest FEC rate $R_i = H(\mathbf{e}^{(i)}) / N$
is strictly smaller than the conventional HARQ coding rate $R = K / N$. -/
theorem ceHarqLowestFecRate_lt_ceHarqPhyRate {K N : ℕ} (hK : 0 < K) (hN : 0 < N)
    {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hne : τ ≠ 1 / 2) :
    ceHarqLowestFecRate K N τ < ceHarqPhyRate K N := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [ceHarqLowestFecRate_def, ceHarqPhyRate_def]
  exact div_lt_div_of_pos_right (bernoulliErrorEntropy_lt hK h0 h1 hne) hN_pos

/-- For $0 < K$, `bernoulliErrorEntropy K` is strictly increasing on $[0, 1 / 2]$. -/
theorem bernoulliErrorEntropy_strictMonoOn {K : ℕ} (hK : 0 < K) :
    StrictMonoOn (bernoulliErrorEntropy K) (Set.Icc 0 (1 / 2)) := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  intro x hx y hy hxy
  rw [bernoulliErrorEntropy_eq_mul_qaryEntropyBase, bernoulliErrorEntropy_eq_mul_qaryEntropyBase]
  have hhalf : (1 : ℝ) - 1 / (2 : ℕ) = 1 / 2 := by norm_num
  have hmono := Real.qaryEntropyBase_strictMonoOn (q := 2) (by decide)
  rw [hhalf] at hmono
  exact mul_lt_mul_of_pos_left (hmono hx hy hxy) hK_pos

/-- `bernoulliErrorEntropy K` is monotone non-decreasing on $[0, 1 / 2]$. -/
theorem bernoulliErrorEntropy_monoOn (K : ℕ) :
    MonotoneOn (bernoulliErrorEntropy K) (Set.Icc 0 (1 / 2)) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · intro x _ y _ _; simp [bernoulliErrorEntropy_def]
  · exact (bernoulliErrorEntropy_strictMonoOn hK).monotoneOn

/-- For $0 < K$ and $0 < N$, `ceHarqLowestFecRate K N` is strictly increasing on $[0, 1 / 2]$. -/
theorem ceHarqLowestFecRate_strictMonoOn {K N : ℕ} (hK : 0 < K) (hN : 0 < N) :
    StrictMonoOn (ceHarqLowestFecRate K N) (Set.Icc 0 (1 / 2)) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  intro x hx y hy hxy
  rw [ceHarqLowestFecRate_def, ceHarqLowestFecRate_def]
  exact div_lt_div_of_pos_right (bernoulliErrorEntropy_strictMonoOn hK hx hy hxy) hN_pos

/-- `ceHarqLowestFecRate K N` is monotone non-decreasing on $[0, 1 / 2]$. -/
theorem ceHarqLowestFecRate_monoOn (K N : ℕ) :
    MonotoneOn (ceHarqLowestFecRate K N) (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  rw [ceHarqLowestFecRate_def, ceHarqLowestFecRate_def]
  exact div_le_div_of_nonneg_right (bernoulliErrorEntropy_monoOn K hx hy hxy) (Nat.cast_nonneg N)

/-- `bernoulliErrorEntropy K` is continuous on $\mathbb{R}$. -/
theorem continuous_bernoulliErrorEntropy (K : ℕ) : Continuous (bernoulliErrorEntropy K) := by
  have heq : bernoulliErrorEntropy K =
      fun τ ↦ ((K : ℝ) / Real.log 2) * (Real.negMulLog τ + Real.negMulLog (1 - τ)) := by
    ext τ
    simp only [bernoulliErrorEntropy_def, Real.negMulLog_def, Real.logb]
    ring
  rw [heq]
  exact continuous_const.mul
    (Real.continuous_negMulLog.add
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)))

/-- `ceHarqLowestFecRate K N` is continuous on $\mathbb{R}$. -/
theorem continuous_ceHarqLowestFecRate (K N : ℕ) : Continuous (ceHarqLowestFecRate K N) :=
  (continuous_bernoulliErrorEntropy K).div_const (N : ℝ)

end BernoulliErrorEntropy

/-! ### Section 3: Analytical Optimal Sparsity Threshold $\tau_i^\star$ (`Appendix.tex` line 26) -/

section OptimalSparsityThreshold

/-- Set of error sparsities $\tau \in [0, 1 / 2]$ in round $i$ for which the expected bit error
rate $P_e(S_i, R_i)$ under CE-HARQ is strictly smaller than the expected bit error rate
$P_e(S_H, R)$ under conventional HARQ (`Appendix.tex` line 26). -/
def ceHarqFavorableSparsitySet (Pe : ℝ → ℝ → ℝ) (S : ℝ) (K N D i : ℕ) : Set ℝ :=
  {τ ∈ Set.Icc 0 (1 / 2) |
    Pe (ceHarqRoundMaxSnr S D i) (ceHarqLowestFecRate K N τ) <
      Pe (harqMaxSnr S D) (ceHarqPhyRate K N)}

/-- Definitional unfolding of `ceHarqFavorableSparsitySet`. -/
lemma ceHarqFavorableSparsitySet_def (Pe : ℝ → ℝ → ℝ) (S : ℝ) (K N D i : ℕ) :
    ceHarqFavorableSparsitySet Pe S K N D i =
      {τ ∈ Set.Icc 0 (1 / 2) |
        Pe (ceHarqRoundMaxSnr S D i) (ceHarqLowestFecRate K N τ) <
          Pe (harqMaxSnr S D) (ceHarqPhyRate K N)} := by rfl

@[grind =] lemma mem_ceHarqFavorableSparsitySet_iff {Pe : ℝ → ℝ → ℝ} {S : ℝ}
    {K N D i : ℕ} {τ : ℝ} :
    τ ∈ ceHarqFavorableSparsitySet Pe S K N D i ↔
      (0 ≤ τ ∧ τ ≤ 1 / 2) ∧
        Pe (ceHarqRoundMaxSnr S D i) (ceHarqLowestFecRate K N τ) <
          Pe (harqMaxSnr S D) (ceHarqPhyRate K N) := by rfl

/-- Every favourable sparsity lies in $[0, 1 / 2]$. -/
theorem ceHarqFavorableSparsitySet_subset_Icc (Pe : ℝ → ℝ → ℝ) (S : ℝ) (K N D i : ℕ) :
    ceHarqFavorableSparsitySet Pe S K N D i ⊆ Set.Icc 0 (1 / 2) := by
  intro _ hτ
  exact hτ.1

/-- `ceHarqFavorableSparsitySet Pe S K N D i` is bounded above by $1 / 2$. -/
theorem bddAbove_ceHarqFavorableSparsitySet (Pe : ℝ → ℝ → ℝ) (S : ℝ) (K N D i : ℕ) :
    BddAbove (ceHarqFavorableSparsitySet Pe S K N D i) := by
  exact ⟨1 / 2, fun _ hτ ↦ hτ.1.2⟩

/-- **Optimal sparsity threshold $\tau_i^\star$** (`Appendix.tex` line 26): the supremum of error
sparsities $\tau_i \in [0, 1 / 2]$ for which $P_e(S_i, R_i) < P_e(S_H, R)$. -/
def optimalSparsityThreshold (Pe : ℝ → ℝ → ℝ) (S : ℝ) (K N D i : ℕ) : ℝ :=
  sSup (ceHarqFavorableSparsitySet Pe S K N D i)

/-- Definitional unfolding of `optimalSparsityThreshold`. -/
lemma optimalSparsityThreshold_def (Pe : ℝ → ℝ → ℝ) (S : ℝ) (K N D i : ℕ) :
    optimalSparsityThreshold Pe S K N D i =
      sSup (ceHarqFavorableSparsitySet Pe S K N D i) := by rfl

/-- Every favourable sparsity $\tau \in \mathrm{ceHarqFavorableSparsitySet}$ is at most the optimal
sparsity threshold $\tau_i^\star$. -/
theorem le_optimalSparsityThreshold_of_mem {Pe : ℝ → ℝ → ℝ} {S : ℝ} {K N D i : ℕ} {τ : ℝ}
    (hτ : τ ∈ ceHarqFavorableSparsitySet Pe S K N D i) :
    τ ≤ optimalSparsityThreshold Pe S K N D i :=
  le_csSup (bddAbove_ceHarqFavorableSparsitySet Pe S K N D i) hτ

/-- The optimal sparsity threshold $\tau_i^\star$ is always nonnegative. -/
theorem optimalSparsityThreshold_nonneg (Pe : ℝ → ℝ → ℝ) (S : ℝ) (K N D i : ℕ) :
    0 ≤ optimalSparsityThreshold Pe S K N D i := by
  rw [optimalSparsityThreshold_def]
  rcases (ceHarqFavorableSparsitySet Pe S K N D i).eq_empty_or_nonempty with hemp | ⟨τ, hτ⟩
  · simp [hemp]
  · exact hτ.1.1.trans (le_csSup (bddAbove_ceHarqFavorableSparsitySet Pe S K N D i) hτ)

/-- The optimal sparsity threshold $\tau_i^\star$ is at most $1 / 2$. -/
theorem optimalSparsityThreshold_le_half (Pe : ℝ → ℝ → ℝ) (S : ℝ) (K N D i : ℕ) :
    optimalSparsityThreshold Pe S K N D i ≤ 1 / 2 := by
  rw [optimalSparsityThreshold_def]
  rcases (ceHarqFavorableSparsitySet Pe S K N D i).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · exact csSup_le hne fun _ hτ ↦ hτ.1.2

/-- The optimal sparsity threshold $\tau_i^\star$ always lies in $[0, 1 / 2]$. -/
theorem optimalSparsityThreshold_mem_Icc (Pe : ℝ → ℝ → ℝ) (S : ℝ) (K N D i : ℕ) :
    optimalSparsityThreshold Pe S K N D i ∈ Set.Icc 0 (1 / 2) :=
  ⟨optimalSparsityThreshold_nonneg Pe S K N D i, optimalSparsityThreshold_le_half Pe S K N D i⟩

/-- **Downward closure of the favourable sparsity set**: when the expected bit error rate
$R \mapsto P_e(S_i, R)$ is monotone non-decreasing in the coding rate $R$, any sparser error level
$0 \le \tau' \le \tau$ below a favourable sparsity $\tau$ is also favourable for CE-HARQ. -/
theorem mem_ceHarqFavorableSparsitySet_of_le {Pe : ℝ → ℝ → ℝ} {S : ℝ} {K N D i : ℕ}
    (hPe : Monotone (Pe (ceHarqRoundMaxSnr S D i)))
    {τ' τ : ℝ} (h0 : 0 ≤ τ') (hle : τ' ≤ τ)
    (hτ : τ ∈ ceHarqFavorableSparsitySet Pe S K N D i) :
    τ' ∈ ceHarqFavorableSparsitySet Pe S K N D i := by
  have hτ'_mem : τ' ∈ Set.Icc 0 (1 / 2) := ⟨h0, hle.trans hτ.1.2⟩
  have hrate : ceHarqLowestFecRate K N τ' ≤ ceHarqLowestFecRate K N τ :=
    ceHarqLowestFecRate_monoOn K N hτ'_mem hτ.1 hle
  exact ⟨hτ'_mem, (hPe hrate).trans_lt hτ.2⟩

/-- Every sparsity $\tau' \in [0, \tau_i^\star)$ strictly below the optimal sparsity threshold
belongs to `ceHarqFavorableSparsitySet Pe S K N D i` whenever $R \mapsto P_e(S_i, R)$ is monotone
non-decreasing in the coding rate $R$. -/
theorem mem_ceHarqFavorableSparsitySet_of_lt_optimalSparsityThreshold
    {Pe : ℝ → ℝ → ℝ} {S : ℝ} {K N D i : ℕ}
    (hPe : Monotone (Pe (ceHarqRoundMaxSnr S D i)))
    {τ' : ℝ} (h0 : 0 ≤ τ') (hlt : τ' < optimalSparsityThreshold Pe S K N D i) :
    τ' ∈ ceHarqFavorableSparsitySet Pe S K N D i := by
  have hne : (ceHarqFavorableSparsitySet Pe S K N D i).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [optimalSparsityThreshold_def, hemp, Real.sSup_empty] at hlt
    linarith
  obtain ⟨τ, hτ, hτ'τ⟩ :=
    (lt_csSup_iff (bddAbove_ceHarqFavorableSparsitySet Pe S K N D i) hne).mp hlt
  exact mem_ceHarqFavorableSparsitySet_of_le hPe h0 hτ'τ.le hτ

/-- **Analytical optimality of the Section III-A sparsity selection rule**: for $0 < K$ and any
error vector $\mathbf{e} \in \{0, 1\}^K$, if $R \mapsto P_e(S_i, R)$ is monotone non-decreasing in
the coding rate $R$ and `ceHarqSelectMode (optimalSparsityThreshold Pe S K N D i) e` selects
`.compressedError`, then $\tau_i = |\mathbf{e}| / K \in [0, 1 / 2]$ and CE-HARQ achieves a strictly
smaller expected bit error rate than conventional HARQ:
$P_e(S_i, R_i) < P_e(S_H, R)$. -/
theorem mem_ceHarqFavorableSparsitySet_of_ceHarqSelectMode
    {Pe : ℝ → ℝ → ℝ} {S : ℝ} {K N D i : ℕ} (hK : 0 < K)
    (hPe : Monotone (Pe (ceHarqRoundMaxSnr S D i)))
    {e : Fin K → ZMod 2}
    (hsel : ceHarqSelectMode (optimalSparsityThreshold Pe S K N D i) e = .compressedError) :
    ceHarqSparsity e ∈ ceHarqFavorableSparsitySet Pe S K N D i := by
  have hlt : ceHarqSparsity e < optimalSparsityThreshold Pe S K N D i :=
    (ceHarqSelectMode_eq_compressedError_iff_sparsity_lt hK).mp hsel
  exact mem_ceHarqFavorableSparsitySet_of_lt_optimalSparsityThreshold hPe
    (ceHarqSparsity_nonneg e) hlt

/-- **Symmetry of the BER condition under $\tau \mapsto 1 - \tau$**: every favourable sparsity
$\tau \in [0, 1/2]$ has symmetric partner $1 - \tau \in [1/2, 1]$ satisfying the identical strict
inequality $P_e(S_i, R_i(1 - \tau)) < P_e(S_H, R)$, demonstrating why restricting to $[0, 1/2]$
is necessary. -/
theorem favorable_one_sub_of_mem_ceHarqFavorableSparsitySet
    {Pe : ℝ → ℝ → ℝ} {S : ℝ} {K N D i : ℕ} {τ : ℝ}
    (hτ : τ ∈ ceHarqFavorableSparsitySet Pe S K N D i) :
    (1 - τ) ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
      Pe (ceHarqRoundMaxSnr S D i) (ceHarqLowestFecRate K N (1 - τ)) <
        Pe (harqMaxSnr S D) (ceHarqPhyRate K N) := by
  refine ⟨⟨by linarith [hτ.1.2], by linarith [hτ.1.1]⟩, ?_⟩
  rw [ceHarqLowestFecRate_one_sub]
  exact hτ.2

/-- Whenever `ceHarqFavorableSparsitySet` is nonempty and $R \mapsto P_e(S_i, R)$ is monotone,
$\tau = 1$ (zero rate $R_i = 0$) satisfies $P_e(S_i, R_i(1)) < P_e(S_H, R)$, so an unrestricted
maximum over $[0, 1]$ would degenerate to $\tau = 1$. -/
theorem one_mem_unrestricted_favorable_of_nonempty
    {Pe : ℝ → ℝ → ℝ} {S : ℝ} {K N D i : ℕ}
    (hPe : Monotone (Pe (ceHarqRoundMaxSnr S D i)))
    (hne : (ceHarqFavorableSparsitySet Pe S K N D i).Nonempty) :
    Pe (ceHarqRoundMaxSnr S D i) (ceHarqLowestFecRate K N 1) <
      Pe (harqMaxSnr S D) (ceHarqPhyRate K N) := by
  obtain ⟨τ, hτ⟩ := hne
  have h0 : (0 : ℝ) ∈ ceHarqFavorableSparsitySet Pe S K N D i :=
    mem_ceHarqFavorableSparsitySet_of_le hPe le_rfl hτ.1.1 hτ
  rw [ceHarqLowestFecRate_one, ← ceHarqLowestFecRate_zero K N]
  exact h0.2

/-- Under continuity of $R \mapsto P_e(S_i, R)$ and $P_e(S_H, R) \le P_e(S_i, K / N)$ (which holds
for $1 < i \le D$ whenever $P_e$ is antitone in SNR), `optimalSparsityThreshold` does not belong
to `ceHarqFavorableSparsitySet`. -/
theorem optimalSparsityThreshold_not_mem
    {Pe : ℝ → ℝ → ℝ} {S : ℝ} {K N D i : ℕ}
    (hPeCont : Continuous (Pe (ceHarqRoundMaxSnr S D i)))
    (hPeHalf : Pe (harqMaxSnr S D) (ceHarqPhyRate K N) ≤
      Pe (ceHarqRoundMaxSnr S D i) (ceHarqLowestFecRate K N (1 / 2))) :
    optimalSparsityThreshold Pe S K N D i ∉ ceHarqFavorableSparsitySet Pe S K N D i := by
  intro hmem
  set τStar := optimalSparsityThreshold Pe S K N D i
  have hne_half : τStar ≠ 1 / 2 := by
    intro heq
    have hlt := hmem.2
    rw [heq] at hlt
    exact (not_lt_of_ge hPeHalf) hlt
  have hlt_half : τStar < 1 / 2 := lt_of_le_of_ne hmem.1.2 hne_half
  have hcont : Continuous (fun τ ↦ Pe (ceHarqRoundMaxSnr S D i) (ceHarqLowestFecRate K N τ)) :=
    hPeCont.comp (continuous_ceHarqLowestFecRate K N)
  have hopen : IsOpen {τ : ℝ |
      Pe (ceHarqRoundMaxSnr S D i) (ceHarqLowestFecRate K N τ) <
        Pe (harqMaxSnr S D) (ceHarqPhyRate K N)} :=
    isOpen_lt hcont continuous_const
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen τStar hmem.2
  let τ' := min (1 / 2 : ℝ) (τStar + ε / 2)
  have hτStar_lt : τStar < τ' := lt_min hlt_half (by linarith)
  have hτ'_mem_Icc : τ' ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨hmem.1.1.trans hτStar_lt.le, min_le_left _ _⟩
  have hτ'_ball : τ' ∈ Metric.ball τStar ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hτStar_lt)]
    have hle : τ' ≤ τStar + ε / 2 := min_le_right _ _
    linarith
  have hτ'_fav : τ' ∈ ceHarqFavorableSparsitySet Pe S K N D i :=
    ⟨hτ'_mem_Icc, hball hτ'_ball⟩
  exact (not_le_of_gt hτStar_lt) (le_optimalSparsityThreshold_of_mem hτ'_fav)

/-- **Non-existence of a maximum favourable sparsity**: whenever `ceHarqFavorableSparsitySet` is
nonempty, $R \mapsto P_e(S_i, R)$ is continuous, and $P_e(S_H, R) \le P_e(S_i, K / N)$, the set
`ceHarqFavorableSparsitySet` has no maximum element, justifying `sSup` in `optimalSparsityThreshold`
instead of `max`. -/
theorem ceHarqFavorableSparsitySet_no_max
    {Pe : ℝ → ℝ → ℝ} {S : ℝ} {K N D i : ℕ}
    (hPeCont : Continuous (Pe (ceHarqRoundMaxSnr S D i)))
    (hPeHalf : Pe (harqMaxSnr S D) (ceHarqPhyRate K N) ≤
      Pe (ceHarqRoundMaxSnr S D i) (ceHarqLowestFecRate K N (1 / 2))) :
    ¬ ∃ τMax ∈ ceHarqFavorableSparsitySet Pe S K N D i,
      ∀ τ ∈ ceHarqFavorableSparsitySet Pe S K N D i, τ ≤ τMax := by
  rintro ⟨τMax, hτMax_mem, hτMax_ge⟩
  have heq : optimalSparsityThreshold Pe S K N D i = τMax :=
    le_antisymm (csSup_le ⟨τMax, hτMax_mem⟩ hτMax_ge)
      (le_optimalSparsityThreshold_of_mem hτMax_mem)
  exact optimalSparsityThreshold_not_mem hPeCont hPeHalf (heq ▸ hτMax_mem)

/-- **Exact iff characterization of the optimal threshold selection rule**: for $0 < K$, if
$R \mapsto P_e(S_i, R)$ is monotone and continuous and
$P_e(S_H, R) \le P_e(S_i, K / N)$, then `ceHarqSelectMode` at `optimalSparsityThreshold` selects
`.compressedError` if and only if $\tau_i = |\mathbf{e}| / K$ belongs to
`ceHarqFavorableSparsitySet`. -/
theorem ceHarqSelectMode_optimalSparsityThreshold_iff
    {Pe : ℝ → ℝ → ℝ} {S : ℝ} {K N D i : ℕ} (hK : 0 < K)
    (hPeMono : Monotone (Pe (ceHarqRoundMaxSnr S D i)))
    (hPeCont : Continuous (Pe (ceHarqRoundMaxSnr S D i)))
    (hPeHalf : Pe (harqMaxSnr S D) (ceHarqPhyRate K N) ≤
      Pe (ceHarqRoundMaxSnr S D i) (ceHarqLowestFecRate K N (1 / 2)))
    (e : Fin K → ZMod 2) :
    ceHarqSelectMode (optimalSparsityThreshold Pe S K N D i) e = .compressedError ↔
      ceHarqSparsity e ∈ ceHarqFavorableSparsitySet Pe S K N D i := by
  constructor
  · exact mem_ceHarqFavorableSparsitySet_of_ceHarqSelectMode hK hPeMono
  · intro hmem
    have hle : ceHarqSparsity e ≤ optimalSparsityThreshold Pe S K N D i :=
      le_optimalSparsityThreshold_of_mem hmem
    have hne : ceHarqSparsity e ≠ optimalSparsityThreshold Pe S K N D i := by
      intro heq
      exact optimalSparsityThreshold_not_mem hPeCont hPeHalf (heq ▸ hmem)
    exact (ceHarqSelectMode_eq_compressedError_iff_sparsity_lt hK).mpr (lt_of_le_of_ne hle hne)

end OptimalSparsityThreshold

/-! ### Section 4: Grid Search Threshold Selection (`Appendix.tex` lines 28–30) -/

section GridSearchThreshold

/-- $k$-th candidate sparsity threshold $\tau_k = \frac{5 k}{1000} = 0.005 k$ for $k \in
\{0, 1, \dots, 20\}$, spanning $[0, 0.1]$ in steps of $0.005$ (`Appendix.tex` lines 28–30). -/
def gridSearchThresholdCandidate (k : Fin 21) : ℝ := (5 * (k.val : ℝ)) / 1000

/-- Definitional unfolding of `gridSearchThresholdCandidate`. -/
lemma gridSearchThresholdCandidate_def (k : Fin 21) :
    gridSearchThresholdCandidate k = (5 * (k.val : ℝ)) / 1000 := by rfl

@[simp, grind =] theorem gridSearchThresholdCandidate_zero :
    gridSearchThresholdCandidate 0 = 0 := by
  norm_num [gridSearchThresholdCandidate_def]

@[simp, grind =] theorem gridSearchThresholdCandidate_last :
    gridSearchThresholdCandidate (Fin.last 20) = 1 / 10 := by
  norm_num [gridSearchThresholdCandidate_def]

/-- Consecutive grid points are separated by step size $0.005 = 5 / 1000$. -/
theorem gridSearchThresholdCandidate_step (k : Fin 20) :
    gridSearchThresholdCandidate k.succ - gridSearchThresholdCandidate k.castSucc = 5 / 1000 := by
  simp only [gridSearchThresholdCandidate_def, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
    Nat.cast_one]
  ring

/-- The grid-point map $k \mapsto \frac{5 k}{1000}$ is strictly increasing on `Fin 21`. -/
theorem gridSearchThresholdCandidate_strictMono : StrictMono gridSearchThresholdCandidate := by
  intro a b hab
  rw [gridSearchThresholdCandidate_def, gridSearchThresholdCandidate_def]
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hab) (by norm_num)) (by norm_num)

/-- The grid-point map $k \mapsto \frac{5 k}{1000}$ is injective on `Fin 21`. -/
theorem gridSearchThresholdCandidate_injective :
    Function.Injective gridSearchThresholdCandidate :=
  gridSearchThresholdCandidate_strictMono.injective

/-- Every candidate threshold in the grid is nonnegative. -/
theorem gridSearchThresholdCandidate_nonneg (k : Fin 21) :
    0 ≤ gridSearchThresholdCandidate k := by
  rw [gridSearchThresholdCandidate_def]; positivity

/-- Every candidate threshold in the grid is at most $0.1 = 1 / 10$. -/
theorem gridSearchThresholdCandidate_le_tenth (k : Fin 21) :
    gridSearchThresholdCandidate k ≤ 1 / 10 := by
  have hle : (k.val : ℝ) ≤ 20 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  rw [gridSearchThresholdCandidate_def]
  linarith

/-- Every candidate threshold in the grid belongs to $[0, 0.1]$. -/
theorem gridSearchThresholdCandidate_mem_Icc (k : Fin 21) :
    gridSearchThresholdCandidate k ∈ Set.Icc (0 : ℝ) (1 / 10) :=
  ⟨gridSearchThresholdCandidate_nonneg k, gridSearchThresholdCandidate_le_tenth k⟩

/-- Finite 21-point sparsity threshold grid $\{0, 0.005, \dots, 0.1\}$ searched in
`Appendix.tex` Section A-1-a. -/
def gridSearchThresholdGrid : Finset ℝ :=
  Finset.univ.image gridSearchThresholdCandidate

/-- Definitional unfolding of `gridSearchThresholdGrid`. -/
lemma gridSearchThresholdGrid_def :
    gridSearchThresholdGrid = Finset.univ.image gridSearchThresholdCandidate := by rfl

/-- Characterization of membership in `gridSearchThresholdGrid`. -/
theorem mem_gridSearchThresholdGrid_iff {τ : ℝ} :
    τ ∈ gridSearchThresholdGrid ↔ ∃ k : Fin 21, gridSearchThresholdCandidate k = τ := by
  rw [gridSearchThresholdGrid_def, Finset.mem_image]
  simp

/-- The lower endpoint $0$ (corresponding to pure HARQ) belongs to `gridSearchThresholdGrid`. -/
theorem zero_mem_gridSearchThresholdGrid : (0 : ℝ) ∈ gridSearchThresholdGrid :=
  mem_gridSearchThresholdGrid_iff.mpr ⟨0, gridSearchThresholdCandidate_zero⟩

/-- The upper endpoint $0.1 = 1 / 10$ belongs to `gridSearchThresholdGrid`. -/
theorem tenth_mem_gridSearchThresholdGrid : (1 / 10 : ℝ) ∈ gridSearchThresholdGrid :=
  mem_gridSearchThresholdGrid_iff.mpr ⟨Fin.last 20, gridSearchThresholdCandidate_last⟩

/-- `gridSearchThresholdGrid` is nonempty. -/
theorem gridSearchThresholdGrid_nonempty : gridSearchThresholdGrid.Nonempty :=
  ⟨0, zero_mem_gridSearchThresholdGrid⟩

/-- `gridSearchThresholdGrid` contains exactly $21$ distinct candidate thresholds. -/
theorem card_gridSearchThresholdGrid : gridSearchThresholdGrid.card = 21 := by
  rw [gridSearchThresholdGrid_def,
    Finset.card_image_of_injective _ gridSearchThresholdCandidate_injective, Finset.card_fin]

/-- Every threshold in `gridSearchThresholdGrid` lies in $[0, 0.1]$. -/
theorem gridSearchThresholdGrid_subset_Icc {τ : ℝ} (hτ : τ ∈ gridSearchThresholdGrid) :
    τ ∈ Set.Icc (0 : ℝ) (1 / 10) := by
  obtain ⟨k, rfl⟩ := mem_gridSearchThresholdGrid_iff.mp hτ
  exact gridSearchThresholdCandidate_mem_Icc k

/-- **Grid-search optimal sparsity threshold** (`Appendix.tex` lines 28–30):
the candidate threshold in $\{0, 0.005, \dots, 0.1\}$ minimizing the
Monte Carlo simulated decoding error probability `blerSim` for a given SNR and coding rate. -/
def gridSearchBestThreshold (blerSim : ℝ → ℝ) : ℝ :=
  gridSearchThresholdCandidate
    (Classical.choose (Finset.exists_min_image Finset.univ
      (fun k : Fin 21 ↦ blerSim (gridSearchThresholdCandidate k)) Finset.univ_nonempty))

/-- Definitional unfolding of `gridSearchBestThreshold`. -/
lemma gridSearchBestThreshold_def (blerSim : ℝ → ℝ) :
    gridSearchBestThreshold blerSim =
      gridSearchThresholdCandidate
        (Classical.choose (Finset.exists_min_image Finset.univ
          (fun k : Fin 21 ↦ blerSim (gridSearchThresholdCandidate k)) Finset.univ_nonempty)) := by
  rfl

/-- `gridSearchBestThreshold blerSim` belongs to the 21-point grid `gridSearchThresholdGrid`. -/
theorem gridSearchBestThreshold_mem_gridSearchThresholdGrid (blerSim : ℝ → ℝ) :
    gridSearchBestThreshold blerSim ∈ gridSearchThresholdGrid := by
  exact mem_gridSearchThresholdGrid_iff.mpr ⟨_, rfl⟩

/-- `gridSearchBestThreshold blerSim` lies in the search interval $[0, 0.1]$. -/
theorem gridSearchBestThreshold_mem_Icc (blerSim : ℝ → ℝ) :
    gridSearchBestThreshold blerSim ∈ Set.Icc (0 : ℝ) (1 / 10) :=
  gridSearchThresholdGrid_subset_Icc (gridSearchBestThreshold_mem_gridSearchThresholdGrid blerSim)

/-- **Grid optimality at each grid index**: `gridSearchBestThreshold blerSim` achieves simulated
decoding error probability at most that of every candidate index $k \in \mathrm{Fin}\,21$. -/
theorem gridSearchBestThreshold_le_candidate (blerSim : ℝ → ℝ) (k : Fin 21) :
    blerSim (gridSearchBestThreshold blerSim) ≤
      blerSim (gridSearchThresholdCandidate k) :=
  (Classical.choose_spec (Finset.exists_min_image Finset.univ
    (fun j : Fin 21 ↦ blerSim (gridSearchThresholdCandidate j)) Finset.univ_nonempty)).2
    k (Finset.mem_univ k)

/-- **Grid search optimality theorem** (`Appendix.tex` lines 28–30): `gridSearchBestThreshold
blerSim` achieves minimal simulated decoding error probability across all 21 candidate thresholds
$\tau \in \{0, 0.005, \dots, 0.1\}$. -/
theorem gridSearchBestThreshold_le (blerSim : ℝ → ℝ) {τ : ℝ}
    (hτ : τ ∈ gridSearchThresholdGrid) :
    blerSim (gridSearchBestThreshold blerSim) ≤ blerSim τ := by
  obtain ⟨k, rfl⟩ := mem_gridSearchThresholdGrid_iff.mp hτ
  exact gridSearchBestThreshold_le_candidate blerSim k

/-- In particular, the grid-selected threshold performs at least as well as the pure HARQ grid
point $\tau = 0$. -/
theorem gridSearchBestThreshold_le_zero (blerSim : ℝ → ℝ) :
    blerSim (gridSearchBestThreshold blerSim) ≤ blerSim 0 :=
  gridSearchBestThreshold_le blerSim zero_mem_gridSearchThresholdGrid

end GridSearchThreshold

end Papers.arxiv_2302_10170

end
