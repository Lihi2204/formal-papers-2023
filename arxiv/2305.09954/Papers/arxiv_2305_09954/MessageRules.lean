module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoji Zhang, Yuhao Chi, Qinghua Guo, Ying
   Li, Guanghui Song, Chongwen Huang, "Asynchronous Grant-Free Random Access: Receiver Design
   with Partially Uni-Directional Message Passing and Interference Suppression Analysis",
   arXiv:2305.09954 (v1), https://arxiv.org/abs/2305.09954. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09954/README.md.
-/

public import Mathlib.Basic.Real.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Message Passing Update Rules and Equality-Node Gaussian Pushforwards (`arXiv:2305.09954`)

Formalizes the Gaussian and mean-field message update rules across all factor and variable nodes
of the PUD factor graph, the one-, two-, and three-symbol backward cavity exclusion windows, and
the Gaussian linear-combination pushforward derivations at equality factor nodes
$f^{m,k}_{\delta(l)}$ from Section III-C of Zhaoji Zhang, Yuhao Chi, Qinghua Guo, Ying Li,
Guanghui Song, and Chongwen Huang, *"Asynchronous Grant-Free Random Access: Receiver Design with
Partially Uni-Directional Message Passing and Interference Suppression Analysis"*,
`arXiv:2305.09954v1` (`WCL.tex`, CC0 1.0).

## Main declarations

* `Papers.arxiv_2305_09954.fwdDeltaToHVar`, `Papers.arxiv_2305_09954.fwdDeltaToHVar_pos`,
  `Papers.arxiv_2305_09954.fwdDeltaToHMean`: forward Gaussian message variance, positivity,
  and mean from $f^{m,k}_{\delta(l)}$ to $h^m_k$ (Eq. `\eqref{VN_delta_F_muv}`).
* `Papers.arxiv_2305_09954.bwdDeltaToZVar`, `Papers.arxiv_2305_09954.bwdDeltaToZVar_pos`,
  `Papers.arxiv_2305_09954.bwdDeltaToZMean`: backward Gaussian message variance, positivity,
  and mean from $f^{m,k}_{\delta(l)}$ to $z^{m,k}_l$ (Eq. `\eqref{delta2z_muv}`).
* `Papers.arxiv_2305_09954.beliefHVar`, `Papers.arxiv_2305_09954.beliefHVar_pos`,
  `Papers.arxiv_2305_09954.beliefHMean`: marginal Gaussian belief variance, positivity, and
  mean at $h^m_k$ (Eq. `\eqref{belief_muv}`).
* `Papers.arxiv_2305_09954.bwdHalfExclWindowLt`,
  `Papers.arxiv_2305_09954.bwdHalfExclWindowGt`, `Papers.arxiv_2305_09954.pudExclWindow`,
  `Papers.arxiv_2305_09954.cavityFinsetVar`, `Papers.arxiv_2305_09954.cavityFinsetMean`,
  `Papers.arxiv_2305_09954.bwdHToDeltaVar`, `Papers.arxiv_2305_09954.bwdHToDeltaMean`:
  directional two-symbol cavity windows (`\eqref{VN_h_B2}`), unified three-symbol exclusion window
  $\{l - 1, l, l + 1\}$ (`\eqref{VN_h_B3}`), general subset cavity parameters, and repaired cavity
  variance and mean (`\eqref{VN_h_B3_muv}`).
* `Papers.arxiv_2305_09954.gammaHatUpdate`, `Papers.arxiv_2305_09954.epsHatUpdate`,
  `Papers.arxiv_2305_09954.epsHatUpdate_nonneg`: mean-field precision hyperparameter update
  $\hat{\gamma}_k$ (Eq. `\eqref{Gam_up}`) and empirical Gamma shape update $\hat{\epsilon}$
  (Eq. `\eqref{eps_up}`) with nonnegativity.
* `Papers.arxiv_2305_09954.beliefZVar`, `Papers.arxiv_2305_09954.beliefZMean`,
  `Papers.arxiv_2305_09954.lambdaHatUpdate`: marginal belief parameters at $z^{m,k}_l$
  (Eq. `\eqref{beliefZ_muv}`) and mean-field noise precision update $\hat{\lambda}_k$
  (Eq. `\eqref{E_Lambda}`).
* `Papers.arxiv_2305_09954.fnDeltaMeasure`,
  `Papers.arxiv_2305_09954.bind_fnDeltaMeasure_bwdDeltaToZ`,
  `Papers.arxiv_2305_09954.map_bwdDeltaToZ_properComplexGaussian`,
  `Papers.arxiv_2305_09954.map_fwdDeltaToH_properComplexGaussian`: Dirac equality-factor kernel
  $f^{m,k}_{\delta(l)}$ (Table I) and exact complex Gaussian pushforward derivations for
  $I^t_{f^{m,k}_{\delta(l)} \to z^{m,k}_l}$ (Eq. `\eqref{delta2z}`) and
  $I^t_{f^{m,k}_{\delta(l)} \to h^m_k}$ (Eq. `\eqref{VN_delta_F}`).

## Source correspondence

* `WCL.tex` (`arXiv:2305.09954v1`):
  * Section III-C.1 (lines 259–290, Eq. `\eqref{VN_delta_F}`, `\eqref{VN_delta_F_muv}`,
    `\eqref{delta2z}`, `\eqref{delta2z_muv}`): `fwdDeltaToHVar`, `fwdDeltaToHMean`,
    `bwdDeltaToZVar`, `bwdDeltaToZMean`, `map_bwdDeltaToZ_properComplexGaussian`,
    `map_fwdDeltaToH_properComplexGaussian`.
  * Section III-C.2 (lines 291–333, Eq. `\eqref{belief_muv}`, `\eqref{VN_h_B1}`,
    `\eqref{VN_h_B2}`, `\eqref{VN_h_B3}`, `\eqref{VN_h_B3_muv}`): `beliefHVar`, `beliefHMean`,
    `bwdHalfExclWindowLt`, `bwdHalfExclWindowGt`, `pudExclWindow`, `cavityFinsetVar`,
    `cavityFinsetMean`, `bwdHToDeltaVar`, `bwdHToDeltaMean`.
  * Section III-C.3 (lines 348–386, Eq. `\eqref{Gam_up}`, `\eqref{eps_up}`): `gammaHatUpdate`,
    `epsHatUpdate`.
  * Section III-C.4 (lines 407–432, Eq. `\eqref{beliefZ_muv}`, `\eqref{E_Lambda}`): `beliefZVar`,
    `beliefZMean`, `lambdaHatUpdate`.

## Formalization Notes

See `Papers/arxiv_2305_09954/Errata.lean` for the repaired backward cavity mean on line 330
(`bwdHToDeltaMean`).
-/

@[expose] public section

namespace Papers.arxiv_2305_09954

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix

/-! ### 1. Gaussian and Mean-Field Message Update Rules -/

/-- Forward Gaussian message variance $v^t_{f^{m,k}_{\delta(l)} \to h^m_k}$ from equality factor
node $f^{m,k}_{\delta(l)}$ to channel variable node $h^m_k$. -/
noncomputable def fwdDeltaToHVar {K : ℕ} (lamHat : ℝ) (pBar : Fin K → ℂ)
    (vBwd : Fin K → ℝ) (k : Fin K) : ℝ :=
  (lamHat⁻¹ + ∑ k' ∈ Finset.univ.erase k, Complex.normSq (pBar k') * vBwd k') /
    Complex.normSq (pBar k)

/-- Definitional unfolding of `fwdDeltaToHVar`. -/
theorem fwdDeltaToHVar_def {K : ℕ} (lamHat : ℝ) (pBar : Fin K → ℂ)
    (vBwd : Fin K → ℝ) (k : Fin K) :
    fwdDeltaToHVar lamHat pBar vBwd k =
      (lamHat⁻¹ + ∑ k' ∈ Finset.univ.erase k, Complex.normSq (pBar k') * vBwd k') /
        Complex.normSq (pBar k) :=
  rfl

/-- Strict positivity of the forward Gaussian message variance `fwdDeltaToHVar` under positive
noise precision `lamHat`, nonzero `pBar k`, and nonnegative backward variances. -/
theorem fwdDeltaToHVar_pos {K : ℕ} {lamHat : ℝ} (hlam : 0 < lamHat)
    {pBar : Fin K → ℂ} {k : Fin K} (hp : pBar k ≠ 0)
    {vBwd : Fin K → ℝ} (hv : ∀ k', 0 ≤ vBwd k') :
    0 < fwdDeltaToHVar lamHat pBar vBwd k := by
  rw [fwdDeltaToHVar_def]
  have hsum : 0 ≤ ∑ k' ∈ Finset.univ.erase k, Complex.normSq (pBar k') * vBwd k' :=
    Finset.sum_nonneg fun k' _ ↦ mul_nonneg (Complex.normSq_nonneg _) (hv k')
  have hden : 0 < Complex.normSq (pBar k) := Complex.normSq_pos.mpr hp
  positivity

/-- Forward Gaussian message mean $\mu^t_{f^{m,k}_{\delta(l)} \to h^m_k}$ from equality factor
node $f^{m,k}_{\delta(l)}$ to channel variable node $h^m_k$. -/
noncomputable def fwdDeltaToHMean {K : ℕ} (y : ℂ) (pBar : Fin K → ℂ)
    (muBwd : Fin K → ℂ) (k : Fin K) : ℂ :=
  (y - ∑ k' ∈ Finset.univ.erase k, pBar k' * muBwd k') / pBar k

/-- Definitional unfolding of `fwdDeltaToHMean`. -/
theorem fwdDeltaToHMean_def {K : ℕ} (y : ℂ) (pBar : Fin K → ℂ)
    (muBwd : Fin K → ℂ) (k : Fin K) :
    fwdDeltaToHMean y pBar muBwd k =
      (y - ∑ k' ∈ Finset.univ.erase k, pBar k' * muBwd k') / pBar k :=
  rfl

/-- Backward Gaussian message variance $v^t_{f^{m,k}_{\delta(l)} \to z^{m,k}_l}$ from equality
factor node $f^{m,k}_{\delta(l)}$ to noiseless output variable node $z^{m,k}_l$. -/
noncomputable def bwdDeltaToZVar {K : ℕ} (pBar : Fin K → ℂ) (vBwd : Fin K → ℝ) : ℝ :=
  ∑ k' : Fin K, Complex.normSq (pBar k') * vBwd k'

/-- Definitional unfolding of `bwdDeltaToZVar`. -/
theorem bwdDeltaToZVar_def {K : ℕ} (pBar : Fin K → ℂ) (vBwd : Fin K → ℝ) :
    bwdDeltaToZVar pBar vBwd = ∑ k' : Fin K, Complex.normSq (pBar k') * vBwd k' :=
  rfl

/-- Strict positivity of the backward Gaussian message variance `bwdDeltaToZVar` under nonnegative
backward variances when at least one index has `pBar k' ≠ 0` and `0 < vBwd k'`. -/
theorem bwdDeltaToZVar_pos {K : ℕ} {pBar : Fin K → ℂ} {vBwd : Fin K → ℝ}
    (hv : ∀ k', 0 ≤ vBwd k') (hex : ∃ k', pBar k' ≠ 0 ∧ 0 < vBwd k') :
    0 < bwdDeltaToZVar pBar vBwd := by
  rw [bwdDeltaToZVar_def]
  obtain ⟨k₀, hp₀, hv₀⟩ := hex
  exact Finset.sum_pos' (fun k' _ ↦ mul_nonneg (Complex.normSq_nonneg _) (hv k'))
    ⟨k₀, Finset.mem_univ k₀, mul_pos (Complex.normSq_pos.mpr hp₀) hv₀⟩

/-- Backward Gaussian message mean $\mu^t_{f^{m,k}_{\delta(l)} \to z^{m,k}_l}$ from equality
factor node $f^{m,k}_{\delta(l)}$ to noiseless output variable node $z^{m,k}_l$. -/
noncomputable def bwdDeltaToZMean {K : ℕ} (pBar : Fin K → ℂ) (muBwd : Fin K → ℂ) : ℂ :=
  ∑ k' : Fin K, pBar k' * muBwd k'

/-- Definitional unfolding of `bwdDeltaToZMean`. -/
theorem bwdDeltaToZMean_def {K : ℕ} (pBar : Fin K → ℂ) (muBwd : Fin K → ℂ) :
    bwdDeltaToZMean pBar muBwd = ∑ k' : Fin K, pBar k' * muBwd k' :=
  rfl

/-- Marginal Gaussian belief variance $v^t_{h^m_k}$ at channel variable node $h^m_k$. -/
noncomputable def beliefHVar {L_p : ℕ} (vFwd : Fin L_p → ℝ) (gammaHat : ℝ) : ℝ :=
  (∑ l : Fin L_p, (vFwd l)⁻¹ + gammaHat)⁻¹

/-- Definitional unfolding of `beliefHVar`. -/
theorem beliefHVar_def {L_p : ℕ} (vFwd : Fin L_p → ℝ) (gammaHat : ℝ) :
    beliefHVar vFwd gammaHat = (∑ l : Fin L_p, (vFwd l)⁻¹ + gammaHat)⁻¹ :=
  rfl

/-- Positivity of the marginal channel belief variance `beliefHVar` under positive incoming
variances and positive prior precision. -/
theorem beliefHVar_pos {L_p : ℕ} {gammaHat : ℝ} (hgamma : 0 < gammaHat)
    {vFwd : Fin L_p → ℝ} (hv : ∀ l, 0 < vFwd l) :
    0 < beliefHVar vFwd gammaHat := by
  rw [beliefHVar_def]
  have hsum : 0 ≤ ∑ l : Fin L_p, (vFwd l)⁻¹ :=
    Finset.sum_nonneg fun l _ ↦ inv_nonneg.mpr (hv l).le
  positivity

/-- Marginal Gaussian belief mean $\mu^t_{h^m_k}$ at channel variable node $h^m_k$. -/
noncomputable def beliefHMean {L_p : ℕ} (vH : ℝ) (muFwd : Fin L_p → ℂ)
    (vFwd : Fin L_p → ℝ) : ℂ :=
  (vH : ℂ) * ∑ l : Fin L_p, muFwd l / (vFwd l : ℂ)

/-- Definitional unfolding of `beliefHMean`. -/
theorem beliefHMean_def {L_p : ℕ} (vH : ℝ) (muFwd : Fin L_p → ℂ) (vFwd : Fin L_p → ℝ) :
    beliefHMean vH muFwd vFwd = (vH : ℂ) * ∑ l : Fin L_p, muFwd l / (vFwd l : ℂ) :=
  rfl

/-- Two-symbol backward cavity exclusion window $\{l - 1, l\}$ (clipped to `Fin L_p`) for
earlier-index matched filters $k' < k$ in Eq. `\eqref{VN_h_B2}`. -/
def bwdHalfExclWindowLt (L_p : ℕ) (l : Fin L_p) : Finset (Fin L_p) :=
  Finset.univ.filter fun ζ : Fin L_p ↦ (l : ℤ) - 1 ≤ (ζ : ℤ) ∧ (ζ : ℤ) ≤ (l : ℤ)

/-- Two-symbol backward cavity exclusion window $\{l, l + 1\}$ (clipped to `Fin L_p`) for
later-index matched filters $k' > k$ in Eq. `\eqref{VN_h_B2}`. -/
def bwdHalfExclWindowGt (L_p : ℕ) (l : Fin L_p) : Finset (Fin L_p) :=
  Finset.univ.filter fun ζ : Fin L_p ↦ (l : ℤ) ≤ (ζ : ℤ) ∧ (ζ : ℤ) ≤ (l : ℤ) + 1

/-- Pilot index window $\{\zeta \in \mathrm{Fin}\,L_p : l - 1 \le \zeta \le l + 1\}$ excluded
when forming the PUD backward cavity message from $h^m_k$ to $f^{m,k'}_{\delta(l)}$. -/
def pudExclWindow (L_p : ℕ) (l : Fin L_p) : Finset (Fin L_p) :=
  Finset.univ.filter fun ζ : Fin L_p ↦ (l : ℤ) - 1 ≤ (ζ : ℤ) ∧ (ζ : ℤ) ≤ (l : ℤ) + 1

/-- Definitional unfolding of `pudExclWindow`. -/
theorem pudExclWindow_def (L_p : ℕ) (l : Fin L_p) :
    pudExclWindow L_p l =
      Finset.univ.filter fun ζ : Fin L_p ↦ (l : ℤ) - 1 ≤ (ζ : ℤ) ∧ (ζ : ℤ) ≤ (l : ℤ) + 1 :=
  rfl

/-- Membership characterization for `pudExclWindow`. -/
@[simp]
theorem mem_pudExclWindow {L_p : ℕ} (l ζ : Fin L_p) :
    ζ ∈ pudExclWindow L_p l ↔ (l : ℤ) - 1 ≤ (ζ : ℤ) ∧ (ζ : ℤ) ≤ (l : ℤ) + 1 := by
  rw [pudExclWindow_def, Finset.mem_filter]
  simp

/-- The unified three-symbol exclusion window `pudExclWindow L_p l` is the union of the two
directional two-symbol windows `bwdHalfExclWindowLt L_p l` and `bwdHalfExclWindowGt L_p l`. -/
theorem pudExclWindow_eq_union (L_p : ℕ) (l : Fin L_p) :
    pudExclWindow L_p l = bwdHalfExclWindowLt L_p l ∪ bwdHalfExclWindowGt L_p l := by
  ext ζ
  simp only [mem_pudExclWindow, Finset.mem_union, bwdHalfExclWindowLt, bwdHalfExclWindowGt,
    Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- For `L_p ≤ 1`, the exclusion window `pudExclWindow L_p l` reduces to the singleton `{l}`. -/
theorem pudExclWindow_eq_singleton_of_le_one {L_p : ℕ} (hL : L_p ≤ 1) (l : Fin L_p) :
    pudExclWindow L_p l = {l} := by
  ext ζ
  rw [mem_pudExclWindow, Finset.mem_singleton]
  omega

/-- General backward cavity variance at $h^m_k$ obtained by excluding an arbitrary subset
`S : Finset (Fin L_p)` of incoming forward messages (covering `{l}` in `\eqref{VN_h_B1}`,
`bwdHalfExclWindowLt`/`bwdHalfExclWindowGt` in `\eqref{VN_h_B2}`, and `pudExclWindow` in
`\eqref{VN_h_B3}`). -/
noncomputable def cavityFinsetVar {L_p : ℕ} (vH : ℝ) (vFwd : Fin L_p → ℝ)
    (S : Finset (Fin L_p)) : ℝ :=
  (vH⁻¹ - ∑ ζ ∈ S, (vFwd ζ)⁻¹)⁻¹

/-- Definitional unfolding of `cavityFinsetVar`. -/
theorem cavityFinsetVar_def {L_p : ℕ} (vH : ℝ) (vFwd : Fin L_p → ℝ)
    (S : Finset (Fin L_p)) :
    cavityFinsetVar vH vFwd S = (vH⁻¹ - ∑ ζ ∈ S, (vFwd ζ)⁻¹)⁻¹ :=
  rfl

/-- General backward cavity mean at $h^m_k$ obtained by excluding an arbitrary subset
`S : Finset (Fin L_p)` of incoming forward messages. -/
noncomputable def cavityFinsetMean {L_p : ℕ} (vCav vH : ℝ) (muH : ℂ)
    (muFwd : Fin L_p → ℂ) (vFwd : Fin L_p → ℝ) (S : Finset (Fin L_p)) : ℂ :=
  (vCav : ℂ) * (muH / (vH : ℂ) - ∑ ζ ∈ S, muFwd ζ / (vFwd ζ : ℂ))

/-- Definitional unfolding of `cavityFinsetMean`. -/
theorem cavityFinsetMean_def {L_p : ℕ} (vCav vH : ℝ) (muH : ℂ)
    (muFwd : Fin L_p → ℂ) (vFwd : Fin L_p → ℝ) (S : Finset (Fin L_p)) :
    cavityFinsetMean vCav vH muH muFwd vFwd S =
      (vCav : ℂ) * (muH / (vH : ℂ) - ∑ ζ ∈ S, muFwd ζ / (vFwd ζ : ℂ)) :=
  rfl

/-- Backward cavity variance $v^t_{h^m_k \to f^{m,k'}_{\delta(l)}}$ from channel variable node
$h^m_k$ to equality factor node $f^{m,k'}_{\delta(l)}$ excluding `pudExclWindow L_p l`. -/
noncomputable def bwdHToDeltaVar {L_p : ℕ} (vH : ℝ) (vFwd : Fin L_p → ℝ)
    (l : Fin L_p) : ℝ :=
  cavityFinsetVar vH vFwd (pudExclWindow L_p l)

/-- Definitional unfolding of `bwdHToDeltaVar`. -/
theorem bwdHToDeltaVar_def {L_p : ℕ} (vH : ℝ) (vFwd : Fin L_p → ℝ) (l : Fin L_p) :
    bwdHToDeltaVar vH vFwd l = (vH⁻¹ - ∑ ζ ∈ pudExclWindow L_p l, (vFwd ζ)⁻¹)⁻¹ :=
  rfl

/-- Repaired backward cavity mean $\mu^t_{h^m_k \to f^{m,k'}_{\delta(l)}}$ from channel variable
node $h^m_k$ to equality factor node $f^{m,k'}_{\delta(l)}$, scaled by the cavity variance
`vBwd`. -/
noncomputable def bwdHToDeltaMean {L_p : ℕ} (vBwd vH : ℝ) (muH : ℂ)
    (muFwd : Fin L_p → ℂ) (vFwd : Fin L_p → ℝ) (l : Fin L_p) : ℂ :=
  cavityFinsetMean vBwd vH muH muFwd vFwd (pudExclWindow L_p l)

/-- Definitional unfolding of `bwdHToDeltaMean`. -/
theorem bwdHToDeltaMean_def {L_p : ℕ} (vBwd vH : ℝ) (muH : ℂ)
    (muFwd : Fin L_p → ℂ) (vFwd : Fin L_p → ℝ) (l : Fin L_p) :
    bwdHToDeltaMean vBwd vH muH muFwd vFwd l =
      (vBwd : ℂ) * (muH / (vH : ℂ) - ∑ ζ ∈ pudExclWindow L_p l, muFwd ζ / (vFwd ζ : ℂ)) :=
  rfl

/-- Mean-field precision hyperparameter update $\hat{\gamma}_k$ across $M$ receive antennas. -/
noncomputable def gammaHatUpdate {M : ℕ} (epsHat eta : ℝ) (muH : Fin M → ℂ)
    (vH : Fin M → ℝ) : ℝ :=
  (epsHat + M) / (eta + ∑ m : Fin M, (Complex.normSq (muH m) + vH m))

/-- Definitional unfolding of `gammaHatUpdate`. -/
theorem gammaHatUpdate_def {M : ℕ} (epsHat eta : ℝ) (muH : Fin M → ℂ)
    (vH : Fin M → ℝ) :
    gammaHatUpdate epsHat eta muH vH =
      (epsHat + M) / (eta + ∑ m : Fin M, (Complex.normSq (muH m) + vH m)) :=
  rfl

/-- Empirical Gamma shape hyperparameter update $\hat{\epsilon}$ across $K$ users. -/
noncomputable def epsHatUpdate {K : ℕ} (gammaHat : Fin K → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    Real.sqrt (Real.log ((∑ k : Fin K, gammaHat k) / K) - (∑ k : Fin K, Real.log (gammaHat k)) / K)

/-- Definitional unfolding of `epsHatUpdate`. -/
theorem epsHatUpdate_def {K : ℕ} (gammaHat : Fin K → ℝ) :
    epsHatUpdate gammaHat =
      (1 / 2 : ℝ) *
        Real.sqrt
          (Real.log ((∑ k : Fin K, gammaHat k) / K) - (∑ k : Fin K, Real.log (gammaHat k)) / K) :=
  rfl

/-- Nonnegativity of the empirical Gamma shape update `epsHatUpdate`. -/
theorem epsHatUpdate_nonneg {K : ℕ} (gammaHat : Fin K → ℝ) :
    0 ≤ epsHatUpdate gammaHat := by
  rw [epsHatUpdate_def]
  positivity

/-- Marginal Gaussian belief variance $v^t_{z^{m,k}_l}$ at noiseless output variable node
$z^{m,k}_l$. -/
noncomputable def beliefZVar (vDeltaToZ lamHat : ℝ) : ℝ :=
  (vDeltaToZ⁻¹ + lamHat)⁻¹

/-- Definitional unfolding of `beliefZVar`. -/
theorem beliefZVar_def (vDeltaToZ lamHat : ℝ) :
    beliefZVar vDeltaToZ lamHat = (vDeltaToZ⁻¹ + lamHat)⁻¹ :=
  rfl

/-- Marginal Gaussian belief mean $\mu^t_{z^{m,k}_l}$ at noiseless output variable node
$z^{m,k}_l$, taking the incoming message pair `muDeltaToZ = (μ, v)` from $f^{m,k}_{\delta(l)}$. -/
noncomputable def beliefZMean (vZ : ℝ) (y : ℂ) (lamHat : ℝ)
    (muDeltaToZ : ℂ × ℝ) : ℂ :=
  (vZ : ℂ) * (y * (lamHat : ℂ) + muDeltaToZ.1 / (muDeltaToZ.2 : ℂ))

/-- Definitional unfolding of `beliefZMean`. -/
theorem beliefZMean_def (vZ : ℝ) (y : ℂ) (lamHat : ℝ)
    (muDeltaToZ : ℂ × ℝ) :
    beliefZMean vZ y lamHat muDeltaToZ =
      (vZ : ℂ) * (y * (lamHat : ℂ) + muDeltaToZ.1 / (muDeltaToZ.2 : ℂ)) :=
  rfl

/-- Mean-field noise precision update $\hat{\lambda}_k$ across $M$ antennas and $L_p$ pilots. -/
noncomputable def lambdaHatUpdate {M L_p : ℕ} (y muZ : Fin M → Fin L_p → ℂ)
    (vZ : Fin M → Fin L_p → ℝ) : ℝ :=
  ((M * L_p : ℕ) : ℝ) /
    ∑ m : Fin M, ∑ l : Fin L_p, (Complex.normSq (y m l - muZ m l) + vZ m l)

/-- Definitional unfolding of `lambdaHatUpdate`. -/
theorem lambdaHatUpdate_def {M L_p : ℕ} (y muZ : Fin M → Fin L_p → ℂ)
    (vZ : Fin M → Fin L_p → ℝ) :
    lambdaHatUpdate y muZ vZ =
      ((M * L_p : ℕ) : ℝ) /
        ∑ m : Fin M, ∑ l : Fin L_p, (Complex.normSq (y m l - muZ m l) + vZ m l) :=
  rfl

/-! ### 2. Gaussian Pushforward Derivations at Equality Factor Nodes -/

private lemma diagonal_posSemidef_of_nonneg {ι : Type*} [DecidableEq ι] (v : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i) :
    (Matrix.diagonal fun i ↦ (v i : ℂ)).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  rw [Complex.nonneg_iff]
  exact ⟨hv i, rfl⟩

/-- Distributional derivation of the backward Gaussian message
$I^t_{f^{m,k}_{\delta(l)} \to z^{m,k}_l} = \mathcal{CN}(\mu^t_{f \to z}, v^t_{f \to z})$
(Eq. `\eqref{delta2z}` of `WCL.tex`): pushing independent incoming channel messages
$h_{k'} \sim \mathcal{CN}(\mu_{k'}, v_{k'})$ through the equality constraint
$z = \sum_{k'} \bar{p}_{k'} h_{k'}$ yields a proper complex Gaussian with mean
`bwdDeltaToZMean pBar muBwd` and variance `bwdDeltaToZVar pBar vBwd`. -/
theorem map_bwdDeltaToZ_properComplexGaussian {K : ℕ}
    (pBar muBwd : Fin K → ℂ) {vBwd : Fin K → ℝ} (hv : ∀ k', 0 ≤ vBwd k') :
    (TauCeti.Probability.properComplexGaussianMeasure muBwd
        (Matrix.diagonal fun k' ↦ (vBwd k' : ℂ))).map
      (fun h (_ : Unit) ↦ ∑ k' : Fin K, pBar k' * h k') =
      TauCeti.Probability.properComplexGaussianMeasure
        (fun _ : Unit ↦ bwdDeltaToZMean pBar muBwd)
        (Matrix.diagonal fun _ : Unit ↦ (bwdDeltaToZVar pBar vBwd : ℂ)) := by
  let L : Matrix Unit (Fin K) ℂ := Matrix.of fun _ k' ↦ pBar k'
  have hmap : (fun h : Fin K → ℂ ↦ fun (_ : Unit) ↦ ∑ k' : Fin K, pBar k' * h k') =
      fun h ↦ L *ᵥ h + 0 := by
    ext h u
    simp [L, Matrix.mulVec, dotProduct]
  rw [hmap, TauCeti.Probability.map_affine_properComplexGaussianMeasure muBwd
    (diagonal_posSemidef_of_nonneg vBwd hv) L 0]
  congr 1
  · ext u
    simp [L, Matrix.mulVec, dotProduct, bwdDeltaToZMean_def]
  · ext u v
    cases u; cases v
    simp only [L, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, Complex.star_def, bwdDeltaToZVar_def, Complex.ofReal_sum,
      Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hns : pBar k' * (starRingEnd ℂ) (pBar k') = (Complex.normSq (pBar k') : ℂ) :=
      Complex.mul_conj (pBar k')
    rw [mul_assoc, mul_comm (vBwd k' : ℂ), ← mul_assoc, hns, mul_comm]

/-- Equality factor node
$f^{m,k}_{\delta(l)}(z^{m,k}_l, \bm{h}^m) = \delta(z^{m,k}_l - (\bar{\bm{p}}^l_k)^T \bm{h}^m)$
represented as the Dirac probability kernel at $\sum_{k'} \bar{p}_{k'} h_{k'}$
(Table I and Eqs. (10), (12)). -/
noncomputable def fnDeltaMeasure {K : ℕ} (pBar : Fin K → ℂ) (h : Fin K → ℂ) : Measure ℂ :=
  Measure.dirac (∑ k' : Fin K, pBar k' * h k')

/-- Definitional unfolding of `fnDeltaMeasure`. -/
theorem fnDeltaMeasure_def {K : ℕ} (pBar : Fin K → ℂ) (h : Fin K → ℂ) :
    fnDeltaMeasure pBar h = Measure.dirac (∑ k' : Fin K, pBar k' * h k') :=
  rfl

/-- Marginalizing the product of incoming channel beliefs
$h_{k'} \sim \mathcal{CN}(\mu_{k'}, v_{k'})$ against the Dirac equality kernel `fnDeltaMeasure`
(Eq. `\eqref{delta2z}` of `WCL.tex`) reproduces the proper complex Gaussian message
`map_bwdDeltaToZ_properComplexGaussian`. -/
theorem bind_fnDeltaMeasure_bwdDeltaToZ {K : ℕ}
    (pBar muBwd : Fin K → ℂ) {vBwd : Fin K → ℝ} (hv : ∀ k', 0 ≤ vBwd k') :
    (TauCeti.Probability.properComplexGaussianMeasure muBwd
        (Matrix.diagonal fun k' ↦ (vBwd k' : ℂ))).bind
      (fun h ↦ (fnDeltaMeasure pBar h).map fun z (_ : Unit) ↦ z) =
      TauCeti.Probability.properComplexGaussianMeasure
        (fun _ : Unit ↦ bwdDeltaToZMean pBar muBwd)
        (Matrix.diagonal fun _ : Unit ↦ (bwdDeltaToZVar pBar vBwd : ℂ)) := by
  have hkernel :
      (fun h : Fin K → ℂ ↦ (fnDeltaMeasure pBar h).map fun z (_ : Unit) ↦ z) =
        fun h ↦ Measure.dirac (fun (_ : Unit) ↦ ∑ k' : Fin K, pBar k' * h k') := by
    ext h : 1
    rw [fnDeltaMeasure_def, Measure.map_dirac]
  have hmeas : Measurable (fun (h : Fin K → ℂ) (_ : Unit) ↦ ∑ k' : Fin K, pBar k' * h k') := by
    fun_prop
  rw [hkernel, Measure.bind_dirac_eq_map _ hmeas,
    map_bwdDeltaToZ_properComplexGaussian pBar muBwd hv]

/-- Distributional derivation of the forward Gaussian message
$I^t_{f^{m,k}_{\delta(l)} \to h^m_k} = \mathcal{CN}(\mu^t_{f \to h}, v^t_{f \to h})$
(Eq. `\eqref{VN_delta_F}` of `WCL.tex`): solving the equality constraint
$z = \sum_{k'} \bar{p}_{k'} h_{k'}$ for
$h_k = \bar{p}_k^{-1}(z - \sum_{k' \neq k} \bar{p}_{k'} h_{k'})$
under independent $z \sim \mathcal{CN}(y, \hat{\lambda}_k^{-1})$ and
$h_{k'} \sim \mathcal{CN}(\mu_{k'}, v_{k'})$ ($k' \neq k$) yields a proper complex Gaussian with
mean `fwdDeltaToHMean y pBar muBwd k` and variance `fwdDeltaToHVar lamHat pBar vBwd k`. -/
theorem map_fwdDeltaToH_properComplexGaussian {K : ℕ}
    (y : ℂ) {lamHat : ℝ} (hlam : 0 < lamHat)
    {pBar : Fin K → ℂ} {k : Fin K} (hp : pBar k ≠ 0)
    (muBwd : Fin K → ℂ) {vBwd : Fin K → ℝ} (hv : ∀ k', 0 ≤ vBwd k') :
    let mIn : Fin K → ℂ := fun k' ↦ if k' = k then y else muBwd k'
    let vIn : Fin K → ℝ := fun k' ↦ if k' = k then lamHat⁻¹ else vBwd k'
    (TauCeti.Probability.properComplexGaussianMeasure mIn
        (Matrix.diagonal fun k' ↦ (vIn k' : ℂ))).map
      (fun x (_ : Unit) ↦ (x k - ∑ k' ∈ Finset.univ.erase k, pBar k' * x k') / pBar k) =
      TauCeti.Probability.properComplexGaussianMeasure
        (fun _ : Unit ↦ fwdDeltaToHMean y pBar muBwd k)
        (Matrix.diagonal fun _ : Unit ↦ (fwdDeltaToHVar lamHat pBar vBwd k : ℂ)) := by
  intro mIn vIn
  let L : Matrix Unit (Fin K) ℂ :=
    Matrix.of fun _ k' ↦ if k' = k then (pBar k)⁻¹ else -(pBar k' / pBar k)
  have hLvec : ∀ z : Fin K → ℂ,
      (L *ᵥ z) () = (z k - ∑ k' ∈ Finset.univ.erase k, pBar k' * z k') / pBar k := by
    intro z
    simp only [L, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hsum : (∑ k' ∈ Finset.univ.erase k,
        (if k' = k then (pBar k)⁻¹ else -(pBar k' / pBar k)) * z k') =
        -(∑ k' ∈ Finset.univ.erase k, pBar k' * z k') / pBar k := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k' hk' ↦ ?_
      have hne : k' ≠ k := Finset.ne_of_mem_erase hk'
      simp [hne]
      ring
    simp only [↓reduceIte]
    rw [hsum]
    ring
  have hmap : (fun x : Fin K → ℂ ↦
      fun (_ : Unit) ↦ (x k - ∑ k' ∈ Finset.univ.erase k, pBar k' * x k') / pBar k) =
      fun x ↦ L *ᵥ x + 0 := by
    ext x u
    cases u
    simp [hLvec x]
  have hvIn : ∀ k', 0 ≤ vIn k' := fun k' ↦ by
    by_cases hk' : k' = k
    · simp [vIn, hk', (inv_pos.mpr hlam).le]
    · simp [vIn, hk', hv k']
  rw [hmap, TauCeti.Probability.map_affine_properComplexGaussianMeasure mIn
    (diagonal_posSemidef_of_nonneg vIn hvIn) L 0]
  congr 1
  · ext u
    cases u
    simp only [Pi.add_apply, Pi.zero_apply, add_zero, hLvec mIn, fwdDeltaToHMean_def]
    simp only [mIn, ↓reduceIte]
    congr 2
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hne : k' ≠ k := Finset.ne_of_mem_erase hk'
    simp [hne]
  · ext u v
    cases u; cases v
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Complex.star_def, L, Matrix.of_apply, mul_ite, mul_zero, ite_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hnsK : pBar k * (starRingEnd ℂ) (pBar k) = (Complex.normSq (pBar k) : ℂ) :=
      Complex.mul_conj (pBar k)
    have hlamNe : (lamHat : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    have hp0' : (starRingEnd ℂ) (pBar k) ≠ 0 := (map_ne_zero _).mpr hp
    have hdiag : (pBar k)⁻¹ * (vIn k : ℂ) * (starRingEnd ℂ) (pBar k)⁻¹ =
        (lamHat⁻¹ : ℂ) / (Complex.normSq (pBar k) : ℂ) := by
      simp only [vIn, ↓reduceIte, ← hnsK, map_inv₀]
      push_cast
      field_simp
    have hoff : (∑ x ∈ Finset.univ.erase k,
        -(pBar x / pBar k) * (vIn x : ℂ) * (starRingEnd ℂ) (-(pBar x / pBar k))) =
        (∑ x ∈ Finset.univ.erase k,
          (Complex.normSq (pBar x) : ℂ) * (vBwd x : ℂ)) / (Complex.normSq (pBar k) : ℂ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hne : x ≠ k := Finset.ne_of_mem_erase hx
      have hnsX : pBar x * (starRingEnd ℂ) (pBar x) = (Complex.normSq (pBar x) : ℂ) :=
        Complex.mul_conj (pBar x)
      simp only [vIn, hne, ↓reduceIte, ← hnsK, ← hnsX, map_neg, map_div₀]
      field_simp
    have hsplit : (if k = k then (pBar k)⁻¹ * (vIn k : ℂ) *
        (starRingEnd ℂ) (if k = k then (pBar k)⁻¹ else -(pBar k / pBar k)) else
        -(pBar k / pBar k) * (vIn k : ℂ) *
        (starRingEnd ℂ) (if k = k then (pBar k)⁻¹ else -(pBar k / pBar k))) +
        (∑ x ∈ Finset.univ.erase k,
          if x = k then (pBar k)⁻¹ * (vIn x : ℂ) *
            (starRingEnd ℂ) (if x = k then (pBar k)⁻¹ else -(pBar x / pBar k)) else
          -(pBar x / pBar k) * (vIn x : ℂ) *
            (starRingEnd ℂ) (if x = k then (pBar k)⁻¹ else -(pBar x / pBar k))) =
        (pBar k)⁻¹ * (vIn k : ℂ) * (starRingEnd ℂ) (pBar k)⁻¹ +
        ∑ x ∈ Finset.univ.erase k,
          -(pBar x / pBar k) * (vIn x : ℂ) * (starRingEnd ℂ) (-(pBar x / pBar k)) := by
      simp only [↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp [Finset.ne_of_mem_erase hx]
    rw [hsplit, hdiag, hoff, fwdDeltaToHVar_def]
    push_cast
    ring

end Papers.arxiv_2305_09954
