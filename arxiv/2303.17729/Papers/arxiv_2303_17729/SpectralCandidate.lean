module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "Bethe Ansatz and
   Rogers-Ramanujan-type identities", arXiv:2303.17729 (v1), https://arxiv.org/abs/2303.17729.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17729.SpectralEquivalence

import PaperLib.NumberTheory.QSeries.ThetaFactorization
import PaperLib.NumberTheory.QSeries.ThetaIdentities
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Analytic.ExtractZeros

/-!
# Meromorphic Spectral Candidate and Punctured-Plane Holomorphic Extension

Formalizes the $\theta$-ratio candidate $F(x) = G(x) / \Theta(x)$ for $Q(x)$ from Eq. (16) and its
punctured-plane holomorphic extension under the alternative spectral equations Eq. (17) in Section 1
of Sergey Sergeev's *Bethe Ansatz and Rogers-Ramanujan-type identities* (`arXiv:2303.17729v1`):

1. **Pointwise Baxter $TQ$-equation away from $\Theta$-zeros**: away from $0$ and the zeros of the
   Wronskian $\Theta(x)$, the candidate $F(x)$ (`spectralCandidate`) satisfies Baxter's
   $TQ$-difference equation identically (`baxterTQ_spectralCandidate`).
2. **Exact Wronskian-numerator shift identities and $q$-orbit vanishing**: two division-free
   algebraic identities (`spectralNumerator_wronskian_shift_first` and
   `spectralNumerator_wronskian_shift_second`) relate $G(x)$ and $G(x / q)$ to $\Theta(x)$,
   yielding upward and downward $q$-shift propagation of zeros (`spectralNumerator_eq_zero_mul_q`,
   `spectralNumerator_eq_zero_div_q`) and full $q$-orbit vanishing
   (`spectralNumerator_eq_zero_zpow`) from `SpectralBAE2`.
3. **Removable singularities along $\{q^m z_k\}$**: when $\Theta(x)$ admits a simple-orbit
   $\theta$-product factorization and $G$ vanishes on $\{q^m z_k\}$, `spectralCandidate` extends to
   a holomorphic solution of Baxter's $TQ$-equation on $\mathbb{C} \setminus \{0\}$
   (`exists_differentiableOn_compl_zero_baxterTQ_of_orbits`).

## Main declarations

* `Papers.arxiv_2303_17729.spectralNumerator`: numerator $G(x)$ obtained from Eq. (16) via
  $\Theta(x) = \omega (-x)^N \Theta(q x)$.
* `Papers.arxiv_2303_17729.spectralCandidate`: meromorphic candidate $F(x) = G(x) / \Theta(x)$.
* `Papers.arxiv_2303_17729.baxterTQ_spectralCandidate`: Baxter's $TQ$-equation for
  `spectralCandidate` away from $0$ and zeros of $\Theta$.
* `Papers.arxiv_2303_17729.spectralNumerator_wronskian_shift_first`,
  `Papers.arxiv_2303_17729.spectralNumerator_wronskian_shift_second`: algebraic $q$-shift
  identities expressing linear combinations of $G(x)$ and $G(x / q)$ as multiples of $\Theta(x)$.
* `Papers.arxiv_2303_17729.spectralNumerator_eq_zero_mul_q`,
  `Papers.arxiv_2303_17729.spectralNumerator_eq_zero_div_q`,
  `Papers.arxiv_2303_17729.spectralNumerator_eq_zero_zpow`: propagation of zeros of $G$ along
  each $q$-orbit $\{q^m z_k\}_{m \in \mathbb{Z}}$.
* `Papers.arxiv_2303_17729.exists_differentiableOn_compl_zero_baxterTQ_of_orbits`: holomorphic
  extension of `spectralCandidate` across all $\Theta$-zeros on $\mathbb{C} \setminus \{0\}$.

## Source correspondence

* `main.tex` (`arXiv:2303.17729v1`):
  * Eq. (`\label{Q2}`), lines 193–196: `spectralNumerator`, `spectralCandidate`,
    `baxterTQ_spectralCandidate`.
  * Eq. (`\label{BAE2}`), lines 197–202: `spectralNumerator_wronskian_shift_first`,
    `spectralNumerator_wronskian_shift_second`, `spectralNumerator_eq_zero_zpow`,
    `exists_differentiableOn_compl_zero_baxterTQ_of_orbits`.
-/

public section

namespace Papers.arxiv_2303_17729

open Complex Filter Metric Polynomial Set Topology

/-! ### Candidate $Q$-function from Eq. (16) and its $TQ$-difference identity -/

/-- Numerator $G(x)$ obtained after multiplying Eq. (16) by $\Theta(x)$ and using
$\Theta(x) = \omega (-x)^N \Theta(q x)$:
$G(x) = (1 - \omega q^S \xi^N)(H'(x) (\xi x; q)_\infty^N +
  \kappa' x^S (-x)^N H(x) (\xi/x; q)_\infty^N)$. -/
noncomputable def spectralNumerator (H H' : ℂ → ℂ) (q ξ ω κ' : ℂ) (N S : ℕ) (x : ℂ) : ℂ :=
  (1 - ω * q ^ S * ξ ^ N) *
    (H' x * (TauCeti.qPochhammerInf (ξ * x) q) ^ N +
      κ' * x ^ S * (-x) ^ N * H x * (TauCeti.qPochhammerInf (ξ / x) q) ^ N)

/-- Defining formula for `spectralNumerator`. -/
theorem spectralNumerator_def (H H' : ℂ → ℂ) (q ξ ω κ' : ℂ) (N S : ℕ) (x : ℂ) :
    spectralNumerator H H' q ξ ω κ' N S x =
      (1 - ω * q ^ S * ξ ^ N) *
        (H' x * (TauCeti.qPochhammerInf (ξ * x) q) ^ N +
          κ' * x ^ S * (-x) ^ N * H x * (TauCeti.qPochhammerInf (ξ / x) q) ^ N) := by
  rfl

/-- Evaluation of `spectralNumerator`. -/
@[simp, grind =]
theorem spectralNumerator_apply (H H' : ℂ → ℂ) (q ξ ω κ' : ℂ) (N S : ℕ) (x : ℂ) :
    spectralNumerator H H' q ξ ω κ' N S x =
      (1 - ω * q ^ S * ξ ^ N) *
        (H' x * (TauCeti.qPochhammerInf (ξ * x) q) ^ N +
          κ' * x ^ S * (-x) ^ N * H x * (TauCeti.qPochhammerInf (ξ / x) q) ^ N) := by
  rfl

/-- Meromorphic candidate $F(x) = G(x) / \Theta(x)$ for $Q(x)$ from Eq. (16). -/
noncomputable def spectralCandidate (H H' : ℂ → ℂ) (q ξ ω κ' : ℂ) (N S : ℕ) (x : ℂ) : ℂ :=
  spectralNumerator H H' q ξ ω κ' N S x / wronskianTheta H H' q ξ N S x

/-- Defining formula for `spectralCandidate`. -/
theorem spectralCandidate_def (H H' : ℂ → ℂ) (q ξ ω κ' : ℂ) (N S : ℕ) (x : ℂ) :
    spectralCandidate H H' q ξ ω κ' N S x =
      spectralNumerator H H' q ξ ω κ' N S x / wronskianTheta H H' q ξ N S x := by
  rfl

/-- Evaluation of `spectralCandidate`. -/
@[simp, grind =]
theorem spectralCandidate_apply (H H' : ℂ → ℂ) (q ξ ω κ' : ℂ) (N S : ℕ) (x : ℂ) :
    spectralCandidate H H' q ξ ω κ' N S x =
      spectralNumerator H H' q ξ ω κ' N S x / wronskianTheta H H' q ξ N S x := by
  rfl

private lemma qPochhammerInf_pow_div_shift {q ξ x : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (N : ℕ) :
    (TauCeti.qPochhammerInf (ξ * (x / q)) q) ^ N =
      (1 - ξ * x / q) ^ N * (TauCeti.qPochhammerInf (ξ * x) q) ^ N := by
  rw [← mul_pow]
  congr 1
  have hmul : ξ * (x / q) * q = ξ * x := by field_simp [hq0]
  conv_lhs => rw [TauCeti.qPochhammerInf_eq_mul_shift hq1 (ξ * (x / q)), hmul]
  ring

private lemma qPochhammerInf_pow_inv_shift {q ξ x : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hx : x ≠ 0)
    (N : ℕ) :
    (TauCeti.qPochhammerInf (ξ / x) q) ^ N =
      (1 - ξ / x) ^ N * (TauCeti.qPochhammerInf (ξ / (x / q)) q) ^ N := by
  rw [← mul_pow]
  congr 1
  have hmul : ξ / x * q = ξ / (x / q) := by field_simp [hq0, hx]
  conv_lhs => rw [TauCeti.qPochhammerInf_eq_mul_shift hq1 (ξ / x), hmul]

private lemma baxterTQ_spectralCandidate_firstTerm {t : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (ht : IsTransferMatrix N S q ξ ω t)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    {x : ℂ} (hx : x ≠ 0)
    (hΘx : wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x ≠ 0) :
    let H := auxH t N S q ξ ω
    let H' := auxHPrime t N S q ξ ω
    let Θ := wronskianTheta H H' q ξ N S
    let A := fun y : ℂ ↦ H' y * (TauCeti.qPochhammerInf (ξ * y) q) ^ N / Θ y
    t.eval x * A x = (1 - ξ * x) ^ N * A (q * x) + ω * q ^ S * (ξ - x) ^ N * A (x / q) := by
  intro H H' Θ A
  have hxq : x / q ≠ 0 := div_ne_zero hx hq0
  have hnx : (-x) ^ N ≠ 0 := pow_ne_zero N (neg_ne_zero.mpr hx)
  have hnxq : (-x / q) ^ N ≠ 0 := pow_ne_zero N (div_ne_zero (neg_ne_zero.mpr hx) hq0)
  have hshift_qx : Θ x = ω * (-x) ^ N * Θ (q * x) :=
    wronskianTheta_qShift hq0 hq1 hω ht hres hres' hx
  have hshift_xq : Θ (x / q) = ω * (-x / q) ^ N * Θ x := by
    have hs := wronskianTheta_qShift hq0 hq1 hω ht hres hres' hxq
    rw [mul_div_cancel₀ x hq0, ← neg_div] at hs
    exact hs
  have hΘqx : Θ (q * x) ≠ 0 := fun h0 ↦ hΘx (by rw [h0, mul_zero] at hshift_qx; exact hshift_qx)
  have hpoch_qx : (1 - ξ * x) ^ N * (TauCeti.qPochhammerInf (ξ * (q * x)) q) ^ N =
      (TauCeti.qPochhammerInf (ξ * x) q) ^ N := by
    rw [← mul_pow]; congr 1; rw [TauCeti.qPochhammerInf_eq_mul_shift hq1 (ξ * x)]; ring
  have hpoch_xq := qPochhammerInf_pow_div_shift (ξ := ξ) hq0 hq1 (x := x) N
  have hTH' := baxterTH_auxHPrime hq0 hq1 hω ht hres' hx
  rw [eval_baxterGammaPrime] at hTH'
  have hA_qx : (1 - ξ * x) ^ N * A (q * x) =
      ω * (-x) ^ N * H' (q * x) * (TauCeti.qPochhammerInf (ξ * x) q) ^ N / Θ x := by
    dsimp only [A]
    rw [hshift_qx]
    have h1 : (1 - ξ * x) ^ N * (H' (q * x) * (TauCeti.qPochhammerInf (ξ * (q * x)) q) ^ N /
        Θ (q * x)) = H' (q * x) * (TauCeti.qPochhammerInf (ξ * x) q) ^ N / Θ (q * x) := by
      rw [← mul_div_assoc, show (1 - ξ * x) ^ N * (H' (q * x) *
          (TauCeti.qPochhammerInf (ξ * (q * x)) q) ^ N) =
        H' (q * x) * ((1 - ξ * x) ^ N * (TauCeti.qPochhammerInf (ξ * (q * x)) q) ^ N) by ring,
        hpoch_qx]
    rw [h1]
    field_simp [hω, hnx, hΘqx]
  have hA_xq : ω * q ^ S * (ξ - x) ^ N * A (x / q) =
      ω * (-x) ^ N * (ω⁻¹ * q ^ S * (1 - ξ * x⁻¹) ^ N * (ξ - q * x⁻¹) ^ N * H' (x / q)) *
        (TauCeti.qPochhammerInf (ξ * x) q) ^ N / Θ x := by
    dsimp only [A]
    rw [hpoch_xq, hshift_xq]
    have hcoeff : ω * q ^ S * (ξ - x) ^ N * (1 - ξ * x / q) ^ N / (ω * (-x / q) ^ N) =
        ω * (-x) ^ N * (ω⁻¹ * q ^ S * (1 - ξ * x⁻¹) ^ N * (ξ - q * x⁻¹) ^ N) := by
      rw [div_eq_iff (mul_ne_zero hω hnxq)]
      have hp : (ξ - x) ^ N * (1 - ξ * x / q) ^ N =
          (-x / q) ^ N * (-x) ^ N * (1 - ξ * x⁻¹) ^ N * (ξ - q * x⁻¹) ^ N := by
        rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
        congr 1; field_simp [hq0, hx]; ring
      have hω_inv : ω * ω⁻¹ = 1 := mul_inv_cancel₀ hω
      calc ω * q ^ S * (ξ - x) ^ N * (1 - ξ * x / q) ^ N
          = ω * q ^ S * ((ξ - x) ^ N * (1 - ξ * x / q) ^ N) := by ring
        _ = ω * (ω * ω⁻¹) * q ^ S * (-x / q) ^ N * (-x) ^ N *
              (1 - ξ * x⁻¹) ^ N * (ξ - q * x⁻¹) ^ N := by rw [hp, hω_inv]; ring
        _ = (ω * (-x) ^ N * (ω⁻¹ * q ^ S * (1 - ξ * x⁻¹) ^ N * (ξ - q * x⁻¹) ^ N)) *
              (ω * (-x / q) ^ N) := by ring
    calc ω * q ^ S * (ξ - x) ^ N *
          (H' (x / q) * ((1 - ξ * x / q) ^ N * (TauCeti.qPochhammerInf (ξ * x) q) ^ N) /
            (ω * (-x / q) ^ N * Θ x))
        = (ω * q ^ S * (ξ - x) ^ N * (1 - ξ * x / q) ^ N / (ω * (-x / q) ^ N)) *
            (H' (x / q) * (TauCeti.qPochhammerInf (ξ * x) q) ^ N / Θ x) := by ring
      _ = ω * (-x) ^ N * (ω⁻¹ * q ^ S * (1 - ξ * x⁻¹) ^ N * (ξ - q * x⁻¹) ^ N * H' (x / q)) *
            (TauCeti.qPochhammerInf (ξ * x) q) ^ N / Θ x := by rw [hcoeff]; ring
  rw [hA_qx, hA_xq, ← add_div]
  dsimp only [A]
  have hnum : t.eval x * (H' x * (TauCeti.qPochhammerInf (ξ * x) q) ^ N) =
      ω * (-x) ^ N * H' (q * x) * (TauCeti.qPochhammerInf (ξ * x) q) ^ N +
        ω * (-x) ^ N * (ω⁻¹ * q ^ S * (1 - ξ * x⁻¹) ^ N * (ξ - q * x⁻¹) ^ N * H' (x / q)) *
          (TauCeti.qPochhammerInf (ξ * x) q) ^ N := by
    rw [← mul_dualTransfer_eq hω N hx]
    linear_combination ω * (-x) ^ N * (TauCeti.qPochhammerInf (ξ * x) q) ^ N * hTH'
  rw [mul_div_assoc', hnum]

private lemma baxterTQ_spectralCandidate_secondTerm {t : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (ht : IsTransferMatrix N S q ξ ω t)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    {x : ℂ} (hx : x ≠ 0)
    (hΘx : wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x ≠ 0) :
    let H := auxH t N S q ξ ω
    let H' := auxHPrime t N S q ξ ω
    let Θ := wronskianTheta H H' q ξ N S
    let B := fun y : ℂ ↦ y ^ S * H y * (TauCeti.qPochhammerInf (ξ / y) q) ^ N / Θ (q * y)
    t.eval x * B x = (1 - ξ * x) ^ N * B (q * x) + ω * q ^ S * (ξ - x) ^ N * B (x / q) := by
  intro H H' Θ B
  have hqx : q * x ≠ 0 := mul_ne_zero hq0 hx
  have hnx : (-x) ^ N ≠ 0 := pow_ne_zero N (neg_ne_zero.mpr hx)
  have hnqx : (-(q * x)) ^ N ≠ 0 := pow_ne_zero N (neg_ne_zero.mpr hqx)
  have hshift_x : Θ x = ω * (-x) ^ N * Θ (q * x) :=
    wronskianTheta_qShift hq0 hq1 hω ht hres hres' hx
  have hshift_qx : Θ (q * x) = ω * (-(q * x)) ^ N * Θ (q * (q * x)) :=
    wronskianTheta_qShift hq0 hq1 hω ht hres hres' hqx
  have hΘqx : Θ (q * x) ≠ 0 := fun h0 ↦ hΘx (by rw [h0, mul_zero] at hshift_x; exact hshift_x)
  have hΘqqx : Θ (q * (q * x)) ≠ 0 :=
    fun h0 ↦ hΘqx (by rw [h0, mul_zero] at hshift_qx; exact hshift_qx)
  have hpoch_qx := qPochhammerInf_pow_inv_shift (ξ := ξ) hq0 hq1 hqx N
  have hpoch_xq := qPochhammerInf_pow_inv_shift (ξ := ξ) hq0 hq1 hx N
  have hdiv_qx : q * x / q = x := mul_div_cancel_left₀ x hq0
  rw [hdiv_qx] at hpoch_qx
  have hTH := baxterTH_auxH hq0 hq1 hres (isTransferMatrix_iff.mp ht).2.2.1 x
  rw [eval_baxterGamma] at hTH
  have hB_qx : (1 - ξ * x) ^ N * B (q * x) =
      x ^ S * (ω * q ^ S * (1 - ξ * x) ^ N * (ξ - q * x) ^ N * H (q * x)) *
        (TauCeti.qPochhammerInf (ξ / x) q) ^ N / Θ (q * x) := by
    dsimp only [B]
    rw [hpoch_qx]
    have hcoeff : (1 - ξ * x) ^ N * (q * x) ^ S * (1 - ξ / (q * x)) ^ N * (ω * (-(q * x)) ^ N) =
        x ^ S * (ω * q ^ S * (1 - ξ * x) ^ N * (ξ - q * x) ^ N) := by
      have hp : (1 - ξ / (q * x)) ^ N * (-(q * x)) ^ N = (ξ - q * x) ^ N := by
        rw [← mul_pow]; congr 1; field_simp [hq0, hx]; ring
      calc (1 - ξ * x) ^ N * (q * x) ^ S * (1 - ξ / (q * x)) ^ N * (ω * (-(q * x)) ^ N)
          = ω * q ^ S * x ^ S * (1 - ξ * x) ^ N *
              ((1 - ξ / (q * x)) ^ N * (-(q * x)) ^ N) := by rw [mul_pow]; ring
        _ = x ^ S * (ω * q ^ S * (1 - ξ * x) ^ N * (ξ - q * x) ^ N) := by rw [hp]; ring
    calc (1 - ξ * x) ^ N *
          ((q * x) ^ S * H (q * x) *
            ((1 - ξ / (q * x)) ^ N * (TauCeti.qPochhammerInf (ξ / x) q) ^ N) /
            Θ (q * (q * x)))
        = ((1 - ξ * x) ^ N * (q * x) ^ S * (1 - ξ / (q * x)) ^ N * (ω * (-(q * x)) ^ N)) *
            (H (q * x) * (TauCeti.qPochhammerInf (ξ / x) q) ^ N / Θ (q * x)) := by
          rw [hshift_qx]; field_simp [hω, hnqx, hΘqqx]
      _ = x ^ S * (ω * q ^ S * (1 - ξ * x) ^ N * (ξ - q * x) ^ N * H (q * x)) *
            (TauCeti.qPochhammerInf (ξ / x) q) ^ N / Θ (q * x) := by rw [hcoeff]; ring
  have hB_xq : ω * q ^ S * (ξ - x) ^ N * B (x / q) =
      x ^ S * H (x / q) * (TauCeti.qPochhammerInf (ξ / x) q) ^ N / Θ (q * x) := by
    dsimp only [B]
    have hqx_cancel : q * (x / q) = x := mul_div_cancel₀ x hq0
    rw [hqx_cancel, hshift_x, hpoch_xq]
    have h1 : (ξ - x) ^ N = (-x) ^ N * (1 - ξ / x) ^ N := by
      rw [← mul_pow]; congr 1; field_simp [hx]; ring
    rw [h1, div_pow]
    field_simp [hq0, hω, hnx, hΘqx]
  rw [hB_qx, hB_xq, ← add_div]
  dsimp only [B]
  have hnum : t.eval x * (x ^ S * H x * (TauCeti.qPochhammerInf (ξ / x) q) ^ N) =
      x ^ S * (ω * q ^ S * (1 - ξ * x) ^ N * (ξ - q * x) ^ N * H (q * x)) *
        (TauCeti.qPochhammerInf (ξ / x) q) ^ N +
      x ^ S * H (x / q) * (TauCeti.qPochhammerInf (ξ / x) q) ^ N := by
    linear_combination x ^ S * (TauCeti.qPochhammerInf (ξ / x) q) ^ N * hTH
  rw [mul_div_assoc', hnum]

/-- Away from $0$ and the zeros of $\Theta(x)$, the candidate $F(x)$ (`spectralCandidate`)
satisfies Baxter's $TQ$-equation identically. -/
theorem baxterTQ_spectralCandidate {t : Polynomial ℂ} {q ξ ω κ' : ℂ} {N S : ℕ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (ht : IsTransferMatrix N S q ξ ω t)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    {x : ℂ} (hx : x ≠ 0)
    (hΘx : wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x ≠ 0) :
    t.eval x *
        spectralCandidate (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ ω κ' N S x =
      (1 - ξ * x) ^ N *
          spectralCandidate (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ ω κ' N S (q * x) +
        ω * q ^ S * (ξ - x) ^ N *
          spectralCandidate (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ ω κ' N S (x / q) := by
  have h1 := baxterTQ_spectralCandidate_firstTerm hq0 hq1 hω ht hres hres' hx hΘx
  have h2 := baxterTQ_spectralCandidate_secondTerm hq0 hq1 hω ht hres hres' hx hΘx
  dsimp only at h1 h2
  set H := auxH t N S q ξ ω
  set H' := auxHPrime t N S q ξ ω
  have hqx : q * x ≠ 0 := mul_ne_zero hq0 hx
  have hxq : x / q ≠ 0 := div_ne_zero hx hq0
  have hF_eq : ∀ y : ℂ, y ≠ 0 →
      spectralCandidate H H' q ξ ω κ' N S y = (1 - ω * q ^ S * ξ ^ N) *
        (H' y * (TauCeti.qPochhammerInf (ξ * y) q) ^ N / wronskianTheta H H' q ξ N S y) +
        (1 - ω * q ^ S * ξ ^ N) * κ' * ω⁻¹ *
          (y ^ S * H y * (TauCeti.qPochhammerInf (ξ / y) q) ^ N /
            wronskianTheta H H' q ξ N S (q * y)) := by
    intro y hy
    have hshift_y : wronskianTheta H H' q ξ N S y =
        ω * (-y) ^ N * wronskianTheta H H' q ξ N S (q * y) :=
      wronskianTheta_qShift hq0 hq1 hω ht hres hres' hy
    have hden_ne : ω * (-y) ^ N ≠ 0 := mul_ne_zero hω (pow_ne_zero N (neg_ne_zero.mpr hy))
    have hω_inv : ω⁻¹ * ω = 1 := inv_mul_cancel₀ hω
    rw [spectralCandidate_apply, spectralNumerator_apply, mul_add, add_div, mul_div_assoc]
    congr 1
    rw [hshift_y]
    have hnum_y : (1 - ω * q ^ S * ξ ^ N) *
        (κ' * y ^ S * (-y) ^ N * H y * (TauCeti.qPochhammerInf (ξ / y) q) ^ N) =
        (ω * (-y) ^ N) * ((1 - ω * q ^ S * ξ ^ N) * κ' * ω⁻¹ *
          (y ^ S * H y * (TauCeti.qPochhammerInf (ξ / y) q) ^ N)) := by
      calc (1 - ω * q ^ S * ξ ^ N) *
              (κ' * y ^ S * (-y) ^ N * H y * (TauCeti.qPochhammerInf (ξ / y) q) ^ N)
          = (1 - ω * q ^ S * ξ ^ N) * κ' * (ω⁻¹ * ω) * (-y) ^ N *
              (y ^ S * H y * (TauCeti.qPochhammerInf (ξ / y) q) ^ N) := by rw [hω_inv]; ring
        _ = (ω * (-y) ^ N) * ((1 - ω * q ^ S * ξ ^ N) * κ' * ω⁻¹ *
              (y ^ S * H y * (TauCeti.qPochhammerInf (ξ / y) q) ^ N)) := by ring
    rw [hnum_y, mul_div_mul_left _ _ hden_ne, mul_div_assoc]
  rw [hF_eq x hx, hF_eq (q * x) hqx, hF_eq (x / q) hxq]
  linear_combination (1 - ω * q ^ S * ξ ^ N) * h1 +
    ((1 - ω * q ^ S * ξ ^ N) * κ' * ω⁻¹) * h2

/-! ### Exact Wronskian-numerator shift identities and $q$-orbit vanishing -/

/-- First algebraic Wronskian-numerator $q$-shift identity: eliminates the $H'$ cross-term via
$(\xi / x; q)_\infty^N = (1 - \xi / x)^N (\xi / (x / q); q)_\infty^N$ to express
$(-(x/q))^N H(x/q) G(x) - q^S (\xi - x)^N H(x) G(x/q)$ as a multiple of $\Theta(x)$. -/
theorem spectralNumerator_wronskian_shift_first (H H' : ℂ → ℂ) {q : ℂ} (ξ ω κ' : ℂ) (N S : ℕ)
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) :
    (-(x / q)) ^ N * H (x / q) * spectralNumerator H H' q ξ ω κ' N S x -
        q ^ S * (ξ - x) ^ N * H x * spectralNumerator H H' q ξ ω κ' N S (x / q) =
      (1 - ω * q ^ S * ξ ^ N) * (-(x / q)) ^ N *
        (TauCeti.qPochhammerInf (ξ * x) q) ^ N * wronskianTheta H H' q ξ N S x := by
  have hpoch_x := qPochhammerInf_pow_div_shift (ξ := ξ) hq0 hq1 (x := x) N
  have hpoch_inv := qPochhammerInf_pow_inv_shift (ξ := ξ) hq0 hq1 hx N
  have hfac1 : (-x) ^ N * (1 - ξ / x) ^ N = (ξ - x) ^ N := by
    rw [← mul_pow]; congr 1; field_simp [hx]; ring
  have hfac2 : (1 - ξ * x / q) ^ N = (-(x / q)) ^ N * (ξ - q / x) ^ N := by
    rw [← mul_pow]; congr 1; field_simp [hq0, hx]; ring
  have hqS : x ^ S = q ^ S * (x / q) ^ S := by rw [← mul_pow, mul_div_cancel₀ x hq0]
  rw [spectralNumerator_apply, spectralNumerator_apply, wronskianTheta_apply, hpoch_x, hpoch_inv,
    hfac2, hqS]
  linear_combination (1 - ω * q ^ S * ξ ^ N) * κ' * q ^ S * (x / q) ^ S * (-(x / q)) ^ N *
    H (x / q) * H x * (TauCeti.qPochhammerInf (ξ / (x / q)) q) ^ N * hfac1

/-- Second algebraic Wronskian-numerator $q$-shift identity: eliminates the $H'$ leading term via
$(\xi (x/q); q)_\infty^N = (1 - \xi x / q)^N (\xi x; q)_\infty^N$ to express
$(1 - \xi x / q)^N H'(x/q) G(x) - H'(x) G(x/q)$ as a multiple of $\Theta(x)$. -/
theorem spectralNumerator_wronskian_shift_second (H H' : ℂ → ℂ) {q : ℂ} (ξ ω κ' : ℂ) (N S : ℕ)
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0) :
    (1 - ξ * x / q) ^ N * H' (x / q) * spectralNumerator H H' q ξ ω κ' N S x -
        H' x * spectralNumerator H H' q ξ ω κ' N S (x / q) =
      -((1 - ω * q ^ S * ξ ^ N) * κ' * (x / q) ^ S * (-(x / q)) ^ N *
        (TauCeti.qPochhammerInf (ξ / (x / q)) q) ^ N * wronskianTheta H H' q ξ N S x) := by
  have hpoch_x := qPochhammerInf_pow_div_shift (ξ := ξ) hq0 hq1 (x := x) N
  have hpoch_inv := qPochhammerInf_pow_inv_shift (ξ := ξ) hq0 hq1 hx N
  have hfac1 : (-x) ^ N * (1 - ξ / x) ^ N = (ξ - x) ^ N := by
    rw [← mul_pow]; congr 1; field_simp [hx]; ring
  have hfac2 : (1 - ξ * x / q) ^ N = (-(x / q)) ^ N * (ξ - q / x) ^ N := by
    rw [← mul_pow]; congr 1; field_simp [hq0, hx]; ring
  have hqS : x ^ S = q ^ S * (x / q) ^ S := by rw [← mul_pow, mul_div_cancel₀ x hq0]
  rw [spectralNumerator_apply, spectralNumerator_apply, wronskianTheta_apply, hpoch_x, hpoch_inv,
    hfac2, hqS]
  linear_combination (1 - ω * q ^ S * ξ ^ N) * κ' * q ^ S * (x / q) ^ S * (-(x / q)) ^ N *
    (ξ - q / x) ^ N * H' (x / q) * H x * (TauCeti.qPochhammerInf (ξ / (x / q)) q) ^ N * hfac1

/-- Upward $q$-shift propagation of zeros of `spectralNumerator`: if $\Theta(q y) = 0$ and
$G(y) = 0$ at $y \ne 0$, and either $H(y) \ne 0$ or both $1 - \xi y \ne 0$ and $H'(y) \ne 0$, then
$G(q y) = 0$. -/
theorem spectralNumerator_eq_zero_mul_q {H H' : ℂ → ℂ} {q ξ ω κ' : ℂ} {N S : ℕ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {y : ℂ} (hy : y ≠ 0)
    (hΘ : wronskianTheta H H' q ξ N S (q * y) = 0)
    (hG : spectralNumerator H H' q ξ ω κ' N S y = 0)
    (hstep : H y ≠ 0 ∨ (1 - ξ * y ≠ 0 ∧ H' y ≠ 0)) :
    spectralNumerator H H' q ξ ω κ' N S (q * y) = 0 := by
  have hqy : q * y ≠ 0 := mul_ne_zero hq0 hy
  have hdiv : q * y / q = y := mul_div_cancel_left₀ y hq0
  rcases hstep with hHy | ⟨h1ξy, hH'y⟩
  · have hid := spectralNumerator_wronskian_shift_first H H' ξ ω κ' N S hq0 hq1 hqy
    rw [hdiv, hG, hΘ, mul_zero, mul_zero, sub_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_left
      (mul_ne_zero (pow_ne_zero N (neg_ne_zero.mpr hy)) hHy)
  · have hid := spectralNumerator_wronskian_shift_second H H' ξ ω κ' N S hq0 hq1 hqy
    have hlin : 1 - ξ * (q * y) / q = 1 - ξ * y := by field_simp [hq0]
    rw [hdiv, hlin, hG, hΘ, mul_zero, mul_zero, neg_zero, sub_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_left (mul_ne_zero (pow_ne_zero N h1ξy) hH'y)

/-- Downward $q$-shift propagation of zeros of `spectralNumerator`: if $\Theta(x) = 0$ and
$G(x) = 0$ at $x \ne 0$, and either $H'(x) \ne 0$ or both $\xi - x \ne 0$ and $H(x) \ne 0$, then
$G(x / q) = 0$. -/
theorem spectralNumerator_eq_zero_div_q {H H' : ℂ → ℂ} {q ξ ω κ' : ℂ} {N S : ℕ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) {x : ℂ} (hx : x ≠ 0)
    (hΘ : wronskianTheta H H' q ξ N S x = 0)
    (hG : spectralNumerator H H' q ξ ω κ' N S x = 0)
    (hstep : H' x ≠ 0 ∨ (ξ - x ≠ 0 ∧ H x ≠ 0)) :
    spectralNumerator H H' q ξ ω κ' N S (x / q) = 0 := by
  rcases hstep with hH'x | ⟨hξx, hHx⟩
  · have hid := spectralNumerator_wronskian_shift_second H H' ξ ω κ' N S hq0 hq1 hx
    rw [hG, hΘ, mul_zero, mul_zero, neg_zero, zero_sub, neg_eq_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_left hH'x
  · have hid := spectralNumerator_wronskian_shift_first H H' ξ ω κ' N S hq0 hq1 hx
    rw [hG, hΘ, mul_zero, mul_zero, zero_sub, neg_eq_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero S hq0) (pow_ne_zero N hξx)) hHx)

/-- Full $q$-orbit vanishing of `spectralNumerator`: if $\{z_k\}$ are nonzero roots of $\Theta$
satisfying `SpectralBAE2` and the upward/downward nondegeneracy conditions hold along the positive
and negative $q$-shifts of $z_k$, then $G(q^m z_k) = 0$ for all $k$ and all $m \in \mathbb{Z}$. -/
theorem spectralNumerator_eq_zero_zpow {t : Polynomial ℂ} {q ξ ω κ' : ℂ} {N S : ℕ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (ht : IsTransferMatrix N S q ξ ω t)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    {z : Fin N → ℂ} (hz_ne : ∀ k : Fin N, z k ≠ 0)
    (hz_root : ∀ k : Fin N,
      wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S (z k) = 0)
    (hBAE2 : SpectralBAE2 (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ κ' N S z)
    (h_up : ∀ k : Fin N, ∀ n : ℕ,
      auxH t N S q ξ ω (q ^ n * z k) ≠ 0 ∨
        (1 - ξ * (q ^ n * z k) ≠ 0 ∧ auxHPrime t N S q ξ ω (q ^ n * z k) ≠ 0))
    (h_down : ∀ k : Fin N, ∀ n : ℕ,
      auxHPrime t N S q ξ ω (q ^ (-(n : ℤ)) * z k) ≠ 0 ∨
        (ξ - q ^ (-(n : ℤ)) * z k ≠ 0 ∧
          auxH t N S q ξ ω (q ^ (-(n : ℤ)) * z k) ≠ 0))
    (k : Fin N) (m : ℤ) :
    spectralNumerator (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ ω κ' N S
      (q ^ m * z k) = 0 := by
  set H := auxH t N S q ξ ω
  set H' := auxHPrime t N S q ξ ω
  set Θ := wronskianTheta H H' q ξ N S
  have hΘ_zpow : ∀ r : ℤ, Θ (q ^ r * z k) = 0 := by
    intro r
    induction r using Int.induction_on with
    | zero => rw [zpow_zero, one_mul]; exact hz_root k
    | succ n ih =>
      have hxn : q ^ (n : ℤ) * z k ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) (hz_ne k)
      have hsh : Θ (q ^ (n : ℤ) * z k) =
          ω * (-(q ^ (n : ℤ) * z k)) ^ N * Θ (q * (q ^ (n : ℤ) * z k)) :=
        wronskianTheta_qShift hq0 hq1 hω ht hres hres' hxn
      rw [ih] at hsh
      have hmul : q ^ ((n : ℤ) + 1) * z k = q * (q ^ (n : ℤ) * z k) := by
        rw [zpow_add_one₀ hq0]; ring
      rw [hmul]
      exact (mul_eq_zero.mp hsh.symm).resolve_left
        (mul_ne_zero hω (pow_ne_zero N (neg_ne_zero.mpr hxn)))
    | pred n ih =>
      have hxn : q ^ (-(n : ℤ) - 1) * z k ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) (hz_ne k)
      have hsh : Θ (q ^ (-(n : ℤ) - 1) * z k) =
          ω * (-(q ^ (-(n : ℤ) - 1) * z k)) ^ N * Θ (q * (q ^ (-(n : ℤ) - 1) * z k)) :=
        wronskianTheta_qShift hq0 hq1 hω ht hres hres' hxn
      have hmul : q * (q ^ (-(n : ℤ) - 1) * z k) = q ^ (-(n : ℤ)) * z k := by
        rw [← mul_assoc, ← zpow_one_add₀ hq0]; ring_nf
      rw [hmul, ih, mul_zero] at hsh
      exact hsh
  have hG0 : spectralNumerator H H' q ξ ω κ' N S (z k) = 0 := by
    rw [spectralNumerator_apply, (spectralBAE2_iff.mp hBAE2) k, mul_zero]
  induction m using Int.induction_on with
  | zero => rw [zpow_zero, one_mul]; exact hG0
  | succ n ih =>
    have hxn : q ^ (n : ℤ) * z k ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) (hz_ne k)
    have hmul : q ^ ((n : ℤ) + 1) * z k = q * (q ^ (n : ℤ) * z k) := by
      rw [zpow_add_one₀ hq0]; ring
    rw [hmul]
    have hstep_n : H (q ^ (n : ℤ) * z k) ≠ 0 ∨
        (1 - ξ * (q ^ (n : ℤ) * z k) ≠ 0 ∧ H' (q ^ (n : ℤ) * z k) ≠ 0) := by
      rw [zpow_natCast]; exact h_up k n
    exact spectralNumerator_eq_zero_mul_q hq0 hq1 hxn
      (by rw [← hmul]; exact hΘ_zpow ((n : ℤ) + 1)) ih hstep_n
  | pred n ih =>
    have hxn : q ^ (-(n : ℤ)) * z k ≠ 0 := mul_ne_zero (zpow_ne_zero _ hq0) (hz_ne k)
    have hdiv : q ^ (-(n : ℤ) - 1) * z k = (q ^ (-(n : ℤ)) * z k) / q := by
      rw [sub_eq_add_neg, zpow_add₀ hq0, zpow_neg_one]; ring
    rw [hdiv]
    exact spectralNumerator_eq_zero_div_q hq0 hq1 hxn (hΘ_zpow (-(n : ℤ))) ih (h_down k n)

/-! ### Holomorphic extension across $\mathbb{C} \setminus \{0\}$ -/

private lemma exists_hasDerivAt_wronskianTheta_ne_zero {q Θ_0 w : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hΘ0 : Θ_0 ≠ 0) {N : ℕ} {z : Fin N → ℂ} (hz_ne : ∀ k : Fin N, z k ≠ 0)
    (hz_disj : ∀ j k : Fin N, j ≠ k → ∀ m : ℤ, z j ≠ q ^ m * z k)
    {Θ : ℂ → ℂ} (hΘ_prod : ∀ x : ℂ, x ≠ 0 → Θ x = Θ_0 * ∏ k : Fin N, TauCeti.qTheta q (x / z k))
    (j : Fin N) (m : ℤ) (hw_eq : w = q ^ m * z j) :
    ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt Θ d w := by
  have hw0 : w ≠ 0 := hw_eq ▸ mul_ne_zero (zpow_ne_zero m hq0) (hz_ne j)
  let z' : Fin N → ℂ := fun i ↦ if i = j then q ^ m * z j else z i
  have hz'_ne : ∀ i : Fin N, z' i ≠ 0 := fun i ↦ by
    dsimp only [z']; split_ifs with hij
    · exact mul_ne_zero (zpow_ne_zero m hq0) (hz_ne j)
    · exact hz_ne i
  have hsep : ∀ i : Fin N, i ≠ j → ∀ r : ℤ, w ≠ q ^ r * z' i := by
    intro i hij r h_eq
    have hzi : z' i = z i := ite_eq_right_iff.mpr fun h ↦ absurd h hij
    rw [hw_eq, hzi] at h_eq
    have hzj : z j = q ^ (r - m) * z i := by
      rw [zpow_sub₀ hq0]; field_simp [hq0]; linear_combination h_eq
    exact hz_disj j i hij.symm (r - m) hzj
  obtain ⟨d₀, hd₀_ne, hd₀⟩ :=
    QSeries.hasDerivAt_prod_qTheta_ne_zero hq1 hz'_ne j (by simp [z', hw_eq]) hsep
  let c_shift : ℂ := (-1 : ℂ) ^ m * q ^ (-(m * (m - 1) / 2))
  have hc_ne : c_shift ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ hq0)
  let Φ : ℂ → ℂ := fun x ↦ (Θ_0 * c_shift) * (x / z' j) ^ (-m) *
    ∏ i : Fin N, TauCeti.qTheta q (x / z' i)
  have hΦ_eq : ∀ᶠ x in nhds w, Θ x = Φ x := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hw0] with x hx
    rw [hΘ_prod x hx]
    dsimp only [Φ]
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ TauCeti.qTheta q (x / z i))
          (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ TauCeti.qTheta q (x / z' i))
          (Finset.mem_univ j)]
    have herase : ∏ i ∈ Finset.univ.erase j, TauCeti.qTheta q (x / z i) =
        ∏ i ∈ Finset.univ.erase j, TauCeti.qTheta q (x / z' i) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [z', Finset.ne_of_mem_erase hi]
    have hzj' : z' j = q ^ m * z j := by simp [z']
    have hdiv : x / z j = q ^ m * (x / z' j) := by rw [hzj']; field_simp [hq0, hz_ne j]
    rw [herase, hdiv, TauCeti.qTheta_zpow_mul hq1 hq0 (div_ne_zero hx (hz'_ne j)) m]
    dsimp only [c_shift]; ring
  have hwj' : w / z' j = 1 := by
    simp [z', hw_eq, div_self (mul_ne_zero (zpow_ne_zero m hq0) (hz_ne j))]
  have h0_prod : (∏ i : Fin N, TauCeti.qTheta q (w / z' i)) = 0 := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ TauCeti.qTheta q (w / z' i))
      (Finset.mem_univ j), hwj', TauCeti.qTheta_one, zero_mul]
  have hpre_diff : DifferentiableAt ℂ (fun x : ℂ ↦ (Θ_0 * c_shift) * (x / z' j) ^ (-m)) w := by
    have hpow_diff : DifferentiableAt ℂ (fun y : ℂ ↦ y ^ (-m)) (w / z' j) :=
      differentiableAt_zpow.mpr (Or.inl (by rw [hwj']; exact one_ne_zero))
    exact (hpow_diff.comp w (differentiableAt_id.div_const (z' j))).const_mul (Θ_0 * c_shift)
  have hΦ_deriv : HasDerivAt Φ ((Θ_0 * c_shift) * d₀) w := by
    have hm := hpre_diff.hasDerivAt.mul hd₀
    rw [h0_prod, mul_zero, zero_add, hwj', one_zpow, mul_one] at hm
    exact hm
  exact ⟨(Θ_0 * c_shift) * d₀, mul_ne_zero (mul_ne_zero hΘ0 hc_ne) hd₀_ne,
    hΦ_deriv.congr_of_eventuallyEq hΦ_eq⟩

private lemma exists_wronskianTheta_ne_zero {q Θ_0 : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hΘ0 : Θ_0 ≠ 0) {N : ℕ} {z : Fin N → ℂ} (hz_ne : ∀ k : Fin N, z k ≠ 0)
    {Θ : ℂ → ℂ}
    (hΘ_prod : ∀ x : ℂ, x ≠ 0 → Θ x = Θ_0 * ∏ k : Fin N, TauCeti.qTheta q (x / z k)) :
    ∃ x₀ : ℂ, x₀ ≠ 0 ∧ Θ x₀ ≠ 0 := by
  have huniq_m : ∀ (k : Fin N) {m₁ m₂ : ℤ},
      ‖q‖ < ‖q ^ m₁ * z k‖ → ‖q ^ m₁ * z k‖ ≤ 1 →
      ‖q‖ < ‖q ^ m₂ * z k‖ → ‖q ^ m₂ * z k‖ ≤ 1 → m₁ = m₂ := by
    have hlt_false : ∀ (k : Fin N) {a b : ℤ}, a < b →
        ‖q ^ a * z k‖ ≤ 1 → ‖q‖ < ‖q ^ b * z k‖ → False := by
      intro k a b hab ha1 hb_gt
      let d : ℕ := (b - a).toNat
      have hmul : q ^ b * z k = q ^ d * (q ^ a * z k) := by
        rw [show b = a + (d : ℤ) by dsimp only [d]; omega, zpow_add₀ hq0, zpow_natCast]; ring
      have hqd_le : ‖q‖ ^ d ≤ ‖q‖ := by
        simpa using pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by dsimp only [d]; omega : 1 ≤ d)
      have hnorm_le : ‖q ^ b * z k‖ ≤ ‖q‖ := by
        rw [hmul, norm_mul, norm_pow]
        exact (mul_le_mul hqd_le ha1 (norm_nonneg _) (norm_nonneg q)).trans (by simp)
      linarith
    intro k m₁ m₂ hm₁_gt hm₁_le hm₂_gt hm₂_le
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact False.elim (hlt_false k hlt hm₁_le hm₂_gt)
    · rfl
    · exact False.elim (hlt_false k hgt hm₂_le hm₁_gt)
  let step : ℝ := (1 - ‖q‖) / ((N : ℝ) + 2)
  have hstep_pos : 0 < step := div_pos (sub_pos.mpr hq1) (by positivity)
  let u : Fin (N + 1) → ℝ := fun i ↦ ‖q‖ + ((i.val : ℝ) + 1) * step
  let w : Fin (N + 1) → ℂ := fun i ↦ (u i : ℂ)
  have hu_gt : ∀ i : Fin (N + 1), ‖q‖ < u i := fun i ↦ by
    dsimp only [u]; linarith [mul_pos (by positivity : (0 : ℝ) < (i.val : ℝ) + 1) hstep_pos]
  have hu_le : ∀ i : Fin (N + 1), u i ≤ 1 := fun i ↦ by
    dsimp only [u, step]
    have hi_le : (i.val : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast i.isLt
    have hfrac : ((i.val : ℝ) + 1) * ((1 - ‖q‖) / ((N : ℝ) + 2)) ≤ 1 - ‖q‖ := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 2)]
      nlinarith [sub_pos.mpr hq1]
    linarith
  have hw_norm : ∀ i : Fin (N + 1), ‖w i‖ = u i := fun i ↦ by
    simp [w, Complex.norm_real, abs_of_pos (lt_of_le_of_lt (norm_nonneg q) (hu_gt i))]
  have hw_ne : ∀ i : Fin (N + 1), w i ≠ 0 := fun i ↦
    norm_ne_zero_iff.mp (by rw [hw_norm i]; exact (lt_of_le_of_lt (norm_nonneg q) (hu_gt i)).ne')
  have hw_inj : Function.Injective w := fun i₁ i₂ heq ↦ by
    have hreal : u i₁ = u i₂ := Complex.ofReal_inj.mp heq
    have hmul : ((i₁.val : ℝ) + 1) * step = ((i₂.val : ℝ) + 1) * step := by
      dsimp only [u] at hreal; linarith
    exact Fin.ext (Nat.cast_injective (R := ℝ)
      (by linarith [mul_right_cancel₀ hstep_pos.ne' hmul]))
  by_contra h_all
  push Not at h_all
  have hex_orbit : ∀ i : Fin (N + 1), ∃ k : Fin N, ∃ m : ℤ, w i = q ^ m * z k := fun i ↦ by
    have h0 := h_all (w i) (hw_ne i)
    rw [hΘ_prod (w i) (hw_ne i)] at h0
    obtain ⟨k, _, hk0⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hΘ0)
    obtain ⟨m, hm⟩ := (TauCeti.qTheta_eq_zero_iff hq1 (div_ne_zero (hw_ne i) (hz_ne k))).mp hk0
    exact ⟨k, m, (div_eq_iff (hz_ne k)).mp hm⟩
  classical
  let k_of : Fin (N + 1) → Fin N := fun i ↦ (hex_orbit i).choose
  obtain ⟨i₁, i₂, hi_ne, hk_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt k_of (by simp)
  obtain ⟨m₁, hm₁⟩ := (hex_orbit i₁).choose_spec
  obtain ⟨m₂, hm₂⟩ := (hex_orbit i₂).choose_spec
  change w i₁ = q ^ m₁ * z (k_of i₁) at hm₁
  change w i₂ = q ^ m₂ * z (k_of i₂) at hm₂
  rw [hk_eq] at hm₁
  have hm_eq : m₁ = m₂ := huniq_m (k_of i₂)
    (by rw [← hm₁, hw_norm i₁]; exact hu_gt i₁) (by rw [← hm₁, hw_norm i₁]; exact hu_le i₁)
    (by rw [← hm₂, hw_norm i₂]; exact hu_gt i₂) (by rw [← hm₂, hw_norm i₂]; exact hu_le i₂)
  exact hi_ne (hw_inj (by rw [hm₁, hm₂, hm_eq]))

private lemma differentiable_polynomial_eval (p : Polynomial ℂ) :
    Differentiable ℂ (fun y : ℂ ↦ p.eval y) := by
  have heq : (fun y : ℂ ↦ p.eval y) =
      fun y ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * y ^ i := by
    ext y; rw [p.eval_eq_sum_range]
  rw [heq]
  exact fun y ↦ DifferentiableAt.fun_sum fun i _ ↦
    (differentiableAt_const (p.coeff i)).mul (differentiableAt_id.pow i)

private lemma analyticAt_spectralNumerator {t : Polynomial ℂ} {q ξ ω κ' : ℂ} {N S : ℕ}
    (hq1 : ‖q‖ < 1)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    {x : ℂ} (hx : x ≠ 0) :
    AnalyticAt ℂ
      (spectralNumerator (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ ω κ' N S) x := by
  have hH : AnalyticAt ℂ (auxH t N S q ξ ω) x :=
    (differentiable_auxH t N S hq1 hres).analyticAt x
  have hH' : AnalyticAt ℂ (auxHPrime t N S q ξ ω) x :=
    (differentiableOn_auxHPrime t N S hq1 hres').analyticAt (isOpen_compl_singleton.mem_nhds hx)
  have hP1 : AnalyticAt ℂ (fun y ↦ (TauCeti.qPochhammerInf (ξ * y) q) ^ N) x :=
    (((TauCeti.differentiable_qPochhammerInf_left hq1).analyticAt (ξ * x)).comp
      (analyticAt_const.mul analyticAt_id)).pow N
  have hP2 : AnalyticAt ℂ (fun y ↦ (TauCeti.qPochhammerInf (ξ / y) q) ^ N) x :=
    (((TauCeti.differentiable_qPochhammerInf_left hq1).analyticAt (ξ / x)).comp
      (analyticAt_const.div analyticAt_id hx)).pow N
  exact analyticAt_const.mul ((hH'.mul hP1).add
    ((((analyticAt_const.mul (analyticAt_id.pow S)).mul
      (analyticAt_id.neg.pow N)).mul hH).mul hP2))

private lemma analyticAt_wronskianTheta {t : Polynomial ℂ} {q ξ ω : ℂ} {N S : ℕ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    {x : ℂ} (hx : x ≠ 0) :
    AnalyticAt ℂ
      (wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S) x :=
  (differentiableOn_wronskianTheta t N S hq0 hq1 hres hres').analyticAt
    (isOpen_compl_singleton.mem_nhds hx)

/-- If $\Theta(x)$ admits a $\theta$-product factorization with pairwise disjoint $q$-orbits and
`spectralNumerator` vanishes along every $q$-orbit $\{q^m z_k\}_{m \in \mathbb{Z}}$, then
`spectralCandidate` extends to a holomorphic function on $\mathbb{C} \setminus \{0\}$ satisfying
Baxter's $TQ$-equation everywhere on $\mathbb{C} \setminus \{0\}$. -/
theorem exists_differentiableOn_compl_zero_baxterTQ_of_orbits {t : Polynomial ℂ}
    {q ξ ω κ' Θ_0 : ℂ} {N S : ℕ}
    (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hω : ω ≠ 0) (ht : IsTransferMatrix N S q ξ ω t)
    (hres : ∀ n : ℕ, 1 ≤ n → ω * q ^ (S + n) * ξ ^ N ≠ 1)
    (hres' : ∀ n : ℕ, 1 ≤ n → ω⁻¹ * q ^ (S + n) * ξ ^ N ≠ 1)
    (hΘ0 : Θ_0 ≠ 0) {z : Fin N → ℂ} (hz_ne : ∀ k : Fin N, z k ≠ 0)
    (hz_disj : ∀ j k : Fin N, j ≠ k → ∀ m : ℤ, z j ≠ q ^ m * z k)
    (hΘ_prod : ∀ x : ℂ, x ≠ 0 →
      wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x =
        Θ_0 * ∏ k : Fin N, TauCeti.qTheta q (x / z k))
    (hG_orbits : ∀ k : Fin N, ∀ m : ℤ,
      spectralNumerator (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ ω κ' N S
        (q ^ m * z k) = 0) :
    ∃ Q_fun : ℂ → ℂ, DifferentiableOn ℂ Q_fun {0}ᶜ ∧
      (∀ x : ℂ, x ≠ 0 →
        wronskianTheta (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ N S x ≠ 0 →
        Q_fun x =
          spectralCandidate (auxH t N S q ξ ω) (auxHPrime t N S q ξ ω) q ξ ω κ' N S x) ∧
      ∀ x : ℂ, x ≠ 0 →
        t.eval x * Q_fun x =
          (1 - ξ * x) ^ N * Q_fun (q * x) + ω * q ^ S * (ξ - x) ^ N * Q_fun (x / q) := by
  set H := auxH t N S q ξ ω
  set H' := auxHPrime t N S q ξ ω
  set Θ := wronskianTheta H H' q ξ N S
  set G := spectralNumerator H H' q ξ ω κ' N S
  let Q_fun : ℂ → ℂ := fun x ↦ if Θ x = 0 then deriv G x / deriv Θ x else G x / Θ x
  have hQ_diff : DifferentiableOn ℂ Q_fun {0}ᶜ := by
    intro a ha
    have ha0 : a ≠ 0 := ha
    have hG_an : AnalyticAt ℂ G a := analyticAt_spectralNumerator hq1 hres hres' ha0
    have hΘ_an : AnalyticAt ℂ Θ a := analyticAt_wronskianTheta hq0 hq1 hres hres' ha0
    by_cases hΘa : Θ a = 0
    · have hprod_zero : (∏ k : Fin N, TauCeti.qTheta q (a / z k)) = 0 := by
        rw [hΘ_prod a ha0] at hΘa
        exact (mul_eq_zero.mp hΘa).resolve_left hΘ0
      obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hprod_zero
      obtain ⟨m, hm⟩ := (TauCeti.qTheta_eq_zero_iff hq1 (div_ne_zero ha0 (hz_ne j))).mp hj0
      have ha_eq : a = q ^ m * z j := (div_eq_iff (hz_ne j)).mp hm
      obtain ⟨b, hb_ne, hdB⟩ :=
        exists_hasDerivAt_wronskianTheta_ne_zero hq0 hq1 hΘ0 hz_ne hz_disj hΘ_prod j m ha_eq
      have hGa : G a = 0 := ha_eq ▸ hG_orbits j m
      have hdA : HasDerivAt G ((deriv G a / b) * b) a := by
        rw [div_mul_cancel₀ _ hb_ne]
        exact hG_an.differentiableAt.hasDerivAt
      have hQa : Q_fun a = deriv G a / b := by
        dsimp only [Q_fun]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hΘa h, hdB.deriv]
      have hB_ev : ∀ᶠ x in nhdsWithin a {a}ᶜ, Θ x ≠ 0 := by
        have hdslope_ne : dslope Θ a a ≠ 0 := by rwa [dslope_same, hdB.deriv]
        have hcont := (hΘ_an.dslope a).differentiableAt.continuousAt
        have hev : ∀ᶠ x in nhdsWithin a {a}ᶜ, dslope Θ a x ≠ 0 :=
          (hcont.eventually_ne hdslope_ne).filter_mono nhdsWithin_le_nhds
        filter_upwards [hev, self_mem_nhdsWithin] with x hx_sl hx_ne hΘx
        have h1 : dslope Θ a x = (Θ x - Θ a) / (x - a) :=
          (dslope_of_ne Θ hx_ne).trans (slope_def_field Θ a x)
        rw [hΘx, hΘa, sub_self, zero_div] at h1
        exact hx_sl h1
      have hQ_ev : ∀ᶠ x in nhdsWithin a {a}ᶜ, Q_fun x = G x / Θ x := by
        filter_upwards [hB_ev] with x hx
        dsimp only [Q_fun]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
      exact (TauCeti.differentiableAt_of_eventuallyEq_div hG_an hΘ_an hGa hΘa hdA hdB hb_ne hQa
        hQ_ev).differentiableWithinAt
    · have h_ev : ∀ᶠ x in nhds a, Q_fun x = G x / Θ x := by
        filter_upwards [hΘ_an.continuousAt.eventually_ne hΘa] with x hx
        dsimp only [Q_fun]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
      exact ((hG_an.differentiableAt.div hΘ_an.differentiableAt hΘa).congr_of_eventuallyEq
        h_ev).differentiableWithinAt
  obtain ⟨x₀, hx₀, hΘx₀⟩ := exists_wronskianTheta_ne_zero hq0 hq1 hΘ0 hz_ne hΘ_prod
  have hQ_eq : ∀ x : ℂ, x ≠ 0 →
      t.eval x * Q_fun x =
        (1 - ξ * x) ^ N * Q_fun (q * x) + ω * q ^ S * (ξ - x) ^ N * Q_fun (x / q) := by
    let lhs : ℂ → ℂ := fun x ↦ t.eval x * Q_fun x
    let rhs : ℂ → ℂ := fun x ↦
      (1 - ξ * x) ^ N * Q_fun (q * x) + ω * q ^ S * (ξ - x) ^ N * Q_fun (x / q)
    have hlhs_an : AnalyticOnNhd ℂ lhs {0}ᶜ := fun x hx ↦
      ((differentiable_polynomial_eval t).analyticAt x).mul
        (hQ_diff.analyticAt (isOpen_compl_singleton.mem_nhds hx))
    have hrhs_an : AnalyticOnNhd ℂ rhs {0}ᶜ := by
      intro x hx
      have hqx : q * x ∈ ({0}ᶜ : Set ℂ) := mul_ne_zero hq0 hx
      have hqinvx : q⁻¹ * x ∈ ({0}ᶜ : Set ℂ) := mul_ne_zero (inv_ne_zero hq0) hx
      have h1 : AnalyticAt ℂ (fun y ↦ Q_fun (q * y)) x :=
        (hQ_diff.analyticAt (isOpen_compl_singleton.mem_nhds hqx)).comp
          (analyticAt_const.mul analyticAt_id)
      have h2 : AnalyticAt ℂ (fun y ↦ Q_fun (y / q)) x := by
        have heq_div : (fun y ↦ Q_fun (y / q)) = fun y ↦ Q_fun (q⁻¹ * y) := by
          ext y; rw [div_eq_inv_mul]
        rw [heq_div]
        exact (hQ_diff.analyticAt (isOpen_compl_singleton.mem_nhds hqinvx)).comp
          (analyticAt_const.mul analyticAt_id)
      exact (((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).pow N).mul h1).add
        ((((analyticAt_const.mul analyticAt_const).mul
          ((analyticAt_const.sub analyticAt_id).pow N)).mul h2))
    have hpreconn : IsPreconnected ({0}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank
        (by simp [Complex.rank_real_complex]) (0 : ℂ)).isPreconnected
    have h_ev_eq : lhs =ᶠ[nhds x₀] rhs := by
      have hΘ_an₀ : AnalyticAt ℂ Θ x₀ := analyticAt_wronskianTheta (t := t) hq0 hq1 hres hres' hx₀
      filter_upwards [isOpen_compl_singleton.mem_nhds hx₀,
        hΘ_an₀.continuousAt.eventually_ne hΘx₀] with y hy hΘy
      have hyq : y / q ≠ 0 := div_ne_zero hy hq0
      have hΘqy : Θ (q * y) ≠ 0 := by
        have hs : Θ y = ω * (-y) ^ N * Θ (q * y) :=
          wronskianTheta_qShift hq0 hq1 hω ht hres hres' hy
        exact fun h0 ↦ hΘy (by rw [h0, mul_zero] at hs; exact hs)
      have hΘyq : Θ (y / q) ≠ 0 := by
        have hs : Θ (y / q) = ω * (-(y / q)) ^ N * Θ (q * (y / q)) :=
          wronskianTheta_qShift hq0 hq1 hω ht hres hres' hyq
        rw [mul_div_cancel₀ y hq0] at hs
        rw [hs]
        exact mul_ne_zero (mul_ne_zero hω (pow_ne_zero N (neg_ne_zero.mpr hyq))) hΘy
      have hQy : Q_fun y = spectralCandidate H H' q ξ ω κ' N S y :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hΘy
      have hQqy : Q_fun (q * y) = spectralCandidate H H' q ξ ω κ' N S (q * y) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hΘqy
      have hQyq : Q_fun (y / q) = spectralCandidate H H' q ξ ω κ' N S (y / q) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hΘyq
      dsimp only [lhs, rhs]
      rw [hQy, hQqy, hQyq]
      exact baxterTQ_spectralCandidate hq0 hq1 hω ht hres hres' hy hΘy
    intro x hx
    exact hlhs_an.eqOn_of_preconnected_of_eventuallyEq hrhs_an hpreconn hx₀ h_ev_eq hx
  refine ⟨Q_fun, hQ_diff, fun x _ hΘx ↦ ?_, hQ_eq⟩
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hΘx

end Papers.arxiv_2303_17729
