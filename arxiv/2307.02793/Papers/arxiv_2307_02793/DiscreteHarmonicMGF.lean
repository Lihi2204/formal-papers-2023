module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioia Carinci, Chiara Franceschini, Davide
   Gabrielli, Cristian Giardinà, Dimitrios Tsagkarogiannis, "Solvable stationary non equilibrium
   states", arXiv:2307.02793 (v2), https://arxiv.org/abs/2307.02793. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02793.DiscreteHarmonic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Discrete Harmonic Model (`s = 1/2`): Generating Functions and Antiderivative Telescoping

This module formalizes the one-dimensional series identities (`\eqref{id2}`), geometric moment
generating function $\mathcal{F}_m(\lambda)$ (`\eqref{gen_fcn}`), antiderivative
$F_m(\lambda)$ (`\eqref{formulachiave}`), and logarithmic telescoping identity (`\eqref{semplice}`)
from Section 3 of Gioia Carinci, Chiara Franceschini, Davide Gabrielli, Cristian
Giardinà, and Dimitrios Tsagkarogiannis, *Solvable stationary non equilibrium states*
(`arXiv:2307.02793v2`).

## Main declarations

- `Papers.arxiv_2307_02793.hasSum_geometric_pow_of_abs_lt_one`,
  `Papers.arxiv_2307_02793.hasSum_pow_succ_div_log_of_abs_lt_one`, and
  `Papers.arxiv_2307_02793.hasSum_pow_mul_harmonic_of_abs_lt_one`: elementary series identities
  (`\eqref{id2}`).
- `Papers.arxiv_2307_02793.geometricMGF`, `Papers.arxiv_2307_02793.prodGeometricMGF`, and
  `Papers.arxiv_2307_02793.tsum_geometricMeanWeight_mul_pow`: moment generating functions
  $\mathcal{F}_m(\lambda)$ and $\mathcal{F}_{\underline m}(\underline \lambda)$ (`\eqref{gen_fcn}`).
- `Papers.arxiv_2307_02793.geometricMGFAntideriv`,
  `Papers.arxiv_2307_02793.hasDerivAt_geometricMGFAntideriv`,
  `Papers.arxiv_2307_02793.intervalIntegral_geometricMGF`,
  `Papers.arxiv_2307_02793.intervalIntegral_geometricMGFAntideriv_telescoping`, and
  `Papers.arxiv_2307_02793.intervalIntegral_log_geometricMGF_telescoping`: antiderivative
  $F_m(\lambda)$ (`\eqref{formulachiave}`) and one-dimensional telescoping (`\eqref{semplice}`,
  `\eqref{semplice22}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_02793

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

/-!
## Section 1: Elementary Series Identities (`\eqref{id2}`) and Geometric MGF (`\eqref{gen_fcn}`)
-/

/-- Geometric series identity $\sum_{k=0}^\infty x^k = (1 - x)^{-1}$ for $|x| < 1$. -/
theorem hasSum_geometric_pow_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ x ^ k) (1 - x)⁻¹ :=
  hasSum_geometric_of_abs_lt_one hx

/-- Logarithmic power series $\sum_{k=1}^\infty x^k / k = \log(1 - x)^{-1}$ for $|x| < 1$. -/
theorem hasSum_pow_succ_div_log_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (Real.log (1 - x)⁻¹) := by
  rw [Real.log_inv]
  exact (Real.hasSum_pow_div_log_of_abs_lt_one hx).congr_fun fun k ↦ by push_cast; rfl

private lemma hasSum_antidiagonal_of_summable_norm {f g : ℕ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b)
    (hf_norm : Summable fun i ↦ ‖f i‖) (hg_norm : Summable fun j ↦ ‖g j‖) :
    HasSum (fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2) (a * b) := by
  have hs := summable_sum_mul_antidiagonal_of_summable_mul
    (summable_mul_of_summable_norm hf_norm hg_norm)
  have ht := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm
  rw [hf.tsum_eq, hg.tsum_eq] at ht
  rw [ht]
  exact hs.hasSum

/-- Harmonic-number power series $\sum_{k=0}^\infty x^k \sum_{j=1}^k \frac{1}{j} =
(1 - x)^{-1} \log(1 - x)^{-1}$ for $|x| < 1$. -/
theorem hasSum_pow_mul_harmonic_of_abs_lt_one {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ x ^ k * ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (j : ℝ))
      ((1 - x)⁻¹ * Real.log (1 - x)⁻¹) := by
  have hx_abs : |(|x|)| < 1 := by simpa using hx
  have ha : HasSum (fun n : ℕ ↦ x ^ n) (1 - x)⁻¹ :=
    hasSum_geometric_pow_of_abs_lt_one hx
  have hb : HasSum (fun m : ℕ ↦ x ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (Real.log (1 - x)⁻¹) :=
    hasSum_pow_succ_div_log_of_abs_lt_one hx
  have ha_norm : Summable fun n : ℕ ↦ ‖x ^ n‖ := by
    simpa [Real.norm_eq_abs, abs_pow] using (hasSum_geometric_pow_of_abs_lt_one hx_abs).summable
  have hb_norm : Summable fun m : ℕ ↦ ‖x ^ (m + 1) / ((m + 1 : ℕ) : ℝ)‖ := by
    refine (summable_pow_succ_div_of_abs_lt_one hx_abs).congr fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  have hprod := hasSum_antidiagonal_of_summable_norm hb ha hb_norm ha_norm
  have hanti :
      (fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n,
        (x ^ (p.1 + 1) / ((p.1 + 1 : ℕ) : ℝ)) * x ^ p.2) =
      fun n : ℕ ↦ x ^ (n + 1) * ∑ r ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / (r : ℝ) := by
    ext n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hbij :
        (∑ j ∈ Finset.range (n + 1), (x ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) * x ^ (n - j)) =
        ∑ r ∈ Finset.Icc 1 (n + 1), x ^ (n + 1) * ((1 : ℝ) / (r : ℝ)) := by
      refine Finset.sum_bij' (fun j _ ↦ j + 1) (fun r _ ↦ r - 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_Icc.mpr ⟨Nat.succ_pos j, Nat.succ_le_of_lt (Finset.mem_range.mp hj)⟩
      · intro r hr
        have hrb := Finset.mem_Icc.mp hr
        exact Finset.mem_range.mpr (by omega)
      · intro j _; omega
      · intro r hr
        have hrb := Finset.mem_Icc.mp hr
        omega
      · intro j hj
        have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have hpow : x ^ (j + 1) * x ^ (n - j) = x ^ (n + 1) := by
          rw [← pow_add, show j + 1 + (n - j) = n + 1 by omega]
        calc
          (x ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) * x ^ (n - j)
              = (x ^ (j + 1) * x ^ (n - j)) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) := by ring
          _ = x ^ (n + 1) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) := by rw [hpow]
    rw [hbij, ← Finset.mul_sum]
  rw [hanti] at hprod
  refine (hasSum_nat_add_iff' 1).mp ?_
  have hzero :
      (∑ i ∈ Finset.range 1, x ^ i * ∑ j ∈ Finset.Icc 1 i, (1 : ℝ) / (j : ℝ)) = 0 := by
    simp
  rw [hzero, sub_zero, mul_comm]
  exact hprod

/-- Moment generating function $\mathcal{F}_m(\lambda) = [1 + (1 - \lambda) m]^{-1}$ of the
geometric distribution of mean $m$. -/
def geometricMGF (m lam : ℝ) : ℝ :=
  (1 + (1 - lam) * m)⁻¹

/-- Definitional characterization of `geometricMGF`. -/
theorem geometricMGF_def (m lam : ℝ) :
    geometricMGF m lam = (1 + (1 - lam) * m)⁻¹ := by
  rw [geometricMGF]

@[simp]
theorem geometricMGF_apply (m lam : ℝ) :
    geometricMGF m lam = (1 + (1 - lam) * m)⁻¹ := by
  rw [geometricMGF_def]

/-- Product moment generating function $\mathcal{F}_{\underline m}(\underline \lambda) =
\prod_{x=1}^N \mathcal{F}_{m_x}(\lambda_x)$. -/
def prodGeometricMGF {N : ℕ} (m lam : Fin N → ℝ) : ℝ :=
  ∏ x : Fin N, geometricMGF (m x) (lam x)

/-- Definitional characterization of `prodGeometricMGF`. -/
theorem prodGeometricMGF_def {N : ℕ} (m lam : Fin N → ℝ) :
    prodGeometricMGF m lam = ∏ x : Fin N, geometricMGF (m x) (lam x) := by
  rw [prodGeometricMGF]

@[simp]
theorem prodGeometricMGF_apply {N : ℕ} (m lam : Fin N → ℝ) :
    prodGeometricMGF m lam = ∏ x : Fin N, geometricMGF (m x) (lam x) := by
  rw [prodGeometricMGF_def]

private lemma pos_of_lt_one_add_div {m lam : ℝ} (hm : 0 ≤ m) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < (1 + m) / m) : 0 < m := by
  have hdiv : 0 < (1 + m) / m := lt_of_le_of_lt hlam0 hlam1
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · simp at hdiv
  · exact hm_pos

/-- Positivity of the denominator `1 + (1 - lam) * m` within the MGF convergence range. -/
lemma one_add_one_sub_mul_pos {m lam : ℝ} (hm : 0 ≤ m) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < (1 + m) / m) : 0 < 1 + (1 - lam) * m := by
  have hm_pos := pos_of_lt_one_add_div hm hlam0 hlam1
  have hlt : lam * m < 1 + m := (lt_div_iff₀ hm_pos).mp hlam1
  linarith

/-- Positivity of `geometricMGF m lam` for `0 ≤ m` and `0 ≤ lam < (1 + m) / m`. -/
lemma geometricMGF_pos {m lam : ℝ} (hm : 0 ≤ m) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < (1 + m) / m) : 0 < geometricMGF m lam := by
  rw [geometricMGF_def]
  exact inv_pos.mpr (one_add_one_sub_mul_pos hm hlam0 hlam1)

private lemma mul_div_one_add_lt_one {m lam : ℝ} (hm : 0 ≤ m) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < (1 + m) / m) : m * lam / (1 + m) < 1 := by
  have hm_pos := pos_of_lt_one_add_div hm hlam0 hlam1
  have h1m : 0 < 1 + m := by linarith
  have hlt : lam * m < 1 + m := (lt_div_iff₀ hm_pos).mp hlam1
  rw [div_lt_one h1m]
  linarith

/-- Inverse relation `reservoirDensity (m / (1 + m)) = m` for `0 ≤ m`. -/
lemma reservoirDensity_div_one_add_self {m : ℝ} (hm : 0 ≤ m) :
    reservoirDensity (m / (1 + m)) = m := by
  have h1m : 1 + m ≠ 0 := by linarith
  rw [reservoirDensity_apply]
  field_simp [h1m]
  ring

/-- Ratio identity `(1 + reservoirDensity β) / reservoirDensity β = β⁻¹` for `0 < β < 1`. -/
lemma one_add_div_reservoirDensity {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (1 + reservoirDensity β) / reservoirDensity β = β⁻¹ := by
  have h1β : 1 - β ≠ 0 := (sub_pos.mpr hβ1).ne'
  rw [reservoirDensity_apply]
  field_simp [h1β, hβ0.ne']
  ring

/-- Factorization relating `(1 - β * lam)⁻¹` and its logarithm to `geometricMGF` at the
reservoir density `reservoirDensity β`. -/
lemma one_add_mul_geometricMGF_reservoirDensity {β lam : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < (1 + reservoirDensity β) / reservoirDensity β) :
    0 < 1 - β * lam ∧
      (1 + reservoirDensity β) * geometricMGF (reservoirDensity β) lam = (1 - β * lam)⁻¹ ∧
      Real.log (1 - β * lam)⁻¹ =
        Real.log (1 + reservoirDensity β) + Real.log (geometricMGF (reservoirDensity β) lam) := by
  have hρ_pos : 0 < reservoirDensity β := reservoirDensity_pos hβ0 hβ1
  have h1β : 1 - β ≠ 0 := (sub_pos.mpr hβ1).ne'
  have hlt_inv : lam < β⁻¹ := by
    rwa [one_add_div_reservoirDensity hβ0 hβ1] at hlam1
  have hβlam : β * lam < 1 := by
    have := (mul_lt_mul_iff_of_pos_left hβ0).mpr hlt_inv
    rwa [mul_inv_cancel₀ hβ0.ne'] at this
  have hpos1 : 0 < 1 - β * lam := sub_pos.mpr hβlam
  have hpos2 : 0 < 1 + (1 - lam) * reservoirDensity β :=
    one_add_one_sub_mul_pos hρ_pos.le hlam0 hlam1
  have h1ρ : 0 < 1 + reservoirDensity β := by linarith
  have heq :
      (1 + reservoirDensity β) * geometricMGF (reservoirDensity β) lam = (1 - β * lam)⁻¹ := by
    rw [geometricMGF_def, mul_inv_eq_iff_eq_mul₀ hpos2.ne', eq_comm,
      mul_comm (1 - β * lam)⁻¹, mul_inv_eq_iff_eq_mul₀ hpos1.ne', reservoirDensity_apply]
    field_simp [h1β]
    ring
  refine ⟨hpos1, heq, ?_⟩
  rw [← heq, Real.log_mul h1ρ.ne' (geometricMGF_pos hρ_pos.le hlam0 hlam1).ne']

/-- Factorization relating `(1 - (m / (1 + m)) * lam)⁻¹` and its logarithm to
`geometricMGF m lam`. -/
lemma one_add_mul_geometricMGF_eq {m lam : ℝ} (hm : 0 ≤ m) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < (1 + m) / m) :
    (1 + m) * geometricMGF m lam = (1 - (m / (1 + m)) * lam)⁻¹ ∧
      Real.log (1 - (m / (1 + m)) * lam)⁻¹ =
        Real.log (1 + m) + Real.log (geometricMGF m lam) := by
  have hm_pos := pos_of_lt_one_add_div hm hlam0 hlam1
  have h1m : 0 < 1 + m := by linarith
  have hq0 : 0 < m / (1 + m) := div_pos hm_pos h1m
  have hq1 : m / (1 + m) < 1 := by
    rw [div_lt_one h1m]; linarith
  have hρ : reservoirDensity (m / (1 + m)) = m := reservoirDensity_div_one_add_self hm
  have h := one_add_mul_geometricMGF_reservoirDensity hq0 hq1 hlam0 (by rwa [hρ])
  rw [hρ] at h
  exact ⟨h.2.1, h.2.2⟩

/-- Moment generating function identity $\sum_{k=0}^\infty \mathcal{G}_m(k) \lambda^k =
\mathcal{F}_m(\lambda)$ for $0 \le m$ and $0 \le \lambda < (1 + m) / m$. -/
theorem hasSum_geometricMeanWeight_mul_pow {m lam : ℝ} (hm : 0 ≤ m) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < (1 + m) / m) :
    HasSum (fun k : ℕ ↦ geometricMeanWeight m k * lam ^ k) (geometricMGF m lam) := by
  have h1m : 0 < 1 + m := by linarith
  have hx0 : 0 ≤ m * lam / (1 + m) := by positivity
  have hx1 : m * lam / (1 + m) < 1 := mul_div_one_add_lt_one hm hlam0 hlam1
  have hx_abs : |m * lam / (1 + m)| < 1 := by
    rwa [abs_of_nonneg hx0]
  have hs := (hasSum_geometric_pow_of_abs_lt_one hx_abs).mul_left (1 / (1 + m))
  have hterm :
      (fun k : ℕ ↦ (1 / (1 + m)) * (m * lam / (1 + m)) ^ k) =
      fun k : ℕ ↦ geometricMeanWeight m k * lam ^ k := by
    ext k
    rw [geometricMeanWeight_apply, div_pow, mul_pow]
    ring
  rw [hterm] at hs
  have hval : (1 / (1 + m)) * (1 - m * lam / (1 + m))⁻¹ = geometricMGF m lam := by
    have h1 := (one_add_mul_geometricMGF_eq hm hlam0 hlam1).1
    have hmul : (m / (1 + m)) * lam = m * lam / (1 + m) := by ring
    rw [hmul] at h1
    calc
      (1 / (1 + m)) * (1 - m * lam / (1 + m))⁻¹
          = (1 / (1 + m)) * ((1 + m) * geometricMGF m lam) := by rw [← h1]
      _ = geometricMGF m lam := by field_simp [h1m.ne']
  rwa [hval] at hs

/-- Summability of the generating-function series `k ↦ geometricMeanWeight m k * lam ^ k`. -/
theorem summable_geometricMeanWeight_mul_pow {m lam : ℝ} (hm : 0 ≤ m) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < (1 + m) / m) :
    Summable fun k : ℕ ↦ geometricMeanWeight m k * lam ^ k :=
  (hasSum_geometricMeanWeight_mul_pow hm hlam0 hlam1).summable

/-- Closed-form sum `∑' k, geometricMeanWeight m k * lam ^ k = geometricMGF m lam`. -/
theorem tsum_geometricMeanWeight_mul_pow {m lam : ℝ} (hm : 0 ≤ m) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < (1 + m) / m) :
    ∑' k : ℕ, geometricMeanWeight m k * lam ^ k = geometricMGF m lam :=
  (hasSum_geometricMeanWeight_mul_pow hm hlam0 hlam1).tsum_eq

/-!
## Section 2: Antiderivative `geometricMGFAntideriv` (`\eqref{formulachiave}`) and Telescoping
-/

/-- Antiderivative $F_m(\lambda) = \int_0^m dm'\, \mathcal{F}_{m'}(\lambda) =
(\lambda - 1)^{-1} \log \mathcal{F}_m(\lambda)$, defined smoothly at $\lambda = 1$ by
$F_m(1) = m$. -/
def geometricMGFAntideriv (m lam : ℝ) : ℝ :=
  if lam = 1 then m else (lam - 1)⁻¹ * Real.log (geometricMGF m lam)

/-- Definitional characterization of `geometricMGFAntideriv`. -/
theorem geometricMGFAntideriv_def (m lam : ℝ) :
    geometricMGFAntideriv m lam =
      if lam = 1 then m else (lam - 1)⁻¹ * Real.log (geometricMGF m lam) := by
  rw [geometricMGFAntideriv]

@[simp]
theorem geometricMGFAntideriv_zero (lam : ℝ) :
    geometricMGFAntideriv 0 lam = 0 := by
  rw [geometricMGFAntideriv_def]
  split_ifs <;> simp

@[simp]
theorem geometricMGFAntideriv_one (m : ℝ) :
    geometricMGFAntideriv m 1 = m := by
  rw [geometricMGFAntideriv_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Expression of `geometricMGFAntideriv m lam` away from `lam = 1`. -/
theorem geometricMGFAntideriv_of_ne_one {m lam : ℝ} (hlam : lam ≠ 1) :
    geometricMGFAntideriv m lam = (lam - 1)⁻¹ * Real.log (geometricMGF m lam) := by
  rw [geometricMGFAntideriv_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlam]

/-- Derivative $\partial_m F_m(\lambda) = \mathcal{F}_m(\lambda)$ on
$\{m : 1 + (1 - \lambda)m > 0\}$. -/
theorem hasDerivAt_geometricMGFAntideriv {m lam : ℝ} (hpos : 0 < 1 + (1 - lam) * m) :
    HasDerivAt (fun u : ℝ ↦ geometricMGFAntideriv u lam) (geometricMGF m lam) m := by
  by_cases hlam : lam = 1
  · subst hlam
    simpa [geometricMGFAntideriv_one] using hasDerivAt_id' m
  · have hfn : (fun u : ℝ ↦ geometricMGFAntideriv u lam) =
        fun u : ℝ ↦ (lam - 1)⁻¹ * Real.log (geometricMGF u lam) := by
      ext u; exact geometricMGFAntideriv_of_ne_one hlam
    rw [hfn]
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 + (1 - lam) * u) (1 - lam) m := by
      simpa using ((hasDerivAt_id' m).const_mul (1 - lam)).const_add 1
    have hinv : HasDerivAt (fun u : ℝ ↦ (1 + (1 - lam) * u)⁻¹)
        (-(1 - lam) / (1 + (1 - lam) * m) ^ 2) m :=
      hlin.inv hpos.ne'
    have hmgf_ne : geometricMGF m lam ≠ 0 := by
      rw [geometricMGF_def]; exact inv_ne_zero hpos.ne'
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (geometricMGF u lam))
        ((-(1 - lam) / (1 + (1 - lam) * m) ^ 2) / geometricMGF m lam) m :=
      hinv.log hmgf_ne
    refine (hlog.const_mul (lam - 1)⁻¹).congr_deriv ?_
    have hlam_sub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
    rw [geometricMGF_def]
    field_simp [hlam_sub, hpos.ne']
    ring

/-- Interval integral $\int_a^b \mathcal{F}_u(\lambda)\,du = F_b(\lambda) - F_a(\lambda)$. -/
theorem intervalIntegral_geometricMGF {a b lam : ℝ}
    (hpos : ∀ u ∈ Set.uIcc a b, 0 < 1 + (1 - lam) * u) :
    ∫ u in a..b, geometricMGF u lam =
      geometricMGFAntideriv b lam - geometricMGFAntideriv a lam := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ geometricMGF u lam) volume a b := by
    refine ContinuousOn.intervalIntegrable fun u hu ↦ ?_
    simp_rw [geometricMGF_def]
    exact (continuous_const.add ((continuous_const.sub continuous_const).mul
      continuous_id)).continuousAt.continuousWithinAt.inv₀ (hpos u hu).ne'
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ hasDerivAt_geometricMGFAntideriv (hpos u hu)) hint

/-- Antiderivative telescoping identity:
$(\lambda - 1) \int_a^b [F_a(\lambda) - 2 F_u(\lambda) + F_b(\lambda)] F'_u(\lambda)\,du = 0$. -/
theorem intervalIntegral_geometricMGFAntideriv_telescoping {a b lam : ℝ}
    (hpos : ∀ u ∈ Set.uIcc a b, 0 < 1 + (1 - lam) * u) :
    (lam - 1) * ∫ u in a..b,
      (geometricMGFAntideriv a lam - 2 * geometricMGFAntideriv u lam +
        geometricMGFAntideriv b lam) * geometricMGF u lam = 0 := by
  let F : ℝ → ℝ := fun u ↦ geometricMGFAntideriv u lam
  let G : ℝ → ℝ := fun u ↦ (F a + F b) * F u - (F u) ^ 2
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt G ((F a - 2 * F u + F b) * geometricMGF u lam) u := by
    intro u hu
    have hF := hasDerivAt_geometricMGFAntideriv (hpos u hu)
    have hsq : HasDerivAt (fun x ↦ (F x) ^ 2) (2 * F u * geometricMGF u lam) u := by
      have hmul : HasDerivAt (fun x ↦ F x * F x) (2 * F u * geometricMGF u lam) u :=
        (hF.fun_mul hF).congr_deriv (by ring)
      simpa only [pow_two] using hmul
    refine ((hF.const_mul (F a + F b)).sub hsq).congr_deriv ?_
    ring
  have hcontF : ContinuousOn F (Set.uIcc a b) := fun u hu ↦
    (hasDerivAt_geometricMGFAntideriv (hpos u hu)).continuousAt.continuousWithinAt
  have hcontMGF : ContinuousOn (fun u ↦ geometricMGF u lam) (Set.uIcc a b) := fun u hu ↦ by
    simp_rw [geometricMGF_def]
    exact (continuous_const.add ((continuous_const.sub continuous_const).mul
      continuous_id)).continuousAt.continuousWithinAt.inv₀ (hpos u hu).ne'
  have hint : IntervalIntegrable
      (fun u ↦ (F a - 2 * F u + F b) * geometricMGF u lam) volume a b :=
    (((continuousOn_const.sub (continuousOn_const.mul hcontF)).add continuousOn_const).mul
      hcontMGF).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [G]
  ring

/-- Logarithmic generating-function telescoping identity:
$\int_a^b [\log \mathcal{F}_a(\lambda) - 2 \log \mathcal{F}_u(\lambda) +
\log \mathcal{F}_b(\lambda)] \mathcal{F}_u(\lambda)\,du = 0$. -/
theorem intervalIntegral_log_geometricMGF_telescoping {a b lam : ℝ}
    (hpos : ∀ u ∈ Set.uIcc a b, 0 < 1 + (1 - lam) * u) :
    ∫ u in a..b,
      (Real.log (geometricMGF a lam) - 2 * Real.log (geometricMGF u lam) +
        Real.log (geometricMGF b lam)) * geometricMGF u lam = 0 := by
  by_cases hlam : lam = 1
  · subst hlam
    have hz : ∀ u : ℝ,
        (Real.log (geometricMGF a 1) - 2 * Real.log (geometricMGF u 1) +
          Real.log (geometricMGF b 1)) * geometricMGF u 1 = 0 := fun u ↦ by
      simp
    simp_rw [hz]
    exact intervalIntegral.integral_zero
  · have hlam_ne : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
    have hrel : ∀ v : ℝ, Real.log (geometricMGF v lam) =
        (lam - 1) * geometricMGFAntideriv v lam := fun v ↦ by
      rw [geometricMGFAntideriv_of_ne_one hlam, mul_inv_cancel_left₀ hlam_ne]
    have hcongr : Set.EqOn
        (fun u : ℝ ↦ (Real.log (geometricMGF a lam) - 2 * Real.log (geometricMGF u lam) +
          Real.log (geometricMGF b lam)) * geometricMGF u lam)
        (fun u : ℝ ↦ (lam - 1) * ((geometricMGFAntideriv a lam - 2 * geometricMGFAntideriv u lam +
          geometricMGFAntideriv b lam) * geometricMGF u lam))
        (Set.uIcc a b) := fun u _ ↦ by
      dsimp only
      rw [hrel a, hrel u, hrel b]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    exact intervalIntegral_geometricMGFAntideriv_telescoping hpos

/-! ## Section 3: One-Dimensional Geometric Generating-Function Identities -/

/-- Generating function of `geometricMeanWeight m k` weighted by the $k$-th harmonic number. -/
lemma hasSum_geometricMeanWeight_mul_pow_mul_harmonic {m lam : ℝ}
    (hm : 0 ≤ m) (hlam0 : 0 ≤ lam) (hlam1 : lam < (1 + m) / m) :
    HasSum (fun k : ℕ ↦ (geometricMeanWeight m k * lam ^ k) *
        ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (j : ℝ))
      ((Real.log (1 + m) + Real.log (geometricMGF m lam)) * geometricMGF m lam) := by
  have h1m : 0 < 1 + m := by linarith
  have hx0 : 0 ≤ (m / (1 + m)) * lam := by positivity
  have hx1 : (m / (1 + m)) * lam < 1 := by
    have := mul_div_one_add_lt_one hm hlam0 hlam1
    rwa [show m * lam / (1 + m) = (m / (1 + m)) * lam by ring] at this
  have hx_abs : |(m / (1 + m)) * lam| < 1 := by rwa [abs_of_nonneg hx0]
  have hs := (hasSum_pow_mul_harmonic_of_abs_lt_one hx_abs).mul_left (1 / (1 + m))
  have hterm :
      (fun k : ℕ ↦ (1 / (1 + m)) * (((m / (1 + m)) * lam) ^ k *
        ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (j : ℝ))) =
      fun k : ℕ ↦ (geometricMeanWeight m k * lam ^ k) *
        ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / (j : ℝ) := by
    ext k
    rw [geometricMeanWeight_apply, mul_pow]
    ring
  rw [hterm] at hs
  obtain ⟨h1, h2⟩ := one_add_mul_geometricMGF_eq hm hlam0 hlam1
  have hval :
      (1 / (1 + m)) * ((1 - (m / (1 + m)) * lam)⁻¹ * Real.log (1 - (m / (1 + m)) * lam)⁻¹) =
      (Real.log (1 + m) + Real.log (geometricMGF m lam)) * geometricMGF m lam := by
    rw [h2, ← h1]
    field_simp [h1m.ne']
  rwa [hval] at hs

/-- Shifted harmonic weight sum $\sum_{j=0}^\infty \mathcal{G}_m(k + j + 1)/(j + 1) =
\mathcal{G}_m(k) \log(1 + m)$. -/
lemma hasSum_geometricMeanWeight_shift_div {m : ℝ} (hm : 0 ≤ m) (k : ℕ) :
    HasSum (fun j : ℕ ↦ geometricMeanWeight m (k + (j + 1)) * (1 / ((j + 1 : ℕ) : ℝ)))
      (geometricMeanWeight m k * Real.log (1 + m)) := by
  have h1m : 0 < 1 + m := by linarith
  have hq0 : 0 ≤ m / (1 + m) := by positivity
  have hq1 : m / (1 + m) < 1 := by
    rw [div_lt_one h1m]; linarith
  have hq_abs : |m / (1 + m)| < 1 := by rwa [abs_of_nonneg hq0]
  have hs := (hasSum_pow_succ_div_log_of_abs_lt_one hq_abs).mul_left (geometricMeanWeight m k)
  have hterm :
      (fun j : ℕ ↦ geometricMeanWeight m k * ((m / (1 + m)) ^ (j + 1) / ((j + 1 : ℕ) : ℝ))) =
      fun j : ℕ ↦ geometricMeanWeight m (k + (j + 1)) * (1 / ((j + 1 : ℕ) : ℝ)) := by
    ext j
    rw [geometricMeanWeight_apply, geometricMeanWeight_apply, pow_add]
    ring
  rw [hterm] at hs
  have hinv : (1 - m / (1 + m))⁻¹ = 1 + m := by
    field_simp [h1m.ne']
    ring
  rwa [hinv] at hs

/-- Generating function of the shifted geometric exit-rate series against `lam ^ k`. -/
lemma hasSum_geometricMeanWeight_mul_pow_tsum_shift {m lam : ℝ}
    (hm : 0 ≤ m) (hlam0 : 0 ≤ lam) (hlam1 : lam < (1 + m) / m) :
    HasSum (fun k : ℕ ↦ lam ^ k * ∑' j : ℕ,
        geometricMeanWeight m (k + (j + 1)) * (1 / ((j + 1 : ℕ) : ℝ)))
      (Real.log (1 + m) * geometricMGF m lam) := by
  have hcongr :
      (fun k : ℕ ↦ lam ^ k * ∑' j : ℕ,
        geometricMeanWeight m (k + (j + 1)) * (1 / ((j + 1 : ℕ) : ℝ))) =
      fun k : ℕ ↦ Real.log (1 + m) * (geometricMeanWeight m k * lam ^ k) := by
    ext k
    rw [(hasSum_geometricMeanWeight_shift_div hm k).tsum_eq]
    ring
  rw [hcongr]
  exact (hasSum_geometricMeanWeight_mul_pow hm hlam0 hlam1).mul_left (Real.log (1 + m))

/-- Generating function of the Cauchy-product boundary-injection convolution for
`geometricMeanWeight`. -/
lemma hasSum_geometricMeanWeight_sub_mul_pow_div {m β lam : ℝ}
    (hm : 0 ≤ m) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam0 : 0 ≤ lam)
    (hlam1 : lam < (1 + m) / m)
    (hlamβ : lam < (1 + reservoirDensity β) / reservoirDensity β) :
    HasSum (fun k : ℕ ↦ lam ^ k * ∑ r ∈ Finset.Icc 1 k,
        geometricMeanWeight m (k - r) * (β ^ r / (r : ℝ)))
      ((Real.log (1 + reservoirDensity β) +
        Real.log (geometricMGF (reservoirDensity β) lam)) * geometricMGF m lam) := by
  obtain ⟨hpos_βlam, _, hlog_βlam⟩ :=
    one_add_mul_geometricMGF_reservoirDensity hβ0 hβ1 hlam0 hlamβ
  have hx0 : 0 ≤ β * lam := mul_nonneg hβ0.le hlam0
  have hx1 : β * lam < 1 := sub_pos.mp hpos_βlam
  have hx_abs : |β * lam| < 1 := by rwa [abs_of_nonneg hx0]
  have ha := hasSum_geometricMeanWeight_mul_pow hm hlam0 hlam1
  have hb := hasSum_pow_succ_div_log_of_abs_lt_one hx_abs
  have ha_norm : Summable fun i : ℕ ↦ ‖geometricMeanWeight m i * lam ^ i‖ := by
    refine ha.summable.congr fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (geometricMeanWeight_nonneg hm i)
      (pow_nonneg hlam0 i))]
  have hb_norm : Summable fun j : ℕ ↦ ‖(β * lam) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)‖ := by
    refine hb.summable.congr fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg hx0 _) (by positivity))]
  have hprod := hasSum_antidiagonal_of_summable_norm hb ha hb_norm ha_norm
  have hanti :
      (fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n,
        ((β * lam) ^ (p.1 + 1) / ((p.1 + 1 : ℕ) : ℝ)) *
          (geometricMeanWeight m p.2 * lam ^ p.2)) =
      fun n : ℕ ↦ lam ^ (n + 1) * ∑ r ∈ Finset.Icc 1 (n + 1),
        geometricMeanWeight m ((n + 1) - r) * (β ^ r / (r : ℝ)) := by
    ext n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hbij :
        (∑ j ∈ Finset.range (n + 1),
          ((β * lam) ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) *
            (geometricMeanWeight m (n - j) * lam ^ (n - j))) =
        ∑ r ∈ Finset.Icc 1 (n + 1),
          lam ^ (n + 1) * (geometricMeanWeight m ((n + 1) - r) * (β ^ r / (r : ℝ))) := by
      refine Finset.sum_bij' (fun j _ ↦ j + 1) (fun r _ ↦ r - 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_Icc.mpr ⟨Nat.succ_pos j, Nat.succ_le_of_lt (Finset.mem_range.mp hj)⟩
      · intro r hr
        have hrb := Finset.mem_Icc.mp hr
        exact Finset.mem_range.mpr (by omega)
      · intro j _; omega
      · intro r hr
        have hrb := Finset.mem_Icc.mp hr
        omega
      · intro j hj
        have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have hpow : lam ^ (j + 1) * lam ^ (n - j) = lam ^ (n + 1) := by
          rw [← pow_add, show j + 1 + (n - j) = n + 1 by omega]
        have hsub : (n + 1) - (j + 1) = n - j := by omega
        rw [hsub, mul_pow]
        calc
          (β ^ (j + 1) * lam ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) *
              (geometricMeanWeight m (n - j) * lam ^ (n - j))
              = (lam ^ (j + 1) * lam ^ (n - j)) *
                  (geometricMeanWeight m (n - j) * (β ^ (j + 1) / ((j + 1 : ℕ) : ℝ))) := by ring
          _ = lam ^ (n + 1) *
                (geometricMeanWeight m (n - j) * (β ^ (j + 1) / ((j + 1 : ℕ) : ℝ))) := by
              rw [hpow]
    rw [hbij, ← Finset.mul_sum]
  rw [hanti] at hprod
  refine (hasSum_nat_add_iff' 1).mp ?_
  have hzero :
      (∑ i ∈ Finset.range 1, lam ^ i * ∑ r ∈ Finset.Icc 1 i,
        geometricMeanWeight m (i - r) * (β ^ r / (r : ℝ))) = 0 := by
    simp
  have hval :
      Real.log (1 - β * lam)⁻¹ * geometricMGF m lam =
      (Real.log (1 + reservoirDensity β) +
        Real.log (geometricMGF (reservoirDensity β) lam)) * geometricMGF m lam := by
    rw [hlog_βlam]
  rwa [hzero, sub_zero, ← hval]

end Papers.arxiv_2307_02793
