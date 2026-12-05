module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On blow-up
   conditions for nonlinear higher order evolution inequalities", arXiv:2309.00574,
   https://arxiv.org/abs/2309.00574, DOI: https://doi.org/10.1007/s00028-024-01027-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00574.WeakSolutions

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Scaling Exponents, Kiguradze Tail Decay, and Dyadic Energy Sequence Engine

Generalized cylinder scaling exponents and balance identities, cylinder non-triviality and
Kiguradze–Kvinikadze tail decay bridges, the running-minimum dyadic energy-sequence lower-integral
finiteness engine, and lower-limit / positive-at-zero blow-up helpers under standard Lean axioms
for A. A. Kon'kov and A. E. Shishkov, *On blow-up conditions for nonlinear higher order evolution
inequalities* (`sn-konkov-shishkov.tex`, `arXiv:2309.00574`).

## Main declarations

- **Generalized scaling exponents and balance identities**: `scalingExponent`,
  `generalizedCriticalExponent`, `generalizedCriticalExponent_one`, `scalingExponent_pos`,
  `generalizedCriticalExponent_pos`, `scaling_time_exponent_eq`, `scaling_time_exponent_pos`,
  `scaling_space_time_connection`, `scaling_space_exponent_pos`, `scaling_balance_first`,
  `scaling_balance_second`, `lt_generalizedCriticalExponent`, `p_lt_criticalExponent`,
  `one_lt_criticalExponent`, `exists_subcritical_scaling_param`.
- **Cylinder non-triviality, annular-to-full comparison, and Kiguradze tail decay**:
  `exists_pos_volume_and_cylinderEnergy_of_not_isTrivialOnHalfSpace`,
  `tendsto_zero_of_kiguradzeTail_tendsto_atTop`, `annular_average_rpow_le_full_cylinder`,
  `annular_average_abs_le_full_cylinder`.
- **Dyadic energy-sequence lower-integral finiteness engine**:
  `not_hasInfiniteLowerIntegral_of_dyadic_energy_step`.
- **Lower-limit and positive-at-zero blow-up helpers**:
  `hasInfiniteLowerIntegral_of_tendsto_div_rpow_atTop`, `hasInfiniteLowerIntegral_of_pos_zero`,
  `hasSubcriticalLowerLimit_of_pos_zero`,
  `not_isGlobalWeakSolution_of_isTrivialOnHalfSpace_of_pos_zero`.

## Source correspondence

- `sn-konkov-shishkov.tex`:
  - Section 3 (`\label{PL3.6.1}`, lines 2106–2171): `annular_average_rpow_le_full_cylinder`,
    `annular_average_abs_le_full_cylinder`.
  - Section 4 (`\label{proof}`, lines 2680–4010): `scalingExponent`,
    `generalizedCriticalExponent`, `scaling_time_exponent_eq`, `scaling_balance_first`,
    `scaling_space_time_connection`, `scaling_balance_second`, `exists_subcritical_scaling_param`,
    `exists_pos_volume_and_cylinderEnergy_of_not_isTrivialOnHalfSpace`,
    `tendsto_zero_of_kiguradzeTail_tendsto_atTop`,
    `not_hasInfiniteLowerIntegral_of_dyadic_energy_step`,
    `hasInfiniteLowerIntegral_of_tendsto_div_rpow_atTop`, `hasInfiniteLowerIntegral_of_pos_zero`,
    `hasSubcriticalLowerLimit_of_pos_zero`,
    `not_isGlobalWeakSolution_of_isTrivialOnHalfSpace_of_pos_zero`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ContDiff

namespace Papers.arxiv_2309_00574

/-! ### 1. Generalized Scaling Exponents and Balance Identities -/

section ScalingAlgebra

/-- Generalized spacetime cylinder scaling exponent
$\varkappa = \frac{n p + (m - n) q}{q + (k - 1) p}$. -/
noncomputable def scalingExponent (n k m : ℕ) (p q : ℝ) : ℝ :=
  ((n : ℝ) * p + ((m : ℝ) - n) * q) / (q + ((k : ℝ) - 1) * p)

lemma scalingExponent_def (n k m : ℕ) (p q : ℝ) :
    scalingExponent n k m p q =
      ((n : ℝ) * p + ((m : ℝ) - n) * q) / (q + ((k : ℝ) - 1) * p) := by rfl

/-- Specialization of `scalingExponent` at $q = 1$:
$\varkappa = \frac{n (p - 1) + m}{1 + (k - 1) p}$. -/
lemma scalingExponent_one (n k m : ℕ) (p : ℝ) :
    scalingExponent n k m p 1 = ((n : ℝ) * (p - 1) + m) / (1 + ((k : ℝ) - 1) * p) := by
  rw [scalingExponent_def]; ring

/-- Ratio form of `scalingExponent` for $q \ne 0$:
$\varkappa = \frac{(p / q - 1) n + m}{1 + (k - 1) p / q}$. -/
lemma scalingExponent_div_q (n k m : ℕ) (p : ℝ) {q : ℝ} (hq : q ≠ 0) :
    scalingExponent n k m p q =
      ((p / q - 1) * n + m) / (1 + ((k : ℝ) - 1) * p / q) := by
  rw [scalingExponent_def]
  have hnum : ((p / q - 1) * n + m) = ((n : ℝ) * p + ((m : ℝ) - n) * q) / q := by
    field_simp [hq]; ring
  have hden : 1 + ((k : ℝ) - 1) * p / q = (q + ((k : ℝ) - 1) * p) / q := by
    field_simp [hq]
  rw [hnum, hden, div_div_div_cancel_right₀ hq]

/-- Generalized critical blow-up exponent
$\gamma_q = \frac{n p + m q / k}{n - (1 - 1 / k) m}$. -/
noncomputable def generalizedCriticalExponent (n k m : ℕ) (p q : ℝ) : ℝ :=
  ((n : ℝ) * p + (m : ℝ) * q / k) / ((n : ℝ) - (1 - 1 / (k : ℝ)) * m)

lemma generalizedCriticalExponent_def (n k m : ℕ) (p q : ℝ) :
    generalizedCriticalExponent n k m p q =
      ((n : ℝ) * p + (m : ℝ) * q / k) / ((n : ℝ) - (1 - 1 / (k : ℝ)) * m) := by rfl

/-- Specialization of `generalizedCriticalExponent` at $q = 1$ recovers `criticalExponent`. -/
@[simp, grind =]
lemma generalizedCriticalExponent_one (n k m : ℕ) (p : ℝ) :
    generalizedCriticalExponent n k m p 1 = criticalExponent n k m p := by
  rw [generalizedCriticalExponent_def, criticalExponent_def, mul_one]

private lemma scaling_denom_pos {k : ℕ} {p q : ℝ} (hk : 1 ≤ k) (hp : 0 < p) (hq : 0 < q) :
    0 < q + ((k : ℝ) - 1) * p := by
  have hk1 : 0 ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hk)
  exact add_pos_of_pos_of_nonneg hq (mul_nonneg hk1 hp.le)

private lemma critical_denom_pos {n k m : ℕ} (hdim : (m : ℝ) * (1 - 1 / (k : ℝ)) < n) :
    0 < (n : ℝ) - (1 - 1 / (k : ℝ)) * m := by linarith

/-- Positivity of `scalingExponent` when $k \ge 1$, $p > 0$, $q > 0$, and
$n p + (m - n) q > 0$. -/
lemma scalingExponent_pos {n k m : ℕ} {p q : ℝ} (hk : 1 ≤ k) (hp : 0 < p) (hq : 0 < q)
    (hnum : 0 < (n : ℝ) * p + ((m : ℝ) - n) * q) :
    0 < scalingExponent n k m p q :=
  div_pos hnum (scaling_denom_pos hk hp hq)

/-- Positivity of `generalizedCriticalExponent` in the supercritical dimension regime
$m (1 - 1 / k) < n$. -/
lemma generalizedCriticalExponent_pos {n k m : ℕ} {p q : ℝ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hp : 0 < p) (hq : 0 < q)
    (hdim : (m : ℝ) * (1 - 1 / (k : ℝ)) < n) :
    0 < generalizedCriticalExponent n k m p q := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnum : 0 < (n : ℝ) * p + (m : ℝ) * q / k :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) hp.le)
      (div_pos (mul_pos hm_pos hq) hk_pos)
  exact div_pos hnum (critical_denom_pos hdim)

/-- Closed-form identity for the temporal scaling exponent $n - (k - 1) \varkappa$. -/
lemma scaling_time_exponent_eq {n k m : ℕ} {p q : ℝ} (hk : 1 ≤ k) (hp : 0 < p) (hq : 0 < q) :
    (n : ℝ) - ((k : ℝ) - 1) * scalingExponent n k m p q =
      q * (k : ℝ) * ((n : ℝ) - (1 - 1 / (k : ℝ)) * m) / (q + ((k : ℝ) - 1) * p) := by
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have hden_ne : q + ((k : ℝ) - 1) * p ≠ 0 := (scaling_denom_pos hk hp hq).ne'
  rw [scalingExponent_def]
  field_simp [hk_ne, hden_ne]
  ring

/-- Positivity of the temporal scaling exponent $n - (k - 1) \varkappa$ when
$m (1 - 1 / k) < n$. -/
lemma scaling_time_exponent_pos {n k m : ℕ} {p q : ℝ} (hk : 1 ≤ k) (hp : 0 < p) (hq : 0 < q)
    (hdim : (m : ℝ) * (1 - 1 / (k : ℝ)) < n) :
    0 < (n : ℝ) - ((k : ℝ) - 1) * scalingExponent n k m p q := by
  rw [scaling_time_exponent_eq hk hp hq]
  exact div_pos (mul_pos (mul_pos hq (Nat.cast_pos.mpr hk)) (critical_denom_pos hdim))
    (scaling_denom_pos hk hp hq)

/-- First cylinder volume-energy scaling balance identity:
$n + \varkappa = (\gamma_q / q) (n - (k - 1) \varkappa)$. -/
lemma scaling_balance_first {n k m : ℕ} {p q : ℝ} (hk : 1 ≤ k) (hp : 0 < p) (hq : 0 < q)
    (hdim : (m : ℝ) * (1 - 1 / (k : ℝ)) < n) :
    (n : ℝ) + scalingExponent n k m p q =
      (generalizedCriticalExponent n k m p q / q) *
        ((n : ℝ) - ((k : ℝ) - 1) * scalingExponent n k m p q) := by
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have hq_ne : q ≠ 0 := hq.ne'
  let Q : ℝ := q + ((k : ℝ) - 1) * p
  let D : ℝ := (n : ℝ) - (1 - 1 / (k : ℝ)) * m
  have hQ_ne : Q ≠ 0 := (scaling_denom_pos hk hp hq).ne'
  have hD_ne : D ≠ 0 := (critical_denom_pos hdim).ne'
  rw [scaling_time_exponent_eq hk hp hq, scalingExponent_def, generalizedCriticalExponent_def]
  change (n : ℝ) + ((n : ℝ) * p + ((m : ℝ) - n) * q) / Q =
    ((((n : ℝ) * p + (m : ℝ) * q / k) / D) / q) * (q * (k : ℝ) * D / Q)
  rw [add_div' _ _ Q hQ_ne, div_div, div_mul_div_comm,
    div_eq_div_iff hQ_ne (mul_ne_zero (mul_ne_zero hD_ne hq_ne) hQ_ne)]
  have hkm : (m : ℝ) * q / k * (k : ℝ) = (m : ℝ) * q := div_mul_cancel₀ _ hk_ne
  calc
    ((n : ℝ) * Q + ((n : ℝ) * p + ((m : ℝ) - n) * q)) * (D * q * Q)
        = ((n : ℝ) * (k : ℝ) * p + (m : ℝ) * q) * (D * q * Q) := by dsimp [Q]; ring
    _ = ((n : ℝ) * p * (k : ℝ) + (m : ℝ) * q / k * (k : ℝ)) * (D * q * Q) := by
          rw [hkm]; ring
    _ = ((n : ℝ) * p + (m : ℝ) * q / k) * (q * (k : ℝ) * D) * Q := by ring

/-- Spatial-temporal scaling exponent connection
$(n + \varkappa - m) / p = (n - (k - 1) \varkappa) / q$. -/
lemma scaling_space_time_connection {n k m : ℕ} {p q : ℝ}
    (hk : 1 ≤ k) (hp : 0 < p) (hq : 0 < q) :
    ((n : ℝ) + scalingExponent n k m p q - m) / p =
      ((n : ℝ) - ((k : ℝ) - 1) * scalingExponent n k m p q) / q := by
  let Q : ℝ := q + ((k : ℝ) - 1) * p
  have hQ_ne : Q ≠ 0 := (scaling_denom_pos hk hp hq).ne'
  rw [scalingExponent_def]
  change ((n : ℝ) + ((n : ℝ) * p + ((m : ℝ) - n) * q) / Q - m) / p =
    ((n : ℝ) - ((k : ℝ) - 1) * (((n : ℝ) * p + ((m : ℝ) - n) * q) / Q)) / q
  have hlhs : (n : ℝ) + ((n : ℝ) * p + ((m : ℝ) - n) * q) / Q - m =
      (((n : ℝ) - m) * Q + ((n : ℝ) * p + ((m : ℝ) - n) * q)) / Q := by
    rw [eq_div_iff hQ_ne, sub_mul, add_mul, div_mul_cancel₀ _ hQ_ne]; ring
  have hrhs : (n : ℝ) - ((k : ℝ) - 1) * (((n : ℝ) * p + ((m : ℝ) - n) * q) / Q) =
      ((n : ℝ) * Q - ((k : ℝ) - 1) * ((n : ℝ) * p + ((m : ℝ) - n) * q)) / Q := by
    rw [eq_div_iff hQ_ne, sub_mul, mul_assoc, div_mul_cancel₀ _ hQ_ne]
  rw [hlhs, hrhs, div_div, div_div,
    div_eq_div_iff (mul_ne_zero hQ_ne hp.ne') (mul_ne_zero hQ_ne hq.ne')]
  dsimp [Q]
  ring

/-- Positivity of the spatial scaling exponent $n + \varkappa - m$ when
$m (1 - 1 / k) < n$. -/
lemma scaling_space_exponent_pos {n k m : ℕ} {p q : ℝ} (hk : 1 ≤ k) (hp : 0 < p) (hq : 0 < q)
    (hdim : (m : ℝ) * (1 - 1 / (k : ℝ)) < n) :
    0 < (n : ℝ) + scalingExponent n k m p q - m := by
  have hconn := scaling_space_time_connection (n := n) (m := m) hk hp hq
  have hrhs : 0 < ((n : ℝ) - ((k : ℝ) - 1) * scalingExponent n k m p q) / q :=
    div_pos (scaling_time_exponent_pos hk hp hq hdim) hq
  rw [← hconn, div_pos_iff_of_pos_right hp] at hrhs
  exact hrhs

/-- Second cylinder volume-energy scaling balance identity:
$n + \varkappa = (\gamma_q / p) (n + \varkappa - m)$. -/
lemma scaling_balance_second {n k m : ℕ} {p q : ℝ} (hk : 1 ≤ k) (hp : 0 < p) (hq : 0 < q)
    (hdim : (m : ℝ) * (1 - 1 / (k : ℝ)) < n) :
    (n : ℝ) + scalingExponent n k m p q =
      (generalizedCriticalExponent n k m p q / p) *
        ((n : ℝ) + scalingExponent n k m p q - m) := by
  calc
    (n : ℝ) + scalingExponent n k m p q
        = generalizedCriticalExponent n k m p q *
            (((n : ℝ) - ((k : ℝ) - 1) * scalingExponent n k m p q) / q) := by
          rw [scaling_balance_first hk hp hq hdim]; ring
    _ = generalizedCriticalExponent n k m p q *
          (((n : ℝ) + scalingExponent n k m p q - m) / p) := by
          rw [scaling_space_time_connection hk hp hq]
    _ = (generalizedCriticalExponent n k m p q / p) *
          ((n : ℝ) + scalingExponent n k m p q - m) := by ring

/-- Strict inequality $q < \gamma_q$ whenever $k \ge 1$, $m (1 - 1 / k) < n$, and
$n p + (m - n) q > 0$. -/
lemma lt_generalizedCriticalExponent {n k m : ℕ} {p q : ℝ} (hk : 1 ≤ k)
    (hdim : (m : ℝ) * (1 - 1 / (k : ℝ)) < n)
    (hnum : 0 < (n : ℝ) * p + ((m : ℝ) - n) * q) :
    q < generalizedCriticalExponent n k m p q := by
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have hcd_pos : 0 < (n : ℝ) - (1 - 1 / (k : ℝ)) * m := critical_denom_pos hdim
  rw [generalizedCriticalExponent_def, lt_div_iff₀ hcd_pos, ← sub_pos]
  have hident : (n : ℝ) * p + (m : ℝ) * q / k - q * ((n : ℝ) - (1 - 1 / (k : ℝ)) * m) =
      (n : ℝ) * p + ((m : ℝ) - n) * q := by field_simp [hk_ne]; ring
  rwa [hident]

/-- Strict inequality $p < \gamma$ in the supercritical dimension regime $m (1 - 1 / k) < n$. -/
lemma p_lt_criticalExponent {n k m : ℕ} {p : ℝ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hp : 0 < p) (hdim : (m : ℝ) * (1 - 1 / (k : ℝ)) < n) :
    p < criticalExponent n k m p := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcd_pos : 0 < (n : ℝ) - (1 - 1 / (k : ℝ)) * m := critical_denom_pos hdim
  have hk1_nn : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one hk_pos]; exact_mod_cast hk
  rw [criticalExponent_def, lt_div_iff₀ hcd_pos, ← sub_pos]
  have hident : (n : ℝ) * p + (m : ℝ) / k - p * ((n : ℝ) - (1 - 1 / (k : ℝ)) * m) =
      (m : ℝ) / k + p * (1 - 1 / (k : ℝ)) * m := by ring
  rw [hident]
  exact add_pos_of_pos_of_nonneg (div_pos hm_pos hk_pos)
    (mul_nonneg (mul_nonneg hp.le hk1_nn) hm_pos.le)

/-- Strict inequality $1 < \gamma$ when $k \ge 1$, $m (1 - 1 / k) < n$, and
$n (p - 1) + m > 0$. -/
lemma one_lt_criticalExponent {n k m : ℕ} {p : ℝ} (hk : 1 ≤ k)
    (hdim : (m : ℝ) * (1 - 1 / (k : ℝ)) < n) (hnum : 0 < (n : ℝ) * (p - 1) + m) :
    1 < criticalExponent n k m p := by
  rw [← generalizedCriticalExponent_one]
  refine lt_generalizedCriticalExponent hk hdim ?_
  linarith

/-- Positivity of $n (p - 1) + m$ when $n \ge 1$ and $1 - m / n < p$. -/
lemma num_pos_of_gt_sub_div {n m : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp : 1 - (m : ℝ) / n < p) :
    0 < (n : ℝ) * (p - 1) + m := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmul := mul_lt_mul_of_pos_left hp hn_pos
  have hlhs : (n : ℝ) * (1 - (m : ℝ) / n) = (n : ℝ) - m := by field_simp [hn_pos.ne']
  linarith

/-- Existence of an auxiliary scaling parameter $q \in [p, 1)$ in the subcritical fast-diffusion
regime $0 < p \le 1 - m / n$ such that $q < p / (1 - m / n)$, $n p + (m - n) q > 0$, and
$\mu < \gamma_q$. -/
lemma exists_subcritical_scaling_param {n k m : ℕ} {p μ : ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hdim : (m : ℝ) * (1 - 1 / (k : ℝ)) < n)
    (hp0 : 0 < p) (hp_sub : p ≤ 1 - (m : ℝ) / n) (hμ : μ < p / (1 - (m : ℝ) / n)) :
    ∃ q : ℝ, p ≤ q ∧ q < p / (1 - (m : ℝ) / n) ∧ q < 1 ∧
      0 < (n : ℝ) * p + ((m : ℝ) - n) * q ∧
      μ < generalizedCriticalExponent n k m p q := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsub_pos : 0 < 1 - (m : ℝ) / n := hp0.trans_le hp_sub
  have hsub_lt_one : 1 - (m : ℝ) / n < 1 := sub_lt_self 1 (div_pos hm_pos hn_pos)
  let q_star : ℝ := p / (1 - (m : ℝ) / n)
  have hp_lt_qstar : p < q_star :=
    (lt_div_iff₀ hsub_pos).mpr (mul_lt_of_lt_one_right hp0 hsub_lt_one)
  have hqstar_le_one : q_star ≤ 1 := (div_le_one hsub_pos).mpr hp_sub
  let q : ℝ := (max p μ + q_star) / 2
  have hmax_lt : max p μ < q_star := max_lt hp_lt_qstar hμ
  have hmax_lt_q : max p μ < q := by dsimp [q]; linarith
  have hq_lt_qstar : q < q_star := by dsimp [q]; linarith
  have hnm_pos : 0 < (n : ℝ) - m := by
    have hmul := mul_pos hn_pos hsub_pos
    have heq : (n : ℝ) * (1 - (m : ℝ) / n) = (n : ℝ) - m := by field_simp [hn_pos.ne']
    rwa [heq] at hmul
  have hnum_q : 0 < (n : ℝ) * p + ((m : ℝ) - n) * q := by
    have hqstar_eq : ((n : ℝ) - m) * q_star = (n : ℝ) * p := by
      dsimp [q_star]
      have heq : (n : ℝ) - m = (n : ℝ) * (1 - (m : ℝ) / n) := by field_simp [hn_pos.ne']
      rw [heq, mul_assoc, mul_div_cancel₀ _ hsub_pos.ne']
    have hdiff : (n : ℝ) * p + ((m : ℝ) - n) * q = ((n : ℝ) - m) * (q_star - q) := by
      linarith [hqstar_eq]
    rw [hdiff]
    exact mul_pos hnm_pos (sub_pos.mpr hq_lt_qstar)
  refine ⟨q, (le_max_left p μ).trans hmax_lt_q.le, hq_lt_qstar,
    hq_lt_qstar.trans_le hqstar_le_one, hnum_q, ?_⟩
  exact ((le_max_right p μ).trans_lt hmax_lt_q).trans
    (lt_generalizedCriticalExponent hk hdim hnum_q)

end ScalingAlgebra

/-! ### 2. Cylinder Non-Triviality, Annular-to-Full Comparison, and Kiguradze Tail Decay -/

section TailAndCylinderBridges

/-- If $u$ is not trivial on $\mathbb{R}_+^{n+1}$, then for every $\varkappa > 0$ there exists
$R_0 > 0$ such that for all $r \ge R_0$, both $|\{z \in Q_r^\varkappa : u(z) \ne 0\}| > 0$ and
$E(r) > 0$. -/
lemma exists_pos_volume_and_cylinderEnergy_of_not_isTrivialOnHalfSpace {n : ℕ} {p κ : ℝ}
    {f : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hκ : 0 < κ) (hf : IsAdmissibleNonlinearity p f)
    (huf : MemLocLpHalfSpace n 1 (fun z ↦ f |u z|))
    (hnt : ¬ IsTrivialOnHalfSpace n u) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
      0 < volume {z ∈ scaledCylinder n r κ | u z ≠ 0} ∧ 0 < cylinderEnergy n κ f u r := by
  obtain ⟨R₂, hR₂_pos, hR₂⟩ :=
    exists_cylinderEnergy_pos_of_not_isTrivialOnHalfSpace hκ hf huf hnt
  have hex_vol : ∃ R₁ : ℝ, 0 < R₁ ∧ ∀ r : ℝ, R₁ ≤ r →
      0 < volume {z ∈ scaledCylinder n r κ | u z ≠ 0} := by
    by_contra! hall
    have hzero_all : ∀ r : ℝ, 0 < r → volume {z ∈ scaledCylinder n r κ | u z ≠ 0} = 0 := by
      intro r hr
      obtain ⟨s, hrs, hs_le⟩ := hall r hr
      have hsub : {z ∈ scaledCylinder n r κ | u z ≠ 0} ⊆
          {z ∈ scaledCylinder n s κ | u z ≠ 0} :=
        fun z hz ↦ ⟨scaledCylinder_subset_scaledCylinder hrs hr hκ hz.1, hz.2⟩
      exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans hs_le)
    refine hnt ?_
    rw [isTrivialOnHalfSpace_iff, Filter.EventuallyEq, iUnion_nat_scaledCylinder n,
      ae_restrict_iUnion_iff]
    intro j
    let R : ℝ := max ((j : ℝ) + 1) (((j : ℝ) + 1) ^ (1 / κ))
    have hj_pos : 0 < (j : ℝ) + 1 := by positivity
    have hR_pos : 0 < R := hj_pos.trans_le (le_max_left _ _)
    have hsub : scaledCylinder n ((j : ℝ) + 1) 1 ⊆ scaledCylinder n R κ := fun _ hz ↦ by
      rcases mem_scaledCylinder.mp hz with ⟨hz1, hz2_pos, hz2_lt⟩
      rw [Real.rpow_one] at hz2_lt
      refine mem_scaledCylinder.mpr ⟨hz1.trans_le (le_max_left _ _), hz2_pos, hz2_lt.trans_le ?_⟩
      calc
        (j : ℝ) + 1 = (((j : ℝ) + 1) ^ (1 / κ)) ^ κ := by
          rw [← Real.rpow_mul hj_pos.le, one_div_mul_cancel hκ.ne', Real.rpow_one]
        _ ≤ R ^ κ := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hκ.le
    have hae_R : u =ᵐ[volume.restrict (scaledCylinder n R κ)] 0 := by
      rw [Filter.EventuallyEq, ae_iff,
        Measure.restrict_apply' (measurableSet_scaledCylinder n R κ)]
      have hset : {a | ¬ u a = (0 : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) a} ∩
          scaledCylinder n R κ = {z ∈ scaledCylinder n R κ | u z ≠ 0} := by
        ext z; simp [and_comm]
      rw [hset]
      exact hzero_all R hR_pos
    exact ae_restrict_of_ae_restrict_of_subset hsub hae_R
  obtain ⟨R₁, hR₁_pos, hR₁⟩ := hex_vol
  refine ⟨max R₁ R₂, lt_of_lt_of_le hR₁_pos (le_max_left R₁ R₂), fun r hr ↦ ?_⟩
  exact ⟨hR₁ r ((le_max_left R₁ R₂).trans hr), hR₂ r ((le_max_right R₁ R₂).trans hr)⟩

/-- If $g > 0$ eventually along a filter $l$ and $F_\varkappa(g(x)) \to +\infty$ along $l$, then
$g(x) \to 0$ along $l$. -/
lemma tendsto_zero_of_kiguradzeTail_tendsto_atTop {α : Type*} {k m : ℕ} {p κ : ℝ} {f : ℝ → ℝ}
    {l : Filter α} {g : α → ℝ} (hκ : 0 < κ) (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f) (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hg_pos : ∀ᶠ x in l, 0 < g x)
    (htend : Tendsto (fun x ↦ kiguradzeTail k m p κ f (g x)) l Filter.atTop) :
    Tendsto g l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [hg_pos] with x hx using hb.trans hx
  · filter_upwards [hg_pos,
      htend.eventually_gt_atTop (kiguradzeTail k m p κ f b)] with x hx_pos hx_gt
    by_contra! hle
    exact hx_gt.not_ge (antitoneOn_kiguradzeTail hκ hf ht hsp hb hx_pos hle)

/-- Annular $L^q$ average upper bound by the normalized full-cylinder integral:
$\frac{1}{|Q_R^\varkappa \setminus Q_{R/2}^\varkappa|}
\int_{Q_R^\varkappa \setminus Q_{R/2}^\varkappa} |u|^q \le
C R^{-(n + \varkappa)} \int_{Q_R^\varkappa} |u|^q$. -/
lemma annular_average_rpow_le_full_cylinder (n : ℕ) {κ q : ℝ} (hκ : 0 < κ) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R : ℝ},
      MemLocLpHalfSpace n (ENNReal.ofReal q) u → 0 < R →
      (1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
          (∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z| ^ q) ≤
        C * ((1 / R ^ ((n : ℝ) + κ)) * ∫ z in scaledCylinder n R κ, |u z| ^ q) := by
  have hexp_neg : -((n : ℝ) + κ) < 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have htwo_lt : (2 : ℝ) ^ (-((n : ℝ) + κ)) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_neg
  let c₀ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
    (1 - (2 : ℝ) ^ (-((n : ℝ) + κ)))
  have hc₀_pos : 0 < c₀ := mul_pos
    (ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne)
    (sub_pos.mpr htwo_lt)
  refine ⟨1 / c₀, one_div_pos.mpr hc₀_pos, fun {u R} hu hR ↦ ?_⟩
  have hvol := toReal_volume_scaledCylinder_sdiff_half (n := n) hR hκ
  have hR_pos : 0 < R ^ ((n : ℝ) + κ) := Real.rpow_pos_of_pos hR _
  have hcoeff : 1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal =
      (1 / c₀) * (1 / R ^ ((n : ℝ) + κ)) := by
    rw [hvol]; dsimp [c₀]; field_simp [hc₀_pos.ne', hR_pos.ne']
  have hint_le : (∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z| ^ q) ≤
      ∫ z in scaledCylinder n R κ, |u z| ^ q :=
    setIntegral_mono_set (hu.integrableOn_abs_rpow_scaledCylinder hq R κ)
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
      (Filter.Eventually.of_forall Set.sdiff_subset)
  rw [hcoeff, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hint_le (one_div_nonneg.mpr hR_pos.le))
    (one_div_nonneg.mpr hc₀_pos.le)

/-- Annular $L^1$ average upper bound by the normalized full-cylinder integral:
$\frac{1}{|Q_R^\varkappa \setminus Q_{R/2}^\varkappa|}
\int_{Q_R^\varkappa \setminus Q_{R/2}^\varkappa} |u| \le
C R^{-(n + \varkappa)} \int_{Q_R^\varkappa} |u|$. -/
lemma annular_average_abs_le_full_cylinder (n : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {R : ℝ},
      MemLocLpHalfSpace n 1 u → 0 < R →
      (1 / (volume (scaledCylinder n R κ \ scaledCylinder n (R / 2) κ)).toReal) *
          (∫ z in scaledCylinder n R κ \ scaledCylinder n (R / 2) κ, |u z|) ≤
        C * ((1 / R ^ ((n : ℝ) + κ)) * ∫ z in scaledCylinder n R κ, |u z|) := by
  obtain ⟨C, hC_pos, hC⟩ := annular_average_rpow_le_full_cylinder n hκ zero_lt_one
  refine ⟨C, hC_pos, fun {u R} hu hR ↦ ?_⟩
  have hu' : MemLocLpHalfSpace n (ENNReal.ofReal 1) u := by simpa using hu
  simpa only [Real.rpow_one] using hC hu' hR

end TailAndCylinderBridges

/-! ### 3. Dyadic Sequence Lower-Integral Finiteness Engine -/

section DyadicEngine

private def runningMin (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => x 0
  | j + 1 => min (runningMin x j) (x (j + 1))

private lemma runningMin_succ_le (x : ℕ → ℝ) (j : ℕ) :
    runningMin x (j + 1) ≤ runningMin x j :=
  min_le_left _ _

private lemma antitone_runningMin (x : ℕ → ℝ) : Antitone (runningMin x) :=
  antitone_nat_of_succ_le (runningMin_succ_le x)

private lemma runningMin_le_self (x : ℕ → ℝ) : ∀ j : ℕ, runningMin x j ≤ x j
  | 0 => le_rfl
  | _ + 1 => min_le_right _ _

private lemma runningMin_pos {x : ℕ → ℝ} (hx : ∀ j : ℕ, 0 < x j) :
    ∀ j : ℕ, 0 < runningMin x j
  | 0 => hx 0
  | j + 1 => lt_min (runningMin_pos hx j) (hx (j + 1))

/-- Unified dyadic energy-sequence contradiction engine: if a positive nondecreasing sequence
$(E_j)_{j \ge 0}$ satisfies $E_j^{1/q} / (2^j r_0)^\lambda \to 0$ and the nonlinear step bound
$C (2^j r_0)^{\gamma \lambda} f(\sigma E_j^{1/q} / (2^j r_0)^\lambda) \le E_{j+1} - E_j$ with
$0 < q < \gamma$, then $\int_0^1 f(r) r^{-(1 + \gamma)} \, dr < \infty$. -/
theorem not_hasInfiniteLowerIntegral_of_dyadic_energy_step
    {p q γ lam r₀ C σ : ℝ} {f : ℝ → ℝ} {E : ℕ → ℝ}
    (hq : 0 < q) (hqγ : q < γ) (hr₀ : 0 < r₀) (hC : 0 < C) (hσ : 0 < σ)
    (hf : IsAdmissibleNonlinearity p f) (hE0 : 0 < E 0) (hE_mono : ∀ j : ℕ, E j ≤ E (j + 1))
    (hx_tend : Tendsto (fun j : ℕ ↦ (E j) ^ (1 / q) / ((2 : ℝ) ^ j * r₀) ^ lam)
      Filter.atTop (𝓝 0))
    (hstep : ∀ j : ℕ, C * ((2 : ℝ) ^ j * r₀) ^ (γ * lam) *
      f (σ * ((E j) ^ (1 / q) / ((2 : ℝ) ^ j * r₀) ^ lam)) ≤ E (j + 1) - E j) :
    ¬ HasInfiniteLowerIntegral γ f := by
  have hγ_pos : 0 < γ := hq.trans hqγ
  have h1γ_pos : 0 < 1 + γ := by linarith
  have hγq_pos : 0 < γ / q := div_pos hγ_pos hq
  have hE_mono' : Monotone E := monotone_nat_of_le_succ hE_mono
  have hE_pos : ∀ j : ℕ, 0 < E j := fun j ↦ hE0.trans_le (hE_mono' (Nat.zero_le j))
  let r : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j * r₀
  have hr_pos : ∀ j : ℕ, 0 < r j := fun j ↦ mul_pos (pow_pos two_pos j) hr₀
  have hr_succ : ∀ j : ℕ, r (j + 1) = 2 * r j := fun j ↦ by
    dsimp [r]; rw [pow_succ']; ring
  let x : ℕ → ℝ := fun j ↦ (E j) ^ (1 / q) / (r j) ^ lam
  have hx_pos : ∀ j : ℕ, 0 < x j := fun j ↦
    div_pos (Real.rpow_pos_of_pos (hE_pos j) _) (Real.rpow_pos_of_pos (hr_pos j) _)
  let m : ℕ → ℝ := runningMin x
  have hm_anti : Antitone m := antitone_runningMin x
  have hm_le_x : ∀ j : ℕ, m j ≤ x j := runningMin_le_self x
  have hm_pos : ∀ j : ℕ, 0 < m j := runningMin_pos hx_pos
  have hm_tend : Tendsto m Filter.atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx_tend
      (fun j ↦ (hm_pos j).le) hm_le_x
  let K₁ : ℝ := (2 : ℝ) ^ (lam * (1 + γ))
  let K₂ : ℝ := (2 : ℝ) ^ (lam * γ)
  have hK₁_pos : 0 < K₁ := Real.rpow_pos_of_pos two_pos _
  have hK₂_pos : 0 < K₂ := Real.rpow_pos_of_pos two_pos _
  let g_ξ : ℝ → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (f (σ * ξ) / ξ ^ (1 + γ))
  let g_s : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (s ^ (-(γ / q)))
  have hstep_lint : ∀ j : ℕ,
      (∫⁻ ξ in Set.Ioc (m (j + 1)) (m j), g_ξ ξ) ≤
        ENNReal.ofReal (K₁ * K₂ / C) * ∫⁻ s in Set.Ioc (E j) (E (j + 1)), g_s s := by
    intro j
    rcases le_or_gt (m j) (x (j + 1)) with hcase | hcase
    · have hm_eq : m (j + 1) = m j := min_eq_left hcase
      rw [hm_eq, Set.Ioc_self, Measure.restrict_empty, lintegral_zero_measure]
      exact bot_le
    · have hm_eq : m (j + 1) = x (j + 1) := min_eq_right hcase.le
      have hxj1_lt : x (j + 1) < x j := hcase.trans_le (hm_le_x j)
      have hrj1_lam : (r (j + 1)) ^ lam = (2 : ℝ) ^ lam * (r j) ^ lam := by
        rw [hr_succ j, Real.mul_rpow two_pos.le (hr_pos j).le]
      have h2lam_pos : 0 < (2 : ℝ) ^ lam := Real.rpow_pos_of_pos two_pos lam
      have hxj_le' : x j ≤ (2 : ℝ) ^ lam * x (j + 1) := by
        have hE_rpow : (E j) ^ (1 / q) ≤ (E (j + 1)) ^ (1 / q) :=
          Real.rpow_le_rpow (hE_pos j).le (hE_mono j) (one_div_pos.mpr hq).le
        have hden_pos : 0 < (2 : ℝ) ^ lam * (r j) ^ lam :=
          mul_pos h2lam_pos (Real.rpow_pos_of_pos (hr_pos j) lam)
        calc
          x j = ((2 : ℝ) ^ lam * (E j) ^ (1 / q)) / ((2 : ℝ) ^ lam * (r j) ^ lam) := by
            dsimp [x]; rw [mul_div_mul_left _ _ h2lam_pos.ne']
          _ ≤ ((2 : ℝ) ^ lam * (E (j + 1)) ^ (1 / q)) / ((2 : ℝ) ^ lam * (r j) ^ lam) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE_rpow h2lam_pos.le) hden_pos.le
          _ = (2 : ℝ) ^ lam * x (j + 1) := by
            dsimp [x]; rw [hrj1_lam, mul_div_assoc]
      have hpt_ξ : ∀ ξ ∈ Set.Ioc (m (j + 1)) (m j),
          g_ξ ξ ≤ ENNReal.ofReal (K₁ * f (σ * x j) / (x j) ^ (1 + γ)) := by
        intro ξ hξ
        have hξ_pos : 0 < ξ := (hm_pos (j + 1)).trans hξ.1
        have hξ_le_xj : ξ ≤ x j := hξ.2.trans (hm_le_x j)
        have hf_le : f (σ * ξ) ≤ f (σ * x j) :=
          hf.monotoneOn (mul_nonneg hσ.le hξ_pos.le) (mul_nonneg hσ.le (hx_pos j).le)
            (mul_le_mul_of_nonneg_left hξ_le_xj hσ.le)
        have hxj_lt_ξ : x j ≤ (2 : ℝ) ^ lam * ξ := by
          have hlt : x (j + 1) < ξ := hm_eq ▸ hξ.1
          exact hxj_le'.trans (mul_le_mul_of_nonneg_left hlt.le h2lam_pos.le)
        have hrpow_xj : (x j) ^ (1 + γ) ≤ K₁ * ξ ^ (1 + γ) := by
          calc
            (x j) ^ (1 + γ) ≤ ((2 : ℝ) ^ lam * ξ) ^ (1 + γ) :=
              Real.rpow_le_rpow (hx_pos j).le hxj_lt_ξ h1γ_pos.le
            _ = K₁ * ξ ^ (1 + γ) := by
              rw [Real.mul_rpow h2lam_pos.le hξ_pos.le, ← Real.rpow_mul two_pos.le]
        have hinv_ξ : 1 / ξ ^ (1 + γ) ≤ K₁ / (x j) ^ (1 + γ) := by
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hξ_pos _)
            (Real.rpow_pos_of_pos (hx_pos j) _), one_mul]
          exact hrpow_xj
        refine ENNReal.ofReal_le_ofReal ?_
        calc
          f (σ * ξ) / ξ ^ (1 + γ) = f (σ * ξ) * (1 / ξ ^ (1 + γ)) := by ring
          _ ≤ f (σ * x j) * (K₁ / (x j) ^ (1 + γ)) :=
            mul_le_mul hf_le hinv_ξ (one_div_nonneg.mpr (Real.rpow_nonneg hξ_pos.le _))
              (hf.nonneg (mul_nonneg hσ.le (hx_pos j).le))
          _ = K₁ * f (σ * x j) / (x j) ^ (1 + γ) := by ring
      have hlhs_bound : (∫⁻ ξ in Set.Ioc (m (j + 1)) (m j), g_ξ ξ) ≤
          ENNReal.ofReal (K₁ * f (σ * x j) / (x j) ^ γ) := by
        calc
          (∫⁻ ξ in Set.Ioc (m (j + 1)) (m j), g_ξ ξ)
              ≤ ∫⁻ _ in Set.Ioc (m (j + 1)) (m j),
                  ENNReal.ofReal (K₁ * f (σ * x j) / (x j) ^ (1 + γ)) :=
            setLIntegral_mono' measurableSet_Ioc hpt_ξ
          _ = ENNReal.ofReal (K₁ * f (σ * x j) / (x j) ^ (1 + γ)) *
                ENNReal.ofReal (m j - m (j + 1)) := by
            rw [setLIntegral_const, Real.volume_Ioc]
          _ ≤ ENNReal.ofReal (K₁ * f (σ * x j) / (x j) ^ (1 + γ)) * ENNReal.ofReal (x j) := by
            refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) bot_le
            linarith [hm_pos (j + 1), hm_le_x j]
          _ = ENNReal.ofReal (K₁ * f (σ * x j) / (x j) ^ γ) := by
            have hc_nn : 0 ≤ K₁ * f (σ * x j) / (x j) ^ (1 + γ) :=
              div_nonneg (mul_nonneg hK₁_pos.le (hf.nonneg (mul_nonneg hσ.le (hx_pos j).le)))
                (Real.rpow_nonneg (hx_pos j).le _)
            rw [← ENNReal.ofReal_mul hc_nn]
            congr 1
            rw [Real.rpow_add (hx_pos j) 1 γ, Real.rpow_one]
            have hxj_ne : x j ≠ 0 := (hx_pos j).ne'
            field_simp [hxj_ne]
      have hfxj_step : f (σ * x j) / (x j) ^ γ ≤
          (1 / C) * ((E (j + 1) - E j) / (E j) ^ (γ / q)) := by
        have hxj_γ : (x j) ^ γ = (E j) ^ (γ / q) / (r j) ^ (γ * lam) := by
          dsimp [x]
          rw [Real.div_rpow (Real.rpow_nonneg (hE_pos j).le _)
            (Real.rpow_nonneg (hr_pos j).le _), ← Real.rpow_mul (hE_pos j).le,
            ← Real.rpow_mul (hr_pos j).le, one_div_mul_eq_div, mul_comm lam γ]
        have hEj_pos : 0 < (E j) ^ (γ / q) := Real.rpow_pos_of_pos (hE_pos j) _
        have hrj_pos : 0 < (r j) ^ (γ * lam) := Real.rpow_pos_of_pos (hr_pos j) _
        have hId : C * (E j) ^ (γ / q) * (f (σ * x j) / (x j) ^ γ) =
            C * (r j) ^ (γ * lam) * f (σ * x j) := by
          rw [hxj_γ]
          field_simp [hEj_pos.ne', hrj_pos.ne']
        have hle := hId ▸ hstep j
        have hCE_pos : 0 < C * (E j) ^ (γ / q) := mul_pos hC hEj_pos
        calc
          f (σ * x j) / (x j) ^ γ
              = (C * (E j) ^ (γ / q) * (f (σ * x j) / (x j) ^ γ)) / (C * (E j) ^ (γ / q)) := by
            rw [mul_div_cancel_left₀ _ hCE_pos.ne']
          _ ≤ (E (j + 1) - E j) / (C * (E j) ^ (γ / q)) :=
            div_le_div_of_nonneg_right hle hCE_pos.le
          _ = (1 / C) * ((E (j + 1) - E j) / (E j) ^ (γ / q)) := by ring
      have hEj1_upper : (E (j + 1)) ^ (γ / q) ≤ K₂ * (E j) ^ (γ / q) := by
        have hlt_rpow : (E (j + 1)) ^ (1 / q) ≤ (2 : ℝ) ^ lam * (E j) ^ (1 / q) := by
          have hrj_lam_pos : 0 < (r j) ^ lam := Real.rpow_pos_of_pos (hr_pos j) lam
          have h1 : (E (j + 1)) ^ (1 / q) / ((2 : ℝ) ^ lam * (r j) ^ lam) ≤
              (E j) ^ (1 / q) / (r j) ^ lam := by
            rw [← hrj1_lam]; exact hxj1_lt.le
          rw [div_le_div_iff₀ (mul_pos h2lam_pos hrj_lam_pos) hrj_lam_pos] at h1
          exact le_of_mul_le_mul_right (by linarith) hrj_lam_pos
        calc
          (E (j + 1)) ^ (γ / q) = ((E (j + 1)) ^ (1 / q)) ^ γ := by
            rw [← Real.rpow_mul (hE_pos (j + 1)).le, one_div_mul_eq_div]
          _ ≤ ((2 : ℝ) ^ lam * (E j) ^ (1 / q)) ^ γ :=
            Real.rpow_le_rpow (Real.rpow_nonneg (hE_pos (j + 1)).le _) hlt_rpow hγ_pos.le
          _ = K₂ * (E j) ^ (γ / q) := by
            rw [Real.mul_rpow h2lam_pos.le (Real.rpow_nonneg (hE_pos j).le _),
              ← Real.rpow_mul two_pos.le, ← Real.rpow_mul (hE_pos j).le, one_div_mul_eq_div]
      have hrhs_lower :
          ENNReal.ofReal ((E (j + 1) - E j) / (K₂ * (E j) ^ (γ / q))) ≤
            ∫⁻ s in Set.Ioc (E j) (E (j + 1)), g_s s := by
        have hEj_pos : 0 < (E j) ^ (γ / q) := Real.rpow_pos_of_pos (hE_pos j) _
        have hpt_s : ∀ s ∈ Set.Ioc (E j) (E (j + 1)),
            ENNReal.ofReal (1 / (K₂ * (E j) ^ (γ / q))) ≤ g_s s := by
          intro s hs
          have hs_pos : 0 < s := (hE_pos j).trans hs.1
          have hs_rpow : s ^ (γ / q) ≤ K₂ * (E j) ^ (γ / q) :=
            (Real.rpow_le_rpow hs_pos.le hs.2 hγq_pos.le).trans hEj1_upper
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.rpow_neg hs_pos.le, ← one_div]
          exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hs_pos _) hs_rpow
        calc
          ENNReal.ofReal ((E (j + 1) - E j) / (K₂ * (E j) ^ (γ / q)))
              = ENNReal.ofReal (1 / (K₂ * (E j) ^ (γ / q))) *
                  ENNReal.ofReal (E (j + 1) - E j) := by
            rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr (mul_pos hK₂_pos hEj_pos).le),
              one_div_mul_eq_div]
          _ = ∫⁻ _ in Set.Ioc (E j) (E (j + 1)),
                ENNReal.ofReal (1 / (K₂ * (E j) ^ (γ / q))) := by
            rw [setLIntegral_const, Real.volume_Ioc]
          _ ≤ ∫⁻ s in Set.Ioc (E j) (E (j + 1)), g_s s :=
            setLIntegral_mono' measurableSet_Ioc hpt_s
      refine hlhs_bound.trans ?_
      calc
        ENNReal.ofReal (K₁ * f (σ * x j) / (x j) ^ γ)
            ≤ ENNReal.ofReal ((K₁ * K₂ / C) *
                ((E (j + 1) - E j) / (K₂ * (E j) ^ (γ / q)))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc
            K₁ * f (σ * x j) / (x j) ^ γ = K₁ * (f (σ * x j) / (x j) ^ γ) := by ring
            _ ≤ K₁ * ((1 / C) * ((E (j + 1) - E j) / (E j) ^ (γ / q))) :=
              mul_le_mul_of_nonneg_left hfxj_step hK₁_pos.le
            _ = (K₁ * K₂ / C) * ((E (j + 1) - E j) / (K₂ * (E j) ^ (γ / q))) := by
              field_simp [hC.ne', hK₂_pos.ne']
        _ = ENNReal.ofReal (K₁ * K₂ / C) *
              ENNReal.ofReal ((E (j + 1) - E j) / (K₂ * (E j) ^ (γ / q))) :=
          ENNReal.ofReal_mul (div_nonneg (mul_pos hK₁_pos hK₂_pos).le hC.le)
        _ ≤ ENNReal.ofReal (K₁ * K₂ / C) * ∫⁻ s in Set.Ioc (E j) (E (j + 1)), g_s s :=
          mul_le_mul_of_nonneg_left hrhs_lower bot_le
  have htel : ∀ N : ℕ,
      (∫⁻ ξ in Set.Ioc (m N) (m 0), g_ξ ξ) ≤
        ENNReal.ofReal (K₁ * K₂ / C) * ∫⁻ s in Set.Ioc (E 0) (E N), g_s s := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hm_un : Set.Ioc (m (N + 1)) (m 0) =
          Set.Ioc (m (N + 1)) (m N) ∪ Set.Ioc (m N) (m 0) :=
        (Set.Ioc_union_Ioc_eq_Ioc (hm_anti (Nat.le_succ N)) (hm_anti (Nat.zero_le N))).symm
      have hE_un : Set.Ioc (E 0) (E (N + 1)) =
          Set.Ioc (E 0) (E N) ∪ Set.Ioc (E N) (E (N + 1)) :=
        (Set.Ioc_union_Ioc_eq_Ioc (hE_mono' (Nat.zero_le N)) (hE_mono N)).symm
      rw [hm_un, lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl),
        hE_un, lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl), mul_add,
        add_comm (∫⁻ ξ in Set.Ioc (m (N + 1)) (m N), g_ξ ξ)]
      exact add_le_add ih (hstep_lint N)
  have hgs_lt_top : (∫⁻ s in Set.Ioi (E 0), g_s s) < ⊤ := by
    have hexp : -(γ / q) < -1 := neg_lt_neg ((one_lt_div hq).mpr hqγ)
    have hint := integrableOn_Ioi_rpow_of_lt hexp hE0
    exact (hasFiniteIntegral_iff_ofReal
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
        Real.rpow_nonneg (hE0.trans hs).le _)).mp hint.2
  have hdir : Directed (· ⊆ ·) (fun N : ℕ ↦ Set.Ioc (m N) (m 0)) :=
    Monotone.directed_le fun i j hij ↦ Set.Ioc_subset_Ioc_left (hm_anti hij)
  have hsub_iUnion : Set.Ioo 0 (x 0) ⊆ ⋃ N : ℕ, Set.Ioc (m N) (m 0) := by
    intro ξ hξ
    obtain ⟨N, hN⟩ := (hm_tend.eventually (gt_mem_nhds hξ.1)).exists
    exact Set.mem_iUnion.mpr ⟨N, hN, hξ.2.le⟩
  have hξ_lt_top : (∫⁻ ξ in Set.Ioo 0 (x 0), g_ξ ξ) < ⊤ := by
    have hle : (∫⁻ ξ in Set.Ioo 0 (x 0), g_ξ ξ) ≤
        ENNReal.ofReal (K₁ * K₂ / C) * ∫⁻ s in Set.Ioi (E 0), g_s s := by
      calc
        (∫⁻ ξ in Set.Ioo 0 (x 0), g_ξ ξ)
            ≤ ∫⁻ ξ in ⋃ N : ℕ, Set.Ioc (m N) (m 0), g_ξ ξ := lintegral_mono_set hsub_iUnion
        _ = ⨆ N : ℕ, ∫⁻ ξ in Set.Ioc (m N) (m 0), g_ξ ξ :=
          setLIntegral_iUnion_of_directed g_ξ hdir
        _ ≤ ENNReal.ofReal (K₁ * K₂ / C) * ∫⁻ s in Set.Ioi (E 0), g_s s :=
          iSup_le fun N ↦ (htel N).trans (mul_le_mul_of_nonneg_left
            (lintegral_mono_set fun _ hs ↦ hs.1) bot_le)
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgs_lt_top)
  let h_ξ : ℝ → ℝ := fun ξ ↦ f (σ * ξ) / ξ ^ (1 + γ)
  have hh_cont : ContinuousOn h_ξ (Set.Ioo 0 (x 0)) := by
    have hc1 : ContinuousOn (fun ξ : ℝ ↦ f (σ * ξ)) (Set.Ioo 0 (x 0)) :=
      hf.continuousOn.comp (continuous_const.mul continuous_id').continuousOn
        fun ξ hξ ↦ mul_nonneg hσ.le hξ.1.le
    have hc2 : ContinuousOn (fun ξ : ℝ ↦ ξ ^ (1 + γ)) (Set.Ioo 0 (x 0)) :=
      continuousOn_id.rpow_const fun _ hξ ↦ Or.inl hξ.1.ne'
    exact hc1.div hc2 fun _ hξ ↦ (Real.rpow_pos_of_pos hξ.1 _).ne'
  have hh_int : IntegrableOn h_ξ (Set.Ioo 0 (x 0)) volume :=
    ⟨hh_cont.aestronglyMeasurable measurableSet_Ioo,
      (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioo fun ξ hξ ↦
        div_nonneg (hf.nonneg (mul_nonneg hσ.le hξ.1.le))
          (Real.rpow_nonneg hξ.1.le _))).mpr hξ_lt_top⟩
  have hh_ind : Integrable ((Set.Ioo 0 (x 0)).indicator h_ξ) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hh_int
  have hh_scaled : Integrable
      (fun w : ℝ ↦ (σ ^ (1 + γ))⁻¹ * (Set.Ioo 0 (x 0)).indicator h_ξ (σ⁻¹ * w)) volume :=
    (hh_ind.comp_mul_left' (inv_ne_zero hσ.ne')).const_mul (σ ^ (1 + γ))⁻¹
  have hint_σx0 : IntegrableOn (fun w : ℝ ↦ f w / w ^ (1 + γ)) (Set.Ioo 0 (σ * x 0)) volume := by
    refine (hh_scaled.integrableOn).congr_fun (fun w hw ↦ ?_) measurableSet_Ioo
    have hw_mem : σ⁻¹ * w ∈ Set.Ioo 0 (x 0) :=
      ⟨mul_pos (inv_pos.mpr hσ) hw.1, (inv_mul_lt_iff₀ hσ).mpr hw.2⟩
    dsimp only
    rw [Set.indicator_of_mem hw_mem]
    dsimp [h_ξ]
    rw [mul_inv_cancel_left₀ hσ.ne', Real.mul_rpow (inv_nonneg.mpr hσ.le) hw.1.le,
      Real.inv_rpow hσ.le]
    have hσ_ne : σ ^ (1 + γ) ≠ 0 := (Real.rpow_pos_of_pos hσ _).ne'
    have hw_ne : w ^ (1 + γ) ≠ 0 := (Real.rpow_pos_of_pos hw.1 _).ne'
    field_simp [hσ_ne, hw_ne]
  let δ : ℝ := min (σ * x 0) 1
  have hδ_pos : 0 < δ := lt_min (mul_pos hσ (hx_pos 0)) zero_lt_one
  have hint_δ : IntegrableOn (fun w : ℝ ↦ f w / w ^ (1 + γ)) (Set.Ioo 0 δ) volume :=
    hint_σx0.mono_set (Set.Ioo_subset_Ioo_right (min_le_left _ _))
  have hcpt_δ1 : IntegrableOn (fun w : ℝ ↦ f w / w ^ (1 + γ)) (Set.Icc δ 1) volume := by
    have hcont_Icc : ContinuousOn (fun w : ℝ ↦ f w / w ^ (1 + γ)) (Set.Icc δ 1) :=
      (hf.continuousOn.mono fun w (hw : w ∈ Set.Icc δ 1) ↦ (hδ_pos.trans_le hw.1).le).div
        (continuousOn_id.rpow_const fun _ hw ↦ Or.inl (hδ_pos.trans_le hw.1).ne')
        fun _ hw ↦ (Real.rpow_pos_of_pos (hδ_pos.trans_le hw.1) _).ne'
    exact hcont_Icc.integrableOn_compact isCompact_Icc
  have hint_01 : IntegrableOn (fun w : ℝ ↦ f w / w ^ (1 + γ)) (Set.Ioo 0 1) volume := by
    refine (hint_δ.union hcpt_δ1).mono_set fun w hw ↦ ?_
    rcases lt_or_ge w δ with hwδ | hwδ
    · exact Or.inl ⟨hw.1, hwδ⟩
    · exact Or.inr ⟨hwδ, hw.2.le⟩
  have hlt_01 : (∫⁻ w in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f w / w ^ (1 + γ))) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioo fun w hw ↦
      div_nonneg (hf.nonneg hw.1.le) (Real.rpow_nonneg hw.1.le _))).mp hint_01.2
  rw [hasInfiniteLowerIntegral_iff]
  exact hlt_01.ne

end DyadicEngine

/-! ### 4. Lower-Limit and Positive-at-Zero Blow-Up Helpers -/

section LowerLimitAndPosZero

private lemma lintegral_Ioo_rpow_eq_top_of_le {a c : ℝ} (ha : a ≤ -1) (hc : 0 < c) :
    (∫⁻ x in Set.Ioo (0 : ℝ) c, ENNReal.ofReal (x ^ a)) = ⊤ := by
  by_contra hlt
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ a) (Set.Ioo (0 : ℝ) c) :=
    continuousOn_id.rpow_const fun _ hx ↦ Or.inl hx.1.ne'
  exact ha.not_gt ((intervalIntegral.integrableOn_Ioo_rpow_iff hc).mp
    ⟨hcont.aestronglyMeasurable measurableSet_Ioo,
      (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hx ↦
        Real.rpow_nonneg hx.1.le a)).mpr (lt_top_iff_ne_top.mpr hlt)⟩)

private lemma tendsto_div_rpow_nhdsGT_zero_atTop_of_pos_zero {p μ : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) (hf0 : 0 < f 0) (hμ : 0 < μ) :
    Tendsto (fun r : ℝ ↦ f r / r ^ μ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hinv : Tendsto (fun r : ℝ ↦ (r⁻¹) ^ μ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    (tendsto_rpow_atTop hμ).comp tendsto_inv_nhdsGT_zero
  have hmul : Tendsto (fun r : ℝ ↦ f 0 * (r⁻¹) ^ μ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    Tendsto.const_mul_atTop hf0 hinv
  refine tendsto_atTop_mono' _ ?_ hmul
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr_pos : 0 < r := Set.mem_Ioi.mp hr
  have hf_ge : f 0 ≤ f r := hf.monotoneOn le_rfl hr_pos.le hr_pos.le
  rw [Real.inv_rpow hr_pos.le, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hf_ge (Real.rpow_nonneg hr_pos.le μ)

/-- If $\mu < \gamma$ and $\lim_{r \to 0^+} f(r) / r^\mu = +\infty$, then
`HasInfiniteLowerIntegral γ f` holds. -/
lemma hasInfiniteLowerIntegral_of_tendsto_div_rpow_atTop {μ γ : ℝ} {f : ℝ → ℝ}
    (hμ : μ < γ)
    (htend : Tendsto (fun r : ℝ ↦ f r / r ^ μ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) :
    HasInfiniteLowerIntegral γ f := by
  have hev : {r : ℝ | 1 ≤ f r / r ^ μ} ∈ nhdsWithin 0 (Set.Ioi 0) :=
    htend.eventually_ge_atTop 1
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let δ : ℝ := min ε 1
  have hδ_pos : 0 < δ := lt_min hε_pos zero_lt_one
  have hmono_δ : (∫⁻ r in Set.Ioo 0 δ, ENNReal.ofReal (r ^ (μ - (1 + γ)))) ≤
      ∫⁻ r in Set.Ioo 0 δ, ENNReal.ofReal (f r / r ^ (1 + γ)) := by
    refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
    have hr_mem : r ∈ Metric.ball (0 : ℝ) ε ∩ Set.Ioi 0 := by
      refine ⟨?_, hr.1⟩
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hr.1]
      exact hr.2.trans_le (min_le_left ε 1)
    have h1 : 1 ≤ f r / r ^ μ := hε hr_mem
    have hfr : r ^ μ ≤ f r := by
      rwa [le_div_iff₀ (Real.rpow_pos_of_pos hr.1 μ), one_mul] at h1
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_sub hr.1]
    exact div_le_div_of_nonneg_right hfr (Real.rpow_nonneg hr.1.le (1 + γ))
  have htop_δ : (∫⁻ r in Set.Ioo 0 δ, ENNReal.ofReal (r ^ (μ - (1 + γ)))) = ⊤ :=
    lintegral_Ioo_rpow_eq_top_of_le (by linarith) hδ_pos
  have hmono_01 : (∫⁻ r in Set.Ioo 0 δ, ENNReal.ofReal (f r / r ^ (1 + γ))) ≤
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f r / r ^ (1 + γ)) :=
    lintegral_mono_set (Set.Ioo_subset_Ioo_right (min_le_right ε 1))
  rw [hasInfiniteLowerIntegral_iff, ← top_le_iff]
  exact htop_δ ▸ hmono_δ.trans hmono_01

/-- If $f$ is an admissible nonlinearity with $f(0) > 0$ and $\gamma > 0$, then
`HasInfiniteLowerIntegral γ f` holds. -/
lemma hasInfiniteLowerIntegral_of_pos_zero {p γ : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) (hf0 : 0 < f 0) (hγ : 0 < γ) :
    HasInfiniteLowerIntegral γ f :=
  hasInfiniteLowerIntegral_of_tendsto_div_rpow_atTop (half_lt_self hγ)
    (tendsto_div_rpow_nhdsGT_zero_atTop_of_pos_zero hf hf0 (half_pos hγ))

/-- If $f$ is an admissible nonlinearity with $f(0) > 0$, $p > 0$, and $1 - m / n > 0$, then
`HasSubcriticalLowerLimit n m p f` holds. -/
lemma hasSubcriticalLowerLimit_of_pos_zero {n m : ℕ} {p : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) (hf0 : 0 < f 0) (hp : 0 < p)
    (hsub : 0 < 1 - (m : ℝ) / n) :
    HasSubcriticalLowerLimit n m p f := by
  have hlim_pos : 0 < p / (1 - (m : ℝ) / n) := div_pos hp hsub
  exact hasSubcriticalLowerLimit_iff.mpr
    ⟨(p / (1 - (m : ℝ) / n)) / 2, half_lt_self hlim_pos,
      tendsto_div_rpow_nhdsGT_zero_atTop_of_pos_zero hf hf0 (half_pos hlim_pos)⟩

/-- When $p > 0$, $a$ is an admissible Carathéodory operator, and $f$ is an admissible
nonlinearity with $f(0) > 0$, no global weak solution of the evolution inequality can be trivial
on $\mathbb{R}_+^{n+1}$. -/
theorem not_isGlobalWeakSolution_of_isTrivialOnHalfSpace_of_pos_zero
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hp : 0 < p) (ha : IsAdmissibleOperator n m A p a)
    (hf : IsAdmissibleNonlinearity p f) (hf0 : 0 < f 0)
    (htriv : IsTrivialOnHalfSpace n u) :
    ¬ IsGlobalWeakSolution n k m p a uInit f u := by
  intro hu
  rcases isGlobalWeakSolution_iff.mp hu with ⟨_, _, huf, hineq⟩
  let ψs : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.smoothTransition (2 - ‖x‖ ^ 2)
  let ψt : ℝ → ℝ := fun t ↦ Real.smoothTransition (t - 1) * Real.smoothTransition (4 - t)
  let φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦ ψs z.1 * ψt z.2
  have hψs_cd : ContDiff ℝ (⊤ : ℕ∞) ψs :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hψt_cd : ContDiff ℝ (⊤ : ℕ∞) ψt :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    (hψs_cd.comp contDiff_fst).mul (hψt_cd.comp contDiff_snd)
  have hφ_supp : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 2).prod
        (isCompact_Icc (a := (1 : ℝ)) (b := 4))) fun z hz ↦ ?_
    have hz_ne : ψs z.1 * ψt z.2 ≠ 0 := Function.mem_support.mp hz
    have hψs_ne : ψs z.1 ≠ 0 := left_ne_zero_of_mul hz_ne
    have hψt_ne : ψt z.2 ≠ 0 := right_ne_zero_of_mul hz_ne
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      by_contra! hx_gt
      have hsq : 4 < ‖z.1‖ ^ 2 := by nlinarith [norm_nonneg z.1]
      exact hψs_ne (Real.smoothTransition.zero_of_nonpos (by linarith))
    · by_contra! ht_lt
      exact (left_ne_zero_of_mul hψt_ne) (Real.smoothTransition.zero_of_nonpos (by linarith))
    · by_contra! ht_gt
      exact (right_ne_zero_of_mul hψt_ne) (Real.smoothTransition.zero_of_nonpos (by linarith))
  have hφ_nn : ∀ z, 0 ≤ φ z := fun z ↦
    mul_nonneg (Real.smoothTransition.nonneg _)
      (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
  have hψt_ev0 : ψt =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds zero_lt_one] with t ht
    dsimp [ψt]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith [Set.mem_Iio.mp ht]), zero_mul]
  have hinit_zero : ∀ (i : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      timeIteratedDeriv i φ (x, 0) = 0 := by
    intro i x
    rw [show φ = fun w ↦ ψs w.1 * ψt w.2 from rfl, timeIteratedDeriv_mul_sep,
      hψt_ev0.iteratedDeriv_eq i, iteratedDeriv_const]
    cases i <;> simp
  have hint_init : (∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin k,
      (-1 : ℝ) ^ (i : ℕ) * uInit ⟨k - 1 - (i : ℕ), by omega⟩ x *
        timeIteratedDeriv (i : ℕ) φ (x, 0)) = 0 := by
    simp [hinit_zero]
  have hint_time : (∫ z in upperHalfSpace n, (-1 : ℝ) ^ k * u z * timeIteratedDeriv k φ z) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [isTrivialOnHalfSpace_iff.mp htriv] with z hz
    change (-1 : ℝ) ^ k * u z * timeIteratedDeriv k φ z = 0
    have huz : u z = 0 := hz
    simp [huz]
  have hint_space : (∫ z in upperHalfSpace n,
      ∑ α ∈ multiIndexFinset n m, (-1 : ℝ) ^ m * a α z (u z) * spatialMultiDeriv α φ z) = 0 := by
    have hae_α : ∀ α ∈ multiIndexFinset n m,
        ∀ᵐ z ∂(volume.restrict (upperHalfSpace n)), a α z (u z) = 0 := by
      intro α hα
      rcases isAdmissibleOperator_iff.mp ha α hα with ⟨_, _, hbound⟩
      filter_upwards [hbound, isTrivialOnHalfSpace_iff.mp htriv] with z hz_b hz_u
      have huz : u z = 0 := hz_u
      have h0 : |a α z (u z)| ≤ 0 := by
        calc
          |a α z (u z)| ≤ A * |u z| ^ p := hz_b (u z)
          _ = 0 := by rw [huz, abs_zero, Real.zero_rpow hp.ne', mul_zero]
      exact abs_nonpos_iff.mp h0
    have hae_all : ∀ᵐ z ∂(volume.restrict (upperHalfSpace n)),
        ∀ α ∈ multiIndexFinset n m, a α z (u z) = 0 :=
      (ae_ball_iff (multiIndexFinset n m).countable_toSet).mpr hae_α
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae_all] with z hz
    exact Finset.sum_eq_zero fun α hα ↦ by simp [hz α hα]
  let K : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Set.Ioo (2 : ℝ) 3
  have hK_meas : MeasurableSet K := measurableSet_ball.prod measurableSet_Ioo
  have hK_sub : K ⊆ upperHalfSpace n := fun _ hz ↦ mem_upperHalfSpace.mpr (by linarith [hz.2.1])
  have hK_vol_pos : 0 < (volume K).toReal := by
    have hvol : volume K =
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) * ENNReal.ofReal 1 := by
      dsimp [K]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
      norm_num
    rw [hvol, ENNReal.ofReal_one, mul_one]
    exact ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hφ_one_on_K : ∀ z ∈ K, φ z = 1 := by
    intro z ⟨hx, ht1, ht2⟩
    rw [mem_ball_zero_iff] at hx
    have hsq : ‖z.1‖ ^ 2 < 1 := by nlinarith [norm_nonneg z.1]
    dsimp [φ, ψs, ψt]
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), mul_one, mul_one]
  have hint_rhs_pos : 0 < ∫ z in upperHalfSpace n, f |u z| * φ z := by
    have hint_K_le : (∫ z in K, f |u z| * φ z) ≤ ∫ z in upperHalfSpace n, f |u z| * φ z :=
      setIntegral_mono_set
        (huf.integrableOn_mul_of_hasCompactSupport hφ_cd.continuous hφ_supp)
        (Filter.Eventually.of_forall fun z ↦ mul_nonneg (hf.nonneg (abs_nonneg _)) (hφ_nn z))
        (Filter.Eventually.of_forall hK_sub)
    have hint_K_eq : (∫ z in K, f |u z| * φ z) = (volume K).toReal * f 0 := by
      have hae_K : (fun z ↦ f |u z| * φ z) =ᵐ[volume.restrict K] fun _ ↦ f 0 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hK_sub
          (isTrivialOnHalfSpace_iff.mp htriv), ae_restrict_mem hK_meas] with z hz_u hz_K
        have huz : u z = 0 := hz_u
        rw [huz, abs_zero, hφ_one_on_K z hz_K, mul_one]
      rw [integral_congr_ae hae_K, setIntegral_const, Measure.real_def, smul_eq_mul]
    linarith [mul_pos hK_vol_pos hf0]
  have hw := hineq φ hφ_cd hφ_supp hφ_nn
  linarith [hint_time, hint_space, hint_init, hint_rhs_pos]

end LowerLimitAndPosZero

end Papers.arxiv_2309_00574
