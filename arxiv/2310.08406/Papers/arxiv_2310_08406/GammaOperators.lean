module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Numair Sani, Atalanti A. Mastakouri,
   "Tightening Bounds on Probabilities of Causation By Merging Datasets", arXiv:2310.08406 (v1),
   https://arxiv.org/abs/2310.08406. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08406.FreeParameterBounds

/-!
# Behavior of Max Operators in $\Gamma$ and Universal Lower Bound

This module formalizes Appendix Lemmas 7--15 (`lem:max-operator-gamma-0` through
`lem:max-operarot-simultaneous-open`) and their accompanying remarks, together with the
universal lower bound $\max(\sum_i \Phi_i, p^T_{11} + p^T_{10} - 1 + \sum_i \Theta_i) \le
\Gamma(z)$ over compatible conditional distributions in `arXiv:2310.08406v1`.

## Main declarations

- `gamma_y0_nonneg_iff` (`lem:max-operator-gamma-0`),
  `gamma_y0_lowerSum_ge_thresh` (`lem:max-operator-gamma-0-positive`),
  `gamma_y0_max_eq_self_of_ge`
- `gamma_y0_sumLo_lt_thresh` (`lem:gamma-0-lower-side-px`),
  `gamma_y0_pT11_le_thresh` (`lem:gamma-0-lower-side-1-minus-px`),
  `gamma_y0_max_eq_zero_of_le`, `gamma_y0_thresh_lt_sumHi` (`lem:gamma-0-middle`)
- `gamma_succ_nonneg_iff` (`lem:max-operator-gamma-i`),
  `gamma_succ_one_le_thresh` (`lem:max-operator-gamma-i-positive`),
  `gamma_succ_max_eq_self_of_ge`, `gamma_succ_pEi_div_lt_thresh` (`lem:max-operator-gamma-i-0-1`),
  `gamma_succ_thresh_le_zero` (`lem:max-operator-gamma-i-0-2`),
  `gamma_succ_max_eq_zero_of_le`
- `exists_compatible_gamma_all_nonneg_iff` (`lem:max-operarot-simultaneous-open`)
- `max_phi_theta_le_gammaOfCond`, `convexInterpExists`

## Source correspondence

- `Appendix/appendix_main.tex`: Subsection `Behavior of Max Operators in \Gamma` (L295--415).

## Formalization Notes

None for the formalized statements; in the TeX statement of `\label{lem:max-operator-gamma-i-0-1}`
(L391) and its follow-up line (L407), isolated occurrences of $p^E_{11}$ are typographical
slips for general $p^E_{1i}$ (proved here for all indices).
-/

namespace Papers.arxiv_2310_08406

public section

section GammaTermZeroLemmas

/-- **Lemma (`lem:max-operator-gamma-0`)**: assuming $q_x > 1 - q_x$, $q_x < 1$, and $p_{y_0} > 0$,
the $Y = 0$ argument in $\Gamma$ is $\ge 0$ iff $\sum_{n=1}^N p_{y_n} z(1, n)$ reaches the
threshold $p_{y_0}(1 - q_x - p^E_{10}) / (q_x - (1 - q_x)) + p^T_{11}$. -/
theorem gamma_y0_nonneg_iff {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z : Bool → Fin (N + 1) → ℝ}
    (hq_gt : 1 - qx < qx) (hq1 : qx < 1) (hpy0 : 0 < py 0)
    (hz : IsRrefSolution N qx py pT11 pE z) :
    0 ≤ z true 0 - (1 - z false 0) ↔
      py 0 * ((1 - qx) - pE 0) / (qx - (1 - qx)) + pT11 ≤
        ∑ n : Fin N, py n.succ * z true n.succ := by
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  have hd : 0 < qx - (1 - qx) := sub_pos.mpr hq_gt
  rw [gamma_y0_eq_freeParam (ne_of_gt h1qx) (ne_of_gt hpy0) hz]
  set W : ℝ := ∑ n : Fin N, py n.succ * z true n.succ
  have hident : (1 - qx) * py 0 *
      ((pE 0 - (1 - qx)) / (1 - qx) + ((W - pT11) / py 0) * (qx / (1 - qx) - 1)) =
      (qx - (1 - qx)) * (W - (py 0 * ((1 - qx) - pE 0) / (qx - (1 - qx)) + pT11)) := by
    field_simp [ne_of_gt h1qx, ne_of_gt hpy0, ne_of_gt hd]
    ring
  have hpos : 0 < (1 - qx) * py 0 := mul_pos h1qx hpy0
  constructor
  · intro h
    have hm := mul_nonneg hpos.le h
    rw [hident] at hm
    have hdiff : 0 ≤ W - (py 0 * ((1 - qx) - pE 0) / (qx - (1 - qx)) + pT11) :=
      nonneg_of_mul_nonneg_right hm hd
    linarith
  · intro h
    have hdiff : 0 ≤ W - (py 0 * ((1 - qx) - pE 0) / (qx - (1 - qx)) + pT11) := sub_nonneg.mpr h
    have hm := mul_nonneg hd.le hdiff
    rw [← hident] at hm
    exact nonneg_of_mul_nonneg_right hm hpos

/-- **Lemma (`lem:max-operator-gamma-0-positive`)**: if $q_x > 1 - q_x$, $p_{y_0} \ge 0$, and
$p^E_{10} \ge q_x$, then $p^T_{11} - p_{y_0} \ge p_{y_0}(1 - q_x - p^E_{10}) / (q_x - (1 - q_x)) +
p^T_{11}$. -/
theorem gamma_y0_lowerSum_ge_thresh {qx py0 pT11 pE0 : ℝ}
    (hq_gt : 1 - qx < qx) (hpy0 : 0 ≤ py0) (hpE : qx ≤ pE0) :
    py0 * ((1 - qx) - pE0) / (qx - (1 - qx)) + pT11 ≤ pT11 - py0 := by
  have hd : 0 < qx - (1 - qx) := sub_pos.mpr hq_gt
  have hle : ((1 - qx) - pE0) / (qx - (1 - qx)) ≤ -1 := by
    rw [div_le_iff₀ hd]
    linarith
  have hm := mul_le_mul_of_nonneg_left hle hpy0
  have heq : py0 * ((1 - qx) - pE0) / (qx - (1 - qx)) =
      py0 * (((1 - qx) - pE0) / (qx - (1 - qx))) := by ring
  linarith

/-- Remark following `lem:max-operator-gamma-0-positive`: when $q_x > 1 - q_x$ and
$p^E_{10} \ge \max(1 - q_x, q_x)$, every compatible distribution has
$\max(0, z(1, 0) - (1 - z(0, 0))) = z(1, 0) - (1 - z(0, 0))$. -/
theorem gamma_y0_max_eq_self_of_ge {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z : Bool → Fin (N + 1) → ℝ}
    (hq_gt : 1 - qx < qx) (hq1 : qx < 1) (hpy0 : 0 < py 0)
    (hpE : max (1 - qx) qx ≤ pE 0)
    (hz : IsCompatibleCond N qx py pT10 pT11 pE z) :
    max 0 (z true 0 - (1 - z false 0)) = z true 0 - (1 - z false 0) := by
  have hq0 : 0 < qx := by linarith
  have hcompat := compatibility_identity hz
  have hv := freeParamValid_of_isCompatibleCond hq0 hq1 hpy0 hz
  rw [freeParamValid_iff, freeParamSumBounds_iff] at hv
  have hr : IsRrefSolution N qx py pT11 pE z := by
    rw [isCompatibleCond_iff] at hz
    exact (marginal_system_iff_isRrefSolution (ne_of_gt (sub_pos.mpr hq1))
      (ne_of_gt hpy0) hcompat z).mp hz.2
  have hge : pT11 - py 0 ≤ ∑ n : Fin N, py n.succ * z true n.succ :=
    (le_max_right _ _).trans hv.1.1
  have hth := gamma_y0_lowerSum_ge_thresh (pT11 := pT11) hq_gt hpy0.le
    ((le_max_right _ _).trans hpE)
  exact max_eq_right ((gamma_y0_nonneg_iff hq_gt hq1 hpy0 hr).mpr (hth.trans hge))

/-- **Lemma (`lem:gamma-0-lower-side-px`)**: assuming $q_x > 1 - q_x$, $0 < q_x < 1$,
$p_{y_0} > 0$, and $p^E_{10} < q_x$, the lower sum bound lies strictly below the threshold. -/
theorem gamma_y0_sumLo_lt_thresh {qx py0 pT11 pE0 : ℝ}
    (hq_gt : 1 - qx < qx) (hq0 : 0 < qx) (hq1 : qx < 1) (hpy0 : 0 < py0) (hpE : pE0 < qx) :
    (pT11 * qx - pE0 * py0) / qx < py0 * ((1 - qx) - pE0) / (qx - (1 - qx)) + pT11 := by
  have hd : 0 < qx - (1 - qx) := sub_pos.mpr hq_gt
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  have hdiff : (py0 * ((1 - qx) - pE0) / (qx - (1 - qx)) + pT11) -
      (pT11 * qx - pE0 * py0) / qx =
      py0 * (1 - qx) * (qx - pE0) / (qx * (qx - (1 - qx))) := by
    field_simp [ne_of_gt hq0, ne_of_gt hd]
    ring
  have hpos : 0 < py0 * (1 - qx) * (qx - pE0) / (qx * (qx - (1 - qx))) :=
    div_pos (mul_pos (mul_pos hpy0 h1qx) (sub_pos.mpr hpE)) (mul_pos hq0 hd)
  linarith

/-- **Lemma (`lem:gamma-0-lower-side-1-minus-px`)**: if $q_x > 1 - q_x$, $p_{y_0} \ge 0$, and
$p^E_{10} \le 1 - q_x$, then $p^T_{11} \le p_{y_0}(1 - q_x - p^E_{10}) / (q_x - (1 - q_x)) +
p^T_{11}$. -/
theorem gamma_y0_pT11_le_thresh {qx py0 pT11 pE0 : ℝ}
    (hq_gt : 1 - qx < qx) (hpy0 : 0 ≤ py0) (hpE : pE0 ≤ 1 - qx) :
    pT11 ≤ py0 * ((1 - qx) - pE0) / (qx - (1 - qx)) + pT11 := by
  have hd : 0 < qx - (1 - qx) := sub_pos.mpr hq_gt
  have hnn : 0 ≤ py0 * ((1 - qx) - pE0) / (qx - (1 - qx)) :=
    div_nonneg (mul_nonneg hpy0 (sub_nonneg.mpr hpE)) hd.le
  linarith

/-- Remark following `lem:gamma-0-lower-side-1-minus-px`: when $q_x > 1 - q_x$ and
$p^E_{10} \le \min(1 - q_x, q_x)$, every compatible distribution satisfies
$\max(0, z(1, 0) - (1 - z(0, 0))) = 0$. -/
theorem gamma_y0_max_eq_zero_of_le {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z : Bool → Fin (N + 1) → ℝ}
    (hq_gt : 1 - qx < qx) (hq1 : qx < 1) (hpy0 : 0 < py 0)
    (hpE : pE 0 ≤ min (1 - qx) qx)
    (hz : IsCompatibleCond N qx py pT10 pT11 pE z) :
    max 0 (z true 0 - (1 - z false 0)) = 0 := by
  have hq0 : 0 < qx := by linarith
  have hcompat := compatibility_identity hz
  have hv := freeParamValid_of_isCompatibleCond hq0 hq1 hpy0 hz
  rw [freeParamValid_iff, freeParamSumBounds_iff] at hv
  have hr : IsRrefSolution N qx py pT11 pE z := by
    rw [isCompatibleCond_iff] at hz
    exact (marginal_system_iff_isRrefSolution (ne_of_gt (sub_pos.mpr hq1))
      (ne_of_gt hpy0) hcompat z).mp hz.2
  have hle_pT11 : ∑ n : Fin N, py n.succ * z true n.succ ≤ pT11 :=
    hv.1.2.trans (min_le_right _ _)
  have hnot : ¬ (0 < z true 0 - (1 - z false 0)) := by
    intro hlt
    have hge := (gamma_y0_nonneg_iff hq_gt hq1 hpy0 hr).mp hlt.le
    have hpE_le : pE 0 ≤ 1 - qx := hpE.trans (min_le_left _ _)
    by_cases heq : pE 0 = 1 - qx
    · rw [heq, sub_self, mul_zero, zero_div, zero_add] at hge
      have hw_eq : ∑ n : Fin N, py n.succ * z true n.succ = pT11 := le_antisymm hle_pT11 hge
      have harg : z true 0 - (1 - z false 0) = 0 := by
        rw [gamma_y0_eq_freeParam (ne_of_gt (sub_pos.mpr hq1)) (ne_of_gt hpy0) hr, heq, hw_eq]
        simp
      linarith
    · have hsub : 0 < (1 - qx) - pE 0 := sub_pos.mpr (lt_of_le_of_ne hpE_le heq)
      have hpos : 0 < py 0 * ((1 - qx) - pE 0) / (qx - (1 - qx)) :=
        div_pos (mul_pos hpy0 hsub) (sub_pos.mpr hq_gt)
      linarith
  exact max_eq_left (not_lt.mp hnot)

/-- **Lemma (`lem:gamma-0-middle`)**: assuming $q_x > 1 - q_x$, $0 < q_x < 1$, $p_{y_0} > 0$,
and $1 - q_x < p^E_{10}$, the threshold lies strictly below the upper sum bound. -/
theorem gamma_y0_thresh_lt_sumHi {qx py0 pT11 pE0 : ℝ}
    (hq_gt : 1 - qx < qx) (hq0 : 0 < qx) (hq1 : qx < 1) (hpy0 : 0 < py0) (hpE : 1 - qx < pE0) :
    py0 * ((1 - qx) - pE0) / (qx - (1 - qx)) + pT11 <
      ((1 - qx) * py0 + pT11 * qx - pE0 * py0) / qx := by
  have hd : 0 < qx - (1 - qx) := sub_pos.mpr hq_gt
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  have hdiff : ((1 - qx) * py0 + pT11 * qx - pE0 * py0) / qx -
      (py0 * ((1 - qx) - pE0) / (qx - (1 - qx)) + pT11) =
      py0 * (pE0 - (1 - qx)) * (1 - qx) / (qx * (qx - (1 - qx))) := by
    field_simp [ne_of_gt hq0, ne_of_gt hd]
    ring
  have hpos : 0 < py0 * (pE0 - (1 - qx)) * (1 - qx) / (qx * (qx - (1 - qx))) :=
    div_pos (mul_pos (mul_pos hpy0 (sub_pos.mpr hpE)) h1qx) (mul_pos hq0 hd)
  linarith

end GammaTermZeroLemmas

section GammaTermSuccLemmas

/-- **Lemma (`lem:max-operator-gamma-i`)**: assuming $q_x > 1 - q_x$ and $q_x < 1$, the
$Y = n + 1$ argument in $\Gamma$ is $\ge 0$ iff $z(1, n + 1) \le (p^E_{1, n+1} - (1 - q_x)) /
(q_x - (1 - q_x))$. -/
theorem gamma_succ_nonneg_iff {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z : Bool → Fin (N + 1) → ℝ}
    (hq_gt : 1 - qx < qx) (hq1 : qx < 1) (hz : IsRrefSolution N qx py pT11 pE z) (n : Fin N) :
    0 ≤ z true n.succ - (1 - z false n.succ) ↔
      z true n.succ ≤ (pE n.succ - (1 - qx)) / (qx - (1 - qx)) := by
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  have hd : 0 < qx - (1 - qx) := sub_pos.mpr hq_gt
  rw [gamma_succ_eq_freeParam (ne_of_gt h1qx) hz n]
  have hident : (1 - qx) * (z true n.succ * (1 - qx / (1 - qx)) +
      (pE n.succ - (1 - qx)) / (1 - qx)) =
      (qx - (1 - qx)) * ((pE n.succ - (1 - qx)) / (qx - (1 - qx)) - z true n.succ) := by
    field_simp [ne_of_gt h1qx, ne_of_gt hd]
    ring
  constructor
  · intro h
    have hm := mul_nonneg h1qx.le h
    rw [hident] at hm
    have hdiff : 0 ≤ (pE n.succ - (1 - qx)) / (qx - (1 - qx)) - z true n.succ :=
      nonneg_of_mul_nonneg_right hm hd
    linarith
  · intro h
    have hdiff : 0 ≤ (pE n.succ - (1 - qx)) / (qx - (1 - qx)) - z true n.succ := sub_nonneg.mpr h
    have hm := mul_nonneg hd.le hdiff
    rw [← hident] at hm
    exact nonneg_of_mul_nonneg_right hm h1qx

/-- **Lemma (`lem:max-operator-gamma-i-positive`)**: if $q_x > 1 - q_x$ and $p^E_{1i} \ge q_x$,
then $1 \le (p^E_{1i} - (1 - q_x)) / (q_x - (1 - q_x))$. -/
theorem gamma_succ_one_le_thresh {qx pEi : ℝ} (hq_gt : 1 - qx < qx) (hpE : qx ≤ pEi) :
    1 ≤ (pEi - (1 - qx)) / (qx - (1 - qx)) := by
  have hd : 0 < qx - (1 - qx) := sub_pos.mpr hq_gt
  rw [le_div_iff₀ hd]
  linarith

/-- Remark following `lem:max-operator-gamma-i-positive`: when $q_x > 1 - q_x$ and
$p^E_{1, n+1} \ge \max(1 - q_x, q_x)$, every compatible distribution has
$\max(0, z(1, n + 1) - (1 - z(0, n + 1))) = z(1, n + 1) - (1 - z(0, n + 1))$. -/
theorem gamma_succ_max_eq_self_of_ge {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z : Bool → Fin (N + 1) → ℝ}
    (hq_gt : 1 - qx < qx) (hq1 : qx < 1) (hpy0 : 0 < py 0)
    {n : Fin N} (hpE : max (1 - qx) qx ≤ pE n.succ)
    (hz : IsCompatibleCond N qx py pT10 pT11 pE z) :
    max 0 (z true n.succ - (1 - z false n.succ)) = z true n.succ - (1 - z false n.succ) := by
  have hcompat := compatibility_identity hz
  rw [isCompatibleCond_iff] at hz
  have hz01 := hz.1
  have hr : IsRrefSolution N qx py pT11 pE z :=
    (marginal_system_iff_isRrefSolution (ne_of_gt (sub_pos.mpr hq1))
      (ne_of_gt hpy0) hcompat z).mp hz.2
  have hth := gamma_succ_one_le_thresh hq_gt ((le_max_right _ _).trans hpE)
  exact max_eq_right ((gamma_succ_nonneg_iff hq_gt hq1 hr n).mpr ((hz01 true n.succ).2.trans hth))

/-- **Lemma (`lem:max-operator-gamma-i-0-1`)**: assuming $q_x > 1 - q_x$, $0 < q_x < 1$, and
$p^E_{1i} < q_x$, we have $(p^E_{1i} - (1 - q_x)) / (q_x - (1 - q_x)) < p^E_{1i} / q_x$. -/
theorem gamma_succ_pEi_div_lt_thresh {qx pEi : ℝ}
    (hq_gt : 1 - qx < qx) (hq0 : 0 < qx) (hq1 : qx < 1) (hpE : pEi < qx) :
    (pEi - (1 - qx)) / (qx - (1 - qx)) < pEi / qx := by
  have hd : 0 < qx - (1 - qx) := sub_pos.mpr hq_gt
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  have hdiff : pEi / qx - (pEi - (1 - qx)) / (qx - (1 - qx)) =
      (1 - qx) * (qx - pEi) / (qx * (qx - (1 - qx))) := by
    field_simp [ne_of_gt hq0, ne_of_gt hd]
    ring
  have hpos : 0 < (1 - qx) * (qx - pEi) / (qx * (qx - (1 - qx))) :=
    div_pos (mul_pos h1qx (sub_pos.mpr hpE)) (mul_pos hq0 hd)
  linarith

/-- Lower middle inequality (`Appendix/appendix_main.tex`, L407): for $q_x > 1 - q_x$,
$q_x < 1$, and $1 - q_x < p^E_{1i}$, $(p^E_{1i} - (1 - q_x)) / q_x <
(p^E_{1i} - (1 - q_x)) / (q_x - (1 - q_x))$. -/
theorem gamma_succ_indivLo_lt_thresh {qx pEi : ℝ}
    (hq_gt : 1 - qx < qx) (hq1 : qx < 1) (hpE : 1 - qx < pEi) :
    (pEi - (1 - qx)) / qx < (pEi - (1 - qx)) / (qx - (1 - qx)) := by
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  have hd : 0 < qx - (1 - qx) := sub_pos.mpr hq_gt
  have hq0 : 0 < qx := by linarith
  have hdiff : (pEi - (1 - qx)) / (qx - (1 - qx)) - (pEi - (1 - qx)) / qx =
      (pEi - (1 - qx)) * (1 - qx) / (qx * (qx - (1 - qx))) := by
    field_simp [ne_of_gt hq0, ne_of_gt hd]
    ring
  have hpos : 0 < (pEi - (1 - qx)) * (1 - qx) / (qx * (qx - (1 - qx))) :=
    div_pos (mul_pos (sub_pos.mpr hpE) h1qx) (mul_pos hq0 hd)
  linarith

/-- **Lemma (`lem:max-operator-gamma-i-0-2`)**: if $q_x > 1 - q_x$ and $p^E_{1i} \le 1 - q_x$,
then $(p^E_{1i} - (1 - q_x)) / (q_x - (1 - q_x)) \le 0$. -/
theorem gamma_succ_thresh_le_zero {qx pEi : ℝ} (hq_gt : 1 - qx < qx) (hpE : pEi ≤ 1 - qx) :
    (pEi - (1 - qx)) / (qx - (1 - qx)) ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpE) (sub_pos.mpr hq_gt).le

/-- Remark following `lem:max-operator-gamma-i-0-2`: when $q_x > 1 - q_x$ and
$p^E_{1, n+1} \le \min(1 - q_x, q_x)$, every compatible distribution has
$\max(0, z(1, n + 1) - (1 - z(0, n + 1))) = 0$. -/
theorem gamma_succ_max_eq_zero_of_le {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z : Bool → Fin (N + 1) → ℝ}
    (hq_gt : 1 - qx < qx) (hq1 : qx < 1) (hpy0 : 0 < py 0)
    {n : Fin N} (hpE : pE n.succ ≤ min (1 - qx) qx)
    (hz : IsCompatibleCond N qx py pT10 pT11 pE z) :
    max 0 (z true n.succ - (1 - z false n.succ)) = 0 := by
  have hcompat := compatibility_identity hz
  rw [isCompatibleCond_iff] at hz
  have hz01 := hz.1
  have hr : IsRrefSolution N qx py pT11 pE z :=
    (marginal_system_iff_isRrefSolution (ne_of_gt (sub_pos.mpr hq1))
      (ne_of_gt hpy0) hcompat z).mp hz.2
  have hle : z true n.succ - (1 - z false n.succ) ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have hle_th := (gamma_succ_nonneg_iff hq_gt hq1 hr n).mp hgt.le
    have hle0 := gamma_succ_thresh_le_zero hq_gt (hpE.trans (min_le_left _ _))
    have hz0 : z true n.succ = 0 := le_antisymm (hle_th.trans hle0) (hz01 true n.succ).1
    have hpE_eq : pE n.succ = 1 - qx := by
      have hd : 0 < qx - (1 - qx) := sub_pos.mpr hq_gt
      have h0 : 0 ≤ (pE n.succ - (1 - qx)) / (qx - (1 - qx)) := hz0 ▸ hle_th
      linarith [(div_nonneg_iff.mp h0).elim (fun a ↦ a.1) (fun a ↦ by linarith),
        hpE.trans (min_le_left _ _)]
    have harg : z true n.succ - (1 - z false n.succ) = 0 := by
      rw [gamma_succ_eq_freeParam (ne_of_gt (sub_pos.mpr hq1)) hr n, hz0, hpE_eq]
      simp
    linarith
  exact max_eq_left hle

end GammaTermSuccLemmas

section SimultaneousOpenAndLowerBound

/-- Linear convex interpolation of bounded weights `l ≤ u` to match any intermediate weighted sum
`∑ py n.succ * l n ≤ T ≤ ∑ py n.succ * u n`. -/
lemma convexInterpExists {N : ℕ} (py : Fin (N + 1) → ℝ)
    (l u : Fin N → ℝ) (hl : ∀ n, l n ≤ u n)
    (T : ℝ) (hTl : ∑ n : Fin N, py n.succ * l n ≤ T)
    (hTu : T ≤ ∑ n : Fin N, py n.succ * u n) :
    ∃ w : Fin N → ℝ, (∀ n, l n ≤ w n ∧ w n ≤ u n) ∧
      (∑ n : Fin N, py n.succ * w n = T) := by
  set Sl : ℝ := ∑ n : Fin N, py n.succ * l n
  set Su : ℝ := ∑ n : Fin N, py n.succ * u n
  by_cases heq : Sl = Su
  · refine ⟨l, fun n ↦ ⟨le_rfl, hl n⟩, ?_⟩
    exact (le_antisymm (hTu.trans heq.symm.le) hTl).symm
  · have hlt : Sl < Su := lt_of_le_of_ne (hTl.trans hTu) heq
    have hden : 0 < Su - Sl := sub_pos.mpr hlt
    set t : ℝ := (T - Sl) / (Su - Sl)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hTl) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    refine ⟨fun n ↦ (1 - t) * l n + t * u n, fun n ↦ ⟨?_, ?_⟩, ?_⟩
    · nlinarith [hl n]
    · nlinarith [hl n]
    · calc ∑ n : Fin N, py n.succ * ((1 - t) * l n + t * u n)
          = (1 - t) * Sl + t * Su := by
              dsimp only [Sl, Su]
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1 <;> refine Finset.sum_congr rfl fun n _ ↦ by ring
        _ = Sl + t * (Su - Sl) := by ring
        _ = T := by
              rw [show t * (Su - Sl) = T - Sl from div_mul_cancel₀ _ (ne_of_gt hden)]
              ring

/-- **Lemma (`lem:max-operarot-simultaneous-open`)**: assuming $q_x > 1 - q_x$, $q_x < 1$,
$\forall i,\, p_{y_i} > 0$, $\sum_i p_{y_i} = 1$, $0 \le p^T_{10} \le 1$, compatibility,
and $1 - q_x < p^E_{1i} < q_x$ for all $i$, there exists a compatible conditional distribution $z$
whose $\Gamma$ max-operators are all simultaneously $\ge 0$ iff $p^T_{11} + p^T_{10} - 1 \ge 0$. -/
theorem exists_compatible_gamma_all_nonneg_iff {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ}
    (hq_gt : 1 - qx < qx) (hq1 : qx < 1)
    (hpy : ∀ i, 0 < py i) (hsum_py : ∑ i : Fin (N + 1), py i = 1)
    (hpT10 : 0 ≤ pT10 ∧ pT10 ≤ 1)
    (hpE_mid : ∀ i, 1 - qx < pE i ∧ pE i < qx)
    (hcompat : pT11 * qx + pT10 * (1 - qx) = ∑ i : Fin (N + 1), py i * pE i) :
    (∃ z : Bool → Fin (N + 1) → ℝ, IsCompatibleCond N qx py pT10 pT11 pE z ∧
      ∀ i : Fin (N + 1), 0 ≤ z true i - (1 - z false i)) ↔
      0 ≤ pT11 + pT10 - 1 := by
  have hq0 : 0 < qx := by linarith
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  have hd : 0 < qx - (1 - qx) := sub_pos.mpr hq_gt
  constructor
  · rintro ⟨z, hz, hnn⟩
    have hsum_ge : 0 ≤ ∑ i : Fin (N + 1), py i * (z true i - (1 - z false i)) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hpy i).le (hnn i)
    rw [isCompatibleCond_iff] at hz
    have heq : ∑ i : Fin (N + 1), py i * (z true i - (1 - z false i)) = pT11 + pT10 - 1 := by
      have h1 : ∑ i : Fin (N + 1), py i * (1 - z false i) = 1 - pT10 := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum_py, hz.2.1]
      have h2 : ∑ i : Fin (N + 1), py i * (z true i - (1 - z false i)) =
          (∑ i : Fin (N + 1), py i * z true i) - ∑ i : Fin (N + 1), py i * (1 - z false i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ mul_sub _ _ _
      rw [h2, hz.2.2.1, h1]
      ring
    linarith
  · intro hsum_nonneg
    let l : Fin N → ℝ := fun n ↦ (pE n.succ - (1 - qx)) / qx
    let t : Fin N → ℝ := fun n ↦ (pE n.succ - (1 - qx)) / (qx - (1 - qx))
    let u : Fin N → ℝ := fun n ↦ pE n.succ / qx
    have hlt : ∀ n : Fin N, l n ≤ t n := fun n ↦
      (gamma_succ_indivLo_lt_thresh hq_gt hq1 (hpE_mid n.succ).1).le
    have htu : ∀ n : Fin N, t n < u n := fun n ↦
      gamma_succ_pEi_div_lt_thresh hq_gt hq0 hq1 (hpE_mid n.succ).2
    have hl0 : ∀ n : Fin N, 0 < l n := fun n ↦ div_pos (sub_pos.mpr (hpE_mid n.succ).1) hq0
    have hu1 : ∀ n : Fin N, u n < 1 := fun n ↦ (div_lt_one hq0).mpr (hpE_mid n.succ).2
    let thresh0 : ℝ := py 0 * ((1 - qx) - pE 0) / (qx - (1 - qx)) + pT11
    let Sl : ℝ := ∑ n : Fin N, py n.succ * l n
    let St : ℝ := ∑ n : Fin N, py n.succ * t n
    have hcompat_succ : ∑ n : Fin N, py n.succ * pE n.succ =
        pT11 * qx + pT10 * (1 - qx) - py 0 * pE 0 := by
      have hs := hcompat; rw [Fin.sum_univ_succ] at hs; linarith
    have hpy_succ : ∑ n : Fin N, py n.succ = 1 - py 0 := by
      have hs := hsum_py; rw [Fin.sum_univ_succ] at hs; linarith
    have hsum_diff : ∑ n : Fin N, py n.succ * (pE n.succ - (1 - qx)) =
        ∑ n : Fin N, py n.succ * pE n.succ - (1 - qx) * ∑ n : Fin N, py n.succ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    have hSl_le_St : Sl ≤ St := Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
      (hlt n) (hpy n.succ).le
    have hth_le_St : thresh0 ≤ St := by
      have hmul : (qx - (1 - qx)) * (St - thresh0) = (1 - qx) * (pT11 + pT10 - 1) := by
        have hSt_eq : (qx - (1 - qx)) * St = ∑ n : Fin N, py n.succ * (pE n.succ - (1 - qx)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          dsimp [t]; field_simp [ne_of_gt hd]
        have hth_eq : (qx - (1 - qx)) * thresh0 =
            py 0 * ((1 - qx) - pE 0) + pT11 * (qx - (1 - qx)) := by
          dsimp [thresh0]; field_simp [ne_of_gt hd]
        rw [mul_sub, hSt_eq, hth_eq, hsum_diff, hcompat_succ, hpy_succ]
        ring
      have hpos : 0 ≤ (qx - (1 - qx)) * (St - thresh0) := by
        rw [hmul]; exact mul_nonneg h1qx.le hsum_nonneg
      linarith [nonneg_of_mul_nonneg_right hpos hd]
    have hth_lt_U1 : thresh0 < ((1 - qx) * py 0 + pT11 * qx - pE 0 * py 0) / qx :=
      gamma_y0_thresh_lt_sumHi hq_gt hq0 hq1 (hpy 0) (hpE_mid 0).1
    have hth_lt_U2 : thresh0 < pT11 := by
      have hneg : py 0 * ((1 - qx) - pE 0) / (qx - (1 - qx)) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hpy 0) (sub_neg.mpr (hpE_mid 0).1)) hd
      dsimp [thresh0]; linarith
    have hqSl : qx * Sl = ∑ n : Fin N, py n.succ * (pE n.succ - (1 - qx)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [l]; field_simp [ne_of_gt hq0]
    have hSl_le_U1 : Sl ≤ ((1 - qx) * py 0 + pT11 * qx - pE 0 * py 0) / qx := by
      have hdiff : ((1 - qx) * py 0 + pT11 * qx - pE 0 * py 0) - qx * Sl =
          (1 - qx) * (1 - pT10) := by
        rw [hqSl, hsum_diff, hcompat_succ, hpy_succ]; ring
      have hnn : 0 ≤ (1 - qx) * (1 - pT10) := mul_nonneg h1qx.le (sub_nonneg.mpr hpT10.2)
      rw [le_div_iff₀ hq0]; linarith
    have hSl_le_U2 : Sl ≤ pT11 := by
      have hdiff : pT11 * qx - qx * Sl =
          (1 - qx) * (1 - pT10) + py 0 * (pE 0 - (1 - qx)) := by
        rw [hqSl, hsum_diff, hcompat_succ, hpy_succ]; ring
      have hnn : 0 ≤ (1 - qx) * (1 - pT10) + py 0 * (pE 0 - (1 - qx)) :=
        add_nonneg (mul_nonneg h1qx.le (sub_nonneg.mpr hpT10.2))
          (mul_nonneg (hpy 0).le (sub_pos.mpr (hpE_mid 0).1).le)
      linarith [(mul_le_mul_iff_left₀ hq0).mp (by linarith : Sl * qx ≤ pT11 * qx)]
    set T : ℝ := max thresh0 Sl
    have hT_ge_Sl : Sl ≤ T := le_max_right _ _
    have hT_le_St : T ≤ St := max_le hth_le_St hSl_le_St
    rcases convexInterpExists py l t hlt T hT_ge_Sl hT_le_St with ⟨w, hw_lu, hw_sum⟩
    have hL1 : (pT11 * qx - pE 0 * py 0) / qx < thresh0 :=
      gamma_y0_sumLo_lt_thresh hq_gt hq0 hq1 (hpy 0) (hpE_mid 0).2
    have hL2 : pT11 - py 0 < thresh0 := by
      have h1 : -1 < ((1 - qx) - pE 0) / (qx - (1 - qx)) := by
        rw [lt_div_iff₀ hd]; linarith [(hpE_mid 0).2]
      have hm := mul_lt_mul_of_pos_left h1 (hpy 0)
      have heq : py 0 * ((1 - qx) - pE 0) / (qx - (1 - qx)) =
          py 0 * (((1 - qx) - pE 0) / (qx - (1 - qx))) := by ring
      dsimp [thresh0]; linarith
    have hw_valid : FreeParamValid N qx py pT11 pE w := by
      rw [freeParamValid_iff, freeParamSumBounds_iff]
      refine ⟨⟨?_, ?_⟩, fun n ↦ ?_⟩
      · rw [hw_sum]
        exact max_le (hL1.le.trans (le_max_left _ _)) (hL2.le.trans (le_max_left _ _))
      · rw [hw_sum]
        exact le_min (max_le hth_lt_U1.le hSl_le_U1) (max_le hth_lt_U2.le hSl_le_U2)
      · rw [freeParamIndivBounds_iff]
        exact ⟨max_le ((hl0 n).le.trans (hw_lu n).1) (hw_lu n).1,
          le_min ((hw_lu n).2.trans (htu n).le |>.trans (hu1 n).le)
            ((hw_lu n).2.trans (htu n).le)⟩
    have hcomp := isCompatibleCond_condOfFreeParam hq0 hq1 (hpy 0) hcompat hw_valid
    have hr := isRrefSolution_condOfFreeParam N qx py pT11 pE w
    refine ⟨condOfFreeParam N qx py pT11 pE w, hcomp, fun i ↦ ?_⟩
    refine Fin.cases ?_ (fun n ↦ ?_) i
    · exact (gamma_y0_nonneg_iff hq_gt hq1 (hpy 0) hr).mpr (by
        simp only [condOfFreeParam_true_succ]
        rw [hw_sum]; exact le_max_left _ _)
    · exact (gamma_succ_nonneg_iff hq_gt hq1 hr n).mpr (by
        simp only [condOfFreeParam_true_succ]; exact (hw_lu n).2)

/-- Universal lower bound for $\Gamma(z)$ over all compatible distributions:
$\max\bigl(\sum_{i=0}^N \Phi_i,\; p^T_{11} + p^T_{10} - 1 + \sum_{i=0}^N \Theta_i\bigr) \le
\Gamma(z)$ for any $N : \mathbb{N}$, $q_x \in (0, 1)$, and nonnegative weights $p_{y_i} \ge 0$
summing to $1$. -/
theorem max_phi_theta_le_gammaOfCond {N : ℕ} {qx : ℝ} {py : Fin (N + 1) → ℝ}
    {pT10 pT11 : ℝ} {pE : Fin (N + 1) → ℝ} {z : Bool → Fin (N + 1) → ℝ}
    (hq0 : 0 < qx) (hq1 : qx < 1) (hpy : ∀ i, 0 ≤ py i) (hsum_py : ∑ i : Fin (N + 1), py i = 1)
    (hz : IsCompatibleCond N qx py pT10 pT11 pE z) :
    max (∑ i : Fin (N + 1), phiTerm qx (py i) (pE i))
        (pT11 + pT10 - 1 + ∑ i : Fin (N + 1), thetaTerm qx (py i) (pE i)) ≤
      gammaOfCond N py z := by
  have h1qx : 0 < 1 - qx := sub_pos.mpr hq1
  have hm_pos : 0 < min (1 - qx) qx := lt_min h1qx hq0
  rw [isCompatibleCond_iff] at hz
  rcases hz with ⟨hz01, hzF, hzT, hzE⟩
  refine max_le ?_ ?_
  · rw [gammaOfCond_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [phiTerm_eq_max]
    by_cases hM : max (1 - qx) qx ≤ pE i
    · have hpt : pE i - max (1 - qx) qx ≤
          min (1 - qx) qx * (z true i - (1 - z false i)) := by
        by_cases hq : 1 - qx ≤ qx
        · rw [max_eq_right hq, min_eq_left hq]
          have := hzE i
          nlinarith [(hz01 true i).2]
        · push Not at hq
          rw [max_eq_left hq.le, min_eq_right hq.le]
          have := hzE i
          nlinarith [(hz01 false i).2]
      have hdiv : (pE i - max (1 - qx) qx) / min (1 - qx) qx ≤ z true i - (1 - z false i) :=
        (div_le_iff₀ hm_pos).mpr (by linarith)
      rw [max_eq_right (sub_nonneg.mpr hM), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hdiv.trans (le_max_right _ _)) (hpy i)
    · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hM)), mul_zero, zero_div]
      exact mul_nonneg (hpy i) (le_max_left 0 _)
  · have hdecomp : gammaOfCond N py z =
        (pT11 + pT10 - 1) + ∑ i : Fin (N + 1), py i * max 0 ((1 - z false i) - z true i) := by
      have hid : pT11 + pT10 - 1 = ∑ i : Fin (N + 1), py i * (z true i - (1 - z false i)) := by
        have h1 : ∑ i : Fin (N + 1), py i * (1 - z false i) = 1 - pT10 := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum_py, hzF]
        have h2 : ∑ i : Fin (N + 1), py i * (z true i - (1 - z false i)) =
            (∑ i : Fin (N + 1), py i * z true i) - ∑ i : Fin (N + 1), py i * (1 - z false i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ mul_sub _ _ _
        rw [h2, hzT, h1]
        ring
      rw [gammaOfCond_def, hid, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmax : max 0 (z true i - (1 - z false i)) =
          (z true i - (1 - z false i)) + max 0 ((1 - z false i) - z true i) := by
        rcases le_total 0 (z true i - (1 - z false i)) with h | h
        · rw [max_eq_right h, max_eq_left (by linarith), add_zero]
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      rw [hmax, mul_add]
    rw [hdecomp]
    gcongr with i _
    rw [thetaTerm_eq_max]
    by_cases hm : pE i ≤ min (1 - qx) qx
    · have hpt : min (1 - qx) qx - pE i ≤
          min (1 - qx) qx * ((1 - z false i) - z true i) := by
        by_cases hq : 1 - qx ≤ qx
        · rw [min_eq_left hq]
          have := hzE i
          nlinarith [(hz01 true i).1]
        · push Not at hq
          rw [min_eq_right hq.le]
          have := hzE i
          nlinarith [(hz01 false i).1]
      have hdiv : (min (1 - qx) qx - pE i) / min (1 - qx) qx ≤ (1 - z false i) - z true i :=
        (div_le_iff₀ hm_pos).mpr (by linarith)
      rw [max_eq_right (sub_nonneg.mpr hm), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hdiv.trans (le_max_right _ _)) (hpy i)
    · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hm)), mul_zero, zero_div]
      exact mul_nonneg (hpy i) (le_max_left 0 _)

end SimultaneousOpenAndLowerBound

end

end Papers.arxiv_2310_08406
