module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethungshan Shitiri, Ho-Shin Cho, "An
   $M$-ary Concentration Shift Keying with Common Detection Thresholds For Multitransmitter
   Molecular Communication", arXiv:2310.13991 (v1), https://arxiv.org/abs/2310.13991v1, DOI:
   https://doi.org/10.1109/JIOT.2024.3359999. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13991.ReleaseConcentrations

/-!
# Common Detection Thresholds and Limits Spacing for Multitransmitter CSK

This module formalizes CSK-CT common detection thresholds, general-$Q$ threshold existence and
separation, threshold monotonicity, modulation-order scaling, and limits-spacing comparative
statics from Shitiri and Cho (`arXiv:2310.13991v1`, Section IV-B2, Remark 2, and Section VI)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_13991.cskctThreshold`: CSK-CT common threshold $\tau_j$, geometric-mean
  form, closed-form ISI-free power `cskctThreshold_isiFree_eq_rpow`, positivity, uniform separation
  over $[y_{\min}, y_{\max}]$ and finite networks, strict index ordering, and strict monotonicity in
  $\rho \in [1, \infty)$ and $y_{\max}$.
* `Papers.arxiv_2310_13991.cskctThreshold_separates_of_limits_le`,
  `Papers.arxiv_2310_13991.sup'_le_cskctThreshold_and_cskctThreshold_le_inf'_of_limits_le`,
  `Papers.arxiv_2310_13991.exists_commonThreshold_of_limits_le`: General-$Q$ threshold
  separation, finite-network extrema bounds, and common-threshold existence.
* `Papers.arxiv_2310_13991.avgReleaseConc_lt_of_lt_of_strictMono`,
  `Papers.arxiv_2310_13991.expectedISI_lt_of_modulation_order_lt`,
  `Papers.arxiv_2310_13991.conditionalTotalSignal_lt_of_modulation_order_lt`,
  `Papers.arxiv_2310_13991.cskctThreshold_lt_of_modulation_order_lt`,
  `Papers.arxiv_2310_13991.cskctThreshold_scaledReleaseConc_lt_of_modulation_order_lt`,
  `Papers.arxiv_2310_13991.strictMonoOn_scaledReleaseConc_yMax`,
  `Papers.arxiv_2310_13991.strictMonoOn_isiFree_cskctThreshold_yMax`: Strict growth with $M$ and
  $y_{\max}$.
* `Papers.arxiv_2310_13991.limitsSpacing`: Limits spacing $\Delta_j$, closed form under
  `scaledReleaseConc`, monotonicity in $\rho$, $\Gamma$, $y_{\max}$, and $j$, and antitonicity in
  $y_{\min}$.

## Source correspondence

* Section IV-B, Eqs. (14)–(17), (18b): `cskctThreshold_separates_of_limits_le`,
  `sup'_le_cskctThreshold_and_cskctThreshold_le_inf'_of_limits_le`,
  `exists_commonThreshold_of_limits_le`, `sup'_le_cskctThreshold_and_cskctThreshold_le_inf'`.
* Section IV-B2, Eqs. (24a)–(25): `cskctThreshold`, `cskctThreshold_eq_sqrt`,
  `cskctThreshold_isiFree_eq_rpow`, `conditionalTotalSignal_yMin_lt_cskctThreshold`,
  `cskctThreshold_lt_conditionalTotalSignal_yMax`, `strictMono_cskctThreshold`.
* Section IV-B2, Remark 2: `limitsSpacing`, `limitsSpacing_scaledReleaseConc`,
  `strictMonoOn_limitsSpacing_rho`, `strictMonoOn_limitsSpacing_scaledReleaseConc_gamma`,
  `strictMonoOn_limitsSpacing_gamma_closedForm`, `strictMonoOn_limitsSpacing_yMax`,
  `strictAntiOn_limitsSpacing_yMin`, `strictMono_limitsSpacing_index`.
* Section VI, Table II: `strictMonoOn_cskctThreshold_rho`,
  `strictMonoOn_scaledReleaseConc_yMax`, `strictMonoOn_isiFree_cskctThreshold_yMax`,
  `avgReleaseConc_lt_of_lt_of_strictMono`, `expectedISI_lt_of_modulation_order_lt`,
  `conditionalTotalSignal_lt_of_modulation_order_lt`, `cskctThreshold_lt_of_modulation_order_lt`,
  `cskctThreshold_scaledReleaseConc_lt_of_modulation_order_lt`.
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology

namespace Papers.arxiv_2310_13991

/-! ### CSK-CT common detection thresholds -/

private theorem self_lt_sqrt_mul {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    a < Real.sqrt (a * b) := by
  conv_lhs => rw [← Real.sqrt_sq ha.le]
  exact Real.sqrt_lt_sqrt (sq_nonneg a) (by rw [sq]; exact mul_lt_mul_of_pos_left hab ha)

private theorem sqrt_mul_lt_self {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Real.sqrt (a * b) < b := by
  have hb := ha.trans_lt hab
  conv_rhs => rw [← Real.sqrt_sq hb.le]
  exact Real.sqrt_lt_sqrt (mul_nonneg ha hb.le) (by rw [sq]; exact mul_lt_mul_of_pos_right hab hb)

private theorem le_sqrt_mul_and_sqrt_mul_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ b := by
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [← Real.sqrt_sq ha]
    exact Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul_of_nonneg_left hab ha)
  · conv_rhs => rw [← Real.sqrt_sq (ha.trans hab)]
    exact Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul_of_nonneg_right hab (ha.trans hab))

private theorem expectedISI_nonneg_of_nonneg {r D tSym yMin yMax : ℝ} {M : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ : ∀ m < M, 0 ≤ Q m) (k : ℕ) :
    0 ≤ expectedISI r D tSym yMin yMax M Q k := by
  rw [expectedISI_def, avgReleaseConc_def]
  exact mul_nonneg (div_nonneg (Finset.sum_nonneg fun m hm ↦ hQ m (Finset.mem_range.1 hm))
    (Nat.cast_nonneg M)) (Finset.sum_nonneg fun i hi ↦
      (avgCIR_pos hr hD ht hyMin hylim (le_trans (by decide : 1 ≤ 2)
        (Finset.mem_Icc.1 hi).1)).le)

private theorem conditionalTotalSignal_pos_of_pos {r D tSym yMin yMax y : ℝ} {M k j : ℕ}
    {Q : ℕ → ℝ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin)
    (hylim : yMin < yMax) (hy : 0 < y) (hM : 0 < M) (hQj : 0 < Q j)
    (hQ : ∀ m < M, 0 < Q m) :
    0 < conditionalTotalSignal r D tSym yMin yMax y M Q k j := by
  rw [conditionalTotalSignal_def]
  exact add_pos_of_pos_of_nonneg (mul_pos hQj (channelImpulseResponse_pos hr hD ht hy le_rfl))
    (expectedISI_nonneg hr hD ht hyMin hylim hM hQ k)

/-- CSK-CT common detection threshold $\tau_j$ between adjacent symbols $S_j$ and $S_{j+1}$,
shared by all transmitters:
$$\tau_j = \begin{cases}
  \mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_{\max}}, & \text{if } \rho = 1, \\
  \sqrt{\mathcal{E}_{\mathrm{tot}|Q_j, y_{\min}}\,
    \mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_{\max}}}, & \text{if } \rho \ne 1.
\end{cases}$$ -/
def cskctThreshold (r D tSym yMin yMax : ℝ) (M : ℕ) (Q : ℕ → ℝ) (rho : ℝ) (k j : ℕ) : ℝ :=
  if rho = 1 then conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j + 1)
  else Real.sqrt (conditionalTotalSignal r D tSym yMin yMax yMin M Q k j *
    conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j + 1))

/-- Defining formula for `cskctThreshold`. -/
theorem cskctThreshold_def (r D tSym yMin yMax : ℝ) (M : ℕ) (Q : ℕ → ℝ) (rho : ℝ) (k j : ℕ) :
    cskctThreshold r D tSym yMin yMax M Q rho k j =
      if rho = 1 then conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j + 1)
      else Real.sqrt (conditionalTotalSignal r D tSym yMin yMax yMin M Q k j *
        conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j + 1)) := by
  rfl

/-- When $\rho = 1$, $\tau_j$ equals $\mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_{\max}}$. -/
theorem cskctThreshold_of_rho_eq_one {r D tSym yMin yMax : ℝ} {M : ℕ} {Q : ℕ → ℝ} {rho : ℝ}
    (hrho : rho = 1) (k j : ℕ) :
    cskctThreshold r D tSym yMin yMax M Q rho k j =
      conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j + 1) := by
  rw [cskctThreshold_def, ite_eq_left_iff.mpr fun h ↦ absurd hrho h]

/-- When $\rho \ne 1$, $\tau_j$ equals the geometric mean
$\sqrt{\mathcal{E}_{\mathrm{tot}|Q_j, y_{\min}}\,
\mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_{\max}}}$. -/
theorem cskctThreshold_of_rho_ne_one {r D tSym yMin yMax : ℝ} {M : ℕ} {Q : ℕ → ℝ} {rho : ℝ}
    (hrho : rho ≠ 1) (k j : ℕ) :
    cskctThreshold r D tSym yMin yMax M Q rho k j =
      Real.sqrt (conditionalTotalSignal r D tSym yMin yMax yMin M Q k j *
        conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j + 1)) := by
  rw [cskctThreshold_def, ite_eq_right_iff.mpr fun h ↦ absurd h hrho]

/-- When $\rho > 1$, $\tau_j$ equals the geometric mean
$\sqrt{\mathcal{E}_{\mathrm{tot}|Q_j, y_{\min}}\,
\mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_{\max}}}$. -/
theorem cskctThreshold_of_one_lt_rho {r D tSym yMin yMax : ℝ} {M : ℕ} {Q : ℕ → ℝ} {rho : ℝ}
    (hrho : 1 < rho) (k j : ℕ) :
    cskctThreshold r D tSym yMin yMax M Q rho k j =
      Real.sqrt (conditionalTotalSignal r D tSym yMin yMax yMin M Q k j *
        conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j + 1)) :=
  cskctThreshold_of_rho_ne_one hrho.ne' k j

/-- Unified geometric-mean representation of `cskctThreshold` for `scaledReleaseConc` with
$\Gamma = \mathrm{concentrationRatio}$ across every $\rho \in \mathbb{R}$. -/
theorem cskctThreshold_eq_sqrt {r D tSym yMin yMax Q0 rho : ℝ} {M k j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q0) (hM : 0 < M) :
    cskctThreshold r D tSym yMin yMax M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) rho k j =
      Real.sqrt
        (conditionalTotalSignal r D tSym yMin yMax yMin M
            (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k j *
          conditionalTotalSignal r D tSym yMin yMax yMax M
            (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k (j + 1)) := by
  by_cases hrho : rho = 1
  · have hyMax : 0 < yMax := hyMin.trans hylim
    have hΓ := concentrationRatio_pos hr hD ht hyMin hyMax
    have hpos := conditionalTotalSignal_pos_of_pos
      (Q := scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) (k := k)
      (j := j + 1) hr hD ht hyMin hylim hyMax hM (scaledReleaseConc_pos (rho := rho) hQ0 hΓ
        (j + 1)) (fun m _ ↦ scaledReleaseConc_pos (rho := rho) hQ0 hΓ m)
    rw [cskctThreshold_of_rho_eq_one hrho,
      conditionalTotalSignal_yMin_eq_yMax_of_rho_eq_one hr hD ht hyMax hrho]
    exact (Real.sqrt_mul_self hpos.le).symm
  · exact cskctThreshold_of_rho_ne_one hrho k j

/-- For valid channel parameters and positive release concentrations, the CSK-CT common threshold
$\tau_j$ is strictly positive for $j + 1 < M$. -/
theorem cskctThreshold_pos {r D tSym yMin yMax rho : ℝ} {M k j : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hM : 0 < M) (hQ : ∀ m < M, 0 < Q m) (hj : j + 1 < M) :
    0 < cskctThreshold r D tSym yMin yMax M Q rho k j := by
  have h1 := conditionalTotalSignal_pos (k := k) hr hD ht hyMin hylim hyMin hM hQ
    (Nat.lt_of_succ_lt hj)
  have h2 := conditionalTotalSignal_pos (k := k) hr hD ht hyMin hylim (hyMin.trans hylim) hM hQ hj
  rw [cskctThreshold_def]
  split_ifs
  · exact h2
  · exact Real.sqrt_pos.2 (mul_pos h1 h2)

/-- When $\rho = 1$, $\tau_j$ equals $\mathcal{E}_{\mathrm{tot}|Q_j, y_{\min}}$. -/
theorem cskctThreshold_eq_conditionalTotalSignal_yMin_of_rho_eq_one
    {r D tSym yMin yMax Q0 rho : ℝ} {M k j : ℕ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym)
    (hyMax : 0 < yMax) (hrho : rho = 1) :
    cskctThreshold r D tSym yMin yMax M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) rho k j =
      conditionalTotalSignal r D tSym yMin yMax yMin M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k j := by
  rw [cskctThreshold_of_rho_eq_one hrho,
    conditionalTotalSignal_yMin_eq_yMax_of_rho_eq_one hr hD ht hyMax hrho]

/-- When $\rho > 1$ and $j + 1 < M$, $\mathcal{E}_{\mathrm{tot}|Q_j, y_{\min}} < \tau_j$. -/
theorem conditionalTotalSignal_yMin_lt_cskctThreshold {r D tSym yMin yMax Q0 rho : ℝ} {M k j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q0) (hM : 0 < M) (hj : j + 1 < M) (hrho : 1 < rho) :
    conditionalTotalSignal r D tSym yMin yMax yMin M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k j <
      cskctThreshold r D tSym yMin yMax M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) rho k j := by
  rw [cskctThreshold_of_one_lt_rho hrho]
  have hΓ := concentrationRatio_pos hr hD ht hyMin (hyMin.trans hylim)
  exact self_lt_sqrt_mul (conditionalTotalSignal_pos (k := k) hr hD ht hyMin hylim hyMin hM
    (fun m _ ↦ scaledReleaseConc_pos (rho := rho) hQ0 hΓ m) (Nat.lt_of_succ_lt hj))
    (conditionalTotalSignal_yMin_lt_yMax_of_one_lt_rho hr hD ht hyMin hylim hQ0 hrho)

/-- When $\rho > 1$ and $j + 1 < M$, $\tau_j < \mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_{\max}}$. -/
theorem cskctThreshold_lt_conditionalTotalSignal_yMax {r D tSym yMin yMax Q0 rho : ℝ} {M k j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q0) (hM : 0 < M) (hj : j + 1 < M) (hrho : 1 < rho) :
    cskctThreshold r D tSym yMin yMax M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) rho k j <
      conditionalTotalSignal r D tSym yMin yMax yMax M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k (j + 1) := by
  rw [cskctThreshold_of_one_lt_rho hrho]
  have hΓ := concentrationRatio_pos hr hD ht hyMin (hyMin.trans hylim)
  exact sqrt_mul_lt_self (conditionalTotalSignal_pos (k := k) hr hD ht hyMin hylim hyMin hM
    (fun m _ ↦ scaledReleaseConc_pos (rho := rho) hQ0 hΓ m) (Nat.lt_of_succ_lt hj)).le
    (conditionalTotalSignal_yMin_lt_yMax_of_one_lt_rho hr hD ht hyMin hylim hQ0 hrho)

/-- For $\rho \ge 1$ and $j + 1 < M$, $\mathcal{E}_{\mathrm{tot}|Q_j, y_{\min}} \le \tau_j$. -/
theorem conditionalTotalSignal_yMin_le_cskctThreshold {r D tSym yMin yMax Q0 rho : ℝ} {M k j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q0) (hM : 0 < M) (hj : j + 1 < M) (hrho : 1 ≤ rho) :
    conditionalTotalSignal r D tSym yMin yMax yMin M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k j ≤
      cskctThreshold r D tSym yMin yMax M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) rho k j := by
  rcases eq_or_lt_of_le hrho with rfl | hlt
  · exact (cskctThreshold_eq_conditionalTotalSignal_yMin_of_rho_eq_one hr hD ht
      (hyMin.trans hylim) rfl).symm.le
  · exact (conditionalTotalSignal_yMin_lt_cskctThreshold hr hD ht hyMin hylim hQ0 hM hj hlt).le

/-- For $\rho \ge 1$ and $j + 1 < M$,
$\tau_j \le \mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_{\max}}$. -/
theorem cskctThreshold_le_conditionalTotalSignal_yMax {r D tSym yMin yMax Q0 rho : ℝ} {M k j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q0) (hM : 0 < M) (hj : j + 1 < M) (hrho : 1 ≤ rho) :
    cskctThreshold r D tSym yMin yMax M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) rho k j ≤
      conditionalTotalSignal r D tSym yMin yMax yMax M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k (j + 1) := by
  rcases eq_or_lt_of_le hrho with rfl | hlt
  · exact (cskctThreshold_of_rho_eq_one rfl k j).le
  · exact (cskctThreshold_lt_conditionalTotalSignal_yMax hr hD ht hyMin hylim hQ0 hM hj hlt).le

/-- Uniform lower separation: for $\rho \ge 1$, $j + 1 < M$, and $y_m \in [y_{\min}, y_{\max}]$,
$\mathcal{E}_{\mathrm{tot}|Q_j, y_m} \le \tau_j$. -/
theorem conditionalTotalSignal_le_cskctThreshold {r D tSym yMin yMax ym Q0 rho : ℝ} {M k j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hym : ym ∈ Set.Icc yMin yMax) (hQ0 : 0 < Q0) (hM : 0 < M) (hj : j + 1 < M)
    (hrho : 1 ≤ rho) :
    conditionalTotalSignal r D tSym yMin yMax ym M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k j ≤
      cskctThreshold r D tSym yMin yMax M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) rho k j :=
  (conditionalTotalSignal_le_yMin hr hD ht hyMin hym (scaledReleaseConc_pos hQ0
    (concentrationRatio_pos hr hD ht hyMin (hyMin.trans hylim)) j).le).trans
    (conditionalTotalSignal_yMin_le_cskctThreshold hr hD ht hyMin hylim hQ0 hM hj hrho)

/-- Uniform upper separation: for $\rho \ge 1$, $j + 1 < M$, and $y_m \in [y_{\min}, y_{\max}]$,
$\tau_j \le \mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_m}$. -/
theorem cskctThreshold_le_conditionalTotalSignal_succ {r D tSym yMin yMax ym Q0 rho : ℝ}
    {M k j : ℕ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hym : ym ∈ Set.Icc yMin yMax) (hQ0 : 0 < Q0) (hM : 0 < M) (hj : j + 1 < M)
    (hrho : 1 ≤ rho) :
    cskctThreshold r D tSym yMin yMax M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) rho k j ≤
      conditionalTotalSignal r D tSym yMin yMax ym M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k (j + 1) :=
  (cskctThreshold_le_conditionalTotalSignal_yMax hr hD ht hyMin hylim hQ0 hM hj hrho).trans
    (conditionalTotalSignal_yMax_le hr hD ht hyMin hym (scaledReleaseConc_pos hQ0
      (concentrationRatio_pos hr hD ht hyMin (hyMin.trans hylim)) (j + 1)).le)

/-- Strict uniform lower separation: for $\rho > 1$, $j + 1 < M$, and
$y_m \in [y_{\min}, y_{\max}]$, $\mathcal{E}_{\mathrm{tot}|Q_j, y_m} < \tau_j$. -/
theorem conditionalTotalSignal_lt_cskctThreshold {r D tSym yMin yMax ym Q0 rho : ℝ} {M k j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hym : ym ∈ Set.Icc yMin yMax) (hQ0 : 0 < Q0) (hM : 0 < M) (hj : j + 1 < M)
    (hrho : 1 < rho) :
    conditionalTotalSignal r D tSym yMin yMax ym M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k j <
      cskctThreshold r D tSym yMin yMax M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) rho k j :=
  (conditionalTotalSignal_le_yMin hr hD ht hyMin hym (scaledReleaseConc_pos hQ0
    (concentrationRatio_pos hr hD ht hyMin (hyMin.trans hylim)) j).le).trans_lt
    (conditionalTotalSignal_yMin_lt_cskctThreshold hr hD ht hyMin hylim hQ0 hM hj hrho)

/-- Strict uniform upper separation: for $\rho > 1$, $j + 1 < M$, and
$y_m \in [y_{\min}, y_{\max}]$, $\tau_j < \mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_m}$. -/
theorem cskctThreshold_lt_conditionalTotalSignal_succ {r D tSym yMin yMax ym Q0 rho : ℝ}
    {M k j : ℕ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hym : ym ∈ Set.Icc yMin yMax) (hQ0 : 0 < Q0) (hM : 0 < M) (hj : j + 1 < M)
    (hrho : 1 < rho) :
    cskctThreshold r D tSym yMin yMax M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) rho k j <
      conditionalTotalSignal r D tSym yMin yMax ym M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k (j + 1) :=
  (cskctThreshold_lt_conditionalTotalSignal_yMax hr hD ht hyMin hylim hQ0 hM hj hrho).trans_le
    (conditionalTotalSignal_yMax_le hr hD ht hyMin hym (scaledReleaseConc_pos hQ0
      (concentrationRatio_pos hr hD ht hyMin (hyMin.trans hylim)) (j + 1)).le)

/-- Finite-network design principle of CSK-CT: over any nonempty finite set $s$ with distances
$y_i \in [y_{\min}, y_{\max}]$, for $j + 1 < M$ and $\rho \ge 1$,
$\sup_{i \in s} \mathcal{E}_{\mathrm{tot}|Q_j, y_i} \le \tau_j \le
\inf_{i \in s} \mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_i}$. -/
theorem sup'_le_cskctThreshold_and_cskctThreshold_le_inf' {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {y : ι → ℝ} {r D tSym yMin yMax Q0 rho : ℝ} {M k j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hy : ∀ i ∈ s, y i ∈ Set.Icc yMin yMax) (hQ0 : 0 < Q0) (hM : 0 < M) (hj : j + 1 < M)
    (hrho : 1 ≤ rho) :
    s.sup' hs (fun i ↦
        conditionalTotalSignal r D tSym yMin yMax (y i) M
          (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k j) ≤
      cskctThreshold r D tSym yMin yMax M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) rho k j ∧
    cskctThreshold r D tSym yMin yMax M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) rho k j ≤
      s.inf' hs (fun i ↦
        conditionalTotalSignal r D tSym yMin yMax (y i) M
          (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k (j + 1)) :=
  ⟨Finset.sup'_le hs _ fun i hi ↦
    conditionalTotalSignal_le_cskctThreshold hr hD ht hyMin hylim (hy i hi) hQ0 hM hj hrho,
    Finset.le_inf' hs _ fun i hi ↦
    cskctThreshold_le_conditionalTotalSignal_succ hr hD ht hyMin hylim (hy i hi) hQ0 hM hj hrho⟩

/-- General-$Q$ uniform threshold separation across $[y_{\min}, y_{\max}]$: for any nonnegative
concentrations $Q$ satisfying
$\mathcal{E}_{\mathrm{tot}|Q_j, y_{\min}} \le \mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_{\max}}$
($j + 1 < M$) and every $\rho \in \mathbb{R}$, $\tau_j$ separates the conditional signal
strengths at every $y_m \in [y_{\min}, y_{\max}]$. -/
theorem cskctThreshold_separates_of_limits_le {r D tSym yMin yMax rho : ℝ} {M k j : ℕ}
    {Q : ℕ → ℝ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin)
    (hylim : yMin < yMax) (hQ : ∀ m < M, 0 ≤ Q m) (hj : j + 1 < M)
    (hlim : conditionalTotalSignal r D tSym yMin yMax yMin M Q k j ≤
      conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j + 1)) :
    ∀ ym ∈ Set.Icc yMin yMax,
      conditionalTotalSignal r D tSym yMin yMax ym M Q k j ≤
          cskctThreshold r D tSym yMin yMax M Q rho k j ∧
        cskctThreshold r D tSym yMin yMax M Q rho k j ≤
          conditionalTotalSignal r D tSym yMin yMax ym M Q k (j + 1) := by
  have ha : 0 ≤ conditionalTotalSignal r D tSym yMin yMax yMin M Q k j := by
    rw [conditionalTotalSignal_def]
    exact add_nonneg (mul_nonneg (hQ j (Nat.lt_of_succ_lt hj))
      (channelImpulseResponse_pos hr hD ht hyMin le_rfl).le)
      (expectedISI_nonneg_of_nonneg hr hD ht hyMin hylim hQ k)
  have hb : conditionalTotalSignal r D tSym yMin yMax yMin M Q k j ≤
        cskctThreshold r D tSym yMin yMax M Q rho k j ∧
      cskctThreshold r D tSym yMin yMax M Q rho k j ≤
        conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j + 1) := by
    by_cases hrho : rho = 1
    · rw [cskctThreshold_of_rho_eq_one hrho]; exact ⟨hlim, le_rfl⟩
    · rw [cskctThreshold_of_rho_ne_one hrho]; exact le_sqrt_mul_and_sqrt_mul_le ha hlim
  intro ym hym
  exact ⟨(conditionalTotalSignal_le_yMin hr hD ht hyMin hym (hQ j (Nat.lt_of_succ_lt hj))).trans
    hb.1, hb.2.trans (conditionalTotalSignal_yMax_le hr hD ht hyMin hym (hQ (j + 1) hj))⟩

/-- General-$Q$ finite-network threshold separation over any nonempty finite transmitter set $s$
with distances $y_i \in [y_{\min}, y_{\max}]$:
$\sup_{i \in s} \mathcal{E}_{\mathrm{tot}|Q_j, y_i} \le \tau_j \le
\inf_{i \in s} \mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_i}$. -/
theorem sup'_le_cskctThreshold_and_cskctThreshold_le_inf'_of_limits_le {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {y : ι → ℝ} {r D tSym yMin yMax rho : ℝ} {M k j : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hy : ∀ i ∈ s, y i ∈ Set.Icc yMin yMax) (hQ : ∀ m < M, 0 ≤ Q m) (hj : j + 1 < M)
    (hlim : conditionalTotalSignal r D tSym yMin yMax yMin M Q k j ≤
      conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j + 1)) :
    s.sup' hs (fun i ↦ conditionalTotalSignal r D tSym yMin yMax (y i) M Q k j) ≤
        cskctThreshold r D tSym yMin yMax M Q rho k j ∧
      cskctThreshold r D tSym yMin yMax M Q rho k j ≤
        s.inf' hs (fun i ↦ conditionalTotalSignal r D tSym yMin yMax (y i) M Q k (j + 1)) := by
  have hsep := cskctThreshold_separates_of_limits_le (rho := rho) hr hD ht hyMin hylim hQ hj hlim
  exact ⟨Finset.sup'_le hs _ fun i hi ↦ (hsep (y i) (hy i hi)).1,
    Finset.le_inf' hs _ fun i hi ↦ (hsep (y i) (hy i hi)).2⟩

/-- Existence of a common threshold vector from the limit-signal separation inequalities across
$j + 1 < M$: there exists $\tau : \mathbb{N} \to \mathbb{R}$ separating adjacent symbol signal
strengths uniformly over all $y_m \in [y_{\min}, y_{\max}]$. -/
theorem exists_commonThreshold_of_limits_le {r D tSym yMin yMax : ℝ} {M k : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ : ∀ m < M, 0 ≤ Q m)
    (hlim : ∀ j, j + 1 < M → conditionalTotalSignal r D tSym yMin yMax yMin M Q k j ≤
      conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j + 1)) :
    ∃ tau : ℕ → ℝ,
      ∀ j, j + 1 < M → ∀ ym ∈ Set.Icc yMin yMax,
        conditionalTotalSignal r D tSym yMin yMax ym M Q k j ≤ tau j ∧
          tau j ≤ conditionalTotalSignal r D tSym yMin yMax ym M Q k (j + 1) :=
  ⟨cskctThreshold r D tSym yMin yMax M Q 2 k, fun j hj ↦
    cskctThreshold_separates_of_limits_le hr hD ht hyMin hylim hQ hj (hlim j hj)⟩

/-- Strict ordering of the CSK-CT common detection thresholds $\tau_0 < \tau_1 < \cdots$ for any
strictly increasing positive release concentration sequence $Q$. -/
theorem strictMono_cskctThreshold_of_strictMono {r D tSym yMin yMax rho : ℝ} {M k : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hM : 0 < M) (hQ_pos : ∀ m, 0 < Q m) (hQ_mono : StrictMono Q) :
    StrictMono (fun j ↦ cskctThreshold r D tSym yMin yMax M Q rho k j) := by
  intro j₁ j₂ hlt
  have hyMax : 0 < yMax := hyMin.trans hylim
  have h1 := conditionalTotalSignal_lt_of_lt (yMin := yMin) (yMax := yMax) (M := M) (k := k)
    hr hD ht hyMin (hQ_mono hlt)
  have h2 := conditionalTotalSignal_lt_of_lt (yMin := yMin) (yMax := yMax) (M := M) (k := k)
    hr hD ht hyMax (hQ_mono (Nat.add_lt_add_right hlt 1))
  dsimp only
  rw [cskctThreshold_def, cskctThreshold_def]
  split_ifs
  · exact h2
  · have hpos1 := conditionalTotalSignal_pos_of_pos (yMin := yMin) (yMax := yMax) (k := k)
      (j := j₁) hr hD ht hyMin hylim hyMin hM (hQ_pos j₁) (fun m _ ↦ hQ_pos m)
    have hpos2 := conditionalTotalSignal_pos_of_pos (yMin := yMin) (yMax := yMax) (k := k)
      (j := j₁ + 1) hr hD ht hyMin hylim hyMax hM (hQ_pos (j₁ + 1)) (fun m _ ↦ hQ_pos m)
    exact Real.sqrt_lt_sqrt (mul_nonneg hpos1.le hpos2.le)
      (mul_lt_mul_of_pos_of_nonneg h1.le h2 hpos1 (hpos2.trans h2).le)

/-- Strict ordering of the CSK-CT common detection thresholds $\tau_0 < \tau_1 < \cdots$ for the
scaled release concentrations $Q_j = Q_0\,(\Gamma^j)^\rho$ with $\rho > 0$. -/
theorem strictMono_cskctThreshold {r D tSym yMin yMax Q0 rho : ℝ} {M k : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q0) (hM : 0 < M) (hrho : 0 < rho) :
    StrictMono
      (fun j ↦
        cskctThreshold r D tSym yMin yMax M
          (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) rho k j) := by
  have hΓ_gt := one_lt_concentrationRatio hr hD ht hyMin hylim
  exact strictMono_cskctThreshold_of_strictMono hr hD ht hyMin hylim hM
    (fun m ↦ scaledReleaseConc_pos hQ0 (zero_lt_one.trans hΓ_gt) m)
    (strictMono_scaledReleaseConc_index hQ0 hΓ_gt hrho)

private theorem scaledReleaseConc_le_of_rho_lt {Q0 Gamma ρ₁ ρ₂ : ℝ} (hQ0 : 0 < Q0)
    (hGamma : 1 < Gamma) (hρ₁ : ρ₁ ∈ Set.Ici (1 : ℝ)) (hρ₂ : ρ₂ ∈ Set.Ici (1 : ℝ))
    (hlt : ρ₁ < ρ₂) (m : ℕ) :
    scaledReleaseConc Q0 Gamma ρ₁ m ≤ scaledReleaseConc Q0 Gamma ρ₂ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [scaledReleaseConc_zero]
  · exact (strictMonoOn_scaledReleaseConc_rho hQ0 hGamma hm hρ₁ hρ₂ hlt).le

private theorem expectedISI_le_of_rho_lt {r D tSym yMin yMax Q0 ρ₁ ρ₂ : ℝ} {M k : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q0) (hρ₁ : ρ₁ ∈ Set.Ici (1 : ℝ)) (hρ₂ : ρ₂ ∈ Set.Ici (1 : ℝ))
    (hlt : ρ₁ < ρ₂) :
    expectedISI r D tSym yMin yMax M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) ρ₁) k ≤
      expectedISI r D tSym yMin yMax M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) ρ₂) k := by
  set Γ := concentrationRatio r D tSym yMin yMax
  have hΓ_gt := one_lt_concentrationRatio hr hD ht hyMin hylim
  rw [expectedISI_def, expectedISI_def, avgReleaseConc_def, avgReleaseConc_def]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun m _ ↦ scaledReleaseConc_le_of_rho_lt hQ0 hΓ_gt hρ₁ hρ₂ hlt m)
    (Nat.cast_nonneg M)) (Finset.sum_nonneg fun i hi ↦ (avgCIR_pos hr hD ht hyMin hylim
      (le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.1 hi).1)).le)

/-- Strict monotonicity of the CSK-CT common detection thresholds $\rho \mapsto \tau_j(\rho)$ on
$[1, \infty)$: increasing $\rho$ strictly increases $\tau_j$ for all $j \in \mathbb{N}$ and
$M \ge 1$. -/
theorem strictMonoOn_cskctThreshold_rho {r D tSym yMin yMax Q0 : ℝ} {M k j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q0) (hM : 0 < M) :
    StrictMonoOn
      (fun rho ↦
        cskctThreshold r D tSym yMin yMax M
          (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) rho k j)
      (Set.Ici 1) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  dsimp only
  set Γ := concentrationRatio r D tSym yMin yMax
  have hyMax : 0 < yMax := hyMin.trans hylim
  have hΓ_gt := one_lt_concentrationRatio hr hD ht hyMin hylim
  have hΓ_pos := zero_lt_one.trans hΓ_gt
  rw [cskctThreshold_eq_sqrt hr hD ht hyMin hylim hQ0 hM,
    cskctThreshold_eq_sqrt hr hD ht hyMin hylim hQ0 hM]
  have hisi := expectedISI_le_of_rho_lt (M := M) (k := k) hr hD ht hyMin hylim hQ0 hρ₁ hρ₂ hlt
  have hmin_pos := conditionalTotalSignal_pos_of_pos (Q := scaledReleaseConc Q0 Γ ρ₁) (k := k)
    (j := j) hr hD ht hyMin hylim hyMin hM (scaledReleaseConc_pos (rho := ρ₁) hQ0 hΓ_pos j)
    (fun m _ ↦ scaledReleaseConc_pos (rho := ρ₁) hQ0 hΓ_pos m)
  have hmax_pos := conditionalTotalSignal_pos_of_pos (Q := scaledReleaseConc Q0 Γ ρ₁) (k := k)
    (j := j + 1) hr hD ht hyMin hylim hyMax hM
    (scaledReleaseConc_pos (rho := ρ₁) hQ0 hΓ_pos (j + 1))
    (fun m _ ↦ scaledReleaseConc_pos (rho := ρ₁) hQ0 hΓ_pos m)
  have hmin_le :
      conditionalTotalSignal r D tSym yMin yMax yMin M (scaledReleaseConc Q0 Γ ρ₁) k j ≤
        conditionalTotalSignal r D tSym yMin yMax yMin M (scaledReleaseConc Q0 Γ ρ₂) k j := by
    rw [conditionalTotalSignal_def, conditionalTotalSignal_def]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (scaledReleaseConc_le_of_rho_lt hQ0 hΓ_gt hρ₁ hρ₂ hlt j)
      (channelImpulseResponse_pos hr hD ht hyMin le_rfl).le) hisi
  have hmax_lt : conditionalTotalSignal r D tSym yMin yMax yMax M (scaledReleaseConc Q0 Γ ρ₁) k
        (j + 1) <
      conditionalTotalSignal r D tSym yMin yMax yMax M (scaledReleaseConc Q0 Γ ρ₂) k (j + 1) := by
    rw [conditionalTotalSignal_def, conditionalTotalSignal_def]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right
      (strictMonoOn_scaledReleaseConc_rho hQ0 hΓ_gt (Nat.succ_pos j) hρ₁ hρ₂ hlt)
      (channelImpulseResponse_pos hr hD ht hyMax le_rfl)) hisi
  exact Real.sqrt_lt_sqrt (mul_nonneg hmin_pos.le hmax_pos.le)
    (mul_lt_mul_of_pos_of_nonneg hmin_le hmax_lt hmin_pos (hmax_pos.trans hmax_lt).le)

/-! ### Dependence of average concentration, ISI, and thresholds on modulation order $M$ -/

private theorem avgReleaseConc_lt_succ_of_strictMono {M : ℕ} {Q : ℕ → ℝ} (hM : 1 ≤ M)
    (hQ : StrictMono Q) :
    avgReleaseConc M Q < avgReleaseConc (M + 1) Q := by
  rw [avgReleaseConc_def, avgReleaseConc_def, Finset.sum_range_succ]
  have hsum_lt : (∑ j ∈ Finset.range M, Q j) < (M : ℝ) * Q M := by
    have hlt := Finset.sum_lt_sum_of_nonempty
      (Finset.nonempty_range_iff.2 (Nat.one_le_iff_ne_zero.1 hM))
      fun j hj ↦ hQ (Finset.mem_range.1 hj)
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  rw [div_lt_div_iff₀ (Nat.cast_pos.2 hM) (by positivity)]
  push_cast; linarith

/-- For a strictly increasing release concentration sequence $Q$, a higher modulation order
$M_2 > M_1 \ge 1$ yields a strictly larger average release concentration $\bar{Q}$. -/
theorem avgReleaseConc_lt_of_lt_of_strictMono {M₁ M₂ : ℕ} {Q : ℕ → ℝ} (hM₁ : 1 ≤ M₁)
    (hlt : M₁ < M₂) (hQ : StrictMono Q) :
    avgReleaseConc M₁ Q < avgReleaseConc M₂ Q := by
  induction M₂ with
  | zero => omega
  | succ M₂ ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
    · exact avgReleaseConc_lt_succ_of_strictMono hM₁ hQ
    · exact (ih hlt').trans (avgReleaseConc_lt_succ_of_strictMono (hM₁.trans hlt'.le) hQ)

/-- In the presence of ISI ($k \ge 1$), increasing the modulation order from $M_1$ to $M_2$
($1 \le M_1 < M_2$) for a strictly increasing sequence $Q$ strictly increases
$\mathcal{E}_{\mathrm{isi}}$. -/
theorem expectedISI_lt_of_modulation_order_lt {r D tSym yMin yMax : ℝ} {M₁ M₂ k : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hM₁ : 1 ≤ M₁) (hlt : M₁ < M₂) (hk : 1 ≤ k) (hQ : StrictMono Q) :
    expectedISI r D tSym yMin yMax M₁ Q k < expectedISI r D tSym yMin yMax M₂ Q k := by
  rw [expectedISI_def, expectedISI_def]
  have hsum_pos : 0 < ∑ i ∈ Finset.Icc 2 (k + 1), avgCIR r D tSym yMin yMax i :=
    Finset.sum_pos (fun i hi ↦ avgCIR_pos hr hD ht hyMin hylim
      (le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.1 hi).1))
      ⟨2, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  exact mul_lt_mul_of_pos_right (avgReleaseConc_lt_of_lt_of_strictMono hM₁ hlt hQ) hsum_pos

/-- In the presence of ISI ($k \ge 1$), increasing the modulation order from $M_1$ to $M_2$
($1 \le M_1 < M_2$) for a strictly increasing sequence $Q$ strictly increases
$\mathcal{E}_{\mathrm{tot}|Q_j, y}$. -/
theorem conditionalTotalSignal_lt_of_modulation_order_lt {r D tSym yMin yMax y : ℝ}
    {M₁ M₂ k j : ℕ} {Q : ℕ → ℝ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin)
    (hylim : yMin < yMax) (hM₁ : 1 ≤ M₁) (hlt : M₁ < M₂) (hk : 1 ≤ k) (hQ : StrictMono Q) :
    conditionalTotalSignal r D tSym yMin yMax y M₁ Q k j <
      conditionalTotalSignal r D tSym yMin yMax y M₂ Q k j := by
  rw [conditionalTotalSignal_def, conditionalTotalSignal_def, add_lt_add_iff_left]
  exact expectedISI_lt_of_modulation_order_lt hr hD ht hyMin hylim hM₁ hlt hk hQ

/-- In the presence of ISI ($k \ge 1$), increasing the modulation order from $M_1$ to $M_2$
($1 \le M_1 < M_2$) for a strictly increasing positive sequence $Q$ strictly increases every
CSK-CT common threshold $\tau_j$. -/
theorem cskctThreshold_lt_of_modulation_order_lt {r D tSym yMin yMax rho : ℝ} {M₁ M₂ k j : ℕ}
    {Q : ℕ → ℝ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin)
    (hylim : yMin < yMax) (hM₁ : 1 ≤ M₁) (hlt : M₁ < M₂) (hk : 1 ≤ k)
    (hQ_pos : ∀ m, 0 < Q m) (hQ_mono : StrictMono Q) :
    cskctThreshold r D tSym yMin yMax M₁ Q rho k j <
      cskctThreshold r D tSym yMin yMax M₂ Q rho k j := by
  have hyMax : 0 < yMax := hyMin.trans hylim
  have h1 := conditionalTotalSignal_lt_of_modulation_order_lt (y := yMin) (j := j) hr hD ht hyMin
    hylim hM₁ hlt hk hQ_mono
  have h2 := conditionalTotalSignal_lt_of_modulation_order_lt (y := yMax) (j := j + 1) hr hD ht
    hyMin hylim hM₁ hlt hk hQ_mono
  rw [cskctThreshold_def, cskctThreshold_def]
  split_ifs
  · exact h2
  · have hpos1 := conditionalTotalSignal_pos_of_pos (yMin := yMin) (yMax := yMax) (k := k)
      (j := j) hr hD ht hyMin hylim hyMin hM₁ (hQ_pos j) (fun m _ ↦ hQ_pos m)
    have hpos2 := conditionalTotalSignal_pos_of_pos (yMin := yMin) (yMax := yMax) (k := k)
      (j := j + 1) hr hD ht hyMin hylim hyMax hM₁ (hQ_pos (j + 1)) (fun m _ ↦ hQ_pos m)
    exact Real.sqrt_lt_sqrt (mul_nonneg hpos1.le hpos2.le)
      (mul_lt_mul_of_pos_of_nonneg h1.le h2 hpos1 (hpos2.trans h2).le)

/-! ### Limits spacing and comparative statics -/

/-- Limits spacing $\Delta_j = \mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_{\max}} -
\mathcal{E}_{\mathrm{tot}|Q_j, y_{\min}}$ between the weakest conditional signal strength at
$Q_{j+1}$ and the strongest conditional signal strength at $Q_j$. -/
def limitsSpacing (r D tSym yMin yMax : ℝ) (M : ℕ) (Q : ℕ → ℝ) (k j : ℕ) : ℝ :=
  conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j + 1) -
    conditionalTotalSignal r D tSym yMin yMax yMin M Q k j

/-- Defining formula for `limitsSpacing`. -/
theorem limitsSpacing_def (r D tSym yMin yMax : ℝ) (M : ℕ) (Q : ℕ → ℝ) (k j : ℕ) :
    limitsSpacing r D tSym yMin yMax M Q k j =
      conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j + 1) -
        conditionalTotalSignal r D tSym yMin yMax yMin M Q k j := by
  rfl

/-- The limits spacing cancels $\mathcal{E}_{\mathrm{isi}}$ and reduces to
$Q_{j+1}\,h(y_{\max}, 1) - Q_j\,h(y_{\min}, 1)$. -/
theorem limitsSpacing_eq_sub_mul (r D tSym yMin yMax : ℝ) (M : ℕ) (Q : ℕ → ℝ) (k j : ℕ) :
    limitsSpacing r D tSym yMin yMax M Q k j =
      Q (j + 1) * channelImpulseResponse r D tSym yMax 1 -
        Q j * channelImpulseResponse r D tSym yMin 1 :=
  conditionalTotalSignal_sub_conditionalTotalSignal r D tSym yMin yMax yMax yMin M Q k (j + 1) j

/-- Closed-form expression for the limits spacing under `scaledReleaseConc` with
$\Gamma = \mathrm{concentrationRatio}$:
$\Delta_j = Q_0\,h(y_{\min}, 1)\,(\Gamma^j)^\rho\,(\Gamma^{\rho - 1} - 1)$. -/
theorem limitsSpacing_scaledReleaseConc {r D tSym yMin yMax Q0 rho : ℝ} (hr : 0 < r) (hD : 0 < D)
    (ht : 0 < tSym) (hyMin : 0 < yMin) (hyMax : 0 < yMax) (M k j : ℕ) :
    limitsSpacing r D tSym yMin yMax M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k j =
      Q0 * channelImpulseResponse r D tSym yMin 1 *
        (concentrationRatio r D tSym yMin yMax ^ j) ^ rho *
        (concentrationRatio r D tSym yMin yMax ^ (rho - 1) - 1) := by
  set Γ := concentrationRatio r D tSym yMin yMax
  have hΓ_pos : 0 < Γ := concentrationRatio_pos hr hD ht hyMin hyMax
  rw [limitsSpacing_eq_sub_mul, scaledReleaseConc_succ hΓ_pos.le, scaledReleaseConc_def]
  have hMaxMin : Γ ^ rho * channelImpulseResponse r D tSym yMax 1 =
      Γ ^ (rho - 1) * channelImpulseResponse r D tSym yMin 1 := by
    conv_lhs => rw [show rho = (rho - 1) + 1 by ring, Real.rpow_add_one hΓ_pos.ne']
    rw [mul_assoc, mul_comm Γ, channelImpulseResponse_yMax_mul_concentrationRatio hr hD ht hyMax]
  rw [mul_assoc (Q0 * (Γ ^ j) ^ rho), hMaxMin]
  ring

/-- When $\rho = 1$, the limits spacing vanishes ($\Delta_j = 0$). -/
theorem limitsSpacing_eq_zero_of_rho_eq_one {r D tSym yMin yMax Q0 rho : ℝ} {M k j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMax : 0 < yMax) (hrho : rho = 1) :
    limitsSpacing r D tSym yMin yMax M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k j = 0 := by
  rw [limitsSpacing_def, sub_eq_zero]
  exact (conditionalTotalSignal_yMin_eq_yMax_of_rho_eq_one hr hD ht hyMax hrho).symm

/-- When $\rho > 1$, the limits spacing is strictly positive ($\Delta_j > 0$). -/
theorem limitsSpacing_pos_of_one_lt_rho {r D tSym yMin yMax Q0 rho : ℝ} {M k j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q0) (hrho : 1 < rho) :
    0 < limitsSpacing r D tSym yMin yMax M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k j := by
  rw [limitsSpacing_def, sub_pos]
  exact conditionalTotalSignal_yMin_lt_yMax_of_one_lt_rho hr hD ht hyMin hylim hQ0 hrho

/-- When $\rho \ge 1$, the limits spacing is nonnegative ($\Delta_j \ge 0$). -/
theorem limitsSpacing_nonneg_of_one_le_rho {r D tSym yMin yMax Q0 rho : ℝ} {M k j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q0) (hrho : 1 ≤ rho) :
    0 ≤ limitsSpacing r D tSym yMin yMax M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k j := by
  rw [limitsSpacing_def, sub_nonneg]
  exact conditionalTotalSignal_yMin_le_yMax_of_one_le_rho hr hD ht hyMin hylim hQ0 hrho

/-- The limits spacing $\rho \mapsto \Delta_j(\rho)$ is strictly increasing on $[1, \infty)$. -/
theorem strictMonoOn_limitsSpacing_rho {r D tSym yMin yMax Q0 : ℝ} {M k j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q0) :
    StrictMonoOn
      (fun rho ↦
        limitsSpacing r D tSym yMin yMax M
          (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k j)
      (Set.Ici 1) := by
  intro ρ₁ (hρ₁ : 1 ≤ ρ₁) ρ₂ _ hlt
  simp_rw [limitsSpacing_scaledReleaseConc hr hD ht hyMin (hyMin.trans hylim)]
  set Γ := concentrationRatio r D tSym yMin yMax
  have hΓ_gt := one_lt_concentrationRatio hr hD ht hyMin hylim
  have hpow_le : (Γ ^ j) ^ ρ₁ ≤ (Γ ^ j) ^ ρ₂ :=
    Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hΓ_gt.le) hlt.le
  have hgap_nonneg := sub_nonneg.2 (Real.one_le_rpow hΓ_gt.le (sub_nonneg.2 hρ₁))
  have hgap_lt := sub_lt_sub_right
    (Real.rpow_lt_rpow_of_exponent_lt hΓ_gt (sub_lt_sub_right hlt 1)) 1
  have hprod_lt := mul_lt_mul_of_pos_of_nonneg hpow_le hgap_lt
    (Real.rpow_pos_of_pos (pow_pos (zero_lt_one.trans hΓ_gt) j) ρ₁)
    (hgap_nonneg.trans hgap_lt.le)
  simpa only [mul_assoc] using mul_lt_mul_of_pos_left hprod_lt
    (mul_pos hQ0 (channelImpulseResponse_pos hr hD ht hyMin le_rfl))

/-- For fixed $y_{\min} > 0$ and $\rho > 1$, the limits spacing
$y_{\max} \mapsto \Delta_j(y_{\max})$ is strictly increasing on $(y_{\min}, \infty)$. -/
theorem strictMonoOn_limitsSpacing_yMax {r D tSym yMin Q0 rho : ℝ} {M k j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hQ0 : 0 < Q0)
    (hrho : 1 < rho) :
    StrictMonoOn
      (fun yMax ↦
        limitsSpacing r D tSym yMin yMax M
          (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k j)
      (Set.Ioi yMin) := by
  intro y₁ (hy₁ : yMin < y₁) y₂ (hy₂ : yMin < y₂) hlt
  simp_rw [limitsSpacing_scaledReleaseConc hr hD ht hyMin (hyMin.trans hy₁),
    limitsSpacing_scaledReleaseConc hr hD ht hyMin (hyMin.trans hy₂)]
  set Γ₁ := concentrationRatio r D tSym yMin y₁
  set Γ₂ := concentrationRatio r D tSym yMin y₂
  have hΓ₁_gt := one_lt_concentrationRatio hr hD ht hyMin hy₁
  have hΓ₁_pos := zero_lt_one.trans hΓ₁_gt
  have hΓ_lt := strictMonoOn_concentrationRatio_yMax hr hD ht hyMin
    (hyMin.trans hy₁) (hyMin.trans hy₂) hlt
  have hpow_le := Real.rpow_le_rpow (pow_nonneg hΓ₁_pos.le j)
    (pow_le_pow_left₀ hΓ₁_pos.le hΓ_lt.le j) (zero_lt_one.trans hrho).le
  have hgap_nonneg := sub_nonneg.2 (Real.one_le_rpow hΓ₁_gt.le (sub_nonneg.2 hrho.le))
  have hgap_lt := sub_lt_sub_right (Real.rpow_lt_rpow hΓ₁_pos.le hΓ_lt (sub_pos.2 hrho)) 1
  have hprod_lt := mul_lt_mul_of_pos_of_nonneg hpow_le hgap_lt
    (Real.rpow_pos_of_pos (pow_pos hΓ₁_pos j) rho) (hgap_nonneg.trans hgap_lt.le)
  simpa only [mul_assoc] using mul_lt_mul_of_pos_left hprod_lt
    (mul_pos hQ0 (channelImpulseResponse_pos hr hD ht hyMin le_rfl))

/-- For fixed $y_{\max} > 0$ and $\rho > 1$, the limits spacing
$y_{\min} \mapsto \Delta_j(y_{\min})$ is strictly decreasing on $(0, y_{\max})$ as both
$h(y_{\min}, 1)$ and $\Gamma(y_{\min}, y_{\max})$ decrease with $y_{\min}$. -/
theorem strictAntiOn_limitsSpacing_yMin {r D tSym yMax Q0 rho : ℝ} {M k j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMax : 0 < yMax) (hQ0 : 0 < Q0)
    (hrho : 1 < rho) :
    StrictAntiOn
      (fun yMin ↦
        limitsSpacing r D tSym yMin yMax M
          (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k j)
      (Set.Ioo 0 yMax) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  dsimp only
  rw [limitsSpacing_scaledReleaseConc hr hD ht hy₂.1 hyMax,
    limitsSpacing_scaledReleaseConc hr hD ht hy₁.1 hyMax]
  set Γ₁ := concentrationRatio r D tSym y₁ yMax
  set Γ₂ := concentrationRatio r D tSym y₂ yMax
  have hΓ₂_gt := one_lt_concentrationRatio hr hD ht hy₂.1 hy₂.2
  have hΓ₂_pos := zero_lt_one.trans hΓ₂_gt
  have hΓ_lt := strictAntiOn_concentrationRatio_yMin hr hD ht hyMax hy₁.1 hy₂.1 hlt
  have hh_lt := strictAntiOn_channelImpulseResponse_one_dist hr hD ht hy₁.1 hy₂.1 hlt
  have hh₂_pos := channelImpulseResponse_pos hr hD ht hy₂.1 le_rfl
  have hpow_le := Real.rpow_le_rpow (pow_nonneg hΓ₂_pos.le j)
    (pow_le_pow_left₀ hΓ₂_pos.le hΓ_lt.le j) (zero_lt_one.trans hrho).le
  have hpow_pos := Real.rpow_pos_of_pos (pow_pos hΓ₂_pos j) rho
  have hgap_pos : 0 < Γ₂ ^ (rho - 1) - 1 := sub_pos.2 (Real.one_lt_rpow hΓ₂_gt (sub_pos.2 hrho))
  have hgap_lt := sub_lt_sub_right (Real.rpow_lt_rpow hΓ₂_pos.le hΓ_lt (sub_pos.2 hrho)) 1
  have hmul₁ := (mul_lt_mul_of_pos_right hh_lt hpow_pos).trans_le
    (mul_le_mul_of_nonneg_left hpow_le (hh₂_pos.trans hh_lt).le)
  have hmul₂ := mul_lt_mul_of_pos_of_nonneg hmul₁.le hgap_lt (mul_pos hh₂_pos hpow_pos)
    (hgap_pos.trans hgap_lt).le
  simpa only [mul_assoc] using mul_lt_mul_of_pos_left hmul₂ hQ0

/-- For $\rho > 1$, the limits spacing $j \mapsto \Delta_j$ is strictly increasing in the
threshold index $j$ ($\Delta_0 < \Delta_1 < \cdots$). -/
theorem strictMono_limitsSpacing_index {r D tSym yMin yMax Q0 rho : ℝ} {M k : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q0) (hrho : 1 < rho) :
    StrictMono
      (fun j ↦
        limitsSpacing r D tSym yMin yMax M
          (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k j) := by
  intro j₁ j₂ hlt
  simp_rw [limitsSpacing_scaledReleaseConc hr hD ht hyMin (hyMin.trans hylim)]
  set Γ := concentrationRatio r D tSym yMin yMax
  have hΓ_gt := one_lt_concentrationRatio hr hD ht hyMin hylim
  have hpow_lt := Real.rpow_lt_rpow (pow_nonneg (zero_lt_one.trans hΓ_gt).le j₁)
    (pow_lt_pow_right₀ hΓ_gt hlt) (zero_lt_one.trans hrho)
  have hgap_pos : 0 < Γ ^ (rho - 1) - 1 := sub_pos.2 (Real.one_lt_rpow hΓ_gt (sub_pos.2 hrho))
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpow_lt
    (mul_pos hQ0 (channelImpulseResponse_pos hr hD ht hyMin le_rfl))) hgap_pos

/-- Under fixed channel parameters with $0 < y_{\min} < y_{\max}$, $Q_0 > 0$, and $\rho \ge 1$,
the CSK-CT limits spacing $\Gamma \mapsto \Delta_j$ for `scaledReleaseConc Q0 Gamma rho` is
strictly increasing in $\Gamma$ on $[\Gamma_{\mathrm{chan}}, \infty)$ where
$\Gamma_{\mathrm{chan}} = \mathrm{concentrationRatio}$. -/
theorem strictMonoOn_limitsSpacing_scaledReleaseConc_gamma
    {r D tSym yMin yMax Q0 rho : ℝ} {M k j : ℕ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym)
    (hyMin : 0 < yMin) (hylim : yMin < yMax) (hQ0 : 0 < Q0) (hrho : 1 ≤ rho) :
    StrictMonoOn
      (fun Gamma ↦
        limitsSpacing r D tSym yMin yMax M (scaledReleaseConc Q0 Gamma rho) k j)
      (Set.Ici (concentrationRatio r D tSym yMin yMax)) := by
  intro Γ₁ (hΓ₁ : concentrationRatio r D tSym yMin yMax ≤ Γ₁) Γ₂ _ hlt
  set Γc := concentrationRatio r D tSym yMin yMax
  have hyMax : 0 < yMax := hyMin.trans hylim
  have hΓc_gt : 1 < Γc := one_lt_concentrationRatio hr hD ht hyMin hylim
  have hΓ₁_gt : 1 < Γ₁ := hΓc_gt.trans_le hΓ₁
  have hΓ₁_pos : 0 < Γ₁ := zero_lt_one.trans hΓ₁_gt
  have hrho_pos : 0 < rho := zero_lt_one.trans_le hrho
  have hhMax_pos := channelImpulseResponse_pos hr hD ht hyMax le_rfl
  have hrew : ∀ Gamma : ℝ, 0 ≤ Gamma →
      limitsSpacing r D tSym yMin yMax M (scaledReleaseConc Q0 Gamma rho) k j =
        Q0 * (Gamma ^ j) ^ rho *
          (Gamma ^ rho * channelImpulseResponse r D tSym yMax 1 -
            channelImpulseResponse r D tSym yMin 1) := by
    intro Gamma hG
    rw [limitsSpacing_eq_sub_mul, scaledReleaseConc_succ hG, scaledReleaseConc_def]
    ring
  dsimp only
  rw [hrew Γ₁ hΓ₁_pos.le, hrew Γ₂ (hΓ₁_pos.trans hlt).le]
  have hpow_le : (Γ₁ ^ j) ^ rho ≤ (Γ₂ ^ j) ^ rho :=
    Real.rpow_le_rpow (pow_nonneg hΓ₁_pos.le j) (pow_le_pow_left₀ hΓ₁_pos.le hlt.le j)
      hrho_pos.le
  have hpow_pos : 0 < (Γ₁ ^ j) ^ rho := Real.rpow_pos_of_pos (pow_pos hΓ₁_pos j) rho
  have hΓc_le_rpow : Γc ≤ Γ₁ ^ rho :=
    hΓ₁.trans (Real.self_le_rpow_of_one_le hΓ₁_gt.le hrho)
  have hgap_nonneg :
      0 ≤ Γ₁ ^ rho * channelImpulseResponse r D tSym yMax 1 -
        channelImpulseResponse r D tSym yMin 1 := by
    rw [sub_nonneg, ← channelImpulseResponse_yMax_mul_concentrationRatio hr hD ht hyMax, mul_comm]
    exact mul_le_mul_of_nonneg_right hΓc_le_rpow hhMax_pos.le
  have hgap_lt :
      Γ₁ ^ rho * channelImpulseResponse r D tSym yMax 1 -
          channelImpulseResponse r D tSym yMin 1 <
        Γ₂ ^ rho * channelImpulseResponse r D tSym yMax 1 -
          channelImpulseResponse r D tSym yMin 1 :=
    sub_lt_sub_right
      (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow hΓ₁_pos.le hlt hrho_pos) hhMax_pos) _
  have hprod_lt := mul_lt_mul_of_pos_of_nonneg hpow_le hgap_lt hpow_pos
    (hgap_nonneg.trans hgap_lt.le)
  simpa only [mul_assoc] using mul_lt_mul_of_pos_left hprod_lt hQ0

/-- For $Q_0 > 0$, $h_{\min} > 0$, and $\rho > 1$, the closed-form CSK-CT limits spacing
$\Gamma \mapsto Q_0\,h_{\min}\,(\Gamma^j)^\rho\,(\Gamma^{\rho - 1} - 1)$ is strictly increasing on
$(1, \infty)$. -/
theorem strictMonoOn_limitsSpacing_gamma_closedForm {Q0 hMin rho : ℝ} {j : ℕ} (hQ0 : 0 < Q0)
    (hhMin : 0 < hMin) (hrho : 1 < rho) :
    StrictMonoOn
      (fun Gamma : ℝ ↦ Q0 * hMin * (Gamma ^ j) ^ rho * (Gamma ^ (rho - 1) - 1))
      (Set.Ioi 1) := by
  intro Γ₁ (hΓ₁ : 1 < Γ₁) Γ₂ _ hlt
  have hΓ₁_pos : 0 < Γ₁ := zero_lt_one.trans hΓ₁
  have hpow_le : (Γ₁ ^ j) ^ rho ≤ (Γ₂ ^ j) ^ rho :=
    Real.rpow_le_rpow (pow_nonneg hΓ₁_pos.le j) (pow_le_pow_left₀ hΓ₁_pos.le hlt.le j)
      (zero_lt_one.trans hrho).le
  have hgap_pos : 0 < Γ₁ ^ (rho - 1) - 1 := sub_pos.2 (Real.one_lt_rpow hΓ₁ (sub_pos.2 hrho))
  have hgap_lt := sub_lt_sub_right (Real.rpow_lt_rpow hΓ₁_pos.le hlt (sub_pos.2 hrho)) 1
  have hprod_lt := mul_lt_mul_of_pos_of_nonneg hpow_le hgap_lt
    (Real.rpow_pos_of_pos (pow_pos hΓ₁_pos j) rho) (hgap_pos.le.trans hgap_lt.le)
  simpa only [mul_assoc] using mul_lt_mul_of_pos_left hprod_lt (mul_pos hQ0 hhMin)

/-! ### Closed-form ISI-free thresholds and Table II scaling -/

/-- Closed-form power expression for the ISI-free ($k = 0$) CSK-CT common threshold under
`scaledReleaseConc`:
$\tau_i = Q_0\,h(y_{\min}, 1)\,\Gamma^{i \rho + (\rho - 1) / 2}$. -/
theorem cskctThreshold_isiFree_eq_rpow {r D tSym yMin yMax Q0 rho : ℝ} {M i : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q0) (hM : 0 < M) :
    cskctThreshold r D tSym yMin yMax M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) rho 0 i =
      Q0 * channelImpulseResponse r D tSym yMin 1 *
        concentrationRatio r D tSym yMin yMax ^ ((i : ℝ) * rho + (rho - 1) / 2) := by
  set Γ := concentrationRatio r D tSym yMin yMax
  set hMin := channelImpulseResponse r D tSym yMin 1
  have hyMax : 0 < yMax := hyMin.trans hylim
  have hΓ_pos := concentrationRatio_pos hr hD ht hyMin hyMax
  have hhMin_pos := channelImpulseResponse_pos hr hD ht hyMin le_rfl
  have hsig_i : conditionalTotalSignal r D tSym yMin yMax yMin M
        (scaledReleaseConc Q0 Γ rho) 0 i =
      Q0 * Γ ^ ((i : ℝ) * rho) * hMin := by
    rw [conditionalTotalSignal_def, expectedISI_zero, add_zero,
      scaledReleaseConc_eq_rpow hΓ_pos.le]
  have hMaxMin : channelImpulseResponse r D tSym yMax 1 = hMin * Γ ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, eq_div_iff hΓ_pos.ne']
    exact channelImpulseResponse_yMax_mul_concentrationRatio hr hD ht hyMax
  have hsig_succ : conditionalTotalSignal r D tSym yMin yMax yMax M
        (scaledReleaseConc Q0 Γ rho) 0 (i + 1) =
      Q0 * Γ ^ ((i : ℝ) * rho + rho - 1) * hMin := by
    rw [conditionalTotalSignal_def, expectedISI_zero, add_zero,
      scaledReleaseConc_eq_rpow hΓ_pos.le, Nat.cast_add, Nat.cast_one, hMaxMin]
    have hpow : Γ ^ (((i : ℝ) + 1) * rho) * Γ ^ (-1 : ℝ) = Γ ^ ((i : ℝ) * rho + rho - 1) := by
      rw [← Real.rpow_add hΓ_pos]; congr 1; ring
    calc
      Q0 * Γ ^ (((i : ℝ) + 1) * rho) * (hMin * Γ ^ (-1 : ℝ))
        = Q0 * (Γ ^ (((i : ℝ) + 1) * rho) * Γ ^ (-1 : ℝ)) * hMin := by ring
      _ = Q0 * Γ ^ ((i : ℝ) * rho + rho - 1) * hMin := by rw [hpow]
  have hsq_pow : Γ ^ ((i : ℝ) * rho) * Γ ^ ((i : ℝ) * rho + rho - 1) =
      (Γ ^ ((i : ℝ) * rho + (rho - 1) / 2)) ^ 2 := by
    rw [← Real.rpow_add hΓ_pos, ← Real.rpow_natCast (Γ ^ _), ← Real.rpow_mul hΓ_pos.le]
    congr 1; norm_num; ring
  have hprod : Q0 * Γ ^ ((i : ℝ) * rho) * hMin * (Q0 * Γ ^ ((i : ℝ) * rho + rho - 1) * hMin) =
      (Q0 * hMin * Γ ^ ((i : ℝ) * rho + (rho - 1) / 2)) ^ 2 := by
    calc
      Q0 * Γ ^ ((i : ℝ) * rho) * hMin * (Q0 * Γ ^ ((i : ℝ) * rho + rho - 1) * hMin)
        = (Q0 * hMin) ^ 2 * (Γ ^ ((i : ℝ) * rho) * Γ ^ ((i : ℝ) * rho + rho - 1)) := by ring
      _ = (Q0 * hMin * Γ ^ ((i : ℝ) * rho + (rho - 1) / 2)) ^ 2 := by rw [hsq_pow]; ring
  rw [cskctThreshold_eq_sqrt hr hD ht hyMin hylim hQ0 hM, hsig_i, hsig_succ,
    hprod, Real.sqrt_sq (mul_nonneg (mul_nonneg hQ0.le hhMin_pos.le)
      (Real.rpow_nonneg hΓ_pos.le _))]

/-- Specialization of `cskctThreshold_lt_of_modulation_order_lt` to the scaled CSK-CT release
concentrations $Q_j = Q_0\,(\Gamma^j)^\rho$: under ISI ($k \ge 1$) with $1 \le M_1 < M_2$ and
$\rho > 0$, every CSK-CT threshold $\tau_j$ strictly increases with $M$ (in particular, $\tau_0$
is strictly larger in 4-CSK than in BCSK despite identical $Q_0$ and $Q_1$). -/
theorem cskctThreshold_scaledReleaseConc_lt_of_modulation_order_lt
    {r D tSym yMin yMax Q0 rho : ℝ} {M₁ M₂ k j : ℕ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym)
    (hyMin : 0 < yMin) (hylim : yMin < yMax) (hQ0 : 0 < Q0) (hrho : 0 < rho)
    (hM₁ : 1 ≤ M₁) (hlt : M₁ < M₂) (hk : 1 ≤ k) :
    cskctThreshold r D tSym yMin yMax M₁
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) rho k j <
      cskctThreshold r D tSym yMin yMax M₂
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) rho k j := by
  have hΓ_gt := one_lt_concentrationRatio hr hD ht hyMin hylim
  exact cskctThreshold_lt_of_modulation_order_lt hr hD ht hyMin hylim hM₁ hlt hk
    (fun m ↦ scaledReleaseConc_pos hQ0 (zero_lt_one.trans hΓ_gt) m)
    (strictMono_scaledReleaseConc_index hQ0 hΓ_gt hrho)

/-- For fixed $y_{\min} > 0$, $Q_0 > 0$, $\rho > 0$, and symbol index $j \ge 1$, the scaled
CSK-CT release concentration $y_{\max} \mapsto Q_j(y_{\max})$ is strictly increasing on
$(0, \infty)$. -/
theorem strictMonoOn_scaledReleaseConc_yMax {r D tSym yMin Q0 rho : ℝ} {j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hQ0 : 0 < Q0)
    (hrho : 0 < rho) (hj : 1 ≤ j) :
    StrictMonoOn
      (fun yMax ↦ scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho j)
      (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hΓ₁_pos : 0 < concentrationRatio r D tSym yMin y₁ :=
    concentrationRatio_pos hr hD ht hyMin hy₁
  have hΓ₂_pos : 0 < concentrationRatio r D tSym yMin y₂ :=
    concentrationRatio_pos hr hD ht hyMin hy₂
  exact strictMonoOn_scaledReleaseConc_gamma hQ0 hrho hj hΓ₁_pos hΓ₂_pos
    (strictMonoOn_concentrationRatio_yMax hr hD ht hyMin hy₁ hy₂ hlt)

/-- For fixed $y_{\min} > 0$, $Q_0 > 0$, $M \ge 1$, $\rho \ge 1$, and either $j \ge 1$ or
$\rho > 1$, the ISI-free ($k = 0$) CSK-CT common threshold $y_{\max} \mapsto \tau_j(y_{\max})$
is strictly increasing on $(y_{\min}, \infty)$. -/
theorem strictMonoOn_isiFree_cskctThreshold_yMax {r D tSym yMin Q0 rho : ℝ} {M j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hQ0 : 0 < Q0)
    (hM : 0 < M) (hrho : 1 ≤ rho) (hidx : 1 ≤ j ∨ 1 < rho) :
    StrictMonoOn
      (fun yMax ↦
        cskctThreshold r D tSym yMin yMax M
          (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) rho 0 j)
      (Set.Ioi yMin) := by
  intro y₁ (hy₁ : yMin < y₁) y₂ (hy₂ : yMin < y₂) hlt
  dsimp only
  rw [cskctThreshold_isiFree_eq_rpow hr hD ht hyMin hy₁ hQ0 hM,
    cskctThreshold_isiFree_eq_rpow hr hD ht hyMin hy₂ hQ0 hM]
  have hΓ₁_pos := concentrationRatio_pos hr hD ht hyMin (hyMin.trans hy₁)
  have hΓ_lt := strictMonoOn_concentrationRatio_yMax hr hD ht hyMin
    (hyMin.trans hy₁) (hyMin.trans hy₂) hlt
  have hexp_pos : 0 < (j : ℝ) * rho + (rho - 1) / 2 := by
    rcases hidx with hj | hgt
    · have hj_real : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      nlinarith
    · have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      nlinarith
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hΓ₁_pos.le hΓ_lt hexp_pos)
    (mul_pos hQ0 (channelImpulseResponse_pos hr hD ht hyMin le_rfl))

end Papers.arxiv_2310_13991

end
