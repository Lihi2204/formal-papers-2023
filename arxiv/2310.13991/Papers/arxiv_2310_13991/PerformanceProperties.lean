module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethungshan Shitiri, Ho-Shin Cho, "An
   $M$-ary Concentration Shift Keying with Common Detection Thresholds For Multitransmitter
   Molecular Communication", arXiv:2310.13991 (v2), https://arxiv.org/abs/2310.13991v2, DOI:
   https://doi.org/10.1109/JIOT.2024.3359999. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13991.CommonThresholds
public import Papers.arxiv_2310_13991.ErrorProbability
public import Papers.arxiv_2310_13991.TimeComplexity

/-!
# Performance Properties, Transmitter Grid, and ISI-Free Comparative Statics

This module formalizes the multitransmitter distance grid, end-to-end error probability bounds,
ISI-free comparative statics in the scaling exponent $\rho$, and simulation-grid verification from
Section VI of Shitiri and Cho (`arXiv:2310.13991v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_13991.gridTransmitterCount`,
  `Papers.arxiv_2310_13991.gridTransmitterDistance`,
  `Papers.arxiv_2310_13991.averageDistance`,
  `Papers.arxiv_2310_13991.avg_gridTransmitterDistance_eq_averageDistance`,
  `Papers.arxiv_2310_13991.integral_id_uniformMeasure_eq_averageDistance`,
  `Papers.arxiv_2310_13991.avg_gridTransmitterDistance_eq_integral_uniformMeasure`: Unit-spaced
  multitransmitter grid, midpoint distance $\bar{d} = (y_{\min} + y_{\max}) / 2$, and exact mean
  bridges to `TauCeti.Probability.uniformMeasure`.
* `Papers.arxiv_2310_13991.cskct_totalErrorProb_mem_Ioo`: End-to-end $(0, 1)$ bound on $P_e$.
* `Papers.arxiv_2310_13991.isiFree_margin_zero_yMin_eq`,
  `Papers.arxiv_2310_13991.strictMonoOn_isiFree_margin_zero_rho`,
  `Papers.arxiv_2310_13991.strictAntiOn_isiFree_symbolErrorProb_zero_rho`,
  `Papers.arxiv_2310_13991.strictAntiOn_isiFree_symbolErrorProb_rho`,
  `Papers.arxiv_2310_13991.strictAntiOn_isiFree_transmitterErrorProb_rho`,
  `Papers.arxiv_2310_13991.strictAntiOn_isiFree_totalErrorProb_rho`: Closed-form ISI-free
  margins and strict antitonicity in $\rho \in [1, \infty)$ across all symbols $j < M$, distances
  $y_m \in [y_{\min}, y_{\max}]$, and networks of $K \ge 1$ transmitters.
* `Papers.arxiv_2310_13991.table_gridTransmitterCount_eq`,
  `Papers.arxiv_2310_13991.table_averageDistance_eq`,
  `Papers.arxiv_2310_13991.table_isiFree_totalErrorProb_strictAntiOn_rho`,
  `Papers.arxiv_2310_13991.table_intendedDomain_joint_nonvacuity`: Concrete verification on the
  simulation grid parameters.

## Source correspondence

* Section VI, uniform $1\,\mu\mathrm{m}$ grid and $\bar{d}$:
  `gridTransmitterCount`, `gridTransmitterDistance`, `averageDistance`,
  `avg_gridTransmitterDistance_eq_averageDistance`,
  `integral_id_uniformMeasure_eq_averageDistance`,
  `avg_gridTransmitterDistance_eq_integral_uniformMeasure`.
* Section VI, Table I and Table II: `table_gridTransmitterCount_eq`, `table_averageDistance_eq`,
  `table_isiFree_totalErrorProb_strictAntiOn_rho`, `table_intendedDomain_joint_nonvacuity`.
* Section VI (`\label{sec_Results}`, `main.tex:666`), ISI-free $P_e$ improvement with $\rho$:
  `isiFree_margin_zero_yMin_eq`, `strictMonoOn_isiFree_margin_zero_rho`,
  `strictAntiOn_isiFree_symbolErrorProb_zero_rho`, `strictAntiOn_isiFree_symbolErrorProb_rho`,
  `strictAntiOn_isiFree_transmitterErrorProb_rho`, `strictAntiOn_isiFree_totalErrorProb_rho`.
-/

public section

noncomputable section

open Filter Set Real

namespace Papers.arxiv_2310_13991

/-! ### Uniformly spaced multitransmitter distance grid and `uniformMeasure` mean bridge -/

/-- Number of transmitters $K = y_{\max} - y_{\min} + 1$ in a uniformly unit-spaced distance grid
spanning integer distances from $y_{\min}$ to $y_{\max}$. -/
def gridTransmitterCount (yMin yMax : ℕ) : ℕ := yMax - yMin + 1

/-- Defining formula for `gridTransmitterCount`. -/
theorem gridTransmitterCount_def (yMin yMax : ℕ) :
    gridTransmitterCount yMin yMax = yMax - yMin + 1 := by rfl

/-- The number of transmitters in a distance grid is always strictly positive. -/
theorem gridTransmitterCount_pos (yMin yMax : ℕ) : 0 < gridTransmitterCount yMin yMax := by
  rw [gridTransmitterCount_def]; omega

/-- Cast of `gridTransmitterCount yMin yMax` to $\mathbb{R}$ when $y_{\min} \le y_{\max}$. -/
theorem cast_gridTransmitterCount {yMin yMax : ℕ} (h : yMin ≤ yMax) :
    (gridTransmitterCount yMin yMax : ℝ) = (yMax : ℝ) - (yMin : ℝ) + 1 := by
  rw [gridTransmitterCount_def, Nat.cast_add, Nat.cast_sub h, Nat.cast_one]

/-- Distance $y_k = y_{\min} + (k - 1)$ of the $k$-th transmitter ($k \in \{1, \ldots, K\}$) in a
unit-spaced transmitter grid starting at $y_{\min}$. -/
def gridTransmitterDistance (yMin : ℝ) (k : ℕ) : ℝ := yMin + ((k : ℝ) - 1)

/-- Defining formula for `gridTransmitterDistance`. -/
theorem gridTransmitterDistance_def (yMin : ℝ) (k : ℕ) :
    gridTransmitterDistance yMin k = yMin + ((k : ℝ) - 1) := by rfl

/-- The first transmitter ($k = 1$) in the grid is located at the minimum distance
$y_1 = y_{\min}$. -/
@[simp, grind =]
theorem gridTransmitterDistance_one (yMin : ℝ) : gridTransmitterDistance yMin 1 = yMin := by
  rw [gridTransmitterDistance_def, Nat.cast_one, sub_self, add_zero]

/-- When $y_{\min} \le y_{\max}$, the last transmitter ($k = K = y_{\max} - y_{\min} + 1$) in the
grid is located at the maximum distance $y_K = y_{\max}$. -/
theorem gridTransmitterDistance_last {yMin yMax : ℕ} (h : yMin ≤ yMax) :
    gridTransmitterDistance (yMin : ℝ) (gridTransmitterCount yMin yMax) = (yMax : ℝ) := by
  rw [gridTransmitterDistance_def, cast_gridTransmitterCount h]; ring

/-- Adjacent transmitters $k$ and $k + 1$ in the grid are spaced exactly $1$ unit apart:
$y_{k+1} - y_k = 1$. -/
theorem gridTransmitterDistance_sub_succ (yMin : ℝ) (k : ℕ) :
    gridTransmitterDistance yMin (k + 1) - gridTransmitterDistance yMin k = 1 := by
  rw [gridTransmitterDistance_def, gridTransmitterDistance_def, Nat.cast_add, Nat.cast_one]; ring

/-- The grid transmitter distance $k \mapsto y_k$ is strictly increasing in the transmitter index
$k$. -/
theorem strictMono_gridTransmitterDistance (yMin : ℝ) :
    StrictMono (gridTransmitterDistance yMin) := by
  intro k₁ k₂ hlt
  rw [gridTransmitterDistance_def, gridTransmitterDistance_def]
  have hcast : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.2 hlt
  linarith

/-- For $y_{\min} \le y_{\max}$ and every transmitter index
$k \in \{1, \ldots, y_{\max} - y_{\min} + 1\}$, the grid distance $y_k$ lies in the interval
$[y_{\min}, y_{\max}]$. -/
theorem gridTransmitterDistance_mem_Icc {yMin yMax k : ℕ} (h : yMin ≤ yMax)
    (hk : k ∈ Finset.Icc 1 (gridTransmitterCount yMin yMax)) :
    gridTransmitterDistance (yMin : ℝ) k ∈ Set.Icc (yMin : ℝ) (yMax : ℝ) := by
  rcases Finset.mem_Icc.1 hk with ⟨hk1, hkK⟩
  have hmono := (strictMono_gridTransmitterDistance (yMin : ℝ)).monotone
  exact ⟨by simpa [gridTransmitterDistance_one] using hmono hk1,
    by simpa [gridTransmitterDistance_last h] using hmono hkK⟩

/-- Average transmitter-receiver distance $\bar{d} = (y_{\min} + y_{\max}) / 2$. -/
def averageDistance (yMin yMax : ℝ) : ℝ := (yMin + yMax) / 2

/-- Defining formula for `averageDistance`. -/
theorem averageDistance_def (yMin yMax : ℝ) :
    averageDistance yMin yMax = (yMin + yMax) / 2 := by rfl

/-- When $y_{\min} \le y_{\max}$, the average distance $\bar{d}$ lies in
$[y_{\min}, y_{\max}]$. -/
theorem averageDistance_mem_Icc {yMin yMax : ℝ} (h : yMin ≤ yMax) :
    averageDistance yMin yMax ∈ Set.Icc yMin yMax := by
  rw [averageDistance_def, Set.mem_Icc]; constructor <;> linarith

/-- When $y_{\min} < y_{\max}$, the average distance $\bar{d}$ lies strictly inside
$(y_{\min}, y_{\max})$. -/
theorem averageDistance_mem_Ioo {yMin yMax : ℝ} (h : yMin < yMax) :
    averageDistance yMin yMax ∈ Set.Ioo yMin yMax := by
  rw [averageDistance_def, Set.mem_Ioo]; constructor <;> linarith

private theorem two_mul_sum_gridTransmitterDistance (yMin : ℝ) (K : ℕ) :
    2 * (∑ k ∈ Finset.Icc 1 K, gridTransmitterDistance yMin k) =
      (K : ℝ) * (2 * yMin + ((K : ℝ) - 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le K)), mul_add, ih,
      gridTransmitterDistance_def, Nat.cast_add, Nat.cast_one]
    ring

/-- The arithmetic mean of the $K = y_{\max} - y_{\min} + 1$ uniformly spaced grid transmitter
distances $y_1, \ldots, y_K$ equals the midpoint average distance
$\bar{d} = (y_{\min} + y_{\max}) / 2$. -/
theorem avg_gridTransmitterDistance_eq_averageDistance {yMin yMax : ℕ} (h : yMin ≤ yMax) :
    (1 / (gridTransmitterCount yMin yMax : ℝ)) *
        (∑ k ∈ Finset.Icc 1 (gridTransmitterCount yMin yMax),
          gridTransmitterDistance (yMin : ℝ) k) =
      averageDistance (yMin : ℝ) (yMax : ℝ) := by
  set K := gridTransmitterCount yMin yMax
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (gridTransmitterCount_pos yMin yMax)
  have hsum := two_mul_sum_gridTransmitterDistance (yMin : ℝ) K
  have hK_cast : (K : ℝ) = (yMax : ℝ) - (yMin : ℝ) + 1 := cast_gridTransmitterCount h
  rw [averageDistance_def]
  apply mul_left_cancel₀ (two_ne_zero' ℝ)
  calc
    2 * ((1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, gridTransmitterDistance (yMin : ℝ) k)
      = (1 / (K : ℝ)) * (2 * ∑ k ∈ Finset.Icc 1 K, gridTransmitterDistance (yMin : ℝ) k) := by
        ring
    _ = (1 / (K : ℝ)) * ((K : ℝ) * (2 * (yMin : ℝ) + ((K : ℝ) - 1))) := by rw [hsum]
    _ = 2 * (yMin : ℝ) + ((K : ℝ) - 1) := by
        rw [← mul_assoc, one_div_mul_cancel hK_pos.ne', one_mul]
    _ = 2 * (((yMin : ℝ) + (yMax : ℝ)) / 2) := by rw [hK_cast]; ring

/-- For $y_{\min} < y_{\max}$, the expectation of the distance coordinate under
`TauCeti.Probability.uniformMeasure` equals the midpoint average distance
$\bar{d} = (y_{\min} + y_{\max}) / 2$. -/
theorem integral_id_uniformMeasure_eq_averageDistance {yMin yMax : ℝ} (hylim : yMin < yMax) :
    ∫ y, y ∂TauCeti.Probability.uniformMeasure yMin yMax = averageDistance yMin yMax := by
  rw [TauCeti.Probability.integral_id_uniformMeasure hylim, averageDistance_def]

/-- For integer bounds $y_{\min} < y_{\max}$, the discrete arithmetic mean of the unit-spaced
transmitter grid distances equals the continuous expectation against
`TauCeti.Probability.uniformMeasure`. -/
theorem avg_gridTransmitterDistance_eq_integral_uniformMeasure {yMin yMax : ℕ}
    (h : yMin < yMax) :
    (1 / (gridTransmitterCount yMin yMax : ℝ)) *
        (∑ k ∈ Finset.Icc 1 (gridTransmitterCount yMin yMax),
          gridTransmitterDistance (yMin : ℝ) k) =
      ∫ y, y ∂TauCeti.Probability.uniformMeasure (yMin : ℝ) (yMax : ℝ) := by
  rw [avg_gridTransmitterDistance_eq_averageDistance h.le,
    integral_id_uniformMeasure_eq_averageDistance (Nat.cast_lt.2 h)]

/-! ### End-to-end CSK-CT error probability guarantees -/

/-- End-to-end network-wide error probability bound for CSK-CT: for valid channel parameters,
positive base release concentration $Q_0 > 0$, positive scaling exponent $\rho > 0$, modulation
order $M \ge 2$, and $K \ge 1$ transmitters at positive distances $y_1, \ldots, y_K > 0$, the
CSK-CT total error probability $P_e$ lies strictly inside $(0, 1)$. -/
theorem cskct_totalErrorProb_mem_Ioo {r D tSym yMin yMax Q0 rho : ℝ} {K M k : ℕ}
    {y : ℕ → ℝ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin)
    (hylim : yMin < yMax) (hQ0 : 0 < Q0) (hrho : 0 < rho) (hK : 1 ≤ K) (hM : 2 ≤ M)
    (hy : ∀ m ∈ Finset.Icc 1 K, 0 < y m) :
    let Q := scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho
    let tau := cskctThreshold r D tSym yMin yMax M Q rho k
    let mean := fun m j ↦ conditionalTotalSignal r D tSym yMin yMax (y m) M Q k j
    let stdDev :=
      fun m j ↦ Real.sqrt (conditionalTotalVariance r D tSym yMin yMax (y m) M Q k j)
    totalErrorProb K M tau mean stdDev ∈ Set.Ioo 0 1 := by
  intro Q tau mean stdDev
  have hΓ := concentrationRatio_pos hr hD ht hyMin (hyMin.trans hylim)
  have hQ_pos : ∀ j < M, 0 < Q j := fun j _ ↦ scaledReleaseConc_pos hQ0 hΓ j
  have hM_pos : 0 < M := Nat.zero_lt_of_lt hM
  have htau_mono : ∀ i, i + 2 < M → tau i < tau (i + 1) := fun i _ ↦
    strictMono_cskctThreshold hr hD ht hyMin hylim hQ0 hM_pos hrho (Nat.lt_succ_self i)
  have hstd_pos : ∀ m ∈ Finset.Icc 1 K, ∀ j < M, 0 < stdDev m j := fun m hm j hj ↦
    Real.sqrt_pos.2 (conditionalTotalVariance_pos hr hD ht hyMin hylim (hy m hm) hM_pos hQ_pos hj)
  exact ⟨totalErrorProb_pos hK hM tau mean stdDev,
    totalErrorProb_lt_one hK hM tau htau_mono mean hstd_pos⟩

/-! ### ISI-free ($k = 0$) threshold margins and $\rho$-monotonicity -/

/-- Closed-form ISI-free ($k = 0$) lower-boundary threshold margin at $y_{\min}$ for symbol $S_0$:
$$\tau_0 - \mathcal{E}_{\mathrm{tot}|Q_0, y_{\min}} =
  Q_0\,h(y_{\min}, 1)\,\left(\sqrt{\Gamma^{\rho - 1}} - 1\right).$$ -/
theorem isiFree_margin_zero_yMin_eq {r D tSym yMin yMax Q0 rho : ℝ} {M : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q0) (hM : 2 ≤ M) :
    let Q := scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho
    cskctThreshold r D tSym yMin yMax M Q rho 0 0 -
        conditionalTotalSignal r D tSym yMin yMax yMin M Q 0 0 =
      Q0 * channelImpulseResponse r D tSym yMin 1 *
        (Real.sqrt (concentrationRatio r D tSym yMin yMax ^ (rho - 1)) - 1) := by
  intro Q
  set Γ := concentrationRatio r D tSym yMin yMax
  have hyMax : 0 < yMax := hyMin.trans hylim
  have hΓ_pos : 0 < Γ := concentrationRatio_pos hr hD ht hyMin hyMax
  have hsig0 : conditionalTotalSignal r D tSym yMin yMax yMin M Q 0 0 =
      Q0 * channelImpulseResponse r D tSym yMin 1 := by simp [Q, conditionalTotalSignal_def]
  have hpow : Γ ^ rho = Γ * Γ ^ (rho - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hΓ_pos.ne' (rho - 1), sub_add_cancel]
  have hMaxMin : Γ * channelImpulseResponse r D tSym yMax 1 =
      channelImpulseResponse r D tSym yMin 1 := by
    rw [mul_comm]; exact channelImpulseResponse_yMax_mul_concentrationRatio hr hD ht hyMax
  have hsig1 : conditionalTotalSignal r D tSym yMin yMax yMax M Q 0 1 =
      Q0 * channelImpulseResponse r D tSym yMin 1 * Γ ^ (rho - 1) := by
    simp only [Q, conditionalTotalSignal_def, scaledReleaseConc_def, expectedISI_zero, add_zero,
      pow_one]
    calc
      Q0 * Γ ^ rho * channelImpulseResponse r D tSym yMax 1
        = Q0 * (Γ * Γ ^ (rho - 1)) * channelImpulseResponse r D tSym yMax 1 := by rw [hpow]
      _ = Q0 * (Γ * channelImpulseResponse r D tSym yMax 1) * Γ ^ (rho - 1) := by ring
      _ = Q0 * channelImpulseResponse r D tSym yMin 1 * Γ ^ (rho - 1) := by rw [hMaxMin]
  have hconst_pos : 0 < Q0 * channelImpulseResponse r D tSym yMin 1 :=
    mul_pos hQ0 (channelImpulseResponse_pos hr hD ht hyMin le_rfl)
  rw [cskctThreshold_eq_sqrt hr hD ht hyMin hylim hQ0 (Nat.zero_lt_of_lt hM), hsig0, hsig1]
  have hprod : Q0 * channelImpulseResponse r D tSym yMin 1 *
        (Q0 * channelImpulseResponse r D tSym yMin 1 * Γ ^ (rho - 1)) =
      (Q0 * channelImpulseResponse r D tSym yMin 1) ^ 2 * Γ ^ (rho - 1) := by ring
  rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hconst_pos.le]; ring

/-- In the absence of ISI ($k = 0$), the lower-boundary threshold margin at $y_{\min}$ for symbol
$S_0$ is strictly increasing in the scaling exponent $\rho$ on $[1, \infty)$. -/
theorem strictMonoOn_isiFree_margin_zero_rho {r D tSym yMin yMax Q0 : ℝ} {M : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q0) (hM : 2 ≤ M) :
    StrictMonoOn
      (fun rho ↦
        let Q := scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho
        cskctThreshold r D tSym yMin yMax M Q rho 0 0 -
          conditionalTotalSignal r D tSym yMin yMax yMin M Q 0 0)
      (Set.Ici 1) := by
  intro ρ₁ _ ρ₂ _ hlt
  simp_rw [isiFree_margin_zero_yMin_eq hr hD ht hyMin hylim hQ0 hM]
  set Γ := concentrationRatio r D tSym yMin yMax
  have hΓ_gt := one_lt_concentrationRatio hr hD ht hyMin hylim
  have hsqrt_lt := Real.sqrt_lt_sqrt (Real.rpow_nonneg (zero_le_one.trans hΓ_gt.le) _)
    (Real.rpow_lt_rpow_of_exponent_lt hΓ_gt (sub_lt_sub_right hlt 1))
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hsqrt_lt 1)
    (mul_pos hQ0 (channelImpulseResponse_pos hr hD ht hyMin le_rfl))

private theorem isiFree_signal_eq_rpow {r D tSym yMin yMax y Q0 rho : ℝ} {M j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax) :
    conditionalTotalSignal r D tSym yMin yMax y M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) 0 j =
      Q0 * concentrationRatio r D tSym yMin yMax ^ ((j : ℝ) * rho) *
        channelImpulseResponse r D tSym y 1 := by
  have hΓ := concentrationRatio_pos hr hD ht hyMin (hyMin.trans hylim)
  rw [conditionalTotalSignal_def, expectedISI_zero, add_zero, scaledReleaseConc_eq_rpow hΓ.le]

private theorem sqrt_conditionalTotalVariance_isiFree_eq
    {r D tSym yMin yMax ym Q0 rho : ℝ} {M j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q0) :
    Real.sqrt (conditionalTotalVariance r D tSym yMin yMax ym M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) 0 j) =
      concentrationRatio r D tSym yMin yMax ^ ((j : ℝ) * rho / 2) *
        (Real.sqrt Q0 * Real.sqrt (channelImpulseResponse r D tSym ym 1 *
          (1 - channelImpulseResponse r D tSym ym 1))) := by
  set Γ := concentrationRatio r D tSym yMin yMax
  set hm := channelImpulseResponse r D tSym ym 1
  have hΓ_pos := concentrationRatio_pos hr hD ht hyMin (hyMin.trans hylim)
  have hpow_sqrt : Real.sqrt (Γ ^ ((j : ℝ) * rho)) = Γ ^ ((j : ℝ) * rho / 2) := by
    have hsq : Γ ^ ((j : ℝ) * rho) = (Γ ^ ((j : ℝ) * rho / 2)) ^ 2 := by
      rw [← Real.rpow_natCast (Γ ^ _), ← Real.rpow_mul hΓ_pos.le]; congr 1; norm_num
    rw [hsq, Real.sqrt_sq (Real.rpow_nonneg hΓ_pos.le _)]
  rw [conditionalTotalVariance_def, isiVariance_zero, add_zero, conditionalSignalVariance_def,
    scaledReleaseConc_eq_rpow hΓ_pos.le]
  calc
    Real.sqrt (Q0 * Γ ^ ((j : ℝ) * rho) * hm * (1 - hm))
      = Real.sqrt (Γ ^ ((j : ℝ) * rho) * (Q0 * (hm * (1 - hm)))) := by ring_nf
    _ = Real.sqrt (Γ ^ ((j : ℝ) * rho)) * Real.sqrt (Q0 * (hm * (1 - hm))) :=
        Real.sqrt_mul (Real.rpow_nonneg hΓ_pos.le _) _
    _ = Γ ^ ((j : ℝ) * rho / 2) * (Real.sqrt Q0 * Real.sqrt (hm * (1 - hm))) := by
        rw [hpow_sqrt, Real.sqrt_mul hQ0.le]

private theorem isiFree_margin_norm_factor {Q0 c hm a b : ℝ} (hQ0 : 0 < Q0) (hc : c ≠ 0) :
    (Q0 * c * a - Q0 * c * b) /
        (Real.sqrt 2 * (c * (Real.sqrt Q0 * Real.sqrt (hm * (1 - hm))))) =
      (Real.sqrt Q0 / Real.sqrt (2 * hm * (1 - hm))) * (a - b) := by
  have hQ0_div : Q0 / Real.sqrt Q0 = Real.sqrt Q0 := by
    rw [div_eq_iff (Real.sqrt_pos.2 hQ0).ne', Real.mul_self_sqrt hQ0.le]
  have hden : Real.sqrt (2 * hm * (1 - hm)) = Real.sqrt 2 * Real.sqrt (hm * (1 - hm)) := by
    rw [mul_assoc, Real.sqrt_mul zero_le_two]
  calc
    (Q0 * c * a - Q0 * c * b) / (Real.sqrt 2 * (c * (Real.sqrt Q0 * Real.sqrt (hm * (1 - hm)))))
      = (c * ((Q0 / Real.sqrt Q0) * (1 / (Real.sqrt 2 * Real.sqrt (hm * (1 - hm)))) *
          (a - b))) / c := by ring
    _ = (Real.sqrt Q0 / Real.sqrt (2 * hm * (1 - hm))) * (a - b) := by
        rw [mul_div_cancel_left₀ _ hc, hQ0_div, ← hden]; ring

private theorem isiFree_margin_scale_lt {Q0 hm Γ a ρ₁ ρ₂ B₁ B₂ : ℝ} (hQ0 : 0 < Q0)
    (hhm_pos : 0 < hm) (hhm_lt : hm < 1) (hΓ : 1 < Γ) (ha : 0 ≤ a) (hρ : ρ₁ ≤ ρ₂)
    (hB1 : 0 ≤ B₁) (hB : B₁ < B₂) :
    (Real.sqrt Q0 / Real.sqrt (2 * hm * (1 - hm))) * (Γ ^ (a * ρ₁ / 2) * B₁) <
      (Real.sqrt Q0 / Real.sqrt (2 * hm * (1 - hm))) * (Γ ^ (a * ρ₂ / 2) * B₂) := by
  have hc : 0 < Real.sqrt Q0 / Real.sqrt (2 * hm * (1 - hm)) :=
    div_pos (Real.sqrt_pos.2 hQ0)
      (Real.sqrt_pos.2 (mul_pos (mul_pos zero_lt_two hhm_pos) (sub_pos.2 hhm_lt)))
  have hA : Γ ^ (a * ρ₁ / 2) ≤ Γ ^ (a * ρ₂ / 2) := Real.rpow_le_rpow_of_exponent_le hΓ.le
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hρ ha) zero_le_two)
  exact mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_of_nonneg hA hB (Real.rpow_pos_of_pos (zero_lt_one.trans hΓ) _)
      (hB1.trans hB.le)) hc

private theorem isiFree_upperStdMargin_eq {r D tSym yMin yMax ym Q0 rho : ℝ} {M j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q0) (hM : 0 < M) :
    let Γ := concentrationRatio r D tSym yMin yMax
    let Q := scaledReleaseConc Q0 Γ rho
    let hMin := channelImpulseResponse r D tSym yMin 1
    let hm := channelImpulseResponse r D tSym ym 1
    (cskctThreshold r D tSym yMin yMax M Q rho 0 j -
        conditionalTotalSignal r D tSym yMin yMax ym M Q 0 j) /
      (Real.sqrt 2 * Real.sqrt (conditionalTotalVariance r D tSym yMin yMax ym M Q 0 j)) =
      (Real.sqrt Q0 / Real.sqrt (2 * hm * (1 - hm))) *
        (Γ ^ ((j : ℝ) * rho / 2) * (Γ ^ ((rho - 1) / 2) * hMin - hm)) := by
  intro Γ Q hMin hm
  have hΓ_pos := concentrationRatio_pos hr hD ht hyMin (hyMin.trans hylim)
  have hpow1 : Γ ^ ((j : ℝ) * rho) = Γ ^ ((j : ℝ) * rho / 2) * Γ ^ ((j : ℝ) * rho / 2) := by
    rw [← Real.rpow_add hΓ_pos]; congr 1; ring
  have hpow2 : Γ ^ ((j : ℝ) * rho + (rho - 1) / 2) =
      Γ ^ ((j : ℝ) * rho / 2) * (Γ ^ ((j : ℝ) * rho / 2) * Γ ^ ((rho - 1) / 2)) := by
    rw [← Real.rpow_add hΓ_pos, ← Real.rpow_add hΓ_pos]; congr 1; ring
  rw [cskctThreshold_isiFree_eq_rpow hr hD ht hyMin hylim hQ0 hM,
    isiFree_signal_eq_rpow hr hD ht hyMin hylim,
    sqrt_conditionalTotalVariance_isiFree_eq hr hD ht hyMin hylim hQ0]
  have h1 : Q0 * hMin * Γ ^ ((j : ℝ) * rho + (rho - 1) / 2) =
      Q0 * Γ ^ ((j : ℝ) * rho / 2) *
        (Γ ^ ((j : ℝ) * rho / 2) * (Γ ^ ((rho - 1) / 2) * hMin)) := by
    rw [hpow2]; ring
  have h2 : Q0 * Γ ^ ((j : ℝ) * rho) * hm =
      Q0 * Γ ^ ((j : ℝ) * rho / 2) * (Γ ^ ((j : ℝ) * rho / 2) * hm) := by rw [hpow1]; ring
  rw [h1, h2, isiFree_margin_norm_factor hQ0 (Real.rpow_pos_of_pos hΓ_pos _).ne']; ring

private theorem strictMonoOn_isiFree_upperStdMargin_rho {r D tSym yMin yMax ym Q0 : ℝ}
    {M j : ℕ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin)
    (hylim : yMin < yMax) (hym : ym ∈ Set.Icc yMin yMax) (hQ0 : 0 < Q0) (hM : 0 < M) :
    StrictMonoOn
      (fun rho ↦
        let Q := scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho
        (cskctThreshold r D tSym yMin yMax M Q rho 0 j -
            conditionalTotalSignal r D tSym yMin yMax ym M Q 0 j) /
          (Real.sqrt 2 * Real.sqrt (conditionalTotalVariance r D tSym yMin yMax ym M Q 0 j)))
      (Set.Ici 1) := by
  intro ρ₁ (hρ₁ : 1 ≤ ρ₁) ρ₂ _ hlt
  dsimp only
  simp_rw [isiFree_upperStdMargin_eq hr hD ht hyMin hylim hQ0 hM]
  set Γ := concentrationRatio r D tSym yMin yMax
  set hMin := channelImpulseResponse r D tSym yMin 1
  set hm := channelImpulseResponse r D tSym ym 1
  have hym_pos : 0 < ym := hyMin.trans_le hym.1
  have hΓ_gt := one_lt_concentrationRatio hr hD ht hyMin hylim
  have hhMin_pos := channelImpulseResponse_pos hr hD ht hyMin le_rfl
  have hhm_pos := channelImpulseResponse_pos hr hD ht hym_pos le_rfl
  have hhm_lt := channelImpulseResponse_lt_one hr hD ht hym_pos le_rfl
  have hhm_le : hm ≤ hMin :=
    (strictAntiOn_channelImpulseResponse_one_dist hr hD ht).antitoneOn hyMin hym_pos hym.1
  have hB1 : 0 ≤ Γ ^ ((ρ₁ - 1) / 2) * hMin - hm := by
    have hpow_ge : 1 ≤ Γ ^ ((ρ₁ - 1) / 2) :=
      Real.one_le_rpow hΓ_gt.le (by linarith : 0 ≤ (ρ₁ - 1) / 2)
    linarith [mul_le_mul_of_nonneg_right hpow_ge hhMin_pos.le]
  have hB : Γ ^ ((ρ₁ - 1) / 2) * hMin - hm < Γ ^ ((ρ₂ - 1) / 2) * hMin - hm :=
    sub_lt_sub_right (mul_lt_mul_of_pos_right
      (Real.rpow_lt_rpow_of_exponent_lt hΓ_gt (by linarith)) hhMin_pos) hm
  exact isiFree_margin_scale_lt hQ0 hhm_pos hhm_lt hΓ_gt (Nat.cast_nonneg j) hlt.le hB1 hB

private theorem isiFree_lowerStdMargin_eq {r D tSym yMin yMax ym Q0 rho : ℝ} {M j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q0) (hM : 0 < M) (hj1 : 1 ≤ j) :
    let Γ := concentrationRatio r D tSym yMin yMax
    let Q := scaledReleaseConc Q0 Γ rho
    let hMin := channelImpulseResponse r D tSym yMin 1
    let hm := channelImpulseResponse r D tSym ym 1
    (conditionalTotalSignal r D tSym yMin yMax ym M Q 0 j -
        cskctThreshold r D tSym yMin yMax M Q rho 0 (j - 1)) /
      (Real.sqrt 2 * Real.sqrt (conditionalTotalVariance r D tSym yMin yMax ym M Q 0 j)) =
      (Real.sqrt Q0 / Real.sqrt (2 * hm * (1 - hm))) *
        (Γ ^ (((j - 1 : ℕ) : ℝ) * rho / 2) *
          (Γ ^ (rho / 2) * hm - Γ ^ ((-1 : ℝ) / 2) * hMin)) := by
  intro Γ Q hMin hm
  have hΓ_pos := concentrationRatio_pos hr hD ht hyMin (hyMin.trans hylim)
  have hj_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
  have hpow1 : Γ ^ ((j : ℝ) * rho) =
      Γ ^ ((j : ℝ) * rho / 2) * (Γ ^ (((j - 1 : ℕ) : ℝ) * rho / 2) * Γ ^ (rho / 2)) := by
    rw [← Real.rpow_add hΓ_pos, ← Real.rpow_add hΓ_pos, hj_cast]; congr 1; ring
  have hpow2 : Γ ^ (((j - 1 : ℕ) : ℝ) * rho + (rho - 1) / 2) =
      Γ ^ ((j : ℝ) * rho / 2) * (Γ ^ (((j - 1 : ℕ) : ℝ) * rho / 2) * Γ ^ ((-1 : ℝ) / 2)) := by
    rw [← Real.rpow_add hΓ_pos, ← Real.rpow_add hΓ_pos, hj_cast]; congr 1; ring
  rw [cskctThreshold_isiFree_eq_rpow hr hD ht hyMin hylim hQ0 hM,
    isiFree_signal_eq_rpow hr hD ht hyMin hylim,
    sqrt_conditionalTotalVariance_isiFree_eq hr hD ht hyMin hylim hQ0]
  have h1 : Q0 * Γ ^ ((j : ℝ) * rho) * hm = Q0 * Γ ^ ((j : ℝ) * rho / 2) *
      (Γ ^ (((j - 1 : ℕ) : ℝ) * rho / 2) * (Γ ^ (rho / 2) * hm)) := by rw [hpow1]; ring
  have h2 : Q0 * hMin * Γ ^ (((j - 1 : ℕ) : ℝ) * rho + (rho - 1) / 2) =
      Q0 * Γ ^ ((j : ℝ) * rho / 2) *
        (Γ ^ (((j - 1 : ℕ) : ℝ) * rho / 2) * (Γ ^ ((-1 : ℝ) / 2) * hMin)) := by
    rw [hpow2]; ring
  rw [h1, h2, isiFree_margin_norm_factor hQ0 (Real.rpow_pos_of_pos hΓ_pos _).ne']; ring

private theorem strictMonoOn_isiFree_lowerStdMargin_rho {r D tSym yMin yMax ym Q0 : ℝ}
    {M j : ℕ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin)
    (hylim : yMin < yMax) (hym : ym ∈ Set.Icc yMin yMax) (hQ0 : 0 < Q0) (hM : 0 < M)
    (hj1 : 1 ≤ j) :
    StrictMonoOn
      (fun rho ↦
        let Q := scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho
        (conditionalTotalSignal r D tSym yMin yMax ym M Q 0 j -
            cskctThreshold r D tSym yMin yMax M Q rho 0 (j - 1)) /
          (Real.sqrt 2 * Real.sqrt (conditionalTotalVariance r D tSym yMin yMax ym M Q 0 j)))
      (Set.Ici 1) := by
  intro ρ₁ (hρ₁ : 1 ≤ ρ₁) ρ₂ _ hlt
  dsimp only
  simp_rw [isiFree_lowerStdMargin_eq hr hD ht hyMin hylim hQ0 hM hj1]
  set Γ := concentrationRatio r D tSym yMin yMax
  set hMin := channelImpulseResponse r D tSym yMin 1
  set hm := channelImpulseResponse r D tSym ym 1
  set hMax := channelImpulseResponse r D tSym yMax 1
  have hyMax : 0 < yMax := hyMin.trans hylim
  have hym_pos : 0 < ym := hyMin.trans_le hym.1
  have hΓ_gt := one_lt_concentrationRatio hr hD ht hyMin hylim
  have hΓ_pos := zero_lt_one.trans hΓ_gt
  have hhm_pos := channelImpulseResponse_pos hr hD ht hym_pos le_rfl
  have hhm_lt := channelImpulseResponse_lt_one hr hD ht hym_pos le_rfl
  have hhMax_le : hMax ≤ hm :=
    (strictAntiOn_channelImpulseResponse_one_dist hr hD ht).antitoneOn hym_pos hyMax hym.2
  have hB1 : 0 ≤ Γ ^ (ρ₁ / 2) * hm - Γ ^ ((-1 : ℝ) / 2) * hMin := by
    have hMaxMin : hMin = Γ * hMax :=
      (mul_comm Γ hMax ▸ channelImpulseResponse_yMax_mul_concentrationRatio hr hD ht hyMax).symm
    have hterm : Γ ^ ((-1 : ℝ) / 2) * hMin = Γ ^ ((1 : ℝ) / 2) * hMax := by
      rw [hMaxMin, ← mul_assoc]
      congr 1
      calc
        Γ ^ ((-1 : ℝ) / 2) * Γ = Γ ^ ((-1 : ℝ) / 2) * Γ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = Γ ^ ((-1 : ℝ) / 2 + 1) := (Real.rpow_add hΓ_pos _ _).symm
        _ = Γ ^ ((1 : ℝ) / 2) := by ring_nf
    have h1 : Γ ^ ((1 : ℝ) / 2) * hMax ≤ Γ ^ ((1 : ℝ) / 2) * hm :=
      mul_le_mul_of_nonneg_left hhMax_le (Real.rpow_nonneg hΓ_pos.le _)
    have h2 : Γ ^ ((1 : ℝ) / 2) * hm ≤ Γ ^ (ρ₁ / 2) * hm :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hΓ_gt.le (by linarith))
        hhm_pos.le
    rw [hterm]; linarith
  have hB : Γ ^ (ρ₁ / 2) * hm - Γ ^ ((-1 : ℝ) / 2) * hMin <
      Γ ^ (ρ₂ / 2) * hm - Γ ^ ((-1 : ℝ) / 2) * hMin :=
    sub_lt_sub_right (mul_lt_mul_of_pos_right
      (Real.rpow_lt_rpow_of_exponent_lt hΓ_gt (by linarith)) hhm_pos) _
  exact isiFree_margin_scale_lt hQ0 hhm_pos hhm_lt hΓ_gt (Nat.cast_nonneg (j - 1)) hlt.le hB1 hB

/-- In the absence of ISI ($k = 0$), for every modulation order $M \ge 2$, every symbol index
$j < M$, and every transmitter distance $y_m \in [y_{\min}, y_{\max}]$, the symbol error
probability $P_{e, m}(S_j)$ is strictly decreasing in the scaling exponent $\rho$ on
$[1, \infty)$. -/
theorem strictAntiOn_isiFree_symbolErrorProb_rho {r D tSym yMin yMax ym Q0 : ℝ} {M j : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hym : ym ∈ Set.Icc yMin yMax) (hQ0 : 0 < Q0) (hM : 2 ≤ M) (hj : j < M) :
    StrictAntiOn
      (fun rho ↦
        let Q := scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho
        symbolErrorProb M (cskctThreshold r D tSym yMin yMax M Q rho 0)
          (conditionalTotalSignal r D tSym yMin yMax ym M Q 0 j)
          (Real.sqrt (conditionalTotalVariance r D tSym yMin yMax ym M Q 0 j)) j)
      (Set.Ici 1) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  dsimp only
  have hM_pos : 0 < M := Nat.zero_lt_of_lt hM
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp_rw [symbolErrorProb_zero]
    have hm_lt := strictMonoOn_isiFree_upperStdMargin_rho (j := 0) hr hD ht hyMin hylim hym
      hQ0 hM_pos hρ₁ hρ₂ hlt
    exact mul_lt_mul_of_pos_left (TauCeti.Real.strictAnti_erfc hm_lt) (by norm_num)
  · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hjlt | hjeq
    · simp_rw [symbolErrorProb_interior hjpos hjlt]
      have hlow_lt := strictMonoOn_isiFree_lowerStdMargin_rho hr hD ht hyMin hylim hym hQ0 hM_pos
        hjpos hρ₁ hρ₂ hlt
      have hup_lt := strictMonoOn_isiFree_upperStdMargin_rho (j := j) hr hD ht hyMin hylim hym
        hQ0 hM_pos hρ₁ hρ₂ hlt
      exact add_lt_add
        (mul_lt_mul_of_pos_left (TauCeti.Real.strictAnti_erfc hlow_lt) (by norm_num))
        (mul_lt_mul_of_pos_left (TauCeti.Real.strictAnti_erfc hup_lt) (by norm_num))
    · have hj_eq : j = M - 1 := by omega
      subst hj_eq
      simp_rw [symbolErrorProb_last hM, show M - 2 = M - 1 - 1 by omega]
      have hlow_lt := strictMonoOn_isiFree_lowerStdMargin_rho hr hD ht hyMin hylim hym hQ0 hM_pos
        hjpos hρ₁ hρ₂ hlt
      exact mul_lt_mul_of_pos_left (TauCeti.Real.strictAnti_erfc hlow_lt) (by norm_num)

/-- In the absence of ISI ($k = 0$), the lower-boundary symbol error probability
$P_{e, 1}(S_0)$ at distance $y_{\min}$ is strictly decreasing in the scaling exponent $\rho$ on
$[1, \infty)$. -/
theorem strictAntiOn_isiFree_symbolErrorProb_zero_rho {r D tSym yMin yMax Q0 : ℝ} {M : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q0) (hM : 2 ≤ M) :
    StrictAntiOn
      (fun rho ↦
        let Q := scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho
        symbolErrorProb M (cskctThreshold r D tSym yMin yMax M Q rho 0)
          (conditionalTotalSignal r D tSym yMin yMax yMin M Q 0 0)
          (Real.sqrt (conditionalTotalVariance r D tSym yMin yMax yMin M Q 0 0)) 0)
      (Set.Ici 1) :=
  strictAntiOn_isiFree_symbolErrorProb_rho hr hD ht hyMin hylim (Set.left_mem_Icc.2 hylim.le)
    hQ0 hM (Nat.zero_lt_of_lt hM)

/-- In the absence of ISI ($k = 0$), for every modulation order $M \ge 2$ and every transmitter
distance $y_m \in [y_{\min}, y_{\max}]$, the per-transmitter error probability $P_{e, m}$ is
strictly decreasing in the scaling exponent $\rho$ on $[1, \infty)$. -/
theorem strictAntiOn_isiFree_transmitterErrorProb_rho {r D tSym yMin yMax ym Q0 : ℝ} {M : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hym : ym ∈ Set.Icc yMin yMax) (hQ0 : 0 < Q0) (hM : 2 ≤ M) :
    StrictAntiOn
      (fun rho ↦
        let Q := scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho
        transmitterErrorProb M (cskctThreshold r D tSym yMin yMax M Q rho 0)
          (fun j ↦ conditionalTotalSignal r D tSym yMin yMax ym M Q 0 j)
          (fun j ↦ Real.sqrt (conditionalTotalVariance r D tSym yMin yMax ym M Q 0 j)))
      (Set.Ici 1) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  dsimp only
  rw [transmitterErrorProb_def, transmitterErrorProb_def]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  refine mul_lt_mul_of_pos_left
    (Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 (by omega)) fun j hj ↦ ?_)
    (one_div_pos.2 hM_pos)
  exact strictAntiOn_isiFree_symbolErrorProb_rho hr hD ht hyMin hylim hym hQ0 hM
    (Finset.mem_range.1 hj) hρ₁ hρ₂ hlt

/-- In the absence of ISI ($k = 0$), for every network of $K \ge 1$ transmitters at distances
$y_1, \ldots, y_K \in [y_{\min}, y_{\max}]$ and every modulation order $M \ge 2$, the
network-wide total error probability $P_e$ is strictly decreasing in the scaling exponent $\rho$
on $[1, \infty)$. -/
theorem strictAntiOn_isiFree_totalErrorProb_rho {r D tSym yMin yMax Q0 : ℝ} {K M : ℕ}
    {y : ℕ → ℝ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin)
    (hylim : yMin < yMax) (hQ0 : 0 < Q0) (hK : 1 ≤ K) (hM : 2 ≤ M)
    (hy : ∀ m ∈ Finset.Icc 1 K, y m ∈ Set.Icc yMin yMax) :
    StrictAntiOn
      (fun rho ↦
        let Q := scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho
        totalErrorProb K M (cskctThreshold r D tSym yMin yMax M Q rho 0)
          (fun m j ↦ conditionalTotalSignal r D tSym yMin yMax (y m) M Q 0 j)
          (fun m j ↦ Real.sqrt (conditionalTotalVariance r D tSym yMin yMax (y m) M Q 0 j)))
      (Set.Ici 1) := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ hlt
  dsimp only
  rw [totalErrorProb_def, totalErrorProb_def]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  refine mul_lt_mul_of_pos_left
    (Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.2 hK) fun m hm ↦ ?_)
    (one_div_pos.2 hK_pos)
  exact strictAntiOn_isiFree_transmitterErrorProb_rho hr hD ht hyMin hylim (hy m hm) hQ0 hM
    hρ₁ hρ₂ hlt

/-! ### Concrete simulation parameter grid and intended-domain verification -/

/-- Exact transmitter counts $K = y_{\max} - y_{\min} + 1 \in \{12, 13, 14, 15, 16\}$ for
$y_{\min} = 6\,\mu\mathrm{m}$ and $y_{\max} \in \{17, 18, 19, 20, 21\}\,\mu\mathrm{m}$. -/
theorem table_gridTransmitterCount_eq :
    gridTransmitterCount 6 17 = 12 ∧
    gridTransmitterCount 6 18 = 13 ∧
    gridTransmitterCount 6 19 = 14 ∧
    gridTransmitterCount 6 20 = 15 ∧
    gridTransmitterCount 6 21 = 16 := by decide

/-- Exact average distances $\bar{d} \in \{11.5, 12, 12.5, 13, 13.5\}\,\mu\mathrm{m}$ for
$y_{\min} = 6\,\mu\mathrm{m}$ and $y_{\max} \in \{17, 18, 19, 20, 21\}\,\mu\mathrm{m}$. -/
theorem table_averageDistance_eq :
    averageDistance 6 17 = 11.5 ∧
    averageDistance 6 18 = 12 ∧
    averageDistance 6 19 = 12.5 ∧
    averageDistance 6 20 = 13 ∧
    averageDistance 6 21 = 13.5 := by
  simp only [averageDistance_def]; norm_num

/-- Strict antitonicity of the ISI-free ($k = 0$) network-wide error probability $P_e(\rho)$ on
$[1, \infty)$ over the $K = 14$ unit-spaced transmitter grid ($y_{\min} = 6\,\mu\mathrm{m}$,
$y_{\max} = 19\,\mu\mathrm{m}$, $r = 5\,\mu\mathrm{m}$, $D = 79.4\,\mu\mathrm{m}^2/\mathrm{s}$,
$t_{\mathrm{sym}} = 21.12\,\mathrm{s}$, $Q_0 = 1000$, $M = 4$). -/
theorem table_isiFree_totalErrorProb_strictAntiOn_rho :
    let r : ℝ := 5
    let D : ℝ := 79.4
    let tSym : ℝ := 21.12
    let yMin : ℝ := 6
    let yMax : ℝ := 19
    let Q0 : ℝ := 1000
    let M : ℕ := 4
    let K : ℕ := gridTransmitterCount 6 19
    let Γ := concentrationRatio r D tSym yMin yMax
    StrictAntiOn
      (fun rho ↦
        let Q := scaledReleaseConc Q0 Γ rho
        totalErrorProb K M (cskctThreshold r D tSym yMin yMax M Q rho 0)
          (fun m j ↦
            conditionalTotalSignal r D tSym yMin yMax (gridTransmitterDistance yMin m) M Q 0 j)
          (fun m j ↦ Real.sqrt
            (conditionalTotalVariance r D tSym yMin yMax
              (gridTransmitterDistance yMin m) M Q 0 j)))
      (Set.Ici 1) := by
  intro r D tSym yMin yMax Q0 M K Γ
  refine strictAntiOn_isiFree_totalErrorProb_rho (r := r) (D := D) (tSym := tSym) (yMin := yMin)
    (yMax := yMax) (Q0 := Q0) (K := K) (M := M) (by norm_num [r]) (by norm_num [D])
    (by norm_num [tSym]) (by norm_num [yMin]) (by norm_num [yMin, yMax]) (by norm_num [Q0])
    (by decide) (by decide) fun m hm ↦ ?_
  simpa [yMin, yMax, K] using
    gridTransmitterDistance_mem_Icc (yMin := 6) (yMax := 19) (by decide) hm

/-- Joint intended-domain non-vacuity check on the benchmark 4-CSK operating point
($r = 5\,\mu\mathrm{m}$, $D = 79.4\,\mu\mathrm{m}^2/\mathrm{s}$,
$t_{\mathrm{sym}} = 21.12\,\mathrm{s}$, $y_{\min} = 6\,\mu\mathrm{m}$,
$y_{\max} = 19\,\mu\mathrm{m}$, $K = 14$, $\bar{d} = 12.5\,\mu\mathrm{m}$, $Q_0 = 1000$,
$\rho = 1.24$, $M = 4$): verifies simultaneously that $\Gamma > 1$, the release concentrations
$Q_j$ ($j < M$) are strictly increasing, the limits spacings $\Delta_j$ ($j + 1 < M$) are
strictly positive and strictly increasing in index, every transmitter's conditional signal levels
are strictly separated by the common thresholds $\tau_0 < \tau_1 < \tau_2$, CSK-CT requires
strictly fewer threshold and CIR evaluations than benchmark CSK, the total error probability
$P_e$ lies in $(0, 1)$, and the ISI-free error probability is strictly decreasing in
$\rho \in [1, \infty)$. -/
theorem table_intendedDomain_joint_nonvacuity :
    let r : ℝ := 5
    let D : ℝ := 79.4
    let tSym : ℝ := 21.12
    let yMin : ℝ := 6
    let yMax : ℝ := 19
    let Q0 : ℝ := 1000
    let rho : ℝ := 1.24
    let M : ℕ := 4
    let K : ℕ := gridTransmitterCount 6 19
    let k : ℕ := K - 1
    let Γ := concentrationRatio r D tSym yMin yMax
    let Q := scaledReleaseConc Q0 Γ rho
    let tau := cskctThreshold r D tSym yMin yMax M Q rho k
    1 < Γ ∧
    (∀ j₁ j₂, j₁ < j₂ → j₂ < M → Q j₁ < Q j₂) ∧
    (∀ j, j + 1 < M → 0 < limitsSpacing r D tSym yMin yMax M Q k j) ∧
    (∀ j₁ j₂, j₁ < j₂ → j₂ + 1 < M →
      limitsSpacing r D tSym yMin yMax M Q k j₁ <
        limitsSpacing r D tSym yMin yMax M Q k j₂) ∧
    (∀ m ∈ Finset.Icc 1 K, ∀ j, j + 1 < M →
      conditionalTotalSignal r D tSym yMin yMax (gridTransmitterDistance yMin m) M Q k j <
          tau j ∧
        tau j <
          conditionalTotalSignal r D tSym yMin yMax
            (gridTransmitterDistance yMin m) M Q k (j + 1)) ∧
    (∀ j₁ j₂, j₁ < j₂ → j₂ + 1 < M → tau j₁ < tau j₂) ∧
    cskctThresholdCount M < benchmarkThresholdCount K M ∧
    cskctCIRCount < benchmarkCIRCount K ∧
    totalErrorProb K M tau
        (fun m j ↦
          conditionalTotalSignal r D tSym yMin yMax (gridTransmitterDistance yMin m) M Q k j)
        (fun m j ↦ Real.sqrt
          (conditionalTotalVariance r D tSym yMin yMax (gridTransmitterDistance yMin m) M Q k j))
      ∈ Set.Ioo 0 1 ∧
    StrictAntiOn
      (fun rho' ↦
        let Q' := scaledReleaseConc Q0 Γ rho'
        totalErrorProb K M (cskctThreshold r D tSym yMin yMax M Q' rho' 0)
          (fun m j ↦
            conditionalTotalSignal r D tSym yMin yMax (gridTransmitterDistance yMin m) M Q' 0 j)
          (fun m j ↦ Real.sqrt
            (conditionalTotalVariance r D tSym yMin yMax
              (gridTransmitterDistance yMin m) M Q' 0 j)))
      (Set.Ici 1) := by
  intro r D tSym yMin yMax Q0 rho M K k Γ Q tau
  have hr : 0 < r := by norm_num [r]
  have hD : 0 < D := by norm_num [D]
  have ht : 0 < tSym := by norm_num [tSym]
  have hyMin : 0 < yMin := by norm_num [yMin]
  have hylim : yMin < yMax := by norm_num [yMin, yMax]
  have hQ0 : 0 < Q0 := by norm_num [Q0]
  have hrho : 1 < rho := by norm_num [rho]
  have hrho_pos : 0 < rho := zero_lt_one.trans hrho
  have hM : 2 ≤ M := by decide
  have hM_pos : 0 < M := by decide
  have hK : 1 ≤ K := by decide
  have hym : ∀ m ∈ Finset.Icc 1 K, gridTransmitterDistance yMin m ∈ Set.Icc yMin yMax :=
    fun m hm ↦ by
      simpa [yMin, yMax, K] using
        gridTransmitterDistance_mem_Icc (yMin := 6) (yMax := 19) (by decide) hm
  refine ⟨one_lt_concentrationRatio hr hD ht hyMin hylim,
    fun j₁ j₂ hlt _ ↦
      strictMono_scaledReleaseConc_index hQ0 (one_lt_concentrationRatio hr hD ht hyMin hylim)
        hrho_pos hlt,
    fun j _ ↦ limitsSpacing_pos_of_one_lt_rho hr hD ht hyMin hylim hQ0 hrho,
    fun j₁ j₂ hlt _ ↦ strictMono_limitsSpacing_index hr hD ht hyMin hylim hQ0 hrho hlt,
    fun m hm j hj ↦ ⟨conditionalTotalSignal_lt_cskctThreshold hr hD ht hyMin hylim (hym m hm)
        hQ0 hM_pos hj hrho,
      cskctThreshold_lt_conditionalTotalSignal_succ hr hD ht hyMin hylim (hym m hm)
        hQ0 hM_pos hj hrho⟩,
    fun j₁ j₂ hlt _ ↦ strictMono_cskctThreshold hr hD ht hyMin hylim hQ0 hM_pos hrho_pos hlt,
    cskctThresholdCount_lt_benchmarkThresholdCount (by decide) hM,
    cskctCIRCount_lt_benchmarkCIRCount (by decide),
    cskct_totalErrorProb_mem_Ioo hr hD ht hyMin hylim hQ0 hrho_pos hK hM
      (fun m hm ↦ hyMin.trans_le (hym m hm).1),
    table_isiFree_totalErrorProb_strictAntiOn_rho⟩

end Papers.arxiv_2310_13991

end
