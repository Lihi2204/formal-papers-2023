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

public import Papers.arxiv_2310_13991.ConcentrationRatio

/-!
# Release Concentrations for Common Detection Thresholds

This module formalizes the derivation and scaling properties of the CSK-CT release
concentrations $Q_0, \ldots, Q_{M-1}$ from Shitiri and Cho (`arXiv:2310.13991v2`, Section IV-B1)
under standard Lean axioms.

From the CSK-CT limit-signal separation requirement
$\mathcal{E}_{\mathrm{tot}|Q_j, y_{\min}} \le \mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_{\max}}$
for $0 < y_{\min} < y_{\max}$ and $Q_0 > 0$, we derive strict concentration ordering
$Q_0 < Q_1 < \dots < Q_{M-1}$, prove that relaxing the inequality to exact limit matching
uniquely forces the unscaled geometric progression $Q_j = Q_0\,\Gamma^j$, and establish that the
$\rho$-scaled release concentrations $Q_j = Q_0\,(\Gamma^j)^\rho$ with $\rho \ge 1$ satisfy both
strict concentration ordering and limit-signal separation (with exact equality at $\rho = 1$ and
strict separation for $\rho > 1$).

## Main declarations

* `Papers.arxiv_2310_13991.unscaledReleaseConc`: Unscaled CSK-CT release concentration
  $Q_j = Q_0\,\Gamma^j$, recurrence and ratio identities, positivity, and strict monotonicity in
  the symbol index $j$.
* `Papers.arxiv_2310_13991.scaledReleaseConc`: $\rho$-scaled CSK-CT release concentration
  $Q_j = Q_0\,(\Gamma^j)^\rho$, reduction to `unscaledReleaseConc` at $\rho = 1$, single-power
  form, positivity, and strict monotonicity in $j$, $\rho$, and $\Gamma$.
* `Papers.arxiv_2310_13991.channelImpulseResponse_yMax_mul_concentrationRatio`: Reusable bridge
  identity $h(y_{\max}, 1)\,\Gamma = h(y_{\min}, 1)$.
* `Papers.arxiv_2310_13991.conditionalTotalSignal_yMin_eq_yMax_of_rho_eq_one`,
  `Papers.arxiv_2310_13991.conditionalTotalSignal_yMin_lt_yMax_of_one_lt_rho`,
  `Papers.arxiv_2310_13991.conditionalTotalSignal_yMin_le_yMax_of_one_le_rho`: Limit-signal
  matching ($\rho = 1$), strict separation ($\rho > 1$), and non-strict separation ($\rho \ge 1$).
* `Papers.arxiv_2310_13991.strictMono_of_limits_le`: General-$Q$ derivation showing that the
  limit-signal separation inequalities imply positivity and strict ordering
  $Q_0 < \cdots < Q_{M-1}$ whenever $Q_0 > 0$.
* `Papers.arxiv_2310_13991.eq_unscaledReleaseConc_of_limit_matching`: Uniqueness derivation
  showing that exact limit matching forces $Q_j = Q_0\,\Gamma^j$ for all $j < M$.
* `Papers.arxiv_2310_13991.scaledReleaseConc_satisfies_Qcondition`: Verification that
  `scaledReleaseConc` with $\Gamma = \mathrm{concentrationRatio}$ and $\rho \ge 1$ satisfies the
  full CSK-CT release-concentration design conditions.
* `Papers.arxiv_2310_13991.not_limit_le_of_div_lt_concentrationRatio`,
  `Papers.arxiv_2310_13991.benchmarkCSK_table_violates_Qcondition`: Converse violation when
  $Q_{j+1} / Q_j < \Gamma$ and proof that Table II's distance-independent benchmark CSK sequence
  violates Eq. (18b) across all $t_{\mathrm{sym}} > 0$ despite satisfying Eq. (18a).

## Source correspondence

* Section IV-B1, Eqs. (18a)–(18b): `releaseConc_lt_succ_of_limit_le`,
  `releaseConc_pos_of_limits_le`,
  `releaseConc_lt_succ_of_limits_le`, `strictMono_of_limits_le`, `strictMonoOn_of_limits_le`,
  `scaledReleaseConc_satisfies_Qcondition`, `unscaledReleaseConc_satisfies_Qcondition`,
  `not_limit_le_of_div_lt_concentrationRatio`, `benchmarkCSK_table_violates_Qcondition`.
* Section IV-B1, Eqs. (19)–(22): `unscaledReleaseConc`,
  `eq_unscaledReleaseConc_of_limit_matching`, `limit_matching_iff_eq_unscaledReleaseConc`,
  `conditionalTotalSignal_yMin_eq_yMax_of_rho_eq_one`.
* Section IV-B1, Eq. (23): `scaledReleaseConc`,
  `strictMono_scaledReleaseConc_index`, `strictMonoOn_scaledReleaseConc_rho`,
  `strictMonoOn_scaledReleaseConc_gamma`, `conditionalTotalSignal_yMin_lt_yMax_of_one_lt_rho`,
  `conditionalTotalSignal_yMin_le_yMax_of_one_le_rho`, `scaledReleaseConc_satisfies_Qcondition`.
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology

namespace Papers.arxiv_2310_13991

/-! ### Unscaled release concentrations -/

/-- Unscaled CSK-CT release concentration $Q_j = Q_0\,\Gamma^j$ corresponding to unit scaling
exponent $\rho = 1$. -/
def unscaledReleaseConc (Q0 Gamma : ℝ) (j : ℕ) : ℝ :=
  Q0 * Gamma ^ j

/-- Defining formula for `unscaledReleaseConc`. -/
theorem unscaledReleaseConc_def (Q0 Gamma : ℝ) (j : ℕ) :
    unscaledReleaseConc Q0 Gamma j = Q0 * Gamma ^ j := by
  rfl

/-- At symbol index $j = 0$, the unscaled release concentration equals $Q_0$. -/
@[simp, grind =]
theorem unscaledReleaseConc_zero (Q0 Gamma : ℝ) :
    unscaledReleaseConc Q0 Gamma 0 = Q0 := by
  rw [unscaledReleaseConc_def, pow_zero, mul_one]

/-- Recurrence relation $Q_{j+1} = Q_j\,\Gamma$ for `unscaledReleaseConc`. -/
theorem unscaledReleaseConc_succ (Q0 Gamma : ℝ) (j : ℕ) :
    unscaledReleaseConc Q0 Gamma (j + 1) = unscaledReleaseConc Q0 Gamma j * Gamma := by
  rw [unscaledReleaseConc_def, unscaledReleaseConc_def, pow_succ, mul_assoc]

/-- Adjacent ratio $Q_{j+1} / Q_j = \Gamma$ for `unscaledReleaseConc` when $Q_0 \ne 0$ and
$\Gamma \ne 0$. -/
theorem unscaledReleaseConc_succ_div {Q0 Gamma : ℝ} (hQ0 : Q0 ≠ 0) (hGamma : Gamma ≠ 0)
    (j : ℕ) :
    unscaledReleaseConc Q0 Gamma (j + 1) / unscaledReleaseConc Q0 Gamma j = Gamma := by
  rw [unscaledReleaseConc_succ]
  have hne : unscaledReleaseConc Q0 Gamma j ≠ 0 := by
    rw [unscaledReleaseConc_def]
    exact mul_ne_zero hQ0 (pow_ne_zero j hGamma)
  exact mul_div_cancel_left₀ Gamma hne

/-- For $Q_0 > 0$ and $\Gamma > 0$, the unscaled release concentration $Q_j = Q_0\,\Gamma^j$ is
strictly positive. -/
theorem unscaledReleaseConc_pos {Q0 Gamma : ℝ} (hQ0 : 0 < Q0) (hGamma : 0 < Gamma) (j : ℕ) :
    0 < unscaledReleaseConc Q0 Gamma j := by
  rw [unscaledReleaseConc_def]
  exact mul_pos hQ0 (pow_pos hGamma j)

/-- For $Q_0 > 0$ and $\Gamma > 1$, the unscaled release concentration sequence
$j \mapsto Q_0\,\Gamma^j$ is strictly increasing. -/
theorem strictMono_unscaledReleaseConc_index {Q0 Gamma : ℝ} (hQ0 : 0 < Q0) (hGamma : 1 < Gamma) :
    StrictMono (unscaledReleaseConc Q0 Gamma) := by
  intro j₁ j₂ hlt
  rw [unscaledReleaseConc_def, unscaledReleaseConc_def]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hGamma hlt) hQ0

/-! ### $\rho$-scaled release concentrations -/

/-- Scaled CSK-CT release concentration $Q_j = Q_0\,(\Gamma^j)^\rho$ with scaling exponent
$\rho \ge 1$. -/
def scaledReleaseConc (Q0 Gamma rho : ℝ) (j : ℕ) : ℝ :=
  Q0 * (Gamma ^ j) ^ rho

/-- Defining formula for `scaledReleaseConc`. -/
theorem scaledReleaseConc_def (Q0 Gamma rho : ℝ) (j : ℕ) :
    scaledReleaseConc Q0 Gamma rho j = Q0 * (Gamma ^ j) ^ rho := by
  rfl

/-- At symbol index $j = 0$, the scaled release concentration equals $Q_0$. -/
@[simp, grind =]
theorem scaledReleaseConc_zero (Q0 Gamma rho : ℝ) :
    scaledReleaseConc Q0 Gamma rho 0 = Q0 := by
  rw [scaledReleaseConc_def, pow_zero, Real.one_rpow, mul_one]

/-- At unit scaling exponent $\rho = 1$, `scaledReleaseConc` reduces to `unscaledReleaseConc`. -/
@[simp, grind =]
theorem scaledReleaseConc_one (Q0 Gamma : ℝ) (j : ℕ) :
    scaledReleaseConc Q0 Gamma 1 j = unscaledReleaseConc Q0 Gamma j := by
  rw [scaledReleaseConc_def, Real.rpow_one, unscaledReleaseConc_def]

/-- For $\Gamma \ge 0$, `scaledReleaseConc` can be written with a single real power as
$Q_0\,\Gamma^{j \rho}$. -/
theorem scaledReleaseConc_eq_rpow {Q0 Gamma rho : ℝ} (hGamma : 0 ≤ Gamma) (j : ℕ) :
    scaledReleaseConc Q0 Gamma rho j = Q0 * Gamma ^ ((j : ℝ) * rho) := by
  rw [scaledReleaseConc_def, ← Real.rpow_natCast Gamma j, ← Real.rpow_mul hGamma]

/-- Recurrence relation $Q_{j+1} = Q_j\,\Gamma^\rho$ for `scaledReleaseConc` when
$\Gamma \ge 0$. -/
theorem scaledReleaseConc_succ {Q0 Gamma rho : ℝ} (hGamma : 0 ≤ Gamma) (j : ℕ) :
    scaledReleaseConc Q0 Gamma rho (j + 1) = scaledReleaseConc Q0 Gamma rho j * Gamma ^ rho := by
  rw [scaledReleaseConc_def, scaledReleaseConc_def, pow_succ,
    Real.mul_rpow (pow_nonneg hGamma j) hGamma, mul_assoc]

/-- Adjacent ratio $Q_{j+1} / Q_j = \Gamma^\rho$ for `scaledReleaseConc` when $Q_0 \ne 0$ and
$\Gamma > 0$. -/
theorem scaledReleaseConc_succ_div {Q0 Gamma rho : ℝ} (hQ0 : Q0 ≠ 0) (hGamma : 0 < Gamma)
    (j : ℕ) :
    scaledReleaseConc Q0 Gamma rho (j + 1) / scaledReleaseConc Q0 Gamma rho j = Gamma ^ rho := by
  rw [scaledReleaseConc_succ hGamma.le]
  have hne : scaledReleaseConc Q0 Gamma rho j ≠ 0 := by
    rw [scaledReleaseConc_def]
    exact mul_ne_zero hQ0 (Real.rpow_pos_of_pos (pow_pos hGamma j) rho).ne'
  exact mul_div_cancel_left₀ (Gamma ^ rho) hne

/-- For $Q_0 > 0$ and $\Gamma > 0$, the scaled release concentration $Q_j = Q_0\,(\Gamma^j)^\rho$
is strictly positive for all $j \in \mathbb{N}$ and $\rho \in \mathbb{R}$. -/
theorem scaledReleaseConc_pos {Q0 Gamma rho : ℝ} (hQ0 : 0 < Q0) (hGamma : 0 < Gamma) (j : ℕ) :
    0 < scaledReleaseConc Q0 Gamma rho j := by
  rw [scaledReleaseConc_def]
  exact mul_pos hQ0 (Real.rpow_pos_of_pos (pow_pos hGamma j) rho)

/-- For $Q_0 > 0$, $\Gamma > 1$, and $\rho > 0$, the scaled release concentrations are strictly
ordered in the symbol index: $Q_0 < Q_1 < \cdots < Q_{M-1}$. -/
theorem strictMono_scaledReleaseConc_index {Q0 Gamma rho : ℝ} (hQ0 : 0 < Q0) (hGamma : 1 < Gamma)
    (hrho : 0 < rho) :
    StrictMono (scaledReleaseConc Q0 Gamma rho) := by
  intro j₁ j₂ hlt
  rw [scaledReleaseConc_def, scaledReleaseConc_def]
  have hGamma_pos : 0 < Gamma := zero_lt_one.trans hGamma
  have hpow : Gamma ^ j₁ < Gamma ^ j₂ := pow_lt_pow_right₀ hGamma hlt
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (pow_nonneg hGamma_pos.le j₁) hpow hrho) hQ0

/-- For $Q_0 > 0$, $\Gamma > 1$, and symbol index $j \ge 1$, the scaled release concentration
$\rho \mapsto Q_0\,(\Gamma^j)^\rho$ is strictly increasing in the scaling exponent $\rho$. -/
theorem strictMonoOn_scaledReleaseConc_rho {Q0 Gamma : ℝ} {j : ℕ} (hQ0 : 0 < Q0)
    (hGamma : 1 < Gamma) (hj : 1 ≤ j) :
    StrictMonoOn (fun rho ↦ scaledReleaseConc Q0 Gamma rho j) (Set.Ici 1) := by
  intro ρ₁ _ ρ₂ _ hlt
  simp_rw [scaledReleaseConc_def]
  have hpow : 1 < Gamma ^ j := one_lt_pow₀ hGamma (Nat.one_le_iff_ne_zero.1 hj)
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt hpow hlt) hQ0

/-- For $Q_0 > 0$, $\rho > 0$, and symbol index $j \ge 1$, the scaled release concentration
$\Gamma \mapsto Q_0\,(\Gamma^j)^\rho$ is strictly increasing in $\Gamma$ on $(0, \infty)$. -/
theorem strictMonoOn_scaledReleaseConc_gamma {Q0 rho : ℝ} {j : ℕ} (hQ0 : 0 < Q0)
    (hrho : 0 < rho) (hj : 1 ≤ j) :
    StrictMonoOn (fun Gamma ↦ scaledReleaseConc Q0 Gamma rho j) (Set.Ioi 0) := by
  intro Γ₁ (hΓ₁ : 0 < Γ₁) Γ₂ (_ : 0 < Γ₂) hlt
  simp_rw [scaledReleaseConc_def]
  have hpow : Γ₁ ^ j < Γ₂ ^ j :=
    pow_lt_pow_left₀ hlt hΓ₁.le (Nat.one_le_iff_ne_zero.1 hj)
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (pow_nonneg hΓ₁.le j) hpow hrho) hQ0

/-! ### Limit-signal ordering for scaled release concentrations -/

/-- Bridge relation $h(y_{\max}, 1)\,\Gamma = h(y_{\min}, 1)$ for valid channel parameters. -/
theorem channelImpulseResponse_yMax_mul_concentrationRatio {r D tSym yMin yMax : ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMax : 0 < yMax) :
    channelImpulseResponse r D tSym yMax 1 * concentrationRatio r D tSym yMin yMax =
      channelImpulseResponse r D tSym yMin 1 := by
  rw [concentrationRatio_def]
  exact mul_div_cancel₀ _ (channelImpulseResponse_pos hr hD ht hyMax le_rfl).ne'

/-- When $\rho = 1$, the scaled release concentrations with $\Gamma = \mathrm{concentrationRatio}$
equate the minimum-distance conditional signal at $Q_j$ and the maximum-distance conditional
signal at $Q_{j+1}$:
$\mathcal{E}_{\mathrm{tot}|Q_j, y_{\min}} = \mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_{\max}}$. -/
theorem conditionalTotalSignal_yMin_eq_yMax_of_rho_eq_one {r D tSym yMin yMax Q0 rho : ℝ}
    {M k j : ℕ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMax : 0 < yMax)
    (hrho : rho = 1) :
    conditionalTotalSignal r D tSym yMin yMax yMin M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k j =
      conditionalTotalSignal r D tSym yMin yMax yMax M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k (j + 1) := by
  subst hrho
  simp only [conditionalTotalSignal_def, scaledReleaseConc_one, unscaledReleaseConc_succ,
    add_left_inj]
  rw [mul_assoc, mul_comm (concentrationRatio r D tSym yMin yMax),
    channelImpulseResponse_yMax_mul_concentrationRatio hr hD ht hyMax]

/-- When $\rho > 1$, the scaled release concentrations with $\Gamma = \mathrm{concentrationRatio}$
strictly separate the minimum-distance conditional signal at $Q_j$ from the maximum-distance
conditional signal at $Q_{j+1}$:
$\mathcal{E}_{\mathrm{tot}|Q_j, y_{\min}} < \mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_{\max}}$. -/
theorem conditionalTotalSignal_yMin_lt_yMax_of_one_lt_rho {r D tSym yMin yMax Q0 rho : ℝ}
    {M k j : ℕ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin)
    (hylim : yMin < yMax) (hQ0 : 0 < Q0) (hrho : 1 < rho) :
    conditionalTotalSignal r D tSym yMin yMax yMin M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k j <
      conditionalTotalSignal r D tSym yMin yMax yMax M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k (j + 1) := by
  set Γ := concentrationRatio r D tSym yMin yMax
  have hyMax : 0 < yMax := hyMin.trans hylim
  have hΓ_gt : 1 < Γ := one_lt_concentrationRatio hr hD ht hyMin hylim
  have hΓ_pos : 0 < Γ := zero_lt_one.trans hΓ_gt
  rw [conditionalTotalSignal_def, conditionalTotalSignal_def, add_lt_add_iff_right,
    scaledReleaseConc_succ hΓ_pos.le]
  have hQj_pos : 0 < scaledReleaseConc Q0 Γ rho j := scaledReleaseConc_pos hQ0 hΓ_pos j
  have hhMax_pos : 0 < channelImpulseResponse r D tSym yMax 1 :=
    channelImpulseResponse_pos hr hD ht hyMax le_rfl
  have hpow_lt : Γ < Γ ^ rho := by
    have h := Real.rpow_lt_rpow_of_exponent_lt hΓ_gt hrho
    rwa [Real.rpow_one] at h
  have hcir_lt :
      channelImpulseResponse r D tSym yMin 1 <
        Γ ^ rho * channelImpulseResponse r D tSym yMax 1 := by
    rw [← channelImpulseResponse_yMax_mul_concentrationRatio hr hD ht hyMax, mul_comm]
    exact mul_lt_mul_of_pos_right hpow_lt hhMax_pos
  calc
    scaledReleaseConc Q0 Γ rho j * channelImpulseResponse r D tSym yMin 1
      < scaledReleaseConc Q0 Γ rho j * (Γ ^ rho * channelImpulseResponse r D tSym yMax 1) :=
        mul_lt_mul_of_pos_left hcir_lt hQj_pos
    _ = scaledReleaseConc Q0 Γ rho j * Γ ^ rho * channelImpulseResponse r D tSym yMax 1 := by
        ring

/-- For $\rho \ge 1$, the scaled release concentrations with
$\Gamma = \mathrm{concentrationRatio}$ satisfy the CSK-CT limit-signal ordering condition
$\mathcal{E}_{\mathrm{tot}|Q_j, y_{\min}} \le \mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_{\max}}$. -/
theorem conditionalTotalSignal_yMin_le_yMax_of_one_le_rho {r D tSym yMin yMax Q0 rho : ℝ}
    {M k j : ℕ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin)
    (hylim : yMin < yMax) (hQ0 : 0 < Q0) (hrho : 1 ≤ rho) :
    conditionalTotalSignal r D tSym yMin yMax yMin M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k j ≤
      conditionalTotalSignal r D tSym yMin yMax yMax M
        (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k (j + 1) := by
  rcases eq_or_lt_of_le hrho with heq | hlt
  · exact (conditionalTotalSignal_yMin_eq_yMax_of_rho_eq_one hr hD ht (hyMin.trans hylim)
      heq.symm).le
  · exact (conditionalTotalSignal_yMin_lt_yMax_of_one_lt_rho hr hD ht hyMin hylim hQ0 hlt).le

/-! ### General-$Q$ ordering, limit-matching uniqueness, and CSK-CT admissibility -/

/-- One-step concentration ordering from the limit-signal condition: if $Q_j > 0$ and
$\mathcal{E}_{\mathrm{tot}|Q_j, y_{\min}} \le \mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_{\max}}$
for $0 < y_{\min} < y_{\max}$, then $Q_j < Q_{j+1}$. -/
theorem releaseConc_lt_succ_of_limit_le {r D tSym yMin yMax : ℝ} {M k j : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQj : 0 < Q j)
    (hlim :
      conditionalTotalSignal r D tSym yMin yMax yMin M Q k j ≤
        conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j + 1)) :
    Q j < Q (j + 1) := by
  have hyMax : 0 < yMax := hyMin.trans hylim
  have hhMax_pos : 0 < channelImpulseResponse r D tSym yMax 1 :=
    channelImpulseResponse_pos hr hD ht hyMax le_rfl
  have hh_lt :
      channelImpulseResponse r D tSym yMax 1 < channelImpulseResponse r D tSym yMin 1 :=
    strictAntiOn_channelImpulseResponse_one_dist hr hD ht hyMin hyMax hylim
  rw [conditionalTotalSignal_def, conditionalTotalSignal_def, add_le_add_iff_right] at hlim
  have hmul_lt :
      Q j * channelImpulseResponse r D tSym yMax 1 <
        Q (j + 1) * channelImpulseResponse r D tSym yMax 1 :=
    (mul_lt_mul_of_pos_left hh_lt hQj).trans_le hlim
  exact lt_of_mul_lt_mul_right hmul_lt hhMax_pos.le

/-- Under the limit-signal separation inequalities across symbols $0, \ldots, M - 1$, positivity
of $Q_0$ propagates inductively to every symbol release concentration $Q_j$ ($j < M$). -/
theorem releaseConc_pos_of_limits_le {r D tSym yMin yMax : ℝ} {M k : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q 0)
    (hlim :
      ∀ j, j + 1 < M →
        conditionalTotalSignal r D tSym yMin yMax yMin M Q k j ≤
          conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j + 1)) :
    ∀ j < M, 0 < Q j := by
  intro j hj
  induction j with
  | zero => exact hQ0
  | succ j ih =>
    have hQj : 0 < Q j := ih (Nat.lt_of_succ_lt hj)
    exact hQj.trans (releaseConc_lt_succ_of_limit_le hr hD ht hyMin hylim hQj (hlim j hj))

/-- Under the limit-signal separation inequalities across symbols $0, \ldots, M - 1$ with
$Q_0 > 0$, adjacent release concentrations satisfy $Q_j < Q_{j+1}$ for all $j + 1 < M$. -/
theorem releaseConc_lt_succ_of_limits_le {r D tSym yMin yMax : ℝ} {M k : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q 0)
    (hlim :
      ∀ j, j + 1 < M →
        conditionalTotalSignal r D tSym yMin yMax yMin M Q k j ≤
          conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j + 1)) :
    ∀ j, j + 1 < M → Q j < Q (j + 1) := by
  intro j hj
  have hQj : 0 < Q j :=
    releaseConc_pos_of_limits_le hr hD ht hyMin hylim hQ0 hlim j (Nat.lt_of_succ_lt hj)
  exact releaseConc_lt_succ_of_limit_le hr hD ht hyMin hylim hQj (hlim j hj)

/-- Finite-alphabet strict ordering of release concentrations from the limit-signal condition:
if $Q_0 > 0$ and $\mathcal{E}_{\mathrm{tot}|Q_j, y_{\min}} \le
\mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_{\max}}$ for all $j + 1 < M$, then $Q_{j_1} < Q_{j_2}$
whenever $j_1 < j_2 < M$. -/
theorem strictMono_of_limits_le {r D tSym yMin yMax : ℝ} {M k : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q 0)
    (hlim :
      ∀ j, j + 1 < M →
        conditionalTotalSignal r D tSym yMin yMax yMin M Q k j ≤
          conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j + 1)) :
    ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ < M → Q j₁ < Q j₂ := by
  intro j₁ j₂ hlt hj₂
  induction j₂ with
  | zero => omega
  | succ j₂ ih =>
    have hsucc : Q j₂ < Q (j₂ + 1) :=
      releaseConc_lt_succ_of_limits_le hr hD ht hyMin hylim hQ0 hlim j₂ hj₂
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hlt'
    · exact hsucc
    · exact (ih hlt' (Nat.lt_of_succ_lt hj₂)).trans hsucc

/-- Set-restricted `StrictMonoOn` reformulation of `strictMono_of_limits_le` on
$\{0, \ldots, M - 1\}$. -/
theorem strictMonoOn_of_limits_le {r D tSym yMin yMax : ℝ} {M k : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q 0)
    (hlim :
      ∀ j, j + 1 < M →
        conditionalTotalSignal r D tSym yMin yMax yMin M Q k j ≤
          conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j + 1)) :
    StrictMonoOn Q (Set.Iio M) :=
  fun _ _ _ hj₂ hlt ↦ strictMono_of_limits_le hr hD ht hyMin hylim hQ0 hlim hlt hj₂

/-- Uniqueness of the unscaled release concentrations under exact limit matching: if
$\mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_{\max}} = \mathcal{E}_{\mathrm{tot}|Q_j, y_{\min}}$
for all $j + 1 < M$, then $Q_j = Q_0\,\Gamma^j$ for every $j < M$. -/
theorem eq_unscaledReleaseConc_of_limit_matching {r D tSym yMin yMax : ℝ} {M k : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMax : 0 < yMax)
    (hmatch :
      ∀ j, j + 1 < M →
        conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j + 1) =
          conditionalTotalSignal r D tSym yMin yMax yMin M Q k j) :
    ∀ j < M, Q j = unscaledReleaseConc (Q 0) (concentrationRatio r D tSym yMin yMax) j := by
  have hMax : channelImpulseResponse r D tSym yMax 1 ≠ 0 :=
    (channelImpulseResponse_pos hr hD ht hyMax le_rfl).ne'
  intro j hj
  induction j with
  | zero => exact (unscaledReleaseConc_zero (Q 0) _).symm
  | succ j ih =>
    have hstep := hmatch j hj
    rw [conditionalTotalSignal_def, conditionalTotalSignal_def, add_left_inj] at hstep
    have hrec : Q (j + 1) = Q j * concentrationRatio r D tSym yMin yMax := by
      calc
        Q (j + 1)
          = (Q (j + 1) * channelImpulseResponse r D tSym yMax 1) /
              channelImpulseResponse r D tSym yMax 1 := (mul_div_cancel_right₀ _ hMax).symm
        _ = (Q j * channelImpulseResponse r D tSym yMin 1) /
              channelImpulseResponse r D tSym yMax 1 := by rw [hstep]
        _ = Q j * concentrationRatio r D tSym yMin yMax := by
              rw [concentrationRatio_def, mul_div_assoc]
    rw [hrec, ih (Nat.lt_of_succ_lt hj), unscaledReleaseConc_succ]

/-- Exact equivalence between the relaxed limit-matching equations across symbols
$0, \ldots, M - 1$ and the unscaled geometric progression $Q_j = Q_0\,\Gamma^j$. -/
theorem limit_matching_iff_eq_unscaledReleaseConc {r D tSym yMin yMax : ℝ} {M k : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMax : 0 < yMax) :
    (∀ j, j + 1 < M →
        conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j + 1) =
          conditionalTotalSignal r D tSym yMin yMax yMin M Q k j) ↔
      ∀ j < M, Q j = unscaledReleaseConc (Q 0) (concentrationRatio r D tSym yMin yMax) j := by
  constructor
  · exact eq_unscaledReleaseConc_of_limit_matching hr hD ht hyMax
  · intro hQ j hj
    rw [conditionalTotalSignal_def, conditionalTotalSignal_def, add_left_inj]
    rw [hQ (j + 1) hj, hQ j (Nat.lt_of_succ_lt hj), unscaledReleaseConc_succ, mul_assoc,
      mul_comm (concentrationRatio r D tSym yMin yMax),
      channelImpulseResponse_yMax_mul_concentrationRatio hr hD ht hyMax]

/-- For valid channel parameters, $Q_0 > 0$, and $\rho \ge 1$, the scaled release concentrations
$Q_j = Q_0\,(\Gamma^j)^\rho$ satisfy both strict concentration ordering $Q_0 < \cdots < Q_{M-1}$
and the limit-signal separation inequalities
$\mathcal{E}_{\mathrm{tot}|Q_j, y_{\min}} \le \mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_{\max}}$
for all $j + 1 < M$. -/
theorem scaledReleaseConc_satisfies_Qcondition {r D tSym yMin yMax Q0 rho : ℝ} {M k : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q0) (hrho : 1 ≤ rho) :
    (∀ j₁ j₂, j₁ < j₂ → j₂ < M →
        scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho j₁ <
          scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho j₂) ∧
      ∀ j, j + 1 < M →
        conditionalTotalSignal r D tSym yMin yMax yMin M
            (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k j ≤
          conditionalTotalSignal r D tSym yMin yMax yMax M
            (scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) rho) k (j + 1) := by
  have hΓ_gt : 1 < concentrationRatio r D tSym yMin yMax :=
    one_lt_concentrationRatio hr hD ht hyMin hylim
  have hrho_pos : 0 < rho := zero_lt_one.trans_le hrho
  refine ⟨fun _ _ hlt _ ↦ strictMono_scaledReleaseConc_index hQ0 hΓ_gt hrho_pos hlt,
    fun _ _ ↦ conditionalTotalSignal_yMin_le_yMax_of_one_le_rho hr hD ht hyMin hylim hQ0 hrho⟩

/-- Specialization of `scaledReleaseConc_satisfies_Qcondition` to $\rho = 1$: the unscaled
release concentrations $Q_j = Q_0\,\Gamma^j$ satisfy both strict concentration ordering and the
limit-signal separation inequalities. -/
theorem unscaledReleaseConc_satisfies_Qcondition {r D tSym yMin yMax Q0 : ℝ} {M k : ℕ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hQ0 : 0 < Q0) :
    (∀ j₁ j₂, j₁ < j₂ → j₂ < M →
        unscaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) j₁ <
          unscaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) j₂) ∧
      ∀ j, j + 1 < M →
        conditionalTotalSignal r D tSym yMin yMax yMin M
            (unscaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax)) k j ≤
          conditionalTotalSignal r D tSym yMin yMax yMax M
            (unscaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax)) k (j + 1) := by
  have hfun :
      scaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) 1 =
        unscaledReleaseConc Q0 (concentrationRatio r D tSym yMin yMax) :=
    funext (scaledReleaseConc_one Q0 _)
  rw [← hfun]
  exact scaledReleaseConc_satisfies_Qcondition hr hD ht hyMin hylim hQ0 le_rfl

/-- Converse to the CSK-CT release-concentration ratio design: if $Q_j > 0$ and the adjacent
ratio $Q_{j+1} / Q_j$ falls strictly below $\Gamma$, then the limit-signal separation condition
fails strictly at index $j$ ($\mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_{\max}} <
\mathcal{E}_{\mathrm{tot}|Q_j, y_{\min}}$). -/
theorem not_limit_le_of_div_lt_concentrationRatio {r D tSym yMin yMax : ℝ} {M k j : ℕ}
    {Q : ℕ → ℝ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMax : 0 < yMax) (hQj : 0 < Q j)
    (hlt : Q (j + 1) / Q j < concentrationRatio r D tSym yMin yMax) :
    conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j + 1) <
      conditionalTotalSignal r D tSym yMin yMax yMin M Q k j := by
  have hhMax : 0 < channelImpulseResponse r D tSym yMax 1 :=
    channelImpulseResponse_pos hr hD ht hyMax le_rfl
  rw [conditionalTotalSignal_def, conditionalTotalSignal_def, add_lt_add_iff_right]
  have hmul : Q (j + 1) < concentrationRatio r D tSym yMin yMax * Q j := (div_lt_iff₀ hQj).1 hlt
  calc
    Q (j + 1) * channelImpulseResponse r D tSym yMax 1
      < (concentrationRatio r D tSym yMin yMax * Q j) *
          channelImpulseResponse r D tSym yMax 1 := mul_lt_mul_of_pos_right hmul hhMax
    _ = Q j * (channelImpulseResponse r D tSym yMax 1 *
          concentrationRatio r D tSym yMin yMax) := by ring
    _ = Q j * channelImpulseResponse r D tSym yMin 1 := by
          rw [channelImpulseResponse_yMax_mul_concentrationRatio hr hD ht hyMax]

/-- Failure of distance-independent release concentrations for CSK-CT (Section IV-B1 and Table II
benchmark CSK): the strictly increasing benchmark 4-CSK sequence
$(Q_0, Q_1, Q_2, Q_3) = (1000, 1500, 2000, 3000)$ satisfies $Q_0 < Q_1 < Q_2 < Q_3$, yet for
every $t_{\mathrm{sym}} > 0$, $D > 0$, and Table I boundary distances ($r = 5$, $y_{\min} = 6$,
$y_{\max} \ge 17$), it violates the limit-signal separation condition
$\mathcal{E}_{\mathrm{tot}|Q_0, y_{\min}} \le \mathcal{E}_{\mathrm{tot}|Q_1, y_{\max}}$. -/
theorem benchmarkCSK_table_violates_Qcondition {D tSym yMax : ℝ} {M k : ℕ}
    (hD : 0 < D) (ht : 0 < tSym) (hyMax : 17 ≤ yMax) :
    let Q : ℕ → ℝ := fun j ↦
      if j = 0 then 1000 else if j = 1 then 1500 else if j = 2 then 2000 else 3000
    (∀ j₁ j₂, j₁ < j₂ → j₂ < 4 → Q j₁ < Q j₂) ∧
      conditionalTotalSignal 5 D tSym 6 yMax yMax M Q k 1 <
        conditionalTotalSignal 5 D tSym 6 yMax 6 M Q k 0 := by
  intro Q
  have hstrict : ∀ j₁ j₂, j₁ < j₂ → j₂ < 4 → Q j₁ < Q j₂ := by
    intro j₁ j₂ hlt hj₂
    rcases (by omega : j₁ = 0 ∨ j₁ = 1 ∨ j₁ = 2) with rfl | rfl | rfl <;>
      rcases (by omega : j₂ = 1 ∨ j₂ = 2 ∨ j₂ = 3) with rfl | rfl | rfl <;>
      first | omega | norm_num [Q]
  refine ⟨hstrict, ?_⟩
  have hratio : Q 1 / Q 0 < concentrationRatio 5 D tSym 6 yMax := by
    have hss := steadyStateRatio_lt_concentrationRatio (r := 5) (D := D) (tSym := tSym)
      (yMin := 6) (yMax := yMax) (by norm_num) hD ht (by norm_num) (by linarith)
    have hQratio : Q 1 / Q 0 = (1.5 : ℝ) := by norm_num [Q]
    have hss2 : (1.5 : ℝ) < (yMax + 5) / (6 + 5) := by linarith
    linarith
  exact not_limit_le_of_div_lt_concentrationRatio (by norm_num) hD ht (by linarith)
    (by norm_num [Q]) hratio

end Papers.arxiv_2310_13991

end
