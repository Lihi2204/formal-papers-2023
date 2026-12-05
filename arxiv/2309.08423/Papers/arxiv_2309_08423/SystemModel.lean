module

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Analysis.SpecialFunctions.GammaNeuman
public import Mathlib.Analysis.Real.Pi.Bounds
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José~David~Vega-Sánchez,
   Luis~Urquiza-Aguiar, Martha Cecilia Paredes Paredes, Diana~Pamela~Moya~Osorio, "A Simple
   Method for the Performance Analysis of Fluid Antenna Systems under Correlated Nakagami-$m$
   Fading", arXiv:2309.08423 (v1), https://arxiv.org/abs/2309.08423. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2309.08423/README.md.
-/

/-!
# System Model, Spatial Correlation, and Incomplete Gamma Bounds (`arXiv:2309.08423v1`)

This module formalizes Section II (System and Channel Models, Eqs. (1)–(3), including the
counterexample for the literal Eq. (3) `|h_{\mathrm{FAS}}|` symbol typo), the spatial
correlation model of Section III (Eq. (5)), strict Bessel/correlation bounds (`|J_0(x)| < 1` for
`x ≠ 0`, `μ^2 < 1` for all `N ≥ 2` and `W ≠ 0`, and `0 < μ^2(2, 3/10) < 1` for Figure 1), and
non-asymptotic small-argument sandwich bounds for `TauCeti.lowerIncompleteGamma` and
`TauCeti.regularizedGamma` derived from `PaperLib.Analysis.SpecialFunctions.GammaNeuman`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2309_08423

/-! ### Section II: Fluid Antenna System (FAS) Signal, Channel Gain, and SNR (Eqs. 1–3) -/

/-- **Equation (1)**: Received signal $Y_k = h_k X + Z_k$ at the $k$-th port of an $N$-port fluid
antenna system, where $h_k$ is the complex fading channel coefficient, $X$ is the transmitted
information symbol, and $Z_k$ is the additive white Gaussian noise at port $k$. -/
def receivedSignal {N : ℕ} (h : Fin N → ℂ) (X : ℂ) (Z : Fin N → ℂ) (k : Fin N) : ℂ :=
  h k * X + Z k

theorem receivedSignal_def {N : ℕ} (h : Fin N → ℂ) (X : ℂ) (Z : Fin N → ℂ) (k : Fin N) :
    receivedSignal h X Z k = h k * X + Z k := by
  unfold receivedSignal
  rfl

@[simp]
theorem receivedSignal_zero_noise {N : ℕ} (h : Fin N → ℂ) (X : ℂ) (k : Fin N) :
    receivedSignal h X 0 k = h k * X := by
  simp [receivedSignal]

@[simp]
theorem receivedSignal_zero_signal {N : ℕ} (h : Fin N → ℂ) (Z : Fin N → ℂ) (k : Fin N) :
    receivedSignal h 0 Z k = Z k := by
  simp [receivedSignal]

theorem receivedSignal_sub_noise {N : ℕ} (h : Fin N → ℂ) (X : ℂ) (Z : Fin N → ℂ) (k : Fin N) :
    receivedSignal h X Z k - Z k = h k * X := by
  simp [receivedSignal]

/-- Channel power gain $g_i = |h_i|^2$ at port $i \in \{1, \dots, N\}$ (Section II, below
Eq. (2)). -/
def portChannelGain {N : ℕ} (h : Fin N → ℂ) (i : Fin N) : ℝ :=
  ‖h i‖ ^ 2

theorem portChannelGain_def {N : ℕ} (h : Fin N → ℂ) (i : Fin N) :
    portChannelGain h i = ‖h i‖ ^ 2 := by
  unfold portChannelGain
  rfl

theorem portChannelGain_nonneg {N : ℕ} (h : Fin N → ℂ) (i : Fin N) :
    0 ≤ portChannelGain h i :=
  sq_nonneg ‖h i‖

@[simp]
theorem abs_portChannelGain {N : ℕ} (h : Fin N → ℂ) (i : Fin N) :
    |portChannelGain h i| = portChannelGain h i :=
  abs_of_nonneg (portChannelGain_nonneg h i)

theorem portChannelGain_eq_zero_iff {N : ℕ} (h : Fin N → ℂ) (i : Fin N) :
    portChannelGain h i = 0 ↔ h i = 0 := by
  simp [portChannelGain]

/-- **Equation (2)**: Equivalent FAS channel gain
$g_{\mathrm{FAS}} = \max(|g_1|, |g_2|, \dots, |g_N|)$ obtained by switching the fluid antenna to
the port with the strongest signal among the $N$ ports. -/
def fasChannelGain {N : ℕ} [NeZero N] (g : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |g k|)

theorem fasChannelGain_def {N : ℕ} [NeZero N] (g : Fin N → ℝ) :
    fasChannelGain g = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |g k|) := by
  unfold fasChannelGain
  rfl

theorem abs_le_fasChannelGain {N : ℕ} [NeZero N] (g : Fin N → ℝ) (k : Fin N) :
    |g k| ≤ fasChannelGain g :=
  Finset.le_sup' (fun i ↦ |g i|) (Finset.mem_univ k)

theorem le_fasChannelGain {N : ℕ} [NeZero N] (g : Fin N → ℝ) (k : Fin N) :
    g k ≤ fasChannelGain g :=
  (le_abs_self (g k)).trans (abs_le_fasChannelGain g k)

theorem fasChannelGain_nonneg {N : ℕ} [NeZero N] (g : Fin N → ℝ) :
    0 ≤ fasChannelGain g :=
  (abs_nonneg (g 0)).trans (abs_le_fasChannelGain g 0)

@[simp]
theorem abs_fasChannelGain {N : ℕ} [NeZero N] (g : Fin N → ℝ) :
    |fasChannelGain g| = fasChannelGain g :=
  abs_of_nonneg (fasChannelGain_nonneg g)

theorem fasChannelGain_le_iff {N : ℕ} [NeZero N] (g : Fin N → ℝ) (x : ℝ) :
    fasChannelGain g ≤ x ↔ ∀ k : Fin N, |g k| ≤ x := by
  simp [fasChannelGain]

theorem fasChannelGain_le_iff_of_nonneg {N : ℕ} [NeZero N] {g : Fin N → ℝ}
    (hg : ∀ k, 0 ≤ g k) (x : ℝ) :
    fasChannelGain g ≤ x ↔ ∀ k : Fin N, g k ≤ x := by
  rw [fasChannelGain_le_iff]
  refine forall_congr' fun k ↦ ?_
  rw [abs_of_nonneg (hg k)]

theorem exists_port_eq_fasChannelGain {N : ℕ} [NeZero N] (g : Fin N → ℝ) :
    ∃ k : Fin N, |g k| = fasChannelGain g := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin N ↦ |g i|)
  exact ⟨k, hk.symm⟩

theorem fasChannelGain_portChannelGain_le_iff {N : ℕ} [NeZero N] (h : Fin N → ℂ) (x : ℝ) :
    fasChannelGain (portChannelGain h) ≤ x ↔ ∀ k : Fin N, portChannelGain h k ≤ x :=
  fasChannelGain_le_iff_of_nonneg (portChannelGain_nonneg h) x

/-- Average transmit signal-to-noise ratio $\overline{\gamma} = P / N_0$ (Section II, Eq. (3)),
where $P$ is the transmit power and $N_0$ is the noise power. -/
def avgTransmitSNR (P N₀ : ℝ) : ℝ :=
  P / N₀

@[simp]
theorem avgTransmitSNR_def (P N₀ : ℝ) : avgTransmitSNR P N₀ = P / N₀ := by
  unfold avgTransmitSNR
  rfl

theorem avgTransmitSNR_pos {P N₀ : ℝ} (hP : 0 < P) (hN₀ : 0 < N₀) :
    0 < avgTransmitSNR P N₀ :=
  div_pos hP hN₀

/-- **Equation (3)** (`MainR1.tex:229`): Received signal-to-noise ratio
$\gamma = \frac{P |g_{\mathrm{FAS}}|}{N_0}$ at the FAS receiver (the second equality in
`MainR1.tex:229` prints the symbol typo $\overline{\gamma} |h_{\mathrm{FAS}}|$ for
$\overline{\gamma} |g_{\mathrm{FAS}}|$; see `README.md#formalization-notes`). -/
def fasReceivedSNR {N : ℕ} [NeZero N] (P N₀ : ℝ) (g : Fin N → ℝ) : ℝ :=
  P * |fasChannelGain g| / N₀

theorem fasReceivedSNR_def {N : ℕ} [NeZero N] (P N₀ : ℝ) (g : Fin N → ℝ) :
    fasReceivedSNR P N₀ g = P * |fasChannelGain g| / N₀ := by
  unfold fasReceivedSNR
  rfl

/-- Intended second equality in **Equation (3)** (`MainR1.tex:229`): repairing the printed
symbol typo $\overline{\gamma} |h_{\mathrm{FAS}}|$ to $\overline{\gamma} |g_{\mathrm{FAS}}|$
yields $\gamma = \overline{\gamma} |g_{\mathrm{FAS}}| = \overline{\gamma} g_{\mathrm{FAS}}$. -/
theorem fasReceivedSNR_eq_avgTransmitSNR_mul {N : ℕ} [NeZero N] (P N₀ : ℝ) (g : Fin N → ℝ) :
    fasReceivedSNR P N₀ g = avgTransmitSNR P N₀ * fasChannelGain g := by
  rw [fasReceivedSNR, avgTransmitSNR, abs_fasChannelGain, div_mul_eq_mul_div]

theorem fasReceivedSNR_nonneg {N : ℕ} [NeZero N] {P N₀ : ℝ} (hP : 0 ≤ P) (hN₀ : 0 ≤ N₀)
    (g : Fin N → ℝ) :
    0 ≤ fasReceivedSNR P N₀ g := by
  rw [fasReceivedSNR_eq_avgTransmitSNR_mul]
  exact mul_nonneg (div_nonneg hP hN₀) (fasChannelGain_nonneg g)

/-- Equivalence between the SNR outage condition $\gamma \le \gamma_{\mathrm{th}}$ and the
normalized FAS channel gain threshold
$g_{\mathrm{FAS}} \le \gamma_{\mathrm{th}} / \overline{\gamma}$ used in Appendix A
(`$F_{g_{\mathrm{FAS}}}(x) = P_{\mathrm{out}}(x \overline{\gamma})$`). -/
theorem fasReceivedSNR_le_iff {N : ℕ} [NeZero N] {P N₀ : ℝ} (hγ : 0 < avgTransmitSNR P N₀)
    (g : Fin N → ℝ) (γ_th : ℝ) :
    fasReceivedSNR P N₀ g ≤ γ_th ↔ fasChannelGain g ≤ γ_th / avgTransmitSNR P N₀ := by
  rw [fasReceivedSNR_eq_avgTransmitSNR_mul, mul_comm, ← le_div_iff₀ hγ]

/-- Outage event characterization across all $N$ ports: the received SNR satisfies
$\gamma \le \gamma_{\mathrm{th}}$ if and only if every port's channel gain satisfies
$|g_k| \le \gamma_{\mathrm{th}} / \overline{\gamma}$. -/
theorem fasReceivedSNR_le_iff_forall_port {N : ℕ} [NeZero N] {P N₀ : ℝ}
    (hγ : 0 < avgTransmitSNR P N₀) (g : Fin N → ℝ) (γ_th : ℝ) :
    fasReceivedSNR P N₀ g ≤ γ_th ↔ ∀ k : Fin N, |g k| ≤ γ_th / avgTransmitSNR P N₀ := by
  rw [fasReceivedSNR_le_iff hγ, fasChannelGain_le_iff]

/-- Literal printed right-hand side $\overline{\gamma} |h_{\mathrm{FAS}}|$ in **Equation (3)**
(`MainR1.tex:229`), using port envelope magnitudes $\|h_k\|$ instead of channel power gains
$g_k = \|h_k\|^2$. -/
def fasReceivedSNRLiteralEq3 {N : ℕ} [NeZero N] (P N₀ : ℝ) (h : Fin N → ℂ) : ℝ :=
  avgTransmitSNR P N₀ * fasChannelGain (fun k ↦ ‖h k‖)

theorem fasReceivedSNRLiteralEq3_def {N : ℕ} [NeZero N] (P N₀ : ℝ) (h : Fin N → ℂ) :
    fasReceivedSNRLiteralEq3 P N₀ h = avgTransmitSNR P N₀ * fasChannelGain (fun k ↦ ‖h k‖) := by
  unfold fasReceivedSNRLiteralEq3
  rfl

/-- **Counterexample to Literal Printed Equation (3) Right-Hand Side (`MainR1.tex:229`)**
(recorded in `README.md#formalization-notes`): on the $2$-port complex channel $h = (2, 2)$ with
$P = 1$ and
$N_0 = 1$, $\overline{\gamma} |h_{\mathrm{FAS}}| = 2 < 4 = \frac{P |g_{\mathrm{FAS}}|}{N_0}$. -/
theorem fasReceivedSNRLiteralEq3_ne_fasReceivedSNR :
    let h : Fin 2 → ℂ := fun _ ↦ 2
    fasReceivedSNRLiteralEq3 1 1 h < fasReceivedSNR 1 1 (portChannelGain h) ∧
      fasReceivedSNRLiteralEq3 1 1 h ≠ fasReceivedSNR 1 1 (portChannelGain h) := by
  dsimp only
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by
    change ‖((2 : ℝ) : ℂ)‖ = 2
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hlit_gain : fasChannelGain (fun _ : Fin 2 ↦ ‖(2 : ℂ)‖) = 2 := by
    rw [fasChannelGain_def]
    refine le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by rw [hnorm2]; norm_num) ?_
    calc
      (2 : ℝ) = |‖(2 : ℂ)‖| := by rw [hnorm2]; norm_num
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 2 ↦ |‖(2 : ℂ)‖|) :=
        Finset.le_sup' (fun _ : Fin 2 ↦ |‖(2 : ℂ)‖|) (Finset.mem_univ (0 : Fin 2))
  have hpow_gain : fasChannelGain (portChannelGain (fun _ : Fin 2 ↦ (2 : ℂ))) = 4 := by
    rw [fasChannelGain_def]
    refine le_antisymm
      (Finset.sup'_le _ _ fun _ _ ↦ by simp only [portChannelGain_def, hnorm2]; norm_num) ?_
    calc
      (4 : ℝ) = |portChannelGain (fun _ : Fin 2 ↦ (2 : ℂ)) 0| := by
        simp only [portChannelGain_def, hnorm2]
        norm_num
      _ ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun k : Fin 2 ↦ |portChannelGain (fun _ : Fin 2 ↦ (2 : ℂ)) k|) :=
        Finset.le_sup' (fun k : Fin 2 ↦ |portChannelGain (fun _ : Fin 2 ↦ (2 : ℂ)) k|)
          (Finset.mem_univ (0 : Fin 2))
  rw [fasReceivedSNRLiteralEq3_def, fasReceivedSNR_eq_avgTransmitSNR_mul, hlit_gain, hpow_gain,
    avgTransmitSNR_def]
  norm_num

/-! ### Section III: Spatial Correlation Coefficient via $J_0$ (Eq. 5) -/

/-- **Equation (5)**: Squared spatial correlation parameter
$$\mu^2 = \left|\frac{2}{N(N-1)} \sum_{k=1}^{N-1} (N - k)
  J_0\!\left(\frac{2\pi k W}{N - 1}\right)\right|$$
for an $N$-port fluid antenna of normalized length $W$ (in wavelengths $\lambda$), expressed via
the canonical zero-order Bessel function `Real.besselJ 0`. -/
def spatialCorrelationSq (N : ℕ) (W : ℝ) : ℝ :=
  |(2 : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) *
    ∑ k ∈ Finset.Ico 1 N,
      ((N : ℝ) - (k : ℝ)) * Real.besselJ 0 (2 * Real.pi * (k : ℝ) * W / ((N : ℝ) - 1))|

/-- Nonnegative spatial correlation coefficient $\mu = \sqrt{\mu^2}$ defined by Equation (5). -/
def spatialCorrelation (N : ℕ) (W : ℝ) : ℝ :=
  Real.sqrt (spatialCorrelationSq N W)

theorem spatialCorrelationSq_def (N : ℕ) (W : ℝ) :
    spatialCorrelationSq N W =
      |(2 : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) *
        ∑ k ∈ Finset.Ico 1 N,
          ((N : ℝ) - (k : ℝ)) *
            Real.besselJ 0 (2 * Real.pi * (k : ℝ) * W / ((N : ℝ) - 1))| := by
  unfold spatialCorrelationSq
  rfl

theorem spatialCorrelation_def (N : ℕ) (W : ℝ) :
    spatialCorrelation N W = Real.sqrt (spatialCorrelationSq N W) := by
  unfold spatialCorrelation
  rfl

theorem spatialCorrelationSq_nonneg (N : ℕ) (W : ℝ) :
    0 ≤ spatialCorrelationSq N W :=
  abs_nonneg _

theorem spatialCorrelation_nonneg (N : ℕ) (W : ℝ) :
    0 ≤ spatialCorrelation N W :=
  Real.sqrt_nonneg _

@[simp]
theorem sq_spatialCorrelation (N : ℕ) (W : ℝ) :
    spatialCorrelation N W ^ 2 = spatialCorrelationSq N W :=
  Real.sq_sqrt (spatialCorrelationSq_nonneg N W)

/-- Arithmetic triangular sum $\sum_{k=1}^{N-1} (N - k) = \frac{N(N-1)}{2}$ normalizing the
weights in Equation (5). -/
theorem sum_Ico_sub_eq (N : ℕ) (hN : 1 ≤ N) :
    (∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - (k : ℝ))) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hN with h1 | hn
    · have hn0 : n = 0 := by omega
      subst hn0
      simp
    · have hn1 : 1 ≤ n := by omega
      have hsplit : Finset.Ico 1 (n + 1) = Finset.Ico 1 n ∪ {n} := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]
        omega
      have hdisj : Disjoint (Finset.Ico 1 n) {n} := by simp
      have hsum :
          (∑ k ∈ Finset.Ico 1 n, (((n + 1 : ℕ) : ℝ) - (k : ℝ))) =
            (∑ k ∈ Finset.Ico 1 n, ((n : ℝ) - (k : ℝ))) + ∑ _k ∈ Finset.Ico 1 n, (1 : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast
        ring
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton, hsum, ih hn1]
      simp [Nat.card_Ico, Nat.cast_sub hn1]
      ring

/-- At zero antenna length $W = 0$ (co-located ports), $J_0(0) = 1$ yields full spatial
correlation $\mu^2 = 1$ for any $N \ge 2$. -/
theorem spatialCorrelationSq_zero_width {N : ℕ} (hN : 2 ≤ N) :
    spatialCorrelationSq N 0 = 1 := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hprod_ne : (N : ℝ) * ((N : ℝ) - 1) ≠ 0 := mul_ne_zero hN_pos.ne' hN1_pos.ne'
  simp only [spatialCorrelationSq, mul_zero, zero_div, Real.besselJ_zero_zero, mul_one]
  rw [sum_Ico_sub_eq N hN1]
  have hcancel :
      (2 : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) * ((N : ℝ) * ((N : ℝ) - 1) / 2) = 1 := by
    field_simp
  rw [hcancel, abs_one]

/-- For every $N \ge 2$ and normalized antenna length $W \in \mathbb{R}$, the spatial correlation
parameter satisfies $\mu^2 \le 1$. -/
theorem spatialCorrelationSq_le_one {N : ℕ} (hN : 2 ≤ N) (W : ℝ) :
    spatialCorrelationSq N W ≤ 1 := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hpref_pos : 0 < (2 : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := by positivity
  rw [spatialCorrelationSq, abs_mul, abs_of_pos hpref_pos]
  have hsum_le :
      |∑ k ∈ Finset.Ico 1 N,
        ((N : ℝ) - (k : ℝ)) * Real.besselJ 0 (2 * Real.pi * (k : ℝ) * W / ((N : ℝ) - 1))| ≤
      ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - (k : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk.2.le
    have hsub_nonneg : 0 ≤ (N : ℝ) - (k : ℝ) := sub_nonneg.mpr hk_le
    rw [abs_mul, abs_of_nonneg hsub_nonneg]
    have hbessel :
        |Real.besselJ 0 (2 * Real.pi * (k : ℝ) * W / ((N : ℝ) - 1))| ≤ 1 := by
      simpa using Real.abs_besselJ_natCast_le_one 0 (2 * Real.pi * (k : ℝ) * W / ((N : ℝ) - 1))
    exact mul_le_of_le_one_right hsub_nonneg hbessel
  calc
    (2 : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) *
        |∑ k ∈ Finset.Ico 1 N,
          ((N : ℝ) - (k : ℝ)) * Real.besselJ 0 (2 * Real.pi * (k : ℝ) * W / ((N : ℝ) - 1))|
      ≤ (2 : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum_le hpref_pos.le
    _ = 1 := by
      rw [sum_Ico_sub_eq N hN1]
      have hprod_ne : (N : ℝ) * ((N : ℝ) - 1) ≠ 0 := mul_ne_zero hN_pos.ne' hN1_pos.ne'
      field_simp

theorem spatialCorrelation_le_one {N : ℕ} (hN : 2 ≤ N) (W : ℝ) :
    spatialCorrelation N W ≤ 1 := by
  rw [spatialCorrelation]
  exact Real.sqrt_le_one.mpr (spatialCorrelationSq_le_one hN W)

/-- For a $2$-port FAS ($N = 2$), Equation (5) simplifies to $\mu^2 = |J_0(2\pi W)|$. -/
theorem spatialCorrelationSq_two (W : ℝ) :
    spatialCorrelationSq 2 W = |Real.besselJ 0 (2 * Real.pi * W)| := by
  have hIco : Finset.Ico 1 2 = {1} := by rfl
  simp only [spatialCorrelationSq, hIco, Finset.sum_singleton, Nat.cast_ofNat, Nat.cast_one]
  norm_num

/-- At normalized antenna lengths $W = j_{0, n} / (2\pi)$ corresponding to the positive zeros
`Real.besselJZero n` ($n \ge 1$) of $J_0$, a $2$-port FAS exhibits exact spatial decorrelation
$\mu^2(2, W) = 0 < 1$. -/
theorem spatialCorrelationSq_two_besselJZero {n : ℕ} (hn : 1 ≤ n) :
    spatialCorrelationSq 2 (Real.besselJZero n / (2 * Real.pi)) = 0 := by
  rw [spatialCorrelationSq_two]
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have harg : 2 * Real.pi * (Real.besselJZero n / (2 * Real.pi)) = Real.besselJZero n :=
    mul_div_cancel₀ _ hpi
  rw [harg, Real.besselJ_besselJZero hn, abs_zero]

private lemma two_pi_mul_besselJ_zero_eq_integral (x : ℝ) :
    2 * Real.pi * Real.besselJ 0 x =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (x * Real.cos θ) := by
  have hint := Real.integral_exp_I_mul_cos_sub x 0
  have hre := congrArg Complex.re hint
  have hcont : Continuous fun θ : ℝ ↦
      Complex.exp (Complex.I * (x : ℂ) * (Real.cos (θ - 0) : ℂ)) := by
    fun_prop
  have hi : IntervalIntegrable
      (fun θ : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (Real.cos (θ - 0) : ℂ))) volume 0
      (2 * Real.pi) :=
    hcont.intervalIntegrable _ _
  have hre_int := intervalIntegral.intervalIntegral_re hi
  simp only [RCLike.re_to_complex, sub_zero] at hre_int hre
  rw [← hre_int] at hre
  have hlhs :
      (2 * (Real.pi : ℂ) * (Real.besselJ 0 x : ℂ)).re = 2 * Real.pi * Real.besselJ 0 x := by
    have hmul : (2 : ℂ) * (Real.pi : ℂ) * (Real.besselJ 0 x : ℂ) =
        ((2 * Real.pi * Real.besselJ 0 x : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hmul, Complex.ofReal_re]
  rw [hlhs] at hre
  rw [← hre]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have harg :
      Complex.I * (x : ℂ) * (Real.cos θ : ℂ) = ((x * Real.cos θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hcos : Complex.cos ((x * Real.cos θ : ℝ) : ℂ) = (Real.cos (x * Real.cos θ) : ℂ) :=
    (Complex.ofReal_cos _).symm
  have hsin : Complex.sin ((x * Real.cos θ : ℝ) : ℂ) = (Real.sin (x * Real.cos θ) : ℂ) :=
    (Complex.ofReal_sin _).symm
  rw [harg, Complex.exp_mul_I, hcos, hsin, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Strict Bessel-function bound $|J_0(x)| < 1$ for every nonzero $x \ne 0$. -/
theorem abs_besselJ_zero_lt_one {x : ℝ} (hx : x ≠ 0) :
    |Real.besselJ 0 x| < 1 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : 2 * Real.pi * (1 - Real.besselJ 0 x) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos (x * Real.cos θ)) := by
    have hc : (∫ θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)) = 2 * Real.pi := by simp
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun θ : ℝ ↦ Real.cos (x * Real.cos θ)) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun θ : ℝ ↦ Real.cos (x * Real.cos θ)).intervalIntegrable _ _
    have hsub : (∫ θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)) -
          ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (x * Real.cos θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos (x * Real.cos θ)) :=
      (intervalIntegral.integral_sub hi1 hi2).symm
    rw [← hsub, hc, mul_sub, mul_one, two_pi_mul_besselJ_zero_eq_integral]
  have h2 : 2 * Real.pi * (1 + Real.besselJ 0 x) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 + Real.cos (x * Real.cos θ)) := by
    have hc : (∫ θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)) = 2 * Real.pi := by simp
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun θ : ℝ ↦ Real.cos (x * Real.cos θ)) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun θ : ℝ ↦ Real.cos (x * Real.cos θ)).intervalIntegrable _ _
    have hadd : (∫ θ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)) +
          ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (x * Real.cos θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 + Real.cos (x * Real.cos θ)) :=
      (intervalIntegral.integral_add hi1 hi2).symm
    rw [← hadd, hc, mul_add, mul_one, two_pi_mul_besselJ_zero_eq_integral]
  have hpos1 : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos (x * Real.cos θ)) := by
    refine intervalIntegral.integral_pos h2pi
      (by fun_prop : Continuous fun θ : ℝ ↦ 1 - Real.cos (x * Real.cos θ)).continuousOn
      (fun θ _ ↦ sub_nonneg.mpr (Real.cos_le_one _)) ?_
    let t : ℝ := min 1 (Real.pi / |x|)
    have ht_pos : 0 < t := lt_min one_pos (div_pos Real.pi_pos (abs_pos.mpr hx))
    have ht_le : t ≤ 1 := min_le_left _ _
    have ht_mem : t ∈ Icc (Real.cos (Real.pi / 2)) (Real.cos 0) := by
      rw [Real.cos_pi_div_two, Real.cos_zero]
      exact ⟨ht_pos.le, ht_le⟩
    obtain ⟨θ₀, hθ₀_mem, hθ₀_cos⟩ := intermediate_value_Icc'
      (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      (by fun_prop : Continuous Real.cos).continuousOn ht_mem
    refine ⟨θ₀, ⟨hθ₀_mem.1, hθ₀_mem.2.trans (by linarith [Real.pi_pos])⟩, ?_⟩
    have habs_val : |x * Real.cos θ₀| = |x| * t := by
      rw [abs_mul, hθ₀_cos, abs_of_pos ht_pos]
    have habs_pos : 0 < |x * Real.cos θ₀| := by
      rw [habs_val]
      exact mul_pos (abs_pos.mpr hx) ht_pos
    have habs_le : |x * Real.cos θ₀| ≤ Real.pi := by
      rw [habs_val]
      calc
        |x| * t ≤ |x| * (Real.pi / |x|) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg x)
        _ = Real.pi := mul_div_cancel₀ Real.pi (abs_ne_zero.mpr hx)
    have hcos_lt : Real.cos (x * Real.cos θ₀) < 1 := by
      rw [← Real.cos_abs, ← Real.cos_zero]
      exact Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) ⟨habs_pos.le, habs_le⟩
        habs_pos
    linarith
  have hpos2 : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 + Real.cos (x * Real.cos θ)) := by
    refine intervalIntegral.integral_pos h2pi
      (by fun_prop : Continuous fun θ : ℝ ↦ 1 + Real.cos (x * Real.cos θ)).continuousOn
      (fun θ _ ↦ by linarith [Real.neg_one_le_cos (x * Real.cos θ)]) ?_
    refine ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    rw [Real.cos_pi_div_two, mul_zero, Real.cos_zero]
    norm_num
  have hlt1 : Real.besselJ 0 x < 1 := by
    rw [← h1] at hpos1
    have := (mul_pos_iff_of_pos_left h2pi).mp hpos1
    linarith
  have hlt2 : -1 < Real.besselJ 0 x := by
    rw [← h2] at hpos2
    have := (mul_pos_iff_of_pos_left h2pi).mp hpos2
    linarith
  exact abs_lt.mpr ⟨hlt2, hlt1⟩

/-- For every multi-port FAS ($N \ge 2$) and nonzero normalized antenna length $W \ne 0$, the
squared spatial correlation parameter satisfies $\mu^2 < 1$ strictly. -/
theorem spatialCorrelationSq_lt_one {N : ℕ} (hN : 2 ≤ N) {W : ℝ} (hW : W ≠ 0) :
    spatialCorrelationSq N W < 1 := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hpref_pos : 0 < (2 : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := by positivity
  rw [spatialCorrelationSq, abs_mul, abs_of_pos hpref_pos]
  have hmem1 : 1 ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨le_rfl, hN⟩
  have hterm_le : ∀ k ∈ Finset.Ico 1 N,
      |((N : ℝ) - (k : ℝ)) * Real.besselJ 0 (2 * Real.pi * (k : ℝ) * W / ((N : ℝ) - 1))| ≤
        (N : ℝ) - (k : ℝ) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hsub_nonneg : 0 ≤ (N : ℝ) - (k : ℝ) := sub_nonneg.mpr (by exact_mod_cast hk.2.le)
    rw [abs_mul, abs_of_nonneg hsub_nonneg]
    have hbessel :
        |Real.besselJ 0 (2 * Real.pi * (k : ℝ) * W / ((N : ℝ) - 1))| ≤ 1 := by
      simpa using Real.abs_besselJ_natCast_le_one 0 (2 * Real.pi * (k : ℝ) * W / ((N : ℝ) - 1))
    exact mul_le_of_le_one_right hsub_nonneg hbessel
  have hterm1_lt :
      |((N : ℝ) - (1 : ℕ)) * Real.besselJ 0 (2 * Real.pi * (1 : ℕ) * W / ((N : ℝ) - 1))| <
        (N : ℝ) - (1 : ℕ) := by
    rw [abs_mul, abs_of_pos (by simpa using hN1_pos)]
    have harg_ne : 2 * Real.pi * ((1 : ℕ) : ℝ) * W / ((N : ℝ) - 1) ≠ 0 := by
      simp only [Nat.cast_one, mul_one]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hW) hN1_pos.ne'
    simpa only [Nat.cast_one] using mul_lt_of_lt_one_right hN1_pos (abs_besselJ_zero_lt_one harg_ne)
  have hsum_lt :
      |∑ k ∈ Finset.Ico 1 N,
        ((N : ℝ) - (k : ℝ)) * Real.besselJ 0 (2 * Real.pi * (k : ℝ) * W / ((N : ℝ) - 1))| <
      ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - (k : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    exact Finset.sum_lt_sum hterm_le ⟨1, hmem1, hterm1_lt⟩
  calc
    (2 : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) *
        |∑ k ∈ Finset.Ico 1 N,
          ((N : ℝ) - (k : ℝ)) * Real.besselJ 0 (2 * Real.pi * (k : ℝ) * W / ((N : ℝ) - 1))|
      < (2 : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) * ∑ k ∈ Finset.Ico 1 N, ((N : ℝ) - (k : ℝ)) :=
      mul_lt_mul_of_pos_left hsum_lt hpref_pos
    _ = 1 := by
      rw [sum_Ico_sub_eq N hN1]
      have hprod_ne : (N : ℝ) * ((N : ℝ) - 1) ≠ 0 := mul_ne_zero hN_pos.ne' hN1_pos.ne'
      field_simp

theorem spatialCorrelation_lt_one {N : ℕ} (hN : 2 ≤ N) {W : ℝ} (hW : W ≠ 0) :
    spatialCorrelation N W < 1 := by
  rw [spatialCorrelation, Real.sqrt_lt' one_pos, one_pow]
  exact spatialCorrelationSq_lt_one hN hW

/-- Strict positivity $J_0(3\pi / 5) > 0$ at the Figure 1 antenna length $W = 0.3$ ($2\pi W =
3\pi / 5$), proved via the alternating series expansion `Real.hasSum_besselJ_natCast`. -/
theorem zero_lt_besselJ_zero_three_pi_div_five :
    0 < Real.besselJ 0 (3 * Real.pi / 5) := by
  let x : ℝ := 3 * Real.pi / 5
  have hx_nonneg : 0 ≤ x := by positivity
  have hx2_lt : x / 2 < 1 := by
    dsimp [x]
    linarith [Real.pi_lt_d2]
  have hsum := Real.hasSum_besselJ_natCast 0 x
  let f : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * (x / 2) ^ (2 * j + 0) / (j ! * (j + 0)!)
  have htend : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, f j) atTop (𝓝 (Real.besselJ 0 x)) := by
    simpa [f] using hsum.tendsto_sum_nat
  have htend_even :
      Tendsto (fun K : ℕ ↦ ∑ j ∈ Finset.range (2 * (K + 1)), f j)
        atTop (𝓝 (Real.besselJ 0 x)) := by
    refine htend.comp (Filter.tendsto_atTop_atTop.mpr fun M ↦ ?_)
    exact ⟨M, fun K hK ↦ by omega⟩
  have hpair_nonneg : ∀ j : ℕ, 0 ≤ f (2 * j) + f (2 * j + 1) := by
    intro j
    have h0 : f (2 * j) = (x / 2) ^ (2 * (2 * j)) / ((2 * j)! * (2 * j)! : ℝ) := by
      simp [f, pow_mul]
    have h1 :
        f (2 * j + 1) =
          -((x / 2) ^ (2 * (2 * j) + 2) / ((2 * j + 1)! * (2 * j + 1)! : ℝ)) := by
      simp [f, pow_add, neg_div]
      ring
    have hfrac :
        (x / 2) ^ (2 * (2 * j) + 2) / ((2 * j + 1)! * (2 * j + 1)! : ℝ) ≤
          (x / 2) ^ (2 * (2 * j)) / ((2 * j)! * (2 * j)! : ℝ) := by
      have hden_pos : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hfac : ((2 * j + 1)! : ℝ) = ((2 * j + 1 : ℕ) : ℝ) * ((2 * j)! : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hnum : (x / 2) ^ (2 * (2 * j) + 2) = (x / 2) ^ (2 * (2 * j)) * (x / 2) ^ 2 := by
        rw [pow_add]
      rw [hnum, hfac]
      have hstep : (x / 2) ^ 2 ≤ ((2 * j + 1 : ℕ) : ℝ) ^ 2 := by
        have hsq_lt : (x / 2) ^ 2 < 1 := by
          nlinarith [hx2_lt, hx_nonneg]
        have h1_le : (1 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
          nlinarith
        linarith
      calc
        (x / 2) ^ (2 * (2 * j)) * (x / 2) ^ 2 /
            ((((2 * j + 1 : ℕ) : ℝ) * ((2 * j)! : ℝ)) *
              (((2 * j + 1 : ℕ) : ℝ) * ((2 * j)! : ℝ)))
          = ((x / 2) ^ (2 * (2 * j)) / ((2 * j)! * (2 * j)! : ℝ)) *
              ((x / 2) ^ 2 / ((2 * j + 1 : ℕ) : ℝ) ^ 2) := by
            have hfne : ((2 * j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
            field_simp
        _ ≤ ((x / 2) ^ (2 * (2 * j)) / ((2 * j)! * (2 * j)! : ℝ)) * 1 := by
          refine mul_le_mul_of_nonneg_left ((div_le_one hden_pos).mpr hstep) (by positivity)
        _ = (x / 2) ^ (2 * (2 * j)) / ((2 * j)! * (2 * j)! : ℝ) := mul_one _
    rw [h0, h1]
    linarith
  have hlower : ∀ K : ℕ, f 0 + f 1 ≤ ∑ j ∈ Finset.range (2 * (K + 1)), f j := by
    intro K
    induction K with
    | zero =>
      simp [Finset.sum_range_succ]
    | succ K ih =>
      have hstep : 2 * (K + 1 + 1) = 2 * (K + 1) + 2 := by ring
      rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
      have h2 : f (2 * (K + 1)) + f (2 * (K + 1) + 1) ≥ 0 := hpair_nonneg (K + 1)
      linarith
  have hf01 : 0 < f 0 + f 1 := by
    have hf0 : f 0 = 1 := by simp [f]
    have hf1 : f 1 = -(x / 2) ^ 2 := by simp [f]
    rw [hf0, hf1]
    have hsq : (x / 2) ^ 2 < 1 := by nlinarith [hx2_lt, hx_nonneg]
    linarith
  have hge : f 0 + f 1 ≤ Real.besselJ 0 x :=
    ge_of_tendsto htend_even (Filter.Eventually.of_forall hlower)
  exact hf01.trans_le hge

/-- For Figure 1 (`N = 2`, `W = 0.3`), the spatial correlation parameter satisfies
`0 < μ^2 < 1` strictly (genuinely correlated, non-degenerate). -/
theorem zero_lt_spatialCorrelationSq_two_fig1 :
    0 < spatialCorrelationSq 2 (3 / 10 : ℝ) ∧ spatialCorrelationSq 2 (3 / 10 : ℝ) < 1 := by
  refine ⟨?_, spatialCorrelationSq_lt_one le_rfl (by norm_num)⟩
  rw [spatialCorrelationSq_two]
  have harg : 2 * Real.pi * (3 / 10 : ℝ) = 3 * Real.pi / 5 := by ring
  rw [harg]
  exact abs_pos.mpr zero_lt_besselJ_zero_three_pi_div_five.ne'

/-! ### Lower Incomplete Gamma Small-Argument Bounds -/

/-- Upper sandwich bound $\Upsilon(s, x) \le x^s / s$ for the lower incomplete gamma function
(`TauCeti.lowerIncompleteGamma`) when $s > 0$ and $x \ge 0$, derived from Neuman's inequality
`Real.lowerIncompleteGamma_le_neuman`. -/
theorem lowerIncompleteGamma_le_rpow_div {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    TauCeti.lowerIncompleteGamma s x ≤ x ^ s / s := by
  have hneuman := Real.lowerIncompleteGamma_le_neuman hs hx
  have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hbrack : 1 + s * Real.exp (-x) ≤ s + 1 := by
    linarith [mul_le_of_le_one_right hs.le hexp_le]
  refine hneuman.trans ?_
  calc
    (x ^ s / (s * (s + 1))) * (1 + s * Real.exp (-x))
      ≤ (x ^ s / (s * (s + 1))) * (s + 1) :=
        mul_le_mul_of_nonneg_left hbrack (div_nonneg (Real.rpow_nonneg hx s) (by positivity))
    _ = x ^ s / s := by field_simp

/-- Lower sandwich bound $e^{-x} x^s / s \le \Upsilon(s, x)$ for the lower incomplete gamma
function when $s > 0$ and $x \ge 0$, derived from Neuman's inequality
`Real.neuman_le_lowerIncompleteGamma`. -/
theorem exp_neg_mul_rpow_div_le_lowerIncompleteGamma {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    Real.exp (-x) * (x ^ s / s) ≤ TauCeti.lowerIncompleteGamma s x := by
  have hneuman := Real.neuman_le_lowerIncompleteGamma hs hx
  have hexp_le : Real.exp (-x) ≤ Real.exp (-s * x / (s + 1)) := by
    refine Real.exp_le_exp.mpr ?_
    have hs1 : 0 < s + 1 := by positivity
    rw [le_div_iff₀ hs1]
    nlinarith
  refine le_trans ?_ hneuman
  rw [mul_comm (Real.exp (-x))]
  exact mul_le_mul_of_nonneg_left hexp_le (div_nonneg (Real.rpow_nonneg hx s) hs.le)

/-- Strict positivity $\Upsilon(s, x) > 0$ for $s > 0$ and $x > 0$. -/
theorem lowerIncompleteGamma_pos {s x : ℝ} (hs : 0 < s) (hx : 0 < x) :
    0 < TauCeti.lowerIncompleteGamma s x := by
  have hle := exp_neg_mul_rpow_div_le_lowerIncompleteGamma hs hx.le
  have hpos : 0 < Real.exp (-x) * (x ^ s / s) :=
    mul_pos (Real.exp_pos _) (div_pos (Real.rpow_pos_of_pos hx s) hs)
  exact hpos.trans_le hle

/-- Upper bound $P(s, x) \le \frac{x^s}{\Gamma(s + 1)}$ for the regularized lower incomplete
gamma function `TauCeti.regularizedGamma`. -/
theorem regularizedGamma_le_rpow_div_Gamma_add_one {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    TauCeti.regularizedGamma s x ≤ x ^ s / Real.Gamma (s + 1) := by
  rw [TauCeti.regularizedGamma_eq_div, Real.Gamma_add_one hs.ne',
    div_le_iff₀ (Real.Gamma_pos_of_pos hs)]
  calc
    TauCeti.lowerIncompleteGamma s x ≤ x ^ s / s :=
      lowerIncompleteGamma_le_rpow_div hs hx
    _ = x ^ s / (s * Real.Gamma s) * Real.Gamma s := by
      have hG : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
      field_simp

/-- Lower bound $e^{-x} \frac{x^s}{\Gamma(s + 1)} \le P(s, x)$ for the regularized lower incomplete
gamma function `TauCeti.regularizedGamma`. -/
theorem exp_neg_mul_rpow_div_Gamma_add_one_le_regularizedGamma {s x : ℝ} (hs : 0 < s)
    (hx : 0 ≤ x) :
    Real.exp (-x) * (x ^ s / Real.Gamma (s + 1)) ≤ TauCeti.regularizedGamma s x := by
  rw [TauCeti.regularizedGamma_eq_div, Real.Gamma_add_one hs.ne',
    le_div_iff₀ (Real.Gamma_pos_of_pos hs)]
  calc
    Real.exp (-x) * (x ^ s / (s * Real.Gamma s)) * Real.Gamma s =
        Real.exp (-x) * (x ^ s / s) := by
      have hG : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
      field_simp
    _ ≤ TauCeti.lowerIncompleteGamma s x :=
      exp_neg_mul_rpow_div_le_lowerIncompleteGamma hs hx

/-- Small-argument asymptotic relation for the regularized incomplete gamma function:
$$\lim_{x \to 0^+} \frac{P(s, x)}{x^s / \Gamma(s + 1)} = 1.$$ -/
theorem tendsto_regularizedGamma_div_rpow_nhdsGT_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ ↦ TauCeti.regularizedGamma s x / (x ^ s / Real.Gamma (s + 1)))
      (𝓝[>] 0) (𝓝 1) := by
  refine (Real.tendsto_lowerIncompleteGamma_div_rpow_nhdsGT_zero hs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  rw [TauCeti.regularizedGamma_eq_div, Real.Gamma_add_one hs.ne']
  have hG : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  field_simp

end Papers.arxiv_2309_08423
