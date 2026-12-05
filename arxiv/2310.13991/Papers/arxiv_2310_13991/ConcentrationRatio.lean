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

public import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
public import Papers.arxiv_2310_13991.SignalModel

/-!
# Conditional Received Signal Strength, Benchmark CSK, and Concentration Ratio

This module formalizes transmitter-specific conditional received signal strength, the benchmark
maximum-likelihood CSK detection threshold, and the boundary concentration ratio $\Gamma$ with
its comparative statics from Shitiri and Cho (`arXiv:2310.13991v1`, Section IV-A,
Section IV-B1, and Remark 1) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_13991.conditionalTotalSignal`: Transmitter-specific conditional received
  signal strength $\mathcal{E}_{\mathrm{tot}|Q_j, y} = Q_j\,h(y, 1) + \mathcal{E}_{\mathrm{isi}}$,
  monotonicity in $Q_j$ and $y$, distance-limit bounds on $[y_{\min}, y_{\max}]$, and finite-set
  supremum/infimum identities (`sup'_conditionalTotalSignal_eq_yMin`,
  `inf'_conditionalTotalSignal_eq_yMax`).
* `Papers.arxiv_2310_13991.benchmarkThreshold`: Transmitter-specific benchmark CSK detection
  threshold $\tau_{k, j} = \sqrt{\mathcal{E}_{\mathrm{tot}|Q_j, y_k}
  \mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_k}}$ and strict bracketing between adjacent signal levels.
* `Papers.arxiv_2310_13991.concentrationRatio`: Boundary CIR ratio
  $\Gamma = h(y_{\min}, 1) / h(y_{\max}, 1)$, closed-form $\mathrm{erfc}$ ratio, positivity and
  $\Gamma > 1$, limit-matching equivalence `conditionalTotalSignal_yMax_succ_eq_yMin_iff`, and
  comparative statics (`strictMonoOn_concentrationRatio_yMax`,
  `strictAntiOn_concentrationRatio_yMin`, `tendsto_concentrationRatio_tSym_atTop`,
  `strictAntiOn_concentrationRatio_tSym`, `steadyStateRatio_lt_concentrationRatio`).
* `Papers.arxiv_2310_13991.erfc_lt_exp_div_sqrt_pi_mul`: Gaussian tail upper bound
  $\mathrm{erfc}(x) < \exp(-x^2) / (\sqrt{\pi}\,x)$ for $x > 0$ derived from
  `TauCeti.Real.erfc_lt_erfcAsympSum_odd`.

## Source correspondence

* Section IV-A, Eqs. (12)–(13b):
  `conditionalTotalSignal`, `benchmarkThreshold`, `conditionalTotalSignal_lt_benchmarkThreshold`,
  `benchmarkThreshold_lt_conditionalTotalSignal_succ`.
* Section IV-B, Eqs. (14)–(17): `conditionalTotalSignal_yMax_le`,
  `conditionalTotalSignal_le_yMin`, `sup'_conditionalTotalSignal_eq_yMin`,
  `inf'_conditionalTotalSignal_eq_yMax`.
* Section IV-B1, Eq. (21): `concentrationRatio`,
  `concentrationRatio_eq_erfc_div`, `conditionalTotalSignal_yMax_succ_eq_yMin_iff`.
* Section IV-B1, Remark 1: `strictMonoOn_concentrationRatio_yMax`,
  `strictAntiOn_concentrationRatio_yMin`, `tendsto_concentrationRatio_tSym_atTop`,
  `strictAntiOn_concentrationRatio_tSym`, `steadyStateRatio_lt_concentrationRatio`.
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology

namespace Papers.arxiv_2310_13991

/-! ### Transmitter-specific conditional received signal strength and benchmark CSK -/

/-- Transmitter-specific expected total received signal strength conditioned on transmitting
symbol $S_j$ with release concentration $Q_j$ from a transmitter at distance $y$:
$$\mathcal{E}_{\mathrm{tot}|Q_j, y} = Q_j\,h(y, 1) + \mathcal{E}_{\mathrm{isi}}.$$ -/
def conditionalTotalSignal (r D tSym yMin yMax y : ℝ) (M : ℕ) (Q : ℕ → ℝ) (k j : ℕ) : ℝ :=
  Q j * channelImpulseResponse r D tSym y 1 + expectedISI r D tSym yMin yMax M Q k

/-- Defining formula for `conditionalTotalSignal`. -/
theorem conditionalTotalSignal_def (r D tSym yMin yMax y : ℝ) (M : ℕ) (Q : ℕ → ℝ) (k j : ℕ) :
    conditionalTotalSignal r D tSym yMin yMax y M Q k j =
      Q j * channelImpulseResponse r D tSym y 1 + expectedISI r D tSym yMin yMax M Q k := by
  rfl

/-- `conditionalTotalSignal` decomposes as the conditional intended signal `receivedSignalGivenQ`
plus the expected inter-symbol interference `expectedISI`. -/
theorem conditionalTotalSignal_eq_receivedSignalGivenQ_add (r D tSym yMin yMax y : ℝ) (M : ℕ)
    (Q : ℕ → ℝ) (k j : ℕ) :
    conditionalTotalSignal r D tSym yMin yMax y M Q k j =
      receivedSignalGivenQ r D tSym y (Q j) + expectedISI r D tSym yMin yMax M Q k := by
  rw [conditionalTotalSignal_def, receivedSignalGivenQ_def]

/-- Difference of `conditionalTotalSignal` at two symbol indices and distances cancels the common
expected inter-symbol interference term. -/
theorem conditionalTotalSignal_sub_conditionalTotalSignal (r D tSym yMin yMax y₁ y₂ : ℝ) (M : ℕ)
    (Q : ℕ → ℝ) (k j₁ j₂ : ℕ) :
    conditionalTotalSignal r D tSym yMin yMax y₁ M Q k j₁ -
        conditionalTotalSignal r D tSym yMin yMax y₂ M Q k j₂ =
      Q j₁ * channelImpulseResponse r D tSym y₁ 1 -
        Q j₂ * channelImpulseResponse r D tSym y₂ 1 := by
  simp only [conditionalTotalSignal_def]
  ring

/-- For valid channel parameters, distance $y > 0$, and positive release concentrations, the
transmitter-specific conditional received signal strength $\mathcal{E}_{\mathrm{tot}|Q_j, y}$ is
strictly positive. -/
theorem conditionalTotalSignal_pos {r D tSym yMin yMax y : ℝ} {M k j : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hy : 0 < y) (hM : 0 < M) (hQ : ∀ m < M, 0 < Q m) (hj : j < M) :
    0 < conditionalTotalSignal r D tSym yMin yMax y M Q k j := by
  rw [conditionalTotalSignal_def]
  have hsig : 0 < Q j * channelImpulseResponse r D tSym y 1 :=
    mul_pos (hQ j hj) (channelImpulseResponse_pos hr hD ht hy le_rfl)
  have hisi : 0 ≤ expectedISI r D tSym yMin yMax M Q k :=
    expectedISI_nonneg hr hD ht hyMin hylim hM hQ k
  linarith

/-- At a fixed distance $y > 0$, the conditional received signal strength is strictly increasing
in the release concentration $Q_j$. -/
theorem conditionalTotalSignal_lt_of_lt {r D tSym yMin yMax y : ℝ} {M k j₁ j₂ : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hy : 0 < y) (hQ : Q j₁ < Q j₂) :
    conditionalTotalSignal r D tSym yMin yMax y M Q k j₁ <
      conditionalTotalSignal r D tSym yMin yMax y M Q k j₂ := by
  simp only [conditionalTotalSignal_def, add_lt_add_iff_right]
  exact mul_lt_mul_of_pos_right hQ (channelImpulseResponse_pos hr hD ht hy le_rfl)

/-- If the release concentration sequence $Q$ is strictly increasing, then the conditional
received signal strength $j \mapsto \mathcal{E}_{\mathrm{tot}|Q_j, y}$ is strictly increasing in
the symbol index $j$. -/
theorem strictMono_conditionalTotalSignal_index {r D tSym yMin yMax y : ℝ} {M k : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hy : 0 < y) (hQ : StrictMono Q) :
    StrictMono (fun j ↦ conditionalTotalSignal r D tSym yMin yMax y M Q k j) :=
  fun _ _ hlt ↦ conditionalTotalSignal_lt_of_lt hr hD ht hy (hQ hlt)

/-- For $r > 0$, $D > 0$, $t_{\mathrm{sym}} > 0$, and $Q_j > 0$, the conditional received signal
strength $y \mapsto \mathcal{E}_{\mathrm{tot}|Q_j, y}$ is strictly decreasing in distance $y$ on
$(0, \infty)$. -/
theorem strictAntiOn_conditionalTotalSignal_dist {r D tSym yMin yMax : ℝ} {M k j : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hQj : 0 < Q j) :
    StrictAntiOn (fun y ↦ conditionalTotalSignal r D tSym yMin yMax y M Q k j) (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  simp only [conditionalTotalSignal_def, add_lt_add_iff_right]
  exact mul_lt_mul_of_pos_left
    (strictAntiOn_channelImpulseResponse_one_dist hr hD ht hy₁ hy₂ hlt) hQj

/-- For $r > 0$, $D > 0$, $t_{\mathrm{sym}} > 0$, and $Q_j \ge 0$, the conditional received signal
strength $y \mapsto \mathcal{E}_{\mathrm{tot}|Q_j, y}$ is nonincreasing in distance $y$ on
$(0, \infty)$. -/
theorem antitoneOn_conditionalTotalSignal_dist {r D tSym yMin yMax : ℝ} {M k j : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hQj : 0 ≤ Q j) :
    AntitoneOn (fun y ↦ conditionalTotalSignal r D tSym yMin yMax y M Q k j) (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hle
  simp only [conditionalTotalSignal_def, add_le_add_iff_right]
  exact mul_le_mul_of_nonneg_left
    ((strictAntiOn_channelImpulseResponse_one_dist hr hD ht).antitoneOn hy₁ hy₂ hle) hQj

/-- Lower distance-limit bound: for any transmitter distance $y_k \in [y_{\min}, y_{\max}]$ with
$y_{\min} > 0$ and $Q_j \ge 0$, the conditional received signal strength is at least the value at
$y_{\max}$, $\mathcal{E}_{\mathrm{tot}|Q_j, y_{\max}} \le \mathcal{E}_{\mathrm{tot}|Q_j, y_k}$. -/
theorem conditionalTotalSignal_yMax_le {r D tSym yMin yMax yk : ℝ} {M k j : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hyk : yk ∈ Set.Icc yMin yMax)
    (hQj : 0 ≤ Q j) :
    conditionalTotalSignal r D tSym yMin yMax yMax M Q k j ≤
      conditionalTotalSignal r D tSym yMin yMax yk M Q k j := by
  have hyk_pos : yk ∈ Set.Ioi 0 := hyMin.trans_le hyk.1
  have hyMax_pos : yMax ∈ Set.Ioi 0 := hyMin.trans_le (hyk.1.trans hyk.2)
  exact antitoneOn_conditionalTotalSignal_dist hr hD ht hQj hyk_pos hyMax_pos hyk.2

/-- Upper distance-limit bound: for any transmitter distance $y_k \in [y_{\min}, y_{\max}]$ with
$y_{\min} > 0$ and $Q_j \ge 0$, the conditional received signal strength is at most the value at
$y_{\min}$, $\mathcal{E}_{\mathrm{tot}|Q_j, y_k} \le \mathcal{E}_{\mathrm{tot}|Q_j, y_{\min}}$. -/
theorem conditionalTotalSignal_le_yMin {r D tSym yMin yMax yk : ℝ} {M k j : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hyk : yk ∈ Set.Icc yMin yMax)
    (hQj : 0 ≤ Q j) :
    conditionalTotalSignal r D tSym yMin yMax yk M Q k j ≤
      conditionalTotalSignal r D tSym yMin yMax yMin M Q k j := by
  have hyMin_pos : yMin ∈ Set.Ioi 0 := hyMin
  have hyk_pos : yk ∈ Set.Ioi 0 := hyMin.trans_le hyk.1
  exact antitoneOn_conditionalTotalSignal_dist hr hD ht hQj hyMin_pos hyk_pos hyk.1

/-- Over a finite transmitter set $s$ with distances $y_i \in [y_{\min}, y_{\max}]$ attaining
$y_{\min}$, the maximum conditional received signal strength for symbol $S_j$ equals
$\mathcal{E}_{\mathrm{tot}|Q_j, y_{\min}}$. -/
theorem sup'_conditionalTotalSignal_eq_yMin {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {y : ι → ℝ} {r D tSym yMin yMax : ℝ} {M k j : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin)
    (hy : ∀ i ∈ s, y i ∈ Set.Icc yMin yMax) (hmin : ∃ i ∈ s, y i = yMin) (hQj : 0 ≤ Q j) :
    s.sup' hs (fun i ↦ conditionalTotalSignal r D tSym yMin yMax (y i) M Q k j) =
      conditionalTotalSignal r D tSym yMin yMax yMin M Q k j := by
  apply le_antisymm
  · exact Finset.sup'_le hs _ fun i hi ↦
      conditionalTotalSignal_le_yMin hr hD ht hyMin (hy i hi) hQj
  · rcases hmin with ⟨i₀, hi₀, hyi₀⟩
    have hle :=
      Finset.le_sup' (fun i ↦ conditionalTotalSignal r D tSym yMin yMax (y i) M Q k j) hi₀
    rwa [hyi₀] at hle

/-- Over a finite transmitter set $s$ with distances $y_i \in [y_{\min}, y_{\max}]$ attaining
$y_{\max}$, the minimum conditional received signal strength for symbol $S_j$ equals
$\mathcal{E}_{\mathrm{tot}|Q_j, y_{\max}}$. -/
theorem inf'_conditionalTotalSignal_eq_yMax {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {y : ι → ℝ} {r D tSym yMin yMax : ℝ} {M k j : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin)
    (hy : ∀ i ∈ s, y i ∈ Set.Icc yMin yMax) (hmax : ∃ i ∈ s, y i = yMax) (hQj : 0 ≤ Q j) :
    s.inf' hs (fun i ↦ conditionalTotalSignal r D tSym yMin yMax (y i) M Q k j) =
      conditionalTotalSignal r D tSym yMin yMax yMax M Q k j := by
  apply le_antisymm
  · rcases hmax with ⟨i₀, hi₀, hyi₀⟩
    have hle :=
      Finset.inf'_le (fun i ↦ conditionalTotalSignal r D tSym yMin yMax (y i) M Q k j) hi₀
    rwa [hyi₀] at hle
  · exact Finset.le_inf' hs _ fun i hi ↦
      conditionalTotalSignal_yMax_le hr hD ht hyMin (hy i hi) hQj

/-- Auxiliary geometric-mean lower bracketing: for $0 < a < b$, $a < \sqrt{a b}$. -/
private theorem self_lt_sqrt_mul {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    a < Real.sqrt (a * b) := by
  conv_lhs => rw [← Real.sqrt_sq ha.le]
  refine Real.sqrt_lt_sqrt (sq_nonneg a) ?_
  rw [sq]
  exact mul_lt_mul_of_pos_left hab ha

/-- Auxiliary geometric-mean upper bracketing: for $0 \le a < b$, $\sqrt{a b} < b$. -/
private theorem sqrt_mul_lt_self {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Real.sqrt (a * b) < b := by
  have hb : 0 < b := ha.trans_lt hab
  conv_rhs => rw [← Real.sqrt_sq hb.le]
  refine Real.sqrt_lt_sqrt (mul_nonneg ha hb.le) ?_
  rw [sq]
  exact mul_lt_mul_of_pos_right hab hb

/-- Benchmark CSK transmitter-specific detection threshold $\tau_{k, j}$ between adjacent symbols
$S_j$ and $S_{j+1}$ for transmitter $k$ at distance $y_k$:
$$\tau_{k, j} = \sqrt{\mathcal{E}_{\mathrm{tot}|Q_j, y_k}\,
  \mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_k}}.$$ -/
def benchmarkThreshold (r D tSym yMin yMax yk : ℝ) (M : ℕ) (Q : ℕ → ℝ) (k j : ℕ) : ℝ :=
  Real.sqrt
    (conditionalTotalSignal r D tSym yMin yMax yk M Q k j *
      conditionalTotalSignal r D tSym yMin yMax yk M Q k (j + 1))

/-- Defining formula for `benchmarkThreshold`. -/
theorem benchmarkThreshold_def (r D tSym yMin yMax yk : ℝ) (M : ℕ) (Q : ℕ → ℝ) (k j : ℕ) :
    benchmarkThreshold r D tSym yMin yMax yk M Q k j =
      Real.sqrt
        (conditionalTotalSignal r D tSym yMin yMax yk M Q k j *
          conditionalTotalSignal r D tSym yMin yMax yk M Q k (j + 1)) := by
  rfl

/-- For valid channel parameters, distance $y_k > 0$, and positive release concentrations, the
benchmark CSK threshold $\tau_{k, j}$ is strictly positive. -/
theorem benchmarkThreshold_pos {r D tSym yMin yMax yk : ℝ} {M k j : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hyk : 0 < yk) (hM : 0 < M) (hQ : ∀ m < M, 0 < Q m) (hj : j + 1 < M) :
    0 < benchmarkThreshold r D tSym yMin yMax yk M Q k j := by
  rw [benchmarkThreshold_def]
  have h1 : 0 < conditionalTotalSignal r D tSym yMin yMax yk M Q k j :=
    conditionalTotalSignal_pos hr hD ht hyMin hylim hyk hM hQ (Nat.lt_of_succ_lt hj)
  have h2 : 0 < conditionalTotalSignal r D tSym yMin yMax yk M Q k (j + 1) :=
    conditionalTotalSignal_pos hr hD ht hyMin hylim hyk hM hQ hj
  exact Real.sqrt_pos.2 (mul_pos h1 h2)

/-- When $Q_j < Q_{j+1}$ and all release concentrations are positive, the benchmark threshold
strictly exceeds the lower conditional signal level:
$\mathcal{E}_{\mathrm{tot}|Q_j, y_k} < \tau_{k, j}$. -/
theorem conditionalTotalSignal_lt_benchmarkThreshold {r D tSym yMin yMax yk : ℝ} {M k j : ℕ}
    {Q : ℕ → ℝ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin)
    (hylim : yMin < yMax) (hyk : 0 < yk) (hM : 0 < M) (hQ : ∀ m < M, 0 < Q m) (hj : j < M)
    (hQlt : Q j < Q (j + 1)) :
    conditionalTotalSignal r D tSym yMin yMax yk M Q k j <
      benchmarkThreshold r D tSym yMin yMax yk M Q k j := by
  rw [benchmarkThreshold_def]
  exact self_lt_sqrt_mul (conditionalTotalSignal_pos hr hD ht hyMin hylim hyk hM hQ hj)
    (conditionalTotalSignal_lt_of_lt hr hD ht hyk hQlt)

/-- When $Q_j < Q_{j+1}$ and all release concentrations are positive, the benchmark threshold
is strictly below the upper conditional signal level:
$\tau_{k, j} < \mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_k}$. -/
theorem benchmarkThreshold_lt_conditionalTotalSignal_succ {r D tSym yMin yMax yk : ℝ} {M k j : ℕ}
    {Q : ℕ → ℝ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin)
    (hylim : yMin < yMax) (hyk : 0 < yk) (hM : 0 < M) (hQ : ∀ m < M, 0 < Q m) (hj : j < M)
    (hQlt : Q j < Q (j + 1)) :
    benchmarkThreshold r D tSym yMin yMax yk M Q k j <
      conditionalTotalSignal r D tSym yMin yMax yk M Q k (j + 1) := by
  rw [benchmarkThreshold_def]
  exact sqrt_mul_lt_self (conditionalTotalSignal_pos hr hD ht hyMin hylim hyk hM hQ hj).le
    (conditionalTotalSignal_lt_of_lt hr hD ht hyk hQlt)

/-! ### Concentration ratio $\Gamma$ and comparative statics -/

/-- Concentration ratio $\Gamma = h(y_{\min}, 1) / h(y_{\max}, 1)$ between the first-period
channel impulse responses at the minimum and maximum transmitter distances $y_{\min}$ and
$y_{\max}$. -/
def concentrationRatio (r D tSym yMin yMax : ℝ) : ℝ :=
  channelImpulseResponse r D tSym yMin 1 / channelImpulseResponse r D tSym yMax 1

/-- Defining formula for `concentrationRatio`. -/
theorem concentrationRatio_def (r D tSym yMin yMax : ℝ) :
    concentrationRatio r D tSym yMin yMax =
      channelImpulseResponse r D tSym yMin 1 / channelImpulseResponse r D tSym yMax 1 := by
  rfl

/-- Closed-form complementary error function representation of the concentration ratio $\Gamma$
for $t_{\mathrm{sym}} > 0$. -/
theorem concentrationRatio_eq_erfc_div {r D tSym yMin yMax : ℝ} (ht : 0 < tSym) :
    concentrationRatio r D tSym yMin yMax =
      ((r / (yMin + r)) * TauCeti.Real.erfc (yMin / Real.sqrt (4 * D * tSym))) /
        ((r / (yMax + r)) * TauCeti.Real.erfc (yMax / Real.sqrt (4 * D * tSym))) := by
  rw [concentrationRatio_def, channelImpulseResponse_one ht, channelImpulseResponse_one ht]

/-- For $r > 0$, $D > 0$, $t_{\mathrm{sym}} > 0$, $y_{\min} > 0$, and $y_{\max} > 0$, the
concentration ratio $\Gamma$ is strictly positive. -/
theorem concentrationRatio_pos {r D tSym yMin yMax : ℝ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym)
    (hyMin : 0 < yMin) (hyMax : 0 < yMax) :
    0 < concentrationRatio r D tSym yMin yMax := by
  rw [concentrationRatio_def]
  exact div_pos (channelImpulseResponse_pos hr hD ht hyMin le_rfl)
    (channelImpulseResponse_pos hr hD ht hyMax le_rfl)

/-- For $r > 0$, $D > 0$, $t_{\mathrm{sym}} > 0$, and $0 < y_{\min} < y_{\max}$, the concentration
ratio satisfies $\Gamma > 1$ because $h(y_{\min}, 1) > h(y_{\max}, 1) > 0$. -/
theorem one_lt_concentrationRatio {r D tSym yMin yMax : ℝ} (hr : 0 < r) (hD : 0 < D)
    (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax) :
    1 < concentrationRatio r D tSym yMin yMax := by
  rw [concentrationRatio_def, one_lt_div (channelImpulseResponse_pos hr hD ht
    (hyMin.trans hylim) le_rfl)]
  exact strictAntiOn_channelImpulseResponse_one_dist hr hD ht hyMin (hyMin.trans hylim) hylim

/-- Matching the minimum-distance signal strength at $Q_j$ with the maximum-distance signal
strength at $Q_{j+1}$ is equivalent to the concentration ratio relation $Q_{j+1} / Q_j = \Gamma$:
$$\mathcal{E}_{\mathrm{tot}|Q_{j+1}, y_{\max}} = \mathcal{E}_{\mathrm{tot}|Q_j, y_{\min}}
  \iff \frac{Q_{j+1}}{Q_j} = \Gamma.$$ -/
theorem conditionalTotalSignal_yMax_succ_eq_yMin_iff {r D tSym yMin yMax : ℝ} {M k j : ℕ}
    {Q : ℕ → ℝ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMax : 0 < yMax) (hQj : Q j ≠ 0) :
    conditionalTotalSignal r D tSym yMin yMax yMax M Q k (j + 1) =
        conditionalTotalSignal r D tSym yMin yMax yMin M Q k j ↔
      Q (j + 1) / Q j = concentrationRatio r D tSym yMin yMax := by
  rw [conditionalTotalSignal_def, conditionalTotalSignal_def, add_left_inj,
    concentrationRatio_def]
  have hMax : channelImpulseResponse r D tSym yMax 1 ≠ 0 :=
    (channelImpulseResponse_pos hr hD ht hyMax le_rfl).ne'
  rw [div_eq_div_iff hQj hMax, mul_comm (Q j)]

/-- For fixed $y_{\min} > 0$, the ratio $y_{\max} \mapsto \Gamma(y_{\min}, y_{\max})$
is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_concentrationRatio_yMax {r D tSym yMin : ℝ} (hr : 0 < r) (hD : 0 < D)
    (ht : 0 < tSym) (hyMin : 0 < yMin) :
    StrictMonoOn (fun yMax ↦ concentrationRatio r D tSym yMin yMax) (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  simp only [concentrationRatio_def]
  exact div_lt_div_of_pos_left
    (channelImpulseResponse_pos hr hD ht hyMin le_rfl)
    (channelImpulseResponse_pos hr hD ht hy₂ le_rfl)
    (strictAntiOn_channelImpulseResponse_one_dist hr hD ht hy₁ hy₂ hlt)

/-- For fixed $y_{\max} > 0$, the ratio $y_{\min} \mapsto \Gamma(y_{\min}, y_{\max})$
is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_concentrationRatio_yMin {r D tSym yMax : ℝ} (hr : 0 < r) (hD : 0 < D)
    (ht : 0 < tSym) (hyMax : 0 < yMax) :
    StrictAntiOn (fun yMin ↦ concentrationRatio r D tSym yMin yMax) (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  simp only [concentrationRatio_def]
  exact div_lt_div_of_pos_right
    (strictAntiOn_channelImpulseResponse_one_dist hr hD ht hy₁ hy₂ hlt)
    (channelImpulseResponse_pos hr hD ht hyMax le_rfl)

/-- As the symbol period duration $t_{\mathrm{sym}} \to \infty$, the concentration ratio
$\Gamma(t_{\mathrm{sym}})$ converges to the ratio of steady-state capture probabilities
$\frac{y_{\max} + r}{y_{\min} + r}$. -/
theorem tendsto_concentrationRatio_tSym_atTop {r D yMin yMax : ℝ} (hr : 0 < r) (hD : 0 < D)
    (hyMin : 0 < yMin) (hyMax : 0 < yMax) :
    Tendsto (fun tSym ↦ concentrationRatio r D tSym yMin yMax) atTop
      (𝓝 ((yMax + r) / (yMin + r))) := by
  simp_rw [concentrationRatio_def]
  have hcapMax : r / (yMax + r) ≠ 0 := div_ne_zero hr.ne' (by linarith)
  have hdiv :
      Tendsto (fun tSym ↦ channelImpulseResponse r D tSym yMin 1 /
          channelImpulseResponse r D tSym yMax 1) atTop
        (𝓝 ((r / (yMin + r)) / (r / (yMax + r)))) :=
    (tendsto_channelImpulseResponse_one_atTop hD).div
      (tendsto_channelImpulseResponse_one_atTop hD) hcapMax
  have heq : (r / (yMin + r)) / (r / (yMax + r)) = (yMax + r) / (yMin + r) := by
    have h1 : yMin + r ≠ 0 := by linarith
    have h2 : yMax + r ≠ 0 := by linarith
    have hrne : r ≠ 0 := hr.ne'
    field_simp
  rwa [heq] at hdiv

/-- Sharp Gaussian tail upper bound for the complementary error function: for every $x > 0$,
$$\mathrm{erfc}(x) < \frac{\exp(-x^2)}{\sqrt{\pi}\,x}.$$ -/
theorem erfc_lt_exp_div_sqrt_pi_mul {x : ℝ} (hx : 0 < x) :
    TauCeti.Real.erfc x < Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) := by
  have h := TauCeti.Real.erfc_lt_erfcAsympSum_odd 0 hx
  simp only [mul_zero, zero_add, TauCeti.Real.erfcAsympSum_def, Finset.sum_range_one,
    pow_zero, TauCeti.Real.erfcAsympCoeff_zero, div_one, mul_one] at h
  exact h

/-- Auxiliary scaled complementary error function $F(x) = \exp(x^2)\,\mathrm{erfc}(x)$ is strictly
decreasing on $(0, \infty)$. -/
private theorem strictAntiOn_exp_sq_mul_erfc :
    StrictAntiOn (fun x : ℝ ↦ Real.exp (x ^ 2) * TauCeti.Real.erfc x) (Set.Ioi 0) := by
  have hderiv :
      ∀ x : ℝ,
        HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ 2) * TauCeti.Real.erfc t)
          (2 * x * Real.exp (x ^ 2) * TauCeti.Real.erfc x - 2 / Real.sqrt Real.pi) x := by
    intro x
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ 2)) (Real.exp (x ^ 2) * (2 * x)) x :=
      hsq.exp
    have hmul := hexp.mul (TauCeti.Real.hasDerivAt_erfc x)
    refine hmul.congr_deriv ?_
    have hexp_cancel : Real.exp (x ^ 2) * Real.exp (-x ^ 2) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      Real.exp (x ^ 2) * (2 * x) * TauCeti.Real.erfc x +
          Real.exp (x ^ 2) * -(2 / Real.sqrt Real.pi * Real.exp (-x ^ 2))
        = 2 * x * Real.exp (x ^ 2) * TauCeti.Real.erfc x -
            (2 / Real.sqrt Real.pi) * (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) := by ring
      _ = 2 * x * Real.exp (x ^ 2) * TauCeti.Real.erfc x - 2 / Real.sqrt Real.pi := by
        rw [hexp_cancel, mul_one]
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hderiv x).hasDerivWithinAt)
    fun x hx ↦ ?_
  have hx' : 0 < x := by rwa [interior_Ioi] at hx
  rw [sub_neg]
  have hbound := erfc_lt_exp_div_sqrt_pi_mul hx'
  have hfac : 0 < 2 * x * Real.exp (x ^ 2) := by positivity
  have hmul_lt := mul_lt_mul_of_pos_left hbound hfac
  have hrhs :
      2 * x * Real.exp (x ^ 2) * (Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x)) =
        2 / Real.sqrt Real.pi := by
    have hexp_cancel : Real.exp (x ^ 2) * Real.exp (-x ^ 2) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    have hxne : x ≠ 0 := hx'.ne'
    calc
      2 * x * Real.exp (x ^ 2) * (Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x))
        = (2 * x / (Real.sqrt Real.pi * x)) * (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) := by ring
      _ = 2 * x / (Real.sqrt Real.pi * x) := by rw [hexp_cancel, mul_one]
      _ = 2 / Real.sqrt Real.pi := by field_simp
  rwa [hrhs] at hmul_lt

/-- Cross-product inequality for the complementary error function: for $0 < a < b$ and $u > 0$,
$a \exp(-(a u)^2)\,\mathrm{erfc}(b u) < b \exp(-(b u)^2)\,\mathrm{erfc}(a u)$. -/
private theorem mul_exp_neg_sq_mul_erfc_lt {a b u : ℝ} (ha : 0 < a) (hab : a < b) (hu : 0 < u) :
    a * Real.exp (-(a * u) ^ 2) * TauCeti.Real.erfc (b * u) <
      b * Real.exp (-(b * u) ^ 2) * TauCeti.Real.erfc (a * u) := by
  have hb : 0 < b := ha.trans hab
  have hau : a * u ∈ Set.Ioi 0 := mul_pos ha hu
  have hbu : b * u ∈ Set.Ioi 0 := mul_pos hb hu
  have hlt : a * u < b * u := mul_lt_mul_of_pos_right hab hu
  have hF :
      Real.exp ((b * u) ^ 2) * TauCeti.Real.erfc (b * u) <
        Real.exp ((a * u) ^ 2) * TauCeti.Real.erfc (a * u) :=
    strictAntiOn_exp_sq_mul_erfc hau hbu hlt
  have hFa_pos : 0 < Real.exp ((a * u) ^ 2) * TauCeti.Real.erfc (a * u) :=
    mul_pos (Real.exp_pos _) (TauCeti.Real.erfc_pos _)
  have hprod :
      a * (Real.exp ((b * u) ^ 2) * TauCeti.Real.erfc (b * u)) <
        b * (Real.exp ((a * u) ^ 2) * TauCeti.Real.erfc (a * u)) :=
    mul_lt_mul_of_pos_of_nonneg hab.le hF ha hFa_pos.le
  have hexp_pos :
      0 < Real.exp (-(a * u) ^ 2) * Real.exp (-(b * u) ^ 2) :=
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hscaled := mul_lt_mul_of_pos_right hprod hexp_pos
  have hca : Real.exp ((a * u) ^ 2) * Real.exp (-(a * u) ^ 2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcb : Real.exp ((b * u) ^ 2) * Real.exp (-(b * u) ^ 2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hlhs :
      a * (Real.exp ((b * u) ^ 2) * TauCeti.Real.erfc (b * u)) *
          (Real.exp (-(a * u) ^ 2) * Real.exp (-(b * u) ^ 2)) =
        a * Real.exp (-(a * u) ^ 2) * TauCeti.Real.erfc (b * u) := by
    calc
      a * (Real.exp ((b * u) ^ 2) * TauCeti.Real.erfc (b * u)) *
          (Real.exp (-(a * u) ^ 2) * Real.exp (-(b * u) ^ 2))
        = a * Real.exp (-(a * u) ^ 2) * TauCeti.Real.erfc (b * u) *
            (Real.exp ((b * u) ^ 2) * Real.exp (-(b * u) ^ 2)) := by ring
      _ = a * Real.exp (-(a * u) ^ 2) * TauCeti.Real.erfc (b * u) := by rw [hcb, mul_one]
  have hrhs :
      b * (Real.exp ((a * u) ^ 2) * TauCeti.Real.erfc (a * u)) *
          (Real.exp (-(a * u) ^ 2) * Real.exp (-(b * u) ^ 2)) =
        b * Real.exp (-(b * u) ^ 2) * TauCeti.Real.erfc (a * u) := by
    calc
      b * (Real.exp ((a * u) ^ 2) * TauCeti.Real.erfc (a * u)) *
          (Real.exp (-(a * u) ^ 2) * Real.exp (-(b * u) ^ 2))
        = b * Real.exp (-(b * u) ^ 2) * TauCeti.Real.erfc (a * u) *
            (Real.exp ((a * u) ^ 2) * Real.exp (-(a * u) ^ 2)) := by ring
      _ = b * Real.exp (-(b * u) ^ 2) * TauCeti.Real.erfc (a * u) := by rw [hca, mul_one]
  rwa [hlhs, hrhs] at hscaled

/-- For $0 < a < b$, the ratio $u \mapsto \mathrm{erfc}(a u) / \mathrm{erfc}(b u)$ is strictly
increasing on $(0, \infty)$. -/
private theorem strictMonoOn_erfc_mul_div_erfc_mul {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    StrictMonoOn (fun u : ℝ ↦ TauCeti.Real.erfc (a * u) / TauCeti.Real.erfc (b * u))
      (Set.Ioi 0) := by
  have hderiv :
      ∀ u : ℝ,
        HasDerivAt (fun s : ℝ ↦ TauCeti.Real.erfc (a * s) / TauCeti.Real.erfc (b * s))
          (((2 / Real.sqrt Real.pi) *
              (b * Real.exp (-(b * u) ^ 2) * TauCeti.Real.erfc (a * u) -
                a * Real.exp (-(a * u) ^ 2) * TauCeti.Real.erfc (b * u))) /
            (TauCeti.Real.erfc (b * u)) ^ 2) u := by
    intro u
    have ha_lin : HasDerivAt (fun s : ℝ ↦ a * s) a u := by
      simpa using (hasDerivAt_id u).const_mul a
    have hb_lin : HasDerivAt (fun s : ℝ ↦ b * s) b u := by
      simpa using (hasDerivAt_id u).const_mul b
    have ha_erfc :
        HasDerivAt (fun s : ℝ ↦ TauCeti.Real.erfc (a * s))
          (-(2 / Real.sqrt Real.pi * Real.exp (-(a * u) ^ 2)) * a) u :=
      (TauCeti.Real.hasDerivAt_erfc (a * u)).comp u ha_lin
    have hb_erfc :
        HasDerivAt (fun s : ℝ ↦ TauCeti.Real.erfc (b * s))
          (-(2 / Real.sqrt Real.pi * Real.exp (-(b * u) ^ 2)) * b) u :=
      (TauCeti.Real.hasDerivAt_erfc (b * u)).comp u hb_lin
    have hquot := ha_erfc.div hb_erfc (TauCeti.Real.erfc_pos (b * u)).ne'
    refine hquot.congr_deriv ?_
    ring
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
    (fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hderiv u).hasDerivWithinAt)
    fun u hu ↦ ?_
  rw [interior_Ioi] at hu
  have hdiff_pos :
      0 < b * Real.exp (-(b * u) ^ 2) * TauCeti.Real.erfc (a * u) -
        a * Real.exp (-(a * u) ^ 2) * TauCeti.Real.erfc (b * u) :=
    sub_pos.2 (mul_exp_neg_sq_mul_erfc_lt ha hab hu)
  have h2pi : 0 < 2 / Real.sqrt Real.pi := by positivity
  have hdenom : 0 < (TauCeti.Real.erfc (b * u)) ^ 2 :=
    sq_pos_of_pos (TauCeti.Real.erfc_pos (b * u))
  positivity

/-- For $r > 0$, $D > 0$, and $0 < y_{\min} < y_{\max}$, the concentration ratio
$t_{\mathrm{sym}} \mapsto \Gamma(t_{\mathrm{sym}})$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_concentrationRatio_tSym {r D yMin yMax : ℝ} (hr : 0 < r) (hD : 0 < D)
    (hyMin : 0 < yMin) (hylim : yMin < yMax) :
    StrictAntiOn (fun tSym ↦ concentrationRatio r D tSym yMin yMax) (Set.Ioi 0) := by
  intro t₁ (ht₁ : 0 < t₁) t₂ (ht₂ : 0 < t₂) hlt
  have hyMax : 0 < yMax := hyMin.trans hylim
  have h4D : 0 < 4 * D := by positivity
  have hu₁ : (Real.sqrt (4 * D * t₁))⁻¹ ∈ Set.Ioi 0 :=
    inv_pos.2 (Real.sqrt_pos.2 (mul_pos h4D ht₁))
  have hu₂ : (Real.sqrt (4 * D * t₂))⁻¹ ∈ Set.Ioi 0 :=
    inv_pos.2 (Real.sqrt_pos.2 (mul_pos h4D ht₂))
  have hu_lt : (Real.sqrt (4 * D * t₂))⁻¹ < (Real.sqrt (4 * D * t₁))⁻¹ :=
    inv_strictAnti₀ (Real.sqrt_pos.2 (mul_pos h4D ht₁))
      (Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_left hlt h4D))
  have herfc_lt :=
    strictMonoOn_erfc_mul_div_erfc_mul hyMin hylim hu₂ hu₁ hu_lt
  have hcap_pos : 0 < (r / (yMin + r)) / (r / (yMax + r)) := by positivity
  have hmul_lt := mul_lt_mul_of_pos_left herfc_lt hcap_pos
  have hrewrite :
      ∀ {t : ℝ}, 0 < t →
        ((r / (yMin + r)) / (r / (yMax + r))) *
            (TauCeti.Real.erfc (yMin * (Real.sqrt (4 * D * t))⁻¹) /
              TauCeti.Real.erfc (yMax * (Real.sqrt (4 * D * t))⁻¹)) =
          concentrationRatio r D t yMin yMax := by
    intro t ht
    rw [concentrationRatio_eq_erfc_div ht, ← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_mul_comm]
  rwa [hrewrite ht₂, hrewrite ht₁] at hmul_lt

/-- For $r > 0$, $D > 0$, $t_{\mathrm{sym}} > 0$, and $0 < y_{\min} < y_{\max}$, the concentration
ratio $\Gamma(t_{\mathrm{sym}})$ strictly exceeds its steady-state capture ratio limit
$\frac{y_{\max} + r}{y_{\min} + r}$. -/
theorem steadyStateRatio_lt_concentrationRatio {r D tSym yMin yMax : ℝ} (hr : 0 < r) (hD : 0 < D)
    (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax) :
    (yMax + r) / (yMin + r) < concentrationRatio r D tSym yMin yMax := by
  have hyMax : 0 < yMax := hyMin.trans hylim
  have hanti := strictAntiOn_concentrationRatio_tSym hr hD hyMin hylim
  have htend := tendsto_concentrationRatio_tSym_atTop hr hD hyMin hyMax
  have hle : (yMax + r) / (yMin + r) ≤ concentrationRatio r D (tSym + 1) yMin yMax := by
    refine le_of_tendsto_of_tendsto htend tendsto_const_nhds ?_
    filter_upwards [eventually_ge_atTop (tSym + 1)] with t hge
    exact hanti.antitoneOn (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by linarith)) hge
  exact hle.trans_lt (hanti ht (Set.mem_Ioi.2 (by linarith)) (by linarith))

end Papers.arxiv_2310_13991

end
