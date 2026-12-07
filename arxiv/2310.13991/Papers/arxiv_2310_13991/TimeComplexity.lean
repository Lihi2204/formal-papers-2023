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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Theta

/-!
# Operational and Asymptotic Time Complexity Analysis for CSK-CT

This module formalizes the operational and asymptotic time complexity analysis of Section V-A
of Shitiri and Cho (`arXiv:2310.13991v2`) under standard Lean axioms.

In an $M$-ary concentration shift keying system with $K$ transmitters, conventional benchmark CSK
computes $K (M - 1)$ transmitter-specific detection thresholds from $K$ channel impulse response
(CIR) evaluations, yielding $\Theta(K)$ scaling in $K$ (for fixed $M \ge 2$) and joint scaling
$\Theta(n^2)$ under $K = M = n$. By contrast, concentration shift keying with common detection
thresholds (CSK-CT) computes a single common set of $M - 1$ thresholds from two boundary CIR
evaluations at $y_{\min}$ and $y_{\max}$, yielding $K$-independent $\Theta(1)$ scaling in $K$
(for $M \ge 2$) and linear $\Theta(M)$ scaling in the modulation order $M$ (and $\Theta(n)$
under joint scaling $M = n$).

## Main declarations

* `Papers.arxiv_2310_13991.cskctThresholdCount`,
  `Papers.arxiv_2310_13991.benchmarkThresholdCount`,
  `Papers.arxiv_2310_13991.cskctCIRCount`,
  `Papers.arxiv_2310_13991.benchmarkCIRCount`: Threshold computation counts and CIR evaluation
  counts for CSK-CT and benchmark CSK, with comparison inequalities and ratio identities.
* `Papers.arxiv_2310_13991.isBigO_cskctThresholdCount_transmitters`,
  `Papers.arxiv_2310_13991.isTheta_cskctThresholdCount_transmitters`,
  `Papers.arxiv_2310_13991.isBigO_benchmarkThresholdCount_transmitters`,
  `Papers.arxiv_2310_13991.isTheta_benchmarkThresholdCount_transmitters`: Fixed-$M$ asymptotic
  $\mathcal{O}$ and $\Theta$ scaling of threshold counts in the transmitter count $K$.
* `Papers.arxiv_2310_13991.isBigO_cskctThresholdCount_symbols`,
  `Papers.arxiv_2310_13991.isTheta_cskctThresholdCount_symbols`,
  `Papers.arxiv_2310_13991.isTheta_cskctThresholdCount_joint`,
  `Papers.arxiv_2310_13991.isTheta_benchmarkThresholdCount_joint`: Modulation-order and joint
  asymptotic scaling of threshold counts.
* `Papers.arxiv_2310_13991.isTheta_cskctCIRCount_transmitters`,
  `Papers.arxiv_2310_13991.isTheta_benchmarkCIRCount_transmitters`: Asymptotic $\Theta(1)$
  and $\Theta(K)$ scaling of CIR evaluation counts in the transmitter count $K$.

## Source correspondence

* Section V-A: threshold computation counts (`M - 1` vs.
  `K * (M - 1)`), boundary and transmitter CIR counts (`2` vs. `K`), comparisons for
  $K \ge 2$ and $K \ge 3$, and asymptotic $\mathcal{O}$ / $\Theta$ complexity bounds in $K$,
  $M$, and joint parameter $n$.
-/

public section

namespace Papers.arxiv_2310_13991

open Filter Asymptotics
open scoped Asymptotics

/-! ### Operational threshold and CIR evaluation counts -/

/-- Number of common detection thresholds computed by the receiver in $M$-ary CSK-CT, equal to
$M - 1$ independently of the number of transmitters $K$. -/
def cskctThresholdCount (M : ℕ) : ℕ :=
  M - 1

/-- Defining formula for `cskctThresholdCount`. -/
theorem cskctThresholdCount_def (M : ℕ) :
    cskctThresholdCount M = M - 1 := by rfl

/-- Binary CSK-CT ($M = 2$, BCSK) requires exactly $1$ common threshold computation. -/
@[simp, grind =]
theorem cskctThresholdCount_two :
    cskctThresholdCount 2 = 1 := by rfl

/-- Quaternary CSK-CT ($M = 4$, 4-CSK) requires exactly $3$ common threshold computations. -/
@[simp, grind =]
theorem cskctThresholdCount_four :
    cskctThresholdCount 4 = 3 := by rfl

/-- For modulation order $M \ge 2$, the CSK-CT threshold count $M - 1$ is strictly positive. -/
theorem cskctThresholdCount_pos {M : ℕ} (hM : 2 ≤ M) :
    0 < cskctThresholdCount M := by
  rw [cskctThresholdCount_def]
  omega

/-- Number of transmitter-specific detection thresholds computed by the receiver in $M$-ary
benchmark CSK across $K$ transmitters, equal to $K (M - 1)$. -/
def benchmarkThresholdCount (K M : ℕ) : ℕ :=
  K * (M - 1)

/-- Defining formula for `benchmarkThresholdCount`. -/
theorem benchmarkThresholdCount_def (K M : ℕ) :
    benchmarkThresholdCount K M = K * (M - 1) := by rfl

/-- The benchmark CSK threshold count factors as $K$ times the CSK-CT threshold count. -/
theorem benchmarkThresholdCount_eq_mul_cskctThresholdCount (K M : ℕ) :
    benchmarkThresholdCount K M = K * cskctThresholdCount M := by rfl

/-- For a single-transmitter system ($K = 1$), benchmark CSK and CSK-CT require the same number
of threshold computations $M - 1$. -/
@[simp, grind =]
theorem benchmarkThresholdCount_one (M : ℕ) :
    benchmarkThresholdCount 1 M = cskctThresholdCount M := by
  rw [benchmarkThresholdCount_def, cskctThresholdCount_def, one_mul]

/-- For $K = 0$ transmitters, the benchmark threshold count is $0$. -/
@[simp, grind =]
theorem benchmarkThresholdCount_zero_left (M : ℕ) :
    benchmarkThresholdCount 0 M = 0 := by
  rw [benchmarkThresholdCount_def, zero_mul]

/-- For at least one transmitter ($K \ge 1$), the CSK-CT threshold count does not exceed the
benchmark CSK threshold count. -/
theorem cskctThresholdCount_le_benchmarkThresholdCount {K : ℕ} (hK : 1 ≤ K) (M : ℕ) :
    cskctThresholdCount M ≤ benchmarkThresholdCount K M := by
  rw [benchmarkThresholdCount_eq_mul_cskctThresholdCount]
  exact Nat.le_mul_of_pos_left _ hK

/-- For any multi-transmitter system ($K \ge 2$) with modulation order $M \ge 2$, CSK-CT requires
strictly fewer threshold computations than benchmark CSK. -/
theorem cskctThresholdCount_lt_benchmarkThresholdCount {K M : ℕ} (hK : 2 ≤ K) (hM : 2 ≤ M) :
    cskctThresholdCount M < benchmarkThresholdCount K M := by
  rw [benchmarkThresholdCount_eq_mul_cskctThresholdCount]
  calc
    cskctThresholdCount M = 1 * cskctThresholdCount M := (one_mul _).symm
    _ < K * cskctThresholdCount M :=
      Nat.mul_lt_mul_of_pos_right hK (cskctThresholdCount_pos hM)

/-- For $M \ge 2$, the ratio of benchmark CSK threshold computations to CSK-CT threshold
computations is exactly the number of transmitters $K$. -/
theorem benchmarkThresholdCount_div_cskctThresholdCount {K M : ℕ} (hM : 2 ≤ M) :
    benchmarkThresholdCount K M / cskctThresholdCount M = K := by
  rw [benchmarkThresholdCount_eq_mul_cskctThresholdCount]
  exact Nat.mul_div_cancel K (cskctThresholdCount_pos hM)

/-- Number of channel impulse response evaluations required by CSK-CT (at the two boundary
distances $y_{\min}$ and $y_{\max}$), equal to $2$. -/
def cskctCIRCount : ℕ := 2

/-- Defining formula for `cskctCIRCount`. -/
theorem cskctCIRCount_def :
    cskctCIRCount = 2 := by rfl

/-- Number of channel impulse response evaluations required by benchmark CSK (one at each
transmitter distance $y_1, \ldots, y_K$), equal to $K$. -/
def benchmarkCIRCount (K : ℕ) : ℕ := K

/-- Defining formula for `benchmarkCIRCount`. -/
theorem benchmarkCIRCount_def (K : ℕ) :
    benchmarkCIRCount K = K := by rfl

/-- For $K \ge 2$ transmitters, CSK-CT requires at most as many CIR evaluations as benchmark
CSK. -/
theorem cskctCIRCount_le_benchmarkCIRCount {K : ℕ} (hK : 2 ≤ K) :
    cskctCIRCount ≤ benchmarkCIRCount K := by
  rw [cskctCIRCount_def, benchmarkCIRCount_def]
  exact hK

/-- For $K \ge 3$ transmitters, CSK-CT requires strictly fewer CIR evaluations than benchmark
CSK. -/
theorem cskctCIRCount_lt_benchmarkCIRCount {K : ℕ} (hK : 3 ≤ K) :
    cskctCIRCount < benchmarkCIRCount K := by
  rw [cskctCIRCount_def, benchmarkCIRCount_def]
  exact hK

/-! ### Asymptotic scaling in transmitters, modulation order, and joint parameters -/

/-- Fixed-$M$ asymptotic transmitter scaling: as $K \to \infty$, the CSK-CT threshold count is
$\mathcal{O}(1)$. -/
theorem isBigO_cskctThresholdCount_transmitters (M : ℕ) :
    (fun _ : ℕ ↦ (cskctThresholdCount M : ℝ)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound (cskctThresholdCount M : ℝ) (Eventually.of_forall fun _ ↦ ?_)
  simp

/-- Fixed-$M$ exact asymptotic transmitter scaling: for $M \ge 2$, the CSK-CT threshold count is
$\Theta(1)$ as $K \to \infty$. -/
theorem isTheta_cskctThresholdCount_transmitters {M : ℕ} (hM : 2 ≤ M) :
    (fun _ : ℕ ↦ (cskctThresholdCount M : ℝ)) =Θ[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine ⟨isBigO_cskctThresholdCount_transmitters M, ?_⟩
  have hpos : (0 : ℝ) < (cskctThresholdCount M : ℝ) :=
    Nat.cast_pos.2 (cskctThresholdCount_pos hM)
  refine IsBigO.of_bound (cskctThresholdCount M : ℝ)⁻¹ (Eventually.of_forall fun _ ↦ ?_)
  rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Fixed-$M$ asymptotic transmitter scaling: as $K \to \infty$, the benchmark CSK threshold count
is $\mathcal{O}(K)$. -/
theorem isBigO_benchmarkThresholdCount_transmitters (M : ℕ) :
    (fun K : ℕ ↦ (benchmarkThresholdCount K M : ℝ)) =O[atTop] (fun K : ℕ ↦ (K : ℝ)) := by
  refine IsBigO.of_bound (cskctThresholdCount M : ℝ) (Eventually.of_forall fun K ↦ ?_)
  rw [benchmarkThresholdCount_eq_mul_cskctThresholdCount, Nat.cast_mul,
    Real.norm_of_nonneg (by positivity), Real.norm_natCast, mul_comm]

/-- Fixed-$M$ exact asymptotic transmitter scaling: for $M \ge 2$, the benchmark CSK threshold
count is $\Theta(K)$ as $K \to \infty$. -/
theorem isTheta_benchmarkThresholdCount_transmitters {M : ℕ} (hM : 2 ≤ M) :
    (fun K : ℕ ↦ (benchmarkThresholdCount K M : ℝ)) =Θ[atTop] (fun K : ℕ ↦ (K : ℝ)) := by
  refine ⟨isBigO_benchmarkThresholdCount_transmitters M, ?_⟩
  have h1 : (1 : ℝ) ≤ (cskctThresholdCount M : ℝ) := by
    exact_mod_cast cskctThresholdCount_pos hM
  refine IsBigO.of_bound 1 (Eventually.of_forall fun K ↦ ?_)
  rw [benchmarkThresholdCount_eq_mul_cskctThresholdCount, Nat.cast_mul, Real.norm_natCast,
    Real.norm_of_nonneg (by positivity), one_mul]
  exact le_mul_of_one_le_right (Nat.cast_nonneg K) h1

/-- Modulation-order scaling: as $M \to \infty$, the CSK-CT threshold count $M - 1$ is
$\mathcal{O}(M)$. -/
theorem isBigO_cskctThresholdCount_symbols :
    (fun M : ℕ ↦ (cskctThresholdCount M : ℝ)) =O[atTop] (fun M : ℕ ↦ (M : ℝ)) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun M ↦ ?_)
  rw [Real.norm_natCast, Real.norm_natCast, one_mul, cskctThresholdCount_def]
  exact_mod_cast Nat.sub_le M 1

/-- Modulation-order exact scaling: as $M \to \infty$, the CSK-CT threshold count $M - 1$ is
$\Theta(M)$. -/
theorem isTheta_cskctThresholdCount_symbols :
    (fun M : ℕ ↦ (cskctThresholdCount M : ℝ)) =Θ[atTop] (fun M : ℕ ↦ (M : ℝ)) := by
  refine ⟨isBigO_cskctThresholdCount_symbols, ?_⟩
  refine IsBigO.of_bound 2 (eventually_atTop.2 ⟨2, fun M hM ↦ ?_⟩)
  rw [Real.norm_natCast, Real.norm_natCast, cskctThresholdCount_def, Nat.cast_sub (by omega),
    Nat.cast_one]
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  linarith

/-- Joint parameter scaling ($M = n$): the CSK-CT threshold count scales as $\mathcal{O}(n)$ as
$n \to \infty$. -/
theorem isBigO_cskctThresholdCount_joint :
    (fun n : ℕ ↦ (cskctThresholdCount n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
  isBigO_cskctThresholdCount_symbols

/-- Joint parameter exact scaling ($M = n$): the CSK-CT threshold count scales as $\Theta(n)$ as
$n \to \infty$. -/
theorem isTheta_cskctThresholdCount_joint :
    (fun n : ℕ ↦ (cskctThresholdCount n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
  isTheta_cskctThresholdCount_symbols

/-- Joint parameter scaling ($K = M = n$): the benchmark CSK threshold count $n (n - 1)$ scales
as $\mathcal{O}(n^2)$ as $n \to \infty$. -/
theorem isBigO_benchmarkThresholdCount_joint :
    (fun n : ℕ ↦ (benchmarkThresholdCount n n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_natCast, Real.norm_of_nonneg (sq_nonneg (n : ℝ)), one_mul,
    benchmarkThresholdCount_def, sq]
  have hle : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
  exact_mod_cast hle

/-- Joint parameter exact scaling ($K = M = n$): the benchmark CSK threshold count $n (n - 1)$
scales as $\Theta(n^2)$ as $n \to \infty$. -/
theorem isTheta_benchmarkThresholdCount_joint :
    (fun n : ℕ ↦ (benchmarkThresholdCount n n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine ⟨isBigO_benchmarkThresholdCount_joint, ?_⟩
  refine IsBigO.of_bound 2 (eventually_atTop.2 ⟨2, fun n hn ↦ ?_⟩)
  rw [Real.norm_natCast, Real.norm_of_nonneg (sq_nonneg (n : ℝ)), benchmarkThresholdCount_def,
    Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-- Transmitter scaling of CIR evaluations for CSK-CT: since CSK-CT evaluates only two boundary
CIRs ($y_{\min}$ and $y_{\max}$), its CIR evaluation count scales as $\Theta(1)$ as
$K \to \infty$. -/
theorem isTheta_cskctCIRCount_transmitters :
    (fun _ : ℕ ↦ (cskctCIRCount : ℝ)) =Θ[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · refine IsBigO.of_bound (2 : ℝ) (Eventually.of_forall fun _ ↦ ?_)
    rw [cskctCIRCount_def, Nat.cast_ofNat, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg zero_le_one, mul_one]
  · refine IsBigO.of_bound (2 : ℝ)⁻¹ (Eventually.of_forall fun _ ↦ ?_)
    rw [cskctCIRCount_def, Nat.cast_ofNat, Real.norm_of_nonneg zero_le_one,
      Real.norm_of_nonneg (by positivity)]
    norm_num

/-- Transmitter scaling of CIR evaluations for benchmark CSK: since benchmark CSK evaluates one
CIR per transmitter distance $y_1, \ldots, y_K$, its CIR evaluation count scales as $\Theta(K)$
as $K \to \infty$. -/
theorem isTheta_benchmarkCIRCount_transmitters :
    (fun K : ℕ ↦ (benchmarkCIRCount K : ℝ)) =Θ[atTop] (fun K : ℕ ↦ (K : ℝ)) := by
  simp_rw [benchmarkCIRCount_def]
  exact isTheta_refl _ _

end Papers.arxiv_2310_13991
