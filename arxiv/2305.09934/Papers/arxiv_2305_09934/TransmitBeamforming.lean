module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingzhe Xu, Cheng Lu, Zhibin Deng, Ya-Feng
   Liu, "New semidefinite relaxations for a class of complex quadratic programming problems",
   arXiv:2305.09934, https://arxiv.org/abs/2305.09934, DOI:
   https://doi.org/10.1007/s10898-023-01290-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09934.LiftedRelaxation
public import Papers.arxiv_2305_09934.DiscretePhaseHull
import Mathlib.Analysis.Matrix.Order

/-!
# Discrete Transmit Beamforming and Enhanced Semidefinite Relaxations

This module formalizes the discrete transmit beamforming problem for multi-receiver downlink
channels $Q_i = h_i h_i^\dagger$ with $m$-bit per-antenna amplitude quantization on
$\{\Delta, 2\Delta, \ldots, 2^m \Delta\}$, $M$-ary uniform discrete phases $\mathcal{A}^M$,
total power limit $P_{\mathrm{tot}}$, and per-antenna peak power $P_{\mathrm{max}}$, together
with its classical and enhanced semidefinite relaxations, unconditional upper boundedness,
supremum relaxation chain (both for general $\Delta$ and for $\Delta = \sqrt{P_{\mathrm{max}}} /
2^m$), redundancy of the McCormick inequalities on $[\Delta, \sqrt{P_{\mathrm{max}}}]$ for
$M \ge 3$, and a concrete non-degenerate 4-antenna 2-receiver rank-one channel witness at
$m = 3$, $M = 8$, $P_{\mathrm{max}} = 20$, $P_{\mathrm{tot}} = 40$, and $\Delta = \sqrt{20} / 8$.

## Main declarations

- **Amplitude quantization grid**:
  `Papers.arxiv_2305_09934.amplitudeGrid`,
  `Papers.arxiv_2305_09934.amplitudeGrid_def`,
  `Papers.arxiv_2305_09934.mem_amplitudeGrid_iff`,
  `Papers.arxiv_2305_09934.amplitudeGrid_subset_Icc`.
- **Discrete transmit beamforming problem**:
  `Papers.arxiv_2305_09934.IsBeamformingFeasible`,
  `Papers.arxiv_2305_09934.isBeamformingFeasible_def`,
  `Papers.arxiv_2305_09934.isBeamformingFeasible_iff`,
  `Papers.arxiv_2305_09934.beamformingObjValues`,
  `Papers.arxiv_2305_09934.beamformingObjValues_def`,
  `Papers.arxiv_2305_09934.mem_beamformingObjValues_iff`.
- **Classical and enhanced semidefinite relaxations**:
  `Papers.arxiv_2305_09934.IsBeamformingCSDPFeasible`,
  `Papers.arxiv_2305_09934.isBeamformingCSDPFeasible_def`,
  `Papers.arxiv_2305_09934.isBeamformingCSDPFeasible_iff`,
  `Papers.arxiv_2305_09934.beamformingCSDPObjValues`,
  `Papers.arxiv_2305_09934.beamformingCSDPObjValues_def`,
  `Papers.arxiv_2305_09934.mem_beamformingCSDPObjValues_iff`,
  `Papers.arxiv_2305_09934.IsBeamformingECSDPFeasible`,
  `Papers.arxiv_2305_09934.isBeamformingECSDPFeasible_def`,
  `Papers.arxiv_2305_09934.isBeamformingECSDPFeasible_iff`,
  `Papers.arxiv_2305_09934.beamformingECSDPObjValues`,
  `Papers.arxiv_2305_09934.beamformingECSDPObjValues_def`,
  `Papers.arxiv_2305_09934.mem_beamformingECSDPObjValues_iff`.
- **Relaxation hierarchy, upper bounds, and McCormick redundancy**:
  `Papers.arxiv_2305_09934.isBeamformingECSDPFeasible_of_isBeamformingFeasible`,
  `Papers.arxiv_2305_09934.isBeamformingECSDPFeasible_of_isBeamformingFeasible_sqrt`,
  `Papers.arxiv_2305_09934.isBeamformingCSDPFeasible_of_isBeamformingECSDPFeasible`,
  `Papers.arxiv_2305_09934.beamformingObjValues_subset_beamformingECSDPObjValues`,
  `Papers.arxiv_2305_09934.beamformingECSDPObjValues_subset_beamformingCSDPObjValues`,
  `Papers.arxiv_2305_09934.bddAbove_beamformingCSDPObjValues`,
  `Papers.arxiv_2305_09934.sSup_beamforming_relaxation_chain`,
  `Papers.arxiv_2305_09934.sSup_beamforming_relaxation_chain_sqrt`,
  `Papers.arxiv_2305_09934.isBeamformingECSDPFeasible_iff_with_mccormick`.
- **Concrete 4-antenna, 2-receiver benchmark witness**:
  `Papers.arxiv_2305_09934.beamformingBenchmarkChannelVec`,
  `Papers.arxiv_2305_09934.beamformingBenchmarkChannel`,
  `Papers.arxiv_2305_09934.beamformingBenchmarkVector`,
  `Papers.arxiv_2305_09934.isBeamformingFeasible_beamformingBenchmark`,
  `Papers.arxiv_2305_09934.beamformingObjValues_benchmark_nonempty`,
  `Papers.arxiv_2305_09934.beamforming_benchmark_nonvacuity`.

## Source correspondence

Anchored to `CSDR.tex` (`arXiv:2305.09934v1`):

- Section 5.2, Eq. `\label{beamforming}` (lines 784–795):
  `Papers.arxiv_2305_09934.amplitudeGrid`,
  `Papers.arxiv_2305_09934.amplitudeGrid_subset_Icc`,
  `Papers.arxiv_2305_09934.IsBeamformingFeasible`,
  `Papers.arxiv_2305_09934.beamformingObjValues`.
- Section 5.2, Eqs. `(26)`–`(27)` (lines 797–817):
  `Papers.arxiv_2305_09934.IsBeamformingCSDPFeasible`,
  `Papers.arxiv_2305_09934.beamformingCSDPObjValues`,
  `Papers.arxiv_2305_09934.IsBeamformingECSDPFeasible`,
  `Papers.arxiv_2305_09934.beamformingECSDPObjValues`,
  `Papers.arxiv_2305_09934.isBeamformingECSDPFeasible_of_isBeamformingFeasible`,
  `Papers.arxiv_2305_09934.isBeamformingECSDPFeasible_of_isBeamformingFeasible_sqrt`,
  `Papers.arxiv_2305_09934.isBeamformingCSDPFeasible_of_isBeamformingECSDPFeasible`,
  `Papers.arxiv_2305_09934.beamformingObjValues_subset_beamformingECSDPObjValues`,
  `Papers.arxiv_2305_09934.beamformingECSDPObjValues_subset_beamformingCSDPObjValues`,
  `Papers.arxiv_2305_09934.bddAbove_beamformingCSDPObjValues`,
  `Papers.arxiv_2305_09934.sSup_beamforming_relaxation_chain`,
  `Papers.arxiv_2305_09934.sSup_beamforming_relaxation_chain_sqrt`,
  `Papers.arxiv_2305_09934.isBeamformingECSDPFeasible_iff_with_mccormick`.
- Section 5.2 non-degenerate rank-one channel witness (lines 819–855):
  `Papers.arxiv_2305_09934.beamformingBenchmarkChannelVec`,
  `Papers.arxiv_2305_09934.beamformingBenchmarkChannel`,
  `Papers.arxiv_2305_09934.beamformingBenchmarkVector`,
  `Papers.arxiv_2305_09934.isBeamformingFeasible_beamformingBenchmark`,
  `Papers.arxiv_2305_09934.beamformingObjValues_benchmark_nonempty`,
  `Papers.arxiv_2305_09934.beamforming_benchmark_nonvacuity`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_09934

open Matrix
open scoped ComplexOrder

/-! ### Private polar and phase-hull helpers -/

section Helpers

private lemma norm_ofReal_mul_exp {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma vecMulVec_apply_mem_convexHull_gSet_uniformPhaseSet {n M : ℕ} (hM : 0 < M)
    {x : Fin n → ℂ} (hx : ∀ i : Fin n, phaseMem (x i) (uniformPhaseSet M)) (i j : Fin n) :
    (Matrix.vecMulVec x (star x)) i j ∈ convexHull ℝ (gSet (uniformPhaseSet M)
      ((Matrix.vecMulVec (fun a ↦ ‖x a‖) (fun a ↦ ‖x a‖)) i j)) := by
  have hne : (uniformPhaseSet M).Nonempty := uniformPhaseSet_nonempty hM
  obtain ⟨θ, hθ, hz_eq⟩ := (phaseMem_iff_exists_polar hne).mp
    (phaseMem_mul_star_uniformPhaseSet hM (hx i) (hx j))
  have hr : 0 ≤ ‖x i‖ * ‖x j‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hnorm : ‖x i * star (x j)‖ = ‖x i‖ * ‖x j‖ := by rw [norm_mul, norm_star]
  refine subset_convexHull ℝ _ ?_
  simp only [Matrix.vecMulVec_apply, Pi.star_apply]
  rw [gSet_eq_polar hne hr]
  exact ⟨θ, hθ, by rwa [← hnorm]⟩

private lemma nonneg_of_mem_convexHull_gSet {A : Set ℝ} {r : ℝ} {z : ℂ}
    (hz : z ∈ convexHull ℝ (gSet A r)) : 0 ≤ r := by
  by_contra hr_neg
  push Not at hr_neg
  have hempty : gSet A r = ∅ := by
    ext w
    simp only [gSet_def, hr_neg.ne, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hnorm _; linarith [norm_nonneg w]
  rw [hempty, convexHull_empty] at hz
  exact hz

private lemma polar_mem_uniformPhaseSet {M : ℕ} (k : ℕ) (hk : k < M) {r θ : ℝ}
    (hr : 0 ≤ r) (hθ : θ = (k : ℝ) / (M : ℝ) * (2 * Real.pi)) :
    phaseMem ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (uniformPhaseSet M) := by
  rw [phaseMem_iff_exists_polar (uniformPhaseSet_nonempty (Nat.zero_lt_of_lt hk))]
  have hmem : θ ∈ uniformPhaseSet M := by rw [uniformPhaseSet_def]; exact ⟨k, hk, hθ⟩
  exact ⟨θ, hmem, by rw [norm_ofReal_mul_exp hr]⟩

private lemma exp_three_pi_div_two_mul_I :
    Complex.exp (((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
  have harg : ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I =
      (Real.pi : ℂ) * Complex.I + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
  have hhalf : ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast; rfl
  rw [hhalf, Complex.exp_pi_div_two_mul_I, neg_one_mul]

end Helpers

/-! ### Discrete transmit beamforming problem and relaxations -/

section TransmitBeamforming

/-- Discrete per-antenna amplitude grid `{Δ, 2Δ, ..., 2^m Δ}` for `m`-bit uniform quantization
with step size `Δ`. -/
def amplitudeGrid (m : ℕ) (Δ : ℝ) : Set ℝ :=
  {a : ℝ | ∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 ^ m ∧ a = (d : ℝ) * Δ}

/-- Definitional equality for `Papers.arxiv_2305_09934.amplitudeGrid`. -/
lemma amplitudeGrid_def (m : ℕ) (Δ : ℝ) :
    amplitudeGrid m Δ = {a : ℝ | ∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 ^ m ∧ a = (d : ℝ) * Δ} := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.amplitudeGrid`. -/
@[simp, grind =]
lemma mem_amplitudeGrid_iff {m : ℕ} {Δ a : ℝ} :
    a ∈ amplitudeGrid m Δ ↔ ∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 ^ m ∧ a = (d : ℝ) * Δ := by
  rw [amplitudeGrid_def, Set.mem_ofPred_eq]

/-- For nonnegative step size `0 ≤ Δ`, every quantized amplitude in `amplitudeGrid m Δ` lies in
the continuous interval `[Δ, 2^m * Δ]`. -/
theorem amplitudeGrid_subset_Icc {m : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    amplitudeGrid m Δ ⊆ Set.Icc Δ ((2 ^ m : ℝ) * Δ) := by
  intro a ha
  rw [mem_amplitudeGrid_iff] at ha
  rcases ha with ⟨d, hd1, hd2, rfl⟩
  have hd_high : (d : ℝ) ≤ (2 ^ m : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hd2
  exact ⟨by simpa only [one_mul] using mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr hd1) hΔ,
    mul_le_mul_of_nonneg_right hd_high hΔ⟩

/-- Feasibility predicate for the `n`-antenna, `k`-receiver discrete transmit beamforming problem
with signal-to-noise scaling `γ_snr * σ_sq`, total power bound `P_tot`, `m`-bit amplitude grid
step `Δ`, and `M`-ary uniform discrete phase alphabet. -/
def IsBeamformingFeasible {n k : ℕ} (Q : Fin k → Matrix (Fin n) (Fin n) ℂ)
    (γ_snr σ_sq P_tot Δ : ℝ) (m M : ℕ) (t : ℝ) (x : Fin n → ℂ) : Prop :=
  (∀ i : Fin k, t * γ_snr * σ_sq ≤ quadForm (Q i) x) ∧ (∑ j : Fin n, ‖x j‖ ^ 2 ≤ P_tot) ∧
    (∀ j : Fin n, ‖x j‖ ∈ amplitudeGrid m Δ) ∧ (∀ j : Fin n, phaseMem (x j) (uniformPhaseSet M))

/-- Definitional equality for `Papers.arxiv_2305_09934.IsBeamformingFeasible`. -/
lemma isBeamformingFeasible_def {n k : ℕ} (Q : Fin k → Matrix (Fin n) (Fin n) ℂ)
    (γ_snr σ_sq P_tot Δ : ℝ) (m M : ℕ) (t : ℝ) (x : Fin n → ℂ) :
    IsBeamformingFeasible Q γ_snr σ_sq P_tot Δ m M t x =
      ((∀ i : Fin k, t * γ_snr * σ_sq ≤ quadForm (Q i) x) ∧
        (∑ j : Fin n, ‖x j‖ ^ 2 ≤ P_tot) ∧
        (∀ j : Fin n, ‖x j‖ ∈ amplitudeGrid m Δ) ∧
        (∀ j : Fin n, phaseMem (x j) (uniformPhaseSet M))) := by rfl

/-- Characterization of `Papers.arxiv_2305_09934.IsBeamformingFeasible`. -/
@[simp, grind =]
lemma isBeamformingFeasible_iff {n k : ℕ} {Q : Fin k → Matrix (Fin n) (Fin n) ℂ}
    {γ_snr σ_sq P_tot Δ : ℝ} {m M : ℕ} {t : ℝ} {x : Fin n → ℂ} :
    IsBeamformingFeasible Q γ_snr σ_sq P_tot Δ m M t x ↔
      (∀ i : Fin k, t * γ_snr * σ_sq ≤ quadForm (Q i) x) ∧
        (∑ j : Fin n, ‖x j‖ ^ 2 ≤ P_tot) ∧
        (∀ j : Fin n, ‖x j‖ ∈ amplitudeGrid m Δ) ∧
        (∀ j : Fin n, phaseMem (x j) (uniformPhaseSet M)) := by rfl

/-- Set of achievable objective levels `t` for the discrete transmit beamforming problem. -/
def beamformingObjValues {n k : ℕ} (Q : Fin k → Matrix (Fin n) (Fin n) ℂ)
    (γ_snr σ_sq P_tot Δ : ℝ) (m M : ℕ) : Set ℝ :=
  {t : ℝ | ∃ x : Fin n → ℂ, IsBeamformingFeasible Q γ_snr σ_sq P_tot Δ m M t x}

/-- Definitional equality for `Papers.arxiv_2305_09934.beamformingObjValues`. -/
lemma beamformingObjValues_def {n k : ℕ} (Q : Fin k → Matrix (Fin n) (Fin n) ℂ)
    (γ_snr σ_sq P_tot Δ : ℝ) (m M : ℕ) :
    beamformingObjValues Q γ_snr σ_sq P_tot Δ m M =
      {t : ℝ | ∃ x : Fin n → ℂ, IsBeamformingFeasible Q γ_snr σ_sq P_tot Δ m M t x} := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.beamformingObjValues`. -/
@[simp, grind =]
lemma mem_beamformingObjValues_iff {n k : ℕ}
    {Q : Fin k → Matrix (Fin n) (Fin n) ℂ} {γ_snr σ_sq P_tot Δ : ℝ} {m M : ℕ} {t : ℝ} :
    t ∈ beamformingObjValues Q γ_snr σ_sq P_tot Δ m M ↔
      ∃ x : Fin n → ℂ, IsBeamformingFeasible Q γ_snr σ_sq P_tot Δ m M t x := by
  rw [beamformingObjValues_def, Set.mem_ofPred_eq]

/-- Feasibility predicate for the classical semidefinite relaxation of the discrete transmit
beamforming problem with continuous per-antenna power bounds `[Δ^2, P_max]`. -/
def IsBeamformingCSDPFeasible {n k : ℕ} (Q : Fin k → Matrix (Fin n) (Fin n) ℂ)
    (γ_snr σ_sq P_tot Δ P_max : ℝ) (t : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i : Fin k, t * γ_snr * σ_sq ≤ frobInner (Q i) X) ∧ (X.trace.re ≤ P_tot) ∧
    (∀ j : Fin n, Δ ^ 2 ≤ (X j j).re ∧ (X j j).re ≤ P_max) ∧ X.PosSemidef

/-- Definitional equality for `Papers.arxiv_2305_09934.IsBeamformingCSDPFeasible`. -/
lemma isBeamformingCSDPFeasible_def {n k : ℕ} (Q : Fin k → Matrix (Fin n) (Fin n) ℂ)
    (γ_snr σ_sq P_tot Δ P_max : ℝ) (t : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :
    IsBeamformingCSDPFeasible Q γ_snr σ_sq P_tot Δ P_max t X =
      ((∀ i : Fin k, t * γ_snr * σ_sq ≤ frobInner (Q i) X) ∧ (X.trace.re ≤ P_tot) ∧
        (∀ j : Fin n, Δ ^ 2 ≤ (X j j).re ∧ (X j j).re ≤ P_max) ∧ X.PosSemidef) := by rfl

/-- Characterization of `Papers.arxiv_2305_09934.IsBeamformingCSDPFeasible`. -/
@[simp, grind =]
lemma isBeamformingCSDPFeasible_iff {n k : ℕ}
    {Q : Fin k → Matrix (Fin n) (Fin n) ℂ} {γ_snr σ_sq P_tot Δ P_max : ℝ} {t : ℝ}
    {X : Matrix (Fin n) (Fin n) ℂ} :
    IsBeamformingCSDPFeasible Q γ_snr σ_sq P_tot Δ P_max t X ↔
      (∀ i : Fin k, t * γ_snr * σ_sq ≤ frobInner (Q i) X) ∧ (X.trace.re ≤ P_tot) ∧
        (∀ j : Fin n, Δ ^ 2 ≤ (X j j).re ∧ (X j j).re ≤ P_max) ∧ X.PosSemidef := by rfl

/-- Set of achievable objective levels `t` for the classical semidefinite relaxation of discrete
transmit beamforming. -/
def beamformingCSDPObjValues {n k : ℕ} (Q : Fin k → Matrix (Fin n) (Fin n) ℂ)
    (γ_snr σ_sq P_tot Δ P_max : ℝ) : Set ℝ :=
  {t : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℂ,
    IsBeamformingCSDPFeasible Q γ_snr σ_sq P_tot Δ P_max t X}

/-- Definitional equality for `Papers.arxiv_2305_09934.beamformingCSDPObjValues`. -/
lemma beamformingCSDPObjValues_def {n k : ℕ} (Q : Fin k → Matrix (Fin n) (Fin n) ℂ)
    (γ_snr σ_sq P_tot Δ P_max : ℝ) :
    beamformingCSDPObjValues Q γ_snr σ_sq P_tot Δ P_max =
      {t : ℝ | ∃ X : Matrix (Fin n) (Fin n) ℂ,
        IsBeamformingCSDPFeasible Q γ_snr σ_sq P_tot Δ P_max t X} := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.beamformingCSDPObjValues`. -/
@[simp, grind =]
lemma mem_beamformingCSDPObjValues_iff {n k : ℕ}
    {Q : Fin k → Matrix (Fin n) (Fin n) ℂ} {γ_snr σ_sq P_tot Δ P_max : ℝ} {t : ℝ} :
    t ∈ beamformingCSDPObjValues Q γ_snr σ_sq P_tot Δ P_max ↔
      ∃ X : Matrix (Fin n) (Fin n) ℂ,
        IsBeamformingCSDPFeasible Q γ_snr σ_sq P_tot Δ P_max t X := by
  rw [beamformingCSDPObjValues_def, Set.mem_ofPred_eq]

/-- Feasibility predicate for the enhanced semidefinite relaxation of discrete transmit beamforming
coupling `X` and `R` through the uniform discrete phase hulls on `E`. -/
def IsBeamformingECSDPFeasible {n k : ℕ} (Q : Fin k → Matrix (Fin n) (Fin n) ℂ)
    (γ_snr σ_sq P_tot Δ P_max : ℝ) (M : ℕ) (E : Set (Fin n × Fin n)) (t : ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i : Fin k, t * γ_snr * σ_sq ≤ frobInner (Q i) X) ∧ (X.trace.re ≤ P_tot) ∧
    (∀ j : Fin n, Δ ^ 2 ≤ R j j ∧ R j j = (X j j).re ∧ (X j j).re ≤ P_max) ∧
    (∀ p ∈ E, X p.1 p.2 ∈ convexHull ℝ (gSet (uniformPhaseSet M) (R p.1 p.2))) ∧
    X.PosSemidef ∧ R.PosSemidef

/-- Definitional equality for `Papers.arxiv_2305_09934.IsBeamformingECSDPFeasible`. -/
lemma isBeamformingECSDPFeasible_def {n k : ℕ} (Q : Fin k → Matrix (Fin n) (Fin n) ℂ)
    (γ_snr σ_sq P_tot Δ P_max : ℝ) (M : ℕ) (E : Set (Fin n × Fin n)) (t : ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℝ) :
    IsBeamformingECSDPFeasible Q γ_snr σ_sq P_tot Δ P_max M E t X R =
      ((∀ i : Fin k, t * γ_snr * σ_sq ≤ frobInner (Q i) X) ∧ (X.trace.re ≤ P_tot) ∧
        (∀ j : Fin n, Δ ^ 2 ≤ R j j ∧ R j j = (X j j).re ∧ (X j j).re ≤ P_max) ∧
        (∀ p ∈ E, X p.1 p.2 ∈ convexHull ℝ (gSet (uniformPhaseSet M) (R p.1 p.2))) ∧
        X.PosSemidef ∧ R.PosSemidef) := by rfl

/-- Characterization of `Papers.arxiv_2305_09934.IsBeamformingECSDPFeasible`. -/
@[simp, grind =]
lemma isBeamformingECSDPFeasible_iff {n k : ℕ}
    {Q : Fin k → Matrix (Fin n) (Fin n) ℂ} {γ_snr σ_sq P_tot Δ P_max : ℝ} {M : ℕ}
    {E : Set (Fin n × Fin n)} {t : ℝ} {X : Matrix (Fin n) (Fin n) ℂ}
    {R : Matrix (Fin n) (Fin n) ℝ} :
    IsBeamformingECSDPFeasible Q γ_snr σ_sq P_tot Δ P_max M E t X R ↔
      (∀ i : Fin k, t * γ_snr * σ_sq ≤ frobInner (Q i) X) ∧ (X.trace.re ≤ P_tot) ∧
        (∀ j : Fin n, Δ ^ 2 ≤ R j j ∧ R j j = (X j j).re ∧ (X j j).re ≤ P_max) ∧
        (∀ p ∈ E, X p.1 p.2 ∈ convexHull ℝ (gSet (uniformPhaseSet M) (R p.1 p.2))) ∧
        X.PosSemidef ∧ R.PosSemidef := by rfl

/-- Set of achievable objective levels `t` for the enhanced semidefinite relaxation of discrete
transmit beamforming. -/
def beamformingECSDPObjValues {n k : ℕ} (Q : Fin k → Matrix (Fin n) (Fin n) ℂ)
    (γ_snr σ_sq P_tot Δ P_max : ℝ) (M : ℕ) (E : Set (Fin n × Fin n)) : Set ℝ :=
  {t : ℝ | ∃ (X : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℝ),
    IsBeamformingECSDPFeasible Q γ_snr σ_sq P_tot Δ P_max M E t X R}

/-- Definitional equality for `Papers.arxiv_2305_09934.beamformingECSDPObjValues`. -/
lemma beamformingECSDPObjValues_def {n k : ℕ} (Q : Fin k → Matrix (Fin n) (Fin n) ℂ)
    (γ_snr σ_sq P_tot Δ P_max : ℝ) (M : ℕ) (E : Set (Fin n × Fin n)) :
    beamformingECSDPObjValues Q γ_snr σ_sq P_tot Δ P_max M E =
      {t : ℝ | ∃ (X : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℝ),
        IsBeamformingECSDPFeasible Q γ_snr σ_sq P_tot Δ P_max M E t X R} := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.beamformingECSDPObjValues`. -/
@[simp, grind =]
lemma mem_beamformingECSDPObjValues_iff {n k : ℕ}
    {Q : Fin k → Matrix (Fin n) (Fin n) ℂ} {γ_snr σ_sq P_tot Δ P_max : ℝ} {M : ℕ}
    {E : Set (Fin n × Fin n)} {t : ℝ} :
    t ∈ beamformingECSDPObjValues Q γ_snr σ_sq P_tot Δ P_max M E ↔
      ∃ (X : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℝ),
        IsBeamformingECSDPFeasible Q γ_snr σ_sq P_tot Δ P_max M E t X R := by
  rw [beamformingECSDPObjValues_def, Set.mem_ofPred_eq]

/-! ### Relaxation hierarchy, upper bounds, and McCormick redundancy -/

/-- When all channel matrices `Q i` are Hermitian, `0 ≤ Δ`, `0 < M`, and `((2^m) * Δ)^2 ≤ P_max`,
lifting any feasible beamforming solution `(t, x)` to `X = x xᴴ` and `R = r rᵀ` (`r j = ‖x j‖`)
yields a feasible solution of the enhanced semidefinite relaxation. -/
theorem isBeamformingECSDPFeasible_of_isBeamformingFeasible {n k : ℕ}
    {Q : Fin k → Matrix (Fin n) (Fin n) ℂ} (hQ : ∀ i, (Q i).IsHermitian)
    {γ_snr σ_sq P_tot Δ P_max : ℝ} (hΔ : 0 ≤ Δ) {m M : ℕ} (hM : 0 < M)
    (hP_max : ((2 ^ m : ℝ) * Δ) ^ 2 ≤ P_max) (E : Set (Fin n × Fin n))
    {t : ℝ} {x : Fin n → ℂ}
    (hx : IsBeamformingFeasible Q γ_snr σ_sq P_tot Δ m M t x) :
    IsBeamformingECSDPFeasible Q γ_snr σ_sq P_tot Δ P_max M E t
      (Matrix.vecMulVec x (star x)) (Matrix.vecMulVec (fun j ↦ ‖x j‖) (fun j ↦ ‖x j‖)) := by
  rw [isBeamformingFeasible_iff] at hx
  rcases hx with ⟨hsnr, htot, hamp, hphase⟩
  rw [isBeamformingECSDPFeasible_iff]
  refine ⟨fun i ↦ by rw [frobInner_vecMulVec_star (hQ i) x]; exact hsnr i,
    by rw [re_trace_vecMulVec_star]; exact htot, ?_,
    fun p _ ↦ vecMulVec_apply_mem_convexHull_gSet_uniformPhaseSet hM hphase p.1 p.2,
    posSemidef_vecMulVec_star x, posSemidef_vecMulVec_self_real _⟩
  intro j
  rw [re_vecMulVec_star_diag, Matrix.vecMulVec_apply, ← sq]
  obtain ⟨hlow, hhigh⟩ := amplitudeGrid_subset_Icc hΔ (hamp j)
  have htop_nonneg : 0 ≤ (2 ^ m : ℝ) * Δ := mul_nonneg (by positivity) hΔ
  exact ⟨(sq_le_sq₀ hΔ (norm_nonneg _)).mpr hlow, rfl,
    ((sq_le_sq₀ (norm_nonneg _) htop_nonneg).mpr hhigh).trans hP_max⟩

/-- Specialization of `isBeamformingECSDPFeasible_of_isBeamformingFeasible` to the canonical
quantization step size `Δ = √P_max / 2^m` for `0 ≤ P_max`. -/
theorem isBeamformingECSDPFeasible_of_isBeamformingFeasible_sqrt {n k : ℕ}
    {Q : Fin k → Matrix (Fin n) (Fin n) ℂ} (hQ : ∀ i, (Q i).IsHermitian)
    {γ_snr σ_sq P_tot P_max : ℝ} (hP : 0 ≤ P_max) {m M : ℕ} (hM : 0 < M)
    (E : Set (Fin n × Fin n)) {t : ℝ} {x : Fin n → ℂ}
    (hx : IsBeamformingFeasible Q γ_snr σ_sq P_tot (Real.sqrt P_max / 2 ^ m) m M t x) :
    IsBeamformingECSDPFeasible Q γ_snr σ_sq P_tot (Real.sqrt P_max / 2 ^ m) P_max M E t
      (Matrix.vecMulVec x (star x)) (Matrix.vecMulVec (fun j ↦ ‖x j‖) (fun j ↦ ‖x j‖)) := by
  have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hΔ : 0 ≤ Real.sqrt P_max / 2 ^ m := div_nonneg (Real.sqrt_nonneg _) h2m_pos.le
  have hP_max : ((2 ^ m : ℝ) * (Real.sqrt P_max / 2 ^ m)) ^ 2 ≤ P_max := by
    rw [mul_div_cancel₀ _ h2m_pos.ne', Real.sq_sqrt hP]
  exact isBeamformingECSDPFeasible_of_isBeamformingFeasible hQ hΔ hM hP_max E hx

/-- Dropping the auxiliary matrix `R` and phase-hull constraints maps any feasible solution of the
beamforming enhanced semidefinite relaxation to a feasible solution of the classical semidefinite
relaxation. -/
theorem isBeamformingCSDPFeasible_of_isBeamformingECSDPFeasible {n k : ℕ}
    {Q : Fin k → Matrix (Fin n) (Fin n) ℂ} {γ_snr σ_sq P_tot Δ P_max : ℝ} {M : ℕ}
    {E : Set (Fin n × Fin n)} {t : ℝ} {X : Matrix (Fin n) (Fin n) ℂ}
    {R : Matrix (Fin n) (Fin n) ℝ}
    (h : IsBeamformingECSDPFeasible Q γ_snr σ_sq P_tot Δ P_max M E t X R) :
    IsBeamformingCSDPFeasible Q γ_snr σ_sq P_tot Δ P_max t X := by
  rw [isBeamformingECSDPFeasible_iff] at h
  rcases h with ⟨hsnr, htot, hdiag, _, hX, _⟩
  rw [isBeamformingCSDPFeasible_iff]
  exact ⟨hsnr, htot, fun j ↦ ⟨(hdiag j).2.1 ▸ (hdiag j).1, (hdiag j).2.2⟩, hX⟩

/-- Under Hermitian channels `Q i`, `0 ≤ Δ`, `0 < M`, and `((2^m) * Δ)^2 ≤ P_max`, the achievable
objective values of discrete transmit beamforming are contained in those of its enhanced
semidefinite relaxation. -/
theorem beamformingObjValues_subset_beamformingECSDPObjValues {n k : ℕ}
    {Q : Fin k → Matrix (Fin n) (Fin n) ℂ} (hQ : ∀ i, (Q i).IsHermitian)
    (γ_snr σ_sq P_tot : ℝ) {Δ P_max : ℝ} (hΔ : 0 ≤ Δ) {m M : ℕ} (hM : 0 < M)
    (hP_max : ((2 ^ m : ℝ) * Δ) ^ 2 ≤ P_max) (E : Set (Fin n × Fin n)) :
    beamformingObjValues Q γ_snr σ_sq P_tot Δ m M ⊆
      beamformingECSDPObjValues Q γ_snr σ_sq P_tot Δ P_max M E := by
  intro t ht
  rw [mem_beamformingObjValues_iff] at ht
  rcases ht with ⟨x, hx⟩
  exact mem_beamformingECSDPObjValues_iff.mpr
    ⟨_, _, isBeamformingECSDPFeasible_of_isBeamformingFeasible hQ hΔ hM hP_max E hx⟩

/-- The achievable objective values of the enhanced semidefinite relaxation of discrete transmit
beamforming are contained in those of the classical semidefinite relaxation. -/
theorem beamformingECSDPObjValues_subset_beamformingCSDPObjValues {n k : ℕ}
    (Q : Fin k → Matrix (Fin n) (Fin n) ℂ) (γ_snr σ_sq P_tot Δ P_max : ℝ)
    (M : ℕ) (E : Set (Fin n × Fin n)) :
    beamformingECSDPObjValues Q γ_snr σ_sq P_tot Δ P_max M E ⊆
      beamformingCSDPObjValues Q γ_snr σ_sq P_tot Δ P_max := by
  intro t ht
  rw [mem_beamformingECSDPObjValues_iff] at ht
  rcases ht with ⟨X, R, hXR⟩
  exact mem_beamformingCSDPObjValues_iff.mpr
    ⟨X, isBeamformingCSDPFeasible_of_isBeamformingECSDPFeasible hXR⟩

/-- When there is at least one receiver (`0 < k`) and strictly positive noise/SNR parameters
(`0 < γ_snr`, `0 < σ_sq`), the classical semidefinite relaxation objective set
`beamformingCSDPObjValues` is bounded above. -/
theorem bddAbove_beamformingCSDPObjValues {n k : ℕ} (hk : 0 < k)
    (Q : Fin k → Matrix (Fin n) (Fin n) ℂ) {γ_snr σ_sq : ℝ}
    (hγ : 0 < γ_snr) (hσ : 0 < σ_sq) (P_tot Δ P_max : ℝ) :
    BddAbove (beamformingCSDPObjValues Q γ_snr σ_sq P_tot Δ P_max) := by
  let i₀ : Fin k := ⟨0, hk⟩
  have hden : 0 < γ_snr * σ_sq := mul_pos hγ hσ
  refine ⟨((∑ a : Fin n, ∑ b : Fin n, ‖(Q i₀)ᴴ a b‖) * max 0 P_max) / (γ_snr * σ_sq), ?_⟩
  intro t ht
  rw [mem_beamformingCSDPObjValues_iff] at ht
  rcases ht with ⟨X, hX⟩
  rw [isBeamformingCSDPFeasible_iff] at hX
  have hfrob := frobInner_le_of_posSemidef_of_re_diag_le (Q i₀) hX.2.2.2 fun j ↦ (hX.2.2.1 j).2
  exact (le_div_iff₀ hden).mpr ((mul_assoc t γ_snr σ_sq).symm.trans_le ((hX.1 i₀).trans hfrob))

/-- Supremum relaxation chain for discrete transmit beamforming: when `0 < k`, all `Q i` are
Hermitian, `0 < γ_snr`, `0 < σ_sq`, `0 ≤ Δ`, `0 < M`, `((2^m) * Δ)^2 ≤ P_max`, and the discrete
beamforming problem is feasible, its supremum objective value is bounded above by the enhanced
semidefinite relaxation, which is bounded above by the classical semidefinite relaxation. -/
theorem sSup_beamforming_relaxation_chain {n k : ℕ} (hk : 0 < k)
    {Q : Fin k → Matrix (Fin n) (Fin n) ℂ} (hQ : ∀ i, (Q i).IsHermitian)
    {γ_snr σ_sq P_tot Δ P_max : ℝ} (hγ : 0 < γ_snr) (hσ : 0 < σ_sq) (hΔ : 0 ≤ Δ)
    {m M : ℕ} (hM : 0 < M) (hP_max : ((2 ^ m : ℝ) * Δ) ^ 2 ≤ P_max)
    (E : Set (Fin n × Fin n))
    (hne : (beamformingObjValues Q γ_snr σ_sq P_tot Δ m M).Nonempty) :
    sSup (beamformingObjValues Q γ_snr σ_sq P_tot Δ m M) ≤
        sSup (beamformingECSDPObjValues Q γ_snr σ_sq P_tot Δ P_max M E) ∧
      sSup (beamformingECSDPObjValues Q γ_snr σ_sq P_tot Δ P_max M E) ≤
        sSup (beamformingCSDPObjValues Q γ_snr σ_sq P_tot Δ P_max) := by
  have hsub₁ := beamformingObjValues_subset_beamformingECSDPObjValues
    hQ γ_snr σ_sq P_tot hΔ hM hP_max E
  have hsub₂ := beamformingECSDPObjValues_subset_beamformingCSDPObjValues
    Q γ_snr σ_sq P_tot Δ P_max M E
  have hbdd_csdp := bddAbove_beamformingCSDPObjValues hk Q hγ hσ P_tot Δ P_max
  exact ⟨csSup_le_csSup (hbdd_csdp.mono hsub₂) hne hsub₁,
    csSup_le_csSup hbdd_csdp (hne.mono hsub₁) hsub₂⟩

/-- Specialization of `sSup_beamforming_relaxation_chain` to the canonical quantization step size
`Δ = √P_max / 2^m` for `0 ≤ P_max`. -/
theorem sSup_beamforming_relaxation_chain_sqrt {n k : ℕ} (hk : 0 < k)
    {Q : Fin k → Matrix (Fin n) (Fin n) ℂ} (hQ : ∀ i, (Q i).IsHermitian)
    {γ_snr σ_sq P_tot P_max : ℝ} (hγ : 0 < γ_snr) (hσ : 0 < σ_sq) (hP : 0 ≤ P_max)
    {m M : ℕ} (hM : 0 < M) (E : Set (Fin n × Fin n))
    (hne : (beamformingObjValues Q γ_snr σ_sq P_tot (Real.sqrt P_max / 2 ^ m) m M).Nonempty) :
    sSup (beamformingObjValues Q γ_snr σ_sq P_tot (Real.sqrt P_max / 2 ^ m) m M) ≤
        sSup (beamformingECSDPObjValues Q γ_snr σ_sq P_tot
          (Real.sqrt P_max / 2 ^ m) P_max M E) ∧
      sSup (beamformingECSDPObjValues Q γ_snr σ_sq P_tot
          (Real.sqrt P_max / 2 ^ m) P_max M E) ≤
        sSup (beamformingCSDPObjValues Q γ_snr σ_sq P_tot (Real.sqrt P_max / 2 ^ m) P_max) := by
  have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  have hΔ : 0 ≤ Real.sqrt P_max / 2 ^ m := div_nonneg (Real.sqrt_nonneg _) h2m_pos.le
  have hP_max : ((2 ^ m : ℝ) * (Real.sqrt P_max / 2 ^ m)) ^ 2 ≤ P_max := by
    rw [mul_div_cancel₀ _ h2m_pos.ne', Real.sq_sqrt hP]
  exact sSup_beamforming_relaxation_chain hk hQ hγ hσ hΔ hM hP_max E hne

/-- For `3 ≤ M`, `0 ≤ Δ`, and `Δ ^ 2 ≤ P_max`, adjoining the lower and upper McCormick linear
inequalities on `[Δ, √P_max]` for all `p ∈ E` leaves the feasible `X`-projection of the
beamforming enhanced semidefinite relaxation unchanged, explaining why the simplified relaxation
omits explicit McCormick cuts. -/
theorem isBeamformingECSDPFeasible_iff_with_mccormick {n k : ℕ}
    (Q : Fin k → Matrix (Fin n) (Fin n) ℂ) (γ_snr σ_sq P_tot : ℝ)
    {Δ P_max : ℝ} (hΔ : 0 ≤ Δ) (hΔP : Δ ^ 2 ≤ P_max) {M : ℕ} (hM : 3 ≤ M)
    (E : Set (Fin n × Fin n)) (t : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :
    (∃ R : Matrix (Fin n) (Fin n) ℝ,
        IsBeamformingECSDPFeasible Q γ_snr σ_sq P_tot Δ P_max M E t X R) ↔
      ∃ R : Matrix (Fin n) (Fin n) ℝ,
        IsBeamformingECSDPFeasible Q γ_snr σ_sq P_tot Δ P_max M E t X R ∧
          ∀ p ∈ E,
            mccormickLowerIneq Δ (Real.sqrt P_max) Δ (Real.sqrt P_max)
              (R p.1 p.1) (R p.2 p.2) (R p.1 p.2) ∧
            mccormickUpperIneq Δ (Real.sqrt P_max) Δ (Real.sqrt P_max)
              (R p.1 p.1) (R p.2 p.2) (R p.1 p.2) := by
  constructor
  · rintro ⟨R, hXR⟩
    rw [isBeamformingECSDPFeasible_iff] at hXR
    rcases hXR with ⟨hsnr, htot, hdiag, hg, hX, hR⟩
    let r : Fin n → ℝ := fun j ↦ Real.sqrt (X j j).re
    let R' : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec r r
    have hdiag_nonneg : ∀ j : Fin n, 0 ≤ (X j j).re := re_diag_nonneg_of_posSemidef hX
    have hR'_diag : ∀ j : Fin n, R' j j = (X j j).re := fun j ↦ by
      change Real.sqrt (X j j).re * Real.sqrt (X j j).re = (X j j).re
      exact Real.mul_self_sqrt (hdiag_nonneg j)
    have hΔP_sqrt : Δ ≤ Real.sqrt P_max := Real.le_sqrt_of_sq_le hΔP
    have hP_nonneg : 0 ≤ P_max := (sq_nonneg Δ).trans hΔP
    refine ⟨R', ?_, ?_⟩
    · rw [isBeamformingECSDPFeasible_iff]
      refine ⟨hsnr, htot,
        fun j ↦ ⟨(hdiag j).1.trans_eq ((hdiag j).2.1.trans (hR'_diag j).symm),
          hR'_diag j, (hdiag j).2.2⟩, ?_, hX, posSemidef_vecMulVec_self_real r⟩
      intro p hp
      have hRp_nonneg : 0 ≤ R p.1 p.2 := nonneg_of_mem_convexHull_gSet (hg p hp)
      have hR'_nonneg : 0 ≤ R' p.1 p.2 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hsq_le : (R p.1 p.2) ^ 2 ≤ (R' p.1 p.2) ^ 2 := by
        calc
          (R p.1 p.2) ^ 2
              ≤ R p.1 p.1 * R p.2 p.2 := sq_apply_le_diag_mul_of_posSemidef_real hR p.1 p.2
          _ = (X p.1 p.1).re * (X p.2 p.2).re := by rw [(hdiag p.1).2.1, (hdiag p.2).2.1]
          _ = R' p.1 p.1 * R' p.2 p.2 := by rw [hR'_diag p.1, hR'_diag p.2]
          _ = (R' p.1 p.2) ^ 2 := by simp only [R', Matrix.vecMulVec_apply]; ring
      exact convexHull_gSet_mono (fun _ hs ↦ zero_mem_convexHull_gSet_uniformPhaseSet hM hs)
        hRp_nonneg ((sq_le_sq₀ hRp_nonneg hR'_nonneg).mp hsq_le) (hg p hp)
    · intro p _
      have hmem : (R' p.1 p.1, R' p.2 p.2, R' p.1 p.2) ∈
          hSet Δ (Real.sqrt P_max) Δ (Real.sqrt P_max) := by
        rw [mem_hSet_iff, Real.sq_sqrt hP_nonneg]
        dsimp only
        refine ⟨(hdiag p.1).1.trans_eq ((hdiag p.1).2.1.trans (hR'_diag p.1).symm),
          (hR'_diag p.1).trans_le (hdiag p.1).2.2,
          (hdiag p.2).1.trans_eq ((hdiag p.2).2.1.trans (hR'_diag p.2).symm),
          (hR'_diag p.2).trans_le (hdiag p.2).2.2,
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
        rw [hR'_diag p.1, hR'_diag p.2]
        change (Real.sqrt (X p.1 p.1).re * Real.sqrt (X p.2 p.2).re) ^ 2 = _
        rw [mul_pow, Real.sq_sqrt (hdiag_nonneg p.1), Real.sq_sqrt (hdiag_nonneg p.2)]
      exact ⟨mccormickLowerIneq_of_mem_hSet hΔ hΔP_sqrt hΔ hΔP_sqrt hmem,
        mccormickUpperIneq_of_mem_hSet hΔ hΔP_sqrt hΔ hΔP_sqrt hmem⟩
  · rintro ⟨R, hXR, _⟩; exact ⟨R, hXR⟩

/-! ### Concrete 4-antenna, 2-receiver rank-one channel benchmark -/

/-- Concrete 4-antenna, 2-receiver channel vectors for the discrete transmit beamforming
benchmark. -/
def beamformingBenchmarkChannelVec : Fin 2 → Fin 4 → ℂ
  | 0 => ![1, Complex.I, 1, -Complex.I]
  | 1 => ![1, 1, 1, 1]

/-- Rank-one Hermitian channel matrices `Q i = h_i h_iᴴ` associated with
`beamformingBenchmarkChannelVec`. -/
def beamformingBenchmarkChannel (i : Fin 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.vecMulVec (beamformingBenchmarkChannelVec i) (star (beamformingBenchmarkChannelVec i))

/-- Concrete 4-antenna transmit vector with 3-bit discrete amplitudes (`8Δ, 4Δ, 4Δ, 4Δ` at
`Δ = √20 / 8`), 8-PSK phases (`0, π / 2, π / 4, 3π / 2`), and total power `35 ≤ 40`. -/
noncomputable def beamformingBenchmarkVector : Fin 4 → ℂ :=
  let Δ : ℝ := Real.sqrt 20 / 8
  ![((8 * Δ : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I),
    ((4 * Δ : ℝ) : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I),
    ((4 * Δ : ℝ) : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I),
    ((4 * Δ : ℝ) : ℂ) * Complex.exp (((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I)]

private lemma isHermitian_beamformingBenchmarkChannel (i : Fin 2) :
    (beamformingBenchmarkChannel i).IsHermitian :=
  isHermitian_vecMulVec_star (beamformingBenchmarkChannelVec i)

private lemma beamformingBenchmarkVector_power_and_grid :
    (∑ j : Fin 4, ‖beamformingBenchmarkVector j‖ ^ 2 ≤ 40) ∧
      (∀ j : Fin 4, ‖beamformingBenchmarkVector j‖ ∈ amplitudeGrid 3 (Real.sqrt 20 / 8)) ∧
      (∀ j : Fin 4, phaseMem (beamformingBenchmarkVector j) (uniformPhaseSet 8)) := by
  let Δ : ℝ := Real.sqrt 20 / 8
  have hΔ : 0 ≤ Δ := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hΔ_sq : Δ ^ 2 = 5 / 16 := by
    change (Real.sqrt 20 / 8) ^ 2 = 5 / 16; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hn0 : ‖beamformingBenchmarkVector 0‖ = 8 * Δ := norm_ofReal_mul_exp (by positivity) 0
  have hn1 : ‖beamformingBenchmarkVector 1‖ = 4 * Δ :=
    norm_ofReal_mul_exp (by positivity) (Real.pi / 2)
  have hn2 : ‖beamformingBenchmarkVector 2‖ = 4 * Δ :=
    norm_ofReal_mul_exp (by positivity) (Real.pi / 4)
  have hn3 : ‖beamformingBenchmarkVector 3‖ = 4 * Δ :=
    norm_ofReal_mul_exp (by positivity) (3 * Real.pi / 2)
  refine ⟨?_, ?_, ?_⟩
  · rw [Fin.sum_univ_four, hn0, hn1, hn2, hn3]
    calc
      (8 * Δ) ^ 2 + (4 * Δ) ^ 2 + (4 * Δ) ^ 2 + (4 * Δ) ^ 2 = 112 * Δ ^ 2 := by ring
      _ = 35 := by rw [hΔ_sq]; norm_num
      _ ≤ 40 := by norm_num
  · intro j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [hn0, mem_amplitudeGrid_iff]; exact ⟨8, by norm_num, by norm_num, by push_cast; rfl⟩
    · rw [hn1, mem_amplitudeGrid_iff]; exact ⟨4, by norm_num, by norm_num, by push_cast; rfl⟩
    · rw [hn2, mem_amplitudeGrid_iff]; exact ⟨4, by norm_num, by norm_num, by push_cast; rfl⟩
    · rw [hn3, mem_amplitudeGrid_iff]; exact ⟨4, by norm_num, by norm_num, by push_cast; rfl⟩
  · intro j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact polar_mem_uniformPhaseSet 0 (by norm_num) (mul_nonneg (by norm_num) hΔ) (by ring)
    · exact polar_mem_uniformPhaseSet 2 (by norm_num) (mul_nonneg (by norm_num) hΔ) (by ring)
    · exact polar_mem_uniformPhaseSet 1 (by norm_num) (mul_nonneg (by norm_num) hΔ) (by ring)
    · exact polar_mem_uniformPhaseSet 6 (by norm_num) (mul_nonneg (by norm_num) hΔ) (by ring)

/-- Concrete feasibility of `(t, x) = (10, beamformingBenchmarkVector)` for the 4-antenna,
2-receiver rank-one channel benchmark at `m = 3`, `M = 8`, `P_tot = 40`, `P_max = 20`,
`Δ = √20 / 8`, `γ_snr = 2`, and `σ_sq = 1`. -/
theorem isBeamformingFeasible_beamformingBenchmark :
    IsBeamformingFeasible beamformingBenchmarkChannel 2 1 40 (Real.sqrt 20 / 8) 3 8
      10 beamformingBenchmarkVector := by
  obtain ⟨htot, hamp, hphase⟩ := beamformingBenchmarkVector_power_and_grid
  rw [isBeamformingFeasible_iff]
  refine ⟨?_, htot, hamp, hphase⟩
  have hexp0 : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = 1 := by simp
  have hexp1 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    have hhalf : ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast; rfl
    rw [hhalf, Complex.exp_pi_div_two_mul_I]
  have hexp3 : Complex.exp (((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I :=
    exp_three_pi_div_two_mul_I
  have hterm : 0 ≤ Real.sqrt 20 * Real.sqrt 2 * (1 / 4) := by positivity
  intro i
  rw [show beamformingBenchmarkChannel i = Matrix.vecMulVec (beamformingBenchmarkChannelVec i)
      (star (beamformingBenchmarkChannelVec i)) from rfl, quadForm_vecMulVec_star]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hre : 2 * Real.sqrt 20 ≤
        (star (beamformingBenchmarkChannelVec 0) ⬝ᵥ beamformingBenchmarkVector).re := by
      simp only [beamformingBenchmarkChannelVec, beamformingBenchmarkVector, dotProduct,
        Fin.sum_univ_four, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        hexp0, hexp1, hexp3]
      simp only [star_one, Complex.star_def, Complex.conj_I, map_neg, Complex.add_re,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
        Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four]
      ring_nf
      linarith
    have hsq : (2 * Real.sqrt 20) ^ 2 ≤
        ‖star (beamformingBenchmarkChannelVec 0) ⬝ᵥ beamformingBenchmarkVector‖ ^ 2 :=
      (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr (hre.trans (Complex.re_le_norm _))
    have hval : (2 * Real.sqrt 20) ^ 2 = (80 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  · have hre : Real.sqrt 20 ≤
        (star (beamformingBenchmarkChannelVec 1) ⬝ᵥ beamformingBenchmarkVector).re := by
      simp only [beamformingBenchmarkChannelVec, beamformingBenchmarkVector, dotProduct,
        Fin.sum_univ_four, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        hexp0, hexp1, hexp3]
      simp only [star_one, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
        Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four]
      ring_nf
      linarith
    have hsq : (Real.sqrt 20) ^ 2 ≤
        ‖star (beamformingBenchmarkChannelVec 1) ⬝ᵥ beamformingBenchmarkVector‖ ^ 2 :=
      (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mpr (hre.trans (Complex.re_le_norm _))
    rw [Real.sq_sqrt (by norm_num)] at hsq
    linarith

/-- For any SNR/noise scaling `(γ_snr, σ_sq)`, the discrete transmit beamforming objective value
set on the 4-antenna rank-one benchmark (`m = 3, M = 8, P_tot = 40, Δ = √20 / 8`) is nonempty. -/
theorem beamformingObjValues_benchmark_nonempty (γ_snr σ_sq : ℝ) :
    (beamformingObjValues beamformingBenchmarkChannel γ_snr σ_sq
      40 (Real.sqrt 20 / 8) 3 8).Nonempty := by
  obtain ⟨htot, hamp, hphase⟩ := beamformingBenchmarkVector_power_and_grid
  refine ⟨0, mem_beamformingObjValues_iff.mpr ⟨beamformingBenchmarkVector, ?_⟩⟩
  rw [isBeamformingFeasible_iff]
  refine ⟨fun i ↦ ?_, htot, hamp, hphase⟩
  rw [zero_mul, zero_mul, show beamformingBenchmarkChannel i =
      Matrix.vecMulVec (beamformingBenchmarkChannelVec i)
        (star (beamformingBenchmarkChannelVec i)) from rfl, quadForm_vecMulVec_star]
  exact sq_nonneg _

/-- Joint non-vacuity of the 4-antenna rank-one discrete transmit beamforming benchmark (`n = 4,
k = 2, m = 3, M = 8, P_max = 20, P_tot = 40, Δ = √20 / 8, γ_snr = 2, σ_sq = 1`): the two channel
matrices are distinct, the feasible transmit vector has strictly non-real entries, `t = 10` is
feasible, and the full supremum relaxation chain holds with `10 ≤ sSup beamformingObjValues`. -/
theorem beamforming_benchmark_nonvacuity (E : Set (Fin 4 × Fin 4)) :
    beamformingBenchmarkChannel 0 ≠ beamformingBenchmarkChannel 1 ∧
      (beamformingBenchmarkVector 2).im ≠ 0 ∧
      (10 : ℝ) ∈ beamformingObjValues beamformingBenchmarkChannel 2 1 40 (Real.sqrt 20 / 8) 3 8 ∧
      (10 : ℝ) ≤
        sSup (beamformingObjValues beamformingBenchmarkChannel 2 1 40 (Real.sqrt 20 / 8) 3 8) ∧
      sSup (beamformingObjValues beamformingBenchmarkChannel 2 1 40 (Real.sqrt 20 / 8) 3 8) ≤
        sSup (beamformingECSDPObjValues beamformingBenchmarkChannel 2 1
          40 (Real.sqrt 20 / 8) 20 8 E) ∧
      sSup (beamformingECSDPObjValues beamformingBenchmarkChannel 2 1
          40 (Real.sqrt 20 / 8) 20 8 E) ≤
        sSup (beamformingCSDPObjValues beamformingBenchmarkChannel 2 1
          40 (Real.sqrt 20 / 8) 20) := by
  have hmem10 : (10 : ℝ) ∈
      beamformingObjValues beamformingBenchmarkChannel 2 1 40 (Real.sqrt 20 / 8) 3 8 :=
    mem_beamformingObjValues_iff.mpr
      ⟨beamformingBenchmarkVector, isBeamformingFeasible_beamformingBenchmark⟩
  have hP_max : ((2 ^ 3 : ℝ) * (Real.sqrt 20 / 8)) ^ 2 ≤ 20 := by
    rw [show (2 ^ 3 : ℝ) * (Real.sqrt 20 / 8) = Real.sqrt 20 by ring, Real.sq_sqrt (by norm_num)]
  have hΔ : 0 ≤ Real.sqrt 20 / 8 := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hchain := sSup_beamforming_relaxation_chain (by norm_num)
    isHermitian_beamformingBenchmarkChannel (by norm_num) (by norm_num) hΔ (by norm_num)
    hP_max E ⟨10, hmem10⟩
  have hbdd_obj := (bddAbove_beamformingCSDPObjValues (by norm_num) beamformingBenchmarkChannel
      (by norm_num) (by norm_num) 40 (Real.sqrt 20 / 8) 20).mono
    ((beamformingObjValues_subset_beamformingECSDPObjValues
        isHermitian_beamformingBenchmarkChannel 2 1 40 hΔ (by norm_num) hP_max E).trans
      (beamformingECSDPObjValues_subset_beamformingCSDPObjValues
        beamformingBenchmarkChannel 2 1 40 (Real.sqrt 20 / 8) 20 8 E))
  refine ⟨?_, ?_, hmem10, le_csSup hbdd_obj hmem10, hchain.1, hchain.2⟩
  · intro heq
    have hentry := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ (M 0 1).im) heq
    simp [beamformingBenchmarkChannel, beamformingBenchmarkChannelVec,
      Matrix.vecMulVec_apply] at hentry
  · change (((4 * (Real.sqrt 20 / 8) : ℝ) : ℂ) *
      Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)).im ≠ 0
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
      zero_mul, add_zero]
    exact (mul_pos (mul_pos (by norm_num) (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))).ne'

end TransmitBeamforming

end Papers.arxiv_2305_09934
