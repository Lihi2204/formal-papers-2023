module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Jiang, Bin Lyu, Pengcheng Chen, Zhen
   Yang, "Sum-Rate Maximization in Active RIS-Assisted Multi-Antenna WPCN", arXiv:2301.01915
   (v1), https://arxiv.org/abs/2301.01915. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Topology.Order.MonotoneConvergence
public import Papers.arxiv_2301_01915.SystemModel
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Active-RIS Reflection Optimization (SCA) and Alternating Optimization Convergence

Formalizes the wireless information transmission (WIT) active-RIS reflection optimization and the
global convergence analysis of the alternating optimization (AO) algorithm from Sections IV.D and
IV.E and Appendix B of Jiang, Lyu, Chen, and Yang (`arXiv:2301.01915v1`).

## Main declarations

- `witDirectScalar`, `witRisRxVec`, `witCascadeVec`: effective direct channel scalar `g_{d,k}`,
  RIS-to-RS receive-combined vector `g_{r,k}`, and cascaded user-RIS-RS vector `b_k`.
- `witNumerator_eq`, `witDenominator_phase_invariant`, `witRisAmpPower_phase_invariant`:
  decomposition of problem **(P3)** into `K` independent per-user SNR subproblems **(P4)** and
  invariance of noise power and RIS amplification power under phase shifts `θ_wit`.
- `optimalRisPhaseRaw`, `optimalRisPhase`, `ampOnlySnr`, `snr_le_ampOnlySnr`,
  `snr_optimalRisPhase_eq_ampOnlySnr`: closed-form optimal WIT phase shifts (`[0, 2π)`-wrapped)
  achieving the amplitude-only SNR upper bound `\bar{γ}_k` while preserving feasibility in **(P1)**.
- `scaMajorant`, `sqrt_mul_le_scaMajorant`, `p4_1_iff_p4_2`, `scaFeasible_implies_ampOnlySnr_ge`,
  `prevIterate_isFeasibleP4Sca`: first-order Taylor majorizer `\mathcal{G}(\bar{γ}_k, n_k; t)`
  for `\sqrt{n_k \bar{γ}_k}`, equivalence between **(P4-1)** and **(P4-2)**, and feasibility and
  monotonicity of the successive convex approximation (SCA) subproblem **(P4-3)**.
- `harvestedEnergyBound`, `harvestedEnergy_le_bound`, `sumRateUpperBound`, `sumRate_le_upperBound`,
  `ao_objective_converges`: closed-form budget-dependent upper bounds on harvested energy and
  sum-rate across the feasible set of **(P1)**, implying convergence of any monotone feasible AO
  iterate sequence.

## Source correspondence

- `final_main.tex`: Section IV.D (Problems **P3**, **P4**, **P4-1**,
  **P4-2**, **P4-3**, Proposition 2 `\label{Prooptimal_ris_phase}`, Algorithm 3 `\label{al:sca}`,
  Eqs. `\eqref{gamma}`–`\eqref{init_n}`), Appendix B (`\label{appendix:phase}`, Problems **P4-4**,
  **P4-5**), and Section IV.E (Algorithm 4 `\label{al:ao}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_01915

open scoped ComplexConjugate Matrix

section Definitions

variable {M N L K : ℕ}

/-- Effective direct uplink channel scalar `g_{d,k} = w_k^H g_{d,k} ∈ ℂ` after RS receive
beamforming (`\eqref{gamma}`). -/
noncomputable def witDirectScalar (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) : ℂ :=
  star (u.w_rx k) ⬝ᵥ sys.g_d k

lemma witDirectScalar_def (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) :
    witDirectScalar sys u k = star (u.w_rx k) ⬝ᵥ sys.g_d k := rfl

/-- Receive-combined RIS-to-RS channel vector `g_{r,k} = G_r^H w_k ∈ ℂ^N`, satisfying
`g_{r,k}^H = w_k^H G_r` (`\eqref{gamma}`). -/
noncomputable def witRisRxVec (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) : Fin N → ℂ :=
  sys.G_rᴴ *ᵥ u.w_rx k

lemma witRisRxVec_def (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) :
    witRisRxVec sys u k = sys.G_rᴴ *ᵥ u.w_rx k := rfl

/-- Cascaded user-RIS-RS effective vector `b_k ∈ ℂ^N` defined entrywise by
`b_{k,n} = g_{r,k,n} \overline{g_{u,k,n}}`, so `b_k^H = g_{r,k}^H \mathrm{diag}(g_{u,k})`
(`\eqref{gamma}`). -/
noncomputable def witCascadeVec (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) : Fin N → ℂ :=
  fun n ↦ witRisRxVec sys u k n * star (sys.g_u k n)

lemma witCascadeVec_def (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) :
    witCascadeVec sys u k = fun n ↦ witRisRxVec sys u k n * star (sys.g_u k n) := rfl

/-- Unwrapped optimal WIT phase shift
`\arg(g_{d,k}) - \arg(g_{u,k,n}) + \arg(g_{r,k,n})` of the `n`-th RIS element during user `k`'s
WIT slot. -/
noncomputable def optimalRisPhaseRaw (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) (n : Fin N) : ℝ :=
  Complex.arg (witDirectScalar sys u k) - Complex.arg (sys.g_u k n) +
    Complex.arg (witRisRxVec sys u k n)

lemma optimalRisPhaseRaw_def (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) (n : Fin N) :
    optimalRisPhaseRaw sys u k n =
      Complex.arg (witDirectScalar sys u k) - Complex.arg (sys.g_u k n) +
        Complex.arg (witRisRxVec sys u k n) := rfl

/-- Principal `[0, 2π)`-wrapped optimal WIT phase shift of the `n`-th RIS element during user
`k`'s WIT slot. -/
noncomputable def optimalRisPhase (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) (n : Fin N) : ℝ :=
  Int.fract (optimalRisPhaseRaw sys u k n / (2 * Real.pi)) * (2 * Real.pi)

lemma optimalRisPhase_def (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) (n : Fin N) :
    optimalRisPhase sys u k n =
      Int.fract (optimalRisPhaseRaw sys u k n / (2 * Real.pi)) * (2 * Real.pi) := rfl

/-- Amplitude-only uplink SNR `\bar{γ}_k` achieved when all RIS-reflected paths co-phase with the
direct link (`\eqref{pro_P32}`). -/
noncomputable def ampOnlySnr (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) : ℝ :=
  (u.p k * (∑ n : Fin N, ‖witRisRxVec sys u k n‖ * ‖sys.g_u k n‖ * u.a_wit k n +
      ‖witDirectScalar sys u k‖) ^ 2) /
    ((∑ n : Fin N, ‖witRisRxVec sys u k n‖ ^ 2 * u.a_wit k n ^ 2) * sys.σ_v_sq +
      vecNormSq (u.w_rx k) * sys.σ_r_sq)

lemma ampOnlySnr_def (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) :
    ampOnlySnr sys u k =
      (u.p k * (∑ n : Fin N, ‖witRisRxVec sys u k n‖ * ‖sys.g_u k n‖ * u.a_wit k n +
          ‖witDirectScalar sys u k‖) ^ 2) /
        ((∑ n : Fin N, ‖witRisRxVec sys u k n‖ ^ 2 * u.a_wit k n ^ 2) * sys.σ_v_sq +
          vecNormSq (u.w_rx k) * sys.σ_r_sq) := rfl

/-- First-order Taylor concave majorant
`\mathcal{G}(γ, n; γ_t, n_t) = \sqrt{γ_t n_t} + \frac{1}{2}\sqrt{n_t / γ_t}(γ - γ_t) +
\frac{1}{2}\sqrt{γ_t / n_t}(n - n_t)` of `\sqrt{n γ}` around `(γ_t, n_t)` (`\eqref{SCA}`). -/
noncomputable def scaMajorant (γ_t n_t γ n : ℝ) : ℝ :=
  Real.sqrt (γ_t * n_t) + (1 / 2) * Real.sqrt (n_t / γ_t) * (γ - γ_t) +
    (1 / 2) * Real.sqrt (γ_t / n_t) * (n - n_t)

lemma scaMajorant_def (γ_t n_t γ n : ℝ) :
    scaMajorant γ_t n_t γ n =
      Real.sqrt (γ_t * n_t) + (1 / 2) * Real.sqrt (n_t / γ_t) * (γ - γ_t) +
        (1 / 2) * Real.sqrt (γ_t / n_t) * (n - n_t) := rfl

/-- Effective noise power `\bar{φ}_k^H Q_r \bar{φ}_k σ_v^2 + \|w_k\|^2 σ_r^2` at WIT amplitude
vector `a : Fin N → ℝ` (`\eqref{noise}`). -/
noncomputable def witAmpNoise (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) (a : Fin N → ℝ) : ℝ :=
  (∑ n : Fin N, ‖witRisRxVec sys u k n‖ ^ 2 * a n ^ 2) * sys.σ_v_sq +
    vecNormSq (u.w_rx k) * sys.σ_r_sq

lemma witAmpNoise_def (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) (a : Fin N → ℝ) :
    witAmpNoise sys u k a =
      (∑ n : Fin N, ‖witRisRxVec sys u k n‖ ^ 2 * a n ^ 2) * sys.σ_v_sq +
        vecNormSq (u.w_rx k) * sys.σ_r_sq := rfl

/-- Co-phased signal amplitude `\bar{b}_k^H \bar{φ}_k + |g_{d,k}|` at WIT amplitude vector
`a : Fin N → ℝ` (`\eqref{SCA1}`). -/
noncomputable def witAmpSignalAmp (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) (a : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, ‖witRisRxVec sys u k n‖ * ‖sys.g_u k n‖ * a n + ‖witDirectScalar sys u k‖

lemma witAmpSignalAmp_def (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) (a : Fin N → ℝ) :
    witAmpSignalAmp sys u k a =
      ∑ n : Fin N, ‖witRisRxVec sys u k n‖ * ‖sys.g_u k n‖ * a n +
        ‖witDirectScalar sys u k‖ := rfl

/-- Active-RIS amplification power `\bar{φ}_k^H F_k \bar{φ}_k` consumed during user `k`'s WIT
slot at amplitude vector `a : Fin N → ℝ` (`\eqref{Pr_WIT4}`). -/
noncomputable def witAmpPowerAt (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) (a : Fin N → ℝ) : ℝ :=
  u.p k * (∑ n : Fin N, ‖sys.g_u k n‖ ^ 2 * a n ^ 2) + sys.σ_v_sq * (∑ n : Fin N, a n ^ 2)

lemma witAmpPowerAt_def (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) (a : Fin N → ℝ) :
    witAmpPowerAt sys u k a =
      u.p k * (∑ n : Fin N, ‖sys.g_u k n‖ ^ 2 * a n ^ 2) + sys.σ_v_sq * (∑ n : Fin N, a n ^ 2) :=
  rfl

/-- Feasibility predicate for WIT RIS reflection amplitudes `a : Fin N → ℝ` in **(P4-1)**
(`\eqref{Pr_WIT4}` and `\eqref{RE_WIT2}`). -/
def IsFeasibleWitAmp (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) (a : Fin N → ℝ) : Prop :=
  (∀ n, 0 ≤ a n ∧ a n ≤ sys.a_max n) ∧ witAmpPowerAt sys u k a ≤ sys.P_r

lemma isFeasibleWitAmp_iff (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) (a : Fin N → ℝ) :
    IsFeasibleWitAmp sys u k a ↔
      (∀ n, 0 ≤ a n ∧ a n ≤ sys.a_max n) ∧ witAmpPowerAt sys u k a ≤ sys.P_r := Iff.rfl

/-- Feasibility predicate for the epigraph reformulation **(P4-2)** (`\eqref{pro_P33}`–
`\eqref{noise}`). -/
def IsFeasibleP4Epigraph (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) (γ n_val : ℝ) (a : Fin N → ℝ) : Prop :=
  0 ≤ γ ∧ 0 ≤ n_val ∧ IsFeasibleWitAmp sys u k a ∧
    Real.sqrt (n_val * γ) ≤ Real.sqrt (u.p k) * witAmpSignalAmp sys u k a ∧
    witAmpNoise sys u k a ≤ n_val

lemma isFeasibleP4Epigraph_iff (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) (γ n_val : ℝ) (a : Fin N → ℝ) :
    IsFeasibleP4Epigraph sys u k γ n_val a ↔
      0 ≤ γ ∧ 0 ≤ n_val ∧ IsFeasibleWitAmp sys u k a ∧
        Real.sqrt (n_val * γ) ≤ Real.sqrt (u.p k) * witAmpSignalAmp sys u k a ∧
        witAmpNoise sys u k a ≤ n_val := Iff.rfl

/-- Feasibility predicate for the convex SCA subproblem **(P4-3)** around `(γ_t, n_t)`
(`\eqref{pro_P3SCA}`). -/
def IsFeasibleP4Sca (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) (γ_t n_t γ n_val : ℝ) (a : Fin N → ℝ) : Prop :=
  0 ≤ γ ∧ 0 ≤ n_val ∧ IsFeasibleWitAmp sys u k a ∧
    scaMajorant γ_t n_t γ n_val ≤ Real.sqrt (u.p k) * witAmpSignalAmp sys u k a ∧
    witAmpNoise sys u k a ≤ n_val

lemma isFeasibleP4Sca_iff (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) (γ_t n_t γ n_val : ℝ) (a : Fin N → ℝ) :
    IsFeasibleP4Sca sys u k γ_t n_t γ n_val a ↔
      0 ≤ γ ∧ 0 ≤ n_val ∧ IsFeasibleWitAmp sys u k a ∧
        scaMajorant γ_t n_t γ n_val ≤ Real.sqrt (u.p k) * witAmpSignalAmp sys u k a ∧
        witAmpNoise sys u k a ≤ n_val := Iff.rfl

/-- Closed-form channel- and budget-dependent upper bound on the energy harvested by user `k`
across the entire feasible set of **(P1)**. -/
noncomputable def harvestedEnergyBound (sys : WpcnChannelModel M N L K) (k : Fin K) : ℝ :=
  sys.β * ((∑ m : Fin M, (‖sys.h_d k m‖ +
      ∑ n : Fin N, sys.a_max n * ‖sys.h_u k n‖ * ‖sys.H_r n m‖) ^ 2) * sys.P_0) +
    sys.β * (∑ n : Fin N, ‖sys.h_u k n‖ ^ 2 * sys.a_max n ^ 2) * sys.σ_v_sq

lemma harvestedEnergyBound_def (sys : WpcnChannelModel M N L K) (k : Fin K) :
    harvestedEnergyBound sys k =
      sys.β * ((∑ m : Fin M, (‖sys.h_d k m‖ +
          ∑ n : Fin N, sys.a_max n * ‖sys.h_u k n‖ * ‖sys.H_r n m‖) ^ 2) * sys.P_0) +
        sys.β * (∑ n : Fin N, ‖sys.h_u k n‖ ^ 2 * sys.a_max n ^ 2) * sys.σ_v_sq := rfl

/-- Closed-form channel- and budget-dependent upper bound on the network sum-rate across the
entire feasible set of **(P1)**. -/
noncomputable def sumRateUpperBound (sys : WpcnChannelModel M N L K) : ℝ :=
  ∑ k : Fin K,
    (harvestedEnergyBound sys k *
        ∑ l : Fin L, (‖sys.g_d k l‖ +
          ∑ n : Fin N, ‖sys.G_r l n‖ * sys.a_max n * ‖sys.g_u k n‖) ^ 2) /
      sys.σ_r_sq

lemma sumRateUpperBound_def (sys : WpcnChannelModel M N L K) :
    sumRateUpperBound sys =
      ∑ k : Fin K,
        (harvestedEnergyBound sys k *
            ∑ l : Fin L, (‖sys.g_d k l‖ +
              ∑ n : Fin N, ‖sys.G_r l n‖ * sys.a_max n * ‖sys.g_u k n‖) ^ 2) /
          sys.σ_r_sq := rfl

end Definitions

end Papers.arxiv_2301_01915

public section

namespace Papers.arxiv_2301_01915

open scoped ComplexConjugate Matrix

section DecompositionAndPhase

variable {M N L K : ℕ}

private lemma vecNormSq_eq {n : ℕ} (x : Fin n → ℂ) :
    vecNormSq x = ∑ i : Fin n, ‖x i‖ ^ 2 := rfl

private lemma frobNormSq_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    frobNormSq A = ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2 := rfl

private lemma vecNormSq_pos_of_ne_zero {n : ℕ} {x : Fin n → ℂ} (hx : x ≠ 0) :
    0 < vecNormSq x := by
  by_contra hle; push Not at hle
  have heq : vecNormSq x = 0 := le_antisymm hle (vecNormSq_nonneg x)
  apply hx; ext i
  have hterm : ‖x i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (‖x j‖))).mp heq i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hterm)

private lemma norm_dotProduct_sq_le {n : ℕ} (x y : Fin n → ℂ) :
    ‖star x ⬝ᵥ y‖ ^ 2 ≤ vecNormSq x * vecNormSq y := by
  have h1 : ‖star x ⬝ᵥ y‖ ≤ ∑ i : Fin n, ‖x i‖ * ‖y i‖ := by
    rw [dotProduct]; refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_); simp
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖x i‖) (fun i ↦ ‖y i‖))

private lemma frobNormSq_diagonal {n : ℕ} (d : Fin n → ℂ) :
    frobNormSq (Matrix.diagonal d) = ∑ i : Fin n, ‖d i‖ ^ 2 := by
  rw [frobNormSq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Matrix.diagonal_apply_ne d hji.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma mulVec_diagonal {n : ℕ} (d x : Fin n → ℂ) (i : Fin n) :
    (Matrix.diagonal d).mulVec x i = d i * x i := by
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

private lemma vecMul_mul_diagonal {l n : ℕ} (w : Fin l → ℂ) (G : Matrix (Fin l) (Fin n) ℂ)
    (d : Fin n → ℂ) (j : Fin n) :
    (w ᵥ* (G * Matrix.diagonal d)) j = (w ᵥ* G) j * d j := by
  simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← mul_assoc, ← Finset.sum_mul]

/-- Entrywise identity `(star g_{r,k})_n = (w_k^H G_r)_n` linking `witRisRxVec` to `vecMul`. -/
lemma star_witRisRxVec_apply (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) (n : Fin N) :
    star (witRisRxVec sys u k) n = (star (u.w_rx k) ᵥ* sys.G_r) n := by
  simp [witRisRxVec_def, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
    mul_comm]

/-- Decomposition of the receive-combined equivalent uplink channel into cascaded RIS and direct
components: `w_k^H g_k = b_k^H φ_k + g_{d,k}` (`\eqref{gamma}`). -/
theorem witNumerator_eq (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) :
    star (u.w_rx k) ⬝ᵥ equivUplink sys u k =
      star (witCascadeVec sys u k) ⬝ᵥ phiWIT u k + witDirectScalar sys u k := by
  rw [equivUplink_def, dotProduct_add, add_comm, witDirectScalar_def]; congr 1
  rw [risMatWIT_def, dotProduct, dotProduct]
  have hterm : ∀ l : Fin L,
      star (u.w_rx k) l * ((sys.G_r * Matrix.diagonal (phiWIT u k)).mulVec (sys.g_u k) l) =
        ∑ n : Fin N, (star (u.w_rx k) l * sys.G_r l n) * sys.g_u k n * phiWIT u k n := by
    intro l
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hgr : ∑ l : Fin L, star (u.w_rx k) l * sys.G_r l n = star (witRisRxVec sys u k) n := by
    rw [star_witRisRxVec_apply]; rfl
  rw [hgr, witCascadeVec_def]; simp only [Pi.star_apply, star_mul', star_star]

/-- Phase invariance of the effective noise denominator of `γ_k` (`\eqref{gamma}`): the noise power
depends on `Φ_k` only through the reflection amplitudes `a_{k,n}^2`. -/
theorem witDenominator_phase_invariant (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) :
    vecNormSq (star (u.w_rx k) ᵥ* (sys.G_r * risMatWIT u k)) * sys.σ_v_sq +
      vecNormSq (u.w_rx k) * sys.σ_r_sq =
      (∑ n : Fin N, ‖witRisRxVec sys u k n‖ ^ 2 * u.a_wit k n ^ 2) * sys.σ_v_sq +
        vecNormSq (u.w_rx k) * sys.σ_r_sq := by
  congr 2; rw [vecNormSq_eq]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [risMatWIT_def, vecMul_mul_diagonal, ← star_witRisRxVec_apply, Pi.star_apply, norm_mul,
    norm_star, mul_pow, normSq_phiWIT]

/-- Phase invariance of the WIT active-RIS amplification power (`\eqref{Pr_WIT}`–`\eqref{Pr_WIT3}`):
`p_k \|Φ_k g_{u,k}\|^2 + σ_v^2 \|Φ_k I_N\|_F^2` is independent of `θ_wit`. -/
theorem witRisAmpPower_phase_invariant (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) :
    witRisAmpPower sys u k =
      u.p k * (∑ n : Fin N, ‖sys.g_u k n‖ ^ 2 * u.a_wit k n ^ 2) +
        sys.σ_v_sq * (∑ n : Fin N, u.a_wit k n ^ 2) := by
  rw [witRisAmpPower_def, risMatWIT_def, Matrix.mul_one, frobNormSq_diagonal]; congr 1
  · congr 1; rw [vecNormSq_eq]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mulVec_diagonal, norm_mul, mul_pow, normSq_phiWIT, mul_comm]
  · congr 1; exact Finset.sum_congr rfl fun n _ ↦ normSq_phiWIT u k n

/-- Simplified fractional expression for `snr sys u k` in terms of `witCascadeVec`,
`witDirectScalar`, `witRisRxVec`, and `witAmpNoise`. -/
lemma snr_eq_ratio (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) :
    snr sys u k =
      (u.p k * ‖star (witCascadeVec sys u k) ⬝ᵥ phiWIT u k + witDirectScalar sys u k‖ ^ 2) /
        witAmpNoise sys u k (u.a_wit k) := by
  rw [snr_def, witNumerator_eq, witDenominator_phase_invariant, witAmpNoise_def]

/-- Principal-branch optimal WIT phase shifts lie in `[0, 2π)`. -/
lemma optimalRisPhase_mem_Ico (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) (n : Fin N) :
    0 ≤ optimalRisPhase sys u k n ∧ optimalRisPhase sys u k n < 2 * Real.pi := by
  rw [optimalRisPhase_def]
  exact ⟨mul_nonneg (Int.fract_nonneg _) Real.two_pi_pos.le,
    (mul_lt_iff_lt_one_left Real.two_pi_pos).mpr (Int.fract_lt_one _)⟩

/-- Principal-branch optimal WIT phase shifts satisfy the box bounds `0 ≤ θ_{k,n} ≤ 2π`. -/
lemma optimalRisPhase_mem_Icc (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) (n : Fin N) :
    0 ≤ optimalRisPhase sys u k n ∧ optimalRisPhase sys u k n ≤ 2 * Real.pi :=
  ⟨(optimalRisPhase_mem_Ico sys u k n).1, (optimalRisPhase_mem_Ico sys u k n).2.le⟩

/-- Wrapping `optimalRisPhaseRaw` modulo `2π` preserves `e^{j θ_{k,n}}`. -/
lemma exp_optimalRisPhase_eq (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) (n : Fin N) :
    Complex.exp ((optimalRisPhase sys u k n : ℂ) * Complex.I) =
      Complex.exp ((optimalRisPhaseRaw sys u k n : ℂ) * Complex.I) := by
  let θ := optimalRisPhaseRaw sys u k n
  let z : ℤ := ⌊θ / (2 * Real.pi)⌋
  have hfract : optimalRisPhase sys u k n = θ - (z : ℝ) * (2 * Real.pi) := by
    rw [optimalRisPhase_def, Int.fract]
    change (θ / (2 * Real.pi) - (z : ℝ)) * (2 * Real.pi) = θ - (z : ℝ) * (2 * Real.pi)
    rw [sub_mul, div_mul_cancel₀ _ Real.two_pi_pos.ne']
  have hcast : (optimalRisPhase sys u k n : ℂ) * Complex.I =
      (θ : ℂ) * Complex.I + ((-z : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hfract]; push_cast; ring
  rw [hcast, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Nonnegativity of `ampOnlySnr` when `p_k ≥ 0`. -/
lemma ampOnlySnr_nonneg (sys : WpcnChannelModel M N L K)
    {u : WpcnControl M N L K} {k : Fin K} (hp : 0 ≤ u.p k) :
    0 ≤ ampOnlySnr sys u k := by
  rw [ampOnlySnr_def]; refine div_nonneg (mul_nonneg hp (sq_nonneg _)) ?_
  exact add_nonneg
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) sys.hσ_v)
    (mul_nonneg (vecNormSq_nonneg _) sys.hσ_r.le)

/-- For arbitrary WIT phase shifts `θ_wit` and nonnegative amplitudes `a_wit`, the uplink SNR is
bounded above by the co-phased amplitude-only SNR `\bar{γ}_k`. -/
theorem snr_le_ampOnlySnr (sys : WpcnChannelModel M N L K)
    {u : WpcnControl M N L K} {k : Fin K}
    (hp : 0 ≤ u.p k) (ha : ∀ n, 0 ≤ u.a_wit k n) :
    snr sys u k ≤ ampOnlySnr sys u k := by
  rw [snr_eq_ratio, ampOnlySnr_def, ← witAmpNoise_def]
  refine div_le_div_of_nonneg_right ?_ ?_
  · refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hp
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    rw [dotProduct]; refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [witCascadeVec_def, Pi.star_apply, star_mul', star_star, norm_mul, norm_mul, norm_star,
      phiWIT_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha n)]
    have hexp : ‖Complex.exp ((u.θ_wit k n : ℂ) * Complex.I)‖ = 1 := by simp [mul_comm]
    rw [hexp, mul_one]
  · rw [witAmpNoise_def]; exact add_nonneg
      (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) sys.hσ_v)
      (mul_nonneg (vecNormSq_nonneg _) sys.hσ_r.le)

/-- Replacing `u.θ_wit` with `optimalRisPhase sys u` aligns every RIS-reflected path with the
direct channel and achieves `snr = ampOnlySnr` (`\eqref{Prooptimal_ris_phase}`). -/
theorem snr_optimalRisPhase_eq_ampOnlySnr (sys : WpcnChannelModel M N L K)
    {u : WpcnControl M N L K} {k : Fin K} (ha : ∀ n, 0 ≤ u.a_wit k n) :
    snr sys { u with θ_wit := optimalRisPhase sys u } k = ampOnlySnr sys u k := by
  let u' : WpcnControl M N L K := { u with θ_wit := optimalRisPhase sys u }
  have hden : witAmpNoise sys u' k (u'.a_wit k) = witAmpNoise sys u k (u.a_wit k) := rfl
  rw [snr_eq_ratio, hden, ampOnlySnr_def, ← witAmpNoise_def]; congr 2
  set θ_d : ℝ := Complex.arg (witDirectScalar sys u k)
  have hd_polar : witDirectScalar sys u' k =
      (‖witDirectScalar sys u k‖ : ℂ) * Complex.exp ((θ_d : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I (witDirectScalar sys u k)).symm
  have hterm : ∀ n : Fin N,
      star (witCascadeVec sys u' k) n * phiWIT u' k n =
        ((‖witRisRxVec sys u k n‖ * ‖sys.g_u k n‖ * u.a_wit k n : ℝ) : ℂ) *
          Complex.exp ((θ_d : ℂ) * Complex.I) := by
    intro n
    have hr : star (witRisRxVec sys u k n) =
        (‖witRisRxVec sys u k n‖ : ℂ) *
          Complex.exp (-(Complex.arg (witRisRxVec sys u k n) : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (witRisRxVec sys u k n)]
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]; simp
    have hu_g : sys.g_u k n =
        (‖sys.g_u k n‖ : ℂ) * Complex.exp ((Complex.arg (sys.g_u k n) : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I _).symm
    have hphi : phiWIT u' k n =
        (u.a_wit k n : ℂ) * Complex.exp ((optimalRisPhaseRaw sys u k n : ℂ) * Complex.I) := by
      rw [phiWIT_def]; exact congrArg _ (exp_optimalRisPhase_eq sys u k n)
    have hGr : witRisRxVec sys u' k n = witRisRxVec sys u k n := rfl
    conv_lhs => rw [witCascadeVec_def, Pi.star_apply, star_mul', star_star, hGr, hr, hu_g, hphi]
    have hexp_sum :
        Complex.exp (-(Complex.arg (witRisRxVec sys u k n) : ℂ) * Complex.I) *
          Complex.exp ((Complex.arg (sys.g_u k n) : ℂ) * Complex.I) *
          Complex.exp ((optimalRisPhaseRaw sys u k n : ℂ) * Complex.I) =
          Complex.exp ((θ_d : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
      rw [optimalRisPhaseRaw_def]; dsimp only [θ_d]; push_cast; ring
    calc
      (‖witRisRxVec sys u k n‖ : ℂ) *
          Complex.exp (-(Complex.arg (witRisRxVec sys u k n) : ℂ) * Complex.I) *
          ((‖sys.g_u k n‖ : ℂ) * Complex.exp ((Complex.arg (sys.g_u k n) : ℂ) * Complex.I)) *
          ((u.a_wit k n : ℂ) * Complex.exp ((optimalRisPhaseRaw sys u k n : ℂ) * Complex.I))
          = ((‖witRisRxVec sys u k n‖ : ℂ) * (‖sys.g_u k n‖ : ℂ) * (u.a_wit k n : ℂ)) *
              (Complex.exp (-(Complex.arg (witRisRxVec sys u k n) : ℂ) * Complex.I) *
                Complex.exp ((Complex.arg (sys.g_u k n) : ℂ) * Complex.I) *
                Complex.exp ((optimalRisPhaseRaw sys u k n : ℂ) * Complex.I)) := by ring
      _ = ((‖witRisRxVec sys u k n‖ * ‖sys.g_u k n‖ * u.a_wit k n : ℝ) : ℂ) *
            Complex.exp ((θ_d : ℂ) * Complex.I) := by rw [hexp_sum]; push_cast; ring
  have hsum_eq :
      star (witCascadeVec sys u' k) ⬝ᵥ phiWIT u' k =
        ∑ n : Fin N, ((‖witRisRxVec sys u k n‖ * ‖sys.g_u k n‖ * u.a_wit k n : ℝ) : ℂ) *
          Complex.exp ((θ_d : ℂ) * Complex.I) := by
    rw [dotProduct]; exact Finset.sum_congr rfl fun n _ ↦ hterm n
  congr 1; change ‖star (witCascadeVec sys u' k) ⬝ᵥ phiWIT u' k + witDirectScalar sys u' k‖ = _
  rw [hsum_eq, ← Finset.sum_mul, hd_polar, ← add_mul, norm_mul]
  have hexp_norm : ‖Complex.exp ((θ_d : ℂ) * Complex.I)‖ = 1 := by simp [mul_comm]
  have hsum_nonneg :
      0 ≤ ∑ n : Fin N, ‖witRisRxVec sys u k n‖ * ‖sys.g_u k n‖ * u.a_wit k n +
        ‖witDirectScalar sys u k‖ :=
    add_nonneg (Finset.sum_nonneg fun n _ ↦
      mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (ha n)) (norm_nonneg _)
  have hsum_cast :
      (∑ n : Fin N, ((‖witRisRxVec sys u k n‖ * ‖sys.g_u k n‖ * u.a_wit k n : ℝ) : ℂ)) +
          (‖witDirectScalar sys u k‖ : ℂ) =
        ((∑ n : Fin N, ‖witRisRxVec sys u k n‖ * ‖sys.g_u k n‖ * u.a_wit k n +
          ‖witDirectScalar sys u k‖ : ℝ) : ℂ) := by push_cast; rfl
  rw [hsum_cast, Complex.norm_real, Real.norm_of_nonneg hsum_nonneg, hexp_norm, mul_one]

/-- Replacing `u.θ_wit` with `optimalRisPhase sys u` preserves feasibility in **(P1)**. -/
theorem isFeasibleP1_with_optimalRisPhase (sys : WpcnChannelModel M N L K)
    {u : WpcnControl M N L K} (hu : IsFeasibleP1 sys u) :
    IsFeasibleP1 sys { u with θ_wit := optimalRisPhase sys u } := by
  rcases hu with ⟨hτ0, hτ, hτ_sum, hw0, ha0, hPr_wet, hp, ha_wit, hPr_wit⟩
  refine ⟨hτ0, hτ, hτ_sum, hw0, ha0, hPr_wet, hp, ?_, ?_⟩
  · intro k n
    exact ⟨(ha_wit k n).1, (ha_wit k n).2.1, (optimalRisPhase_mem_Icc sys u k n).1,
      (optimalRisPhase_mem_Icc sys u k n).2⟩
  · intro k
    have hpow : witRisAmpPower sys { u with θ_wit := optimalRisPhase sys u } k =
        witRisAmpPower sys u k := by
      rw [witRisAmpPower_phase_invariant, witRisAmpPower_phase_invariant]
    rw [hpow]; exact hPr_wit k

/-- Optimal WIT phase alignment does not decrease the network sum-rate of any feasible control in
**(P1)**. -/
theorem sumRate_le_with_optimalRisPhase (sys : WpcnChannelModel M N L K)
    {u : WpcnControl M N L K} (hu : IsFeasibleP1 sys u) :
    sumRate sys u ≤ sumRate sys { u with θ_wit := optimalRisPhase sys u } := by
  rcases hu with ⟨_, hτ, _, _, _, _, hp, ha_wit, _⟩
  rw [sumRate_def, sumRate_def]; refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [userRate_def, userRate_def]; refine mul_le_mul_of_nonneg_left ?_ (hτ k)
  refine Real.log_le_log (by linarith [snr_nonneg sys (hp k).1]) ?_
  have hle := snr_le_ampOnlySnr sys (hp k).1 (fun n ↦ (ha_wit k n).1)
  have heq := snr_optimalRisPhase_eq_ampOnlySnr sys (u := u) (k := k) (fun n ↦ (ha_wit k n).1)
  linarith

end DecompositionAndPhase

section ScaMajorization

variable {M N L K : ℕ}

private lemma witAmpSignalAmp_nonneg (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) {a : Fin N → ℝ} (ha : ∀ n, 0 ≤ a n) :
    0 ≤ witAmpSignalAmp sys u k a := by
  rw [witAmpSignalAmp_def]
  exact add_nonneg (Finset.sum_nonneg fun n _ ↦
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (ha n)) (norm_nonneg _)

/-- Evaluation of the first-order Taylor majorant `scaMajorant` at its expansion point `(γ_t, n_t)`
equals `\sqrt{n_t γ_t}`. -/
lemma scaMajorant_self (γ_t n_t : ℝ) :
    scaMajorant γ_t n_t γ_t n_t = Real.sqrt (n_t * γ_t) := by
  rw [scaMajorant_def, sub_self, sub_self, mul_zero, mul_zero, add_zero, add_zero, mul_comm]

/-- Concavity majorization inequality `\sqrt{n γ} ≤ \mathcal{G}(γ, n; γ_t, n_t)` (`\eqref{SCA}`)
for `γ_t > 0`, `n_t > 0`, `γ ≥ 0`, and `n ≥ 0`. -/
theorem sqrt_mul_le_scaMajorant {γ_t n_t γ n : ℝ}
    (hγt : 0 < γ_t) (hnt : 0 < n_t) (hγ : 0 ≤ γ) (hn : 0 ≤ n) :
    Real.sqrt (n * γ) ≤ scaMajorant γ_t n_t γ n := by
  have hr1 : 0 ≤ n_t / γ_t := div_nonneg hnt.le hγt.le
  have hr2 : 0 ≤ γ_t / n_t := div_nonneg hγt.le hnt.le
  have hprod_ratios : Real.sqrt (n_t / γ_t) * Real.sqrt (γ_t / n_t) = 1 := by
    rw [← Real.sqrt_mul hr1, div_mul_div_cancel₀ hγt.ne', div_self hnt.ne', Real.sqrt_one]
  have hsq_nonneg :
      0 ≤ (Real.sqrt (Real.sqrt (n_t / γ_t) * γ) - Real.sqrt (Real.sqrt (γ_t / n_t) * n)) ^ 2 :=
    sq_nonneg _
  have hcross :
      Real.sqrt (Real.sqrt (n_t / γ_t) * γ) * Real.sqrt (Real.sqrt (γ_t / n_t) * n) =
        Real.sqrt (n * γ) := by
    rw [← Real.sqrt_mul (mul_nonneg (Real.sqrt_nonneg _) hγ)]; congr 1
    calc
      Real.sqrt (n_t / γ_t) * γ * (Real.sqrt (γ_t / n_t) * n)
          = (Real.sqrt (n_t / γ_t) * Real.sqrt (γ_t / n_t)) * (n * γ) := by ring
      _ = n * γ := by rw [hprod_ratios, one_mul]
  have hsq_expand :
      (Real.sqrt (Real.sqrt (n_t / γ_t) * γ) - Real.sqrt (Real.sqrt (γ_t / n_t) * n)) ^ 2 =
        Real.sqrt (n_t / γ_t) * γ + Real.sqrt (γ_t / n_t) * n - 2 * Real.sqrt (n * γ) := by
    rw [sub_sq, Real.sq_sqrt (mul_nonneg (Real.sqrt_nonneg _) hγ),
      Real.sq_sqrt (mul_nonneg (Real.sqrt_nonneg _) hn), mul_assoc (2 : ℝ), hcross]; ring
  have hbase1 : Real.sqrt (n_t / γ_t) * γ_t = Real.sqrt (γ_t * n_t) := by
    have hsq1 : (Real.sqrt (n_t / γ_t) * γ_t) ^ 2 = (Real.sqrt (γ_t * n_t)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hr1, Real.sq_sqrt (mul_nonneg hγt.le hnt.le),
        div_mul_eq_mul_div, sq, ← mul_assoc, mul_div_cancel_right₀ _ hγt.ne', mul_comm]
    have hpos1 : 0 ≤ Real.sqrt (n_t / γ_t) * γ_t := mul_nonneg (Real.sqrt_nonneg _) hγt.le
    nlinarith [Real.sqrt_nonneg (γ_t * n_t)]
  have hbase2 : Real.sqrt (γ_t / n_t) * n_t = Real.sqrt (γ_t * n_t) := by
    have hsq2 : (Real.sqrt (γ_t / n_t) * n_t) ^ 2 = (Real.sqrt (γ_t * n_t)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hr2, Real.sq_sqrt (mul_nonneg hγt.le hnt.le),
        div_mul_eq_mul_div, sq, ← mul_assoc, mul_div_cancel_right₀ _ hnt.ne']
    have hpos2 : 0 ≤ Real.sqrt (γ_t / n_t) * n_t := mul_nonneg (Real.sqrt_nonneg _) hnt.le
    nlinarith [Real.sqrt_nonneg (γ_t * n_t)]
  rw [scaMajorant_def]; linarith

/-- Strict positivity of `witAmpNoise` whenever the RS receive beamformer `u.w_rx k` is nonzero. -/
lemma witAmpNoise_pos (sys : WpcnChannelModel M N L K)
    (u : WpcnControl M N L K) (k : Fin K) (hw : u.w_rx k ≠ 0) (a : Fin N → ℝ) :
    0 < witAmpNoise sys u k a := by
  rw [witAmpNoise_def]
  have hfirst : 0 ≤ (∑ n : Fin N, ‖witRisRxVec sys u k n‖ ^ 2 * a n ^ 2) * sys.σ_v_sq :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) sys.hσ_v
  linarith [mul_pos (vecNormSq_pos_of_ne_zero hw) sys.hσ_r]

/-- Equivalence between the fractional WIT amplitude problem **(P4-1)** and its epigraph
reformulation **(P4-2)** (`\eqref{pro_P32}` ↔ `\eqref{pro_P33}`). -/
theorem p4_1_iff_p4_2 (sys : WpcnChannelModel M N L K)
    {u : WpcnControl M N L K} {k : Fin K} (hp : 0 ≤ u.p k) (hw : u.w_rx k ≠ 0)
    (γ : ℝ) (a : Fin N → ℝ) :
    (∃ γ' n_val, IsFeasibleP4Epigraph sys u k γ' n_val a ∧ γ ≤ γ') ↔
      IsFeasibleWitAmp sys u k a ∧ γ ≤ ampOnlySnr sys { u with a_wit := fun _ ↦ a } k := by
  constructor
  · rintro ⟨γ', n_val, ⟨hγ'_nonneg, hn_nonneg, ha_feas, hsca, hnoise⟩, hγ_le⟩
    refine ⟨ha_feas, hγ_le.trans ?_⟩
    have hn_pos : 0 < witAmpNoise sys u k a := witAmpNoise_pos sys u k hw a
    rw [ampOnlySnr_def, ← witAmpNoise_def, ← witAmpSignalAmp_def]
    change γ' ≤ (u.p k * (witAmpSignalAmp sys u k a) ^ 2) / witAmpNoise sys u k a
    rw [le_div_iff₀ hn_pos]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsca 2
    rw [Real.sq_sqrt (mul_nonneg hn_nonneg hγ'_nonneg), mul_pow, Real.sq_sqrt hp] at hsq
    calc
      γ' * witAmpNoise sys u k a ≤ n_val * γ' := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hnoise hγ'_nonneg
      _ ≤ u.p k * witAmpSignalAmp sys u k a ^ 2 := hsq
  · rintro ⟨ha_feas, hγ_le⟩
    let γ' := ampOnlySnr sys { u with a_wit := fun _ ↦ a } k
    let n_val := witAmpNoise sys u k a
    have hn_pos : 0 < n_val := witAmpNoise_pos sys u k hw a
    refine ⟨γ', n_val, ⟨ampOnlySnr_nonneg sys hp, hn_pos.le, ha_feas, ?_, le_rfl⟩, hγ_le⟩
    have hprod : n_val * γ' = u.p k * (witAmpSignalAmp sys u k a) ^ 2 := by
      dsimp only [γ', n_val]; rw [ampOnlySnr_def, ← witAmpNoise_def, ← witAmpSignalAmp_def]
      exact mul_div_cancel₀ _ hn_pos.ne'
    rw [hprod, Real.sqrt_mul hp,
      Real.sqrt_sq (witAmpSignalAmp_nonneg sys u k fun n ↦ (ha_feas.1 n).1)]

/-- Every feasible point `(γ, n_val, a)` of the SCA subproblem **(P4-3)** is feasible for
**(P4-2)** and satisfies `γ ≤ ampOnlySnr` at amplitudes `a`. -/
theorem scaFeasible_implies_ampOnlySnr_ge (sys : WpcnChannelModel M N L K)
    {u : WpcnControl M N L K} {k : Fin K} (hp : 0 ≤ u.p k) (hw : u.w_rx k ≠ 0)
    {γ_t n_t γ n_val : ℝ} {a : Fin N → ℝ}
    (hγt : 0 < γ_t) (hnt : 0 < n_t) (hfeas : IsFeasibleP4Sca sys u k γ_t n_t γ n_val a) :
    IsFeasibleP4Epigraph sys u k γ n_val a ∧
      γ ≤ ampOnlySnr sys { u with a_wit := fun _ ↦ a } k := by
  rcases hfeas with ⟨hγ, hn, ha, hmaj, hnoise⟩
  have hepi : IsFeasibleP4Epigraph sys u k γ n_val a :=
    ⟨hγ, hn, ha, (sqrt_mul_le_scaMajorant hγt hnt hγ hn).trans hmaj, hnoise⟩
  exact ⟨hepi, ((p4_1_iff_p4_2 sys hp hw γ a).mp ⟨γ, n_val, hepi, le_rfl⟩).2⟩

/-- The previous SCA iterate `(γ_t, n_t, a_t)` is automatically feasible for the next SCA
subproblem **(P4-3)** (`\eqref{init_gamma}`–`\eqref{init_n}`). -/
theorem prevIterate_isFeasibleP4Sca (sys : WpcnChannelModel M N L K)
    {u : WpcnControl M N L K} {k : Fin K} (hp : 0 ≤ u.p k) (hw : u.w_rx k ≠ 0)
    {a_t : Fin N → ℝ} (ha : IsFeasibleWitAmp sys u k a_t) :
    IsFeasibleP4Sca sys u k
      (ampOnlySnr sys { u with a_wit := fun _ ↦ a_t } k)
      (witAmpNoise sys u k a_t)
      (ampOnlySnr sys { u with a_wit := fun _ ↦ a_t } k)
      (witAmpNoise sys u k a_t)
      a_t := by
  let γ_t := ampOnlySnr sys { u with a_wit := fun _ ↦ a_t } k
  let n_t := witAmpNoise sys u k a_t
  have hn_pos : 0 < n_t := witAmpNoise_pos sys u k hw a_t
  refine ⟨ampOnlySnr_nonneg sys hp, hn_pos.le, ha, ?_, le_rfl⟩
  rw [scaMajorant_self]
  have hprod : n_t * γ_t = u.p k * (witAmpSignalAmp sys u k a_t) ^ 2 := by
    dsimp only [γ_t, n_t]; rw [ampOnlySnr_def, ← witAmpNoise_def, ← witAmpSignalAmp_def]
    exact mul_div_cancel₀ _ hn_pos.ne'
  rw [hprod, Real.sqrt_mul hp, Real.sqrt_sq (witAmpSignalAmp_nonneg sys u k fun n ↦ (ha.1 n).1)]

end ScaMajorization

section AoConvergence

variable {M N L K : ℕ}

/-- Nonnegativity of the closed-form harvested energy upper bound. -/
lemma harvestedEnergyBound_nonneg (sys : WpcnChannelModel M N L K) (k : Fin K) :
    0 ≤ harvestedEnergyBound sys k := by
  rw [harvestedEnergyBound_def]
  exact add_nonneg
    (mul_nonneg sys.hβ_pos.le (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) sys.hP_0.le))
    (mul_nonneg (mul_nonneg sys.hβ_pos.le
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))) sys.hσ_v)

/-- Uniform upper bound on the harvested DC energy `E_k` of every user over the feasible set of
**(P1)**. -/
theorem harvestedEnergy_le_bound (sys : WpcnChannelModel M N L K)
    {u : WpcnControl M N L K} (hu : IsFeasibleP1 sys u) (k : Fin K) :
    harvestedEnergy sys u k ≤ harvestedEnergyBound sys k := by
  rcases hu with ⟨_, hτ_nonneg, hτ_sum, hw0, ha0, _, _, _, _⟩
  have hτ0_le_one : u.τ_0 ≤ 1 := by
    linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hτ_nonneg i]
  have hphi_norm : ∀ n : Fin N, ‖phiWET u n‖ ≤ sys.a_max n := by
    intro n
    rw [phiWET_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha0 n).1]
    have hexp : ‖Complex.exp ((u.θ_0 n : ℂ) * Complex.I)‖ = 1 := by simp [mul_comm]
    rw [hexp, mul_one]; exact (ha0 n).2.1
  have hdown_sq :
      vecNormSq (equivDownlink sys u k) ≤
        ∑ m : Fin M, (‖sys.h_d k m‖ +
          ∑ n : Fin N, sys.a_max n * ‖sys.h_u k n‖ * ‖sys.H_r n m‖) ^ 2 := by
    rw [vecNormSq_eq]; refine Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [equivDownlink_apply]; refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    refine (norm_sum_le (Finset.univ : Finset (Fin N)) _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [norm_mul, norm_mul, norm_star, norm_star]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hphi_norm n) (norm_nonneg _)) (norm_nonneg _)
  have hcs :
      ‖star (equivDownlink sys u k) ⬝ᵥ u.w_0‖ ^ 2 ≤
        (∑ m : Fin M, (‖sys.h_d k m‖ +
          ∑ n : Fin N, sys.a_max n * ‖sys.h_u k n‖ * ‖sys.H_r n m‖) ^ 2) * sys.P_0 :=
    (norm_dotProduct_sq_le (equivDownlink sys u k) u.w_0).trans
      (mul_le_mul hdown_sq hw0 (vecNormSq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hnoise_sq :
      vecNormSq (fun n ↦ star (sys.h_u k n) * phiWET u n) ≤
        ∑ n : Fin N, ‖sys.h_u k n‖ ^ 2 * sys.a_max n ^ 2 := by
    rw [vecNormSq_eq]; refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [norm_mul, norm_star, mul_pow, normSq_phiWET]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha0 n).1 (ha0 n).2.1 2) (sq_nonneg _)
  rw [harvestedEnergy_def, harvestedEnergyBound_def]
  have hterm1 :
      sys.β * ‖star (equivDownlink sys u k) ⬝ᵥ u.w_0‖ ^ 2 * u.τ_0 ≤
        sys.β * ((∑ m : Fin M, (‖sys.h_d k m‖ +
          ∑ n : Fin N, sys.a_max n * ‖sys.h_u k n‖ * ‖sys.H_r n m‖) ^ 2) * sys.P_0) := by
    have h1 := mul_le_mul_of_nonneg_left hτ0_le_one
      (mul_nonneg sys.hβ_pos.le (sq_nonneg (‖star (equivDownlink sys u k) ⬝ᵥ u.w_0‖)))
    rw [mul_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hcs sys.hβ_pos.le)
  have hterm2 :
      sys.β * vecNormSq (fun n ↦ star (sys.h_u k n) * phiWET u n) * sys.σ_v_sq * u.τ_0 ≤
        sys.β * (∑ n : Fin N, ‖sys.h_u k n‖ ^ 2 * sys.a_max n ^ 2) * sys.σ_v_sq := by
    have h2 := mul_le_mul_of_nonneg_left hτ0_le_one
      (mul_nonneg (mul_nonneg sys.hβ_pos.le
        (vecNormSq_nonneg (fun n ↦ star (sys.h_u k n) * phiWET u n))) sys.hσ_v)
    rw [mul_one] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnoise_sq sys.hβ_pos.le) sys.hσ_v)
  exact add_le_add hterm1 hterm2

/-- Nonnegativity of `sumRateUpperBound`. -/
lemma sumRateUpperBound_nonneg (sys : WpcnChannelModel M N L K) :
    0 ≤ sumRateUpperBound sys := by
  rw [sumRateUpperBound_def]
  exact Finset.sum_nonneg fun k _ ↦ div_nonneg
    (mul_nonneg (harvestedEnergyBound_nonneg sys k) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    sys.hσ_r.le

/-- Uniform per-user rate bound across the feasible set of **(P1)**. -/
theorem userRate_le_bound (sys : WpcnChannelModel M N L K)
    {u : WpcnControl M N L K} (hu : IsFeasibleP1 sys u) (k : Fin K) :
    userRate sys u k ≤
      (harvestedEnergyBound sys k *
          ∑ l : Fin L, (‖sys.g_d k l‖ +
            ∑ n : Fin N, ‖sys.G_r l n‖ * sys.a_max n * ‖sys.g_u k n‖) ^ 2) /
        sys.σ_r_sq := by
  have he_bound := harvestedEnergy_le_bound sys hu k
  rcases hu with ⟨_, hτ, _, _, _, _, hp, ha_wit, _⟩
  set G_k : ℝ := ∑ l : Fin L, (‖sys.g_d k l‖ +
    ∑ n : Fin N, ‖sys.G_r l n‖ * sys.a_max n * ‖sys.g_u k n‖) ^ 2
  set C_k : ℝ := (harvestedEnergyBound sys k * G_k) / sys.σ_r_sq
  have hG_nonneg : 0 ≤ G_k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hC_nonneg : 0 ≤ C_k :=
    div_nonneg (mul_nonneg (harvestedEnergyBound_nonneg sys k) hG_nonneg) sys.hσ_r.le
  rw [userRate_def]
  rcases eq_or_lt_of_le (hτ k) with hτ_zero | hτ_pos
  · rw [← hτ_zero, zero_mul]; exact hC_nonneg
  · have hup_sq : vecNormSq (equivUplink sys u k) ≤ G_k := by
      rw [vecNormSq_eq]; refine Finset.sum_le_sum fun l _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [equivUplink_def, Pi.add_apply, risMatWIT_def]
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      refine (norm_sum_le (Finset.univ : Finset (Fin N)) _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, norm_mul]
      have hphi_le : ‖phiWIT u k n‖ ≤ sys.a_max n := by
        rw [phiWIT_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha_wit k n).1]
        have hexp : ‖Complex.exp ((u.θ_wit k n : ℂ) * Complex.I)‖ = 1 := by simp [mul_comm]
        rw [hexp, mul_one]; exact (ha_wit k n).2.1
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hphi_le (norm_nonneg _)) (norm_nonneg _)
    have hsnr_p : snr sys u k ≤ (u.p k * G_k) / sys.σ_r_sq := by
      rw [snr_def]; by_cases hw_zero : u.w_rx k = 0
      · have hnum0 : u.p k * ‖star (u.w_rx k) ⬝ᵥ equivUplink sys u k‖ ^ 2 = 0 := by simp [hw_zero]
        rw [hnum0, zero_div]; exact div_nonneg (mul_nonneg (hp k).1 hG_nonneg) sys.hσ_r.le
      · have hw_pos : 0 < vecNormSq (u.w_rx k) := vecNormSq_pos_of_ne_zero hw_zero
        have hden_pos : 0 < vecNormSq (u.w_rx k) * sys.σ_r_sq := mul_pos hw_pos sys.hσ_r
        have hden_le : vecNormSq (u.w_rx k) * sys.σ_r_sq ≤
            vecNormSq (star (u.w_rx k) ᵥ* (sys.G_r * risMatWIT u k)) * sys.σ_v_sq +
              vecNormSq (u.w_rx k) * sys.σ_r_sq :=
          le_add_of_nonneg_left (mul_nonneg (vecNormSq_nonneg _) sys.hσ_v)
        have hnum_le : u.p k * ‖star (u.w_rx k) ⬝ᵥ equivUplink sys u k‖ ^ 2 ≤
            (u.p k * G_k) * vecNormSq (u.w_rx k) := by
          have h1 := mul_le_mul_of_nonneg_left
            (norm_dotProduct_sq_le (u.w_rx k) (equivUplink sys u k)) (hp k).1
          have h2 := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hup_sq (vecNormSq_nonneg (u.w_rx k))) (hp k).1
          linarith
        calc
          (u.p k * ‖star (u.w_rx k) ⬝ᵥ equivUplink sys u k‖ ^ 2) /
              (vecNormSq (star (u.w_rx k) ᵥ* (sys.G_r * risMatWIT u k)) * sys.σ_v_sq +
                vecNormSq (u.w_rx k) * sys.σ_r_sq)
              ≤ (u.p k * ‖star (u.w_rx k) ⬝ᵥ equivUplink sys u k‖ ^ 2) /
                  (vecNormSq (u.w_rx k) * sys.σ_r_sq) :=
                div_le_div_of_nonneg_left (mul_nonneg (hp k).1 (sq_nonneg _)) hden_pos hden_le
          _ ≤ ((u.p k * G_k) * vecNormSq (u.w_rx k)) / (vecNormSq (u.w_rx k) * sys.σ_r_sq) :=
                div_le_div_of_nonneg_right hnum_le hden_pos.le
          _ = (u.p k * G_k) / sys.σ_r_sq := by
                rw [mul_comm (vecNormSq (u.w_rx k)) sys.σ_r_sq, mul_div_mul_right _ _ hw_pos.ne']
    have hp_le : u.p k ≤ harvestedEnergyBound sys k / u.τ k :=
      (le_div_iff₀ hτ_pos).mpr ((hp k).2.trans he_bound)
    have hsnr_le : snr sys u k ≤ C_k / u.τ k := by
      calc
        snr sys u k ≤ (u.p k * G_k) / sys.σ_r_sq := hsnr_p
        _ ≤ ((harvestedEnergyBound sys k / u.τ k) * G_k) / sys.σ_r_sq :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp_le hG_nonneg) sys.hσ_r.le
        _ = C_k / u.τ k := by dsimp only [C_k]; ring
    have hlog_le : Real.log (1 + snr sys u k) ≤ C_k / u.τ k := by
      have hpos1 : 0 < 1 + snr sys u k := by linarith [snr_nonneg sys (hp k).1]
      calc
        Real.log (1 + snr sys u k) ≤ Real.log (1 + C_k / u.τ k) :=
          Real.log_le_log hpos1 (by linarith)
        _ ≤ (1 + C_k / u.τ k) - 1 := Real.log_le_sub_one_of_pos (by linarith)
        _ = C_k / u.τ k := add_sub_cancel_left 1 _
    calc
      u.τ k * Real.log (1 + snr sys u k) ≤ u.τ k * (C_k / u.τ k) :=
        mul_le_mul_of_nonneg_left hlog_le hτ_pos.le
      _ = C_k := mul_div_cancel₀ _ hτ_pos.ne'

/-- Global upper bound `sumRate sys u ≤ sumRateUpperBound sys` for every feasible control `u` of
**(P1)**. -/
theorem sumRate_le_upperBound (sys : WpcnChannelModel M N L K)
    {u : WpcnControl M N L K} (hu : IsFeasibleP1 sys u) :
    sumRate sys u ≤ sumRateUpperBound sys := by
  rw [sumRate_def, sumRateUpperBound_def]
  exact Finset.sum_le_sum fun k _ ↦ userRate_le_bound sys hu k

/-- **Convergence of the Alternating Optimization (AO) objective**: any sequence
of feasible controls for **(P1)** with monotonically non-decreasing sum-rate converges to a finite
limit bounded between `0` and `sumRateUpperBound sys`. -/
theorem ao_objective_converges (sys : WpcnChannelModel M N L K)
    (uSeq : ℕ → WpcnControl M N L K)
    (hFeas : ∀ t : ℕ, IsFeasibleP1 sys (uSeq t))
    (hMono : Monotone (fun t : ℕ ↦ sumRate sys (uSeq t))) :
    ∃ R_lim : ℝ, Filter.Tendsto (fun t : ℕ ↦ sumRate sys (uSeq t)) Filter.atTop (nhds R_lim) := by
  have hBdd : BddAbove (Set.range (fun t : ℕ ↦ sumRate sys (uSeq t))) := by
    refine ⟨sumRateUpperBound sys, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact sumRate_le_upperBound sys (hFeas t)
  exact ⟨⨆ t : ℕ, sumRate sys (uSeq t), tendsto_atTop_ciSup hMono hBdd⟩

end AoConvergence

end Papers.arxiv_2301_01915
