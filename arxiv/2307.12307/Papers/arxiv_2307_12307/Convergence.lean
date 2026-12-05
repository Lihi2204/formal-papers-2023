module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojiang Li, Wen Chen, Zhendong Li, Qingqing
   Wu, Nan Cheng, Changle Li, Linglong Dai, "Robust Weighted Sum-Rate Maximization for
   Transmissive RIS Transmitter Enabled RSMA Networks", arXiv:2307.12307 (v1),
   https://arxiv.org/abs/2307.12307v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_12307/README.md.
-/

public import Papers.arxiv_2307_12307.SampleAverageProblem
public import Papers.arxiv_2307_12307.BCDAlgorithm

import Mathlib.Topology.Sequences

/-!
# Problem (P2)–(P4) Equivalence and Algorithm 1 Convergence Analysis

Formalization of the variational equivalence between Problems `(P2)`, `(P3)`, and `(P4)`, the
subproblem descent inequalities, and the outer-loop convergence theory of Algorithm 1 from
`arXiv:2307.12307v1` (Section III.B–III.C, Eqs. (19a)–(23)):

- **Equivalence of Problems `(P2)`, `(P3)`, and `(P4)` (Section III.B–III.C, Eqs. (19a)–(21d))**:
  exact feasibility equivalence `isP2Feasible_iff_isP3Feasible_mmse` and
  `isP2Feasible_iff_exists_isP3Feasible`, objective identity
  `p3Objective_at_mmse_eq_sub_saaWASR` relating `p3Objective` at the MMSE receivers/weights to
  `saaWASR`, and global optimality equivalence `isMaxOn_p2FeasibleSet_iff_p3` (which chains with
  `isP4Feasible_iff_isP3Feasible` and `p4Objective_eq_p3Objective`).
- **Inner BCD subproblem descent inequalities (Section III.C, Eqs. (22a)–(23))**: blockwise
  nonincrease across the power update `(P4.1)` (`bcd_eq22a_p_descent`), precoder update `(P4.2)`
  (`bcd_eq22b_F_descent`), common-rate update `(P4.3)` (`bcd_eq22c_c_descent`), and full cycle
  (`bcd_eq23_cycle_descent`).
- **Outer Algorithm 1 convergence and subsequence extraction (Section III.C, Algorithm 1)**:
  trajectory existence from any `(P2)`-feasible initialization
  (`exists_algorithm1Seq_of_p2_feasible`), `(P2)` feasibility preservation
  (`algorithm1_p2_feasible`), stepwise and sequence monotonicity of `saaWASR`
  (`algorithm1_wasr_step_mono`, `algorithm1_wasr_monotone`), upper boundedness by
  `p2OptimalValue` (`algorithm1_wasr_le_p2OptimalValue`, `algorithm1_wasr_iSup_le_p2OptimalValue`),
  monotone convergence of the `saaWASR` sequence (`algorithm1_wasr_tendsto`), finite-tolerance
  `|\mathrm{WASR}^{[n+1]} - \mathrm{WASR}^{[n]}| < \varepsilon` (`algorithm1_epsilon_termination`),
  explicit `O(1 / ε)` outer iteration complexity bounds (`algorithm1_outer_iteration_bound`,
  `algorithm1_outer_iteration_bound_p2OptimalValue`), compactness-based extraction of a convergent
  subsequence to a feasible limit attaining the supremum (`algorithm1_exists_convergent_subseq`),
  and a non-degenerate strict-improvement convergence witness
  (`exists_nondegenerate_algorithm1_convergence`).

## Main declarations

- `isP2Feasible_iff_isP3Feasible_mmse`, `isP2Feasible_iff_exists_isP3Feasible`,
  `p3Objective_at_mmse_eq_sub_saaWASR`, `isMaxOn_p2FeasibleSet_iff_p3`.
- `bcd_eq22a_p_descent`, `bcd_eq22b_F_descent`, `bcd_eq22c_c_descent`, `bcd_eq23_cycle_descent`.
- `algorithm1_p2_feasible`, `algorithm1_wasr_step_mono`, `algorithm1_wasr_monotone`,
  `algorithm1_wasr_le_p2OptimalValue`, `algorithm1_wasr_tendsto`,
  `algorithm1_wasr_iSup_le_p2OptimalValue`, `algorithm1_epsilon_termination`,
  `algorithm1_outer_iteration_bound`, `algorithm1_outer_iteration_bound_p2OptimalValue`,
  `algorithm1_exists_convergent_subseq`, `exists_algorithm1Seq_of_p2_feasible`,
  `exists_nondegenerate_algorithm1_convergence`.

## Source correspondence

- `arXiv:2307.12307v1`, Section III.B, Eqs. (19a)–(19d): `isP2Feasible_iff_isP3Feasible_mmse`,
  `isP2Feasible_iff_exists_isP3Feasible`, `p3Objective_at_mmse_eq_sub_saaWASR`,
  `isMaxOn_p2FeasibleSet_iff_p3`.
- `arXiv:2307.12307v1`, Section III.C, Eqs. (22a)–(22c): `bcd_eq22a_p_descent`,
  `bcd_eq22b_F_descent`, `bcd_eq22c_c_descent`.
- `arXiv:2307.12307v1`, Section III.C, Eq. (23): `bcd_eq23_cycle_descent`.
- `arXiv:2307.12307v1`, Section III.C, Algorithm 1: `algorithm1_p2_feasible`,
  `algorithm1_wasr_step_mono`, `algorithm1_wasr_monotone`, `algorithm1_wasr_le_p2OptimalValue`,
  `algorithm1_wasr_tendsto`, `algorithm1_wasr_iSup_le_p2OptimalValue`,
  `algorithm1_epsilon_termination`, `algorithm1_outer_iteration_bound`,
  `algorithm1_outer_iteration_bound_p2OptimalValue`, `algorithm1_exists_convergent_subseq`,
  `exists_algorithm1Seq_of_p2_feasible`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_12307

noncomputable section

open Filter
open scoped Topology

/-! ### Equivalence of Problems (P2), (P3), and (P4) -/

section ProblemEquivalence

/-- Feasibility of `(p, F, c)` for the sample-average rate problem is equivalent to feasibility of
`(p, F, c, G^{MSE}, Ω^{MSE})` for the sample-average WMMSE problem when `M > 0` and `σ^2 > 0`. -/
theorem isP2Feasible_iff_isP3Feasible_mmse {N K M : ℕ} (hM : 0 < M) {σ2 : ℝ} (hσ : 0 < σ2)
    (P_t : ℝ) (R_th : Fin K → ℝ) (h : Fin M → ChannelEnsemble N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K) :
    IsP2Feasible σ2 P_t R_th h p F c ↔
      IsP3Feasible σ2 P_t R_th h p F c
        (mmseEqualizerEnsemble σ2 h p F) (mmseWeightEnsemble σ2 h p F) := by
  constructor
  · intro hp2
    rw [isP2Feasible_iff] at hp2
    rcases hp2 with ⟨hcomm, hqos, hc, hp, hF⟩
    simp_rw [saaCommonRate_def] at hcomm
    simp_rw [saaPrivateRate_def] at hqos
    exact p3_feasible_of_rate_feasible hM hσ R_th h hc hp hF hcomm hqos
  · intro hp3
    rcases rate_feasible_of_p3_feasible hM hσ hp3 with ⟨hc, hp, hF, hcomm, hqos⟩
    rw [isP2Feasible_iff]
    simp_rw [saaCommonRate_def, saaPrivateRate_def]
    exact ⟨hcomm, hqos, hc, hp, hF⟩

/-- Feasibility of `(p, F, c)` for the sample-average rate problem is equivalent to the existence
of equalizer and weight ensembles `(G, Ω)` making `(p, F, c, G, Ω)` feasible for the
sample-average WMMSE problem when `M > 0` and `σ^2 > 0`. -/
theorem isP2Feasible_iff_exists_isP3Feasible {N K M : ℕ} (hM : 0 < M) {σ2 : ℝ} (hσ : 0 < σ2)
    (P_t : ℝ) (R_th : Fin K → ℝ) (h : Fin M → ChannelEnsemble N K)
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K) :
    IsP2Feasible σ2 P_t R_th h p F c ↔ ∃ G Ω, IsP3Feasible σ2 P_t R_th h p F c G Ω := by
  constructor
  · intro hp2
    exact ⟨mmseEqualizerEnsemble σ2 h p F, mmseWeightEnsemble σ2 h p F,
      (isP2Feasible_iff_isP3Feasible_mmse hM hσ P_t R_th h p F c).mp hp2⟩
  · rintro ⟨G, Ω, hp3⟩
    rcases rate_feasible_of_p3_feasible hM hσ hp3 with ⟨hc, hp, hF, hcomm, hqos⟩
    rw [isP2Feasible_iff]
    simp_rw [saaCommonRate_def, saaPrivateRate_def]
    exact ⟨hcomm, hqos, hc, hp, hF⟩

/-- Identity relating `p3Objective` evaluated at the MMSE equalizer and weight ensembles to
`saaWASR`: `p3Objective ... G^{MSE} Ω^{MSE} = (∑ k, u_k) - saaWASR ...` for `M > 0`, `σ^2 > 0`,
and nonnegative private powers. -/
theorem p3Objective_at_mmse_eq_sub_saaWASR {N K M : ℕ} (hM : 0 < M) {σ2 : ℝ} (hσ : 0 < σ2)
    (u : Fin K → ℝ) (h : Fin M → ChannelEnsemble N K) {p : PowerAllocation K}
    (hp : ∀ j, 0 ≤ p.priv j) (F : RISPrecoder N K) (c : CommonRateAllocation K) :
    p3Objective σ2 u h p F c
        (mmseEqualizerEnsemble σ2 h p F) (mmseWeightEnsemble σ2 h p F) =
      (∑ k : Fin K, u k) - saaWASR σ2 u h p F c := by
  rw [p3Objective_eq_at_mmse hM hσ u h hp F c, saaWASR_eq_avg_weightedSumRate hM]

/-- Global optimality equivalence: for `M > 0`, `σ^2 > 0`, `u_k ≥ 0`, and a feasible triple
`(p*, F*, c*)`, `(p*, F*, c*)` maximizes `saaWASR` over `p2FeasibleSet` if and only if
`(p*, F*, c*, G^{MSE}, Ω^{MSE})` minimizes `p3Objective` over the WMMSE feasible set. -/
theorem isMaxOn_p2FeasibleSet_iff_p3 {N K M : ℕ} (hM : 0 < M) {σ2 P_t : ℝ} (hσ : 0 < σ2)
    {u R_th : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k) {h : Fin M → ChannelEnsemble N K}
    {p_star : PowerAllocation K} {F_star : RISPrecoder N K} {c_star : CommonRateAllocation K}
    (hfeas : (p_star, F_star, c_star) ∈ p2FeasibleSet σ2 P_t R_th h) :
    IsMaxOn (fun x : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K ↦
        saaWASR σ2 u h x.1 x.2.1 x.2.2)
      (p2FeasibleSet σ2 P_t R_th h) (p_star, F_star, c_star) ↔
    IsMinOn (fun q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K ×
          EqualizerEnsemble K M × WeightEnsemble K M ↦
        p3Objective σ2 u h q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      {q | IsP3Feasible σ2 P_t R_th h q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2}
      (p_star, F_star, c_star,
        mmseEqualizerEnsemble σ2 h p_star F_star, mmseWeightEnsemble σ2 h p_star F_star) := by
  have hp_star_priv : ∀ j, 0 ≤ p_star.priv j := by
    rw [mem_p2FeasibleSet_iff, isP2Feasible_iff] at hfeas
    exact hfeas.2.2.2.1.2.1
  constructor
  · intro hmax
    rw [isMinOn_iff]
    rintro ⟨p, F, c, G, Ω⟩ hq
    rw [Set.mem_ofPred_eq] at hq
    have hp3_mem : IsP3Feasible σ2 P_t R_th h p F c G Ω := hq
    rcases rate_feasible_of_p3_feasible hM hσ hp3_mem with ⟨hc, hp, hF, hcomm, hqos⟩
    have hx_mem : (p, F, c) ∈ p2FeasibleSet σ2 P_t R_th h := by
      rw [mem_p2FeasibleSet_iff, isP2Feasible_iff]
      simp_rw [saaCommonRate_def, saaPrivateRate_def]
      exact ⟨hcomm, hqos, hc, hp, hF⟩
    have hwasr : saaWASR σ2 u h p F c ≤ saaWASR σ2 u h p_star F_star c_star :=
      isMaxOn_iff.mp hmax (p, F, c) hx_mem
    have hge := p3Objective_ge_at_mmse hM hσ hu h hp.2.1 F c G hp3_mem.2.2.2.2.2
    rw [p3Objective_at_mmse_eq_sub_saaWASR hM hσ u h hp_star_priv F_star c_star]
    rw [p3Objective_at_mmse_eq_sub_saaWASR hM hσ u h hp.2.1 F c] at hge
    linarith
  · intro hmin
    rw [isMaxOn_iff]
    rintro ⟨p, F, c⟩ hx
    have hx' := hx
    rw [mem_p2FeasibleSet_iff, isP2Feasible_iff] at hx'
    have hp_priv : ∀ j, 0 ≤ p.priv j := hx'.2.2.2.1.2.1
    have hp3 : IsP3Feasible σ2 P_t R_th h p F c
        (mmseEqualizerEnsemble σ2 h p F) (mmseWeightEnsemble σ2 h p F) :=
      (isP2Feasible_iff_isP3Feasible_mmse hM hσ P_t R_th h p F c).mp
        ((mem_p2FeasibleSet_iff σ2 P_t R_th h (p, F, c)).mp hx)
    have hle := isMinOn_iff.mp hmin
      (p, F, c, mmseEqualizerEnsemble σ2 h p F, mmseWeightEnsemble σ2 h p F) hp3
    rw [p3Objective_at_mmse_eq_sub_saaWASR hM hσ u h hp_star_priv F_star c_star,
      p3Objective_at_mmse_eq_sub_saaWASR hM hσ u h hp_priv F c] at hle
    linarith

end ProblemEquivalence

/-! ### Inner BCD Subproblem Descent Inequalities -/

section InnerBCDDescent

/-- First-block power-update descent inequality for `p4Objective` across one BCD step. -/
theorem bcd_eq22a_p_descent {N K M : ℕ} {σ2 P_t : ℝ} {R_th u : Fin K → ℝ}
    {h : Fin M → ChannelEnsemble N K}
    {p : PowerAllocation K} {F : RISPrecoder N K} {c : CommonRateAllocation K}
    {p' : PowerAllocation K} {F' : RISPrecoder N K} {c' : CommonRateAllocation K}
    (hstep : IsAlgorithm1Step σ2 P_t R_th u h p F c p' F' c') :
    let coeffs := computeBCDCoeffs h
      (mmseEqualizerEnsemble σ2 h p F) (mmseWeightEnsemble σ2 h p F)
    p4Objective σ2 u coeffs p' F c ≤ p4Objective σ2 u coeffs p F c :=
  ((isAlgorithm1Step_iff σ2 P_t R_th u h p F c p' F' c').mp hstep).2.step1_le

/-- Second-block RIS precoder-update descent inequality for `p4Objective` across one BCD step. -/
theorem bcd_eq22b_F_descent {N K M : ℕ} {σ2 P_t : ℝ} {R_th u : Fin K → ℝ}
    {h : Fin M → ChannelEnsemble N K}
    {p : PowerAllocation K} {F : RISPrecoder N K} {c : CommonRateAllocation K}
    {p' : PowerAllocation K} {F' : RISPrecoder N K} {c' : CommonRateAllocation K}
    (hstep : IsAlgorithm1Step σ2 P_t R_th u h p F c p' F' c') :
    let coeffs := computeBCDCoeffs h
      (mmseEqualizerEnsemble σ2 h p F) (mmseWeightEnsemble σ2 h p F)
    p4Objective σ2 u coeffs p' F' c ≤ p4Objective σ2 u coeffs p' F c :=
  ((isAlgorithm1Step_iff σ2 P_t R_th u h p F c p' F' c').mp hstep).2.step2_le

/-- Third-block common-rate-update descent inequality for `p4Objective` across one BCD step. -/
theorem bcd_eq22c_c_descent {N K M : ℕ} {σ2 P_t : ℝ} {R_th u : Fin K → ℝ}
    {h : Fin M → ChannelEnsemble N K}
    {p : PowerAllocation K} {F : RISPrecoder N K} {c : CommonRateAllocation K}
    {p' : PowerAllocation K} {F' : RISPrecoder N K} {c' : CommonRateAllocation K}
    (hstep : IsAlgorithm1Step σ2 P_t R_th u h p F c p' F' c') :
    let coeffs := computeBCDCoeffs h
      (mmseEqualizerEnsemble σ2 h p F) (mmseWeightEnsemble σ2 h p F)
    p4Objective σ2 u coeffs p' F' c' ≤ p4Objective σ2 u coeffs p' F' c :=
  ((isAlgorithm1Step_iff σ2 P_t R_th u h p F c p' F' c').mp hstep).2.step3_le

/-- Full three-block BCD cycle descent inequality for `p4Objective` across one outer step. -/
theorem bcd_eq23_cycle_descent {N K M : ℕ} {σ2 P_t : ℝ} {R_th u : Fin K → ℝ}
    {h : Fin M → ChannelEnsemble N K}
    {p : PowerAllocation K} {F : RISPrecoder N K} {c : CommonRateAllocation K}
    {p' : PowerAllocation K} {F' : RISPrecoder N K} {c' : CommonRateAllocation K}
    (hstep : IsAlgorithm1Step σ2 P_t R_th u h p F c p' F' c') :
    let coeffs := computeBCDCoeffs h
      (mmseEqualizerEnsemble σ2 h p F) (mmseWeightEnsemble σ2 h p F)
    p4Objective σ2 u coeffs p' F' c' ≤ p4Objective σ2 u coeffs p F c :=
  ((isAlgorithm1Step_iff σ2 P_t R_th u h p F c p' F' c').mp hstep).2.le

end InnerBCDDescent

/-! ### Outer-Loop Convergence and Subsequence Extraction -/

section OuterConvergence

private instance instFirstCountablePowerAllocation (K : ℕ) :
    FirstCountableTopology (PowerAllocation K) :=
  (PowerAllocation.homeomorphProd K).isInducing.firstCountableTopology

private instance instFirstCountableRISPrecoder (N K : ℕ) :
    FirstCountableTopology (RISPrecoder N K) :=
  (RISPrecoder.homeomorphPi N K).isInducing.firstCountableTopology

private instance instFirstCountableCommonRateAllocation (K : ℕ) :
    FirstCountableTopology (CommonRateAllocation K) :=
  (CommonRateAllocation.homeomorphFun K).isInducing.firstCountableTopology

/-- Feasibility preservation in `p2FeasibleSet` at every iteration `n` of an outer BCD trajectory
when `M > 0` and `σ^2 > 0`. -/
theorem algorithm1_p2_feasible {N K M : ℕ} (hM : 0 < M) {σ2 P_t : ℝ} (hσ : 0 < σ2)
    {R_th u : Fin K → ℝ} {h : Fin M → ChannelEnsemble N K}
    {p : ℕ → PowerAllocation K} {F : ℕ → RISPrecoder N K}
    {c : ℕ → CommonRateAllocation K} (hseq : IsAlgorithm1Seq σ2 P_t R_th u h p F c) :
    ∀ n : ℕ, (p n, F n, c n) ∈ p2FeasibleSet σ2 P_t R_th h := by
  intro n
  have hp3 := ((isAlgorithm1Step_iff σ2 P_t R_th u h
    (p n) (F n) (c n) (p (n + 1)) (F (n + 1)) (c (n + 1))).mp
    ((isAlgorithm1Seq_iff σ2 P_t R_th u h p F c).mp hseq n)).1
  rw [mem_p2FeasibleSet_iff]
  exact (isP2Feasible_iff_isP3Feasible_mmse hM hσ P_t R_th h (p n) (F n) (c n)).mpr hp3

/-- Monotone nondecrease of `saaWASR` across a single outer BCD iteration when `M > 0`, `σ^2 > 0`,
and `u_k ≥ 0`. -/
theorem algorithm1_wasr_step_mono {N K M : ℕ} (hM : 0 < M) {σ2 P_t : ℝ} (hσ : 0 < σ2)
    {R_th u : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k) {h : Fin M → ChannelEnsemble N K}
    {p : PowerAllocation K} {F : RISPrecoder N K} {c : CommonRateAllocation K}
    {p' : PowerAllocation K} {F' : RISPrecoder N K} {c' : CommonRateAllocation K}
    (hstep : IsAlgorithm1Step σ2 P_t R_th u h p F c p' F' c') :
    saaWASR σ2 u h p F c ≤ saaWASR σ2 u h p' F' c' := by
  have hp3 := ((isAlgorithm1Step_iff σ2 P_t R_th u h p F c p' F' c').mp hstep).1
  have hp3' := algorithm1_step_p3_feasible hM hσ hstep
  have hp_priv : ∀ j, 0 ≤ p.priv j := by
    rw [isP3Feasible_iff, PowerAllocation.isFeasible_iff] at hp3
    exact hp3.2.2.2.1.2.1
  have hp'_priv : ∀ j, 0 ≤ p'.priv j := by
    rw [isP3Feasible_iff, PowerAllocation.isFeasible_iff] at hp3'
    exact hp3'.2.2.2.1.2.1
  have hant := algorithm1_step_antitone hM hσ hu hstep
  rw [p3Objective_at_mmse_eq_sub_saaWASR hM hσ u h hp_priv F c,
    p3Objective_at_mmse_eq_sub_saaWASR hM hσ u h hp'_priv F' c'] at hant
  linarith

/-- Monotonicity of the `saaWASR` sequence along any infinite outer BCD trajectory when `M > 0`,
`σ^2 > 0`, and `u_k ≥ 0`. -/
theorem algorithm1_wasr_monotone {N K M : ℕ} (hM : 0 < M) {σ2 P_t : ℝ} (hσ : 0 < σ2)
    {R_th u : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k) {h : Fin M → ChannelEnsemble N K}
    {p : ℕ → PowerAllocation K} {F : ℕ → RISPrecoder N K}
    {c : ℕ → CommonRateAllocation K} (hseq : IsAlgorithm1Seq σ2 P_t R_th u h p F c) :
    Monotone (fun n ↦ saaWASR σ2 u h (p n) (F n) (c n)) :=
  monotone_nat_of_le_succ fun n ↦
    algorithm1_wasr_step_mono hM hσ hu ((isAlgorithm1Seq_iff σ2 P_t R_th u h p F c).mp hseq n)

/-- Global upper bound `saaWASR (p n) (F n) (c n) ≤ p2OptimalValue` at every outer iteration. -/
theorem algorithm1_wasr_le_p2OptimalValue {N K M : ℕ} (hM : 0 < M) {σ2 P_t : ℝ} (hσ : 0 < σ2)
    {R_th u : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k) {h : Fin M → ChannelEnsemble N K}
    {p : ℕ → PowerAllocation K} {F : ℕ → RISPrecoder N K}
    {c : ℕ → CommonRateAllocation K} (hseq : IsAlgorithm1Seq σ2 P_t R_th u h p F c) :
    ∀ n : ℕ, saaWASR σ2 u h (p n) (F n) (c n) ≤ p2OptimalValue σ2 P_t u R_th h := by
  intro n
  exact saaWASR_le_p2OptimalValue (P_t := P_t) (R_th := R_th) (q := (p n, F n, c n))
    hσ hu h (algorithm1_p2_feasible hM hσ hseq n)

/-- Convergence of the `saaWASR` sequence along any infinite outer BCD trajectory to its
supremum `⨆ n, saaWASR σ2 u h (p n) (F n) (c n)`. -/
theorem algorithm1_wasr_tendsto {N K M : ℕ} (hM : 0 < M) {σ2 P_t : ℝ} (hσ : 0 < σ2)
    {R_th u : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k) {h : Fin M → ChannelEnsemble N K}
    {p : ℕ → PowerAllocation K} {F : ℕ → RISPrecoder N K}
    {c : ℕ → CommonRateAllocation K} (hseq : IsAlgorithm1Seq σ2 P_t R_th u h p F c) :
    Filter.Tendsto (fun n ↦ saaWASR σ2 u h (p n) (F n) (c n)) Filter.atTop
      (nhds (⨆ n, saaWASR σ2 u h (p n) (F n) (c n))) := by
  refine tendsto_atTop_ciSup (algorithm1_wasr_monotone hM hσ hu hseq)
    ⟨p2OptimalValue σ2 P_t u R_th h, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact algorithm1_wasr_le_p2OptimalValue hM hσ hu hseq n

/-- Upper bound `(⨆ n, saaWASR σ2 u h (p n) (F n) (c n)) ≤ p2OptimalValue` on the limiting
objective value achieved along an outer BCD trajectory. -/
theorem algorithm1_wasr_iSup_le_p2OptimalValue {N K M : ℕ} (hM : 0 < M) {σ2 P_t : ℝ}
    (hσ : 0 < σ2) {R_th u : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k)
    {h : Fin M → ChannelEnsemble N K} {p : ℕ → PowerAllocation K} {F : ℕ → RISPrecoder N K}
    {c : ℕ → CommonRateAllocation K} (hseq : IsAlgorithm1Seq σ2 P_t R_th u h p F c) :
    (⨆ n, saaWASR σ2 u h (p n) (F n) (c n)) ≤ p2OptimalValue σ2 P_t u R_th h :=
  ciSup_le (algorithm1_wasr_le_p2OptimalValue hM hσ hu hseq)

/-- Finite-tolerance stopping guarantee: for every `ε > 0`, the consecutive objective difference
`|saaWASR (p (n + 1)) (F (n + 1)) (c (n + 1)) - saaWASR (p n) (F n) (c n)|` is eventually
strictly less than `ε`. -/
theorem algorithm1_epsilon_termination {N K M : ℕ} (hM : 0 < M) {σ2 P_t : ℝ} (hσ : 0 < σ2)
    {R_th u : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k) {h : Fin M → ChannelEnsemble N K}
    {p : ℕ → PowerAllocation K} {F : ℕ → RISPrecoder N K}
    {c : ℕ → CommonRateAllocation K} (hseq : IsAlgorithm1Seq σ2 P_t R_th u h p F c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      |saaWASR σ2 u h (p (n + 1)) (F (n + 1)) (c (n + 1)) -
        saaWASR σ2 u h (p n) (F n) (c n)| < ε := by
  have ht := algorithm1_wasr_tendsto hM hσ hu hseq
  have hsucc : Filter.Tendsto
      (fun n ↦ saaWASR σ2 u h (p (n + 1)) (F (n + 1)) (c (n + 1)))
      Filter.atTop (nhds (⨆ n, saaWASR σ2 u h (p n) (F n) (c n))) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr ht
  have hzero := Metric.tendsto_atTop.mp (by simpa using hsucc.sub ht) ε hε
  simpa [Real.dist_eq] using hzero

/-- Explicit `O(1 / ε)` outer iteration complexity bound: if `saaWASR` is bounded above by `U`
along an infinite outer BCD trajectory when `M > 0`, `σ^2 > 0`, and `u_k ≥ 0`, then within at most
`⌊(U - saaWASR (p 0) (F 0) (c 0)) / ε⌋` iterations the stopping criterion
`|saaWASR^{[n+1]} - saaWASR^{[n]}| < ε` is triggered. -/
theorem algorithm1_outer_iteration_bound {N K M : ℕ} (hM : 0 < M) {σ2 P_t : ℝ} (hσ : 0 < σ2)
    {R_th u : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k) {h : Fin M → ChannelEnsemble N K}
    {p : ℕ → PowerAllocation K} {F : ℕ → RISPrecoder N K}
    {c : ℕ → CommonRateAllocation K} (hseq : IsAlgorithm1Seq σ2 P_t R_th u h p F c)
    {U : ℝ} (hU : ∀ n : ℕ, saaWASR σ2 u h (p n) (F n) (c n) ≤ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, n ≤ Nat.floor ((U - saaWASR σ2 u h (p 0) (F 0) (c 0)) / ε) ∧
      |saaWASR σ2 u h (p (n + 1)) (F (n + 1)) (c (n + 1)) -
        saaWASR σ2 u h (p n) (F n) (c n)| < ε := by
  let w : ℕ → ℝ := fun n ↦ saaWASR σ2 u h (p n) (F n) (c n)
  let N₀ : ℕ := Nat.floor ((U - w 0) / ε)
  have hmono : Monotone w := algorithm1_wasr_monotone hM hσ hu hseq
  by_contra hnone
  push Not at hnone
  have hstep : ∀ n ≤ N₀, ε ≤ w (n + 1) - w n := fun n hn ↦ by
    have hdiff : 0 ≤ w (n + 1) - w n := sub_nonneg.mpr (hmono (Nat.le_succ n))
    simpa [w, abs_of_nonneg hdiff] using hnone n hn
  have hind : ∀ m : ℕ, m ≤ N₀ + 1 → (m : ℝ) * ε ≤ w m - w 0 := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ N₀ := Nat.le_of_lt_succ hm
      have ihk := ih (Nat.le_trans hk_le (Nat.le_succ N₀))
      have hsk := hstep k hk_le
      push_cast
      linarith
  have hbd := (hind (N₀ + 1) le_rfl).trans (sub_le_sub_right (hU (N₀ + 1)) (w 0))
  have hdiv : ((N₀ : ℝ) + 1) ≤ (U - w 0) / ε := by
    rw [le_div_iff₀ hε]
    push_cast at hbd
    exact hbd
  exact (not_lt_of_ge hdiv) (Nat.lt_floor_add_one ((U - w 0) / ε))

/-- Explicit `O(1 / ε)` outer iteration complexity bound expressed in terms of `p2OptimalValue`:
the Algorithm 1 stopping rule `|saaWASR^{[n+1]} - saaWASR^{[n]}| < ε` is guaranteed within
`⌊(p2OptimalValue - saaWASR^{[0]}) / ε⌋` iterations. -/
theorem algorithm1_outer_iteration_bound_p2OptimalValue {N K M : ℕ} (hM : 0 < M)
    {σ2 P_t : ℝ} (hσ : 0 < σ2) {R_th u : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k)
    {h : Fin M → ChannelEnsemble N K} {p : ℕ → PowerAllocation K} {F : ℕ → RISPrecoder N K}
    {c : ℕ → CommonRateAllocation K} (hseq : IsAlgorithm1Seq σ2 P_t R_th u h p F c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, n ≤
        Nat.floor ((p2OptimalValue σ2 P_t u R_th h - saaWASR σ2 u h (p 0) (F 0) (c 0)) / ε) ∧
      |saaWASR σ2 u h (p (n + 1)) (F (n + 1)) (c (n + 1)) -
        saaWASR σ2 u h (p n) (F n) (c n)| < ε :=
  algorithm1_outer_iteration_bound hM hσ hu hseq
    (algorithm1_wasr_le_p2OptimalValue hM hσ hu hseq) hε

/-- Subsequence convergence of the outer BCD iterates: under `M > 0`, `σ^2 > 0`, `P_t ≥ 0`, and
`u_k ≥ 0`, every infinite trajectory admits a strictly increasing index subsequence `φ` along which
`(p (φ k), F (φ k), c (φ k))` converges to a feasible limit `(p*, F*, c*) ∈ p2FeasibleSet`
whose `saaWASR` value equals the trajectory supremum. -/
theorem algorithm1_exists_convergent_subseq {N K M : ℕ} (hM : 0 < M) {σ2 P_t : ℝ}
    (hσ : 0 < σ2) (hPt : 0 ≤ P_t) {R_th u : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k)
    {h : Fin M → ChannelEnsemble N K} {p : ℕ → PowerAllocation K} {F : ℕ → RISPrecoder N K}
    {c : ℕ → CommonRateAllocation K} (hseq : IsAlgorithm1Seq σ2 P_t R_th u h p F c) :
    ∃ p_star F_star c_star,
      (p_star, F_star, c_star) ∈ p2FeasibleSet σ2 P_t R_th h ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Filter.Tendsto (fun k ↦ (p (φ k), F (φ k), c (φ k))) Filter.atTop
          (nhds (p_star, F_star, c_star)) ∧
        saaWASR σ2 u h p_star F_star c_star = ⨆ n, saaWASR σ2 u h (p n) (F n) (c n) := by
  let q : ℕ → PowerAllocation K × RISPrecoder N K × CommonRateAllocation K :=
    fun n ↦ (p n, F n, c n)
  have hmem : ∀ n : ℕ, q n ∈ p2FeasibleSet σ2 P_t R_th h :=
    algorithm1_p2_feasible hM hσ hseq
  obtain ⟨⟨p_star, F_star, c_star⟩, hstar_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_p2FeasibleSet hσ hPt R_th h).tendsto_subseq (x := q) hmem
  refine ⟨p_star, F_star, c_star, hstar_mem, φ, hφ_mono, hφ_tendsto, ?_⟩
  let S : Set (PowerAllocation K × RISPrecoder N K × CommonRateAllocation K) :=
    {x | 0 ≤ x.1.common ∧ ∀ j, 0 ≤ x.1.priv j}
  have hsub : p2FeasibleSet σ2 P_t R_th h ⊆ S := by
    intro x hx
    rw [mem_p2FeasibleSet_iff, isP2Feasible_iff, PowerAllocation.isFeasible_iff] at hx
    exact ⟨hx.2.2.2.1.1, hx.2.2.2.1.2.1⟩
  let f : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K → ℝ :=
    fun x ↦ saaWASR σ2 u h x.1 x.2.1 x.2.2
  have hcont_at : Filter.Tendsto f (nhdsWithin (p_star, F_star, c_star) S)
      (nhds (f (p_star, F_star, c_star))) :=
    (continuousOn_saaWASR hσ u h (p_star, F_star, c_star) (hsub hstar_mem)).tendsto
  have hwithin : Filter.Tendsto (q ∘ φ) Filter.atTop
      (nhdsWithin (p_star, F_star, c_star) S) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (q ∘ φ) hφ_tendsto
      (Filter.Eventually.of_forall fun k ↦ hsub (hmem (φ k)))
  have hlim_sub : Filter.Tendsto (fun k ↦ f (q (φ k)))
      Filter.atTop (nhds (f (p_star, F_star, c_star))) :=
    hcont_at.comp hwithin
  have hlim_sup : Filter.Tendsto (fun k ↦ f (q (φ k)))
      Filter.atTop (nhds (⨆ n, saaWASR σ2 u h (p n) (F n) (c n))) :=
    (algorithm1_wasr_tendsto hM hσ hu hseq).comp hφ_mono.tendsto_atTop
  exact tendsto_nhds_unique hlim_sub hlim_sup

/-- Existence of an infinite outer BCD trajectory `(p, F, c)` initialized at any feasible point
`(p₀, F₀, c₀) ∈ p2FeasibleSet` when `M > 0` and `σ^2 > 0`. -/
theorem exists_algorithm1Seq_of_p2_feasible {N K M : ℕ} (hM : 0 < M) {σ2 P_t : ℝ}
    (hσ : 0 < σ2) (R_th u : Fin K → ℝ) (h : Fin M → ChannelEnsemble N K)
    (p₀ : PowerAllocation K) (F₀ : RISPrecoder N K) (c₀ : CommonRateAllocation K)
    (hinit : (p₀, F₀, c₀) ∈ p2FeasibleSet σ2 P_t R_th h) :
    ∃ p F c, p 0 = p₀ ∧ F 0 = F₀ ∧ c 0 = c₀ ∧ IsAlgorithm1Seq σ2 P_t R_th u h p F c := by
  rw [mem_p2FeasibleSet_iff] at hinit
  exact exists_algorithm1Seq hM hσ R_th u h p₀ F₀ c₀
    ((isP2Feasible_iff_isP3Feasible_mmse hM hσ P_t R_th h p₀ F₀ c₀).mp hinit)

/-- Non-vacuity witness on a `2`-subarray, `2`-user, `2`-sample system (`N = 2`, `K = 2`, `M = 2`,
`σ^2 = 1`, `P_t = 2`, `u_k = 1`, `R_k^{th} = 1 / 2`): an infinite outer BCD trajectory exists with
strictly positive initial `saaWASR`, strict first-step `saaWASR` increase, monotone convergence to
its supremum `≤ p2OptimalValue`, and a convergent subsequence to a feasible limit attaining that
supremum. -/
theorem exists_nondegenerate_algorithm1_convergence :
    ∃ (h : Fin 2 → ChannelEnsemble 2 2)
      (p : ℕ → PowerAllocation 2) (F : ℕ → RISPrecoder 2 2) (c : ℕ → CommonRateAllocation 2)
      (p_star : PowerAllocation 2) (F_star : RISPrecoder 2 2)
      (c_star : CommonRateAllocation 2) (φ : ℕ → ℕ),
      IsAlgorithm1Seq (1 : ℝ) (2 : ℝ) (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 : ℝ)) h p F c ∧
      0 < saaWASR (1 : ℝ) (fun _ ↦ (1 : ℝ)) h (p 0) (F 0) (c 0) ∧
      saaWASR (1 : ℝ) (fun _ ↦ (1 : ℝ)) h (p 0) (F 0) (c 0) <
        saaWASR (1 : ℝ) (fun _ ↦ (1 : ℝ)) h (p 1) (F 1) (c 1) ∧
      (p_star, F_star, c_star) ∈ p2FeasibleSet (1 : ℝ) (2 : ℝ) (fun _ ↦ (1 / 2 : ℝ)) h ∧
      StrictMono φ ∧
      Filter.Tendsto (fun k ↦ (p (φ k), F (φ k), c (φ k))) Filter.atTop
        (nhds (p_star, F_star, c_star)) ∧
      saaWASR (1 : ℝ) (fun _ ↦ (1 : ℝ)) h p_star F_star c_star =
        ⨆ n, saaWASR (1 : ℝ) (fun _ ↦ (1 : ℝ)) h (p n) (F n) (c n) ∧
      (⨆ n, saaWASR (1 : ℝ) (fun _ ↦ (1 : ℝ)) h (p n) (F n) (c n)) ≤
        p2OptimalValue (1 : ℝ) (2 : ℝ) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 / 2 : ℝ)) h := by
  obtain ⟨h, p₀, F₀, c₀, p₁, F₁, c₁, _, _, hstep0, _, hwasr_inc⟩ :=
    exists_nondegenerate_bcd_step
  have hp3_1 := algorithm1_step_p3_feasible (by norm_num) zero_lt_one hstep0
  obtain ⟨pt, Ft, ct, hpt0, hFt0, hct0, hseqt⟩ := exists_algorithm1Seq (by norm_num) zero_lt_one
    (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 : ℝ)) h p₁ F₁ c₁ hp3_1
  let p : ℕ → PowerAllocation 2 := fun n ↦ match n with | 0 => p₀ | n + 1 => pt n
  let F : ℕ → RISPrecoder 2 2 := fun n ↦ match n with | 0 => F₀ | n + 1 => Ft n
  let c : ℕ → CommonRateAllocation 2 := fun n ↦ match n with | 0 => c₀ | n + 1 => ct n
  have hseq : IsAlgorithm1Seq (1 : ℝ) (2 : ℝ) (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (1 : ℝ)) h p F c :=
    fun n ↦ by
      cases n with
      | zero => simpa [p, F, c, hpt0, hFt0, hct0] using hstep0
      | succ m => exact hseqt m
  have hp0_p2 : (p 0, F 0, c 0) ∈ p2FeasibleSet (1 : ℝ) (2 : ℝ) (fun _ ↦ (1 / 2 : ℝ)) h :=
    algorithm1_p2_feasible (by norm_num) zero_lt_one hseq 0
  have hwasr0_pos : 0 < saaWASR (1 : ℝ) (fun _ ↦ (1 : ℝ)) h (p 0) (F 0) (c 0) := by
    rw [mem_p2FeasibleSet_iff, isP2Feasible_iff] at hp0_p2
    rw [saaWASR_def]
    have hge : ∑ _k : Fin 2, (1 / 2 : ℝ) ≤
        ∑ k : Fin 2, (1 : ℝ) * (saaPrivateRate (1 : ℝ) h (p 0) (F 0) k + (c 0).rate k) :=
      Finset.sum_le_sum fun k _ ↦ by linarith [hp0_p2.2.1 k]
    have hsum : (∑ _k : Fin 2, (1 / 2 : ℝ)) = 1 := by norm_num
    linarith
  have hwasr01 : saaWASR (1 : ℝ) (fun _ ↦ (1 : ℝ)) h (p 0) (F 0) (c 0) <
      saaWASR (1 : ℝ) (fun _ ↦ (1 : ℝ)) h (p 1) (F 1) (c 1) := by
    change saaWASR (1 : ℝ) (fun _ ↦ (1 : ℝ)) h p₀ F₀ c₀ <
      saaWASR (1 : ℝ) (fun _ ↦ (1 : ℝ)) h (pt 0) (Ft 0) (ct 0)
    rw [hpt0, hFt0, hct0, saaWASR_eq_avg_weightedSumRate (by norm_num),
      saaWASR_eq_avg_weightedSumRate (by norm_num)]
    exact hwasr_inc
  obtain ⟨p_star, F_star, c_star, hstar_mem, φ, hφ_mono, hφ_tendsto, hlim⟩ :=
    algorithm1_exists_convergent_subseq (by norm_num) zero_lt_one (by norm_num : (0 : ℝ) ≤ 2)
      (fun _ ↦ zero_le_one) hseq
  exact ⟨h, p, F, c, p_star, F_star, c_star, φ, hseq, hwasr0_pos, hwasr01, hstar_mem,
    hφ_mono, hφ_tendsto, hlim,
    algorithm1_wasr_iSup_le_p2OptimalValue (by norm_num) zero_lt_one (fun _ ↦ zero_le_one) hseq⟩

end OuterConvergence

end

end Papers.arxiv_2307_12307
