module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hongjiang Lei, Jiacheng Jiang, Haosi Yang, Ki-Hong Park, Imran Shafique Ansari, Gaofeng Pan, and
Mohamed-Slim Alouini, "Trajectory and Power Design for Aerial CRNs with Colluding Eavesdroppers",
arXiv:2310.13931 (v1), https://arxiv.org/abs/2310.13931v1. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2310_13931.AlgorithmConvergence
public import Papers.arxiv_2310_13931.ExpectationBounds

/-!
# Intended-Domain Witnesses and Source Discrepancy Counterexamples

This module provides concrete Euclidean instances verifying that the assumptions, feasible sets,
and iterative algorithm steps of `arXiv:2310.13931v1` are jointly inhabited on non-degenerate
aerial cognitive radio networks, together with compiling counterexamples on valid network
configurations for the five mathematical discrepancies identified in the compiled source text.

## Main declarations

- `AerialCRN.mkPlanarPoint`: explicit coordinate constructor for `PlanarPoint`.
- `AerialCRN.tableIIIScenario1Config` and `AerialCRN.tableIIIScenario1Trajectory`: exact
  parameter instantiation of Table III (`\label{table3}`, Scenario 1) with proofs of
  `NetworkAssumptions` and `IsTrajectoryFeasible`.
- `AerialCRN.witnessConfig`, `AerialCRN.witnessPower₀`, `AerialCRN.witnessPower₁`, and
  `AerialCRN.witnessTraj₀`: non-degenerate 3-cognitive-user, 2-eavesdropper, 1-primary-user,
  2-slot network with `Ψ = 1`, `P_E = 1/10`, `r_E > 0`, `IsP1Feasible` inhabitation, strictly
  positive `avgSecrecyRate` / `jointOptimalRate` / `fpotOptimalRate` / `opftOptimalRate`, and a
  strictly improving `IsAlgorithm1Step` transition.
- `AerialCRN.erratum_missing_eavesdropper_separation`: counterexample to Eqs. `\label{dDE}`, and
  `\label{IR1}` when `\hat{d}_{D_k E_m} ≤ r_{E_m}` or
  `\hat{d}_{E_m U_r} ≤ r_{E_m}`.
- `AerialCRN.erratum_rsec1_outer_log2`: counterexample showing the extraneous outer `\log_2` in
  line 1 of Eq. `\label{RSEC1}` disagrees with line 2 (`secrecyRate`).
- `AerialCRN.erratum_terminal_slot_index`: counterexample showing the lowercase index typo
  `q_S(n) = q_S^F` in Eq. `\label{P1e}` empties the trajectory set on Table III Scenario 1.
- `AerialCRN.erratum_p22_quadratic_gradient_and_convexity` and
  `AerialCRN.erratum_p22_unguarded_slack`: counterexamples to the un-repaired quadratic gradient,
  non-concavity, and missing positivity guards in Eqs. (24), (26), (27e), and (27f).
- `AerialCRN.erratum_p21_plus_removal_fixed_power`: counterexample showing `[x]^+` removal fails
  to preserve feasibility/optimality for the fixed-power subproblem `\mathcal{P}_{2.1}`.
-/

@[expose] public section

open Finset MeasureTheory Real
open scoped BigOperators

namespace AerialCRN

/-- Constructs a horizontal coordinate `(x, y)` in `PlanarPoint = EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mkPlanarPoint (x y : ℝ) : PlanarPoint :=
  WithLp.toLp 2 ![x, y]

@[simp]
theorem mkPlanarPoint_apply_zero (x y : ℝ) : mkPlanarPoint x y 0 = x := rfl

@[simp]
theorem mkPlanarPoint_apply_one (x y : ℝ) : mkPlanarPoint x y 1 = y := rfl

/-- Coordinate subtraction formula for points constructed via `mkPlanarPoint`. -/
theorem mkPlanarPoint_sub (x₁ y₁ x₂ y₂ : ℝ) :
    mkPlanarPoint x₁ y₁ - mkPlanarPoint x₂ y₂ = mkPlanarPoint (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> rfl

/-- Euclidean distance formula between two points constructed via `mkPlanarPoint`. -/
theorem dist_mkPlanarPoint (x₁ y₁ x₂ y₂ : ℝ) :
    dist (mkPlanarPoint x₁ y₁) (mkPlanarPoint x₂ y₂) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [mkPlanarPoint_apply_zero, mkPlanarPoint_apply_one, Real.dist_eq, sq_abs]

/-- Euclidean inner-product formula between two points constructed via `mkPlanarPoint`. -/
theorem inner_mkPlanarPoint (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (mkPlanarPoint x₁ y₁) (mkPlanarPoint x₂ y₂) = x₁ * x₂ + y₁ * y₂ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    mkPlanarPoint_apply_zero, mkPlanarPoint_apply_one]
  ring

private lemma dist_mkPlanarPoint_eq {x₁ y₁ x₂ y₂ : ℝ} (d : ℝ) (hd : 0 ≤ d)
    (hsq : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = d ^ 2) :
    dist (mkPlanarPoint x₁ y₁) (mkPlanarPoint x₂ y₂) = d := by
  rw [dist_mkPlanarPoint, hsq, Real.sqrt_sq hd]

private lemma two_lt_logb_two {x : ℝ} (hx : 4 < x) : 2 < Real.logb 2 x := by
  have h2 : (2 : ℝ) = Real.logb 2 4 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
    norm_num
  calc
    (2 : ℝ) = Real.logb 2 4 := h2
    _ < Real.logb 2 x := Real.logb_lt_logb (by norm_num) (by norm_num) hx

private lemma logb_two_lt_two {x : ℝ} (hx0 : 0 < x) (hx4 : x < 4) : Real.logb 2 x < 2 := by
  have h2 : (2 : ℝ) = Real.logb 2 4 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]
    norm_num
  calc
    Real.logb 2 x < Real.logb 2 4 := Real.logb_lt_logb (by norm_num) hx0 hx4
    _ = 2 := h2.symm

private lemma lt_dist_mkPlanarPoint_of_sq_lt {r x₁ y₁ x₂ y₂ : ℝ}
    (hsq : r ^ 2 < (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) :
    r < dist (mkPlanarPoint x₁ y₁) (mkPlanarPoint x₂ y₂) := by
  rw [dist_mkPlanarPoint]
  exact lt_of_le_of_lt (le_abs_self r)
    (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg r) hsq)

private lemma le_dist_mkPlanarPoint_of_sq_le {r x₁ y₁ x₂ y₂ : ℝ}
    (hsq : r ^ 2 ≤ (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) :
    r ≤ dist (mkPlanarPoint x₁ y₁) (mkPlanarPoint x₂ y₂) := by
  rw [dist_mkPlanarPoint]
  exact (le_abs_self r).trans
    (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)

private lemma le_dist_sub_of_sq {r d x₁ y₁ x₂ y₂ rad : ℝ} (hrd : r ≤ d - rad)
    (hsq : d ^ 2 ≤ (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) :
    r ≤ dist (mkPlanarPoint x₁ y₁) (mkPlanarPoint x₂ y₂) - rad := by
  have hd : d ≤ dist (mkPlanarPoint x₁ y₁) (mkPlanarPoint x₂ y₂) :=
    le_dist_mkPlanarPoint_of_sq_le (r := d) hsq
  linarith

/-! ### Part A: Table III Scenario 1 Configuration and Trajectory Witness -/

/-- Exact network parameters of Scenario 1 from Table III of
`arXiv:2310.13931v1` (`K = 3, M = 2, R = 1`, `H = 100 m`, `β₀ = -60 dB`, `σ² = Γ₁ = -110 dBm`,
`α = 2.2`, `P_S^{max} = 3 W`, `P_E = 0.1 W`, `V_S^{max} = 60 m/s`, `δ_t = 1 s`, `Ψ = 1`). -/
noncomputable def tableIIIScenario1Config : NetworkConfig 3 2 1 where
  altitude := 100
  refGain := (10 : ℝ) ^ (-6 : ℤ)
  noisePower := (10 : ℝ) ^ (-14 : ℤ)
  pathLossExp := 11 / 5
  maxUavPower := 3
  eavesPower := 1 / 10
  maxUavSpeed := 60
  slotDuration := 1
  seeThreshold := 1
  initPos := mkPlanarPoint (-300) (-200)
  finalPos := mkPlanarPoint 100 (-200)
  cogUserPos := ![mkPlanarPoint (-200) 500, mkPlanarPoint (-100) 500, mkPlanarPoint 0 500]
  primUserPos := ![mkPlanarPoint (-100) 0]
  eavesEstPos := ![mkPlanarPoint (-150) 700, mkPlanarPoint (-50) 700]
  eavesRadius := ![10, 30]
  itThreshold := ![(10 : ℝ) ^ (-14 : ℤ)]

/-- Verification that `tableIIIScenario1Config` satisfies all standing `NetworkAssumptions`. -/
theorem tableIIIScenario1Config_assumptions :
    NetworkAssumptions tableIIIScenario1Config := by
  refine ⟨by norm_num [tableIIIScenario1Config], by norm_num [tableIIIScenario1Config],
    by norm_num [tableIIIScenario1Config], by norm_num [tableIIIScenario1Config],
    by norm_num [tableIIIScenario1Config], by norm_num [tableIIIScenario1Config],
    by norm_num [tableIIIScenario1Config], by norm_num [tableIIIScenario1Config],
    by norm_num [tableIIIScenario1Config], ?_, ?_, ?_, ?_⟩
  · intro m
    fin_cases m <;> dsimp [tableIIIScenario1Config] <;> norm_num
  · intro r
    fin_cases r
    dsimp [tableIIIScenario1Config]
    norm_num
  · intro k m
    fin_cases k <;> fin_cases m <;> dsimp [tableIIIScenario1Config] <;>
      exact lt_dist_mkPlanarPoint_of_sq_lt (by norm_num)
  · intro r m
    fin_cases r
    fin_cases m <;> dsimp [tableIIIScenario1Config] <;>
      exact lt_dist_mkPlanarPoint_of_sq_lt (by norm_num)

/-- Straight-line 10-slot UAV trajectory connecting `q_S^I = (-300, -200)` to
`q_S^F = (100, -200)` in Table III Scenario 1. -/
noncomputable def tableIIIScenario1Trajectory : Trajectory 10 where
  pos n := mkPlanarPoint (-300 + 40 * (n : ℝ)) (-200)

/-- Proof that `tableIIIScenario1Trajectory` satisfies `IsTrajectoryFeasible` for
`tableIIIScenario1Config`. -/
theorem tableIIIScenario1Trajectory_feasible :
    IsTrajectoryFeasible tableIIIScenario1Config tableIIIScenario1Trajectory := by
  refine ⟨?_, ?_, ?_⟩
  · simp [tableIIIScenario1Config, tableIIIScenario1Trajectory]
  · simp only [tableIIIScenario1Config, tableIIIScenario1Trajectory, Fin.val_last, Nat.cast_ofNat]
    norm_num
  · intro n
    simp only [tableIIIScenario1Config, tableIIIScenario1Trajectory, dist_mkPlanarPoint,
      Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    have hsq : ((-300 + 40 * ((n : ℝ) + 1) - (-300 + 40 * (n : ℝ))) ^ 2 +
        (-200 - (-200 : ℝ)) ^ 2) = (40 : ℝ) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by norm_num)]
    norm_num

/-! ### Part B: Non-Degenerate Intended-Domain Witness for Joint Problem P1 and Algorithm 1 -/

/-- Non-degenerate 3-cognitive-user, 2-eavesdropper, 1-primary-user network configuration with
strictly positive SEE threshold `Ψ = 1`, jamming power `P_E = 1/10`, path-loss exponent `α = 3`,
and positive location-uncertainty radii `r_E = (1, 2)`. -/
noncomputable def witnessConfig : NetworkConfig 3 2 1 where
  altitude := 1 / 2
  refGain := 1
  noisePower := 1
  pathLossExp := 3
  maxUavPower := 10
  eavesPower := 1 / 10
  maxUavSpeed := 5
  slotDuration := 1
  seeThreshold := 1
  initPos := mkPlanarPoint 0 0
  finalPos := mkPlanarPoint 6 0
  cogUserPos := ![mkPlanarPoint 3 0, mkPlanarPoint 3 4, mkPlanarPoint 6 0]
  primUserPos := ![mkPlanarPoint 0 10]
  eavesEstPos := ![mkPlanarPoint 3 (-20), mkPlanarPoint 6 (-20)]
  eavesRadius := ![1, 2]
  itThreshold := ![1]

/-- Proof that `witnessConfig` satisfies all standing `NetworkAssumptions`. -/
theorem witnessConfig_assumptions : NetworkAssumptions witnessConfig := by
  refine ⟨by norm_num [witnessConfig], by norm_num [witnessConfig], by norm_num [witnessConfig],
    by norm_num [witnessConfig], by norm_num [witnessConfig], by norm_num [witnessConfig],
    by norm_num [witnessConfig], by norm_num [witnessConfig], by norm_num [witnessConfig],
    ?_, ?_, ?_, ?_⟩
  · intro m
    fin_cases m <;> dsimp [witnessConfig] <;> norm_num
  · intro r
    fin_cases r
    dsimp [witnessConfig]
    norm_num
  · intro k m
    fin_cases k <;> fin_cases m <;> dsimp [witnessConfig] <;>
      exact lt_dist_mkPlanarPoint_of_sq_lt (by norm_num)
  · intro r m
    fin_cases r
    fin_cases m <;> dsimp [witnessConfig] <;>
      exact lt_dist_mkPlanarPoint_of_sq_lt (by norm_num)

/-- Two-slot UAV trajectory `(0, 0) → (3, 0) → (6, 0)` for `witnessConfig`. -/
noncomputable def witnessTraj₀ : Trajectory 2 where
  pos := ![mkPlanarPoint 0 0, mkPlanarPoint 3 0, mkPlanarPoint 6 0]

/-- Initial two-slot power allocation `(1, 1)` for `witnessConfig`. -/
noncomputable def witnessPower₀ : PowerAllocation 2 where
  power := ![1, 1]

/-- Improved two-slot power allocation `(2, 2)` produced by Step 1 of Algorithm 1. -/
noncomputable def witnessPower₁ : PowerAllocation 2 where
  power := ![2, 2]

private lemma witnessTraj₀_feasible : IsTrajectoryFeasible witnessConfig witnessTraj₀ := by
  refine ⟨rfl, rfl, ?_⟩
  intro n
  fin_cases n
  · change dist (mkPlanarPoint 3 0) (mkPlanarPoint 0 0) ≤
      witnessConfig.maxUavSpeed * witnessConfig.slotDuration
    rw [dist_mkPlanarPoint_eq 3 (by norm_num) (by norm_num)]
    norm_num [witnessConfig]
  · change dist (mkPlanarPoint 6 0) (mkPlanarPoint 3 0) ≤
      witnessConfig.maxUavSpeed * witnessConfig.slotDuration
    rw [dist_mkPlanarPoint_eq 3 (by norm_num) (by norm_num)]
    norm_num [witnessConfig]

private lemma witnessConfig_worstCogEavesDist_ge_one (k : Fin 3) (m : Fin 2) :
    1 ≤ worstCogEavesDist witnessConfig k m := by
  rw [worstCogEavesDist_eq_sub witnessConfig_assumptions k m, cogEavesEstDist_def]
  fin_cases k <;> fin_cases m <;> dsimp [witnessConfig] <;>
    exact le_dist_sub_of_sq (d := 20) (by norm_num) (by norm_num)

private lemma witnessConfig_cogDen_le (k : Fin 3) :
    witnessConfig.refGain * witnessConfig.eavesPower *
        ∑ m : Fin 2, (worstCogEavesDist witnessConfig k m) ^ (-witnessConfig.pathLossExp) +
      witnessConfig.noisePower ≤ 6 / 5 := by
  have hsum : ∑ m : Fin 2, (worstCogEavesDist witnessConfig k m) ^ (-witnessConfig.pathLossExp) ≤
      2 := by
    have hterm : ∀ m : Fin 2,
        (worstCogEavesDist witnessConfig k m) ^ (-witnessConfig.pathLossExp) ≤ 1 := by
      intro m
      have h1 : 1 ≤ worstCogEavesDist witnessConfig k m :=
        witnessConfig_worstCogEavesDist_ge_one k m
      have hexp : (-witnessConfig.pathLossExp) ≤ 0 := by norm_num [witnessConfig]
      exact Real.rpow_le_one_of_one_le_of_nonpos h1 hexp
    calc
      ∑ m : Fin 2, (worstCogEavesDist witnessConfig k m) ^ (-witnessConfig.pathLossExp)
        ≤ ∑ _m : Fin 2, (1 : ℝ) := sum_le_sum fun m _ ↦ hterm m
      _ = 2 := by simp
  have hβ : witnessConfig.refGain = 1 := rfl
  have hPE : witnessConfig.eavesPower = 1 / 10 := rfl
  have hσ : witnessConfig.noisePower = 1 := rfl
  rw [hβ, hPE, hσ]
  linarith

private lemma witnessConfig_cogTerm_ge (n : Fin 2) (k : Fin 3)
    (hdist : uavNodeDist witnessTraj₀ n (witnessConfig.cogUserPos k) = 0) :
    (10 : ℝ) / 3 ≤
      losChannelGain witnessConfig.refGain witnessConfig.altitude
          (uavNodeDist witnessTraj₀ n (witnessConfig.cogUserPos k)) /
        (witnessConfig.refGain * witnessConfig.eavesPower *
            ∑ m : Fin 2, (worstCogEavesDist witnessConfig k m) ^ (-witnessConfig.pathLossExp) +
          witnessConfig.noisePower) := by
  have hgain : losChannelGain witnessConfig.refGain witnessConfig.altitude
      (uavNodeDist witnessTraj₀ n (witnessConfig.cogUserPos k)) = 4 := by
    rw [hdist, losChannelGain_def]
    norm_num [witnessConfig]
  have hden := witnessConfig_cogDen_le k
  have hA : 0 ≤ witnessConfig.refGain * witnessConfig.eavesPower *
      ∑ m : Fin 2, (worstCogEavesDist witnessConfig k m) ^ (-witnessConfig.pathLossExp) :=
    mul_nonneg (mul_nonneg witnessConfig_assumptions.refGain_pos.le
      witnessConfig_assumptions.eavesPower_nonneg)
      (sum_nonneg fun m _ ↦
        Real.rpow_nonneg (worstCogEavesDist_pos witnessConfig_assumptions k m).le _)
  have hden_pos : 0 < witnessConfig.refGain * witnessConfig.eavesPower *
      ∑ m : Fin 2, (worstCogEavesDist witnessConfig k m) ^ (-witnessConfig.pathLossExp) +
      witnessConfig.noisePower := by
    linarith [witnessConfig_assumptions.noisePower_pos]
  rw [hgain, le_div_iff₀ hden_pos]
  linarith

private lemma witnessConfig_powerGainCoeff_bounds (n : Fin 2) :
    10 / 3 ≤ powerGainCoeff witnessConfig witnessTraj₀ n ∧
      powerGainCoeff witnessConfig witnessTraj₀ n ≤ 12 := by
  rw [powerGainCoeff_def]
  have hterm_nonneg : ∀ k : Fin 3,
      0 ≤ losChannelGain witnessConfig.refGain witnessConfig.altitude
          (uavNodeDist witnessTraj₀ n (witnessConfig.cogUserPos k)) /
        (witnessConfig.refGain * witnessConfig.eavesPower *
            ∑ m : Fin 2, (worstCogEavesDist witnessConfig k m) ^ (-witnessConfig.pathLossExp) +
          witnessConfig.noisePower) := by
    intro k
    have hnum := (losChannelGain_pos witnessConfig_assumptions.refGain_pos
      witnessConfig_assumptions.altitude_pos
      (d := uavNodeDist witnessTraj₀ n (witnessConfig.cogUserPos k))).le
    have hA : 0 ≤ witnessConfig.refGain * witnessConfig.eavesPower *
        ∑ m : Fin 2, (worstCogEavesDist witnessConfig k m) ^ (-witnessConfig.pathLossExp) :=
      mul_nonneg (mul_nonneg witnessConfig_assumptions.refGain_pos.le
        witnessConfig_assumptions.eavesPower_nonneg)
        (sum_nonneg fun m _ ↦
          Real.rpow_nonneg (worstCogEavesDist_pos witnessConfig_assumptions k m).le _)
    exact div_nonneg hnum (by linarith [witnessConfig_assumptions.noisePower_pos])
  have hterm_le : ∀ k : Fin 3,
      losChannelGain witnessConfig.refGain witnessConfig.altitude
          (uavNodeDist witnessTraj₀ n (witnessConfig.cogUserPos k)) /
        (witnessConfig.refGain * witnessConfig.eavesPower *
            ∑ m : Fin 2, (worstCogEavesDist witnessConfig k m) ^ (-witnessConfig.pathLossExp) +
          witnessConfig.noisePower) ≤ 4 := by
    intro k
    have hgain : losChannelGain witnessConfig.refGain witnessConfig.altitude
        (uavNodeDist witnessTraj₀ n (witnessConfig.cogUserPos k)) ≤ 4 := by
      have h := losChannelGain_le_div_sq witnessConfig_assumptions.refGain_pos
        witnessConfig_assumptions.altitude_pos
        (d := uavNodeDist witnessTraj₀ n (witnessConfig.cogUserPos k))
      have hval : witnessConfig.refGain / witnessConfig.altitude ^ 2 = 4 := by
        norm_num [witnessConfig]
      linarith
    have hA : 0 ≤ witnessConfig.refGain * witnessConfig.eavesPower *
        ∑ m : Fin 2, (worstCogEavesDist witnessConfig k m) ^ (-witnessConfig.pathLossExp) :=
      mul_nonneg (mul_nonneg witnessConfig_assumptions.refGain_pos.le
        witnessConfig_assumptions.eavesPower_nonneg)
        (sum_nonneg fun m _ ↦
          Real.rpow_nonneg (worstCogEavesDist_pos witnessConfig_assumptions k m).le _)
    have hden : 1 ≤ witnessConfig.refGain * witnessConfig.eavesPower *
        ∑ m : Fin 2, (worstCogEavesDist witnessConfig k m) ^ (-witnessConfig.pathLossExp) +
        witnessConfig.noisePower := by
      have hσ : witnessConfig.noisePower = 1 := rfl
      linarith
    exact div_le_of_le_mul₀ (by linarith) (by norm_num) (by linarith)
  have hupper : (∑ k : Fin 3,
      losChannelGain witnessConfig.refGain witnessConfig.altitude
          (uavNodeDist witnessTraj₀ n (witnessConfig.cogUserPos k)) /
        (witnessConfig.refGain * witnessConfig.eavesPower *
            ∑ m : Fin 2, (worstCogEavesDist witnessConfig k m) ^ (-witnessConfig.pathLossExp) +
          witnessConfig.noisePower)) ≤ 12 := by
    calc
      ∑ k : Fin 3, _ ≤ ∑ _k : Fin 3, (4 : ℝ) := sum_le_sum fun k _ ↦ hterm_le k
      _ = 12 := by norm_num
  have hlower : 10 / 3 ≤ ∑ k : Fin 3,
      losChannelGain witnessConfig.refGain witnessConfig.altitude
          (uavNodeDist witnessTraj₀ n (witnessConfig.cogUserPos k)) /
        (witnessConfig.refGain * witnessConfig.eavesPower *
            ∑ m : Fin 2, (worstCogEavesDist witnessConfig k m) ^ (-witnessConfig.pathLossExp) +
          witnessConfig.noisePower) := by
    fin_cases n
    · have h0 := witnessConfig_cogTerm_ge 0 0
        (by simp [uavNodeDist_def, witnessTraj₀, witnessConfig])
      exact h0.trans (single_le_sum (fun k _ ↦ hterm_nonneg k) (mem_univ 0))
    · have h2 := witnessConfig_cogTerm_ge 1 2
        (by simp [uavNodeDist_def, witnessTraj₀, witnessConfig])
      exact h2.trans (single_le_sum (fun k _ ↦ hterm_nonneg k) (mem_univ 2))
  exact ⟨hlower, hupper⟩

private lemma witnessConfig_eavesGainCoeff_le (n : Fin 2) :
    eavesGainCoeff witnessConfig witnessTraj₀ n ≤ 1 / 50 := by
  rw [eavesGainCoeff_def]
  have hterm : ∀ m : Fin 2,
      worstUavEavesGain witnessConfig witnessTraj₀ n m / witnessConfig.noisePower ≤ 1 / 100 := by
    intro m
    rw [worstUavEavesGain_def, losChannelGain_def]
    have hd_ge : 20 ≤ uavEavesEstDist witnessConfig witnessTraj₀ n m := by
      rw [uavEavesEstDist_def]
      fin_cases n <;> fin_cases m <;> dsimp [witnessTraj₀, witnessConfig] <;>
        exact le_dist_mkPlanarPoint_of_sq_le (by norm_num)
    have hr_le : witnessConfig.eavesRadius m ≤ 2 := by
      fin_cases m <;> dsimp [witnessConfig] <;> norm_num
    have hdiff : 10 ≤ uavEavesEstDist witnessConfig witnessTraj₀ n m -
        witnessConfig.eavesRadius m := by
      linarith
    have hden : 100 ≤ (uavEavesEstDist witnessConfig witnessTraj₀ n m -
        witnessConfig.eavesRadius m) ^ 2 + witnessConfig.altitude ^ 2 := by
      have hsq : (10 : ℝ) ^ 2 ≤ (uavEavesEstDist witnessConfig witnessTraj₀ n m -
          witnessConfig.eavesRadius m) ^ 2 :=
        sq_le_sq' (by linarith) hdiff
      linarith [sq_nonneg witnessConfig.altitude]
    have hgain : witnessConfig.refGain / ((uavEavesEstDist witnessConfig witnessTraj₀ n m -
        witnessConfig.eavesRadius m) ^ 2 + witnessConfig.altitude ^ 2) ≤ 1 / 100 := by
      have hβ : witnessConfig.refGain = 1 := rfl
      rw [hβ]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hden
    have hσ : witnessConfig.noisePower = 1 := rfl
    rw [hσ, div_one]
    exact hgain
  calc
    ∑ m : Fin 2, worstUavEavesGain witnessConfig witnessTraj₀ n m / witnessConfig.noisePower
      ≤ ∑ _m : Fin 2, (1 / 100 : ℝ) := sum_le_sum fun m _ ↦ hterm m
    _ = 1 / 50 := by norm_num

private lemma witnessConfig_primInterf_le (P : PowerAllocation 2)
    (hP : ∀ n : Fin 2, 0 ≤ P.power n ∧ P.power n ≤ 2) :
    ∀ r : Fin 1,
      (∑ n : Fin 2, worstPrimInterference witnessConfig P witnessTraj₀ n r) / (2 : ℝ) ≤
        witnessConfig.itThreshold r := by
  intro r
  fin_cases r
  dsimp
  have hslot : ∀ n : Fin 2, worstPrimInterference witnessConfig P witnessTraj₀ n 0 ≤ 1 := by
    intro n
    rw [worstPrimInterference_def, losChannelGain_def]
    have hd_ge : 10 ≤ uavNodeDist witnessTraj₀ n (witnessConfig.primUserPos 0) := by
      rw [uavNodeDist_def]
      fin_cases n <;> dsimp [witnessTraj₀, witnessConfig] <;>
        exact le_dist_mkPlanarPoint_of_sq_le (by norm_num)
    have hden_ge : 100 ≤ (uavNodeDist witnessTraj₀ n (witnessConfig.primUserPos 0)) ^ 2 +
        witnessConfig.altitude ^ 2 := by
      have hsq : (10 : ℝ) ^ 2 ≤ (uavNodeDist witnessTraj₀ n (witnessConfig.primUserPos 0)) ^ 2 :=
        sq_le_sq' (by linarith) hd_ge
      linarith [sq_nonneg witnessConfig.altitude]
    have hgain_le : witnessConfig.refGain /
        ((uavNodeDist witnessTraj₀ n (witnessConfig.primUserPos 0)) ^ 2 +
          witnessConfig.altitude ^ 2) ≤ 1 / 100 := by
      have hβ : witnessConfig.refGain = 1 := rfl
      rw [hβ]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hden_ge
    have huav : P.power n * (witnessConfig.refGain /
        ((uavNodeDist witnessTraj₀ n (witnessConfig.primUserPos 0)) ^ 2 +
          witnessConfig.altitude ^ 2)) ≤ 2 / 100 := by
      have hgain_nonneg : 0 ≤ witnessConfig.refGain /
          ((uavNodeDist witnessTraj₀ n (witnessConfig.primUserPos 0)) ^ 2 +
            witnessConfig.altitude ^ 2) :=
        div_nonneg witnessConfig_assumptions.refGain_pos.le (by positivity)
      calc
        P.power n * _ ≤ 2 * (1 / 100) :=
          mul_le_mul (hP n).2 hgain_le hgain_nonneg (by norm_num)
        _ = 2 / 100 := by norm_num
    have heaves_term : ∀ m : Fin 2,
        witnessConfig.refGain / (worstPrimEavesDist witnessConfig 0 m) ^ witnessConfig.pathLossExp ≤
          1 := by
      intro m
      have hd1 : 1 ≤ worstPrimEavesDist witnessConfig 0 m := by
        rw [worstPrimEavesDist_eq_sub witnessConfig_assumptions 0 m, primEavesEstDist_def]
        fin_cases m <;> dsimp [witnessConfig] <;>
          exact le_dist_sub_of_sq (d := 30) (by norm_num) (by norm_num)
      have hrpow : 1 ≤ (worstPrimEavesDist witnessConfig 0 m) ^ witnessConfig.pathLossExp :=
        Real.one_le_rpow hd1 (by norm_num [witnessConfig])
      have hβ : witnessConfig.refGain = 1 := rfl
      rw [hβ]
      exact div_le_one_of_le₀ hrpow (by linarith)
    have heaves : witnessConfig.eavesPower *
        ∑ m : Fin 2, witnessConfig.refGain /
          (worstPrimEavesDist witnessConfig 0 m) ^ witnessConfig.pathLossExp ≤ 1 / 5 := by
      have hsum : ∑ m : Fin 2, witnessConfig.refGain /
          (worstPrimEavesDist witnessConfig 0 m) ^ witnessConfig.pathLossExp ≤ 2 := by
        calc
          ∑ m : Fin 2, _ ≤ ∑ _m : Fin 2, (1 : ℝ) := sum_le_sum fun m _ ↦ heaves_term m
          _ = 2 := by simp
      have hPE : witnessConfig.eavesPower = 1 / 10 := rfl
      rw [hPE]
      linarith
    linarith
  have hsum : ∑ n : Fin 2, worstPrimInterference witnessConfig P witnessTraj₀ n 0 ≤ 2 := by
    calc
      ∑ n : Fin 2, worstPrimInterference witnessConfig P witnessTraj₀ n 0
        ≤ ∑ _n : Fin 2, (1 : ℝ) := sum_le_sum fun n _ ↦ hslot n
      _ = 2 := by simp
  have hit : witnessConfig.itThreshold 0 = 1 := rfl
  rw [hit]
  linarith

private lemma witnessPower₀_slot_rate_gt_two (n : Fin 2) :
    2 < powerSubSecrecyRate witnessConfig witnessPower₀ witnessTraj₀ n := by
  rw [powerSubSecrecyRate_def]
  have hP0 : witnessPower₀.power n = 1 := by fin_cases n <;> rfl
  rw [hP0, mul_one, mul_one]
  have hA := (witnessConfig_powerGainCoeff_bounds n).1
  have hB := witnessConfig_eavesGainCoeff_le n
  have hB_nonneg := eavesGainCoeff_nonneg witnessConfig_assumptions witnessTraj₀ n
  have h1 : Real.logb 2 (13 / 3) ≤ Real.logb 2 (1 + powerGainCoeff witnessConfig witnessTraj₀ n) :=
    (Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr (by linarith)
  have h2 : Real.logb 2 (1 + eavesGainCoeff witnessConfig witnessTraj₀ n) ≤ Real.logb 2 (51 / 50) :=
    (Real.logb_le_logb (by norm_num) (by linarith) (by norm_num)).mpr (by linarith)
  have hdiff : 2 < Real.logb 2 (13 / 3) - Real.logb 2 (51 / 50) := by
    rw [← Real.logb_div (by norm_num) (by norm_num)]
    exact two_lt_logb_two (by norm_num)
  linarith

/-- Proof that `(witnessPower₀, witnessTraj₀)` is feasible for `\mathcal{P}_1` under
`witnessConfig`. -/
theorem witnessPair₀_feasible :
    IsP1Feasible witnessConfig witnessPower₀ witnessTraj₀ := by
  have hpow : ∀ n : Fin 2, 0 ≤ witnessPower₀.power n ∧
      witnessPower₀.power n ≤ witnessConfig.maxUavPower := by
    intro n
    fin_cases n <;> dsimp [witnessPower₀, witnessConfig] <;> norm_num
  have hit : ∀ r : Fin 1,
      (∑ n : Fin 2, worstPrimInterference witnessConfig witnessPower₀ witnessTraj₀ n r) / (2 : ℝ) ≤
        witnessConfig.itThreshold r :=
    witnessConfig_primInterf_le witnessPower₀ fun n ↦ by
      fin_cases n <;> dsimp [witnessPower₀] <;> norm_num
  have hsec_gt : ∀ n : Fin 2, 2 < secrecyRate witnessConfig witnessPower₀ witnessTraj₀ n := by
    intro n
    rw [secrecyRate_def, ← powerSubSecrecyRate_eq]
    exact lt_of_lt_of_le (witnessPower₀_slot_rate_gt_two n) (le_max_right _ _)
  have hsum_gt : 4 < ∑ n : Fin 2, secrecyRate witnessConfig witnessPower₀ witnessTraj₀ n := by
    rw [Fin.sum_univ_two]
    linarith [hsec_gt 0, hsec_gt 1]
  have hPsum : ∑ n : Fin 2, witnessPower₀.power n = 2 := by
    rw [Fin.sum_univ_two]
    norm_num [witnessPower₀]
  have hsee : witnessConfig.seeThreshold ≤
      secrecyEnergyEfficiency witnessConfig witnessPower₀ witnessTraj₀ := by
    rw [secrecyEnergyEfficiency_def, hPsum]
    have hΨ : witnessConfig.seeThreshold = 1 := rfl
    rw [hΨ]
    linarith
  exact ⟨hsee, hpow, hit, witnessTraj₀_feasible⟩

private lemma witnessPower₁_taylor_strict_step (n : Fin 2) :
    powerSubTaylorRate witnessConfig witnessTraj₀ witnessPower₀ witnessPower₀ n <
      powerSubTaylorRate witnessConfig witnessTraj₀ witnessPower₀ witnessPower₁ n := by
  rw [powerSubTaylorRate_def, powerSubTaylorRate_def]
  have hP0 : witnessPower₀.power n = 1 := by fin_cases n <;> rfl
  have hP1 : witnessPower₁.power n = 2 := by fin_cases n <;> rfl
  rw [hP0, hP1, mul_one, sub_self, mul_zero, sub_zero]
  have hA_lo := (witnessConfig_powerGainCoeff_bounds n).1
  have hA_hi := (witnessConfig_powerGainCoeff_bounds n).2
  have hB_hi := witnessConfig_eavesGainCoeff_le n
  have hB_lo := eavesGainCoeff_nonneg witnessConfig_assumptions witnessTraj₀ n
  set A := powerGainCoeff witnessConfig witnessTraj₀ n
  set B := eavesGainCoeff witnessConfig witnessTraj₀ n
  have h1A : 0 < 1 + A := by linarith
  have h2A : 0 < 1 + A * 2 := by linarith
  have hratio_ge : 49 / 39 ≤ (1 + A * 2) / (1 + A) := by
    rw [le_div_iff₀ h1A]
    nlinarith
  have hlog_ge : 10 / 49 ≤ Real.log ((1 + A * 2) / (1 + A)) := by
    have hlog1 := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < (1 + A * 2) / (1 + A))
    have hinv : ((1 + A * 2) / (1 + A))⁻¹ ≤ 39 / 49 :=
      inv_le_of_inv_le₀ (by norm_num) (by simpa using hratio_ge)
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB_term : B / (Real.log 2 * (1 + B * 1)) * (2 - 1) ≤ (1 / 50) / Real.log 2 := by
    have h1 : B / (Real.log 2 * (1 + B * 1)) * (2 - 1) = (B / (1 + B)) / Real.log 2 := by
      calc
        B / (Real.log 2 * (1 + B * 1)) * (2 - 1)
          = B / ((1 + B) * Real.log 2) := by ring
        _ = (B / (1 + B)) / Real.log 2 := by rw [div_div]
    rw [h1]
    have hB_div : B / (1 + B) ≤ 1 / 50 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    exact div_le_div_of_nonneg_right hB_div hlog2_pos.le
  have hlogb_diff : (10 / 49) / Real.log 2 ≤ Real.logb 2 (1 + A * 2) - Real.logb 2 (1 + A) := by
    rw [← Real.logb_div h2A.ne' h1A.ne']
    simp only [Real.logb]
    exact div_le_div_of_nonneg_right hlog_ge hlog2_pos.le
  have hstrict : (1 / 50 : ℝ) / Real.log 2 < (10 / 49) / Real.log 2 :=
    div_lt_div_of_pos_right (by norm_num) hlog2_pos
  linarith

/-- Proof that `(witnessPower₀, witnessTraj₀) ↦ (witnessPower₁, witnessTraj₀)` is a valid
Algorithm 1 iteration achieving strictly higher time-averaged secrecy rate, witnessing the joint
non-vacuity of `IsP1Feasible`, `IsAlgorithm1Step`, `algorithm1Step_mono`, `algorithm1_converges`,
and `benchmark_domination` on a non-degenerate configuration. -/
theorem witnessAlgorithm1Step_strict :
    IsAlgorithm1Step witnessConfig witnessPower₀ witnessTraj₀ witnessPower₁ witnessTraj₀ ∧
      avgSecrecyRate witnessConfig witnessPower₀ witnessTraj₀ <
        avgSecrecyRate witnessConfig witnessPower₁ witnessTraj₀ := by
  have hzero0 : zeroNegSlots witnessConfig witnessPower₀ witnessTraj₀ = witnessPower₀ := by
    ext n
    have hn : 0 ≤ powerSubSecrecyRate witnessConfig witnessPower₀ witnessTraj₀ n := by
      linarith [witnessPower₀_slot_rate_gt_two n]
    simp [hn]
  have hzero1 : zeroNegSlots witnessConfig witnessPower₁ witnessTraj₀ = witnessPower₁ := by
    ext n
    have hP0 : ∀ k : Fin 2, 0 ≤ witnessPower₀.power k := by
      intro k; fin_cases k <;> dsimp [witnessPower₀] <;> norm_num
    have hP1 : ∀ k : Fin 2, 0 ≤ witnessPower₁.power k := by
      intro k; fin_cases k <;> dsimp [witnessPower₁] <;> norm_num
    have ht0 : 2 < powerSubTaylorRate witnessConfig witnessTraj₀ witnessPower₀ witnessPower₀ n := by
      rw [powerSubTaylorRate_self]
      exact witnessPower₀_slot_rate_gt_two n
    have ht1 : powerSubTaylorRate witnessConfig witnessTraj₀ witnessPower₀ witnessPower₀ n <
        powerSubTaylorRate witnessConfig witnessTraj₀ witnessPower₀ witnessPower₁ n :=
      witnessPower₁_taylor_strict_step n
    have hrate1 : 0 ≤ powerSubSecrecyRate witnessConfig witnessPower₁ witnessTraj₀ n := by
      have hle := powerSubTaylorRate_le witnessConfig_assumptions witnessTraj₀
        witnessPower₀ witnessPower₁ n (hP1 n) (hP0 n)
      linarith
    simp [hrate1]
  have hpow1 : ∀ n : Fin 2, 0 ≤ witnessPower₁.power n ∧
      witnessPower₁.power n ≤ witnessConfig.maxUavPower := by
    intro n
    fin_cases n <;> dsimp [witnessPower₁, witnessConfig] <;> norm_num
  have hit1 : ∀ r : Fin 1,
      (∑ n : Fin 2, worstPrimInterference witnessConfig witnessPower₁ witnessTraj₀ n r) / (2 : ℝ) ≤
        witnessConfig.itThreshold r :=
    witnessConfig_primInterf_le witnessPower₁ fun n ↦ by
      fin_cases n <;> dsimp [witnessPower₁] <;> norm_num
  have hstep0 := witnessPower₁_taylor_strict_step 0
  have hstep1 := witnessPower₁_taylor_strict_step 1
  have hsum_strict :
      ∑ n : Fin 2, powerSubTaylorRate witnessConfig witnessTraj₀ witnessPower₀ witnessPower₀ n <
        ∑ n : Fin 2,
          powerSubTaylorRate witnessConfig witnessTraj₀ witnessPower₀ witnessPower₁ n := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    linarith
  have hsee12 : witnessConfig.seeThreshold * (∑ n : Fin 2, witnessPower₁.power n) ≤
      ∑ n : Fin 2, powerSubTaylorRate witnessConfig witnessTraj₀ witnessPower₀ witnessPower₁ n := by
    have ht0 := witnessPower₁_taylor_strict_step 0
    have ht1 := witnessPower₁_taylor_strict_step 1
    rw [powerSubTaylorRate_self] at ht0 ht1
    have hs0 := witnessPower₀_slot_rate_gt_two 0
    have hs1 := witnessPower₀_slot_rate_gt_two 1
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have hP1sum : witnessPower₁.power 0 + witnessPower₁.power 1 = 4 := by
      norm_num [witnessPower₁]
    have hΨ : witnessConfig.seeThreshold = 1 := rfl
    rw [hΨ, hP1sum]
    linarith
  have h12 : IsP12Feasible witnessConfig witnessTraj₀ witnessPower₀ witnessPower₁ :=
    ⟨hsee12, hpow1, hit1⟩
  have hpowStep : IsPowerUpdateStep witnessConfig witnessPower₀ witnessTraj₀ witnessPower₁ := by
    refine ⟨witnessPower₁, ?_, ?_, hzero1.symm⟩
    · simpa [hzero0] using h12
    · simpa [hzero0] using hsum_strict.le
  have h21Mid : IsP21Feasible witnessConfig witnessPower₁ witnessTraj₀ :=
    (powerUpdateStep_mono witnessConfig_assumptions witnessPair₀_feasible hpowStep).2.2
  obtain ⟨h22Self, _⟩ := isP22Feasible_self witnessConfig_assumptions
    (fun n ↦ (hpow1 n).1) h21Mid
  have htrajStep : IsTrajectoryUpdateStep witnessConfig witnessPower₁ witnessTraj₀ witnessTraj₀ :=
    ⟨_, _, _, h22Self, le_rfl⟩
  have hstep :
      IsAlgorithm1Step witnessConfig witnessPower₀ witnessTraj₀ witnessPower₁ witnessTraj₀ :=
    ⟨hpowStep, htrajStep⟩
  have hrate_lt : avgSecrecyRate witnessConfig witnessPower₀ witnessTraj₀ <
      avgSecrecyRate witnessConfig witnessPower₁ witnessTraj₀ := by
    rw [avgSecrecyRate_def, avgSecrecyRate_def]
    have hsec0 : ∑ n : Fin 2, secrecyRate witnessConfig witnessPower₀ witnessTraj₀ n =
        ∑ n : Fin 2,
          powerSubTaylorRate witnessConfig witnessTraj₀ witnessPower₀ witnessPower₀ n := by
      refine sum_congr rfl fun n _ ↦ ?_
      rw [powerSubTaylorRate_self, ← powerSubSecrecyRate_zeroNegSlots_eq_secrecyRate, hzero0]
    have hsec1 :
        (∑ n : Fin 2,
          powerSubTaylorRate witnessConfig witnessTraj₀ witnessPower₀ witnessPower₁ n) ≤
          ∑ n : Fin 2, secrecyRate witnessConfig witnessPower₁ witnessTraj₀ n := by
      refine sum_le_sum fun n _ ↦ ?_
      have h1 := powerSubTaylorRate_le witnessConfig_assumptions witnessTraj₀
        witnessPower₀ witnessPower₁ n (hpow1 n).1
        (by fin_cases n <;> dsimp [witnessPower₀] <;> norm_num)
      have h2 : powerSubSecrecyRate witnessConfig witnessPower₁ witnessTraj₀ n ≤
          secrecyRate witnessConfig witnessPower₁ witnessTraj₀ n := by
        rw [secrecyRate_def, ← powerSubSecrecyRate_eq]
        exact le_max_right _ _
      exact h1.trans h2
    have hsum_lt : ∑ n : Fin 2, secrecyRate witnessConfig witnessPower₀ witnessTraj₀ n <
        ∑ n : Fin 2, secrecyRate witnessConfig witnessPower₁ witnessTraj₀ n := by
      linarith
    exact div_lt_div_of_pos_right hsum_lt (by norm_num)
  exact ⟨hstep, hrate_lt⟩

/-- Strict positivity of `avgSecrecyRate`, `fpotOptimalRate`, `opftOptimalRate`, and
`jointOptimalRate` on `witnessConfig`. -/
theorem witness_positive_optimal_rates :
    0 < avgSecrecyRate witnessConfig witnessPower₀ witnessTraj₀ ∧
      0 < fpotOptimalRate witnessConfig witnessPower₀ ∧
      0 < opftOptimalRate witnessConfig witnessTraj₀ ∧
      0 < jointOptimalRate 2 witnessConfig := by
  have havg : 0 < avgSecrecyRate witnessConfig witnessPower₀ witnessTraj₀ := by
    rw [avgSecrecyRate_def]
    have h0 : 2 < secrecyRate witnessConfig witnessPower₀ witnessTraj₀ 0 := by
      rw [secrecyRate_def, ← powerSubSecrecyRate_eq]
      exact lt_of_lt_of_le (witnessPower₀_slot_rate_gt_two 0) (le_max_right _ _)
    have h1 := secrecyRate_nonneg witnessConfig witnessPower₀ witnessTraj₀ 1
    rw [Fin.sum_univ_two]
    positivity
  exact ⟨havg,
    havg.trans_le (fpft_le_fpot witnessConfig_assumptions witnessPair₀_feasible),
    havg.trans_le (fpft_le_opft witnessConfig_assumptions witnessPair₀_feasible),
    havg.trans_le (avgSecrecyRate_le_jointOptimalRate witnessConfig_assumptions
      witnessPair₀_feasible)⟩

/-! ### Part C: Counterexamples to Source Discrepancies in `arXiv:2310.13931v1` -/

/-- Counterexample configuration for Erratum 1 (missing G2G uncertainty-ball separation assumptions
`\hat{d}_{D_k E_m} > r_{E_m}` and `\hat{d}_{E_m U_r} > r_{E_m}` in Eqs. `\label{dDE}`, and
`\label{IR1}`). -/
noncomputable def separationCounterConfig : NetworkConfig 1 1 1 where
  altitude := 1
  refGain := 1
  noisePower := 1
  pathLossExp := 3
  maxUavPower := 1
  eavesPower := 1
  maxUavSpeed := 1
  slotDuration := 1
  seeThreshold := 0
  initPos := mkPlanarPoint 0 0
  finalPos := mkPlanarPoint 0 0
  cogUserPos := ![mkPlanarPoint 0 0]
  primUserPos := ![mkPlanarPoint 0 0]
  eavesEstPos := ![mkPlanarPoint 1 0]
  eavesRadius := ![3]
  itThreshold := ![1]

/-- Erratum 1: without the separation assumptions
`\hat{d}_{D_k E_m} > r_{E_m}` and `\hat{d}_{E_m U_r} > r_{E_m}`, a true eavesdropper location
inside the uncertainty ball `‖w_E - \hat{w}_E‖ ≤ r_E` violates both the G2G distance/channel
bound and the primary-interference upper bound
`expectedPrimInterference ≤ worstPrimInterference`. -/
theorem erratum_missing_eavesdropper_separation :
    let wTrue : Fin 1 → PlanarPoint := ![mkPlanarPoint (1 / 2) 0]
    let P : PowerAllocation 1 := ⟨![0]⟩
    let q : Trajectory 1 := ⟨![mkPlanarPoint 0 0, mkPlanarPoint 0 0]⟩
    let ξ : Fin 1 → Unit → ℝ := fun _ _ ↦ 1
    dist (separationCounterConfig.eavesEstPos 0) (wTrue 0) ≤
        separationCounterConfig.eavesRadius 0 ∧
      dist (separationCounterConfig.cogUserPos 0) (wTrue 0) <
        worstCogEavesDist separationCounterConfig 0 0 ∧
      worstCogEavesGain separationCounterConfig 0 0 1 <
        rayleighChannelGain separationCounterConfig.refGain separationCounterConfig.pathLossExp
          (dist (separationCounterConfig.cogUserPos 0) (wTrue 0)) 1 ∧
      worstPrimInterference separationCounterConfig P q 0 0 <
        expectedPrimInterference separationCounterConfig P q 0 wTrue
          (Measure.dirac ()) ξ 0 := by
  dsimp only
  have herr : dist (separationCounterConfig.eavesEstPos 0) (mkPlanarPoint (1 / 2) 0) ≤
      separationCounterConfig.eavesRadius 0 := by
    have he0 : separationCounterConfig.eavesEstPos 0 = mkPlanarPoint 1 0 := rfl
    have hr0 : separationCounterConfig.eavesRadius 0 = 3 := rfl
    rw [he0, hr0, dist_mkPlanarPoint_eq (1 / 2) (by norm_num) (by norm_num)]
    norm_num
  have hdistTrue : dist (separationCounterConfig.cogUserPos 0) (mkPlanarPoint (1 / 2) 0) =
      1 / 2 := by
    have hc0 : separationCounterConfig.cogUserPos 0 = mkPlanarPoint 0 0 := rfl
    rw [hc0]
    exact dist_mkPlanarPoint_eq (1 / 2) (by norm_num) (by norm_num)
  have hdistWC : worstCogEavesDist separationCounterConfig 0 0 = 2 := by
    rw [worstCogEavesDist_def, cogEavesEstDist_def]
    have hc0 : separationCounterConfig.cogUserPos 0 = mkPlanarPoint 0 0 := rfl
    have he0 : separationCounterConfig.eavesEstPos 0 = mkPlanarPoint 1 0 := rfl
    have hr0 : separationCounterConfig.eavesRadius 0 = 3 := rfl
    rw [hc0, he0, hr0, dist_mkPlanarPoint_eq 1 (by norm_num) (by norm_num)]
    norm_num
  have hdistPrimTrue :
      dist (separationCounterConfig.primUserPos 0) (mkPlanarPoint (1 / 2) 0) = 1 / 2 := by
    have hp0 : separationCounterConfig.primUserPos 0 = mkPlanarPoint 0 0 := rfl
    rw [hp0]
    exact dist_mkPlanarPoint_eq (1 / 2) (by norm_num) (by norm_num)
  have hdistPrimWC : worstPrimEavesDist separationCounterConfig 0 0 = 2 := by
    rw [worstPrimEavesDist_def, primEavesEstDist_def]
    have hp0 : separationCounterConfig.primUserPos 0 = mkPlanarPoint 0 0 := rfl
    have he0 : separationCounterConfig.eavesEstPos 0 = mkPlanarPoint 1 0 := rfl
    have hr0 : separationCounterConfig.eavesRadius 0 = 3 := rfl
    rw [hp0, he0, hr0, dist_mkPlanarPoint_eq 1 (by norm_num) (by norm_num)]
    norm_num
  have hgain_lt : worstCogEavesGain separationCounterConfig 0 0 1 <
      rayleighChannelGain separationCounterConfig.refGain separationCounterConfig.pathLossExp
        (dist (separationCounterConfig.cogUserPos 0) (mkPlanarPoint (1 / 2) 0)) 1 := by
    rw [worstCogEavesGain_def, rayleighChannelGain_def, rayleighChannelGain_def, hdistWC, hdistTrue]
    have hα : separationCounterConfig.pathLossExp = 3 := rfl
    have hβ : separationCounterConfig.refGain = 1 := rfl
    rw [hα, hβ]
    norm_num
  have hinterf_lt : worstPrimInterference separationCounterConfig ⟨![0]⟩
        ⟨![mkPlanarPoint 0 0, mkPlanarPoint 0 0]⟩ 0 0 <
      expectedPrimInterference separationCounterConfig ⟨![0]⟩
        ⟨![mkPlanarPoint 0 0, mkPlanarPoint 0 0]⟩ 0 ![mkPlanarPoint (1 / 2) 0]
        (Measure.dirac ()) (fun _ _ ↦ 1) 0 := by
    rw [worstPrimInterference_def, expectedPrimInterference_def]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, zero_mul, zero_add, integral_dirac,
      rayleighChannelGain_def, hdistPrimWC, hdistPrimTrue]
    have hα : separationCounterConfig.pathLossExp = 3 := rfl
    have hβ : separationCounterConfig.refGain = 1 := rfl
    have hPE : separationCounterConfig.eavesPower = 1 := rfl
    rw [hα, hβ, hPE]
    norm_num
  have hcog_apply : (![mkPlanarPoint (1 / 2) 0] : Fin 1 → PlanarPoint) 0 =
      mkPlanarPoint (1 / 2) 0 := rfl
  rw [hcog_apply]
  exact ⟨herr, by rw [hdistTrue, hdistWC]; norm_num, hgain_lt, hinterf_lt⟩

/-- Valid configuration for Erratum 2 (extraneous outer `\log_2` in line 1 of Eq. `\label{RSEC1}`).
-/
noncomputable def rsec1CounterConfig : NetworkConfig 1 1 1 where
  altitude := 1
  refGain := 1
  noisePower := 1
  pathLossExp := 3
  maxUavPower := 2
  eavesPower := 0
  maxUavSpeed := 1
  slotDuration := 1
  seeThreshold := 0
  initPos := mkPlanarPoint 0 0
  finalPos := mkPlanarPoint 0 0
  cogUserPos := ![mkPlanarPoint 0 0]
  primUserPos := ![mkPlanarPoint 10 0]
  eavesEstPos := ![mkPlanarPoint 2 0]
  eavesRadius := ![0]
  itThreshold := ![1]

/-- Erratum 2 (`\label{RSEC1}`, line 454 vs line 455): on a valid `NetworkConfig` satisfying
`NetworkAssumptions`, at `P_S(0) = 5/3` where `R_S^L(0) - R_E(0) = 1`, the first display line
`max 0 (Real.logb 2 (R_S^L(0) - R_E(0)))` evaluates to `0`, whereas the second display line
`secrecyRate` evaluates to `1`. -/
theorem erratum_rsec1_outer_log2 :
    let P : PowerAllocation 1 := ⟨![5 / 3]⟩
    let q : Trajectory 1 := ⟨![mkPlanarPoint 0 0, mkPlanarPoint 0 0]⟩
    NetworkAssumptions rsec1CounterConfig ∧
      max 0 (Real.logb 2 (legitRateLower rsec1CounterConfig P q 0 -
        eavesRate rsec1CounterConfig P q 0)) = 0 ∧
      secrecyRate rsec1CounterConfig P q 0 = 1 := by
  have hassump : NetworkAssumptions rsec1CounterConfig := by
    refine ⟨by norm_num [rsec1CounterConfig], by norm_num [rsec1CounterConfig],
      by norm_num [rsec1CounterConfig], by norm_num [rsec1CounterConfig],
      by norm_num [rsec1CounterConfig], by norm_num [rsec1CounterConfig],
      by norm_num [rsec1CounterConfig], by norm_num [rsec1CounterConfig],
      by norm_num [rsec1CounterConfig], ?_, ?_, ?_, ?_⟩
    · intro m; fin_cases m; dsimp [rsec1CounterConfig]; norm_num
    · intro r; fin_cases r; dsimp [rsec1CounterConfig]; norm_num
    · intro k m; fin_cases k; fin_cases m; dsimp [rsec1CounterConfig]
      exact lt_dist_mkPlanarPoint_of_sq_lt (by norm_num)
    · intro r m; fin_cases r; fin_cases m; dsimp [rsec1CounterConfig]
      exact lt_dist_mkPlanarPoint_of_sq_lt (by norm_num)
  have hdiff : legitRateLower rsec1CounterConfig ⟨![5 / 3]⟩
        ⟨![mkPlanarPoint 0 0, mkPlanarPoint 0 0]⟩ 0 -
      eavesRate rsec1CounterConfig ⟨![5 / 3]⟩
        ⟨![mkPlanarPoint 0 0, mkPlanarPoint 0 0]⟩ 0 = 1 := by
    rw [legitRateLower_def, eavesRate_def]
    simp only [Fin.sum_univ_one, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, eavesSinr_def, worstUavEavesGain_def, uavEavesEstDist_def,
      uavNodeDist_def, losChannelGain_def, rsec1CounterConfig]
    have hd0 : dist (mkPlanarPoint 0 0) (mkPlanarPoint 0 0) = 0 :=
      dist_mkPlanarPoint_eq 0 (by norm_num) (by norm_num)
    have hd2 : dist (mkPlanarPoint 0 0) (mkPlanarPoint 2 0) = 2 :=
      dist_mkPlanarPoint_eq 2 (by norm_num) (by norm_num)
    rw [hd0, hd2]
    norm_num
    rw [← Real.logb_div (by norm_num) (by norm_num)]
    norm_num
  have hline1 : max 0 (Real.logb 2 (legitRateLower rsec1CounterConfig ⟨![5 / 3]⟩
        ⟨![mkPlanarPoint 0 0, mkPlanarPoint 0 0]⟩ 0 -
      eavesRate rsec1CounterConfig ⟨![5 / 3]⟩
        ⟨![mkPlanarPoint 0 0, mkPlanarPoint 0 0]⟩ 0)) = 0 := by
    rw [hdiff, Real.logb_one, max_self]
  have hline2 : secrecyRate rsec1CounterConfig ⟨![5 / 3]⟩
      ⟨![mkPlanarPoint 0 0, mkPlanarPoint 0 0]⟩ 0 = 1 := by
    rw [secrecyRate_def, hdiff]
    norm_num
  exact ⟨hassump, hline1, hline2⟩

/-- Erratum 3 (`\label{P1e}`, line 500): under the literal lowercase slot-index condition
`∀ n, q_S(n) = q_S^F`, no trajectory over 10 slots can satisfy the initial/final/speed bounds on
Table III Scenario 1 (where `‖q_S^F - q_S^I‖ = 400 > 60 = V_S^{max} δ_t`), whereas the repaired
terminal boundary condition `q_S(N) = q_S^F` is inhabited by `tableIIIScenario1Trajectory`. -/
theorem erratum_terminal_slot_index :
    ¬ (∃ q : Trajectory 10,
        q.pos 0 = tableIIIScenario1Config.initPos ∧
        (∀ n : Fin 10, q.pos n.succ = tableIIIScenario1Config.finalPos) ∧
        (∀ n : Fin 10, dist (q.pos n.succ) (q.pos n.castSucc) ≤
          tableIIIScenario1Config.maxUavSpeed * tableIIIScenario1Config.slotDuration)) ∧
      IsTrajectoryFeasible tableIIIScenario1Config tableIIIScenario1Trajectory := by
  refine ⟨?_, tableIIIScenario1Trajectory_feasible⟩
  rintro ⟨q, hinit, hfin, hspd⟩
  have h0 : q.pos (0 : Fin 10).castSucc = mkPlanarPoint (-300) (-200) := by
    simpa [tableIIIScenario1Config] using hinit
  have h1 : q.pos (0 : Fin 10).succ = mkPlanarPoint 100 (-200) := by
    simpa [tableIIIScenario1Config] using hfin 0
  have hs := hspd 0
  rw [h1, h0, dist_mkPlanarPoint_eq 400 (by norm_num) (by norm_num)] at hs
  norm_num [tableIIIScenario1Config] at hs

/-- Algebraic identity and non-concavity counterexample for Erratum 4
(Eqs. (24), (26), (27e), (27f)): evaluating the quadratic inner-product term at `q` instead of
`qPrev` yields `‖q - w‖ ^ 2 + ‖q - qPrev‖ ^ 2 ≥ ‖q - w‖ ^ 2` (an upper bound rather than a lower
bound) and produces a strictly convex, non-concave function of `q`. -/
theorem erratum_p22_quadratic_gradient_and_convexity :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q qPrev w : E),
      ‖qPrev - w‖ ^ 2 + 2 * inner ℝ (q - w) (q - qPrev) =
        ‖q - w‖ ^ 2 + ‖q - qPrev‖ ^ 2) ∧
    (let f : PlanarPoint → ℝ := fun q ↦
      ‖mkPlanarPoint 0 0 - mkPlanarPoint 0 0‖ ^ 2 +
        2 * inner ℝ (q - mkPlanarPoint 0 0) (q - mkPlanarPoint 0 0)
    f ((1 / 2 : ℝ) • mkPlanarPoint (-1) 0 + (1 / 2 : ℝ) • mkPlanarPoint 1 0) <
      (1 / 2 : ℝ) * f (mkPlanarPoint (-1) 0) + (1 / 2 : ℝ) * f (mkPlanarPoint 1 0)) := by
  refine ⟨?_, ?_⟩
  · intro E _ _ q qPrev w
    have hsplit : qPrev - w = (q - w) - (q - qPrev) := by abel
    rw [hsplit, norm_sub_sq_real]
    ring
  · dsimp only
    have hmid : (1 / 2 : ℝ) • mkPlanarPoint (-1) 0 + (1 / 2 : ℝ) • mkPlanarPoint 1 0 =
        mkPlanarPoint 0 0 := by
      ext i
      fin_cases i <;> simp [mkPlanarPoint]
    have hsub0 : mkPlanarPoint 0 0 - mkPlanarPoint 0 0 = mkPlanarPoint 0 0 := by
      rw [mkPlanarPoint_sub]
      norm_num
    have hsubL : mkPlanarPoint (-1) 0 - mkPlanarPoint 0 0 = mkPlanarPoint (-1) 0 := by
      rw [mkPlanarPoint_sub]
      norm_num
    have hsubR : mkPlanarPoint 1 0 - mkPlanarPoint 0 0 = mkPlanarPoint 1 0 := by
      rw [mkPlanarPoint_sub]
      norm_num
    rw [hmid, hsub0, hsubL, hsubR, inner_mkPlanarPoint, inner_mkPlanarPoint, inner_mkPlanarPoint]
    linarith

/-- Unguarded slack counterexample for Erratum 4 (Eqs. (24), (27e), (27f)): omitting strict
positivity `0 < \tilde{\xi}_m(n)` allows negative slack values `\tilde{\xi}_0(0) = -2 / 3 < 0`
that satisfy `\tilde{\xi}_0(0) ≤ eavesSlackSurrogate` while violating
`trajSubTaylorRate ≤ trajSubSecrecyRate`. -/
theorem erratum_p22_unguarded_slack :
    let ζTilde : Fin 2 → Fin 3 → ℝ := fun n k ↦ trajCogSlackPoint witnessConfig witnessTraj₀ n k
    let ξTilde : Fin 2 → Fin 2 → ℝ := fun n m ↦ if n = 0 ∧ m = 0 then (-2 / 3) else 1
    ξTilde 0 0 ≤ eavesSlackSurrogate witnessConfig witnessTraj₀ witnessTraj₀ 0 0 ∧
      trajSubSecrecyRate witnessConfig witnessPower₀ witnessTraj₀ 0 <
        trajSubTaylorRate witnessConfig witnessPower₀ witnessTraj₀ ζTilde ξTilde 0 := by
  dsimp only
  have hsurr_pos : 0 < eavesSlackSurrogate witnessConfig witnessTraj₀ witnessTraj₀ 0 0 := by
    rw [eavesSlackSurrogate_self]
    have hH : 0 < witnessConfig.altitude ^ 2 := sq_pos_of_pos witnessConfig_assumptions.altitude_pos
    linarith [sq_nonneg (uavEavesEstDist witnessConfig witnessTraj₀ 0 0 -
      witnessConfig.eavesRadius 0)]
  have hle : (if (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 0 then (-2 / 3 : ℝ) else 1) ≤
      eavesSlackSurrogate witnessConfig witnessTraj₀ witnessTraj₀ 0 0 := by
    simp only [and_self, ↓reduceIte]
    linarith
  have hrate_viol :
      trajSubSecrecyRate witnessConfig witnessPower₀ witnessTraj₀ 0 <
        trajSubTaylorRate witnessConfig witnessPower₀ witnessTraj₀
          (fun n k ↦ trajCogSlackPoint witnessConfig witnessTraj₀ n k)
          (fun n m ↦ if n = 0 ∧ m = 0 then (-2 / 3) else 1) 0 := by
    rw [trajSubTaylorRate_def, trajSubSecrecyRate_eq witnessConfig_assumptions]
    have hsum0 : (∑ k : Fin 3,
        (trajSubCogWeight witnessConfig witnessPower₀ 0 k /
            (trajCogSlackPoint witnessConfig witnessTraj₀ 0 k) ^ 2) *
          (trajCogSlackPoint witnessConfig witnessTraj₀ 0 k -
            trajCogSlackPoint witnessConfig witnessTraj₀ 0 k)) = 0 :=
      sum_eq_zero fun k _ ↦ by rw [sub_self, mul_zero]
    rw [hsum0, zero_div, sub_zero]
    have hcog_eq : Real.logb 2 (1 + ∑ k : Fin 3,
          trajSubCogWeight witnessConfig witnessPower₀ 0 k /
            trajCogSlackPoint witnessConfig witnessTraj₀ 0 k) =
        legitRateLower witnessConfig witnessPower₀ witnessTraj₀ 0 := by
      rw [legitRateLower_def]
      congr 2
      refine sum_congr rfl fun k _ ↦ ?_
      rw [trajSubCogWeight_def, trajCogSlackPoint_def, losChannelGain_def]
      have hβ : witnessConfig.refGain = 1 := rfl
      rw [hβ]
      field_simp
    rw [hcog_eq]
    have heaves_pos : 0 < eavesRate witnessConfig witnessPower₀ witnessTraj₀ 0 := by
      rw [eavesRate_def]
      refine Real.logb_pos (by norm_num) ?_
      have h0 : 0 < eavesSinr witnessConfig witnessPower₀ witnessTraj₀ 0 0 := by
        rw [eavesSinr_def, worstUavEavesGain_def]
        exact div_pos (mul_pos (by norm_num [witnessPower₀])
          (losChannelGain_pos witnessConfig_assumptions.refGain_pos
            witnessConfig_assumptions.altitude_pos
            (d := uavEavesEstDist witnessConfig witnessTraj₀ 0 0 -
              witnessConfig.eavesRadius 0)))
          witnessConfig_assumptions.noisePower_pos
      have h1 : 0 ≤ eavesSinr witnessConfig witnessPower₀ witnessTraj₀ 0 1 := by
        rw [eavesSinr_def, worstUavEavesGain_def]
        exact div_nonneg (mul_nonneg (by norm_num [witnessPower₀])
          (losChannelGain_pos witnessConfig_assumptions.refGain_pos
            witnessConfig_assumptions.altitude_pos
            (d := uavEavesEstDist witnessConfig witnessTraj₀ 0 1 -
              witnessConfig.eavesRadius 1)).le)
          witnessConfig_assumptions.noisePower_pos.le
      rw [Fin.sum_univ_two]
      linarith
    have heaves_neg : Real.logb 2 (1 + ∑ m : Fin 2,
          trajSubEavesWeight witnessConfig witnessPower₀ 0 /
            (if (0 : Fin 2) = 0 ∧ m = 0 then (-2 / 3 : ℝ) else 1)) < 0 := by
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, true_and, ↓reduceIte, Fin.reduceEq, and_false]
      have hf2 : trajSubEavesWeight witnessConfig witnessPower₀ 0 = 1 := by
        rw [trajSubEavesWeight_def]
        norm_num [witnessConfig, witnessPower₀]
      rw [hf2]
      have harg : (1 : ℝ) + (1 / (-2 / 3) + 1 / 1) = 1 / 2 := by norm_num
      rw [harg]
      exact Real.logb_neg (by norm_num) (by norm_num) (by norm_num)
    linarith
  exact ⟨hle, hrate_viol⟩

/-- Configuration for Erratum 5 (fixed-power subproblem `\mathcal{P}_{2.1}` with `[x]^+` removed).
-/
noncomputable def p21CounterConfig : NetworkConfig 1 1 1 where
  altitude := 1 / 2
  refGain := 1
  noisePower := 1
  pathLossExp := 3
  maxUavPower := 2
  eavesPower := 0
  maxUavSpeed := 10
  slotDuration := 1
  seeThreshold := 1
  initPos := mkPlanarPoint 0 0
  finalPos := mkPlanarPoint 0 10
  cogUserPos := ![mkPlanarPoint 0 0]
  primUserPos := ![mkPlanarPoint 100 0]
  eavesEstPos := ![mkPlanarPoint 0 10]
  eavesRadius := ![0]
  itThreshold := ![10]

private lemma p21CounterConfig_rate_at (P : PowerAllocation 2) (q : Trajectory 2) (n : Fin 2)
    (hP : P.power n = 1) {y d₁ d₂ : ℝ} (hq : q.pos n.succ = mkPlanarPoint 0 y)
    (hd₁ : 0 ≤ d₁) (hsq₁ : (y - 0) ^ 2 = d₁ ^ 2)
    (hd₂ : 0 ≤ d₂) (hsq₂ : (y - 10) ^ 2 = d₂ ^ 2) :
    legitRateLower p21CounterConfig P q n - eavesRate p21CounterConfig P q n =
      Real.logb 2 ((1 + 1 / (d₁ ^ 2 + 1 / 4)) / (1 + 1 / (d₂ ^ 2 + 1 / 4))) := by
  rw [legitRateLower_def, eavesRate_def]
  simp only [Fin.sum_univ_one, Fin.isValue, eavesSinr_def, worstUavEavesGain_def,
    uavEavesEstDist_def, uavNodeDist_def, losChannelGain_def, hq]
  have hc0 : p21CounterConfig.cogUserPos 0 = mkPlanarPoint 0 0 := rfl
  have he0 : p21CounterConfig.eavesEstPos 0 = mkPlanarPoint 0 10 := rfl
  have hr0 : p21CounterConfig.eavesRadius 0 = 0 := rfl
  have hPE : p21CounterConfig.eavesPower = 0 := rfl
  have hσ : p21CounterConfig.noisePower = 1 := rfl
  have hβ : p21CounterConfig.refGain = 1 := rfl
  have hH : p21CounterConfig.altitude = 1 / 2 := rfl
  have hdist₁ : dist (mkPlanarPoint 0 y) (mkPlanarPoint 0 0) = d₁ :=
    dist_mkPlanarPoint_eq d₁ hd₁ (by simpa using hsq₁)
  have hdist₂ : dist (mkPlanarPoint 0 y) (mkPlanarPoint 0 10) = d₂ :=
    dist_mkPlanarPoint_eq d₂ hd₂ (by simpa using hsq₂)
  rw [hc0, he0, hr0, hP, hPE, hσ, hβ, hH, hdist₁, hdist₂]
  simp only [zero_mul, zero_add, one_mul, sub_zero, div_one]
  rw [Real.logb_div (by positivity) (by positivity)]
  norm_num

/-- Erratum 5 (Section IV, lines 523–525, and Eq. `\label{P20a}`–`\label{P20d}`): for a fixed
power allocation `P` that is feasible for `\mathcal{P}_1` with strictly positive secrecy rate
and SEE `> Ψ`, every trajectory reaching `q_S^F` incurs a negative slot secrecy rate in slot 1
that pulls the unclipped `\mathcal{P}_{2.1}` objective below `Ψ ∑ P`, rendering `\mathcal{P}_{2.1}`
infeasible even though `(P, q)` is `\mathcal{P}_1`-feasible. -/
theorem erratum_p21_plus_removal_fixed_power :
    let P : PowerAllocation 2 := ⟨![1, 1]⟩
    let q : Trajectory 2 := ⟨![mkPlanarPoint 0 0, mkPlanarPoint 0 0, mkPlanarPoint 0 10]⟩
    NetworkAssumptions p21CounterConfig ∧
      IsP1Feasible p21CounterConfig P q ∧
      ¬ ∃ q' : Trajectory 2, IsP21Feasible p21CounterConfig P q' := by
  have hassump : NetworkAssumptions p21CounterConfig := by
    refine ⟨by norm_num [p21CounterConfig], by norm_num [p21CounterConfig],
      by norm_num [p21CounterConfig], by norm_num [p21CounterConfig],
      by norm_num [p21CounterConfig], by norm_num [p21CounterConfig],
      by norm_num [p21CounterConfig], by norm_num [p21CounterConfig],
      by norm_num [p21CounterConfig], ?_, ?_, ?_, ?_⟩
    · intro m; fin_cases m; dsimp [p21CounterConfig]; norm_num
    · intro r; fin_cases r; dsimp [p21CounterConfig]; norm_num
    · intro k m; fin_cases k; fin_cases m; dsimp [p21CounterConfig]
      exact lt_dist_mkPlanarPoint_of_sq_lt (by norm_num)
    · intro r m; fin_cases r; fin_cases m; dsimp [p21CounterConfig]
      exact lt_dist_mkPlanarPoint_of_sq_lt (by norm_num)
  let P : PowerAllocation 2 := ⟨![1, 1]⟩
  let q : Trajectory 2 := ⟨![mkPlanarPoint 0 0, mkPlanarPoint 0 0, mkPlanarPoint 0 10]⟩
  have hslot0_eq : legitRateLower p21CounterConfig P q 0 - eavesRate p21CounterConfig P q 0 =
      Real.logb 2 (2005 / 405) := by
    rw [p21CounterConfig_rate_at P q 0 rfl (y := 0) (d₁ := 0) (d₂ := 10)
      rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hslot0_gt : 2 < secrecyRate p21CounterConfig P q 0 := by
    rw [secrecyRate_def, hslot0_eq]
    exact lt_of_lt_of_le (two_lt_logb_two (by norm_num)) (le_max_right _ _)
  have hp1 : IsP1Feasible p21CounterConfig P q := by
    have hpow : ∀ n : Fin 2, 0 ≤ P.power n ∧ P.power n ≤ p21CounterConfig.maxUavPower := by
      intro n; fin_cases n <;> dsimp [P, p21CounterConfig] <;> norm_num
    have hit : ∀ r : Fin 1,
        (∑ n : Fin 2, worstPrimInterference p21CounterConfig P q n r) / (2 : ℝ) ≤
          p21CounterConfig.itThreshold r := by
      intro r; fin_cases r
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
        worstPrimInterference_def, uavNodeDist_def, losChannelGain_def]
      have hq1 : q.pos (Fin.succ 0) = mkPlanarPoint 0 0 := rfl
      have hq2 : q.pos (Fin.succ 1) = mkPlanarPoint 0 10 := rfl
      have hu0 : p21CounterConfig.primUserPos 0 = mkPlanarPoint 100 0 := rfl
      have hPE : p21CounterConfig.eavesPower = 0 := rfl
      have hβ : p21CounterConfig.refGain = 1 := rfl
      have hH : p21CounterConfig.altitude = 1 / 2 := rfl
      have hP0 : P.power 0 = 1 := rfl
      have hP1 : P.power 1 = 1 := rfl
      have hit0 : p21CounterConfig.itThreshold 0 = 10 := rfl
      have hd0 : dist (mkPlanarPoint 0 0) (mkPlanarPoint 100 0) = 100 :=
        dist_mkPlanarPoint_eq 100 (by norm_num) (by norm_num)
      have hd1 : dist (mkPlanarPoint 0 10) (mkPlanarPoint 100 0) = Real.sqrt 10100 := by
        rw [dist_mkPlanarPoint]
        norm_num
      have hsq1 : (0 : ℝ) ≤ Real.sqrt 10100 ^ 2 := sq_nonneg _
      change (P.power 0 * (p21CounterConfig.refGain /
            (dist (q.pos (Fin.succ 0)) (p21CounterConfig.primUserPos 0) ^ 2 +
              p21CounterConfig.altitude ^ 2)) +
          p21CounterConfig.eavesPower * (p21CounterConfig.refGain /
            worstPrimEavesDist p21CounterConfig 0 0 ^ p21CounterConfig.pathLossExp) +
          (P.power 1 * (p21CounterConfig.refGain /
            (dist (q.pos (Fin.succ 1)) (p21CounterConfig.primUserPos 0) ^ 2 +
              p21CounterConfig.altitude ^ 2)) +
          p21CounterConfig.eavesPower * (p21CounterConfig.refGain /
            worstPrimEavesDist p21CounterConfig 0 0 ^ p21CounterConfig.pathLossExp))) / 2 ≤
        p21CounterConfig.itThreshold 0
      rw [hq1, hq2, hu0, hPE, hβ, hH, hP0, hP1, hit0, hd0, hd1]
      simp only [zero_mul, add_zero, one_mul]
      have hle1 : 1 / ((100 : ℝ) ^ 2 + (1 / 2) ^ 2) ≤ 1 := by norm_num
      have hle2 : 1 / (Real.sqrt 10100 ^ 2 + (1 / 2) ^ 2) ≤ 4 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have htraj : IsTrajectoryFeasible p21CounterConfig q := by
      refine ⟨rfl, rfl, ?_⟩
      intro n
      fin_cases n
      · change dist (mkPlanarPoint 0 0) (mkPlanarPoint 0 0) ≤
          p21CounterConfig.maxUavSpeed * p21CounterConfig.slotDuration
        rw [dist_mkPlanarPoint_eq 0 (by norm_num) (by norm_num)]
        norm_num [p21CounterConfig]
      · change dist (mkPlanarPoint 0 10) (mkPlanarPoint 0 0) ≤
          p21CounterConfig.maxUavSpeed * p21CounterConfig.slotDuration
        rw [dist_mkPlanarPoint_eq 10 (by norm_num) (by norm_num)]
        norm_num [p21CounterConfig]
    have hsee : p21CounterConfig.seeThreshold ≤ secrecyEnergyEfficiency p21CounterConfig P q := by
      rw [secrecyEnergyEfficiency_def, Fin.sum_univ_two, Fin.sum_univ_two]
      have h1 := secrecyRate_nonneg p21CounterConfig P q 1
      have hPsum : P.power 0 + P.power 1 = 2 := by norm_num [P]
      have hΨ : p21CounterConfig.seeThreshold = 1 := rfl
      rw [hPsum, hΨ]
      linarith
    exact ⟨hsee, hpow, hit, htraj⟩
  have hnot21 : ¬ ∃ q' : Trajectory 2, IsP21Feasible p21CounterConfig P q' := by
    rintro ⟨q', hsee21, _, _, hfin', _⟩
    have hq2 : q'.pos (1 : Fin 2).succ = mkPlanarPoint 0 10 := by
      simpa [p21CounterConfig] using hfin'
    have hrate1 : trajSubSecrecyRate p21CounterConfig P q' 1 = Real.logb 2 (405 / 2005) := by
      rw [trajSubSecrecyRate_eq hassump,
        p21CounterConfig_rate_at P q' 1 rfl (y := 10) (d₁ := 10) (d₂ := 0)
          hq2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    have hrate0 : trajSubSecrecyRate p21CounterConfig P q' 0 ≤ Real.logb 2 5 := by
      rw [trajSubSecrecyRate_eq hassump]
      have hre : 0 ≤ eavesRate p21CounterConfig P q' 0 :=
        eavesRate_nonneg hassump P q' 0 (by norm_num [P])
      have hrs : legitRateLower p21CounterConfig P q' 0 ≤ Real.logb 2 5 := by
        rw [legitRateLower_def, Fin.sum_univ_one]
        set d0 := uavNodeDist q' 0 (p21CounterConfig.cogUserPos 0)
        have hgain := losChannelGain_le_div_sq hassump.refGain_pos hassump.altitude_pos (d := d0)
        have hgain4 : losChannelGain p21CounterConfig.refGain p21CounterConfig.altitude d0 ≤ 4 := by
          have hval : p21CounterConfig.refGain / p21CounterConfig.altitude ^ 2 = 4 := by
            norm_num [p21CounterConfig]
          linarith
        have hP0 : P.power 0 = 1 := rfl
        have hnum_le : P.power 0 *
            losChannelGain p21CounterConfig.refGain p21CounterConfig.altitude d0 ≤ 4 := by
          rw [hP0, one_mul]
          exact hgain4
        have hnum_nn : 0 ≤ P.power 0 *
            losChannelGain p21CounterConfig.refGain p21CounterConfig.altitude d0 :=
          mul_nonneg (by norm_num [P])
            (losChannelGain_pos hassump.refGain_pos hassump.altitude_pos (d := d0)).le
        have hden_ge : (1 : ℝ) ≤ p21CounterConfig.refGain * p21CounterConfig.eavesPower *
            ∑ m : Fin 1,
              (worstCogEavesDist p21CounterConfig 0 m) ^ (-p21CounterConfig.pathLossExp) +
            p21CounterConfig.noisePower := by
          have hPE : p21CounterConfig.eavesPower = 0 := rfl
          have hσ : p21CounterConfig.noisePower = 1 := rfl
          rw [hPE, hσ, mul_zero, zero_mul, zero_add]
        have hterm_le : P.power 0 *
            losChannelGain p21CounterConfig.refGain p21CounterConfig.altitude d0 /
            (p21CounterConfig.refGain * p21CounterConfig.eavesPower *
              ∑ m : Fin 1,
                (worstCogEavesDist p21CounterConfig 0 m) ^ (-p21CounterConfig.pathLossExp) +
              p21CounterConfig.noisePower) ≤ 4 :=
          div_le_of_le_mul₀ (by linarith) (by norm_num) (by linarith)
        have hterm_nn : 0 ≤ P.power 0 *
            losChannelGain p21CounterConfig.refGain p21CounterConfig.altitude d0 /
            (p21CounterConfig.refGain * p21CounterConfig.eavesPower *
              ∑ m : Fin 1,
                (worstCogEavesDist p21CounterConfig 0 m) ^ (-p21CounterConfig.pathLossExp) +
              p21CounterConfig.noisePower) :=
          div_nonneg hnum_nn (by linarith)
        refine (Real.logb_le_logb (by norm_num) (by linarith) (by norm_num)).mpr ?_
        linarith
      linarith
    have hsum_lt : ∑ n : Fin 2, trajSubSecrecyRate p21CounterConfig P q' n < 2 := by
      rw [Fin.sum_univ_two, hrate1]
      have hadd : Real.logb 2 5 + Real.logb 2 (405 / 2005) = Real.logb 2 (2025 / 2005) := by
        rw [← Real.logb_mul (by norm_num) (by norm_num)]
        norm_num
      have hlt2 : Real.logb 2 (2025 / 2005) < 2 := logb_two_lt_two (by norm_num) (by norm_num)
      linarith
    have hPsum : ∑ n : Fin 2, P.power n = 2 := by
      rw [Fin.sum_univ_two]
      norm_num [P]
    have hΨ : p21CounterConfig.seeThreshold = 1 := rfl
    rw [hPsum, hΨ] at hsee21
    linarith
  exact ⟨hassump, hp1, hnot21⟩

end AerialCRN
