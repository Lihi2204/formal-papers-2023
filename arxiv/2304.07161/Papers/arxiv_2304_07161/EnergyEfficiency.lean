module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammadali Mohammadi, Tung T. Vu, Hien Quoc Ngo, and Michail Matthaiou, "Network-Assisted
Full-Duplex Cell-Free Massive MIMO: Spectral and Energy Efficiencies", arXiv:2304.07161 (v1),
https://arxiv.org/abs/2304.07161. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Optimization.NonlinearProgramming.SuccessiveConvex
public import Papers.arxiv_2304_07161.SpectralEfficiency

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy Efficiency Maximization, Full-Backhaul Bounds, and Proposition 2

Formalizes Section IV-A and Section IV-B1 of Mohammadi, Vu, Ngo, and Matthaiou
(`arXiv:2304.07161v1`, `ArXiv.tex`): full-backhaul power and EE
bounds, reciprocal reformulation, problem equivalences, compactification `ιEE d`, Proposition 2's
sharp compact-domain strong duality repair, and lossless compact equivalence under positive uplink
QoS targets (see `EnergyEfficiencyGaps.lean` for Proposition 2 counterexamples).
-/

public section

namespace Papers.arxiv_2304_07161

open Filter Optimization Topology

noncomputable section

/-! ### 1. Full-Backhaul Bounds and Reciprocal Decomposition -/

section FullBackhaulBounds
variable {d : CellFreeDimensions}

private lemma ant_pos' (d : CellFreeDimensions) : (0 : ℝ) < (d.numAntennas : ℝ) :=
  Nat.cast_pos.mpr d.numAntennas_pos

private lemma logb_two_le' {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.logb 2 (1 + x) ≤ Real.logb 2 (1 + y) :=
  Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

private lemma logb_two_nn' {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ prelogFactor d * Real.logb 2 (1 + x) :=
  mul_nonneg (prelogFactor_pos d).le (Real.logb_nonneg (by norm_num) (by linarith))

private lemma ulDenom_nn' (c : ChannelStatistics d) {x : NAFDVariables d}
    (hb : ∀ m, 0 ≤ x.b m) (hvar : ∀ q, 0 ≤ x.varsigma q) (l : Fin d.numULUsers) :
    0 ≤ ulInterferencePlusNoise c x l := by
  rw [ulInterferencePlusNoise_def]
  exact add_nonneg (add_nonneg (mul_nonneg c.ulMaxPower_pos.le (Finset.sum_nonneg fun m _ ↦
    Finset.sum_nonneg fun q _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hb m) (hvar q))
      (sq_nonneg _)) (c.betaUL_nonneg m q)) (gammaUL_nonneg c m l)))
    (mul_nonneg (mul_nonneg c.dlMaxPower_pos.le (ant_pos' d).le)
      (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hb m) (sq_nonneg _))
          (sq_nonneg _)) (gammaUL_nonneg c m l)) (c.betaAP_nonneg m i))
          (gammaDL_nonneg c i k))))
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (mul_nonneg (hb m) (sq_nonneg _))
      (gammaUL_nonneg c m l))

/-- Nonnegativity of `dlSE` whenever `0 ≤ varsigma`. -/
theorem dlSE_nonneg (c : ChannelStatistics d) {x : NAFDVariables d}
    (hvar : ∀ l, 0 ≤ x.varsigma l) (k : Fin d.numDLUsers) : 0 ≤ dlSE d c x k := by
  rw [dlSE_def, dlSINR_def]
  exact logb_two_nn' (div_nonneg (sq_nonneg _) (dlInterferencePlusNoise_pos c x hvar k).le)

/-- Nonnegativity of `ulSE` whenever `0 ≤ b` and `0 ≤ varsigma`. -/
theorem ulSE_nonneg (c : ChannelStatistics d) {x : NAFDVariables d}
    (hb : ∀ m, 0 ≤ x.b m) (hvar : ∀ l, 0 ≤ x.varsigma l) (l : Fin d.numULUsers) :
    0 ≤ ulSE d c x l := by
  rw [ulSE_def, ulSINR_def, ulSignalNum_def]
  exact logb_two_nn' (div_nonneg (mul_nonneg (mul_nonneg (ant_pos' d).le c.ulMaxPower_pos.le)
    (sq_nonneg _)) (ulDenom_nn' c hb hvar l))

/-- Nonnegativity of `dlSE`, `ulSE`, and `sumSE` under `IsFeasibleRelaxedBase`. -/
theorem sumSE_nonneg_of_isFeasibleRelaxedBase {c : ChannelStatistics d} {x : NAFDVariables d}
    (hx : IsFeasibleRelaxedBase c x) :
    (∀ l, 0 ≤ ulSE d c x l) ∧ (∀ k, 0 ≤ dlSE d c x k) ∧ 0 ≤ sumSE d c x := by
  rw [isFeasibleRelaxedBase_iff] at hx
  have hb : ∀ m, 0 ≤ x.b m := fun m ↦ ((isRelaxedMode_iff x).mp hx.1 m).2.1
  have hvar : ∀ l, 0 ≤ x.varsigma l := fun l ↦ (hx.2.2.2.2.2.1 l).1
  refine ⟨fun l ↦ ulSE_nonneg c hb hvar l, fun k ↦ dlSE_nonneg c hvar k, ?_⟩
  rw [sumSE_def]; exact add_nonneg (Finset.sum_nonneg fun l _ ↦ ulSE_nonneg c hb hvar l)
    (Finset.sum_nonneg fun k _ ↦ dlSE_nonneg c hvar k)

/-- Exact identity for `P_{bh,full}^{\vFD} - P_{bh}^{\vFD}` when `a_m + b_m = 1`. -/
theorem backhaulPowerFull_sub_backhaulPower (c : ChannelStatistics d)
    (p : CircuitPowerRates d) {x : NAFDVariables d} (hab : ∀ m, x.a m + x.b m = 1) :
    backhaulPowerFull d c p x - backhaulPower d c p x =
      d.bandwidth * ∑ m, (x.a m * (∑ l, ulSE d c x l) + x.b m * (∑ k, dlSE d c x k)) *
        p.backhaulTraffic m := by
  rw [backhaulPowerFull_def, backhaulPower_def, ← mul_sub, ← Finset.sum_sub_distrib]
  refine congr_arg (d.bandwidth * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [sumSE_def, show (∑ l, ulSE d c x l) + (∑ k, dlSE d c x k) =
    (x.a m + x.b m) * ((∑ l, ulSE d c x l) + (∑ k, dlSE d c x k)) from by rw [hab m, one_mul]]
  ring

/-- Non-strict full-backhaul power upper bound from nonnegativity and `a_m + b_m = 1`. -/
theorem backhaulPower_le_backhaulPowerFull_of_nonneg (c : ChannelStatistics d)
    (p : CircuitPowerRates d) {x : NAFDVariables d} (hmode : IsRelaxedMode x)
    (hab : ∀ m, x.a m + x.b m = 1) (hul : ∀ l, 0 ≤ ulSE d c x l)
    (hdl : ∀ k, 0 ≤ dlSE d c x k) :
    backhaulPower d c p x ≤ backhaulPowerFull d c p x := by
  rw [isRelaxedMode_iff] at hmode
  rw [← sub_nonneg, backhaulPowerFull_sub_backhaulPower c p hab]
  exact mul_nonneg d.bandwidth_pos.le (Finset.sum_nonneg fun m _ ↦ mul_nonneg
    (add_nonneg (mul_nonneg (hmode m).1.1 (Finset.sum_nonneg fun l _ ↦ hul l))
      (mul_nonneg (hmode m).2.1 (Finset.sum_nonneg fun k _ ↦ hdl k)))
    (p.backhaulTraffic_nonneg m))

/-- Unconditional full-backhaul power upper bound under `IsFeasibleRelaxedBase`. -/
theorem backhaulPower_le_backhaulPowerFull {c : ChannelStatistics d} (p : CircuitPowerRates d)
    {x : NAFDVariables d} (hx : IsFeasibleRelaxedBase c x) :
    backhaulPower d c p x ≤ backhaulPowerFull d c p x := by
  obtain ⟨hul, hdl, _⟩ := sumSE_nonneg_of_isFeasibleRelaxedBase hx
  rw [isFeasibleRelaxedBase_iff] at hx
  exact backhaulPower_le_backhaulPowerFull_of_nonneg c p hx.1 hx.2.1 hul hdl

/-- Strict full-backhaul backhaul-power bound `\eqref{Pbhfull}`. -/
theorem backhaulPower_lt_backhaulPowerFull {c : ChannelStatistics d} (p : CircuitPowerRates d)
    {x : NAFDVariables d} (hx : IsFeasibleRelaxedBase c x) (hp : ∃ m, 0 < p.backhaulTraffic m)
    (hul : 0 < ∑ l, ulSE d c x l) (hdl : 0 < ∑ k, dlSE d c x k) :
    backhaulPower d c p x < backhaulPowerFull d c p x := by
  obtain ⟨m₀, hm₀⟩ := hp; rw [isFeasibleRelaxedBase_iff] at hx
  have hmode := (isRelaxedMode_iff x).mp hx.1
  rw [← sub_pos, backhaulPowerFull_sub_backhaulPower c p hx.2.1]
  refine mul_pos d.bandwidth_pos (Finset.sum_pos' (fun m _ ↦ mul_nonneg
    (add_nonneg (mul_nonneg (hmode m).1.1 hul.le) (mul_nonneg (hmode m).2.1 hdl.le))
    (p.backhaulTraffic_nonneg m)) ⟨m₀, Finset.mem_univ m₀, mul_pos ?_ hm₀⟩)
  rcases lt_or_eq_of_le (hmode m₀).1.1 with ha | ha
  · linarith [mul_pos ha hul, mul_nonneg (hmode m₀).2.1 hdl.le]
  · linarith [hx.2.1 m₀, mul_nonneg (hmode m₀).1.1 hul.le,
      mul_pos (by linarith [hx.2.1 m₀] : 0 < x.b m₀) hdl]

/-- Non-strict total power upper bound `P_{\mathtt{total}} ≤ P_{\mathtt{total},fbh}`. -/
theorem totalPower_le_totalPowerFullBH {c : ChannelStatistics d} (p : CircuitPowerRates d)
    {x : NAFDVariables d} (hx : IsFeasibleRelaxedBase c x) :
    totalPower d c p x ≤ totalPowerFullBH d c p x := by
  rw [totalPower_def, totalPowerFullBH_def]
  exact add_le_add_right (backhaulPower_le_backhaulPowerFull p hx) _

/-- Strict total power upper bound `\eqref{eq:Ptotal:upper}`. -/
theorem totalPower_lt_totalPowerFullBH {c : ChannelStatistics d} (p : CircuitPowerRates d)
    {x : NAFDVariables d} (hx : IsFeasibleRelaxedBase c x) (hp : ∃ m, 0 < p.backhaulTraffic m)
    (hul : 0 < ∑ l, ulSE d c x l) (hdl : 0 < ∑ k, dlSE d c x k) :
    totalPower d c p x < totalPowerFullBH d c p x := by
  rw [totalPower_def, totalPowerFullBH_def]
  exact add_lt_add_right (backhaulPower_lt_backhaulPowerFull p hx hp hul hdl) _

/-- Non-strict full-backhaul EE lower bound `\mathtt{EE}_{fullbh} ≤ \mathtt{EE}`. -/
theorem energyEfficiencyFullBH_le_energyEfficiency {c : ChannelStatistics d}
    (p : CircuitPowerRates d) {x : NAFDVariables d} (hx : IsFeasibleRelaxedBase c x)
    (htot : 0 < totalPower d c p x) :
    energyEfficiencyFullBH d c p x ≤ energyEfficiency d c p x := by
  obtain ⟨_, _, hse⟩ := sumSE_nonneg_of_isFeasibleRelaxedBase hx
  rw [energyEfficiencyFullBH_def, energyEfficiency_def]
  exact div_le_div_of_nonneg_left (mul_nonneg d.bandwidth_pos.le hse)
    (mul_pos (prelogFactor_pos d) htot)
    (mul_le_mul_of_nonneg_left (totalPower_le_totalPowerFullBH p hx) (prelogFactor_pos d).le)

/-- Strict full-backhaul EE lower bound `\mathtt{EE}_{fullbh} < \mathtt{EE}`. -/
theorem energyEfficiencyFullBH_lt_energyEfficiency {c : ChannelStatistics d}
    (p : CircuitPowerRates d) {x : NAFDVariables d} (hx : IsFeasibleRelaxedBase c x)
    (htot : 0 < totalPower d c p x) (hp : ∃ m, 0 < p.backhaulTraffic m)
    (hul : 0 < ∑ l, ulSE d c x l) (hdl : 0 < ∑ k, dlSE d c x k) :
    energyEfficiencyFullBH d c p x < energyEfficiency d c p x := by
  have hse : 0 < sumSE d c x := by rw [sumSE_def]; linarith
  rw [energyEfficiencyFullBH_def, energyEfficiency_def]
  exact div_lt_div_of_pos_left (mul_pos d.bandwidth_pos hse) (mul_pos (prelogFactor_pos d) htot)
    (mul_lt_mul_of_pos_left (totalPower_lt_totalPowerFullBH p hx hp hul hdl) (prelogFactor_pos d))

/-- Reciprocal decomposition `\eqref{EE:1}` of `\mathtt{EE}_{fullbh}^{\vFD}`. -/
theorem energyEfficiencyFullBH_eq_inv_form (c : ChannelStatistics d) (cp : CircuitPowerRates d)
    {x : NAFDVariables d} (hse : 0 < sumSE d c x) :
    energyEfficiencyFullBH d c cp x =
      (prelogFactor d * (effectiveCircuitAndTxPower d c cp x / (d.bandwidth * sumSE d c x) +
        ∑ m, cp.backhaulTraffic m))⁻¹ := by
  have hb := d.bandwidth_pos.ne'; have hs := hse.ne'
  rw [energyEfficiencyFullBH_def, totalPowerFullBH_def, backhaulPowerFull_def, ← Finset.mul_sum,
    show prelogFactor d * (effectiveCircuitAndTxPower d c cp x / (d.bandwidth * sumSE d c x) +
        ∑ m, cp.backhaulTraffic m) =
      (prelogFactor d * (effectiveCircuitAndTxPower d c cp x +
        d.bandwidth * (sumSE d c x * ∑ m, cp.backhaulTraffic m))) /
        (d.bandwidth * sumSE d c x) from by field_simp, inv_div]

/-- Exact equivalence `\eqref{P:EE:fullbh}` ↔ `\eqref{P:EE:fullbh:1}`. -/
theorem energyEfficiencyFullBH_le_iff_ratio_le (c : ChannelStatistics d)
    (cp : CircuitPowerRates d) {x y : NAFDVariables d}
    (hx_se : 0 ≤ sumSE d c x) (hy_se : 0 ≤ sumSE d c y)
    (hx_p : 0 < effectiveCircuitAndTxPower d c cp x)
    (hy_p : 0 < effectiveCircuitAndTxPower d c cp y) :
    energyEfficiencyFullBH d c cp x ≤ energyEfficiencyFullBH d c cp y ↔
      (d.bandwidth * sumSE d c x) / effectiveCircuitAndTxPower d c cp x ≤
        (d.bandwidth * sumSE d c y) / effectiveCircuitAndTxPower d c cp y := by
  rw [energyEfficiencyFullBH_def, energyEfficiencyFullBH_def,
    totalPowerFullBH_def, totalPowerFullBH_def, backhaulPowerFull_def, backhaulPowerFull_def]
  set k := prelogFactor d; have hk : 0 < k := prelogFactor_pos d
  set ux := d.bandwidth * sumSE d c x; set uy := d.bandwidth * sumSE d c y
  set bt := ∑ m, cp.backhaulTraffic m
  have hux : 0 ≤ ux := mul_nonneg d.bandwidth_pos.le hx_se
  have huy : 0 ≤ uy := mul_nonneg d.bandwidth_pos.le hy_se
  have hbt : 0 ≤ bt := Finset.sum_nonneg fun m _ ↦ cp.backhaulTraffic_nonneg m
  rw [show d.bandwidth * ∑ m, sumSE d c x * cp.backhaulTraffic m = ux * bt from by
      rw [← Finset.mul_sum]; dsimp [ux, bt]; ring,
    show d.bandwidth * ∑ m, sumSE d c y * cp.backhaulTraffic m = uy * bt from by
      rw [← Finset.mul_sum]; dsimp [uy, bt]; ring,
    div_le_div_iff₀ (mul_pos hk (by linarith [mul_nonneg hux hbt]))
      (mul_pos hk (by linarith [mul_nonneg huy hbt])), div_le_div_iff₀ hx_p hy_p]
  constructor <;> intro h <;> nlinarith [hk]

/-- Maximizing `\mathtt{EE}_{fullbh}^{\vFD}` vs `(B \cdot \mathcal{S}^{\vFD}) / \widetilde{P}`. -/
theorem isMaxOn_energyEfficiencyFullBH_iff (c : ChannelStatistics d) (cp : CircuitPowerRates d)
    {S : Set (NAFDVariables d)} {x : NAFDVariables d} (hx : x ∈ S)
    (hse : ∀ y ∈ S, 0 ≤ sumSE d c y)
    (hp : ∀ y ∈ S, 0 < effectiveCircuitAndTxPower d c cp y) :
    IsMaxOn (energyEfficiencyFullBH d c cp) S x ↔
      IsMaxOn (fun y ↦ (d.bandwidth * sumSE d c y) / effectiveCircuitAndTxPower d c cp y) S x :=
  ⟨fun h y hy ↦ (energyEfficiencyFullBH_le_iff_ratio_le c cp (hse y hy) (hse x hx)
      (hp y hy) (hp x hx)).mp (h hy),
   fun h y hy ↦ (energyEfficiencyFullBH_le_iff_ratio_le c cp (hse y hy) (hse x hx)
      (hp y hy) (hp x hx)).mpr (h hy)⟩

end FullBackhaulBounds

/-! ### 2. Circuit Power Floor, Canonical Lift, and EE Problem Equivalences -/

section EEEquivalences
variable {d : CellFreeDimensions}

/-- Uniform circuit-power lower bound `P_{\mathtt{U,fixed}} + \sum_m \min(N P_{\mathtt{cdl},m} +
P_{\mathtt{fdl},m}, N P_{\mathtt{cul},m} + P_{\mathtt{ful},m})`. -/
def effectiveCircuitPowerFloor (d : CellFreeDimensions) (cp : CircuitPowerRates d) : ℝ :=
  fixedUEPower cp +
    ∑ m, min ((d.numAntennas : ℝ) * cp.circuitDL m + cp.backhaulFixedDL m)
      ((d.numAntennas : ℝ) * cp.circuitUL m + cp.backhaulFixedUL m)

theorem effectiveCircuitPowerFloor_def (d : CellFreeDimensions) (cp : CircuitPowerRates d) :
    effectiveCircuitPowerFloor d cp = fixedUEPower cp +
      ∑ m, min ((d.numAntennas : ℝ) * cp.circuitDL m + cp.backhaulFixedDL m)
        ((d.numAntennas : ℝ) * cp.circuitUL m + cp.backhaulFixedUL m) := by rfl

/-- Nonnegativity of `effectiveCircuitPowerFloor`. -/
theorem effectiveCircuitPowerFloor_nonneg (d : CellFreeDimensions) (cp : CircuitPowerRates d) :
    0 ≤ effectiveCircuitPowerFloor d cp := by
  rw [effectiveCircuitPowerFloor_def]
  exact add_nonneg (fixedUEPower_nonneg cp) (Finset.sum_nonneg fun m _ ↦ le_min
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (cp.circuitDL_nonneg m))
      (cp.backhaulFixedDL_nonneg m))
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (cp.circuitUL_nonneg m))
      (cp.backhaulFixedUL_nonneg m)))

/-- Uniform lower bound `\widetilde{P}(\mathbf{x}) \ge \text{floor}` under
`IsFeasibleRelaxedBase`. -/
theorem effectiveCircuitAndTxPower_ge_floor {c : ChannelStatistics d}
    (cp : CircuitPowerRates d) {x : NAFDVariables d} (hx : IsFeasibleRelaxedBase c x) :
    effectiveCircuitPowerFloor d cp ≤ effectiveCircuitAndTxPower d c cp x := by
  rw [isFeasibleRelaxedBase_iff] at hx
  have hmode := (isRelaxedMode_iff x).mp hx.1
  rw [effectiveCircuitPowerFloor_def, effectiveCircuitAndTxPower_def]
  have hdl_tx : 0 ≤ ∑ m, ((d.numAntennas : ℝ) * c.dlMaxPower * d.noiseVar / cp.paEffAP m) *
      (∑ k, gammaDL c m k * (x.theta m k) ^ 2) := Finset.sum_nonneg fun m _ ↦ mul_nonneg
    (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) c.dlMaxPower_pos.le) d.noiseVar_pos.le)
      (cp.paEffAP_pos m).le)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (gammaDL_nonneg c m k) (sq_nonneg _))
  have hul_tx : 0 ≤ ∑ l, (c.ulMaxPower * d.noiseVar / cp.paEffUE) * x.varsigma l :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg
      (div_nonneg (mul_nonneg c.ulMaxPower_pos.le d.noiseVar_pos.le) cp.paEffUE_pos.le)
      (hx.2.2.2.2.2.1 l).1
  have hmode_sum :
      ∑ m, min ((d.numAntennas : ℝ) * cp.circuitDL m + cp.backhaulFixedDL m)
        ((d.numAntennas : ℝ) * cp.circuitUL m + cp.backhaulFixedUL m) ≤
      (∑ m, x.a m * ((d.numAntennas : ℝ) * cp.circuitDL m + cp.backhaulFixedDL m)) +
        (∑ m, x.b m * ((d.numAntennas : ℝ) * cp.circuitUL m + cp.backhaulFixedUL m)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun m _ ↦ ?_
    set uDL := (d.numAntennas : ℝ) * cp.circuitDL m + cp.backhaulFixedDL m
    set uUL := (d.numAntennas : ℝ) * cp.circuitUL m + cp.backhaulFixedUL m
    calc min uDL uUL = (x.a m + x.b m) * min uDL uUL := by rw [hx.2.1 m, one_mul]
      _ ≤ x.a m * uDL + x.b m * uUL := by
        rw [add_mul]; exact add_le_add
          (mul_le_mul_of_nonneg_left (min_le_left _ _) (hmode m).1.1)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (hmode m).2.1)
  linarith

/-- Canonical lift from `NAFDVariables d` to `EEPenaltyPoint d` using `|alpha|`,
`canonicalUplinkAux`, `t = B * sumSE / \widetilde{P}`, and `\hat{p} = \widetilde{P}`. -/
def canonicalEEPenaltyPoint (d : CellFreeDimensions) (c : ChannelStatistics d)
    (cp : CircuitPowerRates d) (x : NAFDVariables d) : EEPenaltyPoint d :=
  let xAbs : NAFDVariables d := { x with alpha := fun m l ↦ |x.alpha m l| }
  { se := ⟨xAbs, ulSE d c xAbs, dlSE d c xAbs, canonicalUplinkAux xAbs⟩
    t := (d.bandwidth * sumSE d c xAbs) / effectiveCircuitAndTxPower d c cp xAbs
    pHat := effectiveCircuitAndTxPower d c cp xAbs }

@[simp] theorem canonicalEEPenaltyPoint_se (d : CellFreeDimensions) (c : ChannelStatistics d)
    (cp : CircuitPowerRates d) (x : NAFDVariables d) :
    (canonicalEEPenaltyPoint d c cp x).se =
      ⟨{ x with alpha := fun m l ↦ |x.alpha m l| },
        ulSE d c { x with alpha := fun m l ↦ |x.alpha m l| },
        dlSE d c { x with alpha := fun m l ↦ |x.alpha m l| },
        canonicalUplinkAux { x with alpha := fun m l ↦ |x.alpha m l| }⟩ := by rfl

@[simp] theorem canonicalEEPenaltyPoint_t (d : CellFreeDimensions) (c : ChannelStatistics d)
    (cp : CircuitPowerRates d) (x : NAFDVariables d) :
    (canonicalEEPenaltyPoint d c cp x).t =
      (d.bandwidth * sumSE d c { x with alpha := fun m l ↦ |x.alpha m l| }) /
        effectiveCircuitAndTxPower d c cp { x with alpha := fun m l ↦ |x.alpha m l| } := by rfl

@[simp] theorem canonicalEEPenaltyPoint_pHat (d : CellFreeDimensions) (c : ChannelStatistics d)
    (cp : CircuitPowerRates d) (x : NAFDVariables d) :
    (canonicalEEPenaltyPoint d c cp x).pHat =
      effectiveCircuitAndTxPower d c cp { x with alpha := fun m l ↦ |x.alpha m l| } := by rfl

private lemma dlSE_eq_of_theta' {c : ChannelStatistics d} {x y : NAFDVariables d}
    (hv : y.varsigma = x.varsigma)
    (hmul : ∀ m k, y.theta m k * gammaDL c m k = x.theta m k * gammaDL c m k)
    (hsq : ∀ m k, (y.theta m k) ^ 2 * gammaDL c m k = (x.theta m k) ^ 2 * gammaDL c m k) :
    ∀ k, dlSE d c y k = dlSE d c x k := fun k ↦ by
  rw [dlSE_def, dlSE_def, dlSINR_def, dlSINR_def, dlSignalStrength_def, dlSignalStrength_def,
    dlInterferencePlusNoise_def, dlInterferencePlusNoise_def]
  have h1 : (∑ m, y.theta m k * gammaDL c m k) = ∑ m, x.theta m k * gammaDL c m k :=
    Finset.sum_congr rfl fun m _ ↦ hmul m k
  have h2 : (∑ k', ∑ m, y.theta m k' ^ 2 * c.betaDL m k * gammaDL c m k') =
      ∑ k', ∑ m, x.theta m k' ^ 2 * c.betaDL m k * gammaDL c m k' :=
    Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun m _ ↦ by
      have h := congr_arg (· * c.betaDL m k) (hsq m k'); linear_combination h
  rw [h1, h2, hv]

private lemma ulSE_eq_of_terms' {c : ChannelStatistics d} {x y : NAFDVariables d}
    (hv : y.varsigma = x.varsigma)
    (h1 : ∀ m l, Real.sqrt (y.b m * y.varsigma l) * y.alpha m l * gammaUL c m l =
      Real.sqrt (x.b m * x.varsigma l) * x.alpha m l * gammaUL c m l)
    (h2 : ∀ m l, y.b m * (y.alpha m l) ^ 2 * gammaUL c m l =
      x.b m * (x.alpha m l) ^ 2 * gammaUL c m l)
    (h3 : ∀ i k, (y.theta i k) ^ 2 * gammaDL c i k = (x.theta i k) ^ 2 * gammaDL c i k) :
    ∀ l, ulSE d c y l = ulSE d c x l := fun l ↦ by
  rw [ulSE_def, ulSE_def, ulSINR_def, ulSINR_def, ulSignalNum_def, ulSignalNum_def,
    ulInterferencePlusNoise_def, ulInterferencePlusNoise_def]
  have hs : (∑ m, Real.sqrt (y.b m * y.varsigma l) * y.alpha m l * gammaUL c m l) =
      ∑ m, Real.sqrt (x.b m * x.varsigma l) * x.alpha m l * gammaUL c m l :=
    Finset.sum_congr rfl fun m _ ↦ h1 m l
  have ha : (∑ m, ∑ q, y.b m * y.varsigma q * (y.alpha m l) ^ 2 * c.betaUL m q * gammaUL c m l) =
      ∑ m, ∑ q, x.b m * x.varsigma q * (x.alpha m l) ^ 2 * c.betaUL m q * gammaUL c m l :=
    Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun q _ ↦ by
      have := h2 m l; rw [hv]; linear_combination x.varsigma q * c.betaUL m q * this
  have hb : (∑ m, ∑ i, ∑ k, y.b m * (y.theta i k) ^ 2 * (y.alpha m l) ^ 2 *
        gammaUL c m l * c.betaAP m i * gammaDL c i k) =
      ∑ m, ∑ i, ∑ k, x.b m * (x.theta i k) ^ 2 * (x.alpha m l) ^ 2 *
        gammaUL c m l * c.betaAP m i * gammaDL c i k :=
    Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
      by linear_combination c.betaAP m i * (y.theta i k ^ 2 * gammaDL c i k) * h2 m l +
        c.betaAP m i * (x.b m * x.alpha m l ^ 2 * gammaUL c m l) * h3 i k
  have hc : (∑ m, y.b m * (y.alpha m l) ^ 2 * gammaUL c m l) =
      ∑ m, x.b m * (x.alpha m l) ^ 2 * gammaUL c m l := Finset.sum_congr rfl fun m _ ↦ h2 m l
  rw [hs, ha, hb, hc]

private lemma canonical_aux_feasible {c : ChannelStatistics d} {x : NAFDVariables d}
    (hbm : ∀ m, 0 ≤ x.b m) (hvar : ∀ q, 0 ≤ x.varsigma q) (hal : ∀ m l, 0 ≤ x.alpha m l) :
    IsNonnegAux (canonicalUplinkAux x) ∧ IsUplinkAuxFeasible x (canonicalUplinkAux x) ∧
      ∀ l, ulSurrogateSE d c (canonicalUplinkAux x) l = ulSE d c x l := by
  refine ⟨(isNonnegAux_iff _).mpr ?_, (isUplinkAuxFeasible_iff _ _).mpr ?_, fun l ↦ ?_⟩
  · simp only [canonicalUplinkAux_omega, canonicalUplinkAux_omegaBar,
      canonicalUplinkAux_omegaTilde, canonicalUplinkAux_omegaHat, canonicalUplinkAux_alphaTilde,
      canonicalUplinkAux_alphaHat, canonicalUplinkAux_etaBar, canonicalUplinkAux_etaHat]
    exact ⟨fun _ _ ↦ Real.sqrt_nonneg _, fun _ _ ↦ Real.sqrt_nonneg _,
      fun m l ↦ mul_nonneg (Real.sqrt_nonneg _) (hal m l),
      fun m l _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hal m l),
      fun _ _ ↦ sq_nonneg _, fun m _ ↦ mul_nonneg (hbm m) (sq_nonneg _),
      fun _ _ ↦ sq_nonneg _,
      fun m _ _ _ ↦ mul_nonneg (mul_nonneg (hbm m) (sq_nonneg _)) (sq_nonneg _)⟩
  · simp only [canonicalUplinkAux_omega, canonicalUplinkAux_omegaBar,
      canonicalUplinkAux_omegaTilde, canonicalUplinkAux_omegaHat, canonicalUplinkAux_alphaTilde,
      canonicalUplinkAux_alphaHat, canonicalUplinkAux_etaBar, canonicalUplinkAux_etaHat]
    exact ⟨fun m l ↦ (Real.sq_sqrt (mul_nonneg (hbm m) (hvar l))).le,
      fun m q ↦ (Real.sq_sqrt (mul_nonneg (hbm m) (hvar q))).ge,
      fun _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl⟩
  · have hcUL := mul_nonneg (ant_pos' d).le c.ulMaxPower_pos.le
    rw [ulSurrogateSE_def, ulSE_def, ulSINR_def]
    have hn : (ulSurrogateNum c (canonicalUplinkAux x) l) ^ 2 = ulSignalNum c x l := by
      simp only [ulSurrogateNum_def, canonicalUplinkAux_omegaTilde, ulSignalNum_def, mul_pow,
        Real.sq_sqrt hcUL]
    have hd : ulSurrogateDenom c (canonicalUplinkAux x) l = ulInterferencePlusNoise c x l := by
      simp only [ulSurrogateDenom_def, canonicalUplinkAux_omegaHat, canonicalUplinkAux_etaHat,
        canonicalUplinkAux_alphaHat, ulInterferencePlusNoise_def]
      have hs1 : (∑ m, ∑ q, (Real.sqrt (x.b m * x.varsigma q) * x.alpha m l) ^ 2 *
            c.betaUL m q * gammaUL c m l) =
          ∑ m, ∑ q, x.b m * x.varsigma q * (x.alpha m l) ^ 2 * c.betaUL m q * gammaUL c m l :=
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun q _ ↦ by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (hbm m) (hvar q))]
      have hs2 : (∑ m, ∑ i, ∑ k, x.b m * (x.alpha m l) ^ 2 * (x.theta i k) ^ 2 *
            c.betaAP m i * gammaUL c m l * gammaDL c i k) =
          ∑ m, ∑ i, ∑ k, x.b m * (x.theta i k) ^ 2 * (x.alpha m l) ^ 2 *
            gammaUL c m l * c.betaAP m i * gammaDL c i k :=
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hs1, hs2]
    rw [hn, hd]

private lemma ulSE_le_ulSE_abs (c : ChannelStatistics d) {x : NAFDVariables d}
    (hb : ∀ m, 0 ≤ x.b m) (hvar : ∀ q, 0 ≤ x.varsigma q) (l : Fin d.numULUsers) :
    ulSE d c x l ≤ ulSE d c { x with alpha := fun m l ↦ |x.alpha m l| } l := by
  let xAbs : NAFDVariables d := { x with alpha := fun m l ↦ |x.alpha m l| }
  have hcUL := mul_nonneg (ant_pos' d).le c.ulMaxPower_pos.le
  have hden_eq : ulInterferencePlusNoise c xAbs l = ulInterferencePlusNoise c x l := by
    simp only [ulInterferencePlusNoise_def, xAbs, sq_abs]
  have hden_nn := hden_eq ▸ ulDenom_nn' c hb hvar l
  rw [ulSE_def, ulSE_def]; refine mul_le_mul_of_nonneg_left (logb_two_le' (by
    rw [ulSINR_def, ← hden_eq, ulSignalNum_def]
    exact div_nonneg (mul_nonneg hcUL (sq_nonneg _)) hden_nn) ?_) (prelogFactor_pos d).le
  rw [ulSINR_def, ulSINR_def, ulSignalNum_def, ulSignalNum_def, ← hden_eq]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hcUL) hden_nn
  have habs : |∑ m, Real.sqrt (x.b m * x.varsigma l) * x.alpha m l * gammaUL c m l| ≤
      ∑ m, Real.sqrt (xAbs.b m * xAbs.varsigma l) * xAbs.alpha m l * gammaUL c m l :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun m _ ↦ by
      dsimp [xAbs]; rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (gammaUL_nonneg c m l)]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2; rwa [sq_abs] at hsq

/-- Canonical lift feasibility: `IsFeasibleEE` lifts to `IsFeasibleEEBinary`. -/
theorem canonicalEEPenaltyPoint_isFeasibleEEBinary {c : ChannelStatistics d}
    (cp : CircuitPowerRates d) {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ}
    {x : NAFDVariables d} (hx : IsFeasibleEE d c sUL sDL x)
    (hFloor : 0 < effectiveCircuitPowerFloor d cp) :
    IsFeasibleEEBinary d c cp sUL sDL (canonicalEEPenaltyPoint d c cp x) ∧
      -(canonicalEEPenaltyPoint d c cp x).t ≤
        -((d.bandwidth * sumSE d c x) / effectiveCircuitAndTxPower d c cp x) := by
  obtain ⟨hbin0, hbase0, hqU, hqD⟩ := (isFeasibleSE_iff d c sUL sDL x).mp
    ((isFeasibleEE_iff d c sUL sDL x).mp hx)
  have hbase := (isFeasibleBase_iff c x).mp hbase0
  let xAbs : NAFDVariables d := { x with alpha := fun m l ↦ |x.alpha m l| }
  have hbin : IsBinaryMode xAbs := (isBinaryMode_iff xAbs).mpr ((isBinaryMode_iff x).mp hbin0)
  have hbAbs : IsFeasibleBase c xAbs := (isFeasibleBase_iff c xAbs).mpr
    ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
      fun m l ↦ by simpa [xAbs] using hbase.2.2.2.2.2 m l⟩
  have hrAbs := isFeasibleBase_to_isFeasibleRelaxedBase hbin hbAbs
  have hrel0 := isBinaryMode_isRelaxedMode hbin
  have hbm : ∀ m, 0 ≤ xAbs.b m := fun m ↦ ((isRelaxedMode_iff xAbs).mp hrel0 m).2.1
  have hvar : ∀ q, 0 ≤ xAbs.varsigma q := fun q ↦ (hbase.2.2.2.2.1 q).1
  have hul_le : ∀ l, ulSE d c x l ≤ ulSE d c xAbs l := fun l ↦
    ulSE_le_ulSE_abs c (x := x) hbm hvar l
  obtain ⟨haux_nn, haux_feas, hsurr_eq⟩ :=
    canonical_aux_feasible (c := c) hbm hvar (fun _ _ ↦ abs_nonneg _)
  have hdl_eq := dlSE_eq_of_theta' (c := c) (x := x) (y := xAbs) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hp_eq : effectiveCircuitAndTxPower d c cp xAbs = effectiveCircuitAndTxPower d c cp x := by
    rw [effectiveCircuitAndTxPower_def, effectiveCircuitAndTxPower_def]
  have hp_pos := lt_of_lt_of_le hFloor (effectiveCircuitAndTxPower_ge_floor cp hrAbs)
  have hse_le : sumSE d c x ≤ sumSE d c xAbs := by
    have hsD : ∑ k, dlSE d c xAbs k = ∑ k, dlSE d c x k := Finset.sum_congr rfl fun k _ ↦ hdl_eq k
    rw [sumSE_def, sumSE_def]; linarith [Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ hul_le l]
  have hsum_eq : (∑ l, d.bandwidth * ulSE d c xAbs l) + (∑ k, d.bandwidth * dlSE d c xAbs k) =
      d.bandwidth * sumSE d c xAbs := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, sumSE_def]; ring
  refine ⟨(isFeasibleEEBinary_iff d c cp sUL sDL _).mpr
    ⟨(isFeasibleEERelax_iff d c cp sUL sDL _).mpr
      ⟨(isFeasibleSERelax_iff d c sUL sDL _).mpr ⟨hrAbs, haux_nn, haux_feas,
          fun l ↦ (hsurr_eq l).ge, fun l ↦ (hqU l).trans (hul_le l),
          fun _ ↦ le_rfl, fun k ↦ (hqD k).trans_eq (hdl_eq k).symm⟩,
        by simp only [canonicalEEPenaltyPoint_t, canonicalEEPenaltyPoint_pHat,
            canonicalEEPenaltyPoint_se]; rw [hsum_eq, div_mul_cancel₀ _ hp_pos.ne'],
        by simp only [canonicalEEPenaltyPoint_pHat, canonicalEEPenaltyPoint_se]; exact le_rfl⟩,
      (modePenalty_nonpos_iff_isBinaryMode hrel0).mpr hbin⟩, ?_⟩
  rw [canonicalEEPenaltyPoint_t, hp_eq, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hse_le d.bandwidth_pos.le)
    (hp_eq ▸ hp_pos).le

/-- Global lower boundedness of `eePenaltyLagrangian` on `IsFeasibleEERelax`. -/
theorem bddBelow_eePenaltyLagrangian_isFeasibleEERelax {c : ChannelStatistics d}
    (cp : CircuitPowerRates d) {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ}
    (hFloor : 0 < effectiveCircuitPowerFloor d cp) {lam : ℝ} (hlam : 0 ≤ lam) :
    BddBelow ((eePenaltyLagrangian d lam) '' {p | IsFeasibleEERelax d c cp sUL sDL p}) := by
  obtain ⟨B, hB⟩ := bddBelow_sePenaltyLagrangian_isFeasibleSERelax
    (d := d) (c := c) (sUL := sUL) (sDL := sDL) (lam := 0) le_rfl
  refine ⟨-(d.bandwidth * max (-B) 0 / effectiveCircuitPowerFloor d cp), ?_⟩
  rintro _ ⟨p, hp0, rfl⟩
  have hp := (isFeasibleEERelax_iff d c cp sUL sDL p).mp hp0
  have hse := hB ⟨p.se, hp.1, rfl⟩
  rw [sePenaltyLagrangian_def, zero_mul, add_zero] at hse
  have hsum_le : (∑ l, d.bandwidth * p.se.qUL l) + (∑ k, d.bandwidth * p.se.qDL k) ≤
      d.bandwidth * max (-B) 0 := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left ((by linarith : _ ≤ -B).trans (le_max_left (-B) 0))
      d.bandwidth_pos.le
  have hrelB := (isFeasibleSERelax_iff d c sUL sDL p.se).mp hp.1 |>.1
  have hp_ge : effectiveCircuitPowerFloor d cp ≤ p.pHat :=
    (effectiveCircuitAndTxPower_ge_floor cp hrelB).trans hp.2.2
  have ht_le : p.t ≤ d.bandwidth * max (-B) 0 / effectiveCircuitPowerFloor d cp :=
    ((le_div_iff₀ (lt_of_lt_of_le hFloor hp_ge)).mpr (hp.2.1.trans hsum_le)).trans
      (div_le_div_of_nonneg_left (mul_nonneg d.bandwidth_pos.le (le_max_right (-B) 0)) hFloor hp_ge)
  have hpen : 0 ≤ lam * modePenalty p.se.x := mul_nonneg hlam
    (modePenalty_nonneg_of_isRelaxedMode ((isFeasibleRelaxedBase_iff c p.se.x).mp hrelB).1)
  rw [eePenaltyLagrangian_def]; linarith

private lemma eeEqui_t_le {c : ChannelStatistics d} (cp : CircuitPowerRates d)
    {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ}
    (hFloor : 0 < effectiveCircuitPowerFloor d cp) {x : NAFDVariables d}
    {qU : Fin d.numULUsers → ℝ} {qD : Fin d.numDLUsers → ℝ} {t pHat : ℝ}
    (hw0 : IsFeasibleEEEqui d c cp sUL sDL x qU qD t pHat) :
    IsFeasibleEE d c sUL sDL x ∧
      t ≤ (d.bandwidth * sumSE d c x) / effectiveCircuitAndTxPower d c cp x := by
  have hw := (isFeasibleEEEqui_iff d c cp sUL sDL x qU qD t pHat).mp hw0
  have hse := (isFeasibleSEEqui_iff d c sUL sDL x qU qD).mp hw.1
  have hx : IsFeasibleEE d c sUL sDL x := (isFeasibleEE_iff d c sUL sDL x).mpr
    ((isFeasibleSE_iff d c sUL sDL x).mpr ⟨hse.1, hse.2.1,
      fun l ↦ (hse.2.2.2.1 l).trans (hse.2.2.1 l),
      fun k ↦ (hse.2.2.2.2.2 k).trans (hse.2.2.2.2.1 k)⟩)
  have hr := isFeasibleBase_to_isFeasibleRelaxedBase hse.1 hse.2.1
  have hp_pos := lt_of_lt_of_le hFloor (effectiveCircuitAndTxPower_ge_floor cp hr)
  have hsum_le : (∑ l, d.bandwidth * qU l) + (∑ k, d.bandwidth * qD k) ≤
      d.bandwidth * sumSE d c x := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, sumSE_def]
    exact mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun l _ ↦ hse.2.2.1 l)
      (Finset.sum_le_sum fun k _ ↦ hse.2.2.2.2.1 k)) d.bandwidth_pos.le
  exact ⟨hx, ((le_div_iff₀ (lt_of_lt_of_le hp_pos hw.2.2)).mpr (hw.2.1.trans hsum_le)).trans
    (div_le_div_of_nonneg_left (mul_nonneg d.bandwidth_pos.le
      (sumSE_nonneg_of_isFeasibleRelaxedBase hr).2.2) hp_pos hw.2.2)⟩

private lemma nonnegAlphaLiftEE {c : ChannelStatistics d} (cp : CircuitPowerRates d)
    {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ} {p : SEPenaltyPoint d}
    (hp : IsFeasibleSERelax d c sUL sDL p) :
    let xPos : NAFDVariables d := { p.x with alpha := fun m l ↦ max 0 (p.x.alpha m l) }
    IsFeasibleRelaxedBase c xPos ∧ modePenalty xPos = modePenalty p.x ∧
      (∀ k, dlSE d c xPos k = dlSE d c p.x k) ∧
      (∀ l, ulSurrogateSE d c p.aux l ≤ ulSE d c xPos l) ∧
      effectiveCircuitAndTxPower d c cp xPos = effectiveCircuitAndTxPower d c cp p.x := by
  intro xPos; rw [isFeasibleSERelax_iff] at hp; obtain ⟨hrel0, hnn0, haux0, _⟩ := hp
  have hrel := (isFeasibleRelaxedBase_iff c p.x).mp hrel0
  have hnn := (isNonnegAux_iff p.aux).mp hnn0
  have haux := (isUplinkAuxFeasible_iff p.x p.aux).mp haux0
  have hxPos : IsFeasibleRelaxedBase c xPos := (isFeasibleRelaxedBase_iff c xPos).mpr
    ⟨(isRelaxedMode_iff xPos).mpr ((isRelaxedMode_iff p.x).mp hrel.1),
      hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2.1, fun m l ↦ by
        dsimp [xPos]; rcases le_total 0 (p.x.alpha m l) with h | h
        · rw [max_eq_right h]; exact hrel.2.2.2.2.2.2 m l
        · rw [max_eq_left h]; norm_num⟩
  have hauxPos : IsUplinkAuxFeasible xPos p.aux := (isUplinkAuxFeasible_iff xPos p.aux).mpr
    ⟨haux.1, haux.2.1, fun m l ↦ (haux.2.2.1 m l).trans
        (mul_le_mul_of_nonneg_left (le_max_right 0 (p.x.alpha m l)) (hnn.1 m l)),
      fun m l q ↦ by
        dsimp [xPos]; rcases le_total 0 (p.x.alpha m l) with h | h
        · rw [max_eq_right h]; exact haux.2.2.2.1 m l q
        · rw [max_eq_left h, mul_zero]; exact hnn.2.2.2.1 m l q,
      fun m l ↦ by
        dsimp [xPos]; rcases le_total 0 (p.x.alpha m l) with h | h
        · rw [max_eq_right h]; exact haux.2.2.2.2.1 m l
        · rw [max_eq_left h]; norm_num; exact hnn.2.2.2.2.1 m l,
      haux.2.2.2.2.2.1, haux.2.2.2.2.2.2.1, haux.2.2.2.2.2.2.2⟩
  exact ⟨hxPos, by rw [modePenalty_def, modePenalty_def],
    dlSE_eq_of_theta' rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl),
    fun l ↦ (ulSurrogateSE_le_ulSE_of_nonneg_alpha hxPos hnn0 hauxPos
      (fun _ _ ↦ le_max_left _ _) l).2.2,
    by rw [effectiveCircuitAndTxPower_def, effectiveCircuitAndTxPower_def]⟩

private lemma eeBinary_to_ee {c : ChannelStatistics d} (cp : CircuitPowerRates d)
    {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ}
    (hFloor : 0 < effectiveCircuitPowerFloor d cp) {p : EEPenaltyPoint d}
    (hp : IsFeasibleEEBinary d c cp sUL sDL p) :
    ∃ x, IsFeasibleEE d c sUL sDL x ∧
      -((d.bandwidth * sumSE d c x) / effectiveCircuitAndTxPower d c cp x) ≤ -p.t := by
  have hpb := (isFeasibleEEBinary_iff d c cp sUL sDL p).mp hp
  have hee := (isFeasibleEERelax_iff d c cp sUL sDL p).mp hpb.1
  have hse := (isFeasibleSERelax_iff d c sUL sDL p.se).mp hee.1
  obtain ⟨hxPos, hpen_eq, hdl_eq, hul_le, hp_pos_eq⟩ := nonnegAlphaLiftEE cp hee.1
  let xPos : NAFDVariables d := { p.se.x with alpha := fun m l ↦ max 0 (p.se.x.alpha m l) }
  have hbinPos := (modePenalty_nonpos_iff_isBinaryMode
    ((isFeasibleRelaxedBase_iff c _).mp hxPos).1).mp (hpen_eq.trans_le hpb.2)
  have hrPos := (isFeasibleRelaxedBase_iff c xPos).mp hxPos
  let xClean : NAFDVariables d :=
    { xPos with theta := fun m k ↦ if xPos.a m = 0 then 0 else xPos.theta m k }
  have hth_eq : ∀ m k, xPos.a m = 0 → gammaDL c m k * (xPos.theta m k) ^ 2 = 0 := fun m k ha0 ↦ by
    have hle := hrPos.2.2.2.1 m k; rw [ha0] at hle
    nlinarith [mul_nonneg (gammaDL_nonneg c m k) (sq_nonneg (xPos.theta m k)), ant_pos' d]
  have hth_mul : ∀ m k, xClean.theta m k * gammaDL c m k = xPos.theta m k * gammaDL c m k :=
    fun m k ↦ by
      dsimp [xClean]; split_ifs with ha0
      · rcases mul_eq_zero.mp (hth_eq m k ha0) with hg | hs
        · simp [hg]
        · simp [sq_eq_zero_iff.mp hs]
      · rfl
  have hth_sq : ∀ m k, (xClean.theta m k) ^ 2 * gammaDL c m k =
      (xPos.theta m k) ^ 2 * gammaDL c m k := fun m k ↦ by
    dsimp [xClean]; split_ifs with ha0
    · rw [sq, zero_mul, zero_mul, mul_comm, hth_eq m k ha0]
    · rfl
  have hbClean : IsFeasibleBase c xClean := (isFeasibleBase_iff c _).mpr ⟨hrPos.2.1,
    fun m k ↦ by dsimp [xClean]; split_ifs <;> [exact le_rfl; exact hrPos.2.2.1 m k],
    fun m ha0 k ↦ by have ha0' : xPos.a m = 0 := ha0; simp only [xClean, ha0', ↓reduceIte],
    fun m ↦ le_trans (Finset.sum_le_sum fun k _ ↦ by
      dsimp [xClean]; split_ifs
      · rw [sq, mul_zero, mul_zero]; exact mul_nonneg (gammaDL_nonneg c m k) (sq_nonneg _)
      · exact le_rfl) (hrPos.2.2.2.2.1 m),
    hrPos.2.2.2.2.2.1, hrPos.2.2.2.2.2.2⟩
  have hdlClean := dlSE_eq_of_theta' (x := xPos) (y := xClean) rfl hth_mul hth_sq
  have hulClean := ulSE_eq_of_terms' (x := xPos) (y := xClean) rfl (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) hth_sq
  have hpClean : effectiveCircuitAndTxPower d c cp xClean =
      effectiveCircuitAndTxPower d c cp xPos := by
    rw [effectiveCircuitAndTxPower_def, effectiveCircuitAndTxPower_def]
    have hpow : ∀ m, (∑ k, gammaDL c m k * (xClean.theta m k) ^ 2) =
        ∑ k, gammaDL c m k * (xPos.theta m k) ^ 2 := fun m ↦ Finset.sum_congr rfl fun k _ ↦ by
      have h := hth_sq m k; linear_combination h
    have ha : xClean.a = xPos.a := rfl; have hb : xClean.b = xPos.b := rfl
    have hv : xClean.varsigma = xPos.varsigma := rfl; simp_rw [hpow, ha, hb, hv]
  have hbinClean : IsBinaryMode xClean := (isBinaryMode_iff xClean).mpr
    ((isBinaryMode_iff xPos).mp hbinPos)
  have hrClean := isFeasibleBase_to_isFeasibleRelaxedBase hbinClean hbClean
  have hp_clean_pos := lt_of_lt_of_le hFloor (effectiveCircuitAndTxPower_ge_floor cp hrClean)
  have hp_hat_ge : effectiveCircuitAndTxPower d c cp xClean ≤ p.pHat := by
    rw [hpClean, hp_pos_eq]; exact hee.2.2
  have hsum_le : (∑ l, d.bandwidth * p.se.qUL l) + (∑ k, d.bandwidth * p.se.qDL k) ≤
      d.bandwidth * sumSE d c xClean := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, sumSE_def]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (Finset.sum_le_sum fun l _ ↦ (hse.2.2.2.1 l).trans ((hul_le l).trans_eq (hulClean l).symm))
      (Finset.sum_le_sum fun k _ ↦
        (hse.2.2.2.2.2.1 k).trans_eq ((hdl_eq k).symm.trans (hdlClean k).symm))) d.bandwidth_pos.le
  exact ⟨xClean, (isFeasibleEE_iff d c sUL sDL xClean).mpr
    ((isFeasibleSE_iff d c sUL sDL xClean).mpr
      ⟨hbinClean, hbClean,
        fun l ↦ (hse.2.2.2.2.1 l).trans ((hse.2.2.2.1 l).trans ((hul_le l).trans_eq
          (hulClean l).symm)),
        fun k ↦ (hse.2.2.2.2.2.2 k).trans ((hse.2.2.2.2.2.1 k).trans_eq
          ((hdl_eq k).symm.trans (hdlClean k).symm))⟩),
    neg_le_neg (((le_div_iff₀ (lt_of_lt_of_le hp_clean_pos hp_hat_ge)).mpr
      (hee.2.1.trans hsum_le)).trans (div_le_div_of_nonneg_left
      (mul_nonneg d.bandwidth_pos.le (sumSE_nonneg_of_isFeasibleRelaxedBase hrClean).2.2)
      hp_clean_pos hp_hat_ge))⟩

/-- Exact equality of optimal values across `\eqref{P:EE:fullbh:1}`, `\eqref{P:EE:fullbh:2}`
(`IsFeasibleEEEqui`), and `\eqref{P:EE:fullbh:3}` (`IsFeasibleEEBinary`). -/
theorem optimalValue_equivalence_EE {c : ChannelStatistics d} (cp : CircuitPowerRates d)
    {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ}
    (hFloor : 0 < effectiveCircuitPowerFloor d cp) (hFeas : ∃ x, IsFeasibleEE d c sUL sDL x) :
    sInf ((fun w : NAFDVariables d × (Fin d.numULUsers → ℝ) × (Fin d.numDLUsers → ℝ) ×
          ℝ × ℝ ↦ -w.2.2.2.1) ''
        {w | IsFeasibleEEEqui d c cp sUL sDL w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2}) =
      -sSup ((fun x ↦ (d.bandwidth * sumSE d c x) / effectiveCircuitAndTxPower d c cp x) ''
        {x | IsFeasibleEE d c sUL sDL x}) ∧
    sInf ((fun p : EEPenaltyPoint d ↦ -p.t) '' {p | IsFeasibleEEBinary d c cp sUL sDL p}) =
      -sSup ((fun x ↦ (d.bandwidth * sumSE d c x) / effectiveCircuitAndTxPower d c cp x) ''
        {x | IsFeasibleEE d c sUL sDL x}) := by
  obtain ⟨x₀, hx₀⟩ := hFeas
  have hBddBin : BddBelow ((fun p : EEPenaltyPoint d ↦ -p.t) ''
      {p | IsFeasibleEEBinary d c cp sUL sDL p}) := by
    obtain ⟨B, hB⟩ := bddBelow_eePenaltyLagrangian_isFeasibleEERelax
      (d := d) (c := c) cp (sUL := sUL) (sDL := sDL) hFloor (lam := 0) le_rfl
    refine ⟨B, ?_⟩; rintro _ ⟨p, hp, rfl⟩
    have h1 := hB ⟨p, ((isFeasibleEEBinary_iff d c cp sUL sDL p).mp hp).1, rfl⟩
    rwa [eePenaltyLagrangian_def, zero_mul, add_zero] at h1
  have hBddSup : BddAbove ((fun x ↦ (d.bandwidth * sumSE d c x) /
      effectiveCircuitAndTxPower d c cp x) '' {x | IsFeasibleEE d c sUL sDL x}) := by
    obtain ⟨Bbin, hBbin⟩ := hBddBin; refine ⟨-Bbin, ?_⟩; rintro _ ⟨x, hx, rfl⟩
    have hc := canonicalEEPenaltyPoint_isFeasibleEEBinary cp hx hFloor
    linarith [hBbin ⟨canonicalEEPenaltyPoint d c cp x, hc.1, rfl⟩, hc.2]
  have hBddEqui : BddBelow ((fun w : NAFDVariables d × (Fin d.numULUsers → ℝ) ×
        (Fin d.numDLUsers → ℝ) × ℝ × ℝ ↦ -w.2.2.2.1) ''
      {w | IsFeasibleEEEqui d c cp sUL sDL w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2}) := by
    obtain ⟨UB, hUB⟩ := hBddSup; refine ⟨-UB, ?_⟩
    rintro _ ⟨⟨x, qU, qD, t, pHat⟩, hw0, rfl⟩
    obtain ⟨hx, ht_le⟩ := eeEqui_t_le cp hFloor hw0
    have h1 := hUB ⟨x, hx, rfl⟩; dsimp only; linarith
  have hp₀ := (canonicalEEPenaltyPoint_isFeasibleEEBinary cp hx₀ hFloor).1
  have mkEqui : ∀ x, IsFeasibleEE d c sUL sDL x →
      IsFeasibleEEEqui d c cp sUL sDL x (ulSE d c x) (dlSE d c x)
        ((d.bandwidth * sumSE d c x) / effectiveCircuitAndTxPower d c cp x)
        (effectiveCircuitAndTxPower d c cp x) := fun x hx ↦ by
    have hx' := (isFeasibleSE_iff d c sUL sDL x).mp ((isFeasibleEE_iff d c sUL sDL x).mp hx)
    have hr := isFeasibleBase_to_isFeasibleRelaxedBase hx'.1 hx'.2.1
    have hp_pos := lt_of_lt_of_le hFloor (effectiveCircuitAndTxPower_ge_floor cp hr)
    have hsum_eq : (∑ l, d.bandwidth * ulSE d c x l) + (∑ k, d.bandwidth * dlSE d c x k) =
        d.bandwidth * sumSE d c x := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, sumSE_def]; ring
    exact (isFeasibleEEEqui_iff d c cp sUL sDL x _ _ _ _).mpr
      ⟨(isFeasibleSEEqui_iff d c sUL sDL x _ _).mpr
        ⟨hx'.1, hx'.2.1, fun _ ↦ le_rfl, hx'.2.2.1, fun _ ↦ le_rfl, hx'.2.2.2⟩,
       by rw [hsum_eq, div_mul_cancel₀ _ hp_pos.ne'], le_rfl⟩
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rw [le_neg]; refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_; rintro _ ⟨x, hx, rfl⟩
    linarith [csInf_le hBddEqui ⟨(x, ulSE d c x, dlSE d c x,
      (d.bandwidth * sumSE d c x) / effectiveCircuitAndTxPower d c cp x,
      effectiveCircuitAndTxPower d c cp x), mkEqui x hx, rfl⟩]
  · refine le_csInf ⟨_, ⟨(x₀, ulSE d c x₀, dlSE d c x₀,
        (d.bandwidth * sumSE d c x₀) / effectiveCircuitAndTxPower d c cp x₀,
        effectiveCircuitAndTxPower d c cp x₀), mkEqui x₀ hx₀, rfl⟩⟩ ?_
    rintro _ ⟨⟨x, qU, qD, t, pHat⟩, hw0, rfl⟩
    obtain ⟨hx, ht_le⟩ := eeEqui_t_le cp hFloor hw0
    have hs := le_csSup hBddSup ⟨x, hx, rfl⟩; dsimp only; linarith
  · rw [le_neg]; refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_; rintro _ ⟨x, hx, rfl⟩
    have hc := canonicalEEPenaltyPoint_isFeasibleEEBinary cp hx hFloor
    linarith [csInf_le hBddBin ⟨canonicalEEPenaltyPoint d c cp x, hc.1, rfl⟩, hc.2]
  · refine le_csInf ⟨_, ⟨canonicalEEPenaltyPoint d c cp x₀, hp₀, rfl⟩⟩ ?_
    rintro _ ⟨p, hp, rfl⟩; obtain ⟨x, hx, hle⟩ := eeBinary_to_ee cp hFloor hp
    linarith [le_csSup hBddSup ⟨x, hx, rfl⟩]

end EEEquivalences

/-! ### 3. Coordinate Space `ιEE d`, Compactness, and Proposition 2 -/

section Proposition2AndGaps
variable {d : CellFreeDimensions}

/-- Finite coordinate index type for `EEPenaltyPoint d`, matching `ιSE d ⊕ Unit ⊕ Unit`
(`A_v + 2` variables). -/
abbrev ιEE (d : CellFreeDimensions) : Type := ιSE d ⊕ Unit ⊕ Unit

/-- Coordinate map from `EEPenaltyPoint d` into `ιEE d → ℝ`. -/
def toEEVec (p : EEPenaltyPoint d) : ιEE d → ℝ
  | Sum.inl i => toSEVec p.se i
  | Sum.inr (Sum.inl ()) => p.t
  | Sum.inr (Sum.inr ()) => p.pHat

/-- Inverse coordinate map reconstructing `EEPenaltyPoint d` from `ιEE d → ℝ`. -/
def fromEEVec (v : ιEE d → ℝ) : EEPenaltyPoint d where
  se := fromSEVec (fun i ↦ v (Sum.inl i))
  t := v (Sum.inr (Sum.inl ()))
  pHat := v (Sum.inr (Sum.inr ()))

@[simp] theorem fromEEVec_toEEVec (p : EEPenaltyPoint d) : fromEEVec (toEEVec p) = p := by
  cases p; simp [fromEEVec, toEEVec, fromSEVec_toSEVec]

@[simp] theorem toEEVec_fromEEVec (v : ιEE d → ℝ) : toEEVec (fromEEVec v) = v := by
  ext idx; rcases idx with i | ⟨⟩ | ⟨⟩
  · change toSEVec (fromSEVec fun j ↦ v (Sum.inl j)) i = v (Sum.inl i); simp
  · rfl
  · rfl

/-- Equivalence `EEPenaltyPoint d ≃ (ιEE d → ℝ)`. -/
def eeVecEquiv (d : CellFreeDimensions) : EEPenaltyPoint d ≃ (ιEE d → ℝ) where
  toFun := toEEVec
  invFun := fromEEVec
  left_inv := fromEEVec_toEEVec
  right_inv := toEEVec_fromEEVec

@[simp] theorem eeVecEquiv_apply (p : EEPenaltyPoint d) : eeVecEquiv d p = toEEVec p := by rfl
@[simp] theorem eeVecEquiv_symm_apply (v : ιEE d → ℝ) : (eeVecEquiv d).symm v = fromEEVec v := by
  rfl
@[simp] theorem fromEEVec_se (v : ιEE d → ℝ) :
    (fromEEVec v).se = fromSEVec (fun i ↦ v (Sum.inl i)) := by rfl
@[simp] theorem fromEEVec_t (v : ιEE d → ℝ) : (fromEEVec v).t = v (Sum.inr (Sum.inl ())) := by rfl
@[simp] theorem fromEEVec_pHat (v : ιEE d → ℝ) :
    (fromEEVec v).pHat = v (Sum.inr (Sum.inr ())) := by rfl

/-- Exact dimension count of `ιEE d` when `K_u = K_d = K` (`card_ιSE + 2`). -/
theorem card_ιEE {K : ℕ} (hKu : d.numULUsers = K) (hKd : d.numDLUsers = K) :
    Fintype.card (ιEE d) =
      2 * d.numAPs + 3 * K + 8 * d.numAPs * K + d.numAPs * K ^ 2 +
        d.numAPs ^ 2 * K ^ 2 + 2 := by
  simp only [ιEE, Fintype.card_sum, Fintype.card_punit, card_ιSE hKu hKd]

private def seProj (d : CellFreeDimensions) : (ιEE d → ℝ) → (ιSE d → ℝ) :=
  fun v i ↦ v (Sum.inl i)

private lemma continuous_seProj : Continuous (seProj d) :=
  continuous_pi fun i ↦ continuous_apply (Sum.inl i)

/-- Continuity of `eePenaltyLagrangian` on `ιEE d → ℝ`. -/
theorem continuous_eePenaltyLagrangian (lam : ℝ) :
    Continuous (fun v : ιEE d → ℝ ↦ eePenaltyLagrangian d lam (fromEEVec v)) := by
  simp only [eePenaltyLagrangian_def, fromEEVec_t, fromEEVec_se]
  exact (continuous_apply (Sum.inr (Sum.inl ()))).neg.add
    (continuous_const.mul (contDiff_modePenalty.continuous.comp continuous_seProj))

private lemma isClosed_and {p q : (ιEE d → ℝ) → Prop}
    (hp : IsClosed {v | p v}) (hq : IsClosed {v | q v}) : IsClosed {v | p v ∧ q v} :=
  hp.inter hq

private lemma isClosed_forall {α : Type*} {p : α → (ιEE d → ℝ) → Prop}
    (h : ∀ a, IsClosed {v | p a v}) : IsClosed {v | ∀ a, p a v} := by
  rw [show {v | ∀ a, p a v} = ⋂ a, {v | p a v} by ext; simp]
  exact isClosed_iInter h

private lemma continuousAt_logb_ratio_ee {f g : (ιEE d → ℝ) → ℝ} {v : ιEE d → ℝ}
    (hf : ContinuousAt f v) (hg : ContinuousAt g v) (hg_pos : 0 < g v) :
    ContinuousAt (fun w ↦ prelogFactor d * Real.logb 2 (1 + (f w) ^ 2 / g w)) v := by
  have h1 : ContinuousAt (fun w ↦ 1 + (f w) ^ 2 / g w) v :=
    continuousAt_const.add ((hf.pow 2).div hg hg_pos.ne')
  have hpos : 0 < 1 + (f v) ^ 2 / g v := by positivity
  simp only [Real.logb]
  exact continuousAt_const.mul ((ContinuousAt.comp (g := Real.log)
    (f := fun w ↦ 1 + (f w) ^ 2 / g w) (Real.continuousAt_log hpos.ne') h1).div_const _)

private lemma isClosed_eeS0 (c : ChannelStatistics d) (cp : CircuitPowerRates d)
    (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ) (δ R δP RP : ℝ) :
    IsClosed {v : ιEE d → ℝ |
      IsFeasibleRelaxedBase c (fromEEVec v).se.x ∧ IsNonnegAux (fromEEVec v).se.aux ∧
      IsUplinkAuxFeasible (fromEEVec v).se.x (fromEEVec v).se.aux ∧
      (∀ l, sUL l ≤ (fromEEVec v).se.qUL l) ∧ (∀ k, sDL k ≤ (fromEEVec v).se.qDL k) ∧
      (∀ l, δ ≤ ulSurrogateDenom c (fromEEVec v).se.aux l) ∧
      IsCompactAuxBox R (fromEEVec v).se ∧
      (fromEEVec v).t * (fromEEVec v).pHat ≤
        (∑ l, d.bandwidth * (fromEEVec v).se.qUL l) +
          (∑ k, d.bandwidth * (fromEEVec v).se.qDL k) ∧
      effectiveCircuitAndTxPower d c cp (fromEEVec v).se.x ≤ (fromEEVec v).pHat ∧
      0 ≤ (fromEEVec v).t ∧ δP ≤ (fromEEVec v).pHat ∧ (fromEEVec v).pHat ≤ RP} := by
  simp only [isFeasibleRelaxedBase_iff, isRelaxedMode_iff, isNonnegAux_iff,
    isUplinkAuxFeasible_iff, isCompactAuxBox_iff, fromEEVec_se, fromEEVec_t, fromEEVec_pHat,
    fromSEVec_a, fromSEVec_b, fromSEVec_theta, fromSEVec_varsigma, fromSEVec_alpha,
    fromSEVec_qUL, fromSEVec_qDL, fromSEVec_omega, fromSEVec_omegaBar, fromSEVec_omegaTilde,
    fromSEVec_omegaHat, fromSEVec_alphaTilde, fromSEVec_alphaHat, fromSEVec_etaBar,
    fromSEVec_etaHat]
  repeat' (first | refine isClosed_and ?_ ?_ | refine isClosed_forall fun _ ↦ ?_)
  all_goals first
    | exact isClosed_le continuous_const
        ((contDiff_ulSurrogateDenom c _).continuous.comp continuous_seProj)
    | exact isClosed_le ((contDiff_effectiveCircuitAndTxPower c cp).continuous.comp
        continuous_seProj) (continuous_apply _)
    | exact isClosed_le (continuous_finsetSum _ fun _ _ ↦ by fun_prop) continuous_const
    | exact isClosed_le (by fun_prop)
        ((continuous_finsetSum _ fun _ _ ↦ by fun_prop).add
          (continuous_finsetSum _ fun _ _ ↦ by fun_prop))
    | exact isClosed_le (by fun_prop) (by fun_prop)
    | exact isClosed_eq (by fun_prop) (by fun_prop)

/-- Compactness of `{v : ιEE d → ℝ | IsFeasibleEERelaxCompact ...}` for `0 < δ`, `0 < δP`. -/
theorem isCompact_isFeasibleEERelaxCompact (c : ChannelStatistics d) (cp : CircuitPowerRates d)
    (sUL : Fin d.numULUsers → ℝ) (sDL : Fin d.numDLUsers → ℝ) {δ R δP RP : ℝ}
    (hδ : 0 < δ) (hδP : 0 < δP) :
    IsCompact
      {v : ιEE d → ℝ | IsFeasibleEERelaxCompact d c cp sUL sDL δ R δP RP (fromEEVec v)} := by
  let U_DL : Fin d.numDLUsers → ℝ := fun k ↦ prelogFactor d * Real.logb 2
    (1 + ((d.numAntennas : ℝ) * Real.sqrt c.dlMaxPower * ∑ m, |R| * gammaDL c m k) ^ 2)
  let U_UL : Fin d.numULUsers → ℝ := fun l ↦ prelogFactor d * Real.logb 2
    (1 + (Real.sqrt ((d.numAntennas : ℝ) * c.ulMaxPower) * ∑ m, gammaUL c m l) ^ 2 / δ)
  let U_T : ℝ :=
    ((∑ l, d.bandwidth * max (U_UL l) 0) + (∑ k, d.bandwidth * max (U_DL k) 0)) / δP
  let lo : ιEE d → ℝ := fun idx ↦ match idx with
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr _))))) => -1
    | Sum.inl (Sum.inr (Sum.inl l)) => sUL l
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl k))) => sDL k
    | Sum.inr (Sum.inr ()) => δP
    | _ => 0
  let hi : ιEE d → ℝ := fun idx ↦ match idx with
    | Sum.inl (Sum.inl (Sum.inl _)) | Sum.inl (Sum.inl (Sum.inr (Sum.inl _)))
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))))
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))))
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))))) => 1
    | Sum.inl (Sum.inr (Sum.inl l)) => U_UL l
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl k))) => U_DL k
    | Sum.inr (Sum.inl ()) => U_T
    | Sum.inr (Sum.inr ()) => RP
    | _ => |R|
  refine (isCompact_univ_pi fun i ↦ isCompact_Icc (a := lo i) (b := hi i)).of_isClosed_subset
    ?_ ?_
  · let S0 := {v : ιEE d → ℝ |
      IsFeasibleRelaxedBase c (fromEEVec v).se.x ∧ IsNonnegAux (fromEEVec v).se.aux ∧
      IsUplinkAuxFeasible (fromEEVec v).se.x (fromEEVec v).se.aux ∧
      (∀ l, sUL l ≤ (fromEEVec v).se.qUL l) ∧ (∀ k, sDL k ≤ (fromEEVec v).se.qDL k) ∧
      (∀ l, δ ≤ ulSurrogateDenom c (fromEEVec v).se.aux l) ∧
      IsCompactAuxBox R (fromEEVec v).se ∧
      (fromEEVec v).t * (fromEEVec v).pHat ≤
        (∑ l, d.bandwidth * (fromEEVec v).se.qUL l) +
          (∑ k, d.bandwidth * (fromEEVec v).se.qDL k) ∧
      effectiveCircuitAndTxPower d c cp (fromEEVec v).se.x ≤ (fromEEVec v).pHat ∧
      0 ≤ (fromEEVec v).t ∧ δP ≤ (fromEEVec v).pHat ∧ (fromEEVec v).pHat ≤ RP}
    let S := {v ∈ S0 | (∀ l, (fromEEVec v).se.qUL l ≤ ulSurrogateSE d c (fromEEVec v).se.aux l) ∧
      (∀ k, (fromEEVec v).se.qDL k ≤ dlSE d c (fromEEVec v).se.x k)}
    have hEq : {v : ιEE d → ℝ | IsFeasibleEERelaxCompact d c cp sUL sDL δ R δP RP (fromEEVec v)} =
        S := by
      ext v; simp only [Set.mem_ofPred_eq, isFeasibleEERelaxCompact_iff, isFeasibleEERelax_iff,
        isFeasibleSERelaxCompact_iff, isFeasibleSERelax_iff, S, S0]; tauto
    rw [hEq, isClosed_iff_clusterPt]; intro v hv
    have hvS0 : v ∈ S0 := isClosed_iff_clusterPt.mp (isClosed_eeS0 c cp sUL sDL δ R δP RP) v
      (hv.mono (Filter.principal_mono.mpr (Set.sep_subset _ _)))
    have := hv.neBot; have hvS0' := hvS0; simp only [S0, Set.mem_ofPred_eq] at hvS0'
    refine ⟨hvS0, fun l ↦ ?_, fun k ↦ ?_⟩
    · have hcont : ContinuousAt (fun w : ιEE d → ℝ ↦
          (fromEEVec w).se.qUL l - ulSurrogateSE d c (fromEEVec w).se.aux l) v := by
        simp only [ulSurrogateSE_def, fromEEVec_se, fromSEVec_qUL]
        exact (continuous_apply _).continuousAt.sub <| continuousAt_logb_ratio_ee
          ((contDiff_ulSurrogateNum c l).continuous.comp continuous_seProj).continuousAt
          ((contDiff_ulSurrogateDenom c l).continuous.comp continuous_seProj).continuousAt
          (lt_of_lt_of_le hδ (hvS0'.2.2.2.2.2.1 l))
      exact sub_nonpos.mp (le_of_tendsto (hcont.tendsto.mono_left inf_le_left)
        (Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun w hw ↦ by
          have hw' : w ∈ S := hw; simp only [S, Set.mem_sep_iff] at hw'
          exact sub_nonpos.mpr (hw'.2.1 l))))
    · have hvRel := (isFeasibleRelaxedBase_iff c (fromEEVec v).se.x).mp hvS0'.1
      have hcont : ContinuousAt
          (fun w : ιEE d → ℝ ↦ (fromEEVec w).se.qDL k - dlSE d c (fromEEVec w).se.x k) v := by
        simp only [dlSE_def, dlSINR_def, fromEEVec_se, fromSEVec_qDL]
        exact (continuous_apply _).continuousAt.sub <| continuousAt_logb_ratio_ee
          ((contDiff_dlSignalStrength c k).continuous.comp continuous_seProj).continuousAt
          ((contDiff_dlInterferencePlusNoise c k).continuous.comp continuous_seProj).continuousAt
          (dlInterferencePlusNoise_pos c (fromEEVec v).se.x (fun l ↦ (hvRel.2.2.2.2.2.1 l).1) k)
      exact sub_nonpos.mp (le_of_tendsto (hcont.tendsto.mono_left inf_le_left)
        (Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun w hw ↦ by
          have hw' : w ∈ S := hw; simp only [S, Set.mem_sep_iff] at hw'
          exact sub_nonpos.mpr (hw'.2.2 k))))
  · intro v hv idx _
    obtain ⟨hEERelax, hSERelC, ht_nn, hp_lo, hp_hi⟩ :=
      (isFeasibleEERelaxCompact_iff d c cp sUL sDL δ R δP RP _).mp hv
    obtain ⟨_, htProd, _⟩ := (isFeasibleEERelax_iff d c cp sUL sDL _).mp hEERelax
    obtain ⟨hSERelax, hDen, hBox⟩ := (isFeasibleSERelaxCompact_iff d c sUL sDL δ R _).mp hSERelC
    obtain ⟨hBase, hNn, hAux, hqU_le, hqU_ge, hqD_le, hqD_ge⟩ :=
      (isFeasibleSERelax_iff d c sUL sDL _).mp hSERelax
    obtain ⟨hMode, _, hTh_nn, _, _, hVar, hAl_sq⟩ := (isFeasibleRelaxedBase_iff c _).mp hBase
    rw [isRelaxedMode_iff] at hMode; rw [isNonnegAux_iff] at hNn
    rw [isUplinkAuxFeasible_iff] at hAux; rw [isCompactAuxBox_iff] at hBox
    have hAl_abs : ∀ m l, |(fromEEVec v).se.x.alpha m l| ≤ 1 := fun m l ↦ by
      nlinarith [hAl_sq m l, abs_nonneg ((fromEEVec v).se.x.alpha m l)]
    have hOm_le : ∀ m l, (fromEEVec v).se.aux.omega m l ≤ 1 := fun m l ↦ by
      have h1 : ((fromEEVec v).se.aux.omega m l) ^ 2 ≤ 1 :=
        (hAux.1 m l).trans (by nlinarith [hMode m, hVar l])
      nlinarith [hNn.1 m l]
    have hOmT_le : ∀ m l, (fromEEVec v).se.aux.omegaTilde m l ≤ 1 := fun m l ↦
      (hAux.2.2.1 m l).trans (by
        nlinarith [hNn.1 m l, hOm_le m l, le_abs_self ((fromEEVec v).se.x.alpha m l), hAl_abs m l])
    have hqU_ub : ∀ l, (fromEEVec v).se.qUL l ≤ U_UL l := fun l ↦ by
      refine (hqU_le l).trans ?_; rw [ulSurrogateSE_def]
      refine mul_le_mul_of_nonneg_left (logb_two_le'
        (div_nonneg (sq_nonneg _) (lt_of_lt_of_le hδ (hDen l)).le) ?_) (prelogFactor_pos d).le
      have hN_nn : 0 ≤ ulSurrogateNum c (fromEEVec v).se.aux l := by
        rw [ulSurrogateNum_def]; exact mul_nonneg (Real.sqrt_nonneg _)
          (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hNn.2.2.1 m l) (gammaUL_nonneg c m l))
      have hN_le : ulSurrogateNum c (fromEEVec v).se.aux l ≤
          Real.sqrt ((d.numAntennas : ℝ) * c.ulMaxPower) * ∑ m, gammaUL c m l := by
        rw [ulSurrogateNum_def]; exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun m _ ↦ mul_le_of_le_one_left (gammaUL_nonneg c m l) (hOmT_le m l))
          (Real.sqrt_nonneg _)
      exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hN_nn hN_le 2) hδ (hDen l)
    have hqD_ub : ∀ k, (fromEEVec v).se.qDL k ≤ U_DL k := fun k ↦ by
      refine (hqD_le k).trans ?_; rw [dlSE_def]
      refine mul_le_mul_of_nonneg_left (logb_two_le' (by
        rw [dlSINR_def]; exact div_nonneg (sq_nonneg _)
          (dlInterferencePlusNoise_pos c (fromEEVec v).se.x (fun l ↦ (hVar l).1) k).le) ?_)
        (prelogFactor_pos d).le
      rw [dlSINR_def]
      have hden1 : 1 ≤ dlInterferencePlusNoise c (fromEEVec v).se.x k := by
        rw [dlInterferencePlusNoise_def]
        have ha := mul_nonneg (mul_nonneg c.dlMaxPower_pos.le (Nat.cast_nonneg d.numAntennas))
          (Finset.sum_nonneg fun k' (_ : k' ∈ Finset.univ) ↦ Finset.sum_nonneg
            fun m (_ : m ∈ Finset.univ) ↦ mul_nonneg (mul_nonneg
              (sq_nonneg ((fromEEVec v).se.x.theta m k')) (c.betaDL_nonneg m k))
              (gammaDL_nonneg c m k'))
        have hb := mul_nonneg c.ulMaxPower_pos.le (Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) ↦
          mul_nonneg (hVar l).1 (c.betaDU_nonneg k l))
        linarith
      refine (div_le_self (sq_nonneg _) hden1).trans (pow_le_pow_left₀ (by
        rw [dlSignalStrength_def]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Real.sqrt_nonneg _)) (Finset.sum_nonneg fun m _ ↦
            mul_nonneg (hTh_nn m k) (gammaDL_nonneg c m k))) (by
        rw [dlSignalStrength_def]; exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
            ((hBox.1 m k).trans (le_abs_self R)) (gammaDL_nonneg c m k))
          (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))) 2)
    rcases idx with ((m | m | ⟨m, k⟩ | l | ⟨m, l⟩) | l | k |
      (⟨m, l⟩ | ⟨m, q⟩ | ⟨m, l⟩ | ⟨m, l, q⟩ | ⟨m, l⟩ | ⟨m, l⟩ | ⟨i, k⟩ | ⟨m, i, l, k⟩)) |
      ⟨⟩ | ⟨⟩ <;> dsimp only [lo, hi]
    · exact ⟨by simpa only [fromEEVec_se, fromSEVec_a] using (hMode m).1.1,
        by simpa only [fromEEVec_se, fromSEVec_a] using (hMode m).1.2⟩
    · exact ⟨by simpa only [fromEEVec_se, fromSEVec_b] using (hMode m).2.1,
        by simpa only [fromEEVec_se, fromSEVec_b] using (hMode m).2.2⟩
    · exact ⟨by simpa only [fromEEVec_se, fromSEVec_theta] using hTh_nn m k,
        by simpa only [fromEEVec_se, fromSEVec_theta] using (hBox.1 m k).trans (le_abs_self R)⟩
    · exact ⟨by simpa only [fromEEVec_se, fromSEVec_varsigma] using (hVar l).1,
        by simpa only [fromEEVec_se, fromSEVec_varsigma] using (hVar l).2⟩
    · have ha := abs_le.mp (hAl_abs m l)
      exact ⟨by simpa only [fromEEVec_se, fromSEVec_alpha] using ha.1,
        by simpa only [fromEEVec_se, fromSEVec_alpha] using ha.2⟩
    · exact ⟨by simpa only [fromEEVec_se, fromSEVec_qUL] using hqU_ge l,
        by simpa only [fromEEVec_se, fromSEVec_qUL] using hqU_ub l⟩
    · exact ⟨by simpa only [fromEEVec_se, fromSEVec_qDL] using hqD_ge k,
        by simpa only [fromEEVec_se, fromSEVec_qDL] using hqD_ub k⟩
    · exact ⟨by simpa only [fromEEVec_se, fromSEVec_omega] using hNn.1 m l,
        by simpa only [fromEEVec_se, fromSEVec_omega] using hOm_le m l⟩
    · exact ⟨by simpa only [fromEEVec_se, fromSEVec_omegaBar] using hNn.2.1 m q,
        by simpa only [fromEEVec_se, fromSEVec_omegaBar] using (hBox.2.1 m q).trans (le_abs_self R)⟩
    · exact ⟨by simpa only [fromEEVec_se, fromSEVec_omegaTilde] using hNn.2.2.1 m l,
        by simpa only [fromEEVec_se, fromSEVec_omegaTilde] using hOmT_le m l⟩
    · exact ⟨by simpa only [fromEEVec_se, fromSEVec_omegaHat] using hNn.2.2.2.1 m l q,
        by simpa only [fromEEVec_se, fromSEVec_omegaHat] using
          (hBox.2.2.1 m l q).trans (le_abs_self R)⟩
    · exact ⟨by simpa only [fromEEVec_se, fromSEVec_alphaTilde] using hNn.2.2.2.2.1 m l,
        by simpa only [fromEEVec_se, fromSEVec_alphaTilde] using
          (hBox.2.2.2.1 m l).trans (le_abs_self R)⟩
    · exact ⟨by simpa only [fromEEVec_se, fromSEVec_alphaHat] using hNn.2.2.2.2.2.1 m l,
        by simpa only [fromEEVec_se, fromSEVec_alphaHat] using
          (hBox.2.2.2.2.1 m l).trans (le_abs_self R)⟩
    · exact ⟨by simpa only [fromEEVec_se, fromSEVec_etaBar] using hNn.2.2.2.2.2.2.1 i k,
        by simpa only [fromEEVec_se, fromSEVec_etaBar] using
          (hBox.2.2.2.2.2.1 i k).trans (le_abs_self R)⟩
    · exact ⟨by simpa only [fromEEVec_se, fromSEVec_etaHat] using hNn.2.2.2.2.2.2.2 m i l k,
        by simpa only [fromEEVec_se, fromSEVec_etaHat] using
          (hBox.2.2.2.2.2.2 m i l k).trans (le_abs_self R)⟩
    · refine ⟨by simpa only [fromEEVec_t] using ht_nn, ?_⟩
      rw [← fromEEVec_t v]
      have hsum_le : (∑ l, d.bandwidth * (fromEEVec v).se.qUL l) +
            (∑ k, d.bandwidth * (fromEEVec v).se.qDL k) ≤
          (∑ l, d.bandwidth * max (U_UL l) 0) + (∑ k, d.bandwidth * max (U_DL k) 0) :=
        add_le_add (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
          ((hqU_ub l).trans (le_max_left _ _)) d.bandwidth_pos.le)
          (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            ((hqD_ub k).trans (le_max_left _ _)) d.bandwidth_pos.le)
      have hnum_nn : 0 ≤ (∑ l, d.bandwidth * max (U_UL l) 0) +
          (∑ k, d.bandwidth * max (U_DL k) 0) := add_nonneg
        (Finset.sum_nonneg fun l _ ↦ mul_nonneg d.bandwidth_pos.le (le_max_right _ _))
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg d.bandwidth_pos.le (le_max_right _ _))
      exact ((le_div_iff₀ (lt_of_lt_of_le hδP hp_lo)).mpr (htProd.trans hsum_le)).trans
        (div_le_div_of_nonneg_left hnum_nn hδP hp_lo)
    · exact ⟨by simpa only [fromEEVec_pHat] using hp_lo,
        by simpa only [fromEEVec_pHat] using hp_hi⟩

private lemma image_fromEEVec_eq {α : Type*} (g : EEPenaltyPoint d → α)
    (P : EEPenaltyPoint d → Prop) :
    (fun v : ιEE d → ℝ ↦ g (fromEEVec v)) '' {v | P (fromEEVec v)} = g '' {p | P p} := by
  ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨v, hv, hy⟩ ↦ ⟨fromEEVec v, hv, hy⟩,
    fun ⟨p, hp, hy⟩ ↦ ⟨toEEVec p, by simpa [fromEEVec_toEEVec] using hp,
      by simpa [fromEEVec_toEEVec] using hy⟩⟩

private lemma toEEVec_mem_fromEEVec {P : EEPenaltyPoint d → Prop} {p : EEPenaltyPoint d}
    (hp : P p) : toEEVec p ∈ {v : ιEE d → ℝ | P (fromEEVec v)} := by
  simpa only [Set.mem_ofPred_eq, fromEEVec_toEEVec] using hp

private lemma isMinOn_toEEVec {P : EEPenaltyPoint d → Prop} {g : EEPenaltyPoint d → ℝ}
    {p : EEPenaltyPoint d} (h : IsMinOn g {q | P q} p) :
    IsMinOn (fun v : ιEE d → ℝ ↦ g (fromEEVec v)) {v | P (fromEEVec v)} (toEEVec p) :=
  fun v hv ↦ by
    change g (fromEEVec (toEEVec p)) ≤ g (fromEEVec v); rw [fromEEVec_toEEVec]; exact h hv

/-- Repaired Proposition 2 (compactified domain `\mathcal{H}_{\delta, R, \delta_P, R_P}`):
asymptotic zero penalty violation, asymptotic strong duality `λ → ∞`, sup-min strong duality
over `λ ≥ 0`, and existence of relaxed minimizers for every `λ`. -/
theorem proposition2_compact_strong_duality {c : ChannelStatistics d}
    (cp : CircuitPowerRates d) {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ}
    {δ R δP RP : ℝ} (hδ : 0 < δ) (hδP : 0 < δP)
    (hFeas : ∃ p, IsFeasibleEEBinaryCompact d c cp sUL sDL δ R δP RP p) :
    Filter.Tendsto
        (fun lam ↦ sInf ((eePenaltyLagrangian d lam) ''
          {p | IsFeasibleEERelaxCompact d c cp sUL sDL δ R δP RP p}))
        Filter.atTop
        (nhds (sInf ((fun p : EEPenaltyPoint d ↦ -p.t) ''
          {p | IsFeasibleEEBinaryCompact d c cp sUL sDL δ R δP RP p}))) ∧
      sSup ((fun lam : ℝ ↦ sInf ((eePenaltyLagrangian d lam) ''
          {p | IsFeasibleEERelaxCompact d c cp sUL sDL δ R δP RP p})) '' Set.Ici 0) =
        sInf ((fun p : EEPenaltyPoint d ↦ -p.t) ''
          {p | IsFeasibleEEBinaryCompact d c cp sUL sDL δ R δP RP p}) ∧
      (∀ lam : ℝ, ∃ pMin ∈ {p | IsFeasibleEERelaxCompact d c cp sUL sDL δ R δP RP p},
        IsMinOn (eePenaltyLagrangian d lam)
          {p | IsFeasibleEERelaxCompact d c cp sUL sDL δ R δP RP p} pMin) ∧
      (∀ pMin : ℝ → EEPenaltyPoint d,
        (∀ lam ≥ 0,
          IsFeasibleEERelaxCompact d c cp sUL sDL δ R δP RP (pMin lam) ∧
            IsMinOn (eePenaltyLagrangian d lam)
              {p | IsFeasibleEERelaxCompact d c cp sUL sDL δ R δP RP p} (pMin lam)) →
        Filter.Tendsto (fun lam ↦ modePenalty (pMin lam).se.x) Filter.atTop (nhds 0)) := by
  let S : Set (ιEE d → ℝ) :=
    {v | IsFeasibleEERelaxCompact d c cp sUL sDL δ R δP RP (fromEEVec v)}
  let f : (ιEE d → ℝ) → ℝ := fun v ↦ -(fromEEVec v).t
  let C : (ιEE d → ℝ) → ℝ := fun v ↦ modePenalty (fromEEVec v).se.x
  have hS : IsCompact S := isCompact_isFeasibleEERelaxCompact c cp sUL sDL hδ hδP
  have hf : ContinuousOn f S := (continuous_apply (Sum.inr (Sum.inl ()))).neg.continuousOn
  have hC : ContinuousOn C S :=
    (contDiff_modePenalty.continuous.comp continuous_seProj).continuousOn
  have hC_nn : ∀ v ∈ S, 0 ≤ C v := fun _ hv ↦ by
    have hr := (isFeasibleEERelaxCompact_iff d c cp sUL sDL δ R δP RP _).mp hv
    have he := (isFeasibleEERelax_iff d c cp sUL sDL _).mp hr.1
    have hs := (isFeasibleSERelax_iff d c sUL sDL _).mp he.1
    exact modePenalty_nonneg_of_isRelaxedMode ((isFeasibleRelaxedBase_iff c _).mp hs.1).1
  obtain ⟨p₀, hp₀⟩ := hFeas
  have hp₀' := (isFeasibleEEBinaryCompact_iff d c cp sUL sDL δ R δP RP p₀).mp hp₀
  have hFeasS : {v ∈ S | C v ≤ 0}.Nonempty :=
    ⟨toEEVec p₀, toEEVec_mem_fromEEVec hp₀'.1, by simpa only [C, fromEEVec_toEEVec] using hp₀'.2⟩
  have hImgBin : f '' {v ∈ S | C v ≤ 0} =
      (fun p : EEPenaltyPoint d ↦ -p.t) ''
        {p | IsFeasibleEEBinaryCompact d c cp sUL sDL δ R δP RP p} := by
    rw [show {v ∈ S | C v ≤ 0} =
        {v | IsFeasibleEEBinaryCompact d c cp sUL sDL δ R δP RP (fromEEVec v)} by
      ext v; simp [isFeasibleEEBinaryCompact_iff, S, C]]
    exact image_fromEEVec_eq (fun p ↦ -p.t) _
  have hImgRel : ∀ lam : ℝ, (fun v ↦ f v + lam * C v) '' S =
      (eePenaltyLagrangian d lam) ''
        {p | IsFeasibleEERelaxCompact d c cp sUL sDL δ R δP RP p} := fun lam ↦ by
    rw [show (fun v ↦ f v + lam * C v) = fun v ↦ eePenaltyLagrangian d lam (fromEEVec v) by
      ext v; simp only [f, C, eePenaltyLagrangian_def]]
    exact image_fromEEVec_eq (eePenaltyLagrangian d lam) _
  have hTend := Optimization.sInf_penaltyRelax_tendsto hS hf hC hC_nn hFeasS
  have hSup := Optimization.sSup_sInf_penaltyRelax_eq hS hf hC hC_nn hFeasS
  simp_rw [hImgRel, hImgBin] at hTend hSup
  refine ⟨hTend, hSup, fun lam ↦ ?_, fun pMin hpMin ↦ ?_⟩
  · obtain ⟨vMin, hvMin, hvIsMin⟩ :=
      Optimization.exists_isMinOn_penaltyRelax hS hf hC (hFeasS.mono (Set.sep_subset _ _)) lam
    exact ⟨fromEEVec vMin, hvMin, fun p hp ↦ by
      have h1 : f vMin + lam * C vMin ≤ f (toEEVec p) + lam * C (toEEVec p) :=
        hvIsMin (toEEVec_mem_fromEEVec hp)
      change eePenaltyLagrangian d lam (fromEEVec vMin) ≤ eePenaltyLagrangian d lam p
      simpa only [f, C, eePenaltyLagrangian_def, fromEEVec_toEEVec] using h1⟩
  · have hvMin : ∀ lam ≥ 0, toEEVec (pMin lam) ∈ S ∧
        IsMinOn (fun v ↦ f v + lam * C v) S (toEEVec (pMin lam)) := fun lam hlam ↦
      ⟨toEEVec_mem_fromEEVec (hpMin lam hlam).1, fun v hv ↦ by
        have h := isMinOn_toEEVec (hpMin lam hlam).2 hv
        dsimp only [f, C]
        simpa only [eePenaltyLagrangian_def, fromEEVec_toEEVec] using h⟩
    simpa only [C, fromEEVec_toEEVec] using
      Optimization.penalty_tendsto_zero_of_minimizers hS hf hC_nn hFeasS hvMin

private lemma scale_ulSINR_eq' (c : ChannelStatistics d) (x : NAFDVariables d)
    {l : Fin d.numULUsers} {M : ℝ} (hM : M ≠ 0) :
    let x' : NAFDVariables d :=
      { x with alpha := fun m j ↦ if j = l then x.alpha m l / M else x.alpha m j }
    ulSINR c x' l = ulSINR c x l := by
  intro x'; have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  have hnum : ulSignalNum c x' l = ulSignalNum c x l / M ^ 2 := by
    rw [ulSignalNum_def, ulSignalNum_def]
    have hs : (∑ m, Real.sqrt (x'.b m * x'.varsigma l) * x'.alpha m l * gammaUL c m l) =
        (∑ m, Real.sqrt (x.b m * x.varsigma l) * x.alpha m l * gammaUL c m l) / M := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp [x']; simp; ring
    rw [hs, div_pow]; ring
  have hden : ulInterferencePlusNoise c x' l = ulInterferencePlusNoise c x l / M ^ 2 := by
    rw [ulInterferencePlusNoise_def, ulInterferencePlusNoise_def]
    have hs1 : (∑ m, ∑ q, x'.b m * x'.varsigma q * (x'.alpha m l) ^ 2 *
          c.betaUL m q * gammaUL c m l) = (∑ m, ∑ q, x.b m * x.varsigma q *
          (x.alpha m l) ^ 2 * c.betaUL m q * gammaUL c m l) / M ^ 2 := by
      simp_rw [Finset.sum_div]; refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl
        fun q _ ↦ by dsimp [x']; simp [div_pow]; ring
    have hs2 : (∑ m, ∑ i, ∑ k, x'.b m * (x'.theta i k) ^ 2 * (x'.alpha m l) ^ 2 *
          gammaUL c m l * c.betaAP m i * gammaDL c i k) = (∑ m, ∑ i, ∑ k, x.b m *
          (x.theta i k) ^ 2 * (x.alpha m l) ^ 2 * gammaUL c m l * c.betaAP m i *
          gammaDL c i k) / M ^ 2 := by
      simp_rw [Finset.sum_div]; refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl
        fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by dsimp [x']; simp [div_pow]; ring
    have hs3 : (∑ m, x'.b m * (x'.alpha m l) ^ 2 * gammaUL c m l) =
        (∑ m, x.b m * (x.alpha m l) ^ 2 * gammaUL c m l) / M ^ 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [x']; simp [div_pow]; ring
    rw [hs1, hs2, hs3]; ring
  rw [ulSINR_def, ulSINR_def, hnum, hden, div_div_div_cancel_right₀ hM2]

/-- Exact lossless equivalence between `\eqref{P:EE:fullbh:1}` and the compactified active-noise
binary program `IsFeasibleEEBinaryCompact` under active uplink QoS constraints `∀ l, 0 < sUL l`
and positive circuit power floor `0 < effectiveCircuitPowerFloor d cp`. -/
theorem optimalValue_eeBinaryCompact_eq {c : ChannelStatistics d} (cp : CircuitPowerRates d)
    {sUL : Fin d.numULUsers → ℝ} {sDL : Fin d.numDLUsers → ℝ} (hsUL : ∀ l, 0 < sUL l)
    (hFloor : 0 < effectiveCircuitPowerFloor d cp) (hFeas : ∃ x, IsFeasibleEE d c sUL sDL x) :
    ∃ δ₀ > 0, ∃ R₀ ≥ 0, ∃ δP₀ > 0, ∃ RP₀ ≥ 0,
      ∀ δ ∈ Set.Ioo 0 δ₀, ∀ R ≥ R₀, ∀ δP ∈ Set.Ioo 0 δP₀, ∀ RP ≥ RP₀,
        sInf ((fun p : EEPenaltyPoint d ↦ -p.t) ''
          {p | IsFeasibleEEBinaryCompact d c cp sUL sDL δ R δP RP p}) =
          -sSup ((fun x ↦ (d.bandwidth * sumSE d c x) / effectiveCircuitAndTxPower d c cp x) ''
            {x | IsFeasibleEE d c sUL sDL x}) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hFeas
  let nzUL := Finset.univ.filter fun p : Fin d.numAPs × Fin d.numULUsers ↦ 0 < gammaUL c p.1 p.2
  have hnzUL : nzUL.Nonempty := by
    by_contra hEmpty; rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hg0 : ∀ m l, gammaUL c m l = 0 := fun m l ↦ by
      have hm : (m, l) ∉ nzUL := by rw [hEmpty]; simp
      simp only [nzUL, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hm
      exact le_antisymm hm (gammaUL_nonneg c m l)
    let l₀ : Fin d.numULUsers := ⟨0, d.numULUsers_pos⟩
    have hul0 : ulSE d c x₀ l₀ = 0 := by
      simp [ulSE_def, ulSINR_def, ulSignalNum_def, hg0, Real.logb_one]
    linarith [((isFeasibleSE_iff d c sUL sDL x₀).mp
      ((isFeasibleEE_iff d c sUL sDL x₀).mp hx₀)).2.2.1 l₀, hsUL l₀]
  obtain ⟨pMin, hpMin, hpMin_le⟩ := Finset.exists_min_image nzUL (fun p ↦ gammaUL c p.1 p.2) hnzUL
  let Mtheta : ℝ := Finset.univ.sup' ⟨(⟨0, d.numAPs_pos⟩, ⟨0, d.numDLUsers_pos⟩),
    Finset.mem_univ _⟩ (fun p : Fin d.numAPs × Fin d.numDLUsers ↦
      if gammaDL c p.1 p.2 = 0 then 0
      else Real.sqrt (1 / ((d.numAntennas : ℝ) * gammaDL c p.1 p.2)))
  let R₀ : ℝ := max 1 (max Mtheta (Mtheta ^ 2))
  let RP₀ : ℝ :=
    (∑ m, ((d.numAntennas : ℝ) * c.dlMaxPower * d.noiseVar / cp.paEffAP m) *
        (1 / (d.numAntennas : ℝ))) +
      (∑ _l : Fin d.numULUsers, c.ulMaxPower * d.noiseVar / cp.paEffUE) + fixedUEPower cp +
      (∑ m, ((d.numAntennas : ℝ) * cp.circuitDL m + cp.backhaulFixedDL m)) +
      (∑ m, ((d.numAntennas : ℝ) * cp.circuitUL m + cp.backhaulFixedUL m))
  have hNpos : (0 : ℝ) < (d.numAntennas : ℝ) := ant_pos' d
  have hRP₀_nn : 0 ≤ RP₀ := by
    have ha : 0 ≤ ∑ m, ((d.numAntennas : ℝ) * c.dlMaxPower * d.noiseVar / cp.paEffAP m) *
        (1 / (d.numAntennas : ℝ)) := Finset.sum_nonneg fun m _ ↦ mul_nonneg (div_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) c.dlMaxPower_pos.le) d.noiseVar_pos.le)
      (cp.paEffAP_pos m).le) (one_div_nonneg.mpr hNpos.le)
    have hb : 0 ≤ ∑ _l : Fin d.numULUsers, c.ulMaxPower * d.noiseVar / cp.paEffUE :=
      Finset.sum_nonneg fun _ _ ↦
        div_nonneg (mul_nonneg c.ulMaxPower_pos.le d.noiseVar_pos.le) cp.paEffUE_pos.le
    have hc := fixedUEPower_nonneg cp
    have hd : 0 ≤ ∑ m, ((d.numAntennas : ℝ) * cp.circuitDL m + cp.backhaulFixedDL m) :=
      Finset.sum_nonneg fun m _ ↦ add_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (cp.circuitDL_nonneg m)) (cp.backhaulFixedDL_nonneg m)
    have he : 0 ≤ ∑ m, ((d.numAntennas : ℝ) * cp.circuitUL m + cp.backhaulFixedUL m) :=
      Finset.sum_nonneg fun m _ ↦ add_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (cp.circuitUL_nonneg m)) (cp.backhaulFixedUL_nonneg m)
    dsimp [RP₀]; linarith
  have hBddBin : BddBelow ((fun p : EEPenaltyPoint d ↦ -p.t) ''
      {p | IsFeasibleEEBinary d c cp sUL sDL p}) := by
    obtain ⟨B, hB⟩ := bddBelow_eePenaltyLagrangian_isFeasibleEERelax
      (d := d) (c := c) cp (sUL := sUL) (sDL := sDL) hFloor (lam := 0) le_rfl
    refine ⟨B, ?_⟩; rintro _ ⟨p, hp, rfl⟩
    have h1 := hB ⟨p, ((isFeasibleEEBinary_iff d c cp sUL sDL p).mp hp).1, rfl⟩
    rwa [eePenaltyLagrangian_def, zero_mul, add_zero] at h1
  refine ⟨gammaUL c pMin.1 pMin.2, (Finset.mem_filter.mp hpMin).2, R₀,
    le_trans zero_le_one (le_max_left _ _), effectiveCircuitPowerFloor d cp, hFloor, RP₀, hRP₀_nn,
    fun δ hδ R hR δP hδP RP hRP ↦ ?_⟩
  have hCompactLift : ∀ x, IsFeasibleEE d c sUL sDL x →
      ∃ p : EEPenaltyPoint d, IsFeasibleEEBinaryCompact d c cp sUL sDL δ R δP RP p ∧
        -p.t ≤ -((d.bandwidth * sumSE d c x) / effectiveCircuitAndTxPower d c cp x) := by
    intro x hx
    obtain ⟨hbin0, hbase0, hqU0, hqD0⟩ := (isFeasibleSE_iff d c sUL sDL x).mp
      ((isFeasibleEE_iff d c sUL sDL x).mp hx)
    rw [isFeasibleBase_iff] at hbase0
    let xT : NAFDVariables d :=
      { x with
        theta := fun m k ↦ if gammaDL c m k = 0 then 0 else x.theta m k
        alpha := fun m l ↦ if x.b m = 0 ∨ gammaUL c m l = 0 then 0 else x.alpha m l }
    have hxT_theta_le_M : ∀ m k, xT.theta m k ≤ Mtheta := fun m k ↦ by
      refine le_trans ?_ (Finset.le_sup' (f := fun p : Fin d.numAPs × Fin d.numDLUsers ↦
        if gammaDL c p.1 p.2 = 0 then 0
        else Real.sqrt (1 / ((d.numAntennas : ℝ) * gammaDL c p.1 p.2))) (Finset.mem_univ (m, k)))
      dsimp [xT]; split_ifs with hg
      · exact le_rfl
      · have hg_pos := lt_of_le_of_ne (gammaDL_nonneg c m k) (Ne.symm hg)
        have hsum_le := (Finset.single_le_sum (fun k' _ ↦
          mul_nonneg (gammaDL_nonneg c m k') (sq_nonneg (x.theta m k')))
          (Finset.mem_univ k)).trans (hbase0.2.2.2.1 m)
        exact Real.le_sqrt_of_sq_le <| (le_div_iff₀ (mul_pos hNpos hg_pos)).mpr <| by
          have := mul_le_mul_of_nonneg_left hsum_le hNpos.le
          rw [mul_one_div_cancel hNpos.ne'] at this; linarith
    have hxT_theta_nn : ∀ m k, 0 ≤ xT.theta m k := fun m k ↦ by
      dsimp [xT]; split_ifs <;> [exact le_rfl; exact hbase0.2.1 m k]
    have hxT_th_sq : ∀ m k, (xT.theta m k) ^ 2 * gammaDL c m k =
        (x.theta m k) ^ 2 * gammaDL c m k := fun m k ↦ by
      dsimp [xT]; split_ifs with hg <;> simp [hg]
    have hxT_dl := dlSE_eq_of_theta' (c := c) (x := x) (y := xT) rfl
      (fun m k ↦ by dsimp [xT]; split_ifs with hg <;> simp [hg]) hxT_th_sq
    have hxT_ul : ∀ l, ulSE d c xT l = ulSE d c x l := ulSE_eq_of_terms' rfl
      (fun m l ↦ by dsimp [xT]; split_ifs with h0 <;> [rcases h0 with h | h <;> simp [h]; rfl])
      (fun m l ↦ by dsimp [xT]; split_ifs with h0 <;> [rcases h0 with h | h <;> simp [h]; rfl])
      hxT_th_sq
    have hxT_pow : effectiveCircuitAndTxPower d c cp xT = effectiveCircuitAndTxPower d c cp x := by
      rw [effectiveCircuitAndTxPower_def, effectiveCircuitAndTxPower_def]
      have h2 : ∀ m, (∑ k, gammaDL c m k * (xT.theta m k) ^ 2) =
          ∑ k, gammaDL c m k * (x.theta m k) ^ 2 := fun m ↦ Finset.sum_congr rfl fun k _ ↦ by
        have h := hxT_th_sq m k; linear_combination h
      have ha : xT.a = x.a := rfl; have hb : xT.b = x.b := rfl
      have hv : xT.varsigma = x.varsigma := rfl; simp_rw [h2, ha, hb, hv]
    have hxT_sig_pos : ∀ l, ∃ m, xT.alpha m l ≠ 0 := fun l ↦ by
      by_contra hAll; push Not at hAll
      have hul0 : ulSE d c xT l = 0 := by
        simp [ulSE_def, ulSINR_def, ulSignalNum_def, hAll, Real.logb_one]
      have hle := hqU0 l; rw [← hxT_ul l, hul0] at hle; linarith [hsUL l]
    let maxIdx : Fin d.numULUsers → Fin d.numAPs := fun l ↦
      (Finset.exists_max_image (Finset.univ.filter fun m ↦ xT.alpha m l ≠ 0)
        (fun m ↦ |xT.alpha m l|) (let ⟨m, hm⟩ := hxT_sig_pos l
          ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩)).choose
    have hmaxSpec : ∀ l, xT.alpha (maxIdx l) l ≠ 0 ∧
        ∀ m, xT.alpha m l ≠ 0 → |xT.alpha m l| ≤ |xT.alpha (maxIdx l) l| := fun l ↦ by
      have hsp := (Finset.exists_max_image (Finset.univ.filter fun m ↦ xT.alpha m l ≠ 0)
        (fun m ↦ |xT.alpha m l|) (let ⟨m, hm⟩ := hxT_sig_pos l
          ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩)).choose_spec
      exact ⟨(Finset.mem_filter.mp hsp.1).2, fun m hm ↦
        hsp.2 m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩)⟩
    let Mscale : Fin d.numULUsers → ℝ := fun l ↦ |xT.alpha (maxIdx l) l|
    have hM_pos : ∀ l, 0 < Mscale l := fun l ↦ abs_pos.mpr (hmaxSpec l).1
    let xS : NAFDVariables d := { xT with alpha := fun m l ↦ xT.alpha m l / Mscale l }
    have hxS_alpha_le : ∀ m l, |xS.alpha m l| ≤ 1 := fun m l ↦ by
      dsimp [xS, Mscale]; by_cases ha0 : xT.alpha m l = 0
      · simp [ha0]
      · rw [abs_div, abs_abs, div_le_one (hM_pos l)]; exact (hmaxSpec l).2 m ha0
    have hxS_dl : ∀ k, dlSE d c xS k = dlSE d c x k := fun k ↦
      (dlSE_eq_of_theta' (x := xT) (y := xS) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) k).trans (hxT_dl k)
    have hxS_ul : ∀ l, ulSE d c xS l = ulSE d c x l := fun l ↦ by
      have hstep : ulSINR c xS l = ulSINR c xT l := by
        let x1 : NAFDVariables d :=
          { xT with alpha := fun m j ↦ if j = l then xT.alpha m l / Mscale l else xT.alpha m j }
        exact (by simp only [ulSINR_def, ulSignalNum_def, ulInterferencePlusNoise_def, xS, x1,
          ↓reduceIte] : ulSINR c xS l = ulSINR c x1 l).trans
          (scale_ulSINR_eq' c xT (hM_pos l).ne')
      rw [ulSE_def, hstep, ← ulSE_def, hxT_ul l]
    have hxS_pow : effectiveCircuitAndTxPower d c cp xS = effectiveCircuitAndTxPower d c cp x :=
      (show effectiveCircuitAndTxPower d c cp xS = effectiveCircuitAndTxPower d c cp xT by
        rw [effectiveCircuitAndTxPower_def, effectiveCircuitAndTxPower_def]).trans hxT_pow
    have hxS_ee : IsFeasibleEE d c sUL sDL xS := (isFeasibleEE_iff d c sUL sDL xS).mpr
      ((isFeasibleSE_iff d c sUL sDL xS).mpr
        ⟨(isBinaryMode_iff xS).mpr ((isBinaryMode_iff x).mp hbin0),
        (isFeasibleBase_iff c xS).mpr ⟨hbase0.1, hxT_theta_nn,
          fun m ha0 k ↦ by dsimp [xS, xT]; split_ifs <;> [rfl; exact hbase0.2.2.1 m ha0 k],
          fun m ↦ le_trans (Finset.sum_le_sum fun k _ ↦ by
            dsimp [xS, xT]; split_ifs
            · rw [sq, zero_mul, mul_zero]; exact mul_nonneg (gammaDL_nonneg c m k) (sq_nonneg _)
            · exact le_rfl) (hbase0.2.2.2.1 m),
          hbase0.2.2.2.2.1, fun m l ↦ by
            have h1 := hxS_alpha_le m l; nlinarith [abs_nonneg (xS.alpha m l)]⟩,
        fun l ↦ (hqU0 l).trans_eq (hxS_ul l).symm,
        fun k ↦ (hqD0 k).trans_eq (hxS_dl k).symm⟩)
    obtain ⟨hpBin, hp_le⟩ := canonicalEEPenaltyPoint_isFeasibleEEBinary cp hxS_ee hFloor
    have hpb := (isFeasibleEEBinary_iff d c cp sUL sDL _).mp hpBin
    let p := canonicalEEPenaltyPoint d c cp xS
    let xAbs : NAFDVariables d := { xS with alpha := fun m l ↦ |xS.alpha m l| }
    have hrelB := ((isFeasibleSERelax_iff d c sUL sDL p.se).mp
      ((isFeasibleEERelax_iff d c cp sUL sDL p).mp hpb.1).1).1
    have hrelB' := (isFeasibleRelaxedBase_iff c _).mp hrelB
    have hbm_abs : ∀ m, 0 ≤ xAbs.b m := fun m ↦ ((isRelaxedMode_iff xAbs).mp hrelB'.1 m).2.1
    have hpDen : ∀ l, δ ≤ ulSurrogateDenom c p.se.aux l := fun l ↦ by
      let m₀ := maxIdx l; have hnz : xT.alpha m₀ l ≠ 0 := (hmaxSpec l).1
      have hnot0 : ¬ (x.b m₀ = 0 ∨ gammaUL c m₀ l = 0) :=
        fun h ↦ hnz (by dsimp [xT]; simp only [h, ↓reduceIte])
      push Not at hnot0
      have hb1 : xAbs.b m₀ = 1 := (((isBinaryMode_iff x).mp hbin0) m₀).2.resolve_left hnot0.1
      have hal1 : xAbs.alpha m₀ l = 1 := by
        dsimp [xAbs, xS, Mscale]; rw [abs_div, abs_abs, div_self (abs_pos.mpr hnz).ne']
      have hg_pos := lt_of_le_of_ne (gammaUL_nonneg c m₀ l) (Ne.symm hnot0.2)
      refine (hδ.2.le.trans (hpMin_le (m₀, l)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_pos⟩))).trans (le_trans (le_of_eq
        (by rw [hb1, hal1]; ring)) ((Finset.single_le_sum (f := fun m ↦
          xAbs.b m * (xAbs.alpha m l) ^ 2 * gammaUL c m l) (fun m _ ↦
            mul_nonneg (mul_nonneg (hbm_abs m) (sq_nonneg _)) (gammaUL_nonneg c m l))
            (Finset.mem_univ m₀)).trans ?_))
      simp only [p, canonicalEEPenaltyPoint_se, ulSurrogateDenom_def,
        canonicalUplinkAux_omegaHat, canonicalUplinkAux_etaHat, canonicalUplinkAux_alphaHat]
      refine le_add_of_nonneg_left (add_nonneg (mul_nonneg c.ulMaxPower_pos.le
        (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun q _ ↦
          mul_nonneg (mul_nonneg (sq_nonneg _) (c.betaUL_nonneg m q)) (gammaUL_nonneg c m l)))
        (mul_nonneg (mul_nonneg c.dlMaxPower_pos.le hNpos.le) (Finset.sum_nonneg fun m _ ↦
          Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg (hbm_abs m) (sq_nonneg _)) (sq_nonneg _))
              (c.betaAP_nonneg m i)) (gammaUL_nonneg c m l)) (gammaDL_nonneg c i k))))
    have hR1 : 1 ≤ R := (le_max_left 1 _).trans hR
    have hpBox : IsCompactAuxBox R p.se := by
      have hb1 : ∀ m, xAbs.b m ≤ 1 := fun m ↦ ((isRelaxedMode_iff xAbs).mp hrelB'.1 m).2.2
      have hv1 : ∀ q, xAbs.varsigma q ≤ 1 := fun q ↦ (hrelB'.2.2.2.2.2.1 q).2
      have hal_nn : ∀ m l, 0 ≤ xAbs.alpha m l := fun _ _ ↦ abs_nonneg _
      have hal_le1 : ∀ m l, xAbs.alpha m l ≤ 1 := fun m l ↦ by
        have h := hxS_alpha_le m l; dsimp [xAbs]; exact h
      have hom1 : ∀ m q, Real.sqrt (xAbs.b m * xAbs.varsigma q) ≤ 1 := fun m q ↦
        Real.sqrt_le_iff.mpr
          ⟨zero_le_one, by nlinarith [hbm_abs m, (hrelB'.2.2.2.2.2.1 q).1, hb1 m, hv1 q]⟩
      have hsq_al : ∀ m l, (xAbs.alpha m l) ^ 2 ≤ 1 := fun m l ↦ by
        nlinarith [hal_nn m l, hal_le1 m l]
      have hth_sq_le : ∀ m k, (xAbs.theta m k) ^ 2 ≤ R := fun m k ↦
        (pow_le_pow_left₀ (hxT_theta_nn m k) (hxT_theta_le_M m k) 2).trans
          ((le_max_right _ _).trans ((le_max_right 1 _).trans hR))
      have hbox0 : IsCompactAuxBox R
          ⟨xAbs, ulSE d c xAbs, dlSE d c xAbs, canonicalUplinkAux xAbs⟩ :=
        (isCompactAuxBox_iff R _).mpr ⟨fun m k ↦
          (hxT_theta_le_M m k).trans ((le_max_left _ _).trans ((le_max_right 1 _).trans hR)),
          fun m q ↦ by rw [canonicalUplinkAux_omegaBar]; exact (hom1 m q).trans hR1,
          fun m l q ↦ by
            rw [canonicalUplinkAux_omegaHat]
            exact ((mul_le_mul (hom1 m q) (hal_le1 m l) (hal_nn m l)
              zero_le_one).trans_eq (one_mul 1)).trans hR1,
          fun m l ↦ by rw [canonicalUplinkAux_alphaTilde]; exact (hsq_al m l).trans hR1,
          fun m l ↦ by
            rw [canonicalUplinkAux_alphaHat]
            exact ((mul_le_mul (hb1 m) (hsq_al m l) (sq_nonneg _)
              zero_le_one).trans_eq (one_mul 1)).trans hR1,
          fun i k ↦ by rw [canonicalUplinkAux_etaBar]; exact hth_sq_le i k,
          fun m i l k ↦ by
            rw [canonicalUplinkAux_etaHat]
            exact (mul_le_mul ((mul_le_mul (hb1 m) (hsq_al m l) (sq_nonneg _)
              zero_le_one).trans_eq (one_mul 1)) (hth_sq_le i k) (sq_nonneg _) zero_le_one).trans
              (by rw [one_mul])⟩
      simpa only [p, canonicalEEPenaltyPoint_se] using hbox0
    have hp_le_RP : p.pHat ≤ RP := by
      refine le_trans ?_ hRP; dsimp [p]; rw [canonicalEEPenaltyPoint_pHat]
      change effectiveCircuitAndTxPower d c cp xAbs ≤ RP₀
      rw [effectiveCircuitAndTxPower_def]
      have hxp : p.se.x = xAbs := rfl
      have hdl := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ mul_le_mul_of_nonneg_left
        (by simpa only [hxp] using hrelB'.2.2.2.2.1 m)
        (div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d.numAntennas)
          c.dlMaxPower_pos.le) d.noiseVar_pos.le) (cp.paEffAP_pos m).le)
      have hul := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ mul_le_of_le_one_right
        (div_nonneg (mul_nonneg c.ulMaxPower_pos.le d.noiseVar_pos.le) cp.paEffUE_pos.le)
        (by simpa only [hxp] using (hrelB'.2.2.2.2.2.1 l).2)
      have ha := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ mul_le_of_le_one_left
        (add_nonneg (mul_nonneg (Nat.cast_nonneg d.numAntennas) (cp.circuitDL_nonneg m))
          (cp.backhaulFixedDL_nonneg m)) (((isRelaxedMode_iff xAbs).mp hrelB'.1 m).1.2)
      have hb := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ mul_le_of_le_one_left
        (add_nonneg (mul_nonneg (Nat.cast_nonneg d.numAntennas) (cp.circuitUL_nonneg m))
          (cp.backhaulFixedUL_nonneg m)) (((isRelaxedMode_iff xAbs).mp hrelB'.1 m).2.2)
      dsimp only [RP₀]; linarith
    have ht_nn : 0 ≤ p.t := by
      rw [canonicalEEPenaltyPoint_t]
      exact div_nonneg (mul_nonneg d.bandwidth_pos.le
        (sumSE_nonneg_of_isFeasibleRelaxedBase hrelB).2.2)
        (lt_of_lt_of_le hFloor (effectiveCircuitAndTxPower_ge_floor cp hrelB)).le
    refine ⟨p, (isFeasibleEEBinaryCompact_iff d c cp sUL sDL δ R δP RP p).mpr
      ⟨(isFeasibleEERelaxCompact_iff d c cp sUL sDL δ R δP RP p).mpr
          ⟨hpb.1, (isFeasibleSERelaxCompact_iff d c sUL sDL δ R p.se).mpr
              ⟨((isFeasibleEERelax_iff d c cp sUL sDL p).mp hpb.1).1, hpDen, hpBox⟩,
            ht_nn, hδP.2.le.trans (effectiveCircuitAndTxPower_ge_floor cp hrelB), hp_le_RP⟩,
        hpb.2⟩, ?_⟩
    have hsumS : sumSE d c xS = sumSE d c x := by
      rw [sumSE_def, sumSE_def]
      exact congr_arg₂ (· + ·) (Finset.sum_congr rfl fun l _ ↦ hxS_ul l)
        (Finset.sum_congr rfl fun k _ ↦ hxS_dl k)
    simpa only [p, hsumS, hxS_pow] using hp_le
  obtain ⟨p₀, hp₀, _⟩ := hCompactLift x₀ hx₀
  have hp₀' := (isFeasibleEEBinaryCompact_iff d c cp sUL sDL δ R δP RP p₀).mp hp₀
  have hp₀c := (isFeasibleEERelaxCompact_iff d c cp sUL sDL δ R δP RP p₀).mp hp₀'.1
  have hBddBinC : BddBelow ((fun p : EEPenaltyPoint d ↦ -p.t) ''
      {p | IsFeasibleEEBinaryCompact d c cp sUL sDL δ R δP RP p}) :=
    hBddBin.mono (Set.image_mono fun _ hp ↦ by
      have hp' := (isFeasibleEEBinaryCompact_iff d c cp sUL sDL δ R δP RP _).mp hp
      have hpc := (isFeasibleEERelaxCompact_iff d c cp sUL sDL δ R δP RP _).mp hp'.1
      exact (isFeasibleEEBinary_iff d c cp sUL sDL _).mpr ⟨hpc.1, hp'.2⟩)
  have hEqBin : sInf ((fun p : EEPenaltyPoint d ↦ -p.t) ''
      {p | IsFeasibleEEBinaryCompact d c cp sUL sDL δ R δP RP p}) =
      sInf ((fun p : EEPenaltyPoint d ↦ -p.t) ''
        {p | IsFeasibleEEBinary d c cp sUL sDL p}) := by
    refine le_antisymm ?_ (le_csInf ⟨_, ⟨p₀, hp₀, rfl⟩⟩ fun _ ⟨p, hp, hy⟩ ↦ by
      have hp' := (isFeasibleEEBinaryCompact_iff d c cp sUL sDL δ R δP RP p).mp hp
      have hpc := (isFeasibleEERelaxCompact_iff d c cp sUL sDL δ R δP RP p).mp hp'.1
      exact hy ▸ csInf_le hBddBin ⟨p, (isFeasibleEEBinary_iff d c cp sUL sDL p).mpr
        ⟨hpc.1, hp'.2⟩, rfl⟩)
    refine le_csInf ⟨_, ⟨p₀, (isFeasibleEEBinary_iff d c cp sUL sDL p₀).mpr
      ⟨hp₀c.1, hp₀'.2⟩, rfl⟩⟩ fun _ ⟨p, hp, hy⟩ ↦ ?_
    obtain ⟨x, hx, hle⟩ := eeBinary_to_ee cp hFloor hp
    obtain ⟨pC, hpC, hpC_le⟩ := hCompactLift x hx
    exact hy ▸ le_trans (csInf_le hBddBinC ⟨pC, hpC, rfl⟩) (hpC_le.trans hle)
  exact hEqBin.trans (optimalValue_equivalence_EE cp hFloor ⟨x₀, hx₀⟩).2

end Proposition2AndGaps

end

end Papers.arxiv_2304_07161
