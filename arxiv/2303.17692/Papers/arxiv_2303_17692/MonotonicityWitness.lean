module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke S. Baker, Saif R. Kazi, Anatoly
   Zlotnik, "Transitions from Monotonicity to Chaos in Gas Mixture Dynamics in Pipeline
   Networks", arXiv:2303.17692, https://arxiv.org/abs/2303.17692. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17692.HomogeneousWitness
public import Papers.arxiv_2303_17692.HeterogeneousMonotonicity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Section 5 Monotonicity Counterexamples and Non-Monotonicity Witnesses

Concrete counterexamples and non-monotonicity witnesses for Section 5 (`arXiv:2303.17692`,
 and ):

1. `prop1_reverse_inj_counterexample`: closed-form witness on `twoNodeInjNetwork` satisfying all
   hypotheses of Proposition 1 under the paper's reversed injection ordering `q₁ ≥ q₂`
   (`main.tex:428`), solving both `IsIsolatedPressureODE` and `IsPartialDensityODE`, yet violating
   `p₁ ≤ p₂` and `ρ₁ ≤ ρ₂` at `t = 1/2`.
2. `prop2_stateJacobian_neg_on_interior` and `prop2_not_isMonotoneControl`: explicit total
   density-pressure control field `totalDensityPressureField` on `threeNodeInjNetwork` over the
   positive-flow refined box `prop2StateSet ×ˢ prop2CtrlSet ×ˢ prop2InputSet`, showing a strictly
   negative off-diagonal state Jacobian entry on `interior prop2StateSet` and ruling out
   `ODE.IsMonotoneControl` via Theorem 1 (`monotoneControl_iff_ae_metzler_nonneg`).
3. `prop2_crossing_trajectory_witness`: concrete pair of heterogeneous trajectories on
   `threeNodeInjNetwork` with ordered initial states, identical positive controls/boundaries/inputs,
   positive partial densities, positive refined flows, and time-varying mass fraction whose
   pressures cross at node `1`.

## Main declarations

- `twoNodeInjNetwork`, `twoNodeControls`, `twoNodeInjNetwork_noIncomingToSlack`,
  `twoNodeInjNetwork_inEdges_nonempty`, `prop1_reverse_inj_counterexample`.
- `prop2BoxLo`, `prop2BoxHi`, `prop2StateSet`, `prop2CtrlSet`, `prop2InputSet`,
  `totalDensityPressureField`, `totalDensityPressureField_def`,
  `totalDensityPressureField_apply_inl`, `totalDensityPressureField_apply_inr`,
  `prop2_stateJacobian_neg_on_interior`, `prop2_not_isMonotoneControl`.
- `prop2_crossing_trajectory_witness`.

## Source correspondence

- `main.tex` (, lines
  427–454; , lines 457–473).

## Formalization Notes

- `main.tex` lines 428 and 461 state $\bm{q}_1 \ge \bm{q}_2$ instead of $\bm{q}_1 \le \bm{q}_2$;
  `prop1_reverse_inj_counterexample` proves this fails Proposition 1 and Corollary 1.
-/

public section

open Filter MeasureTheory Set PaperLib PaperLib.PipeFlow
open scoped Topology BigOperators Matrix NNReal

namespace Papers.arxiv_2303_17692

/-! ### 1. Proposition 1 Reverse-Injection Erratum Counterexample (`main.tex:428`) -/

section Prop1Counterexample

/-- Two-node, single-edge all-injection network (`slack 0 ↦ injection 1`). -/
@[expose] def twoNodeInjNetwork : GasNetwork where
  edgeCount := 1
  nodeCount := 2
  src := fun _ ↦ 0
  tgt := fun _ ↦ 1
  noSelfLoop := by intro k; fin_cases k; decide
  slackCount := 1
  injCount := 1
  withdrawCount := 0
  nodeCount_eq := rfl
  pipe := fun _ ↦ trunkGasPipe
  waves := hydrogenMethaneWaveSpeeds

/-- Identity controls ($\underline{\mu}_0 = 1$, $\overline{\mu}_0 = 1$) on `twoNodeInjNetwork`. -/
@[expose] def twoNodeControls : NetworkControls twoNodeInjNetwork.edgeCount where
  muUnder := fun _ ↦ 1
  muOver := fun _ ↦ 1
  one_le_muUnder := fun _ ↦ le_rfl
  one_le_muOver := fun _ ↦ le_rfl

/-- `twoNodeInjNetwork` has no edges entering its slack node. -/
theorem twoNodeInjNetwork_noIncomingToSlack : twoNodeInjNetwork.NoIncomingToSlack := by
  intro i; ext k; fin_cases i; fin_cases k
  simp only [GasNetwork.mem_inEdges, Finset.notMem_empty, iff_false]
  intro h; have hv := congrArg Fin.val h; rw [GasNetwork.slackNode_val] at hv
  revert hv; decide

/-- Every non-slack node of `twoNodeInjNetwork` has an incoming edge. -/
theorem twoNodeInjNetwork_inEdges_nonempty (j : Fin twoNodeInjNetwork.nonSlackCount) :
    (twoNodeInjNetwork.inEdges (twoNodeInjNetwork.nonSlackNode j)).Nonempty := by
  fin_cases j; refine ⟨⟨0, by decide⟩, ?_⟩; rw [GasNetwork.mem_inEdges]; rfl

private lemma twoNodeInj_inEdges_0 :
    twoNodeInjNetwork.inEdges (twoNodeInjNetwork.nonSlackNode ⟨0, by decide⟩) =
      {⟨0, by decide⟩} := by
  ext k; fin_cases k; simp only [GasNetwork.mem_inEdges, Finset.mem_singleton, iff_true]; rfl

private lemma twoNodeInj_outEdges_0 :
    twoNodeInjNetwork.outEdges (twoNodeInjNetwork.nonSlackNode ⟨0, by decide⟩) = ∅ := by
  ext k; fin_cases k
  simp only [GasNetwork.mem_outEdges, Finset.notMem_empty, iff_false]
  intro h; have hv := congrArg Fin.val h; rw [GasNetwork.nonSlackNode_val] at hv
  revert hv; decide

private lemma twoNode_pureZero_isPartialDensityODE (pV dpV : ℝ → ℝ)
    (hpPos : ∀ t ∈ Icc (0 : ℝ) (1 / 2), 0 < pV t ∧ pV t < 10)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) (1 / 2), HasDerivAt pV (dpV t) t) :
    let σ₁ := twoNodeInjNetwork.waves.sigma1
    let r₀ := massMatrix twoNodeInjNetwork twoNodeControls ⟨0, by decide⟩ ⟨0, by decide⟩
    let s : ℝ → Fin 2 → Fin twoNodeInjNetwork.slackCount → ℝ :=
      fun _ m _ ↦ if m = 0 then 10 / σ₁ ^ 2 else 0
    let β : ℝ → Fin 2 → Fin twoNodeInjNetwork.injCount → ℝ :=
      fun _ m _ ↦ if m = 0 then 1 else 0
    let q : ℝ → Fin twoNodeInjNetwork.injCount → ℝ := fun t _ ↦
      (r₀ * dpV t - σ₁ * trunkGasPipe.crossSectionArea * trunkGasPipe.hydraulicFactor *
        Real.sqrt (pV t * (10 - pV t))) / σ₁ ^ 2
    let ρNode : ℝ → Fin 2 → Fin twoNodeInjNetwork.nonSlackCount → ℝ :=
      fun t m _ ↦ if m = 0 then pV t / σ₁ ^ 2 else 0
    IsPartialDensityODE twoNodeInjNetwork (1 / 2) (fun _ ↦ twoNodeControls) s β
      (fun t ↦ netDemandVec twoNodeInjNetwork (q t)
        (Fin.elim0 : Fin twoNodeInjNetwork.withdrawCount → ℝ)) ρNode := by
  intro σ₁ r₀ s β q ρNode
  let e0 : Fin twoNodeInjNetwork.edgeCount := ⟨0, by decide⟩
  let s0 : Fin twoNodeInjNetwork.slackCount := ⟨0, by decide⟩
  let v0 : Fin twoNodeInjNetwork.nonSlackCount := ⟨0, by decide⟩
  let q0 : Fin twoNodeInjNetwork.injCount := ⟨0, by decide⟩
  have hsrc0 : twoNodeInjNetwork.src e0 = twoNodeInjNetwork.slackNode s0 := rfl
  have htgt0 : twoNodeInjNetwork.tgt e0 = twoNodeInjNetwork.nonSlackNode v0 := rfl
  have hσ₁_pos : 0 < σ₁ := twoNodeInjNetwork.waves.sigma1_pos
  have hσ₁_sq : 0 < σ₁ ^ 2 := sq_pos_of_pos hσ₁_pos
  refine ⟨by norm_num, fun t _ i ↦ by
      fin_cases i; dsimp only [s]; simp only [ite_true, one_ne_zero, ite_false, add_zero]
      exact div_pos (by norm_num) hσ₁_sq,
    fun t ht j ↦ by
      fin_cases j; dsimp only [ρNode]; simp only [ite_true, one_ne_zero, ite_false, add_zero]
      exact div_pos (hpPos t ht).1 hσ₁_sq,
    fun t _ i ↦ by fin_cases i; dsimp only [β]; norm_num,
    fun t ht m ↦ ?_⟩
  have hp_pos := (hpPos t ht).1; have hp_lt := (hpPos t ht).2
  have hF : partialDensityFlux twoNodeInjNetwork twoNodeControls (s t) (ρNode t) e0 =
      (trunkGasPipe.hydraulicFactor / σ₁) * Real.sqrt (pV t * (10 - pV t)) := by
    rw [partialDensityFlux_eq_pressureFlux, fluxVec_apply, fluxElim_def]
    have htot_eq : totalDensityVec (ρNode t 0) (ρNode t 1) = fun _ ↦ pV t / σ₁ ^ 2 := by
      ext j; fin_cases j; rw [totalDensityVec_apply]; dsimp only [ρNode]; simp
    have hp_eq' : totalPressureVec twoNodeInjNetwork.waves (ρNode t 0) (ρNode t 1) =
        fun _ ↦ pV t := by
      ext j; fin_cases j; rw [totalPressureVec_apply, daltonPressure_def]
      change σ₁ ^ 2 * (pV t / σ₁ ^ 2) + twoNodeInjNetwork.waves.sigma2 ^ 2 * 0 = pV t
      field_simp [hσ₁_sq.ne']; ring
    have hs_eq' : totalPressureVec twoNodeInjNetwork.waves (s t 0) (s t 1) = fun _ ↦ 10 := by
      ext i; fin_cases i; rw [totalPressureVec_apply, daltonPressure_def]
      change σ₁ ^ 2 * (10 / σ₁ ^ 2) + twoNodeInjNetwork.waves.sigma2 ^ 2 * 0 = 10
      field_simp [hσ₁_sq.ne']; ring
    rw [htot_eq, hp_eq', hs_eq']
    have hy : (weightedNonSlackPos twoNodeInjNetwork twoNodeControls *ᵥ
        (fun _ ↦ pV t / σ₁ ^ 2)) e0 = pV t / σ₁ ^ 2 := by
      rw [← edgeOverPressure_def, edgeOverPressure_apply_nonSlack twoNodeInjNetwork
        twoNodeControls _ htgt0]; exact one_mul _
    have hz : (weightedSlackIncidence twoNodeInjNetwork twoNodeControls *ᵥ (fun _ ↦ (10 : ℝ)) +
        weightedNonSlackIncidence twoNodeInjNetwork twoNodeControls *ᵥ (fun _ ↦ pV t)) e0 =
        -(10 - pV t) := by
      rw [weightedInc_pressure_diff twoNodeInjNetwork_noIncomingToSlack,
        edgeUnderPressure_apply_slack twoNodeInjNetwork twoNodeControls _ _ hsrc0,
        edgeOverPressure_apply_nonSlack twoNodeInjNetwork twoNodeControls _ htgt0]
      change -(1 * 10 - 1 * pV t) = _; ring
    have hz_neg : -(10 - pV t) < 0 := neg_neg_of_pos (sub_pos.mpr hp_lt)
    have hprod_neg : (pV t / σ₁ ^ 2) * -(10 - pV t) < 0 :=
      mul_neg_of_pos_of_neg (div_pos hp_pos hσ₁_sq) hz_neg
    rw [hy, hz, Real.sign_of_neg hz_neg, neg_neg, one_mul, abs_of_neg hprod_neg,
      show -((pV t / σ₁ ^ 2) * -(10 - pV t)) = (pV t * (10 - pV t)) / σ₁ ^ 2 by ring,
      Real.sqrt_div (mul_pos hp_pos (sub_pos.mpr hp_lt)).le, Real.sqrt_sq hσ₁_pos.le]
    change trunkGasPipe.hydraulicFactor * _ = _; ring
  have hv0_eq : v0 = twoNodeInjNetwork.injNonSlackNode q0 := Fin.ext rfl
  have hm_cases : m = 0 ∨ m = 1 := by
    fin_cases m
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hm_cases with rfl | rfl
  · refine ⟨fun _ ↦ dpV t / σ₁ ^ 2, fun j ↦ by
        fin_cases j; simpa [ρNode] using (hderiv t ht).div_const (σ₁ ^ 2), ?_⟩
    ext j; have hj : j = v0 := by fin_cases j; rfl
    subst hj; dsimp only
    have hd_inj : (injProjMat twoNodeInjNetwork *ᵥ β t 0 +
          withdrawProjMat twoNodeInjNetwork *ᵥ vecMassFraction (ρNode t) 0) v0 = β t 0 q0 :=
      hv0_eq ▸ demandCoeff_apply_inj twoNodeInjNetwork (β t 0) (vecMassFraction (ρNode t) 0) q0
    have hn_inj : netDemandVec twoNodeInjNetwork (q t)
          (Fin.elim0 : Fin twoNodeInjNetwork.withdrawCount → ℝ) v0 = -q t q0 :=
      hv0_eq ▸ netDemandVec_inj twoNodeInjNetwork (q t)
        (Fin.elim0 : Fin twoNodeInjNetwork.withdrawCount → ℝ) q0
    rw [massMatrix_mulVec_apply, Pi.sub_apply, signedNonSlackIncidence_transpose_area_mulVec,
      twoNodeInj_inEdges_0, twoNodeInj_outEdges_0, Finset.sum_singleton, Finset.sum_empty,
      sub_zero, inletVec_apply_slack twoNodeInjNetwork _ _ hsrc0, hd_inj, hn_inj, hF]
    have hα : vecMassFraction (s t) 0 s0 = 1 := by
      simp only [vecMassFraction_apply, massFraction_zero, s, ite_true, one_ne_zero, ite_false,
        add_zero]; exact div_self (div_pos (by norm_num) hσ₁_sq).ne'
    rw [hα, show β t 0 q0 = 1 from rfl]; dsimp only [r₀, q]
    change massMatrix twoNodeInjNetwork twoNodeControls v0 v0 * (dpV t / σ₁ ^ 2) =
      trunkGasPipe.crossSectionArea * _ - _
    field_simp [hσ₁_sq.ne', hσ₁_pos.ne']; ring
  · refine ⟨fun _ ↦ 0, fun j ↦ by
        fin_cases j; simpa [ρNode] using hasDerivAt_const t (0 : ℝ), ?_⟩
    ext j; have hj : j = v0 := by fin_cases j; rfl
    subst hj; dsimp only
    have hd_inj : (injProjMat twoNodeInjNetwork *ᵥ β t 1 +
          withdrawProjMat twoNodeInjNetwork *ᵥ vecMassFraction (ρNode t) 1) v0 = β t 1 q0 :=
      hv0_eq ▸ demandCoeff_apply_inj twoNodeInjNetwork (β t 1) (vecMassFraction (ρNode t) 1) q0
    have hn_inj : netDemandVec twoNodeInjNetwork (q t)
          (Fin.elim0 : Fin twoNodeInjNetwork.withdrawCount → ℝ) v0 = -q t q0 :=
      hv0_eq ▸ netDemandVec_inj twoNodeInjNetwork (q t)
        (Fin.elim0 : Fin twoNodeInjNetwork.withdrawCount → ℝ) q0
    rw [massMatrix_mulVec_apply, mul_zero, Pi.sub_apply,
      signedNonSlackIncidence_transpose_area_mulVec, twoNodeInj_inEdges_0, twoNodeInj_outEdges_0,
      Finset.sum_singleton, Finset.sum_empty, sub_zero,
      inletVec_apply_slack twoNodeInjNetwork _ _ hsrc0, hd_inj, hn_inj]
    have hα : vecMassFraction (s t) 1 s0 = 0 := by
      simp only [vecMassFraction_apply, massFraction_one, s, ite_true, one_ne_zero, ite_false,
        zero_div]
    rw [hα, show β t 1 q0 = 0 from rfl]; ring

/-- **Erratum counterexample for `main.tex:428`**: on `twoNodeInjNetwork` over `[0, 1/2]` with
pure component `0` (`σ₁ = 377`), constant slack pressure `10`, `ε = 1/2 ≤ 1`, and identical initial
pressure `8`, choosing `p₁(t) = 8 + t` and `p₂(t) = 8 + t / 2` satisfies all hypotheses of
Proposition 1 including strictly positive injections `0 < q₂ ≤ q₁` (`main.tex:169`), solves both
`IsIsolatedPressureODE` and `IsPartialDensityODE`, yet yields `p₂(1/2) < p₁(1/2)` and
`ρ₂(1/2) < ρ₁(1/2)`. -/
theorem prop1_reverse_inj_counterexample :
    ∃ (ctrl : ℝ → NetworkControls twoNodeInjNetwork.edgeCount)
      (s : ℝ → Fin 2 → Fin twoNodeInjNetwork.slackCount → ℝ)
      (β : ℝ → Fin 2 → Fin twoNodeInjNetwork.injCount → ℝ)
      (q₁ q₂ : ℝ → Fin twoNodeInjNetwork.injCount → ℝ)
      (ρNode₁ ρNode₂ : ℝ → Fin 2 → Fin twoNodeInjNetwork.nonSlackCount → ℝ),
      let T : ℝ := 1 / 2
      let ε : ℝ := 1 / 2
      let v0 : Fin twoNodeInjNetwork.nonSlackCount := ⟨0, by decide⟩
      let cSq : Fin twoNodeInjNetwork.nonSlackCount → ℝ :=
        fun _ ↦ twoNodeInjNetwork.waves.sigma1 ^ 2
      let pSlack : ℝ → Fin twoNodeInjNetwork.slackCount → ℝ :=
        fun t ↦ totalPressureVec twoNodeInjNetwork.waves (s t 0) (s t 1)
      let aSq : ℝ → Fin twoNodeInjNetwork.slackCount → ℝ :=
        fun t ↦ slackWaveSpeedSq twoNodeInjNetwork
          (vecMassFraction (s t) 0) (vecMassFraction (s t) 1)
      let bSq : ℝ → Fin twoNodeInjNetwork.injCount → ℝ :=
        fun t ↦ injWaveSpeedSq twoNodeInjNetwork (β t 0) (β t 1)
      let p₁ : ℝ → Fin twoNodeInjNetwork.nonSlackCount → ℝ :=
        fun t ↦ totalPressureVec twoNodeInjNetwork.waves (ρNode₁ t 0) (ρNode₁ t 1)
      let p₂ : ℝ → Fin twoNodeInjNetwork.nonSlackCount → ℝ :=
        fun t ↦ totalPressureVec twoNodeInjNetwork.waves (ρNode₂ t 0) (ρNode₂ t 1)
      twoNodeInjNetwork.NoIncomingToSlack ∧
      (∀ j, (twoNodeInjNetwork.inEdges (twoNodeInjNetwork.nonSlackNode j)).Nonempty) ∧
      twoNodeInjNetwork.withdrawCount = 0 ∧
      ε ≤ 1 ∧
      (∀ t ∈ Icc 0 T, ∀ j, ρNode₁ t 0 j = 1 * (ρNode₁ t 0 j + ρNode₁ t 1 j) ∧
        ρNode₁ t 1 j = 0 * (ρNode₁ t 0 j + ρNode₁ t 1 j)) ∧
      (∀ t ∈ Icc 0 T, ∀ j, ρNode₂ t 0 j = 1 * (ρNode₂ t 0 j + ρNode₂ t 1 j) ∧
        ρNode₂ t 1 j = 0 * (ρNode₂ t 0 j + ρNode₂ t 1 j)) ∧
      IsPartialDensityODE twoNodeInjNetwork T ctrl s β
        (fun t ↦ netDemandVec twoNodeInjNetwork (q₁ t)
          (Fin.elim0 : Fin twoNodeInjNetwork.withdrawCount → ℝ)) ρNode₁ ∧
      IsPartialDensityODE twoNodeInjNetwork T ctrl s β
        (fun t ↦ netDemandVec twoNodeInjNetwork (q₂ t)
          (Fin.elim0 : Fin twoNodeInjNetwork.withdrawCount → ℝ)) ρNode₂ ∧
      IsIsolatedPressureODE twoNodeInjNetwork T ctrl pSlack aSq bSq cSq
        (fun t ↦ netDemandVec twoNodeInjNetwork (q₁ t)
          (Fin.elim0 : Fin twoNodeInjNetwork.withdrawCount → ℝ)) p₁ ∧
      IsIsolatedPressureODE twoNodeInjNetwork T ctrl pSlack aSq bSq cSq
        (fun t ↦ netDemandVec twoNodeInjNetwork (q₂ t)
          (Fin.elim0 : Fin twoNodeInjNetwork.withdrawCount → ℝ)) p₂ ∧
      (∀ t ∈ Icc 0 T, (∀ m i, 0 ≤ s t m i) ∧ (∀ m i, 0 ≤ β t m i) ∧
        (∀ i, 0 < q₁ t i ∧ 0 < q₂ t i) ∧
        (∀ i, 0 < pSlack t i) ∧ (∀ j, 0 < p₁ t j) ∧ (∀ j, 0 < p₂ t j)) ∧
      (∀ t ∈ Icc 0 T, ∀ k,
        edgeOverPressure twoNodeInjNetwork (ctrl t) (p₁ t) k <
          edgeUnderPressure twoNodeInjNetwork (ctrl t) (pSlack t) (p₁ t) k ∧
        edgeOverPressure twoNodeInjNetwork (ctrl t) (p₂ t) k <
          edgeUnderPressure twoNodeInjNetwork (ctrl t) (pSlack t) (p₂ t) k) ∧
      (∀ t ∈ Icc 0 T, ∀ k,
        IsEdgeRefined ε
          (edgeUnderPressure twoNodeInjNetwork (ctrl t) (pSlack t) (p₁ t) k)
          (edgeOverPressure twoNodeInjNetwork (ctrl t) (p₁ t) k) ∧
        IsEdgeRefined ε
          (edgeUnderPressure twoNodeInjNetwork (ctrl t) (pSlack t) (p₂ t) k)
          (edgeOverPressure twoNodeInjNetwork (ctrl t) (p₂ t) k)) ∧
      (∀ j, p₁ 0 j ≤ p₂ 0 j) ∧
      (∀ t ∈ Icc 0 T, ∀ i, q₂ t i ≤ q₁ t i) ∧
      p₂ T v0 < p₁ T v0 ∧
      ρNode₂ T 0 v0 < ρNode₁ T 0 v0 := by
  let e0 : Fin twoNodeInjNetwork.edgeCount := ⟨0, by decide⟩
  let s0 : Fin twoNodeInjNetwork.slackCount := ⟨0, by decide⟩
  let v0 : Fin twoNodeInjNetwork.nonSlackCount := ⟨0, by decide⟩
  have hsrc0 : twoNodeInjNetwork.src e0 = twoNodeInjNetwork.slackNode s0 := rfl
  have htgt0 : twoNodeInjNetwork.tgt e0 = twoNodeInjNetwork.nonSlackNode v0 := rfl
  let σ₁ : ℝ := twoNodeInjNetwork.waves.sigma1
  have hσ₁_pos : 0 < σ₁ := twoNodeInjNetwork.waves.sigma1_pos
  have hσ₁_sq : 0 < σ₁ ^ 2 := sq_pos_of_pos hσ₁_pos
  let s : ℝ → Fin 2 → Fin twoNodeInjNetwork.slackCount → ℝ :=
    fun _ m _ ↦ if m = 0 then 10 / σ₁ ^ 2 else 0
  let β : ℝ → Fin 2 → Fin twoNodeInjNetwork.injCount → ℝ :=
    fun _ m _ ↦ if m = 0 then 1 else 0
  let p₁Val : ℝ → ℝ := fun t ↦ 8 + t
  let p₂Val : ℝ → ℝ := fun t ↦ 8 + t / 2
  let ρNode₁ : ℝ → Fin 2 → Fin twoNodeInjNetwork.nonSlackCount → ℝ :=
    fun t m _ ↦ if m = 0 then p₁Val t / σ₁ ^ 2 else 0
  let ρNode₂ : ℝ → Fin 2 → Fin twoNodeInjNetwork.nonSlackCount → ℝ :=
    fun t m _ ↦ if m = 0 then p₂Val t / σ₁ ^ 2 else 0
  let r₀ := massMatrix twoNodeInjNetwork twoNodeControls v0 v0
  let q₁ : ℝ → Fin twoNodeInjNetwork.injCount → ℝ := fun t _ ↦
    (r₀ * 1 - σ₁ * trunkGasPipe.crossSectionArea * trunkGasPipe.hydraulicFactor *
      Real.sqrt (p₁Val t * (10 - p₁Val t))) / σ₁ ^ 2
  let q₂ : ℝ → Fin twoNodeInjNetwork.injCount → ℝ := fun t _ ↦
    (r₀ * (1 / 2) - σ₁ * trunkGasPipe.crossSectionArea * trunkGasPipe.hydraulicFactor *
      Real.sqrt (p₂Val t * (10 - p₂Val t))) / σ₁ ^ 2
  refine ⟨fun _ ↦ twoNodeControls, s, β, q₁, q₂, ρNode₁, ρNode₂, ?_⟩
  dsimp only
  have hr₀_pos : 0 < r₀ := massMatrix_diag_pos twoNodeInjNetwork twoNodeControls
    (twoNodeInjNetwork_inEdges_nonempty v0)
  have hr₀_eq : r₀ = trunkGasPipe.crossSectionArea * 20000 := by
    dsimp only [r₀]
    rw [massMatrix_diag_eq, twoNodeInj_inEdges_0, Finset.sum_singleton]
    change trunkGasPipe.crossSectionArea * trunkGasPipe.length * 1 = _
    rw [trunkGasPipe_length]; ring
  have hΛ₀_ub : trunkGasPipe.hydraulicFactor < 1 / 10 := by
    have hsq : trunkGasPipe.hydraulicFactor ^ 2 = 2 * 0.9144 / (0.01 * 20000) := by
      rw [trunkGasPipe.hydraulicFactor_sq, trunkGasPipe_diameter,
        trunkGasPipe_friction, trunkGasPipe_length]
    rw [← sq_lt_sq₀ trunkGasPipe.hydraulicFactor_pos.le (by norm_num), hsq]; norm_num
  have hpS_eq : ∀ t i, totalPressureVec twoNodeInjNetwork.waves (s t 0) (s t 1) i = 10 := by
    intro t i; fin_cases i; rw [totalPressureVec_apply, daltonPressure_def]
    change σ₁ ^ 2 * (10 / σ₁ ^ 2) + twoNodeInjNetwork.waves.sigma2 ^ 2 * 0 = 10
    field_simp [hσ₁_sq.ne']; ring
  have hp₁_eq : ∀ t j, totalPressureVec twoNodeInjNetwork.waves (ρNode₁ t 0) (ρNode₁ t 1) j =
      p₁Val t := fun t j ↦ by
    fin_cases j; rw [totalPressureVec_apply, daltonPressure_def]
    change σ₁ ^ 2 * (p₁Val t / σ₁ ^ 2) + twoNodeInjNetwork.waves.sigma2 ^ 2 * 0 = p₁Val t
    field_simp [hσ₁_sq.ne']; ring
  have hp₂_eq : ∀ t j, totalPressureVec twoNodeInjNetwork.waves (ρNode₂ t 0) (ρNode₂ t 1) j =
      p₂Val t := fun t j ↦ by
    fin_cases j; rw [totalPressureVec_apply, daltonPressure_def]
    change σ₁ ^ 2 * (p₂Val t / σ₁ ^ 2) + twoNodeInjNetwork.waves.sigma2 ^ 2 * 0 = p₂Val t
    field_simp [hσ₁_sq.ne']; ring
  have hode₁ := twoNode_pureZero_isPartialDensityODE p₁Val (fun _ ↦ 1)
    (fun t ht ↦ by dsimp [p₁Val]; constructor <;> linarith [ht.1, ht.2])
    (fun t _ ↦ by simpa [p₁Val] using (hasDerivAt_id' t).const_add (8 : ℝ))
  have hode₂ := twoNode_pureZero_isPartialDensityODE p₂Val (fun _ ↦ 1 / 2)
    (fun t ht ↦ by dsimp [p₂Val]; constructor <;> linarith [ht.1, ht.2])
    (fun t _ ↦ by simpa [p₂Val] using ((hasDerivAt_id' t).div_const (2 : ℝ)).const_add (8 : ℝ))
  have hiso₁ := isIsolatedPressureODE_of_isPartialDensityODE
    (η := fun m _ ↦ if m = 0 then 1 else 0) hode₁
    (fun t _ m j ↦ by fin_cases m <;> fin_cases j <;> simp)
    (fun _ ↦ by norm_num; exact hσ₁_sq)
  have hiso₂ := isIsolatedPressureODE_of_isPartialDensityODE
    (η := fun m _ ↦ if m = 0 then 1 else 0) hode₂
    (fun t _ m j ↦ by fin_cases m <;> fin_cases j <;> simp)
    (fun _ ↦ by norm_num; exact hσ₁_sq)
  have hcEq : (fun _ : Fin twoNodeInjNetwork.nonSlackCount ↦
      twoNodeInjNetwork.waves.sigma1 ^ 2 * (if (0 : Fin 2) = 0 then (1 : ℝ) else 0) +
        twoNodeInjNetwork.waves.sigma2 ^ 2 * (if (1 : Fin 2) = 0 then (1 : ℝ) else 0)) =
      fun _ ↦ twoNodeInjNetwork.waves.sigma1 ^ 2 := funext fun _ ↦ by norm_num
  rw [hcEq] at hiso₁ hiso₂
  have hq_le : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ i, q₂ t i ≤ q₁ t i := by
    intro t ht i; fin_cases i; dsimp only [q₁, q₂, p₁Val, p₂Val]
    rw [div_le_div_iff_of_pos_right hσ₁_sq]
    have hrt : Real.sqrt ((8 + t) * (10 - (8 + t))) ≤
        Real.sqrt ((8 + t / 2) * (10 - (8 + t / 2))) :=
      Real.sqrt_le_sqrt (by nlinarith [ht.1, ht.2])
    have hcoeff : 0 ≤ σ₁ * trunkGasPipe.crossSectionArea * trunkGasPipe.hydraulicFactor :=
      mul_nonneg (mul_nonneg hσ₁_pos.le trunkGasPipe.crossSectionArea_pos.le)
        trunkGasPipe.hydraulicFactor_pos.le
    nlinarith [hr₀_pos, mul_le_mul_of_nonneg_left hrt hcoeff]
  have hq₂_pos : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ i, 0 < q₂ t i := by
    intro t ht i; fin_cases i; dsimp only [q₂, p₂Val]
    refine div_pos ?_ hσ₁_sq
    have hσ₁_eq : σ₁ = 377 := hydrogenMethaneWaveSpeeds_sigma1
    have hrt_ub : Real.sqrt ((8 + t / 2) * (10 - (8 + t / 2))) < 5 := by
      rw [Real.sqrt_lt' (by norm_num)]; nlinarith [ht.1, ht.2]
    have h0 : σ₁ * trunkGasPipe.hydraulicFactor < 377 * (1 / 10) := by
      rw [hσ₁_eq]; linarith
    have h1 : σ₁ * trunkGasPipe.hydraulicFactor *
        Real.sqrt ((8 + t / 2) * (10 - (8 + t / 2))) < 377 * (1 / 10) * 5 :=
      mul_lt_mul'' h0 hrt_ub (mul_nonneg hσ₁_pos.le trunkGasPipe.hydraulicFactor_pos.le)
        (Real.sqrt_nonneg _)
    have h2 : trunkGasPipe.crossSectionArea *
        (σ₁ * trunkGasPipe.hydraulicFactor * Real.sqrt ((8 + t / 2) * (10 - (8 + t / 2)))) <
        trunkGasPipe.crossSectionArea * 10000 :=
      mul_lt_mul_of_pos_left (by linarith) trunkGasPipe.crossSectionArea_pos
    rw [hr₀_eq]; linarith
  refine ⟨twoNodeInjNetwork_noIncomingToSlack, twoNodeInjNetwork_inEdges_nonempty, rfl,
    by norm_num, fun t _ j ↦ by fin_cases j; simp [ρNode₁],
    fun t _ j ↦ by fin_cases j; simp [ρNode₂], hode₁, hode₂, hiso₁, hiso₂, ?_, ?_, ?_, ?_, hq_le,
    ?_, ?_⟩
  · intro t ht
    refine ⟨fun m _ ↦ by
        fin_cases m <;> dsimp only [s]
        · exact div_nonneg (by norm_num) hσ₁_sq.le
        · simp,
      fun m _ ↦ by fin_cases m <;> dsimp only [β] <;> simp,
      fun i ↦ ⟨(hq₂_pos t ht i).trans_le (hq_le t ht i), hq₂_pos t ht i⟩,
      fun i ↦ by fin_cases i; rw [hpS_eq t]; norm_num,
      fun j ↦ by fin_cases j; rw [hp₁_eq t]; dsimp [p₁Val]; linarith [ht.1],
      fun j ↦ by fin_cases j; rw [hp₂_eq t]; dsimp [p₂Val]; linarith [ht.1]⟩
  · intro t ht k; fin_cases k
    rw [edgeOverPressure_apply_nonSlack twoNodeInjNetwork twoNodeControls _ htgt0,
      edgeUnderPressure_apply_slack twoNodeInjNetwork twoNodeControls _ _ hsrc0,
      edgeOverPressure_apply_nonSlack twoNodeInjNetwork twoNodeControls _ htgt0,
      edgeUnderPressure_apply_slack twoNodeInjNetwork twoNodeControls _ _ hsrc0,
      hp₁_eq t v0, hp₂_eq t v0, hpS_eq t s0]
    change 1 * p₁Val t < 1 * 10 ∧ 1 * p₂Val t < 1 * 10
    dsimp only [p₁Val, p₂Val]; constructor <;> linarith [ht.1, ht.2]
  · intro t ht k; fin_cases k
    rw [edgeOverPressure_apply_nonSlack twoNodeInjNetwork twoNodeControls _ htgt0,
      edgeUnderPressure_apply_slack twoNodeInjNetwork twoNodeControls _ _ hsrc0,
      edgeOverPressure_apply_nonSlack twoNodeInjNetwork twoNodeControls _ htgt0,
      edgeUnderPressure_apply_slack twoNodeInjNetwork twoNodeControls _ _ hsrc0,
      hp₁_eq t v0, hp₂_eq t v0, hpS_eq t s0]
    change IsEdgeRefined (1 / 2) (1 * 10) (1 * p₁Val t) ∧
      IsEdgeRefined (1 / 2) (1 * 10) (1 * p₂Val t)
    simp only [one_mul, isEdgeRefined_iff]; dsimp only [p₁Val, p₂Val]
    have h1 : |8 + t - 10| = 2 - t := by rw [abs_of_neg (by linarith [ht.2])]; ring
    have h2 : |8 + t / 2 - 10| = 2 - t / 2 := by rw [abs_of_neg (by linarith [ht.2])]; ring
    rw [h1, h2]
    exact ⟨⟨by rw [div_lt_iff₀ (by norm_num)]; linarith [ht.1],
      by rw [div_lt_iff₀ (by linarith [ht.1])]; linarith [ht.1]⟩,
      ⟨by rw [div_lt_iff₀ (by norm_num)]; linarith [ht.1],
       by rw [div_lt_iff₀ (by linarith [ht.1])]; linarith [ht.1]⟩⟩
  · intro j; fin_cases j; rw [hp₁_eq 0, hp₂_eq 0]; simp [p₁Val, p₂Val]
  · rw [hp₁_eq (1 / 2), hp₂_eq (1 / 2)]; dsimp only [p₁Val, p₂Val]; norm_num
  · dsimp only [ρNode₁, ρNode₂, p₁Val, p₂Val]; simp only [ite_true]
    exact div_lt_div_of_pos_right (by norm_num) hσ₁_sq

end Prop1Counterexample

/-! ### 2. Proposition 2 Non-Monotonicity via Theorem 1 (`main.tex:460-473`) -/

section Prop2NonMonotonicity

private def p2E0 : Fin threeNodeInjNetwork.edgeCount := ⟨0, by decide⟩
private def p2E1 : Fin threeNodeInjNetwork.edgeCount := ⟨1, by decide⟩
private def p2S0 : Fin threeNodeInjNetwork.slackCount := ⟨0, by decide⟩
private def p2V0 : Fin threeNodeInjNetwork.nonSlackCount := ⟨0, by decide⟩
private def p2V1 : Fin threeNodeInjNetwork.nonSlackCount := ⟨1, by decide⟩
private abbrev p2I0 : Fin 2 := 0
private abbrev p2I1 : Fin 2 := 1

private def p2Cast (j : Fin threeNodeInjNetwork.nonSlackCount) : Fin 2 := ⟨j.val, j.isLt⟩
private def p2InjCast (i : Fin threeNodeInjNetwork.injCount) : Fin 2 := ⟨i.val, i.isLt⟩

private lemma p2Src0 : threeNodeInjNetwork.src p2E0 = threeNodeInjNetwork.slackNode p2S0 := rfl
private lemma p2Src1 : threeNodeInjNetwork.src p2E1 = threeNodeInjNetwork.nonSlackNode p2V0 := rfl
private lemma p2Tgt0 : threeNodeInjNetwork.tgt p2E0 = threeNodeInjNetwork.nonSlackNode p2V0 := rfl
private lemma p2Tgt1 : threeNodeInjNetwork.tgt p2E1 = threeNodeInjNetwork.nonSlackNode p2V1 := rfl
private lemma p2_inEdges_0 :
    threeNodeInjNetwork.inEdges (threeNodeInjNetwork.nonSlackNode p2V0) = {p2E0} :=
  threeNodeInj_inEdges_0
private lemma p2_outEdges_0 :
    threeNodeInjNetwork.outEdges (threeNodeInjNetwork.nonSlackNode p2V0) = {p2E1} :=
  threeNodeInj_outEdges_0
private lemma p2_inEdges_1 :
    threeNodeInjNetwork.inEdges (threeNodeInjNetwork.nonSlackNode p2V1) = {p2E1} :=
  threeNodeInj_inEdges_1
private lemma p2_outEdges_1 :
    threeNodeInjNetwork.outEdges (threeNodeInjNetwork.nonSlackNode p2V1) = ∅ :=
  threeNodeInj_outEdges_1
private lemma p2_pipe_0 : threeNodeInjNetwork.pipe p2E0 = trunkGasPipe := rfl
private lemma p2_pipe_1 : threeNodeInjNetwork.pipe p2E1 = branchGasPipe := rfl
private lemma p2Cast_v0 : p2Cast p2V0 = p2I0 := rfl
private lemma p2Cast_v1 : p2Cast p2V1 = p2I1 := rfl
private lemma p2InjCast_v0 {h : p2V0.val < threeNodeInjNetwork.injCount} :
    p2InjCast ⟨p2V0.val, h⟩ = p2I0 := rfl
private lemma p2InjCast_v1 {h : p2V1.val < threeNodeInjNetwork.injCount} :
    p2InjCast ⟨p2V1.val, h⟩ = p2I1 := rfl

/-- Constant $7\ \mathrm{MPa}$ slack pressure for the Proposition 2 vector field. -/
def pSlack₀ : Fin threeNodeInjNetwork.slackCount → ℝ := fun _ ↦ 7e6

private noncomputable def sMid : ℝ :=
  (hydrogenMethaneWaveSpeeds.sigma1 ^ 2 + hydrogenMethaneWaveSpeeds.sigma2 ^ 2) / 2

private lemma sMid_val : sMid = 628210.18 := by
  rw [sMid, hydrogenMethaneWaveSpeeds_sigma1, hydrogenMethaneWaveSpeeds_sigma2]; norm_num

/-- Midpoint slack squared wave speed for the Proposition 2 vector field. -/
noncomputable def aSq₀ : Fin threeNodeInjNetwork.slackCount → ℝ := fun _ ↦ sMid

/-- Midpoint injection squared wave speed for the Proposition 2 vector field. -/
noncomputable def bSq₀ : Fin threeNodeInjNetwork.injCount → ℝ := fun _ ↦ sMid

/-- Lower box bounds `(ρ₀, ρ₁, p₀, p₁) = (10, 10, 6e6, 5e6)` for the Proposition 2 state box. -/
def prop2BoxLo : Fin 2 ⊕ Fin 2 → ℝ
  | Sum.inl _ => 10
  | Sum.inr j => if j.val = 0 then 6e6 else 5e6

/-- Upper box bounds `(ρ₀, ρ₁, p₀, p₁) = (20, 20, 6.5e6, 5.5e6)` for the Proposition 2 state box.
-/
def prop2BoxHi : Fin 2 ⊕ Fin 2 → ℝ
  | Sum.inl _ => 20
  | Sum.inr j => if j.val = 0 then 6.5e6 else 5.5e6

/-- Compact convex positive-flow state box on `threeNodeInjNetwork`. -/
def prop2StateSet : Set (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) :=
  {x | ∀ i, prop2BoxLo i ≤ x i ∧ x i ≤ prop2BoxHi i}

/-- Control domain `[0, 1]` for Proposition 2 non-monotonicity. -/
def prop2CtrlSet : Set (EuclideanSpace ℝ (Fin 1)) := ODE.boxCube (Fin 1) 0 1

/-- Positive injection input domain `[10, 20]^2` for Proposition 2 non-monotonicity. -/
def prop2InputSet : Set (EuclideanSpace ℝ (Fin 2)) := ODE.boxCube (Fin 2) 10 20

/-- Total density-pressure vector field on `EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)` for
`threeNodeInjNetwork` with `threeNodeInjControls`, `pSlack₀ = 7e6`, and `aSq₀ = bSq₀ = sMid`. -/
@[expose] noncomputable def totalDensityPressureField
    (x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) (_u : EuclideanSpace ℝ (Fin 1))
    (d : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
  let ρ : Fin 2 → ℝ := fun j ↦ x (Sum.inl j)
  let p : Fin 2 → ℝ := fun j ↦ x (Sum.inr j)
  let dem : Fin 2 → ℝ := netDemandVec threeNodeInjNetwork (fun i ↦ d i) Fin.elim0
  WithLp.toLp 2 fun
    | Sum.inl j => totalDensityPressureRhsRho threeNodeInjNetwork threeNodeInjControls
        pSlack₀ dem ρ p j
    | Sum.inr j => totalDensityPressureRhsP threeNodeInjNetwork threeNodeInjControls
        pSlack₀ aSq₀ bSq₀ dem ρ p j

/-- Unfolding formula for `totalDensityPressureField`. -/
theorem totalDensityPressureField_def
    (x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) (u : EuclideanSpace ℝ (Fin 1))
    (d : EuclideanSpace ℝ (Fin 2)) :
    totalDensityPressureField x u d =
      WithLp.toLp 2 fun
        | Sum.inl j => totalDensityPressureRhsRho threeNodeInjNetwork threeNodeInjControls
            pSlack₀ (netDemandVec threeNodeInjNetwork (fun i ↦ d i) Fin.elim0)
            (fun m ↦ x (Sum.inl m)) (fun m ↦ x (Sum.inr m)) j
        | Sum.inr j => totalDensityPressureRhsP threeNodeInjNetwork threeNodeInjControls
            pSlack₀ aSq₀ bSq₀ (netDemandVec threeNodeInjNetwork (fun i ↦ d i) Fin.elim0)
            (fun m ↦ x (Sum.inl m)) (fun m ↦ x (Sum.inr m)) j := rfl

/-- Density coordinate evaluation of `totalDensityPressureField`. -/
@[simp]
theorem totalDensityPressureField_apply_inl
    (x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) (u : EuclideanSpace ℝ (Fin 1))
    (d : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    totalDensityPressureField x u d (Sum.inl j) =
      totalDensityPressureRhsRho threeNodeInjNetwork threeNodeInjControls
        pSlack₀ (netDemandVec threeNodeInjNetwork (fun i ↦ d i) Fin.elim0)
        (fun m ↦ x (Sum.inl m)) (fun m ↦ x (Sum.inr m)) j := rfl

/-- Pressure coordinate evaluation of `totalDensityPressureField`. -/
@[simp]
theorem totalDensityPressureField_apply_inr
    (x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) (u : EuclideanSpace ℝ (Fin 1))
    (d : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    totalDensityPressureField x u d (Sum.inr j) =
      totalDensityPressureRhsP threeNodeInjNetwork threeNodeInjControls
        pSlack₀ aSq₀ bSq₀ (netDemandVec threeNodeInjNetwork (fun i ↦ d i) Fin.elim0)
        (fun m ↦ x (Sum.inl m)) (fun m ↦ x (Sum.inr m)) j := rfl

private lemma p2WithdrawZero : threeNodeInjNetwork.withdrawCount = 0 := rfl

private lemma totalDensityPressureField_apply_inl_ns
    (x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) (u : EuclideanSpace ℝ (Fin 1))
    (d : EuclideanSpace ℝ (Fin 2)) (j : Fin threeNodeInjNetwork.nonSlackCount) :
    totalDensityPressureField x u d (Sum.inl (p2Cast j)) =
      totalDensityPressureRhsRho threeNodeInjNetwork threeNodeInjControls
        pSlack₀ (netDemandVec threeNodeInjNetwork (fun i ↦ d (p2InjCast i))
          (fun w ↦ (p2WithdrawZero ▸ w).elim0))
        (fun m ↦ x (Sum.inl (p2Cast m))) (fun m ↦ x (Sum.inr (p2Cast m))) j := rfl

private lemma totalDensityPressureField_apply_inr_ns
    (x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) (u : EuclideanSpace ℝ (Fin 1))
    (d : EuclideanSpace ℝ (Fin 2)) (j : Fin threeNodeInjNetwork.nonSlackCount) :
    totalDensityPressureField x u d (Sum.inr (p2Cast j)) =
      totalDensityPressureRhsP threeNodeInjNetwork threeNodeInjControls
        pSlack₀ aSq₀ bSq₀ (netDemandVec threeNodeInjNetwork (fun i ↦ d (p2InjCast i))
          (fun w ↦ (p2WithdrawZero ▸ w).elim0))
        (fun m ↦ x (Sum.inl (p2Cast m))) (fun m ↦ x (Sum.inr (p2Cast m))) j := rfl

private lemma prop2BoxLo_lt_hi (i : Fin 2 ⊕ Fin 2) : prop2BoxLo i < prop2BoxHi i := by
  rcases i with j | j <;> fin_cases j <;> simp [prop2BoxLo, prop2BoxHi] <;> norm_num

private lemma prop2StateSet_convex : Convex ℝ prop2StateSet := by
  intro x hx y hy a b ha hb hab i
  have h1 := hx i; have h2 := hy i
  change prop2BoxLo i ≤ a * x i + b * y i ∧ a * x i + b * y i ≤ prop2BoxHi i
  have h1l := mul_le_mul_of_nonneg_left h1.1 ha
  have h2l := mul_le_mul_of_nonneg_left h2.1 hb
  have h1u := mul_le_mul_of_nonneg_left h1.2 ha
  have h2u := mul_le_mul_of_nonneg_left h2.2 hb
  refine ⟨?_, ?_⟩
  · rw [← one_mul (prop2BoxLo i), ← hab, add_mul]; exact add_le_add h1l h2l
  · rw [← one_mul (prop2BoxHi i), ← hab, add_mul]; exact add_le_add h1u h2u

private lemma prop2StateSet_isCompact : IsCompact prop2StateSet := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)
  have hEq : prop2StateSet = e.symm '' (univ.pi fun i ↦ Icc (prop2BoxLo i) (prop2BoxHi i)) := by
    ext x; constructor
    · intro hx; exact ⟨e x, fun i _ ↦ hx i, e.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩ i; exact hy i (mem_univ i)
  rw [hEq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.symm.continuous

private lemma boxCube_isCompact (n : ℕ) (l u : ℝ) :
    IsCompact (ODE.boxCube (Fin n) l u) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  have hEq : ODE.boxCube (Fin n) l u = e.symm '' (univ.pi fun _ ↦ Icc l u) := by
    ext x; constructor
    · intro hx; exact ⟨e x, fun i _ ↦ hx i, e.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩ i; exact hy i (mem_univ i)
  rw [hEq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.symm.continuous

private lemma boxCube_int_nonempty (n : ℕ) {l u : ℝ} (hlu : l < u) :
    (interior (ODE.boxCube (Fin n) l u)).Nonempty := by
  let m : ℝ := (l + u) / 2
  let x₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ m)
  refine ⟨x₀, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
    ⟨(u - l) / 2, by linarith, fun y hy i ↦ ?_⟩)⟩
  have h1 : |y i - m| ≤ ‖y - x₀‖ := by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y - x₀) i
  have h2 : ‖y - x₀‖ < (u - l) / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  obtain ⟨hl, hu⟩ := abs_lt.mp (h1.trans_lt h2)
  exact ⟨by dsimp [m] at hl; linarith, by dsimp [m] at hu; linarith⟩

private lemma mem_interior_prop2StateSet_of_strict {x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)}
    (hx : ∀ i, prop2BoxLo i < x i ∧ x i < prop2BoxHi i) : x ∈ interior prop2StateSet := by
  let U : Set (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) :=
    ⋂ i, (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ y i) ⁻¹' Ioo (prop2BoxLo i) (prop2BoxHi i)
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
  have hU_sub : U ⊆ prop2StateSet := fun y hy i ↦ by
    have hi := mem_iInter.mp hy i; exact ⟨hi.1.le, hi.2.le⟩
  exact mem_interior.mpr ⟨U, hU_sub, hU_open, mem_iInter.mpr hx⟩

private lemma prop2StateSet_interior_nonempty : (interior prop2StateSet).Nonempty := by
  let x₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := WithLp.toLp 2 fun
    | Sum.inl _ => (15 : ℝ)
    | Sum.inr j => if j.val = 0 then 6.25e6 else 5.25e6
  refine ⟨x₀, mem_interior_prop2StateSet_of_strict fun i ↦ ?_⟩
  rcases i with j | j <;> fin_cases j <;> simp [x₀, prop2BoxLo, prop2BoxHi] <;> norm_num

private def prop2PosSet : Set (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) :=
  {x | (∀ j, 0 < x (Sum.inl j)) ∧ (∀ j, 0 < x (Sum.inr j)) ∧
    x (Sum.inr p2I0) < 7e6 ∧ x (Sum.inr p2I1) < x (Sum.inr p2I0)}

private lemma prop2PosSet_isOpen : IsOpen prop2PosSet := by
  have h1 : IsOpen {x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) | ∀ j, 0 < x (Sum.inl j)} := by
    rw [show {x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) | ∀ j, 0 < x (Sum.inl j)} =
        ⋂ j, (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ y (Sum.inl j)) ⁻¹' Ioi 0 by
      ext y; simp]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioi.preimage (EuclideanSpace.proj _).continuous
  have h2 : IsOpen {x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) | ∀ j, 0 < x (Sum.inr j)} := by
    rw [show {x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) | ∀ j, 0 < x (Sum.inr j)} =
        ⋂ j, (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ y (Sum.inr j)) ⁻¹' Ioi 0 by
      ext y; simp]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioi.preimage (EuclideanSpace.proj _).continuous
  have h3 : IsOpen {x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) | x (Sum.inr p2I0) < 7e6} :=
    isOpen_lt (EuclideanSpace.proj (Sum.inr p2I0)).continuous continuous_const
  have h4 : IsOpen {x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) | x (Sum.inr p2I1) < x (Sum.inr p2I0)} :=
    isOpen_lt (EuclideanSpace.proj (Sum.inr p2I1)).continuous
      (EuclideanSpace.proj (Sum.inr p2I0)).continuous
  exact h1.inter (h2.inter (h3.inter h4))

private lemma prop2StateSet_subset_posSet : prop2StateSet ⊆ prop2PosSet := by
  intro x hx
  have hρ0 := hx (Sum.inl p2I0); have hρ1 := hx (Sum.inl p2I1)
  have hp0 := hx (Sum.inr p2I0); have hp1 := hx (Sum.inr p2I1)
  simp only [prop2BoxLo, prop2BoxHi, p2I0, p2I1, Fin.val_zero, Fin.val_one,
    ite_true, Nat.one_ne_zero, ite_false] at hρ0 hρ1 hp0 hp1
  refine ⟨fun j ↦ by fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one] <;> linarith,
    fun j ↦ by fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one] <;> linarith,
    by linarith, by linarith⟩

private lemma prop2_posFlow_of_mem_posSet {x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)}
    (hx : x ∈ prop2PosSet) (k : Fin threeNodeInjNetwork.edgeCount) :
    edgeOverPressure threeNodeInjNetwork threeNodeInjControls
        (fun m ↦ x (Sum.inr (m.cast rfl))) k <
      edgeUnderPressure threeNodeInjNetwork threeNodeInjControls pSlack₀
        (fun m ↦ x (Sum.inr (m.cast rfl))) k := by
  fin_cases k
  · rw [edgeOverPressure_apply_nonSlack threeNodeInjNetwork threeNodeInjControls _
        (rfl : threeNodeInjNetwork.tgt _ = threeNodeInjNetwork.nonSlackNode p2V0),
      edgeUnderPressure_apply_slack threeNodeInjNetwork threeNodeInjControls _ _
        (rfl : threeNodeInjNetwork.src _ = threeNodeInjNetwork.slackNode p2S0)]
    change 1 * x (Sum.inr p2I0) < 1 * 7e6; linarith [hx.2.2.1]
  · rw [edgeOverPressure_apply_nonSlack threeNodeInjNetwork threeNodeInjControls _
        (rfl : threeNodeInjNetwork.tgt _ = threeNodeInjNetwork.nonSlackNode p2V1),
      edgeUnderPressure_apply_nonSlack threeNodeInjNetwork threeNodeInjControls _ _
        (rfl : threeNodeInjNetwork.src _ = threeNodeInjNetwork.nonSlackNode p2V0)]
    change 1 * x (Sum.inr p2I1) < 1 * x (Sum.inr p2I0); linarith [hx.2.2.2]

private lemma prop2_edgeRefined_of_mem_stateSet {x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)}
    (hx : x ∈ prop2StateSet) (k : Fin threeNodeInjNetwork.edgeCount) :
    IsEdgeRefined (1 / 2)
      (edgeUnderPressure threeNodeInjNetwork threeNodeInjControls pSlack₀
        (fun m ↦ x (Sum.inr (m.cast rfl))) k)
      (edgeOverPressure threeNodeInjNetwork threeNodeInjControls
        (fun m ↦ x (Sum.inr (m.cast rfl))) k) := by
  have hp0 := hx (Sum.inr p2I0); have hp1 := hx (Sum.inr p2I1)
  simp only [prop2BoxLo, prop2BoxHi, p2I0, p2I1, Fin.val_zero, Fin.val_one,
    ite_true, Nat.one_ne_zero, ite_false] at hp0 hp1
  fin_cases k
  · rw [edgeOverPressure_apply_nonSlack threeNodeInjNetwork threeNodeInjControls _
        (rfl : threeNodeInjNetwork.tgt _ = threeNodeInjNetwork.nonSlackNode p2V0),
      edgeUnderPressure_apply_slack threeNodeInjNetwork threeNodeInjControls _ _
        (rfl : threeNodeInjNetwork.src _ = threeNodeInjNetwork.slackNode p2S0)]
    change IsEdgeRefined (1 / 2) (1 * 7e6) (1 * x (Sum.inr p2I0))
    simp only [one_mul, isEdgeRefined_iff]
    rw [abs_of_neg (by linarith : x (Sum.inr p2I0) - 7e6 < 0)]
    exact ⟨by rw [div_lt_iff₀ (by norm_num)]; linarith,
      by rw [div_lt_iff₀ (by linarith)]; linarith⟩
  · rw [edgeOverPressure_apply_nonSlack threeNodeInjNetwork threeNodeInjControls _
        (rfl : threeNodeInjNetwork.tgt _ = threeNodeInjNetwork.nonSlackNode p2V1),
      edgeUnderPressure_apply_nonSlack threeNodeInjNetwork threeNodeInjControls _ _
        (rfl : threeNodeInjNetwork.src _ = threeNodeInjNetwork.nonSlackNode p2V0)]
    change IsEdgeRefined (1 / 2) (1 * x (Sum.inr p2I0)) (1 * x (Sum.inr p2I1))
    simp only [one_mul, isEdgeRefined_iff]
    rw [abs_of_neg (by linarith : x (Sum.inr p2I1) - x (Sum.inr p2I0) < 0)]
    exact ⟨by rw [div_lt_iff₀ (by linarith)]; linarith,
      by rw [div_lt_iff₀ (by linarith)]; linarith⟩

private lemma prop2_partialDensity_pos {x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)}
    (hx : x ∈ prop2StateSet) (m j : Fin 2) :
    0 < partialDensityOfTotal threeNodeInjNetwork.waves (x (Sum.inl j)) (x (Sum.inr j)) m := by
  have hρ := hx (Sum.inl j); have hp := hx (Sum.inr j)
  have hρ_lo : 10 ≤ x (Sum.inl j) := hρ.1
  have hρ_hi : x (Sum.inl j) ≤ 20 := hρ.2
  have hp_lo : 5e6 ≤ x (Sum.inr j) := by
    fin_cases j <;> simp only [prop2BoxLo, ite_true, Nat.one_ne_zero, ite_false] at hp <;> linarith
  have hp_hi : x (Sum.inr j) ≤ 6.5e6 := by
    fin_cases j <;> simp only [prop2BoxHi, ite_true, Nat.one_ne_zero, ite_false] at hp <;> linarith
  have hσ1 : threeNodeInjNetwork.waves.sigma1 = 377 := hydrogenMethaneWaveSpeeds_sigma1
  have hσ2 : threeNodeInjNetwork.waves.sigma2 = 2.8 * 377 := hydrogenMethaneWaveSpeeds_sigma2
  fin_cases m
  · change 0 < (threeNodeInjNetwork.waves.sigma2 ^ 2 * x (Sum.inl j) - x (Sum.inr j)) /
        (threeNodeInjNetwork.waves.sigma2 ^ 2 - threeNodeInjNetwork.waves.sigma1 ^ 2)
    rw [hσ1, hσ2]; exact div_pos (by linarith) (by norm_num)
  · change 0 < (x (Sum.inr j) - threeNodeInjNetwork.waves.sigma1 ^ 2 * x (Sum.inl j)) /
        (threeNodeInjNetwork.waves.sigma2 ^ 2 - threeNodeInjNetwork.waves.sigma1 ^ 2)
    rw [hσ1, hσ2]; exact div_pos (by linarith) (by norm_num)

private noncomputable def p2C0 : ℝ := trunkGasPipe.crossSectionArea * trunkGasPipe.hydraulicFactor
private noncomputable def p2C1 : ℝ := branchGasPipe.crossSectionArea * branchGasPipe.hydraulicFactor
private noncomputable def p2R0 : ℝ := massMatrix threeNodeInjNetwork threeNodeInjControls p2V0 p2V0
private noncomputable def p2R1 : ℝ := massMatrix threeNodeInjNetwork threeNodeInjControls p2V1 p2V1

private lemma p2C1_pos : 0 < p2C1 :=
  mul_pos branchGasPipe.crossSectionArea_pos branchGasPipe.hydraulicFactor_pos

private lemma p2R0_pos : 0 < p2R0 :=
  massMatrix_diag_pos threeNodeInjNetwork threeNodeInjControls
    (threeNodeInjNetwork_inEdges_nonempty p2V0)

private lemma p2R1_pos : 0 < p2R1 :=
  massMatrix_diag_pos threeNodeInjNetwork threeNodeInjControls
    (threeNodeInjNetwork_inEdges_nonempty p2V1)

private noncomputable def p2F0 (x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) : ℝ :=
  p2C0 * Real.sqrt (x (Sum.inl p2I0) * (7e6 - x (Sum.inr p2I0)))

private noncomputable def p2F1 (x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) : ℝ :=
  p2C1 * Real.sqrt (x (Sum.inl p2I1) * (x (Sum.inr p2I0) - x (Sum.inr p2I1)))

private noncomputable def prop2PosField
    (p : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
  WithLp.toLp 2 fun
    | Sum.inl j =>
      if j.val = 0 then (p2F0 p.1 - p2F1 p.1 + p.2.2 p2I0) / p2R0
      else (p2F1 p.1 + p.2.2 p2I1) / p2R1
    | Sum.inr j =>
      if j.val = 0 then
        (sMid * p2F0 p.1 - (p.1 (Sum.inr p2I0) / p.1 (Sum.inl p2I0)) * p2F1 p.1 +
          sMid * p.2.2 p2I0) / p2R0
      else
        ((p.1 (Sum.inr p2I0) / p.1 (Sum.inl p2I0)) * p2F1 p.1 + sMid * p.2.2 p2I1) / p2R1

private lemma totalDensityPressureField_eq_posField
    {x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)} (hx : x ∈ prop2PosSet)
    (u : EuclideanSpace ℝ (Fin 1)) (d : EuclideanSpace ℝ (Fin 2)) :
    totalDensityPressureField x u d = prop2PosField (x, u, d) := by
  have hfl := prop2_posFlow_of_mem_posSet hx
  ext i; rcases i with j | j <;> fin_cases j
  · change (totalDensityPressureField x u d).ofLp (Sum.inl (p2Cast p2V0)) = _
    rw [totalDensityPressureField_apply_inl_ns,
      totalDensityPressureRhsRho_posFlow_eq threeNodeInjNetwork_noIncomingToSlack p2WithdrawZero
        threeNodeInjControls pSlack₀ (fun i ↦ d (p2InjCast i))
        (fun m ↦ x (Sum.inl (p2Cast m))) (fun m ↦ x (Sum.inr (p2Cast m)))
        (fun m ↦ hx.1 (p2Cast m)) hfl p2V0]
    simp only [prop2PosField, ite_true]; congr 1
    rw [p2_inEdges_0, p2_outEdges_0, Finset.sum_singleton, Finset.sum_singleton]
    have htgt1 : ∃ i, threeNodeInjNetwork.tgt p2E1 = threeNodeInjNetwork.nonSlackNode i :=
      ⟨p2V1, rfl⟩
    rw [dite_eq_left htgt1]
    have hch : htgt1.choose = p2V1 :=
      threeNodeInjNetwork.nonSlackNode.injective htgt1.choose_spec.symm
    rw [hch, edgeUnderPressure_apply_slack threeNodeInjNetwork threeNodeInjControls _ _ p2Src0]
    simp only [p2F0, p2F1, p2C0, p2C1, pSlack₀, p2_pipe_0, p2_pipe_1,
      threeNodeInjControls_muUnder, threeNodeInjControls_muOver, one_mul]; rfl
  · change (totalDensityPressureField x u d).ofLp (Sum.inl (p2Cast p2V1)) = _
    rw [totalDensityPressureField_apply_inl_ns,
      totalDensityPressureRhsRho_posFlow_eq threeNodeInjNetwork_noIncomingToSlack p2WithdrawZero
        threeNodeInjControls pSlack₀ (fun i ↦ d (p2InjCast i))
        (fun m ↦ x (Sum.inl (p2Cast m))) (fun m ↦ x (Sum.inr (p2Cast m)))
        (fun m ↦ hx.1 (p2Cast m)) hfl p2V1]
    simp only [prop2PosField, Nat.one_ne_zero, ite_false]; congr 1
    rw [p2_inEdges_1, p2_outEdges_1, Finset.sum_singleton, Finset.sum_empty, sub_zero,
      edgeUnderPressure_apply_nonSlack threeNodeInjNetwork threeNodeInjControls _ _ p2Src1]
    simp only [p2F1, p2C1, p2_pipe_1, threeNodeInjControls_muUnder,
      threeNodeInjControls_muOver, one_mul]; rfl
  · change (totalDensityPressureField x u d).ofLp (Sum.inr (p2Cast p2V0)) = _
    rw [totalDensityPressureField_apply_inr_ns,
      totalDensityPressureRhsP_posFlow_eq threeNodeInjNetwork_noIncomingToSlack p2WithdrawZero
        threeNodeInjControls pSlack₀ aSq₀ bSq₀ (fun i ↦ d (p2InjCast i))
        (fun m ↦ x (Sum.inl (p2Cast m))) (fun m ↦ x (Sum.inr (p2Cast m)))
        (fun m ↦ hx.1 (p2Cast m)) hfl p2V0]
    simp only [prop2PosField, ite_true]; congr 1
    rw [p2_inEdges_0, p2_outEdges_0, Finset.sum_singleton, Finset.sum_singleton]
    have htgt1 : ∃ i, threeNodeInjNetwork.tgt p2E1 = threeNodeInjNetwork.nonSlackNode i :=
      ⟨p2V1, rfl⟩
    rw [dite_eq_left htgt1]
    have hch : htgt1.choose = p2V1 :=
      threeNodeInjNetwork.nonSlackNode.injective htgt1.choose_spec.symm
    rw [hch, inletVec_apply_slack threeNodeInjNetwork aSq₀ _ p2Src0,
      edgeUnderPressure_apply_slack threeNodeInjNetwork threeNodeInjControls _ _ p2Src0]
    simp only [p2F0, p2F1, p2C0, p2C1, pSlack₀, aSq₀, bSq₀, p2_pipe_0, p2_pipe_1,
      threeNodeInjControls_muUnder, threeNodeInjControls_muOver, one_mul,
      p2Cast_v0, p2Cast_v1, p2InjCast_v0]
    ring
  · change (totalDensityPressureField x u d).ofLp (Sum.inr (p2Cast p2V1)) = _
    rw [totalDensityPressureField_apply_inr_ns,
      totalDensityPressureRhsP_posFlow_eq threeNodeInjNetwork_noIncomingToSlack p2WithdrawZero
        threeNodeInjControls pSlack₀ aSq₀ bSq₀ (fun i ↦ d (p2InjCast i))
        (fun m ↦ x (Sum.inl (p2Cast m))) (fun m ↦ x (Sum.inr (p2Cast m)))
        (fun m ↦ hx.1 (p2Cast m)) hfl p2V1]
    simp only [prop2PosField, Nat.one_ne_zero, ite_false]; congr 1
    rw [p2_inEdges_1, p2_outEdges_1, Finset.sum_singleton, Finset.sum_empty,
      sub_zero, inletVec_apply_nonSlack threeNodeInjNetwork aSq₀ _ p2Src1,
      edgeUnderPressure_apply_nonSlack threeNodeInjNetwork threeNodeInjControls _ _ p2Src1]
    simp only [p2F1, p2C1, bSq₀, p2_pipe_1, threeNodeInjControls_muUnder,
      threeNodeInjControls_muOver, one_mul, p2Cast_v0, p2Cast_v1, p2InjCast_v1]
    ring

private lemma contDiffOn_totalDensityPressureField :
    ContDiffOn ℝ 1
      (fun p : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) × EuclideanSpace ℝ (Fin 1) ×
          EuclideanSpace ℝ (Fin 2) ↦ totalDensityPressureField p.1 p.2.1 p.2.2)
      (prop2PosSet ×ˢ univ ×ˢ univ) := by
  have hPos : ContDiffOn ℝ 1 prop2PosField (prop2PosSet ×ˢ univ ×ˢ univ) := by
    intro q hq
    apply ContDiffAt.contDiffWithinAt
    have hx : q.1 ∈ prop2PosSet := hq.1
    have hProjX : ∀ i, ContDiffAt ℝ 1
        (fun p : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) × EuclideanSpace ℝ (Fin 1) ×
            EuclideanSpace ℝ (Fin 2) ↦ p.1 i) q := fun i ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst).contDiffAt
    have hProjD : ∀ i, ContDiffAt ℝ 1
        (fun p : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) × EuclideanSpace ℝ (Fin 1) ×
            EuclideanSpace ℝ (Fin 2) ↦ p.2.2 i) q := fun i ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
        (contDiff_snd.comp contDiff_snd)).contDiffAt
    have hRad0 : q.1 (Sum.inl p2I0) * (7e6 - q.1 (Sum.inr p2I0)) ≠ 0 :=
      (mul_pos (hx.1 p2I0) (sub_pos.mpr hx.2.2.1)).ne'
    have hRad1 : q.1 (Sum.inl p2I1) * (q.1 (Sum.inr p2I0) - q.1 (Sum.inr p2I1)) ≠ 0 :=
      (mul_pos (hx.1 p2I1) (sub_pos.mpr hx.2.2.2)).ne'
    have hF0 : ContDiffAt ℝ 1 (fun p ↦ p2F0 p.1) q :=
      contDiffAt_const.mul (((hProjX (Sum.inl p2I0)).mul
        (contDiffAt_const.sub (hProjX (Sum.inr p2I0)))).sqrt hRad0)
    have hF1 : ContDiffAt ℝ 1 (fun p ↦ p2F1 p.1) q :=
      contDiffAt_const.mul (((hProjX (Sum.inl p2I1)).mul
        ((hProjX (Sum.inr p2I0)).sub (hProjX (Sum.inr p2I1)))).sqrt hRad1)
    have hRat : ContDiffAt ℝ 1 (fun p ↦ p.1 (Sum.inr p2I0) / p.1 (Sum.inl p2I0)) q :=
      (hProjX (Sum.inr p2I0)).div (hProjX (Sum.inl p2I0)) (hx.1 p2I0).ne'
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)
    have hPi : ContDiffAt ℝ 1 (fun p ↦ e (prop2PosField p)) q := by
      rw [contDiffAt_pi]; intro i
      rcases i with j | j <;> fin_cases j
      · exact ((hF0.sub hF1).add (hProjD p2I0)).div contDiffAt_const p2R0_pos.ne'
      · exact (hF1.add (hProjD p2I1)).div contDiffAt_const p2R1_pos.ne'
      · exact (((contDiffAt_const.mul hF0).sub (hRat.mul hF1)).add
          (contDiffAt_const.mul (hProjD p2I0))).div contDiffAt_const p2R0_pos.ne'
      · exact ((hRat.mul hF1).add (contDiffAt_const.mul (hProjD p2I1))).div
          contDiffAt_const p2R1_pos.ne'
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
      e.symm.contDiff.contDiffAt.comp q hPi
  exact hPos.congr fun p hp ↦ totalDensityPressureField_eq_posField hp.1 p.2.1 p.2.2

private lemma exists_lipschitzOnWith_totalDensityPressureField :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun p : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) × EuclideanSpace ℝ (Fin 1) ×
          EuclideanSpace ℝ (Fin 2) ↦ totalDensityPressureField p.1 p.2.1 p.2.2)
      (prop2StateSet ×ˢ prop2CtrlSet ×ˢ prop2InputSet) := by
  let S := prop2StateSet ×ˢ prop2CtrlSet ×ˢ prop2InputSet
  let O := prop2PosSet ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 1))) ×ˢ
    (univ : Set (EuclideanSpace ℝ (Fin 2)))
  have hSub : S ⊆ O := fun p hp ↦ ⟨prop2StateSet_subset_posSet hp.1, trivial, trivial⟩
  have hOpen : IsOpen O := prop2PosSet_isOpen.prod (isOpen_univ.prod isOpen_univ)
  have hS_comp : IsCompact S :=
    prop2StateSet_isCompact.prod ((boxCube_isCompact 1 0 1).prod (boxCube_isCompact 2 10 20))
  have hS_conv : Convex ℝ S :=
    prop2StateSet_convex.prod ((ODE.convex_boxCube _ 0 1).prod (ODE.convex_boxCube _ 10 20))
  have hContFD : ContinuousOn
      (fderiv ℝ fun p : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) × EuclideanSpace ℝ (Fin 1) ×
          EuclideanSpace ℝ (Fin 2) ↦ totalDensityPressureField p.1 p.2.1 p.2.2) S :=
    (contDiffOn_totalDensityPressureField.continuousOn_fderiv_of_isOpen hOpen
      (le_refl 1)).mono hSub
  obtain ⟨C, hC⟩ := hS_comp.exists_bound_of_continuousOn hContFD
  refine ⟨C.toNNReal, hS_conv.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
    (fun p hp ↦ ?_) (fun p hp ↦ ?_)⟩
  · exact (contDiffOn_totalDensityPressureField.contDiffAt (x := p)
      (hOpen.mem_nhds (hSub hp))).differentiableAt one_ne_zero
  · exact NNReal.coe_le_coe.mp ((hC p hp).trans (Real.le_coe_toNNReal C))

private lemma differentiableAt_totalDensityPressureField_state
    {x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)} (hx : x ∈ prop2PosSet)
    (u : EuclideanSpace ℝ (Fin 1)) (d : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun y ↦ totalDensityPressureField y u d) x := by
  have hOpen : IsOpen (prop2PosSet ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 1))) ×ˢ
      (univ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    prop2PosSet_isOpen.prod (isOpen_univ.prod isOpen_univ)
  have hcd := (contDiffOn_totalDensityPressureField.contDiffAt (x := (x, u, d))
    (hOpen.mem_nhds ⟨hx, trivial, trivial⟩)).differentiableAt one_ne_zero
  have hmap : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ (y, u, d)) x :=
    differentiableAt_id.prodMk (differentiableAt_const (u, d))
  simpa only [Function.comp_def] using hcd.comp x hmap

/-- **Proposition 2 negative off-diagonal state Jacobian on `interior prop2StateSet`**
(`main.tex:471`): for every interior state `x ∈ interior prop2StateSet`, control `u`, and input `d`,
the off-diagonal entry `∂(ṗ₁)/∂(ρ₀)` of `ODE.stateJacobian totalDensityPressureField` is
strictly negative. -/
theorem prop2_stateJacobian_neg_on_interior
    {x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)} (hx : x ∈ interior prop2StateSet)
    (u : EuclideanSpace ℝ (Fin 1)) (d : EuclideanSpace ℝ (Fin 2)) :
    ODE.stateJacobian totalDensityPressureField x u d
      (Sum.inr ⟨1, by decide⟩) (Sum.inl ⟨0, by decide⟩) < 0 := by
  have hxPos : x ∈ prop2PosSet := prop2StateSet_subset_posSet (interior_subset hx)
  have hDiff := differentiableAt_totalDensityPressureField_state hxPos u d
  let ρ : Fin threeNodeInjNetwork.nonSlackCount → ℝ := fun m ↦ x (Sum.inl (p2Cast m))
  let p : Fin threeNodeInjNetwork.nonSlackCount → ℝ := fun m ↦ x (Sum.inr (p2Cast m))
  let γ : ℝ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    fun s ↦ x + (s - x (Sum.inl p2I0)) • EuclideanSpace.single (Sum.inl p2I0) (1 : ℝ)
  have hρ0 : ρ p2V0 = x (Sum.inl p2I0) := rfl
  have hγ0 : γ (ρ p2V0) = x := by rw [hρ0]; simp [γ]
  have hγD : HasDerivAt γ (EuclideanSpace.single (Sum.inl p2I0) (1 : ℝ)) (ρ p2V0) := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s - x (Sum.inl p2I0)) 1 (ρ p2V0) :=
      (hasDerivAt_id' (ρ p2V0)).sub_const _
    simpa only [one_smul] using
      (h1.smul_const (EuclideanSpace.single (Sum.inl p2I0) (1 : ℝ))).const_add x
  rw [← hγ0] at hDiff
  have hComp : HasDerivAt (fun s ↦ totalDensityPressureField (γ s) u d (Sum.inr p2I1))
      (ODE.stateJacobian totalDensityPressureField x u d (Sum.inr p2I1) (Sum.inl p2I0))
      (ρ p2V0) := by
    have h1 := ((EuclideanSpace.proj (Sum.inr p2I1)).hasFDerivAt.comp (γ (ρ p2V0))
      hDiff.hasFDerivAt).comp_hasDerivAt (ρ p2V0) hγD
    rw [hγ0] at h1
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
      ODE.stateJacobian_apply] using h1
  have hFunEq : (fun s ↦ totalDensityPressureField (γ s) u d (Sum.inr p2I1)) =
      fun s ↦ totalDensityPressureRhsP threeNodeInjNetwork threeNodeInjControls
        pSlack₀ aSq₀ bSq₀
        (netDemandVec threeNodeInjNetwork (fun i ↦ d (p2InjCast i))
          (fun w ↦ (p2WithdrawZero ▸ w).elim0))
        (Function.update ρ p2V0 s) p p2V1 := by
    funext s
    change (totalDensityPressureField (γ s) u d).ofLp (Sum.inr (p2Cast p2V1)) = _
    rw [totalDensityPressureField_apply_inr_ns]
    have hρUpd : (fun m ↦ γ s (Sum.inl (p2Cast m))) = Function.update ρ p2V0 s := by
      funext m; fin_cases m
      · simp [γ, ρ, p2V0, p2I0, p2Cast]
      · rw [Function.update_of_ne (by decide)]; simp [γ, ρ, p2I0, p2Cast]
    have hpEq : (fun m ↦ γ s (Sum.inr (p2Cast m))) = p := by
      funext m; simp [γ, p, p2I0, p2Cast]
    rw [hρUpd, hpEq]
  rw [hFunEq] at hComp
  obtain ⟨hD_neg, hNeg⟩ := hasDerivAt_totalDensityPressureRhsP_rho_in_unique
    threeNodeInjNetwork_noIncomingToSlack threeNodeInjNetwork_inEdges_nonempty p2WithdrawZero
    threeNodeInjControls pSlack₀ aSq₀ bSq₀ (fun i ↦ d (p2InjCast i)) ρ p
    (fun m ↦ hxPos.1 (p2Cast m)) (fun m ↦ hxPos.2.1 (p2Cast m))
    (prop2_posFlow_of_mem_posSet hxPos) (k' := p2E1) (i' := p2V0)
    (by rw [threeNodeInj_inEdges_1]; exact Finset.mem_singleton_self _)
    rfl
    (fun k hk _ ↦ by rw [threeNodeInj_inEdges_1, Finset.mem_singleton] at hk; exact hk)
    (fun k hk ↦ by rw [threeNodeInj_outEdges_1] at hk; exact (Finset.notMem_empty _ hk).elim)
  exact (hComp.unique hD_neg).symm ▸ hNeg

/-- **Proposition 2 non-monotonicity via Theorem 1** (`main.tex:460-473`): for every horizon
`T > 0`, the total density-pressure control system `totalDensityPressureField` on
`threeNodeInjNetwork` is not monotone on `prop2StateSet ×ˢ prop2CtrlSet ×ˢ prop2InputSet`. -/
theorem prop2_not_isMonotoneControl {T : ℝ} (hT : 0 < T) :
    ¬ ODE.IsMonotoneControl totalDensityPressureField
      prop2StateSet prop2CtrlSet prop2InputSet T := by
  intro hmono
  obtain ⟨K, hLip⟩ := exists_lipschitzOnWith_totalDensityPressureField
  have hAe := (monotoneControl_iff_ae_metzler_nonneg hT
    prop2StateSet_convex prop2StateSet_interior_nonempty
    (ODE.convex_boxCube _ 0 1) (boxCube_int_nonempty 1 (by norm_num))
    (ODE.convex_boxCube _ 10 20) (boxCube_int_nonempty 2 (by norm_num)) hLip).mp hmono
  let O := interior prop2StateSet ×ˢ interior prop2CtrlSet ×ˢ interior prop2InputSet
  have hO_open : IsOpen O := isOpen_interior.prod (isOpen_interior.prod isOpen_interior)
  have hO_ne : O.Nonempty :=
    prop2StateSet_interior_nonempty.prod
      ((boxCube_int_nonempty 1 (by norm_num)).prod (boxCube_int_nonempty 2 (by norm_num)))
  have hO_pos : 0 < volume O := hO_open.measure_pos volume hO_ne
  have hO_zero : volume O = 0 := by
    refine measure_mono_null (fun p hp ↦ ?_) (ae_iff.mp hAe)
    simp only [Set.mem_ofPred_eq, not_imp, not_and]
    refine ⟨⟨interior_subset hp.1, interior_subset hp.2.1, interior_subset hp.2.2⟩, fun hM _ ↦ ?_⟩
    have hnn : 0 ≤ ODE.stateJacobian totalDensityPressureField p.1 p.2.1 p.2.2
        (Sum.inr ⟨1, by decide⟩) (Sum.inl ⟨0, by decide⟩) := hM _ _ (by decide)
    linarith [prop2_stateJacobian_neg_on_interior hp.1 p.2.1 p.2.2]
  exact hO_pos.ne' hO_zero

end Prop2NonMonotonicity

/-! ### 3. Proposition 2 Crossing-Trajectory Witness (`main.tex:460-473`) -/

section Prop2CrossingWitness

private noncomputable def clampProp2Box (x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) :
    EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
  WithLp.toLp 2 fun i ↦
    (Set.projIcc (prop2BoxLo i) (prop2BoxHi i) (prop2BoxLo_lt_hi i).le (x i) : ℝ)

private lemma clampProp2Box_mem (x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) :
    clampProp2Box x ∈ prop2StateSet :=
  fun i ↦ (Set.projIcc (prop2BoxLo i) (prop2BoxHi i) (prop2BoxLo_lt_hi i).le (x i)).2

private lemma clampProp2Box_eq_self {x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)}
    (hx : x ∈ prop2StateSet) : clampProp2Box x = x := by
  ext i; exact congrArg Subtype.val (Set.projIcc_of_mem (prop2BoxLo_lt_hi i).le (hx i))

private lemma lipschitzWith_one_clampProp2Box : LipschitzWith 1 clampProp2Box := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : dist (Set.projIcc (prop2BoxLo i) (prop2BoxHi i) (prop2BoxLo_lt_hi i).le (x i))
      (Set.projIcc (prop2BoxLo i) (prop2BoxHi i) (prop2BoxLo_lt_hi i).le (y i)) ≤
      dist (x i) (y i) := by
    simpa only [NNReal.coe_one, one_mul] using
      (LipschitzWith.projIcc (prop2BoxLo_lt_hi i).le).dist_le_mul (x i) (y i)
  rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq] at h1
  simpa only [PiLp.sub_apply, clampProp2Box, sq_abs] using sq_le_sq.mpr h1

private lemma eventually_lt_of_hasDerivAt_neg {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (hd : d < 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < f 0 := by
  have hEv : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope f 0 t < 0 :=
    (hasDerivAt_iff_tendsto_slope.mp hf |>.mono_left
      (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)).eventually (isOpen_Iio.mem_nhds hd)
  filter_upwards [hEv, self_mem_nhdsWithin] with t ht hpos
  rw [slope_def_field, sub_zero, div_lt_iff₀ hpos] at ht
  linarith

private lemma eventually_gt_of_hasDerivAt_pos {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) (hd : 0 < d) : ∀ᶠ t in 𝓝[>] (0 : ℝ), f 0 < f t := by
  have hNeg := eventually_lt_of_hasDerivAt_neg hf.neg (neg_lt_zero.mpr hd)
  filter_upwards [hNeg] with t ht using by simpa only [Pi.neg_apply, neg_lt_neg_iff] using ht

/-- **Proposition 2 crossing-trajectory witness** (`main.tex:460-473`): on `threeNodeInjNetwork`,
there exist a horizon `T > 0`, identical constant controls `threeNodeInjControls`, slack/injection
mixtures `s`, `β`, positive injections `q`, and two heterogeneous partial-density / total
density-pressure solutions `(ρNode₁, ρ₁, p₁)` and `(ρNode₂, ρ₂, p₂)` with strictly positive partial
densities, positive `1/2`-refined flows on every edge, time-varying mass fraction, and ordered
initial states `(ρ₁ 0 ≤ ρ₂ 0) ∧ (p₁ 0 ≤ p₂ 0)` whose pressures cross at node `1`:
`p₂ T 1 < p₁ T 1`. -/
theorem prop2_crossing_trajectory_witness :
    ∃ (T : ℝ)
      (ctrl : ℝ → NetworkControls threeNodeInjNetwork.edgeCount)
      (s : ℝ → Fin 2 → Fin threeNodeInjNetwork.slackCount → ℝ)
      (β : ℝ → Fin 2 → Fin threeNodeInjNetwork.injCount → ℝ)
      (q : ℝ → Fin threeNodeInjNetwork.injCount → ℝ)
      (ρNode₁ ρNode₂ : ℝ → Fin 2 → Fin threeNodeInjNetwork.nonSlackCount → ℝ),
      let ε : ℝ := 1 / 2
      let pSlack : ℝ → Fin threeNodeInjNetwork.slackCount → ℝ :=
        fun t ↦ totalPressureVec threeNodeInjNetwork.waves (s t 0) (s t 1)
      let aSq : ℝ → Fin threeNodeInjNetwork.slackCount → ℝ :=
        fun t ↦ slackWaveSpeedSq threeNodeInjNetwork
          (vecMassFraction (s t) 0) (vecMassFraction (s t) 1)
      let bSq : ℝ → Fin threeNodeInjNetwork.injCount → ℝ :=
        fun t ↦ injWaveSpeedSq threeNodeInjNetwork (β t 0) (β t 1)
      let ρ₁ : ℝ → Fin threeNodeInjNetwork.nonSlackCount → ℝ :=
        fun t ↦ totalDensityVec (ρNode₁ t 0) (ρNode₁ t 1)
      let ρ₂ : ℝ → Fin threeNodeInjNetwork.nonSlackCount → ℝ :=
        fun t ↦ totalDensityVec (ρNode₂ t 0) (ρNode₂ t 1)
      let p₁ : ℝ → Fin threeNodeInjNetwork.nonSlackCount → ℝ :=
        fun t ↦ totalPressureVec threeNodeInjNetwork.waves (ρNode₁ t 0) (ρNode₁ t 1)
      let p₂ : ℝ → Fin threeNodeInjNetwork.nonSlackCount → ℝ :=
        fun t ↦ totalPressureVec threeNodeInjNetwork.waves (ρNode₂ t 0) (ρNode₂ t 1)
      0 < T ∧
      threeNodeInjNetwork.NoIncomingToSlack ∧
      (∀ j, (threeNodeInjNetwork.inEdges (threeNodeInjNetwork.nonSlackNode j)).Nonempty) ∧
      threeNodeInjNetwork.withdrawCount = 0 ∧
      ε ≤ 1 ∧
      IsPartialDensityODE threeNodeInjNetwork T ctrl s β
        (fun t ↦ netDemandVec threeNodeInjNetwork (q t) Fin.elim0) ρNode₁ ∧
      IsPartialDensityODE threeNodeInjNetwork T ctrl s β
        (fun t ↦ netDemandVec threeNodeInjNetwork (q t) Fin.elim0) ρNode₂ ∧
      IsTotalDensityPressureODE threeNodeInjNetwork T ctrl pSlack aSq bSq
        (fun t ↦ netDemandVec threeNodeInjNetwork (q t) Fin.elim0) ρ₁ p₁ ∧
      IsTotalDensityPressureODE threeNodeInjNetwork T ctrl pSlack aSq bSq
        (fun t ↦ netDemandVec threeNodeInjNetwork (q t) Fin.elim0) ρ₂ p₂ ∧
      (∀ t ∈ Icc 0 T, (∀ m i, 0 ≤ s t m i) ∧ (∀ m i, 0 ≤ β t m i) ∧
        (∀ m j, 0 < ρNode₁ t m j ∧ 0 < ρNode₂ t m j) ∧
        (∀ i, 0 < pSlack t i) ∧ (∀ j, 0 < ρ₁ t j ∧ 0 < ρ₂ t j) ∧
        (∀ j, 0 < p₁ t j ∧ 0 < p₂ t j) ∧ (∀ i, 0 < q t i)) ∧
      (∀ t ∈ Icc 0 T, ∀ k,
        edgeOverPressure threeNodeInjNetwork (ctrl t) (p₁ t) k <
          edgeUnderPressure threeNodeInjNetwork (ctrl t) (pSlack t) (p₁ t) k ∧
        edgeOverPressure threeNodeInjNetwork (ctrl t) (p₂ t) k <
          edgeUnderPressure threeNodeInjNetwork (ctrl t) (pSlack t) (p₂ t) k) ∧
      (∀ t ∈ Icc 0 T, ∀ k,
        IsEdgeRefined ε
          (edgeUnderPressure threeNodeInjNetwork (ctrl t) (pSlack t) (p₁ t) k)
          (edgeOverPressure threeNodeInjNetwork (ctrl t) (p₁ t) k) ∧
        IsEdgeRefined ε
          (edgeUnderPressure threeNodeInjNetwork (ctrl t) (pSlack t) (p₂ t) k)
          (edgeOverPressure threeNodeInjNetwork (ctrl t) (p₂ t) k)) ∧
      (∃ t ∈ Icc 0 T, ∃ m j,
        vecMassFraction (ρNode₁ t) m j ≠ vecMassFraction (ρNode₁ 0) m j) ∧
      (∀ j, ρ₁ 0 j ≤ ρ₂ 0 j) ∧ (∀ j, p₁ 0 j ≤ p₂ 0 j) ∧
      p₂ T ⟨1, by decide⟩ < p₁ T ⟨1, by decide⟩ := by
  obtain ⟨K, hLipTriple⟩ := exists_lipschitzOnWith_totalDensityPressureField
  let u₀ : EuclideanSpace ℝ (Fin 1) := 0
  let d₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 15)
  have hu₀ : u₀ ∈ prop2CtrlSet := fun i ↦ by simp [u₀]
  have hd₀ : d₀ ∈ prop2InputSet := fun i ↦ by simp [d₀]; norm_num
  let v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
    fun y ↦ totalDensityPressureField (clampProp2Box y) u₀ d₀
  have hv : LipschitzWith K v := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    have h1 := hLipTriple.dist_le_mul (clampProp2Box a, u₀, d₀) ⟨clampProp2Box_mem a, hu₀, hd₀⟩
      (clampProp2Box b, u₀, d₀) ⟨clampProp2Box_mem b, hu₀, hd₀⟩
    have h2 : dist (clampProp2Box a, u₀, d₀) (clampProp2Box b, u₀, d₀) =
        dist (clampProp2Box a) (clampProp2Box b) := by
      simp [Prod.dist_eq]
    rw [h2] at h1
    have h3 : dist (clampProp2Box a) (clampProp2Box b) ≤ dist a b := by
      simpa using lipschitzWith_one_clampProp2Box.dist_le_mul a b
    exact h1.trans (mul_le_mul_of_nonneg_left h3 K.coe_nonneg)
  let x₁₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := WithLp.toLp 2 fun
    | Sum.inl _ => (15 : ℝ)
    | Sum.inr j => if j.val = 0 then 6.25e6 else 5.25e6
  let x₂₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := WithLp.toLp 2 fun
    | Sum.inl j => if j.val = 0 then (18 : ℝ) else 15
    | Sum.inr j => if j.val = 0 then 6.25e6 else 5.25e6
  have hx₁₀_int : x₁₀ ∈ interior prop2StateSet := mem_interior_prop2StateSet_of_strict fun i ↦ by
    rcases i with j | j <;> fin_cases j <;> simp [x₁₀, prop2BoxLo, prop2BoxHi] <;> norm_num
  have hx₂₀_int : x₂₀ ∈ interior prop2StateSet := mem_interior_prop2StateSet_of_strict fun i ↦ by
    rcases i with j | j <;> fin_cases j <;> simp [x₂₀, prop2BoxLo, prop2BoxHi] <;> norm_num
  let x₁ := ODE.globalSolution v hv x₁₀
  let x₂ := ODE.globalSolution v hv x₂₀
  have hx₁_0 : x₁ 0 = x₁₀ := ODE.globalSolution_zero v hv x₁₀
  have hx₂_0 : x₂ 0 = x₂₀ := ODE.globalSolution_zero v hv x₂₀
  have hStay : ∃ δ > (0 : ℝ), ∀ τ ∈ Icc (0 : ℝ) δ,
      x₁ τ ∈ interior prop2StateSet ∧ x₂ τ ∈ interior prop2StateSet := by
    have h1 := ((ODE.continuous_globalSolution_apply v hv x₁₀).continuousAt.tendsto.eventually
      (isOpen_interior.mem_nhds (hx₁_0 ▸ hx₁₀_int)))
    have h2 := ((ODE.continuous_globalSolution_apply v hv x₂₀).continuousAt.tendsto.eventually
      (isOpen_interior.mem_nhds (hx₂_0 ▸ hx₂₀_int)))
    obtain ⟨δ, hδ, hBall⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
    refine ⟨δ / 2, half_pos hδ, fun τ hτ ↦ hBall ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]; linarith [hτ.2]
  obtain ⟨δ, hδ_pos, hδ_stay⟩ := hStay
  have hCoordD : ∀ (y₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) (t : ℝ) (i : Fin 2 ⊕ Fin 2),
      HasDerivAt (fun τ ↦ ODE.globalSolution v hv y₀ τ i)
        (v (ODE.globalSolution v hv y₀ t) i) t := fun y₀ t i ↦ by
    simpa only [Function.comp_def, PiLp.proj_apply] using
      (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t
        (ODE.hasDerivAt_globalSolution v hv y₀ t)
  have hx₁_r0 : x₁₀ (Sum.inl p2I0) = 15 := rfl
  have hx₁_r1 : x₁₀ (Sum.inl p2I1) = 15 := rfl
  have hx₁_p0 : x₁₀ (Sum.inr p2I0) = 6.25e6 := by simp [x₁₀]
  have hx₁_p1 : x₁₀ (Sum.inr p2I1) = 5.25e6 := by simp [x₁₀]
  have hx₂_r0 : x₂₀ (Sum.inl p2I0) = 18 := by simp [x₂₀]
  have hx₂_p0 : x₂₀ (Sum.inr p2I0) = 6.25e6 := by simp [x₂₀]
  have hv₁_p1 : v x₁₀ (Sum.inr p2I1) =
      ((6.25e6 / 15) * p2F1 x₁₀ + sMid * 15) / p2R1 := by
    change totalDensityPressureField (clampProp2Box x₁₀) u₀ d₀ (Sum.inr p2I1) = _
    rw [clampProp2Box_eq_self (interior_subset hx₁₀_int),
      totalDensityPressureField_eq_posField
        (prop2StateSet_subset_posSet (interior_subset hx₁₀_int))]
    simp only [prop2PosField, p2I1, Fin.val_one, Nat.one_ne_zero, ite_false]
    change ((x₁₀ (Sum.inr p2I0) / x₁₀ (Sum.inl p2I0)) * p2F1 x₁₀ + sMid * d₀ 1) / p2R1 = _
    rw [hx₁_p0, hx₁_r0]
  have hCrossEv : ∀ᶠ t in 𝓝[>] (0 : ℝ), x₂ t (Sum.inr p2I1) < x₁ t (Sum.inr p2I1) := by
    have hd_sub : HasDerivAt (fun τ ↦ x₂ τ (Sum.inr p2I1) - x₁ τ (Sum.inr p2I1))
        (v x₂₀ (Sum.inr p2I1) - v x₁₀ (Sum.inr p2I1)) 0 := by
      have h1 : HasDerivAt (fun τ ↦ x₁ τ (Sum.inr p2I1)) (v x₁₀ (Sum.inr p2I1)) 0 :=
        hx₁_0 ▸ hCoordD x₁₀ 0 (Sum.inr p2I1)
      have h2 : HasDerivAt (fun τ ↦ x₂ τ (Sum.inr p2I1)) (v x₂₀ (Sum.inr p2I1)) 0 :=
        hx₂_0 ▸ hCoordD x₂₀ 0 (Sum.inr p2I1)
      exact h2.sub h1
    have hv2_eq : v x₂₀ (Sum.inr p2I1) =
        ((6.25e6 / 18) * p2F1 x₁₀ + sMid * 15) / p2R1 := by
      change totalDensityPressureField (clampProp2Box x₂₀) u₀ d₀ (Sum.inr p2I1) = _
      rw [clampProp2Box_eq_self (interior_subset hx₂₀_int),
        totalDensityPressureField_eq_posField
          (prop2StateSet_subset_posSet (interior_subset hx₂₀_int))]
      have hF1_eq : p2F1 x₂₀ = p2F1 x₁₀ := by simp [p2F1, x₁₀, x₂₀]
      simp only [prop2PosField, p2I1, Fin.val_one, Nat.one_ne_zero, ite_false]
      change ((x₂₀ (Sum.inr p2I0) / x₂₀ (Sum.inl p2I0)) * p2F1 x₂₀ + sMid * d₀ 1) / p2R1 = _
      rw [hx₂_p0, hx₂_r0, hF1_eq]
    have hF1_pos : 0 < p2F1 x₁₀ := by
      dsimp only [p2F1]
      exact mul_pos p2C1_pos (Real.sqrt_pos.mpr (by rw [hx₁_r1, hx₁_p0, hx₁_p1]; norm_num))
    have hd_neg : v x₂₀ (Sum.inr p2I1) - v x₁₀ (Sum.inr p2I1) < 0 := by
      rw [hv₁_p1, hv2_eq, ← sub_div]
      refine div_neg_of_neg_of_pos ?_ p2R1_pos
      have hdiff : ((6.25e6 / 18) * p2F1 x₁₀ + sMid * 15) -
          ((6.25e6 / 15) * p2F1 x₁₀ + sMid * 15) =
          (6.25e6 / 18 - 6.25e6 / 15) * p2F1 x₁₀ := by ring
      rw [hdiff]; exact mul_neg_of_neg_of_pos (by norm_num) hF1_pos
    have hEv := eventually_lt_of_hasDerivAt_neg hd_sub hd_neg
    filter_upwards [hEv] with t ht
    have h0 : x₂ 0 (Sum.inr p2I1) - x₁ 0 (Sum.inr p2I1) = 0 := by
      rw [hx₁_0, hx₂_0]; simp [x₁₀, x₂₀]
    linarith
  have hEtaEv : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      x₁ 0 (Sum.inr p2I1) / x₁ 0 (Sum.inl p2I1) < x₁ t (Sum.inr p2I1) / x₁ t (Sum.inl p2I1) := by
    have hdρ : HasDerivAt (fun τ ↦ x₁ τ (Sum.inl p2I1)) (v x₁₀ (Sum.inl p2I1)) 0 :=
      hx₁_0 ▸ hCoordD x₁₀ 0 (Sum.inl p2I1)
    have hdp : HasDerivAt (fun τ ↦ x₁ τ (Sum.inr p2I1)) (v x₁₀ (Sum.inr p2I1)) 0 :=
      hx₁_0 ▸ hCoordD x₁₀ 0 (Sum.inr p2I1)
    have hρ0_eq : x₁ 0 (Sum.inl p2I1) = 15 := hx₁_0 ▸ hx₁_r1
    have hp0_eq : x₁ 0 (Sum.inr p2I1) = 5.25e6 := hx₁_0 ▸ hx₁_p1
    have hd_div : HasDerivAt (fun τ ↦ x₁ τ (Sum.inr p2I1) / x₁ τ (Sum.inl p2I1))
        ((v x₁₀ (Sum.inr p2I1) * 15 - 5.25e6 * v x₁₀ (Sum.inl p2I1)) / 15 ^ 2) 0 := by
      have hq := hdp.div hdρ (by rw [hρ0_eq]; norm_num)
      rwa [hρ0_eq, hp0_eq] at hq
    have hvρ : v x₁₀ (Sum.inl p2I1) = (p2F1 x₁₀ + 15) / p2R1 := by
      change totalDensityPressureField (clampProp2Box x₁₀) u₀ d₀ (Sum.inl p2I1) = _
      rw [clampProp2Box_eq_self (interior_subset hx₁₀_int),
        totalDensityPressureField_eq_posField
          (prop2StateSet_subset_posSet (interior_subset hx₁₀_int))]
      simp only [prop2PosField, p2I1, Fin.val_one, Nat.one_ne_zero, ite_false]
      change (p2F1 x₁₀ + d₀ 1) / p2R1 = _; rfl
    have hF1_pos : 0 < p2F1 x₁₀ := by
      dsimp only [p2F1]
      exact mul_pos p2C1_pos (Real.sqrt_pos.mpr (by rw [hx₁_r1, hx₁_p0, hx₁_p1]; norm_num))
    have hnum_pos : 0 < v x₁₀ (Sum.inr p2I1) * 15 - 5.25e6 * v x₁₀ (Sum.inl p2I1) := by
      rw [hvρ, hv₁_p1, sMid_val]
      have hEq : (((6.25e6 / 15) * p2F1 x₁₀ + 628210.18 * 15) / p2R1) * 15 -
          5.25e6 * ((p2F1 x₁₀ + 15) / p2R1) =
          (1e6 * p2F1 x₁₀ + 62597290.5) / p2R1 := by ring
      rw [hEq]; exact div_pos (by linarith) p2R1_pos
    exact eventually_gt_of_hasDerivAt_pos hd_div (div_pos hnum_pos (by norm_num))
  have hT_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ δ ∧
      x₂ t (Sum.inr p2I1) < x₁ t (Sum.inr p2I1) ∧
      x₁ 0 (Sum.inr p2I1) / x₁ 0 (Sum.inl p2I1) < x₁ t (Sum.inr p2I1) / x₁ t (Sum.inl p2I1) := by
    have hLe : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ δ :=
      nhdsWithin_le_nhds (tendsto_id.eventually (Iic_mem_nhds hδ_pos))
    filter_upwards [self_mem_nhdsWithin, hLe, hCrossEv, hEtaEv] with t h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨T, hT_pos, hT_le, hCross, hEta⟩ := hT_ev.exists
  have hInBox : ∀ t ∈ Icc 0 T, x₁ t ∈ prop2StateSet ∧ x₂ t ∈ prop2StateSet := fun t ht ↦
    ⟨interior_subset (hδ_stay t ⟨ht.1, ht.2.trans hT_le⟩).1,
      interior_subset (hδ_stay t ⟨ht.1, ht.2.trans hT_le⟩).2⟩
  let s : ℝ → Fin 2 → Fin threeNodeInjNetwork.slackCount → ℝ :=
    fun _ _ _ ↦ (1 / 2) * (7e6 / sMid)
  let β : ℝ → Fin 2 → Fin threeNodeInjNetwork.injCount → ℝ := fun _ _ _ ↦ 1 / 2
  let q : ℝ → Fin threeNodeInjNetwork.injCount → ℝ := fun _ _ ↦ 15
  let ρNode₁ : ℝ → Fin 2 → Fin threeNodeInjNetwork.nonSlackCount → ℝ :=
    fun t m j ↦ partialDensityOfTotal threeNodeInjNetwork.waves (x₁ t (Sum.inl (j.cast rfl)))
      (x₁ t (Sum.inr (j.cast rfl))) m
  let ρNode₂ : ℝ → Fin 2 → Fin threeNodeInjNetwork.nonSlackCount → ℝ :=
    fun t m j ↦ partialDensityOfTotal threeNodeInjNetwork.waves (x₂ t (Sum.inl (j.cast rfl)))
      (x₂ t (Sum.inr (j.cast rfl))) m
  have hσ_ne : threeNodeInjNetwork.waves.sigma1 ≠ threeNodeInjNetwork.waves.sigma2 := by
    rw [show threeNodeInjNetwork.waves.sigma1 = 377 from hydrogenMethaneWaveSpeeds_sigma1,
      show threeNodeInjNetwork.waves.sigma2 = 2.8 * 377 from hydrogenMethaneWaveSpeeds_sigma2]
    norm_num
  have hsMid_pos : 0 < sMid := by rw [sMid_val]; norm_num
  have hpS_eq : ∀ t, totalPressureVec threeNodeInjNetwork.waves (s t 0) (s t 1) = pSlack₀ := by
    intro t; ext i; rw [totalPressureVec_apply, daltonPressure_def]
    change hydrogenMethaneWaveSpeeds.sigma1 ^ 2 * ((1 / 2) * (7e6 / sMid)) +
      hydrogenMethaneWaveSpeeds.sigma2 ^ 2 * ((1 / 2) * (7e6 / sMid)) = 7e6
    rw [show hydrogenMethaneWaveSpeeds.sigma1 ^ 2 * ((1 / 2) * (7e6 / sMid)) +
        hydrogenMethaneWaveSpeeds.sigma2 ^ 2 * ((1 / 2) * (7e6 / sMid)) =
        sMid * (7e6 / sMid) by rw [sMid]; ring]
    exact mul_div_cancel₀ _ hsMid_pos.ne'
  have haSq_eq : ∀ t, slackWaveSpeedSq threeNodeInjNetwork (vecMassFraction (s t) 0)
      (vecMassFraction (s t) 1) = aSq₀ := by
    intro t; ext i
    have hsum : s t 0 i + s t 1 i = 7e6 / sMid := by dsimp only [s]; ring
    have hα0 : vecMassFraction (s t) 0 i = 1 / 2 := by
      rw [vecMassFraction_apply, massFraction_zero, hsum]; dsimp only [s]
      field_simp [hsMid_pos.ne']
    have hα1 : vecMassFraction (s t) 1 i = 1 / 2 := by
      rw [vecMassFraction_apply, massFraction_one, hsum]; dsimp only [s]
      field_simp [hsMid_pos.ne']
    rw [slackWaveSpeedSq_apply, hα0, hα1, mixtureWaveSpeedSq_def]
    change hydrogenMethaneWaveSpeeds.sigma1 ^ 2 * (1 / 2) +
      hydrogenMethaneWaveSpeeds.sigma2 ^ 2 * (1 / 2) = sMid
    rw [sMid]; ring
  have hbSq_eq : ∀ t, injWaveSpeedSq threeNodeInjNetwork (β t 0) (β t 1) = bSq₀ := by
    intro t; ext i; rw [injWaveSpeedSq_apply, mixtureWaveSpeedSq_def]
    change hydrogenMethaneWaveSpeeds.sigma1 ^ 2 * (1 / 2) +
      hydrogenMethaneWaveSpeeds.sigma2 ^ 2 * (1 / 2) = sMid
    rw [sMid]; ring
  have hTot₁ : ∀ t j,
      totalDensityVec (ρNode₁ t 0) (ρNode₁ t 1) j = x₁ t (Sum.inl (j.cast rfl)) := fun t j ↦
    (partialDensities_of_totalDensityPressure threeNodeInjNetwork.waves hσ_ne 0 0 _ _).2.1
  have hTot₂ : ∀ t j,
      totalDensityVec (ρNode₂ t 0) (ρNode₂ t 1) j = x₂ t (Sum.inl (j.cast rfl)) := fun t j ↦
    (partialDensities_of_totalDensityPressure threeNodeInjNetwork.waves hσ_ne 0 0 _ _).2.1
  have hPrs₁ : ∀ t j, totalPressureVec threeNodeInjNetwork.waves (ρNode₁ t 0) (ρNode₁ t 1) j =
      x₁ t (Sum.inr (j.cast rfl)) := fun t j ↦
    (partialDensities_of_totalDensityPressure threeNodeInjNetwork.waves hσ_ne 0 0 _ _).2.2
  have hPrs₂ : ∀ t j, totalPressureVec threeNodeInjNetwork.waves (ρNode₂ t 0) (ρNode₂ t 1) j =
      x₂ t (Sum.inr (j.cast rfl)) := fun t j ↦
    (partialDensities_of_totalDensityPressure threeNodeInjNetwork.waves hσ_ne 0 0 _ _).2.2
  have hTDP₁ : IsTotalDensityPressureODE threeNodeInjNetwork T (fun _ ↦ threeNodeInjControls)
      (fun _ ↦ pSlack₀) (fun _ ↦ aSq₀) (fun _ ↦ bSq₀)
      (fun t ↦ netDemandVec threeNodeInjNetwork (q t) Fin.elim0)
      (fun t j ↦ x₁ t (Sum.inl (j.cast rfl))) (fun t j ↦ x₁ t (Sum.inr (j.cast rfl))) := by
    refine isTotalDensityPressureODE_of_hasDerivAt threeNodeInjNetwork_inEdges_nonempty hT_pos
      (fun t ht j ↦ (prop2StateSet_subset_posSet (hInBox t ht).1).1 (j.cast rfl))
      (fun t ht j ↦ ?_) (fun t ht j ↦ ?_)
    · have h := hCoordD x₁₀ t (Sum.inl (j.cast rfl))
      change HasDerivAt (fun τ ↦ (x₁ τ).ofLp (Sum.inl (p2Cast j)))
        ((totalDensityPressureField (clampProp2Box (x₁ t)) u₀ d₀).ofLp (Sum.inl (p2Cast j))) t at h
      rwa [clampProp2Box_eq_self (hInBox t ht).1,
        totalDensityPressureField_apply_inl_ns] at h
    · have h := hCoordD x₁₀ t (Sum.inr (j.cast rfl))
      change HasDerivAt (fun τ ↦ (x₁ τ).ofLp (Sum.inr (p2Cast j)))
        ((totalDensityPressureField (clampProp2Box (x₁ t)) u₀ d₀).ofLp (Sum.inr (p2Cast j))) t at h
      rwa [clampProp2Box_eq_self (hInBox t ht).1,
        totalDensityPressureField_apply_inr_ns] at h
  have hTDP₂ : IsTotalDensityPressureODE threeNodeInjNetwork T (fun _ ↦ threeNodeInjControls)
      (fun _ ↦ pSlack₀) (fun _ ↦ aSq₀) (fun _ ↦ bSq₀)
      (fun t ↦ netDemandVec threeNodeInjNetwork (q t) Fin.elim0)
      (fun t j ↦ x₂ t (Sum.inl (j.cast rfl))) (fun t j ↦ x₂ t (Sum.inr (j.cast rfl))) := by
    refine isTotalDensityPressureODE_of_hasDerivAt threeNodeInjNetwork_inEdges_nonempty hT_pos
      (fun t ht j ↦ (prop2StateSet_subset_posSet (hInBox t ht).2).1 (j.cast rfl))
      (fun t ht j ↦ ?_) (fun t ht j ↦ ?_)
    · have h := hCoordD x₂₀ t (Sum.inl (j.cast rfl))
      change HasDerivAt (fun τ ↦ (x₂ τ).ofLp (Sum.inl (p2Cast j)))
        ((totalDensityPressureField (clampProp2Box (x₂ t)) u₀ d₀).ofLp (Sum.inl (p2Cast j))) t at h
      rwa [clampProp2Box_eq_self (hInBox t ht).2,
        totalDensityPressureField_apply_inl_ns] at h
    · have h := hCoordD x₂₀ t (Sum.inr (j.cast rfl))
      change HasDerivAt (fun τ ↦ (x₂ τ).ofLp (Sum.inr (p2Cast j)))
        ((totalDensityPressureField (clampProp2Box (x₂ t)) u₀ d₀).ofLp (Sum.inr (p2Cast j))) t at h
      rwa [clampProp2Box_eq_self (hInBox t ht).2,
        totalDensityPressureField_apply_inr_ns] at h
  have hpS_fn : (fun t ↦ totalPressureVec threeNodeInjNetwork.waves (s t 0) (s t 1)) =
      fun _ ↦ pSlack₀ := funext hpS_eq
  have haSq_fn : (fun t ↦ slackWaveSpeedSq threeNodeInjNetwork (vecMassFraction (s t) 0)
      (vecMassFraction (s t) 1)) = fun _ ↦ aSq₀ := funext haSq_eq
  have hbSq_fn : (fun t ↦ injWaveSpeedSq threeNodeInjNetwork (β t 0) (β t 1)) =
      fun _ ↦ bSq₀ := funext hbSq_eq
  have hPD₁ : IsPartialDensityODE threeNodeInjNetwork T (fun _ ↦ threeNodeInjControls) s β
      (fun t ↦ netDemandVec threeNodeInjNetwork (q t) Fin.elim0) ρNode₁ :=
    isPartialDensityODE_of_isTotalDensityPressureODE hσ_ne
      (fun _ _ _ ↦ by dsimp only [s]; rw [show (1 / 2 : ℝ) * (7e6 / sMid) +
        (1 / 2) * (7e6 / sMid) = 7e6 / sMid by ring]; exact div_pos (by norm_num) hsMid_pos)
      (fun _ _ _ ↦ by dsimp only [β]; norm_num) (by rwa [hpS_fn, haSq_fn, hbSq_fn])
  have hPD₂ : IsPartialDensityODE threeNodeInjNetwork T (fun _ ↦ threeNodeInjControls) s β
      (fun t ↦ netDemandVec threeNodeInjNetwork (q t) Fin.elim0) ρNode₂ :=
    isPartialDensityODE_of_isTotalDensityPressureODE hσ_ne
      (fun _ _ _ ↦ by dsimp only [s]; rw [show (1 / 2 : ℝ) * (7e6 / sMid) +
        (1 / 2) * (7e6 / sMid) = 7e6 / sMid by ring]; exact div_pos (by norm_num) hsMid_pos)
      (fun _ _ _ ↦ by dsimp only [β]; norm_num) (by rwa [hpS_fn, haSq_fn, hbSq_fn])
  refine ⟨T, fun _ ↦ threeNodeInjControls, s, β, q, ρNode₁, ρNode₂, ?_⟩
  dsimp only
  have hTot₁_fn : (fun t ↦ totalDensityVec (ρNode₁ t 0) (ρNode₁ t 1)) =
      fun t j ↦ x₁ t (Sum.inl (j.cast rfl)) := funext fun t ↦ funext (hTot₁ t)
  have hTot₂_fn : (fun t ↦ totalDensityVec (ρNode₂ t 0) (ρNode₂ t 1)) =
      fun t j ↦ x₂ t (Sum.inl (j.cast rfl)) := funext fun t ↦ funext (hTot₂ t)
  have hPrs₁_fn : (fun t ↦ totalPressureVec threeNodeInjNetwork.waves (ρNode₁ t 0) (ρNode₁ t 1)) =
      fun t j ↦ x₁ t (Sum.inr (j.cast rfl)) := funext fun t ↦ funext (hPrs₁ t)
  have hPrs₂_fn : (fun t ↦ totalPressureVec threeNodeInjNetwork.waves (ρNode₂ t 0) (ρNode₂ t 1)) =
      fun t j ↦ x₂ t (Sum.inr (j.cast rfl)) := funext fun t ↦ funext (hPrs₂ t)
  refine ⟨hT_pos, threeNodeInjNetwork_noIncomingToSlack, threeNodeInjNetwork_inEdges_nonempty,
    rfl, by norm_num, hPD₁, hPD₂,
    by rwa [hpS_fn, haSq_fn, hbSq_fn, hTot₁_fn, hPrs₁_fn],
    by rwa [hpS_fn, haSq_fn, hbSq_fn, hTot₂_fn, hPrs₂_fn], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨fun _ _ ↦ mul_nonneg (by norm_num) (div_nonneg (by norm_num) hsMid_pos.le),
      fun _ _ ↦ by dsimp only [β]; norm_num,
      fun m j ↦ ⟨prop2_partialDensity_pos (hInBox t ht).1 m (j.cast rfl),
        prop2_partialDensity_pos (hInBox t ht).2 m (j.cast rfl)⟩,
      fun i ↦ by rw [hpS_eq t]; change (0 : ℝ) < 7e6; norm_num,
      fun j ↦ by
        rw [hTot₁ t j, hTot₂ t j]
        exact ⟨(prop2StateSet_subset_posSet (hInBox t ht).1).1 (j.cast rfl),
          (prop2StateSet_subset_posSet (hInBox t ht).2).1 (j.cast rfl)⟩,
      fun j ↦ by
        rw [hPrs₁ t j, hPrs₂ t j]
        exact ⟨(prop2StateSet_subset_posSet (hInBox t ht).1).2.1 (j.cast rfl),
          (prop2StateSet_subset_posSet (hInBox t ht).2).2.1 (j.cast rfl)⟩,
      fun _ ↦ by dsimp only [q]; norm_num⟩
  · intro t ht k
    rw [hpS_eq t, show totalPressureVec threeNodeInjNetwork.waves (ρNode₁ t 0) (ρNode₁ t 1) =
        fun m ↦ x₁ t (Sum.inr (m.cast rfl)) from funext (hPrs₁ t),
      show totalPressureVec threeNodeInjNetwork.waves (ρNode₂ t 0) (ρNode₂ t 1) =
        fun m ↦ x₂ t (Sum.inr (m.cast rfl)) from funext (hPrs₂ t)]
    exact ⟨prop2_posFlow_of_mem_posSet (prop2StateSet_subset_posSet (hInBox t ht).1) k,
      prop2_posFlow_of_mem_posSet (prop2StateSet_subset_posSet (hInBox t ht).2) k⟩
  · intro t ht k
    rw [hpS_eq t, show totalPressureVec threeNodeInjNetwork.waves (ρNode₁ t 0) (ρNode₁ t 1) =
        fun m ↦ x₁ t (Sum.inr (m.cast rfl)) from funext (hPrs₁ t),
      show totalPressureVec threeNodeInjNetwork.waves (ρNode₂ t 0) (ρNode₂ t 1) =
        fun m ↦ x₂ t (Sum.inr (m.cast rfl)) from funext (hPrs₂ t)]
    exact ⟨prop2_edgeRefined_of_mem_stateSet (hInBox t ht).1 k,
      prop2_edgeRefined_of_mem_stateSet (hInBox t ht).2 k⟩
  · refine ⟨T, ⟨hT_pos.le, le_rfl⟩, 1, p2V1, fun hEq ↦ ?_⟩
    rw [vecMassFraction_apply, vecMassFraction_apply, massFraction_one, massFraction_one] at hEq
    have hsumT : ρNode₁ T 0 p2V1 + ρNode₁ T 1 p2V1 = x₁ T (Sum.inl p2I1) := hTot₁ T p2V1
    have hsum0 : ρNode₁ 0 0 p2V1 + ρNode₁ 0 1 p2V1 = x₁ 0 (Sum.inl p2I1) := hTot₁ 0 p2V1
    rw [hsumT, hsum0] at hEq
    dsimp only [ρNode₁, p2V1, p2I1] at hEq hEta ⊢
    simp only [partialDensityOfTotal_one,
      show threeNodeInjNetwork.waves.sigma1 = 377 from hydrogenMethaneWaveSpeeds_sigma1,
      show threeNodeInjNetwork.waves.sigma2 = 2.8 * 377 from
        hydrogenMethaneWaveSpeeds_sigma2] at hEq
    have hEq0 : ((x₁ T (Sum.inr 1) - 377 ^ 2 * x₁ T (Sum.inl 1)) /
        ((2.8 * 377) ^ 2 - 377 ^ 2)) / x₁ T (Sum.inl 1) =
        ((x₁ 0 (Sum.inr 1) - 377 ^ 2 * x₁ 0 (Sum.inl 1)) /
        ((2.8 * 377) ^ 2 - 377 ^ 2)) / x₁ 0 (Sum.inl 1) := hEq
    have hρT : 0 < x₁ T (Sum.inl 1) :=
      (prop2StateSet_subset_posSet (hInBox T ⟨hT_pos.le, le_rfl⟩).1).1 1
    have hρ0 : 0 < x₁ 0 (Sum.inl 1) :=
      (prop2StateSet_subset_posSet (hInBox 0 ⟨le_rfl, hT_pos.le⟩).1).1 1
    have hEq' : x₁ T (Sum.inr 1) / x₁ T (Sum.inl 1) =
        x₁ 0 (Sum.inr 1) / x₁ 0 (Sum.inl 1) := by
      have h1 : (x₁ T (Sum.inr 1) - 377 ^ 2 * x₁ T (Sum.inl 1)) /
          x₁ T (Sum.inl 1) =
          (x₁ 0 (Sum.inr 1) - 377 ^ 2 * x₁ 0 (Sum.inl 1)) /
          x₁ 0 (Sum.inl 1) := by
        rw [div_div, div_div] at hEq0
        have hΔ : (2.8 * 377 : ℝ) ^ 2 - 377 ^ 2 ≠ 0 := by norm_num
        field_simp [hΔ, hρT.ne', hρ0.ne'] at hEq0 ⊢
        linarith
      rw [sub_div, sub_div, mul_div_cancel_right₀ _ hρT.ne',
        mul_div_cancel_right₀ _ hρ0.ne'] at h1
      linarith
    linarith
  · intro j; rw [hTot₁ 0 j, hTot₂ 0 j, hx₁_0, hx₂_0]
    fin_cases j <;> simp only [x₁₀, x₂₀] <;> split_ifs <;> norm_num
  · intro j; rw [hPrs₁ 0 j, hPrs₂ 0 j, hx₁_0, hx₂_0]
  · change totalPressureVec threeNodeInjNetwork.waves (ρNode₂ T 0) (ρNode₂ T 1) p2V1 <
      totalPressureVec threeNodeInjNetwork.waves (ρNode₁ T 0) (ρNode₁ T 1) p2V1
    rw [hPrs₂ T p2V1, hPrs₁ T p2V1]; exact hCross

end Prop2CrossingWitness

end Papers.arxiv_2303_17692
