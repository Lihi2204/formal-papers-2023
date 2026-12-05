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

public import Papers.arxiv_2303_17692.HomogeneousComparison

/-!
# Section 5.1 Homogeneous Monotonicity Non-Vacuity Witness

Concrete three-node all-injection pipeline network (`threeNodeInjNetwork`) and Section 5.1
joint non-vacuity witness (`arXiv:2303.17692`, ):

- `prop1_threeNode_inj_witness`: joint non-vacuity witness on `threeNodeInjNetwork` satisfying
  every hypothesis of `prop1_monotone_pressure_and_density` and `cor1_monotone_partial_densities`
  under the repaired injection ordering `q₁ ≤ q₂`.

The reverse-injection erratum counterexample (`prop1_reverse_inj_counterexample`) is housed in
`MonotonicityWitness.lean`.

## Main declarations

- `threeNodeInjNetwork`, `threeNodeInjControls`, `threeNodeInjNetwork_noIncomingToSlack`,
  `threeNodeInjNetwork_inEdges_nonempty`, `threeNodeInj_inEdges_0`, `threeNodeInj_outEdges_0`,
  `threeNodeInj_inEdges_1`, `threeNodeInj_outEdges_1`.
- `prop1_threeNode_inj_witness`.

## Source correspondence

- `main.tex` (,
  lines 427–454).

## Formalization Notes

- `main.tex` lines 428 and 461 state $\bm{q}_1 \ge \bm{q}_2$ instead of $\bm{q}_1 \le \bm{q}_2$;
  `prop1_reverse_inj_counterexample` in `MonotonicityWitness.lean` proves this fails Proposition 1
  and Corollary 1.
-/

@[expose] public section

open Set PaperLib PaperLib.PipeFlow
open scoped Topology BigOperators Matrix

namespace Papers.arxiv_2303_17692

section HomogeneousWitnesses

/-! ### 1. Three-Node All-Injection Concrete Network -/

/-- Three-node, two-edge all-injection network (`slack 0 ↦ injection 1 ↦ injection 2`). -/
def threeNodeInjNetwork : GasNetwork where
  edgeCount := 2
  nodeCount := 3
  src := fun k ↦ if k = 0 then 0 else 1
  tgt := fun k ↦ if k = 0 then 1 else 2
  noSelfLoop := by intro k; fin_cases k <;> decide
  slackCount := 1
  injCount := 2
  withdrawCount := 0
  nodeCount_eq := rfl
  pipe := fun k ↦ if k = 0 then trunkGasPipe else branchGasPipe
  waves := hydrogenMethaneWaveSpeeds

/-- Identity controls ($\underline{\mu}_k = 1$, $\overline{\mu}_k = 1$) on
`threeNodeInjNetwork`. -/
def threeNodeInjControls : NetworkControls threeNodeInjNetwork.edgeCount where
  muUnder := fun _ ↦ 1
  muOver := fun _ ↦ 1
  one_le_muUnder := fun _ ↦ le_rfl
  one_le_muOver := fun _ ↦ le_rfl

/-- Lower compressor ratio on `threeNodeInjControls` is identically `1`. -/
@[simp] theorem threeNodeInjControls_muUnder (k : Fin threeNodeInjNetwork.edgeCount) :
    threeNodeInjControls.muUnder k = 1 := rfl

/-- Upper regulator ratio on `threeNodeInjControls` is identically `1`. -/
@[simp] theorem threeNodeInjControls_muOver (k : Fin threeNodeInjNetwork.edgeCount) :
    threeNodeInjControls.muOver k = 1 := rfl

/-- `threeNodeInjNetwork` has no edges entering its slack node. -/
theorem threeNodeInjNetwork_noIncomingToSlack : threeNodeInjNetwork.NoIncomingToSlack := by
  intro i; ext k; fin_cases i; fin_cases k <;>
    simp only [GasNetwork.mem_inEdges, Finset.notMem_empty, iff_false] <;>
    intro h <;> have hv := congrArg Fin.val h <;>
    rw [GasNetwork.slackNode_val] at hv <;> revert hv <;> decide

/-- Every non-slack node of `threeNodeInjNetwork` has an incoming edge. -/
theorem threeNodeInjNetwork_inEdges_nonempty (j : Fin threeNodeInjNetwork.nonSlackCount) :
    (threeNodeInjNetwork.inEdges (threeNodeInjNetwork.nonSlackNode j)).Nonempty := by
  fin_cases j
  · refine ⟨⟨0, by decide⟩, ?_⟩; rw [GasNetwork.mem_inEdges]; rfl
  · refine ⟨⟨1, by decide⟩, ?_⟩; rw [GasNetwork.mem_inEdges]; rfl

/-- Incoming edge set of non-slack node `0` in `threeNodeInjNetwork`. -/
theorem threeNodeInj_inEdges_0 :
    threeNodeInjNetwork.inEdges (threeNodeInjNetwork.nonSlackNode ⟨0, by decide⟩) =
      {⟨0, by decide⟩} := by
  ext k; fin_cases k <;> simp only [GasNetwork.mem_inEdges, Finset.mem_singleton, Fin.ext_iff] <;>
    decide

/-- Outgoing edge set of non-slack node `0` in `threeNodeInjNetwork`. -/
theorem threeNodeInj_outEdges_0 :
    threeNodeInjNetwork.outEdges (threeNodeInjNetwork.nonSlackNode ⟨0, by decide⟩) =
      {⟨1, by decide⟩} := by
  ext k; fin_cases k <;> simp only [GasNetwork.mem_outEdges, Finset.mem_singleton, Fin.ext_iff] <;>
    decide

/-- Incoming edge set of non-slack node `1` in `threeNodeInjNetwork`. -/
theorem threeNodeInj_inEdges_1 :
    threeNodeInjNetwork.inEdges (threeNodeInjNetwork.nonSlackNode ⟨1, by decide⟩) =
      {⟨1, by decide⟩} := by
  ext k; fin_cases k <;> simp only [GasNetwork.mem_inEdges, Finset.mem_singleton, Fin.ext_iff] <;>
    decide

/-- Outgoing edge set of non-slack node `1` in `threeNodeInjNetwork`. -/
theorem threeNodeInj_outEdges_1 :
    threeNodeInjNetwork.outEdges (threeNodeInjNetwork.nonSlackNode ⟨1, by decide⟩) = ∅ := by
  ext k; fin_cases k <;>
    simp only [GasNetwork.mem_outEdges, Finset.notMem_empty, iff_false] <;>
    intro h <;> have hv := congrArg Fin.val h <;> rw [GasNetwork.nonSlackNode_val] at hv <;>
    revert hv <;> decide

/-! ### 2. Joint Non-Vacuity Witness for Proposition 1 / Corollary 1 -/

private noncomputable def threeNodeMixEtaVal : ℝ := 1 / 50

private noncomputable def threeNodeMixS : ℝ :=
  mixtureWaveSpeedSq hydrogenMethaneWaveSpeeds.sigma1
    hydrogenMethaneWaveSpeeds.sigma2 (1 - threeNodeMixEtaVal) threeNodeMixEtaVal

private lemma threeNodeMixS_pos : 0 < threeNodeMixS :=
  mixtureWaveSpeedSq_pos hydrogenMethaneWaveSpeeds.sigma1_pos
    hydrogenMethaneWaveSpeeds.sigma2_pos
    (by norm_num [threeNodeMixEtaVal]) (by norm_num [threeNodeMixEtaVal])

private noncomputable def threeNodeMixEta :
    Fin 2 → Fin threeNodeInjNetwork.nonSlackCount → ℝ :=
  fun m _ ↦ if m = 0 then 1 - threeNodeMixEtaVal else threeNodeMixEtaVal

private noncomputable def threeNodeMixSlack :
    ℝ → Fin 2 → Fin threeNodeInjNetwork.slackCount → ℝ :=
  fun _ m _ ↦ (if m = 0 then 1 - threeNodeMixEtaVal else threeNodeMixEtaVal) *
    (10 / threeNodeMixS)

private noncomputable def threeNodeMixBeta : ℝ → Fin 2 → Fin threeNodeInjNetwork.injCount → ℝ :=
  fun _ m _ ↦ if m = 0 then 1 - threeNodeMixEtaVal else threeNodeMixEtaVal

private noncomputable def threeNodeR0 : ℝ :=
  massMatrix threeNodeInjNetwork threeNodeInjControls ⟨0, by decide⟩ ⟨0, by decide⟩

private noncomputable def threeNodeR1 : ℝ :=
  massMatrix threeNodeInjNetwork threeNodeInjControls ⟨1, by decide⟩ ⟨1, by decide⟩

private noncomputable def threeNodeMixQ
    (pV dpV : ℝ → Fin threeNodeInjNetwork.nonSlackCount → ℝ) :
    ℝ → Fin threeNodeInjNetwork.injCount → ℝ := fun t i ↦
  let v0 : Fin threeNodeInjNetwork.nonSlackCount := ⟨0, by decide⟩
  let v1 : Fin threeNodeInjNetwork.nonSlackCount := ⟨1, by decide⟩
  if i.val = 0 then
    (threeNodeR0 * dpV t v0 - Real.sqrt threeNodeMixS * trunkGasPipe.crossSectionArea *
      trunkGasPipe.hydraulicFactor * Real.sqrt (pV t v0 * (10 - pV t v0)) +
      Real.sqrt threeNodeMixS * branchGasPipe.crossSectionArea *
        branchGasPipe.hydraulicFactor * Real.sqrt (pV t v1 * (pV t v0 - pV t v1))) /
      threeNodeMixS
  else
    (threeNodeR1 * dpV t v1 - Real.sqrt threeNodeMixS * branchGasPipe.crossSectionArea *
      branchGasPipe.hydraulicFactor * Real.sqrt (pV t v1 * (pV t v0 - pV t v1))) /
      threeNodeMixS

private noncomputable def threeNodeMixRho
    (pV : ℝ → Fin threeNodeInjNetwork.nonSlackCount → ℝ) :
    ℝ → Fin 2 → Fin threeNodeInjNetwork.nonSlackCount → ℝ :=
  fun t m j ↦ threeNodeMixEta m j * (pV t j / threeNodeMixS)

private noncomputable def threeNodeP1 : ℝ → Fin threeNodeInjNetwork.nonSlackCount → ℝ :=
  fun t j ↦ if j.val = 0 then 8 + t / 2 else 7 + t / 2

private def threeNodeP2 : ℝ → Fin threeNodeInjNetwork.nonSlackCount → ℝ :=
  fun t j ↦ if j.val = 0 then 8 + t else 7 + t

private lemma threeNodeMix_totalPressure_slack (t : ℝ) (i : Fin threeNodeInjNetwork.slackCount) :
    totalPressureVec threeNodeInjNetwork.waves (threeNodeMixSlack t 0)
      (threeNodeMixSlack t 1) i = 10 := by
  fin_cases i; rw [totalPressureVec_apply, daltonPressure_def]
  change hydrogenMethaneWaveSpeeds.sigma1 ^ 2 *
      ((1 - threeNodeMixEtaVal) * (10 / threeNodeMixS)) +
    hydrogenMethaneWaveSpeeds.sigma2 ^ 2 *
      (threeNodeMixEtaVal * (10 / threeNodeMixS)) = 10
  calc hydrogenMethaneWaveSpeeds.sigma1 ^ 2 *
        ((1 - threeNodeMixEtaVal) * (10 / threeNodeMixS)) +
      hydrogenMethaneWaveSpeeds.sigma2 ^ 2 *
        (threeNodeMixEtaVal * (10 / threeNodeMixS))
    _ = threeNodeMixS * (10 / threeNodeMixS) := by
        rw [threeNodeMixS, mixtureWaveSpeedSq_def]; ring
    _ = 10 := mul_div_cancel₀ _ threeNodeMixS_pos.ne'

private lemma threeNodeMix_totalPressure_node
    (pV : ℝ → Fin threeNodeInjNetwork.nonSlackCount → ℝ) (t : ℝ)
    (j : Fin threeNodeInjNetwork.nonSlackCount) :
    totalPressureVec threeNodeInjNetwork.waves (threeNodeMixRho pV t 0)
      (threeNodeMixRho pV t 1) j = pV t j := by
  rw [totalPressureVec_apply, daltonPressure_def]
  change hydrogenMethaneWaveSpeeds.sigma1 ^ 2 *
      ((1 - threeNodeMixEtaVal) * (pV t j / threeNodeMixS)) +
    hydrogenMethaneWaveSpeeds.sigma2 ^ 2 *
      (threeNodeMixEtaVal * (pV t j / threeNodeMixS)) = pV t j
  calc hydrogenMethaneWaveSpeeds.sigma1 ^ 2 *
        ((1 - threeNodeMixEtaVal) * (pV t j / threeNodeMixS)) +
      hydrogenMethaneWaveSpeeds.sigma2 ^ 2 *
        (threeNodeMixEtaVal * (pV t j / threeNodeMixS))
    _ = threeNodeMixS * (pV t j / threeNodeMixS) := by
        rw [threeNodeMixS, mixtureWaveSpeedSq_def]; ring
    _ = pV t j := mul_div_cancel₀ _ threeNodeMixS_pos.ne'

private lemma threeNode_constMix_isPartialDensityODE
    (pV dpV : ℝ → Fin threeNodeInjNetwork.nonSlackCount → ℝ)
    (hpPos : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ j, 0 < pV t j)
    (hflow_p : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      pV t ⟨0, by decide⟩ < 10 ∧ pV t ⟨1, by decide⟩ < pV t ⟨0, by decide⟩)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ j, HasDerivAt (fun τ ↦ pV τ j) (dpV t j) t) :
    IsPartialDensityODE threeNodeInjNetwork (1 / 2) (fun _ ↦ threeNodeInjControls)
      threeNodeMixSlack threeNodeMixBeta
      (fun t ↦ netDemandVec threeNodeInjNetwork (threeNodeMixQ pV dpV t) Fin.elim0)
      (threeNodeMixRho pV) := by
  let e0 : Fin threeNodeInjNetwork.edgeCount := ⟨0, by decide⟩
  let e1 : Fin threeNodeInjNetwork.edgeCount := ⟨1, by decide⟩
  let s0 : Fin threeNodeInjNetwork.slackCount := ⟨0, by decide⟩
  let v0 : Fin threeNodeInjNetwork.nonSlackCount := ⟨0, by decide⟩
  let v1 : Fin threeNodeInjNetwork.nonSlackCount := ⟨1, by decide⟩
  let q0 : Fin threeNodeInjNetwork.injCount := ⟨0, by decide⟩
  let q1 : Fin threeNodeInjNetwork.injCount := ⟨1, by decide⟩
  have hsrc0 : threeNodeInjNetwork.src e0 = threeNodeInjNetwork.slackNode s0 := rfl
  have hsrc1 : threeNodeInjNetwork.src e1 = threeNodeInjNetwork.nonSlackNode v0 := rfl
  have htgt0 : threeNodeInjNetwork.tgt e0 = threeNodeInjNetwork.nonSlackNode v0 := rfl
  have htgt1 : threeNodeInjNetwork.tgt e1 = threeNodeInjNetwork.nonSlackNode v1 := rfl
  have hS_pos := threeNodeMixS_pos
  refine ⟨by norm_num, fun t _ i ↦ by
      fin_cases i
      change (1 - threeNodeMixEtaVal) * (10 / threeNodeMixS) +
          threeNodeMixEtaVal * (10 / threeNodeMixS) > 0
      rw [show (1 - threeNodeMixEtaVal) * (10 / threeNodeMixS) +
          threeNodeMixEtaVal * (10 / threeNodeMixS) = 10 / threeNodeMixS by ring]
      exact div_pos (by norm_num) hS_pos,
    fun t ht j ↦ by
      change 0 < (1 - threeNodeMixEtaVal) * (pV t j / threeNodeMixS) +
        threeNodeMixEtaVal * (pV t j / threeNodeMixS)
      rw [show (1 - threeNodeMixEtaVal) * (pV t j / threeNodeMixS) +
          threeNodeMixEtaVal * (pV t j / threeNodeMixS) = pV t j / threeNodeMixS by ring]
      exact div_pos (hpPos t ht j) hS_pos,
    fun t _ i ↦ by dsimp only [threeNodeMixBeta]; norm_num [threeNodeMixEtaVal],
    fun t ht m ↦ ?_⟩
  have htot_eq : totalDensityVec (threeNodeMixRho pV t 0) (threeNodeMixRho pV t 1) =
      fun j ↦ pV t j / threeNodeMixS := funext fun j ↦ by
    change (1 - threeNodeMixEtaVal) * (pV t j / threeNodeMixS) +
        threeNodeMixEtaVal * (pV t j / threeNodeMixS) = pV t j / threeNodeMixS
    ring
  have hp_eq' : totalPressureVec threeNodeInjNetwork.waves
      (threeNodeMixRho pV t 0) (threeNodeMixRho pV t 1) = pV t :=
    funext (threeNodeMix_totalPressure_node pV t)
  have hs_eq' : totalPressureVec threeNodeInjNetwork.waves
      (threeNodeMixSlack t 0) (threeNodeMixSlack t 1) = fun _ ↦ 10 :=
    funext (threeNodeMix_totalPressure_slack t)
  have hF0 : partialDensityFlux threeNodeInjNetwork threeNodeInjControls
        (threeNodeMixSlack t) (threeNodeMixRho pV t) e0 =
      (trunkGasPipe.hydraulicFactor / Real.sqrt threeNodeMixS) *
        Real.sqrt (pV t v0 * (10 - pV t v0)) := by
    rw [partialDensityFlux_eq_pressureFlux, fluxVec_apply, fluxElim_def, htot_eq, hp_eq', hs_eq']
    have hy : (weightedNonSlackPos threeNodeInjNetwork threeNodeInjControls *ᵥ
        (fun j ↦ pV t j / threeNodeMixS)) e0 = pV t v0 / threeNodeMixS := by
      rw [← edgeOverPressure_def, edgeOverPressure_apply_nonSlack threeNodeInjNetwork
        threeNodeInjControls _ htgt0]; exact one_mul _
    have hz : (weightedSlackIncidence threeNodeInjNetwork threeNodeInjControls *ᵥ
          (fun _ ↦ (10 : ℝ)) +
        weightedNonSlackIncidence threeNodeInjNetwork threeNodeInjControls *ᵥ pV t) e0 =
        -(10 - pV t v0) := by
      rw [weightedInc_pressure_diff threeNodeInjNetwork_noIncomingToSlack,
        edgeUnderPressure_apply_slack threeNodeInjNetwork threeNodeInjControls _ _ hsrc0,
        edgeOverPressure_apply_nonSlack threeNodeInjNetwork threeNodeInjControls _ htgt0]
      change -(1 * 10 - 1 * pV t v0) = _; ring
    have hfl0 := (hflow_p t ht).1
    have hz_neg : -(10 - pV t v0) < 0 := neg_neg_of_pos (sub_pos.mpr hfl0)
    have hprod_neg : (pV t v0 / threeNodeMixS) * -(10 - pV t v0) < 0 :=
      mul_neg_of_pos_of_neg (div_pos (hpPos t ht v0) hS_pos) hz_neg
    rw [hy, hz, Real.sign_of_neg hz_neg, neg_neg, one_mul, abs_of_neg hprod_neg,
      show -((pV t v0 / threeNodeMixS) * -(10 - pV t v0)) =
        (pV t v0 * (10 - pV t v0)) / threeNodeMixS by ring,
      Real.sqrt_div (mul_pos (hpPos t ht v0) (sub_pos.mpr hfl0)).le]
    change trunkGasPipe.hydraulicFactor * _ = _; ring
  have hF1 : partialDensityFlux threeNodeInjNetwork threeNodeInjControls
        (threeNodeMixSlack t) (threeNodeMixRho pV t) e1 =
      (branchGasPipe.hydraulicFactor / Real.sqrt threeNodeMixS) *
        Real.sqrt (pV t v1 * (pV t v0 - pV t v1)) := by
    rw [partialDensityFlux_eq_pressureFlux, fluxVec_apply, fluxElim_def, htot_eq, hp_eq', hs_eq']
    have hy : (weightedNonSlackPos threeNodeInjNetwork threeNodeInjControls *ᵥ
        (fun j ↦ pV t j / threeNodeMixS)) e1 = pV t v1 / threeNodeMixS := by
      rw [← edgeOverPressure_def, edgeOverPressure_apply_nonSlack threeNodeInjNetwork
        threeNodeInjControls _ htgt1]; exact one_mul _
    have hz : (weightedSlackIncidence threeNodeInjNetwork threeNodeInjControls *ᵥ
          (fun _ ↦ (10 : ℝ)) +
        weightedNonSlackIncidence threeNodeInjNetwork threeNodeInjControls *ᵥ pV t) e1 =
        -(pV t v0 - pV t v1) := by
      rw [weightedInc_pressure_diff threeNodeInjNetwork_noIncomingToSlack,
        edgeUnderPressure_apply_nonSlack threeNodeInjNetwork threeNodeInjControls _ _ hsrc1,
        edgeOverPressure_apply_nonSlack threeNodeInjNetwork threeNodeInjControls _ htgt1]
      change -(1 * pV t v0 - 1 * pV t v1) = _; ring
    have hfl1 := (hflow_p t ht).2
    have hz_neg : -(pV t v0 - pV t v1) < 0 := neg_neg_of_pos (sub_pos.mpr hfl1)
    have hprod_neg : (pV t v1 / threeNodeMixS) * -(pV t v0 - pV t v1) < 0 :=
      mul_neg_of_pos_of_neg (div_pos (hpPos t ht v1) hS_pos) hz_neg
    rw [hy, hz, Real.sign_of_neg hz_neg, neg_neg, one_mul, abs_of_neg hprod_neg,
      show -((pV t v1 / threeNodeMixS) * -(pV t v0 - pV t v1)) =
        (pV t v1 * (pV t v0 - pV t v1)) / threeNodeMixS by ring,
      Real.sqrt_div (mul_pos (hpPos t ht v1) (sub_pos.mpr hfl1)).le]
    change branchGasPipe.hydraulicFactor * _ = _; ring
  have hm_cases : m = 0 ∨ m = 1 := by
    fin_cases m
    · exact Or.inl rfl
    · exact Or.inr rfl
  let ηc : ℝ := threeNodeMixEta m v0
  have hηc_eq : ∀ j, threeNodeMixEta m j = ηc := fun j ↦ rfl
  have hα_val : vecMassFraction (threeNodeMixSlack t) m s0 = ηc := by
    have hsum_s : threeNodeMixSlack t 0 s0 + threeNodeMixSlack t 1 s0 = 10 / threeNodeMixS := by
      change (1 - threeNodeMixEtaVal) * (10 / threeNodeMixS) +
        threeNodeMixEtaVal * (10 / threeNodeMixS) = 10 / threeNodeMixS; ring
    rcases hm_cases with rfl | rfl
    · rw [vecMassFraction_apply, massFraction_zero, hsum_s]
      change ((1 - threeNodeMixEtaVal) * (10 / threeNodeMixS)) / (10 / threeNodeMixS) =
        1 - threeNodeMixEtaVal
      field_simp [hS_pos.ne']
    · rw [vecMassFraction_apply, massFraction_one, hsum_s]
      change (threeNodeMixEtaVal * (10 / threeNodeMixS)) / (10 / threeNodeMixS) =
        threeNodeMixEtaVal
      field_simp [hS_pos.ne']
  have hη_val : ∀ j', vecMassFraction (threeNodeMixRho pV t) m j' = ηc := fun j' ↦ by
    have hsum_r : threeNodeMixRho pV t 0 j' + threeNodeMixRho pV t 1 j' =
        pV t j' / threeNodeMixS := by
      change (1 - threeNodeMixEtaVal) * (pV t j' / threeNodeMixS) +
        threeNodeMixEtaVal * (pV t j' / threeNodeMixS) = pV t j' / threeNodeMixS; ring
    rcases hm_cases with rfl | rfl
    · rw [vecMassFraction_apply, massFraction_zero, hsum_r]
      change ((1 - threeNodeMixEtaVal) * (pV t j' / threeNodeMixS)) / (pV t j' / threeNodeMixS) =
        1 - threeNodeMixEtaVal
      field_simp [(hpPos t ht j').ne', hS_pos.ne']
    · rw [vecMassFraction_apply, massFraction_one, hsum_r]
      change (threeNodeMixEtaVal * (pV t j' / threeNodeMixS)) / (pV t j' / threeNodeMixS) =
        threeNodeMixEtaVal
      field_simp [(hpPos t ht j').ne', hS_pos.ne']
  have hβ0 : threeNodeMixBeta t m q0 = ηc := by rcases hm_cases with rfl | rfl <;> rfl
  have hβ1 : threeNodeMixBeta t m q1 = ηc := by rcases hm_cases with rfl | rfl <;> rfl
  refine ⟨fun j ↦ ηc * (dpV t j / threeNodeMixS), fun j ↦ ?_, ?_⟩
  · have hd := ((hderiv t ht j).div_const threeNodeMixS).const_mul ηc
    simpa [threeNodeMixRho, hηc_eq j] using hd
  · ext j; dsimp only
    rw [massMatrix_mulVec_apply, Pi.sub_apply, signedNonSlackIncidence_transpose_area_mulVec]
    have hneS := hS_pos.ne'; have hneSqrt := (Real.sqrt_pos.mpr hS_pos).ne'
    have hSq : Real.sqrt threeNodeMixS * Real.sqrt threeNodeMixS = threeNodeMixS :=
      Real.mul_self_sqrt hS_pos.le
    have hj_cases : j = v0 ∨ j = v1 := by
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hj_cases with rfl | rfl
    · have hv0_eq : v0 = threeNodeInjNetwork.injNonSlackNode q0 := Fin.ext rfl
      have hdem0 : (injProjMat threeNodeInjNetwork *ᵥ threeNodeMixBeta t m +
          withdrawProjMat threeNodeInjNetwork *ᵥ
            vecMassFraction (threeNodeMixRho pV t) m) v0 = threeNodeMixBeta t m q0 :=
        hv0_eq ▸ demandCoeff_apply_inj threeNodeInjNetwork (threeNodeMixBeta t m)
          (vecMassFraction (threeNodeMixRho pV t) m) q0
      have hnet0 : netDemandVec threeNodeInjNetwork (threeNodeMixQ pV dpV t) Fin.elim0 v0 =
          -threeNodeMixQ pV dpV t q0 :=
        hv0_eq ▸ netDemandVec_inj threeNodeInjNetwork (threeNodeMixQ pV dpV t) Fin.elim0 q0
      rw [threeNodeInj_inEdges_0, threeNodeInj_outEdges_0, Finset.sum_singleton,
        Finset.sum_singleton, inletVec_apply_slack threeNodeInjNetwork _ _ hsrc0,
        inletVec_apply_nonSlack threeNodeInjNetwork _ _ hsrc1,
        hdem0, hnet0, hα_val, hη_val v0, hβ0, hF0, hF1]
      change threeNodeR0 * (ηc * (dpV t v0 / threeNodeMixS)) =
        (threeNodeInjNetwork.pipe e0).crossSectionArea * (ηc * _) -
          (threeNodeInjNetwork.pipe e1).crossSectionArea * (ηc * _) -
          ηc * -(threeNodeMixQ pV dpV t q0)
      have hχ0 : (threeNodeInjNetwork.pipe e0).crossSectionArea =
          trunkGasPipe.crossSectionArea := rfl
      have hχ1 : (threeNodeInjNetwork.pipe e1).crossSectionArea =
          branchGasPipe.crossSectionArea := rfl
      have hq0_eq : threeNodeMixQ pV dpV t q0 =
          (threeNodeR0 * dpV t v0 - Real.sqrt threeNodeMixS * trunkGasPipe.crossSectionArea *
            trunkGasPipe.hydraulicFactor * Real.sqrt (pV t v0 * (10 - pV t v0)) +
            Real.sqrt threeNodeMixS * branchGasPipe.crossSectionArea *
              branchGasPipe.hydraulicFactor * Real.sqrt (pV t v1 * (pV t v0 - pV t v1))) /
            threeNodeMixS := rfl
      rw [hχ0, hχ1, hq0_eq]
      field_simp [hneS, hneSqrt]; ring_nf; rw [Real.sq_sqrt hS_pos.le]; ring
    · have hv1_eq : v1 = threeNodeInjNetwork.injNonSlackNode q1 := Fin.ext rfl
      have hdem1 : (injProjMat threeNodeInjNetwork *ᵥ threeNodeMixBeta t m +
          withdrawProjMat threeNodeInjNetwork *ᵥ
            vecMassFraction (threeNodeMixRho pV t) m) v1 = threeNodeMixBeta t m q1 :=
        hv1_eq ▸ demandCoeff_apply_inj threeNodeInjNetwork (threeNodeMixBeta t m)
          (vecMassFraction (threeNodeMixRho pV t) m) q1
      have hnet1 : netDemandVec threeNodeInjNetwork (threeNodeMixQ pV dpV t) Fin.elim0 v1 =
          -threeNodeMixQ pV dpV t q1 :=
        hv1_eq ▸ netDemandVec_inj threeNodeInjNetwork (threeNodeMixQ pV dpV t) Fin.elim0 q1
      rw [threeNodeInj_inEdges_1, threeNodeInj_outEdges_1, Finset.sum_singleton,
        Finset.sum_empty, sub_zero,
        inletVec_apply_nonSlack threeNodeInjNetwork _ _ hsrc1,
        hdem1, hnet1, hη_val v0, hβ1, hF1]
      change threeNodeR1 * (ηc * (dpV t v1 / threeNodeMixS)) =
        (threeNodeInjNetwork.pipe e1).crossSectionArea * (ηc * _) -
          ηc * -(threeNodeMixQ pV dpV t q1)
      have hχ1 : (threeNodeInjNetwork.pipe e1).crossSectionArea =
          branchGasPipe.crossSectionArea := rfl
      have hq1_eq : threeNodeMixQ pV dpV t q1 =
          (threeNodeR1 * dpV t v1 - Real.sqrt threeNodeMixS * branchGasPipe.crossSectionArea *
            branchGasPipe.hydraulicFactor * Real.sqrt (pV t v1 * (pV t v0 - pV t v1))) /
            threeNodeMixS := rfl
      rw [hχ1, hq1_eq]
      field_simp [hneS, hneSqrt]; ring_nf; rw [Real.sq_sqrt hS_pos.le]; ring

private def tnE0 : Fin threeNodeInjNetwork.edgeCount := ⟨0, by decide⟩
private def tnE1 : Fin threeNodeInjNetwork.edgeCount := ⟨1, by decide⟩
private def tnS0 : Fin threeNodeInjNetwork.slackCount := ⟨0, by decide⟩
private def tnV0 : Fin threeNodeInjNetwork.nonSlackCount := ⟨0, by decide⟩
private def tnV1 : Fin threeNodeInjNetwork.nonSlackCount := ⟨1, by decide⟩

private lemma tnSrc0 : threeNodeInjNetwork.src tnE0 = threeNodeInjNetwork.slackNode tnS0 := rfl
private lemma tnSrc1 : threeNodeInjNetwork.src tnE1 = threeNodeInjNetwork.nonSlackNode tnV0 := rfl
private lemma tnTgt0 : threeNodeInjNetwork.tgt tnE0 = threeNodeInjNetwork.nonSlackNode tnV0 := rfl
private lemma tnTgt1 : threeNodeInjNetwork.tgt tnE1 = threeNodeInjNetwork.nonSlackNode tnV1 := rfl

private lemma threeNode_inj_witness_flow :
    ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ k,
      edgeOverPressure threeNodeInjNetwork threeNodeInjControls
        (totalPressureVec threeNodeInjNetwork.waves
          (threeNodeMixRho threeNodeP1 t 0) (threeNodeMixRho threeNodeP1 t 1)) k <
      edgeUnderPressure threeNodeInjNetwork threeNodeInjControls
        (totalPressureVec threeNodeInjNetwork.waves (threeNodeMixSlack t 0)
          (threeNodeMixSlack t 1))
        (totalPressureVec threeNodeInjNetwork.waves
          (threeNodeMixRho threeNodeP1 t 0) (threeNodeMixRho threeNodeP1 t 1)) k ∧
      edgeOverPressure threeNodeInjNetwork threeNodeInjControls
        (totalPressureVec threeNodeInjNetwork.waves
          (threeNodeMixRho threeNodeP2 t 0) (threeNodeMixRho threeNodeP2 t 1)) k <
      edgeUnderPressure threeNodeInjNetwork threeNodeInjControls
        (totalPressureVec threeNodeInjNetwork.waves (threeNodeMixSlack t 0)
          (threeNodeMixSlack t 1))
        (totalPressureVec threeNodeInjNetwork.waves
          (threeNodeMixRho threeNodeP2 t 0) (threeNodeMixRho threeNodeP2 t 1)) k := by
  intro t ht k
  have h1 : totalPressureVec threeNodeInjNetwork.waves
      (threeNodeMixRho threeNodeP1 t 0) (threeNodeMixRho threeNodeP1 t 1) = threeNodeP1 t :=
    funext (threeNodeMix_totalPressure_node threeNodeP1 t)
  have h2 : totalPressureVec threeNodeInjNetwork.waves
      (threeNodeMixRho threeNodeP2 t 0) (threeNodeMixRho threeNodeP2 t 1) = threeNodeP2 t :=
    funext (threeNodeMix_totalPressure_node threeNodeP2 t)
  have hs : totalPressureVec threeNodeInjNetwork.waves
      (threeNodeMixSlack t 0) (threeNodeMixSlack t 1) = fun _ ↦ 10 :=
    funext (threeNodeMix_totalPressure_slack t)
  rw [h1, h2, hs]
  have hk : k = tnE0 ∨ k = tnE1 := by
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hk with rfl | rfl
  · rw [edgeOverPressure_apply_nonSlack threeNodeInjNetwork threeNodeInjControls _ tnTgt0,
      edgeUnderPressure_apply_slack threeNodeInjNetwork threeNodeInjControls _ _ tnSrc0,
      edgeOverPressure_apply_nonSlack threeNodeInjNetwork threeNodeInjControls _ tnTgt0,
      edgeUnderPressure_apply_slack threeNodeInjNetwork threeNodeInjControls _ _ tnSrc0]
    change 1 * threeNodeP1 t tnV0 < 1 * 10 ∧ 1 * threeNodeP2 t tnV0 < 1 * 10
    simp only [threeNodeP1, threeNodeP2, tnV0, ite_true]
    constructor <;> linarith [ht.1, ht.2]
  · rw [edgeOverPressure_apply_nonSlack threeNodeInjNetwork threeNodeInjControls _ tnTgt1,
      edgeUnderPressure_apply_nonSlack threeNodeInjNetwork threeNodeInjControls _ _ tnSrc1,
      edgeOverPressure_apply_nonSlack threeNodeInjNetwork threeNodeInjControls _ tnTgt1,
      edgeUnderPressure_apply_nonSlack threeNodeInjNetwork threeNodeInjControls _ _ tnSrc1]
    change 1 * threeNodeP1 t tnV1 < 1 * threeNodeP1 t tnV0 ∧
      1 * threeNodeP2 t tnV1 < 1 * threeNodeP2 t tnV0
    simp only [threeNodeP1, threeNodeP2, tnV0, tnV1, ite_true, Nat.one_ne_zero, ite_false]
    constructor <;> linarith

private lemma threeNode_inj_witness_refined :
    ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ k,
      IsEdgeRefined (1 / 2)
        (edgeUnderPressure threeNodeInjNetwork threeNodeInjControls
          (totalPressureVec threeNodeInjNetwork.waves (threeNodeMixSlack t 0)
            (threeNodeMixSlack t 1))
          (totalPressureVec threeNodeInjNetwork.waves
            (threeNodeMixRho threeNodeP1 t 0) (threeNodeMixRho threeNodeP1 t 1)) k)
        (edgeOverPressure threeNodeInjNetwork threeNodeInjControls
          (totalPressureVec threeNodeInjNetwork.waves
            (threeNodeMixRho threeNodeP1 t 0) (threeNodeMixRho threeNodeP1 t 1)) k) ∧
      IsEdgeRefined (1 / 2)
        (edgeUnderPressure threeNodeInjNetwork threeNodeInjControls
          (totalPressureVec threeNodeInjNetwork.waves (threeNodeMixSlack t 0)
            (threeNodeMixSlack t 1))
          (totalPressureVec threeNodeInjNetwork.waves
            (threeNodeMixRho threeNodeP2 t 0) (threeNodeMixRho threeNodeP2 t 1)) k)
        (edgeOverPressure threeNodeInjNetwork threeNodeInjControls
          (totalPressureVec threeNodeInjNetwork.waves
            (threeNodeMixRho threeNodeP2 t 0) (threeNodeMixRho threeNodeP2 t 1)) k) := by
  have hμu : ∀ k, threeNodeInjControls.muUnder k = 1 := fun _ ↦ rfl
  have hμo : ∀ k, threeNodeInjControls.muOver k = 1 := fun _ ↦ rfl
  intro t ht k
  have h1 : totalPressureVec threeNodeInjNetwork.waves
      (threeNodeMixRho threeNodeP1 t 0) (threeNodeMixRho threeNodeP1 t 1) = threeNodeP1 t :=
    funext (threeNodeMix_totalPressure_node threeNodeP1 t)
  have h2 : totalPressureVec threeNodeInjNetwork.waves
      (threeNodeMixRho threeNodeP2 t 0) (threeNodeMixRho threeNodeP2 t 1) = threeNodeP2 t :=
    funext (threeNodeMix_totalPressure_node threeNodeP2 t)
  have hs : totalPressureVec threeNodeInjNetwork.waves
      (threeNodeMixSlack t 0) (threeNodeMixSlack t 1) = fun _ ↦ 10 :=
    funext (threeNodeMix_totalPressure_slack t)
  rw [h1, h2, hs]
  have hk : k = tnE0 ∨ k = tnE1 := by
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hk with rfl | rfl
  · rw [edgeOverPressure_apply_nonSlack threeNodeInjNetwork threeNodeInjControls _ tnTgt0,
      edgeUnderPressure_apply_slack threeNodeInjNetwork threeNodeInjControls _ _ tnSrc0,
      edgeOverPressure_apply_nonSlack threeNodeInjNetwork threeNodeInjControls _ tnTgt0,
      edgeUnderPressure_apply_slack threeNodeInjNetwork threeNodeInjControls _ _ tnSrc0]
    simp only [isEdgeRefined_iff]
    simp only [hμu, hμo, one_mul, threeNodeP1, threeNodeP2, tnV0, ite_true]
    have h1abs : |8 + t / 2 - 10| = 2 - t / 2 := by rw [abs_of_neg (by linarith [ht.2])]; ring
    have h2abs : |8 + t - 10| = 2 - t := by rw [abs_of_neg (by linarith [ht.2])]; ring
    rw [h1abs, h2abs]
    refine ⟨⟨by rw [div_lt_iff₀ (by norm_num)]; linarith [ht.1],
      by rw [div_lt_iff₀ (by linarith [ht.1])]; linarith [ht.1]⟩,
      ⟨by rw [div_lt_iff₀ (by norm_num)]; linarith [ht.1],
       by rw [div_lt_iff₀ (by linarith [ht.1])]; linarith [ht.1]⟩⟩
  · rw [edgeOverPressure_apply_nonSlack threeNodeInjNetwork threeNodeInjControls _ tnTgt1,
      edgeUnderPressure_apply_nonSlack threeNodeInjNetwork threeNodeInjControls _ _ tnSrc1,
      edgeOverPressure_apply_nonSlack threeNodeInjNetwork threeNodeInjControls _ tnTgt1,
      edgeUnderPressure_apply_nonSlack threeNodeInjNetwork threeNodeInjControls _ _ tnSrc1]
    simp only [isEdgeRefined_iff]
    simp only [hμu, hμo, one_mul, threeNodeP1, threeNodeP2, tnV0, tnV1, ite_true, Nat.one_ne_zero,
      ite_false]
    have hd1 : 7 + t / 2 - (8 + t / 2) = -1 := by ring
    have hd2 : 7 + t - (8 + t) = -1 := by ring
    rw [hd1, hd2, abs_neg, abs_one]
    refine ⟨⟨by rw [div_lt_iff₀ (by linarith [ht.1])]; linarith [ht.1],
      by rw [div_lt_iff₀ (by linarith [ht.1])]; linarith [ht.1]⟩,
      ⟨by rw [div_lt_iff₀ (by linarith [ht.1])]; linarith [ht.1],
       by rw [div_lt_iff₀ (by linarith [ht.1])]; linarith [ht.1]⟩⟩

private lemma threeNode_inj_witness_q_pos_and_le :
    ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ i,
      0 < threeNodeMixQ threeNodeP1 (fun _ _ ↦ 1 / 2) t i ∧
      threeNodeMixQ threeNodeP1 (fun _ _ ↦ 1 / 2) t i ≤
        threeNodeMixQ threeNodeP2 (fun _ _ ↦ 1) t i := by
  let v0 : Fin threeNodeInjNetwork.nonSlackCount := ⟨0, by decide⟩
  let v1 : Fin threeNodeInjNetwork.nonSlackCount := ⟨1, by decide⟩
  have hS_ub : threeNodeMixS < 1200000 := by
    rw [threeNodeMixS, threeNodeMixEtaVal, mixtureWaveSpeedSq_def,
      hydrogenMethaneWaveSpeeds_sigma1, hydrogenMethaneWaveSpeeds_sigma2]; norm_num
  have hsqrt_S_ub : Real.sqrt threeNodeMixS < 1100 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hr₀_eq : threeNodeR0 = trunkGasPipe.crossSectionArea * 20000 := by
    dsimp only [threeNodeR0]
    rw [massMatrix_diag_eq, threeNodeInj_inEdges_0, Finset.sum_singleton]
    change trunkGasPipe.crossSectionArea * trunkGasPipe.length * 1 = _
    rw [trunkGasPipe_length]; ring
  have hr₁_eq : threeNodeR1 = branchGasPipe.crossSectionArea * 60000 := by
    dsimp only [threeNodeR1]
    rw [massMatrix_diag_eq, threeNodeInj_inEdges_1, Finset.sum_singleton]
    change branchGasPipe.crossSectionArea * branchGasPipe.length * 1 = _
    rw [branchGasPipe_length]; ring
  have hΛ₀_sq : trunkGasPipe.hydraulicFactor ^ 2 = 2 * 0.9144 / (0.01 * 20000) := by
    rw [trunkGasPipe.hydraulicFactor_sq, trunkGasPipe_diameter,
      trunkGasPipe_friction, trunkGasPipe_length]
  have hΛ₀_ub : trunkGasPipe.hydraulicFactor < 1 / 10 := by
    rw [← sq_lt_sq₀ trunkGasPipe.hydraulicFactor_pos.le (by norm_num), hΛ₀_sq]; norm_num
  have hΛ₁_sq : branchGasPipe.hydraulicFactor ^ 2 = 1.27 / 900 := by
    rw [branchGasPipe.hydraulicFactor_sq, branchGasPipe_diameter,
      branchGasPipe_friction, branchGasPipe_length]; norm_num
  have hΛ₁_ub : branchGasPipe.hydraulicFactor < 1 / 20 := by
    rw [← sq_lt_sq₀ branchGasPipe.hydraulicFactor_pos.le (by norm_num), hΛ₁_sq]; norm_num
  intro t ht i; fin_cases i
  · constructor
    · dsimp only [threeNodeMixQ]; simp only [ite_true]
      refine div_pos ?_ threeNodeMixS_pos
      have hrt0_ub : Real.sqrt (threeNodeP1 t v0 * (10 - threeNodeP1 t v0)) < 5 := by
        simp only [threeNodeP1, v0, ite_true]
        rw [Real.sqrt_lt' (by norm_num)]; nlinarith [ht.1, ht.2]
      have h0 : Real.sqrt threeNodeMixS * trunkGasPipe.hydraulicFactor < 1100 * (1 / 10) :=
        mul_lt_mul'' hsqrt_S_ub hΛ₀_ub (Real.sqrt_nonneg _) trunkGasPipe.hydraulicFactor_pos.le
      have h1 : Real.sqrt threeNodeMixS * trunkGasPipe.hydraulicFactor *
          Real.sqrt (threeNodeP1 t v0 * (10 - threeNodeP1 t v0)) < 1100 * (1 / 10) * 5 :=
        mul_lt_mul'' h0 hrt0_ub
          (mul_nonneg (Real.sqrt_nonneg _) trunkGasPipe.hydraulicFactor_pos.le)
          (Real.sqrt_nonneg _)
      have h2 : trunkGasPipe.crossSectionArea *
          (Real.sqrt threeNodeMixS * trunkGasPipe.hydraulicFactor *
            Real.sqrt (threeNodeP1 t v0 * (10 - threeNodeP1 t v0))) <
          trunkGasPipe.crossSectionArea * 10000 :=
        mul_lt_mul_of_pos_left (by linarith) trunkGasPipe.crossSectionArea_pos
      have hnn1 : 0 ≤ Real.sqrt threeNodeMixS * branchGasPipe.crossSectionArea *
          branchGasPipe.hydraulicFactor *
          Real.sqrt (threeNodeP1 t v1 * (threeNodeP1 t v0 - threeNodeP1 t v1)) :=
        mul_nonneg (mul_nonneg
          (mul_nonneg (Real.sqrt_nonneg _) branchGasPipe.crossSectionArea_pos.le)
          branchGasPipe.hydraulicFactor_pos.le) (Real.sqrt_nonneg _)
      rw [hr₀_eq]; linarith
    · dsimp only [threeNodeMixQ]; simp only [ite_true]
      rw [div_le_div_iff_of_pos_right threeNodeMixS_pos]
      have hr₀_nn : 0 ≤ threeNodeR0 :=
        massMatrix_diag_nonneg threeNodeInjNetwork threeNodeInjControls v0
      have hrad0 : threeNodeP2 t v0 * (10 - threeNodeP2 t v0) ≤
          threeNodeP1 t v0 * (10 - threeNodeP1 t v0) := by
        simp only [threeNodeP1, threeNodeP2, v0, ite_true]; nlinarith [ht.1, ht.2]
      have hrad1 : threeNodeP1 t v1 * (threeNodeP1 t v0 - threeNodeP1 t v1) ≤
          threeNodeP2 t v1 * (threeNodeP2 t v0 - threeNodeP2 t v1) := by
        simp only [threeNodeP1, threeNodeP2, v0, v1, ite_true, Nat.one_ne_zero, ite_false]
        linarith [ht.1]
      have hc0 : 0 ≤ Real.sqrt threeNodeMixS * trunkGasPipe.crossSectionArea *
          trunkGasPipe.hydraulicFactor :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) trunkGasPipe.crossSectionArea_pos.le)
          trunkGasPipe.hydraulicFactor_pos.le
      have hc1 : 0 ≤ Real.sqrt threeNodeMixS * branchGasPipe.crossSectionArea *
          branchGasPipe.hydraulicFactor :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) branchGasPipe.crossSectionArea_pos.le)
          branchGasPipe.hydraulicFactor_pos.le
      nlinarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad0) hc0,
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad1) hc1]
  · have hrt1_ub : Real.sqrt (threeNodeP1 t v1 * (threeNodeP1 t v0 - threeNodeP1 t v1)) < 3 := by
      simp only [threeNodeP1, v0, v1, ite_true, Nat.one_ne_zero, ite_false]
      rw [Real.sqrt_lt' (by norm_num)]; linarith [ht.2]
    have hrt2_ub : Real.sqrt (threeNodeP2 t v1 * (threeNodeP2 t v0 - threeNodeP2 t v1)) < 3 := by
      simp only [threeNodeP2, v0, v1, ite_true, Nat.one_ne_zero, ite_false]
      rw [Real.sqrt_lt' (by norm_num)]; linarith [ht.2]
    have hbound : ∀ r, r < 3 → 0 ≤ r →
        Real.sqrt threeNodeMixS * branchGasPipe.crossSectionArea *
          branchGasPipe.hydraulicFactor * r < threeNodeR1 * (1 / 2) := fun r hr hr0 ↦ by
      rw [hr₁_eq]
      have h0 : Real.sqrt threeNodeMixS * branchGasPipe.hydraulicFactor < 1100 * (1 / 20) :=
        mul_lt_mul'' hsqrt_S_ub hΛ₁_ub (Real.sqrt_nonneg _) branchGasPipe.hydraulicFactor_pos.le
      have h1 : Real.sqrt threeNodeMixS * branchGasPipe.hydraulicFactor * r < 1100 * (1 / 20) * 3 :=
        mul_lt_mul'' h0 hr
          (mul_nonneg (Real.sqrt_nonneg _) branchGasPipe.hydraulicFactor_pos.le) hr0
      have h2 : branchGasPipe.crossSectionArea *
          (Real.sqrt threeNodeMixS * branchGasPipe.hydraulicFactor * r) <
          branchGasPipe.crossSectionArea * 30000 :=
        mul_lt_mul_of_pos_left (by linarith) branchGasPipe.crossSectionArea_pos
      linarith
    have hprod1_lt := hbound _ hrt1_ub (Real.sqrt_nonneg _)
    have hprod2_lt := hbound _ hrt2_ub (Real.sqrt_nonneg _)
    have hnonneg1 : 0 ≤ Real.sqrt threeNodeMixS * branchGasPipe.crossSectionArea *
        branchGasPipe.hydraulicFactor *
        Real.sqrt (threeNodeP1 t v1 * (threeNodeP1 t v0 - threeNodeP1 t v1)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) branchGasPipe.crossSectionArea_pos.le)
        branchGasPipe.hydraulicFactor_pos.le) (Real.sqrt_nonneg _)
    constructor
    · dsimp only [threeNodeMixQ]; simp only [Nat.one_ne_zero, ite_false]
      exact div_pos (by linarith) threeNodeMixS_pos
    · dsimp only [threeNodeMixQ]; simp only [Nat.one_ne_zero, ite_false]
      rw [div_le_div_iff_of_pos_right threeNodeMixS_pos]; linarith

/-- **Non-vacuity witness for Proposition 1 and Corollary 1** (`main.tex:427-454`): on
`threeNodeInjNetwork` over `[0, 1/2]` (`T = 1/2`, `ε = 1/2`) with constant mixture
`η = (49/50, 1/50)`, rising trajectory 1 (`p₁ = ![8 + t / 2, 7 + t / 2]`) and faster rising
trajectory 2 (`p₂ = ![8 + t, 7 + t]`) satisfy every hypothesis of
`prop1_monotone_pressure_and_density` and `cor1_monotone_partial_densities` with strictly positive
injections `0 < q₁ ≤ q₂`, confirming `p₁ t ≤ p₂ t` and `ρNode₁ t ≤ ρNode₂ t` jointly hold on a
non-degenerate multi-node injection network. -/
theorem prop1_threeNode_inj_witness :
    ∃ (ctrl : ℝ → NetworkControls threeNodeInjNetwork.edgeCount)
      (s₁ s₂ : ℝ → Fin 2 → Fin threeNodeInjNetwork.slackCount → ℝ)
      (β : ℝ → Fin 2 → Fin threeNodeInjNetwork.injCount → ℝ)
      (q₁ q₂ : ℝ → Fin threeNodeInjNetwork.injCount → ℝ)
      (ρNode₁ ρNode₂ : ℝ → Fin 2 → Fin threeNodeInjNetwork.nonSlackCount → ℝ)
      (η : Fin 2 → Fin threeNodeInjNetwork.nonSlackCount → ℝ),
      let T : ℝ := 1 / 2
      let ε : ℝ := 1 / 2
      let pSlack₁ : ℝ → Fin threeNodeInjNetwork.slackCount → ℝ :=
        fun t ↦ totalPressureVec threeNodeInjNetwork.waves (s₁ t 0) (s₁ t 1)
      let pSlack₂ : ℝ → Fin threeNodeInjNetwork.slackCount → ℝ :=
        fun t ↦ totalPressureVec threeNodeInjNetwork.waves (s₂ t 0) (s₂ t 1)
      let p₁ : ℝ → Fin threeNodeInjNetwork.nonSlackCount → ℝ :=
        fun t ↦ totalPressureVec threeNodeInjNetwork.waves (ρNode₁ t 0) (ρNode₁ t 1)
      let p₂ : ℝ → Fin threeNodeInjNetwork.nonSlackCount → ℝ :=
        fun t ↦ totalPressureVec threeNodeInjNetwork.waves (ρNode₂ t 0) (ρNode₂ t 1)
      threeNodeInjNetwork.NoIncomingToSlack ∧
      (∀ j, (threeNodeInjNetwork.inEdges (threeNodeInjNetwork.nonSlackNode j)).Nonempty) ∧
      threeNodeInjNetwork.withdrawCount = 0 ∧
      ε ≤ 1 ∧
      (∀ k, ContinuousOn (fun t ↦ (ctrl t).muUnder k) (Icc 0 T) ∧
        ContinuousOn (fun t ↦ (ctrl t).muOver k) (Icc 0 T)) ∧
      (∀ m i, ContinuousOn (fun t ↦ s₁ t m i) (Icc 0 T) ∧
        ContinuousOn (fun t ↦ s₂ t m i) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, ∀ m i, 0 ≤ s₁ t m i ∧ 0 ≤ s₂ t m i) ∧
      (∀ t ∈ Icc 0 T, ∀ i,
        slackWaveSpeedSq threeNodeInjNetwork
            (vecMassFraction (s₁ t) 0) (vecMassFraction (s₁ t) 1) i =
          slackWaveSpeedSq threeNodeInjNetwork
            (vecMassFraction (s₂ t) 0) (vecMassFraction (s₂ t) 1) i) ∧
      (∀ m j, 0 ≤ η m j) ∧ (∀ j, η 0 j + η 1 j = 1) ∧
      (∀ t ∈ Icc 0 T, ∀ m j, ρNode₁ t m j = η m j * (ρNode₁ t 0 j + ρNode₁ t 1 j) ∧
        ρNode₂ t m j = η m j * (ρNode₂ t 0 j + ρNode₂ t 1 j)) ∧
      IsPartialDensityODE threeNodeInjNetwork T ctrl s₁ β
        (fun t ↦ netDemandVec threeNodeInjNetwork (q₁ t) Fin.elim0) ρNode₁ ∧
      IsPartialDensityODE threeNodeInjNetwork T ctrl s₂ β
        (fun t ↦ netDemandVec threeNodeInjNetwork (q₂ t) Fin.elim0) ρNode₂ ∧
      (∀ t ∈ Icc 0 T, ∀ m i, 0 ≤ β t m i) ∧
      (∀ t ∈ Icc 0 T, ∀ i, 0 < q₁ t i ∧ 0 < q₂ t i) ∧
      (∀ t ∈ Icc 0 T, ∀ k,
        edgeOverPressure threeNodeInjNetwork (ctrl t) (p₁ t) k <
          edgeUnderPressure threeNodeInjNetwork (ctrl t) (pSlack₁ t) (p₁ t) k ∧
        edgeOverPressure threeNodeInjNetwork (ctrl t) (p₂ t) k <
          edgeUnderPressure threeNodeInjNetwork (ctrl t) (pSlack₂ t) (p₂ t) k) ∧
      (∀ t ∈ Icc 0 T, ∀ k,
        IsEdgeRefined ε
          (edgeUnderPressure threeNodeInjNetwork (ctrl t) (pSlack₁ t) (p₁ t) k)
          (edgeOverPressure threeNodeInjNetwork (ctrl t) (p₁ t) k) ∧
        IsEdgeRefined ε
          (edgeUnderPressure threeNodeInjNetwork (ctrl t) (pSlack₂ t) (p₂ t) k)
          (edgeOverPressure threeNodeInjNetwork (ctrl t) (p₂ t) k)) ∧
      (∀ j, p₁ 0 j ≤ p₂ 0 j) ∧
      (∀ t ∈ Icc 0 T, ∀ i, pSlack₁ t i ≤ pSlack₂ t i) ∧
      (∀ t ∈ Icc 0 T, ∀ i, q₁ t i ≤ q₂ t i) ∧
      (∀ t ∈ Icc 0 T, ∀ j, p₁ t j ≤ p₂ t j) ∧
      (∀ t ∈ Icc 0 T, ∀ m j, ρNode₁ t m j ≤ ρNode₂ t m j) := by
  refine ⟨fun _ ↦ threeNodeInjControls, threeNodeMixSlack, threeNodeMixSlack, threeNodeMixBeta,
    threeNodeMixQ threeNodeP1 (fun _ _ ↦ 1 / 2),
    threeNodeMixQ threeNodeP2 (fun _ _ ↦ 1),
    threeNodeMixRho threeNodeP1,
    threeNodeMixRho threeNodeP2,
    threeNodeMixEta, ?_⟩
  dsimp only
  have hS_pos := threeNodeMixS_pos
  have hode₁ := threeNode_constMix_isPartialDensityODE threeNodeP1 (fun _ _ ↦ 1 / 2)
    (fun t ht j ↦ by
      fin_cases j <;> simp only [threeNodeP1, ite_true, Nat.one_ne_zero, ite_false] <;>
        linarith [ht.1])
    (fun t ht ↦ by
      simp only [threeNodeP1, ite_true, Nat.one_ne_zero, ite_false]
      constructor <;> linarith [ht.1, ht.2])
    (fun t _ j ↦ by
      fin_cases j
      · simpa [threeNodeP1] using ((hasDerivAt_id' t).div_const (2 : ℝ)).const_add (8 : ℝ)
      · simpa [threeNodeP1] using ((hasDerivAt_id' t).div_const (2 : ℝ)).const_add (7 : ℝ))
  have hode₂ := threeNode_constMix_isPartialDensityODE threeNodeP2 (fun _ _ ↦ 1)
    (fun t ht j ↦ by
      fin_cases j <;> simp only [threeNodeP2, ite_true, Nat.one_ne_zero, ite_false] <;>
        linarith [ht.1])
    (fun t ht ↦ by
      simp only [threeNodeP2, ite_true, Nat.one_ne_zero, ite_false]
      constructor <;> linarith [ht.1, ht.2])
    (fun t _ j ↦ by
      fin_cases j
      · exact (hasDerivAt_id' t).const_add (8 : ℝ)
      · exact (hasDerivAt_id' t).const_add (7 : ℝ))
  have hs_nn : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ m i, 0 ≤ threeNodeMixSlack t m i := fun _ _ m i ↦ by
    fin_cases i
    fin_cases m
    · change 0 ≤ (1 - threeNodeMixEtaVal) * (10 / threeNodeMixS)
      exact mul_nonneg (by norm_num [threeNodeMixEtaVal]) (div_nonneg (by norm_num) hS_pos.le)
    · change 0 ≤ threeNodeMixEtaVal * (10 / threeNodeMixS)
      exact mul_nonneg (by norm_num [threeNodeMixEtaVal]) (div_nonneg (by norm_num) hS_pos.le)
  have hη_nn : ∀ m j, 0 ≤ threeNodeMixEta m j := fun m _ ↦ by
    fin_cases m <;> dsimp only [threeNodeMixEta, threeNodeMixEtaVal] <;> norm_num
  have hη_sum : ∀ j, threeNodeMixEta 0 j + threeNodeMixEta 1 j = 1 := fun _ ↦ by
    dsimp only [threeNodeMixEta, threeNodeMixEtaVal]; norm_num
  have hc₁ : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ m j,
      threeNodeMixRho threeNodeP1 t m j =
        threeNodeMixEta m j * (threeNodeMixRho threeNodeP1 t 0 j +
          threeNodeMixRho threeNodeP1 t 1 j) := fun t _ m j ↦ by
    change threeNodeMixEta m j * (threeNodeP1 t j / threeNodeMixS) =
      threeNodeMixEta m j * ((1 - threeNodeMixEtaVal) * (threeNodeP1 t j / threeNodeMixS) +
        threeNodeMixEtaVal * (threeNodeP1 t j / threeNodeMixS))
    ring
  have hc₂ : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ m j,
      threeNodeMixRho threeNodeP2 t m j =
        threeNodeMixEta m j * (threeNodeMixRho threeNodeP2 t 0 j +
          threeNodeMixRho threeNodeP2 t 1 j) := fun t _ m j ↦ by
    change threeNodeMixEta m j * (threeNodeP2 t j / threeNodeMixS) =
      threeNodeMixEta m j * ((1 - threeNodeMixEtaVal) * (threeNodeP2 t j / threeNodeMixS) +
        threeNodeMixEtaVal * (threeNodeP2 t j / threeNodeMixS))
    ring
  have hβ_nn : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ m i, 0 ≤ threeNodeMixBeta t m i := fun _ _ m _ ↦ by
    fin_cases m <;> dsimp only [threeNodeMixBeta, threeNodeMixEtaVal] <;> norm_num
  have hq_pos : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ i,
      0 < threeNodeMixQ threeNodeP1 (fun _ _ ↦ 1 / 2) t i ∧
      0 < threeNodeMixQ threeNodeP2 (fun _ _ ↦ 1) t i := fun t ht i ↦
    let h := threeNode_inj_witness_q_pos_and_le t ht i
    ⟨h.1, h.1.trans_le h.2⟩
  have hq_le : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ i,
      threeNodeMixQ threeNodeP1 (fun _ _ ↦ 1 / 2) t i ≤
        threeNodeMixQ threeNodeP2 (fun _ _ ↦ 1) t i :=
    fun t ht i ↦ (threeNode_inj_witness_q_pos_and_le t ht i).2
  have hinit : ∀ j,
      totalPressureVec threeNodeInjNetwork.waves
        (threeNodeMixRho threeNodeP1 0 0) (threeNodeMixRho threeNodeP1 0 1) j ≤
      totalPressureVec threeNodeInjNetwork.waves
        (threeNodeMixRho threeNodeP2 0 0) (threeNodeMixRho threeNodeP2 0 1) j := fun j ↦ by
    rw [threeNodeMix_totalPressure_node, threeNodeMix_totalPressure_node]
    fin_cases j <;>
      simp only [threeNodeP1, threeNodeP2, ite_true, Nat.one_ne_zero, ite_false] <;> norm_num
  have hW : threeNodeInjNetwork.withdrawCount = 0 := rfl
  have hw_eq : (Fin.elim0 : Fin threeNodeInjNetwork.withdrawCount → ℝ) =
      fun w ↦ (hW ▸ w).elim0 :=
    funext fun w ↦ w.elim0
  have hode₁' : IsPartialDensityODE threeNodeInjNetwork (1 / 2) (fun _ ↦ threeNodeInjControls)
      threeNodeMixSlack threeNodeMixBeta
      (fun t ↦ netDemandVec threeNodeInjNetwork
        (threeNodeMixQ threeNodeP1 (fun _ _ ↦ 1 / 2) t) (fun w ↦ (hW ▸ w).elim0))
      (threeNodeMixRho threeNodeP1) :=
    Eq.mp (congrArg (fun f ↦ IsPartialDensityODE threeNodeInjNetwork (1 / 2)
      (fun _ ↦ threeNodeInjControls) threeNodeMixSlack threeNodeMixBeta
      (fun t ↦ netDemandVec threeNodeInjNetwork
        (threeNodeMixQ threeNodeP1 (fun _ _ ↦ 1 / 2) t) f)
      (threeNodeMixRho threeNodeP1)) hw_eq) hode₁
  have hode₂' : IsPartialDensityODE threeNodeInjNetwork (1 / 2) (fun _ ↦ threeNodeInjControls)
      threeNodeMixSlack threeNodeMixBeta
      (fun t ↦ netDemandVec threeNodeInjNetwork
        (threeNodeMixQ threeNodeP2 (fun _ _ ↦ 1) t) (fun w ↦ (hW ▸ w).elim0))
      (threeNodeMixRho threeNodeP2) :=
    Eq.mp (congrArg (fun f ↦ IsPartialDensityODE threeNodeInjNetwork (1 / 2)
      (fun _ ↦ threeNodeInjControls) threeNodeMixSlack threeNodeMixBeta
      (fun t ↦ netDemandVec threeNodeInjNetwork
        (threeNodeMixQ threeNodeP2 (fun _ _ ↦ 1) t) f)
      (threeNodeMixRho threeNodeP2)) hw_eq) hode₂
  have hcor := @cor1_monotone_partial_densities threeNodeInjNetwork (1 / 2) (1 / 2)
    threeNodeInjNetwork_noIncomingToSlack
    threeNodeInjNetwork_inEdges_nonempty hW (by norm_num)
    (fun _ ↦ threeNodeInjControls)
    (fun _ ↦ ⟨continuousOn_const, continuousOn_const⟩)
    threeNodeMixSlack threeNodeMixSlack threeNodeMixBeta
    (fun _ _ ↦ ⟨continuousOn_const, continuousOn_const⟩)
    (fun t ht m i ↦ ⟨hs_nn t ht m i, hs_nn t ht m i⟩)
    (fun _ _ _ ↦ rfl)
    (threeNodeMixQ threeNodeP1 (fun _ _ ↦ 1 / 2))
    (threeNodeMixQ threeNodeP2 (fun _ _ ↦ 1))
    (threeNodeMixRho threeNodeP1) (threeNodeMixRho threeNodeP2)
    threeNodeMixEta hη_nn hη_sum hc₁ hc₂ hode₁' hode₂' hβ_nn
    (fun t ht k ↦ (threeNode_inj_witness_flow t ht k).1)
    (fun t ht k ↦ (threeNode_inj_witness_flow t ht k).2)
    threeNode_inj_witness_refined hinit (fun _ _ _ ↦ le_rfl) hq_le
  exact ⟨threeNodeInjNetwork_noIncomingToSlack, threeNodeInjNetwork_inEdges_nonempty, hW,
    by norm_num, fun _ ↦ ⟨continuousOn_const, continuousOn_const⟩,
    fun _ _ ↦ ⟨continuousOn_const, continuousOn_const⟩,
    fun t ht m i ↦ ⟨hs_nn t ht m i, hs_nn t ht m i⟩, fun _ _ _ ↦ rfl,
    hη_nn, hη_sum, fun t ht m j ↦ ⟨hc₁ t ht m j, hc₂ t ht m j⟩,
    hode₁, hode₂, hβ_nn, hq_pos, threeNode_inj_witness_flow, threeNode_inj_witness_refined,
    hinit, fun _ _ _ ↦ le_rfl, hq_le,
    fun t ht j ↦ by
      rw [threeNodeMix_totalPressure_node, threeNodeMix_totalPressure_node]
      fin_cases j <;> simp only [threeNodeP1, threeNodeP2, ite_true, Nat.one_ne_zero, ite_false] <;>
        linarith [ht.1],
    hcor⟩

end HomogeneousWitnesses

end Papers.arxiv_2303_17692
