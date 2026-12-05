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

public import Papers.arxiv_2303_17692.Monotonicity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Heterogeneous Concentration Non-Monotonicity (Section 5.2)

Formalization of Proposition 2 from Section 5.2 (`arXiv:2303.17692`,
, `main.tex:460-473`):

- `totalDensityPressureRhsRho`, `totalDensityPressureRhsP`, `totalDensityPressureRhsRho_posFlow_eq`,
  and `totalDensityPressureRhsP_posFlow_eq`: positive-flow expansions `(27)` (`main.tex:466-467`)
  for the total density-pressure ODE system `(20)-(21)`, together with
  `isTotalDensityPressureODE_of_hasDerivAt`.
- `hasDerivAt_totalDensityPressureRhsP_rho_in` and
  `hasDerivAt_totalDensityPressureRhsP_rho_in_unique`: strictly negative off-diagonal state
  Jacobian $\partial \dot{\bm{p}}_j / \partial \bm{\rho}_{i'} < 0$ (`main.tex:471`) whenever
  $k' : i' \mapsto j$ ($i' \in \mathcal{V}_d$).

## Main declarations

- `totalDensityPressureRhsRho`, `totalDensityPressureRhsRho_def`, `totalDensityPressureRhsP`,
  `totalDensityPressureRhsP_def`, `fluxVec_rho_posFlow_apply`,
  `totalDensityPressureRhsRho_posFlow_eq`, `totalDensityPressureRhsP_posFlow_eq`,
  `isTotalDensityPressureODE_of_hasDerivAt`.
- `hasDerivAt_totalDensityPressureRhsP_rho_in`,
  `hasDerivAt_totalDensityPressureRhsP_rho_in_unique`.

## Source correspondence

- `main.tex` (,
  lines 457–473).

## Formalization Notes

- `main.tex` line 461 also repeats the $\bm{q}_1 \ge \bm{q}_2$ injection ordering typo from line
  428; concrete non-monotonicity and crossing-trajectory witnesses under Proposition 2 appear in
  `MonotonicityWitness.lean`.
-/

@[expose] public section

open Set MeasureTheory PaperLib PaperLib.PipeFlow
open scoped Topology BigOperators Matrix NNReal

namespace Papers.arxiv_2303_17692

section HeterogeneousMonotonicity

private lemma dite_tgt_nonSlack_eq {G : GasNetwork} {k : Fin G.edgeCount}
    {m : Fin G.nonSlackCount} (hm : G.tgt k = G.nonSlackNode m) (f : Fin G.nonSlackCount → ℝ) :
    (if h : ∃ m', G.tgt k = G.nonSlackNode m' then f h.choose else 0) = f m := by
  split_ifs with h
  · rw [G.nonSlackNode.injective (h.choose_spec.symm.trans hm)]
  · exact (h ⟨m, hm⟩).elim

/-- Density component right-hand side of the total density-pressure ODE at non-slack node `j`. -/
noncomputable def totalDensityPressureRhsRho (G : GasNetwork) (ctrl : NetworkControls G.edgeCount)
    (pSlack : Fin G.slackCount → ℝ) (d ρ p : Fin G.nonSlackCount → ℝ)
    (j : Fin G.nonSlackCount) : ℝ :=
  ((((signedNonSlackIncidence G)ᵀ * areaDiag G) *ᵥ
      fluxVec G (weightedNonSlackPos G ctrl *ᵥ ρ)
        (weightedSlackIncidence G ctrl *ᵥ pSlack +
          weightedNonSlackIncidence G ctrl *ᵥ p)) j - d j) /
    massMatrix G ctrl j j

/-- Unfolding formula for `totalDensityPressureRhsRho`. -/
theorem totalDensityPressureRhsRho_def (G : GasNetwork) (ctrl : NetworkControls G.edgeCount)
    (pSlack : Fin G.slackCount → ℝ) (d ρ p : Fin G.nonSlackCount → ℝ)
    (j : Fin G.nonSlackCount) :
    totalDensityPressureRhsRho G ctrl pSlack d ρ p j =
      ((((signedNonSlackIncidence G)ᵀ * areaDiag G) *ᵥ
          fluxVec G (weightedNonSlackPos G ctrl *ᵥ ρ)
            (weightedSlackIncidence G ctrl *ᵥ pSlack +
              weightedNonSlackIncidence G ctrl *ᵥ p)) j - d j) /
        massMatrix G ctrl j j := rfl

/-- Pressure component right-hand side of the total density-pressure ODE `(20)-(21)` at
non-slack node `j`. -/
noncomputable def totalDensityPressureRhsP (G : GasNetwork) (ctrl : NetworkControls G.edgeCount)
    (pSlack aSq : Fin G.slackCount → ℝ) (bSq : Fin G.injCount → ℝ)
    (d ρ p : Fin G.nonSlackCount → ℝ) (j : Fin G.nonSlackCount) : ℝ :=
  ((((signedNonSlackIncidence G)ᵀ * areaDiag G) *ᵥ
      (fun k ↦ (absMat (signedSlackNeg G) *ᵥ aSq +
          absMat (signedNonSlackNeg G) *ᵥ (fun m ↦ p m / ρ m)) k *
        fluxVec G (weightedNonSlackPos G ctrl *ᵥ ρ)
          (weightedSlackIncidence G ctrl *ᵥ pSlack +
            weightedNonSlackIncidence G ctrl *ᵥ p) k)) j -
    (injProjMat G *ᵥ bSq + withdrawProjMat G *ᵥ (fun m ↦ p m / ρ m)) j * d j) /
    massMatrix G ctrl j j

/-- Unfolding formula for `totalDensityPressureRhsP`. -/
theorem totalDensityPressureRhsP_def (G : GasNetwork) (ctrl : NetworkControls G.edgeCount)
    (pSlack aSq : Fin G.slackCount → ℝ) (bSq : Fin G.injCount → ℝ)
    (d ρ p : Fin G.nonSlackCount → ℝ) (j : Fin G.nonSlackCount) :
    totalDensityPressureRhsP G ctrl pSlack aSq bSq d ρ p j =
      ((((signedNonSlackIncidence G)ᵀ * areaDiag G) *ᵥ
          (fun k ↦ (absMat (signedSlackNeg G) *ᵥ aSq +
              absMat (signedNonSlackNeg G) *ᵥ (fun m ↦ p m / ρ m)) k *
            fluxVec G (weightedNonSlackPos G ctrl *ᵥ ρ)
              (weightedSlackIncidence G ctrl *ᵥ pSlack +
                weightedNonSlackIncidence G ctrl *ᵥ p) k)) j -
        (injProjMat G *ᵥ bSq + withdrawProjMat G *ᵥ (fun m ↦ p m / ρ m)) j * d j) /
        massMatrix G ctrl j j := rfl

/-- Positive-flow evaluation of `fluxVec` for the total density-pressure ODE `(20)-(21)`. -/
theorem fluxVec_rho_posFlow_apply {G : GasNetwork} (hNoSlack : G.NoIncomingToSlack)
    (ctrl : NetworkControls G.edgeCount) (pSlack : Fin G.slackCount → ℝ)
    {ρ p : Fin G.nonSlackCount → ℝ} {k : Fin G.edgeCount} {j : Fin G.nonSlackCount}
    (htgt : G.tgt k = G.nonSlackNode j) (hρj : 0 < ρ j)
    (hflow : edgeOverPressure G ctrl p k < edgeUnderPressure G ctrl pSlack p k) :
    fluxVec G (weightedNonSlackPos G ctrl *ᵥ ρ)
        (weightedSlackIncidence G ctrl *ᵥ pSlack + weightedNonSlackIncidence G ctrl *ᵥ p) k =
      (G.pipe k).hydraulicFactor *
        Real.sqrt (ctrl.muOver k * ρ j *
          (edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j)) := by
  have hμo : 0 < ctrl.muOver k := by linarith [ctrl.one_le_muOver k]
  have hz : (weightedSlackIncidence G ctrl *ᵥ pSlack + weightedNonSlackIncidence G ctrl *ᵥ p) k =
      -(edgeUnderPressure G ctrl pSlack p k - edgeOverPressure G ctrl p k) :=
    weightedInc_pressure_diff hNoSlack ctrl pSlack p k
  have hz_neg : -(edgeUnderPressure G ctrl pSlack p k - edgeOverPressure G ctrl p k) < 0 :=
    neg_neg_of_pos (sub_pos.mpr hflow)
  have hy : (weightedNonSlackPos G ctrl *ᵥ ρ) k = ctrl.muOver k * ρ j := by
    rw [← edgeOverPressure_def, edgeOverPressure_apply_nonSlack G ctrl ρ htgt]
  rw [fluxVec_apply, fluxElim_def, hz, hy, Real.sign_of_neg hz_neg, neg_neg, one_mul,
    edgeOverPressure_apply_nonSlack G ctrl p htgt]
  have hdiff_pos : 0 < edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j := by
    rw [edgeOverPressure_apply_nonSlack G ctrl p htgt] at hflow; exact sub_pos.mpr hflow
  have hprod_neg : ctrl.muOver k * ρ j *
      -(edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hμo hρj) (neg_neg_of_pos hdiff_pos)
  rw [abs_of_neg hprod_neg]; congr 2; ring

/-- Exact positive-flow expansion of `totalDensityPressureRhsRho` on an all-injection network. -/
theorem totalDensityPressureRhsRho_posFlow_eq {G : GasNetwork} (hNoSlack : G.NoIncomingToSlack)
    (hW : G.withdrawCount = 0) (ctrl : NetworkControls G.edgeCount)
    (pSlack : Fin G.slackCount → ℝ) (q : Fin G.injCount → ℝ)
    (ρ p : Fin G.nonSlackCount → ℝ) (hρ : ∀ m, 0 < ρ m)
    (hflow : ∀ k, edgeOverPressure G ctrl p k < edgeUnderPressure G ctrl pSlack p k)
    (j : Fin G.nonSlackCount) :
    let i_q : Fin G.injCount :=
      ⟨j.val, by have hj : j.val < G.injCount + G.withdrawCount := j.isLt; omega⟩
    totalDensityPressureRhsRho G ctrl pSlack
        (netDemandVec G q (fun w ↦ (hW ▸ w).elim0)) ρ p j =
      ((∑ k ∈ G.inEdges (G.nonSlackNode j),
          (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
          Real.sqrt (ctrl.muOver k * ρ j *
            (edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j))) -
        (∑ k ∈ G.outEdges (G.nonSlackNode j),
          (if h : ∃ i, G.tgt k = G.nonSlackNode i then
            let i := h.choose
            (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
              Real.sqrt (ctrl.muOver k * ρ i * (ctrl.muUnder k * p j - ctrl.muOver k * p i))
          else 0)) + q i_q) / massMatrix G ctrl j j := by
  intro i_q
  have hi_eq : G.injNonSlackNode i_q = j := Fin.ext rfl
  rw [totalDensityPressureRhsRho_def, signedNonSlackIncidence_transpose_area_mulVec]
  have hsum_in : (∑ k ∈ G.inEdges (G.nonSlackNode j), (G.pipe k).crossSectionArea *
      fluxVec G (weightedNonSlackPos G ctrl *ᵥ ρ)
        (weightedSlackIncidence G ctrl *ᵥ pSlack +
          weightedNonSlackIncidence G ctrl *ᵥ p) k) =
      ∑ k ∈ G.inEdges (G.nonSlackNode j),
        (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
        Real.sqrt (ctrl.muOver k * ρ j *
          (edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [fluxVec_rho_posFlow_apply hNoSlack ctrl pSlack (G.mem_inEdges.mp hk) (hρ j) (hflow k)]
    ring
  have hsum_out : (∑ k ∈ G.outEdges (G.nonSlackNode j), (G.pipe k).crossSectionArea *
      fluxVec G (weightedNonSlackPos G ctrl *ᵥ ρ)
        (weightedSlackIncidence G ctrl *ᵥ pSlack +
          weightedNonSlackIncidence G ctrl *ᵥ p) k) =
      ∑ k ∈ G.outEdges (G.nonSlackNode j),
        (if h : ∃ i, G.tgt k = G.nonSlackNode i then
          let i := h.choose
          (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
            Real.sqrt (ctrl.muOver k * ρ i * (ctrl.muUnder k * p j - ctrl.muOver k * p i))
        else 0) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨i, hi⟩ := edge_tgt_nonSlack hNoSlack k
    rw [dite_tgt_nonSlack_eq hi (fun m ↦
      (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
        Real.sqrt (ctrl.muOver k * ρ m * (ctrl.muUnder k * p j - ctrl.muOver k * p m)))]
    rw [fluxVec_rho_posFlow_apply hNoSlack ctrl pSlack hi (hρ i) (hflow k),
      edgeUnderPressure_apply_nonSlack G ctrl pSlack p (G.mem_outEdges.mp hk)]
    ring
  have hdem : netDemandVec G q (fun w ↦ (hW ▸ w).elim0) j = -q i_q := by
    rw [← hi_eq, netDemandVec_inj]
  rw [hsum_in, hsum_out, hdem, sub_neg_eq_add]

/-- Exact positive-flow expansion `(27)` (`main.tex:466-467`) of `totalDensityPressureRhsP`
on an all-injection network. -/
theorem totalDensityPressureRhsP_posFlow_eq {G : GasNetwork} (hNoSlack : G.NoIncomingToSlack)
    (hW : G.withdrawCount = 0) (ctrl : NetworkControls G.edgeCount)
    (pSlack aSq : Fin G.slackCount → ℝ) (bSq : Fin G.injCount → ℝ)
    (q : Fin G.injCount → ℝ) (ρ p : Fin G.nonSlackCount → ℝ) (hρ : ∀ m, 0 < ρ m)
    (hflow : ∀ k, edgeOverPressure G ctrl p k < edgeUnderPressure G ctrl pSlack p k)
    (j : Fin G.nonSlackCount) :
    let i_q : Fin G.injCount :=
      ⟨j.val, by have hj : j.val < G.injCount + G.withdrawCount := j.isLt; omega⟩
    totalDensityPressureRhsP G ctrl pSlack aSq bSq
        (netDemandVec G q (fun w ↦ (hW ▸ w).elim0)) ρ p j =
      ((∑ k ∈ G.inEdges (G.nonSlackNode j),
          (absMat (signedSlackNeg G) *ᵥ aSq +
            absMat (signedNonSlackNeg G) *ᵥ (fun m ↦ p m / ρ m)) k *
          (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
          Real.sqrt (ctrl.muOver k * ρ j *
            (edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j))) -
        (∑ k ∈ G.outEdges (G.nonSlackNode j),
          (if h : ∃ i, G.tgt k = G.nonSlackNode i then
            let i := h.choose
            (p j / ρ j) * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
              Real.sqrt (ctrl.muOver k * ρ i * (ctrl.muUnder k * p j - ctrl.muOver k * p i))
          else 0)) + bSq i_q * q i_q) / massMatrix G ctrl j j := by
  intro i_q
  have hi_eq : G.injNonSlackNode i_q = j := Fin.ext rfl
  rw [totalDensityPressureRhsP_def, signedNonSlackIncidence_transpose_area_mulVec]
  have hsum_in : (∑ k ∈ G.inEdges (G.nonSlackNode j), (G.pipe k).crossSectionArea *
      ((absMat (signedSlackNeg G) *ᵥ aSq +
          absMat (signedNonSlackNeg G) *ᵥ (fun m ↦ p m / ρ m)) k *
        fluxVec G (weightedNonSlackPos G ctrl *ᵥ ρ)
          (weightedSlackIncidence G ctrl *ᵥ pSlack +
            weightedNonSlackIncidence G ctrl *ᵥ p) k)) =
      ∑ k ∈ G.inEdges (G.nonSlackNode j),
        (absMat (signedSlackNeg G) *ᵥ aSq +
          absMat (signedNonSlackNeg G) *ᵥ (fun m ↦ p m / ρ m)) k *
        (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
        Real.sqrt (ctrl.muOver k * ρ j *
          (edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [fluxVec_rho_posFlow_apply hNoSlack ctrl pSlack (G.mem_inEdges.mp hk) (hρ j) (hflow k)]
    ring
  have hsum_out : (∑ k ∈ G.outEdges (G.nonSlackNode j), (G.pipe k).crossSectionArea *
      ((absMat (signedSlackNeg G) *ᵥ aSq +
          absMat (signedNonSlackNeg G) *ᵥ (fun m ↦ p m / ρ m)) k *
        fluxVec G (weightedNonSlackPos G ctrl *ᵥ ρ)
          (weightedSlackIncidence G ctrl *ᵥ pSlack +
            weightedNonSlackIncidence G ctrl *ᵥ p) k)) =
      ∑ k ∈ G.outEdges (G.nonSlackNode j),
        (if h : ∃ i, G.tgt k = G.nonSlackNode i then
          let i := h.choose
          (p j / ρ j) * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
            Real.sqrt (ctrl.muOver k * ρ i * (ctrl.muUnder k * p j - ctrl.muOver k * p i))
        else 0) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨i, hi⟩ := edge_tgt_nonSlack hNoSlack k
    rw [dite_tgt_nonSlack_eq hi (fun m ↦
      (p j / ρ j) * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
        Real.sqrt (ctrl.muOver k * ρ m * (ctrl.muUnder k * p j - ctrl.muOver k * p m)))]
    rw [inletVec_apply_nonSlack G aSq _ (G.mem_outEdges.mp hk),
      fluxVec_rho_posFlow_apply hNoSlack ctrl pSlack hi (hρ i) (hflow k),
      edgeUnderPressure_apply_nonSlack G ctrl pSlack p (G.mem_outEdges.mp hk)]
    ring
  have hdem : (injProjMat G *ᵥ bSq + withdrawProjMat G *ᵥ (fun m ↦ p m / ρ m)) j *
      netDemandVec G q (fun w ↦ (hW ▸ w).elim0) j = -(bSq i_q * q i_q) := by
    rw [← hi_eq, demandCoeff_apply_inj, netDemandVec_inj]; ring
  rw [hsum_in, hsum_out, hdem, sub_neg_eq_add]

/-- Componentwise `HasDerivAt` equal to `totalDensityPressureRhsRho` and
`totalDensityPressureRhsP` implies `IsTotalDensityPressureODE`. -/
theorem isTotalDensityPressureODE_of_hasDerivAt {G : GasNetwork} {T : ℝ}
    {ctrl : ℝ → NetworkControls G.edgeCount}
    {pSlack aSq : ℝ → Fin G.slackCount → ℝ} {bSq : ℝ → Fin G.injCount → ℝ}
    {d ρ p : ℝ → Fin G.nonSlackCount → ℝ}
    (hIn : ∀ j : Fin G.nonSlackCount, (G.inEdges (G.nonSlackNode j)).Nonempty)
    (hT : 0 < T) (hρPos : ∀ t ∈ Icc 0 T, ∀ j, 0 < ρ t j)
    (hρDeriv : ∀ t ∈ Icc 0 T, ∀ j,
      HasDerivAt (fun τ ↦ ρ τ j)
        (totalDensityPressureRhsRho G (ctrl t) (pSlack t) (d t) (ρ t) (p t) j) t)
    (hpDeriv : ∀ t ∈ Icc 0 T, ∀ j,
      HasDerivAt (fun τ ↦ p τ j)
        (totalDensityPressureRhsP G (ctrl t) (pSlack t) (aSq t) (bSq t) (d t) (ρ t) (p t) j) t) :
    IsTotalDensityPressureODE G T ctrl pSlack aSq bSq d ρ p := by
  refine ⟨hT, hρPos, fun t ht ↦ ⟨
    totalDensityPressureRhsRho G (ctrl t) (pSlack t) (d t) (ρ t) (p t),
    totalDensityPressureRhsP G (ctrl t) (pSlack t) (aSq t) (bSq t) (d t) (ρ t) (p t),
    hρDeriv t ht, hpDeriv t ht, ?_, ?_⟩⟩
  · ext j
    have hr := (massMatrix_diag_pos G (ctrl t) (hIn j)).ne'
    rw [massMatrix_mulVec_apply, totalDensityPressureRhsRho_def, mul_div_cancel₀ _ hr]
    rfl
  · ext j
    have hr := (massMatrix_diag_pos G (ctrl t) (hIn j)).ne'
    rw [massMatrix_mulVec_apply, totalDensityPressureRhsP_def, mul_div_cancel₀ _ hr]
    rfl

/-- **Proposition 2 negative off-diagonal Jacobian** (`main.tex:471`): whenever non-slack node
`j` has an incoming edge `k' : i' ↦ j` from another non-slack node `i'`, and pressures, densities,
and flows are positive, $\partial \dot{\bm{p}}_j / \partial \bm{\rho}_{i'} < 0$. -/
theorem hasDerivAt_totalDensityPressureRhsP_rho_in {G : GasNetwork} (hNoSlack : G.NoIncomingToSlack)
    (hIn : ∀ m : Fin G.nonSlackCount, (G.inEdges (G.nonSlackNode m)).Nonempty)
    (hW : G.withdrawCount = 0) (ctrl : NetworkControls G.edgeCount)
    (pSlack aSq : Fin G.slackCount → ℝ) (bSq : Fin G.injCount → ℝ)
    (q : Fin G.injCount → ℝ) (ρ p : Fin G.nonSlackCount → ℝ)
    (hρ : ∀ m, 0 < ρ m) (hp : ∀ m, 0 < p m)
    (hflow : ∀ k, edgeOverPressure G ctrl p k < edgeUnderPressure G ctrl pSlack p k)
    {i' j : Fin G.nonSlackCount} (hk' : ∃ k' ∈ G.inEdges (G.nonSlackNode j),
      G.src k' = G.nonSlackNode i') :
    ∃ d_ji : ℝ, d_ji < 0 ∧
      HasDerivAt (fun x ↦ totalDensityPressureRhsP G ctrl pSlack aSq bSq
        (netDemandVec G q (fun w ↦ (hW ▸ w).elim0)) (Function.update ρ i' x) p j) d_ji (ρ i') := by
  have hij : i' ≠ j := by
    obtain ⟨k', hk'In, hk'Src⟩ := hk'
    exact fun h ↦ G.noSelfLoop k' (hk'Src.trans (congrArg G.nonSlackNode h |>.trans
      (G.mem_inEdges.mp hk'In).symm))
  have hUpdate_nbhd : ∀ᶠ x in 𝓝 (ρ i'), ∀ m, 0 < Function.update ρ i' x m :=
    Filter.eventually_all.mpr fun m ↦ by
      by_cases hm : m = i'
      · subst hm; simp only [Function.update_self]
        exact (isOpen_Ioi (a := (0 : ℝ))).mem_nhds (hρ m)
      · simp only [Function.update_of_ne hm]; exact Filter.Eventually.of_forall fun _ ↦ hρ m
  let fIn : Fin G.edgeCount → ℝ → ℝ := fun k x ↦
    if G.src k = G.nonSlackNode i' then
      (p i' / x) * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
        Real.sqrt (ctrl.muOver k * ρ j *
          (edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j))
    else
      (absMat (signedSlackNeg G) *ᵥ aSq +
          absMat (signedNonSlackNeg G) *ᵥ (fun m ↦ p m / ρ m)) k *
        (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
        Real.sqrt (ctrl.muOver k * ρ j *
          (edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j))
  let fOut : Fin G.edgeCount → ℝ → ℝ := fun k x ↦
    if G.tgt k = G.nonSlackNode i' then
      (p j / ρ j) * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
        Real.sqrt (ctrl.muOver k * x * (ctrl.muUnder k * p j - ctrl.muOver k * p i'))
    else if h : ∃ m, G.tgt k = G.nonSlackNode m then
      let m := h.choose
      (p j / ρ j) * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
        Real.sqrt (ctrl.muOver k * ρ m * (ctrl.muUnder k * p j - ctrl.muOver k * p m))
    else 0
  let dIn : Fin G.edgeCount → ℝ := fun k ↦
    if G.src k = G.nonSlackNode i' then
      -((p i' / ρ i' ^ 2) * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
        Real.sqrt (ctrl.muOver k * ρ j *
          (edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j)))
    else 0
  let dOut : Fin G.edgeCount → ℝ := fun k ↦
    if G.tgt k = G.nonSlackNode i' then
      -((p j / ρ j) * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
        (ctrl.muOver k * (ctrl.muUnder k * p j - ctrl.muOver k * p i') /
          (2 * Real.sqrt (ctrl.muOver k * ρ i' * (ctrl.muUnder k * p j - ctrl.muOver k * p i')))))
    else 0
  have hIn_deriv : ∀ k ∈ G.inEdges (G.nonSlackNode j),
      HasDerivAt (fIn k) (dIn k) (ρ i') ∧ dIn k ≤ 0 ∧
      (G.src k = G.nonSlackNode i' → dIn k < 0) := fun k hk ↦ by
    dsimp only [fIn, dIn]
    by_cases hsrc : G.src k = G.nonSlackNode i'
    · simp only [hsrc, ↓reduceIte]
      have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(ρ i' ^ 2)⁻¹) (ρ i') :=
        hasDerivAt_inv (hρ i').ne'
      set C := p i' * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
        Real.sqrt (ctrl.muOver k * ρ j *
          (edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j))
      have hd := hinv.const_mul C
      have hfn : (fun x ↦ C * x⁻¹) = fun x ↦ (p i' / x) * (G.pipe k).crossSectionArea *
            (G.pipe k).hydraulicFactor * Real.sqrt (ctrl.muOver k * ρ j *
              (edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j)) :=
        funext fun x ↦ by dsimp only [C]; ring
      have hd_eq : C * -(ρ i' ^ 2)⁻¹ =
          -((p i' / ρ i' ^ 2) * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
            Real.sqrt (ctrl.muOver k * ρ j *
              (edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j))) := by
        dsimp only [C]; ring
      rw [hfn, hd_eq] at hd
      have hfl := hflow k
      rw [edgeOverPressure_apply_nonSlack G ctrl p (G.mem_inEdges.mp hk)] at hfl
      have hpos : 0 < (p i' / ρ i' ^ 2) * (G.pipe k).crossSectionArea *
          (G.pipe k).hydraulicFactor * Real.sqrt (ctrl.muOver k * ρ j *
            (edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j)) := by
        refine mul_pos (mul_pos (mul_pos (div_pos (hp i') (sq_pos_of_pos (hρ i')))
          (G.pipe k).crossSectionArea_pos) (G.pipe k).hydraulicFactor_pos)
          (Real.sqrt_pos.mpr (mul_pos (mul_pos (by linarith [ctrl.one_le_muOver k]) (hρ j))
            (sub_pos.mpr hfl)))
      exact ⟨hd, (neg_lt_zero.mpr hpos).le, fun _ ↦ neg_lt_zero.mpr hpos⟩
    · simp only [hsrc, ↓reduceIte]
      exact ⟨hasDerivAt_const _ _, le_rfl, fun h ↦ False.elim h⟩
  have hOut_deriv : ∀ k ∈ G.outEdges (G.nonSlackNode j),
      HasDerivAt (fun x ↦ -fOut k x) (dOut k) (ρ i') ∧ dOut k ≤ 0 := fun k hk ↦ by
    dsimp only [fOut, dOut]
    by_cases htgt : G.tgt k = G.nonSlackNode i'
    · simp only [htgt, ↓reduceIte]
      have hfl := hflow k
      rw [edgeOverPressure_apply_nonSlack G ctrl p htgt,
        edgeUnderPressure_apply_nonSlack G ctrl pSlack p (G.mem_outEdges.mp hk)] at hfl
      have hμo : 0 < ctrl.muOver k := by linarith [ctrl.one_le_muOver k]
      have harg_pos : 0 < ctrl.muOver k * ρ i' * (ctrl.muUnder k * p j - ctrl.muOver k * p i') :=
        mul_pos (mul_pos hμo (hρ i')) (sub_pos.mpr hfl)
      have harg_d : HasDerivAt
          (fun x ↦ ctrl.muOver k * x * (ctrl.muUnder k * p j - ctrl.muOver k * p i'))
          (ctrl.muOver k * (ctrl.muUnder k * p j - ctrl.muOver k * p i')) (ρ i') := by
        simpa using ((hasDerivAt_id' (ρ i')).const_mul (ctrl.muOver k)).mul_const _
      set K := (p j / ρ j) * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor
      have hsqrt := ((Real.hasDerivAt_sqrt harg_pos.ne').comp (ρ i') harg_d).const_mul (-K)
      dsimp only [Function.comp_def] at hsqrt
      have hfn : (fun x ↦ (-K) * Real.sqrt
          (ctrl.muOver k * x * (ctrl.muUnder k * p j - ctrl.muOver k * p i'))) =
          fun x ↦ -(K * Real.sqrt
            (ctrl.muOver k * x * (ctrl.muUnder k * p j - ctrl.muOver k * p i'))) :=
        funext fun x ↦ neg_mul _ _
      have hd_eq : (-K) * ((1 / (2 * Real.sqrt (ctrl.muOver k * ρ i' *
            (ctrl.muUnder k * p j - ctrl.muOver k * p i')))) *
            (ctrl.muOver k * (ctrl.muUnder k * p j - ctrl.muOver k * p i'))) =
          -(K * (ctrl.muOver k * (ctrl.muUnder k * p j - ctrl.muOver k * p i') /
            (2 * Real.sqrt (ctrl.muOver k * ρ i' *
              (ctrl.muUnder k * p j - ctrl.muOver k * p i'))))) := by
        ring
      rw [hfn, hd_eq] at hsqrt
      refine ⟨hsqrt, ?_⟩
      rw [neg_nonpos]
      exact mul_nonneg (mul_nonneg (mul_nonneg (div_pos (hp j) (hρ j)).le
        (G.pipe k).crossSectionArea_pos.le) (G.pipe k).hydraulicFactor_pos.le)
        (div_nonneg (mul_nonneg hμo.le (sub_pos.mpr hfl).le)
          (mul_nonneg zero_le_two (Real.sqrt_nonneg _)))
    · simp only [htgt, ↓reduceIte]; exact ⟨hasDerivAt_const _ _, le_rfl⟩
  let i_q : Fin G.injCount :=
    ⟨j.val, by have hj : j.val < G.injCount + G.withdrawCount := j.isLt; omega⟩
  have hRHS_eq : ∀ᶠ x in 𝓝 (ρ i'),
      totalDensityPressureRhsP G ctrl pSlack aSq bSq
          (netDemandVec G q (fun w ↦ (hW ▸ w).elim0)) (Function.update ρ i' x) p j =
        ((∑ k ∈ G.inEdges (G.nonSlackNode j), fIn k x) +
          (∑ k ∈ G.outEdges (G.nonSlackNode j), -fOut k x) + bSq i_q * q i_q) /
          massMatrix G ctrl j j := by
    refine hUpdate_nbhd.mono fun x hx_pos ↦ ?_
    rw [totalDensityPressureRhsP_posFlow_eq hNoSlack hW ctrl pSlack aSq bSq q
      (Function.update ρ i' x) p hx_pos hflow j]
    congr 1; congr 1
    · rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hupj : Function.update ρ i' x j = ρ j := Function.update_of_ne hij.symm _ _
        dsimp only [fIn]
        by_cases hsrc : G.src k = G.nonSlackNode i'
        · simp only [hsrc, ↓reduceIte, hupj, inletVec_apply_nonSlack G aSq _ hsrc,
            Function.update_self]
        · simp only [hsrc, ↓reduceIte, hupj]
          rcases G.eq_slackNode_or_nonSlackNode (G.src k) with ⟨s, hs⟩ | ⟨m, hm⟩
          · simp only [inletVec_apply_slack G aSq _ hs.symm]
          · have hmi : m ≠ i' := fun h ↦ hsrc (hm.symm.trans (congrArg G.nonSlackNode h))
            simp only [inletVec_apply_nonSlack G aSq _ hm.symm, Function.update_of_ne hmi]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hupj : Function.update ρ i' x j = ρ j := Function.update_of_ne hij.symm _ _
        obtain ⟨m, hm⟩ := edge_tgt_nonSlack hNoSlack k
        congr 1
        dsimp only
        rw [dite_tgt_nonSlack_eq hm (fun m' ↦
          (p j / Function.update ρ i' x j) * (G.pipe k).crossSectionArea *
            (G.pipe k).hydraulicFactor * Real.sqrt (ctrl.muOver k * Function.update ρ i' x m' *
              (ctrl.muUnder k * p j - ctrl.muOver k * p m')))]
        dsimp only [fOut]
        by_cases htg : G.tgt k = G.nonSlackNode i'
        · have hmi : m = i' := G.nonSlackNode.injective (hm.symm.trans htg)
          simp only [htg, ↓reduceIte, hmi, Function.update_self, hupj]
        · have hmi : m ≠ i' := fun h ↦ htg (hm.trans (congrArg G.nonSlackNode h))
          simp only [htg, ↓reduceIte, hupj]
          rw [dite_tgt_nonSlack_eq hm (fun m' ↦
            (p j / ρ j) * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
              Real.sqrt (ctrl.muOver k * ρ m' * (ctrl.muUnder k * p j - ctrl.muOver k * p m'))),
            Function.update_of_ne hmi]
  have hr_pos := massMatrix_diag_pos G ctrl (hIn j)
  have hsum_deriv : HasDerivAt
      (fun x ↦ ((∑ k ∈ G.inEdges (G.nonSlackNode j), fIn k x) +
        (∑ k ∈ G.outEdges (G.nonSlackNode j), -fOut k x) + bSq i_q * q i_q) /
        massMatrix G ctrl j j)
      (((∑ k ∈ G.inEdges (G.nonSlackNode j), dIn k) +
        (∑ k ∈ G.outEdges (G.nonSlackNode j), dOut k)) / massMatrix G ctrl j j) (ρ i') := by
    have h1 := HasDerivAt.fun_sum (fun k hk ↦ (hIn_deriv k hk).1)
    have h2 := HasDerivAt.fun_sum (fun k hk ↦ (hOut_deriv k hk).1)
    exact ((h1.add h2).add_const (bSq i_q * q i_q)).div_const (massMatrix G ctrl j j)
  obtain ⟨k', hk'In, hk'Src⟩ := hk'
  have hIn_neg : ∑ k ∈ G.inEdges (G.nonSlackNode j), dIn k < 0 := by
    have hmem : dIn k' < 0 := (hIn_deriv k' hk'In).2.2 hk'Src
    have hsplit : ∑ k ∈ G.inEdges (G.nonSlackNode j), dIn k =
        dIn k' + ∑ k ∈ (G.inEdges (G.nonSlackNode j)).erase k', dIn k :=
      (Finset.add_sum_erase _ _ hk'In).symm
    rw [hsplit]
    exact add_lt_of_lt_of_nonpos hmem (Finset.sum_nonpos fun k hk ↦
      (hIn_deriv k (Finset.mem_of_mem_erase hk)).2.1)
  have hOut_le : ∑ k ∈ G.outEdges (G.nonSlackNode j), dOut k ≤ 0 :=
    Finset.sum_nonpos fun k hk ↦ (hOut_deriv k hk).2
  exact ⟨_, div_neg_of_neg_of_pos (add_lt_of_lt_of_nonpos hIn_neg hOut_le) hr_pos,
    hsum_deriv.congr_of_eventuallyEq hRHS_eq⟩

/-- Exact formula matching `main.tex:471` when `k' : i' ↦ j` is the sole edge between `i'` and `j`.
-/
theorem hasDerivAt_totalDensityPressureRhsP_rho_in_unique {G : GasNetwork}
    (hNoSlack : G.NoIncomingToSlack)
    (hIn : ∀ m : Fin G.nonSlackCount, (G.inEdges (G.nonSlackNode m)).Nonempty)
    (hW : G.withdrawCount = 0) (ctrl : NetworkControls G.edgeCount)
    (pSlack aSq : Fin G.slackCount → ℝ) (bSq : Fin G.injCount → ℝ)
    (q : Fin G.injCount → ℝ) (ρ p : Fin G.nonSlackCount → ℝ)
    (hρ : ∀ m, 0 < ρ m) (hp : ∀ m, 0 < p m)
    (hflow : ∀ k, edgeOverPressure G ctrl p k < edgeUnderPressure G ctrl pSlack p k)
    {i' j : Fin G.nonSlackCount} {k' : Fin G.edgeCount}
    (hk'In : k' ∈ G.inEdges (G.nonSlackNode j)) (hk'Src : G.src k' = G.nonSlackNode i')
    (hUniqIn : ∀ k ∈ G.inEdges (G.nonSlackNode j), G.src k = G.nonSlackNode i' → k = k')
    (hNoRev : ∀ k ∈ G.outEdges (G.nonSlackNode j), G.tgt k ≠ G.nonSlackNode i') :
    let d := -(((G.pipe k').crossSectionArea * (G.pipe k').hydraulicFactor /
        massMatrix G ctrl j j) * (p i' / ρ i' ^ 2) *
      Real.sqrt (ctrl.muOver k' * ρ j * (ctrl.muUnder k' * p i' - ctrl.muOver k' * p j)))
    HasDerivAt (fun x ↦ totalDensityPressureRhsP G ctrl pSlack aSq bSq
        (netDemandVec G q (fun w ↦ (hW ▸ w).elim0)) (Function.update ρ i' x) p j) d (ρ i') ∧
      d < 0 := by
  intro d
  obtain ⟨d', hd'_neg, hd'_deriv⟩ := hasDerivAt_totalDensityPressureRhsP_rho_in hNoSlack hIn hW ctrl
    pSlack aSq bSq q ρ p hρ hp hflow ⟨k', hk'In, hk'Src⟩
  have hUpdate_nbhd : ∀ᶠ x in 𝓝 (ρ i'), ∀ m, 0 < Function.update ρ i' x m :=
    Filter.eventually_all.mpr fun m ↦ by
      by_cases hm : m = i'
      · subst hm; simp only [Function.update_self]
        exact (isOpen_Ioi (a := (0 : ℝ))).mem_nhds (hρ m)
      · simp only [Function.update_of_ne hm]; exact Filter.Eventually.of_forall fun _ ↦ hρ m
  have hij : i' ≠ j := fun h ↦ G.noSelfLoop k' (hk'Src.trans (congrArg G.nonSlackNode h |>.trans
    (G.mem_inEdges.mp hk'In).symm))
  let cOther : ℝ := totalDensityPressureRhsP G ctrl pSlack aSq bSq
      (netDemandVec G q (fun w ↦ (hW ▸ w).elim0)) ρ p j -
    ((p i' / ρ i') * (G.pipe k').crossSectionArea * (G.pipe k').hydraulicFactor *
      Real.sqrt (ctrl.muOver k' * ρ j * (ctrl.muUnder k' * p i' - ctrl.muOver k' * p j))) /
      massMatrix G ctrl j j
  have hEq : ∀ᶠ x in 𝓝 (ρ i'),
      totalDensityPressureRhsP G ctrl pSlack aSq bSq
          (netDemandVec G q (fun w ↦ (hW ▸ w).elim0)) (Function.update ρ i' x) p j =
        cOther + ((p i' / x) * (G.pipe k').crossSectionArea * (G.pipe k').hydraulicFactor *
          Real.sqrt (ctrl.muOver k' * ρ j * (ctrl.muUnder k' * p i' - ctrl.muOver k' * p j))) /
            massMatrix G ctrl j j := by
    refine hUpdate_nbhd.mono fun x hx_pos ↦ ?_
    dsimp only [cOther]
    rw [totalDensityPressureRhsP_posFlow_eq hNoSlack hW ctrl pSlack aSq bSq q
        (Function.update ρ i' x) p hx_pos hflow j,
      totalDensityPressureRhsP_posFlow_eq hNoSlack hW ctrl pSlack aSq bSq q
        ρ p hρ hflow j]
    have hIn_diff :
        (∑ k ∈ G.inEdges (G.nonSlackNode j),
          (absMat (signedSlackNeg G) *ᵥ aSq +
            absMat (signedNonSlackNeg G) *ᵥ (fun m ↦ p m / Function.update ρ i' x m)) k *
          (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
          Real.sqrt (ctrl.muOver k * Function.update ρ i' x j *
            (edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j))) -
        (∑ k ∈ G.inEdges (G.nonSlackNode j),
          (absMat (signedSlackNeg G) *ᵥ aSq +
            absMat (signedNonSlackNeg G) *ᵥ (fun m ↦ p m / ρ m)) k *
          (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
          Real.sqrt (ctrl.muOver k * ρ j *
            (edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j))) =
        ((p i' / x) * (G.pipe k').crossSectionArea * (G.pipe k').hydraulicFactor *
          Real.sqrt (ctrl.muOver k' * ρ j * (ctrl.muUnder k' * p i' - ctrl.muOver k' * p j))) -
        ((p i' / ρ i') * (G.pipe k').crossSectionArea * (G.pipe k').hydraulicFactor *
          Real.sqrt (ctrl.muOver k' * ρ j * (ctrl.muUnder k' * p i' - ctrl.muOver k' * p j))) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k']
      · rw [inletVec_apply_nonSlack G aSq _ hk'Src, inletVec_apply_nonSlack G aSq _ hk'Src,
          Function.update_self, Function.update_of_ne hij.symm,
          edgeUnderPressure_apply_nonSlack G ctrl pSlack p hk'Src]
      · intro k hk hkk'
        have hupj : Function.update ρ i' x j = ρ j := Function.update_of_ne hij.symm _ _
        rw [hupj]
        rcases G.eq_slackNode_or_nonSlackNode (G.src k) with ⟨s, hs⟩ | ⟨m, hm⟩
        · simp only [inletVec_apply_slack G aSq _ hs.symm, sub_self]
        · have hmi : m ≠ i' :=
            fun h ↦ hkk' (hUniqIn k hk (hm.symm.trans (congrArg G.nonSlackNode h)))
          simp only [inletVec_apply_nonSlack G aSq _ hm.symm, Function.update_of_ne hmi, sub_self]
      · intro h; exact (h hk'In).elim
    have hOut_eq :
        (∑ k ∈ G.outEdges (G.nonSlackNode j),
          (if h : ∃ i, G.tgt k = G.nonSlackNode i then
            let i := h.choose
            (p j / Function.update ρ i' x j) * (G.pipe k).crossSectionArea *
              (G.pipe k).hydraulicFactor *
              Real.sqrt (ctrl.muOver k * Function.update ρ i' x i *
                (ctrl.muUnder k * p j - ctrl.muOver k * p i))
          else 0)) =
        (∑ k ∈ G.outEdges (G.nonSlackNode j),
          (if h : ∃ i, G.tgt k = G.nonSlackNode i then
            let i := h.choose
            (p j / ρ j) * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
              Real.sqrt (ctrl.muOver k * ρ i * (ctrl.muUnder k * p j - ctrl.muOver k * p i))
          else 0)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨m, hm⟩ := edge_tgt_nonSlack hNoSlack k
      have hmi : m ≠ i' := fun h ↦ hNoRev k hk (hm.trans (congrArg G.nonSlackNode h))
      rw [dite_tgt_nonSlack_eq hm (fun m' ↦
          (p j / Function.update ρ i' x j) * (G.pipe k).crossSectionArea *
            (G.pipe k).hydraulicFactor * Real.sqrt (ctrl.muOver k * Function.update ρ i' x m' *
              (ctrl.muUnder k * p j - ctrl.muOver k * p m'))),
        dite_tgt_nonSlack_eq hm (fun m' ↦
          (p j / ρ j) * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor *
            Real.sqrt (ctrl.muOver k * ρ m' * (ctrl.muUnder k * p j - ctrl.muOver k * p m'))),
        Function.update_of_ne hij.symm, Function.update_of_ne hmi]
    rw [hOut_eq]
    linear_combination hIn_diff / massMatrix G ctrl j j
  have hD_simple : HasDerivAt
      (fun x ↦ cOther + ((p i' / x) * (G.pipe k').crossSectionArea * (G.pipe k').hydraulicFactor *
        Real.sqrt (ctrl.muOver k' * ρ j * (ctrl.muUnder k' * p i' - ctrl.muOver k' * p j))) /
          massMatrix G ctrl j j) d (ρ i') := by
    have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(ρ i' ^ 2)⁻¹) (ρ i') :=
      hasDerivAt_inv (hρ i').ne'
    set C := p i' * (G.pipe k').crossSectionArea * (G.pipe k').hydraulicFactor *
      Real.sqrt (ctrl.muOver k' * ρ j * (ctrl.muUnder k' * p i' - ctrl.muOver k' * p j)) /
        massMatrix G ctrl j j
    have hres := (hinv.const_mul C).const_add cOther
    have hfn : (fun x ↦ cOther + C * x⁻¹) = fun x ↦
        cOther + ((p i' / x) * (G.pipe k').crossSectionArea * (G.pipe k').hydraulicFactor *
          Real.sqrt (ctrl.muOver k' * ρ j * (ctrl.muUnder k' * p i' - ctrl.muOver k' * p j))) /
            massMatrix G ctrl j j := funext fun x ↦ by dsimp only [C]; ring
    have hd_eq : C * -(ρ i' ^ 2)⁻¹ = d := by dsimp only [C, d]; ring
    rwa [hfn, hd_eq] at hres
  have hD_rhs := hD_simple.congr_of_eventuallyEq hEq
  have hd_eq : d = d' := hD_rhs.unique hd'_deriv
  exact ⟨hD_rhs, hd_eq ▸ hd'_neg⟩

end HeterogeneousMonotonicity

end Papers.arxiv_2303_17692
