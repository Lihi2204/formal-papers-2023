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

public import Papers.arxiv_2303_17692.EquivalentSystems
public import PaperLib.Analysis.ODE.MonotoneControl

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Monotone Control Characterization and Isolated-Pressure Jacobians (Section 5.1)

Formalization of Theorem 1 and the Jacobian analysis of Section 5.1 (`arXiv:2303.17692`,
, ):

1. **Theorem 1**: Angeli–Sontag / Hirsch–Smith characterization
   `monotoneControl_iff_ae_metzler_nonneg` via `ODE.isMonotoneControl_iff_ae_metzler_nonneg`.
2. **Isolated-pressure RHS expansion & Jacobians**:
   edge under/over pressure maps (`edgeUnderPressure`, `edgeOverPressure`), positive-flow
   expansion (`isolatedPressureRhs_posFlow_eq`), single-edge and full state/input off-diagonal
   and disturbance Jacobian derivatives establishing the Metzler and entrywise nonnegative
   properties for `IsIsolatedPressureODE`.

## Main declarations

- `monotoneControl_iff_ae_metzler_nonneg`: Theorem 1 on convex domains with nonempty interiors.
- `edgeUnderPressure`, `edgeOverPressure`, `edgeUnderPressure_apply_slack`,
  `edgeUnderPressure_apply_nonSlack`, `edgeOverPressure_apply_nonSlack`, `edge_tgt_nonSlack`,
  `weightedInc_pressure_diff`, `fluxVec_posFlow_apply`, `isolatedPressureRhs`,
  `isolatedPressureRhs_def`, `isolatedPressureODE_hasDerivAt`, `isolatedPressureRhs_posFlow_eq`.
- `hasDerivAt_isolatedPressureRhs_outEdge`, `hasDerivAt_isolatedPressureRhs_inEdge`,
  `hasDerivAt_isolatedPressureRhs_p_offDiag`, `hasDerivAt_isolatedPressureRhs_q`,
  `hasDerivAt_isolatedPressureRhs_pSlack`.

## Source correspondence

- `main.tex` (,
  , , lines 405–448).

## Formalization Notes

- `main.tex` lines 428 and 461 reverse the injection ordering hypothesis to $\bm{q}_1 \ge \bm{q}_2$;
  Section 5.1 comparison theorems using the corrected ordering `q₁ ≤ q₂` are in
  `HomogeneousComparison.lean`, and counterexamples are in `MonotonicityWitness.lean`.
-/

@[expose] public section

open Set MeasureTheory PaperLib PaperLib.PipeFlow
open scoped Topology BigOperators Matrix NNReal

namespace Papers.arxiv_2303_17692

/-! ### 1. Monotone Control Characterization (Theorem 1) -/

section Theorem1

/-- **Theorem 1**: a Lipschitz control
system $\dot{x} = g(x, u, d)$ on convex domains `X, U, D` with nonempty interiors is monotone over
`[0, T]` iff `∂g/∂x` is Metzler and `∂g/∂d` is entrywise nonnegative almost everywhere on
`X ×ˢ U ×ˢ D`. -/
theorem monotoneControl_iff_ae_metzler_nonneg {ι μ κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype μ] [Fintype κ] [DecidableEq κ]
    {X : Set (EuclideanSpace ℝ ι)} {U : Set (EuclideanSpace ℝ μ)} {D : Set (EuclideanSpace ℝ κ)}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ μ → EuclideanSpace ℝ κ → EuclideanSpace ℝ ι}
    {K : ℝ≥0} {T : ℝ} (hT : 0 < T)
    (hX_conv : Convex ℝ X) (hX_int : (interior X).Nonempty)
    (hU_conv : Convex ℝ U) (hU_int : (interior U).Nonempty)
    (hD_conv : Convex ℝ D) (hD_int : (interior D).Nonempty)
    (hg_lip : LipschitzOnWith K
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ μ × EuclideanSpace ℝ κ ↦
        g p.1 p.2.1 p.2.2) (X ×ˢ U ×ˢ D)) :
    ODE.IsMonotoneControl g X U D T ↔
      ∀ᵐ p ∂(volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ μ × EuclideanSpace ℝ κ)),
        p ∈ X ×ˢ U ×ˢ D →
          (ODE.stateJacobian g p.1 p.2.1 p.2.2).IsMetzler ∧
            (ODE.inputJacobian g p.1 p.2.1 p.2.2).IsEntrywiseNonneg :=
  ODE.isMonotoneControl_iff_ae_metzler_nonneg hT hX_conv hX_int hU_conv hU_int hD_conv hD_int hg_lip

end Theorem1

/-! ### 2. Isolated-Pressure RHS Expansion and Jacobians (Section 5.1) -/

section IsolatedPressureJacobians

/-- Edge inlet pressure $\underline{\mu}_k \bm{p}_{\mathrm{src}(k)}$ for edge `k`. -/
def edgeUnderPressure (G : GasNetwork) (ctrl : NetworkControls G.edgeCount)
    (pSlack : Fin G.slackCount → ℝ) (p : Fin G.nonSlackCount → ℝ) (k : Fin G.edgeCount) : ℝ :=
  ctrl.muUnder k * (absMat (signedSlackNeg G) *ᵥ pSlack + absMat (signedNonSlackNeg G) *ᵥ p) k

/-- Unfolding formula for `edgeUnderPressure`. -/
theorem edgeUnderPressure_def (G : GasNetwork) (ctrl : NetworkControls G.edgeCount)
    (pSlack : Fin G.slackCount → ℝ) (p : Fin G.nonSlackCount → ℝ) (k : Fin G.edgeCount) :
    edgeUnderPressure G ctrl pSlack p k =
      ctrl.muUnder k *
        (absMat (signedSlackNeg G) *ᵥ pSlack + absMat (signedNonSlackNeg G) *ᵥ p) k := rfl

/-- Edge outlet pressure $\overline{\mu}_k \bm{p}_{\mathrm{tgt}(k)}$ for edge `k`. -/
def edgeOverPressure (G : GasNetwork) (ctrl : NetworkControls G.edgeCount)
    (p : Fin G.nonSlackCount → ℝ) (k : Fin G.edgeCount) : ℝ :=
  (weightedNonSlackPos G ctrl *ᵥ p) k

/-- Unfolding formula for `edgeOverPressure`. -/
theorem edgeOverPressure_def (G : GasNetwork) (ctrl : NetworkControls G.edgeCount)
    (p : Fin G.nonSlackCount → ℝ) (k : Fin G.edgeCount) :
    edgeOverPressure G ctrl p k = (weightedNonSlackPos G ctrl *ᵥ p) k := rfl

/-- Evaluation of `edgeUnderPressure` when edge `k` originates at slack node `i`. -/
theorem edgeUnderPressure_apply_slack (G : GasNetwork)
    (ctrl : NetworkControls G.edgeCount) (pSlack : Fin G.slackCount → ℝ)
    (p : Fin G.nonSlackCount → ℝ) {k : Fin G.edgeCount} {i : Fin G.slackCount}
    (hsrc : G.src k = G.slackNode i) :
    edgeUnderPressure G ctrl pSlack p k = ctrl.muUnder k * pSlack i := by
  rw [edgeUnderPressure, inletVec_apply_slack G pSlack p hsrc]

/-- Evaluation of `edgeUnderPressure` when edge `k` originates at non-slack node `j`. -/
theorem edgeUnderPressure_apply_nonSlack (G : GasNetwork)
    (ctrl : NetworkControls G.edgeCount) (pSlack : Fin G.slackCount → ℝ)
    (p : Fin G.nonSlackCount → ℝ) {k : Fin G.edgeCount} {j : Fin G.nonSlackCount}
    (hsrc : G.src k = G.nonSlackNode j) :
    edgeUnderPressure G ctrl pSlack p k = ctrl.muUnder k * p j := by
  rw [edgeUnderPressure, inletVec_apply_nonSlack G pSlack p hsrc]

/-- Evaluation of `edgeOverPressure` when edge `k` terminates at non-slack node `j`. -/
theorem edgeOverPressure_apply_nonSlack (G : GasNetwork)
    (ctrl : NetworkControls G.edgeCount) (p : Fin G.nonSlackCount → ℝ)
    {k : Fin G.edgeCount} {j : Fin G.nonSlackCount} (htgt : G.tgt k = G.nonSlackNode j) :
    edgeOverPressure G ctrl p k = ctrl.muOver k * p j := by
  rw [edgeOverPressure, Matrix.mulVec_apply_eq_sum]
  rw [Finset.sum_eq_single j (fun m _ hm ↦ by
    rw [weightedNonSlackPos_apply]
    have hne : G.tgt k ≠ G.nonSlackNode m :=
      htgt ▸ fun h ↦ hm (G.nonSlackNode.injective h).symm
    simp [hne]) (by simp)]
  rw [weightedNonSlackPos_apply]; simp [htgt]

/-- In a network with no incoming edges to slack nodes, every edge targets a non-slack node. -/
theorem edge_tgt_nonSlack {G : GasNetwork} (hNoSlack : G.NoIncomingToSlack)
    (k : Fin G.edgeCount) : ∃ j : Fin G.nonSlackCount, G.tgt k = G.nonSlackNode j := by
  rcases G.eq_slackNode_or_nonSlackNode (G.tgt k) with ⟨i, hi⟩ | ⟨j, hj⟩
  · have hmem : k ∈ G.inEdges (G.slackNode i) := G.mem_inEdges.mpr hi.symm
    rw [hNoSlack i] at hmem; exact (Finset.notMem_empty _ hmem).elim
  · exact ⟨j, hj.symm⟩

/-- Weighted incidence pressure-difference identity: $(M_s \bm{p}_s + M_d \bm{p})_k =
-(\underline{\mu}_k \bm{p}_{\mathrm{src}(k)} - \overline{\mu}_k \bm{p}_{\mathrm{tgt}(k)})$. -/
theorem weightedInc_pressure_diff {G : GasNetwork} (hNoSlack : G.NoIncomingToSlack)
    (ctrl : NetworkControls G.edgeCount) (pSlack : Fin G.slackCount → ℝ)
    (p : Fin G.nonSlackCount → ℝ) (k : Fin G.edgeCount) :
    (weightedSlackIncidence G ctrl *ᵥ pSlack + weightedNonSlackIncidence G ctrl *ᵥ p) k =
      -(edgeUnderPressure G ctrl pSlack p k - edgeOverPressure G ctrl p k) := by
  obtain ⟨j, htgt⟩ := edge_tgt_nonSlack hNoSlack k
  rw [Pi.add_apply, edgeOverPressure_apply_nonSlack G ctrl p htgt, Matrix.mulVec_apply_eq_sum,
    Matrix.mulVec_apply_eq_sum]
  rcases G.eq_slackNode_or_nonSlackNode (G.src k) with ⟨i, hi⟩ | ⟨i, hi⟩
  · rw [edgeUnderPressure_apply_slack G ctrl pSlack p hi.symm]
    have hs1 : (∑ i' : Fin G.slackCount, weightedSlackIncidence G ctrl k i' * pSlack i') =
        -ctrl.muUnder k * pSlack i := by
      rw [Finset.sum_eq_single i (fun i' _ hii ↦ by
        rw [weightedSlackIncidence_apply]
        have h1 : G.tgt k ≠ G.slackNode i' := htgt ▸ (G.slackNode_ne_nonSlackNode i' j).symm
        have h2 : G.src k ≠ G.slackNode i' := hi ▸ fun h ↦ hii (G.slackNode.injective h).symm
        simp [h1, h2]) (by simp)]
      rw [weightedSlackIncidence_apply]
      have h1 : G.tgt k ≠ G.slackNode i := htgt ▸ (G.slackNode_ne_nonSlackNode i j).symm
      simp [h1, hi.symm]
    have hs2 : (∑ j' : Fin G.nonSlackCount, weightedNonSlackIncidence G ctrl k j' * p j') =
        ctrl.muOver k * p j := by
      rw [Finset.sum_eq_single j (fun j' _ hjj ↦ by
        rw [weightedNonSlackIncidence_apply]
        have h1 : G.tgt k ≠ G.nonSlackNode j' :=
          htgt ▸ fun h ↦ hjj (G.nonSlackNode.injective h).symm
        have h2 : G.src k ≠ G.nonSlackNode j' := hi ▸ G.slackNode_ne_nonSlackNode i j'
        simp [h1, h2]) (by simp)]
      rw [weightedNonSlackIncidence_apply]; simp [htgt]
    rw [hs1, hs2]; ring
  · have hij : i ≠ j := fun h ↦ G.noSelfLoop k (hi.symm.trans (h ▸ htgt.symm))
    rw [edgeUnderPressure_apply_nonSlack G ctrl pSlack p hi.symm]
    have hs1 : (∑ i' : Fin G.slackCount, weightedSlackIncidence G ctrl k i' * pSlack i') = 0 :=
      Finset.sum_eq_zero fun i' _ ↦ by
        rw [weightedSlackIncidence_apply]
        have h1 : G.tgt k ≠ G.slackNode i' := htgt ▸ (G.slackNode_ne_nonSlackNode i' j).symm
        have h2 : G.src k ≠ G.slackNode i' := hi ▸ (G.slackNode_ne_nonSlackNode i' i).symm
        simp [h1, h2]
    have hs2 : (∑ j' : Fin G.nonSlackCount, weightedNonSlackIncidence G ctrl k j' * p j') =
        ctrl.muOver k * p j - ctrl.muUnder k * p i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        Finset.sum_eq_single i (fun j' hj' hji ↦ by
          rw [weightedNonSlackIncidence_apply]
          have hne : j' ≠ j := (Finset.mem_erase.mp hj').1
          have h1 : G.tgt k ≠ G.nonSlackNode j' :=
            htgt ▸ fun h ↦ hne (G.nonSlackNode.injective h).symm
          have h2 : G.src k ≠ G.nonSlackNode j' :=
            hi ▸ fun h ↦ hji (G.nonSlackNode.injective h).symm
          simp [h1, h2])
        (fun hi_mem ↦ (hi_mem (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩)).elim)]
      rw [weightedNonSlackIncidence_apply, weightedNonSlackIncidence_apply]
      have hji' : G.nonSlackNode j ≠ G.nonSlackNode i :=
        fun h ↦ hij (G.nonSlackNode.injective h).symm
      simp only [htgt, ↓reduceIte, hji', hi.symm]; ring
    rw [hs1, hs2]; ring

/-- Positive-flow evaluation of `fluxVec` for the isolated total-pressure system `(22)`. -/
theorem fluxVec_posFlow_apply {G : GasNetwork} (hNoSlack : G.NoIncomingToSlack)
    (ctrl : NetworkControls G.edgeCount) (pSlack : Fin G.slackCount → ℝ)
    {cSq p : Fin G.nonSlackCount → ℝ} {k : Fin G.edgeCount} {j : Fin G.nonSlackCount}
    (htgt : G.tgt k = G.nonSlackNode j) (hcj : 0 < cSq j) (hpj : 0 < p j)
    (hflow : edgeOverPressure G ctrl p k < edgeUnderPressure G ctrl pSlack p k) :
    fluxVec G (weightedNonSlackPos G ctrl *ᵥ (fun m ↦ p m / cSq m))
        (weightedSlackIncidence G ctrl *ᵥ pSlack + weightedNonSlackIncidence G ctrl *ᵥ p) k =
      ((G.pipe k).hydraulicFactor / Real.sqrt (cSq j)) *
        Real.sqrt (ctrl.muOver k * p j *
          (edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j)) := by
  have hμo : 0 < ctrl.muOver k := by linarith [ctrl.one_le_muOver k]
  have hz : (weightedSlackIncidence G ctrl *ᵥ pSlack + weightedNonSlackIncidence G ctrl *ᵥ p) k =
      -(edgeUnderPressure G ctrl pSlack p k - edgeOverPressure G ctrl p k) :=
    weightedInc_pressure_diff hNoSlack ctrl pSlack p k
  have hz_neg : -(edgeUnderPressure G ctrl pSlack p k - edgeOverPressure G ctrl p k) < 0 :=
    neg_neg_of_pos (sub_pos.mpr hflow)
  have hy : (weightedNonSlackPos G ctrl *ᵥ (fun m ↦ p m / cSq m)) k =
      ctrl.muOver k * (p j / cSq j) := by
    rw [← edgeOverPressure_def, edgeOverPressure_apply_nonSlack G ctrl _ htgt]
  rw [fluxVec_apply, fluxElim_def, hz, hy, Real.sign_of_neg hz_neg, neg_neg, one_mul,
    edgeOverPressure_apply_nonSlack G ctrl p htgt]
  have hdiff_pos : 0 < edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j := by
    rw [edgeOverPressure_apply_nonSlack G ctrl p htgt] at hflow; exact sub_pos.mpr hflow
  have hprod_neg : ctrl.muOver k * (p j / cSq j) *
      -(edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hμo (div_pos hpj hcj)) (neg_neg_of_pos hdiff_pos)
  rw [abs_of_neg hprod_neg, show -(ctrl.muOver k * (p j / cSq j) *
      -(edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j)) =
      (ctrl.muOver k * p j * (edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j)) /
        cSq j by ring,
    Real.sqrt_div (mul_pos (mul_pos hμo hpj) hdiff_pos).le]; ring

/-- Right-hand side of the isolated total-pressure ODE `(22)` at non-slack node `j`. -/
noncomputable def isolatedPressureRhs (G : GasNetwork) (ctrl : NetworkControls G.edgeCount)
    (pSlack aSq : Fin G.slackCount → ℝ) (bSq : Fin G.injCount → ℝ)
    (cSq d p : Fin G.nonSlackCount → ℝ) (j : Fin G.nonSlackCount) : ℝ :=
  ((((signedNonSlackIncidence G)ᵀ * areaDiag G) *ᵥ
      (fun k ↦ (absMat (signedSlackNeg G) *ᵥ aSq + absMat (signedNonSlackNeg G) *ᵥ cSq) k *
        fluxVec G (weightedNonSlackPos G ctrl *ᵥ (fun m ↦ p m / cSq m))
          (weightedSlackIncidence G ctrl *ᵥ pSlack +
            weightedNonSlackIncidence G ctrl *ᵥ p) k)) j -
    (injProjMat G *ᵥ bSq + withdrawProjMat G *ᵥ cSq) j * d j) /
    massMatrix G ctrl j j

/-- Unfolding formula for `isolatedPressureRhs`. -/
theorem isolatedPressureRhs_def (G : GasNetwork) (ctrl : NetworkControls G.edgeCount)
    (pSlack aSq : Fin G.slackCount → ℝ) (bSq : Fin G.injCount → ℝ)
    (cSq d p : Fin G.nonSlackCount → ℝ) (j : Fin G.nonSlackCount) :
    isolatedPressureRhs G ctrl pSlack aSq bSq cSq d p j =
      ((((signedNonSlackIncidence G)ᵀ * areaDiag G) *ᵥ
          (fun k ↦ (absMat (signedSlackNeg G) *ᵥ aSq + absMat (signedNonSlackNeg G) *ᵥ cSq) k *
            fluxVec G (weightedNonSlackPos G ctrl *ᵥ (fun m ↦ p m / cSq m))
              (weightedSlackIncidence G ctrl *ᵥ pSlack +
                weightedNonSlackIncidence G ctrl *ᵥ p) k)) j -
        (injProjMat G *ᵥ bSq + withdrawProjMat G *ᵥ cSq) j * d j) /
        massMatrix G ctrl j j := rfl

/-- Explicit componentwise derivative formula for any solution of `IsIsolatedPressureODE` when
all nodal mass-matrix diagonal entries are positive. -/
theorem isolatedPressureODE_hasDerivAt {G : GasNetwork} {T : ℝ}
    {ctrl : ℝ → NetworkControls G.edgeCount}
    {pSlack aSq : ℝ → Fin G.slackCount → ℝ} {bSq : ℝ → Fin G.injCount → ℝ}
    {cSq : Fin G.nonSlackCount → ℝ} {d p : ℝ → Fin G.nonSlackCount → ℝ}
    (hode : IsIsolatedPressureODE G T ctrl pSlack aSq bSq cSq d p)
    (hIn : ∀ j : Fin G.nonSlackCount, (G.inEdges (G.nonSlackNode j)).Nonempty)
    {t : ℝ} (ht : t ∈ Icc 0 T) (j : Fin G.nonSlackCount) :
    HasDerivAt (fun τ ↦ p τ j)
      (isolatedPressureRhs G (ctrl t) (pSlack t) (aSq t) (bSq t) cSq (d t) (p t) j) t := by
  obtain ⟨_, _, hsys⟩ := hode
  obtain ⟨pDeriv, hpD, heq⟩ := hsys t ht
  have hr_pos := massMatrix_diag_pos G (ctrl t) (hIn j)
  have hj := congrFun heq j
  rw [massMatrix_mulVec_apply, Pi.sub_apply] at hj
  have hpDeriv_eq : pDeriv j =
      isolatedPressureRhs G (ctrl t) (pSlack t) (aSq t) (bSq t) cSq (d t) (p t) j := by
    rw [isolatedPressureRhs_def]
    exact (eq_div_iff_mul_eq hr_pos.ne').mpr (by rw [mul_comm, hj])
  exact hpDeriv_eq ▸ hpD j

private lemma dite_tgt_nonSlack_eq {G : GasNetwork} {k : Fin G.edgeCount}
    {m : Fin G.nonSlackCount} (hm : G.tgt k = G.nonSlackNode m) (f : Fin G.nonSlackCount → ℝ) :
    (if h : ∃ m', G.tgt k = G.nonSlackNode m' then f h.choose else 0) = f m := by
  split_ifs with h
  · rw [G.nonSlackNode.injective (h.choose_spec.symm.trans hm)]
  · exact (h ⟨m, hm⟩).elim

/-- Exact positive-flow expansion `(24)` (`main.tex:436-437`) of `isolatedPressureRhs` on an
all-injection network with no edges entering slack nodes. -/
theorem isolatedPressureRhs_posFlow_eq {G : GasNetwork} (hNoSlack : G.NoIncomingToSlack)
    (hW : G.withdrawCount = 0) (ctrl : NetworkControls G.edgeCount)
    (pSlack aSq : Fin G.slackCount → ℝ) (bSq : Fin G.injCount → ℝ)
    (cSq : Fin G.nonSlackCount → ℝ) (q : Fin G.injCount → ℝ) (p : Fin G.nonSlackCount → ℝ)
    (hc : ∀ m, 0 < cSq m) (hp : ∀ m, 0 < p m)
    (hflow : ∀ k, edgeOverPressure G ctrl p k < edgeUnderPressure G ctrl pSlack p k)
    (j : Fin G.nonSlackCount) :
    let i_q : Fin G.injCount :=
      ⟨j.val, by have hj : j.val < G.injCount + G.withdrawCount := j.isLt; omega⟩
    let r_j : ℝ := massMatrix G ctrl j j
    isolatedPressureRhs G ctrl pSlack aSq bSq cSq
        (netDemandVec G q (fun w ↦ (hW ▸ w).elim0)) p j =
      ((∑ k ∈ G.inEdges (G.nonSlackNode j),
          ((absMat (signedSlackNeg G) *ᵥ aSq + absMat (signedNonSlackNeg G) *ᵥ cSq) k *
            (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor / Real.sqrt (cSq j)) *
          Real.sqrt (ctrl.muOver k * p j *
            (edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j))) -
        (∑ k ∈ G.outEdges (G.nonSlackNode j),
          (if h : ∃ i, G.tgt k = G.nonSlackNode i then
            let i := h.choose
            (cSq j * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor /
              Real.sqrt (cSq i)) *
              Real.sqrt (ctrl.muOver k * p i * (ctrl.muUnder k * p j - ctrl.muOver k * p i))
          else 0)) + bSq i_q * q i_q) / r_j := by
  intro i_q r_j
  have hi_eq : G.injNonSlackNode i_q = j := Fin.ext rfl
  rw [isolatedPressureRhs_def, signedNonSlackIncidence_transpose_area_mulVec]
  have hsum_in : (∑ k ∈ G.inEdges (G.nonSlackNode j), (G.pipe k).crossSectionArea *
      ((absMat (signedSlackNeg G) *ᵥ aSq + absMat (signedNonSlackNeg G) *ᵥ cSq) k *
        fluxVec G (weightedNonSlackPos G ctrl *ᵥ (fun m ↦ p m / cSq m))
          (weightedSlackIncidence G ctrl *ᵥ pSlack +
            weightedNonSlackIncidence G ctrl *ᵥ p) k)) =
      ∑ k ∈ G.inEdges (G.nonSlackNode j),
        ((absMat (signedSlackNeg G) *ᵥ aSq + absMat (signedNonSlackNeg G) *ᵥ cSq) k *
          (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor / Real.sqrt (cSq j)) *
        Real.sqrt (ctrl.muOver k * p j *
          (edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [fluxVec_posFlow_apply hNoSlack ctrl pSlack (G.mem_inEdges.mp hk) (hc j) (hp j) (hflow k)]
    ring
  have hsum_out : (∑ k ∈ G.outEdges (G.nonSlackNode j), (G.pipe k).crossSectionArea *
      ((absMat (signedSlackNeg G) *ᵥ aSq + absMat (signedNonSlackNeg G) *ᵥ cSq) k *
        fluxVec G (weightedNonSlackPos G ctrl *ᵥ (fun m ↦ p m / cSq m))
          (weightedSlackIncidence G ctrl *ᵥ pSlack +
            weightedNonSlackIncidence G ctrl *ᵥ p) k)) =
      ∑ k ∈ G.outEdges (G.nonSlackNode j),
        (if h : ∃ i, G.tgt k = G.nonSlackNode i then
          let i := h.choose
          (cSq j * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor / Real.sqrt (cSq i)) *
            Real.sqrt (ctrl.muOver k * p i * (ctrl.muUnder k * p j - ctrl.muOver k * p i))
        else 0) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨i, hi⟩ := edge_tgt_nonSlack hNoSlack k
    rw [dite_tgt_nonSlack_eq hi (fun m ↦ (cSq j * (G.pipe k).crossSectionArea *
        (G.pipe k).hydraulicFactor / Real.sqrt (cSq m)) *
      Real.sqrt (ctrl.muOver k * p m * (ctrl.muUnder k * p j - ctrl.muOver k * p m)))]
    rw [inletVec_apply_nonSlack G aSq cSq (G.mem_outEdges.mp hk),
      fluxVec_posFlow_apply hNoSlack ctrl pSlack hi (hc i) (hp i) (hflow k),
      edgeUnderPressure_apply_nonSlack G ctrl pSlack p (G.mem_outEdges.mp hk)]
    ring
  have hdem : (injProjMat G *ᵥ bSq + withdrawProjMat G *ᵥ cSq) j *
      netDemandVec G q (fun w ↦ (hW ▸ w).elim0) j = -(bSq i_q * q i_q) := by
    rw [← hi_eq, demandCoeff_apply_inj, netDemandVec_inj]; ring
  rw [hsum_in, hsum_out, hdem, sub_neg_eq_add]

/-- Single-edge outgoing Jacobian derivative (`main.tex:442`): on an edge `k : j ↦ i`,
$\partial/\partial p_i \bigl(-\text{outTerm}_k\bigr) > 0$ under `ε ≤ 1` refinement. -/
theorem hasDerivAt_isolatedPressureRhs_outEdge {p_i p_j μ_u μ_o K_c ε : ℝ}
    (hK : 0 < K_c) (hμo : 0 < μ_o) (hp_i : 0 < p_i)
    (hflow : μ_o * p_i < μ_u * p_j) (hRef : IsPressureRefined ε (μ_u * p_j) (μ_o * p_i))
    (hε : ε ≤ 1) :
    let d := (K_c * μ_o * (2 * μ_o * p_i - μ_u * p_j)) /
      (2 * Real.sqrt (μ_o * p_i * (μ_u * p_j - μ_o * p_i)))
    HasDerivAt (fun x ↦ -K_c * Real.sqrt (μ_o * x * (μ_u * p_j - μ_o * x))) d p_i ∧ 0 < d := by
  intro d
  set arg : ℝ → ℝ := fun x ↦ μ_o * x * (μ_u * p_j - μ_o * x)
  have harg_pos : 0 < arg p_i := mul_pos (mul_pos hμo hp_i) (sub_pos.mpr hflow)
  have harg_d : HasDerivAt arg (μ_o * (μ_u * p_j - 2 * μ_o * p_i)) p_i := by
    have h1 : HasDerivAt (fun x ↦ μ_o * x) μ_o p_i := by
      simpa using (hasDerivAt_id' p_i).const_mul μ_o
    have h2 : HasDerivAt (fun x ↦ μ_u * p_j - μ_o * x) (-μ_o) p_i := by
      simpa using (hasDerivAt_const p_i (μ_u * p_j)).fun_sub ((hasDerivAt_id' p_i).const_mul μ_o)
    have hmul := h1.fun_mul h2
    have hd_eq : μ_o * (μ_u * p_j - μ_o * p_i) + μ_o * p_i * -μ_o =
        μ_o * (μ_u * p_j - 2 * μ_o * p_i) := by ring
    rwa [hd_eq] at hmul
  have hsqrt : HasDerivAt (fun x ↦ Real.sqrt (arg x))
      ((1 / (2 * Real.sqrt (arg p_i))) * (μ_o * (μ_u * p_j - 2 * μ_o * p_i))) p_i :=
    (Real.hasDerivAt_sqrt harg_pos.ne').comp p_i harg_d
  have hneg_raw := hsqrt.const_mul (-K_c)
  have hd_eq : -K_c * ((1 / (2 * Real.sqrt (arg p_i))) * (μ_o * (μ_u * p_j - 2 * μ_o * p_i))) =
      d := by
    dsimp only [d, arg]; ring
  rw [hd_eq] at hneg_raw
  have htwo := isPressureRefined_two_mul_sub_pos hRef hflow hε
  refine ⟨hneg_raw, div_pos (mul_pos (mul_pos hK hμo) (by linarith [htwo]))
    (mul_pos two_pos (Real.sqrt_pos.mpr harg_pos))⟩

/-- Single-edge incoming non-slack Jacobian derivative (`main.tex:446`): on an edge `k : i ↦ j`,
$\partial/\partial p_i \bigl(\text{inTerm}_k\bigr) > 0$. -/
theorem hasDerivAt_isolatedPressureRhs_inEdge {p_i p_j μ_u μ_o K_c : ℝ}
    (hK : 0 < K_c) (hμu : 0 < μ_u) (hμo : 0 < μ_o) (hp_j : 0 < p_j)
    (hflow : μ_o * p_j < μ_u * p_i) :
    let d := (K_c * μ_u * μ_o * p_j) /
      (2 * Real.sqrt (μ_o * p_j * (μ_u * p_i - μ_o * p_j)))
    HasDerivAt (fun x ↦ K_c * Real.sqrt (μ_o * p_j * (μ_u * x - μ_o * p_j))) d p_i ∧ 0 < d := by
  intro d
  set arg : ℝ → ℝ := fun x ↦ μ_o * p_j * (μ_u * x - μ_o * p_j)
  have harg_pos : 0 < arg p_i := mul_pos (mul_pos hμo hp_j) (sub_pos.mpr hflow)
  have harg_d : HasDerivAt arg (μ_o * p_j * μ_u) p_i := by
    have hsub : HasDerivAt (fun x ↦ μ_u * x - μ_o * p_j) μ_u p_i := by
      simpa using ((hasDerivAt_id' p_i).const_mul μ_u).sub_const (μ_o * p_j)
    exact hsub.const_mul (μ_o * p_j)
  have hsqrt : HasDerivAt (fun x ↦ Real.sqrt (arg x))
      ((1 / (2 * Real.sqrt (arg p_i))) * (μ_o * p_j * μ_u)) p_i :=
    (Real.hasDerivAt_sqrt harg_pos.ne').comp p_i harg_d
  have hmul := hsqrt.const_mul K_c
  have hd_eq : K_c * ((1 / (2 * Real.sqrt (arg p_i))) * (μ_o * p_j * μ_u)) = d := by
    dsimp only [d, arg]; ring
  rw [hd_eq] at hmul
  exact ⟨hmul, div_pos (mul_pos (mul_pos (mul_pos hK hμu) hμo) hp_j)
    (mul_pos two_pos (Real.sqrt_pos.mpr harg_pos))⟩

/-- Exact off-diagonal state Jacobian entry $\partial \dot{\bm{p}}_j / \partial \bm{p}_i \ge 0$
(`i ≠ j`, `main.tex:440-448`) for `isolatedPressureRhs`. -/
theorem hasDerivAt_isolatedPressureRhs_p_offDiag {G : GasNetwork} (hNoSlack : G.NoIncomingToSlack)
    (hIn : ∀ j : Fin G.nonSlackCount, (G.inEdges (G.nonSlackNode j)).Nonempty)
    (hW : G.withdrawCount = 0) (ctrl : NetworkControls G.edgeCount)
    (pSlack aSq : Fin G.slackCount → ℝ) (bSq : Fin G.injCount → ℝ)
    (cSq : Fin G.nonSlackCount → ℝ) (q : Fin G.injCount → ℝ) (p : Fin G.nonSlackCount → ℝ)
    {ε : ℝ} (hε : ε ≤ 1) (hc : ∀ m, 0 < cSq m) (hp : ∀ m, 0 < p m)
    (hflow : ∀ k, edgeOverPressure G ctrl p k < edgeUnderPressure G ctrl pSlack p k)
    (hRef : ∀ k, IsEdgeRefined ε (edgeUnderPressure G ctrl pSlack p k)
      (edgeOverPressure G ctrl p k))
    {i j : Fin G.nonSlackCount} (hij : i ≠ j) :
    ∃ d_ij : ℝ, 0 ≤ d_ij ∧
      HasDerivAt (fun x ↦ isolatedPressureRhs G ctrl pSlack aSq bSq cSq
        (netDemandVec G q (fun w ↦ (hW ▸ w).elim0)) (Function.update p i x) j) d_ij (p i) := by
  let dVec := netDemandVec G q (fun w ↦ (hW ▸ w).elim0)
  have hUpdate_nbhd : ∀ᶠ x in 𝓝 (p i),
      (∀ m, 0 < Function.update p i x m) ∧
      (∀ k, edgeOverPressure G ctrl (Function.update p i x) k <
        edgeUnderPressure G ctrl pSlack (Function.update p i x) k) := by
    have hp_ev : ∀ m, ∀ᶠ x in 𝓝 (p i), 0 < Function.update p i x m := fun m ↦ by
      by_cases hm : m = i
      · subst hm; simp only [Function.update_self]
        exact (isOpen_Ioi (a := (0 : ℝ))).mem_nhds (hp m)
      · simp only [Function.update_of_ne hm]; exact Filter.Eventually.of_forall fun _ ↦ hp m
    have hfl_ev : ∀ k : Fin G.edgeCount, ∀ᶠ x in 𝓝 (p i),
        edgeOverPressure G ctrl (Function.update p i x) k <
          edgeUnderPressure G ctrl pSlack (Function.update p i x) k := fun k ↦ by
      have hupd : Continuous (fun x ↦ Function.update p i x) :=
        continuous_pi fun m ↦ by
          by_cases hm : m = i
          · subst hm; simp only [Function.update_self]; exact continuous_id
          · simp only [Function.update_of_ne hm]; exact continuous_const
      have hU : Continuous (fun x ↦ edgeUnderPressure G ctrl pSlack (Function.update p i x) k) := by
        rcases G.eq_slackNode_or_nonSlackNode (G.src k) with ⟨s, hs⟩ | ⟨m, hm⟩
        · simp only [edgeUnderPressure_apply_slack G ctrl pSlack _ hs.symm]; fun_prop
        · simp only [edgeUnderPressure_apply_nonSlack G ctrl pSlack _ hm.symm]
          exact continuous_const.mul ((continuous_apply m).comp hupd)
      have hO : Continuous (fun x ↦ edgeOverPressure G ctrl (Function.update p i x) k) := by
        obtain ⟨m, hm⟩ := edge_tgt_nonSlack hNoSlack k
        simp only [edgeOverPressure_apply_nonSlack G ctrl _ hm]
        exact continuous_const.mul ((continuous_apply m).comp hupd)
      have h0 : 0 < edgeUnderPressure G ctrl pSlack (Function.update p i (p i)) k -
          edgeOverPressure G ctrl (Function.update p i (p i)) k := by
        rw [Function.update_eq_self]; exact sub_pos.mpr (hflow k)
      exact (((hU.sub hO).continuousAt.tendsto).eventually (isOpen_Ioi.mem_nhds h0)).mono
        fun x hx ↦ sub_pos.mp hx
    filter_upwards [Filter.eventually_all.mpr hp_ev, Filter.eventually_all.mpr hfl_ev]
      with x hx1 hx2 using ⟨hx1, hx2⟩
  let fIn : Fin G.edgeCount → ℝ → ℝ := fun k x ↦
    if G.src k = G.nonSlackNode i then
      (cSq i * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor / Real.sqrt (cSq j)) *
        Real.sqrt (ctrl.muOver k * p j * (ctrl.muUnder k * x - ctrl.muOver k * p j))
    else
      ((absMat (signedSlackNeg G) *ᵥ aSq + absMat (signedNonSlackNeg G) *ᵥ cSq) k *
        (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor / Real.sqrt (cSq j)) *
        Real.sqrt (ctrl.muOver k * p j *
          (edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j))
  let fOut : Fin G.edgeCount → ℝ → ℝ := fun k x ↦
    if G.tgt k = G.nonSlackNode i then
      (cSq j * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor / Real.sqrt (cSq i)) *
        Real.sqrt (ctrl.muOver k * x * (ctrl.muUnder k * p j - ctrl.muOver k * x))
    else if h : ∃ m, G.tgt k = G.nonSlackNode m then
      let m := h.choose
      (cSq j * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor / Real.sqrt (cSq m)) *
        Real.sqrt (ctrl.muOver k * p m * (ctrl.muUnder k * p j - ctrl.muOver k * p m))
    else 0
  let dIn : Fin G.edgeCount → ℝ := fun k ↦
    if G.src k = G.nonSlackNode i then
      ((cSq i * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor / Real.sqrt (cSq j)) *
        ctrl.muUnder k * ctrl.muOver k * p j) /
        (2 * Real.sqrt (ctrl.muOver k * p j * (ctrl.muUnder k * p i - ctrl.muOver k * p j)))
    else 0
  let dOut : Fin G.edgeCount → ℝ := fun k ↦
    if G.tgt k = G.nonSlackNode i then
      ((cSq j * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor / Real.sqrt (cSq i)) *
        ctrl.muOver k * (2 * ctrl.muOver k * p i - ctrl.muUnder k * p j)) /
        (2 * Real.sqrt (ctrl.muOver k * p i * (ctrl.muUnder k * p j - ctrl.muOver k * p i)))
    else 0
  have hIn_deriv : ∀ k ∈ G.inEdges (G.nonSlackNode j),
      HasDerivAt (fIn k) (dIn k) (p i) ∧ 0 ≤ dIn k := fun k hk ↦ by
    dsimp only [fIn, dIn]
    by_cases hsrc : G.src k = G.nonSlackNode i
    · simp only [hsrc, ↓reduceIte]
      have hfl := hflow k
      rw [edgeOverPressure_apply_nonSlack G ctrl p (G.mem_inEdges.mp hk),
        edgeUnderPressure_apply_nonSlack G ctrl pSlack p hsrc] at hfl
      have hK_pos : 0 < cSq i * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor /
          Real.sqrt (cSq j) := div_pos (mul_pos (mul_pos (hc i) (G.pipe k).crossSectionArea_pos)
            (G.pipe k).hydraulicFactor_pos) (Real.sqrt_pos.mpr (hc j))
      exact hasDerivAt_isolatedPressureRhs_inEdge hK_pos (by linarith [ctrl.one_le_muUnder k])
        (by linarith [ctrl.one_le_muOver k]) (hp j) hfl |>.imp_right le_of_lt
    · simp only [hsrc, ↓reduceIte]; exact ⟨hasDerivAt_const _ _, le_rfl⟩
  have hOut_deriv : ∀ k ∈ G.outEdges (G.nonSlackNode j),
      HasDerivAt (fun x ↦ -fOut k x) (dOut k) (p i) ∧ 0 ≤ dOut k := fun k hk ↦ by
    dsimp only [fOut, dOut]
    by_cases htgt : G.tgt k = G.nonSlackNode i
    · simp only [htgt, ↓reduceIte]
      have hfl := hflow k
      rw [edgeOverPressure_apply_nonSlack G ctrl p htgt,
        edgeUnderPressure_apply_nonSlack G ctrl pSlack p (G.mem_outEdges.mp hk)] at hfl
      have href := hRef k
      rw [edgeOverPressure_apply_nonSlack G ctrl p htgt,
        edgeUnderPressure_apply_nonSlack G ctrl pSlack p (G.mem_outEdges.mp hk)] at href
      have hμu : 0 < ctrl.muUnder k := by linarith [ctrl.one_le_muUnder k]
      have hμo : 0 < ctrl.muOver k := by linarith [ctrl.one_le_muOver k]
      have hrefP : IsPressureRefined ε (ctrl.muUnder k * p j) (ctrl.muOver k * p i) :=
        ⟨mul_pos hμu (hp j), mul_pos hμo (hp i), href⟩
      set K := cSq j * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor / Real.sqrt (cSq i)
      have hK_pos : 0 < K := div_pos (mul_pos (mul_pos (hc j) (G.pipe k).crossSectionArea_pos)
        (G.pipe k).hydraulicFactor_pos) (Real.sqrt_pos.mpr (hc i))
      have hd := hasDerivAt_isolatedPressureRhs_outEdge hK_pos hμo (hp i) hfl hrefP hε
      have hfun : (fun x ↦ -K * Real.sqrt (ctrl.muOver k * x *
          (ctrl.muUnder k * p j - ctrl.muOver k * x))) =
          fun x ↦ -(K * Real.sqrt (ctrl.muOver k * x *
            (ctrl.muUnder k * p j - ctrl.muOver k * x))) :=
        funext fun x ↦ neg_mul _ _
      have hder := hd.1
      rw [hfun] at hder
      exact ⟨hder, hd.2.le⟩
    · simp only [htgt, ↓reduceIte]; exact ⟨hasDerivAt_const _ _, le_rfl⟩
  let i_q : Fin G.injCount :=
    ⟨j.val, by have hj : j.val < G.injCount + G.withdrawCount := j.isLt; omega⟩
  have hRHS_eq : ∀ᶠ x in 𝓝 (p i),
      isolatedPressureRhs G ctrl pSlack aSq bSq cSq dVec (Function.update p i x) j =
        ((∑ k ∈ G.inEdges (G.nonSlackNode j), fIn k x) +
          (∑ k ∈ G.outEdges (G.nonSlackNode j), -fOut k x) + bSq i_q * q i_q) /
          massMatrix G ctrl j j := by
    refine hUpdate_nbhd.mono fun x ⟨hx_pos, hx_fl⟩ ↦ ?_
    rw [isolatedPressureRhs_posFlow_eq hNoSlack hW ctrl pSlack aSq bSq cSq q
      (Function.update p i x) hc hx_pos hx_fl j]
    congr 1; congr 1
    · rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hupj : Function.update p i x j = p j := Function.update_of_ne hij.symm _ _
        dsimp only [fIn]
        by_cases hsrc : G.src k = G.nonSlackNode i
        · simp only [hsrc, ↓reduceIte, hupj,
            edgeUnderPressure_apply_nonSlack G ctrl pSlack (Function.update p i x) hsrc,
            Function.update_self, inletVec_apply_nonSlack G aSq cSq hsrc]
        · simp only [hsrc, ↓reduceIte, hupj]
          rcases G.eq_slackNode_or_nonSlackNode (G.src k) with ⟨s, hs⟩ | ⟨m, hm⟩
          · simp only [edgeUnderPressure_apply_slack G ctrl pSlack _ hs.symm]
          · have hmi : m ≠ i := fun h ↦ hsrc (hm.symm.trans (congrArg G.nonSlackNode h))
            simp only [edgeUnderPressure_apply_nonSlack G ctrl pSlack _ hm.symm,
              Function.update_of_ne hmi]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hupj : Function.update p i x j = p j := Function.update_of_ne hij.symm _ _
        obtain ⟨m, hm⟩ := edge_tgt_nonSlack hNoSlack k
        congr 1
        dsimp only
        rw [dite_tgt_nonSlack_eq hm (fun m' ↦
          (cSq j * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor / Real.sqrt (cSq m')) *
            Real.sqrt (ctrl.muOver k * Function.update p i x m' *
              (ctrl.muUnder k * Function.update p i x j -
                ctrl.muOver k * Function.update p i x m')))]
        dsimp only [fOut]
        by_cases htg : G.tgt k = G.nonSlackNode i
        · have hmi : m = i := G.nonSlackNode.injective (hm.symm.trans htg)
          simp only [htg, ↓reduceIte, hmi, Function.update_self, hupj]
        · have hmi : m ≠ i := fun h ↦ htg (hm.trans (congrArg G.nonSlackNode h))
          simp only [htg, ↓reduceIte, hupj]
          rw [dite_tgt_nonSlack_eq hm (fun m' ↦
            (cSq j * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor /
              Real.sqrt (cSq m')) *
              Real.sqrt (ctrl.muOver k * p m' * (ctrl.muUnder k * p j - ctrl.muOver k * p m'))),
            Function.update_of_ne hmi]
  have hr_pos := massMatrix_diag_pos G ctrl (hIn j)
  have hsum_deriv : HasDerivAt
      (fun x ↦ ((∑ k ∈ G.inEdges (G.nonSlackNode j), fIn k x) +
        (∑ k ∈ G.outEdges (G.nonSlackNode j), -fOut k x) + bSq i_q * q i_q) /
        massMatrix G ctrl j j)
      (((∑ k ∈ G.inEdges (G.nonSlackNode j), dIn k) +
        (∑ k ∈ G.outEdges (G.nonSlackNode j), dOut k)) / massMatrix G ctrl j j) (p i) := by
    have h1 := HasDerivAt.fun_sum (fun k hk ↦ (hIn_deriv k hk).1)
    have h2 := HasDerivAt.fun_sum (fun k hk ↦ (hOut_deriv k hk).1)
    exact ((h1.add h2).add_const (bSq i_q * q i_q)).div_const (massMatrix G ctrl j j)
  refine ⟨_, div_nonneg (add_nonneg (Finset.sum_nonneg fun k hk ↦ (hIn_deriv k hk).2)
    (Finset.sum_nonneg fun k hk ↦ (hOut_deriv k hk).2)) hr_pos.le,
    hsum_deriv.congr_of_eventuallyEq hRHS_eq⟩

/-- Nonnegative injection-input Jacobian derivative (`main.tex:448`):
$\partial \dot{\bm{p}}_j / \partial \bm{q}_i = (\bm{b}_j^2 / \bm{r}_j)\,\delta_{i, j} \ge 0$. -/
theorem hasDerivAt_isolatedPressureRhs_q {G : GasNetwork}
    (hIn : ∀ j : Fin G.nonSlackCount, (G.inEdges (G.nonSlackNode j)).Nonempty)
    (hW : G.withdrawCount = 0) (ctrl : NetworkControls G.edgeCount)
    (pSlack aSq : Fin G.slackCount → ℝ) (bSq : Fin G.injCount → ℝ)
    (cSq : Fin G.nonSlackCount → ℝ) (q : Fin G.injCount → ℝ) (p : Fin G.nonSlackCount → ℝ)
    (hb : ∀ s, 0 ≤ bSq s) (i : Fin G.injCount) (j : Fin G.nonSlackCount) :
    let d := if j.val = i.val then bSq i / massMatrix G ctrl j j else 0
    HasDerivAt (fun x ↦ isolatedPressureRhs G ctrl pSlack aSq bSq cSq
        (netDemandVec G (Function.update q i x) (fun w ↦ (hW ▸ w).elim0)) p j) d (q i) ∧
      0 ≤ d := by
  intro d
  have hj_lt : j.val < G.injCount := by
    have hj : j.val < G.injCount + G.withdrawCount := j.isLt; omega
  let j_q : Fin G.injCount := ⟨j.val, hj_lt⟩
  have hj_eq : G.injNonSlackNode j_q = j := Fin.ext rfl
  have hdem : ∀ x, (injProjMat G *ᵥ bSq + withdrawProjMat G *ᵥ cSq) j *
      netDemandVec G (Function.update q i x) (fun w ↦ (hW ▸ w).elim0) j =
      -(bSq j_q * Function.update q i x j_q) := fun x ↦ by
    rw [← hj_eq, demandCoeff_apply_inj, netDemandVec_inj]; ring
  have hfun : (fun x ↦ isolatedPressureRhs G ctrl pSlack aSq bSq cSq
      (netDemandVec G (Function.update q i x) (fun w ↦ (hW ▸ w).elim0)) p j) =
      fun x ↦ ((((signedNonSlackIncidence G)ᵀ * areaDiag G) *ᵥ
        (fun k ↦ (absMat (signedSlackNeg G) *ᵥ aSq + absMat (signedNonSlackNeg G) *ᵥ cSq) k *
          fluxVec G (weightedNonSlackPos G ctrl *ᵥ (fun m ↦ p m / cSq m))
            (weightedSlackIncidence G ctrl *ᵥ pSlack +
              weightedNonSlackIncidence G ctrl *ᵥ p) k)) j +
        bSq j_q * Function.update q i x j_q) / massMatrix G ctrl j j := by
    ext x; rw [isolatedPressureRhs_def, hdem x, sub_neg_eq_add]
  rw [hfun]
  have hr_pos := massMatrix_diag_pos G ctrl (hIn j)
  by_cases hji : j.val = i.val
  · have hjq : j_q = i := Fin.ext hji
    simp only [d, hji, ↓reduceIte, hjq]
    set inTerm : ℝ :=
      (((signedNonSlackIncidence G)ᵀ * areaDiag G) *ᵥ
        (fun k ↦ (absMat (signedSlackNeg G) *ᵥ aSq + absMat (signedNonSlackNeg G) *ᵥ cSq) k *
          fluxVec G (weightedNonSlackPos G ctrl *ᵥ (fun m ↦ p m / cSq m))
            (weightedSlackIncidence G ctrl *ᵥ pSlack +
              weightedNonSlackIncidence G ctrl *ᵥ p) k)) j
    have hd : HasDerivAt (fun x ↦ (inTerm + bSq i * x) / massMatrix G ctrl j j)
        (bSq i / massMatrix G ctrl j j) (q i) := by
      have h1 := ((hasDerivAt_id' (q i)).const_mul (bSq i)).const_add inTerm
      simpa using h1.div_const (massMatrix G ctrl j j)
    have hupd_eq :
        (fun x ↦ (inTerm + bSq i * Function.update q i x i) / massMatrix G ctrl j j) =
        fun x ↦ (inTerm + bSq i * x) / massMatrix G ctrl j j := funext fun x ↦ by
      rw [Function.update_self]
    rw [hupd_eq]
    exact ⟨hd, div_nonneg (hb i) hr_pos.le⟩
  · have hjq : j_q ≠ i := fun h ↦ hji (congrArg Fin.val h)
    simp only [d, hji, ↓reduceIte, Function.update_of_ne hjq]
    exact ⟨hasDerivAt_const _ _, le_rfl⟩

/-- Nonnegative slack-pressure input Jacobian derivative (`main.tex:448`):
$\partial \dot{\bm{p}}_j / \partial (\bm{p}_s)_i \ge 0$. -/
theorem hasDerivAt_isolatedPressureRhs_pSlack {G : GasNetwork} (hNoSlack : G.NoIncomingToSlack)
    (hIn : ∀ j : Fin G.nonSlackCount, (G.inEdges (G.nonSlackNode j)).Nonempty)
    (hW : G.withdrawCount = 0) (ctrl : NetworkControls G.edgeCount)
    (pSlack aSq : Fin G.slackCount → ℝ) (bSq : Fin G.injCount → ℝ)
    (cSq : Fin G.nonSlackCount → ℝ) (q : Fin G.injCount → ℝ) (p : Fin G.nonSlackCount → ℝ)
    (ha : ∀ s, 0 ≤ aSq s) (hc : ∀ m, 0 < cSq m) (hp : ∀ m, 0 < p m)
    (hflow : ∀ k, edgeOverPressure G ctrl p k < edgeUnderPressure G ctrl pSlack p k)
    (i : Fin G.slackCount) (j : Fin G.nonSlackCount) :
    ∃ d_ij : ℝ, 0 ≤ d_ij ∧
      HasDerivAt (fun x ↦ isolatedPressureRhs G ctrl (Function.update pSlack i x) aSq bSq cSq
        (netDemandVec G q (fun w ↦ (hW ▸ w).elim0)) p j) d_ij (pSlack i) := by
  let dVec := netDemandVec G q (fun w ↦ (hW ▸ w).elim0)
  have hfl_nbhd : ∀ᶠ x in 𝓝 (pSlack i),
      ∀ k, edgeOverPressure G ctrl p k <
        edgeUnderPressure G ctrl (Function.update pSlack i x) p k := by
    have hfl_ev : ∀ k : Fin G.edgeCount, ∀ᶠ x in 𝓝 (pSlack i),
        edgeOverPressure G ctrl p k <
          edgeUnderPressure G ctrl (Function.update pSlack i x) p k := fun k ↦ by
      have hupd : Continuous (fun x ↦ Function.update pSlack i x) :=
        continuous_pi fun m ↦ by
          by_cases hm : m = i
          · subst hm; simp only [Function.update_self]; exact continuous_id
          · simp only [Function.update_of_ne hm]; exact continuous_const
      have hU : Continuous (fun x ↦ edgeUnderPressure G ctrl (Function.update pSlack i x) p k) := by
        rcases G.eq_slackNode_or_nonSlackNode (G.src k) with ⟨s, hs⟩ | ⟨m, hm⟩
        · simp only [edgeUnderPressure_apply_slack G ctrl _ p hs.symm]
          exact continuous_const.mul ((continuous_apply s).comp hupd)
        · simp only [edgeUnderPressure_apply_nonSlack G ctrl _ p hm.symm]; fun_prop
      have h0 : 0 < edgeUnderPressure G ctrl (Function.update pSlack i (pSlack i)) p k -
          edgeOverPressure G ctrl p k := by
        rw [Function.update_eq_self]; exact sub_pos.mpr (hflow k)
      exact (((hU.sub continuous_const).continuousAt.tendsto).eventually
        (isOpen_Ioi.mem_nhds h0)).mono fun x hx ↦ sub_pos.mp hx
    exact Filter.eventually_all.mpr hfl_ev
  let fIn : Fin G.edgeCount → ℝ → ℝ := fun k x ↦
    if G.src k = G.slackNode i then
      (aSq i * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor / Real.sqrt (cSq j)) *
        Real.sqrt (ctrl.muOver k * p j * (ctrl.muUnder k * x - ctrl.muOver k * p j))
    else
      ((absMat (signedSlackNeg G) *ᵥ aSq + absMat (signedNonSlackNeg G) *ᵥ cSq) k *
        (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor / Real.sqrt (cSq j)) *
        Real.sqrt (ctrl.muOver k * p j *
          (edgeUnderPressure G ctrl pSlack p k - ctrl.muOver k * p j))
  let dIn : Fin G.edgeCount → ℝ := fun k ↦
    if G.src k = G.slackNode i then
      ((aSq i * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor / Real.sqrt (cSq j)) *
        ctrl.muUnder k * ctrl.muOver k * p j) /
        (2 * Real.sqrt (ctrl.muOver k * p j * (ctrl.muUnder k * pSlack i - ctrl.muOver k * p j)))
    else 0
  have hIn_deriv : ∀ k ∈ G.inEdges (G.nonSlackNode j),
      HasDerivAt (fIn k) (dIn k) (pSlack i) ∧ 0 ≤ dIn k := fun k hk ↦ by
    dsimp only [fIn, dIn]
    by_cases hsrc : G.src k = G.slackNode i
    · simp only [hsrc, ↓reduceIte]
      have hfl := hflow k
      rw [edgeOverPressure_apply_nonSlack G ctrl p (G.mem_inEdges.mp hk),
        edgeUnderPressure_apply_slack G ctrl pSlack p hsrc] at hfl
      have hμu : 0 < ctrl.muUnder k := by linarith [ctrl.one_le_muUnder k]
      have hμo : 0 < ctrl.muOver k := by linarith [ctrl.one_le_muOver k]
      have harg_pos : 0 < ctrl.muOver k * p j * (ctrl.muUnder k * pSlack i - ctrl.muOver k * p j) :=
        mul_pos (mul_pos hμo (hp j)) (sub_pos.mpr hfl)
      have harg_d : HasDerivAt
          (fun x ↦ ctrl.muOver k * p j * (ctrl.muUnder k * x - ctrl.muOver k * p j))
          (ctrl.muOver k * p j * ctrl.muUnder k) (pSlack i) := by
        simpa using (((hasDerivAt_id' (pSlack i)).const_mul (ctrl.muUnder k)).sub_const
          (ctrl.muOver k * p j)).const_mul (ctrl.muOver k * p j)
      have hsqrt := (Real.hasDerivAt_sqrt harg_pos.ne').comp (pSlack i) harg_d
      set K := aSq i * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor /
        Real.sqrt (cSq j)
      have hK_nn : 0 ≤ K := div_nonneg (mul_nonneg (mul_nonneg (ha i)
        (G.pipe k).crossSectionArea_pos.le) (G.pipe k).hydraulicFactor_pos.le)
          (Real.sqrt_nonneg _)
      have hder := hsqrt.const_mul K
      have hd_eq : K * ((1 / (2 * Real.sqrt (ctrl.muOver k * p j *
          (ctrl.muUnder k * pSlack i - ctrl.muOver k * p j)))) *
          (ctrl.muOver k * p j * ctrl.muUnder k)) =
          (K * ctrl.muUnder k * ctrl.muOver k * p j) /
            (2 * Real.sqrt (ctrl.muOver k * p j *
              (ctrl.muUnder k * pSlack i - ctrl.muOver k * p j))) := by
        ring
      rw [hd_eq] at hder
      exact ⟨hder, div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK_nn hμu.le) hμo.le) (hp j).le)
        (mul_nonneg zero_le_two (Real.sqrt_nonneg _))⟩
    · simp only [hsrc, ↓reduceIte]; exact ⟨hasDerivAt_const _ _, le_rfl⟩
  let i_q : Fin G.injCount :=
    ⟨j.val, by have hj : j.val < G.injCount + G.withdrawCount := j.isLt; omega⟩
  let cOut : ℝ := (∑ k ∈ G.outEdges (G.nonSlackNode j),
    (if h : ∃ m, G.tgt k = G.nonSlackNode m then
      let m := h.choose
      (cSq j * (G.pipe k).crossSectionArea * (G.pipe k).hydraulicFactor / Real.sqrt (cSq m)) *
        Real.sqrt (ctrl.muOver k * p m * (ctrl.muUnder k * p j - ctrl.muOver k * p m))
    else 0))
  have hRHS_eq : ∀ᶠ x in 𝓝 (pSlack i),
      isolatedPressureRhs G ctrl (Function.update pSlack i x) aSq bSq cSq dVec p j =
        ((∑ k ∈ G.inEdges (G.nonSlackNode j), fIn k x) - cOut + bSq i_q * q i_q) /
          massMatrix G ctrl j j := by
    refine hfl_nbhd.mono fun x hx_fl ↦ ?_
    rw [isolatedPressureRhs_posFlow_eq hNoSlack hW ctrl (Function.update pSlack i x) aSq bSq cSq q
      p hc hp hx_fl j]
    congr 1; congr 1; congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [fIn]
      by_cases hsrc : G.src k = G.slackNode i
      · simp only [hsrc, ↓reduceIte,
          edgeUnderPressure_apply_slack G ctrl (Function.update pSlack i x) p hsrc,
          Function.update_self, inletVec_apply_slack G aSq cSq hsrc]
      · simp only [hsrc, ↓reduceIte]
        rcases G.eq_slackNode_or_nonSlackNode (G.src k) with ⟨s, hs⟩ | ⟨m, hm⟩
        · have hsi : s ≠ i := fun h ↦ hsrc (hs.symm.trans (congrArg G.slackNode h))
          simp only [edgeUnderPressure_apply_slack G ctrl _ p hs.symm, Function.update_of_ne hsi]
        · simp only [edgeUnderPressure_apply_nonSlack G ctrl _ p hm.symm]
  have hr_pos := massMatrix_diag_pos G ctrl (hIn j)
  have hsum_deriv : HasDerivAt
      (fun x ↦ ((∑ k ∈ G.inEdges (G.nonSlackNode j), fIn k x) - cOut + bSq i_q * q i_q) /
        massMatrix G ctrl j j)
      ((∑ k ∈ G.inEdges (G.nonSlackNode j), dIn k) / massMatrix G ctrl j j) (pSlack i) :=
    (((HasDerivAt.fun_sum fun k hk ↦ (hIn_deriv k hk).1).sub_const cOut).add_const
      (bSq i_q * q i_q)).div_const (massMatrix G ctrl j j)
  exact ⟨_, div_nonneg (Finset.sum_nonneg fun k hk ↦ (hIn_deriv k hk).2) hr_pos.le,
    hsum_deriv.congr_of_eventuallyEq hRHS_eq⟩

end IsolatedPressureJacobians

end Papers.arxiv_2303_17692
