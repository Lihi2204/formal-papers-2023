module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo E. Szabo, Marton Gomori, Zalan
   Gyenis, "Questionable and Unquestionable in Quantum Mechanics", arXiv:2309.01928 (v3),
   https://arxiv.org/abs/2309.01928v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01928.OperationalSchema
public import Papers.arxiv_2309_01928.QuantumDeviations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Event-Lattice and Mixed-State Deviations (D4)–(D5) (`arXiv:2309.01928v3`)

This module formalizes Section 8 deviations **(D4)** and **(D5)** from László E. Szabó, Márton
Gömöri, and Zalán Gyenis, *Questionable and Unquestionable in Quantum Mechanics*
(`arXiv:2309.01928v3`):

1. **Orthocomplement and density-operator trace helpers**:
   `starProjection_orthocomplement_apply`, `quantumTrace_subspaceProjOp_orthocomplement`,
   `densityTrace` and its linearity lemmas.
2. **(D4) (lattice meet vs. orthocomplement and join)**:
   * Conflicting meets vanish (`quantumTrace_iInf_eq_zero_of_conflict`).
   * Orthocomplements differ from classical negation: on `biasedCoinSetup` with `coinHalfFreq`,
     every representing unit vector satisfies
     $\mathrm{tr}(P_\Psi E_H^\perp) = 1/5 \ne 3/5 = p(\neg X_H)$
     (`outcomeSubspace_orthocomplement_prob_ne_neg_prob`).
   * Lattice joins differ from classical disjunction: on `incompatTwoMeasSetup` with
     `twoMeasHalfFreq`, every representing unit vector satisfies
     $\mathrm{tr}(P_\Psi (E_0^0 \vee E_1^0)) = 1 \ne 1/2 = p(X_0^0 \vee X_1^0)$
     (`outcomeSubspace_sup_prob_ne_disj_prob`).
3. **(D5) (pure vs. mixed states)**:
   * On operational subspaces $E_i^r$ and $\bigwedge_{x \in s} E_x$ ($s \in S$), any convex
     mixture $W = \mu_1 P_{\Psi_1} + \mu_2 P_{\Psi_2}$ of states in $\nu^*(M, S)$ agrees with the
     pure state $\Psi_3 = \bigoplus_\vartheta \sqrt{\mu_1 \lambda_\vartheta^1 + \mu_2
     \lambda_\vartheta^2}\Psi_\vartheta$
     (`exists_pureState_agreeing_with_mixedState_on_operational`,
     `exists_pureState_agreeing_with_mixedState_of_mem_vertexHullPolytope`).
   * Over $L(H)$, $P_{\Psi_3} \ne W$ (`pureStateOp_convexPureStateVec_ne_mixed_trace`).
-/

@[expose] public section

namespace Papers.arxiv_2309_01928

open scoped RealInnerProductSpace

/-! ### Orthocomplement Projections and Density-Operator Trace API -/

lemma starProjection_orthocomplement_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (K : Submodule ℝ H)
    [K.HasOrthogonalProjection] (ψ : H) :
    Kᗮ.starProjection ψ = ψ - K.starProjection ψ :=
  eq_sub_iff_add_eq'.2 (K.starProjection_add_starProjection_orthogonal ψ)

/-- For any subspace $K \subseteq \mathbb{R}^\iota$,
$\mathrm{tr}(P_\Psi E_{K^\perp}) = \|\Psi\|^2 - \mathrm{tr}(P_\Psi E_K)$. -/
theorem quantumTrace_subspaceProjOp_orthocomplement {ι : Type*} [Fintype ι]
    (Ψ : EuclideanSpace ℝ ι) (K : Submodule ℝ (EuclideanSpace ℝ ι)) :
    quantumTrace Ψ (subspaceProjOp Kᗮ) = ‖Ψ‖ ^ 2 - quantumTrace Ψ (subspaceProjOp K) := by
  rw [quantumTrace_subspaceProjOp, quantumTrace_subspaceProjOp]
  linarith [Submodule.norm_sq_eq_add_norm_sq_starProjection Ψ K]

/-- The quantum trace expectation $\mathrm{tr}(W A)$ of a linear operator $A$ in a density
operator $W$ on $\mathbb{R}^\iota$. -/
noncomputable def densityTrace {ι : Type*}
    (W A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ ι) (W ∘ₗ A)

lemma densityTrace_def {ι : Type*}
    (W A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) :
    densityTrace W A = LinearMap.trace ℝ (EuclideanSpace ℝ ι) (W ∘ₗ A) := rfl

@[simp]
lemma densityTrace_pureStateOp {ι : Type*} [Fintype ι]
    (Ψ : EuclideanSpace ℝ ι) (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) :
    densityTrace (pureStateOp Ψ) A = quantumTrace Ψ A := rfl

@[simp]
lemma densityTrace_add {ι : Type*}
    (W₁ W₂ A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) :
    densityTrace (W₁ + W₂) A = densityTrace W₁ A + densityTrace W₂ A := by
  rw [densityTrace_def, LinearMap.add_comp, map_add]; rfl

@[simp]
lemma densityTrace_smul {ι : Type*} (c : ℝ)
    (W A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) :
    densityTrace (c • W) A = c * densityTrace W A := by
  rw [densityTrace_def, LinearMap.smul_comp, LinearMap.map_smul, smul_eq_mul]; rfl

lemma densityTrace_convexCombo {ι : Type*} [Fintype ι]
    (μ₁ μ₂ : ℝ) (Ψ₁ Ψ₂ : EuclideanSpace ℝ ι)
    (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) :
    densityTrace (μ₁ • pureStateOp Ψ₁ + μ₂ • pureStateOp Ψ₂) A =
      μ₁ * quantumTrace Ψ₁ A + μ₂ * quantumTrace Ψ₂ A := by
  simp only [densityTrace_add, densityTrace_smul, densityTrace_pureStateOp]

private lemma satisfiesE3With_stateOfFreq {S : OperationalSetup} {p : S.RelFreqFunc}
    (hE1 : S.SatisfiesE1 p) (hE2 : S.SatisfiesE2 p) :
    S.SatisfiesE3With p (S.stateOfFreq p) := by
  rw [OperationalSetup.SatisfiesE3With_def]
  refine ⟨fun x ↦ ?_, fun s ↦ ?_, fun s hs ↦ ?_⟩
  · rw [OperationalSetup.stateOfFreq_inl, condEventProb_def,
      div_mul_cancel₀ _ (ne_of_gt (hE1.2.2 x.1)), Finset.inter_comm, hE2.1 x]
  · rw [OperationalSetup.stateOfFreq_inr, condEventProb_def,
      div_mul_cancel₀ _ (ne_of_gt (OperationalSetup.prob_conjMeasEvent_conjMeasOf_pos hE1 s)),
      OperationalSetup.prob_conjOutcomeEvent_inter_conjMeasEvent_eq hE2 s.1]
  · have hm : eventProb p (S.conjMeasEvent (S.conjMeasOf s)) = 0 :=
      hE1.1 (S.conjMeasOf s) (OperationalSetup.mem_impossibleOutcomeConj.1 hs).2
    have hle : eventProb p (S.conjOutcomeEvent s) ≤
        eventProb p (S.conjMeasEvent (S.conjMeasOf s)) := by
      rw [← OperationalSetup.prob_conjOutcomeEvent_inter_conjMeasEvent_eq hE2 s]
      exact eventProb_mono p Finset.inter_subset_right
    linarith [eventProb_nonneg p (S.conjOutcomeEvent s)]

/-! ### Deviation (D4): Lattice Meet vs. Orthocomplement and Join -/

/-- **(D4), part 1 (vanishing of conflicting meets)**: whenever a conjunction $s \subseteq I^M$
contains two distinct outcomes of the same measurement, the meet $\bigwedge_{x \in s} E_x$ is
$\bot$ and its quantum trace vanishes in every state $\Psi$. -/
theorem quantumTrace_iInf_eq_zero_of_conflict (S : OperationalSetup)
    (Ψ : EuclideanSpace ℝ S.ChoiceIdx) {s : Finset S.OutcomeIdx}
    {x y : S.OutcomeIdx} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) (hmeas : x.1 = y.1) :
    quantumTrace Ψ (subspaceProjOp (⨅ z ∈ s, S.outcomeSubspace z)) = 0 := by
  rcases x with ⟨rx, ix⟩
  rcases y with ⟨ry, iy⟩
  dsimp only at hmeas
  subst hmeas
  have hiy : ix ≠ iy := fun h ↦ hne (by subst h; rfl)
  let x' : S.OutcomeIdx := ⟨rx, ix⟩
  let y' : S.OutcomeIdx := ⟨rx, iy⟩
  have horth : S.outcomeSubspace x' ⟂ S.outcomeSubspace y' :=
    S.outcomeSubspace_orthogonal hiy
  have hle : (⨅ z ∈ s, S.outcomeSubspace z) ≤
      S.outcomeSubspace x' ⊓ S.outcomeSubspace y' :=
    le_inf (iInf₂_le x' hx) (iInf₂_le y' hy)
  have hbot : (⨅ z ∈ s, S.outcomeSubspace z) = ⊥ :=
    le_bot_iff.1 (hle.trans horth.disjoint.eq_bot.le)
  rw [hbot, quantumTrace_subspaceProjOp, Submodule.starProjection_bot]
  simp

/-- Atom of `biasedCoinSetup` where the coin toss measurement is not performed (weight `1/2`). -/
def coinHalfAtom0 : biasedCoinSetup.Atom := (fun _ ↦ false, fun _ ↦ false)

/-- Atom of `biasedCoinSetup` where the coin toss yields Heads (weight `2/5`). -/
def coinHalfAtomH : biasedCoinSetup.Atom := (fun x ↦ decide (x = coinHeadsIdx), fun _ ↦ true)

/-- Atom of `biasedCoinSetup` where the coin toss yields Tails (weight `1/10`). -/
def coinHalfAtomT : biasedCoinSetup.Atom := (fun x ↦ decide (x = coinTailsIdx), fun _ ↦ true)

/-- Probability weight on `biasedCoinSetup.Atom` realizing `coinStateH` with $p(a_0) = 1/2$. -/
noncomputable def coinHalfWeight (a : biasedCoinSetup.Atom) : ℝ :=
  (if a = coinHalfAtom0 then (1 / 2 : ℝ) else 0) +
  (if a = coinHalfAtomH then (2 / 5 : ℝ) else 0) +
  (if a = coinHalfAtomT then (1 / 10 : ℝ) else 0)

/-- Relative frequency function on `biasedCoinSetup` performing measurement $a_0$ with probability
$1/2$ and realizing state $\vec{Z}_H = (0.8, 0.2, 0)$. -/
noncomputable def coinHalfFreq : biasedCoinSetup.RelFreqFunc :=
  simplexOfFun coinHalfWeight
    (fun _ ↦ by dsimp only [coinHalfWeight]; positivity)
    (by
      dsimp only [coinHalfWeight]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num)

private lemma eventProb_coinHalfFreq (E : biasedCoinSetup.Event) :
    eventProb coinHalfFreq E =
      (if coinHalfAtom0 ∈ E then (1 / 2 : ℝ) else 0) +
      (if coinHalfAtomH ∈ E then (2 / 5 : ℝ) else 0) +
      (if coinHalfAtomT ∈ E then (1 / 10 : ℝ) else 0) := by
  rw [eventProb_def]
  have hw : ∀ a, coinHalfFreq.weights a = coinHalfWeight a := simplexOfFun_weights _ _ _
  simp_rw [hw, coinHalfWeight, Finset.sum_add_distrib, Finset.sum_ite_eq']

private lemma eventProb_coinHalfFreq_measEvent :
    eventProb coinHalfFreq (biasedCoinSetup.measEvent 0) = 1 / 2 := by
  rw [eventProb_coinHalfFreq]
  have h0 : coinHalfAtom0 ∉ biasedCoinSetup.measEvent 0 := by simp [coinHalfAtom0]
  have hH : coinHalfAtomH ∈ biasedCoinSetup.measEvent 0 := by simp [coinHalfAtomH]
  have hT : coinHalfAtomT ∈ biasedCoinSetup.measEvent 0 := by simp [coinHalfAtomT]
  simp [h0, hH, hT]; norm_num

private lemma eventProb_coinHalfFreq_heads_inter_meas :
    eventProb coinHalfFreq
        (biasedCoinSetup.outcomeEvent coinHeadsIdx ∩ biasedCoinSetup.measEvent 0) = 2 / 5 := by
  rw [eventProb_coinHalfFreq]
  have h0 : coinHalfAtom0 ∉
      biasedCoinSetup.outcomeEvent coinHeadsIdx ∩ biasedCoinSetup.measEvent 0 := by
    simp [coinHalfAtom0]
  have hH : coinHalfAtomH ∈
      biasedCoinSetup.outcomeEvent coinHeadsIdx ∩ biasedCoinSetup.measEvent 0 := by
    simp [coinHalfAtomH]
  have hT : coinHalfAtomT ∉
      biasedCoinSetup.outcomeEvent coinHeadsIdx ∩ biasedCoinSetup.measEvent 0 := by
    simp [coinHalfAtomT]
  simp [h0, hH, hT]

private lemma eventProb_coinHalfFreq_tails_inter_meas :
    eventProb coinHalfFreq
        (biasedCoinSetup.outcomeEvent coinTailsIdx ∩ biasedCoinSetup.measEvent 0) = 1 / 10 := by
  rw [eventProb_coinHalfFreq]
  have h0 : coinHalfAtom0 ∉
      biasedCoinSetup.outcomeEvent coinTailsIdx ∩ biasedCoinSetup.measEvent 0 := by
    simp [coinHalfAtom0]
  have hH : coinHalfAtomH ∉
      biasedCoinSetup.outcomeEvent coinTailsIdx ∩ biasedCoinSetup.measEvent 0 := by
    simp [coinHalfAtomH]
  have hT : coinHalfAtomT ∈
      biasedCoinSetup.outcomeEvent coinTailsIdx ∩ biasedCoinSetup.measEvent 0 := by
    simp [coinHalfAtomT]
  simp [h0, hH, hT]

/-- `coinHalfFreq` satisfies **(E1)** on `biasedCoinSetup`. -/
theorem coinHalfFreq_satisfiesE1 : biasedCoinSetup.SatisfiesE1 coinHalfFreq := by
  rw [OperationalSetup.SatisfiesE1_def]
  refine ⟨fun P hP ↦ ?_, fun P hP ↦ ?_, fun r ↦ ?_⟩
  · have hmt : biasedCoinSetup.impossibleMeas = ∅ := rfl
    rw [hmt] at hP
    exact (Finset.notMem_empty P hP).elim
  · rw [biasedCoinSetup_possibleMeas_eq_empty] at hP
    exact (Finset.notMem_empty P hP).elim
  · have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    rw [eventProb_coinHalfFreq_measEvent]
    norm_num

/-- `coinHalfFreq` satisfies **(E2)** on `biasedCoinSetup`. -/
theorem coinHalfFreq_satisfiesE2 : biasedCoinSetup.SatisfiesE2 coinHalfFreq := by
  rw [OperationalSetup.SatisfiesE2_def]
  refine ⟨fun x ↦ ?_, fun x y hxy hne ↦ ?_, fun r ↦ ?_, fun P hP ↦ ?_⟩
  · rw [eventProb_coinHalfFreq, eventProb_coinHalfFreq]
    rcases x with ⟨r, i⟩
    have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    have h0_out : coinHalfAtom0 ∉ biasedCoinSetup.outcomeEvent ⟨0, i⟩ := by simp [coinHalfAtom0]
    have h0_in : coinHalfAtom0 ∉
        biasedCoinSetup.measEvent 0 ∩ biasedCoinSetup.outcomeEvent ⟨0, i⟩ :=
      fun h ↦ h0_out (Finset.mem_inter.1 h).2
    have hH_m : coinHalfAtomH ∈ biasedCoinSetup.measEvent 0 := by simp [coinHalfAtomH]
    have hT_m : coinHalfAtomT ∈ biasedCoinSetup.measEvent 0 := by simp [coinHalfAtomT]
    simp only [h0_in, h0_out, ↓reduceIte, zero_add]
    fin_cases i
    · have hH_o : coinHalfAtomH ∈ biasedCoinSetup.outcomeEvent coinHeadsIdx := by
        simp [coinHalfAtomH]
      have hT_o : coinHalfAtomT ∉ biasedCoinSetup.outcomeEvent coinHeadsIdx := by
        simp [coinHalfAtomT]
      change (if coinHalfAtomH ∈
            biasedCoinSetup.measEvent 0 ∩ biasedCoinSetup.outcomeEvent coinHeadsIdx
          then (2 / 5 : ℝ) else 0) +
        (if coinHalfAtomT ∈
            biasedCoinSetup.measEvent 0 ∩ biasedCoinSetup.outcomeEvent coinHeadsIdx
          then (1 / 10 : ℝ) else 0) =
        (if coinHalfAtomH ∈ biasedCoinSetup.outcomeEvent coinHeadsIdx then 2 / 5 else 0) +
        (if coinHalfAtomT ∈ biasedCoinSetup.outcomeEvent coinHeadsIdx then 1 / 10 else 0)
      simp [hH_m, hH_o, hT_o]
    · have hH_o : coinHalfAtomH ∉ biasedCoinSetup.outcomeEvent coinTailsIdx := by
        simp [coinHalfAtomH]
      have hT_o : coinHalfAtomT ∈ biasedCoinSetup.outcomeEvent coinTailsIdx := by
        simp [coinHalfAtomT]
      change (if coinHalfAtomH ∈
            biasedCoinSetup.measEvent 0 ∩ biasedCoinSetup.outcomeEvent coinTailsIdx
          then (2 / 5 : ℝ) else 0) +
        (if coinHalfAtomT ∈
            biasedCoinSetup.measEvent 0 ∩ biasedCoinSetup.outcomeEvent coinTailsIdx
          then (1 / 10 : ℝ) else 0) =
        (if coinHalfAtomH ∈ biasedCoinSetup.outcomeEvent coinTailsIdx then 2 / 5 else 0) +
        (if coinHalfAtomT ∈ biasedCoinSetup.outcomeEvent coinTailsIdx then 1 / 10 else 0)
      simp [hT_m, hH_o, hT_o]
  · rw [eventProb_coinHalfFreq]
    have h0 : coinHalfAtom0 ∉
        biasedCoinSetup.outcomeEvent x ∩ biasedCoinSetup.outcomeEvent y := by
      simp [coinHalfAtom0]
    have hH : coinHalfAtomH ∉
        biasedCoinSetup.outcomeEvent x ∩ biasedCoinSetup.outcomeEvent y := by
      rw [Finset.mem_inter, OperationalSetup.mem_outcomeEvent, OperationalSetup.mem_outcomeEvent]
      rintro ⟨hx, hy⟩
      simp only [coinHalfAtomH, decide_eq_true_eq] at hx hy
      exact hne (by rw [hx, hy])
    have hT : coinHalfAtomT ∉
        biasedCoinSetup.outcomeEvent x ∩ biasedCoinSetup.outcomeEvent y := by
      rw [Finset.mem_inter, OperationalSetup.mem_outcomeEvent, OperationalSetup.mem_outcomeEvent]
      rintro ⟨hx, hy⟩
      simp only [coinHalfAtomT, decide_eq_true_eq] at hx hy
      exact hne (by rw [hx, hy])
    simp [h0, hH, hT]
  · have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    rw [Fin.sum_univ_two, condEventProb_def, condEventProb_def]
    change eventProb coinHalfFreq
          (biasedCoinSetup.outcomeEvent coinHeadsIdx ∩ biasedCoinSetup.measEvent 0) /
          eventProb coinHalfFreq (biasedCoinSetup.measEvent 0) +
        eventProb coinHalfFreq
          (biasedCoinSetup.outcomeEvent coinTailsIdx ∩ biasedCoinSetup.measEvent 0) /
          eventProb coinHalfFreq (biasedCoinSetup.measEvent 0) = 1
    rw [eventProb_coinHalfFreq_heads_inter_meas, eventProb_coinHalfFreq_tails_inter_meas,
      eventProb_coinHalfFreq_measEvent]
    norm_num
  · rw [biasedCoinSetup_possibleMeas_eq_empty] at hP
    exact (Finset.notMem_empty P hP).elim

/-- The state vector induced by `coinHalfFreq` is $\vec{Z}_H = (0.8, 0.2, 0)$. -/
theorem stateOfFreq_coinHalfFreq :
    biasedCoinSetup.stateOfFreq coinHalfFreq = coinStateH := by
  ext (⟨r, i⟩ | s)
  · have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    rw [OperationalSetup.stateOfFreq_inl, condEventProb_def]
    fin_cases i
    · change eventProb coinHalfFreq
          (biasedCoinSetup.outcomeEvent coinHeadsIdx ∩ biasedCoinSetup.measEvent 0) /
          eventProb coinHalfFreq (biasedCoinSetup.measEvent 0) =
        coinStateH (Sum.inl coinHeadsIdx)
      rw [eventProb_coinHalfFreq_heads_inter_meas, eventProb_coinHalfFreq_measEvent,
        coinStateH_def, coinVec_heads]
      norm_num
    · change eventProb coinHalfFreq
          (biasedCoinSetup.outcomeEvent coinTailsIdx ∩ biasedCoinSetup.measEvent 0) /
          eventProb coinHalfFreq (biasedCoinSetup.measEvent 0) =
        coinStateH (Sum.inl coinTailsIdx)
      rw [eventProb_coinHalfFreq_tails_inter_meas, eventProb_coinHalfFreq_measEvent,
        coinStateH_def, coinVec_tails]
      norm_num
  · have hconf := biasedCoinSetup.mem_conflictConj_of_possibleMeas_empty
      biasedCoinSetup_possibleMeas_eq_empty s
    rw [coinStateH_def, coinVec_inr, OperationalSetup.stateOfFreq_inr, condEventProb_def,
      OperationalSetup.prob_conjOutcomeEvent_inter_conjMeasEvent_eq coinHalfFreq_satisfiesE2 s.1,
      OperationalSetup.prob_conjOutcomeEvent_eq_zero_of_mem_conflictConj
        coinHalfFreq_satisfiesE2 hconf, zero_div]

/-- **(D4), part 2 (orthocomplement vs. classical negation)**: On `biasedCoinSetup` with
`coinHalfFreq`, **(E1)–(E3)** hold with state $\vec{Z}_H = (0.8, 0.2, 0)$, yet for **every** unit
vector $\Psi$ representing $\vec{Z}_H$, the quantum trace of the orthocomplement $(E_H)^\perp$
is $1/5$ whereas the classical probability of the negation $\neg X_H$ is $3/5$. -/
theorem outcomeSubspace_orthocomplement_prob_ne_neg_prob :
    biasedCoinSetup.SatisfiesE1 coinHalfFreq ∧
    biasedCoinSetup.SatisfiesE2 coinHalfFreq ∧
    biasedCoinSetup.SatisfiesE3With coinHalfFreq coinStateH ∧
    (∃ Ψ : EuclideanSpace ℝ biasedCoinSetup.ChoiceIdx, ‖Ψ‖ = 1 ∧
      ∀ x : biasedCoinSetup.OutcomeIdx,
        quantumTrace Ψ (subspaceProjOp (biasedCoinSetup.outcomeSubspace x)) =
          coinStateH (Sum.inl x)) ∧
    ∀ Ψ : EuclideanSpace ℝ biasedCoinSetup.ChoiceIdx,
      ‖Ψ‖ = 1 →
      (∀ x : biasedCoinSetup.OutcomeIdx,
        quantumTrace Ψ (subspaceProjOp (biasedCoinSetup.outcomeSubspace x)) =
          coinStateH (Sum.inl x)) →
      quantumTrace Ψ (subspaceProjOp (biasedCoinSetup.outcomeSubspace coinHeadsIdx)ᗮ) = 1 / 5 ∧
      eventProb coinHalfFreq (Finset.univ \ biasedCoinSetup.outcomeEvent coinHeadsIdx) = 3 / 5 ∧
      quantumTrace Ψ (subspaceProjOp (biasedCoinSetup.outcomeSubspace coinHeadsIdx)ᗮ) ≠
        eventProb coinHalfFreq (Finset.univ \ biasedCoinSetup.outcomeEvent coinHeadsIdx) := by
  have he3 : biasedCoinSetup.SatisfiesE3With coinHalfFreq coinStateH := by
    rw [← stateOfFreq_coinHalfFreq]
    exact satisfiesE3With_stateOfFreq coinHalfFreq_satisfiesE1 coinHalfFreq_satisfiesE2
  have hex : ∃ Ψ : EuclideanSpace ℝ biasedCoinSetup.ChoiceIdx, ‖Ψ‖ = 1 ∧
      ∀ x : biasedCoinSetup.OutcomeIdx,
        quantumTrace Ψ (subspaceProjOp (biasedCoinSetup.outcomeSubspace x)) =
          coinStateH (Sum.inl x) := by
    have hmem : coinStateH ∈ biasedCoinSetup.vertexHullPolytope := by
      rw [← biasedCoinSetup.phiPolytope_eq_vertexHullPolytope_of_possibleMeas_empty
        biasedCoinSetup_possibleMeas_eq_empty]
      exact coinStateH_mem_phiPolytope
    rcases biasedCoinSetup.exists_unitVec_quantumTrace_eq_of_mem_vertexHullPolytope hmem with
      ⟨Ψ, hnorm, h1, _⟩
    exact ⟨Ψ, hnorm, h1⟩
  refine ⟨coinHalfFreq_satisfiesE1, coinHalfFreq_satisfiesE2, he3, hex, ?_⟩
  intro Ψ hnorm hrep
  have htrace :
      quantumTrace Ψ (subspaceProjOp (biasedCoinSetup.outcomeSubspace coinHeadsIdx)ᗮ) = 1 / 5 := by
    rw [quantumTrace_subspaceProjOp_orthocomplement, hnorm, hrep coinHeadsIdx, coinStateH_def,
      coinVec_heads]
    norm_num
  have hneg :
      eventProb coinHalfFreq (Finset.univ \ biasedCoinSetup.outcomeEvent coinHeadsIdx) = 3 / 5 := by
    rw [eventProb_coinHalfFreq]
    have h0 : coinHalfAtom0 ∈ Finset.univ \ biasedCoinSetup.outcomeEvent coinHeadsIdx := by
      simp [coinHalfAtom0]
    have hH : coinHalfAtomH ∉ Finset.univ \ biasedCoinSetup.outcomeEvent coinHeadsIdx := by
      simp [coinHalfAtomH]
    have hT : coinHalfAtomT ∈ Finset.univ \ biasedCoinSetup.outcomeEvent coinHeadsIdx := by
      simp [coinHalfAtomT]
    simp [h0, hH, hT]; norm_num
  refine ⟨htrace, hneg, ?_⟩
  rw [htrace, hneg]
  norm_num

/-- Atom of `incompatTwoMeasSetup` performing measurement $0$ with outcome $0$ (weight `1/2`). -/
def twoMeasHalfAtom0 : incompatTwoMeasSetup.Atom :=
  (fun x ↦ decide (x = ⟨0, 0⟩), fun r ↦ decide (r = 0))

/-- Atom of `incompatTwoMeasSetup` performing measurement $1$ with outcome $1$ (weight `1/2`). -/
def twoMeasHalfAtom1 : incompatTwoMeasSetup.Atom :=
  (fun x ↦ decide (x = ⟨1, 1⟩), fun r ↦ decide (r = 1))

/-- Probability weight on `incompatTwoMeasSetup.Atom` assigning `1/2` to each of
`twoMeasHalfAtom0` and `twoMeasHalfAtom1`. -/
noncomputable def twoMeasHalfWeight (a : incompatTwoMeasSetup.Atom) : ℝ :=
  (if a = twoMeasHalfAtom0 then (1 / 2 : ℝ) else 0) +
  (if a = twoMeasHalfAtom1 then (1 / 2 : ℝ) else 0)

/-- Relative frequency function on `incompatTwoMeasSetup` realizing $(1, 0; 0, 1)$ while
executing measurements $0$ and $1$ separately with probability $1/2$ each. -/
noncomputable def twoMeasHalfFreq : incompatTwoMeasSetup.RelFreqFunc :=
  simplexOfFun twoMeasHalfWeight
    (fun _ ↦ by dsimp only [twoMeasHalfWeight]; positivity)
    (by
      dsimp only [twoMeasHalfWeight]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num)

private lemma eventProb_twoMeasHalfFreq (E : incompatTwoMeasSetup.Event) :
    eventProb twoMeasHalfFreq E =
      (if twoMeasHalfAtom0 ∈ E then (1 / 2 : ℝ) else 0) +
      (if twoMeasHalfAtom1 ∈ E then (1 / 2 : ℝ) else 0) := by
  rw [eventProb_def]
  have hw : ∀ a, twoMeasHalfFreq.weights a = twoMeasHalfWeight a := simplexOfFun_weights _ _ _
  simp_rw [hw, twoMeasHalfWeight, Finset.sum_add_distrib, Finset.sum_ite_eq']

private lemma eventProb_twoMeasHalfFreq_measEvent (r : Fin incompatTwoMeasSetup.numMeas) :
    eventProb twoMeasHalfFreq (incompatTwoMeasSetup.measEvent r) = 1 / 2 := by
  rw [eventProb_twoMeasHalfFreq]
  fin_cases r
  · have h0 : twoMeasHalfAtom0 ∈ incompatTwoMeasSetup.measEvent 0 := by simp [twoMeasHalfAtom0]
    have h1 : twoMeasHalfAtom1 ∉ incompatTwoMeasSetup.measEvent 0 := by simp [twoMeasHalfAtom1]
    simp [h0, h1]
  · have h0 : twoMeasHalfAtom0 ∉ incompatTwoMeasSetup.measEvent 1 := by simp [twoMeasHalfAtom0]
    have h1 : twoMeasHalfAtom1 ∈ incompatTwoMeasSetup.measEvent 1 := by simp [twoMeasHalfAtom1]
    simp [h0, h1]

/-- `twoMeasHalfFreq` satisfies **(E1)** on `incompatTwoMeasSetup`. -/
theorem twoMeasHalfFreq_satisfiesE1 : incompatTwoMeasSetup.SatisfiesE1 twoMeasHalfFreq := by
  rw [OperationalSetup.SatisfiesE1_def]
  refine ⟨fun P hP ↦ ?_, fun P hP ↦ ?_, fun r ↦ ?_⟩
  · have hP_eq : P = ({0, 1} : Finset (Fin 2)) := by
      simpa [incompatTwoMeasSetup_impossibleMeas] using hP
    subst hP_eq
    rw [eventProb_twoMeasHalfFreq]
    have h0 : twoMeasHalfAtom0 ∉ incompatTwoMeasSetup.conjMeasEvent {0, 1} := by
      simp [twoMeasHalfAtom0]
    have h1 : twoMeasHalfAtom1 ∉ incompatTwoMeasSetup.conjMeasEvent {0, 1} := by
      simp [twoMeasHalfAtom1]
    simp [h0, h1]
  · rw [incompatTwoMeasSetup_possibleMeas_eq_empty] at hP
    exact (Finset.notMem_empty P hP).elim
  · rw [eventProb_twoMeasHalfFreq_measEvent]; norm_num

private lemma twoMeasHalf_inter_eq (r : Fin incompatTwoMeasSetup.numMeas)
    (i : Fin (incompatTwoMeasSetup.numOutcomes r)) :
    eventProb twoMeasHalfFreq
        (incompatTwoMeasSetup.outcomeEvent ⟨r, i⟩ ∩ incompatTwoMeasSetup.measEvent r) =
      if (r.1 = 0 ∧ i.1 = 0) ∨ (r.1 = 1 ∧ i.1 = 1) then (1 / 2 : ℝ) else 0 := by
  rw [eventProb_twoMeasHalfFreq]
  fin_cases r <;> fin_cases i
  · have h0 : twoMeasHalfAtom0 ∈
        incompatTwoMeasSetup.outcomeEvent ⟨0, 0⟩ ∩ incompatTwoMeasSetup.measEvent 0 := by
      simp [twoMeasHalfAtom0]
    have h1 : twoMeasHalfAtom1 ∉
        incompatTwoMeasSetup.outcomeEvent ⟨0, 0⟩ ∩ incompatTwoMeasSetup.measEvent 0 := by
      simp [twoMeasHalfAtom1]
    simp [h0, h1]
  · have h0 : twoMeasHalfAtom0 ∉
        incompatTwoMeasSetup.outcomeEvent ⟨0, 1⟩ ∩ incompatTwoMeasSetup.measEvent 0 := by
      simp [twoMeasHalfAtom0]
    have h1 : twoMeasHalfAtom1 ∉
        incompatTwoMeasSetup.outcomeEvent ⟨0, 1⟩ ∩ incompatTwoMeasSetup.measEvent 0 := by
      simp [twoMeasHalfAtom1]
    simp [h0, h1]
  · have h0 : twoMeasHalfAtom0 ∉
        incompatTwoMeasSetup.outcomeEvent ⟨1, 0⟩ ∩ incompatTwoMeasSetup.measEvent 1 := by
      simp [twoMeasHalfAtom0]
    have h1 : twoMeasHalfAtom1 ∉
        incompatTwoMeasSetup.outcomeEvent ⟨1, 0⟩ ∩ incompatTwoMeasSetup.measEvent 1 := by
      simp [twoMeasHalfAtom1]
    simp [h0, h1]
  · have h0 : twoMeasHalfAtom0 ∉
        incompatTwoMeasSetup.outcomeEvent ⟨1, 1⟩ ∩ incompatTwoMeasSetup.measEvent 1 := by
      simp [twoMeasHalfAtom0]
    have h1 : twoMeasHalfAtom1 ∈
        incompatTwoMeasSetup.outcomeEvent ⟨1, 1⟩ ∩ incompatTwoMeasSetup.measEvent 1 := by
      simp [twoMeasHalfAtom1]
    simp [h0, h1]

/-- `twoMeasHalfFreq` satisfies **(E2)** on `incompatTwoMeasSetup`. -/
theorem twoMeasHalfFreq_satisfiesE2 : incompatTwoMeasSetup.SatisfiesE2 twoMeasHalfFreq := by
  rw [OperationalSetup.SatisfiesE2_def]
  refine ⟨fun x ↦ ?_, fun x y _ hne ↦ ?_, fun r ↦ ?_, fun P hP ↦ ?_⟩
  · rw [Finset.inter_comm, twoMeasHalf_inter_eq, eventProb_twoMeasHalfFreq]
    rcases x with ⟨r, i⟩
    fin_cases r <;> fin_cases i <;>
      simp [twoMeasHalfAtom0, twoMeasHalfAtom1]
  · rw [eventProb_twoMeasHalfFreq]
    have h0 : twoMeasHalfAtom0 ∉
        incompatTwoMeasSetup.outcomeEvent x ∩ incompatTwoMeasSetup.outcomeEvent y := by
      rw [Finset.mem_inter, OperationalSetup.mem_outcomeEvent, OperationalSetup.mem_outcomeEvent]
      rintro ⟨hx, hy⟩
      simp only [twoMeasHalfAtom0, decide_eq_true_eq] at hx hy
      exact hne (by rw [hx, hy])
    have h1 : twoMeasHalfAtom1 ∉
        incompatTwoMeasSetup.outcomeEvent x ∩ incompatTwoMeasSetup.outcomeEvent y := by
      rw [Finset.mem_inter, OperationalSetup.mem_outcomeEvent, OperationalSetup.mem_outcomeEvent]
      rintro ⟨hx, hy⟩
      simp only [twoMeasHalfAtom1, decide_eq_true_eq] at hx hy
      exact hne (by rw [hx, hy])
    simp [h0, h1]
  · rw [Fin.sum_univ_two, condEventProb_def, condEventProb_def,
      eventProb_twoMeasHalfFreq_measEvent, twoMeasHalf_inter_eq, twoMeasHalf_inter_eq]
    fin_cases r <;> norm_num
  · rw [incompatTwoMeasSetup_possibleMeas_eq_empty] at hP
    exact (Finset.notMem_empty P hP).elim

/-- **(D4), part 3 (lattice join vs. classical disjunction)**: On `incompatTwoMeasSetup` with
`twoMeasHalfFreq`, **(E1)–(E3)** hold, yet for **every** unit vector $\Psi$ representing
`incompatTwoMeasSetup.stateOfFreq twoMeasHalfFreq`, the quantum trace of the subspace join
$E_0^0 \vee E_1^0$ equals $1$ whereas the classical probability of the disjunction
$X_0^0 \vee X_1^0$ equals $1/2$. -/
theorem outcomeSubspace_sup_prob_ne_disj_prob :
    let Z := incompatTwoMeasSetup.stateOfFreq twoMeasHalfFreq
    incompatTwoMeasSetup.SatisfiesE1 twoMeasHalfFreq ∧
    incompatTwoMeasSetup.SatisfiesE2 twoMeasHalfFreq ∧
    incompatTwoMeasSetup.SatisfiesE3With twoMeasHalfFreq Z ∧
    (∃ Ψ : EuclideanSpace ℝ incompatTwoMeasSetup.ChoiceIdx, ‖Ψ‖ = 1 ∧
      ∀ x : incompatTwoMeasSetup.OutcomeIdx,
        quantumTrace Ψ (subspaceProjOp (incompatTwoMeasSetup.outcomeSubspace x)) = Z (Sum.inl x)) ∧
    ∀ Ψ : EuclideanSpace ℝ incompatTwoMeasSetup.ChoiceIdx,
      ‖Ψ‖ = 1 →
      (∀ x : incompatTwoMeasSetup.OutcomeIdx,
        quantumTrace Ψ (subspaceProjOp (incompatTwoMeasSetup.outcomeSubspace x)) =
          Z (Sum.inl x)) →
      quantumTrace Ψ
          (subspaceProjOp (incompatTwoMeasSetup.outcomeSubspace ⟨0, 0⟩ ⊔
            incompatTwoMeasSetup.outcomeSubspace ⟨1, 0⟩)) = 1 ∧
      eventProb twoMeasHalfFreq
          (incompatTwoMeasSetup.outcomeEvent ⟨0, 0⟩ ∪
            incompatTwoMeasSetup.outcomeEvent ⟨1, 0⟩) = 1 / 2 ∧
      quantumTrace Ψ
          (subspaceProjOp (incompatTwoMeasSetup.outcomeSubspace ⟨0, 0⟩ ⊔
            incompatTwoMeasSetup.outcomeSubspace ⟨1, 0⟩)) ≠
        eventProb twoMeasHalfFreq
          (incompatTwoMeasSetup.outcomeEvent ⟨0, 0⟩ ∪
            incompatTwoMeasSetup.outcomeEvent ⟨1, 0⟩) := by
  intro Z
  have he3 : incompatTwoMeasSetup.SatisfiesE3With twoMeasHalfFreq Z :=
    satisfiesE3With_stateOfFreq twoMeasHalfFreq_satisfiesE1 twoMeasHalfFreq_satisfiesE2
  have hz_eq : Z = incompatTwoMeasSetup.binaryVertexOfChoice (fun r ↦ if r = 0 then 0 else 1) := by
    ext (⟨r, i⟩ | s)
    · dsimp only [Z]
      rw [OperationalSetup.stateOfFreq_inl, condEventProb_def,
        eventProb_twoMeasHalfFreq_measEvent, twoMeasHalf_inter_eq,
        OperationalSetup.binaryVertexOfChoice_inl]
      fin_cases r <;> fin_cases i <;> simp
    · have hconf := incompatTwoMeasSetup.mem_conflictConj_of_possibleMeas_empty
        incompatTwoMeasSetup_possibleMeas_eq_empty s
      dsimp only [Z]
      rw [OperationalSetup.stateOfFreq_inr, condEventProb_def,
        OperationalSetup.prob_conjOutcomeEvent_inter_conjMeasEvent_eq twoMeasHalfFreq_satisfiesE2
          s.1,
        OperationalSetup.prob_conjOutcomeEvent_eq_zero_of_mem_conflictConj
          twoMeasHalfFreq_satisfiesE2 hconf,
        zero_div]
      have hwb : incompatTwoMeasSetup.binaryVertexOfChoice (fun r ↦ if r = 0 then 0 else 1) ∈
          incompatTwoMeasSetup.phiPolytope :=
        (OperationalSetup.mem_binaryVertices_iff.1
          (incompatTwoMeasSetup.binaryVertexOfChoice_mem_binaryVertices _)).1
      exact ((OperationalSetup.mem_phiPolytope_iff.1 hwb).2.2.2 s hconf).symm
  have hz00 : Z (Sum.inl ⟨0, 0⟩) = 1 := by
    rw [hz_eq, OperationalSetup.binaryVertexOfChoice_inl]; simp
  have hex : ∃ Ψ : EuclideanSpace ℝ incompatTwoMeasSetup.ChoiceIdx, ‖Ψ‖ = 1 ∧
      ∀ x : incompatTwoMeasSetup.OutcomeIdx,
        quantumTrace Ψ (subspaceProjOp (incompatTwoMeasSetup.outcomeSubspace x)) =
          Z (Sum.inl x) := by
    have hZ_vh : Z ∈ incompatTwoMeasSetup.vertexHullPolytope := by
      rw [hz_eq]
      exact subset_convexHull ℝ incompatTwoMeasSetup.binaryVertices
        (incompatTwoMeasSetup.binaryVertexOfChoice_mem_binaryVertices _)
    rcases incompatTwoMeasSetup.exists_unitVec_quantumTrace_eq_of_mem_vertexHullPolytope
        hZ_vh with ⟨Ψ, hnorm, h1, _⟩
    exact ⟨Ψ, hnorm, h1⟩
  refine ⟨twoMeasHalfFreq_satisfiesE1, twoMeasHalfFreq_satisfiesE2, he3, hex, ?_⟩
  intro Ψ hnorm hrep
  let E0 := incompatTwoMeasSetup.outcomeSubspace ⟨0, 0⟩
  let E1 := incompatTwoMeasSetup.outcomeSubspace ⟨1, 0⟩
  have hnorm_E0 : ‖E0.starProjection Ψ‖ ^ 2 = 1 := by
    rw [← quantumTrace_subspaceProjOp, hrep ⟨0, 0⟩, hz00]
  have hnorm_orth : ‖E0ᗮ.starProjection Ψ‖ ^ 2 = 0 := by
    have hsq := Submodule.norm_sq_eq_add_norm_sq_starProjection Ψ E0
    rw [hnorm, hnorm_E0] at hsq
    linarith
  have horth0 : E0ᗮ.starProjection Ψ = 0 :=
    norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_orth)
  have hproj_eq : E0.starProjection Ψ = Ψ := by
    have hsum := E0.starProjection_add_starProjection_orthogonal Ψ
    rw [horth0, add_zero] at hsum
    exact hsum
  have hmem_E0 : Ψ ∈ E0 := by
    rw [← hproj_eq]; exact E0.starProjection_apply_mem Ψ
  have hmem_sup : Ψ ∈ E0 ⊔ E1 := Submodule.mem_sup_left hmem_E0
  have hsup_prob : quantumTrace Ψ (subspaceProjOp (E0 ⊔ E1)) = 1 := by
    rw [quantumTrace_subspaceProjOp, (Submodule.starProjection_eq_self_iff).2 hmem_sup, hnorm,
      one_pow]
  have hdisj_prob :
      eventProb twoMeasHalfFreq
          (incompatTwoMeasSetup.outcomeEvent ⟨0, 0⟩ ∪
            incompatTwoMeasSetup.outcomeEvent ⟨1, 0⟩) = 1 / 2 := by
    rw [eventProb_twoMeasHalfFreq]
    have h0 : twoMeasHalfAtom0 ∈
        incompatTwoMeasSetup.outcomeEvent ⟨0, 0⟩ ∪ incompatTwoMeasSetup.outcomeEvent ⟨1, 0⟩ := by
      simp [twoMeasHalfAtom0]
    have h1 : twoMeasHalfAtom1 ∉
        incompatTwoMeasSetup.outcomeEvent ⟨0, 0⟩ ∪ incompatTwoMeasSetup.outcomeEvent ⟨1, 0⟩ := by
      simp [twoMeasHalfAtom1]
    simp [h0, h1]
  refine ⟨hsup_prob, hdisj_prob, ?_⟩
  rw [hsup_prob, hdisj_prob]
  norm_num

/-! ### Deviation (D5): Pure States Agree With Mixed States Operationally, Not on $L(H)$ -/

/-- **(D5), part 1 (explicit choice-weight construction)**: For any choice weights
$\vec{\lambda}^1, \vec{\lambda}^2 \in \Lambda$ representing states $\vec{Z}_1, \vec{Z}_2 \in
\nu^*(M, S)$ and mixture weights $\mu_1, \mu_2 \ge 0$ ($\mu_1 + \mu_2 = 1$), the pure state
$\Psi_3 = \bigoplus_\vartheta \sqrt{\mu_1 \lambda_\vartheta^1 + \mu_2 \lambda_\vartheta^2}
\Psi_\vartheta$ reproduces $\vec{Z}_3 = \mu_1 \vec{Z}_1 + \mu_2 \vec{Z}_2$ and agrees with the
mixed density operator $W = \mu_1 P_{\Psi_1} + \mu_2 P_{\Psi_2}$ on all outcome subspaces $E_i^r$
and possible conjunction meets $\bigwedge_{x \in s} E_x$ ($s \in S$). -/
theorem exists_pureState_agreeing_with_mixedState_on_operational (S : OperationalSetup)
    {lam₁ lam₂ : S.ChoiceIdx → ℝ} (hlam₁ : lam₁ ∈ probSimplex S.ChoiceIdx)
    (hlam₂ : lam₂ ∈ probSimplex S.ChoiceIdx) {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (hμ : μ₁ + μ₂ = 1) :
    let Z₁ := vertexProj S.binaryVertexOfChoice lam₁
    let Z₂ := vertexProj S.binaryVertexOfChoice lam₂
    let Z₃ := μ₁ • Z₁ + μ₂ • Z₂
    let Ψ₁ := orthantMap lam₁
    let Ψ₂ := orthantMap lam₂
    let Ψ₃ := WithLp.toLp 2 (fun c : S.ChoiceIdx ↦ Real.sqrt (μ₁ * lam₁ c + μ₂ * lam₂ c))
    let W := μ₁ • pureStateOp Ψ₁ + μ₂ • pureStateOp Ψ₂
    Z₃ ∈ S.vertexHullPolytope ∧
    ‖Ψ₃‖ = 1 ∧
    (∀ x : S.OutcomeIdx,
      quantumTrace Ψ₃ (subspaceProjOp (S.outcomeSubspace x)) = Z₃ (Sum.inl x) ∧
      quantumTrace Ψ₃ (subspaceProjOp (S.outcomeSubspace x)) =
        densityTrace W (subspaceProjOp (S.outcomeSubspace x))) ∧
    (∀ s : S.possibleOutcomeConj,
      quantumTrace Ψ₃ (subspaceProjOp (⨅ x ∈ s.1, S.outcomeSubspace x)) = Z₃ (Sum.inr s) ∧
      quantumTrace Ψ₃ (subspaceProjOp (⨅ x ∈ s.1, S.outcomeSubspace x)) =
        densityTrace W (subspaceProjOp (⨅ x ∈ s.1, S.outcomeSubspace x))) := by
  intro Z₁ Z₂ Z₃ Ψ₁ Ψ₂ Ψ₃ W
  let lam₃ : S.ChoiceIdx → ℝ := fun c ↦ μ₁ * lam₁ c + μ₂ * lam₂ c
  have hlam₃ : lam₃ ∈ probSimplex S.ChoiceIdx :=
    (convex_probSimplex S.ChoiceIdx) hlam₁ hlam₂ hμ₁ hμ₂ hμ
  have hΨ₃_eq : Ψ₃ = orthantMap lam₃ := rfl
  have hZ₃_proj : vertexProj S.binaryVertexOfChoice lam₃ = Z₃ := by
    ext idx
    simp only [Z₃, Z₁, Z₂, lam₃, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vertexProj_apply,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ ↦ ?_)
    ring
  have hZ₃_mem : Z₃ ∈ S.vertexHullPolytope := by
    rw [← image_probSimplex_vertexProj_binaryVertexOfChoice S]
    exact ⟨lam₃, hlam₃, hZ₃_proj⟩
  have hnorm : ‖Ψ₃‖ = 1 := by
    have hsq : ‖Ψ₃‖ ^ 2 = 1 := by
      rw [hΨ₃_eq, EuclideanSpace.real_norm_sq_eq]
      exact (orthantMap_mem_positiveUnitOrthant hlam₃).2
    nlinarith [norm_nonneg Ψ₃]
  refine ⟨hZ₃_mem, hnorm, fun x ↦ ?_, fun s ↦ ?_⟩
  · have h1 := quantumTrace_orthantMap_outcomeSubspace S hlam₁ x
    have h2 := quantumTrace_orthantMap_outcomeSubspace S hlam₂ x
    have h3 := quantumTrace_orthantMap_outcomeSubspace S hlam₃ x
    rw [← hΨ₃_eq] at h3
    have hZ3 : Z₃ (Sum.inl x) =
        μ₁ * vertexProj S.binaryVertexOfChoice lam₁ (Sum.inl x) +
          μ₂ * vertexProj S.binaryVertexOfChoice lam₂ (Sum.inl x) := rfl
    refine ⟨h3.trans (congr_fun hZ₃_proj (Sum.inl x)), ?_⟩
    rw [densityTrace_convexCombo]
    change quantumTrace Ψ₃ (subspaceProjOp (S.outcomeSubspace x)) =
      μ₁ * quantumTrace (orthantMap lam₁) (subspaceProjOp (S.outcomeSubspace x)) +
        μ₂ * quantumTrace (orthantMap lam₂) (subspaceProjOp (S.outcomeSubspace x))
    rw [h1, h2, h3, ← hZ3, ← hZ₃_proj]
  · have h1 := quantumTrace_orthantMap_biInf_outcomeSubspace S hlam₁ s
    have h2 := quantumTrace_orthantMap_biInf_outcomeSubspace S hlam₂ s
    have h3 := quantumTrace_orthantMap_biInf_outcomeSubspace S hlam₃ s
    rw [← hΨ₃_eq] at h3
    have hZ3 : Z₃ (Sum.inr s) =
        μ₁ * vertexProj S.binaryVertexOfChoice lam₁ (Sum.inr s) +
          μ₂ * vertexProj S.binaryVertexOfChoice lam₂ (Sum.inr s) := rfl
    refine ⟨h3.trans (congr_fun hZ₃_proj (Sum.inr s)), ?_⟩
    rw [densityTrace_convexCombo]
    change quantumTrace Ψ₃ (subspaceProjOp (⨅ x ∈ s.1, S.outcomeSubspace x)) =
      μ₁ * quantumTrace (orthantMap lam₁) (subspaceProjOp (⨅ x ∈ s.1, S.outcomeSubspace x)) +
        μ₂ * quantumTrace (orthantMap lam₂) (subspaceProjOp (⨅ x ∈ s.1, S.outcomeSubspace x))
    rw [h1, h2, h3, ← hZ3, ← hZ₃_proj]

/-- **(D5), part 1 (polytope form)**: For any two states $\vec{Z}_1, \vec{Z}_2 \in \nu^*(M, S)$
and mixture weights $\mu_1, \mu_2 \ge 0$ with $\mu_1 + \mu_2 = 1$, there exist unit vectors
$\Psi_1, \Psi_2, \Psi_3$ representing $\vec{Z}_1$, $\vec{Z}_2$, and
$\mu_1 \vec{Z}_1 + \mu_2 \vec{Z}_2$ such that $P_{\Psi_3}$ agrees with
$\mu_1 P_{\Psi_1} + \mu_2 P_{\Psi_2}$ on every outcome subspace and possible conjunction meet. -/
theorem exists_pureState_agreeing_with_mixedState_of_mem_vertexHullPolytope
    (S : OperationalSetup) {Z₁ Z₂ : S.StateVec} (hZ₁ : Z₁ ∈ S.vertexHullPolytope)
    (hZ₂ : Z₂ ∈ S.vertexHullPolytope) {μ₁ μ₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂)
    (hμ : μ₁ + μ₂ = 1) :
    ∃ Ψ₁ Ψ₂ Ψ₃ : EuclideanSpace ℝ S.ChoiceIdx,
      ‖Ψ₁‖ = 1 ∧ ‖Ψ₂‖ = 1 ∧ ‖Ψ₃‖ = 1 ∧
      let W := μ₁ • pureStateOp Ψ₁ + μ₂ • pureStateOp Ψ₂
      (∀ x : S.OutcomeIdx,
        quantumTrace Ψ₃ (subspaceProjOp (S.outcomeSubspace x)) =
          (μ₁ • Z₁ + μ₂ • Z₂) (Sum.inl x) ∧
        quantumTrace Ψ₃ (subspaceProjOp (S.outcomeSubspace x)) =
          densityTrace W (subspaceProjOp (S.outcomeSubspace x))) ∧
      (∀ s : S.possibleOutcomeConj,
        quantumTrace Ψ₃ (subspaceProjOp (⨅ x ∈ s.1, S.outcomeSubspace x)) =
          (μ₁ • Z₁ + μ₂ • Z₂) (Sum.inr s) ∧
        quantumTrace Ψ₃ (subspaceProjOp (⨅ x ∈ s.1, S.outcomeSubspace x)) =
          densityTrace W (subspaceProjOp (⨅ x ∈ s.1, S.outcomeSubspace x))) := by
  rw [← image_probSimplex_vertexProj_binaryVertexOfChoice S] at hZ₁ hZ₂
  rcases hZ₁ with ⟨lam₁, hlam₁, rfl⟩
  rcases hZ₂ with ⟨lam₂, hlam₂, rfl⟩
  have h := exists_pureState_agreeing_with_mixedState_on_operational S hlam₁ hlam₂ hμ₁ hμ₂ hμ
  have hnorm₁ : ‖orthantMap lam₁‖ = 1 := by
    have hsq : ‖orthantMap lam₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]; exact (orthantMap_mem_positiveUnitOrthant hlam₁).2
    nlinarith [norm_nonneg (orthantMap lam₁)]
  have hnorm₂ : ‖orthantMap lam₂‖ = 1 := by
    have hsq : ‖orthantMap lam₂‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]; exact (orthantMap_mem_positiveUnitOrthant hlam₂).2
    nlinarith [norm_nonneg (orthantMap lam₂)]
  exact ⟨orthantMap lam₁, orthantMap lam₂, _, hnorm₁, hnorm₂, h.2.1, h.2.2.1, h.2.2.2⟩

/-- **(D5), part 2 (inequivalence over the whole subspace lattice $L(H)$)**: On
`biasedCoinSetup`, for $\Psi_1 = e_0$, $\Psi_2 = e_1$, the equal mixture $W = \frac{1}{2}
P_{\Psi_1} + \frac{1}{2} P_{\Psi_2}$ and the operationally equivalent pure state $P_{\Psi_3}$
(with $\Psi_3 = \frac{1}{\sqrt{2}}(e_0 + e_1)$) differ as density operators and disagree on the
ray subspace $K = \mathrm{span}\{\Psi_3\} \in L(H)$: $\mathrm{tr}(P_{\Psi_3} E_K) = 1 \ne 1/2 =
\mathrm{tr}(W E_K)$. -/
theorem pureStateOp_convexPureStateVec_ne_mixed_trace :
    let Ψ₁ := choiceBasisVec biasedCoinSetup coinChoice0
    let Ψ₂ := choiceBasisVec biasedCoinSetup coinChoice1
    let Ψ₃ := orthantMap (coinLam (1 / 2))
    let W := (1 / 2 : ℝ) • pureStateOp Ψ₁ + (1 / 2 : ℝ) • pureStateOp Ψ₂
    let K := ℝ ∙ Ψ₃
    pureStateOp Ψ₃ ≠ W ∧
    quantumTrace Ψ₃ (subspaceProjOp K) = 1 ∧
    densityTrace W (subspaceProjOp K) = 1 / 2 ∧
    quantumTrace Ψ₃ (subspaceProjOp K) ≠ densityTrace W (subspaceProjOp K) := by
  intro Ψ₁ Ψ₂ Ψ₃ W K
  have hc01 : coinLam (1 / 2) ∈ probSimplex biasedCoinSetup.ChoiceIdx :=
    coinLam_mem_probSimplex (by norm_num)
  have hnorm₃ : ‖Ψ₃‖ = 1 := by
    have hsq : ‖Ψ₃‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact (orthantMap_mem_positiveUnitOrthant hc01).2
    nlinarith [norm_nonneg Ψ₃]
  have hΨ₃_mem : Ψ₃ ∈ K := Submodule.subset_span (Set.mem_singleton Ψ₃)
  have hq3 : quantumTrace Ψ₃ (subspaceProjOp K) = 1 := by
    rw [quantumTrace_subspaceProjOp, (Submodule.starProjection_eq_self_iff).2 hΨ₃_mem, hnorm₃,
      one_pow]
  have hK1 : K.starProjection Ψ₁ = ⟪Ψ₃, Ψ₁⟫ • Ψ₃ :=
    Submodule.starProjection_unit_singleton ℝ hnorm₃ Ψ₁
  have hK2 : K.starProjection Ψ₂ = ⟪Ψ₃, Ψ₂⟫ • Ψ₃ :=
    Submodule.starProjection_unit_singleton ℝ hnorm₃ Ψ₂
  have hin1 : ⟪Ψ₁, Ψ₃⟫ = Real.sqrt (1 / 2) := by
    rw [euclidean_inner_eq, biasedCoinSetup_choice_sum]
    simp only [Ψ₁, Ψ₃, choiceBasisVec_apply, orthantMap_apply, coinLam_apply, coinChoice0_apply,
      coinChoice1_apply, ↓reduceIte, one_mul]
    rw [ite_eq_right coinChoice0_ne_coinChoice1.symm]
    norm_num
  have hin2 : ⟪Ψ₂, Ψ₃⟫ = Real.sqrt (1 / 2) := by
    rw [euclidean_inner_eq, biasedCoinSetup_choice_sum]
    simp only [Ψ₂, Ψ₃, choiceBasisVec_apply, orthantMap_apply, coinLam_apply, coinChoice0_apply,
      coinChoice1_apply, ↓reduceIte, one_mul]
    rw [ite_eq_right coinChoice0_ne_coinChoice1]
    norm_num
  have h31 : ⟪Ψ₃, Ψ₁⟫ = ⟪Ψ₁, Ψ₃⟫ := real_inner_comm _ _
  have h32 : ⟪Ψ₃, Ψ₂⟫ = ⟪Ψ₂, Ψ₃⟫ := real_inner_comm _ _
  have hq1 : quantumTrace Ψ₁ (subspaceProjOp K) = 1 / 2 := by
    rw [quantumTrace_subspaceProjOp_eq_inner, hK1, real_inner_smul_right, h31, hin1, ← sq,
      Real.sq_sqrt (by norm_num)]
  have hq2 : quantumTrace Ψ₂ (subspaceProjOp K) = 1 / 2 := by
    rw [quantumTrace_subspaceProjOp_eq_inner, hK2, real_inner_smul_right, h32, hin2, ← sq,
      Real.sq_sqrt (by norm_num)]
  have hW : densityTrace W (subspaceProjOp K) = 1 / 2 := by
    rw [densityTrace_convexCombo, hq1, hq2]; norm_num
  have hneq : quantumTrace Ψ₃ (subspaceProjOp K) ≠ densityTrace W (subspaceProjOp K) := by
    rw [hq3, hW]; norm_num
  refine ⟨?_, hq3, hW, hneq⟩
  intro heq
  apply hneq
  have hdt := congr_arg (fun T ↦ densityTrace T (subspaceProjOp K)) heq
  simpa using hdt

end Papers.arxiv_2309_01928
