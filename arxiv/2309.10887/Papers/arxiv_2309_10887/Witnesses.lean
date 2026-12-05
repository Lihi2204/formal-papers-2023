module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilfred Salmon, Sergii Strelchuk, Tom Gur,
   "Provable Advantage in Quantum PAC Learning", arXiv:2309.10887,
   https://arxiv.org/abs/2309.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10887.Defs
public import Papers.arxiv_2309_10887.GroverSubroutine
public import Papers.arxiv_2309_10887.ImperfectEquivalence
public import Papers.arxiv_2309_10887.IdealEquivalenceLearner
public import Papers.arxiv_2309_10887.UpperBound
public import Papers.arxiv_2309_10887.WeakPhaseOracle
public import Papers.arxiv_2309_10887.LowerBound
public import Papers.arxiv_2309_10887.KJuntas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Joint Non-Vacuity Witnesses

This module constructs concrete, non-degenerate finite-domain witnesses jointly inhabiting the
hypotheses of all headline definitions and theorems of `Papers.arxiv_2309_10887`:

* Domain `X = Fin 4`, two-level ancilla `Anc = Bool` (`Fintype.card Anc = 2`), concept class
  `C = {c : Fin 4 → Bool | c 3 = false}` shattering `{0, 1, 2}` (`vcDim C = 3 ≥ 2`), non-uniform
  perturbed-delta distribution `D` (`D 0 = 3/4`, `D 1 = 1/8`, `D 2 = 1/8`, `D 3 = 0`), accuracy
  `ε = 1/16`, and failure probability `δ = 1/10`.

## Main results

* `Papers.arxiv_2309_10887.witness_conceptClass_vcDim`: proves that the non-degenerate 8-concept
  class on `Fin 4` shatters `{0, 1, 2}` and has exact VC dimension `3`.
* `Papers.arxiv_2309_10887.witness_grover_lemma62_and_alg2`: jointly inhabits Lemma 6.2
  (`pacOracleFromWeakPhase_isStatePrepOracle`), Theorem 3.2 (`groverCircuit_success_prob_ge_quarter`
  and `groverCircuit_cond_prob`), `BoostEQ`, and Theorem 4.7 (`imperfectEq_pac_guarantee`).
* `Papers.arxiv_2309_10887.witness_upper_and_lower_bounds_joint`: jointly instantiates Theorem 1.1
  (`quantum_pac_upper_bound`) and Theorem 1.2 (`quantum_pac_lower_bound`) on the exact same
  constructed `QuantumOracleCircuit` learner over `Fin 4`.
* `Papers.arxiv_2309_10887.witness_kJunta_bounds`: jointly instantiates Section 7 (`n = 3`,
  `k = 1`, `Anc = Bool`, `ε = 1/16`, `δ = 1/10`).
-/

public section

namespace Papers.arxiv_2309_10887

open Finset Cslib.MachineLearning.PACLearning Cslib.Quantum
open scoped BigOperators ENNReal

section NonDegenerateWitnesses

/-- Concrete non-degenerate concept class on `Fin 4`: all classifiers mapping `3` to `false`. -/
def witnessConceptClass : ConceptClass (Fin 4) Bool :=
  {c : Fin 4 → Bool | c 3 = false}

/-- The 3-element set `{0, 1, 2} ⊆ Fin 4` shattered by `witnessConceptClass`. -/
def witnessShatteredSet : Finset (Fin 4) := {0, 1, 2}

theorem witness_conceptClass_vcDim :
    witnessShatteredSet.card = 3 ∧
      SetShatters witnessConceptClass (witnessShatteredSet : Set (Fin 4)) ∧
      HasFiniteVCDim witnessConceptClass ∧
      Cslib.MachineLearning.PACLearning.vcDim witnessConceptClass = 3 := by
  classical
  have hcard : witnessShatteredSet.card = 3 := by decide
  have hshat : SetShatters witnessConceptClass (witnessShatteredSet : Set (Fin 4)) := by
    intro U hU
    refine ⟨fun x => decide (x ∈ U), ?_, ?_⟩
    · change decide ((3 : Fin 4) ∈ U) = false
      have h3not : (3 : Fin 4) ∉ witnessShatteredSet := by decide
      have h3notU : (3 : Fin 4) ∉ U := fun h3U => h3not (hU h3U)
      simp [h3notU]
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq,
        mem_coe]
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, hU hx⟩⟩
  have hbound : ∀ W : Finset (Fin 4),
      SetShatters witnessConceptClass (W : Set (Fin 4)) → W.card ≤ 3 := by
    intro W hW
    have h3notW : (3 : Fin 4) ∉ W := by
      intro h3W
      obtain ⟨c, hcC, hcEq⟩ := hW {(3 : Fin 4)} (by simpa using h3W)
      have hmem : (3 : Fin 4) ∈ c ⁻¹' {true} ∩ (W : Set (Fin 4)) := by
        rw [hcEq]; exact Set.mem_singleton _
      have hc3 : c 3 = true := hmem.1
      have hc3f : c 3 = false := hcC
      simp [hc3] at hc3f
    have hsub : W ⊆ witnessShatteredSet := by
      intro x hx
      fin_cases x
      · decide
      · decide
      · decide
      · exact absurd hx h3notW
    exact (card_le_card hsub).trans hcard.le
  have hfin : HasFiniteVCDim witnessConceptClass := hasFiniteVCDim_iff.mpr ⟨3, hbound⟩
  have hvc_eq : Cslib.MachineLearning.PACLearning.vcDim witnessConceptClass = 3 := by
    apply le_antisymm
    · let S : Set ℕ :=
        {m : ℕ | ∃ W : Finset (Fin 4), W.card = m ∧ SetShatters witnessConceptClass ↑W}
      change sSup S ≤ 3
      exact csSup_le ⟨3, witnessShatteredSet, hcard, hshat⟩ fun m ⟨W, hWc, hW⟩ => hWc ▸ hbound W hW
    · exact le_csSup hfin ⟨witnessShatteredSet, hcard, hshat⟩
  exact ⟨hcard, hshat, hfin, hvc_eq⟩

/-- Joint non-vacuity witness for Lemma 6.2, Theorem 3.2(ii)–(iii), `BoostEQ`, and Theorem 4.7 on
the non-degenerate domain `X = Fin 4`, `Anc = Bool`, non-uniform perturbed-delta distribution
`D` (`D 0 = 3/4`, `D 1 = 1/8`, `D 2 = 1/8`, `D 3 = 0`), `ε = 1/16`, `δ = 1/10`. -/
theorem witness_grover_lemma62_and_alg2 :
    let inState : EuclideanSpace ℂ ((Fin 4 × Bool) × Bool) := ket ((0, false), false)
    let anc0 : EuclideanSpace ℂ Bool := ket false
    ∃ (D : PMF (Fin 4)) (c h : Fin 4 → Bool)
      (Q : EuclideanSpace ℂ ((Fin 4 × Bool) × Bool) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ ((Fin 4 × Bool) × Bool)),
      c ∈ witnessConceptClass ∧
      IsStatePrepOracle D c inState anc0 Q ∧
      (1 / 16 : ℝ) ≤ goodProb D c (univ.filter fun p : Fin 4 × Bool => p.2 ≠ h p.1) ∧
      ENNReal.ofReal (1 / 4) ≤
        ((groverCircuit inState (norm_ket _)
          (univ.filter fun p : Fin 4 × Bool => p.2 ≠ h p.1) (1 / 16)).outputPMF Q).toOuterMeasure
          ((univ.filter fun p : Fin 4 × Bool => p.2 ≠ h p.1 : Finset (Fin 4 × Bool)) :
            Set (Fin 4 × Bool)) ∧
      ENNReal.ofReal (9 / 100) ≤
        ((groverCircuit inState (norm_ket _)
          (univ.filter fun p : Fin 4 × Bool => p.2 ≠ h p.1) (1 / 16)).outputPMF Q).toOuterMeasure
          ((univ.filter fun p : Fin 4 × Bool => p.2 ≠ h p.1 : Finset (Fin 4 × Bool)) :
            Set (Fin 4 × Bool)) ∧
      (∀ x : Fin 4, x ∈ ({1} : Finset (Fin 4)) →
        (((groverCircuit inState (norm_ket _)
            (univ.filter fun p : Fin 4 × Bool => p.2 ≠ h p.1) (1 / 16)).outputPMF Q
            (x, c x)).toReal) /
          (((groverCircuit inState (norm_ket _)
            (univ.filter fun p : Fin 4 × Bool => p.2 ≠ h p.1) (1 / 16)).outputPMF Q).toOuterMeasure
            ((univ.filter fun p : Fin 4 × Bool => p.2 ≠ h p.1 : Finset (Fin 4 × Bool)) :
              Set (Fin 4 × Bool))).toReal =
          (D x).toReal / goodProb D c (univ.filter fun p : Fin 4 × Bool => p.2 ≠ h p.1)) ∧
      1 - 2 * (1 / 10 : ℝ) ≤
        ((runImperfectEqAlg (groverIEQ inState (norm_ket _) (1 / 16) Q)
          (boostEqTree witnessConceptClass 3 (1 / 16) (1 / 10))
          (imperfectEqBudget
            (boostEqQueryCount 3 (1 / 16) (1 / 10)) (1 / 4) (1 / 10))).toOuterMeasure
          {h' | classifierDist D h' c ≤ 4 * (1 / 16)}).toReal := by
  classical
  intro inState anc0
  have hx0 : (0 : Fin 4) ∈ witnessShatteredSet := by decide
  have hdY : 0 < (witnessShatteredSet.erase 0).card := by decide
  have hYcard : (witnessShatteredSet.erase 0).card = 2 := by decide
  let eY : Fin (witnessShatteredSet.erase 0).card ≃
      {y : Fin 4 // y ∈ witnessShatteredSet.erase 0} :=
    (Equiv.cast (congrArg Fin (Fintype.card_coe (witnessShatteredSet.erase 0)).symm)).trans
      (Fintype.equivFin {y : Fin 4 // y ∈ witnessShatteredSet.erase 0}).symm
  let D : PMF (Fin 4) :=
    perturbedDeltaDist witnessShatteredSet 0 hx0 hdY (by norm_num : (0 : ℝ) ≤ 1 / 16)
      (by norm_num : (1 / 16 : ℝ) ≤ 1 / 4)
  let c : Fin 4 → Bool := fun x => decide (x = 1)
  let h : Fin 4 → Bool := fun _ => false
  let u : Fin (witnessShatteredSet.erase 0).card → Bool := fun j => c (eY j).1
  let Q := pacOracleFromWeakPhase (Function.Embedding.refl Bool) witnessShatteredSet 0 hdY eY
    inState (norm_ket _) anc0 (norm_ket _) (Real.arcsin (2 * Real.sqrt (1 / 16))) u
  have hcC : c ∈ witnessConceptClass := by
    change decide ((3 : Fin 4) = 1) = false
    decide
  have hc0 : c 0 = false := by decide
  have hQ : IsStatePrepOracle D c inState anc0 Q :=
    pacOracleFromWeakPhase_isStatePrepOracle (Function.Embedding.refl Bool) witnessShatteredSet
      0 hx0 hdY eY inState (norm_ket _) anc0 (norm_ket _) (by norm_num) (by norm_num)
      u c hc0 (fun _ => rfl)
  let G : Finset (Fin 4 × Bool) := univ.filter fun p : Fin 4 × Bool => p.2 ≠ h p.1
  have h1mem : (1 : Fin 4) ∈ witnessShatteredSet.erase 0 := by decide
  have h1inG : ((1 : Fin 4), c 1) ∈ G := by decide
  have hgood_ge : (1 / 16 : ℝ) ≤ goodProb D c G := by
    have hD1 : (D 1).toReal = 1 / 8 := by
      rw [perturbedDeltaDist_mem_erase _ _ _ _ _ _ h1mem, hYcard]
      norm_num
    rw [goodProb_eq_measureProb, measureProb]
    have hsingle : ‖(quantumSample D c).ofLp ((1 : Fin 4), c 1)‖ ^ 2 ≤
        ∑ p ∈ G, ‖(quantumSample D c).ofLp p‖ ^ 2 :=
      single_le_sum (f := fun p : Fin 4 × Bool => ‖(quantumSample D c).ofLp p‖ ^ 2)
        (fun _ _ => sq_nonneg _) h1inG
    rw [quantumSample_apply, ite_eq_left rfl, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg, hD1] at hsingle
    linarith
  have hquarter := groverCircuit_success_prob_ge_quarter (norm_ket _) (norm_ket _) hQ G
    (by norm_num : (0 : ℝ) < 1 / 16) hgood_ge
  have h09 := groverCircuit_success_prob_ge (norm_ket _) (norm_ket _) hQ G
    (by norm_num : (0 : ℝ) < 1 / 16) hgood_ge
  have hcond := (groverCircuit_cond_prob (norm_ket _) (norm_ket _) hQ G (1 / 16)
    (by linarith)).2
  have hIEQ := groverIEQ_isImperfectEquivOracle (norm_ket _) (norm_ket _) hQ
    (by norm_num : (0 : ℝ) < 1 / 16)
  have hvc_bound : ∀ W : Finset (Fin 4),
      SetShatters witnessConceptClass (W : Set (Fin 4)) → W.card ≤ 3 := by
    intro W hW
    obtain ⟨_, _, hfin, hvc⟩ := witness_conceptClass_vcDim
    exact hvc ▸ le_csSup hfin ⟨W, rfl, hW⟩
  have hboost := boostEqTree_pac_guarantee (D := D) hcC hvc_bound
    (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num : (1 / 10 : ℝ) ≤ 1)
  have halg2 := imperfectEq_pac_guarantee (by norm_num : (0 : ℝ) < 1 / 16)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) ≤ 1)
    hIEQ (boostEqTree witnessConceptClass 3 (1 / 16) (1 / 10)) hboost
  refine ⟨D, c, h, Q, hcC, hQ, hgood_ge, hquarter, h09, ?_, halg2⟩
  intro x hx
  have hx1 : x = 1 := mem_singleton.mp hx
  subst hx1
  exact hcond 1 h1inG

/-- Joint non-vacuity witness for **Theorem 1.1** (`quantum_pac_upper_bound`) and **Theorem 1.2**
(`quantum_pac_lower_bound`) simultaneously on the exact same constructed `QuantumOracleCircuit`
learner over `X = Fin 4`, `Anc = Bool`, `C = witnessConceptClass` (`vcDim C = 3`), `ε = 1/16`,
`δ = 1/10`. -/
theorem witness_upper_and_lower_bounds_joint :
    let inState : EuclideanSpace ℂ ((Fin 4 × Bool) × Bool) := ket ((0, false), false)
    let anc0 : EuclideanSpace ℂ Bool := ket false
    ∃ (C_ub : ℝ) (W : Type) (_ : Fintype W) (T : ℕ)
      (alg : QuantumOracleCircuit (Fin 4) Bool W (Fin 4 → Bool) T),
      0 < C_ub ∧
      IsQuantumPACLearner witnessConceptClass (1 / 16) (1 / 10) inState anc0 alg ∧
      (1 - 3 * (1 / 10 : ℝ)) ^ 2 *
          (Cslib.MachineLearning.PACLearning.vcDim witnessConceptClass : ℝ) /
          (128 * Real.sqrt (1 / 16)) ≤ (T : ℝ) ∧
      (T : ℝ) ≤ (C_ub / Real.sqrt (1 / 16)) * (3 + Real.log (1 / (1 / 10))) *
        (Real.log (1 / (1 / 16))) ^ 9 := by
  intro inState anc0
  obtain ⟨_, _, hfin, hvc⟩ := witness_conceptClass_vcDim
  obtain ⟨C_ub, hC_ub_pos, hC_ub⟩ := quantum_pac_upper_bound.{0, 0}
  have hbound : ∀ W : Finset (Fin 4),
      SetShatters witnessConceptClass (W : Set (Fin 4)) → W.card ≤ 3 :=
    fun W hW => hvc ▸ le_csSup hfin ⟨W, rfl, hW⟩
  obtain ⟨W, hW, T, alg, hpac_all, hT_ub⟩ := hC_ub witnessConceptClass hbound inState (norm_ket _)
    (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num : (1 / 16 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) ≤ 1 / 2)
  have hpac := hpac_all anc0 (norm_ket _)
  have hT_lb := quantum_pac_lower_bound hfin (by omega : 2 ≤ _)
    (by decide : 2 ≤ Fintype.card Bool) (norm_ket _) (norm_ket _)
    (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num : (1 / 16 : ℝ) ≤ 1 / 4)
    (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1 / 3) alg hpac
  exact ⟨C_ub, W, hW, T, alg, hC_ub_pos, hpac, hT_lb, hT_ub⟩

/-- Joint non-vacuity witness for **Section 7** (`k`-juntas on `n = 3` bits with `k = 1`,
`Anc = Bool`, `ε = 1/16`, `δ = 1/10`). -/
theorem witness_kJunta_bounds :
    let inState : EuclideanSpace ℂ (((Fin 3 → Bool) × Bool) × Bool) :=
      ket ((fun _ => false, false), false)
    let anc0 : EuclideanSpace ℂ Bool := ket false
    (kJuntaClass 3 1).ncard ≤ 3 * 4 ∧
      HasFiniteVCDim (kJuntaClass 3 1) ∧
      ∃ (C_junta : ℝ) (W : Type) (_ : Fintype W) (T : ℕ)
        (alg : QuantumOracleCircuit (Fin 3 → Bool) Bool W ((Fin 3 → Bool) → Bool) T),
        0 < C_junta ∧
        IsQuantumPACLearner (kJuntaClass 3 1) (1 / 16) (1 / 10) inState anc0 alg ∧
        (T : ℝ) ≤ (C_junta / Real.sqrt (1 / 16)) *
          ((1 : ℝ) * Real.log ((3 : ℝ) / (1 : ℝ)) + (2 : ℝ) ^ (1 : ℕ) + Real.log (1 / (1 / 10))) *
          (Real.log (1 / (1 / 16))) ^ 9 := by
  intro inState anc0
  have hncard : (kJuntaClass 3 1).ncard ≤ 3 * 4 := by
    simpa using ncard_kJuntaClass_le (n := 3) (k := 1) (by omega)
  have hfin : HasFiniteVCDim (kJuntaClass 3 1) := (vcDim_kJuntaClass_le (n := 3) (k := 1)
    (by omega)).1
  obtain ⟨C_junta, hCj_pos, hCj⟩ := quantum_pac_upper_bound_kJunta.{0}
  obtain ⟨W, hW, T, alg, hpac_all, hT⟩ := hCj (Anc := Bool) (n := 3) (k := 1)
    (by omega) (by omega) inState (norm_ket _)
    (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num : (1 / 16 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) ≤ 1 / 2)
  exact ⟨hncard, hfin, C_junta, W, hW, T, alg, hCj_pos, hpac_all anc0 (norm_ket _),
    by simpa using hT⟩

end NonDegenerateWitnesses

end Papers.arxiv_2309_10887
