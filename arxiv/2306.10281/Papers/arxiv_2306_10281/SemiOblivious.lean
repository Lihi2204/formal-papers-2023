module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diptarka Chakraborty, Sourav Chakraborty,
   Gunjan Kumar, Kuldeep S. Meel, "Approximate Model Counting: Is SAT Oracle More Powerful than
   NP Oracle?", arXiv:2306.10281, https://arxiv.org/abs/2306.10281, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.129. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_10281.SemiObliviousCoupling
public import Papers.arxiv_2306_10281.YaoMinimax

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-!
# Semi-Oblivious Counter Equivalence and Yao Minimax Bridge

This module completes the formalization under standard Lean axioms of the equivalence between
general adaptive $q$-query $\mathsf{SAT\textrm{-}Sample}$ counters and randomized/deterministic
semi-oblivious $q$-query counters (Section 3.1, Lemma 3.2, and Appendix A of *Approximate Model
Counting: Is SAT Oracle More Powerful than NP Oracle?*, `arXiv:2306.10281v1`), together with the
Yao minimax reduction to deterministic semi-oblivious counters on an input formula distribution.

## Main declarations

- `Papers.arxiv_2306_10281.exists_semiOblivious_of_satSampleCounter`:
  Lemma 3.2, simulating any randomized adaptive $q$-query
  $\mathsf{SAT\textrm{-}Sample}$ counter by a randomized semi-oblivious $q$-query counter.
- `Papers.arxiv_2306_10281.exists_detSemiOblivious_of_randSemiOblivious`,
  `Papers.arxiv_2306_10281.exists_detSemiOblivious_of_satSampleCounter`:
  Yao minimax reduction from randomized counters to deterministic semi-oblivious counters.

## Source correspondence

Formalizes Section 3.1 (`core-adaptive.tex:104-121`) and Yao minimax reduction
(`mainfile.tex:468-478, 621`) of Diptarka Chakraborty, Sourav Chakraborty, Gunjan Kumar, and
Kuldeep S. Meel, *Approximate Model Counting: Is SAT Oracle More Powerful than NP Oracle?*
(`arXiv:2306.10281v1`).

## Formalization Notes

None.
-/

public section

universe u

open scoped BigOperators ENNReal

namespace Papers.arxiv_2306_10281

/-! ### Core Semi-Oblivious Equivalence (Lemma 3.2) -/

section CoreEquivalence

private lemma simJointPrefix_eq_detJointPrefix {n q : ℕ} (D₀ : DetQueryCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) :
    ∀ (i : ℕ) (hi : i ≤ q), simJointPrefix D₀ φ i hi = detJointPrefix D₀ φ i hi := by
  classical
  have hpoint : ∀ (i : ℕ) (hi : i ≤ q) (tr_real tr_sim : StepTrace n i),
      simJointPrefix D₀ φ i hi (tr_real, tr_sim) = detJointPrefix D₀ φ i hi (tr_real, tr_sim) := by
    intro i
    induction i with
    | zero =>
      intro hi tr_real tr_sim
      rw [simJointPrefix_zero, detJointPrefix_zero]
    | succ i ih =>
      intro hi tr_real tr_sim
      have hi_le : i ≤ q := Nat.le_of_succ_le hi
      by_cases hcond : IsSimValidTrace D₀ (i + 1) hi tr_sim ∧ IsRealCompatTrace φ tr_real ∧
          (∃ σ : Equiv.Perm (Fin n → Bool), permuteTrace σ tr_real = tr_sim)
      · exact simJointPrefix_succ_of_valid D₀ φ i hi tr_real tr_sim hcond
          (ih hi_le (Fin.init tr_real.1, Fin.init tr_real.2)
            (Fin.init tr_sim.1, Fin.init tr_sim.2))
      · rw [detJointPrefix_apply_pointwise, ite_eq_right hcond]
        by_contra hne
        rw [simJointPrefix_def, PMF.bind_apply] at hne
        obtain ⟨sp, hsp⟩ := not_forall.mp (mt tsum_eq_zero_iff.mpr hne)
        have hmap_pos := right_ne_zero_of_mul hsp
        rw [PMF.map_apply] at hmap_pos
        obtain ⟨tr_r, htr_r⟩ := not_forall.mp (mt tsum_eq_zero_iff.mpr hmap_pos)
        by_cases hpair : (tr_real, tr_sim) =
            (tr_r, (simState D₀ sp (i + 1) hi (configPrefix tr_r)).1)
        · rw [ite_eq_left hpair] at htr_r
          have hr_eq : tr_real = tr_r := congr_arg Prod.fst hpair
          have hs_eq : tr_sim = (simState D₀ sp (i + 1) hi (configPrefix tr_r)).1 :=
            congr_arg Prod.snd hpair
          subst hr_eq
          obtain ⟨hv_st, hsim_v, hreal_v, hseen_atom_v⟩ :=
            simPolicy_support_invariant D₀ φ (i + 1) hi sp tr_real htr_r
          rw [← hs_eq] at hsim_v hseen_atom_v
          have hinv_st := simState_valid_invariant D₀ sp (i + 1) hi (configPrefix tr_real) hv_st
          rw [← hs_eq] at hinv_st
          have hcfg_eq : configPrefix tr_sim = configPrefix tr_real := hinv_st.2.1
          have htr_avg := htr_r
          rw [← SemiObliviousPolicy.runTracePrefix_eq_avg_det (simPolicy D₀ sp) φ (i + 1) hi,
            PMF.bind_apply] at htr_avg
          obtain ⟨perm₀, hperm₀⟩ := not_forall.mp (mt tsum_eq_zero_iff.mpr htr_avg)
          have hinv_det := (DetSemiObliviousCounter.runTracePrefix_support_invariant
            (DetSemiObliviousCounter.mk (simPolicy D₀ sp) perm₀) φ (i + 1) hi tr_real
            (right_ne_zero_of_mul hperm₀)).2.2.2
          have hperm_card : (Finset.univ.filter fun σ : Equiv.Perm (Fin n → Bool) ↦
              permuteTrace σ tr_real = tr_sim).card = traceIsoCard tr_real := by
            refine card_perm_fixing_trace ?_ ?_ hseen_atom_v
            · intro m
              have hp1 := canonSampleRoot_trace_props tr_real
              have hp2 := canonSampleRoot_trace_props tr_sim
              rw [hcfg_eq] at hp2
              exact ⟨(hp1.1 m).symm.trans (hp2.1 m),
                fun r ↦ (hp1.2.2 r m).symm.trans (hp2.2.2 r m)⟩
            · intro b
              have hinv_det_b : (atom tr_real.1 b \ seenSet tr_real.2).card =
                  unseenAtomCardAux n (simKChoice D₀ sp) (i + 1) hi (configPrefix tr_real) b := by
                simpa [simPolicy_kChoice] using hinv_det b
              rw [hinv_det_b, hinv_st.2.2 b]
          have hcard_pos : 0 < traceIsoCard tr_real := traceIsoCard_pos tr_real
          obtain ⟨σ, hσ⟩ := Finset.card_pos.mp (hperm_card ▸ hcard_pos)
          exact hcond ⟨hsim_v, hreal_v, σ, (Finset.mem_filter.mp hσ).2⟩
        · rw [ite_eq_right hpair] at htr_r; exact absurd rfl htr_r
  intro i hi
  ext ⟨tr_real, tr_sim⟩
  exact hpoint i hi tr_real tr_sim

/-- Lemma 3.2 (`\label{obs:core}`, `core-adaptive.tex:106-108`): for every randomized adaptive
$q$-query $\mathsf{SAT\textrm{-}Sample}$ counter `Alg`, there exists a randomized semi-oblivious
$q$-query counter `T` achieving the same $(\varepsilon, \delta)$ approximation guarantee. -/
theorem exists_semiOblivious_of_satSampleCounter {n q : ℕ}
    (Alg : RandQueryCounter.{u} n q) {ε δ : ℝ}
    (hAlg : Alg.IsSatSampleApproxCounter ε δ) :
    ∃ T : RandSemiObliviousCounter.{u} n q, T.IsApproxCounter ε δ := by
  let Seed' := PProd Alg.Seed (ULift.{u} (Fin q → Equiv.Perm (Fin n → Bool)))
  let permDist : PMF (ULift.{u} (Fin q → Equiv.Perm (Fin n → Bool))) :=
    (unifFintypePMF (Fin q → Equiv.Perm (Fin n → Bool))).map ULift.up
  let seedDist' : PMF Seed' :=
    Alg.seedDist.bind fun r ↦ permDist.map fun sp ↦ ⟨r, sp⟩
  let policy' : Seed' → SemiObliviousPolicy n q := fun ⟨r, sp⟩ ↦ simPolicy (Alg.det r) sp.down
  refine ⟨⟨Seed', seedDist', policy'⟩, ?_⟩
  rw [RandSemiObliviousCounter.isApproxCounter_iff]
  intro φ
  have hsingle : ∀ r : Alg.Seed,
      (∑' sp : ULift.{u} (Fin q → Equiv.Perm (Fin n → Bool)),
        permDist sp * (simPolicy (Alg.det r) sp.down).errorProb ε φ) =
      ∑ σ : Equiv.Perm (Fin n → Bool),
        (Fintype.card (Equiv.Perm (Fin n → Bool)) : ℝ≥0∞)⁻¹ *
          (Alg.det r).satSampleErrorProb ε (formulaOfSet (permuteSet σ (sol φ))) := by
    intro r
    let D₀ := Alg.det r
    let errSet : Set ℝ := {est : ℝ | ¬ IsApproxEst (sol φ).card ε est}
    have hL :
        (∑' sp : ULift.{u} (Fin q → Equiv.Perm (Fin n → Bool)),
          permDist sp * (simPolicy D₀ sp.down).errorProb ε φ) =
        (simJointPrefix D₀ φ q le_rfl).toOuterMeasure
          {p : StepTrace n q × StepTrace n q | D₀.output p.2.2 ∈ errSet} := by
      have h1 :
          (∑' sp : ULift.{u} (Fin q → Equiv.Perm (Fin n → Bool)),
            permDist sp * (simPolicy D₀ sp.down).errorProb ε φ) =
          ∑' sp : Fin q → Equiv.Perm (Fin n → Bool),
            unifFintypePMF (Fin q → Equiv.Perm (Fin n → Bool)) sp *
              (simPolicy D₀ sp).errorProb ε φ := by
        simpa [permDist] using pmf_map_tsum_mul (unifFintypePMF (Fin q → Equiv.Perm (Fin n → Bool)))
          ULift.up (fun sp ↦ (simPolicy D₀ sp.down).errorProb ε φ)
      rw [h1, simJointPrefix_def, pmf_bind_toOuterMeasure]
      refine tsum_congr fun sp ↦ ?_
      congr 1
      rw [SemiObliviousPolicy.errorProb_def, SemiObliviousPolicy.run_def,
        SemiObliviousPolicy.runTrace_def, PMF.toOuterMeasure_map_apply,
        PMF.toOuterMeasure_map_apply]
      congr 1
      ext tr_real
      simp only [errSet, Set.mem_preimage, Set.mem_ofPred_eq, simPolicy_output]
    have hR :
        (∑ σ : Equiv.Perm (Fin n → Bool),
          (Fintype.card (Equiv.Perm (Fin n → Bool)) : ℝ≥0∞)⁻¹ *
            D₀.satSampleErrorProb ε (formulaOfSet (permuteSet σ (sol φ)))) =
        (detJointPrefix D₀ φ q le_rfl).toOuterMeasure
          {p : StepTrace n q × StepTrace n q | D₀.output p.2.2 ∈ errSet} := by
      rw [detJointPrefix_def, pmf_bind_toOuterMeasure, tsum_fintype]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [unifFintypePMF_apply]
      congr 1
      rw [DetQueryCounter.satSampleErrorProb_def, DetQueryCounter.runSatSample_def,
        DetQueryCounter.runSatSampleTrace_def, PMF.toOuterMeasure_map_apply,
        PMF.toOuterMeasure_map_apply, sol_formulaOfSet, card_permuteSet]
      congr 1
    rw [hL, hR, simJointPrefix_eq_detJointPrefix D₀ φ q le_rfl]
  calc
    ∑' s : Seed', seedDist' s * (policy' s).errorProb ε φ
        = ∑' r : Alg.Seed, Alg.seedDist r *
            ∑' sp : ULift.{u} (Fin q → Equiv.Perm (Fin n → Bool)),
              permDist sp * (simPolicy (Alg.det r) sp.down).errorProb ε φ := by
          simp only [seedDist', policy']
          rw [pmf_bind_tsum_mul]
          refine tsum_congr fun r ↦ ?_
          congr 1
          exact pmf_map_tsum_mul permDist (fun sp : ULift.{u} (Fin q → Equiv.Perm (Fin n → Bool)) ↦
            (⟨r, sp⟩ : Seed')) (fun s ↦ (simPolicy (Alg.det s.1) s.2.down).errorProb ε φ)
    _ = ∑' r : Alg.Seed, Alg.seedDist r *
          ∑ σ : Equiv.Perm (Fin n → Bool),
            (Fintype.card (Equiv.Perm (Fin n → Bool)) : ℝ≥0∞)⁻¹ *
              (Alg.det r).satSampleErrorProb ε (formulaOfSet (permuteSet σ (sol φ))) :=
          tsum_congr fun r ↦ by rw [hsingle r]
    _ = ∑ σ : Equiv.Perm (Fin n → Bool),
          (Fintype.card (Equiv.Perm (Fin n → Bool)) : ℝ≥0∞)⁻¹ *
            ∑' r : Alg.Seed, Alg.seedDist r *
              (Alg.det r).satSampleErrorProb ε (formulaOfSet (permuteSet σ (sol φ))) := by
          have hterm : ∀ r : Alg.Seed,
              Alg.seedDist r *
                ∑ σ : Equiv.Perm (Fin n → Bool),
                  (Fintype.card (Equiv.Perm (Fin n → Bool)) : ℝ≥0∞)⁻¹ *
                    (Alg.det r).satSampleErrorProb ε (formulaOfSet (permuteSet σ (sol φ))) =
                ∑ σ : Equiv.Perm (Fin n → Bool),
                  (Fintype.card (Equiv.Perm (Fin n → Bool)) : ℝ≥0∞)⁻¹ *
                    (Alg.seedDist r *
                      (Alg.det r).satSampleErrorProb ε (formulaOfSet (permuteSet σ (sol φ)))) :=
            fun r ↦ by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_; ring
          simp_rw [hterm]
          rw [Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
          refine Finset.sum_congr rfl fun σ _ ↦ ENNReal.tsum_mul_left
    _ ≤ ∑ _σ : Equiv.Perm (Fin n → Bool),
          (Fintype.card (Equiv.Perm (Fin n → Bool)) : ℝ≥0∞)⁻¹ * ENNReal.ofReal δ :=
          Finset.sum_le_sum fun σ _ ↦ mul_le_mul_right
            (RandQueryCounter.isSatSampleApproxCounter_iff.mp hAlg
              (formulaOfSet (permuteSet σ (sol φ)))) _
    _ = ENNReal.ofReal δ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
              (ENNReal.natCast_ne_top _), one_mul]

end CoreEquivalence

/-! ### Yao Minimax Bridge to Deterministic Semi-Oblivious Counters -/

section YaoBridge

/-- Applying Yao's Minimax Principle (`yao_minimax_pmf`) together with Phase-2 uniform
permutation realization (`SemiObliviousPolicy.errorProb_eq_avg_det`) turns any randomized
semi-oblivious $(\varepsilon, \delta)$-approximate counter into a deterministic semi-oblivious
counter with distributional error at most $\delta$ under $\Gamma$. -/
theorem exists_detSemiOblivious_of_randSemiOblivious {n q : ℕ}
    (T : RandSemiObliviousCounter.{u} n q) {ε δ : ℝ}
    (hT : T.IsApproxCounter ε δ)
    (Γ : PMF (BooleanCircuit.Formula (Fin n))) :
    ∃ D : DetSemiObliviousCounter n q,
      (∑' φ, Γ φ * D.errorProb ε φ) ≤ ENNReal.ofReal δ := by
  let errP : SemiObliviousPolicy n q → BooleanCircuit.Formula (Fin n) → ℝ≥0∞ :=
    fun P φ ↦ P.errorProb ε φ
  have hP : ∀ φ : BooleanCircuit.Formula (Fin n),
      ∑' r : T.Seed, T.seedDist r * errP (T.policy r) φ ≤ ENNReal.ofReal δ :=
    RandSemiObliviousCounter.isApproxCounter_iff.mp hT
  have hpolicy : ∀ φ : BooleanCircuit.Formula (Fin n),
      ∑' P : SemiObliviousPolicy n q, (T.seedDist.map T.policy) P * errP P φ ≤
        ENNReal.ofReal δ := fun φ ↦ by rw [pmf_map_tsum_mul]; exact hP φ
  obtain ⟨P₀, hP₀⟩ := yao_minimax_pmf (T.seedDist.map T.policy) Γ errP hpolicy
  let errD : (Fin q → Equiv.Perm (Fin n → Bool)) → BooleanCircuit.Formula (Fin n) → ℝ≥0∞ :=
    fun perm φ ↦ (DetSemiObliviousCounter.mk P₀ perm).errorProb ε φ
  have hperm : ∀ φ : BooleanCircuit.Formula (Fin n),
      ∑' perm : Fin q → Equiv.Perm (Fin n → Bool),
        unifFintypePMF (Fin q → Equiv.Perm (Fin n → Bool)) perm * errD perm φ =
          errP P₀ φ := fun φ ↦ by
    rw [tsum_fintype]; simp_rw [unifFintypePMF_apply]; exact (P₀.errorProb_eq_avg_det ε φ).symm
  have hperm_avg : ∑' perm : Fin q → Equiv.Perm (Fin n → Bool),
      unifFintypePMF (Fin q → Equiv.Perm (Fin n → Bool)) perm *
        ∑' φ, Γ φ * errD perm φ ≤ ENNReal.ofReal δ := by
    calc ∑' perm, unifFintypePMF (Fin q → Equiv.Perm (Fin n → Bool)) perm *
          ∑' φ, Γ φ * errD perm φ
        = ∑' perm, ∑' φ,
            unifFintypePMF (Fin q → Equiv.Perm (Fin n → Bool)) perm * (Γ φ * errD perm φ) :=
          tsum_congr fun _ ↦ ENNReal.tsum_mul_left.symm
      _ = ∑' φ, ∑' perm,
            unifFintypePMF (Fin q → Equiv.Perm (Fin n → Bool)) perm * (Γ φ * errD perm φ) :=
          tsum_comm
      _ = ∑' φ, Γ φ * ∑' perm,
            unifFintypePMF (Fin q → Equiv.Perm (Fin n → Bool)) perm * errD perm φ := by
          refine tsum_congr fun φ ↦ ?_
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
      _ = ∑' φ, Γ φ * errP P₀ φ := tsum_congr fun φ ↦ by rw [hperm φ]
      _ ≤ ENNReal.ofReal δ := hP₀
  have hexists : ∃ perm₀ : Fin q → Equiv.Perm (Fin n → Bool),
      ∑' φ, Γ φ * errD perm₀ φ ≤ ENNReal.ofReal δ := by
    by_contra hcontra; push Not at hcontra
    have hgt : ENNReal.ofReal δ < ∑' perm : Fin q → Equiv.Perm (Fin n → Bool),
        unifFintypePMF (Fin q → Equiv.Perm (Fin n → Bool)) perm * ∑' φ, Γ φ * errD perm φ := by
      have hconst : ENNReal.ofReal δ = ∑' perm : Fin q → Equiv.Perm (Fin n → Bool),
          unifFintypePMF (Fin q → Equiv.Perm (Fin n → Bool)) perm * ENNReal.ofReal δ := by
        rw [ENNReal.tsum_mul_right, (unifFintypePMF (Fin q → Equiv.Perm (Fin n → Bool))).tsum_coe,
          one_mul]
      let p0 : Fin q → Equiv.Perm (Fin n → Bool) := fun _ ↦ Equiv.refl _
      have hp0_pos : 0 < unifFintypePMF (Fin q → Equiv.Perm (Fin n → Bool)) p0 := by
        rw [unifFintypePMF_apply]; exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
      have hp0_lt :
          unifFintypePMF (Fin q → Equiv.Perm (Fin n → Bool)) p0 * ENNReal.ofReal δ <
            unifFintypePMF (Fin q → Equiv.Perm (Fin n → Bool)) p0 * ∑' φ, Γ φ * errD p0 φ := by
        rw [mul_comm _ (ENNReal.ofReal δ), mul_comm _ (∑' φ, _)]
        exact ENNReal.mul_lt_mul_left hp0_pos.ne'
          ((unifFintypePMF (Fin q → Equiv.Perm (Fin n → Bool))).apply_ne_top p0) (hcontra p0)
      rw [hconst]
      exact ENNReal.tsum_lt_tsum
        (by rw [ENNReal.tsum_mul_right,
              (unifFintypePMF (Fin q → Equiv.Perm (Fin n → Bool))).tsum_coe, one_mul]
            exact ENNReal.ofReal_ne_top)
        (fun perm ↦ mul_le_mul_right (le_of_lt (hcontra perm)) _) hp0_lt
    exact not_lt_of_ge hperm_avg hgt
  obtain ⟨perm₀, hperm₀⟩ := hexists
  exact ⟨DetSemiObliviousCounter.mk P₀ perm₀, hperm₀⟩

/-- Combining Lemma 3.2 (`exists_semiOblivious_of_satSampleCounter`) and Yao's minimax
principle for semi-oblivious counters (`exists_detSemiOblivious_of_randSemiOblivious`): any
randomized $(\varepsilon, \delta)$-approximate $\mathsf{SAT\textrm{-}Sample}$ counter induces a
deterministic semi-oblivious $q$-query counter achieving distributional error at most $\delta$
under $\Gamma$. -/
theorem exists_detSemiOblivious_of_satSampleCounter {n q : ℕ}
    (Alg : RandQueryCounter.{u} n q) {ε δ : ℝ}
    (hAlg : Alg.IsSatSampleApproxCounter ε δ)
    (Γ : PMF (BooleanCircuit.Formula (Fin n))) :
    ∃ D : DetSemiObliviousCounter n q,
      (∑' φ, Γ φ * D.errorProb ε φ) ≤ ENNReal.ofReal δ := by
  obtain ⟨T, hT⟩ := exists_semiOblivious_of_satSampleCounter Alg hAlg
  exact exists_detSemiOblivious_of_randSemiOblivious T hT Γ

end YaoBridge

end Papers.arxiv_2306_10281

end
