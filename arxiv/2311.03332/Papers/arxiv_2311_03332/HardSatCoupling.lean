module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Galanis, Alkis Kalavasis, Anthimos
   Vardis Kandiros, "Learning Hard-Constrained Models with One Sample", arXiv:2311.03332 (v1),
   https://arxiv.org/abs/2311.03332. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.LocalLemmaDistribution
public import PaperLib.Probability.Combinatorics.LovaszLocalLemma
public import PaperLib.Probability.Coupling.SequentialDominance
public import PaperLib.Probability.Percolation.BernoulliProduct
public import Papers.arxiv_2311_03332.HardSatDerivatives

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration

/-!
# Hard-SAT Marking, Coupling, and Parameter Estimation (`arXiv:2311.03332v1`)

Formalizes LLL marking (Lemma 8), tilted LLL (Lemma 15), the negative-`β` counterexample and
repaired flippable bounds (Lemma 16, Lemma 9), sequential dominance (Lemma 17), 2-hop coupling
(Lemma 10), and Theorem 1 from Galanis, Kalavasis, and Vardis Kandiros (`arXiv:2311.03332v1`)
under standard Lean axioms. See `README.md#formalization-notes` for the `e^{-|β|}` and
`2/λ ∈ (7, 78/11)` clarifications (`exists_neg_beta_flippable_counterexample`,
`two_div_hardSatLambda_lt`).
-/

public section

open Finset Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2311_03332

/-! ### 0. Helpers -/

section Helpers

private lemma measurableSet_blockSigma_of_dependsOn {V : Type*} (S : Finset V)
    (A : Set (V → Bool)) (hdep : ∀ σ τ : V → Bool, (∀ v ∈ S, σ v = τ v) → (σ ∈ A ↔ τ ∈ A)) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun v (σ : V → Bool) ↦ σ v) (S : Set V)]
      A := by
  classical
  let B : Finset (S → Bool) := Finset.univ.filter fun f : S → Bool ↦
    (fun v : V ↦ if hv : v ∈ S then f ⟨v, hv⟩ else false) ∈ A
  rw [show A = ⋃ f ∈ B, ⋂ v : S, (fun σ : V → Bool ↦ σ v.1) ⁻¹' {f v} from by
    ext σ; simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      exists_prop, Finset.mem_filter, Finset.mem_univ, true_and, B]
    exact ⟨fun hσ ↦ ⟨fun v ↦ σ v.1, (hdep σ _ fun v hv ↦ by simp [hv]).mp hσ, fun _ ↦ rfl⟩,
      fun ⟨f, hf, hEq⟩ ↦ (hdep _ σ fun v hv ↦ by simp [hv, hEq ⟨v, hv⟩]).mp hf⟩]
  exact MeasurableSet.biUnion B.countable_toSet fun f _ ↦ MeasurableSet.iInter fun v ↦
    TauCeti.Probability.measurable_blockSigma_of_mem v.2 (measurableSet_singleton (f v))

private noncomputable def decFilter {α : Type*} (p : α → Prop) (s : Finset α) : Finset α :=
  @Finset.filter α p (Classical.decPred p) s

private lemma mem_decFilter {α : Type*} {p : α → Prop} {s : Finset α} {x : α} :
    x ∈ decFilter p s ↔ x ∈ s ∧ p x := @Finset.mem_filter α p (Classical.decPred p) s x

private lemma bernoulliHom_eval_iIndep (V : Type*) (p : unitInterval) :
    iIndepFun (fun v (σ : V → Bool) ↦ σ v) (bernoulliHomMeasure V p) :=
  bernoulliHomMeasure_def V p ▸ iIndepFun_eval_bernoulliProdMeasure _

private lemma biUnion_appear_card_le {V : Type*} (Φ : CNFFormula V) {d : ℕ}
    (hdeg : ∀ v : V, Φ.varDegree v ≤ d) (S : Finset V) (T : Finset (CNFClause V))
    (hsub : ∀ b ∈ T, b ∈ Φ.clauses ∧ ∃ v ∈ S, b.Appears v) : T.card ≤ S.card * d := by
  classical
  exact (Finset.card_le_card fun b hb ↦ let ⟨hbΦ, v, hvS, hbv⟩ := hsub b hb
    Finset.mem_biUnion.mpr ⟨v, hvS, mem_decFilter.mpr ⟨hbΦ, hbv⟩⟩).trans
    (Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun v _ ↦ by
      simpa [decFilter, CNFFormula.varDegree_def] using hdeg v).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])))

private lemma appear_biUnion_vars_card_le {V : Type*} [DecidableEq V] (Φ : CNFFormula V)
    {m : ℝ} {k d : ℕ} (hΦ : Φ.IsBoundedClauseSAT m k d) (i : V) :
    ((decFilter (fun c : CNFClause V ↦ c.Appears i) Φ.clauses).biUnion CNFClause.vars).card ≤
      d * k := by
  have hΦ' := (CNFFormula.isBoundedClauseSAT_iff).mp hΦ
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g := fun _ ↦ k) fun c hc ↦ by
    rw [CNFClause.card_vars]; exact (hΦ'.1 c (mem_decFilter.mp hc).1).2).trans ?_)
  simpa [decFilter, CNFFormula.varDegree_def, smul_eq_mul] using Nat.mul_le_mul_right k (hΦ'.2 i)

private lemma card_filter_eq_sum_toNat {V : Type*} (s : Finset V) (f : V → Bool) :
    (∑ v ∈ s, (f v).toNat : ℝ) = ((decFilter (fun v ↦ f v = true) s).card : ℝ) := by
  rw [Finset.card_eq_sum_ones, decFilter, Finset.sum_filter]; push_cast
  exact Finset.sum_congr rfl fun v _ ↦ by cases f v <;> simp

private lemma cond_real_apply {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (μ : Measure α) (F A : Set α) : (μ[|F]).real A = μ.real (F ∩ A) / μ.real F := by
  rw [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, inv_mul_eq_div]

private lemma isBoundedClauseSAT_of_isKSAT {V : Type*} {Φ : CNFFormula V} {k d : ℕ}
    (hΦ : Φ.IsKSAT k d) : Φ.IsBoundedClauseSAT (hardSatLambda * (k : ℝ)) k d := by
  have hΦ' := (CNFFormula.isKSAT_iff).mp hΦ
  exact (CNFFormula.isBoundedClauseSAT_iff).mpr ⟨fun c hc ↦ ⟨by
    have : (c.lits.card : ℝ) = k := by exact_mod_cast hΦ'.1 c hc
    nlinarith [hardSatLambda_lt_half], (hΦ'.1 c hc).le⟩, hΦ'.2⟩

private lemma hardSatMeasure_real_singleton_of_satisfies {V : Type*} [Fintype V]
    {Φ : CNFFormula V} (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) {σ : V → Bool} (hσ : Φ.Satisfies σ) :
    (hardSatMeasure Φ hΩ β).real {σ} = Real.exp (β * (trueCount σ : ℝ)) / hardSatZ Φ β := by
  rw [measureReal_def, hardSatMeasure_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
    MeasurableSet.of_discrete, PMF.toOuterMeasure_apply_singleton,
    hardSatPMF_apply_of_satisfies Φ hΩ β hσ,
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le (hardSatZ_pos hΩ β).le)]

private lemma hardSatMeasure_real_singleton_of_not_satisfies {V : Type*} [Fintype V]
    {Φ : CNFFormula V} (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) {σ : V → Bool}
    (hσ : ¬ Φ.Satisfies σ) : (hardSatMeasure Φ hΩ β).real {σ} = 0 := by
  rw [measureReal_def, hardSatMeasure_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _
    MeasurableSet.of_discrete, PMF.toOuterMeasure_apply_singleton,
    hardSatPMF_apply_of_not_satisfies Φ hΩ β hσ, ENNReal.toReal_zero]

end Helpers

/-! ### 1. Marking Lemma (`l:marked_unmarked`) -/
section MarkingLemma

/-- Universal constant for the LLL marking lemma. -/
noncomputable def hardSatMarkingConst : ℝ := (2 / hardSatLambda) * Real.logb 2 (4 * Real.exp 1)
theorem hardSatMarkingConst_def :
    hardSatMarkingConst = (2 / hardSatLambda) * Real.logb 2 (4 * Real.exp 1) := by rfl

private lemma logb_two_one_add_exp_neg_abs_pos (β : ℝ) : 0 < Real.logb 2 (1 + Real.exp (-|β|)) :=
  Real.logb_pos (by norm_num) (by linarith [Real.exp_pos (-|β|)])

private lemma binomial_half_lower_tail_le_exp_kl {V : Type*} (s : Finset V) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    (bernoulliHomMeasure V ⟨1 / 2, by norm_num⟩).real
        {M : V → Bool | (∑ v ∈ s, (M v).toNat : ℝ) ≤ r * (s.card : ℝ)} ≤
      Real.exp (-(s.card : ℝ) * binaryKLDiv r (1 / 2)) := by
  classical
  let P := bernoulliHomMeasure V ⟨1 / 2, by norm_num⟩; let t := Real.log ((1 - r) / r)
  have ht_pos : 0 < t := Real.log_pos ((one_lt_div hr0).mpr (by linarith))
  let φ : Bool → ℝ := fun b ↦ Real.exp (-t * (b.toNat : ℝ))
  let gs : s → (V → Bool) → ℝ := fun v M ↦ φ (M v.1)
  have hgs_indep : iIndepFun gs P := ((bernoulliHom_eval_iIndep V _).comp (fun _ ↦ φ)
    fun _ ↦ measurable_of_countable _).precomp Subtype.val_injective
  have hmgf : ∀ v : s, ∫ M, gs v M ∂P = 1 / (2 * (1 - r)) := fun v ↦ by
    change ∫ M : V → Bool, φ (M v.1) ∂P = _
    rw [← integral_map (measurable_pi_apply v.1).aemeasurable
      (measurable_of_countable φ).aestronglyMeasurable,
      show P.map (fun M : V → Bool ↦ M v.1) = bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
        from bernoulliHomMeasure_def V _ ▸ map_eval_bernoulliProdMeasure _ _,
      integral_bernoulliMeasure]
    simp only [φ, Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, mul_one,
      mul_zero, Real.exp_zero]; change (1 / 2 : ℝ) * Real.exp (-t) + (1 - (1 / 2 : ℝ)) * 1 = _
    rw [Real.exp_neg, Real.exp_log (div_pos (by linarith) hr0), inv_div]
    field_simp [(by linarith : 1 - r ≠ 0)]; ring
  let F : (V → Bool) → ℝ := fun M ↦ Real.exp (-t * ∑ v ∈ s, ((M v).toNat : ℝ))
  have hprod_eq : ∫ M, F M ∂P = (1 / (2 * (1 - r))) ^ s.card := by
    rw [show F = fun M : V → Bool ↦ ∏ v : s, gs v M from funext fun M ↦ by
      dsimp only [F, gs, φ]; rw [Finset.mul_sum, Real.exp_sum]
      exact (Finset.prod_attach s fun v ↦ Real.exp (-t * ((M v).toNat : ℝ))).symm,
      iIndepFun.integral_fun_prod_eq_prod_integral hgs_indep fun v ↦
        ((measurable_of_countable φ).comp (measurable_pi_apply v.1)).aestronglyMeasurable]
    simp_rw [hmgf, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  let ε : ℝ := Real.exp (-t * (r * (s.card : ℝ)))
  have hF_int : Integrable F P := Integrable.of_mem_Icc 0 1
    (Real.continuous_exp.measurable.comp (measurable_const.mul (Finset.measurable_sum s fun v _ ↦
      (measurable_of_countable (fun b : Bool ↦ (b.toNat : ℝ))).comp
        (measurable_pi_apply v)))).aemeasurable
    (ae_of_all P fun M ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))⟩)
  have hsub : {M : V → Bool | (∑ v ∈ s, (M v).toNat : ℝ) ≤ r * (s.card : ℝ)} ⊆
      {M : V → Bool | ε ≤ F M} := fun M hM ↦ by
    change ε ≤ F M; dsimp only [F, ε]; rw [Real.exp_le_exp]; nlinarith [Set.mem_ofPred_eq.mp hM]
  have hmark : ε * P.real {M : V → Bool | ε ≤ F M} ≤ (1 / (2 * (1 - r))) ^ s.card := by
    simpa only [F, hprod_eq] using
      mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ (Real.exp_pos _).le) hF_int ε
  refine ((measureReal_mono hsub (measure_ne_top _ _)).trans
    ((le_div_iff₀' (Real.exp_pos _)).mpr hmark)).trans_eq ?_
  rw [div_eq_inv_mul, ← Real.exp_log (pow_pos (div_pos one_pos
      (mul_pos two_pos (sub_pos.mpr (by linarith)))) _), Real.log_pow, one_div, Real.log_inv,
    show ε⁻¹ = Real.exp (t * (r * (s.card : ℝ))) from by
      dsimp only [ε]; rw [← Real.exp_neg]; ring_nf, ← Real.exp_add]
  congr 1; dsimp only [t]; rw [binaryKLDiv_def, show r / (1 / 2 : ℝ) = 2 * r by ring,
    show (1 - r) / (1 - 1 / 2 : ℝ) = 2 * (1 - r) by ring, Real.log_div (by linarith) hr0.ne',
    Real.log_mul (by norm_num) hr0.ne', Real.log_mul (by norm_num) (by linarith : 1 - r ≠ 0)]; ring

private lemma binomial_half_lt_exp_kl_of_flip {V : Type*} (s : Finset V) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    (bernoulliHomMeasure V ⟨1 / 2, by norm_num⟩).real
        {M : V → Bool | (∑ v ∈ s, ((!M v).toNat : ℝ)) < r * (s.card : ℝ)} ≤
      Real.exp (-(s.card : ℝ) * binaryKLDiv r (1 / 2)) := by
  let ph : unitInterval := ⟨1 / 2, by norm_num⟩
  let A : Set (V → Bool) := {M | (∑ v ∈ s, (M v).toNat : ℝ) ≤ r * (s.card : ℝ)}
  have hA_meas : MeasurableSet A := (Finset.measurable_sum s fun v _ ↦
    (measurable_of_countable fun b : Bool ↦ (b.toNat : ℝ)).comp
      (measurable_pi_apply v)) measurableSet_Iic
  have hmeas_eq : (bernoulliHomMeasure V ph).real (flipConfig ⁻¹' A) =
      (bernoulliHomMeasure V ph).real A := by
    rw [measureReal_def, ← Measure.map_apply measurable_flipConfig hA_meas,
      map_flipConfig_bernoulliHomMeasure,
      show unitInterval.symm ph = ph from by ext; simp [ph]; norm_num, ← measureReal_def]
  exact (measureReal_mono fun M hM ↦ by simpa [A] using le_of_lt hM).trans
    (hmeas_eq ▸ binomial_half_lower_tail_le_exp_kl s hr0 hr1)

/-- Marking Lemma (`\label{l:marked_unmarked}`). -/
theorem exists_hardSat_marking {V : Type*} {Φ : CNFFormula V} {k d : ℕ}
    (hk : 1 ≤ k) (hd : 1 ≤ d) (hΦ : Φ.IsKSAT k d)
    (hk_bound : (k : ℝ) ≥ (2 / hardSatLambda) * Real.logb 2 ((d : ℝ) * k) + hardSatMarkingConst) :
    ∃ M : V → Bool, ∀ c ∈ Φ.clauses, hardSatLambda * (k : ℝ) ≤ (∑ v ∈ c.vars, (M v).toNat : ℝ) ∧
        hardSatLambda * (k : ℝ) ≤ (∑ v ∈ c.vars, ((!M v).toNat : ℝ)) := by
  classical
  let P := bernoulliHomMeasure V ⟨1 / 2, by norm_num⟩
  let bad : CNFClause V → Set (V → Bool) := fun c ↦
    {M | (∑ v ∈ c.vars, (M v).toNat : ℝ) < hardSatLambda * (k : ℝ)} ∪
      {M | (∑ v ∈ c.vars, ((!M v).toNat : ℝ)) < hardSatLambda * (k : ℝ)}
  let D : Digraph (CNFClause V) := ⟨fun c b ↦ ¬ Disjoint (c.vars : Set V) (b.vars : Set V)⟩
  have hD : IsEventDependencyDigraph D bad P := isEventDependencyDigraph_of_blockSigma
    (fun v ↦ measurable_pi_apply v) (bernoulliHom_eval_iIndep V _) (fun c ↦ (c.vars : Set V))
    (fun c ↦ measurableSet_blockSigma_of_dependsOn c.vars (bad c) fun M₁ M₂ hEq ↦ by
      have hs1 : ∑ v ∈ c.vars, ((M₁ v).toNat : ℝ) = ∑ v ∈ c.vars, ((M₂ v).toNat : ℝ) :=
        Finset.sum_congr rfl fun v hv ↦ by rw [hEq v hv]
      have hs2 : ∑ v ∈ c.vars, ((!M₁ v).toNat : ℝ) = ∑ v ∈ c.vars, ((!M₂ v).toNat : ℝ) :=
        Finset.sum_congr rfl fun v hv ↦ by rw [hEq v hv]
      simp only [bad, Set.mem_union, Set.mem_ofPred_eq, hs1, hs2]) fun _ _ _ hnd ↦ hnd
  have hΦ' := (CNFFormula.isKSAT_iff).mp hΦ
  let pBad : ℝ := 2 * Real.exp (-(k : ℝ) * binaryKLDiv hardSatLambda (1 / 2))
  have hpBad : ∀ c ∈ Φ.clauses, P.real (bad c) ≤ pBad := fun c hc ↦ by
    have hcard : c.vars.card = k := by rw [CNFClause.card_vars, hΦ'.1 c hc]
    have hsub1 : {M : V → Bool | (∑ v ∈ c.vars, (M v).toNat : ℝ) < hardSatLambda * (k : ℝ)} ⊆
        {M : V → Bool | (∑ v ∈ c.vars, (M v).toNat : ℝ) ≤ hardSatLambda * (c.vars.card : ℝ)} :=
      fun M hM ↦ by
        change (∑ v ∈ c.vars, (M v).toNat : ℝ) ≤ hardSatLambda * (c.vars.card : ℝ)
        rw [hcard]; exact le_of_lt (Set.mem_ofPred_eq.mp hM)
    have hA1 := (measureReal_mono hsub1 (measure_ne_top _ _)).trans
      (binomial_half_lower_tail_le_exp_kl c.vars hardSatLambda_pos hardSatLambda_lt_half)
    have hA2 := binomial_half_lt_exp_kl_of_flip c.vars hardSatLambda_pos hardSatLambda_lt_half
    rw [hcard] at hA1 hA2; exact (measureReal_union_le _ _).trans (by linarith)
  have hcrit : Real.exp 1 * pBad * ((k * d : ℕ) + 1 : ℝ) ≤ 1 := by
    have hlam : binaryKLDiv hardSatLambda (1 / 2) = hardSatLambda / 2 * Real.log 2 := by
      have h := hardSatLambda_spec; rw [Real.logb, Real.log_exp] at h
      have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      field_simp [hl2.ne'] at h ⊢; linarith
    have hk_log :
        Real.logb 2 (4 * Real.exp 1 * ((d : ℝ) * k)) ≤ (k : ℝ) * (hardSatLambda / 2) := by
      rw [hardSatMarkingConst_def] at hk_bound; rw [Real.logb_mul (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hk_bound (div_nonneg hardSatLambda_pos.le zero_le_two)
      have halg : hardSatLambda / 2 * (2 / hardSatLambda * Real.logb 2 ((d : ℝ) * k) +
          2 / hardSatLambda * Real.logb 2 (4 * Real.exp 1)) =
          Real.logb 2 (4 * Real.exp 1) + Real.logb 2 ((d : ℝ) * k) := by
        field_simp [hardSatLambda_pos.ne']; ring
      linarith
    have h2pow : 4 * Real.exp 1 * ((d : ℝ) * k) ≤
        Real.exp ((k : ℝ) * binaryKLDiv hardSatLambda (1 / 2)) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm.trans_le
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_log).trans_eq
          (by rw [Real.rpow_def_of_pos (by norm_num), hlam]; ring_nf))
    have h1dk : (1 : ℝ) ≤ (d : ℝ) * k := by exact_mod_cast Nat.mul_pos hd hk
    have hmain : Real.exp 1 * 2 * (((k * d : ℕ) : ℝ) + 1) ≤
        Real.exp ((k : ℝ) * binaryKLDiv hardSatLambda (1 / 2)) := by
      push_cast; nlinarith [Real.exp_pos 1]
    refine (div_le_one_of_le₀ hmain (Real.exp_pos _).le).trans_eq' ?_
    dsimp only [pBad]; rw [neg_mul, Real.exp_neg]; ring
  rcases exists_forall_notMem_of_symmetric_lovasz_local_lemma hD hpBad (fun c hc ↦
    (biUnion_appear_card_le Φ hΦ'.2 c.vars _ fun b hb ↦ by
      simp only [Digraph.mem_outNeighborFinsetIn, D, Finset.disjoint_coe,
        Finset.not_disjoint_iff] at hb
      rcases hb.2.2 with ⟨v, hvc, hvb⟩; exact ⟨hb.1, v, hvc, (CNFClause.mem_vars).mp hvb⟩).trans_eq
      (by rw [CNFClause.card_vars, hΦ'.1 c hc])) hcrit with ⟨M, hM⟩
  exact ⟨M, fun c hc ↦ by simpa [bad, not_or, not_lt] using hM c hc⟩

end MarkingLemma

/-! ### 2. Tilted Product Distribution & Asymmetric LLL (`lemma:LLL`) -/
section TiltedLLL

/-- Parameter $p_\beta = \frac{e^\beta}{1 + e^\beta} \in (0, 1)$. -/
noncomputable def hardSatProb (β : ℝ) : unitInterval := ⟨Real.exp β / (1 + Real.exp β),
  div_nonneg (Real.exp_pos β).le (add_pos one_pos (Real.exp_pos β)).le,
  (div_le_one (add_pos one_pos (Real.exp_pos β))).mpr (by linarith)⟩
theorem hardSatProb_coe (β : ℝ) : (hardSatProb β : ℝ) = Real.exp β / (1 + Real.exp β) := by rfl
theorem hardSatProb_one_sub (β : ℝ) : 1 - (hardSatProb β : ℝ) = 1 / (1 + Real.exp β) := by
  rw [hardSatProb_coe]; field_simp [(add_pos one_pos (Real.exp_pos β)).ne']; ring

/-- Tilted independent Bernoulli product measure $\mu_\beta$ on `V → Bool`. -/
noncomputable def hardSatProdMeasure (V : Type*) (β : ℝ) : Measure (V → Bool) :=
  bernoulliHomMeasure V (hardSatProb β)
theorem hardSatProdMeasure_def (V : Type*) (β : ℝ) :
    hardSatProdMeasure V β = bernoulliHomMeasure V (hardSatProb β) := by rfl
instance instIsProbabilityMeasureHardSatProd (V : Type*) (β : ℝ) :
    IsProbabilityMeasure (hardSatProdMeasure V β) := by rw [hardSatProdMeasure_def]; infer_instance

private lemma hardSatProdMeasure_real_singleton_eq {V : Type*} [Fintype V] (β : ℝ)
    (σ : V → Bool) : (hardSatProdMeasure V β).real {σ} =
      Real.exp (β * (trueCount σ : ℝ)) / (1 + Real.exp β) ^ Fintype.card V := by
  rw [hardSatProdMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
  have hfac : ∀ v : V, (if σ v then (hardSatProb β : ℝ) else 1 - (hardSatProb β : ℝ)) =
      Real.exp (β * ((σ v).toNat : ℝ)) / (1 + Real.exp β) := fun v ↦ by
    cases hσv : σ v <;> [simp [hardSatProb_one_sub]; simp [hardSatProb_coe]]
  simp_rw [hfac, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
    ← Finset.mul_sum, trueCount_eq_sum_toNat]; push_cast; rfl

/-- Conditioning `hardSatProdMeasure V β` on `Φ.Satisfies` yields `hardSatMeasure Φ hΩ β`. -/
theorem hardSatMeasure_eq_cond_hardSatProdMeasure {V : Type*} [Fintype V] {Φ : CNFFormula V}
    (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) :
    hardSatMeasure Φ hΩ β = (hardSatProdMeasure V β)[|{σ : V → Bool | Φ.Satisfies σ}] := by
  classical
  let μ := hardSatProdMeasure V β; let Ωset : Set (V → Bool) := {σ | Φ.Satisfies σ}
  have hμΩ : μ.real Ωset = hardSatZ Φ β / (1 + Real.exp β) ^ Fintype.card V := by
    rw [show Ωset = ⋃ σ ∈ Φ.satFinset, ({σ} : Set (V → Bool)) from by
      ext σ; simp [Ωset, CNFFormula.mem_satFinset],
      measureReal_biUnion_finset (fun a _ b _ h ↦ Set.disjoint_singleton.mpr h)
        fun _ _ ↦ measurableSet_singleton _]
    dsimp only [μ]; simp_rw [hardSatProdMeasure_real_singleton_eq, ← Finset.sum_div, ← hardSatZ_def]
  refine Measure.ext_iff_singleton.mpr fun σ ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ {σ}),
    ← ENNReal.ofReal_toReal (measure_ne_top (μ[|Ωset]) {σ})]; congr 1
  rw [← measureReal_def, ← measureReal_def, cond_real_apply]; by_cases hσ : Φ.Satisfies σ
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hσ),
      hardSatMeasure_real_singleton_of_satisfies hΩ β hσ, hardSatProdMeasure_real_singleton_eq, hμΩ]
    field_simp [(pow_pos (add_pos one_pos (Real.exp_pos β)) _).ne', (hardSatZ_pos hΩ β).ne']
  · rw [show Ωset ∩ {σ} = ∅ from by ext τ; simp [Ωset, hσ],
      hardSatMeasure_real_singleton_of_not_satisfies hΩ β hσ, measureReal_empty, zero_div]

private lemma hardSatProdMeasure_clause_unsat {V : Type*} (β : ℝ) (c : CNFClause V) :
    (hardSatProdMeasure V β).real {σ : V → Bool | ¬ c.SatisfiedBy σ} =
      ∏ p ∈ c.lits, if p.2 then 1 - (hardSatProb β : ℝ) else (hardSatProb β : ℝ) := by
  classical
  let badVar : V → Set (V → Bool) := fun v ↦ {σ | ∃ b : Bool, (v, b) ∈ c.lits ∧ σ v ≠ b}
  have hset_eq : {σ : V → Bool | ¬ c.SatisfiedBy σ} = ⋂ v ∈ c.vars, badVar v := by
    ext σ; simp only [Set.mem_ofPred_eq, CNFClause.satisfiedBy_iff, not_exists, not_and,
      Set.mem_iInter, CNFClause.mem_vars, CNFClause.appears_iff, badVar]
    exact ⟨fun hns v ⟨b, hb⟩ ↦ ⟨b, hb, hns (v, b) hb⟩,
      fun h ⟨v, b⟩ hvb heq ↦ let ⟨_, hb', hneq⟩ := h v ⟨b, hvb⟩; hneq (c.nodupVars hvb hb' ▸ heq)⟩
  have hmeas_bad : ∀ v ∈ c.vars,
      MeasurableSet[(inferInstance : MeasurableSpace Bool).comap (fun σ : V → Bool ↦ σ v)]
        (badVar v) := fun v hv ↦ by
    rcases (CNFClause.appears_iff).mp ((CNFClause.mem_vars).mp hv) with ⟨b, hb⟩
    rw [show badVar v = (fun σ : V → Bool ↦ σ v) ⁻¹' {(!b)} from by
      ext σ; simp only [badVar, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun ⟨b', hb', hneq⟩ ↦ ?_, fun heq ↦ ⟨b, hb, by rw [heq]; cases b <;> simp⟩⟩
      rw [c.nodupVars hb' hb] at hneq; cases b <;> cases hσv : σ v <;> simp_all]
    exact ⟨{(!b)}, MeasurableSet.of_discrete, rfl⟩
  rw [hset_eq, measureReal_def, hardSatProdMeasure_def,
    iIndepFun.meas_biInter (bernoulliHom_eval_iIndep V _) hmeas_bad, ENNReal.toReal_prod]
  let f : {v : V // v ∈ c.vars} → {p : V × Bool // p ∈ c.lits} := fun v ↦
    let hb := (CNFClause.appears_iff).mp ((CNFClause.mem_vars).mp v.2)
    ⟨(v.1, Classical.choose hb), Classical.choose_spec hb⟩
  let g : {p : V × Bool // p ∈ c.lits} → {v : V // v ∈ c.vars} := fun p ↦
    ⟨p.1.1, (CNFClause.mem_vars).mpr ((CNFClause.appears_iff).mpr ⟨p.1.2, p.2⟩)⟩
  rw [← Finset.prod_attach c.vars, ← Finset.prod_attach c.lits]
  refine Finset.prod_bij (fun v _ ↦ f v) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ by simpa using congrArg g h)
    (fun p _ ↦ ⟨g p, Finset.mem_univ _, Subtype.ext (Prod.ext rfl (c.nodupVars
      (Classical.choose_spec ((CNFClause.appears_iff).mp ((CNFClause.mem_vars).mp (g p).2)))
      p.2))⟩) fun v _ ↦ ?_
  rw [show badVar v.1 = {σ : V → Bool | σ v.1 = !(f v).1.2} from by
    ext σ; simp only [badVar, Set.mem_ofPred_eq]
    refine ⟨fun ⟨b', hb', hneq⟩ ↦ ?_,
      fun heq ↦ ⟨(f v).1.2, (f v).2, by rw [heq]; cases (f v).1.2 <;> simp⟩⟩
    have hb_eq : b' = (f v).1.2 := c.nodupVars hb' (f v).2
    rw [← hb_eq]; cases b' <;> cases hσ : σ v.1 <;> simp_all,
    ← measureReal_def, bernoulliHomMeasure_def]
  cases (f v).1.2 <;>
    simp [bernoulliProdMeasure_real_eval_true, bernoulliProdMeasure_real_eval_false]

private lemma hardSatProdMeasure_clause_unsat_le {V : Type*} (β : ℝ) (c : CNFClause V) :
    (hardSatProdMeasure V β).real {σ : V → Bool | ¬ c.SatisfiedBy σ} ≤
      (1 + Real.exp (-|β|))⁻¹ ^ c.lits.card := by
  rw [hardSatProdMeasure_clause_unsat]
  refine (Finset.prod_le_prod₀ (g := fun _ : V × Bool ↦ (1 + Real.exp (-|β|))⁻¹) (fun p _ ↦ by
    cases p.2 <;> [exact (hardSatProb β).2.1; exact sub_nonneg.mpr (hardSatProb β).2.2])
    fun p _ ↦ ?_).trans_eq (Finset.prod_const _)
  have hden_pos : 0 < 1 + Real.exp β := add_pos one_pos (Real.exp_pos β); cases p.2
  · simp only [Bool.false_eq_true, ↓reduceIte, hardSatProb_coe]
    rw [show Real.exp β / (1 + Real.exp β) = (1 + Real.exp (-β))⁻¹ from by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos β).ne', hden_pos.ne']; ring,
      inv_le_inv₀ (add_pos one_pos (Real.exp_pos (-β))) (add_pos one_pos (Real.exp_pos (-|β|)))]
    linarith [Real.exp_le_exp.mpr (show -|β| ≤ -β by linarith [le_abs_self β])]
  · simp only [↓reduceIte, hardSatProb_one_sub, one_div]
    rw [inv_le_inv₀ hden_pos (add_pos one_pos (Real.exp_pos (-|β|)))]
    linarith [Real.exp_le_exp.mpr (neg_abs_le β)]

/-- Tilted LLL distribution bound (`\label{lemma:LLL}`). -/
theorem hardSat_asymmetric_lll_cond_le {V : Type*} [Fintype V] (Φ : CNFFormula V) (β : ℝ)
    (x : CNFClause V → ℝ) (hx : ∀ c ∈ Φ.clauses, 0 ≤ x c ∧ x c < 1)
    (hLLL : ∀ c ∈ Φ.clauses, (hardSatProdMeasure V β).real {σ : V → Bool | ¬ c.SatisfiedBy σ} ≤
        x c * ∏ b ∈ @Finset.filter _ (fun b ↦ b ≠ c ∧ ¬ Disjoint c.vars b.vars)
          (Classical.decPred _) Φ.clauses, (1 - x b))
    (E : Set (V → Bool)) (S : Finset V)
    (hE_dep : ∀ σ τ : V → Bool, (∀ v ∈ S, σ v = τ v) → (σ ∈ E ↔ τ ∈ E)) :
    ∃ hΩ : ∃ σ, Φ.Satisfies σ, (hardSatMeasure Φ hΩ β).real E ≤
        (hardSatProdMeasure V β).real E * (∏ b ∈ @Finset.filter _ (fun b ↦ ¬ Disjoint S b.vars)
            (Classical.decPred _) Φ.clauses, (1 - x b))⁻¹ := by
  classical
  let A : CNFClause V → Set (V → Bool) := fun c ↦ {σ | ¬ c.SatisfiedBy σ}
  have hA_supp : ∀ c : CNFClause V, MeasurableSet[TauCeti.Probability.blockSigma
        (fun v (σ : V → Bool) ↦ σ v) (c.vars : Set V)] (A c) := fun c ↦
    measurableSet_blockSigma_of_dependsOn c.vars (A c) fun σ τ hEq ↦ by
      have hsat : c.SatisfiedBy σ ↔ c.SatisfiedBy τ := by
        simp only [CNFClause.satisfiedBy_iff]
        refine ⟨fun ⟨p, hp, h⟩ ↦ ⟨p, hp, ?_⟩, fun ⟨p, hp, h⟩ ↦ ⟨p, hp, ?_⟩⟩
        · rw [← hEq p.1 ((CNFClause.mem_vars).mpr ((CNFClause.appears_iff).mpr ⟨p.2, hp⟩)), h]
        · rw [hEq p.1 ((CNFClause.mem_vars).mpr ((CNFClause.appears_iff).mpr ⟨p.2, hp⟩)), h]
      simp [A, hsat]
  let D : Digraph (CNFClause V) := ⟨fun c b ↦ ¬ Disjoint (c.vars : Set V) (b.vars : Set V)⟩
  have hres := asymmetric_lovasz_local_lemma_cond_le_of_blockSigma (fun v ↦ measurable_pi_apply v)
    (bernoulliHom_eval_iIndep V _) hA_supp (fun _ _ _ h ↦ h) hx (fun c hc ↦ by
      rw [show D.outNeighborFinsetIn Φ.clauses c =
          @Finset.filter _ (fun b ↦ b ≠ c ∧ ¬ Disjoint c.vars b.vars)
            (Classical.decPred _) Φ.clauses from by
        ext b; simp [Digraph.mem_outNeighborFinsetIn, D, Finset.disjoint_coe]]
      exact hLLL c hc)
    (measurableSet_blockSigma_of_dependsOn S E hE_dep)
    (@Finset.filter_subset _ _ (Classical.decPred _) _) fun b hb hnd ↦
      (@Finset.mem_filter _ _ (Classical.decPred _) Φ.clauses b).mpr
        ⟨hb, fun hd ↦ hnd (Finset.disjoint_coe.mpr hd)⟩
  have hΩ : ∃ σ, Φ.Satisfies σ :=
    let ⟨σ, hσ⟩ := hres.1; ⟨σ, (CNFFormula.satisfies_iff).mpr fun c hc ↦ by simpa [A] using hσ c hc⟩
  refine ⟨hΩ, ?_⟩
  rw [hardSatMeasure_eq_cond_hardSatProdMeasure hΩ β,
    show {σ : V → Bool | Φ.Satisfies σ} = ⋂ c ∈ Φ.clauses, (A c)ᶜ from by
      ext σ; simp [A, CNFFormula.satisfies_iff]]
  exact hres.2

end TiltedLLL

private lemma hardSatMeasure_ae_satisfies {V : Type*} [Fintype V] {Φ : CNFFormula V}
    (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) : ∀ᵐ σ ∂(hardSatMeasure Φ hΩ β), Φ.Satisfies σ := by
  rw [ae_iff, hardSatMeasure_eq_cond_hardSatProdMeasure hΩ β, cond_apply MeasurableSet.of_discrete,
    show {σ : V → Bool | Φ.Satisfies σ} ∩ {σ : V → Bool | ¬ Φ.Satisfies σ} = ∅ from by
      ext σ; simp, measure_empty, mul_zero]

private lemma hardSatMeasure_real_eq_inter_satisfies {V : Type*} [Fintype V] {Φ : CNFFormula V}
    (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) (A : Set (V → Bool)) :
    (hardSatMeasure Φ hΩ β).real A =
      (hardSatMeasure Φ hΩ β).real ({σ : V → Bool | Φ.Satisfies σ} ∩ A) := by
  rw [measureReal_def, measureReal_def]; congr 1; refine measure_congr ?_
  filter_upwards [hardSatMeasure_ae_satisfies hΩ β] with σ hσ; simp [hσ]

private lemma hardSatMeasure_real_mono_of_satisfies {V : Type*} [Fintype V] {Φ : CNFFormula V}
    (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) {A B : Set (V → Bool)}
    (hsub : ∀ σ, Φ.Satisfies σ → σ ∈ A → σ ∈ B) :
    (hardSatMeasure Φ hΩ β).real A ≤ (hardSatMeasure Φ hΩ β).real B := by
  rw [measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hardSatMeasure_ae_satisfies hΩ β] with σ hσ hA; exact hsub σ hσ hA

/-! ### 3. Errata Counterexample (`output.tex:772,1080`) & Repaired Flippable Bounds -/
section FlippableAndCounterexample

private def mkCE3 (l₁ l₂ l₃ : Fin 5 × Bool) (h₁₂ : l₁.1 ≠ l₂.1 := by decide)
    (h₁₃ : l₁.1 ≠ l₃.1 := by decide) (h₂₃ : l₂.1 ≠ l₃.1 := by decide) : CNFClause (Fin 5) where
  lits := {l₁, l₂, l₃}
  nodupVars := fun _ _ _ ha hb ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at ha hb
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hb with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
      first | rfl | exact absurd h1 h₁₂ | exact absurd h1 h₁₃ | exact absurd h1 h₂₃ |
        exact absurd h1.symm h₁₂ | exact absurd h1.symm h₁₃ | exact absurd h1.symm h₂₃

private lemma mkCE3_card (l₁ l₂ l₃ : Fin 5 × Bool)
    (h₁₂ : l₁.1 ≠ l₂.1) (h₁₃ : l₁.1 ≠ l₃.1) (h₂₃ : l₂.1 ≠ l₃.1) :
    (mkCE3 l₁ l₂ l₃ h₁₂ h₁₃ h₂₃).lits.card = 3 := by
  have ha : l₁ ∉ ({l₂, l₃} : Finset (Fin 5 × Bool)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> [exact h₁₂ h; exact h₁₃ h]
  have hb : l₂ ∉ ({l₃} : Finset (Fin 5 × Bool)) := by
    simp only [Finset.mem_singleton, Prod.ext_iff]; rintro ⟨h, _⟩; exact h₂₃ h
  dsimp only [mkCE3]; rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb,
    Finset.card_singleton]

private abbrev ceC1 : CNFClause (Fin 5) := mkCE3 (0, true) (1, true) (2, true)
private abbrev ceC2 : CNFClause (Fin 5) := mkCE3 (0, true) (3, true) (4, true)
private abbrev ceC3 : CNFClause (Fin 5) := mkCE3 (1, false) (2, true) (3, true)
private abbrev ceC4 : CNFClause (Fin 5) := mkCE3 (2, false) (3, true) (4, true)
private abbrev ceC5 : CNFClause (Fin 5) := mkCE3 (3, false) (4, true) (1, true)
private abbrev ceC6 : CNFClause (Fin 5) := mkCE3 (4, false) (1, true) (2, true)

/-- Explicit 5-variable, 6-clause 3-SAT formula (`k = 3, d = 4`) for the negative-`β` erratum. -/
noncomputable def negBetaCounterexampleFormula : CNFFormula (Fin 5) :=
  let _ : DecidableEq (CNFClause (Fin 5)) := Classical.decEq _
  ⟨{ceC1, ceC2, ceC3, ceC4, ceC5, ceC6}⟩

private def ceGroundState : Fin 5 → Bool | 0 => true | _ => false

private lemma ceClause_varDegree_le {l₁ l₂ l₃ : Fin 5 × Bool} {h₁₂ h₁₃ h₂₃} {v : Fin 5} :
    (mkCE3 l₁ l₂ l₃ h₁₂ h₁₃ h₂₃).Appears v → v = l₁.1 ∨ v = l₂.1 ∨ v = l₃.1 := by
  simp only [CNFClause.appears_iff, mkCE3, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff]; rintro ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> tauto

theorem negBetaCounterexampleFormula_isKSAT : negBetaCounterexampleFormula.IsKSAT 3 4 := by
  classical
  rw [CNFFormula.isKSAT_iff]; refine ⟨fun c hc ↦ ?_, fun v ↦ ?_⟩
  · simp only [negBetaCounterexampleFormula, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact mkCE3_card _ _ _ _ _ _
  · rw [CNFFormula.varDegree_def]
    let S : Finset (CNFClause (Fin 5)) := match v with
      | 0 => {ceC1, ceC2} | 1 => {ceC1, ceC3, ceC5, ceC6} | 2 => {ceC1, ceC3, ceC4, ceC6}
      | 3 => {ceC2, ceC3, ceC4, ceC5} | 4 => {ceC2, ceC4, ceC5, ceC6}
    have hS_le : S.card ≤ 4 := by
      fin_cases v
      · exact Finset.card_le_two.trans (by decide)
      all_goals exact Finset.card_le_four
    refine (Finset.card_le_card (t := S) fun c hc ↦ ?_).trans hS_le
    rcases mem_decFilter.mp hc with ⟨hcΦ, ha⟩
    simp only [negBetaCounterexampleFormula, Finset.mem_insert, Finset.mem_singleton] at hcΦ
    rcases hcΦ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      have hlv := ceClause_varDegree_le ha <;> fin_cases v <;>
      first | (exfalso; revert hlv; decide) | simp [S]

private lemma ceGroundState_satisfies : negBetaCounterexampleFormula.Satisfies ceGroundState := by
  rw [CNFFormula.satisfies_iff]; intro c hc
  simp only [negBetaCounterexampleFormula, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (CNFClause.satisfiedBy_iff).mpr ⟨(0, true), by simp [mkCE3], rfl⟩
  · exact (CNFClause.satisfiedBy_iff).mpr ⟨(0, true), by simp [mkCE3], rfl⟩
  · exact (CNFClause.satisfiedBy_iff).mpr ⟨(1, false), by simp [mkCE3], by decide⟩
  · exact (CNFClause.satisfiedBy_iff).mpr ⟨(2, false), by simp [mkCE3], by decide⟩
  · exact (CNFClause.satisfiedBy_iff).mpr ⟨(3, false), by simp [mkCE3], by decide⟩
  · exact (CNFClause.satisfiedBy_iff).mpr ⟨(4, false), by simp [mkCE3], by decide⟩

private lemma ceGroundState_unique_of_trueCount_le_one (σ : Fin 5 → Bool)
    (hσ : negBetaCounterexampleFormula.Satisfies σ) (hc : trueCount σ ≤ 1) :
    σ = ceGroundState := by
  rw [CNFFormula.satisfies_iff] at hσ
  have hc1 := (CNFClause.satisfiedBy_iff).mp (hσ ceC1 (by simp [negBetaCounterexampleFormula]))
  have hc2 := (CNFClause.satisfiedBy_iff).mp (hσ ceC2 (by simp [negBetaCounterexampleFormula]))
  simp only [ceC1, ceC2, mkCE3, Finset.mem_insert, Finset.mem_singleton,
    exists_eq_or_imp, exists_eq_left] at hc1 hc2
  rw [trueCount_eq_sum_toNat, Fin.sum_univ_five] at hc; have h0 : σ 0 = true := by
    by_contra h0f; have h0' : σ 0 = false := Bool.eq_false_iff.mpr h0f
    simp only [h0', Bool.false_eq_true, false_or] at hc1 hc2
    have h12 : (σ 1).toNat + (σ 2).toNat ≥ 1 := by rcases hc1 with h | h <;> simp [h]
    have h34 : (σ 3).toNat + (σ 4).toNat ≥ 1 := by rcases hc2 with h | h <;> simp [h]
    omega
  rw [h0, Bool.toNat_true] at hc
  have h1 : σ 1 = false := by cases h : σ 1 <;> [rfl; (rw [h, Bool.toNat_true] at hc; omega)]
  have h2 : σ 2 = false := by cases h : σ 2 <;> [rfl; (rw [h, Bool.toNat_true] at hc; omega)]
  have h3 : σ 3 = false := by cases h : σ 3 <;> [rfl; (rw [h, Bool.toNat_true] at hc; omega)]
  have h4 : σ 4 = false := by cases h : σ 4 <;> [rfl; (rw [h, Bool.toNat_true] at hc; omega)]
  ext v; fin_cases v <;> simp [ceGroundState, h0, h1, h2, h3, h4]

private lemma ceGroundState_not_isFlippable (i : Fin 5) :
    ¬ negBetaCounterexampleFormula.IsFlippable ceGroundState i := by
  intro hf; have hfl := (CNFFormula.isFlippable_iff).mp hf
  have hfl1 := (CNFFormula.satisfies_iff).mp hfl.1; have hfl2 := (CNFFormula.satisfies_iff).mp hfl.2
  fin_cases i
  · simpa [ceC1, mkCE3, updateCoord_same, updateCoord_of_ne, ceGroundState] using
      (CNFClause.satisfiedBy_iff).mp (hfl2 ceC1 (by simp [negBetaCounterexampleFormula]))
  · simpa [ceC3, mkCE3, updateCoord_same, updateCoord_of_ne, ceGroundState] using
      (CNFClause.satisfiedBy_iff).mp (hfl1 ceC3 (by simp [negBetaCounterexampleFormula]))
  · simpa [ceC4, mkCE3, updateCoord_same, updateCoord_of_ne, ceGroundState] using
      (CNFClause.satisfiedBy_iff).mp (hfl1 ceC4 (by simp [negBetaCounterexampleFormula]))
  · simpa [ceC5, mkCE3, updateCoord_same, updateCoord_of_ne, ceGroundState] using
      (CNFClause.satisfiedBy_iff).mp (hfl1 ceC5 (by simp [negBetaCounterexampleFormula]))
  · simpa [ceC6, mkCE3, updateCoord_same, updateCoord_of_ne, ceGroundState] using
      (CNFClause.satisfiedBy_iff).mp (hfl1 ceC6 (by simp [negBetaCounterexampleFormula]))

/-- Errata counterexample (`output.tex:772,782,1080,1107`). -/
theorem exists_neg_beta_flippable_counterexample (C₀ : ℝ) :
    let Φ := negBetaCounterexampleFormula; ∃ (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ),
      β < 0 ∧ Φ.IsKSAT 3 4 ∧ Φ.IsBoundedClauseSAT (hardSatLambda * 3) 3 4 ∧
      (3 : ℝ) ≥ (2 * Real.logb 2 ((4 : ℝ) * 3) + C₀) /
        (hardSatLambda * Real.logb 2 (1 + Real.exp (-β))) ∧
      (hardSatMeasure Φ hΩ β).real {σ | Φ.IsFlippable σ 0} < 1 / 2 ∧
      ∀ (R : Finset (Fin 5)), R.Nonempty → ∀ (M : Fin 5 → Bool), (hardSatMeasure Φ hΩ β).real
          {σ | (R.card : ℝ) / 3 ≤ ∑ i ∈ R, markedFlippableInd Φ M σ i} < 1 / 2 := by
  classical
  let Φ := negBetaCounterexampleFormula
  have hΩ : ∃ σ, Φ.Satisfies σ := ⟨ceGroundState, ceGroundState_satisfies⟩
  let T : ℝ := max 1 ((2 * Real.logb 2 ((4 : ℝ) * 3) + C₀) / (3 * hardSatLambda))
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos (le_max_left _ _)
  let β : ℝ := -Real.log (max ((2 : ℝ) ^ T) 128)
  have hβ_neg : β < 0 :=
    neg_neg_of_pos (Real.log_pos (by linarith [le_max_right ((2 : ℝ) ^ T) 128]))
  have hexp_negβ : Real.exp (-β) = max ((2 : ℝ) ^ T) 128 := by
    dsimp only [β]; rw [neg_neg, Real.exp_log (by linarith [le_max_right ((2 : ℝ) ^ T) 128])]
  have hlog_ge : T ≤ Real.logb 2 (1 + Real.exp (-β)) := by
    rw [show T = Real.logb 2 ((2 : ℝ) ^ T) from (Real.logb_rpow zero_lt_two (by norm_num)).symm,
      Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
      (by rw [hexp_negβ]; linarith [le_max_left ((2 : ℝ) ^ T) 128])) (Real.log_pos (by norm_num)).le
  have hcond_width : (3 : ℝ) ≥ (2 * Real.logb 2 ((4 : ℝ) * 3) + C₀) /
      (hardSatLambda * Real.logb 2 (1 + Real.exp (-β))) := by
    rw [ge_iff_le, div_le_iff₀ (mul_pos hardSatLambda_pos (lt_of_lt_of_le hT_pos hlog_ge))]
    have hmax := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3) hardSatLambda_pos)).mp
      (le_max_right 1 ((2 * Real.logb 2 ((4 : ℝ) * 3) + C₀) / (3 * hardSatLambda)))
    have hmul : T * (3 * hardSatLambda) ≤ Real.logb 2 (1 + Real.exp (-β)) * (3 * hardSatLambda) :=
      mul_le_mul_of_nonneg_right hlog_ge (mul_pos (by norm_num : (0 : ℝ) < 3) hardSatLambda_pos).le
    exact (hmax.trans hmul).trans_eq (by ring)
  have hZ_ge : Real.exp β ≤ hardSatZ Φ β := by
    have hce : trueCount ceGroundState = 1 := by
      rw [trueCount_eq_sum_toNat, Fin.sum_univ_five]; simp [ceGroundState]
    rw [hardSatZ_def]
    simpa [hce] using Finset.single_le_sum (f := fun σ ↦ Real.exp (β * (trueCount σ : ℝ)))
      (fun _ _ ↦ (Real.exp_pos _).le) (Φ.mem_satFinset.mpr ceGroundState_satisfies)
  have hnon_ce_le :
      (hardSatMeasure Φ hΩ β).real {σ : Fin 5 → Bool | σ ≠ ceGroundState} < 1 / 2 := by
    let S : Finset (Fin 5 → Bool) := Φ.satFinset.erase ceGroundState
    have hmeas_eq : (hardSatMeasure Φ hΩ β).real {σ : Fin 5 → Bool | σ ≠ ceGroundState} =
        ∑ σ ∈ S, (hardSatMeasure Φ hΩ β).real {σ} := by
      rw [hardSatMeasure_real_eq_inter_satisfies hΩ β,
        show {σ : Fin 5 → Bool | Φ.Satisfies σ} ∩ {σ | σ ≠ ceGroundState} =
          ⋃ σ ∈ S, ({σ} : Set (Fin 5 → Bool)) from by
            ext σ; simp [S, CNFFormula.mem_satFinset, and_comm]]
      exact measureReal_biUnion_finset (fun a _ b _ h ↦ Set.disjoint_singleton.mpr h)
        fun _ _ ↦ measurableSet_singleton _
    have hterm_le : ∀ σ ∈ S, (hardSatMeasure Φ hΩ β).real {σ} ≤ Real.exp β := fun σ hσ ↦ by
      rw [Finset.mem_erase, CNFFormula.mem_satFinset] at hσ
      have htc : (2 : ℝ) ≤ (trueCount σ : ℝ) := by
        exact_mod_cast (by by_contra! hlt; exact hσ.1 (ceGroundState_unique_of_trueCount_le_one
          σ hσ.2 (Nat.lt_succ_iff.mp hlt)) : 2 ≤ trueCount σ)
      have hβtc : β * (trueCount σ : ℝ) ≤ 2 * β :=
        (mul_le_mul_of_nonpos_left htc hβ_neg.le).trans_eq (mul_comm β 2)
      rw [hardSatMeasure_real_singleton_of_satisfies hΩ β hσ.2]
      refine (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hβtc)
        (Real.exp_pos _) hZ_ge).trans_eq ?_
      rw [show (2 : ℝ) * β = β + β by ring, Real.exp_add,
        mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
    have hexp_β_lt : Real.exp β ≤ 1 / 128 := by
      rw [show β = -(-β) by ring, Real.exp_neg, hexp_negβ, one_div]
      exact inv_anti₀ (by norm_num) (le_max_right _ _)
    have hS_real : (S.card : ℝ) ≤ 32 := by exact_mod_cast (Finset.card_le_univ S).trans_eq (by simp)
    rw [hmeas_eq]; refine (Finset.sum_le_sum hterm_le).trans_lt ?_
    rw [Finset.sum_const, nsmul_eq_mul]; nlinarith [Real.exp_pos β]
  have hsub1 : {σ : Fin 5 → Bool | Φ.IsFlippable σ 0} ⊆ {σ | σ ≠ ceGroundState} :=
    fun σ (hσ : Φ.IsFlippable σ 0) heq ↦ ceGroundState_not_isFlippable 0 (heq ▸ hσ)
  refine ⟨hΩ, β, hβ_neg, negBetaCounterexampleFormula_isKSAT,
    by simpa using isBoundedClauseSAT_of_isKSAT negBetaCounterexampleFormula_isKSAT, hcond_width,
    (measureReal_mono hsub1 (measure_ne_top _ _)).trans_lt hnon_ce_le, fun R hR M ↦ ?_⟩
  have hsub2 : {σ : Fin 5 → Bool | (R.card : ℝ) / 3 ≤ ∑ i ∈ R, markedFlippableInd Φ M σ i} ⊆
      {σ | σ ≠ ceGroundState} := fun σ (hσ : (R.card : ℝ) / 3 ≤ _) heq ↦ by
    rw [heq] at hσ
    have hsum0 : ∑ i ∈ R, markedFlippableInd Φ M ceGroundState i = 0 := Finset.sum_eq_zero
      fun i _ ↦ markedFlippableInd_of_false fun hm ↦
        ceGroundState_not_isFlippable i (hm.isFlippable ceGroundState_satisfies)
    linarith [div_pos (Nat.cast_pos.mpr hR.card_pos) (by norm_num : (0 : ℝ) < 3)]
  exact (measureReal_mono hsub2 (measure_ne_top _ _)).trans_lt hnon_ce_le

/-- Explicit universal constant for the repaired flippable-variable LLL lower bounds. -/
noncomputable def hardSatFlippableConst : ℝ := (2 / hardSatLambda) * Real.logb 2 (4 * Real.exp 1)
theorem hardSatFlippableConst_def :
    hardSatFlippableConst = (2 / hardSatLambda) * Real.logb 2 (4 * Real.exp 1) := by rfl

private lemma inv_exp_one_le_div_add_one_pow {D : ℕ} (hD : 0 < D) :
    (Real.exp 1)⁻¹ ≤ ((D : ℝ) / ((D : ℝ) + 1)) ^ D := by
  rw [← inv_inv (((D : ℝ) / ((D : ℝ) + 1)) ^ D), ← inv_pow, inv_div]
  have hstep : ((D : ℝ) + 1) / (D : ℝ) ≤ Real.exp (1 / (D : ℝ)) := le_of_eq_of_le
    (by field_simp [(Nat.cast_pos.mpr hD).ne']; ring) (Real.add_one_le_exp (1 / (D : ℝ)))
  refine inv_anti₀ (by positivity) ((pow_le_pow_left₀ (by positivity) hstep D).trans_eq ?_)
  rw [← Real.exp_nat_mul, mul_one_div_cancel (Nat.cast_pos.mpr hD).ne']

/-- Repaired Marked-Flippable Lower Bound (`\label{lemma:flippable}`, using `exp(-|β|)`). -/
theorem exists_markedFlippable_prob_ge_half {V : Type*} [Fintype V] {Φ : CNFFormula V}
    {M : V → Bool} {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hΦ : Φ.IsBoundedClauseSAT (hardSatLambda * (k : ℝ)) k d) (i : V)
    (hmark : ∀ c ∈ Φ.clauses, c.Appears i →
      hardSatLambda * (k : ℝ) ≤ (∑ v ∈ c.vars, (M v).toNat : ℝ)) {β : ℝ}
    (hk_bound : (k : ℝ) ≥ (2 * Real.logb 2 ((d : ℝ) * k) + hardSatLambda * hardSatFlippableConst) /
      (hardSatLambda * Real.logb 2 (1 + Real.exp (-|β|)))) :
    ∃ hΩ : ∃ σ, Φ.Satisfies σ,
      (1 / 2 : ℝ) ≤ (hardSatMeasure Φ hΩ β).real {σ : V → Bool | Φ.IsMarkedFlippable M σ i} := by
  classical
  have hΦ' := (CNFFormula.isBoundedClauseSAT_iff).mp hΦ
  have hexp_bound : 4 * Real.exp 1 * ((d : ℝ) * k) ^ 2 ≤
      (1 + Real.exp (-|β|)) ^ (hardSatLambda * k) := by
    have hmul := (div_le_iff₀
      (mul_pos hardSatLambda_pos (logb_two_one_add_exp_neg_abs_pos β))).mp hk_bound
    rw [show hardSatLambda * hardSatFlippableConst = 2 * Real.logb 2 (4 * Real.exp 1) from by
      rw [hardSatFlippableConst_def]; field_simp [hardSatLambda_pos.ne']] at hmul
    have hsum_log : Real.logb 2 (4 * Real.exp 1 * ((d : ℝ) * k) ^ 2) ≤
        hardSatLambda * (k : ℝ) * Real.logb 2 (1 + Real.exp (-|β|)) := by
      have hpos_4e : 0 ≤ Real.logb 2 (4 * Real.exp 1) :=
        Real.logb_nonneg (by norm_num) (by linarith [Real.one_le_exp zero_le_one])
      rw [Real.logb_mul (by positivity) (by positivity),
        show Real.logb 2 (((d : ℝ) * k) ^ 2) = 2 * Real.logb 2 ((d : ℝ) * k) from by
          simpa using Real.logb_pow 2 ((d : ℝ) * k) 2]
      nlinarith [hmul, hpos_4e]
    have hbase := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hsum_log
    rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
      mul_comm (hardSatLambda * (k : ℝ)), Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith [Real.exp_pos (-|β|)])] at hbase
  let D : ℕ := d * d * k; have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos hd hd) hk
  have hD1_pos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hinv_exp :
      ((D : ℝ) + 1) * Real.exp 1 ≤ (1 + Real.exp (-|β|)) ^ (hardSatLambda * (k : ℝ)) := by
    have hdk_sq : (D : ℝ) ≤ (d : ℝ) ^ 2 * (k : ℝ) ^ 2 := by
      dsimp only [D]; push_cast
      nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (k : ℝ) ≤ (k : ℝ) ^ 2) (by positivity)]
    have h1dk2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 * (k : ℝ) ^ 2 := by
      rw [← mul_pow]; exact_mod_cast Nat.pow_pos (Nat.mul_pos hd hk)
    exact (mul_le_mul_of_nonneg_right (by rw [mul_pow]; nlinarith :
      (D : ℝ) + 1 ≤ 4 * ((d : ℝ) * k) ^ 2) (Real.exp_pos 1).le).trans
      ((by ring : 4 * ((d : ℝ) * k) ^ 2 * Real.exp 1 = 4 * Real.exp 1 * ((d : ℝ) * k) ^ 2) ▸
        hexp_bound)
  have hD_inv_ge : (Real.exp 1)⁻¹ ≤ ((D : ℝ) / ((D : ℝ) + 1)) ^ D :=
    inv_exp_one_le_div_add_one_pow hD_pos
  let x : CNFClause V → ℝ := fun _ ↦ 1 / ((D : ℝ) + 1)
  have hx : ∀ c ∈ Φ.clauses, 0 ≤ x c ∧ x c < 1 := fun _ _ ↦
    ⟨by positivity, (div_lt_one hD1_pos).mpr (by linarith [show (0 : ℝ) < D by positivity])⟩
  have hprod_D : ∀ {T : Finset (CNFClause V)}, T.card ≤ D →
      ((D : ℝ) / ((D : ℝ) + 1)) ^ D ≤ ∏ b ∈ T, (1 - x b) := fun {T} hT ↦ by
    simp_rw [show ∀ b, 1 - x b = (D : ℝ) / ((D : ℝ) + 1) from fun _ ↦ by
      dsimp only [x]; field_simp [hD1_pos.ne']; ring, Finset.prod_const]
    exact pow_le_pow_of_le_one (by positivity) ((div_le_one hD1_pos).mpr (by linarith)) hT
  have hLLL : ∀ c ∈ Φ.clauses, (hardSatProdMeasure V β).real {σ : V → Bool | ¬ c.SatisfiedBy σ} ≤
      x c * ∏ b ∈ decFilter (fun b ↦ b ≠ c ∧ ¬ Disjoint c.vars b.vars) Φ.clauses,
        (1 - x b) := fun c hc ↦ by
    have hunsat : (hardSatProdMeasure V β).real {σ : V → Bool | ¬ c.SatisfiedBy σ} ≤
        (1 + Real.exp (-|β|))⁻¹ ^ (c.lits.card : ℝ) := by
      simpa [Real.rpow_natCast] using hardSatProdMeasure_clause_unsat_le β c
    have h2 := hinv_exp.trans (Real.rpow_le_rpow_of_exponent_le
      (by linarith [Real.exp_pos (-|β|)]) (hΦ'.1 c hc).1)
    rw [Real.inv_rpow (by positivity) (c.lits.card : ℝ)] at *
    refine hunsat.trans ((inv_anti₀ (by positivity) h2).trans ?_)
    rw [mul_inv, ← one_div]; change _ ≤ x c * _
    have hnb_c : (decFilter (fun b ↦ b ≠ c ∧ ¬ Disjoint c.vars b.vars) Φ.clauses).card ≤ D := by
      let Tnb := decFilter (fun b ↦ b ≠ c ∧ ¬ Disjoint c.vars b.vars) Φ.clauses
      have hcard := biUnion_appear_card_le Φ hΦ'.2 c.vars Tnb fun b hb ↦ by
        rw [mem_decFilter, Finset.not_disjoint_iff] at hb
        rcases hb.2.2 with ⟨v, hvc, hvb⟩; exact ⟨hb.1, v, hvc, (CNFClause.mem_vars).mp hvb⟩
      rw [CNFClause.card_vars] at hcard
      exact hcard.trans ((Nat.mul_le_mul_right d (hΦ'.1 c hc).2).trans
        ((Nat.mul_le_mul_left k (Nat.le_mul_of_pos_left d hd)).trans_eq (by dsimp only [D]; ring)))
    exact mul_le_mul_of_nonneg_left (hD_inv_ge.trans (hprod_D hnb_c)) (by positivity)
  let S : Finset V := (decFilter (fun c ↦ c.Appears i) Φ.clauses).biUnion CNFClause.vars
  let E : Set (V → Bool) := {σ | ¬ Φ.IsMarkedFlippable M σ i}
  rcases hardSat_asymmetric_lll_cond_le Φ β x hx hLLL E S (by
    have hmf : ∀ (σ τ : V → Bool), (∀ v ∈ S, σ v = τ v) →
        Φ.IsMarkedFlippable M σ i → Φ.IsMarkedFlippable M τ i := fun σ τ hEq hσ ↦ by
      rw [CNFFormula.isMarkedFlippable_iff] at hσ ⊢
      intro c hc hci; rcases hσ c hc hci with ⟨p, hp, hne, hM, hsat⟩
      exact ⟨p, hp, hne, hM, (hEq p.1 (Finset.mem_biUnion.mpr ⟨c, mem_decFilter.mpr ⟨hc, hci⟩,
        (CNFClause.mem_vars).mpr ((CNFClause.appears_iff).mpr ⟨p.2, hp⟩)⟩)).symm.trans hsat⟩
    intro σ τ hEq; simp only [E, Set.mem_ofPred_eq, not_iff_not]
    exact ⟨hmf σ τ hEq, hmf τ σ fun v hv ↦ (hEq v hv).symm⟩) with ⟨hΩ, hE_cond⟩
  have hΓS_card : (decFilter (fun b ↦ ¬ Disjoint S b.vars) Φ.clauses).card ≤ D :=
    (biUnion_appear_card_le Φ hΦ'.2 S _ fun b hb ↦ by
      rw [mem_decFilter, Finset.not_disjoint_iff] at hb
      rcases hb.2 with ⟨v, hvS, hvb⟩; exact ⟨hb.1, v, hvS, (CNFClause.mem_vars).mp hvb⟩).trans
      ((Nat.mul_le_mul_right d (appear_biUnion_vars_card_le Φ hΦ i)).trans_eq (by simp [D]; ring))
  have hE_prod : (hardSatProdMeasure V β).real E ≤
      (d : ℝ) * (1 + Real.exp (-|β|))⁻¹ ^ (hardSatLambda * (k : ℝ) - 1) := by
    let clausesI := decFilter (fun c ↦ c.Appears i) Φ.clauses
    let badC : CNFClause V → Set (V → Bool) := fun c ↦
      {σ | ∀ p ∈ c.lits, p.1 ≠ i → M p.1 = true → σ p.1 ≠ p.2}
    refine (measureReal_mono (fun σ hσ ↦ by
      simp only [E, Set.mem_ofPred_eq, CNFFormula.isMarkedFlippable_iff, not_forall, not_exists,
        not_and] at hσ; rcases hσ with ⟨c, hc, hci, hnone⟩
      exact Set.mem_iUnion₂.mpr ⟨c, mem_decFilter.mpr ⟨hc, hci⟩, hnone⟩) (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le (μ := hardSatProdMeasure V β) clausesI badC).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 + Real.exp (-|β|))⁻¹ ^
        (hardSatLambda * (k : ℝ) - 1)) fun c hc ↦ ?_).trans ?_
    · rw [mem_decFilter] at hc
      let mc : CNFClause V := ⟨decFilter (fun p : V × Bool ↦ p.1 ≠ i ∧ M p.1 = true) c.lits,
        fun _ _ _ h1 h2 ↦ c.nodupVars (mem_decFilter.mp h1).1 (mem_decFilter.mp h2).1⟩
      have hcard_mc : hardSatLambda * (k : ℝ) - 1 ≤ (mc.lits.card : ℝ) := by
        have hvars_sub : decFilter (fun v ↦ M v = true) c.vars ⊆ insert i mc.vars := fun v hv ↦ by
          rw [mem_decFilter, CNFClause.mem_vars, CNFClause.appears_iff] at hv
          rcases hv with ⟨⟨b, hb⟩, hvM⟩; by_cases hvi : v = i
          · exact hvi ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem ((CNFClause.mem_vars).mpr ((CNFClause.appears_iff).mpr
              ⟨b, mem_decFilter.mpr ⟨hb, hvi, hvM⟩⟩))
        have hcast : ((decFilter (fun v ↦ M v = true) c.vars).card : ℝ) ≤
            1 + (mc.lits.card : ℝ) := by
          rw [← CNFClause.card_vars]
          exact_mod_cast (Finset.card_le_card hvars_sub).trans
            ((Finset.card_insert_le _ _).trans (by omega))
        rw [← card_filter_eq_sum_toNat c.vars M] at hcast; linarith [hmark c hc.1 hc.2]
      have hsub_badC : badC c ⊆ {σ : V → Bool | ¬ mc.SatisfiedBy σ} := fun σ hσ hsat ↦ by
        rcases (CNFClause.satisfiedBy_iff).mp hsat with ⟨p, hp, hpeq⟩
        have hpf := mem_decFilter.mp hp; exact hσ p hpf.1 hpf.2.1 hpf.2.2 hpeq
      refine (measureReal_mono hsub_badC (measure_ne_top _ _)).trans
        ((hardSatProdMeasure_clause_unsat_le β mc).trans ?_)
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-|β|)])) hcard_mc
    · rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by
        simpa [clausesI, decFilter, CNFFormula.varDegree_def] using hΦ'.2 i)) (by positivity)
  have hE_le_half : (hardSatMeasure Φ hΩ β).real E ≤ 1 / 2 := by
    let Tγ := decFilter (fun b ↦ ¬ Disjoint S b.vars) Φ.clauses
    have hinv_prod : (∏ b ∈ Tγ, (1 - x b))⁻¹ ≤ Real.exp 1 := (inv_anti₀ (by positivity)
      (hprod_D hΓS_card)).trans ((inv_anti₀ (by positivity) hD_inv_ge).trans_eq (inv_inv _))
    have hpow_le : (1 + Real.exp (-|β|))⁻¹ ^ (hardSatLambda * (k : ℝ) - 1) ≤
        2 * (1 + Real.exp (-|β|)) ^ (-(hardSatLambda * (k : ℝ))) := by
      rw [show (1 + Real.exp (-|β|))⁻¹ ^ (hardSatLambda * (k : ℝ) - 1) =
          (1 + Real.exp (-|β|)) ^ (-(hardSatLambda * (k : ℝ)) + 1) from by
        rw [← Real.rpow_neg_one, ← Real.rpow_mul (by positivity)]; congr 1; ring,
        Real.rpow_add (by positivity), Real.rpow_one, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg β))])
        (Real.rpow_nonneg (by positivity) _)
    have hdiv : (2 * (d : ℝ) * Real.exp 1) /
        (1 + Real.exp (-|β|)) ^ (hardSatLambda * (k : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
      have hd_le : (d : ℝ) ≤ ((d : ℝ) * k) ^ 2 := by
        rw [mul_pow]; nlinarith [show (1 : ℝ) ≤ (k : ℝ) ^ 2 by nlinarith,
          show (d : ℝ) ≤ (d : ℝ) ^ 2 by nlinarith]
      exact ((mul_le_mul_of_nonneg_left hd_le (by positivity)).trans hexp_bound).trans_eq' (by ring)
    have hinv_nn : 0 ≤ (∏ b ∈ Tγ, (1 - x b))⁻¹ := inv_nonneg.mpr
      (Finset.prod_nonneg fun b hb ↦ sub_nonneg.mpr (hx b (mem_decFilter.mp hb).1).2.le)
    calc (hardSatMeasure Φ hΩ β).real E
        ≤ (hardSatProdMeasure V β).real E * (∏ b ∈ Tγ, (1 - x b))⁻¹ := hE_cond
      _ ≤ ((d : ℝ) * (1 + Real.exp (-|β|))⁻¹ ^ (hardSatLambda * (k : ℝ) - 1)) * Real.exp 1 :=
          mul_le_mul hE_prod hinv_prod hinv_nn (by positivity)
      _ ≤ (d : ℝ) * (2 * (1 + Real.exp (-|β|)) ^ (-(hardSatLambda * (k : ℝ)))) * Real.exp 1 := by
          gcongr
      _ = (2 * (d : ℝ) * Real.exp 1) / (1 + Real.exp (-|β|)) ^ (hardSatLambda * (k : ℝ)) := by
          rw [Real.rpow_neg (by positivity)]; ring
      _ ≤ 1 / 2 := hdiv
  refine ⟨hΩ, ?_⟩
  rw [show {σ : V → Bool | Φ.IsMarkedFlippable M σ i} = Eᶜ from by ext σ; simp [E],
    probReal_compl_eq_one_sub MeasurableSet.of_discrete]; linarith

/-- Repaired Flippable-Variable Lower Bound (`\label{lemma:flippableone}`, using `exp(-|β|)`). -/
theorem exists_flippable_prob_ge_half {V : Type*} [Fintype V] {Φ : CNFFormula V} {k d : ℕ}
    (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hΦ : Φ.IsBoundedClauseSAT (hardSatLambda * (k : ℝ)) k d) (i : V) {β : ℝ}
    (hk_bound : (k : ℝ) ≥ (2 * Real.logb 2 ((d : ℝ) * k) + hardSatLambda * hardSatFlippableConst) /
      (hardSatLambda * Real.logb 2 (1 + Real.exp (-|β|)))) :
    ∃ hΩ : ∃ σ, Φ.Satisfies σ,
      (1 / 2 : ℝ) ≤ (hardSatMeasure Φ hΩ β).real {σ : V → Bool | Φ.IsFlippable σ i} := by
  have hΦ' := (CNFFormula.isBoundedClauseSAT_iff).mp hΦ
  rcases exists_markedFlippable_prob_ge_half (M := fun _ ↦ true) hk hd hΦ i (fun c hc _ ↦ by
    have hle : hardSatLambda * (k : ℝ) ≤ (c.vars.card : ℝ) := by
      simpa [CNFClause.card_vars] using (hΦ'.1 c hc).1
    exact hle.trans_eq (by simp)) hk_bound with ⟨hΩ, hprob⟩
  exact ⟨hΩ,
    hprob.trans (hardSatMeasure_real_mono_of_satisfies hΩ β fun σ hσ hm ↦ hm.isFlippable hσ)⟩

end FlippableAndCounterexample

/-! ### 4. Sequential Dominance (`lem:dominance`) & Coupling (`l:coupling`) -/
section Coupling

/-- Sequential stochastic dominance for finite sums (`\label{lem:dominance}`). -/
theorem sequential_sum_tail_dominance {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {n : ℕ} {X : Fin n → Ω → ℝ} {Y : Fin n → Ω' → ℝ}
    (hX : ∀ i, Measurable (X i)) (hX_range : ∀ i, (Set.range (X i)).Countable)
    (hY : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y Q)
    (hdom : ∀ (k : Fin n) (x : Fin k.1 → ℝ),
      0 < P.real {ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j} →
      ∀ t : ℝ, Q.real {ω' | t ≤ Y k ω'} ≤
        (P[|{ω | ∀ j : Fin k.1, X ⟨j.1, j.2.trans k.2⟩ ω = x j}]).real {ω | t ≤ X k ω})
    (t : ℝ) : Q.real {ω' | t ≤ ∑ i : Fin n, Y i ω'} ≤ P.real {ω | t ≤ ∑ i : Fin n, X i ω} :=
  ProbabilityTheory.measureReal_sum_ge_of_prefix_cond_ge hX hX_range hY hY_indep hdom t

/-- Explicit universal constant for the repaired coupling lower bound `\label{l:coupling}`. -/
noncomputable def hardSatCouplingConst : ℝ := hardSatFlippableConst
theorem hardSatCouplingConst_def : hardSatCouplingConst = hardSatFlippableConst := by rfl

private noncomputable def clauseNbrs {V : Type*} [DecidableEq V] (Φ : CNFFormula V) (i : V) :
    Finset V :=
  (decFilter (fun c : CNFClause V ↦ c.Appears i) Φ.clauses).biUnion CNFClause.vars

private lemma exists_twoHop_indep_finset {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : CNFFormula V} {m : ℝ} {k d : ℕ} (hΦ : Φ.IsBoundedClauseSAT m k d) :
    ∃ R : Finset V, (∀ i ∈ R, ∀ j ∈ R, i ≠ j →
        Disjoint (insert i (clauseNbrs Φ i)) (insert j (clauseNbrs Φ j))) ∧
      Fintype.card V ≤ R.card * (1 + d * k) ^ 2 := by
  let ball1 : V → Finset V := fun i ↦ insert i (clauseNbrs Φ i)
  have hball1 : ∀ i : V, (ball1 i).card ≤ 1 + d * k := fun i ↦ (Finset.card_insert_le _ _).trans
    ((Nat.add_le_add_right (appear_biUnion_vars_card_le Φ hΦ i) 1).trans_eq (add_comm _ _))
  have hstep : ∀ (n : ℕ) (S : Finset V), S.card ≤ n → ∃ R : Finset V, R ⊆ S ∧
      (∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (ball1 i) (ball1 j)) ∧
      S.card ≤ R.card * (1 + d * k) ^ 2 := by
    intro n; induction n with
    | zero => intro S hS; rw [Nat.le_zero, Finset.card_eq_zero] at hS; subst hS
              exact ⟨∅, subset_rfl, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
    | succ n ih =>
      intro S hS; by_cases hSne : S.Nonempty
      · rcases hSne with ⟨i, hiS⟩; let B2 : Finset V := ball1 i ∪ (ball1 i).biUnion (clauseNbrs Φ)
        have hB2_card : B2.card ≤ (1 + d * k) ^ 2 := (Finset.card_le_card fun u hu ↦ by
            simp only [B2, Finset.mem_union, Finset.mem_biUnion] at hu ⊢
            rcases hu with hu | ⟨w, hw, huw⟩
            · exact ⟨u, hu, Finset.mem_insert_self _ _⟩
            · exact ⟨w, hw, Finset.mem_insert_of_mem huw⟩).trans
          (Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun w _ ↦ hball1 w).trans (by
            rw [Finset.sum_const, smul_eq_mul, sq]; exact Nat.mul_le_mul_right _ (hball1 i))))
        have hiB2 : i ∈ B2 := Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        let S' : Finset V := S \ B2; have hS'_lt : S'.card ≤ n := by
          have hss : S' ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun h ↦
            (Finset.mem_sdiff.mp (show i ∈ S \ B2 by change i ∈ S'; rw [h]; exact hiS)).2 hiB2⟩
          have := Finset.card_lt_card hss; omega
        rcases ih S' hS'_lt with ⟨R', hR'S', hR'disj, hR'card⟩
        refine ⟨insert i R', Finset.insert_subset hiS (hR'S'.trans Finset.sdiff_subset), ?_, ?_⟩
        · have hnot : ∀ j ∈ R', Disjoint (ball1 i) (ball1 j) := fun j hj ↦ by
            rw [Finset.disjoint_left]; intro w hwi hwj; apply (Finset.mem_sdiff.mp (hR'S' hj)).2
            rcases Finset.mem_insert.mp hwj with rfl | hwc
            · exact Finset.mem_union_left _ hwi
            · simp only [clauseNbrs, Finset.mem_biUnion, mem_decFilter, CNFClause.mem_vars] at hwc
              rcases hwc with ⟨c, ⟨hc, hcj⟩, hcw⟩
              exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hwi, by
                simp only [clauseNbrs, Finset.mem_biUnion, mem_decFilter, CNFClause.mem_vars]
                exact ⟨c, ⟨hc, hcw⟩, hcj⟩⟩)
          intro a ha b hb hab; rcases Finset.mem_insert.mp ha with rfl | ha' <;>
            rcases Finset.mem_insert.mp hb with rfl | hb'
          exacts [absurd rfl hab, hnot b hb', (hnot a ha').symm, hR'disj a ha' b hb' hab]
        · have hiR' : i ∉ R' := fun h ↦ (Finset.mem_sdiff.mp (hR'S' h)).2 hiB2
          have hcard := (Finset.card_le_card (show S ⊆ S' ∪ B2 from fun x hx ↦ by
            by_cases hxB : x ∈ B2 <;> [exact Finset.mem_union_right _ hxB;
              exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxB⟩)])).trans
            (Finset.card_union_le _ _)
          rw [Finset.card_insert_of_notMem hiR', add_mul, one_mul]; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne; subst hSne
        exact ⟨∅, subset_rfl, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
  rcases hstep (Fintype.card V) Finset.univ le_rfl with ⟨R, _, hR_disj, hR_card⟩
  exact ⟨R, hR_disj, by simpa using hR_card⟩

private noncomputable def restrictClause {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V) (c : CNFClause V) : CNFClause {v : V // v ∉ U} where
  lits := decFilter (fun p : {v : V // v ∉ U} × Bool ↦ (p.1.1, p.2) ∈ c.lits) Finset.univ
  nodupVars := fun _ _ _ h₁ h₂ ↦ c.nodupVars (mem_decFilter.mp h₁).2 (mem_decFilter.mp h₂).2

private lemma mem_restrictClause_lits {V : Type*} [Fintype V] [DecidableEq V]
    {U : Finset V} {c : CNFClause V} {p : {v : V // v ∉ U} × Bool} :
    p ∈ (restrictClause U c).lits ↔ (p.1.1, p.2) ∈ c.lits := by simp [restrictClause, mem_decFilter]

private noncomputable def restrictFormula {V : Type*} [Fintype V] [DecidableEq V]
    (Φ : CNFFormula V) (U : Finset V) (τ : U → Bool) : CNFFormula {v : V // v ∉ U} where
  clauses := let _ : DecidableEq (CNFClause {v : V // v ∉ U}) := Classical.decEq _
    (decFilter (fun c : CNFClause V ↦ ¬ ∃ p ∈ c.lits, ∃ h : p.1 ∈ U, τ ⟨p.1, h⟩ = p.2)
      Φ.clauses).image (restrictClause U)

private lemma mem_restrictFormula_clauses {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : CNFFormula V} {U : Finset V} {τ : U → Bool} {c' : CNFClause {v : V // v ∉ U}} :
    c' ∈ (restrictFormula Φ U τ).clauses ↔ ∃ c ∈ Φ.clauses,
      (¬ ∃ p ∈ c.lits, ∃ h : p.1 ∈ U, τ ⟨p.1, h⟩ = p.2) ∧ restrictClause U c = c' := by
  classical
  simp only [restrictFormula, Finset.mem_image, mem_decFilter]
  exact ⟨fun ⟨c, ⟨hc, hnot⟩, h⟩ ↦ ⟨c, hc, hnot, h⟩, fun ⟨c, hc, hnot, h⟩ ↦ ⟨c, ⟨hc, hnot⟩, h⟩⟩

private lemma restrictFormula_isBoundedClauseSAT {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : CNFFormula V} {M : V → Bool} {k d : ℕ} (hΦ : Φ.IsKSAT k d)
    (hmark : ∀ c ∈ Φ.clauses, hardSatLambda * (k : ℝ) ≤ (∑ v ∈ c.vars, ((!M v).toNat : ℝ)))
    {U : Finset V} (hU : ∀ v ∈ U, M v = true) (τ : U → Bool) :
    (restrictFormula Φ U τ).IsBoundedClauseSAT (hardSatLambda * (k : ℝ)) k d := by
  classical
  have hΦ' := (CNFFormula.isKSAT_iff).mp hΦ
  rw [CNFFormula.isBoundedClauseSAT_iff]; refine ⟨fun c' hc' ↦ ?_, fun v ↦ ?_⟩
  · rcases mem_restrictFormula_clauses.mp hc' with ⟨c, hc, _, rfl⟩
    refine ⟨?_, (Finset.card_le_card_of_injOn (fun p ↦ (p.1.1, p.2))
      (fun _ hp ↦ mem_restrictClause_lits.mp hp)
      fun _ _ _ _ h ↦ let ⟨h1, h2⟩ := Prod.mk.inj h; Prod.ext (Subtype.ext h1) h2).trans
        (hΦ'.1 c hc).le⟩
    have hsub : decFilter (fun v : V ↦ (!M v) = true) c.vars ⊆
        (restrictClause U c).vars.image Subtype.val := fun x hx ↦ by
      rw [mem_decFilter, CNFClause.mem_vars, CNFClause.appears_iff] at hx
      rcases hx with ⟨⟨b, hb⟩, hMx⟩
      exact Finset.mem_image.mpr ⟨⟨x, fun hxU ↦ by have := hU x hxU; simp [this] at hMx⟩,
        (CNFClause.mem_vars).mpr ((CNFClause.appears_iff).mpr ⟨b, mem_restrictClause_lits.mpr hb⟩),
        rfl⟩
    have hcard_le : ((decFilter (fun v ↦ (!M v) = true) c.vars).card : ℝ) ≤
        ((restrictClause U c).lits.card : ℝ) := by
      rw [← CNFClause.card_vars]
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [← card_filter_eq_sum_toNat c.vars (fun v ↦ !M v)] at hcard_le; linarith [hmark c hc]
  · rw [CNFFormula.varDegree_def]
    let pre := decFilter (fun c : CNFClause V ↦ c.Appears v.1) Φ.clauses
    have hsub : decFilter (fun c' : CNFClause {w : V // w ∉ U} ↦ c'.Appears v)
        (restrictFormula Φ U τ).clauses ⊆ pre.image (restrictClause U) := fun c' hc' ↦ by
      rw [mem_decFilter, mem_restrictFormula_clauses] at hc'
      rcases hc' with ⟨⟨c, hc, _, rfl⟩, hc'v⟩
      simp only [CNFClause.appears_iff, mem_restrictClause_lits] at hc'v
      exact Finset.mem_image.mpr ⟨c, mem_decFilter.mpr ⟨hc, (CNFClause.appears_iff).mpr hc'v⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
      (by simpa [pre, decFilter, CNFFormula.varDegree_def] using hΦ'.2 v.1))

private lemma restrictFormula_satisfies_iff {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : CNFFormula V} {U : Finset V} {τ : U → Bool} {σ : V → Bool} (hσU : ∀ v : U, σ v.1 = τ v) :
    (restrictFormula Φ U τ).Satisfies (fun v : {w : V // w ∉ U} ↦ σ v.1) ↔ Φ.Satisfies σ := by
  simp only [CNFFormula.satisfies_iff, mem_restrictFormula_clauses]; constructor
  · intro h c hc; by_cases hsatU : ∃ p ∈ c.lits, ∃ h : p.1 ∈ U, τ ⟨p.1, h⟩ = p.2
    · rcases hsatU with ⟨p, hp, hpU, hτ⟩
      exact (CNFClause.satisfiedBy_iff).mpr ⟨p, hp, (hσU ⟨p.1, hpU⟩).trans hτ⟩
    · rcases (CNFClause.satisfiedBy_iff).mp (h (restrictClause U c) ⟨c, hc, hsatU, rfl⟩) with
        ⟨q, hq, hqeq⟩
      exact (CNFClause.satisfiedBy_iff).mpr ⟨(q.1.1, q.2), mem_restrictClause_lits.mp hq, hqeq⟩
  · rintro h _ ⟨c, hc, hsatU, rfl⟩
    rcases (CNFClause.satisfiedBy_iff).mp (h c hc) with ⟨p, hp, hpeq⟩
    exact (CNFClause.satisfiedBy_iff).mpr ⟨(⟨p.1, fun hpU ↦ hsatU ⟨p, hp, hpU,
      (hσU ⟨p.1, hpU⟩).symm.trans hpeq⟩⟩, p.2), mem_restrictClause_lits.mpr hp, hpeq⟩

private lemma hardSatMeasure_cond_restrict_eq_map {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : CNFFormula V} (hΩ : ∃ σ, Φ.Satisfies σ) (β : ℝ) {U : Finset V} (τ : U → Bool)
    (hΩτ : ∃ σ' : {v : V // v ∉ U} → Bool, (restrictFormula Φ U τ).Satisfies σ') :
    let Eτ : Set (V → Bool) := {σ : V → Bool | ∀ v : U, σ v.1 = τ v}
    ((hardSatMeasure Φ hΩ β)[|Eτ]).map (fun σ (v : {w : V // w ∉ U}) ↦ σ v.1) =
      hardSatMeasure (restrictFormula Φ U τ) hΩτ β := by
  classical
  intro Eτ; let res : (V → Bool) → ({w : V // w ∉ U} → Bool) := fun σ v ↦ σ v.1
  let extU : ({w : V // w ∉ U} → Bool) → (V → Bool) := fun σ' v ↦
    if hv : v ∈ U then τ ⟨v, hv⟩ else σ' ⟨v, hv⟩
  have hextU_mem : ∀ σ', extU σ' ∈ Eτ := fun σ' v ↦ by simp [extU, v.2]
  have hextU_res : ∀ σ', res (extU σ') = σ' := fun σ' ↦ funext fun v ↦ by simp [res, extU, v.2]
  have hres_extU : ∀ {σ : V → Bool}, σ ∈ Eτ → extU (res σ) = σ := fun {σ} hσ ↦ funext fun v ↦ by
    by_cases hv : v ∈ U <;> simp [extU, res, hv, fun h ↦ hσ ⟨v, h⟩]
  have hfiber : ∀ σ', Eτ ∩ res ⁻¹' {σ'} = {extU σ'} := fun σ' ↦ by
    ext σ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ by rw [← hres_extU h1, h2], fun h ↦ h ▸ ⟨hextU_mem σ', hextU_res σ'⟩⟩
  have hcU : ∀ σ', trueCount (extU σ') = (∑ v : U, (τ v).toNat) + trueCount σ' := fun σ' ↦ by
    rw [trueCount_eq_sum_toNat, trueCount_eq_sum_toNat, ← Finset.sum_add_sum_compl U]; congr 1
    · rw [← Finset.sum_coe_sort U]; exact Finset.sum_congr rfl fun v _ ↦ by simp [extU, v.2]
    · have hc : (Finset.univ : Finset {w : V // w ∉ U}).map ⟨Subtype.val, Subtype.val_injective⟩ =
          Uᶜ := by ext v; simp
      rw [← hc, Finset.sum_map]; exact Finset.sum_congr rfl fun v _ ↦ by simp [extU, v.2]
  have hsat_iff : ∀ σ', (restrictFormula Φ U τ).Satisfies σ' ↔ Φ.Satisfies (extU σ') := fun σ' ↦ by
    have h := restrictFormula_satisfies_iff (Φ := Φ) (U := U) (τ := τ) (σ := extU σ')
      (fun v ↦ by simp [extU, v.2])
    rwa [show (fun v : {w : V // w ∉ U} ↦ extU σ' v.1) = σ' from hextU_res σ'] at h
  have hsing_ext : ∀ σ', Φ.Satisfies (extU σ') → (hardSatMeasure Φ hΩ β).real {extU σ'} =
      Real.exp (β * (∑ v : U, ((τ v).toNat : ℝ))) * Real.exp (β * (trueCount σ' : ℝ)) /
        hardSatZ Φ β := fun σ' hsat' ↦ by
    rw [hardSatMeasure_real_singleton_of_satisfies hΩ β hsat', hcU, Nat.cast_add, Nat.cast_sum,
      mul_add, Real.exp_add]
  have hEτ_eq : (hardSatMeasure Φ hΩ β).real Eτ = Real.exp (β * (∑ v : U, ((τ v).toNat : ℝ))) *
      hardSatZ (restrictFormula Φ U τ) β / hardSatZ Φ β := by
    let S := (restrictFormula Φ U τ).satFinset
    have hset : {σ : V → Bool | Φ.Satisfies σ} ∩ Eτ = ⋃ σ' ∈ S, ({extU σ'} : Set (V → Bool)) := by
      ext σ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
        Set.mem_singleton_iff, S, CNFFormula.mem_satFinset, hsat_iff]
      exact ⟨fun ⟨h2, h1⟩ ↦ ⟨res σ, by rw [← hres_extU h1] at h2; exact h2, (hres_extU h1).symm⟩,
        fun ⟨σ', hσ', h⟩ ↦ h ▸ ⟨hσ', hextU_mem σ'⟩⟩
    rw [hardSatMeasure_real_eq_inter_satisfies hΩ β Eτ, hset, measureReal_biUnion_finset
      (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr fun h ↦ hab (by rw [← hextU_res a, h,
        hextU_res b])) fun _ _ ↦ measurableSet_singleton _, Finset.sum_congr rfl fun σ' hσ' ↦
        hsing_ext σ' ((hsat_iff σ').mp (CNFFormula.mem_satFinset.mp hσ')),
      ← Finset.sum_div, ← Finset.mul_sum, ← hardSatZ_def]
  have hEτ_pos : (hardSatMeasure Φ hΩ β) Eτ ≠ 0 := by
    rcases hΩτ with ⟨σ', hσ'⟩; intro h0
    have hsing : hardSatMeasure Φ hΩ β {extU σ'} = 0 :=
      le_antisymm (h0 ▸ measure_mono (Set.singleton_subset_iff.mpr (hextU_mem σ'))) bot_le
    have hpos : 0 < hardSatPMF Φ hΩ β (extU σ') := by
      rw [hardSatPMF_apply_of_satisfies Φ hΩ β ((hsat_iff σ').mp hσ')]
      exact ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) (hardSatZ_pos hΩ β))
    rw [hardSatMeasure_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
      PMF.toOuterMeasure_apply_singleton] at hsing; exact hpos.ne' hsing
  have _ : IsProbabilityMeasure ((hardSatMeasure Φ hΩ β)[|Eτ]) := cond_isProbabilityMeasure hEτ_pos
  have _ : IsProbabilityMeasure (((hardSatMeasure Φ hΩ β)[|Eτ]).map res) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  refine Measure.ext_iff_singleton.mpr fun σ' ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top (((hardSatMeasure Φ hΩ β)[|Eτ]).map res) {σ'}),
    ← ENNReal.ofReal_toReal (measure_ne_top (hardSatMeasure (restrictFormula Φ U τ) hΩτ β) {σ'})]
  congr 1; simp_rw [← measureReal_def]
  rw [measureReal_def, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    ← measureReal_def, cond_real_apply, hfiber σ', hEτ_eq]
  by_cases hσ' : (restrictFormula Φ U τ).Satisfies σ'
  · rw [hsing_ext σ' ((hsat_iff σ').mp hσ'), hardSatMeasure_real_singleton_of_satisfies hΩτ β hσ']
    field_simp [(Real.exp_pos _).ne', (hardSatZ_pos hΩ β).ne', (hardSatZ_pos hΩτ β).ne']
  · rw [hardSatMeasure_real_singleton_of_not_satisfies hΩ β (fun h ↦ hσ' ((hsat_iff σ').mpr h)),
      hardSatMeasure_real_singleton_of_not_satisfies hΩτ β hσ', zero_div]

private lemma hardSat_coupling_prefix_step {V : Type*} [Fintype V] [DecidableEq V]
    {Φ : CNFFormula V} {M : V → Bool} {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (hΦ : Φ.IsKSAT k d)
    (hM : ∀ c ∈ Φ.clauses, hardSatLambda * (k : ℝ) ≤ (∑ v ∈ c.vars, (M v).toNat : ℝ) ∧
        hardSatLambda * (k : ℝ) ≤ (∑ v ∈ c.vars, ((!M v).toNat : ℝ)))
    {β : ℝ} (hΦ_flip : (k : ℝ) ≥ (2 * Real.logb 2 ((d : ℝ) * k) +
      hardSatLambda * hardSatFlippableConst) / (hardSatLambda * Real.logb 2 (1 + Real.exp (-|β|))))
    (hΩ : ∃ σ, Φ.Satisfies σ) {R : Finset V} (hR_disj : ∀ i ∈ R, ∀ j ∈ R, i ≠ j →
      Disjoint (insert i (clauseNbrs Φ i)) (insert j (clauseNbrs Φ j)))
    {r : ℕ} (vseq : Fin r → V) (hvseq_mem : ∀ t, vseq t ∈ R)
    (hvseq_inj : Function.Injective vseq) (X : Fin r → (V → Bool) → Bool)
    (hX_eq : ∀ s σ, X s σ = true ↔ Φ.IsMarkedFlippable M σ (vseq s))
    (t : Fin r) (b : Fin t.1 → Bool) (hFpos : 0 < (hardSatMeasure Φ hΩ β).real
      {σ | ∀ j : Fin t.1, X ⟨j.1, j.2.trans t.2⟩ σ = b j}) :
    (1 / 2 : ℝ) ≤ ((hardSatMeasure Φ hΩ β)[|{σ | ∀ j : Fin t.1,
      X ⟨j.1, j.2.trans t.2⟩ σ = b j}]).real {σ | X t σ = true} := by
  classical
  let P := hardSatMeasure Φ hΩ β; let F : Set (V → Bool) :=
    {σ | ∀ j : Fin t.1, X ⟨j.1, j.2.trans t.2⟩ σ = b j}
  let U : Finset V := (Finset.univ : Finset (Fin t.1)).biUnion fun j ↦ decFilter
    (fun v ↦ v ≠ vseq ⟨j.1, j.2.trans t.2⟩ ∧ M v = true) (clauseNbrs Φ (vseq ⟨j.1, j.2.trans t.2⟩))
  have hU_mark : ∀ v ∈ U, M v = true := fun v hv ↦ by
    rw [Finset.mem_biUnion] at hv; rcases hv with ⟨j, _, hj⟩; exact (mem_decFilter.mp hj).2.2
  have hvt_disj : ∀ c ∈ Φ.clauses, c.Appears (vseq t) → Disjoint c.vars U := fun c hc hcv ↦ by
    rw [Finset.disjoint_right]; intro u huU huc
    rw [Finset.mem_biUnion] at huU; rcases huU with ⟨j, _, hjU⟩; rw [mem_decFilter] at hjU
    let jt : Fin r := ⟨j.1, j.2.trans t.2⟩; have hne : vseq t ≠ vseq jt := fun h ↦ by
      have := congrArg Fin.val (hvseq_inj h); dsimp only [jt] at this; omega
    have hu1 : u ∈ insert (vseq t) (clauseNbrs Φ (vseq t)) := by
      by_cases hut : u = vseq t
      · exact hut ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨c, mem_decFilter.mpr ⟨hc, hcv⟩, huc⟩)
    exact (Finset.disjoint_left.mp (hR_disj (vseq t) (hvseq_mem t) (vseq jt) (hvseq_mem jt) hne)
      hu1) (Finset.mem_insert_of_mem hjU.1)
  have hvt_U : vseq t ∉ U := fun h ↦ by
    rw [Finset.mem_biUnion] at h; rcases h with ⟨j, _, hjU⟩; rw [mem_decFilter] at hjU
    let jt : Fin r := ⟨j.1, j.2.trans t.2⟩; have hne : vseq t ≠ vseq jt := fun h ↦ by
      have := congrArg Fin.val (hvseq_inj h); dsimp only [jt] at this; omega
    exact (Finset.disjoint_left.mp (hR_disj (vseq t) (hvseq_mem t) (vseq jt) (hvseq_mem jt) hne)
      (Finset.mem_insert_self _ _)) (Finset.mem_insert_of_mem hjU.1)
  have hF_dep : ∀ σ₁ σ₂ : V → Bool, (∀ v ∈ U, σ₁ v = σ₂ v) → (σ₁ ∈ F ↔ σ₂ ∈ F) := by
    have hdep1 : ∀ (j : Fin t.1) (σ₁ σ₂ : V → Bool), (∀ v ∈ U, σ₁ v = σ₂ v) →
        Φ.IsMarkedFlippable M σ₁ (vseq ⟨j.1, j.2.trans t.2⟩) →
        Φ.IsMarkedFlippable M σ₂ (vseq ⟨j.1, j.2.trans t.2⟩) := fun j σ₁ σ₂ hEq hm ↦ by
      rw [CNFFormula.isMarkedFlippable_iff] at hm ⊢
      intro c hc hcj; rcases hm c hc hcj with ⟨p, hp, hpne, hpM, hpsat⟩
      have hpU : p.1 ∈ U := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
        mem_decFilter.mpr ⟨Finset.mem_biUnion.mpr ⟨c, mem_decFilter.mpr ⟨hc, hcj⟩,
          (CNFClause.mem_vars).mpr ((CNFClause.appears_iff).mpr ⟨p.2, hp⟩)⟩, hpne, hpM⟩⟩
      exact ⟨p, hp, hpne, hpM, (hEq p.1 hpU).symm.trans hpsat⟩
    intro σ₁ σ₂ hEq; simp only [F, Set.mem_ofPred_eq]; refine forall_congr' fun j ↦ ?_
    have hiff : X ⟨j.1, j.2.trans t.2⟩ σ₁ = true ↔ X ⟨j.1, j.2.trans t.2⟩ σ₂ = true := by
      simp only [hX_eq]; exact ⟨hdep1 j σ₁ σ₂ hEq, hdep1 j σ₂ σ₁ fun v hv ↦ (hEq v hv).symm⟩
    cases h1 : X ⟨j.1, j.2.trans t.2⟩ σ₁ <;> cases h2 : X ⟨j.1, j.2.trans t.2⟩ σ₂ <;> simp_all
  let Eτ : (U → Bool) → Set (V → Bool) := fun τ ↦ {σ | ∀ u : U, σ u.1 = τ u}
  let B : Finset (U → Bool) := Finset.univ.filter fun τ : U → Bool ↦
    (fun v : V ↦ if hv : v ∈ U then τ ⟨v, hv⟩ else false) ∈ F ∧ 0 < P.real (Eτ τ)
  let Xt : Set (V → Bool) := {σ | X t σ = true}
  have hpart : ∀ A : Set (V → Bool), P.real (F ∩ A) = ∑ τ ∈ B, P.real (Eτ τ ∩ A) := fun A ↦ by
    let B0 : Finset (U → Bool) := Finset.univ.filter fun τ : U → Bool ↦
      (fun v ↦ if hv : v ∈ U then τ ⟨v, hv⟩ else false) ∈ F
    have hcov : (⋃ τ ∈ B0, Eτ τ ∩ A) = F ∩ A := by
      ext σ; simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_inter_iff, B0, Eτ]
      exact ⟨fun ⟨τ, hτF, hσ, hA⟩ ↦ ⟨(hF_dep _ σ fun v hv ↦ by simp [hv, hσ ⟨v, hv⟩]).mp hτF, hA⟩,
        fun ⟨hσF, hA⟩ ↦ ⟨fun u ↦ σ u.1, (hF_dep σ _ fun v hv ↦ by simp [hv]).mp hσF,
          fun _ ↦ rfl, hA⟩⟩
    have hdisj : (B0 : Set (U → Bool)).PairwiseDisjoint fun τ ↦ Eτ τ ∩ A := fun τ₁ _ τ₂ _ hne ↦
      Set.disjoint_left.mpr fun σ h1 h2 ↦ hne (funext fun u ↦ (h1.1 u).symm.trans (h2.1 u))
    rw [← hcov, measureReal_biUnion_finset hdisj fun _ _ ↦ MeasurableSet.of_discrete]
    refine (Finset.sum_subset (fun τ hτ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hτ).2.1⟩) fun τ hτ1 hτ2 ↦ ?_).symm
    have hP0 : P.real (Eτ τ) = 0 := by
      by_contra hne0; exact hτ2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hτ1).2, lt_of_le_of_ne measureReal_nonneg (Ne.symm hne0)⟩)
    exact le_antisymm ((measureReal_mono Set.inter_subset_left (measure_ne_top _ _)).trans hP0.le)
      measureReal_nonneg
  have hterm_ge : ∀ τ ∈ B, (1 / 2 : ℝ) * P.real (Eτ τ) ≤ P.real (Eτ τ ∩ Xt) := fun τ hτ ↦ by
    have hEpos : 0 < P.real (Eτ τ) := (Finset.mem_filter.mp hτ).2.2
    let Φτ := restrictFormula Φ U τ; let it : {w : V // w ∉ U} := ⟨vseq t, hvt_U⟩
    let Mτ : {w : V // w ∉ U} → Bool := fun v ↦ M v.1
    have hmarkτ : ∀ c' ∈ Φτ.clauses, c'.Appears it →
        hardSatLambda * (k : ℝ) ≤ (∑ v ∈ c'.vars, (Mτ v).toNat : ℝ) := fun c' hc' hc'i ↦ by
      rcases mem_restrictFormula_clauses.mp hc' with ⟨c, hc, _, rfl⟩
      have hdisjU := hvt_disj c hc
        (by simpa only [CNFClause.appears_iff, mem_restrictClause_lits] using hc'i)
      have heq_vars : (restrictClause U c).vars.image Subtype.val = c.vars := by
        ext v; simp only [Finset.mem_image, CNFClause.mem_vars, CNFClause.appears_iff,
          mem_restrictClause_lits, Subtype.exists]
        exact ⟨fun ⟨w, _, ⟨b, hb⟩, h⟩ ↦ h ▸ ⟨b, hb⟩,
          fun ⟨b, hb⟩ ↦ ⟨v, Finset.disjoint_left.mp hdisjU ((CNFClause.mem_vars).mpr
            ((CNFClause.appears_iff).mpr ⟨b, hb⟩)), ⟨b, hb⟩, rfl⟩⟩
      have h1 := (hM c hc).1
      rw [← heq_vars, Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h] at h1; exact h1
    rcases exists_markedFlippable_prob_ge_half hk hd (restrictFormula_isBoundedClauseSAT hΦ
      (fun c hc ↦ (hM c hc).2) hU_mark τ) it hmarkτ hΦ_flip with ⟨hΩτ, hprobτ⟩
    let res : (V → Bool) → ({w : V // w ∉ U} → Bool) := fun σ v ↦ σ v.1
    let Xt' : Set ({w : V // w ∉ U} → Bool) := {σ' | Φτ.IsMarkedFlippable Mτ σ' it}
    have hpre_sub : Eτ τ ∩ res ⁻¹' Xt' ⊆ Eτ τ ∩ Xt := fun σ ⟨hσE, hσXt'⟩ ↦ by
      refine ⟨hσE, ?_⟩; simp only [Xt, Set.mem_ofPred_eq, hX_eq, CNFFormula.isMarkedFlippable_iff]
      intro c hc hci; have hnotSatU : ¬ ∃ p ∈ c.lits, ∃ h : p.1 ∈ U, τ ⟨p.1, h⟩ = p.2 := by
        rintro ⟨p, hp, hpU, _⟩; exact (Finset.disjoint_left.mp (hvt_disj c hc hci)
          ((CNFClause.mem_vars).mpr ((CNFClause.appears_iff).mpr ⟨p.2, hp⟩))) hpU
      rcases ((CNFFormula.isMarkedFlippable_iff).mp hσXt') (restrictClause U c)
        (mem_restrictFormula_clauses.mpr ⟨c, hc, hnotSatU, rfl⟩) ((CNFClause.appears_iff).mpr (by
          simpa [mem_restrictClause_lits] using (CNFClause.appears_iff).mp hci)) with
        ⟨q, hq, hqne, hqM, hqsat⟩
      exact ⟨(q.1.1, q.2), mem_restrictClause_lits.mp hq, fun h ↦ hqne (Subtype.ext h), hqM, hqsat⟩
    have hcond_sub :
        (hardSatMeasure Φτ hΩτ β).real Xt' ≤ ((hardSatMeasure Φ hΩ β)[|Eτ τ]).real Xt := by
      rw [← hardSatMeasure_cond_restrict_eq_map hΩ β τ hΩτ, measureReal_def,
        Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
        cond_apply MeasurableSet.of_discrete, measureReal_def,
        cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul, ENNReal.toReal_mul]
      exact mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hpre_sub)) ENNReal.toReal_nonneg
    have hprob_le : (1 / 2 : ℝ) ≤ (P[|Eτ τ]).real Xt := hprobτ.trans hcond_sub
    rw [cond_real_apply] at hprob_le; exact (le_div_iff₀ hEpos).mp hprob_le
  have hsum : (1 / 2 : ℝ) * ∑ τ ∈ B, P.real (Eτ τ) ≤ ∑ τ ∈ B, P.real (Eτ τ ∩ Xt) :=
    (Finset.mul_sum B (fun τ ↦ P.real (Eτ τ)) (1 / 2)).symm ▸ Finset.sum_le_sum hterm_ge
  rw [← show P.real F = ∑ τ ∈ B, P.real (Eτ τ) from by simpa using hpart Set.univ,
    ← hpart Xt] at hsum; rw [cond_real_apply]; exact (le_div_iff₀ hFpos).mpr hsum

/-- Repaired Coupling Lower Bound (`\label{l:coupling}`, using `exp(-|β|)`). -/
theorem hardSat_coupling_lower_bound {V : Type*} [Fintype V] {Φ : CNFFormula V} {k d : ℕ}
    (hk : 1 ≤ k) (hd : 1 ≤ d) (hΦ : Φ.IsKSAT k d) {β : ℝ} (hk_bound : (k : ℝ) ≥
      (2 * Real.logb 2 ((d : ℝ) * k) + hardSatLambda * hardSatCouplingConst) /
        (hardSatLambda * Real.logb 2 (1 + Real.exp (-|β|)))) :
    ∃ (M : V → Bool) (hΩ : ∃ σ, Φ.Satisfies σ) (R : Finset V),
      (Fintype.card V : ℝ) / (2 * (k : ℝ) * (d : ℝ)) ^ 2 ≤ (R.card : ℝ) ∧
      1 - Real.exp (-(Fintype.card V : ℝ) / (144 * (k : ℝ) ^ 2 * (d : ℝ) ^ 2)) ≤
        (hardSatMeasure Φ hΩ β).real
          {σ : V → Bool | (R.card : ℝ) / 3 ≤ ∑ i ∈ R, markedFlippableInd Φ M σ i} := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  have hk_mark : (k : ℝ) ≥ (2 / hardSatLambda) * Real.logb 2 ((d : ℝ) * k) +
      hardSatMarkingConst := by
    have hlog_le1 : Real.logb 2 (1 + Real.exp (-|β|)) ≤ 1 := by
      rw [Real.logb, div_le_one (Real.log_pos (by norm_num))]
      exact Real.log_le_log (by positivity)
        (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg β))])
    have hmul := (div_le_iff₀
      (mul_pos hardSatLambda_pos (logb_two_one_add_exp_neg_abs_pos β))).mp hk_bound
    have hle1 := mul_le_mul_of_nonneg_left (by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hlog_le1 hardSatLambda_pos.le)
      (Nat.cast_nonneg k)
    have hk_le : (2 * Real.logb 2 ((d : ℝ) * k) + hardSatLambda * hardSatMarkingConst) /
        hardSatLambda ≤ k := by
      rw [show hardSatMarkingConst = hardSatCouplingConst from rfl]
      exact (div_le_iff₀ hardSatLambda_pos).mpr (by linarith)
    linarith [(by rw [add_div, mul_div_assoc]; field_simp [hardSatLambda_pos.ne'] :
      (2 * Real.logb 2 ((d : ℝ) * k) + hardSatLambda * hardSatMarkingConst) / hardSatLambda =
        (2 / hardSatLambda) * Real.logb 2 ((d : ℝ) * k) + hardSatMarkingConst)]
  rcases exists_hardSat_marking hk hd hΦ hk_mark with ⟨M, hM⟩
  have hΦ' := (CNFFormula.isKSAT_iff).mp hΦ; have hΦ_bd := isBoundedClauseSAT_of_isKSAT hΦ
  rcases exists_twoHop_indep_finset hΦ_bd with ⟨R, hR_disj, hR_card⟩
  have hR_real : (Fintype.card V : ℝ) / (2 * (k : ℝ) * (d : ℝ)) ^ 2 ≤ (R.card : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hR_card.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by nlinarith [Nat.mul_pos hd hk] : 1 + d * k ≤ 2 * k * d) 2)))
  have hΦ_flip : (k : ℝ) ≥ (2 * Real.logb 2 ((d : ℝ) * k) + hardSatLambda * hardSatFlippableConst) /
      (hardSatLambda * Real.logb 2 (1 + Real.exp (-|β|))) := by
    simpa [hardSatCouplingConst_def] using hk_bound
  by_cases hVempty : IsEmpty V
  · have hΩ : ∃ σ, Φ.Satisfies σ := ⟨fun v ↦ False.elim (hVempty.false v),
      (CNFFormula.satisfies_iff).mpr fun c hc ↦ by
        exfalso; rcases Finset.card_pos.mp ((hΦ'.1 c hc).symm ▸ hk) with ⟨p, _⟩
        exact hVempty.false p.1⟩
    exact ⟨M, hΩ, R, by simp [Fintype.card_eq_zero, Finset.eq_empty_of_isEmpty R],
      by simp [Fintype.card_eq_zero, Finset.eq_empty_of_isEmpty R]⟩
  · rw [not_isEmpty_iff] at hVempty
    rcases exists_markedFlippable_prob_ge_half hk hd hΦ_bd
        (Classical.arbitrary V) (fun c hc _ ↦ (hM c hc).1) hΦ_flip with ⟨hΩ, _⟩
    refine ⟨M, hΩ, R, hR_real, ?_⟩
    let r : ℕ := R.card; let seq := R.equivFin; let vseq : Fin r → V := fun t ↦ (seq.symm t).1
    let X : Fin r → (V → Bool) → Bool := fun t σ ↦
      @decide (Φ.IsMarkedFlippable M σ (vseq t)) (Classical.propDecidable _)
    let phalf : unitInterval := ⟨1 / 2, by norm_num⟩
    have hchern := ProbabilityTheory.measureReal_sum_bool_lt_le_exp_of_prefix_cond_ge
      (P := hardSatMeasure Φ hΩ β) (p := phalf) (δ := 1 / 3) (fun _ ↦ Measurable.of_discrete)
      (fun t b hFpos ↦ hardSat_coupling_prefix_step hk hd hΦ hM hΦ_flip hΩ hR_disj vseq
        (fun s ↦ (seq.symm s).2) (fun _ _ h ↦ seq.symm.injective (Subtype.ext h)) X
        (fun s σ ↦ by simp [X]) t b hFpos) (by norm_num)
    have hsum_eq : ∀ σ, (∑ t : Fin r, ((X t σ).toNat : ℝ)) =
        ∑ i ∈ R, markedFlippableInd Φ M σ i := fun σ ↦ by
      simp_rw [show ∀ t : Fin r, ((X t σ).toNat : ℝ) = markedFlippableInd Φ M σ (vseq t) from
        fun t ↦ by by_cases hm : Φ.IsMarkedFlippable M σ (vseq t) <;> simp [X, hm]]
      rw [← Finset.sum_attach R]; exact Finset.sum_bij (fun t _ ↦ seq.symm t)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ seq.symm.injective h)
        (fun x _ ↦ ⟨seq x, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
    have hcomp : {σ : V → Bool | (R.card : ℝ) / 3 ≤ ∑ i ∈ R, markedFlippableInd Φ M σ i} =
        {σ : V → Bool | (∑ t : Fin r, ((X t σ).toNat : ℝ)) <
          (1 - (1 / 3 : ℝ)) * ((phalf : ℝ) * (r : ℝ))}ᶜ := by
      ext σ; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, hsum_eq]
      rw [show (1 - (1 / 3 : ℝ)) * ((phalf : ℝ) * (r : ℝ)) = (R.card : ℝ) / 3 by
        dsimp only [phalf, r]; ring]
    have hexp_le : Real.exp (-((phalf : ℝ) * (r : ℝ)) * (1 / 3 : ℝ) ^ 2 / 2) ≤
        Real.exp (-(Fintype.card V : ℝ) / (144 * (k : ℝ) ^ 2 * (d : ℝ) ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [show -((phalf : ℝ) * (r : ℝ)) * (1 / 3 : ℝ) ^ 2 / 2 = -(r : ℝ) / 36 by
        dsimp only [phalf]; ring, neg_div, neg_div, neg_le_neg_iff]
      rw [show (2 * (k : ℝ) * (d : ℝ)) ^ 2 = 4 * (k : ℝ) ^ 2 * (d : ℝ) ^ 2 by ring] at hR_real
      exact (div_le_div_of_nonneg_right hR_real (by norm_num : (0 : ℝ) ≤ 36)).trans_eq' (by ring)
    rw [hcomp, probReal_compl_eq_one_sub MeasurableSet.of_discrete]; linarith

end Coupling

/-! ### 5. Main Theorem 1 (`t:hard_sat`) -/

section MainTheoremOne

private lemma mpl_mvt_sq_le {n : ℕ} {Φ : CNFFormula (Fin n)} {B βStar : ℝ} {σ : Fin n → Bool}
    (hB : 0 < B) (hβB : |βStar| ≤ B) {R : Finset (Fin n)} {M : Fin n → Bool}
    (hσ : Φ.Satisfies σ) (hE2 : (R.card : ℝ) / 3 ≤ ∑ i ∈ R, markedFlippableInd Φ M σ i) :
    let δB : ℝ := Real.exp (-B) / (Real.exp B + 1) ^ 2
    (hardSatMPLEstimator B Φ σ - βStar) ^ 2 * (δB * ((R.card : ℝ) / 3)) ≤
      |hardSatMPLEstimator B Φ σ - βStar| * |hardSatNPLDeriv1 Φ βStar σ| := by
  intro δB; let βHat := hardSatMPLEstimator B Φ σ
  have hβHat_mem : βHat ∈ Set.Icc (-B) B := hardSatMPLEstimator_mem_Icc hB.le Φ σ
  by_cases heq : βStar = βHat
  · simp [βHat, heq]
  · have hopt : 0 ≤ (βStar - βHat) * hardSatNPLDeriv1 Φ βHat σ := by
      have hf := hasDerivAt_hardSatNPL Φ βHat σ; rw [← hardSatNPLDeriv1_eq_sum_flippable] at hf
      let g : ℝ → ℝ := fun t ↦ hardSatNPL Φ (βHat + t * (βStar - βHat)) σ
      have hg_deriv : HasDerivAt g ((βStar - βHat) * hardSatNPLDeriv1 Φ βHat σ) 0 := by
        rw [mul_comm]
        have hlin : HasDerivAt (fun t : ℝ ↦ βHat + t * (βStar - βHat)) (βStar - βHat) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (βStar - βHat)).const_add βHat
        have hf' : HasDerivAt (fun b : ℝ ↦ hardSatNPL Φ b σ)
            (hardSatNPLDeriv1 Φ βHat σ) (βHat + (0 : ℝ) * (βStar - βHat)) := by simpa using hf
        exact hf'.comp (0 : ℝ) hlin
      refine ge_of_tendsto hg_deriv.tendsto_slope_zero_right ?_
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht1 ht0
      have hmem : βHat + t * (βStar - βHat) ∈ Set.Icc (-B) B := by
        have ht0' : (0 : ℝ) < t := ht0; have ht1' : t < 1 := ht1; have hβS := abs_le.mp hβB
        exact ⟨by nlinarith [hβHat_mem.1, hβS.1], by nlinarith [hβHat_mem.2, hβS.2]⟩
      rw [smul_eq_mul, show g (0 + t) - g 0 =
          hardSatNPL Φ (βHat + t * (βStar - βHat)) σ - hardSatNPL Φ βHat σ by simp [g]]
      exact mul_nonneg (inv_nonneg.mpr (ht0 : 0 < t).le)
        (sub_nonneg.mpr (hardSatNPL_hardSatMPLEstimator_le hB.le Φ σ hmem))
    have hmvt : ∃ ξ ∈ Set.Icc (-B) B, hardSatNPLDeriv1 Φ βHat σ - hardSatNPLDeriv1 Φ βStar σ =
        hardSatNPLDeriv2 Φ ξ σ * (βHat - βStar) := by
      rcases lt_or_gt_of_ne heq with hlt | hlt <;>
        rcases exists_hasDerivAt_eq_slope (fun b ↦ hardSatNPLDeriv1 Φ b σ)
          (fun b ↦ hardSatNPLDeriv2 Φ b σ) hlt (continuous_hardSatNPLDeriv1 Φ σ).continuousOn
          (fun x _ ↦ by simpa [hardSatNPLDeriv2_eq_sum_flippable] using
            hasDerivAt_hardSatNPLDeriv1 Φ x σ) with ⟨ξ, hξ, hsl⟩
      · exact ⟨ξ, ⟨by linarith [(abs_le.mp hβB).1, hξ.1], by linarith [hβHat_mem.2, hξ.2]⟩,
          by rw [hsl, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]⟩
      · refine ⟨ξ, ⟨by linarith [hβHat_mem.1, hξ.1], by linarith [(abs_le.mp hβB).2, hξ.2]⟩, ?_⟩
        have h1 : hardSatNPLDeriv1 Φ βStar σ - hardSatNPLDeriv1 Φ βHat σ =
            hardSatNPLDeriv2 Φ ξ σ * (βStar - βHat) := by
          rw [hsl, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
        linarith
    rcases hmvt with ⟨ξ, hξB, heq_mvt⟩
    have h2_ge : δB * ((R.card : ℝ) / 3) ≤ hardSatNPLDeriv2 Φ ξ σ := by
      rw [hardSatNPLDeriv2_eq_sum_flippable]
      refine mul_le_mul (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hξB.1)
        (by positivity) (pow_le_pow_left₀ (by positivity)
          (by linarith [Real.exp_le_exp.mpr hξB.2]) 2))
        (hE2.trans ((Finset.sum_le_sum fun i _ ↦ markedFlippableInd_le_flippableInd hσ i).trans
          (Finset.sum_le_univ_sum_of_nonneg fun i ↦ by
            by_cases hf : Φ.IsFlippable σ i <;>
              simp [flippableInd_of_isFlippable, flippableInd_of_not_isFlippable, hf])))
        (by positivity) (by positivity)
    have h1 : (βHat - βStar) * hardSatNPLDeriv1 Φ βHat σ ≤ 0 := by linarith
    have hid_eq : (βHat - βStar) ^ 2 * hardSatNPLDeriv2 Φ ξ σ =
        (βHat - βStar) * hardSatNPLDeriv1 Φ βHat σ +
          (βHat - βStar) * (-hardSatNPLDeriv1 Φ βStar σ) := by
      have hsub := congrArg (fun x ↦ (βHat - βStar) * x) heq_mvt; linarith
    exact ((mul_le_mul_of_nonneg_left h2_ge (sq_nonneg _)).trans (by linarith :
      (βHat - βStar) ^ 2 * hardSatNPLDeriv2 Φ ξ σ ≤
        (βHat - βStar) * (-hardSatNPLDeriv1 Φ βStar σ))).trans
      ((le_abs_self _).trans_eq (by rw [abs_mul, abs_neg]))

/-- Theorem 1 Part 1 (`\label{t:hard_sat}`): non-identifiability of `k`-SAT when
`(k : ℝ) ≤ Real.logb 2 d - Real.logb 2 (k + 1) + 1`. -/
theorem hard_sat_impossibility {n k d : ℕ} (hk : 3 ≤ k) (hd : 3 ≤ d) (hkn : k ≤ n)
    (hlog : (k : ℝ) ≤ Real.logb 2 (d : ℝ) - Real.logb 2 ((k : ℝ) + 1) + 1) :
    ∃ Φ : CNFFormula (Fin n), Φ.IsKSAT k d ∧ (∃! σ, Φ.Satisfies σ) ∧
      ∀ (hΩ : ∃ σ, Φ.Satisfies σ) (β₁ β₂ : ℝ), hardSatMeasure Φ hΩ β₁ = hardSatMeasure Φ hΩ β₂ ∧
        InformationTheory.klDiv (hardSatMeasure Φ hΩ β₁) (hardSatMeasure Φ hΩ β₂) = 0 :=
  hardSat_non_identifiable_of_logb (by omega) (by omega) hkn hlog

/-- Theorem 1 Part 2 (`\label{t:hard_sat}`): $O(1/\sqrt{n})$ MPL consistency. -/
theorem hard_sat_parameter_estimation :
    ∃ C₀ : ℝ, ∀ {d k : ℕ}, 3 ≤ d → 3 ≤ k → ∀ {B ε : ℝ}, 0 < B → 0 < ε →
      ∃ M_est : ℝ, 0 < M_est ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ {Φ : CNFFormula (Fin n)} {βStar : ℝ},
          (k : ℝ) ≥ ((2 / hardSatLambda) * Real.logb 2 ((d : ℝ) * k) + C₀) /
            Real.logb 2 (1 + Real.exp (-B)) →
          |βStar| ≤ B → Φ.IsKSAT k d →
          ∃ hΩ : ∃ σ, Φ.Satisfies σ, 1 - ε ≤ (hardSatMeasure Φ hΩ βStar).real
              {σ : Fin n → Bool | |hardSatMPLEstimator B Φ σ - βStar| ≤ M_est / Real.sqrt n} := by
  refine ⟨hardSatCouplingConst, fun {d k} hd hk {B ε} hB hε ↦ ?_⟩
  let δB : ℝ := Real.exp (-B) / (Real.exp B + 1) ^ 2; have hδB_pos : 0 < δB := by positivity
  let C_exp : ℝ := 144 * (k : ℝ) ^ 2 * (d : ℝ) ^ 2; have hC_exp_pos : 0 < C_exp := by positivity
  let N₀ : ℝ := max 1 (C_exp * Real.log (2 / ε)); let M1 : ℝ := 2 * B * Real.sqrt N₀
  let M2 : ℝ := (12 * (k : ℝ) ^ 2 * (d : ℝ) ^ 2 / δB) * Real.sqrt (2 * (k : ℝ) * (d : ℝ) / ε)
  let M_est : ℝ := max M1 M2; refine ⟨M_est, lt_of_lt_of_le (mul_pos (mul_pos two_pos hB)
    (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))) (le_max_left _ _),
    fun {n} hn {Φ βStar} hk_bound hβB hΦ ↦ ?_⟩
  have hlogB_pos : 0 < Real.logb 2 (1 + Real.exp (-B)) :=
    Real.logb_pos (by norm_num) (by linarith [Real.exp_pos (-B)])
  have hk_coup : (k : ℝ) ≥ (2 * Real.logb 2 ((d : ℝ) * k) + hardSatLambda * hardSatCouplingConst) /
      (hardSatLambda * Real.logb 2 (1 + Real.exp (-|βStar|))) := by
    have hlogB_le : Real.logb 2 (1 + Real.exp (-B)) ≤ Real.logb 2 (1 + Real.exp (-|βStar|)) :=
      div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
        (by linarith [Real.exp_le_exp.mpr (neg_le_neg hβB)])) (Real.log_pos (by norm_num)).le
    have hnum_nn : 0 ≤ 2 * Real.logb 2 ((d : ℝ) * k) + hardSatLambda * hardSatCouplingConst := by
      rw [show hardSatLambda * hardSatCouplingConst = 2 * Real.logb 2 (4 * Real.exp 1) from by
        rw [hardSatCouplingConst_def, hardSatFlippableConst_def]
        field_simp [hardSatLambda_pos.ne']]
      exact add_nonneg (mul_nonneg two_pos.le (Real.logb_nonneg (by norm_num)
        (by exact_mod_cast (by nlinarith : 1 ≤ d * k)))) (mul_nonneg two_pos.le
        (Real.logb_nonneg (by norm_num) (by linarith [Real.one_le_exp zero_le_one])))
    have h1 := div_le_div_of_nonneg_left hnum_nn (mul_pos hardSatLambda_pos hlogB_pos)
      (mul_le_mul_of_nonneg_left hlogB_le hardSatLambda_pos.le)
    have h2 : ((2 / hardSatLambda) * Real.logb 2 ((d : ℝ) * k) + hardSatCouplingConst) /
        Real.logb 2 (1 + Real.exp (-B)) =
        (2 * Real.logb 2 ((d : ℝ) * k) + hardSatLambda * hardSatCouplingConst) /
          (hardSatLambda * Real.logb 2 (1 + Real.exp (-B))) := by
      field_simp [hardSatLambda_pos.ne', hlogB_pos.ne']
    linarith
  rcases hardSat_coupling_lower_bound (by omega) (by omega) hΦ hk_coup with
    ⟨M, hΩ, R, hR_card, hR_prob⟩
  refine ⟨hΩ, ?_⟩; let P := hardSatMeasure Φ hΩ βStar
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hn_small : (n : ℝ) ≤ N₀
  · refine (by linarith : 1 - ε ≤ 1).trans ((by simp : (1 : ℝ) = P.real Set.univ).trans_le
      (measureReal_mono (fun σ _ ↦ ?_) (measure_ne_top _ _)))
    have hhat := hardSatMPLEstimator_mem_Icc hB.le Φ σ
    have hdiff : |hardSatMPLEstimator B Φ σ - βStar| ≤ 2 * B :=
      abs_le.mpr ⟨by linarith [hhat.1, abs_le.mp hβB], by linarith [hhat.2, abs_le.mp hβB]⟩
    have hle : 2 * B ≤ M1 / Real.sqrt n := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hn_pos)]; dsimp only [M1]
      nlinarith [Real.sqrt_le_sqrt hn_small]
    exact hdiff.trans
      (hle.trans (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
  · push Not at hn_small
    let E1 : Set (Fin n → Bool) := {σ | Real.sqrt (2 * (k : ℝ) * (d : ℝ) * (n : ℝ) / ε) <
      |hardSatNPLDeriv1 Φ βStar σ|}
    let E2 : Set (Fin n → Bool) := {σ | ∑ i ∈ R, markedFlippableInd Φ M σ i < (R.card : ℝ) / 3}
    have hE1_le : P.real E1 ≤ ε / 2 := by
      let T : ℝ := 2 * (k : ℝ) * (d : ℝ) * (n : ℝ) / ε; have hT_pos : 0 < T := by positivity
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all P fun σ ↦ sq_nonneg (hardSatNPLDeriv1 Φ βStar σ)) Integrable.of_finite T
      have h2m := integral_hardSatNPLDeriv1_sq_le (by omega) (by omega) hΦ hΩ βStar
      rw [Fintype.card_fin] at h2m; refine (measureReal_mono (fun σ hσ ↦ by
        have hlt := pow_lt_pow_left₀ (Set.mem_ofPred_eq.mp hσ) (Real.sqrt_nonneg _) two_ne_zero
        rw [Real.sq_sqrt hT_pos.le, sq_abs] at hlt; exact hlt.le) (measure_ne_top _ _)).trans
        (((le_div_iff₀' hT_pos).mpr (hmarkov.trans h2m)).trans_eq
          (by dsimp only [T]; field_simp [hε.ne']))
    have hE2_le : P.real E2 ≤ ε / 2 := by
      have h1 : P.real E2 ≤ Real.exp (-(n : ℝ) / C_exp) := by
        rw [show E2 = {σ | (R.card : ℝ) / 3 ≤ ∑ i ∈ R, markedFlippableInd Φ M σ i}ᶜ from by
          ext σ; simp [E2], probReal_compl_eq_one_sub MeasurableSet.of_discrete]
        have hRp' : 1 - Real.exp (-(n : ℝ) / C_exp) ≤ P.real
            {σ | (R.card : ℝ) / 3 ≤ ∑ i ∈ R, markedFlippableInd Φ M σ i} := by
          simpa [Fintype.card_fin, C_exp] using hR_prob
        linarith
      have hlog_le : Real.log (2 / ε) ≤ (n : ℝ) / C_exp :=
        (le_div_iff₀ hC_exp_pos).mpr (by linarith [(le_max_right _ _).trans hn_small.le])
      have hneg : -(n : ℝ) / C_exp ≤ Real.log (ε / 2) := by
        rw [show ε / 2 = (2 / ε)⁻¹ by field_simp, Real.log_inv, neg_div]; linarith
      exact h1.trans ((Real.exp_le_exp.mpr hneg).trans_eq (Real.exp_log (by positivity)))
    have hgood : ∀ σ : Fin n → Bool, Φ.Satisfies σ → σ ∉ E1 → σ ∉ E2 →
        |hardSatMPLEstimator B Φ σ - βStar| ≤ M_est / Real.sqrt n := fun σ hσ hE1 hE2 ↦ by
      simp only [E1, E2, Set.mem_ofPred_eq, not_lt] at hE1 hE2
      have hR_lb : (n : ℝ) / (12 * (k : ℝ) ^ 2 * (d : ℝ) ^ 2) ≤ (R.card : ℝ) / 3 := by
        rw [Fintype.card_fin, show (2 * (k : ℝ) * (d : ℝ)) ^ 2 =
          4 * (k : ℝ) ^ 2 * (d : ℝ) ^ 2 by ring] at hR_card
        exact (div_le_div_of_nonneg_right hR_card (by norm_num : (0 : ℝ) ≤ 3)).trans_eq' (by ring)
      by_cases heq0 : hardSatMPLEstimator B Φ σ - βStar = 0
      · rw [heq0, abs_zero]; positivity
      · have hstep1 : |hardSatMPLEstimator B Φ σ - βStar| *
            (δB * ((n : ℝ) / (12 * (k : ℝ) ^ 2 * (d : ℝ) ^ 2))) ≤
            |hardSatNPLDeriv1 Φ βStar σ| := by
          refine le_of_mul_le_mul_left ?_ (abs_pos.mpr heq0); rw [← mul_assoc, ← sq, sq_abs]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR_lb hδB_pos.le)
            (sq_nonneg _)).trans (mpl_mvt_sq_le hB hβB hσ hE2)
        refine ((le_div_iff₀ (by positivity :
          0 < δB * ((n : ℝ) / (12 * (k : ℝ) ^ 2 * (d : ℝ) ^ 2)))).mpr (hstep1.trans hE1)).trans ?_
        have hsq : Real.sqrt (2 * (k : ℝ) * (d : ℝ) * (n : ℝ) / ε) =
            Real.sqrt (2 * (k : ℝ) * (d : ℝ) / ε) * Real.sqrt n := by
          rw [show 2 * (k : ℝ) * (d : ℝ) * (n : ℝ) / ε = (2 * (k : ℝ) * (d : ℝ) / ε) * (n : ℝ) by
            ring, Real.sqrt_mul (by positivity)]
        have heq_M2 : Real.sqrt (2 * (k : ℝ) * (d : ℝ) / ε) * Real.sqrt n /
            (δB * ((n : ℝ) / (12 * (k : ℝ) ^ 2 * (d : ℝ) ^ 2))) = M2 / Real.sqrt n := by
          have hsqn : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
          dsimp only [M2]; field_simp [hδB_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']; rw [hsqn]
        rw [hsq, heq_M2]; exact div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
    have hbad_le : P.real
        {σ | M_est / Real.sqrt n < |hardSatMPLEstimator B Φ σ - βStar|} ≤ ε := by
      rw [hardSatMeasure_real_eq_inter_satisfies hΩ βStar]
      have hsub : {σ : Fin n → Bool | Φ.Satisfies σ} ∩
          {σ | M_est / Real.sqrt n < |hardSatMPLEstimator B Φ σ - βStar|} ⊆ E1 ∪ E2 := fun σ hσ ↦ by
        by_contra hnot; rw [Set.mem_union, not_or] at hnot
        exact absurd (hgood σ hσ.1 hnot.1 hnot.2) (not_le_of_gt hσ.2)
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le E1 E2).trans
        (by linarith))
    rw [show {σ : Fin n → Bool | |hardSatMPLEstimator B Φ σ - βStar| ≤ M_est / Real.sqrt n} =
        {σ | M_est / Real.sqrt n < |hardSatMPLEstimator B Φ σ - βStar|}ᶜ from by ext σ; simp,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete]; linarith

/-- Rational-constant corollary of Theorem 1 Part 2 replacing `2 / hardSatLambda` with `71/10`. -/
theorem hard_sat_parameter_estimation_rational :
    ∃ C₀ : ℝ, ∀ {d k : ℕ}, 3 ≤ d → 3 ≤ k → ∀ {B ε : ℝ}, 0 < B → 0 < ε →
      ∃ M_est : ℝ, 0 < M_est ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ {Φ : CNFFormula (Fin n)} {βStar : ℝ},
          (k : ℝ) ≥ ((71 / 10 : ℝ) * Real.logb 2 ((d : ℝ) * k) + C₀) /
            Real.logb 2 (1 + Real.exp (-B)) →
          |βStar| ≤ B → Φ.IsKSAT k d →
          ∃ hΩ : ∃ σ, Φ.Satisfies σ, 1 - ε ≤ (hardSatMeasure Φ hΩ βStar).real
              {σ : Fin n → Bool | |hardSatMPLEstimator B Φ σ - βStar| ≤ M_est / Real.sqrt n} := by
  rcases hard_sat_parameter_estimation with ⟨C₀, hmain⟩
  refine ⟨C₀, fun {d k} hd hk {B ε} hB hε ↦ ?_⟩
  rcases hmain hd hk hB hε with ⟨M_est, hM_pos, hEst⟩
  refine ⟨M_est, hM_pos, fun {n} hn {Φ βStar} hk_rat hβB hΦ ↦ hEst hn ?_ hβB hΦ⟩
  have hlogB_pos : 0 < Real.logb 2 (1 + Real.exp (-B)) :=
    Real.logb_pos (by norm_num) (by linarith [Real.exp_pos (-B)])
  have hlog_nn : 0 ≤ Real.logb 2 ((d : ℝ) * k) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by nlinarith : 1 ≤ d * k))
  exact (div_le_div_of_nonneg_right (by nlinarith [hlog_nn, two_div_hardSatLambda_lt] :
    (2 / hardSatLambda) * Real.logb 2 ((d : ℝ) * k) + C₀ ≤
      (71 / 10 : ℝ) * Real.logb 2 ((d : ℝ) * k) + C₀) hlogB_pos.le).trans hk_rat

end MainTheoremOne
end Papers.arxiv_2311_03332
