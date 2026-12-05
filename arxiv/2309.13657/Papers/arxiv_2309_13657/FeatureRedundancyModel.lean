module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "A Probabilistic
   Model for Data Redundancy in the Feature Domain", arXiv:2309.13657 (v1),
   https://arxiv.org/abs/2309.13657. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Papers.arxiv_2309_13657.Defs

import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Feature Domain Redundancy Model, Chernoff Deviation Bound, and Theorem 1 Upper Bound

This module formalizes the feature domain model properties, canonical binomial random graph
bridge, multiplicative Chernoff bound, and the upper bound of Theorem 1 from Section 2
(`\label{sec_feat}`, lines 231–270) of Ghurumuruhan Ganesan, *"A Probabilistic Model for Data
Redundancy in the Feature Domain"* (`arXiv:2309.13657v1`), under standard Lean axioms:

1. **Nice feature subset bridges (`main.tex`, lines 231–240, 268)**:
   - `IsNiceFeatureSet.isIndepSet_correlationGraph`,
     `maxNiceSetCard_le_indepNum_correlationGraph`, `isNiceFeatureSet_iff_forall_all`, and
     `correlationGraph_edgeSet_indicator`.
2. **Deviation estimate for sums of independent Bernoulli random variables (`\label{conc_est_f}`,
   equation (2.4), `main.tex`, lines 261–265)**:
   - `measureReal_sum_abs_sub_ge_le_two_exp` and
     `measureReal_bernoulli_sum_abs_sub_ge_le_two_exp`: two-sided multiplicative Chernoff bound
     $\mathbb{P}(|S_r - \theta_r| \ge \theta_r \gamma) \le 2 \exp(-(\gamma^2 / 4)\theta_r)$.
3. **Bernoulli edge probabilities, $G(m, p)$ equivalence, & Theorem 1 upper bound
   (`\label{red_free}`, equation (2.1) `\label{up_bound}`, `main.tex`, lines 241–244, 268–270)**:
   - `IsBernoulliEdgeFamily.hasLaw_correlationGraph` and `isBernoulliEdgeFamily_binomialRandom`:
     bidirectional equivalence between `IsBernoulliEdgeFamily m p` and Mathlib's canonical
     binomial random graph measure `SimpleGraph.binomialRandom (Fin m) p` (`G(Fin m, p)`).
   - `IsBernoulliEdgeFamily.measure_biInter_preimage_edges`,
     `IsBernoulliEdgeFamily.measure_allZero_edges`,
     `IsBernoulliEdgeFamily.measureReal_allZero_edges`,
     `IsBernoulliEdgeFamily.measureReal_allNeOne_edges`, and
     `IsBernoulliEdgeFamily.measureReal_isIndepSet_correlationGraph`.
   - `IsBernoulliEdgeFamily.measureReal_le_maxNiceSetCard_le_choose_mul`,
     `choose_mul_one_sub_pow_le_exp`, and
     `IsBernoulliEdgeFamily.measureReal_le_maxNiceSetCard_le_inv_rpow`.
   - `thm_red_free_upper_bound_repaired`, `thm_red_free_upper_bound_of_nat_in_Icc`,
     `counterexample_up_bound_without_add_one`, and
     `counterexample_up_bound_without_add_one_for_all_ge_two` (with loop-free consistent conflicts
     satisfying `maxConflictCard ≥ 1`).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Finset SimpleGraph
open scoped ProbabilityTheory unitInterval NNReal ENNReal

namespace Papers.arxiv_2309_13657

/-! ### Section 1: Nice Feature Subset Bridges (`main.tex`, lines 231–240 and 268) -/

/-- Every nice feature set `D` forms a stable (independent) vertex set in `correlationGraph x`
(`main.tex`, line 268). -/
theorem IsNiceFeatureSet.isIndepSet_correlationGraph {V : Type*} {x : Sym2 V → ℕ}
    {T : V → Finset V} {D : Finset V} (hD : IsNiceFeatureSet x T D) :
    (correlationGraph x).IsIndepSet (D : Set V) := by
  intro u hu v hv hne hadj
  rw [correlationGraph_adj] at hadj
  have h0 := ((isNiceFeatureSet_def x T D).mp hD).1 u hu v hv hne
  omega

/-- The maximum cardinality `N_m` of a nice feature subset is bounded above by the independence
number `(correlationGraph x).indepNum` of the correlation graph. -/
theorem maxNiceSetCard_le_indepNum_correlationGraph {V : Type*} [Fintype V]
    (x : Sym2 V → ℕ) (T : V → Finset V) :
    maxNiceSetCard x T ≤ (correlationGraph x).indepNum := by
  obtain ⟨D, hD_nice, hD_card⟩ := exists_isNiceFeatureSet_card_eq_maxNiceSetCard x T
  exact hD_card ▸ hD_nice.isIndepSet_correlationGraph.card_le_indepNum

/-- When diagonal indicators vanish (`∀ v, x s(v, v) = 0`) and conflict sets are loop-free
(`IsLoopFreeConflict T`), `IsNiceFeatureSet x T D` is equivalent to the unguarded quantifier display
on lines 233–234 of `main.tex`. -/
theorem isNiceFeatureSet_iff_forall_all {V : Type*} (x : Sym2 V → ℕ) (T : V → Finset V)
    (D : Finset V) (hx : ∀ v : V, x s(v, v) = 0) (hT : IsLoopFreeConflict T) :
    IsNiceFeatureSet x T D ↔
      (∀ u ∈ D, ∀ v ∈ D, x s(u, v) = 0) ∧ ¬ ∃ u ∈ D, ∃ v ∈ D, u ∈ T v := by
  rw [isNiceFeatureSet_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun u hu v hv ↦ ?_, fun ⟨u, hu, v, hv, huvT⟩ ↦ ?_⟩
    · obtain rfl | huv := eq_or_ne u v
      · exact hx u
      · exact h1 u hu v hv huv
    · obtain rfl | huv := eq_or_ne u v
      · exact (isLoopFreeConflict_def T).mp hT u huvT
      · exact h2 u hu v hv huv huvT
  · rintro ⟨h1, h2⟩
    push Not at h2
    exact ⟨fun u hu v hv _ ↦ h1 u hu v hv, fun u hu v hv _ ↦ h2 u hu v hv⟩

/-! ### Section 2: Deviation Estimate for Independent Bernoulli Sums -/

/-- **Two-sided multiplicative Chernoff bound for sums of independent `[0, 1]` random variables**
(equation (2.4) `\label{conc_est_f}`, `main.tex`, lines 261–265): for mutually independent
`[0, 1]`-valued random variables `(W j)_{j ∈ s}` with total expectation `θ = ∑ j ∈ s, P[W j]` and
every `γ ∈ [0, 1]` (in particular for `0 < γ ≤ 1 / 2`),
`P.real {ω | θ * γ ≤ |∑ j ∈ s, W j ω - θ|} ≤ 2 * exp (-(γ ^ 2 / 4) * θ)`. -/
theorem measureReal_sum_abs_sub_ge_le_two_exp {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ι → Ω → ℝ} {s : Finset ι} {γ : ℝ}
    (h_indep : ProbabilityTheory.iIndepFun W P)
    (hW : ∀ j ∈ s, AEMeasurable (W j) P)
    (h01 : ∀ j ∈ s, ∀ᵐ ω ∂P, W j ω ∈ Set.Icc (0 : ℝ) 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    P.real {ω | (∑ j ∈ s, P[W j]) * γ ≤ |(∑ j ∈ s, W j ω) - ∑ j ∈ s, P[W j]|} ≤
      2 * Real.exp (-(γ ^ 2 / 4) * ∑ j ∈ s, P[W j]) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  set θ : ℝ := ∑ j ∈ s, P[W j]
  have hθ : 0 ≤ θ :=
    Finset.sum_nonneg fun j hj ↦ integral_nonneg_of_ae ((h01 j hj).mono fun _ hω ↦ hω.1)
  have hmul : 0 ≤ θ * γ ^ 2 := by positivity
  have hsub : {ω | θ * γ ≤ |(∑ j ∈ s, W j ω) - θ|} ⊆
      {ω | (1 + γ) * θ ≤ ∑ j ∈ s, W j ω} ∪ {ω | ∑ j ∈ s, W j ω ≤ (1 - γ) * θ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with hle | hle
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hup : P.real {ω | (1 + γ) * θ ≤ ∑ j ∈ s, W j ω} ≤ Real.exp (-(γ ^ 2 / 4) * θ) :=
    (h_indep.measureReal_sum_ge_one_add_mul_le_exp_div_three hW h01 hγ0 hγ1).trans
      (Real.exp_le_exp.mpr (by linarith))
  have hlow : P.real {ω | ∑ j ∈ s, W j ω ≤ (1 - γ) * θ} ≤ Real.exp (-(γ ^ 2 / 4) * θ) :=
    (h_indep.measureReal_sum_le_one_sub_mul_le_exp hW h01 hγ0).trans
      (Real.exp_le_exp.mpr (by linarith))
  calc
    P.real {ω | θ * γ ≤ |(∑ j ∈ s, W j ω) - θ|}
      ≤ P.real ({ω | (1 + γ) * θ ≤ ∑ j ∈ s, W j ω} ∪
          {ω | ∑ j ∈ s, W j ω ≤ (1 - γ) * θ}) := measureReal_mono hsub
    _ ≤ P.real {ω | (1 + γ) * θ ≤ ∑ j ∈ s, W j ω} +
          P.real {ω | ∑ j ∈ s, W j ω ≤ (1 - γ) * θ} := measureReal_union_le _ _
    _ ≤ Real.exp (-(γ ^ 2 / 4) * θ) + Real.exp (-(γ ^ 2 / 4) * θ) := add_le_add hup hlow
    _ = 2 * Real.exp (-(γ ^ 2 / 4) * θ) := (two_mul _).symm

/-- **Deviation estimate for sums of independent Bernoulli random variables**
(equation (2.4) `\label{conc_est_f}`, `main.tex`, lines 261–265): if `(W j)_{j ∈ s}` are mutually
independent real-valued Bernoulli random variables with laws `HasLaw (W j) Ber((1 : ℝ), 0, p j) P`,
`S ω = ∑ j ∈ s, W j ω`, and `θ = ∑ j ∈ s, P[W j]` (`= ∑ j ∈ s, (p j : ℝ)`), then for every
`γ ∈ [0, 1]` (in particular `0 < γ ≤ 1 / 2`),
`P.real {ω | θ * γ ≤ |S ω - θ|} ≤ 2 * exp (-(γ ^ 2 / 4) * θ)`. -/
theorem measureReal_bernoulli_sum_abs_sub_ge_le_two_exp {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ι → Ω → ℝ} {p : ι → unitInterval} {s : Finset ι} {γ : ℝ}
    (h_indep : ProbabilityTheory.iIndepFun W P)
    (hW : ∀ j ∈ s, ProbabilityTheory.HasLaw (W j) Ber((1 : ℝ), 0, p j) P)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    P.real {ω | (∑ j ∈ s, P[W j]) * γ ≤ |(∑ j ∈ s, W j ω) - ∑ j ∈ s, P[W j]|} ≤
      2 * Real.exp (-(γ ^ 2 / 4) * ∑ j ∈ s, P[W j]) := by
  refine measureReal_sum_abs_sub_ge_le_two_exp h_indep (fun j hj ↦ (hW j hj).aemeasurable)
    (fun j hj ↦ ?_) hγ0 hγ1
  have hm : Measurable (fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1) :=
    measurableSet_setOfPred.mp isClosed_Icc.measurableSet
  rw [(hW j hj).ae_iff hm, ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem (p j) isClosed_Icc.measurableSet.compl
    (by simp) (by simp)

/-! ### Section 3: Bernoulli Edge Probabilities & Theorem 1 Upper Bound -/

namespace IsBernoulliEdgeFamily

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {p : unitInterval}
  {P : Measure Ω} {X : Sym2 (Fin m) → Ω → ℕ}

/-- For any subset of off-diagonal edges `B ⊆ E(K_m)` and any measurable predicate `A : Set ℕ`,
the joint cylinder event `⋂ e ∈ B, X e ⁻¹' A` has measure `(Ber(1, 0, p) A) ^ #B`. -/
theorem measure_biInter_preimage_edges (hX : IsBernoulliEdgeFamily m p P X)
    {B : Finset (Sym2 (Fin m))} (hB : B ⊆ (⊤ : SimpleGraph (Fin m)).edgeFinset)
    {A : Set ℕ} (hA : MeasurableSet A) :
    P (⋂ e ∈ B, {ω | X e ω ∈ A}) = (Ber((1 : ℕ), 0, p) A) ^ #B := by
  let E := (⊤ : SimpleGraph (Fin m)).edgeFinset
  let B' : Finset E := Finset.univ.filter (fun e : E ↦ e.1 ∈ B)
  have hmap : B'.map ⟨Subtype.val, Subtype.val_injective⟩ = B := by
    ext e
    simp only [B', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists]
    exact ⟨by rintro ⟨a, ha, haB, rfl⟩; exact haB, fun heB ↦ ⟨e, hB heB, heB, rfl⟩⟩
  have hcard : #B' = #B := by rw [← hmap, Finset.card_map]
  have hset : (⋂ e ∈ B, {ω | X e ω ∈ A}) = ⋂ e ∈ B', (fun ω ↦ X e.1 ω) ⁻¹' A := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_preimage, B', Finset.mem_filter,
      Finset.mem_univ, true_and, Subtype.forall]
    exact ⟨fun h e _ heB ↦ h e heB, fun h e heB ↦ h e (hB heB) heB⟩
  rw [hset, ← hcard, hX.indep_offDiag.measure_inter_preimage_eq_mul B' (fun _ _ ↦ hA)]
  have hsingle : ∀ e ∈ B', P ((fun ω ↦ X e.1 ω) ⁻¹' A) = Ber((1 : ℕ), 0, p) A := fun e _ ↦ by
    have hlaw := hX.hasLaw_offDiag e.1 e.2
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hA, hlaw.map_eq]
  rw [Finset.prod_congr rfl hsingle, Finset.prod_const]

/-- **Exact joint all-zero edge probability (`ℝ≥0∞`)**: for any off-diagonal edge subset
`B ⊆ (⊤ : SimpleGraph (Fin m)).edgeFinset`,
`P (⋂ e ∈ B, {ω | X e ω = 0}) = ((1 - (p : ℝ)).toNNReal : ℝ≥0∞) ^ #B`. -/
theorem measure_allZero_edges (hX : IsBernoulliEdgeFamily m p P X)
    {B : Finset (Sym2 (Fin m))} (hB : B ⊆ (⊤ : SimpleGraph (Fin m)).edgeFinset) :
    P (⋂ e ∈ B, {ω | X e ω = 0}) = ((1 - (p : ℝ)).toNNReal : ℝ≥0∞) ^ #B := by
  have h := hX.measure_biInter_preimage_edges hB (measurableSet_singleton 0)
  have hnn : unitInterval.toNNReal (σ p) = (1 - (p : ℝ)).toNNReal := by
    ext; simp [Real.coe_toNNReal _ (sub_nonneg.mpr (unitInterval.le_one p))]
  have hber : Ber((1 : ℕ), 0, p) ({0} : Set ℕ) = ((1 - (p : ℝ)).toNNReal : ℝ≥0∞) := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton 0) (by simp) rfl, hnn]
  simpa [hber] using h

/-- **Exact joint all-zero edge probability (`ℝ`)**: for any off-diagonal edge subset
`B ⊆ (⊤ : SimpleGraph (Fin m)).edgeFinset`,
`P.real {ω | ∀ e ∈ B, X e ω = 0} = (1 - (p : ℝ)) ^ #B`. -/
theorem measureReal_allZero_edges (hX : IsBernoulliEdgeFamily m p P X)
    {B : Finset (Sym2 (Fin m))} (hB : B ⊆ (⊤ : SimpleGraph (Fin m)).edgeFinset) :
    P.real {ω | ∀ e ∈ B, X e ω = 0} = (1 - (p : ℝ)) ^ #B := by
  have hset : {ω | ∀ e ∈ B, X e ω = 0} = ⋂ e ∈ B, {ω | X e ω = 0} := by ext ω; simp
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (unitInterval.le_one p)
  rw [hset, measureReal_def, hX.measure_allZero_edges hB, ENNReal.toReal_pow,
    ENNReal.coe_toReal, Real.coe_toNNReal _ hp1]

/-- For any off-diagonal edge subset `B ⊆ (⊤ : SimpleGraph (Fin m)).edgeFinset`,
`P.real {ω | ∀ e ∈ B, X e ω ≠ 1} = (1 - (p : ℝ)) ^ #B`. -/
theorem measureReal_allNeOne_edges (hX : IsBernoulliEdgeFamily m p P X)
    {B : Finset (Sym2 (Fin m))} (hB : B ⊆ (⊤ : SimpleGraph (Fin m)).edgeFinset) :
    P.real {ω | ∀ e ∈ B, X e ω ≠ 1} = (1 - (p : ℝ)) ^ #B := by
  have hset : {ω | ∀ e ∈ B, X e ω ≠ 1} = ⋂ e ∈ B, {ω | X e ω ∈ ({1}ᶜ : Set ℕ)} := by ext ω; simp
  have hber : (Ber((1 : ℕ), 0, p) ({1}ᶜ : Set ℕ)).toReal = 1 - (p : ℝ) :=
    bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 1).compl
      (by simp) (by simp)
  rw [hset, measureReal_def,
    hX.measure_biInter_preimage_edges hB (measurableSet_singleton 1).compl,
    ENNReal.toReal_pow, hber]

private lemma edgeFinset_top_inter_sym2_eq_image_offDiag (S : Finset (Fin m)) :
    (⊤ : SimpleGraph (Fin m)).edgeFinset ∩ S.sym2 = S.offDiag.image Sym2.mk.uncurry := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp only [Finset.mem_inter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    SimpleGraph.top_adj, Finset.mk_mem_sym2_iff, Finset.mem_image, Finset.mem_offDiag,
    Prod.exists, Function.uncurry_apply_pair, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
    Prod.swap_prod_mk]
  exact ⟨fun ⟨hne, hu, hv⟩ ↦ ⟨u, v, ⟨hu, hv, hne⟩, Or.inl ⟨rfl, rfl⟩⟩,
    fun ⟨a, b, ⟨ha, hb, hne⟩, h⟩ ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ ⟨hne, ha, hb⟩)
      (fun ⟨rfl, rfl⟩ ↦ ⟨hne.symm, hb, ha⟩)⟩

private lemma card_edgeFinset_top_inter_sym2 (S : Finset (Fin m)) :
    #((⊤ : SimpleGraph (Fin m)).edgeFinset ∩ S.sym2) = (#S).choose 2 := by
  rw [edgeFinset_top_inter_sym2_eq_image_offDiag, Sym2.card_image_offDiag]

/-- **Exact stable-set probability in the random correlation graph** (`main.tex`, line 268):
for any subset of features `S : Finset (Fin m)`, the probability that `S` forms a stable
(independent) set in `correlationGraph (X · ω)` equals `(1 - p) ^ ((#S).choose 2)`. -/
theorem measureReal_isIndepSet_correlationGraph (hX : IsBernoulliEdgeFamily m p P X)
    (S : Finset (Fin m)) :
    P.real {ω | (correlationGraph (X · ω)).IsIndepSet (S : Set (Fin m))} =
      (1 - (p : ℝ)) ^ ((#S).choose 2) := by
  let B := (⊤ : SimpleGraph (Fin m)).edgeFinset ∩ S.sym2
  have hB : B ⊆ (⊤ : SimpleGraph (Fin m)).edgeFinset := Finset.inter_subset_left
  have hset : {ω | (correlationGraph (X · ω)).IsIndepSet (S : Set (Fin m))} =
      {ω | ∀ e ∈ B, X e ω ≠ 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, SimpleGraph.IsIndepSet, Set.Pairwise, Finset.mem_coe,
      correlationGraph_adj, not_and, B, Finset.mem_inter, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, Sym2.forall, Finset.mk_mem_sym2_iff, and_imp]
    exact ⟨fun h u v hne hu hv ↦ h hu hv hne hne, fun h u hu v hv hne _ ↦ h u v hne hu hv⟩
  rw [hset, hX.measureReal_allNeOne_edges hB, card_edgeFinset_top_inter_sym2]

/-- **Union bound over $T$-element feature subsets** (`main.tex`, lines 268–269):
for every `T : ℕ` and every (possibly random) conflict family `T_conflict`,
`P.real {ω | T ≤ maxNiceSetCard (X · ω) (T_conflict ω)} ≤
  (m.choose T : ℝ) * (1 - (p : ℝ)) ^ (T.choose 2)`. -/
theorem measureReal_le_maxNiceSetCard_le_choose_mul (hX : IsBernoulliEdgeFamily m p P X)
    (T_conflict : Ω → Fin m → Finset (Fin m)) (T : ℕ) :
    P.real {ω | T ≤ maxNiceSetCard (X · ω) (T_conflict ω)} ≤
      (m.choose T : ℝ) * (1 - (p : ℝ)) ^ (T.choose 2) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let 𝒜 : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard T
  have hsub : {ω | T ≤ maxNiceSetCard (X · ω) (T_conflict ω)} ⊆
      ⋃ S ∈ 𝒜, {ω | (correlationGraph (X · ω)).IsIndepSet (S : Set (Fin m))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, le_maxNiceSetCard_iff_exists_isNiceFeatureSet] at hω
    obtain ⟨S, hS_nice, hS_card⟩ := hω
    exact Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩)
      hS_nice.isIndepSet_correlationGraph
  calc
    P.real {ω | T ≤ maxNiceSetCard (X · ω) (T_conflict ω)}
      ≤ P.real (⋃ S ∈ 𝒜, {ω | (correlationGraph (X · ω)).IsIndepSet (S : Set (Fin m))}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ S ∈ 𝒜, P.real {ω | (correlationGraph (X · ω)).IsIndepSet (S : Set (Fin m))} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ S ∈ 𝒜, (1 - (p : ℝ)) ^ (T.choose 2) := Finset.sum_congr rfl fun S hS ↦ by
        rw [hX.measureReal_isIndepSet_correlationGraph S, (Finset.mem_powersetCard.mp hS).2]
    _ = (m.choose T : ℝ) * (1 - (p : ℝ)) ^ (T.choose 2) := by
        simp [𝒜, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma nat_descFactorial_le_pow (n : ℕ) : ∀ k : ℕ, n.descFactorial k ≤ n ^ k
  | 0 => by simp
  | k + 1 => by
      rw [Nat.descFactorial_succ, Nat.pow_succ']
      exact Nat.mul_le_mul (Nat.sub_le n k) (nat_descFactorial_le_pow n k)

private lemma nat_choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k :=
  Nat.choose_eq_descFactorial_div_factorial n k ▸
    (Nat.div_le_self _ _).trans (nat_descFactorial_le_pow n k)

private lemma cast_choose_two_eq (T : ℕ) (hT : 1 ≤ T) :
    (T.choose 2 : ℝ) = (T : ℝ) * ((T : ℝ) - 1) / 2 := by
  have hmul : T.choose 2 * 2 = T * (T - 1) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self T).two_dvd]
  have hcast : ((T.choose 2 * 2 : ℕ) : ℝ) = ((T * (T - 1) : ℕ) : ℝ) := by exact_mod_cast hmul
  push_cast [hT] at hcast
  linarith

/-- **Exponential identity and binomial majorant** (`main.tex`, line 269): for `1 ≤ m`, `1 ≤ T`,
`0 < (p : ℝ)`, and `(p : ℝ) < 1`,
`(m.choose T : ℝ) * (1 - p) ^ (T.choose 2) ≤ m ^ T * (1 - p) ^ (T.choose 2) =
  exp (-T * (((T - 1) / 2) * |log (1 - p)| - log m))`. -/
theorem choose_mul_one_sub_pow_le_exp {m T : ℕ} {p : unitInterval}
    (hm : 1 ≤ m) (hT : 1 ≤ T) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (m.choose T : ℝ) * (1 - (p : ℝ)) ^ (T.choose 2) ≤
      (m : ℝ) ^ T * (1 - (p : ℝ)) ^ (T.choose 2) ∧
    (m : ℝ) ^ T * (1 - (p : ℝ)) ^ (T.choose 2) =
      Real.exp (-(T : ℝ) * (((T - 1 : ℝ) / 2) * |Real.log (1 - (p : ℝ))| - Real.log (m : ℝ))) := by
  have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm
  refine ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast nat_choose_le_pow m T) (by positivity), ?_⟩
  have habs : |Real.log (1 - (p : ℝ))| = -Real.log (1 - (p : ℝ)) :=
    abs_of_neg (Real.log_neg h1p (by linarith))
  have hm_exp : (m : ℝ) ^ T = Real.exp ((T : ℝ) * Real.log (m : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hm_pos, mul_comm]
  have hp_exp : (1 - (p : ℝ)) ^ (T.choose 2) =
      Real.exp ((T.choose 2 : ℝ) * Real.log (1 - (p : ℝ))) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1p, mul_comm]
  rw [hm_exp, hp_exp, ← Real.exp_add, cast_choose_two_eq T hT, habs]
  congr 1; ring

/-- **Upper-tail threshold bound at $T \ge 1 + (2 + \gamma)\frac{\log m}{|\log(1 - p)|}$**
(`main.tex`, lines 269–270): if `2 ≤ m`, `0 < (p : ℝ) < 1`, `0 < γ`, and
`1 + (2 + γ) * (Real.log m / |Real.log (1 - p)|) ≤ (T : ℝ)`, then
`P.real {ω | T ≤ maxNiceSetCard (X · ω) (T_conflict ω)} ≤ 1 / (m : ℝ) ^ γ`. -/
theorem measureReal_le_maxNiceSetCard_le_inv_rpow (hX : IsBernoulliEdgeFamily m p P X)
    (T_conflict : Ω → Fin m → Finset (Fin m)) {T : ℕ} {γ : ℝ}
    (hm : 2 ≤ m) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hγ : 0 < γ)
    (hT : 1 + (2 + γ) * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|) ≤ (T : ℝ)) :
    P.real {ω | T ≤ maxNiceSetCard (X · ω) (T_conflict ω)} ≤ 1 / (m : ℝ) ^ γ := by
  have hm1 : 1 < (m : ℝ) := by exact_mod_cast hm
  have hm_pos : 0 < (m : ℝ) := zero_lt_one.trans hm1
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos hm1
  have habs_pos : 0 < |Real.log (1 - (p : ℝ))| :=
    abs_pos.mpr (Real.log_neg (sub_pos.mpr hp1) (by linarith)).ne
  have hT_gt_one : (1 : ℝ) < (T : ℝ) := by
    have : 0 < (2 + γ) * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|) := by positivity
    linarith
  have hT_nat_gt : 1 < T := by exact_mod_cast hT_gt_one
  have hT_ge_two : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_nat_gt
  have h_ident := choose_mul_one_sub_pow_le_exp (by omega : 1 ≤ m) (by omega : 1 ≤ T) hp0 hp1
  refine (hX.measureReal_le_maxNiceSetCard_le_choose_mul T_conflict T).trans (h_ident.1.trans ?_)
  rw [h_ident.2]
  have h_inner : (γ / 2) * Real.log (m : ℝ) ≤
      ((T - 1 : ℝ) / 2) * |Real.log (1 - (p : ℝ))| - Real.log (m : ℝ) := by
    have hT_sub : (2 + γ) * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|) ≤ (T : ℝ) - 1 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hT_sub habs_pos.le
    rw [mul_assoc, div_mul_cancel₀ _ habs_pos.ne'] at hmul
    linarith
  have h_prod : γ * Real.log (m : ℝ) ≤
      (T : ℝ) * (((T - 1 : ℝ) / 2) * |Real.log (1 - (p : ℝ))| - Real.log (m : ℝ)) := by
    rw [show γ * Real.log (m : ℝ) = 2 * ((γ / 2) * Real.log (m : ℝ)) by ring]
    exact mul_le_mul hT_ge_two h_inner (by positivity) (by positivity)
  rw [Real.rpow_def_of_pos hm_pos, one_div, ← Real.exp_neg, mul_comm (Real.log (m : ℝ)) γ]
  exact Real.exp_le_exp.mpr (by linarith)

end IsBernoulliEdgeFamily

/-- **Theorem 1, Part 1 (`\label{red_free}`, equation (2.1) `\label{up_bound}` repaired with the
`+ 1` threshold from line 269 of `main.tex`)**: for `2 ≤ m`, `0 < (p : ℝ) < 1`, and every `γ > 0`,
with probability at least `1 - 1 / m ^ γ`, the largest nice feature subset size $N_m$ satisfies
$N_m \le 1 + (2 + \gamma)\frac{\log m}{|\log(1 - p)|}$. -/
theorem thm_red_free_upper_bound_repaired {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {p : unitInterval} {P : Measure Ω} {X : Sym2 (Fin m) → Ω → ℕ}
    (hX : IsBernoulliEdgeFamily m p P X) (T_conflict : Ω → Fin m → Finset (Fin m))
    {γ : ℝ} (hm : 2 ≤ m) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hγ : 0 < γ) :
    1 - 1 / (m : ℝ) ^ γ ≤
      P.real {ω | (maxNiceSetCard (X · ω) (T_conflict ω) : ℝ) ≤
        1 + (2 + γ) * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|)} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  set B : ℝ := 1 + (2 + γ) * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|)
  have hm1 : 1 < (m : ℝ) := by exact_mod_cast hm
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos hm1
  have habs_pos : 0 < |Real.log (1 - (p : ℝ))| :=
    abs_pos.mpr (Real.log_neg (sub_pos.mpr hp1) (by linarith)).ne
  have hB_pos : 0 < B := by positivity
  let T : ℕ := ⌊B⌋₊ + 1
  have hBT : B ≤ (T : ℝ) := by dsimp only [T]; exact_mod_cast (Nat.lt_floor_add_one B).le
  have h_tail : P.real {ω | T ≤ maxNiceSetCard (X · ω) (T_conflict ω)} ≤ 1 / (m : ℝ) ^ γ :=
    hX.measureReal_le_maxNiceSetCard_le_inv_rpow T_conflict hm hp0 hp1 hγ hBT
  have hcov : (Set.univ : Set Ω) ⊆
      {ω | (maxNiceSetCard (X · ω) (T_conflict ω) : ℝ) ≤ B} ∪
        {ω | T ≤ maxNiceSetCard (X · ω) (T_conflict ω)} := fun ω _ ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    exact (le_or_gt (maxNiceSetCard (X · ω) (T_conflict ω) : ℝ) B).imp id
      (Nat.floor_lt hB_pos.le |>.mpr)
  have huniv : (1 : ℝ) ≤
      P.real {ω | (maxNiceSetCard (X · ω) (T_conflict ω) : ℝ) ≤ B} +
        P.real {ω | T ≤ maxNiceSetCard (X · ω) (T_conflict ω)} := by
    calc
      (1 : ℝ) = P.real Set.univ := by simp
      _ ≤ P.real ({ω | (maxNiceSetCard (X · ω) (T_conflict ω) : ℝ) ≤ B} ∪
            {ω | T ≤ maxNiceSetCard (X · ω) (T_conflict ω)}) := measureReal_mono hcov
      _ ≤ P.real {ω | (maxNiceSetCard (X · ω) (T_conflict ω) : ℝ) ≤ B} +
            P.real {ω | T ≤ maxNiceSetCard (X · ω) (T_conflict ω)} := measureReal_union_le _ _
  linarith

/-- **Theorem 1, Part 1 (conditional literal display (2.1) when an integer $T$ lies in the threshold
window)**: whenever there exists `T : ℕ` satisfying
`1 + (2 + γ) * (log m / |log (1 - p)|) ≤ T ≤ (2 + γ') * (log m / |log (1 - p)|)`,
the literal upper bound display (2.1) holds at `γ'` with probability at least `1 - 1 / m ^ γ`. -/
theorem thm_red_free_upper_bound_of_nat_in_Icc {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {p : unitInterval} {P : Measure Ω} {X : Sym2 (Fin m) → Ω → ℕ}
    (hX : IsBernoulliEdgeFamily m p P X) (T_conflict : Ω → Fin m → Finset (Fin m))
    {γ γ' : ℝ} {T : ℕ} (hm : 2 ≤ m) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hγ : 0 < γ)
    (hT_low : 1 + (2 + γ) * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|) ≤ (T : ℝ))
    (hT_high : (T : ℝ) ≤ (2 + γ') * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|)) :
    1 - 1 / (m : ℝ) ^ γ ≤
      P.real {ω | (maxNiceSetCard (X · ω) (T_conflict ω) : ℝ) ≤
        (2 + γ') * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|)} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  set B' : ℝ := (2 + γ') * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|)
  have h_tail : P.real {ω | T ≤ maxNiceSetCard (X · ω) (T_conflict ω)} ≤ 1 / (m : ℝ) ^ γ :=
    hX.measureReal_le_maxNiceSetCard_le_inv_rpow T_conflict hm hp0 hp1 hγ hT_low
  have hcov : (Set.univ : Set Ω) ⊆
      {ω | (maxNiceSetCard (X · ω) (T_conflict ω) : ℝ) ≤ B'} ∪
        {ω | T ≤ maxNiceSetCard (X · ω) (T_conflict ω)} := fun ω _ ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    exact (le_or_gt (maxNiceSetCard (X · ω) (T_conflict ω) : ℝ) B').imp id fun hgt ↦
      (Nat.cast_lt.mp (hT_high.trans_lt hgt)).le
  have huniv : (1 : ℝ) ≤
      P.real {ω | (maxNiceSetCard (X · ω) (T_conflict ω) : ℝ) ≤ B'} +
        P.real {ω | T ≤ maxNiceSetCard (X · ω) (T_conflict ω)} := by
    calc
      (1 : ℝ) = P.real Set.univ := by simp
      _ ≤ P.real ({ω | (maxNiceSetCard (X · ω) (T_conflict ω) : ℝ) ≤ B'} ∪
            {ω | T ≤ maxNiceSetCard (X · ω) (T_conflict ω)}) := measureReal_mono hcov
      _ ≤ P.real {ω | (maxNiceSetCard (X · ω) (T_conflict ω) : ℝ) ≤ B'} +
            P.real {ω | T ≤ maxNiceSetCard (X · ω) (T_conflict ω)} := measureReal_union_le _ _
  linarith

/-- **Counterexample to the literal unshifted display (2.1) without the `+ 1` term from line 269**:
at `m = 2`, `γ = 1`, `p = 15 / 16`, and loop-free consistent conflict sets
`T_conflict ω v = {v + 1}` (`max_v #T(v) = 1`) on `Ω = Sym2 (Fin 2) → ℕ`, every singleton feature
set `{v}` is nice so `maxNiceSetCard ≥ 1` everywhere, while
`(2 + γ) * log m / |log (1 - p)| = 3 / 4 < 1`. Thus the LHS probability in (2.1) is `0`, strictly
smaller than `1 - 1 / m ^ γ = 1 / 2`. -/
theorem counterexample_up_bound_without_add_one :
    let p : unitInterval := ⟨15 / 16, by norm_num⟩
    let P : Measure (Sym2 (Fin 2) → ℕ) :=
      Measure.pi fun _ : Sym2 (Fin 2) ↦ Ber((1 : ℕ), 0, p)
    let T_conflict : (Sym2 (Fin 2) → ℕ) → Fin 2 → Finset (Fin 2) := fun _ v ↦ {v + 1}
    IsBernoulliEdgeFamily 2 p P (fun e ω ↦ ω e) ∧
      (∀ ω, IsConsistentConflict (T_conflict ω)) ∧
      (∀ ω, IsLoopFreeConflict (T_conflict ω)) ∧
      (∀ ω, 1 ≤ maxConflictCard (T_conflict ω)) ∧
      P.real {ω | (maxNiceSetCard (fun e ↦ ω e) (T_conflict ω) : ℝ) ≤
        (2 + (1 : ℝ)) * (Real.log (2 : ℝ) / |Real.log (1 - (p : ℝ))|)} <
          1 - 1 / (2 : ℝ) ^ (1 : ℝ) := by
  intro p P T_conflict
  refine ⟨isBernoulliEdgeFamily_pi_bernoulliMeasure 2 p, fun _ ↦ ?_, fun _ ↦ ?_,
    fun ω ↦ ?_, ?_⟩
  · rw [isConsistentConflict_def]
    intro u v
    fin_cases u <;> fin_cases v <;> decide
  · rw [isLoopFreeConflict_def]
    intro v
    fin_cases v <;> decide
  · simpa [T_conflict] using card_le_maxConflictCard (T_conflict ω) 0
  · have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have h1p : 1 - (p : ℝ) = ((2 : ℝ) ^ (4 : ℕ))⁻¹ := by
      change 1 - (15 / 16 : ℝ) = ((2 : ℝ) ^ (4 : ℕ))⁻¹; norm_num
    have hlog1p : |Real.log (1 - (p : ℝ))| = 4 * Real.log (2 : ℝ) := by
      rw [h1p, Real.log_inv, Real.log_pow, Nat.cast_ofNat, abs_neg, abs_of_pos (by positivity)]
    have hrhs_val : (2 + (1 : ℝ)) * (Real.log (2 : ℝ) / |Real.log (1 - (p : ℝ))|) = 3 / 4 := by
      rw [hlog1p]; field_simp [hlog2_pos.ne']; ring
    have hempty : {ω : Sym2 (Fin 2) → ℕ |
        (maxNiceSetCard (fun e ↦ ω e) (T_conflict ω) : ℝ) ≤
          (2 + (1 : ℝ)) * (Real.log (2 : ℝ) / |Real.log (1 - (p : ℝ))|)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hrhs_val]
      have h1 : (1 : ℝ) ≤ (maxNiceSetCard (fun e ↦ ω e) (T_conflict ω) : ℝ) := by
        exact_mod_cast one_le_maxNiceSetCard (fun e ↦ ω e) (T_conflict ω)
      linarith
    rw [hempty, measureReal_empty, Real.rpow_one]
    norm_num

/-- Recovering a simple graph `G` from its edge-set `0`-`1` indicator via `correlationGraph`. -/
theorem correlationGraph_edgeSet_indicator {V : Type*} (G : SimpleGraph V)
    [DecidablePred (· ∈ G.edgeSet)] :
    correlationGraph (fun e ↦ if e ∈ G.edgeSet then 1 else 0) = G := by
  ext u v
  rw [correlationGraph_adj]
  split_ifs with h
  · rw [SimpleGraph.mem_edgeSet] at h
    exact ⟨fun _ ↦ h, fun _ ↦ ⟨G.ne_of_adj h, rfl⟩⟩
  · rw [SimpleGraph.mem_edgeSet] at h
    exact ⟨fun h' ↦ False.elim h'.2, fun hadj ↦ (h hadj).elim⟩

private theorem IsBernoulliEdgeFamily.aemeasurable_correlationGraph {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {p : unitInterval} {P : Measure Ω} {X : Sym2 (Fin m) → Ω → ℕ}
    (hX : IsBernoulliEdgeFamily m p P X) :
    AEMeasurable (fun ω ↦ correlationGraph (X · ω)) P := by
  let E := (⊤ : SimpleGraph (Fin m)).edgeFinset
  let X₀ : Sym2 (Fin m) → Ω → ℕ :=
    fun e ω ↦ if he : e ∈ E then (hX.hasLaw_offDiag e he).aemeasurable.mk (X e) ω else 0
  have hX₀_meas : ∀ e : Sym2 (Fin m), Measurable (X₀ e) := fun e ↦ by
    by_cases he : e ∈ E
    · simpa [X₀, he] using (hX.hasLaw_offDiag e he).aemeasurable.measurable_mk
    · simp only [X₀, he, ↓reduceDIte]
      exact measurable_const
  have hF₀_meas : Measurable (fun ω ↦ correlationGraph (X₀ · ω)) := by
    rw [SimpleGraph.measurable_iff_adj]
    intro u v
    simp only [correlationGraph_adj, ne_eq]
    exact Measurable.and measurable_const
      ((Measurable.of_discrete : Measurable fun x : ℕ ↦ x = 1).comp (hX₀_meas s(u, v)))
  have hae_edges : ∀ e : E, X e.1 =ᵐ[P] X₀ e.1 := fun e ↦ by
    simp only [X₀, e.2, ↓reduceDIte]
    exact (hX.hasLaw_offDiag e.1 e.2).aemeasurable.ae_eq_mk
  have hae_all : ∀ᵐ ω ∂P, ∀ e : E, X e.1 ω = X₀ e.1 ω :=
    Filter.eventually_all.mpr hae_edges
  refine hF₀_meas.aemeasurable.congr ?_
  filter_upwards [hae_all] with ω hω
  ext u v
  simp only [correlationGraph_adj, ne_eq]
  constructor <;> rintro ⟨huv, h1⟩ <;> refine ⟨huv, ?_⟩
  · have he : s(u, v) ∈ E := by simp [E, huv]
    have heq : X s(u, v) ω = X₀ s(u, v) ω := hω ⟨s(u, v), he⟩
    exact heq.trans h1
  · have he : s(u, v) ∈ E := by simp [E, huv]
    have heq : X s(u, v) ω = X₀ s(u, v) ω := hω ⟨s(u, v), he⟩
    exact heq.symm.trans h1

/-- **Canonical `G(m, p)` distribution bridge**: for every `IsBernoulliEdgeFamily m p P X`, the
random correlation graph `ω ↦ correlationGraph (X · ω)` has Mathlib's binomial random graph law
`SimpleGraph.binomialRandom (Fin m) p` (`G(Fin m, p)`). -/
theorem IsBernoulliEdgeFamily.hasLaw_correlationGraph {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {p : unitInterval} {P : Measure Ω} {X : Sym2 (Fin m) → Ω → ℕ}
    (hX : IsBernoulliEdgeFamily m p P X) :
    ProbabilityTheory.HasLaw (fun ω ↦ correlationGraph (X · ω))
      (SimpleGraph.binomialRandom (Fin m) p) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hmeas := hX.aemeasurable_correlationGraph
  refine ⟨hmeas, Measure.ext_of_singleton fun G ↦ ?_⟩
  classical
  rw [Measure.map_apply_of_aemeasurable hmeas (measurableSet_singleton G)]
  let E := (⊤ : SimpleGraph (Fin m)).edgeFinset
  let sets : E → Set ℕ := fun e ↦ if e.1 ∈ G.edgeSet then {1} else ({1} : Set ℕ)ᶜ
  have hsets_meas : ∀ e : E, MeasurableSet (sets e) := fun e ↦ by
    dsimp [sets]; split_ifs <;> simp
  have hpre : (fun ω ↦ correlationGraph (X · ω)) ⁻¹' {G} =
      ⋂ e ∈ (Finset.univ : Finset E), (fun ω ↦ X e.1 ω) ⁻¹' sets e := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Finset.mem_univ,
      forall_true_left, SimpleGraph.ext_iff, funext_iff, eq_iff_iff, correlationGraph_adj]
    constructor
    · intro hG e
      induction h_e : e.1 using Sym2.ind with | _ u v =>
      have huv : u ≠ v := by simpa [E, h_e] using e.2
      have hadj := hG u v
      dsimp only [sets]
      split_ifs with hmem
      · rw [Set.mem_singleton_iff]
        rw [h_e, SimpleGraph.mem_edgeSet] at hmem
        exact (hadj.mpr hmem).2
      · rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro h1
        rw [h_e, SimpleGraph.mem_edgeSet] at hmem
        exact hmem (hadj.mp ⟨huv, h1⟩)
    · intro h u v
      by_cases huv : u = v
      · subst huv
        simp
      · have he : s(u, v) ∈ E := by simp [E, huv]
        have he_mem := h ⟨s(u, v), he⟩
        dsimp only [sets] at he_mem
        split_ifs at he_mem with hmem
        · rw [Set.mem_singleton_iff] at he_mem
          rw [SimpleGraph.mem_edgeSet] at hmem
          exact ⟨fun _ ↦ hmem, fun _ ↦ ⟨huv, he_mem⟩⟩
        · rw [Set.mem_compl_iff, Set.mem_singleton_iff] at he_mem
          rw [SimpleGraph.mem_edgeSet] at hmem
          exact ⟨fun ⟨_, h1⟩ ↦ (he_mem h1).elim, fun hadj ↦ (hmem hadj).elim⟩
  rw [hpre, hX.indep_offDiag.measure_inter_preimage_eq_mul Finset.univ (fun e _ ↦ hsets_meas e)]
  have hsingle : ∀ e : E,
      P ((fun ω ↦ X e.1 ω) ⁻¹' sets e) = Ber((1 : ℕ), 0, p) (sets e) := fun e ↦ by
    have hlaw := hX.hasLaw_offDiag e.1 e.2
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (hsets_meas e), hlaw.map_eq]
  have hfactor : ∀ e : E,
      Ber((1 : ℕ), 0, p) (sets e) =
        if e.1 ∈ G.edgeSet then (unitInterval.toNNReal p : ℝ≥0∞)
        else (unitInterval.toNNReal (σ p) : ℝ≥0∞) := fun e ↦ by
    dsimp [sets]
    split_ifs with hmem
    · exact bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl (by simp)
    · exact bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton 1).compl
        (by simp) (by simp)
  rw [Finset.prod_congr rfl fun e _ ↦ (hsingle e).trans (hfactor e), Finset.prod_ite,
    Finset.prod_const, Finset.prod_const]
  have hmap :
      (Finset.univ.filter fun e : E ↦ e.1 ∈ G.edgeSet).map ⟨Subtype.val, Subtype.val_injective⟩ =
        E.filter (· ∈ G.edgeSet) := by
    ext e
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists]
    exact ⟨by rintro ⟨a, ha, haG, rfl⟩; exact ⟨ha, haG⟩, fun ⟨he, heG⟩ ↦ ⟨e, he, heG, rfl⟩⟩
  have hG_sub : G.edgeSet ⊆ (E : Set (Sym2 (Fin m))) := by
    intro e he
    simpa [E] using SimpleGraph.edgeSet_subset_compl_diagSet G he
  have hcoe : ((E.filter (· ∈ G.edgeSet) : Finset (Sym2 (Fin m))) : Set (Sym2 (Fin m))) =
      G.edgeSet := by
    ext e
    simp only [Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hG_sub h, h⟩⟩
  have hncard : #(Finset.univ.filter fun e : E ↦ e.1 ∈ G.edgeSet) = G.edgeSet.ncard := by
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap,
      ← Set.ncard_coe_finset, hcoe]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset E)) (p := fun e : E ↦ e.1 ∈ G.edgeSet)
  have hcard_E : Fintype.card E = (Nat.card (Fin m)).choose 2 := by
    rw [Fintype.card_coe, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
      Nat.card_eq_fintype_card]
  have hnot_card :
      #(Finset.univ.filter fun e : E ↦ ¬ (e.1 ∈ G.edgeSet)) =
        (Nat.card (Fin m)).choose 2 - G.edgeSet.ncard := by
    rw [Finset.card_univ, hcard_E, hncard] at hsplit
    omega
  rw [hncard, hnot_card, SimpleGraph.binomialRandom_singleton]

/-- The canonical `SimpleGraph (Fin m)` probability space equipped with Mathlib's binomial random
graph measure `G(Fin m, p)` (`SimpleGraph.binomialRandom (Fin m) p`) and edge-set indicators
`fun e G ↦ G.edgeSet.indicator (fun _ ↦ 1) e` satisfies `IsBernoulliEdgeFamily`. -/
theorem isBernoulliEdgeFamily_binomialRandom (m : ℕ) (p : unitInterval) :
    IsBernoulliEdgeFamily m p (SimpleGraph.binomialRandom (Fin m) p)
      (fun e G ↦ G.edgeSet.indicator (fun _ ↦ 1) e) := by
  let P₀ : Measure (Sym2 (Fin m) → ℕ) :=
    Measure.pi fun _ : Sym2 (Fin m) ↦ Ber((1 : ℕ), 0, p)
  have h0 : IsBernoulliEdgeFamily m p P₀ (fun e ω ↦ ω e) :=
    isBernoulliEdgeFamily_pi_bernoulliMeasure m p
  have hlaw : ProbabilityTheory.HasLaw (fun ω : Sym2 (Fin m) → ℕ ↦ correlationGraph ω)
      (SimpleGraph.binomialRandom (Fin m) p) P₀ :=
    h0.hasLaw_correlationGraph
  let E := (⊤ : SimpleGraph (Fin m)).edgeFinset
  let X_G : Sym2 (Fin m) → SimpleGraph (Fin m) → ℕ :=
    fun e G ↦ G.edgeSet.indicator (fun _ ↦ 1) e
  have hae_coord : ∀ e : E, (fun ω : Sym2 (Fin m) → ℕ ↦ X_G e.1 (correlationGraph ω)) =ᵐ[P₀]
      fun ω ↦ ω e.1 := fun e ↦ by
    have hmem01 : ∀ᵐ ω ∂P₀, ω e.1 = 0 ∨ ω e.1 = 1 := by
      have hm : Measurable (fun x : ℕ ↦ x = 0 ∨ x = 1) := Measurable.of_discrete
      rw [(h0.hasLaw_offDiag e.1 e.2).ae_iff hm]
      have h0_null : Ber((1 : ℕ), 0, p) ({0, 1} : Set ℕ)ᶜ = 0 :=
        bernoulliMeasure_apply_of_notMem_of_notMem p
          ((MeasurableSet.insert (measurableSet_singleton 1) 0).compl) (by simp) (by simp)
      simp [ae_iff, not_or]
    filter_upwards [hmem01] with ω hω
    induction h_e : e.1 using Sym2.ind with | _ u v =>
    have huv : u ≠ v := by simpa [E, h_e] using e.2
    have hiff : s(u, v) ∈ (correlationGraph ω).edgeSet ↔ ω s(u, v) = 1 := by
      rw [SimpleGraph.mem_edgeSet, correlationGraph_adj]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨huv, h⟩⟩
    dsimp only [X_G]
    rw [h_e] at hω
    rcases hω with h0_eq | h1_eq
    · have hnot : s(u, v) ∉ (correlationGraph ω).edgeSet := fun h ↦ by
        have := hiff.mp h; omega
      rw [Set.indicator_of_notMem hnot, h0_eq]
    · rw [Set.indicator_of_mem (hiff.mpr h1_eq), h1_eq]
  refine ⟨?_, ?_⟩
  · rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    have hmeas_S : ∀ e ∈ S, MeasurableSet ((fun G : SimpleGraph (Fin m) ↦ X_G e.1 G) ⁻¹' sets e) :=
      fun _ _ ↦ MeasurableSet.of_discrete
    have hmeas_inter :
        MeasurableSet (⋂ e ∈ S, (fun G : SimpleGraph (Fin m) ↦ X_G e.1 G) ⁻¹' sets e) :=
      MeasurableSet.biInter (Finset.countable_toSet S) hmeas_S
    rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable hmeas_inter,
      Set.preimage_iInter₂]
    simp_rw [Set.preimage_preimage]
    have hR_eq : ∀ e ∈ S,
        (P₀.map fun ω : Sym2 (Fin m) → ℕ ↦ correlationGraph ω)
          ((fun G : SimpleGraph (Fin m) ↦ X_G e.1 G) ⁻¹' sets e) =
          P₀ ((fun ω ↦ X_G e.1 (correlationGraph ω)) ⁻¹' sets e) := fun e he ↦
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable (hmeas_S e he)
    rw [Finset.prod_congr rfl hR_eq]
    have hcongr_e : ∀ e ∈ S,
        P₀ ((fun ω ↦ X_G e.1 (correlationGraph ω)) ⁻¹' sets e) =
          P₀ ((fun ω ↦ ω e.1) ⁻¹' sets e) := fun e _ ↦
      measure_congr (Filter.eventuallyEqSet_iff.mpr ((hae_coord e).mono fun ω h ↦ by simp [h]))
    have hcongr_inter :
        P₀ (⋂ e ∈ S, (fun ω ↦ X_G e.1 (correlationGraph ω)) ⁻¹' sets e) =
          P₀ (⋂ e ∈ S, (fun ω ↦ ω e.1) ⁻¹' sets e) := by
      refine measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
      have hall : ∀ᵐ ω ∂P₀, ∀ e : S, X_G e.1.1 (correlationGraph ω) = ω e.1.1 :=
        Filter.eventually_all.mpr fun e : S ↦ hae_coord e.1
      filter_upwards [hall] with ω hω
      simp only [Set.mem_iInter, Set.mem_preimage]
      exact forall₂_congr fun e he ↦ by rw [hω ⟨e, he⟩]
    rw [hcongr_inter, h0.indep_offDiag.measure_inter_preimage_eq_mul S (fun _ _ ↦ .of_discrete)]
    exact Finset.prod_congr rfl fun e he ↦ (hcongr_e e he).symm
  · intro e he
    have hmeas_X : Measurable (X_G e) := Measurable.of_discrete
    have hcomp : ProbabilityTheory.HasLaw (fun ω ↦ X_G e (correlationGraph ω))
        Ber((1 : ℕ), 0, p) P₀ :=
      (h0.hasLaw_offDiag e he).congr (hae_coord ⟨e, he⟩)
    refine ⟨hmeas_X.aemeasurable, Measure.ext fun s hs ↦ ?_⟩
    rw [← hlaw.map_eq, Measure.map_apply hmeas_X hs,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable (hmeas_X hs), Set.preimage_preimage,
      ← Measure.map_apply_of_aemeasurable hcomp.aemeasurable hs, hcomp.map_eq]

/-- **General-$m$ counterexample to the literal unshifted display `(2.1)` without `+ 1`**:
for *every* `m ≥ 2`, taking `p = 1 - m ^ (-4)`, `γ = 1`, and loop-free consistent cyclic conflict
sets on `Fin m`, `(2 + γ) * log m / |log (1 - p)| = 3 / 4 < 1 ≤ maxNiceSetCard`, so the LHS
probability in `(2.1)` is `0 < 1 - 1 / m ^ 1`. -/
theorem counterexample_up_bound_without_add_one_for_all_ge_two {m : ℕ} (hm : 2 ≤ m) :
    let hp_mem : 1 - 1 / (m : ℝ) ^ (4 : ℕ) ∈ Set.Icc (0 : ℝ) 1 := by
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hp_pos : (0 : ℝ) < 1 / (m : ℝ) ^ (4 : ℕ) := by positivity
      have hp_le : 1 / (m : ℝ) ^ (4 : ℕ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [pow_le_pow_left₀ (by norm_num) hm2 4]
      exact ⟨by linarith, by linarith⟩
    let p : unitInterval := ⟨1 - 1 / (m : ℝ) ^ (4 : ℕ), hp_mem⟩
    let P : Measure (Sym2 (Fin m) → ℕ) :=
      Measure.pi fun _ : Sym2 (Fin m) ↦ Ber((1 : ℕ), 0, p)
    let T_conflict : (Sym2 (Fin m) → ℕ) → Fin m → Finset (Fin m) :=
      fun _ v ↦
        {⟨(v.1 + 1) % m, Nat.mod_lt _ (by omega)⟩,
         ⟨(v.1 + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩}
    IsBernoulliEdgeFamily m p P (fun e ω ↦ ω e) ∧
      (∀ ω, IsConsistentConflict (T_conflict ω)) ∧
      (∀ ω, IsLoopFreeConflict (T_conflict ω)) ∧
      (∀ ω, 1 ≤ maxConflictCard (T_conflict ω)) ∧
      P.real {ω | (maxNiceSetCard (fun e ↦ ω e) (T_conflict ω) : ℝ) ≤
        (2 + (1 : ℝ)) * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|)} <
          1 - 1 / (m : ℝ) ^ (1 : ℝ) := by
  intro hp_mem p P T_conflict
  have hm0 : 0 < m := by omega
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm0
  let fwd : Fin m → Fin m := fun v ↦ ⟨(v.1 + 1) % m, Nat.mod_lt _ hm0⟩
  let bwd : Fin m → Fin m := fun v ↦ ⟨(v.1 + (m - 1)) % m, Nat.mod_lt _ hm0⟩
  have hfwd_val : ∀ v : Fin m, (fwd v).1 = if v.1 + 1 < m then v.1 + 1 else 0 := fun v ↦ by
    rcases lt_or_eq_of_le (show v.1 + 1 ≤ m from v.2) with hv | hv
    · simp [fwd, hv, Nat.mod_eq_of_lt hv]
    · simp [fwd, hv]
  have hbwd_val : ∀ v : Fin m, (bwd v).1 = if v.1 = 0 then m - 1 else v.1 - 1 := fun v ↦ by
    rcases Nat.eq_zero_or_pos v.1 with hv | hv
    · simp [bwd, hv, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    · have hsum_m : v.1 + (m - 1) = (v.1 - 1) + m := by omega
      simp [bwd, hv.ne', hsum_m, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : v.1 - 1 < m)]
  have hfb : ∀ u v : Fin m, u = fwd v ↔ v = bwd u := fun u v ↦ by
    simp only [Fin.ext_iff, hfwd_val, hbwd_val]
    split_ifs <;> omega
  have hT_eq : ∀ ω (v : Fin m), T_conflict ω v = {fwd v, bwd v} := fun _ _ ↦ rfl
  refine ⟨isBernoulliEdgeFamily_pi_bernoulliMeasure m p, fun ω ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_, ?_⟩
  · rw [isConsistentConflict_def]
    intro u v
    simp only [hT_eq, Finset.mem_insert, Finset.mem_singleton]
    have h1 := hfb u v
    have h2 := (hfb v u).symm
    tauto
  · rw [isLoopFreeConflict_def]
    intro v
    simp only [hT_eq, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor <;> intro h <;> have hval := congrArg Fin.val h
    · rw [hfwd_val] at hval; split_ifs at hval <;> omega
    · rw [hbwd_val] at hval; split_ifs at hval <;> omega
  · have hpos_card : 1 ≤ #(T_conflict ω ⟨0, hm0⟩) := by
      rw [hT_eq ω]
      exact Finset.card_pos.mpr ⟨fwd ⟨0, hm0⟩, by simp⟩
    exact hpos_card.trans (card_le_maxConflictCard (T_conflict ω) ⟨0, hm0⟩)
  · have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
    have h1p : 1 - (p : ℝ) = ((m : ℝ) ^ (4 : ℕ))⁻¹ := by
      change 1 - (1 - 1 / (m : ℝ) ^ (4 : ℕ)) = ((m : ℝ) ^ (4 : ℕ))⁻¹
      ring_nf
    have hlog1p : |Real.log (1 - (p : ℝ))| = 4 * Real.log (m : ℝ) := by
      rw [h1p, Real.log_inv, Real.log_pow, Nat.cast_ofNat, abs_neg, abs_of_pos (by positivity)]
    have hrhs_val : (2 + (1 : ℝ)) * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|) = 3 / 4 := by
      rw [hlog1p]; field_simp [hlogm_pos.ne']; ring
    have hempty : {ω : Sym2 (Fin m) → ℕ |
        (maxNiceSetCard (fun e ↦ ω e) (T_conflict ω) : ℝ) ≤
          (2 + (1 : ℝ)) * (Real.log (m : ℝ) / |Real.log (1 - (p : ℝ))|)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hrhs_val]
      have h1 : (1 : ℝ) ≤ (maxNiceSetCard (fun e ↦ ω e) (T_conflict ω) : ℝ) := by
        exact_mod_cast one_le_maxNiceSetCard (fun e ↦ ω e) (T_conflict ω)
      linarith
    have hm_inv : 1 / (m : ℝ) ^ (1 : ℝ) ≤ 1 / 2 := by
      rw [Real.rpow_one]
      exact one_div_le_one_div_of_le (by norm_num) hm_real
    rw [hempty, measureReal_empty]
    linarith

end Papers.arxiv_2309_13657
