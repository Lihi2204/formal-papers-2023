module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Federici, David Ruhe, Patrick Forré,
   "On the Effectiveness of Hybrid Mutual Information Estimation", arXiv:2306.00608 (v1),
   https://arxiv.org/abs/2306.00608v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00608.Defs
public import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Predictive Quantization for Hybrid Mutual Information Estimation

Formalization of Section 4 (`sec:predictive_quantization`, Equations (14)–(17), Algorithm 1, and
Table 2 PQ row) of Federici, Ruhe, and Forré (`arXiv:2306.00608v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_00608.map_prodMap_prod_marginals`: pushing the product of marginals
  $P_X \otimes P_Y$ forward along $Q \times \mathrm{id}$ yields the product of marginals of
  $(Q(X), Y)_\# P$.
* `Papers.arxiv_2306_00608.isProbabilityMeasure_pqProposal`: the Predictive Quantization
  proposal $r_Q(P, Q)$ is a probability measure for any discrete quantization $Q$.
* `Papers.arxiv_2306_00608.klDiv_pqProposal_prod_marginals_eq`: Equation (15) first equality
  $\mathrm{KL}(r_Q \Vert P_X \otimes P_Y) = I(Q(X); Y)$.
* `Papers.arxiv_2306_00608.mutualInfo_eq_mutualInfoRV_quant_add_klDiv_pqProposal`: Equations
  (16)–(17) gap identity $I(X; Y) = I(Q(X); Y) + \mathrm{KL}(P \Vert r_Q)$.
* `Papers.arxiv_2306_00608.klDiv_pqProposal_lt_mutualInfo`: Advantage 3 strict gap reduction
  $\mathrm{KL}(P \Vert r_Q) < \mathrm{KL}(P \Vert P_X \otimes P_Y)$ whenever $I(Q(X); Y) > 0$.
* `Papers.arxiv_2306_00608.toReal_mutualInfoRV_quant_eq_integral_log_cond_add_entropy`,
  `Papers.arxiv_2306_00608.pq_classifier_lower_bound`: Equation (15) conditional log-likelihood
  identity $I(Q(X); Y) = \mathbb{E}_P[\log p(Q(X) \mid Y)] + H(Q(X))$, classifier lower bound
  $\mathbb{E}_P[\log s(Y)(Q(X))] + H(Q(X)) \le I(Q(X); Y)$, and exact equality characterization.
* `Papers.arxiv_2306_00608.pqProposal_eq_fiber_mixture`,
  `Papers.arxiv_2306_00608.integral_pqProposal_eq_sum_fiber`: Algorithm 1 conditional batch
  shuffling equivalence expressing $r_Q$ and its expectations as $P(Q(X) = z)$-weighted mixtures
  over fiber-conditioned marginal products.

## Source correspondence

* `sections/mutual_information.tex` (`sec:predictive_quantization`, `eq:quantized_info`, `alg:pq`,
  `tab:generative` PQ row): all declarations in this module.

## Formalization Notes

None.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_00608

section GeneralMeasurable

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace ι]

/-- Pushing the product of marginals $P_X \otimes P_Y$ forward along $Q \times \mathrm{id}$
yields the product of marginals of $(Q \times \mathrm{id})_\# P$. -/
theorem map_prodMap_prod_marginals (P : Measure (α × β)) [IsProbabilityMeasure P]
    {Q : α → ι} (hQ : Measurable Q) :
    (P.fst.prod P.snd).map (Prod.map Q id) =
      (P.map (Prod.map Q id)).fst.prod (P.map (Prod.map Q id)).snd := by
  have hfst : (P.map (Prod.map Q id)).fst = P.fst.map Q := by
    rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst (hQ.prodMap measurable_id),
      Measure.map_map hQ measurable_fst]
    rfl
  have hsnd : (P.map (Prod.map Q id)).snd = P.snd.map id := by
    rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd (hQ.prodMap measurable_id),
      Measure.map_id]
    rfl
  rw [hfst, hsnd, Measure.map_prod_map P.fst P.snd hQ measurable_id]

/-- For a countable discrete quantization space $\iota$, the pushforward joint law
$(Q \times \mathrm{id})_\# P$ is always absolutely continuous with respect to the product of
its marginals $(P_X \otimes P_Y) \circ (Q \times \mathrm{id})^{-1}$. -/
theorem absolutelyContinuous_map_prodMap_of_countable [Countable ι] [MeasurableSingletonClass ι]
    (P : Measure (α × β)) [IsProbabilityMeasure P] {Q : α → ι} (hQ : Measurable Q) :
    P.map (Prod.map Q id) ≪ (P.fst.prod P.snd).map (Prod.map Q id) := by
  rw [map_prodMap_prod_marginals P hQ]
  set μ := P.map (Prod.map Q id)
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 ↦ ?_
  have hdecomp : S = ⋃ z : ι, ({z} : Set ι) ×ˢ {y : β | (z, y) ∈ S} := by
    ext ⟨z, y⟩
    simp
  rw [hdecomp]
  refine measure_iUnion_null fun z ↦ ?_
  set Sz := {y : β | (z, y) ∈ S}
  have hSz : MeasurableSet Sz := hS.preimage (measurable_const.prodMk measurable_id)
  have hsub_prod : ({z} : Set ι) ×ˢ Sz ⊆ S := by
    rintro ⟨z', y'⟩ ⟨hz', hy'⟩
    rw [mem_singleton_iff] at hz'
    subst hz'
    exact hy'
  have hprod0 : μ.fst {z} * μ.snd Sz = 0 := by
    rw [← Measure.prod_prod]
    exact measure_mono_null hsub_prod h0
  rcases mul_eq_zero.mp hprod0 with hfz | hsy
  · rw [Measure.fst, Measure.map_apply measurable_fst (measurableSet_singleton z)] at hfz
    exact measure_mono_null (fun p hp ↦ hp.1) hfz
  · rw [Measure.snd, Measure.map_apply measurable_snd hSz] at hsy
    exact measure_mono_null (fun p hp ↦ hp.2) hsy

/-- When $(Q \times \mathrm{id})_\# P \ll (P_X \otimes P_Y) \circ (Q \times \mathrm{id})^{-1}$,
the Predictive Quantization proposal `pqProposal P Q` is a probability measure. -/
theorem isProbabilityMeasure_pqProposal_of_ac (P : Measure (α × β)) [IsProbabilityMeasure P]
    {Q : α → ι} (hQ : Measurable Q)
    (hac : P.map (Prod.map Q id) ≪ (P.fst.prod P.snd).map (Prod.map Q id)) :
    IsProbabilityMeasure (pqProposal P Q) := by
  refine ⟨?_⟩
  have hf : Measurable (Prod.map Q (id : β → β)) := hQ.prodMap measurable_id
  have hmap : (pqProposal P Q).map (Prod.map Q id) = P.map (Prod.map Q id) := by
    rw [pqProposal_def]
    exact Measure.map_fitLaw_of_absolutelyContinuous hf hac
  calc
    pqProposal P Q univ = ((pqProposal P Q).map (Prod.map Q id)) univ := by
      rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ]
    _ = (P.map (Prod.map Q id)) univ := by rw [hmap]
    _ = 1 := measure_univ

/-- For any discrete quantization $Q : \alpha \to \iota$ into a countable measurable singleton
space, `pqProposal P Q` is a probability measure. -/
theorem isProbabilityMeasure_pqProposal [Countable ι] [MeasurableSingletonClass ι]
    (P : Measure (α × β)) [IsProbabilityMeasure P] {Q : α → ι} (hQ : Measurable Q) :
    IsProbabilityMeasure (pqProposal P Q) :=
  isProbabilityMeasure_pqProposal_of_ac P hQ
    (absolutelyContinuous_map_prodMap_of_countable P hQ)

/-- **Equation (15) (first equality)**: the KL divergence from the Predictive Quantization
proposal $r_Q$ to the product of marginals $P_X \otimes P_Y$ equals the quantized mutual
information $I(Q(X); Y)$. -/
theorem klDiv_pqProposal_prod_marginals_eq (P : Measure (α × β)) [IsProbabilityMeasure P]
    {Q : α → ι} (hQ : Measurable Q)
    (hac : P.map (Prod.map Q id) ≪ (P.fst.prod P.snd).map (Prod.map Q id)) :
    klDiv (pqProposal P Q) (P.fst.prod P.snd) = mutualInfoRV (Q ∘ Prod.fst) Prod.snd P := by
  rw [pqProposal_def, TauCeti.klDiv_fitLaw (hQ.prodMap measurable_id) hac,
    map_prodMap_prod_marginals P hQ, ← mutualInfo_def, ← mutualInfoRV_def]
  rfl

/-- **Equation (15) (first equality, discrete quantization)**: for a countable discrete
quantization space $\iota$, $\mathrm{KL}(r_Q \Vert P_X \otimes P_Y) = I(Q(X); Y)$ holds without
additional absolute continuity hypotheses. -/
theorem klDiv_pqProposal_prod_marginals_eq_of_countable [Countable ι] [MeasurableSingletonClass ι]
    (P : Measure (α × β)) [IsProbabilityMeasure P] {Q : α → ι} (hQ : Measurable Q) :
    klDiv (pqProposal P Q) (P.fst.prod P.snd) = mutualInfoRV (Q ∘ Prod.fst) Prod.snd P :=
  klDiv_pqProposal_prod_marginals_eq P hQ
    (absolutelyContinuous_map_prodMap_of_countable P hQ)

/-- **Equation (15) (variational lower bound identity)**: when $P \ll P_X \otimes P_Y$ and
$I(Q(X); Y) < \infty$, the variational mutual information lower bound $I_{r_Q}(P, r_Q)$ equals
$I(Q(X); Y)$ in $\mathbb{R}$. -/
theorem variationalMILowerBound_pqProposal_eq_toReal (P : Measure (α × β))
    [IsProbabilityMeasure P] {Q : α → ι} (hQ : Measurable Q)
    (hac : P ≪ P.fst.prod P.snd) :
    variationalMILowerBound P (pqProposal P Q) =
      (mutualInfoRV (Q ∘ Prod.fst) Prod.snd P).toReal := by
  have hf : Measurable (Prod.map Q (id : β → β)) := hQ.prodMap measurable_id
  set P₀ := P.fst.prod P.snd
  set μ := P.map (Prod.map Q id)
  have hmap_ac : μ ≪ P₀.map (Prod.map Q id) := hac.map hf
  have hrn : (pqProposal P Q).rnDeriv P₀ =ᵐ[P₀] fun z ↦ μ.rnDeriv (P₀.map (Prod.map Q id))
      (Prod.map Q id z) := by
    rw [pqProposal_def]
    exact Measure.rnDeriv_fitLaw hf
  have hllr_ae : llr (pqProposal P Q) P₀ =ᵐ[P] fun z ↦
      llr μ (P₀.map (Prod.map Q id)) (Prod.map Q id z) := by
    filter_upwards [hac.ae_eq hrn] with z hz
    simp only [llr_def, hz]
  have hkl_eq : klDiv μ (P₀.map (Prod.map Q id)) = mutualInfoRV (Q ∘ Prod.fst) Prod.snd P := by
    dsimp only [μ, P₀]
    rw [map_prodMap_prod_marginals P hQ, ← mutualInfo_def, ← mutualInfoRV_def]
    rfl
  rw [variationalMILowerBound_def, integral_congr_ae hllr_ae,
    ← integral_map hf.aemeasurable (stronglyMeasurable_llr _ _).aestronglyMeasurable,
    ← toReal_klDiv_of_measure_eq hmap_ac (by simp [μ, P₀]), hkl_eq]

/-- **Equations (16)–(17) (PQ variational gap identity)**: the mutual information $I(X; Y)$
splits additively into the quantized mutual information $I(Q(X); Y)$ and the KL divergence
$\mathrm{KL}(P \Vert r_Q)$. -/
theorem mutualInfo_eq_mutualInfoRV_quant_add_klDiv_pqProposal (P : Measure (α × β))
    [IsProbabilityMeasure P] {Q : α → ι} (hQ : Measurable Q) :
    mutualInfo P = mutualInfoRV (Q ∘ Prod.fst) Prod.snd P + klDiv P (pqProposal P Q) := by
  rw [mutualInfo_def, pqProposal_def,
    TauCeti.klDiv_eq_klDiv_map_add_klDiv_fitLaw (hQ.prodMap measurable_id) rfl,
    map_prodMap_prod_marginals P hQ, ← mutualInfo_def, ← mutualInfoRV_def]
  rfl

/-- Real-valued form of Equations (16)–(17): when $I(X; Y) < \infty$,
$\mathrm{KL}(P \Vert r_Q) = I(X; Y) - I(Q(X); Y)$. -/
theorem toReal_klDiv_pqProposal_eq_sub (P : Measure (α × β)) [IsProbabilityMeasure P]
    {Q : α → ι} (hQ : Measurable Q) (hfin : mutualInfo P ≠ ∞) :
    (klDiv P (pqProposal P Q)).toReal =
      (mutualInfo P).toReal - (mutualInfoRV (Q ∘ Prod.fst) Prod.snd P).toReal := by
  have hsum := mutualInfo_eq_mutualInfoRV_quant_add_klDiv_pqProposal P hQ
  have h1 : mutualInfoRV (Q ∘ Prod.fst) Prod.snd P ≠ ∞ := by
    intro htop
    rw [htop, top_add] at hsum
    exact hfin hsum
  have h2 : klDiv P (pqProposal P Q) ≠ ∞ := by
    intro htop
    rw [htop, add_top] at hsum
    exact hfin hsum
  have hreal : (mutualInfo P).toReal =
      (mutualInfoRV (Q ∘ Prod.fst) Prod.snd P).toReal + (klDiv P (pqProposal P Q)).toReal := by
    rw [hsum, ENNReal.toReal_add h1 h2]
  linarith

/-- Non-strict gap reduction: for any measurable quantizer $Q$,
$\mathrm{KL}(P \Vert r_Q) \le \mathrm{KL}(P \Vert P_X \otimes P_Y)$. -/
theorem klDiv_pqProposal_le_mutualInfo (P : Measure (α × β)) [IsProbabilityMeasure P]
    {Q : α → ι} (hQ : Measurable Q) :
    klDiv P (pqProposal P Q) ≤ klDiv P (P.fst.prod P.snd) := by
  rw [← mutualInfo_def, mutualInfo_eq_mutualInfoRV_quant_add_klDiv_pqProposal P hQ]
  exact le_add_self

/-- **Advantage 3 (strict variational gap reduction, line 174)**: whenever $I(X; Y) < \infty$
and $I(Q(X); Y) > 0$, the Predictive Quantization proposal $r_Q$ lies strictly closer to $P$
in KL divergence than the product of marginals $P_X \otimes P_Y$. -/
theorem klDiv_pqProposal_lt_mutualInfo (P : Measure (α × β)) [IsProbabilityMeasure P]
    {Q : α → ι} (hQ : Measurable Q) (hfin : mutualInfo P ≠ ∞)
    (hpos : 0 < mutualInfoRV (Q ∘ Prod.fst) Prod.snd P) :
    klDiv P (pqProposal P Q) < klDiv P (P.fst.prod P.snd) := by
  have hsum := mutualInfo_eq_mutualInfoRV_quant_add_klDiv_pqProposal P hQ
  have hkl_fin : klDiv P (pqProposal P Q) ≠ ∞ := by
    intro htop
    rw [htop, add_top] at hsum
    exact hfin hsum
  rw [← mutualInfo_def, hsum]
  simpa using ENNReal.add_lt_add_right hkl_fin hpos

/-- Real-valued strict gap reduction: under $I(X; Y) < \infty$ and $I(Q(X); Y) > 0$,
$\mathrm{KL}(P \Vert r_Q) < \mathrm{KL}(P \Vert P_X \otimes P_Y)$ in $\mathbb{R}$. -/
theorem toReal_klDiv_pqProposal_lt (P : Measure (α × β)) [IsProbabilityMeasure P]
    {Q : α → ι} (hQ : Measurable Q) (hfin : mutualInfo P ≠ ∞)
    (hpos : 0 < mutualInfoRV (Q ∘ Prod.fst) Prod.snd P) :
    (klDiv P (pqProposal P Q)).toReal < (klDiv P (P.fst.prod P.snd)).toReal := by
  have htop : klDiv P (P.fst.prod P.snd) ≠ ∞ := by rwa [← mutualInfo_def]
  exact ENNReal.toReal_strict_mono htop (klDiv_pqProposal_lt_mutualInfo P hQ hfin hpos)

end GeneralMeasurable

section ClassifierBound

variable {α β ι : Type*} [MeasurableSpace α]
  [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

private lemma gibbs_term_le_and_eq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p - q ≤ p * Real.log (p / q) ∧ (p - q = p * Real.log (p / q) ↔ p = q) := by
  rcases eq_or_lt_of_le hp with hp0 | hp_pos
  · subst hp0
    refine ⟨by linarith, ⟨fun h ↦ by linarith, fun h ↦ by simp [← h]⟩⟩
  · have hpos : 0 < q / p := div_pos hq hp_pos
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hmul : p * Real.log (q / p) ≤ q - p := by
      have h1 := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have h2 : p * (q / p - 1) = q - p := by field_simp [hp_pos.ne']
      linarith
    have hlog_inv : Real.log (p / q) = -Real.log (q / p) := by
      rw [← Real.log_inv (q / p), inv_div]
    have hneg : p * Real.log (p / q) = -(p * Real.log (q / p)) := by
      rw [hlog_inv]
      ring
    refine ⟨by linarith, ⟨fun heq ↦ ?_, fun h ↦ by subst h; simp⟩⟩
    by_contra hne
    have hne1 : q / p ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hp_pos.ne').mp h1).symm
    have hlt := Real.log_lt_sub_one_of_pos hpos hne1
    have hmul_lt : p * Real.log (q / p) < q - p := by
      have h1 := mul_lt_mul_of_pos_left hlt hp_pos
      have h2 : p * (q / p - 1) = q - p := by field_simp [hp_pos.ne']
      linarith
    linarith

omit [Finite β] in
/-- **Equation (15) (entropy decomposition)**: on finite discrete spaces,
$I(Q(X); Y) = H(Q(X)) - H(Q(X) \mid Y)$. -/
theorem toReal_mutualInfoRV_quant_eq_sub_condEntropy [Fintype β] (P : Measure (α × β))
    [IsProbabilityMeasure P] {Q : α → ι} (hQ : Measurable Q) :
    (mutualInfoRV (Q ∘ Prod.fst) Prod.snd P).toReal =
      shannonEntropyRVReal (Q ∘ Prod.fst) P - condEntropyRVReal (Q ∘ Prod.fst) Prod.snd P :=
  toReal_mutualInfoRV_eq_sub_condEntropyRVReal
    (hQ.comp measurable_fst).aemeasurable measurable_snd.aemeasurable

omit [Finite β] in
private lemma integral_quant_pair_eq_sum [Fintype β] (P : Measure (α × β))
    [IsProbabilityMeasure P] {Q : α → ι} (hQ : Measurable Q) (g : ι → β → ℝ) :
    ∫ p, g (Q p.1) p.2 ∂P =
      ∑ y : β, ∑ z : ι, (P.map (Prod.map Q id)).real {(z, y)} * g z y := by
  have hf : Measurable (Prod.map Q (id : β → β)) := hQ.prodMap measurable_id
  set μ := P.map (Prod.map Q id)
  have hmap_int : ∫ w : ι × β, g w.1 w.2 ∂μ = ∫ p, g (Q p.1) p.2 ∂P :=
    integral_map hf.aemeasurable (Integrable.of_finite (μ := μ)).aestronglyMeasurable
  rw [← hmap_int, integral_fintype Integrable.of_finite, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  simp [smul_eq_mul]

omit [Finite β] in
private lemma toReal_mutualInfoRV_quant_eq_sum [Fintype β] (P : Measure (α × β))
    [IsProbabilityMeasure P] {Q : α → ι} (hQ : Measurable Q) :
    (mutualInfoRV (Q ∘ Prod.fst) Prod.snd P).toReal =
      shannonEntropyRVReal (Q ∘ Prod.fst) P -
        ∑ y : β, ∑ z : ι, (P.map (Prod.map Q id)).real {(z, y)} *
          Real.log (P.snd.real {y} / (P.map (Prod.map Q id)).real {(z, y)}) := by
  set μ := P.map (Prod.map Q id)
  have hsnd_eq : μ.snd = P.snd := by
    rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd (hQ.prodMap measurable_id)]
    rfl
  rw [toReal_mutualInfoRV_quant_eq_sub_condEntropy P hQ, condEntropyRVReal_def]
  have hcond_eq : condEntropyReal (P.map fun p ↦ ((Q ∘ Prod.fst) p, Prod.snd p)) =
      condEntropyReal μ := rfl
  rw [hcond_eq, condEntropyReal_def, hsnd_eq]

omit [Finite β] [Fintype ι] [MeasurableSingletonClass ι] in
private lemma quant_real_singleton_eq_zero_of_snd_eq_zero (P : Measure (α × β))
    [IsProbabilityMeasure P] {Q : α → ι} (hQ : Measurable Q) {y : β}
    (hy : P.snd.real {y} = 0) (z : ι) :
    (P.map (Prod.map Q id)).real {(z, y)} = 0 := by
  have hf : Measurable (Prod.map Q (id : β → β)) := hQ.prodMap measurable_id
  have hsnd_eq : (P.map (Prod.map Q id)).snd = P.snd := by
    rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd hf]
    rfl
  refine le_antisymm ?_ measureReal_nonneg
  rw [← hy, ← hsnd_eq, Measure.snd, Measure.real, Measure.real,
    Measure.map_apply measurable_snd (measurableSet_singleton y)]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun w hw ↦ by simp at hw; simp [hw])

omit [Finite β] in
private lemma sum_quant_real_singleton_eq_snd (P : Measure (α × β))
    [IsProbabilityMeasure P] {Q : α → ι} (hQ : Measurable Q) (y : β) :
    ∑ z : ι, (P.map (Prod.map Q id)).real {(z, y)} = P.snd.real {y} := by
  have hf : Measurable (Prod.map Q (id : β → β)) := hQ.prodMap measurable_id
  have hsnd_eq : (P.map (Prod.map Q id)).snd = P.snd := by
    rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd hf]
    rfl
  rw [← hsnd_eq, Measure.snd, Measure.real,
    Measure.map_apply measurable_snd (measurableSet_singleton y)]
  have hpre : (Prod.snd ⁻¹' ({y} : Set β)) = ⋃ z : ι, ({(z, y)} : Set (ι × β)) := by
    ext ⟨z', y'⟩
    simp [eq_comm]
  rw [hpre, measure_iUnion (fun i j hij ↦ by simp [hij])
    (fun _ ↦ measurableSet_singleton _), tsum_fintype,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  rfl

omit [Finite β] [MeasurableSingletonClass β] [Fintype ι] [MeasurableSingletonClass ι] in
private lemma classifier_kl_term_eq (P : Measure (α × β))
    (Q : α → ι) (s : β → ι → ℝ)
    (hs_pos : ∀ y z, 0 < s y z) {y : β} (hy_pos : 0 < P.snd.real {y}) (z : ι) :
    (P.map (Prod.map Q id)).real {(z, y)} *
        (-Real.log (P.snd.real {y} / (P.map (Prod.map Q id)).real {(z, y)})) -
      (P.map (Prod.map Q id)).real {(z, y)} * Real.log (s y z) =
    P.snd.real {y} * (((P.map (Prod.map Q id)).real {(z, y)} / P.snd.real {y}) *
      Real.log (((P.map (Prod.map Q id)).real {(z, y)} / P.snd.real {y}) / s y z)) := by
  set μ := P.map (Prod.map Q id)
  by_cases hzy : μ.real {(z, y)} = 0
  · simp [hzy]
  · have hzy_pos : 0 < μ.real {(z, y)} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hzy)
    rw [← Real.log_inv (P.snd.real {y} / μ.real {(z, y)}), inv_div,
      Real.log_div (div_pos hzy_pos hy_pos).ne' (hs_pos y z).ne']
    field_simp [hy_pos.ne']

/-- **Equation (15) (second equality, conditional log-likelihood + marginal entropy)**: on finite
discrete spaces, $I(Q(X); Y) = \mathbb{E}_P[\log p(Q(X) \mid Y)] + H(Q(X))$, where
$p(\bar{x} \mid y) = P(Q(X) = \bar{x}, Y = y) / P(Y = y)$. -/
theorem toReal_mutualInfoRV_quant_eq_integral_log_cond_add_entropy
    (P : Measure (α × β)) [IsProbabilityMeasure P]
    {Q : α → ι} (hQ : Measurable Q) :
    (mutualInfoRV (Q ∘ Prod.fst) Prod.snd P).toReal =
      ∫ p, Real.log ((P.map (Prod.map Q id)).real {(Q p.1, p.2)} / P.snd.real {p.2}) ∂P +
        shannonEntropyRVReal (Q ∘ Prod.fst) P := by
  let _ : Fintype β := Fintype.ofFinite β
  set μ := P.map (Prod.map Q id)
  rw [toReal_mutualInfoRV_quant_eq_sum P hQ,
    integral_quant_pair_eq_sum P hQ fun z y ↦ Real.log (μ.real {(z, y)} / P.snd.real {y})]
  have hneg : -∑ y : β, ∑ z : ι, μ.real {(z, y)} * Real.log (P.snd.real {y} / μ.real {(z, y)}) =
      ∑ y : β, ∑ z : ι, μ.real {(z, y)} * Real.log (μ.real {(z, y)} / P.snd.real {y}) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hzy : μ.real {(z, y)} = 0
    · simp [hzy]
    · have hy : P.snd.real {y} ≠ 0 := fun hy0 ↦
        hzy (quant_real_singleton_eq_zero_of_snd_eq_zero P hQ hy0 z)
      rw [← mul_neg, ← Real.log_inv, inv_div]
  linarith

/-- **Equation (15) (variational classifier lower bound)**: for any normalized positive
classifier $s : \beta \to \iota \to \mathbb{R}$ approximating $p(\bar{x} \mid y)$,
$\mathbb{E}_P[\log s(Y)(Q(X))] + H(Q(X)) \le I(Q(X); Y)$. -/
theorem pq_classifier_lower_bound (P : Measure (α × β)) [IsProbabilityMeasure P]
    {Q : α → ι} (hQ : Measurable Q) (s : β → ι → ℝ)
    (hs_pos : ∀ y z, 0 < s y z) (hs_sum : ∀ y, ∑ z : ι, s y z = 1) :
    ∫ p, Real.log (s p.2 (Q p.1)) ∂P + shannonEntropyRVReal (Q ∘ Prod.fst) P ≤
      (mutualInfoRV (Q ∘ Prod.fst) Prod.snd P).toReal := by
  let _ : Fintype β := Fintype.ofFinite β
  set μ := P.map (Prod.map Q id)
  rw [toReal_mutualInfoRV_quant_eq_sum P hQ,
    integral_quant_pair_eq_sum P hQ fun z y ↦ Real.log (s y z)]
  suffices hdiff : 0 ≤ ∑ y : β, ∑ z : ι,
      (μ.real {(z, y)} * (-Real.log (P.snd.real {y} / μ.real {(z, y)})) -
        μ.real {(z, y)} * Real.log (s y z)) by
    simp only [Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib] at hdiff
    linarith
  refine Finset.sum_nonneg fun y _ ↦ ?_
  by_cases hy : P.snd.real {y} = 0
  · have h0 : ∑ z : ι, (μ.real {(z, y)} * (-Real.log (P.snd.real {y} / μ.real {(z, y)})) -
        μ.real {(z, y)} * Real.log (s y z)) = 0 :=
      Finset.sum_eq_zero fun z _ ↦ by
        have hzy : μ.real {(z, y)} = 0 :=
          quant_real_singleton_eq_zero_of_snd_eq_zero P hQ hy z
        simp [hzy]
    linarith
  · have hy_pos : 0 < P.snd.real {y} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hy)
    dsimp only [μ]
    simp_rw [classifier_kl_term_eq P Q s hs_pos hy_pos, ← Finset.mul_sum]
    refine mul_nonneg hy_pos.le ?_
    have hgibbs : ∑ z : ι, ((P.map (Prod.map Q id)).real {(z, y)} / P.snd.real {y} - s y z) ≤
        ∑ z : ι, ((P.map (Prod.map Q id)).real {(z, y)} / P.snd.real {y}) *
          Real.log (((P.map (Prod.map Q id)).real {(z, y)} / P.snd.real {y}) / s y z) :=
      Finset.sum_le_sum fun z _ ↦
        (gibbs_term_le_and_eq (div_nonneg measureReal_nonneg hy_pos.le) (hs_pos y z)).1
    have hzero : ∑ z : ι,
        ((P.map (Prod.map Q id)).real {(z, y)} / P.snd.real {y} - s y z) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, sum_quant_real_singleton_eq_snd P hQ y,
        div_self hy_pos.ne', hs_sum y, sub_self]
    linarith

/-- **Equation (15) (classifier tightness characterization)**: equality holds in
`pq_classifier_lower_bound` if and only if $s(y)(z) = P(Q(X) = z, Y = y) / P(Y = y)$ for every
pair $(z, y)$ with positive joint probability. -/
theorem pq_classifier_lower_bound_eq_iff (P : Measure (α × β)) [IsProbabilityMeasure P]
    {Q : α → ι} (hQ : Measurable Q) (s : β → ι → ℝ)
    (hs_pos : ∀ y z, 0 < s y z) (hs_sum : ∀ y, ∑ z : ι, s y z = 1) :
    (∫ p, Real.log (s p.2 (Q p.1)) ∂P + shannonEntropyRVReal (Q ∘ Prod.fst) P =
      (mutualInfoRV (Q ∘ Prod.fst) Prod.snd P).toReal) ↔
      ∀ (y : β) (z : ι), (P.map (Prod.map Q id)).real {(z, y)} ≠ 0 →
        s y z = (P.map (Prod.map Q id)).real {(z, y)} / P.snd.real {y} := by
  let _ : Fintype β := Fintype.ofFinite β
  set μ := P.map (Prod.map Q id)
  rw [toReal_mutualInfoRV_quant_eq_sum P hQ,
    integral_quant_pair_eq_sum P hQ fun z y ↦ Real.log (s y z)]
  have hrew : (∑ y : β, ∑ z : ι, μ.real {(z, y)} * Real.log (s y z) +
      shannonEntropyRVReal (Q ∘ Prod.fst) P =
      shannonEntropyRVReal (Q ∘ Prod.fst) P -
        ∑ y : β, ∑ z : ι, μ.real {(z, y)} * Real.log (P.snd.real {y} / μ.real {(z, y)})) ↔
      (∑ y : β, ∑ z : ι,
        (μ.real {(z, y)} * (-Real.log (P.snd.real {y} / μ.real {(z, y)})) -
          μ.real {(z, y)} * Real.log (s y z)) = 0) := by
    simp only [Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
    constructor <;> intro h <;> linarith
  rw [hrew]
  have houter_nonneg : ∀ y ∈ (Finset.univ : Finset β),
      0 ≤ ∑ z : ι, (μ.real {(z, y)} * (-Real.log (P.snd.real {y} / μ.real {(z, y)})) -
        μ.real {(z, y)} * Real.log (s y z)) := by
    intro y _
    by_cases hy : P.snd.real {y} = 0
    · have h0 : ∑ z : ι, (μ.real {(z, y)} * (-Real.log (P.snd.real {y} / μ.real {(z, y)})) -
          μ.real {(z, y)} * Real.log (s y z)) = 0 :=
        Finset.sum_eq_zero fun z _ ↦ by
          have hzy : μ.real {(z, y)} = 0 :=
            quant_real_singleton_eq_zero_of_snd_eq_zero P hQ hy z
          simp [hzy]
      linarith
    · have hy_pos : 0 < P.snd.real {y} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hy)
      dsimp only [μ]
      simp_rw [classifier_kl_term_eq P Q s hs_pos hy_pos, ← Finset.mul_sum]
      refine mul_nonneg hy_pos.le ?_
      have hgibbs : ∑ z : ι, ((P.map (Prod.map Q id)).real {(z, y)} / P.snd.real {y} - s y z) ≤
          ∑ z : ι, ((P.map (Prod.map Q id)).real {(z, y)} / P.snd.real {y}) *
            Real.log (((P.map (Prod.map Q id)).real {(z, y)} / P.snd.real {y}) / s y z) :=
        Finset.sum_le_sum fun z _ ↦
          (gibbs_term_le_and_eq (div_nonneg measureReal_nonneg hy_pos.le) (hs_pos y z)).1
      have hzero : ∑ z : ι,
          ((P.map (Prod.map Q id)).real {(z, y)} / P.snd.real {y} - s y z) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, sum_quant_real_singleton_eq_snd P hQ y,
          div_self hy_pos.ne', hs_sum y, sub_self]
      linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg houter_nonneg]
  constructor
  · intro h y z hzy
    have hy : P.snd.real {y} ≠ 0 := fun hy0 ↦
      hzy (quant_real_singleton_eq_zero_of_snd_eq_zero P hQ hy0 z)
    have hy_pos : 0 < P.snd.real {y} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hy)
    have hsum0 := h y (Finset.mem_univ y)
    dsimp only [μ] at hsum0
    simp_rw [classifier_kl_term_eq P Q s hs_pos hy_pos, ← Finset.mul_sum] at hsum0
    have hinner0 : ∑ z' : ι, ((P.map (Prod.map Q id)).real {(z', y)} / P.snd.real {y}) *
        Real.log (((P.map (Prod.map Q id)).real {(z', y)} / P.snd.real {y}) / s y z') = 0 :=
      (mul_eq_zero.mp hsum0).resolve_left hy_pos.ne'
    have hshift : ∑ z' : ι, (((P.map (Prod.map Q id)).real {(z', y)} / P.snd.real {y}) *
        Real.log (((P.map (Prod.map Q id)).real {(z', y)} / P.snd.real {y}) / s y z') -
        ((P.map (Prod.map Q id)).real {(z', y)} / P.snd.real {y} - s y z')) = 0 := by
      rw [Finset.sum_sub_distrib, hinner0, Finset.sum_sub_distrib, ← Finset.sum_div,
        sum_quant_real_singleton_eq_snd P hQ y, div_self hy_pos.ne', hs_sum y]
      ring
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun z' _ ↦ sub_nonneg.mpr
      (gibbs_term_le_and_eq (div_nonneg measureReal_nonneg hy_pos.le) (hs_pos y z')).1).mp hshift
    have hz_eq := sub_eq_zero.mp (hall z (Finset.mem_univ z))
    exact ((gibbs_term_le_and_eq (div_nonneg measureReal_nonneg hy_pos.le)
      (hs_pos y z)).2.mp hz_eq.symm).symm
  · intro h y _
    by_cases hy : P.snd.real {y} = 0
    · exact Finset.sum_eq_zero fun z _ ↦ by
        have hzy : μ.real {(z, y)} = 0 :=
          quant_real_singleton_eq_zero_of_snd_eq_zero P hQ hy z
        simp [hzy]
    · have hy_pos : 0 < P.snd.real {y} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hy)
      have h_all_ne : ∀ z : ι, μ.real {(z, y)} ≠ 0 := by
        intro z₀ hz₀
        have hsum_pos : ∑ z : ι, s y z =
            ∑ z ∈ Finset.univ.filter (fun z ↦ μ.real {(z, y)} ≠ 0), s y z +
            ∑ z ∈ Finset.univ.filter (fun z ↦ ¬ μ.real {(z, y)} ≠ 0), s y z :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        have hpart1 : ∑ z ∈ Finset.univ.filter (fun z ↦ μ.real {(z, y)} ≠ 0), s y z = 1 := by
          have hcongr : ∑ z ∈ Finset.univ.filter (fun z ↦ μ.real {(z, y)} ≠ 0), s y z =
              ∑ z ∈ Finset.univ.filter (fun z ↦ μ.real {(z, y)} ≠ 0),
                μ.real {(z, y)} / P.snd.real {y} :=
            Finset.sum_congr rfl fun z hz ↦ h y z (Finset.mem_filter.mp hz).2
          have hfull : ∑ z : ι, μ.real {(z, y)} / P.snd.real {y} =
              ∑ z ∈ Finset.univ.filter (fun z ↦ μ.real {(z, y)} ≠ 0),
                μ.real {(z, y)} / P.snd.real {y} := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun z _ hnot ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
            simp [hnot]
          rw [hcongr, ← hfull, ← Finset.sum_div, sum_quant_real_singleton_eq_snd P hQ y,
            div_self hy_pos.ne']
        have hpart2_pos :
            0 < ∑ z ∈ Finset.univ.filter (fun z ↦ ¬ μ.real {(z, y)} ≠ 0), s y z :=
          Finset.sum_pos (fun z _ ↦ hs_pos y z)
            ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, not_not.mpr hz₀⟩⟩
        linarith [hs_sum y]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      rw [h y z (h_all_ne z), ← Real.log_inv (P.snd.real {y} / μ.real {(z, y)}), inv_div]
      ring

/-- **Table 2 (`tab:generative`) PQ row bound**: under $P \ll P_X \otimes P_Y$, the PQ
variational objective $\mathbb{E}_P[\log s(Y)(Q(X))] + H(Q(X))$ is a valid lower bound on
$I_{r_Q}(P, r_Q)$. -/
theorem pq_classifier_le_variationalMILowerBound (P : Measure (α × β)) [IsProbabilityMeasure P]
    {Q : α → ι} (hQ : Measurable Q) (hac : P ≪ P.fst.prod P.snd) (s : β → ι → ℝ)
    (hs_pos : ∀ y z, 0 < s y z) (hs_sum : ∀ y, ∑ z : ι, s y z = 1) :
    ∫ p, Real.log (s p.2 (Q p.1)) ∂P + shannonEntropyRVReal (Q ∘ Prod.fst) P ≤
      variationalMILowerBound P (pqProposal P Q) := by
  rw [variationalMILowerBound_pqProposal_eq_toReal P hQ hac]
  exact pq_classifier_lower_bound P hQ s hs_pos hs_sum

end ClassifierBound

section FiberDef

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The **fiber-conditioned joint measure** $P(\cdot \mid Q(X) = z)$ obtained by restricting
$P$ to $\{p \in \alpha \times \beta \mid Q(p_1) = z\}$ and normalizing by $P(Q(X) = z)^{-1}$. -/
noncomputable def condFiber (P : Measure (α × β)) (Q : α → ι) (z : ι) : Measure (α × β) :=
  (P {p : α × β | Q p.1 = z})⁻¹ • P.restrict {p : α × β | Q p.1 = z}

/-- Definitional unfolding of `condFiber`. -/
theorem condFiber_def (P : Measure (α × β)) (Q : α → ι) (z : ι) :
    condFiber P Q z = (P {p : α × β | Q p.1 = z})⁻¹ • P.restrict {p : α × β | Q p.1 = z} := by
  rw [condFiber]

/-- Whenever the fiber $\{p \mid Q(p_1) = z\}$ has nonzero probability, `condFiber P Q z` is a
probability measure. -/
theorem isProbabilityMeasure_condFiber (P : Measure (α × β)) [IsProbabilityMeasure P]
    (Q : α → ι) (z : ι) (hz : P {p : α × β | Q p.1 = z} ≠ 0) :
    IsProbabilityMeasure (condFiber P Q z) := by
  refine ⟨?_⟩
  rw [condFiber_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel hz (measure_ne_top P _)]

end FiberDef

section FiberMixture

variable {α β ι : Type*}
  [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- **Algorithm 1 (`alg:pq`) conditional batch shuffling equivalence**: on discrete spaces,
`pqProposal P Q` equals the mixture over quantized values $z \in \iota$ with weights
$P(Q(X) = z)$ of the independent products $(P_{X \mid Q(X)=z}) \otimes (P_{Y \mid Q(X)=z})$ of
the fiber-conditioned marginals. -/
theorem pqProposal_eq_fiber_mixture (P : Measure (α × β)) [IsProbabilityMeasure P]
    {Q : α → ι} (hQ : Measurable Q) :
    pqProposal P Q =
      ∑ z : ι, ENNReal.ofReal (P.real {p : α × β | Q p.1 = z}) •
        ((condFiber P Q z).fst.prod (condFiber P Q z).snd) := by
  refine Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
  have hf : Measurable (Prod.map Q (id : β → β)) := hQ.prodMap measurable_id
  have hmap_pair : ∀ z : ι, (P.map (Prod.map Q id)) {(z, y)} =
      (P.restrict {p : α × β | Q p.1 = z}).snd {y} := fun z ↦ by
    rw [Measure.map_apply hf (measurableSet_singleton (z, y)),
      Measure.snd, Measure.map_apply measurable_snd (measurableSet_singleton y),
      Measure.restrict_apply (measurable_snd (measurableSet_singleton y))]
    congr 1
    ext p
    simp [Prod.map, Prod.ext_iff, and_comm]
  have hmap_fst : ∀ z : ι, (P.map (Prod.map Q id)).fst {z} = P {p : α × β | Q p.1 = z} := fun z ↦ by
    rw [Measure.fst, Measure.map_map measurable_fst hf]
    exact Measure.map_apply (hQ.comp measurable_fst) (measurableSet_singleton z)
  have hmap_snd : (P.map (Prod.map Q id)).snd {y} = P.snd {y} := by
    rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd hf]
    rfl
  have hprod_eq : ((P.map (Prod.map Q id)).fst.prod (P.map (Prod.map Q id)).snd) {(Q x, y)} =
      (P.map (Prod.map Q id)).fst {Q x} * (P.map (Prod.map Q id)).snd {y} := by
    rw [show ({(Q x, y)} : Set (ι × β)) = {Q x} ×ˢ {y} from singleton_prod_singleton.symm,
      Measure.prod_prod]
  have hlhs : pqProposal P Q {(x, y)} =
      ((P.restrict {p : α × β | Q p.1 = Q x}).snd {y} /
        (P {p : α × β | Q p.1 = Q x} * P.snd {y})) * (P.fst {x} * P.snd {y}) := by
    rw [pqProposal_def, Measure.fitLaw_apply_singleton hf (x, y),
      map_prodMap_prod_marginals P hQ,
      show Prod.map Q (id : β → β) (x, y) = (Q x, y) from rfl,
      hprod_eq,
      show ({(x, y)} : Set (α × β)) = {x} ×ˢ {y} from singleton_prod_singleton.symm,
      Measure.prod_prod, hmap_pair (Q x), hmap_fst (Q x), hmap_snd]
  have hrhs : (∑ z : ι, ENNReal.ofReal (P.real {p : α × β | Q p.1 = z}) •
      ((condFiber P Q z).fst.prod (condFiber P Q z).snd)) {(x, y)} =
      ENNReal.ofReal (P.real {p : α × β | Q p.1 = Q x}) *
        ((condFiber P Q (Q x)).fst {x} * (condFiber P Q (Q x)).snd {y}) := by
    rw [← Measure.sum_fintype, Measure.sum_apply (μ := fun z : ι ↦
      ENNReal.ofReal (P.real {p : α × β | Q p.1 = z}) •
        ((condFiber P Q z).fst.prod (condFiber P Q z).snd)) (measurableSet_singleton (x, y)),
      tsum_fintype, show ({(x, y)} : Set (α × β)) = {x} ×ˢ {y} from singleton_prod_singleton.symm]
    refine (Finset.sum_eq_single (Q x) (fun z _ hne ↦ ?_)
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)).trans ?_
    · rw [smul_apply, smul_eq_mul, Measure.prod_prod, condFiber_def,
        Measure.fst, Measure.map_smul, smul_apply, smul_eq_mul,
        Measure.map_apply measurable_fst (measurableSet_singleton x),
        Measure.restrict_apply (measurable_fst (measurableSet_singleton x))]
      · have hemp : (Prod.fst ⁻¹' ({x} : Set α)) ∩ {p : α × β | Q p.1 = z} = ∅ := by
          ext p
          simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
            mem_empty_iff_false, iff_false, not_and]
          intro hpx hQz
          exact hne (hQz.symm.trans (congrArg Q hpx))
        rw [hemp, measure_empty, mul_zero, zero_mul, mul_zero]
      · exact measurable_fst.aemeasurable
    · rw [smul_apply, smul_eq_mul, Measure.prod_prod]
  rw [hlhs, hrhs]
  set F := {p : α × β | Q p.1 = Q x}
  have hofReal : ENNReal.ofReal (P.real F) = P F := ENNReal.ofReal_toReal (measure_ne_top P F)
  have hcf_fst : (condFiber P Q (Q x)).fst {x} = (P F)⁻¹ * P.fst {x} := by
    rw [condFiber_def, Measure.fst, Measure.map_smul, smul_apply, smul_eq_mul,
      Measure.map_apply measurable_fst (measurableSet_singleton x),
      Measure.restrict_apply (measurable_fst (measurableSet_singleton x)), Measure.fst,
      Measure.map_apply measurable_fst (measurableSet_singleton x)]
    · congr 2
      ext p
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
        and_iff_left_iff_imp]
      intro hpx
      exact congrArg Q hpx
    · exact measurable_fst.aemeasurable
  have hcf_snd : (condFiber P Q (Q x)).snd {y} = (P F)⁻¹ * (P.restrict F).snd {y} := by
    rw [condFiber_def, Measure.snd, Measure.map_smul, smul_apply, smul_eq_mul]
    · rfl
    · exact measurable_snd.aemeasurable
  rw [hofReal, hcf_fst, hcf_snd]
  by_cases hF0 : P F = 0
  · have hfy0 : (P.restrict F).snd {y} = 0 := by
      refine le_antisymm ?_ zero_le
      rw [← hF0, Measure.snd, Measure.map_apply measurable_snd (measurableSet_singleton y),
        Measure.restrict_apply (measurable_snd (measurableSet_singleton y))]
      exact measure_mono inter_subset_right
    simp [hF0, hfy0]
  · by_cases hy0 : P.snd {y} = 0
    · have hfy0 : (P.restrict F).snd {y} = 0 := by
        refine le_antisymm ?_ zero_le
        rw [Measure.snd, Measure.map_apply measurable_snd (measurableSet_singleton y),
          Measure.restrict_apply (measurable_snd (measurableSet_singleton y))]
        rw [Measure.snd, Measure.map_apply measurable_snd (measurableSet_singleton y)] at hy0
        rw [← hy0]
        exact measure_mono inter_subset_left
      simp [hy0, hfy0]
    · have hFtop : P F ≠ ∞ := measure_ne_top P F
      have hytop : P.snd {y} ≠ ∞ := measure_ne_top P.snd {y}
      rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hF0) (Or.inl hFtop)]
      calc
        ((P F)⁻¹ * (P.snd {y})⁻¹ * (P.restrict F).snd {y}) * (P.fst {x} * P.snd {y}) =
            ((P F)⁻¹ * P.fst {x}) * ((P.restrict F).snd {y} * ((P.snd {y})⁻¹ * P.snd {y})) := by
          ring
        _ = ((P F)⁻¹ * P.fst {x}) * ((P.restrict F).snd {y} * 1) := by
          rw [ENNReal.inv_mul_cancel hy0 hytop]
        _ = P F * (((P F)⁻¹ * P.fst {x}) * ((P F)⁻¹ * (P.restrict F).snd {y})) := by
          calc
            ((P F)⁻¹ * P.fst {x}) * ((P.restrict F).snd {y} * 1) =
                (P F * (P F)⁻¹) * (((P F)⁻¹ * P.fst {x}) * (P.restrict F).snd {y}) := by
              rw [ENNReal.mul_inv_cancel hF0 hFtop, one_mul, mul_one]
            _ = P F * (((P F)⁻¹ * P.fst {x}) * ((P F)⁻¹ * (P.restrict F).snd {y})) := by
              ring

/-- **Algorithm 1 (`alg:pq`) unbiased expectation identity**: on discrete spaces, integrating any
$r_Q$-integrable test function $h$ against `pqProposal P Q` equals the $P(Q(X) = z)$-weighted sum
of fiber-wise expectations over independent products
$(P_{X \mid Q(X)=z}) \otimes (P_{Y \mid Q(X)=z})$. -/
theorem integral_pqProposal_eq_sum_fiber (P : Measure (α × β)) [IsProbabilityMeasure P]
    {Q : α → ι} (hQ : Measurable Q) {h : α × β → ℝ}
    (hh : Integrable h (pqProposal P Q)) :
    ∫ w, h w ∂(pqProposal P Q) =
      ∑ z : ι, P.real {p : α × β | Q p.1 = z} *
        ∫ w, h w ∂((condFiber P Q z).fst.prod (condFiber P Q z).snd) := by
  let μ : ι → Measure (α × β) := fun z ↦
    ENNReal.ofReal (P.real {p : α × β | Q p.1 = z}) •
      ((condFiber P Q z).fst.prod (condFiber P Q z).snd)
  have hsum : pqProposal P Q = ∑ z : ι, μ z := pqProposal_eq_fiber_mixture P hQ
  have hmem : ∀ z ∈ (Finset.univ : Finset ι), Integrable h (μ z) :=
    (integrable_finsetSum_measure).mp (hsum ▸ hh)
  rw [hsum, integral_finsetSum_measure hmem]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  dsimp only [μ]
  rw [ENNReal.ofReal_eq_coe_nnreal measureReal_nonneg, Measure.coe_nnreal_smul,
    integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, NNReal.coe_mk]

end FiberMixture

end Papers.arxiv_2306_00608
