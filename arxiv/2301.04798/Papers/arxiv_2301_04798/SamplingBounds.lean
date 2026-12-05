module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Coloured and Dependent Planar Matchings of Random Bipartite Graphs",
arXiv:2301.04798 (v1), https://arxiv.org/abs/2301.04798. Original paper copyright (c) 2023
Ghurumuruhan Ganesan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.UniformSampling

/-!
# Concentration and Uniform-Injection Sampling Bounds for Planar Matchings

This module formalizes the probabilistic and combinatorial sampling foundations from the Appendix
of Ghurumuruhan Ganesan, *Coloured and Dependent Planar Matchings of Random Bipartite Graphs*
(`arXiv:2301.04798v1`):

- **Two-sided multiplicative Chernoff concentration for independent Bernoulli sums**: symmetric
  deviation bound `2 * exp (-(γ ^ 2 / 4) * θ)` for sums of independent `{0, 1}`-valued Bernoulli
  random variables with positive success probabilities and relative threshold `γ ∈ (0, 1 / 2]`.
- **Uniform random injection law (`uniformInjectionMeasure k n`)**: uniform probability measure on
  `Fin n ↪ Fin k`, exact tuple and subset marginal probabilities `1 / k.descFactorial |S|`, and
  exact falling-factorial formulas for disjoint block-mapping and block-avoidance events.
- **Falling-factorial ratio bounds and segment-miss correlation estimates**: exponential upper and
  lower bounds on `(a - b).descFactorial c / a.descFactorial c`, block-exchangeability of segment
  miss events `segmentMissEvent k n t s i`, two-sided exponential estimates on single-segment miss
  probabilities, and the split-set upper bound on joint two-segment miss probabilities.

## Main declarations

- `instMeasurableSpaceEmbedding`, `instMeasurableSingletonClassEmbedding`:
  scoped pullback measurable-space structure on `α ↪ β`.
- `measureReal_abs_sum_sub_integral_ge_le_two_mul_exp`: two-sided Bernoulli sum concentration
  inequality.
- `uniformInjectionMeasure`, `isProbabilityMeasure_uniformInjectionMeasure`,
  `uniformInjectionMeasure_real_apply`, `uniformInjectionMeasure_real_eqOn_finset`,
  `uniformInjectionMeasure_real_prefix_eq`: uniform law on `Fin n ↪ Fin k` and exact
  subset/prefix marginal formulas.
- `descFactorial_div_descFactorial_le_exp_neg`, `descFactorial_div_descFactorial_le_exp`,
  `descFactorial_div_descFactorial_le_exp_sq`, `exp_le_descFactorial_div_descFactorial`:
  falling-factorial ratio bounds.
- `uniformInjectionMeasure_real_avoid_finset`,
  `uniformInjectionMeasure_real_avoid_finset_le_exp`, `segmentMissEvent`,
  `uniformInjectionMeasure_real_segmentMissEvent_eq`,
  `uniformInjectionMeasure_real_segmentMissEvent_inter_eq`,
  `uniformInjectionMeasure_real_segmentMissEvent_zero`,
  `uniformInjectionMeasure_real_segmentMissEvent_zero_le_exp`,
  `exp_le_uniformInjectionMeasure_real_segmentMissEvent_zero`,
  `uniformInjectionMeasure_real_segmentMissEvent_zero_le_exp_add`,
  `exp_le_and_le_exp_segmentMissEvent_zero`,
  `uniformInjectionMeasure_real_segmentMissEvent_zero_inter_one_le`,
  `exists_nontrivial_segmentMissEvent_witness`: segment miss events, block exchangeability, exact
  and exponential miss bounds, two-segment correlation bound, and concrete non-vacuity witness at
  `(k, n, t, s) = (16, 4, 1, 1)`.

## Source correspondence

- `icrtam_234_fin.tex`:
  - Appendix Lemma `\label{lem_conc}` (`\eqref{conc_est_f}`, lines 441–447):
    `measureReal_abs_sum_sub_integral_ge_le_two_mul_exp`.
  - Appendix `\eqref{pi_basic}` (lines 471–474):
    `uniformInjectionMeasure`, `isProbabilityMeasure_uniformInjectionMeasure`,
    `uniformInjectionMeasure_real_eqOn_finset`, `uniformInjectionMeasure_real_prefix_eq`.
  - Appendix `\eqref{eq_one}` (lines 476–479):
    `uniformInjectionMeasure_real_avoid_finset`,
    `uniformInjectionMeasure_real_segmentMissEvent_zero`.
  - Appendix `\eqref{f_up}` and `\eqref{f_down}` (lines 532–541):
    `descFactorial_div_descFactorial_le_exp_neg`, `descFactorial_div_descFactorial_le_exp`,
    `descFactorial_div_descFactorial_le_exp_sq`, `exp_le_descFactorial_div_descFactorial`.
  - Appendix Lemma `\label{pa_lem}` (`\eqref{pa_one}` and `\eqref{pa_two}`, lines 461–565):
    `segmentMissEvent`, `uniformInjectionMeasure_real_segmentMissEvent_eq`,
    `uniformInjectionMeasure_real_segmentMissEvent_inter_eq`,
    `uniformInjectionMeasure_real_avoid_finset_le_exp`,
    `uniformInjectionMeasure_real_segmentMissEvent_zero_le_exp`,
    `exp_le_uniformInjectionMeasure_real_segmentMissEvent_zero`,
    `uniformInjectionMeasure_real_segmentMissEvent_zero_le_exp_add`,
    `exp_le_and_le_exp_segmentMissEvent_zero`,
    `uniformInjectionMeasure_real_segmentMissEvent_zero_inter_one_le`,
    `exists_nontrivial_segmentMissEvent_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2301_04798

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

/-- Pullback measurable-space structure on embeddings `α ↪ β` induced by coercion to functions
`α → β`. -/
scoped instance instMeasurableSpaceEmbedding {α β : Type*} [MeasurableSpace β] :
    MeasurableSpace (α ↪ β) :=
  .comap (DFunLike.coe : (α ↪ β) → (α → β)) inferInstance

/-- Embeddings from a countable domain into a measurable-singleton codomain have measurable
singletons. -/
scoped instance instMeasurableSingletonClassEmbedding {α β : Type*} [Countable α]
    [MeasurableSpace β] [MeasurableSingletonClass β] : MeasurableSingletonClass (α ↪ β) := by
  refine ⟨fun e ↦ ⟨{⇑e}, measurableSet_singleton (⇑e), ?_⟩⟩
  ext f
  exact DFunLike.coe_injective.eq_iff

/-! ### Multiplicative concentration for independent Bernoulli sums -/

section BernoulliConcentration

private lemma ae_eq_one_or_zero_of_measureReal_eq_one_sub
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y)
    (hbern : μ.real {ω | Y ω = 1} = 1 - μ.real {ω | Y ω = 0}) :
    ∀ᵐ ω ∂μ, Y ω = 1 ∨ Y ω = 0 := by
  set E₁ : Set Ω := {ω | Y ω = 1}
  set E₀ : Set Ω := {ω | Y ω = 0}
  have hE₁ : MeasurableSet E₁ := hY (measurableSet_singleton 1)
  have hE₀ : MeasurableSet E₀ := hY (measurableSet_singleton 0)
  have hdisj : Disjoint E₁ E₀ := by
    rw [Set.disjoint_left]
    intro ω h1 h0
    have h10 : (1 : ℝ) = 0 := h1.symm.trans h0
    exact one_ne_zero h10
  have hunion : μ.real (E₁ ∪ E₀) = 1 := by
    rw [measureReal_union hdisj hE₀, hbern, sub_add_cancel]
  have hcompl_real : μ.real (E₁ ∪ E₀)ᶜ = 0 := by
    rw [probReal_compl_eq_one_sub (hE₁.union hE₀), hunion, sub_self]
  have hcompl : μ (E₁ ∪ E₀)ᶜ = 0 := by
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hcompl_real
    exact hcompl_real.resolve_right (measure_ne_top μ _)
  have hset : {ω | ¬ (Y ω = 1 ∨ Y ω = 0)} = (E₁ ∪ E₀)ᶜ := by
    ext ω
    simp [E₁, E₀, not_or]
  rw [ae_iff, hset]
  exact hcompl

private lemma ae_mem_Icc_and_integral_of_bernoulli
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y)
    (hbern : μ.real {ω | Y ω = 1} = 1 - μ.real {ω | Y ω = 0}) :
    (∀ᵐ ω ∂μ, Y ω ∈ Set.Icc (0 : ℝ) 1) ∧ ∫ ω, Y ω ∂μ = μ.real {ω | Y ω = 1} := by
  have hae := ae_eq_one_or_zero_of_measureReal_eq_one_sub hY hbern
  have hIcc : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hae] with ω hω
    rcases hω with h1 | h0 <;> simp [*]
  have hE₁ : MeasurableSet {ω | Y ω = 1} := hY (measurableSet_singleton 1)
  have hind : Y =ᵐ[μ] ({ω | Y ω = 1}).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hae] with ω hω
    rcases hω with h1 | h0
    · have hmem : ω ∈ {ω' | Y ω' = 1} := h1
      rw [Set.indicator_of_mem hmem, h1]
    · have hnot : ω ∉ {ω' | Y ω' = 1} := by simp [h0]
      rw [Set.indicator_of_notMem hnot, h0]
  exact ⟨hIcc, (integral_congr_ae hind).trans (integral_indicator_one hE₁)⟩

/-- **Two-sided multiplicative Chernoff inequality for independent Bernoulli sums**: if
`(X j)_{j : Fin r}` (`r ≥ 1`) are mutually independent measurable real-valued random variables on a
probability space `(Ω, μ)` satisfying `μ.real {X j = 1} = 1 - μ.real {X j = 0} > 0` for all `j`,
then for every `γ ∈ (0, 1 / 2]` and mean `θ = ∫ ω', (∑ j, X j ω') ∂μ`,
`μ.real {ω | |(∑ j, X j ω) - θ| ≥ θ * γ} ≤ 2 * exp (-(γ ^ 2 / 4) * θ)`. -/
theorem measureReal_abs_sum_sub_integral_ge_le_two_mul_exp
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {r : ℕ} (hr : 1 ≤ r) {X : Fin r → Ω → ℝ}
    (hX_meas : ∀ j, Measurable (X j))
    (hindep : iIndepFun X μ)
    (hbern_eq : ∀ j, μ.real {ω | X j ω = 1} = 1 - μ.real {ω | X j ω = 0})
    (hbern_pos : ∀ j, 0 < μ.real {ω | X j ω = 1})
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    μ.real {ω | |(∑ j : Fin r, X j ω) - ∫ ω', (∑ j : Fin r, X j ω') ∂μ| ≥
        (∫ ω', (∑ j : Fin r, X j ω') ∂μ) * γ} ≤
      2 * Real.exp (-(γ ^ 2 / 4) * ∫ ω', (∑ j : Fin r, X j ω') ∂μ) := by
  have hinfo : ∀ j, (∀ᵐ ω ∂μ, X j ω ∈ Set.Icc (0 : ℝ) 1) ∧
      ∫ ω, X j ω ∂μ = μ.real {ω | X j ω = 1} :=
    fun j ↦ ae_mem_Icc_and_integral_of_bernoulli (hX_meas j) (hbern_eq j)
  have h01 : ∀ j ∈ (Finset.univ : Finset (Fin r)), ∀ᵐ ω ∂μ, X j ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun j _ ↦ (hinfo j).1
  have hX_ae : ∀ j ∈ (Finset.univ : Finset (Fin r)), AEMeasurable (X j) μ :=
    fun j _ ↦ (hX_meas j).aemeasurable
  have hX_int : ∀ j ∈ (Finset.univ : Finset (Fin r)), Integrable (X j) μ :=
    fun j hj ↦ Integrable.of_mem_Icc 0 1 (hX_ae j hj) (h01 j hj)
  set θ : ℝ := ∫ ω', (∑ j : Fin r, X j ω') ∂μ
  set m : ℝ := ∑ j ∈ (Finset.univ : Finset (Fin r)), ∫ ω', X j ω' ∂μ
  have hθ_eq : θ = m := integral_finsetSum Finset.univ hX_int
  have hm_pos : 0 < m := by
    refine Finset.sum_pos (fun j _ ↦ ?_) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    rw [(hinfo j).2]
    exact hbern_pos j
  have hsub : {ω | |(∑ j : Fin r, X j ω) - θ| ≥ θ * γ} ⊆
      {ω | (1 + γ) * m ≤ ∑ j ∈ Finset.univ, X j ω} ∪
        {ω | ∑ j ∈ Finset.univ, X j ω ≤ (1 - γ) * m} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, ge_iff_le] at hω
    rw [hθ_eq] at hω
    rcases le_abs.mp hω with hhi | hlo
    · exact Or.inl (by change (1 + γ) * m ≤ ∑ j : Fin r, X j ω; linarith)
    · exact Or.inr (by change ∑ j : Fin r, X j ω ≤ (1 - γ) * m; linarith)
  have hup := hindep.measureReal_sum_ge_one_add_mul_le_exp_div_three hX_ae h01 hγ0.le
    (hγ1.trans (by norm_num))
  have hdn := hindep.measureReal_sum_le_one_sub_mul_le_exp hX_ae h01 hγ0.le
  have hγ_pos : 0 < γ ^ 2 := sq_pos_of_pos hγ0
  have hexp_up : Real.exp (-m * γ ^ 2 / 3) ≤ Real.exp (-(γ ^ 2 / 4) * θ) := by
    rw [hθ_eq]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hexp_dn : Real.exp (-m * γ ^ 2 / 2) ≤ Real.exp (-(γ ^ 2 / 4) * θ) := by
    rw [hθ_eq]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc
    μ.real {ω | |(∑ j : Fin r, X j ω) - θ| ≥ θ * γ}
      ≤ μ.real ({ω | (1 + γ) * m ≤ ∑ j ∈ Finset.univ, X j ω} ∪
          {ω | ∑ j ∈ Finset.univ, X j ω ≤ (1 - γ) * m}) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ μ.real {ω | (1 + γ) * m ≤ ∑ j ∈ Finset.univ, X j ω} +
          μ.real {ω | ∑ j ∈ Finset.univ, X j ω ≤ (1 - γ) * m} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-m * γ ^ 2 / 3) + Real.exp (-m * γ ^ 2 / 2) := add_le_add hup hdn
    _ ≤ Real.exp (-(γ ^ 2 / 4) * θ) + Real.exp (-(γ ^ 2 / 4) * θ) :=
        add_le_add hexp_up hexp_dn
    _ = 2 * Real.exp (-(γ ^ 2 / 4) * θ) := ( two_mul _ ).symm

end BernoulliConcentration

/-! ### Uniform random injection law and subset/prefix marginals -/

section UniformInjection

/-- Uniform distribution on `Fin n ↪ Fin k`, modelling uniformly chosen `1`-regular subgraphs of
`K_{k,n}` in which each of the `n` bottom vertices selects a distinct top neighbour among `k`
choices. -/
noncomputable def uniformInjectionMeasure (k n : ℕ) : Measure (Fin n ↪ Fin k) :=
  uniformOn Set.univ

lemma uniformInjectionMeasure_def (k n : ℕ) :
    uniformInjectionMeasure k n = uniformOn Set.univ := by rfl

/-- When `n ≤ k`, `Fin n ↪ Fin k` is nonempty and `uniformInjectionMeasure k n` is a probability
measure. -/
theorem isProbabilityMeasure_uniformInjectionMeasure {k n : ℕ} (h : n ≤ k) :
    IsProbabilityMeasure (uniformInjectionMeasure k n) := by
  have : Nonempty (Fin n ↪ Fin k) := ⟨Fin.castLEEmb h⟩
  rw [uniformInjectionMeasure_def]
  infer_instance

/-- Real probability of an event `E` under `uniformInjectionMeasure k n` as a normalized
cardinality ratio over `k.descFactorial n`. -/
theorem uniformInjectionMeasure_real_apply (k n : ℕ) (E : Set (Fin n ↪ Fin k)) :
    (uniformInjectionMeasure k n).real E =
      (Nat.card {π : Fin n ↪ Fin k // π ∈ E} : ℝ) / (k.descFactorial n : ℝ) := by
  rw [uniformInjectionMeasure_def, measureReal_def, TauCeti.Probability.uniformOn_toReal,
    Set.univ_inter]
  have huniv : Nat.card {π : Fin n ↪ Fin k // π ∈ (Set.univ : Set (Fin n ↪ Fin k))} =
      k.descFactorial n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr (Equiv.Set.univ (Fin n ↪ Fin k)),
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rw [huniv]

private lemma uniformInjectionMeasure_real_congr_equiv {k n : ℕ}
    {E₁ E₂ : Set (Fin n ↪ Fin k)} (e : (Fin n ↪ Fin k) ≃ (Fin n ↪ Fin k))
    (he : ∀ π, e π ∈ E₂ ↔ π ∈ E₁) :
    (uniformInjectionMeasure k n).real E₁ = (uniformInjectionMeasure k n).real E₂ := by
  rw [uniformInjectionMeasure_real_apply, uniformInjectionMeasure_real_apply]
  congr 2
  exact Nat.card_congr (e.subtypeEquiv fun π ↦ (he π).symm)

private noncomputable def eqOnFinsetFiberEquiv {k n : ℕ} (S : Finset (Fin n))
    (a : S → Fin k) (ha : Function.Injective a) :
    {π : Fin n ↪ Fin k // ∀ i : S, π i.1 = a i} ≃
      (↥(Sᶜ : Finset (Fin n)) ↪ ↥((Finset.univ.image a)ᶜ : Finset (Fin k))) := by
  classical
  let T : Finset (Fin k) := Finset.univ.image a
  refine
    { toFun := fun π ↦
        ⟨fun z ↦ ⟨π.1 z.1, Finset.mem_compl.mpr fun hmem ↦ by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
          have heq : π.1 i.1 = π.1 z.1 := (π.2 i).trans hi
          exact (Finset.mem_compl.mp z.2) (π.1.injective heq ▸ i.2)⟩,
         fun z₁ z₂ h ↦ Subtype.ext (π.1.injective (congrArg Subtype.val h))⟩
      invFun := fun g ↦
        ⟨⟨fun x ↦ if hx : x ∈ S then a ⟨x, hx⟩ else (g ⟨x, Finset.mem_compl.mpr hx⟩).1,
          fun x₁ x₂ h ↦ by
            dsimp only at h
            split_ifs at h with hx₁ hx₂ hx₂
            · exact congrArg Subtype.val (ha h)
            · exfalso
              have hmem : a ⟨x₁, hx₁⟩ ∈ T := Finset.mem_image_of_mem a (Finset.mem_univ _)
              exact (Finset.mem_compl.mp (g ⟨x₂, Finset.mem_compl.mpr hx₂⟩).2) (h ▸ hmem)
            · exfalso
              have hmem : a ⟨x₂, hx₂⟩ ∈ T := Finset.mem_image_of_mem a (Finset.mem_univ _)
              exact (Finset.mem_compl.mp (g ⟨x₁, Finset.mem_compl.mpr hx₁⟩).2) (h.symm ▸ hmem)
            · have hg := g.injective (Subtype.ext h)
              exact congrArg Subtype.val hg⟩,
         fun i ↦ by simp [i.2]⟩
      left_inv := fun π ↦ by
        apply Subtype.ext
        ext x
        change (if hx : x ∈ S then a ⟨x, hx⟩ else π.1 x).1 = (π.1 x).1
        split_ifs with hx
        · exact congrArg Fin.val (π.2 ⟨x, hx⟩).symm
        · rfl
      right_inv := fun g ↦ by
        ext z
        have hznot : z.1 ∉ S := Finset.mem_compl.mp z.2
        change (if hz : z.1 ∈ S then a ⟨z.1, hz⟩ else (g ⟨z.1, Finset.mem_compl.mpr hz⟩).1).1 =
          (g z).1.1
        simp [hznot] }

/-- **Subset marginal formula under `uniformInjectionMeasure`**: for `n ≤ k`, any subset
`S : Finset (Fin n)`, and any injective assignment `a : S → Fin k`, the probability that a uniform
injection `π : Fin n ↪ Fin k` agrees with `a` on `S` equals `1 / k.descFactorial S.card`. -/
theorem uniformInjectionMeasure_real_eqOn_finset {k n : ℕ} (hnk : n ≤ k)
    (S : Finset (Fin n)) (a : S → Fin k) (ha : Function.Injective a) :
    (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k | ∀ i : S, π i.1 = a i} =
      1 / (k.descFactorial S.card : ℝ) := by
  classical
  rw [uniformInjectionMeasure_real_apply]
  have hS_le : S.card ≤ n := by simpa using S.card_le_univ
  have hcard_T : (Finset.univ.image a).card = S.card := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_coe]
  have hfib : Nat.card {π : Fin n ↪ Fin k // π ∈ {π : Fin n ↪ Fin k | ∀ i : S, π i.1 = a i}} =
      (k - S.card).descFactorial (n - S.card) := by
    rw [Nat.card_eq_fintype_card]
    dsimp only [Set.mem_ofPred_eq]
    rw [Fintype.card_congr (eqOnFinsetFiberEquiv S a ha),
      Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe,
      Finset.card_compl, Finset.card_compl, Fintype.card_fin, Fintype.card_fin, hcard_T]
  rw [hfib]
  have hmul : (k - S.card).descFactorial (n - S.card) * k.descFactorial S.card =
      k.descFactorial n := Nat.descFactorial_mul_descFactorial hS_le
  have hrem_pos : (0 : ℝ) < ((k - S.card).descFactorial (n - S.card) : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have hS_pos : (0 : ℝ) < (k.descFactorial S.card : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (hS_le.trans hnk))
  have hmul_real : (k.descFactorial n : ℝ) =
      ((k - S.card).descFactorial (n - S.card) : ℝ) * (k.descFactorial S.card : ℝ) := by
    exact_mod_cast hmul.symm
  rw [hmul_real]
  field_simp [hrem_pos.ne', hS_pos.ne']

/-- **Prefix tuple marginal formula**: for `l ≤ n ≤ k` and any `l`-tuple of distinct targets
`a : Fin l ↪ Fin k`, the probability under `uniformInjectionMeasure k n` that the first `l`
coordinates `(π 0, …, π (l - 1))` equal `(a 0, …, a (l - 1))` is `1 / k.descFactorial l`. -/
theorem uniformInjectionMeasure_real_prefix_eq {k n l : ℕ} (hl : l ≤ n) (hnk : n ≤ k)
    (a : Fin l ↪ Fin k) :
    (uniformInjectionMeasure k n).real
        {π : Fin n ↪ Fin k | ∀ j : Fin l, π (Fin.castLE hl j) = a j} =
      1 / (k.descFactorial l : ℝ) := by
  let S : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hl)
  let eS : S ≃ Fin l :=
    { toFun := fun x ↦ ⟨x.1.1, by
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp x.2
        have hval : j.1 = x.1.1 := congrArg Fin.val hj
        omega⟩
      invFun := fun j ↦
        ⟨Fin.castLE hl j, Finset.mem_map_of_mem (Fin.castLEEmb hl) (Finset.mem_univ j)⟩
      left_inv := fun x ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun j ↦ Fin.ext rfl }
  have hset : {π : Fin n ↪ Fin k | ∀ j : Fin l, π (Fin.castLE hl j) = a j} =
      {π : Fin n ↪ Fin k | ∀ i : S, π i.1 = a (eS i)} := by
    ext π
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h i ↦ by simpa [eS] using h (eS i),
      fun h j ↦ by simpa [eS] using h (eS.symm j)⟩
  have hcard : S.card = l := by simp [S]
  rw [hset, uniformInjectionMeasure_real_eqOn_finset hnk S (fun i ↦ a (eS i))
    (a.injective.comp eS.injective), hcard]

private lemma uniformInjectionMeasure_real_mapsTo_disjoint {k n : ℕ} (hnk : n ≤ k)
    {ι : Type*} [Fintype ι] (D : ι → Finset (Fin n))
    (hD : Pairwise fun r₁ r₂ ↦ Disjoint (D r₁) (D r₂))
    (R : ι → Finset (Fin k))
    (hR : Pairwise fun r₁ r₂ ↦ Disjoint (R r₁) (R r₂)) :
    (uniformInjectionMeasure k n).real
        {π : Fin n ↪ Fin k | ∀ r : ι, ∀ z ∈ D r, π z ∈ R r} =
      (∏ r : ι, ((R r).card.descFactorial (D r).card : ℝ)) /
        (k.descFactorial (∑ r : ι, (D r).card) : ℝ) := by
  classical
  have : IsProbabilityMeasure (uniformInjectionMeasure k n) :=
    isProbabilityMeasure_uniformInjectionMeasure hnk
  let S : Finset (Fin n) := Finset.univ.biUnion D
  have hS_card : S.card = ∑ r : ι, (D r).card :=
    Finset.card_biUnion fun r₁ _ r₂ _ hne ↦ hD hne
  have hex : ∀ x : S, ∃ r : ι, x.1 ∈ D r := fun x ↦ by
    obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp x.2
    exact ⟨r, hr⟩
  let idx : S → ι := fun x ↦ (hex x).choose
  have hidx_mem : ∀ x : S, x.1 ∈ D (idx x) := fun x ↦ (hex x).choose_spec
  have hidx_eq : ∀ (r : ι) (z : Fin n) (hz : z ∈ D r),
      idx ⟨z, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hz⟩⟩ = r := by
    intro r z hz
    set x : S := ⟨z, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hz⟩⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hD hne) (hidx_mem x) hz
  let glued (e : ∀ r : ι, ↥(D r) ↪ ↥(R r)) (x : S) : Fin k :=
    (e (idx x) ⟨x.1, hidx_mem x⟩).1
  have hpart_app : ∀ (e : ∀ r : ι, ↥(D r) ↪ ↥(R r)) {r₁ r₂ : ι} (hr : r₁ = r₂)
      (w : Fin n) (hw₁ : w ∈ D r₁) (hw₂ : w ∈ D r₂),
      (e r₁ ⟨w, hw₁⟩).1 = (e r₂ ⟨w, hw₂⟩).1 := by
    intro e r₁ r₂ hr w hw₁ hw₂
    subst hr
    rfl
  have hglued_apply : ∀ (e : ∀ r : ι, ↥(D r) ↪ ↥(R r)) (r : ι) (z : ↥(D r)),
      glued e ⟨z.1, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, z.2⟩⟩ = (e r z).1 := by
    intro e r z
    exact hpart_app e (hidx_eq r z.1 z.2) z.1 _ z.2
  have hglued_inj : ∀ e : ∀ r : ι, ↥(D r) ↪ ↥(R r), Function.Injective (glued e) := by
    intro e x₁ x₂ hval
    have hm₁ : glued e x₁ ∈ R (idx x₁) := (e (idx x₁) ⟨x₁.1, hidx_mem x₁⟩).2
    have hm₂ : glued e x₁ ∈ R (idx x₂) := hval ▸ (e (idx x₂) ⟨x₂.1, hidx_mem x₂⟩).2
    have hr_eq : idx x₁ = idx x₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hR hne) hm₁ hm₂
    have heq_r₂ : (e (idx x₂) ⟨x₁.1, hr_eq ▸ hidx_mem x₁⟩).1 =
        (e (idx x₂) ⟨x₂.1, hidx_mem x₂⟩).1 :=
      (hpart_app e hr_eq.symm x₁.1 _ (hidx_mem x₁)).trans hval
    have hsub := (e (idx x₂)).injective (Subtype.ext heq_r₂)
    exact Subtype.ext (congrArg (Subtype.val : ↥(D (idx x₂)) → Fin n) hsub)
  let fiber (e : ∀ r : ι, ↥(D r) ↪ ↥(R r)) : Set (Fin n ↪ Fin k) :=
    {π : Fin n ↪ Fin k | ∀ x : S, π x.1 = glued e x}
  have hpart : {π : Fin n ↪ Fin k | ∀ r : ι, ∀ z ∈ D r, π z ∈ R r} =
      ⋃ e ∈ (Finset.univ : Finset (∀ r : ι, ↥(D r) ↪ ↥(R r))), fiber e := by
    ext π
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left, fiber]
    constructor
    · intro hπ
      refine ⟨fun r ↦ ⟨fun z ↦ ⟨π z.1, hπ r z.1 z.2⟩,
        fun z₁ z₂ h ↦ Subtype.ext (π.injective (congrArg Subtype.val h))⟩, ?_⟩
      intro x
      rfl
    · rintro ⟨e, he⟩ r z hz
      let x : S := ⟨z, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hz⟩⟩
      rw [he x, hglued_apply e r ⟨z, hz⟩]
      exact (e r ⟨z, hz⟩).2
  have hdisj : (↑(Finset.univ : Finset (∀ r : ι, ↥(D r) ↪ ↥(R r))) :
      Set (∀ r : ι, ↥(D r) ↪ ↥(R r))).PairwiseDisjoint fiber := by
    intro e₁ _ e₂ _ hne
    change Disjoint (fiber e₁) (fiber e₂)
    rw [Set.disjoint_left]
    intro π h₁ h₂
    apply hne
    funext r
    apply DFunLike.ext
    intro z
    let x : S := ⟨z.1, Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, z.2⟩⟩
    have h12 : glued e₁ x = glued e₂ x := (h₁ x).symm.trans (h₂ x)
    rw [hglued_apply e₁ r z, hglued_apply e₂ r z] at h12
    exact Subtype.ext h12
  rw [hpart, measureReal_biUnion_finset hdisj (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  simp_rw [fiber, uniformInjectionMeasure_real_eqOn_finset hnk S _ (hglued_inj _), hS_card]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
  simp only [Fintype.card_embedding_eq, Fintype.card_coe, nsmul_eq_mul, Nat.cast_prod, mul_one_div]

end UniformInjection

/-! ### Analytic exponential and falling-factorial ratio bounds -/

section FallingFactorialBounds

private lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

private lemma exp_neg_sub_sq_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-x - x ^ 2) ≤ 1 - x := by
  let g : ℝ → ℝ := fun u ↦ Real.log (1 - u) + u + u ^ 2
  have hg_deriv : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g ((u * (1 - 2 * u)) / (1 - u)) u := by
    intro u hu
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub 1
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) ((-1) / (1 - u)) u :=
      hsub.log h1u.ne'
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    have hsum := (hlog.add (hasDerivAt_id u)).add hsq
    have hval : (-1 : ℝ) / (1 - u) + 1 + 2 * u = (u * (1 - 2 * u)) / (1 - u) := by
      field_simp [h1u.ne']
      ring
    rwa [hval] at hsum
  have hg_cont : ContinuousOn g (Set.Icc 0 (1 / 2)) :=
    fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt
  have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hg_cont ?_ ?_
    · intro u hu
      exact (hg_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset hu
      rw [(hg_deriv u hu').deriv]
      exact div_nonneg (mul_nonneg hu'.1 (by linarith [hu'.2])) (by linarith [hu'.2])
  have hg0 : g 0 = 0 := by simp [g]
  have hgx : 0 ≤ g x := hg0 ▸ hg_mono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  have hle : -x - x ^ 2 ≤ Real.log (1 - x) := by
    dsimp only [g] at hgx
    linarith
  exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log (by linarith))

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x :=
  (Real.exp_le_exp.mpr (by nlinarith)).trans (exp_neg_sub_sq_le_one_sub hx0 hx1)

private lemma descFactorial_div_descFactorial_eq_prod {a b c : ℕ} (hbc : b + c ≤ a) :
    ((a - b).descFactorial c : ℝ) / (a.descFactorial c : ℝ) =
      ∏ j ∈ Finset.range c, (((a : ℝ) - b - j) / ((a : ℝ) - j)) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
    Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj_lt : j < c := Finset.mem_range.mp hj
  have h1 : j ≤ a - b := by omega
  have h2 : b ≤ a := by omega
  have h3 : j ≤ a := by omega
  rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3]

/-- **Sharp falling-factorial ratio upper bound**: for any `a, b, c : ℕ` with `1 ≤ a` and `c ≤ a`,
`((a - b).descFactorial c : ℝ) / (a.descFactorial c : ℝ) ≤ exp (-(b * c : ℝ) / a)`. -/
theorem descFactorial_div_descFactorial_le_exp_neg {a b c : ℕ} (ha : 1 ≤ a) (hc : c ≤ a) :
    ((a - b).descFactorial c : ℝ) / (a.descFactorial c : ℝ) ≤
      Real.exp (-(b * c : ℝ) / (a : ℝ)) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  by_cases hbc : b + c ≤ a
  · rw [descFactorial_div_descFactorial_eq_prod hbc]
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have hbound : ∀ j ∈ Finset.range c,
        0 ≤ (((a : ℝ) - b - j) / ((a : ℝ) - j)) ∧
          (((a : ℝ) - b - j) / ((a : ℝ) - j)) ≤ Real.exp (-(b : ℝ) / a) := by
      intro j hj
      have hj_lt : j < c := Finset.mem_range.mp hj
      have haj_pos : (0 : ℝ) < (a : ℝ) - j := by
        have hja : j < a := lt_of_lt_of_le hj_lt hc
        exact sub_pos.mpr (Nat.cast_lt.mpr hja)
      have hnum_nn : (0 : ℝ) ≤ (a : ℝ) - b - j := by
        have hbja : b + j ≤ a := by omega
        have hcast : (b : ℝ) + j ≤ a := by exact_mod_cast hbja
        linarith
      refine ⟨div_nonneg hnum_nn haj_pos.le, ?_⟩
      have hsplit : ((a : ℝ) - b - j) / ((a : ℝ) - j) = 1 - (b : ℝ) / ((a : ℝ) - j) := by
        field_simp [haj_pos.ne']
        ring
      have hdiv_ge : (b : ℝ) / a ≤ (b : ℝ) / ((a : ℝ) - j) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg b) haj_pos
          (by linarith [Nat.cast_nonneg (α := ℝ) j])
      rw [hsplit]
      exact (sub_le_sub_left hdiv_ge 1).trans
        ((one_sub_le_exp_neg ((b : ℝ) / a)).trans_eq (by ring_nf))
    calc
      (∏ j ∈ Finset.range c, (((a : ℝ) - b - j) / ((a : ℝ) - j)))
        ≤ ∏ _j ∈ Finset.range c, Real.exp (-(b : ℝ) / a) :=
          Finset.prod_le_prod₀ (fun j hj ↦ (hbound j hj).1) (fun j hj ↦ (hbound j hj).2)
      _ = Real.exp (-(b * c : ℝ) / a) := by
          rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
          congr 1
          ring
  · have hlt : a - b < c := by omega
    rw [Nat.descFactorial_of_lt hlt, Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le

/-- **Falling-factorial ratio upper bound (`exp (-bc / a + c^2 / a)`)**: for any `a, b, c : ℕ` with
`1 ≤ a` and `(b + c : ℝ) / a ≤ 1 / 2`,
`((a - b).descFactorial c : ℝ) / (a.descFactorial c : ℝ) ≤
  exp (-(b * c : ℝ) / a + (c : ℝ) ^ 2 / a)`. -/
theorem descFactorial_div_descFactorial_le_exp {a b c : ℕ} (ha : 1 ≤ a)
    (hbc : (b + c : ℝ) / (a : ℝ) ≤ 1 / 2) :
    ((a - b).descFactorial c : ℝ) / (a.descFactorial c : ℝ) ≤
      Real.exp (-(b * c : ℝ) / (a : ℝ) + (c : ℝ) ^ 2 / (a : ℝ)) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hc_le : c ≤ a := by
    have hreal : (b : ℝ) + c ≤ 1 / 2 * a := (div_le_iff₀ ha_pos).mp hbc
    have hca : (c : ℝ) ≤ a := by linarith [Nat.cast_nonneg (α := ℝ) b]
    exact_mod_cast hca
  refine (descFactorial_div_descFactorial_le_exp_neg ha hc_le).trans (Real.exp_le_exp.mpr ?_)
  have hnn : (0 : ℝ) ≤ (c : ℝ) ^ 2 / a := by positivity
  linarith

/-- **Simplified falling-factorial ratio upper bound (`exp (c^2 / a)`)**: for any `a, b, c : ℕ`
with `1 ≤ a` and `(b + c : ℝ) / a ≤ 1 / 2`,
`((a - b).descFactorial c : ℝ) / (a.descFactorial c : ℝ) ≤ exp ((c : ℝ) ^ 2 / a)`. -/
theorem descFactorial_div_descFactorial_le_exp_sq {a b c : ℕ} (ha : 1 ≤ a)
    (hbc : (b + c : ℝ) / (a : ℝ) ≤ 1 / 2) :
    ((a - b).descFactorial c : ℝ) / (a.descFactorial c : ℝ) ≤
      Real.exp ((c : ℝ) ^ 2 / (a : ℝ)) := by
  refine (descFactorial_div_descFactorial_le_exp ha hbc).trans (Real.exp_le_exp.mpr ?_)
  have hnn : (0 : ℝ) ≤ (b * c : ℝ) / a := by positivity
  have halg : -(b * c : ℝ) / (a : ℝ) = -((b * c : ℝ) / a) := by ring
  linarith

/-- **Falling-factorial ratio lower bound (`exp (-2bc / a - c^2 / a)`)**: for any `a, b, c : ℕ`
with `1 ≤ a` and `(b + c : ℝ) / a ≤ 1 / 2`,
`exp (-2 * (b * c : ℝ) / a - (c : ℝ) ^ 2 / a) ≤
  ((a - b).descFactorial c : ℝ) / (a.descFactorial c : ℝ)`. -/
theorem exp_le_descFactorial_div_descFactorial {a b c : ℕ} (ha : 1 ≤ a)
    (hbc : (b + c : ℝ) / (a : ℝ) ≤ 1 / 2) :
    Real.exp (-2 * (b * c : ℝ) / (a : ℝ) - (c : ℝ) ^ 2 / (a : ℝ)) ≤
      ((a - b).descFactorial c : ℝ) / (a.descFactorial c : ℝ) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hbc_real : (b : ℝ) + c ≤ 1 / 2 * a := (div_le_iff₀ ha_pos).mp hbc
  have hbc_nat : b + c ≤ a := by
    have hle : ((b + c : ℕ) : ℝ) ≤ a := by push_cast; linarith
    exact_mod_cast hle
  rw [descFactorial_div_descFactorial_eq_prod hbc_nat]
  have hterm : ∀ j ∈ Finset.range c,
      Real.exp ((-2 * (b : ℝ) - c) / a) ≤ (((a : ℝ) - b - j) / ((a : ℝ) - j)) := by
    intro j hj
    have hj_lt : j < c := Finset.mem_range.mp hj
    have hj_real : (j : ℝ) < c := Nat.cast_lt.mpr hj_lt
    have hbj_half : ((b : ℝ) + j) / a ≤ 1 / 2 := by
      rw [div_le_iff₀ ha_pos]
      linarith
    have hnum : Real.exp (-2 * (((b : ℝ) + j) / a)) ≤ 1 - ((b : ℝ) + j) / a :=
      exp_neg_two_mul_le_one_sub (by positivity) hbj_half
    have hden_pos : (0 : ℝ) < 1 - (j : ℝ) / a := by
      rw [sub_pos, div_lt_one ha_pos]
      linarith [Nat.cast_nonneg (α := ℝ) b]
    have hden : 1 - (j : ℝ) / a ≤ Real.exp (-((j : ℝ) / a)) :=
      one_sub_le_exp_neg ((j : ℝ) / a)
    have haj_ne : (a : ℝ) - j ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) b]
    have hquot : (((a : ℝ) - b - j) / ((a : ℝ) - j)) =
        (1 - ((b : ℝ) + j) / a) / (1 - (j : ℝ) / a) := by
      field_simp [ha_pos.ne', haj_ne]
      ring
    rw [hquot]
    calc
      Real.exp ((-2 * (b : ℝ) - c) / a)
        ≤ Real.exp ((-2 * (b : ℝ) - j) / a) := by
            refine Real.exp_le_exp.mpr ?_
            exact div_le_div_of_nonneg_right (by linarith) ha_pos.le
      _ = Real.exp (-2 * (((b : ℝ) + j) / a)) / Real.exp (-((j : ℝ) / a)) := by
            rw [← Real.exp_sub]
            congr 1
            ring
      _ ≤ (1 - ((b : ℝ) + j) / a) / Real.exp (-((j : ℝ) / a)) :=
            div_le_div_of_nonneg_right hnum (Real.exp_pos _).le
      _ ≤ (1 - ((b : ℝ) + j) / a) / (1 - (j : ℝ) / a) :=
            div_le_div_of_nonneg_left (le_trans (Real.exp_pos _).le hnum) hden_pos hden
  calc
    Real.exp (-2 * (b * c : ℝ) / (a : ℝ) - (c : ℝ) ^ 2 / (a : ℝ))
      = ∏ _j ∈ Finset.range c, Real.exp ((-2 * (b : ℝ) - c) / a) := by
          rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
          congr 1
          ring
    _ ≤ ∏ j ∈ Finset.range c, (((a : ℝ) - b - j) / ((a : ℝ) - j)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hterm

end FallingFactorialBounds

/-! ### Block avoidance, segment miss events, exchangeability, and correlation bounds -/

section SegmentMissBounds

/-- **Exact block-avoidance probability**: for `n ≤ k`, any bottom block `B : Finset (Fin n)`, and
any top block `T : Finset (Fin k)`, the probability under `uniformInjectionMeasure k n` that every
`z ∈ B` maps outside `T` equals `((k - T.card).descFactorial B.card : ℝ) / k.descFactorial B.card`.
-/
theorem uniformInjectionMeasure_real_avoid_finset {k n : ℕ} (hnk : n ≤ k)
    (B : Finset (Fin n)) (T : Finset (Fin k)) :
    (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k | ∀ z ∈ B, π z ∉ T} =
      ((k - T.card).descFactorial B.card : ℝ) / (k.descFactorial B.card : ℝ) := by
  classical
  have h := uniformInjectionMeasure_real_mapsTo_disjoint hnk
    (fun _ : Unit ↦ B) (fun u₁ u₂ hne ↦ (hne (Subsingleton.elim u₁ u₂)).elim)
    (fun _ : Unit ↦ Tᶜ) (fun u₁ u₂ hne ↦ (hne (Subsingleton.elim u₁ u₂)).elim)
  have hset : {π : Fin n ↪ Fin k | ∀ _ : Unit, ∀ z ∈ B, π z ∈ Tᶜ} =
      {π : Fin n ↪ Fin k | ∀ z ∈ B, π z ∉ T} := by
    ext π
    simp
  rw [hset, Fintype.prod_unique, Fintype.sum_unique, Finset.card_compl, Fintype.card_fin] at h
  exact h

/-- **Unconditional exponential upper bound for block avoidance**: for `1 ≤ k`, `n ≤ k`, any
bottom block `B : Finset (Fin n)`, and any top block `T : Finset (Fin k)`,
`(uniformInjectionMeasure k n).real {π | ∀ z ∈ B, π z ∉ T} ≤ exp (-(T.card * B.card : ℝ) / k)`. -/
theorem uniformInjectionMeasure_real_avoid_finset_le_exp {k n : ℕ} (hk1 : 1 ≤ k) (hnk : n ≤ k)
    (B : Finset (Fin n)) (T : Finset (Fin k)) :
    (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k | ∀ z ∈ B, π z ∉ T} ≤
      Real.exp (-(T.card * B.card : ℝ) / (k : ℝ)) := by
  have hB_le : B.card ≤ k := (show B.card ≤ n by simpa using B.card_le_univ).trans hnk
  rw [uniformInjectionMeasure_real_avoid_finset hnk B T]
  exact descFactorial_div_descFactorial_le_exp_neg hk1 hB_le

/-- Segment miss event `A_{i+1}^c` (0-indexed by `i : ℕ`) on `Fin n ↪ Fin k`: every bottom vertex
`z : Fin n` in `[i * t, (i + 1) * t)` maps outside `[i * s, (i + 1) * s)`. -/
def segmentMissEvent (k n t s i : ℕ) : Set (Fin n ↪ Fin k) :=
  {π : Fin n ↪ Fin k | ∀ z : Fin n,
    i * t ≤ z.1 → z.1 < (i + 1) * t → ¬ (i * s ≤ (π z).1 ∧ (π z).1 < (i + 1) * s)}

lemma segmentMissEvent_def (k n t s i : ℕ) :
    segmentMissEvent k n t s i =
      {π : Fin n ↪ Fin k | ∀ z : Fin n,
        i * t ≤ z.1 → z.1 < (i + 1) * t →
          ¬ (i * s ≤ (π z).1 ∧ (π z).1 < (i + 1) * s)} := by rfl

@[simp, grind =]
lemma mem_segmentMissEvent_iff {k n t s i : ℕ} {π : Fin n ↪ Fin k} :
    π ∈ segmentMissEvent k n t s i ↔
      ∀ z : Fin n, i * t ≤ z.1 → z.1 < (i + 1) * t →
        ¬ (i * s ≤ (π z).1 ∧ (π z).1 < (i + 1) * s) := by rfl

private def segmentBlock (m L i : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun x : Fin m ↦ i * L ≤ x.1 ∧ x.1 < (i + 1) * L

private lemma mem_segmentBlock_iff {m L i : ℕ} {x : Fin m} :
    x ∈ segmentBlock m L i ↔ i * L ≤ x.1 ∧ x.1 < (i + 1) * L := by
  simp [segmentBlock]

private lemma card_segmentBlock {m L i : ℕ} (hi : (i + 1) * L ≤ m) :
    (segmentBlock m L i).card = L := by
  have hmul : (i + 1) * L = i * L + L := Nat.succ_mul i L
  let f : Fin L → Fin m := fun r ↦ ⟨i * L + r.1, by have hr := r.2; omega⟩
  have hf : Function.Injective f := fun r₁ r₂ h ↦ by
    have hv : i * L + r₁.1 = i * L + r₂.1 := congrArg Fin.val h
    exact Fin.ext (by omega)
  let emb : Fin L ↪ Fin m := ⟨f, hf⟩
  have heq : segmentBlock m L i = Finset.univ.map emb := by
    ext x
    simp only [mem_segmentBlock_iff, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlo, hhi⟩
      refine ⟨⟨x.1 - i * L, by omega⟩, Fin.ext ?_⟩
      change i * L + (x.1 - i * L) = x.1
      omega
    · rintro ⟨r, rfl⟩
      change i * L ≤ i * L + r.1 ∧ i * L + r.1 < (i + 1) * L
      have hr := r.2
      omega
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_segmentBlock_le (m L i : ℕ) :
    (segmentBlock m L i).card ≤ L := by
  have hmul : (i + 1) * L = i * L + L := Nat.succ_mul i L
  let f : ↥(segmentBlock m L i) → Fin L := fun x ↦
    ⟨x.1.1 - i * L, by
      have hx := mem_segmentBlock_iff.mp x.2
      omega⟩
  have hf : Function.Injective f := by
    intro x₁ x₂ h
    have hv : x₁.1.1 - i * L = x₂.1.1 - i * L := congrArg Fin.val h
    have hx₁ := (mem_segmentBlock_iff.mp x₁.2).1
    have hx₂ := (mem_segmentBlock_iff.mp x₂.2).1
    exact Subtype.ext (Fin.ext (by omega))
  simpa using Fintype.card_le_of_injective f hf

private lemma disjoint_segmentBlock {m L i j : ℕ} (hij : i ≠ j) :
    Disjoint (segmentBlock m L i) (segmentBlock m L j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rw [mem_segmentBlock_iff] at hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hstep : (i + 1) * L ≤ j * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hlt)
    omega
  · have hstep : (j + 1) * L ≤ i * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hgt)
    omega

private lemma segmentMissEvent_eq_avoid_segmentBlock (k n t s i : ℕ) :
    segmentMissEvent k n t s i =
      {π : Fin n ↪ Fin k | ∀ z ∈ segmentBlock n t i, π z ∉ segmentBlock k s i} := by
  ext π
  simp [mem_segmentBlock_iff, and_imp]

private lemma exists_perm_map_disjoint_pair {α : Type*} [Finite α]
    {A₀ A₁ B₀ B₁ : Finset α} (hA : Disjoint A₀ A₁) (hB : Disjoint B₀ B₁)
    (hcard0 : A₀.card = B₀.card) (hcard1 : A₁.card = B₁.card) :
    ∃ σ : Equiv.Perm α, (∀ x, σ x ∈ B₀ ↔ x ∈ A₀) ∧ (∀ x, σ x ∈ B₁ ↔ x ∈ A₁) := by
  classical
  cases nonempty_fintype α
  have he0 : ↥A₀ ≃ ↥B₀ := Fintype.equivOfCardEq (by simp [hcard0])
  have he1 : ↥A₁ ≃ ↥B₁ := Fintype.equivOfCardEq (by simp [hcard1])
  let uA : ↥(A₀ ∪ A₁) ≃ ↥A₀ ⊕ ↥A₁ :=
    { toFun := fun x ↦ if hx0 : x.1 ∈ A₀ then Sum.inl ⟨x.1, hx0⟩
        else Sum.inr ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx0⟩
      invFun := Sum.elim
        (fun x ↦ ⟨x.1, Finset.mem_union_left A₁ x.2⟩)
        (fun x ↦ ⟨x.1, Finset.mem_union_right A₀ x.2⟩)
      left_inv := fun x ↦ by
        dsimp only
        split_ifs <;> rfl
      right_inv := by
        rintro (x | x)
        · simp [x.2]
        · have hx0 : x.1 ∉ A₀ := Finset.disjoint_right.mp hA x.2
          simp [hx0] }
  let uB : ↥(B₀ ∪ B₁) ≃ ↥B₀ ⊕ ↥B₁ :=
    { toFun := fun x ↦ if hx0 : x.1 ∈ B₀ then Sum.inl ⟨x.1, hx0⟩
        else Sum.inr ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx0⟩
      invFun := Sum.elim
        (fun x ↦ ⟨x.1, Finset.mem_union_left B₁ x.2⟩)
        (fun x ↦ ⟨x.1, Finset.mem_union_right B₀ x.2⟩)
      left_inv := fun x ↦ by
        dsimp only
        split_ifs <;> rfl
      right_inv := by
        rintro (x | x)
        · simp [x.2]
        · have hx0 : x.1 ∉ B₀ := Finset.disjoint_right.mp hB x.2
          simp [hx0] }
  let e : {x : α // x ∈ A₀ ∪ A₁} ≃ {x : α // x ∈ B₀ ∪ B₁} :=
    uA.trans ((Equiv.sumCongr he0 he1).trans uB.symm)
  refine ⟨e.extendSubtype, ⟨?_, ?_⟩⟩
  · intro x
    by_cases hx0 : x ∈ A₀
    · have hxu : x ∈ A₀ ∪ A₁ := Finset.mem_union_left A₁ hx0
      rw [e.extendSubtype_apply_of_mem x hxu]
      simp [e, uA, uB, hx0, (he0 ⟨x, hx0⟩).2]
    · constructor
      · intro hσ
        by_cases hx1 : x ∈ A₁
        · have hxu : x ∈ A₀ ∪ A₁ := Finset.mem_union_right A₀ hx1
          rw [e.extendSubtype_apply_of_mem x hxu] at hσ
          have hmem1 : (he1 ⟨x, hx1⟩).1 ∈ B₁ := (he1 ⟨x, hx1⟩).2
          have hval : (e ⟨x, hxu⟩).1 = (he1 ⟨x, hx1⟩).1 := by simp [e, uA, uB, hx0]
          rw [hval] at hσ
          exact (Finset.disjoint_left.mp hB hσ hmem1).elim
        · have hnot : x ∉ A₀ ∪ A₁ := by simp [hx0, hx1]
          have hnotB : e.extendSubtype x ∉ B₀ ∪ B₁ := e.extendSubtype_not_mem x hnot
          exact (hnotB (Finset.mem_union_left B₁ hσ)).elim
      · intro hx0'
        exact (hx0 hx0').elim
  · intro x
    by_cases hx1 : x ∈ A₁
    · have hx0 : x ∉ A₀ := Finset.disjoint_right.mp hA hx1
      have hxu : x ∈ A₀ ∪ A₁ := Finset.mem_union_right A₀ hx1
      rw [e.extendSubtype_apply_of_mem x hxu]
      simp [e, uA, uB, hx0, hx1, (he1 ⟨x, hx1⟩).2]
    · constructor
      · intro hσ
        by_cases hx0 : x ∈ A₀
        · have hxu : x ∈ A₀ ∪ A₁ := Finset.mem_union_left A₁ hx0
          rw [e.extendSubtype_apply_of_mem x hxu] at hσ
          have hmem0 : (he0 ⟨x, hx0⟩).1 ∈ B₀ := (he0 ⟨x, hx0⟩).2
          have hval : (e ⟨x, hxu⟩).1 = (he0 ⟨x, hx0⟩).1 := by simp [e, uA, uB, hx0]
          rw [hval] at hσ
          exact (Finset.disjoint_left.mp hB hmem0 hσ).elim
        · have hnot : x ∉ A₀ ∪ A₁ := by simp [hx0, hx1]
          have hnotB : e.extendSubtype x ∉ B₀ ∪ B₁ := e.extendSubtype_not_mem x hnot
          exact (hnotB (Finset.mem_union_right B₀ hσ)).elim
      · intro hx1'
        exact (hx1 hx1').elim

/-- **Single-block symmetry of `segmentMissEvent`**: whenever segment `i` fits inside `Fin n` on
the bottom (`(i + 1) * t ≤ n`) and `Fin k` on the top (`(i + 1) * s ≤ k`), its miss probability
under `uniformInjectionMeasure k n` equals that of segment `0`. -/
theorem uniformInjectionMeasure_real_segmentMissEvent_eq {k n t s i : ℕ}
    (hit : (i + 1) * t ≤ n) (his : (i + 1) * s ≤ k) :
    (uniformInjectionMeasure k n).real (segmentMissEvent k n t s i) =
      (uniformInjectionMeasure k n).real (segmentMissEvent k n t s 0) := by
  have h0t : (0 + 1) * t ≤ n :=
    (Nat.mul_le_mul_right t (Nat.succ_le_succ (Nat.zero_le i))).trans hit
  have h0s : (0 + 1) * s ≤ k :=
    (Nat.mul_le_mul_right s (Nat.succ_le_succ (Nat.zero_le i))).trans his
  obtain ⟨σ, hσ, -⟩ := exists_perm_map_disjoint_pair
    (A₀ := segmentBlock n t 0) (A₁ := ∅) (B₀ := segmentBlock n t i) (B₁ := ∅)
    (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
    ((card_segmentBlock h0t).trans (card_segmentBlock hit).symm) rfl
  obtain ⟨τ, hτ, -⟩ := exists_perm_map_disjoint_pair
    (A₀ := segmentBlock k s 0) (A₁ := ∅) (B₀ := segmentBlock k s i) (B₁ := ∅)
    (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
    ((card_segmentBlock h0s).trans (card_segmentBlock his).symm) rfl
  rw [segmentMissEvent_eq_avoid_segmentBlock, segmentMissEvent_eq_avoid_segmentBlock]
  refine (uniformInjectionMeasure_real_congr_equiv (Equiv.embeddingCongr σ τ) fun π ↦ ?_).symm
  simp only [Set.mem_ofPred_eq, Equiv.embeddingCongr_apply]
  constructor
  · intro h z hz0
    have hσz : σ z ∈ segmentBlock n t i := (hσ z).mpr hz0
    have havoid := h (σ z) hσz
    simpa [hτ (π z)] using havoid
  · intro h z hzi
    have hz0 : σ.symm z ∈ segmentBlock n t 0 := by
      rw [← hσ (σ.symm z), σ.apply_symm_apply]
      exact hzi
    exact fun hmem ↦ h (σ.symm z) hz0 ((hτ (π (σ.symm z))).mp hmem)

/-- **Distinct-pair symmetry of `segmentMissEvent`**: for any distinct segment indices `i ≠ j`
whose bottom and top segments fit inside `Fin n` and `Fin k`, the joint miss probability of
segments `i` and `j` equals that of segments `0` and `1`. -/
theorem uniformInjectionMeasure_real_segmentMissEvent_inter_eq {k n t s i j : ℕ}
    (hij : i ≠ j) (hit : (i + 1) * t ≤ n) (hjt : (j + 1) * t ≤ n)
    (his : (i + 1) * s ≤ k) (hjs : (j + 1) * s ≤ k) :
    (uniformInjectionMeasure k n).real
        (segmentMissEvent k n t s i ∩ segmentMissEvent k n t s j) =
      (uniformInjectionMeasure k n).real
        (segmentMissEvent k n t s 0 ∩ segmentMissEvent k n t s 1) := by
  have h1_le : 1 ≤ max i j := by omega
  have hmaxt : (max i j + 1) * t ≤ n := by
    rcases le_total i j with h | h
    · simpa [max_eq_right h] using hjt
    · simpa [max_eq_left h] using hit
  have h1t : (1 + 1) * t ≤ n := (Nat.mul_le_mul_right t (Nat.succ_le_succ h1_le)).trans hmaxt
  have h0t : (0 + 1) * t ≤ n := (Nat.mul_le_mul_right t (by decide)).trans h1t
  have hmaxs : (max i j + 1) * s ≤ k := by
    rcases le_total i j with h | h
    · simpa [max_eq_right h] using hjs
    · simpa [max_eq_left h] using his
  have h1s : (1 + 1) * s ≤ k := (Nat.mul_le_mul_right s (Nat.succ_le_succ h1_le)).trans hmaxs
  have h0s : (0 + 1) * s ≤ k := (Nat.mul_le_mul_right s (by decide)).trans h1s
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_map_disjoint_pair
    (disjoint_segmentBlock (m := n) (L := t) zero_ne_one)
    (disjoint_segmentBlock (m := n) (L := t) hij)
    ((card_segmentBlock h0t).trans (card_segmentBlock hit).symm)
    ((card_segmentBlock h1t).trans (card_segmentBlock hjt).symm)
  obtain ⟨τ, hτ0, hτ1⟩ := exists_perm_map_disjoint_pair
    (disjoint_segmentBlock (m := k) (L := s) zero_ne_one)
    (disjoint_segmentBlock (m := k) (L := s) hij)
    ((card_segmentBlock h0s).trans (card_segmentBlock his).symm)
    ((card_segmentBlock h1s).trans (card_segmentBlock hjs).symm)
  simp only [segmentMissEvent_eq_avoid_segmentBlock]
  refine (uniformInjectionMeasure_real_congr_equiv (Equiv.embeddingCongr σ τ) fun π ↦ ?_).symm
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Equiv.embeddingCongr_apply]
  constructor
  · rintro ⟨hi, hj⟩
    exact ⟨fun z hz0 ↦ by simpa [hτ0 (π z)] using hi (σ z) ((hσ0 z).mpr hz0),
      fun z hz1 ↦ by simpa [hτ1 (π z)] using hj (σ z) ((hσ1 z).mpr hz1)⟩
  · rintro ⟨h0, h1⟩
    refine ⟨fun z hzi ↦ ?_, fun z hzj ↦ ?_⟩
    · have hz0 : σ.symm z ∈ segmentBlock n t 0 := by
        rw [← hσ0 (σ.symm z), σ.apply_symm_apply]; exact hzi
      exact fun hmem ↦ h0 (σ.symm z) hz0 ((hτ0 (π (σ.symm z))).mp hmem)
    · have hz1 : σ.symm z ∈ segmentBlock n t 1 := by
        rw [← hσ1 (σ.symm z), σ.apply_symm_apply]; exact hzj
      exact fun hmem ↦ h1 (σ.symm z) hz1 ((hτ1 (π (σ.symm z))).mp hmem)

/-- **Exact first-segment miss probability**: for `t ≤ n`, `n ≤ k`, and `s ≤ k`,
`(uniformInjectionMeasure k n).real (segmentMissEvent k n t s 0) =
  ((k - s).descFactorial t : ℝ) / k.descFactorial t`. -/
theorem uniformInjectionMeasure_real_segmentMissEvent_zero {k n t s : ℕ}
    (htn : t ≤ n) (hnk : n ≤ k) (hsk : s ≤ k) :
    (uniformInjectionMeasure k n).real (segmentMissEvent k n t s 0) =
      ((k - s).descFactorial t : ℝ) / (k.descFactorial t : ℝ) := by
  rw [segmentMissEvent_eq_avoid_segmentBlock, uniformInjectionMeasure_real_avoid_finset hnk,
    card_segmentBlock (m := k) (L := s) (i := 0) (by simpa using hsk),
    card_segmentBlock (m := n) (L := t) (i := 0) (by simpa using htn)]

/-- **Unconditional sharp exponential upper bound on `segmentMissEvent _ _ _ _ 0`**: for `t ≤ n`,
`n ≤ k`, `s ≤ k`, and `1 ≤ k`,
`(uniformInjectionMeasure k n).real (segmentMissEvent k n t s 0) ≤ exp (-(s * t : ℝ) / k)`. -/
theorem uniformInjectionMeasure_real_segmentMissEvent_zero_le_exp {k n t s : ℕ}
    (htn : t ≤ n) (hnk : n ≤ k) (hsk : s ≤ k) (hk1 : 1 ≤ k) :
    (uniformInjectionMeasure k n).real (segmentMissEvent k n t s 0) ≤
      Real.exp (-(s * t : ℝ) / (k : ℝ)) := by
  rw [uniformInjectionMeasure_real_segmentMissEvent_zero htn hnk hsk]
  exact descFactorial_div_descFactorial_le_exp_neg hk1 (htn.trans hnk)

/-- **Upper bound on `segmentMissEvent _ _ _ _ 0` with quadratic remainder**: for `t ≤ n`, `n ≤ k`,
`s ≤ k`, and `1 ≤ k`,
`(uniformInjectionMeasure k n).real (segmentMissEvent k n t s 0) ≤
  exp (-(s * t : ℝ) / k + 4 * ((s + t : ℝ) ^ 2 * t) / k ^ 2)`. -/
theorem uniformInjectionMeasure_real_segmentMissEvent_zero_le_exp_add {k n t s : ℕ}
    (htn : t ≤ n) (hnk : n ≤ k) (hsk : s ≤ k) (hk1 : 1 ≤ k) :
    (uniformInjectionMeasure k n).real (segmentMissEvent k n t s 0) ≤
      Real.exp (-(s * t : ℝ) / (k : ℝ) + 4 * ((s + t : ℝ) ^ 2 * t) / (k : ℝ) ^ 2) := by
  refine (uniformInjectionMeasure_real_segmentMissEvent_zero_le_exp htn hnk hsk hk1).trans
    (Real.exp_le_exp.mpr ?_)
  have hrem : (0 : ℝ) ≤ 4 * ((s + t : ℝ) ^ 2 * t) / (k : ℝ) ^ 2 := by positivity
  linarith

/-- **Lower bound on `segmentMissEvent _ _ _ _ 0` under `(s + t) / k ≤ 1 / 4`**: for integers
`1 ≤ t ≤ n ≤ k` and `1 ≤ s ≤ k` satisfying `((s + t : ℝ) / k) ≤ 1 / 4`,
`exp (-(s * t : ℝ) / k - 8 * ((s + t : ℝ) ^ 2 * t) / k ^ 2) ≤
  (uniformInjectionMeasure k n).real (segmentMissEvent k n t s 0)`. -/
theorem exp_le_uniformInjectionMeasure_real_segmentMissEvent_zero_of_le_quarter {k n t s : ℕ}
    (ht1 : 1 ≤ t) (htn : t ≤ n) (hnk : n ≤ k)
    (hs1 : 1 ≤ s) (hsk : s ≤ k) (hstk : ((s + t : ℝ) / (k : ℝ)) ≤ 1 / 4) :
    Real.exp (-(s * t : ℝ) / (k : ℝ) - 8 * ((s + t : ℝ) ^ 2 * t) / (k : ℝ) ^ 2) ≤
      (uniformInjectionMeasure k n).real (segmentMissEvent k n t s 0) := by
  have hk1 : 1 ≤ k := hs1.trans hsk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hst_real : (s : ℝ) + t ≤ 1 / 4 * k := (div_le_iff₀ hk_pos).mp hstk
  have hst_nat : s + t ≤ k := by
    have hle : ((s + t : ℕ) : ℝ) ≤ k := by push_cast; linarith
    exact_mod_cast hle
  rw [uniformInjectionMeasure_real_segmentMissEvent_zero htn hnk hsk,
    descFactorial_div_descFactorial_eq_prod hst_nat]
  have hterm : ∀ j ∈ Finset.range t,
      Real.exp (-(s : ℝ) / k - 8 * (s + t : ℝ) ^ 2 / (k : ℝ) ^ 2) ≤
        (((k : ℝ) - s - j) / ((k : ℝ) - j)) := by
    intro j hj
    have hj_le : j ≤ t - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
    have hj_real : (j : ℝ) ≤ (t : ℝ) - 1 := by
      calc
        (j : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hj_le
        _ = (t : ℝ) - 1 := by rw [Nat.cast_sub ht1, Nat.cast_one]
    have hkj_lb : (3 / 4 : ℝ) * k ≤ (k : ℝ) - j := by linarith [Nat.cast_nonneg (α := ℝ) s]
    have hkj_pos : (0 : ℝ) < (k : ℝ) - j := by linarith
    set u : ℝ := (s : ℝ) / ((k : ℝ) - j)
    have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg s) hkj_pos.le
    have hu_le : u ≤ (4 / 3 : ℝ) * ((s : ℝ) / k) := by
      have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg s) (by positivity) hkj_lb
      calc
        u ≤ (s : ℝ) / ((3 / 4 : ℝ) * k) := hdiv
        _ = (4 / 3 : ℝ) * ((s : ℝ) / k) := by ring
    have hu_half : u ≤ 1 / 2 := by
      have hsk_quarter : (s : ℝ) / k ≤ 1 / 4 := by
        rw [div_le_iff₀ hk_pos]
        linarith [Nat.cast_nonneg (α := ℝ) t]
      linarith
    have hsplit : (((k : ℝ) - s - j) / ((k : ℝ) - j)) = 1 - u := by
      dsimp only [u]
      field_simp [hkj_pos.ne']
      ring
    have hudiff : u - (s : ℝ) / k ≤ (4 / 3 : ℝ) * ((s : ℝ) * t) / (k : ℝ) ^ 2 := by
      have heq : u - (s : ℝ) / k = ((s : ℝ) * j) / ((k : ℝ) * ((k : ℝ) - j)) := by
        dsimp only [u]
        field_simp [hk_pos.ne', hkj_pos.ne']
        ring
      have hden_lb : (3 / 4 : ℝ) * (k : ℝ) ^ 2 ≤ (k : ℝ) * ((k : ℝ) - j) := by nlinarith
      have hnum_ub : (s : ℝ) * j ≤ (s : ℝ) * t :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg s)
      rw [heq]
      calc
        ((s : ℝ) * j) / ((k : ℝ) * ((k : ℝ) - j))
          ≤ ((s : ℝ) * t) / ((k : ℝ) * ((k : ℝ) - j)) :=
            div_le_div_of_nonneg_right hnum_ub (by positivity)
        _ ≤ ((s : ℝ) * t) / ((3 / 4 : ℝ) * (k : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb
        _ = (4 / 3 : ℝ) * ((s : ℝ) * t) / (k : ℝ) ^ 2 := by ring
    have husq : u ^ 2 ≤ (16 / 9 : ℝ) * (s : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
      have hsq := mul_self_le_mul_self hu0 hu_le
      calc
        u ^ 2 = u * u := sq u
        _ ≤ ((4 / 3 : ℝ) * ((s : ℝ) / k)) * ((4 / 3 : ℝ) * ((s : ℝ) / k)) := hsq
        _ = (16 / 9 : ℝ) * (s : ℝ) ^ 2 / (k : ℝ) ^ 2 := by ring
    have hquad : (4 / 3 : ℝ) * ((s : ℝ) * t) / (k : ℝ) ^ 2 +
        (16 / 9 : ℝ) * (s : ℝ) ^ 2 / (k : ℝ) ^ 2 ≤
          8 * (s + t : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg (k : ℝ))
      have hs_nn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      nlinarith [sq_nonneg (s : ℝ), sq_nonneg (t : ℝ), mul_nonneg hs_nn ht_nn]
    have hneg_s : -(s : ℝ) / (k : ℝ) = -((s : ℝ) / k) := by ring
    rw [hsplit]
    exact (Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_sub_sq_le_one_sub hu0 hu_half)
  calc
    Real.exp (-(s * t : ℝ) / (k : ℝ) - 8 * ((s + t : ℝ) ^ 2 * t) / (k : ℝ) ^ 2)
      = ∏ _j ∈ Finset.range t, Real.exp (-(s : ℝ) / k - 8 * (s + t : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
          rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
          congr 1
          ring
    _ ≤ ∏ j ∈ Finset.range t, (((k : ℝ) - s - j) / ((k : ℝ) - j)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hterm

/-- **Lower bound on `segmentMissEvent _ _ _ _ 0` under `(s + t) / k ≤ 1 / 8`**: for integers
`1 ≤ t ≤ n ≤ k` and `1 ≤ s ≤ k` satisfying `((s + t : ℝ) / k) ≤ 1 / 8`,
`exp (-(s * t : ℝ) / k - 8 * ((s + t : ℝ) ^ 2 * t) / k ^ 2) ≤
  (uniformInjectionMeasure k n).real (segmentMissEvent k n t s 0)`. -/
theorem exp_le_uniformInjectionMeasure_real_segmentMissEvent_zero {k n t s : ℕ}
    (ht1 : 1 ≤ t) (htn : t ≤ n) (hnk : n ≤ k)
    (hs1 : 1 ≤ s) (hsk : s ≤ k) (hstk : ((s + t : ℝ) / (k : ℝ)) ≤ 1 / 8) :
    Real.exp (-(s * t : ℝ) / (k : ℝ) - 8 * ((s + t : ℝ) ^ 2 * t) / (k : ℝ) ^ 2) ≤
      (uniformInjectionMeasure k n).real (segmentMissEvent k n t s 0) :=
  exp_le_uniformInjectionMeasure_real_segmentMissEvent_zero_of_le_quarter ht1 htn hnk hs1 hsk
    (hstk.trans (by norm_num))

/-- **Two-sided exponential bounds on `segmentMissEvent _ _ _ _ 0`**: for integers `1 ≤ t ≤ n ≤ k`
and `1 ≤ s ≤ k` satisfying `((s + t : ℝ) / k) ≤ 1 / 8`,
`exp (-(s * t : ℝ) / k - 8 * ((s + t : ℝ) ^ 2 * t) / k ^ 2) ≤ P(A_1^c) ≤
  exp (-(s * t : ℝ) / k + 4 * ((s + t : ℝ) ^ 2 * t) / k ^ 2)`. -/
theorem exp_le_and_le_exp_segmentMissEvent_zero {k n t s : ℕ}
    (ht1 : 1 ≤ t) (htn : t ≤ n) (hnk : n ≤ k)
    (hs1 : 1 ≤ s) (hsk : s ≤ k) (hstk : ((s + t : ℝ) / (k : ℝ)) ≤ 1 / 8) :
    Real.exp (-(s * t : ℝ) / (k : ℝ) - 8 * ((s + t : ℝ) ^ 2 * t) / (k : ℝ) ^ 2) ≤
        (uniformInjectionMeasure k n).real (segmentMissEvent k n t s 0) ∧
      (uniformInjectionMeasure k n).real (segmentMissEvent k n t s 0) ≤
        Real.exp (-(s * t : ℝ) / (k : ℝ) + 4 * ((s + t : ℝ) ^ 2 * t) / (k : ℝ) ^ 2) :=
  ⟨exp_le_uniformInjectionMeasure_real_segmentMissEvent_zero ht1 htn hnk hs1 hsk hstk,
   uniformInjectionMeasure_real_segmentMissEvent_zero_le_exp_add htn hnk hsk (hs1.trans hsk)⟩

private def splitFiber {k n : ℕ} (B : Finset (Fin n)) (U_avoid U_hit : Finset (Fin k))
    (Q : Finset (Fin n)) : Set (Fin n ↪ Fin k) :=
  {π : Fin n ↪ Fin k | (∀ z ∈ Q, π z ∈ U_hit) ∧
    (∀ z ∈ B \ Q, π z ∈ (U_avoid ∪ U_hit)ᶜ)}

private lemma biUnion_splitFiber_eq {k n : ℕ} (B : Finset (Fin n))
    {U_avoid U_hit : Finset (Fin k)} (hdisjU : Disjoint U_avoid U_hit) :
    (⋃ Q ∈ B.powerset, splitFiber B U_avoid U_hit Q) =
      {π : Fin n ↪ Fin k | ∀ z ∈ B, π z ∉ U_avoid} := by
  classical
  ext π
  simp only [Set.mem_iUnion, Finset.mem_powerset, Set.mem_ofPred_eq, splitFiber, Finset.mem_sdiff,
    Finset.mem_compl, Finset.mem_union, not_or]
  constructor
  · rintro ⟨Q, _, hQ, hBQ⟩ z hzB
    by_cases hzQ : z ∈ Q
    · exact Finset.disjoint_right.mp hdisjU (hQ z hzQ)
    · exact (hBQ z ⟨hzB, hzQ⟩).1
  · intro hπ
    refine ⟨B.filter (fun z ↦ π z ∈ U_hit), Finset.filter_subset _ B, ?_, ?_⟩
    · intro z hz
      exact (Finset.mem_filter.mp hz).2
    · rintro z ⟨hzB, hzQ⟩
      have hnot_hit : π z ∉ U_hit := fun hh ↦ hzQ (Finset.mem_filter.mpr ⟨hzB, hh⟩)
      exact ⟨hπ z hzB, hnot_hit⟩

private lemma pairwiseDisjoint_splitFiber {k n : ℕ} (B : Finset (Fin n))
    (U_avoid U_hit : Finset (Fin k)) :
    (↑B.powerset : Set (Finset (Fin n))).PairwiseDisjoint (splitFiber B U_avoid U_hit) := by
  classical
  intro Q₁ hQ₁ Q₂ hQ₂ hne
  change Disjoint (splitFiber B U_avoid U_hit Q₁) (splitFiber B U_avoid U_hit Q₂)
  rw [Set.disjoint_left]
  intro π h₁ h₂
  apply hne
  have hs₁ : Q₁ ⊆ B := Finset.mem_powerset.mp hQ₁
  have hs₂ : Q₂ ⊆ B := Finset.mem_powerset.mp hQ₂
  ext z
  constructor
  · intro hz₁
    by_contra hz₂
    have hhit : π z ∈ U_hit := h₁.1 z hz₁
    have hcomp : π z ∈ (U_avoid ∪ U_hit)ᶜ := h₂.2 z (Finset.mem_sdiff.mpr ⟨hs₁ hz₁, hz₂⟩)
    exact (Finset.mem_compl.mp hcomp) (Finset.mem_union_right U_avoid hhit)
  · intro hz₂
    by_contra hz₁
    have hhit : π z ∈ U_hit := h₂.1 z hz₂
    have hcomp : π z ∈ (U_avoid ∪ U_hit)ᶜ := h₁.2 z (Finset.mem_sdiff.mpr ⟨hs₂ hz₂, hz₁⟩)
    exact (Finset.mem_compl.mp hcomp) (Finset.mem_union_right U_avoid hhit)

private lemma measureReal_splitFiber {k n : ℕ} (hnk : n ≤ k)
    (B : Finset (Fin n)) {U_avoid U_hit : Finset (Fin k)} (hdisjU : Disjoint U_avoid U_hit)
    {Q : Finset (Fin n)} (hQ : Q ⊆ B) :
    (uniformInjectionMeasure k n).real (splitFiber B U_avoid U_hit Q) =
      ((U_hit.card.descFactorial Q.card : ℝ) *
        ((k - (U_avoid.card + U_hit.card)).descFactorial (B.card - Q.card) : ℝ)) /
        (k.descFactorial B.card : ℝ) := by
  classical
  let D : Bool → Finset (Fin n) := fun b ↦ if b then Q else B \ Q
  let R : Bool → Finset (Fin k) := fun b ↦ if b then U_hit else (U_avoid ∪ U_hit)ᶜ
  have hD : Pairwise fun b₁ b₂ ↦ Disjoint (D b₁) (D b₂) := by
    intro b₁ b₂ hne
    cases b₁ <;> cases b₂
    · exact (hne rfl).elim
    · exact disjoint_sdiff_self_left
    · exact disjoint_sdiff_self_right
    · exact (hne rfl).elim
  have hR : Pairwise fun b₁ b₂ ↦ Disjoint (R b₁) (R b₂) := by
    intro b₁ b₂ hne
    cases b₁ <;> cases b₂
    · exact (hne rfl).elim
    · exact disjoint_compl_left.mono_right Finset.subset_union_right
    · exact disjoint_compl_right.mono_left Finset.subset_union_right
    · exact (hne rfl).elim
  have hset : splitFiber B U_avoid U_hit Q =
      {π : Fin n ↪ Fin k | ∀ b : Bool, ∀ z ∈ D b, π z ∈ R b} := by
    ext π
    simp [splitFiber, D, R, Bool.forall_bool, and_comm]
  rw [hset, uniformInjectionMeasure_real_mapsTo_disjoint hnk D hD R hR]
  have hcard_sdiff : (B \ Q).card = B.card - Q.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hQ]
  have hsumD : (∑ b : Bool, (D b).card) = B.card := by
    simp only [Fintype.sum_bool, D, ↓reduceIte, Bool.false_eq_true, hcard_sdiff]
    exact Nat.add_sub_of_le (Finset.card_le_card hQ)
  have hprodR : (∏ b : Bool, ((R b).card.descFactorial (D b).card : ℝ)) =
      (U_hit.card.descFactorial Q.card : ℝ) *
        ((k - (U_avoid.card + U_hit.card)).descFactorial (B.card - Q.card) : ℝ) := by
    simp only [Fintype.prod_bool, D, R, ↓reduceIte, Bool.false_eq_true, hcard_sdiff,
      Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisjU]
  rw [hsumD, hprodR]

private lemma measureReal_splitFiber_inter {k n : ℕ} (hnk : n ≤ k)
    {B₀ B₁ : Finset (Fin n)} (hdisjB : Disjoint B₀ B₁)
    {S₀ S₁ : Finset (Fin k)} (hdisjS : Disjoint S₀ S₁)
    {Q₁ Q₂ : Finset (Fin n)} (hQ₁ : Q₁ ⊆ B₀) (hQ₂ : Q₂ ⊆ B₁) :
    (uniformInjectionMeasure k n).real
        (splitFiber B₀ S₀ S₁ Q₁ ∩ splitFiber B₁ S₁ S₀ Q₂) =
      ((S₁.card.descFactorial Q₁.card : ℝ) * (S₀.card.descFactorial Q₂.card : ℝ) *
        ((k - (S₀.card + S₁.card)).descFactorial
          ((B₀.card - Q₁.card) + (B₁.card - Q₂.card)) : ℝ)) /
        (k.descFactorial (B₀.card + B₁.card) : ℝ) := by
  classical
  let D : Fin 3 → Finset (Fin n)
    | 0 => Q₁
    | 1 => Q₂
    | 2 => (B₀ \ Q₁) ∪ (B₁ \ Q₂)
  let R : Fin 3 → Finset (Fin k)
    | 0 => S₁
    | 1 => S₀
    | 2 => (S₀ ∪ S₁)ᶜ
  have hQ₁₂ : Disjoint Q₁ Q₂ := hdisjB.mono hQ₁ hQ₂
  have hdiff₁₂ : Disjoint (B₀ \ Q₁) (B₁ \ Q₂) :=
    hdisjB.mono Finset.sdiff_subset Finset.sdiff_subset
  have hD : Pairwise fun i j ↦ Disjoint (D i) (D j) := by
    intro i j hne
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact hQ₁₂
    · exact Finset.disjoint_union_right.mpr
        ⟨disjoint_sdiff_self_right, hdisjB.mono hQ₁ Finset.sdiff_subset⟩
    · exact hQ₁₂.symm
    · exact (hne rfl).elim
    · exact Finset.disjoint_union_right.mpr
        ⟨hdisjB.symm.mono hQ₂ Finset.sdiff_subset, disjoint_sdiff_self_right⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨disjoint_sdiff_self_left, (hdisjB.mono hQ₁ Finset.sdiff_subset).symm⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨(hdisjB.symm.mono hQ₂ Finset.sdiff_subset).symm, disjoint_sdiff_self_left⟩
    · exact (hne rfl).elim
  have hR : Pairwise fun i j ↦ Disjoint (R i) (R j) := by
    intro i j hne
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact hdisjS.symm
    · exact disjoint_compl_right.mono_left Finset.subset_union_right
    · exact hdisjS
    · exact (hne rfl).elim
    · exact disjoint_compl_right.mono_left Finset.subset_union_left
    · exact disjoint_compl_left.mono_right Finset.subset_union_right
    · exact disjoint_compl_left.mono_right Finset.subset_union_left
    · exact (hne rfl).elim
  have hD2 : D 2 = (B₀ \ Q₁) ∪ (B₁ \ Q₂) := rfl
  have hR2 : R 2 = (S₀ ∪ S₁)ᶜ := rfl
  have hset : splitFiber B₀ S₀ S₁ Q₁ ∩ splitFiber B₁ S₁ S₀ Q₂ =
      {π : Fin n ↪ Fin k | ∀ r : Fin 3, ∀ z ∈ D r, π z ∈ R r} := by
    ext π
    have hcomm : S₁ ∪ S₀ = S₀ ∪ S₁ := Finset.union_comm S₁ S₀
    simp only [Set.mem_inter_iff, splitFiber, Set.mem_ofPred_eq, hcomm]
    constructor
    · rintro ⟨⟨hQ₁_hit, hB₀_av⟩, ⟨hQ₂_hit, hB₁_av⟩⟩ r z hz
      fin_cases r
      · exact hQ₁_hit z hz
      · exact hQ₂_hit z hz
      · rcases Finset.mem_union.mp hz with hz₀ | hz₁
        · exact hB₀_av z hz₀
        · exact hB₁_av z hz₁
    · intro hall
      exact ⟨⟨hall 0, fun z hz ↦ hall 2 z (by rw [hD2]; exact Finset.mem_union_left _ hz)⟩,
        ⟨hall 1, fun z hz ↦ hall 2 z (by rw [hD2]; exact Finset.mem_union_right _ hz)⟩⟩
  rw [hset, uniformInjectionMeasure_real_mapsTo_disjoint hnk D hD R hR]
  have hcard_sdiff₁ : (B₀ \ Q₁).card = B₀.card - Q₁.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hQ₁]
  have hcard_sdiff₂ : (B₁ \ Q₂).card = B₁.card - Q₂.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hQ₂]
  have hcard2 : ((B₀ \ Q₁) ∪ (B₁ \ Q₂)).card = (B₀.card - Q₁.card) + (B₁.card - Q₂.card) := by
    rw [Finset.card_union_of_disjoint hdiff₁₂, hcard_sdiff₁, hcard_sdiff₂]
  have hsumD : (∑ r : Fin 3, (D r).card) = B₀.card + B₁.card := by
    rw [Fin.sum_univ_three]
    change Q₁.card + Q₂.card + ((B₀ \ Q₁) ∪ (B₁ \ Q₂)).card = B₀.card + B₁.card
    rw [hcard2]
    have hc₁ : Q₁.card ≤ B₀.card := Finset.card_le_card hQ₁
    have hc₂ : Q₂.card ≤ B₁.card := Finset.card_le_card hQ₂
    omega
  have hprodR : (∏ r : Fin 3, ((R r).card.descFactorial (D r).card : ℝ)) =
      (S₁.card.descFactorial Q₁.card : ℝ) * (S₀.card.descFactorial Q₂.card : ℝ) *
        ((k - (S₀.card + S₁.card)).descFactorial
          ((B₀.card - Q₁.card) + (B₁.card - Q₂.card)) : ℝ) := by
    rw [Fin.prod_univ_three]
    change (S₁.card.descFactorial Q₁.card : ℝ) * (S₀.card.descFactorial Q₂.card : ℝ) *
      (((S₀ ∪ S₁)ᶜ).card.descFactorial ((B₀ \ Q₁) ∪ (B₁ \ Q₂)).card : ℝ) = _
    rw [hcard2, Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisjS]
  rw [hsumD, hprodR]

/-- **Joint two-segment miss upper bound (`P(A_1^c ∩ A_2^c) ≤ P(A_1^c) P(A_2^c) exp (5 t^2 / k)`)**:
for integers `1 ≤ t ≤ n ≤ k` and `1 ≤ s ≤ k` satisfying `((s + t : ℝ) / k) ≤ 1 / 8`,
`(uniformInjectionMeasure k n).real (segmentMissEvent k n t s 0 ∩ segmentMissEvent k n t s 1) ≤
  (uniformInjectionMeasure k n).real (segmentMissEvent k n t s 0) *
    (uniformInjectionMeasure k n).real (segmentMissEvent k n t s 1) * exp (5 * (t : ℝ) ^ 2 / k)`.
-/
theorem uniformInjectionMeasure_real_segmentMissEvent_zero_inter_one_le {k n t s : ℕ}
    (ht1 : 1 ≤ t) (htn : t ≤ n) (hnk : n ≤ k)
    (hs1 : 1 ≤ s) (hsk : s ≤ k) (hstk : ((s + t : ℝ) / (k : ℝ)) ≤ 1 / 8) :
    (uniformInjectionMeasure k n).real
        (segmentMissEvent k n t s 0 ∩ segmentMissEvent k n t s 1) ≤
      (uniformInjectionMeasure k n).real (segmentMissEvent k n t s 0) *
        (uniformInjectionMeasure k n).real (segmentMissEvent k n t s 1) *
        Real.exp (5 * (t : ℝ) ^ 2 / (k : ℝ)) := by
  classical
  have : IsProbabilityMeasure (uniformInjectionMeasure k n) :=
    isProbabilityMeasure_uniformInjectionMeasure hnk
  have hk1 : 1 ≤ k := hs1.trans hsk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hst_real : (s : ℝ) + t ≤ 1 / 8 * k := (div_le_iff₀ hk_pos).mp hstk
  have h2s_le : 2 * s ≤ k := by
    have hreal : (2 * s : ℝ) ≤ k := by
      have ht_pos : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht1
      linarith [Nat.cast_nonneg (α := ℝ) s]
    exact_mod_cast hreal
  have h2t_le : 2 * t ≤ k := by
    have hreal : (2 * t : ℝ) ≤ k := by
      have hs_pos : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs1
      linarith [Nat.cast_nonneg (α := ℝ) t]
    exact_mod_cast hreal
  set B₀ : Finset (Fin n) := segmentBlock n t 0
  set B₁ : Finset (Fin n) := segmentBlock n t 1
  set S₀ : Finset (Fin k) := segmentBlock k s 0
  set S₁ : Finset (Fin k) := segmentBlock k s 1
  have hB₀_card : B₀.card = t := card_segmentBlock (by simpa using htn)
  set t₂ : ℕ := B₁.card
  have ht₂_le : t₂ ≤ t := card_segmentBlock_le n t 1
  have hS₀_card : S₀.card = s := card_segmentBlock (by simpa using hsk)
  have hS₁_card : S₁.card = s := card_segmentBlock (by simpa [two_mul] using h2s_le)
  have hdisjB : Disjoint B₀ B₁ := disjoint_segmentBlock zero_ne_one
  have hdisjS : Disjoint S₀ S₁ := disjoint_segmentBlock zero_ne_one
  have hP₀ : (uniformInjectionMeasure k n).real (segmentMissEvent k n t s 0) =
      ∑ Q₁ ∈ B₀.powerset, (uniformInjectionMeasure k n).real (splitFiber B₀ S₀ S₁ Q₁) := by
    rw [segmentMissEvent_eq_avoid_segmentBlock, ← biUnion_splitFiber_eq B₀ hdisjS,
      measureReal_biUnion_finset (pairwiseDisjoint_splitFiber B₀ S₀ S₁)
        (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  have hP₁ : (uniformInjectionMeasure k n).real (segmentMissEvent k n t s 1) =
      ∑ Q₂ ∈ B₁.powerset, (uniformInjectionMeasure k n).real (splitFiber B₁ S₁ S₀ Q₂) := by
    rw [segmentMissEvent_eq_avoid_segmentBlock, ← biUnion_splitFiber_eq B₁ hdisjS.symm,
      measureReal_biUnion_finset (pairwiseDisjoint_splitFiber B₁ S₁ S₀)
        (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  have hinter_part : segmentMissEvent k n t s 0 ∩ segmentMissEvent k n t s 1 =
      ⋃ p ∈ B₀.powerset ×ˢ B₁.powerset,
        (splitFiber B₀ S₀ S₁ p.1 ∩ splitFiber B₁ S₁ S₀ p.2) := by
    rw [segmentMissEvent_eq_avoid_segmentBlock, segmentMissEvent_eq_avoid_segmentBlock,
      ← biUnion_splitFiber_eq B₀ hdisjS, ← biUnion_splitFiber_eq B₁ hdisjS.symm]
    ext π
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_product, Finset.mem_powerset,
      Prod.exists]
    exact ⟨fun ⟨⟨Q₁, hQ₁, h₁⟩, ⟨Q₂, hQ₂, h₂⟩⟩ ↦ ⟨Q₁, Q₂, ⟨hQ₁, hQ₂⟩, h₁, h₂⟩,
      fun ⟨Q₁, Q₂, ⟨hQ₁, hQ₂⟩, h₁, h₂⟩ ↦ ⟨⟨Q₁, hQ₁, h₁⟩, ⟨Q₂, hQ₂, h₂⟩⟩⟩
  have hinter_disj :
      (↑(B₀.powerset ×ˢ B₁.powerset) : Set (Finset (Fin n) × Finset (Fin n))).PairwiseDisjoint
        (fun p ↦ splitFiber B₀ S₀ S₁ p.1 ∩ splitFiber B₁ S₁ S₀ p.2) := by
    rintro ⟨Q₁, Q₂⟩ hp ⟨Q₁', Q₂'⟩ hp' hne
    rw [Finset.mem_coe, Finset.mem_product] at hp hp'
    by_cases h1 : Q₁ = Q₁'
    · have h2 : Q₂ ≠ Q₂' := fun h2 ↦ hne (Prod.ext h1 h2)
      exact (pairwiseDisjoint_splitFiber B₁ S₁ S₀ hp.2 hp'.2 h2).mono
        Set.inter_subset_right Set.inter_subset_right
    · exact (pairwiseDisjoint_splitFiber B₀ S₀ S₁ hp.1 hp'.1 h1).mono
        Set.inter_subset_left Set.inter_subset_left
  have hP₀₁ : (uniformInjectionMeasure k n).real
      (segmentMissEvent k n t s 0 ∩ segmentMissEvent k n t s 1) =
      ∑ p ∈ B₀.powerset ×ˢ B₁.powerset,
        (uniformInjectionMeasure k n).real
          (splitFiber B₀ S₀ S₁ p.1 ∩ splitFiber B₁ S₁ S₀ p.2) := by
    rw [hinter_part, measureReal_biUnion_finset hinter_disj
      (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  rw [hP₀₁, hP₀, hP₁, Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  rcases p with ⟨Q₁, Q₂⟩
  rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
  rcases hp with ⟨hQ₁, hQ₂⟩
  rw [measureReal_splitFiber_inter hnk hdisjB hdisjS hQ₁ hQ₂,
    measureReal_splitFiber hnk B₀ hdisjS hQ₁,
    measureReal_splitFiber hnk B₁ hdisjS.symm hQ₂,
    hB₀_card, hS₀_card, hS₁_card]
  set b₁ : ℕ := t - Q₁.card
  set b₂ : ℕ := t₂ - Q₂.card
  have hnum_sub : (k - (s + s)).descFactorial (b₁ + b₂) ≤
      (k - (s + s)).descFactorial b₁ * (k - (s + s)).descFactorial b₂ := by
    have hsplit : ((k - (s + s)) - b₁).descFactorial b₂ * (k - (s + s)).descFactorial b₁ =
        (k - (s + s)).descFactorial (b₁ + b₂) := by
      simpa using Nat.descFactorial_mul_descFactorial (n := k - (s + s))
        (Nat.le_add_right b₁ b₂)
    rw [← hsplit, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.descFactorial_le b₂ (Nat.sub_le _ _))
  have hden_split : (k.descFactorial (t + t₂) : ℝ) =
      (k.descFactorial t : ℝ) * ((k - t).descFactorial t₂ : ℝ) := by
    have hnat : (k - t).descFactorial t₂ * k.descFactorial t = k.descFactorial (t + t₂) := by
      simpa using Nat.descFactorial_mul_descFactorial (n := k) (Nat.le_add_right t t₂)
    rw [← hnat, Nat.cast_mul, mul_comm]
  have htt₂_half : ((t + t₂ : ℝ) / k) ≤ 1 / 2 := by
    rw [div_le_iff₀ hk_pos]
    have ht₂_real : (t₂ : ℝ) ≤ t := Nat.cast_le.mpr ht₂_le
    linarith [Nat.cast_nonneg (α := ℝ) s]
  have hf_dn := exp_le_descFactorial_div_descFactorial hk1 (b := t) (c := t₂)
    (by simpa using htt₂_half)
  have hexp_5 : Real.exp (-5 * (t : ℝ) ^ 2 / k) ≤
      Real.exp (-2 * (t * t₂ : ℝ) / k - (t₂ : ℝ) ^ 2 / k) := by
    refine Real.exp_le_exp.mpr ?_
    have ht₂_real : (t₂ : ℝ) ≤ t := Nat.cast_le.mpr ht₂_le
    have ht₂_nn : (0 : ℝ) ≤ t₂ := Nat.cast_nonneg t₂
    have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hnum_le : 2 * ((t : ℝ) * t₂) + (t₂ : ℝ) ^ 2 ≤ 5 * (t : ℝ) ^ 2 := by nlinarith
    have h1 : -2 * (t * t₂ : ℝ) / (k : ℝ) - (t₂ : ℝ) ^ 2 / (k : ℝ) =
        -(2 * ((t : ℝ) * t₂) + (t₂ : ℝ) ^ 2) / k := by ring
    have h2 : -5 * (t : ℝ) ^ 2 / (k : ℝ) = -(5 * (t : ℝ) ^ 2) / k := by ring
    rw [h1, h2]
    exact div_le_div_of_nonneg_right (by linarith) hk_pos.le
  have hkt_pos : (0 : ℝ) < (k.descFactorial t : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (htn.trans hnk))
  have hkt₂_pos : (0 : ℝ) < (k.descFactorial t₂ : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (ht₂_le.trans (htn.trans hnk)))
  have hden_lb : (k.descFactorial t : ℝ) * (k.descFactorial t₂ : ℝ) *
      Real.exp (-5 * (t : ℝ) ^ 2 / k) ≤ (k.descFactorial (t + t₂) : ℝ) := by
    have h1 : (k.descFactorial t₂ : ℝ) * Real.exp (-5 * (t : ℝ) ^ 2 / k) ≤
        ((k - t).descFactorial t₂ : ℝ) := by
      have hle := hexp_5.trans hf_dn
      rwa [le_div_iff₀ hkt₂_pos, mul_comm] at hle
    rw [hden_split, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hkt_pos.le
  have hden_pos : (0 : ℝ) < (k.descFactorial (t + t₂) : ℝ) :=
    lt_of_lt_of_le (by positivity) hden_lb
  set C : ℝ := (s.descFactorial Q₁.card : ℝ) * (s.descFactorial Q₂.card : ℝ)
  have hC_nn : 0 ≤ C := by positivity
  have hnum_real : ((k - (s + s)).descFactorial (b₁ + b₂) : ℝ) ≤
      ((k - (s + s)).descFactorial b₁ : ℝ) * ((k - (s + s)).descFactorial b₂ : ℝ) := by
    exact_mod_cast hnum_sub
  calc
    (C * ((k - (s + s)).descFactorial (b₁ + b₂) : ℝ)) / (k.descFactorial (t + t₂) : ℝ)
      ≤ (C * (((k - (s + s)).descFactorial b₁ : ℝ) * ((k - (s + s)).descFactorial b₂ : ℝ))) /
          (k.descFactorial (t + t₂) : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_real hC_nn) hden_pos.le
    _ ≤ (C * (((k - (s + s)).descFactorial b₁ : ℝ) * ((k - (s + s)).descFactorial b₂ : ℝ))) /
          ((k.descFactorial t : ℝ) * (k.descFactorial t₂ : ℝ) *
            Real.exp (-5 * (t : ℝ) ^ 2 / k)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb
    _ = ((s.descFactorial Q₁.card : ℝ) * ((k - (s + s)).descFactorial b₁ : ℝ) /
          (k.descFactorial t : ℝ)) *
        ((s.descFactorial Q₂.card : ℝ) * ((k - (s + s)).descFactorial b₂ : ℝ) /
          (k.descFactorial t₂ : ℝ)) *
        Real.exp (5 * (t : ℝ) ^ 2 / k) := by
          have hexp_inv : (Real.exp (-5 * (t : ℝ) ^ 2 / k))⁻¹ = Real.exp (5 * (t : ℝ) ^ 2 / k) := by
            rw [← Real.exp_neg]
            congr 1
            ring
          dsimp only [C]
          rw [div_eq_mul_inv (a := _ * _), mul_inv, hexp_inv]
          field_simp [hkt_pos.ne', hkt₂_pos.ne']

/-- **Non-vacuity witness at `(k, n, t, s) = (16, 4, 1, 1)`**: `Fin 4 ↪ Fin 16` is `[Nontrivial]`,
`uniformInjectionMeasure 16 4` is a probability measure, `(1 + 1 : ℝ) / 16 ≤ 1 / 8`,
`(uniformInjectionMeasure 16 4).real (segmentMissEvent 16 4 1 1 0) = 15 / 16`, and both the
two-sided single-segment bounds and the two-segment correlation bound hold on this concrete space.
-/
theorem exists_nontrivial_segmentMissEvent_witness :
    Nontrivial (Fin 4 ↪ Fin 16) ∧
      IsProbabilityMeasure (uniformInjectionMeasure 16 4) ∧
      ((1 + 1 : ℝ) / 16) ≤ 1 / 8 ∧
      (uniformInjectionMeasure 16 4).real (segmentMissEvent 16 4 1 1 0) = 15 / 16 ∧
      Real.exp (-(1 * 1 : ℝ) / 16 - 8 * ((1 + 1 : ℝ) ^ 2 * 1) / (16 : ℝ) ^ 2) ≤
        (uniformInjectionMeasure 16 4).real (segmentMissEvent 16 4 1 1 0) ∧
      (uniformInjectionMeasure 16 4).real (segmentMissEvent 16 4 1 1 0) ≤
        Real.exp (-(1 * 1 : ℝ) / 16 + 4 * ((1 + 1 : ℝ) ^ 2 * 1) / (16 : ℝ) ^ 2) ∧
      (uniformInjectionMeasure 16 4).real
          (segmentMissEvent 16 4 1 1 0 ∩ segmentMissEvent 16 4 1 1 1) ≤
        (uniformInjectionMeasure 16 4).real (segmentMissEvent 16 4 1 1 0) *
          (uniformInjectionMeasure 16 4).real (segmentMissEvent 16 4 1 1 1) *
          Real.exp (5 * (1 : ℝ) ^ 2 / 16) := by
  have hnt : Nontrivial (Fin 4 ↪ Fin 16) := by
    let shiftEmb : Fin 4 ↪ Fin 16 :=
      ⟨fun i ↦ ⟨i.1 + 1, by omega⟩,
       fun i j h ↦ Fin.ext (by have hv : i.1 + 1 = j.1 + 1 := congrArg Fin.val h; omega)⟩
    refine ⟨Fin.castLEEmb (by decide), shiftEmb, fun h ↦ ?_⟩
    have h0 := congrArg (fun f : Fin 4 ↪ Fin 16 ↦ (f 0).1) h
    simp [shiftEmb] at h0
  have hprob : IsProbabilityMeasure (uniformInjectionMeasure 16 4) :=
    isProbabilityMeasure_uniformInjectionMeasure (by decide)
  have hstk : ((1 + 1 : ℝ) / (16 : ℝ)) ≤ 1 / 8 := by norm_num
  have hexact : (uniformInjectionMeasure 16 4).real (segmentMissEvent 16 4 1 1 0) = 15 / 16 := by
    rw [uniformInjectionMeasure_real_segmentMissEvent_zero (by decide) (by decide) (by decide)]
    norm_num [Nat.descFactorial_one]
  have hpa1 := exp_le_and_le_exp_segmentMissEvent_zero (k := 16) (n := 4) (t := 1) (s := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hpa2 := uniformInjectionMeasure_real_segmentMissEvent_zero_inter_one_le
    (k := 16) (n := 4) (t := 1) (s := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  exact ⟨hnt, hprob, hstk, hexact,
    by simpa using hpa1.1, by simpa using hpa1.2, by simpa using hpa2⟩

end SegmentMissBounds

end Papers.arxiv_2301_04798
