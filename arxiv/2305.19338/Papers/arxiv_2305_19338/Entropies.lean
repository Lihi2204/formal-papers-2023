module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Zargar, "The union-closed sets
   conjecture for non-uniform distributions", arXiv:2305.19338,
   https://arxiv.org/abs/2305.19338v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2305_19338.EnlargedFamily
public import Papers.arxiv_2305_19338.Functionals

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Distribution on the Enlarged Family, Chain Rules, and `HF`

This module formalizes the uniform measure on `EnlargedFamily k m ℱ`, the maximum-entropy
inequality `basicineq`, the conditional chain rules `chain1` and `chain2`, the conditional-zero
probability measure `μ_{k,m}(i) ∈ M_{f_i(k,m)}`, and the single-coordinate conditional entropy
identity `HF` (`arXiv:2305.19338v2`, Sections 1–2).

## Source correspondence

* Section 1 (`arXiv:2305.19338v2`, lines 246–265, 274–277): `basicineq`, `chain1`, `chain2`,
  `mu_km`, `mu_km_mem_M_phi`.
* Section 2 (`arXiv:2305.19338v2`, lines 312–345): `fiber_eps_eq_zero`, `fiber_zeta_eq_one`,
  `fiber_prefix_decompose`, `HF`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_19338

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal BigOperators

section UniformDistributionAndChainRules

variable {n : ℕ} (k m : Fin n → ℕ) (ℱ : Finset (Finset (Fin n)))

/-- The uniform probability measure on the enlarged family `EnlargedFamily k m ℱ`. -/
@[expose] noncomputable def unifEnlarged (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l)
    (hne : ℱ.Nonempty) : Measure (EnlargedFamily k m ℱ) :=
  let _ : Nonempty (EnlargedFamily k m ℱ) := nonempty_enlargedFamily k m ℱ hk hm hne
  (PMF.uniformFintype (EnlargedFamily k m ℱ)).toMeasure

instance instIsProbabilityMeasureUnifEnlarged (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l)
    (hne : ℱ.Nonempty) : IsProbabilityMeasure (unifEnlarged k m ℱ hk hm hne) := by
  rw [unifEnlarged]
  infer_instance

/-- Prefix projection `x_{<i}` on `EnlargedFamily k m ℱ`. -/
@[expose] noncomputable def prefixTuple (i : Fin n) (x : EnlargedFamily k m ℱ) :
    ∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩ :=
  fun j ↦ x.1 ⟨j.val, j.isLt.trans i.isLt⟩

/-- Componentwise product coordinate `(XY)_i` on
`EnlargedFamily k m ℱ × EnlargedFamily k m ℱ`. -/
@[expose] noncomputable def mulCoord (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (i : Fin n)
    (ω : EnlargedFamily k m ℱ × EnlargedFamily k m ℱ) : Alphabet k m i :=
  alphabetMul k m i (hk i) (hm i) (ω.1.1 i) (ω.2.1 i)

/-- Componentwise product prefix `(XY)_{<i}` on
`EnlargedFamily k m ℱ × EnlargedFamily k m ℱ`. -/
@[expose] noncomputable def mulPrefix (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (i : Fin n)
    (ω : EnlargedFamily k m ℱ × EnlargedFamily k m ℱ) :
    ∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩ :=
  fun j ↦ mulCoord k m ℱ hk hm ⟨j.val, j.isLt.trans i.isLt⟩ ω

/-- Pair of prefixes `(X_{<i}, Y_{<i})` on `EnlargedFamily k m ℱ × EnlargedFamily k m ℱ`. -/
@[expose] noncomputable def pairPrefix (i : Fin n)
    (ω : EnlargedFamily k m ℱ × EnlargedFamily k m ℱ) :
    (∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩) ×
      (∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩) :=
  (prefixTuple k m ℱ i ω.1, prefixTuple k m ℱ i ω.2)

/-- Definitional expansion of `mulCoord`. -/
theorem mulCoord_apply (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (i : Fin n)
    (ω : EnlargedFamily k m ℱ × EnlargedFamily k m ℱ) :
    mulCoord k m ℱ hk hm i ω = alphabetMul k m i (hk i) (hm i) (ω.1.1 i) (ω.2.1 i) := rfl

/-- Definitional expansion of `pairPrefix`. -/
theorem pairPrefix_apply (i : Fin n)
    (ω : EnlargedFamily k m ℱ × EnlargedFamily k m ℱ) :
    pairPrefix k m ℱ i ω = (prefixTuple k m ℱ i ω.1, prefixTuple k m ℱ i ω.2) := rfl

private lemma shannonEntropyRVReal_comp_inj {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : α → β} (hf : Function.Injective f) {U : Ω → α} {P : Measure Ω}
    (hU : AEMeasurable U P) (hf_meas : Measurable f) :
    shannonEntropyRVReal (f ∘ U) P = shannonEntropyRVReal U P := by
  classical
  rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def, shannonEntropyReal_def,
    shannonEntropyReal_def]
  have hterm : ∀ x : α, (P.map (f ∘ U)).real {f x} = (P.map U).real {x} := fun x ↦ by
    rw [Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable (hf_meas.comp_aemeasurable hU) (measurableSet_singleton _),
      Measure.map_apply_of_aemeasurable hU (measurableSet_singleton _)]
    congr 2
    ext ω
    simp [hf.eq_iff]
  have hzero : ∀ y : β, y ∉ Set.range f → (P.map (f ∘ U)).real {y} = 0 := fun y hy ↦ by
    rw [Measure.real,
      Measure.map_apply_of_aemeasurable (hf_meas.comp_aemeasurable hU) (measurableSet_singleton _)]
    have hpre : (f ∘ U) ⁻¹' {y} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      intro h
      exact hy ⟨U ω, h⟩
    rw [hpre, measure_empty, ENNReal.toReal_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun y _ hy ↦ by
      rw [hzero y fun ⟨x, hx⟩ ↦ hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩),
        Real.negMulLog_zero],
    Finset.sum_image (fun a _ b _ h ↦ hf h)]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [hterm x]

/-- **Maximum-entropy inequality (`basicineq`)**: for independent uniformly distributed
copies `X, Y` on `EnlargedFamily k m ℱ`, when `ℱ` is intersection-closed,
`H(X₁ Y₁, …, Xₙ Yₙ) ≤ H(X₁, …, Xₙ)`. -/
theorem basicineq (hinf : InfClosed (ℱ : Set (Finset (Fin n))))
    (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (hne : ℱ.Nonempty) :
    shannonEntropyRVReal
        (fun ω (i : Fin n) ↦ mulCoord k m ℱ hk hm i ω)
        ((unifEnlarged k m ℱ hk hm hne).prod (unifEnlarged k m ℱ hk hm hne)) ≤
      shannonEntropyRVReal (fun (x : EnlargedFamily k m ℱ) (i : Fin n) ↦ x.1 i)
        (unifEnlarged k m ℱ hk hm hne) := by
  let P := unifEnlarged k m ℱ hk hm hne
  let P₂ := P.prod P
  let mulRV : EnlargedFamily k m ℱ × EnlargedFamily k m ℱ → EnlargedFamily k m ℱ :=
    fun ω ↦ enlargedFamilyMul hinf hk hm ω.1 ω.2
  have hinj_val : Function.Injective (Subtype.val : EnlargedFamily k m ℱ → _) :=
    Subtype.val_injective
  have hLHS : shannonEntropyRVReal (fun ω (i : Fin n) ↦ mulCoord k m ℱ hk hm i ω) P₂ =
      shannonEntropyRVReal mulRV P₂ := by
    have hcomp : (fun ω (i : Fin n) ↦ mulCoord k m ℱ hk hm i ω) = Subtype.val ∘ mulRV := rfl
    rw [hcomp]
    exact shannonEntropyRVReal_comp_inj hinj_val Measurable.of_discrete.aemeasurable
      Measurable.of_discrete
  have hRHS : shannonEntropyRVReal (fun (x : EnlargedFamily k m ℱ) (i : Fin n) ↦ x.1 i) P =
      Real.log (Fintype.card (EnlargedFamily k m ℱ)) := by
    have hcomp : (fun (x : EnlargedFamily k m ℱ) (i : Fin n) ↦ x.1 i) = Subtype.val ∘ id := rfl
    rw [hcomp, shannonEntropyRVReal_comp_inj hinj_val Measurable.of_discrete.aemeasurable
      Measurable.of_discrete, shannonEntropyRVReal_def, Measure.map_id]
    let _ : Nonempty (EnlargedFamily k m ℱ) := nonempty_enlargedFamily k m ℱ hk hm hne
    rw [show P = (PMF.uniformFintype (EnlargedFamily k m ℱ)).toMeasure from rfl,
      shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl]
  rw [hLHS, hRHS, shannonEntropyRVReal_def]
  exact shannonEntropyReal_le_log_card _

/-- **First chain rule (`chain1`)**:
`H(X₁, …, Xₙ) = ∑ i, H(Xᵢ | X_{<i})`. -/
theorem chain1 (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (hne : ℱ.Nonempty) :
    shannonEntropyRVReal (fun (x : EnlargedFamily k m ℱ) (i : Fin n) ↦ x.1 i)
        (unifEnlarged k m ℱ hk hm hne) =
      ∑ i : Fin n, condEntropyRVReal (fun x ↦ x.1 i) (prefixTuple k m ℱ i)
        (unifEnlarged k m ℱ hk hm hne) := by
  exact shannonEntropyRVReal_pi_fin (U := fun (i : Fin n) (x : EnlargedFamily k m ℱ) ↦ x.1 i)
    fun _ ↦ Measurable.of_discrete.aemeasurable

/-- **Second chain rule + data processing (`chain2`)**:
`∑ i, H(Xᵢ Yᵢ | X_{<i}, Y_{<i}) ≤ H(X₁ Y₁, …, Xₙ Yₙ)`. -/
theorem chain2 (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (hne : ℱ.Nonempty) :
    ∑ i : Fin n, condEntropyRVReal (mulCoord k m ℱ hk hm i) (pairPrefix k m ℱ i)
        ((unifEnlarged k m ℱ hk hm hne).prod (unifEnlarged k m ℱ hk hm hne)) ≤
      shannonEntropyRVReal (fun ω (i : Fin n) ↦ mulCoord k m ℱ hk hm i ω)
        ((unifEnlarged k m ℱ hk hm hne).prod (unifEnlarged k m ℱ hk hm hne)) := by
  let P := unifEnlarged k m ℱ hk hm hne
  let P₂ := P.prod P
  rw [shannonEntropyRVReal_pi_fin (U := fun i ω ↦ mulCoord k m ℱ hk hm i ω)
    fun _ ↦ Measurable.of_discrete.aemeasurable]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let f : (∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩) ×
      (∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩) →
      ∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩ :=
    fun p j ↦ alphabetMul k m _ (hk _) (hm _) (p.1 j) (p.2 j)
  have hcomp :
      (fun ω (j : Fin i.val) ↦ mulCoord k m ℱ hk hm ⟨j.val, j.isLt.trans i.isLt⟩ ω) =
        f ∘ pairPrefix k m ℱ i := rfl
  rw [hcomp]
  exact condEntropyRVReal_le_comp_right Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete

end UniformDistributionAndChainRules

section FiberProbabilitiesAndMeasure

variable {n : ℕ} (k m : Fin n → ℕ) (ℱ : Finset (Finset (Fin n)))

private lemma update_enlarged_mem {hk : ∀ l, 1 ≤ k l} {x : EnlargedFamily k m ℱ} {i : Fin n}
    {a : Alphabet k m i} (ha : thetaCoord k m hk a.1 = thetaCoord k m hk (x.1 i).1)
    (hxb : ∃ hk' : ∀ l, 1 ≤ k l, ∃ A ∈ ℱ,
      Theta k m hk' (fun l ↦ (x.1 l).1) = indicatorTuple A) :
    ∃ hk' : ∀ l, 1 ≤ k l, ∃ A ∈ ℱ,
      Theta k m hk' (fun l ↦ (Function.update x.1 i a l).1) = indicatorTuple A := by
  classical
  obtain ⟨_, A, hA, hAx⟩ := hxb
  refine ⟨hk, A, hA, ?_⟩
  ext l
  by_cases hl : l = i
  · subst hl
    simp only [Theta_apply, Function.update_self, ha]
    exact congrFun hAx l
  · simp only [Theta_apply, Function.update_of_ne hl]
    exact congrFun hAx l

/-- Every singleton in `EnlargedFamily k m ℱ` has uniform measure `(card (EnlargedFamily))⁻¹`. -/
theorem unifEnlarged_real_singleton (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l)
    (hne : ℱ.Nonempty) (x : EnlargedFamily k m ℱ) :
    (unifEnlarged k m ℱ hk hm hne).real {x} =
      (Fintype.card (EnlargedFamily k m ℱ) : ℝ)⁻¹ := by
  let _ : Nonempty (EnlargedFamily k m ℱ) := nonempty_enlargedFamily k m ℱ hk hm hne
  rw [unifEnlarged, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Measure of a set under a constant-singleton finite measure on a `Fintype`. -/
theorem measureReal_set_eq_card_div {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (c : ℝ)
    (hconst : ∀ x : α, μ.real {x} = c) (S : Set α) [DecidablePred (· ∈ S)] :
    μ.real S = ((Finset.univ.filter (· ∈ S)).card : ℝ) * c := by
  conv_lhs => rw [show S = ((Finset.univ.filter (· ∈ S) : Finset α) : Set α) by ext x; simp]
  rw [measureReal_def, ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
  have hsum : (∑ x ∈ Finset.univ.filter (· ∈ S), (μ {x}).toReal) =
      ∑ _ ∈ Finset.univ.filter (· ∈ S), c :=
    Finset.sum_congr rfl fun x _ ↦ hconst x
  rw [hsum, Finset.sum_const, nsmul_eq_mul]

private lemma fiber_card_eq_of_theta {hk : ∀ l, 1 ≤ k l} {hm : ∀ l, 1 ≤ m l}
    (hne : ℱ.Nonempty) (i : Fin n)
    (a : ∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩)
    {c₁ c₂ : Alphabet k m i} (ht : thetaCoord k m hk c₁.1 = thetaCoord k m hk c₂.1) :
    (unifEnlarged k m ℱ hk hm hne).real {x | prefixTuple k m ℱ i x = a ∧ x.1 i = c₁} =
      (unifEnlarged k m ℱ hk hm hne).real {x | prefixTuple k m ℱ i x = a ∧ x.1 i = c₂} := by
  classical
  have h1 := measureReal_set_eq_card_div (unifEnlarged k m ℱ hk hm hne)
    (Fintype.card (EnlargedFamily k m ℱ) : ℝ)⁻¹
    (unifEnlarged_real_singleton k m ℱ hk hm hne)
    {x | prefixTuple k m ℱ i x = a ∧ x.1 i = c₁}
  have h2 := measureReal_set_eq_card_div (unifEnlarged k m ℱ hk hm hne)
    (Fintype.card (EnlargedFamily k m ℱ) : ℝ)⁻¹
    (unifEnlarged_real_singleton k m ℱ hk hm hne)
    {x | prefixTuple k m ℱ i x = a ∧ x.1 i = c₂}
  rw [h1, h2]
  congr 2
  have hmem₂ : ∀ x : EnlargedFamily k m ℱ, x.1 i = c₁ →
      ∃ hk' : ∀ l, 1 ≤ k l, ∃ A ∈ ℱ,
        Theta k m hk' (fun l ↦ (Function.update x.1 i c₂ l).1) = indicatorTuple A :=
    fun x hx ↦ update_enlarged_mem k m ℱ (ht.symm.trans (by rw [hx])) x.2
  have hmem₁ : ∀ y : EnlargedFamily k m ℱ, y.1 i = c₂ →
      ∃ hk' : ∀ l, 1 ≤ k l, ∃ A ∈ ℱ,
        Theta k m hk' (fun l ↦ (Function.update y.1 i c₁ l).1) = indicatorTuple A :=
    fun y hy ↦ update_enlarged_mem k m ℱ (ht.trans (by rw [hy])) y.2
  refine Finset.card_bij
    (fun x hx ↦ ⟨Function.update x.1 i c₂,
      hmem₂ x (by
        simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_ofPred_eq, true_and] at hx
        exact hx.2)⟩) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_ofPred_eq, true_and] at hx ⊢
    refine ⟨funext fun j ↦ ?_, Function.update_self _ _ _⟩
    have hj_ne : (⟨j.val, j.isLt.trans i.isLt⟩ : Fin n) ≠ i := Fin.ne_of_lt j.isLt
    simpa [prefixTuple, Function.update_of_ne hj_ne] using congrFun hx.1 j
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_ofPred_eq, true_and] at hx₁ hx₂
    apply Subtype.ext
    ext l
    by_cases hl : l = i
    · subst hl
      rw [hx₁.2, hx₂.2]
    · have hl' := congrFun (congrArg Subtype.val heq) l
      simpa [Function.update_of_ne hl] using hl'
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_ofPred_eq, true_and] at hy
    refine ⟨⟨Function.update y.1 i c₁, hmem₁ y hy.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_ofPred_eq, true_and]
      refine ⟨funext fun j ↦ ?_, Function.update_self _ _ _⟩
      have hj_ne : (⟨j.val, j.isLt.trans i.isLt⟩ : Fin n) ≠ i := Fin.ne_of_lt j.isLt
      simpa [prefixTuple, Function.update_of_ne hj_ne] using congrFun hy.1 j
    · apply Subtype.ext
      ext l
      by_cases hl : l = i
      · subst hl; simp [hy.2]
      · simp [Function.update_of_ne hl]

/-- **Equation (`\eqref{zero}`)**: conditional probability of `εᵢ^{j+1}` equals that of `0`. -/
theorem fiber_eps_eq_zero (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (hne : ℱ.Nonempty)
    (i : Fin n) (a : ∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩)
    (j : Fin (k i)) :
    (unifEnlarged k m ℱ hk hm hne).real
        {x | prefixTuple k m ℱ i x = a ∧ x.1 i = alphabetEps k m i (hk i) (hm i) j} =
      (unifEnlarged k m ℱ hk hm hne).real
        {x | prefixTuple k m ℱ i x = a ∧ (x.1 i).1 = 0} := by
  have h0 : ∀ x : EnlargedFamily k m ℱ,
      ((x.1 i).1 = 0 ↔ x.1 i = alphabetZero k m i) := fun x ↦ by
    rw [Subtype.ext_iff, alphabetZero_val]
  simp_rw [h0]
  refine fiber_card_eq_of_theta k m ℱ hne i a ?_
  rw [alphabetEps_val, alphabetZero_val, thetaCoord_eps_pow k m hk i (Nat.succ_pos _), map_zero]

/-- **Equation (`\eqref{one}`)**: conditional probability of `ζᵢ^r` equals that of `1`. -/
theorem fiber_zeta_eq_one (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (hne : ℱ.Nonempty)
    (i : Fin n) (a : ∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩)
    (r : Fin (m i)) :
    (unifEnlarged k m ℱ hk hm hne).real
        {x | prefixTuple k m ℱ i x = a ∧ x.1 i = alphabetZeta k m i (hk i) (hm i) r} =
      (unifEnlarged k m ℱ hk hm hne).real
        {x | prefixTuple k m ℱ i x = a ∧ x.1 i = alphabetOne k m i} := by
  refine fiber_card_eq_of_theta k m ℱ hne i a ?_
  rw [alphabetZeta_val, alphabetOne_val, thetaCoord_zeta_pow, map_one]

/-- Decomposition of the prefix fiber measure `P[X_{<i} = a]` into `kᵢ` zero-type fibers and
`mᵢ` one-type fibers. -/
theorem fiber_prefix_decompose (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (hne : ℱ.Nonempty)
    (i : Fin n) (a : ∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩) :
    (unifEnlarged k m ℱ hk hm hne).real {x | prefixTuple k m ℱ i x = a} =
      (k i : ℝ) * (unifEnlarged k m ℱ hk hm hne).real
          {x | prefixTuple k m ℱ i x = a ∧ (x.1 i).1 = 0} +
        (m i : ℝ) * (unifEnlarged k m ℱ hk hm hne).real
          {x | prefixTuple k m ℱ i x = a ∧ x.1 i = alphabetOne k m i} := by
  classical
  let P := unifEnlarged k m ℱ hk hm hne
  have hpart : P.real {x | prefixTuple k m ℱ i x = a} =
      ∑ c : Alphabet k m i, P.real {x | prefixTuple k m ℱ i x = a ∧ x.1 i = c} := by
    have hdisj : ∀ c₁ c₂ : Alphabet k m i, c₁ ≠ c₂ →
        Disjoint {x : EnlargedFamily k m ℱ | prefixTuple k m ℱ i x = a ∧ x.1 i = c₁}
          {x | prefixTuple k m ℱ i x = a ∧ x.1 i = c₂} := by
      intro c₁ c₂ hne'
      rw [Set.disjoint_left]
      rintro x ⟨_, h1⟩ ⟨_, h2⟩
      exact hne' (h1.symm.trans h2)
    have hunion : {x : EnlargedFamily k m ℱ | prefixTuple k m ℱ i x = a} =
        ⋃ c : Alphabet k m i, {x | prefixTuple k m ℱ i x = a ∧ x.1 i = c} := by
      ext x
      simp
    rw [hunion, measureReal_def, measure_iUnion (fun c₁ c₂ h ↦ hdisj c₁ c₂ h)
      (fun _ ↦ MeasurableSet.of_discrete), tsum_fintype,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
    rfl
  rw [hpart, ← (alphabetEquiv k m i hk hm).sum_comp, Fintype.sum_sum_type]
  simp only [alphabetEquiv_inl, alphabetEquiv_inr]
  have h1 : (∑ j : Fin (k i), P.real {x | prefixTuple k m ℱ i x = a ∧
      x.1 i = alphabetEps k m i (hk i) (hm i) j}) =
      (k i : ℝ) * P.real {x | prefixTuple k m ℱ i x = a ∧ (x.1 i).1 = 0} := by
    have hcon : (∑ j : Fin (k i), P.real {x | prefixTuple k m ℱ i x = a ∧
        x.1 i = alphabetEps k m i (hk i) (hm i) j}) =
        ∑ _ : Fin (k i), P.real {x | prefixTuple k m ℱ i x = a ∧ (x.1 i).1 = 0} :=
      Finset.sum_congr rfl fun j _ ↦ fiber_eps_eq_zero k m ℱ hk hm hne i a j
    rw [hcon, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have h2 : (∑ r : Fin (m i), P.real {x | prefixTuple k m ℱ i x = a ∧
      x.1 i = alphabetZeta k m i (hk i) (hm i) r}) =
      (m i : ℝ) * P.real {x | prefixTuple k m ℱ i x = a ∧ x.1 i = alphabetOne k m i} := by
    have hcon : (∑ r : Fin (m i), P.real {x | prefixTuple k m ℱ i x = a ∧
        x.1 i = alphabetZeta k m i (hk i) (hm i) r}) =
        ∑ _ : Fin (m i), P.real {x | prefixTuple k m ℱ i x = a ∧ x.1 i = alphabetOne k m i} :=
      Finset.sum_congr rfl fun r _ ↦ fiber_zeta_eq_one k m ℱ hk hm hne i a r
    rw [hcon, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [h1, h2]

/-- Conditional probability `P[Xᵢ = 0 | X_{<i} = a]` for a prefix `a`. -/
@[expose] noncomputable def condZeroProb (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l)
    (hne : ℱ.Nonempty) (i : Fin n)
    (a : ∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩) : ℝ :=
  let P := unifEnlarged k m ℱ hk hm hne
  if P.real {x | prefixTuple k m ℱ i x = a} = 0 then 0
  else P.real {x | prefixTuple k m ℱ i x = a ∧ (x.1 i).1 = 0} /
    P.real {x | prefixTuple k m ℱ i x = a}

/-- Definitional expansion of `condZeroProb`. -/
theorem condZeroProb_apply (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l)
    (hne : ℱ.Nonempty) (i : Fin n)
    (a : ∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩) :
    condZeroProb k m ℱ hk hm hne i a =
      if (unifEnlarged k m ℱ hk hm hne).real {x | prefixTuple k m ℱ i x = a} = 0 then 0
      else (unifEnlarged k m ℱ hk hm hne).real {x | prefixTuple k m ℱ i x = a ∧ (x.1 i).1 = 0} /
        (unifEnlarged k m ℱ hk hm hne).real {x | prefixTuple k m ℱ i x = a} := rfl

/-- For every prefix `a`, the scaled conditional probability `kᵢ * P[Xᵢ = 0 | X_{<i} = a]`
lies in `[0, 1]`. -/
theorem condZeroProb_mul_k_mem_Icc (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l)
    (hne : ℱ.Nonempty) (i : Fin n)
    (a : ∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩) :
    (k i : ℝ) * condZeroProb k m ℱ hk hm hne i a ∈ Set.Icc (0 : ℝ) 1 := by
  let P := unifEnlarged k m ℱ hk hm hne
  dsimp only [condZeroProb]
  split_ifs with h0
  · simp
  · have hp_pos : 0 < P.real {x | prefixTuple k m ℱ i x = a} :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    have hq_nn : 0 ≤ P.real {x | prefixTuple k m ℱ i x = a ∧ (x.1 i).1 = 0} /
        P.real {x | prefixTuple k m ℱ i x = a} :=
      div_nonneg measureReal_nonneg hp_pos.le
    have hdecomp := fiber_prefix_decompose k m ℱ hk hm hne i a
    have h1_nn : 0 ≤ (m i : ℝ) * P.real
        {x | prefixTuple k m ℱ i x = a ∧ x.1 i = alphabetOne k m i} :=
      mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
    have hle : (k i : ℝ) * P.real {x | prefixTuple k m ℱ i x = a ∧ (x.1 i).1 = 0} ≤
        P.real {x | prefixTuple k m ℱ i x = a} := by linarith
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hq_nn, ?_⟩
    rw [← mul_div_assoc, div_le_one hp_pos]
    exact hle

/-- The conditional distribution measure `μ_{k,m}(i)` on `[0, 1]`, constructed as the
pushforward of `unifEnlarged` under `x ↦ kᵢ P[Xᵢ = 0 | X_{<i} = x_{<i}]`. -/
@[expose] noncomputable def mu_km (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (hne : ℱ.Nonempty)
    (i : Fin n) : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) :=
  let P := unifEnlarged k m ℱ hk hm hne
  let f : EnlargedFamily k m ℱ → Set.Icc (0 : ℝ) 1 :=
    fun x ↦ ⟨(k i : ℝ) * condZeroProb k m ℱ hk hm hne i (prefixTuple k m ℱ i x),
      condZeroProb_mul_k_mem_Icc k m ℱ hk hm hne i (prefixTuple k m ℱ i x)⟩
  ⟨P.map f, inferInstance⟩

/-- Integration of continuous functions against `μ_{k,m}(i)` reduces to the prefix fiber sum. -/
theorem integral_mu_km (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (hne : ℱ.Nonempty)
    (i : Fin n) {g : Set.Icc (0 : ℝ) 1 → ℝ} (hg : Continuous g) :
    ∫ z : Set.Icc (0 : ℝ) 1, g z ∂(mu_km k m ℱ hk hm hne i) =
      ∑ a : (∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩),
        (unifEnlarged k m ℱ hk hm hne).real {x | prefixTuple k m ℱ i x = a} *
          g ⟨(k i : ℝ) * condZeroProb k m ℱ hk hm hne i a,
            condZeroProb_mul_k_mem_Icc k m ℱ hk hm hne i a⟩ := by
  classical
  let P := unifEnlarged k m ℱ hk hm hne
  let f : EnlargedFamily k m ℱ → Set.Icc (0 : ℝ) 1 :=
    fun x ↦ ⟨(k i : ℝ) * condZeroProb k m ℱ hk hm hne i (prefixTuple k m ℱ i x),
      condZeroProb_mul_k_mem_Icc k m ℱ hk hm hne i (prefixTuple k m ℱ i x)⟩
  change ∫ z, g z ∂(P.map f) = _
  rw [integral_map Measurable.of_discrete.aemeasurable hg.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  have hfib : (∑ x : EnlargedFamily k m ℱ, P.real {x} • g (f x)) =
      ∑ a : (∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩),
        ∑ x ∈ Finset.univ.filter (fun x ↦ prefixTuple k m ℱ i x = a), P.real {x} * g (f x) := by
    simp_rw [smul_eq_mul]
    exact (Finset.sum_fiberwise Finset.univ (prefixTuple k m ℱ i)
      (fun x ↦ P.real {x} * g (f x))).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hconst : ∀ x ∈ Finset.univ.filter (fun x ↦ prefixTuple k m ℱ i x = a),
      P.real {x} * g (f x) =
        P.real {x} * g ⟨(k i : ℝ) * condZeroProb k m ℱ hk hm hne i a,
          condZeroProb_mul_k_mem_Icc k m ℱ hk hm hne i a⟩ := fun x hx ↦ by
    have hpx : prefixTuple k m ℱ i x = a := (Finset.mem_filter.mp hx).2
    simp only [f, hpx]
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
  congr 1
  rw [measureReal_set_eq_card_div P (Fintype.card (EnlargedFamily k m ℱ) : ℝ)⁻¹
    (unifEnlarged_real_singleton k m ℱ hk hm hne)]
  have hsum : (∑ x ∈ Finset.univ.filter (fun x ↦ prefixTuple k m ℱ i x = a), P.real {x}) =
      ∑ _ ∈ Finset.univ.filter (fun x ↦ prefixTuple k m ℱ i x = a),
        (Fintype.card (EnlargedFamily k m ℱ) : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun x _ ↦ unifEnlarged_real_singleton k m ℱ hk hm hne x
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- `μ_{k,m}(i)` belongs to `M_{f_i(k,m)}`, i.e., its expectation equals `weightedFreq ℱ k m i`. -/
theorem mu_km_mem_M_phi (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (hne : ℱ.Nonempty)
    (i : Fin n) : mu_km k m ℱ hk hm hne i ∈ M_phi (weightedFreq ℱ k m i) := by
  classical
  let P := unifEnlarged k m ℱ hk hm hne
  rw [mem_M_phi_iff, integral_mu_km k m ℱ hk hm hne i continuous_subtype_val]
  have hterm : ∀ a : (∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩),
      P.real {x | prefixTuple k m ℱ i x = a} *
          ((k i : ℝ) * condZeroProb k m ℱ hk hm hne i a) =
        (k i : ℝ) * P.real {x | prefixTuple k m ℱ i x = a ∧ (x.1 i).1 = 0} := fun a ↦ by
    dsimp only [condZeroProb]
    split_ifs with h0
    · have hsub : P.real {x | prefixTuple k m ℱ i x = a ∧ (x.1 i).1 = 0} ≤
          P.real {x | prefixTuple k m ℱ i x = a} :=
        measureReal_mono (fun _ h ↦ h.1)
      have hz : P.real {x | prefixTuple k m ℱ i x = a ∧ (x.1 i).1 = 0} = 0 :=
        le_antisymm (hsub.trans_eq h0) measureReal_nonneg
      rw [h0, hz, zero_mul, mul_zero]
    · rw [mul_left_comm, mul_div_cancel₀ _ h0]
  have hsum_term :
      (∑ a : (∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩),
        P.real {x | prefixTuple k m ℱ i x = a} * ((k i : ℝ) * condZeroProb k m ℱ hk hm hne i a)) =
      ∑ a : (∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩),
        (k i : ℝ) * P.real {x | prefixTuple k m ℱ i x = a ∧ (x.1 i).1 = 0} :=
    Finset.sum_congr rfl fun a _ ↦ hterm a
  rw [hsum_term, ← Finset.mul_sum]
  have htotal : (∑ a : (∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩),
      P.real {x | prefixTuple k m ℱ i x = a ∧ (x.1 i).1 = 0}) =
      (Nat.card {x : EnlargedFamily k m ℱ // (x.1 i).1 = 0} : ℝ) /
        (Fintype.card (EnlargedFamily k m ℱ) : ℝ) := by
    have hdisj : ∀ a b, a ≠ b →
        Disjoint {x : EnlargedFamily k m ℱ | prefixTuple k m ℱ i x = a ∧ (x.1 i).1 = 0}
          {x | prefixTuple k m ℱ i x = b ∧ (x.1 i).1 = 0} := by
      intro a b hab
      rw [Set.disjoint_left]
      rintro x ⟨h1, _⟩ ⟨h2, _⟩
      exact hab (h1.symm.trans h2)
    have hunion :
        (⋃ a, {x : EnlargedFamily k m ℱ | prefixTuple k m ℱ i x = a ∧ (x.1 i).1 = 0}) =
          {x : EnlargedFamily k m ℱ | (x.1 i).1 = 0} := by
      ext x
      simp
    have hsum_eq : (∑ a : (∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩),
        P.real {x | prefixTuple k m ℱ i x = a ∧ (x.1 i).1 = 0}) =
        P.real {x : EnlargedFamily k m ℱ | (x.1 i).1 = 0} := by
      rw [← hunion, measureReal_def, measure_iUnion (fun a b h ↦ hdisj a b h)
        (fun _ ↦ MeasurableSet.of_discrete), tsum_fintype,
        ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
      rfl
    have hcard_f :
        (Finset.univ.filter (· ∈ {x : EnlargedFamily k m ℱ | (x.1 i).1 = 0})).card =
          (Finset.univ.filter (fun x : EnlargedFamily k m ℱ ↦ (x.1 i).1 = 0)).card := by
      congr 1
    rw [hsum_eq, measureReal_set_eq_card_div P (Fintype.card (EnlargedFamily k m ℱ) : ℝ)⁻¹
      (unifEnlarged_real_singleton k m ℱ hk hm hne), div_eq_mul_inv, hcard_f,
      Nat.card_eq_fintype_card, Fintype.card_subtype (fun x : EnlargedFamily k m ℱ ↦ (x.1 i).1 = 0)]
  rw [htotal]
  exact prob_coord_zero_mul_eq_weightedFreq k m ℱ hk hm hne i

end FiberProbabilitiesAndMeasure

section SingleCoordinateEntropy

variable {n : ℕ} (k m : Fin n → ℕ) (ℱ : Finset (Finset (Fin n)))

private lemma snd_unifEnlarged_prefix (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (hne : ℱ.Nonempty)
    (i : Fin n) (a : ∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩) :
    ((unifEnlarged k m ℱ hk hm hne).map (fun x ↦ (x.1 i, prefixTuple k m ℱ i x))).snd.real {a} =
      (unifEnlarged k m ℱ hk hm hne).real {x | prefixTuple k m ℱ i x = a} := by
  let P := unifEnlarged k m ℱ hk hm hne
  rw [Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable, measureReal_def,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton a), measureReal_def]
  rfl

private lemma joint_unifEnlarged_prefix (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (hne : ℱ.Nonempty)
    (i : Fin n) (c : Alphabet k m i)
    (a : ∀ j : Fin i.val, Alphabet k m ⟨j.val, j.isLt.trans i.isLt⟩) :
    ((unifEnlarged k m ℱ hk hm hne).map (fun x ↦ (x.1 i, prefixTuple k m ℱ i x))).real {(c, a)} =
      (unifEnlarged k m ℱ hk hm hne).real {x | prefixTuple k m ℱ i x = a ∧ x.1 i = c} := by
  rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton (c, a)),
    measureReal_def]
  congr 2
  ext x
  simp [and_comm]

/-- Single-coordinate conditional entropy identity:
`H(Xᵢ | X_{<i}) = 𝔼_{μ_{k,m}(i)}[h_{kᵢ, mᵢ}(x / kᵢ)]`. -/
theorem HF (hk : ∀ l, 1 ≤ k l) (hm : ∀ l, 1 ≤ m l) (hne : ℱ.Nonempty) (i : Fin n) :
    condEntropyRVReal (fun x ↦ x.1 i) (prefixTuple k m ℱ i) (unifEnlarged k m ℱ hk hm hne) =
      ∫ z : Set.Icc (0 : ℝ) 1, h_km (k i) (m i) ((z : ℝ) / k i) ∂(mu_km k m ℱ hk hm hne i) := by
  classical
  let P := unifEnlarged k m ℱ hk hm hne
  have hch : Continuous (fun z : Set.Icc (0 : ℝ) 1 ↦ h_km (k i) (m i) ((z : ℝ) / k i)) :=
    (continuous_h_km (k i) (m i)).comp (continuous_subtype_val.div_const _)
  rw [integral_mu_km k m ℱ hk hm hne i
      (g := fun z : Set.Icc (0 : ℝ) 1 ↦ h_km (k i) (m i) ((z : ℝ) / k i)) hch,
    condEntropyRVReal_def, condEntropyReal_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp_rw [snd_unifEnlarged_prefix k m ℱ hk hm hne i, joint_unifEnlarged_prefix k m ℱ hk hm hne i]
  by_cases hp : P.real {x | prefixTuple k m ℱ i x = a} = 0
  · rw [hp, zero_mul]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hsub : P.real {x | prefixTuple k m ℱ i x = a ∧ x.1 i = c} ≤
        P.real {x | prefixTuple k m ℱ i x = a} := measureReal_mono (fun _ h ↦ h.1)
    have hc0 : P.real {x | prefixTuple k m ℱ i x = a ∧ x.1 i = c} = 0 :=
      le_antisymm (hsub.trans_eq hp) measureReal_nonneg
    rw [hc0, zero_mul]
  · set p_a := P.real {x | prefixTuple k m ℱ i x = a}
    set q_a := condZeroProb k m ℱ hk hm hne i a
    have hq_def : q_a = P.real {x | prefixTuple k m ℱ i x = a ∧ (x.1 i).1 = 0} / p_a := by
      dsimp only [q_a, condZeroProb, p_a]
      exact ite_eq_right (by exact hp)
    have hq_mul : p_a * q_a = P.real {x | prefixTuple k m ℱ i x = a ∧ (x.1 i).1 = 0} := by
      rw [hq_def, mul_div_cancel₀ _ hp]
    have h1_rel : P.real {x | prefixTuple k m ℱ i x = a ∧ x.1 i = alphabetOne k m i} =
        p_a * ((1 - (k i : ℝ) * q_a) / (m i : ℝ)) := by
      have hm_ne : (m i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm i; omega)
      have hdecomp := fiber_prefix_decompose k m ℱ hk hm hne i a
      change p_a = (k i : ℝ) * P.real {x | prefixTuple k m ℱ i x = a ∧ (x.1 i).1 = 0} +
        (m i : ℝ) * P.real {x | prefixTuple k m ℱ i x = a ∧ x.1 i = alphabetOne k m i} at hdecomp
      rw [← hq_mul] at hdecomp
      have heq : (m i : ℝ) * P.real {x | prefixTuple k m ℱ i x = a ∧ x.1 i = alphabetOne k m i} =
          p_a * (1 - (k i : ℝ) * q_a) := by linarith
      calc P.real {x | prefixTuple k m ℱ i x = a ∧ x.1 i = alphabetOne k m i}
          = ((m i : ℝ) * P.real {x | prefixTuple k m ℱ i x = a ∧ x.1 i = alphabetOne k m i}) /
              (m i : ℝ) := by rw [mul_div_cancel_left₀ _ hm_ne]
        _ = p_a * ((1 - (k i : ℝ) * q_a) / (m i : ℝ)) := by rw [heq, mul_div_assoc]
    rw [← (alphabetEquiv k m i hk hm).sum_comp, Fintype.sum_sum_type]
    simp only [alphabetEquiv_inl, alphabetEquiv_inr]
    have hk_ne : (k i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hk i; omega)
    have h_div_k : ((k i : ℝ) * q_a) / (k i : ℝ) = q_a := mul_div_cancel_left₀ _ hk_ne
    have hm_pos : (0 : ℝ) < m i := Nat.cast_pos.mpr (hm i)
    have h_eps_fib : ∀ j : Fin (k i),
        P.real {x | prefixTuple k m ℱ i x = a ∧
            x.1 i = alphabetEps k m i (hk i) (hm i) j} =
          P.real {x | prefixTuple k m ℱ i x = a ∧ (x.1 i).1 = 0} :=
      fun j ↦ fiber_eps_eq_zero k m ℱ hk hm hne i a j
    have h_eps : (∑ j : Fin (k i),
        P.real {x | prefixTuple k m ℱ i x = a ∧
            x.1 i = alphabetEps k m i (hk i) (hm i) j} *
          Real.log (p_a / P.real {x | prefixTuple k m ℱ i x = a ∧
            x.1 i = alphabetEps k m i (hk i) (hm i) j})) =
        p_a * ((k i : ℝ) * Real.negMulLog q_a) := by
      simp_rw [h_eps_fib, ← hq_mul]
      have h_single : (p_a * q_a) * Real.log (p_a / (p_a * q_a)) =
          p_a * Real.negMulLog q_a := by
        by_cases hq0 : q_a = 0
        · simp [hq0]
        · rw [div_mul_cancel_left₀ hp _, Real.negMulLog_def, Real.log_inv]
          ring
      simp [h_single]
      ring
    have h_zeta_fib : ∀ r : Fin (m i),
        P.real {x | prefixTuple k m ℱ i x = a ∧
            x.1 i = alphabetZeta k m i (hk i) (hm i) r} =
          P.real {x | prefixTuple k m ℱ i x = a ∧ x.1 i = alphabetOne k m i} :=
      fun r ↦ fiber_zeta_eq_one k m ℱ hk hm hne i a r
    have h_zeta : (∑ r : Fin (m i),
        P.real {x | prefixTuple k m ℱ i x = a ∧
            x.1 i = alphabetZeta k m i (hk i) (hm i) r} *
          Real.log (p_a / P.real {x | prefixTuple k m ℱ i x = a ∧
            x.1 i = alphabetZeta k m i (hk i) (hm i) r})) =
        p_a * (Real.negMulLog (1 - (k i : ℝ) * q_a) +
          (1 - (k i : ℝ) * q_a) * Real.log (m i)) := by
      simp_rw [h_zeta_fib, h1_rel]
      set u := 1 - (k i : ℝ) * q_a
      have h_single : (p_a * (u / (m i : ℝ))) * Real.log (p_a / (p_a * (u / (m i : ℝ)))) =
          p_a * ((Real.negMulLog u + u * Real.log (m i)) / (m i : ℝ)) := by
        by_cases hu0 : u = 0
        · simp [hu0]
        · rw [div_mul_cancel_left₀ hp _, Real.log_inv, Real.log_div hu0 hm_pos.ne',
            Real.negMulLog_def]
          field_simp
          ring
      simp only [h_single, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [mul_left_comm, mul_div_cancel₀ _ hm_pos.ne']
    rw [h_eps, h_zeta, h_km_apply, h_div_k]
    ring

end SingleCoordinateEntropy

end Papers.arxiv_2305_19338
