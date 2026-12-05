module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Tomon, "Coloring lines and Delaunay
   graphs with respect to boxes", arXiv:2301.10129, https://arxiv.org/abs/2301.10129, DOI:
   https://doi.org/10.1002/rsa.21193. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.BernoulliProduct

import PaperLib.Probability.Concentration.MultiplicativeChernoff

/-!
# Multiplicative Chernoff Bounds and Bernoulli Subset Concentration

This module develops the multiplicative Chernoff inequalities and homogeneous Bernoulli subset
sampling toolkit used in Sections 2 and 4 of István Tomon's
*Coloring lines and Delaunay graphs with respect to boxes*
(`main.tex`, ):

1. **Multiplicative Chernoff tail bounds**:
   `measureReal_sum_ge_le_exp_neg_div_six` (`exp (-lam / 6)` upper tail for `lam ≥ 2 * ∑ μ[X i]`)
   and `measureReal_sum_le_half_le_exp_neg_div_eight` (`exp (-m / 8)` lower tail).
2. **Homogeneous Bernoulli subset sampling (`bernoulliSubset`)**:
   expected size `integral_card_bernoulliSubset`, upper-tail and lower-tail Chernoff inequalities,
   union bounds over container and independent-set families
   `bernoulliHomMeasure_real_exists_card_bernoulliSubset_ge_le`, `k`-uniform hyperedge survival
   expectations and Markov tail bounds `bernoulliHomMeasure_real_card_filter_ge_le`, and
   three-event probabilistic existence `exists_of_bernoulliHomMeasure_real_compl_sum_lt_one`.

## Main declarations

- `measureReal_sum_ge_le_exp_neg_div_six`, `measureReal_sum_le_half_le_exp_neg_div_eight`:
  multiplicative Chernoff bounds.
- `bernoulliSubset`, `bernoulliCoordInd`, `integral_card_bernoulliSubset`,
  `bernoulliHomMeasure_real_card_bernoulliSubset_ge_le_exp`,
  `bernoulliHomMeasure_real_card_bernoulliSubset_le_half_le_exp`,
  `bernoulliHomMeasure_real_card_bernoulliSubset_lt_half_le_exp`,
  `bernoulliHomMeasure_real_card_bernoulliSubset_lt_div_two_le_exp`,
  `bernoulliHomMeasure_real_exists_card_bernoulliSubset_ge_le`,
  `bernoulliHomMeasure_real_forall_eq_true`,
  `integral_card_filter_bernoulliHomMeasure_of_card_eq`,
  `bernoulliHomMeasure_real_card_filter_ge_le`,
  `exists_of_bernoulliHomMeasure_real_compl_sum_lt_one`: Bernoulli subset toolkit.

## Source correspondence

- `main.tex` (`arXiv:2301.10129`),
  (Lemma 2.6) and random subset sampling in Sections 2 and 4:
  `measureReal_sum_ge_le_exp_neg_div_six`, `measureReal_sum_le_half_le_exp_neg_div_eight`,
  `bernoulliSubset`, `bernoulliCoordInd`, `integral_card_bernoulliSubset`,
  `bernoulliHomMeasure_real_card_bernoulliSubset_ge_le_exp`,
  `bernoulliHomMeasure_real_card_bernoulliSubset_le_half_le_exp`,
  `bernoulliHomMeasure_real_card_bernoulliSubset_lt_half_le_exp`,
  `bernoulliHomMeasure_real_exists_card_bernoulliSubset_ge_le`,
  `integral_card_filter_bernoulliHomMeasure_of_card_eq`,
  `bernoulliHomMeasure_real_card_filter_ge_le`,
  `exists_of_bernoulliHomMeasure_real_compl_sum_lt_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_10129

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section MultiplicativeChernoff

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}

/-- **Upper-tail `exp (-lam / 6)` multiplicative Chernoff bound**: for mutually independent
`[0, 1]`-valued random variables `(X i)_{i ∈ s}` and any threshold `lam ≥ 2 * ∑ i ∈ s, μ[X i]`,
`μ.real {ω | lam ≤ ∑ i ∈ s, X i ω} ≤ exp (-lam / 6)`. -/
theorem measureReal_sum_ge_le_exp_neg_div_six (h_indep : iIndepFun X μ)
    {s : Finset ι} {lam : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hlam : 2 * ∑ i ∈ s, μ[X i] ≤ lam) :
    μ.real {ω | lam ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-lam / 6) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set m : ℝ := ∑ i ∈ s, μ[X i]
  have hm_nn : 0 ≤ m :=
    Finset.sum_nonneg fun i hi ↦ integral_nonneg_of_ae ((h01 i hi).mono fun _ hω ↦ hω.1)
  rcases hm_nn.eq_or_lt with hm0 | hm_pos
  · have hlam_nn : 0 ≤ lam := by linarith
    rcases hlam_nn.eq_or_lt with rfl | hlam_pos
    · simp [measureReal_le_one]
    · have hae_nn : ∀ᵐ ω ∂μ, 0 ≤ ∑ i ∈ s, X i ω := by
        filter_upwards [(Filter.eventually_all_finset s).2 h01] with ω hω
        exact Finset.sum_nonneg fun i hi ↦ (hω i hi).1
      have hint_sum : Integrable (fun ω ↦ ∑ i ∈ s, X i ω) μ :=
        integrable_finsetSum s fun i hi ↦ Integrable.of_mem_Icc 0 1 (hX i hi) (h01 i hi)
      have hint_zero : ∫ ω, (∑ i ∈ s, X i ω) ∂μ = 0 := by
        rw [integral_finsetSum s fun i hi ↦ Integrable.of_mem_Icc 0 1 (hX i hi) (h01 i hi)]
        exact hm0.symm
      have hae_zero : ∀ᵐ ω ∂μ, ∑ i ∈ s, X i ω = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hae_nn hint_sum).mp hint_zero
      have hnull : μ {ω | lam ≤ ∑ i ∈ s, X i ω} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae_zero)
        simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
  · set δ : ℝ := lam / m - 1
    have hδ1 : 1 ≤ δ := by
      have h2 : 2 ≤ lam / m := (le_div_iff₀ hm_pos).mpr (by linarith)
      linarith
    have hlam_eq : lam = (1 + δ) * m := by dsimp only [δ]; field_simp [hm_pos.ne']; ring
    rw [hlam_eq]
    refine (h_indep.measureReal_sum_ge_one_add_mul_le_exp hX h01 (by linarith)).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have hden : 0 < 2 + 2 * δ / 3 := by positivity
    have hdiv : (1 + δ) * m / 6 ≤ m * δ ^ 2 / (2 + 2 * δ / 3) := by
      rw [div_le_div_iff₀ (by norm_num) hden]
      have hpoly : (1 + δ) * (2 + 2 * δ / 3) ≤ 6 * δ ^ 2 := by nlinarith
      nlinarith
    linarith [show -m * δ ^ 2 / (2 + 2 * δ / 3) = -(m * δ ^ 2 / (2 + 2 * δ / 3)) by ring,
      show -((1 + δ) * m) / 6 = -((1 + δ) * m / 6) by ring]

/-- **Lower-tail `exp (-m / 8)` multiplicative Chernoff bound**: for mutually independent
`[0, 1]`-valued random variables `(X i)_{i ∈ s}`,
`μ.real {ω | ∑ i ∈ s, X i ω ≤ (∑ i ∈ s, μ[X i]) / 2} ≤ exp (-(∑ i ∈ s, μ[X i]) / 8)`. -/
theorem measureReal_sum_le_half_le_exp_neg_div_eight (h_indep : iIndepFun X μ)
    {s : Finset ι} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h01 : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ (∑ i ∈ s, μ[X i]) / 2} ≤
      Real.exp (-(∑ i ∈ s, μ[X i]) / 8) := by
  have h := h_indep.measureReal_sum_le_one_sub_mul_le_exp (δ := 1 / 2) hX h01 (by norm_num)
  have h1 : (1 - (1 / 2 : ℝ)) * ∑ i ∈ s, μ[X i] = (∑ i ∈ s, μ[X i]) / 2 := by ring
  have h2 : -(∑ i ∈ s, μ[X i]) * (1 / 2 : ℝ) ^ 2 / 2 = -(∑ i ∈ s, μ[X i]) / 8 := by ring
  rwa [h1, h2] at h

end MultiplicativeChernoff

section BernoulliSubset

variable {V : Type*}

/-- Random finite subset `{x ∈ S | ω x = true}` cut out from `S : Finset V` by a Boolean
configuration `ω : V → Bool`. -/
def bernoulliSubset (S : Finset V) (ω : V → Bool) : Finset V :=
  S.filter fun x ↦ ω x = true

/-- Definitional expansion of `bernoulliSubset`. -/
theorem bernoulliSubset_def (S : Finset V) (ω : V → Bool) :
    bernoulliSubset S ω = S.filter (fun x ↦ ω x = true) :=
  rfl

/-- Membership in `bernoulliSubset S ω` holds iff `x ∈ S` and `ω x = true`. -/
@[simp, grind =]
theorem mem_bernoulliSubset {S : Finset V} {ω : V → Bool} {x : V} :
    x ∈ bernoulliSubset S ω ↔ x ∈ S ∧ ω x = true :=
  Finset.mem_filter

/-- `bernoulliSubset S ω` is always a subset of `S`. -/
theorem bernoulliSubset_subset (S : Finset V) (ω : V → Bool) :
    bernoulliSubset S ω ⊆ S :=
  Finset.filter_subset _ S

/-- `bernoulliSubset` is monotone in the ambient finite set `S`. -/
theorem bernoulliSubset_mono {S T : Finset V} (hST : S ⊆ T) (ω : V → Bool) :
    bernoulliSubset S ω ⊆ bernoulliSubset T ω :=
  Finset.filter_subset_filter _ hST

/-- A finite set `I` is contained in `bernoulliSubset S ω` iff `I ⊆ S` and `ω` evaluates to `true`
on every element of `I`. -/
theorem subset_bernoulliSubset_iff {I S : Finset V} {ω : V → Bool} :
    I ⊆ bernoulliSubset S ω ↔ I ⊆ S ∧ ∀ x ∈ I, ω x = true :=
  ⟨fun h ↦ ⟨h.trans (bernoulliSubset_subset S ω),
      fun _ hx ↦ (mem_bernoulliSubset.mp (h hx)).2⟩,
    fun ⟨hIS, hω⟩ _ hx ↦ mem_bernoulliSubset.mpr ⟨hIS hx, hω _ hx⟩⟩

/-- Real-valued `[0, 1]` indicator `ω ↦ if ω x then 1 else 0` of coordinate `x : V`. -/
def bernoulliCoordInd (x : V) (ω : V → Bool) : ℝ :=
  if ω x then 1 else 0

/-- Definitional expansion of `bernoulliCoordInd`. -/
theorem bernoulliCoordInd_def (x : V) (ω : V → Bool) :
    bernoulliCoordInd x ω = if ω x then 1 else 0 :=
  rfl

/-- `bernoulliCoordInd x ω` equals `1` iff `ω x = true`. -/
@[simp, grind =]
theorem bernoulliCoordInd_eq_one_iff {x : V} {ω : V → Bool} :
    bernoulliCoordInd x ω = 1 ↔ ω x = true := by
  rw [bernoulliCoordInd_def]; cases ω x <;> simp

/-- `bernoulliCoordInd x ω` equals `0` iff `ω x = false`. -/
@[simp, grind =]
theorem bernoulliCoordInd_eq_zero_iff {x : V} {ω : V → Bool} :
    bernoulliCoordInd x ω = 0 ↔ ω x = false := by
  rw [bernoulliCoordInd_def]; cases ω x <;> simp

/-- Each coordinate indicator `bernoulliCoordInd x` is measurable with respect to the product
`σ`-algebra on `V → Bool`. -/
theorem measurable_bernoulliCoordInd (x : V) :
    Measurable (bernoulliCoordInd x) :=
  (measurable_of_countable fun b : Bool ↦ if b then (1 : ℝ) else 0).comp (measurable_pi_apply x)

/-- Each coordinate indicator `bernoulliCoordInd x` takes values in `[0, 1]`. -/
theorem bernoulliCoordInd_mem_Icc (x : V) (ω : V → Bool) :
    bernoulliCoordInd x ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [bernoulliCoordInd_def]; cases ω x <;> simp

/-- The real cardinality of `bernoulliSubset S ω` equals the sum of coordinate indicators over
`S`. -/
theorem card_bernoulliSubset_eq_sum (S : Finset V) (ω : V → Bool) :
    ((bernoulliSubset S ω).card : ℝ) = ∑ x ∈ S, bernoulliCoordInd x ω := by
  rw [bernoulliSubset_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [bernoulliCoordInd_def]; cases ω x <;> simp

/-- Coordinate indicators `(bernoulliCoordInd x)_{x : V}` are mutually independent under
`bernoulliHomMeasure V p`. -/
theorem iIndepFun_bernoulliCoordInd (V : Type*) (p : unitInterval) :
    iIndepFun (bernoulliCoordInd (V := V)) (bernoulliHomMeasure V p) := by
  have heq : bernoulliCoordInd (V := V) = fun i ω ↦ if ω i = true then (1 : ℝ) else 0 := by
    ext i ω; rfl
  rw [bernoulliHomMeasure_def, heq]
  exact (iIndepFun_eval_bernoulliProdMeasure (fun _ : V ↦ p)).comp
    (fun _ : V ↦ fun b : Bool ↦ if b = true then (1 : ℝ) else 0)
    (fun _ ↦ measurable_of_countable _)

/-- Expected value of a single coordinate indicator under `bernoulliHomMeasure V p`. -/
@[simp]
theorem integral_bernoulliCoordInd (p : unitInterval) (x : V) :
    ∫ ω, bernoulliCoordInd x ω ∂bernoulliHomMeasure V p = (p : ℝ) := by
  have heq : bernoulliCoordInd x = {ω : V → Bool | ω x = true}.indicator 1 := by
    ext ω; rw [bernoulliCoordInd_def]; cases h : ω x <;> simp [h]
  have hmeas : MeasurableSet {ω : V → Bool | ω x = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply x)
  rw [heq, integral_indicator_one hmeas, bernoulliHomMeasure_def,
    bernoulliProdMeasure_real_eval_true]

/-- Expected cardinality of `bernoulliSubset S ω` under `bernoulliHomMeasure V p`. -/
@[simp]
theorem integral_card_bernoulliSubset (p : unitInterval) (S : Finset V) :
    ∫ ω, ((bernoulliSubset S ω).card : ℝ) ∂bernoulliHomMeasure V p = (p : ℝ) * S.card := by
  simp_rw [card_bernoulliSubset_eq_sum]
  rw [integral_finsetSum S fun x _ ↦
    Integrable.of_mem_Icc 0 1 (measurable_bernoulliCoordInd x).aemeasurable
      (Filter.Eventually.of_forall (bernoulliCoordInd_mem_Icc x))]
  simp [mul_comm]

/-- **Upper-tail Chernoff bound for `bernoulliSubset`**: whenever `2 * (p * S.card) ≤ lam`,
`(bernoulliHomMeasure V p).real {ω | lam ≤ (bernoulliSubset S ω).card} ≤ exp (-lam / 6)`. -/
theorem bernoulliHomMeasure_real_card_bernoulliSubset_ge_le_exp
    (p : unitInterval) (S : Finset V) {lam : ℝ} (hlam : 2 * ((p : ℝ) * S.card) ≤ lam) :
    (bernoulliHomMeasure V p).real {ω | lam ≤ ((bernoulliSubset S ω).card : ℝ)} ≤
      Real.exp (-lam / 6) := by
  simp_rw [card_bernoulliSubset_eq_sum]
  refine measureReal_sum_ge_le_exp_neg_div_six (iIndepFun_bernoulliCoordInd V p)
    (fun x _ ↦ (measurable_bernoulliCoordInd x).aemeasurable)
    (fun x _ ↦ Filter.Eventually.of_forall (bernoulliCoordInd_mem_Icc x)) ?_
  simpa [mul_comm] using hlam

/-- **Lower-tail Chernoff bound (`≤`) for `bernoulliSubset`**:
`(bernoulliHomMeasure V p).real {ω | (bernoulliSubset S ω).card ≤ (p * S.card) / 2} ≤
  exp (-(p * S.card) / 8)`. -/
theorem bernoulliHomMeasure_real_card_bernoulliSubset_le_half_le_exp
    (p : unitInterval) (S : Finset V) :
    (bernoulliHomMeasure V p).real
      {ω | ((bernoulliSubset S ω).card : ℝ) ≤ ((p : ℝ) * S.card) / 2} ≤
      Real.exp (-((p : ℝ) * S.card) / 8) := by
  simp_rw [card_bernoulliSubset_eq_sum]
  have h := measureReal_sum_le_half_le_exp_neg_div_eight (iIndepFun_bernoulliCoordInd V p)
    (s := S) (fun x _ ↦ (measurable_bernoulliCoordInd x).aemeasurable)
    (fun x _ ↦ Filter.Eventually.of_forall (bernoulliCoordInd_mem_Icc x))
  have hsum :
      (∑ x ∈ S, ∫ ω, bernoulliCoordInd x ω ∂bernoulliHomMeasure V p) = (p : ℝ) * S.card := by
    simp [mul_comm]
  rwa [hsum] at h

/-- **Monotone strict lower-tail Chernoff bound for `bernoulliSubset`**: for any lower bound
`m ≤ p * S.card` on expected size,
`(bernoulliHomMeasure V p).real {ω | (bernoulliSubset S ω).card < m / 2} ≤ exp (-m / 8)`. -/
theorem bernoulliHomMeasure_real_card_bernoulliSubset_lt_div_two_le_exp
    (p : unitInterval) (S : Finset V) {m : ℝ} (hm : m ≤ (p : ℝ) * S.card) :
    (bernoulliHomMeasure V p).real {ω | ((bernoulliSubset S ω).card : ℝ) < m / 2} ≤
      Real.exp (-m / 8) := by
  refine (measureReal_mono fun _ hω ↦ ?_).trans
    ((bernoulliHomMeasure_real_card_bernoulliSubset_le_half_le_exp p S).trans ?_)
  · simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
  · exact Real.exp_le_exp.mpr (by linarith)

/-- **Strict lower-tail Chernoff bound (`<`) for `bernoulliSubset`**:
`(bernoulliHomMeasure V p).real {ω | (bernoulliSubset S ω).card < (p * S.card) / 2} ≤
  exp (-(p * S.card) / 8)`. -/
theorem bernoulliHomMeasure_real_card_bernoulliSubset_lt_half_le_exp
    (p : unitInterval) (S : Finset V) :
    (bernoulliHomMeasure V p).real
      {ω | ((bernoulliSubset S ω).card : ℝ) < ((p : ℝ) * S.card) / 2} ≤
      Real.exp (-((p : ℝ) * S.card) / 8) :=
  bernoulliHomMeasure_real_card_bernoulliSubset_lt_div_two_le_exp p S le_rfl

/-- **Union bound over a finite family `ℱ : Finset (Finset V)`**: if every `F ∈ ℱ` satisfies
`2 * (p * F.card) ≤ lam`, the probability that some `F ∈ ℱ` has `(bernoulliSubset F ω).card ≥ lam`
is at most `ℱ.card * exp (-lam / 6)`. -/
theorem bernoulliHomMeasure_real_exists_card_bernoulliSubset_ge_le
    (p : unitInterval) (ℱ : Finset (Finset V)) {lam : ℝ}
    (hlam : ∀ F ∈ ℱ, 2 * ((p : ℝ) * F.card) ≤ lam) :
    (bernoulliHomMeasure V p).real
      {ω | ∃ F ∈ ℱ, lam ≤ ((bernoulliSubset F ω).card : ℝ)} ≤
      ℱ.card * Real.exp (-lam / 6) := by
  classical
  have hset : {ω : V → Bool | ∃ F ∈ ℱ, lam ≤ ((bernoulliSubset F ω).card : ℝ)} =
      ⋃ F ∈ ℱ, {ω | lam ≤ ((bernoulliSubset F ω).card : ℝ)} := by ext ω; simp
  rw [hset]
  refine (measureReal_biUnion_finset_le ℱ _).trans ?_
  calc
    (∑ F ∈ ℱ, (bernoulliHomMeasure V p).real {ω | lam ≤ ((bernoulliSubset F ω).card : ℝ)})
      ≤ ∑ _F ∈ ℱ, Real.exp (-lam / 6) :=
        Finset.sum_le_sum fun F hF ↦
          bernoulliHomMeasure_real_card_bernoulliSubset_ge_le_exp p F (hlam F hF)
    _ = ℱ.card * Real.exp (-lam / 6) := by simp

private lemma measurableSet_forall_eq_true (T : Finset V) :
    MeasurableSet {ω : V → Bool | ∀ x ∈ T, ω x = true} := by
  have heq : {ω : V → Bool | ∀ x ∈ T, ω x = true} = ⋂ x ∈ T, {ω | ω x = true} := by ext ω; simp
  rw [heq]
  exact MeasurableSet.biInter T.countable_toSet fun x _ ↦
    (measurableSet_singleton true).preimage (measurable_pi_apply x)

/-- Under `bernoulliHomMeasure V p`, the probability that all coordinates of `T : Finset V` are
`true` equals `p ^ T.card`. -/
theorem bernoulliHomMeasure_real_forall_eq_true (p : unitInterval) (T : Finset V) :
    (bernoulliHomMeasure V p).real {ω | ∀ x ∈ T, ω x = true} = (p : ℝ) ^ T.card := by
  classical
  let U : Set V := (T : Set V)
  have hpre : {ω : V → Bool | ∀ x ∈ T, ω x = true} =
      U.domRestrict ⁻¹' ({fun _ : U ↦ true} : Set (U → Bool)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
      Subtype.forall]
    rfl
  have hmeas_dom : Measurable (U.domRestrict : (V → Bool) → (U → Bool)) :=
    Measurable.of_eval fun x : U ↦ measurable_pi_apply (x : V)
  have hmeas_sing : MeasurableSet ({fun _ : U ↦ true} : Set (U → Bool)) := by
    rw [measurableSpace_pi_bool_eq_top]; trivial
  rw [hpre, measureReal_def, ← Measure.map_apply hmeas_dom hmeas_sing, ← measureReal_def,
    bernoulliHomMeasure_def, map_domRestrict_bernoulliProdMeasure,
    bernoulliProdMeasure_real_singleton]
  simp [U]

/-- Expected number of surviving `k`-element subsets in a uniform family `𝒯 : Finset (Finset V)`
under `bernoulliHomMeasure V p` equals `p ^ k * 𝒯.card`. -/
theorem integral_card_filter_bernoulliHomMeasure_of_card_eq
    (p : unitInterval) (𝒯 : Finset (Finset V)) {k : ℕ} (hk : ∀ T ∈ 𝒯, T.card = k) :
    ∫ ω, ((𝒯.filter (fun T ↦ ∀ x ∈ T, ω x = true)).card : ℝ) ∂bernoulliHomMeasure V p =
      (p : ℝ) ^ k * 𝒯.card := by
  have hsum_fn : ∀ ω : V → Bool,
      ((𝒯.filter (fun T ↦ ∀ x ∈ T, ω x = true)).card : ℝ) =
        ∑ T ∈ 𝒯, ({ω' : V → Bool | ∀ x ∈ T, ω' x = true}.indicator (1 : (V → Bool) → ℝ)) ω :=
    fun ω ↦ by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      by_cases hT : ∀ x ∈ T, ω x = true <;> simp [Set.indicator, hT]
  have hint : ∀ T ∈ 𝒯,
      Integrable ({ω' : V → Bool | ∀ x ∈ T, ω' x = true}.indicator (1 : (V → Bool) → ℝ))
        (bernoulliHomMeasure V p) :=
    fun T _ ↦ (integrable_const (1 : ℝ)).indicator (measurableSet_forall_eq_true T)
  simp_rw [hsum_fn]
  rw [integral_finsetSum 𝒯 hint]
  calc
    (∑ T ∈ 𝒯, ∫ ω, ({ω' : V → Bool | ∀ x ∈ T, ω' x = true}.indicator (1 : (V → Bool) → ℝ)) ω
        ∂bernoulliHomMeasure V p)
      = ∑ T ∈ 𝒯, (p : ℝ) ^ T.card := by
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [integral_indicator_one (measurableSet_forall_eq_true T),
          bernoulliHomMeasure_real_forall_eq_true]
    _ = ∑ _T ∈ 𝒯, (p : ℝ) ^ k := Finset.sum_congr rfl fun T hT ↦ by rw [hk T hT]
    _ = (p : ℝ) ^ k * 𝒯.card := by simp [mul_comm]

/-- **Markov upper-tail bound for surviving `k`-sets**: if every `T ∈ 𝒯` has cardinality `k` and
`0 < a`, the probability that at least `a` sets in `𝒯` survive is at most `(p ^ k * 𝒯.card) / a`. -/
theorem bernoulliHomMeasure_real_card_filter_ge_le
    (p : unitInterval) (𝒯 : Finset (Finset V)) {k : ℕ} (hk : ∀ T ∈ 𝒯, T.card = k)
    {a : ℝ} (ha : 0 < a) :
    (bernoulliHomMeasure V p).real
      {ω | a ≤ ((𝒯.filter (fun T ↦ ∀ x ∈ T, ω x = true)).card : ℝ)} ≤
      ((p : ℝ) ^ k * 𝒯.card) / a := by
  set Y : (V → Bool) → ℝ := fun ω ↦ ((𝒯.filter (fun T ↦ ∀ x ∈ T, ω x = true)).card : ℝ)
  have hY_meas : Measurable Y := by
    have hY_eq : Y = fun ω ↦ ∑ T ∈ 𝒯, if ∀ x ∈ T, ω x = true then (1 : ℝ) else 0 := by
      ext ω; dsimp only [Y]; rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      by_cases hT : ∀ x ∈ T, ω x = true <;> simp [hT]
    rw [hY_eq]
    exact Finset.measurable_sum 𝒯 fun T _ ↦
      measurable_const.piecewise (measurableSet_forall_eq_true T) measurable_const
  have hY_int : Integrable Y (bernoulliHomMeasure V p) := by
    refine Integrable.of_mem_Icc 0 (𝒯.card : ℝ) hY_meas.aemeasurable
      (Filter.Eventually.of_forall fun ω ↦ ⟨Nat.cast_nonneg _, ?_⟩)
    change ((𝒯.filter (fun T ↦ ∀ x ∈ T, ω x = true)).card : ℝ) ≤ (𝒯.card : ℝ)
    exact_mod_cast Finset.card_filter_le 𝒯 _
  have hA_meas : MeasurableSet {ω : V → Bool | a ≤ Y ω} := measurableSet_Ici.preimage hY_meas
  have hmarkov : a * (bernoulliHomMeasure V p).real {ω | a ≤ Y ω} ≤
      ∫ ω, Y ω ∂bernoulliHomMeasure V p := by
    have hind_int : Integrable ({ω : V → Bool | a ≤ Y ω}.indicator fun _ ↦ a)
        (bernoulliHomMeasure V p) := (integrable_const a).indicator hA_meas
    have hpt : ∀ ω : V → Bool,
        ({ω' : V → Bool | a ≤ Y ω'}.indicator fun _ ↦ a) ω ≤ Y ω := fun ω ↦ by
      by_cases hω : a ≤ Y ω
      · simp [hω]
      · simp only [Set.mem_ofPred_eq, hω, not_false_eq_true, Set.indicator_of_notMem]
        exact Nat.cast_nonneg _
    calc
      a * (bernoulliHomMeasure V p).real {ω | a ≤ Y ω}
        = ∫ ω, ({ω' : V → Bool | a ≤ Y ω'}.indicator fun _ ↦ a) ω ∂bernoulliHomMeasure V p := by
          rw [integral_indicator_const a hA_meas, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, Y ω ∂bernoulliHomMeasure V p := integral_mono hind_int hY_int hpt
  rw [le_div_iff₀ ha, mul_comm, ← integral_card_filter_bernoulliHomMeasure_of_card_eq p 𝒯 hk]
  exact hmarkov

/-- **Three-event probabilistic existence**: if the real probabilities of `E₁ᶜ`, `E₂ᶜ`, and `E₃ᶜ`
under `bernoulliHomMeasure V p` sum to strictly less than `1`, there exists `ω : V → Bool` lying
simultaneously in `E₁`, `E₂`, and `E₃`. -/
theorem exists_of_bernoulliHomMeasure_real_compl_sum_lt_one
    (p : unitInterval) {E₁ E₂ E₃ : Set (V → Bool)}
    (hsum : (bernoulliHomMeasure V p).real E₁ᶜ + (bernoulliHomMeasure V p).real E₂ᶜ +
      (bernoulliHomMeasure V p).real E₃ᶜ < 1) :
    ∃ ω : V → Bool, ω ∈ E₁ ∧ ω ∈ E₂ ∧ ω ∈ E₃ := by
  by_contra! hall
  have hcov : (Set.univ : Set (V → Bool)) ⊆ E₁ᶜ ∪ E₂ᶜ ∪ E₃ᶜ := fun ω _ ↦ by
    simp only [Set.mem_union, Set.mem_compl_iff]
    by_cases h1 : ω ∈ E₁
    · by_cases h2 : ω ∈ E₂
      · exact Or.inr (hall ω h1 h2)
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)
  have h1 : (1 : ℝ) ≤ (bernoulliHomMeasure V p).real (E₁ᶜ ∪ E₂ᶜ ∪ E₃ᶜ) := by
    have hm := measureReal_mono (μ := bernoulliHomMeasure V p) hcov
    simpa using hm
  have h2 : (bernoulliHomMeasure V p).real (E₁ᶜ ∪ E₂ᶜ ∪ E₃ᶜ) ≤
      (bernoulliHomMeasure V p).real E₁ᶜ + (bernoulliHomMeasure V p).real E₂ᶜ +
        (bernoulliHomMeasure V p).real E₃ᶜ := by
    calc
      (bernoulliHomMeasure V p).real (E₁ᶜ ∪ E₂ᶜ ∪ E₃ᶜ)
        ≤ (bernoulliHomMeasure V p).real (E₁ᶜ ∪ E₂ᶜ) + (bernoulliHomMeasure V p).real E₃ᶜ :=
          measureReal_union_le _ _
      _ ≤ (bernoulliHomMeasure V p).real E₁ᶜ + (bernoulliHomMeasure V p).real E₂ᶜ +
            (bernoulliHomMeasure V p).real E₃ᶜ := by
          gcongr; exact measureReal_union_le _ _
  linarith

end BernoulliSubset

end Papers.arxiv_2301_10129
