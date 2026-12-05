module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyang Xu, Hu Ding, "A Novel Skip
   Orthogonal List for Dynamic Optimal Transport Problem", arXiv:2310.18446 (v5),
   https://arxiv.org/abs/2310.18446, DOI: https://doi.org/10.1609/aaai.v38i18.30073. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18446.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Probability.Moments.SubGaussian

/-!
# Layer Cardinalities and Big-Level Tail Bound for 2D Skip Orthogonal Lists

Formalization of the layer-size foundations and Lemma 1 (Appendix A)
of `arXiv:2310.18446v5` under standard Lean axioms:

1. **Layer Cardinalities and Total Node Count**: sizes `skipLayerSize h ℓ` of surviving key
   sets `S_ℓ = {s ∈ S | ℓ ≤ h s}`, total node count `skipTotalNodes h = ∑ ℓ, (skipLayerSize h ℓ)^2`,
   and decomposition into big levels (`4 / (1 - p)^2 * log n ≤ skipLayerSize h ℓ`) and small levels.
2. **Conditional Geometric Height Measure**: restriction and factorization of `canonicalSkipMeasure`
   above level `ℓ` onto `condGeomMeasure p ℓ` (Lemmas 1 and 2, Appendix A).
3. **Big-Level Tail Bound (Lemma 1, Appendix A)**: single-step Binomial/Bernoulli
   concentration via Hoeffding's inequality (`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` and
   `ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`), deterministic geometric
   decay bound, and union bound over `⌊log_{2/(1+p)} n⌋₊` big levels giving
   `Pr[N_b > 4 / (3 - 2 * p - p^2) * n^2] ≤ log_{2/(1+p)} n / n^2`.

## Main declarations

- `Papers.arxiv_2310_18446.skipLayerSize`, `Papers.arxiv_2310_18446.skipTotalNodes`,
  `Papers.arxiv_2310_18446.bigLevelNodes`, `Papers.arxiv_2310_18446.smallLevelNodes`,
  `Papers.arxiv_2310_18446.skipTotalNodes_eq_bigLevelNodes_add_smallLevelNodes`
- `Papers.arxiv_2310_18446.bigLevelNodes_le_of_step_decay`,
  `Papers.arxiv_2310_18446.bigLevelNodes_tail_bound`

## Source correspondence

- `appendix.tex` (`arXiv:2310.18446v5`):
  - Appendix A (*Space Complexity of Skip Orthogonal List*): `skipLayerSize`, `skipTotalNodes`,
    `bigLevelNodes`, `smallLevelNodes`, `skipTotalNodes_eq_bigLevelNodes_add_smallLevelNodes`.
  - Lemma 1 (Appendix A): `bigLevelNodes_le_of_step_decay`,
    `bigLevelNodes_tail_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_18446

open Finset Function MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### 1. Layer Cardinalities and Total Node Count -/

section LayerCounts

variable {S : Type*} [Fintype S]

/-- Number `m_ℓ = |{s ∈ S | ℓ ≤ h s}|` of keys surviving to level `ℓ` of a Skip Orthogonal
List. -/
def skipLayerSize (h : S → ℕ) (ℓ : ℕ) : ℕ := by
  classical
  exact #(Finset.univ.filter fun s : S ↦ ℓ ≤ h s)

/-- Definitional equation for `skipLayerSize`. -/
lemma skipLayerSize_def (h : S → ℕ) (ℓ : ℕ) :
    skipLayerSize h ℓ = by
      classical
      exact #(Finset.univ.filter fun s : S ↦ ℓ ≤ h s) := by rfl

/-- At bottom level `0`, all `|S|` keys survive: `skipLayerSize h 0 = Fintype.card S`. -/
@[simp]
theorem skipLayerSize_zero (h : S → ℕ) : skipLayerSize h 0 = Fintype.card S := by
  classical
  rw [skipLayerSize_def]
  simp

/-- Level sizes are antitone in the level index `ℓ`. -/
theorem skipLayerSize_antitone (h : S → ℕ) : Antitone (skipLayerSize h) := by
  classical
  intro ℓ₁ ℓ₂ hle
  simp only [skipLayerSize_def]
  exact Finset.card_le_card fun s hs ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact hle.trans hs

/-- Every level size is bounded above by `Fintype.card S`. -/
theorem skipLayerSize_le_card (h : S → ℕ) (ℓ : ℕ) : skipLayerSize h ℓ ≤ Fintype.card S := by
  calc skipLayerSize h ℓ ≤ skipLayerSize h 0 := skipLayerSize_antitone h (Nat.zero_le ℓ)
    _ = Fintype.card S := skipLayerSize_zero h

/-- Above `skipTopLevel h`, every level is empty (`skipLayerSize h ℓ = 0`). -/
theorem skipLayerSize_eq_zero_of_lt [Nonempty S] (h : S → ℕ) {ℓ : ℕ}
    (hℓ : skipTopLevel h < ℓ) : skipLayerSize h ℓ = 0 := by
  classical
  rw [skipLayerSize_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _ hs
  exact not_le.mpr (lt_of_le_of_lt (le_skipTopLevel h s) hℓ) hs

/-- Total number of 2D Skip Orthogonal List nodes
`N = ∑_{ℓ=0}^{skipTopLevel h} (skipLayerSize h ℓ)^2`. -/
def skipTotalNodes [Nonempty S] (h : S → ℕ) : ℕ :=
  ∑ ℓ ∈ Finset.range (skipTopLevel h + 1), (skipLayerSize h ℓ) ^ 2

/-- Definitional equation for `skipTotalNodes`. -/
lemma skipTotalNodes_def [Nonempty S] (h : S → ℕ) :
    skipTotalNodes h =
      ∑ ℓ ∈ Finset.range (skipTopLevel h + 1), (skipLayerSize h ℓ) ^ 2 := by rfl

/-- Real-valued `skipTotalNodes h` equals the infinite series `∑' ℓ : ℕ, (skipLayerSize h ℓ)^2`. -/
theorem skipTotalNodes_cast_eq_tsum [Nonempty S] (h : S → ℕ) :
    (skipTotalNodes h : ℝ) = ∑' ℓ : ℕ, (skipLayerSize h ℓ : ℝ) ^ 2 := by
  let f : ℕ → ℝ := fun ℓ ↦ (skipLayerSize h ℓ : ℝ) ^ 2
  have hzero : ∀ ℓ ≥ skipTopLevel h + 1, f ℓ = 0 := fun ℓ hℓ ↦ by
    simp [f, skipLayerSize_eq_zero_of_lt h (Nat.lt_of_succ_le hℓ)]
  have hsumm : Summable f :=
    summable_of_ne_finset_zero (s := Finset.range (skipTopLevel h + 1)) fun ℓ hℓ ↦
      hzero ℓ (Nat.not_lt.mp (Finset.mem_range.not.mp hℓ))
  rw [skipTotalNodes_def, Nat.cast_sum, ← hsumm.sum_add_tsum_nat_add (skipTopLevel h + 1)]
  have htail : ∀ k : ℕ, f (k + (skipTopLevel h + 1)) = 0 := fun k ↦
    hzero (k + (skipTopLevel h + 1)) (Nat.le_add_left _ _)
  simp_rw [htail]
  simp [f]

/-- Number `N_b` of nodes in big levels (`4 / (1 - p)^2 * log |S| ≤ skipLayerSize h ℓ`). -/
def bigLevelNodes [Nonempty S] (h : S → ℕ) (p : ℝ) : ℕ := by
  classical
  exact ∑ ℓ ∈ (Finset.range (skipTopLevel h + 1)).filter
    (fun ℓ ↦ 4 / (1 - p) ^ 2 * Real.log (Fintype.card S) ≤ (skipLayerSize h ℓ : ℝ)),
    (skipLayerSize h ℓ) ^ 2

/-- Definitional equation for `bigLevelNodes`. -/
lemma bigLevelNodes_def [Nonempty S] (h : S → ℕ) (p : ℝ) :
    bigLevelNodes h p = by
      classical
      exact ∑ ℓ ∈ (Finset.range (skipTopLevel h + 1)).filter
        (fun ℓ ↦ 4 / (1 - p) ^ 2 * Real.log (Fintype.card S) ≤ (skipLayerSize h ℓ : ℝ)),
        (skipLayerSize h ℓ) ^ 2 := by rfl

/-- Number `N_s` of nodes in small levels (`skipLayerSize h ℓ < 4 / (1 - p)^2 * log |S|`). -/
def smallLevelNodes [Nonempty S] (h : S → ℕ) (p : ℝ) : ℕ := by
  classical
  exact ∑ ℓ ∈ (Finset.range (skipTopLevel h + 1)).filter
    (fun ℓ ↦ (skipLayerSize h ℓ : ℝ) < 4 / (1 - p) ^ 2 * Real.log (Fintype.card S)),
    (skipLayerSize h ℓ) ^ 2

/-- Definitional equation for `smallLevelNodes`. -/
lemma smallLevelNodes_def [Nonempty S] (h : S → ℕ) (p : ℝ) :
    smallLevelNodes h p = by
      classical
      exact ∑ ℓ ∈ (Finset.range (skipTopLevel h + 1)).filter
        (fun ℓ ↦ (skipLayerSize h ℓ : ℝ) < 4 / (1 - p) ^ 2 * Real.log (Fintype.card S)),
        (skipLayerSize h ℓ) ^ 2 := by rfl

/-- Decomposition `N = N_b + N_s` of total nodes into big-level and small-level nodes. -/
theorem skipTotalNodes_eq_bigLevelNodes_add_smallLevelNodes [Nonempty S] (h : S → ℕ) (p : ℝ) :
    skipTotalNodes h = bigLevelNodes h p + smallLevelNodes h p := by
  classical
  rw [skipTotalNodes_def, bigLevelNodes_def, smallLevelNodes_def]
  have hnot :
      ((Finset.range (skipTopLevel h + 1)).filter fun ℓ ↦
        (skipLayerSize h ℓ : ℝ) < 4 / (1 - p) ^ 2 * Real.log (Fintype.card S)) =
      (Finset.range (skipTopLevel h + 1)).filter fun ℓ ↦
        ¬ (4 / (1 - p) ^ 2 * Real.log (Fintype.card S) ≤ (skipLayerSize h ℓ : ℝ)) := by
    ext ℓ
    simp only [Finset.mem_filter, not_le]
  rw [hnot]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

end LayerCounts

/-! ### 2. Conditioning and Product-Measure Helpers -/

section ProductConditioning

/-- Geometric height measure conditioned on surviving to level `ℓ`, i.e., restricted and
normalized to `Set.Ici ℓ`. -/
def condGeomMeasure (p : ℝ) (ℓ : ℕ) : Measure ℕ :=
  ((skipGeomMeasure p) (Set.Ici ℓ))⁻¹ • (skipGeomMeasure p).restrict (Set.Ici ℓ)

private lemma skipGeomMeasure_Ici_ne_zero {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (ℓ : ℕ) :
    skipGeomMeasure p (Set.Ici ℓ) ≠ 0 := by
  intro h0
  have hr := skipGeomMeasure_real_Ici hp₀ hp₁ ℓ
  rw [Measure.real, h0, ENNReal.toReal_zero] at hr
  exact (pow_pos hp₀ ℓ).ne hr

/-- `condGeomMeasure p ℓ` is a probability measure whenever `0 < p < 1`. -/
theorem isProbabilityMeasure_condGeom {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (ℓ : ℕ) :
    IsProbabilityMeasure (condGeomMeasure p ℓ) := by
  refine ⟨?_⟩
  rw [condGeomMeasure, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel (skipGeomMeasure_Ici_ne_zero hp₀ hp₁ ℓ) (measure_ne_top _ _)]

private lemma condGeomMeasure_real_apply_of_subset {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {ℓ : ℕ} {s : Set ℕ} (hs : s ⊆ Set.Ici ℓ) :
    (skipGeomMeasure p).real s = p ^ ℓ * (condGeomMeasure p ℓ).real s := by
  have h1 : condGeomMeasure p ℓ s = ((skipGeomMeasure p) (Set.Ici ℓ))⁻¹ * skipGeomMeasure p s := by
    rw [condGeomMeasure, smul_apply, Measure.restrict_apply MeasurableSet.of_discrete,
      Set.inter_eq_left.mpr hs, smul_eq_mul]
  have hr := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv] at hr
  change (condGeomMeasure p ℓ).real s =
    ((skipGeomMeasure p).real (Set.Ici ℓ))⁻¹ * (skipGeomMeasure p).real s at hr
  rw [skipGeomMeasure_real_Ici hp₀ hp₁ ℓ] at hr
  have hpne : p ^ ℓ ≠ 0 := (pow_pos hp₀ ℓ).ne'
  calc (skipGeomMeasure p).real s = p ^ ℓ * ((p ^ ℓ)⁻¹ * (skipGeomMeasure p).real s) := by
        field_simp
    _ = p ^ ℓ * (condGeomMeasure p ℓ).real s := by rw [← hr]

/-- Conditional tail probability `(condGeomMeasure p ℓ).real (Set.Ici (ℓ + d)) = p ^ d`. -/
theorem condGeomMeasure_real_Ici_add {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (ℓ d : ℕ) :
    (condGeomMeasure p ℓ).real (Set.Ici (ℓ + d)) = p ^ d := by
  have hsub : Set.Ici (ℓ + d) ⊆ Set.Ici ℓ := Set.Ici_subset_Ici.mpr (Nat.le_add_right ℓ d)
  have h1 := condGeomMeasure_real_apply_of_subset hp₀ hp₁ hsub
  rw [skipGeomMeasure_real_Ici hp₀ hp₁ (ℓ + d), pow_add] at h1
  exact mul_left_cancel₀ (pow_pos hp₀ ℓ).ne' h1.symm

private lemma pi_condGeomMeasure_real_factor {ι : Type*} [Fintype ι] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (ℓ : ℕ) {U : Set (ι → ℕ)}
    (hU : U ⊆ {y : ι → ℕ | ∀ i : ι, ℓ ≤ y i}) :
    (Measure.pi fun _ : ι ↦ skipGeomMeasure p).real U =
      (p ^ ℓ) ^ Fintype.card ι * (Measure.pi fun _ : ι ↦ condGeomMeasure p ℓ).real U := by
  have hprob : IsProbabilityMeasure (condGeomMeasure p ℓ) :=
    isProbabilityMeasure_condGeom hp₀ hp₁ ℓ
  let μ_res : ι → Measure ℕ := fun _ ↦ (skipGeomMeasure p).restrict (Set.Ici ℓ)
  have h_eq1 : Measure.pi μ_res =
      (Measure.pi fun _ : ι ↦ skipGeomMeasure p).restrict (Set.univ.pi fun _ ↦ Set.Ici ℓ) := by
    refine Measure.pi_eq fun s _ ↦ ?_
    have hinter : Set.univ.pi s ∩ Set.univ.pi (fun _ : ι ↦ Set.Ici ℓ) =
        Set.univ.pi fun i : ι ↦ s i ∩ Set.Ici ℓ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Ici, forall_true_left]
      exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
    rw [Measure.restrict_apply MeasurableSet.of_discrete, hinter, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Measure.restrict_apply MeasurableSet.of_discrete]
  have h_eq2 : Measure.pi μ_res =
      ((skipGeomMeasure p) (Set.Ici ℓ)) ^ Fintype.card ι •
        Measure.pi fun _ : ι ↦ condGeomMeasure p ℓ := by
    refine Measure.pi_eq fun s _ ↦ ?_
    rw [smul_apply, Measure.pi_pi, smul_eq_mul, ← Finset.card_univ,
      ← Finset.prod_const ((skipGeomMeasure p) (Set.Ici ℓ)), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [condGeomMeasure, smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (skipGeomMeasure_Ici_ne_zero hp₀ hp₁ ℓ) (measure_ne_top _ _),
      one_mul]
  have hU' : U ⊆ Set.univ.pi fun _ ↦ Set.Ici ℓ := fun y hy i _ ↦ hU hy i
  have hmeas : (Measure.pi μ_res) U =
      (((skipGeomMeasure p) (Set.Ici ℓ)) ^ Fintype.card ι) *
        (Measure.pi fun _ : ι ↦ condGeomMeasure p ℓ) U := by
    rw [h_eq2, smul_apply, smul_eq_mul]
  rw [h_eq1, Measure.restrict_apply MeasurableSet.of_discrete, Set.inter_eq_left.mpr hU'] at hmeas
  have hr := congrArg ENNReal.toReal hmeas
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow] at hr
  change (Measure.pi fun _ : ι ↦ skipGeomMeasure p).real U =
    ((skipGeomMeasure p).real (Set.Ici ℓ)) ^ Fintype.card ι *
      (Measure.pi fun _ : ι ↦ condGeomMeasure p ℓ).real U at hr
  rwa [skipGeomMeasure_real_Ici hp₀ hp₁ ℓ] at hr

/-- Product-measure conditioning factorization of `canonicalSkipMeasure S p` on a subset `A`
surviving to level `ℓ`. -/
theorem canonicalSkipMeasure_subset_cond_factor {S : Type*} [Fintype S] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) (A : Finset S) (ℓ : ℕ)
    {U : Set ({s : S // s ∈ A} → ℕ)} (hU : U ⊆ {y | ∀ a, ℓ ≤ y a})
    (V : Set ({s : S // s ∉ A} → ℕ)) :
    by
      classical
      let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S ↦ ℕ) (fun s ↦ s ∈ A)
      exact (canonicalSkipMeasure S p).real (e ⁻¹' (U ×ˢ V)) =
        (canonicalSkipMeasure S p).real (e ⁻¹' ({y | ∀ a, ℓ ≤ y a} ×ˢ V)) *
          (Measure.pi fun _ : {s : S // s ∈ A} ↦ condGeomMeasure p ℓ).real U := by
  classical
  dsimp only
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S ↦ ℕ) (fun s ↦ s ∈ A)
  have hprob : IsProbabilityMeasure (condGeomMeasure p ℓ) :=
    isProbabilityMeasure_condGeom hp₀ hp₁ ℓ
  have hmp := measurePreserving_piEquivPiSubtypeProd
    (fun _ : S ↦ skipGeomMeasure p) (fun s ↦ s ∈ A)
  have hpi_eq :
      (@Measure.pi {s : S // s ∈ A} (fun _ ↦ ℕ) (Subtype.fintype fun s ↦ s ∈ A)
        (fun _ ↦ inferInstance) (fun _ ↦ skipGeomMeasure p)) =
      Measure.pi (fun _ : {s : S // s ∈ A} ↦ skipGeomMeasure p) :=
    congrArg
      (fun ft : Fintype {s : S // s ∈ A} ↦
        @Measure.pi {s : S // s ∈ A} (fun _ ↦ ℕ) ft (fun _ ↦ inferInstance)
          (fun _ ↦ skipGeomMeasure p))
      (Subsingleton.elim _ _)
  have h1 : (canonicalSkipMeasure S p).real (e ⁻¹' (U ×ˢ V)) =
      (Measure.pi fun _ : {s : S // s ∈ A} ↦ skipGeomMeasure p).real U *
        (Measure.pi fun _ : {s : S // s ∉ A} ↦ skipGeomMeasure p).real V := by
    dsimp only [e]
    rw [canonicalSkipMeasure_def, Measure.real,
      hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
      Measure.prod_prod, ENNReal.toReal_mul]
    simp only [Measure.real, hpi_eq]
  have h2 : (canonicalSkipMeasure S p).real (e ⁻¹' ({y | ∀ a, ℓ ≤ y a} ×ˢ V)) =
      (Measure.pi fun _ : {s : S // s ∈ A} ↦ skipGeomMeasure p).real {y | ∀ a, ℓ ≤ y a} *
        (Measure.pi fun _ : {s : S // s ∉ A} ↦ skipGeomMeasure p).real V := by
    dsimp only [e]
    rw [canonicalSkipMeasure_def, Measure.real,
      hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
      Measure.prod_prod, ENNReal.toReal_mul]
    simp only [Measure.real, hpi_eq]
  have hfull : (Measure.pi fun _ : {s : S // s ∈ A} ↦ condGeomMeasure p ℓ).real
      {y | ∀ a, ℓ ≤ y a} = 1 := by
    have hset : ({y : {s : S // s ∈ A} → ℕ | ∀ a, ℓ ≤ y a}) = Set.univ.pi fun _ ↦ Set.Ici ℓ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Ici, forall_true_left]
    rw [hset, Measure.real, Measure.pi_pi]
    have hprod : (∏ _ : {s : S // s ∈ A}, (condGeomMeasure p ℓ) (Set.Ici ℓ)) = 1 := by
      refine Finset.prod_eq_one fun a _ ↦ ?_
      have hr := condGeomMeasure_real_Ici_add hp₀ hp₁ ℓ 0
      rw [add_zero, pow_zero, Measure.real] at hr
      rw [ENNReal.toReal_eq_one_iff] at hr
      exact hr
    rw [hprod, ENNReal.toReal_one]
  have hrefl : ({y : {s : S // s ∈ A} → ℕ | ∀ a, ℓ ≤ y a}) ⊆
      {y : {s : S // s ∈ A} → ℕ | ∀ a, ℓ ≤ y a} := fun _ h ↦ h
  rw [h1, h2, pi_condGeomMeasure_real_factor hp₀ hp₁ ℓ hU,
    pi_condGeomMeasure_real_factor hp₀ hp₁ ℓ hrefl, hfull, mul_one]
  ring

end ProductConditioning

/-! ### 3. Big-Level Tail Bound (Lemma 1, Appendix A) -/

section BigLevelBound

private lemma bernoulli_sum_hoeffding_tail {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℕ}
    (hindep : iIndepFun X μ) (hX_meas : ∀ i : ι, Measurable (X i))
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hbern : ∀ i : ι, μ.real {ω | X i ω = 1} = p ∧ ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1)
    {n : ℝ} (hn : 1 ≤ n)
    (hm : 4 / (1 - p) ^ 2 * Real.log n ≤ (Fintype.card ι : ℝ)) :
    μ.real {ω | (1 + p) / 2 * (Fintype.card ι : ℝ) < ∑ i : ι, (X i ω : ℝ)} ≤
      1 / n ^ 2 := by
  let Y : ι → Ω → ℝ := fun i ω ↦ (X i ω : ℝ)
  have hY_meas : ∀ i : ι, AEMeasurable (Y i) μ :=
    fun i ↦ Measurable.of_discrete.comp_aemeasurable (hX_meas i).aemeasurable
  have hY_indep : iIndepFun Y μ :=
    hindep.comp (fun _ (k : ℕ) ↦ (k : ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hY_int : ∀ i : ι, μ[Y i] = p := by
    intro i
    have h_ae : Y i =ᵐ[μ] ({ω | X i ω = 1}.indicator (1 : Ω → ℝ)) := by
      filter_upwards [(hbern i).2] with ω hω
      rcases hω with h0 | h1
      · simp [Y, h0]
      · simp [Y, h1]
    have hmeas_s : MeasurableSet {ω | X i ω = 1} :=
      (hX_meas i) (MeasurableSet.singleton 1)
    rw [integral_congr_ae h_ae, integral_indicator_one hmeas_s, (hbern i).1]
  let m : ι → ℝ := fun i ↦ μ[Y i]
  let Z : ι → Ω → ℝ := fun i ω ↦ Y i ω - m i
  have hZ_indep : iIndepFun Z μ :=
    hY_indep.comp (fun i x ↦ x - m i) (fun _ ↦ measurable_id.sub_const _)
  have hZ_subG : ∀ i ∈ (Finset.univ : Finset ι),
      HasSubgaussianMGF (Z i) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := by
    intro i _
    refine hasSubgaussianMGF_of_mem_Icc (hY_meas i) ?_
    filter_upwards [(hbern i).2] with ω hω
    rcases hω with h0 | h1
    · simp [Y, h0]
    · simp [Y, h1]
  have hε : 0 ≤ (1 - p) / 2 * (Fintype.card ι : ℝ) := by
    have : 0 < 1 - p := by linarith
    positivity
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_indep hZ_subG hε
  have hsub : {ω | (1 + p) / 2 * (Fintype.card ι : ℝ) < ∑ i : ι, (X i ω : ℝ)} ⊆
      {ω | (1 - p) / 2 * (Fintype.card ι : ℝ) ≤ ∑ i : ι, Z i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Z, Y, m, hY_int, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hω ⊢
    linarith
  have hc_sum : (2 * ∑ _i ∈ (Finset.univ : Finset ι), ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0)) =
      (Fintype.card ι : ℝ) / 2 := by
    simp only [sub_zero, nnNorm_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    ring
  have hexp_eq : -((1 - p) / 2 * (Fintype.card ι : ℝ)) ^ 2 / ((Fintype.card ι : ℝ) / 2) =
      -(1 - p) ^ 2 / 2 * (Fintype.card ι : ℝ) := by
    field_simp
  have hexp_le : Real.exp (-(1 - p) ^ 2 / 2 * (Fintype.card ι : ℝ)) ≤ 1 / n ^ 2 := by
    have h1p : 0 < (1 - p) ^ 2 := sq_pos_of_pos (by linarith)
    have harg : -(1 - p) ^ 2 / 2 * (Fintype.card ι : ℝ) ≤ -2 * Real.log n := by
      calc -(1 - p) ^ 2 / 2 * (Fintype.card ι : ℝ)
        _ ≤ -(1 - p) ^ 2 / 2 * (4 / (1 - p) ^ 2 * Real.log n) := by nlinarith
        _ = -2 * Real.log n := by
          field_simp
          ring
    calc Real.exp (-(1 - p) ^ 2 / 2 * (Fintype.card ι : ℝ))
      _ ≤ Real.exp (-2 * Real.log n) := Real.exp_le_exp.mpr harg
      _ = Real.exp (Real.log (n ^ (-2 : ℝ))) := by
        rw [Real.log_rpow (by linarith)]
      _ = n ^ (-2 : ℝ) := Real.exp_log (Real.rpow_pos_of_pos (by linarith) _)
      _ = 1 / n ^ 2 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
          Real.rpow_natCast, one_div]
  calc μ.real {ω | (1 + p) / 2 * (Fintype.card ι : ℝ) < ∑ i : ι, (X i ω : ℝ)}
    _ ≤ μ.real {ω | (1 - p) / 2 * (Fintype.card ι : ℝ) ≤ ∑ i : ι, Z i ω} :=
      measureReal_mono hsub
    _ ≤ Real.exp (-((1 - p) / 2 * (Fintype.card ι : ℝ)) ^ 2 /
        (2 * ∑ _i ∈ (Finset.univ : Finset ι), ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0))) := hhoeff
    _ = Real.exp (-(1 - p) ^ 2 / 2 * (Fintype.card ι : ℝ)) := by rw [hc_sum, hexp_eq]
    _ ≤ 1 / n ^ 2 := hexp_le

/-- Elementary lower bound `1 / 2 < Real.log 2`. -/
theorem one_half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  rw [Real.log_inv] at h
  linarith

/-- For `n ≥ 2` and `p ∈ (0, 1)`, the big-level threshold `4 / (1 - p)^2 * log n` strictly
exceeds `2`. -/
theorem bigThreshold_gt_two {n : ℝ} (hn : 2 ≤ n) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    2 < 4 / (1 - p) ^ 2 * Real.log n := by
  have h1p : (1 - p) ^ 2 < 1 := by nlinarith
  have h1p_pos : 0 < (1 - p) ^ 2 := sq_pos_of_pos (by linarith)
  have hlog : 1 / 2 < Real.log n :=
    lt_of_lt_of_le one_half_lt_log_two (Real.log_le_log (by norm_num) hn)
  have hdiv : 4 < 4 / (1 - p) ^ 2 := by
    rw [lt_div_iff₀ h1p_pos]
    linarith
  nlinarith

/-- Deterministic geometric bound on big levels: if `skipLayerSize h (ℓ + 1)` shrinks by at least
`(1 + p) / 2` on every big level `ℓ < ⌊log_{2/(1+p)} |S|⌋₊`, then every big level lies in
`Finset.range ⌊log_{2/(1+p)} |S|⌋₊` and
`bigLevelNodes h p ≤ 4 / (3 - 2 * p - p^2) * |S|^2`. -/
theorem bigLevelNodes_le_of_step_decay {S : Type*} [Fintype S] [Nonempty S] (h : S → ℕ)
    (hn : 2 ≤ Fintype.card S) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hstep : ∀ ℓ < ⌊Real.logb (2 / (1 + p)) (Fintype.card S)⌋₊,
      4 / (1 - p) ^ 2 * Real.log (Fintype.card S) ≤ (skipLayerSize h ℓ : ℝ) →
        (skipLayerSize h (ℓ + 1) : ℝ) ≤ (1 + p) / 2 * (skipLayerSize h ℓ : ℝ)) :
    (bigLevelNodes h p : ℝ) ≤ 4 / (3 - 2 * p - p ^ 2) * (Fintype.card S : ℝ) ^ 2 := by
  classical
  let B : ℝ := 4 / (1 - p) ^ 2 * Real.log (Fintype.card S)
  let N₁ : ℕ := ⌊Real.logb (2 / (1 + p)) (Fintype.card S)⌋₊
  let L_big : Finset ℕ := (Finset.range (skipTopLevel h + 1)).filter
    fun ℓ ↦ B ≤ (skipLayerSize h ℓ : ℝ)
  have hnR : (2 : ℝ) ≤ (Fintype.card S : ℝ) := Nat.cast_le.mpr hn
  have hB2 : 2 < B := bigThreshold_gt_two hnR hp₀ hp₁
  have hr_pos : 0 < (1 + p) / 2 := by linarith
  have hbase_gt1 : 1 < 2 / (1 + p) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hdecay : ∀ ℓ ≤ N₁, B ≤ (skipLayerSize h ℓ : ℝ) →
      (skipLayerSize h ℓ : ℝ) ≤ ((1 + p) / 2) ^ ℓ * (Fintype.card S : ℝ) := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro _ _
      simp [skipLayerSize_zero]
    | succ ℓ ih =>
      intro hℓN hbig_succ
      have hbig_ℓ : B ≤ (skipLayerSize h ℓ : ℝ) :=
        hbig_succ.trans (Nat.cast_le.mpr (skipLayerSize_antitone h (Nat.le_succ ℓ)))
      have ih' := ih (Nat.le_of_succ_le hℓN) hbig_ℓ
      have hs := hstep ℓ (Nat.lt_of_succ_le hℓN) hbig_ℓ
      calc (skipLayerSize h (ℓ + 1) : ℝ)
        _ ≤ (1 + p) / 2 * (skipLayerSize h ℓ : ℝ) := hs
        _ ≤ (1 + p) / 2 * (((1 + p) / 2) ^ ℓ * (Fintype.card S : ℝ)) :=
          mul_le_mul_of_nonneg_left ih' hr_pos.le
        _ = ((1 + p) / 2) ^ (ℓ + 1) * (Fintype.card S : ℝ) := by ring
  have hN₁_not_big : ¬ (B ≤ (skipLayerSize h N₁ : ℝ)) := by
    intro hN₁_big
    have hd := hdecay N₁ le_rfl hN₁_big
    have hlogb_lt : Real.logb (2 / (1 + p)) (Fintype.card S) < (N₁ : ℝ) + 1 :=
      Nat.lt_floor_add_one (Real.logb (2 / (1 + p)) (Fintype.card S))
    have hpow : (Fintype.card S : ℝ) < (2 / (1 + p)) ^ ((N₁ : ℝ) + 1) := by
      calc (Fintype.card S : ℝ)
        _ = (2 / (1 + p)) ^ Real.logb (2 / (1 + p)) (Fintype.card S) :=
          (Real.rpow_logb (by positivity) hbase_gt1.ne' (by linarith)).symm
        _ < (2 / (1 + p)) ^ ((N₁ : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt hbase_gt1 hlogb_lt
    have hpow_eq : (2 / (1 + p)) ^ ((N₁ : ℝ) + 1) =
        ((2 : ℝ) ^ N₁ / (1 + p) ^ N₁) * (2 / (1 + p)) := by
      rw [Real.rpow_add (by positivity), Real.rpow_natCast, Real.rpow_one, div_pow]
    rw [hpow_eq] at hpow
    have hmul : ((1 + p) / 2) ^ N₁ * (Fintype.card S : ℝ) < 2 / (1 + p) := by
      have hpos_pow : 0 < (2 : ℝ) ^ N₁ := pow_pos (by norm_num) N₁
      have hpos_1p : 0 < (1 + p) ^ N₁ := pow_pos (by linarith) N₁
      rw [div_pow]
      calc (1 + p) ^ N₁ / 2 ^ N₁ * (Fintype.card S : ℝ)
        _ < (1 + p) ^ N₁ / 2 ^ N₁ * (((2 : ℝ) ^ N₁ / (1 + p) ^ N₁) * (2 / (1 + p))) := by
          gcongr
        _ = 2 / (1 + p) := by field_simp
    have hbase_lt2 : 2 / (1 + p) < 2 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    linarith
  have hsub_range : L_big ⊆ Finset.range N₁ := by
    intro ℓ hℓ
    simp only [L_big, Finset.mem_filter] at hℓ
    rw [Finset.mem_range]
    by_contra hge
    push Not at hge
    exact hN₁_not_big (hℓ.2.trans (Nat.cast_le.mpr (skipLayerSize_antitone h hge)))
  rw [bigLevelNodes_def, Nat.cast_sum]
  simp_rw [Nat.cast_pow]
  have hsum_le : ∑ ℓ ∈ L_big, ((skipLayerSize h ℓ : ℝ) ^ 2) ≤
      ∑ ℓ ∈ Finset.range N₁, (((1 + p) / 2) ^ 2) ^ ℓ * (Fintype.card S : ℝ) ^ 2 := by
    calc ∑ ℓ ∈ L_big, ((skipLayerSize h ℓ : ℝ) ^ 2)
      _ ≤ ∑ ℓ ∈ L_big, (((1 + p) / 2) ^ ℓ * (Fintype.card S : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        have hℓ_mem := Finset.mem_filter.mp hℓ
        have hd := hdecay ℓ (Nat.le_of_lt (Finset.mem_range.mp (hsub_range hℓ))) hℓ_mem.2
        exact pow_le_pow_left₀ (Nat.cast_nonneg (skipLayerSize h ℓ)) hd 2
      _ ≤ ∑ ℓ ∈ Finset.range N₁, (((1 + p) / 2) ^ ℓ * (Fintype.card S : ℝ)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ ↦ sq_nonneg _
      _ = ∑ ℓ ∈ Finset.range N₁, (((1 + p) / 2) ^ 2) ^ ℓ * (Fintype.card S : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [mul_pow, ← pow_mul, mul_comm ℓ 2, pow_mul]
  have hgeom : ∑ ℓ ∈ Finset.range N₁, (((1 + p) / 2) ^ 2) ^ ℓ ≤
      (1 - ((1 + p) / 2) ^ 2)⁻¹ :=
    sum_le_hasSum (Finset.range N₁) (fun _ _ ↦ by positivity)
      (hasSum_geometric_of_lt_one (sq_nonneg _) (by nlinarith))
  have hdenom_pos : 0 < 3 - 2 * p - p ^ 2 := by nlinarith
  have h_inv_eq : (1 - ((1 + p) / 2) ^ 2)⁻¹ = 4 / (3 - 2 * p - p ^ 2) := by
    field_simp
    ring
  calc ∑ ℓ ∈ L_big, ((skipLayerSize h ℓ : ℝ) ^ 2)
    _ ≤ ∑ ℓ ∈ Finset.range N₁, (((1 + p) / 2) ^ 2) ^ ℓ * (Fintype.card S : ℝ) ^ 2 := hsum_le
    _ = (∑ ℓ ∈ Finset.range N₁, (((1 + p) / 2) ^ 2) ^ ℓ) * (Fintype.card S : ℝ) ^ 2 := by
      rw [← Finset.sum_mul]
    _ ≤ (1 - ((1 + p) / 2) ^ 2)⁻¹ * (Fintype.card S : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hgeom (sq_nonneg _)
    _ = 4 / (3 - 2 * p - p ^ 2) * (Fintype.card S : ℝ) ^ 2 := by rw [h_inv_eq]

private lemma single_level_big_step_prob {S : Type*} [Fintype S] (hn : 2 ≤ Fintype.card S)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (ℓ : ℕ) :
    (canonicalSkipMeasure S p).real
      {ω : S → ℕ | 4 / (1 - p) ^ 2 * Real.log (Fintype.card S) ≤ (skipLayerSize ω ℓ : ℝ) ∧
        (1 + p) / 2 * (skipLayerSize ω ℓ : ℝ) < (skipLayerSize ω (ℓ + 1) : ℝ)} ≤
      1 / (Fintype.card S : ℝ) ^ 2 := by
  classical
  let B : ℝ := 4 / (1 - p) ^ 2 * Real.log (Fintype.card S)
  let E : Set (S → ℕ) :=
    {ω | B ≤ (skipLayerSize ω ℓ : ℝ) ∧
      (1 + p) / 2 * (skipLayerSize ω ℓ : ℝ) < (skipLayerSize ω (ℓ + 1) : ℝ)}
  let F_big : Finset (Finset S) := Finset.univ.filter fun A : Finset S ↦ B ≤ (#A : ℝ)
  let slice : Finset S → Set (S → ℕ) :=
    fun A ↦ {ω | (Finset.univ.filter fun s : S ↦ ℓ ≤ ω s) = A}
  have hE_eq : E = ⋃ A ∈ F_big, (slice A ∩ E) := by
    ext ω
    simp only [E, F_big, slice, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, skipLayerSize_def]
    constructor
    · rintro ⟨hB, hgt⟩
      exact ⟨Finset.univ.filter fun s : S ↦ ℓ ≤ ω s, hB, rfl, hB, hgt⟩
    · rintro ⟨A, _, rfl, hB, hgt⟩
      exact ⟨hB, hgt⟩
  have hslice_disj : (F_big : Set (Finset S)).PairwiseDisjoint fun A ↦ slice A ∩ E := by
    intro A₁ _ A₂ _ hne
    change Disjoint (slice A₁ ∩ E) (slice A₂ ∩ E)
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (h₁.1.symm.trans h₂.1)
  have hslice_bound : ∀ A ∈ F_big,
      (canonicalSkipMeasure S p).real (slice A ∩ E) ≤
        (canonicalSkipMeasure S p).real (slice A) * (1 / (Fintype.card S : ℝ) ^ 2) := by
    intro A hA
    have hAB : B ≤ (#A : ℝ) := (Finset.mem_filter.mp hA).2
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S ↦ ℕ) (fun s ↦ s ∈ A)
    let U_full : Set ({s : S // s ∈ A} → ℕ) := {y | ∀ a, ℓ ≤ y a}
    let V : Set ({s : S // s ∉ A} → ℕ) := {z | ∀ b, z b < ℓ}
    let U : Set ({s : S // s ∈ A} → ℕ) :=
      {y | (∀ a, ℓ ≤ y a) ∧ (1 + p) / 2 * (#A : ℝ) <
        ∑ a : {s : S // s ∈ A}, ((if ℓ + 1 ≤ y a then 1 else 0 : ℕ) : ℝ)}
    have hpre_full : slice A = e ⁻¹' (U_full ×ˢ V) := by
      ext ω
      simp only [slice, U_full, V, e, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq,
        MeasurableEquiv.piEquivPiSubtypeProd_apply, Finset.ext_iff, Finset.mem_filter,
        Finset.mem_univ, true_and, Subtype.forall]
      exact ⟨fun h ↦ ⟨fun s hs ↦ (h s).mpr hs, fun s hs ↦ not_le.mp (mt (h s).mp hs)⟩,
        fun ⟨h1, h2⟩ s ↦ ⟨fun hs ↦ by by_contra hns; exact not_lt.mpr hs (h2 s hns), h1 s⟩⟩
    have hcard_succ_of : ∀ ω : S → ℕ, (∀ b : {s : S // s ∉ A}, ω b.1 < ℓ) →
        (skipLayerSize ω (ℓ + 1) : ℝ) =
          ∑ a : {s : S // s ∈ A}, ((if ℓ + 1 ≤ ω a.1 then 1 else 0 : ℕ) : ℝ) := by
      intro ω hz
      rw [skipLayerSize_def, Finset.card_filter, Nat.cast_sum]
      let g : S → ℝ := fun s ↦ ((if ℓ + 1 ≤ ω s then 1 else 0 : ℕ) : ℝ)
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : S ↦ s ∈ A) g
      have hout : ∑ x ∈ Finset.univ.filter (fun s : S ↦ s ∉ A), g x = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hns : s ∉ A := (Finset.mem_filter.mp hs).2
        have hlt : ω s < ℓ := hz ⟨s, hns⟩
        simp only [g, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_eq_right_iff]
        omega
      have hin : ∑ x ∈ Finset.univ.filter (fun s : S ↦ s ∈ A), g x =
          ∑ a : {s : S // s ∈ A}, g a.1 := by
        have hfilt : Finset.univ.filter (fun s : S ↦ s ∈ A) = A := by ext s; simp
        rw [hfilt]
        exact Finset.sum_subtype A (fun _ ↦ Iff.rfl) g
      rw [hin, hout, add_zero] at hsplit
      exact hsplit.symm
    have hpre_inter : slice A ∩ E = e ⁻¹' (U ×ˢ V) := by
      ext ω
      rw [Set.mem_inter_iff, hpre_full]
      simp only [E, U, U_full, V, e, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq,
        MeasurableEquiv.piEquivPiSubtypeProd_apply]
      constructor
      · rintro ⟨⟨hy, hz⟩, ⟨_, hgt⟩⟩
        have hcard_eq : skipLayerSize ω ℓ = #A := by
          rw [skipLayerSize_def]
          congr 1
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hs ↦ by by_contra hns; exact not_lt.mpr hs (hz ⟨s, hns⟩), fun hs ↦ hy ⟨s, hs⟩⟩
        refine ⟨⟨hy, ?_⟩, hz⟩
        rw [hcard_eq, hcard_succ_of ω hz] at hgt
        exact hgt
      · rintro ⟨⟨hy, hgt⟩, hz⟩
        have hcard_eq : skipLayerSize ω ℓ = #A := by
          rw [skipLayerSize_def]
          congr 1
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hs ↦ by by_contra hns; exact not_lt.mpr hs (hz ⟨s, hns⟩), fun hs ↦ hy ⟨s, hs⟩⟩
        refine ⟨⟨hy, hz⟩, ?_, ?_⟩
        · rw [hcard_eq]; exact hAB
        · rw [hcard_eq, hcard_succ_of ω hz]; exact hgt
    let ν := Measure.pi fun _ : {s : S // s ∈ A} ↦ condGeomMeasure p ℓ
    have hprob : IsProbabilityMeasure (condGeomMeasure p ℓ) :=
      isProbabilityMeasure_condGeom hp₀ hp₁ ℓ
    let X_ind : {s : S // s ∈ A} → ({s : S // s ∈ A} → ℕ) → ℕ :=
      fun a y ↦ if ℓ + 1 ≤ y a then 1 else 0
    have hindep_X : iIndepFun X_ind ν := by
      have hpi : iIndepFun (fun (a : {s : S // s ∈ A}) (y : {s : S // s ∈ A} → ℕ) ↦ y a) ν :=
        iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
      exact hpi.comp (fun _ (k : ℕ) ↦ if ℓ + 1 ≤ k then 1 else 0) (fun _ ↦ Measurable.of_discrete)
    have hbern_X : ∀ a : {s : S // s ∈ A},
        ν.real {y | X_ind a y = 1} = p ∧ ∀ᵐ y ∂ν, X_ind a y = 0 ∨ X_ind a y = 1 := by
      intro a
      refine ⟨?_, ae_of_all _ fun y ↦ by simp only [X_ind]; split_ifs <;> simp⟩
      have hset : {y : {s : S // s ∈ A} → ℕ | X_ind a y = 1} =
          (fun y : {s : S // s ∈ A} → ℕ ↦ y a) ⁻¹' Set.Ici (ℓ + 1) := by
        ext y
        simp only [X_ind, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici]
        split_ifs with h <;> simp [h]
      have hmp_a := measurePreserving_eval (fun _ : {s : S // s ∈ A} ↦ condGeomMeasure p ℓ) a
      rw [hset, Measure.real, hmp_a.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
      have hr := condGeomMeasure_real_Ici_add hp₀ hp₁ ℓ 1
      simpa [Measure.real] using hr
    have hhoeff := bernoulli_sum_hoeffding_tail hindep_X
      (fun _ ↦ Measurable.of_discrete) hp₀ hp₁ hbern_X
      (show (1 : ℝ) ≤ (Fintype.card S : ℝ) by exact_mod_cast le_trans (by decide : 1 ≤ 2) hn)
      (by simpa [Fintype.card_coe] using hAB)
    have hU_sub : U ⊆ {y | (1 + p) / 2 * (Fintype.card {s : S // s ∈ A} : ℝ) <
        ∑ a : {s : S // s ∈ A}, (X_ind a y : ℝ)} := by
      intro y hy
      dsimp only [U] at hy
      simpa [X_ind, Fintype.card_coe] using hy.2
    have hνU : ν.real U ≤ 1 / (Fintype.card S : ℝ) ^ 2 :=
      (measureReal_mono hU_sub).trans hhoeff
    have hfac := canonicalSkipMeasure_subset_cond_factor (U := U) hp₀ hp₁ A ℓ
      (fun y hy ↦ by
        simp only [U, Set.mem_ofPred_eq] at hy
        exact hy.1) V
    rw [hpre_inter, hpre_full]
    calc (canonicalSkipMeasure S p).real (e ⁻¹' (U ×ˢ V))
      _ = (canonicalSkipMeasure S p).real (e ⁻¹' (U_full ×ˢ V)) * ν.real U := hfac
      _ ≤ (canonicalSkipMeasure S p).real (e ⁻¹' (U_full ×ˢ V)) *
          (1 / (Fintype.card S : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hνU measureReal_nonneg
  have hsum_slices : ∑ A ∈ F_big, (canonicalSkipMeasure S p).real (slice A) ≤ 1 := by
    have hdisj_s : (F_big : Set (Finset S)).PairwiseDisjoint slice := by
      intro A₁ _ A₂ _ hne
      change Disjoint (slice A₁) (slice A₂)
      rw [Set.disjoint_left]
      intro ω h₁ h₂
      exact hne (h₁.symm.trans h₂)
    rw [← measureReal_biUnion_finset hdisj_s (fun _ _ ↦ MeasurableSet.of_discrete)]
    exact measureReal_le_one
  change (canonicalSkipMeasure S p).real E ≤ _
  rw [hE_eq, measureReal_biUnion_finset hslice_disj (fun _ _ ↦ MeasurableSet.of_discrete)]
  calc ∑ A ∈ F_big, (canonicalSkipMeasure S p).real (slice A ∩ E)
    _ ≤ ∑ A ∈ F_big, (canonicalSkipMeasure S p).real (slice A) *
        (1 / (Fintype.card S : ℝ) ^ 2) := Finset.sum_le_sum hslice_bound
    _ = (∑ A ∈ F_big, (canonicalSkipMeasure S p).real (slice A)) *
        (1 / (Fintype.card S : ℝ) ^ 2) := by rw [← Finset.sum_mul]
    _ ≤ 1 * (1 / (Fintype.card S : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hsum_slices (by positivity)
    _ = 1 / (Fintype.card S : ℝ) ^ 2 := one_mul _

/-- **Big-Level Tail Bound** (Lemma 1, Appendix A): for `n = |S| ≥ 2` and `0 < p < 1`,
`Pr[N_b > 4 / (3 - 2 * p - p^2) * n^2] ≤ log_{2/(1+p)} n / n^2`. -/
theorem bigLevelNodes_tail_bound (S : Type*) [Fintype S] [Nonempty S] (hn : 2 ≤ Fintype.card S)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    (canonicalSkipMeasure S p).real
      {ω : S → ℕ | 4 / (3 - 2 * p - p ^ 2) * (Fintype.card S : ℝ) ^ 2 <
        (bigLevelNodes ω p : ℝ)} ≤
      Real.logb (2 / (1 + p)) (Fintype.card S) / (Fintype.card S : ℝ) ^ 2 := by
  let N₁ : ℕ := ⌊Real.logb (2 / (1 + p)) (Fintype.card S)⌋₊
  let bad : ℕ → Set (S → ℕ) := fun ℓ ↦
    {ω : S → ℕ | 4 / (1 - p) ^ 2 * Real.log (Fintype.card S) ≤ (skipLayerSize ω ℓ : ℝ) ∧
      (1 + p) / 2 * (skipLayerSize ω ℓ : ℝ) < (skipLayerSize ω (ℓ + 1) : ℝ)}
  have hsub : {ω : S → ℕ | 4 / (3 - 2 * p - p ^ 2) * (Fintype.card S : ℝ) ^ 2 <
      (bigLevelNodes ω p : ℝ)} ⊆ ⋃ ℓ ∈ Finset.range N₁, bad ℓ := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, not_exists, not_and] at hnot
    have hstep : ∀ ℓ < N₁,
        4 / (1 - p) ^ 2 * Real.log (Fintype.card S) ≤ (skipLayerSize ω ℓ : ℝ) →
          (skipLayerSize ω (ℓ + 1) : ℝ) ≤ (1 + p) / 2 * (skipLayerSize ω ℓ : ℝ) := by
      intro ℓ hℓ hbig
      by_contra hgt
      push Not at hgt
      exact hnot ℓ hℓ ⟨hbig, hgt⟩
    exact not_lt.mpr (bigLevelNodes_le_of_step_decay ω hn hp₀ hp₁ hstep) hω
  have hbase_gt1 : 1 < 2 / (1 + p) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hnR : (2 : ℝ) ≤ (Fintype.card S : ℝ) := Nat.cast_le.mpr hn
  have hlogb_nonneg : 0 ≤ Real.logb (2 / (1 + p)) (Fintype.card S) :=
    Real.logb_nonneg hbase_gt1 (by linarith)
  have hN₁_le : (N₁ : ℝ) ≤ Real.logb (2 / (1 + p)) (Fintype.card S) :=
    Nat.floor_le hlogb_nonneg
  calc (canonicalSkipMeasure S p).real
        {ω : S → ℕ | 4 / (3 - 2 * p - p ^ 2) * (Fintype.card S : ℝ) ^ 2 <
          (bigLevelNodes ω p : ℝ)} ≤
      (canonicalSkipMeasure S p).real (⋃ ℓ ∈ Finset.range N₁, bad ℓ) :=
    measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ ℓ ∈ Finset.range N₁, (canonicalSkipMeasure S p).real (bad ℓ) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ℓ ∈ Finset.range N₁, (1 / (Fintype.card S : ℝ) ^ 2) :=
      Finset.sum_le_sum fun ℓ _ ↦ single_level_big_step_prob hn hp₀ hp₁ ℓ
    _ = (N₁ : ℝ) * (1 / (Fintype.card S : ℝ) ^ 2) := by simp
    _ ≤ Real.logb (2 / (1 + p)) (Fintype.card S) * (1 / (Fintype.card S : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hN₁_le (by positivity)
    _ = Real.logb (2 / (1 + p)) (Fintype.card S) / (Fintype.card S : ℝ) ^ 2 := by ring

end BigLevelBound

end Papers.arxiv_2310_18446
