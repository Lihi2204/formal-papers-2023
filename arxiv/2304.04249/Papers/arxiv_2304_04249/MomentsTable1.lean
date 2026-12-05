module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin K Seshadri, "Convergent estimators
   of variance of a spatial mean in the presence of missing observations", arXiv:2304.04249 (v1),
   https://arxiv.org/abs/2304.04249v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04249.Moments

import Mathlib.Probability.Independence.Integration

/-!
# Table 1 Low-Order Moments and Eq. (p16)

This module proves all nine closed-form low-order moment expansions in Table 1 and Eq. (p16)
of Ashwin K Seshadri, *"Convergent estimators of variance of a spatial mean in the presence of
missing observations"* (`arXiv:2304.04249v1`), and defines the literal Table 1 expression
`paperTable1ERS2Formula` for $\mathbf{E}[R S^2]$. Explicit counterexamples to the manuscript
discrepancies in Sections 2.2 and 2.3 live in `Papers.arxiv_2304_04249.MomentsErrata`.

## Main declarations

- **Table 1 low-order moments and Eq. (p16)**:
  `integral_weightedDenominator_pow_one`, `integral_weightedDenominator_sq`,
  `integral_weightedDenominator_cube`, `integral_weightedDenominator_pow_four`,
  `integral_weightedNumerator`, `integral_weightedNumerator_mul_weightedDenominator`,
  `paperTable1ERS2Formula`, `paperTable1ERS2Formula_def`,
  `integral_weightedNumerator_mul_weightedDenominator_sq`,
  `integral_weightedNumerator_sq`, `integral_weightedNumerator_sq_mul_weightedDenominator`, and
  `integral_weightedNumerator_sq_mul_weightedDenominator_sq`.

## Source correspondence

- `manuscript_arXiv.tex` (`arXiv:2304.04249v1`):
  - Section 2.3,  (lines 366–368) and Table 1 (lines 370–396):
    all nine Table 1 rows, `paperTable1ERS2Formula`, and Eq. (p16).

## Formalization Notes

- Section 2.3, Table 1, row for $\mathbf{E}[R S^2]$ (line 390): states a coefficient of $2$
  in the ordered triple sum (`paperTable1ERS2Formula`), whereas the exact expansion
  (`integral_weightedNumerator_mul_weightedDenominator_sq`) has coefficient $1$.
-/

@[expose] public section

namespace Papers.arxiv_2304_04249

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset unitInterval

/-! ### Helper lemmas for Table 1 and Eq. (p16) -/

section Table1AndEq16

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma memLp_prod_indicator_two [IsFiniteMeasure μ] {α : ℝ} {s : ι → Ω → ℝ}
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (i j : ι) :
    MemLp (fun ω ↦ s i ω * s j ω) ∞ μ :=
  ((hs i).memLp ∞).fun_mul ((hs j).memLp ∞) (hpqr := ⟨by simp⟩)

private lemma memLp_prod_indicator_three [IsFiniteMeasure μ] {α : ℝ} {s : ι → Ω → ℝ}
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (i j k : ι) :
    MemLp (fun ω ↦ s i ω * s j ω * s k ω) ∞ μ :=
  (memLp_prod_indicator_two hs i j).fun_mul ((hs k).memLp ∞) (hpqr := ⟨by simp⟩)

private lemma memLp_prod_indicator_four [IsFiniteMeasure μ] {α : ℝ} {s : ι → Ω → ℝ}
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (i j k m : ι) :
    MemLp (fun ω ↦ s i ω * s j ω * s k ω * s m ω) ∞ μ :=
  (memLp_prod_indicator_three hs i j k).fun_mul ((hs m).memLp ∞) (hpqr := ⟨by simp⟩)

private lemma integral_prod_two_indicators [Finite ι] [DecidableEq ι] [IsProbabilityMeasure μ]
    {α : ℝ} {s : ι → Ω → ℝ} (h_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (i j : ι) :
    ∫ ω, s i ω * s j ω ∂μ = α ^ ({i, j} : Finset ι).card := by
  let _ := Fintype.ofFinite ι
  have hprod : (fun ω ↦ s i ω * s j ω) =
      fun ω ↦ ∏ q, s q ω ^ ((if q = i then 1 else 0) + if q = j then 1 else 0) := by
    ext ω
    have h1 : (∏ q, s q ω ^ (if q = i then 1 else 0)) *
        (∏ q, s q ω ^ (if q = j then 1 else 0)) = s i ω * s j ω := by
      simp
    rw [← h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [← pow_add]
  rw [hprod, integral_prod_indicator_pow h_indep hs]
  have hterm : ∀ q : ι, ∫ ω, s q ω ^ ((if q = i then 1 else 0) + if q = j then 1 else 0) ∂μ =
      if q ∈ ({i, j} : Finset ι) then α else 1 := by
    intro q
    rw [(hs q).integral_pow _]
    by_cases hqi : q = i <;> by_cases hqj : q = j <;> simp [hqi, hqj]
  simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  congr 1
  ext x
  simp

private lemma integral_prod_three_indicators [Finite ι] [DecidableEq ι] [IsProbabilityMeasure μ]
    {α : ℝ} {s : ι → Ω → ℝ} (h_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (i j k : ι) :
    ∫ ω, s i ω * s j ω * s k ω ∂μ = α ^ ({i, j, k} : Finset ι).card := by
  let _ := Fintype.ofFinite ι
  have hprod : (fun ω ↦ s i ω * s j ω * s k ω) =
      fun ω ↦ ∏ q, s q ω ^
        ((if q = i then 1 else 0) + (if q = j then 1 else 0) + if q = k then 1 else 0) := by
    ext ω
    have h1 : (∏ q, s q ω ^ (if q = i then 1 else 0)) *
        (∏ q, s q ω ^ (if q = j then 1 else 0)) *
        (∏ q, s q ω ^ (if q = k then 1 else 0)) = s i ω * s j ω * s k ω := by
      simp
    rw [← h1, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [← pow_add, ← pow_add]
  rw [hprod, integral_prod_indicator_pow h_indep hs]
  have hterm : ∀ q : ι, ∫ ω, s q ω ^
        ((if q = i then 1 else 0) + (if q = j then 1 else 0) + if q = k then 1 else 0) ∂μ =
      if q ∈ ({i, j, k} : Finset ι) then α else 1 := by
    intro q
    rw [(hs q).integral_pow _]
    by_cases hqi : q = i <;> by_cases hqj : q = j <;> by_cases hqk : q = k <;>
      simp [hqi, hqj, hqk]
  simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  congr 1
  ext x
  simp

private lemma integral_prod_four_indicators [Finite ι] [DecidableEq ι] [IsProbabilityMeasure μ]
    {α : ℝ} {s : ι → Ω → ℝ} (h_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (i j k m : ι) :
    ∫ ω, s i ω * s j ω * s k ω * s m ω ∂μ = α ^ ({i, j, k, m} : Finset ι).card := by
  let _ := Fintype.ofFinite ι
  have hprod : (fun ω ↦ s i ω * s j ω * s k ω * s m ω) =
      fun ω ↦ ∏ q, s q ω ^
        (((if q = i then 1 else 0) + (if q = j then 1 else 0)) +
          ((if q = k then 1 else 0) + if q = m then 1 else 0)) := by
    ext ω
    have h1 : ((∏ q, s q ω ^ (if q = i then 1 else 0)) *
          (∏ q, s q ω ^ (if q = j then 1 else 0))) *
        ((∏ q, s q ω ^ (if q = k then 1 else 0)) *
          (∏ q, s q ω ^ (if q = m then 1 else 0))) = s i ω * s j ω * s k ω * s m ω := by
      simp [mul_assoc]
    rw [← h1, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [← pow_add, ← pow_add, ← pow_add]
  rw [hprod, integral_prod_indicator_pow h_indep hs]
  have hterm : ∀ q : ι, ∫ ω, s q ω ^
        (((if q = i then 1 else 0) + (if q = j then 1 else 0)) +
          ((if q = k then 1 else 0) + if q = m then 1 else 0)) ∂μ =
      if q ∈ ({i, j, k, m} : Finset ι) then α else 1 := by
    intro q
    rw [(hs q).integral_pow _]
    by_cases hqi : q = i <;> by_cases hqj : q = j <;>
      by_cases hqk : q = k <;> by_cases hqm : q = m <;>
      simp [hqi, hqj, hqk, hqm]
  simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  congr 1
  ext x
  simp

private lemma integral_r_coord_mul_three_indicators [Finite ι] [DecidableEq ι]
    [IsProbabilityMeasure μ] {α : ℝ} {s r : ι → Ω → ℝ} (h_indep : iIndepFun s μ)
    (h_indep_rs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, Integrable (r i) μ)
    (i j k : ι) :
    ∫ ω, r i ω * (s i ω * s j ω * s k ω) ∂μ =
      (∫ ω, r i ω ∂μ) * α ^ ({i, j, k} : Finset ι).card := by
  have hmeas_s : Measurable (fun f : ι → ℝ ↦ f i * f j * f k) := by fun_prop
  have hind : IndepFun (r i) (fun ω ↦ s i ω * s j ω * s k ω) μ :=
    h_indep_rs.comp (measurable_pi_apply i) hmeas_s
  rw [hind.integral_fun_mul_eq_mul_integral (hr i).aestronglyMeasurable
      (memLp_prod_indicator_three hs i j k).aestronglyMeasurable,
    integral_prod_three_indicators h_indep hs i j k]

private lemma integral_rr_mul_three_indicators [Finite ι] [DecidableEq ι]
    [IsProbabilityMeasure μ] {α : ℝ} {s r : ι → Ω → ℝ} (h_indep : iIndepFun s μ)
    (h_indep_rs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, MemLp (r i) 2 μ)
    (i j k : ι) :
    ∫ ω, (r i ω * r j ω) * (s i ω * s j ω * s k ω) ∂μ =
      (∫ ω, r i ω * r j ω ∂μ) * α ^ ({i, j, k} : Finset ι).card := by
  have hmeas_r : Measurable (fun f : ι → ℝ ↦ f i * f j) := by fun_prop
  have hmeas_s : Measurable (fun f : ι → ℝ ↦ f i * f j * f k) := by fun_prop
  have hind : IndepFun (fun ω ↦ r i ω * r j ω) (fun ω ↦ s i ω * s j ω * s k ω) μ :=
    h_indep_rs.comp hmeas_r hmeas_s
  have hrm : AEStronglyMeasurable (fun ω ↦ r i ω * r j ω) μ :=
    (hr i).aestronglyMeasurable.mul (hr j).aestronglyMeasurable
  rw [hind.integral_fun_mul_eq_mul_integral hrm
      (memLp_prod_indicator_three hs i j k).aestronglyMeasurable,
    integral_prod_three_indicators h_indep hs i j k]

private lemma integral_rr_mul_four_indicators [Finite ι] [DecidableEq ι]
    [IsProbabilityMeasure μ] {α : ℝ} {s r : ι → Ω → ℝ} (h_indep : iIndepFun s μ)
    (h_indep_rs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, MemLp (r i) 2 μ)
    (i j k m : ι) :
    ∫ ω, (r i ω * r j ω) * (s i ω * s j ω * s k ω * s m ω) ∂μ =
      (∫ ω, r i ω * r j ω ∂μ) * α ^ ({i, j, k, m} : Finset ι).card := by
  have hmeas_r : Measurable (fun f : ι → ℝ ↦ f i * f j) := by fun_prop
  have hmeas_s : Measurable (fun f : ι → ℝ ↦ f i * f j * f k * f m) := by fun_prop
  have hind : IndepFun (fun ω ↦ r i ω * r j ω) (fun ω ↦ s i ω * s j ω * s k ω * s m ω) μ :=
    h_indep_rs.comp hmeas_r hmeas_s
  have hrm : AEStronglyMeasurable (fun ω ↦ r i ω * r j ω) μ :=
    (hr i).aestronglyMeasurable.mul (hr j).aestronglyMeasurable
  rw [hind.integral_fun_mul_eq_mul_integral hrm
      (memLp_prod_indicator_four hs i j k m).aestronglyMeasurable,
    integral_prod_four_indicators h_indep hs i j k m]

variable {ι : Type*} [Fintype ι]

private lemma sum_offDiag_swap (f : ι → ι → ℝ) :
    ∑ p ∈ Finset.univ.offDiag, f p.1 p.2 = ∑ p ∈ Finset.univ.offDiag, f p.2 p.1 := by
  refine Finset.sum_equiv (Equiv.prodComm ι ι) (fun p ↦ ?_) (fun _ _ ↦ rfl)
  simp [Finset.mem_offDiag, eq_comm]

private lemma sum_distinctTriples_perm12 [DecidableEq ι] (f : ι → ι → ι → ℝ) :
    ∑ t ∈ distinctTriples ι, f t.1 t.2.1 t.2.2 =
      ∑ t ∈ distinctTriples ι, f t.2.1 t.1 t.2.2 := by
  let e : (ι × ι × ι) ≃ (ι × ι × ι) :=
    { toFun := fun t ↦ (t.2.1, t.1, t.2.2)
      invFun := fun t ↦ (t.2.1, t.1, t.2.2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  refine Finset.sum_equiv e (fun t ↦ ?_) (fun _ _ ↦ rfl)
  simp only [e, Equiv.coe_fn_mk, mem_distinctTriples]
  tauto

private lemma sum_distinctTriples_perm13 [DecidableEq ι] (f : ι → ι → ι → ℝ) :
    ∑ t ∈ distinctTriples ι, f t.1 t.2.1 t.2.2 =
      ∑ t ∈ distinctTriples ι, f t.2.2 t.2.1 t.1 := by
  let e : (ι × ι × ι) ≃ (ι × ι × ι) :=
    { toFun := fun t ↦ (t.2.2, t.2.1, t.1)
      invFun := fun t ↦ (t.2.2, t.2.1, t.1)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  refine Finset.sum_equiv e (fun t ↦ ?_) (fun _ _ ↦ rfl)
  simp only [e, Equiv.coe_fn_mk, mem_distinctTriples]
  tauto

private lemma sum_distinctTriples_perm23 [DecidableEq ι] (f : ι → ι → ι → ℝ) :
    ∑ t ∈ distinctTriples ι, f t.1 t.2.1 t.2.2 =
      ∑ t ∈ distinctTriples ι, f t.1 t.2.2 t.2.1 := by
  let e : (ι × ι × ι) ≃ (ι × ι × ι) :=
    { toFun := fun t ↦ (t.1, t.2.2, t.2.1)
      invFun := fun t ↦ (t.1, t.2.2, t.2.1)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  refine Finset.sum_equiv e (fun t ↦ ?_) (fun _ _ ↦ rfl)
  simp only [e, Equiv.coe_fn_mk, mem_distinctTriples]
  tauto

private lemma sum_univ_two_split (f : ι → ι → ℝ) :
    ∑ i : ι, ∑ j : ι, f i j =
      ∑ i : ι, f i i + ∑ p ∈ Finset.univ.offDiag, f p.1 p.2 := by
  classical
  have hprod : ∑ i : ι, ∑ j : ι, f i j =
      ∑ p ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι), f p.1 p.2 := by
    rw [Finset.sum_product]
  rw [hprod, ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag (s := Finset.univ)),
    Finset.diag, Finset.sum_map]
  rfl

private lemma sum_univ_erase_eq_offDiag [DecidableEq ι] (g : ι → ι → ℝ) :
    (∑ i : ι, ∑ j ∈ Finset.univ.erase i, g i j) = ∑ p ∈ Finset.univ.offDiag, g p.1 p.2 := by
  have hsigma :
      (∑ i : ι, ∑ j ∈ Finset.univ.erase i, g i j) =
        ∑ x ∈ (Finset.univ : Finset ι).sigma (fun i ↦ Finset.univ.erase i), g x.1 x.2 := by
    rw [Finset.sum_sigma']
  rw [hsigma]
  refine Finset.sum_bij (fun x _ ↦ (x.1, x.2)) ?_ ?_ ?_ ?_
  · intro ⟨i, j⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, ne_eq, true_and] at hx
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, Ne.symm hx.1⟩
  · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h
    cases h
    rfl
  · intro ⟨i, j⟩ hp
    have hne : i ≠ j := (Finset.mem_offDiag.mp hp).2.2
    exact ⟨⟨i, j⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩⟩, rfl⟩
  · intro _ _
    rfl

private lemma sum_univ_erase_erase_eq_distinctTriples [DecidableEq ι] (f : ι → ι → ι → ℝ) :
    (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j, f i j k) =
      ∑ t ∈ distinctTriples ι, f t.1 t.2.1 t.2.2 := by
  let S := (Finset.univ : Finset ι).sigma fun i ↦
    (Finset.univ.erase i).sigma fun j ↦ (Finset.univ.erase i).erase j
  have hsigma :
      (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j, f i j k) =
        ∑ x ∈ S, f x.1 x.2.1 x.2.2 := by
    simp only [S, Finset.sum_sigma']
  rw [hsigma]
  refine Finset.sum_bij (fun x _ ↦ (x.1, x.2.1, x.2.2)) ?_ ?_ ?_ ?_
  · intro ⟨i, ⟨j, k⟩⟩ hx
    simp only [S, Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, ne_eq, true_and] at hx
    exact mem_distinctTriples.mpr ⟨Ne.symm hx.1.1, Ne.symm hx.2.2.1, Ne.symm hx.2.1⟩
  · intro ⟨a1, ⟨b1, c1⟩⟩ _ ⟨a2, ⟨b2, c2⟩⟩ _ h
    cases h
    rfl
  · intro ⟨i, j, k⟩ ht
    rcases mem_distinctTriples.mp ht with ⟨hij, hik, hjk⟩
    exact ⟨⟨i, ⟨j, k⟩⟩, by simp [S, Ne.symm hij, Ne.symm hik, Ne.symm hjk], rfl⟩
  · intro _ _
    rfl

private lemma sum_offDiag_erase_eq_distinctTriples [DecidableEq ι] (h : ι → ι → ι → ℝ) :
    (∑ p ∈ Finset.univ.offDiag, ∑ m ∈ (Finset.univ.erase p.1).erase p.2, h p.1 p.2 m) =
      ∑ t ∈ distinctTriples ι, h t.1 t.2.1 t.2.2 := by
  let S := Finset.univ.offDiag.sigma fun p : ι × ι ↦ (Finset.univ.erase p.1).erase p.2
  have hs : (∑ p ∈ Finset.univ.offDiag, ∑ m ∈ (Finset.univ.erase p.1).erase p.2, h p.1 p.2 m) =
      ∑ x ∈ S, h x.1.1 x.1.2 x.2 := by
    simp only [S, Finset.sum_sigma']
  rw [hs]
  refine Finset.sum_bij (fun x _ ↦ (x.1.1, x.1.2, x.2)) ?_ ?_ ?_ ?_
  · intro ⟨⟨a, b⟩, c⟩ hx
    simp only [S, Finset.mem_sigma, Finset.mem_offDiag, Finset.mem_univ, Finset.mem_erase, ne_eq,
      true_and] at hx
    exact mem_distinctTriples.mpr ⟨hx.1, Ne.symm hx.2.2.1, Ne.symm hx.2.1⟩
  · intro ⟨⟨a1, b1⟩, c1⟩ _ ⟨⟨a2, b2⟩, c2⟩ _ h
    cases h
    rfl
  · intro ⟨a, b, c⟩ ht
    rcases mem_distinctTriples.mp ht with ⟨hab, hac, hbc⟩
    exact ⟨⟨(a, b), c⟩, by simp [S, hab, Ne.symm hac, Ne.symm hbc], rfl⟩
  · intro _ _
    rfl

private lemma sum_distinctTriples_erase_eq_distinctQuadruples [DecidableEq ι]
    (f : ι → ι → ι → ι → ℝ) :
    (∑ t ∈ distinctTriples ι,
        ∑ m ∈ ((Finset.univ.erase t.1).erase t.2.1).erase t.2.2, f t.1 t.2.1 t.2.2 m) =
      ∑ q ∈ distinctQuadruples ι, f q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  let S := (distinctTriples ι).sigma fun t : ι × ι × ι ↦
    ((Finset.univ.erase t.1).erase t.2.1).erase t.2.2
  have hs : (∑ t ∈ distinctTriples ι,
      ∑ m ∈ ((Finset.univ.erase t.1).erase t.2.1).erase t.2.2, f t.1 t.2.1 t.2.2 m) =
      ∑ x ∈ S, f x.1.1 x.1.2.1 x.1.2.2 x.2 := by
    simp only [S, Finset.sum_sigma']
  rw [hs]
  refine Finset.sum_bij (fun x _ ↦ (x.1.1, x.1.2.1, x.1.2.2, x.2)) ?_ ?_ ?_ ?_
  · intro ⟨⟨a, b, c⟩, d⟩ hx
    simp only [S, Finset.mem_sigma, mem_distinctTriples, Finset.mem_erase, ne_eq,
      Finset.mem_univ] at hx
    exact mem_distinctQuadruples.mpr
      ⟨hx.1.1, hx.1.2.1, Ne.symm hx.2.2.2.1, hx.1.2.2, Ne.symm hx.2.2.1, Ne.symm hx.2.1⟩
  · intro ⟨⟨a1, b1, c1⟩, d1⟩ _ ⟨⟨a2, b2, c2⟩, d2⟩ _ h
    cases h
    rfl
  · intro ⟨a, b, c, d⟩ hq
    rcases mem_distinctQuadruples.mp hq with ⟨hab, hac, had, hbc, hbd, hcd⟩
    exact ⟨⟨(a, b, c), d⟩,
      by simp [S, hab, hac, hbc, Ne.symm had, Ne.symm hbd, Ne.symm hcd], rfl⟩
  · intro _ _
    rfl

private lemma sum_univ_three_split [DecidableEq ι] (f : ι → ι → ι → ℝ) :
    ∑ i : ι, ∑ j : ι, ∑ k : ι, f i j k =
      ∑ i : ι, f i i i +
        ∑ p ∈ Finset.univ.offDiag, (f p.1 p.1 p.2 + f p.1 p.2 p.1 + f p.2 p.1 p.1) +
        ∑ t ∈ distinctTriples ι, f t.1 t.2.1 t.2.2 := by
  have h1 : ∀ i j : ι, ∑ k : ι, f i j k =
      (if i = j then f i i i + ∑ k ∈ Finset.univ.erase i, f i i k
       else f i j i + f i j j + ∑ k ∈ (Finset.univ.erase i).erase j, f i j k) := by
    intro i j
    split_ifs with hij
    · subst hij
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ f i i k) (Finset.mem_univ i)]
    · have hj_mem : j ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ f i j k) (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ f i j k) hj_mem, add_assoc]
  simp_rw [h1]
  have hsplit_ij : ∀ i : ι, (∑ j : ι, if i = j then f i i i + ∑ k ∈ Finset.univ.erase i, f i i k
      else f i j i + f i j j + ∑ k ∈ (Finset.univ.erase i).erase j, f i j k) =
      (f i i i + ∑ k ∈ Finset.univ.erase i, f i i k) +
        ∑ j ∈ Finset.univ.erase i,
          (f i j i + f i j j + ∑ k ∈ (Finset.univ.erase i).erase j, f i j k) := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Finset.mem_erase.mp hj).1)
  simp_rw [hsplit_ij, Finset.sum_add_distrib]
  rw [sum_univ_erase_eq_offDiag (fun x y ↦ f x x y),
    sum_univ_erase_eq_offDiag (fun x y ↦ f x y x),
    sum_univ_erase_eq_offDiag (fun x y ↦ f x y y),
    sum_univ_erase_erase_eq_distinctTriples,
    sum_offDiag_swap (fun x y ↦ f x y y)]
  ring

private lemma sum_univ_four_split [DecidableEq ι] (f : ι → ι → ι → ι → ℝ) :
    ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ m : ι, f i j k m =
      ∑ i : ι, f i i i i +
        ∑ p ∈ Finset.univ.offDiag,
          (f p.1 p.1 p.1 p.2 + f p.1 p.1 p.2 p.1 + f p.1 p.2 p.1 p.1 + f p.2 p.1 p.1 p.1 +
            f p.1 p.1 p.2 p.2 + f p.1 p.2 p.1 p.2 + f p.1 p.2 p.2 p.1) +
        ∑ t ∈ distinctTriples ι,
          (f t.1 t.1 t.2.1 t.2.2 + f t.1 t.2.1 t.1 t.2.2 + f t.1 t.2.1 t.2.2 t.1 +
            f t.2.1 t.1 t.1 t.2.2 + f t.2.1 t.1 t.2.2 t.1 + f t.2.1 t.2.2 t.1 t.1) +
        ∑ q ∈ distinctQuadruples ι, f q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  let g3 (i j k : ι) : ℝ :=
    if i = j then
      if i = k then f i i i i + ∑ m ∈ Finset.univ.erase i, f i i i m
      else f i i k i + f i i k k + ∑ m ∈ (Finset.univ.erase i).erase k, f i i k m
    else if i = k then
      f i j i i + f i j i j + ∑ m ∈ (Finset.univ.erase i).erase j, f i j i m
    else if j = k then
      f i j j i + f i j j j + ∑ m ∈ (Finset.univ.erase i).erase j, f i j j m
    else
      f i j k i + f i j k j + f i j k k +
        ∑ m ∈ ((Finset.univ.erase i).erase j).erase k, f i j k m
  have hm : ∀ i j k : ι, ∑ m : ι, f i j k m = g3 i j k := by
    intro i j k
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k
      · subst hik
        simp only [g3, ↓reduceIte]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      · simp only [g3, ↓reduceIte, hik]
        have hk : k ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) _ hk, add_assoc]
    · by_cases hik : i = k
      · subst hik
        simp only [g3, hij, ↓reduceIte]
        have hj : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) _ hj, add_assoc]
      · by_cases hjk : j = k
        · subst hjk
          simp only [g3, hij, ↓reduceIte]
          have hj : j ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase (Finset.univ.erase i) _ hj, add_assoc]
        · simp only [g3, hij, hik, hjk, ↓reduceIte]
          have hj : j ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩
          have hk : k ∈ (Finset.univ.erase i).erase j :=
            Finset.mem_erase.mpr
              ⟨Ne.symm hjk, Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ _⟩⟩
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase (Finset.univ.erase i) _ hj,
            ← Finset.add_sum_erase ((Finset.univ.erase i).erase j) _ hk, add_assoc, add_assoc]
  simp_rw [hm]
  rw [sum_univ_three_split g3]
  have hg_diag : ∀ i : ι, g3 i i i = f i i i i + ∑ m ∈ Finset.univ.erase i, f i i i m := by
    intro i; simp [g3]
  have hg_112 : ∀ p : ι × ι, p ∈ Finset.univ.offDiag →
      g3 p.1 p.1 p.2 =
        f p.1 p.1 p.2 p.1 + f p.1 p.1 p.2 p.2 +
          ∑ m ∈ (Finset.univ.erase p.1).erase p.2, f p.1 p.1 p.2 m := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    simp [g3, hne]
  have hg_121 : ∀ p : ι × ι, p ∈ Finset.univ.offDiag →
      g3 p.1 p.2 p.1 =
        f p.1 p.2 p.1 p.1 + f p.1 p.2 p.1 p.2 +
          ∑ m ∈ (Finset.univ.erase p.1).erase p.2, f p.1 p.2 p.1 m := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    simp [g3, hne]
  have hg_211 : ∀ p : ι × ι, p ∈ Finset.univ.offDiag →
      g3 p.2 p.1 p.1 =
        f p.2 p.1 p.1 p.2 + f p.2 p.1 p.1 p.1 +
          ∑ m ∈ (Finset.univ.erase p.2).erase p.1, f p.2 p.1 p.1 m := by
    intro p hp
    have hne : p.2 ≠ p.1 := (Finset.mem_offDiag.mp hp).2.2.symm
    simp [g3, hne]
  have hg_tri : ∀ t : ι × ι × ι, t ∈ distinctTriples ι →
      g3 t.1 t.2.1 t.2.2 =
        f t.1 t.2.1 t.2.2 t.1 + f t.1 t.2.1 t.2.2 t.2.1 + f t.1 t.2.1 t.2.2 t.2.2 +
          ∑ m ∈ ((Finset.univ.erase t.1).erase t.2.1).erase t.2.2, f t.1 t.2.1 t.2.2 m := by
    intro t ht
    rcases mem_distinctTriples.mp ht with ⟨h12, h13, h23⟩
    simp [g3, h12, h13, h23]
  have hdiag_sum :
      ∑ i : ι, g3 i i i = ∑ i : ι, f i i i i + ∑ p ∈ Finset.univ.offDiag, f p.1 p.1 p.1 p.2 := by
    simp_rw [hg_diag, Finset.sum_add_distrib, sum_univ_erase_eq_offDiag]
  have hoff_sum :
      ∑ p ∈ Finset.univ.offDiag, (g3 p.1 p.1 p.2 + g3 p.1 p.2 p.1 + g3 p.2 p.1 p.1) =
        ∑ p ∈ Finset.univ.offDiag,
          (f p.1 p.1 p.2 p.1 + f p.1 p.1 p.2 p.2 + f p.1 p.2 p.1 p.1 + f p.1 p.2 p.1 p.2 +
            f p.2 p.1 p.1 p.2 + f p.2 p.1 p.1 p.1) +
        ∑ t ∈ distinctTriples ι,
          (f t.1 t.1 t.2.1 t.2.2 + f t.1 t.2.1 t.1 t.2.2 + f t.2.1 t.1 t.1 t.2.2) := by
    have hcongr :
        ∑ p ∈ Finset.univ.offDiag, (g3 p.1 p.1 p.2 + g3 p.1 p.2 p.1 + g3 p.2 p.1 p.1) =
          ∑ p ∈ Finset.univ.offDiag,
            ((f p.1 p.1 p.2 p.1 + f p.1 p.1 p.2 p.2 + f p.1 p.2 p.1 p.1 + f p.1 p.2 p.1 p.2 +
              f p.2 p.1 p.1 p.2 + f p.2 p.1 p.1 p.1) +
              (∑ m ∈ (Finset.univ.erase p.1).erase p.2, f p.1 p.1 p.2 m +
                ∑ m ∈ (Finset.univ.erase p.1).erase p.2, f p.1 p.2 p.1 m +
                ∑ m ∈ (Finset.univ.erase p.2).erase p.1, f p.2 p.1 p.1 m)) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [hg_112 p hp, hg_121 p hp, hg_211 p hp]
      ring
    rw [hcongr, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.sum_add_distrib]
    have h1 := sum_offDiag_erase_eq_distinctTriples (fun a b c ↦ f a a b c)
    have h2 := sum_offDiag_erase_eq_distinctTriples (fun a b c ↦ f a b a c)
    have h3 :
        (∑ p ∈ Finset.univ.offDiag, ∑ m ∈ (Finset.univ.erase p.2).erase p.1, f p.2 p.1 p.1 m) =
          ∑ t ∈ distinctTriples ι, f t.1 t.2.1 t.2.1 t.2.2 := by
      rw [sum_offDiag_swap (fun a b ↦ ∑ m ∈ (Finset.univ.erase b).erase a, f b a a m)]
      exact sum_offDiag_erase_eq_distinctTriples (fun a b c ↦ f a b b c)
    have h3p :
        ∑ t ∈ distinctTriples ι, f t.1 t.2.1 t.2.1 t.2.2 =
          ∑ t ∈ distinctTriples ι, f t.2.1 t.1 t.1 t.2.2 :=
      sum_distinctTriples_perm12 (fun a b c ↦ f a b b c)
    rw [h1, h2, h3, h3p]
  have htri_sum :
      ∑ t ∈ distinctTriples ι, g3 t.1 t.2.1 t.2.2 =
        ∑ t ∈ distinctTriples ι,
          (f t.1 t.2.1 t.2.2 t.1 + f t.1 t.2.1 t.2.2 t.2.1 + f t.1 t.2.1 t.2.2 t.2.2) +
        ∑ q ∈ distinctQuadruples ι, f q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    have hcongr :
        ∑ t ∈ distinctTriples ι, g3 t.1 t.2.1 t.2.2 =
          ∑ t ∈ distinctTriples ι,
            ((f t.1 t.2.1 t.2.2 t.1 + f t.1 t.2.1 t.2.2 t.2.1 + f t.1 t.2.1 t.2.2 t.2.2) +
              ∑ m ∈ ((Finset.univ.erase t.1).erase t.2.1).erase t.2.2, f t.1 t.2.1 t.2.2 m) := by
      refine Finset.sum_congr rfl fun t ht ↦ hg_tri t ht
    rw [hcongr, Finset.sum_add_distrib, sum_distinctTriples_erase_eq_distinctQuadruples]
  have hswap1 :
      ∑ p ∈ Finset.univ.offDiag, f p.2 p.1 p.1 p.2 =
        ∑ p ∈ Finset.univ.offDiag, f p.1 p.2 p.2 p.1 :=
    sum_offDiag_swap (fun x y ↦ f y x x y)
  have htri_d :
      ∑ t ∈ distinctTriples ι, f t.2.1 t.1 t.2.2 t.1 =
        ∑ t ∈ distinctTriples ι, f t.1 t.2.1 t.2.2 t.2.1 :=
    sum_distinctTriples_perm12 (fun a b c ↦ f b a c a)
  have htri_f :
      ∑ t ∈ distinctTriples ι, f t.2.1 t.2.2 t.1 t.1 =
        ∑ t ∈ distinctTriples ι, f t.1 t.2.1 t.2.2 t.2.2 := by
    rw [sum_distinctTriples_perm12 (fun a b c ↦ f b c a a)]
    exact sum_distinctTriples_perm23 (fun a b c ↦ f a c b b)
  rw [hdiag_sum, hoff_sum, htri_sum]
  simp only [Finset.sum_add_distrib]
  rw [hswap1, htri_d, htri_f]
  ring

end Table1AndEq16

section TupleCardHelpers

private lemma card_pair_three_aab {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b) :
    ({a, a, b} : Finset ι).card = 2 := by
  have : ({a, a, b} : Finset ι) = {a, b} := by ext x; simp
  rw [this, Finset.card_pair hab]

private lemma card_pair_three_aba {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b) :
    ({a, b, a} : Finset ι).card = 2 := by
  have : ({a, b, a} : Finset ι) = {a, b} := by ext x; simp; tauto
  rw [this, Finset.card_pair hab]

private lemma card_pair_three_baa {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b) :
    ({b, a, a} : Finset ι).card = 2 := by
  have : ({b, a, a} : Finset ι) = {a, b} := by ext x; simp; tauto
  rw [this, Finset.card_pair hab]

private lemma card_pair_four_aaab {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b) :
    ({a, a, a, b} : Finset ι).card = 2 := by
  have : ({a, a, a, b} : Finset ι) = {a, b} := by ext x; simp
  rw [this, Finset.card_pair hab]

private lemma card_pair_four_aaba {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b) :
    ({a, a, b, a} : Finset ι).card = 2 := by
  have : ({a, a, b, a} : Finset ι) = {a, b} := by ext x; simp; tauto
  rw [this, Finset.card_pair hab]

private lemma card_pair_four_abaa {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b) :
    ({a, b, a, a} : Finset ι).card = 2 := by
  have : ({a, b, a, a} : Finset ι) = {a, b} := by ext x; simp; tauto
  rw [this, Finset.card_pair hab]

private lemma card_pair_four_baaa {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b) :
    ({b, a, a, a} : Finset ι).card = 2 := by
  have : ({b, a, a, a} : Finset ι) = {a, b} := by ext x; simp; tauto
  rw [this, Finset.card_pair hab]

private lemma card_pair_four_aabb {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b) :
    ({a, a, b, b} : Finset ι).card = 2 := by
  have : ({a, a, b, b} : Finset ι) = {a, b} := by ext x; simp
  rw [this, Finset.card_pair hab]

private lemma card_pair_four_abab {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b) :
    ({a, b, a, b} : Finset ι).card = 2 := by
  have : ({a, b, a, b} : Finset ι) = {a, b} := by ext x; simp
  rw [this, Finset.card_pair hab]

private lemma card_pair_four_abba {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b) :
    ({a, b, b, a} : Finset ι).card = 2 := by
  have : ({a, b, b, a} : Finset ι) = {a, b} := by ext x; simp; tauto
  rw [this, Finset.card_pair hab]

private lemma card_triple_three {ι : Type*} [DecidableEq ι] {a b c : ι} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset ι).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

private lemma card_quad_four {ι : Type*} [DecidableEq ι] {a b c d : ι} (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset ι).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]

end TupleCardHelpers

/-! ### Table 1 moments and Eq. (p16) -/

section Table1Results

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}

/-- Table 1, Row 1: $\mathbf{E}[S] = \alpha$ when $\sum_i \beta_i = 1$. -/
theorem integral_weightedDenominator_pow_one [IsFiniteMeasure μ] {β : ι → ℝ} {α : ℝ}
    {s : ι → Ω → ℝ} (hβ : ∑ i, β i = 1) (hs : ∀ i, IsBernoulliIndicator μ α (s i)) :
    ∫ ω, weightedDenominator β s ω ∂μ = α :=
  integral_weightedDenominator_eq_alpha hβ hs

/-- Table 1, Row 2: $\mathbf{E}[S^2] = \alpha \sum_k \beta_k^2 + \alpha^2 \sum_{j \neq k}
\beta_j \beta_k$. -/
theorem integral_weightedDenominator_sq [IsProbabilityMeasure μ] {β : ι → ℝ}
    {α : ℝ} {s : ι → Ω → ℝ} (h_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) :
    ∫ ω, weightedDenominator β s ω ^ 2 ∂μ =
      α * ∑ k, β k ^ 2 + α ^ 2 * ∑ p ∈ Finset.univ.offDiag, β p.1 * β p.2 := by
  classical
  have hexp : (fun ω ↦ weightedDenominator β s ω ^ 2) =
      fun ω ↦ ∑ j : ι, ∑ k : ι, (β j * β k) * (s j ω * s k ω) := by
    ext ω
    simp only [weightedDenominator_apply, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hint : ∀ j k : ι, Integrable (fun ω ↦ (β j * β k) * (s j ω * s k ω)) μ := fun j k ↦
    ((memLp_prod_indicator_two hs j k).integrable le_top).const_mul _
  rw [hexp, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k]
  simp_rw [integral_finsetSum _ fun k _ ↦ hint _ _, integral_const_mul,
    integral_prod_two_indicators h_indep hs, sum_univ_two_split]
  have hdiag : (∑ i : ι, β i * β i * α ^ ({i, i} : Finset ι).card) = α * ∑ k, β k ^ 2 := by
    simp_rw [Finset.pair_eq_singleton, Finset.card_singleton, pow_one, ← sq, mul_comm _ α,
      ← Finset.mul_sum]
  have hoff : (∑ p ∈ Finset.univ.offDiag, β p.1 * β p.2 * α ^ ({p.1, p.2} : Finset ι).card) =
      α ^ 2 * ∑ p ∈ Finset.univ.offDiag, β p.1 * β p.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.card_pair (Finset.mem_offDiag.mp hp).2.2, mul_comm]
  rw [hdiag, hoff]

/-- Table 1, Row 3: $\mathbf{E}[S^3] = \alpha \sum_k \beta_k^3 + \alpha^2 \sum_{j \neq k}
3 \beta_j \beta_k^2 + \alpha^3 \sum_{i \neq j \neq k} \beta_i \beta_j \beta_k$. -/
theorem integral_weightedDenominator_cube [DecidableEq ι] [IsProbabilityMeasure μ] {β : ι → ℝ}
    {α : ℝ} {s : ι → Ω → ℝ} (h_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) :
    ∫ ω, weightedDenominator β s ω ^ 3 ∂μ =
      α * ∑ k, β k ^ 3 +
        α ^ 2 * ∑ p ∈ Finset.univ.offDiag, 3 * β p.1 * β p.2 ^ 2 +
        α ^ 3 * ∑ t ∈ distinctTriples ι, β t.1 * β t.2.1 * β t.2.2 := by
  have hexp : (fun ω ↦ weightedDenominator β s ω ^ 3) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, ∑ k : ι, (β i * β j * β k) * (s i ω * s j ω * s k ω) := by
    ext ω
    simp only [weightedDenominator_apply, pow_succ, pow_zero, one_mul, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hint : ∀ i j k : ι, Integrable (fun ω ↦ (β i * β j * β k) * (s i ω * s j ω * s k ω)) μ :=
    fun i j k ↦ ((memLp_prod_indicator_three hs i j k).integrable le_top).const_mul _
  rw [hexp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ hint i j k]
  simp_rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint _ j k,
    integral_finsetSum _ fun k _ ↦ hint _ _ k, integral_const_mul,
    integral_prod_three_indicators h_indep hs, sum_univ_three_split]
  have hdiag : (∑ i : ι, β i * β i * β i * α ^ ({i, i, i} : Finset ι).card) =
      α * ∑ k, β k ^ 3 := by
    have hcard : ∀ i : ι, ({i, i, i} : Finset ι).card = 1 := fun i ↦ by simp
    simp_rw [hcard, pow_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hoff :
      (∑ p ∈ Finset.univ.offDiag,
          (β p.1 * β p.1 * β p.2 * α ^ ({p.1, p.1, p.2} : Finset ι).card +
            β p.1 * β p.2 * β p.1 * α ^ ({p.1, p.2, p.1} : Finset ι).card +
            β p.2 * β p.1 * β p.1 * α ^ ({p.2, p.1, p.1} : Finset ι).card)) =
        α ^ 2 * ∑ p ∈ Finset.univ.offDiag, 3 * β p.1 * β p.2 ^ 2 := by
    have hcongr :
        (∑ p ∈ Finset.univ.offDiag,
            (β p.1 * β p.1 * β p.2 * α ^ ({p.1, p.1, p.2} : Finset ι).card +
              β p.1 * β p.2 * β p.1 * α ^ ({p.1, p.2, p.1} : Finset ι).card +
              β p.2 * β p.1 * β p.1 * α ^ ({p.2, p.1, p.1} : Finset ι).card)) =
          ∑ p ∈ Finset.univ.offDiag, α ^ 2 * (3 * β p.2 * β p.1 ^ 2) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      rw [card_pair_three_aab hne, card_pair_three_aba hne, card_pair_three_baa hne]
      ring
    have hswap :
        (∑ p ∈ Finset.univ.offDiag, α ^ 2 * (3 * β p.2 * β p.1 ^ 2)) =
          ∑ p ∈ Finset.univ.offDiag, α ^ 2 * (3 * β p.1 * β p.2 ^ 2) :=
      sum_offDiag_swap (fun x y ↦ α ^ 2 * (3 * β y * β x ^ 2))
    rw [hcongr, hswap, ← Finset.mul_sum]
  have htri :
      (∑ t ∈ distinctTriples ι,
          β t.1 * β t.2.1 * β t.2.2 * α ^ ({t.1, t.2.1, t.2.2} : Finset ι).card) =
        α ^ 3 * ∑ t ∈ distinctTriples ι, β t.1 * β t.2.1 * β t.2.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rcases mem_distinctTriples.mp ht with ⟨h12, h13, h23⟩
    rw [card_triple_three h12 h13 h23, mul_comm]
  rw [hdiag, hoff, htri]

/-- Table 1, Row 4: $\mathbf{E}[S^4]$ expanded over singleton, pair, triple, and quadruple
index coincidences. -/
theorem integral_weightedDenominator_pow_four [DecidableEq ι] [IsProbabilityMeasure μ] {β : ι → ℝ}
    {α : ℝ} {s : ι → Ω → ℝ} (h_indep : iIndepFun s μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) :
    ∫ ω, weightedDenominator β s ω ^ 4 ∂μ =
      α * ∑ k, β k ^ 4 +
        α ^ 2 * ((∑ p ∈ Finset.univ.offDiag, 4 * β p.1 * β p.2 ^ 3) +
          ∑ p ∈ Finset.univ.offDiag, 3 * β p.1 ^ 2 * β p.2 ^ 2) +
        α ^ 3 * ∑ t ∈ distinctTriples ι, 6 * β t.1 * β t.2.1 * β t.2.2 ^ 2 +
        α ^ 4 * ∑ q ∈ distinctQuadruples ι, β q.1 * β q.2.1 * β q.2.2.1 * β q.2.2.2 := by
  have hexp : (fun ω ↦ weightedDenominator β s ω ^ 4) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ m : ι,
        (β i * β j * β k * β m) * (s i ω * s j ω * s k ω * s m ω) := by
    ext ω
    simp only [weightedDenominator_apply, pow_succ, pow_zero, one_mul, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hint : ∀ i j k m : ι,
      Integrable (fun ω ↦ (β i * β j * β k * β m) * (s i ω * s j ω * s k ω * s m ω)) μ :=
    fun i j k m ↦ ((memLp_prod_indicator_four hs i j k m).integrable le_top).const_mul _
  rw [hexp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦ hint i j k m]
  simp_rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun m _ ↦ hint _ j k m,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦ hint _ _ k m,
    integral_finsetSum _ fun m _ ↦ hint _ _ _ m,
    integral_const_mul, integral_prod_four_indicators h_indep hs, sum_univ_four_split]
  have hdiag : (∑ i : ι, β i * β i * β i * β i * α ^ ({i, i, i, i} : Finset ι).card) =
      α * ∑ k, β k ^ 4 := by
    have hcard : ∀ i : ι, ({i, i, i, i} : Finset ι).card = 1 := fun i ↦ by simp
    simp_rw [hcard, pow_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hoff :
      (∑ p ∈ Finset.univ.offDiag,
          (β p.1 * β p.1 * β p.1 * β p.2 * α ^ ({p.1, p.1, p.1, p.2} : Finset ι).card +
            β p.1 * β p.1 * β p.2 * β p.1 * α ^ ({p.1, p.1, p.2, p.1} : Finset ι).card +
            β p.1 * β p.2 * β p.1 * β p.1 * α ^ ({p.1, p.2, p.1, p.1} : Finset ι).card +
            β p.2 * β p.1 * β p.1 * β p.1 * α ^ ({p.2, p.1, p.1, p.1} : Finset ι).card +
            β p.1 * β p.1 * β p.2 * β p.2 * α ^ ({p.1, p.1, p.2, p.2} : Finset ι).card +
            β p.1 * β p.2 * β p.1 * β p.2 * α ^ ({p.1, p.2, p.1, p.2} : Finset ι).card +
            β p.1 * β p.2 * β p.2 * β p.1 * α ^ ({p.1, p.2, p.2, p.1} : Finset ι).card)) =
        α ^ 2 * ((∑ p ∈ Finset.univ.offDiag, 4 * β p.1 * β p.2 ^ 3) +
          ∑ p ∈ Finset.univ.offDiag, 3 * β p.1 ^ 2 * β p.2 ^ 2) := by
    have hcongr :
        (∑ p ∈ Finset.univ.offDiag,
            (β p.1 * β p.1 * β p.1 * β p.2 * α ^ ({p.1, p.1, p.1, p.2} : Finset ι).card +
              β p.1 * β p.1 * β p.2 * β p.1 * α ^ ({p.1, p.1, p.2, p.1} : Finset ι).card +
              β p.1 * β p.2 * β p.1 * β p.1 * α ^ ({p.1, p.2, p.1, p.1} : Finset ι).card +
              β p.2 * β p.1 * β p.1 * β p.1 * α ^ ({p.2, p.1, p.1, p.1} : Finset ι).card +
              β p.1 * β p.1 * β p.2 * β p.2 * α ^ ({p.1, p.1, p.2, p.2} : Finset ι).card +
              β p.1 * β p.2 * β p.1 * β p.2 * α ^ ({p.1, p.2, p.1, p.2} : Finset ι).card +
              β p.1 * β p.2 * β p.2 * β p.1 * α ^ ({p.1, p.2, p.2, p.1} : Finset ι).card)) =
          (∑ p ∈ Finset.univ.offDiag, α ^ 2 * (4 * β p.2 * β p.1 ^ 3)) +
            ∑ p ∈ Finset.univ.offDiag, α ^ 2 * (3 * β p.1 ^ 2 * β p.2 ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      rw [card_pair_four_aaab hne, card_pair_four_aaba hne, card_pair_four_abaa hne,
        card_pair_four_baaa hne, card_pair_four_aabb hne, card_pair_four_abab hne,
        card_pair_four_abba hne]
      ring
    have hswap :
        (∑ p ∈ Finset.univ.offDiag, α ^ 2 * (4 * β p.2 * β p.1 ^ 3)) =
          ∑ p ∈ Finset.univ.offDiag, α ^ 2 * (4 * β p.1 * β p.2 ^ 3) :=
      sum_offDiag_swap (fun x y ↦ α ^ 2 * (4 * β y * β x ^ 3))
    rw [hcongr, hswap, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
  have htri :
      (∑ t ∈ distinctTriples ι,
          (β t.1 * β t.1 * β t.2.1 * β t.2.2 * α ^ ({t.1, t.1, t.2.1, t.2.2} : Finset ι).card +
            β t.1 * β t.2.1 * β t.1 * β t.2.2 * α ^ ({t.1, t.2.1, t.1, t.2.2} : Finset ι).card +
            β t.1 * β t.2.1 * β t.2.2 * β t.1 * α ^ ({t.1, t.2.1, t.2.2, t.1} : Finset ι).card +
            β t.2.1 * β t.1 * β t.1 * β t.2.2 * α ^ ({t.2.1, t.1, t.1, t.2.2} : Finset ι).card +
            β t.2.1 * β t.1 * β t.2.2 * β t.1 * α ^ ({t.2.1, t.1, t.2.2, t.1} : Finset ι).card +
            β t.2.1 * β t.2.2 * β t.1 * β t.1 * α ^ ({t.2.1, t.2.2, t.1, t.1} : Finset ι).card)) =
        α ^ 3 * ∑ t ∈ distinctTriples ι, 6 * β t.1 * β t.2.1 * β t.2.2 ^ 2 := by
    have hcongr :
        (∑ t ∈ distinctTriples ι,
            (β t.1 * β t.1 * β t.2.1 * β t.2.2 * α ^ ({t.1, t.1, t.2.1, t.2.2} : Finset ι).card +
              β t.1 * β t.2.1 * β t.1 * β t.2.2 * α ^ ({t.1, t.2.1, t.1, t.2.2} : Finset ι).card +
              β t.1 * β t.2.1 * β t.2.2 * β t.1 * α ^ ({t.1, t.2.1, t.2.2, t.1} : Finset ι).card +
              β t.2.1 * β t.1 * β t.1 * β t.2.2 * α ^ ({t.2.1, t.1, t.1, t.2.2} : Finset ι).card +
              β t.2.1 * β t.1 * β t.2.2 * β t.1 * α ^ ({t.2.1, t.1, t.2.2, t.1} : Finset ι).card +
              β t.2.1 * β t.2.2 * β t.1 * β t.1 *
                α ^ ({t.2.1, t.2.2, t.1, t.1} : Finset ι).card)) =
          ∑ t ∈ distinctTriples ι, α ^ 3 * (6 * β t.2.1 * β t.2.2 * β t.1 ^ 2) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rcases mem_distinctTriples.mp ht with ⟨h12, h13, h23⟩
      have hcard3 := card_triple_three h12 h13 h23
      have hc1 : ({t.1, t.1, t.2.1, t.2.2} : Finset ι) = {t.1, t.2.1, t.2.2} := by
        ext x; simp
      have hc2 : ({t.1, t.2.1, t.1, t.2.2} : Finset ι) = {t.1, t.2.1, t.2.2} := by
        ext x; simp; tauto
      have hc3 : ({t.1, t.2.1, t.2.2, t.1} : Finset ι) = {t.1, t.2.1, t.2.2} := by
        ext x; simp; tauto
      have hc4 : ({t.2.1, t.1, t.1, t.2.2} : Finset ι) = {t.1, t.2.1, t.2.2} := by
        ext x; simp; tauto
      have hc5 : ({t.2.1, t.1, t.2.2, t.1} : Finset ι) = {t.1, t.2.1, t.2.2} := by
        ext x; simp; tauto
      have hc6 : ({t.2.1, t.2.2, t.1, t.1} : Finset ι) = {t.1, t.2.1, t.2.2} := by
        ext x; simp; tauto
      rw [hc1, hc2, hc3, hc4, hc5, hc6, hcard3]
      ring
    have hperm :
        (∑ t ∈ distinctTriples ι, α ^ 3 * (6 * β t.2.1 * β t.2.2 * β t.1 ^ 2)) =
          ∑ t ∈ distinctTriples ι, α ^ 3 * (6 * β t.1 * β t.2.1 * β t.2.2 ^ 2) := by
      rw [sum_distinctTriples_perm13 (fun a b c ↦ α ^ 3 * (6 * β b * β c * β a ^ 2))]
      exact sum_distinctTriples_perm12 (fun a b c ↦ α ^ 3 * (6 * β b * β a * β c ^ 2))
    rw [hcongr, hperm, ← Finset.mul_sum]
  have hquad :
      (∑ q ∈ distinctQuadruples ι,
          β q.1 * β q.2.1 * β q.2.2.1 * β q.2.2.2 *
            α ^ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ι).card) =
        α ^ 4 * ∑ q ∈ distinctQuadruples ι, β q.1 * β q.2.1 * β q.2.2.1 * β q.2.2.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rcases mem_distinctQuadruples.mp hq with ⟨h12, h13, h14, h23, h24, h34⟩
    rw [card_quad_four h12 h13 h14 h23 h24 h34, mul_comm]
  rw [hdiag, hoff, htri, hquad]

/-- Table 1, Row 5: $\mathbf{E}[R] = \alpha \sum_i \beta_i \mathbf{E}[r_i]$. -/
theorem integral_weightedNumerator [IsProbabilityMeasure μ] {β : ι → ℝ} {α : ℝ}
    {s r : ι → Ω → ℝ} (h_indep_rs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, Integrable (r i) μ) :
    ∫ ω, weightedNumerator β s r ω ∂μ = α * ∑ i, β i * ∫ ω, r i ω ∂μ := by
  have hint : ∀ i : ι, Integrable (fun ω ↦ β i * s i ω * r i ω) μ := fun i ↦ by
    have hmul : (fun ω ↦ β i * s i ω * r i ω) = fun ω ↦ β i * (s i ω * r i ω) := by
      ext ω; ring
    rw [hmul]
    exact ((hr i).mul_of_top_right ((hs i).memLp ∞)).const_mul (β i)
  simp_rw [weightedNumerator_def, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  have hterm : ∀ i : ι, ∫ ω, β i * s i ω * r i ω ∂μ = α * (β i * ∫ ω, r i ω ∂μ) := by
    intro i
    have hmul : (fun ω ↦ β i * s i ω * r i ω) = fun ω ↦ β i * (r i ω * s i ω) := by
      ext ω; ring
    have hind : IndepFun (r i) (s i) μ :=
      h_indep_rs.comp (measurable_pi_apply i) (measurable_pi_apply i)
    rw [hmul, integral_const_mul,
      hind.integral_fun_mul_eq_mul_integral (hr i).aestronglyMeasurable
        (hs i).aemeasurable.aestronglyMeasurable, (hs i).integral_eq]
    ring
  simp_rw [hterm, ← Finset.mul_sum]

/-- Table 1, Row 6: $\mathbf{E}[R S] = \alpha \sum_i \beta_i^2 \mathbf{E}[r_i] +
\alpha^2 \sum_{i \neq j} \beta_i \beta_j \mathbf{E}[r_i]$. -/
theorem integral_weightedNumerator_mul_weightedDenominator [IsProbabilityMeasure μ]
    {β : ι → ℝ} {α : ℝ} {s r : ι → Ω → ℝ} (h_indep : iIndepFun s μ)
    (h_indep_rs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, Integrable (r i) μ) :
    ∫ ω, weightedNumerator β s r ω * weightedDenominator β s ω ∂μ =
      α * ∑ i, β i ^ 2 * ∫ ω, r i ω ∂μ +
        α ^ 2 * ∑ p ∈ Finset.univ.offDiag, β p.1 * β p.2 * ∫ ω, r p.1 ω ∂μ := by
  classical
  have hexp : (fun ω ↦ weightedNumerator β s r ω * weightedDenominator β s ω) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, (β i * β j) * (r i ω * (s i ω * s j ω)) := by
    ext ω
    simp only [weightedNumerator_apply, weightedDenominator_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hint : ∀ i j : ι, Integrable (fun ω ↦ (β i * β j) * (r i ω * (s i ω * s j ω))) μ :=
    fun i j ↦ ((hr i).mul_of_top_left (memLp_prod_indicator_two hs i j)).const_mul _
  have hr_prod : ∀ i j : ι,
      ∫ ω, r i ω * (s i ω * s j ω) ∂μ = (∫ ω, r i ω ∂μ) * α ^ ({i, j} : Finset ι).card := by
    intro i j
    have hind : IndepFun (r i) (fun ω ↦ s i ω * s j ω) μ :=
      h_indep_rs.comp (measurable_pi_apply i)
        ((measurable_pi_apply i).mul (measurable_pi_apply j))
    rw [hind.integral_fun_mul_eq_mul_integral (hr i).aestronglyMeasurable
        (memLp_prod_indicator_two hs i j).aestronglyMeasurable,
      integral_prod_two_indicators h_indep hs i j]
  rw [hexp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint _ j, integral_const_mul, hr_prod,
    sum_univ_two_split]
  have hdiag :
      (∑ i : ι, β i * β i * ((∫ ω, r i ω ∂μ) * α ^ ({i, i} : Finset ι).card)) =
        α * ∑ i, β i ^ 2 * ∫ ω, r i ω ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]; ring
  have hoff :
      (∑ p ∈ Finset.univ.offDiag,
          β p.1 * β p.2 * ((∫ ω, r p.1 ω ∂μ) * α ^ ({p.1, p.2} : Finset ι).card)) =
        α ^ 2 * ∑ p ∈ Finset.univ.offDiag, β p.1 * β p.2 * ∫ ω, r p.1 ω ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.card_pair (Finset.mem_offDiag.mp hp).2.2]
    ring
  rw [hdiag, hoff]

/-- Literal expression for $\mathbf{E}[R S^2]$ stated in Table 1 of the manuscript, which carries
an erroneous factor of $2$ in the ordered triple sum $\sum_{i \neq j \neq k} 2 \beta_i \beta_j
\beta_k \mathbf{E}[r_i]$. -/
noncomputable def paperTable1ERS2Formula [DecidableEq ι] (β : ι → ℝ) (α : ℝ)
    (Er : ι → ℝ) : ℝ :=
  α * ∑ i, β i ^ 3 * Er i +
    α ^ 2 * ((∑ p ∈ Finset.univ.offDiag, β p.1 * β p.2 ^ 2 * Er p.1) +
      ∑ p ∈ Finset.univ.offDiag, 2 * β p.1 ^ 2 * β p.2 * Er p.1) +
    α ^ 3 * ∑ t ∈ distinctTriples ι, 2 * β t.1 * β t.2.1 * β t.2.2 * Er t.1

/-- Definitional equation for `paperTable1ERS2Formula`. -/
theorem paperTable1ERS2Formula_def [DecidableEq ι] (β : ι → ℝ) (α : ℝ) (Er : ι → ℝ) :
    paperTable1ERS2Formula β α Er =
      α * ∑ i, β i ^ 3 * Er i +
        α ^ 2 * ((∑ p ∈ Finset.univ.offDiag, β p.1 * β p.2 ^ 2 * Er p.1) +
          ∑ p ∈ Finset.univ.offDiag, 2 * β p.1 ^ 2 * β p.2 * Er p.1) +
        α ^ 3 * ∑ t ∈ distinctTriples ι, 2 * β t.1 * β t.2.1 * β t.2.2 * Er t.1 := rfl

/-- Table 1, Row 7 (repaired): $\mathbf{E}[R S^2] = \alpha \sum_i \beta_i^3 \mathbf{E}[r_i] +
\alpha^2 (\sum_{i \neq j} \beta_i \beta_j^2 \mathbf{E}[r_i] + \sum_{i \neq j} 2 \beta_i^2
\beta_j \mathbf{E}[r_i]) + \alpha^3 \sum_{i \neq j \neq k} \beta_i \beta_j \beta_k
\mathbf{E}[r_i]$. Note the ordered pairwise-distinct triple coefficient is $1$, not $2$. -/
theorem integral_weightedNumerator_mul_weightedDenominator_sq [DecidableEq ι]
    [IsProbabilityMeasure μ] {β : ι → ℝ} {α : ℝ} {s r : ι → Ω → ℝ}
    (h_indep : iIndepFun s μ)
    (h_indep_rs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, Integrable (r i) μ) :
    ∫ ω, weightedNumerator β s r ω * weightedDenominator β s ω ^ 2 ∂μ =
      α * ∑ i, β i ^ 3 * ∫ ω, r i ω ∂μ +
        α ^ 2 * ((∑ p ∈ Finset.univ.offDiag, β p.1 * β p.2 ^ 2 * ∫ ω, r p.1 ω ∂μ) +
          ∑ p ∈ Finset.univ.offDiag, 2 * β p.1 ^ 2 * β p.2 * ∫ ω, r p.1 ω ∂μ) +
        α ^ 3 * ∑ t ∈ distinctTriples ι, β t.1 * β t.2.1 * β t.2.2 * ∫ ω, r t.1 ω ∂μ := by
  have hexp : (fun ω ↦ weightedNumerator β s r ω * weightedDenominator β s ω ^ 2) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, ∑ k : ι,
        (β i * β j * β k) * (r i ω * (s i ω * s j ω * s k ω)) := by
    ext ω
    simp only [weightedNumerator_apply, weightedDenominator_apply, sq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hint : ∀ i j k : ι,
      Integrable (fun ω ↦ (β i * β j * β k) * (r i ω * (s i ω * s j ω * s k ω))) μ :=
    fun i j k ↦ ((hr i).mul_of_top_left (memLp_prod_indicator_three hs i j k)).const_mul _
  rw [hexp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ hint i j k]
  simp_rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint _ j k,
    integral_finsetSum _ fun k _ ↦ hint _ _ k, integral_const_mul,
    integral_r_coord_mul_three_indicators h_indep h_indep_rs hs hr, sum_univ_three_split]
  have hdiag :
      (∑ i : ι, β i * β i * β i * ((∫ ω, r i ω ∂μ) * α ^ ({i, i, i} : Finset ι).card)) =
        α * ∑ i, β i ^ 3 * ∫ ω, r i ω ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcard : ({i, i, i} : Finset ι).card = 1 := by simp
    rw [hcard, pow_one]
    ring
  have hoff :
      (∑ p ∈ Finset.univ.offDiag,
          (β p.1 * β p.1 * β p.2 * ((∫ ω, r p.1 ω ∂μ) * α ^ ({p.1, p.1, p.2} : Finset ι).card) +
            β p.1 * β p.2 * β p.1 * ((∫ ω, r p.1 ω ∂μ) * α ^ ({p.1, p.2, p.1} : Finset ι).card) +
            β p.2 * β p.1 * β p.1 * ((∫ ω, r p.2 ω ∂μ) * α ^ ({p.2, p.1, p.1} : Finset ι).card))) =
        α ^ 2 * ((∑ p ∈ Finset.univ.offDiag, β p.1 * β p.2 ^ 2 * ∫ ω, r p.1 ω ∂μ) +
          ∑ p ∈ Finset.univ.offDiag, 2 * β p.1 ^ 2 * β p.2 * ∫ ω, r p.1 ω ∂μ) := by
    have hcongr :
        (∑ p ∈ Finset.univ.offDiag,
            (β p.1 * β p.1 * β p.2 * ((∫ ω, r p.1 ω ∂μ) * α ^ ({p.1, p.1, p.2} : Finset ι).card) +
              β p.1 * β p.2 * β p.1 * ((∫ ω, r p.1 ω ∂μ) * α ^ ({p.1, p.2, p.1} : Finset ι).card) +
              β p.2 * β p.1 * β p.1 *
                ((∫ ω, r p.2 ω ∂μ) * α ^ ({p.2, p.1, p.1} : Finset ι).card))) =
          (∑ p ∈ Finset.univ.offDiag, α ^ 2 * (β p.2 * β p.1 ^ 2 * ∫ ω, r p.2 ω ∂μ)) +
            ∑ p ∈ Finset.univ.offDiag, α ^ 2 * (2 * β p.1 ^ 2 * β p.2 * ∫ ω, r p.1 ω ∂μ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      rw [card_pair_three_aab hne, card_pair_three_aba hne, card_pair_three_baa hne]
      ring
    have hswap :
        (∑ p ∈ Finset.univ.offDiag, α ^ 2 * (β p.2 * β p.1 ^ 2 * ∫ ω, r p.2 ω ∂μ)) =
          ∑ p ∈ Finset.univ.offDiag, α ^ 2 * (β p.1 * β p.2 ^ 2 * ∫ ω, r p.1 ω ∂μ) :=
      sum_offDiag_swap (fun x y ↦ α ^ 2 * (β y * β x ^ 2 * ∫ ω, r y ω ∂μ))
    rw [hcongr, hswap, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
  have htri :
      (∑ t ∈ distinctTriples ι,
          β t.1 * β t.2.1 * β t.2.2 *
            ((∫ ω, r t.1 ω ∂μ) * α ^ ({t.1, t.2.1, t.2.2} : Finset ι).card)) =
        α ^ 3 * ∑ t ∈ distinctTriples ι, β t.1 * β t.2.1 * β t.2.2 * ∫ ω, r t.1 ω ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rcases mem_distinctTriples.mp ht with ⟨h12, h13, h23⟩
    rw [card_triple_three h12 h13 h23]
    ring
  rw [hdiag, hoff, htri]

/-- Table 1, Row 8: $\mathbf{E}[R^2] = \alpha \sum_i \beta_i^2 \mathbf{E}[r_i^2] +
\alpha^2 \sum_{i \neq j} \beta_i \beta_j \mathbf{E}[r_i r_j]$. -/
theorem integral_weightedNumerator_sq [IsProbabilityMeasure μ] {β : ι → ℝ} {α : ℝ}
    {s r : ι → Ω → ℝ} (h_indep : iIndepFun s μ)
    (h_indep_rs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, MemLp (r i) 2 μ) :
    ∫ ω, weightedNumerator β s r ω ^ 2 ∂μ =
      α * ∑ i, β i ^ 2 * ∫ ω, r i ω ^ 2 ∂μ +
        α ^ 2 * ∑ p ∈ Finset.univ.offDiag, β p.1 * β p.2 * ∫ ω, r p.1 ω * r p.2 ω ∂μ := by
  classical
  have hexp : (fun ω ↦ weightedNumerator β s r ω ^ 2) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, (β i * β j) * ((r i ω * r j ω) * (s i ω * s j ω)) := by
    ext ω
    simp only [weightedNumerator_apply, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hint : ∀ i j : ι, Integrable (fun ω ↦ (β i * β j) * ((r i ω * r j ω) * (s i ω * s j ω))) μ :=
    fun i j ↦ (((hr i).integrable_mul (hr j)).mul_of_top_left
      (memLp_prod_indicator_two hs i j)).const_mul _
  have hrr_prod : ∀ i j : ι,
      ∫ ω, (r i ω * r j ω) * (s i ω * s j ω) ∂μ =
        (∫ ω, r i ω * r j ω ∂μ) * α ^ ({i, j} : Finset ι).card := by
    intro i j
    have hind : IndepFun (fun ω ↦ r i ω * r j ω) (fun ω ↦ s i ω * s j ω) μ :=
      h_indep_rs.comp ((measurable_pi_apply i).mul (measurable_pi_apply j))
        ((measurable_pi_apply i).mul (measurable_pi_apply j))
    have hrm : AEStronglyMeasurable (fun ω ↦ r i ω * r j ω) μ :=
      (hr i).aestronglyMeasurable.mul (hr j).aestronglyMeasurable
    rw [hind.integral_fun_mul_eq_mul_integral hrm
        (memLp_prod_indicator_two hs i j).aestronglyMeasurable,
      integral_prod_two_indicators h_indep hs i j]
  rw [hexp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint _ j, integral_const_mul, hrr_prod,
    sum_univ_two_split]
  have hdiag :
      (∑ i : ι, β i * β i * ((∫ ω, r i ω * r i ω ∂μ) * α ^ ({i, i} : Finset ι).card)) =
        α * ∑ i, β i ^ 2 * ∫ ω, r i ω ^ 2 ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]; ring
  have hoff :
      (∑ p ∈ Finset.univ.offDiag,
          β p.1 * β p.2 * ((∫ ω, r p.1 ω * r p.2 ω ∂μ) * α ^ ({p.1, p.2} : Finset ι).card)) =
        α ^ 2 * ∑ p ∈ Finset.univ.offDiag, β p.1 * β p.2 * ∫ ω, r p.1 ω * r p.2 ω ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.card_pair (Finset.mem_offDiag.mp hp).2.2]
    ring
  rw [hdiag, hoff]

/-- Table 1, Row 9: $\mathbf{E}[R^2 S] = \alpha \sum_i \beta_i^3 \mathbf{E}[r_i^2] +
\alpha^2 (\sum_{i \neq j} \beta_i^2 \beta_j \mathbf{E}[r_i^2] + 2 \sum_{i \neq j} \beta_i^2
\beta_j \mathbf{E}[r_i r_j]) + \alpha^3 \sum_{i \neq j \neq k} \beta_i \beta_j \beta_k
\mathbf{E}[r_i r_j]$. -/
theorem integral_weightedNumerator_sq_mul_weightedDenominator [DecidableEq ι]
    [IsProbabilityMeasure μ] {β : ι → ℝ} {α : ℝ} {s r : ι → Ω → ℝ}
    (h_indep : iIndepFun s μ)
    (h_indep_rs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, MemLp (r i) 2 μ) :
    ∫ ω, weightedNumerator β s r ω ^ 2 * weightedDenominator β s ω ∂μ =
      α * ∑ i, β i ^ 3 * ∫ ω, r i ω ^ 2 ∂μ +
        α ^ 2 * ((∑ p ∈ Finset.univ.offDiag, β p.1 ^ 2 * β p.2 * ∫ ω, r p.1 ω ^ 2 ∂μ) +
          2 * ∑ p ∈ Finset.univ.offDiag, β p.1 ^ 2 * β p.2 * ∫ ω, r p.1 ω * r p.2 ω ∂μ) +
        α ^ 3 * ∑ t ∈ distinctTriples ι,
          β t.1 * β t.2.1 * β t.2.2 * ∫ ω, r t.1 ω * r t.2.1 ω ∂μ := by
  have hexp : (fun ω ↦ weightedNumerator β s r ω ^ 2 * weightedDenominator β s ω) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, ∑ k : ι,
        (β i * β j * β k) * ((r i ω * r j ω) * (s i ω * s j ω * s k ω)) := by
    ext ω
    simp only [weightedNumerator_apply, weightedDenominator_apply, sq]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hint : ∀ i j k : ι,
      Integrable (fun ω ↦ (β i * β j * β k) * ((r i ω * r j ω) * (s i ω * s j ω * s k ω))) μ :=
    fun i j k ↦ (((hr i).integrable_mul (hr j)).mul_of_top_left
      (memLp_prod_indicator_three hs i j k)).const_mul _
  rw [hexp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ hint i j k]
  simp_rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint _ j k,
    integral_finsetSum _ fun k _ ↦ hint _ _ k, integral_const_mul,
    integral_rr_mul_three_indicators h_indep h_indep_rs hs hr, sum_univ_three_split]
  have hdiag :
      (∑ i : ι, β i * β i * β i * ((∫ ω, r i ω * r i ω ∂μ) * α ^ ({i, i, i} : Finset ι).card)) =
        α * ∑ i, β i ^ 3 * ∫ ω, r i ω ^ 2 ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcard : ({i, i, i} : Finset ι).card = 1 := by simp
    rw [hcard, pow_one]
    simp only [← sq]
    ring
  have hoff :
      (∑ p ∈ Finset.univ.offDiag,
          (β p.1 * β p.1 * β p.2 *
              ((∫ ω, r p.1 ω * r p.1 ω ∂μ) * α ^ ({p.1, p.1, p.2} : Finset ι).card) +
            β p.1 * β p.2 * β p.1 *
              ((∫ ω, r p.1 ω * r p.2 ω ∂μ) * α ^ ({p.1, p.2, p.1} : Finset ι).card) +
            β p.2 * β p.1 * β p.1 *
              ((∫ ω, r p.2 ω * r p.1 ω ∂μ) * α ^ ({p.2, p.1, p.1} : Finset ι).card))) =
        α ^ 2 * ((∑ p ∈ Finset.univ.offDiag, β p.1 ^ 2 * β p.2 * ∫ ω, r p.1 ω ^ 2 ∂μ) +
          2 * ∑ p ∈ Finset.univ.offDiag, β p.1 ^ 2 * β p.2 * ∫ ω, r p.1 ω * r p.2 ω ∂μ) := by
    have hcongr :
        (∑ p ∈ Finset.univ.offDiag,
            (β p.1 * β p.1 * β p.2 *
                ((∫ ω, r p.1 ω * r p.1 ω ∂μ) * α ^ ({p.1, p.1, p.2} : Finset ι).card) +
              β p.1 * β p.2 * β p.1 *
                ((∫ ω, r p.1 ω * r p.2 ω ∂μ) * α ^ ({p.1, p.2, p.1} : Finset ι).card) +
              β p.2 * β p.1 * β p.1 *
                ((∫ ω, r p.2 ω * r p.1 ω ∂μ) * α ^ ({p.2, p.1, p.1} : Finset ι).card))) =
          (∑ p ∈ Finset.univ.offDiag, α ^ 2 * (β p.1 ^ 2 * β p.2 * ∫ ω, r p.1 ω ^ 2 ∂μ)) +
            ∑ p ∈ Finset.univ.offDiag,
              α ^ 2 * (2 * (β p.1 ^ 2 * β p.2 * ∫ ω, r p.1 ω * r p.2 ω ∂μ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      have hcomm : ∫ ω, r p.2 ω * r p.1 ω ∂μ = ∫ ω, r p.1 ω * r p.2 ω ∂μ := by
        congr 1; ext ω; ring
      have hsq : ∫ ω, r p.1 ω * r p.1 ω ∂μ = ∫ ω, r p.1 ω ^ 2 ∂μ := by
        congr 1; ext ω; ring
      rw [card_pair_three_aab hne, card_pair_three_aba hne, card_pair_three_baa hne, hcomm, hsq]
      ring
    rw [hcongr, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
  have htri :
      (∑ t ∈ distinctTriples ι,
          β t.1 * β t.2.1 * β t.2.2 *
            ((∫ ω, r t.1 ω * r t.2.1 ω ∂μ) * α ^ ({t.1, t.2.1, t.2.2} : Finset ι).card)) =
        α ^ 3 * ∑ t ∈ distinctTriples ι,
          β t.1 * β t.2.1 * β t.2.2 * ∫ ω, r t.1 ω * r t.2.1 ω ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rcases mem_distinctTriples.mp ht with ⟨h12, h13, h23⟩
    rw [card_triple_three h12 h13 h23]
    ring
  rw [hdiag, hoff, htri]

/-- Equation (16): $\mathbf{E}[R^2 S^2]$ expanded into powers $\alpha^1, \alpha^2, \alpha^3,
\alpha^4$ over singleton, pair, triple, and quadruple index coincidences. -/
theorem integral_weightedNumerator_sq_mul_weightedDenominator_sq [DecidableEq ι]
    [IsProbabilityMeasure μ] {β : ι → ℝ} {α : ℝ} {s r : ι → Ω → ℝ}
    (h_indep : iIndepFun s μ)
    (h_indep_rs : IndepFun (fun ω i ↦ r i ω) (fun ω i ↦ s i ω) μ)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (hr : ∀ i, MemLp (r i) 2 μ) :
    ∫ ω, weightedNumerator β s r ω ^ 2 * weightedDenominator β s ω ^ 2 ∂μ =
      α * ∑ i, β i ^ 4 * ∫ ω, r i ω ^ 2 ∂μ +
        α ^ 2 * ((∑ p ∈ Finset.univ.offDiag, β p.1 ^ 2 * β p.2 ^ 2 * ∫ ω, r p.1 ω ^ 2 ∂μ) +
          (∑ p ∈ Finset.univ.offDiag,
            2 * β p.1 ^ 3 * β p.2 * ∫ ω, r p.1 ω * r p.2 ω ∂μ) +
          (∑ p ∈ Finset.univ.offDiag, 2 * β p.1 ^ 3 * β p.2 * ∫ ω, r p.1 ω ^ 2 ∂μ) +
          ∑ p ∈ Finset.univ.offDiag, 2 * β p.1 ^ 2 * β p.2 ^ 2 * ∫ ω, r p.1 ω * r p.2 ω ∂μ) +
        α ^ 3 * ((∑ t ∈ distinctTriples ι,
            β t.1 * β t.2.1 * β t.2.2 ^ 2 * ∫ ω, r t.1 ω * r t.2.1 ω ∂μ) +
          (∑ t ∈ distinctTriples ι,
            β t.1 ^ 2 * β t.2.1 * β t.2.2 * ∫ ω, r t.1 ω ^ 2 ∂μ) +
          ∑ t ∈ distinctTriples ι,
            4 * β t.1 ^ 2 * β t.2.1 * β t.2.2 * ∫ ω, r t.1 ω * r t.2.1 ω ∂μ) +
        α ^ 4 * ∑ q ∈ distinctQuadruples ι,
          β q.1 * β q.2.1 * β q.2.2.1 * β q.2.2.2 * ∫ ω, r q.1 ω * r q.2.1 ω ∂μ := by
  have hexp : (fun ω ↦ weightedNumerator β s r ω ^ 2 * weightedDenominator β s ω ^ 2) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ m : ι,
        (β i * β j * β k * β m) * ((r i ω * r j ω) * (s i ω * s j ω * s k ω * s m ω)) := by
    ext ω
    simp only [weightedNumerator_apply, weightedDenominator_apply, sq]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hint : ∀ i j k m : ι,
      Integrable (fun ω ↦
        (β i * β j * β k * β m) * ((r i ω * r j ω) * (s i ω * s j ω * s k ω * s m ω))) μ :=
    fun i j k m ↦ (((hr i).integrable_mul (hr j)).mul_of_top_left
      (memLp_prod_indicator_four hs i j k m)).const_mul _
  rw [hexp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦ hint i j k m]
  simp_rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun m _ ↦ hint _ j k m,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦ hint _ _ k m,
    integral_finsetSum _ fun m _ ↦ hint _ _ _ m,
    integral_const_mul, integral_rr_mul_four_indicators h_indep h_indep_rs hs hr,
    sum_univ_four_split]
  have hdiag :
      (∑ i : ι, β i * β i * β i * β i *
          ((∫ ω, r i ω * r i ω ∂μ) * α ^ ({i, i, i, i} : Finset ι).card)) =
        α * ∑ i, β i ^ 4 * ∫ ω, r i ω ^ 2 ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcard : ({i, i, i, i} : Finset ι).card = 1 := by simp
    rw [hcard, pow_one]
    simp only [← sq]
    ring
  have hoff :
      (∑ p ∈ Finset.univ.offDiag,
          (β p.1 * β p.1 * β p.1 * β p.2 *
              ((∫ ω, r p.1 ω * r p.1 ω ∂μ) * α ^ ({p.1, p.1, p.1, p.2} : Finset ι).card) +
            β p.1 * β p.1 * β p.2 * β p.1 *
              ((∫ ω, r p.1 ω * r p.1 ω ∂μ) * α ^ ({p.1, p.1, p.2, p.1} : Finset ι).card) +
            β p.1 * β p.2 * β p.1 * β p.1 *
              ((∫ ω, r p.1 ω * r p.2 ω ∂μ) * α ^ ({p.1, p.2, p.1, p.1} : Finset ι).card) +
            β p.2 * β p.1 * β p.1 * β p.1 *
              ((∫ ω, r p.2 ω * r p.1 ω ∂μ) * α ^ ({p.2, p.1, p.1, p.1} : Finset ι).card) +
            β p.1 * β p.1 * β p.2 * β p.2 *
              ((∫ ω, r p.1 ω * r p.1 ω ∂μ) * α ^ ({p.1, p.1, p.2, p.2} : Finset ι).card) +
            β p.1 * β p.2 * β p.1 * β p.2 *
              ((∫ ω, r p.1 ω * r p.2 ω ∂μ) * α ^ ({p.1, p.2, p.1, p.2} : Finset ι).card) +
            β p.1 * β p.2 * β p.2 * β p.1 *
              ((∫ ω, r p.1 ω * r p.2 ω ∂μ) * α ^ ({p.1, p.2, p.2, p.1} : Finset ι).card))) =
        α ^ 2 * ((∑ p ∈ Finset.univ.offDiag, β p.1 ^ 2 * β p.2 ^ 2 * ∫ ω, r p.1 ω ^ 2 ∂μ) +
          (∑ p ∈ Finset.univ.offDiag,
            2 * β p.1 ^ 3 * β p.2 * ∫ ω, r p.1 ω * r p.2 ω ∂μ) +
          (∑ p ∈ Finset.univ.offDiag, 2 * β p.1 ^ 3 * β p.2 * ∫ ω, r p.1 ω ^ 2 ∂μ) +
          ∑ p ∈ Finset.univ.offDiag, 2 * β p.1 ^ 2 * β p.2 ^ 2 * ∫ ω, r p.1 ω * r p.2 ω ∂μ) := by
    have hcongr :
        (∑ p ∈ Finset.univ.offDiag,
            (β p.1 * β p.1 * β p.1 * β p.2 *
                ((∫ ω, r p.1 ω * r p.1 ω ∂μ) * α ^ ({p.1, p.1, p.1, p.2} : Finset ι).card) +
              β p.1 * β p.1 * β p.2 * β p.1 *
                ((∫ ω, r p.1 ω * r p.1 ω ∂μ) * α ^ ({p.1, p.1, p.2, p.1} : Finset ι).card) +
              β p.1 * β p.2 * β p.1 * β p.1 *
                ((∫ ω, r p.1 ω * r p.2 ω ∂μ) * α ^ ({p.1, p.2, p.1, p.1} : Finset ι).card) +
              β p.2 * β p.1 * β p.1 * β p.1 *
                ((∫ ω, r p.2 ω * r p.1 ω ∂μ) * α ^ ({p.2, p.1, p.1, p.1} : Finset ι).card) +
              β p.1 * β p.1 * β p.2 * β p.2 *
                ((∫ ω, r p.1 ω * r p.1 ω ∂μ) * α ^ ({p.1, p.1, p.2, p.2} : Finset ι).card) +
              β p.1 * β p.2 * β p.1 * β p.2 *
                ((∫ ω, r p.1 ω * r p.2 ω ∂μ) * α ^ ({p.1, p.2, p.1, p.2} : Finset ι).card) +
              β p.1 * β p.2 * β p.2 * β p.1 *
                ((∫ ω, r p.1 ω * r p.2 ω ∂μ) * α ^ ({p.1, p.2, p.2, p.1} : Finset ι).card))) =
          (∑ p ∈ Finset.univ.offDiag, α ^ 2 * (β p.1 ^ 2 * β p.2 ^ 2 * ∫ ω, r p.1 ω ^ 2 ∂μ)) +
            (∑ p ∈ Finset.univ.offDiag,
              α ^ 2 * (2 * β p.1 ^ 3 * β p.2 * ∫ ω, r p.1 ω * r p.2 ω ∂μ)) +
            (∑ p ∈ Finset.univ.offDiag,
              α ^ 2 * (2 * β p.1 ^ 3 * β p.2 * ∫ ω, r p.1 ω ^ 2 ∂μ)) +
            ∑ p ∈ Finset.univ.offDiag,
              α ^ 2 * (2 * β p.1 ^ 2 * β p.2 ^ 2 * ∫ ω, r p.1 ω * r p.2 ω ∂μ) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      have hcomm : ∫ ω, r p.2 ω * r p.1 ω ∂μ = ∫ ω, r p.1 ω * r p.2 ω ∂μ := by
        congr 1; ext ω; ring
      have hsq : ∫ ω, r p.1 ω * r p.1 ω ∂μ = ∫ ω, r p.1 ω ^ 2 ∂μ := by
        congr 1; ext ω; ring
      rw [card_pair_four_aaab hne, card_pair_four_aaba hne, card_pair_four_abaa hne,
        card_pair_four_baaa hne, card_pair_four_aabb hne, card_pair_four_abab hne,
        card_pair_four_abba hne, hcomm, hsq]
      ring
    rw [hcongr, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have htri :
      (∑ t ∈ distinctTriples ι,
          (β t.1 * β t.1 * β t.2.1 * β t.2.2 *
              ((∫ ω, r t.1 ω * r t.1 ω ∂μ) * α ^ ({t.1, t.1, t.2.1, t.2.2} : Finset ι).card) +
            β t.1 * β t.2.1 * β t.1 * β t.2.2 *
              ((∫ ω, r t.1 ω * r t.2.1 ω ∂μ) * α ^ ({t.1, t.2.1, t.1, t.2.2} : Finset ι).card) +
            β t.1 * β t.2.1 * β t.2.2 * β t.1 *
              ((∫ ω, r t.1 ω * r t.2.1 ω ∂μ) * α ^ ({t.1, t.2.1, t.2.2, t.1} : Finset ι).card) +
            β t.2.1 * β t.1 * β t.1 * β t.2.2 *
              ((∫ ω, r t.2.1 ω * r t.1 ω ∂μ) * α ^ ({t.2.1, t.1, t.1, t.2.2} : Finset ι).card) +
            β t.2.1 * β t.1 * β t.2.2 * β t.1 *
              ((∫ ω, r t.2.1 ω * r t.1 ω ∂μ) * α ^ ({t.2.1, t.1, t.2.2, t.1} : Finset ι).card) +
            β t.2.1 * β t.2.2 * β t.1 * β t.1 *
              ((∫ ω, r t.2.1 ω * r t.2.2 ω ∂μ) * α ^ ({t.2.1, t.2.2, t.1, t.1} : Finset ι).card))) =
        α ^ 3 * ((∑ t ∈ distinctTriples ι,
            β t.1 * β t.2.1 * β t.2.2 ^ 2 * ∫ ω, r t.1 ω * r t.2.1 ω ∂μ) +
          (∑ t ∈ distinctTriples ι,
            β t.1 ^ 2 * β t.2.1 * β t.2.2 * ∫ ω, r t.1 ω ^ 2 ∂μ) +
          ∑ t ∈ distinctTriples ι,
            4 * β t.1 ^ 2 * β t.2.1 * β t.2.2 * ∫ ω, r t.1 ω * r t.2.1 ω ∂μ) := by
    have hcongr :
        (∑ t ∈ distinctTriples ι,
            (β t.1 * β t.1 * β t.2.1 * β t.2.2 *
                ((∫ ω, r t.1 ω * r t.1 ω ∂μ) * α ^ ({t.1, t.1, t.2.1, t.2.2} : Finset ι).card) +
              β t.1 * β t.2.1 * β t.1 * β t.2.2 *
                ((∫ ω, r t.1 ω * r t.2.1 ω ∂μ) * α ^ ({t.1, t.2.1, t.1, t.2.2} : Finset ι).card) +
              β t.1 * β t.2.1 * β t.2.2 * β t.1 *
                ((∫ ω, r t.1 ω * r t.2.1 ω ∂μ) * α ^ ({t.1, t.2.1, t.2.2, t.1} : Finset ι).card) +
              β t.2.1 * β t.1 * β t.1 * β t.2.2 *
                ((∫ ω, r t.2.1 ω * r t.1 ω ∂μ) * α ^ ({t.2.1, t.1, t.1, t.2.2} : Finset ι).card) +
              β t.2.1 * β t.1 * β t.2.2 * β t.1 *
                ((∫ ω, r t.2.1 ω * r t.1 ω ∂μ) * α ^ ({t.2.1, t.1, t.2.2, t.1} : Finset ι).card) +
              β t.2.1 * β t.2.2 * β t.1 * β t.1 *
                ((∫ ω, r t.2.1 ω * r t.2.2 ω ∂μ) *
                  α ^ ({t.2.1, t.2.2, t.1, t.1} : Finset ι).card))) =
          (∑ t ∈ distinctTriples ι,
              α ^ 3 * (β t.1 ^ 2 * β t.2.1 * β t.2.2 * ∫ ω, r t.1 ω ^ 2 ∂μ)) +
            (∑ t ∈ distinctTriples ι,
              α ^ 3 * (4 * β t.1 ^ 2 * β t.2.1 * β t.2.2 * ∫ ω, r t.1 ω * r t.2.1 ω ∂μ)) +
            ∑ t ∈ distinctTriples ι,
              α ^ 3 * (β t.2.1 * β t.2.2 * β t.1 ^ 2 * ∫ ω, r t.2.1 ω * r t.2.2 ω ∂μ) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rcases mem_distinctTriples.mp ht with ⟨h12, h13, h23⟩
      have hcard3 := card_triple_three h12 h13 h23
      have hc1 : ({t.1, t.1, t.2.1, t.2.2} : Finset ι) = {t.1, t.2.1, t.2.2} := by
        ext x; simp
      have hc2 : ({t.1, t.2.1, t.1, t.2.2} : Finset ι) = {t.1, t.2.1, t.2.2} := by
        ext x; simp; tauto
      have hc3 : ({t.1, t.2.1, t.2.2, t.1} : Finset ι) = {t.1, t.2.1, t.2.2} := by
        ext x; simp; tauto
      have hc4 : ({t.2.1, t.1, t.1, t.2.2} : Finset ι) = {t.1, t.2.1, t.2.2} := by
        ext x; simp; tauto
      have hc5 : ({t.2.1, t.1, t.2.2, t.1} : Finset ι) = {t.1, t.2.1, t.2.2} := by
        ext x; simp; tauto
      have hc6 : ({t.2.1, t.2.2, t.1, t.1} : Finset ι) = {t.1, t.2.1, t.2.2} := by
        ext x; simp; tauto
      have hcomm12 : ∫ ω, r t.2.1 ω * r t.1 ω ∂μ = ∫ ω, r t.1 ω * r t.2.1 ω ∂μ := by
        congr 1; ext ω; ring
      have hsq : ∫ ω, r t.1 ω * r t.1 ω ∂μ = ∫ ω, r t.1 ω ^ 2 ∂μ := by
        congr 1; ext ω; ring
      rw [hc1, hc2, hc3, hc4, hc5, hc6, hcard3, hcomm12, hsq]
      ring
    have hperm_last :
        (∑ t ∈ distinctTriples ι,
            α ^ 3 * (β t.2.1 * β t.2.2 * β t.1 ^ 2 * ∫ ω, r t.2.1 ω * r t.2.2 ω ∂μ)) =
          ∑ t ∈ distinctTriples ι,
            α ^ 3 * (β t.1 * β t.2.1 * β t.2.2 ^ 2 * ∫ ω, r t.1 ω * r t.2.1 ω ∂μ) := by
      rw [sum_distinctTriples_perm12
          (fun a b c ↦ α ^ 3 * (β b * β c * β a ^ 2 * ∫ ω, r b ω * r c ω ∂μ)),
        sum_distinctTriples_perm23
          (fun a b c ↦ α ^ 3 * (β a * β c * β b ^ 2 * ∫ ω, r a ω * r c ω ∂μ))]
    rw [hcongr, hperm_last, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hquad :
      (∑ q ∈ distinctQuadruples ι,
          β q.1 * β q.2.1 * β q.2.2.1 * β q.2.2.2 *
            ((∫ ω, r q.1 ω * r q.2.1 ω ∂μ) *
              α ^ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ι).card)) =
        α ^ 4 * ∑ q ∈ distinctQuadruples ι,
          β q.1 * β q.2.1 * β q.2.2.1 * β q.2.2.2 * ∫ ω, r q.1 ω * r q.2.1 ω ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rcases mem_distinctQuadruples.mp hq with ⟨h12, h13, h14, h23, h24, h34⟩
    rw [card_quad_four h12 h13 h14 h23 h24 h34]
    ring
  rw [hdiag, hoff, htri, hquad]

end Table1Results

end Papers.arxiv_2304_04249
