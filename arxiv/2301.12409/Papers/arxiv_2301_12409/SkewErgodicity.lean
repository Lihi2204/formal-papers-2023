module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wen Huang, Song Shao, and Xiangdong Ye,
"A counterexample on polynomial multiple convergence without commutativity",
arXiv:2301.12409 (staged post-referee revision; initial arXiv date 2023-01-29),
https://arxiv.org/abs/2301.12409. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2301_12409.ProductPartitions

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.MeasureTheory.Measure.MeasuredSets
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Ergodicity of the Skew-Product Transformation

Formalization of the ergodicity half of Proposition 2.1 in Huang, Shao, and
Ye (`arXiv:2301.12409`): for an irrational rotation `y ↦ y + α` on `𝕋` and a measurable cocycle
`f : 𝕋 → ℤ` satisfying the lattice local central limit theorem with `g = 2 f`, the skew-product
transformation `T(y, ω) = (y + α, σ^{g(y)} ω)` on `(𝕋 × Σ, m × ν)` is ergodic.

## Main declarations

- `Papers.arxiv_2301_12409.exists_product_union_symmDiff_lt`: outer approximation of any
  Borel subset of `𝕋 × Σ` by finite unions of product rectangles in
  `circleArcPartition M × symCylinder K`.
- `Papers.arxiv_2301_12409.ergodic_skewMap`: proof that
  `Ergodic (skewMap α (hf_meas.const_mul 2)) phaseMeas`.

## Source correspondence

`main.tex`:
- Proposition 2.1 (`\label{prop-zero}`, lines 384–435): `ergodic_skewMap`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology symmDiff

namespace Papers.arxiv_2301_12409

section ErgodicityOfSkewMap

private lemma integrable_finset_sum_of {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 := (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    convert h1 using 1
    ext a
    exact Finset.sum_insert hi

private lemma integral_finset_sum_eq {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsum : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [hsum, integral_add (hf i (Finset.mem_insert_self i s))
        (integrable_finset_sum_of s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma tendsto_finset_sum_of {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsum : (fun N : ℕ ↦ ∑ j ∈ insert i s, f j N) = fun N : ℕ ↦ f i N + ∑ j ∈ s, f j N := by
      ext N; exact Finset.sum_insert hi
    rw [hsum, Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Outer approximation of any measurable subset of `PhaseSpace` by a finite union of product
rectangles from `finpartitionProd (circleArcPartition M hM) (symCylinderPartition K)`. -/
lemma exists_product_union_symmDiff_lt {B : Set PhaseSpace} (hB : MeasurableSet B)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (M : ℕ) (hM : 3 ≤ M) (K : ℕ) (S : Finset (Set PhaseSpace)),
      S ⊆ (finpartitionProd (circleArcPartition M hM) (symCylinderPartition K)).parts ∧
      phaseMeas (B ∆ (⋃ C ∈ S, C)) < ε := by
  have hcov : ∃ D : Set (Set PhaseSpace), D.Countable ∧
      D ⊆ {E : Set PhaseSpace | IsProductRectUnion E} ∧ phaseMeas (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
      ((isProductRectUnion_iff Set.univ).mpr
        ⟨3, le_rfl, 0,
          (finpartitionProd (circleArcPartition 3 le_rfl) (symCylinderPartition 0)).parts,
          Finset.Subset.refl _, by
            simpa [Finset.sup_id_set_eq_sUnion] using
              (finpartitionProd (circleArcPartition 3 le_rfl)
                (symCylinderPartition 0)).sup_parts.symm⟩),
      by simp⟩
  obtain ⟨AB, hAB_rect, hAB⟩ :=
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing isSetRing_isProductRectUnion hcov
      generateFrom_isProductRectUnion_eq hB hε
  obtain ⟨M, hM, K, S, hS, rfl⟩ := (isProductRectUnion_iff AB).mp hAB_rect
  exact ⟨M, hM, K, S, hS, by rwa [symmDiff_comm]⟩

private lemma tendsto_cesaro_zero_of_tendsto_zero {u : ℕ → ℝ} (hu_nn : ∀ n, 0 ≤ u n)
    (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, u n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hu (ε / 2) (half_pos hε)
  let S₀ : ℝ := ∑ n ∈ Finset.range N₀, u n
  have hS₀_nn : 0 ≤ S₀ := Finset.sum_nonneg fun n _ ↦ hu_nn n
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * S₀ / ε + (N₀ : ℝ))
  refine ⟨max N₁ (N₀ + 1), fun N hN ↦ ?_⟩
  have hN0 : N₀ ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_lt : 2 * S₀ / ε < (N : ℝ) := by
    have : (N₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_left N₁ (N₀ + 1)).trans hN
    linarith [show (0 : ℝ) ≤ (N₀ : ℝ) from Nat.cast_nonneg N₀]
  have hdisj : Disjoint (Finset.range N₀) (Finset.Ico N₀ N) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
    omega
  have hunion_range : Finset.range N₀ ∪ Finset.Ico N₀ N = Finset.range N := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hsum_split : ∑ n ∈ Finset.range N, u n = S₀ + ∑ n ∈ Finset.Ico N₀ N, u n := by
    rw [← hunion_range, Finset.sum_union hdisj]
  have htail_le : ∑ n ∈ Finset.Ico N₀ N, u n ≤ ((N - N₀ : ℕ) : ℝ) * (ε / 2) := by
    calc ∑ n ∈ Finset.Ico N₀ N, u n
        ≤ ∑ _n ∈ Finset.Ico N₀ N, (ε / 2) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have h := hN₀ n (Finset.mem_Ico.mp hn).1
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn n)] at h
          exact h.le
      _ = ((N - N₀ : ℕ) : ℝ) * (ε / 2) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have havg_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, u n :=
    mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun n _ ↦ hu_nn n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg havg_nn]
  have hS₀_div : (N : ℝ)⁻¹ * S₀ < ε / 2 := by
    rw [inv_mul_eq_div, div_lt_iff₀ hN_pos]
    have hmul := (div_lt_iff₀ hε).mp hN1_lt
    linarith
  have htail_div : (N : ℝ)⁻¹ * (((N - N₀ : ℕ) : ℝ) * (ε / 2)) ≤ ε / 2 := by
    have hleN : ((N - N₀ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N N₀
    calc (N : ℝ)⁻¹ * (((N - N₀ : ℕ) : ℝ) * (ε / 2))
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (ε / 2)) := by gcongr
      _ = ε / 2 := by rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  calc (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, u n
      = (N : ℝ)⁻¹ * S₀ + (N : ℝ)⁻¹ * ∑ n ∈ Finset.Ico N₀ N, u n := by rw [hsum_split, mul_add]
    _ ≤ (N : ℝ)⁻¹ * S₀ + (N : ℝ)⁻¹ * (((N - N₀ : ℕ) : ℝ) * (ε / 2)) := by gcongr
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hS₀_div htail_div
    _ = ε := add_halves ε

private lemma tendsto_cesaro_circle_inter (α : Circle) (hα : addOrderOf α = 0)
    {A₁ A₂ : Set Circle} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) :
    Tendsto (fun N : ℕ ↦
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, circleMeas.real (A₁ ∩ (· + n • α) ⁻¹' A₂))
      atTop (𝓝 (circleMeas.real A₁ * circleMeas.real A₂)) := by
  have hvol : (volume : Measure Circle) = circleMeas := by
    rw [circleMeas_def, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have herg : Ergodic (· + α) circleMeas := hvol ▸ AddCircle.ergodic_add_right.mpr hα
  have hintA₂ : Integrable (A₂.indicator (1 : Circle → ℝ)) circleMeas :=
    (integrable_const (1 : ℝ)).indicator hA₂
  have hae : ∀ᵐ y ∂circleMeas,
      Tendsto (fun N : ℕ ↦
        A₁.indicator (1 : Circle → ℝ) y *
          birkhoffAverage ℝ (· + α) (A₂.indicator (1 : Circle → ℝ)) N y)
        atTop (𝓝 (A₁.indicator (1 : Circle → ℝ) y * circleMeas.real A₂)) := by
    filter_upwards [herg.ae_tendsto_birkhoffAverage_integral hintA₂] with y hy
    rw [integral_indicator_one hA₂] at hy
    exact tendsto_const_nhds.mul hy
  have hmeas : ∀ N : ℕ, AEStronglyMeasurable
      (fun y : Circle ↦
        A₁.indicator (1 : Circle → ℝ) y *
          birkhoffAverage ℝ (· + α) (A₂.indicator (1 : Circle → ℝ)) N y)
      circleMeas := by
    intro N
    refine ((measurable_const.indicator hA₁).mul ?_).aestronglyMeasurable
    unfold birkhoffAverage birkhoffSum
    simp only [smul_eq_mul]
    refine measurable_const.mul (Finset.measurable_sum _ fun n _ ↦ ?_)
    exact (measurable_const.indicator hA₂).comp ((measurable_id.add measurable_const).iterate n)
  have hbound : ∀ N : ℕ, ∀ᵐ y ∂circleMeas,
      ‖A₁.indicator (1 : Circle → ℝ) y *
        birkhoffAverage ℝ (· + α) (A₂.indicator (1 : Circle → ℝ)) N y‖ ≤ 1 := by
    intro N
    refine Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |A₁.indicator (1 : Circle → ℝ) y| ≤ 1 := by
      by_cases hy : y ∈ A₁ <;> simp [hy]
    have h2 : |birkhoffAverage ℝ (· + α) (A₂.indicator (1 : Circle → ℝ)) N y| ≤ 1 := by
      rcases eq_or_ne N 0 with rfl | hN0
      · simp [birkhoffAverage]
      · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
        have hpt1 (x : Circle) : |A₂.indicator (1 : Circle → ℝ) x| ≤ 1 := by
          by_cases hx : x ∈ A₂ <;> simp [hx]
        unfold birkhoffAverage birkhoffSum
        simp only [smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
        calc (N : ℝ)⁻¹ *
              |∑ n ∈ Finset.range N, A₂.indicator (1 : Circle → ℝ) (((· + α)^[n]) y)|
            ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
                |A₂.indicator (1 : Circle → ℝ) (((· + α)^[n]) y)| := by
              gcongr; exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.range N, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hpt1 _)
                (inv_nonneg.mpr hN_pos.le)
          _ = 1 := by simp [inv_mul_cancel₀ hN_pos.ne']
    nlinarith [abs_nonneg (A₁.indicator (1 : Circle → ℝ) y),
      abs_nonneg (birkhoffAverage ℝ (· + α) (A₂.indicator (1 : Circle → ℝ)) N y)]
  have hint_lim := tendsto_integral_of_dominated_convergence (fun _ : Circle ↦ (1 : ℝ))
    hmeas (integrable_const (1 : ℝ)) hbound hae
  have hrhs :
      ∫ y : Circle, A₁.indicator (1 : Circle → ℝ) y * circleMeas.real A₂ ∂circleMeas =
        circleMeas.real A₁ * circleMeas.real A₂ := by
    rw [integral_mul_const, integral_indicator_one hA₁]
  rw [hrhs] at hint_lim
  refine hint_lim.congr fun N ↦ ?_
  have hiter : ∀ (n : ℕ) (y : Circle), ((· + α) : Circle → Circle)^[n] y = y + n • α := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply, ih, succ_nsmul, add_assoc, add_comm α]
  have heq_fn : (fun y : Circle ↦
      A₁.indicator (1 : Circle → ℝ) y *
        birkhoffAverage ℝ (· + α) (A₂.indicator (1 : Circle → ℝ)) N y) =
      fun y : Circle ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        (A₁ ∩ (· + n • α) ⁻¹' A₂).indicator (1 : Circle → ℝ) y := by
    ext y
    unfold birkhoffAverage birkhoffSum
    simp only [smul_eq_mul]
    rw [← mul_assoc, mul_comm (A₁.indicator (1 : Circle → ℝ) y), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hiter n y]
    by_cases hy1 : y ∈ A₁ <;> by_cases hy2 : y + n • α ∈ A₂ <;> simp [hy1, hy2]
  rw [heq_fn, integral_const_mul, integral_finset_sum_eq]
  · congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact integral_indicator_one (hA₁.inter (hA₂.preimage (measurable_id.add measurable_const)))
  · intro n _
    exact (integrable_const (1 : ℝ)).indicator
      (hA₁.inter (hA₂.preimage (measurable_id.add measurable_const)))

private lemma cesaro_rect_term_ge (α : Circle) {f : Circle → ℤ} (hf_meas : Measurable f)
    {A₁ A₂ : Set Circle} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    {K : ℕ} (s₁ s₂ : Set.Icc (-(K : ℤ)) K → Fin 2) (n : ℕ) :
    (circleMeas.real (A₁ ∩ (· + n • α) ⁻¹' A₂) -
        circleMeas.real {y : Circle | |2 * birkhoffSum (· + α) f n y| ≤ (K + K : ℤ)}) *
      (shiftMeas.real (symCylinder K s₁) * shiftMeas.real (symCylinder K s₂)) ≤
    phaseMeas.real ((A₁ ×ˢ symCylinder K s₁) ∩
      ((skewMap α (hf_meas.const_mul 2))^[n]) ⁻¹' (A₂ ×ˢ symCylinder K s₂)) := by
  let hg : Measurable (fun y ↦ 2 * f y) := hf_meas.const_mul 2
  let T := skewMap α hg
  let B₁ := symCylinder K s₁
  let B₂ := symCylinder K s₂
  let W := {y : Circle | |2 * birkhoffSum (· + α) f n y| ≤ (K + K : ℤ)}
  have hB₁_meas : MeasurableSet B₁ := measurableSet_symCylinder K s₁
  have hB₂_meas : MeasurableSet B₂ := measurableSet_symCylinder K s₂
  have hW_meas : MeasurableSet W := by
    have hbs : Measurable (fun y : Circle ↦ 2 * birkhoffSum (· + α) f n y) := by
      unfold birkhoffSum
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        hf_meas.comp ((measurable_id.add measurable_const).iterate i))
    exact (measurableSet_Iic (a := (K + K : ℤ))).preimage
      ((Measurable.of_discrete (f := abs)).comp hbs)
  have hT_meas : Measurable (T^[n] : PhaseSpace → PhaseSpace) := T.measurable.iterate n
  have hrect_meas : MeasurableSet ((A₁ ×ˢ B₁) ∩ T^[n] ⁻¹' (A₂ ×ˢ B₂)) :=
    (hA₁.prod hB₁_meas).inter ((hA₂.prod hB₂_meas).preimage hT_meas)
  have hprod_eq : phaseMeas ((A₁ ×ˢ B₁) ∩ T^[n] ⁻¹' (A₂ ×ˢ B₂)) =
      ∫⁻ y : Circle, shiftMeas (Prod.mk y ⁻¹' ((A₁ ×ˢ B₁) ∩ T^[n] ⁻¹' (A₂ ×ˢ B₂)))
        ∂circleMeas := by
    rw [phaseMeas_def, Measure.prod_apply hrect_meas]
  have hgood_meas : MeasurableSet ((A₁ ∩ (· + n • α) ⁻¹' A₂) \ W) :=
    (hA₁.inter (hA₂.preimage (measurable_id.add measurable_const))).diff hW_meas
  have hfib_ge : ∀ y : Circle,
      ((A₁ ∩ (· + n • α) ⁻¹' A₂) \ W).indicator (fun _ ↦ shiftMeas B₁ * shiftMeas B₂) y ≤
        shiftMeas (Prod.mk y ⁻¹' ((A₁ ×ˢ B₁) ∩ T^[n] ⁻¹' (A₂ ×ˢ B₂))) := by
    intro y
    by_cases hy : y ∈ (A₁ ∩ (· + n • α) ⁻¹' A₂) \ W
    · rw [Set.indicator_of_mem hy]
      rcases hy with ⟨⟨hyA₁, hyA₂⟩, hyW⟩
      have hgt : (K + K : ℤ) < |birkhoffSum (· + α) (fun z ↦ 2 * f z) n y| := by
        have h2 : birkhoffSum (· + α) (fun z ↦ 2 * f z) n y =
            2 * birkhoffSum (· + α) f n y := by
          simp [birkhoffSum, Finset.mul_sum]
        rw [h2]
        exact not_le.mp hyW
      have hpre_eq : Prod.mk y ⁻¹' ((A₁ ×ˢ B₁) ∩ T^[n] ⁻¹' (A₂ ×ˢ B₂)) =
          B₁ ∩ (shiftPow (birkhoffSum (· + α) (fun z ↦ 2 * f z) n y)) ⁻¹' B₂ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, T, skewMap_iterate_apply]
        exact ⟨fun ⟨⟨_, hω1⟩, _, hω2⟩ ↦ ⟨hω1, hω2⟩,
          fun ⟨hω1, hω2⟩ ↦ ⟨⟨hyA₁, hω1⟩, ⟨hyA₂, hω2⟩⟩⟩
      rw [hpre_eq, Set.inter_comm,
        shiftMeas_shiftPow_preimage_symCylinder_inter s₁ s₂ (by omega)]
    · rw [Set.indicator_of_notMem hy]
      exact zero_le
  have hlint_ge : circleMeas ((A₁ ∩ (· + n • α) ⁻¹' A₂) \ W) * (shiftMeas B₁ * shiftMeas B₂) ≤
      phaseMeas ((A₁ ×ˢ B₁) ∩ T^[n] ⁻¹' (A₂ ×ˢ B₂)) := by
    rw [hprod_eq, mul_comm, ← lintegral_indicator_const hgood_meas]
    exact lintegral_mono hfib_ge
  have hreal_ge : circleMeas.real ((A₁ ∩ (· + n • α) ⁻¹' A₂) \ W) *
      (shiftMeas.real B₁ * shiftMeas.real B₂) ≤
      phaseMeas.real ((A₁ ×ˢ B₁) ∩ T^[n] ⁻¹' (A₂ ×ˢ B₂)) := by
    have htoReal := ENNReal.toReal_mono (measure_ne_top phaseMeas _) hlint_ge
    simpa [Measure.real, ENNReal.toReal_mul] using htoReal
  have hsdiff_ge : circleMeas.real (A₁ ∩ (· + n • α) ⁻¹' A₂) - circleMeas.real W ≤
      circleMeas.real ((A₁ ∩ (· + n • α) ⁻¹' A₂) \ W) := by
    have hsub : A₁ ∩ (· + n • α) ⁻¹' A₂ ⊆ ((A₁ ∩ (· + n • α) ⁻¹' A₂) \ W) ∪ W :=
      fun x hx ↦ by by_cases hxW : x ∈ W <;> [exact Or.inr hxW; exact Or.inl ⟨hx, hxW⟩]
    have hunion := (measureReal_mono (μ := circleMeas) hsub).trans (measureReal_union_le _ _)
    linarith
  exact (mul_le_mul_of_nonneg_right hsdiff_ge
    (mul_nonneg measureReal_nonneg measureReal_nonneg)).trans hreal_ge

/-- **Proposition 2.1 (`\label{prop-zero}`, ergodicity)**: for any irrational rotation `y ↦ y + α`
(`addOrderOf α = 0`) and any measurable cocycle `f : 𝕋 → ℤ` satisfying the lattice local central
limit theorem with variance `v > 0`, the skew-product transformation
`T(y, ω) = (y + α, σ^{2 f(y)} ω)` on `(𝕋 × Σ, m × ν)` is ergodic. -/
theorem ergodic_skewMap (α : Circle) (hα : addOrderOf α = 0)
    {f : Circle → ℤ} (hf_meas : Measurable f) {v : ℝ}
    (hCLT : SatisfiesLatticeLocalCLTWith circleMeas (fun n y ↦ birkhoffSum (· + α) f n y) v) :
    Ergodic (skewMap α (hf_meas.const_mul 2)) phaseMeas := by
  let hg : Measurable (fun y ↦ 2 * f y) := hf_meas.const_mul 2
  let T := skewMap α hg
  have hT_mp : MeasurePreserving T phaseMeas phaseMeas := measurePreserving_skewMap α hg
  refine Ergodic.of_preimage_eq hT_mp fun E hE_meas hE_inv ↦ ?_
  have hprod_zero : phaseMeas.real E * phaseMeas.real Eᶜ = 0 := by
    refine le_antisymm ?_ (mul_nonneg measureReal_nonneg measureReal_nonneg)
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rw [zero_add]
    let δ : ℝ := min (ε / 8) 1
    have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
    obtain ⟨M, hM, K, S₁, hS₁, hE_approx⟩ :=
      exists_product_union_symmDiff_lt hE_meas (ENNReal.ofReal_pos.mpr hδ)
    let P := finpartitionProd (circleArcPartition M hM) (symCylinderPartition K)
    let S₂ := P.parts \ S₁
    let U₁ : Set PhaseSpace := ⋃ C ∈ S₁, C
    let U₂ : Set PhaseSpace := ⋃ C ∈ S₂, C
    have hP_meas : ∀ C ∈ P.parts, MeasurableSet C := fun _ ↦
      measurableSet_of_mem_finpartitionProd (fun _ ↦ measurableSet_of_mem_circleArcPartition hM)
        (fun _ ↦ measurableSet_of_mem_symCylinderPartition K)
    have hU₂_compl : U₂ = U₁ᶜ := by
      ext x
      have hx_univ : x ∈ P.parts.sup id := by rw [P.sup_parts]; exact Set.mem_univ x
      rw [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion] at hx_univ
      obtain ⟨C₀, hC₀P, hxC₀⟩ := hx_univ
      simp only [U₁, U₂, S₂, Set.mem_iUnion, exists_prop, Finset.mem_sdiff, Set.mem_compl_iff]
      refine ⟨?_, fun hnot ↦ ⟨C₀, ⟨hC₀P, fun hC₀S₁ ↦ hnot ⟨C₀, hC₀S₁, hxC₀⟩⟩, hxC₀⟩⟩
      rintro ⟨C, ⟨hCP, hCS₁⟩, hxC⟩ ⟨D, hDS₁, hxD⟩
      have hCD : C = D := by
        by_contra hne
        exact Set.disjoint_left.mp (P.disjoint hCP (hS₁ hDS₁) hne) hxC hxD
      exact hCS₁ (hCD ▸ hDS₁)
    have hE_sd : phaseMeas.real (E ∆ U₁) < δ := ENNReal.toReal_lt_of_lt_ofReal hE_approx
    have hEc_sd : phaseMeas.real (Eᶜ ∆ U₂) < δ := by
      rw [hU₂_compl, compl_symmDiff_compl]
      exact hE_sd
    have hdisj_rect : ∀ n : ℕ,
        ∑ C₁ ∈ S₁, ∑ C₂ ∈ S₂, phaseMeas.real (C₁ ∩ T^[n] ⁻¹' C₂) =
          phaseMeas.real (U₁ ∩ T^[n] ⁻¹' U₂) := by
      intro n
      have hU_eq : U₁ ∩ T^[n] ⁻¹' U₂ =
          ⋃ p ∈ S₁ ×ˢ S₂, (p.1 ∩ T^[n] ⁻¹' p.2) := by
        ext x
        simp only [U₁, U₂, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, exists_prop,
          Finset.mem_product]
        exact ⟨fun ⟨⟨C₁, h1, hx1⟩, ⟨C₂, h2, hx2⟩⟩ ↦ ⟨(C₁, C₂), ⟨h1, h2⟩, hx1, hx2⟩,
          fun ⟨⟨C₁, C₂⟩, ⟨h1, h2⟩, hx1, hx2⟩ ↦ ⟨⟨C₁, h1, hx1⟩, ⟨C₂, h2, hx2⟩⟩⟩
      rw [hU_eq, measureReal_biUnion_finset, Finset.sum_product]
      · intro p hp q hq hpq
        rw [Finset.mem_coe, Finset.mem_product] at hp hq
        change Disjoint (p.1 ∩ T^[n] ⁻¹' p.2) (q.1 ∩ T^[n] ⁻¹' q.2)
        rw [Set.disjoint_left]
        intro x hx1 hx2
        rcases eq_or_ne p.1 q.1 with h1 | h1
        · have h2 : p.2 ≠ q.2 := fun h2 ↦ hpq (Prod.ext h1 h2)
          exact Set.disjoint_left.mp (P.disjoint (Finset.mem_sdiff.mp hp.2).1
            (Finset.mem_sdiff.mp hq.2).1 h2) hx1.2 hx2.2
        · exact Set.disjoint_left.mp (P.disjoint (hS₁ hp.1) (hS₁ hq.1) h1) hx1.1 hx2.1
      · intro p hp
        rw [Finset.mem_product] at hp
        exact (hP_meas p.1 (hS₁ hp.1)).inter
          ((hP_meas p.2 (Finset.mem_sdiff.mp hp.2).1).preimage (T.measurable.iterate n))
    have hTn_inv_all : ∀ m : ℕ, T^[m] ⁻¹' E = E := by
      intro m
      induction m with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ', Set.preimage_comp, hE_inv, ih]
    have hU_small : ∀ n : ℕ, phaseMeas.real (U₁ ∩ T^[n] ⁻¹' U₂) ≤ 2 * δ := by
      intro n
      have hTn_mp : MeasurePreserving (T^[n]) phaseMeas phaseMeas := hT_mp.iterate n
      have hsub : U₁ ∩ T^[n] ⁻¹' U₂ ⊆ (E ∆ U₁) ∪ T^[n] ⁻¹' (Eᶜ ∆ U₂) := by
        intro x ⟨hxU₁, hxU₂⟩
        by_cases hxE : x ∈ E
        · refine Or.inr ?_
          rw [Set.mem_preimage, Set.mem_symmDiff]
          refine Or.inr ⟨hxU₂, ?_⟩
          have hxTn : x ∈ T^[n] ⁻¹' E := by rwa [hTn_inv_all n]
          simpa using hxTn
        · exact Or.inl (Set.mem_symmDiff.mpr (Or.inr ⟨hxU₁, hxE⟩))
      have hmeas_sd1 : MeasurableSet (E ∆ U₁) :=
        hE_meas.symmDiff (Finset.measurableSet_biUnion S₁ fun C hC ↦ hP_meas C (hS₁ hC))
      have hmeas_sd2 : MeasurableSet (Eᶜ ∆ U₂) :=
        hE_meas.compl.symmDiff
          (Finset.measurableSet_biUnion S₂ fun C hC ↦ hP_meas C (Finset.mem_sdiff.mp hC).1)
      calc phaseMeas.real (U₁ ∩ T^[n] ⁻¹' U₂)
          ≤ phaseMeas.real ((E ∆ U₁) ∪ T^[n] ⁻¹' (Eᶜ ∆ U₂)) :=
            measureReal_mono (μ := phaseMeas) hsub
        _ ≤ phaseMeas.real (E ∆ U₁) + phaseMeas.real (T^[n] ⁻¹' (Eᶜ ∆ U₂)) :=
            measureReal_union_le _ _
        _ = phaseMeas.real (E ∆ U₁) + phaseMeas.real (Eᶜ ∆ U₂) := by
            rw [hTn_mp.measureReal_preimage hmeas_sd2.nullMeasurableSet]
        _ ≤ 2 * δ := by linarith
    have hrect_lim : ∀ C₁ ∈ S₁, ∀ C₂ ∈ S₂,
        ∃ b : ℕ → ℝ, (∀ n : ℕ, b n ≤ phaseMeas.real (C₁ ∩ T^[n] ⁻¹' C₂)) ∧
          Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, b n)
            atTop (𝓝 (phaseMeas.real C₁ * phaseMeas.real C₂)) := by
      intro C₁ hC₁ C₂ hC₂
      obtain ⟨A₁, hA₁P, B₁, hB₁P, rfl⟩ := mem_parts_finpartitionProd_iff.mp (hS₁ hC₁)
      obtain ⟨A₂, hA₂P, B₂, hB₂P, rfl⟩ :=
        mem_parts_finpartitionProd_iff.mp (Finset.mem_sdiff.mp hC₂).1
      obtain ⟨s₁, rfl⟩ := exists_symCylinder_of_mem_parts K hB₁P
      obtain ⟨s₂, rfl⟩ := exists_symCylinder_of_mem_parts K hB₂P
      have hA₁_m : MeasurableSet A₁ := measurableSet_of_mem_circleArcPartition hM hA₁P
      have hA₂_m : MeasurableSet A₂ := measurableSet_of_mem_circleArcPartition hM hA₂P
      let cB : ℝ := shiftMeas.real (symCylinder K s₁) * shiftMeas.real (symCylinder K s₂)
      refine ⟨fun n ↦ (circleMeas.real (A₁ ∩ (· + n • α) ⁻¹' A₂) -
          circleMeas.real {y : Circle | |2 * birkhoffSum (· + α) f n y| ≤ (K + K : ℤ)}) * cB,
        fun n ↦ cesaro_rect_term_ge α hf_meas hA₁_m hA₂_m s₁ s₂ n, ?_⟩
      have hcirc := tendsto_cesaro_circle_inter α hα hA₁_m hA₂_m
      have hw := tendsto_cesaro_zero_of_tendsto_zero (fun _ ↦ measureReal_nonneg)
        (tendsto_measureReal_abs_two_mul_le_zero hCLT (K + K))
      have hprod_vol : phaseMeas.real (A₁ ×ˢ symCylinder K s₁) *
          phaseMeas.real (A₂ ×ˢ symCylinder K s₂) =
          (circleMeas.real A₁ * circleMeas.real A₂ - 0) * cB := by
        simp only [phaseMeas_def, Measure.real, Measure.prod_prod, ENNReal.toReal_mul, cB,
          sub_zero]
        ring
      rw [hprod_vol]
      refine ((hcirc.sub hw).mul_const cB).congr fun N ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib (G := ℝ), mul_assoc, Finset.sum_mul]
      exact congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun n _ ↦ by push_cast; rfl)
    choose b hb_le hb_tendsto using fun p : {C // C ∈ S₁} × {C // C ∈ S₂} ↦
      hrect_lim p.1.1 p.1.2 p.2.1 p.2.2
    have hsum_tendsto : Tendsto (fun N : ℕ ↦
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
          ∑ p : {C // C ∈ S₁} × {C // C ∈ S₂}, b p n)
        atTop (𝓝 (phaseMeas.real U₁ * phaseMeas.real U₂)) := by
      have hswap : (fun N : ℕ ↦
          (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
            ∑ p : {C // C ∈ S₁} × {C // C ∈ S₂}, b p n) =
          fun N : ℕ ↦ ∑ p : {C // C ∈ S₁} × {C // C ∈ S₂},
            ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, b p n) := by
        ext N
        rw [Finset.sum_comm, Finset.mul_sum]
      rw [hswap]
      have hlim_eq : phaseMeas.real U₁ * phaseMeas.real U₂ =
          ∑ p : {C // C ∈ S₁} × {C // C ∈ S₂},
            phaseMeas.real p.1.1 * phaseMeas.real p.2.1 := by
        have hU₁_vol : phaseMeas.real U₁ = ∑ C₁ ∈ S₁, phaseMeas.real C₁ :=
          measureReal_biUnion_finset (fun C₁ hC₁ C₂ hC₂ hne ↦
            P.disjoint (hS₁ hC₁) (hS₁ hC₂) hne) (fun C hC ↦ hP_meas C (hS₁ hC))
        have hU₂_vol : phaseMeas.real U₂ = ∑ C₂ ∈ S₂, phaseMeas.real C₂ :=
          measureReal_biUnion_finset (fun C₁ hC₁ C₂ hC₂ hne ↦
            P.disjoint (Finset.mem_sdiff.mp hC₁).1 (Finset.mem_sdiff.mp hC₂).1 hne)
            (fun C hC ↦ hP_meas C (Finset.mem_sdiff.mp hC).1)
        rw [hU₁_vol, hU₂_vol, Finset.sum_mul_sum,
          ← Finset.sum_coe_sort S₁ (fun C₁ ↦ ∑ C₂ ∈ S₂, phaseMeas.real C₁ * phaseMeas.real C₂)]
        simp_rw [← Finset.sum_coe_sort S₂ (fun C₂ ↦ phaseMeas.real _ * phaseMeas.real C₂)]
        rw [Fintype.sum_prod_type]
      rw [hlim_eq]
      exact tendsto_finset_sum_of Finset.univ fun p _ ↦ hb_tendsto p
    have hsum_le_2δ : ∀ N : ℕ, 1 ≤ N →
        ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
          ∑ p : {C // C ∈ S₁} × {C // C ∈ S₂}, b p n) ≤ 2 * δ := by
      intro N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
      calc (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
            ∑ p : {C // C ∈ S₁} × {C // C ∈ S₂}, b p n
          ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
              ∑ p : {C // C ∈ S₁} × {C // C ∈ S₂},
                phaseMeas.real (p.1.1 ∩ T^[n] ⁻¹' p.2.1) := by
            gcongr with n _ p _
            exact hb_le p n
        _ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, phaseMeas.real (U₁ ∩ T^[n] ⁻¹' U₂) := by
            congr 1
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Fintype.sum_prod_type,
              Finset.sum_coe_sort S₁ (fun C₁ ↦ ∑ C₂ : S₂, phaseMeas.real (C₁ ∩ T^[n] ⁻¹' C₂.1))]
            have hinner_coe :
                ∑ C₁ ∈ S₁, ∑ C₂ : S₂, phaseMeas.real (C₁ ∩ T^[n] ⁻¹' C₂.1) =
                  ∑ C₁ ∈ S₁, ∑ C₂ ∈ S₂, phaseMeas.real (C₁ ∩ T^[n] ⁻¹' C₂) :=
              Finset.sum_congr rfl fun C₁ _ ↦
                Finset.sum_coe_sort S₂ (fun C₂ ↦ phaseMeas.real (C₁ ∩ T^[n] ⁻¹' C₂))
            rw [hinner_coe]
            exact hdisj_rect n
        _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.range N, (2 * δ) := by
            gcongr with n _
            exact hU_small n
        _ = 2 * δ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hN_pos.ne', one_mul]
    have hU_prod_le : phaseMeas.real U₁ * phaseMeas.real U₂ ≤ 2 * δ :=
      le_of_tendsto' (hsum_tendsto.comp (tendsto_add_atTop_nat 1)) fun N ↦
        hsum_le_2δ (N + 1) (Nat.le_add_left 1 N)
    have hE_diff : phaseMeas.real E ≤ phaseMeas.real U₁ + δ := by
      have h1 : E ⊆ U₁ ∪ (E ∆ U₁) := fun x hx ↦ by
        by_cases hxU : x ∈ U₁
        · exact Or.inl hxU
        · exact Or.inr (Set.mem_symmDiff.mpr (Or.inl ⟨hx, hxU⟩))
      have h2 := (measureReal_mono (μ := phaseMeas) h1).trans (measureReal_union_le _ _)
      linarith
    have hEc_diff : phaseMeas.real Eᶜ ≤ phaseMeas.real U₂ + δ := by
      have h1 : Eᶜ ⊆ U₂ ∪ (Eᶜ ∆ U₂) := fun x hx ↦ by
        by_cases hxU : x ∈ U₂
        · exact Or.inl hxU
        · exact Or.inr (Set.mem_symmDiff.mpr (Or.inl ⟨hx, hxU⟩))
      have h2 := (measureReal_mono (μ := phaseMeas) h1).trans (measureReal_union_le _ _)
      linarith
    have hU₁_le1 : phaseMeas.real U₁ ≤ 1 :=
      (measureReal_mono (μ := phaseMeas) (Set.subset_univ _)).trans_eq (by simp [Measure.real])
    have hU₂_le1 : phaseMeas.real U₂ ≤ 1 :=
      (measureReal_mono (μ := phaseMeas) (Set.subset_univ _)).trans_eq (by simp [Measure.real])
    have hδ_le1 : δ ≤ 1 := min_le_right _ _
    have hδ_le8 : δ ≤ ε / 8 := min_le_left _ _
    have hprod_lt : phaseMeas.real E * phaseMeas.real Eᶜ ≤ 5 * δ := by
      calc phaseMeas.real E * phaseMeas.real Eᶜ
          ≤ (phaseMeas.real U₁ + δ) * (phaseMeas.real U₂ + δ) :=
            mul_le_mul hE_diff hEc_diff measureReal_nonneg (by positivity)
        _ = phaseMeas.real U₁ * phaseMeas.real U₂ +
              δ * (phaseMeas.real U₁ + phaseMeas.real U₂ + δ) := by ring
        _ ≤ 2 * δ + δ * (1 + 1 + 1) := by nlinarith
        _ = 5 * δ := by ring
    linarith
  rcases mul_eq_zero.mp hprod_zero with hE0 | hEc0
  · rw [Filter.eventuallyEmptyOrUniv_iff]
    right
    rw [ae_iff]
    simpa only [Set.mem_compl_iff, not_not, Set.ofPred_mem_eq] using
      (measureReal_eq_zero_iff (measure_ne_top phaseMeas E)).mp hE0
  · rw [Filter.eventuallyEmptyOrUniv_iff]
    left
    rw [ae_iff]
    exact (measureReal_eq_zero_iff (measure_ne_top phaseMeas Eᶜ)).mp hEc0

end ErgodicityOfSkewMap

end Papers.arxiv_2301_12409
