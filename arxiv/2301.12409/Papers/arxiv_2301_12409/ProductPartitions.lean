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

public import Papers.arxiv_2301_12409.SkewProduct
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import TauCeti.Order.Partition.Finpartition

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Topology.Algebra.Order.Archimedean
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Product Partitions, Circle Arcs, and Birkhoff Range Growth

Supporting partitions, Birkhoff-sum range bounds, and inverse-entropy invariance for the
skew-product dynamical system `T(y, ω) = (y + α, σ^{g(y)} ω)` on `𝕋 × {0, 1}^ℤ` in Huang, Shao,
and Ye (`arXiv:2301.12409`).

## Main declarations

- `Papers.arxiv_2301_12409.ergodic_symm_iff`,
  `Papers.arxiv_2301_12409.kolmogorovSinaiEntropy_symm_eq`: ergodicity and Kolmogorov–Sinai
  entropy invariance under passing to the inverse `T.symm` of a measurable automorphism.
- `Papers.arxiv_2301_12409.birkhoffRangeCard`,
  `Papers.arxiv_2301_12409.ae_tendsto_birkhoffRangeCard_div_zero`,
  `Papers.arxiv_2301_12409.tendsto_integral_birkhoffRangeCard_div_zero`: sublinear growth of the
  number of distinct Birkhoff sums `a_N(y) = #{g_n(y) : 0 ≤ n < N}` almost everywhere and in `L¹`
  via Birkhoff's pointwise ergodic theorem and dominated convergence.
- `Papers.arxiv_2301_12409.finpartitionProd`,
  `Papers.arxiv_2301_12409.circleArcPartition`,
  `Papers.arxiv_2301_12409.symCylinderPartition`,
  `Papers.arxiv_2301_12409.IsProductRectUnion`: product partitions of `PhaseSpace` built from
  circle arc partitions and symmetric shift cylinders, generating the product Borel `σ`-algebra.

## Source correspondence

`main.tex`:
- Section 2.3 (lines 310–341): `ergodic_symm_iff`, `kolmogorovSinaiEntropy_symm_eq`.
- Proposition 2.1 (`\label{prop-zero}`, lines 438–472): `birkhoffRangeCard`,
  `ae_tendsto_birkhoffRangeCard_div_zero`, `tendsto_integral_birkhoffRangeCard_div_zero`,
  and product partition infrastructure for `kolmogorovSinaiEntropy_skewMap_eq_zero`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology symmDiff

namespace Papers.arxiv_2301_12409

section InverseEntropy

/-- Ergodicity of a measurable automorphism `T` is equivalent to ergodicity of `T.symm`. -/
theorem ergodic_symm_iff {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) : Ergodic T.symm μ ↔ Ergodic T μ := by
  let _ := hT
  exact Ergodic.symm_iff

private lemma dynamicalRefinement_symm_eq {X : Type*} [MeasurableSpace X]
    (P : Finpartition (Set.univ : Set X)) (T : X ≃ᵐ X) (k : ℕ) :
    P.dynamicalRefinement T.symm (k + 1) =
      (P.dynamicalRefinement T (k + 1)).preimage (T.symm^[k]) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hTcomp : (T : X → X) ∘ (T.symm : X → X)^[k + 1] = (T.symm : X → X)^[k] := by
      ext x
      rw [Function.comp_apply, Function.iterate_succ_apply', T.apply_symm_apply]
    rw [Finpartition.dynamicalRefinement_add P T.symm (k + 1) 1,
      Finpartition.dynamicalRefinement_one, ih]
    conv_rhs =>
      rw [Finpartition.dynamicalRefinement_succ, Finpartition.preimage_inf,
        ← Finpartition.preimage_comp (P.dynamicalRefinement T (k + 1)) T (T.symm^[k + 1]),
        hTcomp]
    exact inf_comm _ _

/-- A measure-preserving measurable automorphism `T` and its inverse `T.symm` have identical
Kolmogorov–Sinai metric entropy. -/
theorem kolmogorovSinaiEntropy_symm_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) :
    MeasureTheory.kolmogorovSinaiEntropy T.symm μ = MeasureTheory.kolmogorovSinaiEntropy T μ := by
  rw [kolmogorovSinaiEntropy_def, kolmogorovSinaiEntropy_def]
  congr 1 with P
  congr 1 with hP
  congr 1
  rw [dynamicalPartitionEntropy_def, dynamicalPartitionEntropy_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_Ici]
  refine exists_congr fun n ↦ and_congr_right fun hn ↦ iff_of_eq ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hmeas : ∀ A ∈ (P.dynamicalRefinement T (k + 1)).parts, MeasurableSet A := fun _ ↦
    P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable (k + 1)
  rw [dynamicalRefinement_symm_eq P T k,
    ((hT.symm T).iterate k).partitionEntropy_preimage hmeas]

end InverseEntropy

section BirkhoffRangeGrowth

/-- Number of distinct values `a_N(y) = #{g_n(y) : 0 ≤ n < N}` attained by the Birkhoff sums
`g_n(y) = birkhoffSum (· + α) g n y`. -/
@[expose] def birkhoffRangeCard (α : Circle) (g : Circle → ℤ) (N : ℕ) (y : Circle) : ℕ :=
  ((Finset.range N).image (fun n ↦ birkhoffSum (· + α) g n y)).card

@[simp, grind =]
lemma birkhoffRangeCard_apply (α : Circle) (g : Circle → ℤ) (N : ℕ) (y : Circle) :
    birkhoffRangeCard α g N y =
      ((Finset.range N).image (fun n ↦ birkhoffSum (· + α) g n y)).card := rfl

lemma measurable_birkhoffRangeCard (α : Circle) {g : Circle → ℤ} (hg : Measurable g)
    (N : ℕ) : Measurable (birkhoffRangeCard α g N) := by
  have hrot : Measurable (· + α : Circle → Circle) := measurable_id.add measurable_const
  have hsum : ∀ n : ℕ, Measurable (fun y : Circle ↦ birkhoffSum (· + α) g n y) := by
    intro n
    induction n with
    | zero =>
      simp only [birkhoffSum_zero]
      exact measurable_const
    | succ k ih =>
      simp only [birkhoffSum_succ', Pi.add_apply, Function.comp_apply]
      exact hg.add (ih.comp hrot)
  let Φ : (Fin N → ℤ) → ℕ := fun v ↦ (Finset.univ.image v).card
  have hcomp : birkhoffRangeCard α g N = Φ ∘ fun y (i : Fin N) ↦ birkhoffSum (· + α) g i.1 y := by
    ext y
    simp only [birkhoffRangeCard_apply, Function.comp_apply, Φ]
    congr 1
    ext z
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
    exact ⟨fun ⟨n, hn, hz⟩ ↦ ⟨⟨n, hn⟩, hz⟩, fun ⟨i, hz⟩ ↦ ⟨i.1, i.2, hz⟩⟩
  rw [hcomp]
  exact Measurable.of_discrete.comp (Measurable.of_eval fun i : Fin N ↦ hsum i.1)

/-- Almost everywhere sublinear growth `a_N(y) / N → 0` for `g = 2 f` when `α` has infinite
additive order and `f : 𝕋 → ℤ` is integrable with zero mean. -/
theorem ae_tendsto_birkhoffRangeCard_div_zero (α : Circle) (hα : addOrderOf α = 0)
    {f : Circle → ℤ} (_hf_meas : Measurable f)
    (hf_int : Integrable (fun y ↦ (f y : ℝ)) circleMeas)
    (hf_mean : ∫ y, (f y : ℝ) ∂circleMeas = 0) :
    ∀ᵐ y ∂circleMeas,
      Tendsto (fun N : ℕ ↦ (birkhoffRangeCard α (fun y ↦ 2 * f y) N y : ℝ) / (N : ℝ))
        atTop (𝓝 0) := by
  have hvol : (volume : Measure Circle) = circleMeas := by
    rw [circleMeas_def, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have herg : Ergodic (· + α) circleMeas := hvol ▸ AddCircle.ergodic_add_right.mpr hα
  filter_upwards [herg.ae_tendsto_birkhoffAverage_integral hf_int] with y hy
  rw [hf_mean] at hy
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / 8
  have hδ : 0 < δ := by positivity
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hy δ hδ
  let M : ℕ := max M₀ 1
  have hM_bound : ∀ n ≥ M, |((birkhoffSum (· + α) f n y : ℤ) : ℝ)| ≤ δ * (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right M₀ 1).trans hn)
    have havg := hM₀ n ((le_max_left M₀ 1).trans hn)
    rw [Real.dist_eq, sub_zero] at havg
    have hcast : ((birkhoffSum (· + α) f n y : ℤ) : ℝ) =
        (n : ℝ) * birkhoffAverage ℝ (· + α) (fun z ↦ (f z : ℝ)) n y := by
      change ((birkhoffSum (· + α) f n y : ℤ) : ℝ) =
        (n : ℝ) * ((n : ℝ)⁻¹ * birkhoffSum (· + α) (fun z ↦ (f z : ℝ)) n y)
      rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
      simp only [birkhoffSum, Int.cast_sum]
    rw [hcast, abs_mul, abs_of_pos hn_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right havg.le hn_pos.le
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((M + 1 : ℝ) / (ε / 2))
  refine ⟨max M N₁, fun N hN ↦ ?_⟩
  have hNM : M ≤ N := (le_max_left M N₁).trans hN
  have hNN₁ : N₁ ≤ N := (le_max_right M N₁).trans hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr ((le_max_right M₀ 1).trans hNM)
  let B : ℤ := Int.floor (2 * δ * (N : ℝ))
  have hB_nonneg : 0 ≤ B := Int.floor_nonneg.mpr (by positivity)
  let S₁ : Finset ℤ := (Finset.range M).image (fun n ↦ birkhoffSum (· + α) (fun z ↦ 2 * f z) n y)
  let S₂ : Finset ℤ := Finset.Icc (-B) B
  have hsub : (Finset.range N).image (fun n ↦ birkhoffSum (· + α) (fun z ↦ 2 * f z) n y) ⊆
      S₁ ∪ S₂ := by
    intro z hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_range] at hn
    rw [Finset.mem_union]
    rcases lt_or_ge n M with hnM | hnM
    · exact Or.inl (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hnM, rfl⟩)
    · right
      rw [Finset.mem_Icc]
      have h2f : birkhoffSum (· + α) (fun z ↦ 2 * f z) n y =
          2 * birkhoffSum (· + α) f n y := by
        simp only [birkhoffSum, Finset.mul_sum]
      have habs : ((|birkhoffSum (· + α) (fun z ↦ 2 * f z) n y| : ℤ) : ℝ) ≤
          2 * δ * (N : ℝ) := by
        rw [Int.cast_abs, h2f, Int.cast_mul, Int.cast_ofNat, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 2)]
        calc 2 * |((birkhoffSum (· + α) f n y : ℤ) : ℝ)|
            ≤ 2 * (δ * (n : ℝ)) := by gcongr; exact hM_bound n hnM
          _ ≤ 2 * (δ * (N : ℝ)) := by gcongr
          _ = 2 * δ * (N : ℝ) := by ring
      have hfloor : |birkhoffSum (· + α) (fun z ↦ 2 * f z) n y| ≤ B :=
        Int.le_floor.mpr habs
      exact abs_le.mp hfloor
  have hcard_le : (birkhoffRangeCard α (fun z ↦ 2 * f z) N y : ℝ) ≤
      (M : ℝ) + (2 * (B : ℝ) + 1) := by
    have h1 : birkhoffRangeCard α (fun z ↦ 2 * f z) N y ≤ S₁.card + S₂.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂)
    have hS₁ : S₁.card ≤ M := (Finset.card_image_le).trans_eq (Finset.card_range M)
    have hS₂ : S₂.card = (2 * B + 1).toNat := by
      simp only [S₂, Int.card_Icc]
      congr 1
      omega
    have h2 : (birkhoffRangeCard α (fun z ↦ 2 * f z) N y : ℤ) ≤ (M : ℤ) + (2 * B + 1) := by
      have h1z : (birkhoffRangeCard α (fun z ↦ 2 * f z) N y : ℤ) ≤ (S₁.card : ℤ) + (S₂.card : ℤ) :=
        by exact_mod_cast h1
      have hS₁z : (S₁.card : ℤ) ≤ (M : ℤ) := by exact_mod_cast hS₁
      have hS₂z : (S₂.card : ℤ) = 2 * B + 1 := by
        rw [hS₂, Int.toNat_of_nonneg (by omega)]
      linarith
    exact_mod_cast h2
  have hB_le : (B : ℝ) ≤ 2 * δ * (N : ℝ) := Int.floor_le (2 * δ * (N : ℝ))
  have hM_div : ((M : ℝ) + 1) / (N : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : (M : ℝ) + 1 < (N₁ : ℝ) * (ε / 2) := (div_lt_iff₀ (half_pos hε)).mp hN₁
    have h2 : (N₁ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hNN₁
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hN_pos.le)]
  calc (birkhoffRangeCard α (fun z ↦ 2 * f z) N y : ℝ) / (N : ℝ)
      ≤ ((M : ℝ) + (2 * (B : ℝ) + 1)) / (N : ℝ) :=
        div_le_div_of_nonneg_right hcard_le hN_pos.le
    _ ≤ ((M : ℝ) + 1) / (N : ℝ) + 4 * δ := by
        rw [div_le_iff₀ hN_pos]
        have hdiv : ((M : ℝ) + 1) / (N : ℝ) * (N : ℝ) = (M : ℝ) + 1 :=
          div_mul_cancel₀ _ hN_pos.ne'
        nlinarith
    _ < ε / 2 + ε / 2 := by
        have h4δ : 4 * δ = ε / 2 := by dsimp only [δ]; ring
        linarith
    _ = ε := add_halves ε

/-- `L¹` convergence `∫ a_N(y) / N dm(y) → 0` by dominated convergence. -/
theorem tendsto_integral_birkhoffRangeCard_div_zero (α : Circle) (hα : addOrderOf α = 0)
    {f : Circle → ℤ} (hf_meas : Measurable f)
    (hf_int : Integrable (fun y ↦ (f y : ℝ)) circleMeas)
    (hf_mean : ∫ y, (f y : ℝ) ∂circleMeas = 0) :
    Tendsto (fun N : ℕ ↦
      ∫ y, ((birkhoffRangeCard α (fun y ↦ 2 * f y) N y : ℝ) / (N : ℝ)) ∂circleMeas)
      atTop (𝓝 0) := by
  have hg_meas : Measurable (fun y ↦ 2 * f y) := hf_meas.const_mul 2
  have hbound : ∀ N : ℕ, ∀ᵐ y ∂circleMeas,
      ‖(birkhoffRangeCard α (fun y ↦ 2 * f y) N y : ℝ) / (N : ℝ)‖ ≤ (1 : ℝ) := by
    intro N
    refine Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [div_le_one (Nat.cast_pos.mpr hN)]
      have hcard : birkhoffRangeCard α (fun y ↦ 2 * f y) N y ≤ N :=
        Finset.card_image_le.trans_eq (Finset.card_range N)
      exact_mod_cast hcard
  simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun N ↦ ((measurable_from_top.comp
      (measurable_birkhoffRangeCard α hg_meas N)).div_const _).aestronglyMeasurable)
    (integrable_const (1 : ℝ)) hbound
    (ae_tendsto_birkhoffRangeCard_div_zero α hα hf_meas hf_int hf_mean)

end BirkhoffRangeGrowth

section ProductPartitions

private lemma supIndep_product_sets {X Y : Type*}
    (P : Finpartition (Set.univ : Set X)) (Q : Finpartition (Set.univ : Set Y)) :
    ((P.parts ×ˢ Q.parts).image fun ab ↦ ab.1 ×ˢ ab.2).SupIndep id := by
  refine Finset.supIndep_iff_pairwiseDisjoint.mpr fun s hs t ht hst ↦ ?_
  obtain ⟨⟨A₁, B₁⟩, h₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
  obtain ⟨⟨A₂, B₂⟩, h₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
  rw [Finset.mem_product] at h₁ h₂
  rcases ne_or_eq A₁ A₂ with hA | rfl
  · exact (P.disjoint h₁.1 h₂.1 hA).set_prod_left B₁ B₂
  · have hB : B₁ ≠ B₂ := fun hB ↦ hst (by rw [hB])
    exact (Q.disjoint h₁.2 h₂.2 hB).set_prod_right A₁ A₁

private lemma sup_product_sets {X Y : Type*}
    (P : Finpartition (Set.univ : Set X)) (Q : Finpartition (Set.univ : Set Y)) :
    (((P.parts ×ˢ Q.parts).image fun ab ↦ ab.1 ×ˢ ab.2).sup id) = Set.univ := by
  ext ⟨x, y⟩
  rw [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion]
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_product, Prod.exists,
    Set.mem_univ, iff_true]
  have hx : x ∈ P.parts.sup id := by rw [P.sup_parts]; exact Set.mem_univ x
  have hy : y ∈ Q.parts.sup id := by rw [Q.sup_parts]; exact Set.mem_univ y
  rw [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion] at hx hy
  obtain ⟨A, hA, hxA⟩ := hx
  obtain ⟨B, hB, hyB⟩ := hy
  exact ⟨A ×ˢ B, ⟨A, B, ⟨hA, hB⟩, rfl⟩, hxA, hyB⟩

/-- Product partition `P × Q` of `X × Y` formed by all products `A ×ˢ B` with `A ∈ P.parts`
and `B ∈ Q.parts`. -/
noncomputable def finpartitionProd {X Y : Type*}
    (P : Finpartition (Set.univ : Set X)) (Q : Finpartition (Set.univ : Set Y)) :
    Finpartition (Set.univ : Set (X × Y)) :=
  Finpartition.ofErase ((P.parts ×ˢ Q.parts).image fun ab ↦ ab.1 ×ˢ ab.2)
    (supIndep_product_sets P Q) (sup_product_sets P Q)

lemma parts_finpartitionProd {X Y : Type*}
    (P : Finpartition (Set.univ : Set X)) (Q : Finpartition (Set.univ : Set Y)) :
    (finpartitionProd P Q).parts = (P.parts ×ˢ Q.parts).image fun ab ↦ ab.1 ×ˢ ab.2 := by
  rw [finpartitionProd, Finpartition.ofErase_parts, Finset.erase_eq_of_notMem]
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  rintro ⟨A, B, ⟨hA, hB⟩, hAB⟩
  rcases Set.prod_eq_empty_iff.mp hAB with hA0 | hB0
  · exact P.ne_bot hA hA0
  · exact Q.ne_bot hB hB0

lemma mem_parts_finpartitionProd_iff {X Y : Type*}
    {P : Finpartition (Set.univ : Set X)} {Q : Finpartition (Set.univ : Set Y)}
    {C : Set (X × Y)} :
    C ∈ (finpartitionProd P Q).parts ↔ ∃ A ∈ P.parts, ∃ B ∈ Q.parts, A ×ˢ B = C := by
  rw [parts_finpartitionProd, Finset.mem_image]
  exact ⟨fun ⟨⟨A, B⟩, h, hAB⟩ ↦
      ⟨A, (Finset.mem_product.mp h).1, B, (Finset.mem_product.mp h).2, hAB⟩,
    fun ⟨A, hA, B, hB, hAB⟩ ↦ ⟨(A, B), Finset.mem_product.mpr ⟨hA, hB⟩, hAB⟩⟩

lemma measurableSet_of_mem_finpartitionProd {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {Q : Finpartition (Set.univ : Set Y)} (hQ : ∀ B ∈ Q.parts, MeasurableSet B)
    {C : Set (X × Y)} (hC : C ∈ (finpartitionProd P Q).parts) : MeasurableSet C := by
  obtain ⟨A, hA, B, hB, rfl⟩ := mem_parts_finpartitionProd_iff.mp hC
  exact (hP A hA).prod (hQ B hB)

lemma finpartitionProd_inf_finpartitionProd {X Y : Type*}
    (P₁ P₂ : Finpartition (Set.univ : Set X)) (Q₁ Q₂ : Finpartition (Set.univ : Set Y)) :
    finpartitionProd P₁ Q₁ ⊓ finpartitionProd P₂ Q₂ =
      finpartitionProd (P₁ ⊓ P₂) (Q₁ ⊓ Q₂) := by
  ext C
  simp only [Finpartition.parts_inf, Finset.mem_erase, Set.bot_eq_empty, Finset.mem_image,
    Finset.mem_product, Prod.exists, mem_parts_finpartitionProd_iff]
  constructor
  · rintro ⟨hC, _, _, ⟨⟨A₁, hA₁, B₁, hB₁, rfl⟩, ⟨A₂, hA₂, B₂, hB₂, rfl⟩⟩, rfl⟩
    rw [Set.prod_inter_prod] at hC ⊢
    refine ⟨A₁ ∩ A₂, ⟨?_, A₁, A₂, ⟨hA₁, hA₂⟩, rfl⟩, B₁ ∩ B₂, ⟨?_, B₁, B₂, ⟨hB₁, hB₂⟩, rfl⟩, rfl⟩
    · intro hA; exact hC (by rw [hA, Set.empty_prod])
    · intro hB; exact hC (by rw [hB, Set.prod_empty])
  · rintro ⟨A, ⟨hA, A₁, A₂, ⟨hA₁, hA₂⟩, rfl⟩, B, ⟨hB, B₁, B₂, ⟨hB₁, hB₂⟩, rfl⟩, rfl⟩
    rw [← Set.prod_inter_prod]
    refine ⟨?_, A₁ ×ˢ B₁, A₂ ×ˢ B₂, ⟨⟨A₁, hA₁, B₁, hB₁, rfl⟩, ⟨A₂, hA₂, B₂, hB₂, rfl⟩⟩, rfl⟩
    intro h0
    rw [Set.prod_inter_prod] at h0
    rcases Set.prod_eq_empty_iff.mp h0 with hA0 | hB0
    · exact hA hA0
    · exact hB hB0

lemma finpartitionProd_eq_inf {X Y : Type*}
    (P : Finpartition (Set.univ : Set X)) (Q : Finpartition (Set.univ : Set Y)) :
    finpartitionProd P Q = finpartitionProd P ⊤ ⊓ finpartitionProd ⊤ Q := by
  rw [finpartitionProd_inf_finpartitionProd, inf_top_eq, top_inf_eq]

lemma finpartitionProd_mono {X Y : Type*}
    {P₁ P₂ : Finpartition (Set.univ : Set X)} (hP : P₁ ≤ P₂)
    {Q₁ Q₂ : Finpartition (Set.univ : Set Y)} (hQ : Q₁ ≤ Q₂) :
    finpartitionProd P₁ Q₁ ≤ finpartitionProd P₂ Q₂ := by
  intro C hC
  obtain ⟨A₁, hA₁, B₁, hB₁, rfl⟩ := mem_parts_finpartitionProd_iff.mp hC
  obtain ⟨A₂, hA₂, hAA⟩ := hP hA₁
  obtain ⟨B₂, hB₂, hBB⟩ := hQ hB₁
  exact ⟨A₂ ×ˢ B₂, mem_parts_finpartitionProd_iff.mpr ⟨A₂, hA₂, B₂, hB₂, rfl⟩,
    Set.prod_mono hAA hBB⟩

lemma partitionEntropy_finpartitionProd_top {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure ν]
    (P : Finpartition (Set.univ : Set X)) :
    partitionEntropy (μ.prod ν) (finpartitionProd P (⊤ : Finpartition (Set.univ : Set Y))) =
      partitionEntropy μ P := by
  have huniv_ne : (Set.univ : Set Y) ≠ ⊥ := by
    intro h
    have hm : ν Set.univ = 0 := by rw [h, Set.bot_eq_empty, measure_empty]
    exact one_ne_zero ((measure_univ (μ := ν)).symm.trans hm)
  have hY : Nonempty Y := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact huniv_ne (Set.univ_eq_empty_iff.mpr h)
  let _ : Nonempty Y := hY
  have himg : (P.parts ×ˢ ({Set.univ} : Finset (Set Y))).image (fun ab ↦ ab.1 ×ˢ ab.2) =
      P.parts.image (fun A ↦ A ×ˢ (Set.univ : Set Y)) := by
    ext C
    simp
  rw [partitionEntropy_def, partitionEntropy_def, parts_finpartitionProd,
    Finpartition.parts_top huniv_ne, himg, Finset.sum_image]
  · refine Finset.sum_congr rfl fun A _ ↦ ?_
    congr 1
    simp [Measure.real, Measure.prod_prod]
  · intro A₁ _ A₂ _ h
    ext x
    have hx := Set.ext_iff.mp h (x, Classical.arbitrary Y)
    simpa using hx

lemma preimage_finpartitionProd_top_skewMap (α : Circle) {g : Circle → ℤ}
    (hg : Measurable g) (P : Finpartition (Set.univ : Set Circle)) :
    (finpartitionProd P (⊤ : Finpartition (Set.univ : Set ShiftSpace))).preimage (skewMap α hg) =
      finpartitionProd (P.preimage (· + α)) ⊤ := by
  ext C
  simp only [Finpartition.mem_parts_preimage_iff, mem_parts_finpartitionProd_iff,
    Finpartition.parts_top (Set.univ_nonempty.ne_empty : (Set.univ : Set ShiftSpace) ≠ ⊥),
    Finset.mem_singleton]
  constructor
  · rintro ⟨hC, W, ⟨A, hA, B, rfl, rfl⟩, rfl⟩
    have hpre : skewMap α hg ⁻¹' (A ×ˢ Set.univ) = ((· + α) ⁻¹' A) ×ˢ Set.univ := by
      ext ⟨y, ω⟩
      simp
    refine ⟨(· + α) ⁻¹' A, ⟨?_, A, hA, rfl⟩, Set.univ, rfl, hpre.symm⟩
    intro hA0
    exact hC (by rw [hpre, hA0, Set.empty_prod])
  · rintro ⟨B, ⟨hB, A, hA, rfl⟩, U, rfl, rfl⟩
    have hpre : skewMap α hg ⁻¹' (A ×ˢ Set.univ) = ((· + α) ⁻¹' A) ×ˢ Set.univ := by
      ext ⟨y, ω⟩
      simp
    refine ⟨?_, A ×ˢ Set.univ, ⟨A, hA, Set.univ, rfl, rfl⟩, hpre⟩
    intro h0
    rcases Set.prod_eq_empty_iff.mp h0 with hB0 | hU0
    · exact hB hB0
    · exact Set.univ_nonempty.ne_empty hU0

lemma dynamicalRefinement_finpartitionProd_top_skewMap (α : Circle) {g : Circle → ℤ}
    (hg : Measurable g) (P : Finpartition (Set.univ : Set Circle)) (N : ℕ) :
    (finpartitionProd P (⊤ : Finpartition (Set.univ : Set ShiftSpace))).dynamicalRefinement
        (skewMap α hg) N =
      finpartitionProd (P.dynamicalRefinement (· + α) N) ⊤ := by
  induction N with
  | zero =>
    rw [Finpartition.dynamicalRefinement_zero, Finpartition.dynamicalRefinement_zero]
    ext C
    simp only [
      Finpartition.parts_top (Set.univ_nonempty.ne_empty : (Set.univ : Set PhaseSpace) ≠ ⊥),
      Finset.mem_singleton, mem_parts_finpartitionProd_iff,
      Finpartition.parts_top (Set.univ_nonempty.ne_empty : (Set.univ : Set Circle) ≠ ⊥),
      Finpartition.parts_top (Set.univ_nonempty.ne_empty : (Set.univ : Set ShiftSpace) ≠ ⊥)]
    exact ⟨fun hC ↦ ⟨Set.univ, rfl, Set.univ, rfl, hC ▸ Set.univ_prod_univ⟩,
      fun ⟨A, hA, B, hB, hAB⟩ ↦ by rw [← hAB, hA, hB, Set.univ_prod_univ]⟩
  | succ N ih =>
    rw [Finpartition.dynamicalRefinement_succ, ih, preimage_finpartitionProd_top_skewMap,
      finpartitionProd_inf_finpartitionProd, top_inf_eq, Finpartition.dynamicalRefinement_succ]

lemma dynamicalRefinement_inf {X : Type*}
    (P₁ P₂ : Finpartition (Set.univ : Set X)) (T : X → X) (N : ℕ) :
    (P₁ ⊓ P₂).dynamicalRefinement T N =
      P₁.dynamicalRefinement T N ⊓ P₂.dynamicalRefinement T N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finpartition.dynamicalRefinement_succ, ih, Finpartition.preimage_inf,
      Finpartition.dynamicalRefinement_succ, Finpartition.dynamicalRefinement_succ]
    ac_rfl

lemma le_bipartition_of_biUnion_parts {X : Type*}
    (P : Finpartition (Set.univ : Set X)) (S : Finset (Set X)) (hS : S ⊆ P.parts) :
    P ≤ Finpartition.bipartition (⋃ C ∈ S, C) := by
  classical
  intro A hA
  by_cases hAS : A ∈ S
  · have hsub : A ⊆ ⋃ C ∈ S, C := fun _ hx ↦ Set.mem_biUnion hAS hx
    refine ⟨⋃ C ∈ S, C, Finpartition.mem_bipartition_of_ne_bot ?_, hsub⟩
    exact Set.nonempty_iff_ne_empty.mp ((Set.nonempty_iff_ne_empty.mpr (P.ne_bot hA)).mono hsub)
  · have hsub : A ⊆ (⋃ C ∈ S, C)ᶜ := by
      rw [Set.subset_compl_iff_disjoint_right, Set.disjoint_iUnion₂_right]
      intro C hCS
      exact P.disjoint hA (hS hCS) fun hAC ↦ hAS (hAC ▸ hCS)
    refine ⟨(⋃ C ∈ S, C)ᶜ, ?_, hsub⟩
    rw [Finpartition.parts_bipartition, Finset.mem_erase]
    refine ⟨Set.nonempty_iff_ne_empty.mp
      ((Set.nonempty_iff_ne_empty.mpr (P.ne_bot hA)).mono hsub), ?_⟩
    simp

end ProductPartitions

section CircleArcsAndCylinders

private def halfOpenArc (c : Circle) (L : ℝ) : Set Circle :=
  {y : Circle | ∃ t : ℝ, 0 < t ∧ t ≤ L ∧ y = c + (t : Circle)}

private lemma halfOpenArc_eq_preimage_equivIoc {a b : ℝ} (ha : 0 ≤ a) (_hab : a < b) (hb : b ≤ 1) :
    (Subtype.val ∘ AddCircle.equivIoc (1 : ℝ) 0) ⁻¹' Set.Ioc a b =
      halfOpenArc (a : Circle) (b - a) := by
  ext y
  simp only [Function.comp_apply, Set.mem_preimage, Set.mem_Ioc, halfOpenArc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hy1, hy2⟩
    refine ⟨(AddCircle.equivIoc (1 : ℝ) 0 y : ℝ) - a, by linarith, by linarith, ?_⟩
    have hcoe : (((AddCircle.equivIoc (1 : ℝ) 0 y : ℝ) : Circle)) = y := AddCircle.coe_equivIoc
    calc y = (((AddCircle.equivIoc (1 : ℝ) 0 y : ℝ) : Circle)) := hcoe.symm
      _ = ((a + ((AddCircle.equivIoc (1 : ℝ) 0 y : ℝ) - a) : ℝ) : Circle) := by ring_nf
      _ = (a : Circle) + (((AddCircle.equivIoc (1 : ℝ) 0 y : ℝ) - a : ℝ) : Circle) := by
        rw [QuotientAddGroup.mk_add]
  · rintro ⟨t, ht1, ht2, rfl⟩
    have hmem : a + t ∈ Set.Ioc (0 : ℝ) (0 + 1) := ⟨by linarith, by linarith⟩
    rw [← QuotientAddGroup.mk_add, AddCircle.equivIoc_coe_eq hmem]
    exact ⟨by linarith, by linarith⟩

private lemma preimage_add_nsmul_halfOpenArc (α : Circle) (n : ℕ) (c : Circle) (L : ℝ) :
    (fun y : Circle ↦ y + n • α) ⁻¹' halfOpenArc c L = halfOpenArc (c - n • α) L := by
  ext y
  simp only [Set.mem_preimage, halfOpenArc, Set.mem_ofPred_eq]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    calc y = (y + n • α) - n • α := (add_sub_cancel_right y (n • α)).symm
      _ = (c + (t : Circle)) - n • α := by rw [h]
      _ = (c - n • α) + (t : Circle) := by abel
  · intro h
    calc y + n • α = ((c - n • α) + (t : Circle)) + n • α := by rw [h]
      _ = c + (t : Circle) := by abel

private lemma circle_coe_eq_zero_of_abs_lt_one {x : ℝ} (hx : |x| < 1)
    (h0 : (x : Circle) = 0) : x = 0 := by
  rw [AddCircle.coe_eq_zero_iff] at h0
  obtain ⟨k, hk⟩ := h0
  rw [zsmul_eq_mul, mul_one] at hk
  rw [← hk, abs_lt] at hx
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hx.1
    have h2 : k < (1 : ℤ) := by exact_mod_cast hx.2
    omega
  rw [← hk, hk0, Int.cast_zero]

private lemma halfOpenArc_inter_of_nonempty {c₁ c₂ : Circle} {L₁ L₂ : ℝ}
    (hL₁ : L₁ < 1 / 2) (hL₂ : L₂ < 1 / 2)
    (hne : (halfOpenArc c₁ L₁ ∩ halfOpenArc c₂ L₂).Nonempty) :
    ∃ c' L', (c' = c₁ ∨ c' = c₂) ∧ 0 < L' ∧ L' < 1 / 2 ∧
      halfOpenArc c₁ L₁ ∩ halfOpenArc c₂ L₂ = halfOpenArc c' L' := by
  obtain ⟨y₀, ⟨t₁, ht₁0, ht₁L, hy₁⟩, ⟨t₂, ht₂0, ht₂L, hy₂⟩⟩ := hne
  let d : ℝ := t₁ - t₂
  have hc₂ : c₂ = c₁ + (d : Circle) := by
    have h : c₁ + (t₁ : Circle) = c₂ + (t₂ : Circle) := hy₁.symm.trans hy₂
    calc c₂ = (c₂ + (t₂ : Circle)) - (t₂ : Circle) := (add_sub_cancel_right _ _).symm
      _ = (c₁ + (t₁ : Circle)) - (t₂ : Circle) := by rw [← h]
      _ = c₁ + (((t₁ - t₂ : ℝ) : Circle)) := by
        rw [QuotientAddGroup.mk_sub, add_sub_assoc]
  have hd_abs : |d| < 1 / 2 := by
    rw [abs_lt]
    constructor <;> linarith
  have hmem_iff : ∀ u : ℝ, 0 < u → u ≤ L₁ →
      (c₁ + (u : Circle) ∈ halfOpenArc c₂ L₂ ↔ 0 < u - d ∧ u - d ≤ L₂) := by
    intro u hu0 huL
    refine ⟨fun hu2 ↦ ?_, fun ⟨hud0, hudL⟩ ↦ ?_⟩
    · obtain ⟨v, hv0, hvL, huv⟩ := hu2
      have hzero : ((u - (d + v) : ℝ) : Circle) = 0 := by
        rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add]
        have h1 : c₁ + (u : Circle) = c₁ + ((d : Circle) + (v : Circle)) := by
          rw [← add_assoc, ← hc₂]; exact huv
        have h2 := add_left_cancel h1
        rw [h2, sub_self]
      have habs : |u - (d + v)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith
      have heq : u = d + v := sub_eq_zero.mp (circle_coe_eq_zero_of_abs_lt_one habs hzero)
      exact ⟨by linarith, by linarith⟩
    · refine ⟨u - d, hud0, hudL, ?_⟩
      rw [hc₂, add_assoc, ← QuotientAddGroup.mk_add, add_sub_cancel]
  rcases le_or_gt d 0 with hd0 | hd0
  · refine ⟨c₁, min L₁ (d + L₂), Or.inl rfl, ?_, lt_of_le_of_lt (min_le_left _ _) hL₁, ?_⟩
    · have : 0 < t₁ ∧ t₁ ≤ min L₁ (d + L₂) := by
        have h := (hmem_iff t₁ ht₁0 ht₁L).mp (hy₁ ▸ ⟨t₂, ht₂0, ht₂L, hy₂⟩)
        exact ⟨ht₁0, le_min ht₁L (by linarith)⟩
      linarith
    · ext y
      simp only [Set.mem_inter_iff, halfOpenArc, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨u, hu0, huL, rfl⟩, hy2⟩
        have h := (hmem_iff u hu0 huL).mp hy2
        exact ⟨u, hu0, le_min huL (by linarith), rfl⟩
      · rintro ⟨u, hu0, huL, rfl⟩
        refine ⟨⟨u, hu0, huL.trans (min_le_left _ _), rfl⟩, ?_⟩
        exact (hmem_iff u hu0 (huL.trans (min_le_left _ _))).mpr
          ⟨by linarith, by linarith [le_trans huL (min_le_right L₁ (d + L₂))]⟩
  · refine ⟨c₂, min (L₁ - d) L₂, Or.inr rfl, ?_, lt_of_le_of_lt (min_le_right _ _) hL₂, ?_⟩
    · exact lt_min (by linarith) (lt_of_lt_of_le ht₂0 ht₂L)
    · ext y
      simp only [Set.mem_inter_iff, halfOpenArc, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨u, hu0, huL, rfl⟩, hy2⟩
        have h := (hmem_iff u hu0 huL).mp hy2
        refine ⟨u - d, h.1, le_min (by linarith) h.2, ?_⟩
        rw [hc₂, add_assoc, ← QuotientAddGroup.mk_add, add_sub_cancel]
      · rintro ⟨v, hv0, hvL, rfl⟩
        have hvL₁ : v ≤ L₁ - d := hvL.trans (min_le_left _ _)
        have hvL₂ : v ≤ L₂ := hvL.trans (min_le_right _ _)
        refine ⟨⟨d + v, by linarith, by linarith, ?_⟩, ⟨v, hv0, hvL₂, rfl⟩⟩
        rw [hc₂, add_assoc, ← QuotientAddGroup.mk_add]

private lemma halfOpenArc_inj_left {c : Circle} {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    (halfOpenArc c L₁ ∩ halfOpenArc c L₂).Nonempty := by
  let t : ℝ := min L₁ L₂ / 2
  have ht0 : 0 < t := half_pos (lt_min hL₁ hL₂)
  refine ⟨c + (t : Circle), ⟨t, ht0, ?_, rfl⟩, ⟨t, ht0, ?_, rfl⟩⟩
  · exact (half_lt_self (lt_min hL₁ hL₂)).le.trans (min_le_left _ _)
  · exact (half_lt_self (lt_min hL₁ hL₂)).le.trans (min_le_right _ _)

private noncomputable def circleArc (M : ℕ) (r : Fin M) : Set Circle :=
  (Subtype.val ∘ AddCircle.equivIoc (1 : ℝ) 0) ⁻¹'
    Set.Ioc ((r : ℝ) / (M : ℝ)) (((r + 1 : ℕ) : ℝ) / (M : ℝ))

private lemma circleArc_eq_halfOpenArc {M : ℕ} (hM : 3 ≤ M) (r : Fin M) :
    circleArc M r = halfOpenArc (((r : ℝ) / (M : ℝ) : ℝ) : Circle) (1 / (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hsub : (((r + 1 : ℕ) : ℝ) / (M : ℝ)) - ((r : ℝ) / (M : ℝ)) = 1 / (M : ℝ) := by
    push_cast
    ring
  rw [circleArc, halfOpenArc_eq_preimage_equivIoc (by positivity)
    (div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self r.1)) hM_pos)
    ((div_le_one hM_pos).mpr (Nat.cast_le.mpr r.2)), hsub]

/-- Uniform partition of `Circle` into `M` half-open arcs of length `1 / M` (`3 ≤ M`). -/
noncomputable def circleArcPartition (M : ℕ) (hM : 3 ≤ M) :
    Finpartition (Set.univ : Set Circle) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  refine Finpartition.ofErase (Finset.univ.image (circleArc M)) ?_ ?_
  · refine Finset.supIndep_iff_pairwiseDisjoint.mpr fun s hs t ht hst ↦ ?_
    obtain ⟨r₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
    obtain ⟨r₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
    have hr : r₁ ≠ r₂ := fun h ↦ hst (by rw [h])
    change Disjoint (circleArc M r₁) (circleArc M r₂)
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    simp only [circleArc, Function.comp_apply, Set.mem_preimage, Set.mem_Ioc] at hy₁ hy₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr) with hlt | hgt
    · have hle : ((r₁ + 1 : ℕ) : ℝ) / (M : ℝ) ≤ (r₂ : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)) hM_pos.le
      linarith
    · have hle : ((r₂ + 1 : ℕ) : ℝ) / (M : ℝ) ≤ (r₁ : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)) hM_pos.le
      linarith
  · ext y
    rw [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion]
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and,
      Set.mem_univ, iff_true]
    have hy := (AddCircle.equivIoc (1 : ℝ) 0 y).2
    simp only [zero_add, Set.mem_Ioc] at hy
    let idx : ℕ := min (Nat.ceil ((AddCircle.equivIoc (1 : ℝ) 0 y : ℝ) * (M : ℝ)) - 1) (M - 1)
    have hidx_lt : idx < M := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
    refine ⟨⟨idx, hidx_lt⟩, ?_⟩
    simp only [circleArc, Function.comp_apply, Set.mem_preimage, Set.mem_Ioc]
    have hceil_pos : 1 ≤ Nat.ceil ((AddCircle.equivIoc (1 : ℝ) 0 y : ℝ) * (M : ℝ)) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hy.1 hM_pos)).ne'
    have hceil_le : Nat.ceil ((AddCircle.equivIoc (1 : ℝ) 0 y : ℝ) * (M : ℝ)) ≤ M :=
      Nat.ceil_le.mpr (by nlinarith)
    have hidx_eq : idx = Nat.ceil ((AddCircle.equivIoc (1 : ℝ) 0 y : ℝ) * (M : ℝ)) - 1 :=
      Nat.min_eq_left (by omega)
    constructor
    · rw [div_lt_iff₀ hM_pos, hidx_eq, Nat.cast_sub hceil_pos, Nat.cast_one]
      have hlt : ((Nat.ceil ((AddCircle.equivIoc (1 : ℝ) 0 y : ℝ) * (M : ℝ)) : ℝ) - 1) <
          (AddCircle.equivIoc (1 : ℝ) 0 y : ℝ) * (M : ℝ) := by
        linarith [Nat.ceil_lt_add_one (mul_nonneg hy.1.le hM_pos.le)]
      exact hlt
    · rw [le_div_iff₀ hM_pos, hidx_eq, Nat.sub_add_cancel hceil_pos]
      exact Nat.le_ceil _

lemma measurableSet_of_mem_circleArcPartition {M : ℕ} (hM : 3 ≤ M) {A : Set Circle}
    (hA : A ∈ (circleArcPartition M hM).parts) : MeasurableSet A := by
  rw [circleArcPartition, Finpartition.ofErase_parts, Finset.mem_erase, Finset.mem_image] at hA
  obtain ⟨_, r, -, rfl⟩ := hA
  exact measurableSet_Ioc.preimage
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable)

private lemma mem_parts_circleArcPartition_halfOpenArc {M : ℕ} (hM : 3 ≤ M) {A : Set Circle}
    (hA : A ∈ (circleArcPartition M hM).parts) :
    ∃ r : Fin M, A = halfOpenArc (((r : ℝ) / (M : ℝ) : ℝ) : Circle) (1 / (M : ℝ)) := by
  rw [circleArcPartition, Finpartition.ofErase_parts, Finset.mem_erase, Finset.mem_image] at hA
  obtain ⟨_, r, -, rfl⟩ := hA
  exact ⟨r, circleArc_eq_halfOpenArc hM r⟩

private lemma card_parts_dynamicalRefinement_circleArcPartition_le (α : Circle) {M : ℕ}
    (hM : 3 ≤ M) {N : ℕ} (hN : 1 ≤ N) :
    ((circleArcPartition M hM).dynamicalRefinement (· + α) N).parts.card ≤ M * N := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have h1M_lt : (1 : ℝ) / (M : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ hM_pos (by positivity : (0 : ℝ) < 2)]
    have : (3 : ℝ) ≤ M := Nat.cast_le.mpr hM
    linarith
  have hiter : ∀ m : ℕ, ((· + α : Circle → Circle)^[m]) = (fun y : Circle ↦ y + m • α) := by
    intro m
    induction m with
    | zero => ext y; simp
    | succ m ihm =>
      ext y
      rw [Function.iterate_succ_apply', ihm, succ_nsmul, add_assoc]
  have hform : ∀ k : ℕ, ∀ B ∈ ((circleArcPartition M hM).dynamicalRefinement (· + α) (k + 1)).parts,
      ∃ (r : Fin M) (j : Fin (k + 1)) (L : ℝ),
        0 < L ∧ L < 1 / 2 ∧
        B = halfOpenArc ((((r : ℝ) / (M : ℝ) : ℝ) : Circle) - j.1 • α) L := by
    intro k
    induction k with
    | zero =>
      intro B hB
      rw [Finpartition.dynamicalRefinement_one] at hB
      obtain ⟨r, rfl⟩ := mem_parts_circleArcPartition_halfOpenArc hM hB
      refine ⟨r, ⟨0, Nat.zero_lt_succ 0⟩, 1 / (M : ℝ), div_pos zero_lt_one hM_pos, h1M_lt, ?_⟩
      simp
    | succ k ih =>
      intro B hB
      rw [Finpartition.dynamicalRefinement_add (circleArcPartition M hM) (· + α) (k + 1) 1,
        Finpartition.dynamicalRefinement_one, Finpartition.parts_inf, Finset.mem_erase,
        Finset.mem_image] at hB
      rcases hB with ⟨hBne, ⟨B₁, B₂⟩, hpair, rfl⟩
      rw [Finset.mem_product] at hpair
      dsimp only at hpair hBne ⊢
      obtain ⟨r₁, j₁, L₁, hL₁0, hL₁, hB₁eq⟩ := ih B₁ hpair.1
      rw [Finpartition.mem_parts_preimage_iff] at hpair
      rcases hpair.2.2 with ⟨A, hA, hB₂eq⟩
      obtain ⟨r₂, hAeq⟩ := mem_parts_circleArcPartition_halfOpenArc hM hA
      rw [hB₁eq, ← hB₂eq, hAeq] at hBne ⊢
      rw [hiter (k + 1), preimage_add_nsmul_halfOpenArc] at hBne ⊢
      obtain ⟨c', L', hc', hL'0, hL', heq⟩ := halfOpenArc_inter_of_nonempty hL₁ h1M_lt
        (Set.nonempty_iff_ne_empty.mpr hBne)
      rcases hc' with rfl | rfl
      · exact ⟨r₁, ⟨j₁.1, Nat.lt_succ_of_lt j₁.2⟩, L', hL'0, hL', heq⟩
      · exact ⟨r₂, ⟨k + 1, Nat.lt_succ_self _⟩, L', hL'0, hL', heq⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  let P_N := (circleArcPartition M hM).dynamicalRefinement (· + α) (k + 1)
  let anchors : Finset Circle :=
    (Finset.univ : Finset (Fin M × Fin (k + 1))).image fun p ↦
      (((p.1 : ℝ) / (M : ℝ) : ℝ) : Circle) - p.2.1 • α
  choose rB jB LB hLB0 hLB hBeq using fun B : P_N.parts ↦ hform k B.1 B.2
  let φ : P_N.parts → Circle := fun B ↦ (((rB B : ℝ) / (M : ℝ) : ℝ) : Circle) - (jB B).1 • α
  have hφ_mem : ∀ B : P_N.parts, φ B ∈ anchors := fun B ↦
    Finset.mem_image.mpr ⟨(rB B, jB B), Finset.mem_univ _, rfl⟩
  have hφ_inj : Function.Injective φ := by
    intro B₁ B₂ hφ
    have hne : (B₁.1 ∩ B₂.1).Nonempty := by
      rw [hBeq B₁, hBeq B₂, show (((rB B₂ : ℝ) / (M : ℝ) : ℝ) : Circle) - (jB B₂).1 • α = φ B₂
        from rfl, ← hφ]
      exact halfOpenArc_inj_left (hLB0 B₁) (hLB0 B₂)
    by_contra hB12
    have hdisj := P_N.disjoint B₁.2 B₂.2 (Subtype.coe_ne_coe.mpr hB12)
    exact Set.not_disjoint_iff_nonempty_inter.mpr hne hdisj
  have hcard : P_N.parts.card ≤ anchors.card := by
    calc P_N.parts.card = (Finset.univ : Finset P_N.parts).card := (Fintype.card_coe _).symm
      _ = ((Finset.univ : Finset P_N.parts).image φ).card :=
        (Finset.card_image_of_injective _ hφ_inj).symm
      _ ≤ anchors.card := Finset.card_le_card fun _ h ↦ by
        obtain ⟨B, -, rfl⟩ := Finset.mem_image.mp h
        exact hφ_mem B
  calc P_N.parts.card ≤ anchors.card := hcard
    _ ≤ (Finset.univ : Finset (Fin M × Fin (k + 1))).card := Finset.card_image_le
    _ = M * (k + 1) := by simp

lemma tendsto_partitionEntropy_circleArcPartition_div (α : Circle) {M : ℕ} (hM : 3 ≤ M) :
    Tendsto (fun N : ℕ ↦
      partitionEntropy circleMeas ((circleArcPartition M hM).dynamicalRefinement (· + α) N) /
        (N : ℝ)) atTop (𝓝 0) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlog_nat : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    hlog_div.comp tendsto_natCast_atTop_atTop
  have hconst_nat : Tendsto (fun N : ℕ ↦ Real.log (M : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum : Tendsto (fun N : ℕ ↦ Real.log (M : ℝ) / (N : ℝ) + Real.log (N : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
    simpa using hconst_nat.add hlog_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun N ↦ div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg N))
    ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hP_meas : ∀ A ∈ ((circleArcPartition M hM).dynamicalRefinement (· + α) N).parts,
      MeasurableSet A := fun _ hA ↦
    Finpartition.measurableSet_of_mem_dynamicalRefinement
      (fun _ h ↦ measurableSet_of_mem_circleArcPartition hM h)
      (measurable_id.add measurable_const) N hA
  have hcard := card_parts_dynamicalRefinement_circleArcPartition_le α hM hN
  have hcard_pos : (0 : ℝ) < ((circleArcPartition M hM).dynamicalRefinement (· + α) N).parts.card :=
    Nat.cast_pos.mpr (((circleArcPartition M hM).dynamicalRefinement (· + α) N).parts_nonempty
      Set.univ_nonempty.ne_empty).card_pos
  calc partitionEntropy circleMeas ((circleArcPartition M hM).dynamicalRefinement (· + α) N) /
        (N : ℝ)
      ≤ Real.log (((circleArcPartition M hM).dynamicalRefinement (· + α) N).parts.card : ℝ) /
          (N : ℝ) :=
        div_le_div_of_nonneg_right (partitionEntropy_le_log_card hP_meas) hN_pos.le
    _ ≤ Real.log ((M : ℝ) * (N : ℝ)) / (N : ℝ) := by
        gcongr
        exact_mod_cast hcard
    _ = Real.log (M : ℝ) / (N : ℝ) + Real.log (N : ℝ) / (N : ℝ) := by
        rw [Real.log_mul hM_pos.ne' hN_pos.ne', add_div]

/-- Partition of `ShiftSpace` into symmetric cylinder sets `symCylinder K c`. -/
noncomputable def symCylinderPartition (K : ℕ) : Finpartition (Set.univ : Set ShiftSpace) := by
  refine Finpartition.ofErase (Finset.univ.image (symCylinder K)) ?_ ?_
  · refine Finset.supIndep_iff_pairwiseDisjoint.mpr fun s hs t ht hst ↦ ?_
    obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
    obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
    have hc : c₁ ≠ c₂ := fun h ↦ hst (by rw [h])
    change Disjoint (symCylinder K c₁) (symCylinder K c₂)
    rw [Set.disjoint_left]
    intro ω hω₁ hω₂
    apply hc
    funext j
    exact (hω₁ j).symm.trans (hω₂ j)
  · ext ω
    rw [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion]
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and,
      mem_symCylinder_iff, Set.mem_univ, iff_true]
    exact ⟨fun j ↦ ω j.1, fun _ ↦ rfl⟩

private lemma parts_symCylinderPartition (K : ℕ) :
    (symCylinderPartition K).parts = Finset.univ.image (symCylinder K) := by
  rw [symCylinderPartition, Finpartition.ofErase_parts, Finset.erase_eq_of_notMem]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  rintro ⟨c, hc⟩
  have hmem : (fun j : ℤ ↦ if hj : j ∈ Set.Icc (-(K : ℤ)) K then c ⟨j, hj⟩ else 0) ∈
      symCylinder K c := fun j ↦ dite_eq_left j.2
  rw [hc] at hmem
  exact hmem

lemma exists_symCylinder_of_mem_parts (K : ℕ) {B : Set ShiftSpace}
    (hB : B ∈ (symCylinderPartition K).parts) :
    ∃ c : Set.Icc (-(K : ℤ)) K → Fin 2, symCylinder K c = B := by
  rw [parts_symCylinderPartition, Finset.mem_image] at hB
  obtain ⟨c, -, rfl⟩ := hB
  exact ⟨c, rfl⟩

lemma measurableSet_of_mem_symCylinderPartition (K : ℕ) {B : Set ShiftSpace}
    (hB : B ∈ (symCylinderPartition K).parts) : MeasurableSet B := by
  obtain ⟨c, rfl⟩ := exists_symCylinder_of_mem_parts K hB
  exact measurableSet_symCylinder K c

lemma card_parts_symCylinderPartition (K : ℕ) :
    (symCylinderPartition K).parts.card = 2 ^ (2 * K + 1) := by
  rw [parts_symCylinderPartition, Finset.card_image_of_injective]
  · simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hcard : Fintype.card (Set.Icc (-(K : ℤ)) K) = 2 * K + 1 := by
      rw [← Set.toFinset_card, Set.toFinset_Icc, Int.card_Icc]
      omega
    rw [hcard]
  · intro c₁ c₂ h
    funext j
    let ω : ShiftSpace := fun i ↦ if hi : i ∈ Set.Icc (-(K : ℤ)) K then c₁ ⟨i, hi⟩ else 0
    have hω₁ : ω ∈ symCylinder K c₁ := fun i ↦ dite_eq_left i.2
    have hω₂ : ω ∈ symCylinder K c₂ := h ▸ hω₁
    have hval := hω₂ j
    dsimp only [ω] at hval
    rw [dite_eq_left j.2] at hval
    exact hval

private lemma circleArcPartition_mul_le {M₁ M₂ : ℕ} (hM₁ : 3 ≤ M₁) (hM₂ : 3 ≤ M₂) :
    circleArcPartition (M₁ * M₂) (by nlinarith) ≤ circleArcPartition M₁ hM₁ := by
  have hM₁_pos : (0 : ℝ) < M₁ := Nat.cast_pos.mpr (by omega)
  have hM₂_pos : (0 : ℝ) < M₂ := Nat.cast_pos.mpr (by omega)
  intro A hA
  rw [circleArcPartition, Finpartition.ofErase_parts, Finset.mem_erase, Finset.mem_image] at hA
  obtain ⟨_, r, -, rfl⟩ := hA
  let r₁ : Fin M₁ := ⟨r.1 / M₂, Nat.div_lt_of_lt_mul (by linarith [r.2])⟩
  refine ⟨circleArc M₁ r₁, ?_, ?_⟩
  · rw [circleArcPartition, Finpartition.ofErase_parts, Finset.mem_erase, Finset.mem_image]
    refine ⟨?_, r₁, Finset.mem_univ _, rfl⟩
    intro hemp
    have hne : (halfOpenArc (((r₁ : ℝ) / (M₁ : ℝ) : ℝ) : Circle) (1 / (M₁ : ℝ))).Nonempty := by
      refine ⟨(((r₁ : ℝ) / (M₁ : ℝ) : ℝ) : Circle) + (((1 / (2 * (M₁ : ℝ)) : ℝ) : Circle)),
        1 / (2 * (M₁ : ℝ)), by positivity, ?_, rfl⟩
      rw [div_le_div_iff₀ (by positivity) hM₁_pos]
      linarith
    rw [← circleArc_eq_halfOpenArc hM₁ r₁, hemp] at hne
    simp at hne
  · intro y hy
    simp only [circleArc, Set.mem_preimage, Set.mem_Ioc] at hy ⊢
    have hdiv_le : r₁.1 * M₂ ≤ r.1 := Nat.div_mul_le_self r.1 M₂
    have hlt_mul : r.1 + 1 ≤ (r₁.1 + 1) * M₂ := by
      have hmod : r.1 < (r₁.1 + 1) * M₂ :=
        Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by omega)
      omega
    constructor
    · calc (r₁.1 : ℝ) / (M₁ : ℝ)
          = ((r₁.1 * M₂ : ℕ) : ℝ) / ((M₁ * M₂ : ℕ) : ℝ) := by
            push_cast
            field_simp [hM₁_pos.ne', hM₂_pos.ne']
        _ ≤ (r.1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ) := by gcongr
        _ < (AddCircle.equivIoc (1 : ℝ) 0 y : ℝ) := hy.1
    · calc (AddCircle.equivIoc (1 : ℝ) 0 y : ℝ)
          ≤ ((r.1 + 1 : ℕ) : ℝ) / ((M₁ * M₂ : ℕ) : ℝ) := hy.2
        _ ≤ (((r₁.1 + 1) * M₂ : ℕ) : ℝ) / ((M₁ * M₂ : ℕ) : ℝ) := by gcongr
        _ = ((r₁.1 + 1 : ℕ) : ℝ) / (M₁ : ℝ) := by
            push_cast
            field_simp [hM₁_pos.ne', hM₂_pos.ne']

private lemma symCylinderPartition_max_le {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    symCylinderPartition K₂ ≤ symCylinderPartition K₁ := by
  intro B hB
  rw [parts_symCylinderPartition, Finset.mem_image] at hB
  obtain ⟨c₂, -, rfl⟩ := hB
  let c₁ : Set.Icc (-(K₁ : ℤ)) K₁ → Fin 2 := fun j ↦
    c₂ ⟨j.1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩
  refine ⟨symCylinder K₁ c₁, ?_, fun ω hω j ↦
    hω ⟨j.1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩⟩
  rw [parts_symCylinderPartition]
  exact Finset.mem_image.mpr ⟨c₁, Finset.mem_univ _, rfl⟩

lemma exists_common_product_refinement {ι : Type*} (s : Finset ι)
    (M : ι → ℕ) (hM : ∀ i ∈ s, 3 ≤ M i) (K : ι → ℕ) :
    ∃ (M₀ : ℕ) (hM₀ : 3 ≤ M₀) (K₀ : ℕ), ∀ (i : ι) (hi : i ∈ s),
      finpartitionProd (circleArcPartition M₀ hM₀) (symCylinderPartition K₀) ≤
        finpartitionProd (circleArcPartition (M i) (hM i hi)) (symCylinderPartition (K i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨3, le_rfl, 0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨M₀, hM₀, K₀, h₀⟩ := ih (fun i hi ↦ hM i (Finset.mem_insert_of_mem hi))
    have hMa : 3 ≤ M a := hM a (Finset.mem_insert_self a s)
    refine ⟨M a * M₀, by nlinarith, max (K a) K₀, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact finpartitionProd_mono (circleArcPartition_mul_le hMa hM₀)
        (symCylinderPartition_max_le (le_max_left _ _))
    · have hM_le : circleArcPartition (M a * M₀) (by nlinarith) ≤ circleArcPartition M₀ hM₀ := by
        have hM_comm : circleArcPartition (M a * M₀) (by nlinarith) =
            circleArcPartition (M₀ * M a) (by nlinarith) := by
          congr 1
          exact mul_comm _ _
        rw [hM_comm]
        exact circleArcPartition_mul_le hM₀ hMa
      have hKi : K i ≤ K₀ := by
        by_contra hlt
        push Not at hlt
        obtain ⟨C, hC, hAC⟩ := h₀ i his (mem_parts_finpartitionProd_iff.mpr
          ⟨circleArc M₀ ⟨0, by omega⟩,
            by
              rw [circleArcPartition, Finpartition.ofErase_parts, Finset.mem_erase,
                Finset.mem_image]
              refine ⟨?_, ⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
              intro hemp
              have hne : (halfOpenArc (((0 : ℕ) : ℝ) / (M₀ : ℝ) : ℝ) (1 / (M₀ : ℝ))).Nonempty :=
                ⟨(((0 : ℕ) : ℝ) / (M₀ : ℝ) : ℝ) + ((1 / (2 * (M₀ : ℝ)) : ℝ) : Circle),
                  1 / (2 * (M₀ : ℝ)), by positivity,
                  by rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr (by omega))]; linarith,
                  rfl⟩
              rw [← circleArc_eq_halfOpenArc hM₀ ⟨0, by omega⟩, hemp] at hne
              simp at hne,
            symCylinder K₀ (fun _ ↦ 0),
            parts_symCylinderPartition K₀ ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
            rfl⟩)
        obtain ⟨A', -, B', hB', rfl⟩ := mem_parts_finpartitionProd_iff.mp hC
        rw [parts_symCylinderPartition, Finset.mem_image] at hB'
        obtain ⟨c', -, rfl⟩ := hB'
        let idx : ℤ := (K₀ : ℤ) + 1
        have hidx_mem : idx ∈ Set.Icc (-(K i : ℤ)) (K i) := ⟨by omega, by omega⟩
        let b0 : Fin 2 := if c' ⟨idx, hidx_mem⟩ = 0 then 1 else 0
        let ω₀ : ShiftSpace := fun j ↦
          if hj : j ∈ Set.Icc (-(K₀ : ℤ)) K₀ then 0 else if j = idx then b0 else 0
        have hω₀ : ω₀ ∈ symCylinder K₀ (fun _ ↦ 0) := fun j ↦ dite_eq_left j.2
        have hy₀ : circleArc M₀ ⟨0, by omega⟩ =
            halfOpenArc (((0 : ℕ) : ℝ) / (M₀ : ℝ) : ℝ) (1 / (M₀ : ℝ)) :=
          circleArc_eq_halfOpenArc hM₀ ⟨0, by omega⟩
        have hy_mem : (((0 : ℕ) : ℝ) / (M₀ : ℝ) : ℝ) + ((1 / (2 * (M₀ : ℝ)) : ℝ) : Circle) ∈
            circleArc M₀ ⟨0, by omega⟩ := by
          rw [hy₀]
          exact ⟨1 / (2 * (M₀ : ℝ)), by positivity,
            by rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr (by omega))]; linarith, rfl⟩
        have hmem' := (Set.mem_prod.mp (hAC (Set.mk_mem_prod hy_mem hω₀))).2 ⟨idx, hidx_mem⟩
        have hnot : idx ∉ Set.Icc (-(K₀ : ℤ)) K₀ := by simp [idx]
        dsimp only [ω₀] at hmem'
        rw [dite_eq_right hnot, ite_eq_left rfl] at hmem'
        dsimp only [b0] at hmem'
        rcases Fin.exists_fin_two.mp ⟨c' ⟨idx, hidx_mem⟩, rfl⟩ with h | h <;> simp [h] at hmem'
      exact finpartitionProd_mono
        (hM_le.trans
          (fun A hA ↦ by
            obtain ⟨C, hC, hAC⟩ := h₀ i his (mem_parts_finpartitionProd_iff.mpr
              ⟨A, hA, symCylinder K₀ (fun _ ↦ 0),
                parts_symCylinderPartition K₀ ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
                rfl⟩)
            obtain ⟨A', hA', B', -, rfl⟩ := mem_parts_finpartitionProd_iff.mp hC
            have h0 : (fun _ : ℤ ↦ (0 : Fin 2)) ∈ symCylinder K₀ (fun _ ↦ 0) := fun _ ↦ rfl
            exact ⟨A', hA', fun x hx ↦
              (Set.mem_prod.mp (hAC (Set.mk_mem_prod hx h0))).1⟩))
        ((symCylinderPartition_max_le (le_max_right _ _)).trans (symCylinderPartition_max_le hKi))

/-- A subset `E` of `PhaseSpace` is a finite union of product rectangles from
`circleArcPartition M hM × symCylinderPartition K`. -/
def IsProductRectUnion (E : Set PhaseSpace) : Prop :=
  ∃ (M : ℕ) (hM : 3 ≤ M) (K : ℕ) (S : Finset (Set PhaseSpace)),
    S ⊆ (finpartitionProd (circleArcPartition M hM) (symCylinderPartition K)).parts ∧
    E = ⋃ C ∈ S, C

lemma isProductRectUnion_iff (E : Set PhaseSpace) :
    IsProductRectUnion E ↔
      ∃ (M : ℕ) (hM : 3 ≤ M) (K : ℕ) (S : Finset (Set PhaseSpace)),
        S ⊆ (finpartitionProd (circleArcPartition M hM) (symCylinderPartition K)).parts ∧
        E = ⋃ C ∈ S, C := Iff.rfl

lemma isProductRectUnion_of_le {M₁ M₂ : ℕ} (hM₁ : 3 ≤ M₁) (hM₂ : 3 ≤ M₂) {K₁ K₂ : ℕ}
    (href : finpartitionProd (circleArcPartition M₁ hM₁) (symCylinderPartition K₁) ≤
      finpartitionProd (circleArcPartition M₂ hM₂) (symCylinderPartition K₂))
    {S₂ : Finset (Set PhaseSpace)}
    (hS₂ : S₂ ⊆ (finpartitionProd (circleArcPartition M₂ hM₂) (symCylinderPartition K₂)).parts) :
    ∃ S₁ ⊆ (finpartitionProd (circleArcPartition M₁ hM₁) (symCylinderPartition K₁)).parts,
      (⋃ D ∈ S₂, D) = ⋃ C ∈ S₁, C := by
  classical
  let P₁ := finpartitionProd (circleArcPartition M₁ hM₁) (symCylinderPartition K₁)
  let P₂ := finpartitionProd (circleArcPartition M₂ hM₂) (symCylinderPartition K₂)
  refine ⟨P₁.parts.filter fun C ↦ ∃ D ∈ S₂, C ⊆ D, Finset.filter_subset _ _, ?_⟩
  ext x
  simp only [Set.mem_iUnion, exists_prop, Finset.mem_filter]
  constructor
  · rintro ⟨D, hDS, hxD⟩
    have hx_univ : x ∈ P₁.parts.sup id := by rw [P₁.sup_parts]; exact Set.mem_univ x
    rw [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion] at hx_univ
    obtain ⟨C, hCP₁, hxC⟩ := hx_univ
    obtain ⟨D', hDP₂, hCD'⟩ := href hCP₁
    have hDD' : D = D' := by
      by_contra hne
      exact Set.disjoint_left.mp (P₂.disjoint (hS₂ hDS) hDP₂ hne) hxD (hCD' hxC)
    exact ⟨C, ⟨hCP₁, D, hDS, hDD' ▸ hCD'⟩, hxC⟩
  · rintro ⟨C, ⟨_, D, hDS, hCD⟩, hxC⟩
    exact ⟨D, hDS, hCD hxC⟩

lemma isSetRing_isProductRectUnion : IsSetRing {E : Set PhaseSpace | IsProductRectUnion E} where
  empty_mem := ⟨3, le_rfl, 0, ∅, Finset.empty_subset _, by simp⟩
  union_mem := by
    rintro E₁ E₂ ⟨M₁, hM₁, K₁, S₁, hS₁, rfl⟩ ⟨M₂, hM₂, K₂, S₂, hS₂, rfl⟩
    have hM : 3 ≤ M₁ * M₂ := by nlinarith
    let M : ℕ := M₁ * M₂
    let K : ℕ := max K₁ K₂
    have href₁ : finpartitionProd (circleArcPartition M hM) (symCylinderPartition K) ≤
        finpartitionProd (circleArcPartition M₁ hM₁) (symCylinderPartition K₁) :=
      finpartitionProd_mono (circleArcPartition_mul_le hM₁ hM₂)
        (symCylinderPartition_max_le (le_max_left _ _))
    have hM_comm : circleArcPartition M hM = circleArcPartition (M₂ * M₁) (by nlinarith) := by
      congr 1; exact mul_comm _ _
    have href₂ : finpartitionProd (circleArcPartition M hM) (symCylinderPartition K) ≤
        finpartitionProd (circleArcPartition M₂ hM₂) (symCylinderPartition K₂) :=
      finpartitionProd_mono (hM_comm ▸ circleArcPartition_mul_le hM₂ hM₁)
        (symCylinderPartition_max_le (le_max_right _ _))
    obtain ⟨T₁, hT₁, hU₁⟩ := isProductRectUnion_of_le hM hM₁ href₁ hS₁
    obtain ⟨T₂, hT₂, hU₂⟩ := isProductRectUnion_of_le hM hM₂ href₂ hS₂
    refine ⟨M, hM, K, T₁ ∪ T₂, Finset.union_subset hT₁ hT₂, ?_⟩
    rw [hU₁, hU₂]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_union, exists_prop]
    constructor
    · rintro (⟨C, hC, hx⟩ | ⟨C, hC, hx⟩)
      · exact ⟨C, Or.inl hC, hx⟩
      · exact ⟨C, Or.inr hC, hx⟩
    · rintro ⟨C, hC | hC, hx⟩
      · exact Or.inl ⟨C, hC, hx⟩
      · exact Or.inr ⟨C, hC, hx⟩
  sdiff_mem := by
    rintro E₁ E₂ ⟨M₁, hM₁, K₁, S₁, hS₁, rfl⟩ ⟨M₂, hM₂, K₂, S₂, hS₂, rfl⟩
    have hM : 3 ≤ M₁ * M₂ := by nlinarith
    let M : ℕ := M₁ * M₂
    let K : ℕ := max K₁ K₂
    have href₁ : finpartitionProd (circleArcPartition M hM) (symCylinderPartition K) ≤
        finpartitionProd (circleArcPartition M₁ hM₁) (symCylinderPartition K₁) :=
      finpartitionProd_mono (circleArcPartition_mul_le hM₁ hM₂)
        (symCylinderPartition_max_le (le_max_left _ _))
    have hM_comm : circleArcPartition M hM = circleArcPartition (M₂ * M₁) (by nlinarith) := by
      congr 1; exact mul_comm _ _
    have href₂ : finpartitionProd (circleArcPartition M hM) (symCylinderPartition K) ≤
        finpartitionProd (circleArcPartition M₂ hM₂) (symCylinderPartition K₂) :=
      finpartitionProd_mono (hM_comm ▸ circleArcPartition_mul_le hM₂ hM₁)
        (symCylinderPartition_max_le (le_max_right _ _))
    obtain ⟨T₁, hT₁, hU₁⟩ := isProductRectUnion_of_le hM hM₁ href₁ hS₁
    obtain ⟨T₂, hT₂, hU₂⟩ := isProductRectUnion_of_le hM hM₂ href₂ hS₂
    let P := finpartitionProd (circleArcPartition M hM) (symCylinderPartition K)
    refine ⟨M, hM, K, T₁ \ T₂, (Finset.sdiff_subset).trans hT₁, ?_⟩
    rw [hU₁, hU₂]
    ext x
    simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨C, hCT₁, hxC⟩, hnot⟩
      refine ⟨C, ⟨hCT₁, fun hCT₂ ↦ hnot ⟨C, hCT₂, hxC⟩⟩, hxC⟩
    · rintro ⟨C, ⟨hCT₁, hnotT₂⟩, hxC⟩
      refine ⟨⟨C, hCT₁, hxC⟩, ?_⟩
      rintro ⟨D, hDT₂, hxD⟩
      have hCD : C = D := by
        by_contra hne
        exact Set.disjoint_left.mp (P.disjoint (hT₁ hCT₁) (hT₂ hDT₂) hne) hxC hxD
      exact hnotT₂ (hCD ▸ hDT₂)

lemma generateFrom_isProductRectUnion_eq :
    (inferInstance : MeasurableSpace PhaseSpace) =
      MeasurableSpace.generateFrom {E : Set PhaseSpace | IsProductRectUnion E} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · have hprod_ms : (inferInstance : MeasurableSpace PhaseSpace) =
        MeasurableSpace.comap Prod.fst inferInstance ⊔
          MeasurableSpace.comap Prod.snd inferInstance := rfl
    rw [hprod_ms]
    refine sup_le ?_ ?_
    · have hcirc : (inferInstance : MeasurableSpace Circle) =
          MeasurableSpace.comap (Subtype.val ∘ AddCircle.equivIoc (1 : ℝ) 0) inferInstance := by
        rw [(AddCircle.measurableEquivIoc (1 : ℝ) 0).measurableEmbedding.comap_eq.symm,
          ← MeasurableSpace.comap_comp]
        rfl
      have hfst : MeasurableSpace.comap (Prod.fst : PhaseSpace → Circle) inferInstance =
          MeasurableSpace.comap (Subtype.val ∘ AddCircle.equivIoc (1 : ℝ) 0 ∘ Prod.fst)
            inferInstance := by
        rw [hcirc, MeasurableSpace.comap_comp]
        rfl
      rw [hfst]
      have hreal : (inferInstance : MeasurableSpace ℝ) =
          MeasurableSpace.generateFrom
            {S : Set ℝ | ∃ l ∈ Set.range ((↑) : ℚ → ℝ), ∃ u ∈ Set.range ((↑) : ℚ → ℝ),
              l < u ∧ Set.Ioc l u = S} :=
        (BorelSpace.measurable_eq (α := ℝ)).trans
          (Dense.borel_eq_generateFrom_Ioc_mem Rat.denseRange_cast)
      rw [hreal, MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨_, ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, hpq, rfl⟩, rfl⟩
      let p' : ℚ := max p 0
      let q' : ℚ := min q 1
      have hpre_eq : ((Subtype.val ∘ AddCircle.equivIoc (1 : ℝ) 0 ∘ Prod.fst) ⁻¹'
          Set.Ioc (p : ℝ) (q : ℝ)) =
          ((Subtype.val ∘ AddCircle.equivIoc (1 : ℝ) 0) ⁻¹' Set.Ioc (p' : ℝ) (q' : ℝ)) ×ˢ
            (Set.univ : Set ShiftSpace) := by
        ext ⟨y, ω⟩
        have hy := (AddCircle.equivIoc (1 : ℝ) 0 y).2
        simp only [zero_add, Set.mem_Ioc] at hy
        simp only [Function.comp_apply, Set.mem_preimage, Set.mem_Ioc, Set.mem_prod,
          Set.mem_univ, and_true, p', q', Rat.cast_max, Rat.cast_min, Rat.cast_zero, Rat.cast_one,
          max_lt_iff, le_min_iff]
        tauto
      rw [hpre_eq]
      rcases le_or_gt q' p' with hqp | hpq'
      · have hemp : ((Subtype.val ∘ AddCircle.equivIoc (1 : ℝ) 0) ⁻¹' Set.Ioc (p' : ℝ) (q' : ℝ)) ×ˢ
            (Set.univ : Set ShiftSpace) = ∅ := by
          ext ⟨y, ω⟩
          simp only [Function.comp_apply, Set.mem_prod, Set.mem_preimage, Set.mem_Ioc,
            Set.mem_univ, and_true, Set.mem_empty_iff_false, iff_false, not_and, not_le]
          intro hy
          exact (Rat.cast_le.mpr hqp).trans_lt hy
        rw [hemp]
        exact MeasurableSpace.measurableSet_generateFrom isSetRing_isProductRectUnion.empty_mem
      · have hp'0 : (0 : ℚ) ≤ p' := le_max_right p 0
        have hq'1 : q' ≤ (1 : ℚ) := min_le_right q 1
        let M : ℕ := 3 * p'.den * q'.den
        have hM : 3 ≤ M := by
          have hp_pos : 1 ≤ p'.den := p'.pos
          have hq_pos : 1 ≤ q'.den := q'.pos
          dsimp only [M]
          nlinarith
        have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
        let r₁ : ℕ := p'.num.natAbs * 3 * q'.den
        let r₂ : ℕ := q'.num.natAbs * 3 * p'.den
        have hp'_num : (p'.num : ℝ) = (p'.num.natAbs : ℝ) := by
          have hnn : 0 ≤ p'.num := Rat.num_nonneg.mpr hp'0
          exact congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg hnn).symm
        have hq'_num : (q'.num : ℝ) = (q'.num.natAbs : ℝ) := by
          have hnn : 0 ≤ q'.num := Rat.num_nonneg.mpr (hp'0.trans hpq'.le)
          exact congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg hnn).symm
        have hp'_eq : (p' : ℝ) = (r₁ : ℝ) / (M : ℝ) := by
          rw [Rat.cast_def, hp'_num]
          dsimp only [r₁, M]
          push_cast
          have hd1 : (p'.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p'.den_nz
          have hd2 : (q'.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q'.den_nz
          field_simp [hd1, hd2]
        have hq'_eq : (q' : ℝ) = (r₂ : ℝ) / (M : ℝ) := by
          rw [Rat.cast_def, hq'_num]
          dsimp only [r₂, M]
          push_cast
          have hd1 : (p'.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p'.den_nz
          have hd2 : (q'.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q'.den_nz
          field_simp [hd1, hd2]
        have hr₁_lt : r₁ < r₂ := by
          have hlt : (r₁ : ℝ) / (M : ℝ) < (r₂ : ℝ) / (M : ℝ) := by
            rw [← hp'_eq, ← hq'_eq]; exact_mod_cast hpq'
          exact Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hM_pos).mp hlt)
        have hr₂_le : r₂ ≤ M := by
          have hle : (r₂ : ℝ) / (M : ℝ) ≤ 1 := by
            rw [← hq'_eq]; exact_mod_cast hq'1
          exact Nat.cast_le.mp ((div_le_one hM_pos).mp hle)
        let S : Finset (Set PhaseSpace) :=
          ((Finset.Ico r₁ r₂).attach ×ˢ (Finset.univ : Finset (Set.Icc (-(0 : ℤ)) 0 → Fin 2))).image
            fun rc ↦ circleArc M ⟨rc.1.1, lt_of_lt_of_le (Finset.mem_Ico.mp rc.1.2).2 hr₂_le⟩ ×ˢ
              symCylinder 0 rc.2
        refine MeasurableSpace.measurableSet_generateFrom ⟨M, hM, 0, S, ?_, ?_⟩
        · intro C hC
          obtain ⟨⟨r, c⟩, -, rfl⟩ := Finset.mem_image.mp hC
          rw [mem_parts_finpartitionProd_iff]
          let rFin : Fin M := ⟨r.1, lt_of_lt_of_le (Finset.mem_Ico.mp r.2).2 hr₂_le⟩
          refine ⟨circleArc M rFin, ?_, symCylinder 0 c, ?_, rfl⟩
          · rw [circleArcPartition, Finpartition.ofErase_parts, Finset.mem_erase, Finset.mem_image]
            refine ⟨?_, rFin, Finset.mem_univ _, rfl⟩
            intro hemp
            have hne :
                (halfOpenArc (((rFin.1 : ℝ) / (M : ℝ) : ℝ) : Circle) (1 / (M : ℝ))).Nonempty :=
              ⟨_, 1 / (2 * (M : ℝ)), by positivity,
                by rw [div_le_div_iff₀ (by positivity) hM_pos]; linarith, rfl⟩
            rw [← circleArc_eq_halfOpenArc hM rFin, hemp] at hne
            simp at hne
          · rw [parts_symCylinderPartition]
            exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
        · ext ⟨y, ω⟩
          simp only [Function.comp_apply, Set.mem_prod, Set.mem_preimage, Set.mem_Ioc,
            Set.mem_univ, and_true, Set.mem_iUnion, exists_prop, S, Finset.mem_image,
            Finset.mem_product, Finset.mem_attach, true_and, Prod.exists]
          constructor
          · rintro ⟨hy1, hy2⟩
            rw [hp'_eq, div_lt_iff₀ hM_pos] at hy1
            rw [hq'_eq, le_div_iff₀ hM_pos] at hy2
            let idx : ℕ :=
              min (Nat.ceil ((AddCircle.equivIoc (1 : ℝ) 0 y : ℝ) * (M : ℝ)) - 1) (r₂ - 1)
            have hceil_pos : 1 ≤ Nat.ceil ((AddCircle.equivIoc (1 : ℝ) 0 y : ℝ) * (M : ℝ)) :=
              Nat.one_le_iff_ne_zero.mpr
                (Nat.ceil_pos.mpr (lt_of_le_of_lt (Nat.cast_nonneg r₁) hy1)).ne'
            have hceil_le : Nat.ceil ((AddCircle.equivIoc (1 : ℝ) 0 y : ℝ) * (M : ℝ)) ≤ r₂ :=
              Nat.ceil_le.mpr hy2
            have hidx_eq : idx = Nat.ceil ((AddCircle.equivIoc (1 : ℝ) 0 y : ℝ) * (M : ℝ)) - 1 :=
              Nat.min_eq_left (by omega)
            have hr₁_le_idx : r₁ ≤ idx := by
              have hlt :
                  (r₁ : ℝ) < (Nat.ceil ((AddCircle.equivIoc (1 : ℝ) 0 y : ℝ) * (M : ℝ)) : ℝ) :=
                hy1.trans_le (Nat.le_ceil _)
              have hlt_nat : r₁ < Nat.ceil ((AddCircle.equivIoc (1 : ℝ) 0 y : ℝ) * (M : ℝ)) :=
                Nat.cast_lt.mp hlt
              omega
            have hidx_lt_r₂ : idx < r₂ := by omega
            refine ⟨_, ⟨⟨idx, Finset.mem_Ico.mpr ⟨hr₁_le_idx, hidx_lt_r₂⟩⟩, fun j ↦ ω j.1,
              Finset.mem_univ _, rfl⟩, ?_, fun _ ↦ rfl⟩
            simp only [Function.comp_apply, circleArc, Set.mem_preimage, Set.mem_Ioc]
            constructor
            · rw [div_lt_iff₀ hM_pos, hidx_eq, Nat.cast_sub hceil_pos, Nat.cast_one]
              linarith [Nat.ceil_lt_add_one
                (le_trans (Nat.cast_nonneg r₁) hy1.le)]
            · rw [le_div_iff₀ hM_pos, hidx_eq, Nat.sub_add_cancel hceil_pos]
              exact Nat.le_ceil _
          · rintro ⟨_, ⟨⟨r, hr⟩, c, -, rfl⟩, hy, -⟩
            rw [Finset.mem_Ico] at hr
            simp only [Function.comp_apply, circleArc, Set.mem_preimage, Set.mem_Ioc] at hy
            rw [hp'_eq, hq'_eq]
            constructor
            · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hr.1) hM_pos.le).trans_lt hy.1
            · exact hy.2.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hr.2) hM_pos.le)
    · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun j ↦ ?_
      rw [MeasurableSpace.comap_comp]
      have hfin : (inferInstance : MeasurableSpace (Fin 2)) =
          MeasurableSpace.generateFrom {U : Set (Fin 2) | ∃ b : Fin 2, {b} = U} := by
        refine le_antisymm ?_
          (MeasurableSpace.generateFrom_le fun _ ⟨b, hb⟩ ↦ hb ▸ measurableSet_singleton b)
        intro U _
        have hU : U = ⋃ b ∈ U, ({b} : Set (Fin 2)) := by ext x; simp
        rw [hU]
        exact MeasurableSet.biUnion (Set.toFinite U).countable fun b _ ↦
          MeasurableSpace.measurableSet_generateFrom ⟨b, rfl⟩
      change MeasurableSpace.comap ((fun b : ShiftSpace ↦ b j) ∘ Prod.snd) inferInstance ≤ _
      rw [hfin, MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
      let K : ℕ := j.natAbs
      have hjK : j ∈ Set.Icc (-(K : ℤ)) K := ⟨by omega, by omega⟩
      let S : Finset (Set PhaseSpace) :=
        ((circleArcPartition 3 le_rfl).parts ×ˢ
          ((Finset.univ : Finset (Set.Icc (-(K : ℤ)) K → Fin 2)).filter
            fun c ↦ c ⟨j, hjK⟩ = b)).image
          fun Ac ↦ Ac.1 ×ˢ symCylinder K Ac.2
      have hpre_eq : ((fun ω : ShiftSpace ↦ ω j) ∘ Prod.snd) ⁻¹' {b} = ⋃ C ∈ S, C := by
        ext ⟨y, ω⟩
        simp only [Function.comp_apply, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
          exists_prop, S, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
          Finset.mem_univ, true_and, Prod.exists]
        constructor
        · intro hωj
          have hy_univ : y ∈ (circleArcPartition 3 le_rfl).parts.sup id := by
            rw [(circleArcPartition 3 le_rfl).sup_parts]; exact Set.mem_univ y
          rw [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion] at hy_univ
          obtain ⟨A, hA, hyA⟩ := hy_univ
          refine ⟨A ×ˢ symCylinder K (fun i ↦ ω i.1),
            ⟨A, fun i ↦ ω i.1, ⟨hA, hωj⟩, rfl⟩, hyA, fun _ ↦ rfl⟩
        · rintro ⟨_, ⟨A, c, ⟨_, hcb⟩, rfl⟩, _, hωc⟩
          exact (hωc ⟨j, hjK⟩).trans hcb
      rw [hpre_eq]
      refine MeasurableSpace.measurableSet_generateFrom ⟨3, le_rfl, K, S, ?_, rfl⟩
      intro C hC
      obtain ⟨⟨A, c⟩, hAc, rfl⟩ := Finset.mem_image.mp hC
      rw [Finset.mem_product, Finset.mem_filter] at hAc
      exact mem_parts_finpartitionProd_iff.mpr ⟨A, hAc.1, symCylinder K c,
        parts_symCylinderPartition K ▸ Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩, rfl⟩
  · rintro E ⟨M, hM, K, S, hS, rfl⟩
    exact Finset.measurableSet_biUnion S fun C hC ↦
      measurableSet_of_mem_finpartitionProd
        (fun _ h ↦ measurableSet_of_mem_circleArcPartition hM h)
        (fun _ h ↦ measurableSet_of_mem_symCylinderPartition K h) (hS hC)

end CircleArcsAndCylinders

end Papers.arxiv_2301_12409
