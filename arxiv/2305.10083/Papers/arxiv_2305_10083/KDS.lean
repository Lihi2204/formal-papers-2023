module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Sariev, Mladen Savov,
   "Characterization of exchangeable measure-valued Pólya urn sequences", arXiv:2305.10083v4,
   https://arxiv.org/abs/2305.10083, DOI: https://doi.org/10.1214/24-EJP1132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.ProductKernel
public import Papers.arxiv_2305_10083.Model
public import Papers.arxiv_2305_10083.Predictive

import PaperLib.Probability.Kernel.CondExpKernel
import Mathlib.MeasureTheory.SetAlgebra

/-!
# Sufficiency of Kernel-Based Dirichlet Conditioning for Exchangeability

This module proves the sufficiency criterion of Berti, Dreassi, Leisen, Pratelli, and Rigo (2023)
for kernel-based Dirichlet sequences as stated in Sariev and Savov (`arXiv:2305.10083v4`): a
balanced measure-valued Pólya urn sequence (MVPS) whose normalized replacement kernel agrees
$\nu$-almost everywhere with a regular conditional distribution of $\nu$ given a
sub-$\sigma$-algebra $\mathcal{G} \le \mathcal{X}$ is exchangeable, and every coordinate $X_n$ has
marginal law $\nu$.

## Main declarations

- `Papers.arxiv_2305_10083.IsMVPS.map_coord_eq_of_isBalanced_of_isRegularCondDist`:
  for a balanced MVPS with regular conditional distribution reinforcement, $P \circ X_n^{-1} = \nu$
  for every $n \in \mathbb{N}$.
- `Papers.arxiv_2305_10083.IsMVPS.exchangeable_of_isBalanced_of_isRegularCondDist` and
  `Papers.arxiv_2305_10083.IsBalancedMVPS.exchangeable_of_isRegularCondDist`:
  exchangeability of balanced MVPSs with regular conditional distribution reinforcement.

## Source correspondence

- Section 3.1, Theorem 3.5 (lines 224–226) in
  `manuscript_submit_arxiv.tex` (`arXiv:2305.10083v4`):
  `IsMVPS.exchangeable_of_isBalanced_of_isRegularCondDist`,
  `IsBalancedMVPS.exchangeable_of_isRegularCondDist`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set Filter MeasurableSpace TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2305_10083

section KDSSufficiency

variable {Ω 𝕏 : Type*} {𝒢 : MeasurableSpace 𝕏} [MeasurableSpace Ω] [m𝕏 : MeasurableSpace 𝕏]

private lemma isProbabilityMeasure_trim_of_le {ν : Measure 𝕏} [IsProbabilityMeasure ν]
    (h𝒢 : 𝒢 ≤ m𝕏) :
    @IsProbabilityMeasure 𝕏 𝒢 (ν.trim h𝒢) :=
  ⟨by rw [trim_measurableSet_eq h𝒢 (@MeasurableSet.univ 𝕏 𝒢), measure_univ]⟩

private lemma setIntegral_isRegularCondDist_eq {ν : Measure 𝕏} [IsProbabilityMeasure ν]
    (h𝒢 : 𝒢 ≤ m𝕏) {κ : Kernel[𝒢, m𝕏] 𝕏 𝕏}
    (hκ : IsRegularCondDist 𝒢 id κ ν) {A B : Set 𝕏}
    (hA : MeasurableSet[𝒢] A) (hB : MeasurableSet B) :
    ∫ x in A, (κ x).real B ∂ν = ν.real (A ∩ B) := by
  have hint_eq : ∫ x in A, (κ x).real B ∂ν =
      ∫ x in A, ν[B.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] x ∂ν :=
    setIntegral_congr_ae (h𝒢 _ hA) ((hκ.2 B hB).mono fun x hx _ ↦ hx)
  rw [hint_eq, setIntegral_condExp h𝒢 (Integrable.indicator (integrable_const 1) hB) hA,
    ← integral_indicator (h𝒢 _ hA), Set.indicator_indicator,
    integral_indicator ((h𝒢 _ hA).inter hB)]
  simp

private lemma isRegularCondDist_compProd_trim_eq_map_diag {ν : Measure 𝕏} [IsProbabilityMeasure ν]
    (h𝒢 : 𝒢 ≤ m𝕏) {κ : Kernel[𝒢, m𝕏] 𝕏 𝕏}
    (hκ : IsRegularCondDist 𝒢 id κ ν) :
    have : IsProbabilityMeasure (ν.trim h𝒢) := isProbabilityMeasure_trim_of_le h𝒢
    have : IsMarkovKernel κ := hκ.1
    (ν.trim h𝒢) ⊗ₘ κ =
      @Measure.map 𝕏 (𝕏 × 𝕏) m𝕏 (@Prod.instMeasurableSpace 𝕏 𝕏 𝒢 m𝕏) (fun x ↦ (x, x)) ν := by
  have htrim_prob : IsProbabilityMeasure (ν.trim h𝒢) := isProbabilityMeasure_trim_of_le h𝒢
  have hκm : IsMarkovKernel κ := hκ.1
  let mprod : MeasurableSpace (𝕏 × 𝕏) := @Prod.instMeasurableSpace 𝕏 𝕏 𝒢 m𝕏
  have hdiag : @Measurable 𝕏 (𝕏 × 𝕏) m𝕏 mprod (fun x ↦ (x, x)) := by
    rw [measurable_iff_comap_le]
    dsimp only [mprod, Prod.instMeasurableSpace, MeasurableSpace.prod]
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    change MeasurableSpace.comap id 𝒢 ⊔ MeasurableSpace.comap id m𝕏 ≤ m𝕏
    simp only [MeasurableSpace.comap_id]
    exact sup_le h𝒢 le_rfl
  let μ1 : @Measure (𝕏 × 𝕏) mprod := (ν.trim h𝒢) ⊗ₘ κ
  let μ2 : @Measure (𝕏 × 𝕏) mprod := @Measure.map 𝕏 (𝕏 × 𝕏) m𝕏 mprod (fun x ↦ (x, x)) ν
  have hμ1_prob : IsProbabilityMeasure μ1 :=
    ⟨by
      change ((ν.trim h𝒢) ⊗ₘ κ) Set.univ = 1
      rw [← Set.univ_prod_univ,
        Measure.compProd_apply_prod (@MeasurableSet.univ 𝕏 𝒢) MeasurableSet.univ]
      have hκ_prob : ∀ x, IsProbabilityMeasure (κ x) :=
        fun x ↦ @IsMarkovKernel.isProbabilityMeasure 𝕏 𝕏 𝒢 m𝕏 κ hκm x
      have h1 : ∀ x, κ x Set.univ = 1 := fun x ↦ @measure_univ 𝕏 m𝕏 (κ x) (hκ_prob x)
      simp [h1, @measure_univ 𝕏 𝒢 (ν.trim h𝒢) htrim_prob]⟩
  let C : Set (Set (𝕏 × 𝕏)) :=
    {S : Set (𝕏 × 𝕏) | ∃ A, MeasurableSet[𝒢] A ∧ ∃ B, MeasurableSet B ∧ S = A ×ˢ B}
  have hC_gen : @MeasurableSpace.generateFrom (𝕏 × 𝕏) C = mprod := by
    refine le_antisymm ?_ ?_
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨A, hA, B, hB, rfl⟩
      exact @MeasurableSet.prod 𝕏 𝕏 𝒢 m𝕏 A B hA hB
    · refine sup_le ?_ ?_
      · rintro _ ⟨A, hA, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨A, hA, Set.univ, MeasurableSet.univ, by ext ⟨x, y⟩; simp⟩
      · rintro _ ⟨B, hB, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, @MeasurableSet.univ 𝕏 𝒢, B, hB, by ext ⟨x, y⟩; simp⟩
  have hC_pi : IsPiSystem C := by
    rintro _ ⟨A1, hA1, B1, hB1, rfl⟩ _ ⟨A2, hA2, B2, hB2, rfl⟩ _
    exact ⟨A1 ∩ A2, @MeasurableSet.inter 𝕏 𝒢 _ _ hA1 hA2, B1 ∩ B2, hB1.inter hB2,
      Set.prod_inter_prod⟩
  refine ext_of_generate_finite C hC_gen.symm hC_pi ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    have hm1 : μ1 (A ×ˢ B) < ∞ := measure_lt_top μ1 _
    have hm2 : μ2 (A ×ˢ B) < ∞ := by
      change (@Measure.map 𝕏 (𝕏 × 𝕏) m𝕏 mprod (fun x ↦ (x, x)) ν) (A ×ˢ B) < ∞
      rw [Measure.map_apply (mβ := mprod) hdiag (@MeasurableSet.prod 𝕏 𝕏 𝒢 m𝕏 A B hA hB)]
      exact measure_lt_top ν _
    rw [← ENNReal.toReal_eq_toReal_iff' hm1.ne hm2.ne]
    have h1_real : (μ1 (A ×ˢ B)).toReal = ν.real (A ∩ B) := by
      have hm_κ : Measurable[𝒢] (fun x ↦ κ x B) := @Kernel.measurable_coe 𝕏 𝕏 𝒢 m𝕏 κ B hB
      have hκ_prob : ∀ x, IsProbabilityMeasure (κ x) :=
        fun x ↦ @IsMarkovKernel.isProbabilityMeasure 𝕏 𝕏 𝒢 m𝕏 κ hκm x
      change (((ν.trim h𝒢) ⊗ₘ κ) (A ×ˢ B)).toReal = _
      rw [Measure.compProd_apply_prod hA hB, setLIntegral_trim h𝒢 hm_κ hA]
      have hint_eq : (∫⁻ x in A, κ x B ∂ν).toReal = ∫ x in A, (κ x).real B ∂ν := by
        rw [← integral_toReal (hm_κ.mono h𝒢 le_rfl).aemeasurable.restrict
          (Eventually.of_forall fun x ↦ by
            have := hκ_prob x
            exact measure_lt_top (κ x) B)]
        rfl
      rw [hint_eq, setIntegral_isRegularCondDist_eq h𝒢 hκ hA hB]
    have h2_real : (μ2 (A ×ˢ B)).toReal = ν.real (A ∩ B) := by
      change ((@Measure.map 𝕏 (𝕏 × 𝕏) m𝕏 mprod (fun x ↦ (x, x)) ν) (A ×ˢ B)).toReal = _
      rw [Measure.map_apply (mβ := mprod) hdiag (@MeasurableSet.prod 𝕏 𝕏 𝒢 m𝕏 A B hA hB)]
      have hpre : (fun x : 𝕏 ↦ (x, x)) ⁻¹' (A ×ˢ B) = A ∩ B := by ext x; simp
      rw [hpre, measureReal_def]
    exact h1_real.trans h2_real.symm
  · have hm_pre : (fun x : 𝕏 ↦ (x, x)) ⁻¹' Set.univ = Set.univ := rfl
    rw [measure_univ]
    change (1 : ℝ≥0∞) = (@Measure.map 𝕏 (𝕏 × 𝕏) m𝕏 mprod (fun x ↦ (x, x)) ν) Set.univ
    rw [Measure.map_apply (mβ := mprod) hdiag (@MeasurableSet.univ (𝕏 × 𝕏) mprod),
      hm_pre, measure_univ]

private lemma integral_mul_kernel_eq_of_isRegularCondDist {ν : Measure 𝕏} [IsProbabilityMeasure ν]
    (h𝒢 : 𝒢 ≤ m𝕏) {κ : Kernel[𝒢, m𝕏] 𝕏 𝕏}
    (hκ : IsRegularCondDist 𝒢 id κ ν) {g F : 𝕏 → ℝ}
    (hg : StronglyMeasurable[𝒢] g) (hg_bdd : ∀ x, |g x| ≤ 1)
    (hF : StronglyMeasurable F) (hF_bdd : ∀ x, |F x| ≤ 1) :
    ∫ x, g x * (∫ y, F y ∂(κ x)) ∂ν = ∫ x, g x * F x ∂ν := by
  let mprod : MeasurableSpace (𝕏 × 𝕏) := @Prod.instMeasurableSpace 𝕏 𝕏 𝒢 m𝕏
  have hκm : IsMarkovKernel κ := hκ.1
  have htrim_prob : IsProbabilityMeasure (ν.trim h𝒢) := isProbabilityMeasure_trim_of_le h𝒢
  let μ1 : @Measure (𝕏 × 𝕏) mprod := (ν.trim h𝒢) ⊗ₘ κ
  let μ2 : @Measure (𝕏 × 𝕏) mprod := @Measure.map 𝕏 (𝕏 × 𝕏) m𝕏 mprod (fun x ↦ (x, x)) ν
  have hμ_eq : μ1 = μ2 := isRegularCondDist_compProd_trim_eq_map_diag h𝒢 hκ
  have hdiag : @Measurable 𝕏 (𝕏 × 𝕏) m𝕏 mprod (fun x ↦ (x, x)) := by
    rw [measurable_iff_comap_le]
    dsimp only [mprod, Prod.instMeasurableSpace, MeasurableSpace.prod]
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    change MeasurableSpace.comap id 𝒢 ⊔ MeasurableSpace.comap id m𝕏 ≤ m𝕏
    simp only [MeasurableSpace.comap_id]
    exact sup_le h𝒢 le_rfl
  let H : 𝕏 × 𝕏 → ℝ := fun z ↦ g z.1 * F z.2
  have hH_meas : @StronglyMeasurable (𝕏 × 𝕏) ℝ _ mprod H := by
    have h1 : @StronglyMeasurable (𝕏 × 𝕏) ℝ _ mprod (fun z ↦ g z.1) :=
      hg.comp_measurable (@measurable_fst 𝕏 𝕏 𝒢 m𝕏)
    have h2 : @StronglyMeasurable (𝕏 × 𝕏) ℝ _ mprod (fun z ↦ F z.2) :=
      hF.comp_measurable (@measurable_snd 𝕏 𝕏 𝒢 m𝕏)
    exact h1.mul h2
  have hH_bdd : ∀ z, ‖H z‖ ≤ 1 := fun ⟨x, y⟩ ↦ by
    simpa [H, Real.norm_eq_abs, abs_mul] using mul_le_mul (hg_bdd x) (hF_bdd y) (abs_nonneg _)
      (by norm_num)
  have hμ1_prob : IsProbabilityMeasure μ1 :=
    ⟨by
      rw [hμ_eq]
      change (@Measure.map 𝕏 (𝕏 × 𝕏) m𝕏 mprod (fun x ↦ (x, x)) ν) Set.univ = 1
      rw [Measure.map_apply (mβ := mprod) hdiag (@MeasurableSet.univ (𝕏 × 𝕏) mprod)]
      exact measure_univ⟩
  have hH_int1 : Integrable H μ1 :=
    Integrable.of_mem_Icc (-1) 1 hH_meas.aemeasurable
      (Eventually.of_forall fun z ↦ abs_le.mp (by simpa [Real.norm_eq_abs] using hH_bdd z))
  have h_comp : ∫ z, H z ∂μ1 = ∫ x, (∫ y, H (x, y) ∂(κ x)) ∂(ν.trim h𝒢) :=
    Measure.integral_compProd hH_int1
  have h_map : ∫ z, H z ∂μ2 = ∫ x, g x * F x ∂ν :=
    @integral_map 𝕏 ℝ _ _ m𝕏 ν (𝕏 × 𝕏) mprod (fun x ↦ (x, x)) hdiag.aemeasurable H
      hH_meas.aestronglyMeasurable
  have hinner_sm : StronglyMeasurable[𝒢] (fun x ↦ ∫ y, H (x, y) ∂(κ x)) := by
    have hF_prod : @StronglyMeasurable (𝕏 × 𝕏) ℝ _ mprod (fun z ↦ F z.2) :=
      hF.comp_measurable (@measurable_snd 𝕏 𝕏 𝒢 m𝕏)
    have hm_int : StronglyMeasurable[𝒢] (fun x ↦ g x * ∫ y, F y ∂(κ x)) :=
      hg.mul (MeasureTheory.StronglyMeasurable.integral_kernel_prod_right' (κ := κ) hF_prod)
    have hfun_eq : (fun x ↦ ∫ y, H (x, y) ∂(κ x)) = fun x ↦ g x * ∫ y, F y ∂(κ x) := by
      ext x; dsimp only [H]; exact integral_const_mul _ _
    rwa [hfun_eq]
  have h_trim :
      ∫ x, (∫ y, H (x, y) ∂(κ x)) ∂(ν.trim h𝒢) = ∫ x, ∫ y, H (x, y) ∂(κ x) ∂ν :=
    (integral_trim h𝒢 hinner_sm).symm
  have h_lhs_eq : ∫ x, ∫ y, H (x, y) ∂(κ x) ∂ν = ∫ x, g x * (∫ y, F y ∂(κ x)) ∂ν := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [H]
    exact integral_const_mul _ _
  rw [← h_lhs_eq, ← h_trim, ← h_comp, hμ_eq, h_map]

private lemma isRegularCondDist_symm {ν : Measure 𝕏} [IsProbabilityMeasure ν]
    (h𝒢 : 𝒢 ≤ m𝕏) {κ : Kernel[𝒢, m𝕏] 𝕏 𝕏}
    (hκ : IsRegularCondDist 𝒢 id κ ν) {A B : Set 𝕏} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫ x in A, (κ x).real B ∂ν = ∫ y in B, (κ y).real A ∂ν := by
  let fA : 𝕏 → ℝ := A.indicator (fun _ ↦ 1)
  let fB : 𝕏 → ℝ := B.indicator (fun _ ↦ 1)
  have hfA_lp : MemLp fA 2 ν :=
    MemLp.of_bound
      (Measurable.stronglyMeasurable (measurable_const.indicator hA)).aestronglyMeasurable
      1 (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ A <;> simp [fA, hx])
  have hfB_lp : MemLp fB 2 ν :=
    MemLp.of_bound
      (Measurable.stronglyMeasurable (measurable_const.indicator hB)).aestronglyMeasurable
      1 (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ B <;> simp [fB, hx])
  have hleft : ∫ x in A, (κ x).real B ∂ν = ∫ x, ν[fA | 𝒢] x * ν[fB | 𝒢] x ∂ν := by
    have h1 : ∫ x in A, (κ x).real B ∂ν = ∫ x, fA x * (κ x).real B ∂ν := by
      rw [← integral_indicator hA]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ A <;> simp [fA, hx]
    have h2 : ∫ x, fA x * (κ x).real B ∂ν = ∫ x, fA x * ν[fB | 𝒢] x ∂ν :=
      integral_congr_ae ((hκ.2 B hB).mono fun x hx ↦ by
        dsimp only
        rw [show (κ x).real B = (fun ω ↦ (κ ω).real B) x from rfl, hx]; rfl)
    have h3 : ∫ x, fA x * ν[fB | 𝒢] x ∂ν = ∫ x, ν[fA | 𝒢] x * ν[fB | 𝒢] x ∂ν :=
      (integral_condExp_mul_eq h𝒢 hfA_lp (hfB_lp.condExp (p := 2) one_le_two)
        stronglyMeasurable_condExp.aestronglyMeasurable).symm
    exact h1.trans (h2.trans h3)
  have hright : ∫ y in B, (κ y).real A ∂ν = ∫ x, ν[fB | 𝒢] x * ν[fA | 𝒢] x ∂ν := by
    have h1 : ∫ y in B, (κ y).real A ∂ν = ∫ y, fB y * (κ y).real A ∂ν := by
      rw [← integral_indicator hB]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ B <;> simp [fB, hy]
    have h2 : ∫ y, fB y * (κ y).real A ∂ν = ∫ y, fB y * ν[fA | 𝒢] y ∂ν :=
      integral_congr_ae ((hκ.2 A hA).mono fun y hy ↦ by
        dsimp only
        rw [show (κ y).real A = (fun ω ↦ (κ ω).real A) y from rfl, hy]; rfl)
    have h3 : ∫ y, fB y * ν[fA | 𝒢] y ∂ν = ∫ y, ν[fB | 𝒢] y * ν[fA | 𝒢] y ∂ν :=
      (integral_condExp_mul_eq h𝒢 hfB_lp (hfA_lp.condExp (p := 2) one_le_two)
        stronglyMeasurable_condExp.aestronglyMeasurable).symm
    exact h1.trans (h2.trans h3)
  rw [hleft, hright]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)

private lemma isRegularCondDist_iter_symm {ν : Measure 𝕏} [IsProbabilityMeasure ν]
    (h𝒢 : 𝒢 ≤ m𝕏) {κ : Kernel[𝒢, m𝕏] 𝕏 𝕏}
    (hκ : IsRegularCondDist 𝒢 id κ ν) {A B : Set 𝕏} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∀ᵐ x ∂ν, (∫ y in A, (κ y).real B ∂(κ x)) = ∫ y in B, (κ y).real A ∂(κ x) := by
  have hκm : IsMarkovKernel κ := hκ.1
  have hκ_prob : ∀ x, IsProbabilityMeasure (κ x) :=
    fun x ↦ @IsMarkovKernel.isProbabilityMeasure 𝕏 𝕏 𝒢 m𝕏 κ hκm x
  let mprod : MeasurableSpace (𝕏 × 𝕏) := @Prod.instMeasurableSpace 𝕏 𝕏 𝒢 m𝕏
  let φ : 𝕏 → ℝ := fun x ↦ ∫ y in A, (κ y).real B ∂(κ x)
  let ψ : 𝕏 → ℝ := fun x ↦ ∫ y in B, (κ y).real A ∂(κ x)
  have hκB_sm : StronglyMeasurable (fun y ↦ (κ y).real B) :=
    (((@Kernel.measurable_coe 𝕏 𝕏 𝒢 m𝕏 κ B hB).mono h𝒢 le_rfl).ennreal_toReal).stronglyMeasurable
  have hκA_sm : StronglyMeasurable (fun y ↦ (κ y).real A) :=
    (((@Kernel.measurable_coe 𝕏 𝕏 𝒢 m𝕏 κ A hA).mono h𝒢 le_rfl).ennreal_toReal).stronglyMeasurable
  have hFA_sm : StronglyMeasurable (A.indicator fun y ↦ (κ y).real B) := hκB_sm.indicator hA
  have hFB_sm : StronglyMeasurable (B.indicator fun y ↦ (κ y).real A) := hκA_sm.indicator hB
  have hφ_sm : StronglyMeasurable[𝒢] φ := by
    have hFA_prod : @StronglyMeasurable (𝕏 × 𝕏) ℝ _ mprod
        (fun z ↦ A.indicator (fun y ↦ (κ y).real B) z.2) :=
      hFA_sm.comp_measurable (@measurable_snd 𝕏 𝕏 𝒢 m𝕏)
    have h1 : StronglyMeasurable[𝒢]
        (fun x ↦ ∫ y, A.indicator (fun z ↦ (κ z).real B) y ∂(κ x)) :=
      MeasureTheory.StronglyMeasurable.integral_kernel_prod_right' (κ := κ) hFA_prod
    have hfun : φ = fun x ↦ ∫ y, A.indicator (fun z ↦ (κ z).real B) y ∂(κ x) :=
      funext fun _ ↦ (integral_indicator hA).symm
    rwa [hfun]
  have hψ_sm : StronglyMeasurable[𝒢] ψ := by
    have hFB_prod : @StronglyMeasurable (𝕏 × 𝕏) ℝ _ mprod
        (fun z ↦ B.indicator (fun y ↦ (κ y).real A) z.2) :=
      hFB_sm.comp_measurable (@measurable_snd 𝕏 𝕏 𝒢 m𝕏)
    have h1 : StronglyMeasurable[𝒢]
        (fun x ↦ ∫ y, B.indicator (fun z ↦ (κ z).real A) y ∂(κ x)) :=
      MeasureTheory.StronglyMeasurable.integral_kernel_prod_right' (κ := κ) hFB_prod
    have hfun : ψ = fun x ↦ ∫ y, B.indicator (fun z ↦ (κ z).real A) y ∂(κ x) :=
      funext fun _ ↦ (integral_indicator hB).symm
    rwa [hfun]
  have hφ_bdd : ∀ x, |φ x| ≤ 1 := fun x ↦ by
    have := hκ_prob x
    calc |φ x| ≤ ∫ y in A, |(κ y).real B| ∂(κ x) := abs_integral_le_integral_abs
      _ ≤ ∫ _ in A, (1 : ℝ) ∂(κ x) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const 1).integrableOn (Eventually.of_forall fun y ↦ ?_)
          have := hκ_prob y
          dsimp only
          rw [abs_of_nonneg measureReal_nonneg]
          exact measureReal_le_one
      _ = (κ x).real A := by simp
      _ ≤ 1 := measureReal_le_one
  have hψ_bdd : ∀ x, |ψ x| ≤ 1 := fun x ↦ by
    have := hκ_prob x
    calc |ψ x| ≤ ∫ y in B, |(κ y).real A| ∂(κ x) := abs_integral_le_integral_abs
      _ ≤ ∫ _ in B, (1 : ℝ) ∂(κ x) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const 1).integrableOn (Eventually.of_forall fun y ↦ ?_)
          have := hκ_prob y
          dsimp only
          rw [abs_of_nonneg measureReal_nonneg]
          exact measureReal_le_one
      _ = (κ x).real B := by simp
      _ ≤ 1 := measureReal_le_one
  have hφ_sm_m𝕏 : StronglyMeasurable φ := hφ_sm.mono h𝒢
  have hψ_sm_m𝕏 : StronglyMeasurable ψ := hψ_sm.mono h𝒢
  have hφ_int : Integrable φ ν :=
    Integrable.of_mem_Icc (-1) 1 hφ_sm_m𝕏.aemeasurable
      (Eventually.of_forall fun x ↦ abs_le.mp (hφ_bdd x))
  have hψ_int : Integrable ψ ν :=
    Integrable.of_mem_Icc (-1) 1 hψ_sm_m𝕏.aemeasurable
      (Eventually.of_forall fun x ↦ abs_le.mp (hψ_bdd x))
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ ↦ hφ_int.integrableOn) (fun _ _ _ ↦ hψ_int.integrableOn) fun C hC _ ↦ ?_
  have hset_eq : ∀ (D1 D2 : Set 𝕏), MeasurableSet D1 → MeasurableSet D2 →
      ∫ x in C, (∫ y in D1, (κ y).real D2 ∂(κ x)) ∂ν =
        ∫ x, ν[C.indicator (fun _ ↦ 1) | 𝒢] x *
          ν[D1.indicator (fun _ ↦ 1) | 𝒢] x *
          ν[D2.indicator (fun _ ↦ 1) | 𝒢] x ∂ν := by
    intro D1 D2 hD1 hD2
    let fC : 𝕏 → ℝ := C.indicator (fun _ ↦ 1)
    let f1 : 𝕏 → ℝ := D1.indicator (fun _ ↦ 1)
    let f2 : 𝕏 → ℝ := D2.indicator (fun _ ↦ 1)
    let Φ : 𝕏 → ℝ := fun x ↦ ∫ y in D1, (κ y).real D2 ∂(κ x)
    have hF12_sm : StronglyMeasurable (D1.indicator fun y ↦ (κ y).real D2) := by
      have hm := ((@Kernel.measurable_coe 𝕏 𝕏 𝒢 m𝕏 κ D2 hD2).mono h𝒢 le_rfl).ennreal_toReal
      exact hm.stronglyMeasurable.indicator hD1
    have hΦ_sm : StronglyMeasurable[𝒢] Φ := by
      have hF_prod : @StronglyMeasurable (𝕏 × 𝕏) ℝ _ mprod
          (fun z ↦ D1.indicator (fun y ↦ (κ y).real D2) z.2) :=
        hF12_sm.comp_measurable (@measurable_snd 𝕏 𝕏 𝒢 m𝕏)
      have h1 : StronglyMeasurable[𝒢]
          (fun x ↦ ∫ y, D1.indicator (fun z ↦ (κ z).real D2) y ∂(κ x)) :=
        MeasureTheory.StronglyMeasurable.integral_kernel_prod_right' (κ := κ) hF_prod
      have hfun : Φ = fun x ↦ ∫ y, D1.indicator (fun z ↦ (κ z).real D2) y ∂(κ x) :=
        funext fun _ ↦ (integral_indicator hD1).symm
      rwa [hfun]
    have hΦ_bdd : ∀ x, |Φ x| ≤ 1 := fun x ↦ by
      have := hκ_prob x
      calc |Φ x| ≤ ∫ y in D1, |(κ y).real D2| ∂(κ x) := abs_integral_le_integral_abs
        _ ≤ ∫ _ in D1, (1 : ℝ) ∂(κ x) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (integrable_const 1).integrableOn (Eventually.of_forall fun y ↦ ?_)
            have := hκ_prob y
            dsimp only
            rw [abs_of_nonneg measureReal_nonneg]
            exact measureReal_le_one
        _ = (κ x).real D1 := by simp
        _ ≤ 1 := measureReal_le_one
    have hfC_lp : MemLp fC 2 ν :=
      MemLp.of_bound
        (Measurable.stronglyMeasurable (measurable_const.indicator hC)).aestronglyMeasurable
        1 (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ C <;> simp [fC, hx])
    have hf1_lp : MemLp f1 2 ν :=
      MemLp.of_bound
        (Measurable.stronglyMeasurable (measurable_const.indicator hD1)).aestronglyMeasurable
        1 (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ D1 <;> simp [f1, hx])
    have hΦ_lp : MemLp Φ 2 ν :=
      MemLp.of_bound (hΦ_sm.mono h𝒢).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hΦ_bdd x)
    have hgC_bdd : ∀ x, |max (-1) (min 1 (ν[fC | 𝒢] x))| ≤ 1 := fun x ↦ by
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hgC_ae : ν[fC | 𝒢] =ᵐ[ν] fun x ↦ max (-1) (min 1 (ν[fC | 𝒢] x)) := by
      have h0 : ∀ᵐ x ∂ν, 0 ≤ ν[fC | 𝒢] x :=
        condExp_nonneg
          (Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) x)
      have h1 : ∀ᵐ x ∂ν, ν[fC | 𝒢] x ≤ 1 := by
        have hle : fC ≤ᵐ[ν] fun _ ↦ (1 : ℝ) :=
          Eventually.of_forall fun x ↦
            Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ by norm_num)
        filter_upwards [condExp_mono (Integrable.indicator (integrable_const 1) hC)
          (integrable_const 1) hle] with x hx
        have hc1 : (ν[fun _ ↦ (1 : ℝ) | 𝒢]) x = 1 := by rw [condExp_const h𝒢]
        rwa [hc1] at hx
      filter_upwards [h0, h1] with x hx0 hx1
      rw [min_eq_right hx1, max_eq_right (by linarith)]
    let gC : 𝕏 → ℝ := fun x ↦ max (-1) (min 1 (ν[fC | 𝒢] x))
    have hgC_sm : StronglyMeasurable[𝒢] gC :=
      (continuous_const.max (continuous_const.min continuous_id)).comp_stronglyMeasurable
        stronglyMeasurable_condExp
    have hF_bdd : ∀ y, |(D1.indicator fun y ↦ (κ y).real D2) y| ≤ 1 := fun y ↦ by
      have := hκ_prob y
      by_cases hy : y ∈ D1
      · simp [hy, abs_of_nonneg measureReal_nonneg, measureReal_le_one]
      · simp [hy]
    have hstep1 : ∫ x in C, Φ x ∂ν = ∫ x, ν[fC | 𝒢] x * Φ x ∂ν := by
      have h1 : ∫ x in C, Φ x ∂ν = ∫ x, fC x * Φ x ∂ν := by
        rw [← integral_indicator hC]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ C <;> simp [fC, hx]
      rw [h1]
      exact (integral_condExp_mul_eq h𝒢 hfC_lp hΦ_lp hΦ_sm.aestronglyMeasurable).symm
    have hstep2 : ∫ x, ν[fC | 𝒢] x * Φ x ∂ν =
        ∫ x, gC x * (D1.indicator fun y ↦ (κ y).real D2) x ∂ν := by
      have hae1 : ∫ x, ν[fC | 𝒢] x * Φ x ∂ν = ∫ x, gC x * Φ x ∂ν :=
        integral_congr_ae (hgC_ae.mono fun x hx ↦ by dsimp only; rw [hx])
      have hae2 : ∫ x, gC x * Φ x ∂ν =
          ∫ x, gC x * (∫ y, (D1.indicator fun z ↦ (κ z).real D2) y ∂(κ x)) ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [Φ]
        rw [integral_indicator hD1]
      rw [hae1, hae2]
      exact integral_mul_kernel_eq_of_isRegularCondDist h𝒢 hκ hgC_sm hgC_bdd hF12_sm hF_bdd
    have hstep3 : ∫ x, gC x * (D1.indicator fun y ↦ (κ y).real D2) x ∂ν =
        ∫ x, ν[fC | 𝒢] x * ν[f1 | 𝒢] x * ν[f2 | 𝒢] x ∂ν := by
      have hκ2_ae := hκ.2 D2 hD2
      have hsub1 : ∫ x, gC x * (D1.indicator fun y ↦ (κ y).real D2) x ∂ν =
          ∫ x, (ν[fC | 𝒢] x * ν[f2 | 𝒢] x) * f1 x ∂ν := by
        refine integral_congr_ae ((hgC_ae.and hκ2_ae).mono fun x ⟨hxc, hx2⟩ ↦ ?_)
        have hxc' : gC x = ν[fC | 𝒢] x := hxc.symm
        have hx2' : (κ x).real D2 = ν[f2 | 𝒢] x := hx2
        dsimp only
        rw [hxc']
        by_cases hx : x ∈ D1 <;> simp [f1, hx, hx2']
      have hgC2_lp : MemLp (fun x ↦ ν[fC | 𝒢] x * ν[f2 | 𝒢] x) 2 ν := by
        refine MemLp.of_bound
          ((stronglyMeasurable_condExp.mul stronglyMeasurable_condExp).mono h𝒢).aestronglyMeasurable
          1 ?_
        have hg2_ae : ν[f2 | 𝒢] =ᵐ[ν] fun x ↦ (κ x).real D2 := hκ2_ae.symm
        filter_upwards [hgC_ae, hg2_ae] with x hxc hx2
        have := hκ_prob x
        have hb1 : |ν[fC | 𝒢] x| ≤ 1 := by rw [hxc]; exact hgC_bdd x
        have hb2 : |ν[f2 | 𝒢] x| ≤ 1 := by
          rw [hx2, abs_of_nonneg measureReal_nonneg]
          exact measureReal_le_one
        simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul hb1 hb2 (abs_nonneg _) (by norm_num)
      rw [hsub1]
      have hce := (integral_condExp_mul_eq h𝒢 hf1_lp hgC2_lp
        (stronglyMeasurable_condExp.mul stronglyMeasurable_condExp).aestronglyMeasurable).symm
      calc ∫ x, (ν[fC | 𝒢] x * ν[f2 | 𝒢] x) * f1 x ∂ν
          = ∫ x, f1 x * (ν[fC | 𝒢] x * ν[f2 | 𝒢] x) ∂ν :=
            integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
        _ = ∫ x, ν[f1 | 𝒢] x * (ν[fC | 𝒢] x * ν[f2 | 𝒢] x) ∂ν := hce
        _ = ∫ x, ν[fC | 𝒢] x * ν[f1 | 𝒢] x * ν[f2 | 𝒢] x ∂ν :=
            integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    exact hstep1.trans (hstep2.trans hstep3)
  rw [hset_eq A B hA hB, hset_eq B A hB hA]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

/-- For a balanced MVPS whose normalized replacement kernel agrees $\nu$-almost everywhere with a
regular conditional distribution $\kappa$ of $\nu$ given a sub-$\sigma$-algebra $\mathcal{G}$, every
coordinate $X_n$ has marginal law $\nu$ under $P$. -/
theorem IsMVPS.map_coord_eq_of_isBalanced_of_isRegularCondDist
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hbal : IsBalancedKernel ν R)
    (h𝒢 : 𝒢 ≤ m𝕏) {κ : Kernel[𝒢, m𝕏] 𝕏 𝕏}
    (hκ : IsRegularCondDist 𝒢 id κ ν) (hRκ : ∀ᵐ x ∂ν, normalizeKernel R x = κ x) (n : ℕ) :
    P.map (X n) = ν := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hκ_prob : ∀ x, IsProbabilityMeasure (κ x) :=
    fun x ↦ @IsMarkovKernel.isProbabilityMeasure 𝕏 𝕏 𝒢 m𝕏 κ hκ.1 x
  rcases isBalancedKernel_iff.mp hbal with ⟨m, hm_pos, hm_ae⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · exact h.hasLaw_zero.map_eq
    · have hae_i : ∀ i : Fin (n + 1), ∀ᵐ ω ∂P,
          normalizeKernel R (X i.1 ω) = κ (X i.1 ω) ∧
            (R (X i.1 ω)).real Set.univ = m := by
        intro i
        have hmap_i : P.map (X i.1) = ν := ih i.1 i.isLt
        have hpair_ae : ∀ᵐ x ∂ν, normalizeKernel R x = κ x ∧ (R x).real Set.univ = m :=
          hRκ.and hm_ae
        exact ae_of_ae_map (h.measurable_coord i.1).aemeasurable (by rwa [hmap_i])
      have hae_all : ∀ᵐ ω ∂P, ∀ i : Fin (n + 1),
          normalizeKernel R (X i.1 ω) = κ (X i.1 ω) ∧
            (R (X i.1 ω)).real Set.univ = m := ae_all_iff.mpr hae_i
      ext B hB
      have hm_κ : Measurable fun x : 𝕏 ↦ (κ x).real B :=
        ((@Kernel.measurable_coe 𝕏 𝕏 𝒢 m𝕏 κ B hB).mono h𝒢 le_rfl).ennreal_toReal
      have hint_κ : ∀ i : Fin (n + 1), ∫ ω, (κ (X i.1 ω)).real B ∂P = ν.real B := by
        intro i
        rw [← integral_map (h.measurable_coord i.1).aemeasurable hm_κ.aestronglyMeasurable,
          ih i.1 i.isLt]
        have hce : ∫ x, (κ x).real B ∂ν = ∫ x, ν[B.indicator (fun _ ↦ 1) | 𝒢] x ∂ν :=
          integral_congr_ae (hκ.2 B hB)
        rw [hce, integral_condExp h𝒢, integral_indicator hB]
        simp
      have hce_eq : P⟦X (n + 1) ⁻¹' B | prefixSigma X (n + 1)⟧ =ᵐ[P]
          fun ω ↦ (θ * ν.real B + m * ∑ i : Fin (n + 1), (κ (X i.1 ω)).real B) /
            (θ + (n + 1 : ℝ) * m) := by
        have h1 := h.condExp_eq (Nat.succ_pos n) hB
        filter_upwards [h1, hae_all] with ω hω hall
        rw [hω, mvpsPredictiveKernel_real_apply h.theta_pos ν
          h.isReplacementKernel.isFiniteMeasure (n + 1) (prefixTuple X (n + 1) ω) B]
        have hnum : (∑ i : Fin (n + 1), (R (X i.1 ω)).real B) =
            m * ∑ i : Fin (n + 1), (κ (X i.1 ω)).real B := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hni := (hall i).1
          have hmi := (hall i).2
          have hnorm := congrArg (fun μ : Measure 𝕏 ↦ μ.real B) hni
          rw [normalizeKernel_real_apply, hmi, div_eq_iff hm_pos.ne'] at hnorm
          linarith
        have hden : (∑ i : Fin (n + 1), (R (X i.1 ω)).real Set.univ) = (n + 1 : ℝ) * m := by
          calc (∑ i : Fin (n + 1), (R (X i.1 ω)).real Set.univ) =
              ∑ _ : Fin (n + 1), m := Finset.sum_congr rfl fun i _ ↦ (hall i).2
            _ = (n + 1 : ℝ) * m := by simp
        simp only [prefixTuple_apply]
        rw [hnum, hden]
      have hreal : (P.map (X (n + 1))).real B = ν.real B := by
        rw [measureReal_def, Measure.map_apply (h.measurable_coord (n + 1)) hB, ← measureReal_def]
        have hP_lhs : P.real (X (n + 1) ⁻¹' B) =
            ∫ ω, (P⟦X (n + 1) ⁻¹' B | prefixSigma X (n + 1)⟧) ω ∂P := by
          rw [integral_condExp (prefixSigma_le h.measurable_coord (n + 1)),
            integral_indicator ((h.measurable_coord (n + 1)) hB)]
          simp
        have hint_rhs : ∫ ω, (θ * ν.real B + m * ∑ i : Fin (n + 1), (κ (X i.1 ω)).real B) /
            (θ + (n + 1 : ℝ) * m) ∂P = ν.real B := by
          have hint_i : ∀ i : Fin (n + 1),
              Integrable (fun ω ↦ (κ (X i.1 ω)).real B) P := fun i ↦
            Integrable.of_mem_Icc 0 1 (hm_κ.comp (h.measurable_coord i.1)).aemeasurable
              (Eventually.of_forall fun ω ↦ by
                have := hκ_prob (X i.1 ω)
                exact ⟨measureReal_nonneg, measureReal_le_one⟩)
          have hint_sum :
              ∫ ω, (∑ i : Fin (n + 1), (κ (X i.1 ω)).real B) ∂P = (n + 1 : ℝ) * ν.real B := by
            rw [integral_finsetSum _ fun i _ ↦ hint_i i]
            simp only [hint_κ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one]
          have hint_num :
              Integrable (fun ω ↦ ∑ i : Fin (n + 1), (κ (X i.1 ω)).real B) P :=
            integrable_finsetSum _ fun i _ ↦ hint_i i
          rw [integral_div, integral_add (integrable_const _) (hint_num.const_mul m),
            integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul,
            hint_sum]
          have hθ_pos := h.theta_pos
          have hden_pos : 0 < θ + (n + 1 : ℝ) * m := by positivity
          rw [div_eq_iff hden_pos.ne']
          ring
        rw [hP_lhs, integral_congr_ae hce_eq, hint_rhs]
      have : IsProbabilityMeasure (P.map (X (n + 1))) :=
        ⟨by rw [Measure.map_apply (h.measurable_coord (n + 1)) MeasurableSet.univ]; simp⟩
      rwa [measureReal_def, measureReal_def,
        ENNReal.toReal_eq_toReal_iff' (measure_ne_top (P.map (X (n + 1))) B)
          (measure_ne_top ν B)] at hreal

/-- **Sufficiency of KDS conditioning for exchangeability** (Berti, Dreassi, Leisen, Pratelli,
and Rigo, 2023):
a balanced $\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space $\mathbb{X}$ whose normalized
replacement kernel `normalizeKernel R` agrees $\nu$-almost everywhere with a regular conditional
distribution $\kappa$ of $\nu$ given a sub-$\sigma$-algebra $\mathcal{G} \le \mathcal{X}$ is
exchangeable. -/
theorem IsMVPS.exchangeable_of_isBalanced_of_isRegularCondDist [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hbal : IsBalancedKernel ν R)
    (h𝒢 : 𝒢 ≤ m𝕏) {κ : Kernel[𝒢, m𝕏] 𝕏 𝕏}
    (hκ : IsRegularCondDist 𝒢 id κ ν) (hRκ : ∀ᵐ x ∂ν, normalizeKernel R x = κ x) :
    TauCeti.Probability.Exchangeable P X := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have : Nonempty 𝕏 := h.nonempty_state
  have hθ_pos := h.theta_pos
  have hκ_prob : ∀ x, IsProbabilityMeasure (κ x) :=
    fun x ↦ @IsMarkovKernel.isProbabilityMeasure 𝕏 𝕏 𝒢 m𝕏 κ hκ.1 x
  rcases isBalancedKernel_iff.mp hbal with ⟨m, hm_pos, hm_ae⟩
  have hmarg : ∀ k, P.map (X k) = ν :=
    fun k ↦ h.map_coord_eq_of_isBalanced_of_isRegularCondDist hbal h𝒢 hκ hRκ k
  refine (h.exchangeable_iff_twoStep_symm).mpr ⟨?_, ?_⟩
  · let C₁ : Set (Set 𝕏) := insert Set.univ (countableGeneratingSet 𝕏)
    have hC₁_meas : ∀ A ∈ C₁, MeasurableSet A := by
      rintro A (rfl | hA)
      · exact MeasurableSet.univ
      · exact measurableSet_countableGeneratingSet hA
    have hC₁_gen : MeasurableSpace.generateFrom C₁ = m𝕏 := by
      refine le_antisymm (MeasurableSpace.generateFrom_le hC₁_meas) ?_
      rw [← generateFrom_countableGeneratingSet (α := 𝕏)]
      exact MeasurableSpace.generateFrom_mono (Set.subset_insert Set.univ _)
    have hgen_rect :
        MeasurableSpace.generateFrom {S : Set (𝕏 × 𝕏) | ∃ A ∈ generateSetAlgebra C₁,
          ∃ B ∈ generateSetAlgebra C₁, S = A ×ˢ B} =
          (inferInstance : MeasurableSpace (𝕏 × 𝕏)) := by
      refine le_antisymm ?_ ?_
      · refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨A, hA, B, hB, rfl⟩
        have hAm : MeasurableSet A := by
          rw [← hC₁_gen, ← generateFrom_generateSetAlgebra_eq (𝒜 := C₁)]
          exact MeasurableSpace.measurableSet_generateFrom hA
        have hBm : MeasurableSet B := by
          rw [← hC₁_gen, ← generateFrom_generateSetAlgebra_eq (𝒜 := C₁)]
          exact MeasurableSpace.measurableSet_generateFrom hB
        exact hAm.prod hBm
      · refine sup_le ?_ ?_
        · change MeasurableSpace.comap Prod.fst m𝕏 ≤ _
          rw [← hC₁_gen, ← generateFrom_generateSetAlgebra_eq (𝒜 := C₁), comap_le_iff_le_map]
          refine MeasurableSpace.generateFrom_le fun A hA ↦
            MeasurableSpace.measurableSet_generateFrom ?_
          exact ⟨A, hA, Set.univ, self_subset_generateSetAlgebra (Set.mem_insert _ _),
            by ext ⟨x, y⟩; simp⟩
        · change MeasurableSpace.comap Prod.snd m𝕏 ≤ _
          rw [← hC₁_gen, ← generateFrom_generateSetAlgebra_eq (𝒜 := C₁), comap_le_iff_le_map]
          refine MeasurableSpace.generateFrom_le fun B hB ↦
            MeasurableSpace.measurableSet_generateFrom ?_
          exact ⟨Set.univ, self_subset_generateSetAlgebra (Set.mem_insert _ _), B, hB,
            by ext ⟨x, y⟩; simp⟩
    have hπ : IsPiSystem {S : Set (𝕏 × 𝕏) | ∃ A ∈ generateSetAlgebra C₁,
        ∃ B ∈ generateSetAlgebra C₁, S = A ×ˢ B} := by
      rintro _ ⟨A1, hA1, B1, hB1, rfl⟩ _ ⟨A2, hA2, B2, hB2, rfl⟩ _
      exact ⟨A1 ∩ A2, isSetAlgebra_generateSetAlgebra.inter_mem hA1 hA2,
        B1 ∩ B2, isSetAlgebra_generateSetAlgebra.inter_mem hB1 hB2, Set.prod_inter_prod⟩
    have hpair_symm : ∀ A B : Set 𝕏, MeasurableSet A → MeasurableSet B →
        P.map (fun ω ↦ (X 0 ω, X 1 ω)) (A ×ˢ B) = P.map (fun ω ↦ (X 1 ω, X 0 ω)) (A ×ˢ B) := by
      intro A B hA hB
      have hswap_pre : P.map (fun ω ↦ (X 1 ω, X 0 ω)) (A ×ˢ B) =
          P.map (fun ω ↦ (X 0 ω, X 1 ω)) (B ×ˢ A) := by
        rw [Measure.map_apply ((h.measurable_coord 1).prodMk (h.measurable_coord 0)) (hA.prod hB),
          Measure.map_apply ((h.measurable_coord 0).prodMk (h.measurable_coord 1)) (hB.prod hA)]
        congr 1; ext ω; simp [and_comm]
      rw [hswap_pre]
      have : IsProbabilityMeasure (P.map (fun ω ↦ (X 0 ω, X 1 ω))) :=
        ⟨by
          rw [Measure.map_apply ((h.measurable_coord 0).prodMk (h.measurable_coord 1))
            MeasurableSet.univ]
          simp⟩
      rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
      have heval_rect : ∀ (D1 D2 : Set 𝕏), MeasurableSet D1 → MeasurableSet D2 →
          (P.map (fun ω ↦ (X 0 ω, X 1 ω)) (D1 ×ˢ D2)).toReal =
            (θ * ν.real D1 * ν.real D2 + m * ∫ x in D1, (κ x).real D2 ∂ν) / (θ + m) := by
        intro D1 D2 hD1 hD2
        rw [prefixLaw_two_prod_apply h hD1 hD2]
        have hm_pred : Measurable fun x : 𝕏 ↦
            mvpsPredictiveKernel θ ν R 1 (fun _ : Fin 1 ↦ x) D2 :=
          (Kernel.measurable_coe (mvpsPredictiveKernel θ ν R 1) hD2).comp
            (Measurable.of_eval fun _ ↦ measurable_id)
        have htoReal :
            (∫⁻ x in D1, mvpsPredictiveKernel θ ν R 1 (fun _ : Fin 1 ↦ x) D2 ∂ν).toReal =
              ∫ x in D1, (mvpsPredictiveKernel θ ν R 1 (fun _ : Fin 1 ↦ x)).real D2 ∂ν := by
          have : IsMarkovKernel (mvpsPredictiveKernel θ ν R 1) :=
            h.isReplacementKernel.isMarkovKernel_mvpsPredictiveKernel h.theta_pos ν 1
          rw [← integral_toReal hm_pred.aemeasurable.restrict
            (Eventually.of_forall fun x ↦ measure_lt_top _ _)]
          rfl
        rw [htoReal]
        have hae_int : ∫ x in D1, (mvpsPredictiveKernel θ ν R 1 (fun _ : Fin 1 ↦ x)).real D2 ∂ν =
            ∫ x in D1, (θ * ν.real D2 + m * (κ x).real D2) / (θ + m) ∂ν := by
          refine setIntegral_congr_ae hD1 ((hRκ.and hm_ae).mono fun x ⟨hxκ, hxm⟩ _ ↦ ?_)
          rw [mvpsPredictiveKernel_one_real_apply h.theta_pos ν
            h.isReplacementKernel.isFiniteMeasure x D2, hxm]
          have hnorm := congrArg (fun μ : Measure 𝕏 ↦ μ.real D2) hxκ
          rw [normalizeKernel_real_apply, hxm, div_eq_iff hm_pos.ne'] at hnorm
          rw [hnorm]
          ring
        rw [hae_int]
        have hm_κ_meas : Measurable fun x : 𝕏 ↦ (κ x).real D2 :=
          ((@Kernel.measurable_coe 𝕏 𝕏 𝒢 m𝕏 κ D2 hD2).mono h𝒢 le_rfl).ennreal_toReal
        have hm_κ : IntegrableOn (fun x ↦ (κ x).real D2) D1 ν :=
          (Integrable.of_mem_Icc 0 1 hm_κ_meas.aemeasurable
            (Eventually.of_forall fun x ↦ by
              have := hκ_prob x
              exact ⟨measureReal_nonneg, measureReal_le_one⟩)).integrableOn
        rw [MeasureTheory.integral_div, integral_add (integrableOn_const (by simp))
          (hm_κ.const_mul m), MeasureTheory.setIntegral_const, smul_eq_mul, integral_const_mul]
        ring
      rw [heval_rect A B hA hB, heval_rect B A hB hA, isRegularCondDist_symm h𝒢 hκ hA hB]
      ring
    refine ext_of_generate_finite _ hgen_rect.symm hπ ?_ ?_
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      have hAm : MeasurableSet A := by
        rw [← hC₁_gen, ← generateFrom_generateSetAlgebra_eq (𝒜 := C₁)]
        exact MeasurableSpace.measurableSet_generateFrom hA
      have hBm : MeasurableSet B := by
        rw [← hC₁_gen, ← generateFrom_generateSetAlgebra_eq (𝒜 := C₁)]
        exact MeasurableSpace.measurableSet_generateFrom hB
      exact hpair_symm A B hAm hBm
    · have : IsProbabilityMeasure (P.map (fun ω ↦ (X 0 ω, X 1 ω))) :=
        ⟨by
          rw [Measure.map_apply ((h.measurable_coord 0).prodMk (h.measurable_coord 1))
            MeasurableSet.univ]
          simp⟩
      have : IsProbabilityMeasure (P.map (fun ω ↦ (X 1 ω, X 0 ω))) :=
        ⟨by
          rw [Measure.map_apply ((h.measurable_coord 1).prodMk (h.measurable_coord 0))
            MeasurableSet.univ]
          simp⟩
      simp [measure_univ]
  · intro n _
    rw [condDistrib_pair_eq_swap_iff_condExp_rect h.measurable_coord n]
    intro A B hA hB
    let f12 : Ω → ℝ := ((fun ω ↦ (X n ω, X (n + 1) ω)) ⁻¹' (A ×ˢ B)).indicator (fun _ ↦ 1)
    let f21 : Ω → ℝ := ((fun ω ↦ (X (n + 1) ω, X n ω)) ⁻¹' (A ×ˢ B)).indicator (fun _ ↦ 1)
    have hf12_int : Integrable f12 P :=
      Integrable.indicator (integrable_const 1) (((h.measurable_coord n).prodMk
        (h.measurable_coord (n + 1))) (hA.prod hB))
    have hf21_int : Integrable f21 P :=
      Integrable.indicator (integrable_const 1) (((h.measurable_coord (n + 1)).prodMk
        (h.measurable_coord n)) (hA.prod hB))
    have hS_eq : ∀ S : Set Ω, MeasurableSet[prefixSigma X n] S →
        ∫ ω in S, f12 ω ∂P = ∫ ω in S, f21 ω ∂P := by
      intro S hS
      rw [prefixSigma_def] at hS
      rcases hS with ⟨T, hT_meas, rfl⟩
      have hstep : ∀ (D1 D2 : Set 𝕏), MeasurableSet D1 → MeasurableSet D2 →
          ∫ ω in prefixTuple X n ⁻¹' T,
            ((fun ω ↦ (X n ω, X (n + 1) ω)) ⁻¹' (D1 ×ˢ D2)).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
            ∫ xs in T,
              ((θ * ν.real D1 + m * ∑ i : Fin n, (κ (xs i)).real D1) *
                  (θ * ν.real D2 + m * ∑ i : Fin n, (κ (xs i)).real D2) +
                m * (θ * ∫ y in D1, (κ y).real D2 ∂ν +
                  m * ∑ i : Fin n, ∫ y in D1, (κ y).real D2 ∂(κ (xs i)))) /
                ((θ + (n + 1 : ℝ) * m) * (θ + (n : ℝ) * m))
              ∂(P.map (prefixTuple X n)) := by
        intro D1 D2 hD1 hD2
        let SA : Set Ω := (prefixTuple X n ⁻¹' T) ∩ (X n ⁻¹' D1)
        have hSA_meas1 : MeasurableSet[prefixSigma X (n + 1)] SA := by
          have hS_le : MeasurableSet[prefixSigma X (n + 1)] (prefixTuple X n ⁻¹' T) :=
            prefixSigma_mono (X := X) (Nat.le_succ n) _
              (by rw [prefixSigma_def]; exact ⟨T, hT_meas, rfl⟩)
          have hD1_le : MeasurableSet[prefixSigma X (n + 1)] (X n ⁻¹' D1) := by
            rw [prefixSigma_def]
            refine ⟨(fun xs : Fin (n + 1) → 𝕏 ↦ xs (Fin.last n)) ⁻¹' D1,
              (measurable_pi_apply (Fin.last n)) hD1, ?_⟩
            ext ω; simp [prefixTuple_apply]
          exact @MeasurableSet.inter Ω (prefixSigma X (n + 1)) _ _ hS_le hD1_le
        have hcond_n1 : ∫ ω in prefixTuple X n ⁻¹' T,
            ((fun ω ↦ (X n ω, X (n + 1) ω)) ⁻¹' (D1 ×ˢ D2)).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
            ∫ ω in SA,
              (mvpsPredictiveKernel θ ν R (n + 1) (prefixTuple X (n + 1) ω)).real D2 ∂P := by
          have hpre_eq : ((prefixTuple X n ⁻¹' T) ∩
              ((fun ω ↦ (X n ω, X (n + 1) ω)) ⁻¹' (D1 ×ˢ D2))) = SA ∩ (X (n + 1) ⁻¹' D2) := by
            ext ω; simp [SA, and_assoc]
          have hle_m : prefixSigma X (n + 1) ≤ _ := prefixSigma_le h.measurable_coord (n + 1)
          rw [← integral_indicator ((h.measurable_prefixTuple n) hT_meas),
            Set.indicator_indicator, hpre_eq, ← Set.indicator_indicator,
            integral_indicator (hle_m _ hSA_meas1)]
          rw [← setIntegral_condExp hle_m
            (Integrable.indicator (integrable_const 1) ((h.measurable_coord (n + 1)) hD2))
            hSA_meas1]
          exact setIntegral_congr_ae (hle_m _ hSA_meas1)
            ((h.condExp_eq (Nat.succ_pos n) hD2).mono fun ω hω _ ↦ hω)
        rw [hcond_n1]
        have hae_ω : ∀ᵐ ω ∂P,
            (mvpsPredictiveKernel θ ν R (n + 1) (prefixTuple X (n + 1) ω)).real D2 =
              (θ * ν.real D2 + m * ∑ i : Fin n, (κ (X i.1 ω)).real D2 +
                m * (κ (X n ω)).real D2) / (θ + (n + 1 : ℝ) * m) := by
          have hae_all : ∀ᵐ ω ∂P, ∀ i : Fin (n + 1),
              normalizeKernel R (X i.1 ω) = κ (X i.1 ω) ∧ (R (X i.1 ω)).real Set.univ = m :=
            ae_all_iff.mpr fun i ↦
              ae_of_ae_map (h.measurable_coord i.1).aemeasurable
                (by rw [hmarg i.1]; exact hRκ.and hm_ae)
          filter_upwards [hae_all] with ω hall
          rw [mvpsPredictiveKernel_real_apply h.theta_pos ν
            h.isReplacementKernel.isFiniteMeasure (n + 1) (prefixTuple X (n + 1) ω) D2]
          have hnum : (∑ i : Fin (n + 1), (R (X i.1 ω)).real D2) =
              m * ∑ i : Fin n, (κ (X i.1 ω)).real D2 + m * (κ (X n ω)).real D2 := by
            rw [Fin.sum_univ_castSucc, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hni := (hall i.castSucc).1
              have hmi := (hall i.castSucc).2
              have hnorm := congrArg (fun μ : Measure 𝕏 ↦ μ.real D2) hni
              rw [normalizeKernel_real_apply, hmi, div_eq_iff hm_pos.ne'] at hnorm
              simpa [mul_comm] using hnorm
            · have hn := (hall (Fin.last n)).1
              have hm := (hall (Fin.last n)).2
              have hnorm := congrArg (fun μ : Measure 𝕏 ↦ μ.real D2) hn
              rw [normalizeKernel_real_apply, hm, div_eq_iff hm_pos.ne'] at hnorm
              simpa [mul_comm] using hnorm
          have hden : (∑ i : Fin (n + 1), (R (X i.1 ω)).real Set.univ) = (n + 1 : ℝ) * m := by
            calc (∑ i : Fin (n + 1), (R (X i.1 ω)).real Set.univ) =
                ∑ _ : Fin (n + 1), m := Finset.sum_congr rfl fun i _ ↦ (hall i).2
              _ = (n + 1 : ℝ) * m := by simp
          simp only [prefixTuple_apply]
          rw [hnum, hden]
          ring
        have hSA_eq_m : SA = (fun ω ↦ (prefixTuple X n ω, X n ω)) ⁻¹' (T ×ˢ D1) := rfl
        have hSA_meas_Ω : MeasurableSet SA :=
          ((h.measurable_prefixTuple n) hT_meas).inter ((h.measurable_coord n) hD1)
        rw [setIntegral_congr_ae hSA_meas_Ω (hae_ω.mono fun ω hω _ ↦ hω)]
        let g_pair : (Fin n → 𝕏) × 𝕏 → ℝ := fun p ↦
          (θ * ν.real D2 + m * ∑ i : Fin n, (κ (p.1 i)).real D2 + m * (κ p.2).real D2) /
            (θ + (n + 1 : ℝ) * m)
        have hm_κD2 : Measurable fun x : 𝕏 ↦ (κ x).real D2 :=
          ((@Kernel.measurable_coe 𝕏 𝕏 𝒢 m𝕏 κ D2 hD2).mono h𝒢 le_rfl).ennreal_toReal
        have hm_g : Measurable g_pair := by
          refine ((measurable_const.add (measurable_const.mul
            (Finset.measurable_sum Finset.univ fun i _ ↦
              hm_κD2.comp ((measurable_pi_apply i).comp measurable_fst)))).add
            (measurable_const.mul (hm_κD2.comp measurable_snd))).div_const _
        rw [show (∫ ω in SA, (θ * ν.real D2 + m * ∑ i : Fin n, (κ (X i.1 ω)).real D2 +
            m * (κ (X n ω)).real D2) / (θ + (n + 1 : ℝ) * m) ∂P) =
            ∫ ω in SA, g_pair (prefixTuple X n ω, X n ω) ∂P from
          setIntegral_congr_ae hSA_meas_Ω
            (Eventually.of_forall fun ω _ ↦ by simp [g_pair, prefixTuple_apply])]
        rw [hSA_eq_m, ← setIntegral_map (hT_meas.prod hD1) hm_g.aestronglyMeasurable
          ((h.measurable_prefixTuple n).prodMk (h.measurable_coord n)).aemeasurable]
        have : IsMarkovKernel (mvpsPredictiveKernel θ ν R n) :=
          h.isReplacementKernel.isMarkovKernel_mvpsPredictiveKernel h.theta_pos ν n
        rw [(h.hasCondDistrib n).map_eq]
        have hg_int : IntegrableOn g_pair (T ×ˢ D1)
            (P.map (prefixTuple X n) ⊗ₘ mvpsPredictiveKernel θ ν R n) := by
          refine (Integrable.of_mem_Icc (-(θ + (n + 1 : ℝ) * m) / (θ + (n + 1 : ℝ) * m))
            ((θ + (n + 1 : ℝ) * m) / (θ + (n + 1 : ℝ) * m)) hm_g.aemeasurable
            (Eventually.of_forall fun ⟨xs, y⟩ ↦ ?_)).integrableOn
          have hden_pos : 0 < θ + (n + 1 : ℝ) * m := by positivity
          have := hκ_prob y
          have hbd1 : 0 ≤ θ * ν.real D2 + m * ∑ i : Fin n, (κ (xs i)).real D2 +
              m * (κ y).real D2 := by
            have h1 := mul_nonneg h.theta_pos.le (measureReal_nonneg (μ := ν) (s := D2))
            have h2 := mul_nonneg hm_pos.le
              (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
                measureReal_nonneg (μ := κ (xs i)) (s := D2))
            have h3 := mul_nonneg hm_pos.le (measureReal_nonneg (μ := κ y) (s := D2))
            linarith
          have hbd2 : θ * ν.real D2 + m * ∑ i : Fin n, (κ (xs i)).real D2 + m * (κ y).real D2 ≤
              θ + (n + 1 : ℝ) * m := by
            have hν1 : ν.real D2 ≤ 1 := measureReal_le_one
            have hy1 : (κ y).real D2 ≤ 1 := measureReal_le_one
            have hsum1 : ∑ i : Fin n, (κ (xs i)).real D2 ≤ n := by
              calc ∑ i : Fin n, (κ (xs i)).real D2 ≤ ∑ _ : Fin n, (1 : ℝ) :=
                  Finset.sum_le_sum fun i _ ↦ by have := hκ_prob (xs i); exact measureReal_le_one
                _ = n := by simp
            nlinarith [h.theta_pos, hm_pos]
          exact ⟨div_le_div_of_nonneg_right (by linarith) hden_pos.le,
            div_le_div_of_nonneg_right hbd2 hden_pos.le⟩
        rw [Measure.setIntegral_compProd hT_meas hD1 hg_int]
        have hae_xs : ∀ᵐ xs ∂P.map (prefixTuple X n),
            ∀ i : Fin n, normalizeKernel R (xs i) = κ (xs i) ∧ (R (xs i)).real Set.univ = m := by
          rw [ae_all_iff]
          intro i
          have hmarg_i : (P.map (prefixTuple X n)).map (fun xs : Fin n → 𝕏 ↦ xs i) = ν := by
            rw [Measure.map_map (measurable_pi_apply i) (h.measurable_prefixTuple n)]
            have hcomp : (fun xs : Fin n → 𝕏 ↦ xs i) ∘ prefixTuple X n = X i.1 :=
              funext fun ω ↦ prefixTuple_apply X n ω i
            rw [hcomp]
            exact hmarg i.1
          exact ae_of_ae_map (measurable_pi_apply i).aemeasurable
            (by rw [hmarg_i]; exact hRκ.and hm_ae)
        refine setIntegral_congr_ae hT_meas (hae_xs.mono fun xs hxs _ ↦ ?_)
        have hμ_eq : mvpsPredictiveKernel θ ν R n xs =
            ENNReal.ofReal ((θ + (n : ℝ) * m)⁻¹) •
              (ENNReal.ofReal θ • ν + ∑ i : Fin n, ENNReal.ofReal m • κ (xs i)) := by
          ext E _
          have hden : (mvpsUrnMeasure θ ν R xs Set.univ) = ENNReal.ofReal (θ + (n : ℝ) * m) := by
            have hsum_univ : (∑ i : Fin n, R (xs i) Set.univ) =
                ENNReal.ofReal ((n : ℝ) * m) := by
              have hterm : ∀ i : Fin n, R (xs i) Set.univ = ENNReal.ofReal m := fun i ↦ by
                have hfin := h.isReplacementKernel.isFiniteMeasure (xs i)
                rw [← ENNReal.ofReal_toReal (measure_ne_top (R (xs i)) Set.univ),
                  ← measureReal_def, (hxs i).2]
              calc (∑ i : Fin n, R (xs i) Set.univ) = ∑ _ : Fin n, ENNReal.ofReal m :=
                  Finset.sum_congr rfl fun i _ ↦ hterm i
                _ = n • ENNReal.ofReal m := by simp
                _ = ENNReal.ofReal ((n : ℝ) * m) := by
                  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                    ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
            rw [mvpsUrnMeasure_apply, measure_univ, mul_one, hsum_univ,
              ← ENNReal.ofReal_add h.theta_pos.le (mul_nonneg (Nat.cast_nonneg n) hm_pos.le)]
          have hnum : (∑ i : Fin n, R (xs i) E) = ∑ i : Fin n, ENNReal.ofReal m * κ (xs i) E := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hsmul := h.isReplacementKernel.smul_normalizeKernel (xs i)
            have hfin := h.isReplacementKernel.isFiniteMeasure (xs i)
            have huniv : R (xs i) Set.univ = ENNReal.ofReal m := by
              rw [← ENNReal.ofReal_toReal (measure_ne_top (R (xs i)) Set.univ),
                ← measureReal_def, (hxs i).2]
            have hi := congrArg (fun μ : Measure 𝕏 ↦ μ E) hsmul
            simpa [huniv, (hxs i).1] using hi.symm
          have hden_pos : 0 < θ + (n : ℝ) * m := by positivity
          rw [mvpsPredictiveKernel_apply_measure, hden, ENNReal.ofReal_inv_of_pos hden_pos]
          simp [mvpsUrnMeasure_apply, hnum, mul_add]
        have hc_inv : ENNReal.toReal (ENNReal.ofReal (θ + (n : ℝ) * m)⁻¹) =
            (θ + (n : ℝ) * m)⁻¹ :=
          ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity))
        have hθ_real : ENNReal.toReal (ENNReal.ofReal θ) = θ := ENNReal.toReal_ofReal h.theta_pos.le
        have hm_real : ENNReal.toReal (ENNReal.ofReal m) = m := ENNReal.toReal_ofReal hm_pos.le
        have hg_on : ∀ (μ : Measure 𝕏) [IsProbabilityMeasure μ],
            IntegrableOn (fun y ↦ g_pair (xs, y)) D1 μ := fun μ _ ↦ by
          refine (Integrable.of_mem_Icc (-(θ + (n + 1 : ℝ) * m) / (θ + (n + 1 : ℝ) * m))
            ((θ + (n + 1 : ℝ) * m) / (θ + (n + 1 : ℝ) * m))
            (hm_g.comp (measurable_const.prodMk measurable_id)).aemeasurable
            (Eventually.of_forall fun y ↦ ?_)).integrableOn
          have hden_pos : 0 < θ + (n + 1 : ℝ) * m := by positivity
          have := hκ_prob y
          have hbd1 : 0 ≤ θ * ν.real D2 + m * ∑ i : Fin n, (κ (xs i)).real D2 +
              m * (κ y).real D2 := by
            have h1 := mul_nonneg h.theta_pos.le (measureReal_nonneg (μ := ν) (s := D2))
            have h2 := mul_nonneg hm_pos.le
              (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
                measureReal_nonneg (μ := κ (xs i)) (s := D2))
            have h3 := mul_nonneg hm_pos.le (measureReal_nonneg (μ := κ y) (s := D2))
            linarith
          have hbd2 : θ * ν.real D2 + m * ∑ i : Fin n, (κ (xs i)).real D2 + m * (κ y).real D2 ≤
              θ + (n + 1 : ℝ) * m := by
            have hν1 : ν.real D2 ≤ 1 := measureReal_le_one
            have hy1 : (κ y).real D2 ≤ 1 := measureReal_le_one
            have hsum1 : ∑ i : Fin n, (κ (xs i)).real D2 ≤ n := by
              calc ∑ i : Fin n, (κ (xs i)).real D2 ≤ ∑ _ : Fin n, (1 : ℝ) :=
                  Finset.sum_le_sum fun i _ ↦ by have := hκ_prob (xs i); exact measureReal_le_one
                _ = n := by simp
            nlinarith [h.theta_pos, hm_pos]
          dsimp only [Function.comp_def, id_eq, g_pair]
          exact ⟨div_le_div_of_nonneg_right (by linarith) hden_pos.le,
            div_le_div_of_nonneg_right hbd2 hden_pos.le⟩
        have hrestrict_sum :
            (∑ i : Fin n, ENNReal.ofReal m • κ (xs i)).restrict D1 =
              ∑ i : Fin n, ENNReal.ofReal m • (κ (xs i)).restrict D1 := by
          ext E hE; simp [Measure.restrict_apply hE]
        have hint_sum_part :
            IntegrableOn (fun y ↦ g_pair (xs, y)) D1
              (∑ i : Fin n, ENNReal.ofReal m • κ (xs i)) := by
          rw [IntegrableOn, hrestrict_sum]
          exact integrable_finsetSum_measure.mpr fun i _ ↦
            have := hκ_prob (xs i)
            (hg_on (κ (xs i))).smul_measure ENNReal.ofReal_lt_top.ne
        rw [hμ_eq, Measure.restrict_smul, integral_smul_measure, hc_inv, Measure.restrict_add,
          Measure.restrict_smul,
          integral_add_measure ((hg_on ν).smul_measure ENNReal.ofReal_lt_top.ne) hint_sum_part,
          integral_smul_measure, hθ_real, hrestrict_sum,
          integral_finsetSum_measure fun i _ ↦
            have := hκ_prob (xs i)
            (hg_on (κ (xs i))).smul_measure ENNReal.ofReal_lt_top.ne]
        have hterm_eval : ∀ (μ : Measure 𝕏) [IsProbabilityMeasure μ],
            ∫ y in D1, g_pair (xs, y) ∂μ =
              ((θ * ν.real D2 + m * ∑ i : Fin n, (κ (xs i)).real D2) * μ.real D1 +
                m * ∫ y in D1, (κ y).real D2 ∂μ) / (θ + (n + 1 : ℝ) * m) := by
          intro μ _
          have hm_y_int : IntegrableOn (fun y ↦ (κ y).real D2) D1 μ :=
            (Integrable.of_mem_Icc 0 1 hm_κD2.aemeasurable
              (Eventually.of_forall fun y ↦ by
                have := hκ_prob y
                exact ⟨measureReal_nonneg, measureReal_le_one⟩)).integrableOn
          dsimp only [g_pair]
          rw [MeasureTheory.integral_div, integral_add (integrableOn_const (by simp))
            (hm_y_int.const_mul m), MeasureTheory.setIntegral_const, smul_eq_mul,
            integral_const_mul]
          ring
        have hsum_eval :
            (∑ i : Fin n, ∫ y, g_pair (xs, y) ∂(ENNReal.ofReal m • (κ (xs i)).restrict D1)) =
              m * ((θ * ν.real D2 + m * ∑ j : Fin n, (κ (xs j)).real D2) *
                  (∑ i : Fin n, (κ (xs i)).real D1) +
                m * ∑ i : Fin n, ∫ y in D1, (κ y).real D2 ∂(κ (xs i))) /
                (θ + (n + 1 : ℝ) * m) := by
          calc (∑ i : Fin n, ∫ y, g_pair (xs, y) ∂(ENNReal.ofReal m • (κ (xs i)).restrict D1))
              = ∑ i : Fin n, m * (((θ * ν.real D2 + m * ∑ j : Fin n, (κ (xs j)).real D2) *
                  (κ (xs i)).real D1 + m * ∫ y in D1, (κ y).real D2 ∂(κ (xs i))) /
                  (θ + (n + 1 : ℝ) * m)) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have := hκ_prob (xs i)
                rw [integral_smul_measure, hm_real, smul_eq_mul, hterm_eval (κ (xs i))]
            _ = m * ∑ i : Fin n, (((θ * ν.real D2 + m * ∑ j : Fin n, (κ (xs j)).real D2) *
                  (κ (xs i)).real D1 + m * ∫ y in D1, (κ y).real D2 ∂(κ (xs i))) /
                  (θ + (n + 1 : ℝ) * m)) := (Finset.mul_sum _ _ _).symm
            _ = _ := by
                rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                  mul_div_assoc]
        rw [hterm_eval ν, hsum_eval]
        simp only [smul_eq_mul]
        have hden1 : θ + (n + 1 : ℝ) * m ≠ 0 := by positivity
        have hden2 : θ + (n : ℝ) * m ≠ 0 := by positivity
        field_simp [hden1, hden2]
        ring
      have hsymm_int : ∀ᵐ xs ∂P.map (prefixTuple X n),
          ((θ * ν.real A + m * ∑ i : Fin n, (κ (xs i)).real A) *
              (θ * ν.real B + m * ∑ i : Fin n, (κ (xs i)).real B) +
            m * (θ * ∫ y in A, (κ y).real B ∂ν +
              m * ∑ i : Fin n, ∫ y in A, (κ y).real B ∂(κ (xs i)))) /
            ((θ + (n + 1 : ℝ) * m) * (θ + (n : ℝ) * m)) =
          ((θ * ν.real B + m * ∑ i : Fin n, (κ (xs i)).real B) *
              (θ * ν.real A + m * ∑ i : Fin n, (κ (xs i)).real A) +
            m * (θ * ∫ y in B, (κ y).real A ∂ν +
              m * ∑ i : Fin n, ∫ y in B, (κ y).real A ∂(κ (xs i)))) /
            ((θ + (n + 1 : ℝ) * m) * (θ + (n : ℝ) * m)) := by
        have hiter : ∀ i : Fin n, ∀ᵐ xs ∂P.map (prefixTuple X n),
            (∫ y in A, (κ y).real B ∂(κ (xs i))) = ∫ y in B, (κ y).real A ∂(κ (xs i)) := by
          intro i
          have hmarg_i : (P.map (prefixTuple X n)).map (fun xs : Fin n → 𝕏 ↦ xs i) = ν := by
            rw [Measure.map_map (measurable_pi_apply i) (h.measurable_prefixTuple n)]
            have hcomp : (fun xs : Fin n → 𝕏 ↦ xs i) ∘ prefixTuple X n = X i.1 :=
              funext fun ω ↦ prefixTuple_apply X n ω i
            rw [hcomp]
            exact hmarg i.1
          exact ae_of_ae_map (measurable_pi_apply i).aemeasurable
            (by rw [hmarg_i]; exact isRegularCondDist_iter_symm h𝒢 hκ hA hB)
        filter_upwards [ae_all_iff.mpr hiter] with xs hxs
        have hsum_symm : (∑ i : Fin n, ∫ y in A, (κ y).real B ∂(κ (xs i))) =
            ∑ i : Fin n, ∫ y in B, (κ y).real A ∂(κ (xs i)) :=
          Finset.sum_congr rfl fun i _ ↦ hxs i
        rw [isRegularCondDist_symm h𝒢 hκ hA hB, hsum_symm]
        ring
      have hswap_int : ∫ ω in prefixTuple X n ⁻¹' T, f21 ω ∂P =
          ∫ ω in prefixTuple X n ⁻¹' T,
            ((fun ω ↦ (X n ω, X (n + 1) ω)) ⁻¹' (B ×ˢ A)).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
        refine setIntegral_congr_ae ((h.measurable_prefixTuple n) hT_meas)
          (Eventually.of_forall fun ω _ ↦ ?_)
        dsimp only [f21]
        have hpre : (fun ω ↦ (X (n + 1) ω, X n ω)) ⁻¹' (A ×ˢ B) =
            (fun ω ↦ (X n ω, X (n + 1) ω)) ⁻¹' (B ×ˢ A) := by
          ext ω; simp [and_comm]
        rw [hpre]
      rw [hswap_int, hstep A B hA hB, hstep B A hB hA]
      exact setIntegral_congr_ae hT_meas (hsymm_int.mono fun xs hxs _ ↦ hxs)
    have hle_n : prefixSigma X n ≤ _ := prefixSigma_le h.measurable_coord n
    have hce_swap : P[f21 | prefixSigma X n] =ᵐ[P] P[f12 | prefixSigma X n] :=
      ae_eq_condExp_of_forall_setIntegral_eq hle_n hf12_int
        (fun _ _ _ ↦ integrable_condExp.integrableOn)
        (fun S hS _ ↦ by
          rw [setIntegral_condExp hle_n hf21_int hS]
          exact (hS_eq S hS).symm)
        stronglyMeasurable_condExp.aestronglyMeasurable
    exact hce_swap.symm

/-- **Sufficiency of KDS conditioning for exchangeability (`IsBalancedMVPS` form)**: any balanced
MVPS whose normalized replacement kernel agrees $\nu$-almost everywhere with a regular conditional
distribution of $\nu$ given a sub-$\sigma$-algebra $\mathcal{G} \le \mathcal{X}$ is exchangeable. -/
theorem IsBalancedMVPS.exchangeable_of_isRegularCondDist [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsBalancedMVPS P X θ ν R)
    (h𝒢 : 𝒢 ≤ m𝕏) {κ : Kernel[𝒢, m𝕏] 𝕏 𝕏}
    (hκ : IsRegularCondDist 𝒢 id κ ν) (hRκ : ∀ᵐ x ∂ν, normalizeKernel R x = κ x) :
    TauCeti.Probability.Exchangeable P X :=
  (isBalancedMVPS_iff.mp h).1.exchangeable_of_isBalanced_of_isRegularCondDist
    (isBalancedMVPS_iff.mp h).2 h𝒢 hκ hRκ

end KDSSufficiency

end Papers.arxiv_2305_10083
