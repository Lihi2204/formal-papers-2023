module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Harsha, Michael Gnewuch, Marcin Wnuk,
   "Infinite-Variate $L^2$-Approximation with Nested Subspace Sampling", arXiv:2301.13177,
   https://arxiv.org/abs/2301.13177, DOI: https://doi.org/10.1007/978-3-031-59762-6_16. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13177.WeightedDomain

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Infinite-Variate Solution Operators, Compactness, and Pointwise Evaluation

This module constructs the infinite-variate solution operators
$\mathcal{S} : H_{\boldsymbol{\gamma}} \to L^2(D^{\mathbb{N}^+}, \rho^{\mathbb{N}})$ and
Gram operator $\mathcal{W} = \mathcal{S}^* \mathcal{S}$ in both the ANOVA and general (non-ANOVA)
regimes, proves their compactness under Assumption 2 (`eq:assump2`) and `HasWeightedSolOp`, and
establishes the almost-everywhere evaluation identity $\mathcal{S}(f)(\mathbf{x}) = f(\mathbf{x})$
(`arXiv:2301.13177`, Sections 2.1, 2.3, 3, and 4).

## Main declarations

- `Papers.«arxiv-2301.13177».infAnovaSolOp`, `infAnovaGramOp`: infinite-variate ANOVA solution
  and Gram operators, orthogonality expansion, norm formula, and compactness.
- `Papers.«arxiv-2301.13177».HasWeightedSolOp`, `hasWeightedSolOp_of_one_lt_lowerDecayRate`:
  Cauchy–Schwarz solvability condition for general weighted spaces.
- `Papers.«arxiv-2301.13177».infSolOp`, `isCompactOperator_infSolOp`: general infinite-variate
  solution operator and its compactness.
- `Papers.«arxiv-2301.13177».ae_eq_eval_of_hasSum_infLiftL2`, `infAnovaSolOp_ae_eq`,
  `infSolOp_ae_eq`: almost-everywhere evaluation $\mathcal{S}(f)(\mathbf{x}) = f(\mathbf{x})$.

## Source correspondence

- `HGW_L2_Approx_MCQMC2022_rev1.tex`, Section 2.1, Section 2.3,
  Section 3, and Section 4.

-/

public noncomputable section

open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace
open Filter MeasureTheory

namespace Papers.arxiv_2301_13177

section WeightedSolOp

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

private lemma inner_sum_left_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (g : ι → E) (horth : ∀ i j : ι, i ≠ j → ⟪g i, g j⟫ = 0)
    (s : Finset ι) :
    ‖∑ i ∈ s, g i‖ ^ 2 = ∑ i ∈ s, ‖g i‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · exact real_inner_self_eq_norm_sq (g i)
  · intro j _ hji
    exact horth i j hji.symm
  · intro hnot
    exact (hnot hi).elim

private lemma summable_of_orthogonal_norm_sq {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (g : ι → E)
    (horth : ∀ i j : ι, i ≠ j → ⟪g i, g j⟫ = 0)
    (hsum : Summable fun i : ι ↦ ‖g i‖ ^ 2) :
    Summable g ∧ ‖∑' i : ι, g i‖ ^ 2 = ∑' i : ι, ‖g i‖ ^ 2 := by
  have hhas : HasSum (fun i : ι ↦ ‖g i‖ ^ 2) (∑' i : ι, ‖g i‖ ^ 2) := hsum.hasSum
  classical
  have hcauchy : CauchySeq fun s : Finset ι ↦ ∑ i ∈ s, g i := by
    rw [CauchySeq, Metric.cauchy_iff]
    refine ⟨Filter.atTop_neBot.map _, fun ε hε ↦ ?_⟩
    have hε4 : 0 < (ε / 2) ^ 2 := by positivity
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hhas ((ε / 2) ^ 2) hε4)
    have hsub : ∀ {s : Finset ι}, s₀ ⊆ s → dist (∑ i ∈ s, g i) (∑ i ∈ s₀, g i) < ε / 2 := by
      intro s hs
      rw [dist_eq_norm, ← Finset.sum_sdiff hs, add_sub_cancel_right]
      have hsq : ‖∑ i ∈ s \ s₀, g i‖ ^ 2 < (ε / 2) ^ 2 := by
        rw [inner_sum_left_eq_zero g horth (s \ s₀)]
        have hdiff : (∑ i ∈ s \ s₀, ‖g i‖ ^ 2) =
            (∑ i ∈ s, ‖g i‖ ^ 2) - ∑ i ∈ s₀, ‖g i‖ ^ 2 := by
          rw [← Finset.sum_sdiff hs, add_sub_cancel_right]
        have hle_t : (∑ i ∈ s, ‖g i‖ ^ 2) ≤ ∑' i : ι, ‖g i‖ ^ 2 :=
          hsum.sum_le_tsum s fun _ _ ↦ sq_nonneg _
        have hs0_lt := hs₀ s₀ le_rfl
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
          (hsum.sum_le_tsum s₀ fun _ _ ↦ sq_nonneg _))] at hs0_lt
        linarith
      exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    refine ⟨(fun s : Finset ι ↦ ∑ i ∈ s, g i) '' {s : Finset ι | s₀ ⊆ s},
      Filter.image_mem_map (Filter.mem_atTop s₀), ?_⟩
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    calc
      dist (∑ i ∈ s₁, g i) (∑ i ∈ s₂, g i)
        ≤ dist (∑ i ∈ s₁, g i) (∑ i ∈ s₀, g i) + dist (∑ i ∈ s₂, g i) (∑ i ∈ s₀, g i) :=
          dist_triangle_right _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hsub hs₁) (hsub hs₂)
      _ = ε := add_halves ε
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hsum_g : Summable g := ⟨L, hL⟩
  have htend1 : Tendsto (fun s : Finset ι ↦ ‖∑ i ∈ s, g i‖ ^ 2) atTop
      (nhds (‖∑' i : ι, g i‖ ^ 2)) :=
    (hsum_g.hasSum.norm.pow 2)
  have htend2 : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, ‖g i‖ ^ 2) atTop
      (nhds (∑' i : ι, ‖g i‖ ^ 2)) := hhas
  have heq : (fun s : Finset ι ↦ ‖∑ i ∈ s, g i‖ ^ 2) = fun s ↦ ∑ i ∈ s, ‖g i‖ ^ 2 :=
    funext fun s ↦ inner_sum_left_eq_zero g horth s
  rw [heq] at htend1
  exact ⟨hsum_g, tendsto_nhds_unique htend1 htend2⟩

private lemma norm_infAnovaTerm_sq_le [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (u : ActiveSubsets w)
    {M : ℝ} (hM : weightSubset w u.1 * univEigval hk 1 ^ u.1.card ≤ M)
    (f : WeightedRKHS H₁ w) :
    ‖infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (compProj u f))‖ ^ 2 ≤
      M * ((weightSubset w u.1)⁻¹ * ‖compProj u f‖ ^ 2) := by
  rw [(infLiftL2 ρ u.1).norm_map]
  have hcomp : univEigval hk 1 ^ u.1.card * ‖compProj u f‖ ^ 2 =
      (weightSubset w u.1 * univEigval hk 1 ^ u.1.card) *
        ((weightSubset w u.1)⁻¹ * ‖compProj u f‖ ^ 2) := by
    have hne : weightSubset w u.1 ≠ 0 := u.2.ne'
    field_simp
  calc
    ‖subspaceSolOp hk u.1 (compProj u f)‖ ^ 2
      ≤ univEigval hk 1 ^ u.1.card * ‖compProj u f‖ ^ 2 :=
        norm_subspaceSolOp_sq_le hk u.1 (compProj u f)
    _ = (weightSubset w u.1 * univEigval hk 1 ^ u.1.card) *
          ((weightSubset w u.1)⁻¹ * ‖compProj u f‖ ^ 2) := hcomp
    _ ≤ M * ((weightSubset w u.1)⁻¹ * ‖compProj u f‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hM
          (mul_nonneg (inv_nonneg.mpr (weightSubset_nonneg w u.1)) (sq_nonneg _))

private lemma summable_infAnovaSolOp_terms_aux [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hbdd : BddAbove (Set.range fun u : ActiveSubsets w ↦
      weightSubset w u.1 * univEigval hk 1 ^ u.1.card))
    (f : WeightedRKHS H₁ w) :
    Summable fun u : ActiveSubsets w ↦
      infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (compProj u f)) := by
  let g : ActiveSubsets w → Lp ℝ 2 (infMeasure ρ) := fun u ↦
    infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (compProj u f))
  have horth : ∀ u v : ActiveSubsets w, u ≠ v → ⟪g u, g v⟫ = 0 := fun u v huv ↦
    anova_inf_inner_eq_zero hk ha (fun h ↦ huv (Subtype.ext h)) (compProj u f) (compProj v f)
  let M : ℝ := sSup (Set.range fun u : ActiveSubsets w ↦
    weightSubset w u.1 * univEigval hk 1 ^ u.1.card)
  have hsum_sq : Summable fun u : ActiveSubsets w ↦ ‖g u‖ ^ 2 :=
    ((summable_compProj_norm_sq f).mul_left M).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      fun u ↦ norm_infAnovaTerm_sq_le hk u (le_csSup hbdd ⟨u, rfl⟩) f
  exact (summable_of_orthogonal_norm_sq g horth hsum_sq).1

/-- Infinite-variate solution operator $\mathcal{S} : H_{\boldsymbol{\gamma}}^{\mathrm{A}} \to
L^2(D^{\mathbb{N}^+}, \rho^{\mathbb{N}})$ in the ANOVA setting. -/
def infAnovaSolOp [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hbdd : BddAbove (Set.range fun u : ActiveSubsets w ↦
      weightSubset w u.1 * univEigval hk 1 ^ u.1.card)) :
    WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ) :=
  let M : ℝ := sSup (Set.range fun u : ActiveSubsets w ↦
    weightSubset w u.1 * univEigval hk 1 ^ u.1.card)
  have hM_nn : 0 ≤ M := by
    have h0 : 0 ≤ weightSubset w (emptyActive w).1 * univEigval hk 1 ^ (emptyActive w).1.card :=
      mul_nonneg (weightSubset_nonneg w _) (pow_nonneg (univEigval_pos hk 1).le _)
    exact h0.trans (le_csSup hbdd ⟨emptyActive w, rfl⟩)
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ∑' u : ActiveSubsets w, infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (compProj u f))
      map_add' := fun f g ↦ by
        have hf := summable_infAnovaSolOp_terms_aux hk ha hbdd f
        have hg := summable_infAnovaSolOp_terms_aux hk ha hbdd g
        rw [← hf.tsum_add hg]
        refine tsum_congr fun u ↦ ?_
        simp only [map_add]
      map_smul' := fun c f ↦ by
        have hf := summable_infAnovaSolOp_terms_aux hk ha hbdd f
        rw [RingHom.id_apply, ← hf.tsum_const_smul c]
        refine tsum_congr fun u ↦ ?_
        simp only [map_smul] }
    (Real.sqrt M)
    fun f ↦ by
      let g : ActiveSubsets w → Lp ℝ 2 (infMeasure ρ) := fun u ↦
        infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (compProj u f))
      have horth : ∀ u v : ActiveSubsets w, u ≠ v → ⟪g u, g v⟫ = 0 := fun u v huv ↦
        anova_inf_inner_eq_zero hk ha (fun h ↦ huv (Subtype.ext h)) (compProj u f) (compProj v f)
      have hsum_sq : Summable fun u : ActiveSubsets w ↦ ‖g u‖ ^ 2 :=
        ((summable_compProj_norm_sq f).mul_left M).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
          fun u ↦ norm_infAnovaTerm_sq_le hk u (le_csSup hbdd ⟨u, rfl⟩) f
      have hnorm_sq := (summable_of_orthogonal_norm_sq g horth hsum_sq).2
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      change ‖∑' u : ActiveSubsets w, g u‖ ^ 2 ≤ (Real.sqrt M * ‖f‖) ^ 2
      rw [hnorm_sq, mul_pow, Real.sq_sqrt hM_nn, weightedRKHS_norm_sq_eq_tsum f,
        ← tsum_mul_left]
      exact Summable.tsum_le_tsum
        (fun u ↦ norm_infAnovaTerm_sq_le hk u (le_csSup hbdd ⟨u, rfl⟩) f)
        hsum_sq ((summable_compProj_norm_sq f).mul_left M)

theorem infAnovaSolOp_hasSum [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hbdd : BddAbove (Set.range fun u : ActiveSubsets w ↦
      weightSubset w u.1 * univEigval hk 1 ^ u.1.card))
    (f : WeightedRKHS H₁ w) :
    HasSum (fun u : ActiveSubsets w ↦ infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (compProj u f)))
      (infAnovaSolOp hk ha hbdd f) :=
  (summable_infAnovaSolOp_terms_aux hk ha hbdd f).hasSum

theorem norm_infAnovaSolOp_sq [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hbdd : BddAbove (Set.range fun u : ActiveSubsets w ↦
      weightSubset w u.1 * univEigval hk 1 ^ u.1.card))
    (f : WeightedRKHS H₁ w) :
    ‖infAnovaSolOp hk ha hbdd f‖ ^ 2 =
      ∑' u : ActiveSubsets w, ‖subspaceSolOp hk u.1 (compProj u f)‖ ^ 2 := by
  let g : ActiveSubsets w → Lp ℝ 2 (infMeasure ρ) := fun u ↦
    infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (compProj u f))
  have horth : ∀ u v : ActiveSubsets w, u ≠ v → ⟪g u, g v⟫ = 0 := fun u v huv ↦
    anova_inf_inner_eq_zero hk ha (fun h ↦ huv (Subtype.ext h)) (compProj u f) (compProj v f)
  let M : ℝ := sSup (Set.range fun u : ActiveSubsets w ↦
    weightSubset w u.1 * univEigval hk 1 ^ u.1.card)
  have hsum_sq : Summable fun u : ActiveSubsets w ↦ ‖g u‖ ^ 2 :=
    ((summable_compProj_norm_sq f).mul_left M).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      fun u ↦ norm_infAnovaTerm_sq_le hk u (le_csSup hbdd ⟨u, rfl⟩) f
  have hnorm_sq := (summable_of_orthogonal_norm_sq g horth hsum_sq).2
  change ‖∑' u : ActiveSubsets w, g u‖ ^ 2 = _
  rw [hnorm_sq]
  refine tsum_congr fun u ↦ ?_
  dsimp only [g]
  rw [(infLiftL2 ρ u.1).norm_map]

theorem inner_infAnovaSolOp_eq_tsum [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hbdd : BddAbove (Set.range fun u : ActiveSubsets w ↦
      weightSubset w u.1 * univEigval hk 1 ^ u.1.card))
    (f₁ f₂ : WeightedRKHS H₁ w) :
    ⟪infAnovaSolOp hk ha hbdd f₁, infAnovaSolOp hk ha hbdd f₂⟫ =
      ∑' u : ActiveSubsets w,
        ⟪subspaceSolOp hk u.1 (compProj u f₁), subspaceSolOp hk u.1 (compProj u f₂)⟫ := by
  have hterm : ∀ v : ActiveSubsets w,
      ⟪infAnovaSolOp hk ha hbdd f₁, infLiftL2 ρ v.1 (subspaceSolOp hk v.1 (compProj v f₂))⟫ =
        ⟪subspaceSolOp hk v.1 (compProj v f₁), subspaceSolOp hk v.1 (compProj v f₂)⟫ := by
    intro v
    let ell := innerSL ℝ (infLiftL2 ρ v.1 (subspaceSolOp hk v.1 (compProj v f₂)))
    have hmap := (infAnovaSolOp_hasSum hk ha hbdd f₁).map ell.toLinearMap ell.continuous
    have hsingle : ∀ u : ActiveSubsets w,
        ell (infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (compProj u f₁))) =
          if u = v then
            ⟪subspaceSolOp hk v.1 (compProj v f₁), subspaceSolOp hk v.1 (compProj v f₂)⟫
          else 0 := fun u ↦ by
      simp only [ell, innerSL_apply_apply]
      by_cases huv : u = v
      · subst huv
        simp [(infLiftL2 ρ u.1).inner_map_map, real_inner_comm]
      · have huv' : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv, real_inner_comm]
        exact anova_inf_inner_eq_zero hk ha huv' (compProj u f₁) (compProj v f₂)
    have hts := hmap.tsum_eq
    simp only [ell, ContinuousLinearMap.coe_coe, innerSL_apply_apply] at hts
    rw [real_inner_comm] at hts
    rw [← hts]
    change ∑' u : ActiveSubsets w,
        ell (infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (compProj u f₁))) = _
    simp_rw [hsingle]
    exact tsum_ite_eq v _
  let ell2 := innerSL ℝ (infAnovaSolOp hk ha hbdd f₁)
  have hmap2 := (infAnovaSolOp_hasSum hk ha hbdd f₂).map ell2.toLinearMap ell2.continuous
  have hts2 := hmap2.tsum_eq
  simp only [ell2, ContinuousLinearMap.coe_coe, innerSL_apply_apply] at hts2
  rw [← hts2]
  exact tsum_congr hterm

theorem infAnovaSolOp_compIncl [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hbdd : BddAbove (Set.range fun u : ActiveSubsets w ↦
      weightSubset w u.1 * univEigval hk 1 ^ u.1.card))
    (hx₀ : Nonempty (DomainX H₁ w)) (u : ActiveSubsets w) (g : SubspaceRKHS H₁ u.1) :
    infAnovaSolOp hk ha hbdd (compIncl hk hx₀ u g) = infLiftL2 ρ u.1 (subspaceSolOp hk u.1 g) := by
  classical
  have hhas := infAnovaSolOp_hasSum hk ha hbdd (compIncl hk hx₀ u g)
  rw [← hhas.tsum_eq]
  have hterm : ∀ v : ActiveSubsets w,
      infLiftL2 ρ v.1 (subspaceSolOp hk v.1 (compProj v (compIncl hk hx₀ u g))) =
        if v = u then infLiftL2 ρ u.1 (subspaceSolOp hk u.1 g) else 0 := fun v ↦ by
    by_cases hvu : v = u
    · subst hvu
      simp
    · simp [compProj_compIncl_of_ne hk hx₀ hvu g, hvu]
  simp_rw [hterm]
  exact tsum_ite_eq u _

theorem isCompactOperator_infAnovaSolOp_of_tendsto [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hbdd : BddAbove (Set.range fun u : ActiveSubsets w ↦
      weightSubset w u.1 * univEigval hk 1 ^ u.1.card))
    (htend : Tendsto (fun u : ActiveSubsets w ↦
      weightSubset w u.1 * univEigval hk 1 ^ u.1.card) cofinite (nhds 0)) :
    IsCompactOperator (infAnovaSolOp hk ha hbdd) := by
  classical
  let T : ActiveSubsets w → WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ) := fun u ↦
    (infLiftL2 ρ u.1).toContinuousLinearMap ∘L subspaceSolOp hk u.1 ∘L compProj u
  have hT_comp : ∀ u : ActiveSubsets w, IsCompactOperator (T u) := fun u ↦
    ((isCompactOperator_subspaceSolOp hk u.1).comp_clm (compProj u)).clm_comp
      (infLiftL2 ρ u.1).toContinuousLinearMap
  let F : Finset (ActiveSubsets w) → WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ) :=
    fun s ↦ ∑ u ∈ s, T u
  have hF_comp : ∀ s : Finset (ActiveSubsets w), IsCompactOperator (F s) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa [F] using isCompactOperator_zero
    | insert a s ha_not ih =>
      rw [show F (insert a s) = T a + F s from Finset.sum_insert ha_not]
      exact (hT_comp a).add ih
  refine isCompactOperator_of_tendsto (l := atTop) (F := F) ?_
    (Eventually.of_forall hF_comp)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev : ∀ᶠ u : ActiveSubsets w in cofinite,
      weightSubset w u.1 * univEigval hk 1 ^ u.1.card < (ε / 2) ^ 2 := by
    filter_upwards [Metric.tendsto_nhds.mp htend ((ε / 2) ^ 2) (by positivity)] with u hu
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (weightSubset_nonneg w u.1)
      (pow_nonneg (univEigval_pos hk 1).le _))] at hu
    exact hu
  have hfin : {u : ActiveSubsets w |
      ¬ weightSubset w u.1 * univEigval hk 1 ^ u.1.card < (ε / 2) ^ 2}.Finite :=
    Filter.mem_cofinite.mp hev
  let s₀ : Finset (ActiveSubsets w) := hfin.toFinset
  refine Filter.eventually_atTop.mpr ⟨s₀, fun s hs ↦ ?_⟩
  have hbound : ∀ f : WeightedRKHS H₁ w,
      ‖(F s - infAnovaSolOp hk ha hbdd) f‖ ≤ (ε / 2) * ‖f‖ := fun f ↦ by
    rw [sub_apply, norm_sub_rev]
    let g : ActiveSubsets w → Lp ℝ 2 (infMeasure ρ) := fun u ↦ T u f
    have hhas : HasSum g (infAnovaSolOp hk ha hbdd f) := infAnovaSolOp_hasSum hk ha hbdd f
    have hFs : F s f = ∑ u ∈ s, g u := by simp [F, g]
    have htend_diff : Tendsto (fun t : Finset (ActiveSubsets w) ↦
        ‖(∑ u ∈ t, g u) - F s f‖) atTop (nhds ‖infAnovaSolOp hk ha hbdd f - F s f‖) :=
      (hhas.sub_const (F s f)).norm
    refine le_of_tendsto htend_diff (Filter.eventually_atTop.mpr ⟨s, fun t hst ↦ ?_⟩)
    rw [hFs, ← Finset.sum_sdiff hst, add_sub_cancel_right]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have horth : ∀ u v : ActiveSubsets w, u ≠ v → ⟪g u, g v⟫ = 0 := fun u v huv ↦
      anova_inf_inner_eq_zero hk ha (fun h ↦ huv (Subtype.ext h)) (compProj u f) (compProj v f)
    rw [inner_sum_left_eq_zero g horth (t \ s), mul_pow]
    have hle_sum : ∑ u ∈ t \ s, ‖g u‖ ^ 2 ≤
        (ε / 2) ^ 2 * ∑ u ∈ t \ s, (weightSubset w u.1)⁻¹ * ‖compProj u f‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hunot0 : u ∉ s₀ := fun hmem ↦ (Finset.mem_sdiff.mp hu).2 (hs hmem)
      have hlt_eps : weightSubset w u.1 * univEigval hk 1 ^ u.1.card < (ε / 2) ^ 2 := by
        by_contra hnot
        exact hunot0 (hfin.mem_toFinset.mpr hnot)
      exact norm_infAnovaTerm_sq_le hk u hlt_eps.le f
    have hnorm_f : ∑ u ∈ t \ s, (weightSubset w u.1)⁻¹ * ‖compProj u f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [weightedRKHS_norm_sq_eq_tsum f]
      exact (summable_compProj_norm_sq f).sum_le_tsum (t \ s) fun _ _ ↦
        mul_nonneg (inv_nonneg.mpr (weightSubset_nonneg w _)) (sq_nonneg _)
    exact hle_sum.trans (mul_le_mul_of_nonneg_left hnorm_f (sq_nonneg _))
  have hnorm_le : ‖F s - infAnovaSolOp hk ha hbdd‖ ≤ ε / 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) hbound
  rw [dist_eq_norm]
  exact hnorm_le.trans_lt (half_lt_self hε)

theorem IsAssump2.isCompactOperator_infAnovaSolOp [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hw : IsAssump2 hk w) :
    IsCompactOperator (infAnovaSolOp hk ha (hw.bddAbove_weightSubset_eigval hk)) :=
  isCompactOperator_infAnovaSolOp_of_tendsto hk ha (hw.bddAbove_weightSubset_eigval hk)
    (hw.tendsto_weightSubset_eigval hk)

/-- Infinite-variate Gram operator $\mathcal{W} = \mathcal{S}^* \mathcal{S}$ on
$H_{\boldsymbol{\gamma}}^{\mathrm{A}}$. -/
def infAnovaGramOp [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hbdd : BddAbove (Set.range fun u : ActiveSubsets w ↦
      weightSubset w u.1 * univEigval hk 1 ^ u.1.card)) :
    WeightedRKHS H₁ w →L[ℝ] WeightedRKHS H₁ w :=
  ContinuousLinearMap.adjoint (infAnovaSolOp hk ha hbdd) ∘L infAnovaSolOp hk ha hbdd

theorem isCompactOperator_infAnovaGramOp [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hw : IsAssump2 hk w) :
    IsCompactOperator (infAnovaGramOp hk ha (hw.bddAbove_weightSubset_eigval hk)) := by
  unfold infAnovaGramOp
  exact (hw.isCompactOperator_infAnovaSolOp hk ha).clm_comp _

theorem isSymmetric_infAnovaGramOp [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hbdd : BddAbove (Set.range fun u : ActiveSubsets w ↦
      weightSubset w u.1 * univEigval hk 1 ^ u.1.card)) :
    (infAnovaGramOp hk ha hbdd :
      WeightedRKHS H₁ w →ₗ[ℝ] WeightedRKHS H₁ w).IsSymmetric := by
  intro f g
  simp only [infAnovaGramOp, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]

/-- Cauchy–Schwarz solvability condition ensuring unconditional $L^2$-convergence and compactness
of $\mathcal{S} : H_{\boldsymbol{\gamma}} \to L^2(D^{\mathbb{N}^+}, \rho^{\mathbb{N}})$
even without ANOVA orthogonality. -/
def HasWeightedSolOp (hk : IsUnivariateKernel ρ H₁)
    (w : ProductWeights) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧
    Summable (fun u : ActiveSubsets w ↦ (weightSubset w u.1) ^ c) ∧
    BddAbove (Set.range fun u : ActiveSubsets w ↦
      (weightSubset w u.1) ^ (1 - c) * univEigval hk 1 ^ u.1.card)

theorem hasWeightedSolOp_def (hk : IsUnivariateKernel ρ H₁)
    (w : ProductWeights) :
    HasWeightedSolOp hk w ↔
      ∃ c : ℝ, 0 < c ∧ c < 1 ∧
        Summable (fun u : ActiveSubsets w ↦ (weightSubset w u.1) ^ c) ∧
        BddAbove (Set.range fun u : ActiveSubsets w ↦
          (weightSubset w u.1) ^ (1 - c) * univEigval hk 1 ^ u.1.card) := by
  unfold HasWeightedSolOp; rfl

theorem hasWeightedSolOp_of_one_lt_lowerDecayRate
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hgt : 1 < lowerDecayRate w.γ) :
    HasWeightedSolOp hk w := by
  obtain ⟨b, hb_gt, hb_lt⟩ := exists_between hgt
  have hb_ne_top : b ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hb_lt le_top)
  let p : ℝ := b.toReal
  have hp_gt : 1 < p := by
    have hp_lt : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
      rwa [ENNReal.ofReal_toReal hb_ne_top]
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one] at hp_lt
    exact hp_lt
  let c : ℝ := 1 / p
  have hc_pos : 0 < c := by positivity
  have hc_lt : c < 1 := (div_lt_one (lt_trans zero_lt_one hp_gt)).mpr hp_gt
  have hlt_dec : ENNReal.ofReal (1 / c) < lowerDecayRate w.γ := by
    rwa [one_div_one_div, ENNReal.ofReal_toReal hb_ne_top]
  have htend := tendsto_zero_of_pos_lowerDecayRate w (lt_trans zero_lt_one hgt)
  refine ⟨c, hc_pos, hc_lt, summable_weightSubset_rpow_of_lt_lowerDecayRate w hc_pos hlt_dec,
    bddAbove_weightSubset_rpow_mul w htend (sub_pos.mpr hc_lt) (univEigval_pos hk 1).le⟩

private lemma sum_infSolOp_norm_le [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} {c M : ℝ} (_hc0 : 0 < c) (_hc1 : c < 1)
    (_hsum_c : Summable fun u : ActiveSubsets w ↦ (weightSubset w u.1) ^ c)
    (hM_nn : 0 ≤ M)
    (hM : ∀ u : ActiveSubsets w,
      (weightSubset w u.1) ^ (1 - c) * univEigval hk 1 ^ u.1.card ≤ M)
    (s : Finset (ActiveSubsets w)) (f : WeightedRKHS H₁ w) :
    ∑ u ∈ s, ‖infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (compProj u f))‖ ≤
      Real.sqrt ((∑ u ∈ s, (weightSubset w u.1) ^ c) * (M * ‖f‖ ^ 2)) := by
  let a : ActiveSubsets w → ℝ := fun u ↦ (weightSubset w u.1) ^ (c / 2)
  let b : ActiveSubsets w → ℝ := fun u ↦
    (weightSubset w u.1) ^ (-c / 2) * ‖subspaceSolOp hk u.1 (compProj u f)‖
  have hab : ∀ u : ActiveSubsets w,
      ‖infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (compProj u f))‖ = a u * b u := fun u ↦ by
    rw [(infLiftL2 ρ u.1).norm_map]
    dsimp only [a, b]
    rw [← mul_assoc, ← Real.rpow_add u.2, show c / 2 + -c / 2 = 0 by ring, Real.rpow_zero,
      one_mul]
  have ha2 : ∀ u : ActiveSubsets w, a u ^ 2 = (weightSubset w u.1) ^ c := fun u ↦ by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (weightSubset_nonneg w u.1)]
    congr 1
    push_cast
    ring
  have hb2 : ∀ u : ActiveSubsets w,
      b u ^ 2 ≤ M * ((weightSubset w u.1)⁻¹ * ‖compProj u f‖ ^ 2) := fun u ↦ by
    dsimp only [b]
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (weightSubset_nonneg w u.1)]
    have hpow_eq : (weightSubset w u.1) ^ (-c / 2 * (2 : ℕ)) =
        (weightSubset w u.1) ^ (1 - c) * (weightSubset w u.1)⁻¹ := by
      have hexp : -c / 2 * (2 : ℕ) = (1 - c) + (-1 : ℝ) := by
        push_cast
        ring
      rw [hexp, Real.rpow_add u.2, Real.rpow_neg_one]
    rw [hpow_eq]
    calc
      (weightSubset w u.1) ^ (1 - c) * (weightSubset w u.1)⁻¹ *
          ‖subspaceSolOp hk u.1 (compProj u f)‖ ^ 2
        ≤ (weightSubset w u.1) ^ (1 - c) * (weightSubset w u.1)⁻¹ *
            (univEigval hk 1 ^ u.1.card * ‖compProj u f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (norm_subspaceSolOp_sq_le hk u.1 (compProj u f))
            (mul_nonneg (Real.rpow_nonneg (weightSubset_nonneg w u.1) _)
              (inv_nonneg.mpr (weightSubset_nonneg w u.1)))
      _ = ((weightSubset w u.1) ^ (1 - c) * univEigval hk 1 ^ u.1.card) *
            ((weightSubset w u.1)⁻¹ * ‖compProj u f‖ ^ 2) := by ring
      _ ≤ M * ((weightSubset w u.1)⁻¹ * ‖compProj u f‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (hM u)
            (mul_nonneg (inv_nonneg.mpr (weightSubset_nonneg w u.1)) (sq_nonneg _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have hsq : (∑ u ∈ s, ‖infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (compProj u f))‖) ^ 2 ≤
      (∑ u ∈ s, (weightSubset w u.1) ^ c) * (M * ‖f‖ ^ 2) := by
    calc
      (∑ u ∈ s, ‖infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (compProj u f))‖) ^ 2
        = (∑ u ∈ s, a u * b u) ^ 2 := by rw [Finset.sum_congr rfl fun u _ ↦ hab u]
      _ ≤ (∑ u ∈ s, a u ^ 2) * ∑ u ∈ s, b u ^ 2 := hcs
      _ ≤ (∑ u ∈ s, (weightSubset w u.1) ^ c) *
            ∑ u ∈ s, M * ((weightSubset w u.1)⁻¹ * ‖compProj u f‖ ^ 2) := by
          refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (weightSubset_nonneg w _) _)
          · exact (Finset.sum_congr rfl fun u _ ↦ ha2 u).le
          · exact Finset.sum_le_sum fun u _ ↦ hb2 u
      _ = (∑ u ∈ s, (weightSubset w u.1) ^ c) *
            (M * ∑ u ∈ s, (weightSubset w u.1)⁻¹ * ‖compProj u f‖ ^ 2) := by
          congr 1
          rw [Finset.mul_sum]
      _ ≤ (∑ u ∈ s, (weightSubset w u.1) ^ c) * (M * ‖f‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (weightSubset_nonneg w _) _)
          refine mul_le_mul_of_nonneg_left ?_ hM_nn
          rw [weightedRKHS_norm_sq_eq_tsum f]
          exact (summable_compProj_norm_sq f).sum_le_tsum s fun _ _ ↦
            mul_nonneg (inv_nonneg.mpr (weightSubset_nonneg w _)) (sq_nonneg _)
  have h_all : 0 ≤ (∑ u ∈ s, (weightSubset w u.1) ^ c) * (M * ‖f‖ ^ 2) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (weightSubset_nonneg w _) _)
      (mul_nonneg hM_nn (sq_nonneg _))
  exact (Real.le_sqrt (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) h_all).mpr hsq

private lemma summable_infSolOp_norm_of_witness [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hsum_c : Summable fun u : ActiveSubsets w ↦ (weightSubset w u.1) ^ c)
    (hbdd_c : BddAbove (Set.range fun u : ActiveSubsets w ↦
      (weightSubset w u.1) ^ (1 - c) * univEigval hk 1 ^ u.1.card))
    (f : WeightedRKHS H₁ w) :
    Summable fun u : ActiveSubsets w ↦
      ‖infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (compProj u f))‖ := by
  let C : ℝ := ∑' u : ActiveSubsets w, (weightSubset w u.1) ^ c
  let M : ℝ := sSup (Set.range fun u : ActiveSubsets w ↦
    (weightSubset w u.1) ^ (1 - c) * univEigval hk 1 ^ u.1.card)
  have hM_nn : 0 ≤ M := by
    have h0 : 0 ≤ (weightSubset w (emptyActive w).1) ^ (1 - c) *
        univEigval hk 1 ^ (emptyActive w).1.card :=
      mul_nonneg (Real.rpow_nonneg (weightSubset_nonneg w _) _)
        (pow_nonneg (univEigval_pos hk 1).le _)
    exact h0.trans (le_csSup hbdd_c ⟨emptyActive w, rfl⟩)
  refine summable_of_sum_le (fun _ ↦ norm_nonneg _) (c := Real.sqrt (C * (M * ‖f‖ ^ 2)))
    fun s ↦ ?_
  refine (sum_infSolOp_norm_le hk hc0 hc1 hsum_c hM_nn
    (fun u ↦ le_csSup hbdd_c ⟨u, rfl⟩) s f).trans ?_
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hM_nn (sq_nonneg _)))
  exact hsum_c.sum_le_tsum s fun _ _ ↦ Real.rpow_nonneg (weightSubset_nonneg w _) _

/-- General infinite-variate solution operator $\mathcal{S} : H_{\boldsymbol{\gamma}} \to
L^2(D^{\mathbb{N}^+}, \rho^{\mathbb{N}})$ under `HasWeightedSolOp`. -/
def infSolOp [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    (hws : HasWeightedSolOp hk w) :
    WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ) :=
  let c : ℝ := Classical.choose hws
  have hc0 : 0 < c := (Classical.choose_spec hws).1
  have hc1 : c < 1 := (Classical.choose_spec hws).2.1
  have hsum_c : Summable fun u : ActiveSubsets w ↦ (weightSubset w u.1) ^ c :=
    (Classical.choose_spec hws).2.2.1
  have hbdd_c : BddAbove (Set.range fun u : ActiveSubsets w ↦
      (weightSubset w u.1) ^ (1 - c) * univEigval hk 1 ^ u.1.card) :=
    (Classical.choose_spec hws).2.2.2
  let C : ℝ := ∑' u : ActiveSubsets w, (weightSubset w u.1) ^ c
  let M : ℝ := sSup (Set.range fun u : ActiveSubsets w ↦
    (weightSubset w u.1) ^ (1 - c) * univEigval hk 1 ^ u.1.card)
  have hC_nn : 0 ≤ C := tsum_nonneg fun _ ↦ Real.rpow_nonneg (weightSubset_nonneg w _) _
  have hM_nn : 0 ≤ M := by
    have h0 : 0 ≤ (weightSubset w (emptyActive w).1) ^ (1 - c) *
        univEigval hk 1 ^ (emptyActive w).1.card :=
      mul_nonneg (Real.rpow_nonneg (weightSubset_nonneg w _) _)
        (pow_nonneg (univEigval_pos hk 1).le _)
    exact h0.trans (le_csSup hbdd_c ⟨emptyActive w, rfl⟩)
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ∑' u : ActiveSubsets w, infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (compProj u f))
      map_add' := fun f g ↦ by
        have hf := (summable_infSolOp_norm_of_witness hk hc0 hc1 hsum_c hbdd_c f).of_norm
        have hg := (summable_infSolOp_norm_of_witness hk hc0 hc1 hsum_c hbdd_c g).of_norm
        rw [← hf.tsum_add hg]
        refine tsum_congr fun u ↦ ?_
        simp only [map_add]
      map_smul' := fun r f ↦ by
        have hf := (summable_infSolOp_norm_of_witness hk hc0 hc1 hsum_c hbdd_c f).of_norm
        rw [RingHom.id_apply, ← hf.tsum_const_smul r]
        refine tsum_congr fun u ↦ ?_
        simp only [map_smul] }
    (Real.sqrt (C * M))
    fun f ↦ by
      have hnorm := summable_infSolOp_norm_of_witness hk hc0 hc1 hsum_c hbdd_c f
      have hle_tsum : ∑' u : ActiveSubsets w,
          ‖infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (compProj u f))‖ ≤
          Real.sqrt (C * M) * ‖f‖ := by
        have hsqrt_eq : Real.sqrt (C * M) * ‖f‖ = Real.sqrt (C * (M * ‖f‖ ^ 2)) := by
          calc
            Real.sqrt (C * M) * ‖f‖
              = Real.sqrt (C * M) * Real.sqrt (‖f‖ ^ 2) := by rw [Real.sqrt_sq (norm_nonneg f)]
            _ = Real.sqrt (C * M * ‖f‖ ^ 2) :=
              (Real.sqrt_mul (mul_nonneg hC_nn hM_nn) (‖f‖ ^ 2)).symm
            _ = Real.sqrt (C * (M * ‖f‖ ^ 2)) := by ring_nf
        rw [hsqrt_eq]
        refine hnorm.tsum_le_of_sum_le fun s ↦ ?_
        refine (sum_infSolOp_norm_le hk hc0 hc1 hsum_c hM_nn
          (fun u ↦ le_csSup hbdd_c ⟨u, rfl⟩) s f).trans ?_
        refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hM_nn (sq_nonneg _)))
        exact hsum_c.sum_le_tsum s fun _ _ ↦ Real.rpow_nonneg (weightSubset_nonneg w _) _
      exact (norm_tsum_le_tsum_norm hnorm).trans hle_tsum

theorem infSolOp_hasSum [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hws : HasWeightedSolOp hk w) (f : WeightedRKHS H₁ w) :
    HasSum (fun u : ActiveSubsets w ↦ infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (compProj u f)))
      (infSolOp hk hws f) := by
  let c : ℝ := Classical.choose hws
  have hc0 : 0 < c := (Classical.choose_spec hws).1
  have hc1 : c < 1 := (Classical.choose_spec hws).2.1
  have hsum_c := (Classical.choose_spec hws).2.2.1
  have hbdd_c := (Classical.choose_spec hws).2.2.2
  exact (summable_infSolOp_norm_of_witness hk hc0 hc1 hsum_c hbdd_c f).of_norm.hasSum

theorem infSolOp_compIncl [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hws : HasWeightedSolOp hk w) (hx₀ : Nonempty (DomainX H₁ w))
    (u : ActiveSubsets w) (g : SubspaceRKHS H₁ u.1) :
    infSolOp hk hws (compIncl hk hx₀ u g) = infLiftL2 ρ u.1 (subspaceSolOp hk u.1 g) := by
  classical
  have hhas := infSolOp_hasSum hk hws (compIncl hk hx₀ u g)
  rw [← hhas.tsum_eq]
  have hterm : ∀ v : ActiveSubsets w,
      infLiftL2 ρ v.1 (subspaceSolOp hk v.1 (compProj v (compIncl hk hx₀ u g))) =
        if v = u then infLiftL2 ρ u.1 (subspaceSolOp hk u.1 g) else 0 := fun v ↦ by
    by_cases hvu : v = u
    · subst hvu
      simp
    · simp [compProj_compIncl_of_ne hk hx₀ hvu g, hvu]
  simp_rw [hterm]
  exact tsum_ite_eq u _

theorem infAnovaSolOp_eq_infSolOp [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hbdd : BddAbove (Set.range fun u : ActiveSubsets w ↦
      weightSubset w u.1 * univEigval hk 1 ^ u.1.card))
    (hws : HasWeightedSolOp hk w) :
    infAnovaSolOp hk ha hbdd = infSolOp hk hws := by
  ext1 f
  exact (infAnovaSolOp_hasSum hk ha hbdd f).unique (infSolOp_hasSum hk hws f)

theorem isCompactOperator_infSolOp [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hws : HasWeightedSolOp hk w) :
    IsCompactOperator (infSolOp hk hws) := by
  classical
  let c : ℝ := Classical.choose hws
  have hc0 : 0 < c := (Classical.choose_spec hws).1
  have hc1 : c < 1 := (Classical.choose_spec hws).2.1
  have hsum_c := (Classical.choose_spec hws).2.2.1
  have hbdd_c := (Classical.choose_spec hws).2.2.2
  let M : ℝ := sSup (Set.range fun u : ActiveSubsets w ↦
    (weightSubset w u.1) ^ (1 - c) * univEigval hk 1 ^ u.1.card)
  have hM_nn : 0 ≤ M := by
    have h0 : 0 ≤ (weightSubset w (emptyActive w).1) ^ (1 - c) *
        univEigval hk 1 ^ (emptyActive w).1.card :=
      mul_nonneg (Real.rpow_nonneg (weightSubset_nonneg w _) _)
        (pow_nonneg (univEigval_pos hk 1).le _)
    exact h0.trans (le_csSup hbdd_c ⟨emptyActive w, rfl⟩)
  let T : ActiveSubsets w → WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ) := fun u ↦
    (infLiftL2 ρ u.1).toContinuousLinearMap ∘L subspaceSolOp hk u.1 ∘L compProj u
  have hT_comp : ∀ u : ActiveSubsets w, IsCompactOperator (T u) := fun u ↦
    ((isCompactOperator_subspaceSolOp hk u.1).comp_clm (compProj u)).clm_comp
      (infLiftL2 ρ u.1).toContinuousLinearMap
  let F : Finset (ActiveSubsets w) → WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ) :=
    fun s ↦ ∑ u ∈ s, T u
  have hF_comp : ∀ s : Finset (ActiveSubsets w), IsCompactOperator (F s) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa [F] using isCompactOperator_zero
    | insert a s ha_not ih =>
      rw [show F (insert a s) = T a + F s from Finset.sum_insert ha_not]
      exact (hT_comp a).add ih
  refine isCompactOperator_of_tendsto (l := atTop) (F := F) ?_
    (Eventually.of_forall hF_comp)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := (ε / 2) ^ 2 / (M + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hsum_c.hasSum δ hδ)
  have hs₀_diff : (∑' u : ActiveSubsets w, (weightSubset w u.1) ^ c) -
      ∑ u ∈ s₀, (weightSubset w u.1) ^ c < δ := by
    have h0 := hs₀ s₀ le_rfl
    have hle := hsum_c.sum_le_tsum s₀ fun _ _ ↦ Real.rpow_nonneg (weightSubset_nonneg w _) _
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at h0
    exact h0
  refine Filter.eventually_atTop.mpr ⟨s₀, fun s hs ↦ ?_⟩
  have hbound : ∀ f : WeightedRKHS H₁ w,
      ‖(F s - infSolOp hk hws) f‖ ≤ (ε / 2) * ‖f‖ := fun f ↦ by
    rw [sub_apply, norm_sub_rev]
    let g : ActiveSubsets w → Lp ℝ 2 (infMeasure ρ) := fun u ↦ T u f
    have hhas : HasSum g (infSolOp hk hws f) := infSolOp_hasSum hk hws f
    have hFs : F s f = ∑ u ∈ s, g u := by simp [F, g]
    have htend_diff : Tendsto (fun t : Finset (ActiveSubsets w) ↦
        ‖(∑ u ∈ t, g u) - F s f‖) atTop (nhds ‖infSolOp hk hws f - F s f‖) :=
      (hhas.sub_const (F s f)).norm
    refine le_of_tendsto htend_diff (Filter.eventually_atTop.mpr ⟨s, fun t hst ↦ ?_⟩)
    rw [hFs, ← Finset.sum_sdiff hst, add_sub_cancel_right]
    have hsum_tail : ∑ u ∈ t \ s, (weightSubset w u.1) ^ c ≤ δ := by
      have hdisj : Disjoint s₀ (t \ s) := Finset.disjoint_left.mpr fun u hu0 huts ↦
        (Finset.mem_sdiff.mp huts).2 (hs hu0)
      have hunion : (∑ u ∈ s₀, (weightSubset w u.1) ^ c) +
          ∑ u ∈ t \ s, (weightSubset w u.1) ^ c ≤
          ∑' u : ActiveSubsets w, (weightSubset w u.1) ^ c := by
        rw [← Finset.sum_union hdisj]
        exact hsum_c.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (weightSubset_nonneg w _) _
      linarith
    have hnorm_sum := (norm_sum_le (t \ s) g).trans
      (sum_infSolOp_norm_le hk hc0 hc1 hsum_c hM_nn
        (fun u ↦ le_csSup hbdd_c ⟨u, rfl⟩) (t \ s) f)
    refine hnorm_sum.trans ?_
    have hprod_le : (∑ u ∈ t \ s, (weightSubset w u.1) ^ c) * (M * ‖f‖ ^ 2) ≤
        ((ε / 2) * ‖f‖) ^ 2 := by
      calc
        (∑ u ∈ t \ s, (weightSubset w u.1) ^ c) * (M * ‖f‖ ^ 2)
          ≤ δ * (M * ‖f‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hsum_tail (mul_nonneg hM_nn (sq_nonneg _))
        _ ≤ δ * ((M + 1) * ‖f‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hδ.le
            exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = ((ε / 2) * ‖f‖) ^ 2 := by
            dsimp only [δ]
            have hM1 : M + 1 ≠ 0 := by linarith
            field_simp
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, hprod_le⟩)
  have hnorm_le : ‖F s - infSolOp hk hws‖ ≤ ε / 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) hbound
  rw [dist_eq_norm]
  exact hnorm_le.trans_lt (half_lt_self hε)

private lemma coeFn_sum_ae {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Type*} (s : Finset ι) (g : ι → Lp ℝ 2 μ) :
    ((∑ u ∈ s, g u : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] fun x : α ↦ ∑ u ∈ s, g u x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 μ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ u ∈ s, g u), ih] with x hadd hs
    rw [hadd, Pi.add_apply, hs]

theorem ae_eq_eval_of_hasSum_infLiftL2 [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    (hx_ae : ∀ᵐ x : ℕ+ → D ∂(infMeasure ρ), x ∈ DomainXSet H₁ w)
    {f : WeightedRKHS H₁ w} {g : Lp ℝ 2 (infMeasure ρ)}
    (hhas : HasSum (fun u : ActiveSubsets w ↦ infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (compProj u f)))
      g) :
    ∀ᵐ x : ℕ+ → D ∂(infMeasure ρ), ∃ hx : x ∈ DomainXSet H₁ w, g x = f ⟨x, hx⟩ := by
  have : Nonempty (ActiveSubsets w) := ⟨emptyActive w⟩
  obtain ⟨surj, hsurj⟩ := exists_surjective_nat (ActiveSubsets w)
  let exhaust : ℕ → Finset (ActiveSubsets w) := fun n ↦ (Finset.range n).image surj
  have hexhaust_tend : Tendsto exhaust atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    choose idx hidx using fun u : ActiveSubsets w ↦ hsurj u
    refine ⟨(s.sup idx) + 1, fun n hn u hu ↦ ?_⟩
    refine Finset.mem_image.mpr ⟨idx u, Finset.mem_range.mpr ?_, hidx u⟩
    have hle : idx u ≤ s.sup idx := Finset.le_sup hu
    omega
  let term : ActiveSubsets w → Lp ℝ 2 (infMeasure ρ) := fun u ↦
    infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (compProj u f))
  have htend_lp : Tendsto (fun n : ℕ ↦ ∑ u ∈ exhaust n, term u) atTop (nhds g) :=
    hhas.comp hexhaust_tend
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp htend_lp).exists_seq_tendsto_ae
  have hterm_ae : ∀ u : ActiveSubsets w, ∀ᵐ x : ℕ+ → D ∂(infMeasure ρ),
      term u x = compProj u f (u.1.restrict x) := fun u ↦ by
    have hae1 := infLiftL2_ae_eq ρ u.1 (subspaceSolOp hk u.1 (compProj u f))
    have hae2 := (measurePreserving_finsetRestrict ρ u.1).quasiMeasurePreserving.ae
      (subspaceSolOp_ae_eq hk u.1 (compProj u f))
    filter_upwards [hae1, hae2] with x hx1 hx2
    exact hx1.trans hx2
  have hsum_ae : ∀ n : ℕ, ∀ᵐ x : ℕ+ → D ∂(infMeasure ρ),
      ((∑ u ∈ exhaust n, term u : Lp ℝ 2 (infMeasure ρ)) x) =
        ∑ u ∈ exhaust n, term u x := fun n ↦ coeFn_sum_ae (infMeasure ρ) (exhaust n) term
  have hall_term : ∀ᵐ x : ℕ+ → D ∂(infMeasure ρ), ∀ u : ActiveSubsets w,
      term u x = compProj u f (u.1.restrict x) := ae_all_iff.mpr hterm_ae
  have hall_sum : ∀ᵐ x : ℕ+ → D ∂(infMeasure ρ), ∀ n : ℕ,
      ((∑ u ∈ exhaust n, term u : Lp ℝ 2 (infMeasure ρ)) x) =
        ∑ u ∈ exhaust n, term u x := ae_all_iff.mpr hsum_ae
  filter_upwards [hx_ae, hns_ae, hall_term, hall_sum] with x hx hlim htu hsu
  refine ⟨hx, ?_⟩
  have hlim' : Tendsto (fun k : ℕ ↦ ∑ u ∈ exhaust (ns k), compProj u f (u.1.restrict x))
      atTop (nhds (g x)) := by
    refine hlim.congr fun k ↦ ?_
    rw [hsu (ns k)]
    exact Finset.sum_congr rfl fun u _ ↦ htu u
  have heval : Tendsto (fun k : ℕ ↦ ∑ u ∈ exhaust (ns k), compProj u f (u.1.restrict x))
      atTop (nhds (f ⟨x, hx⟩)) :=
    (weightedRKHS_hasSum_eval f ⟨x, hx⟩).comp (hexhaust_tend.comp hns_mono.tendsto_atTop)
  exact tendsto_nhds_unique hlim' heval

theorem infAnovaSolOp_ae_eq [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hbdd : BddAbove (Set.range fun u : ActiveSubsets w ↦
      weightSubset w u.1 * univEigval hk 1 ^ u.1.card))
    (hsum : Summable w.γ) (f : WeightedRKHS H₁ w) :
    ∀ᵐ x : ℕ+ → D ∂(infMeasure ρ),
      ∃ hx : x ∈ DomainXSet H₁ w, infAnovaSolOp hk ha hbdd f x = f ⟨x, hx⟩ :=
  ae_eq_eval_of_hasSum_infLiftL2 hk (ae_mem_domainX hk hsum) (infAnovaSolOp_hasSum hk ha hbdd f)

theorem infSolOp_ae_eq [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hws : HasWeightedSolOp hk w) (hsum : Summable w.γ)
    (f : WeightedRKHS H₁ w) :
    ∀ᵐ x : ℕ+ → D ∂(infMeasure ρ),
      ∃ hx : x ∈ DomainXSet H₁ w, infSolOp hk hws f x = f ⟨x, hx⟩ :=
  ae_eq_eval_of_hasSum_infLiftL2 hk (ae_mem_domainX hk hsum) (infSolOp_hasSum hk hws f)

end WeightedSolOp

end Papers.arxiv_2301_13177
