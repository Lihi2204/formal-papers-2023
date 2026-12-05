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

public import Papers.arxiv_2301_13177.CostAndComplexity

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Sum
import all Papers.arxiv_2301_13177.CostAndComplexity

/-!
# Non-ANOVA Lower Bounds, Scaled Weights, and Concrete Non-ANOVA RKHS

This module formalizes the first part of Section 4 of Harsha, Gnewuch, and Wnuk
(`arXiv:2301.13177`):

- The upper convergence rate bound `pr:nA_low_err` (`nonAnova_convRate_le`) and the matching
  integration lower bound remark (`L829`, `nonAnova_integration_lower_bound`) in non-ANOVA spaces;
- Scaled product weights $\widehat{\boldsymbol{\gamma}}_c$ (`le:scaled_Wt_nA`), their decay
  rate, Assumption 2 inheritance, isometric equivalence $H_{\boldsymbol{\gamma}} \simeq
  H_{\widehat{\boldsymbol{\gamma}}, c}$, continuous inclusion
  $H_{\boldsymbol{\gamma}} \subseteq H_{\widehat{\boldsymbol{\gamma}}, c}$, and the
  Cauchy–Schwarz error estimate (`eq:nA_err`, `nonAnova_cauchySchwarz_err`);
- An explicit infinite-dimensional non-ANOVA univariate RKHS `CeRKHS` over `(ℕ, ceMeasure)` with
  $\lambda_1 < 995/1000$ and unit test function `ceE1` satisfying
  $\|S_1 e_1\|_{L^2}^2 = 99/100$, supporting the refutation of the literal unscaled error claim in
  `Prop:low_bound_non-ANOVA`.

## Main declarations

- `Papers.«arxiv-2301.13177».nonAnovaWitness`, `nonAnova_convRate_le`,
  `nonAnova_integration_lower_bound`.
- `Papers.«arxiv-2301.13177».scaledWeights`, `scaledOrthoEquiv`, `scaledWeightedEquiv`,
  `scaledOrthoIncl`, `scaledWeightedIncl`, `nonAnova_cauchySchwarz_err`.
- `Papers.«arxiv-2301.13177».ceMeasure`, `CeRKHS`, `ce_hk`, `ce_not_anova`,
  `ce_eigval_one_lt`, `ceE1`.

## Source correspondence

- `HGW_L2_Approx_MCQMC2022_rev1.tex`, Section 4 (Proposition 1, Lemma 6, and the integration
  lower-bound remark).
- Note on `nonAnova_cauchySchwarz_err`: summability of the subspace residual squares is
  explicitly assumed to guard totalized `tsum`.
-/

public noncomputable section

open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace
open Filter MeasureTheory

namespace Papers.arxiv_2301_13177

/-! ### Upper Bound on Convergence Rate in Non-ANOVA Spaces (`pr:nA_low_err`) -/

section NonAnovaUpperRate

private lemma inner_sum_left_eq_zero' {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : ι → E) (horth : ∀ i j : ι, i ≠ j → ⟪g i, g j⟫ = 0)
    (s : Finset ι) : ‖∑ i ∈ s, g i‖ ^ 2 = ∑ i ∈ s, ‖g i‖ ^ 2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ horth i j hji.symm)
    fun h ↦ (h hi).elim, real_inner_self_eq_norm_sq]

private lemma summable_of_orthogonal_norm_sq' {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (g : ι → E)
    (horth : ∀ i j : ι, i ≠ j → ⟪g i, g j⟫ = 0) (hsum : Summable fun i : ι ↦ ‖g i‖ ^ 2) :
    Summable g ∧ ‖∑' i : ι, g i‖ ^ 2 = ∑' i : ι, ‖g i‖ ^ 2 := by
  classical
  have hhas := hsum.hasSum
  have hcauchy : CauchySeq fun s : Finset ι ↦ ∑ i ∈ s, g i := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp
      (Metric.tendsto_nhds.mp hhas ((ε / 2) ^ 2) (by positivity))
    have hsub {s : Finset ι} (hs : s₀ ⊆ s) :
        dist (∑ i ∈ s, g i) (∑ i ∈ s₀, g i) < ε / 2 := by
      rw [dist_eq_norm, ← Finset.sum_sdiff hs, add_sub_cancel_right]
      refine (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [inner_sum_left_eq_zero' g horth (s \ s₀)]
      have hs0 := hs₀ s₀ le_rfl
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (hsum.sum_le_tsum s₀ fun _ _ ↦ sq_nonneg _))] at hs0
      have hadd := Finset.sum_sdiff hs (f := fun i ↦ ‖g i‖ ^ 2)
      linarith [hsum.sum_le_tsum s fun _ _ ↦ sq_nonneg _]
    exact ⟨s₀, fun s hs t ht ↦ (dist_triangle_right _ _ _).trans_lt
      ((add_lt_add (hsub hs) (hsub ht)).trans_eq (add_halves ε))⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hsg : Summable g := ⟨L, hL⟩
  have ht1 := hsg.hasSum.norm.pow 2
  simp_rw [inner_sum_left_eq_zero' g horth] at ht1
  exact ⟨hsg, tendsto_nhds_unique ht1 hhas⟩

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

private abbrev singletonActive {w : ProductWeights} (hw_pos : ∀ j : ℕ+, 0 < w.γ j) (j : ℕ+) :
    ActiveSubsets w :=
  ⟨{j}, by simp [hw_pos j]⟩

private lemma summable_gamma_tail {w : ProductWeights} (hsum : Summable w.γ) (L : ℕ) :
    Summable fun j : {j : ℕ+ // L < (j : ℕ)} ↦ w.γ j.1 :=
  hsum.comp_injective Subtype.val_injective

private lemma tsum_gamma_tail_pos {w : ProductWeights} (hw_pos : ∀ j : ℕ+, 0 < w.γ j)
    (hsum : Summable w.γ) (L : ℕ) : 0 < ∑' j : {j : ℕ+ // L < (j : ℕ)}, w.γ j.1 :=
  (hw_pos ⟨L + 1, Nat.succ_pos L⟩).trans_le ((summable_gamma_tail hsum L).le_tsum
    ⟨⟨L + 1, Nat.succ_pos L⟩, Nat.lt_succ_self L⟩ fun j _ ↦ (hw_pos j.1).le)

private lemma summable_nonAnova_terms (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    (hw_pos : ∀ j : ℕ+, 0 < w.γ j) (hsum : Summable w.γ) (hx₀ : Nonempty (DomainX H₁ w))
    (h : H₁) (L : ℕ) :
    Summable (fun j : {j : ℕ+ // L < (j : ℕ)} ↦
        w.γ j.1 • compIncl hk hx₀ (singletonActive hw_pos j.1) (singletonSubspaceEquiv H₁ j.1 h)) ∧
      ‖∑' j : {j : ℕ+ // L < (j : ℕ)},
        w.γ j.1 • compIncl hk hx₀ (singletonActive hw_pos j.1)
          (singletonSubspaceEquiv H₁ j.1 h)‖ ^ 2 =
      (∑' j : {j : ℕ+ // L < (j : ℕ)}, w.γ j.1) * ‖h‖ ^ 2 := by
  let g : {j : ℕ+ // L < (j : ℕ)} → WeightedRKHS H₁ w := fun j ↦
    w.γ j.1 • compIncl hk hx₀ (singletonActive hw_pos j.1) (singletonSubspaceEquiv H₁ j.1 h)
  have horth (i j : {j : ℕ+ // L < (j : ℕ)}) (hij : i ≠ j) : ⟪g i, g j⟫ = 0 := by
    have hne : singletonActive hw_pos i.1 ≠ singletonActive hw_pos j.1 := fun heq ↦
      hij (Subtype.ext (Finset.singleton_injective (congrArg Subtype.val heq)))
    simp only [g, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      inner_compIncl_eq_zero hk hx₀ hne, mul_zero]
  have hnorm_eq (j : {j : ℕ+ // L < (j : ℕ)}) : ‖g j‖ ^ 2 = w.γ j.1 * ‖h‖ ^ 2 := by
    dsimp only [g]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_compIncl_sq,
      (singletonSubspaceEquiv H₁ j.1).norm_map, weightSubset_singleton]
    have hne : w.γ j.1 ≠ 0 := (hw_pos j.1).ne'; field_simp
  obtain ⟨hsg, hnsq⟩ := summable_of_orthogonal_norm_sq' g horth
    (((summable_gamma_tail hsum L).mul_right (‖h‖ ^ 2)).congr fun j ↦ (hnorm_eq j).symm)
  exact ⟨hsg, by rw [hnsq, ← tsum_mul_right]; exact tsum_congr hnorm_eq⟩

/-- Worst-case test function $f^\ast = \kappa^{-1} \sum_{j > L} \gamma_j h(x_j) \in
H_{\boldsymbol{\gamma}}$ used in Proposition `pr:nA_low_err` and the integration lower bound. -/
def nonAnovaWitness (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    (hw_pos : ∀ j : ℕ+, 0 < w.γ j) (_hsum : Summable w.γ)
    (hx₀ : Nonempty (DomainX H₁ w)) (h : H₁) (L : ℕ) : WeightedRKHS H₁ w :=
  (Real.sqrt (∑' j : {j : ℕ+ // L < (j : ℕ)}, w.γ j.1))⁻¹ •
    ∑' j : {j : ℕ+ // L < (j : ℕ)},
      w.γ j.1 • compIncl hk hx₀ (singletonActive hw_pos j.1) (singletonSubspaceEquiv H₁ j.1 h)

theorem norm_nonAnovaWitness (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    (hw_pos : ∀ j : ℕ+, 0 < w.γ j) (hsum : Summable w.γ)
    (hx₀ : Nonempty (DomainX H₁ w)) {h : H₁} (hh : ‖h‖ = 1) (L : ℕ) :
    ‖nonAnovaWitness hk hw_pos hsum hx₀ h L‖ = 1 := by
  have hS_pos := tsum_gamma_tail_pos hw_pos hsum L
  have hraw := (summable_nonAnova_terms hk hw_pos hsum hx₀ h L).2
  rw [hh, one_pow, mul_one] at hraw; dsimp only [nonAnovaWitness]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    ← Real.sqrt_sq (norm_nonneg _), hraw, inv_mul_cancel₀ (Real.sqrt_pos.mpr hS_pos).ne']

theorem linAlgo_active_coord_le {w : ProductWeights} {cost : ℕ → ℝ} (hcost_fn : CostFn cost)
    {s c_cost : ℝ} (hs : 0 < s) (hc_cost : 0 < c_cost)
    (hc_ge : ∀ k : ℕ+, c_cost * (k : ℝ) ^ s ≤ cost k) {N : ℕ}
    (A : LinAlgo D ρ H₁ w) (hA_cost : nssCost cost A ≤ (N : ℝ)) :
    ∀ j : Fin A.n, ∀ v : ActiveSubsets w, compProj v (A.η j) ≠ 0 →
      ∀ i ∈ v.1, (i : ℕ) ≤ Nat.floor (((N : ℝ) / c_cost) ^ (1 / s)) := by
  intro j v hv i hi
  let m : ℕ := finsetMax (minSupport w (A.u j).1 (A.η j))
  have him_le : (i : ℕ) ≤ m :=
    le_finsetMax (mem_minSupport_iff.mpr ⟨A.support_mem j v hv hi, v, hi, hv⟩)
  have hcost_m : cost m ≤ nssCost cost A := Finset.single_le_sum
    (f := fun k : Fin A.n ↦ cost (finsetMax (minSupport w (A.u k).1 (A.η k))))
    (fun k _ ↦ zero_le_one.trans (((costFn_def cost).mp hcost_fn).2 _)) (Finset.mem_univ j)
  have hcm : c_cost * (m : ℝ) ^ s ≤ cost m := by
    simpa using hc_ge ⟨m, lt_of_lt_of_le i.pos him_le⟩
  have hpow_le : (m : ℝ) ^ s ≤ (N : ℝ) / c_cost :=
    (le_div_iff₀ hc_cost).mpr (by linarith [hcm, hcost_m.trans hA_cost])
  have hrpow_le : (m : ℝ) ≤ ((N : ℝ) / c_cost) ^ (1 / s) := by
    have hle := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg m) s) hpow_le
      (one_div_pos.mpr hs).le
    rwa [← Real.rpow_mul (Nat.cast_nonneg m), mul_one_div_cancel hs.ne', Real.rpow_one] at hle
  exact him_le.trans ((Nat.le_floor_iff
    (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg N) hc_cost.le) _)).mpr hrpow_le)

theorem inner_linAlgo_nonAnovaWitness_eq_zero (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    (hw_pos : ∀ j : ℕ+, 0 < w.γ j) (hsum : Summable w.γ) (hx₀ : Nonempty (DomainX H₁ w))
    (h : H₁) {cost : ℕ → ℝ} (hcost_fn : CostFn cost) {s c_cost : ℝ} (hs : 0 < s)
    (hc_cost : 0 < c_cost) (hc_ge : ∀ k : ℕ+, c_cost * (k : ℝ) ^ s ≤ cost k) {N : ℕ}
    (A : LinAlgo D ρ H₁ w) (hA_cost : nssCost cost A ≤ (N : ℝ)) (k : Fin A.n) :
    ⟪A.η k, nonAnovaWitness hk hw_pos hsum hx₀ h
      (Nat.floor (((N : ℝ) / c_cost) ^ (1 / s)))⟫ = 0 := by
  let L := Nat.floor (((N : ℝ) / c_cost) ^ (1 / s))
  have hmap := (summable_nonAnova_terms hk hw_pos hsum hx₀ h L).1.hasSum.map
    (innerSL ℝ (A.η k)).toLinearMap (innerSL ℝ (A.η k)).continuous
  have hzero (j : {j : ℕ+ // L < (j : ℕ)}) :
      ⟪A.η k, w.γ j.1 • compIncl hk hx₀ (singletonActive hw_pos j.1)
        (singletonSubspaceEquiv H₁ j.1 h)⟫ = 0 := by
    rw [inner_smul_right, inner_compIncl_left]
    have hproj0 : compProj (singletonActive hw_pos j.1) (A.η k) = 0 := by
      by_contra hne
      exact not_le_of_gt j.2 (linAlgo_active_coord_le hcost_fn hs hc_cost hc_ge A hA_cost k
        (singletonActive hw_pos j.1) hne j.1 (Finset.mem_singleton_self j.1))
    rw [hproj0, inner_zero_left, mul_zero, mul_zero]
  dsimp only [nonAnovaWitness]; rw [inner_smul_right]
  change _ * ((innerSL ℝ (A.η k)).toLinearMap _) = 0
  rw [← hmap.tsum_eq]
  simp only [Function.comp_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
  rw [tsum_congr hzero, tsum_zero, mul_zero]

theorem linAlgo_eval_nonAnovaWitness_eq_zero (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    (hw_pos : ∀ j : ℕ+, 0 < w.γ j) (hsum : Summable w.γ) (hx₀ : Nonempty (DomainX H₁ w))
    (h : H₁) {cost : ℕ → ℝ} (hcost_fn : CostFn cost) {s c_cost : ℝ} (hs : 0 < s)
    (hc_cost : 0 < c_cost) (hc_ge : ∀ k : ℕ+, c_cost * (k : ℝ) ^ s ≤ cost k) {N : ℕ}
    (A : LinAlgo D ρ H₁ w) (hA_cost : nssCost cost A ≤ (N : ℝ)) :
    A.eval (nonAnovaWitness hk hw_pos hsum hx₀ h
      (Nat.floor (((N : ℝ) / c_cost) ^ (1 / s)))) = 0 := by
  rw [LinAlgo.eval_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [inner_linAlgo_nonAnovaWitness_eq_zero hk hw_pos hsum hx₀ h hcost_fn hs hc_cost hc_ge A
      hA_cost k, zero_smul]

private lemma infLift_singleton_ae_eq [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (h : H₁) (i : ℕ+) :
    (infLiftL2 ρ {i} (subspaceSolOp hk {i} (singletonSubspaceEquiv H₁ i h)) :
      (ℕ+ → D) → ℝ) =ᵐ[infMeasure ρ] fun x : ℕ+ → D ↦ h (x i) := by
  filter_upwards [infLiftL2_ae_eq ρ {i} (subspaceSolOp hk {i} (singletonSubspaceEquiv H₁ i h)),
    (measurePreserving_finsetRestrict ρ {i}).quasiMeasurePreserving.ae
      (subspaceSolOp_ae_eq hk {i} (singletonSubspaceEquiv H₁ i h))] with x hx1 hx2
  rw [hx1, hx2, singletonSubspaceEquiv_apply]; rfl

private lemma inner_infLift_singleton [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (h : H₁) (i j : ℕ+) :
    ⟪infLiftL2 ρ {i} (subspaceSolOp hk {i} (singletonSubspaceEquiv H₁ i h)),
      infLiftL2 ρ {j} (subspaceSolOp hk {j} (singletonSubspaceEquiv H₁ j h))⟫ =
      if i = j then ‖univKerSolOp hk h‖ ^ 2 else (∫ y : D, h y ∂ρ) ^ 2 := by
  classical
  rcases eq_or_ne i j with rfl | hij
  · rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, real_inner_self_eq_norm_sq,
      (infLiftL2 ρ {i}).norm_map, norm_subspaceSolOp_sq_eq_integral,
      norm_univKerSolOp_sq_eq_integral]
    have heq : (fun z : ({i} : Finset ℕ+) → D ↦ (singletonSubspaceEquiv H₁ i h z) ^ 2) =
        fun z ↦ ∏ k : ({i} : Finset ℕ+), h (z k) ^ 2 := by
      ext z; rw [singletonSubspaceEquiv_apply, Fintype.prod_unique,
        Subsingleton.elim (default : ({i} : Finset ℕ+)) ⟨i, Finset.mem_singleton_self i⟩]
    rw [heq, prodMeasure_def,
      integral_fintype_prod_eq_prod (fun (_ : ({i} : Finset ℕ+)) y ↦ h y ^ 2),
      Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_singleton, pow_one]
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hij, L2.inner_def]
    have hint_ae : ∫ x : ℕ+ → D,
        ⟪(infLiftL2 ρ {i} (subspaceSolOp hk {i} (singletonSubspaceEquiv H₁ i h))) x,
          (infLiftL2 ρ {j} (subspaceSolOp hk {j} (singletonSubspaceEquiv H₁ j h))) x⟫
          ∂(infMeasure ρ) = ∫ x : ℕ+ → D, h (x i) * h (x j) ∂(infMeasure ρ) := by
      refine integral_congr_ae ?_
      filter_upwards [infLift_singleton_ae_eq hk h i, infLift_singleton_ae_eq hk h j] with x hi hj
      rw [hi, hj, RCLike.inner_apply, conj_trivial, mul_comm]
    let u : Finset ℕ+ := {i, j}
    let iu : u := ⟨i, Finset.mem_insert_self i {j}⟩
    let ju : u := ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
    have hprod_fun (x : ℕ+ → D) : h (x i) * h (x j) = ∏ k : u, h (u.restrict x k) := by
      have huniv : (Finset.univ : Finset u) = {iu, ju} := by
        ext k; rcases Finset.mem_insert.mp k.2 with hki | hkj
        · simp [iu, hki, Subtype.ext_iff]
        · simp [ju, Finset.mem_singleton.mp hkj, Subtype.ext_iff]
      rw [huniv, Finset.prod_pair (fun heq ↦ hij (congrArg Subtype.val heq))]; rfl
    have hmp := measurePreserving_finsetRestrict ρ u
    have hmeas : Measurable fun z : u → D ↦ ∏ k : u, h (z k) :=
      Finset.measurable_prod Finset.univ fun k _ ↦
        (hk.measurable_eval h).comp (measurable_pi_apply k)
    rw [hint_ae]; simp_rw [hprod_fun]
    rw [← integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable, hmp.map_eq,
      prodMeasure_def, integral_fintype_prod_eq_prod (fun (_ : u) y ↦ h y), Finset.prod_const,
      Finset.card_univ, Fintype.card_coe, Finset.card_pair hij]

private lemma integral_infLift_singleton [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (h : H₁) (i : ℕ+) :
    ∫ x : ℕ+ → D,
      (infLiftL2 ρ {i} (subspaceSolOp hk {i} (singletonSubspaceEquiv H₁ i h))) x ∂(infMeasure ρ) =
      ∫ y : D, h y ∂ρ := by
  rw [integral_infLiftL2]
  have hint_ae : ∫ z : ({i} : Finset ℕ+) → D,
      subspaceSolOp hk {i} (singletonSubspaceEquiv H₁ i h) z ∂(prodMeasure ρ {i}) =
      ∫ z : ({i} : Finset ℕ+) → D, ∏ k : ({i} : Finset ℕ+), h (z k) ∂(prodMeasure ρ {i}) := by
    refine integral_congr_ae ?_
    filter_upwards [subspaceSolOp_ae_eq hk {i} (singletonSubspaceEquiv H₁ i h)] with z hz
    rw [hz, singletonSubspaceEquiv_apply, Fintype.prod_unique,
      Subsingleton.elim (default : ({i} : Finset ℕ+)) ⟨i, Finset.mem_singleton_self i⟩]
  rw [hint_ae, prodMeasure_def, integral_fintype_prod_eq_prod (fun (_ : ({i} : Finset ℕ+)) y ↦ h y),
    Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_singleton, pow_one]

private lemma hasSum_infSolOp_nonAnovaWitness_raw [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hw_pos : ∀ j : ℕ+, 0 < w.γ j)
    (hsum : Summable w.γ) (hx₀ : Nonempty (DomainX H₁ w)) (hws : HasWeightedSolOp hk w)
    (h : H₁) (L : ℕ) :
    HasSum (fun j : {j : ℕ+ // L < (j : ℕ)} ↦
        w.γ j.1 • infLiftL2 ρ {j.1} (subspaceSolOp hk {j.1} (singletonSubspaceEquiv H₁ j.1 h)))
      (infSolOp hk hws (∑' j : {j : ℕ+ // L < (j : ℕ)},
        w.γ j.1 • compIncl hk hx₀ (singletonActive hw_pos j.1)
          (singletonSubspaceEquiv H₁ j.1 h))) := by
  refine ((summable_nonAnova_terms hk hw_pos hsum hx₀ h L).1.hasSum.map
    (infSolOp hk hws).toLinearMap (infSolOp hk hws).continuous).congr_fun fun j ↦ ?_
  dsimp only [Function.comp_apply, ContinuousLinearMap.coe_coe]; rw [map_smul, infSolOp_compIncl]

theorem c_sq_le_norm_univKerSolOp_sq [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (h : H₁) : (∫ y : D, h y ∂ρ) ^ 2 ≤ ‖univKerSolOp hk h‖ ^ 2 := by
  let oneL2 : Lp ℝ 2 ρ := (memLp_const (p := 2) (μ := ρ) (1 : ℝ)).toLp (fun _ : D ↦ (1 : ℝ))
  have hnorm1 : ‖oneL2‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hint : ∫ y : D, ⟪oneL2 y, oneL2 y⟫ ∂ρ = ∫ _y : D, (1 : ℝ) ∂ρ := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_const (p := 2) (μ := ρ) (1 : ℝ)).coeFn_toLp] with y hy
      simp only [oneL2, hy, RCLike.inner_apply, conj_trivial, mul_one]
    rw [hint, integral_const, smul_eq_mul, mul_one, measureReal_def, measure_univ,
      ENNReal.toReal_one]
  have hinner : ⟪univKerSolOp hk h, oneL2⟫ = ∫ y : D, h y ∂ρ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [univKerSolOp_ae_eq hk h,
      (memLp_const (p := 2) (μ := ρ) (1 : ℝ)).coeFn_toLp] with y hy1 hy2
    simp only [oneL2, hy1, hy2, RCLike.inner_apply, conj_trivial, one_mul]
  have hcs := abs_real_inner_le_norm (univKerSolOp hk h) oneL2
  rw [hinner, hnorm1, mul_one] at hcs
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2

theorem norm_infSolOp_nonAnovaWitness_sq [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw_pos : ∀ j : ℕ+, 0 < w.γ j) (hsum : Summable w.γ)
    (hx₀ : Nonempty (DomainX H₁ w)) (hws : HasWeightedSolOp hk w) (h : H₁) (L : ℕ) :
    ‖infSolOp hk hws (nonAnovaWitness hk hw_pos hsum hx₀ h L)‖ ^ 2 =
      (‖univKerSolOp hk h‖ ^ 2 - (∫ y : D, h y ∂ρ) ^ 2) *
        ((∑' j : {j : ℕ+ // L < (j : ℕ)}, w.γ j.1 ^ 2) /
          ∑' j : {j : ℕ+ // L < (j : ℕ)}, w.γ j.1) +
        (∫ y : D, h y ∂ρ) ^ 2 * ∑' j : {j : ℕ+ // L < (j : ℕ)}, w.γ j.1 := by
  classical
  let T : ℕ+ → Lp ℝ 2 (infMeasure ρ) := fun j ↦
    infLiftL2 ρ {j} (subspaceSolOp hk {j} (singletonSubspaceEquiv H₁ j h))
  let S_g := infSolOp hk hws (∑' j : {j : ℕ+ // L < (j : ℕ)},
    w.γ j.1 • compIncl hk hx₀ (singletonActive hw_pos j.1) (singletonSubspaceEquiv H₁ j.1 h))
  let S_L : ℝ := ∑' j : {j : ℕ+ // L < (j : ℕ)}, w.γ j.1; let c₁ : ℝ := ∫ y : D, h y ∂ρ
  have hS_pos : 0 < S_L := tsum_gamma_tail_pos hw_pos hsum L
  have hhas := hasSum_infSolOp_nonAnovaWitness_raw hk hw_pos hsum hx₀ hws h L
  have hsum_w := summable_gamma_tail hsum L
  have hsum_w2 : Summable fun j : {j : ℕ+ // L < (j : ℕ)} ↦ w.γ j.1 ^ 2 :=
    hsum_w.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun j ↦ by
      nlinarith [(hw_pos j.1).le, (w.γ_antitone (one_le : (1 : ℕ+) ≤ j.1)).trans w.γ_one_le]
  have hinner_i (i : {j : ℕ+ // L < (j : ℕ)}) :
      ⟪T i.1, S_g⟫ = c₁ ^ 2 * S_L + w.γ i.1 * (‖univKerSolOp hk h‖ ^ 2 - c₁ ^ 2) := by
    have hts : ⟪T i.1, S_g⟫ = ∑' j : {j : ℕ+ // L < (j : ℕ)}, ⟪T i.1, w.γ j.1 • T j.1⟫ :=
      (hhas.map (innerSL ℝ (T i.1)).toLinearMap (innerSL ℝ (T i.1)).continuous).tsum_eq.symm
    have hterm (j : {j : ℕ+ // L < (j : ℕ)}) : ⟪T i.1, w.γ j.1 • T j.1⟫ = w.γ j.1 * c₁ ^ 2 +
        if j = i then w.γ i.1 * (‖univKerSolOp hk h‖ ^ 2 - c₁ ^ 2) else 0 := by
      rw [inner_smul_right, inner_infLift_singleton]
      rcases eq_or_ne j i with rfl | hji
      · simp only [ite_true]; ring
      · have hij : i.1 ≠ j.1 := fun heq ↦ hji (Subtype.ext heq.symm)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
          ite_eq_right_iff.mpr fun h ↦ absurd h hji]; ring
    have hsum2 : Summable fun j : {j : ℕ+ // L < (j : ℕ)} ↦
        if j = i then w.γ i.1 * (‖univKerSolOp hk h‖ ^ 2 - c₁ ^ 2) else 0 :=
      summable_of_ne_finset_zero (s := {i}) fun j hj ↦ by simp [Finset.mem_singleton.not.mp hj]
    rw [hts, tsum_congr hterm, (hsum_w.mul_right (c₁ ^ 2)).tsum_add hsum2, tsum_ite_eq,
      tsum_mul_right]; change S_L * c₁ ^ 2 + _ = _; ring
  have hS_sq : ‖S_g‖ ^ 2 =
      (‖univKerSolOp hk h‖ ^ 2 - c₁ ^ 2) * (∑' i : {j : ℕ+ // L < (j : ℕ)}, w.γ i.1 ^ 2) +
        c₁ ^ 2 * S_L ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have hhts : ⟪S_g, S_g⟫ = ∑' i : {j : ℕ+ // L < (j : ℕ)}, ⟪S_g, w.γ i.1 • T i.1⟫ :=
      (hhas.map (innerSL ℝ S_g).toLinearMap (innerSL ℝ S_g).continuous).tsum_eq.symm
    have hterm (i : {j : ℕ+ // L < (j : ℕ)}) : ⟪S_g, w.γ i.1 • T i.1⟫ =
        w.γ i.1 * (c₁ ^ 2 * S_L) + w.γ i.1 ^ 2 * (‖univKerSolOp hk h‖ ^ 2 - c₁ ^ 2) := by
      rw [inner_smul_right, real_inner_comm, hinner_i i]; ring
    rw [hhts, tsum_congr hterm, (hsum_w.mul_right (c₁ ^ 2 * S_L)).tsum_add
      (hsum_w2.mul_right (‖univKerSolOp hk h‖ ^ 2 - c₁ ^ 2)), tsum_mul_right, tsum_mul_right]
    change S_L * (c₁ ^ 2 * S_L) + _ = _; ring
  rw [show infSolOp hk hws (nonAnovaWitness hk hw_pos hsum hx₀ h L) = (Real.sqrt S_L)⁻¹ • S_g
    from map_smul _ _ _, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
    Real.sq_sqrt hS_pos.le, hS_sq]
  have hSne : S_L ≠ 0 := hS_pos.ne'
  dsimp only [S_L, c₁] at hSne ⊢; field_simp

theorem c_sq_mul_tail_le_norm_infSolOp_nonAnovaWitness_sq [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hw_pos : ∀ j : ℕ+, 0 < w.γ j)
    (hsum : Summable w.γ) (hx₀ : Nonempty (DomainX H₁ w)) (hws : HasWeightedSolOp hk w)
    (h : H₁) (L : ℕ) :
    (∫ y : D, h y ∂ρ) ^ 2 * (∑' j : {j : ℕ+ // L < (j : ℕ)}, w.γ j.1) ≤
      ‖infSolOp hk hws (nonAnovaWitness hk hw_pos hsum hx₀ h L)‖ ^ 2 := by
  rw [norm_infSolOp_nonAnovaWitness_sq]
  have h1 := sub_nonneg.mpr (c_sq_le_norm_univKerSolOp_sq hk h)
  have h2 : 0 ≤ (∑' j : {j : ℕ+ // L < (j : ℕ)}, w.γ j.1 ^ 2) /
      (∑' j : {j : ℕ+ // L < (j : ℕ)}, w.γ j.1) :=
    div_nonneg (tsum_nonneg fun j ↦ sq_nonneg (w.γ j.1))
      (tsum_gamma_tail_pos hw_pos hsum L).le
  linarith [mul_nonneg h1 h2]

theorem integral_infSolOp_nonAnovaWitness [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hw_pos : ∀ j : ℕ+, 0 < w.γ j)
    (hsum : Summable w.γ) (hx₀ : Nonempty (DomainX H₁ w)) (hws : HasWeightedSolOp hk w)
    (h : H₁) (L : ℕ) :
    ∫ x : ℕ+ → D, infSolOp hk hws (nonAnovaWitness hk hw_pos hsum hx₀ h L) x ∂(infMeasure ρ) =
      (∫ y : D, h y ∂ρ) * Real.sqrt (∑' j : {j : ℕ+ // L < (j : ℕ)}, w.γ j.1) := by
  let oneInf : Lp ℝ 2 (infMeasure ρ) :=
    (memLp_const (p := 2) (μ := infMeasure ρ) (1 : ℝ)).toLp (fun _ : ℕ+ → D ↦ (1 : ℝ))
  have hint_lp (g : Lp ℝ 2 (infMeasure ρ)) : ⟪oneInf, g⟫ = ∫ x : ℕ+ → D, g x ∂(infMeasure ρ) := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(memLp_const (p := 2) (μ := infMeasure ρ) (1 : ℝ)).coeFn_toLp] with x hx
    simp only [oneInf, hx, RCLike.inner_apply, conj_trivial, mul_one]
  let S_g := infSolOp hk hws (∑' j : {j : ℕ+ // L < (j : ℕ)},
    w.γ j.1 • compIncl hk hx₀ (singletonActive hw_pos j.1) (singletonSubspaceEquiv H₁ j.1 h))
  let S_L : ℝ := ∑' j : {j : ℕ+ // L < (j : ℕ)}, w.γ j.1
  have hts : ⟪oneInf, S_g⟫ = ∑' j : {j : ℕ+ // L < (j : ℕ)}, ⟪oneInf, w.γ j.1 •
      infLiftL2 ρ {j.1} (subspaceSolOp hk {j.1} (singletonSubspaceEquiv H₁ j.1 h))⟫ :=
    ((hasSum_infSolOp_nonAnovaWitness_raw hk hw_pos hsum hx₀ hws h L).map
      (innerSL ℝ oneInf).toLinearMap (innerSL ℝ oneInf).continuous).tsum_eq.symm
  have hint_raw : ∫ x : ℕ+ → D, S_g x ∂(infMeasure ρ) = (∫ y : D, h y ∂ρ) * S_L := by
    rw [← hint_lp S_g, hts, tsum_congr fun j ↦ by
      rw [inner_smul_right, hint_lp, integral_infLift_singleton], tsum_mul_right]
    change S_L * (∫ y : D, h y ∂ρ) = _; ring
  rw [← hint_lp _, show infSolOp hk hws (nonAnovaWitness hk hw_pos hsum hx₀ h L) =
    (Real.sqrt S_L)⁻¹ • S_g from map_smul _ _ _, inner_smul_right, hint_lp S_g, hint_raw,
    mul_left_comm, mul_comm (Real.sqrt S_L)⁻¹ S_L, ← div_eq_mul_inv, Real.div_sqrt]

theorem abs_integral_infSolOp_nonAnovaWitness [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hw_pos : ∀ j : ℕ+, 0 < w.γ j)
    (hsum : Summable w.γ) (hx₀ : Nonempty (DomainX H₁ w)) (hws : HasWeightedSolOp hk w)
    (h : H₁) (L : ℕ) :
    |∫ x : ℕ+ → D, infSolOp hk hws (nonAnovaWitness hk hw_pos hsum hx₀ h L) x ∂(infMeasure ρ)| =
      |∫ y : D, h y ∂ρ| * Real.sqrt (∑' j : {j : ℕ+ // L < (j : ℕ)}, w.γ j.1) := by
  rw [integral_infSolOp_nonAnovaWitness, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

private lemma summable_pnat_rpow_neg' {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ+ ↦ (n : ℝ) ^ (-p)) := by
  have h2 : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ p)⁻¹) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp)
  exact (Equiv.pnatEquivNat.symm.summable_iff).mp
    (by convert h2 using 1; ext k; simp [Real.rpow_neg (Nat.cast_nonneg _)])

private lemma tsum_pnat_tail_rpow_ge {p : ℝ} (hp : 1 < p) (L : ℕ) :
    (L + 1 : ℝ) ^ (1 - p) / (p - 1) ≤ ∑' j : {j : ℕ+ // L < (j : ℕ)}, (j.1 : ℝ) ^ (-p) := by
  have hsum_tail : Summable fun j : {j : ℕ+ // L < (j : ℕ)} ↦ (j.1 : ℝ) ^ (-p) :=
    (summable_pnat_rpow_neg' hp).comp_injective Subtype.val_injective
  have hpart (M : ℕ) : ((L + 1 : ℝ) ^ (1 - p) - (L + M + 1 : ℝ) ^ (1 - p)) / (p - 1) ≤
      ∑' j : {j : ℕ+ // L < (j : ℕ)}, (j.1 : ℝ) ^ (-p) := by
    have hk_pos (k : ℕ) (hk : k ∈ Finset.Ico (L + 1) (L + M + 1)) : (0 : ℝ) < (k : ℝ) := by
      have := (Finset.mem_Ico.mp hk).1; exact_mod_cast (by omega : 0 < k)
    have hint_step (k : ℕ) (hk : k ∈ Finset.Ico (L + 1) (L + M + 1)) :
        IntervalIntegrable (fun x : ℝ ↦ x ^ (-p)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
      refine ContinuousOn.intervalIntegrable (continuousOn_id.rpow_const fun x hx ↦ Or.inl ?_)
      rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
      exact (lt_of_lt_of_le (hk_pos k hk) hx.1).ne'
    have hstep_le (k : ℕ) (hk : k ∈ Finset.Ico (L + 1) (L + M + 1)) :
        ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (-p) ≤ (k : ℝ) ^ (-p) := by
      simpa [intervalIntegral.integral_const] using intervalIntegral.integral_mono_on
        (by push_cast; linarith) (hint_step k hk) intervalIntegrable_const
        fun x hx ↦ Real.rpow_le_rpow_of_nonpos (hk_pos k hk) hx.1 (by linarith)
    have hadj := intervalIntegral.sum_integral_adjacent_intervals_Ico
      (by omega : L + 1 ≤ L + M + 1) fun k hk ↦ hint_step k (Finset.mem_Ico.mpr hk)
    have h0_notin : (0 : ℝ) ∉ Set.uIcc ((L + 1 : ℕ) : ℝ) ((L + M + 1 : ℕ) : ℝ) := by
      rw [Set.uIcc_of_le (by norm_cast; omega)]
      intro h0
      have hpos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
      linarith [h0.1]
    rw [integral_rpow (Or.inr ⟨by linarith, h0_notin⟩)] at hadj
    have hsum_int : ((L + 1 : ℝ) ^ (1 - p) - (L + M + 1 : ℝ) ^ (1 - p)) / (p - 1) =
        ∑ k ∈ Finset.Ico (L + 1) (L + M + 1), ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (-p) := by
      rw [hadj]
      have h1 : ((L + 1 : ℕ) : ℝ) = L + 1 := by push_cast; ring
      have h2 : ((L + M + 1 : ℕ) : ℝ) = L + M + 1 := by push_cast; ring
      rw [show -p + 1 = 1 - p by ring, h1, h2, ← neg_div_neg_eq]; congr 1 <;> ring
    let emb : {k // k ∈ Finset.Ico (L + 1) (L + M + 1)} ↪ {j : ℕ+ // L < (j : ℕ)} :=
      ⟨fun k ↦ ⟨⟨k.1, Nat.zero_lt_of_lt (Nat.lt_of_succ_le (Finset.mem_Ico.mp k.2).1)⟩,
        Nat.lt_of_succ_le (Finset.mem_Ico.mp k.2).1⟩, fun _ _ h ↦ Subtype.ext (by
          simpa using congrArg (fun z : {j : ℕ+ // L < (j : ℕ)} ↦ (z.1 : ℕ)) h)⟩
    have him_eq : ∑ k ∈ Finset.Ico (L + 1) (L + M + 1), (k : ℝ) ^ (-p) =
        ∑ j ∈ (Finset.Ico (L + 1) (L + M + 1)).attach.map emb, (j.1 : ℝ) ^ (-p) := by
      rw [Finset.sum_map, ← Finset.sum_attach]; rfl
    exact hsum_int.symm ▸ (Finset.sum_le_sum hstep_le).trans (him_eq ▸
      hsum_tail.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have htend_zero : Tendsto (fun M : ℕ ↦ (L + M + 1 : ℝ) ^ (1 - p)) atTop (nhds 0) :=
    ((tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp
      (tendsto_atTop_add_const_right atTop (L + 1 : ℝ) tendsto_natCast_atTop_atTop)).congr
      fun M ↦ by simp only [Function.comp_apply, neg_sub]; congr 1; ring
  have htend : Tendsto (fun M : ℕ ↦ ((L + 1 : ℝ) ^ (1 - p) - (L + M + 1 : ℝ) ^ (1 - p)) / (p - 1))
      atTop (nhds ((L + 1 : ℝ) ^ (1 - p) / (p - 1))) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub htend_zero).div_const (p - 1)
  exact le_of_tendsto htend (Filter.Eventually.of_forall hpart)

private lemma exists_nonzero_integral_unit [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (hna : ¬ IsAnovaKernel ρ H₁) :
    ∃ h : H₁, ‖h‖ = 1 ∧ ∫ y : D, h y ∂ρ ≠ 0 := by
  have hnot : ¬ ∀ f : H₁, ∫ y : D, f y ∂ρ = 0 := by
    rwa [← anovaKernel_iff_forall_integral_zero hk]
  push Not at hnot; obtain ⟨h₀, hh₀⟩ := hnot
  have hnorm_ne : ‖h₀‖ ≠ 0 := fun h0 ↦ by rw [norm_eq_zero.mp h0] at hh₀; simp at hh₀
  refine ⟨‖h₀‖⁻¹ • h₀, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_ne], ?_⟩
  have heq : (fun y : D ↦ (‖h₀‖⁻¹ • h₀) y) = fun y ↦ ‖h₀‖⁻¹ * h₀ y := by
    ext y; rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [heq, integral_const_mul]; exact mul_ne_zero (inv_ne_zero hnorm_ne) hh₀

private lemma summable_gamma_of_one_lt_lowerDecayRate {w : ProductWeights}
    (hw_low : 1 < lowerDecayRate w.γ) : Summable w.γ :=
  (summable_rpow_inv_of_lt_lowerDecayRate w.γ_nonneg zero_lt_one (by simpa using hw_low)).congr
    fun _ ↦ by simp

private lemma isMonotonePosNullSeq_weights {w : ProductWeights} (hw_pos : ∀ j : ℕ+, 0 < w.γ j)
    (hw_low : 1 < lowerDecayRate w.γ) : IsMonotonePosNullSeq w.γ :=
  (isMonotonePosNullSeq_def _).mpr ⟨(isPosNullSeq_def _).mpr
    ⟨hw_pos, tendsto_zero_of_pos_lowerDecayRate w (zero_lt_one.trans hw_low)⟩, w.γ_antitone⟩

private lemma tail_gamma_lower_bound {w : ProductWeights}
    (hsum : Summable w.γ) {p₁ : ℝ} (hp₁_gt1 : 1 < p₁)
    (hp₁ : upperDecayRate w.γ < ENNReal.ofReal p₁) {s c_cost : ℝ} (hs : 0 < s)
    (hc_cost : 0 < c_cost) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ+, C * (N : ℝ) ^ ((1 - p₁) / s) ≤
      ∑' j : {j : ℕ+ // Nat.floor (((N : ℝ) / c_cost) ^ (1 / s)) < (j : ℕ)}, w.γ j.1 := by
  obtain ⟨c_γ, hc_γ, hge_γ⟩ := (asympGe_def _ _).mp (asympGe_of_upperDecayRate_lt w.γ_nonneg hp₁)
  let B : ℝ := c_cost ^ (-(1 / s)) + 1; have hB_pos : 0 < B := by positivity
  refine ⟨c_γ / (p₁ - 1) * B ^ (1 - p₁), by positivity, fun N ↦ ?_⟩
  let L : ℕ := Nat.floor (((N : ℝ) / c_cost) ^ (1 / s))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast N.pos
  have hL_le : (L : ℝ) + 1 ≤ B * (N : ℝ) ^ (1 / s) := by
    have hfl : (L : ℝ) ≤ ((N : ℝ) / c_cost) ^ (1 / s) :=
      Nat.floor_le (Real.rpow_nonneg (div_nonneg hN_pos.le hc_cost.le) (1 / s))
    rw [div_eq_mul_inv, Real.mul_rpow hN_pos.le (inv_nonneg.mpr hc_cost.le),
      Real.inv_rpow hc_cost.le, ← Real.rpow_neg hc_cost.le, mul_comm ((N : ℝ) ^ (1 / s)) _] at hfl
    have h1 : 1 ≤ (N : ℝ) ^ (1 / s) := Real.one_le_rpow (by exact_mod_cast N.pos) (by positivity)
    dsimp only [B]; nlinarith
  have hL_rpow : B ^ (1 - p₁) * (N : ℝ) ^ ((1 - p₁) / s) ≤ ((L : ℝ) + 1) ^ (1 - p₁) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (L : ℝ) + 1) hL_le
      (by linarith : 1 - p₁ ≤ 0)
    rwa [Real.mul_rpow hB_pos.le (Real.rpow_nonneg hN_pos.le _), ← Real.rpow_mul hN_pos.le,
      one_div_mul_eq_div] at h1
  have hsum_rpow : Summable fun j : {j : ℕ+ // L < (j : ℕ)} ↦ c_γ * (j.1 : ℝ) ^ (-p₁) :=
    ((summable_pnat_rpow_neg' hp₁_gt1).comp_injective Subtype.val_injective).mul_left c_γ
  have h3 : c_γ * ∑' j : {j : ℕ+ // L < (j : ℕ)}, (j.1 : ℝ) ^ (-p₁) ≤
      ∑' j : {j : ℕ+ // L < (j : ℕ)}, w.γ j.1 := by
    rw [← tsum_mul_left]
    exact hsum_rpow.tsum_le_tsum (fun j ↦ hge_γ j.1) (summable_gamma_tail hsum L)
  have htail_ge : c_γ / (p₁ - 1) * ((L : ℝ) + 1) ^ (1 - p₁) ≤
      ∑' j : {j : ℕ+ // L < (j : ℕ)}, w.γ j.1 := by
    calc c_γ / (p₁ - 1) * ((L : ℝ) + 1) ^ (1 - p₁)
        = c_γ * (((L : ℝ) + 1) ^ (1 - p₁) / (p₁ - 1)) := by ring
      _ ≤ c_γ * ∑' j : {j : ℕ+ // L < (j : ℕ)}, (j.1 : ℝ) ^ (-p₁) :=
          mul_le_mul_of_nonneg_left (tsum_pnat_tail_rpow_ge hp₁_gt1 L) hc_γ.le
      _ ≤ ∑' j : {j : ℕ+ // L < (j : ℕ)}, w.γ j.1 := h3
  calc c_γ / (p₁ - 1) * B ^ (1 - p₁) * (N : ℝ) ^ ((1 - p₁) / s)
      = c_γ / (p₁ - 1) * (B ^ (1 - p₁) * (N : ℝ) ^ ((1 - p₁) / s)) := by ring
    _ ≤ c_γ / (p₁ - 1) * ((L : ℝ) + 1) ^ (1 - p₁) :=
        mul_le_mul_of_nonneg_left hL_rpow (by positivity)
    _ ≤ ∑' j : {j : ℕ+ // L < (j : ℕ)}, w.γ j.1 := htail_ge

/-- Integration lower bound remark (`L829`): for any $p_1 > d_{\boldsymbol{\gamma}}^{\mathrm{up}}$
and any admissible algorithm $\mathcal{A}$ of cost $\le N$, the witness $f^\ast$ annihilates
$\mathcal{A}$ while $|\int f^\ast \, d\rho^{\mathbb{N}}| \gtrsim N^{(1 - p_1)/(2s)}$. -/
theorem nonAnova_integration_lower_bound [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (hna : ¬ IsAnovaKernel ρ H₁) {w : ProductWeights}
    (hw_pos : ∀ j : ℕ+, 0 < w.γ j) (hw_low : 1 < lowerDecayRate w.γ)
    (hws : HasWeightedSolOp hk w) {cost : ℕ → ℝ} (hcost_fn : CostFn cost)
    {s : ℝ} (hs : 0 < s) (hcost_ge : CostGePow cost s) {p₁ : ℝ}
    (hp₁ : upperDecayRate w.γ < ENNReal.ofReal p₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ+, ∀ A : LinAlgo D ρ H₁ w, nssCost cost A ≤ (N : ℝ) →
      ∃ f : WeightedRKHS H₁ w, ‖f‖ = 1 ∧ (∀ j : Fin A.n, ⟪A.η j, f⟫ = 0) ∧
        C * (N : ℝ) ^ ((1 - p₁) / (2 * s)) ≤
          |∫ x : ℕ+ → D, infSolOp hk hws f x ∂(infMeasure ρ)| := by
  have hsum := summable_gamma_of_one_lt_lowerDecayRate hw_low
  have hx₀ : Nonempty (DomainX H₁ w) := nonempty_domainX hk hsum
  have hup_gt1 : (1 : ℝ≥0∞) < upperDecayRate w.γ := lt_of_lt_of_le hw_low
    (lowerDecayRate_le_upperDecayRate (isMonotonePosNullSeq_weights hw_pos hw_low))
  have hp₁_gt1 : 1 < p₁ := by
    have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal p₁ := lt_trans hup_gt1 hp₁
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one] at h1
  obtain ⟨h, hh_norm, hc₁⟩ := exists_nonzero_integral_unit hk hna
  obtain ⟨c_cost, hc_cost, hc_ge⟩ := (asympGe_def _ _).mp hcost_ge
  obtain ⟨C_tail, hC_tail, htail⟩ := tail_gamma_lower_bound hsum hp₁_gt1 hp₁ hs hc_cost
  refine ⟨|∫ y : D, h y ∂ρ| * Real.sqrt C_tail,
    mul_pos (abs_pos.mpr hc₁) (Real.sqrt_pos.mpr hC_tail), fun N A hA_cost ↦ ?_⟩
  refine ⟨nonAnovaWitness hk hw_pos hsum hx₀ h _, norm_nonAnovaWitness hk hw_pos hsum hx₀ hh_norm _,
    fun j ↦ inner_linAlgo_nonAnovaWitness_eq_zero hk hw_pos hsum hx₀ h hcost_fn hs hc_cost hc_ge A
      hA_cost j, ?_⟩
  rw [abs_integral_infSolOp_nonAnovaWitness]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast N.pos
  have hsqrt_eq : Real.sqrt (C_tail * (N : ℝ) ^ ((1 - p₁) / s)) =
      Real.sqrt C_tail * (N : ℝ) ^ ((1 - p₁) / (2 * s)) := by
    rw [Real.sqrt_mul hC_tail.le, Real.sqrt_eq_rpow ((N : ℝ) ^ ((1 - p₁) / s)),
      ← Real.rpow_mul hN_pos.le, show (1 - p₁) / s * (1 / 2) = (1 - p₁) / (2 * s) by ring]
  rw [mul_assoc, ← hsqrt_eq]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (htail N)) (abs_nonneg _)

/-- Proposition `pr:nA_low_err`: upper bound on the convergence rate of $n$-th minimal errors
in non-ANOVA spaces under polynomial cost lower bound $\$(k) \gtrsim k^s$. -/
theorem nonAnova_convRate_le [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (hna : ¬ IsAnovaKernel ρ H₁) {w : ProductWeights} (hw_pos : ∀ j : ℕ+, 0 < w.γ j)
    (hw_low : 1 < lowerDecayRate w.γ) (hw_up : upperDecayRate w.γ < ⊤)
    (hws : HasWeightedSolOp hk w) {cost : ℕ → ℝ} (hcost_fn : CostFn cost)
    {s : ℝ} (hs : 0 < s) (hcost_ge : CostGePow cost s) :
    convRateInf (infSolOp hk hws) cost ≤
      min (lowerDecayRate (univEigval hk) / 2)
        ((upperDecayRate w.γ - 1) / ENNReal.ofReal (2 * s)) := by
  have hsum := summable_gamma_of_one_lt_lowerDecayRate hw_low
  have hx₀ : Nonempty (DomainX H₁ w) := nonempty_domainX hk hsum
  refine le_min (convRateInf_le_univ hk (hw_pos 1) (fun hx₀' g ↦ by
    simpa using infSolOp_compIncl hk hws hx₀' ⟨{1}, by simp [hw_pos 1]⟩ g) hx₀ hcost_fn) ?_
  have hup_gt1 : (1 : ℝ≥0∞) < upperDecayRate w.γ := lt_of_lt_of_le hw_low
    (lowerDecayRate_le_upperDecayRate (isMonotonePosNullSeq_weights hw_pos hw_low))
  let up : ℝ := (upperDecayRate w.γ).toReal
  have hup_eq : ENNReal.ofReal up = upperDecayRate w.γ := ENNReal.ofReal_toReal hw_up.ne
  have hup_real_gt1 : 1 < up := by
    have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal up := hup_eq.symm ▸ hup_gt1
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one] at h1
  rw [show (upperDecayRate w.γ - 1) / ENNReal.ofReal (2 * s) = ENNReal.ofReal ((up - 1) / (2 * s))
    by rw [← hup_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one,
      ← ENNReal.ofReal_div_of_pos (by positivity)]]
  have hle_of_gt (p₁ : ℝ) (hp₁_gt : up < p₁) :
      convRateInf (infSolOp hk hws) cost ≤ ENNReal.ofReal ((p₁ - 1) / (2 * s)) := by
    have hp₁_gt1 : 1 < p₁ := hup_real_gt1.trans hp₁_gt
    have hp₁ : upperDecayRate w.γ < ENNReal.ofReal p₁ :=
      hup_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp₁_gt1)).mpr hp₁_gt
    obtain ⟨h, hh_norm, hc₁⟩ := exists_nonzero_integral_unit hk hna
    obtain ⟨c_cost, hc_cost, hc_ge⟩ := (asympGe_def _ _).mp hcost_ge
    obtain ⟨C_tail, hC_tail, htail⟩ := tail_gamma_lower_bound hsum hp₁_gt1 hp₁ hs hc_cost
    let C_err : ℝ := |∫ y : D, h y ∂ρ| * Real.sqrt C_tail
    have hC_err_pos : 0 < C_err := mul_pos (abs_pos.mpr hc₁) (Real.sqrt_pos.mpr hC_tail)
    have hnth_ge (N : ℕ+) :
        C_err * (N : ℝ) ^ ((1 - p₁) / (2 * s)) ≤ nthMinError (infSolOp hk hws) cost N := by
      refine le_csInf ⟨‖infSolOp hk hws‖, zeroLinAlgo D ρ H₁ w, by simp,
        by rw [worstCaseError_def, zeroLinAlgo_eval, sub_zero]⟩ ?_
      rintro _ ⟨A, hA_cost, rfl⟩
      let f := nonAnovaWitness hk hw_pos hsum hx₀ h (Nat.floor (((N : ℝ) / c_cost) ^ (1 / s)))
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast N.pos
      have hsq_ge : (C_err * (N : ℝ) ^ ((1 - p₁) / (2 * s))) ^ 2 ≤
          ‖infSolOp hk hws f - A.eval f‖ ^ 2 := by
        rw [linAlgo_eval_nonAnovaWitness_eq_zero hk hw_pos hsum hx₀ h hcost_fn hs hc_cost hc_ge A
          hA_cost, sub_zero]
        have h1 : (C_err * (N : ℝ) ^ ((1 - p₁) / (2 * s))) ^ 2 =
            (∫ y : D, h y ∂ρ) ^ 2 * (C_tail * (N : ℝ) ^ ((1 - p₁) / s)) := by
          dsimp only [C_err]
          rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hC_tail.le,
            ← Real.rpow_natCast ((N : ℝ) ^ ((1 - p₁) / (2 * s))), ← Real.rpow_mul hN_pos.le,
            show (1 - p₁) / (2 * s) * (2 : ℕ) = (1 - p₁) / s by push_cast; field_simp]; ring
        exact h1.symm ▸ (mul_le_mul_of_nonneg_left (htail N) (sq_nonneg _)).trans
          (c_sq_mul_tail_le_norm_infSolOp_nonAnovaWitness_sq hk hw_pos hsum hx₀ hws h _)
      exact ((sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq_ge).trans
        ((norm_sub_le_worstCaseError _ _ f).trans_eq (by
          rw [norm_nonAnovaWitness hk hw_pos hsum hx₀ hh_norm _, mul_one]))
    change lowerDecayRate (fun n : ℕ+ ↦ nthMinError (infSolOp hk hws) cost n) ≤ _
    rw [lowerDecayRate_def]; refine sSup_le ?_
    rintro _ ⟨r, hr, rfl, hsum_err⟩
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)]
    have hsum_p : Summable fun N : ℕ+ ↦ (N : ℝ) ^ (-((p₁ - 1) / (2 * s * r))) := by
      refine (hsum_err.mul_left (C_err ^ (1 / r))⁻¹).of_nonneg_of_le
        (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) fun N ↦ ?_
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast N.pos
      have hr_pow := Real.rpow_le_rpow (by positivity) (hnth_ge N) (one_div_pos.mpr hr).le
      rw [Real.mul_rpow hC_err_pos.le (Real.rpow_nonneg hN_pos.le _),
        ← Real.rpow_mul hN_pos.le] at hr_pow
      have hmul := mul_le_mul_of_nonneg_left hr_pow
        (inv_nonneg.mpr (Real.rpow_nonneg hC_err_pos.le (1 / r)))
      rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hC_err_pos _).ne', one_mul] at hmul
      convert hmul using 2; ring
    have hp_gt_one : 1 < (p₁ - 1) / (2 * s * r) := by
      have hshift : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ ((p₁ - 1) / (2 * s * r)))⁻¹ := by
        convert (Equiv.pnatEquivNat.symm.summable_iff.mpr hsum_p) using 1
        ext k; simp [Real.rpow_neg (Nat.cast_nonneg _)]
      exact Real.summable_nat_rpow_inv.mp ((summable_nat_add_iff 1).mp hshift)
    exact ((lt_div_iff₀ (by positivity)).mpr
      (by linarith [(one_lt_div (by positivity)).mp hp_gt_one])).le
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  rcases eq_or_ne b ⊤ with rfl | hb_top
  · exact le_top
  · have hb_pos : 0 < b.toReal := by
      have hb' : (0 : ℝ≥0∞) < ENNReal.ofReal b.toReal :=
        lt_of_le_of_lt zero_le (by simpa [ENNReal.ofReal_toReal hb_top] using hb)
      by_contra! hle; rw [ENNReal.ofReal_of_nonpos hle] at hb'; exact lt_irrefl 0 hb'
    have hb_lt : (up - 1) / (2 * s) < b.toReal :=
      (ENNReal.ofReal_lt_ofReal_iff hb_pos).mp (by simpa [ENNReal.ofReal_toReal hb_top] using hb)
    have h2s_pos : 0 < 2 * s := by positivity
    have hmul := (mul_lt_mul_of_pos_right hb_lt h2s_pos)
    rw [div_mul_cancel₀ _ h2s_pos.ne', mul_comm b.toReal (2 * s)] at hmul
    let p₁ : ℝ := (up + (1 + 2 * s * b.toReal)) / 2
    exact (hle_of_gt p₁ (by dsimp only [p₁]; linarith)).trans
      ((ENNReal.ofReal_le_ofReal ((div_le_iff₀ h2s_pos).mpr
        (by dsimp only [p₁]; linarith))).trans_eq (ENNReal.ofReal_toReal hb_top))

end NonAnovaUpperRate

/-! ### Scaled Product Weights and Cauchy–Schwarz Estimate (`le:scaled_Wt_nA`, `eq:nA_err`) -/

section ScaledWeights

/-- Scaled product weights $\widehat{\gamma}_{j, c} = \gamma_j^{1 - c}$ (`le:scaled_Wt_nA`). -/
def scaledWeights (w : ProductWeights) {c : ℝ} (_hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ProductWeights where
  γ j := w.γ j ^ (1 - c)
  γ_antitone _i j hij :=
    Real.rpow_le_rpow (w.γ_nonneg j) (w.γ_antitone hij) (sub_nonneg.mpr hc1)
  γ_one_le := Real.rpow_le_one (w.γ_nonneg 1) w.γ_one_le (sub_nonneg.mpr hc1)
  γ_nonneg j := Real.rpow_nonneg (w.γ_nonneg j) (1 - c)

@[simp]
theorem scaledWeights_apply (w : ProductWeights) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (j : ℕ+) :
    (scaledWeights w hc0 hc1).γ j = w.γ j ^ (1 - c) := by
  dsimp [scaledWeights]

@[simp]
theorem weightSubset_scaledWeights (w : ProductWeights) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (u : Finset ℕ+) :
    weightSubset (scaledWeights w hc0 hc1) u = weightSubset w u ^ (1 - c) := by
  classical
  simp only [weightSubset_def, scaledWeights_apply]
  induction u using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (w.γ_nonneg a) (Finset.prod_nonneg fun j _ ↦ w.γ_nonneg j), ih]

/-- Bijection between active finite subsets for $\boldsymbol{\gamma}$ and
$\widehat{\boldsymbol{\gamma}}_c$ when $0 \le c < 1$. -/
@[expose] def activeSubsetsScaledEquiv (w : ProductWeights) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ActiveSubsets w ≃ ActiveSubsets (scaledWeights w hc0 hc1.le) where
  toFun u := ⟨u.1, by rw [weightSubset_scaledWeights]; exact Real.rpow_pos_of_pos u.2 _⟩
  invFun u := ⟨u.1, lt_of_le_of_ne (weightSubset_nonneg w u.1) fun h0 ↦ by
    have hu := u.2
    rw [weightSubset_scaledWeights, ← h0, Real.zero_rpow (sub_pos.mpr hc1).ne'] at hu
    exact lt_irrefl 0 hu⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem activeSubsetsScaledEquiv_coe (w : ProductWeights) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (u : ActiveSubsets w) : (activeSubsetsScaledEquiv w hc0 hc1 u).1 = u.1 := rfl

@[simp]
theorem activeSubsetsScaledEquiv_symm_coe (w : ProductWeights) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c < 1) (v : ActiveSubsets (scaledWeights w hc0 hc1.le)) :
    ((activeSubsetsScaledEquiv w hc0 hc1).symm v).1 = v.1 := rfl

/-- Lower polynomial decay rate of the scaled weights:
$d_{\widehat{\boldsymbol{\gamma}}_c}^{\mathrm{low}} = (1 - c)
d_{\boldsymbol{\gamma}}^{\mathrm{low}}$. -/
theorem scaledWeights_lowerDecayRate (w : ProductWeights) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    lowerDecayRate (scaledWeights w hc0 hc1.le).γ =
      ENNReal.ofReal (1 - c) * lowerDecayRate w.γ := by
  let q : ℝ := 1 - c; have hq : 0 < q := sub_pos.mpr hc1
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  apply le_antisymm
  · rw [lowerDecayRate_def]; refine sSup_le ?_
    rintro _ ⟨r, hr, rfl, hsum⟩
    have hsum' : Summable fun j : ℕ+ ↦ w.γ j ^ (1 / (r / q)) := hsum.congr fun j ↦ by
      rw [scaledWeights_apply, ← Real.rpow_mul (w.γ_nonneg j)]
      congr 1; change q * (1 / r) = 1 / (r / q); field_simp
    have hmul := mul_le_mul_of_nonneg_left (le_lowerDecayRate_of_summable (div_pos hr hq) hsum')
      (zero_le : 0 ≤ ENNReal.ofReal q)
    rwa [← ENNReal.ofReal_mul hq.le, mul_div_cancel₀ r hq.ne'] at hmul
  · rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hq0) (Or.inl ENNReal.ofReal_ne_top),
      lowerDecayRate_def]
    refine sSup_le ?_
    rintro _ ⟨r, hr, rfl, hsum⟩
    rw [ENNReal.le_div_iff_mul_le (Or.inl hq0) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul hr.le]
    refine le_lowerDecayRate_of_summable (mul_pos hr hq) (hsum.congr fun j ↦ ?_)
    rw [scaledWeights_apply, ← Real.rpow_mul (w.γ_nonneg j)]
    congr 1; change 1 / r = q * (1 / (r * q)); field_simp

private lemma pos_and_one_lt_of_inv_lt {w : ProductWeights} {c : ℝ}
    (hc_gt : 1 / lowerDecayRate w.γ < ENNReal.ofReal c) (hc1 : c < 1) :
    0 < c ∧ 1 < lowerDecayRate w.γ ∧ ENNReal.ofReal (1 / c) < lowerDecayRate w.γ := by
  have hc_pos : 0 < c := by
    by_contra! hle; rw [ENNReal.ofReal_of_nonpos hle] at hc_gt; exact not_lt_of_ge zero_le hc_gt
  have hinv_lt : (lowerDecayRate w.γ)⁻¹ < 1 := by
    rw [← one_div]
    exact hc_gt.trans (ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hc1)
  have hlow_gt1 : 1 < lowerDecayRate w.γ := by simpa using ENNReal.inv_lt_inv.mpr hinv_lt
  have hdec_lt : ENNReal.ofReal (1 / c) < lowerDecayRate w.γ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hc_pos]; rw [one_div] at hc_gt
    simpa using ENNReal.inv_lt_inv.mpr hc_gt
  exact ⟨hc_pos, hlow_gt1, hdec_lt⟩

theorem summable_weightSubset_pow_of_inv_lt (w : ProductWeights) {c : ℝ}
    (hc_gt : 1 / lowerDecayRate w.γ < ENNReal.ofReal c) (hc1 : c < 1) :
    Summable fun u : ActiveSubsets w ↦ weightSubset w u.1 ^ c := by
  obtain ⟨hc_pos, _, hdec_lt⟩ := pos_and_one_lt_of_inv_lt hc_gt hc1
  exact summable_weightSubset_rpow_of_lt_lowerDecayRate w hc_pos hdec_lt

section ScaledIncl

variable {D : Type*} {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

private lemma scaledOrthoIncl_norm_sq_term (w : ProductWeights) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (f : WeightedRKHS H₁ w) (v : ActiveSubsets (scaledWeights w hc0 hc1.le)) :
    ‖(Real.sqrt (weightSubset (scaledWeights w hc0 hc1.le) v.1))⁻¹ •
        compProj ((activeSubsetsScaledEquiv w hc0 hc1).symm v) f‖ ^ 2 ≤
      (weightSubset w ((activeSubsetsScaledEquiv w hc0 hc1).symm v).1)⁻¹ *
        ‖compProj ((activeSubsetsScaledEquiv w hc0 hc1).symm v) f‖ ^ 2 := by
  let u := (activeSubsetsScaledEquiv w hc0 hc1).symm v
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow,
    inv_pow, Real.sq_sqrt (weightSubset_nonneg _ _), weightSubset_scaledWeights]
  have ha_le : weightSubset w u.1 ≤ weightSubset w u.1 ^ (1 - c) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge u.2 (weightSubset_le_one w u.1) (sub_le_self 1 hc0)
  exact mul_le_mul_of_nonneg_right (inv_anti₀ u.2 ha_le) (sq_nonneg _)

private def scaledOrthoInclFun (w : ProductWeights) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (f : WeightedRKHS H₁ w) : WeightedOrthoSum H₁ (scaledWeights w hc0 hc1.le) :=
  ⟨fun v ↦ (Real.sqrt (weightSubset (scaledWeights w hc0 hc1.le) v.1))⁻¹ •
      compProj ((activeSubsetsScaledEquiv w hc0 hc1).symm v) f, by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    refine (((activeSubsetsScaledEquiv w hc0 hc1).symm.summable_iff
        (f := fun u : ActiveSubsets w ↦ (weightSubset w u.1)⁻¹ * ‖compProj u f‖ ^ 2)).mpr
      (summable_compProj_norm_sq f)).of_nonneg_of_le (fun _ ↦ by positivity) fun v ↦ ?_
    simpa only [Function.comp_apply, ENNReal.toReal_ofNat, Real.rpow_two] using
      scaledOrthoIncl_norm_sq_term w hc0 hc1 f v⟩

private lemma norm_scaledOrthoInclFun_le (w : ProductWeights) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (f : WeightedRKHS H₁ w) : ‖scaledOrthoInclFun w hc0 hc1 f‖ ≤ ‖f‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hlp := lp.norm_rpow_eq_tsum hp (scaledOrthoInclFun w hc0 hc1 f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
  rw [hlp, weightedRKHS_norm_sq_eq_tsum f]
  have hsum_lhs : Summable fun v : ActiveSubsets (scaledWeights w hc0 hc1.le) ↦
      ‖scaledOrthoInclFun w hc0 hc1 f v‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (scaledOrthoInclFun w hc0 hc1 f)).summable hp
  have hsum_rhs := ((activeSubsetsScaledEquiv w hc0 hc1).symm.summable_iff
    (f := fun u : ActiveSubsets w ↦ (weightSubset w u.1)⁻¹ * ‖compProj u f‖ ^ 2)).mpr
      (summable_compProj_norm_sq f)
  exact (hsum_lhs.tsum_le_tsum (fun v ↦ scaledOrthoIncl_norm_sq_term w hc0 hc1 f v)
    hsum_rhs).trans_eq ((activeSubsetsScaledEquiv w hc0 hc1).symm.tsum_eq
      fun u ↦ (weightSubset w u.1)⁻¹ * ‖compProj u f‖ ^ 2)

/-- Continuous inclusion $H_{\boldsymbol{\gamma}} \hookrightarrow \bigoplus_{\mathbf{v}}
H(\widehat{\gamma}_{\mathbf{v}, c} k_{\mathbf{v}})$ of norm $\le 1$ (`le:scaled_Wt_nA` (1)). -/
def scaledOrthoIncl {w : ProductWeights} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    WeightedRKHS H₁ w →L[ℝ] WeightedOrthoSum H₁ (scaledWeights w hc0 hc1.le) :=
  LinearMap.mkContinuous
    { toFun := scaledOrthoInclFun w hc0 hc1
      map_add' := fun f g ↦ lp.ext (funext fun v ↦ by
        change (Real.sqrt _)⁻¹ • compProj _ (f + g) =
          (Real.sqrt _)⁻¹ • compProj _ f + (Real.sqrt _)⁻¹ • compProj _ g
        rw [map_add, smul_add])
      map_smul' := fun r f ↦ lp.ext (funext fun v ↦ by
        change (Real.sqrt _)⁻¹ • compProj _ (r • f) = r • ((Real.sqrt _)⁻¹ • compProj _ f)
        rw [map_smul, smul_comm]) }
    1 fun f ↦ (norm_scaledOrthoInclFun_le w hc0 hc1 f).trans_eq (one_mul _).symm

@[simp]
theorem scaledOrthoIncl_apply {w : ProductWeights} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (f : WeightedRKHS H₁ w) (v : ActiveSubsets (scaledWeights w hc0 hc1.le)) :
    scaledOrthoIncl hc0 hc1 f v =
      (Real.sqrt (weightSubset (scaledWeights w hc0 hc1.le) v.1))⁻¹ •
        compProj ((activeSubsetsScaledEquiv w hc0 hc1).symm v) f := by
  change scaledOrthoInclFun w hc0 hc1 f v = _; rfl

theorem norm_scaledOrthoIncl_le {w : ProductWeights} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (f : WeightedRKHS H₁ w) : ‖scaledOrthoIncl hc0 hc1 f‖ ≤ ‖f‖ :=
  norm_scaledOrthoInclFun_le w hc0 hc1 f

theorem scaledOrthoIncl_injective {w : ProductWeights} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Function.Injective (scaledOrthoIncl (H₁ := H₁) (w := w) hc0 hc1) := by
  intro f g hfg
  refine weightedRKHS_ext_of_compProj fun u ↦ ?_
  let v := activeSubsetsScaledEquiv w hc0 hc1 u
  have hv := congrArg (fun z : WeightedOrthoSum H₁ (scaledWeights w hc0 hc1.le) ↦ z v) hfg
  rw [scaledOrthoIncl_apply, scaledOrthoIncl_apply] at hv
  change (Real.sqrt (weightSubset (scaledWeights w hc0 hc1.le) v.1))⁻¹ • compProj u f =
    (Real.sqrt (weightSubset (scaledWeights w hc0 hc1.le) v.1))⁻¹ • compProj u g at hv
  exact smul_right_injective (SubspaceRKHS H₁ u.1)
    (inv_ne_zero (Real.sqrt_pos.mpr v.2).ne') hv

theorem domainXSet_scaledWeights_subset (w : ProductWeights) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    DomainXSet H₁ (scaledWeights w hc0 hc1.le) ⊆ DomainXSet H₁ w := by
  intro x hx
  rw [domainXSet_def] at hx ⊢
  have hx' : Summable fun u : ActiveSubsets w ↦
      weightSubset (scaledWeights w hc0 hc1.le) u.1 *
        prodKernel H₁ u.1 (u.1.restrict x) (u.1.restrict x) :=
    ((activeSubsetsScaledEquiv w hc0 hc1).summable_iff.mpr hx).congr fun _ ↦ rfl
  refine hx'.of_nonneg_of_le (fun u ↦ mul_nonneg (weightSubset_nonneg w u.1)
    (prodKernel_diag_nonneg u.1 (u.1.restrict x))) fun u ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (prodKernel_diag_nonneg u.1 (u.1.restrict x))
  rw [weightSubset_scaledWeights]
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge u.2 (weightSubset_le_one w u.1) (sub_le_self 1 hc0)

end ScaledIncl

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

/-- First part of Lemma `le:scaled_Wt_nA`: for $c \in (1 / d_{\boldsymbol{\gamma}}^{\mathrm{low}},
1)$, $\sup_{\mathbf{u} \in \mathcal{U}_{\boldsymbol{\gamma}}} \gamma_{\mathbf{u}}^{1 - c}
\|S\|^{2|\mathbf{u}|} < \infty$. -/
theorem bddAbove_scaledWeights_solOp [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (w : ProductWeights) {c : ℝ} (hc_gt : 1 / lowerDecayRate w.γ < ENNReal.ofReal c)
    (hc1 : c < 1) :
    BddAbove (Set.range fun u : ActiveSubsets w ↦
      weightSubset w u.1 ^ (1 - c) * ‖univSolOp hk‖ ^ (2 * u.1.card)) := by
  obtain ⟨_, hlow_gt1, _⟩ := pos_and_one_lt_of_inv_lt hc_gt hc1
  simpa only [pow_mul] using bddAbove_weightSubset_rpow_mul w
    (tendsto_zero_of_pos_lowerDecayRate w (zero_lt_one.trans hlow_gt1))
    (sub_pos.mpr hc1) (sq_nonneg ‖univSolOp hk‖)

/-- Assumption 2 holds for the scaled product weights $\widehat{\boldsymbol{\gamma}}_c$ whenever
$c \in (1 / d_{\boldsymbol{\gamma}}^{\mathrm{low}}, 1)$. -/
theorem isAssump2_scaledWeights [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (w : ProductWeights) {c : ℝ} (hc0 : 0 ≤ c) (hc_gt : 1 / lowerDecayRate w.γ < ENNReal.ofReal c)
    (hc1 : c < 1) :
    IsAssump2 hk (scaledWeights w hc0 hc1.le) := by
  obtain ⟨_, hlow_gt1, _⟩ := pos_and_one_lt_of_inv_lt hc_gt hc1
  refine isAssump2_of_pos_lowerDecayRate hk ?_
  rw [scaledWeights_lowerDecayRate w hc0 hc1]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hc1)).ne'
    (zero_lt_one.trans hlow_gt1).ne'

/-- Eigenvalue boundedness for the scaled product weights $\widehat{\boldsymbol{\gamma}}_c$. -/
theorem bddAbove_scaledWeights_eigval [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (w : ProductWeights) {c : ℝ} (hc0 : 0 ≤ c) (hc_gt : 1 / lowerDecayRate w.γ < ENNReal.ofReal c)
    (hc1 : c < 1) :
    BddAbove (Set.range fun u : ActiveSubsets (scaledWeights w hc0 hc1.le) ↦
      weightSubset (scaledWeights w hc0 hc1.le) u.1 * univEigval hk 1 ^ u.1.card) :=
  (isAssump2_scaledWeights hk w hc0 hc_gt hc1).bddAbove_weightSubset_eigval hk

private lemma decompEquiv_apply (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    (hx₀ : Nonempty (DomainX H₁ w)) (f : WeightedRKHS H₁ w) (u : ActiveSubsets w) :
    decompEquiv hk hx₀ f u = (Real.sqrt (weightSubset w u.1))⁻¹ • compProj u f := by
  refine ext_inner_right ℝ fun g ↦ ?_
  have h1 : ⟪decompEquiv hk hx₀ f u, g⟫ =
      (weightSubset w u.1)⁻¹ * ⟪compProj u f, Real.sqrt (weightSubset w u.1) • g⟫ := by
    rw [← lp.inner_single_right u g (decompEquiv hk hx₀ f)]
    have hcomp : lp.single 2 u g =
        decompEquiv hk hx₀ (compIncl hk hx₀ u (Real.sqrt (weightSubset w u.1) • g)) := by
      rw [compIncl_def, (decompEquiv hk hx₀).apply_symm_apply, smul_smul,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr u.2).ne', one_smul]
    rw [hcomp, (decompEquiv hk hx₀).inner_map_map, inner_compIncl_left]
  rw [h1, inner_smul_right, inner_smul_left, RCLike.conj_to_real]
  let s : ℝ := Real.sqrt (weightSubset w u.1); have hs : s ≠ 0 := (Real.sqrt_pos.mpr u.2).ne'
  have hsq : weightSubset w u.1 = s * s := (Real.mul_self_sqrt (weightSubset_nonneg w u.1)).symm
  change (weightSubset w u.1)⁻¹ * (s * ⟪compProj u f, g⟫) = s⁻¹ * ⟪compProj u f, g⟫
  rw [hsq]; field_simp

/-- Isometric isomorphism $H_{\boldsymbol{\gamma}} \simeq
\bigoplus_{\mathbf{u}} H(\widehat{\gamma}_{\mathbf{u}, c} k_{\mathbf{u}})$ (`le:scaled_Wt_nA` (1)),
sending $f_{\mathbf{u}} \mapsto \gamma_{\mathbf{u}}^{-c/2} f_{\mathbf{u}}$. -/
def scaledOrthoEquiv (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    (hx₀ : Nonempty (DomainX H₁ w)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    WeightedRKHS H₁ w ≃ₗᵢ[ℝ] WeightedOrthoSum H₁ (scaledWeights w hc0 hc1.le) :=
  let e := activeSubsetsScaledEquiv w hc0 hc1
  let hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  let toFunFn : WeightedOrthoSum H₁ w → WeightedOrthoSum H₁ (scaledWeights w hc0 hc1.le) :=
    fun z ↦ ⟨fun v ↦ z (e.symm v), by
      change Memℓp _ 2; rw [memℓp_gen_iff hp]
      exact (e.symm.summable_iff.mpr ((lp.memℓp z).summable hp)).congr fun _ ↦ rfl⟩
  let reindex : WeightedOrthoSum H₁ w ≃ₗᵢ[ℝ] WeightedOrthoSum H₁ (scaledWeights w hc0 hc1.le) :=
    { toFun := toFunFn
      invFun := fun z ↦ ⟨fun u ↦ z (e u), by
        change Memℓp _ 2; rw [memℓp_gen_iff hp]
        exact (e.summable_iff.mpr ((lp.memℓp z).summable hp)).congr fun _ ↦ rfl⟩
      left_inv _ := lp.ext (funext fun _ ↦ rfl)
      right_inv _ := lp.ext (funext fun _ ↦ rfl)
      map_add' _ _ := lp.ext (funext fun _ ↦ rfl)
      map_smul' _ _ := lp.ext (funext fun _ ↦ rfl)
      norm_map' z := by
        refine (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) (by positivity : (2 : ℝ) ≠ 0)).mp
          ?_
        change ‖toFunFn z‖ ^ 2 = ‖z‖ ^ 2
        have h1 := lp.norm_rpow_eq_tsum hp (toFunFn z); have h2 := lp.norm_rpow_eq_tsum hp z
        simp only [ENNReal.toReal_ofNat] at h1 h2; rw [h1, h2]
        exact e.symm.tsum_eq fun u ↦ ‖z u‖ ^ (2 : ℝ) }
  (decompEquiv hk hx₀).trans reindex

theorem scaledOrthoEquiv_apply_comp (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    (hx₀ : Nonempty (DomainX H₁ w)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (f : WeightedRKHS H₁ w) (v : ActiveSubsets (scaledWeights w hc0 hc1.le)) :
    Real.sqrt (weightSubset (scaledWeights w hc0 hc1.le) v.1) •
        (scaledOrthoEquiv hk hx₀ hc0 hc1 f v) =
      weightSubset w v.1 ^ (-c / 2) •
        compProj ((activeSubsetsScaledEquiv w hc0 hc1).symm v) f := by
  let u : ActiveSubsets w := ⟨v.1, ((activeSubsetsScaledEquiv w hc0 hc1).symm v).2⟩
  change Real.sqrt (weightSubset (scaledWeights w hc0 hc1.le) v.1) • decompEquiv hk hx₀ f u =
    weightSubset w v.1 ^ (-c / 2) • compProj u f
  rw [decompEquiv_apply hk hx₀ f u, smul_smul, weightSubset_scaledWeights]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul u.2.le, Real.sqrt_eq_rpow, ← Real.rpow_neg u.2.le,
    ← Real.rpow_add u.2]
  congr 1; ring

/-- Isometric isomorphism $H_{\boldsymbol{\gamma}} \simeq
H_{\widehat{\boldsymbol{\gamma}}, c}$ (`le:scaled_Wt_nA` (1)), sending
$f_{\mathbf{u}} \mapsto \gamma_{\mathbf{u}}^{-c/2} f_{\mathbf{u}}$. -/
def scaledWeightedEquiv (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    (hx₀ : Nonempty (DomainX H₁ w)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx₁ : Nonempty (DomainX H₁ (scaledWeights w hc0 hc1.le))) :
    WeightedRKHS H₁ w ≃ₗᵢ[ℝ] WeightedRKHS H₁ (scaledWeights w hc0 hc1.le) :=
  (scaledOrthoEquiv hk hx₀ hc0 hc1).trans (decompEquiv hk hx₁).symm

theorem compProj_scaledWeightedEquiv (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    (hx₀ : Nonempty (DomainX H₁ w)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx₁ : Nonempty (DomainX H₁ (scaledWeights w hc0 hc1.le)))
    (f : WeightedRKHS H₁ w) (v : ActiveSubsets (scaledWeights w hc0 hc1.le)) :
    compProj v (scaledWeightedEquiv hk hx₀ hc0 hc1 hx₁ f) =
      weightSubset w v.1 ^ (-c / 2) •
        compProj ((activeSubsetsScaledEquiv w hc0 hc1).symm v) f := by
  rw [← scaledOrthoEquiv_apply_comp hk hx₀ hc0 hc1 f v]
  have h_app := decompEquiv_apply hk hx₁ (scaledWeightedEquiv hk hx₀ hc0 hc1 hx₁ f) v
  rw [show decompEquiv hk hx₁ (scaledWeightedEquiv hk hx₀ hc0 hc1 hx₁ f) =
    scaledOrthoEquiv hk hx₀ hc0 hc1 f from (decompEquiv hk hx₁).apply_symm_apply _] at h_app
  have hsm := congrArg (fun g : SubspaceRKHS H₁ v.1 ↦
    Real.sqrt (weightSubset (scaledWeights w hc0 hc1.le) v.1) • g) h_app
  rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr v.2).ne', one_smul] at hsm; exact hsm.symm

/-- Continuous inclusion $H_{\boldsymbol{\gamma}} \hookrightarrow
H_{\widehat{\boldsymbol{\gamma}}, c}$ (`le:scaled_Wt_nA` (1)) preserving pointwise evaluations
on $\mathfrak{X}_{\widehat{\boldsymbol{\gamma}}, c} \subseteq
\mathfrak{X}_{\boldsymbol{\gamma}}$. -/
def scaledWeightedIncl (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx₁ : Nonempty (DomainX H₁ (scaledWeights w hc0 hc1.le))) :
    WeightedRKHS H₁ w →L[ℝ] WeightedRKHS H₁ (scaledWeights w hc0 hc1.le) :=
  (decompEquiv hk hx₁).symm.toLinearIsometry.toContinuousLinearMap.comp
    (scaledOrthoIncl hc0 hc1)

theorem compProj_scaledWeightedIncl (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx₁ : Nonempty (DomainX H₁ (scaledWeights w hc0 hc1.le)))
    (f : WeightedRKHS H₁ w) (v : ActiveSubsets (scaledWeights w hc0 hc1.le)) :
    compProj v (scaledWeightedIncl hk hc0 hc1 hx₁ f) =
      compProj ((activeSubsetsScaledEquiv w hc0 hc1).symm v) f := by
  have h1 := decompEquiv_apply hk hx₁ (scaledWeightedIncl hk hc0 hc1 hx₁ f) v
  have h2 : decompEquiv hk hx₁ (scaledWeightedIncl hk hc0 hc1 hx₁ f) v =
      (Real.sqrt (weightSubset (scaledWeights w hc0 hc1.le) v.1))⁻¹ •
        compProj ((activeSubsetsScaledEquiv w hc0 hc1).symm v) f := by
    change decompEquiv hk hx₁ ((decompEquiv hk hx₁).symm (scaledOrthoIncl hc0 hc1 f)) v = _
    rw [(decompEquiv hk hx₁).apply_symm_apply, scaledOrthoIncl_apply]
  exact smul_right_injective (SubspaceRKHS H₁ v.1)
    (inv_ne_zero (Real.sqrt_pos.mpr v.2).ne') (h1.symm.trans h2)

theorem norm_scaledWeightedIncl_le (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx₁ : Nonempty (DomainX H₁ (scaledWeights w hc0 hc1.le))) (f : WeightedRKHS H₁ w) :
    ‖scaledWeightedIncl hk hc0 hc1 hx₁ f‖ ≤ ‖f‖ := by
  change ‖(decompEquiv hk hx₁).symm (scaledOrthoIncl hc0 hc1 f)‖ ≤ ‖f‖
  rw [LinearIsometryEquiv.norm_map]; exact norm_scaledOrthoIncl_le hc0 hc1 f

theorem scaledWeightedIncl_injective (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx₁ : Nonempty (DomainX H₁ (scaledWeights w hc0 hc1.le))) :
    Function.Injective (scaledWeightedIncl hk hc0 hc1 hx₁) :=
  (decompEquiv hk hx₁).symm.injective.comp (scaledOrthoIncl_injective hc0 hc1)

theorem scaledWeightedIncl_eval (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hx₁ : Nonempty (DomainX H₁ (scaledWeights w hc0 hc1.le)))
    (f : WeightedRKHS H₁ w) (x : DomainX H₁ (scaledWeights w hc0 hc1.le)) :
    scaledWeightedIncl hk hc0 hc1 hx₁ f x =
      f ⟨x.1, domainXSet_scaledWeights_subset w hc0 hc1 x.2⟩ := by
  have hhas1' := (activeSubsetsScaledEquiv w hc0 hc1).hasSum_iff.mpr
    (weightedRKHS_hasSum_eval (scaledWeightedIncl hk hc0 hc1 hx₁ f) x)
  refine (hhas1'.congr_fun fun u ↦ ?_).unique
    (weightedRKHS_hasSum_eval f ⟨x.1, domainXSet_scaledWeights_subset w hc0 hc1 x.2⟩)
  change _ = compProj (activeSubsetsScaledEquiv w hc0 hc1 u)
    (scaledWeightedIncl hk hc0 hc1 hx₁ f) _
  rw [compProj_scaledWeightedIncl]; rfl

/-- Equation `eq:nA_err` (`le:scaled_Wt_nA` (2)): Cauchy–Schwarz componentwise error bound for
continuous linear algorithms preserving each subspace $H_{\mathbf{u}}$. -/
theorem nonAnova_cauchySchwarz_err [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    (hx₀ : Nonempty (DomainX H₁ w)) (hws : HasWeightedSolOp hk w)
    {c : ℝ} (_hc0 : 0 < c) (_hc1 : c < 1)
    (hsum_c : Summable fun v : ActiveSubsets w ↦ weightSubset w v.1 ^ c)
    (A : WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ))
    (A_u : ∀ u : ActiveSubsets w, SubspaceRKHS H₁ u.1 → Lp ℝ 2 (prodMeasure ρ u.1))
    (hmap : ∀ (u : ActiveSubsets w) (g : SubspaceRKHS H₁ u.1),
      A (compIncl hk hx₀ u g) = infLiftL2 ρ u.1 (A_u u g))
    (f : WeightedRKHS H₁ w)
    (hsum_err : Summable fun u : ActiveSubsets w ↦
      ‖subspaceSolOp hk u.1 (weightSubset w u.1 ^ (-c / 2) • compProj u f) -
        A_u u (weightSubset w u.1 ^ (-c / 2) • compProj u f)‖ ^ 2) :
    ‖infSolOp hk hws f - A f‖ ^ 2 ≤
      (∑' v : ActiveSubsets w, weightSubset w v.1 ^ c) *
        ∑' u : ActiveSubsets w,
          ‖subspaceSolOp hk u.1 (weightSubset w u.1 ^ (-c / 2) • compProj u f) -
            A_u u (weightSubset w u.1 ^ (-c / 2) • compProj u f)‖ ^ 2 := by
  let fhat : ∀ u : ActiveSubsets w, SubspaceRKHS H₁ u.1 := fun u ↦
    weightSubset w u.1 ^ (-c / 2) • compProj u f
  let T : ActiveSubsets w → Lp ℝ 2 (infMeasure ρ) := fun u ↦
    infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (compProj u f) - A_u u (compProj u f))
  have hhas_T : HasSum T (infSolOp hk hws f - A f) := by
    refine ((hasSum_compIncl_compProj hk hx₀ f).map
      (infSolOp hk hws - A).toLinearMap (infSolOp hk hws - A).continuous).congr_fun fun u ↦ ?_
    dsimp only [Function.comp_apply, ContinuousLinearMap.coe_coe, T]
    rw [sub_apply, infSolOp_compIncl, hmap, map_sub]
  have hA_smul (u : ActiveSubsets w) (r : ℝ) (g : SubspaceRKHS H₁ u.1) :
      A_u u (r • g) = r • A_u u g := (infLiftL2 ρ u.1).injective
    (by rw [(infLiftL2 ρ u.1).map_smul, ← hmap u g, ← hmap u (r • g), map_smul, map_smul])
  have hT_norm (u : ActiveSubsets w) : ‖T u‖ =
      weightSubset w u.1 ^ (c / 2) * ‖subspaceSolOp hk u.1 (fhat u) - A_u u (fhat u)‖ := by
    have hcomp : compProj u f = weightSubset w u.1 ^ (c / 2) • fhat u := by
      dsimp only [fhat]
      rw [smul_smul, ← Real.rpow_add u.2, show c / 2 + -c / 2 = 0 by ring, Real.rpow_zero,
        one_smul]
    have hsub : subspaceSolOp hk u.1 (compProj u f) - A_u u (compProj u f) =
        weightSubset w u.1 ^ (c / 2) • (subspaceSolOp hk u.1 (fhat u) - A_u u (fhat u)) := by
      rw [hcomp, map_smul, hA_smul, smul_sub]
    dsimp only [T]; rw [(infLiftL2 ρ u.1).norm_map, hsub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (weightSubset_nonneg w u.1) _)]
  refine le_of_tendsto (hhas_T.norm.pow 2) (Filter.Eventually.of_forall fun s ↦ ?_)
  have hrpow2 (u : ActiveSubsets w) :
      (weightSubset w u.1 ^ (c / 2)) ^ 2 = weightSubset w u.1 ^ c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (weightSubset_nonneg w u.1)]; congr 1; push_cast; ring
  calc ‖∑ u ∈ s, T u‖ ^ 2 ≤ (∑ u ∈ s, ‖T u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s T) 2
    _ = (∑ u ∈ s, weightSubset w u.1 ^ (c / 2) * ‖subspaceSolOp hk u.1 (fhat u) - A_u u (fhat u)‖) ^
          2 := by rw [Finset.sum_congr rfl fun u _ ↦ hT_norm u]
    _ ≤ (∑ u ∈ s, (weightSubset w u.1 ^ (c / 2)) ^ 2) *
          ∑ u ∈ s, ‖subspaceSolOp hk u.1 (fhat u) - A_u u (fhat u)‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq s _ _
    _ = (∑ u ∈ s, weightSubset w u.1 ^ c) *
          ∑ u ∈ s, ‖subspaceSolOp hk u.1 (fhat u) - A_u u (fhat u)‖ ^ 2 := by
        simp_rw [hrpow2]
    _ ≤ (∑' v : ActiveSubsets w, weightSubset w v.1 ^ c) *
          ∑' u : ActiveSubsets w, ‖subspaceSolOp hk u.1 (fhat u) - A_u u (fhat u)‖ ^ 2 :=
        mul_le_mul (hsum_c.sum_le_tsum s fun _ _ ↦ Real.rpow_nonneg (weightSubset_nonneg w _) _)
          (hsum_err.sum_le_tsum s fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (tsum_nonneg fun _ ↦ Real.rpow_nonneg (weightSubset_nonneg w _) _)

end ScaledWeights

/-! ### Explicit Non-ANOVA Univariate RKHS Counterexample Carrier on $\mathbb{N}$ -/

section CounterexampleCarrier

/-- Probability weights on $\mathbb{N}$: $w(0) = 1/100$ and
$w(n + 1) = \frac{99}{100} \cdot 2^{-(n + 1)}$. -/
def ceWeight (n : ℕ) : ℝ :=
  if n = 0 then (1 / 100 : ℝ) else (99 / 100 : ℝ) * (1 / 2 : ℝ) ^ n

@[simp] theorem ceWeight_zero : ceWeight 0 = 1 / 100 := by simp [ceWeight]
@[simp] theorem ceWeight_succ (n : ℕ) :
    ceWeight (n + 1) = (99 / 100 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by simp [ceWeight]

private lemma ceWeight_succ_eq (n : ℕ) :
    ceWeight (n + 1) = ((99 / 100 : ℝ) * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ n := by
  rw [ceWeight_succ, pow_succ']; ring

theorem ceWeight_pos (n : ℕ) : 0 < ceWeight n := by cases n <;> simp [ceWeight]

theorem summable_ceWeight : Summable ceWeight :=
  (summable_nat_add_iff 1).mp <| ((summable_geometric_of_lt_one (by norm_num)
    (by norm_num)).mul_left _).congr fun n ↦ (ceWeight_succ_eq n).symm

theorem tsum_ceWeight : ∑' n : ℕ, ceWeight n = 1 := by
  rw [summable_ceWeight.tsum_eq_zero_add, ceWeight_zero]
  have htail : ∑' n : ℕ, ceWeight (n + 1) = 99 / 100 := by
    simp_rw [ceWeight_succ_eq]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  rw [htail]; norm_num

/-- Discrete probability measure $\rho_{\mathrm{ce}}$ on $\mathbb{N}$ with weights
`ceWeight`. -/
def ceMeasure : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal (ceWeight n) • Measure.dirac n

theorem ceMeasure_apply_singleton (n : ℕ) : ceMeasure {n} = ENNReal.ofReal (ceWeight n) := by
  rw [ceMeasure, Measure.sum_apply _ (MeasurableSet.singleton n)]
  have hterm (m : ℕ) : (ENNReal.ofReal (ceWeight m) • Measure.dirac m) {n} =
      if m = n then ENNReal.ofReal (ceWeight n) else 0 := by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply m {n}]; split_ifs with h <;> simp_all
  simp_rw [hterm, tsum_ite_eq]

instance isProbabilityMeasure_ceMeasure : IsProbabilityMeasure ceMeasure where
  measure_univ := by
    rw [ceMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (ceWeight_pos n).le) summable_ceWeight,
      tsum_ceWeight, ENNReal.ofReal_one]

theorem integral_ceMeasure (f : ℕ → ℝ) :
    ∫ x : ℕ, f x ∂ceMeasure = ∑' n : ℕ, ceWeight n * f n := by
  have heq := integral_sum_dirac (X := ℕ) (E := ℝ) (x := id)
    (c := fun n ↦ ENNReal.ofReal (ceWeight n)) (fun _ ↦ ENNReal.ofReal_ne_top) (f := f)
  rw [ceMeasure]; exact heq.trans (tsum_congr fun n ↦ by simp [(ceWeight_pos n).le])

/-- Concrete Hilbert space for the non-ANOVA counterexample, isomorphic to
$\ell^2(\mathbb{N}^+)$. -/
@[ext]
structure CeRKHS where
  /-- Underlying $\ell^2(\mathbb{N}^+)$ sequence. -/
  toLp : lp (fun _ : ℕ+ ↦ ℝ) 2

instance : Zero CeRKHS := ⟨⟨0⟩⟩
instance : Add CeRKHS := ⟨fun a b ↦ ⟨a.toLp + b.toLp⟩⟩
instance : Neg CeRKHS := ⟨fun a ↦ ⟨-a.toLp⟩⟩
instance : Sub CeRKHS := ⟨fun a b ↦ ⟨a.toLp - b.toLp⟩⟩
instance : SMul ℕ CeRKHS := ⟨fun n a ↦ ⟨n • a.toLp⟩⟩
instance : SMul ℤ CeRKHS := ⟨fun z a ↦ ⟨z • a.toLp⟩⟩
instance : SMul ℝ CeRKHS := ⟨fun r a ↦ ⟨r • a.toLp⟩⟩
instance : Norm CeRKHS := ⟨fun a ↦ ‖a.toLp‖⟩
instance : Dist CeRKHS := ⟨fun a b ↦ dist a.toLp b.toLp⟩
instance : Inner ℝ CeRKHS := ⟨fun a b ↦ ⟪a.toLp, b.toLp⟫⟩

instance : AddCommGroup CeRKHS where
  add_assoc a b c := CeRKHS.ext (add_assoc a.toLp b.toLp c.toLp)
  zero_add a := CeRKHS.ext (zero_add a.toLp); add_zero a := CeRKHS.ext (add_zero a.toLp)
  neg_add_cancel a := CeRKHS.ext (neg_add_cancel a.toLp)
  add_comm a b := CeRKHS.ext (add_comm a.toLp b.toLp)
  nsmul n a := ⟨n • a.toLp⟩; nsmul_zero a := CeRKHS.ext (zero_smul ℕ a.toLp)
  nsmul_succ n a := CeRKHS.ext (succ_nsmul a.toLp n); zsmul z a := ⟨z • a.toLp⟩
  zsmul_zero' a := CeRKHS.ext (zero_smul ℤ a.toLp)
  zsmul_succ' n a := CeRKHS.ext (SubNegMonoid.zsmul_succ' n a.toLp)
  zsmul_neg' n a := CeRKHS.ext (SubNegMonoid.zsmul_neg' n a.toLp)

instance : MetricSpace CeRKHS where
  dist_self a := dist_self a.toLp; dist_comm a b := dist_comm a.toLp b.toLp
  dist_triangle a b c := dist_triangle a.toLp b.toLp c.toLp
  eq_of_dist_eq_zero h := CeRKHS.ext (eq_of_dist_eq_zero h)

instance : NormedAddCommGroup CeRKHS where
  dist_eq a b := dist_eq_norm_neg_add a.toLp b.toLp

instance : NormedSpace ℝ CeRKHS where
  one_smul a := CeRKHS.ext (one_smul ℝ a.toLp); mul_smul r s a := CeRKHS.ext (mul_smul r s a.toLp)
  smul_zero r := CeRKHS.ext (smul_zero r); smul_add r a b := CeRKHS.ext (smul_add r a.toLp b.toLp)
  add_smul r s a := CeRKHS.ext (add_smul r s a.toLp)
  zero_smul a := CeRKHS.ext (zero_smul ℝ a.toLp); norm_smul_le r a := norm_smul_le r a.toLp

instance : InnerProductSpace ℝ CeRKHS where
  norm_sq_eq_re_inner a := norm_sq_eq_re_inner a.toLp
  conj_inner_symm a b := by
    rw [starRingEnd_apply, star_trivial]; exact real_inner_comm a.toLp b.toLp
  add_left a b c := inner_add_left a.toLp b.toLp c.toLp
  smul_left a b r := inner_smul_left a.toLp b.toLp r

@[simp] theorem norm_ceRKHS (a : CeRKHS) : ‖a‖ = ‖a.toLp‖ := rfl
@[simp] theorem inner_ceRKHS (a b : CeRKHS) : ⟪a, b⟫ = ⟪a.toLp, b.toLp⟫ := rfl

instance : CompleteSpace CeRKHS := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq (fun n ↦ (u n).toLp) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ Metric.cauchySeq_iff.mp hu ε hε
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hu'
  exact ⟨⟨L⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ Metric.tendsto_atTop.mp hL ε hε⟩

/-- Tail scaling weights $\sigma_k = 10^{-3} \cdot 2^{-k}$ in the reproducing kernel of
`CeRKHS`. -/
def ceSigma (k : ℕ+) : ℝ := (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (k : ℕ)

theorem ceSigma_pos (k : ℕ+) : 0 < ceSigma k := by dsimp [ceSigma]; positivity

theorem ceSigma_le (k : ℕ+) (hk : 2 ≤ (k : ℕ)) : ceSigma k ≤ 1 / 4000 := by
  have h1 : (1 / 2 : ℝ) ^ (k : ℕ) ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  dsimp [ceSigma]; linarith

/-- Reproducing kernel feature vector $k(\cdot, x)$ in `CeRKHS` for $x \in \mathbb{N}$. -/
def ceKerVec : ℕ → CeRKHS
  | 0 => 0
  | 1 => ⟨lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 (1 : ℕ+) (1 : ℝ)⟩
  | n + 2 =>
    ⟨lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 (1 : ℕ+) (1 : ℝ) +
      lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 (n + 1).succPNat (ceSigma (n + 1).succPNat)⟩

private lemma ce_inner_single_left (k : ℕ+) (r : ℝ) (x : lp (fun _ : ℕ+ ↦ ℝ) 2) :
    ⟪lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 k r, x⟫ = r * x k := by
  rw [lp.inner_single_left (𝕜 := ℝ) (G := fun _ : ℕ+ ↦ ℝ) k r x,
    RCLike.inner_apply, conj_trivial, mul_comm]

private lemma ceKerVec_inner_one (a : CeRKHS) : ⟪ceKerVec 1, a⟫ = a.toLp 1 := by
  change ⟪lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 (1 : ℕ+) (1 : ℝ), a.toLp⟫ = a.toLp 1
  rw [ce_inner_single_left, one_mul]

private lemma ceKerVec_inner_add_two (n : ℕ) (a : CeRKHS) :
    ⟪ceKerVec (n + 2), a⟫ =
      a.toLp 1 + ceSigma (n + 1).succPNat * a.toLp (n + 1).succPNat := by
  change ⟪lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 (1 : ℕ+) (1 : ℝ) +
      lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 (n + 1).succPNat (ceSigma (n + 1).succPNat), a.toLp⟫ = _
  rw [inner_add_left, ce_inner_single_left, ce_inner_single_left, one_mul]

private lemma ceKerVec_inner_eq_zero_imp {a : CeRKHS} (h : ∀ x : ℕ, ⟪ceKerVec x, a⟫ = 0) :
    a = 0 := by
  have ha1 : a.toLp 1 = 0 := by rw [← ceKerVec_inner_one]; exact h 1
  refine CeRKHS.ext (lp.ext (funext fun k ↦ ?_)); change a.toLp k = 0
  rcases eq_or_ne (k : ℕ) 1 with hk1 | hk1
  · have hk' : k = 1 := PNat.eq hk1; rw [hk', ha1]
  · have hk2 : 2 ≤ (k : ℕ) := by have := k.pos; omega
    have hkn : ((k : ℕ) - 2 + 1).succPNat = k := PNat.eq (by rw [Nat.succPNat_coe]; omega)
    have hn := h ((k : ℕ) - 2 + 2)
    rw [ceKerVec_inner_add_two, ha1, zero_add, hkn] at hn
    exact (mul_eq_zero.mp hn).resolve_left (ceSigma_pos k).ne'

instance : RKHS ℝ CeRKHS ℕ ℝ where
  coeCLM := ContinuousLinearMap.pi fun x : ℕ ↦ innerSL ℝ (ceKerVec x)
  coeCLM_injective a b hab := by
    rw [← sub_eq_zero]; refine ceKerVec_inner_eq_zero_imp fun x ↦ ?_
    have hx := congrFun hab x; simp only [ContinuousLinearMap.pi_apply, innerSL_apply_apply] at hx
    rw [inner_sub_right, hx, sub_self]

theorem ce_apply (a : CeRKHS) (x : ℕ) : a x = ⟪ceKerVec x, a⟫ := by
  change (ContinuousLinearMap.pi fun y : ℕ ↦ innerSL ℝ (ceKerVec y)) a x = ⟪ceKerVec x, a⟫; simp

private lemma ce_kerFun_eq (x : ℕ) : RKHS.kerFun CeRKHS x (1 : ℝ) = ceKerVec x :=
  ext_inner_right ℝ fun _ ↦ by
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one, ce_apply]

private lemma norm_ceKerVec_le (x : ℕ) : ‖ceKerVec x‖ ≤ 2 := by
  rcases x with _ | _ | m
  · change ‖(0 : CeRKHS)‖ ≤ 2; simp
  · change ‖lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 (1 : ℕ+) (1 : ℝ)‖ ≤ 2
    rw [lp.norm_single (by norm_num)]; norm_num
  · let k : ℕ+ := (m + 1).succPNat
    have hle : ‖ceKerVec (m + 2)‖ ≤ ‖lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 (1 : ℕ+) (1 : ℝ)‖ +
        ‖lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 k (ceSigma k)‖ := norm_add_le _ _
    rw [lp.norm_single (by norm_num), lp.norm_single (by norm_num), Real.norm_eq_abs,
      Real.norm_eq_abs, abs_one, abs_of_pos (ceSigma_pos k)] at hle
    have := ceSigma_le k (by dsimp only [k]; rw [Nat.succPNat_coe]; omega); linarith

/-- Minimal univariate kernel assumptions hold for `(ceMeasure, CeRKHS)`. -/
theorem ce_hk : IsUnivariateKernel ceMeasure CeRKHS where
  disjoint_const c := by rintro ⟨f, hf⟩; rw [← hf 0, ce_apply]; exact inner_zero_left f
  measurable_eval f := measurable_of_countable _
  integrable_diag := by
    refine (integrable_const (4 : ℝ)).mono'
      (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [univKernel_def, scalarKernel_eq_inner, ce_kerFun_eq x, real_inner_self_eq_norm_sq,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_ceKerVec_le x) 2]
  ker_solOp_eq_bot f hf := by
    obtain ⟨s, hs, hfs⟩ := Filter.eventually_iff_exists_mem.mp hf
    refine RKHS.ext fun n ↦ ?_; rw [RKHS.coe_zero, Pi.zero_apply]; by_contra hne
    have hmeas0 := measure_mono_null (Set.singleton_subset_iff.mpr fun hns ↦ hne (hfs n hns))
      (ae_iff.mp hs)
    rw [ceMeasure_apply_singleton] at hmeas0
    exact (ENNReal.ofReal_pos.mpr (ceWeight_pos n)).ne' hmeas0
  infinite_dim hfin := by
    let b : Fin (Module.finrank ℝ CeRKHS + 1) → CeRKHS :=
      fun i ↦ ⟨lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 i.1.succPNat (1 : ℝ)⟩
    have hb_orth : Orthonormal ℝ b := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · change ‖lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 i.1.succPNat (1 : ℝ)‖ = 1
        rw [lp.norm_single (by norm_num), Real.norm_eq_abs, abs_one]
      · have hne : i.1.succPNat ≠ j.1.succPNat := fun heq ↦ hij (Fin.ext (by
          have := congrArg (fun k : ℕ+ ↦ (k : ℕ)) heq; simp only [Nat.succPNat_coe] at this; omega))
        change ⟪lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 i.1.succPNat (1 : ℝ),
            lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 j.1.succPNat (1 : ℝ)⟫ = 0
        rw [ce_inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne hne, mul_zero]
    have hcard := hb_orth.linearIndependent.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard; omega

/-- Unit basis vector $e_1 \in \mathrm{CeRKHS}$ attaining $\|S_1 e_1\|_{L^2}^2 = 99/100$. -/
def ceE1 : CeRKHS := ⟨lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 (1 : ℕ+) (1 : ℝ)⟩

theorem norm_ceE1 : ‖ceE1‖ = 1 := by
  change ‖lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 (1 : ℕ+) (1 : ℝ)‖ = 1
  rw [lp.norm_single (by norm_num), Real.norm_eq_abs, abs_one]

@[simp] theorem ceE1_apply_zero : ceE1 0 = 0 := by rw [ce_apply]; exact inner_zero_left _

@[simp]
theorem ceE1_apply_succ (m : ℕ) : ceE1 (m + 1) = 1 := by
  cases m with
  | zero =>
    rw [ce_apply, ceKerVec_inner_one]
    change (lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 (1 : ℕ+) (1 : ℝ)) 1 = 1
    rw [lp.coeFn_single, Pi.single_eq_same]
  | succ k =>
    rw [ce_apply, ceKerVec_inner_add_two]
    have hne : (k + 1).succPNat ≠ (1 : ℕ+) := fun h ↦ by
      have := congrArg (fun p : ℕ+ ↦ (p : ℕ)) h
      rw [Nat.succPNat_coe, PNat.val_ofNat] at this; omega
    change (lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 (1 : ℕ+) (1 : ℝ)) 1 + ceSigma _ *
      (lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 (1 : ℕ+) (1 : ℝ)) (k + 1).succPNat = 1
    rw [lp.coeFn_single, Pi.single_eq_same, Pi.single_eq_of_ne hne, mul_zero, add_zero]

theorem integral_ce_e1 : ∫ x : ℕ, ceE1 x ∂ceMeasure = 99 / 100 := by
  have hsum : Summable fun n : ℕ ↦ ceWeight n * ceE1 n := by
    refine summable_ceWeight.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) <;> cases n <;> simp
  rw [integral_ceMeasure, hsum.tsum_eq_zero_add, ceE1_apply_zero, mul_zero, zero_add]
  have htail : ∑' m : ℕ, ceWeight (m + 1) * ceE1 (m + 1) = ∑' m : ℕ, ceWeight (m + 1) :=
    tsum_congr fun m ↦ by simp
  have hsum_w := summable_ceWeight.tsum_eq_zero_add
  rw [tsum_ceWeight, ceWeight_zero] at hsum_w; linarith

theorem norm_univKerSolOp_ce_e1 : ‖univKerSolOp ce_hk ceE1‖ ^ 2 = 99 / 100 := by
  rw [norm_univKerSolOp_sq_eq_integral ce_hk ceE1, ← integral_ce_e1]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by cases x <;> simp)

/-- `CeRKHS` over `ceMeasure` is not an ANOVA kernel (`∫ ceE1 = 99/100 ≠ 0`). -/
theorem ce_not_anova : ¬ IsAnovaKernel ceMeasure CeRKHS := fun ha ↦ by
  have h0 := (anovaKernel_iff_forall_integral_zero ce_hk).mp ha ceE1
  rw [integral_ce_e1] at h0; norm_num at h0

/-- The largest eigenvalue of $W_1$ on `CeRKHS` satisfies $\lambda_1 < 995/1000$. -/
theorem ce_eigval_one_lt : univEigval ce_hk 1 < 995 / 1000 := by
  have hop : ‖univKerSolOp ce_hk‖ ≤ Real.sqrt (990001 / 1000000) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
    let α : ℝ := f.toLp 1; let g : CeRKHS := f - α • ceE1
    have hf_split : f = α • ceE1 + g := (add_sub_cancel _ _).symm
    have hg1 : g.toLp 1 = 0 := by
      change f.toLp 1 - α * (lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 (1 : ℕ+) (1 : ℝ)) 1 = 0
      rw [lp.coeFn_single, Pi.single_eq_same, mul_one, sub_self]
    have horth : ⟪α • ceE1, g⟫ = 0 := by
      have hinner : ⟪ceE1, g⟫ = 0 := by
        change ⟪lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 (1 : ℕ+) (1 : ℝ), g.toLp⟫ = 0
        rw [ce_inner_single_left, hg1, mul_zero]
      rw [inner_smul_left, RCLike.conj_to_real, hinner, mul_zero]
    have hnorm_f : ‖f‖ ^ 2 = α ^ 2 + ‖g‖ ^ 2 := by
      conv_lhs => rw [hf_split]
      rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs,
        norm_ceE1, mul_one, sq_abs]
    have hg_le (x : ℕ) : g x ^ 2 ≤ ((1 / 1000 : ℝ) * ‖g‖) ^ 2 := by
      rcases x with _ | _ | m
      · rw [ce_apply]; change ⟪(0 : CeRKHS), g⟫ ^ 2 ≤ _
        rw [inner_zero_left, zero_pow two_ne_zero]; positivity
      · rw [ce_apply, ceKerVec_inner_one, hg1, zero_pow two_ne_zero]; positivity
      · let k : ℕ+ := (m + 1).succPNat
        have hgk : |g.toLp k| ≤ ‖g‖ := by
          simpa only [norm_ceRKHS, Real.norm_eq_abs] using
            lp.norm_apply_le_norm (p := (2 : ℝ≥0∞)) (by norm_num) g.toLp k
        have hsig : ceSigma k ≤ 1 / 1000 :=
          (ceSigma_le k (by dsimp only [k]; rw [Nat.succPNat_coe]; omega)).trans (by norm_num)
        have habs : |g (m + 2)| ≤ (1 / 1000 : ℝ) * ‖g‖ := by
          rw [ce_apply, ceKerVec_inner_add_two, hg1, zero_add, abs_mul, abs_of_pos (ceSigma_pos k)]
          exact mul_le_mul hsig hgk (abs_nonneg _) (by norm_num)
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hnorm_g : ‖univKerSolOp ce_hk g‖ ≤ (1 / 1000 : ℝ) * ‖g‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [norm_univKerSolOp_sq_eq_integral ce_hk g]
      simpa using integral_mono ((memLp_two_iff_integrable_sq
        (ce_hk.measurable_eval g).aestronglyMeasurable).mp (memLp_eval ce_hk g))
        (integrable_const _) hg_le
    have hnorm_e1 : ‖univKerSolOp ce_hk ceE1‖ = Real.sqrt (99 / 100) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_univKerSolOp_ce_e1]
    have htri : ‖univKerSolOp ce_hk f‖ ≤ |α| * Real.sqrt (99 / 100) + ‖g‖ * (1 / 1000 : ℝ) := by
      rw [show univKerSolOp ce_hk f = α • univKerSolOp ce_hk ceE1 + univKerSolOp ce_hk g by
        conv_lhs => rw [hf_split, map_add, map_smul]]
      exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs, hnorm_e1]; linarith)
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), hnorm_f]
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs : (|α| * Real.sqrt (99 / 100) + ‖g‖ * (1 / 1000 : ℝ)) ^ 2 ≤
        (α ^ 2 + ‖g‖ ^ 2) * (990001 / 1000000 : ℝ) := by
      nlinarith [sq_abs α, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 99 / 100),
        sq_nonneg (|α| * (1 / 1000 : ℝ) - ‖g‖ * Real.sqrt (99 / 100))]
    linarith
  have hop_sq : univEigval ce_hk 1 ≤ 990001 / 1000000 := by
    rw [← opNorm_univKerSolOp_sq ce_hk]
    exact (pow_le_pow_left₀ (norm_nonneg _) hop 2).trans_eq (Real.sq_sqrt (by norm_num))
  linarith

end CounterexampleCarrier

end Papers.arxiv_2301_13177
