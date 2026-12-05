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

public import Papers.arxiv_2301_13177.PolynomialDecay
public import Papers.arxiv_2301_13177.SubspaceAnova
public import Papers.arxiv_2301_13177.WeightedRKHS

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.InnerProductSpace.LinearCombination

/-!
# Domain Full Measure, Weight Tails, Assumption 2, and Coordinate Lifts

This module formalizes product-weight tail summability and vanishing along
$\mathcal{U}_{\boldsymbol{\gamma}}$, the measurability and full $\rho^{\mathbb{N}}$-measure
of the infinite-variate domain $\mathfrak{X}$, Assumption 2 (`eq:assump2`), the ANOVA
coordinatewise zero-integral property (`re:ANOVA` (2)) on $H_{\boldsymbol{\gamma}}$, the
singleton subspace isometry $H_1 \simeq H_{\{j\}}$, and $L^2$ expectation compatibility for
lifted functions (`arXiv:2301.13177`, Section 2.1).

## Main declarations

- `Papers.«arxiv-2301.13177».summable_weightSubset_rpow`,
  `tendsto_weightSubset_rpow_mul_cofinite`: combinatorial summability and vanishing of
  product-weight series over $\mathcal{U}_{\boldsymbol{\gamma}}$.
- `Papers.«arxiv-2301.13177».infMeasure_domainX_eq_one`, `nonempty_domainX`: full
  $\rho^{\mathbb{N}}$-measure and nonemptiness of $\mathfrak{X}$ under $\sum_j \gamma_j < \infty$.
- `Papers.«arxiv-2301.13177».IsAssump2`: Assumption 2 (`eq:assump2`) and decay consequences.
- `Papers.«arxiv-2301.13177».anova_comp_integral_zero`, `singletonSubspaceEquiv`: ANOVA vanishing
  on $H_{\boldsymbol{\gamma}}$ components and isometric coordinate lifting $H_1 \simeq H_{\{j\}}$.

## Source correspondence

- `HGW_L2_Approx_MCQMC2022_rev1.tex`, Section 2.1
  (`\label{eq:assump2}`, `\label{re:ANOVA}` (2)).

-/

public noncomputable section

open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace
open Filter MeasureTheory

namespace Papers.arxiv_2301_13177

/-! ### Product-Weight Summability and Vanishing Tails -/

section ProductWeightTail

private lemma finset_prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs_nn : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hs_nn
    rw [Finset.prod_insert ha, Real.mul_rpow ha_nn hprod_nn, ih hs_nn, Finset.prod_insert ha]

theorem summable_prod_of_summable_nonneg {a : ℕ+ → ℝ} (ha : ∀ j : ℕ+, 0 ≤ a j)
    (hsum : Summable a) :
    Summable (fun u : Finset ℕ+ ↦ ∏ j ∈ u, a j) ∧
      ∑' u : Finset ℕ+, ∏ j ∈ u, a j ≤ Real.exp (∑' j : ℕ+, a j) := by
  have hle : ∀ s : Finset (Finset ℕ+),
      ∑ u ∈ s, (∏ j ∈ u, a j) ≤ Real.exp (∑' j : ℕ+, a j) := by
    intro s
    let I : Finset ℕ+ := s.biUnion id
    have hsub : s ⊆ I.powerset := fun u hu ↦
      Finset.mem_powerset.mpr (Finset.subset_biUnion_of_mem id hu)
    have h1 : ∑ u ∈ s, (∏ j ∈ u, a j) ≤ ∑ u ∈ I.powerset, ∏ j ∈ u, a j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦
        Finset.prod_nonneg fun j _ ↦ ha j
    have h2 : ∑ u ∈ I.powerset, ∏ j ∈ u, a j = ∏ j ∈ I, (1 + a j) :=
      (Finset.prod_one_add I).symm
    have h3 : ∏ j ∈ I, (1 + a j) ≤ Real.exp (∑ j ∈ I, a j) :=
      Real.prod_one_add_le_exp_sum I ha
    have h4 : ∑ j ∈ I, a j ≤ ∑' j : ℕ+, a j :=
      hsum.sum_le_tsum I fun j _ ↦ ha j
    exact h1.trans (h2.symm ▸ (h3.trans (Real.exp_le_exp.mpr h4)))
  have hsumm : Summable fun u : Finset ℕ+ ↦ ∏ j ∈ u, a j :=
    summable_of_sum_le (fun u ↦ Finset.prod_nonneg fun j _ ↦ ha j) hle
  refine ⟨hsumm, hsumm.tsum_le_of_sum_le hle⟩

theorem summable_weightSubset_rpow (w : ProductWeights) {c : ℝ} (_hc : 0 < c)
    (hsum : Summable fun j : ℕ+ ↦ (w.γ j) ^ c) :
    Summable fun u : ActiveSubsets w ↦ (weightSubset w u.1) ^ c := by
  have hprod : Summable fun u : Finset ℕ+ ↦ ∏ j ∈ u, (w.γ j) ^ c :=
    (summable_prod_of_summable_nonneg (fun j ↦ Real.rpow_nonneg (w.γ_nonneg j) c) hsum).1
  have hact := hprod.comp_injective (Subtype.val_injective : Function.Injective (Subtype.val :
    ActiveSubsets w → Finset ℕ+))
  refine hact.congr fun u ↦ ?_
  rw [Function.comp_apply, weightSubset_def,
    finset_prod_rpow_of_nonneg u.1 (fun j _ ↦ w.γ_nonneg j) c]

theorem summable_weightSubset_rpow_of_lt_lowerDecayRate (w : ProductWeights) {c : ℝ} (hc : 0 < c)
    (hlt : ENNReal.ofReal (1 / c) < lowerDecayRate w.γ) :
    Summable fun u : ActiveSubsets w ↦ (weightSubset w u.1) ^ c := by
  have hsum := summable_rpow_inv_of_lt_lowerDecayRate w.γ_nonneg (one_div_pos.mpr hc) hlt
  have hsum' : Summable fun j : ℕ+ ↦ (w.γ j) ^ c := by
    refine hsum.congr fun j ↦ ?_
    rw [one_div_one_div]
  exact summable_weightSubset_rpow w hc hsum'

theorem summable_weightSubset_mul_pow_of_summable (w : ProductWeights) (hsum : Summable w.γ)
    {C : ℝ} (hC : 0 ≤ C) :
    Summable fun u : ActiveSubsets w ↦ weightSubset w u.1 * C ^ u.1.card := by
  have hprod : Summable fun u : Finset ℕ+ ↦ ∏ j ∈ u, (w.γ j * C) :=
    (summable_prod_of_summable_nonneg (fun j ↦ mul_nonneg (w.γ_nonneg j) hC)
      (hsum.mul_right C)).1
  have hact := hprod.comp_injective (Subtype.val_injective : Function.Injective (Subtype.val :
    ActiveSubsets w → Finset ℕ+))
  refine hact.congr fun u ↦ ?_
  rw [Function.comp_apply, Finset.prod_mul_distrib, ← weightSubset_def, Finset.prod_const]

theorem tendsto_prod_cofinite_zero {b : ℕ+ → ℝ} (hb : ∀ j : ℕ+, 0 ≤ b j)
    (htend : Tendsto b atTop (nhds 0)) :
    Tendsto (fun u : Finset ℕ+ ↦ ∏ j ∈ u, b j) cofinite (nhds 0) := by
  classical
  let prefixI (K : ℕ+) : Finset ℕ+ :=
    (Finset.range (K : ℕ)).image fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
  have hmem_prefixI : ∀ (K j : ℕ+), j ≤ K → j ∈ prefixI K := fun K j hle ↦ by
    refine Finset.mem_image.mpr ⟨(j : ℕ) - 1, Finset.mem_range.mpr ?_, ?_⟩
    · have hj1 : 1 ≤ (j : ℕ) := j.pos
      have hle' : (j : ℕ) ≤ (K : ℕ) := hle
      omega
    · apply Subtype.ext
      have hj1 : 1 ≤ (j : ℕ) := j.pos
      change (j : ℕ) - 1 + 1 = (j : ℕ)
      omega
  have hmem_prefixI_iff : ∀ (K j : ℕ+), j ∈ prefixI K → j ≤ K := fun K j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨k, hk, hjk⟩
    have hk' : k < (K : ℕ) := Finset.mem_range.mp hk
    change (j : ℕ) ≤ (K : ℕ)
    rw [← hjk]
    change k + 1 ≤ (K : ℕ)
    omega
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev1 : ∀ᶠ j : ℕ+ in atTop, b j ≤ 1 := by
    filter_upwards [Metric.tendsto_nhds.mp htend 1 zero_lt_one] with j hj
    rw [Real.dist_eq, sub_zero] at hj
    exact (abs_lt.mp hj).2.le
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp hev1
  let M₀ : ℝ := ∏ j ∈ prefixI J, max (b j) 1
  have hM₀_ge_one : 1 ≤ M₀ := Finset.one_le_prod₀ fun j _ ↦ le_max_right (b j) 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one hM₀_ge_one
  have hbound : ∀ v : Finset ℕ+, ∏ j ∈ v, b j ≤ M₀ := fun v ↦ by
    have hpart : ∏ j ∈ v, b j =
        (∏ j ∈ v.filter (· ≤ J), b j) * (∏ j ∈ v.filter (fun j ↦ ¬ j ≤ J), b j) :=
      (Finset.prod_filter_mul_prod_filter_not v (· ≤ J) b).symm
    have hleft : ∏ j ∈ v.filter (· ≤ J), b j ≤ M₀ := by
      calc
        ∏ j ∈ v.filter (· ≤ J), b j
          ≤ ∏ j ∈ v.filter (· ≤ J), max (b j) 1 :=
            Finset.prod_le_prod₀ (fun j _ ↦ hb j) fun j _ ↦ le_max_left _ _
        _ ≤ ∏ j ∈ prefixI J, max (b j) 1 :=
            Finset.prod_le_prod_of_subset_of_one_le₀
              (fun j hj ↦ hmem_prefixI J j (Finset.mem_filter.mp hj).2)
              (fun j _ ↦ zero_le_one.trans (le_max_right _ _))
              (fun j _ _ ↦ le_max_right _ _)
    have hright : ∏ j ∈ v.filter (fun j ↦ ¬ j ≤ J), b j ≤ 1 := by
      refine Finset.prod_le_one₀ (fun j _ ↦ hb j) fun j hj ↦ ?_
      exact hJ j (not_le.mp (Finset.mem_filter.mp hj).2).le
    rw [hpart]
    exact (mul_le_mul_of_nonneg_left hright
      (Finset.prod_nonneg fun j _ ↦ hb j)).trans (by simpa using hleft)
  have hev_eps : ∀ᶠ j : ℕ+ in atTop, b j < ε / (2 * M₀) := by
    filter_upwards [Metric.tendsto_nhds.mp htend (ε / (2 * M₀)) (by positivity)] with j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hb j)] at hj
    exact hj
  obtain ⟨J', hJ'⟩ := Filter.eventually_atTop.mp hev_eps
  let S : Finset (Finset ℕ+) := (prefixI J').powerset
  refine Filter.mem_cofinite.mpr ((S.finite_toSet).subset fun u hu ↦ ?_)
  by_contra huS
  have hnot_sub : ¬ u ⊆ prefixI J' := fun hsub ↦
    huS (Finset.mem_coe.mpr (Finset.mem_powerset.mpr hsub))
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨m, hm_u, hm_not⟩ := hnot_sub
  have hm_gt : J' < m := lt_of_not_ge fun hle ↦ hm_not (hmem_prefixI J' m hle)
  have hprod_lt : ∏ j ∈ u, b j < ε := by
    rw [← Finset.mul_prod_erase u b hm_u]
    have hm_lt : b m < ε / (2 * M₀) := hJ' m hm_gt.le
    have her_le : ∏ j ∈ u.erase m, b j ≤ M₀ := hbound (u.erase m)
    calc
      b m * ∏ j ∈ u.erase m, b j
        ≤ b m * M₀ := mul_le_mul_of_nonneg_left her_le (hb m)
      _ < (ε / (2 * M₀)) * M₀ := mul_lt_mul_of_pos_right hm_lt hM₀_pos
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  have hprod_nn : 0 ≤ ∏ j ∈ u, b j := Finset.prod_nonneg fun j _ ↦ hb j
  have hdist : dist (∏ j ∈ u, b j) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hprod_nn]
    exact hprod_lt
  exact hu hdist

theorem tendsto_weightSubset_rpow_mul_cofinite (w : ProductWeights)
    (htend : Tendsto w.γ atTop (nhds 0)) {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    Tendsto (fun u : ActiveSubsets w ↦ (weightSubset w u.1) ^ r * a ^ u.1.card)
      cofinite (nhds 0) := by
  let b : ℕ+ → ℝ := fun j ↦ (w.γ j) ^ r * a
  have hb_nn : ∀ j : ℕ+, 0 ≤ b j := fun j ↦ mul_nonneg (Real.rpow_nonneg (w.γ_nonneg j) r) ha
  have hb_tend : Tendsto b atTop (nhds 0) := by
    have hpow : Tendsto (fun j : ℕ+ ↦ (w.γ j) ^ r) atTop (nhds (0 ^ r)) :=
      (Real.continuous_rpow_const hr.le).continuousAt.tendsto.comp htend
    rw [Real.zero_rpow hr.ne'] at hpow
    simpa only [b, zero_mul] using hpow.mul_const a
  have hfin := (tendsto_prod_cofinite_zero hb_nn hb_tend).comp
    ((Subtype.val_injective (p := fun u : Finset ℕ+ ↦ 0 < weightSubset w u)).tendsto_cofinite)
  refine hfin.congr fun u ↦ ?_
  rw [Function.comp_apply, Finset.prod_mul_distrib, Finset.prod_const,
    ← finset_prod_rpow_of_nonneg u.1 (fun j _ ↦ w.γ_nonneg j) r, ← weightSubset_def]

theorem bddAbove_weightSubset_rpow_mul (w : ProductWeights)
    (htend : Tendsto w.γ atTop (nhds 0)) {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    BddAbove (Set.range fun u : ActiveSubsets w ↦ (weightSubset w u.1) ^ r * a ^ u.1.card) := by
  have h := tendsto_weightSubset_rpow_mul_cofinite w htend hr ha
  have hev : ∀ᶠ u : ActiveSubsets w in cofinite,
      (weightSubset w u.1) ^ r * a ^ u.1.card < 1 := by
    filter_upwards [Metric.tendsto_nhds.mp h 1 zero_lt_one] with u hu
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
      (Real.rpow_nonneg (weightSubset_nonneg w u.1) r) (pow_nonneg ha _))] at hu
    exact hu
  have hfin : {u : ActiveSubsets w | ¬ (weightSubset w u.1) ^ r * a ^ u.1.card < 1}.Finite :=
    Filter.mem_cofinite.mp hev
  let S : Finset (ActiveSubsets w) := hfin.toFinset
  refine ⟨1 + ∑ u ∈ S, (weightSubset w u.1) ^ r * a ^ u.1.card, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hnn : ∀ v : ActiveSubsets w, 0 ≤ (weightSubset w v.1) ^ r * a ^ v.1.card := fun v ↦
    mul_nonneg (Real.rpow_nonneg (weightSubset_nonneg w v.1) r) (pow_nonneg ha _)
  by_cases hu : u ∈ S
  · have hle := Finset.single_le_sum (fun v _ ↦ hnn v) hu
    linarith
  · have hu_lt : (weightSubset w u.1) ^ r * a ^ u.1.card < 1 := by
      by_contra hnot
      exact hu (hfin.mem_toFinset.mpr hnot)
    have hs_nn : 0 ≤ ∑ v ∈ S, (weightSubset w v.1) ^ r * a ^ v.1.card :=
      Finset.sum_nonneg fun v _ ↦ hnn v
    linarith

theorem tendsto_zero_of_pos_lowerDecayRate (w : ProductWeights)
    (hpos : 0 < lowerDecayRate w.γ) : Tendsto w.γ atTop (nhds 0) := by
  obtain ⟨a, ha_pos, ha_lt⟩ := exists_between hpos
  have ha_ne_top : a ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le ha_lt le_top)
  let r : ℝ := a.toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos ha_pos.ne' ha_ne_top
  have hlt : ENNReal.ofReal r < lowerDecayRate w.γ := by
    rwa [ENNReal.ofReal_toReal ha_ne_top]
  have hsum := summable_rpow_inv_of_lt_lowerDecayRate w.γ_nonneg hr_pos hlt
  have htend_rpow : Tendsto (fun j : ℕ+ ↦ w.γ j ^ (1 / r)) atTop (nhds 0) := by
    let φ : ℕ ≃ ℕ+ := Equiv.pnatEquivNat.symm
    have htend_idx : Tendsto (fun n : ℕ+ ↦ (n : ℕ) - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦
        ⟨⟨b + 1, Nat.succ_pos b⟩, fun n hn ↦ by have hn' : b + 1 ≤ (n : ℕ) := hn; omega⟩
    convert (φ.summable_iff.mpr hsum).tendsto_atTop_zero.comp htend_idx using 1
    ext n
    dsimp only [Function.comp_apply, φ]
    congr 2
    apply Subtype.ext
    have := n.pos
    change (n : ℕ) = ((n : ℕ) - 1) + 1
    omega
  have hpow := (Real.continuous_rpow_const hr_pos.le).continuousAt.tendsto.comp htend_rpow
  rw [Real.zero_rpow hr_pos.ne'] at hpow
  refine hpow.congr fun j ↦ ?_
  rw [Function.comp_apply, ← Real.rpow_mul (w.γ_nonneg j), one_div_mul_cancel hr_pos.ne',
    Real.rpow_one]

end ProductWeightTail

/-! ### Measurability and Full Measure of $\mathfrak{X}$ -/

section DomainXMeasure

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

theorem measurable_univKernel_diag (hk : IsUnivariateKernel ρ H₁) :
    Measurable (fun x : D ↦ univKernel H₁ x x) := by
  let e : ℕ ≃ ℕ+ := Equiv.pnatEquivNat.symm
  have hpart : ∀ n : ℕ, Measurable (fun x : D ↦ ∑ k ∈ Finset.range n, univEigfun hk (e k) x ^ 2) :=
    fun n ↦ Finset.measurable_sum _ fun k _ ↦ (hk.measurable_eval (univEigfun hk (e k))).pow_const 2
  refine measurable_of_tendsto_metrizable hpart (tendsto_pi_nhds.mpr fun x ↦ ?_)
  have hparseval : HasSum (fun j : ℕ+ ↦ univEigfun hk j x ^ 2) (univKernel H₁ x x) := by
    have h := (univEigfun hk).hasSum_inner_mul_inner (RKHS.kerFun H₁ x (1 : ℝ))
      (RKHS.kerFun H₁ x (1 : ℝ))
    have hk_norm : ⟪RKHS.kerFun H₁ x (1 : ℝ), RKHS.kerFun H₁ x (1 : ℝ)⟫ =
        univKernel H₁ x x := by
      rw [univKernel_def, scalarKernel_eq_inner]
    rw [hk_norm] at h
    refine h.congr_fun fun j ↦ ?_
    have hj : ⟪univEigfun hk j, RKHS.kerFun H₁ x (1 : ℝ)⟫ = univEigfun hk j x := by simp
    rw [real_inner_comm (univEigfun hk j), hj, sq]
  exact ((e.hasSum_iff).mpr hparseval).tendsto_sum_nat

theorem measurable_prodKernel_diag (hk : IsUnivariateKernel ρ H₁) (u : Finset ℕ+) :
    Measurable (fun x : u → D ↦ prodKernel H₁ u x x) := by
  have heq : (fun x : u → D ↦ prodKernel H₁ u x x) =
      fun x : u → D ↦ ∏ j : u, univKernel H₁ (x j) (x j) :=
    funext fun x ↦ prodKernel_def u x x
  rw [heq]
  exact Finset.measurable_prod Finset.univ fun j _ ↦
    (measurable_univKernel_diag hk).comp (measurable_pi_apply j)

omit [MeasurableSpace D] in
private lemma summable_domainX_of_tsum_ne_top {w : ProductWeights} {x : ℕ+ → D}
    (hne : (∑' u : ActiveSubsets w, ENNReal.ofReal
      (weightSubset w u.1 * prodKernel H₁ u.1 (u.1.restrict x) (u.1.restrict x))) ≠ ⊤) :
    Summable fun u : ActiveSubsets w ↦
      weightSubset w u.1 * prodKernel H₁ u.1 (u.1.restrict x) (u.1.restrict x) := by
  let g : ActiveSubsets w → ℝ := fun u ↦
    weightSubset w u.1 * prodKernel H₁ u.1 (u.1.restrict x) (u.1.restrict x)
  have hg_nn : ∀ u : ActiveSubsets w, 0 ≤ g u := fun u ↦
    mul_nonneg (weightSubset_nonneg w u.1) (prodKernel_diag_nonneg u.1 (u.1.restrict x))
  refine summable_of_sum_le hg_nn (c := (∑' u : ActiveSubsets w, ENNReal.ofReal (g u)).toReal)
    fun s ↦ ?_
  have hle_enn : ENNReal.ofReal (∑ u ∈ s, g u) ≤
      ENNReal.ofReal (∑' u : ActiveSubsets w, ENNReal.ofReal (g u)).toReal := by
    rw [ENNReal.ofReal_sum_of_nonneg fun u _ ↦ hg_nn u, ENNReal.ofReal_toReal hne]
    exact sum_le_tsum s
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle_enn

theorem measurableSet_domainXSet (hk : IsUnivariateKernel ρ H₁) (w : ProductWeights) :
    MeasurableSet (DomainXSet H₁ w) := by
  let F : ActiveSubsets w → (ℕ+ → D) → ℝ≥0∞ := fun u x ↦
    ENNReal.ofReal (weightSubset w u.1 * prodKernel H₁ u.1 (u.1.restrict x) (u.1.restrict x))
  let G : (ℕ+ → D) → ℝ≥0∞ := fun x ↦ ∑' u : ActiveSubsets w, F u x
  have hF_meas : ∀ u : ActiveSubsets w, Measurable (F u) := fun u ↦
    (measurable_const.mul ((measurable_prodKernel_diag hk u.1).comp
      (measurable_finsetRestrict u.1))).ennreal_ofReal
  have hG_meas : Measurable G := by
    simp_rw [G, tsum_eq_iSup_sum]
    exact .iSup fun s ↦ s.measurable_fun_sum fun i _ ↦ hF_meas i
  have hset : DomainXSet H₁ w = G ⁻¹' ({⊤}ᶜ) := by
    ext x
    rw [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, domainXSet_def]
    let g : ActiveSubsets w → ℝ := fun u ↦
      weightSubset w u.1 * prodKernel H₁ u.1 (u.1.restrict x) (u.1.restrict x)
    have hg_nn : ∀ u : ActiveSubsets w, 0 ≤ g u := fun u ↦
      mul_nonneg (weightSubset_nonneg w u.1) (prodKernel_diag_nonneg u.1 (u.1.restrict x))
    refine ⟨fun hsum ↦ ?_, summable_domainX_of_tsum_ne_top⟩
    have htend : Tendsto (fun s : Finset (ActiveSubsets w) ↦ ∑ u ∈ s, F u x)
        atTop (nhds (ENNReal.ofReal (∑' u : ActiveSubsets w, g u))) := by
      have ht0 := (ENNReal.continuous_ofReal.tendsto (∑' u : ActiveSubsets w, g u)).comp
        hsum.hasSum
      refine ht0.congr fun s ↦ ?_
      change ENNReal.ofReal (∑ u ∈ s, g u) = ∑ u ∈ s, ENNReal.ofReal (g u)
      exact ENNReal.ofReal_sum_of_nonneg fun u _ ↦ hg_nn u
    rw [show G x = ENNReal.ofReal (∑' u : ActiveSubsets w, g u) from HasSum.tsum_eq htend]
    exact ENNReal.ofReal_ne_top
  rw [hset]
  exact (measurableSet_singleton ⊤).compl.preimage hG_meas

theorem lintegral_domainX_tsum [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (w : ProductWeights) :
    ∫⁻ x : ℕ+ → D,
        (∑' u : ActiveSubsets w, ENNReal.ofReal (weightSubset w u.1 *
          prodKernel H₁ u.1 (u.1.restrict x) (u.1.restrict x))) ∂(infMeasure ρ) =
      ∑' u : ActiveSubsets w,
        ENNReal.ofReal (weightSubset w u.1 * (∫ y : D, univKernel H₁ y y ∂ρ) ^ u.1.card) := by
  let F : ActiveSubsets w → (ℕ+ → D) → ℝ≥0∞ := fun u x ↦
    ENNReal.ofReal (weightSubset w u.1 * prodKernel H₁ u.1 (u.1.restrict x) (u.1.restrict x))
  have hF_meas : ∀ u : ActiveSubsets w, Measurable (F u) := fun u ↦
    (measurable_const.mul ((measurable_prodKernel_diag hk u.1).comp
      (measurable_finsetRestrict u.1))).ennreal_ofReal
  rw [lintegral_tsum fun u ↦ (hF_meas u).aemeasurable]
  refine tsum_congr fun u ↦ ?_
  let h : (u.1 → D) → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (weightSubset w u.1 * prodKernel H₁ u.1 z z)
  have hh_meas : Measurable h :=
    (measurable_const.mul (measurable_prodKernel_diag hk u.1)).ennreal_ofReal
  have hres : ∫⁻ x : ℕ+ → D, F u x ∂(infMeasure ρ) =
      ∫⁻ z : u.1 → D, h z ∂(prodMeasure ρ u.1) := by
    rw [infMeasure_def, prodMeasure_def]
    exact lintegral_restrict_infinitePi (fun _ : ℕ+ ↦ ρ) hh_meas
  rw [hres]
  have hint_pos : Integrable (fun z : u.1 → D ↦ weightSubset w u.1 * prodKernel H₁ u.1 z z)
      (prodMeasure ρ u.1) :=
    (integrable_prodKernel_diag hk u.1).const_mul (weightSubset w u.1)
  have hof : (∫⁻ z : u.1 → D, h z ∂(prodMeasure ρ u.1)) =
      ENNReal.ofReal (∫ z : u.1 → D, weightSubset w u.1 * prodKernel H₁ u.1 z z
        ∂(prodMeasure ρ u.1)) :=
    (ofReal_integral_eq_lintegral_ofReal hint_pos
      (Filter.Eventually.of_forall fun z ↦
        mul_nonneg (weightSubset_nonneg w u.1) (prodKernel_diag_nonneg u.1 z))).symm
  rw [hof, integral_const_mul]
  have hprod : ∫ z : u.1 → D, prodKernel H₁ u.1 z z ∂(prodMeasure ρ u.1) =
      (∫ y : D, univKernel H₁ y y ∂ρ) ^ u.1.card := by
    have heq : (fun z : u.1 → D ↦ prodKernel H₁ u.1 z z) =
        fun z : u.1 → D ↦ ∏ i : u.1, univKernel H₁ (z i) (z i) :=
      funext fun z ↦ prodKernel_def u.1 z z
    rw [heq, prodMeasure_def,
      integral_fintype_prod_eq_prod (fun (_ : u.1) y ↦ univKernel H₁ y y),
      Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  rw [hprod]

theorem infMeasure_domainX_eq_one_of_summable [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights}
    (hsum : Summable fun u : ActiveSubsets w ↦
      weightSubset w u.1 * (∫ y : D, univKernel H₁ y y ∂ρ) ^ u.1.card) :
    infMeasure ρ (DomainXSet H₁ w) = 1 := by
  let F : ActiveSubsets w → (ℕ+ → D) → ℝ≥0∞ := fun u x ↦
    ENNReal.ofReal (weightSubset w u.1 * prodKernel H₁ u.1 (u.1.restrict x) (u.1.restrict x))
  let G : (ℕ+ → D) → ℝ≥0∞ := fun x ↦ ∑' u : ActiveSubsets w, F u x
  have hF_meas : ∀ u : ActiveSubsets w, Measurable (F u) := fun u ↦
    (measurable_const.mul ((measurable_prodKernel_diag hk u.1).comp
      (measurable_finsetRestrict u.1))).ennreal_ofReal
  have hG_meas : Measurable G := by
    simp_rw [G, tsum_eq_iSup_sum]
    exact .iSup fun s ↦ s.measurable_fun_sum fun i _ ↦ hF_meas i
  have hlint_eq : ∫⁻ x : ℕ+ → D, G x ∂(infMeasure ρ) =
      ENNReal.ofReal (∑' u : ActiveSubsets w,
        weightSubset w u.1 * (∫ y : D, univKernel H₁ y y ∂ρ) ^ u.1.card) := by
    rw [lintegral_domainX_tsum hk w]
    have hnn : ∀ u : ActiveSubsets w,
        0 ≤ weightSubset w u.1 * (∫ y : D, univKernel H₁ y y ∂ρ) ^ u.1.card := fun u ↦
      mul_nonneg (weightSubset_nonneg w u.1)
        (pow_nonneg (integral_nonneg fun y ↦ by
          rw [univKernel_def]; exact scalarKernel_diag_nonneg (H := H₁) y) _)
    have htend : Tendsto (fun s : Finset (ActiveSubsets w) ↦
        ∑ u ∈ s, ENNReal.ofReal (weightSubset w u.1 *
          (∫ y : D, univKernel H₁ y y ∂ρ) ^ u.1.card))
        atTop (nhds (ENNReal.ofReal (∑' u : ActiveSubsets w,
          weightSubset w u.1 * (∫ y : D, univKernel H₁ y y ∂ρ) ^ u.1.card))) := by
      have ht0 := (ENNReal.continuous_ofReal.tendsto _).comp hsum.hasSum
      refine ht0.congr fun s ↦ ?_
      change ENNReal.ofReal (∑ u ∈ s, _) = ∑ u ∈ s, ENNReal.ofReal _
      exact ENNReal.ofReal_sum_of_nonneg fun u _ ↦ hnn u
    exact HasSum.tsum_eq htend
  have hlint_ne_top : ∫⁻ x : ℕ+ → D, G x ∂(infMeasure ρ) ≠ ∞ := by
    rw [hlint_eq]
    exact ENNReal.ofReal_ne_top
  have hae_lt : ∀ᵐ x : ℕ+ → D ∂(infMeasure ρ), G x < ∞ := ae_lt_top hG_meas hlint_ne_top
  have hae_mem : ∀ᵐ x : ℕ+ → D ∂(infMeasure ρ), x ∈ DomainXSet H₁ w := by
    filter_upwards [hae_lt] with x hx
    rw [domainXSet_def]
    exact summable_domainX_of_tsum_ne_top hx.ne
  have hcompl : infMeasure ρ (DomainXSet H₁ w)ᶜ = 0 := ae_iff.mp hae_mem
  exact (prob_compl_eq_zero_iff (measurableSet_domainXSet hk w)).mp hcompl

theorem infMeasure_domainX_eq_one [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hsum : Summable w.γ) :
    infMeasure ρ (DomainXSet H₁ w) = 1 :=
  infMeasure_domainX_eq_one_of_summable hk
    (summable_weightSubset_mul_pow_of_summable w hsum
      (integral_nonneg fun y ↦ by
        rw [univKernel_def]; exact scalarKernel_diag_nonneg (H := H₁) y))

theorem ae_mem_domainX [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hsum : Summable w.γ) :
    ∀ᵐ x : ℕ+ → D ∂(infMeasure ρ), x ∈ DomainXSet H₁ w := by
  rw [ae_iff]
  change infMeasure ρ (DomainXSet H₁ w)ᶜ = 0
  exact (prob_compl_eq_zero_iff (measurableSet_domainXSet hk w)).mpr
    (infMeasure_domainX_eq_one hk hsum)

theorem nonempty_domainX [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hsum : Summable w.γ) :
    Nonempty (DomainX H₁ w) := by
  have h1 : infMeasure ρ (DomainXSet H₁ w) = 1 := infMeasure_domainX_eq_one hk hsum
  have hne : (DomainXSet H₁ w).Nonempty := Set.nonempty_iff_ne_empty.mpr fun he ↦ by
    rw [he, measure_empty] at h1
    exact zero_ne_one h1
  exact ⟨⟨hne.some, hne.some_mem⟩⟩

theorem nonempty_domainX_of_one_lt_lowerDecayRate [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hgt : 1 < lowerDecayRate w.γ) :
    Nonempty (DomainX H₁ w) := by
  have hsum1 := summable_rpow_inv_of_lt_lowerDecayRate w.γ_nonneg zero_lt_one (by simpa using hgt)
  have hsum : Summable w.γ := hsum1.congr fun j ↦ by simp
  exact nonempty_domainX hk hsum

theorem measureRestrict_domainX_eq_infMeasure [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hsum : Summable w.γ) :
    (infMeasure ρ).restrict (DomainXSet H₁ w) = infMeasure ρ := by
  ext s hs
  rw [Measure.restrict_apply hs]
  have hsplit := measure_inter_add_sdiff (μ := infMeasure ρ) s (measurableSet_domainXSet hk w)
  have hdiff0 : infMeasure ρ (s \ DomainXSet H₁ w) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2)
      ((prob_compl_eq_zero_iff (measurableSet_domainXSet hk w)).mpr
        (infMeasure_domainX_eq_one hk hsum))
  rw [hdiff0, add_zero] at hsplit
  exact hsplit

end DomainXMeasure

/-! ### Assumption 2, ANOVA Zero Integrals on $H_{\boldsymbol{\gamma}}$, and Coordinate Lifts -/

section Assump2AndHelpers

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

/-- Assumption 2 (`eq:assump2`): $\lim_{\mathbf{u} \to \infty} \gamma_{\mathbf{u}}
\|S\|^{2|\mathbf{u}|} = 0$ along the cofinite filter on $\mathcal{U}_{\boldsymbol{\gamma}}$. -/
def IsAssump2 [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁) (w : ProductWeights) :
    Prop :=
  Tendsto (fun u : ActiveSubsets w ↦ weightSubset w u.1 * ‖univSolOp hk‖ ^ (2 * u.1.card))
    cofinite (nhds 0)

theorem isAssump2_def [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    (w : ProductWeights) :
    IsAssump2 hk w ↔
      Tendsto (fun u : ActiveSubsets w ↦ weightSubset w u.1 * ‖univSolOp hk‖ ^ (2 * u.1.card))
        cofinite (nhds 0) := by
  unfold IsAssump2; rfl

theorem isAssump2_of_tendsto_zero [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (htend : Tendsto w.γ atTop (nhds 0)) : IsAssump2 hk w := by
  rw [isAssump2_def]
  have h := tendsto_weightSubset_rpow_mul_cofinite w htend zero_lt_one
    (sq_nonneg ‖univSolOp hk‖)
  refine h.congr fun u ↦ ?_
  rw [Real.rpow_one, ← pow_mul]

theorem isAssump2_of_pos_lowerDecayRate [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hpos : 0 < lowerDecayRate w.γ) : IsAssump2 hk w :=
  isAssump2_of_tendsto_zero hk (tendsto_zero_of_pos_lowerDecayRate w hpos)

theorem IsAssump2.tendsto_weightSubset_eigval [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hw : IsAssump2 hk w) :
    Tendsto (fun u : ActiveSubsets w ↦ weightSubset w u.1 * univEigval hk 1 ^ u.1.card)
      cofinite (nhds 0) := by
  have hle : ∀ u : ActiveSubsets w,
      0 ≤ weightSubset w u.1 * univEigval hk 1 ^ u.1.card ∧
        weightSubset w u.1 * univEigval hk 1 ^ u.1.card ≤
          weightSubset w u.1 * ‖univSolOp hk‖ ^ (2 * u.1.card) := fun u ↦ by
    have h1 : univEigval hk 1 ≤ ‖univSolOp hk‖ ^ 2 := by
      rw [← opNorm_univKerSolOp_sq hk]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_univKerSolOp_le_univSolOp hk) 2
    refine ⟨mul_nonneg (weightSubset_nonneg w u.1) (pow_nonneg (univEigval_pos hk 1).le _),
      mul_le_mul_of_nonneg_left ?_ (weightSubset_nonneg w u.1)⟩
    rw [pow_mul]
    exact pow_le_pow_left₀ (univEigval_pos hk 1).le h1 _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw
    (fun u ↦ (hle u).1) (fun u ↦ (hle u).2)

theorem IsAssump2.bddAbove_weightSubset_eigval [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hw : IsAssump2 hk w) :
    BddAbove (Set.range fun u : ActiveSubsets w ↦
      weightSubset w u.1 * univEigval hk 1 ^ u.1.card) := by
  have h := hw.tendsto_weightSubset_eigval hk
  have hev : ∀ᶠ u : ActiveSubsets w in cofinite,
      weightSubset w u.1 * univEigval hk 1 ^ u.1.card < 1 := by
    filter_upwards [Metric.tendsto_nhds.mp h 1 zero_lt_one] with u hu
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (weightSubset_nonneg w u.1)
      (pow_nonneg (univEigval_pos hk 1).le _))] at hu
    exact hu
  have hfin : {u : ActiveSubsets w |
      ¬ weightSubset w u.1 * univEigval hk 1 ^ u.1.card < 1}.Finite :=
    Filter.mem_cofinite.mp hev
  let S : Finset (ActiveSubsets w) := hfin.toFinset
  refine ⟨1 + ∑ u ∈ S, weightSubset w u.1 * univEigval hk 1 ^ u.1.card, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hnn : ∀ v : ActiveSubsets w, 0 ≤ weightSubset w v.1 * univEigval hk 1 ^ v.1.card :=
    fun v ↦ mul_nonneg (weightSubset_nonneg w v.1) (pow_nonneg (univEigval_pos hk 1).le _)
  by_cases hu : u ∈ S
  · have hle := Finset.single_le_sum (fun v _ ↦ hnn v) hu
    linarith
  · have hu_lt : weightSubset w u.1 * univEigval hk 1 ^ u.1.card < 1 := by
      by_contra hnot
      exact hu (hfin.mem_toFinset.mpr hnot)
    have hs_nn : 0 ≤ ∑ v ∈ S, weightSubset w v.1 * univEigval hk 1 ^ v.1.card :=
      Finset.sum_nonneg fun v _ ↦ hnn v
    linarith

/-- Remark `re:ANOVA` (2) on $H_{\boldsymbol{\gamma}}$: for an ANOVA kernel, every component
$f_{\mathbf{u}} \in H_{\mathbf{u}}$ integrates to zero along any active coordinate
$j \in \mathbf{u}$. -/
theorem anova_comp_integral_zero [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (u : ActiveSubsets w) (j : u.1) (f : WeightedRKHS H₁ w) (x : ℕ+ → D) :
    ∫ y : D, compProj u f (u.1.restrict (Function.update x j.1 y)) ∂ρ = 0 := by
  have heq : (fun y : D ↦ compProj u f (u.1.restrict (Function.update x j.1 y))) =
      fun y : D ↦ compProj u f (Function.update (u.1.restrict x) j y) := by
    ext y
    congr 1
    ext i
    by_cases hi : i = j
    · subst hi
      simp
    · have hne : i.1 ≠ j.1 := fun h ↦ hi (Subtype.ext h)
      simp [hi, hne]
  rw [heq]
  exact subspace_anova_integral_coord_eq_zero hk ha u.1 j (compProj u f) (u.1.restrict x)

theorem anova_comp_integral_coord_update_eq_zero [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (ha : IsAnovaKernel ρ H₁) {w : ProductWeights}
    (u : ActiveSubsets w) (j : u.1) (f : WeightedRKHS H₁ w) (x : u.1 → D) :
    ∫ y : D, compProj u f (Function.update x j y) ∂ρ = 0 :=
  subspace_anova_integral_coord_eq_zero hk ha u.1 j (compProj u f) x

omit [MeasurableSpace D] in
private lemma inner_singleton_kerFun (j : ℕ+) (x y : D) :
    ⟪RKHS.kerFun (SubspaceRKHS H₁ {j}) (fun _ : ({j} : Finset ℕ+) ↦ x) (1 : ℝ),
      RKHS.kerFun (SubspaceRKHS H₁ {j}) (fun _ : ({j} : Finset ℕ+) ↦ y) (1 : ℝ)⟫ =
      univKernel H₁ y x := by
  rw [← scalarKernel_eq_inner, scalarKernel_subspaceRKHS, prodKernel_def]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_singleton, pow_one]

omit [MeasurableSpace D] in
private lemma singleton_norm_linearCombination_eq (j : ℕ+) (c : D →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ
        (fun x : D ↦ RKHS.kerFun (SubspaceRKHS H₁ {j}) (fun _ : ({j} : Finset ℕ+) ↦ x) (1 : ℝ))
        c‖ =
      ‖Finsupp.linearCombination ℝ (fun x : D ↦ RKHS.kerFun H₁ x (1 : ℝ)) c‖ := by
  refine c.norm_linearCombination_eq_of_inner_eq fun x y ↦ ?_
  rw [inner_singleton_kerFun, univKernel_def, scalarKernel_eq_inner]

omit [MeasurableSpace D] in
private lemma kerFun_univ_dense :
    DenseRange (Finsupp.linearCombination ℝ (fun x : D ↦ RKHS.kerFun H₁ x (1 : ℝ))) := by
  change Dense (Set.range (Finsupp.linearCombination ℝ (fun x : D ↦ RKHS.kerFun H₁ x (1 : ℝ))))
  rw [← LinearMap.coe_range, Finsupp.range_linearCombination]
  refine Submodule.dense_iff_topologicalClosure_eq_top.mpr ?_
  rw [eq_top_iff, ← RKHS.kerFun_dense (𝕜 := ℝ) (H := H₁) (X := D) (V := ℝ)]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨x, v, rfl⟩
  have hv : RKHS.kerFun H₁ x v = v • RKHS.kerFun H₁ x (1 : ℝ) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hv]
  exact Submodule.smul_mem _ v (Submodule.subset_span (Set.mem_range_self x))

omit [MeasurableSpace D] in
private def singletonSubspaceIsometry (j : ℕ+) : H₁ →ₗᵢ[ℝ] SubspaceRKHS H₁ {j} :=
  LinearIsometry.mk
    ((Finsupp.linearCombination ℝ
        (fun x : D ↦ RKHS.kerFun (SubspaceRKHS H₁ {j})
          (fun _ : ({j} : Finset ℕ+) ↦ x) (1 : ℝ))).extendOfNorm
      (Finsupp.linearCombination ℝ (fun x : D ↦ RKHS.kerFun H₁ x (1 : ℝ)))).toLinearMap
    fun f ↦ by
      let canonical := Finsupp.linearCombination ℝ (fun x : D ↦ RKHS.kerFun H₁ x (1 : ℝ))
      let target := Finsupp.linearCombination ℝ
        (fun x : D ↦ RKHS.kerFun (SubspaceRKHS H₁ {j})
          (fun _ : ({j} : Finset ℕ+) ↦ x) (1 : ℝ))
      have hdense : DenseRange canonical := kerFun_univ_dense
      have hbound : ∃ C, ∀ g, ‖target g‖ ≤ C * ‖canonical g‖ :=
        ⟨1, fun g ↦ by rw [one_mul]; exact (singleton_norm_linearCombination_eq j g).le⟩
      refine hdense.induction_on f
        (isClosed_eq (target.extendOfNorm canonical).continuous.norm continuous_norm) ?_
      intro c
      exact calc
        ‖target.extendOfNorm canonical (canonical c)‖ = ‖target c‖ :=
          congrArg norm (LinearMap.extendOfNorm_eq hdense hbound c)
        _ = ‖canonical c‖ := singleton_norm_linearCombination_eq j c

omit [MeasurableSpace D] in
private lemma singletonSubspaceIsometry_kerFun (j : ℕ+) (x : D) :
    singletonSubspaceIsometry j (RKHS.kerFun H₁ x (1 : ℝ)) =
      RKHS.kerFun (SubspaceRKHS H₁ {j}) (fun _ : ({j} : Finset ℕ+) ↦ x) (1 : ℝ) := by
  let canonical := Finsupp.linearCombination ℝ (fun y : D ↦ RKHS.kerFun H₁ y (1 : ℝ))
  let target := Finsupp.linearCombination ℝ
    (fun y : D ↦ RKHS.kerFun (SubspaceRKHS H₁ {j})
      (fun _ : ({j} : Finset ℕ+) ↦ y) (1 : ℝ))
  have hdense : DenseRange canonical := kerFun_univ_dense
  have hbound : ∃ C, ∀ g, ‖target g‖ ≤ C * ‖canonical g‖ :=
    ⟨1, fun g ↦ by rw [one_mul]; exact (singleton_norm_linearCombination_eq j g).le⟩
  have happ := LinearMap.extendOfNorm_eq hdense hbound (Finsupp.single x 1)
  change (target.extendOfNorm canonical) (RKHS.kerFun H₁ x (1 : ℝ)) = _
  simpa only [canonical, target, Finsupp.linearCombination_single, one_smul] using happ

omit [MeasurableSpace D] in
private lemma singletonSubspaceIsometry_surjective (j : ℕ+) :
    Function.Surjective (singletonSubspaceIsometry (H₁ := H₁) j) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← RKHS.kerFun_dense (𝕜 := ℝ) (H := SubspaceRKHS H₁ {j})
    (X := ({j} : Finset ℕ+) → D) (V := ℝ)]
  apply Submodule.topologicalClosure_minimal
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, v, rfl⟩
    have hx_eq : x = fun _ : ({j} : Finset ℕ+) ↦ x ⟨j, Finset.mem_singleton_self j⟩ := by
      ext i
      congr 1
      exact Subtype.ext (Finset.mem_singleton.mp i.2)
    have hv : RKHS.kerFun (SubspaceRKHS H₁ {j}) x v =
        v • RKHS.kerFun (SubspaceRKHS H₁ {j})
          (fun _ : ({j} : Finset ℕ+) ↦ x ⟨j, Finset.mem_singleton_self j⟩) (1 : ℝ) := by
      rw [← hx_eq, ← map_smul, smul_eq_mul, mul_one]
    rw [hv]
    exact Submodule.smul_mem _ v
      ⟨RKHS.kerFun H₁ (x ⟨j, Finset.mem_singleton_self j⟩) (1 : ℝ),
        singletonSubspaceIsometry_kerFun j (x ⟨j, Finset.mem_singleton_self j⟩)⟩
  · exact (singletonSubspaceIsometry (H₁ := H₁) j).isometry.isClosedEmbedding.isClosed_range

variable (H₁) in
omit [MeasurableSpace D] in
/-- Canonical isometric isomorphism $H(k) \simeq H_{\{j\}}$ mapping $h(x)$ to $h(x_j)$. -/
def singletonSubspaceEquiv (j : ℕ+) : H₁ ≃ₗᵢ[ℝ] SubspaceRKHS H₁ {j} :=
  LinearIsometryEquiv.ofSurjective (singletonSubspaceIsometry j)
    (singletonSubspaceIsometry_surjective j)

omit [MeasurableSpace D] in
theorem singletonSubspaceEquiv_apply (j : ℕ+) (h : H₁) (x : ({j} : Finset ℕ+) → D) :
    singletonSubspaceEquiv H₁ j h x = h (x ⟨j, Finset.mem_singleton_self j⟩) := by
  have hx_eq : x = fun _ : ({j} : Finset ℕ+) ↦ x ⟨j, Finset.mem_singleton_self j⟩ := by
    ext i
    congr 1
    exact Subtype.ext (Finset.mem_singleton.mp i.2)
  have hev : singletonSubspaceEquiv H₁ j h x =
      ⟪singletonSubspaceEquiv H₁ j h,
        RKHS.kerFun (SubspaceRKHS H₁ {j})
          (fun _ : ({j} : Finset ℕ+) ↦ x ⟨j, Finset.mem_singleton_self j⟩) (1 : ℝ)⟫ := by
    nth_rw 1 [hx_eq]
    simp
  rw [hev, ← singletonSubspaceIsometry_kerFun j (x ⟨j, Finset.mem_singleton_self j⟩)]
  have heq : singletonSubspaceIsometry j (RKHS.kerFun H₁ (x ⟨j, Finset.mem_singleton_self j⟩) 1) =
      singletonSubspaceEquiv H₁ j (RKHS.kerFun H₁ (x ⟨j, Finset.mem_singleton_self j⟩) 1) := rfl
  rw [heq, (singletonSubspaceEquiv H₁ j).inner_map_map]
  simp

theorem integral_infLiftL2 [IsProbabilityMeasure ρ] (u : Finset ℕ+)
    (g : Lp ℝ 2 (prodMeasure ρ u)) :
    ∫ x : ℕ+ → D, infLiftL2 ρ u g x ∂(infMeasure ρ) =
      ∫ y : u → D, g y ∂(prodMeasure ρ u) := by
  let oneInf : Lp ℝ 2 (infMeasure ρ) :=
    (memLp_const (p := 2) (μ := infMeasure ρ) (1 : ℝ)).toLp (fun _ : ℕ+ → D ↦ (1 : ℝ))
  let oneProd : Lp ℝ 2 (prodMeasure ρ u) :=
    (memLp_const (p := 2) (μ := prodMeasure ρ u) (1 : ℝ)).toLp (fun _ : u → D ↦ (1 : ℝ))
  have h1_inf : infLiftL2 ρ u oneProd = oneInf := by
    refine Lp.ext ?_
    have hae1 := infLiftL2_ae_eq ρ u oneProd
    have hae2 := (measurePreserving_finsetRestrict ρ u).quasiMeasurePreserving.ae
      ((memLp_const (p := 2) (μ := prodMeasure ρ u) (1 : ℝ)).coeFn_toLp)
    have hae3 := (memLp_const (p := 2) (μ := infMeasure ρ) (1 : ℝ)).coeFn_toLp
    filter_upwards [hae1, hae2, hae3] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
  have hinner : ⟪infLiftL2 ρ u g, oneInf⟫ = ⟪g, oneProd⟫ := by
    rw [← h1_inf, (infLiftL2 ρ u).inner_map_map]
  have hlhs : ⟪infLiftL2 ρ u g, oneInf⟫ = ∫ x : ℕ+ → D, infLiftL2 ρ u g x ∂(infMeasure ρ) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (p := 2) (μ := infMeasure ρ) (1 : ℝ)).coeFn_toLp] with x hx
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hx, one_mul]
  have hrhs : ⟪g, oneProd⟫ = ∫ y : u → D, g y ∂(prodMeasure ρ u) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (p := 2) (μ := prodMeasure ρ u) (1 : ℝ)).coeFn_toLp] with y hy
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hy, one_mul]
  rw [← hlhs, ← hrhs, hinner]

end Assump2AndHelpers

end Papers.arxiv_2301_13177
