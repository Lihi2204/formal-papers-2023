module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiushi Bu, Hua Liang, Xinyu Zhang, Jiahui
   Zou, "Improving tensor regression by optimal model averaging", arXiv:2311.13412 (v1),
   https://arxiv.org/abs/2311.13412v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13412.RegularityConditions

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Asymptotic Optimality of Tensor Regression Model Averaging (Theorem 1)

Formalizes the uniform Bregman and empirical-score perturbation bounds and proves Theorem 1 of
Bu, Liang, Zhang, and Zou (2023), *Improving tensor regression by optimal
model averaging* (`arXiv:2311.13412v1`): when all candidate models are misspecified so that
$n_k \xi_{n_k}^{-2} = o(1)$ (Conditions 1–6), the $J$-fold cross-validation weight vector
$\widehat{\mathbf{w}}_k \in \argmin_{\mathbf{w} \in \mathcal{W}} \mathrm{CV}_J(\mathbf{w})$
achieves asymptotic optimality in Kullback–Leibler loss:
$$\frac{\mathrm{KL}(\widehat{\mathbf{w}}_k)}{\inf_{\mathbf{w} \in \mathcal{W}}
  \mathrm{KL}(\mathbf{w})} \xrightarrow{P} 1 \quad \text{as } k \to \infty.$$

## Main declarations

* `exists_radius_bound_BSpace`: compactness and interior regularity of $\mathbb{B}$ yield a
  uniform Euclidean norm bound $M_{\mathbb{B}} > 0$ on $\mathbb{B}$ and a uniform interior margin
  $\delta > 0$ around $\mathcal{B}_0$ and every $\mathcal{B}^*_{(s)}$.
* `bregman_tensor_diff_le`: two-term quadratic-plus-bilinear upper bound on the KL discrepancy
  between any two tensors $\mathcal{B}_1, \mathcal{B}_2 \in \mathbb{B}$ under Conditions 4–5.
* `klLoss_le_of_isMinOn_cvCriterion`: deterministic optimality inequality bounding
  $\mathrm{KL}(\widehat{\mathbf{w}})$ against $\mathrm{KL}(\mathbf{w})$ for every
  $\mathbf{w} \in \mathcal{W}$ via the CV plug-in remainder and fold-wise empirical score norms.
* `isBigOInProbability_norm_fold_score_sum`: $O_p(n_k^{1/2})$ concentration of each fold-$j$
  score vector $\sum_{i=1}^{n_0(k)} \epsilon_{k, (j, i)} \mathrm{vec}(\mathcal{X}_{k, (j, i)})$.
* `asymptoticOptimality_trma`: **Theorem 1** establishing that under Conditions
  1–6 and uncorrelated bounded-variance response errors,
  $\mathrm{KL}(\widehat{\mathbf{w}}_k) / \inf_{\mathbf{w} \in \mathcal{W}} \mathrm{KL}(\mathbf{w})
  \to 1$ in probability as $k \to \infty$.

## Source correspondence

* Section 3.1 (`Asymptotic optimality`, Theorem 1):
  `exists_radius_bound_BSpace`, `bregman_tensor_diff_le`, `klLoss_le_of_isMinOn_cvCriterion`,
  `isBigOInProbability_norm_fold_score_sum`, `asymptoticOptimality_trma`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix InnerProductSpace

namespace Papers.arxiv_2311_13412

/-! ### 1. Compactness Diameter and Interior Margin of $\mathbb{B}$ -/

section GeometryBounds

/-- Compactness of `cfg.BSpace` together with `Condition1` yields a uniform Euclidean norm
bound `M_B > 0` on `cfg.BSpace` and an interior margin `δ > 0` around `cfg.B0` and every
quasi-true tensor `kruskalTensor (B_star_fac s)`. -/
theorem exists_radius_bound_BSpace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {cfg : AsymptoticTRMASetup}
    {B_star_fac : ∀ s : Fin cfg.S, (d : Fin cfg.D) → Matrix (Fin (cfg.p d)) (Fin (cfg.R s)) ℝ}
    {B_hat_fac : ℕ → ∀ s : Fin cfg.S,
      Ω → (d : Fin cfg.D) → Matrix (Fin (cfg.p d)) (Fin (cfg.R s)) ℝ}
    {B_cv_fac : ℕ → Fin cfg.J → ∀ s : Fin cfg.S,
      Ω → (d : Fin cfg.D) → Matrix (Fin (cfg.p d)) (Fin (cfg.R s)) ℝ}
    (hc1 : Condition1 P cfg B_star_fac B_hat_fac B_cv_fac) :
    ∃ (M_B δ : ℝ), 0 < M_B ∧ 0 < δ ∧
      (∀ B ∈ cfg.BSpace, ‖vecEuclideanEquiv cfg.p B‖ ≤ M_B) ∧
      (∀ B : ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ,
        ‖vecEuclideanEquiv cfg.p (B - cfg.B0)‖ ≤ δ → B ∈ cfg.BSpace) ∧
      (∀ (s : Fin cfg.S) (B : ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ),
        ‖vecEuclideanEquiv cfg.p (B - kruskalTensor (B_star_fac s))‖ ≤ δ → B ∈ cfg.BSpace) := by
  let e := LinearEquiv.ofBijective (vecEuclideanEquiv cfg.p)
    ⟨by
      intro B₁ B₂ h
      ext idx
      have hq := congr_arg (fun v ↦ v.ofLp (Matrix.colMajorEquiv cfg.p idx)) h
      simpa using hq,
     by
      intro v
      refine ⟨(Matrix.colMajorVecEquiv ℝ cfg.p).symm v.ofLp, ?_⟩
      ext q
      simp⟩
  have he_cont : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have he_symm_cont : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  have himg_compact : IsCompact (e '' cfg.BSpace) := cfg.hBSpace_compact.image he_cont
  obtain ⟨R₀, hR₀⟩ := himg_compact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ _)
  have hint_open : IsOpen (e.symm ⁻¹' interior cfg.BSpace) :=
    isOpen_interior.preimage he_symm_cont
  have hB0_mem : e cfg.B0 ∈ e.symm ⁻¹' interior cfg.BSpace := by
    simp [e, hc1.hB0_int]
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.isOpen_iff.mp hint_open (e cfg.B0) hB0_mem
  have hS_nonempty : (Finset.univ : Finset (Fin cfg.S)).Nonempty :=
    ⟨⟨0, cfg.hS⟩, Finset.mem_univ _⟩
  have hstar_ball : ∀ s : Fin cfg.S, ∃ δs : ℝ, 0 < δs ∧
      Metric.ball (e (kruskalTensor (B_star_fac s))) δs ⊆ e.symm ⁻¹' interior cfg.BSpace := by
    intro s
    have hmem : e (kruskalTensor (B_star_fac s)) ∈ e.symm ⁻¹' interior cfg.BSpace := by
      simp [e, hc1.hBstar_int s]
    exact Metric.isOpen_iff.mp hint_open _ hmem
  choose δs hδs_pos hδs_ball using hstar_ball
  let δstar : ℝ := (Finset.univ : Finset (Fin cfg.S)).inf' hS_nonempty δs
  have hδstar_pos : 0 < δstar := (Finset.lt_inf'_iff hS_nonempty).mpr fun s _ ↦ hδs_pos s
  let δ : ℝ := min (δ₀ / 2) (δstar / 2)
  refine ⟨max R₀ 1, δ, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro B hB
    have hmem := hR₀ (Set.mem_image_of_mem e hB)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left _ _)
  · intro B hB
    have hdist : dist (e B) (e cfg.B0) < δ₀ := by
      rw [dist_eq_norm, ← map_sub]
      have h1 : ‖e (B - cfg.B0)‖ ≤ δ := hB
      have h2 : δ ≤ δ₀ / 2 := min_le_left _ _
      linarith
    have hmem := hδ₀_ball hdist
    simp only [Set.mem_preimage, LinearEquiv.symm_apply_apply] at hmem
    exact interior_subset hmem
  · intro s B hB
    have hdist : dist (e B) (e (kruskalTensor (B_star_fac s))) < δs s := by
      rw [dist_eq_norm, ← map_sub]
      have h1 : ‖e (B - kruskalTensor (B_star_fac s))‖ ≤ δ := hB
      have h2 : δ ≤ δstar / 2 := min_le_right _ _
      have h3 : δstar ≤ δs s := Finset.inf'_le δs (Finset.mem_univ s)
      linarith [hδs_pos s]
    have hmem := hδs_ball s hdist
    simp only [Set.mem_preimage, LinearEquiv.symm_apply_apply] at hmem
    exact interior_subset hmem

end GeometryBounds

/-! ### 2. Bregman Discrepancy, Score Inner Product, and CV Optimality Bounds -/

section PerturbationBounds

/-- Mean-value Lipschitz bound for `cfg.fam.canonicalMean` along segments in `cfg.BSpace` under
`Condition5`. -/
theorem abs_canonicalMean_sub_le {cfg : AsymptoticTRMASetup} (hc5 : Condition5 cfg)
    {B₁ B₂ : ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ}
    (hB₁ : B₁ ∈ cfg.BSpace) (hB₂ : B₂ ∈ cfg.BSpace)
    (k : ℕ) (i : Fin (cfg.n k)) :
    |cfg.fam.canonicalMean (Matrix.frobeniusInner B₂ (cfg.X k i)) -
        cfg.fam.canonicalMean (Matrix.frobeniusInner B₁ (cfg.X k i))| ≤
      hc5.c3 * |Matrix.frobeniusInner B₂ (cfg.X k i) - Matrix.frobeniusInner B₁ (cfg.X k i)| := by
  set θ₁ := Matrix.frobeniusInner B₁ (cfg.X k i)
  set θ₂ := Matrix.frobeniusInner B₂ (cfg.X k i)
  rcases eq_or_ne θ₂ θ₁ with heq | hne
  · simp [heq]
  have hseg : ∀ t ∈ Set.uIcc θ₁ θ₂, ∃ B : ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ,
      B ∈ cfg.BSpace ∧ Matrix.frobeniusInner B (cfg.X k i) = t := by
    intro t ht
    let α : ℝ := (t - θ₁) / (θ₂ - θ₁)
    have hα0 : 0 ≤ α := by
      rcases lt_or_gt_of_ne hne with hgt | hlt
      · rw [Set.uIcc_of_ge hgt.le] at ht
        exact div_nonneg_of_nonpos (sub_nonpos.mpr ht.2) (sub_nonpos.mpr hgt.le)
      · rw [Set.uIcc_of_le hlt.le] at ht
        exact div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hlt.le)
    have hα1 : α ≤ 1 := by
      rcases lt_or_gt_of_ne hne with hgt | hlt
      · rw [Set.uIcc_of_ge hgt.le] at ht
        rw [div_le_iff_of_neg (sub_neg.mpr hgt)]
        linarith [ht.1]
      · rw [Set.uIcc_of_le hlt.le] at ht
        exact (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right ht.2 _)
    refine ⟨(1 - α) • B₁ + α • B₂, cfg.hBSpace_convex hB₁ hB₂ (sub_nonneg.mpr hα1) hα0
      (by ring), ?_⟩
    simp_rw [Matrix.frobeniusInner_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum_lin : ∑ idx, ((1 - α) * B₁ idx + α * B₂ idx) * cfg.X k i idx =
        (1 - α) * θ₁ + α * θ₂ := by
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Matrix.frobeniusInner_def, θ₁, θ₂]
    rw [hsum_lin]
    dsimp [α]
    field_simp [sub_ne_zero.mpr hne]
    ring
  have hd : ∀ t ∈ Set.uIcc θ₁ θ₂,
      HasDerivAt cfg.fam.canonicalMean (iteratedDeriv 2 cfg.fam.cumulantFn t) t := by
    intro t ht
    obtain ⟨B, hB, rfl⟩ := hseg t ht
    have h := cfg.fam.hasDerivAt_canonicalMean (hc5.hparam B hB k i)
    rw [cfg.fam.iteratedDeriv_two_cumulantFn_eq, h.deriv]
    exact h
  have hcont : ContinuousOn cfg.fam.canonicalMean (Set.uIcc θ₁ θ₂) := fun t ht ↦
    (hd t ht).continuousAt.continuousWithinAt
  have hmvt : ∃ ξ ∈ Set.uIcc θ₁ θ₂,
      iteratedDeriv 2 cfg.fam.cumulantFn ξ =
        (cfg.fam.canonicalMean θ₂ - cfg.fam.canonicalMean θ₁) / (θ₂ - θ₁) := by
    rcases lt_or_gt_of_ne hne with hgt | hlt
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope cfg.fam.canonicalMean
        (iteratedDeriv 2 cfg.fam.cumulantFn) hgt
        (by rwa [Set.uIcc_of_ge hgt.le] at hcont)
        (fun t ht ↦ hd t (Set.uIcc_of_ge hgt.le ▸ Set.Ioo_subset_Icc_self ht))
      refine ⟨ξ, ?_, ?_⟩
      · rw [Set.uIcc_of_ge hgt.le]; exact Set.Ioo_subset_Icc_self hξ
      · rw [hslope, ← neg_div_neg_eq, neg_sub, neg_sub]
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope cfg.fam.canonicalMean
        (iteratedDeriv 2 cfg.fam.cumulantFn) hlt
        (by rwa [Set.uIcc_of_le hlt.le] at hcont)
        (fun t ht ↦ hd t (Set.uIcc_of_le hlt.le ▸ Set.Ioo_subset_Icc_self ht))
      refine ⟨ξ, ?_, hslope⟩
      rw [Set.uIcc_of_le hlt.le]; exact Set.Ioo_subset_Icc_self hξ
  obtain ⟨ξ, hξ, hslope⟩ := hmvt
  obtain ⟨Bξ, hBξ, rfl⟩ := hseg ξ hξ
  have hdiff : cfg.fam.canonicalMean θ₂ - cfg.fam.canonicalMean θ₁ =
      iteratedDeriv 2 cfg.fam.cumulantFn (Matrix.frobeniusInner Bξ (cfg.X k i)) * (θ₂ - θ₁) := by
    have := (div_eq_iff (sub_ne_zero.mpr hne)).mp hslope.symm
    linarith
  rw [hdiff, abs_mul]
  have h2_nonneg : 0 ≤ iteratedDeriv 2 cfg.fam.cumulantFn (Matrix.frobeniusInner Bξ (cfg.X k i)) :=
    le_trans (by have := hc5.hc4; positivity) (hc5.hb2_ge Bξ hBξ k i)
  rw [abs_of_nonneg h2_nonneg]
  exact mul_le_mul_of_nonneg_right (hc5.hb2_le Bξ hBξ k i) (abs_nonneg _)

private lemma sum_abs_bregman_tensor_diff_le {cfg : AsymptoticTRMASetup}
    (hc4 : Condition4 cfg) (hc5 : Condition5 cfg)
    (hB0 : cfg.B0 ∈ cfg.BSpace)
    {B₁ B₂ : ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ}
    (hB₁ : B₁ ∈ cfg.BSpace) (hB₂ : B₂ ∈ cfg.BSpace)
    {k : ℕ} (hk : hc4.K4 ≤ k) :
    (2 * cfg.fam.phi⁻¹) * ∑ i : Fin (cfg.n k),
      |(cfg.fam.cumulantFn (Matrix.frobeniusInner B₂ (cfg.X k i)) -
          cfg.fam.cumulantFn (Matrix.frobeniusInner cfg.B0 (cfg.X k i)) -
          cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i)) *
            (Matrix.frobeniusInner B₂ (cfg.X k i) - Matrix.frobeniusInner cfg.B0 (cfg.X k i))) -
        (cfg.fam.cumulantFn (Matrix.frobeniusInner B₁ (cfg.X k i)) -
          cfg.fam.cumulantFn (Matrix.frobeniusInner cfg.B0 (cfg.X k i)) -
          cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i)) *
            (Matrix.frobeniusInner B₁ (cfg.X k i) - Matrix.frobeniusInner cfg.B0 (cfg.X k i)))| ≤
      cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * (cfg.n k : ℝ) *
        ‖vecEuclideanEquiv cfg.p B₂ - vecEuclideanEquiv cfg.p B₁‖ ^ 2 +
      2 * cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * (cfg.n k : ℝ) *
        ‖vecEuclideanEquiv cfg.p B₁ - vecEuclideanEquiv cfg.p cfg.B0‖ *
        ‖vecEuclideanEquiv cfg.p B₂ - vecEuclideanEquiv cfg.p B₁‖ := by
  have hphi_pos : 0 < 2 * cfg.fam.phi⁻¹ := by have := cfg.fam.hphi; positivity
  have hid : ∀ i : Fin (cfg.n k),
      (cfg.fam.cumulantFn (Matrix.frobeniusInner B₂ (cfg.X k i)) -
        cfg.fam.cumulantFn (Matrix.frobeniusInner cfg.B0 (cfg.X k i)) -
        cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i)) *
          (Matrix.frobeniusInner B₂ (cfg.X k i) - Matrix.frobeniusInner cfg.B0 (cfg.X k i))) -
      (cfg.fam.cumulantFn (Matrix.frobeniusInner B₁ (cfg.X k i)) -
        cfg.fam.cumulantFn (Matrix.frobeniusInner cfg.B0 (cfg.X k i)) -
        cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i)) *
          (Matrix.frobeniusInner B₁ (cfg.X k i) - Matrix.frobeniusInner cfg.B0 (cfg.X k i))) =
      (cfg.fam.cumulantFn (Matrix.frobeniusInner B₂ (cfg.X k i)) -
        cfg.fam.cumulantFn (Matrix.frobeniusInner B₁ (cfg.X k i)) -
        cfg.fam.canonicalMean (Matrix.frobeniusInner B₁ (cfg.X k i)) *
          (Matrix.frobeniusInner B₂ (cfg.X k i) - Matrix.frobeniusInner B₁ (cfg.X k i))) +
      (cfg.fam.canonicalMean (Matrix.frobeniusInner B₁ (cfg.X k i)) -
        cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i))) *
        (Matrix.frobeniusInner B₂ (cfg.X k i) - Matrix.frobeniusInner B₁ (cfg.X k i)) := fun _ ↦ by
    ring
  simp_rw [hid]
  have hterm_abs : ∀ i : Fin (cfg.n k),
      |(cfg.fam.cumulantFn (Matrix.frobeniusInner B₂ (cfg.X k i)) -
          cfg.fam.cumulantFn (Matrix.frobeniusInner B₁ (cfg.X k i)) -
          cfg.fam.canonicalMean (Matrix.frobeniusInner B₁ (cfg.X k i)) *
            (Matrix.frobeniusInner B₂ (cfg.X k i) - Matrix.frobeniusInner B₁ (cfg.X k i))) +
        (cfg.fam.canonicalMean (Matrix.frobeniusInner B₁ (cfg.X k i)) -
          cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i))) *
          (Matrix.frobeniusInner B₂ (cfg.X k i) - Matrix.frobeniusInner B₁ (cfg.X k i))| ≤
      (hc5.c3 / 2) * (Matrix.frobeniusInner (B₂ - B₁) (cfg.X k i)) ^ 2 +
      hc5.c3 * |Matrix.frobeniusInner (B₁ - cfg.B0) (cfg.X k i)| *
        |Matrix.frobeniusInner (B₂ - B₁) (cfg.X k i)| := by
    intro i
    have hlin21 : Matrix.frobeniusInner B₂ (cfg.X k i) - Matrix.frobeniusInner B₁ (cfg.X k i) =
        Matrix.frobeniusInner (B₂ - B₁) (cfg.X k i) := by
      simp_rw [Matrix.frobeniusInner_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have hlin10 : Matrix.frobeniusInner B₁ (cfg.X k i) - Matrix.frobeniusInner cfg.B0 (cfg.X k i) =
        Matrix.frobeniusInner (B₁ - cfg.B0) (cfg.X k i) := by
      simp_rw [Matrix.frobeniusInner_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have hbreg := bregman_sandwich_on_BSpace hc5 hB₁ hB₂ k i
    dsimp only at hbreg
    have hbreg_nonneg : 0 ≤
        cfg.fam.cumulantFn (Matrix.frobeniusInner B₂ (cfg.X k i)) -
          cfg.fam.cumulantFn (Matrix.frobeniusInner B₁ (cfg.X k i)) -
          cfg.fam.canonicalMean (Matrix.frobeniusInner B₁ (cfg.X k i)) *
            (Matrix.frobeniusInner B₂ (cfg.X k i) - Matrix.frobeniusInner B₁ (cfg.X k i)) :=
      le_trans (by have := hc5.hc4; positivity) hbreg.1
    have hlip := abs_canonicalMean_sub_le hc5 hB0 hB₁ k i
    rw [hlin21] at hbreg
    rw [hlin10] at hlip
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hbreg_nonneg, abs_mul, hlin21]
    exact add_le_add hbreg.2 (mul_le_mul_of_nonneg_right hlip (abs_nonneg _))
  have hsum_abs :
      ∑ i : Fin (cfg.n k),
        |(cfg.fam.cumulantFn (Matrix.frobeniusInner B₂ (cfg.X k i)) -
            cfg.fam.cumulantFn (Matrix.frobeniusInner B₁ (cfg.X k i)) -
            cfg.fam.canonicalMean (Matrix.frobeniusInner B₁ (cfg.X k i)) *
              (Matrix.frobeniusInner B₂ (cfg.X k i) - Matrix.frobeniusInner B₁ (cfg.X k i))) +
          (cfg.fam.canonicalMean (Matrix.frobeniusInner B₁ (cfg.X k i)) -
            cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i))) *
            (Matrix.frobeniusInner B₂ (cfg.X k i) - Matrix.frobeniusInner B₁ (cfg.X k i))| ≤
      (hc5.c3 / 2) * ∑ i : Fin (cfg.n k), (Matrix.frobeniusInner (B₂ - B₁) (cfg.X k i)) ^ 2 +
      hc5.c3 * ∑ i : Fin (cfg.n k),
        |Matrix.frobeniusInner (B₁ - cfg.B0) (cfg.X k i)| *
        |Matrix.frobeniusInner (B₂ - B₁) (cfg.X k i)| := by
    refine (Finset.sum_le_sum fun i _ ↦ hterm_abs i).trans ?_
    simp_rw [mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hn_pos : (0 : ℝ) < cfg.n k := Nat.cast_pos.mpr (cfg.n_pos k)
  have hq21 := (design_quadratic_sandwich hc4 hk (B₂ - B₁)).2
  have hq10 := (design_quadratic_sandwich hc4 hk (B₁ - cfg.B0)).2
  have hsum21 : ∑ i : Fin (cfg.n k), (Matrix.frobeniusInner (B₂ - B₁) (cfg.X k i)) ^ 2 ≤
      (cfg.n k : ℝ) *
        (hc4.c_max * ‖vecEuclideanEquiv cfg.p B₂ - vecEuclideanEquiv cfg.p B₁‖ ^ 2) := by
    have := (inv_mul_le_iff₀ hn_pos).mp hq21
    simpa [map_sub] using this
  have hsum10 : ∑ i : Fin (cfg.n k), (Matrix.frobeniusInner (B₁ - cfg.B0) (cfg.X k i)) ^ 2 ≤
      (cfg.n k : ℝ) *
        (hc4.c_max * ‖vecEuclideanEquiv cfg.p B₁ - vecEuclideanEquiv cfg.p cfg.B0‖ ^ 2) := by
    have := (inv_mul_le_iff₀ hn_pos).mp hq10
    simpa [map_sub] using this
  have hcs : ∑ i : Fin (cfg.n k),
      |Matrix.frobeniusInner (B₁ - cfg.B0) (cfg.X k i)| *
      |Matrix.frobeniusInner (B₂ - B₁) (cfg.X k i)| ≤
      (cfg.n k : ℝ) * hc4.c_max *
        ‖vecEuclideanEquiv cfg.p B₁ - vecEuclideanEquiv cfg.p cfg.B0‖ *
        ‖vecEuclideanEquiv cfg.p B₂ - vecEuclideanEquiv cfg.p B₁‖ := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (cfg.n k)))
      (fun i ↦ |Matrix.frobeniusInner (B₁ - cfg.B0) (cfg.X k i)|)
      (fun i ↦ |Matrix.frobeniusInner (B₂ - B₁) (cfg.X k i)|)
    simp_rw [sq_abs] at hsq
    have hrhs_bound :
        (∑ i : Fin (cfg.n k), (Matrix.frobeniusInner (B₁ - cfg.B0) (cfg.X k i)) ^ 2) *
        (∑ i : Fin (cfg.n k), (Matrix.frobeniusInner (B₂ - B₁) (cfg.X k i)) ^ 2) ≤
        ((cfg.n k : ℝ) * hc4.c_max *
          ‖vecEuclideanEquiv cfg.p B₁ - vecEuclideanEquiv cfg.p cfg.B0‖ *
          ‖vecEuclideanEquiv cfg.p B₂ - vecEuclideanEquiv cfg.p B₁‖) ^ 2 := by
      have hnonneg2 : 0 ≤ (cfg.n k : ℝ) * (hc4.c_max *
          ‖vecEuclideanEquiv cfg.p B₁ - vecEuclideanEquiv cfg.p cfg.B0‖ ^ 2) := by
        have := hc4.hc_max; positivity
      calc (∑ i : Fin (cfg.n k), (Matrix.frobeniusInner (B₁ - cfg.B0) (cfg.X k i)) ^ 2) *
            (∑ i : Fin (cfg.n k), (Matrix.frobeniusInner (B₂ - B₁) (cfg.X k i)) ^ 2)
          ≤ ((cfg.n k : ℝ) * (hc4.c_max *
              ‖vecEuclideanEquiv cfg.p B₁ - vecEuclideanEquiv cfg.p cfg.B0‖ ^ 2)) *
            ((cfg.n k : ℝ) * (hc4.c_max *
              ‖vecEuclideanEquiv cfg.p B₂ - vecEuclideanEquiv cfg.p B₁‖ ^ 2)) :=
            mul_le_mul hsum10 hsum21 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hnonneg2
        _ = ((cfg.n k : ℝ) * hc4.c_max *
              ‖vecEuclideanEquiv cfg.p B₁ - vecEuclideanEquiv cfg.p cfg.B0‖ *
              ‖vecEuclideanEquiv cfg.p B₂ - vecEuclideanEquiv cfg.p B₁‖) ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (by have := hc4.hc_max; positivity) (hsq.trans hrhs_bound)
  have hc3_nonneg : 0 ≤ hc5.c3 := by have := hc5.hc3; positivity
  calc (2 * cfg.fam.phi⁻¹) * ∑ i : Fin (cfg.n k),
        |(cfg.fam.cumulantFn (Matrix.frobeniusInner B₂ (cfg.X k i)) -
            cfg.fam.cumulantFn (Matrix.frobeniusInner B₁ (cfg.X k i)) -
            cfg.fam.canonicalMean (Matrix.frobeniusInner B₁ (cfg.X k i)) *
              (Matrix.frobeniusInner B₂ (cfg.X k i) - Matrix.frobeniusInner B₁ (cfg.X k i))) +
          (cfg.fam.canonicalMean (Matrix.frobeniusInner B₁ (cfg.X k i)) -
            cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i))) *
            (Matrix.frobeniusInner B₂ (cfg.X k i) - Matrix.frobeniusInner B₁ (cfg.X k i))|
      ≤ (2 * cfg.fam.phi⁻¹) *
          ((hc5.c3 / 2) * ∑ i : Fin (cfg.n k), (Matrix.frobeniusInner (B₂ - B₁) (cfg.X k i)) ^ 2 +
            hc5.c3 * ∑ i : Fin (cfg.n k),
              |Matrix.frobeniusInner (B₁ - cfg.B0) (cfg.X k i)| *
              |Matrix.frobeniusInner (B₂ - B₁) (cfg.X k i)|) :=
        mul_le_mul_of_nonneg_left hsum_abs hphi_pos.le
    _ ≤ (2 * cfg.fam.phi⁻¹) *
          ((hc5.c3 / 2) * ((cfg.n k : ℝ) * (hc4.c_max *
              ‖vecEuclideanEquiv cfg.p B₂ - vecEuclideanEquiv cfg.p B₁‖ ^ 2)) +
            hc5.c3 * ((cfg.n k : ℝ) * hc4.c_max *
              ‖vecEuclideanEquiv cfg.p B₁ - vecEuclideanEquiv cfg.p cfg.B0‖ *
              ‖vecEuclideanEquiv cfg.p B₂ - vecEuclideanEquiv cfg.p B₁‖)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hphi_pos.le
        · exact mul_le_mul_of_nonneg_left hsum21 (by positivity)
        · exact mul_le_mul_of_nonneg_left hcs hc3_nonneg
    _ = cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * (cfg.n k : ℝ) *
          ‖vecEuclideanEquiv cfg.p B₂ - vecEuclideanEquiv cfg.p B₁‖ ^ 2 +
        2 * cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * (cfg.n k : ℝ) *
          ‖vecEuclideanEquiv cfg.p B₁ - vecEuclideanEquiv cfg.p cfg.B0‖ *
          ‖vecEuclideanEquiv cfg.p B₂ - vecEuclideanEquiv cfg.p B₁‖ := by ring

/-- **Bregman discrepancy bound between any two tensors in $\mathbb{B}$**: under Conditions 4
and 5, for any $\mathcal{B}_0, \mathcal{B}_1, \mathcal{B}_2 \in \mathbb{B}$ and $k \ge K_4$,
$$|\mathrm{klLossTensor}(\mathcal{B}_0, \mathcal{B}_2) - \mathrm{klLossTensor}(\mathcal{B}_0,
\mathcal{B}_1)| \le \phi^{-1} c_3 c_{\max} n_k \|\mathrm{vec}(\mathcal{B}_2 - \mathcal{B}_1)\|^2
+ 2\phi^{-1} c_3 c_{\max} n_k \|\mathrm{vec}(\mathcal{B}_1 - \mathcal{B}_0)\| \cdot
\|\mathrm{vec}(\mathcal{B}_2 - \mathcal{B}_1)\|.$$ -/
theorem bregman_tensor_diff_le {cfg : AsymptoticTRMASetup}
    (hc4 : Condition4 cfg) (hc5 : Condition5 cfg)
    (hB0 : cfg.B0 ∈ cfg.BSpace)
    {B₁ B₂ : ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ}
    (hB₁ : B₁ ∈ cfg.BSpace) (hB₂ : B₂ ∈ cfg.BSpace)
    {k : ℕ} (hk : hc4.K4 ≤ k) :
    |klLossTensor cfg.fam (cfg.X k) cfg.B0 B₂ -
        klLossTensor cfg.fam (cfg.X k) cfg.B0 B₁| ≤
      cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * (cfg.n k : ℝ) *
        ‖vecEuclideanEquiv cfg.p B₂ - vecEuclideanEquiv cfg.p B₁‖ ^ 2 +
      2 * cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * (cfg.n k : ℝ) *
        ‖vecEuclideanEquiv cfg.p B₁ - vecEuclideanEquiv cfg.p cfg.B0‖ *
        ‖vecEuclideanEquiv cfg.p B₂ - vecEuclideanEquiv cfg.p B₁‖ := by
  have hphi_pos : 0 < 2 * cfg.fam.phi⁻¹ := by have := cfg.fam.hphi; positivity
  rw [klLossTensor_def, klLossTensor_def, ← mul_sub, abs_mul, abs_of_pos hphi_pos,
    ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hphi_pos.le).trans ?_
  exact sum_abs_bregman_tensor_diff_le hc4 hc5 hB0 hB₁ hB₂ hk

/-- **CV plug-in remainder bound**: when all full-sample and leave-fold-out estimators lie in
`cfg.BSpace` and `k ≥ hc4.K4`, `|cvPlugInRemainder|` is bounded by the fold-wise sum of the
Bregman discrepancy bounds. -/
theorem abs_cvPlugInRemainder_le {cfg : AsymptoticTRMASetup}
    (hc4 : Condition4 cfg) (hc5 : Condition5 cfg)
    (hB0 : cfg.B0 ∈ cfg.BSpace)
    {B_hat : Fin cfg.S → ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ}
    {B_cv : Fin cfg.J → Fin cfg.S → ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ}
    (hB_hat : ∀ s : Fin cfg.S, B_hat s ∈ cfg.BSpace)
    (hB_cv : ∀ (j : Fin cfg.J) (s : Fin cfg.S), B_cv j s ∈ cfg.BSpace)
    {k : ℕ} (hk : hc4.K4 ≤ k) (w : WeightSimplex cfg.S) :
    |cvPlugInRemainder cfg.fam cfg.J (cfg.n0 k) (cfg.X k) cfg.B0 B_hat B_cv w| ≤
      ∑ j : Fin cfg.J,
        (cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * (cfg.n k : ℝ) *
          ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv j s) w) -
            vecEuclideanEquiv cfg.p (modelAvgTensor B_hat w)‖ ^ 2 +
        2 * cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * (cfg.n k : ℝ) *
          ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat w) - vecEuclideanEquiv cfg.p cfg.B0‖ *
          ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv j s) w) -
            vecEuclideanEquiv cfg.p (modelAvgTensor B_hat w)‖) := by
  have hphi_pos : 0 < 2 * cfg.fam.phi⁻¹ := by have := cfg.fam.hphi; positivity
  rw [cvPlugInRemainder_def]
  rw [abs_mul, abs_of_pos hphi_pos]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hphi_pos.le).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hw_hat_mem : modelAvgTensor B_hat w ∈ cfg.BSpace := by
    rw [modelAvgTensor_def]
    exact cfg.hBSpace_convex.sum_mem (fun s _ ↦ w.weights_nonneg s) (by simp) fun s _ ↦ hB_hat s
  have hw_cv_mem : modelAvgTensor (fun s ↦ B_cv j s) w ∈ cfg.BSpace := by
    rw [modelAvgTensor_def]
    exact cfg.hBSpace_convex.sum_mem (fun s _ ↦ w.weights_nonneg s) (by simp) fun s _ ↦ hB_cv j s
  have hfold_abs :
      (2 * cfg.fam.phi⁻¹) *
        |∑ i : Fin (cfg.n0 k),
          ((cfg.fam.cumulantFn (Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w)
              (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i))) -
            cfg.fam.cumulantFn (Matrix.frobeniusInner (modelAvgTensor B_hat w)
              (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i)))) -
            cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0
              (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i))) *
              (Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w)
                  (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i)) -
                Matrix.frobeniusInner (modelAvgTensor B_hat w)
                  (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i))))| ≤
      (2 * cfg.fam.phi⁻¹) * ∑ m : Fin (cfg.n k),
        |(cfg.fam.cumulantFn (Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w)
            (cfg.X k m)) -
          cfg.fam.cumulantFn (Matrix.frobeniusInner cfg.B0 (cfg.X k m)) -
          cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k m)) *
            (Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w) (cfg.X k m) -
              Matrix.frobeniusInner cfg.B0 (cfg.X k m))) -
        (cfg.fam.cumulantFn (Matrix.frobeniusInner (modelAvgTensor B_hat w) (cfg.X k m)) -
          cfg.fam.cumulantFn (Matrix.frobeniusInner cfg.B0 (cfg.X k m)) -
          cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k m)) *
            (Matrix.frobeniusInner (modelAvgTensor B_hat w) (cfg.X k m) -
              Matrix.frobeniusInner cfg.B0 (cfg.X k m)))| := by
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hphi_pos.le
    rw [← (finProdFinEquiv (m := cfg.J) (n := cfg.n0 k)).sum_comp, Fintype.sum_prod_type]
    refine (Finset.single_le_sum
      (f := fun j' : Fin cfg.J ↦ ∑ i : Fin (cfg.n0 k),
        |(cfg.fam.cumulantFn (Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w)
            (cfg.X k (finProdFinEquiv (j', i)))) -
          cfg.fam.cumulantFn (Matrix.frobeniusInner cfg.B0 (cfg.X k (finProdFinEquiv (j', i)))) -
          cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0
            (cfg.X k (finProdFinEquiv (j', i)))) *
            (Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w)
                (cfg.X k (finProdFinEquiv (j', i))) -
              Matrix.frobeniusInner cfg.B0 (cfg.X k (finProdFinEquiv (j', i))))) -
        (cfg.fam.cumulantFn (Matrix.frobeniusInner (modelAvgTensor B_hat w)
            (cfg.X k (finProdFinEquiv (j', i)))) -
          cfg.fam.cumulantFn (Matrix.frobeniusInner cfg.B0 (cfg.X k (finProdFinEquiv (j', i)))) -
          cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0
            (cfg.X k (finProdFinEquiv (j', i)))) *
            (Matrix.frobeniusInner (modelAvgTensor B_hat w)
                (cfg.X k (finProdFinEquiv (j', i))) -
              Matrix.frobeniusInner cfg.B0 (cfg.X k (finProdFinEquiv (j', i)))))|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans' ?_
    refine Finset.sum_le_sum fun i _ ↦ le_of_eq ?_
    simp only [foldIdx_def]
    congr 1
    ring
  exact hfold_abs.trans (sum_abs_bregman_tensor_diff_le hc4 hc5 hB0 hw_hat_mem hw_cv_mem hk)

/-- **Fundamental CV optimality inequality**: if `w_hat` minimizes `cvCriterion` over
`WeightSimplex S`, then for every `w : WeightSimplex S`, `klLoss w_hat` is bounded by `klLoss w`
plus the CV plug-in remainders and the fold-wise empirical score inner products. -/
theorem klLoss_le_of_isMinOn_cvCriterion (fam : CanonicalExpFamily) (J n0 : ℕ) {D S : ℕ}
    {p : Fin D → ℕ}
    (X : Fin (J * n0) → ((d : Fin D) → Fin (p d)) → ℝ)
    (y : Fin (J * n0) → ℝ)
    (B0 : ((d : Fin D) → Fin (p d)) → ℝ)
    (B_hat : Fin S → ((d : Fin D) → Fin (p d)) → ℝ)
    (B_cv : Fin J → Fin S → ((d : Fin D) → Fin (p d)) → ℝ)
    {w_hat : WeightSimplex S}
    (hw_hat : ∀ w : WeightSimplex S,
      cvCriterion fam J n0 X y B_cv w_hat ≤ cvCriterion fam J n0 X y B_cv w)
    (w : WeightSimplex S) :
    let eps : Fin (J * n0) → ℝ :=
      fun m ↦ y m - fam.canonicalMean (Matrix.frobeniusInner B0 (X m))
    klLoss fam X B0 B_hat w_hat ≤
      klLoss fam X B0 B_hat w +
        |cvPlugInRemainder fam J n0 X B0 B_hat B_cv w| +
        |cvPlugInRemainder fam J n0 X B0 B_hat B_cv w_hat| +
        2 * fam.phi⁻¹ * ∑ j : Fin J,
          ‖vecEuclideanEquiv p
            (modelAvgTensor (fun s ↦ B_cv j s) w_hat - modelAvgTensor (fun s ↦ B_cv j s) w)‖ *
          ‖∑ i : Fin n0,
            eps (foldIdx J n0 j i) • vecEuclideanEquiv p (X (foldIdx J n0 j i))‖ := by
  dsimp only
  have hdecomp_hat := cvCriterion_sub_const_eq_klLoss_add fam J n0 X y B0 B_hat B_cv w_hat
  have hdecomp_w := cvCriterion_sub_const_eq_klLoss_add fam J n0 X y B0 B_hat B_cv w
  dsimp only at hdecomp_hat hdecomp_w
  have hmin : cvCriterion fam J n0 X y B_cv w_hat ≤ cvCriterion fam J n0 X y B_cv w := hw_hat w
  set eps : Fin (J * n0) → ℝ :=
    fun m ↦ y m - fam.canonicalMean (Matrix.frobeniusInner B0 (X m))
  have hphi_nonneg : 0 ≤ 2 * fam.phi⁻¹ := by have := fam.hphi; positivity
  have hscore_diff :
      2 * fam.phi⁻¹ * ∑ j : Fin J, ∑ i : Fin n0,
        eps (foldIdx J n0 j i) *
          (Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w_hat)
              (X (foldIdx J n0 j i)) -
            Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w)
              (X (foldIdx J n0 j i))) ≤
      2 * fam.phi⁻¹ * ∑ j : Fin J,
        ‖vecEuclideanEquiv p
          (modelAvgTensor (fun s ↦ B_cv j s) w_hat - modelAvgTensor (fun s ↦ B_cv j s) w)‖ *
        ‖∑ i : Fin n0,
          eps (foldIdx J n0 j i) • vecEuclideanEquiv p (X (foldIdx J n0 j i))‖ := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hphi_nonneg
    have hfold_inner :
        (∑ i : Fin n0, eps (foldIdx J n0 j i) *
          (Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w_hat)
              (X (foldIdx J n0 j i)) -
            Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w)
              (X (foldIdx J n0 j i)))) =
        inner ℝ
          (vecEuclideanEquiv p
            (modelAvgTensor (fun s ↦ B_cv j s) w_hat - modelAvgTensor (fun s ↦ B_cv j s) w))
          (∑ i : Fin n0,
            eps (foldIdx J n0 j i) • vecEuclideanEquiv p (X (foldIdx J n0 j i))) := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, inner_vecEuclideanEquiv]
      simp only [Matrix.frobeniusInner_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [hfold_inner]
    exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hdiff_eq :
      2 * fam.phi⁻¹ * ∑ j : Fin J, ∑ i : Fin n0,
        eps (foldIdx J n0 j i) *
          (Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w_hat)
              (X (foldIdx J n0 j i)) -
            Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w)
              (X (foldIdx J n0 j i))) =
      2 * fam.phi⁻¹ * ∑ j : Fin J, ∑ i : Fin n0,
        eps (foldIdx J n0 j i) *
          (Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w_hat)
              (X (foldIdx J n0 j i)) -
            Matrix.frobeniusInner B0 (X (foldIdx J n0 j i))) -
      2 * fam.phi⁻¹ * ∑ j : Fin J, ∑ i : Fin n0,
        eps (foldIdx J n0 j i) *
          (Matrix.frobeniusInner (modelAvgTensor (fun s ↦ B_cv j s) w)
              (X (foldIdx J n0 j i)) -
            Matrix.frobeniusInner B0 (X (foldIdx J n0 j i))) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 2
    ext j
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  dsimp only [eps] at hscore_diff hdiff_eq
  have hrem_w : cvPlugInRemainder fam J n0 X B0 B_hat B_cv w ≤
      |cvPlugInRemainder fam J n0 X B0 B_hat B_cv w| := le_abs_self _
  have hrem_hat : -(cvPlugInRemainder fam J n0 X B0 B_hat B_cv w_hat) ≤
      |cvPlugInRemainder fam J n0 X B0 B_hat B_cv w_hat| := neg_le_abs _
  linarith

/-- **Fold-wise score vector concentration**: for each fold `j : Fin cfg.J`, the fold-$j$ score
sum satisfies $\|\sum_{i=1}^{n_0(k)} \epsilon_{k, (j, i)} \mathrm{vec}(\mathcal{X}_{k, (j, i)})\| =
O_p(n_k^{1/2})$. -/
theorem isBigOInProbability_norm_fold_score_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {cfg : AsymptoticTRMASetup}
    (hc3 : Condition3 cfg) (hc5 : Condition5 cfg)
    (y : ∀ k : ℕ, Fin (cfg.n k) → Ω → ℝ)
    (h_int : ∀ (k : ℕ) (i j : Fin (cfg.n k)),
      Integrable (fun ω ↦
        (y k i ω - cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i))) *
        (y k j ω - cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k j)))) P)
    (h_uncorr : ∀ (k : ℕ) (i j : Fin (cfg.n k)), i ≠ j →
      ∫ ω, (y k i ω - cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i))) *
        (y k j ω - cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k j))) ∂P = 0)
    (h_var : ∀ (k : ℕ) (i : Fin (cfg.n k)),
      ∫ ω, (y k i ω - cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i))) ^ 2 ∂P ≤
        cfg.fam.phi * hc5.c3)
    (j : Fin cfg.J) :
    IsBigOInProbability (fun _ : ℕ ↦ P)
      (fun k ω ↦ ‖∑ i : Fin (cfg.n0 k),
        (y k (foldIdx cfg.J (cfg.n0 k) j i) ω -
          cfg.fam.canonicalMean
            (Matrix.frobeniusInner cfg.B0 (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i)))) •
          vecEuclideanEquiv cfg.p (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i))‖)
      (fun k ↦ (cfg.n k : ℝ) ^ (1 / 2 : ℝ)) := by
  have hint_aux : ∀ {k : ℕ} (s : Finset (Fin (cfg.n0 k)))
      (f : Fin (cfg.n0 k) → Ω → ℝ), (∀ i ∈ s, Integrable (f i) P) →
      Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
    intro k s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
  have hint_sum : ∀ {k : ℕ} (s : Finset (Fin (cfg.n0 k)))
      (f : Fin (cfg.n0 k) → Ω → ℝ), (∀ i ∈ s, Integrable (f i) P) →
      ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
    intro k s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (hint_aux s _ fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
        ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]
  have hexp : ∀ (k : ℕ) (ω : Ω), ‖∑ i : Fin (cfg.n0 k),
      (y k (foldIdx cfg.J (cfg.n0 k) j i) ω -
        cfg.fam.canonicalMean
          (Matrix.frobeniusInner cfg.B0 (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i)))) •
        vecEuclideanEquiv cfg.p (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i))‖ ^ 2 =
      ∑ i₁ : Fin (cfg.n0 k), ∑ i₂ : Fin (cfg.n0 k),
        ((y k (foldIdx cfg.J (cfg.n0 k) j i₁) ω -
          cfg.fam.canonicalMean
            (Matrix.frobeniusInner cfg.B0 (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i₁)))) *
         (y k (foldIdx cfg.J (cfg.n0 k) j i₂) ω -
          cfg.fam.canonicalMean
            (Matrix.frobeniusInner cfg.B0 (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i₂))))) *
        inner ℝ (vecEuclideanEquiv cfg.p (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i₁)))
          (vecEuclideanEquiv cfg.p (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i₂))) := by
    intro k ω
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, conj_trivial]
    ring
  refine isBigOInProbability_of_second_moment_le
    (C := cfg.fam.phi * hc5.c3 * hc3.c2 ^ 2) (fun k ↦ ?_) (fun k ↦ ?_)
  · simp_rw [hexp]
    refine hint_aux Finset.univ _ fun i₁ _ ↦ hint_aux Finset.univ _ fun i₂ _ ↦ ?_
    exact (h_int k (foldIdx cfg.J (cfg.n0 k) j i₁) (foldIdx cfg.J (cfg.n0 k) j i₂)).mul_const _
  · simp_rw [hexp]
    rw [hint_sum Finset.univ _ fun i₁ _ ↦ hint_aux Finset.univ _ fun i₂ _ ↦
      (h_int k (foldIdx cfg.J (cfg.n0 k) j i₁) (foldIdx cfg.J (cfg.n0 k) j i₂)).mul_const _]
    have hdiag :
        ∑ i₁ : Fin (cfg.n0 k), ∫ ω, ∑ i₂ : Fin (cfg.n0 k),
          ((y k (foldIdx cfg.J (cfg.n0 k) j i₁) ω -
            cfg.fam.canonicalMean
              (Matrix.frobeniusInner cfg.B0 (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i₁)))) *
           (y k (foldIdx cfg.J (cfg.n0 k) j i₂) ω -
            cfg.fam.canonicalMean
              (Matrix.frobeniusInner cfg.B0 (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i₂))))) *
          inner ℝ (vecEuclideanEquiv cfg.p (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i₁)))
            (vecEuclideanEquiv cfg.p (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i₂))) ∂P =
        ∑ i₁ : Fin (cfg.n0 k),
          (∫ ω, (y k (foldIdx cfg.J (cfg.n0 k) j i₁) ω -
            cfg.fam.canonicalMean
              (Matrix.frobeniusInner cfg.B0 (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i₁)))) ^ 2 ∂P) *
          ‖vecEuclideanEquiv cfg.p (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i₁))‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [hint_sum Finset.univ _ fun i₂ _ ↦
        (h_int k (foldIdx cfg.J (cfg.n0 k) j i₁) (foldIdx cfg.J (cfg.n0 k) j i₂)).mul_const _,
        Finset.sum_eq_single i₁]
      · rw [integral_mul_const, real_inner_self_eq_norm_sq]; simp [sq]
      · intro i₂ _ hi₂
        have hne : foldIdx cfg.J (cfg.n0 k) j i₁ ≠ foldIdx cfg.J (cfg.n0 k) j i₂ := fun heq ↦
          hi₂ (Prod.mk.inj (finProdFinEquiv.injective heq)).2.symm
        rw [integral_mul_const, h_uncorr k _ _ hne, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i₁) hi
    rw [hdiag]
    have hterm_le : ∀ i₁ : Fin (cfg.n0 k),
        (∫ ω, (y k (foldIdx cfg.J (cfg.n0 k) j i₁) ω -
          cfg.fam.canonicalMean
            (Matrix.frobeniusInner cfg.B0 (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i₁)))) ^ 2 ∂P) *
        ‖vecEuclideanEquiv cfg.p (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i₁))‖ ^ 2 ≤
          cfg.fam.phi * hc5.c3 * hc3.c2 ^ 2 := by
      intro i₁
      have hx2 :
          ‖vecEuclideanEquiv cfg.p (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i₁))‖ ^ 2 ≤ hc3.c2 ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hc3.hX_bound k _) 2
      exact mul_le_mul (h_var k _) hx2 (sq_nonneg _)
        (by have := cfg.fam.hphi; have := hc5.hc3; positivity)
    have hsum_le :
        ∑ i₁ : Fin (cfg.n0 k),
          (∫ ω, (y k (foldIdx cfg.J (cfg.n0 k) j i₁) ω -
            cfg.fam.canonicalMean
              (Matrix.frobeniusInner cfg.B0 (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i₁)))) ^ 2 ∂P) *
          ‖vecEuclideanEquiv cfg.p (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i₁))‖ ^ 2 ≤
        (cfg.n0 k : ℝ) * (cfg.fam.phi * hc5.c3 * hc3.c2 ^ 2) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun i₁ _ ↦ hterm_le i₁
    have hn0_le : (cfg.n0 k : ℝ) ≤ (cfg.n k : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left (cfg.n0 k) (Nat.zero_lt_of_lt cfg.hJ)
    have hrpow : ((cfg.n k : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (cfg.n k : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    rw [hrpow]
    have hconst_nonneg : 0 ≤ cfg.fam.phi * hc5.c3 * hc3.c2 ^ 2 := by
      have := cfg.fam.hphi; have := hc5.hc3; positivity
    exact hsum_le.trans ((mul_le_mul_of_nonneg_right hn0_le hconst_nonneg).trans_eq (mul_comm _ _))

/-- Uniform Euclidean norm bound on `modelAvgTensor B₁ w - modelAvgTensor B₂ w` across the entire
weight simplex `w : WeightSimplex S`. -/
theorem norm_modelAvgTensor_sub_le {D S : ℕ} {p : Fin D → ℕ}
    (B₁ B₂ : Fin S → ((d : Fin D) → Fin (p d)) → ℝ) (w : WeightSimplex S) :
    ‖vecEuclideanEquiv p (modelAvgTensor B₁ w) - vecEuclideanEquiv p (modelAvgTensor B₂ w)‖ ≤
      ∑ s : Fin S, ‖vecEuclideanEquiv p (B₁ s) - vecEuclideanEquiv p (B₂ s)‖ := by
  have hlin :
      vecEuclideanEquiv p (modelAvgTensor B₁ w) - vecEuclideanEquiv p (modelAvgTensor B₂ w) =
      ∑ s : Fin S, w.weights s • (vecEuclideanEquiv p (B₁ s) - vecEuclideanEquiv p (B₂ s)) := by
    rw [← map_sub]
    rw [modelAvgTensor_def, modelAvgTensor_def]
    rw [← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← smul_sub, map_smul, map_sub]
  rw [hlin]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (w.weights_nonneg s)]
  have hw_le : w.weights s ≤ 1 :=
    (Finset.single_le_sum (fun s' _ ↦ w.weights_nonneg s') (Finset.mem_univ s)).trans_eq (by simp)
  exact mul_le_of_le_one_left (norm_nonneg _) hw_le

end PerturbationBounds

/-! ### 3. Theorem 1: Asymptotic Optimality under Model Misspecification -/

section TheoremOne

private lemma finset_sum_isBigOInProbability {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι)
    (X : ι → ℕ → Ω → ℝ) (r : ℕ → ℝ)
    (hX : ∀ i ∈ s, IsBigOInProbability (fun _ : ℕ ↦ P) (X i) r) :
    IsBigOInProbability (fun _ : ℕ ↦ P) (fun k ω ↦ ∑ i ∈ s, X i k ω) r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine isBigOInProbability_of_le_const (C := 1) fun k ω ↦ ?_
    simp [abs_nonneg]
  | insert a s ha ih =>
    have hsum : (fun k ω ↦ ∑ i ∈ insert a s, X i k ω) =
        fun k ω ↦ X a k ω + ∑ i ∈ s, X i k ω := by
      ext k ω; exact Finset.sum_insert ha
    rw [hsum]
    exact (hX a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hX b (Finset.mem_insert_of_mem hb))

/-- **Theorem 1 (`\label{thm1}`, Asymptotic optimality of TRMA)**:
Under Conditions 1–6 and uncorrelated centered response errors with bounded variance
$\mathbb{E}[\epsilon_{k, i}^2] \le \phi c_3$, the $J$-fold cross-validation model-averaging
weight $\widehat{\mathbf{w}}_k \in \argmin_{\mathbf{w} \in \mathcal{W}} \mathrm{CV}_J(\mathbf{w})$
achieves
$$\frac{\mathrm{KL}(\widehat{\mathbf{w}}_k)}
  {\inf_{\mathbf{w} \in \mathcal{W}} \mathrm{KL}(\mathbf{w})}
  \to 1 \quad \text{in probability as } k \to \infty.$$ -/
theorem asymptoticOptimality_trma {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {cfg : AsymptoticTRMASetup}
    {B_star_fac : ∀ s : Fin cfg.S, (d : Fin cfg.D) → Matrix (Fin (cfg.p d)) (Fin (cfg.R s)) ℝ}
    {B_hat_fac : ℕ → ∀ s : Fin cfg.S,
      Ω → (d : Fin cfg.D) → Matrix (Fin (cfg.p d)) (Fin (cfg.R s)) ℝ}
    {B_cv_fac : ℕ → Fin cfg.J → ∀ s : Fin cfg.S,
      Ω → (d : Fin cfg.D) → Matrix (Fin (cfg.p d)) (Fin (cfg.R s)) ℝ}
    (y : ∀ k : ℕ, Fin (cfg.n k) → Ω → ℝ)
    (w_hat : ℕ → Ω → WeightSimplex cfg.S)
    (hc1 : Condition1 P cfg B_star_fac B_hat_fac B_cv_fac)
    (hc2 : Condition2 cfg)
    (hc3 : Condition3 cfg)
    (hc4 : Condition4 cfg)
    (hc5 : Condition5 cfg)
    (hc6 : Condition6 cfg (fun s ↦ kruskalTensor (B_star_fac s)))
    (h_int : ∀ (k : ℕ) (i j : Fin (cfg.n k)),
      Integrable (fun ω ↦
        (y k i ω - cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i))) *
        (y k j ω - cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k j)))) P)
    (h_uncorr : ∀ (k : ℕ) (i j : Fin (cfg.n k)), i ≠ j →
      ∫ ω, (y k i ω - cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i))) *
        (y k j ω - cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k j))) ∂P = 0)
    (h_var : ∀ (k : ℕ) (i : Fin (cfg.n k)),
      ∫ ω, (y k i ω - cfg.fam.canonicalMean (Matrix.frobeniusInner cfg.B0 (cfg.X k i))) ^ 2 ∂P ≤
        cfg.fam.phi * hc5.c3)
    (hw_hat : ∀ (k : ℕ) (ω : Ω) (w : WeightSimplex cfg.S),
      cvCriterion cfg.fam cfg.J (cfg.n0 k) (cfg.X k) (y k · ω)
          (fun j s ↦ kruskalTensor (B_cv_fac k j s ω)) (w_hat k ω) ≤
        cvCriterion cfg.fam cfg.J (cfg.n0 k) (cfg.X k) (y k · ω)
          (fun j s ↦ kruskalTensor (B_cv_fac k j s ω)) w) :
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η →
      ∀ᶠ k in atTop,
        P.real {ω | η <
          |klLoss cfg.fam (cfg.X k) cfg.B0
              (fun s ↦ kruskalTensor (B_hat_fac k s ω)) (w_hat k ω) /
            sInf (Set.range (klLoss cfg.fam (cfg.X k) cfg.B0
              (fun s ↦ kruskalTensor (B_hat_fac k s ω)))) - 1|} ≤ ε := by
  intro ε hε η hη
  obtain ⟨_c0_grad, _MB_grad, _hc0_grad, _hMB_grad, _⟩ := hc2
  obtain ⟨M_B, δ, hMB_pos, hδ_pos, hBSpace_norm, _hB0_ball, hBstar_ball⟩ :=
    exists_radius_bound_BSpace hc1
  obtain ⟨hfull_vec, hcv_vec⟩ := isBigOInProbability_vec_sub_of_condition1 hc1
  let B_star : Fin cfg.S → ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ :=
    fun s ↦ kruskalTensor (B_star_fac s)
  let E_hat : ℕ → Ω → ℝ := fun k ω ↦ ∑ s : Fin cfg.S,
    ‖vecEuclideanEquiv cfg.p (kruskalTensor (B_hat_fac k s ω)) -
      vecEuclideanEquiv cfg.p (B_star s)‖
  let E_cv : ℕ → Ω → ℝ := fun k ω ↦ ∑ j : Fin cfg.J, ∑ s : Fin cfg.S,
    ‖vecEuclideanEquiv cfg.p (kruskalTensor (B_cv_fac k j s ω)) -
      vecEuclideanEquiv cfg.p (B_star s)‖
  let E_score : ℕ → Ω → ℝ := fun k ω ↦ ∑ j : Fin cfg.J,
    ‖∑ i : Fin (cfg.n0 k),
      (y k (foldIdx cfg.J (cfg.n0 k) j i) ω -
        cfg.fam.canonicalMean
          (Matrix.frobeniusInner cfg.B0 (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i)))) •
        vecEuclideanEquiv cfg.p (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i))‖
  have hE_hat : IsBigOInProbability (fun _ : ℕ ↦ P) E_hat
      (fun k ↦ (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ))) :=
    finset_sum_isBigOInProbability Finset.univ _ _ fun s _ ↦ hfull_vec s
  have hE_cv : IsBigOInProbability (fun _ : ℕ ↦ P) E_cv
      (fun k ↦ (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ))) :=
    finset_sum_isBigOInProbability Finset.univ _ _ fun j _ ↦
      finset_sum_isBigOInProbability Finset.univ _ _ fun s _ ↦ hcv_vec j s
  have hE_score : IsBigOInProbability (fun _ : ℕ ↦ P) E_score
      (fun k ↦ (cfg.n k : ℝ) ^ (1 / 2 : ℝ)) :=
    finset_sum_isBigOInProbability Finset.univ _ _ fun j _ ↦
      isBigOInProbability_norm_fold_score_sum hc3 hc5 y h_int h_uncorr h_var j
  obtain ⟨M₁, hM₁, htail₁⟩ := hE_hat (ε / 3) (by positivity)
  obtain ⟨M₂, hM₂, htail₂⟩ := hE_cv (ε / 3) (by positivity)
  obtain ⟨M₃, hM₃, htail₃⟩ := hE_score (ε / 3) (by positivity)
  have hB0_mem : cfg.B0 ∈ cfg.BSpace := interior_subset hc1.hB0_int
  have hBstar_mem : ∀ s : Fin cfg.S, B_star s ∈ cfg.BSpace := fun s ↦
    interior_subset (hc1.hBstar_int s)
  let M_12 : ℝ := M₁ + M₂
  let K_breg : ℝ := cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max
  let C_tot : ℝ := K_breg * (M₁ ^ 2 + 4 * M_B * M₁) +
    (cfg.J : ℝ) * (K_breg * (M_12 ^ 2 + 4 * M_B * M_12)) +
    2 * cfg.fam.phi⁻¹ * (4 * M_B) * M₃ + 1
  have hC_tot_pos : 0 < C_tot := by
    have := cfg.fam.hphi; have := hc5.hc3; have := hc4.hc_max; positivity
  have h_rn_inv_tendsto :
      Tendsto (fun k ↦ (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 0) := by
    have hn_rpow : Tendsto (fun k ↦ (cfg.n k : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.comp cfg.tendsto_n)
    have hinv := tendsto_inv_atTop_zero.comp hn_rpow
    refine hinv.congr fun k ↦ ?_
    rw [Function.comp_apply, ← Real.rpow_neg (Nat.cast_nonneg _)]
  have h_ratio_tendsto :
      Tendsto (fun k ↦ (cfg.n k : ℝ) ^ (1 / 2 : ℝ) * (xiInf cfg.fam (cfg.X k) cfg.B0 B_star)⁻¹)
        atTop (nhds 0) := by
    have hsq := hc6.2
    rw [tendsto_zero_iff_norm_tendsto_zero] at hsq ⊢
    have hlim := hsq.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))
    rw [Real.zero_rpow (by norm_num)] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hc6.1] with k hxi
    dsimp only [B_star]
    have hr_nonneg : 0 ≤ (cfg.n k : ℝ) ^ (1 / 2 : ℝ) *
        (xiInf cfg.fam (cfg.X k) cfg.B0 fun s ↦ kruskalTensor (B_star_fac s))⁻¹ :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (inv_nonneg.mpr hxi.le)
    rw [Real.norm_of_nonneg hr_nonneg,
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
    have hsq_eq :
        ((cfg.n k : ℝ) *
            (xiInf cfg.fam (cfg.X k) cfg.B0 fun s ↦ kruskalTensor (B_star_fac s))⁻¹ ^ 2) ^
          (1 / 2 : ℝ) =
        (cfg.n k : ℝ) ^ (1 / 2 : ℝ) *
          (xiInf cfg.fam (cfg.X k) cfg.B0 fun s ↦ kruskalTensor (B_star_fac s))⁻¹ := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) (sq_nonneg _), ← Real.rpow_natCast,
        ← Real.rpow_mul (inv_nonneg.mpr hxi.le)]
      norm_num
    rw [hsq_eq]
    exact le_of_eq (Real.norm_of_nonneg hr_nonneg)
  have hev_k4 : ∀ᶠ k in atTop, hc4.K4 ≤ k := eventually_ge_atTop hc4.K4
  have hev_delta : ∀ᶠ k in atTop, M_12 * (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ δ :=
    ((tendsto_const_nhds (x := M_12)).mul h_rn_inv_tendsto).eventually_le_const
      (by simpa using hδ_pos)
  have hev_n_ge1 :
      ∀ᶠ k in atTop, (1 : ℝ) ≤ (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ)) * (cfg.n k : ℝ) ^ (1 / 2 : ℝ) := by
    filter_upwards with k
    have hn_pos : (0 : ℝ) < cfg.n k := Nat.cast_pos.mpr (cfg.n_pos k)
    rw [← Real.rpow_add hn_pos]
    norm_num
  have hev_xi_ratio : ∀ᶠ k in atTop,
      C_tot * ((cfg.n k : ℝ) ^ (1 / 2 : ℝ) * (xiInf cfg.fam (cfg.X k) cfg.B0 B_star)⁻¹) ≤
        min (1 / 2) (η / 12) :=
    ((tendsto_const_nhds (x := C_tot)).mul h_ratio_tendsto).eventually_le_const
      (by
        simp only [mul_zero, one_div, lt_min_iff, inv_pos, Nat.ofNat_pos,
          div_pos_iff_of_pos_right, true_and]
        positivity)
  filter_upwards [hev_k4, hc6.1, hev_delta, hev_n_ge1, hev_xi_ratio] with
    k hk4 hxi_pos hdelta_k hn_ge1 hratio_k
  set r_inv : ℝ := (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ))
  set r_half : ℝ := (cfg.n k : ℝ) ^ (1 / 2 : ℝ)
  have hr_inv_pos : 0 < r_inv := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (cfg.n_pos k)) _
  have hr_half_pos : 0 < r_half := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (cfg.n_pos k)) _
  have hr_prod : r_inv * r_half = 1 := by
    have hn_pos : (0 : ℝ) < cfg.n k := Nat.cast_pos.mpr (cfg.n_pos k)
    dsimp [r_inv, r_half]
    rw [← Real.rpow_add hn_pos]
    norm_num
  have hr_inv_le_half : r_inv ≤ r_half := by
    have hn1 : (1 : ℝ) ≤ cfg.n k := Nat.one_le_cast.mpr (cfg.n_pos k)
    have h1 : r_inv ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    have h2 : 1 ≤ r_half := Real.one_le_rpow hn1 (by norm_num)
    linarith
  have hsub_bad :
      {ω | η <
        |klLoss cfg.fam (cfg.X k) cfg.B0
            (fun s ↦ kruskalTensor (B_hat_fac k s ω)) (w_hat k ω) /
          sInf (Set.range (klLoss cfg.fam (cfg.X k) cfg.B0
            (fun s ↦ kruskalTensor (B_hat_fac k s ω)))) - 1|} ⊆
      {ω | M₁ * |r_inv| < |E_hat k ω|} ∪
      ({ω | M₂ * |r_inv| < |E_cv k ω|} ∪ {ω | M₃ * |r_half| < |E_score k ω|}) := by
    intro ω hω
    by_contra hgood
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hgood hω
    have hE1_nonneg : 0 ≤ E_hat k ω := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hE2_nonneg : 0 ≤ E_cv k ω :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hE3_nonneg : 0 ≤ E_score k ω := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hE1 : E_hat k ω ≤ M₁ * r_inv := by
      simpa [abs_of_nonneg hE1_nonneg, abs_of_pos hr_inv_pos] using hgood.1
    have hE2 : E_cv k ω ≤ M₂ * r_inv := by
      simpa [abs_of_nonneg hE2_nonneg, abs_of_pos hr_inv_pos] using hgood.2.1
    have hE3 : E_score k ω ≤ M₃ * r_half := by
      simpa [abs_of_nonneg hE3_nonneg, abs_of_pos hr_half_pos] using hgood.2.2
    let B_hat_k : Fin cfg.S → ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ :=
      fun s ↦ kruskalTensor (B_hat_fac k s ω)
    let B_cv_k : Fin cfg.J → Fin cfg.S → ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ :=
      fun j s ↦ kruskalTensor (B_cv_fac k j s ω)
    have hB_hat_mem : ∀ s : Fin cfg.S, B_hat_k s ∈ cfg.BSpace := by
      intro s
      refine hBstar_ball s _ ?_
      rw [map_sub]
      have hs_le : ‖vecEuclideanEquiv cfg.p (B_hat_k s) - vecEuclideanEquiv cfg.p (B_star s)‖ ≤
          E_hat k ω := by
        dsimp only [E_hat, B_hat_k]
        exact Finset.single_le_sum
          (f := fun s' ↦ ‖vecEuclideanEquiv cfg.p (kruskalTensor (B_hat_fac k s' ω)) -
            vecEuclideanEquiv cfg.p (B_star s')‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ s)
      have hM1_le : M₁ * r_inv ≤ M_12 * r_inv :=
        mul_le_mul_of_nonneg_right (by dsimp [M_12]; linarith [hM₂.le]) hr_inv_pos.le
      linarith only [hs_le, hE1, hM1_le, hdelta_k]
    have hB_cv_mem : ∀ (j : Fin cfg.J) (s : Fin cfg.S), B_cv_k j s ∈ cfg.BSpace := by
      intro j s
      refine hBstar_ball s _ ?_
      rw [map_sub]
      have hjs_le : ‖vecEuclideanEquiv cfg.p (B_cv_k j s) - vecEuclideanEquiv cfg.p (B_star s)‖ ≤
          E_cv k ω := by
        dsimp only [E_cv, B_cv_k]
        refine (Finset.single_le_sum
          (f := fun s' ↦ ‖vecEuclideanEquiv cfg.p (kruskalTensor (B_cv_fac k j s' ω)) -
            vecEuclideanEquiv cfg.p (B_star s')‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ s)).trans ?_
        exact Finset.single_le_sum
          (f := fun j' ↦ ∑ s', ‖vecEuclideanEquiv cfg.p (kruskalTensor (B_cv_fac k j' s' ω)) -
            vecEuclideanEquiv cfg.p (B_star s')‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      have hM2_le : M₂ * r_inv ≤ M_12 * r_inv :=
        mul_le_mul_of_nonneg_right (by dsimp [M_12]; linarith [hM₁.le]) hr_inv_pos.le
      linarith only [hjs_le, hE2, hM2_le, hdelta_k]
    have hw_hat_mem : ∀ w : WeightSimplex cfg.S, modelAvgTensor B_hat_k w ∈ cfg.BSpace := fun w ↦
      cfg.hBSpace_convex.sum_mem (fun s _ ↦ w.weights_nonneg s) (by simp) fun s _ ↦ hB_hat_mem s
    have hw_star_mem : ∀ w : WeightSimplex cfg.S, modelAvgTensor B_star w ∈ cfg.BSpace := fun w ↦
      cfg.hBSpace_convex.sum_mem (fun s _ ↦ w.weights_nonneg s) (by simp) fun s _ ↦ hBstar_mem s
    have hkl_diff_unif : ∀ w : WeightSimplex cfg.S,
        |klLoss cfg.fam (cfg.X k) cfg.B0 B_hat_k w -
          klLossStar cfg.fam (cfg.X k) cfg.B0 B_star w| ≤
          K_breg * (M₁ ^ 2 + 4 * M_B * M₁) * r_half := by
      intro w
      rw [klLoss_def, klLossStar_def]
      have hdiff := bregman_tensor_diff_le hc4 hc5 hB0_mem (hw_star_mem w) (hw_hat_mem w) hk4
      have hd_hat_star :
          ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w) -
            vecEuclideanEquiv cfg.p (modelAvgTensor B_star w)‖ ≤ M₁ * r_inv :=
        (norm_modelAvgTensor_sub_le B_hat_k B_star w).trans hE1
      have hd_star_0 :
          ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_star w) -
            vecEuclideanEquiv cfg.p cfg.B0‖ ≤ 2 * M_B := by
        calc ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_star w) -
              vecEuclideanEquiv cfg.p cfg.B0‖
            ≤ ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_star w)‖ +
                ‖vecEuclideanEquiv cfg.p cfg.B0‖ := norm_sub_le _ _
          _ ≤ M_B + M_B := add_le_add (hBSpace_norm _ (hw_star_mem w)) (hBSpace_norm _ hB0_mem)
          _ = 2 * M_B := by ring
      have hn_r_sq : (cfg.n k : ℝ) * (M₁ * r_inv) ^ 2 = M₁ ^ 2 := by
        have hn_eq : (cfg.n k : ℝ) * (r_inv * r_inv) = 1 := by
          have hn_pos : (0 : ℝ) < cfg.n k := Nat.cast_pos.mpr (cfg.n_pos k)
          dsimp [r_inv]
          rw [← Real.rpow_add hn_pos]
          have hhalf : -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 := by norm_num
          rw [hhalf, Real.rpow_neg_one, mul_inv_cancel₀ hn_pos.ne']
        calc (cfg.n k : ℝ) * (M₁ * r_inv) ^ 2
            = M₁ ^ 2 * ((cfg.n k : ℝ) * (r_inv * r_inv)) := by ring
          _ = M₁ ^ 2 := by rw [hn_eq, mul_one]
      have hn_r_lin : (cfg.n k : ℝ) * (M₁ * r_inv) = M₁ * r_half := by
        have hn_eq : (cfg.n k : ℝ) * r_inv = r_half := by
          have hn_pos : (0 : ℝ) < cfg.n k := Nat.cast_pos.mpr (cfg.n_pos k)
          dsimp [r_inv, r_half]
          nth_rw 1 [← Real.rpow_one (cfg.n k : ℝ)]
          rw [← Real.rpow_add hn_pos]
          norm_num
        calc (cfg.n k : ℝ) * (M₁ * r_inv)
            = M₁ * ((cfg.n k : ℝ) * r_inv) := by ring
          _ = M₁ * r_half := by rw [hn_eq]
      have hK_nonneg : 0 ≤ K_breg := by
        dsimp [K_breg]; have := cfg.fam.hphi; have := hc5.hc3; have := hc4.hc_max; positivity
      have hq_term : K_breg * (cfg.n k : ℝ) *
          ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w) -
            vecEuclideanEquiv cfg.p (modelAvgTensor B_star w)‖ ^ 2 ≤
          K_breg * M₁ ^ 2 * r_half := by
        calc K_breg * (cfg.n k : ℝ) *
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w) -
                vecEuclideanEquiv cfg.p (modelAvgTensor B_star w)‖ ^ 2
            ≤ K_breg * (cfg.n k : ℝ) * (M₁ * r_inv) ^ 2 := by gcongr
          _ = K_breg * ((cfg.n k : ℝ) * (M₁ * r_inv) ^ 2) := by ring
          _ = K_breg * M₁ ^ 2 := by rw [hn_r_sq]
          _ ≤ K_breg * M₁ ^ 2 * r_half := by
              have h1 : (1 : ℝ) ≤ r_half :=
                Real.one_le_rpow (Nat.one_le_cast.mpr (cfg.n_pos k)) (by norm_num)
              exact le_mul_of_one_le_right (by positivity) h1
      have hl_term : 2 * K_breg * (cfg.n k : ℝ) *
          ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_star w) -
            vecEuclideanEquiv cfg.p cfg.B0‖ *
          ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w) -
            vecEuclideanEquiv cfg.p (modelAvgTensor B_star w)‖ ≤
          K_breg * (4 * M_B * M₁) * r_half := by
        calc 2 * K_breg * (cfg.n k : ℝ) *
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_star w) -
                vecEuclideanEquiv cfg.p cfg.B0‖ *
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w) -
                vecEuclideanEquiv cfg.p (modelAvgTensor B_star w)‖
            ≤ 2 * K_breg * (cfg.n k : ℝ) * (2 * M_B) * (M₁ * r_inv) := by gcongr
          _ = 4 * K_breg * M_B * ((cfg.n k : ℝ) * (M₁ * r_inv)) := by ring
          _ = 4 * K_breg * M_B * (M₁ * r_half) := by rw [hn_r_lin]
          _ = K_breg * (4 * M_B * M₁) * r_half := by ring
      dsimp [K_breg] at hq_term hl_term
      linarith
    have hrem_unif : ∀ w : WeightSimplex cfg.S,
        |cvPlugInRemainder cfg.fam cfg.J (cfg.n0 k) (cfg.X k) cfg.B0 B_hat_k B_cv_k w| ≤
          (cfg.J : ℝ) * (K_breg * (M_12 ^ 2 + 4 * M_B * M_12)) * r_half := by
      intro w
      refine (abs_cvPlugInRemainder_le hc4 hc5 hB0_mem hB_hat_mem hB_cv_mem hk4 w).trans ?_
      have hterm_j : ∀ j : Fin cfg.J,
          cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * (cfg.n k : ℝ) *
            ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w) -
              vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w)‖ ^ 2 +
          2 * cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * (cfg.n k : ℝ) *
            ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w) - vecEuclideanEquiv cfg.p cfg.B0‖ *
            ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w) -
              vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w)‖ ≤
          K_breg * (M_12 ^ 2 + 4 * M_B * M_12) * r_half := by
        intro j
        have hd_cv_hat :
            ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w) -
              vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w)‖ ≤ M_12 * r_inv := by
          have htri :
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w) -
                vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w)‖ ≤
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w) -
                vecEuclideanEquiv cfg.p (modelAvgTensor B_star w)‖ +
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w) -
                vecEuclideanEquiv cfg.p (modelAvgTensor B_star w)‖ := by
            simpa using norm_sub_le
              (vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w) -
                vecEuclideanEquiv cfg.p (modelAvgTensor B_star w))
              (vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w) -
                vecEuclideanEquiv cfg.p (modelAvgTensor B_star w))
          have hcv_j :
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w) -
                vecEuclideanEquiv cfg.p (modelAvgTensor B_star w)‖ ≤ E_cv k ω := by
            dsimp only [E_cv, B_cv_k]
            exact (norm_modelAvgTensor_sub_le (fun s ↦ kruskalTensor (B_cv_fac k j s ω))
                B_star w).trans
              (Finset.single_le_sum
                (f := fun j' ↦ ∑ s, ‖vecEuclideanEquiv cfg.p (kruskalTensor (B_cv_fac k j' s ω)) -
                  vecEuclideanEquiv cfg.p (B_star s)‖)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
                (Finset.mem_univ j))
          have hhat_s :
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w) -
                vecEuclideanEquiv cfg.p (modelAvgTensor B_star w)‖ ≤ E_hat k ω :=
            norm_modelAvgTensor_sub_le B_hat_k B_star w
          dsimp [M_12]; linarith
        have hd_hat_0 :
            ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w) -
              vecEuclideanEquiv cfg.p cfg.B0‖ ≤ 2 * M_B := by
          calc ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w) -
                vecEuclideanEquiv cfg.p cfg.B0‖
              ≤ ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w)‖ +
                  ‖vecEuclideanEquiv cfg.p cfg.B0‖ := norm_sub_le _ _
            _ ≤ M_B + M_B := add_le_add (hBSpace_norm _ (hw_hat_mem w)) (hBSpace_norm _ hB0_mem)
            _ = 2 * M_B := by ring
        have hn_r_sq : (cfg.n k : ℝ) * (M_12 * r_inv) ^ 2 = M_12 ^ 2 := by
          have hn_eq : (cfg.n k : ℝ) * (r_inv * r_inv) = 1 := by
            have hn_pos : (0 : ℝ) < cfg.n k := Nat.cast_pos.mpr (cfg.n_pos k)
            dsimp [r_inv]
            rw [← Real.rpow_add hn_pos]
            have hhalf : -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 := by norm_num
            rw [hhalf, Real.rpow_neg_one, mul_inv_cancel₀ hn_pos.ne']
          calc (cfg.n k : ℝ) * (M_12 * r_inv) ^ 2
              = M_12 ^ 2 * ((cfg.n k : ℝ) * (r_inv * r_inv)) := by ring
            _ = M_12 ^ 2 := by rw [hn_eq, mul_one]
        have hn_r_lin : (cfg.n k : ℝ) * (M_12 * r_inv) = M_12 * r_half := by
          have hn_eq : (cfg.n k : ℝ) * r_inv = r_half := by
            have hn_pos : (0 : ℝ) < cfg.n k := Nat.cast_pos.mpr (cfg.n_pos k)
            dsimp [r_inv, r_half]
            nth_rw 1 [← Real.rpow_one (cfg.n k : ℝ)]
            rw [← Real.rpow_add hn_pos]
            norm_num
          calc (cfg.n k : ℝ) * (M_12 * r_inv)
              = M_12 * ((cfg.n k : ℝ) * r_inv) := by ring
            _ = M_12 * r_half := by rw [hn_eq]
        have hK_nonneg : 0 ≤ K_breg := by
          dsimp [K_breg]; have := cfg.fam.hphi; have := hc5.hc3; have := hc4.hc_max; positivity
        have hq_term : K_breg * (cfg.n k : ℝ) *
            ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w) -
              vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w)‖ ^ 2 ≤
            K_breg * M_12 ^ 2 * r_half := by
          calc K_breg * (cfg.n k : ℝ) *
                ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w) -
                  vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w)‖ ^ 2
              ≤ K_breg * (cfg.n k : ℝ) * (M_12 * r_inv) ^ 2 := by gcongr
            _ = K_breg * ((cfg.n k : ℝ) * (M_12 * r_inv) ^ 2) := by ring
            _ = K_breg * M_12 ^ 2 := by rw [hn_r_sq]
            _ ≤ K_breg * M_12 ^ 2 * r_half := by
                have h1 : (1 : ℝ) ≤ r_half :=
                  Real.one_le_rpow (Nat.one_le_cast.mpr (cfg.n_pos k)) (by norm_num)
                exact le_mul_of_one_le_right (by positivity) h1
        have hl_term : 2 * K_breg * (cfg.n k : ℝ) *
            ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w) -
              vecEuclideanEquiv cfg.p cfg.B0‖ *
            ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w) -
              vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w)‖ ≤
            K_breg * (4 * M_B * M_12) * r_half := by
          calc 2 * K_breg * (cfg.n k : ℝ) *
                ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w) -
                  vecEuclideanEquiv cfg.p cfg.B0‖ *
                ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w) -
                  vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w)‖
              ≤ 2 * K_breg * (cfg.n k : ℝ) * (2 * M_B) * (M_12 * r_inv) := by gcongr
            _ = 4 * K_breg * M_B * ((cfg.n k : ℝ) * (M_12 * r_inv)) := by ring
            _ = 4 * K_breg * M_B * (M_12 * r_half) := by rw [hn_r_lin]
            _ = K_breg * (4 * M_B * M_12) * r_half := by ring
        dsimp [K_breg] at hq_term hl_term
        linarith
      calc ∑ j : Fin cfg.J,
            (cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * (cfg.n k : ℝ) *
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w) -
                vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w)‖ ^ 2 +
            2 * cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * (cfg.n k : ℝ) *
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w) -
                vecEuclideanEquiv cfg.p cfg.B0‖ *
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w) -
                vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w)‖)
          ≤ ∑ _j : Fin cfg.J, K_breg * (M_12 ^ 2 + 4 * M_B * M_12) * r_half :=
            Finset.sum_le_sum fun j _ ↦ hterm_j j
        _ = (cfg.J : ℝ) * (K_breg * (M_12 ^ 2 + 4 * M_B * M_12)) * r_half := by
            simp [nsmul_eq_mul]; ring
    have hscore_unif : ∀ w : WeightSimplex cfg.S,
        2 * cfg.fam.phi⁻¹ * ∑ j : Fin cfg.J,
          ‖vecEuclideanEquiv cfg.p
            (modelAvgTensor (fun s ↦ B_cv_k j s) (w_hat k ω) -
              modelAvgTensor (fun s ↦ B_cv_k j s) w)‖ *
          ‖∑ i : Fin (cfg.n0 k),
            (y k (foldIdx cfg.J (cfg.n0 k) j i) ω -
              cfg.fam.canonicalMean
                (Matrix.frobeniusInner cfg.B0 (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i)))) •
              vecEuclideanEquiv cfg.p (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i))‖ ≤
        2 * cfg.fam.phi⁻¹ * (4 * M_B) * M₃ * r_half := by
      intro w
      have hphi_nonneg : 0 ≤ 2 * cfg.fam.phi⁻¹ := by have := cfg.fam.hphi; positivity
      have hsum_le :
          ∑ j : Fin cfg.J,
            ‖vecEuclideanEquiv cfg.p
              (modelAvgTensor (fun s ↦ B_cv_k j s) (w_hat k ω) -
                modelAvgTensor (fun s ↦ B_cv_k j s) w)‖ *
            ‖∑ i : Fin (cfg.n0 k),
              (y k (foldIdx cfg.J (cfg.n0 k) j i) ω -
                cfg.fam.canonicalMean
                  (Matrix.frobeniusInner cfg.B0 (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i)))) •
                vecEuclideanEquiv cfg.p (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i))‖ ≤
          (4 * M_B) * E_score k ω := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hcv_mem1 : modelAvgTensor (fun s ↦ B_cv_k j s) (w_hat k ω) ∈ cfg.BSpace :=
          cfg.hBSpace_convex.sum_mem (fun s _ ↦ (w_hat k ω).weights_nonneg s) (by simp)
            fun s _ ↦ hB_cv_mem j s
        have hcv_mem2 : modelAvgTensor (fun s ↦ B_cv_k j s) w ∈ cfg.BSpace :=
          cfg.hBSpace_convex.sum_mem (fun s _ ↦ w.weights_nonneg s) (by simp)
            fun s _ ↦ hB_cv_mem j s
        have hd_le :
            ‖vecEuclideanEquiv cfg.p
              (modelAvgTensor (fun s ↦ B_cv_k j s) (w_hat k ω) -
                modelAvgTensor (fun s ↦ B_cv_k j s) w)‖ ≤ 4 * M_B := by
          rw [map_sub]
          calc ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) (w_hat k ω)) -
                vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w)‖
              ≤ ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) (w_hat k ω))‖ +
                  ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w)‖ :=
                norm_sub_le _ _
            _ ≤ M_B + M_B :=
                add_le_add (hBSpace_norm _ hcv_mem1) (hBSpace_norm _ hcv_mem2)
            _ ≤ 4 * M_B := by linarith
        exact mul_le_mul_of_nonneg_right hd_le (norm_nonneg _)
      calc 2 * cfg.fam.phi⁻¹ * ∑ j : Fin cfg.J,
            ‖vecEuclideanEquiv cfg.p
              (modelAvgTensor (fun s ↦ B_cv_k j s) (w_hat k ω) -
                modelAvgTensor (fun s ↦ B_cv_k j s) w)‖ *
            ‖∑ i : Fin (cfg.n0 k),
              (y k (foldIdx cfg.J (cfg.n0 k) j i) ω -
                cfg.fam.canonicalMean
                  (Matrix.frobeniusInner cfg.B0 (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i)))) •
                vecEuclideanEquiv cfg.p (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i))‖
          ≤ 2 * cfg.fam.phi⁻¹ * ((4 * M_B) * E_score k ω) :=
            mul_le_mul_of_nonneg_left hsum_le hphi_nonneg
        _ ≤ 2 * cfg.fam.phi⁻¹ * ((4 * M_B) * (M₃ * r_half)) := by gcongr
        _ = 2 * cfg.fam.phi⁻¹ * (4 * M_B) * M₃ * r_half := by ring
    have hopt_w : ∀ w : WeightSimplex cfg.S,
        klLoss cfg.fam (cfg.X k) cfg.B0 B_hat_k (w_hat k ω) ≤
          klLoss cfg.fam (cfg.X k) cfg.B0 B_hat_k w + 3 * C_tot * r_half := by
      intro w
      have h1 := klLoss_le_of_isMinOn_cvCriterion cfg.fam cfg.J (cfg.n0 k) (cfg.X k) (y k · ω)
        cfg.B0 B_hat_k B_cv_k (hw_hat k ω) w
      dsimp only at h1
      have h2 := hrem_unif w
      have h3 := hrem_unif (w_hat k ω)
      have h4 := hscore_unif w
      have hC_ge : (cfg.J : ℝ) * (K_breg * (M_12 ^ 2 + 4 * M_B * M_12)) +
          2 * cfg.fam.phi⁻¹ * (4 * M_B) * M₃ ≤ C_tot := by
        have hK_nonneg : 0 ≤ K_breg := by
          dsimp [K_breg]; have := cfg.fam.hphi; have := hc5.hc3; have := hc4.hc_max; positivity
        have h1_nonneg : 0 ≤ K_breg * (M₁ ^ 2 + 4 * M_B * M₁) := by positivity
        dsimp [C_tot]
        linarith only [h1_nonneg]
      have hCr :
          ((cfg.J : ℝ) * (K_breg * (M_12 ^ 2 + 4 * M_B * M_12)) +
            2 * cfg.fam.phi⁻¹ * (4 * M_B) * M₃) * r_half ≤ C_tot * r_half :=
        mul_le_mul_of_nonneg_right hC_ge hr_half_pos.le
      have hsum_err :
          |cvPlugInRemainder cfg.fam cfg.J (cfg.n0 k) (cfg.X k) cfg.B0 B_hat_k B_cv_k w| +
          |cvPlugInRemainder cfg.fam cfg.J (cfg.n0 k) (cfg.X k) cfg.B0 B_hat_k B_cv_k (w_hat k ω)| +
          2 * cfg.fam.phi⁻¹ * ∑ j : Fin cfg.J,
            ‖vecEuclideanEquiv cfg.p
              (modelAvgTensor (fun s ↦ B_cv_k j s) (w_hat k ω) -
                modelAvgTensor (fun s ↦ B_cv_k j s) w)‖ *
            ‖∑ i : Fin (cfg.n0 k),
              (y k (foldIdx cfg.J (cfg.n0 k) j i) ω -
                cfg.fam.canonicalMean
                  (Matrix.frobeniusInner cfg.B0 (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i)))) •
                vecEuclideanEquiv cfg.p (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i))‖ ≤
          3 * C_tot * r_half := by
        have hJ_nonneg :
            0 ≤ (cfg.J : ℝ) * (K_breg * (M_12 ^ 2 + 4 * M_B * M_12)) * r_half := by
          have hK_nonneg : 0 ≤ K_breg := by
            dsimp [K_breg]; have := cfg.fam.hphi; have := hc5.hc3; have := hc4.hc_max; positivity
          positivity
        have hscore_nonneg : 0 ≤ 2 * cfg.fam.phi⁻¹ * (4 * M_B) * M₃ * r_half := by
          have := cfg.fam.hphi; positivity
        linarith only [h2, h3, h4, hCr, hJ_nonneg, hscore_nonneg]
      linarith only [h1, hsum_err]
    have hkl_hat_nonneg : ∀ w : WeightSimplex cfg.S,
        0 ≤ klLoss cfg.fam (cfg.X k) cfg.B0 B_hat_k w := by
      intro w
      rw [klLoss_def, klLossTensor_def]
      refine mul_nonneg (by have := cfg.fam.hphi; positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
      exact le_trans (by have := hc5.hc4; positivity)
        (bregman_sandwich_on_BSpace hc5 hB0_mem (hw_hat_mem w) k i).1
    have hkl_star_nonneg : ∀ w : WeightSimplex cfg.S,
        0 ≤ klLossStar cfg.fam (cfg.X k) cfg.B0 B_star w := by
      intro w
      rw [klLossStar_def, klLossTensor_def]
      refine mul_nonneg (by have := cfg.fam.hphi; positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
      exact le_trans (by have := hc5.hc4; positivity)
        (bregman_sandwich_on_BSpace hc5 hB0_mem (hw_star_mem w) k i).1
    set inf_hat : ℝ := sInf (Set.range (klLoss cfg.fam (cfg.X k) cfg.B0 B_hat_k))
    set xi_k : ℝ := xiInf cfg.fam (cfg.X k) cfg.B0 B_star
    have hinf_hat_nonneg : 0 ≤ inf_hat := Real.sInf_nonneg (Set.forall_mem_range.mpr hkl_hat_nonneg)
    have hinf_le_hat : inf_hat ≤ klLoss cfg.fam (cfg.X k) cfg.B0 B_hat_k (w_hat k ω) :=
      csInf_le ⟨0, Set.forall_mem_range.mpr hkl_hat_nonneg⟩ ⟨w_hat k ω, rfl⟩
    have hhat_le_inf :
        klLoss cfg.fam (cfg.X k) cfg.B0 B_hat_k (w_hat k ω) ≤ inf_hat + 3 * C_tot * r_half := by
      have hle_all : ∀ w : WeightSimplex cfg.S,
          klLoss cfg.fam (cfg.X k) cfg.B0 B_hat_k (w_hat k ω) - 3 * C_tot * r_half ≤
            klLoss cfg.fam (cfg.X k) cfg.B0 B_hat_k w := fun w ↦ by linarith [hopt_w w]
      have : Nonempty (WeightSimplex cfg.S) := ⟨Convexity.StdSimplex.single ⟨0, cfg.hS⟩⟩
      have hle_csInf := le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr hle_all)
      linarith
    have hinf_diff : |inf_hat - xi_k| ≤ C_tot * r_half := by
      have hC_ge1 : K_breg * (M₁ ^ 2 + 4 * M_B * M₁) ≤ C_tot := by
        have hK_nonneg : 0 ≤ K_breg := by
          dsimp [K_breg]; have := cfg.fam.hphi; have := hc5.hc3; have := hc4.hc_max; positivity
        have := cfg.fam.hphi
        have hrem_nonneg : 0 ≤ (cfg.J : ℝ) * (K_breg * (M_12 ^ 2 + 4 * M_B * M_12)) +
            2 * cfg.fam.phi⁻¹ * (4 * M_B) * M₃ := by positivity
        dsimp [C_tot]
        linarith only [hrem_nonneg]
      have hpt : ∀ w : WeightSimplex cfg.S,
          |klLoss cfg.fam (cfg.X k) cfg.B0 B_hat_k w -
            klLossStar cfg.fam (cfg.X k) cfg.B0 B_star w| ≤ C_tot * r_half := fun w ↦
        (hkl_diff_unif w).trans (mul_le_mul_of_nonneg_right hC_ge1 hr_half_pos.le)
      have : Nonempty (WeightSimplex cfg.S) := ⟨Convexity.StdSimplex.single ⟨0, cfg.hS⟩⟩
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h1 : ∀ w : WeightSimplex cfg.S,
            xi_k - C_tot * r_half ≤ klLoss cfg.fam (cfg.X k) cfg.B0 B_hat_k w := by
          intro w
          have hxi_le : xi_k ≤ klLossStar cfg.fam (cfg.X k) cfg.B0 B_star w :=
            csInf_le ⟨0, Set.forall_mem_range.mpr hkl_star_nonneg⟩ ⟨w, rfl⟩
          have hpt1 := (abs_le.mp (hpt w)).1
          linarith only [hxi_le, hpt1]
        have hinf1 := le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr h1)
        linarith only [hinf1]
      · have h2 : ∀ w : WeightSimplex cfg.S,
            inf_hat - C_tot * r_half ≤ klLossStar cfg.fam (cfg.X k) cfg.B0 B_star w := by
          intro w
          have hinf_le : inf_hat ≤ klLoss cfg.fam (cfg.X k) cfg.B0 B_hat_k w :=
            csInf_le ⟨0, Set.forall_mem_range.mpr hkl_hat_nonneg⟩ ⟨w, rfl⟩
          have hpt2 := (abs_le.mp (hpt w)).2
          linarith only [hinf_le, hpt2]
        have hinf2 := le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr h2)
        dsimp only [xi_k]
        rw [xiInf_def]
        linarith only [hinf2]
    have hCr_small : C_tot * r_half ≤ min (1 / 2) (η / 12) * xi_k := by
      have h1 := mul_le_mul_of_nonneg_right hratio_k hxi_pos.le
      have hcancel : C_tot * (r_half * xi_k⁻¹) * xi_k = C_tot * r_half := by
        field_simp [hxi_pos.ne']
      linarith only [h1, hcancel]
    have hCr_le_half : C_tot * r_half ≤ (1 / 2) * xi_k :=
      hCr_small.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hxi_pos.le)
    have hCr_le_eta : C_tot * r_half ≤ (η / 12) * xi_k :=
      hCr_small.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hxi_pos.le)
    have hinf_pos : (1 / 2) * xi_k ≤ inf_hat := by
      have hdiff1 := (abs_le.mp hinf_diff).1
      linarith only [hdiff1, hCr_le_half]
    have hinf_strict_pos : 0 < inf_hat := by linarith only [hxi_pos, hinf_pos]
    have hratio_sub_nonneg :
        0 ≤ klLoss cfg.fam (cfg.X k) cfg.B0 B_hat_k (w_hat k ω) / inf_hat - 1 := by
      rw [sub_nonneg, one_le_div hinf_strict_pos]
      exact hinf_le_hat
    have hratio_sub_le :
        klLoss cfg.fam (cfg.X k) cfg.B0 B_hat_k (w_hat k ω) / inf_hat - 1 ≤ η := by
      rw [div_sub_one hinf_strict_pos.ne', div_le_iff₀ hinf_strict_pos]
      have hstep : 3 * (η / 12 * xi_k) ≤ η / 2 * inf_hat := by
        have hmul := mul_le_mul_of_nonneg_left hinf_pos (show 0 ≤ η / 6 by positivity)
        linarith only [hmul]
      have heta_inf_nonneg : 0 ≤ η * inf_hat := mul_nonneg hη.le hinf_hat_nonneg
      linarith only [hhat_le_inf, hCr_le_eta, hstep, heta_inf_nonneg]
    have habs_le :
        |klLoss cfg.fam (cfg.X k) cfg.B0 B_hat_k (w_hat k ω) / inf_hat - 1| ≤ η := by
      rw [abs_of_nonneg hratio_sub_nonneg]
      exact hratio_sub_le
    exact not_lt.mpr habs_le hω
  have hmeas_union :
      P.real ({ω | M₁ * |r_inv| < |E_hat k ω|} ∪
        ({ω | M₂ * |r_inv| < |E_cv k ω|} ∪ {ω | M₃ * |r_half| < |E_score k ω|})) ≤ ε := by
    refine (measureReal_union_le _ _).trans ?_
    refine (add_le_add (htail₁ k) ((measureReal_union_le _ _).trans
      (add_le_add (htail₂ k) (htail₃ k)))).trans ?_
    linarith
  exact (measureReal_mono hsub_bad).trans hmeas_union

end TheoremOne

end Papers.arxiv_2311_13412
