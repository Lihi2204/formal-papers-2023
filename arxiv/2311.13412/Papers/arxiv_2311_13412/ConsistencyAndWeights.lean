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

public import Papers.arxiv_2311_13412.AsymptoticOptimality

/-!
# Consistency and Underfitted Model Weights of TRMA (Theorems 2 & 3)

Formalizes Sections 3.2 and 3.3 of Bu, Liang, Zhang, and Zou (2023), *Improving tensor regression
by optimal model averaging* (`arXiv:2311.13412v1`):

* **Theorem 2 (`\label{thm2}`, `consistency_trma`)**: When correct candidate models exist in the
  candidate set ($\exists s^*,\ \mathcal{B}^*_{(s^*)} = \mathcal{B}_0$) and Conditions 1–5 hold
  with uncorrelated bounded-variance response errors, the TRMA tensor estimator converges to the
  true coefficient tensor $\mathcal{B}_0$ at rate $n_k^{-1/2}$:
  $$\|\mathrm{vec}(\widehat{\mathcal{B}}_k(\widehat{\mathbf{w}}_k)) - \mathrm{vec}(\mathcal{B}_0)\|
    = O_p(n_k^{-1/2}).$$
* **Theorem 3 (`\label{thm3}`, `underfitted_weights_tendsto_zero`)**: When correct models
  $s \ge s_0$ exist in the candidate set and Conditions 1–5 and Condition 7
  ($\min_{1 \le j \le J} \lambda_{\min}(\Delta_{j, k} \Delta_{j, k}^\top) \ge c_0$ a.s.) hold,
  the total weight $\widehat{w}_{\Delta, k} = \sum_{s < s_0} \widehat{w}_{k, s}$ assigned to the
  underfitted models satisfies $\widehat{w}_{\Delta, k} = O_p(n_k^{-1/2})$ and hence
  $\widehat{w}_{\Delta, k} = o_p(1)$.

## Main declarations

* `quadratic_bound_root`: elementary bound $\alpha x^2 \le \beta x + \gamma \implies x \le
  \beta / \alpha + \sqrt{\gamma / \alpha} + 1$ for $\alpha > 0$ and $\beta, \gamma, x \ge 0$.
* `consistency_trma`: **Theorem 2** establishing
  $\|\mathrm{vec}(\widehat{\mathcal{B}}_k(\widehat{\mathbf{w}}_k)) - \mathrm{vec}(\mathcal{B}_0)\|
  = O_p(n_k^{-1/2})$.
* `underfittedWeightSum`: total weight $\widehat{w}_\Delta = \sum_{s < s_0} w_s$ assigned to the
  first $s_0$ underfitted candidate models.
* `underfitted_gram_quadratic_form`: exact identity
  $\langle \mathbf{w}_\Delta, (\Delta_j \Delta_j^\top) \mathbf{w}_\Delta \rangle =
  \|\mathrm{vec}(\sum_{r < s_0} w_r (\widehat{\mathcal{B}}^{[-j]}_{(r)} -
  \widehat{\mathcal{B}}^{[-j]}_{(s_0)}))\|^2$ and spectral lower bound via Condition 7.
* `isBigOInProbability_underfittedWeightSum`: $O_p(n_k^{-1/2})$ convergence rate for
  $\widehat{w}_{\Delta, k}$.
* `underfitted_weights_tendsto_zero`: **Theorem 3** establishing
  $\widehat{w}_{\Delta, k} = o_p(1)$.

## Source correspondence

* Section 3.2 (`Consistency`, Theorem 2): `quadratic_bound_root`,
  `consistency_trma`.
* Section 3.3 (`Weights of misclassified models`, Theorem 3):
  `underfittedWeightSum`, `underfitted_gram_quadratic_form`,
  `isBigOInProbability_underfittedWeightSum`, `underfitted_weights_tendsto_zero`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix InnerProductSpace

namespace Papers.arxiv_2311_13412

/-! ### 1. Theorem 2: $\sqrt{n}$-Consistency when Correct Models Exist -/

section Consistency

/-- Elementary quadratic inequality root bound: if $\alpha > 0$, $\beta \ge 0$, $\gamma \ge 0$,
$x \ge 0$, and $\alpha x^2 \le \beta x + \gamma$, then
$x \le \beta / \alpha + \sqrt{\gamma / \alpha} + 1$. -/
theorem quadratic_bound_root {α β γ x : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hquad : α * x ^ 2 ≤ β * x + γ) :
    x ≤ β / α + Real.sqrt (γ / α) + 1 := by
  by_contra hlt
  push Not at hlt
  have hsqrt_nonneg : 0 ≤ Real.sqrt (γ / α) := Real.sqrt_nonneg _
  have hba_nonneg : 0 ≤ β / α := div_nonneg hβ hα.le
  have hx_pos : 0 < x := by linarith only [hlt, hba_nonneg, hsqrt_nonneg]
  have h1 : β / α + Real.sqrt (γ / α) < x := by linarith only [hlt]
  have h2 : α * (β / α + Real.sqrt (γ / α)) < α * x := mul_lt_mul_of_pos_left h1 hα
  have hα_ba : α * (β / α) = β := mul_div_cancel₀ β hα.ne'
  have hα_sq : α * Real.sqrt (γ / α) < α * x - β := by linarith only [h2, hα_ba]
  have hprod : α * Real.sqrt (γ / α) * x < (α * x - β) * x :=
    mul_lt_mul_of_pos_right hα_sq hx_pos
  have hx_gt_sqrt : Real.sqrt (γ / α) < x := by linarith only [hlt, hba_nonneg]
  have hsq_lt : γ / α < x ^ 2 := by
    have hmul := mul_lt_mul'' hx_gt_sqrt hx_gt_sqrt hsqrt_nonneg hsqrt_nonneg
    rw [Real.mul_self_sqrt (div_nonneg hγ hα.le), ← sq] at hmul
    exact hmul
  have hγ_lt : γ < α * x ^ 2 := by
    have h1' := (div_lt_iff₀ hα).mp hsq_lt
    have hcomm : x ^ 2 * α = α * x ^ 2 := by ring
    linarith only [h1', hcomm]
  have hγ_le_ax : γ ≤ α * Real.sqrt (γ / α) * x := by
    have h1' : γ ≤ α * (γ / α) := le_of_eq (mul_div_cancel₀ γ hα.ne').symm
    have h2' : Real.sqrt (γ / α) * Real.sqrt (γ / α) ≤ Real.sqrt (γ / α) * x :=
      mul_le_mul_of_nonneg_left hx_gt_sqrt.le hsqrt_nonneg
    rw [Real.mul_self_sqrt (div_nonneg hγ hα.le)] at h2'
    calc γ ≤ α * (γ / α) := h1'
      _ ≤ α * (Real.sqrt (γ / α) * x) := mul_le_mul_of_nonneg_left h2' hα.le
      _ = α * Real.sqrt (γ / α) * x := by ring
  have hsub_eq : (α * x - β) * x = α * x ^ 2 - β * x := by ring
  linarith only [hquad, hprod, hγ_le_ax, hsub_eq]

private lemma finset_sum_isBigOInProbability' {Ω ι : Type*} [MeasurableSpace Ω]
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

/-- **Theorem 2 (`\label{thm2}`, Consistency of TRMA)**:
Under Conditions 1–5 and uncorrelated centered response errors with bounded variance
$\mathbb{E}[\epsilon_{k, i}^2] \le \phi c_3$, if there exists a correct model
$s^* \in \{1, \dots, S\}$ with $\mathcal{B}^*_{(s^*)} = \mathcal{B}_0$, then the cross-validation
model-averaging tensor estimator converges to $\mathcal{B}_0$ at rate $\sqrt{n_k}$:
$$\|\mathrm{vec}(\widehat{\mathcal{B}}_k(\widehat{\mathbf{w}}_k)) - \mathrm{vec}(\mathcal{B}_0)\|
  = O_p(n_k^{-1/2}).$$ -/
theorem consistency_trma {Ω : Type*} [MeasurableSpace Ω]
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
    (h_correct : ∃ s_star : Fin cfg.S, kruskalTensor (B_star_fac s_star) = cfg.B0)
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
      cvCriterion cfg.fam cfg.J (cfg.n0 k) (cfg.X k) (fun i ↦ y k i ω)
        (fun j s ↦ kruskalTensor (B_cv_fac k j s ω)) (w_hat k ω) ≤
      cvCriterion cfg.fam cfg.J (cfg.n0 k) (cfg.X k) (fun i ↦ y k i ω)
        (fun j s ↦ kruskalTensor (B_cv_fac k j s ω)) w) :
    IsBigOInProbability (fun _ : ℕ ↦ P)
      (fun k ω ↦ ‖vecEuclideanEquiv cfg.p
        (modelAvgTensor (fun s ↦ kruskalTensor (B_hat_fac k s ω)) (w_hat k ω)) -
        vecEuclideanEquiv cfg.p cfg.B0‖)
      (fun k ↦ (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨_c0_grad, _MB_grad, _hc0_grad, _hMB_grad, _⟩ := hc2
  obtain ⟨s_star, hs_star⟩ := h_correct
  obtain ⟨M_B, δ, hMB_pos, hδ_pos, hBSpace_norm, _hB0_ball, hBstar_ball⟩ :=
    exists_radius_bound_BSpace hc1
  obtain ⟨hfull_vec, hcv_vec⟩ := isBigOInProbability_vec_sub_of_condition1 hc1
  let B_star : Fin cfg.S → ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ :=
    fun s ↦ kruskalTensor (B_star_fac s)
  let E_hat : ℕ → Ω → ℝ := fun k ω ↦
    ∑ s : Fin cfg.S, ‖vecEuclideanEquiv cfg.p (kruskalTensor (B_hat_fac k s ω)) -
      vecEuclideanEquiv cfg.p (B_star s)‖
  let E_cv : ℕ → Ω → ℝ := fun k ω ↦
    ∑ j : Fin cfg.J, ∑ s : Fin cfg.S,
      ‖vecEuclideanEquiv cfg.p (kruskalTensor (B_cv_fac k j s ω)) -
        vecEuclideanEquiv cfg.p (B_star s)‖
  let E_score : ℕ → Ω → ℝ := fun k ω ↦
    ∑ j : Fin cfg.J, ‖∑ i : Fin (cfg.n0 k),
      (y k (foldIdx cfg.J (cfg.n0 k) j i) ω -
        cfg.fam.canonicalMean
          (Matrix.frobeniusInner cfg.B0 (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i)))) •
        vecEuclideanEquiv cfg.p (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i))‖
  have hE_hat : IsBigOInProbability (fun _ : ℕ ↦ P) E_hat
      (fun k ↦ (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ))) :=
    finset_sum_isBigOInProbability' Finset.univ _ _ fun s _ ↦ hfull_vec s
  have hE_cv : IsBigOInProbability (fun _ : ℕ ↦ P) E_cv
      (fun k ↦ (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ))) :=
    finset_sum_isBigOInProbability' Finset.univ _ _ fun j _ ↦
      finset_sum_isBigOInProbability' Finset.univ _ _ fun s _ ↦ hcv_vec j s
  have hE_score : IsBigOInProbability (fun _ : ℕ ↦ P) E_score
      (fun k ↦ (cfg.n k : ℝ) ^ (1 / 2 : ℝ)) :=
    finset_sum_isBigOInProbability' Finset.univ _ _ fun j _ ↦
      isBigOInProbability_norm_fold_score_sum hc3 hc5 y h_int h_uncorr h_var j
  rw [isBigOInProbability_def]
  intro ε hε
  obtain ⟨M₁, hM₁, htail₁⟩ := (isBigOInProbability_def _ _ _).mp hE_hat (ε / 3) (by positivity)
  obtain ⟨M₂, hM₂, htail₂⟩ := (isBigOInProbability_def _ _ _).mp hE_cv (ε / 3) (by positivity)
  obtain ⟨M₃, hM₃, htail₃⟩ := (isBigOInProbability_def _ _ _).mp hE_score (ε / 3) (by positivity)
  have hB0_mem : cfg.B0 ∈ cfg.BSpace := interior_subset hc1.hB0_int
  have hBstar_mem : ∀ s : Fin cfg.S, B_star s ∈ cfg.BSpace := fun s ↦
    interior_subset (hc1.hBstar_int s)
  let M_12 : ℝ := M₁ + M₂
  let K_breg : ℝ := cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max
  let α : ℝ := cfg.fam.phi⁻¹ * hc5.c4 * hc4.c_min
  let β : ℝ := 2 * (cfg.J : ℝ) * K_breg * M_12 + 2 * cfg.fam.phi⁻¹ * M₃
  let γ : ℝ := 2 * cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * M₁ ^ 2 +
    (cfg.J : ℝ) * (K_breg * (M_12 ^ 2 + 2 * M₁ * M_12)) +
    (cfg.J : ℝ) * (K_breg * M_12 ^ 2) +
    6 * cfg.fam.phi⁻¹ * M_12 * M₃
  let M_quad : ℝ := β / α + Real.sqrt (γ / α) + 1
  have hα_pos : 0 < α := by
    have := cfg.fam.hphi; have := hc5.hc4; have := hc4.hc_min; positivity
  have hβ_nonneg : 0 ≤ β := by
    have := cfg.fam.hphi; have := hc5.hc3; have := hc4.hc_max; positivity
  have hγ_nonneg : 0 ≤ γ := by
    have := cfg.fam.hphi; have := hc5.hc3; have := hc4.hc_max; positivity
  have hM_quad_pos : 0 < M_quad := by
    have : 0 ≤ β / α := div_nonneg hβ_nonneg hα_pos.le
    have : 0 ≤ Real.sqrt (γ / α) := Real.sqrt_nonneg _
    dsimp [M_quad]; linarith
  have h_rn_inv_tendsto :
      Tendsto (fun k ↦ (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 0) := by
    have hn_rpow : Tendsto (fun k ↦ (cfg.n k : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.comp cfg.tendsto_n)
    refine (tendsto_inv_atTop_zero.comp hn_rpow).congr fun k ↦ ?_
    rw [Function.comp_apply, ← Real.rpow_neg (Nat.cast_nonneg _)]
  have hev_k4 : ∀ᶠ k in atTop, hc4.K4 ≤ k := eventually_ge_atTop hc4.K4
  have hev_delta : ∀ᶠ k in atTop, M_12 * (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ δ :=
    ((tendsto_const_nhds (x := M_12)).mul h_rn_inv_tendsto).eventually_le_const
      (by simpa using hδ_pos)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hev_k4.and hev_delta)
  -- Take M large enough to dominate both the large-k rate M_quad and the finite initial indices
  -- k < K₀ (where ‖vec(B_hat(w_hat) - B0)‖ ≤ 2 * M_B on the good event).
  let S_init : Finset ℕ := Finset.range (K₀ + 1)
  let M_init : ℝ := S_init.sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K₀)⟩
    (fun k ↦ (2 * M_B) * (cfg.n k : ℝ) ^ (1 / 2 : ℝ))
  have hM_init_nonneg : 0 ≤ M_init := by
    refine le_trans ?_ (Finset.le_sup' (fun k ↦ (2 * M_B) * (cfg.n k : ℝ) ^ (1 / 2 : ℝ))
      (Finset.mem_range.mpr (Nat.succ_pos K₀)))
    positivity
  refine ⟨max M_quad (max (M_init + M₁) 1), by positivity, fun k ↦ ?_⟩
  set r_inv : ℝ := (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ))
  set r_half : ℝ := (cfg.n k : ℝ) ^ (1 / 2 : ℝ)
  have hr_inv_pos : 0 < r_inv := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (cfg.n_pos k)) _
  have hr_half_pos : 0 < r_half := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (cfg.n_pos k)) _
  have hr_prod : r_inv * r_half = 1 := by
    have hn_pos : (0 : ℝ) < cfg.n k := Nat.cast_pos.mpr (cfg.n_pos k)
    dsimp [r_inv, r_half]
    rw [← Real.rpow_add hn_pos]
    norm_num
  have hsub_bad :
      {ω | max M_quad (max (M_init + M₁) 1) * |r_inv| <
        |‖vecEuclideanEquiv cfg.p
            (modelAvgTensor (fun s ↦ kruskalTensor (B_hat_fac k s ω)) (w_hat k ω)) -
          vecEuclideanEquiv cfg.p cfg.B0‖|} ⊆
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
    let d : ℝ :=
      ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω)) -
        vecEuclideanEquiv cfg.p cfg.B0‖
    by_cases hk_ge : K₀ ≤ k
    · obtain ⟨hk4, hdelta_k⟩ := hK₀ k hk_ge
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
      have hw_hat_mem : modelAvgTensor B_hat_k (w_hat k ω) ∈ cfg.BSpace :=
        cfg.hBSpace_convex.sum_mem (fun s _ ↦ (w_hat k ω).weights_nonneg s) (by simp)
          fun s _ ↦ hB_hat_mem s
      let w_star : WeightSimplex cfg.S := Convexity.StdSimplex.single s_star
      have hw_star_mem : modelAvgTensor B_hat_k w_star ∈ cfg.BSpace := by
        dsimp only [w_star]; rw [modelAvgTensor_single]; exact hB_hat_mem s_star
      have hd_wstar :
          ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w_star) -
            vecEuclideanEquiv cfg.p cfg.B0‖ ≤ M₁ * r_inv := by
        dsimp only [w_star]
        rw [modelAvgTensor_single, ← hs_star]
        have hs_le :
            ‖vecEuclideanEquiv cfg.p (B_hat_k s_star) -
              vecEuclideanEquiv cfg.p (B_star s_star)‖ ≤ E_hat k ω := by
          dsimp only [E_hat, B_hat_k]
          exact Finset.single_le_sum
            (f := fun s' ↦ ‖vecEuclideanEquiv cfg.p (kruskalTensor (B_hat_fac k s' ω)) -
              vecEuclideanEquiv cfg.p (B_star s')‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ s_star)
        exact hs_le.trans hE1
      have hn_r_sq : (cfg.n k : ℝ) * r_inv ^ 2 = 1 := by
        have hn_pos : (0 : ℝ) < cfg.n k := Nat.cast_pos.mpr (cfg.n_pos k)
        dsimp [r_inv]
        rw [sq, ← Real.rpow_add hn_pos]
        have hhalf : -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 := by norm_num
        rw [hhalf, Real.rpow_neg_one, mul_inv_cancel₀ hn_pos.ne']
      have hn_r_lin : (cfg.n k : ℝ) * r_inv = r_half := by
        have hn_pos : (0 : ℝ) < cfg.n k := Nat.cast_pos.mpr (cfg.n_pos k)
        dsimp [r_inv, r_half]
        nth_rw 1 [← Real.rpow_one (cfg.n k : ℝ)]
        rw [← Real.rpow_add hn_pos]
        norm_num
      have hK_nonneg : 0 ≤ K_breg := by
        dsimp [K_breg]; have := cfg.fam.hphi; have := hc5.hc3; have := hc4.hc_max; positivity
      have hkl_lower : α * (cfg.n k : ℝ) * d ^ 2 ≤
          klLoss cfg.fam (cfg.X k) cfg.B0 B_hat_k (w_hat k ω) := by
        rw [klLoss_def]
        dsimp only [α, d]
        exact (klLossTensor_sandwich hc4 hc5 hB0_mem hw_hat_mem hk4).1
      have hkl_wstar : klLoss cfg.fam (cfg.X k) cfg.B0 B_hat_k w_star ≤
          2 * cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * M₁ ^ 2 := by
        rw [klLoss_def]
        refine (klLossTensor_sandwich hc4 hc5 hB0_mem hw_star_mem hk4).2.trans ?_
        have hconst_nonneg : 0 ≤ cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * M₁ ^ 2 := by
          have := cfg.fam.hphi; have := hc5.hc3; have := hc4.hc_max; positivity
        calc cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * (cfg.n k : ℝ) *
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w_star) -
                vecEuclideanEquiv cfg.p cfg.B0‖ ^ 2
            ≤ cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * (cfg.n k : ℝ) * (M₁ * r_inv) ^ 2 := by
              have := cfg.fam.hphi; have := hc5.hc3; have := hc4.hc_max; gcongr
          _ = cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * M₁ ^ 2 * ((cfg.n k : ℝ) * r_inv ^ 2) := by
              ring
          _ = cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * M₁ ^ 2 := by rw [hn_r_sq, mul_one]
          _ ≤ 2 * (cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * M₁ ^ 2) := by linarith only [hconst_nonneg]
          _ = 2 * cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * M₁ ^ 2 := by ring
      have hd_cv_hat_unif : ∀ (w : WeightSimplex cfg.S) (j : Fin cfg.J),
          ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w) -
            vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w)‖ ≤ M_12 * r_inv := by
        intro w j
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
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j))
        have hhat_s :
            ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w) -
              vecEuclideanEquiv cfg.p (modelAvgTensor B_star w)‖ ≤ E_hat k ω :=
          norm_modelAvgTensor_sub_le B_hat_k B_star w
        dsimp [M_12]; linarith only [htri, hcv_j, hhat_s, hE1, hE2]
      have hrem_wstar :
          |cvPlugInRemainder cfg.fam cfg.J (cfg.n0 k) (cfg.X k) cfg.B0 B_hat_k B_cv_k w_star| ≤
            (cfg.J : ℝ) * (K_breg * (M_12 ^ 2 + 2 * M₁ * M_12)) := by
        refine (abs_cvPlugInRemainder_le hc4 hc5 hB0_mem hB_hat_mem hB_cv_mem hk4 w_star).trans ?_
        have hterm_j : ∀ j : Fin cfg.J,
            cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * (cfg.n k : ℝ) *
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w_star) -
                vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w_star)‖ ^ 2 +
            2 * cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * (cfg.n k : ℝ) *
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w_star) -
                vecEuclideanEquiv cfg.p cfg.B0‖ *
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w_star) -
                vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w_star)‖ ≤
            K_breg * (M_12 ^ 2 + 2 * M₁ * M_12) := by
          intro j
          have hd1 := hd_cv_hat_unif w_star j
          have hq1 : K_breg * (cfg.n k : ℝ) *
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w_star) -
                vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w_star)‖ ^ 2 ≤
              K_breg * M_12 ^ 2 := by
            calc K_breg * (cfg.n k : ℝ) *
                  ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w_star) -
                    vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w_star)‖ ^ 2
                ≤ K_breg * (cfg.n k : ℝ) * (M_12 * r_inv) ^ 2 := by gcongr
              _ = K_breg * M_12 ^ 2 * ((cfg.n k : ℝ) * r_inv ^ 2) := by ring
              _ = K_breg * M_12 ^ 2 := by rw [hn_r_sq, mul_one]
          have hl1 : 2 * K_breg * (cfg.n k : ℝ) *
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w_star) -
                vecEuclideanEquiv cfg.p cfg.B0‖ *
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w_star) -
                vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w_star)‖ ≤
              K_breg * (2 * M₁ * M_12) := by
            calc 2 * K_breg * (cfg.n k : ℝ) *
                  ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w_star) -
                    vecEuclideanEquiv cfg.p cfg.B0‖ *
                  ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w_star) -
                    vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w_star)‖
                ≤ 2 * K_breg * (cfg.n k : ℝ) * (M₁ * r_inv) * (M_12 * r_inv) := by gcongr
              _ = K_breg * (2 * M₁ * M_12) * ((cfg.n k : ℝ) * r_inv ^ 2) := by ring
              _ = K_breg * (2 * M₁ * M_12) := by rw [hn_r_sq, mul_one]
          dsimp [K_breg] at hq1 hl1
          linarith only [hq1, hl1]
        calc ∑ j : Fin cfg.J,
              (cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * (cfg.n k : ℝ) *
                ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w_star) -
                  vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w_star)‖ ^ 2 +
              2 * cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * (cfg.n k : ℝ) *
                ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w_star) -
                  vecEuclideanEquiv cfg.p cfg.B0‖ *
                ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w_star) -
                  vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w_star)‖)
            ≤ ∑ _j : Fin cfg.J, K_breg * (M_12 ^ 2 + 2 * M₁ * M_12) :=
              Finset.sum_le_sum fun j _ ↦ hterm_j j
          _ = (cfg.J : ℝ) * (K_breg * (M_12 ^ 2 + 2 * M₁ * M_12)) := by
              simp [nsmul_eq_mul]
      have hrem_what :
          |cvPlugInRemainder cfg.fam cfg.J (cfg.n0 k) (cfg.X k) cfg.B0 B_hat_k B_cv_k
              (w_hat k ω)| ≤
            (cfg.J : ℝ) * (K_breg * M_12 ^ 2) +
              2 * (cfg.J : ℝ) * K_breg * M_12 * (r_half * d) := by
        refine (abs_cvPlugInRemainder_le hc4 hc5 hB0_mem hB_hat_mem hB_cv_mem hk4
          (w_hat k ω)).trans ?_
        have hterm_j : ∀ j : Fin cfg.J,
            cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * (cfg.n k : ℝ) *
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) (w_hat k ω)) -
                vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω))‖ ^ 2 +
            2 * cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * (cfg.n k : ℝ) *
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω)) -
                vecEuclideanEquiv cfg.p cfg.B0‖ *
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) (w_hat k ω)) -
                vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω))‖ ≤
            K_breg * M_12 ^ 2 + 2 * K_breg * M_12 * (r_half * d) := by
          intro j
          have hd1 := hd_cv_hat_unif (w_hat k ω) j
          have hq1 : K_breg * (cfg.n k : ℝ) *
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) (w_hat k ω)) -
                vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω))‖ ^ 2 ≤
              K_breg * M_12 ^ 2 := by
            calc K_breg * (cfg.n k : ℝ) *
                  ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) (w_hat k ω)) -
                    vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω))‖ ^ 2
                ≤ K_breg * (cfg.n k : ℝ) * (M_12 * r_inv) ^ 2 := by gcongr
              _ = K_breg * M_12 ^ 2 * ((cfg.n k : ℝ) * r_inv ^ 2) := by ring
              _ = K_breg * M_12 ^ 2 := by rw [hn_r_sq, mul_one]
          have hl1 : 2 * K_breg * (cfg.n k : ℝ) * d *
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) (w_hat k ω)) -
                vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω))‖ ≤
              2 * K_breg * M_12 * (r_half * d) := by
            calc 2 * K_breg * (cfg.n k : ℝ) * d *
                  ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) (w_hat k ω)) -
                    vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω))‖
                ≤ 2 * K_breg * (cfg.n k : ℝ) * d * (M_12 * r_inv) := by
                  have hd_nonneg : 0 ≤ d := norm_nonneg _
                  gcongr
              _ = 2 * K_breg * M_12 * (((cfg.n k : ℝ) * r_inv) * d) := by ring
              _ = 2 * K_breg * M_12 * (r_half * d) := by rw [hn_r_lin]
          dsimp [K_breg] at hq1 hl1
          dsimp only [d] at hl1
          linarith only [hq1, hl1]
        calc ∑ j : Fin cfg.J,
              (cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * (cfg.n k : ℝ) *
                ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) (w_hat k ω)) -
                  vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω))‖ ^ 2 +
              2 * cfg.fam.phi⁻¹ * hc5.c3 * hc4.c_max * (cfg.n k : ℝ) *
                ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω)) -
                  vecEuclideanEquiv cfg.p cfg.B0‖ *
                ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) (w_hat k ω)) -
                  vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω))‖)
            ≤ ∑ _j : Fin cfg.J, (K_breg * M_12 ^ 2 + 2 * K_breg * M_12 * (r_half * d)) :=
              Finset.sum_le_sum fun j _ ↦ hterm_j j
          _ = (cfg.J : ℝ) * (K_breg * M_12 ^ 2) +
                2 * (cfg.J : ℝ) * K_breg * M_12 * (r_half * d) := by
              simp [nsmul_eq_mul]; ring
      have hscore_bound :
          2 * cfg.fam.phi⁻¹ * ∑ j : Fin cfg.J,
            ‖vecEuclideanEquiv cfg.p
              (modelAvgTensor (fun s ↦ B_cv_k j s) (w_hat k ω) -
                modelAvgTensor (fun s ↦ B_cv_k j s) w_star)‖ *
            ‖∑ i : Fin (cfg.n0 k),
              (y k (foldIdx cfg.J (cfg.n0 k) j i) ω -
                cfg.fam.canonicalMean
                  (Matrix.frobeniusInner cfg.B0 (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i)))) •
                vecEuclideanEquiv cfg.p (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i))‖ ≤
          6 * cfg.fam.phi⁻¹ * M_12 * M₃ + 2 * cfg.fam.phi⁻¹ * M₃ * (r_half * d) := by
        have hdiff_j : ∀ j : Fin cfg.J,
            ‖vecEuclideanEquiv cfg.p
              (modelAvgTensor (fun s ↦ B_cv_k j s) (w_hat k ω) -
                modelAvgTensor (fun s ↦ B_cv_k j s) w_star)‖ ≤ 3 * M_12 * r_inv + d := by
          intro j
          rw [map_sub]
          have htri1 :
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) (w_hat k ω)) -
                vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w_star)‖ ≤
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) (w_hat k ω)) -
                vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω))‖ +
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω)) -
                vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w_star)‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le
              (vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) (w_hat k ω)) -
                vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω)))
              (vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω)) -
                vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w_star))
          have htri2 :
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω)) -
                vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w_star)‖ ≤
              d + (‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w_star) -
                vecEuclideanEquiv cfg.p cfg.B0‖ +
              ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w_star) -
                vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w_star)‖) := by
            have h1 := norm_add_le
              (vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω)) -
                vecEuclideanEquiv cfg.p cfg.B0)
              (vecEuclideanEquiv cfg.p cfg.B0 -
                vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w_star))
            rw [sub_add_sub_cancel,
              norm_sub_rev (vecEuclideanEquiv cfg.p cfg.B0)
                (vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w_star))] at h1
            have h2 := norm_add_le
              (vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w_star) -
                vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w_star))
              (vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w_star) -
                vecEuclideanEquiv cfg.p cfg.B0)
            rw [sub_add_sub_cancel] at h2
            dsimp only [d]; linarith only [h1, h2]
          have hd_a := hd_cv_hat_unif (w_hat k ω) j
          have hd_b := hd_cv_hat_unif w_star j
          have hM1_le : M₁ * r_inv ≤ M_12 * r_inv :=
            mul_le_mul_of_nonneg_right (by dsimp [M_12]; linarith [hM₂.le]) hr_inv_pos.le
          change ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω)) -
              vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w_star)‖ ≤
            d + (‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w_star) -
              vecEuclideanEquiv cfg.p cfg.B0‖ +
            ‖vecEuclideanEquiv cfg.p (modelAvgTensor (fun s ↦ B_cv_k j s) w_star) -
              vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k w_star)‖) at htri2
          dsimp only [B_hat_k] at htri1 htri2 hd_a hd_b hd_wstar
          linarith only [htri1, htri2, hd_a, hd_b, hd_wstar, hM1_le]
        have hphi_nonneg : 0 ≤ 2 * cfg.fam.phi⁻¹ := by have := cfg.fam.hphi; positivity
        calc 2 * cfg.fam.phi⁻¹ * ∑ j : Fin cfg.J,
              ‖vecEuclideanEquiv cfg.p
                (modelAvgTensor (fun s ↦ B_cv_k j s) (w_hat k ω) -
                  modelAvgTensor (fun s ↦ B_cv_k j s) w_star)‖ *
              ‖∑ i : Fin (cfg.n0 k),
                (y k (foldIdx cfg.J (cfg.n0 k) j i) ω -
                  cfg.fam.canonicalMean
                    (Matrix.frobeniusInner cfg.B0 (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i)))) •
                  vecEuclideanEquiv cfg.p (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i))‖
            ≤ 2 * cfg.fam.phi⁻¹ * ∑ j : Fin cfg.J,
                (3 * M_12 * r_inv + d) *
                ‖∑ i : Fin (cfg.n0 k),
                  (y k (foldIdx cfg.J (cfg.n0 k) j i) ω -
                    cfg.fam.canonicalMean
                      (Matrix.frobeniusInner cfg.B0 (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i)))) •
                    vecEuclideanEquiv cfg.p (cfg.X k (foldIdx cfg.J (cfg.n0 k) j i))‖ := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hphi_nonneg
              exact mul_le_mul_of_nonneg_right (hdiff_j j) (norm_nonneg _)
          _ = 2 * cfg.fam.phi⁻¹ * ((3 * M_12 * r_inv + d) * E_score k ω) := by
              rw [← Finset.mul_sum]
          _ ≤ 2 * cfg.fam.phi⁻¹ * ((3 * M_12 * r_inv + d) * (M₃ * r_half)) := by
              have : 0 ≤ 3 * M_12 * r_inv + d := by dsimp [d]; positivity
              gcongr
          _ = 6 * cfg.fam.phi⁻¹ * M_12 * M₃ * (r_inv * r_half) +
                2 * cfg.fam.phi⁻¹ * M₃ * (r_half * d) := by
              ring
          _ = 6 * cfg.fam.phi⁻¹ * M_12 * M₃ + 2 * cfg.fam.phi⁻¹ * M₃ * (r_half * d) := by
              rw [hr_prod, mul_one]
      have hcv_opt := klLoss_le_of_isMinOn_cvCriterion cfg.fam cfg.J (cfg.n0 k) (cfg.X k)
        (y k · ω) cfg.B0 B_hat_k B_cv_k (hw_hat k ω) w_star
      dsimp only at hcv_opt
      have hquad_n : α * (cfg.n k : ℝ) * d ^ 2 ≤ β * (r_half * d) + γ := by
        dsimp [β, γ]
        linarith only [hkl_lower, hcv_opt, hkl_wstar, hrem_wstar, hrem_what, hscore_bound]
      have hn_eq_r : (cfg.n k : ℝ) * d ^ 2 = (r_half * d) ^ 2 := by
        have hr2 : r_half ^ 2 = (cfg.n k : ℝ) := by
          dsimp [r_half]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
        calc (cfg.n k : ℝ) * d ^ 2 = r_half ^ 2 * d ^ 2 := by rw [hr2]
          _ = (r_half * d) ^ 2 := by ring
      have hquad_x : α * (r_half * d) ^ 2 ≤ β * (r_half * d) + γ := by
        calc α * (r_half * d) ^ 2 = α * ((cfg.n k : ℝ) * d ^ 2) := by rw [hn_eq_r]
          _ = α * (cfg.n k : ℝ) * d ^ 2 := by ring
          _ ≤ β * (r_half * d) + γ := hquad_n
      have hx_bound : r_half * d ≤ M_quad :=
        quadratic_bound_root hα_pos hβ_nonneg hγ_nonneg hquad_x
      have hd_bound : d ≤ M_quad * r_inv := by
        calc d = (r_half * d) * r_inv := by
              rw [mul_comm r_half d, mul_assoc, mul_comm r_half r_inv, hr_prod, mul_one]
          _ ≤ M_quad * r_inv := mul_le_mul_of_nonneg_right hx_bound hr_inv_pos.le
      have hM_le : M_quad * r_inv ≤ max M_quad (max (M_init + M₁) 1) * r_inv :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hr_inv_pos.le
      have hd_nonneg : 0 ≤ d := norm_nonneg _
      have habs_d : |d| = d := abs_of_nonneg hd_nonneg
      have habs_r : |r_inv| = r_inv := abs_of_pos hr_inv_pos
      change max M_quad (max (M_init + M₁) 1) * |r_inv| < |d| at hω
      rw [habs_d, habs_r] at hω
      linarith only [hω, hd_bound, hM_le]
    · push Not at hk_ge
      have hd_init : d ≤ M₁ * r_inv + 2 * M_B := by
        have htri :
            d ≤ ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω)) -
                  vecEuclideanEquiv cfg.p (modelAvgTensor B_star (w_hat k ω))‖ +
                ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_star (w_hat k ω)) -
                  vecEuclideanEquiv cfg.p cfg.B0‖ := by
          simpa [d, sub_add_sub_cancel] using norm_add_le
            (vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω)) -
              vecEuclideanEquiv cfg.p (modelAvgTensor B_star (w_hat k ω)))
            (vecEuclideanEquiv cfg.p (modelAvgTensor B_star (w_hat k ω)) -
              vecEuclideanEquiv cfg.p cfg.B0)
        have h1 :
            ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω)) -
              vecEuclideanEquiv cfg.p (modelAvgTensor B_star (w_hat k ω))‖ ≤ E_hat k ω :=
          norm_modelAvgTensor_sub_le B_hat_k B_star (w_hat k ω)
        have hw_star_BSpace : modelAvgTensor B_star (w_hat k ω) ∈ cfg.BSpace :=
          cfg.hBSpace_convex.sum_mem (fun s _ ↦ (w_hat k ω).weights_nonneg s) (by simp)
            fun s _ ↦ hBstar_mem s
        have h2 :
            ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_star (w_hat k ω)) -
              vecEuclideanEquiv cfg.p cfg.B0‖ ≤ 2 * M_B := by
          calc ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_star (w_hat k ω)) -
                vecEuclideanEquiv cfg.p cfg.B0‖
              ≤ ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_star (w_hat k ω))‖ +
                  ‖vecEuclideanEquiv cfg.p cfg.B0‖ := norm_sub_le _ _
            _ ≤ M_B + M_B := add_le_add (hBSpace_norm _ hw_star_BSpace) (hBSpace_norm _ hB0_mem)
            _ = 2 * M_B := by ring
        linarith only [htri, h1, h2, hE1]
      have h2MB_le : 2 * M_B ≤ M_init * r_inv := by
        have hmem : k ∈ S_init := Finset.mem_range.mpr (Nat.lt_succ_of_lt hk_ge)
        have hsup := Finset.le_sup' (fun k' ↦ (2 * M_B) * (cfg.n k' : ℝ) ^ (1 / 2 : ℝ)) hmem
        calc 2 * M_B = ((2 * M_B) * r_half) * r_inv := by
              rw [mul_assoc, mul_comm r_half r_inv, hr_prod, mul_one]
          _ ≤ M_init * r_inv := mul_le_mul_of_nonneg_right hsup hr_inv_pos.le
      have hM_le : (M_init + M₁) * r_inv ≤ max M_quad (max (M_init + M₁) 1) * r_inv :=
        mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) hr_inv_pos.le
      have hd_nonneg : 0 ≤ d := norm_nonneg _
      have habs_d : |d| = d := abs_of_nonneg hd_nonneg
      have habs_r : |r_inv| = r_inv := abs_of_pos hr_inv_pos
      change max M_quad (max (M_init + M₁) 1) * |r_inv| < |d| at hω
      rw [habs_d, habs_r] at hω
      linarith only [hω, hd_init, h2MB_le, hM_le]
  have hmeas_union :
      P.real ({ω | M₁ * |r_inv| < |E_hat k ω|} ∪
        ({ω | M₂ * |r_inv| < |E_cv k ω|} ∪ {ω | M₃ * |r_half| < |E_score k ω|})) ≤ ε := by
    refine (measureReal_union_le _ _).trans ?_
    refine (add_le_add (htail₁ k) ((measureReal_union_le _ _).trans
      (add_le_add (htail₂ k) (htail₃ k)))).trans ?_
    linarith
  exact (measureReal_mono hsub_bad).trans hmeas_union

end Consistency

/-! ### 2. Theorem 3: Asymptotic Vanishing of Underfitted Model Weights -/

section UnderfittedWeights

/-- Total weight $\widehat{w}_\Delta = \sum_{s=1}^{s_0} w_s$ assigned to the $s_0$ underfitted
candidate models (Section 3.3). -/
def underfittedWeightSum {S : ℕ} (s0 : ℕ) (hs0 : s0 ≤ S) (w : WeightSimplex S) : ℝ :=
  ∑ r : Fin s0, w.weights ⟨r.val, lt_of_lt_of_le r.isLt hs0⟩

/-- Nonnegativity of `underfittedWeightSum`. -/
theorem underfittedWeightSum_nonneg {S : ℕ} (s0 : ℕ) (hs0 : s0 ≤ S) (w : WeightSimplex S) :
    0 ≤ underfittedWeightSum s0 hs0 w :=
  Finset.sum_nonneg fun _ _ ↦ w.weights_nonneg _

/-- Exact quadratic-form identity for the underfitted Gram matrix $\Delta_j \Delta_j^\top$:
$\langle \mathbf{w}_\Delta, (\Delta_j \Delta_j^\top) \mathbf{w}_\Delta \rangle =
\|\mathrm{vec}(\sum_{r < s_0} w_r (B_{\mathrm{cv}, j, r} - B_{\mathrm{cv}, j, s_0}))\|^2$. -/
theorem inner_underfittedGram_eq_norm_sq {D S : ℕ} {p : Fin D → ℕ}
    (s0 : ℕ) (hs0 : s0 < S)
    (B_cv_j : Fin S → ((d : Fin D) → Fin (p d)) → ℝ)
    (w : WeightSimplex S) :
    let v : EuclideanSpace ℝ (Fin s0) :=
      WithLp.toLp 2 (fun r : Fin s0 ↦ w.weights ⟨r.val, lt_trans r.isLt hs0⟩)
    let u : ((d : Fin D) → Fin (p d)) → ℝ :=
      ∑ r : Fin s0, w.weights ⟨r.val, lt_trans r.isLt hs0⟩ •
        (B_cv_j ⟨r.val, lt_trans r.isLt hs0⟩ - B_cv_j ⟨s0, hs0⟩)
    inner ℝ v
      (Matrix.toEuclideanLin
        (underfittedContrastMatrix s0 hs0 B_cv_j *
          (underfittedContrastMatrix s0 hs0 B_cv_j)ᵀ) v) =
    ‖vecEuclideanEquiv p u‖ ^ 2 := by
  dsimp only
  have hnorm_sq :
      ‖vecEuclideanEquiv p
        (∑ r : Fin s0, w.weights ⟨r.val, lt_trans r.isLt hs0⟩ •
          (B_cv_j ⟨r.val, lt_trans r.isLt hs0⟩ - B_cv_j ⟨s0, hs0⟩))‖ ^ 2 =
      ∑ idx : (d : Fin D) → Fin (p d),
        (∑ r : Fin s0, w.weights ⟨r.val, lt_trans r.isLt hs0⟩ *
          (B_cv_j ⟨r.val, lt_trans r.isLt hs0⟩ idx - B_cv_j ⟨s0, hs0⟩ idx)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [← (Matrix.colMajorEquiv p).symm.sum_comp]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [ofLp_vecEuclideanEquiv, Real.norm_eq_abs, sq_abs, Finset.sum_apply]
  rw [hnorm_sq, PiLp.inner_apply, Matrix.toLpLin_apply, underfittedContrastMatrix_def]
  simp only [Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  symm
  calc ∑ idx : (d : Fin D) → Fin (p d),
        (∑ r : Fin s0, w.weights ⟨r.val, lt_trans r.isLt hs0⟩ *
          (B_cv_j ⟨r.val, lt_trans r.isLt hs0⟩ idx - B_cv_j ⟨s0, hs0⟩ idx)) ^ 2
      = ∑ idx : (d : Fin D) → Fin (p d), ∑ r₁ : Fin s0, ∑ r₂ : Fin s0,
          (w.weights ⟨r₁.val, lt_trans r₁.isLt hs0⟩ *
            (B_cv_j ⟨r₁.val, lt_trans r₁.isLt hs0⟩ idx - B_cv_j ⟨s0, hs0⟩ idx)) *
          (w.weights ⟨r₂.val, lt_trans r₂.isLt hs0⟩ *
            (B_cv_j ⟨r₂.val, lt_trans r₂.isLt hs0⟩ idx - B_cv_j ⟨s0, hs0⟩ idx)) := by
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [Finset.mul_sum]
    _ = ∑ r₁ : Fin s0, ∑ idx : (d : Fin D) → Fin (p d), ∑ r₂ : Fin s0,
          (w.weights ⟨r₁.val, lt_trans r₁.isLt hs0⟩ *
            (B_cv_j ⟨r₁.val, lt_trans r₁.isLt hs0⟩ idx - B_cv_j ⟨s0, hs0⟩ idx)) *
          (w.weights ⟨r₂.val, lt_trans r₂.isLt hs0⟩ *
            (B_cv_j ⟨r₂.val, lt_trans r₂.isLt hs0⟩ idx - B_cv_j ⟨s0, hs0⟩ idx)) :=
        Finset.sum_comm
    _ = ∑ r₁ : Fin s0, ∑ r₂ : Fin s0, ∑ idx : (d : Fin D) → Fin (p d),
          (w.weights ⟨r₁.val, lt_trans r₁.isLt hs0⟩ *
            (B_cv_j ⟨r₁.val, lt_trans r₁.isLt hs0⟩ idx - B_cv_j ⟨s0, hs0⟩ idx)) *
          (w.weights ⟨r₂.val, lt_trans r₂.isLt hs0⟩ *
            (B_cv_j ⟨r₂.val, lt_trans r₂.isLt hs0⟩ idx - B_cv_j ⟨s0, hs0⟩ idx)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ r₁ : Fin s0,
          (∑ r₂ : Fin s0,
            (∑ idx : (d : Fin D) → Fin (p d),
              (B_cv_j ⟨r₁.val, lt_trans r₁.isLt hs0⟩ idx - B_cv_j ⟨s0, hs0⟩ idx) *
              (B_cv_j ⟨r₂.val, lt_trans r₂.isLt hs0⟩ idx - B_cv_j ⟨s0, hs0⟩ idx)) *
            w.weights ⟨r₂.val, lt_trans r₂.isLt hs0⟩) *
          w.weights ⟨r₁.val, lt_trans r₁.isLt hs0⟩ := by
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun idx _ ↦ by ring

/-- Spectral lower bound on the underfitted weight sum: if
$\lambda_{\min}(\Delta_j \Delta_j^\top) \ge c_0 > 0$, then
$\widehat{w}_\Delta \le \sqrt{s_0 / c_0} \|\mathrm{vec}(\sum_{r < s_0} w_r
(B_{\mathrm{cv}, j, r} - B_{\mathrm{cv}, j, s_0}))\|$. -/
theorem underfittedWeightSum_le_of_eigenvalue_ge {D S : ℕ} {p : Fin D → ℕ}
    (s0 : ℕ) (hs0 : s0 < S) (hs0_pos : 0 < s0)
    (B_cv_j : Fin S → ((d : Fin D) → Fin (p d)) → ℝ)
    (w : WeightSimplex S) {c0 : ℝ} (hc0 : 0 < c0)
    (heig : c0 ≤
      (isHermitian_underfittedGram s0 hs0 B_cv_j).eigenvalues₀
        ⟨Fintype.card (Fin s0) - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨⟨0, hs0_pos⟩⟩)
          Nat.one_pos⟩) :
    underfittedWeightSum s0 hs0.le w ≤
      Real.sqrt ((s0 : ℝ) / c0) *
        ‖vecEuclideanEquiv p
          (∑ r : Fin s0, w.weights ⟨r.val, lt_trans r.isLt hs0⟩ •
            (B_cv_j ⟨r.val, lt_trans r.isLt hs0⟩ - B_cv_j ⟨s0, hs0⟩))‖ := by
  have : Nonempty (Fin s0) := ⟨⟨0, hs0_pos⟩⟩
  let v : EuclideanSpace ℝ (Fin s0) :=
    WithLp.toLp 2 (fun r : Fin s0 ↦ w.weights ⟨r.val, lt_trans r.isLt hs0⟩)
  have hv_norm_sq : ‖v‖ ^ 2 =
      ∑ r : Fin s0, (w.weights ⟨r.val, lt_trans r.isLt hs0⟩) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [v, Real.norm_eq_abs, sq_abs]
  have hray := (isHermitian_underfittedGram s0 hs0 B_cv_j)
    |>.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin v
  have hquad := inner_underfittedGram_eq_norm_sq s0 hs0 B_cv_j w
  dsimp only at hquad
  have hc0_v : c0 * ‖v‖ ^ 2 ≤
      ‖vecEuclideanEquiv p
        (∑ r : Fin s0, w.weights ⟨r.val, lt_trans r.isLt hs0⟩ •
          (B_cv_j ⟨r.val, lt_trans r.isLt hs0⟩ - B_cv_j ⟨s0, hs0⟩))‖ ^ 2 := by
    calc c0 * ‖v‖ ^ 2
        ≤ (isHermitian_underfittedGram s0 hs0 B_cv_j).eigenvalues₀
            ⟨Fintype.card (Fin s0) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right heig (sq_nonneg _)
      _ ≤ inner ℝ v
            (Matrix.toEuclideanLin
              (underfittedContrastMatrix s0 hs0 B_cv_j *
                (underfittedContrastMatrix s0 hs0 B_cv_j)ᵀ) v) := hray
      _ = ‖vecEuclideanEquiv p
            (∑ r : Fin s0, w.weights ⟨r.val, lt_trans r.isLt hs0⟩ •
              (B_cv_j ⟨r.val, lt_trans r.isLt hs0⟩ - B_cv_j ⟨s0, hs0⟩))‖ ^ 2 := hquad
  have hcs : (underfittedWeightSum s0 hs0.le w) ^ 2 ≤ (s0 : ℝ) * ‖v‖ ^ 2 := by
    rw [hv_norm_sq]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin s0 ↦ (1 : ℝ)) (fun r : Fin s0 ↦ w.weights ⟨r.val, lt_trans r.isLt hs0⟩)
    simpa [underfittedWeightSum] using h1
  have hsq_bound :
      (underfittedWeightSum s0 hs0.le w) ^ 2 ≤
        ((s0 : ℝ) / c0) *
          ‖vecEuclideanEquiv p
            (∑ r : Fin s0, w.weights ⟨r.val, lt_trans r.isLt hs0⟩ •
              (B_cv_j ⟨r.val, lt_trans r.isLt hs0⟩ - B_cv_j ⟨s0, hs0⟩))‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
    calc (underfittedWeightSum s0 hs0.le w) ^ 2 * c0
        ≤ ((s0 : ℝ) * ‖v‖ ^ 2) * c0 := mul_le_mul_of_nonneg_right hcs hc0.le
      _ = (s0 : ℝ) * (c0 * ‖v‖ ^ 2) := by ring
      _ ≤ (s0 : ℝ) *
            ‖vecEuclideanEquiv p
              (∑ r : Fin s0, w.weights ⟨r.val, lt_trans r.isLt hs0⟩ •
                (B_cv_j ⟨r.val, lt_trans r.isLt hs0⟩ - B_cv_j ⟨s0, hs0⟩))‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hc0_v (Nat.cast_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hsq_bound
  rw [Real.sqrt_sq (underfittedWeightSum_nonneg s0 hs0.le w),
    Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) hc0.le),
    Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact hsqrt

/-- Algebraic decomposition of the model-averaged tensor difference
$\mathrm{modelAvgTensor}\ B_{\mathrm{cv}, j}\ w - B_{\mathrm{cv}, j}\ s_0$ into the underfitted
linear combination ($r < s_0$) and the correct-model remainder ($s \ge s_0$). -/
theorem modelAvgTensor_sub_justFitted_eq {D S : ℕ} {p : Fin D → ℕ}
    (s0 : ℕ) (hs0 : s0 < S)
    (B_cv_j : Fin S → ((d : Fin D) → Fin (p d)) → ℝ)
    (w : WeightSimplex S) :
    modelAvgTensor B_cv_j w - B_cv_j ⟨s0, hs0⟩ =
      (∑ r : Fin s0, w.weights ⟨r.val, lt_trans r.isLt hs0⟩ •
        (B_cv_j ⟨r.val, lt_trans r.isLt hs0⟩ - B_cv_j ⟨s0, hs0⟩)) +
      (∑ i ∈ Finset.Ico s0 S,
        if hi : i < S then
          w.weights ⟨i, hi⟩ • (B_cv_j ⟨i, hi⟩ - B_cv_j ⟨s0, hs0⟩)
        else 0) := by
  have htot : modelAvgTensor B_cv_j w - B_cv_j ⟨s0, hs0⟩ =
      ∑ s : Fin S, w.weights s • (B_cv_j s - B_cv_j ⟨s0, hs0⟩) := by
    rw [modelAvgTensor_def]
    have h1 : (∑ s : Fin S, w.weights s) • B_cv_j ⟨s0, hs0⟩ = B_cv_j ⟨s0, hs0⟩ := by simp
    nth_rw 1 [← h1]
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← smul_sub]
  let g : ℕ → ((d : Fin D) → Fin (p d)) → ℝ := fun i ↦
    if hi : i < S then w.weights ⟨i, hi⟩ • (B_cv_j ⟨i, hi⟩ - B_cv_j ⟨s0, hs0⟩) else 0
  have hcast :
      (∑ s : Fin S, w.weights s • (B_cv_j s - B_cv_j ⟨s0, hs0⟩)) =
      ∑ s : Fin S, g s.val :=
    Finset.sum_congr rfl fun s _ ↦ by simp [g]
  have hcast0 :
      (∑ r : Fin s0, w.weights ⟨r.val, lt_trans r.isLt hs0⟩ •
        (B_cv_j ⟨r.val, lt_trans r.isLt hs0⟩ - B_cv_j ⟨s0, hs0⟩)) =
      ∑ r : Fin s0, g r.val :=
    Finset.sum_congr rfl fun r _ ↦ by simp [g, lt_trans r.isLt hs0]
  rw [htot, hcast, hcast0, Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range g,
    ← Finset.sum_range_add_sum_Ico g hs0.le]

/-- **$O_p(n_k^{-1/2})$ convergence rate for underfitted model weights**:
under Conditions 1–5 and Condition 7, when models $s \ge s_0$ are correct
($\mathcal{B}^*_{(s)} = \mathcal{B}_0$), the sum of optimal weights assigned to underfitted
models satisfies $\widehat{w}_{\Delta, k} = O_p(n_k^{-1/2})$. -/
theorem isBigOInProbability_underfittedWeightSum {Ω : Type*} [MeasurableSpace Ω]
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
    (s0 : ℕ) (hs0 : s0 < cfg.S) (hs0_pos : 0 < s0)
    (h_correct : ∀ s : Fin cfg.S, s0 ≤ s.val → kruskalTensor (B_star_fac s) = cfg.B0)
    (hc7 : Condition7 P cfg s0 hs0 hs0_pos (fun k j s ω ↦ kruskalTensor (B_cv_fac k j s ω)))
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
      cvCriterion cfg.fam cfg.J (cfg.n0 k) (cfg.X k) (fun i ↦ y k i ω)
        (fun j s ↦ kruskalTensor (B_cv_fac k j s ω)) (w_hat k ω) ≤
      cvCriterion cfg.fam cfg.J (cfg.n0 k) (cfg.X k) (fun i ↦ y k i ω)
        (fun j s ↦ kruskalTensor (B_cv_fac k j s ω)) w) :
    IsBigOInProbability (fun _ : ℕ ↦ P)
      (fun k ω ↦ underfittedWeightSum s0 hs0.le (w_hat k ω))
      (fun k ↦ (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let j0 : Fin cfg.J := ⟨0, Nat.zero_lt_of_lt cfg.hJ⟩
  have hthm2 := consistency_trma y w_hat hc1 hc2 hc3 hc4 hc5
    ⟨⟨s0, hs0⟩, h_correct ⟨s0, hs0⟩ le_rfl⟩ h_int h_uncorr h_var hw_hat
  obtain ⟨hfull_vec, hcv_vec⟩ := isBigOInProbability_vec_sub_of_condition1 hc1
  let u_vec : ℕ → Ω → ℝ := fun k ω ↦
    ‖vecEuclideanEquiv cfg.p
      (∑ r : Fin s0, (w_hat k ω).weights ⟨r.val, lt_trans r.isLt hs0⟩ •
        (kruskalTensor (B_cv_fac k j0 ⟨r.val, lt_trans r.isLt hs0⟩ ω) -
          kruskalTensor (B_cv_fac k j0 ⟨s0, hs0⟩ ω)))‖
  have hu_op : IsBigOInProbability (fun _ : ℕ ↦ P) u_vec
      (fun k ↦ (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ))) := by
    let B_bound : ℕ → Ω → ℝ := fun k ω ↦
      (∑ s : Fin cfg.S, ‖vecEuclideanEquiv cfg.p (kruskalTensor (B_cv_fac k j0 s ω)) -
        vecEuclideanEquiv cfg.p (kruskalTensor (B_star_fac s))‖) +
      (∑ s : Fin cfg.S, ‖vecEuclideanEquiv cfg.p (kruskalTensor (B_hat_fac k s ω)) -
        vecEuclideanEquiv cfg.p (kruskalTensor (B_star_fac s))‖) +
      ‖vecEuclideanEquiv cfg.p
        (modelAvgTensor (fun s ↦ kruskalTensor (B_hat_fac k s ω)) (w_hat k ω)) -
        vecEuclideanEquiv cfg.p cfg.B0‖ +
      3 * ‖vecEuclideanEquiv cfg.p (kruskalTensor (B_cv_fac k j0 ⟨s0, hs0⟩ ω)) -
        vecEuclideanEquiv cfg.p (kruskalTensor (B_star_fac ⟨s0, hs0⟩))‖ +
      ∑ i ∈ Finset.Ico s0 cfg.S,
        if hi : i < cfg.S then
          ‖vecEuclideanEquiv cfg.p (kruskalTensor (B_cv_fac k j0 ⟨i, hi⟩ ω)) -
            vecEuclideanEquiv cfg.p (kruskalTensor (B_star_fac ⟨i, hi⟩))‖
        else 0
    have hB_op : IsBigOInProbability (fun _ : ℕ ↦ P) B_bound
        (fun k ↦ (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ))) := by
      refine ((((finset_sum_isBigOInProbability' Finset.univ _ _ fun s _ ↦ hcv_vec j0 s).add
        (finset_sum_isBigOInProbability' Finset.univ _ _ fun s _ ↦ hfull_vec s)).add
        hthm2).add ((hcv_vec j0 ⟨s0, hs0⟩).smul 3)).add ?_
      refine finset_sum_isBigOInProbability' (Finset.Ico s0 cfg.S) _ _ fun i _ ↦ ?_
      by_cases hi : i < cfg.S
      · simpa [hi] using hcv_vec j0 ⟨i, hi⟩
      · simp only [hi, ↓reduceDIte]
        exact isBigOInProbability_of_le_const (C := 1) fun k ω ↦ by simp [abs_nonneg]
    rw [isBigOInProbability_def] at hB_op ⊢
    intro ε hε
    obtain ⟨M, hM, htail⟩ := hB_op ε hε
    refine ⟨M, hM, fun k ↦ ?_⟩
    refine (measureReal_mono fun ω hω ↦ ?_).trans (htail k)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hu_le_B : u_vec k ω ≤ B_bound k ω := by
      let B_cv_k : Fin cfg.S → ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ :=
        fun s ↦ kruskalTensor (B_cv_fac k j0 s ω)
      let B_hat_k : Fin cfg.S → ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ :=
        fun s ↦ kruskalTensor (B_hat_fac k s ω)
      let B_star : Fin cfg.S → ((d : Fin cfg.D) → Fin (cfg.p d)) → ℝ :=
        fun s ↦ kruskalTensor (B_star_fac s)
      have hdecomp := modelAvgTensor_sub_justFitted_eq s0 hs0 B_cv_k (w_hat k ω)
      have hsum_eq :
          (∑ r : Fin s0, (w_hat k ω).weights ⟨r.val, lt_trans r.isLt hs0⟩ •
            (B_cv_k ⟨r.val, lt_trans r.isLt hs0⟩ - B_cv_k ⟨s0, hs0⟩)) =
          (modelAvgTensor B_cv_k (w_hat k ω) - B_cv_k ⟨s0, hs0⟩) -
          (∑ i ∈ Finset.Ico s0 cfg.S,
            if hi : i < cfg.S then
              (w_hat k ω).weights ⟨i, hi⟩ • (B_cv_k ⟨i, hi⟩ - B_cv_k ⟨s0, hs0⟩)
            else 0) := eq_sub_of_add_eq hdecomp.symm
      have hu_norm : u_vec k ω ≤
          ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_cv_k (w_hat k ω) - B_cv_k ⟨s0, hs0⟩)‖ +
          ‖vecEuclideanEquiv cfg.p
            (∑ i ∈ Finset.Ico s0 cfg.S,
              if hi : i < cfg.S then
                (w_hat k ω).weights ⟨i, hi⟩ • (B_cv_k ⟨i, hi⟩ - B_cv_k ⟨s0, hs0⟩)
              else 0)‖ := by
        dsimp only [u_vec]
        change ‖vecEuclideanEquiv cfg.p
          (∑ r : Fin s0, (w_hat k ω).weights ⟨r.val, lt_trans r.isLt hs0⟩ •
            (B_cv_k ⟨r.val, lt_trans r.isLt hs0⟩ - B_cv_k ⟨s0, hs0⟩))‖ ≤ _
        rw [hsum_eq, map_sub]
        exact norm_sub_le _ _
      have hpart1 :
          ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_cv_k (w_hat k ω) - B_cv_k ⟨s0, hs0⟩)‖ ≤
          (∑ s : Fin cfg.S, ‖vecEuclideanEquiv cfg.p (B_cv_k s) -
            vecEuclideanEquiv cfg.p (B_star s)‖) +
          (∑ s : Fin cfg.S, ‖vecEuclideanEquiv cfg.p (B_hat_k s) -
            vecEuclideanEquiv cfg.p (B_star s)‖) +
          ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω)) -
            vecEuclideanEquiv cfg.p cfg.B0‖ +
          ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩) -
            vecEuclideanEquiv cfg.p (B_star ⟨s0, hs0⟩)‖ := by
        rw [map_sub]
        have h1 :
            ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_cv_k (w_hat k ω)) -
              vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩)‖ ≤
            ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_cv_k (w_hat k ω)) -
              vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω))‖ +
            ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω)) -
              vecEuclideanEquiv cfg.p cfg.B0‖ +
            ‖vecEuclideanEquiv cfg.p cfg.B0 -
              vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩)‖ := by
          have ha := norm_add_le
            (vecEuclideanEquiv cfg.p (modelAvgTensor B_cv_k (w_hat k ω)) -
              vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω)))
            (vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω)) -
              vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩))
          rw [sub_add_sub_cancel] at ha
          have hb := norm_add_le
            (vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω)) -
              vecEuclideanEquiv cfg.p cfg.B0)
            (vecEuclideanEquiv cfg.p cfg.B0 -
              vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩))
          rw [sub_add_sub_cancel] at hb
          linarith only [ha, hb]
        have h2 :
            ‖vecEuclideanEquiv cfg.p (modelAvgTensor B_cv_k (w_hat k ω)) -
              vecEuclideanEquiv cfg.p (modelAvgTensor B_hat_k (w_hat k ω))‖ ≤
            (∑ s : Fin cfg.S, ‖vecEuclideanEquiv cfg.p (B_cv_k s) -
              vecEuclideanEquiv cfg.p (B_star s)‖) +
            (∑ s : Fin cfg.S, ‖vecEuclideanEquiv cfg.p (B_hat_k s) -
              vecEuclideanEquiv cfg.p (B_star s)‖) := by
          refine (norm_modelAvgTensor_sub_le B_cv_k B_hat_k (w_hat k ω)).trans ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun s _ ↦ ?_
          have htri := norm_add_le
            (vecEuclideanEquiv cfg.p (B_cv_k s) - vecEuclideanEquiv cfg.p (B_star s))
            (vecEuclideanEquiv cfg.p (B_star s) - vecEuclideanEquiv cfg.p (B_hat_k s))
          rw [sub_add_sub_cancel,
            norm_sub_rev (vecEuclideanEquiv cfg.p (B_star s))
              (vecEuclideanEquiv cfg.p (B_hat_k s))] at htri
          exact htri
        have h3 :
            ‖vecEuclideanEquiv cfg.p cfg.B0 -
              vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩)‖ =
            ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩) -
              vecEuclideanEquiv cfg.p (B_star ⟨s0, hs0⟩)‖ := by
          rw [norm_sub_rev]
          have : B_star ⟨s0, hs0⟩ = cfg.B0 := h_correct ⟨s0, hs0⟩ le_rfl
          rw [this]
        linarith only [h1, h2, h3]
      have hpart2 :
          ‖vecEuclideanEquiv cfg.p
            (∑ i ∈ Finset.Ico s0 cfg.S,
              if hi : i < cfg.S then
                (w_hat k ω).weights ⟨i, hi⟩ • (B_cv_k ⟨i, hi⟩ - B_cv_k ⟨s0, hs0⟩)
              else 0)‖ ≤
          2 * ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩) -
            vecEuclideanEquiv cfg.p (B_star ⟨s0, hs0⟩)‖ +
          ∑ i ∈ Finset.Ico s0 cfg.S,
            if hi : i < cfg.S then
              ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨i, hi⟩) -
                vecEuclideanEquiv cfg.p (B_star ⟨i, hi⟩)‖
            else 0 := by
        rw [map_sum]
        refine (norm_sum_le _ _).trans ?_
        have hterm_i : ∀ i ∈ Finset.Ico s0 cfg.S,
            ‖vecEuclideanEquiv cfg.p
              (if hi : i < cfg.S then
                (w_hat k ω).weights ⟨i, hi⟩ • (B_cv_k ⟨i, hi⟩ - B_cv_k ⟨s0, hs0⟩)
              else 0)‖ ≤
            (if hi : i < cfg.S then
              (w_hat k ω).weights ⟨i, hi⟩ *
                ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩) -
                  vecEuclideanEquiv cfg.p (B_star ⟨s0, hs0⟩)‖ +
              ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨i, hi⟩) -
                vecEuclideanEquiv cfg.p (B_star ⟨i, hi⟩)‖
            else 0) := by
          intro i hi_mem
          by_cases hi : i < cfg.S
          · simp only [hi, ↓reduceDIte, map_smul, map_sub, norm_smul,
              Real.norm_of_nonneg ((w_hat k ω).weights_nonneg _)]
            have hw_le : (w_hat k ω).weights ⟨i, hi⟩ ≤ 1 :=
              (Finset.single_le_sum (fun s' _ ↦ (w_hat k ω).weights_nonneg s')
                (Finset.mem_univ _)).trans_eq (by simp)
            have hi_ge : s0 ≤ i := (Finset.mem_Ico.mp hi_mem).1
            have hB_eq : B_star ⟨i, hi⟩ = B_star ⟨s0, hs0⟩ := by
              dsimp only [B_star]
              rw [h_correct ⟨i, hi⟩ hi_ge, h_correct ⟨s0, hs0⟩ le_rfl]
            have htri :
                ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨i, hi⟩) -
                  vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩)‖ ≤
                ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩) -
                  vecEuclideanEquiv cfg.p (B_star ⟨s0, hs0⟩)‖ +
                ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨i, hi⟩) -
                  vecEuclideanEquiv cfg.p (B_star ⟨i, hi⟩)‖ := by
              rw [hB_eq]
              have h := norm_sub_le
                (vecEuclideanEquiv cfg.p (B_cv_k ⟨i, hi⟩) -
                  vecEuclideanEquiv cfg.p (B_star ⟨s0, hs0⟩))
                (vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩) -
                  vecEuclideanEquiv cfg.p (B_star ⟨s0, hs0⟩))
              have heq :
                  (vecEuclideanEquiv cfg.p (B_cv_k ⟨i, hi⟩) -
                    vecEuclideanEquiv cfg.p (B_star ⟨s0, hs0⟩)) -
                  (vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩) -
                    vecEuclideanEquiv cfg.p (B_star ⟨s0, hs0⟩)) =
                  vecEuclideanEquiv cfg.p (B_cv_k ⟨i, hi⟩) -
                    vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩) := by abel
              rw [heq, add_comm] at h; exact h
            calc (w_hat k ω).weights ⟨i, hi⟩ *
                  ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨i, hi⟩) -
                    vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩)‖
                ≤ (w_hat k ω).weights ⟨i, hi⟩ *
                    (‖vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩) -
                      vecEuclideanEquiv cfg.p (B_star ⟨s0, hs0⟩)‖ +
                     ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨i, hi⟩) -
                      vecEuclideanEquiv cfg.p (B_star ⟨i, hi⟩)‖) :=
                  mul_le_mul_of_nonneg_left htri ((w_hat k ω).weights_nonneg _)
              _ = (w_hat k ω).weights ⟨i, hi⟩ *
                    ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩) -
                      vecEuclideanEquiv cfg.p (B_star ⟨s0, hs0⟩)‖ +
                  (w_hat k ω).weights ⟨i, hi⟩ *
                    ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨i, hi⟩) -
                      vecEuclideanEquiv cfg.p (B_star ⟨i, hi⟩)‖ := by ring
              _ ≤ (w_hat k ω).weights ⟨i, hi⟩ *
                    ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩) -
                      vecEuclideanEquiv cfg.p (B_star ⟨s0, hs0⟩)‖ +
                  ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨i, hi⟩) -
                    vecEuclideanEquiv cfg.p (B_star ⟨i, hi⟩)‖ := by
                  gcongr
                  exact mul_le_of_le_one_left (norm_nonneg _) hw_le
          · simp [hi]
        refine (Finset.sum_le_sum hterm_i).trans ?_
        have hsplit :
            (∑ i ∈ Finset.Ico s0 cfg.S,
              if hi : i < cfg.S then
                (w_hat k ω).weights ⟨i, hi⟩ *
                  ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩) -
                    vecEuclideanEquiv cfg.p (B_star ⟨s0, hs0⟩)‖ +
                ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨i, hi⟩) -
                  vecEuclideanEquiv cfg.p (B_star ⟨i, hi⟩)‖
              else 0) =
            (∑ i ∈ Finset.Ico s0 cfg.S,
              if hi : i < cfg.S then
                (w_hat k ω).weights ⟨i, hi⟩ *
                  ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩) -
                    vecEuclideanEquiv cfg.p (B_star ⟨s0, hs0⟩)‖
              else 0) +
            (∑ i ∈ Finset.Ico s0 cfg.S,
              if hi : i < cfg.S then
                ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨i, hi⟩) -
                  vecEuclideanEquiv cfg.p (B_star ⟨i, hi⟩)‖
              else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs <;> ring
        rw [hsplit]
        have hw_sum_le :
            (∑ i ∈ Finset.Ico s0 cfg.S,
              if hi : i < cfg.S then
                (w_hat k ω).weights ⟨i, hi⟩ *
                  ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩) -
                    vecEuclideanEquiv cfg.p (B_star ⟨s0, hs0⟩)‖
              else 0) ≤
            2 * ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩) -
              vecEuclideanEquiv cfg.p (B_star ⟨s0, hs0⟩)‖ := by
          have hle_univ :
              (∑ i ∈ Finset.Ico s0 cfg.S,
                if hi : i < cfg.S then
                  (w_hat k ω).weights ⟨i, hi⟩ *
                    ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩) -
                      vecEuclideanEquiv cfg.p (B_star ⟨s0, hs0⟩)‖
                else 0) ≤
              ∑ i ∈ Finset.range cfg.S,
                if hi : i < cfg.S then
                  (w_hat k ω).weights ⟨i, hi⟩ *
                    ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩) -
                      vecEuclideanEquiv cfg.p (B_star ⟨s0, hs0⟩)‖
                else 0 := by
            rw [← Finset.sum_range_add_sum_Ico _ hs0.le]
            have hnonneg : 0 ≤ ∑ i ∈ Finset.range s0,
                if hi : i < cfg.S then
                  (w_hat k ω).weights ⟨i, hi⟩ *
                    ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩) -
                      vecEuclideanEquiv cfg.p (B_star ⟨s0, hs0⟩)‖
                else 0 := by
              refine Finset.sum_nonneg fun i _ ↦ ?_
              split_ifs
              · exact mul_nonneg ((w_hat k ω).weights_nonneg _) (norm_nonneg _)
              · exact le_rfl
            linarith only [hnonneg]
          have hrhs_eq :
              (∑ i ∈ Finset.range cfg.S,
                if hi : i < cfg.S then
                  (w_hat k ω).weights ⟨i, hi⟩ *
                    ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩) -
                      vecEuclideanEquiv cfg.p (B_star ⟨s0, hs0⟩)‖
                else 0) =
              ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩) -
                vecEuclideanEquiv cfg.p (B_star ⟨s0, hs0⟩)‖ := by
            rw [← Fin.sum_univ_eq_sum_range]
            have hsimp :
                (∑ s : Fin cfg.S,
                  if hi : (s : ℕ) < cfg.S then
                    (w_hat k ω).weights ⟨s, hi⟩ *
                      ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩) -
                        vecEuclideanEquiv cfg.p (B_star ⟨s0, hs0⟩)‖
                  else 0) =
                ∑ s : Fin cfg.S,
                  (w_hat k ω).weights s *
                    ‖vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩) -
                      vecEuclideanEquiv cfg.p (B_star ⟨s0, hs0⟩)‖ := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              simp [s.isLt]
            have hw1 : ∑ s : Fin cfg.S, (w_hat k ω).weights s = 1 := by simp
            rw [hsimp, ← Finset.sum_mul, hw1, one_mul]
          rw [hrhs_eq] at hle_univ
          linarith only [hle_univ, norm_nonneg (vecEuclideanEquiv cfg.p (B_cv_k ⟨s0, hs0⟩) -
            vecEuclideanEquiv cfg.p (B_star ⟨s0, hs0⟩))]
        linarith only [hw_sum_le]
      dsimp only [B_bound]
      linarith only [hu_norm, hpart1, hpart2]
    have hu_abs : |u_vec k ω| = u_vec k ω := abs_of_nonneg (norm_nonneg _)
    linarith only [hω, hu_le_B, hu_abs, le_abs_self (B_bound k ω)]
  -- Transfer O_p(n_k^{-1/2}) from u_vec to underfittedWeightSum via Condition 7
  rw [isBigOInProbability_def] at hu_op ⊢
  intro ε hε
  obtain ⟨M_u, hMu, htail_u⟩ := hu_op ε hε
  let C7 : ℝ := Real.sqrt ((s0 : ℝ) / hc7.c0)
  have hC7_pos : 0 < C7 :=
    Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hs0_pos) hc7.hc0)
  -- For k < hc7.K7, underfittedWeightSum ≤ 1 ≤ n_k^{1/2} * n_k^{-1/2}
  let S_init7 : Finset ℕ := Finset.range (hc7.K7 + 1)
  let M_init7 : ℝ := S_init7.sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos hc7.K7)⟩
    (fun k ↦ (cfg.n k : ℝ) ^ (1 / 2 : ℝ))
  have hM_init7_pos : 0 < M_init7 :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (cfg.n_pos 0)) _)
      (Finset.le_sup' (fun k ↦ (cfg.n k : ℝ) ^ (1 / 2 : ℝ))
        (Finset.mem_range.mpr (Nat.succ_pos hc7.K7)))
  refine ⟨max (C7 * M_u) M_init7, by positivity, fun k ↦ ?_⟩
  set r_inv : ℝ := (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ))
  have hr_inv_pos : 0 < r_inv := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (cfg.n_pos k)) _
  by_cases hk7 : hc7.K7 ≤ k
  · have hae := hc7.heig_min_ae k hk7 j0
    let idx_last : Fin (Fintype.card (Fin s0)) :=
      ⟨s0 - 1, by simp [Nat.sub_lt hs0_pos Nat.one_pos]⟩
    let bad := {ω | ¬ (hc7.c0 ≤ (isHermitian_underfittedGram s0 hs0
      (fun s ↦ kruskalTensor (B_cv_fac k j0 s ω))).eigenvalues₀ idx_last)}
    have hbad_zero : P bad = 0 := ae_iff.mp hae
    have hbad_real : P.real bad = 0 := by simp [Measure.real, hbad_zero]
    have hsub_union :
        {ω | max (C7 * M_u) M_init7 * |r_inv| <
          |underfittedWeightSum s0 hs0.le (w_hat k ω)|} ⊆
        {ω | M_u * |r_inv| < |u_vec k ω|} ∪ bad := by
      intro ω hω
      by_cases hgood : hc7.c0 ≤ (isHermitian_underfittedGram s0 hs0
        (fun s ↦ kruskalTensor (B_cv_fac k j0 s ω))).eigenvalues₀ idx_last
      · left
        have hgood' : hc7.c0 ≤ (isHermitian_underfittedGram s0 hs0
            (fun s ↦ kruskalTensor (B_cv_fac k j0 s ω))).eigenvalues₀
              ⟨Fintype.card (Fin s0) - 1,
                Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨⟨0, hs0_pos⟩⟩) Nat.one_pos⟩ := by
          convert hgood using 2
          ext; simp [idx_last]
        have hw_le := underfittedWeightSum_le_of_eigenvalue_ge s0 hs0 hs0_pos
          (fun s ↦ kruskalTensor (B_cv_fac k j0 s ω)) (w_hat k ω) hc7.hc0 hgood'
        have hw_abs : |underfittedWeightSum s0 hs0.le (w_hat k ω)| =
            underfittedWeightSum s0 hs0.le (w_hat k ω) :=
          abs_of_nonneg (underfittedWeightSum_nonneg s0 hs0.le (w_hat k ω))
        have hu_abs : |u_vec k ω| = u_vec k ω := abs_of_nonneg (norm_nonneg _)
        have hr_abs : |r_inv| = r_inv := abs_of_pos hr_inv_pos
        have hM_le : C7 * M_u * r_inv ≤ max (C7 * M_u) M_init7 * r_inv :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hr_inv_pos.le
        dsimp only [C7, u_vec] at hw_le hM_le hu_abs
        by_contra hle_u
        change ¬ (M_u * |r_inv| < |u_vec k ω|) at hle_u
        push Not at hle_u
        rw [hu_abs, hr_abs] at hle_u
        have hprod : C7 * u_vec k ω ≤ C7 * (M_u * r_inv) :=
          mul_le_mul_of_nonneg_left hle_u hC7_pos.le
        dsimp only [C7, u_vec] at hprod
        change max (C7 * M_u) M_init7 * |r_inv| <
          |underfittedWeightSum s0 hs0.le (w_hat k ω)| at hω
        rw [hw_abs, hr_abs] at hω
        linarith only [hω, hw_le, hprod, hM_le]
      · exact Or.inr hgood
    calc P.real {ω | max (C7 * M_u) M_init7 * |r_inv| <
            |underfittedWeightSum s0 hs0.le (w_hat k ω)|}
        ≤ P.real ({ω | M_u * |r_inv| < |u_vec k ω|} ∪ bad) := measureReal_mono hsub_union
      _ ≤ P.real {ω | M_u * |r_inv| < |u_vec k ω|} + P.real bad := measureReal_union_le _ _
      _ ≤ ε + 0 := add_le_add (htail_u k) hbad_real.le
      _ = ε := add_zero ε
  · push Not at hk7
    have hemp : {ω | max (C7 * M_u) M_init7 * |r_inv| <
        |underfittedWeightSum s0 hs0.le (w_hat k ω)|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hw_le_one : underfittedWeightSum s0 hs0.le (w_hat k ω) ≤ 1 := by
        calc underfittedWeightSum s0 hs0.le (w_hat k ω)
            ≤ ∑ s : Fin cfg.S, (w_hat k ω).weights s := by
              unfold underfittedWeightSum
              let gw : ℕ → ℝ := fun i ↦
                if hi : i < cfg.S then (w_hat k ω).weights ⟨i, hi⟩ else 0
              have hcast_lhs :
                  (∑ r : Fin s0, (w_hat k ω).weights ⟨r.val, lt_trans r.isLt hs0⟩) =
                  ∑ r : Fin s0, gw r.val :=
                Finset.sum_congr rfl fun r _ ↦ by simp [gw, lt_trans r.isLt hs0]
              have hcast_rhs :
                  (∑ s : Fin cfg.S, (w_hat k ω).weights s) =
                  ∑ s : Fin cfg.S, gw s.val :=
                Finset.sum_congr rfl fun s _ ↦ by simp [gw]
              rw [hcast_lhs, hcast_rhs, Fin.sum_univ_eq_sum_range gw,
                Fin.sum_univ_eq_sum_range gw, ← Finset.sum_range_add_sum_Ico gw hs0.le]
              have hnonneg : 0 ≤ ∑ i ∈ Finset.Ico s0 cfg.S, gw i := by
                refine Finset.sum_nonneg fun i _ ↦ ?_
                dsimp [gw]; split_ifs
                · exact (w_hat k ω).weights_nonneg _
                · exact le_rfl
              linarith only [hnonneg]
          _ = 1 := by simp
      have hw_abs : |underfittedWeightSum s0 hs0.le (w_hat k ω)| ≤ 1 := by
        rw [abs_of_nonneg (underfittedWeightSum_nonneg s0 hs0.le (w_hat k ω))]
        exact hw_le_one
      have hmem : k ∈ S_init7 := Finset.mem_range.mpr (Nat.lt_succ_of_lt hk7)
      have hsup : (cfg.n k : ℝ) ^ (1 / 2 : ℝ) ≤ M_init7 :=
        Finset.le_sup' (fun k' ↦ (cfg.n k' : ℝ) ^ (1 / 2 : ℝ)) hmem
      have hprod : (cfg.n k : ℝ) ^ (1 / 2 : ℝ) * r_inv = 1 := by
        have hn_pos : (0 : ℝ) < cfg.n k := Nat.cast_pos.mpr (cfg.n_pos k)
        dsimp [r_inv]
        rw [← Real.rpow_add hn_pos]
        norm_num
      have hr_abs : |r_inv| = r_inv := abs_of_pos hr_inv_pos
      rw [hr_abs]
      calc |underfittedWeightSum s0 hs0.le (w_hat k ω)|
          ≤ 1 := hw_abs
        _ = (cfg.n k : ℝ) ^ (1 / 2 : ℝ) * r_inv := hprod.symm
        _ ≤ M_init7 * r_inv := mul_le_mul_of_nonneg_right hsup hr_inv_pos.le
        _ ≤ max (C7 * M_u) M_init7 * r_inv :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hr_inv_pos.le
    rw [hemp]
    simp [hε.le]

/-- **Theorem 3 (`\label{thm3}`, Asymptotic vanishing of underfitted model weights)**:
Under Conditions 1–5 and Condition 7, when correct models $s \ge s_0$
exist in the candidate set, the total weight
$\widehat{w}_{\Delta, k} = \sum_{s=1}^{s_0} \widehat{w}_{k, s}$
assigned to underfitted models converges to $0$ in probability as $k \to \infty$:
$$\widehat{w}_{\Delta, k} = o_p(1).$$ -/
theorem underfitted_weights_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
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
    (s0 : ℕ) (hs0 : s0 < cfg.S) (hs0_pos : 0 < s0)
    (h_correct : ∀ s : Fin cfg.S, s0 ≤ s.val → kruskalTensor (B_star_fac s) = cfg.B0)
    (hc7 : Condition7 P cfg s0 hs0 hs0_pos (fun k j s ω ↦ kruskalTensor (B_cv_fac k j s ω)))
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
      cvCriterion cfg.fam cfg.J (cfg.n0 k) (cfg.X k) (fun i ↦ y k i ω)
        (fun j s ↦ kruskalTensor (B_cv_fac k j s ω)) (w_hat k ω) ≤
      cvCriterion cfg.fam cfg.J (cfg.n0 k) (cfg.X k) (fun i ↦ y k i ω)
        (fun j s ↦ kruskalTensor (B_cv_fac k j s ω)) w) :
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η →
      ∀ᶠ k : ℕ in atTop,
        P.real {ω | η < |underfittedWeightSum s0 hs0.le (w_hat k ω)|} ≤ ε := by
  have hop := isBigOInProbability_underfittedWeightSum y w_hat hc1 hc2 hc3 hc4 hc5
    s0 hs0 hs0_pos h_correct hc7 h_int h_uncorr h_var hw_hat
  rw [isBigOInProbability_def] at hop
  intro ε hε η hη
  obtain ⟨M, hM, htail⟩ := hop ε hε
  have h_rn_inv_tendsto :
      Tendsto (fun k ↦ (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ))) atTop (nhds 0) := by
    have hn_rpow : Tendsto (fun k ↦ (cfg.n k : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.comp cfg.tendsto_n)
    refine (tendsto_inv_atTop_zero.comp hn_rpow).congr fun k ↦ ?_
    rw [Function.comp_apply, ← Real.rpow_neg (Nat.cast_nonneg _)]
  have hev : ∀ᶠ k : ℕ in atTop, M * (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ η :=
    ((tendsto_const_nhds (x := M)).mul h_rn_inv_tendsto).eventually_le_const
      (by simpa using hη)
  filter_upwards [hev] with k hk
  have hr_pos : 0 < (cfg.n k : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (cfg.n_pos k)) _
  refine (measureReal_mono fun ω hω ↦ ?_).trans (htail k)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [abs_of_pos hr_pos]
  linarith only [hω, hk]

end UnderfittedWeights

end Papers.arxiv_2311_13412
