module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Daniel Boissonnat, Kunal Dutta,
   "Dimensionality Reduction for Persistent Homology with Gaussian Kernels", arXiv:2301.03321
   (v1), https://arxiv.org/abs/2301.03321. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03321.RFFUniform

/-!
# Multiscale Relative Random Fourier Features Distortion on Bounded-Diameter Sets

Formalization of Section 4.1, Theorem 9, Case (ii) of
Boissonnat and Dutta (`arXiv:2301.03321v1`) under standard Lean axioms, establishing uniform
`(1 ± ε)` relative preservation of pairwise Gaussian kernel distances across arbitrary (finite or
infinite) bounded-diameter subsets `P ⊆ ℝ^D` with `O(D ε⁻² log(D (r + 1) / (ε δ)))` random
features and no minimum-separation hypothesis:

1. **Quadratic unit-ball polarization net**: uniform `(1 ± ε / 8)` control of the empirical
   second-moment quadratic form `(1 / m) ∑ ⟪ω i, σ • u⟫²` across all `u ∈ ℝ^D` from a `(1 / 8)`-net
   of `Metric.closedBall 0 1`, handling tiny difference vectors `‖u‖ ≤ √ε / (2 M₀)`.
2. **Dyadic shell nets**: scale-invariant nets on `O(log(M₀ / √ε))` dyadic shells `[α_k, 2 α_k]`
   handling intermediate difference vectors `√ε / (2 M₀) ≤ ‖u‖ ≤ 1`.
3. **Macroscopic net & Theorem 9 Case (ii)**: `chenPhillips_dimred_bounded_diam`,
   `chenPhillips_dimred_dist_bounded_diam`, and `exists_rffMap_distortion_bounded_diam`.

## Main declarations

* `Papers.arxiv_2301_03321.chenPhillips_dimred_bounded_diam`,
  `Papers.arxiv_2301_03321.chenPhillips_dimred_dist_bounded_diam`,
  `Papers.arxiv_2301_03321.exists_rffMap_distortion_bounded_diam`.

## Source correspondence

* `KernelsSocg23Arxiv.tex` (`arXiv:2301.03321v1`), Section 4.1:
  - Theorem 9, Case (ii) —
    `chenPhillips_dimred_bounded_diam`, `chenPhillips_dimred_dist_bounded_diam`,
    `exists_rffMap_distortion_bounded_diam`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2301_03321

section MultiscaleBoundedDiameter

private lemma two_mul_one_sub_cos_le_sq_ms (θ : ℝ) : 2 * (1 - Real.cos θ) ≤ θ ^ 2 := by
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    have hid := Real.sin_sq_add_cos_sq (θ / 2)
    have hθ : 2 * (θ / 2) = θ := by ring
    rw [hθ] at h2
    linarith
  have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith

private lemma two_mul_one_sub_cos_ge_of_abs_le_one {θ : ℝ} (hθ : |θ| ≤ 1) :
    θ ^ 2 - θ ^ 4 / 8 ≤ 2 * (1 - Real.cos θ) := by
  have hcb := Real.cos_bound hθ
  have hpow4 : |θ| ^ 4 = θ ^ 4 := by
    have h2 : |θ| ^ 2 = θ ^ 2 := sq_abs θ
    calc |θ| ^ 4 = (|θ| ^ 2) ^ 2 := by ring
      _ = (θ ^ 2) ^ 2 := by rw [h2]
      _ = θ ^ 4 := by ring
  rw [hpow4] at hcb
  have hcos_hi : Real.cos θ ≤ 1 - θ ^ 2 / 2 + θ ^ 4 * (5 / 96) := by
    linarith [(abs_le.mp hcb).2]
  have hθ4 : 0 ≤ θ ^ 4 := by positivity
  linarith

private lemma gaussianKernelDistSq_smul_zero_bounds {D : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {u : EuclideanSpace ℝ (Fin D)} (hu : ‖u‖ ≤ 1) :
    (1 - (3 / 8 : ℝ) * ‖u‖ ^ 2) * ‖u‖ ^ 2 ≤ gaussianKernelDistSq σ (σ • u) 0 ∧
    gaussianKernelDistSq σ (σ • u) 0 ≤ ‖u‖ ^ 2 := by
  have hdk_eq : gaussianKernelDistSq σ (σ • u) 0 = 2 * (1 - Real.exp (-‖u‖ ^ 2 / 2)) := by
    rw [gaussianKernelDistSq_def, gaussianKernel_def, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_pos hσ, mul_pow]
    congr 3
    field_simp
  rw [hdk_eq]
  refine ⟨?_, by linarith [Real.add_one_le_exp (-‖u‖ ^ 2 / 2)]⟩
  have hu2_le1 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have habs : |-‖u‖ ^ 2 / 2| ≤ 1 := by
    rw [abs_of_nonpos (by nlinarith [sq_nonneg ‖u‖])]; linarith [sq_nonneg ‖u‖]
  have hbd := Real.exp_bound habs (n := 2) (by norm_num)
  have hsum : (∑ k ∈ Finset.range 2, (-‖u‖ ^ 2 / 2) ^ k / (k.factorial : ℝ)) =
      1 - ‖u‖ ^ 2 / 2 := by
    simp [Finset.sum_range_succ]
    ring
  have hrhs : |-‖u‖ ^ 2 / 2| ^ 2 * ((2 + 1 : ℕ) / ((Nat.factorial 2 : ℝ) * (2 : ℕ))) =
      (3 / 16 : ℝ) * ‖u‖ ^ 4 := by
    rw [sq_abs]
    norm_num
    ring
  rw [hsum, hrhs] at hbd
  linarith [(abs_le.mp hbd).2]

private lemma gaussianKernelDistSq_smul_zero_ge_two_thirds {D : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {u : EuclideanSpace ℝ (Fin D)} (hu : 1 ≤ ‖u‖) :
    2 / 3 ≤ gaussianKernelDistSq σ (σ • u) 0 := by
  have hdk_eq : gaussianKernelDistSq σ (σ • u) 0 = 2 * (1 - Real.exp (-‖u‖ ^ 2 / 2)) := by
    rw [gaussianKernelDistSq_def, gaussianKernel_def, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_pos hσ, mul_pow]
    congr 3
    field_simp
  have hexp_le : Real.exp (-‖u‖ ^ 2 / 2) ≤ 2 / 3 := by
    have h1 : -‖u‖ ^ 2 / 2 ≤ -1 / 2 := by nlinarith [norm_nonneg u]
    have h2 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have h3 : Real.exp (-1 / 2 : ℝ) ≤ 2 / 3 := by
      have heq : Real.exp (-1 / 2 : ℝ) = (Real.exp (1 / 2 : ℝ))⁻¹ := by
        rw [← Real.exp_neg]; ring_nf
      rw [heq]
      exact (inv_anti₀ (by norm_num) h2).trans_eq (by norm_num)
    exact (Real.exp_le_exp.mpr h1).trans h3
  rw [hdk_eq]
  linarith

private lemma abs_diff_rff_and_kernel_smul_le {D m : ℕ} (hm : 0 < m)
    {σ M₀ : ℝ} (hσ : 0 < σ) (hM₀ : 0 ≤ M₀)
    {ω : Fin m → EuclideanSpace ℝ (Fin D)} (hω : ∀ i : Fin m, ‖ω i‖ ≤ M₀ / σ)
    (u v : EuclideanSpace ℝ (Fin D)) :
    |‖rffMap m ω (σ • u) - rffMap m ω 0‖ ^ 2 - ‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2| ≤
      M₀ ^ 2 * (‖u‖ + ‖v‖) * ‖u - v‖ ∧
    |gaussianKernelDistSq σ (σ • u) 0 - gaussianKernelDistSq σ (σ • v) 0| ≤
      (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have hM_nonneg : 0 ≤ M₀ / σ := div_nonneg hM₀ hσ.le
  have hnorm_smul (w : EuclideanSpace ℝ (Fin D)) : (M₀ / σ) * ‖σ • w‖ = M₀ * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
    field_simp
  refine ⟨?_, ?_⟩
  · have hn_u : ‖rffMap m ω (σ • u) - rffMap m ω 0‖ ≤ M₀ * ‖u‖ := by
      simpa [sub_zero, hnorm_smul u] using norm_rffMap_sub_le_of_norm_le hm hM_nonneg hω (σ • u) 0
    have hn_v : ‖rffMap m ω (σ • v) - rffMap m ω 0‖ ≤ M₀ * ‖v‖ := by
      simpa [sub_zero, hnorm_smul v] using norm_rffMap_sub_le_of_norm_le hm hM_nonneg hω (σ • v) 0
    have hn_uv : |‖rffMap m ω (σ • u) - rffMap m ω 0‖ - ‖rffMap m ω (σ • v) - rffMap m ω 0‖| ≤
        M₀ * ‖u - v‖ := by
      calc |‖rffMap m ω (σ • u) - rffMap m ω 0‖ - ‖rffMap m ω (σ • v) - rffMap m ω 0‖|
          ≤ ‖(rffMap m ω (σ • u) - rffMap m ω 0) - (rffMap m ω (σ • v) - rffMap m ω 0)‖ :=
            abs_norm_sub_norm_le _ _
        _ = ‖rffMap m ω (σ • u) - rffMap m ω (σ • v)‖ := by congr 1; abel
        _ ≤ (M₀ / σ) * ‖σ • u - σ • v‖ :=
            norm_rffMap_sub_le_of_norm_le hm hM_nonneg hω (σ • u) (σ • v)
        _ = M₀ * ‖u - v‖ := by rw [← smul_sub, hnorm_smul]
    have hsum : |‖rffMap m ω (σ • u) - rffMap m ω 0‖ + ‖rffMap m ω (σ • v) - rffMap m ω 0‖| ≤
        M₀ * (‖u‖ + ‖v‖) := by
      rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      linarith
    have hfac : ‖rffMap m ω (σ • u) - rffMap m ω 0‖ ^ 2 -
        ‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2 =
        (‖rffMap m ω (σ • u) - rffMap m ω 0‖ + ‖rffMap m ω (σ • v) - rffMap m ω 0‖) *
        (‖rffMap m ω (σ • u) - rffMap m ω 0‖ - ‖rffMap m ω (σ • v) - rffMap m ω 0‖) := by ring
    rw [hfac, abs_mul]
    calc |‖rffMap m ω (σ • u) - rffMap m ω 0‖ + ‖rffMap m ω (σ • v) - rffMap m ω 0‖| *
          |‖rffMap m ω (σ • u) - rffMap m ω 0‖ - ‖rffMap m ω (σ • v) - rffMap m ω 0‖|
        ≤ (M₀ * (‖u‖ + ‖v‖)) * (M₀ * ‖u - v‖) :=
          mul_le_mul hsum hn_uv (abs_nonneg _) (by positivity)
      _ = M₀ ^ 2 * (‖u‖ + ‖v‖) * ‖u - v‖ := by ring
  · have hk_u : gaussianKernelDist σ (σ • u) 0 ≤ ‖u‖ := by
      refine (gaussianKernelDist_le_norm_div hσ (σ • u) 0).trans_eq ?_
      rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hσ, mul_div_cancel_left₀ _ hσ.ne']
    have hk_v : gaussianKernelDist σ (σ • v) 0 ≤ ‖v‖ := by
      refine (gaussianKernelDist_le_norm_div hσ (σ • v) 0).trans_eq ?_
      rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hσ, mul_div_cancel_left₀ _ hσ.ne']
    have hk_uv : |gaussianKernelDist σ (σ • u) 0 - gaussianKernelDist σ (σ • v) 0| ≤ ‖u - v‖ := by
      refine (abs_gaussianKernelDist_sub_le hσ (σ • u) (σ • v) 0 0).trans_eq ?_
      rw [sub_self, norm_zero, add_zero, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos hσ, mul_div_cancel_left₀ _ hσ.ne']
    have hsum : |gaussianKernelDist σ (σ • u) 0 + gaussianKernelDist σ (σ • v) 0| ≤ ‖u‖ + ‖v‖ := by
      rw [abs_of_nonneg (add_nonneg (gaussianKernelDist_nonneg _ _ _)
        (gaussianKernelDist_nonneg _ _ _))]
      linarith
    have hfac : gaussianKernelDistSq σ (σ • u) 0 - gaussianKernelDistSq σ (σ • v) 0 =
        (gaussianKernelDist σ (σ • u) 0 + gaussianKernelDist σ (σ • v) 0) *
        (gaussianKernelDist σ (σ • u) 0 - gaussianKernelDist σ (σ • v) 0) := by
      rw [← gaussianKernelDist_sq σ (σ • u) 0, ← gaussianKernelDist_sq σ (σ • v) 0]
      ring
    rw [hfac, abs_mul]
    exact mul_le_mul hsum hk_uv (abs_nonneg _) (by positivity)

private lemma exists_dyadic_shell {x : ℝ} :
    ∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) ≤ x → x ≤ 1 →
      ∃ k < n + 1, (1 / 2 : ℝ) ^ (k + 1) ≤ x ∧ x ≤ 2 * (1 / 2 : ℝ) ^ (k + 1)
  | 0, hlo, hhi =>
      ⟨0, Nat.zero_lt_one, hlo, by linarith [show 2 * (1 / 2 : ℝ) ^ 1 = 1 by norm_num]⟩
  | n + 1, hlo, hhi => by
      by_cases hmid : (1 / 2 : ℝ) ^ (n + 1) ≤ x
      · obtain ⟨k, hk, hk1, hk2⟩ := exists_dyadic_shell n hmid hhi
        exact ⟨k, Nat.lt_succ_of_lt hk, hk1, hk2⟩
      · push Not at hmid
        refine ⟨n + 1, Nat.lt_succ_self (n + 1), hlo, ?_⟩
        have hpow : 2 * (1 / 2 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) ^ (n + 1) := by
          rw [pow_succ]
          ring
        linarith

private lemma rffQuad_uniform_unit_of_net {D m : ℕ} {σ ε : ℝ} (hε0 : 0 < ε)
    {N₁ : Finset (EuclideanSpace ℝ (Fin D))}
    (hN₁ : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1, ∃ y ∈ N₁, ‖x - y‖ ≤ 1 / 8)
    {ω : Fin m → EuclideanSpace ℝ (Fin D)}
    (hnet : ∀ v ∈ N₁,
      (1 - ε / 24) * ‖v‖ ^ 2 ≤ (1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • v⟫_ℝ ^ 2 ∧
      (1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • v⟫_ℝ ^ 2 ≤ (1 + ε / 24) * ‖v‖ ^ 2)
    (u : EuclideanSpace ℝ (Fin D)) :
    (1 - ε / 8) * ‖u‖ ^ 2 ≤ (1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • u⟫_ℝ ^ 2 ∧
    (1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • u⟫_ℝ ^ 2 ≤ (1 + ε / 8) * ‖u‖ ^ 2 := by
  let B : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ := fun a b ↦
    (1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • a⟫_ℝ * ⟪ω i, σ • b⟫_ℝ - ⟪a, b⟫_ℝ
  have hB_diag (a : EuclideanSpace ℝ (Fin D)) :
      B a a = (1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • a⟫_ℝ ^ 2 - ‖a‖ ^ 2 := by
    dsimp [B]
    simp_rw [← sq, real_inner_self_eq_norm_sq]
  have hB_smul (c₁ c₂ : ℝ) (a b : EuclideanSpace ℝ (Fin D)) :
      B (c₁ • a) (c₂ • b) = c₁ * c₂ * B a b := by
    dsimp [B]
    have hterm (i : Fin m) : ⟪ω i, σ • (c₁ • a)⟫_ℝ * ⟪ω i, σ • (c₂ • b)⟫_ℝ =
        (c₁ * c₂) * (⟪ω i, σ • a⟫_ℝ * ⟪ω i, σ • b⟫_ℝ) := by
      simp only [smul_comm σ, real_inner_smul_right]
      ring
    simp_rw [hterm, ← Finset.mul_sum, real_inner_smul_left, real_inner_smul_right]
    ring
  have hB_add_self (a b : EuclideanSpace ℝ (Fin D)) :
      B (a + b) (a + b) = B a a + 2 * B a b + B b b := by
    dsimp [B]
    have hterm (i : Fin m) : ⟪ω i, σ • (a + b)⟫_ℝ * ⟪ω i, σ • (a + b)⟫_ℝ =
        ⟪ω i, σ • a⟫_ℝ * ⟪ω i, σ • a⟫_ℝ +
        2 * (⟪ω i, σ • a⟫_ℝ * ⟪ω i, σ • b⟫_ℝ) +
        ⟪ω i, σ • b⟫_ℝ * ⟪ω i, σ • b⟫_ℝ := by
      rw [smul_add, inner_add_right]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, inner_add_left,
      inner_add_right, real_inner_comm b a]
    ring
  have hB_pol (a b : EuclideanSpace ℝ (Fin D)) :
      B ((1 / 2 : ℝ) • (a + b)) ((1 / 2 : ℝ) • (a + b)) -
      B ((1 / 2 : ℝ) • (a - b)) ((1 / 2 : ℝ) • (a - b)) = B a b := by
    have hsub_eq : a - b = a + (-1 : ℝ) • b := by simp [sub_eq_add_neg]
    have hneg_b : B a ((-1 : ℝ) • b) = -B a b := by
      have h1 := hB_smul 1 (-1) a b
      rw [one_smul] at h1
      linarith
    rw [hB_smul, hB_smul, hsub_eq, hB_add_self, hB_add_self, hneg_b, hB_smul]
    ring
  have hcont : Continuous fun a : EuclideanSpace ℝ (Fin D) ↦ |B a a| := by
    have heq : (fun a : EuclideanSpace ℝ (Fin D) ↦ |B a a|) =
        fun a ↦ |(1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • a⟫_ℝ ^ 2 - ‖a‖ ^ 2| :=
      funext fun a ↦ congrArg abs (hB_diag a)
    rw [heq]
    fun_prop
  obtain ⟨v₀, hv₀_mem, hv₀_max⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin D)) 1).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hcont.continuousOn
  let S : ℝ := |B v₀ v₀|
  have hS_ge (a : EuclideanSpace ℝ (Fin D))
      (ha : a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1) : |B a a| ≤ S :=
    hv₀_max ha
  have hS_le : S ≤ ε / 8 := by
    obtain ⟨x, hx_N, hvx⟩ := hN₁ v₀ hv₀_mem
    let h : EuclideanSpace ℝ (Fin D) := v₀ - x
    have hh_norm : ‖h‖ ≤ 1 / 8 := hvx
    have hv₀_norm : ‖v₀‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hv₀_mem
    have hx_norm : ‖x‖ ≤ 9 / 8 := by
      have hx_eq : x = v₀ - h := by dsimp [h]; abel
      rw [hx_eq]
      exact (norm_sub_le v₀ h).trans (by linarith)
    let u₁ : EuclideanSpace ℝ (Fin D) := (8 / 9 : ℝ) • x
    let u₂ : EuclideanSpace ℝ (Fin D) := (8 : ℝ) • h
    have hu₁_norm : ‖u₁‖ ≤ 1 := by
      dsimp [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    have hu₂_norm : ‖u₂‖ ≤ 1 := by
      dsimp [u₂]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    have hu₂_mem : u₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1 := by
      simpa [Metric.mem_closedBall] using hu₂_norm
    have hw_pos_mem : (1 / 2 : ℝ) • (u₁ + u₂) ∈ Metric.closedBall 0 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num)]
      linarith [norm_add_le u₁ u₂]
    have hw_neg_mem : (1 / 2 : ℝ) • (u₁ - u₂) ∈ Metric.closedBall 0 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num)]
      linarith [norm_sub_le u₁ u₂]
    have hB_hh : |B h h| ≤ S / 64 := by
      have h64 := hS_ge u₂ hu₂_mem
      dsimp [u₂] at h64
      rw [hB_smul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8 * 8)] at h64
      linarith
    have hB_xh : |2 * B x h| ≤ (36 / 64 : ℝ) * S := by
      have hp := hB_pol u₁ u₂
      have h1 := hS_ge _ hw_pos_mem
      have h2 := hS_ge _ hw_neg_mem
      have habs_u12 : |B u₁ u₂| ≤ 2 * S := by
        rw [← hp]
        exact (abs_sub _ _).trans (by linarith)
      dsimp [u₁, u₂] at habs_u12
      rw [hB_smul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (8 / 9) * 8)] at habs_u12
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hB_xx : |B x x| ≤ (27 / 512 : ℝ) * ε := by
      obtain ⟨hlo, hhi⟩ := hnet x hx_N
      have habs_x : |B x x| ≤ (ε / 24) * ‖x‖ ^ 2 := by
        rw [hB_diag, abs_le]
        exact ⟨by linarith, by linarith⟩
      have hx2 : ‖x‖ ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx_norm 2
      exact habs_x.trans ((mul_le_mul_of_nonneg_left hx2 (by positivity)).trans_eq (by ring))
    have hv₀_decomp : v₀ = x + h := by dsimp [h]; abel
    have hS_tri : S ≤ |B x x| + |2 * B x h| + |B h h| := by
      dsimp [S]
      rw [hv₀_decomp, hB_add_self]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let v : EuclideanSpace ℝ (Fin D) := ‖u‖⁻¹ • u
    have hv_mem : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hu_pos.ne']
    have hBv : |B v v| ≤ ε / 8 := (hS_ge v hv_mem).trans hS_le
    have hu_eq : u = ‖u‖ • v := by dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
    have hBu : |B u u| ≤ (ε / 8) * ‖u‖ ^ 2 := by
      conv_lhs => rw [hu_eq]
      rw [hB_smul, abs_mul, abs_of_nonneg (mul_self_nonneg ‖u‖)]
      nlinarith
    rw [hB_diag, abs_le] at hBu
    exact ⟨by linarith [hBu.1], by linarith [hBu.2]⟩

private lemma rffMap_tiny_diff_distortion {D m : ℕ}
    {σ ε M₀ : ℝ} (hσ : 0 < σ) (hε0 : 0 < ε) (hε1 : ε < 1) (hM₀ : 2 ≤ M₀)
    {ω : Fin m → EuclideanSpace ℝ (Fin D)} (hω : ∀ i : Fin m, ‖ω i‖ ≤ M₀ / σ)
    (hquad : ∀ u : EuclideanSpace ℝ (Fin D),
      (1 - ε / 8) * ‖u‖ ^ 2 ≤ (1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • u⟫_ℝ ^ 2 ∧
      (1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • u⟫_ℝ ^ 2 ≤ (1 + ε / 8) * ‖u‖ ^ 2)
    {u : EuclideanSpace ℝ (Fin D)} (hu : ‖u‖ ≤ Real.sqrt ε / (2 * M₀)) :
    (1 - ε) * gaussianKernelDistSq σ (σ • u) 0 ≤ ‖rffMap m ω (σ • u) - rffMap m ω 0‖ ^ 2 ∧
    ‖rffMap m ω (σ • u) - rffMap m ω 0‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ (σ • u) 0 := by
  let Q : ℝ := (1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • u⟫_ℝ ^ 2
  obtain ⟨hQ_lo, hQ_hi⟩ := hquad u
  have hQ_nonneg : 0 ≤ Q := by dsimp [Q]; positivity
  have hu_quarter : ‖u‖ ≤ Real.sqrt ε / 4 := by
    refine hu.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg ε) (by norm_num) ?_)
    linarith
  have hu_le1 : ‖u‖ ≤ 1 := by
    have hsq1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1.le
    linarith
  have hu2_le : ‖u‖ ^ 2 ≤ ε / 16 := by
    calc ‖u‖ ^ 2 ≤ (Real.sqrt ε / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu_quarter 2
      _ = ε / 16 := by rw [div_pow, Real.sq_sqrt hε0.le]; norm_num
  obtain ⟨hK_lo_raw, hK_hi⟩ := gaussianKernelDistSq_smul_zero_bounds hσ hu_le1
  have hK_lo : (1 - ε / 32) * ‖u‖ ^ 2 ≤ gaussianKernelDistSq σ (σ • u) 0 := by
    refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖u‖)).trans hK_lo_raw
    linarith
  have hθ_abs (i : Fin m) : |⟪ω i, σ • u⟫_ℝ| ≤ Real.sqrt ε / 2 := by
    have h1 : |⟪ω i, σ • u⟫_ℝ| = |⟪σ • ω i, u⟫_ℝ| := by
      rw [real_inner_smul_left, real_inner_smul_right]
    rw [h1]
    have hnorm_i : ‖σ • ω i‖ ≤ M₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
      exact (mul_le_mul_of_nonneg_left (hω i) hσ.le).trans_eq (mul_div_cancel₀ _ hσ.ne')
    calc |⟪σ • ω i, u⟫_ℝ| ≤ ‖σ • ω i‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ ≤ M₀ * (Real.sqrt ε / (2 * M₀)) :=
          mul_le_mul hnorm_i hu (norm_nonneg _) (by positivity)
      _ = Real.sqrt ε / 2 := by
          have hM_ne : M₀ ≠ 0 := by linarith
          field_simp
  have hR_hi : ‖rffMap m ω (σ • u) - rffMap m ω 0‖ ^ 2 ≤ Q := by
    rw [norm_sq_rffMap_sub]
    dsimp [Q]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    rw [sub_zero]
    exact two_mul_one_sub_cos_le_sq_ms _
  have hR_lo : (1 - ε / 32) * Q ≤ ‖rffMap m ω (σ • u) - rffMap m ω 0‖ ^ 2 := by
    rw [norm_sq_rffMap_sub]
    dsimp [Q]
    rw [← mul_assoc, mul_comm (1 - ε / 32), mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    rw [sub_zero]
    have habs1 : |⟪ω i, σ • u⟫_ℝ| ≤ 1 := by
      have hsq1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1.le
      linarith [hθ_abs i]
    have hθ2 : ⟪ω i, σ • u⟫_ℝ ^ 2 ≤ ε / 4 := by
      rw [← sq_abs]
      calc |⟪ω i, σ • u⟫_ℝ| ^ 2 ≤ (Real.sqrt ε / 2) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hθ_abs i) 2
        _ = ε / 4 := by rw [div_pow, Real.sq_sqrt hε0.le]; norm_num
    have hcos_ge := two_mul_one_sub_cos_ge_of_abs_le_one habs1
    have hθ4 : ⟪ω i, σ • u⟫_ℝ ^ 4 / 8 ≤ (ε / 32) * ⟪ω i, σ • u⟫_ℝ ^ 2 := by
      nlinarith [sq_nonneg ⟪ω i, σ • u⟫_ℝ]
    linarith
  refine ⟨?_, ?_⟩
  · have h1 : (1 - ε) * gaussianKernelDistSq σ (σ • u) 0 ≤ (1 - ε) * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hK_hi (by linarith)
    have h2 : (1 - ε) * ‖u‖ ^ 2 ≤ (1 - ε / 32) * ((1 - ε / 8) * ‖u‖ ^ 2) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖u‖)
      nlinarith
    have h3 : (1 - ε / 32) * ((1 - ε / 8) * ‖u‖ ^ 2) ≤ (1 - ε / 32) * Q :=
      mul_le_mul_of_nonneg_left hQ_lo (by linarith)
    linarith
  · have h1 : (1 + ε / 8) * ‖u‖ ^ 2 ≤ (1 + ε) * ((1 - ε / 32) * ‖u‖ ^ 2) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖u‖)
      nlinarith
    have h2 : (1 + ε) * ((1 - ε / 32) * ‖u‖ ^ 2) ≤
        (1 + ε) * gaussianKernelDistSq σ (σ • u) 0 :=
      mul_le_mul_of_nonneg_left hK_lo (by linarith)
    linarith

private lemma rffMap_shell_diff_distortion {D m : ℕ} (hm : 0 < m)
    {σ ε M₀ α : ℝ} (hσ : 0 < σ) (hε0 : 0 < ε) (hε1 : ε < 1) (hM₀ : 2 ≤ M₀)
    (hα0 : 0 < α) (hα_hi : 2 * α ≤ 1)
    {ω : Fin m → EuclideanSpace ℝ (Fin D)} (hω : ∀ i : Fin m, ‖ω i‖ ≤ M₀ / σ)
    {S : Finset (EuclideanSpace ℝ (Fin D))}
    (hS : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) (2 * α),
      ∃ y ∈ S, ‖x - y‖ ≤ ε * α / (32 * M₀ ^ 2))
    (hnet : ∀ v ∈ S,
      (1 - ε / 4) * gaussianKernelDistSq σ (σ • v) 0 ≤ ‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2 ∧
      ‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2 ≤ (1 + ε / 4) * gaussianKernelDistSq σ (σ • v) 0)
    {u : EuclideanSpace ℝ (Fin D)} (hu_lo : α ≤ ‖u‖) (hu_hi : ‖u‖ ≤ 2 * α) :
    (1 - ε) * gaussianKernelDistSq σ (σ • u) 0 ≤ ‖rffMap m ω (σ • u) - rffMap m ω 0‖ ^ 2 ∧
    ‖rffMap m ω (σ • u) - rffMap m ω 0‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ (σ • u) 0 := by
  have hu_mem : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) (2 * α) := by
    simpa [Metric.mem_closedBall] using hu_hi
  obtain ⟨v, hv_S, huv⟩ := hS u hu_mem
  let η : ℝ := ε * α / (32 * M₀ ^ 2)
  have hη_le_α : η ≤ α := by
    dsimp [η]
    rw [div_le_iff₀ (by positivity)]
    have hM2 : 4 ≤ M₀ ^ 2 := by nlinarith
    nlinarith
  have hv_norm : ‖v‖ ≤ 3 * α := by
    have hv_eq : v = u - (u - v) := by abel
    rw [hv_eq]
    have h1 := norm_sub_le u (u - v)
    linarith
  have hsum_uv : ‖u‖ + ‖v‖ ≤ 5 * α := by linarith
  obtain ⟨hlip_R, hlip_K⟩ := abs_diff_rff_and_kernel_smul_le hm hσ (by linarith) hω u v
  have hR_diff : |‖rffMap m ω (σ • u) - rffMap m ω 0‖ ^ 2 -
      ‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2| ≤ 5 * M₀ ^ 2 * α * η := by
    refine hlip_R.trans ?_
    have hp : (‖u‖ + ‖v‖) * ‖u - v‖ ≤ (5 * α) * η :=
      mul_le_mul hsum_uv huv (norm_nonneg _) (by positivity)
    calc M₀ ^ 2 * (‖u‖ + ‖v‖) * ‖u - v‖
        = M₀ ^ 2 * ((‖u‖ + ‖v‖) * ‖u - v‖) := by ring
      _ ≤ M₀ ^ 2 * ((5 * α) * η) := mul_le_mul_of_nonneg_left hp (sq_nonneg M₀)
      _ = 5 * M₀ ^ 2 * α * η := by ring
  have hK_diff : |gaussianKernelDistSq σ (σ • u) 0 - gaussianKernelDistSq σ (σ • v) 0| ≤
      5 * α * η :=
    hlip_K.trans (mul_le_mul hsum_uv huv (norm_nonneg _) (by positivity))
  have hnet_abs : |‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2 - gaussianKernelDistSq σ (σ • v) 0| ≤
      (ε / 4) * gaussianKernelDistSq σ (σ • v) 0 := by
    obtain ⟨h1, h2⟩ := hnet v hv_S
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hKv_le : gaussianKernelDistSq σ (σ • v) 0 ≤ gaussianKernelDistSq σ (σ • u) 0 + 5 * α * η :=
    by linarith [(abs_le.mp hK_diff).1]
  have hKu_ge : (5 / 8 : ℝ) * α ^ 2 ≤ gaussianKernelDistSq σ (σ • u) 0 := by
    have hu_le1 : ‖u‖ ≤ 1 := hu_hi.trans hα_hi
    obtain ⟨hK_lo_raw, _⟩ := gaussianKernelDistSq_smul_zero_bounds hσ hu_le1
    have h58 : (5 / 8 : ℝ) * ‖u‖ ^ 2 ≤ (1 - (3 / 8 : ℝ) * ‖u‖ ^ 2) * ‖u‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖u‖)
      have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
      linarith
    have hα2 : α ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ hα0.le hu_lo 2
    exact ((mul_le_mul_of_nonneg_left hα2 (by norm_num)).trans h58).trans hK_lo_raw
  have h12 : (5 * M₀ ^ 2 + (5 / 4 : ℝ) * ε + 5) * α * η ≤ (3 / 8 : ℝ) * ε * α ^ 2 := by
    have hM2 : 4 ≤ M₀ ^ 2 := by nlinarith
    have hcoef : 5 * M₀ ^ 2 + (5 / 4 : ℝ) * ε + 5 ≤ 12 * M₀ ^ 2 := by linarith
    have hαη_nonneg : 0 ≤ α * η := by dsimp [η]; positivity
    calc (5 * M₀ ^ 2 + (5 / 4 : ℝ) * ε + 5) * α * η
        = (5 * M₀ ^ 2 + (5 / 4 : ℝ) * ε + 5) * (α * η) := by ring
      _ ≤ (12 * M₀ ^ 2) * (α * η) := mul_le_mul_of_nonneg_right hcoef hαη_nonneg
      _ = (3 / 8 : ℝ) * ε * α ^ 2 := by
          dsimp [η]
          have hM_ne : M₀ ≠ 0 := by linarith
          field_simp
          ring
  have habs_total : |‖rffMap m ω (σ • u) - rffMap m ω 0‖ ^ 2 - gaussianKernelDistSq σ (σ • u) 0| ≤
      ε * gaussianKernelDistSq σ (σ • u) 0 := by
    have htri : |‖rffMap m ω (σ • u) - rffMap m ω 0‖ ^ 2 - gaussianKernelDistSq σ (σ • u) 0| ≤
        |‖rffMap m ω (σ • u) - rffMap m ω 0‖ ^ 2 - ‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2| +
        |‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2 - gaussianKernelDistSq σ (σ • v) 0| +
        |gaussianKernelDistSq σ (σ • v) 0 - gaussianKernelDistSq σ (σ • u) 0| := by
      have heq : ‖rffMap m ω (σ • u) - rffMap m ω 0‖ ^ 2 - gaussianKernelDistSq σ (σ • u) 0 =
          (‖rffMap m ω (σ • u) - rffMap m ω 0‖ ^ 2 - ‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2) +
          (‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2 - gaussianKernelDistSq σ (σ • v) 0) +
          (gaussianKernelDistSq σ (σ • v) 0 - gaussianKernelDistSq σ (σ • u) 0) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_sub_comm (gaussianKernelDistSq σ (σ • v) 0)] at htri
    have hnet_hi : (ε / 4) * gaussianKernelDistSq σ (σ • v) 0 ≤
        (ε / 4) * (gaussianKernelDistSq σ (σ • u) 0 + 5 * α * η) :=
      mul_le_mul_of_nonneg_left hKv_le (by positivity)
    have hKu_pos_term : (3 / 8 : ℝ) * ε * α ^ 2 ≤
        (3 / 5 : ℝ) * (ε * gaussianKernelDistSq σ (σ • u) 0) := by
      have hmul := mul_le_mul_of_nonneg_left hKu_ge hε0.le
      linarith
    have hKu_nonneg : 0 ≤ gaussianKernelDistSq σ (σ • u) 0 := gaussianKernelDistSq_nonneg _ _ _
    nlinarith
  rcases abs_le.mp habs_total with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith⟩

private lemma rffMap_far_diff_distortion {D m : ℕ} (hm : 0 < m)
    {σ r ε M₀ : ℝ} (hσ : 0 < σ) (hε0 : 0 < ε) (hM₀ : 2 ≤ M₀)
    {ω : Fin m → EuclideanSpace ℝ (Fin D)} (hω : ∀ i : Fin m, ‖ω i‖ ≤ M₀ / σ)
    {N_far : Finset (EuclideanSpace ℝ (Fin D))}
    (hN : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) r,
      ∃ y ∈ N_far, ‖x - y‖ ≤ ε / (24 * (M₀ + 1)))
    (hnet : ∀ v ∈ N_far,
      |‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2 - gaussianKernelDistSq σ (σ • v) 0| ≤ ε / 3)
    {u : EuclideanSpace ℝ (Fin D)} (hu_lo : 1 ≤ ‖u‖) (hu_hi : ‖u‖ ≤ r) :
    (1 - ε) * gaussianKernelDistSq σ (σ • u) 0 ≤ ‖rffMap m ω (σ • u) - rffMap m ω 0‖ ^ 2 ∧
    ‖rffMap m ω (σ • u) - rffMap m ω 0‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ (σ • u) 0 := by
  have hu_mem : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) r := by
    simpa [Metric.mem_closedBall] using hu_hi
  obtain ⟨v, hv_N, huv⟩ := hN u hu_mem
  let η : ℝ := ε / (24 * (M₀ + 1))
  have hlip_R : |‖rffMap m ω (σ • u) - rffMap m ω 0‖ ^ 2 -
      ‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2| ≤ 4 * M₀ * η := by
    have h1 := abs_norm_sq_rffMap_sub_le hm (div_nonneg (by linarith) hσ.le) hω (σ • u) (σ • v) 0 0
    rw [sub_self, norm_zero, add_zero, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hσ] at h1
    have hcancel : 4 * (M₀ / σ) * (σ * ‖u - v‖) = 4 * M₀ * ‖u - v‖ := by field_simp
    rw [hcancel] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left huv (by positivity))
  have hlip_K : |gaussianKernelDistSq σ (σ • u) 0 - gaussianKernelDistSq σ (σ • v) 0| ≤ 4 * η := by
    have h1 := abs_gaussianKernelDistSq_sub_le hσ (σ • u) (σ • v) 0 0
    rw [sub_self, norm_zero, add_zero, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hσ] at h1
    have hcancel : 4 * (σ * ‖u - v‖) / σ = 4 * ‖u - v‖ := by field_simp
    rw [hcancel] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left huv (by norm_num))
  have htri : |‖rffMap m ω (σ • u) - rffMap m ω 0‖ ^ 2 - gaussianKernelDistSq σ (σ • u) 0| ≤
      ε / 2 := by
    have htri3 : |‖rffMap m ω (σ • u) - rffMap m ω 0‖ ^ 2 - gaussianKernelDistSq σ (σ • u) 0| ≤
        |‖rffMap m ω (σ • u) - rffMap m ω 0‖ ^ 2 - ‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2| +
        |‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2 - gaussianKernelDistSq σ (σ • v) 0| +
        |gaussianKernelDistSq σ (σ • v) 0 - gaussianKernelDistSq σ (σ • u) 0| := by
      have heq : ‖rffMap m ω (σ • u) - rffMap m ω 0‖ ^ 2 - gaussianKernelDistSq σ (σ • u) 0 =
          (‖rffMap m ω (σ • u) - rffMap m ω 0‖ ^ 2 - ‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2) +
          (‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2 - gaussianKernelDistSq σ (σ • v) 0) +
          (gaussianKernelDistSq σ (σ • v) 0 - gaussianKernelDistSq σ (σ • u) 0) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_sub_comm (gaussianKernelDistSq σ (σ • v) 0)] at htri3
    have hη_cancel : (4 * M₀ + 4) * η = ε / 6 := by
      dsimp [η]
      have hM1_ne : M₀ + 1 ≠ 0 := by linarith
      field_simp
      ring
    linarith [hnet v hv_N]
  have hKu_ge := gaussianKernelDistSq_smul_zero_ge_two_thirds hσ hu_lo
  have habs : |‖rffMap m ω (σ • u) - rffMap m ω 0‖ ^ 2 - gaussianKernelDistSq σ (σ • u) 0| ≤
      ε * gaussianKernelDistSq σ (σ • u) 0 :=
    htri.trans (by nlinarith)
  rcases abs_le.mp habs with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith⟩

private lemma exp_tail_le_quarter {m : ℕ} {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ)
    (N C : ℝ) (hN_pos : 0 < N) (hC_pos : 0 < C)
    (hlog : C * Real.log (8 * N / δ) / ε ^ 2 ≤ (m : ℝ)) :
    2 * N * Real.exp (-(m : ℝ) * ε ^ 2 / C) ≤ δ / 4 := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have h1 : Real.log (8 * N / δ) ≤ (m : ℝ) * ε ^ 2 / C := by
    have hm1 := (div_le_iff₀ hε2).mp hlog
    exact (le_div_iff₀ hC_pos).mpr (by linarith)
  have hexp : Real.exp (-(m : ℝ) * ε ^ 2 / C) ≤ δ / (8 * N) := by
    have hneg : -(m : ℝ) * ε ^ 2 / C ≤ -Real.log (8 * N / δ) := by
      rw [neg_mul, neg_div]
      linarith
    calc Real.exp (-(m : ℝ) * ε ^ 2 / C)
        ≤ Real.exp (-Real.log (8 * N / δ)) := Real.exp_le_exp.mpr hneg
      _ = δ / (8 * N) := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  calc 2 * N * Real.exp (-(m : ℝ) * ε ^ 2 / C)
      ≤ 2 * N * (δ / (8 * N)) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = δ / 4 := by field_simp; ring

private lemma norm_cutoff_bounds {D m : ℕ} (hD : 0 < D) (hm : 0 < m)
    {r ε δ A m₀ c : ℝ} (hr : 0 < r) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hA_def : A = 16 * (D : ℝ) * (r + 1) / (ε * δ)) (hA_ge16 : 16 ≤ A)
    (hm₀_def : m₀ = 1048576 * (D : ℝ) * Real.log A / ε ^ 2) (hm₀_ge : 2097152 ≤ m₀)
    (hc_ge1 : 1 ≤ c) (hm_eq : (m : ℝ) = m₀ * c) :
    let M₀ : ℝ := Real.sqrt (2 * (D : ℝ) * Real.log (8 * (D : ℝ) * (m : ℝ) / δ)) + 2
    2 ≤ M₀ ∧ M₀ ≤ 6 * A * c ∧
    4 * (D : ℝ) * (m : ℝ) * Real.exp (-M₀ ^ 2 / (2 * (D : ℝ))) ≤ δ / 2 := by
  intro M₀
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hed_lt1 : ε * δ < 1 := by nlinarith only [hε0, hε1, hδ0, hδ1]
  have hD_le_A : (D : ℝ) ≤ A := by
    rw [hA_def, le_div_iff₀ (by positivity)]
    nlinarith only [hD_ge1, hr, hε0, hδ0, hed_lt1]
  have hlogA_le_A : Real.log A ≤ A :=
    (Real.log_le_sub_one_of_pos (by linarith only [hA_ge16])).trans (by linarith only [hA_ge16])
  have hlogc_le : Real.log c ≤ c :=
    (Real.log_le_sub_one_of_pos (by linarith only [hc_ge1])).trans (by linarith only [hc_ge1])
  have h8Dm_le : 8 * (D : ℝ) * (m : ℝ) / δ ≤ A ^ 11 * c := by
    have h8M : (8388608 : ℝ) ≤ A ^ 6 :=
      (by norm_num : (8388608 : ℝ) ≤ 16 ^ 6).trans (pow_le_pow_left₀ (by norm_num) hA_ge16 6)
    have hD2 : (D : ℝ) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by positivity) hD_le_A 2
    have hinv_ed : 1 / (ε ^ 2 * δ) ≤ A ^ 2 := by
      have h1 : 1 / (ε * δ) ≤ A := by
        rw [hA_def]
        exact div_le_div_of_nonneg_right (by nlinarith only [hD_ge1, hr]) (by positivity)
      calc 1 / (ε ^ 2 * δ) ≤ (1 / (ε * δ)) ^ 2 := by
            rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith only [hε0, hδ0, hδ1]
        _ ≤ A ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have hprod : 8 * (D : ℝ) * m₀ / δ ≤ A ^ 11 := by
      calc 8 * (D : ℝ) * m₀ / δ
          = (8388608 * (D : ℝ) ^ 2 * Real.log A) * (1 / (ε ^ 2 * δ)) := by rw [hm₀_def]; ring
        _ ≤ (A ^ 6 * A ^ 2 * A) * A ^ 2 :=
            mul_le_mul (mul_le_mul (mul_le_mul h8M hD2 (by positivity) (by positivity))
              hlogA_le_A (Real.log_nonneg (by linarith only [hA_ge16])) (by positivity))
              hinv_ed (by positivity) (by positivity)
        _ = A ^ 11 := by ring
    calc 8 * (D : ℝ) * (m : ℝ) / δ = (8 * (D : ℝ) * m₀ / δ) * c := by rw [hm_eq]; ring
      _ ≤ A ^ 11 * c := mul_le_mul_of_nonneg_right hprod (by linarith only [hc_ge1])
  have hm_ge_m₀ : m₀ ≤ (m : ℝ) := by rw [hm_eq]; nlinarith only [hm₀_ge, hc_ge1]
  have hlog_8Dm_pos : 0 < Real.log (8 * (D : ℝ) * (m : ℝ) / δ) := by
    refine Real.log_pos ?_; rw [lt_div_iff₀ hδ0]
    nlinarith only [hD_ge1, hm_ge_m₀, hm₀_ge, hδ0, hδ1]
  let M₁ : ℝ := Real.sqrt (2 * (D : ℝ) * Real.log (8 * (D : ℝ) * (m : ℝ) / δ))
  have hM₁_nonneg : 0 ≤ M₁ := Real.sqrt_nonneg _
  have hM₀_ge2 : 2 ≤ M₀ := by dsimp [M₀, M₁]; linarith only [hM₁_nonneg]
  have htail_norm : 4 * (D : ℝ) * (m : ℝ) * Real.exp (-M₀ ^ 2 / (2 * (D : ℝ))) ≤ δ / 2 := by
    have hM₁_le : M₁ ^ 2 ≤ M₀ ^ 2 := by dsimp [M₀, M₁]; nlinarith only [hM₁_nonneg]
    have hM₁_sq : M₁ ^ 2 = 2 * (D : ℝ) * Real.log (8 * (D : ℝ) * (m : ℝ) / δ) :=
      Real.sq_sqrt (by positivity)
    have hexp_le : Real.exp (-M₀ ^ 2 / (2 * (D : ℝ))) ≤ δ / (8 * (D : ℝ) * (m : ℝ)) := by
      have harg : -M₀ ^ 2 / (2 * (D : ℝ)) ≤ -Real.log (8 * (D : ℝ) * (m : ℝ) / δ) := by
        have hdiv := div_le_div_of_nonneg_right hM₁_le (by positivity : (0 : ℝ) ≤ 2 * (D : ℝ))
        have heq : M₁ ^ 2 / (2 * (D : ℝ)) = Real.log (8 * (D : ℝ) * (m : ℝ) / δ) := by
          rw [hM₁_sq]; field_simp
        rw [neg_div]; linarith
      calc Real.exp (-M₀ ^ 2 / (2 * (D : ℝ)))
          ≤ Real.exp (-Real.log (8 * (D : ℝ) * (m : ℝ) / δ)) := Real.exp_le_exp.mpr harg
        _ = δ / (8 * (D : ℝ) * (m : ℝ)) := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    calc 4 * (D : ℝ) * (m : ℝ) * Real.exp (-M₀ ^ 2 / (2 * (D : ℝ)))
        ≤ 4 * (D : ℝ) * (m : ℝ) * (δ / (8 * (D : ℝ) * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = δ / 2 := by
          have hne : (D : ℝ) * (m : ℝ) ≠ 0 := by positivity
          field_simp; ring
  have hM₀_le : M₀ ≤ 6 * A * c := by
    have hlog_le : Real.log (8 * (D : ℝ) * (m : ℝ) / δ) ≤ 11 * A + c := by
      calc Real.log (8 * (D : ℝ) * (m : ℝ) / δ)
          ≤ Real.log (A ^ 11 * c) := Real.log_le_log (by positivity) h8Dm_le
        _ = 11 * Real.log A + Real.log c := by
            rw [Real.log_mul (by positivity) (by linarith only [hc_ge1]), Real.log_pow]
            push_cast; ring
        _ ≤ 11 * A + c := by linarith only [hlogA_le_A, hlogc_le]
    have hM₁_sq : 2 * (D : ℝ) * Real.log (8 * (D : ℝ) * (m : ℝ) / δ) ≤ (5 * A * c) ^ 2 := by
      have h1 : A ≤ A ^ 2 := by nlinarith only [hA_ge16]
      have h2 : c ≤ c ^ 2 := by nlinarith only [hc_ge1]
      have hp : A * c ≤ A ^ 2 * c ^ 2 := mul_le_mul h1 h2 (by linarith) (by positivity)
      have hc2 : 1 ≤ c ^ 2 := by nlinarith only [hc_ge1]
      calc 2 * (D : ℝ) * Real.log (8 * (D : ℝ) * (m : ℝ) / δ)
          ≤ 2 * A * (11 * A + c) := mul_le_mul (by linarith) hlog_le (by positivity) (by positivity)
        _ = 22 * A ^ 2 + 2 * A * c := by ring
        _ ≤ 22 * A ^ 2 * c ^ 2 + 2 * A ^ 2 * c ^ 2 := by
            nlinarith only [hc2, hp, show 0 ≤ A ^ 2 by positivity]
        _ ≤ (5 * A * c) ^ 2 := by nlinarith only [show 0 ≤ A ^ 2 * c ^ 2 by positivity]
    have hM₁_le5 : M₁ ≤ 5 * A * c := Real.sqrt_le_iff.mpr ⟨by positivity, hM₁_sq⟩
    dsimp [M₀, M₁]; nlinarith only [hM₁_le5, hA_ge16, hc_ge1]
  exact ⟨hM₀_ge2, hM₀_le, htail_norm⟩

private lemma shell_and_far_tail_bounds {D m : ℕ} (hD : 0 < D)
    {r ε δ A m₀ c M₀ : ℝ} (hr : 0 < r) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hA_def : A = 16 * (D : ℝ) * (r + 1) / (ε * δ)) (hA_ge16 : 16 ≤ A) (hlogA_ge2 : 2 ≤ Real.log A)
    (hm₀_def : m₀ = 1048576 * (D : ℝ) * Real.log A / ε ^ 2) (hm₀_ge : 2097152 ≤ m₀)
    (hc_ge1 : 1 ≤ c) (hm_eq : (m : ℝ) = m₀ * c) (hM₀_pos : 0 < M₀) (hM₀_le : M₀ ≤ 6 * A * c) :
    let L : ℕ := ⌈2 * M₀ / Real.sqrt ε⌉₊ + 1
    let K_shell : ℕ := ⌈128 * Real.sqrt (D : ℝ) * M₀ ^ 2 / ε⌉₊ + 1
    let K_far : ℕ := ⌈48 * r * Real.sqrt (D : ℝ) * (M₀ + 1) / ε⌉₊ + 1
    2 * (L : ℝ) * (K_shell ^ D : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 18432) ≤ δ / 4 ∧
    2 * (K_far ^ D : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 72) ≤ δ / 4 := by
  intro L K_shell K_far
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hlogc_sub : Real.log c ≤ c - 1 := Real.log_le_sub_one_of_pos (by linarith only [hc_ge1])
  have hsqrtD_le_A : Real.sqrt (D : ℝ) ≤ A := by
    have hed_lt1 : ε * δ < 1 := by nlinarith only [hε0, hε1, hδ0, hδ1]
    have hD_le_A : (D : ℝ) ≤ A := by
      rw [hA_def, le_div_iff₀ (by positivity)]
      nlinarith only [hD_ge1, hr, hε0, hδ0, hed_lt1]
    have hsq : Real.sqrt (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; nlinarith only [hD_ge1]
    have h1 : Real.sqrt (D : ℝ) ≤ (D : ℝ) := by
      nlinarith only [hsq, Real.sqrt_nonneg (D : ℝ), hD_ge1]
    linarith only [h1, hD_le_A]
  have h8_div_δ : 8 / δ ≤ A := by
    rw [hA_def, div_le_div_iff₀ hδ0 (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right
      (show 8 * ε ≤ 16 * (D : ℝ) * (r + 1) by nlinarith only [hD_ge1, hr, hε0, hε1]) hδ0.le
    linarith only [hmul]
  have hinv_ε : 1 / ε ≤ A := by
    rw [hA_def, div_le_div_iff₀ hε0 (by positivity)]
    have h1 : 1 * (ε * δ) ≤ ε := by nlinarith only [hε0, hδ1]
    have h2 : ε ≤ 16 * (D : ℝ) * (r + 1) * ε :=
      (one_mul ε).symm.le.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hD_ge1, hr]) hε0.le)
    linarith only [h1, h2]
  have htail_shell : 2 * (L : ℝ) * (K_shell ^ D : ℝ) *
      Real.exp (-(m : ℝ) * ε ^ 2 / 18432) ≤ δ / 4 := by
    have hL_pos : 0 < (L : ℝ) := by dsimp [L]; positivity
    have hKs_pos : 0 < (K_shell : ℝ) := by dsimp [K_shell]; positivity
    have hinv_sqrtε : 1 / Real.sqrt ε ≤ A := by
      have hsq_ge : ε ≤ Real.sqrt ε := by
        have h1 : ε ^ 2 ≤ Real.sqrt ε ^ 2 := by rw [Real.sq_sqrt hε0.le]; nlinarith
        nlinarith [Real.sqrt_nonneg ε]
      exact (div_le_div_of_nonneg_left zero_le_one hε0 hsq_ge).trans hinv_ε
    have hL_le : (L : ℝ) ≤ A ^ 3 * c := by
      have hc1 : (L : ℝ) ≤ 2 * M₀ * (1 / Real.sqrt ε) + 2 := by
        dsimp [L]; push_cast
        have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * M₀ / Real.sqrt ε)
        linarith [show 2 * M₀ / Real.sqrt ε = 2 * M₀ * (1 / Real.sqrt ε) by ring]
      have hp : M₀ * (1 / Real.sqrt ε) ≤ (6 * A * c) * A :=
        mul_le_mul hM₀_le hinv_sqrtε (by positivity) (by positivity)
      have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ (by linarith only [hA_ge16])
      have h2_le : (2 : ℝ) ≤ 2 * A ^ 2 * c := by nlinarith only [hA2, hc_ge1]
      calc (L : ℝ) ≤ 2 * (6 * A * c * A) + 2 * A ^ 2 * c := by linarith only [hc1, hp, h2_le]
        _ = 14 * (A ^ 2 * c) := by ring
        _ ≤ A * (A ^ 2 * c) :=
            mul_le_mul_of_nonneg_right (by linarith only [hA_ge16]) (by positivity)
        _ = A ^ 3 * c := by ring
    have hKs_le : (K_shell : ℝ) ≤ A ^ 8 * c ^ 2 := by
      have hc1 : (K_shell : ℝ) ≤ 128 * Real.sqrt (D : ℝ) * M₀ ^ 2 * (1 / ε) + 2 := by
        dsimp [K_shell]; push_cast
        have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 128 * Real.sqrt (D : ℝ) * M₀ ^ 2 / ε)
        linarith [show 128 * Real.sqrt (D : ℝ) * M₀ ^ 2 / ε =
          128 * Real.sqrt (D : ℝ) * M₀ ^ 2 * (1 / ε) by ring]
      have hM2 : M₀ ^ 2 ≤ 36 * A ^ 2 * c ^ 2 := by
        have hp := pow_le_pow_left₀ hM₀_pos.le hM₀_le 2
        linarith [show (6 * A * c) ^ 2 = 36 * A ^ 2 * c ^ 2 by ring]
      have hp2 : Real.sqrt (D : ℝ) * M₀ ^ 2 * (1 / ε) ≤ A * (36 * A ^ 2 * c ^ 2) * A :=
        mul_le_mul (mul_le_mul hsqrtD_le_A hM2 (sq_nonneg M₀) (by positivity))
          hinv_ε (by positivity) (by positivity)
      have hA4 : (4610 : ℝ) ≤ A ^ 4 :=
        (by norm_num : (4610 : ℝ) ≤ 16 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hA_ge16 4)
      have h2_le : (2 : ℝ) ≤ 2 * A ^ 4 * c ^ 2 := by
        have hc2 : 1 ≤ c ^ 2 := by nlinarith only [hc_ge1]
        nlinarith only [hA4, hc2]
      calc (K_shell : ℝ) ≤ 128 * (A * (36 * A ^ 2 * c ^ 2) * A) + 2 * A ^ 4 * c ^ 2 := by
            linarith only [hc1, hp2, h2_le]
        _ = 4610 * (A ^ 4 * c ^ 2) := by ring
        _ ≤ A ^ 4 * (A ^ 4 * c ^ 2) := mul_le_mul_of_nonneg_right hA4 (by positivity)
        _ = A ^ 8 * c ^ 2 := by ring
    have hprod_arg : 8 * ((L : ℝ) * (K_shell ^ D : ℝ)) / δ ≤ A ^ (12 * D) * c ^ (3 * D) := by
      have hpow : (K_shell ^ D : ℝ) ≤ A ^ (8 * D) * c ^ (2 * D) :=
        (pow_le_pow_left₀ hKs_pos.le hKs_le D).trans_eq (by rw [mul_pow, ← pow_mul, ← pow_mul])
      calc 8 * ((L : ℝ) * (K_shell ^ D : ℝ)) / δ
          = (8 / δ) * (L : ℝ) * (K_shell ^ D : ℝ) := by ring
        _ ≤ (A * (A ^ 3 * c)) * (A ^ (8 * D) * c ^ (2 * D)) :=
            mul_le_mul (mul_le_mul h8_div_δ hL_le hL_pos.le (by positivity)) hpow
              (by positivity) (by positivity)
        _ = A ^ (8 * D + 4) * c ^ (2 * D + 1) := by
            have hA_eq : A * A ^ 3 * A ^ (8 * D) = A ^ (8 * D + 4) := by
              rw [← pow_succ', ← pow_add]; ring_nf
            have hc_eq : c * c ^ (2 * D) = c ^ (2 * D + 1) := (pow_succ' c (2 * D)).symm
            calc (A * (A ^ 3 * c)) * (A ^ (8 * D) * c ^ (2 * D))
                = (A * A ^ 3 * A ^ (8 * D)) * (c * c ^ (2 * D)) := by ring
              _ = A ^ (8 * D + 4) * c ^ (2 * D + 1) := by rw [hA_eq, hc_eq]
        _ ≤ A ^ (12 * D) * c ^ (3 * D) :=
            mul_le_mul (pow_le_pow_right₀ (by linarith only [hA_ge16]) (by omega))
              (pow_le_pow_right₀ hc_ge1 (by omega)) (by positivity) (by positivity)
    have hlog : Real.log (8 * ((L : ℝ) * (K_shell ^ D : ℝ)) / δ) ≤
        12 * (D : ℝ) * Real.log A + 3 * (D : ℝ) * Real.log c := by
      calc Real.log (8 * ((L : ℝ) * (K_shell ^ D : ℝ)) / δ)
          ≤ Real.log (A ^ (12 * D) * c ^ (3 * D)) := Real.log_le_log (by positivity) hprod_arg
        _ = 12 * (D : ℝ) * Real.log A + 3 * (D : ℝ) * Real.log c := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
            push_cast; ring
    have h1 : 221184 * (D : ℝ) * Real.log A / ε ^ 2 ≤ m₀ := by
      rw [hm₀_def]
      exact div_le_div_of_nonneg_right (by nlinarith only [hD_ge1, hlogA_ge2]) (sq_nonneg ε)
    have h2 : 55296 * (D : ℝ) / ε ^ 2 ≤ m₀ := by
      rw [hm₀_def]
      exact div_le_div_of_nonneg_right (by nlinarith only [hD_ge1, hlogA_ge2]) (sq_nonneg ε)
    have hm_log : 18432 * Real.log (8 * ((L : ℝ) * (K_shell ^ D : ℝ)) / δ) / ε ^ 2 ≤ (m : ℝ) := by
      calc 18432 * Real.log (8 * ((L : ℝ) * (K_shell ^ D : ℝ)) / δ) / ε ^ 2
          ≤ 18432 * (12 * (D : ℝ) * Real.log A + 3 * (D : ℝ) * Real.log c) / ε ^ 2 :=
            div_le_div_of_nonneg_right (by linarith only [hlog]) (sq_nonneg ε)
        _ = 221184 * (D : ℝ) * Real.log A / ε ^ 2 +
              (55296 * (D : ℝ) / ε ^ 2) * Real.log c := by ring
        _ ≤ m₀ + m₀ * (c - 1) :=
            add_le_add h1 (mul_le_mul h2 hlogc_sub (Real.log_nonneg hc_ge1)
              (by linarith only [hm₀_ge]))
        _ = (m : ℝ) := by linarith only [hm_eq]
    have h_exp := exp_tail_le_quarter hε0 hδ0 ((L : ℝ) * (K_shell ^ D : ℝ)) 18432
      (by positivity) (by norm_num) hm_log
    linarith [show 2 * ((L : ℝ) * (K_shell ^ D : ℝ)) * Real.exp (-(m : ℝ) * ε ^ 2 / 18432) =
      2 * (L : ℝ) * (K_shell ^ D : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 18432) by ring]
  have htail_far : 2 * (K_far ^ D : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 72) ≤ δ / 4 := by
    have hKf_pos : 0 < (K_far : ℝ) := by dsimp [K_far]; positivity
    have hr_ε : r / ε ≤ A := by
      rw [hA_def, div_le_div_iff₀ hε0 (by positivity)]
      have h1 : r * (ε * δ) ≤ r * ε := by
        calc r * (ε * δ) = (r * ε) * δ := (mul_assoc r ε δ).symm
          _ ≤ (r * ε) * 1 := mul_le_mul_of_nonneg_left hδ1.le (by positivity)
          _ = r * ε := mul_one _
      have h2 : r * ε ≤ 16 * (D : ℝ) * (r + 1) * ε :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hD_ge1, hr]) hε0.le
      linarith only [h1, h2]
    have hKf_le : (K_far : ℝ) ≤ A ^ 6 * c := by
      have hc1 : (K_far : ℝ) ≤ 48 * (r / ε) * Real.sqrt (D : ℝ) * (M₀ + 1) + 2 := by
        dsimp [K_far]; push_cast
        have h := Nat.ceil_lt_add_one
          (by positivity : 0 ≤ 48 * r * Real.sqrt (D : ℝ) * (M₀ + 1) / ε)
        linarith [show 48 * r * Real.sqrt (D : ℝ) * (M₀ + 1) / ε =
          48 * (r / ε) * Real.sqrt (D : ℝ) * (M₀ + 1) by ring]
      have hM1 : M₀ + 1 ≤ 7 * A * c := by nlinarith only [hM₀_le, hA_ge16, hc_ge1]
      have hp2 : (r / ε) * Real.sqrt (D : ℝ) * (M₀ + 1) ≤ A * A * (7 * A * c) :=
        mul_le_mul (mul_le_mul hr_ε hsqrtD_le_A (Real.sqrt_nonneg _) (by positivity))
          hM1 (by positivity) (by positivity)
      have hA3 : (338 : ℝ) ≤ A ^ 3 :=
        (by norm_num : (338 : ℝ) ≤ 16 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hA_ge16 3)
      have h2_le : (2 : ℝ) ≤ 2 * A ^ 3 * c := by nlinarith only [hA3, hc_ge1]
      calc (K_far : ℝ) ≤ 48 * (A * A * (7 * A * c)) + 2 * A ^ 3 * c := by
            linarith only [hc1, hp2, h2_le]
        _ = 338 * (A ^ 3 * c) := by ring
        _ ≤ A ^ 3 * (A ^ 3 * c) := mul_le_mul_of_nonneg_right hA3 (by positivity)
        _ = A ^ 6 * c := by ring
    have hprod_arg : 8 * (K_far ^ D : ℝ) / δ ≤ A ^ (7 * D) * c ^ D := by
      have hpow : (K_far ^ D : ℝ) ≤ A ^ (6 * D) * c ^ D :=
        (pow_le_pow_left₀ hKf_pos.le hKf_le D).trans_eq (by rw [mul_pow, ← pow_mul])
      calc 8 * (K_far ^ D : ℝ) / δ = (8 / δ) * (K_far ^ D : ℝ) := by ring
        _ ≤ A * (A ^ (6 * D) * c ^ D) :=
            mul_le_mul h8_div_δ hpow (by positivity) (by positivity)
        _ = A ^ (6 * D + 1) * c ^ D := by rw [← mul_assoc, ← pow_succ']
        _ ≤ A ^ (7 * D) * c ^ D :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by linarith only [hA_ge16]) (by omega)) (by positivity)
    have hlog : Real.log (8 * (K_far ^ D : ℝ) / δ) ≤
        7 * (D : ℝ) * Real.log A + (D : ℝ) * Real.log c := by
      calc Real.log (8 * (K_far ^ D : ℝ) / δ)
          ≤ Real.log (A ^ (7 * D) * c ^ D) := Real.log_le_log (by positivity) hprod_arg
        _ = 7 * (D : ℝ) * Real.log A + (D : ℝ) * Real.log c := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
            push_cast; ring
    have h1 : 504 * (D : ℝ) * Real.log A / ε ^ 2 ≤ m₀ := by
      rw [hm₀_def]
      exact div_le_div_of_nonneg_right (by nlinarith only [hD_ge1, hlogA_ge2]) (sq_nonneg ε)
    have h2 : 72 * (D : ℝ) / ε ^ 2 ≤ m₀ := by
      rw [hm₀_def]
      exact div_le_div_of_nonneg_right (by nlinarith only [hD_ge1, hlogA_ge2]) (sq_nonneg ε)
    have hm_log : 72 * Real.log (8 * (K_far ^ D : ℝ) / δ) / ε ^ 2 ≤ (m : ℝ) := by
      calc 72 * Real.log (8 * (K_far ^ D : ℝ) / δ) / ε ^ 2
          ≤ 72 * (7 * (D : ℝ) * Real.log A + (D : ℝ) * Real.log c) / ε ^ 2 :=
            div_le_div_of_nonneg_right (by linarith only [hlog]) (sq_nonneg ε)
        _ = 504 * (D : ℝ) * Real.log A / ε ^ 2 + (72 * (D : ℝ) / ε ^ 2) * Real.log c := by ring
        _ ≤ m₀ + m₀ * (c - 1) :=
            add_le_add h1 (mul_le_mul h2 hlogc_sub (Real.log_nonneg hc_ge1)
              (by linarith only [hm₀_ge]))
        _ = (m : ℝ) := by linarith only [hm_eq]
    exact exp_tail_le_quarter hε0 hδ0 (K_far ^ D : ℝ) 72 (by positivity) (by norm_num) hm_log
  exact ⟨htail_shell, htail_far⟩

private lemma rel_sample_complexity_sufficient {D m : ℕ} (hD : 0 < D)
    {r ε δ : ℝ} (hr : 0 < r) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hm_bound :
      ⌈1048576 * (D : ℝ) * Real.log (16 * (D : ℝ) * (r + 1) / (ε * δ)) / ε ^ 2⌉₊ ≤ m) :
    let M₀ : ℝ := Real.sqrt (2 * (D : ℝ) * Real.log (8 * (D : ℝ) * (m : ℝ) / δ)) + 2
    let K₁ : ℕ := ⌈16 * Real.sqrt (D : ℝ)⌉₊ + 1
    let L : ℕ := ⌈2 * M₀ / Real.sqrt ε⌉₊ + 1
    let K_shell : ℕ := ⌈128 * Real.sqrt (D : ℝ) * M₀ ^ 2 / ε⌉₊ + 1
    let K_far : ℕ := ⌈48 * r * Real.sqrt (D : ℝ) * (M₀ + 1) / ε⌉₊ + 1
    0 < m ∧ 2 ≤ M₀ ∧
    4 * (D : ℝ) * (m : ℝ) * Real.exp (-M₀ ^ 2 / (2 * (D : ℝ))) ≤ δ / 2 ∧
    2 * (K₁ ^ D : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 248832) ≤ δ / 4 ∧
    2 * (L : ℝ) * (K_shell ^ D : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 18432) ≤ δ / 4 ∧
    2 * (K_far ^ D : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 72) ≤ δ / 4 := by
  intro M₀ K₁ L K_shell K_far
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  let A : ℝ := 16 * (D : ℝ) * (r + 1) / (ε * δ)
  have hed_lt1 : ε * δ < 1 := by nlinarith only [hε0, hε1, hδ0, hδ1]
  have hA_ge16 : 16 ≤ A := by
    dsimp [A]; rw [le_div_iff₀ (by positivity)]
    nlinarith only [hD_ge1, hr, hε0, hδ0, hed_lt1]
  have hlogA_ge2 : 2 ≤ Real.log A := by
    have h2 : 1 / 2 ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h; exact h
    have h16 : 2 ≤ Real.log 16 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]
      push_cast; linarith only [h2]
    exact h16.trans (Real.log_le_log (by norm_num) hA_ge16)
  let m₀ : ℝ := 1048576 * (D : ℝ) * Real.log A / ε ^ 2
  have hm₀_ge : 2097152 ≤ m₀ := by
    have hε2 : ε ^ 2 < 1 := by nlinarith only [hε0, hε1]
    have hnum : 2097152 ≤ 1048576 * (D : ℝ) * Real.log A := by nlinarith only [hD_ge1, hlogA_ge2]
    rw [show m₀ = 1048576 * (D : ℝ) * Real.log A / ε ^ 2 from rfl,
      le_div_iff₀ (sq_pos_of_pos hε0)]
    nlinarith only [hε2, hnum]
  have hm_ge_m₀ : m₀ ≤ (m : ℝ) := (Nat.le_ceil m₀).trans (Nat.cast_le.mpr hm_bound)
  have hm_pos : 0 < m := Nat.cast_pos.mp (by linarith only [hm₀_ge, hm_ge_m₀] : (0 : ℝ) < (m : ℝ))
  let c : ℝ := (m : ℝ) / m₀
  have hc_ge1 : 1 ≤ c := (one_le_div (by linarith only [hm₀_ge])).mpr hm_ge_m₀
  have hm_eq : (m : ℝ) = m₀ * c := (mul_div_cancel₀ _ (by linarith only [hm₀_ge])).symm
  obtain ⟨hM₀_ge2, hM₀_le, htail_norm⟩ :=
    norm_cutoff_bounds hD hm_pos hr hε0 hε1 hδ0 hδ1 rfl hA_ge16 rfl hm₀_ge hc_ge1 hm_eq
  obtain ⟨htail_shell, htail_far⟩ := shell_and_far_tail_bounds hD hr hε0 hε1 hδ0 hδ1
    rfl hA_ge16 hlogA_ge2 rfl hm₀_ge hc_ge1 hm_eq (by linarith) hM₀_le
  have htail_K1 : 2 * (K₁ ^ D : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 248832) ≤ δ / 4 := by
    have hK1_pos : 0 < (K₁ : ℝ) := by dsimp [K₁]; positivity
    have h16sqrt_le_A : 16 * Real.sqrt (D : ℝ) ≤ A := by
      have h16D_le_A : 16 * (D : ℝ) ≤ A := by
        dsimp [A]; rw [le_div_iff₀ (by positivity)]
        calc 16 * (D : ℝ) * (ε * δ)
            ≤ 16 * (D : ℝ) * 1 := mul_le_mul_of_nonneg_left hed_lt1.le (by positivity)
          _ ≤ 16 * (D : ℝ) * (r + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hsq : Real.sqrt (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; nlinarith only [hD_ge1]
      have h1 : Real.sqrt (D : ℝ) ≤ (D : ℝ) := by
        nlinarith only [hsq, Real.sqrt_nonneg (D : ℝ), hD_ge1]
      exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans h16D_le_A
    have hK1_le : (K₁ : ℝ) ≤ A ^ 2 := by
      have hc1 : (K₁ : ℝ) ≤ 16 * Real.sqrt (D : ℝ) + 2 := by
        dsimp [K₁]; push_cast
        linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 16 * Real.sqrt (D : ℝ))]
      have hA2 : A + 2 ≤ A ^ 2 := by nlinarith only [hA_ge16]
      linarith
    have h8_div_δ : 8 / δ ≤ A := by
      dsimp [A]; rw [div_le_div_iff₀ hδ0 (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right
        (show 8 * ε ≤ 16 * (D : ℝ) * (r + 1) by nlinarith only [hD_ge1, hr, hε0, hε1]) hδ0.le
      linarith only [hmul]
    have h8K1 : 8 * (K₁ ^ D : ℝ) / δ ≤ A ^ (3 * D) := by
      have hpow : (K₁ ^ D : ℝ) ≤ A ^ (2 * D) :=
        (pow_le_pow_left₀ hK1_pos.le hK1_le D).trans_eq (pow_mul A 2 D).symm
      calc 8 * (K₁ ^ D : ℝ) / δ = (8 / δ) * (K₁ ^ D : ℝ) := by ring
        _ ≤ A * A ^ (2 * D) := mul_le_mul h8_div_δ hpow (by positivity) (by positivity)
        _ = A ^ (2 * D + 1) := (pow_succ' A (2 * D)).symm
        _ ≤ A ^ (3 * D) := pow_le_pow_right₀ (by linarith only [hA_ge16]) (by omega)
    have hlog : Real.log (8 * (K₁ ^ D : ℝ) / δ) ≤ 3 * (D : ℝ) * Real.log A := by
      calc Real.log (8 * (K₁ ^ D : ℝ) / δ)
          ≤ Real.log (A ^ (3 * D)) := Real.log_le_log (by positivity) h8K1
        _ = 3 * (D : ℝ) * Real.log A := by rw [Real.log_pow]; push_cast; ring
    have hnum : 248832 * Real.log (8 * (K₁ ^ D : ℝ) / δ) ≤
        1048576 * (D : ℝ) * Real.log A := by nlinarith only [hlog, hD_ge1, hlogA_ge2]
    exact exp_tail_le_quarter hε0 hδ0 (K₁ ^ D : ℝ) 248832 (by positivity) (by norm_num)
      ((div_le_div_of_nonneg_right hnum (sq_nonneg ε)).trans hm_ge_m₀)
  exact ⟨hm_pos, hM₀_ge2, htail_norm, htail_K1, htail_shell, htail_far⟩

/-- **Theorem 9, Case (ii) (squared-distance form)**: for any
set `P ⊆ EuclideanSpace ℝ (Fin D)` (`D > 0`) of normalized Euclidean diameter at most `r > 0`
(`∀ x ∈ P, ∀ y ∈ P, ‖x - y‖ / σ ≤ r`), for `ε, δ ∈ (0, 1)` and
`m ≥ ⌈1048576 * D * Real.log (16 * D * (r + 1) / (ε * δ)) / ε ^ 2⌉₊`, `rffMap m ω` preserves all
pairwise squared Gaussian kernel distances on `P` up to `(1 ± ε)` with probability at least
`1 - δ`. -/
theorem chenPhillips_dimred_bounded_diam {D m : ℕ} (hD : 0 < D)
    {σ r ε δ : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (P : Set (EuclideanSpace ℝ (Fin D)))
    (hdiam : ∀ x ∈ P, ∀ y ∈ P, ‖x - y‖ / σ ≤ r)
    (hm_bound :
      ⌈1048576 * (D : ℝ) * Real.log (16 * (D : ℝ) * (r + 1) / (ε * δ)) / ε ^ 2⌉₊ ≤ m) :
    1 - δ ≤ (rffMeasure D m σ).real
      {ω | ∀ x ∈ P, ∀ y ∈ P,
        (1 - ε) * gaussianKernelDistSq σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ∧
        ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ x y} := by
  obtain ⟨hm_pos, hM₀_ge2, htail_norm, htail_K1, htail_shell, htail_far⟩ :=
    rel_sample_complexity_sufficient hD hr hε0 hε1 hδ0 hδ1 hm_bound
  let M₀ : ℝ := Real.sqrt (2 * (D : ℝ) * Real.log (8 * (D : ℝ) * (m : ℝ) / δ)) + 2
  let K₁ : ℕ := ⌈16 * Real.sqrt (D : ℝ)⌉₊ + 1
  let n_sh : ℕ := ⌈2 * M₀ / Real.sqrt ε⌉₊
  let L : ℕ := n_sh + 1
  let K_shell : ℕ := ⌈128 * Real.sqrt (D : ℝ) * M₀ ^ 2 / ε⌉₊ + 1
  let K_far : ℕ := ⌈48 * r * Real.sqrt (D : ℝ) * (M₀ + 1) / ε⌉₊ + 1
  obtain ⟨N₁, _, hN₁_card, hN₁_cover⟩ :=
    exists_finset_net_closedBall D 0 (R := 1) (by norm_num : (0 : ℝ) < 1 / 8)
  have hK₁_eq : ⌈2 * (1 : ℝ) * Real.sqrt (D : ℝ) / (1 / 8 : ℝ)⌉₊ + 1 = K₁ := by
    dsimp [K₁]; congr 2; ring
  let α_fn : Fin L → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k.1 + 1)
  have hα_pos (k : Fin L) : 0 < α_fn k := by dsimp [α_fn]; positivity
  let η_sh : Fin L → ℝ := fun k ↦ ε * α_fn k / (32 * M₀ ^ 2)
  have hη_sh_pos (k : Fin L) : 0 < η_sh k := by
    dsimp [η_sh]; exact div_pos (mul_pos hε0 (hα_pos k)) (by positivity)
  let S_net : Fin L → Finset (EuclideanSpace ℝ (Fin D)) := fun k ↦
    (exists_finset_net_closedBall D 0 (R := 2 * α_fn k) (hη_sh_pos k)).choose
  have hS_card (k : Fin L) : (S_net k).card ≤ K_shell ^ D := by
    have hc := (exists_finset_net_closedBall D 0 (R := 2 * α_fn k) (hη_sh_pos k)).choose_spec.2.1
    have heq : ⌈2 * (2 * α_fn k) * Real.sqrt (D : ℝ) / η_sh k⌉₊ + 1 = K_shell := by
      dsimp [K_shell, η_sh]
      congr 2
      have hα_ne : α_fn k ≠ 0 := (hα_pos k).ne'
      have hM_ne : M₀ ≠ 0 := by linarith
      field_simp
      ring
    exact hc.trans_eq (by rw [heq])
  have hS_cover (k : Fin L) : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) (2 * α_fn k),
      ∃ y ∈ S_net k, ‖x - y‖ ≤ η_sh k :=
    (exists_finset_net_closedBall D 0 (R := 2 * α_fn k) (hη_sh_pos k)).choose_spec.2.2
  have hη_far_pos : 0 < ε / (24 * (M₀ + 1)) := by positivity
  obtain ⟨N_far, _, hNf_card, hNf_cover⟩ :=
    exists_finset_net_closedBall D 0 (R := r) hη_far_pos
  have hKf_eq : ⌈2 * r * Real.sqrt (D : ℝ) / (ε / (24 * (M₀ + 1)))⌉₊ + 1 = K_far := by
    dsimp [K_far]; congr 2
    have hM1_ne : M₀ + 1 ≠ 0 := by linarith
    field_simp; ring
  let G_target : Set (Fin m → EuclideanSpace ℝ (Fin D)) :=
    {ω | ∀ x ∈ P, ∀ y ∈ P,
      (1 - ε) * gaussianKernelDistSq σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ∧
      ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ x y}
  let E_norm : Set (Fin m → EuclideanSpace ℝ (Fin D)) := {ω | ∀ i : Fin m, ‖ω i‖ ≤ M₀ / σ}
  let E_quad : Set (Fin m → EuclideanSpace ℝ (Fin D)) :=
    {ω | ∀ v ∈ N₁,
      (1 - ε / 24) * ‖v‖ ^ 2 ≤ (1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • v⟫_ℝ ^ 2 ∧
      (1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • v⟫_ℝ ^ 2 ≤ (1 + ε / 24) * ‖v‖ ^ 2}
  let E_shells : Set (Fin m → EuclideanSpace ℝ (Fin D)) :=
    {ω | ∀ k : Fin L, ∀ v ∈ S_net k,
      (1 - ε / 4) * gaussianKernelDistSq σ (σ • v) 0 ≤ ‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2 ∧
      ‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2 ≤ (1 + ε / 4) * gaussianKernelDistSq σ (σ • v) 0}
  let E_far : Set (Fin m → EuclideanSpace ℝ (Fin D)) :=
    {ω | ∀ v ∈ N_far,
      |‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2 - gaussianKernelDistSq σ (σ • v) 0| ≤ ε / 3}
  have hgood_sub : E_norm ∩ E_quad ∩ E_shells ∩ E_far ⊆ G_target := by
    rintro ω ⟨⟨⟨hω_norm, hω_quad⟩, hω_sh⟩, hω_far⟩ x hx y hy
    let u : EuclideanSpace ℝ (Fin D) := σ⁻¹ • (x - y)
    have hxy_u : x - y = σ • u := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
    have hR_eq : ‖rffMap m ω x - rffMap m ω y‖ ^ 2 = ‖rffMap m ω (σ • u) - rffMap m ω 0‖ ^ 2 := by
      rw [norm_sq_rffMap_sub, norm_sq_rffMap_sub]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sub_zero, hxy_u]
    have hK_eq : gaussianKernelDistSq σ x y = gaussianKernelDistSq σ (σ • u) 0 := by
      rw [gaussianKernelDistSq_def, gaussianKernelDistSq_def, gaussianKernel_def,
        gaussianKernel_def, sub_zero, hxy_u]
    rw [hR_eq, hK_eq]
    have hu_r : ‖u‖ ≤ r := by
      dsimp [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hσ, inv_mul_eq_div]
      exact hdiam x hx y hy
    by_cases hu1 : 1 ≤ ‖u‖
    · exact rffMap_far_diff_distortion hm_pos hσ hε0 hM₀_ge2 hω_norm hNf_cover hω_far hu1 hu_r
    · push Not at hu1
      by_cases hu_tiny : ‖u‖ ≤ Real.sqrt ε / (2 * M₀)
      · exact rffMap_tiny_diff_distortion hσ hε0 hε1 hM₀_ge2 hω_norm
          (rffQuad_uniform_unit_of_net hε0 hN₁_cover hω_quad) hu_tiny
      · push Not at hu_tiny
        have hpow_le : (1 / 2 : ℝ) ^ (n_sh + 1) ≤ ‖u‖ := by
          have hlt2 : (n_sh + 1 : ℕ) < 2 ^ (n_sh + 1) := Nat.lt_two_pow_self
          have h2_ge : 2 * M₀ / Real.sqrt ε ≤ (2 : ℝ) ^ (n_sh + 1) := by
            have h1 : 2 * M₀ / Real.sqrt ε ≤ (n_sh : ℝ) := Nat.le_ceil _
            have h2 : (n_sh + 1 : ℝ) ≤ (2 : ℝ) ^ (n_sh + 1) := by exact_mod_cast hlt2.le
            linarith
          have hinv : ((2 : ℝ) ^ (n_sh + 1))⁻¹ ≤ (2 * M₀ / Real.sqrt ε)⁻¹ :=
            inv_anti₀ (by positivity) h2_ge
          rw [one_div, inv_pow]
          exact (hinv.trans_eq (inv_div _ _)).trans hu_tiny.le
        obtain ⟨k, hk_lt, hk_lo, hk_hi⟩ := exists_dyadic_shell n_sh hpow_le hu1.le
        let kf : Fin L := ⟨k, hk_lt⟩
        have h2α_le1 : 2 * α_fn kf ≤ 1 := by
          dsimp [α_fn, kf]
          rw [pow_succ', ← mul_assoc]; norm_num
          exact pow_le_one₀ (by norm_num) (by norm_num)
        exact rffMap_shell_diff_distortion hm_pos hσ hε0 hε1 hM₀_ge2 (hα_pos kf) h2α_le1 hω_norm
          (hS_cover kf) (hω_sh kf) hk_lo hk_hi
  have hnorm_fail : (rffMeasure D m σ).real E_normᶜ ≤ δ / 4 := by
    have hMs : (M₀ / σ * σ) ^ 2 = M₀ ^ 2 := by rw [div_mul_cancel₀ _ hσ.ne']
    have hb : 4 * (D : ℝ) * (m : ℝ) * Real.exp (-(M₀ / σ * σ) ^ 2 / (2 * (D : ℝ))) ≤ δ / 2 := by
      rwa [hMs]
    exact (measureReal_exists_norm_rffFreqLaw_gt_le hD hσ
      (div_nonneg (by linarith) hσ.le) hb).trans_eq (by ring)
  have hquad_fail : (rffMeasure D m σ).real E_quadᶜ ≤ δ / 4 := by
    have hsub : E_quadᶜ ⊆ ⋃ v ∈ N₁, {ω | ¬ ((1 - ε / 24) * ‖v‖ ^ 2 ≤
        (1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • v⟫_ℝ ^ 2 ∧
        (1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • v⟫_ℝ ^ 2 ≤ (1 + ε / 24) * ‖v‖ ^ 2)} := by
      intro ω hω
      dsimp only [E_quad] at hω
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
      push Not at hω
      obtain ⟨v, hv, hbad⟩ := hω
      exact Set.mem_iUnion₂.mpr ⟨v, hv, fun hok ↦ not_le_of_gt (hbad hok.1) hok.2⟩
    have hc_le : (N₁.card : ℝ) ≤ (K₁ ^ D : ℝ) := by rw [← hK₁_eq]; exact_mod_cast hN₁_card
    calc (rffMeasure D m σ).real E_quadᶜ
        ≤ ∑ v ∈ N₁, (rffMeasure D m σ).real {ω | ¬ ((1 - ε / 24) * ‖v‖ ^ 2 ≤
            (1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • v⟫_ℝ ^ 2 ∧
            (1 / (m : ℝ)) * ∑ i : Fin m, ⟪ω i, σ • v⟫_ℝ ^ 2 ≤ (1 + ε / 24) * ‖v‖ ^ 2)} :=
          (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ _ ∈ N₁, 2 * Real.exp (-(m : ℝ) * (ε / 24) ^ 2 / 432) :=
          Finset.sum_le_sum fun v _ ↦ measureReal_not_rffQuad_distortion_le hm_pos hσ.ne' v
            (by positivity) (by linarith)
      _ = 2 * (N₁.card : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 248832) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have heq : -(m : ℝ) * (ε / 24) ^ 2 / 432 = -(m : ℝ) * ε ^ 2 / 248832 := by ring
          rw [heq]; ring
      _ ≤ 2 * (K₁ ^ D : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 248832) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
      _ ≤ δ / 4 := htail_K1
  have hsh_fail : (rffMeasure D m σ).real E_shellsᶜ ≤ δ / 4 := by
    have hsub : E_shellsᶜ ⊆ ⋃ k : Fin L, ⋃ v ∈ S_net k,
        {ω | ¬ ((1 - ε / 4) * gaussianKernelDistSq σ (σ • v) 0 ≤
          ‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2 ∧
          ‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2 ≤
            (1 + ε / 4) * gaussianKernelDistSq σ (σ • v) 0)} := by
      intro ω hω
      dsimp only [E_shells] at hω
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
      push Not at hω
      obtain ⟨k, v, hv, hbad⟩ := hω
      exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr
        ⟨v, hv, fun hok ↦ not_le_of_gt (hbad hok.1) hok.2⟩⟩
    have hk_le (k : Fin L) : (rffMeasure D m σ).real (⋃ v ∈ S_net k,
        {ω | ¬ ((1 - ε / 4) * gaussianKernelDistSq σ (σ • v) 0 ≤
          ‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2 ∧
          ‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2 ≤
            (1 + ε / 4) * gaussianKernelDistSq σ (σ • v) 0)}) ≤
        2 * (K_shell ^ D : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 18432) := by
      have hc_le : ((S_net k).card : ℝ) ≤ (K_shell ^ D : ℝ) := by exact_mod_cast hS_card k
      calc (rffMeasure D m σ).real (⋃ v ∈ S_net k, _)
          ≤ ∑ v ∈ S_net k, (rffMeasure D m σ).real _ := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _ ∈ S_net k, 2 * Real.exp (-(m : ℝ) * (ε / 4) ^ 2 / 1152) :=
            Finset.sum_le_sum fun v _ ↦ measureReal_not_rffMap_pair_distortion_le hm_pos hσ.ne'
              (σ • v) 0 (by positivity) (by linarith)
        _ = 2 * ((S_net k).card : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 18432) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            have heq : -(m : ℝ) * (ε / 4) ^ 2 / 1152 = -(m : ℝ) * ε ^ 2 / 18432 := by ring
            rw [heq]; ring
        _ ≤ 2 * (K_shell ^ D : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 18432) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
    calc (rffMeasure D m σ).real E_shellsᶜ
        ≤ ∑ k : Fin L, (rffMeasure D m σ).real (⋃ v ∈ S_net k, _) :=
          (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_iUnion_fintype_le _)
      _ ≤ ∑ _ : Fin L, 2 * (K_shell ^ D : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 18432) :=
          Finset.sum_le_sum fun k _ ↦ hk_le k
      _ = 2 * (L : ℝ) * (K_shell ^ D : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 18432) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ δ / 4 := htail_shell
  have hfar_fail : (rffMeasure D m σ).real E_farᶜ ≤ δ / 4 := by
    have hsub : E_farᶜ ⊆ ⋃ v ∈ N_far, {ω | ε / 3 ≤
        |‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2 - gaussianKernelDistSq σ (σ • v) 0|} := by
      intro ω hω
      dsimp only [E_far] at hω
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
      push Not at hω
      obtain ⟨v, hv, hgt⟩ := hω
      exact Set.mem_iUnion₂.mpr ⟨v, hv, hgt.le⟩
    have hc_le : (N_far.card : ℝ) ≤ (K_far ^ D : ℝ) := by rw [← hKf_eq]; exact_mod_cast hNf_card
    calc (rffMeasure D m σ).real E_farᶜ
        ≤ ∑ v ∈ N_far, (rffMeasure D m σ).real {ω | ε / 3 ≤
            |‖rffMap m ω (σ • v) - rffMap m ω 0‖ ^ 2 - gaussianKernelDistSq σ (σ • v) 0|} :=
          (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ _ ∈ N_far, 2 * Real.exp (-(m : ℝ) * (ε / 3) ^ 2 / 8) :=
          Finset.sum_le_sum fun v _ ↦ measureReal_abs_norm_sq_rffMap_sub_ge_le hm_pos hσ.ne'
            (σ • v) 0 (by positivity)
      _ = 2 * (N_far.card : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 72) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have heq : -(m : ℝ) * (ε / 3) ^ 2 / 8 = -(m : ℝ) * ε ^ 2 / 72 := by ring
          rw [heq]; ring
      _ ≤ 2 * (K_far ^ D : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 72) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
      _ ≤ δ / 4 := htail_far
  have hsub_compl : G_targetᶜ ⊆ E_normᶜ ∪ E_quadᶜ ∪ E_shellsᶜ ∪ E_farᶜ := by
    intro ω hω
    by_cases h1 : ω ∈ E_norm
    · by_cases h2 : ω ∈ E_quad
      · by_cases h3 : ω ∈ E_shells
        · exact Or.inr fun h4 ↦ hω (hgood_sub ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩)
        · exact Or.inl (Or.inr h3)
      · exact Or.inl (Or.inl (Or.inr h2))
    · exact Or.inl (Or.inl (Or.inl h1))
  have hfail : (rffMeasure D m σ).real G_targetᶜ ≤ δ := by
    have hu1 := measureReal_mono hsub_compl (measure_ne_top (rffMeasure D m σ) _)
    have hu2 := measureReal_union_le (E_normᶜ ∪ E_quadᶜ ∪ E_shellsᶜ) E_farᶜ (μ := rffMeasure D m σ)
    have hu3 := measureReal_union_le (E_normᶜ ∪ E_quadᶜ) E_shellsᶜ (μ := rffMeasure D m σ)
    have hu4 := measureReal_union_le E_normᶜ E_quadᶜ (μ := rffMeasure D m σ)
    linarith
  have huniv := measureReal_union_le G_target G_targetᶜ (μ := rffMeasure D m σ)
  rw [Set.union_compl_self, probReal_univ] at huniv
  linarith only [hfail, huniv]

private lemma metric_distortion_of_sq_bounds {D m : ℕ} {σ ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) {ω : Fin m → EuclideanSpace ℝ (Fin D)}
    {x y : EuclideanSpace ℝ (Fin D)}
    (hlo : (1 - ε) * gaussianKernelDistSq σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2)
    (hhi : ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ x y) :
    (1 - ε) * gaussianKernelDist σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ∧
    ‖rffMap m ω x - rffMap m ω y‖ ≤ (1 + ε) * gaussianKernelDist σ x y := by
  have h1e_nonneg : 0 ≤ 1 - ε := sub_nonneg.mpr hε1.le
  have hd_nonneg : 0 ≤ gaussianKernelDist σ x y := gaussianKernelDist_nonneg σ x y
  have hnorm_nonneg : 0 ≤ ‖rffMap m ω x - rffMap m ω y‖ := norm_nonneg _
  refine ⟨?_, ?_⟩
  · have hsq_lo : ((1 - ε) * gaussianKernelDist σ x y) ^ 2 ≤
        ‖rffMap m ω x - rffMap m ω y‖ ^ 2 := by
      calc ((1 - ε) * gaussianKernelDist σ x y) ^ 2
          = (1 - ε) ^ 2 * gaussianKernelDistSq σ x y := by rw [mul_pow, gaussianKernelDist_sq]
        _ ≤ (1 - ε) * gaussianKernelDistSq σ x y := by
            refine mul_le_mul_of_nonneg_right ?_ (gaussianKernelDistSq_nonneg σ x y)
            nlinarith
        _ ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2 := hlo
    nlinarith [mul_nonneg h1e_nonneg hd_nonneg]
  · have hsq_hi : ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤
        ((1 + ε) * gaussianKernelDist σ x y) ^ 2 := by
      calc ‖rffMap m ω x - rffMap m ω y‖ ^ 2
          ≤ (1 + ε) * gaussianKernelDistSq σ x y := hhi
        _ ≤ (1 + ε) ^ 2 * gaussianKernelDistSq σ x y := by
            refine mul_le_mul_of_nonneg_right ?_ (gaussianKernelDistSq_nonneg σ x y)
            nlinarith
        _ = ((1 + ε) * gaussianKernelDist σ x y) ^ 2 := by rw [mul_pow, gaussianKernelDist_sq]
    nlinarith [mul_nonneg (show 0 ≤ 1 + ε by linarith) hd_nonneg]

/-- **Theorem 9, Case (ii) (metric-distance form)**: under the dimension bound of
`chenPhillips_dimred_bounded_diam`, `rffMap m ω` is a `(1 ± ε)`-distortion map for the unsquared
Gaussian kernel distance `gaussianKernelDist σ` on `P` with probability at least `1 - δ`. -/
theorem chenPhillips_dimred_dist_bounded_diam {D m : ℕ} (hD : 0 < D)
    {σ r ε δ : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (P : Set (EuclideanSpace ℝ (Fin D)))
    (hdiam : ∀ x ∈ P, ∀ y ∈ P, ‖x - y‖ / σ ≤ r)
    (hm_bound :
      ⌈1048576 * (D : ℝ) * Real.log (16 * (D : ℝ) * (r + 1) / (ε * δ)) / ε ^ 2⌉₊ ≤ m) :
    1 - δ ≤ (rffMeasure D m σ).real
      {ω | ∀ x ∈ P, ∀ y ∈ P,
        (1 - ε) * gaussianKernelDist σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ∧
        ‖rffMap m ω x - rffMap m ω y‖ ≤ (1 + ε) * gaussianKernelDist σ x y} := by
  have hsq := chenPhillips_dimred_bounded_diam hD hσ hr hε0 hε1 hδ0 hδ1 P hdiam hm_bound
  refine hsq.trans (measureReal_mono ?_ (measure_ne_top _ _))
  exact fun _ hω x hx y hy ↦
    metric_distortion_of_sq_bounds hε0.le hε1 (hω x hx y hy).1 (hω x hx y hy).2

/-- **Deterministic existence of a uniform `ε`-distortion RFF map for bounded-diameter sets**:
under the hypotheses of `chenPhillips_dimred_bounded_diam`, there exists a frequency tuple
`ω : Fin m → EuclideanSpace ℝ (Fin D)` such that `rffMap m ω` satisfies both the squared and
metric `(1 ± ε)` distortion bounds across all `x, y ∈ P`. -/
theorem exists_rffMap_distortion_bounded_diam {D m : ℕ} (hD : 0 < D)
    {σ r ε δ : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (P : Set (EuclideanSpace ℝ (Fin D)))
    (hdiam : ∀ x ∈ P, ∀ y ∈ P, ‖x - y‖ / σ ≤ r)
    (hm_bound :
      ⌈1048576 * (D : ℝ) * Real.log (16 * (D : ℝ) * (r + 1) / (ε * δ)) / ε ^ 2⌉₊ ≤ m) :
    ∃ ω : Fin m → EuclideanSpace ℝ (Fin D),
      (∀ x ∈ P, ∀ y ∈ P,
        (1 - ε) * gaussianKernelDistSq σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ∧
        ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ x y) ∧
      (∀ x ∈ P, ∀ y ∈ P,
        (1 - ε) * gaussianKernelDist σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ∧
        ‖rffMap m ω x - rffMap m ω y‖ ≤ (1 + ε) * gaussianKernelDist σ x y) := by
  let G : Set (Fin m → EuclideanSpace ℝ (Fin D)) :=
    {ω | ∀ x ∈ P, ∀ y ∈ P,
      (1 - ε) * gaussianKernelDistSq σ x y ≤ ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ∧
      ‖rffMap m ω x - rffMap m ω y‖ ^ 2 ≤ (1 + ε) * gaussianKernelDistSq σ x y}
  have hprob : 1 - δ ≤ (rffMeasure D m σ).real G :=
    chenPhillips_dimred_bounded_diam hD hσ hr hε0 hε1 hδ0 hδ1 P hdiam hm_bound
  have hpos : 0 < (rffMeasure D m σ).real G := by linarith
  have hne : G.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, measureReal_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨ω, hω⟩ := hne
  exact ⟨ω, hω, fun x hx y hy ↦
    metric_distortion_of_sq_bounds hε0.le hε1 (hω x hx y hy).1 (hω x hx y hy).2⟩

end MultiscaleBoundedDiameter

end Papers.arxiv_2301_03321
