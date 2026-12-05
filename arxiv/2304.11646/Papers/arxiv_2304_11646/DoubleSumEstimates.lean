module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, Zachary Selk, "Rough
   Paths above Weierstrass Functions", arXiv:2304.11646, https://arxiv.org/abs/2304.11646, DOI:
   https://doi.org/10.5802/crmath.635. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11646.ModeIntegralBounds

/-!
# Four-Quadrant Double-Sum Hölder Estimates and Border-Strip Tail Bounds

Formalization of scale cutoff existence, the four-quadrant geometric double-sum Hölder estimate,
absolute double-series summability, square partial-sum convergence, and uniform border-strip
geometric tail bounds for single-mode cosine and sine iterated integrals from Section 3
(lines 239–384 and 415–423) of `arXiv:2304.11646` (`main.tex`).

## Main declarations

- **Scale cutoffs and four-quadrant double-sum Hölder bounds**:
  `exists_nat_pow_inv_lt_and_le`, `exists_double_sum_abs_le_rpow`,
  `exists_double_sum_abs_weierstrassModeIntegral_le`,
  `exists_double_sum_abs_weierstrassSinModeIntegral_le`.
- **Double-series summability, square partial-sum convergence, and border-strip tail bounds**:
  `summable_mul_rpow_of_abs_le`, `exists_tsum_sub_double_sum_le_of_abs_le`,
  `tendsto_double_sum_mul_rpow_of_abs_le`, `summable_weierstrassModeIntegral`,
  `summable_weierstrassSinModeIntegral`, `tendsto_double_sum_weierstrassModeIntegral`,
  `tendsto_double_sum_weierstrassSinModeIntegral`,
  `exists_tsum_sub_double_sum_weierstrassModeIntegral_le`,
  `exists_tsum_sub_double_sum_weierstrassSinModeIntegral_le`.

## Source correspondence

- Prop. 3.2 four-quadrant sum decomposition (lines 239–368):
  `exists_nat_pow_inv_lt_and_le`, `exists_double_sum_abs_le_rpow`,
  `exists_double_sum_abs_weierstrassModeIntegral_le`,
  `exists_double_sum_abs_weierstrassSinModeIntegral_le`.
- Cor. 3.4 double-series convergence (lines 370–384) & Sec. 3 geometric border-strip tail bound
  (lines 415–423): `summable_mul_rpow_of_abs_le`, `exists_tsum_sub_double_sum_le_of_abs_le`,
  `tendsto_double_sum_mul_rpow_of_abs_le`, `summable_weierstrassModeIntegral`,
  `summable_weierstrassSinModeIntegral`, `tendsto_double_sum_weierstrassModeIntegral`,
  `tendsto_double_sum_weierstrassSinModeIntegral`,
  `exists_tsum_sub_double_sum_weierstrassModeIntegral_le`,
  `exists_tsum_sub_double_sum_weierstrassSinModeIntegral_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2304_11646

/-! ### 1. Scale cutoff existence and four-quadrant geometric sum assembly -/

/-- For any integer base $b \ge 2$ and scale $\delta \in (0, 1]$, there exists $M \in \mathbb{N}$
such that $b^{-(M + 1)} < \delta \le b^{-M}$. -/
theorem exists_nat_pow_inv_lt_and_le {b : ℕ} (hb : 2 ≤ b) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ M : ℕ, ((b : ℝ) ^ (M + 1))⁻¹ < δ ∧ δ ≤ ((b : ℝ) ^ M)⁻¹ := by
  classical
  have hb_gt : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hex : ∃ K : ℕ, ((b : ℝ) ^ K)⁻¹ < δ := by
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ₀ (inv_lt_one_of_one_lt₀ hb_gt)
    exact ⟨K, by rwa [inv_pow] at hK⟩
  let K : ℕ := Nat.find hex
  have hK_spec : ((b : ℝ) ^ K)⁻¹ < δ := Nat.find_spec hex
  have hK_pos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | hpos
    · rw [h0, pow_zero, inv_one] at hK_spec; linarith
    · exact hpos
  exact ⟨K - 1, by rwa [Nat.sub_add_cancel (show 1 ≤ K from hK_pos)],
    not_lt.mp (Nat.find_min hex (Nat.sub_lt hK_pos zero_lt_one))⟩

private lemma sum_bulk_le_rpow {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {δ : ℝ} (hδ₀ : 0 < δ) {M : ℕ} (hM_lt : ((b : ℝ) ^ (M + 1))⁻¹ < δ)
    (hM_le : δ ≤ ((b : ℝ) ^ M)⁻¹) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1),
        if n ≤ M then (b : ℝ) ^ (-(n : ℝ) * α) * (b : ℝ) ^ n * δ else 0) ≤
      ((b : ℝ) ^ (1 - α) / ((b : ℝ) ^ (1 - α) - 1) * (b : ℝ) ^ α) * δ ^ α := by
  have hb_gt : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hb_gt
  set r : ℝ := (b : ℝ) ^ (1 - α)
  have hr_gt : 1 < r := Real.one_lt_rpow hb_gt (by linarith)
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt
  have hsub_sum :
      (∑ n ∈ Finset.range (N + 1),
          if n ≤ M then (b : ℝ) ^ (-(n : ℝ) * α) * (b : ℝ) ^ n * δ else 0) ≤
        ∑ n ∈ Finset.range (M + 1), r ^ n * δ := by
    rw [← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) fun _ _ _ ↦ by positivity).trans
      (Finset.sum_congr rfl fun n _ ↦ ?_).le
    · simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; omega
    · congr 1
      rw [← Real.rpow_natCast (b : ℝ) n, ← Real.rpow_add hb_pos, ← Real.rpow_natCast r n,
        ← Real.rpow_mul hb_pos.le]
      congr 1; ring
  have hgeom : (∑ n ∈ Finset.range (M + 1), r ^ n * δ) ≤ r / (r - 1) * (r ^ M * δ) := by
    rw [← Finset.sum_mul, geom_sum_eq hr_gt.ne']
    have h1 : (r ^ (M + 1) - 1) / (r - 1) ≤ r ^ (M + 1) / (r - 1) := by gcongr; linarith
    exact (mul_le_mul_of_nonneg_right h1 hδ₀.le).trans_eq (by rw [pow_succ']; ring)
  have hrM_δ : r ^ M * δ ≤ (b : ℝ) ^ (-(M : ℝ) * α) := by
    calc
      r ^ M * δ ≤ r ^ M * ((b : ℝ) ^ M)⁻¹ :=
        mul_le_mul_of_nonneg_left hM_le (pow_nonneg hr_pos.le M)
      _ = (b : ℝ) ^ ((1 - α) * (M : ℝ)) * (b : ℝ) ^ (-(M : ℝ)) := by
        rw [← Real.rpow_natCast r M, ← Real.rpow_mul hb_pos.le, Real.rpow_neg hb_pos.le,
          Real.rpow_natCast]
      _ = (b : ℝ) ^ (-(M : ℝ) * α) := by rw [← Real.rpow_add hb_pos]; congr 1; ring
  have hbM_δ : (b : ℝ) ^ (-(M : ℝ) * α) ≤ (b : ℝ) ^ α * δ ^ α := by
    have hinv_le : (b : ℝ) ^ (-((M : ℝ) + 1)) ≤ δ := by
      have heq : (b : ℝ) ^ (-((M : ℝ) + 1)) = ((b : ℝ) ^ (M + 1))⁻¹ := by
        rw [Real.rpow_neg hb_pos.le, ← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
      exact (heq.trans_lt hM_lt).le
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hb_pos.le _) hinv_le hα₀.le
    rw [← Real.rpow_mul hb_pos.le, show -((M : ℝ) + 1) * α = -(M : ℝ) * α - α by ring,
      Real.rpow_sub hb_pos, div_le_iff₀ (Real.rpow_pos_of_pos hb_pos α)] at hrpow
    linarith [mul_comm (δ ^ α) ((b : ℝ) ^ α)]
  calc
    (∑ n ∈ Finset.range (N + 1),
        if n ≤ M then (b : ℝ) ^ (-(n : ℝ) * α) * (b : ℝ) ^ n * δ else 0) ≤
        r / (r - 1) * (r ^ M * δ) := hsub_sum.trans hgeom
    _ ≤ r / (r - 1) * ((b : ℝ) ^ α * δ ^ α) :=
      mul_le_mul_of_nonneg_left (hrM_δ.trans hbM_δ) (div_nonneg hr_pos.le (sub_nonneg.mpr hr_gt.le))
    _ = (r / (r - 1) * (b : ℝ) ^ α) * δ ^ α := by ring

private lemma sum_tail_le_rpow {b : ℕ} (hb : 2 ≤ b) {α ν : ℝ} (hν : ν < α)
    {δ : ℝ} {M : ℕ} (hM_lt : ((b : ℝ) ^ (M + 1))⁻¹ < δ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1),
        if M < n then (b : ℝ) ^ (-(n : ℝ) * α) * (b : ℝ) ^ (ν * (n : ℝ)) else 0) ≤
      (1 - (b : ℝ) ^ (-(α - ν)))⁻¹ * δ ^ (α - ν) := by
  have hb_gt : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := zero_lt_one.trans hb_gt
  have hsub_pos : 0 < α - ν := sub_pos.mpr hν
  set q : ℝ := (b : ℝ) ^ (-(α - ν))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hb_pos _
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb_gt (neg_lt_zero.mpr hsub_pos)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hsum_q :
      (∑ n ∈ Finset.range (N + 1),
          if M < n then (b : ℝ) ^ (-(n : ℝ) * α) * (b : ℝ) ^ (ν * (n : ℝ)) else 0) ≤
        (1 - q)⁻¹ * q ^ (M + 1) := by
    rcases le_or_gt N M with hNM | hMN
    · rw [Finset.sum_eq_zero fun n hn ↦ by
        rw [Finset.mem_range] at hn; simp [show ¬ M < n by omega]]
      positivity
    · rw [show N + 1 = (M + 1) + (N - M) by omega, Finset.sum_range_add]
      have hfirst : (∑ n ∈ Finset.range (M + 1),
          if M < n then (b : ℝ) ^ (-(n : ℝ) * α) * (b : ℝ) ^ (ν * (n : ℝ)) else 0) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          rw [Finset.mem_range] at hn; simp [show ¬ M < n by omega]
      have hsecond :
          (∑ k ∈ Finset.range (N - M),
              if M < M + 1 + k then
                (b : ℝ) ^ (-((M + 1 + k : ℕ) : ℝ) * α) * (b : ℝ) ^ (ν * ((M + 1 + k : ℕ) : ℝ))
              else 0) = q ^ (M + 1) * ∑ k ∈ Finset.range (N - M), q ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with h
        · rw [← Real.rpow_add hb_pos, ← pow_add, ← Real.rpow_natCast q (M + 1 + k),
            ← Real.rpow_mul hb_pos.le]
          congr 1; ring
        · omega
      rw [hfirst, zero_add, hsecond, geom_sum_eq hq_lt.ne]
      have hgeom_le : (q ^ (N - M) - 1) / (q - 1) ≤ (1 - q)⁻¹ := by
        rw [show (q ^ (N - M) - 1) / (q - 1) = (1 - q ^ (N - M)) / (1 - q) by
          rw [← neg_sub 1 q, ← neg_sub 1 (q ^ (N - M)), neg_div_neg_eq], ← one_div]
        gcongr; linarith [pow_nonneg hq_pos.le (N - M)]
      exact (mul_le_mul_of_nonneg_left hgeom_le (pow_nonneg hq_pos.le _)).trans_eq (mul_comm _ _)
  have hqM_le : q ^ (M + 1) ≤ δ ^ (α - ν) := by
    have heq : q ^ (M + 1) = (((b : ℝ) ^ (M + 1))⁻¹) ^ (α - ν) := by
      rw [← Real.rpow_natCast q (M + 1), ← Real.rpow_mul hb_pos.le,
        ← Real.rpow_natCast (b : ℝ) (M + 1), ← Real.rpow_neg hb_pos.le, ← Real.rpow_mul hb_pos.le]
      congr 1; ring
    rw [heq]; exact Real.rpow_le_rpow (by positivity) hM_lt.le hsub_pos.le
  exact hsum_q.trans (mul_le_mul_of_nonneg_left hqM_le (inv_nonneg.mpr h1q_pos.le))

private lemma mul_quadrant_le {c A B K₁ K₂ r₁ r₂ r : ℝ}
    (hc : 0 ≤ c) (hB : 0 ≤ B) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hr₁ : 0 ≤ r₁)
    (hA_le : A ≤ K₁ * r₁) (hB_le : B ≤ K₂ * r₂) (hr_le : r₁ * r₂ ≤ r) :
    c * A * B ≤ c * K₁ * K₂ * r := by
  have hprod : A * B ≤ (K₁ * r₁) * (K₂ * r₂) := mul_le_mul hA_le hB_le hB (mul_nonneg hK₁ hr₁)
  calc
    c * A * B = c * (A * B) := by ring
    _ ≤ c * ((K₁ * r₁) * (K₂ * r₂)) := mul_le_mul_of_nonneg_left hprod hc
    _ = c * K₁ * K₂ * (r₁ * r₂) := by ring
    _ ≤ c * K₁ * K₂ * r := mul_le_mul_of_nonneg_left hr_le (mul_nonneg (mul_nonneg hc hK₁) hK₂)

/-- Four-quadrant geometric double-sum bound: for $b_1, b_2 \ge 2$, $\alpha_1, \alpha_2 \in (0,
1)$, $\varepsilon \in (0, \min(\alpha_1, \alpha_2))$, and $C_1, C_2, C_3, C_4 \in \mathbb{R}$,
there exists $C > 0$ independent of $J$, $N$, and $\delta$ such that every mode family $J$
vanishing at $\delta = 0$ and satisfying the four regime estimates obeys
$\sum_{n=0}^N \sum_{\ell=0}^N b_1^{-n \alpha_1} b_2^{-\ell \alpha_2} |J(n, \ell)| \le
C \delta^{\alpha_1 + \alpha_2 - 2\varepsilon}$ for all $N \in \mathbb{N}$ and $\delta \in [0, 1]$.
-/
theorem exists_double_sum_abs_le_rpow {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂)
    {α₁ α₂ ε : ℝ} (hα₁₀ : 0 < α₁) (hα₁₁ : α₁ < 1) (hα₂₀ : 0 < α₂) (hα₂₁ : α₂ < 1)
    (hε₀ : 0 < ε) (hε : ε < min α₁ α₂) (C₁ C₂ C₃ C₄ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : ℕ → ℕ → ℝ) (N : ℕ) {δ : ℝ},
      0 ≤ δ → δ ≤ 1 →
      (δ = 0 → ∀ n ℓ, J n ℓ = 0) →
      (∀ n ℓ, |J n ℓ| ≤ C₁ * (b₁ : ℝ) ^ n * (b₂ : ℝ) ^ ℓ * δ ^ 2) →
      (∀ n ℓ, |J n ℓ| ≤ C₂ * (b₂ : ℝ) ^ ℓ * δ) →
      (∀ n ℓ, |J n ℓ| ≤ C₃ * (b₁ : ℝ) ^ n * δ) →
      (∀ n ℓ, |J n ℓ| ≤ C₄ * (b₁ : ℝ) ^ (ε * (n : ℝ)) * (b₂ : ℝ) ^ (ε * (ℓ : ℝ))) →
      ∑ n ∈ Finset.range (N + 1), ∑ ℓ ∈ Finset.range (N + 1),
        (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) * |J n ℓ| ≤
          C * δ ^ (α₁ + α₂ - 2 * ε) := by
  have hε₁ : ε < α₁ := lt_of_lt_of_le hε (min_le_left _ _)
  have hε₂ : ε < α₂ := lt_of_lt_of_le hε (min_le_right _ _)
  have hb₁_gt : (1 : ℝ) < (b₁ : ℝ) := by exact_mod_cast (show 1 < b₁ by omega)
  have hb₂_gt : (1 : ℝ) < (b₂ : ℝ) := by exact_mod_cast (show 1 < b₂ by omega)
  have hb₁_pos : (0 : ℝ) < (b₁ : ℝ) := zero_lt_one.trans hb₁_gt
  have hb₂_pos : (0 : ℝ) < (b₂ : ℝ) := zero_lt_one.trans hb₂_gt
  let K₁_bulk : ℝ := (b₁ : ℝ) ^ (1 - α₁) / ((b₁ : ℝ) ^ (1 - α₁) - 1) * (b₁ : ℝ) ^ α₁
  let K₂_bulk : ℝ := (b₂ : ℝ) ^ (1 - α₂) / ((b₂ : ℝ) ^ (1 - α₂) - 1) * (b₂ : ℝ) ^ α₂
  let K₁_tail0 : ℝ := (1 - (b₁ : ℝ) ^ (-α₁))⁻¹
  let K₂_tail0 : ℝ := (1 - (b₂ : ℝ) ^ (-α₂))⁻¹
  let K₁_tailε : ℝ := (1 - (b₁ : ℝ) ^ (-(α₁ - ε)))⁻¹
  let K₂_tailε : ℝ := (1 - (b₂ : ℝ) ^ (-(α₂ - ε)))⁻¹
  let c₁ : ℝ := max C₁ 0; let c₂ : ℝ := max C₂ 0; let c₃ : ℝ := max C₃ 0; let c₄ : ℝ := max C₄ 0
  let C : ℝ := c₁ * K₁_bulk * K₂_bulk + c₂ * K₁_tail0 * K₂_bulk +
    c₃ * K₁_bulk * K₂_tail0 + c₄ * K₁_tailε * K₂_tailε + 1
  have hK₁_b : 0 < K₁_bulk := mul_pos (div_pos (Real.rpow_pos_of_pos hb₁_pos _)
    (sub_pos.mpr (Real.one_lt_rpow hb₁_gt (by linarith)))) (Real.rpow_pos_of_pos hb₁_pos _)
  have hK₂_b : 0 < K₂_bulk := mul_pos (div_pos (Real.rpow_pos_of_pos hb₂_pos _)
    (sub_pos.mpr (Real.one_lt_rpow hb₂_gt (by linarith)))) (Real.rpow_pos_of_pos hb₂_pos _)
  have hK₁_0 : 0 < K₁_tail0 :=
    inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hb₁_gt (by linarith)))
  have hK₂_0 : 0 < K₂_tail0 :=
    inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hb₂_gt (by linarith)))
  have hK₁_ε : 0 < K₁_tailε :=
    inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hb₁_gt (by linarith)))
  have hK₂_ε : 0 < K₂_tailε :=
    inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hb₂_gt (by linarith)))
  refine ⟨C, by positivity, fun J N {δ} hδ₀ hδ₁ hJ₀ hJ₁ hJ₂ hJ₃ hJ₄ ↦ ?_⟩
  rcases eq_or_lt_of_le hδ₀ with rfl | hδ_pos
  · simp [hJ₀ rfl, Real.zero_rpow (show α₁ + α₂ - 2 * ε ≠ 0 by linarith)]
  · obtain ⟨M₁, hM₁_lt, hM₁_le⟩ := exists_nat_pow_inv_lt_and_le hb₁ hδ_pos hδ₁
    obtain ⟨M₂, hM₂_lt, hM₂_le⟩ := exists_nat_pow_inv_lt_and_le hb₂ hδ_pos hδ₁
    let f₁ : ℕ → ℝ := fun n ↦ if n ≤ M₁ then (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * (b₁ : ℝ) ^ n * δ else 0
    let g₁ : ℕ → ℝ := fun ℓ ↦ if ℓ ≤ M₂ then (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) * (b₂ : ℝ) ^ ℓ * δ else 0
    let f₂ : ℕ → ℝ := fun n ↦
      if M₁ < n then (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * (b₁ : ℝ) ^ ((0 : ℝ) * (n : ℝ)) else 0
    let g₂ : ℕ → ℝ := fun ℓ ↦
      if M₂ < ℓ then (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) * (b₂ : ℝ) ^ ((0 : ℝ) * (ℓ : ℝ)) else 0
    let f₃ : ℕ → ℝ := fun n ↦
      if M₁ < n then (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * (b₁ : ℝ) ^ (ε * (n : ℝ)) else 0
    let g₃ : ℕ → ℝ := fun ℓ ↦
      if M₂ < ℓ then (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) * (b₂ : ℝ) ^ (ε * (ℓ : ℝ)) else 0
    have hf₁_nn : ∀ n, 0 ≤ f₁ n := fun n ↦ by dsimp [f₁]; split_ifs <;> positivity
    have hg₁_nn : ∀ ℓ, 0 ≤ g₁ ℓ := fun ℓ ↦ by dsimp [g₁]; split_ifs <;> positivity
    have hf₂_nn : ∀ n, 0 ≤ f₂ n := fun n ↦ by dsimp [f₂]; split_ifs <;> positivity
    have hg₂_nn : ∀ ℓ, 0 ≤ g₂ ℓ := fun ℓ ↦ by dsimp [g₂]; split_ifs <;> positivity
    have hf₃_nn : ∀ n, 0 ≤ f₃ n := fun n ↦ by dsimp [f₃]; split_ifs <;> positivity
    have hg₃_nn : ∀ ℓ, 0 ≤ g₃ ℓ := fun ℓ ↦ by dsimp [g₃]; split_ifs <;> positivity
    have hpt : ∀ n ℓ : ℕ,
        (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) * |J n ℓ| ≤
          c₁ * f₁ n * g₁ ℓ + c₂ * f₂ n * g₁ ℓ + c₃ * f₁ n * g₂ ℓ + c₄ * f₃ n * g₃ ℓ := by
      intro n ℓ
      have hw : 0 ≤ (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) := by positivity
      have t1 : 0 ≤ c₁ * f₁ n * g₁ ℓ :=
        mul_nonneg (mul_nonneg (le_max_right _ _) (hf₁_nn n)) (hg₁_nn ℓ)
      have t2 : 0 ≤ c₂ * f₂ n * g₁ ℓ :=
        mul_nonneg (mul_nonneg (le_max_right _ _) (hf₂_nn n)) (hg₁_nn ℓ)
      have t3 : 0 ≤ c₃ * f₁ n * g₂ ℓ :=
        mul_nonneg (mul_nonneg (le_max_right _ _) (hf₁_nn n)) (hg₂_nn ℓ)
      have t4 : 0 ≤ c₄ * f₃ n * g₃ ℓ :=
        mul_nonneg (mul_nonneg (le_max_right _ _) (hf₃_nn n)) (hg₃_nn ℓ)
      rcases le_or_gt n M₁ with hn | hn <;> rcases le_or_gt ℓ M₂ with hℓ | hℓ
      · have hbnd : |J n ℓ| ≤ c₁ * (b₁ : ℝ) ^ n * (b₂ : ℝ) ^ ℓ * δ ^ 2 :=
          (hJ₁ n ℓ).trans (by gcongr; exact le_max_left _ _)
        have hmul := mul_le_mul_of_nonneg_left hbnd hw
        have heq : (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) *
            (c₁ * (b₁ : ℝ) ^ n * (b₂ : ℝ) ^ ℓ * δ ^ 2) = c₁ * f₁ n * g₁ ℓ := by
          simp only [f₁, g₁, hn, hℓ, ↓reduceIte]; ring
        linarith
      · have hbnd : |J n ℓ| ≤ c₃ * (b₁ : ℝ) ^ n * δ :=
          (hJ₃ n ℓ).trans (by gcongr; exact le_max_left _ _)
        have hmul := mul_le_mul_of_nonneg_left hbnd hw
        have heq : (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) *
            (c₃ * (b₁ : ℝ) ^ n * δ) = c₃ * f₁ n * g₂ ℓ := by
          simp only [f₁, g₂, hn, hℓ, ↓reduceIte, zero_mul, Real.rpow_zero]; ring
        linarith
      · have hbnd : |J n ℓ| ≤ c₂ * (b₂ : ℝ) ^ ℓ * δ :=
          (hJ₂ n ℓ).trans (by gcongr; exact le_max_left _ _)
        have hmul := mul_le_mul_of_nonneg_left hbnd hw
        have heq : (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) *
            (c₂ * (b₂ : ℝ) ^ ℓ * δ) = c₂ * f₂ n * g₁ ℓ := by
          simp only [f₂, g₁, hn, hℓ, ↓reduceIte, zero_mul, Real.rpow_zero]; ring
        linarith
      · have hbnd : |J n ℓ| ≤ c₄ * (b₁ : ℝ) ^ (ε * (n : ℝ)) * (b₂ : ℝ) ^ (ε * (ℓ : ℝ)) :=
          (hJ₄ n ℓ).trans (by gcongr; exact le_max_left _ _)
        have hmul := mul_le_mul_of_nonneg_left hbnd hw
        have heq : (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) *
            (c₄ * (b₁ : ℝ) ^ (ε * (n : ℝ)) * (b₂ : ℝ) ^ (ε * (ℓ : ℝ))) = c₄ * f₃ n * g₃ ℓ := by
          simp only [f₃, g₃, hn, hℓ, ↓reduceIte]; ring
        linarith
    have hsum_pt :
        (∑ n ∈ Finset.range (N + 1), ∑ ℓ ∈ Finset.range (N + 1),
            (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) * |J n ℓ|) ≤
          c₁ * (∑ n ∈ Finset.range (N + 1), f₁ n) * (∑ ℓ ∈ Finset.range (N + 1), g₁ ℓ) +
            c₂ * (∑ n ∈ Finset.range (N + 1), f₂ n) * (∑ ℓ ∈ Finset.range (N + 1), g₁ ℓ) +
            c₃ * (∑ n ∈ Finset.range (N + 1), f₁ n) * (∑ ℓ ∈ Finset.range (N + 1), g₂ ℓ) +
            c₄ * (∑ n ∈ Finset.range (N + 1), f₃ n) * (∑ ℓ ∈ Finset.range (N + 1), g₃ ℓ) := by
      refine (Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun ℓ _ ↦ hpt n ℓ).trans_eq ?_
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
    have hδ_le : δ ^ α₁ * δ ^ α₂ ≤ δ ^ (α₁ + α₂ - 2 * ε) := by
      rw [← Real.rpow_add hδ_pos]
      exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ₁ (by linarith)
    have hδ_eq : δ ^ (α₁ - ε) * δ ^ (α₂ - ε) ≤ δ ^ (α₁ + α₂ - 2 * ε) := by
      rw [← Real.rpow_add hδ_pos]; exact le_of_eq (by congr 1; ring)
    have hSf₂ : (∑ n ∈ Finset.range (N + 1), f₂ n) ≤ K₁_tail0 * δ ^ α₁ := by
      have h := sum_tail_le_rpow hb₁ hα₁₀ hM₁_lt N; rw [sub_zero] at h; exact h
    have hSg₂ : (∑ ℓ ∈ Finset.range (N + 1), g₂ ℓ) ≤ K₂_tail0 * δ ^ α₂ := by
      have h := sum_tail_le_rpow hb₂ hα₂₀ hM₂_lt N; rw [sub_zero] at h; exact h
    have hI := mul_quadrant_le (le_max_right C₁ 0) (Finset.sum_nonneg fun ℓ _ ↦ hg₁_nn ℓ)
      hK₁_b.le hK₂_b.le (Real.rpow_nonneg hδ_pos.le _)
      (sum_bulk_le_rpow hb₁ hα₁₀ hα₁₁ hδ_pos hM₁_lt hM₁_le N)
      (sum_bulk_le_rpow hb₂ hα₂₀ hα₂₁ hδ_pos hM₂_lt hM₂_le N) hδ_le
    have hII := mul_quadrant_le (le_max_right C₂ 0) (Finset.sum_nonneg fun ℓ _ ↦ hg₁_nn ℓ)
      hK₁_0.le hK₂_b.le (Real.rpow_nonneg hδ_pos.le _) hSf₂
      (sum_bulk_le_rpow hb₂ hα₂₀ hα₂₁ hδ_pos hM₂_lt hM₂_le N) hδ_le
    have hIII := mul_quadrant_le (le_max_right C₃ 0) (Finset.sum_nonneg fun ℓ _ ↦ hg₂_nn ℓ)
      hK₁_b.le hK₂_0.le (Real.rpow_nonneg hδ_pos.le _)
      (sum_bulk_le_rpow hb₁ hα₁₀ hα₁₁ hδ_pos hM₁_lt hM₁_le N) hSg₂ hδ_le
    have hIV := mul_quadrant_le (le_max_right C₄ 0) (Finset.sum_nonneg fun ℓ _ ↦ hg₃_nn ℓ)
      hK₁_ε.le hK₂_ε.le (Real.rpow_nonneg hδ_pos.le _)
      (sum_tail_le_rpow hb₁ hε₁ hM₁_lt N)
      (sum_tail_le_rpow hb₂ hε₂ hM₂_lt N) hδ_eq
    have hδ_nn : 0 ≤ δ ^ (α₁ + α₂ - 2 * ε) := Real.rpow_nonneg hδ_pos.le _
    dsimp only [C]; linarith

/-- Uniform $(\alpha_1 + \alpha_2 - 2\varepsilon)$-Hölder bound on the absolute double partial sums
of single-mode cosine iterated integrals for $|t - s| \le 1$. -/
theorem exists_double_sum_abs_weierstrassModeIntegral_le {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁)
    (hb₂ : 2 ≤ b₂) {α₁ α₂ ε : ℝ} (hα₁₀ : 0 < α₁) (hα₁₁ : α₁ < 1) (hα₂₀ : 0 < α₂)
    (hα₂₁ : α₂ < 1) (hε₀ : 0 < ε) (hε : ε < min α₁ α₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) {s t : ℝ}, |t - s| ≤ 1 →
      ∑ n ∈ Finset.range (N + 1), ∑ ℓ ∈ Finset.range (N + 1),
        (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) *
          |weierstrassModeIntegral b₁ b₂ n ℓ s t| ≤ C * |t - s| ^ (α₁ + α₂ - 2 * ε) := by
  obtain ⟨C₄, _, hC₄⟩ := exists_abs_weierstrassModeIntegral_le_mul_rpow hb₁ hb₂ hε₀
  obtain ⟨C, hC, hsum⟩ := exists_double_sum_abs_le_rpow hb₁ hb₂ hα₁₀ hα₁₁ hα₂₀ hα₂₁ hε₀ hε
    (Real.pi ^ 2) (2 * Real.pi) (2 * Real.pi) C₄
  refine ⟨C, hC, fun N {s t} hts ↦ hsum (fun n ℓ ↦ weierstrassModeIntegral b₁ b₂ n ℓ s t) N
    (abs_nonneg (t - s)) hts ?_ ?_
    (fun n ℓ ↦ abs_weierstrassModeIntegral_le_mul_abs_sub_right b₁ b₂ n ℓ s t)
    (fun n ℓ ↦ abs_weierstrassModeIntegral_le_mul_abs_sub_left b₁ b₂ n ℓ s t)
    (fun n ℓ ↦ by simpa only [mul_assoc] using hC₄ n ℓ s t)⟩
  · intro h0 n ℓ
    rw [sub_eq_zero.mp (abs_eq_zero.mp h0), weierstrassModeIntegral_self]
  · intro n ℓ; simpa only [sq_abs] using abs_weierstrassModeIntegral_le_sq b₁ b₂ n ℓ s t

/-- Uniform $(\alpha_1 + \alpha_2 - 2\varepsilon)$-Hölder bound on the absolute double partial sums
of single-mode sine iterated integrals for $|t - s| \le 1$. -/
theorem exists_double_sum_abs_weierstrassSinModeIntegral_le {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁)
    (hb₂ : 2 ≤ b₂) {α₁ α₂ ε : ℝ} (hα₁₀ : 0 < α₁) (hα₁₁ : α₁ < 1) (hα₂₀ : 0 < α₂)
    (hα₂₁ : α₂ < 1) (hε₀ : 0 < ε) (hε : ε < min α₁ α₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) {s t : ℝ}, |t - s| ≤ 1 →
      ∑ n ∈ Finset.range (N + 1), ∑ ℓ ∈ Finset.range (N + 1),
        (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) *
          |weierstrassSinModeIntegral b₁ b₂ n ℓ s t| ≤ C * |t - s| ^ (α₁ + α₂ - 2 * ε) := by
  obtain ⟨C₄, _, hC₄⟩ := exists_abs_weierstrassSinModeIntegral_le_mul_rpow hb₁ hb₂ hε₀
  obtain ⟨C, hC, hsum⟩ := exists_double_sum_abs_le_rpow hb₁ hb₂ hα₁₀ hα₁₁ hα₂₀ hα₂₁ hε₀ hε
    (Real.pi ^ 2) (2 * Real.pi) (2 * Real.pi) C₄
  refine ⟨C, hC, fun N {s t} hts ↦ hsum (fun n ℓ ↦ weierstrassSinModeIntegral b₁ b₂ n ℓ s t) N
    (abs_nonneg (t - s)) hts ?_ ?_
    (fun n ℓ ↦ abs_weierstrassSinModeIntegral_le_mul_abs_sub_right b₁ b₂ n ℓ s t)
    (fun n ℓ ↦ abs_weierstrassSinModeIntegral_le_mul_abs_sub_left b₁ b₂ n ℓ s t)
    (fun n ℓ ↦ by simpa only [mul_assoc] using hC₄ n ℓ s t)⟩
  · intro h0 n ℓ
    rw [sub_eq_zero.mp (abs_eq_zero.mp h0), weierstrassSinModeIntegral_self]
  · intro n ℓ; simpa only [sq_abs] using abs_weierstrassSinModeIntegral_le_sq b₁ b₂ n ℓ s t

/-! ### 2. Double-series summability, square partial-sum convergence, and border-strip tail bound -/

private lemma rpow_neg_add_pos_lt_one {b : ℕ} (hb : 2 ≤ b) {α ε' : ℝ} (h : ε' < α) :
    0 < (b : ℝ) ^ (-α + ε') ∧ (b : ℝ) ^ (-α + ε') < 1 := by
  have hb_gt : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  exact ⟨Real.rpow_pos_of_pos (zero_lt_one.trans hb_gt) _,
    Real.rpow_lt_one_of_one_lt_of_neg hb_gt (by linarith)⟩

private lemma abs_weighted_term_le {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂)
    {α₁ α₂ ε' C₄ : ℝ} {J : ℕ → ℕ → ℝ}
    (hJ : ∀ n ℓ, |J n ℓ| ≤ C₄ * (b₁ : ℝ) ^ (ε' * (n : ℝ)) * (b₂ : ℝ) ^ (ε' * (ℓ : ℝ)))
    (p : ℕ × ℕ) :
    |(b₁ : ℝ) ^ (-(p.1 : ℝ) * α₁) * (b₂ : ℝ) ^ (-(p.2 : ℝ) * α₂) * J p.1 p.2| ≤
      max C₄ 0 * (((b₁ : ℝ) ^ (-α₁ + ε')) ^ p.1 * ((b₂ : ℝ) ^ (-α₂ + ε')) ^ p.2) := by
  have hb₁_pos : (0 : ℝ) < (b₁ : ℝ) := by positivity
  have hb₂_pos : (0 : ℝ) < (b₂ : ℝ) := by positivity
  have hw₁_pos : 0 < (b₁ : ℝ) ^ (-(p.1 : ℝ) * α₁) := Real.rpow_pos_of_pos hb₁_pos _
  have hw₂_pos : 0 < (b₂ : ℝ) ^ (-(p.2 : ℝ) * α₂) := Real.rpow_pos_of_pos hb₂_pos _
  rw [abs_mul, abs_mul, abs_of_pos hw₁_pos, abs_of_pos hw₂_pos]
  have hbnd : |J p.1 p.2| ≤ max C₄ 0 * (b₁ : ℝ) ^ (ε' * (p.1 : ℝ)) *
      (b₂ : ℝ) ^ (ε' * (p.2 : ℝ)) :=
    (hJ p.1 p.2).trans (by gcongr; exact le_max_left _ _)
  have hmul := mul_le_mul_of_nonneg_left hbnd (mul_nonneg hw₁_pos.le hw₂_pos.le)
  have hrw₁ : (b₁ : ℝ) ^ (-(p.1 : ℝ) * α₁) * (b₁ : ℝ) ^ (ε' * (p.1 : ℝ)) =
      ((b₁ : ℝ) ^ (-α₁ + ε')) ^ p.1 := by
    rw [← Real.rpow_add hb₁_pos, ← Real.rpow_natCast, ← Real.rpow_mul hb₁_pos.le]
    congr 1; ring
  have hrw₂ : (b₂ : ℝ) ^ (-(p.2 : ℝ) * α₂) * (b₂ : ℝ) ^ (ε' * (p.2 : ℝ)) =
      ((b₂ : ℝ) ^ (-α₂ + ε')) ^ p.2 := by
    rw [← Real.rpow_add hb₂_pos, ← Real.rpow_natCast, ← Real.rpow_mul hb₂_pos.le]
    congr 1; ring
  calc
    (b₁ : ℝ) ^ (-(p.1 : ℝ) * α₁) * (b₂ : ℝ) ^ (-(p.2 : ℝ) * α₂) * |J p.1 p.2| ≤
        (b₁ : ℝ) ^ (-(p.1 : ℝ) * α₁) * (b₂ : ℝ) ^ (-(p.2 : ℝ) * α₂) *
          (max C₄ 0 * (b₁ : ℝ) ^ (ε' * (p.1 : ℝ)) * (b₂ : ℝ) ^ (ε' * (p.2 : ℝ))) := hmul
    _ = max C₄ 0 * (((b₁ : ℝ) ^ (-(p.1 : ℝ) * α₁) * (b₁ : ℝ) ^ (ε' * (p.1 : ℝ))) *
          ((b₂ : ℝ) ^ (-(p.2 : ℝ) * α₂) * (b₂ : ℝ) ^ (ε' * (p.2 : ℝ)))) := by ring
    _ = max C₄ 0 * (((b₁ : ℝ) ^ (-α₁ + ε')) ^ p.1 * ((b₂ : ℝ) ^ (-α₂ + ε')) ^ p.2) := by
      rw [hrw₁, hrw₂]

private lemma tsum_ite_ge_geometric {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (K : ℕ) :
    Summable (fun n : ℕ ↦ if K ≤ n then q ^ n else 0) ∧
      (∑' n : ℕ, if K ≤ n then q ^ n else 0) = q ^ K * (1 - q)⁻¹ := by
  let f : ℕ → ℝ := fun n ↦ if K ≤ n then q ^ n else 0
  have hshift : HasSum (fun n : ℕ ↦ f (n + K)) (q ^ K * (1 - q)⁻¹) := by
    have heq : (fun n : ℕ ↦ f (n + K)) = fun n : ℕ ↦ q ^ K * q ^ n := by
      ext n; simp [f, show K ≤ n + K by omega, pow_add, mul_comm]
    rw [heq]
    exact (hasSum_geometric_of_lt_one hq₀ hq₁).mul_left (q ^ K)
  have hinit : (∑ i ∈ Finset.range K, f i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_range] at hi; simp [f, show ¬ K ≤ i by omega]
  have hfull : HasSum f (q ^ K * (1 - q)⁻¹) := by
    simpa only [hinit, zero_add] using hshift.sum_range_add
  exact ⟨hfull.summable, hfull.tsum_eq⟩

/-- Absolute summability on $\mathbb{N} \times \mathbb{N}$ of a weighted double series
$(n, \ell) \mapsto b_1^{-n \alpha_1} b_2^{-\ell \alpha_2} J(n, \ell)$ satisfying
$|J(n, \ell)| \le C_4 b_1^{\varepsilon' n} b_2^{\varepsilon' \ell}$ for $\varepsilon' <
\min(\alpha_1, \alpha_2)$. -/
theorem summable_mul_rpow_of_abs_le {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂)
    {α₁ α₂ ε' C₄ : ℝ} (hε' : ε' < min α₁ α₂) {J : ℕ → ℕ → ℝ}
    (hJ : ∀ n ℓ, |J n ℓ| ≤ C₄ * (b₁ : ℝ) ^ (ε' * (n : ℝ)) * (b₂ : ℝ) ^ (ε' * (ℓ : ℝ))) :
    Summable (fun p : ℕ × ℕ ↦
      (b₁ : ℝ) ^ (-(p.1 : ℝ) * α₁) * (b₂ : ℝ) ^ (-(p.2 : ℝ) * α₂) * J p.1 p.2) := by
  obtain ⟨hq₁_pos, hq₁_lt⟩ :=
    rpow_neg_add_pos_lt_one hb₁ (lt_of_lt_of_le hε' (min_le_left _ _))
  obtain ⟨hq₂_pos, hq₂_lt⟩ :=
    rpow_neg_add_pos_lt_one hb₂ (lt_of_lt_of_le hε' (min_le_right _ _))
  have hs₁ := summable_geometric_of_lt_one hq₁_pos.le hq₁_lt
  have hs₂ := summable_geometric_of_lt_one hq₂_pos.le hq₂_lt
  refine ((hs₁.mul_of_nonneg hs₂ (fun n ↦ pow_nonneg hq₁_pos.le n)
    (fun ℓ ↦ pow_nonneg hq₂_pos.le ℓ)).mul_left (max C₄ 0)).of_norm_bounded fun p ↦ ?_
  simpa only [Real.norm_eq_abs] using abs_weighted_term_le hb₁ hb₂ hJ p

/-- Uniform border-strip geometric tail bound for weighted double series satisfying
$|J(n, \ell)| \le C_4 b_1^{\varepsilon' n} b_2^{\varepsilon' \ell}$ with $\varepsilon' <
\min(\alpha_1, \alpha_2)$, yielding $C_{\mathrm{tail}} > 0$ independent of $J$ and $N$. -/
theorem exists_tsum_sub_double_sum_le_of_abs_le {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂)
    {α₁ α₂ ε' : ℝ} (hε' : ε' < min α₁ α₂) (C₄ : ℝ) :
    ∃ C_tail : ℝ, 0 < C_tail ∧ ∀ (J : ℕ → ℕ → ℝ),
      (∀ n ℓ, |J n ℓ| ≤ C₄ * (b₁ : ℝ) ^ (ε' * (n : ℝ)) * (b₂ : ℝ) ^ (ε' * (ℓ : ℝ))) →
      ∀ N : ℕ,
        |(∑' p : ℕ × ℕ,
            (b₁ : ℝ) ^ (-(p.1 : ℝ) * α₁) * (b₂ : ℝ) ^ (-(p.2 : ℝ) * α₂) * J p.1 p.2) -
          ∑ n ∈ Finset.range (N + 1), ∑ ℓ ∈ Finset.range (N + 1),
            (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) * J n ℓ| ≤
          C_tail * ((b₁ : ℝ) ^ ((-α₁ + ε') * (N : ℝ)) + (b₂ : ℝ) ^ ((-α₂ + ε') * (N : ℝ))) := by
  obtain ⟨hq₁_pos, hq₁_lt⟩ :=
    rpow_neg_add_pos_lt_one hb₁ (lt_of_lt_of_le hε' (min_le_left _ _))
  obtain ⟨hq₂_pos, hq₂_lt⟩ :=
    rpow_neg_add_pos_lt_one hb₂ (lt_of_lt_of_le hε' (min_le_right _ _))
  set q₁ : ℝ := (b₁ : ℝ) ^ (-α₁ + ε')
  set q₂ : ℝ := (b₂ : ℝ) ^ (-α₂ + ε')
  have h1q₁_pos : 0 < 1 - q₁ := sub_pos.mpr hq₁_lt
  have h1q₂_pos : 0 < 1 - q₂ := sub_pos.mpr hq₂_lt
  let c₄ : ℝ := max C₄ 0
  let C_tail : ℝ := (c₄ + 1) * ((1 - q₁)⁻¹ * (1 - q₂)⁻¹)
  refine ⟨C_tail, by positivity, fun J hJ N ↦ ?_⟩
  let term : ℕ × ℕ → ℝ := fun p ↦
    (b₁ : ℝ) ^ (-(p.1 : ℝ) * α₁) * (b₂ : ℝ) ^ (-(p.2 : ℝ) * α₂) * J p.1 p.2
  have hsum : Summable term := summable_mul_rpow_of_abs_le hb₁ hb₂ hε' hJ
  let S : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have hfin_sum : (∑ n ∈ Finset.range (N + 1), ∑ ℓ ∈ Finset.range (N + 1), term (n, ℓ)) =
      ∑ p ∈ S, term p := (Finset.sum_product ..).symm
  let rem : ℕ × ℕ → ℝ := fun p ↦ if p ∈ S then 0 else term p
  have hrem_sum : Summable rem :=
    hsum.norm.of_norm_bounded fun p ↦ by dsimp [rem]; split_ifs <;> simp
  have hsplit_tsum : (∑' p, term p) - ∑ p ∈ S, term p = ∑' p, rem p := by
    have hfin_ite : Summable (fun p ↦ if p ∈ S then term p else 0) :=
      summable_of_ne_finset_zero (s := S) fun p hp ↦ by simp [hp]
    have hadd := hfin_ite.tsum_add hrem_sum
    have hp_eq : (fun p ↦ (if p ∈ S then term p else 0) + rem p) = term := by
      ext p; dsimp [rem]; split_ifs <;> simp
    have htsum_S : (∑' p, if p ∈ S then term p else 0) = ∑ p ∈ S, term p :=
      (tsum_eq_sum (s := S) fun p hp ↦ by simp [hp]).trans
        (Finset.sum_congr rfl fun p hp ↦ by simp [hp])
    rw [hp_eq, htsum_S] at hadd
    linarith
  rw [hfin_sum, hsplit_tsum]
  obtain ⟨hs₁_tail, htsum₁_tail⟩ := tsum_ite_ge_geometric hq₁_pos.le hq₁_lt (N + 1)
  obtain ⟨hs₂_tail, htsum₂_tail⟩ := tsum_ite_ge_geometric hq₂_pos.le hq₂_lt (N + 1)
  have hs₁ := summable_geometric_of_lt_one hq₁_pos.le hq₁_lt
  have hs₂ := summable_geometric_of_lt_one hq₂_pos.le hq₂_lt
  let strip₁ : ℕ × ℕ → ℝ := fun p ↦ (if N + 1 ≤ p.1 then q₁ ^ p.1 else 0) * q₂ ^ p.2
  let strip₂ : ℕ × ℕ → ℝ := fun p ↦ q₁ ^ p.1 * (if N + 1 ≤ p.2 then q₂ ^ p.2 else 0)
  have hstrip₁_sum : Summable strip₁ :=
    hs₁_tail.mul_of_nonneg hs₂ (fun _ ↦ by dsimp only; split_ifs <;> positivity)
      (fun ℓ ↦ pow_nonneg hq₂_pos.le ℓ)
  have hstrip₂_sum : Summable strip₂ :=
    hs₁.mul_of_nonneg hs₂_tail (fun n ↦ pow_nonneg hq₁_pos.le n)
      (fun _ ↦ by dsimp only; split_ifs <;> positivity)
  have hpt : ∀ p : ℕ × ℕ, ‖rem p‖ ≤ c₄ * strip₁ p + c₄ * strip₂ p := fun p ↦ by
    have hs₁_nn : 0 ≤ c₄ * strip₁ p :=
      mul_nonneg (le_max_right _ _) (mul_nonneg (by split_ifs <;> positivity) (by positivity))
    have hs₂_nn : 0 ≤ c₄ * strip₂ p :=
      mul_nonneg (le_max_right _ _) (mul_nonneg (by positivity) (by split_ifs <;> positivity))
    by_cases hpS : p ∈ S
    · have h0 : rem p = 0 := by simp [rem, hpS]
      rw [h0, norm_zero]; linarith
    · have h0 : rem p = term p := by simp [rem, hpS]
      rw [h0, Real.norm_eq_abs]
      have hterm_le : |term p| ≤ c₄ * (q₁ ^ p.1 * q₂ ^ p.2) := abs_weighted_term_le hb₁ hb₂ hJ p
      simp only [S, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hpS
      rcases hpS with hp₁ | hp₂
      · have heq : strip₁ p = q₁ ^ p.1 * q₂ ^ p.2 := by
          dsimp [strip₁]
          split_ifs with h
          · rfl
          · omega
        rw [← heq] at hterm_le; linarith
      · have heq : strip₂ p = q₁ ^ p.1 * q₂ ^ p.2 := by
          dsimp [strip₂]
          split_ifs with h
          · rfl
          · omega
        rw [← heq] at hterm_le; linarith
  have htsum_strip₁ : (∑' p, strip₁ p) = q₁ ^ (N + 1) * (1 - q₁)⁻¹ * (1 - q₂)⁻¹ := by
    rw [← hs₁_tail.tsum_mul_tsum hs₂ hstrip₁_sum, htsum₁_tail,
      tsum_geometric_of_lt_one hq₂_pos.le hq₂_lt]
  have htsum_strip₂ : (∑' p, strip₂ p) = (1 - q₁)⁻¹ * (q₂ ^ (N + 1) * (1 - q₂)⁻¹) := by
    rw [← hs₁.tsum_mul_tsum hs₂_tail hstrip₂_sum, tsum_geometric_of_lt_one hq₁_pos.le hq₁_lt,
      htsum₂_tail]
  have hrem_le : |∑' p, rem p| ≤
      c₄ * ((1 - q₁)⁻¹ * (1 - q₂)⁻¹) * (q₁ ^ (N + 1) + q₂ ^ (N + 1)) := by
    have h1 : |∑' p, rem p| ≤ ∑' p, ‖rem p‖ := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hrem_sum.norm
    have h2 : (∑' p, ‖rem p‖) ≤ c₄ * (∑' p, strip₁ p) + c₄ * (∑' p, strip₂ p) :=
      (hrem_sum.norm.tsum_le_tsum hpt
        ((hstrip₁_sum.mul_left c₄).add (hstrip₂_sum.mul_left c₄))).trans_eq
        (by rw [(hstrip₁_sum.mul_left c₄).tsum_add (hstrip₂_sum.mul_left c₄), tsum_mul_left,
          tsum_mul_left])
    rw [htsum_strip₁, htsum_strip₂] at h2
    exact (h1.trans h2).trans_eq (by ring)
  have hq₁_pow : q₁ ^ (N + 1) ≤ (b₁ : ℝ) ^ ((-α₁ + ε') * (N : ℝ)) := by
    refine (show q₁ ^ (N + 1) ≤ q₁ ^ N by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq₁_pos.le N) hq₁_lt.le).trans_eq ?_
    rw [← Real.rpow_natCast q₁ N, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ b₁)]
  have hq₂_pow : q₂ ^ (N + 1) ≤ (b₂ : ℝ) ^ ((-α₂ + ε') * (N : ℝ)) := by
    refine (show q₂ ^ (N + 1) ≤ q₂ ^ N by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq₂_pos.le N) hq₂_lt.le).trans_eq ?_
    rw [← Real.rpow_natCast q₂ N, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ b₂)]
  refine hrem_le.trans (mul_le_mul ?_ (add_le_add hq₁_pow hq₂_pow) (by positivity) (by positivity))
  dsimp [C_tail]; gcongr; linarith

/-- Convergence of the square partial sums $\sum_{n=0}^N \sum_{\ell=0}^N b_1^{-n \alpha_1}
b_2^{-\ell \alpha_2} J(n, \ell)$ to the full double series on $\mathbb{N} \times \mathbb{N}$ as
$N \to \infty$. -/
theorem tendsto_double_sum_mul_rpow_of_abs_le {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂)
    {α₁ α₂ ε' C₄ : ℝ} (hε' : ε' < min α₁ α₂) {J : ℕ → ℕ → ℝ}
    (hJ : ∀ n ℓ, |J n ℓ| ≤ C₄ * (b₁ : ℝ) ^ (ε' * (n : ℝ)) * (b₂ : ℝ) ^ (ε' * (ℓ : ℝ))) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), ∑ ℓ ∈ Finset.range (N + 1),
        (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) * J n ℓ)
      Filter.atTop
      (𝓝 (∑' p : ℕ × ℕ,
        (b₁ : ℝ) ^ (-(p.1 : ℝ) * α₁) * (b₂ : ℝ) ^ (-(p.2 : ℝ) * α₂) * J p.1 p.2)) := by
  obtain ⟨hq₁_pos, hq₁_lt⟩ :=
    rpow_neg_add_pos_lt_one hb₁ (lt_of_lt_of_le hε' (min_le_left _ _))
  obtain ⟨hq₂_pos, hq₂_lt⟩ :=
    rpow_neg_add_pos_lt_one hb₂ (lt_of_lt_of_le hε' (min_le_right _ _))
  obtain ⟨C_tail, _, htail⟩ := exists_tsum_sub_double_sum_le_of_abs_le hb₁ hb₂ hε' C₄
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrhs : Filter.Tendsto
      (fun N : ℕ ↦ C_tail * (((b₁ : ℝ) ^ (-α₁ + ε')) ^ N + ((b₂ : ℝ) ^ (-α₂ + ε')) ^ N))
      Filter.atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq₁_pos.le hq₁_lt).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq₂_pos.le hq₂_lt)).const_mul C_tail
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hrhs
  rw [Real.norm_eq_abs, abs_sub_comm]
  simpa only [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ b₁),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ b₂)] using htail J hJ N

/-- Absolute summability of the single-mode cosine iterated integrals weighted by
$b_1^{-n \alpha_1} b_2^{-\ell \alpha_2}$ on $\mathbb{N} \times \mathbb{N}$ for $\alpha_1, \alpha_2 >
0$ and $b_1, b_2 \ge 2$. -/
theorem summable_weierstrassModeIntegral {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (s t : ℝ) :
    Summable (fun p : ℕ × ℕ ↦
      (b₁ : ℝ) ^ (-(p.1 : ℝ) * α₁) * (b₂ : ℝ) ^ (-(p.2 : ℝ) * α₂) *
        weierstrassModeIntegral b₁ b₂ p.1 p.2 s t) := by
  obtain ⟨C₄, _, hC₄⟩ :=
    exists_abs_weierstrassModeIntegral_le_mul_rpow hb₁ hb₂ (half_pos (lt_min hα₁ hα₂))
  exact summable_mul_rpow_of_abs_le hb₁ hb₂ (half_lt_self (lt_min hα₁ hα₂)) fun n ℓ ↦ by
    simpa only [mul_assoc] using hC₄ n ℓ s t

/-- Absolute summability of the single-mode sine iterated integrals weighted by
$b_1^{-n \alpha_1} b_2^{-\ell \alpha_2}$ on $\mathbb{N} \times \mathbb{N}$ for $\alpha_1, \alpha_2 >
0$ and $b_1, b_2 \ge 2$. -/
theorem summable_weierstrassSinModeIntegral {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (s t : ℝ) :
    Summable (fun p : ℕ × ℕ ↦
      (b₁ : ℝ) ^ (-(p.1 : ℝ) * α₁) * (b₂ : ℝ) ^ (-(p.2 : ℝ) * α₂) *
        weierstrassSinModeIntegral b₁ b₂ p.1 p.2 s t) := by
  obtain ⟨C₄, _, hC₄⟩ :=
    exists_abs_weierstrassSinModeIntegral_le_mul_rpow hb₁ hb₂ (half_pos (lt_min hα₁ hα₂))
  exact summable_mul_rpow_of_abs_le hb₁ hb₂ (half_lt_self (lt_min hα₁ hα₂)) fun n ℓ ↦ by
    simpa only [mul_assoc] using hC₄ n ℓ s t

/-- Convergence of the truncated square double sums of weighted cosine mode integrals as
$N \to \infty$ for all $s, t \in \mathbb{R}$. -/
theorem tendsto_double_sum_weierstrassModeIntegral {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (s t : ℝ) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), ∑ ℓ ∈ Finset.range (N + 1),
        (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) *
          weierstrassModeIntegral b₁ b₂ n ℓ s t)
      Filter.atTop
      (𝓝 (∑' p : ℕ × ℕ,
        (b₁ : ℝ) ^ (-(p.1 : ℝ) * α₁) * (b₂ : ℝ) ^ (-(p.2 : ℝ) * α₂) *
          weierstrassModeIntegral b₁ b₂ p.1 p.2 s t)) := by
  obtain ⟨C₄, _, hC₄⟩ :=
    exists_abs_weierstrassModeIntegral_le_mul_rpow hb₁ hb₂ (half_pos (lt_min hα₁ hα₂))
  exact tendsto_double_sum_mul_rpow_of_abs_le hb₁ hb₂ (half_lt_self (lt_min hα₁ hα₂)) fun n ℓ ↦ by
    simpa only [mul_assoc] using hC₄ n ℓ s t

/-- Convergence of the truncated square double sums of weighted sine mode integrals as
$N \to \infty$ for all $s, t \in \mathbb{R}$. -/
theorem tendsto_double_sum_weierstrassSinModeIntegral {b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (s t : ℝ) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), ∑ ℓ ∈ Finset.range (N + 1),
        (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) *
          weierstrassSinModeIntegral b₁ b₂ n ℓ s t)
      Filter.atTop
      (𝓝 (∑' p : ℕ × ℕ,
        (b₁ : ℝ) ^ (-(p.1 : ℝ) * α₁) * (b₂ : ℝ) ^ (-(p.2 : ℝ) * α₂) *
          weierstrassSinModeIntegral b₁ b₂ p.1 p.2 s t)) := by
  obtain ⟨C₄, _, hC₄⟩ :=
    exists_abs_weierstrassSinModeIntegral_le_mul_rpow hb₁ hb₂ (half_pos (lt_min hα₁ hα₂))
  exact tendsto_double_sum_mul_rpow_of_abs_le hb₁ hb₂ (half_lt_self (lt_min hα₁ hα₂)) fun n ℓ ↦ by
    simpa only [mul_assoc] using hC₄ n ℓ s t

/-- Uniform-in-$(s, t)$ border-strip geometric tail bound for the cosine mode double series across
all $N \in \mathbb{N}$ and $s, t \in \mathbb{R}$. -/
theorem exists_tsum_sub_double_sum_weierstrassModeIntegral_le {b₁ b₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂) {α₁ α₂ ε' : ℝ} (hε'₀ : 0 < ε') (hε' : ε' < min α₁ α₂) :
    ∃ C_tail : ℝ, 0 < C_tail ∧ ∀ (N : ℕ) (s t : ℝ),
      |(∑' p : ℕ × ℕ,
          (b₁ : ℝ) ^ (-(p.1 : ℝ) * α₁) * (b₂ : ℝ) ^ (-(p.2 : ℝ) * α₂) *
            weierstrassModeIntegral b₁ b₂ p.1 p.2 s t) -
        ∑ n ∈ Finset.range (N + 1), ∑ ℓ ∈ Finset.range (N + 1),
          (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) *
            weierstrassModeIntegral b₁ b₂ n ℓ s t| ≤
        C_tail * ((b₁ : ℝ) ^ ((-α₁ + ε') * (N : ℝ)) + (b₂ : ℝ) ^ ((-α₂ + ε') * (N : ℝ))) := by
  obtain ⟨C₄, _, hC₄⟩ := exists_abs_weierstrassModeIntegral_le_mul_rpow hb₁ hb₂ hε'₀
  obtain ⟨C_tail, hC_tail, htail⟩ := exists_tsum_sub_double_sum_le_of_abs_le hb₁ hb₂ hε' C₄
  exact ⟨C_tail, hC_tail, fun N s t ↦
    htail (fun n ℓ ↦ weierstrassModeIntegral b₁ b₂ n ℓ s t)
      (fun n ℓ ↦ by simpa only [mul_assoc] using hC₄ n ℓ s t) N⟩

/-- Uniform-in-$(s, t)$ border-strip geometric tail bound for the sine mode double series across
all $N \in \mathbb{N}$ and $s, t \in \mathbb{R}$. -/
theorem exists_tsum_sub_double_sum_weierstrassSinModeIntegral_le {b₁ b₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂) {α₁ α₂ ε' : ℝ} (hε'₀ : 0 < ε') (hε' : ε' < min α₁ α₂) :
    ∃ C_tail : ℝ, 0 < C_tail ∧ ∀ (N : ℕ) (s t : ℝ),
      |(∑' p : ℕ × ℕ,
          (b₁ : ℝ) ^ (-(p.1 : ℝ) * α₁) * (b₂ : ℝ) ^ (-(p.2 : ℝ) * α₂) *
            weierstrassSinModeIntegral b₁ b₂ p.1 p.2 s t) -
        ∑ n ∈ Finset.range (N + 1), ∑ ℓ ∈ Finset.range (N + 1),
          (b₁ : ℝ) ^ (-(n : ℝ) * α₁) * (b₂ : ℝ) ^ (-(ℓ : ℝ) * α₂) *
            weierstrassSinModeIntegral b₁ b₂ n ℓ s t| ≤
        C_tail * ((b₁ : ℝ) ^ ((-α₁ + ε') * (N : ℝ)) + (b₂ : ℝ) ^ ((-α₂ + ε') * (N : ℝ))) := by
  obtain ⟨C₄, _, hC₄⟩ := exists_abs_weierstrassSinModeIntegral_le_mul_rpow hb₁ hb₂ hε'₀
  obtain ⟨C_tail, hC_tail, htail⟩ := exists_tsum_sub_double_sum_le_of_abs_le hb₁ hb₂ hε' C₄
  exact ⟨C_tail, hC_tail, fun N s t ↦
    htail (fun n ℓ ↦ weierstrassSinModeIntegral b₁ b₂ n ℓ s t)
      (fun n ℓ ↦ by simpa only [mul_assoc] using hC₄ n ℓ s t) N⟩

end Papers.arxiv_2304_11646
