module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akira Horiguchi, Li Ma, Botond T. Szabó,
   "Sampling depth trade-off in function estimation under a two-level design", arXiv:2310.02968
   (v1), https://arxiv.org/abs/2310.02968. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02968.EstimatorMSE

/-!
# Frequentist Minimax Upper Bounds for Population and Subject-Specific Estimators

Uniform Sobolev-ball frequentist mean squared error upper bounds for the hierarchical Bayes
posterior mean estimators (`postMeanG`, `postMeanF`) and projection / double-thresholding
estimators (`threshEstG`, `doubleThreshEstF`) in `arXiv:2310.02968v1`, together with the
two-regime threshold characterization for subject-specific estimation, under standard Lean axioms.

## Source correspondence
From `bodytext.tex` and `proofs_v5.tex`:
- Theorem 3 (`\label{thm:upperboundg}`, `bodytext.tex:163-170`): population-level posterior mean
  upper bound (Section S.7, `\ref{sec:proof_ubpostmean_g}`) and projection thresholding upper
  bound (Section S.11, `\ref{sec:proof_ubthresh_g}`).
- Theorem 7 (`\label{thm:upperboundf}`, `bodytext.tex:255-271`): subject-specific posterior mean
  upper bound (Section S.5, `\ref{sec:proof_ubpostmean_f}`), double-thresholding upper bound
  (Section S.9, `\ref{sec:proof_ubthresh_f}`), and two-regime threshold characterization.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_02968

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

/-! ### 1. Elementary real-power, floor, and series helpers -/

private lemma iSup_mem_sobolevEllipsoid_le {ψ : HilbertBasis ℕ ℝ L2Unit} {α R B : ℝ}
    (hB : 0 ≤ B) {f : L2Unit → ℝ} (hf : ∀ gStar ∈ ψ.sobolevEllipsoid α R, f gStar ≤ B) :
    (⨆ gStar ∈ ψ.sobolevEllipsoid α R, f gStar) ≤ B := by
  refine ciSup_le fun gStar ↦ ?_
  by_cases hg : gStar ∈ ψ.sobolevEllipsoid α R
  · rw [ciSup_pos hg]
    exact hf gStar hg
  · rw [ciSup_neg hg, Real.sSup_empty]
    exact hB

private lemma half_le_nat_floor_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    (1 / 2 : ℝ) * x ≤ (Nat.floor x : ℝ) ∧ (Nat.floor x : ℝ) ≤ x := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  refine ⟨?_, Nat.floor_le hx0⟩
  have h1 : 1 ≤ Nat.floor x := (Nat.le_floor_iff hx0).mpr (by exact_mod_cast hx)
  have h1r : (1 : ℝ) ≤ (Nat.floor x : ℝ) := Nat.one_le_cast.mpr h1
  have hlt : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
  linarith

private lemma sum_Ico_le_tsum_nat_add {f : ℕ → ℝ} (hf : Summable f) (hf0 : ∀ k, 0 ≤ f k)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (∑ k ∈ Finset.Ico k₁ k₂, f k) ≤ ∑' k : ℕ, f (k + k₁) := by
  have h1 : (∑ k ∈ Finset.range k₂, f k) ≤ ∑' k : ℕ, f k :=
    hf.sum_le_tsum (Finset.range k₂) (fun k _ ↦ hf0 k)
  rw [← Finset.sum_range_add_sum_Ico f hk, ← hf.sum_add_tsum_nat_add k₁] at h1
  linarith

private lemma rpow_one_div_mul_inv {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    x ^ (1 / (1 + 2 * α)) * x⁻¹ = x ^ (-(2 * α) / (1 + 2 * α)) := by
  have h12 : 1 + 2 * α ≠ 0 := by linarith
  rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]
  congr 1
  field_simp [h12]
  ring

private lemma rpow_one_div_rpow_neg_two {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    (x ^ (1 / (1 + 2 * α))) ^ (-2 * α) = x ^ (-(2 * α) / (1 + 2 * α)) := by
  have h12 : 1 + 2 * α ≠ 0 := by linarith
  rw [← Real.rpow_mul hx.le]
  congr 1
  field_simp [h12]

private lemma rpow_neg_alpha_div_one_add_mul_sq_le {α M u : ℝ} (hα : 0 < α) (hM : 1 ≤ M)
    (hu : 1 ≤ u) :
    u ^ (-2 * α) / (1 + M * u ^ (-1 - 2 * α)) ^ 2 ≤ M ^ (-(2 * α) / (1 + 2 * α)) := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have h12 : 0 < 1 + 2 * α := by linarith
  let T : ℝ := M ^ (1 / (1 + 2 * α))
  have hT_pos : 0 < T := by positivity
  have hlin : u ^ (-α) / (1 + M * u ^ (-1 - 2 * α)) ≤ M ^ (-α / (1 + 2 * α)) := by
    rcases le_or_gt u T with huT | hTu
    · have hden1 : 0 < M * u ^ (-1 - 2 * α) := by positivity
      have hden2 : M * u ^ (-1 - 2 * α) ≤ 1 + M * u ^ (-1 - 2 * α) := by linarith
      have hstep : u ^ (-α) / (1 + M * u ^ (-1 - 2 * α)) ≤ M⁻¹ * u ^ (1 + α) := by
        calc u ^ (-α) / (1 + M * u ^ (-1 - 2 * α))
            ≤ u ^ (-α) / (M * u ^ (-1 - 2 * α)) :=
              div_le_div_of_nonneg_left (by positivity) hden1 hden2
          _ = M⁻¹ * (u ^ (-α) * (u ^ (-1 - 2 * α))⁻¹) := by ring
          _ = M⁻¹ * (u ^ (-α) * u ^ (1 + 2 * α)) := by
              rw [← Real.rpow_neg hu_pos.le, neg_sub, sub_neg_eq_add, add_comm]
          _ = M⁻¹ * u ^ (1 + α) := by
              rw [← Real.rpow_add hu_pos]
              congr 2
              ring
      have hpow : u ^ (1 + α) ≤ T ^ (1 + α) :=
        Real.rpow_le_rpow hu_pos.le huT (by linarith)
      refine hstep.trans ((mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hM_pos.le)).trans ?_)
      dsimp only [T]
      rw [← Real.rpow_mul hM_pos.le, ← Real.rpow_neg_one M, ← Real.rpow_add hM_pos]
      refine le_of_eq (congrArg (fun e : ℝ ↦ M ^ e) ?_)
      field_simp [h12.ne']
      ring
    · have hden2 : 1 ≤ 1 + M * u ^ (-1 - 2 * α) := by
        linarith [show 0 ≤ M * u ^ (-1 - 2 * α) by positivity]
      have hstep : u ^ (-α) / (1 + M * u ^ (-1 - 2 * α)) ≤ u ^ (-α) :=
        div_le_self (by positivity) hden2
      refine hstep.trans ?_
      calc u ^ (-α) ≤ T ^ (-α) :=
            Real.rpow_le_rpow_of_nonpos hT_pos hTu.le (by linarith)
        _ = M ^ (-α / (1 + 2 * α)) := by
            dsimp only [T]
            rw [← Real.rpow_mul hM_pos.le]
            congr 1
            ring
  have hsq := pow_le_pow_left₀ (by positivity) hlin 2
  have hnum : (u ^ (-α)) ^ 2 = u ^ (-2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
    congr 1
    ring
  have hrhs : (M ^ (-α / (1 + 2 * α))) ^ 2 = M ^ (-(2 * α) / (1 + 2 * α)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
    congr 1
    ring
  rwa [div_pow, hnum, hrhs] at hsq

private lemma postMeanG_bias_kernel_le {α αtilde c₁ d₂ m n u : ℝ} (hα : 0 < α)
    (hαtilde : 0 < αtilde) (hc₁ : 0 < c₁) (hm : 1 ≤ m) (hn : 1 ≤ n) (hu : 1 ≤ u)
    {lam_k tlam_k : ℝ} (hlam_lo : c₁ * u ^ (-1 - 2 * α) ≤ lam_k) (htlam_nn : 0 ≤ tlam_k)
    (htlam_hi : tlam_k ≤ d₂ * u ^ (-1 - 2 * αtilde)) :
    ((n * tlam_k + 1) / (n * m * lam_k + n * tlam_k + 1)) ^ 2 * u ^ (-2 * α) ≤
      (max 1 (2 * (max 1 d₂ / c₁) ^ 2) + 2 * c₁⁻¹ ^ 2) *
        (m⁻¹ + (n * m) ^ (-(2 * α) / (1 + 2 * α))) := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  let N : ℝ := n * m
  have hN1 : 1 ≤ N := one_le_mul_of_one_le_of_one_le hn hm
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN1
  have hlam_pos : 0 < lam_k := lt_of_lt_of_le (by positivity) hlam_lo
  let D : ℝ := max 1 d₂
  have hD1 : 1 ≤ D := le_max_left 1 d₂
  let K₁ : ℝ := max 1 (2 * (D / c₁) ^ 2)
  have hK₁_ge1 : 1 ≤ K₁ := le_max_left 1 _
  have hK₁_ge2 : 2 * (D / c₁) ^ 2 ≤ K₁ := le_max_right 1 _
  let C_b : ℝ := K₁ + 2 * c₁⁻¹ ^ 2
  have hCb_ge1 : 1 ≤ C_b := by linarith [show 0 ≤ 2 * c₁⁻¹ ^ 2 by positivity]
  have hfrac_le1 : (n * tlam_k + 1) / (N * lam_k + n * tlam_k + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [show 0 ≤ N * lam_k by positivity]
  have hfrac_sq_le1 : ((n * tlam_k + 1) / (N * lam_k + n * tlam_k + 1)) ^ 2 ≤ 1 := by
    have hsq := pow_le_pow_left₀ (by positivity) hfrac_le1 2
    rwa [one_pow] at hsq
  have hle_u : ((n * tlam_k + 1) / (N * lam_k + n * tlam_k + 1)) ^ 2 * u ^ (-2 * α) ≤
      u ^ (-2 * α) :=
    mul_le_of_le_one_left (by positivity) hfrac_sq_le1
  let T : ℝ := N ^ (1 / (1 + 2 * α))
  have hT_pos : 0 < T := by positivity
  rcases le_or_gt T u with hTu | huT
  · have hu_le : u ^ (-2 * α) ≤ N ^ (-(2 * α) / (1 + 2 * α)) := by
      calc u ^ (-2 * α) ≤ T ^ (-2 * α) :=
            Real.rpow_le_rpow_of_nonpos hT_pos hTu (by linarith)
        _ = N ^ (-(2 * α) / (1 + 2 * α)) := rpow_one_div_rpow_neg_two hN_pos hα
    have hsum_ge : N ^ (-(2 * α) / (1 + 2 * α)) ≤ m⁻¹ + N ^ (-(2 * α) / (1 + 2 * α)) :=
      le_add_of_nonneg_left (inv_nonneg.mpr hm_pos.le)
    exact (hle_u.trans hu_le).trans (le_mul_of_one_le_left (by positivity) hCb_ge1 |>.trans
      (mul_le_mul_of_nonneg_left hsum_ge (by positivity)))
  · have hden_lo : N * (c₁ * u ^ (-1 - 2 * α)) ≤ N * lam_k + n * tlam_k + 1 := by
      have h1 : N * (c₁ * u ^ (-1 - 2 * α)) ≤ N * lam_k :=
        mul_le_mul_of_nonneg_left hlam_lo hN_pos.le
      linarith [show 0 ≤ n * tlam_k by positivity]
    have hden_pos : 0 < N * (c₁ * u ^ (-1 - 2 * α)) := by positivity
    have hfrac_split : (n * tlam_k + 1) / (N * lam_k + n * tlam_k + 1) ≤
        (D / c₁) * m⁻¹ * u ^ (2 * α - 2 * αtilde) + c₁⁻¹ * N⁻¹ * u ^ (1 + 2 * α) := by
      have h1 : (n * tlam_k + 1) / (N * lam_k + n * tlam_k + 1) ≤
          (n * tlam_k) / (N * (c₁ * u ^ (-1 - 2 * α))) + 1 / (N * (c₁ * u ^ (-1 - 2 * α))) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_lo
      have ht_le : tlam_k ≤ D * u ^ (-1 - 2 * αtilde) :=
        htlam_hi.trans (mul_le_mul_of_nonneg_right (le_max_right 1 d₂) (by positivity))
      have hterm1 : (n * tlam_k) / (N * (c₁ * u ^ (-1 - 2 * α))) ≤
          (D / c₁) * m⁻¹ * u ^ (2 * α - 2 * αtilde) := by
        have hrpow_div : u ^ (-1 - 2 * αtilde) / u ^ (-1 - 2 * α) = u ^ (2 * α - 2 * αtilde) := by
          rw [← Real.rpow_sub hu_pos]
          congr 1
          ring
        calc (n * tlam_k) / (N * (c₁ * u ^ (-1 - 2 * α)))
            ≤ (n * (D * u ^ (-1 - 2 * αtilde))) / (N * (c₁ * u ^ (-1 - 2 * α))) := by
              refine div_le_div_of_nonneg_right ?_ hden_pos.le
              exact mul_le_mul_of_nonneg_left ht_le hn_pos.le
          _ = (D / c₁) * m⁻¹ * (u ^ (-1 - 2 * αtilde) / u ^ (-1 - 2 * α)) := by
              dsimp only [N]
              field_simp [hn_pos.ne', hm_pos.ne', hc₁.ne', (by positivity : u ^ (-1 - 2 * α) ≠ 0)]
          _ = (D / c₁) * m⁻¹ * u ^ (2 * α - 2 * αtilde) := by rw [hrpow_div]
      have hterm2 : 1 / (N * (c₁ * u ^ (-1 - 2 * α))) = c₁⁻¹ * N⁻¹ * u ^ (1 + 2 * α) := by
        have hinv : (u ^ (-1 - 2 * α))⁻¹ = u ^ (1 + 2 * α) := by
          rw [← Real.rpow_neg hu_pos.le]
          congr 1
          ring
        calc 1 / (N * (c₁ * u ^ (-1 - 2 * α)))
            = c₁⁻¹ * N⁻¹ * (u ^ (-1 - 2 * α))⁻¹ := by
              field_simp [hN_pos.ne', hc₁.ne', (by positivity : u ^ (-1 - 2 * α) ≠ 0)]
          _ = c₁⁻¹ * N⁻¹ * u ^ (1 + 2 * α) := by rw [hinv]
      linarith
    let A : ℝ := (D / c₁) * m⁻¹ * u ^ (2 * α - 2 * αtilde)
    let B : ℝ := c₁⁻¹ * N⁻¹ * u ^ (1 + 2 * α)
    have hAB_sq : ((n * tlam_k + 1) / (N * lam_k + n * tlam_k + 1)) ^ 2 ≤
        2 * A ^ 2 + 2 * B ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hfrac_split 2
      have h2 : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A - B)]
      exact hsq.trans h2
    have hA_exp : A ^ 2 * u ^ (-2 * α) = (D / c₁) ^ 2 * (m⁻¹ ^ 2 * u ^ (2 * α - 4 * αtilde)) := by
      dsimp only [A]
      have hrp : (u ^ (2 * α - 2 * αtilde)) ^ 2 * u ^ (-2 * α) = u ^ (2 * α - 4 * αtilde) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le, ← Real.rpow_add hu_pos]
        congr 1
        ring
      calc ((D / c₁) * m⁻¹ * u ^ (2 * α - 2 * αtilde)) ^ 2 * u ^ (-2 * α)
          = (D / c₁) ^ 2 * m⁻¹ ^ 2 * ((u ^ (2 * α - 2 * αtilde)) ^ 2 * u ^ (-2 * α)) := by ring
        _ = (D / c₁) ^ 2 * (m⁻¹ ^ 2 * u ^ (2 * α - 4 * αtilde)) := by rw [hrp]; ring
    have hB_exp : B ^ 2 * u ^ (-2 * α) = c₁⁻¹ ^ 2 * (N⁻¹ ^ 2 * u ^ (2 + 2 * α)) := by
      dsimp only [B]
      have hrp : (u ^ (1 + 2 * α)) ^ 2 * u ^ (-2 * α) = u ^ (2 + 2 * α) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le, ← Real.rpow_add hu_pos]
        congr 1
        ring
      calc (c₁⁻¹ * N⁻¹ * u ^ (1 + 2 * α)) ^ 2 * u ^ (-2 * α)
          = c₁⁻¹ ^ 2 * N⁻¹ ^ 2 * ((u ^ (1 + 2 * α)) ^ 2 * u ^ (-2 * α)) := by ring
        _ = c₁⁻¹ ^ 2 * (N⁻¹ ^ 2 * u ^ (2 + 2 * α)) := by rw [hrp]; ring
    have hB_le : N⁻¹ ^ 2 * u ^ (2 + 2 * α) ≤ N ^ (-(2 * α) / (1 + 2 * α)) := by
      have hu2 : u ^ (2 + 2 * α) ≤ T ^ (2 + 2 * α) :=
        Real.rpow_le_rpow hu_pos.le huT.le (by linarith)
      refine (mul_le_mul_of_nonneg_left hu2 (sq_nonneg _)).trans ?_
      dsimp only [T]
      have hN_inv2 : N⁻¹ ^ 2 = N ^ (-2 : ℝ) := by
        rw [← Real.rpow_neg_one N, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
        norm_num
      rw [hN_inv2, ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
      refine le_of_eq (congrArg (fun e : ℝ ↦ N ^ e) ?_)
      have h12 : 1 + 2 * α ≠ 0 := by linarith
      field_simp [h12]
      ring
    let P : ℝ := m⁻¹ ^ 2 * u ^ (2 * α - 4 * αtilde)
    have hP_nn : 0 ≤ P := by positivity
    let Q : ℝ := 2 * c₁⁻¹ ^ 2 * N ^ (-(2 * α) / (1 + 2 * α))
    have hQ_nn : 0 ≤ Q := by positivity
    have hcomb1 : ((n * tlam_k + 1) / (N * lam_k + n * tlam_k + 1)) ^ 2 * u ^ (-2 * α) ≤
        K₁ * u ^ (-2 * α) :=
      hle_u.trans (le_mul_of_one_le_left (by positivity) hK₁_ge1)
    have hcomb2 : ((n * tlam_k + 1) / (N * lam_k + n * tlam_k + 1)) ^ 2 * u ^ (-2 * α) ≤
        K₁ * P + Q := by
      calc ((n * tlam_k + 1) / (N * lam_k + n * tlam_k + 1)) ^ 2 * u ^ (-2 * α)
          ≤ (2 * A ^ 2 + 2 * B ^ 2) * u ^ (-2 * α) :=
            mul_le_mul_of_nonneg_right hAB_sq (by positivity)
        _ = 2 * (A ^ 2 * u ^ (-2 * α)) + 2 * (B ^ 2 * u ^ (-2 * α)) := by ring
        _ = (2 * (D / c₁) ^ 2) * P + 2 * c₁⁻¹ ^ 2 * (N⁻¹ ^ 2 * u ^ (2 + 2 * α)) := by
            rw [hA_exp, hB_exp]; dsimp only [P]; ring
        _ ≤ K₁ * P + Q := by
            refine add_le_add (mul_le_mul_of_nonneg_right hK₁_ge2 hP_nn) ?_
            exact mul_le_mul_of_nonneg_left hB_le (by positivity)
    have hmin_le : min (u ^ (-2 * α)) P ≤ m⁻¹ := by
      let M_min : ℝ := min (u ^ (-2 * α)) P
      have hM_nn : 0 ≤ M_min := le_min (by positivity) hP_nn
      have hsq_le : M_min ^ 2 ≤ (m⁻¹ * u ^ (-2 * αtilde)) ^ 2 := by
        calc M_min ^ 2 = M_min * M_min := sq M_min
          _ ≤ u ^ (-2 * α) * P :=
              mul_le_mul (min_le_left _ _) (min_le_right _ _) hM_nn (by positivity)
          _ = m⁻¹ ^ 2 * (u ^ (-2 * α) * u ^ (2 * α - 4 * αtilde)) := by dsimp only [P]; ring
          _ = m⁻¹ ^ 2 * u ^ (-4 * αtilde) := by
              rw [← Real.rpow_add hu_pos]
              congr 2
              ring
          _ = (m⁻¹ * u ^ (-2 * αtilde)) ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast (u ^ (-2 * αtilde)) 2, ← Real.rpow_mul hu_pos.le]
              congr 2
              ring
      have hprod_nn : 0 ≤ m⁻¹ * u ^ (-2 * αtilde) := by positivity
      have hM_le : M_min ≤ m⁻¹ * u ^ (-2 * αtilde) := by nlinarith
      have hu_at : u ^ (-2 * αtilde) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hu (by linarith)
      exact hM_le.trans (mul_le_of_le_one_right (inv_nonneg.mpr hm_pos.le) hu_at)
    have hmin_bound : ((n * tlam_k + 1) / (N * lam_k + n * tlam_k + 1)) ^ 2 * u ^ (-2 * α) ≤
        K₁ * min (u ^ (-2 * α)) P + Q := by
      rcases le_total (u ^ (-2 * α)) P with hleP | hPle
      · rw [min_eq_left hleP]
        exact hcomb1.trans (le_add_of_nonneg_right hQ_nn)
      · rw [min_eq_right hPle]
        exact hcomb2
    calc ((n * tlam_k + 1) / (N * lam_k + n * tlam_k + 1)) ^ 2 * u ^ (-2 * α)
        ≤ K₁ * min (u ^ (-2 * α)) P + Q := hmin_bound
      _ ≤ K₁ * m⁻¹ + 2 * c₁⁻¹ ^ 2 * N ^ (-(2 * α) / (1 + 2 * α)) :=
          add_le_add_left (mul_le_mul_of_nonneg_left hmin_le (zero_le_one.trans hK₁_ge1)) Q
      _ ≤ C_b * (m⁻¹ + N ^ (-(2 * α) / (1 + 2 * α))) := by
          dsimp only [C_b]
          have hm_inv_nn : 0 ≤ m⁻¹ := inv_nonneg.mpr hm_pos.le
          have hN_pow_nn : 0 ≤ N ^ (-(2 * α) / (1 + 2 * α)) := by positivity
          have h1 : K₁ * m⁻¹ ≤ (K₁ + 2 * c₁⁻¹ ^ 2) * m⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 2 * c₁⁻¹ ^ 2 by positivity])
              hm_inv_nn
          have h2 : 2 * c₁⁻¹ ^ 2 * N ^ (-(2 * α) / (1 + 2 * α)) ≤
              (K₁ + 2 * c₁⁻¹ ^ 2) * N ^ (-(2 * α) / (1 + 2 * α)) :=
            mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ K₁ by positivity]) hN_pow_nn
          linarith

private lemma summable_and_tsum_mul_inner_sq_le {ψ : HilbertBasis ℕ ℝ L2Unit} {α R B : ℝ}
    (hB : 0 ≤ B) {gStar : L2Unit} (hgStar : gStar ∈ ψ.sobolevEllipsoid α R)
    {w : ℕ → ℝ} (hw0 : ∀ k : ℕ, 0 ≤ w k)
    (hw : ∀ k : ℕ, w k * ((k + 1 : ℝ) ^ (-2 * α)) ≤ B) :
    Summable (fun k : ℕ ↦ w k * ⟪ψ k, gStar⟫_ℝ ^ 2) ∧
      (∑' k : ℕ, w k * ⟪ψ k, gStar⟫_ℝ ^ 2) ≤ B * R ^ 2 := by
  rw [ψ.mem_sobolevEllipsoid_iff] at hgStar
  have hpt : ∀ k : ℕ,
      w k * ⟪ψ k, gStar⟫_ℝ ^ 2 ≤ B * (⟪ψ k, gStar⟫_ℝ ^ 2 * ((k + 1 : ℝ) ^ (2 * α))) := by
    intro k
    have hu_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hcancel : ((k + 1 : ℝ) ^ (-2 * α)) * ((k + 1 : ℝ) ^ (2 * α)) = 1 := by
      rw [← Real.rpow_add hu_pos, show -2 * α + 2 * α = (0 : ℝ) by ring, Real.rpow_zero]
    calc w k * ⟪ψ k, gStar⟫_ℝ ^ 2
        = (w k * ((k + 1 : ℝ) ^ (-2 * α))) * (⟪ψ k, gStar⟫_ℝ ^ 2 * ((k + 1 : ℝ) ^ (2 * α))) := by
          calc w k * ⟪ψ k, gStar⟫_ℝ ^ 2
              = w k * 1 * ⟪ψ k, gStar⟫_ℝ ^ 2 := by ring
            _ = w k * (((k + 1 : ℝ) ^ (-2 * α)) * ((k + 1 : ℝ) ^ (2 * α))) *
                  ⟪ψ k, gStar⟫_ℝ ^ 2 := by rw [hcancel]
            _ = (w k * ((k + 1 : ℝ) ^ (-2 * α))) *
                  (⟪ψ k, gStar⟫_ℝ ^ 2 * ((k + 1 : ℝ) ^ (2 * α))) := by ring
      _ ≤ B * (⟪ψ k, gStar⟫_ℝ ^ 2 * ((k + 1 : ℝ) ^ (2 * α))) :=
          mul_le_mul_of_nonneg_right (hw k) (by positivity)
  have hsum_w : Summable (fun k : ℕ ↦ w k * ⟪ψ k, gStar⟫_ℝ ^ 2) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hw0 k) (sq_nonneg _)) hpt (hgStar.1.mul_left B)
  refine ⟨hsum_w, ?_⟩
  calc (∑' k : ℕ, w k * ⟪ψ k, gStar⟫_ℝ ^ 2)
      ≤ ∑' k : ℕ, B * (⟪ψ k, gStar⟫_ℝ ^ 2 * ((k + 1 : ℝ) ^ (2 * α))) :=
          hsum_w.tsum_le_tsum hpt (hgStar.1.mul_left B)
    _ = B * (∑' k : ℕ, ⟪ψ k, gStar⟫_ℝ ^ 2 * ((k + 1 : ℝ) ^ (2 * α))) := tsum_mul_left
    _ ≤ B * R ^ 2 := mul_le_mul_of_nonneg_left hgStar.2 hB

private lemma exists_tsum_tlam_le {αtilde d₂ : ℝ} (hαtilde : 0 < αtilde) :
    ∃ C > 0, ∀ {tlam : ℕ → ℝ≥0} {d₁ : ℝ},
      IsPolyDecay tlam αtilde d₁ d₂ →
      Summable (fun k : ℕ ↦ (tlam k : ℝ)) ∧ (∑' k : ℕ, (tlam k : ℝ)) ≤ C := by
  have hsum_rpow : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-1 - 2 * αtilde))) := by
    simpa only [show -(1 + 2 * αtilde) = -1 - 2 * αtilde by ring] using
      Real.summable_nat_add_one_rpow_neg (by linarith : 1 < 1 + 2 * αtilde)
  let D : ℝ := max 1 d₂
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left 1 d₂)
  have hsum_dom : Summable (fun k : ℕ ↦ D * ((k + 1 : ℝ) ^ (-1 - 2 * αtilde))) :=
    hsum_rpow.mul_left D
  have htsum_nn : 0 ≤ ∑' k : ℕ, ((k + 1 : ℝ) ^ (-1 - 2 * αtilde)) :=
    tsum_nonneg fun _ ↦ by positivity
  refine ⟨D * (∑' k : ℕ, ((k + 1 : ℝ) ^ (-1 - 2 * αtilde))) + 1, by positivity,
    fun {tlam d₁} htlam ↦ ?_⟩
  have hsum_t : Summable (fun k : ℕ ↦ (tlam k : ℝ)) :=
    NNReal.summable_coe.mpr (htlam.summable hαtilde)
  refine ⟨hsum_t, ?_⟩
  have htlam_b := ((isPolyDecay_iff _ _ _ _).mp htlam).2.2
  have hpt : ∀ k : ℕ, (tlam k : ℝ) ≤ D * ((k + 1 : ℝ) ^ (-1 - 2 * αtilde)) := fun k ↦
    (htlam_b k).2.trans (mul_le_mul_of_nonneg_right (le_max_right 1 d₂) (by positivity))
  have hle : (∑' k : ℕ, (tlam k : ℝ)) ≤ D * (∑' k : ℕ, ((k + 1 : ℝ) ^ (-1 - 2 * αtilde))) := by
    calc (∑' k : ℕ, (tlam k : ℝ))
        ≤ ∑' k : ℕ, D * ((k + 1 : ℝ) ^ (-1 - 2 * αtilde)) :=
            hsum_t.tsum_le_tsum hpt hsum_dom
      _ = D * (∑' k : ℕ, ((k + 1 : ℝ) ^ (-1 - 2 * αtilde))) := tsum_mul_left
  linarith

private lemma exists_tsum_tlam_div_le {αtilde d₂ : ℝ} (hαtilde : 0 < αtilde) :
    ∃ C > 0, ∀ {tlam : ℕ → ℝ≥0} {d₁ : ℝ},
      IsPolyDecay tlam αtilde d₁ d₂ →
      ∀ {M : ℝ}, 1 ≤ M →
        Summable (fun k : ℕ ↦ (tlam k : ℝ) / (1 + M * (tlam k : ℝ))) ∧
          (∑' k : ℕ, (tlam k : ℝ) / (1 + M * (tlam k : ℝ))) ≤
            C * M ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by
  obtain ⟨c_up, hc_up, hup⟩ := Real.tsum_rpow_div_one_add_mul_rpow_le hαtilde
  let D : ℝ := max 1 d₂
  have hD1 : 1 ≤ D := le_max_left 1 d₂
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hsum_rpow : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-1 - 2 * αtilde))) := by
    simpa only [show -(1 + 2 * αtilde) = -1 - 2 * αtilde by ring] using
      Real.summable_nat_add_one_rpow_neg (by linarith : 1 < 1 + 2 * αtilde)
  refine ⟨D * c_up, mul_pos hD_pos hc_up, fun {tlam d₁} htlam {M} hM ↦ ?_⟩
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  let r : ℕ → ℝ := fun k ↦ (k + 1 : ℝ) ^ (-1 - 2 * αtilde)
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by dsimp [r]; positivity
  have hsum_r_div : Summable (fun k : ℕ ↦ r k / (1 + M * r k)) :=
    Summable.of_nonneg_of_le (fun k ↦ by positivity)
      (fun k ↦ div_le_self (hr_pos k).le (by linarith [mul_nonneg hM0 (hr_pos k).le]))
      hsum_rpow
  have htlam_b := ((isPolyDecay_iff _ _ _ _).mp htlam).2.2
  have hpt : ∀ k : ℕ, (tlam k : ℝ) / (1 + M * (tlam k : ℝ)) ≤ D * (r k / (1 + M * r k)) := by
    intro k
    have ht_nn : 0 ≤ (tlam k : ℝ) := (tlam k).coe_nonneg
    have ht_le : (tlam k : ℝ) ≤ D * r k :=
      (htlam_b k).2.trans (mul_le_mul_of_nonneg_right (le_max_right 1 d₂) (hr_pos k).le)
    have hden1 : 0 < 1 + M * (tlam k : ℝ) := by linarith [mul_nonneg hM0 ht_nn]
    have hden2 : 0 < 1 + M * r k := by linarith [mul_nonneg hM0 (hr_pos k).le]
    have hmtr : 0 ≤ M * (tlam k : ℝ) * r k := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hden1 hden2]
    nlinarith
  have hsum_t : Summable (fun k : ℕ ↦ (tlam k : ℝ) / (1 + M * (tlam k : ℝ))) :=
    Summable.of_nonneg_of_le
      (fun k ↦ div_nonneg (tlam k).coe_nonneg (by linarith [mul_nonneg hM0 (tlam k).coe_nonneg]))
      hpt (hsum_r_div.mul_left D)
  refine ⟨hsum_t, ?_⟩
  calc (∑' k : ℕ, (tlam k : ℝ) / (1 + M * (tlam k : ℝ)))
      ≤ ∑' k : ℕ, D * (r k / (1 + M * r k)) := hsum_t.tsum_le_tsum hpt (hsum_r_div.mul_left D)
    _ = D * (∑' k : ℕ, r k / (1 + M * r k)) := tsum_mul_left
    _ ≤ D * (c_up * M ^ (-(2 * αtilde) / (1 + 2 * αtilde))) :=
        mul_le_mul_of_nonneg_left (hup hM) hD_pos.le
    _ = (D * c_up) * M ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by ring

/-! ### 2. Population-level minimax upper bounds (Theorem 3) -/

/-- Uniform Sobolev-ball frequentist MSE upper bound for the population posterior mean estimator
`postMeanG` under well-specified polynomial prior decay. -/
theorem upperBound_postMeanG {α R c₁ c₂ αtilde d₁ d₂ : ℝ} (hα : 0 < α) (_hR : 0 ≤ R)
    (hαtilde : 0 < αtilde) {lam : ℕ → ℝ≥0} (hlam : IsPolyDecay lam α c₁ c₂) :
    ∃ C > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 1 ≤ m → 1 ≤ n →
      ∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
        ∫ ω, ‖postMeanG M.ψ lam M.tlam n (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P ≤
          C * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
  obtain ⟨hc₁_pos, hc₁_le, hlam_b⟩ := (isPolyDecay_iff _ _ _ _).mp hlam
  obtain ⟨C_t, hCt_pos, hCt⟩ := exists_tsum_tlam_le (d₂ := d₂) hαtilde
  obtain ⟨C_l, hCl_pos, hCl⟩ :=
    Real.tsum_weighted_rpow_div_le hα hc₁_pos (hc₁_pos.le.trans hc₁_le)
  let C_b : ℝ := max 1 (2 * (max 1 d₂ / c₁) ^ 2) + 2 * c₁⁻¹ ^ 2
  have hCb_nn : 0 ≤ C_b := by positivity
  refine ⟨C_t + C_l + R ^ 2 * C_b, by positivity,
    fun {m n Ω _ P} M hαt hd₁ hd₂ hm hn gStar hgStar ↦ ?_⟩
  have htlam : IsPolyDecay M.tlam αtilde d₁ d₂ := by
    simpa only [hαt, hd₁, hd₂] using M.htlam
  have htlam_b := ((isPolyDecay_iff _ _ _ _).mp htlam).2.2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN1 : (1 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hm
  have hN_cast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
  obtain ⟨hsum_t, htsum_t⟩ := hCt htlam
  obtain ⟨hsum_l, htsum_l⟩ := hCl (fun k ↦ (lam k).coe_nonneg)
    (fun k ↦ (hlam_b k).1) (fun k ↦ (hlam_b k).2) hN1
  have hsum_l' : Summable (fun k : ℕ ↦ (lam k : ℝ) / (1 + (n : ℝ) * (m : ℝ) * (lam k : ℝ))) := by
    simpa only [hN_cast, mul_assoc] using hsum_l
  let w_bias : ℕ → ℝ := fun k ↦
    (((n : ℝ) * (M.tlam k : ℝ) + 1) /
      ((n : ℝ) * (m : ℝ) * (lam k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1)) ^ 2
  have hw_ker : ∀ k : ℕ, w_bias k * ((k + 1 : ℝ) ^ (-2 * α)) ≤
      C_b * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
    intro k
    have hk := postMeanG_bias_kernel_le hα hαtilde hc₁_pos (by exact_mod_cast hm : (1 : ℝ) ≤ m)
      (by exact_mod_cast hn : (1 : ℝ) ≤ n) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      (hlam_b k).1 (M.tlam k).coe_nonneg (htlam_b k).2
    simpa only [w_bias, C_b, hN_cast] using hk
  obtain ⟨hsum_bias, htsum_bias⟩ := summable_and_tsum_mul_inner_sq_le
    (mul_nonneg hCb_nn (by positivity)) hgStar (fun _ ↦ by positivity) hw_ker
  let varTerm : ℕ → ℝ := fun k ↦
    (n : ℝ) * (m : ℝ) * (lam k : ℝ) ^ 2 * ((n : ℝ) * (M.tlam k : ℝ) + 1) /
      ((n : ℝ) * (m : ℝ) * (lam k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1) ^ 2
  have hvar_pt : ∀ k : ℕ, varTerm k ≤
      (m : ℝ)⁻¹ * (M.tlam k : ℝ) + (lam k : ℝ) / (1 + (n : ℝ) * (m : ℝ) * (lam k : ℝ)) := by
    intro k
    have hL : (0 : ℝ) < (lam k : ℝ) := NNReal.coe_pos.mpr (hlam.pos k)
    have hT : (0 : ℝ) ≤ (M.tlam k : ℝ) := (M.tlam k).coe_nonneg
    let D₁ : ℝ := (n : ℝ) * (m : ℝ) * (lam k : ℝ) + (n : ℝ) * (M.tlam k : ℝ) + 1
    have hD₁_pos : 0 < D₁ := by positivity
    have hnmL_le : (n : ℝ) * (m : ℝ) * (lam k : ℝ) ≤ D₁ := by
      dsimp [D₁]
      linarith [show 0 ≤ (n : ℝ) * (M.tlam k : ℝ) by positivity]
    have hstep1 : varTerm k ≤
        ((lam k : ℝ) * (n : ℝ) * (M.tlam k : ℝ)) / D₁ + (lam k : ℝ) / D₁ := by
      have hnum : (n : ℝ) * (m : ℝ) * (lam k : ℝ) ^ 2 * ((n : ℝ) * (M.tlam k : ℝ) + 1) ≤
          D₁ * ((lam k : ℝ) * ((n : ℝ) * (M.tlam k : ℝ) + 1)) := by
        calc (n : ℝ) * (m : ℝ) * (lam k : ℝ) ^ 2 * ((n : ℝ) * (M.tlam k : ℝ) + 1)
            = ((n : ℝ) * (m : ℝ) * (lam k : ℝ)) *
                ((lam k : ℝ) * ((n : ℝ) * (M.tlam k : ℝ) + 1)) := by ring
          _ ≤ D₁ * ((lam k : ℝ) * ((n : ℝ) * (M.tlam k : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right hnmL_le (by positivity)
      calc varTerm k
          ≤ (D₁ * ((lam k : ℝ) * ((n : ℝ) * (M.tlam k : ℝ) + 1))) / D₁ ^ 2 :=
            div_le_div_of_nonneg_right hnum (sq_nonneg D₁)
        _ = ((lam k : ℝ) * (n : ℝ) * (M.tlam k : ℝ) + (lam k : ℝ)) / D₁ := by
            field_simp [hD₁_pos.ne']
        _ = ((lam k : ℝ) * (n : ℝ) * (M.tlam k : ℝ)) / D₁ + (lam k : ℝ) / D₁ := add_div _ _ _
    have hp1 : ((lam k : ℝ) * (n : ℝ) * (M.tlam k : ℝ)) / D₁ ≤ (m : ℝ)⁻¹ * (M.tlam k : ℝ) := by
      rw [div_le_iff₀ hD₁_pos]
      have hmul : (m : ℝ) * (((lam k : ℝ) * (n : ℝ) * (M.tlam k : ℝ))) ≤
          (m : ℝ) * ((m : ℝ)⁻¹ * (M.tlam k : ℝ) * D₁) := by
        have hid : (m : ℝ) * ((m : ℝ)⁻¹ * (M.tlam k : ℝ) * D₁) = (M.tlam k : ℝ) * D₁ := by
          field_simp [hm_pos.ne']
        rw [hid]
        calc (m : ℝ) * ((lam k : ℝ) * (n : ℝ) * (M.tlam k : ℝ))
            = (M.tlam k : ℝ) * ((n : ℝ) * (m : ℝ) * (lam k : ℝ)) := by ring
          _ ≤ (M.tlam k : ℝ) * D₁ := mul_le_mul_of_nonneg_left hnmL_le hT
      exact le_of_mul_le_mul_left hmul hm_pos
    have hp2 : (lam k : ℝ) / D₁ ≤ (lam k : ℝ) / (1 + (n : ℝ) * (m : ℝ) * (lam k : ℝ)) := by
      refine div_le_div_of_nonneg_left hL.le (by positivity) ?_
      dsimp only [D₁]
      linarith [show 0 ≤ (n : ℝ) * (M.tlam k : ℝ) by positivity]
    exact hstep1.trans (add_le_add hp1 hp2)
  have hsum_var : Summable varTerm :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hvar_pt ((hsum_t.mul_left _).add hsum_l')
  have htsum_var : (∑' k : ℕ, varTerm k) ≤
      C_t * (m : ℝ)⁻¹ + C_l * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by
    calc (∑' k : ℕ, varTerm k)
        ≤ ∑' k : ℕ, ((m : ℝ)⁻¹ * (M.tlam k : ℝ) +
            (lam k : ℝ) / (1 + (n : ℝ) * (m : ℝ) * (lam k : ℝ))) :=
            hsum_var.tsum_le_tsum hvar_pt ((hsum_t.mul_left _).add hsum_l')
      _ = (m : ℝ)⁻¹ * (∑' k : ℕ, (M.tlam k : ℝ)) +
            ∑' k : ℕ, (lam k : ℝ) / (1 + (n : ℝ) * (m : ℝ) * (lam k : ℝ)) := by
            rw [hsum_t.mul_left _ |>.tsum_add hsum_l', tsum_mul_left]
      _ ≤ (m : ℝ)⁻¹ * C_t + C_l * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by
            refine add_le_add (mul_le_mul_of_nonneg_left htsum_t (by positivity)) ?_
            simpa only [hN_cast, mul_assoc] using htsum_l
      _ = C_t * (m : ℝ)⁻¹ + C_l * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by ring
  rw [(postMeanG_mse M hm hn (NNReal.summable_coe.mpr (hlam.summable hα)) gStar).2]
  change (∑' k : ℕ, (w_bias k * ⟪M.ψ k, gStar⟫_ℝ ^ 2 + varTerm k)) ≤ _
  rw [hsum_bias.tsum_add hsum_var]
  have hbias_bound : (∑' k : ℕ, w_bias k * ⟪M.ψ k, gStar⟫_ℝ ^ 2) ≤
      (R ^ 2 * C_b) * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
    calc (∑' k : ℕ, w_bias k * ⟪M.ψ k, gStar⟫_ℝ ^ 2)
        ≤ C_b * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) * R ^ 2 :=
            htsum_bias
      _ = (R ^ 2 * C_b) * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by ring
  have hm_inv_nn : 0 ≤ (m : ℝ)⁻¹ := by positivity
  have hN_pow_nn : 0 ≤ ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by positivity
  have hvar1 : C_t * (m : ℝ)⁻¹ ≤ C_t * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hN_pow_nn) hCt_pos.le
  have hvar2 : C_l * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤
      C_l * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hm_inv_nn) hCl_pos.le
  rw [add_mul, add_mul]
  linarith

/-- Supremum Sobolev-ball frequentist MSE upper bound for the population posterior mean estimator
`postMeanG` under well-specified polynomial prior decay. -/
theorem iSup_upperBound_postMeanG {α R c₁ c₂ αtilde d₁ d₂ : ℝ} (hα : 0 < α) (hR : 0 ≤ R)
    (hαtilde : 0 < αtilde) {lam : ℕ → ℝ≥0} (hlam : IsPolyDecay lam α c₁ c₂) :
    ∃ C > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 1 ≤ m → 1 ≤ n →
      (⨆ gStar ∈ M.ψ.sobolevEllipsoid α R,
        ∫ ω, ‖postMeanG M.ψ lam M.tlam n (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P) ≤
        C * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
  obtain ⟨C, hC, hbound⟩ := upperBound_postMeanG hα hR hαtilde hlam
  exact ⟨C, hC, fun M hαt hd₁ hd₂ hm hn ↦
    iSup_mem_sobolevEllipsoid_le (by positivity) (hbound M hαt hd₁ hd₂ hm hn)⟩

/-- Uniform Sobolev-ball frequentist MSE upper bound for the population projection thresholding
estimator `threshEstG` for any threshold `K ≍ (n * m) ^ (1 / (1 + 2 * α))`. -/
theorem upperBound_threshEstG {α R b₁ b₂ αtilde d₁ d₂ : ℝ} (hα : 0 < α) (hR : 0 ≤ R)
    (hb₁ : 0 < b₁) (hb₂ : b₁ ≤ b₂) (hαtilde : 0 < αtilde) :
    ∃ C > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 1 ≤ m → 1 ≤ n →
      ∀ {K : ℕ},
        b₁ * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) ≤ (K : ℝ) →
        (K : ℝ) ≤ b₂ * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) →
        ∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
          ∫ ω, ‖threshEstG M.ψ K (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P ≤
            C * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
  obtain ⟨C_t, hCt_pos, hCt⟩ := exists_tsum_tlam_le (d₂ := d₂) hαtilde
  have hb₂_pos : 0 < b₂ := lt_of_lt_of_le hb₁ hb₂
  refine ⟨C_t + b₂ + b₁ ^ (-2 * α) * R ^ 2, by positivity,
    fun {m n Ω _ P} M hαt hd₁ hd₂ hm hn {K} hK_lo hK_hi gStar hgStar ↦ ?_⟩
  have htlam : IsPolyDecay M.tlam αtilde d₁ d₂ := by
    simpa only [hαt, hd₁, hd₂] using M.htlam
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hn hm)
  have hN_cast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
  obtain ⟨hsum_t, htsum_t⟩ := hCt htlam
  rw [(threshEstG_mse M hm hn K gStar).2]
  have hvar_split : (∑ k ∈ Finset.range K, ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ)) =
      (m : ℝ)⁻¹ * (∑ k ∈ Finset.range K, (M.tlam k : ℝ)) +
        (K : ℝ) * ((n * m : ℕ) : ℝ)⁻¹ := by
    have hterm : ∀ k ∈ Finset.range K,
        ((M.tlam k : ℝ) + (n : ℝ)⁻¹) / (m : ℝ) =
          (m : ℝ)⁻¹ * (M.tlam k : ℝ) + ((n * m : ℕ) : ℝ)⁻¹ := by
      intro k _
      rw [hN_cast, mul_inv]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum_range_le : (∑ k ∈ Finset.range K, (M.tlam k : ℝ)) ≤ C_t :=
    (hsum_t.sum_le_tsum (Finset.range K) (fun k _ ↦ (M.tlam k).coe_nonneg)).trans htsum_t
  have hK_term : (K : ℝ) * ((n * m : ℕ) : ℝ)⁻¹ ≤
      b₂ * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by
    calc (K : ℝ) * ((n * m : ℕ) : ℝ)⁻¹
        ≤ (b₂ * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) * ((n * m : ℕ) : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hK_hi (by positivity)
      _ = b₂ * (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) * ((n * m : ℕ) : ℝ)⁻¹) := by ring
      _ = b₂ * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by
          rw [rpow_one_div_mul_inv hN_pos hα]
  have htail := (M.ψ.tsum_sq_inner_drop_le_of_mem_sobolevEllipsoid hα.le hgStar K).2
  have hK1_ge : b₁ * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) ≤ (K + 1 : ℝ) := by linarith
  have hpow_le : (K + 1 : ℝ) ^ (-2 * α) ≤
      b₁ ^ (-2 * α) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by
    calc (K + 1 : ℝ) ^ (-2 * α)
        ≤ (b₁ * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) ^ (-2 * α) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hK1_ge (by linarith)
      _ = b₁ ^ (-2 * α) * (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) ^ (-2 * α) :=
          Real.mul_rpow hb₁.le (by positivity)
      _ = b₁ ^ (-2 * α) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by
          rw [rpow_one_div_rpow_neg_two hN_pos hα]
  have hbias_bound : (∑' k : ℕ, ⟪M.ψ (k + K), gStar⟫_ℝ ^ 2) ≤
      (b₁ ^ (-2 * α) * R ^ 2) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by
    calc (∑' k : ℕ, ⟪M.ψ (k + K), gStar⟫_ℝ ^ 2)
        ≤ ((K + 1 : ℝ) ^ (-2 * α)) * R ^ 2 := htail
      _ ≤ (b₁ ^ (-2 * α) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) * R ^ 2 :=
          mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hR 2)
      _ = (b₁ ^ (-2 * α) * R ^ 2) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by ring
  rw [hvar_split]
  have hm_inv_nn : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr hm_pos.le
  have hN_pow_nn : 0 ≤ ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by positivity
  have hvar1 : (m : ℝ)⁻¹ * (∑ k ∈ Finset.range K, (M.tlam k : ℝ)) ≤ C_t * (m : ℝ)⁻¹ := by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hsum_range_le hm_inv_nn
  have h1 : C_t * (m : ℝ)⁻¹ ≤
      C_t * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hN_pow_nn) hCt_pos.le
  have h2 : b₂ * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤
      b₂ * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hm_inv_nn) hb₂_pos.le
  have h3 : (b₁ ^ (-2 * α) * R ^ 2) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤
      (b₁ ^ (-2 * α) * R ^ 2) * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hm_inv_nn) (by positivity)
  linarith

/-- Supremum Sobolev-ball frequentist MSE upper bound for the population projection thresholding
estimator `threshEstG`. -/
theorem iSup_upperBound_threshEstG {α R b₁ b₂ αtilde d₁ d₂ : ℝ} (hα : 0 < α) (hR : 0 ≤ R)
    (hb₁ : 0 < b₁) (hb₂ : b₁ ≤ b₂) (hαtilde : 0 < αtilde) :
    ∃ C > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 1 ≤ m → 1 ≤ n →
      ∀ {K : ℕ},
        b₁ * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) ≤ (K : ℝ) →
        (K : ℝ) ≤ b₂ * ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) →
        (⨆ gStar ∈ M.ψ.sobolevEllipsoid α R,
          ∫ ω, ‖threshEstG M.ψ K (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P) ≤
          C * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
  obtain ⟨C, hC, hbound⟩ := upperBound_threshEstG hα hR hb₁ hb₂ hαtilde
  exact ⟨C, hC, fun {m n Ω _ P} M hαt hd₁ hd₂ hm hn {K} hK_lo hK_hi ↦
    iSup_mem_sobolevEllipsoid_le (by positivity) (hbound M hαt hd₁ hd₂ hm hn hK_lo hK_hi)⟩

/-- Uniform Sobolev-ball frequentist MSE upper bound for the population projection thresholding
estimator `threshEstG` at the canonical floor threshold `⌊(n * m) ^ (1 / (1 + 2 * α))⌋`. -/
theorem upperBound_threshEstG_floor {α R αtilde d₁ d₂ : ℝ} (hα : 0 < α) (hR : 0 ≤ R)
    (hαtilde : 0 < αtilde) :
    ∃ C > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 1 ≤ m → 1 ≤ n →
      ∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
        ∫ ω, ‖threshEstG M.ψ (Nat.floor (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))))
            (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P ≤
          C * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
  obtain ⟨C, hC, hbound⟩ := upperBound_threshEstG (b₁ := 1 / 2) (b₂ := 1) (d₁ := d₁) (d₂ := d₂)
    hα hR (by norm_num) (by norm_num) hαtilde
  refine ⟨C, hC, fun {m n Ω _ P} M hαt hd₁ hd₂ hm hn gStar hgStar ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hm
  have hX1 : 1 ≤ ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) := Real.one_le_rpow hN1 (by positivity)
  obtain ⟨hlo, hhi⟩ := half_le_nat_floor_of_one_le hX1
  exact hbound M hαt hd₁ hd₂ hm hn hlo (by simpa only [one_mul] using hhi) gStar hgStar

/-- Supremum Sobolev-ball frequentist MSE upper bound for `threshEstG` at the canonical floor
threshold `⌊(n * m) ^ (1 / (1 + 2 * α))⌋`. -/
theorem iSup_upperBound_threshEstG_floor {α R αtilde d₁ d₂ : ℝ} (hα : 0 < α) (hR : 0 ≤ R)
    (hαtilde : 0 < αtilde) :
    ∃ C > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 1 ≤ m → 1 ≤ n →
      (⨆ gStar ∈ M.ψ.sobolevEllipsoid α R,
        ∫ ω, ‖threshEstG M.ψ (Nat.floor (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))))
          (M.obsMatrix n gStar ω) - gStar‖ ^ 2 ∂P) ≤
        C * ((m : ℝ)⁻¹ + ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
  obtain ⟨C, hC, hbound⟩ := upperBound_threshEstG_floor (d₁ := d₁) (d₂ := d₂) hα hR hαtilde
  exact ⟨C, hC, fun {m n Ω _ P} M hαt hd₁ hd₂ hm hn ↦
    iSup_mem_sobolevEllipsoid_le (by positivity) (hbound M hαt hd₁ hd₂ hm hn)⟩

/-! ### 3. Subject-specific minimax upper bounds and threshold regimes (Theorem 7) -/

/-- Uniform Sobolev-ball frequentist MSE upper bound for the subject-specific posterior mean
estimator `postMeanF` under well-specified polynomial prior decay. -/
theorem upperBound_postMeanF {α R c₁ c₂ αtilde d₁ d₂ : ℝ} (hα : 0 < α) (hR : 0 ≤ R)
    (hαtilde : 0 < αtilde) {lam : ℕ → ℝ≥0} (hlam : IsPolyDecay lam α c₁ c₂) :
    ∃ C > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 1 ≤ m → 1 ≤ n →
      ∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
        ∫ ω, ‖postMeanF M.ψ lam M.tlam n (M.obsMatrix n gStar ω) -
            M.subjOneFunc gStar ω‖ ^ 2 ∂P ≤
          C * (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) +
            (n : ℝ) ^ (-(2 * M.αtilde) / (1 + 2 * M.αtilde))) := by
  obtain ⟨hc₁_pos, hc₁_le, hlam_b⟩ := (isPolyDecay_iff _ _ _ _).mp hlam
  obtain ⟨C_t, hCt_pos, hCt⟩ := exists_tsum_tlam_div_le (d₂ := d₂) hαtilde
  obtain ⟨C_l, hCl_pos, hCl⟩ :=
    Real.tsum_weighted_rpow_div_le hα hc₁_pos (hc₁_pos.le.trans hc₁_le)
  let μ : ℝ := min 1 c₁
  have hμ_pos : 0 < μ := lt_min zero_lt_one hc₁_pos
  let C_b : ℝ := μ⁻¹ ^ 2
  have hCb_nn : 0 ≤ C_b := by positivity
  refine ⟨R ^ 2 * C_b + C_l + C_t, by positivity,
    fun {m n Ω _ P} M hαt hd₁ hd₂ hm hn gStar hgStar ↦ ?_⟩
  have htlam : IsPolyDecay M.tlam αtilde d₁ d₂ := by
    simpa only [hαt, hd₁, hd₂] using M.htlam
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hN1 : (1 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hm
  have hN_cast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
  obtain ⟨hsum_t, htsum_t⟩ := hCt htlam hn1
  have hsum_t' : Summable (fun k : ℕ ↦ (M.tlam k : ℝ) / ((n : ℝ) * (M.tlam k : ℝ) + 1)) := by
    simpa only [add_comm] using hsum_t
  have htsum_t' : (∑' k : ℕ, (M.tlam k : ℝ) / ((n : ℝ) * (M.tlam k : ℝ) + 1)) ≤
      C_t * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by
    simpa only [add_comm] using htsum_t
  obtain ⟨hsum_l, htsum_l⟩ := hCl (fun k ↦ (lam k).coe_nonneg)
    (fun k ↦ (hlam_b k).1) (fun k ↦ (hlam_b k).2) hN1
  have hsum_l' : Summable (fun k : ℕ ↦ (lam k : ℝ) / (1 + (n : ℝ) * (m : ℝ) * (lam k : ℝ))) := by
    simpa only [hN_cast, mul_assoc] using hsum_l
  let w_bias : ℕ → ℝ := fun k ↦
    (1 / ((n : ℝ) * (M.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (lam k : ℝ))) ^ 2
  have hw_ker : ∀ k : ℕ, w_bias k * ((k + 1 : ℝ) ^ (-2 * α)) ≤
      C_b * (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
    intro k
    have hu : (1 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hlam_lo : c₁ * ((k + 1 : ℝ) ^ (-1 - 2 * α)) ≤ (lam k : ℝ) := (hlam_b k).1
    have hden_ge : μ * (1 + ((n * m : ℕ) : ℝ) * ((k + 1 : ℝ) ^ (-1 - 2 * α))) ≤
        (n : ℝ) * (M.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (lam k : ℝ) := by
      have hμ1 : μ ≤ 1 := min_le_left 1 c₁
      have hμc : μ ≤ c₁ := min_le_right 1 c₁
      have hterm : μ * (((n * m : ℕ) : ℝ) * ((k + 1 : ℝ) ^ (-1 - 2 * α))) ≤
          (n : ℝ) * (m : ℝ) * (lam k : ℝ) := by
        rw [hN_cast]
        calc μ * ((n : ℝ) * (m : ℝ) * ((k + 1 : ℝ) ^ (-1 - 2 * α)))
            = (n : ℝ) * (m : ℝ) * (μ * ((k + 1 : ℝ) ^ (-1 - 2 * α))) := by ring
          _ ≤ (n : ℝ) * (m : ℝ) * (c₁ * ((k + 1 : ℝ) ^ (-1 - 2 * α))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hμc (by positivity)) (by positivity)
          _ ≤ (n : ℝ) * (m : ℝ) * (lam k : ℝ) :=
              mul_le_mul_of_nonneg_left hlam_lo (by positivity)
      linarith [mul_add μ 1 (((n * m : ℕ) : ℝ) * ((k + 1 : ℝ) ^ (-1 - 2 * α))),
        show 0 ≤ (n : ℝ) * (M.tlam k : ℝ) by positivity]
    have hden_sm : 0 < μ * (1 + ((n * m : ℕ) : ℝ) * ((k + 1 : ℝ) ^ (-1 - 2 * α))) := by
      positivity
    have hfrac : 1 / ((n : ℝ) * (M.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (lam k : ℝ)) ≤
        μ⁻¹ * (1 / (1 + ((n * m : ℕ) : ℝ) * ((k + 1 : ℝ) ^ (-1 - 2 * α)))) := by
      have hinv : (μ * (1 + ((n * m : ℕ) : ℝ) * ((k + 1 : ℝ) ^ (-1 - 2 * α))))⁻¹ =
          μ⁻¹ * (1 + ((n * m : ℕ) : ℝ) * ((k + 1 : ℝ) ^ (-1 - 2 * α)))⁻¹ := by
        rw [mul_inv_rev, mul_comm]
      calc 1 / ((n : ℝ) * (M.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (lam k : ℝ))
          ≤ 1 / (μ * (1 + ((n * m : ℕ) : ℝ) * ((k + 1 : ℝ) ^ (-1 - 2 * α)))) :=
            div_le_div_of_nonneg_left zero_le_one hden_sm hden_ge
        _ = μ⁻¹ * (1 / (1 + ((n * m : ℕ) : ℝ) * ((k + 1 : ℝ) ^ (-1 - 2 * α)))) := by
            rw [one_div, one_div, hinv]
    have hsq := pow_le_pow_left₀ (by positivity) hfrac 2
    have hrp := rpow_neg_alpha_div_one_add_mul_sq_le hα hN1 hu
    have hprod : (μ⁻¹ * (1 / (1 + ((n * m : ℕ) : ℝ) * ((k + 1 : ℝ) ^ (-1 - 2 * α))))) ^ 2 *
        ((k + 1 : ℝ) ^ (-2 * α)) =
        C_b * (((k + 1 : ℝ) ^ (-2 * α)) /
          (1 + ((n * m : ℕ) : ℝ) * ((k + 1 : ℝ) ^ (-1 - 2 * α))) ^ 2) := by
      dsimp only [C_b]
      rw [one_div, div_eq_mul_inv, ← inv_pow]
      ring
    exact (mul_le_mul_of_nonneg_right hsq (by positivity)).trans
      (hprod ▸ mul_le_mul_of_nonneg_left hrp hCb_nn)
  obtain ⟨hsum_bias, htsum_bias⟩ := summable_and_tsum_mul_inner_sq_le
    (mul_nonneg hCb_nn (by positivity)) hgStar (fun _ ↦ by positivity) hw_ker
  let shrink : ℕ → ℝ := fun k ↦
    (n : ℝ) * (m : ℝ) * (lam k : ℝ) ^ 2 /
      (((n : ℝ) * (M.tlam k : ℝ) + 1) *
        ((n : ℝ) * (M.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (lam k : ℝ)) ^ 2)
  have hshrink_pt : ∀ k : ℕ, shrink k ≤
      (lam k : ℝ) / (1 + (n : ℝ) * (m : ℝ) * (lam k : ℝ)) := by
    intro k
    have hL : (0 : ℝ) < (lam k : ℝ) := NNReal.coe_pos.mpr (hlam.pos k)
    have hT : (0 : ℝ) ≤ (M.tlam k : ℝ) := (M.tlam k).coe_nonneg
    have hnm_pos : (0 : ℝ) < (n : ℝ) * (m : ℝ) := by positivity
    let D₁ : ℝ := (n : ℝ) * (M.tlam k : ℝ) + 1
    let D₂ : ℝ := (n : ℝ) * (M.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (lam k : ℝ)
    have hD₁ : 1 ≤ D₁ := by dsimp [D₁]; linarith [show 0 ≤ (n : ℝ) * (M.tlam k : ℝ) by positivity]
    have hD₂_a : (n : ℝ) * (m : ℝ) * (lam k : ℝ) ≤ D₂ := by dsimp [D₂]; linarith
    have hD₂_b : 1 + (n : ℝ) * (m : ℝ) * (lam k : ℝ) ≤ D₂ := by
      dsimp [D₂]; linarith [show 0 ≤ (n : ℝ) * (M.tlam k : ℝ) by positivity]
    have hden_le : ((n : ℝ) * (m : ℝ) * (lam k : ℝ)) *
        (1 + (n : ℝ) * (m : ℝ) * (lam k : ℝ)) ≤ D₁ * D₂ ^ 2 := by
      calc ((n : ℝ) * (m : ℝ) * (lam k : ℝ)) * (1 + (n : ℝ) * (m : ℝ) * (lam k : ℝ))
          = 1 * ((n : ℝ) * (m : ℝ) * (lam k : ℝ)) * (1 + (n : ℝ) * (m : ℝ) * (lam k : ℝ)) := by
              ring
        _ ≤ D₁ * D₂ * D₂ := by
            have h12 : 1 * ((n : ℝ) * (m : ℝ) * (lam k : ℝ)) ≤ D₁ * D₂ :=
              mul_le_mul hD₁ hD₂_a (by positivity) (by positivity)
            exact mul_le_mul h12 hD₂_b (by positivity) (by positivity)
        _ = D₁ * D₂ ^ 2 := by ring
    have hden_sm : 0 < ((n : ℝ) * (m : ℝ) * (lam k : ℝ)) *
        (1 + (n : ℝ) * (m : ℝ) * (lam k : ℝ)) := by positivity
    calc shrink k
        ≤ ((n : ℝ) * (m : ℝ) * (lam k : ℝ) ^ 2) /
            (((n : ℝ) * (m : ℝ) * (lam k : ℝ)) * (1 + (n : ℝ) * (m : ℝ) * (lam k : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) hden_sm hden_le
      _ = (lam k : ℝ) / (1 + (n : ℝ) * (m : ℝ) * (lam k : ℝ)) := by
          field_simp [hnm_pos.ne', hL.ne',
            (by positivity : 1 + (n : ℝ) * (m : ℝ) * (lam k : ℝ) ≠ 0)]
  have hsum_shrink : Summable shrink :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hshrink_pt hsum_l'
  have htsum_shrink : (∑' k : ℕ, shrink k) ≤
    C_l * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by
    calc (∑' k : ℕ, shrink k)
        ≤ ∑' k : ℕ, (lam k : ℝ) / (1 + (n : ℝ) * (m : ℝ) * (lam k : ℝ)) :=
          hsum_shrink.tsum_le_tsum hshrink_pt hsum_l'
      _ ≤ C_l * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by
          simpa only [hN_cast, mul_assoc] using htsum_l
  rw [(postMeanF_mse M hm hn (NNReal.summable_coe.mpr (hlam.summable hα))
    (NNReal.summable_coe.mpr (M.htlam.summable M.hαtilde)) gStar).2]
  have hcongr : (∑' k : ℕ,
      ((1 / ((n : ℝ) * (M.tlam k : ℝ) + 1 + (n : ℝ) * (m : ℝ) * (lam k : ℝ))) ^ 2 *
        ⟪M.ψ k, gStar⟫_ℝ ^ 2 + postMeanFNoiseTerm lam M.tlam M.tlam m n k)) =
      ∑' k : ℕ, (w_bias k * ⟪M.ψ k, gStar⟫_ℝ ^ 2 +
        ((M.tlam k : ℝ) / ((n : ℝ) * (M.tlam k : ℝ) + 1) + shrink k)) := by
    refine tsum_congr fun k ↦ ?_
    rw [postMeanFNoiseTerm_wellSpecified lam M.tlam hm hn k]
  rw [hcongr]
  change (∑' k : ℕ, (w_bias k * ⟪M.ψ k, gStar⟫_ℝ ^ 2 +
      ((M.tlam k : ℝ) / ((n : ℝ) * (M.tlam k : ℝ) + 1) + shrink k))) ≤ _
  rw [hsum_bias.tsum_add (hsum_t'.add hsum_shrink), hsum_t'.tsum_add hsum_shrink]
  have hbias_bound : (∑' k : ℕ, w_bias k * ⟪M.ψ k, gStar⟫_ℝ ^ 2) ≤
      (R ^ 2 * C_b) * (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by
    calc (∑' k : ℕ, w_bias k * ⟪M.ψ k, gStar⟫_ℝ ^ 2)
        ≤ C_b * (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) * R ^ 2 := htsum_bias
      _ = (R ^ 2 * C_b) * (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) := by ring
  have hN_pow_nn : 0 ≤ ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by positivity
  have hn_pow_nn : 0 ≤ (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by positivity
  have h1 : (R ^ 2 * C_b) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤
      (R ^ 2 * C_b) * (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) +
        (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde))) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hn_pow_nn)
      (mul_nonneg (pow_nonneg hR 2) hCb_nn)
  have h2 : C_l * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤
      C_l * (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) +
        (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde))) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hn_pow_nn) hCl_pos.le
  have h3 : C_t * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) ≤
      C_t * (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) +
        (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde))) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hN_pow_nn) hCt_pos.le
  rw [hαt]
  rw [add_mul, add_mul]
  linarith

/-- Supremum Sobolev-ball frequentist MSE upper bound for the subject-specific posterior mean
estimator `postMeanF` under well-specified polynomial prior decay. -/
theorem iSup_upperBound_postMeanF {α R c₁ c₂ αtilde d₁ d₂ : ℝ} (hα : 0 < α) (hR : 0 ≤ R)
    (hαtilde : 0 < αtilde) {lam : ℕ → ℝ≥0} (hlam : IsPolyDecay lam α c₁ c₂) :
    ∃ C > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 1 ≤ m → 1 ≤ n →
      (⨆ gStar ∈ M.ψ.sobolevEllipsoid α R,
        ∫ ω, ‖postMeanF M.ψ lam M.tlam n (M.obsMatrix n gStar ω) -
          M.subjOneFunc gStar ω‖ ^ 2 ∂P) ≤
        C * (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) +
          (n : ℝ) ^ (-(2 * M.αtilde) / (1 + 2 * M.αtilde))) := by
  obtain ⟨C, hC, hbound⟩ := upperBound_postMeanF hα hR hαtilde hlam
  exact ⟨C, hC, fun {m n Ω _ P} M hαt hd₁ hd₂ hm hn ↦
    iSup_mem_sobolevEllipsoid_le (by positivity) (hbound M hαt hd₁ hd₂ hm hn)⟩

/-- Uniform Sobolev-ball frequentist MSE upper bound for the subject-specific double-thresholding
estimator `doubleThreshEstF` for thresholds `k₁ ≍ n ^ (1 / (1 + 2 * M.αtilde))` and
`k₂ ≍ max k₁ ((n * m) ^ (1 / (1 + 2 * α)))`. -/
theorem upperBound_doubleThreshEstF {α R a₁ a₂ b₁ b₂ αtilde d₁ d₂ : ℝ} (hα : 0 < α)
    (_hR : 0 ≤ R) (ha₁ : 0 < a₁) (ha₂ : a₁ ≤ a₂) (hb₁ : 0 < b₁) (hb₂ : b₁ ≤ b₂)
    (hαtilde : 0 < αtilde) :
    ∃ C > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 2 ≤ m → 1 ≤ n →
      ∀ {k₁ k₂ : ℕ},
        a₁ * (n : ℝ) ^ (1 / (1 + 2 * M.αtilde)) ≤ (k₁ : ℝ) →
        (k₁ : ℝ) ≤ a₂ * (n : ℝ) ^ (1 / (1 + 2 * M.αtilde)) →
        b₁ * max (k₁ : ℝ) (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) ≤ (k₂ : ℝ) →
        (k₂ : ℝ) ≤ b₂ * max (k₁ : ℝ) (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) →
        ∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
          ∫ ω, ‖doubleThreshEstF M.ψ k₁ k₂ (M.obsMatrix n gStar ω) -
              M.subjOneFunc gStar ω‖ ^ 2 ∂P ≤
            C * (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) +
              (n : ℝ) ^ (-(2 * M.αtilde) / (1 + 2 * M.αtilde))) := by
  have ha₂_pos : 0 < a₂ := lt_of_lt_of_le ha₁ ha₂
  have hb₂_pos : 0 < b₂ := lt_of_lt_of_le hb₁ hb₂
  let D : ℝ := max 1 d₂
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left 1 d₂)
  let C_tail : ℝ := D * (1 + (2 * αtilde)⁻¹) * a₁ ^ (-2 * αtilde)
  have hCtail_nn : 0 ≤ C_tail := by positivity
  let C_total : ℝ := a₂ + 3 * C_tail + 2 * b₂ * max a₂ 1 + b₁ ^ (-2 * α) * R ^ 2
  refine ⟨C_total, by positivity,
    fun {m n Ω _ P} M hαt hd₁ hd₂ hm hn {k₁ k₂} hk₁_lo hk₁_hi hk₂_lo hk₂_hi gStar hgStar ↦ ?_⟩
  rw [hαt] at hk₁_lo hk₁_hi ⊢
  have htlam : IsPolyDecay M.tlam αtilde d₁ d₂ := by
    simpa only [hαt, hd₁, hd₂] using M.htlam
  have htlam_b := ((isPolyDecay_iff _ _ _ _).mp htlam).2.2
  have hm0 : 0 < m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hn hm0)
  have hN_cast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
  let X₁ : ℝ := (n : ℝ) ^ (1 / (1 + 2 * αtilde))
  let X₂ : ℝ := ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))
  have hX₁_pos : 0 < X₁ := by positivity
  have hX₂_pos : 0 < X₂ := by positivity
  have hk₁_div : (k₁ : ℝ) / (n : ℝ) ≤ a₂ * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by
    calc (k₁ : ℝ) / (n : ℝ)
        ≤ (a₂ * X₁) * (n : ℝ)⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hk₁_hi (by positivity)
      _ = a₂ * (X₁ * (n : ℝ)⁻¹) := by ring
      _ = a₂ * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by
          dsimp only [X₁]
          rw [rpow_one_div_mul_inv hn_pos hαtilde]
  have htlam_tail_bound : ∀ K : ℕ, a₁ * X₁ ≤ (K + 1 : ℝ) →
      (∑' k : ℕ, (M.tlam (k + K) : ℝ)) ≤ C_tail * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by
    intro K hK1
    have hsum_shift : Summable (fun k : ℕ ↦ (M.tlam (k + K) : ℝ)) :=
      (summable_nat_add_iff K).mpr M.summable_tlam
    have hsum_rpow : Summable (fun k : ℕ ↦ ((k + K + 1 : ℝ) ^ (-(1 + 2 * αtilde)))) := by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
        (summable_nat_add_iff K).mpr
          (Real.summable_nat_add_one_rpow_neg (by linarith : 1 < 1 + 2 * αtilde))
    have hpt : ∀ k : ℕ, (M.tlam (k + K) : ℝ) ≤ D * ((k + K + 1 : ℝ) ^ (-(1 + 2 * αtilde))) := by
      intro k
      have h1 := (htlam_b (k + K)).2.trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 d₂) (by positivity))
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc,
        show -1 - 2 * αtilde = -(1 + 2 * αtilde) by ring] using h1
    have htsum_rpow := Real.tsum_nat_add_rpow_neg_le (by linarith : 1 < 1 + 2 * αtilde) K
    have hpow : (K + 1 : ℝ) ^ (1 - (1 + 2 * αtilde)) ≤
        a₁ ^ (-2 * αtilde) * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by
      rw [show (1 - (1 + 2 * αtilde) : ℝ) = -2 * αtilde by ring]
      calc (K + 1 : ℝ) ^ (-2 * αtilde)
          ≤ (a₁ * X₁) ^ (-2 * αtilde) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hK1 (by linarith)
        _ = a₁ ^ (-2 * αtilde) * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by
            rw [Real.mul_rpow ha₁.le hX₁_pos.le]
            dsimp only [X₁]
            rw [rpow_one_div_rpow_neg_two hn_pos hαtilde]
    calc (∑' k : ℕ, (M.tlam (k + K) : ℝ))
        ≤ ∑' k : ℕ, D * ((k + K + 1 : ℝ) ^ (-(1 + 2 * αtilde))) :=
          hsum_shift.tsum_le_tsum hpt (hsum_rpow.mul_left D)
      _ = D * (∑' k : ℕ, ((k + K + 1 : ℝ) ^ (-(1 + 2 * αtilde)))) := tsum_mul_left
      _ ≤ D * ((1 + (1 + 2 * αtilde - 1)⁻¹) * ((K + 1 : ℝ) ^ (1 - (1 + 2 * αtilde)))) :=
          mul_le_mul_of_nonneg_left htsum_rpow hD_pos.le
      _ ≤ D * ((1 + (2 * αtilde)⁻¹) *
            (a₁ ^ (-2 * αtilde) * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)))) := by
          rw [show (1 + 2 * αtilde - 1 : ℝ) = 2 * αtilde by ring]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) hD_pos.le
      _ = C_tail * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by dsimp only [C_tail]; ring
  have hsobolev_tail : ∀ K : ℕ, b₁ * X₂ ≤ (K + 1 : ℝ) →
      (∑' k : ℕ, ⟪M.ψ (k + K), gStar⟫_ℝ ^ 2) ≤
        (b₁ ^ (-2 * α) * R ^ 2) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by
    intro K hK1
    have htail := (M.ψ.tsum_sq_inner_drop_le_of_mem_sobolevEllipsoid hα.le hgStar K).2
    have hpow : (K + 1 : ℝ) ^ (-2 * α) ≤
        b₁ ^ (-2 * α) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by
      calc (K + 1 : ℝ) ^ (-2 * α)
          ≤ (b₁ * X₂) ^ (-2 * α) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hK1 (by linarith)
        _ = b₁ ^ (-2 * α) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by
            rw [Real.mul_rpow hb₁.le hX₂_pos.le]
            dsimp only [X₂]
            rw [rpow_one_div_rpow_neg_two hN_pos hα]
    calc (∑' k : ℕ, ⟪M.ψ (k + K), gStar⟫_ℝ ^ 2)
        ≤ ((K + 1 : ℝ) ^ (-2 * α)) * R ^ 2 := htail
      _ ≤ (b₁ ^ (-2 * α) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α))) * R ^ 2 :=
          mul_le_mul_of_nonneg_right hpow (sq_nonneg R)
      _ = (b₁ ^ (-2 * α) * R ^ 2) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by ring
  have hN_pow_nn : 0 ≤ ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by positivity
  have hn_pow_nn : 0 ≤ (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by positivity
  have hb₁X₂_le_k₂ : b₁ * X₂ ≤ (k₂ : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_right (k₁ : ℝ) X₂) hb₁.le).trans hk₂_lo
  rcases le_or_gt k₁ k₂ with hk₁₂ | hk₂₁
  · rw [(doubleThreshEstF_mse M hm hn hk₁₂ gStar).2]
    have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm1_ge1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by linarith
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by linarith
    have hcoeff_le2 : 1 + ((m - 1 : ℕ) : ℝ)⁻¹ ≤ 2 := by
      have hinv1 : ((m - 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1_ge1
      linarith
    have hinv_le : ((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹ ≤ 2 * ((n * m : ℕ) : ℝ)⁻¹ := by
      have hm1_inv : ((m - 1 : ℕ) : ℝ)⁻¹ ≤ 2 * (m : ℝ)⁻¹ := by
        rw [show 2 * (m : ℝ)⁻¹ = 2 / (m : ℝ) by ring, inv_eq_one_div,
          div_le_div_iff₀ hm1_pos hm_pos]
        linarith
      calc ((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹
          = (n : ℝ)⁻¹ * ((m - 1 : ℕ) : ℝ)⁻¹ := mul_inv _ _
        _ ≤ (n : ℝ)⁻¹ * (2 * (m : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hm1_inv (by positivity)
        _ = 2 * ((n * m : ℕ) : ℝ)⁻¹ := by rw [hN_cast, mul_inv]; ring
    have hmid_split : (∑ k ∈ Finset.Ico k₁ k₂,
        ((M.tlam k : ℝ) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹) +
          (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹))) ≤
        2 * (∑ k ∈ Finset.Ico k₁ k₂, (M.tlam k : ℝ)) +
          2 * (k₂ : ℝ) * ((n * m : ℕ) : ℝ)⁻¹ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have h1 : (∑ k ∈ Finset.Ico k₁ k₂, (M.tlam k : ℝ)) * (1 + ((m - 1 : ℕ) : ℝ)⁻¹) ≤
          2 * (∑ k ∈ Finset.Ico k₁ k₂, (M.tlam k : ℝ)) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hcoeff_le2
          (Finset.sum_nonneg fun k _ ↦ (M.tlam k).coe_nonneg)
      have h2 : ((k₂ - k₁ : ℕ) : ℝ) * (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹) ≤
          2 * (k₂ : ℝ) * ((n * m : ℕ) : ℝ)⁻¹ := by
        have hksub : ((k₂ - k₁ : ℕ) : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr (Nat.sub_le k₂ k₁)
        calc ((k₂ - k₁ : ℕ) : ℝ) * (((n : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹)
            ≤ (k₂ : ℝ) * (2 * ((n * m : ℕ) : ℝ)⁻¹) :=
              mul_le_mul hksub hinv_le (by positivity) (Nat.cast_nonneg k₂)
          _ = 2 * (k₂ : ℝ) * ((n * m : ℕ) : ℝ)⁻¹ := by ring
      exact add_le_add h1 h2
    have hIco_tlam : (∑ k ∈ Finset.Ico k₁ k₂, (M.tlam k : ℝ)) ≤
        C_tail * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by
      refine (sum_Ico_le_tsum_nat_add M.summable_tlam
        (fun k ↦ (M.tlam k).coe_nonneg) hk₁₂).trans ?_
      exact htlam_tail_bound k₁ (by linarith)
    have hk₂_term : 2 * (k₂ : ℝ) * ((n * m : ℕ) : ℝ)⁻¹ ≤
        (2 * b₂ * max a₂ 1) * (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) +
          (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde))) := by
      have hmax_le : max (k₁ : ℝ) X₂ ≤ (max a₂ 1) * (X₁ + X₂) := by
        refine max_le ?_ ?_
        · exact hk₁_hi.trans (mul_le_mul (le_max_left a₂ 1)
            (le_add_of_nonneg_right hX₂_pos.le) hX₁_pos.le (by positivity))
        · calc X₂ = 1 * X₂ := (one_mul X₂).symm
            _ ≤ (max a₂ 1) * (X₁ + X₂) :=
                mul_le_mul (le_max_right a₂ 1) (le_add_of_nonneg_left hX₁_pos.le)
                  hX₂_pos.le (by positivity)
      have hX_inv : (X₁ + X₂) * ((n * m : ℕ) : ℝ)⁻¹ ≤
          ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) +
            (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by
        rw [add_mul]
        have h1 : X₁ * ((n * m : ℕ) : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by
          have hm_inv1 : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          calc X₁ * ((n * m : ℕ) : ℝ)⁻¹
              = (X₁ * (n : ℝ)⁻¹) * (m : ℝ)⁻¹ := by rw [hN_cast, mul_inv]; ring
            _ ≤ (X₁ * (n : ℝ)⁻¹) * 1 := mul_le_mul_of_nonneg_left hm_inv1 (by positivity)
            _ = (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) := by
                rw [mul_one]; dsimp only [X₁]; exact rpow_one_div_mul_inv hn_pos hαtilde
        have h2 : X₂ * ((n * m : ℕ) : ℝ)⁻¹ = ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) := by
          dsimp only [X₂]; exact rpow_one_div_mul_inv hN_pos hα
        linarith
      calc 2 * (k₂ : ℝ) * ((n * m : ℕ) : ℝ)⁻¹
          ≤ 2 * (b₂ * max (k₁ : ℝ) X₂) * ((n * m : ℕ) : ℝ)⁻¹ := by
            gcongr
        _ ≤ 2 * (b₂ * ((max a₂ 1) * (X₁ + X₂))) * ((n * m : ℕ) : ℝ)⁻¹ := by
            gcongr
        _ = (2 * b₂ * max a₂ 1) * ((X₁ + X₂) * ((n * m : ℕ) : ℝ)⁻¹) := by ring
        _ ≤ (2 * b₂ * max a₂ 1) * (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) +
              (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde))) :=
            mul_le_mul_of_nonneg_left hX_inv (by positivity)
    have htail_split : (∑' k : ℕ, (⟪M.ψ (k + k₂), gStar⟫_ℝ ^ 2 + (M.tlam (k + k₂) : ℝ))) =
        (∑' k : ℕ, ⟪M.ψ (k + k₂), gStar⟫_ℝ ^ 2) + (∑' k : ℕ, (M.tlam (k + k₂) : ℝ)) := by
      have hs1 := (M.ψ.tsum_sq_inner_drop_le_of_mem_sobolevEllipsoid hα.le hgStar k₂).1
      have hs2 : Summable (fun k : ℕ ↦ (M.tlam (k + k₂) : ℝ)) :=
        (summable_nat_add_iff k₂).mpr M.summable_tlam
      exact hs1.tsum_add hs2
    have hk₁_le_k₂ : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk₁₂
    have htlam_k₂ := htlam_tail_bound k₂ (by linarith)
    have hsob_k₂ := hsobolev_tail k₂ (hb₁X₂_le_k₂.trans (le_add_of_nonneg_right zero_le_one))
    rw [htail_split]
    let R_sum : ℝ := ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) +
      (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde))
    have hR_sum_nn : 0 ≤ R_sum := add_nonneg hN_pow_nn hn_pow_nn
    have hb_a2 : a₂ * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) ≤ a₂ * R_sum :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hN_pow_nn) ha₂_pos.le
    have hb_ct : 3 * C_tail * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) ≤ 3 * C_tail * R_sum :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hN_pow_nn) (by positivity)
    have hb_sob : (b₁ ^ (-2 * α) * R ^ 2) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤
        (b₁ ^ (-2 * α) * R ^ 2) * R_sum :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hn_pow_nn) (by positivity)
    dsimp only [C_total]
    change (k₁ : ℝ) / (n : ℝ) + _ + _ ≤
      (a₂ + 3 * C_tail + 2 * b₂ * max a₂ 1 + b₁ ^ (-2 * α) * R ^ 2) * R_sum
    have hk₂_term' : 2 * (k₂ : ℝ) * ((n * m : ℕ) : ℝ)⁻¹ ≤ (2 * b₂ * max a₂ 1) * R_sum := hk₂_term
    rw [add_mul, add_mul, add_mul]
    linarith
  · have hIco_empty : Finset.Ico k₁ k₂ = ∅ := Finset.Ico_eq_empty (not_lt.mpr hk₂₁.le)
    have hest_eq : ∀ Y : Fin m → ℕ → ℝ,
        doubleThreshEstF M.ψ k₁ k₂ Y = doubleThreshEstF M.ψ k₁ k₁ Y := by
      intro Y
      rw [doubleThreshEstF_def, doubleThreshEstF_def, hIco_empty, Finset.Ico_self]
    simp_rw [hest_eq]
    rw [(doubleThreshEstF_mse M hm hn (le_refl k₁) gStar).2, Finset.Ico_self,
      Finset.sum_empty, add_zero]
    have htail_split : (∑' k : ℕ, (⟪M.ψ (k + k₁), gStar⟫_ℝ ^ 2 + (M.tlam (k + k₁) : ℝ))) =
        (∑' k : ℕ, ⟪M.ψ (k + k₁), gStar⟫_ℝ ^ 2) + (∑' k : ℕ, (M.tlam (k + k₁) : ℝ)) := by
      have hs1 := (M.ψ.tsum_sq_inner_drop_le_of_mem_sobolevEllipsoid hα.le hgStar k₁).1
      have hs2 : Summable (fun k : ℕ ↦ (M.tlam (k + k₁) : ℝ)) :=
        (summable_nat_add_iff k₁).mpr M.summable_tlam
      exact hs1.tsum_add hs2
    have hk₂_lt_k₁ : (k₂ : ℝ) < (k₁ : ℝ) := Nat.cast_lt.mpr hk₂₁
    have htlam_k₁ := htlam_tail_bound k₁ (by linarith)
    have hsob_k₁ := hsobolev_tail k₁
      ((hb₁X₂_le_k₂.trans hk₂_lt_k₁.le).trans (le_add_of_nonneg_right zero_le_one))
    rw [htail_split]
    let R_sum : ℝ := ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) +
      (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde))
    have hR_sum_nn : 0 ≤ R_sum := add_nonneg hN_pow_nn hn_pow_nn
    have hb_a2 : a₂ * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) ≤ a₂ * R_sum :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hN_pow_nn) ha₂_pos.le
    have hb_ct : 3 * C_tail * (n : ℝ) ^ (-(2 * αtilde) / (1 + 2 * αtilde)) ≤ 3 * C_tail * R_sum :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hN_pow_nn) (by positivity)
    have hb_sob : (b₁ ^ (-2 * α) * R ^ 2) * ((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) ≤
        (b₁ ^ (-2 * α) * R ^ 2) * R_sum :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hn_pow_nn) (by positivity)
    have hb_mid_nn : 0 ≤ (2 * b₂ * max a₂ 1) * R_sum := by positivity
    dsimp only [C_total]
    change (k₁ : ℝ) / (n : ℝ) + _ ≤
      (a₂ + 3 * C_tail + 2 * b₂ * max a₂ 1 + b₁ ^ (-2 * α) * R ^ 2) * R_sum
    have htlam_k₁' : (∑' k : ℕ, (M.tlam (k + k₁) : ℝ)) ≤ 3 * C_tail * R_sum :=
      (htlam_k₁.trans (mul_le_mul_of_nonneg_right
        (by linarith [hCtail_nn] : C_tail ≤ 3 * C_tail) hn_pow_nn)).trans hb_ct
    rw [add_mul, add_mul, add_mul]
    linarith

/-- Supremum Sobolev-ball frequentist MSE upper bound for the subject-specific double-thresholding
estimator `doubleThreshEstF`. -/
theorem iSup_upperBound_doubleThreshEstF {α R a₁ a₂ b₁ b₂ αtilde d₁ d₂ : ℝ} (hα : 0 < α)
    (hR : 0 ≤ R) (ha₁ : 0 < a₁) (ha₂ : a₁ ≤ a₂) (hb₁ : 0 < b₁) (hb₂ : b₁ ≤ b₂)
    (hαtilde : 0 < αtilde) :
    ∃ C > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 2 ≤ m → 1 ≤ n →
      ∀ {k₁ k₂ : ℕ},
        a₁ * (n : ℝ) ^ (1 / (1 + 2 * M.αtilde)) ≤ (k₁ : ℝ) →
        (k₁ : ℝ) ≤ a₂ * (n : ℝ) ^ (1 / (1 + 2 * M.αtilde)) →
        b₁ * max (k₁ : ℝ) (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) ≤ (k₂ : ℝ) →
        (k₂ : ℝ) ≤ b₂ * max (k₁ : ℝ) (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) →
        (⨆ gStar ∈ M.ψ.sobolevEllipsoid α R,
          ∫ ω, ‖doubleThreshEstF M.ψ k₁ k₂ (M.obsMatrix n gStar ω) -
            M.subjOneFunc gStar ω‖ ^ 2 ∂P) ≤
          C * (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) +
            (n : ℝ) ^ (-(2 * M.αtilde) / (1 + 2 * M.αtilde))) := by
  obtain ⟨C, hC, hbound⟩ := upperBound_doubleThreshEstF hα hR ha₁ ha₂ hb₁ hb₂ hαtilde
  exact ⟨C, hC, fun {m n Ω _ P} M hαt hd₁ hd₂ hm hn {k₁ k₂} hk₁_lo hk₁_hi hk₂_lo hk₂_hi ↦
    iSup_mem_sobolevEllipsoid_le (by positivity)
      (hbound M hαt hd₁ hd₂ hm hn hk₁_lo hk₁_hi hk₂_lo hk₂_hi)⟩

/-- Uniform Sobolev-ball frequentist MSE upper bound for the subject-specific double-thresholding
estimator `doubleThreshEstF` at the canonical floor thresholds `⌊n ^ (1 / (1 + 2 * M.αtilde))⌋`
and `⌊max (n ^ (1 / (1 + 2 * M.αtilde))) ((n * m) ^ (1 / (1 + 2 * α)))⌋`. -/
theorem upperBound_doubleThreshEstF_floor {α R αtilde d₁ d₂ : ℝ} (hα : 0 < α) (hR : 0 ≤ R)
    (hαtilde : 0 < αtilde) :
    ∃ C > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 2 ≤ m → 1 ≤ n →
      ∀ gStar ∈ M.ψ.sobolevEllipsoid α R,
        ∫ ω, ‖doubleThreshEstF M.ψ
            (Nat.floor ((n : ℝ) ^ (1 / (1 + 2 * M.αtilde))))
            (Nat.floor (max ((n : ℝ) ^ (1 / (1 + 2 * M.αtilde)))
              (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)))))
            (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2 ∂P ≤
          C * (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) +
            (n : ℝ) ^ (-(2 * M.αtilde) / (1 + 2 * M.αtilde))) := by
  obtain ⟨C, hC, hbound⟩ := upperBound_doubleThreshEstF (a₁ := 1 / 2) (a₂ := 1)
    (b₁ := 1 / 2) (b₂ := 2) (d₁ := d₁) (d₂ := d₂)
    hα hR (by norm_num) (by norm_num) (by norm_num) (by norm_num) hαtilde
  refine ⟨C, hC, fun {m n Ω _ P} M hαt hd₁ hd₂ hm hn gStar hgStar ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hX₁ : 1 ≤ (n : ℝ) ^ (1 / (1 + 2 * M.αtilde)) :=
    Real.one_le_rpow hn1 (by have := M.hαtilde; positivity)
  have hX₂_nn : 0 ≤ ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) := by positivity
  obtain ⟨hk₁_lo, hk₁_hi⟩ := half_le_nat_floor_of_one_le hX₁
  obtain ⟨hk₂_lo_raw, hk₂_hi_raw⟩ :=
    half_le_nat_floor_of_one_le (hX₁.trans (le_max_left _ _))
  set k₁ : ℕ := Nat.floor ((n : ℝ) ^ (1 / (1 + 2 * M.αtilde)))
  set k₂ : ℕ := Nat.floor (max ((n : ℝ) ^ (1 / (1 + 2 * M.αtilde)))
    (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))))
  have hk₂_lo : (1 / 2 : ℝ) * max (k₁ : ℝ) (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) ≤ (k₂ : ℝ) := by
    have hmax : max (k₁ : ℝ) (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) ≤
        max ((n : ℝ) ^ (1 / (1 + 2 * M.αtilde))) (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) :=
      max_le_max_right _ hk₁_hi
    linarith
  have hk₂_hi : (k₂ : ℝ) ≤ 2 * max (k₁ : ℝ) (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) := by
    have hmax : max ((n : ℝ) ^ (1 / (1 + 2 * M.αtilde))) (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) ≤
        2 * max (k₁ : ℝ) (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) := by
      refine max_le ?_ ?_
      · have h1 : (k₁ : ℝ) ≤ max (k₁ : ℝ) (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) :=
          le_max_left _ _
        linarith
      · have h2 : (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) ≤
            max (k₁ : ℝ) (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) := le_max_right _ _
        linarith
    exact hk₂_hi_raw.trans hmax
  exact hbound M hαt hd₁ hd₂ hm hn hk₁_lo (by simpa only [one_mul] using hk₁_hi)
    hk₂_lo hk₂_hi gStar hgStar

/-- Supremum Sobolev-ball frequentist MSE upper bound for `doubleThreshEstF` at the canonical floor
thresholds. -/
theorem iSup_upperBound_doubleThreshEstF_floor {α R αtilde d₁ d₂ : ℝ} (hα : 0 < α) (hR : 0 ≤ R)
    (hαtilde : 0 < αtilde) :
    ∃ C > 0, ∀ {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (M : TwoLevelFreqSetup m Ω P),
      M.αtilde = αtilde → M.d₁ = d₁ → M.d₂ = d₂ → 2 ≤ m → 1 ≤ n →
      (⨆ gStar ∈ M.ψ.sobolevEllipsoid α R,
        ∫ ω, ‖doubleThreshEstF M.ψ
          (Nat.floor ((n : ℝ) ^ (1 / (1 + 2 * M.αtilde))))
          (Nat.floor (max ((n : ℝ) ^ (1 / (1 + 2 * M.αtilde)))
            (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)))))
          (M.obsMatrix n gStar ω) - M.subjOneFunc gStar ω‖ ^ 2 ∂P) ≤
        C * (((n * m : ℕ) : ℝ) ^ (-(2 * α) / (1 + 2 * α)) +
          (n : ℝ) ^ (-(2 * M.αtilde) / (1 + 2 * M.αtilde))) := by
  obtain ⟨C, hC, hbound⟩ := upperBound_doubleThreshEstF_floor (d₁ := d₁) (d₂ := d₂) hα hR hαtilde
  exact ⟨C, hC, fun {m n Ω _ P} M hαt hd₁ hd₂ hm hn ↦
    iSup_mem_sobolevEllipsoid_le (by positivity) (hbound M hαt hd₁ hd₂ hm hn)⟩

/-- Strict threshold-regime characterization for double-thresholding:
`n ^ (1 / (1 + 2 * αtilde)) < (n * m) ^ (1 / (1 + 2 * α))` holds if and only if
`α < αtilde + (log m / log n) * (1 / 2 + αtilde)`. -/
theorem doubleThresh_k2_regime_iff {m n : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {α αtilde : ℝ}
    (hα : 0 < α) (hαtilde : 0 < αtilde) :
    (n : ℝ) ^ (1 / (1 + 2 * αtilde)) < ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) ↔
      α < αtilde + (Real.log (m : ℝ) / Real.log (n : ℝ)) * (1 / 2 + αtilde) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hlog_n : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have h12a : 0 < 1 + 2 * α := by linarith
  have h12at : 0 < 1 + 2 * αtilde := by linarith
  have hN_cast : ((n * m : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := Nat.cast_mul n m
  have hN_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := by positivity
  rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_rpow hn_pos,
    Real.log_rpow hN_pos, hN_cast, Real.log_mul hn_pos.ne' hm_pos.ne']
  constructor
  · intro hlt
    have hmul : (1 + 2 * α) * Real.log (n : ℝ) <
        (1 + 2 * αtilde) * (Real.log (n : ℝ) + Real.log (m : ℝ)) := by
      have h1 := mul_lt_mul_of_pos_left hlt (mul_pos h12at h12a)
      have hl : (1 + 2 * αtilde) * (1 + 2 * α) * (1 / (1 + 2 * αtilde) * Real.log (n : ℝ)) =
          (1 + 2 * α) * Real.log (n : ℝ) := by field_simp [h12at.ne']
      have hr : (1 + 2 * αtilde) * (1 + 2 * α) *
          (1 / (1 + 2 * α) * (Real.log (n : ℝ) + Real.log (m : ℝ))) =
          (1 + 2 * αtilde) * (Real.log (n : ℝ) + Real.log (m : ℝ)) := by field_simp [h12a.ne']
      rwa [hl, hr] at h1
    have hdiff : 2 * (α - αtilde) * Real.log (n : ℝ) < (1 + 2 * αtilde) * Real.log (m : ℝ) := by
      linarith
    have hdiv := (div_lt_div_iff_of_pos_right (mul_pos two_pos hlog_n)).mpr hdiff
    have hl : 2 * (α - αtilde) * Real.log (n : ℝ) / (2 * Real.log (n : ℝ)) = α - αtilde := by
      field_simp [hlog_n.ne']
    have hr : (1 + 2 * αtilde) * Real.log (m : ℝ) / (2 * Real.log (n : ℝ)) =
        (Real.log (m : ℝ) / Real.log (n : ℝ)) * (1 / 2 + αtilde) := by
      field_simp [hlog_n.ne']
    rw [hl, hr] at hdiv
    linarith
  · intro hreg
    have hdiv : α - αtilde < (Real.log (m : ℝ) / Real.log (n : ℝ)) * (1 / 2 + αtilde) := by
      linarith
    have hl : α - αtilde = 2 * (α - αtilde) * Real.log (n : ℝ) / (2 * Real.log (n : ℝ)) := by
      field_simp [hlog_n.ne']
    have hr : (Real.log (m : ℝ) / Real.log (n : ℝ)) * (1 / 2 + αtilde) =
        (1 + 2 * αtilde) * Real.log (m : ℝ) / (2 * Real.log (n : ℝ)) := by
      field_simp [hlog_n.ne']
    rw [hl, hr] at hdiv
    have hdiff := (div_lt_div_iff_of_pos_right (mul_pos two_pos hlog_n)).mp hdiv
    have hmul : (1 + 2 * α) * Real.log (n : ℝ) <
        (1 + 2 * αtilde) * (Real.log (n : ℝ) + Real.log (m : ℝ)) := by linarith
    have h1 := mul_lt_mul_of_pos_left hmul (inv_pos.mpr (mul_pos h12at h12a))
    have hl2 : ((1 + 2 * αtilde) * (1 + 2 * α))⁻¹ * ((1 + 2 * α) * Real.log (n : ℝ)) =
        1 / (1 + 2 * αtilde) * Real.log (n : ℝ) := by field_simp [h12at.ne', h12a.ne']
    have hr2 : ((1 + 2 * αtilde) * (1 + 2 * α))⁻¹ *
        ((1 + 2 * αtilde) * (Real.log (n : ℝ) + Real.log (m : ℝ))) =
        1 / (1 + 2 * α) * (Real.log (n : ℝ) + Real.log (m : ℝ)) := by
      field_simp [h12at.ne', h12a.ne']
    rwa [hl2, hr2] at h1

/-- Non-strict threshold-regime characterization for double-thresholding:
`(n * m) ^ (1 / (1 + 2 * α)) ≤ n ^ (1 / (1 + 2 * αtilde))` holds if and only if
`αtilde + (log m / log n) * (1 / 2 + αtilde) ≤ α`. -/
theorem doubleThresh_k2_regime_le_iff {m n : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {α αtilde : ℝ}
    (hα : 0 < α) (hαtilde : 0 < αtilde) :
    ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) ≤ (n : ℝ) ^ (1 / (1 + 2 * αtilde)) ↔
      αtilde + (Real.log (m : ℝ) / Real.log (n : ℝ)) * (1 / 2 + αtilde) ≤ α :=
  not_lt.symm.trans ((not_congr (doubleThresh_k2_regime_iff hn hm hα hαtilde)).trans not_lt)

/-- Maximum threshold formula in the population-dominated regime
`α < αtilde + (log m / log n) * (1 / 2 + αtilde)`. -/
theorem doubleThresh_k2_max_eq_of_lt {m n : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {α αtilde : ℝ}
    (hα : 0 < α) (hαtilde : 0 < αtilde)
    (hreg : α < αtilde + (Real.log (m : ℝ) / Real.log (n : ℝ)) * (1 / 2 + αtilde)) :
    max ((n : ℝ) ^ (1 / (1 + 2 * αtilde))) (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) =
      ((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α)) :=
  max_eq_right ((doubleThresh_k2_regime_iff hn hm hα hαtilde).mpr hreg).le

/-- Maximum threshold formula in the subject-dominated regime
`αtilde + (log m / log n) * (1 / 2 + αtilde) ≤ α`. -/
theorem doubleThresh_k2_max_eq_of_ge {m n : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {α αtilde : ℝ}
    (hα : 0 < α) (hαtilde : 0 < αtilde)
    (hreg : αtilde + (Real.log (m : ℝ) / Real.log (n : ℝ)) * (1 / 2 + αtilde) ≤ α) :
    max ((n : ℝ) ^ (1 / (1 + 2 * αtilde))) (((n * m : ℕ) : ℝ) ^ (1 / (1 + 2 * α))) =
      (n : ℝ) ^ (1 / (1 + 2 * αtilde)) :=
  max_eq_left ((doubleThresh_k2_regime_le_iff hn hm hα hαtilde).mpr hreg)

end Papers.arxiv_2310_02968
