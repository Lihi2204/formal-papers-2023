module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "Alternating Subgradient
   Methods for Convex-Concave Saddle-Point Problems", arXiv:2305.15653,
   https://arxiv.org/abs/2305.15653. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang,
"Alternating Subgradient Methods for Convex-Concave Saddle-Point Problems",
arXiv:2305.15653 (v1), https://arxiv.org/abs/2305.15653.
Original paper copyright (c) 2023 Hui Ouyang, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See Papers/arxiv_2305_15653/README.md.
-/

public import Papers.arxiv_2305_15653.AlternatingSubgradient
public import Papers.arxiv_2305_15653.Preliminaries

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Boundedness of Iterates and Convergence at Averaged Iterates (`arXiv:2305.15653v1`)

Lean 4 formalization (under standard Lean axioms) of Lemma 3.3, Lemma 3.4, Lemma 3.5, and
Theorem 3.2 of
Hui Ouyang, *Alternating Subgradient Methods for Convex-Concave Saddle-Point Problems*
(`ccspp_subgradient.tex`, `arXiv:2305.15653v1`), together with a
non-vacuity instantiation verifying that all hypotheses of Theorems 3.1 and 3.2 hold jointly on a
non-degenerate saddle-point trajectory.

## Main declarations

- **Lemma 3.3**:
  `Papers.arxiv_2305_15653.asm_inner_sub_saddlePoint_nonneg`.
- **Lemma 3.4**:
  `Papers.arxiv_2305_15653.asm_iterate_step_dist_sq_le`,
  `Papers.arxiv_2305_15653.asm_iterate_dist_sq_le`,
  `Papers.arxiv_2305_15653.isBounded_asm_iterates`.
- **Lemma 3.5**:
  `Papers.arxiv_2305_15653.asm_avg_iterate_dist_sq_le`,
  `Papers.arxiv_2305_15653.isBounded_asm_avg_iterates`.
- **Theorem 3.2**:
  `Papers.arxiv_2305_15653.abs_asm_avg_eval_sub_saddle_le`,
  `Papers.arxiv_2305_15653.asm_avg_eval_tendsto`.
- **Non-vacuity witness**:
  `Papers.arxiv_2305_15653.exists_nontrivial_asm_convergence_witness`.

## Source correspondence

Anchored to `ccspp_subgradient.tex` (`arXiv:2305.15653v1`):
- Lemma 3.3: `asm_inner_sub_saddlePoint_nonneg`.
- Lemma 3.4: `asm_iterate_step_dist_sq_le`,
  `asm_iterate_dist_sq_le`, `isBounded_asm_iterates`.
- Lemma 3.5: `asm_avg_iterate_dist_sq_le`,
  `isBounded_asm_avg_iterates`.
- Theorem 3.2: `abs_asm_avg_eval_sub_saddle_le`,
  `asm_avg_eval_tendsto`.

## Formalization Notes

None in the sections covered by this module.
-/

@[expose] public section

open Set BigOperators Filter Optimization
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2305_15653

section IterateBoundednessAndConvergence

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-! ### 1. Lemma 3.3: Monotonicity variational inequality against a saddle point -/

/-- **Lemma 3.3**: by Rockafellar's saddle-subdifferential
monotonicity (`inner_saddleSubdiffOn_sub_saddlePoint_nonneg`), for any saddle point
`(x*, y*) ∈ X × Y` and every `k : ℕ`,
`0 ≤ ⟪(x_k, y_k) - (x*, y*), (g_k, h_k)⟫_ℝ`. -/
theorem asm_inner_sub_saddlePoint_nonneg {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂} {xStar : H₁} {yStar : H₂}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y) (hsp : IsSaddlePointOn X Y f xStar yStar)
    (htraj : IsAsmTraj X Y f t x g y h) (k : ℕ) :
    0 ≤ ⟪WithLp.toLp 2 (x k, y k) - WithLp.toLp 2 (xStar, yStar),
      WithLp.toLp 2 (g k, h k)⟫_ℝ :=
  inner_saddleSubdiffOn_sub_saddlePoint_nonneg hxStar hyStar hsp
    (htraj.mem_left hX_closed hX_conv k) (htraj.mem_right hY_closed hY_conv k)
    (htraj.2.2.1 k) (htraj.2.2.2.1 k)

/-! ### 2. Lemma 3.4: Boundedness of the sequence `((x_k, y_k))_{k ∈ ℕ}` -/

/-- One-step squared-distance recursion (`ccspp_subgradient.tex:1047-1061`):
`‖(x_{k+1}, y_{k+1}) - (x*, y*)‖^2 ≤ ‖(x_k, y_k) - (x*, y*)‖^2
- 2 t_k ⟪(x_k, y_k) - (x*, y*), (g_k, h_k)⟫_ℝ + t_k^2 ‖(g_k, h_k)‖^2`. -/
theorem asm_iterate_step_dist_sq_le {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂} {xStar : H₁} {yStar : H₂}
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y)
    (ht_nonneg : ∀ j : ℕ, 0 ≤ t j) (htraj : IsAsmTraj X Y f t x g y h) (k : ℕ) :
    ‖WithLp.toLp 2 (x (k + 1), y (k + 1)) - WithLp.toLp 2 (xStar, yStar)‖ ^ 2 ≤
      ‖WithLp.toLp 2 (x k, y k) - WithLp.toLp 2 (xStar, yStar)‖ ^ 2 -
        2 * t k * ⟪WithLp.toLp 2 (x k, y k) - WithLp.toLp 2 (xStar, yStar),
          WithLp.toLp 2 (g k, h k)⟫_ℝ +
        (t k) ^ 2 * ‖WithLp.toLp 2 (g k, h k)‖ ^ 2 := by
  have hx_proj : ‖x (k + 1) - xStar‖ ^ 2 ≤ ‖x k - t k • g k - xStar‖ ^ 2 := by
    have hnorm : ‖x (k + 1) - xStar‖ ≤ ‖x k - t k • g k - xStar‖ := by
      rw [htraj.2.2.2.2.1 k]
      conv_lhs => rw [← metricProj_eq_self hxStar]
      simpa [dist_eq_norm] using
        (lipschitzWith_one_metricProj X).dist_le_mul (x k - t k • g k) xStar
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hy_proj : ‖y (k + 1) - yStar‖ ^ 2 ≤ ‖y k - t k • h k - yStar‖ ^ 2 := by
    have hnorm : ‖y (k + 1) - yStar‖ ≤ ‖y k - t k • h k - yStar‖ := by
      rw [htraj.2.2.2.2.2 k]
      conv_lhs => rw [← metricProj_eq_self hyStar]
      simpa [dist_eq_norm] using
        (lipschitzWith_one_metricProj Y).dist_le_mul (y k - t k • h k) yStar
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hx_exp : ‖x k - t k • g k - xStar‖ ^ 2 =
      ‖x k - xStar‖ ^ 2 - 2 * t k * ⟪x k - xStar, g k⟫_ℝ + (t k) ^ 2 * ‖g k‖ ^ 2 := by
    have hrearr : x k - t k • g k - xStar = (x k - xStar) - t k • g k := by abel
    rw [hrearr, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (ht_nonneg k)]
    ring
  have hy_exp : ‖y k - t k • h k - yStar‖ ^ 2 =
      ‖y k - yStar‖ ^ 2 - 2 * t k * ⟪y k - yStar, h k⟫_ℝ + (t k) ^ 2 * ‖h k‖ ^ 2 := by
    have hrearr : y k - t k • h k - yStar = (y k - yStar) - t k • h k := by abel
    rw [hrearr, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (ht_nonneg k)]
    ring
  have hprod_next :
      ‖WithLp.toLp 2 (x (k + 1), y (k + 1)) - WithLp.toLp 2 (xStar, yStar)‖ ^ 2 =
        ‖x (k + 1) - xStar‖ ^ 2 + ‖y (k + 1) - yStar‖ ^ 2 :=
    hilbertProd_norm_sq_eq (x (k + 1) - xStar) (y (k + 1) - yStar)
  have hprod_curr :
      ‖WithLp.toLp 2 (x k, y k) - WithLp.toLp 2 (xStar, yStar)‖ ^ 2 =
        ‖x k - xStar‖ ^ 2 + ‖y k - yStar‖ ^ 2 :=
    hilbertProd_norm_sq_eq (x k - xStar) (y k - yStar)
  have hprod_grad : ‖WithLp.toLp 2 (g k, h k)‖ ^ 2 = ‖g k‖ ^ 2 + ‖h k‖ ^ 2 :=
    hilbertProd_norm_sq_eq (g k) (h k)
  have hprod_inner :
      ⟪WithLp.toLp 2 (x k, y k) - WithLp.toLp 2 (xStar, yStar),
          WithLp.toLp 2 (g k, h k)⟫_ℝ =
        ⟪x k - xStar, g k⟫_ℝ + ⟪y k - yStar, h k⟫_ℝ :=
    hilbertProd_inner_eq (x k - xStar) (g k) (y k - yStar) (h k)
  rw [hprod_next, hprod_curr, hprod_grad, hprod_inner]
  linarith

/-- Explicit uniform bound on the squared distance from
`(x_k, y_k)` to `(x*, y*)` for all `k : ℕ`:
`‖(x_k, y_k) - (x*, y*)‖^2 ≤ 4 R^2 + S G^2`. -/
theorem asm_iterate_dist_sq_le {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂} {xStar : H₁} {yStar : H₂} {R G S : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y) (hsp : IsSaddlePointOn X Y f xStar yStar)
    (hz0 : ‖WithLp.toLp 2 (x 0, y 0)‖ ≤ R) (hzStar : ‖WithLp.toLp 2 (xStar, yStar)‖ ≤ R)
    (hgrad : ∀ k : ℕ, ‖WithLp.toLp 2 (g k, h k)‖ ≤ G)
    (ht_nonneg : ∀ j : ℕ, 0 ≤ t j)
    (ht_sq_sum : HasSum (fun j : ℕ ↦ (t j) ^ 2) S)
    (htraj : IsAsmTraj X Y f t x g y h) (k : ℕ) :
    ‖WithLp.toLp 2 (x k, y k) - WithLp.toLp 2 (xStar, yStar)‖ ^ 2 ≤ 4 * R ^ 2 + S * G ^ 2 := by
  let z : ℕ → WithLp 2 (H₁ × H₂) := fun i ↦ WithLp.toLp 2 (x i, y i)
  let zStar : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (xStar, yStar)
  let w : ℕ → WithLp 2 (H₁ × H₂) := fun i ↦ WithLp.toLp 2 (g i, h i)
  have hdiff0 : ‖z 0 - zStar‖ ^ 2 ≤ 4 * R ^ 2 := by
    have hnorm0 : ‖z 0 - zStar‖ ≤ 2 * R := by
      calc ‖z 0 - zStar‖ ≤ ‖z 0‖ + ‖zStar‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add hz0 hzStar
        _ = 2 * R := by ring
    calc ‖z 0 - zStar‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm0 2
      _ = 4 * R ^ 2 := by ring
  have hsum_t2 : ∑ i ∈ Finset.range k, (t i) ^ 2 ≤ S :=
    sum_le_hasSum (Finset.range k) (fun j _ ↦ sq_nonneg (t j)) ht_sq_sum
  have hstep_sum :
      ∑ i ∈ Finset.range k, (‖z (i + 1) - zStar‖ ^ 2 - ‖z i - zStar‖ ^ 2) ≤
        ∑ i ∈ Finset.range k, (t i) ^ 2 * ‖w i‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hstep := asm_iterate_step_dist_sq_le hxStar hyStar ht_nonneg htraj i
    have hmono := asm_inner_sub_saddlePoint_nonneg hX_closed hX_conv hY_closed hY_conv
      hxStar hyStar hsp htraj i
    have hnonneg : 0 ≤ 2 * t i * ⟪z i - zStar, w i⟫_ℝ :=
      mul_nonneg (by linarith [ht_nonneg i]) hmono
    linarith
  rw [Finset.sum_range_sub (fun i ↦ ‖z i - zStar‖ ^ 2) k] at hstep_sum
  have hgrad_sum : ∑ i ∈ Finset.range k, (t i) ^ 2 * ‖w i‖ ^ 2 ≤ S * G ^ 2 := by
    calc ∑ i ∈ Finset.range k, (t i) ^ 2 * ‖w i‖ ^ 2
        ≤ ∑ i ∈ Finset.range k, (t i) ^ 2 * G ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hgrad i) 2) (sq_nonneg (t i))
      _ = (∑ i ∈ Finset.range k, (t i) ^ 2) * G ^ 2 := by rw [← Finset.sum_mul]
      _ ≤ S * G ^ 2 := mul_le_mul_of_nonneg_right hsum_t2 (sq_nonneg G)
  linarith

/-- **Lemma 3.4**: under bounded initial and saddle norms `≤ R`,
uniformly bounded subgradients `‖(g_k, h_k)‖ ≤ G`, and square-summable nonnegative step sizes
`∑_{j=0}^∞ t_j^2 = S < ∞`, the iterate sequence `((x_k, y_k))_{k ∈ ℕ}` is bounded in
`WithLp 2 (H₁ × H₂)`. -/
theorem isBounded_asm_iterates {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂} {xStar : H₁} {yStar : H₂} {R G S : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y) (hsp : IsSaddlePointOn X Y f xStar yStar)
    (hz0 : ‖WithLp.toLp 2 (x 0, y 0)‖ ≤ R) (hzStar : ‖WithLp.toLp 2 (xStar, yStar)‖ ≤ R)
    (hgrad : ∀ k : ℕ, ‖WithLp.toLp 2 (g k, h k)‖ ≤ G)
    (ht_nonneg : ∀ j : ℕ, 0 ≤ t j)
    (ht_sq_sum : HasSum (fun j : ℕ ↦ (t j) ^ 2) S)
    (htraj : IsAsmTraj X Y f t x g y h) :
    Bornology.IsBounded (Set.range fun k : ℕ ↦ WithLp.toLp 2 (x k, y k)) := by
  have hS_nonneg : 0 ≤ S := HasSum.nonneg (fun j ↦ sq_nonneg (t j)) ht_sq_sum
  have hC_nonneg : 0 ≤ 4 * R ^ 2 + S * G ^ 2 := by positivity
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt (4 * R ^ 2 + S * G ^ 2) + R, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hdist_sq := asm_iterate_dist_sq_le hX_closed hX_conv hY_closed hY_conv hxStar hyStar hsp
    hz0 hzStar hgrad ht_nonneg ht_sq_sum htraj k
  have hdist : ‖WithLp.toLp 2 (x k, y k) - WithLp.toLp 2 (xStar, yStar)‖ ≤
      Real.sqrt (4 * R ^ 2 + S * G ^ 2) :=
    (Real.le_sqrt (norm_nonneg _) hC_nonneg).mpr hdist_sq
  calc ‖WithLp.toLp 2 (x k, y k)‖
      = ‖(WithLp.toLp 2 (x k, y k) - WithLp.toLp 2 (xStar, yStar)) +
          WithLp.toLp 2 (xStar, yStar)‖ := by abel_nf
    _ ≤ ‖WithLp.toLp 2 (x k, y k) - WithLp.toLp 2 (xStar, yStar)‖ +
          ‖WithLp.toLp 2 (xStar, yStar)‖ := norm_add_le _ _
    _ ≤ Real.sqrt (4 * R ^ 2 + S * G ^ 2) + R := add_le_add hdist hzStar

/-! ### 3. Lemma 3.5: Boundedness of the averaged iterates `((x̂_k, ŷ_k))_{k ∈ ℕ}` -/

/-- Uniform squared-distance bound for the weighted ergodic averages `(x̂_k, ŷ_k)`:
`‖(x̂_k, ŷ_k) - (x*, y*)‖^2 ≤ 4 R^2 + S G^2`. -/
theorem asm_avg_iterate_dist_sq_le {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂} {xStar : H₁} {yStar : H₂} {R G S : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y) (hsp : IsSaddlePointOn X Y f xStar yStar)
    (hz0 : ‖WithLp.toLp 2 (x 0, y 0)‖ ≤ R) (hzStar : ‖WithLp.toLp 2 (xStar, yStar)‖ ≤ R)
    (hgrad : ∀ k : ℕ, ‖WithLp.toLp 2 (g k, h k)‖ ≤ G)
    (ht0 : 0 < t 0) (ht_nonneg : ∀ j : ℕ, 0 ≤ t j)
    (ht_sq_sum : HasSum (fun j : ℕ ↦ (t j) ^ 2) S)
    (htraj : IsAsmTraj X Y f t x g y h) (k : ℕ) :
    ‖WithLp.toLp 2 (asmWeightedAvgX t x k, asmWeightedAvgY t y k) -
        WithLp.toLp 2 (xStar, yStar)‖ ^ 2 ≤ 4 * R ^ 2 + S * G ^ 2 := by
  let z : ℕ → WithLp 2 (H₁ × H₂) := fun i ↦ WithLp.toLp 2 (x i, y i)
  let zStar : WithLp 2 (H₁ × H₂) := WithLp.toLp 2 (xStar, yStar)
  have havg_eq :
      WithLp.toLp 2 (asmWeightedAvgX t x k, asmWeightedAvgY t y k) =
        ∑ i ∈ Finset.range (k + 1), asmWeight t k i • z i := by
    apply WithLp.ofLp_injective 2
    ext <;> simp [asmWeightedAvgX_def, asmWeightedAvgY_def, Prod.fst_sum, Prod.snd_sum, z]
  have hconv_sq : ConvexOn ℝ Set.univ (fun u : WithLp 2 (H₁ × H₂) ↦ ‖u - zStar‖ ^ 2) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have htri : ‖(a • u + b • v) - zStar‖ ≤ a * ‖u - zStar‖ + b * ‖v - zStar‖ := by
      have hrearr : (a • u + b • v) - zStar = a • (u - zStar) + b • (v - zStar) := by
        calc (a • u + b • v) - zStar = (a • u + b • v) - (a + b) • zStar := by rw [hab, one_smul]
          _ = a • (u - zStar) + b • (v - zStar) := by
              rw [add_smul, smul_sub, smul_sub]; abel
      rw [hrearr]
      calc ‖a • (u - zStar) + b • (v - zStar)‖
          ≤ ‖a • (u - zStar)‖ + ‖b • (v - zStar)‖ := norm_add_le _ _
        _ = a * ‖u - zStar‖ + b * ‖v - zStar‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq_tri : ‖(a • u + b • v) - zStar‖ ^ 2 ≤ (a * ‖u - zStar‖ + b * ‖v - zStar‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hb' : b = 1 - a := by linarith
    have hquad : a * ‖u - zStar‖ ^ 2 + b * ‖v - zStar‖ ^ 2 -
        (a * ‖u - zStar‖ + b * ‖v - zStar‖) ^ 2 =
        a * b * (‖u - zStar‖ - ‖v - zStar‖) ^ 2 := by rw [hb']; ring
    simp only [smul_eq_mul]
    linarith [show 0 ≤ a * b * (‖u - zStar‖ - ‖v - zStar‖) ^ 2 by positivity]
  rw [havg_eq]
  calc ‖(∑ i ∈ Finset.range (k + 1), asmWeight t k i • z i) - zStar‖ ^ 2
      ≤ ∑ i ∈ Finset.range (k + 1), asmWeight t k i * ‖z i - zStar‖ ^ 2 := by
        simpa only [smul_eq_mul] using
          hconv_sq.map_sum_le (fun i _ ↦ asmWeight_nonneg ht0 ht_nonneg k i)
            (sum_asmWeight_eq_one ht0 ht_nonneg k) (fun i _ ↦ Set.mem_univ (z i))
    _ ≤ ∑ i ∈ Finset.range (k + 1), asmWeight t k i * (4 * R ^ 2 + S * G ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (asm_iterate_dist_sq_le hX_closed hX_conv hY_closed hY_conv hxStar hyStar hsp
            hz0 hzStar hgrad ht_nonneg ht_sq_sum htraj i)
          (asmWeight_nonneg ht0 ht_nonneg k i)
    _ = 4 * R ^ 2 + S * G ^ 2 := by
        rw [← Finset.sum_mul, sum_asmWeight_eq_one ht0 ht_nonneg k, one_mul]

/-- **Lemma 3.5**: under the standing assumptions of
`isBounded_asm_iterates`, the averaged iterate sequence `((x̂_k, ŷ_k))_{k ∈ ℕ}` is bounded in
`WithLp 2 (H₁ × H₂)`. -/
theorem isBounded_asm_avg_iterates {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂} {xStar : H₁} {yStar : H₂} {R G S : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y) (hsp : IsSaddlePointOn X Y f xStar yStar)
    (hz0 : ‖WithLp.toLp 2 (x 0, y 0)‖ ≤ R) (hzStar : ‖WithLp.toLp 2 (xStar, yStar)‖ ≤ R)
    (hgrad : ∀ k : ℕ, ‖WithLp.toLp 2 (g k, h k)‖ ≤ G)
    (ht0 : 0 < t 0) (ht_nonneg : ∀ j : ℕ, 0 ≤ t j)
    (ht_sq_sum : HasSum (fun j : ℕ ↦ (t j) ^ 2) S)
    (htraj : IsAsmTraj X Y f t x g y h) :
    Bornology.IsBounded
      (Set.range fun k : ℕ ↦ WithLp.toLp 2 (asmWeightedAvgX t x k, asmWeightedAvgY t y k)) := by
  have hS_nonneg : 0 ≤ S := HasSum.nonneg (fun j ↦ sq_nonneg (t j)) ht_sq_sum
  have hC_nonneg : 0 ≤ 4 * R ^ 2 + S * G ^ 2 := by positivity
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt (4 * R ^ 2 + S * G ^ 2) + R, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hdist_sq := asm_avg_iterate_dist_sq_le hX_closed hX_conv hY_closed hY_conv hxStar hyStar hsp
    hz0 hzStar hgrad ht0 ht_nonneg ht_sq_sum htraj k
  have hdist : ‖WithLp.toLp 2 (asmWeightedAvgX t x k, asmWeightedAvgY t y k) -
      WithLp.toLp 2 (xStar, yStar)‖ ≤ Real.sqrt (4 * R ^ 2 + S * G ^ 2) :=
    (Real.le_sqrt (norm_nonneg _) hC_nonneg).mpr hdist_sq
  calc ‖WithLp.toLp 2 (asmWeightedAvgX t x k, asmWeightedAvgY t y k)‖
      = ‖(WithLp.toLp 2 (asmWeightedAvgX t x k, asmWeightedAvgY t y k) -
          WithLp.toLp 2 (xStar, yStar)) + WithLp.toLp 2 (xStar, yStar)‖ := by abel_nf
    _ ≤ ‖WithLp.toLp 2 (asmWeightedAvgX t x k, asmWeightedAvgY t y k) -
          WithLp.toLp 2 (xStar, yStar)‖ + ‖WithLp.toLp 2 (xStar, yStar)‖ := norm_add_le _ _
    _ ≤ Real.sqrt (4 * R ^ 2 + S * G ^ 2) + R := add_le_add hdist hzStar

/-! ### 4. Theorem 3.2: Convergence of `f(x̂_k, ŷ_k)` to `f(x*, y*)` -/

/-- Explicit error bound for Theorem 3.2: setting
`Q = R + Real.sqrt (4 * R ^ 2 + S * G ^ 2)`,
`|f(x̂_k, ŷ_k) - f(x*, y*)| ≤ (4 R^2 + (R + Q)^2 + S G^2) / (2 ∑_{j=0}^k t_j)`. -/
theorem abs_asm_avg_eval_sub_saddle_le {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂} {xStar : H₁} {yStar : H₂} {R G S : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hconvex : ∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ f x' y'))
    (hconcave : ∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ f x' y'))
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y) (hsp : IsSaddlePointOn X Y f xStar yStar)
    (hz0 : ‖WithLp.toLp 2 (x 0, y 0)‖ ≤ R) (hzStar : ‖WithLp.toLp 2 (xStar, yStar)‖ ≤ R)
    (hgrad : ∀ k : ℕ, ‖WithLp.toLp 2 (g k, h k)‖ ≤ G)
    (ht0 : 0 < t 0) (ht_nonneg : ∀ j : ℕ, 0 ≤ t j)
    (ht_sq_sum : HasSum (fun j : ℕ ↦ (t j) ^ 2) S)
    (htraj : IsAsmTraj X Y f t x g y h) (k : ℕ) :
    |f (asmWeightedAvgX t x k) (asmWeightedAvgY t y k) - f xStar yStar| ≤
      (4 * R ^ 2 + (R + (R + Real.sqrt (4 * R ^ 2 + S * G ^ 2))) ^ 2 + S * G ^ 2) /
        (2 * asmStepSum t k) := by
  have hS_pos : 0 < asmStepSum t k := asmStepSum_pos ht0 ht_nonneg k
  have hdenom_nonneg : 0 ≤ 2 * asmStepSum t k := by linarith
  have hS_nonneg : 0 ≤ S := HasSum.nonneg (fun j ↦ sq_nonneg (t j)) ht_sq_sum
  have hC_nonneg : 0 ≤ 4 * R ^ 2 + S * G ^ 2 := by positivity
  set Q : ℝ := R + Real.sqrt (4 * R ^ 2 + S * G ^ 2)
  have havg_norm : ‖WithLp.toLp 2 (asmWeightedAvgX t x k, asmWeightedAvgY t y k)‖ ≤ Q := by
    have hdist_sq := asm_avg_iterate_dist_sq_le hX_closed hX_conv hY_closed hY_conv hxStar hyStar
      hsp hz0 hzStar hgrad ht0 ht_nonneg ht_sq_sum htraj k
    have hdist : ‖WithLp.toLp 2 (asmWeightedAvgX t x k, asmWeightedAvgY t y k) -
        WithLp.toLp 2 (xStar, yStar)‖ ≤ Real.sqrt (4 * R ^ 2 + S * G ^ 2) :=
      (Real.le_sqrt (norm_nonneg _) hC_nonneg).mpr hdist_sq
    calc ‖WithLp.toLp 2 (asmWeightedAvgX t x k, asmWeightedAvgY t y k)‖
        = ‖(WithLp.toLp 2 (asmWeightedAvgX t x k, asmWeightedAvgY t y k) -
            WithLp.toLp 2 (xStar, yStar)) + WithLp.toLp 2 (xStar, yStar)‖ := by abel_nf
      _ ≤ ‖WithLp.toLp 2 (asmWeightedAvgX t x k, asmWeightedAvgY t y k) -
            WithLp.toLp 2 (xStar, yStar)‖ + ‖WithLp.toLp 2 (xStar, yStar)‖ := norm_add_le _ _
      _ ≤ Real.sqrt (4 * R ^ 2 + S * G ^ 2) + R := add_le_add hdist hzStar
      _ = Q := by ring
  have hR : 0 ≤ R := (norm_nonneg (WithLp.toLp 2 (x 0, y 0))).trans hz0
  have hQ : 0 ≤ Q := by positivity
  have hz0_sq : ‖WithLp.toLp 2 (x 0, y 0)‖ ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hz0 2
  have hzStar_sq : ‖WithLp.toLp 2 (xStar, yStar)‖ ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hzStar 2
  have havg_sq : ‖WithLp.toLp 2 (asmWeightedAvgX t x k, asmWeightedAvgY t y k)‖ ^ 2 ≤ Q ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) havg_norm 2
  have hnorm_sum_x : ‖x 0 - asmWeightedAvgX t x k‖ ^ 2 + ‖y 0 - yStar‖ ^ 2 ≤
      4 * R ^ 2 + (R + Q) ^ 2 := by
    have hprod0 := hilbertProd_norm_sq_eq (x 0) (y 0)
    have hprodStar := hilbertProd_norm_sq_eq xStar yStar
    have hprodHat := hilbertProd_norm_sq_eq (asmWeightedAvgX t x k) (asmWeightedAvgY t y k)
    have hx0_le : ‖x 0‖ ≤ R := by
      have : ‖x 0‖ ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg ‖y 0‖]
      nlinarith [norm_nonneg (x 0), hR]
    have hy0_le : ‖y 0‖ ≤ R := by
      have : ‖y 0‖ ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg ‖x 0‖]
      nlinarith [norm_nonneg (y 0), hR]
    have hyStar_le : ‖yStar‖ ≤ R := by
      have : ‖yStar‖ ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg ‖xStar‖]
      nlinarith [norm_nonneg yStar, hR]
    have hxHat_le : ‖asmWeightedAvgX t x k‖ ≤ Q := by
      have : ‖asmWeightedAvgX t x k‖ ^ 2 ≤ Q ^ 2 := by linarith [sq_nonneg ‖asmWeightedAvgY t y k‖]
      nlinarith [norm_nonneg (asmWeightedAvgX t x k), hQ]
    have h1 : ‖x 0 - asmWeightedAvgX t x k‖ ^ 2 ≤ (R + Q) ^ 2 := by
      have hn : ‖x 0 - asmWeightedAvgX t x k‖ ≤ R + Q :=
        (norm_sub_le _ _).trans (add_le_add hx0_le hxHat_le)
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2
    have h2 : ‖y 0 - yStar‖ ^ 2 ≤ 4 * R ^ 2 := by
      have hn : ‖y 0 - yStar‖ ≤ 2 * R := by
        calc ‖y 0 - yStar‖ ≤ ‖y 0‖ + ‖yStar‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add hy0_le hyStar_le
          _ = 2 * R := by ring
      calc ‖y 0 - yStar‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ = 4 * R ^ 2 := by ring
    linarith
  have hnorm_sum_y : ‖x 0 - xStar‖ ^ 2 + ‖y 0 - asmWeightedAvgY t y k‖ ^ 2 ≤
      4 * R ^ 2 + (R + Q) ^ 2 := by
    have hprod0 := hilbertProd_norm_sq_eq (x 0) (y 0)
    have hprodStar := hilbertProd_norm_sq_eq xStar yStar
    have hprodHat := hilbertProd_norm_sq_eq (asmWeightedAvgX t x k) (asmWeightedAvgY t y k)
    have hx0_le : ‖x 0‖ ≤ R := by
      have : ‖x 0‖ ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg ‖y 0‖]
      nlinarith [norm_nonneg (x 0), hR]
    have hy0_le : ‖y 0‖ ≤ R := by
      have : ‖y 0‖ ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg ‖x 0‖]
      nlinarith [norm_nonneg (y 0), hR]
    have hxStar_le : ‖xStar‖ ≤ R := by
      have : ‖xStar‖ ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg ‖yStar‖]
      nlinarith [norm_nonneg xStar, hR]
    have hyHat_le : ‖asmWeightedAvgY t y k‖ ≤ Q := by
      have : ‖asmWeightedAvgY t y k‖ ^ 2 ≤ Q ^ 2 := by linarith [sq_nonneg ‖asmWeightedAvgX t x k‖]
      nlinarith [norm_nonneg (asmWeightedAvgY t y k), hQ]
    have h1 : ‖x 0 - xStar‖ ^ 2 ≤ 4 * R ^ 2 := by
      have hn : ‖x 0 - xStar‖ ≤ 2 * R := by
        calc ‖x 0 - xStar‖ ≤ ‖x 0‖ + ‖xStar‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add hx0_le hxStar_le
          _ = 2 * R := by ring
      calc ‖x 0 - xStar‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ = 4 * R ^ 2 := by ring
    have h2 : ‖y 0 - asmWeightedAvgY t y k‖ ^ 2 ≤ (R + Q) ^ 2 := by
      have hn : ‖y 0 - asmWeightedAvgY t y k‖ ≤ R + Q :=
        (norm_sub_le _ _).trans (add_le_add hy0_le hyHat_le)
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2
    linarith
  have hsum_t2 : ∑ i ∈ Finset.range (k + 1), (t i) ^ 2 ≤ S :=
    sum_le_hasSum (Finset.range (k + 1)) (fun j _ ↦ sq_nonneg (t j)) ht_sq_sum
  have hgh_sum : ∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * (‖g i‖ ^ 2 + ‖h i‖ ^ 2) ≤ S * G ^ 2 := by
    calc ∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * (‖g i‖ ^ 2 + ‖h i‖ ^ 2)
        = ∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * ‖WithLp.toLp 2 (g i, h i)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hilbertProd_norm_sq_eq]
      _ ≤ ∑ i ∈ Finset.range (k + 1), (t i) ^ 2 * G ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hgrad i) 2) (sq_nonneg (t i))
      _ = (∑ i ∈ Finset.range (k + 1), (t i) ^ 2) * G ^ 2 := by rw [← Finset.sum_mul]
      _ ≤ S * G ^ 2 := mul_le_mul_of_nonneg_right hsum_t2 (sq_nonneg G)
  obtain ⟨hlo, hhi⟩ := asm_avg_eval_sub_saddle_bounds hX_closed hX_conv hY_closed hY_conv
    hconvex hconcave hxStar hyStar hsp ht0 ht_nonneg htraj k
  have hup : f (asmWeightedAvgX t x k) (asmWeightedAvgY t y k) - f xStar yStar ≤
      (4 * R ^ 2 + (R + Q) ^ 2 + S * G ^ 2) / (2 * asmStepSum t k) := by
    have h1 := div_le_div_of_nonneg_right hnorm_sum_y hdenom_nonneg
    have h2 := div_le_div_of_nonneg_right hgh_sum hdenom_nonneg
    rw [add_div]; linarith
  have hdown : -((4 * R ^ 2 + (R + Q) ^ 2 + S * G ^ 2) / (2 * asmStepSum t k)) ≤
      f (asmWeightedAvgX t x k) (asmWeightedAvgY t y k) - f xStar yStar := by
    have h1 := div_le_div_of_nonneg_right hnorm_sum_x hdenom_nonneg
    have h2 := div_le_div_of_nonneg_right hgh_sum hdenom_nonneg
    rw [add_div]; linarith
  exact abs_le.mpr ⟨hdown, hup⟩

/-- **Theorem 3.2**: under the standing assumptions of
Theorem 3.1, the function values `f(x̂_k, ŷ_k)` at the weighted
ergodic averages converge to `f(x*, y*)` as `k → ∞`. -/
theorem asm_avg_eval_tendsto {X : Set H₁} {Y : Set H₂} {f : H₁ → H₂ → ℝ}
    {t : ℕ → ℝ} {x g : ℕ → H₁} {y h : ℕ → H₂} {xStar : H₁} {yStar : H₂} {R G S : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hY_closed : IsClosed Y) (hY_conv : Convex ℝ Y)
    (hconvex : ∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ f x' y'))
    (hconcave : ∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ f x' y'))
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y) (hsp : IsSaddlePointOn X Y f xStar yStar)
    (hz0 : ‖WithLp.toLp 2 (x 0, y 0)‖ ≤ R) (hzStar : ‖WithLp.toLp 2 (xStar, yStar)‖ ≤ R)
    (hgrad : ∀ k : ℕ, ‖WithLp.toLp 2 (g k, h k)‖ ≤ G)
    (ht0 : 0 < t 0) (ht_nonneg : ∀ j : ℕ, 0 ≤ t j)
    (ht_div : Tendsto (asmStepSum t) atTop atTop)
    (ht_sq_sum : HasSum (fun j : ℕ ↦ (t j) ^ 2) S)
    (htraj : IsAsmTraj X Y f t x g y h) :
    Tendsto (fun k : ℕ ↦ f (asmWeightedAvgX t x k) (asmWeightedAvgY t y k))
      atTop (nhds (f xStar yStar)) := by
  set C : ℝ := 4 * R ^ 2 + (R + (R + Real.sqrt (4 * R ^ 2 + S * G ^ 2))) ^ 2 + S * G ^ 2
  have h2S : Tendsto (fun k : ℕ ↦ 2 * asmStepSum t k) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) ht_div
  have hbound_zero : Tendsto (fun k : ℕ ↦ C / (2 * asmStepSum t k)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop h2S
  have hneg_zero : Tendsto (fun k : ℕ ↦ -(C / (2 * asmStepSum t k))) atTop (nhds 0) := by
    simpa using hbound_zero.neg
  have hdiff_zero :
      Tendsto (fun k : ℕ ↦ f (asmWeightedAvgX t x k) (asmWeightedAvgY t y k) - f xStar yStar)
        atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hneg_zero hbound_zero
      (fun k ↦ (abs_le.mp (abs_asm_avg_eval_sub_saddle_le hX_closed hX_conv hY_closed hY_conv
        hconvex hconcave hxStar hyStar hsp hz0 hzStar hgrad ht0 ht_nonneg ht_sq_sum
        htraj k)).1)
      (fun k ↦ (abs_le.mp (abs_asm_avg_eval_sub_saddle_le hX_closed hX_conv hY_closed hY_conv
        hconvex hconcave hxStar hyStar hsp hz0 hzStar hgrad ht0 ht_nonneg ht_sq_sum
        htraj k)).2)
  simpa using hdiff_zero.add_const (f xStar yStar)

end IterateBoundednessAndConvergence

/-! ### 5. Joint non-vacuity witness on a non-degenerate saddle-point trajectory -/

section NonVacuityWitness

private lemma harmonic_stepSum_ge_log {t : ℕ → ℝ} (ht : ∀ j : ℕ, t j = 1 / ((j : ℝ) + 1))
    (k : ℕ) : Real.log ((k : ℝ) + 2) ≤ asmStepSum t k := by
  induction k with
  | zero =>
    rw [asmStepSum_def, Finset.sum_range_one, ht 0]
    norm_num
    have hlog : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  | succ k ih =>
    rw [asmStepSum_def, Finset.sum_range_succ, ← asmStepSum_def, ht (k + 1)]
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlog_step : Real.log ((k : ℝ) + 3) - Real.log ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 2) := by
      rw [← Real.log_div (by positivity) hk2.ne']
      have h1 : Real.log (((k : ℝ) + 3) / ((k : ℝ) + 2)) ≤
          ((k : ℝ) + 3) / ((k : ℝ) + 2) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by positivity) hk2)
      have h2 : ((k : ℝ) + 3) / ((k : ℝ) + 2) - 1 = 1 / ((k : ℝ) + 2) := by
        field_simp [hk2.ne']; ring
      linarith
    push_cast
    have ha1 : ((k : ℝ) + 1 + 2) = (k : ℝ) + 3 := by ring
    have ha2 : ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 := by ring
    rw [ha1, ha2]
    linarith

private lemma tendsto_harmonic_stepSum {t : ℕ → ℝ} (ht : ∀ j : ℕ, t j = 1 / ((j : ℝ) + 1)) :
    Tendsto (asmStepSum t) atTop atTop := by
  have hlog_div : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact tendsto_atTop_mono (harmonic_stepSum_ge_log ht) hlog_div

private lemma summable_sq_harmonic {t : ℕ → ℝ} (ht : ∀ j : ℕ, t j = 1 / ((j : ℝ) + 1)) :
    Summable (fun j : ℕ ↦ (t j) ^ 2) := by
  refine summable_of_sum_range_le (fun j ↦ sq_nonneg (t j)) (c := 2) fun n ↦ ?_
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ', ht 0]
    have h0 : (1 / (((0 : ℕ) : ℝ) + 1)) ^ 2 = 1 := by norm_num
    rw [h0]
    have htele : ∑ k ∈ Finset.range m, (t (k + 1)) ^ 2 ≤
        ∑ k ∈ Finset.range m, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [ht (k + 1)]
      push_cast
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hdiff : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
          1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
        field_simp [hk1.ne', hk2.ne']; ring
      rw [hdiff, show ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 by ring, one_div_pow]
      refine one_div_le_one_div_of_le (mul_pos hk1 hk2) ?_
      nlinarith
    have hsub := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) m
    simp only [Nat.cast_zero, zero_add, div_one] at hsub
    have hpos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    have hsub' : ∑ k ∈ Finset.range m, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
        1 - 1 / ((m : ℝ) + 1) := by
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hsub
      push_cast; ring
    linarith

/-- **Joint non-vacuity witness**: on the non-degenerate bilinear saddle-point problem
`f x y = x * y` over `X = [-1, 1]` and `Y = [-1, 1]` with saddle point `(x*, y*) = (0, 0)`,
initial point `(x_0, y_0) = (1, 0) ≠ (x*, y*)`, and step sizes `t_k = 1 / (k + 1)`, every
hypothesis of Theorems 3.1 and 3.2 is jointly satisfied by an explicit alternating subgradient
trajectory `((x_k, y_k))_{k ∈ ℕ}`, yielding both convergence conclusions simultaneously. -/
theorem exists_nontrivial_asm_convergence_witness :
    ∃ (X Y : Set ℝ) (f : ℝ → ℝ → ℝ) (t x g y h : ℕ → ℝ) (xStar yStar R G S : ℝ),
      IsClosed X ∧ Convex ℝ X ∧ IsClosed Y ∧ Convex ℝ Y ∧
      (∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ f x' y')) ∧
      (∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ f x' y')) ∧
      xStar ∈ X ∧ yStar ∈ Y ∧ IsSaddlePointOn X Y f xStar yStar ∧
      0 < R ∧ 0 < G ∧
      ‖WithLp.toLp 2 (x 0, y 0)‖ ≤ R ∧ ‖WithLp.toLp 2 (xStar, yStar)‖ ≤ R ∧
      (∀ k : ℕ, ‖WithLp.toLp 2 (g k, h k)‖ ≤ G) ∧
      0 < t 0 ∧ (∀ j : ℕ, 0 ≤ t j) ∧
      Tendsto (asmStepSum t) atTop atTop ∧
      HasSum (fun j : ℕ ↦ (t j) ^ 2) S ∧
      IsAsmTraj X Y f t x g y h ∧
      (x 0, y 0) ≠ (xStar, yStar) ∧
      Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range (k + 1), asmWeight t k i * f (x i) (y i))
        atTop (nhds (f xStar yStar)) ∧
      Tendsto (fun k : ℕ ↦ f (asmWeightedAvgX t x k) (asmWeightedAvgY t y k))
        atTop (nhds (f xStar yStar)) := by
  let X : Set ℝ := Set.Icc (-1) 1
  let Y : Set ℝ := Set.Icc (-1) 1
  let f : ℝ → ℝ → ℝ := fun x y ↦ x * y
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let seq : ℕ → ℝ × ℝ := Nat.rec (1, 0) fun k p ↦
    (metricProj X (p.1 - t k * p.2), metricProj Y (p.2 - t k * (-p.1)))
  let x : ℕ → ℝ := fun k ↦ (seq k).1
  let y : ℕ → ℝ := fun k ↦ (seq k).2
  let g : ℕ → ℝ := fun k ↦ y k
  let h : ℕ → ℝ := fun k ↦ -x k
  have hX_closed : IsClosed X := isClosed_Icc
  have hX_conv : Convex ℝ X := convex_Icc _ _
  have hY_closed : IsClosed Y := isClosed_Icc
  have hY_conv : Convex ℝ Y := convex_Icc _ _
  have htraj : IsAsmTraj X Y f t x g y h := by
    refine ⟨by norm_num [X, x, seq], by norm_num [Y, y, seq], ?_, ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
    · intro k
      have hxk : x k ∈ X := by
        induction k with
        | zero => norm_num [X, x, seq]
        | succ k _ => exact metricProj_mem ⟨0, by norm_num [X]⟩ hX_closed hX_conv _
      rw [mem_subdiffOn_iff hxk]
      intro x' _
      simp only [f, g, RCLike.inner_apply, conj_trivial]
      linarith [show (x' - x k) * y k = x' * y k - x k * y k by ring]
    · intro k
      have hyk : y k ∈ Y := by
        induction k with
        | zero => norm_num [Y, y, seq]
        | succ k _ => exact metricProj_mem ⟨0, by norm_num [Y]⟩ hY_closed hY_conv _
      rw [mem_subdiffOn_iff hyk]
      intro y' _
      simp only [f, h, RCLike.inner_apply, conj_trivial]
      linarith [show (y' - y k) * (-x k) = -(x k * y') + x k * y k by ring]
  have hgrad : ∀ k : ℕ, ‖WithLp.toLp 2 (g k, h k)‖ ≤ Real.sqrt 2 := fun k ↦ by
    have hxk := htraj.mem_left hX_closed hX_conv k
    have hyk := htraj.mem_right hY_closed hY_conv k
    have hx_sq : ‖x k‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs, sq_abs]; nlinarith [hxk.1, hxk.2]
    have hy_sq : ‖y k‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs, sq_abs]; nlinarith [hyk.1, hyk.2]
    have hsq : ‖WithLp.toLp 2 (g k, h k)‖ ^ 2 ≤ 2 := by
      rw [hilbertProd_norm_sq_eq]; simp only [g, h, norm_neg]; linarith
    exact (Real.le_sqrt (norm_nonneg _) (by norm_num)).mpr hsq
  have hsum := summable_sq_harmonic (t := t) (fun _ ↦ rfl)
  obtain ⟨S, hS⟩ := hsum
  have hconvex : ∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ f x' y') := fun y' _ ↦ by
    refine ⟨hX_conv, fun x₁ _ x₂ _ a b _ _ _ ↦ ?_⟩
    simp only [f, smul_eq_mul]; linarith [show (a * x₁ + b * x₂) * y' =
      a * (x₁ * y') + b * (x₂ * y') by ring]
  have hconcave : ∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ f x' y') := fun x' _ ↦ by
    refine ⟨hY_conv, fun y₁ _ y₂ _ a b _ _ _ ↦ ?_⟩
    simp only [f, smul_eq_mul]; linarith [show x' * (a * y₁ + b * y₂) =
      a * (x' * y₁) + b * (x' * y₂) by ring]
  have hsp : IsSaddlePointOn X Y f 0 0 := fun x' _ y' _ ↦ by simp [f]
  have hz0 : ‖WithLp.toLp 2 (x 0, y 0)‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 (x 0, y 0)‖ ^ 2 ≤ 1 := by
      rw [hilbertProd_norm_sq_eq]; norm_num [x, y, seq]
    nlinarith [norm_nonneg (WithLp.toLp 2 (x 0, y 0))]
  have hzStar : ‖WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp
  have ht0 : 0 < t 0 := by norm_num [t]
  have ht_nonneg : ∀ j : ℕ, 0 ≤ t j := fun j ↦ by positivity
  have ht_div : Tendsto (asmStepSum t) atTop atTop := tendsto_harmonic_stepSum (fun _ ↦ rfl)
  refine ⟨X, Y, f, t, x, g, y, h, 0, 0, 1, Real.sqrt 2, S,
    hX_closed, hX_conv, hY_closed, hY_conv, hconvex, hconcave,
    by norm_num [X], by norm_num [Y], hsp, zero_lt_one, by positivity,
    hz0, hzStar, hgrad, ht0, ht_nonneg, ht_div, hS, htraj, by simp [x, y, seq],
    asm_weighted_sum_tendsto hX_closed hX_conv hY_closed hY_conv hconvex hconcave
      (by norm_num [X]) (by norm_num [Y]) hsp hz0 hzStar hgrad
      ht0 ht_nonneg ht_div hS htraj,
    asm_avg_eval_tendsto hX_closed hX_conv hY_closed hY_conv hconvex hconcave
      (by norm_num [X]) (by norm_num [Y]) hsp hz0 hzStar hgrad
      ht0 ht_nonneg ht_div hS htraj⟩

end NonVacuityWitness

end Papers.arxiv_2305_15653
