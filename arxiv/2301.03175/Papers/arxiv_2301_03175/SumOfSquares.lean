module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoyong Gu and Junfeng Yang, "Tight Convergence Rate in Subgradient Norm of the Proximal Point
Algorithm", arXiv:2301.03175 (v1), https://arxiv.org/abs/2301.03175v1. Original paper copyright (c)
2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2301_03175/README.md.
-/

public import Papers.arxiv_2301_03175.LagrangeMultipliers

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sum-of-Squares Decomposition and Unit-Radius Subgradient Norm Bound

This module establishes the sum-of-squares decompositions and nonnegativity of the reduced
Lagrangian quadratic form $A_3$ (`Papers.arxiv_2301_03175.lagrangianA3`) over an arbitrary real
inner product space, together with the resulting unit-radius subgradient norm upper bound and
explicit tightness witness.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2301_03175`:

- `Papers.arxiv_2301_03175.lagrangianA3_eq_norm_sq_one`: exact identity
  $A_3 = \|\alpha_1^{-1} x_1\|^2$ in the single-step case $N = 1$.
- `Papers.arxiv_2301_03175.lagrangianA3_eq_sos_sep_one`: sum-of-squares decomposition of $A_3$
  in Case (i) ($N \ge 2$ and $\mathrm{separator}(\alpha, N) = 1$).
- `Papers.arxiv_2301_03175.lagrangianA3_eq_sos_sep_mid`: sum-of-squares decomposition of $A_3$
  in Case (ii) ($2 \le \mathrm{separator}(\alpha, N) \le N - 1$).
- `Papers.arxiv_2301_03175.lagrangianA3_eq_sos_sep_last`: sum-of-squares decomposition of $A_3$
  in Case (iii) ($N \ge 2$ and $\mathrm{separator}(\alpha, N) = N$).
- `Papers.arxiv_2301_03175.lagrangianA3_nonneg`: nonnegativity $0 \le A_3$ for any horizon
  $N \ge 1$ and positive step sizes on $[1, N]$.
- `Papers.arxiv_2301_03175.unit_radius_subgradient_norm_sq_le` and
  `Papers.arxiv_2301_03175.unit_radius_subgradient_norm_le`: unit-radius subgradient norm bounds
  $\|\alpha_N^{-1}(x_{N-1} - x_N)\| \le 1 / \alpha_{1:N}$.
- `Papers.arxiv_2301_03175.exists_unit_radius_subgradient_norm_eq_of_norm_eq_one`: explicit
  unit-direction trajectory attaining equality and driving $A_3$ to $0$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2301.03175v1`, Section 4):
- Sum-of-squares decompositions of $A_3$ in Cases (i)–(iii) and nonnegativity (`main.tex:644–674`):
  `Papers.arxiv_2301_03175.lagrangianA3_eq_norm_sq_one`,
  `Papers.arxiv_2301_03175.lagrangianA3_eq_sos_sep_one`,
  `Papers.arxiv_2301_03175.lagrangianA3_eq_sos_sep_mid`,
  `Papers.arxiv_2301_03175.lagrangianA3_eq_sos_sep_last`, and
  `Papers.arxiv_2301_03175.lagrangianA3_nonneg`.
- Unit-radius subgradient bound (`main.tex:679–683`, $R = 1$ specialization of Theorem 4.1
  ): `Papers.arxiv_2301_03175.unit_radius_subgradient_norm_sq_le`,
  `Papers.arxiv_2301_03175.unit_radius_subgradient_norm_le`, and
  `Papers.arxiv_2301_03175.exists_unit_radius_subgradient_norm_eq_of_norm_eq_one`.

## Formalization Notes

- **Unbound index $k$ in Case (ii) (`main.tex:659`)**: In the displayed Case (ii)
  ($2 \le s \le N - 1$) decomposition of $A_3$, the fourth summand writes
  $\|\alpha_{k+2:N} x_k - \alpha_{k+1:N} x_{k+1}\|^2$ with an unbound index $k$ in place of the
  separator $s$ (compare Case (i) at $s = 1$ on `main.tex:651`, which has
  $\|\alpha_{3:N} x_1 - \alpha_{2:N} x_2\|^2$).
  `Papers.arxiv_2301_03175.lagrangianA3_eq_sos_sep_mid` formalizes the corrected identity with
  $s = \mathrm{separator}(\alpha, N)$ in place of $k$; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2301_03175

open scoped InnerProductSpace

section SumOfSquares

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Inner-product and telescoping helpers for the sum-of-squares identities -/

private lemma norm_smul_sq (a : ℝ) (u : H) :
    ‖a • u‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma norm_sub_smul_sq (a b : ℝ) (u v : H) :
    ‖a • u - b • v‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 - 2 * a * b * ⟪u, v⟫_ℝ + b ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul_sq, norm_smul_sq, real_inner_smul_left, real_inner_smul_right]
  ring

private lemma norm_three_smul_sq (a b c : ℝ) (u v w : H) :
    ‖a • u - b • v + c • w‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + b ^ 2 * ‖v‖ ^ 2 + c ^ 2 * ‖w‖ ^ 2 -
        2 * a * b * ⟪u, v⟫_ℝ + 2 * a * c * ⟪u, w⟫_ℝ - 2 * b * c * ⟪v, w⟫_ℝ := by
  rw [norm_add_sq_real, norm_sub_smul_sq, norm_smul_sq, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
  ring

private lemma inner_smul_sub_neg_right (a : ℝ) (u v : H) :
    ⟪a • (u - v), -v⟫_ℝ = a * (-⟪u, v⟫_ℝ + ‖v‖ ^ 2) := by
  rw [real_inner_smul_left, inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq]
  ring

private noncomputable def tailTerm (α : ℕ → ℝ) (N : ℕ) (x : ℕ → H) (i : ℕ) : ℝ :=
  2 * ((stepSum α 1 i - stepSum α (i + 2) N) / (stepSum α 1 N * α (i + 1)) *
      ⟪(α (i + 1))⁻¹ • (x i - x (i + 1)), x i - x (i + 1)⟫_ℝ +
    (stepSum α 1 i - stepSum α (i + 1) N) / (stepSum α 1 N * α (i + 1)) *
      ⟪(α i)⁻¹ • (x (i - 1) - x i), x (i + 1) - x i⟫_ℝ)

private noncomputable def tailSOS (α : ℕ → ℝ) (N : ℕ) (x : ℕ → H) (i : ℕ) : ℝ :=
  ((stepSum α 1 i - stepSum α (i + 1) N) / stepSum α 1 N) *
    ‖(α i)⁻¹ • x (i - 1) - ((α i + α (i + 1)) / (α i * α (i + 1))) • x i +
      (α (i + 1))⁻¹ • x (i + 1)‖ ^ 2

private noncomputable def tailBdy (α : ℕ → ℝ) (N : ℕ) (x : ℕ → H) (i : ℕ) : ℝ :=
  ((stepSum α 1 i - stepSum α (i + 1) N) / stepSum α 1 N) * ‖(α i)⁻¹ • (x (i - 1) - x i)‖ ^ 2

private lemma tail_vec_eq_sub {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (u v w : H) :
    a⁻¹ • u - ((a + b) / (a * b)) • v + b⁻¹ • w = a⁻¹ • (u - v) - b⁻¹ • (v - w) := by
  have hscalar : (a + b) / (a * b) = a⁻¹ + b⁻¹ := by field_simp; ring
  rw [hscalar, add_smul, smul_sub, smul_sub]
  abel

private lemma tail_step_identity {α : ℕ → ℝ} {N i : ℕ}
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) (hi1 : 1 ≤ i) (hiN : i + 1 ≤ N) (x : ℕ → H) :
    tailTerm α N x i = tailSOS α N x i + (tailBdy α N x (i + 1) - tailBdy α N x i) := by
  have hαi : α i ≠ 0 := (hα i (Finset.mem_Icc.mpr ⟨hi1, by omega⟩)).ne'
  have hαi1 : α (i + 1) ≠ 0 := (hα (i + 1) (Finset.mem_Icc.mpr ⟨by omega, hiN⟩)).ne'
  have hs1N : stepSum α 1 N ≠ 0 := (stepSum_pos (by omega) hα).ne'
  let u : H := (α i)⁻¹ • (x (i - 1) - x i)
  let v : H := (α (i + 1))⁻¹ • (x i - x (i + 1))
  have hv1 : ⟪v, x i - x (i + 1)⟫_ℝ = α (i + 1) * ‖v‖ ^ 2 := by
    have hx : x i - x (i + 1) = α (i + 1) • v := by
      dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ hαi1, one_smul]
    rw [hx, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hv2 : ⟪u, x (i + 1) - x i⟫_ℝ = -α (i + 1) * ⟪u, v⟫_ℝ := by
    have hx : x (i + 1) - x i = (-α (i + 1)) • v := by
      dsimp only [v]; rw [neg_smul, smul_smul, mul_inv_cancel₀ hαi1, one_smul, neg_sub]
    rw [hx, real_inner_smul_right]
  have hvec : ‖(α i)⁻¹ • x (i - 1) - ((α i + α (i + 1)) / (α i * α (i + 1))) • x i +
      (α (i + 1))⁻¹ • x (i + 1)‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := by
    rw [tail_vec_eq_sub hαi hαi1, norm_sub_sq_real]
  have hs_up : stepSum α 1 (i + 1) = stepSum α 1 i + α (i + 1) := stepSum_succ_right (by omega)
  have hs_dn : stepSum α (i + 1) N = α (i + 1) + stepSum α (i + 2) N :=
    stepSum_eq_add_stepSum_succ hiN
  dsimp only [tailTerm, tailSOS, tailBdy]
  rw [Nat.add_sub_cancel]
  change 2 * ((stepSum α 1 i - stepSum α (i + 2) N) / (stepSum α 1 N * α (i + 1)) *
        ⟪v, x i - x (i + 1)⟫_ℝ +
      (stepSum α 1 i - stepSum α (i + 1) N) / (stepSum α 1 N * α (i + 1)) *
        ⟪u, x (i + 1) - x i⟫_ℝ) =
    (stepSum α 1 i - stepSum α (i + 1) N) / stepSum α 1 N *
      ‖(α i)⁻¹ • x (i - 1) - ((α i + α (i + 1)) / (α i * α (i + 1))) • x i +
        (α (i + 1))⁻¹ • x (i + 1)‖ ^ 2 +
      ((stepSum α 1 (i + 1) - stepSum α (i + 2) N) / stepSum α 1 N * ‖v‖ ^ 2 -
        (stepSum α 1 i - stepSum α (i + 1) N) / stepSum α 1 N * ‖u‖ ^ 2)
  rw [hv1, hv2, hvec, hs_up, hs_dn]
  field_simp
  ring

private lemma tail_telescope {α : ℕ → ℝ} {N m : ℕ}
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) (hm1 : 1 ≤ m) (hmN : m ≤ N - 1) (x : ℕ → H) :
    -‖(α N)⁻¹ • (x (N - 1) - x N)‖ ^ 2 +
        2 * ∑ i ∈ Finset.Icc m (N - 1),
          ((stepSum α 1 i - stepSum α (i + 2) N) / (stepSum α 1 N * α (i + 1)) *
              ⟪(α (i + 1))⁻¹ • (x i - x (i + 1)), x i - x (i + 1)⟫_ℝ +
            (stepSum α 1 i - stepSum α (i + 1) N) / (stepSum α 1 N * α (i + 1)) *
              ⟪(α i)⁻¹ • (x (i - 1) - x i), x (i + 1) - x i⟫_ℝ) =
      ((stepSum α 1 m - stepSum α (m + 1) N) / stepSum α 1 N) *
          (‖(α (m + 1))⁻¹ • (x m - x (m + 1))‖ ^ 2 -
            2 * ⟪(α m)⁻¹ • (x (m - 1) - x m), (α (m + 1))⁻¹ • (x m - x (m + 1))⟫_ℝ) +
        ∑ i ∈ Finset.Icc (m + 1) (N - 1), tailSOS α N x i := by
  have hN : 2 ≤ N := by omega
  have hs1N : stepSum α 1 N ≠ 0 := (stepSum_pos (by omega) hα).ne'
  have hαm : α m ≠ 0 := (hα m (Finset.mem_Icc.mpr ⟨hm1, by omega⟩)).ne'
  have hαm1 : α (m + 1) ≠ 0 := (hα (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).ne'
  have hsum : 2 * ∑ i ∈ Finset.Icc m (N - 1),
        ((stepSum α 1 i - stepSum α (i + 2) N) / (stepSum α 1 N * α (i + 1)) *
            ⟪(α (i + 1))⁻¹ • (x i - x (i + 1)), x i - x (i + 1)⟫_ℝ +
          (stepSum α 1 i - stepSum α (i + 1) N) / (stepSum α 1 N * α (i + 1)) *
            ⟪(α i)⁻¹ • (x (i - 1) - x i), x (i + 1) - x i⟫_ℝ) =
      (∑ i ∈ Finset.Icc m (N - 1), tailSOS α N x i) +
        (tailBdy α N x N - tailBdy α N x m) := by
    rw [Finset.mul_sum]
    have hcongr : ∀ i ∈ Finset.Icc m (N - 1),
        tailTerm α N x i = tailSOS α N x i + (tailBdy α N x (i + 1) - tailBdy α N x i) := by
      intro i hi
      simp only [Finset.mem_Icc] at hi
      exact tail_step_identity hα (by omega) (by omega) x
    change ∑ i ∈ Finset.Icc m (N - 1), tailTerm α N x i = _
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib,
      sum_Icc_sub_eq (tailBdy α N x) (by omega), Nat.sub_add_cancel (by omega)]
  have hins : Finset.Icc m (N - 1) = insert m (Finset.Icc (m + 1) (N - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : m ∉ Finset.Icc (m + 1) (N - 1) := by simp
  have hbN : tailBdy α N x N = ‖(α N)⁻¹ • (x (N - 1) - x N)‖ ^ 2 := by
    dsimp only [tailBdy]
    rw [stepSum_of_gt (Nat.lt_succ_self N), sub_zero, div_self hs1N, one_mul]
  have hbm : tailSOS α N x m - tailBdy α N x m =
      ((stepSum α 1 m - stepSum α (m + 1) N) / stepSum α 1 N) *
        (‖(α (m + 1))⁻¹ • (x m - x (m + 1))‖ ^ 2 -
          2 * ⟪(α m)⁻¹ • (x (m - 1) - x m), (α (m + 1))⁻¹ • (x m - x (m + 1))⟫_ℝ) := by
    dsimp only [tailSOS, tailBdy]
    rw [tail_vec_eq_sub hαm hαm1, norm_sub_sq_real]
    ring
  rw [hsum, hins, Finset.sum_insert hnotmem, hbN]
  linarith

private noncomputable def headPartA (α : ℕ → ℝ) (N : ℕ) (x : ℕ → H) (i : ℕ) : ℝ :=
  (2 / (stepSum α i N * stepSum α (i + 1) N)) * ⟪x (i - 1) - x i, -x i⟫_ℝ

private noncomputable def headPartB (α : ℕ → ℝ) (N : ℕ) (x : ℕ → H) (i : ℕ) : ℝ :=
  (2 * stepSum α 1 i / (stepSum α 1 N * stepSum α (i + 1) N * α (i + 1))) * ‖x i - x (i + 1)‖ ^ 2

private noncomputable def headSOS (α : ℕ → ℝ) (N : ℕ) (x : ℕ → H) (k : ℕ) : ℝ :=
  ((α (k + 1) * stepSum α 1 N + 2 * stepSum α 1 k * stepSum α (k + 2) N) /
    (stepSum α 1 N * α (k + 1))) *
    ‖(stepSum α (k + 1) N)⁻¹ • x k - (stepSum α (k + 2) N)⁻¹ • x (k + 1)‖ ^ 2

private noncomputable def headBdy (α : ℕ → ℝ) (N : ℕ) (x : ℕ → H) (k : ℕ) : ℝ :=
  ((stepSum α (k + 1) N - stepSum α 1 k) / (stepSum α 1 N * (stepSum α (k + 1) N) ^ 2)) *
    ‖x k‖ ^ 2

private lemma head_step_identity {α : ℕ → ℝ} {N k : ℕ}
    (hα : ∀ j ∈ Finset.Icc 1 N, 0 < α j) (hkN : k + 2 ≤ N) (x : ℕ → H) :
    headPartB α N x k + headPartA α N x (k + 1) =
      headSOS α N x k + (headBdy α N x (k + 1) - headBdy α N x k) := by
  have hA : 0 ≤ stepSum α 1 k :=
    stepSum_nonneg (fun j hj ↦ (hα j (by simp only [Finset.mem_Icc] at hj ⊢; omega)).le)
  have hc : 0 < α (k + 1) := hα (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hB : 0 < stepSum α (k + 2) N :=
    stepSum_pos_of_subinterval hα (by omega) (by omega) le_rfl
  have hs1 : stepSum α 1 (k + 1) = stepSum α 1 k + α (k + 1) :=
    stepSum_succ_right (i := 1) (j := k) (by omega)
  have hs2 : stepSum α (k + 1) N = α (k + 1) + stepSum α (k + 2) N :=
    stepSum_eq_add_stepSum_succ (by omega)
  have hs3 : stepSum α 1 N = stepSum α 1 k + α (k + 1) + stepSum α (k + 2) N := by
    rw [← hs1, ← stepSum_add_stepSum (i := 1) (k := k + 1) (j := N) (by omega) (by omega)]
  dsimp only [headPartB, headPartA, headSOS, headBdy]
  rw [Nat.add_sub_cancel, norm_sub_sq_real, norm_sub_smul_sq,
    inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq, hs3, hs1, hs2]
  field_simp
  ring

private lemma head_sum_shift (α : ℕ → ℝ) (N : ℕ) (x : ℕ → H) {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ Finset.Icc 1 m, (headPartA α N x i + headPartB α N x i) =
      (∑ k ∈ Finset.Icc 0 (m - 1), (headPartB α N x k + headPartA α N x (k + 1))) +
        headPartB α N x m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with h0 | hpos
    · obtain rfl : m = 0 := by omega
      have hb0 : headPartB α N x 0 = 0 := by
        dsimp only [headPartB]
        rw [stepSum_of_gt Nat.zero_lt_one]
        ring
      simp [hb0]
    · have hins1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hins2 : Finset.Icc 0 m = insert m (Finset.Icc 0 (m - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hn1 : m + 1 ∉ Finset.Icc 1 m := by simp
      have hn2 : m ∉ Finset.Icc 0 (m - 1) := by simp; omega
      rw [Nat.add_sub_cancel, hins1, Finset.sum_insert hn1, ih (by omega), hins2,
        Finset.sum_insert hn2]
      ring

private lemma head_telescope {α : ℕ → ℝ} {N m : ℕ}
    (hα : ∀ j ∈ Finset.Icc 1 N, 0 < α j) (hm1 : 1 ≤ m) (hmN : m + 1 ≤ N) (x : ℕ → H) :
    1 / (stepSum α 1 N) ^ 2 * ‖x 0‖ ^ 2 +
        2 * ∑ i ∈ Finset.Icc 1 m,
          (α i / (stepSum α i N * stepSum α (i + 1) N) *
              ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ +
            stepSum α 1 i / (stepSum α 1 N * stepSum α (i + 1) N) *
              ⟪(α (i + 1))⁻¹ • (x i - x (i + 1)), x i - x (i + 1)⟫_ℝ) =
      ‖(stepSum α 1 N)⁻¹ • x 0 - (stepSum α 2 N)⁻¹ • x 1‖ ^ 2 +
        (∑ i ∈ Finset.Icc 1 (m - 1), headSOS α N x i) +
        headBdy α N x m + headPartB α N x m := by
  have hs1N : stepSum α 1 N ≠ 0 := (stepSum_pos (by omega) hα).ne'
  have hα1 : α 1 ≠ 0 := (hα 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).ne'
  have hterm : 2 * ∑ i ∈ Finset.Icc 1 m,
        (α i / (stepSum α i N * stepSum α (i + 1) N) *
            ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ +
          stepSum α 1 i / (stepSum α 1 N * stepSum α (i + 1) N) *
            ⟪(α (i + 1))⁻¹ • (x i - x (i + 1)), x i - x (i + 1)⟫_ℝ) =
      ∑ i ∈ Finset.Icc 1 m, (headPartA α N x i + headPartB α N x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    simp only [Finset.mem_Icc] at hi
    have hαi : α i ≠ 0 := (hα i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)).ne'
    have hαi1 : α (i + 1) ≠ 0 := (hα (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).ne'
    dsimp only [headPartA, headPartB]
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have htel : ∑ k ∈ Finset.Icc 0 (m - 1), (headPartB α N x k + headPartA α N x (k + 1)) =
      (∑ k ∈ Finset.Icc 0 (m - 1), headSOS α N x k) +
        (headBdy α N x m - headBdy α N x 0) := by
    have hcongr : ∀ k ∈ Finset.Icc 0 (m - 1),
        headPartB α N x k + headPartA α N x (k + 1) =
          headSOS α N x k + (headBdy α N x (k + 1) - headBdy α N x k) := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      exact head_step_identity hα (by omega) x
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib,
      sum_Icc_sub_eq (headBdy α N x) (by omega), Nat.sub_add_cancel hm1]
  have hins0 : Finset.Icc 0 (m - 1) = insert 0 (Finset.Icc 1 (m - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hn0 : (0 : ℕ) ∉ Finset.Icc 1 (m - 1) := by simp
  have hs0 : headSOS α N x 0 = ‖(stepSum α 1 N)⁻¹ • x 0 - (stepSum α 2 N)⁻¹ • x 1‖ ^ 2 := by
    dsimp only [headSOS]
    rw [stepSum_of_gt Nat.zero_lt_one]
    field_simp
    ring
  have hb0 : headBdy α N x 0 = 1 / (stepSum α 1 N) ^ 2 * ‖x 0‖ ^ 2 := by
    dsimp only [headBdy]
    rw [stepSum_of_gt Nat.zero_lt_one, sub_zero]
    field_simp
  rw [hterm, head_sum_shift α N x hm1, htel, hins0, Finset.sum_insert hn0, hs0, hb0]
  ring

/-- General three-vector scalar identity closing the separator boundary in both Case (i) ($A = 0$)
and Case (ii) ($A = \alpha_{1:s-1}$). -/
private lemma middle_boundary_sos {A c₁ c₂ R : ℝ}
    (hA : 0 ≤ A) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hR : 0 ≤ R) (u v w : H) :
    ((c₁ + c₂ + R - A) / ((A + c₁ + c₂ + R) * (c₁ + c₂ + R) ^ 2)) * ‖u‖ ^ 2 +
        (2 * A / ((A + c₁ + c₂ + R) * (c₁ + c₂ + R) * c₁)) * ‖u - v‖ ^ 2 +
        (2 * (c₁ + c₂ + R - A) / ((A + c₁ + c₂ + R) * (c₁ + c₂ + R))) *
          ⟪c₁⁻¹ • (u - v), -v⟫_ℝ +
        ((A + c₁ - (c₂ + R)) / (A + c₁ + c₂ + R)) *
          (‖c₂⁻¹ • (v - w)‖ ^ 2 - 2 * ⟪c₁⁻¹ • (u - v), c₂⁻¹ • (v - w)⟫_ℝ) =
      ((c₁ * (A + c₁ + c₂ + R) + 2 * A * (c₂ + R)) / ((A + c₁ + c₂ + R) * c₁)) *
          ‖(c₁ + c₂ + R)⁻¹ • u -
            ((c₂ * (A + c₁ + c₂ + R) + (c₁ + c₂ + R) * (A + c₁ - (c₂ + R))) /
              (c₂ * (c₁ * (A + c₁ + c₂ + R) + 2 * A * (c₂ + R)))) • v +
            ((c₁ + c₂ + R) * (A + c₁ - (c₂ + R)) /
              (c₂ * (c₁ * (A + c₁ + c₂ + R) + 2 * A * (c₂ + R)))) • w‖ ^ 2 +
        ((A + c₁ - (c₂ + R)) * (c₁ + c₂ + R - A) /
          ((A + c₁ + c₂ + R) * c₁ * c₂ ^ 2 *
            (c₁ * (A + c₁ + c₂ + R) + 2 * A * (c₂ + R)))) *
          ‖R • v - (c₂ + R) • w‖ ^ 2 := by
  have huv_vw : ⟪c₁⁻¹ • (u - v), c₂⁻¹ • (v - w)⟫_ℝ =
      (c₁ * c₂)⁻¹ * (⟪u, v⟫_ℝ - ⟪u, w⟫_ℝ - ‖v‖ ^ 2 + ⟪v, w⟫_ℝ) := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq, mul_inv]
    ring
  rw [norm_sub_sq_real, inner_smul_sub_neg_right, norm_smul_sq, norm_sub_sq_real, huv_vw,
    norm_three_smul_sq, norm_sub_smul_sq]
  have h_uu :
      (c₁ + c₂ + R - A) / ((A + c₁ + c₂ + R) * (c₁ + c₂ + R) ^ 2) +
        2 * A / ((A + c₁ + c₂ + R) * (c₁ + c₂ + R) * c₁) =
      (c₁ * (A + c₁ + c₂ + R) + 2 * A * (c₂ + R)) / ((A + c₁ + c₂ + R) * c₁) *
        ((c₁ + c₂ + R)⁻¹) ^ 2 := by
    field_simp; ring
  have h_vv :
      2 * A / ((A + c₁ + c₂ + R) * (c₁ + c₂ + R) * c₁) +
        2 * (c₁ + c₂ + R - A) / ((A + c₁ + c₂ + R) * (c₁ + c₂ + R)) * c₁⁻¹ +
        (A + c₁ - (c₂ + R)) / (A + c₁ + c₂ + R) * ((c₂⁻¹) ^ 2 + 2 * (c₁ * c₂)⁻¹) =
      (c₁ * (A + c₁ + c₂ + R) + 2 * A * (c₂ + R)) / ((A + c₁ + c₂ + R) * c₁) *
          ((c₂ * (A + c₁ + c₂ + R) + (c₁ + c₂ + R) * (A + c₁ - (c₂ + R))) /
            (c₂ * (c₁ * (A + c₁ + c₂ + R) + 2 * A * (c₂ + R)))) ^ 2 +
        (A + c₁ - (c₂ + R)) * (c₁ + c₂ + R - A) /
          ((A + c₁ + c₂ + R) * c₁ * c₂ ^ 2 *
            (c₁ * (A + c₁ + c₂ + R) + 2 * A * (c₂ + R))) * R ^ 2 := by
    field_simp; ring
  have h_ww :
      (A + c₁ - (c₂ + R)) / (A + c₁ + c₂ + R) * (c₂⁻¹) ^ 2 =
      (c₁ * (A + c₁ + c₂ + R) + 2 * A * (c₂ + R)) / ((A + c₁ + c₂ + R) * c₁) *
          ((c₁ + c₂ + R) * (A + c₁ - (c₂ + R)) /
            (c₂ * (c₁ * (A + c₁ + c₂ + R) + 2 * A * (c₂ + R)))) ^ 2 +
        (A + c₁ - (c₂ + R)) * (c₁ + c₂ + R - A) /
          ((A + c₁ + c₂ + R) * c₁ * c₂ ^ 2 *
            (c₁ * (A + c₁ + c₂ + R) + 2 * A * (c₂ + R))) * (c₂ + R) ^ 2 := by
    field_simp; ring
  have h_uv :
      -(4 * A / ((A + c₁ + c₂ + R) * (c₁ + c₂ + R) * c₁) +
          2 * (c₁ + c₂ + R - A) / ((A + c₁ + c₂ + R) * (c₁ + c₂ + R)) * c₁⁻¹ +
          2 * ((A + c₁ - (c₂ + R)) / (A + c₁ + c₂ + R)) * (c₁ * c₂)⁻¹) =
      -(2 * ((c₁ * (A + c₁ + c₂ + R) + 2 * A * (c₂ + R)) / ((A + c₁ + c₂ + R) * c₁)) *
        (c₁ + c₂ + R)⁻¹ *
        ((c₂ * (A + c₁ + c₂ + R) + (c₁ + c₂ + R) * (A + c₁ - (c₂ + R))) /
          (c₂ * (c₁ * (A + c₁ + c₂ + R) + 2 * A * (c₂ + R))))) := by
    field_simp; ring
  have h_uw :
      2 * ((A + c₁ - (c₂ + R)) / (A + c₁ + c₂ + R)) * (c₁ * c₂)⁻¹ =
      2 * ((c₁ * (A + c₁ + c₂ + R) + 2 * A * (c₂ + R)) / ((A + c₁ + c₂ + R) * c₁)) *
        (c₁ + c₂ + R)⁻¹ *
        ((c₁ + c₂ + R) * (A + c₁ - (c₂ + R)) /
          (c₂ * (c₁ * (A + c₁ + c₂ + R) + 2 * A * (c₂ + R)))) := by
    field_simp
  have h_vw :
      -(2 * ((A + c₁ - (c₂ + R)) / (A + c₁ + c₂ + R)) * ((c₂⁻¹) ^ 2 + (c₁ * c₂)⁻¹)) =
      -(2 * ((c₁ * (A + c₁ + c₂ + R) + 2 * A * (c₂ + R)) / ((A + c₁ + c₂ + R) * c₁)) *
          ((c₂ * (A + c₁ + c₂ + R) + (c₁ + c₂ + R) * (A + c₁ - (c₂ + R))) /
            (c₂ * (c₁ * (A + c₁ + c₂ + R) + 2 * A * (c₂ + R)))) *
          ((c₁ + c₂ + R) * (A + c₁ - (c₂ + R)) /
            (c₂ * (c₁ * (A + c₁ + c₂ + R) + 2 * A * (c₂ + R)))) +
        2 * ((A + c₁ - (c₂ + R)) * (c₁ + c₂ + R - A) /
          ((A + c₁ + c₂ + R) * c₁ * c₂ ^ 2 *
            (c₁ * (A + c₁ + c₂ + R) + 2 * A * (c₂ + R)))) * R * (c₂ + R)) := by
    field_simp; ring
  linear_combination
    ‖u‖ ^ 2 * h_uu + ‖v‖ ^ 2 * h_vv + ‖w‖ ^ 2 * h_ww +
      ⟪u, v⟫_ℝ * h_uv + ⟪u, w⟫_ℝ * h_uw + ⟪v, w⟫_ℝ * h_vw

/-! ### Main sum-of-squares decompositions and nonnegativity of `lagrangianA3` -/

/-- Exact evaluation $A_3 = \|\alpha_1^{-1} x_1\|^2$ in the single-step case $N = 1$. -/
theorem lagrangianA3_eq_norm_sq_one {α : ℕ → ℝ} (hα1 : 0 < α 1) (x : ℕ → H) :
    lagrangianA3 α 1 x = ‖(α 1)⁻¹ • x 1‖ ^ 2 := by
  have hα : ∀ k ∈ Finset.Icc 1 1, 0 < α k := by
    intro k hk; simp only [Finset.mem_Icc] at hk
    obtain rfl : k = 1 := by omega
    exact hα1
  have hsMem := Finset.mem_Icc.mp (separator_mem_Icc le_rfl hα)
  have hs1 : separator α 1 = 1 := by omega
  have hIcc : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty_of_lt Nat.zero_lt_one
  rw [lagrangianA3_def, hs1, Nat.sub_self, hIcc, Finset.sum_empty, mul_zero, add_zero,
    Finset.sum_empty, mul_zero, add_zero, stepSum_self, stepSum_of_gt Nat.zero_lt_one, sub_zero,
    norm_smul_sq, norm_sub_sq_real, inner_smul_sub_neg_right, norm_smul_sq]
  field_simp
  ring

/-- Sum-of-squares decomposition of $A_3$ in Case (i): $N \ge 2$ and
$\mathrm{separator}(\alpha, N) = 1$. -/
theorem lagrangianA3_eq_sos_sep_one {α : ℕ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) (hs : separator α N = 1) (x : ℕ → H) :
    lagrangianA3 α N x =
      ‖(stepSum α 1 N)⁻¹ • x 0 - ((α 1 - stepSum α 3 N) / (α 1 * α 2)) • x 1 +
          ((α 1 - stepSum α 2 N) / (α 1 * α 2)) • x 2‖ ^ 2 +
        ((α 1 - stepSum α 2 N) / (stepSum α 1 N * α 1 ^ 2 * α 2 ^ 2)) *
          ‖stepSum α 3 N • x 1 - stepSum α 2 N • x 2‖ ^ 2 +
        ∑ i ∈ Finset.Icc 2 (N - 1),
          ((stepSum α 1 i - stepSum α (i + 1) N) / stepSum α 1 N) *
            ‖(α i)⁻¹ • x (i - 1) - ((α i + α (i + 1)) / (α i * α (i + 1))) • x i +
              (α (i + 1))⁻¹ • x (i + 1)‖ ^ 2 := by
  have hα1 : 0 < α 1 := hα 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hα2 : 0 < α 2 := hα 2 (Finset.mem_Icc.mpr ⟨by omega, hN⟩)
  have hR : 0 ≤ stepSum α 3 N :=
    stepSum_nonneg (fun k hk ↦ (hα k (by simp only [Finset.mem_Icc] at hk ⊢; omega)).le)
  have hs1N : 0 < stepSum α 1 N := stepSum_pos (by omega) hα
  have htel := tail_telescope hα le_rfl (by omega : 1 ≤ N - 1) x
  have hs_2N : stepSum α 2 N = α 2 + stepSum α 3 N := stepSum_eq_add_stepSum_succ hN
  have hs_1N : stepSum α 1 N = α 1 + α 2 + stepSum α 3 N := by
    rw [stepSum_eq_add_stepSum_succ (by omega), hs_2N, ← add_assoc]
  have hmid := middle_boundary_sos (le_refl (0 : ℝ)) hα1 hα2 hR (x 0) (x 1) (x 2)
  simp only [zero_add, sub_zero, mul_zero, zero_mul, zero_div, add_zero] at hmid
  rw [← hs_1N, ← hs_2N] at hmid
  have hc0 : stepSum α 1 N / (stepSum α 1 N * stepSum α 1 N ^ 2) = 1 / stepSum α 1 N ^ 2 := by
    field_simp
  have hc1 : α 1 * stepSum α 1 N / (stepSum α 1 N * α 1) = 1 := by field_simp
  have hc2 : (α 2 * stepSum α 1 N + stepSum α 1 N * (α 1 - stepSum α 2 N)) /
      (α 2 * (α 1 * stepSum α 1 N)) = (α 1 - stepSum α 3 N) / (α 1 * α 2) := by
    rw [hs_2N]; field_simp; ring
  have hc3 : stepSum α 1 N * (α 1 - stepSum α 2 N) / (α 2 * (α 1 * stepSum α 1 N)) =
      (α 1 - stepSum α 2 N) / (α 1 * α 2) := by field_simp
  have hc4 : (α 1 - stepSum α 2 N) * stepSum α 1 N /
      (stepSum α 1 N * α 1 * α 2 ^ 2 * (α 1 * stepSum α 1 N)) =
      (α 1 - stepSum α 2 N) / (stepSum α 1 N * α 1 ^ 2 * α 2 ^ 2) := by field_simp
  rw [hc0, hc1, one_mul, hc2, hc3, hc4] at hmid
  have hIcc0 : Finset.Icc 1 (1 - 1) = ∅ := Finset.Icc_eq_empty_of_lt Nat.zero_lt_one
  rw [lagrangianA3_def, hs, hIcc0, Finset.sum_empty, mul_zero, add_zero]
  dsimp only [tailSOS] at htel
  rw [Nat.sub_self, stepSum_of_gt Nat.zero_lt_one, sub_zero]
  rw [stepSum_self] at htel
  linarith

/-- Sum-of-squares decomposition of $A_3$ in Case (ii):
$2 \le \mathrm{separator}(\alpha, N) \le N - 1$. -/
theorem lagrangianA3_eq_sos_sep_mid {α : ℕ → ℝ} {N : ℕ}
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k)
    (hs1 : 2 ≤ separator α N) (hs2 : separator α N ≤ N - 1) (x : ℕ → H) :
    lagrangianA3 α N x =
      ‖(stepSum α 1 N)⁻¹ • x 0 - (stepSum α 2 N)⁻¹ • x 1‖ ^ 2 +
        ∑ i ∈ Finset.Icc 1 (separator α N - 2),
          ((α (i + 1) * stepSum α 1 N + 2 * stepSum α 1 i * stepSum α (i + 2) N) /
            (stepSum α 1 N * α (i + 1))) *
            ‖(stepSum α (i + 1) N)⁻¹ • x i - (stepSum α (i + 2) N)⁻¹ • x (i + 1)‖ ^ 2 +
        ((α (separator α N) * stepSum α 1 N +
            2 * stepSum α 1 (separator α N - 1) * stepSum α (separator α N + 1) N) /
          (stepSum α 1 N * α (separator α N))) * lagrangianA4 α N (separator α N) x +
        ((stepSum α 1 (separator α N) - stepSum α (separator α N + 1) N) *
          (stepSum α (separator α N) N - stepSum α 1 (separator α N - 1)) /
          (stepSum α 1 N * α (separator α N) * α (separator α N + 1) ^ 2 *
            (α (separator α N) * stepSum α 1 N +
              2 * stepSum α 1 (separator α N - 1) * stepSum α (separator α N + 1) N))) *
          ‖stepSum α (separator α N + 2) N • x (separator α N) -
            stepSum α (separator α N + 1) N • x (separator α N + 1)‖ ^ 2 +
        ∑ i ∈ Finset.Icc (separator α N + 1) (N - 1),
          ((stepSum α 1 i - stepSum α (i + 1) N) / stepSum α 1 N) *
            ‖(α i)⁻¹ • x (i - 1) - ((α i + α (i + 1)) / (α i * α (i + 1))) • x i +
              (α (i + 1))⁻¹ • x (i + 1)‖ ^ 2 := by
  rw [lagrangianA3_def, lagrangianA4_def]
  set s := separator α N
  have hhead := head_telescope hα (m := s - 1) (by omega) (by omega) x
  have htail := tail_telescope hα (m := s) (by omega) hs2 x
  have hαs_pos : 0 < α s := hα s (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hαs1_pos : 0 < α (s + 1) := hα (s + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hsA_pos : 0 < stepSum α 1 (s - 1) :=
    stepSum_pos_of_subinterval hα le_rfl (by omega) (by omega)
  have hR_nonneg : 0 ≤ stepSum α (s + 2) N :=
    stepSum_nonneg (fun k hk ↦ (hα k (by simp only [Finset.mem_Icc] at hk ⊢; omega)).le)
  have heq_s1N : stepSum α (s + 1) N = α (s + 1) + stepSum α (s + 2) N :=
    stepSum_eq_add_stepSum_succ (by omega)
  have heq_sN : stepSum α s N = α s + α (s + 1) + stepSum α (s + 2) N := by
    rw [stepSum_eq_add_stepSum_succ (by omega), heq_s1N, ← add_assoc]
  have heq_1s : stepSum α 1 s = stepSum α 1 (s - 1) + α s := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ s)] using
      stepSum_succ_right (α := α) (i := 1) (j := s - 1) (by omega)
  have heq_1N : stepSum α 1 N =
      stepSum α 1 (s - 1) + α s + α (s + 1) + stepSum α (s + 2) N := by
    rw [← stepSum_add_stepSum (i := 1) (k := s) (j := N) (by omega) (by omega),
      heq_1s, heq_s1N]
    ring
  have hmid := middle_boundary_sos hsA_pos.le hαs_pos hαs1_pos hR_nonneg
    (x (s - 1)) (x s) (x (s + 1))
  rw [← heq_1N, ← heq_sN, ← heq_1s, ← heq_s1N] at hmid
  have hsub1 : s - 1 - 1 = s - 2 := by omega
  have hsub2 : s - 1 + 1 = s := by omega
  dsimp only [headBdy, headPartB, headSOS, tailSOS] at hhead htail
  rw [hsub1, hsub2] at hhead
  linarith

/-- Sum-of-squares decomposition of $A_3$ in Case (iii): $N \ge 2$ and
$\mathrm{separator}(\alpha, N) = N$. -/
theorem lagrangianA3_eq_sos_sep_last {α : ℕ → ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) (hs : separator α N = N) (x : ℕ → H) :
    lagrangianA3 α N x =
      ‖(stepSum α 1 N)⁻¹ • x 0 - (stepSum α 2 N)⁻¹ • x 1‖ ^ 2 +
        ∑ i ∈ Finset.Icc 1 (N - 2),
          ((α (i + 1) * stepSum α 1 N + 2 * stepSum α 1 i * stepSum α (i + 2) N) /
            (stepSum α 1 N * α (i + 1))) *
            ‖(stepSum α (i + 1) N)⁻¹ • x i - (stepSum α (i + 2) N)⁻¹ • x (i + 1)‖ ^ 2 +
        ((α N - stepSum α 1 (N - 1)) / (stepSum α 1 N * α N ^ 2)) * ‖x N‖ ^ 2 := by
  have hhead := head_telescope hα (m := N - 1) (by omega) (by omega) x
  have hαN : 0 < α N := hα N (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hsA : 0 < stepSum α 1 (N - 1) :=
    stepSum_pos_of_subinterval hα le_rfl (by omega) (by omega)
  have heq_1N : stepSum α 1 N = stepSum α 1 (N - 1) + α N := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ N)] using
      stepSum_succ_right (α := α) (i := 1) (j := N - 1) (by omega)
  have hsub1 : N - 1 - 1 = N - 2 := by omega
  have hsub2 : N - 1 + 1 = N := by omega
  dsimp only [headBdy, headPartB, headSOS] at hhead
  rw [hsub1, hsub2, stepSum_self] at hhead
  rw [lagrangianA3_def, hs, Finset.Icc_eq_empty_of_lt (by omega : N - 1 < N), Finset.sum_empty,
    mul_zero, add_zero, stepSum_self]
  have hbdy :
      -‖(α N)⁻¹ • (x (N - 1) - x N)‖ ^ 2 +
        2 * (α N - stepSum α 1 (N - 1)) / (stepSum α 1 N * α N) *
          ⟪(α N)⁻¹ • (x (N - 1) - x N), -x N⟫_ℝ +
        (α N - stepSum α 1 (N - 1)) / (stepSum α 1 N * α N ^ 2) * ‖x (N - 1)‖ ^ 2 +
        2 * stepSum α 1 (N - 1) / (stepSum α 1 N * α N * α N) * ‖x (N - 1) - x N‖ ^ 2 =
      ((α N - stepSum α 1 (N - 1)) / (stepSum α 1 N * α N ^ 2)) * ‖x N‖ ^ 2 := by
    rw [norm_smul_sq, norm_sub_sq_real, inner_smul_sub_neg_right, heq_1N]
    field_simp
    ring
  linarith

/-- Nonnegativity $0 \le A_3$ for any horizon $N \ge 1$, positive step sizes on $[1, N]$, and
sequence $x : \mathbb{N} \to H$ in a real inner product space. -/
theorem lagrangianA3_nonneg {α : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) (x : ℕ → H) :
    0 ≤ lagrangianA3 α N x := by
  rcases eq_or_lt_of_le hN with hN1 | hN2
  · obtain rfl : N = 1 := hN1.symm
    rw [lagrangianA3_eq_norm_sq_one (hα 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)) x]
    positivity
  · have hsM := Finset.mem_Icc.mp (separator_mem_Icc hN hα)
    have hs1N : 0 < stepSum α 1 N := stepSum_pos hN hα
    have htail_nonneg : ∀ m, separator α N ≤ m →
        0 ≤ ∑ i ∈ Finset.Icc m (N - 1),
          ((stepSum α 1 i - stepSum α (i + 1) N) / stepSum α 1 N) *
            ‖(α i)⁻¹ • x (i - 1) - ((α i + α (i + 1)) / (α i * α (i + 1))) • x i +
              (α (i + 1))⁻¹ • x (i + 1)‖ ^ 2 := by
      intro m hm
      refine Finset.sum_nonneg (fun i hi ↦ ?_)
      simp only [Finset.mem_Icc] at hi
      have hgt := stepSum_gt_of_separator_le (i := i) hN hα (by omega) (by omega)
      have hnum : 0 ≤ stepSum α 1 i - stepSum α (i + 1) N := by linarith
      positivity
    have hhead_nonneg : ∀ m, m + 2 ≤ N →
        0 ≤ ∑ i ∈ Finset.Icc 1 m,
          ((α (i + 1) * stepSum α 1 N + 2 * stepSum α 1 i * stepSum α (i + 2) N) /
            (stepSum α 1 N * α (i + 1))) *
            ‖(stepSum α (i + 1) N)⁻¹ • x i - (stepSum α (i + 2) N)⁻¹ • x (i + 1)‖ ^ 2 := by
      intro m hm
      refine Finset.sum_nonneg (fun i hi ↦ ?_)
      simp only [Finset.mem_Icc] at hi
      have hαi1 : 0 < α (i + 1) := hα (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hs1i : 0 < stepSum α 1 i :=
        stepSum_pos_of_subinterval hα le_rfl hi.1 (by omega)
      have hsi2 : 0 < stepSum α (i + 2) N :=
        stepSum_pos_of_subinterval hα (by omega) (by omega) le_rfl
      positivity
    rcases eq_or_lt_of_le hsM.1 with hs1 | hs2
    · rw [lagrangianA3_eq_sos_sep_one hN2 hα hs1.symm x]
      have hgt := separator_gt hN hα
      rw [← hs1, stepSum_self] at hgt
      have hnum : 0 ≤ α 1 - stepSum α 2 N := by linarith
      have hα1 : 0 < α 1 := hα 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
      have hα2 : 0 < α 2 := hα 2 (Finset.mem_Icc.mpr ⟨by omega, hN2⟩)
      have ht := htail_nonneg 2 (by omega)
      positivity
    · rcases eq_or_lt_of_le hsM.2 with hsN | hsLt
      · rw [lagrangianA3_eq_sos_sep_last hN2 hα hsN x]
        have hle := separator_le hN hα
        rw [hsN, stepSum_self] at hle
        have hnum : 0 ≤ α N - stepSum α 1 (N - 1) := by linarith
        have hαN : 0 < α N := hα N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)
        have hh := hhead_nonneg (N - 2) (by omega)
        positivity
      · rw [lagrangianA3_eq_sos_sep_mid hα hs2 (by omega) x, lagrangianA4_def]
        set s := separator α N
        have hgt : 0 < stepSum α 1 s - stepSum α (s + 1) N :=
          sub_pos.mpr (separator_gt hN hα)
        have hle : 0 ≤ stepSum α s N - stepSum α 1 (s - 1) :=
          sub_nonneg.mpr (separator_le hN hα)
        have hαs : 0 < α s := hα s (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hαs1 : 0 < α (s + 1) := hα (s + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hsA : 0 < stepSum α 1 (s - 1) :=
          stepSum_pos_of_subinterval hα le_rfl (by omega) (by omega)
        have hsB : 0 < stepSum α (s + 1) N :=
          stepSum_pos_of_subinterval hα (by omega) (by omega) le_rfl
        have hh := hhead_nonneg (s - 2) (by omega)
        have ht := htail_nonneg (s + 1) (by omega)
        positivity

/-- Unit-radius squared subgradient norm bound
$\|\alpha_N^{-1}(x_{N-1} - x_N)\|^2 \le 1 / \alpha_{1:N}^2$ for any feasible solution of the
reduced performance estimation inequalities. -/
theorem unit_radius_subgradient_norm_sq_le
    {α : ℕ → ℝ} {N : ℕ} {fVal : ℕ → ℝ} {x : ℕ → H}
    (hN : 1 ≤ N) (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k)
    (hx0 : ‖x 0‖ ^ 2 ≤ 1) (hfN : 0 ≤ fVal N)
    (hOpt : ∀ i ∈ Finset.Icc 1 N, fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ ≤ 0)
    (hInterp : ∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j →
      fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), x j - x i⟫_ℝ ≤ fVal j) :
    ‖(α N)⁻¹ • (x (N - 1) - x N)‖ ^ 2 ≤ 1 / (stepSum α 1 N) ^ 2 := by
  have hbound := norm_sub_div_sq_le_inv_stepSum_sq_sub_lagrangianA3 hN hα hx0 hfN hOpt hInterp
  have hnonneg := lagrangianA3_nonneg hN hα x
  linarith

/-- Unit-radius subgradient norm bound $\|\alpha_N^{-1}(x_{N-1} - x_N)\| \le 1 / \alpha_{1:N}$ for
any feasible solution of the reduced performance estimation inequalities. -/
theorem unit_radius_subgradient_norm_le
    {α : ℕ → ℝ} {N : ℕ} {fVal : ℕ → ℝ} {x : ℕ → H}
    (hN : 1 ≤ N) (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k)
    (hx0 : ‖x 0‖ ^ 2 ≤ 1) (hfN : 0 ≤ fVal N)
    (hOpt : ∀ i ∈ Finset.Icc 1 N, fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ ≤ 0)
    (hInterp : ∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j →
      fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), x j - x i⟫_ℝ ≤ fVal j) :
    ‖(α N)⁻¹ • (x (N - 1) - x N)‖ ≤ 1 / stepSum α 1 N := by
  have hsq := unit_radius_subgradient_norm_sq_le hN hα hx0 hfN hOpt hInterp
  have hs1N : 0 < stepSum α 1 N := stepSum_pos hN hα
  have hsq' : ‖(α N)⁻¹ • (x (N - 1) - x N)‖ ^ 2 ≤ (1 / stepSum α 1 N) ^ 2 := by
    simpa [div_pow] using hsq
  exact (abs_le_of_sq_le_sq' hsq' (by positivity)).2

/-- Tightness and joint non-vacuity of the unit-radius performance estimation bound along any unit
direction $u \in H$: the explicit extremal trajectory
$x_i = -(\alpha_{i+1:N} / \alpha_{1:N}) u$, $f_i = \alpha_{i+1:N} / \alpha_{1:N}^2$ satisfies all
constraints with equality, achieves $\|\alpha_N^{-1}(x_{N-1} - x_N)\| = 1 / \alpha_{1:N}$, and
drives $A_3$ to $0$. -/
theorem exists_unit_radius_subgradient_norm_eq_of_norm_eq_one
    {α : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N) (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k)
    {u : H} (hu : ‖u‖ = 1) :
    ∃ (fVal : ℕ → ℝ) (x : ℕ → H),
      ‖x 0‖ ^ 2 ≤ 1 ∧
      0 ≤ fVal N ∧
      (∀ i ∈ Finset.Icc 1 N, fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ ≤ 0) ∧
      (∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j →
        fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), x j - x i⟫_ℝ ≤ fVal j) ∧
      ‖(α N)⁻¹ • (x (N - 1) - x N)‖ = 1 / stepSum α 1 N ∧
      lagrangianA3 α N x = 0 := by
  have hs1N : 0 < stepSum α 1 N := stepSum_pos hN hα
  have hs1N_ne : stepSum α 1 N ≠ 0 := hs1N.ne'
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  let fVal : ℕ → ℝ := fun i ↦ stepSum α (i + 1) N / (stepSum α 1 N) ^ 2
  let x : ℕ → H := fun i ↦ (-(stepSum α (i + 1) N / stepSum α 1 N)) • u
  have hstep :
      ∀ i ∈ Finset.Icc 1 N, (α i)⁻¹ • (x (i - 1) - x i) = (-(1 / stepSum α 1 N)) • u := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    have hαi : α i ≠ 0 := (hα i (Finset.mem_Icc.mpr hi)).ne'
    have hsp : stepSum α i N = α i + stepSum α (i + 1) N := stepSum_eq_add_stepSum_succ hi.2
    dsimp only [x]
    rw [Nat.sub_add_cancel hi.1, ← sub_smul, smul_smul]
    congr 1
    rw [hsp]
    field_simp
    ring
  have hx0 : ‖x 0‖ ^ 2 ≤ 1 := by
    dsimp only [x]
    rw [norm_smul_sq, hu, one_pow, mul_one, zero_add, div_self hs1N_ne]
    norm_num
  have hfN : 0 ≤ fVal N := by
    dsimp only [fVal]
    rw [stepSum_of_gt (Nat.lt_succ_self N), zero_div]
  have hOpt : ∀ i ∈ Finset.Icc 1 N, fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ ≤ 0 := by
    intro i hi
    rw [hstep i hi]
    dsimp only [fVal, x]
    rw [← neg_smul, neg_neg, real_inner_smul_left, real_inner_smul_right, huu]
    have : stepSum α (i + 1) N / stepSum α 1 N ^ 2 +
        -(1 / stepSum α 1 N) * (stepSum α (i + 1) N / stepSum α 1 N * 1) = 0 := by
      field_simp; ring
    linarith
  have hInterp : ∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j →
      fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), x j - x i⟫_ℝ ≤ fVal j := by
    intro i hi j _ _
    rw [hstep i hi]
    dsimp only [fVal, x]
    rw [← sub_smul, real_inner_smul_left, real_inner_smul_right, huu]
    have : stepSum α (i + 1) N / stepSum α 1 N ^ 2 +
        -(1 / stepSum α 1 N) *
          ((-(stepSum α (j + 1) N / stepSum α 1 N) -
            -(stepSum α (i + 1) N / stepSum α 1 N)) * 1) =
        stepSum α (j + 1) N / stepSum α 1 N ^ 2 := by
      field_simp; ring
    linarith
  have hnorm : ‖(α N)⁻¹ • (x (N - 1) - x N)‖ = 1 / stepSum α 1 N := by
    rw [hstep N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩), norm_smul, hu, mul_one, Real.norm_eq_abs,
      abs_neg, abs_of_pos (by positivity)]
  have hA3 : lagrangianA3 α N x = 0 := by
    have hb := norm_sub_div_sq_le_inv_stepSum_sq_sub_lagrangianA3 hN hα hx0 hfN hOpt hInterp
    have hn := lagrangianA3_nonneg hN hα x
    rw [hnorm, div_pow, one_pow] at hb
    linarith
  exact ⟨fVal, x, hx0, hfN, hOpt, hInterp, hnorm, hA3⟩

end SumOfSquares

end Papers.arxiv_2301_03175
