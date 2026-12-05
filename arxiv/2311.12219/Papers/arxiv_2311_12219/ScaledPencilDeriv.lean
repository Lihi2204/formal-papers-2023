/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2311_12219.ScaledPencilBlocks

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Row-wise `O(z^N)` Bounds and First-Order Derivatives `E_{12}, E_{22}, E_{32}` of `\wh V`

This module proves exact row-wise `O(z^N)` remainder estimates for `hatPencilV` on the block-1
rows and bottom block-3 rows (used to establish exact `O(t^{j/ρ})` order bounds for the
deflating basis blocks `X_1, X_2`), defines `jordanSubHatB` and the first-order derivative blocks
`hatEV12`, `hatEV22`, `hatEV32` preserving `deriv M 0` (`D_{12} P_1`) when `\rho = 1`, and proves
exact `z = 0` matrix derivatives for Hongguo Xu's
*Invariant subspace perturbation of a matrix with Jordan blocks*
(`main.tex`, `arXiv:2311.12219`, Sections 3–4).

## Main declarations

* `Papers.arxiv_2311_12219.scaledExpB_ge_of_hatIdx1`,
  `Papers.arxiv_2311_12219.isBigO_hatPencilV_sub_zero_inl`,
  `Papers.arxiv_2311_12219.isBigO_hatPencilV_sub_zero_inr_bot`:
  row-wise `O(z^N)` remainder bounds as `z → 0`.
* `Papers.arxiv_2311_12219.jordanSubHatB`,
  `Papers.arxiv_2311_12219.jordanSubHatB_jordanD11`:
  generalized Schur-eliminated top subblock for an arbitrary derivative matrix `M₁`.
* `Papers.arxiv_2311_12219.hatEV12`, `Papers.arxiv_2311_12219.hatEV22`,
  `Papers.arxiv_2311_12219.hatEV32`:
  exact `z = 0` derivative blocks `E_{12}, E_{22}, E_{32}` uniformly for `\rho = 1` and
  `\rho \ge 2`.
* `Papers.arxiv_2311_12219.deriv_hatBlock12_hatPencilV_zero`,
  `Papers.arxiv_2311_12219.deriv_hatBlock22_hatPencilV_zero`,
  `Papers.arxiv_2311_12219.deriv_hatBlock32_hatPencilV_zero`:
  exact `z = 0` matrix derivative identities.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.12219`):
* Section 3 (`lines 1040-1200`): `isBigO_hatPencilV_sub_zero_inl`,
  `isBigO_hatPencilV_sub_zero_inr_bot`.
* Section 4 (`lines 1746-1792`): `hatEV12`, `hatEV22`, `hatEV32`, and exact `z = 0` derivatives.

## Formalization Notes

None (the uniform formulas preserve `deriv M 0 = D_{12} P_1` when `\rho = 1`, repairing the
`\rho = 1` omissions in Section 4).
-/

public section

namespace Papers.arxiv_2311_12219

open Matrix Polynomial Filter
open scoped Matrix Matrix.Norms.Elementwise Topology

/-! ### 1. Row-wise `O(z^N)` remainder bounds for `V_{1*}` and `V_{3*}` -/

section RowOrderBounds

variable {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
  {k : ℕ} {s : Fin k → ℕ}

private lemma isBigO_pow_mul_analytic_sub {e N : ℕ} (hN : 1 ≤ N) (he : N ≤ e)
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    (fun z : ℂ ↦ z ^ e * g z - (0 : ℂ) ^ e * g 0) =O[𝓝 (0 : ℂ)] fun z ↦ z ^ N := by
  have he0 : e ≠ 0 := by omega
  simp only [zero_pow he0, zero_mul, sub_zero]
  obtain ⟨δ, hδ, hbd⟩ := Metric.continuousAt_iff.mp hg.continuousAt 1 one_pos
  have hmem : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Metric.ball (0 : ℂ) (min δ 1) :=
    Metric.ball_mem_nhds 0 (lt_min hδ one_pos)
  refine Asymptotics.IsBigO.of_bound (‖g 0‖ + 1) ?_
  filter_upwards [hmem] with z hz
  have hzd : z ∈ Metric.ball (0 : ℂ) δ := Metric.ball_subset_ball (min_le_left _ _) hz
  have hz1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp (Metric.ball_subset_ball (min_le_right _ _) hz)).le
  have hgz : ‖g z‖ ≤ ‖g 0‖ + 1 := by
    have hlt : ‖g z - g 0‖ < 1 := by simpa [dist_eq_norm] using hbd hzd
    linarith [norm_sub_norm_le (g z) (g 0)]
  have hexp : z ^ e = z ^ N * z ^ (e - N) := by
    rw [← pow_add, Nat.add_sub_cancel' he]
  rw [hexp, mul_assoc, norm_mul, norm_pow]
  have hrem : ‖z ^ (e - N) * g z‖ ≤ ‖g 0‖ + 1 := by
    rw [norm_mul, norm_pow]
    calc ‖z‖ ^ (e - N) * ‖g z‖ ≤ 1 * (‖g 0‖ + 1) :=
          mul_le_mul (pow_le_one₀ (norm_nonneg z) hz1) hgz (norm_nonneg _) zero_le_one
      _ = ‖g 0‖ + 1 := one_mul _
  calc ‖z‖ ^ N * ‖z ^ (e - N) * g z‖ ≤ ‖z‖ ^ N * (‖g 0‖ + 1) :=
        mul_le_mul_of_nonneg_left hrem (by positivity)
    _ = (‖g 0‖ + 1) * ‖z‖ ^ N := mul_comm _ _

private lemma isBigO_finset_sum {ι α E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {l : Filter α} {s : Finset ι} {f : ι → α → E} {g : α → F}
    (hf : ∀ i ∈ s, f i =O[l] g) : (fun x ↦ ∑ i ∈ s, f i x) =O[l] g := by
  convert Asymptotics.IsBigO.sum hf using 1
  ext x
  exact (Finset.sum_apply x s f).symm

/-- Lower bound `ρ.1 - p.sub.1 ≤ scaledExpB ρ p.blk.1 j p.sub m` on every `HatIdx1 s ρ` row. -/
theorem scaledExpB_ge_of_hatIdx1 {ρ : Fin k} (p : HatIdx1 s ρ) (j : Fin k)
    (m : Fin (j.1 + 1)) : ρ.1 - p.sub.1 ≤ scaledExpB ρ p.blk.1 j p.sub m := by
  rw [scaledExpB_def, expScaleL_def]
  have hblk : p.blk.1.1 < ρ.1 := p.blk.2
  have h0 : p.blk.1.1 - ρ.1 = 0 := by omega
  rw [h0]
  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
  omega

/-- Every entry in row `.inl p` (`p : HatIdx1 s ρ`) of `hatPencilV z - hatPencilV 0` is
`O(z ^ (ρ.1 - p.sub.1))` as `z → 0`. -/
theorem isBigO_hatPencilV_sub_zero_inl (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) {M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ}
    (hM : AnalyticAt ℂ M 0) (p : HatIdx1 s ρ) (q : HatIdx s ρ) :
    (fun z ↦ hatPencilV Ξ Ξc D ρ M z (.inl p) q -
        hatPencilV Ξ Ξc D ρ M 0 (.inl p) q) =O[𝓝 (0 : ℂ)] fun z ↦ z ^ (ρ.1 - p.sub.1) := by
  have hN : 1 ≤ ρ.1 - p.sub.1 := by
    have hp1 : p.sub.1 ≤ p.blk.1.1 := Nat.lt_succ_iff.mp p.sub.isLt
    have hp2 : p.blk.1.1 < ρ.1 := p.blk.2
    omega
  have hMat := analyticAt_iff.mp hM
  have hsc : ∀ r : JordanIdx s,
      (fun z ↦ scaledV s ρ M z ⟨p.blk.1, p.sub, p.rep⟩ r -
          scaledV s ρ M 0 ⟨p.blk.1, p.sub, p.rep⟩ r) =O[𝓝 (0 : ℂ)] fun z ↦ z ^ (ρ.1 - p.sub.1) :=
    fun r ↦ by
      simpa [scaledV_apply] using
        isBigO_pow_mul_analytic_sub hN (scaledExpB_ge_of_hatIdx1 p r.1 r.2.1)
          (hMat ⟨p.blk.1, p.sub, p.rep⟩ r)
  rcases q with q | q | q
  · simp_rw [hatPencilV_def, submatrix_mul_hatG_inl, hatPermL_apply_inl]
    have h1 := hsc ⟨q.blk.1, q.sub, q.rep⟩
    by_cases hq0 : q.sub.1 = 0
    · simp only [hq0, ↓reduceIte]
      have h2 : (fun z ↦ ∑ i : { i : Fin k // ρ < i }, ∑ u : Fin (s i.1),
          scaledV s ρ M z ⟨p.blk.1, p.sub, p.rep⟩ ⟨i.1, 0, u⟩ *
            jordanG Ξ Ξc D ρ q.blk.1 ⟨i, u⟩ q.rep -
          ∑ i : { i : Fin k // ρ < i }, ∑ u : Fin (s i.1),
            scaledV s ρ M 0 ⟨p.blk.1, p.sub, p.rep⟩ ⟨i.1, 0, u⟩ *
              jordanG Ξ Ξc D ρ q.blk.1 ⟨i, u⟩ q.rep) =O[𝓝 (0 : ℂ)]
          fun z ↦ z ^ (ρ.1 - p.sub.1) := by
        simp_rw [← Finset.sum_sub_distrib, ← sub_mul, mul_comm _ (jordanG Ξ Ξc D ρ q.blk.1 _ _)]
        exact isBigO_finset_sum fun i _ ↦ isBigO_finset_sum fun u _ ↦
          (hsc ⟨i.1, 0, u⟩).const_mul_left _
      simpa [add_sub_add_comm] using h1.add h2
    · simpa [hq0] using h1
  · simp_rw [hatPencilV_def, submatrix_mul_hatG_inr_inl, hatPermL_apply_inl]
    have h1 := hsc ⟨ρ, q.sub, q.rep⟩
    by_cases hq0 : q.sub.1 = 0
    · simp only [hq0, ↓reduceIte]
      have h2 : (fun z ↦ ∑ i : { i : Fin k // ρ < i }, ∑ u : Fin (s i.1),
          scaledV s ρ M z ⟨p.blk.1, p.sub, p.rep⟩ ⟨i.1, 0, u⟩ *
            jordanG Ξ Ξc D ρ ρ ⟨i, u⟩ q.rep -
          ∑ i : { i : Fin k // ρ < i }, ∑ u : Fin (s i.1),
            scaledV s ρ M 0 ⟨p.blk.1, p.sub, p.rep⟩ ⟨i.1, 0, u⟩ *
              jordanG Ξ Ξc D ρ ρ ⟨i, u⟩ q.rep) =O[𝓝 (0 : ℂ)]
          fun z ↦ z ^ (ρ.1 - p.sub.1) := by
        simp_rw [← Finset.sum_sub_distrib, ← sub_mul, mul_comm _ (jordanG Ξ Ξc D ρ ρ _ _)]
        exact isBigO_finset_sum fun i _ ↦ isBigO_finset_sum fun u _ ↦
          (hsc ⟨i.1, 0, u⟩).const_mul_left _
      simpa [add_sub_add_comm] using h1.add h2
    · simpa [hq0] using h1
  · simp_rw [hatPencilV_def, submatrix_mul_hatG_inr_inr, hatPermL_apply_inl]
    exact hsc (hatPermR s ρ (.inr (.inr q)))

/-- Every entry in bottom block-3 row `.inr (.inr (.inr p))` (`p : HatIdx3Bot s ρ`) of
`hatPencilV z - hatPencilV 0` is `O(z ^ (ρ.1 + 1 - expScaleL ρ p.blk.1 p.sub.castSucc))`
as `z → 0`. -/
theorem isBigO_hatPencilV_sub_zero_inr_bot (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) {M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ}
    (hM : AnalyticAt ℂ M 0) (p : HatIdx3Bot s ρ) (q : HatIdx s ρ) :
    (fun z ↦ hatPencilV Ξ Ξc D ρ M z (.inr (.inr (.inr p))) q -
        hatPencilV Ξ Ξc D ρ M 0 (.inr (.inr (.inr p))) q) =O[𝓝 (0 : ℂ)]
      fun z ↦ z ^ (ρ.1 + 1 - expScaleL ρ p.blk.1 p.sub.castSucc) := by
  have hle_succ := expScaleL_le_succ ρ p.blk.1 p.sub.castSucc
  have hne_succ : expScaleL ρ p.blk.1 p.sub.castSucc ≠ ρ.1 + 1 := by
    intro h
    have h' := (expScaleL_eq_succ_iff ρ p.blk.1 p.sub.castSucc).mp h
    have hl := congrArg Fin.val h'.2
    simp only [Fin.val_castSucc, Fin.val_last] at hl
    exact p.sub.isLt.ne hl
  have hN : 1 ≤ ρ.1 + 1 - expScaleL ρ p.blk.1 p.sub.castSucc := by omega
  have hMat := analyticAt_iff.mp hM
  have hsc : ∀ r : JordanIdx s,
      (fun z ↦ scaledV s ρ M z ⟨p.blk.1, p.sub.castSucc, p.rep⟩ r -
          scaledV s ρ M 0 ⟨p.blk.1, p.sub.castSucc, p.rep⟩ r) =O[𝓝 (0 : ℂ)]
        fun z ↦ z ^ (ρ.1 + 1 - expScaleL ρ p.blk.1 p.sub.castSucc) := by
    intro r
    have hge : ρ.1 + 1 - expScaleL ρ p.blk.1 p.sub.castSucc ≤
        scaledExpB ρ p.blk.1 r.1 p.sub.castSucc r.2.1 := by
      rw [scaledExpB_def]; omega
    simpa [scaledV_apply] using
      isBigO_pow_mul_analytic_sub hN hge (hMat ⟨p.blk.1, p.sub.castSucc, p.rep⟩ r)
  rcases q with q | q | q
  · simp_rw [hatPencilV_def, submatrix_mul_hatG_inl, hatPermL_apply_inr_inr_inr]
    have h1 := hsc ⟨q.blk.1, q.sub, q.rep⟩
    by_cases hq0 : q.sub.1 = 0
    · simp only [hq0, ↓reduceIte]
      have h2 : (fun z ↦ ∑ i : { i : Fin k // ρ < i }, ∑ u : Fin (s i.1),
          scaledV s ρ M z ⟨p.blk.1, p.sub.castSucc, p.rep⟩ ⟨i.1, 0, u⟩ *
            jordanG Ξ Ξc D ρ q.blk.1 ⟨i, u⟩ q.rep -
          ∑ i : { i : Fin k // ρ < i }, ∑ u : Fin (s i.1),
            scaledV s ρ M 0 ⟨p.blk.1, p.sub.castSucc, p.rep⟩ ⟨i.1, 0, u⟩ *
              jordanG Ξ Ξc D ρ q.blk.1 ⟨i, u⟩ q.rep) =O[𝓝 (0 : ℂ)]
          fun z ↦ z ^ (ρ.1 + 1 - expScaleL ρ p.blk.1 p.sub.castSucc) := by
        simp_rw [← Finset.sum_sub_distrib, ← sub_mul, mul_comm _ (jordanG Ξ Ξc D ρ q.blk.1 _ _)]
        exact isBigO_finset_sum fun i _ ↦ isBigO_finset_sum fun u _ ↦
          (hsc ⟨i.1, 0, u⟩).const_mul_left _
      simpa [add_sub_add_comm] using h1.add h2
    · simpa [hq0] using h1
  · simp_rw [hatPencilV_def, submatrix_mul_hatG_inr_inl, hatPermL_apply_inr_inr_inr]
    have h1 := hsc ⟨ρ, q.sub, q.rep⟩
    by_cases hq0 : q.sub.1 = 0
    · simp only [hq0, ↓reduceIte]
      have h2 : (fun z ↦ ∑ i : { i : Fin k // ρ < i }, ∑ u : Fin (s i.1),
          scaledV s ρ M z ⟨p.blk.1, p.sub.castSucc, p.rep⟩ ⟨i.1, 0, u⟩ *
            jordanG Ξ Ξc D ρ ρ ⟨i, u⟩ q.rep -
          ∑ i : { i : Fin k // ρ < i }, ∑ u : Fin (s i.1),
            scaledV s ρ M 0 ⟨p.blk.1, p.sub.castSucc, p.rep⟩ ⟨i.1, 0, u⟩ *
              jordanG Ξ Ξc D ρ ρ ⟨i, u⟩ q.rep) =O[𝓝 (0 : ℂ)]
          fun z ↦ z ^ (ρ.1 + 1 - expScaleL ρ p.blk.1 p.sub.castSucc) := by
        simp_rw [← Finset.sum_sub_distrib, ← sub_mul, mul_comm _ (jordanG Ξ Ξc D ρ ρ _ _)]
        exact isBigO_finset_sum fun i _ ↦ isBigO_finset_sum fun u _ ↦
          (hsc ⟨i.1, 0, u⟩).const_mul_left _
      simpa [add_sub_add_comm] using h1.add h2
    · simpa [hq0] using h1
  · simp_rw [hatPencilV_def, submatrix_mul_hatG_inr_inr, hatPermL_apply_inr_inr_inr]
    exact hsc (hatPermR s ρ (.inr (.inr q)))

end RowOrderBounds

/-! ### 2. Exact `z = 0` derivatives `E_{12}, E_{22}, E_{32}` of `\wh V(z)` -/

section HatVDerivatives

variable {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
  {k : ℕ} {s : Fin k → ℕ}

/-- Transformed derivative subblock
`(M₁)_{l+1,1}^{(jm)} + \sum_{i>\rho} (M₁)_{l+1,1}^{(ji)} G_{im}` for an arbitrary
`JordanIdx s × JordanIdx s` matrix `M₁`. -/
noncomputable def jordanSubHatB (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (M₁ : Matrix (JordanIdx s) (JordanIdx s) ℂ)
    (ρ j : Fin k) (l : Fin (j.1 + 1)) (m : Fin k) : Matrix (Fin (s j)) (Fin (s m)) ℂ :=
  jordanSubB M₁ j m l 0 +
    (Matrix.of fun u (p : TailSuccTopIdx s ρ) ↦ jordanSubB M₁ j p.1.1 l 0 u p.2) *
      jordanG Ξ Ξc D ρ m

/-- Definitional unfolding of `jordanSubHatB`. -/
theorem jordanSubHatB_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (M₁ : Matrix (JordanIdx s) (JordanIdx s) ℂ)
    (ρ j : Fin k) (l : Fin (j.1 + 1)) (m : Fin k) :
    jordanSubHatB Ξ Ξc D M₁ ρ j l m =
      jordanSubB M₁ j m l 0 +
        (Matrix.of fun u (p : TailSuccTopIdx s ρ) ↦ jordanSubB M₁ j p.1.1 l 0 u p.2) *
          jordanG Ξ Ξc D ρ m := by rfl

/-- Entrywise formula for `jordanSubHatB`. -/
@[simp, grind =]
theorem jordanSubHatB_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (M₁ : Matrix (JordanIdx s) (JordanIdx s) ℂ)
    (ρ j : Fin k) (l : Fin (j.1 + 1)) (m : Fin k) (u : Fin (s j)) (v : Fin (s m)) :
    jordanSubHatB Ξ Ξc D M₁ ρ j l m u v =
      M₁ ⟨j, l, u⟩ ⟨m, 0, v⟩ +
        ∑ i : { i : Fin k // ρ < i }, ∑ w : Fin (s i.1),
          M₁ ⟨j, l, u⟩ ⟨i.1, 0, w⟩ * jordanG Ξ Ξc D ρ m ⟨i, w⟩ v := by
  simp [jordanSubHatB_def, Matrix.mul_apply, Fintype.sum_sigma]

/-- Setting `M₁ = jordanD11 Ξ Ξc D` in `jordanSubHatB` recovers `jordanHatB`. -/
theorem jordanSubHatB_jordanD11 (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ j : Fin k) (l : Fin (j.1 + 1)) (m : Fin k) :
    jordanSubHatB Ξ Ξc D (jordanD11 Ξ Ξc D) ρ j l m = jordanHatB Ξ Ξc D ρ j l m := by
  ext u v
  simp [Matrix.mul_apply, jordanB_apply]

/-- Exact `z = 0` derivative block `E_{12}` (`lines 1753-1762`). -/
noncomputable def hatEV12 (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) : Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ :=
  Matrix.of fun p q ↦
    if p.blk.1.1 + 1 = ρ.1 ∧ p.sub = Fin.last p.blk.1.1 ∧ q.sub.1 = 0 then
      jordanHatB Ξ Ξc D ρ p.blk.1 (Fin.last p.blk.1.1) ρ p.rep q.rep
    else 0

/-- Definitional unfolding of `hatEV12`. -/
theorem hatEV12_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) :
    hatEV12 Ξ Ξc D ρ = Matrix.of fun p q ↦
      if p.blk.1.1 + 1 = ρ.1 ∧ p.sub = Fin.last p.blk.1.1 ∧ q.sub.1 = 0 then
        jordanHatB Ξ Ξc D ρ p.blk.1 (Fin.last p.blk.1.1) ρ p.rep q.rep
      else 0 := by rfl

/-- Entrywise formula for `hatEV12`. -/
@[simp, grind =]
theorem hatEV12_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (p : HatIdx1 s ρ) (q : HatIdx2 s ρ) :
    hatEV12 Ξ Ξc D ρ p q =
      if p.blk.1.1 + 1 = ρ.1 ∧ p.sub = Fin.last p.blk.1.1 ∧ q.sub.1 = 0 then
        jordanHatB Ξ Ξc D ρ p.blk.1 (Fin.last p.blk.1.1) ρ p.rep q.rep
      else 0 := by rfl

/-- Exact `z = 0` derivative block `E_{22}` (`lines 1763-1768`), incorporating `M₁ = deriv M 0`
(`D_{12} P_1` when `\rho = 1`). -/
noncomputable def hatEV22 (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (M₁ : Matrix (JordanIdx s) (JordanIdx s) ℂ) (ρ : Fin k) :
    Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ :=
  Matrix.of fun p q ↦
    if p.sub = Fin.last ρ.1 ∧ q.sub.1 = 0 then
      jordanSubHatB Ξ Ξc D M₁ ρ ρ (Fin.last ρ.1) ρ p.rep q.rep
    else if p.sub.1 + 1 = ρ.1 ∧ q.sub.1 = 0 then
      jordanHatB Ξ Ξc D ρ ρ p.sub ρ p.rep q.rep
    else if p.sub = Fin.last ρ.1 ∧ q.sub.1 = 1 then
      jordanB Ξ Ξc D ρ ρ (Fin.last ρ.1) q.sub p.rep q.rep
    else 0

/-- Definitional unfolding of `hatEV22`. -/
theorem hatEV22_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (M₁ : Matrix (JordanIdx s) (JordanIdx s) ℂ) (ρ : Fin k) :
    hatEV22 Ξ Ξc D M₁ ρ = Matrix.of fun p q ↦
      if p.sub = Fin.last ρ.1 ∧ q.sub.1 = 0 then
        jordanSubHatB Ξ Ξc D M₁ ρ ρ (Fin.last ρ.1) ρ p.rep q.rep
      else if p.sub.1 + 1 = ρ.1 ∧ q.sub.1 = 0 then
        jordanHatB Ξ Ξc D ρ ρ p.sub ρ p.rep q.rep
      else if p.sub = Fin.last ρ.1 ∧ q.sub.1 = 1 then
        jordanB Ξ Ξc D ρ ρ (Fin.last ρ.1) q.sub p.rep q.rep
      else 0 := by rfl

/-- Entrywise formula for `hatEV22`. -/
@[simp, grind =]
theorem hatEV22_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (M₁ : Matrix (JordanIdx s) (JordanIdx s) ℂ) (ρ : Fin k)
    (p q : HatIdx2 s ρ) :
    hatEV22 Ξ Ξc D M₁ ρ p q =
      if p.sub = Fin.last ρ.1 ∧ q.sub.1 = 0 then
        jordanSubHatB Ξ Ξc D M₁ ρ ρ (Fin.last ρ.1) ρ p.rep q.rep
      else if p.sub.1 + 1 = ρ.1 ∧ q.sub.1 = 0 then
        jordanHatB Ξ Ξc D ρ ρ p.sub ρ p.rep q.rep
      else if p.sub = Fin.last ρ.1 ∧ q.sub.1 = 1 then
        jordanB Ξ Ξc D ρ ρ (Fin.last ρ.1) q.sub p.rep q.rep
      else 0 := by rfl

/-- Exact `z = 0` derivative block `E_{32}` (`lines 1771-1784`), incorporating `M₁ = deriv M 0`
(`D_{12} P_1` and low-order `\wh B` terms when `\rho = 1`). -/
noncomputable def hatEV32 (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (M₁ : Matrix (JordanIdx s) (JordanIdx s) ℂ) (ρ : Fin k) :
    Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ :=
  Matrix.of fun p q ↦ match p with
  | .inl ⟨i, u⟩ =>
      if q.sub.1 = 0 then jordanSubHatB Ξ Ξc D M₁ ρ i.1 (Fin.last i.1.1) ρ u q.rep
      else if q.sub.1 = 1 then jordanB Ξ Ξc D i.1 ρ (Fin.last i.1.1) q.sub u q.rep
      else 0
  | .inr ⟨i, l, u⟩ =>
      if q.sub.1 = 0 ∧ expScaleL ρ i.1 l.castSucc = ρ.1 then
        jordanHatB Ξ Ξc D ρ i.1 l.castSucc ρ u q.rep
      else 0

/-- Definitional unfolding of `hatEV32`. -/
theorem hatEV32_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (M₁ : Matrix (JordanIdx s) (JordanIdx s) ℂ) (ρ : Fin k) :
    hatEV32 Ξ Ξc D M₁ ρ = Matrix.of fun p q ↦ match p with
    | .inl ⟨i, u⟩ =>
        if q.sub.1 = 0 then jordanSubHatB Ξ Ξc D M₁ ρ i.1 (Fin.last i.1.1) ρ u q.rep
        else if q.sub.1 = 1 then jordanB Ξ Ξc D i.1 ρ (Fin.last i.1.1) q.sub u q.rep
        else 0
    | .inr ⟨i, l, u⟩ =>
        if q.sub.1 = 0 ∧ expScaleL ρ i.1 l.castSucc = ρ.1 then
          jordanHatB Ξ Ξc D ρ i.1 l.castSucc ρ u q.rep
        else 0 := by rfl

/-- Entrywise formula for `hatEV32`. -/
@[simp, grind =]
theorem hatEV32_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (M₁ : Matrix (JordanIdx s) (JordanIdx s) ℂ) (ρ : Fin k)
    (p : HatIdx3 s ρ) (q : HatIdx2 s ρ) :
    hatEV32 Ξ Ξc D M₁ ρ p q = match p with
    | .inl ⟨i, u⟩ =>
        if q.sub.1 = 0 then jordanSubHatB Ξ Ξc D M₁ ρ i.1 (Fin.last i.1.1) ρ u q.rep
        else if q.sub.1 = 1 then jordanB Ξ Ξc D i.1 ρ (Fin.last i.1.1) q.sub u q.rep
        else 0
    | .inr ⟨i, l, u⟩ =>
        if q.sub.1 = 0 ∧ expScaleL ρ i.1 l.castSucc = ρ.1 then
          jordanHatB Ξ Ξc D ρ i.1 l.castSucc ρ u q.rep
        else 0 := by rfl

private lemma hasDerivAt_const_add_pow_mul {c : ℂ} {e : ℕ} {g : ℂ → ℂ} {g₀ g₁ : ℂ}
    (hg : HasDerivAt g g₁ 0) (hg0 : g 0 = g₀) :
    HasDerivAt (fun z : ℂ ↦ c + z ^ e * g z)
      (if e = 0 then g₁ else if e = 1 then g₀ else 0) 0 := by
  rcases e with _ | _ | e
  · simpa using hg.const_add c
  · simpa [hg0] using ((hasDerivAt_id (0 : ℂ)).mul hg).const_add c
  · have hpow : HasDerivAt (fun z : ℂ ↦ z ^ (e + 2)) 0 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).fun_pow (e + 2)
    simpa using (hpow.mul hg).const_add c

private lemma hasDerivAt_matrix_entry_zero {l m : Type*} [Fintype l] [Fintype m]
    {M : ℂ → Matrix l m ℂ} (hM : AnalyticAt ℂ M 0) (a : l) (b : m) :
    HasDerivAt (fun z ↦ M z a b) (deriv M 0 a b) 0 := by
  have h1 : HasDerivAt M (Matrix.of fun i j ↦ deriv (fun z ↦ M z i j) 0) 0 :=
    hasDerivAt_matrix_of_entrywise fun i j ↦
      (analyticAt_iff.mp hM i j).differentiableAt.hasDerivAt
  rw [matrix_deriv_of_hasDerivAt h1]
  simpa using (analyticAt_iff.mp hM a b).differentiableAt.hasDerivAt

private lemma hasDerivAt_hatPencilV_col2 (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) {ρ : Fin k} {M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ}
    (hM : AnalyticAt ℂ M 0) (p : HatIdx s ρ) (q : HatIdx2 s ρ) :
    HasDerivAt (fun z ↦ hatPencilV Ξ Ξc D ρ M z p (.inr (.inl q)))
      ((if scaledExpB ρ (hatPermL s ρ p).1 ρ (hatPermL s ρ p).2.1 q.sub = 0 then
          deriv M 0 (hatPermL s ρ p) ⟨ρ, q.sub, q.rep⟩
        else if scaledExpB ρ (hatPermL s ρ p).1 ρ (hatPermL s ρ p).2.1 q.sub = 1 then
          M 0 (hatPermL s ρ p) ⟨ρ, q.sub, q.rep⟩
        else 0) +
        if q.sub.1 = 0 then
          ∑ i : { i : Fin k // ρ < i }, ∑ u : Fin (s i.1),
            (if scaledExpB ρ (hatPermL s ρ p).1 i.1 (hatPermL s ρ p).2.1 0 = 0 then
                deriv M 0 (hatPermL s ρ p) ⟨i.1, 0, u⟩
              else if scaledExpB ρ (hatPermL s ρ p).1 i.1 (hatPermL s ρ p).2.1 0 = 1 then
                M 0 (hatPermL s ρ p) ⟨i.1, 0, u⟩
              else 0) * jordanG Ξ Ξc D ρ ρ ⟨i, u⟩ q.rep
        else 0) 0 := by
  simp_rw [hatPencilV_def, submatrix_mul_hatG_inr_inl, scaledV_apply]
  refine HasDerivAt.add (hasDerivAt_const_add_pow_mul (hasDerivAt_matrix_entry_zero hM _ _) rfl) ?_
  by_cases hq0 : q.sub.1 = 0
  · simp only [hq0, ↓reduceIte]
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun u _ ↦ ?_
    exact HasDerivAt.mul_const
      (hasDerivAt_const_add_pow_mul (hasDerivAt_matrix_entry_zero hM _ _) rfl) _
  · simpa [hq0] using hasDerivAt_const (0 : ℂ) 0

/-- Exact `z = 0` derivative of `hatBlock12 (hatPencilV Ξ Ξc D ρ M ·)` (`E_{12}`). -/
theorem deriv_hatBlock12_hatPencilV_zero {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} {M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ}
    (hM : AnalyticAt ℂ M 0) (hM0 : M 0 = jordanD11 Ξ Ξc D) :
    deriv (fun z ↦ hatBlock12 (hatPencilV Ξ Ξc D ρ M z)) 0 = hatEV12 Ξ Ξc D ρ := by
  refine matrix_deriv_of_hasDerivAt (hasDerivAt_matrix_of_entrywise (A' := hatEV12 Ξ Ξc D ρ)
    fun ⟨⟨jp, hjp⟩, lp, up⟩ ⟨lq, uq⟩ ↦ ?_)
  have hd := hasDerivAt_hatPencilV_col2 Ξ Ξc D hM (.inl ⟨⟨jp, hjp⟩, lp, up⟩) ⟨lq, uq⟩
  simp only [hatBlock12_apply]
  convert hd using 1
  simp only [hatPermL_apply_inl, hatEV12_apply, hM0, jordanHatB_apply, jordanB_apply]
  have hge : ∀ j m, ρ.1 - lp.1 ≤ scaledExpB ρ jp j lp m := fun j m ↦
    scaledExpB_ge_of_hatIdx1 ⟨⟨jp, hjp⟩, lp, up⟩ j m
  have hpos : 1 ≤ ρ.1 - lp.1 := by
    have : lp.1 ≤ jp.1 := Nat.lt_succ_iff.mp lp.isLt; have : jp.1 < ρ.1 := hjp; omega
  have he0a : scaledExpB ρ jp ρ lp lq ≠ 0 := by have := hge ρ lq; omega
  have he0b : ∀ i : { i : Fin k // ρ < i }, scaledExpB ρ jp i.1 lp 0 ≠ 0 := fun i ↦ by
    have := hge i.1 0; omega
  simp only [he0a, ↓reduceIte, he0b]
  have h0 : jp.1 - ρ.1 = 0 := by have : jp.1 < ρ.1 := hjp; omega
  have hl : lp.1 ≤ jp.1 := Nat.lt_succ_iff.mp lp.isLt
  have hj : jp.1 < ρ.1 := hjp
  have hexp_rho :
      scaledExpB ρ jp ρ lp lq = 1 ↔ jp.1 + 1 = ρ.1 ∧ lp = Fin.last jp.1 ∧ lq.1 = 0 := by
    rw [scaledExpB_def, expScaleL_def, expScaleR_def, Fin.ext_iff, Fin.val_last, Nat.sub_self]
    simp only [h0, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    omega
  have hexp_tail (i : { i : Fin k // ρ < i }) :
      scaledExpB ρ jp i.1 lp 0 = 1 ↔ jp.1 + 1 = ρ.1 ∧ lp = Fin.last jp.1 := by
    rw [scaledExpB_def, expScaleL_def, expScaleR_def, Fin.ext_iff, Fin.val_last]
    simp only [h0, Nat.not_lt_zero, ↓reduceIte, Fin.val_zero, Nat.zero_sub, add_zero]
    omega
  by_cases hcond : jp.1 + 1 = ρ.1 ∧ lp = Fin.last jp.1 ∧ lq.1 = 0
  · obtain ⟨hj1, hlp, hq0⟩ := hcond
    have hq_eq : lq = 0 := Fin.ext hq0
    subst hq_eq
    have h1a : scaledExpB ρ jp ρ (Fin.last jp.1) 0 = 1 := hlp ▸ hexp_rho.mpr ⟨hj1, hlp, rfl⟩
    have h1b : ∀ i : { i : Fin k // ρ < i }, scaledExpB ρ jp i.1 (Fin.last jp.1) 0 = 1 :=
      fun i ↦ hlp ▸ (hexp_tail i).mpr ⟨hj1, hlp⟩
    simp only [hj1, hlp, Fin.val_zero, and_self, ↓reduceIte, h1a, h1b]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mul_apply, jordanGBlock_apply, jordanB_apply]
  · have h1a : scaledExpB ρ jp ρ lp lq ≠ 1 := fun h ↦ hcond (hexp_rho.mp h)
    simp only [hcond, ↓reduceIte, h1a]
    split_ifs with hq0
    · have h1b : ∀ i : { i : Fin k // ρ < i }, scaledExpB ρ jp i.1 lp 0 ≠ 1 := fun i h ↦ by
        have h' := (hexp_tail i).mp h
        exact hcond ⟨h'.1, h'.2, hq0⟩
      simp [h1b]
    · simp

/-- Exact `z = 0` derivative of `hatBlock22 (hatPencilV Ξ Ξc D ρ M ·)` (`E_{22}`). -/
theorem deriv_hatBlock22_hatPencilV_zero {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} {M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ}
    (hM : AnalyticAt ℂ M 0) (hM0 : M 0 = jordanD11 Ξ Ξc D) :
    deriv (fun z ↦ hatBlock22 (hatPencilV Ξ Ξc D ρ M z)) 0 =
      hatEV22 Ξ Ξc D (deriv M 0) ρ := by
  refine matrix_deriv_of_hasDerivAt
    (hasDerivAt_matrix_of_entrywise (A' := hatEV22 Ξ Ξc D (deriv M 0) ρ)
      fun ⟨lp, up⟩ ⟨lq, uq⟩ ↦ ?_)
  have hd := hasDerivAt_hatPencilV_col2 Ξ Ξc D hM (.inr (.inl ⟨lp, up⟩)) ⟨lq, uq⟩
  simp only [hatBlock22_apply]
  convert hd using 1
  simp only [hatPermL_apply_inr_inl, hatEV22_apply, hM0, jordanSubHatB_apply, jordanHatB_apply,
    jordanB_apply]
  have hexp_eq : ∀ j (m : Fin (j.1 + 1)),
      scaledExpB ρ ρ j lp m = (ρ.1 - lp.1) + (m.1 - (j.1 - ρ.1)) := fun j m ↦ by
    rw [scaledExpB_def, expScaleL_def, expScaleR_def, Nat.sub_self]; simp
  by_cases hlast : lp = Fin.last ρ.1 <;> by_cases hq0 : lq.1 = 0
  · subst hlast
    have hq_eq : lq = 0 := Fin.ext hq0
    subst hq_eq
    have h0a : scaledExpB ρ ρ ρ (Fin.last ρ.1) 0 = 0 := by rw [hexp_eq]; simp
    have h0b : ∀ i : { i : Fin k // ρ < i }, scaledExpB ρ ρ i.1 (Fin.last ρ.1) 0 = 0 :=
      fun i ↦ by rw [hexp_eq]; simp
    simp [h0a, h0b]
  · subst hlast
    have h0a : scaledExpB ρ ρ ρ (Fin.last ρ.1) lq = lq.1 := by rw [hexp_eq]; simp
    by_cases hq1 : lq.1 = 1
    · simp [hq1, h0a]
    · simp [hq0, hq1, h0a]
  · have hl_lt : lp.1 < ρ.1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp lp.isLt)
      (fun h ↦ hlast (Fin.ext (by simp [h])))
    have hq_eq : lq = 0 := Fin.ext hq0
    subst hq_eq
    have hne0a : scaledExpB ρ ρ ρ lp 0 ≠ 0 := by rw [hexp_eq]; omega
    have hne0b : ∀ i : { i : Fin k // ρ < i }, scaledExpB ρ ρ i.1 lp 0 ≠ 0 :=
      fun i ↦ by rw [hexp_eq]; simp; omega
    by_cases h1 : lp.1 + 1 = ρ.1
    · have h1a : scaledExpB ρ ρ ρ lp 0 = 1 := by rw [hexp_eq]; simp; omega
      have h1b : ∀ i : { i : Fin k // ρ < i }, scaledExpB ρ ρ i.1 lp 0 = 1 :=
        fun i ↦ by rw [hexp_eq]; simp; omega
      simp only [h1a, ↓reduceIte, h1b, hlast, false_and, h1, Fin.val_zero, and_self]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.mul_apply, jordanGBlock_apply, jordanB_apply]
    · have hne1a : scaledExpB ρ ρ ρ lp 0 ≠ 1 := by rw [hexp_eq]; omega
      have hne1b : ∀ i : { i : Fin k // ρ < i }, scaledExpB ρ ρ i.1 lp 0 ≠ 1 :=
        fun i ↦ by rw [hexp_eq]; simp; omega
      simp [hlast, h1, hne0a, hne0b, hne1a, hne1b]
  · have hl_lt : lp.1 < ρ.1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp lp.isLt)
      (fun h ↦ hlast (Fin.ext (by simp [h])))
    have hge2 : 2 ≤ scaledExpB ρ ρ ρ lp lq := by rw [hexp_eq]; simp; omega
    simp [hlast, hq0, show scaledExpB ρ ρ ρ lp lq ≠ 0 by omega,
      show scaledExpB ρ ρ ρ lp lq ≠ 1 by omega]

/-- Exact `z = 0` derivative of `hatBlock32 (hatPencilV Ξ Ξc D ρ M ·)` (`E_{32}`). -/
theorem deriv_hatBlock32_hatPencilV_zero {Ξ : Matrix n (JordanIdx s) ℂ} {Ξc : Matrix n mc ℂ}
    {D : Matrix n n ℂ} {ρ : Fin k} {M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ}
    (hM : AnalyticAt ℂ M 0) (hM0 : M 0 = jordanD11 Ξ Ξc D) :
    deriv (fun z ↦ hatBlock32 (hatPencilV Ξ Ξc D ρ M z)) 0 =
      hatEV32 Ξ Ξc D (deriv M 0) ρ := by
  refine matrix_deriv_of_hasDerivAt
    (hasDerivAt_matrix_of_entrywise (A' := hatEV32 Ξ Ξc D (deriv M 0) ρ)
      fun p ⟨lq, uq⟩ ↦ ?_)
  have hd := hasDerivAt_hatPencilV_col2 Ξ Ξc D hM (.inr (.inr p)) ⟨lq, uq⟩
  simp only [hatBlock32_apply]
  convert hd using 1
  rcases p with ⟨⟨ip, hip⟩, up⟩ | ⟨⟨ip, hip⟩, lp, up⟩
  · simp only [hatPermL_apply_inr_inr_inl, hatEV32_apply, hM0, jordanSubHatB_apply, jordanB_apply]
    have hexp_eq : ∀ j (m : Fin (j.1 + 1)),
        scaledExpB ρ ip j (Fin.last ip.1) m = m.1 - (j.1 - ρ.1) := fun j m ↦ by
      rw [scaledExpB_def, expScaleL_def, expScaleR_def]
      have hρ : ρ.1 ≤ ip.1 := hip.le
      have hnt : ¬ ip.1 < ip.1 - ρ.1 := by omega
      simp [hnt]; omega
    by_cases hq0 : lq.1 = 0
    · have hq_eq : lq = 0 := Fin.ext hq0
      subst hq_eq
      have h0a : scaledExpB ρ ip ρ (Fin.last ip.1) 0 = 0 := by rw [hexp_eq]; simp
      have h0b : ∀ i : { i : Fin k // ρ < i }, scaledExpB ρ ip i.1 (Fin.last ip.1) 0 = 0 :=
        fun i ↦ by rw [hexp_eq]; simp
      simp [h0a, h0b]
    · have h0a : scaledExpB ρ ip ρ (Fin.last ip.1) lq = lq.1 := by rw [hexp_eq]; simp
      by_cases hq1 : lq.1 = 1 <;> simp [hq0, hq1, h0a]
  · simp only [hatPermL_apply_inr_inr_inr, hatEV32_apply, hM0, jordanHatB_apply, jordanB_apply]
    have hexp_l_le : expScaleL ρ ip lp.castSucc ≤ ρ.1 := by
      rw [expScaleL_def]
      have : lp.1 < ip.1 := lp.isLt
      simp only [Fin.val_castSucc]
      split_ifs <;> omega
    have h0a : scaledExpB ρ ip ρ lp.castSucc lq ≠ 0 := by
      rw [scaledExpB_def]; omega
    have h0b : ∀ i : { i : Fin k // ρ < i }, scaledExpB ρ ip i.1 lp.castSucc 0 ≠ 0 := fun i ↦ by
      rw [scaledExpB_def]; omega
    simp only [h0a, ↓reduceIte, h0b]
    by_cases hq0 : lq.1 = 0
    · have hq_eq : lq = 0 := Fin.ext hq0
      subst hq_eq
      have hexp_a : scaledExpB ρ ip ρ lp.castSucc 0 = 1 ↔ expScaleL ρ ip lp.castSucc = ρ.1 := by
        rw [scaledExpB_def, expScaleR_def]; simp; omega
      have hexp_b : ∀ i : { i : Fin k // ρ < i },
          scaledExpB ρ ip i.1 lp.castSucc 0 = 1 ↔ expScaleL ρ ip lp.castSucc = ρ.1 := fun i ↦ by
        rw [scaledExpB_def, expScaleR_def]; simp; omega
      by_cases hexp : expScaleL ρ ip lp.castSucc = ρ.1
      · simp only [Fin.val_zero, hexp, and_self, ↓reduceIte, hexp_a.mpr hexp,
          (hexp_b _).mpr hexp]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Matrix.mul_apply, jordanGBlock_apply, jordanB_apply]
      · simp [hexp, hexp_a, hexp_b]
    · have hge2 : 2 ≤ scaledExpB ρ ip ρ lp.castSucc lq := by
        rw [scaledExpB_def, expScaleR_def]; simp; omega
      simp [hq0, show scaledExpB ρ ip ρ lp.castSucc lq ≠ 1 by omega]

end HatVDerivatives

end Papers.arxiv_2311_12219
