module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Junhyung Lyle Kim, Cruz
   Barnum, Anastasios Kyrillidis, "On the Error-Propagation of Inexact Hotelling's Deflation for
   Principal Component Analysis", arXiv:2310.04283 (v1), https://arxiv.org/abs/2310.04283.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04283.AgnosticError
public import Papers.arxiv_2310_04283.NeumannSubspace
public import Papers.arxiv_2310_04283.PowerIterationTools

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Error Propagation When Using Power Iteration in Hotelling's Deflation

This module formalizes the power-iteration deflation procedure and its constant-base error
propagation analysis (Section 4 and Appendices B.2–B.3 of `arXiv:2310.04283v1`) under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2310_04283.powerIterDeflation`: the recursive power-iteration deflation
  sequence `v_k = powerIter Σ_k x_{0,k} t` where `Σ_k = empiricalDeflation S.sigma v k`.
* `Papers.arxiv_2310_04283.powerIterGrowthConst` and
  `Papers.arxiv_2310_04283.powerIterGrowthMax`: the step growth constant
  `𝒢_k = 1 + c₀ λ_k* λ_{k+1}* / 𝒯_k` and uniform growth constant `𝒢 = max_{k < K} 𝒢_k`.
* `Papers.arxiv_2310_04283.deflatedTopEigenvalue_ge_weighted`,
  `Papers.arxiv_2310_04283.deflatedSubEigenvalue_abs_le_weighted`, and
  `Papers.arxiv_2310_04283.deflatedRatio_le_weighted`: Weyl eigenvalue and spectral-ratio
  bounds `|σ_j(Σ_k)| / λ_k ≤ (7 λ_{k+1}* + λ_k*) / (7 λ_k* + λ_{k+1}*)` under
  `‖Σ_k - Σ_k*‖_F ≤ (1 / 8) 𝒯_k`.
* `Papers.arxiv_2310_04283.powerIterDeflation_inner_uStar_tail_le`: inductive unrolling of
  `|⟪v_{k'}, u_j*⟫|` and `‖(Σ_k - Σ_k*) u_j*‖` yielding
  `|⟪u_k, u_j*⟫| ≤ (16 c₀ / (7 𝒯_k)) (λ_j* / λ_k*)^t` for `j > k`.
* `Papers.arxiv_2310_04283.pw_top_eig_diff_corrected`: corrected top-eigenvector bound with
  `(24 / 5) / λ_k*^2` in place of `4.8 / λ_k*` and growth factor `1 + c₀ λ_k* / 𝒯_k`.
* `Papers.arxiv_2310_04283.counterexample_pw_top_eig_diff_missing_sq`: explicit 3-dimensional
  counterexample showing the literal `4.8 / λ_k*` statement in Lemma 4.8
  fails when `λ_k* < 1`.

## Source correspondence

* Recursive power-iteration deflation:
  `powerIterDeflation`, `powerIterDeflation_apply`, `norm_powerIterDeflation`.
* Growth constant `𝒢_k`, `𝒢`:
  `powerIterGrowthConst`, `powerIterGrowthMax`, `correctedGrowthConst`.
* Tail eigenvector alignment & corrected Lemma 4.8: `powerIterDeflation_inner_uStar_tail_le`,
  `pw_top_eig_diff_corrected`, `counterexample_pw_top_eig_diff_missing_sq`.
* Spectral ratio and Weyl bounds used in Theorem 4.1:
  `deflatedTopEigenvalue_ge_weighted`, `deflatedTopEigenvalue_pos`,
  `deflatedSubEigenvalue_abs_le_weighted`, `deflatedRatio_le_weighted`.

## Formalization Notes

* In Lemma 4.8 (`arXiv:2310.04283v1`), the display and proof drop the square on
  `λ_k*` when passing from Lemma 4.7 (`2.4 / λ_k*^2`) to `4.8 / λ_k*`,
  causing the literal `4.8 / λ_k*` bound to fail for `λ_k* < 1`
  (`counterexample_pw_top_eig_diff_missing_sq`), whereas the corrected bound holds with
  `(24 / 5) / λ_k*^2` (`pw_top_eig_diff_corrected`) and `λ_k*` cancels in Theorem 4.1.
* In Lemma 4.8 (`arXiv:2310.04283v1`), propagating the omitted `σ_j*`
  numerator correction from Lemma 4.4 changes the per-step growth factor in
  the proof from `𝒢_k = 1 + c₀ λ_k* λ_{k+1}* / 𝒯_k` to `1 + c₀ λ_k* / 𝒯_k`.
-/

public section

namespace Papers.arxiv_2310_04283

open Matrix
open scoped RealInnerProductSpace BigOperators

/-! ### Recursive Power-Iteration Deflation Sequence and Growth Constants -/

private noncomputable def powerIterDeflationStep {d : ℕ} (S : SpectrumSetup d)
    (x₀ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ℕ → Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d))
  | 0 => (S.sigma, fun k ↦ if k = 0 then powerIter S.sigma (x₀ 0) t else 0)
  | n + 1 =>
    let prev := powerIterDeflationStep S x₀ t n
    let M := deflateStep prev.1 (prev.2 n)
    let vn1 := powerIter M (x₀ (n + 1)) t
    (M, fun k ↦ if k = n + 1 then vn1 else prev.2 k)

private theorem powerIterDeflationStep_fst_eq {d : ℕ} (S : SpectrumSetup d)
    (x₀ : ℕ → EuclideanSpace ℝ (Fin d)) (t n : ℕ) :
    (powerIterDeflationStep S x₀ t n).1 =
      empiricalDeflation S.sigma (fun k ↦ (powerIterDeflationStep S x₀ t k).2 k) n ∧
      ∀ k ≤ n, (powerIterDeflationStep S x₀ t n).2 k =
        (powerIterDeflationStep S x₀ t k).2 k := by
  induction n with
  | zero =>
    refine ⟨rfl, fun k hk ↦ ?_⟩
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    rfl
  | succ n ih =>
    rcases ih with ⟨ih1, ih2⟩
    refine ⟨?_, fun k hk ↦ ?_⟩
    · change deflateStep (powerIterDeflationStep S x₀ t n).1
        ((powerIterDeflationStep S x₀ t n).2 n) =
          deflateStep (empiricalDeflation S.sigma
            (fun j ↦ (powerIterDeflationStep S x₀ t j).2 j) n)
            ((powerIterDeflationStep S x₀ t n).2 n)
      rw [ih1]
    · by_cases hkn : k = n + 1
      · subst hkn; rfl
      · have hle : k ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne hk hkn)
        change (if k = n + 1 then _ else (powerIterDeflationStep S x₀ t n).2 k) = _
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkn), ih2 k hle]

/-- Recursive power-iteration Hotelling deflation sequence: at step `k`, `v_k` is the `t`-step
normalized power iterate of `Σ_k = empiricalDeflation S.sigma (powerIterDeflation S x₀ t) k`
initialized at `x₀ k`. -/
@[nolint defsWithUnderscore]
noncomputable def powerIterDeflation {d : ℕ} (S : SpectrumSetup d)
    (x₀ : ℕ → EuclideanSpace ℝ (Fin d)) (t k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (powerIterDeflationStep S x₀ t k).2 k

/-- Unfolding identity for `powerIterDeflation`:
`v_k = powerIter (empiricalDeflation S.sigma (powerIterDeflation S x₀ t) k) (x₀ k) t`. -/
theorem powerIterDeflation_apply {d : ℕ} (S : SpectrumSetup d)
    (x₀ : ℕ → EuclideanSpace ℝ (Fin d)) (t k : ℕ) :
    powerIterDeflation S x₀ t k =
      powerIter (empiricalDeflation S.sigma (powerIterDeflation S x₀ t) k) (x₀ k) t := by
  rcases k with _ | k
  · simp [powerIterDeflation, powerIterDeflationStep, empiricalDeflation_zero]
  · have hprev := powerIterDeflationStep_fst_eq S x₀ t k
    dsimp only [powerIterDeflation, powerIterDeflationStep]
    simp only [↓reduceIte, hprev.1]
    rfl

/-- Whenever `‖x₀ k‖ = 1` and the unnormalized `t`-step iterate is nonzero, `powerIterDeflation`
has unit Euclidean norm `‖v_k‖ = 1`. -/
theorem norm_powerIterDeflation {d : ℕ} (S : SpectrumSetup d)
    (x₀ : ℕ → EuclideanSpace ℝ (Fin d)) (t k : ℕ) (hx₀ : ‖x₀ k‖ = 1)
    (hne : powerIterUnnorm (empiricalDeflation S.sigma (powerIterDeflation S x₀ t) k)
      (x₀ k) t ≠ 0) :
    ‖powerIterDeflation S x₀ t k‖ = 1 := by
  rw [powerIterDeflation_apply]
  exact norm_powerIter (empiricalDeflation S.sigma (powerIterDeflation S x₀ t) k) hne (Or.inr hx₀)

/-- Paper's per-step growth constant `𝒢_k = 1 + c₀ λ_k* λ_{k+1}* / (λ_k* - λ_{k+1}*)` when
`k + 1 < d` (and `1` otherwise). -/
@[nolint defsWithUnderscore]
noncomputable def powerIterGrowthConst {d : ℕ} (S : SpectrumSetup d) (c₀ : ℝ) (k : ℕ) : ℝ :=
  if h : k + 1 < d then
    1 + c₀ * (S.lamStar ⟨k, Nat.lt_of_succ_lt h⟩ * S.lamStar ⟨k + 1, h⟩) /
      (S.lamStar ⟨k, Nat.lt_of_succ_lt h⟩ - S.lamStar ⟨k + 1, h⟩)
  else 1

/-- Unfolding lemma for `powerIterGrowthConst` when `k + 1 < d`. -/
theorem powerIterGrowthConst_of_lt {d : ℕ} (S : SpectrumSetup d) (c₀ : ℝ) {k : ℕ}
    (hk : k + 1 < d) :
    powerIterGrowthConst S c₀ k =
      1 + c₀ * (S.lamStar ⟨k, Nat.lt_of_succ_lt hk⟩ * S.lamStar ⟨k + 1, hk⟩) /
        (S.lamStar ⟨k, Nat.lt_of_succ_lt hk⟩ - S.lamStar ⟨k + 1, hk⟩) := by
  change (if h : k + 1 < d then
      1 + c₀ * (S.lamStar ⟨k, Nat.lt_of_succ_lt h⟩ * S.lamStar ⟨k + 1, h⟩) /
        (S.lamStar ⟨k, Nat.lt_of_succ_lt h⟩ - S.lamStar ⟨k + 1, h⟩)
    else 1) = _
  simp [hk]

/-- Unfolding lemma for `powerIterGrowthConst` when `d ≤ k + 1`. -/
theorem powerIterGrowthConst_of_le {d : ℕ} (S : SpectrumSetup d) (c₀ : ℝ) {k : ℕ}
    (hk : d ≤ k + 1) : powerIterGrowthConst S c₀ k = 1 := by
  have h : ¬ k + 1 < d := not_lt.mpr hk
  change (if h' : k + 1 < d then
      1 + c₀ * (S.lamStar ⟨k, Nat.lt_of_succ_lt h'⟩ * S.lamStar ⟨k + 1, h'⟩) /
        (S.lamStar ⟨k, Nat.lt_of_succ_lt h'⟩ - S.lamStar ⟨k + 1, h'⟩)
    else 1) = 1
  simp [h]

/-- When `0 ≤ c₀`, `1 ≤ powerIterGrowthConst S c₀ k`. -/
theorem one_le_powerIterGrowthConst {d : ℕ} (S : SpectrumSetup d) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (k : ℕ) : 1 ≤ powerIterGrowthConst S c₀ k := by
  unfold powerIterGrowthConst
  split_ifs with h
  · have hgap : 0 < S.lamStar ⟨k, Nat.lt_of_succ_lt h⟩ - S.lamStar ⟨k + 1, h⟩ :=
      sub_pos.mpr (S.strictAnti_lamStar (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)))
    have hnum : 0 ≤ c₀ * (S.lamStar ⟨k, Nat.lt_of_succ_lt h⟩ * S.lamStar ⟨k + 1, h⟩) :=
      mul_nonneg hc₀ (mul_nonneg (S.lamStar_nonneg _) (S.lamStar_nonneg _))
    linarith [div_nonneg hnum hgap.le]
  · exact le_rfl

/-- Paper's uniform growth constant `𝒢 = max_{k < K} 𝒢_k` (with floor `1` when `K = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def powerIterGrowthMax {d : ℕ} (S : SpectrumSetup d) (c₀ : ℝ) (K : ℕ) : ℝ :=
  if h : 0 < K then (Finset.range K).sup' (Finset.nonempty_range_iff.mpr h.ne')
    (powerIterGrowthConst S c₀)
  else 1

/-- When `0 ≤ c₀`, `1 ≤ powerIterGrowthMax S c₀ K`. -/
theorem one_le_powerIterGrowthMax {d : ℕ} (S : SpectrumSetup d) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (K : ℕ) : 1 ≤ powerIterGrowthMax S c₀ K := by
  unfold powerIterGrowthMax
  split_ifs with h
  · exact (one_le_powerIterGrowthConst S hc₀ 0).trans
      (Finset.le_sup' (powerIterGrowthConst S c₀) (Finset.mem_range.mpr h))
  · exact le_rfl

/-- For every `k < K`, `powerIterGrowthConst S c₀ k ≤ powerIterGrowthMax S c₀ K`. -/
theorem powerIterGrowthConst_le_powerIterGrowthMax {d : ℕ} (S : SpectrumSetup d) (c₀ : ℝ)
    {k K : ℕ} (hk : k < K) :
    powerIterGrowthConst S c₀ k ≤ powerIterGrowthMax S c₀ K := by
  have hK : 0 < K := Nat.zero_lt_of_lt hk
  simp only [powerIterGrowthMax, hK, dite_true]
  exact Finset.le_sup' (powerIterGrowthConst S c₀) (Finset.mem_range.mpr hk)

/-- When `K = 0`, `powerIterGrowthMax S c₀ 0 = 1`. -/
theorem powerIterGrowthMax_zero {d : ℕ} (S : SpectrumSetup d) (c₀ : ℝ) :
    powerIterGrowthMax S c₀ 0 = 1 := by
  change (if h : 0 < (0 : ℕ) then
      (Finset.range 0).sup' (Finset.nonempty_range_iff.mpr h.ne') (powerIterGrowthConst S c₀)
    else 1) = 1
  simp

/-- For `0 < K`, `powerIterGrowthMax S c₀ K ≤ b` iff `powerIterGrowthConst S c₀ k ≤ b` for all
`k < K`. -/
theorem powerIterGrowthMax_le_iff {d K : ℕ} (S : SpectrumSetup d) (c₀ : ℝ) (hK : 0 < K)
    {b : ℝ} :
    powerIterGrowthMax S c₀ K ≤ b ↔ ∀ k < K, powerIterGrowthConst S c₀ k ≤ b := by
  have hmax : powerIterGrowthMax S c₀ K =
      (Finset.range K).sup' (Finset.nonempty_range_iff.mpr hK.ne')
        (powerIterGrowthConst S c₀) := by
    simp [powerIterGrowthMax, hK]
  rw [hmax, Finset.sup'_le_iff]
  simp

/-- Corrected per-step growth constant `𝒢'_k = 1 + c₀ * λ_k* / 𝒯_k` appearing in the tail inner
product unrolling when `λ_j*` is not artificially kept in the numerator of the perturbed power
iteration bound. Equals `1` when `k ≥ d`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def correctedGrowthConst {d : ℕ} (S : SpectrumSetup d) (c₀ : ℝ) (k : ℕ) : ℝ :=
  if hk : k < d then 1 + c₀ * (S.lamStar ⟨k, hk⟩ / S.eigengap ⟨k, hk⟩) else 1

/-- Unfolding lemma for `correctedGrowthConst` when `k < d`. -/
theorem correctedGrowthConst_of_lt {d : ℕ} (S : SpectrumSetup d) (c₀ : ℝ) {k : ℕ}
    (hk : k < d) :
    correctedGrowthConst S c₀ k =
      1 + c₀ * (S.lamStar ⟨k, hk⟩ / S.eigengap ⟨k, hk⟩) := by
  change (if hk' : k < d then 1 + c₀ * (S.lamStar ⟨k, hk'⟩ / S.eigengap ⟨k, hk'⟩) else 1) = _
  simp [hk]

/-- When `0 ≤ c₀`, `1 ≤ correctedGrowthConst S c₀ k`. -/
theorem one_le_correctedGrowthConst {d : ℕ} (S : SpectrumSetup d) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (k : ℕ) : 1 ≤ correctedGrowthConst S c₀ k := by
  unfold correctedGrowthConst
  split_ifs with hk
  · have hdiv : 0 ≤ S.lamStar ⟨k, hk⟩ / S.eigengap ⟨k, hk⟩ :=
      div_nonneg (S.lamStar_nonneg _) (S.eigengap_nonneg _)
    linarith [mul_nonneg hc₀ hdiv]
  · exact le_rfl

/-- Strict positivity of `correctedGrowthConst S c₀ k` when `0 ≤ c₀`. -/
theorem correctedGrowthConst_pos {d : ℕ} (S : SpectrumSetup d) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (k : ℕ) : 0 < correctedGrowthConst S c₀ k :=
  zero_lt_one.trans_le (one_le_correctedGrowthConst S hc₀ k)

/-- Monotonicity comparison used in the tail unrolling: for `k < d`, `k < j.1`, and
`λ_k* ≤ lam_l`, `1 + c₀ λ_ℓ / (λ_ℓ - λ_j*) ≤ correctedGrowthConst S c₀ k`. -/
private theorem one_add_div_le_correctedGrowthConst {d : ℕ} (S : SpectrumSetup d)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {k : ℕ} (hk : k < d) {j : Fin d} (hkj : k < j.1)
    {lam_l : ℝ} (hl_ge : S.lamStar ⟨k, hk⟩ ≤ lam_l) :
    1 + c₀ * (lam_l / (lam_l - S.lamStar j)) ≤ correctedGrowthConst S c₀ k := by
  rw [correctedGrowthConst_of_lt S c₀ hk]
  have hk_pos : 0 < S.lamStar ⟨k, hk⟩ := S.lamStar_pos ⟨k, hk⟩
  have hk_gt_j : S.lamStar j < S.lamStar ⟨k, hk⟩ :=
    S.strictAnti_lamStar (Fin.mk_lt_mk.mpr hkj)
  have hl_gt_j : S.lamStar j < lam_l := hk_gt_j.trans_le hl_ge
  have h1 : lam_l / (lam_l - S.lamStar j) ≤
      S.lamStar ⟨k, hk⟩ / (S.lamStar ⟨k, hk⟩ - S.lamStar j) := by
    rw [div_le_div_iff₀ (sub_pos.mpr hl_gt_j) (sub_pos.mpr hk_gt_j)]
    nlinarith [S.lamStar_nonneg j]
  have h2 : S.lamStar ⟨k, hk⟩ / (S.lamStar ⟨k, hk⟩ - S.lamStar j) ≤
      S.lamStar ⟨k, hk⟩ / S.eigengap ⟨k, hk⟩ := by
    refine div_le_div_of_nonneg_left hk_pos.le (S.eigengap_pos ⟨k, hk⟩) ?_
    have hsub := S.eigengap_le_lamStar_sub_lamStarExt ⟨k, hk⟩ hkj
    rwa [S.lamStarExt_coe] at hsub
  linarith [mul_le_mul_of_nonneg_left (h1.trans h2) hc₀]

/-! ### Eigenvalue and Spectral-Ratio Bounds for Perturbed Deflation Matrices -/

/-- Under `‖Σ_k - Σ_k*‖_F ≤ (1 / 8) 𝒯_k`, the top sorted eigenvalue `λ_k` of `Σ_k` satisfies
`(7 λ_k* + λ_{k+1}*) / 8 ≤ λ_k` (with `λ_{d+1}* = 0` when `k + 1 = d`). -/
theorem deflatedTopEigenvalue_ge_weighted {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d)
    (hfrob : frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) ≤
      (1 / 8 : ℝ) * S.eigengap ⟨k, hk⟩) :
    (7 * S.lamStar ⟨k, hk⟩ + S.lamStarExt (k + 1)) / 8 ≤
      empiricalTopEigenvalue S v (Nat.zero_lt_of_lt hk) k := by
  have hweyl := abs_empiricalTopEigenvalue_sub_lamStar_le_frobNorm S v hk
  have hgap := S.eigengap_eq_sub_lamStarExt ⟨k, hk⟩
  linarith [(abs_le.mp hweyl).1]

/-- Under `‖Σ_k - Σ_k*‖_F ≤ (1 / 8) 𝒯_k`, the top sorted eigenvalue `λ_k` is strictly positive. -/
theorem deflatedTopEigenvalue_pos {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d)
    (hfrob : frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) ≤
      (1 / 8 : ℝ) * S.eigengap ⟨k, hk⟩) :
    0 < empiricalTopEigenvalue S v (Nat.zero_lt_of_lt hk) k := by
  have hge := deflatedTopEigenvalue_ge_weighted S v hk hfrob
  have h1 : 0 < S.lamStar ⟨k, hk⟩ := S.lamStar_pos ⟨k, hk⟩
  have h2 : 0 ≤ S.lamStarExt (k + 1) := S.lamStarExt_nonneg (k + 1)
  linarith

/-- Under `‖Σ_k - Σ_k*‖_F ≤ (1 / 8) 𝒯_k`, every non-leading sorted eigenvalue `σ_j(Σ_k)` (`j ≠ 0`)
satisfies `|σ_j(Σ_k)| ≤ (7 λ_{k+1}* + λ_k*) / 8` (covering both positive and possibly negative
perturbed eigenvalues via `-(1/8) 𝒯_k ≥ -(λ_k* + 7 λ_{k+1}*)/8`). -/
theorem deflatedSubEigenvalue_abs_le_weighted {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d)
    (hfrob : frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) ≤
      (1 / 8 : ℝ) * S.eigengap ⟨k, hk⟩)
    {j : Fin d} (hj : j ≠ ⟨0, Nat.zero_lt_of_lt hk⟩) :
    |sortedEigenvalue (isHermitian_empiricalDeflation S.isHermitian_sigma v k) j| ≤
      (7 * S.lamStarExt (k + 1) + S.lamStar ⟨k, hk⟩) / 8 := by
  have hweyl := abs_sortedEigenvalue_sub_le_frobNorm
    (isHermitian_empiricalDeflation S.isHermitian_sigma v k) (isHermitian_idealDeflation S k) j
  rw [sortedEigenvalue_idealDeflation, frobNorm_sub_comm] at hweyl
  have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero fun h0 ↦ hj (Fin.ext h0)
  have hanti : S.lamStarExt (k + j.1) ≤ S.lamStarExt (k + 1) :=
    S.antitone_lamStarExt (by omega)
  have hnonneg : 0 ≤ S.lamStarExt (k + j.1) := S.lamStarExt_nonneg (k + j.1)
  have hgap := S.eigengap_eq_sub_lamStarExt ⟨k, hk⟩
  have hlamExt_nonneg : 0 ≤ S.lamStarExt (k + 1) := S.lamStarExt_nonneg (k + 1)
  rcases abs_le.mp hweyl with ⟨hle1, hle2⟩
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith

/-- Spectral contraction ratio bound for `Σ_k`: under `‖Σ_k - Σ_k*‖_F ≤ (1 / 8) 𝒯_k`, for every
non-leading index `j ≠ 0`,
`|σ_j(Σ_k)| / λ_k ≤ (7 λ_{k+1}* + λ_k*) / (7 λ_k* + λ_{k+1}*)`
(and the same ratio also bounds `λ_{k+1}* / λ_k*`). -/
theorem deflatedRatio_le_weighted {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d)
    (hfrob : frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) ≤
      (1 / 8 : ℝ) * S.eigengap ⟨k, hk⟩) :
    let r := (7 * S.lamStarExt (k + 1) + S.lamStar ⟨k, hk⟩) /
      (7 * S.lamStar ⟨k, hk⟩ + S.lamStarExt (k + 1))
    0 < r ∧ r < 1 ∧
      S.lamStarExt (k + 1) / S.lamStar ⟨k, hk⟩ ≤ r ∧
      ∀ j : Fin d, j ≠ ⟨0, Nat.zero_lt_of_lt hk⟩ →
        |sortedEigenvalue (isHermitian_empiricalDeflation S.isHermitian_sigma v k) j| /
          empiricalTopEigenvalue S v (Nat.zero_lt_of_lt hk) k ≤ r := by
  intro r
  have hk_pos : 0 < S.lamStar ⟨k, hk⟩ := S.lamStar_pos ⟨k, hk⟩
  have hk1_nonneg : 0 ≤ S.lamStarExt (k + 1) := S.lamStarExt_nonneg (k + 1)
  have hk1_lt : S.lamStarExt (k + 1) < S.lamStar ⟨k, hk⟩ := by
    have := S.eigengap_pos ⟨k, hk⟩
    rw [S.eigengap_eq_sub_lamStarExt ⟨k, hk⟩] at this
    linarith
  have hnum_pos : 0 < 7 * S.lamStarExt (k + 1) + S.lamStar ⟨k, hk⟩ := by linarith
  have hden_pos : 0 < 7 * S.lamStar ⟨k, hk⟩ + S.lamStarExt (k + 1) := by linarith
  have hr_pos : 0 < r := div_pos hnum_pos hden_pos
  have hr_lt : r < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have hstar_le : S.lamStarExt (k + 1) / S.lamStar ⟨k, hk⟩ ≤ r := by
    rw [div_le_div_iff₀ hk_pos hden_pos]
    nlinarith [sq_nonneg (S.lamStar ⟨k, hk⟩ - S.lamStarExt (k + 1))]
  refine ⟨hr_pos, hr_lt, hstar_le, fun j hj ↦ ?_⟩
  have htop := deflatedTopEigenvalue_ge_weighted S v hk hfrob
  have hsub := deflatedSubEigenvalue_abs_le_weighted S v hk hfrob hj
  have hdiv :
      |sortedEigenvalue (isHermitian_empiricalDeflation S.isHermitian_sigma v k) j| /
          empiricalTopEigenvalue S v (Nat.zero_lt_of_lt hk) k ≤
        ((7 * S.lamStarExt (k + 1) + S.lamStar ⟨k, hk⟩) / 8) /
          ((7 * S.lamStar ⟨k, hk⟩ + S.lamStarExt (k + 1)) / 8) :=
    div_le_div₀ (by positivity) hsub (by positivity) htop
  refine hdiv.trans_eq ?_
  dsimp only [r]; field_simp

/-- Under `‖Σ_{k'} - Σ_{k'}*‖_F ≤ (1 / 8) 𝒯_{k+1,min}` for all `k' ≤ k < d`, we have
`(7 λ_{k'}* + λ_{k'+1}*) / 8 ≤ λ_{k'}` and `λ_{k'+1} ≤ (λ_{k'}* + 7 λ_{k'+1}*) / 8`
(for `k' + 1 ≤ k`), as well as `λ_k* ≤ λ_{k'}` and `λ_{k'} ≤ 1` for `k' < k`. -/
private theorem empiricalTopEigenvalue_minGap_bounds {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d)
    (hfrob : ∀ k' ≤ k,
      frobNorm (empiricalDeflation S.sigma v k' - idealDeflation S k') ≤
        (1 / 8 : ℝ) * S.minEigengap (k + 1)) :
    (∀ k' (hk' : k' ≤ k),
      (7 * S.lamStar ⟨k', Nat.lt_of_le_of_lt hk' hk⟩ + S.lamStarExt (k' + 1)) / 8 ≤
        empiricalTopEigenvalue S v (Nat.zero_lt_of_lt hk) k') ∧
    (∀ k' (hk'1 : k' + 1 ≤ k),
      empiricalTopEigenvalue S v (Nat.zero_lt_of_lt hk) (k' + 1) ≤
        (S.lamStar ⟨k', by omega⟩ + 7 * S.lamStar ⟨k' + 1, by omega⟩) / 8) ∧
    (∀ k', k' < k →
      S.lamStar ⟨k, hk⟩ ≤ empiricalTopEigenvalue S v (Nat.zero_lt_of_lt hk) k' ∧
        empiricalTopEigenvalue S v (Nat.zero_lt_of_lt hk) k' ≤ 1) := by
  have hd : 0 < d := Nat.zero_lt_of_lt hk
  have hge : ∀ k' (hk' : k' ≤ k),
      (7 * S.lamStar ⟨k', Nat.lt_of_le_of_lt hk' hk⟩ + S.lamStarExt (k' + 1)) / 8 ≤
        empiricalTopEigenvalue S v hd k' := fun k' hk' ↦ by
    have hk'd : k' < d := Nat.lt_of_le_of_lt hk' hk
    have hgap_k' : frobNorm (empiricalDeflation S.sigma v k' - idealDeflation S k') ≤
        (1 / 8 : ℝ) * S.eigengap ⟨k', hk'd⟩ :=
      (hfrob k' hk').trans (mul_le_mul_of_nonneg_left
        (S.minEigengap_le_eigengap (j := ⟨k', hk'd⟩) (Nat.lt_succ_of_le hk')) (by norm_num))
    exact deflatedTopEigenvalue_ge_weighted S v hk'd hgap_k'
  have hle_next : ∀ k' (hk'1 : k' + 1 ≤ k),
      empiricalTopEigenvalue S v hd (k' + 1) ≤
        (S.lamStar ⟨k', by omega⟩ + 7 * S.lamStar ⟨k' + 1, by omega⟩) / 8 := fun k' hk'1 ↦ by
    have hk'd : k' < d := by omega
    have hk'1d : k' + 1 < d := by omega
    have hweyl := abs_empiricalTopEigenvalue_sub_lamStar_le_frobNorm S v hk'1d
    have hmin_le : S.minEigengap (k + 1) ≤ S.eigengap ⟨k', hk'd⟩ :=
      S.minEigengap_le_eigengap (j := ⟨k', hk'd⟩) (Nat.lt_succ_of_le (Nat.le_of_succ_le hk'1))
    have hgap0 := S.eigengap_eq_sub_lamStarExt ⟨k', hk'd⟩
    rw [S.lamStarExt_coe ⟨k' + 1, hk'1d⟩] at hgap0
    have hf := hfrob (k' + 1) hk'1
    linarith [(abs_le.mp hweyl).2]
  refine ⟨hge, hle_next, fun k' hk' ↦ ⟨?_, ?_⟩⟩
  · have hge_k' := hge k' hk'.le
    have hk'1d : k' + 1 < d := Nat.lt_of_le_of_lt hk' hk
    rw [S.lamStarExt_coe ⟨k' + 1, hk'1d⟩] at hge_k'
    have h1 : S.lamStar ⟨k, hk⟩ ≤ S.lamStar ⟨k' + 1, hk'1d⟩ :=
      S.antitone_lamStar (Fin.mk_le_mk.mpr hk')
    have h2 : S.lamStar ⟨k' + 1, hk'1d⟩ ≤ S.lamStar ⟨k', Nat.lt_trans hk' hk⟩ :=
      S.antitone_lamStar (Fin.mk_le_mk.mpr (Nat.le_succ k'))
    linarith
  · rcases k' with _ | m
    · have h0 : empiricalDeflation S.sigma v 0 - idealDeflation S 0 = 0 := by
        simp [empiricalDeflation_zero, idealDeflation_zero]
      have hweyl := abs_empiricalTopEigenvalue_sub_lamStar_le_frobNorm S v (lt_trans hk' hk)
      rw [h0, frobNorm_zero] at hweyl
      have hlam0 : S.lamStar ⟨0, lt_trans hk' hk⟩ = 1 := S.lamStar_zero hd
      linarith [(abs_le.mp hweyl).2]
    · have hm_lt : m + 1 < d := lt_trans hk' hk
      have hweyl := abs_empiricalTopEigenvalue_sub_lamStar_le_frobNorm S v hm_lt
      have hf := hfrob (m + 1) hk'.le
      have hmin0 : S.minEigengap (k + 1) ≤ S.eigengap ⟨0, hd⟩ :=
        S.minEigengap_le_eigengap (j := ⟨0, hd⟩) (Nat.zero_lt_succ k)
      have hgap0 := S.eigengap_eq_sub_lamStarExt ⟨0, hd⟩
      have h1d : 1 < d := by omega
      rw [S.lamStarExt_coe ⟨1, h1d⟩, S.lamStar_zero hd] at hgap0
      have hlam_anti : S.lamStar ⟨m + 1, hm_lt⟩ ≤ S.lamStar ⟨1, h1d⟩ :=
        S.antitone_lamStar (Fin.mk_le_mk.mpr (by omega))
      linarith [(abs_le.mp hweyl).2, S.lamStar_le_one ⟨1, h1d⟩]

/-! ### Tail Inner Product Unrolling and Corrected Lemma 4.8 (Appendix B.2) -/

/-- Core inductive unrolling for the tail inner products along `u_j*` (`j > k`):
for `v = powerIterDeflation S x₀ t` (or any sequence agreeing with `powerIter Σ_{k'} (x₀ k') t`
for `k' ≤ k`) under `‖Σ_{k'} - Σ_{k'}*‖_F ≤ (1/8) 𝒯_{k+1,min}` (`k' ≤ k`), unit
initializations `‖x₀ k'‖ ≤ 1`, `|⟪x₀ k', u_{k'}⟫| ≥ c₀⁻¹`, and logarithmic step bound
`log (2 𝒢'_k) ≤ t * (log ((7 λ_{k'}* + λ_{k'+1}*) / (λ_{k'}* + 7 λ_{k'+1}*)))` for `k' < k`,
we obtain for every `j : Fin d` with `k < j.1`:
`‖(Σ_k - Σ_k*) u_j*‖ ≤ 2 c₀ (λ_j* / λ_k*)^t` and
`|⟪u_k, u_j*⟫| ≤ (16 c₀ / (7 𝒯_k)) * (λ_j* / λ_k*)^t`. -/
theorem powerIterDeflation_inner_uStar_tail_le {d : ℕ} (S : SpectrumSetup d)
    (v x₀ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) {k : ℕ} (hk : k < d)
    (hv_eq : ∀ k' ≤ k, v k' = powerIter (empiricalDeflation S.sigma v k') (x₀ k') t)
    (hx₀ : ∀ k' ≤ k, ‖x₀ k'‖ ≤ 1) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (halign : ∀ k' ≤ k,
      c₀⁻¹ ≤ |⟪x₀ k', empiricalTopEigenvector S v k'⟫|)
    (hfrob : ∀ k' ≤ k,
      frobNorm (empiricalDeflation S.sigma v k' - idealDeflation S k') ≤
        (1 / 8 : ℝ) * S.minEigengap (k + 1))
    (ht_log : ∀ k' (hk' : k' < k),
      Real.log (2 * correctedGrowthConst S c₀ k) ≤
        (t : ℝ) * Real.log
          ((7 * S.lamStar ⟨k', lt_trans hk' hk⟩ +
              S.lamStar ⟨k' + 1, Nat.lt_of_le_of_lt hk' hk⟩) /
            (S.lamStar ⟨k', lt_trans hk' hk⟩ +
              7 * S.lamStar ⟨k' + 1, Nat.lt_of_le_of_lt hk' hk⟩)))
    {j : Fin d} (hkj : k < j.1) :
    ‖(empiricalDeflation S.sigma v k - idealDeflation S k).toEuclideanLin (S.uStar j)‖ ≤
        2 * c₀ * (S.lamStar j / S.lamStar ⟨k, hk⟩) ^ t ∧
      |⟪empiricalTopEigenvector S v k, S.uStar j⟫| ≤
        (16 * c₀ / (7 * S.eigengap ⟨k, hk⟩)) * (S.lamStar j / S.lamStar ⟨k, hk⟩) ^ t := by
  have hd : 0 < d := Nat.zero_lt_of_lt hk
  let lam := fun k' ↦ empiricalTopEigenvalue S v hd k'
  obtain ⟨hlam_ge, hlam_next, hlam_bounds⟩ := empiricalTopEigenvalue_minGap_bounds S v hk hfrob
  have hspec : ∀ k' (hk' : k' ≤ k),
      spectralNorm (empiricalDeflation S.sigma v k' - idealDeflation S k') ≤
        (1 / 2 : ℝ) * S.lamStar ⟨k', Nat.lt_of_le_of_lt hk' hk⟩ := fun k' hk' ↦ by
    have hf := hfrob k' hk'
    have hmin := S.minEigengap_le_lamStar (j := ⟨k', Nat.lt_of_le_of_lt hk' hk⟩)
      (Nat.lt_succ_of_le hk')
    exact (spectralNorm_le_frobNorm _).trans
      (by linarith [S.lamStar_nonneg ⟨k', Nat.lt_of_le_of_lt hk' hk⟩])
  have hlam_pos : ∀ k' (hk' : k' ≤ k), 0 < lam k' := fun k' hk' ↦ by
    have hk'd := Nat.lt_of_le_of_lt hk' hk
    have hgap_k' : frobNorm (empiricalDeflation S.sigma v k' - idealDeflation S k') ≤
        (1 / 8 : ℝ) * S.eigengap ⟨k', hk'd⟩ :=
      (hfrob k' hk').trans (mul_le_mul_of_nonneg_left
        (S.minEigengap_le_eigengap (j := ⟨k', hk'd⟩) (Nat.lt_succ_of_le hk')) (by norm_num))
    exact deflatedTopEigenvalue_pos S v hk'd hgap_k'
  have hvk_unit : ∀ k' < k, ‖v k'‖ ≤ 1 := fun k' hk' ↦ by
    rw [hv_eq k' hk'.le]
    rcases t with _ | t'
    · simpa [powerIter_zero] using hx₀ k' hk'.le
    · have hne : powerIterUnnorm (empiricalDeflation S.sigma v k') (x₀ k') (t' + 1) ≠ 0 := by
        intro hzero
        have hk'd := lt_trans hk' hk
        have hge := norm_powerIterUnnorm_ge_of_eigenvector
          (isHermitian_empiricalDeflation S.isHermitian_sigma v k') (x₀ k')
          (toEuclideanLin_empiricalTopEigenvector S v hk'd)
          (norm_empiricalTopEigenvector S v hk'd) (hlam_pos k' hk'.le).le (t' + 1)
        rw [hzero, norm_zero] at hge
        have hpos : 0 < lam k' ^ (t' + 1) * c₀⁻¹ :=
          mul_pos (pow_pos (hlam_pos k' hk'.le) (t' + 1)) (inv_pos.mpr hc₀)
        have hmul := mul_le_mul_of_nonneg_left (halign k' hk'.le)
          (pow_nonneg (hlam_pos k' hk'.le).le (t' + 1))
        linarith
      exact (norm_powerIter _ hne (Or.inl (by omega))).le
  have hres : ‖(empiricalDeflation S.sigma v k - idealDeflation S k).toEuclideanLin
      (S.uStar j)‖ ≤ 2 * c₀ * (S.lamStar j / S.lamStar ⟨k, hk⟩) ^ t := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp only [empiricalDeflation_zero, idealDeflation_zero, sub_self, map_zero,
        LinearMap.zero_apply, norm_zero]
      have hlam_ratio : 0 ≤ S.lamStar j / S.lamStar ⟨0, hk⟩ :=
        div_nonneg (S.lamStar_nonneg j) (S.lamStar_nonneg _)
      positivity
    · let G' := correctedGrowthConst S c₀ k
      have hG'_pos : 0 < G' := correctedGrowthConst_pos S hc₀.le k
      let Q : ℕ → ℝ := fun k' ↦ if k' < k then lam k' * |⟪v k', S.uStar j⟫| else 0
      let a : ℕ → ℝ := fun k' ↦
        if k' < k then lam k' * c₀ * (S.lamStar j / lam k') ^ t else 0
      let b : ℕ → ℝ := fun k' ↦
        if hk' : k' < k then c₀ * (lam k' / (lam k' - S.lamStar j)) else 0
      have hb_nonneg : ∀ m : ℕ, 0 ≤ b m := fun m ↦ by
        dsimp [b]; split_ifs with hm
        · have hge := (hlam_bounds m hm).1
          have hsub : 0 < lam m - S.lamStar j :=
            sub_pos.mpr ((S.strictAnti_lamStar (Fin.mk_lt_mk.mpr hkj)).trans_le hge)
          exact mul_nonneg hc₀.le (div_nonneg (hlam_pos m hm.le).le hsub.le)
        · exact le_rfl
      have hQ_step : ∀ m : ℕ, m < k → Q m ≤ a m + b m * ∑ k' ∈ Finset.range m, Q k' := by
        intro m hm
        have hm_d : m < d := lt_trans hm hk
        have hm_j : m ≤ j.1 := (le_of_lt (lt_trans hm hkj))
        have hspec_m := (spectralNorm_empiricalDeflation_eq_sortedEigenvalue_zero S v hm_d
          (hspec m hm.le)).2.1
        have hperturb := abs_inner_powerIter_perturbed_eigenvector_le
          (isHermitian_empiricalDeflation S.isHermitian_sigma v m) (isHermitian_idealDeflation S m)
          (add_sub_cancel (idealDeflation S m) (empiricalDeflation S.sigma v m)).symm
          (toEuclideanLin_empiricalTopEigenvector S v hm_d)
          (norm_empiricalTopEigenvector S v hm_d) (hspec_m.le)
          (by simp [toEuclideanLin_idealDeflation_uStar, hm_j])
          (S.uStar.orthonormal.1 j) (S.lamStar_nonneg j)
          ((S.strictAnti_lamStar (Fin.mk_lt_mk.mpr hkj)).trans_le (hlam_bounds m hm).1)
          hc₀ (halign m hm.le) (hx₀ m hm.le) t
        rw [← hv_eq m hm.le] at hperturb
        have halign_diff := norm_empiricalDeflation_sub_idealDeflation_uStar_le S v hm_j
          (fun k' hk' ↦ hvk_unit k' (lt_trans hk' hm))
          (fun k' hk' ↦ hspec k' (lt_trans hk' hm).le)
        have hsum_eq :
            ∑ k' ∈ Finset.range m,
                sortedEigenvalue (isHermitian_empiricalDeflation S.isHermitian_sigma v k')
                    ⟨0, Nat.zero_lt_of_lt j.2⟩ * |⟪v k', S.uStar j⟫| =
              ∑ k' ∈ Finset.range m, Q k' := by
          refine Finset.sum_congr rfl fun k' hk' ↦ ?_
          have hk'm : k' < m := Finset.mem_range.mp hk'
          have hk'k : k' < k := lt_trans hk'm hm
          dsimp only [Q, lam]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk'k h), empiricalTopEigenvalue_def]
        have hdiv_nonneg :
            0 ≤ 1 / (lam m - S.lamStar j) :=
          div_nonneg zero_le_one
            (sub_pos.mpr ((S.strictAnti_lamStar (Fin.mk_lt_mk.mpr hkj)).trans_le
              (hlam_bounds m hm).1)).le
        have hcomb := hperturb.trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (halign_diff.trans_eq hsum_eq) hdiv_nonneg))
          hc₀.le)
        have hmul := mul_le_mul_of_nonneg_left hcomb (hlam_pos m hm.le).le
        dsimp only [Q, a, b]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), ite_eq_left_iff.mpr (fun h ↦ absurd hm h),
          dite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
        refine hmul.trans_eq ?_
        ring
      have hQ0 : Q 0 ≤ a 0 := by simpa using hQ_step 0 hkpos
      have hQrec : ∀ m : ℕ, 1 ≤ m → Q m ≤ a m + b m * ∑ k' ∈ Finset.range m, Q k' := by
        intro m hm1
        by_cases hmk : m < k
        · exact hQ_step m hmk
        · dsimp only [Q, a]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmk),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hmk), zero_add]
          exact mul_nonneg (hb_nonneg m) (Finset.sum_nonneg fun k' _ ↦ by
            split_ifs with hk'
            · exact mul_nonneg (hlam_pos k' hk'.le).le (abs_nonneg _)
            · exact le_rfl)
      have hsum_Q := sum_acc_seq_growth_le_sum hb_nonneg hQ0 hQrec k
      have hres_align := norm_empiricalDeflation_sub_idealDeflation_uStar_le S v hkj.le hvk_unit
        (fun k' hk' ↦ hspec k' hk'.le)
      have hres_Q : ‖(empiricalDeflation S.sigma v k - idealDeflation S k).toEuclideanLin
          (S.uStar j)‖ ≤ ∑ k' ∈ Finset.range k, Q k' := by
        refine hres_align.trans_eq ?_
        refine Finset.sum_congr rfl fun k' hk' ↦ ?_
        dsimp only [Q, lam]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mp hk') h),
          empiricalTopEigenvalue_def]
      have hprod_le : ∀ k' ∈ Finset.range k,
          a k' * ∏ ℓ ∈ Finset.Ico (k' + 1) k, (1 + b ℓ) ≤
            c₀ * S.lamStar j ^ t * ((lam k' ^ t)⁻¹ * G' ^ (k - 1 - k')) := by
        intro k' hk'
        have hk'k : k' < k := Finset.mem_range.mp hk'
        have hak'_nonneg : 0 ≤ a k' := by
          dsimp only [a]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk'k h)]
          exact mul_nonneg (mul_nonneg (hlam_pos k' hk'k.le).le hc₀.le)
            (pow_nonneg (div_nonneg (S.lamStar_nonneg j) (hlam_pos k' hk'k.le).le) t)
        have hIco_le : ∏ ℓ ∈ Finset.Ico (k' + 1) k, (1 + b ℓ) ≤
            ∏ _ℓ ∈ Finset.Ico (k' + 1) k, G' := by
          refine Finset.prod_le_prod₀ (fun ℓ _ ↦ by linarith [hb_nonneg ℓ]) fun ℓ hℓ ↦ ?_
          have hℓk : ℓ < k := (Finset.mem_Ico.mp hℓ).2
          simp only [b, hℓk, dite_true]
          exact one_add_div_le_correctedGrowthConst S hc₀.le hk hkj (hlam_bounds ℓ hℓk).1
        have hcard : (Finset.Ico (k' + 1) k).card = k - 1 - k' := by
          rw [Nat.card_Ico]; omega
        rw [Finset.prod_const, hcard] at hIco_le
        have hmul := mul_le_mul_of_nonneg_left hIco_le hak'_nonneg
        have hlam_le_one : lam k' ≤ 1 := (hlam_bounds k' hk'k).2
        have hlam_k'_pos : 0 < lam k' := hlam_pos k' hk'k.le
        have hlam_j_nonneg : 0 ≤ S.lamStar j := S.lamStar_nonneg j
        have ha_le : a k' ≤ c₀ * S.lamStar j ^ t * (lam k' ^ t)⁻¹ := by
          dsimp only [a]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk'k h), div_pow]
          have heq : lam k' * c₀ * (S.lamStar j ^ t / lam k' ^ t) =
              lam k' * (c₀ * S.lamStar j ^ t * (lam k' ^ t)⁻¹) := by ring
          rw [heq]
          exact mul_le_of_le_one_left
            (mul_nonneg (mul_nonneg hc₀.le (pow_nonneg hlam_j_nonneg t))
              (inv_nonneg.mpr (pow_nonneg hlam_k'_pos.le t)))
            hlam_le_one
        calc a k' * ∏ ℓ ∈ Finset.Ico (k' + 1) k, (1 + b ℓ)
            ≤ a k' * G' ^ (k - 1 - k') := hmul
          _ ≤ c₀ * S.lamStar j ^ t * (lam k' ^ t)⁻¹ * G' ^ (k - 1 - k') :=
              mul_le_mul_of_nonneg_right ha_le (pow_nonneg hG'_pos.le _)
          _ = c₀ * S.lamStar j ^ t * ((lam k' ^ t)⁻¹ * G' ^ (k - 1 - k')) := by ring
      have hgeom : ∑ k' ∈ Finset.range k, ((lam k' ^ t)⁻¹ * G' ^ (k - 1 - k')) ≤
          2 * (lam (k - 1) ^ t)⁻¹ := by
        let p : ℕ → ℝ := fun k' ↦ if k' < k then (lam k')⁻¹ else 1
        have hp_pos : ∀ m < k, 0 < p m := fun m hm ↦ by
          dsimp only [p]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h)]
          exact inv_pos.mpr (hlam_pos m hm.le)
        have hlog_p : ∀ k' < k - 1,
            Real.log (2 * G') ≤ (t : ℝ) * (Real.log (p (k' + 1)) - Real.log (p k')) := by
          intro k' hk'
          have hk'1 : k' + 1 < k := by omega
          have hk'k : k' < k := by omega
          have hk'1d : k' + 1 < d := lt_trans hk'1 hk
          have hk'd : k' < d := lt_trans hk'k hk
          dsimp only [p]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk'1 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hk'k h)]
          rw [Real.log_inv, Real.log_inv, neg_sub_neg,
            ← Real.log_div (hlam_pos k' hk'k.le).ne' (hlam_pos (k' + 1) hk'1.le).ne']
          have hdiv_ge :
              (7 * S.lamStar ⟨k', hk'd⟩ + S.lamStar ⟨k' + 1, hk'1d⟩) /
                  (S.lamStar ⟨k', hk'd⟩ + 7 * S.lamStar ⟨k' + 1, hk'1d⟩) ≤
                lam k' / lam (k' + 1) := by
            have hnum_ge :
                (7 * S.lamStar ⟨k', hk'd⟩ + S.lamStar ⟨k' + 1, hk'1d⟩) / 8 ≤ lam k' := by
              have hge0 := hlam_ge k' hk'k.le
              rwa [S.lamStarExt_coe ⟨k' + 1, hk'1d⟩] at hge0
            have hden_le :
                lam (k' + 1) ≤ (S.lamStar ⟨k', hk'd⟩ + 7 * S.lamStar ⟨k' + 1, hk'1d⟩) / 8 :=
              hlam_next k' hk'1.le
            have h1 :
                ((7 * S.lamStar ⟨k', hk'd⟩ + S.lamStar ⟨k' + 1, hk'1d⟩) / 8) /
                    ((S.lamStar ⟨k', hk'd⟩ + 7 * S.lamStar ⟨k' + 1, hk'1d⟩) / 8) ≤
                  lam k' / lam (k' + 1) :=
              div_le_div₀ (hlam_pos k' hk'k.le).le hnum_ge (hlam_pos (k' + 1) hk'1.le) hden_le
            refine le_trans (le_of_eq ?_) h1
            field_simp
          have hratio_pos : 0 < (7 * S.lamStar ⟨k', hk'd⟩ + S.lamStar ⟨k' + 1, hk'1d⟩) /
              (S.lamStar ⟨k', hk'd⟩ + 7 * S.lamStar ⟨k' + 1, hk'1d⟩) :=
            div_pos (by linarith [S.lamStar_pos ⟨k', hk'd⟩, S.lamStar_pos ⟨k' + 1, hk'1d⟩])
              (by linarith [S.lamStar_pos ⟨k', hk'd⟩, S.lamStar_pos ⟨k' + 1, hk'1d⟩])
          have hlog_mono := Real.log_le_log hratio_pos hdiv_ge
          exact (ht_log k' hk'k).trans
            (mul_le_mul_of_nonneg_left hlog_mono (Nat.cast_nonneg t))
        have hsum_geo := sum_geo_pow_le_two_mul_of_log_le hkpos hG'_pos hp_pos hlog_p
        have hG'_pow : G' ^ (k - 1) ≠ 0 := (pow_pos hG'_pos (k - 1)).ne'
        have hlhs_eq :
            ∑ k' ∈ Finset.range k, ((lam k' ^ t)⁻¹ * G' ^ (k - 1 - k')) =
              G' ^ (k - 1) * ∑ k' ∈ Finset.range k, p k' ^ t / G' ^ k' := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k' hk' ↦ ?_
          have hk'k : k' < k := Finset.mem_range.mp hk'
          dsimp only [p]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk'k h), inv_pow]
          have hk'le : k' ≤ k - 1 := Nat.le_sub_one_of_lt hk'k
          have hsplit : G' ^ (k - 1) = G' ^ (k - 1 - k') * G' ^ k' := by
            rw [← pow_add, Nat.sub_add_cancel hk'le]
          rw [hsplit]
          have hG'k'_ne : G' ^ k' ≠ 0 := (pow_pos hG'_pos k').ne'
          field_simp [hG'k'_ne]
        have hrhs_eq :
            G' ^ (k - 1) * (2 * (p (k - 1) ^ t / G' ^ (k - 1))) = 2 * (lam (k - 1) ^ t)⁻¹ := by
          have hk1k : k - 1 < k := Nat.sub_lt hkpos zero_lt_one
          dsimp only [p]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk1k h), inv_pow]
          field_simp [hG'_pow]
        calc ∑ k' ∈ Finset.range k, ((lam k' ^ t)⁻¹ * G' ^ (k - 1 - k'))
            = G' ^ (k - 1) * ∑ k' ∈ Finset.range k, p k' ^ t / G' ^ k' := hlhs_eq
          _ ≤ G' ^ (k - 1) * (2 * (p (k - 1) ^ t / G' ^ (k - 1))) :=
              mul_le_mul_of_nonneg_left hsum_geo (pow_nonneg hG'_pos.le (k - 1))
          _ = 2 * (lam (k - 1) ^ t)⁻¹ := hrhs_eq
      have hlast_lam : S.lamStar ⟨k, hk⟩ ≤ lam (k - 1) :=
        (hlam_bounds (k - 1) (Nat.sub_lt hkpos zero_lt_one)).1
      have hpow_last : (lam (k - 1) ^ t)⁻¹ ≤ (S.lamStar ⟨k, hk⟩ ^ t)⁻¹ :=
        inv_anti₀ (pow_pos (S.lamStar_pos ⟨k, hk⟩) t)
          (pow_le_pow_left₀ (S.lamStar_nonneg ⟨k, hk⟩) hlast_lam t)
      have hlam_j_nonneg : 0 ≤ S.lamStar j := S.lamStar_nonneg j
      have hcoef_nonneg : 0 ≤ c₀ * S.lamStar j ^ t :=
        mul_nonneg hc₀.le (pow_nonneg hlam_j_nonneg t)
      calc ‖(empiricalDeflation S.sigma v k - idealDeflation S k).toEuclideanLin (S.uStar j)‖
          ≤ ∑ k' ∈ Finset.range k, Q k' := hres_Q
        _ ≤ ∑ k' ∈ Finset.range k, a k' * ∏ ℓ ∈ Finset.Ico (k' + 1) k, (1 + b ℓ) := hsum_Q
        _ ≤ ∑ k' ∈ Finset.range k, c₀ * S.lamStar j ^ t * ((lam k' ^ t)⁻¹ * G' ^ (k - 1 - k')) :=
            Finset.sum_le_sum hprod_le
        _ = c₀ * S.lamStar j ^ t * ∑ k' ∈ Finset.range k, ((lam k' ^ t)⁻¹ * G' ^ (k - 1 - k')) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ c₀ * S.lamStar j ^ t * (2 * (lam (k - 1) ^ t)⁻¹) :=
            mul_le_mul_of_nonneg_left hgeom hcoef_nonneg
        _ ≤ c₀ * S.lamStar j ^ t * (2 * (S.lamStar ⟨k, hk⟩ ^ t)⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_last (by norm_num))
              hcoef_nonneg
        _ = 2 * c₀ * (S.lamStar j / S.lamStar ⟨k, hk⟩) ^ t := by rw [div_pow]; ring
  refine ⟨hres, ?_⟩
  have hlam_k_ge : S.lamStar ⟨k, hk⟩ - S.lamStar j - (1 / 8 : ℝ) * S.eigengap ⟨k, hk⟩ ≤
      lam k - S.lamStar j := by
    have hweyl := abs_empiricalTopEigenvalue_sub_lamStar_le_frobNorm S v hk
    have hf := hfrob k le_rfl
    have hmin := S.minEigengap_le_eigengap (j := ⟨k, hk⟩) (Nat.lt_succ_self k)
    linarith [(abs_le.mp hweyl).1]
  have hgap_le : (7 / 8 : ℝ) * S.eigengap ⟨k, hk⟩ ≤ lam k - S.lamStar j := by
    have hsub := S.eigengap_le_lamStar_sub_lamStarExt ⟨k, hk⟩ hkj
    rw [S.lamStarExt_coe] at hsub
    linarith
  have hlt_j : S.lamStar j < lam k := by
    have := S.eigengap_pos ⟨k, hk⟩
    linarith
  have hinner := abs_inner_eigenvector_uStar_le_div S
    (isHermitian_empiricalDeflation S.isHermitian_sigma v k) hkj.le
    (toEuclideanLin_empiricalTopEigenvector S v hk) (norm_empiricalTopEigenvector S v hk) hlt_j
  have hrhs_nonneg : 0 ≤ 2 * c₀ * (S.lamStar j / S.lamStar ⟨k, hk⟩) ^ t :=
    mul_nonneg (by positivity) (pow_nonneg (div_nonneg (S.lamStar_nonneg j)
      (S.lamStar_pos ⟨k, hk⟩).le) t)
  have hdiv1 := div_le_div₀ hrhs_nonneg hres (mul_pos (by norm_num) (S.eigengap_pos ⟨k, hk⟩))
    hgap_le
  refine (hinner.trans hdiv1).trans_eq ?_
  have hgap_ne : S.eigengap ⟨k, hk⟩ ≠ 0 := (S.eigengap_pos ⟨k, hk⟩).ne'
  field_simp [hgap_ne]
  ring

/-- Corrected top-eigenvector error bound for power-iteration deflation: under the assumptions of
`powerIterDeflation_inner_uStar_tail_le` (with `‖Σ_{k'} - Σ_{k'}*‖_F ≤ (1/8) 𝒯_{k+1,min}` and
`log (2 𝒢'_k) ≤ t * log ((7 λ_{k'}* + λ_{k'+1}*) / (λ_{k'}* + 7 λ_{k'+1}*))` for `k' < k`), the
sign-aligned empirical top eigenvector `u_k` satisfies
`‖u_k - u_k*‖² ≤ (24/5) * (‖Σ_k - Σ_k*‖₂² / λ_k*²) +`
`(11 c₀² / (2 𝒯_k²)) ∑_{j>k} (λ_j* / λ_k*)^{2t}`.
Uses the sharp squared factor `λ_k*²` in the first denominator and the corrected growth constant
`𝒢'_k = 1 + c₀ λ_k* / 𝒯_k`. -/
theorem pw_top_eig_diff_corrected {d : ℕ} (S : SpectrumSetup d)
    (v x₀ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) {k : ℕ} (hk : k < d)
    (hv_eq : ∀ k' ≤ k, v k' = powerIter (empiricalDeflation S.sigma v k') (x₀ k') t)
    (hx₀ : ∀ k' ≤ k, ‖x₀ k'‖ ≤ 1) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (halign : ∀ k' ≤ k,
      c₀⁻¹ ≤ |⟪x₀ k', empiricalTopEigenvector S v k'⟫|)
    (hfrob : ∀ k' ≤ k,
      frobNorm (empiricalDeflation S.sigma v k' - idealDeflation S k') ≤
        (1 / 8 : ℝ) * S.minEigengap (k + 1))
    (ht_log : ∀ k' (hk' : k' < k),
      Real.log (2 * correctedGrowthConst S c₀ k) ≤
        (t : ℝ) * Real.log
          ((7 * S.lamStar ⟨k', lt_trans hk' hk⟩ +
              S.lamStar ⟨k' + 1, Nat.lt_of_le_of_lt hk' hk⟩) /
            (S.lamStar ⟨k', lt_trans hk' hk⟩ +
              7 * S.lamStar ⟨k' + 1, Nat.lt_of_le_of_lt hk' hk⟩))) :
    ‖empiricalTopEigenvector S v k - S.uStar ⟨k, hk⟩‖ ^ 2 ≤
      (24 / 5 : ℝ) * (spectralNorm (empiricalDeflation S.sigma v k - idealDeflation S k) ^ 2 /
          S.lamStar ⟨k, hk⟩ ^ 2) +
        (11 * c₀ ^ 2 / (2 * S.eigengap ⟨k, hk⟩ ^ 2)) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1),
            (S.lamStar j / S.lamStar ⟨k, hk⟩) ^ (2 * t) := by
  have hgap_k : frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) ≤
      (1 / 8 : ℝ) * S.eigengap ⟨k, hk⟩ :=
    (hfrob k le_rfl).trans (mul_le_mul_of_nonneg_left
      (S.minEigengap_le_eigengap (j := ⟨k, hk⟩) (Nat.lt_succ_self k)) (by norm_num))
  have hspec_k : spectralNorm (empiricalDeflation S.sigma v k - idealDeflation S k) ≤
      (1 / 8 : ℝ) * S.eigengap ⟨k, hk⟩ :=
    (spectralNorm_le_frobNorm _).trans hgap_k
  have hsub := norm_sub_uStar_sq_le_of_spectralNorm_le_eigengap S hk
    (isHermitian_empiricalDeflation S.isHermitian_sigma v k)
    (toEuclideanLin_empiricalTopEigenvector S v hk) (norm_empiricalTopEigenvector S v hk)
    (inner_empiricalTopEigenvector_uStar_nonneg S v hk) hspec_k
  have htail_sq :
      (98 / 97 : ℝ) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1),
            ⟪empiricalTopEigenvector S v k, S.uStar j⟫ ^ 2 ≤
        (11 * c₀ ^ 2 / (2 * S.eigengap ⟨k, hk⟩ ^ 2)) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1),
            (S.lamStar j / S.lamStar ⟨k, hk⟩) ^ (2 * t) := by
    have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1),
        ⟪empiricalTopEigenvector S v k, S.uStar j⟫ ^ 2 ≤
          ((16 * c₀ / (7 * S.eigengap ⟨k, hk⟩)) ^ 2) *
            (S.lamStar j / S.lamStar ⟨k, hk⟩) ^ (2 * t) := fun j hj ↦ by
      have hkj : k < j.1 := (Finset.mem_filter.mp hj).2
      have h1 := (powerIterDeflation_inner_uStar_tail_le S v x₀ t hk hv_eq hx₀ hc₀ halign
        hfrob ht_log hkj).2
      rw [← sq_abs ⟪empiricalTopEigenvector S v k, S.uStar j⟫]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      refine hsq.trans_eq ?_
      rw [mul_pow, ← pow_mul']
    have hsum_le := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum_le
    have hcoef : (98 / 97 : ℝ) * (16 * c₀ / (7 * S.eigengap ⟨k, hk⟩)) ^ 2 ≤
        11 * c₀ ^ 2 / (2 * S.eigengap ⟨k, hk⟩ ^ 2) := by
      have hgap_pos : 0 < S.eigengap ⟨k, hk⟩ := S.eigengap_pos ⟨k, hk⟩
      have heq : (98 / 97 : ℝ) * (16 * c₀ / (7 * S.eigengap ⟨k, hk⟩)) ^ 2 =
          (512 / 97 : ℝ) * (c₀ ^ 2 / S.eigengap ⟨k, hk⟩ ^ 2) := by
        field_simp [hgap_pos.ne']; ring
      have heq2 : 11 * c₀ ^ 2 / (2 * S.eigengap ⟨k, hk⟩ ^ 2) =
          (11 / 2 : ℝ) * (c₀ ^ 2 / S.eigengap ⟨k, hk⟩ ^ 2) := by ring
      rw [heq, heq2]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    calc (98 / 97 : ℝ) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1),
            ⟪empiricalTopEigenvector S v k, S.uStar j⟫ ^ 2
        ≤ (98 / 97 : ℝ) * ((16 * c₀ / (7 * S.eigengap ⟨k, hk⟩)) ^ 2 *
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1),
              (S.lamStar j / S.lamStar ⟨k, hk⟩) ^ (2 * t)) :=
          mul_le_mul_of_nonneg_left hsum_le (by norm_num)
      _ = ((98 / 97 : ℝ) * (16 * c₀ / (7 * S.eigengap ⟨k, hk⟩)) ^ 2) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1),
              (S.lamStar j / S.lamStar ⟨k, hk⟩) ^ (2 * t) := by ring
      _ ≤ (11 * c₀ ^ 2 / (2 * S.eigengap ⟨k, hk⟩ ^ 2)) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ k < j.1),
              (S.lamStar j / S.lamStar ⟨k, hk⟩) ^ (2 * t) :=
          mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun j _ ↦
            pow_nonneg (div_nonneg (S.lamStar_nonneg j) (S.lamStar_nonneg ⟨k, hk⟩)) _)
  linarith

/-! ### Explicit 3-Dimensional Counterexample to `4.8 / λ_k*` in Lemma 4.8 -/

private theorem empiricalTopEigenvector_zero {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (hd : 0 < d) :
    empiricalTopEigenvector S v 0 = S.uStar ⟨0, hd⟩ := by
  let u₀ := empiricalTopEigenvector S v 0
  let u₀s := S.uStar ⟨0, hd⟩
  have hdk := sinTheta_empiricalTopEigenvector_uStar_le S v (k := 0) hd (by
    rw [empiricalDeflation_zero, idealDeflation_zero, sub_self, frobNorm_zero]
    exact mul_nonneg (by norm_num) (S.eigengap_nonneg ⟨0, hd⟩))
  rw [empiricalDeflation_zero, idealDeflation_zero, sub_self, frobNorm_zero, mul_zero] at hdk
  have hcs := abs_real_inner_le_norm u₀s u₀
  rw [S.uStar.orthonormal.1 ⟨0, hd⟩, norm_empiricalTopEigenvector S v hd, mul_one] at hcs
  have hsq_le : ⟪u₀s, u₀⟫ ^ 2 ≤ 1 := by
    rw [← sq_abs ⟪u₀s, u₀⟫]
    exact (pow_le_pow_left₀ (abs_nonneg _) hcs 2).trans_eq (one_pow 2)
  have hsqrt : Real.sqrt (1 - ⟪u₀s, u₀⟫ ^ 2) = 0 := le_antisymm hdk (Real.sqrt_nonneg _)
  rw [Real.sqrt_eq_zero (sub_nonneg.mpr hsq_le)] at hsqrt
  have hsq1 : ⟪u₀, u₀s⟫ ^ 2 = 1 := by rw [real_inner_comm]; linarith only [hsqrt]
  have hnn : 0 ≤ ⟪u₀, u₀s⟫ := inner_empiricalTopEigenvector_uStar_nonneg S v hd
  have heq1 : ⟪u₀, u₀s⟫ = 1 := by nlinarith only [hsq1, hnn]
  have hdist : ‖u₀ - u₀s‖ = 0 := by
    refine (sq_eq_sq₀ (norm_nonneg _) le_rfl).mp ?_
    rw [norm_sub_sq_of_unit (norm_empiricalTopEigenvector S v hd) (S.uStar.orthonormal.1 ⟨0, hd⟩),
      heq1]
    norm_num
  exact sub_eq_zero.mp (norm_eq_zero.mp hdist)

private noncomputable def ce48LamStar : Fin 3 → ℝ :=
  ![1, (1 / 30 : ℝ), (1 / 3000 : ℝ)]

private noncomputable def ce48Setup : SpectrumSetup 3 where
  sigma := ∑ j : Fin 3, ce48LamStar j •
    rankOne (EuclideanSpace.basisFun (Fin 3) ℝ j) (EuclideanSpace.basisFun (Fin 3) ℝ j)
  isHermitian_sigma := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.transpose_smul, transpose_rankOne]
  lamStar := ce48LamStar
  uStar := EuclideanSpace.basisFun (Fin 3) ℝ
  sigma_eq_sum := by rfl
  lamStar_zero := fun _ ↦ by rfl
  strictAnti_lamStar := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [ce48LamStar]
  lamStar_pos := fun j ↦ by fin_cases j <;> norm_num [ce48LamStar]

private noncomputable def ce48Init : ℕ → EuclideanSpace ℝ (Fin 3)
  | 0 => (19 / 181 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
      (180 / 181 : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ 1
  | _ => EuclideanSpace.basisFun (Fin 3) ℝ 1

/-- Explicit 3-dimensional counterexample proving that the un-squared denominator bound
`4.8 / λ_k*` (instead of `4.8 / λ_k*^2`) fails at `k = 1` (0-based) with `λ* = ![1, 1/30, 1/3000]`,
`c₀ = 10`, and `t = 3`, even though `v = powerIterDeflation S x₀ 3`, `‖x₀ k'‖ = 1`,
`|⟪x₀ k', u_{k'}⟫| ≥ c₀⁻¹`, `‖Σ_{k'} - Σ_{k'}*‖_F ≤ (1/8) 𝒯_{2,min}`, and both `𝒢_k` and `𝒢'_k`
logarithmic iteration-count conditions hold. -/
theorem counterexample_pw_top_eig_diff_missing_sq :
    ∃ (S : SpectrumSetup 3) (x₀ : ℕ → EuclideanSpace ℝ (Fin 3)) (c₀ : ℝ),
      let t : ℕ := 3
      let v := powerIterDeflation S x₀ t
      (∀ k' ≤ 1, ‖x₀ k'‖ = 1) ∧
      0 < c₀ ∧
      (∀ k' ≤ 1, c₀⁻¹ ≤ |⟪x₀ k', empiricalTopEigenvector S v k'⟫|) ∧
      (∀ k' ≤ 1, frobNorm (empiricalDeflation S.sigma v k' - idealDeflation S k') ≤
        (1 / 8 : ℝ) * S.minEigengap 2) ∧
      Real.log (2 * powerIterGrowthConst S c₀ 1) ≤
        (t : ℝ) * Real.log ((7 * S.lamStar 0 + S.lamStar 1) / (S.lamStar 0 + 7 * S.lamStar 1)) ∧
      Real.log (2 * correctedGrowthConst S c₀ 1) ≤
        (t : ℝ) * Real.log ((7 * S.lamStar 0 + S.lamStar 1) / (S.lamStar 0 + 7 * S.lamStar 1)) ∧
      (24 / 5 : ℝ) / S.lamStar 1 *
          spectralNorm (empiricalDeflation S.sigma v 1 - idealDeflation S 1) ^ 2 +
        (11 * c₀ ^ 2 / (2 * S.eigengap 1 ^ 2)) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ 1 < j.1),
            (S.lamStar j / S.lamStar 1) ^ (2 * t) <
        ‖empiricalTopEigenvector S v 1 - S.uStar 1‖ ^ 2 := by
  let e : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    EuclideanSpace.basisFun (Fin 3) ℝ
  let c₀ : ℝ := 10
  let t : ℕ := 3
  let v := powerIterDeflation ce48Setup ce48Init t
  have he_norm : ∀ i : Fin 3, ‖e i‖ = 1 := e.orthonormal.1
  have he_orth : ∀ {i j : Fin 3}, i ≠ j → ⟪e i, e j⟫ = 0 := fun h ↦ e.orthonormal.2 h
  have hx0_norm : ‖ce48Init 0‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    change ‖(19 / 181 : ℝ) • e 0 + (180 / 181 : ℝ) • e 1‖ ^ 2 = 1 ^ 2
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, he_norm 0, he_norm 1,
      he_orth (by decide : (0 : Fin 3) ≠ 1)]
    norm_num
  have hx_norm : ∀ k' ≤ 1, ‖ce48Init k'‖ = 1 := fun k' hk' ↦ by
    rcases k' with _ | _
    · exact hx0_norm
    · change ‖e 1‖ = 1; exact he_norm 1
  have hS0 : ce48Setup.lamStar 0 = 1 := by rfl
  have hS1 : ce48Setup.lamStar 1 = 1 / 30 := by rfl
  have hS2 : ce48Setup.lamStar 2 = 1 / 3000 := by rfl
  have hgap1 : ce48Setup.eigengap 1 = 99 / 3000 := by
    rw [SpectrumSetup.eigengap_eq_sub_lamStarExt]
    change ce48Setup.lamStar 1 - ce48Setup.lamStarExt (2 : Fin 3).1 = 99 / 3000
    rw [ce48Setup.lamStarExt_coe 2, hS1, hS2]; norm_num
  have hgap0 : ce48Setup.eigengap 0 = 29 / 30 := by
    rw [SpectrumSetup.eigengap_eq_sub_lamStarExt]
    change ce48Setup.lamStar 0 - ce48Setup.lamStarExt (1 : Fin 3).1 = 29 / 30
    rw [ce48Setup.lamStarExt_coe 1, hS0, hS1]; norm_num
  have hmin2 : ce48Setup.minEigengap 2 = 99 / 3000 := by
    refine le_antisymm ((ce48Setup.minEigengap_le_eigengap (j := 1) (by decide)).trans_eq hgap1) ?_
    have hdef : ce48Setup.minEigengap 2 =
        if h : ∃ j : Fin 3, j.1 < 2 then
          (Finset.univ.filter (fun j : Fin 3 ↦ j.1 < 2)).inf'
            (let ⟨j, hj⟩ := h; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
            ce48Setup.eigengap
        else 0 := by rfl
    rw [hdef]; split_ifs with hex
    · rw [Finset.le_inf'_iff]; intro j hj; fin_cases j
      · change 99 / 3000 ≤ ce48Setup.eigengap 0; linarith only [hgap0]
      · change 99 / 3000 ≤ ce48Setup.eigengap 1; linarith only [hgap1]
      · rw [Finset.mem_filter] at hj; exact absurd hj.2 (by decide)
    · exfalso; exact hex ⟨0, by decide⟩
  have hlog_G' : Real.log (2 * correctedGrowthConst ce48Setup c₀ 1) ≤
      (t : ℝ) * Real.log ((7 * ce48Setup.lamStar 0 + ce48Setup.lamStar 1) /
        (ce48Setup.lamStar 0 + 7 * ce48Setup.lamStar 1)) := by
    have hS1' : ce48Setup.lamStar ⟨1, by decide⟩ = 1 / 30 := hS1
    have hgap1' : ce48Setup.eigengap ⟨1, by decide⟩ = 99 / 3000 := hgap1
    rw [correctedGrowthConst_of_lt ce48Setup c₀ (by decide : 1 < 3), hS0, hS1, hS1', hgap1']
    have hratio : 2 * (1 + c₀ * ((1 / 30 : ℝ) / (99 / 3000))) ≤
        ((7 * 1 + (1 / 30 : ℝ)) / (1 + 7 * (1 / 30 : ℝ))) ^ (3 : ℕ) := by norm_num [c₀]
    have hlog := Real.log_le_log (by norm_num [c₀]) hratio
    simpa [t, Real.log_pow] using hlog
  have hlog_G : Real.log (2 * powerIterGrowthConst ce48Setup c₀ 1) ≤
      (t : ℝ) * Real.log ((7 * ce48Setup.lamStar 0 + ce48Setup.lamStar 1) /
        (ce48Setup.lamStar 0 + 7 * ce48Setup.lamStar 1)) := by
    have hG_pos : 0 < 2 * powerIterGrowthConst ce48Setup c₀ 1 := by
      linarith only [one_le_powerIterGrowthConst ce48Setup (by norm_num [c₀] : (0 : ℝ) ≤ c₀) 1]
    have hS1' : ce48Setup.lamStar ⟨1, by decide⟩ = 1 / 30 := hS1
    have hS2' : ce48Setup.lamStar ⟨2, by decide⟩ = 1 / 3000 := hS2
    have hgap1' : ce48Setup.eigengap ⟨1, by decide⟩ = 99 / 3000 := hgap1
    refine le_trans (Real.log_le_log hG_pos ?_) hlog_G'
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [powerIterGrowthConst_of_lt ce48Setup c₀ (by decide : 1 + 1 < 3),
      correctedGrowthConst_of_lt ce48Setup c₀ (by decide : 1 < 3), hS1', hS2', hgap1']
    norm_num [c₀]
  have hv0_eq : v 0 = powerIter ce48Setup.sigma (ce48Init 0) 3 := by
    dsimp only [v]
    rw [powerIterDeflation_apply, empiricalDeflation_zero]
  have hv0_unnorm :
      powerIterUnnorm ce48Setup.sigma (ce48Init 0) 3 =
        (19 / 181 : ℝ) • e 0 + (19 / (181 * 2850) : ℝ) • e 1 := by
    rw [powerIterUnnorm_eq_sum_of_eigenbasis ce48Setup.sigma e ce48Setup.lamStar
      ce48Setup.toEuclideanLin_sigma_uStar (ce48Init 0) 3, Fin.sum_univ_three]
    have h0 : ⟪ce48Init 0, e 0⟫ = 19 / 181 := by
      change ⟪(19 / 181 : ℝ) • e 0 + (180 / 181 : ℝ) • e 1, e 0⟫ = 19 / 181
      simp [inner_add_left, inner_smul_left, he_norm 0, he_orth (by decide : (1 : Fin 3) ≠ 0)]
    have h1 : ⟪ce48Init 0, e 1⟫ = 180 / 181 := by
      change ⟪(19 / 181 : ℝ) • e 0 + (180 / 181 : ℝ) • e 1, e 1⟫ = 180 / 181
      simp [inner_add_left, inner_smul_left, he_norm 1, he_orth (by decide : (0 : Fin 3) ≠ 1)]
    have h2 : ⟪ce48Init 0, e 2⟫ = 0 := by
      change ⟪(19 / 181 : ℝ) • e 0 + (180 / 181 : ℝ) • e 1, e 2⟫ = 0
      simp [inner_add_left, inner_smul_left, he_orth (by decide : (0 : Fin 3) ≠ 2),
        he_orth (by decide : (1 : Fin 3) ≠ 2)]
    change (ce48Setup.lamStar 0 ^ 3 * ⟪ce48Init 0, e 0⟫) • e 0 +
      (ce48Setup.lamStar 1 ^ 3 * ⟪ce48Init 0, e 1⟫) • e 1 +
      (ce48Setup.lamStar 2 ^ 3 * ⟪ce48Init 0, e 2⟫) • e 2 = _
    rw [h0, h1, h2, hS0, hS1]; simp only [mul_zero, zero_smul, add_zero]
    congr 1 <;> congr 1 <;> norm_num
  have hnorm_v0_unnorm :
      ‖powerIterUnnorm ce48Setup.sigma (ce48Init 0) 3‖ ^ 2 =
        (19 / 181 : ℝ) ^ 2 * (8122501 / 8122500 : ℝ) := by
    rw [hv0_unnorm, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, he_norm 0, he_norm 1,
      he_orth (by decide : (0 : Fin 3) ≠ 1)]
    norm_num
  have hnorm_v0_pos : 0 < ‖powerIterUnnorm ce48Setup.sigma (ce48Init 0) 3‖ := by
    have hsq_pos : 0 < ‖powerIterUnnorm ce48Setup.sigma (ce48Init 0) 3‖ ^ 2 := by
      rw [hnorm_v0_unnorm]; norm_num
    nlinarith only [hsq_pos, norm_nonneg (powerIterUnnorm ce48Setup.sigma (ce48Init 0) 3)]
  let s : ℝ := (1 / 2850 : ℝ) / Real.sqrt (1 + (1 / 2850 : ℝ) ^ 2)
  let c : ℝ := 1 / Real.sqrt (1 + (1 / 2850 : ℝ) ^ 2)
  have hsqrt_pos : 0 < Real.sqrt (1 + (1 / 2850 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
  have hnorm_eq_sqrt :
      ‖powerIterUnnorm ce48Setup.sigma (ce48Init 0) 3‖ =
        (19 / 181 : ℝ) * Real.sqrt (1 + (1 / 2850 : ℝ) ^ 2) := by
    refine (sq_eq_sq₀ hnorm_v0_pos.le (by positivity)).mp ?_
    rw [hnorm_v0_unnorm, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hv0_cs : v 0 = c • e 0 + s • e 1 := by
    rw [hv0_eq, powerIter_eq_norm_inv_smul_powerIterUnnorm_of_pos ce48Setup.sigma (ce48Init 0)
      (by decide), hnorm_eq_sqrt, hv0_unnorm, smul_add, smul_smul, smul_smul]
    congr 1
    · congr 1; dsimp only [c]; field_simp [hsqrt_pos.ne']
    · congr 1; dsimp only [s]; field_simp [hsqrt_pos.ne']
  have hsqrt_sq : (Real.sqrt (1 + (1 / 2850 : ℝ) ^ 2)) ^ 2 = (8122501 / 8122500 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hc2 : c ^ 2 = (8122500 / 8122501 : ℝ) := by
    dsimp only [c]; rw [div_pow, one_pow, hsqrt_sq]; norm_num
  have hs2 : s ^ 2 = (1 / 8122501 : ℝ) := by
    dsimp only [s]; rw [div_pow, hsqrt_sq]; norm_num
  let α : ℝ := c ^ 2 + (1 / 30 : ℝ) * s ^ 2
  have hα_val : α = (243675001 / 243675030 : ℝ) := by
    simp only [α, hc2, hs2]; norm_num
  have hray0 : rayleighQuotient ce48Setup.sigma (v 0) = α := by
    rw [rayleighQuotient_eq_sum_of_eigenbasis ce48Setup.sigma e ce48Setup.lamStar
      ce48Setup.toEuclideanLin_sigma_uStar (v 0), Fin.sum_univ_three, hv0_cs]
    have hi0 : ⟪e 0, c • e 0 + s • e 1⟫ = c := by
      simp [inner_add_right, inner_smul_right, he_norm 0, he_orth (by decide : (0 : Fin 3) ≠ 1)]
    have hi1 : ⟪e 1, c • e 0 + s • e 1⟫ = s := by
      simp [inner_add_right, inner_smul_right, he_norm 1, he_orth (by decide : (1 : Fin 3) ≠ 0)]
    have hi2 : ⟪e 2, c • e 0 + s • e 1⟫ = 0 := by
      simp [inner_add_right, inner_smul_right, he_orth (by decide : (2 : Fin 3) ≠ 0),
        he_orth (by decide : (2 : Fin 3) ≠ 1)]
    rw [hi0, hi1, hi2, hS0, hS1]; ring
  let M1 := empiricalDeflation ce48Setup.sigma v 1
  let H1 := M1 - idealDeflation ce48Setup 1
  have hM1_eq : M1 = ce48Setup.sigma - α • rankOne (v 0) (v 0) := by
    change deflateStep ce48Setup.sigma (v 0) = _
    rw [deflateStep_def, hray0]
  have hSu0 : ce48Setup.uStar 0 = e 0 := by rfl
  have hSu1 : ce48Setup.uStar 1 = e 1 := by rfl
  have hSu2 : ce48Setup.uStar 2 = e 2 := by rfl
  have hId1_0 : (idealDeflation ce48Setup 1).toEuclideanLin (e 0) = 0 := by
    rw [← hSu0]; simpa using toEuclideanLin_idealDeflation_uStar ce48Setup 1 0
  have hId1_1 : (idealDeflation ce48Setup 1).toEuclideanLin (e 1) = (1 / 30 : ℝ) • e 1 := by
    rw [← hSu1]; simpa [hS1] using toEuclideanLin_idealDeflation_uStar ce48Setup 1 1
  have hId1_2 : (idealDeflation ce48Setup 1).toEuclideanLin (e 2) = (1 / 3000 : ℝ) • e 2 := by
    rw [← hSu2]; simpa [hS2] using toEuclideanLin_idealDeflation_uStar ce48Setup 1 2
  have hH1_entries :
      H1.toEuclideanLin (e 0) = (1 - α * c ^ 2) • e 0 + (-α * c * s) • e 1 ∧
      H1.toEuclideanLin (e 1) = (-α * c * s) • e 0 + (-α * s ^ 2) • e 1 ∧
      H1.toEuclideanLin (e 2) = 0 := by
    have hv0_0 : ⟪v 0, e 0⟫ = c := by
      rw [hv0_cs]; simp [inner_add_left, inner_smul_left, he_norm 0,
        he_orth (by decide : (1 : Fin 3) ≠ 0)]
    have hv0_1 : ⟪v 0, e 1⟫ = s := by
      rw [hv0_cs]; simp [inner_add_left, inner_smul_left, he_norm 1,
        he_orth (by decide : (0 : Fin 3) ≠ 1)]
    have hv0_2 : ⟪v 0, e 2⟫ = 0 := by
      rw [hv0_cs]; simp [inner_add_left, inner_smul_left,
        he_orth (by decide : (0 : Fin 3) ≠ 2), he_orth (by decide : (1 : Fin 3) ≠ 2)]
    refine ⟨?_, ?_, ?_⟩
    · change (M1 - idealDeflation ce48Setup 1).toEuclideanLin (e 0) = _
      rw [hM1_eq, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, map_smul,
        LinearMap.smul_apply, toEuclideanLin_rankOne, hv0_0, hId1_0, sub_zero, ← hSu0,
        ce48Setup.toEuclideanLin_sigma_uStar 0, hSu0, hS0, hv0_cs]
      simp only [smul_add, smul_smul, one_smul, sub_smul]
      rw [show α * (c * c) = α * c ^ 2 by ring, show α * (c * s) = α * c * s by ring]
      module
    · change (M1 - idealDeflation ce48Setup 1).toEuclideanLin (e 1) = _
      rw [hM1_eq, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, map_smul,
        LinearMap.smul_apply, toEuclideanLin_rankOne, hv0_1, hId1_1, ← hSu1,
        ce48Setup.toEuclideanLin_sigma_uStar 1, hSu1, hS1, hv0_cs]
      simp only [smul_add, smul_smul]
      rw [show α * (s * c) = α * c * s by ring, show α * (s * s) = α * s ^ 2 by ring]
      module
    · change (M1 - idealDeflation ce48Setup 1).toEuclideanLin (e 2) = _
      rw [hM1_eq, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, map_smul,
        LinearMap.smul_apply, toEuclideanLin_rankOne, hv0_2, zero_smul, smul_zero, sub_zero,
        hId1_2, ← hSu2, ce48Setup.toEuclideanLin_sigma_uStar 2, hSu2, hS2, sub_self]
  have hfrob_sq_le : frobNorm H1 ^ 2 ≤ (247 / 1000000000 : ℝ) := by
    rw [frobNorm_sq_eq_sum_orthonormalBasis H1 e, Fin.sum_univ_three,
      hH1_entries.1, hH1_entries.2.1, hH1_entries.2.2, norm_zero, zero_pow (by decide), add_zero]
    have h0sq : ‖(1 - α * c ^ 2) • e 0 + (-α * c * s) • e 1‖ ^ 2 =
        (1 - α * c ^ 2) ^ 2 + α ^ 2 * c ^ 2 * s ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, he_norm 0, he_norm 1,
        he_orth (by decide : (0 : Fin 3) ≠ 1), mul_one, mul_one, sq_abs, sq_abs]
      ring
    have h1sq : ‖(-α * c * s) • e 0 + (-α * s ^ 2) • e 1‖ ^ 2 =
        α ^ 2 * c ^ 2 * s ^ 2 + (α * s ^ 2) ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, he_norm 0, he_norm 1,
        he_orth (by decide : (0 : Fin 3) ≠ 1), mul_one, mul_one, sq_abs, sq_abs]
      ring
    rw [h0sq, h1sq, hα_val, hc2, hs2]
    norm_num
  have hfrob_H1_le : frobNorm H1 ≤ (1 / 2000 : ℝ) := by
    refine (sq_le_sq₀ (frobNorm_nonneg H1) (by norm_num)).mp ?_
    exact hfrob_sq_le.trans (by norm_num)
  have hfrob_cond : ∀ k' ≤ 1,
      frobNorm (empiricalDeflation ce48Setup.sigma v k' - idealDeflation ce48Setup k') ≤
        (1 / 8 : ℝ) * ce48Setup.minEigengap 2 := by
    intro k' hk'
    rcases k' with _ | _ | _
    · rw [empiricalDeflation_zero, idealDeflation_zero, sub_self, frobNorm_zero, hmin2]
      norm_num
    · rw [hmin2]
      exact (hfrob_H1_le : frobNorm H1 ≤ 1 / 2000).trans (by norm_num)
    · omega
  let u₁ := empiricalTopEigenvector ce48Setup v 1
  have hu1_norm : ‖u₁‖ = 1 := norm_empiricalTopEigenvector ce48Setup v (by decide)
  have hsin_u1 : Real.sqrt (1 - ⟪e 1, u₁⟫ ^ 2) ≤ (2 / 99 : ℝ) := by
    have hgap1' : ce48Setup.eigengap ⟨1, by decide⟩ = 99 / 3000 := hgap1
    have hdk := sinTheta_empiricalTopEigenvector_uStar_le ce48Setup v (k := 1) (by decide)
      ((hfrob_cond 1 (by omega)).trans (by rw [hmin2, hgap1']; norm_num))
    rw [hgap1'] at hdk
    have hdk' : Real.sqrt (1 - ⟪e 1, u₁⟫ ^ 2) ≤ (4 / (3 * (99 / 3000 : ℝ))) * frobNorm H1 := hdk
    have hmul : (4 / (3 * (99 / 3000 : ℝ))) * frobNorm H1 ≤ (2 / 99 : ℝ) :=
      (mul_le_mul_of_nonneg_left hfrob_H1_le (by norm_num)).trans_eq (by norm_num)
    exact hdk'.trans hmul
  have h1_sub_e1_nonneg : 0 ≤ 1 - ⟪e 1, u₁⟫ ^ 2 := by
    have hcs := abs_real_inner_le_norm (e 1) u₁
    rw [he_norm 1, hu1_norm, mul_one] at hcs
    have hsq := (pow_le_pow_left₀ (abs_nonneg _) hcs 2).trans_eq (one_pow 2)
    rw [sq_abs] at hsq
    linarith only [hsq]
  have he1_u1_sq : (9995 / 10000 : ℝ) ≤ ⟪e 1, u₁⟫ ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsin_u1 2
    rw [Real.sq_sqrt h1_sub_e1_nonneg] at hsq
    linarith only [hsq, (by norm_num : (2 / 99 : ℝ) ^ 2 ≤ 5 / 10000)]
  have halign_cond : ∀ k' ≤ 1, c₀⁻¹ ≤ |⟪ce48Init k', empiricalTopEigenvector ce48Setup v k'⟫| := by
    intro k' hk'
    rcases k' with _ | _ | _
    · rw [empiricalTopEigenvector_zero ce48Setup v (by decide)]
      change c₀⁻¹ ≤ |⟪ce48Init 0, e 0⟫|
      have hx00 : ⟪ce48Init 0, e 0⟫ = 19 / 181 := by
        change ⟪(19 / 181 : ℝ) • e 0 + (180 / 181 : ℝ) • e 1, e 0⟫ = 19 / 181
        simp [inner_add_left, inner_smul_left, he_norm 0,
          he_orth (by decide : (1 : Fin 3) ≠ 0)]
      rw [hx00]; norm_num [c₀]
    · change c₀⁻¹ ≤ |⟪e 1, u₁⟫|
      refine (sq_le_sq₀ (by norm_num [c₀]) (abs_nonneg _)).mp ?_
      rw [sq_abs]
      exact (by norm_num [c₀] : c₀⁻¹ ^ 2 ≤ 9995 / 10000).trans he1_u1_sq
    · omega
  let lam₁ := empiricalTopEigenvalue ce48Setup v (by decide) 1
  have hM1_symm : M1.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (isHermitian_empiricalDeflation ce48Setup.isHermitian_sigma v 1)
  have heig_u1 : M1.toEuclideanLin u₁ = lam₁ • u₁ :=
    toEuclideanLin_empiricalTopEigenvector ce48Setup v (by decide)
  have hM1_e0 : M1.toEuclideanLin (e 0) = (1 - α * c ^ 2) • e 0 + (-α * c * s) • e 1 := by
    have hsum : M1 = H1 + idealDeflation ce48Setup 1 :=
      (add_sub_cancel (idealDeflation ce48Setup 1) M1).symm.trans
        (add_comm (idealDeflation ce48Setup 1) H1)
    rw [hsum, map_add, LinearMap.add_apply, hH1_entries.1, hId1_0, add_zero]
  have hrel : (lam₁ - (1 - α * c ^ 2)) * ⟪e 0, u₁⟫ = (-α * c * s) * ⟪e 1, u₁⟫ := by
    have h1 : ⟪e 0, M1.toEuclideanLin u₁⟫ = lam₁ * ⟪e 0, u₁⟫ := by
      rw [heig_u1, inner_smul_right]
    have h2 : ⟪e 0, M1.toEuclideanLin u₁⟫ =
        (1 - α * c ^ 2) * ⟪e 0, u₁⟫ + (-α * c * s) * ⟪e 1, u₁⟫ := by
      rw [← hM1_symm (e 0) u₁, hM1_e0, inner_add_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real]
    linarith only [h1, h2]
  have hrel_sq :
      (lam₁ - (1 - α * c ^ 2)) ^ 2 * ⟪e 0, u₁⟫ ^ 2 = α ^ 2 * c ^ 2 * s ^ 2 * ⟪e 1, u₁⟫ ^ 2 := by
    have h := congrArg (fun z : ℝ ↦ z ^ 2) hrel
    calc (lam₁ - (1 - α * c ^ 2)) ^ 2 * ⟪e 0, u₁⟫ ^ 2
        = ((lam₁ - (1 - α * c ^ 2)) * ⟪e 0, u₁⟫) ^ 2 := by ring
      _ = ((-α * c * s) * ⟪e 1, u₁⟫) ^ 2 := h
      _ = α ^ 2 * c ^ 2 * s ^ 2 * ⟪e 1, u₁⟫ ^ 2 := by ring
  have hweyl1 : |lam₁ - (1 / 30 : ℝ)| ≤ 1 / 2000 := by
    have hw := abs_empiricalTopEigenvalue_sub_lamStar_le_frobNorm ce48Setup v (k := 1) (by decide)
    change |lam₁ - ce48Setup.lamStar 1| ≤ frobNorm H1 at hw
    rw [hS1] at hw
    exact hw.trans hfrob_H1_le
  have hcoeff_bounds : (lam₁ - (1 - α * c ^ 2)) ^ 2 ≤ (12 / 10000 : ℝ) ∧
      (123 / 1000000000 : ℝ) ≤ α ^ 2 * c ^ 2 * s ^ 2 := by
    have h1c : 0 ≤ 1 - α * c ^ 2 ∧ 1 - α * c ^ 2 ≤ (1 / 1000000 : ℝ) := by
      rw [hα_val, hc2]; constructor <;> norm_num
    have hlam_range : (1 / 30 - 1 / 2000 : ℝ) ≤ lam₁ ∧ lam₁ ≤ 1 / 30 + 1 / 2000 :=
      abs_le.mp hweyl1 |> fun h ↦ ⟨by linarith only [h.1], by linarith only [h.2]⟩
    have hdiff_nonneg : 0 ≤ lam₁ - (1 - α * c ^ 2) := by linarith only [h1c.2, hlam_range.1]
    have hdiff_le : lam₁ - (1 - α * c ^ 2) ≤ 203 / 6000 := by linarith only [h1c.1, hlam_range.2]
    have hsq_le : (lam₁ - (1 - α * c ^ 2)) ^ 2 ≤ (203 / 6000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hdiff_nonneg hdiff_le 2
    refine ⟨hsq_le.trans (by norm_num), ?_⟩
    rw [hα_val, hc2, hs2]; norm_num
  have he0_u1_sq : (1 / 10000 : ℝ) ≤ ⟪e 0, u₁⟫ ^ 2 := by
    have h1 : (123 / 1000000000 : ℝ) * (9995 / 10000 : ℝ) ≤
        α ^ 2 * c ^ 2 * s ^ 2 * ⟪e 1, u₁⟫ ^ 2 :=
      mul_le_mul hcoeff_bounds.2 he1_u1_sq (by norm_num) (by positivity)
    have h2 : (lam₁ - (1 - α * c ^ 2)) ^ 2 * ⟪e 0, u₁⟫ ^ 2 ≤
        (12 / 10000 : ℝ) * ⟪e 0, u₁⟫ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff_bounds.1 (sq_nonneg _)
    linarith only [hrel_sq, h1, h2]
  have hlhs_ge : (1 / 10000 : ℝ) ≤ ‖u₁ - e 1‖ ^ 2 := by
    have hcs := abs_real_inner_le_norm (u₁ - e 1) (e 0)
    rw [he_norm 0, mul_one, inner_sub_left, he_orth (by decide : (1 : Fin 3) ≠ 0), sub_zero,
      real_inner_comm] at hcs
    have hsq : ⟪e 0, u₁⟫ ^ 2 ≤ ‖u₁ - e 1‖ ^ 2 := by
      rw [← sq_abs ⟪e 0, u₁⟫]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    exact he0_u1_sq.trans hsq
  have hrhs_lt :
      (24 / 5 : ℝ) / ce48Setup.lamStar 1 *
          spectralNorm (empiricalDeflation ce48Setup.sigma v 1 - idealDeflation ce48Setup 1) ^ 2 +
        (11 * c₀ ^ 2 / (2 * ce48Setup.eigengap 1 ^ 2)) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ 1 < j.1),
            (ce48Setup.lamStar j / ce48Setup.lamStar 1) ^ (2 * t) < (1 / 10000 : ℝ) := by
    have hspec_sq : spectralNorm H1 ^ 2 ≤ (247 / 1000000000 : ℝ) :=
      (pow_le_pow_left₀ (spectralNorm_nonneg _) (spectralNorm_le_frobNorm H1) 2).trans hfrob_sq_le
    have hfirst : (144 : ℝ) *
        spectralNorm (empiricalDeflation ce48Setup.sigma v 1 - idealDeflation ce48Setup 1) ^ 2 ≤
        2223 / 62500000 := by
      have h1 : (24 / 5 : ℝ) / ce48Setup.lamStar 1 * spectralNorm H1 ^ 2 ≤
          (24 / 5 : ℝ) / (1 / 30 : ℝ) * (247 / 1000000000 : ℝ) := by
        rw [hS1]; exact mul_le_mul_of_nonneg_left hspec_sq (by norm_num)
      rw [hS1] at h1
      change (24 / 5 : ℝ) / (1 / 30 : ℝ) *
          spectralNorm (empiricalDeflation ce48Setup.sigma v 1 - idealDeflation ce48Setup 1) ^ 2 ≤
          _ at h1
      linarith only [h1]
    have hfilter : Finset.univ.filter (fun j : Fin 3 ↦ 1 < j.1) = {2} := by
      ext j; fin_cases j <;> simp
    rw [hfilter, Finset.sum_singleton, hS1, hS2, hgap1]
    dsimp only [t, c₀]
    have htail :
        (11 * (10 : ℝ) ^ 2 / (2 * (99 / 3000 : ℝ) ^ 2)) *
          ((1 / 3000 : ℝ) / (1 / 30 : ℝ)) ^ (2 * 3) = (1 / 1980000 : ℝ) := by
      norm_num
    have hcoef : (24 / 5 : ℝ) / (1 / 30 : ℝ) = 144 := by norm_num
    rw [htail, hcoef]
    linarith only [hfirst]
  exact ⟨ce48Setup, ce48Init, c₀, hx_norm, by norm_num [c₀], halign_cond, hfrob_cond,
    hlog_G, hlog_G', hrhs_lt.trans_le hlhs_ge⟩

end Papers.arxiv_2310_04283
