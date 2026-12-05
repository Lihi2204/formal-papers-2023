module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianzhou Luo, Dingchuan Yang, Ke Wei,
   "Improved Complexity Analysis of the Sinkhorn and Greenkhorn Algorithms for Optimal
   Transport", arXiv:2305.14939, https://arxiv.org/abs/2305.14939. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14939.Defs
public import Papers.arxiv_2305_14939.KantorovichAndPinsker
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# `(C, γ)`-Transforms, Sinkhorn Dual Ascent, and Equicontinuity

This module formalizes the `(C, γ)`-transform and `\overline{(C, γ)}`-transform as partial
maximizers of the entropic dual objective (Definition 2.5), the Sinkhorn dual update
characterization and fixed-point optimality condition, the discrete equicontinuity oscillation
bounds and tightness (Lemma 2.6 and Remark 2.7), the continuous KL-regularized `(c, γ)`-transform
preservation and discrete equivalence (Remark 2.8), and the uniform oscillation bounds for Sinkhorn
iterates and optimal dual variables (Corollary 2.9), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_14939.entropicDualObj_le_cTransform`,
  `Papers.arxiv_2305_14939.entropicDualObj_le_cBarTransform`: global coordinate optimality of
  the `(C, γ)`-transform and `\overline{(C, γ)}`-transform (Definition 2.5).
* `Papers.arxiv_2305_14939.sinkhornDualAt_succ_even`,
  `Papers.arxiv_2305_14939.sinkhornDualAt_succ_odd`,
  `Papers.arxiv_2305_14939.optimal_dual_cTransform_fixed`: Sinkhorn dual updates and optimal
  fixed-point equations.
* `Papers.arxiv_2305_14939.cTransform_oscillation_le`,
  `Papers.arxiv_2305_14939.cBarTransform_oscillation_le`,
  `Papers.arxiv_2305_14939.cTransform_oscillation_tight`: discrete equicontinuity and tightness
  (Lemma 2.6; Remark 2.7).
* `Papers.arxiv_2305_14939.continuousCTransform`,
  `Papers.arxiv_2305_14939.continuousCTransform_isMax`,
  `Papers.arxiv_2305_14939.continuousCTransform_modulus_of_compact`,
  `Papers.arxiv_2305_14939.continuous_kl_dual_eq_entropicDualObj`: continuous `(c, γ)`-transform
  variational optimality, equicontinuity, and discrete equivalence (Remark 2.8).
* `Papers.arxiv_2305_14939.sinkhorn_dual_oscillation_le`,
  `Papers.arxiv_2305_14939.optimal_dual_oscillation_le`: uniform oscillation bounds for Sinkhorn
  iterates (`k ≥ 2`) and optimal dual potentials (Corollary 2.9).

## Source correspondence

* Section 2 (`\label{Cgamma}`, Remark 2.7): all results in this module.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_14939

section TransformsAndDualBlockAscent

variable {ι κ : Type*}

private theorem sum_exp_sub_div_pos [Fintype ι] [Nonempty ι] (C : Matrix ι κ ℝ) (γ : ℝ)
    (f : ι → ℝ) (j : κ) :
    0 < ∑ i, Real.exp ((f i - C i j) / γ) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

private theorem sum_exp_sub_div_pos' [Fintype κ] [Nonempty κ] (C : Matrix ι κ ℝ) (γ : ℝ)
    (g : κ → ℝ) (i : ι) :
    0 < ∑ j, Real.exp ((g j - C i j) / γ) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Marginal identity `∑_i exp((f_i + f^{(C, γ)}_j - C_{ij}) / γ) = b_j` for the
`(C, γ)`-transform. -/
theorem sum_exp_add_cTransform_div_eq [Fintype ι] [Nonempty ι] (C : Matrix ι κ ℝ)
    {b : κ → ℝ} (hb : ∀ j, 0 < b j) {γ : ℝ} (hγ : γ ≠ 0) (f : ι → ℝ) (j : κ) :
    ∑ i, Real.exp ((f i + cTransform C b γ f j - C i j) / γ) = b j := by
  let S : ℝ := ∑ i, Real.exp ((f i - C i j) / γ)
  have hS : 0 < S := sum_exp_sub_div_pos C γ f j
  have hfac : ∀ i, Real.exp ((f i + cTransform C b γ f j - C i j) / γ) =
      Real.exp ((f i - C i j) / γ) * (b j / S) := by
    intro i
    rw [cTransform_apply]
    have hexp : (f i + (γ * Real.log (b j) - γ * Real.log S) - C i j) / γ =
        (f i - C i j) / γ + (Real.log (b j) - Real.log S) := by field_simp; ring
    rw [hexp, Real.exp_add, Real.exp_sub, Real.exp_log (hb j), Real.exp_log hS]
  calc ∑ i, Real.exp ((f i + cTransform C b γ f j - C i j) / γ)
      = ∑ i, Real.exp ((f i - C i j) / γ) * (b j / S) := Finset.sum_congr rfl fun i _ ↦ hfac i
    _ = S * (b j / S) := by rw [← Finset.sum_mul]
    _ = b j := mul_div_cancel₀ _ hS.ne'

/-- Marginal identity `∑_j exp((g^{\overline{(C, γ)}}_i + g_j - C_{ij}) / γ) = a_i` for the
`\overline{(C, γ)}`-transform. -/
theorem sum_exp_cBarTransform_add_div_eq [Fintype κ] [Nonempty κ] (C : Matrix ι κ ℝ)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {γ : ℝ} (hγ : γ ≠ 0) (g : κ → ℝ) (i : ι) :
    ∑ j, Real.exp ((cBarTransform C a γ g i + g j - C i j) / γ) = a i := by
  let S : ℝ := ∑ j, Real.exp ((g j - C i j) / γ)
  have hS : 0 < S := sum_exp_sub_div_pos' C γ g i
  have hfac : ∀ j, Real.exp ((cBarTransform C a γ g i + g j - C i j) / γ) =
      Real.exp ((g j - C i j) / γ) * (a i / S) := by
    intro j
    rw [cBarTransform_apply]
    have hexp : ((γ * Real.log (a i) - γ * Real.log S) + g j - C i j) / γ =
        (g j - C i j) / γ + (Real.log (a i) - Real.log S) := by field_simp; ring
    rw [hexp, Real.exp_add, Real.exp_sub, Real.exp_log (ha i), Real.exp_log hS]
  calc ∑ j, Real.exp ((cBarTransform C a γ g i + g j - C i j) / γ)
      = ∑ j, Real.exp ((g j - C i j) / γ) * (a i / S) := Finset.sum_congr rfl fun j _ ↦ hfac j
    _ = S * (a i / S) := by rw [← Finset.sum_mul]
    _ = a i := mul_div_cancel₀ _ hS.ne'

private theorem cTransform_term_sub_eq {bj γ S gj : ℝ} (hbj : 0 < bj) (hγ : 0 < γ) (hS : 0 < S) :
    ((γ * Real.log bj - γ * Real.log S) * bj -
        γ * S * Real.exp ((γ * Real.log bj - γ * Real.log S) / γ)) -
      (gj * bj - γ * S * Real.exp (gj / γ)) =
    γ * bj * ((S * Real.exp (gj / γ) / bj) - 1 - Real.log (S * Real.exp (gj / γ) / bj)) := by
  have hγ0 : γ ≠ 0 := hγ.ne'
  let t : ℝ := S * Real.exp (gj / γ) / bj
  have hlogt : Real.log t = gj / γ - (Real.log bj - Real.log S) := by
    dsimp [t]
    rw [Real.log_div (mul_pos hS (Real.exp_pos _)).ne' hbj.ne',
      Real.log_mul hS.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hexp_star : S * Real.exp ((γ * Real.log bj - γ * Real.log S) / γ) = bj := by
    have h1 : (γ * Real.log bj - γ * Real.log S) / γ = Real.log bj - Real.log S := by field_simp
    rw [h1, Real.exp_sub, Real.exp_log hbj, Real.exp_log hS, mul_div_cancel₀ _ hS.ne']
  have hexp_gj : S * Real.exp (gj / γ) = bj * t := by
    dsimp [t]
    rw [mul_div_cancel₀ _ hbj.ne']
  have hmul1 : γ * S * Real.exp ((γ * Real.log bj - γ * Real.log S) / γ) = γ * bj := by
    rw [mul_assoc, hexp_star]
  have hmul2 : γ * S * Real.exp (gj / γ) = γ * (bj * t) := by
    rw [mul_assoc, hexp_gj]
  have h1 : ((γ * Real.log bj - γ * Real.log S) * bj - γ * bj) - (gj * bj - γ * (bj * t)) =
      γ * bj * (t - 1 - (gj / γ - (Real.log bj - Real.log S))) := by
    have hbj0 : bj ≠ 0 := hbj.ne'
    dsimp [t]
    field_simp
    ring
  rw [hmul1, hmul2, hlogt, h1]

private theorem cTransform_term_sub_ge {bj γ S gj : ℝ} (hbj : 0 < bj) (hγ : 0 < γ) (hS : 0 < S) :
    0 ≤ ((γ * Real.log bj - γ * Real.log S) * bj -
          γ * S * Real.exp ((γ * Real.log bj - γ * Real.log S) / γ)) -
        (gj * bj - γ * S * Real.exp (gj / γ)) := by
  rw [cTransform_term_sub_eq hbj hγ hS]
  have ht : 0 < S * Real.exp (gj / γ) / bj := div_pos (mul_pos hS (Real.exp_pos _)) hbj
  exact mul_nonneg (mul_nonneg hγ.le hbj.le) (by linarith [Real.log_le_sub_one_of_pos ht])

private theorem cTransform_term_sub_pos {bj γ S gj : ℝ} (hbj : 0 < bj) (hγ : 0 < γ) (hS : 0 < S)
    (hne : gj ≠ γ * Real.log bj - γ * Real.log S) :
    0 < ((γ * Real.log bj - γ * Real.log S) * bj -
          γ * S * Real.exp ((γ * Real.log bj - γ * Real.log S) / γ)) -
        (gj * bj - γ * S * Real.exp (gj / γ)) := by
  rw [cTransform_term_sub_eq hbj hγ hS]
  have hγ0 : γ ≠ 0 := hγ.ne'
  have ht : 0 < S * Real.exp (gj / γ) / bj := div_pos (mul_pos hS (Real.exp_pos _)) hbj
  have htne : S * Real.exp (gj / γ) / bj ≠ 1 := by
    intro ht1
    have hlogt : Real.log (S * Real.exp (gj / γ) / bj) = gj / γ - (Real.log bj - Real.log S) := by
      rw [Real.log_div (mul_pos hS (Real.exp_pos _)).ne' hbj.ne',
        Real.log_mul hS.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [ht1, Real.log_one] at hlogt
    apply hne
    have : gj / γ = Real.log bj - Real.log S := by linarith
    calc gj = γ * (gj / γ) := (mul_div_cancel₀ _ hγ0).symm
      _ = γ * (Real.log bj - Real.log S) := by rw [this]
      _ = γ * Real.log bj - γ * Real.log S := by ring
  exact mul_pos (mul_pos hγ hbj) (by linarith [Real.log_lt_sub_one_of_pos ht htne])

private theorem entropicDualObj_eq_sum_col [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (γ : ℝ) (f : ι → ℝ) (g : κ → ℝ) :
    entropicDualObj C a b γ f g =
      (∑ i, f i * a i) +
        ∑ j, (g j * b j - γ * (∑ i, Real.exp ((f i - C i j) / γ)) * Real.exp (g j / γ)) := by
  rw [entropicDualObj_def]
  have hcomm : ∑ i, ∑ j, Real.exp ((f i + g j - C i j) / γ) =
      ∑ j, ∑ i, Real.exp ((f i + g j - C i j) / γ) := Finset.sum_comm
  have hsub : (∑ j, g j * b j) - γ * ∑ j, ∑ i, Real.exp ((f i + g j - C i j) / γ) =
      ∑ j, (g j * b j - γ * ∑ i, Real.exp ((f i + g j - C i j) / γ)) := by
    rw [Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hcomm, add_sub_assoc, hsub]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum : ∑ i, Real.exp ((f i + g j - C i j) / γ) =
      (∑ i, Real.exp ((f i - C i j) / γ)) * Real.exp (g j / γ) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Real.exp_add]; congr 1; ring
  rw [hsum, mul_assoc]

private theorem entropicDualObj_eq_sum_row [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (γ : ℝ) (f : ι → ℝ) (g : κ → ℝ) :
    entropicDualObj C a b γ f g =
      (∑ j, g j * b j) +
        ∑ i, (f i * a i - γ * (∑ j, Real.exp ((g j - C i j) / γ)) * Real.exp (f i / γ)) := by
  rw [entropicDualObj_def]
  have hsub : (∑ i, f i * a i) - γ * ∑ i, ∑ j, Real.exp ((f i + g j - C i j) / γ) =
      ∑ i, (f i * a i - γ * ∑ j, Real.exp ((f i + g j - C i j) / γ)) := by
    rw [Finset.mul_sum, Finset.sum_sub_distrib]
  have h1 : (∑ i, f i * a i) + (∑ j, g j * b j) -
      γ * ∑ i, ∑ j, Real.exp ((f i + g j - C i j) / γ) =
      (∑ j, g j * b j) + ∑ i, (f i * a i - γ * ∑ j, Real.exp ((f i + g j - C i j) / γ)) := by
    linarith [hsub]
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum : ∑ j, Real.exp ((f i + g j - C i j) / γ) =
      (∑ j, Real.exp ((g j - C i j) / γ)) * Real.exp (f i / γ) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Real.exp_add]; congr 1; ring
  rw [hsum, mul_assoc]

/-- The `(C, γ)`-transform `cTransform C b γ f` globally maximizes `g ↦ entropicDualObj C a b γ f g`
(Definition 2.5). -/
theorem entropicDualObj_le_cTransform [Fintype ι] [Fintype κ] [Nonempty ι]
    (C : Matrix ι κ ℝ) (a : ι → ℝ) {b : κ → ℝ} (hb : ∀ j, 0 < b j)
    {γ : ℝ} (hγ : 0 < γ) (f : ι → ℝ) (g : κ → ℝ) :
    entropicDualObj C a b γ f g ≤ entropicDualObj C a b γ f (cTransform C b γ f) := by
  rw [entropicDualObj_eq_sum_col, entropicDualObj_eq_sum_col]
  refine add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) _
  rw [← sub_nonneg, cTransform_apply]
  exact cTransform_term_sub_ge (hb j) hγ (sum_exp_sub_div_pos C γ f j)

/-- The `\overline{(C, γ)}`-transform `cBarTransform C a γ g` globally maximizes
`f ↦ entropicDualObj C a b γ f g` (Definition 2.5). -/
theorem entropicDualObj_le_cBarTransform [Fintype ι] [Fintype κ] [Nonempty κ]
    (C : Matrix ι κ ℝ) {a : ι → ℝ} (ha : ∀ i, 0 < a i) (b : κ → ℝ)
    {γ : ℝ} (hγ : 0 < γ) (f : ι → ℝ) (g : κ → ℝ) :
    entropicDualObj C a b γ f g ≤ entropicDualObj C a b γ (cBarTransform C a γ g) g := by
  rw [entropicDualObj_eq_sum_row, entropicDualObj_eq_sum_row]
  refine add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) _
  rw [← sub_nonneg, cBarTransform_apply]
  exact cTransform_term_sub_ge (ha i) hγ (sum_exp_sub_div_pos' C γ g i)

/-- At an even iteration `k`, the Sinkhorn dual update sets `f_{k+1} = cBarTransform C a γ g_k`
and `g_{k+1} = g_k`. -/
theorem sinkhornDualAt_succ_even [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (C : Matrix ι κ ℝ) {a : ι → ℝ} (ha : ∀ i, 0 < a i) {b : κ → ℝ} (hb : ∀ j, 0 < b j)
    {γ : ℝ} (hγ : 0 < γ) {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) {v₀ : κ → ℝ} (hv₀ : ∀ j, 0 < v₀ j)
    {k : ℕ} (hk : Even k) :
    sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ (k + 1) =
      (cBarTransform C a γ (sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ k).2,
        (sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ k).2) := by
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hv_pos := (sinkhornUV_pos (gibbsKernel_pos C γ) ha hb hu₀ hv₀ k).2
  ext i
  · simp only [sinkhornDualAt_fst, sinkhornUV_succ_even _ _ _ _ _ hk, Matrix.sinkhornUpdate_apply,
      Matrix.mulVec, dotProduct, gibbsKernel_apply, cBarTransform_apply, sinkhornDualAt_snd]
    have hsum : (∑ j, Real.exp (-C i j / γ) * (sinkhornUV (gibbsKernel C γ) a b u₀ v₀ k).2 j) =
        ∑ j, Real.exp
          ((γ * Real.log ((sinkhornUV (gibbsKernel C γ) a b u₀ v₀ k).2 j) - C i j) / γ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : (γ * Real.log ((sinkhornUV (gibbsKernel C γ) a b u₀ v₀ k).2 j) - C i j) / γ =
          -C i j / γ + Real.log ((sinkhornUV (gibbsKernel C γ) a b u₀ v₀ k).2 j) := by
        field_simp; ring
      rw [hexp, Real.exp_add, Real.exp_log (hv_pos j)]
    have hpos := sum_exp_sub_div_pos' C γ
      (fun j ↦ γ * Real.log ((sinkhornUV (gibbsKernel C γ) a b u₀ v₀ k).2 j)) i
    rw [hsum, Real.log_div (ha i).ne' hpos.ne', mul_sub]
  · simp [sinkhornDualAt_snd, sinkhornUV_succ_even _ _ _ _ _ hk]

/-- At an odd iteration `k`, the Sinkhorn dual update sets `f_{k+1} = f_k` and
`g_{k+1} = cTransform C b γ f_k`. -/
theorem sinkhornDualAt_succ_odd [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (C : Matrix ι κ ℝ) {a : ι → ℝ} (ha : ∀ i, 0 < a i) {b : κ → ℝ} (hb : ∀ j, 0 < b j)
    {γ : ℝ} (hγ : 0 < γ) {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) {v₀ : κ → ℝ} (hv₀ : ∀ j, 0 < v₀ j)
    {k : ℕ} (hk : ¬Even k) :
    sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ (k + 1) =
      ((sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ k).1,
        cTransform C b γ (sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ k).1) := by
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hu_pos := (sinkhornUV_pos (gibbsKernel_pos C γ) ha hb hu₀ hv₀ k).1
  ext j
  · simp [sinkhornDualAt_fst, sinkhornUV_succ_odd _ _ _ _ _ hk]
  · simp only [sinkhornDualAt_snd, sinkhornUV_succ_odd _ _ _ _ _ hk, Matrix.sinkhornUpdate_apply,
      Matrix.transpose_apply, Matrix.mulVec, dotProduct, gibbsKernel_apply, cTransform_apply,
      sinkhornDualAt_fst]
    have hsum : (∑ i, Real.exp (-C i j / γ) * (sinkhornUV (gibbsKernel C γ) a b u₀ v₀ k).1 i) =
        ∑ i, Real.exp
          ((γ * Real.log ((sinkhornUV (gibbsKernel C γ) a b u₀ v₀ k).1 i) - C i j) / γ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hexp : (γ * Real.log ((sinkhornUV (gibbsKernel C γ) a b u₀ v₀ k).1 i) - C i j) / γ =
          -C i j / γ + Real.log ((sinkhornUV (gibbsKernel C γ) a b u₀ v₀ k).1 i) := by
        field_simp; ring
      rw [hexp, Real.exp_add, Real.exp_log (hu_pos i)]
    have hpos := sum_exp_sub_div_pos C γ
      (fun i ↦ γ * Real.log ((sinkhornUV (gibbsKernel C γ) a b u₀ v₀ k).1 i)) j
    rw [hsum, Real.log_div (hb j).ne' hpos.ne', mul_sub]

/-- Any global maximizer `(fstar, gstar)` of `entropicDualObj C a b γ` satisfies the fixed-point
equations `fstar = cBarTransform C a γ gstar` and `gstar = cTransform C b γ fstar`. -/
theorem optimal_dual_cTransform_fixed [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (C : Matrix ι κ ℝ) {a : ι → ℝ} (ha : ∀ i, 0 < a i) {b : κ → ℝ} (hb : ∀ j, 0 < b j)
    {γ : ℝ} (hγ : 0 < γ) {fstar : ι → ℝ} {gstar : κ → ℝ}
    (hopt : ∀ f g, entropicDualObj C a b γ f g ≤ entropicDualObj C a b γ fstar gstar) :
    fstar = cBarTransform C a γ gstar ∧ gstar = cTransform C b γ fstar := by
  refine ⟨funext fun i₀ ↦ ?_, funext fun j₀ ↦ ?_⟩
  · by_contra hne
    rw [cBarTransform_apply] at hne
    have hlt : entropicDualObj C a b γ fstar gstar <
        entropicDualObj C a b γ (cBarTransform C a γ gstar) gstar := by
      rw [entropicDualObj_eq_sum_row, entropicDualObj_eq_sum_row]
      refine add_lt_add_right (Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩) _
      · rw [← sub_nonneg, cBarTransform_apply]
        exact cTransform_term_sub_ge (ha i) hγ (sum_exp_sub_div_pos' C γ gstar i)
      · rw [← sub_pos, cBarTransform_apply]
        exact cTransform_term_sub_pos (ha i₀) hγ (sum_exp_sub_div_pos' C γ gstar i₀) hne
    exact not_lt_of_ge (hopt _ _) hlt
  · by_contra hne
    rw [cTransform_apply] at hne
    have hlt : entropicDualObj C a b γ fstar gstar <
        entropicDualObj C a b γ fstar (cTransform C b γ fstar) := by
      rw [entropicDualObj_eq_sum_col, entropicDualObj_eq_sum_col]
      refine add_lt_add_right (Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩) _
      · rw [← sub_nonneg, cTransform_apply]
        exact cTransform_term_sub_ge (hb j) hγ (sum_exp_sub_div_pos C γ fstar j)
      · rw [← sub_pos, cTransform_apply]
        exact cTransform_term_sub_pos (hb j₀) hγ (sum_exp_sub_div_pos C γ fstar j₀) hne
    exact not_lt_of_ge (hopt _ _) hlt

end TransformsAndDualBlockAscent

section DiscreteEquicontinuity

variable {ι κ : Type*}

private theorem matMax_sub_matMin_le_linftyNormMat [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j) :
    matMax C - matMin C ≤ linftyNormMat C := by
  have hmin : 0 ≤ matMin C := by
    rw [matMin_def]
    exact (Finset.le_inf'_iff Finset.univ_nonempty _).2 fun p _ ↦ hC p.1 p.2
  have hmax : matMax C ≤ linftyNormMat C := by
    rw [matMax_def]
    exact (Finset.sup'_le_iff Finset.univ_nonempty _).2 fun p _ ↦
      (le_abs_self (C p.1 p.2)).trans (abs_le_linftyNormMat C p.1 p.2)
  linarith

/-- Discrete equicontinuity of the `(C, γ)`-transform (Lemma 2.6): the oscillation of
`f^{(C, γ)} - γ log b` is bounded by `max(C) - min(C)` and by `‖C‖_∞`. -/
theorem cTransform_oscillation_le [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j) {b : κ → ℝ} (hb : ∀ j, 0 < b j)
    {γ : ℝ} (hγ : 0 < γ) (f : ι → ℝ) :
    vecMax (fun j ↦ cTransform C b γ f j - γ * Real.log (b j)) -
        vecMin (fun j ↦ cTransform C b γ f j - γ * Real.log (b j)) ≤
      matMax C - matMin C ∧
    vecMax (fun j ↦ cTransform C b γ f j - γ * Real.log (b j)) -
        vecMin (fun j ↦ cTransform C b γ f j - γ * Real.log (b j)) ≤
      linftyNormMat C := by
  have hγ0 : γ ≠ 0 := hγ.ne'
  let φ : κ → ℝ := fun j ↦ cTransform C b γ f j - γ * Real.log (b j)
  have hsum_one : ∀ j, ∑ i, Real.exp ((f i + φ j - C i j) / γ) = 1 := by
    intro j
    have heq : ∑ i, Real.exp ((f i + φ j - C i j) / γ) =
        (∑ i, Real.exp ((f i + cTransform C b γ f j - C i j) / γ)) * (b j)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hexp : (f i + φ j - C i j) / γ =
          (f i + cTransform C b γ f j - C i j) / γ - Real.log (b j) := by
        dsimp [φ]; field_simp; ring
      rw [hexp, Real.exp_sub, Real.exp_log (hb j), div_eq_mul_inv]
    rw [heq, sum_exp_add_cTransform_div_eq C hb hγ0 f j, mul_inv_cancel₀ (hb j).ne']
  have hpair : ∀ j j', φ j - φ j' ≤ matMax C - matMin C := by
    intro j j'
    by_contra hgt
    push Not at hgt
    have hlt : ∑ i, Real.exp ((f i + φ j' - C i j') / γ) <
        ∑ i, Real.exp ((f i + φ j - C i j) / γ) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
      rw [Real.exp_lt_exp]
      refine div_lt_div_of_pos_right ?_ hγ
      linarith [sub_le_sub (le_matMax C i j) (matMin_le C i j')]
    linarith [hsum_one j, hsum_one j']
  have hosc : vecMax φ - vecMin φ ≤ matMax C - matMin C := by
    have hmax : ∀ j', vecMax φ ≤ φ j' + (matMax C - matMin C) := fun j' ↦
      (vecMax_le_iff).2 fun j ↦ by linarith [hpair j j']
    have hmin : vecMax φ - (matMax C - matMin C) ≤ vecMin φ :=
      (le_vecMin_iff).2 fun j' ↦ by linarith [hmax j']
    linarith
  exact ⟨hosc, hosc.trans (matMax_sub_matMin_le_linftyNormMat hC)⟩

/-- Discrete equicontinuity of the `\overline{(C, γ)}`-transform (Lemma 2.6): the oscillation of
`g^{\overline{(C, γ)}} - γ log a` is bounded by `max(C) - min(C)` and by `‖C‖_∞`. -/
theorem cBarTransform_oscillation_le [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j) {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {γ : ℝ} (hγ : 0 < γ) (g : κ → ℝ) :
    vecMax (fun i ↦ cBarTransform C a γ g i - γ * Real.log (a i)) -
        vecMin (fun i ↦ cBarTransform C a γ g i - γ * Real.log (a i)) ≤
      matMax C - matMin C ∧
    vecMax (fun i ↦ cBarTransform C a γ g i - γ * Real.log (a i)) -
        vecMin (fun i ↦ cBarTransform C a γ g i - γ * Real.log (a i)) ≤
      linftyNormMat C := by
  have hγ0 : γ ≠ 0 := hγ.ne'
  let ψ : ι → ℝ := fun i ↦ cBarTransform C a γ g i - γ * Real.log (a i)
  have hsum_one : ∀ i, ∑ j, Real.exp ((ψ i + g j - C i j) / γ) = 1 := by
    intro i
    have heq : ∑ j, Real.exp ((ψ i + g j - C i j) / γ) =
        (∑ j, Real.exp ((cBarTransform C a γ g i + g j - C i j) / γ)) * (a i)⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : (ψ i + g j - C i j) / γ =
          (cBarTransform C a γ g i + g j - C i j) / γ - Real.log (a i) := by
        dsimp [ψ]; field_simp; ring
      rw [hexp, Real.exp_sub, Real.exp_log (ha i), div_eq_mul_inv]
    rw [heq, sum_exp_cBarTransform_add_div_eq C ha hγ0 g i, mul_inv_cancel₀ (ha i).ne']
  have hpair : ∀ i i', ψ i - ψ i' ≤ matMax C - matMin C := by
    intro i i'
    by_contra hgt
    push Not at hgt
    have hlt : ∑ j, Real.exp ((ψ i' + g j - C i' j) / γ) <
        ∑ j, Real.exp ((ψ i + g j - C i j) / γ) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
      rw [Real.exp_lt_exp]
      refine div_lt_div_of_pos_right ?_ hγ
      linarith [sub_le_sub (le_matMax C i j) (matMin_le C i' j)]
    linarith [hsum_one i, hsum_one i']
  have hosc : vecMax ψ - vecMin ψ ≤ matMax C - matMin C := by
    have hmax : ∀ i', vecMax ψ ≤ ψ i' + (matMax C - matMin C) := fun i' ↦
      (vecMax_le_iff).2 fun i ↦ by linarith [hpair i i']
    have hmin : vecMax ψ - (matMax C - matMin C) ≤ vecMin ψ :=
      (le_vecMin_iff).2 fun i' ↦ by linarith [hmax i']
    linarith
  exact ⟨hosc, hosc.trans (matMax_sub_matMin_le_linftyNormMat hC)⟩

/-- Tightness of the discrete equicontinuity oscillation bound (Remark 2.7): for `f = 0`, if column
`j` of `C` is identically `M` and column `j'` is identically `0`, then
`(0^{(C, γ)}_j - γ log b_j) = (0^{(C, γ)}_{j'} - γ log b_{j'}) + M`. -/
theorem cTransform_oscillation_tight [Fintype ι] [Nonempty ι]
    (C : Matrix ι κ ℝ) (b : κ → ℝ) {γ : ℝ} (hγ : γ ≠ 0)
    {M : ℝ} {j j' : κ} (hj : ∀ i, C i j = M) (hj' : ∀ i, C i j' = 0) :
    (cTransform C b γ (fun _ ↦ 0) j - γ * Real.log (b j)) =
      (cTransform C b γ (fun _ ↦ 0) j' - γ * Real.log (b j')) + M := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hj_eq : cTransform C b γ (fun _ ↦ 0) j - γ * Real.log (b j) =
      -γ * Real.log (Fintype.card ι : ℝ) + M := by
    simp only [cTransform_apply, hj, zero_sub, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp]
    have h1 : γ * (-M / γ) = -M := by field_simp
    linarith
  have hj'_eq : cTransform C b γ (fun _ ↦ 0) j' - γ * Real.log (b j') =
      -γ * Real.log (Fintype.card ι : ℝ) := by
    simp only [cTransform_apply, hj', sub_zero, zero_div, Real.exp_zero, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  linarith

/-- Continuous `(c, γ)`-transform `\alpha^{(c, γ)}(y) = -γ log ∫_X exp((α(x) - c(x, y)) / γ) da`
from Remark 2.8. -/
noncomputable def continuousCTransform {X Y : Type*} [MeasurableSpace X]
    (c : X × Y → ℝ) (a : MeasureTheory.Measure X) (γ : ℝ) (α : X → ℝ) (y : Y) : ℝ :=
  -γ * Real.log (∫ x, Real.exp ((α x - c (x, y)) / γ) ∂a)

theorem continuousCTransform_apply {X Y : Type*} [MeasurableSpace X]
    (c : X × Y → ℝ) (a : MeasureTheory.Measure X) (γ : ℝ) (α : X → ℝ) (y : Y) :
    continuousCTransform c a γ α y =
      -γ * Real.log (∫ x, Real.exp ((α x - c (x, y)) / γ) ∂a) :=
  (rfl)

/-- Variational characterization of the continuous `(c, γ)`-transform (Remark 2.8): for any `y`,
`s_star = continuousCTransform c a γ α y` maximizes
`s ↦ s - γ ∫_X exp((α(x) + s - c(x, y)) / γ) da(x)` over all `s : ℝ`. -/
theorem continuousCTransform_isMax {X Y : Type*} [MeasurableSpace X]
    (c : X × Y → ℝ) (a : MeasureTheory.Measure X) {γ : ℝ} (hγ : 0 < γ)
    (α : X → ℝ) (y : Y)
    (hIpos : 0 < ∫ x, Real.exp ((α x - c (x, y)) / γ) ∂a) (s : ℝ) :
    s - γ * ∫ x, Real.exp ((α x + s - c (x, y)) / γ) ∂a ≤
      continuousCTransform c a γ α y -
        γ * ∫ x, Real.exp ((α x + continuousCTransform c a γ α y - c (x, y)) / γ) ∂a := by
  have hγ0 : γ ≠ 0 := hγ.ne'
  let I : ℝ := ∫ x, Real.exp ((α x - c (x, y)) / γ) ∂a
  let sstar : ℝ := continuousCTransform c a γ α y
  have hscale : ∀ t : ℝ,
      ∫ x, Real.exp ((α x + t - c (x, y)) / γ) ∂a = Real.exp (t / γ) * I := fun t ↦ by
    have hfun : (fun x ↦ Real.exp ((α x + t - c (x, y)) / γ)) =
        fun x ↦ Real.exp (t / γ) * Real.exp ((α x - c (x, y)) / γ) := funext fun x ↦ by
      rw [← Real.exp_add]; congr 1; ring
    rw [hfun, MeasureTheory.integral_const_mul]
  have hIsstar : Real.exp (sstar / γ) * I = 1 := by
    have hexp : sstar / γ = -Real.log I := by
      dsimp [sstar, I]
      rw [continuousCTransform_apply]
      field_simp
    rw [hexp, Real.exp_neg, Real.exp_log hIpos, inv_mul_cancel₀ hIpos.ne']
  have hIs : Real.exp (s / γ) * I = Real.exp ((s - sstar) / γ) := by
    have h1 : Real.exp ((s - sstar) / γ) = Real.exp (s / γ) * (Real.exp (sstar / γ))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [h1, eq_inv_of_mul_eq_one_right hIsstar]
  rw [hscale s, hscale sstar, hIs, hIsstar, mul_one]
  have hexp_ineq := Real.add_one_le_exp ((s - sstar) / γ)
  have hmul : s - sstar + γ ≤ γ * Real.exp ((s - sstar) / γ) := by
    have := mul_le_mul_of_nonneg_left hexp_ineq hγ.le
    have heq : γ * ((s - sstar) / γ + 1) = s - sstar + γ := by field_simp
    linarith
  linarith

/-- Modulus-of-continuity preservation (equicontinuity) for the continuous `(c, γ)`-transform on
compact metric spaces (Remark 2.8): if `|c(x, y) - c(x, y')| ≤ ω (dist y y')` for
all `x, y, y'`, then `|α^{(c, γ)}(y) - α^{(c, γ)}(y')| ≤ ω (dist y y')`. -/
theorem continuousCTransform_modulus_of_compact {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace X] [BorelSpace X]
    (c : X × Y → ℝ) (hc : Continuous c)
    (a : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure a] (ha : a ≠ 0)
    {γ : ℝ} (hγ : 0 < γ) (α : X → ℝ) (hα : Continuous α) (ω : ℝ → ℝ)
    (hc_mod : ∀ (x : X) (y y' : Y), |c (x, y) - c (x, y')| ≤ ω (dist y y')) (y y' : Y) :
    |continuousCTransform c a γ α y - continuousCTransform c a γ α y'| ≤ ω (dist y y') := by
  have ha_univ : 0 < (a Set.univ).toReal :=
    ENNReal.toReal_pos (MeasureTheory.Measure.measure_univ_ne_zero.mpr ha)
      (MeasureTheory.measure_ne_top a Set.univ)
  have hne_X : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    apply ha
    ext s _
    simp [Set.eq_empty_of_isEmpty s]
  obtain ⟨Mα, hMα⟩ : ∃ Mα : ℝ, ∀ x : X, |α x| ≤ Mα := by
    obtain ⟨Mα, hMα⟩ := (isCompact_univ : IsCompact (Set.univ : Set X)).bddAbove_image
      hα.norm.continuousOn
    exact ⟨Mα, fun x ↦ hMα ⟨x, Set.mem_univ x, rfl⟩⟩
  obtain ⟨Mc, hMc⟩ : ∃ Mc : ℝ, ∀ p : X × Y, |c p| ≤ Mc := by
    obtain ⟨Mc, hMc⟩ := (isCompact_univ : IsCompact (Set.univ : Set (X × Y))).bddAbove_image
      hc.norm.continuousOn
    exact ⟨Mc, fun p ↦ hMc ⟨p, Set.mem_univ p, rfl⟩⟩
  have hint : ∀ z : Y, MeasureTheory.Integrable (fun x ↦ Real.exp ((α x - c (x, z)) / γ)) a := by
    intro z
    have hcont : Continuous (fun x ↦ Real.exp ((α x - c (x, z)) / γ)) :=
      ((hα.sub (hc.comp (Continuous.prodMk_left z))).div_const γ).rexp
    refine MeasureTheory.Integrable.of_bound hcont.aestronglyMeasurable
      (Real.exp ((Mα + Mc) / γ)) (MeasureTheory.ae_of_all a fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact div_le_div_of_nonneg_right
      (by linarith [(abs_le.mp (hMα x)).2, (abs_le.mp (hMc (x, z))).1]) hγ.le
  have hIpos : ∀ z : Y, 0 < ∫ x, Real.exp ((α x - c (x, z)) / γ) ∂a := by
    intro z
    let m : ℝ := Real.exp (-(Mα + Mc) / γ)
    have hm_pos : 0 < m := Real.exp_pos _
    have hconst : ∫ _x : X, m ∂a = (a Set.univ).toReal * m := by
      simp [MeasureTheory.integral_const, MeasureTheory.measureReal_def, smul_eq_mul]
    have hle : ∫ _x : X, m ∂a ≤ ∫ x, Real.exp ((α x - c (x, z)) / γ) ∂a := by
      refine MeasureTheory.integral_mono (MeasureTheory.integrable_const m) (hint z) fun x ↦ ?_
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (by linarith [(abs_le.mp (hMα x)).1, (abs_le.mp (hMc (x, z))).2]) hγ.le)
    rw [hconst] at hle
    exact (mul_pos ha_univ hm_pos).trans_le hle
  have hbound : ∀ u v : Y,
      continuousCTransform c a γ α v - continuousCTransform c a γ α u ≤ ω (dist u v) := by
    intro u v
    have hI_le : ∫ x, Real.exp ((α x - c (x, u)) / γ) ∂a ≤
        Real.exp (ω (dist u v) / γ) * ∫ x, Real.exp ((α x - c (x, v)) / γ) ∂a := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono (hint u) ((hint v).const_mul _) fun x ↦ ?_
      rw [← Real.exp_add, Real.exp_le_exp, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hγ.le
      have hmod := (abs_le.mp (hc_mod x u v)).1
      linarith
    have hlog := Real.log_le_log (hIpos u) hI_le
    rw [Real.log_mul (Real.exp_pos _).ne' (hIpos v).ne', Real.log_exp] at hlog
    rw [continuousCTransform_apply, continuousCTransform_apply]
    have hmul := mul_le_mul_of_nonneg_left hlog hγ.le
    have hγ0 : γ ≠ 0 := hγ.ne'
    have h1 : γ * (ω (dist u v) / γ + Real.log (∫ x, Real.exp ((α x - c (x, v)) / γ) ∂a)) =
        ω (dist u v) + γ * Real.log (∫ x, Real.exp ((α x - c (x, v)) / γ) ∂a) := by
      field_simp
    linarith
  rw [abs_le]
  constructor
  · have h1 := hbound y y'
    linarith
  · have h2 := hbound y' y
    rw [dist_comm] at h2
    linarith

/-- Equivalence between the discrete KL-regularized dual objective and the Shannon entropic dual
objective `entropicDualObj` (Remark 2.8). -/
theorem continuous_kl_dual_eq_entropicDualObj [Fintype ι] [Fintype κ]
    (C : Matrix ι κ ℝ) {a : ι → ℝ} (ha : ∀ i, 0 < a i) {b : κ → ℝ} (hb : ∀ j, 0 < b j)
    {γ : ℝ} (hγ : γ ≠ 0) (α : ι → ℝ) (β : κ → ℝ) :
    (∑ i, α i * a i) + (∑ j, β j * b j) -
        γ * ∑ i, ∑ j, Real.exp ((α i + β j - C i j) / γ) * a i * b j =
      entropicDualObj C a b γ
          (fun i ↦ α i + γ * Real.log (a i)) (fun j ↦ β j + γ * Real.log (b j)) -
        γ * (∑ i, Real.log (a i) * a i) - γ * (∑ j, Real.log (b j) * b j) := by
  rw [entropicDualObj_def]
  have h1 : ∑ i, (α i + γ * Real.log (a i)) * a i - γ * ∑ i, Real.log (a i) * a i =
      ∑ i, α i * a i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : ∑ j, (β j + γ * Real.log (b j)) * b j - γ * ∑ j, Real.log (b j) * b j =
      ∑ j, β j * b j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h3 : ∑ i, ∑ j,
        Real.exp (((α i + γ * Real.log (a i)) + (β j + γ * Real.log (b j)) - C i j) / γ) =
      ∑ i, ∑ j, Real.exp ((α i + β j - C i j) / γ) * a i * b j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : ((α i + γ * Real.log (a i)) + (β j + γ * Real.log (b j)) - C i j) / γ =
        (α i + β j - C i j) / γ + Real.log (a i) + Real.log (b j) := by field_simp; ring
    rw [hexp, Real.exp_add, Real.exp_add, Real.exp_log (ha i), Real.exp_log (hb j)]
  rw [h3]
  linarith [h1, h2]

/-- Uniform oscillation bound for Sinkhorn dual iterates `(f_k, g_k)` with `k ≥ 2`
(Corollary 2.9). -/
theorem sinkhorn_dual_oscillation_le [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j) {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {b : κ → ℝ} (hb : ∀ j, 0 < b j) {γ : ℝ} (hγ : 0 < γ)
    {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) {v₀ : κ → ℝ} (hv₀ : ∀ j, 0 < v₀ j)
    {k : ℕ} (hk : 2 ≤ k) :
    (vecMax (fun i ↦ (sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ k).1 i - γ * Real.log (a i)) -
        vecMin (fun i ↦
          (sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ k).1 i - γ * Real.log (a i)) ≤
      linftyNormMat C) ∧
    (vecMax (fun j ↦ (sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ k).2 j - γ * Real.log (b j)) -
        vecMin (fun j ↦
          (sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ k).2 j - γ * Real.log (b j)) ≤
      linftyNormMat C) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, (Nat.sub_add_cancel hk).symm⟩
  by_cases hr : Even r
  · have hr1 : ¬Even (r + 1) := by simpa [Nat.even_add_one] using hr
    have hs1 := sinkhornDualAt_succ_even C ha hb hγ hu₀ hv₀ hr
    have hs2 := sinkhornDualAt_succ_odd C ha hb hγ hu₀ hv₀ hr1
    have hf : (sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ (r + 2)).1 =
        cBarTransform C a γ (sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ r).2 := by rw [hs2, hs1]
    have hg : (sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ (r + 2)).2 =
        cTransform C b γ
          (cBarTransform C a γ (sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ r).2) := by
      rw [hs2, hs1]
    rw [hf, hg]
    exact ⟨(cBarTransform_oscillation_le hC ha hγ _).2, (cTransform_oscillation_le hC hb hγ _).2⟩
  · have hr1 : Even (r + 1) := by simpa [Nat.even_add_one] using hr
    have hs1 := sinkhornDualAt_succ_odd C ha hb hγ hu₀ hv₀ hr
    have hs2 := sinkhornDualAt_succ_even C ha hb hγ hu₀ hv₀ hr1
    have hf : (sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ (r + 2)).1 =
        cBarTransform C a γ
          (cTransform C b γ (sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ r).1) := by
      rw [hs2, hs1]
    have hg : (sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ (r + 2)).2 =
        cTransform C b γ (sinkhornDualAt (gibbsKernel C γ) a b u₀ v₀ γ r).1 := by rw [hs2, hs1]
    rw [hf, hg]
    exact ⟨(cBarTransform_oscillation_le hC ha hγ _).2, (cTransform_oscillation_le hC hb hγ _).2⟩

/-- Uniform oscillation bound for optimal dual potentials `(fstar, gstar)` (Corollary 2.9). -/
theorem optimal_dual_oscillation_le [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j) {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {b : κ → ℝ} (hb : ∀ j, 0 < b j) {γ : ℝ} (hγ : 0 < γ)
    {fstar : ι → ℝ} {gstar : κ → ℝ}
    (hopt : ∀ f g, entropicDualObj C a b γ f g ≤ entropicDualObj C a b γ fstar gstar) :
    (vecMax (fun i ↦ fstar i - γ * Real.log (a i)) -
        vecMin (fun i ↦ fstar i - γ * Real.log (a i)) ≤ linftyNormMat C) ∧
    (vecMax (fun j ↦ gstar j - γ * Real.log (b j)) -
        vecMin (fun j ↦ gstar j - γ * Real.log (b j)) ≤ linftyNormMat C) := by
  obtain ⟨hf, hg⟩ := optimal_dual_cTransform_fixed C ha hb hγ hopt
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hf]
    exact (cBarTransform_oscillation_le hC ha hγ gstar).2
  · conv_lhs => rw [hg]
    exact (cTransform_oscillation_le hC hb hγ fstar).2

end DiscreteEquicontinuity

end Papers.arxiv_2305_14939
