module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, Shota Ogawa, "Improvement
   of selection formulas of mesh size and truncation numbers for the DE-Sinc approximation and
   its theoretical error bound", arXiv:2303.08334, https://arxiv.org/abs/2303.08334, DOI:
   https://doi.org/10.1007/s13160-023-00634-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ArsinhRatio
public import PaperLib.NumericalAnalysis.Approximation.DeSinc

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite DE-Sinc Truncation, Tail Bounds, and Selection Formulas

This module formalizes the finite truncated double-exponential Sinc (DE-Sinc) approximation,
explicit left and right truncation tail bounds, and the selection formulas for the mesh size $h$,
truncation numbers $M, N$, and error constants $C$ studied by Okayama and Ogawa (`arXiv:2303.08334`,
`improve-h-n-DE.tex`).

## Main declarations

* `Papers.arxiv_2303_08334.deSincTrunc`, `deSincTrunc_def`, `deSincTrunc_mul_intCast`: finite
  DE-Sinc sum and cardinal interpolation.
* `Papers.arxiv_2303_08334.summable_norm_posTail_of_hasDEStripDecay`,
  `summable_norm_negTail_of_hasDEStripDecay`, `deSincInf_sub_deSincTrunc_eq`,
  `norm_deSincInf_sub_deSincTrunc_le_tails`, `norm_sub_deSincTrunc_le_add_tails`: tail
  summability, tail-series splitting, and discretization-plus-tails error decomposition.
* `Papers.arxiv_2303_08334.tsum_norm_posTail_le`, `tsum_norm_negTail_le`, `genLeftTrunc`,
  `genLeftTrunc_def`, `genRightTrunc`, `genRightTrunc_def`, `norm_truncTail_le_of_arsinh_ceil`:
  explicit tail bounds and general $\mathrm{arsinh}$-ceiling truncation numbers.
* `Papers.arxiv_2303_08334.stdMeshSize`, `stdMeshSize_def`, `stdMeshSize_pos`, `stdLeftTrunc`,
  `stdLeftTrunc_def`, `stdRightTrunc`, `stdRightTrunc_def`, `stdLeftTrunc_eq_of_eq`,
  `stdRightTrunc_eq_of_eq`, `stdLeftTrunc_intCast`, `stdRightTrunc_intCast`, `existConst`,
  `existConst_def`: standard DE-Sinc selection formulas and error constant.
* `Papers.arxiv_2303_08334.improvedMeshSize1`, `improvedMeshSize1_def`, `improvedMeshSize1_pos`,
  `improvedLeftTrunc1`, `improvedLeftTrunc1_def`, `improvedRightTrunc1`,
  `improvedRightTrunc1_def`, `improvedLeftTrunc1_eq_genLeftTrunc`,
  `improvedRightTrunc1_eq_genRightTrunc`, `improvedLeftTrunc1_eq_of_eq`,
  `improvedRightTrunc1_eq_of_eq`, `improvedConst1`, `improvedConst1_def`: first improved
  DE-Sinc selection formulas and constant.
* `Papers.arxiv_2303_08334.improvedMeshSize2`, `improvedMeshSize2_def`, `improvedMeshSize2_pos`,
  `improvedLeftTrunc2`, `improvedLeftTrunc2_def`, `improvedRightTrunc2`,
  `improvedRightTrunc2_def`, `improvedLeftTrunc2_eq_of_eq`, `improvedRightTrunc2_eq_of_eq`,
  `improvedConst2`, `improvedConst2_def`: second improved DE-Sinc selection formulas and constant.
* `Papers.arxiv_2303_08334.genMeshSize`, `genMeshSize_def`, `genMeshSize_pos`, `corMeshSize`,
  `corMeshSize_def`, `corMeshSize_pos`, `corMeshSize_eq_genMeshSize`, `corLeftTrunc`,
  `corLeftTrunc_def`, `corLeftTrunc_eq_ceil`, `corLeftTrunc_eq_genLeftTrunc`, `corRightTrunc`,
  `corRightTrunc_def`, `corRightTrunc_eq_ceil`, `corRightTrunc_eq_genRightTrunc`, `corConst`,
  `corConst_def`, `corConst_eq_improvedConst2`: general $q$-mesh formula and linear-$q$
  corollary formulas.

## Source correspondence

`improve-h-n-DE.tex`:
* `\label{eq:sinc-approx-finite}`: `Papers.arxiv_2303_08334.deSincTrunc`, `deSincTrunc_def`,
  `deSincTrunc_mul_intCast`.
* `\label{eq:standard-h-DE}`, `\label{thm:exist}`:
  `Papers.arxiv_2303_08334.stdMeshSize`, `stdMeshSize_pos`, `stdLeftTrunc`, `stdRightTrunc`,
  `stdLeftTrunc_intCast`, `stdRightTrunc_intCast`, `existConst`.
* `\label{eq:improve-h-DE-1}`, `\label{thm:new1}`:
  `Papers.arxiv_2303_08334.improvedMeshSize1`, `improvedLeftTrunc1`, `improvedRightTrunc1`,
  `improvedConst1`.
* `\label{eq:improve-h-DE-2}`, `\label{thm:new2}`:
  `Papers.arxiv_2303_08334.improvedMeshSize2`, `improvedLeftTrunc2`, `improvedRightTrunc2`,
  `improvedConst2`.
* `\label{lem:new}`: `Papers.arxiv_2303_08334.deSincInf_sub_deSincTrunc_eq`,
  `norm_deSincInf_sub_deSincTrunc_le_tails`, `norm_sub_deSincTrunc_le_add_tails`,
  `tsum_norm_posTail_le`, `tsum_norm_negTail_le`, `genLeftTrunc`, `genRightTrunc`,
  `norm_truncTail_le_of_arsinh_ceil`.
* `\label{thm:new3}`,
  `\label{eq:improve-M-N-4}`: `Papers.arxiv_2303_08334.genMeshSize`, `corMeshSize`,
  `corLeftTrunc`, `corRightTrunc`, `corConst`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_08334

open Filter Set
open scoped Interval

/-! ### 1. Finite DE-Sinc Sum and Tail Estimates -/

/-- Finite truncated DE-Sinc interpolation sum
$\sum_{k=-M}^{N} F(k h)\,\mathrm{sinc}((x - k h)/h)$. -/
noncomputable def deSincTrunc (F : ℂ → ℂ) (h : ℝ) (M N : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
    F ((k * h : ℝ) : ℂ) * (Approximation.normSinc ((x - k * h) / h) : ℂ)

/-- Defining formula for `Papers.arxiv_2303_08334.deSincTrunc`. -/
theorem deSincTrunc_def (F : ℂ → ℂ) (h : ℝ) (M N : ℕ) (x : ℝ) :
    deSincTrunc F h M N x =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ),
        F ((k * h : ℝ) : ℂ) * (Approximation.normSinc ((x - k * h) / h) : ℂ) :=
  rfl

/-- Cardinal interpolation property of `deSincTrunc` at grid nodes $k h$ with
$-M \le k \le N$ and $h \ne 0$. -/
theorem deSincTrunc_mul_intCast {F : ℂ → ℂ} {h : ℝ} {M N : ℕ} (k : ℤ)
    (hkM : -(M : ℤ) ≤ k) (hkN : k ≤ (N : ℤ)) (hh : h ≠ 0) :
    deSincTrunc F h M N (k * h) = F ((k * h : ℝ) : ℂ) := by
  rw [deSincTrunc_def]
  have hk_mem : k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ) := Finset.mem_Icc.mpr ⟨hkM, hkN⟩
  rw [Finset.sum_eq_single k]
  · simp [sub_self, zero_div]
  · intro m _ hmk
    have hm_eq : ((k : ℝ) * h - (m : ℝ) * h) / h = ((k - m : ℤ) : ℝ) := by
      push_cast
      field_simp [hh]
    rw [hm_eq, Approximation.normSinc_intCast, ite_eq_right_iff.mpr fun h0 ↦
      absurd h0 (sub_ne_zero.mpr hmk.symm)]
    simp
  · intro hnot
    exact absurd hk_mem hnot

private lemma norm_real_le_mul_exp_neg_sinh_right {F : ℂ → ℂ} {L R α β d : ℝ}
    (hF : Approximation.HasDEStripDecay F L R α β d) (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β)
    (x : ℝ) :
    ‖F (x : ℂ)‖ ≤ R * Real.exp (-Real.pi * β * Real.sinh x) := by
  have h1a : 1 ≤ (1 + Real.exp (-Real.pi * Real.sinh x)) ^ α :=
    Real.one_le_rpow (by linarith [Real.exp_pos (-Real.pi * Real.sinh x)]) hα.le
  have h2b : Real.exp (Real.pi * β * Real.sinh x) ≤ (1 + Real.exp (Real.pi * Real.sinh x)) ^ β := by
    calc Real.exp (Real.pi * β * Real.sinh x)
        = (Real.exp (Real.pi * Real.sinh x)) ^ β := by rw [← Real.exp_mul]; ring_nf
      _ ≤ (1 + Real.exp (Real.pi * Real.sinh x)) ^ β :=
          Real.rpow_le_rpow (Real.exp_pos _).le (by linarith) hβ.le
  have hden : Real.exp (Real.pi * β * Real.sinh x) ≤
      (1 + Real.exp (-Real.pi * Real.sinh x)) ^ α * (1 + Real.exp (Real.pi * Real.sinh x)) ^ β :=
    (le_mul_of_one_le_left (Real.exp_pos _).le h1a).trans
      (mul_le_mul_of_nonneg_left h2b (by positivity))
  calc ‖F (x : ℂ)‖
      ≤ R / ((1 + Real.exp (-Real.pi * Real.sinh x)) ^ α *
          (1 + Real.exp (Real.pi * Real.sinh x)) ^ β) := hF.norm_real_le x
    _ ≤ R / Real.exp (Real.pi * β * Real.sinh x) :=
        div_le_div_of_nonneg_left hR.le (Real.exp_pos _) hden
    _ = R * Real.exp (-Real.pi * β * Real.sinh x) := by
        rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring

private lemma norm_real_le_mul_exp_neg_sinh_left {F : ℂ → ℂ} {L R α β d : ℝ}
    (hF : Approximation.HasDEStripDecay F L R α β d) (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β)
    (y : ℝ) :
    ‖F ((-y : ℝ) : ℂ)‖ ≤ R * Real.exp (-Real.pi * α * Real.sinh y) := by
  have h1a : Real.exp (Real.pi * α * Real.sinh y) ≤
      (1 + Real.exp (-Real.pi * Real.sinh (-y))) ^ α := by
    rw [Real.sinh_neg, show -Real.pi * -Real.sinh y = Real.pi * Real.sinh y by ring]
    calc Real.exp (Real.pi * α * Real.sinh y)
        = (Real.exp (Real.pi * Real.sinh y)) ^ α := by rw [← Real.exp_mul]; ring_nf
      _ ≤ (1 + Real.exp (Real.pi * Real.sinh y)) ^ α :=
          Real.rpow_le_rpow (Real.exp_pos _).le (by linarith) hα.le
  have h2b : 1 ≤ (1 + Real.exp (Real.pi * Real.sinh (-y))) ^ β :=
    Real.one_le_rpow (by linarith [Real.exp_pos (Real.pi * Real.sinh (-y))]) hβ.le
  have hden : Real.exp (Real.pi * α * Real.sinh y) ≤
      (1 + Real.exp (-Real.pi * Real.sinh (-y))) ^ α *
        (1 + Real.exp (Real.pi * Real.sinh (-y))) ^ β :=
    (le_mul_of_one_le_right (Real.exp_pos _).le h2b).trans
      (mul_le_mul_of_nonneg_right h1a (by positivity))
  calc ‖F ((-y : ℝ) : ℂ)‖
      ≤ R / ((1 + Real.exp (-Real.pi * Real.sinh (-y))) ^ α *
          (1 + Real.exp (Real.pi * Real.sinh (-y))) ^ β) := hF.norm_real_le (-y)
    _ ≤ R / Real.exp (Real.pi * α * Real.sinh y) :=
        div_le_div_of_nonneg_left hR.le (Real.exp_pos _) hden
    _ = R * Real.exp (-Real.pi * α * Real.sinh y) := by
        rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring

private lemma summable_exp_neg_mul_sinh_tail {A h : ℝ} (hA : 0 < A) (hh : 0 < h) (M : ℕ) :
    Summable (fun j : ℕ ↦ Real.exp (-A * Real.sinh (((M : ℝ) + 1 + j) * h))) := by
  have hlt : Real.exp (-A * h) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun j ↦ ?_)
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left
      (Real.exp (-A * ((M : ℝ) + 1) * h)))
  have hu_nn : 0 ≤ ((M : ℝ) + 1 + j) * h := by positivity
  have hle : (((M : ℝ) + 1 + j) * h) ≤ Real.sinh (((M : ℝ) + 1 + j) * h) :=
    Real.self_le_sinh_iff.mpr hu_nn
  calc Real.exp (-A * Real.sinh (((M : ℝ) + 1 + j) * h))
      ≤ Real.exp (-A * (((M : ℝ) + 1 + j) * h)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr hA.le))
    _ = Real.exp (-A * ((M : ℝ) + 1) * h) * (Real.exp (-A * h)) ^ j := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring

private lemma norm_posTail_le_exp {F : ℂ → ℂ} {L R α β d h : ℝ}
    (hF : Approximation.HasDEStripDecay F L R α β d)
    (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (N j : ℕ) :
    ‖F ((((N : ℤ) + 1 + j : ℤ) * h : ℝ) : ℂ)‖ ≤
      R * Real.exp (-(Real.pi * β) * Real.sinh (((N : ℝ) + 1 + j) * h)) := by
  have hcast : ((((N : ℤ) + 1 + j : ℤ) : ℝ) * h) = ((N : ℝ) + 1 + j) * h := by push_cast; ring
  have hle := norm_real_le_mul_exp_neg_sinh_right hF hR hα hβ (((N : ℝ) + 1 + j) * h)
  rw [← hcast] at hle
  rw [show -Real.pi * β * Real.sinh ((((N : ℤ) + 1 + j : ℤ) : ℝ) * h) =
    -(Real.pi * β) * Real.sinh (((N : ℝ) + 1 + j) * h) by rw [hcast]; ring] at hle
  exact hle

private lemma norm_negTail_le_exp {F : ℂ → ℂ} {L R α β d h : ℝ}
    (hF : Approximation.HasDEStripDecay F L R α β d)
    (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (M j : ℕ) :
    ‖F (((-((M : ℤ) + 1 + j) : ℤ) * h : ℝ) : ℂ)‖ ≤
      R * Real.exp (-(Real.pi * α) * Real.sinh (((M : ℝ) + 1 + j) * h)) := by
  have hcast : (((-((M : ℤ) + 1 + j) : ℤ) : ℝ) * h) = -(((M : ℝ) + 1 + j) * h) := by
    push_cast; ring
  have hle := norm_real_le_mul_exp_neg_sinh_left hF hR hα hβ (((M : ℝ) + 1 + j) * h)
  rw [← hcast] at hle
  rw [show -Real.pi * α * Real.sinh (((M : ℝ) + 1 + j) * h) =
    -(Real.pi * α) * Real.sinh (((M : ℝ) + 1 + j) * h) by ring] at hle
  exact hle

/-- Summability of the right-tail node norms $j \mapsto \lVert F((N + 1 + j) h)\rVert$ under
double-exponential strip decay. -/
theorem summable_norm_posTail_of_hasDEStripDecay {F : ℂ → ℂ} {L R α β d : ℝ}
    (hF : Approximation.HasDEStripDecay F L R α β d)
    (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) {h : ℝ} (hh : 0 < h) (N : ℕ) :
    Summable (fun j : ℕ ↦ ‖F ((((N : ℤ) + 1 + j : ℤ) * h : ℝ) : ℂ)‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun j ↦ norm_posTail_le_exp hF hR hα hβ N j)
    ((summable_exp_neg_mul_sinh_tail (mul_pos Real.pi_pos hβ) hh N).mul_left R)

/-- Summability of the left-tail node norms $j \mapsto \lVert F(-(M + 1 + j) h)\rVert$ under
double-exponential strip decay. -/
theorem summable_norm_negTail_of_hasDEStripDecay {F : ℂ → ℂ} {L R α β d : ℝ}
    (hF : Approximation.HasDEStripDecay F L R α β d)
    (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) {h : ℝ} (hh : 0 < h) (M : ℕ) :
    Summable (fun j : ℕ ↦ ‖F (((-((M : ℤ) + 1 + j) : ℤ) * h : ℝ) : ℂ)‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun j ↦ norm_negTail_le_exp hF hR hα hβ M j)
    ((summable_exp_neg_mul_sinh_tail (mul_pos Real.pi_pos hα) hh M).mul_left R)

private lemma sum_Icc_int_eq_range {γ : Type*} [AddCommMonoid γ] (f : ℤ → γ) (M N : ℕ) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), f k =
      (∑ j ∈ Finset.range (N + 1), f j) + ∑ j ∈ Finset.range M, f (-((j : ℤ) + 1)) := by
  have hpart : Finset.Icc (-(M : ℤ)) (N : ℤ) =
      Finset.Icc 0 (N : ℤ) ∪ Finset.Icc (-(M : ℤ)) (-1) := by ext k; simp; omega
  have hdisj : Disjoint (Finset.Icc 0 (N : ℤ)) (Finset.Icc (-(M : ℤ)) (-1)) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  have hpos : Finset.Icc (0 : ℤ) (N : ℤ) = (Finset.range (N + 1)).image (fun j : ℕ ↦ (j : ℤ)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun _ ↦ ⟨k.toNat, by omega, by omega⟩, fun ⟨j, _, hjk⟩ ↦ by omega⟩
  have hneg : Finset.Icc (-(M : ℤ)) (-1) =
      (Finset.range M).image (fun j : ℕ ↦ -((j : ℤ) + 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun _ ↦ ⟨(-k - 1).toNat, by omega, by omega⟩, fun ⟨j, _, hjk⟩ ↦ by omega⟩
  rw [hpart, Finset.sum_union hdisj, hpos, hneg,
    Finset.sum_image (fun a _ b _ hab ↦ by omega),
    Finset.sum_image (fun a _ b _ hab ↦ by omega)]

/-- Splitting of the truncation remainder `deSincInf F h x - deSincTrunc F h M N x` into
left and right infinite tail series. -/
theorem deSincInf_sub_deSincTrunc_eq {F : ℂ → ℂ} {L R α β d : ℝ}
    (hF : Approximation.HasDEStripDecay F L R α β d)
    (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) {h : ℝ} (hh : 0 < h) (M N : ℕ) (x : ℝ) :
    Approximation.deSincInf F h x - deSincTrunc F h M N x =
      (∑' j : ℕ, F (((-((M : ℤ) + 1 + j) : ℤ) * h : ℝ) : ℂ) *
          (Approximation.normSinc ((x - (-((M : ℤ) + 1 + j) : ℤ) * h) / h) : ℂ)) +
        (∑' j : ℕ, F ((((N : ℤ) + 1 + j : ℤ) * h : ℝ) : ℂ) *
          (Approximation.normSinc ((x - ((N : ℤ) + 1 + j : ℤ) * h) / h) : ℂ)) := by
  let a : ℤ → ℂ := fun k ↦ F ((k * h : ℝ) : ℂ) * (Approximation.normSinc ((x - k * h) / h) : ℂ)
  have ha_sum : Summable a := hF.summable_deSincInf hR hα hβ hh x
  have hnat_sum : Summable (fun j : ℕ ↦ a j) := ha_sum.comp_injective Nat.cast_injective
  have hneg_sum : Summable (fun j : ℕ ↦ a (-((j : ℤ) + 1))) :=
    ha_sum.comp_injective fun i j hij ↦ by omega
  change Approximation.deSincInf F h x - deSincTrunc F h M N x =
    (∑' j : ℕ, a (-((M : ℤ) + 1 + j))) + (∑' j : ℕ, a ((N : ℤ) + 1 + j))
  rw [Approximation.deSincInf_def, deSincTrunc_def]
  change (∑' k : ℤ, a k) - ∑ k ∈ Finset.Icc (-(M : ℤ)) (N : ℤ), a k = _
  rw [tsum_of_nat_of_neg_add_one hnat_sum hneg_sum, sum_Icc_int_eq_range a M N,
    ← hnat_sum.sum_add_tsum_nat_add (N + 1), ← hneg_sum.sum_add_tsum_nat_add M,
    show (fun j : ℕ ↦ a (↑(j + (N + 1)))) = fun j : ℕ ↦ a ((N : ℤ) + 1 + j) from
      funext fun j ↦ congrArg a (by push_cast; ring),
    show (fun j : ℕ ↦ a (-(↑(j + M) + 1))) = fun j : ℕ ↦ a (-((M : ℤ) + 1 + j)) from
      funext fun j ↦ congrArg a (by push_cast; ring)]
  ring

/-- Pointwise bound on the truncation remainder `deSincInf F h x - deSincTrunc F h M N x` by the
left and right tail sums of node norms $\lVert F(k h) \rVert$. -/
theorem norm_deSincInf_sub_deSincTrunc_le_tails {F : ℂ → ℂ} {L R α β d : ℝ}
    (hF : Approximation.HasDEStripDecay F L R α β d)
    (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) {h : ℝ} (hh : 0 < h) (M N : ℕ) (x : ℝ) :
    ‖Approximation.deSincInf F h x - deSincTrunc F h M N x‖ ≤
      (∑' j : ℕ, ‖F (((-((M : ℤ) + 1 + j) : ℤ) * h : ℝ) : ℂ)‖) +
        (∑' j : ℕ, ‖F ((((N : ℤ) + 1 + j : ℤ) * h : ℝ) : ℂ)‖) := by
  let a : ℤ → ℂ := fun k ↦ F ((k * h : ℝ) : ℂ) * (Approximation.normSinc ((x - k * h) / h) : ℂ)
  have hnorm_a_le : ∀ k : ℤ, ‖a k‖ ≤ ‖F ((k * h : ℝ) : ℂ)‖ := fun k ↦ by
    dsimp [a]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (Approximation.abs_normSinc_le_one _)
  have hneg_tail_norm_sum : Summable (fun j : ℕ ↦ ‖a (-((M : ℤ) + 1 + j))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ hnorm_a_le _)
      (summable_norm_negTail_of_hasDEStripDecay hF hR hα hβ hh M)
  have hpos_tail_norm_sum : Summable (fun j : ℕ ↦ ‖a ((N : ℤ) + 1 + j)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ hnorm_a_le _)
      (summable_norm_posTail_of_hasDEStripDecay hF hR hα hβ hh N)
  have hneg_le : ‖∑' j : ℕ, a (-((M : ℤ) + 1 + j))‖ ≤
      ∑' j : ℕ, ‖F (((-((M : ℤ) + 1 + j) : ℤ) * h : ℝ) : ℂ)‖ :=
    (norm_tsum_le_tsum_norm hneg_tail_norm_sum).trans
      (hneg_tail_norm_sum.tsum_le_tsum (fun j ↦ hnorm_a_le _)
        (summable_norm_negTail_of_hasDEStripDecay hF hR hα hβ hh M))
  have hpos_le : ‖∑' j : ℕ, a ((N : ℤ) + 1 + j)‖ ≤
      ∑' j : ℕ, ‖F ((((N : ℤ) + 1 + j : ℤ) * h : ℝ) : ℂ)‖ :=
    (norm_tsum_le_tsum_norm hpos_tail_norm_sum).trans
      (hpos_tail_norm_sum.tsum_le_tsum (fun j ↦ hnorm_a_le _)
        (summable_norm_posTail_of_hasDEStripDecay hF hR hα hβ hh N))
  calc ‖Approximation.deSincInf F h x - deSincTrunc F h M N x‖
      = ‖(∑' j : ℕ, a (-((M : ℤ) + 1 + j))) + (∑' j : ℕ, a ((N : ℤ) + 1 + j))‖ :=
          congrArg norm (deSincInf_sub_deSincTrunc_eq hF hR hα hβ hh M N x)
    _ ≤ ‖∑' j : ℕ, a (-((M : ℤ) + 1 + j))‖ + ‖∑' j : ℕ, a ((N : ℤ) + 1 + j)‖ :=
        norm_add_le _ _
    _ ≤ (∑' j : ℕ, ‖F (((-((M : ℤ) + 1 + j) : ℤ) * h : ℝ) : ℂ)‖) +
          (∑' j : ℕ, ‖F ((((N : ℤ) + 1 + j : ℤ) * h : ℝ) : ℂ)‖) :=
        add_le_add hneg_le hpos_le

/-- Decomposition of the finite DE-Sinc error into the infinite discretization error plus the
left and right tail sums of node norms $\lVert F(k h) \rVert$. -/
theorem norm_sub_deSincTrunc_le_add_tails {F : ℂ → ℂ} {L R α β d : ℝ}
    (hF : Approximation.HasDEStripDecay F L R α β d)
    (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) {h : ℝ} (hh : 0 < h) (M N : ℕ) (x : ℝ) :
    ‖F (x : ℂ) - deSincTrunc F h M N x‖ ≤
      ‖F (x : ℂ) - Approximation.deSincInf F h x‖ +
        ((∑' j : ℕ, ‖F (((-((M : ℤ) + 1 + j) : ℤ) * h : ℝ) : ℂ)‖) +
          (∑' j : ℕ, ‖F ((((N : ℤ) + 1 + j : ℤ) * h : ℝ) : ℂ)‖)) := by
  calc ‖F (x : ℂ) - deSincTrunc F h M N x‖
      = ‖(F (x : ℂ) - Approximation.deSincInf F h x) +
          (Approximation.deSincInf F h x - deSincTrunc F h M N x)‖ := by ring_nf
    _ ≤ ‖F (x : ℂ) - Approximation.deSincInf F h x‖ +
          ‖Approximation.deSincInf F h x - deSincTrunc F h M N x‖ := norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl (norm_deSincInf_sub_deSincTrunc_le_tails hF hR hα hβ hh M N x)

private lemma tsum_exp_neg_mul_sinh_le {A h : ℝ} (hA : 0 < A) (hh : 0 < h) (M : ℕ) :
    ∑' j : ℕ, Real.exp (-A * Real.sinh (((M : ℝ) + 1 + j) * h)) ≤
      (1 / (h * A * Real.cosh ((M : ℝ) * h))) * Real.exp (-A * Real.sinh ((M : ℝ) * h)) := by
  have hcosh_pos : 0 < Real.cosh ((M : ℝ) * h) := Real.cosh_pos _
  have hstep : ∀ j : ℕ,
      Real.exp (-A * Real.sinh (((M : ℝ) + 1 + j) * h)) ≤
        (Real.exp (-A * Real.sinh (((M : ℝ) + j) * h)) -
          Real.exp (-A * Real.sinh (((M : ℝ) + (j + 1)) * h))) /
          (h * A * Real.cosh ((M : ℝ) * h)) := by
    intro j
    let a : ℝ := ((M : ℝ) + j) * h
    let b : ℝ := ((M : ℝ) + (j + 1)) * h
    have hab : a ≤ b := by dsimp [a, b]; nlinarith
    have hba : b - a = h := by dsimp [a, b]; ring
    have hb_eq : b = ((M : ℝ) + 1 + j) * h := by dsimp [b]; ring
    have hpt : ∀ u ∈ Set.Icc a b,
        Real.exp (-A * Real.sinh b) ≤
          (Real.cosh u / Real.cosh ((M : ℝ) * h)) * Real.exp (-A * Real.sinh u) := by
      intro u hu
      have hexp_le : Real.exp (-A * Real.sinh b) ≤ Real.exp (-A * Real.sinh u) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sinh_le_sinh.mpr hu.2)
          (neg_nonpos.mpr hA.le))
      have hMa : (M : ℝ) * h ≤ a := by dsimp [a]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hMu : |(M : ℝ) * h| ≤ |u| := by
        rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hh.le),
          abs_of_nonneg ((mul_nonneg (Nat.cast_nonneg _) hh.le).trans (hMa.trans hu.1))]
        exact hMa.trans hu.1
      exact hexp_le.trans (le_mul_of_one_le_left (Real.exp_pos _).le
        ((one_le_div hcosh_pos).mpr (Real.cosh_le_cosh.mpr hMu)))
    have hint_le : ∫ _ in a..b, Real.exp (-A * Real.sinh b) ≤
        ∫ u in a..b, (Real.cosh u / Real.cosh ((M : ℝ) * h)) * Real.exp (-A * Real.sinh u) :=
      intervalIntegral.integral_mono_on hab (Continuous.intervalIntegrable continuous_const a b)
        (Continuous.intervalIntegrable (by fun_prop) a b) hpt
    let G : ℝ → ℝ := fun u ↦ -Real.exp (-A * Real.sinh u) / (A * Real.cosh ((M : ℝ) * h))
    have hderiv : ∀ u ∈ Set.uIcc a b, HasDerivAt G
        ((Real.cosh u / Real.cosh ((M : ℝ) * h)) * Real.exp (-A * Real.sinh u)) u := fun u _ ↦ by
      convert ((Real.hasDerivAt_sinh u).const_mul (-A)).exp.neg.div_const
        (A * Real.cosh ((M : ℝ) * h)) using 1
      field_simp [hA.ne', hcosh_pos.ne']
    have hint_eval :
        ∫ u in a..b, (Real.cosh u / Real.cosh ((M : ℝ) * h)) * Real.exp (-A * Real.sinh u) =
          G b - G a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) a b)
    rw [intervalIntegral.integral_const, smul_eq_mul, hba, hint_eval,
      show G b - G a = (Real.exp (-A * Real.sinh a) - Real.exp (-A * Real.sinh b)) /
        (A * Real.cosh ((M : ℝ) * h)) by dsimp [G]; ring] at hint_le
    rw [← hb_eq, le_div_iff₀ (mul_pos (mul_pos hh hA) hcosh_pos)]
    calc Real.exp (-A * Real.sinh b) * (h * A * Real.cosh ((M : ℝ) * h))
        = (h * Real.exp (-A * Real.sinh b)) * (A * Real.cosh ((M : ℝ) * h)) := by ring
      _ ≤ ((Real.exp (-A * Real.sinh a) - Real.exp (-A * Real.sinh b)) /
            (A * Real.cosh ((M : ℝ) * h))) * (A * Real.cosh ((M : ℝ) * h)) :=
          mul_le_mul_of_nonneg_right hint_le (mul_pos hA hcosh_pos).le
      _ = Real.exp (-A * Real.sinh a) - Real.exp (-A * Real.sinh b) := by
          field_simp [hA.ne', hcosh_pos.ne']
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ (Real.exp_pos _).le) fun K ↦ ?_
  calc ∑ j ∈ Finset.range K, Real.exp (-A * Real.sinh (((M : ℝ) + 1 + j) * h))
      ≤ ∑ j ∈ Finset.range K,
          (Real.exp (-A * Real.sinh (((M : ℝ) + j) * h)) -
            Real.exp (-A * Real.sinh (((M : ℝ) + (j + 1)) * h))) /
            (h * A * Real.cosh ((M : ℝ) * h)) := Finset.sum_le_sum fun j _ ↦ hstep j
    _ = (∑ j ∈ Finset.range K, (Real.exp (-A * Real.sinh (((M : ℝ) + j) * h)) -
            Real.exp (-A * Real.sinh (((M : ℝ) + (j + 1)) * h)))) /
          (h * A * Real.cosh ((M : ℝ) * h)) := (Finset.sum_div _ _ _).symm
    _ = (Real.exp (-A * Real.sinh ((M : ℝ) * h)) -
          Real.exp (-A * Real.sinh (((M : ℝ) + K) * h))) /
          (h * A * Real.cosh ((M : ℝ) * h)) := by
        congr 1
        simpa using Finset.sum_range_sub'
          (fun j : ℕ ↦ Real.exp (-A * Real.sinh (((M : ℝ) + j) * h))) K
    _ ≤ Real.exp (-A * Real.sinh ((M : ℝ) * h)) / (h * A * Real.cosh ((M : ℝ) * h)) := by
        gcongr; linarith [Real.exp_pos (-A * Real.sinh (((M : ℝ) + K) * h))]
    _ = (1 / (h * A * Real.cosh ((M : ℝ) * h))) * Real.exp (-A * Real.sinh ((M : ℝ) * h)) := by
        ring

/-- Explicit right-tail norm bound for `F` with double-exponential strip decay. -/
theorem tsum_norm_posTail_le {F : ℂ → ℂ} {L R α β d : ℝ}
    (hF : Approximation.HasDEStripDecay F L R α β d)
    (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) {h : ℝ} (hh : 0 < h) (N : ℕ) :
    ∑' j : ℕ, ‖F ((((N : ℤ) + 1 + j : ℤ) * h : ℝ) : ℂ)‖ ≤
      (R / (h * Real.pi * β * Real.cosh ((N : ℝ) * h))) *
        Real.exp (-Real.pi * β * Real.sinh ((N : ℝ) * h)) := by
  have hbound := (summable_norm_posTail_of_hasDEStripDecay hF hR hα hβ hh N).tsum_le_tsum
    (fun j ↦ norm_posTail_le_exp hF hR hα hβ N j)
    ((summable_exp_neg_mul_sinh_tail (mul_pos Real.pi_pos hβ) hh N).mul_left R)
  rw [tsum_mul_left] at hbound
  have hint := mul_le_mul_of_nonneg_left
    (tsum_exp_neg_mul_sinh_le (mul_pos Real.pi_pos hβ) hh N) hR.le
  rw [show -(Real.pi * β) * Real.sinh ((N : ℝ) * h) =
    -Real.pi * β * Real.sinh ((N : ℝ) * h) by ring] at hint
  refine hbound.trans (hint.trans_eq ?_)
  ring

/-- Explicit left-tail norm bound for `F` with double-exponential strip decay. -/
theorem tsum_norm_negTail_le {F : ℂ → ℂ} {L R α β d : ℝ}
    (hF : Approximation.HasDEStripDecay F L R α β d)
    (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) {h : ℝ} (hh : 0 < h) (M : ℕ) :
    ∑' j : ℕ, ‖F (((-((M : ℤ) + 1 + j) : ℤ) * h : ℝ) : ℂ)‖ ≤
      (R / (h * Real.pi * α * Real.cosh ((M : ℝ) * h))) *
        Real.exp (-Real.pi * α * Real.sinh ((M : ℝ) * h)) := by
  have hbound := (summable_norm_negTail_of_hasDEStripDecay hF hR hα hβ hh M).tsum_le_tsum
    (fun j ↦ norm_negTail_le_exp hF hR hα hβ M j)
    ((summable_exp_neg_mul_sinh_tail (mul_pos Real.pi_pos hα) hh M).mul_left R)
  rw [tsum_mul_left] at hbound
  have hint := mul_le_mul_of_nonneg_left
    (tsum_exp_neg_mul_sinh_le (mul_pos Real.pi_pos hα) hh M) hR.le
  rw [show -(Real.pi * α) * Real.sinh ((M : ℝ) * h) =
    -Real.pi * α * Real.sinh ((M : ℝ) * h) by ring] at hint
  refine hbound.trans (hint.trans_eq ?_)
  ring

/-- General left truncation number
$\lceil h^{-1}\,\mathrm{arsinh}((\min\{\alpha,\beta\}/\alpha) Q) \rceil$. -/
noncomputable def genLeftTrunc (α β h Q : ℝ) : ℕ :=
  Nat.ceil ((1 / h) * Real.arsinh ((min α β / α) * Q))

/-- Defining formula for `Papers.arxiv_2303_08334.genLeftTrunc`. -/
theorem genLeftTrunc_def (α β h Q : ℝ) :
    genLeftTrunc α β h Q = Nat.ceil ((1 / h) * Real.arsinh ((min α β / α) * Q)) :=
  rfl

/-- General right truncation number
$\lceil h^{-1}\,\mathrm{arsinh}((\min\{\alpha,\beta\}/\beta) Q) \rceil$. -/
noncomputable def genRightTrunc (α β h Q : ℝ) : ℕ :=
  Nat.ceil ((1 / h) * Real.arsinh ((min α β / β) * Q))

/-- Defining formula for `Papers.arxiv_2303_08334.genRightTrunc`. -/
theorem genRightTrunc_def (α β h Q : ℝ) :
    genRightTrunc α β h Q = Nat.ceil ((1 / h) * Real.arsinh ((min α β / β) * Q)) :=
  rfl

private lemma single_tail_le_of_arsinh_ceil {R μ γ h Q : ℝ} {K : ℕ}
    (hR : 0 < R) (hμ : 0 < μ) (hγ : 0 < γ) (hμγ : μ ≤ γ) (hh : 0 < h) (hQ : 0 < Q)
    (hK : (1 / h) * Real.arsinh ((μ / γ) * Q) ≤ (K : ℝ)) :
    (R / (h * Real.pi * γ * Real.cosh ((K : ℝ) * h))) *
        Real.exp (-Real.pi * γ * Real.sinh ((K : ℝ) * h)) ≤
      (R / (Real.pi * μ * h * Real.sqrt (1 + Q ^ 2))) * Real.exp (-Real.pi * μ * Q) := by
  set y : ℝ := (μ / γ) * Q
  have hy_pos : 0 < y := mul_pos (div_pos hμ hγ) hQ
  have hars_pos : 0 < Real.arsinh y := Real.arsinh_pos_iff.mpr hy_pos
  have hKh_ge : Real.arsinh y ≤ (K : ℝ) * h := by
    have hmul := mul_le_mul_of_nonneg_right hK hh.le
    rwa [one_div, mul_comm h⁻¹ _, mul_assoc, inv_mul_cancel₀ hh.ne', mul_one] at hmul
  have hsinh_ge : y ≤ Real.sinh ((K : ℝ) * h) := by
    simpa [Real.sinh_arsinh] using Real.sinh_le_sinh.mpr hKh_ge
  have hexp_le : Real.exp (-Real.pi * γ * Real.sinh ((K : ℝ) * h)) ≤
      Real.exp (-Real.pi * μ * Q) := by
    apply Real.exp_le_exp.mpr
    have hmul : μ * Q ≤ γ * Real.sinh ((K : ℝ) * h) := by
      have hm := mul_le_mul_of_nonneg_left hsinh_ge hγ.le
      rwa [(show γ * y = μ * Q by dsimp [y]; field_simp [hγ.ne'])] at hm
    have hpi_mul := mul_le_mul_of_nonneg_left hmul Real.pi_pos.le
    linarith
  have hcosh_ge : Real.sqrt (1 + y ^ 2) ≤ Real.cosh ((K : ℝ) * h) := by
    have hle : |Real.arsinh y| ≤ |(K : ℝ) * h| := by
      rw [abs_of_pos hars_pos, abs_of_pos (hars_pos.trans_le hKh_ge)]; exact hKh_ge
    simpa [Real.cosh_arsinh] using Real.cosh_le_cosh.mpr hle
  have hsqrt_ge : μ * Real.sqrt (1 + Q ^ 2) ≤ γ * Real.sqrt (1 + y ^ 2) := by
    have hsq : γ ^ 2 * (1 + y ^ 2) = γ ^ 2 + μ ^ 2 * Q ^ 2 := by dsimp [y]; field_simp [hγ.ne']
    have h1 : μ ^ 2 * (1 + Q ^ 2) ≤ γ ^ 2 * (1 + y ^ 2) := by
      rw [hsq]; nlinarith [sq_le_sq' (by linarith) hμγ]
    rw [← Real.sqrt_sq hμ.le, ← Real.sqrt_mul (sq_nonneg μ), ← Real.sqrt_sq hγ.le,
      ← Real.sqrt_mul (sq_nonneg γ)]
    exact Real.sqrt_le_sqrt h1
  have hden_ge : Real.pi * μ * h * Real.sqrt (1 + Q ^ 2) ≤
      h * Real.pi * γ * Real.cosh ((K : ℝ) * h) := by
    have hm := mul_le_mul_of_nonneg_left
      (hsqrt_ge.trans (mul_le_mul_of_nonneg_left hcosh_ge hγ.le)) (mul_pos Real.pi_pos hh).le
    linarith
  exact mul_le_mul (div_le_div_of_nonneg_left hR.le (by positivity) hden_ge) hexp_le
    (Real.exp_pos _).le (by positivity)

/-- Combined left and right DE-Sinc truncation tail bound for the general $\mathrm{arsinh}$-ceiling
truncation numbers `genLeftTrunc` and `genRightTrunc`. -/
theorem norm_truncTail_le_of_arsinh_ceil {F : ℂ → ℂ} {L R α β d h Q : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β)
    (hF : Approximation.HasDEStripDecay F L R α β d) (hh : 0 < h) (hQ : 0 < Q) :
    (∑' j : ℕ, ‖F (((-((genLeftTrunc α β h Q : ℤ) + 1 + j) : ℤ) * h : ℝ) : ℂ)‖) +
        (∑' j : ℕ, ‖F ((((genRightTrunc α β h Q : ℤ) + 1 + j : ℤ) * h : ℝ) : ℂ)‖) ≤
      (2 * R / (Real.pi * min α β * h * Real.sqrt (1 + Q ^ 2))) *
        Real.exp (-Real.pi * min α β * Q) := by
  have hμ : 0 < min α β := lt_min hα hβ
  have hL_tail := (tsum_norm_negTail_le hF hR hα hβ hh (genLeftTrunc α β h Q)).trans
    (single_tail_le_of_arsinh_ceil hR hμ hα (min_le_left α β) hh hQ
      (by simpa [genLeftTrunc_def] using
        Nat.le_ceil ((1 / h) * Real.arsinh ((min α β / α) * Q))))
  have hR_tail := (tsum_norm_posTail_le hF hR hα hβ hh (genRightTrunc α β h Q)).trans
    (single_tail_le_of_arsinh_ceil hR hμ hβ (min_le_right α β) hh hQ
      (by simpa [genRightTrunc_def] using
        Nat.le_ceil ((1 / h) * Real.arsinh ((min α β / β) * Q))))
  refine (add_le_add hL_tail hR_tail).trans_eq ?_
  ring

/-! ### 2. Selection Formulas and Error Constants -/

/-- Standard DE-Sinc mesh size formula $h = \log(2 d n / \mu) / n$. -/
noncomputable def stdMeshSize (μ d : ℝ) (n : ℕ) : ℝ :=
  Real.log (2 * d * n / μ) / n

/-- Defining formula for `Papers.arxiv_2303_08334.stdMeshSize`. -/
theorem stdMeshSize_def (μ d : ℝ) (n : ℕ) :
    stdMeshSize μ d n = Real.log (2 * d * n / μ) / n :=
  rfl

/-- Strict positivity of `stdMeshSize μ d n` when $0 < \mu$, $0 < d$, and
$\mu e / (2 d) \le n$. -/
theorem stdMeshSize_pos {μ d : ℝ} {n : ℕ} (hμ : 0 < μ) (hd : 0 < d)
    (hn : μ * Real.exp 1 / (2 * d) ≤ n) :
    0 < stdMeshSize μ d n := by
  have hn_pos_real : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hexp_le : Real.exp 1 ≤ 2 * d * n / μ := by
    rw [le_div_iff₀ hμ]
    calc Real.exp 1 * μ = (μ * Real.exp 1 / (2 * d)) * (2 * d) := by field_simp [hd.ne']
      _ ≤ n * (2 * d) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = 2 * d * n := by ring
  have hlog_ge : 1 ≤ Real.log (2 * d * n / μ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp_le
  rw [stdMeshSize_def]
  exact div_pos (lt_of_lt_of_le zero_lt_one hlog_ge) hn_pos_real

/-- Standard DE-Sinc left truncation number $M$. -/
noncomputable def stdLeftTrunc (α β d : ℝ) (n : ℕ) : ℕ :=
  if α ≤ β then n else n - Int.toNat ⌊(1 / stdMeshSize (min α β) d n) * Real.log (α / β)⌋

/-- Defining formula for `Papers.arxiv_2303_08334.stdLeftTrunc`. -/
theorem stdLeftTrunc_def (α β d : ℝ) (n : ℕ) :
    stdLeftTrunc α β d n =
      if α ≤ β then n else n - Int.toNat ⌊(1 / stdMeshSize (min α β) d n) * Real.log (α / β)⌋ :=
  rfl

/-- Standard DE-Sinc right truncation number $N$. -/
noncomputable def stdRightTrunc (α β d : ℝ) (n : ℕ) : ℕ :=
  if α ≤ β then n - Int.toNat ⌊(1 / stdMeshSize (min α β) d n) * Real.log (β / α)⌋ else n

/-- Defining formula for `Papers.arxiv_2303_08334.stdRightTrunc`. -/
theorem stdRightTrunc_def (α β d : ℝ) (n : ℕ) :
    stdRightTrunc α β d n =
      if α ≤ β then n - Int.toNat ⌊(1 / stdMeshSize (min α β) d n) * Real.log (β / α)⌋ else n :=
  rfl

/-- When $\alpha = \beta$, `stdLeftTrunc α β d n` simplifies to $n$. -/
theorem stdLeftTrunc_eq_of_eq {α β d : ℝ} {n : ℕ} (hαβ : α = β) :
    stdLeftTrunc α β d n = n := by
  rw [stdLeftTrunc_def, ite_eq_left_iff.mpr fun h ↦ absurd hαβ.le h]

/-- When $\alpha = \beta$, `stdRightTrunc α β d n` simplifies to $n$. -/
theorem stdRightTrunc_eq_of_eq {α β d : ℝ} {n : ℕ} (hαβ : α = β) :
    stdRightTrunc α β d n = n := by
  subst hαβ
  rw [stdRightTrunc_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  simp

private lemma stdTrunc_floor_bounds {μ ν d : ℝ} {n : ℕ}
    (hμ : 0 < μ) (hμν : μ ≤ ν) (hd : 0 < d) (hn : ν * Real.exp 1 / (2 * d) ≤ n) :
    0 ≤ ⌊(1 / stdMeshSize μ d n) * Real.log (ν / μ)⌋ ∧
      ⌊(1 / stdMeshSize μ d n) * Real.log (ν / μ)⌋ < (n : ℤ) := by
  have hμn : μ * Real.exp 1 / (2 * d) ≤ n :=
    le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hμν (Real.exp_pos 1).le)
      (by positivity)) hn
  have h_pos : 0 < stdMeshSize μ d n := stdMeshSize_pos hμ hd hμn
  have hn_pos_real : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hμn
  have hlog_nn : 0 ≤ Real.log (ν / μ) := Real.log_nonneg ((one_le_div hμ).mpr hμν)
  have hval_nn : 0 ≤ (1 / stdMeshSize μ d n) * Real.log (ν / μ) :=
    mul_nonneg (one_div_nonneg.mpr h_pos.le) hlog_nn
  have hratio_lt : ν / μ < 2 * d * n / μ := by
    have hexp_le : (ν / μ) * Real.exp 1 ≤ 2 * d * n / μ := by
      rw [le_div_iff₀ hμ]
      calc (ν / μ * Real.exp 1) * μ = (ν * Real.exp 1 / (2 * d)) * (2 * d) := by
            field_simp [hμ.ne', hd.ne']
        _ ≤ n * (2 * d) := mul_le_mul_of_nonneg_right hn (by positivity)
        _ = 2 * d * n := by ring
    have hexp_gt_one : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    exact (lt_mul_of_one_lt_right (div_pos (hμ.trans_le hμν) hμ) hexp_gt_one).trans_le hexp_le
  have hlog_lt : Real.log (ν / μ) < Real.log (2 * d * n / μ) :=
    Real.log_lt_log (div_pos (hμ.trans_le hμν) hμ) hratio_lt
  have hlog_den_pos : 0 < Real.log (2 * d * n / μ) := by
    have h1 : stdMeshSize μ d n * n = Real.log (2 * d * n / μ) := by
      rw [stdMeshSize_def, div_mul_cancel₀ _ hn_pos_real.ne']
    rw [← h1]
    exact mul_pos h_pos hn_pos_real
  have hval_lt : (1 / stdMeshSize μ d n) * Real.log (ν / μ) < n := by
    rw [stdMeshSize_def, one_div, inv_div, div_mul_eq_mul_div, div_lt_iff₀ hlog_den_pos,
      mul_comm (n : ℝ) (Real.log (ν / μ))]
    exact (mul_lt_mul_of_pos_right hlog_lt hn_pos_real).trans_eq (mul_comm _ _)
  refine ⟨Int.floor_nonneg.mpr hval_nn, ?_⟩
  rw [← Int.cast_lt (R := ℝ)]
  exact (Int.floor_le _).trans_lt hval_lt

/-- Integer-cast identity for `stdLeftTrunc`: under $\max\{\alpha,\beta\} e / (2 d) \le n$ with
$\alpha, \beta, d > 0$, truncated natural-number subtraction agrees with integer subtraction. -/
theorem stdLeftTrunc_intCast {α β d : ℝ} {n : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d) (hn : max α β * Real.exp 1 / (2 * d) ≤ n) :
    (stdLeftTrunc α β d n : ℤ) =
      if α ≤ β then (n : ℤ)
      else (n : ℤ) - ⌊(1 / stdMeshSize (min α β) d n) * Real.log (α / β)⌋ := by
  have hb := stdTrunc_floor_bounds (lt_min hα hβ) min_le_max hd hn
  rw [stdLeftTrunc_def]
  split_ifs with hle
  · rfl
  · have hlt : β < α := lt_of_not_ge hle
    rw [max_eq_left hlt.le, min_eq_right hlt.le] at hb
    have hsub : Int.toNat ⌊(1 / stdMeshSize (min α β) d n) * Real.log (α / β)⌋ ≤ n := by
      rw [min_eq_right hlt.le]
      omega
    rw [Int.ofNat_sub hsub, min_eq_right hlt.le, Int.toNat_of_nonneg hb.1]

/-- Integer-cast identity for `stdRightTrunc`: under $\max\{\alpha,\beta\} e / (2 d) \le n$ with
$\alpha, \beta, d > 0$, truncated natural-number subtraction agrees with integer subtraction. -/
theorem stdRightTrunc_intCast {α β d : ℝ} {n : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d) (hn : max α β * Real.exp 1 / (2 * d) ≤ n) :
    (stdRightTrunc α β d n : ℤ) =
      if α ≤ β then (n : ℤ) - ⌊(1 / stdMeshSize (min α β) d n) * Real.log (β / α)⌋
      else (n : ℤ) := by
  have hb := stdTrunc_floor_bounds (lt_min hα hβ) min_le_max hd hn
  rw [stdRightTrunc_def]
  split_ifs with hle
  · rw [max_eq_right hle, min_eq_left hle] at hb
    have hsub : Int.toNat ⌊(1 / stdMeshSize (min α β) d n) * Real.log (β / α)⌋ ≤ n := by
      rw [min_eq_left hle]
      omega
    rw [Int.ofNat_sub hsub, min_eq_left hle, Int.toNat_of_nonneg hb.1]
  · rfl

/-- Constant $C$ in the standard DE-Sinc error bound. -/
noncomputable def existConst (L R α β d : ℝ) : ℝ :=
  (2 / (Real.pi * d)) *
    ((2 * L) /
        (Real.pi * min α β * (1 - Real.exp (-Real.pi * min α β * Real.exp 1)) *
          Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) * Real.cos d) +
      R * Real.exp (Real.pi * max α β / 2))

/-- Defining formula for `Papers.arxiv_2303_08334.existConst`. -/
theorem existConst_def (L R α β d : ℝ) :
    existConst L R α β d =
      (2 / (Real.pi * d)) *
        ((2 * L) /
            (Real.pi * min α β * (1 - Real.exp (-Real.pi * min α β * Real.exp 1)) *
              Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) * Real.cos d) +
          R * Real.exp (Real.pi * max α β / 2)) :=
  rfl

/-- First improved DE-Sinc mesh size formula $h = \mathrm{arsinh}(q(d n / \mu)) / n$. -/
noncomputable def improvedMeshSize1 (μ d : ℝ) (n : ℕ) : ℝ :=
  Real.arsinh (Real.arsinhRatio (d * n / μ)) / n

/-- Defining formula for `Papers.arxiv_2303_08334.improvedMeshSize1`. -/
theorem improvedMeshSize1_def (μ d : ℝ) (n : ℕ) :
    improvedMeshSize1 μ d n = Real.arsinh (Real.arsinhRatio (d * n / μ)) / n :=
  rfl

/-- Strict positivity of `improvedMeshSize1 μ d n` for $0 < \mu$, $0 < d$, and $0 < n$. -/
theorem improvedMeshSize1_pos {μ d : ℝ} {n : ℕ} (hμ : 0 < μ) (hd : 0 < d) (hn : 0 < n) :
    0 < improvedMeshSize1 μ d n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq : 1 < Real.arsinhRatio (d * n / μ) :=
    Real.one_lt_arsinhRatio_of_pos (div_pos (mul_pos hd hn_pos) hμ)
  rw [improvedMeshSize1_def]
  exact div_pos (Real.arsinh_pos_iff.mpr (zero_lt_one.trans hq)) hn_pos

/-- First improved DE-Sinc left truncation number $M$. -/
noncomputable def improvedLeftTrunc1 (α β d : ℝ) (n : ℕ) : ℕ :=
  if α ≤ β then n
  else Nat.ceil ((1 / improvedMeshSize1 (min α β) d n) *
    Real.arsinh ((β / α) * Real.arsinhRatio (d * n / min α β)))

/-- Defining formula for `Papers.arxiv_2303_08334.improvedLeftTrunc1`. -/
theorem improvedLeftTrunc1_def (α β d : ℝ) (n : ℕ) :
    improvedLeftTrunc1 α β d n =
      if α ≤ β then n
      else Nat.ceil ((1 / improvedMeshSize1 (min α β) d n) *
        Real.arsinh ((β / α) * Real.arsinhRatio (d * n / min α β))) :=
  rfl

/-- First improved DE-Sinc right truncation number $N$. -/
noncomputable def improvedRightTrunc1 (α β d : ℝ) (n : ℕ) : ℕ :=
  if α ≤ β then
    Nat.ceil ((1 / improvedMeshSize1 (min α β) d n) *
      Real.arsinh ((α / β) * Real.arsinhRatio (d * n / min α β)))
  else n

/-- Defining formula for `Papers.arxiv_2303_08334.improvedRightTrunc1`. -/
theorem improvedRightTrunc1_def (α β d : ℝ) (n : ℕ) :
    improvedRightTrunc1 α β d n =
      if α ≤ β then
        Nat.ceil ((1 / improvedMeshSize1 (min α β) d n) *
          Real.arsinh ((α / β) * Real.arsinhRatio (d * n / min α β)))
      else n :=
  rfl

private lemma ceil_div_arsinhRatio_eq {γ d : ℝ} {n : ℕ}
    (hγ : 0 < γ) (hn : 0 < n) (hh : 0 < improvedMeshSize1 γ d n) :
    Nat.ceil ((1 / improvedMeshSize1 γ d n) *
      Real.arsinh ((γ / γ) * Real.arsinhRatio (d * n / γ))) = n := by
  rw [div_self hγ.ne', one_mul]
  rw [improvedMeshSize1_def] at hh ⊢
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hars_ne : Real.arsinh (Real.arsinhRatio (d * n / γ)) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hh
    exact lt_irrefl 0 hh
  have heq : (1 / (Real.arsinh (Real.arsinhRatio (d * n / γ)) / n)) *
      Real.arsinh (Real.arsinhRatio (d * n / γ)) = (n : ℝ) := by
    field_simp [hars_ne, hn_pos.ne']
  rw [heq, Nat.ceil_natCast]

/-- Equivalence between `improvedLeftTrunc1` and the general $\mathrm{arsinh}$-ceiling formula
`genLeftTrunc` at `improvedMeshSize1` and `Real.arsinhRatio (d * n / min α β)`. -/
theorem improvedLeftTrunc1_eq_genLeftTrunc {α β d : ℝ} {n : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d) (hn : 0 < n) :
    improvedLeftTrunc1 α β d n =
      genLeftTrunc α β (improvedMeshSize1 (min α β) d n)
        (Real.arsinhRatio (d * n / min α β)) := by
  have hh : 0 < improvedMeshSize1 (min α β) d n := improvedMeshSize1_pos (lt_min hα hβ) hd hn
  rw [improvedLeftTrunc1_def, genLeftTrunc_def]
  split_ifs with hle
  · rw [min_eq_left hle] at hh ⊢
    exact (ceil_div_arsinhRatio_eq hα hn hh).symm
  · rw [min_eq_right (le_of_not_ge hle)]

/-- Equivalence between `improvedRightTrunc1` and the general $\mathrm{arsinh}$-ceiling formula
`genRightTrunc` at `improvedMeshSize1` and `Real.arsinhRatio (d * n / min α β)`. -/
theorem improvedRightTrunc1_eq_genRightTrunc {α β d : ℝ} {n : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d) (hn : 0 < n) :
    improvedRightTrunc1 α β d n =
      genRightTrunc α β (improvedMeshSize1 (min α β) d n)
        (Real.arsinhRatio (d * n / min α β)) := by
  have hh : 0 < improvedMeshSize1 (min α β) d n := improvedMeshSize1_pos (lt_min hα hβ) hd hn
  rw [improvedRightTrunc1_def, genRightTrunc_def]
  split_ifs with hle
  · rw [min_eq_left hle]
  · rw [min_eq_right (le_of_not_ge hle)] at hh ⊢
    exact (ceil_div_arsinhRatio_eq hβ hn hh).symm

/-- When $\alpha = \beta$, `improvedLeftTrunc1 α β d n` simplifies to $n$. -/
theorem improvedLeftTrunc1_eq_of_eq {α β d : ℝ} {n : ℕ} (hαβ : α = β) :
    improvedLeftTrunc1 α β d n = n := by
  rw [improvedLeftTrunc1_def, ite_eq_left_iff.mpr fun h ↦ absurd hαβ.le h]

/-- When $\alpha = \beta$ with $\alpha > 0$ and $n > 0$, `improvedRightTrunc1 α β d n` simplifies
to $n$. -/
theorem improvedRightTrunc1_eq_of_eq {α β d : ℝ} {n : ℕ}
    (hα : 0 < α) (hn : 0 < n) (hαβ : α = β) :
    improvedRightTrunc1 α β d n = n := by
  subst hαβ
  rw [improvedRightTrunc1_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, min_self,
    div_self hα.ne', one_mul, improvedMeshSize1_def]
  have hars_pos : 0 < Real.arsinh (Real.arsinhRatio (d * n / α)) :=
    Real.arsinh_pos_iff.mpr (lt_of_lt_of_le zero_lt_one (Real.one_le_arsinhRatio _))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have heq : (1 / (Real.arsinh (Real.arsinhRatio (d * n / α)) / n)) *
      Real.arsinh (Real.arsinhRatio (d * n / α)) = (n : ℝ) := by
    field_simp [hars_pos.ne', hn_pos.ne']
  rw [heq, Nat.ceil_natCast]

/-- Constant $C$ in the first improved DE-Sinc error bound. -/
noncomputable def improvedConst1 (L R α β d : ℝ) : ℝ :=
  (2 / (Real.pi * d)) *
    ((2 * L * Real.exp (-Real.pi * min α β * Real.iterArsinhRatioSub (d / min α β))) /
        (Real.pi * min α β *
          (1 - Real.exp (-2 * Real.pi * min α β * Real.iterArsinhRatio (d / min α β))) *
          Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) * Real.cos d) +
      (Real.pi / 2) * R)

/-- Defining formula for `Papers.arxiv_2303_08334.improvedConst1`. -/
theorem improvedConst1_def (L R α β d : ℝ) :
    improvedConst1 L R α β d =
      (2 / (Real.pi * d)) *
        ((2 * L * Real.exp (-Real.pi * min α β * Real.iterArsinhRatioSub (d / min α β))) /
            (Real.pi * min α β *
              (1 - Real.exp (-2 * Real.pi * min α β * Real.iterArsinhRatio (d / min α β))) *
              Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) * Real.cos d) +
          (Real.pi / 2) * R) :=
  rfl

/-- Second improved DE-Sinc mesh size formula $h = \mathrm{arsinh}(d n / \mu) / n$. -/
noncomputable def improvedMeshSize2 (μ d : ℝ) (n : ℕ) : ℝ :=
  Real.arsinh (d * n / μ) / n

/-- Defining formula for `Papers.arxiv_2303_08334.improvedMeshSize2`. -/
theorem improvedMeshSize2_def (μ d : ℝ) (n : ℕ) :
    improvedMeshSize2 μ d n = Real.arsinh (d * n / μ) / n :=
  rfl

/-- Strict positivity of `improvedMeshSize2 μ d n` for $0 < \mu$, $0 < d$, and $0 < n$. -/
theorem improvedMeshSize2_pos {μ d : ℝ} {n : ℕ} (hμ : 0 < μ) (hd : 0 < d) (hn : 0 < n) :
    0 < improvedMeshSize2 μ d n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [improvedMeshSize2_def]
  exact div_pos (Real.arsinh_pos_iff.mpr (div_pos (mul_pos hd hn_pos) hμ)) hn_pos

/-- Second improved DE-Sinc left truncation number $M$. -/
noncomputable def improvedLeftTrunc2 (α β d : ℝ) (n : ℕ) : ℕ :=
  genLeftTrunc α β (improvedMeshSize2 (min α β) d n) (Real.arsinhRatio (d * n / min α β))

/-- Defining formula for `Papers.arxiv_2303_08334.improvedLeftTrunc2`. -/
theorem improvedLeftTrunc2_def (α β d : ℝ) (n : ℕ) :
    improvedLeftTrunc2 α β d n =
      genLeftTrunc α β (improvedMeshSize2 (min α β) d n) (Real.arsinhRatio (d * n / min α β)) :=
  rfl

/-- Second improved DE-Sinc right truncation number $N$. -/
noncomputable def improvedRightTrunc2 (α β d : ℝ) (n : ℕ) : ℕ :=
  genRightTrunc α β (improvedMeshSize2 (min α β) d n) (Real.arsinhRatio (d * n / min α β))

/-- Defining formula for `Papers.arxiv_2303_08334.improvedRightTrunc2`. -/
theorem improvedRightTrunc2_def (α β d : ℝ) (n : ℕ) :
    improvedRightTrunc2 α β d n =
      genRightTrunc α β (improvedMeshSize2 (min α β) d n) (Real.arsinhRatio (d * n / min α β)) :=
  rfl

private lemma ceil_div_improvedMeshSize2_eq {α d : ℝ} {n : ℕ}
    (hα : 0 < α) (hd : 0 < d) (hn : 0 < n) :
    Nat.ceil ((1 / improvedMeshSize2 α d n) *
        Real.arsinh ((α / α) * Real.arsinhRatio (d * n / α))) =
      Nat.ceil ((n : ℝ) *
        (Real.arsinh (Real.arsinhRatio (d * n / α)) / Real.arsinh (d * n / α))) := by
  have hpos : 0 < improvedMeshSize2 α d n := improvedMeshSize2_pos hα hd hn
  rw [improvedMeshSize2_def] at hpos ⊢
  rw [div_self hα.ne', one_mul]
  have hars_ne : Real.arsinh (d * n / α) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hpos
    exact lt_irrefl 0 hpos
  congr 1
  field_simp [hars_ne, (Nat.cast_pos.mpr hn).ne']

/-- When $\alpha = \beta$ with $\alpha, d > 0$ and $n > 0$, `improvedLeftTrunc2 α β d n` simplifies
to $\lceil n \cdot \mathrm{arsinh}(q(d n / \alpha)) / \mathrm{arsinh}(d n / \alpha) \rceil$. -/
theorem improvedLeftTrunc2_eq_of_eq {α β d : ℝ} {n : ℕ}
    (hα : 0 < α) (hd : 0 < d) (hn : 0 < n) (hαβ : α = β) :
    improvedLeftTrunc2 α β d n =
      Nat.ceil ((n : ℝ) *
        (Real.arsinh (Real.arsinhRatio (d * n / α)) / Real.arsinh (d * n / α))) := by
  subst hαβ
  rw [improvedLeftTrunc2_def, genLeftTrunc_def, min_self]
  exact ceil_div_improvedMeshSize2_eq hα hd hn

/-- When $\alpha = \beta$ with $\alpha, d > 0$ and $n > 0$, `improvedRightTrunc2 α β d n` simplifies
to $\lceil n \cdot \mathrm{arsinh}(q(d n / \alpha)) / \mathrm{arsinh}(d n / \alpha) \rceil$. -/
theorem improvedRightTrunc2_eq_of_eq {α β d : ℝ} {n : ℕ}
    (hα : 0 < α) (hd : 0 < d) (hn : 0 < n) (hαβ : α = β) :
    improvedRightTrunc2 α β d n =
      Nat.ceil ((n : ℝ) *
        (Real.arsinh (Real.arsinhRatio (d * n / α)) / Real.arsinh (d * n / α))) := by
  subst hαβ
  rw [improvedRightTrunc2_def, genRightTrunc_def, min_self]
  exact ceil_div_improvedMeshSize2_eq hα hd hn

/-- Constant $C$ in the second improved DE-Sinc error bound parameterized by `qVal`. -/
noncomputable def improvedConst2 (L R α β d qVal : ℝ) : ℝ :=
  (2 / (Real.pi * d)) *
    ((2 * L) /
        (Real.pi * min α β * (1 - Real.exp (-2 * Real.pi * min α β * qVal)) *
          Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) * Real.cos d) +
      R)

/-- Defining formula for `Papers.arxiv_2303_08334.improvedConst2`. -/
theorem improvedConst2_def (L R α β d qVal : ℝ) :
    improvedConst2 L R α β d qVal =
      (2 / (Real.pi * d)) *
        ((2 * L) /
            (Real.pi * min α β * (1 - Real.exp (-2 * Real.pi * min α β * qVal)) *
              Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) * Real.cos d) +
          R) :=
  rfl

/-- General $q$-parameterized DE-Sinc mesh size $h = d / (\mu\, q(d n / \mu))$. -/
noncomputable def genMeshSize (q : ℝ → ℝ) (μ d : ℝ) (n : ℕ) : ℝ :=
  d / (μ * q (d * n / μ))

/-- Defining formula for `Papers.arxiv_2303_08334.genMeshSize`. -/
theorem genMeshSize_def (q : ℝ → ℝ) (μ d : ℝ) (n : ℕ) :
    genMeshSize q μ d n = d / (μ * q (d * n / μ)) :=
  rfl

/-- Strict positivity of `genMeshSize q μ d n` when $0 < \mu$, $0 < d$, and
$0 < q(d n / \mu)$. -/
theorem genMeshSize_pos {q : ℝ → ℝ} {μ d : ℝ} {n : ℕ}
    (hμ : 0 < μ) (hd : 0 < d) (hq : 0 < q (d * n / μ)) :
    0 < genMeshSize q μ d n := by
  rw [genMeshSize_def]
  exact div_pos hd (mul_pos hμ hq)

/-- Linear-$q$ corollary mesh size $h = 1 / n$. -/
noncomputable def corMeshSize (n : ℕ) : ℝ :=
  1 / (n : ℝ)

/-- Defining formula for `Papers.arxiv_2303_08334.corMeshSize`. -/
theorem corMeshSize_def (n : ℕ) :
    corMeshSize n = 1 / (n : ℝ) :=
  rfl

/-- Strict positivity of `corMeshSize n` for $0 < n$. -/
theorem corMeshSize_pos {n : ℕ} (hn : 0 < n) : 0 < corMeshSize n := by
  rw [corMeshSize_def]
  exact one_div_pos.mpr (Nat.cast_pos.mpr hn)

/-- Equivalence between `corMeshSize n` and `genMeshSize (fun x ↦ x) μ d n` for
$0 < \mu$, $0 < d$, and $0 < n$. -/
theorem corMeshSize_eq_genMeshSize {μ d : ℝ} {n : ℕ}
    (hμ : 0 < μ) (hd : 0 < d) (hn : 0 < n) :
    corMeshSize n = genMeshSize (fun x ↦ x) μ d n := by
  rw [corMeshSize_def, genMeshSize_def]
  field_simp [hμ.ne', hd.ne', (Nat.cast_pos.mpr hn).ne']

/-- Linear-$q$ corollary left truncation number $M = \lceil h^{-1}\,\mathrm{arsinh}(d n / \alpha)
\rceil$. -/
noncomputable def corLeftTrunc (α d : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil ((1 / corMeshSize n) * Real.arsinh (d * n / α))

/-- Defining formula for `Papers.arxiv_2303_08334.corLeftTrunc`. -/
theorem corLeftTrunc_def (α d : ℝ) (n : ℕ) :
    corLeftTrunc α d n = Nat.ceil ((1 / corMeshSize n) * Real.arsinh (d * n / α)) :=
  rfl

/-- Evaluation of `corLeftTrunc α d n` as $\lceil n\,\mathrm{arsinh}(d n / \alpha) \rceil$ for
$0 < n$. -/
theorem corLeftTrunc_eq_ceil (α d : ℝ) {n : ℕ} (hn : 0 < n) :
    corLeftTrunc α d n = Nat.ceil ((n : ℝ) * Real.arsinh (d * n / α)) := by
  rw [corLeftTrunc_def, corMeshSize_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  congr 1
  field_simp [hn_pos.ne']

/-- Equivalence between `corLeftTrunc α d n` and `genLeftTrunc α β (corMeshSize n)
(d * n / min α β)` for $\alpha, \beta > 0$. -/
theorem corLeftTrunc_eq_genLeftTrunc {α β d : ℝ} (n : ℕ) (hα : 0 < α) (hβ : 0 < β) :
    corLeftTrunc α d n = genLeftTrunc α β (corMeshSize n) (d * n / min α β) := by
  have hμ : min α β ≠ 0 := (lt_min hα hβ).ne'
  rw [corLeftTrunc_def, genLeftTrunc_def]
  congr 3
  field_simp [hα.ne', hμ]

/-- Linear-$q$ corollary right truncation number
$N = \lceil h^{-1}\,\mathrm{arsinh}(d n / \beta) \rceil$. -/
noncomputable def corRightTrunc (β d : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil ((1 / corMeshSize n) * Real.arsinh (d * n / β))

/-- Defining formula for `Papers.arxiv_2303_08334.corRightTrunc`. -/
theorem corRightTrunc_def (β d : ℝ) (n : ℕ) :
    corRightTrunc β d n = Nat.ceil ((1 / corMeshSize n) * Real.arsinh (d * n / β)) :=
  rfl

/-- Evaluation of `corRightTrunc β d n` as $\lceil n\,\mathrm{arsinh}(d n / \beta) \rceil$ for
$0 < n$. -/
theorem corRightTrunc_eq_ceil (β d : ℝ) {n : ℕ} (hn : 0 < n) :
    corRightTrunc β d n = Nat.ceil ((n : ℝ) * Real.arsinh (d * n / β)) := by
  rw [corRightTrunc_def, corMeshSize_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  congr 1
  field_simp [hn_pos.ne']

/-- Equivalence between `corRightTrunc β d n` and `genRightTrunc α β (corMeshSize n)
(d * n / min α β)` for $\alpha, \beta > 0$. -/
theorem corRightTrunc_eq_genRightTrunc {α β d : ℝ} (n : ℕ) (hα : 0 < α) (hβ : 0 < β) :
    corRightTrunc β d n = genRightTrunc α β (corMeshSize n) (d * n / min α β) := by
  have hμ : min α β ≠ 0 := (lt_min hα hβ).ne'
  rw [corRightTrunc_def, genRightTrunc_def]
  congr 3
  field_simp [hβ.ne', hμ]

/-- Linear-$q$ corollary constant $C$. -/
noncomputable def corConst (L R α β d : ℝ) : ℝ :=
  (2 / (Real.pi * d)) *
    ((2 * L) /
        (Real.pi * min α β * (1 - Real.exp (-2 * Real.pi * d)) *
          Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) * Real.cos d) +
      R)

/-- Defining formula for `Papers.arxiv_2303_08334.corConst`. -/
theorem corConst_def (L R α β d : ℝ) :
    corConst L R α β d =
      (2 / (Real.pi * d)) *
        ((2 * L) /
            (Real.pi * min α β * (1 - Real.exp (-2 * Real.pi * d)) *
              Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) * Real.cos d) +
          R) :=
  rfl

/-- Equivalence between `corConst L R α β d` and `improvedConst2 L R α β d (d / min α β)` for
$\alpha, \beta > 0$. -/
theorem corConst_eq_improvedConst2 (L R : ℝ) {α β : ℝ} (d : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    corConst L R α β d = improvedConst2 L R α β d (d / min α β) := by
  have hμ : min α β ≠ 0 := (lt_min hα hβ).ne'
  rw [corConst_def, improvedConst2_def]
  have harg : -2 * Real.pi * min α β * (d / min α β) = -2 * Real.pi * d := by
    field_simp [hμ]
  rw [harg]

end Papers.arxiv_2303_08334

end
