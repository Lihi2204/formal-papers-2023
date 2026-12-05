module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. R. Yusupov, M. Ehrhardt, Kh. Sh.
   Matyokubov, D. U. Matrasulov, "Driven transparent quantum graphs", arXiv:2312.01448 (v1),
   https://arxiv.org/abs/2312.01448v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2312_01448.Defs
public import Papers.arxiv_2312_01448.StarSpectrum

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Three-Bond Star Graph Benchmark and Table 2 Analysis

Formalization of the concrete 3-bond star graph example in Section 4 (`fig::star`, `fig::sf`,
`tab::eig`, `fig::wf`) of `arXiv:2312.01448v1`, with lengths `(5.1, 4.3, 3.5)` and vertex weights
`(2.4, 3, 4)`:

1. **Transparency sum rule**: `paperStarAlpha_sumRule` proves `SumRule paperStarAlpha 0`.
2. **Table 2 second-entry refutation (`tab::eig`)**: `paper_table2_k2_not_eigenvalue` and
   `paper_table2_k2_decimal_not_eigenvalue` prove that neither `π / 5.1` nor Table 2's printed
   decimal `0.61599855952741` is an eigenvalue of the star graph.
3. **First five genuine eigenvalues**: `paperStar_eigenvalue_1` through `paperStar_eigenvalue_5`
   establish unique eigenvalues in `(0.34, 0.35)`, `(0.67, 0.68)` (the true second eigenvalue in
   `(π / 5.1, π / 4.3)`), `(0.83, 0.85)`, `(1.04, 1.06)`, and `(1.35, 1.36)`.

## Main declarations

* `Papers.arxiv_2312_01448.paperStarL`, `Papers.arxiv_2312_01448.paperStarAlpha`,
  `Papers.arxiv_2312_01448.paperStarAlpha_sumRule`
* `Papers.arxiv_2312_01448.paper_table2_k2_not_eigenvalue`,
  `Papers.arxiv_2312_01448.paper_table2_k2_decimal_not_eigenvalue`
* `Papers.arxiv_2312_01448.paperStar_eigenvalue_1`,
  `Papers.arxiv_2312_01448.paperStar_eigenvalue_2`,
  `Papers.arxiv_2312_01448.paperStar_eigenvalue_3`,
  `Papers.arxiv_2312_01448.paperStar_eigenvalue_4`,
  `Papers.arxiv_2312_01448.paperStar_eigenvalue_5`

## Source correspondence

* `main.tex` (`arXiv:2312.01448v1`), Section 4 (`sec:4`),
  lines 474-494 (`fig::star`, `fig::sf`, `tab::eig`, `fig::wf`).

## Formalization Notes

* Table 2 (`tab::eig`) lists `k_2 = 0.61599855952741 ≈ π / 5.1`, which is a simple Dirichlet
  pole on bond `B_1` rather than an eigenvalue (`paper_table2_k2_not_eigenvalue`,
  `paper_table2_k2_decimal_not_eigenvalue`); the true second eigenvalue lies in
  `(0.67, 0.68) ⊂ (π / 5.1, π / 4.3)` (`paperStar_eigenvalue_2`).
-/

public section

namespace Papers.arxiv_2312_01448

/-! ### 5. Concrete 3-Bond Example, Table 2 Refutation, and First Five Eigenvalues -/

/-- Edge lengths `(5.1, 4.3, 3.5)` for the 3-bond star graph in Section 4 (`fig::star`). -/
noncomputable def paperStarL : Fin 3 → ℝ := ![51 / 10, 43 / 10, 35 / 10]

/-- Unapplied definitional unfolding of `paperStarL`. -/
theorem paperStarL_def : paperStarL = ![51 / 10, 43 / 10, 35 / 10] :=
  paperStarL.eq_1

@[simp] theorem paperStarL_0 : paperStarL 0 = 51 / 10 := by rw [paperStarL_def]; rfl
@[simp] theorem paperStarL_1 : paperStarL 1 = 43 / 10 := by rw [paperStarL_def]; rfl
@[simp] theorem paperStarL_2 : paperStarL 2 = 35 / 10 := by rw [paperStarL_def]; rfl

/-- Vertex weight parameters `(2.4, 3, 4)` for the 3-bond star graph in Section 4. -/
noncomputable def paperStarAlpha : Fin 3 → ℝ := ![12 / 5, 3, 4]

/-- Unapplied definitional unfolding of `paperStarAlpha`. -/
theorem paperStarAlpha_def : paperStarAlpha = ![12 / 5, 3, 4] :=
  paperStarAlpha.eq_1

@[simp] theorem paperStarAlpha_0 : paperStarAlpha 0 = 12 / 5 := by rw [paperStarAlpha_def]; rfl
@[simp] theorem paperStarAlpha_1 : paperStarAlpha 1 = 3 := by rw [paperStarAlpha_def]; rfl
@[simp] theorem paperStarAlpha_2 : paperStarAlpha 2 = 4 := by rw [paperStarAlpha_def]; rfl

private lemma paperStarL_pos (j : Fin 3) : 0 < paperStarL j := by
  fin_cases j <;> norm_num

private lemma paperStarAlpha_ne_zero (j : Fin 3) : paperStarAlpha j ≠ 0 := by
  fin_cases j <;> norm_num

/-- The 3-bond parameter choice `α = (2.4, 3, 4)` satisfies the vertex transparency sum rule
`SumRule paperStarAlpha 0`. -/
theorem paperStarAlpha_sumRule : SumRule paperStarAlpha 0 := by
  have herase : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  rw [sumRule_iff, herase, Finset.sum_pair (by decide)]
  norm_num

/-- **Table 2 erratum (`tab::eig`)**: the value `k = π / 5.1 ≈ 0.61599855952741` listed as `k_2`
in Table 2 is a simple Dirichlet pole on bond `B_1` (`sin(k * 5.1) = 0`, while `sin(k * 4.3) ≠ 0`
and `sin(k * 3.5) ≠ 0`), so no nontrivial eigenfunction exists at `k = π / 5.1`. -/
theorem paper_table2_k2_not_eigenvalue :
    let k_pole : ℝ := Real.pi / (51 / 10 : ℝ)
    Real.sin (k_pole * paperStarL 0) = 0 ∧
      Real.sin (k_pole * paperStarL 1) ≠ 0 ∧
      Real.sin (k_pole * paperStarL 2) ≠ 0 ∧
      ¬ ∃ ψ, IsStarEigenpair paperStarAlpha paperStarL k_pole ψ := by
  let k_pole : ℝ := Real.pi / (51 / 10 : ℝ)
  have h0 : Real.sin (k_pole * paperStarL 0) = 0 := by
    have harg : k_pole * paperStarL 0 = Real.pi := by simp [k_pole]
    rw [harg, Real.sin_pi]
  have h1 : Real.sin (k_pole * paperStarL 1) ≠ 0 := by
    have harg : k_pole * paperStarL 1 = (43 / 51 : ℝ) * Real.pi := by simp [k_pole]; ring
    rw [harg]
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos (by norm_num) Real.pi_pos)
      (by nlinarith [Real.pi_pos])).ne'
  have h2 : Real.sin (k_pole * paperStarL 2) ≠ 0 := by
    have harg : k_pole * paperStarL 2 = (35 / 51 : ℝ) * Real.pi := by simp [k_pole]; ring
    rw [harg]
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos (by norm_num) Real.pi_pos)
      (by nlinarith [Real.pi_pos])).ne'
  have huniq : ∃! j₀ : Fin 3, Real.sin (k_pole * paperStarL j₀) = 0 := by
    refine ⟨0, h0, fun j hj ↦ ?_⟩
    fin_cases j
    · rfl
    · exact absurd hj h1
    · exact absurd hj h2
  exact ⟨h0, h1, h2, not_isStarEigenvalue_of_unique_sin_eq_zero paperStarAlpha_ne_zero
    (div_pos Real.pi_pos (by norm_num)) huniq⟩

/-! #### Private Taylor and Cotangent Interval Helpers for Root Brackets -/

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
  have hderiv : ∀ t : ℝ, HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / 2) (-(2 * t ^ 1 / 2)) t := by
      simpa using ((HasDerivAt.pow (hasDerivAt_id' t) 2).div_const 2).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 4 / 24) (4 * t ^ 3 / 24) t := by
      simpa using (HasDerivAt.pow (hasDerivAt_id' t) 4).div_const 24
    have hp := h1.fun_add h2
    convert hp.fun_sub (Real.hasDerivAt_cos t) using 1
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hderiv t).deriv]
    exact sub_nonneg.mpr (Real.sin_ge_sub_cube (interior_subset ht))
  have hf := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
    add_zero, Real.cos_zero, sub_self] at hf
  linarith

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
  have hderiv : ∀ t : ℝ, HasDerivAt f ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 6) (1 - 3 * t ^ 2 / 6) t := by
      simpa using (hasDerivAt_id' t).fun_sub ((HasDerivAt.pow (hasDerivAt_id' t) 3).div_const 6)
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 5 / 120) (5 * t ^ 4 / 120) t := by
      simpa using (HasDerivAt.pow (hasDerivAt_id' t) 5).div_const 120
    have hp := h1.fun_add h2
    convert hp.fun_sub (Real.hasDerivAt_sin t) using 1
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hderiv t).deriv]
    exact sub_nonneg.mpr (cos_le_taylor4 (le_of_lt (by simpa [interior_Ici] using ht)))
  have hf := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
    Real.sin_zero, sub_self] at hf
  linarith

private lemma sin_cos_bounds_Icc {a b d : ℝ} (ha : 0 ≤ a) (had : a ≤ d) (hdb : d ≤ b)
    (hb : b ≤ 1) :
    a - a ^ 3 / 6 ≤ Real.sin d ∧ Real.sin d ≤ b - b ^ 3 / 6 + b ^ 5 / 120 ∧
      1 - b ^ 2 / 2 ≤ Real.cos d ∧ Real.cos d ≤ 1 - a ^ 2 / 2 + a ^ 4 / 24 := by
  have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hd_nonneg : 0 ≤ d := ha.trans had
  have hb_pi2 : b ≤ Real.pi / 2 := hb.trans hpi2
  have hd_pi2 : d ≤ Real.pi / 2 := hdb.trans hb_pi2
  have hd_pi : d ≤ Real.pi := by linarith [Real.pi_pos]
  have hb_pi : b ≤ Real.pi := by linarith [Real.pi_pos]
  have hs1 : a - a ^ 3 / 6 ≤ Real.sin d :=
    (Real.sin_ge_sub_cube ha).trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hd_pi2 had)
  have hs2 : Real.sin d ≤ b - b ^ 3 / 6 + b ^ 5 / 120 :=
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hb_pi2 hdb).trans
      (sin_le_taylor5 (ha.trans (had.trans hdb)))
  have hc1 : 1 - b ^ 2 / 2 ≤ Real.cos d :=
    Real.one_sub_sq_div_two_le_cos.trans
      (Real.cos_le_cos_of_nonneg_of_le_pi hd_nonneg hb_pi hdb)
  have hc2 : Real.cos d ≤ 1 - a ^ 2 / 2 + a ^ 4 / 24 :=
    (Real.cos_le_cos_of_nonneg_of_le_pi ha hd_pi had).trans (cos_le_taylor4 ha)
  exact ⟨hs1, hs2, hc1, hc2⟩

private lemma tan_add_nat_mul_pi (x : ℝ) (n : ℕ) : Real.tan (x + n * Real.pi) = Real.tan x := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, ← add_assoc, Real.tan_add_pi, ih]

private lemma cot_eq_cos_div_sin_of_nat_mul_pi_add (n : ℕ) (d : ℝ) :
    (Real.tan (n * Real.pi + d))⁻¹ = Real.cos d / Real.sin d := by
  rw [add_comm (n * Real.pi) d, tan_add_nat_mul_pi, Real.tan_eq_sin_div_cos, inv_div]

private lemma cot_eq_neg_cos_div_sin_of_nat_mul_pi_sub (n : ℕ) (d : ℝ) :
    (Real.tan (n * Real.pi - d))⁻¹ = -(Real.cos d / Real.sin d) := by
  rw [sub_eq_add_neg, add_comm (n * Real.pi) (-d), tan_add_nat_mul_pi, Real.tan_neg, inv_neg,
    Real.tan_eq_sin_div_cos, inv_div]

private lemma cot_eq_sin_div_cos_of_nat_mul_pi_add_half_sub (n : ℕ) (d : ℝ) :
    (Real.tan (n * Real.pi + Real.pi / 2 - d))⁻¹ = Real.sin d / Real.cos d := by
  rw [show n * Real.pi + Real.pi / 2 - d = (Real.pi / 2 - d) + n * Real.pi by ring,
    tan_add_nat_mul_pi, Real.tan_pi_div_two_sub, inv_inv, Real.tan_eq_sin_div_cos]

private lemma cot_eq_neg_sin_div_cos_of_nat_mul_pi_add_half_add (n : ℕ) (d : ℝ) :
    (Real.tan (n * Real.pi + Real.pi / 2 + d))⁻¹ = -(Real.sin d / Real.cos d) := by
  rw [show n * Real.pi + Real.pi / 2 + d = (Real.pi / 2 - (-d)) + n * Real.pi by ring,
    tan_add_nat_mul_pi, Real.tan_pi_div_two_sub, inv_inv, Real.tan_neg, Real.tan_eq_sin_div_cos]

private lemma cot_bounds_aux {a b d : ℝ} (ha : 0 < a) (had : a ≤ d) (hdb : d ≤ b)
    (hb : b ≤ 85 / 100) :
    0 < a - a ^ 3 / 6 ∧ 0 < 1 - b ^ 2 / 2 ∧ b ≤ 1 := by
  have ha1 : a ≤ 85 / 100 := had.trans (hdb.trans hb)
  have hb0 : 0 < b := ha.trans_le (had.trans hdb)
  have ha2 : a ^ 2 ≤ (85 / 100 : ℝ) ^ 2 := by nlinarith
  have hb2 : b ^ 2 ≤ (85 / 100 : ℝ) ^ 2 := by nlinarith
  exact ⟨by nlinarith, by linarith, by linarith⟩

private lemma cot_bounds_of_cos_div_sin {a b d : ℝ} (ha : 0 < a) (had : a ≤ d) (hdb : d ≤ b)
    (hb : b ≤ 85 / 100) :
    (1 - b ^ 2 / 2) / (b - b ^ 3 / 6 + b ^ 5 / 120) ≤ Real.cos d / Real.sin d ∧
      Real.cos d / Real.sin d ≤ (1 - a ^ 2 / 2 + a ^ 4 / 24) / (a - a ^ 3 / 6) := by
  obtain ⟨hs_lo, hc_lo, hb1⟩ := cot_bounds_aux ha had hdb hb
  obtain ⟨hs1, hs2, hc1, hc2⟩ := sin_cos_bounds_Icc ha.le had hdb hb1
  have hs_pos : 0 < Real.sin d := hs_lo.trans_le hs1
  exact ⟨div_le_div₀ (hc_lo.le.trans hc1) hc1 hs_pos hs2,
    div_le_div₀ (hc_lo.le.trans (hc1.trans hc2)) hc2 hs_lo hs1⟩

private lemma cot_bounds_of_sin_div_cos {a b d : ℝ} (ha : 0 < a) (had : a ≤ d) (hdb : d ≤ b)
    (hb : b ≤ 85 / 100) :
    (a - a ^ 3 / 6) / (1 - a ^ 2 / 2 + a ^ 4 / 24) ≤ Real.sin d / Real.cos d ∧
      Real.sin d / Real.cos d ≤ (b - b ^ 3 / 6 + b ^ 5 / 120) / (1 - b ^ 2 / 2) := by
  obtain ⟨hs_lo, hc_lo, hb1⟩ := cot_bounds_aux ha had hdb hb
  obtain ⟨hs1, hs2, hc1, hc2⟩ := sin_cos_bounds_Icc ha.le had hdb hb1
  have hc_pos : 0 < Real.cos d := hc_lo.trans_le hc1
  exact ⟨div_le_div₀ (hs_lo.le.trans hs1) hs1 hc_pos hc2,
    div_le_div₀ (hs_lo.le.trans (hs1.trans hs2)) hs2 hc_lo hc1⟩

private lemma sin_ne_zero_of_Ioo_pi_mul (n : ℕ) {x : ℝ}
    (h1 : (n : ℝ) * Real.pi < x) (h2 : x < ((n + 1 : ℕ) : ℝ) * Real.pi) : Real.sin x ≠ 0 := by
  have hshift : x = (x - n * Real.pi) + n * Real.pi := by ring
  have harg_pos : 0 < x - n * Real.pi := sub_pos.mpr h1
  have harg_lt : x - n * Real.pi < Real.pi := by push_cast at h2; linarith
  have hsin_pos : 0 < Real.sin (x - n * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
  have hper : ∀ m : ℕ, ∀ t : ℝ, |Real.sin (t + m * Real.pi)| = |Real.sin t| := by
    intro m t
    induction m generalizing t with
    | zero => simp
    | succ m ih =>
      push_cast
      rw [add_mul, one_mul, ← add_assoc, Real.sin_add_pi, abs_neg, ih]
  rw [hshift]
  intro h0
  have h1' := hper n (x - n * Real.pi)
  rw [h0, abs_zero] at h1'
  exact hsin_pos.ne' (abs_eq_zero.mp h1'.symm)

private lemma cot_mem_cos_div_sin (n : ℕ) (x a b : ℝ)
    (ha : 0 < a) (had : a ≤ x - n * Real.pi) (hdb : x - n * Real.pi ≤ b) (hb : b ≤ 85 / 100) :
    (1 - b ^ 2 / 2) / (b - b ^ 3 / 6 + b ^ 5 / 120) ≤ (Real.tan x)⁻¹ ∧
      (Real.tan x)⁻¹ ≤ (1 - a ^ 2 / 2 + a ^ 4 / 24) / (a - a ^ 3 / 6) := by
  rw [show x = n * Real.pi + (x - n * Real.pi) by ring, cot_eq_cos_div_sin_of_nat_mul_pi_add]
  exact cot_bounds_of_cos_div_sin ha had hdb hb

private lemma cot_mem_neg_cos_div_sin (n : ℕ) (x a b : ℝ)
    (ha : 0 < a) (had : a ≤ n * Real.pi - x) (hdb : n * Real.pi - x ≤ b) (hb : b ≤ 85 / 100) :
    -((1 - a ^ 2 / 2 + a ^ 4 / 24) / (a - a ^ 3 / 6)) ≤ (Real.tan x)⁻¹ ∧
      (Real.tan x)⁻¹ ≤ -((1 - b ^ 2 / 2) / (b - b ^ 3 / 6 + b ^ 5 / 120)) := by
  rw [show x = n * Real.pi - (n * Real.pi - x) by ring,
    cot_eq_neg_cos_div_sin_of_nat_mul_pi_sub]
  obtain ⟨h1, h2⟩ := cot_bounds_of_cos_div_sin ha had hdb hb
  exact ⟨neg_le_neg h2, neg_le_neg h1⟩

private lemma cot_mem_sin_div_cos (n : ℕ) (x a b : ℝ) (ha : 0 < a)
    (had : a ≤ n * Real.pi + Real.pi / 2 - x) (hdb : n * Real.pi + Real.pi / 2 - x ≤ b)
    (hb : b ≤ 85 / 100) :
    (a - a ^ 3 / 6) / (1 - a ^ 2 / 2 + a ^ 4 / 24) ≤ (Real.tan x)⁻¹ ∧
      (Real.tan x)⁻¹ ≤ (b - b ^ 3 / 6 + b ^ 5 / 120) / (1 - b ^ 2 / 2) := by
  rw [show x = n * Real.pi + Real.pi / 2 - (n * Real.pi + Real.pi / 2 - x) by ring,
    cot_eq_sin_div_cos_of_nat_mul_pi_add_half_sub]
  exact cot_bounds_of_sin_div_cos ha had hdb hb

private lemma cot_mem_neg_sin_div_cos (n : ℕ) (x a b : ℝ) (ha : 0 < a)
    (had : a ≤ x - (n * Real.pi + Real.pi / 2)) (hdb : x - (n * Real.pi + Real.pi / 2) ≤ b)
    (hb : b ≤ 85 / 100) :
    -((b - b ^ 3 / 6 + b ^ 5 / 120) / (1 - b ^ 2 / 2)) ≤ (Real.tan x)⁻¹ ∧
      (Real.tan x)⁻¹ ≤ -((a - a ^ 3 / 6) / (1 - a ^ 2 / 2 + a ^ 4 / 24)) := by
  rw [show x = n * Real.pi + Real.pi / 2 + (x - (n * Real.pi + Real.pi / 2)) by ring,
    cot_eq_neg_sin_div_cos_of_nat_mul_pi_add_half_add]
  obtain ⟨h1, h2⟩ := cot_bounds_of_sin_div_cos ha had hdb hb
  exact ⟨neg_le_neg h2, neg_le_neg h1⟩

private lemma secular_three_eq (k : ℝ) :
    secularFunction paperStarAlpha paperStarL k =
      25 / 144 * (Real.tan (k * (51 / 10)))⁻¹ +
        1 / 9 * (Real.tan (k * (43 / 10)))⁻¹ +
        1 / 16 * (Real.tan (k * (35 / 10)))⁻¹ := by
  rw [secularFunction_apply, Fin.sum_univ_three]
  simp only [paperStarAlpha_0, paperStarAlpha_1, paperStarAlpha_2,
    paperStarL_0, paperStarL_1, paperStarL_2]
  rw [mul_inv, mul_inv, mul_inv]
  ring

private lemma paperStar_secular_pos_34_100 :
    0 < secularFunction paperStarAlpha paperStarL (34 / 100) := by
  have hpi_lo := Real.pi_gt_d4; have hpi_hi := Real.pi_lt_d4
  have h0 := cot_mem_neg_sin_div_cos 0 ((34 / 100 : ℝ) * (51 / 10)) (163 / 1000) (164 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have h1 := cot_mem_sin_div_cos 0 ((34 / 100 : ℝ) * (43 / 10)) (108 / 1000) (109 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have h2 := cot_mem_sin_div_cos 0 ((34 / 100 : ℝ) * (35 / 10)) (38 / 100) (381 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  rw [secular_three_eq]; norm_num at h0 h1 h2 ⊢; linarith

private lemma paperStar_secular_neg_35_100 :
    secularFunction paperStarAlpha paperStarL (35 / 100) < 0 := by
  have hpi_lo := Real.pi_gt_d4; have hpi_hi := Real.pi_lt_d4
  have h0 := cot_mem_neg_sin_div_cos 0 ((35 / 100 : ℝ) * (51 / 10)) (214 / 1000) (215 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have h1 := cot_mem_sin_div_cos 0 ((35 / 100 : ℝ) * (43 / 10)) (65 / 1000) (66 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have h2 := cot_mem_sin_div_cos 0 ((35 / 100 : ℝ) * (35 / 10)) (345 / 1000) (346 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  rw [secular_three_eq]; norm_num at h0 h1 h2 ⊢; linarith

private lemma paperStar_secular_pos_67_100 :
    0 < secularFunction paperStarAlpha paperStarL (67 / 100) := by
  have hpi_lo := Real.pi_gt_d4; have hpi_hi := Real.pi_lt_d4
  have h0 := cot_mem_cos_div_sin 1 ((67 / 100 : ℝ) * (51 / 10)) (275 / 1000) (276 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have h1 := cot_mem_neg_cos_div_sin 1 ((67 / 100 : ℝ) * (43 / 10)) (26 / 100) (261 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have h2 := cot_mem_neg_sin_div_cos 0 ((67 / 100 : ℝ) * (35 / 10)) (774 / 1000) (775 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  rw [secular_three_eq]; norm_num at h0 h1 h2 ⊢; linarith

private lemma paperStar_secular_neg_68_100 :
    secularFunction paperStarAlpha paperStarL (68 / 100) < 0 := by
  have hpi_lo := Real.pi_gt_d4; have hpi_hi := Real.pi_lt_d4
  have h0 := cot_mem_cos_div_sin 1 ((68 / 100 : ℝ) * (51 / 10)) (326 / 1000) (327 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have h1 := cot_mem_neg_cos_div_sin 1 ((68 / 100 : ℝ) * (43 / 10)) (217 / 1000) (218 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have h2 := cot_mem_neg_sin_div_cos 0 ((68 / 100 : ℝ) * (35 / 10)) (809 / 1000) (81 / 100)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  rw [secular_three_eq]; norm_num at h0 h1 h2 ⊢; linarith

private lemma paperStar_secular_pos_83_100 :
    0 < secularFunction paperStarAlpha paperStarL (83 / 100) := by
  have hpi_lo := Real.pi_gt_d4; have hpi_hi := Real.pi_lt_d4
  have h0 := cot_mem_sin_div_cos 1 ((83 / 100 : ℝ) * (51 / 10)) (479 / 1000) (48 / 100)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have h1 := cot_mem_cos_div_sin 1 ((83 / 100 : ℝ) * (43 / 10)) (427 / 1000) (428 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have h2 := cot_mem_neg_cos_div_sin 1 ((83 / 100 : ℝ) * (35 / 10)) (236 / 1000) (237 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  rw [secular_three_eq]; norm_num at h0 h1 h2 ⊢; linarith

private lemma paperStar_secular_neg_85_100 :
    secularFunction paperStarAlpha paperStarL (85 / 100) < 0 := by
  have hpi_lo := Real.pi_gt_d4; have hpi_hi := Real.pi_lt_d4
  have h0 := cot_mem_sin_div_cos 1 ((85 / 100 : ℝ) * (51 / 10)) (377 / 1000) (378 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have h1 := cot_mem_cos_div_sin 1 ((85 / 100 : ℝ) * (43 / 10)) (513 / 1000) (514 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have h2 := cot_mem_neg_cos_div_sin 1 ((85 / 100 : ℝ) * (35 / 10)) (166 / 1000) (167 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  rw [secular_three_eq]; norm_num at h0 h1 h2 ⊢; linarith

private lemma paperStar_secular_pos_104_100 :
    0 < secularFunction paperStarAlpha paperStarL (104 / 100) := by
  have hpi_lo := Real.pi_gt_d4; have hpi_hi := Real.pi_lt_d4
  have h0 := cot_mem_neg_sin_div_cos 1 ((104 / 100 : ℝ) * (51 / 10)) (591 / 1000) (592 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have h1 := cot_mem_sin_div_cos 1 ((104 / 100 : ℝ) * (43 / 10)) (24 / 100) (241 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have h2 := cot_mem_cos_div_sin 1 ((104 / 100 : ℝ) * (35 / 10)) (498 / 1000) (499 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  rw [secular_three_eq]; norm_num at h0 h1 h2 ⊢; linarith

private lemma paperStar_secular_neg_106_100 :
    secularFunction paperStarAlpha paperStarL (106 / 100) < 0 := by
  have hpi_lo := Real.pi_gt_d4; have hpi_hi := Real.pi_lt_d4
  have h0 := cot_mem_neg_sin_div_cos 1 ((106 / 100 : ℝ) * (51 / 10)) (693 / 1000) (694 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have h1 := cot_mem_sin_div_cos 1 ((106 / 100 : ℝ) * (43 / 10)) (154 / 1000) (155 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have h2 := cot_mem_cos_div_sin 1 ((106 / 100 : ℝ) * (35 / 10)) (568 / 1000) (569 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  rw [secular_three_eq]; norm_num at h0 h1 h2 ⊢; linarith

private lemma paperStar_secular_pos_135_100 :
    0 < secularFunction paperStarAlpha paperStarL (135 / 100) := by
  have hpi_lo := Real.pi_gt_d4; have hpi_hi := Real.pi_lt_d4
  have h0 := cot_mem_cos_div_sin 2 ((135 / 100 : ℝ) * (51 / 10)) (601 / 1000) (602 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have h1 := cot_mem_neg_cos_div_sin 2 ((135 / 100 : ℝ) * (43 / 10)) (478 / 1000) (479 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have h2 := cot_mem_neg_sin_div_cos 1 ((135 / 100 : ℝ) * (35 / 10)) (12 / 1000) (13 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  rw [secular_three_eq]; norm_num at h0 h1 h2 ⊢; linarith

private lemma paperStar_secular_neg_136_100 :
    secularFunction paperStarAlpha paperStarL (136 / 100) < 0 := by
  have hpi_lo := Real.pi_gt_d4; have hpi_hi := Real.pi_lt_d4
  have h0 := cot_mem_cos_div_sin 2 ((136 / 100 : ℝ) * (51 / 10)) (652 / 1000) (653 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have h1 := cot_mem_neg_cos_div_sin 2 ((136 / 100 : ℝ) * (43 / 10)) (435 / 1000) (436 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  have h2 := cot_mem_neg_sin_div_cos 1 ((136 / 100 : ℝ) * (35 / 10)) (47 / 1000) (48 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  rw [secular_three_eq]; norm_num at h0 h1 h2 ⊢; linarith

private lemma paperStar_poleFree_1 :
    ∀ k ∈ Set.Ioo (0 : ℝ) (Real.pi / (51 / 10)),
      ∀ j : Fin 3, Real.sin (k * paperStarL j) ≠ 0 := by
  intro k hk j
  have hhi : k * (51 / 10) < Real.pi := (lt_div_iff₀ (by norm_num)).mp hk.2
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl | rfl | rfl
  · rw [paperStarL_0]
    exact sin_ne_zero_of_Ioo_pi_mul 0 (by nlinarith [hk.1]) (by push_cast; linarith)
  · rw [paperStarL_1]
    exact sin_ne_zero_of_Ioo_pi_mul 0 (by nlinarith [hk.1]) (by push_cast; nlinarith [hk.1])
  · rw [paperStarL_2]
    exact sin_ne_zero_of_Ioo_pi_mul 0 (by nlinarith [hk.1]) (by push_cast; nlinarith [hk.1])

private lemma paperStar_poleFree_2 :
    ∀ k ∈ Set.Ioo (Real.pi / (51 / 10)) (Real.pi / (43 / 10)),
      ∀ j : Fin 3, Real.sin (k * paperStarL j) ≠ 0 := by
  intro k hk j
  have hlo : Real.pi < k * (51 / 10) := (div_lt_iff₀ (by norm_num)).mp hk.1
  have hhi : k * (43 / 10) < Real.pi := (lt_div_iff₀ (by norm_num)).mp hk.2
  have hkpos : 0 < k := lt_trans (by positivity) hk.1
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl | rfl | rfl
  · rw [paperStarL_0]
    exact sin_ne_zero_of_Ioo_pi_mul 1 (by push_cast; linarith) (by push_cast; linarith)
  · rw [paperStarL_1]
    exact sin_ne_zero_of_Ioo_pi_mul 0 (by nlinarith [hkpos]) (by push_cast; linarith)
  · rw [paperStarL_2]
    exact sin_ne_zero_of_Ioo_pi_mul 0 (by nlinarith [hkpos]) (by push_cast; linarith)

private lemma paperStar_poleFree_3 :
    ∀ k ∈ Set.Ioo (Real.pi / (43 / 10)) (Real.pi / (35 / 10)),
      ∀ j : Fin 3, Real.sin (k * paperStarL j) ≠ 0 := by
  intro k hk j
  have hlo : Real.pi < k * (43 / 10) := (div_lt_iff₀ (by norm_num)).mp hk.1
  have hhi : k * (35 / 10) < Real.pi := (lt_div_iff₀ (by norm_num)).mp hk.2
  have hkpos : 0 < k := lt_trans (by positivity) hk.1
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl | rfl | rfl
  · rw [paperStarL_0]
    exact sin_ne_zero_of_Ioo_pi_mul 1 (by push_cast; linarith) (by push_cast; linarith)
  · rw [paperStarL_1]
    exact sin_ne_zero_of_Ioo_pi_mul 1 (by push_cast; linarith) (by push_cast; linarith)
  · rw [paperStarL_2]
    exact sin_ne_zero_of_Ioo_pi_mul 0 (by nlinarith [hkpos]) (by push_cast; linarith)

private lemma paperStar_poleFree_4 :
    ∀ k ∈ Set.Ioo (Real.pi / (35 / 10)) (2 * Real.pi / (51 / 10)),
      ∀ j : Fin 3, Real.sin (k * paperStarL j) ≠ 0 := by
  intro k hk j
  have hlo : Real.pi < k * (35 / 10) := (div_lt_iff₀ (by norm_num)).mp hk.1
  have hhi : k * (51 / 10) < 2 * Real.pi := (lt_div_iff₀ (by norm_num)).mp hk.2
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl | rfl | rfl
  · rw [paperStarL_0]
    exact sin_ne_zero_of_Ioo_pi_mul 1 (by push_cast; linarith) (by push_cast; linarith)
  · rw [paperStarL_1]
    exact sin_ne_zero_of_Ioo_pi_mul 1 (by push_cast; linarith) (by push_cast; linarith)
  · rw [paperStarL_2]
    exact sin_ne_zero_of_Ioo_pi_mul 1 (by push_cast; linarith) (by push_cast; linarith)

private lemma paperStar_poleFree_5 :
    ∀ k ∈ Set.Ioo (2 * Real.pi / (51 / 10)) (2 * Real.pi / (43 / 10)),
      ∀ j : Fin 3, Real.sin (k * paperStarL j) ≠ 0 := by
  intro k hk j
  have hlo : 2 * Real.pi < k * (51 / 10) := (div_lt_iff₀ (by norm_num)).mp hk.1
  have hhi : k * (43 / 10) < 2 * Real.pi := (lt_div_iff₀ (by norm_num)).mp hk.2
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl | rfl | rfl
  · rw [paperStarL_0]
    exact sin_ne_zero_of_Ioo_pi_mul 2 (by push_cast; linarith) (by push_cast; linarith)
  · rw [paperStarL_1]
    exact sin_ne_zero_of_Ioo_pi_mul 1 (by push_cast; linarith) (by push_cast; linarith)
  · rw [paperStarL_2]
    exact sin_ne_zero_of_Ioo_pi_mul 1 (by push_cast; linarith) (by push_cast; linarith)

private lemma paperStar_eigenvalue_of_bracket {p q a b : ℝ}
    (hp0 : 0 ≤ p) (hpa : p < a) (hab : a < b) (hbq : b < q)
    (hsin : ∀ k ∈ Set.Ioo p q, ∀ j : Fin 3, Real.sin (k * paperStarL j) ≠ 0)
    (ha : 0 < secularFunction paperStarAlpha paperStarL a)
    (hb : secularFunction paperStarAlpha paperStarL b < 0) :
    (∃! k, k ∈ Set.Ioo a b ∧ secularFunction paperStarAlpha paperStarL k = 0 ∧
      ∃ ψ, IsStarEigenpair paperStarAlpha paperStarL k ψ) ∧
    (∃! k, k ∈ Set.Ioo p q ∧ secularFunction paperStarAlpha paperStarL k = 0 ∧
      ∃ ψ, IsStarEigenpair paperStarAlpha paperStarL k ψ) := by
  obtain ⟨⟨k₁, ⟨hk₁_ab, hk₁_zero⟩, hk₁_uniq⟩, ⟨k₂, ⟨hk₂_pq, hk₂_zero⟩, hk₂_uniq⟩⟩ :=
    existsUnique_secular_root_Ioo_bracket (by norm_num) paperStarAlpha_ne_zero paperStarL_pos
      hpa hab hbq hsin ha hb
  have hiff : ∀ k ∈ Set.Ioo p q,
      secularFunction paperStarAlpha paperStarL k = 0 →
      ∃ ψ, IsStarEigenpair paperStarAlpha paperStarL k ψ := fun k hk hsec ↦
    (isStarEigenvalue_iff_of_sin_ne_zero (by norm_num) paperStarAlpha_ne_zero paperStarL_pos
      (lt_of_le_of_lt hp0 hk.1) (hsin k hk)).mpr hsec
  have hk₁_pq : k₁ ∈ Set.Ioo p q := Set.Ioo_subset_Ioo hpa.le hbq.le hk₁_ab
  refine ⟨⟨k₁, ⟨hk₁_ab, hk₁_zero, hiff k₁ hk₁_pq hk₁_zero⟩,
      fun k' ⟨h1, h2, _⟩ ↦ hk₁_uniq k' ⟨h1, h2⟩⟩,
    ⟨k₂, ⟨hk₂_pq, hk₂_zero, hiff k₂ hk₂_pq hk₂_zero⟩,
      fun k' ⟨h1, h2, _⟩ ↦ hk₂_uniq k' ⟨h1, h2⟩⟩⟩

/-- First genuine eigenvalue `k₁` of the 3-bond star graph: unique root and unique eigenvalue
in `(0.34, 0.35)` as well as in the first pole-free interval `(0, π / 5.1)` (Table 2:
`0.34519971576497`). -/
theorem paperStar_eigenvalue_1 :
    (∃! k, k ∈ Set.Ioo (34 / 100 : ℝ) (35 / 100) ∧
      secularFunction paperStarAlpha paperStarL k = 0 ∧
      ∃ ψ, IsStarEigenpair paperStarAlpha paperStarL k ψ) ∧
      (∃! k, k ∈ Set.Ioo (0 : ℝ) (Real.pi / (51 / 10)) ∧
        secularFunction paperStarAlpha paperStarL k = 0 ∧
        ∃ ψ, IsStarEigenpair paperStarAlpha paperStarL k ψ) := by
  have hpi_lo := Real.pi_gt_d4
  exact paperStar_eigenvalue_of_bracket le_rfl (by norm_num) (by norm_num)
    (by rw [lt_div_iff₀ (by norm_num)]; linarith) paperStar_poleFree_1
    paperStar_secular_pos_34_100 paperStar_secular_neg_35_100

/-- **Table 2 erratum (decimal entry, `tab::eig`)**: Table 2's literal decimal entry
`k_2 = 0.61599855952741` satisfies `0.35 < 0.61599855952741 < π / 5.1`, so it lies strictly
above the unique eigenvalue `k₁ ∈ (0.34, 0.35)` in `(0, π / 5.1)` and hence is likewise not an
eigenvalue of the 3-bond star graph. -/
theorem paper_table2_k2_decimal_not_eigenvalue :
    let k_dec : ℝ := 61599855952741 / 10 ^ 14
    k_dec ∈ Set.Ioo (35 / 100 : ℝ) (Real.pi / (51 / 10)) ∧
      ¬ ∃ ψ, IsStarEigenpair paperStarAlpha paperStarL k_dec ψ := by
  let k_dec : ℝ := 61599855952741 / 10 ^ 14
  have hpi := Real.pi_gt_d20
  have hk_lt : k_dec < Real.pi / (51 / 10) := by
    rw [lt_div_iff₀ (by norm_num)]
    norm_num [k_dec] at hpi ⊢
    linarith
  have hk_mem : k_dec ∈ Set.Ioo (35 / 100 : ℝ) (Real.pi / (51 / 10)) :=
    ⟨by norm_num [k_dec], hk_lt⟩
  refine ⟨hk_mem, fun ⟨ψ, hψ⟩ ↦ ?_⟩
  have hk_mem0 : k_dec ∈ Set.Ioo (0 : ℝ) (Real.pi / (51 / 10)) :=
    ⟨by norm_num [k_dec], hk_lt⟩
  have hsec : secularFunction paperStarAlpha paperStarL k_dec = 0 :=
    (isStarEigenvalue_iff_of_sin_ne_zero (by norm_num) paperStarAlpha_ne_zero paperStarL_pos
      hk_mem0.1 (paperStar_poleFree_1 k_dec hk_mem0)).mp ⟨ψ, hψ⟩
  obtain ⟨⟨k₁, ⟨hk₁_mem, hk₁_sec, hk₁_eig⟩, _⟩, ⟨_, _, huniq⟩⟩ := paperStar_eigenvalue_1
  have hpi_lo := Real.pi_gt_d4
  have hk₁_mem0 : k₁ ∈ Set.Ioo (0 : ℝ) (Real.pi / (51 / 10)) :=
    ⟨by linarith [hk₁_mem.1], hk₁_mem.2.trans (by rw [lt_div_iff₀ (by norm_num)]; linarith)⟩
  have heq : k_dec = k₁ :=
    (huniq k_dec ⟨hk_mem0, hsec, ⟨ψ, hψ⟩⟩).trans (huniq k₁ ⟨hk₁_mem0, hk₁_sec, hk₁_eig⟩).symm
  exact absurd (hk_mem.1.trans (heq ▸ hk₁_mem.2)) (lt_irrefl _)

/-- Second genuine eigenvalue `k₂` of the 3-bond star graph: unique root and unique eigenvalue
in `(0.67, 0.68)` as well as in the second pole-free interval `(π / 5.1, π / 4.3)` (missed by
Table 2's spurious pole `k = π / 5.1`). -/
theorem paperStar_eigenvalue_2 :
    (∃! k, k ∈ Set.Ioo (67 / 100 : ℝ) (68 / 100) ∧
      secularFunction paperStarAlpha paperStarL k = 0 ∧
      ∃ ψ, IsStarEigenpair paperStarAlpha paperStarL k ψ) ∧
      (∃! k, k ∈ Set.Ioo (Real.pi / (51 / 10)) (Real.pi / (43 / 10)) ∧
        secularFunction paperStarAlpha paperStarL k = 0 ∧
        ∃ ψ, IsStarEigenpair paperStarAlpha paperStarL k ψ) := by
  have hpi_lo := Real.pi_gt_d4
  have hpi_hi := Real.pi_lt_d4
  exact paperStar_eigenvalue_of_bracket (by positivity)
    (by rw [div_lt_iff₀ (by norm_num)]; linarith) (by norm_num)
    (by rw [lt_div_iff₀ (by norm_num)]; linarith) paperStar_poleFree_2
    paperStar_secular_pos_67_100 paperStar_secular_neg_68_100

/-- Third genuine eigenvalue `k₃` of the 3-bond star graph: unique root and unique eigenvalue
in `(0.83, 0.85)` as well as in the third pole-free interval `(π / 4.3, π / 3.5)` (Table 2:
`0.83908748094051`). -/
theorem paperStar_eigenvalue_3 :
    (∃! k, k ∈ Set.Ioo (83 / 100 : ℝ) (85 / 100) ∧
      secularFunction paperStarAlpha paperStarL k = 0 ∧
      ∃ ψ, IsStarEigenpair paperStarAlpha paperStarL k ψ) ∧
      (∃! k, k ∈ Set.Ioo (Real.pi / (43 / 10)) (Real.pi / (35 / 10)) ∧
        secularFunction paperStarAlpha paperStarL k = 0 ∧
        ∃ ψ, IsStarEigenpair paperStarAlpha paperStarL k ψ) := by
  have hpi_lo := Real.pi_gt_d4
  have hpi_hi := Real.pi_lt_d4
  exact paperStar_eigenvalue_of_bracket (by positivity)
    (by rw [div_lt_iff₀ (by norm_num)]; linarith) (by norm_num)
    (by rw [lt_div_iff₀ (by norm_num)]; linarith) paperStar_poleFree_3
    paperStar_secular_pos_83_100 paperStar_secular_neg_85_100

/-- Fourth genuine eigenvalue `k₄` of the 3-bond star graph: unique root and unique eigenvalue
in `(1.04, 1.06)` as well as in the fourth pole-free interval `(π / 3.5, 2π / 5.1)` (Table 2:
`1.04930134453149`). -/
theorem paperStar_eigenvalue_4 :
    (∃! k, k ∈ Set.Ioo (104 / 100 : ℝ) (106 / 100) ∧
      secularFunction paperStarAlpha paperStarL k = 0 ∧
      ∃ ψ, IsStarEigenpair paperStarAlpha paperStarL k ψ) ∧
      (∃! k, k ∈ Set.Ioo (Real.pi / (35 / 10)) (2 * Real.pi / (51 / 10)) ∧
        secularFunction paperStarAlpha paperStarL k = 0 ∧
        ∃ ψ, IsStarEigenpair paperStarAlpha paperStarL k ψ) := by
  have hpi_lo := Real.pi_gt_d4
  have hpi_hi := Real.pi_lt_d4
  exact paperStar_eigenvalue_of_bracket (by positivity)
    (by rw [div_lt_iff₀ (by norm_num)]; linarith) (by norm_num)
    (by rw [lt_div_iff₀ (by norm_num)]; linarith) paperStar_poleFree_4
    paperStar_secular_pos_104_100 paperStar_secular_neg_106_100

/-- Fifth genuine eigenvalue `k₅` of the 3-bond star graph: unique root and unique eigenvalue
in `(1.35, 1.36)` as well as in the fifth pole-free interval `(2π / 5.1, 2π / 4.3)` (Table 2:
`1.35717565248649`). -/
theorem paperStar_eigenvalue_5 :
    (∃! k, k ∈ Set.Ioo (135 / 100 : ℝ) (136 / 100) ∧
      secularFunction paperStarAlpha paperStarL k = 0 ∧
      ∃ ψ, IsStarEigenpair paperStarAlpha paperStarL k ψ) ∧
      (∃! k, k ∈ Set.Ioo (2 * Real.pi / (51 / 10)) (2 * Real.pi / (43 / 10)) ∧
        secularFunction paperStarAlpha paperStarL k = 0 ∧
        ∃ ψ, IsStarEigenpair paperStarAlpha paperStarL k ψ) := by
  have hpi_lo := Real.pi_gt_d4
  have hpi_hi := Real.pi_lt_d4
  exact paperStar_eigenvalue_of_bracket (by positivity)
    (by rw [div_lt_iff₀ (by norm_num)]; linarith) (by norm_num)
    (by rw [lt_div_iff₀ (by norm_num)]; linarith) paperStar_poleFree_5
    paperStar_secular_pos_135_100 paperStar_secular_neg_136_100

end Papers.arxiv_2312_01448
