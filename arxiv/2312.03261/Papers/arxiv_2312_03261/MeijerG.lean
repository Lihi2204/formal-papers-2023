module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kuznetsov, "Series expansions for
   the Riemann zeta function", arXiv:2312.03261v1, https://arxiv.org/abs/2312.03261. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FoxH.Basic
public import PaperLib.Analysis.SpecialFunctions.MeijerG
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2312_03261.ContourAndGamma

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Meijer $G$-Function and Example 5 Gamma-Ratio Kernels

Defines the vertical-line Mellin-Barnes Meijer $G$-function on the universal logarithmic covering
(`u : ℂ`, representing $x = e^u$) using the canonical kernel `Complex.meijerGKernel`, bridges its
principal branch `u = Complex.log x` to canonical `Complex.meijerG`, proves contour independence on
pole-free strips, formalizes the Example 5 Gamma-ratio kernel $g(z)$ of `arXiv:2312.03261v1`,
establishes its analytic, residue, and sharp Stirling growth properties, and proves the repaired
Meijer $G$ identity for $h(s, x)$. Specialization to Example 3, counterexamples to the printed
Meijer $G$ formula, and Theorem 1 bridge results live in `Papers.«arxiv-2312.03261».Example5`. All
results are proved under standard Lean axioms.

## Main declarations

* `meijerGLogAt`, `meijerGLogAt_log_eq_meijerG`, `differentiableOn_meijerGKernel`,
  `meijerGLogAt_eq_of_Icc`: Mellin-Barnes Meijer $G$-function on the logarithmic covering, bridge
  to canonical `Complex.meijerG`, kernel holomorphicity, and vertical-strip contour independence.
* `gammaRatioConst`, `gammaRatioKernel`, `gammaRatioKernel_neg`,
  `differentiableOn_gammaRatioKernel`, `tendsto_mul_gammaRatioKernel_nhdsNE_zero`: Example 5
  kernel, oddness, holomorphicity, and unit residue at `0`.
* `exists_norm_gammaRatioKernel_stirling_le`, `exists_norm_gammaRatioKernel_le_exp_of_gt`,
  `exists_norm_gammaRatioKernel_le_exp_exact`, `not_gammaRatioKernel_bound_at_alpha_two`: sharp
  Stirling bound, repaired growth for $b' > \pi(m - n)$, exact boundary case, and counterexample.
* `meijerGParamsA`, `meijerGParamsB`, `meijerGPrintedParamsA`, `meijerGPrintedParamsB`,
  `gamma_mul_gammaRatioKernel_eq_half_mul_meijerGKernel`,
  `mellinBarnes_gammaRatioKernel_eq_half_mul_meijerGLogAt`, `..._meijerG`: repaired Eq. (20).

## Source correspondence & errata

* Example 5 (`main.tex`, lines 554–586, Equations (19)–(20)) of `arXiv:2312.03261v1`.
* Lines 566–569: $|g(z)| < C e^{b|\mathrm{Im}z|/2}$ fails at $b = \pi(m - n)$ when the Stirling
  exponent $2\sum\mathrm{Re}(\alpha_j) - 2\sum\mathrm{Re}(\beta_j) + m - n - 1 > 0$; it holds for
  every $b' > \pi(m - n)$ and at $b = \pi(m - n)$ when that exponent is $\le 0$.
* Lines 572–583: the printed Meijer $G$ formula omits the factor $1/2$ from
  $(2w - s)^{-1} = \frac{1}{2}\Gamma(w - s/2)/\Gamma(1 + w - s/2)$ and swaps $0$ and $1$ between
  $\mathbf{a}$ and $\mathbf{b}$.
-/

public section

noncomputable section

open Complex Real Filter Set MeasureTheory Topology Finset

namespace Papers.arxiv_2312_03261

/-! ### Section 1: Mellin-Barnes Meijer $G$-Function -/

/-- Vertical-line Mellin-Barnes Meijer $G$-function on the universal logarithmic covering `u : ℂ`
(`x = exp u`), integrated along `Re w = γ` using canonical `Complex.meijerGKernel`. -/
def meijerGLogAt {p q : ℕ} (M N : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ) (γ : ℝ) (u : ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ y : ℝ, Complex.meijerGKernel M N a b ((γ : ℂ) + (y : ℂ) * Complex.I) *
      Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * u))

/-- Unfolding lemma for `meijerGLogAt`. -/
theorem meijerGLogAt_def {p q : ℕ} (M N : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ) (γ : ℝ) (u : ℂ) :
    meijerGLogAt M N a b γ u =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ y : ℝ, Complex.meijerGKernel M N a b ((γ : ℂ) + (y : ℂ) * Complex.I) *
          Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * u)) := by rfl

private lemma prod_ite_inv_eq_div {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P]
    (f g : ι → ℂ) :
    (∏ i ∈ s, if P i then f i else (g i)⁻¹) =
      (∏ i ∈ s, if P i then f i else 1) / (∏ i ∈ s, if ¬ P i then g i else 1) := by
  rw [div_eq_mul_inv, ← prod_inv_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  by_cases h : P i <;> simp [h]

private lemma meijerGKernel_eq_div {p q : ℕ} (M N : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ) (w : ℂ) :
    Complex.meijerGKernel M N a b w =
      ((∏ j : Fin q, if j.1 < M then Complex.Gamma (b j + w) else 1) *
        (∏ j : Fin p, if j.1 < N then Complex.Gamma (1 - a j - w) else 1)) /
      ((∏ j : Fin q, if M ≤ j.1 then Complex.Gamma (1 - b j - w) else 1) *
        (∏ j : Fin p, if N ≤ j.1 then Complex.Gamma (a j + w) else 1)) := by
  rw [Complex.meijerGKernel_def, prod_ite_inv_eq_div, prod_ite_inv_eq_div, div_mul_div_comm]
  simp only [Nat.not_lt]

private lemma mellinBarnesKernel_unit_neg_eq_meijerGKernel {p q : ℕ} (M N : ℕ) (a : Fin p → ℂ)
    (b : Fin q → ℂ) (w : ℂ) :
    Complex.mellinBarnesKernel p q M N (fun i ↦ (a i, 1)) (fun j ↦ (b j, 1)) (-w) =
      Complex.meijerGKernel M N a b w := by
  rw [Complex.mellinBarnesKernel_def, meijerGKernel_eq_div]
  simp only [Finset.prod_filter, Complex.ofReal_one, one_mul, sub_neg_eq_add, ← sub_eq_add_neg]

/-- On the principal branch `u = Complex.log x` (`x ≠ 0`), `meijerGLogAt` equals the canonical
Meijer $G$-function `Complex.meijerG` along the negated contour `-γ`. -/
theorem meijerGLogAt_log_eq_meijerG {p q : ℕ} (M N : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ)
    (γ : ℝ) {x : ℂ} (hx : x ≠ 0) :
    meijerGLogAt M N a b γ (Complex.log x) = Complex.meijerG p q M N a b (-γ) x := by
  rw [meijerGLogAt_def, Complex.meijerG_eq_integral,
    ← MeasureTheory.integral_neg_eq_self (fun t : ℝ ↦
      Complex.mellinBarnesKernel p q M N (fun i ↦ (a i, 1)) (fun j ↦ (b j, 1))
        (((-γ : ℝ) : ℂ) + (t : ℂ) * Complex.I) * x ^ (((-γ : ℝ) : ℂ) + (t : ℂ) * Complex.I))]
  rw [show ((2 * Real.pi : ℝ) : ℂ)⁻¹ = (2 * (Real.pi : ℂ))⁻¹ by push_cast; rfl]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have harg : (((-γ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I) =
      -((γ : ℂ) + (y : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, mellinBarnesKernel_unit_neg_eq_meijerGKernel, Complex.cpow_def_of_ne_zero hx]
  congr 2; ring

private lemma differentiableOn_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {S : Set ℂ}
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) S) :
    DifferentiableOn ℂ (fun z ↦ ∏ i ∈ s, f i z) S := fun z hz ↦ by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableWithinAt_const]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (mem_insert_self a s) z hz).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma continuousAt_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) z) : ContinuousAt (fun w ↦ ∏ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- Holomorphicity of `Complex.meijerGKernel M N a b` on any set `S : Set ℂ` avoiding the poles of
`Γ(b_j + w)` (`j < M`) and `Γ(1 - a_j - w)` (`j < N`). -/
theorem differentiableOn_meijerGKernel {p q : ℕ} (M N : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ)
    {S : Set ℂ}
    (hb : ∀ w ∈ S, ∀ j : Fin q, j.1 < M → ∀ k : ℕ, b j + w ≠ -(k : ℂ))
    (ha : ∀ w ∈ S, ∀ j : Fin p, j.1 < N → ∀ k : ℕ, 1 - a j - w ≠ -(k : ℂ)) :
    DifferentiableOn ℂ (Complex.meijerGKernel M N a b) S := by
  rw [show Complex.meijerGKernel M N a b = fun w ↦ _ from
    funext (Complex.meijerGKernel_def M N a b)]
  refine (differentiableOn_finset_prod univ fun j _ ↦ ?_).mul
    (differentiableOn_finset_prod univ fun j _ ↦ ?_)
  · by_cases hj : j.1 < M
    · simp only [hj, ↓reduceIte]
      exact fun w hw ↦ ((Complex.differentiableAt_Gamma _ (hb w hw j hj)).comp w
        ((differentiableAt_const _).add differentiableAt_id)).differentiableWithinAt
    · simp only [hj, ↓reduceIte]
      exact (Complex.differentiable_one_div_Gamma.comp
        ((differentiable_const _).sub differentiable_id)).differentiableOn
  · by_cases hj : j.1 < N
    · simp only [hj, ↓reduceIte]
      exact fun w hw ↦ ((Complex.differentiableAt_Gamma _ (ha w hw j hj)).comp w
        ((differentiableAt_const _).sub differentiableAt_id)).differentiableWithinAt
    · simp only [hj, ↓reduceIte]
      exact (Complex.differentiable_one_div_Gamma.comp
        ((differentiable_const _).add differentiable_id)).differentiableOn

/-- Vertical-line contour independence for `meijerGLogAt` on a pole-free vertical strip
`γ₁ ≤ Re w ≤ γ₂` where the boundary integrals converge and the integrand vanishes uniformly
at vertical infinity. -/
theorem meijerGLogAt_eq_of_Icc {p q : ℕ} (M N : ℕ) (a : Fin p → ℂ) (b : Fin q → ℂ)
    {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (u : ℂ)
    (hb : ∀ w : ℂ, w.re ∈ Set.Icc γ₁ γ₂ → ∀ j : Fin q, j.1 < M → ∀ k : ℕ, b j + w ≠ -(k : ℂ))
    (ha : ∀ w : ℂ, w.re ∈ Set.Icc γ₁ γ₂ → ∀ j : Fin p, j.1 < N → ∀ k : ℕ, 1 - a j - w ≠ -(k : ℂ))
    (hint1 : Integrable (fun y : ℝ ↦
      Complex.meijerGKernel M N a b ((γ₁ : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (-(((γ₁ : ℂ) + (y : ℂ) * Complex.I) * u))))
    (hint2 : Integrable (fun y : ℝ ↦
      Complex.meijerGKernel M N a b ((γ₂ : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (-(((γ₂ : ℂ) + (y : ℂ) * Complex.I) * u))))
    (hvanish : ∀ ε > 0, ∃ T₀ : ℝ, ∀ x ∈ Set.Icc γ₁ γ₂, ∀ y : ℝ, T₀ ≤ |y| →
      ‖Complex.meijerGKernel M N a b ((x : ℂ) + (y : ℂ) * Complex.I) *
        Complex.exp (-(((x : ℂ) + (y : ℂ) * Complex.I) * u))‖ ≤ ε) :
    meijerGLogAt M N a b γ₁ u = meijerGLogAt M N a b γ₂ u := by
  rw [meijerGLogAt_def, meijerGLogAt_def]; congr 1
  have hdiff : DifferentiableOn ℂ
      (fun w : ℂ ↦ Complex.meijerGKernel M N a b w * Complex.exp (-(w * u)))
      {w : ℂ | w.re ∈ Set.Icc γ₁ γ₂} :=
    (differentiableOn_meijerGKernel M N a b hb ha).mul
      (Complex.differentiable_exp.comp ((differentiable_id.mul_const u).neg)).differentiableOn
  exact integral_vertical_eq_of_differentiableOn hγ hdiff hint1 hint2 hvanish

/-! ### Section 2: Stirling Vertical-Strip Helpers -/

private lemma exists_rpow_mul_exp_neg_le_const (p : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ p * Real.exp (-(c * t)) ≤ K := by
  have htend : Tendsto (fun t : ℝ ↦ (1 + t) ^ p * Real.exp (-(c * t))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ s ^ p * Real.exp (-(c * s))) atTop (𝓝 0) := by
      simpa only [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p c hc
    have h3 := (h1.comp (tendsto_const_nhds.add_atTop (C := 1) tendsto_id)).const_mul (Real.exp c)
    rw [mul_zero] at h3
    exact h3.congr fun t ↦ by
      dsimp only [Function.comp_apply, id_eq]
      rw [mul_left_comm, ← Real.exp_add, show c + -(c * (1 + t)) = -(c * t) by ring]
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ p * Real.exp (-(c * t)))
      (Set.Icc 0 (max R 0)) := fun t ht ↦
    (((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (show (1 : ℝ) + t ≠ 0 by linarith [ht.1]))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousAt
    ).continuousWithinAt
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, le_max_right R 0⟩ hcont
  refine ⟨max ((1 + t₀) ^ p * Real.exp (-(c * t₀))) 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
  by_cases htR : t ≤ max R 0
  · exact (hmax ⟨ht, htR⟩).trans (le_max_left _ _)
  · push Not at htR
    have hdist := hR t (le_trans (le_max_left R 0) htR.le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) p)
      (Real.exp_pos _).le)] at hdist
    exact hdist.le.trans (le_max_right _ _)

private lemma rpow_comp_of_ratio {u v B r M : ℝ} (hu : 0 < u) (hv : 0 < v) (hB : 1 ≤ B)
    (h1 : u ≤ B * v) (h2 : v ≤ B * u) (hr : |r| ≤ M) :
    B ^ (-M) * u ^ r ≤ v ^ r ∧ v ^ r ≤ B ^ M * u ^ r := by
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hprod : B ^ (-M) * B ^ M = 1 := by
    rw [← Real.rpow_add hBpos, neg_add_cancel, Real.rpow_zero]
  have step : ∀ {x y s : ℝ}, 0 < x → 0 < y → x ≤ B * y → 0 ≤ s → s ≤ M →
      x ^ s ≤ B ^ M * y ^ s := fun {x y s} hx hy hxy hs hsM ↦ by
    have hpow := Real.rpow_le_rpow hx.le hxy hs; rw [Real.mul_rpow hBpos.le hy.le] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hB hsM)
      (Real.rpow_nonneg hy.le s))
  have from_hi : ∀ {a b : ℝ}, a ^ r ≤ B ^ M * b ^ r → B ^ (-M) * a ^ r ≤ b ^ r := fun hab ↦ by
    have h := mul_le_mul_of_nonneg_left hab (Real.rpow_nonneg hBpos.le (-M))
    rwa [← mul_assoc, hprod, one_mul] at h
  rcases le_or_gt 0 r with hr0 | hr0
  · exact ⟨from_hi (step hu hv h1 hr0 ((le_abs_self r).trans hr)),
      step hv hu h2 hr0 ((le_abs_self r).trans hr)⟩
  · have inv_step : ∀ {a b : ℝ}, 0 < a → 0 < b → a ^ (-r) ≤ B ^ M * b ^ (-r) →
        b ^ r ≤ B ^ M * a ^ r := fun {a b} ha hb hab ↦ by
      rw [Real.rpow_neg ha.le, Real.rpow_neg hb.le] at hab
      have hap : 0 < a ^ r := Real.rpow_pos_of_pos ha r
      have hbp : 0 < b ^ r := Real.rpow_pos_of_pos hb r
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab hap.le) hbp.le
      field_simp [hap.ne', hbp.ne'] at hm; linarith
    have hrn : 0 ≤ -r := neg_nonneg.mpr hr0.le
    have hrm : -r ≤ M := (neg_le_abs r).trans hr
    exact ⟨from_hi (inv_step hv hu (step hv hu h2 hrn hrm)),
      inv_step hu hv (step hu hv h1 hrn hrm)⟩

private lemma exists_norm_Gamma_shift_vertical_bounds (α : ℂ) {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x ∈ Set.Icc σ₁ σ₂, ∀ y : ℝ, |α.im| + 1 ≤ |y| →
      c * (1 + |y|) ^ (α.re + x - 1 / 2) * Real.exp (-(Real.pi * |y| / 2)) ≤
        ‖Complex.Gamma (α + ((x : ℂ) + (y : ℂ) * Complex.I))‖ ∧
      ‖Complex.Gamma (α + ((x : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        C * (1 + |y|) ^ (α.re + x - 1 / 2) * Real.exp (-(Real.pi * |y| / 2)) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hG⟩ :=
    exists_norm_Gamma_vertical_bounds_of_one_le_abs (show α.re + σ₁ ≤ α.re + σ₂ by linarith)
  let M : ℝ := max (|α.re + σ₁ - 1 / 2|) (|α.re + σ₂ - 1 / 2|)
  let B : ℝ := |α.im| + 2
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg α.im]
  let K : ℝ := B ^ M * Real.exp (Real.pi * |α.im| / 2)
  refine ⟨c₀ / K, C₀ * K, by positivity, by positivity, fun x hx y hy ↦ ?_⟩
  rw [show α + ((x : ℂ) + (y : ℂ) * Complex.I) =
    (((α.re + x : ℝ) : ℂ) + (((α.im + y : ℝ) : ℂ) * Complex.I)) by apply Complex.ext <;> simp]
  have hy_sub : |y| - |α.im| ≤ |α.im + y| := by
    have h := abs_sub_abs_le_abs_sub y (-α.im); rwa [sub_neg_eq_add, abs_neg, add_comm] at h
  have hbase := hG (α.re + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩ (α.im + y) (by linarith)
  have hM1 : |α.re + σ₁ - 1 / 2| ≤ M := le_max_left _ _
  have hM2 : |α.re + σ₂ - 1 / 2| ≤ M := le_max_right _ _
  have habs_exp : |α.re + x - 1 / 2| ≤ M := abs_le.mpr
    ⟨by linarith [neg_abs_le (α.re + σ₁ - 1 / 2), hx.1],
      by linarith [le_abs_self (α.re + σ₂ - 1 / 2), hx.2]⟩
  have hrp := rpow_comp_of_ratio (by positivity : (0 : ℝ) < 1 + |y|)
    (by positivity : (0 : ℝ) < 1 + |α.im + y|) hB1
    (by dsimp [B]; nlinarith [abs_nonneg α.im, abs_nonneg y])
    (by have := abs_add_le α.im y; dsimp [B]; nlinarith [abs_nonneg α.im, abs_nonneg y]) habs_exp
  have hexp_lo : Real.exp (-(Real.pi * |α.im| / 2)) * Real.exp (-(Real.pi * |y| / 2)) ≤
      Real.exp (-(Real.pi * |α.im + y| / 2)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by have := abs_add_le α.im y; nlinarith [Real.pi_pos])
  have hexp_hi : Real.exp (-(Real.pi * |α.im + y| / 2)) ≤
      Real.exp (Real.pi * |α.im| / 2) * Real.exp (-(Real.pi * |y| / 2)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  refine ⟨?_, hbase.2.trans ?_⟩
  · calc c₀ / K * (1 + |y|) ^ (α.re + x - 1 / 2) * Real.exp (-(Real.pi * |y| / 2))
        = c₀ * (B ^ (-M) * (1 + |y|) ^ (α.re + x - 1 / 2)) *
            (Real.exp (-(Real.pi * |α.im| / 2)) * Real.exp (-(Real.pi * |y| / 2))) := by
          dsimp [K]; rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg (by linarith), ← Real.exp_neg]
          ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hrp.1 hc₀.le) hexp_lo
          (by positivity) (by positivity)
      _ ≤ _ := hbase.1
  · calc _ ≤ C₀ * (B ^ M * (1 + |y|) ^ (α.re + x - 1 / 2)) *
            (Real.exp (Real.pi * |α.im| / 2) * Real.exp (-(Real.pi * |y| / 2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrp.2 hC₀.le) hexp_hi
            (by positivity) (by positivity)
      _ = _ := by dsimp [K]; ring

private lemma exists_norm_Gamma_pair_bounds (α : ℂ) {a : ℝ} (ha : 0 ≤ a) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z : ℂ, |z.re| ≤ a → 2 * (|α.im| + 1) ≤ |z.im| →
      c * (1 + |z.im|) ^ (2 * α.re - 1) * Real.exp (-(Real.pi * |z.im| / 2)) ≤
        ‖Complex.Gamma (α + z / 2) * Complex.Gamma (α - z / 2)‖ ∧
      ‖Complex.Gamma (α + z / 2) * Complex.Gamma (α - z / 2)‖ ≤
        C * (1 + |z.im|) ^ (2 * α.re - 1) * Real.exp (-(Real.pi * |z.im| / 2)) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hG⟩ :=
    exists_norm_Gamma_shift_vertical_bounds α (show -(a / 2) ≤ a / 2 by linarith)
  let M : ℝ := |2 * α.re - 1|
  refine ⟨c₁ ^ 2 / 2 ^ M, C₁ ^ 2 * 2 ^ M, by positivity, by positivity, fun z hre him ↦ ?_⟩
  have hre_b := abs_le.mp hre
  have hy_abs : |z.im / 2| = |z.im| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hP := hG (z.re / 2) ⟨by linarith, by linarith⟩ (z.im / 2) (by rw [hy_abs]; linarith)
  have hN := hG (-(z.re / 2)) ⟨by linarith, by linarith⟩ (-(z.im / 2))
    (by rw [abs_neg, hy_abs]; linarith)
  rw [show α + (((z.re / 2 : ℝ) : ℂ) + ((z.im / 2 : ℝ) : ℂ) * Complex.I) = α + z / 2 by
    apply Complex.ext <;> simp, hy_abs] at hP
  rw [show α + (((-(z.re / 2) : ℝ) : ℂ) + ((-(z.im / 2) : ℝ) : ℂ) * Complex.I) = α - z / 2 by
    apply Complex.ext <;> simp [sub_eq_add_neg], abs_neg, hy_abs] at hN
  have h2pow := rpow_comp_of_ratio (by positivity : (0 : ℝ) < 1 + |z.im|)
    (by positivity : (0 : ℝ) < 1 + |z.im| / 2) (by norm_num : (1 : ℝ) ≤ 2)
    (by linarith) (by linarith [abs_nonneg z.im]) (le_refl M)
  have hexp_mul : Real.exp (-(Real.pi * (|z.im| / 2) / 2)) *
      Real.exp (-(Real.pi * (|z.im| / 2) / 2)) = Real.exp (-(Real.pi * |z.im| / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hrpow_mul : (1 + |z.im| / 2) ^ (α.re + z.re / 2 - 1 / 2) *
      (1 + |z.im| / 2) ^ (α.re + -(z.re / 2) - 1 / 2) =
      (1 + |z.im| / 2) ^ (2 * α.re - 1) := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
  rw [norm_mul]
  refine ⟨?_, (mul_le_mul hP.2 hN.2 (norm_nonneg _) (by positivity)).trans ?_⟩
  · calc c₁ ^ 2 / 2 ^ M * (1 + |z.im|) ^ (2 * α.re - 1) * Real.exp (-(Real.pi * |z.im| / 2))
        = c₁ ^ 2 * (2 ^ (-M) * (1 + |z.im|) ^ (2 * α.re - 1)) *
            Real.exp (-(Real.pi * |z.im| / 2)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; ring
      _ ≤ c₁ ^ 2 * (1 + |z.im| / 2) ^ (2 * α.re - 1) * Real.exp (-(Real.pi * |z.im| / 2)) := by
          gcongr; exact h2pow.1
      _ = _ := by rw [← hrpow_mul, ← hexp_mul]; ring
      _ ≤ _ := mul_le_mul hP.1 hN.1 (by positivity) (norm_nonneg _)
  · calc _ = C₁ ^ 2 * (1 + |z.im| / 2) ^ (2 * α.re - 1) *
            Real.exp (-(Real.pi * |z.im| / 2)) := by rw [← hrpow_mul, ← hexp_mul]; ring
      _ ≤ C₁ ^ 2 * (2 ^ M * (1 + |z.im|) ^ (2 * α.re - 1)) *
            Real.exp (-(Real.pi * |z.im| / 2)) := by gcongr; exact h2pow.2
      _ = _ := by ring

/-! ### Section 3: Example 5 Gamma-Ratio Kernel and Properties -/

/-- Normalizing constant `A = ∏_{j=1}^n Γ(α_j)⁻² ∏_{j=1}^m Γ(β_j)²` of Example 5
(`arXiv:2312.03261v1`, line 564). -/
def gammaRatioConst {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) : ℂ :=
  (∏ j : Fin n, (Complex.Gamma (α j))⁻¹ ^ 2) * (∏ j : Fin m, (Complex.Gamma (β j)) ^ 2)

/-- Unfolding lemma for `gammaRatioConst`. -/
theorem gammaRatioConst_def {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) :
    gammaRatioConst α β =
      (∏ j : Fin n, (Complex.Gamma (α j))⁻¹ ^ 2) *
        (∏ j : Fin m, (Complex.Gamma (β j)) ^ 2) := by rfl

/-- The Example 5 Gamma-ratio kernel (`arXiv:2312.03261v1`, Equation (19)):
`g(z) = (A / z) * (∏_{j=1}^n Γ(α_j + z/2) Γ(α_j - z/2)) /
  (∏_{j=1}^m Γ(β_j + z/2) Γ(β_j - z/2))`. -/
def gammaRatioKernel {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ) : ℂ :=
  (gammaRatioConst α β / z) *
    ((∏ j : Fin n, Complex.Gamma (α j + z / 2) * Complex.Gamma (α j - z / 2)) /
     (∏ j : Fin m, Complex.Gamma (β j + z / 2) * Complex.Gamma (β j - z / 2)))

/-- Unfolding lemma for `gammaRatioKernel`. -/
theorem gammaRatioKernel_def {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ) :
    gammaRatioKernel α β z =
      (gammaRatioConst α β / z) *
        ((∏ j : Fin n, Complex.Gamma (α j + z / 2) * Complex.Gamma (α j - z / 2)) /
         (∏ j : Fin m, Complex.Gamma (β j + z / 2) * Complex.Gamma (β j - z / 2))) := by rfl

/-- Oddness of the Example 5 Gamma-ratio kernel: `g(-z) = -g(z)`. -/
theorem gammaRatioKernel_neg {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ) :
    gammaRatioKernel α β (-z) = -gammaRatioKernel α β z := by
  rw [gammaRatioKernel_def, gammaRatioKernel_def]
  have hsym : ∀ {k : ℕ} (γ : Fin k → ℂ),
      (∏ j : Fin k, Complex.Gamma (γ j + -z / 2) * Complex.Gamma (γ j - -z / 2)) =
      ∏ j : Fin k, Complex.Gamma (γ j + z / 2) * Complex.Gamma (γ j - z / 2) := fun γ ↦
    prod_congr rfl fun j _ ↦ by rw [neg_div, ← sub_eq_add_neg, sub_neg_eq_add, mul_comm]
  rw [hsym α, hsym β, div_neg, neg_mul]

private lemma gammaRatioKernel_eq_mul_inv {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (z : ℂ) :
    gammaRatioKernel α β z = (gammaRatioConst α β / z) *
      ((∏ j : Fin n, Complex.Gamma (α j + z / 2) * Complex.Gamma (α j - z / 2)) *
       (∏ j : Fin m, (Complex.Gamma (β j + z / 2))⁻¹ * (Complex.Gamma (β j - z / 2))⁻¹)) := by
  rw [gammaRatioKernel_def, div_eq_mul_inv (∏ j : Fin n, _), ← prod_inv_distrib]
  congr 2; exact prod_congr rfl fun j _ ↦ by rw [mul_inv, mul_comm]

/-- Holomorphicity of `gammaRatioKernel α β` on the punctured vertical strip `{|Re z| < a} \ {0}`
whenever `a ≤ 2 * (α j).re` for all `j`. -/
theorem differentiableOn_gammaRatioKernel {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) {a : ℝ}
    (hα : ∀ j : Fin n, a ≤ 2 * (α j).re) :
    DifferentiableOn ℂ (gammaRatioKernel α β) ({z : ℂ | |z.re| < a} \ {0}) := by
  rw [show gammaRatioKernel α β = fun z ↦ _ from funext (gammaRatioKernel_eq_mul_inv α β)]
  refine DifferentiableOn.mul
    ((differentiableOn_const _).div differentiableOn_id fun _ hz ↦ hz.2)
    ((differentiableOn_finset_prod univ fun j _ ↦ ?_).mul
      (differentiableOn_finset_prod univ fun j _ ↦ ?_))
  · refine DifferentiableOn.mul (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · have hre : |z.re| < a := hz.1
      exact ((Complex.differentiableAt_Gamma _ fun k hk ↦ by
        have := congrArg Complex.re hk; simp at this
        linarith [(abs_lt.mp hre).1, hα j, Nat.cast_nonneg (α := ℝ) k]).comp z
        ((differentiableAt_const _).add (differentiableAt_id.div_const 2))).differentiableWithinAt
    · have hre : |z.re| < a := hz.1
      exact ((Complex.differentiableAt_Gamma _ fun k hk ↦ by
        have := congrArg Complex.re hk; simp at this
        linarith [(abs_lt.mp hre).2, hα j, Nat.cast_nonneg (α := ℝ) k]).comp z
        ((differentiableAt_const _).sub (differentiableAt_id.div_const 2))).differentiableWithinAt
  · exact ((Complex.differentiable_one_div_Gamma.comp
      ((differentiable_const (β j)).add (differentiable_id.div_const 2))).mul
      (Complex.differentiable_one_div_Gamma.comp
        ((differentiable_const (β j)).sub (differentiable_id.div_const 2)))).differentiableOn

/-- Unit residue at `z = 0`: `z * gammaRatioKernel α β z → 1` as `z → 0` (`z ≠ 0`), whenever
`Re(α_j) > 0` and `Re(β_j) > 0`. -/
theorem tendsto_mul_gammaRatioKernel_nhdsNE_zero {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    (hα : ∀ j : Fin n, 0 < (α j).re) (hβ : ∀ j : Fin m, 0 < (β j).re) :
    Tendsto (fun z : ℂ ↦ z * gammaRatioKernel α β z) (𝓝[≠] 0) (𝓝 1) := by
  let F : ℂ → ℂ := fun z ↦
    gammaRatioConst α β *
      ((∏ j : Fin n, Complex.Gamma (α j + z / 2) * Complex.Gamma (α j - z / 2)) *
       (∏ j : Fin m, (Complex.Gamma (β j + z / 2))⁻¹ * (Complex.Gamma (β j - z / 2))⁻¹))
  have hF_cont : ContinuousAt F 0 := by
    refine continuousAt_const.mul ((continuousAt_finset_prod univ fun j _ ↦ ?_).mul
      (continuousAt_finset_prod univ fun j _ ↦ ?_))
    · have hne : ∀ k : ℕ, α j ≠ -(k : ℂ) := fun k hk ↦ by
        have := congrArg Complex.re hk; simp at this; linarith [hα j, Nat.cast_nonneg (α := ℝ) k]
      exact ((by simpa using Complex.continuousAt_Gamma (α j) hne :
          ContinuousAt Complex.Gamma (α j + 0 / 2)).comp
          (f := fun z : ℂ ↦ α j + z / 2) (by fun_prop)).mul
        ((by simpa using Complex.continuousAt_Gamma (α j) hne :
          ContinuousAt Complex.Gamma (α j - 0 / 2)).comp
          (f := fun z : ℂ ↦ α j - z / 2) (by fun_prop))
    · have hG := Complex.differentiable_one_div_Gamma.continuous
      exact ((hG.comp (continuous_const.add (continuous_id.div_const 2))).mul
        (hG.comp (continuous_const.sub (continuous_id.div_const 2)))).continuousAt
  have hF0 : F 0 = 1 := by
    dsimp only [F]; rw [gammaRatioConst_def]; simp only [zero_div, add_zero, sub_zero]
    rw [mul_mul_mul_comm, ← prod_mul_distrib, ← prod_mul_distrib,
      prod_eq_one fun j _ ↦ by have := Complex.Gamma_ne_zero_of_re_pos (hα j); field_simp [this],
      prod_eq_one fun j _ ↦ by have := Complex.Gamma_ne_zero_of_re_pos (hβ j); field_simp [this],
      mul_one]
  refine (hF0 ▸ hF_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
  dsimp only [F]; rw [gammaRatioKernel_eq_mul_inv, ← mul_assoc z, mul_div_cancel₀ _ hz0]

private lemma prod_stirling_fin {k : ℕ} (c : Fin k → ℝ) (γ : Fin k → ℂ) {y : ℝ} (hy : 0 < 1 + y) :
    (∏ j : Fin k, c j * (1 + y) ^ (2 * (γ j).re - 1) * Real.exp (-(Real.pi * y / 2))) =
      (∏ j : Fin k, c j) * (1 + y) ^ (2 * (∑ j : Fin k, (γ j).re) - (k : ℝ)) *
      Real.exp (-((k : ℝ) * (Real.pi * y / 2))) := by
  rw [prod_mul_distrib, prod_mul_distrib, ← Real.rpow_sum_of_pos hy, prod_const, card_univ,
    Fintype.card_fin, ← Real.exp_nat_mul]
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    ← mul_sum]; congr 2; ring

/-- Exact Stirling upper bound for `gammaRatioKernel α β` on the closed vertical strip
`|Re z| ≤ a` away from the real axis (`1 ≤ |Im z|`). -/
theorem exists_norm_gammaRatioKernel_stirling_le {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    {a : ℝ} (ha : 0 ≤ a) (hα : ∀ j : Fin n, a < 2 * (α j).re) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| ≤ a → 1 ≤ |z.im| →
      ‖gammaRatioKernel α β z‖ ≤
        C * (1 + |z.im|) ^ (2 * (∑ j : Fin n, (α j).re) - 2 * (∑ j : Fin m, (β j).re) +
          (m : ℝ) - (n : ℝ) - 1) *
        Real.exp (Real.pi * ((m : ℝ) - (n : ℝ)) * |z.im| / 2) := by
  choose _ Cα _ hCα_pos hα_bnd using fun j : Fin n ↦ exists_norm_Gamma_pair_bounds (α j) ha
  choose cβ _ hcβ_pos _ hβ_bnd using fun j : Fin m ↦ exists_norm_Gamma_pair_bounds (β j) ha
  let Y : ℝ := (∑ j : Fin n, 2 * (|(α j).im| + 1)) + (∑ j : Fin m, 2 * (|(β j).im| + 1)) + 2
  have hYα0 : 0 ≤ ∑ j : Fin n, 2 * (|(α j).im| + 1) := sum_nonneg fun _ _ ↦ by positivity
  have hYβ0 : 0 ≤ ∑ j : Fin m, 2 * (|(β j).im| + 1) := sum_nonneg fun _ _ ↦ by positivity
  have hY_α : ∀ j : Fin n, 2 * (|(α j).im| + 1) ≤ Y := fun j ↦ by
    have := single_le_sum (f := fun i : Fin n ↦ 2 * (|(α i).im| + 1))
      (fun _ _ ↦ by positivity) (mem_univ j); dsimp [Y]; linarith
  have hY_β : ∀ j : Fin m, 2 * (|(β j).im| + 1) ≤ Y := fun j ↦ by
    have := single_le_sum (f := fun i : Fin m ↦ 2 * (|(β i).im| + 1))
      (fun _ _ ↦ by positivity) (mem_univ j); dsimp [Y]; linarith
  let P : ℝ := 2 * (∑ j : Fin n, (α j).re) - 2 * (∑ j : Fin m, (β j).re) + (m : ℝ) - (n : ℝ) - 1
  let C_far : ℝ := (2 * (‖gammaRatioConst α β‖ + 1) * (∏ j : Fin n, Cα j)) / (∏ j : Fin m, cβ j)
  have hC_far_pos : 0 < C_far := by
    have := prod_pos (s := univ) fun j _ ↦ hCα_pos j
    have := prod_pos (s := univ) fun j _ ↦ hcβ_pos j; dsimp [C_far]; positivity
  let K : Set (ℝ × ℝ) := (Set.Icc (-a) a ×ˢ Set.Icc (1 : ℝ) Y) ∪
    (Set.Icc (-a) a ×ˢ Set.Icc (-Y) (-1 : ℝ))
  obtain ⟨δ, hδ_pos, hα'⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ j : Fin n, a + δ ≤ 2 * (α j).re := by
    by_cases hn : n = 0
    · exact ⟨1, zero_lt_one, fun j ↦ absurd hn (Fin.pos j).ne'⟩
    · have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hn⟩, mem_univ _⟩
      have hlt : a < univ.inf' hne (fun j : Fin n ↦ 2 * (α j).re) :=
        (lt_inf'_iff hne (f := fun j : Fin n ↦ 2 * (α j).re)).mpr fun j _ ↦ hα j
      exact ⟨(univ.inf' hne (fun j ↦ 2 * (α j).re) - a) / 2, by linarith, fun j ↦ by
        linarith [inf'_le (f := fun i : Fin n ↦ 2 * (α i).re) (mem_univ j)]⟩
  have hK_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ ‖gammaRatioKernel α β ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖) K := by
    have hopen : IsOpen ({z : ℂ | |z.re| < a + δ} \ {0}) :=
      (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).sdiff
        isClosed_singleton
    intro p hp
    have hz_ne : (p.1 : ℂ) + (p.2 : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0; simp at him
      rcases hp with h1 | h2 <;> [linarith [h1.2.1]; linarith [h2.2.2]]
    have hre_le : |((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).re| ≤ a := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      rcases hp with h1 | h2 <;> [exact abs_le.mpr h1.1; exact abs_le.mpr h2.1]
    exact (((differentiableOn_gammaRatioKernel α β hα').differentiableAt
      (hopen.mem_nhds ⟨show |((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).re| < a + δ by linarith, hz_ne⟩)
      ).continuousAt.comp (f := fun q : ℝ × ℝ ↦ (q.1 : ℂ) + (q.2 : ℂ) * Complex.I)
      (by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.1 : ℂ) + (q.2 : ℂ) * Complex.I).continuousAt
      ).norm.continuousWithinAt
  obtain ⟨p₀, _, hp₀_max⟩ :=
    ((isCompact_Icc.prod isCompact_Icc).union (isCompact_Icc.prod isCompact_Icc)).exists_isMaxOn
      ⟨(0, 1), Or.inl ⟨⟨by linarith, ha⟩, ⟨le_rfl, by dsimp [Y]; linarith⟩⟩⟩ hK_cont
  let M_near := max ‖gammaRatioKernel α β ((p₀.1 : ℂ) + (p₀.2 : ℂ) * Complex.I)‖ 1
  let C_near := M_near * (1 + Y) ^ |P| * Real.exp (Real.pi * |(m : ℝ) - (n : ℝ)| * Y / 2)
  refine ⟨max C_far C_near, lt_of_lt_of_le hC_far_pos (le_max_left _ _), fun z hre him ↦ ?_⟩
  by_cases hfar : Y ≤ |z.im|
  · have h1y : 0 < 1 + |z.im| := by positivity
    have hnum_le : ‖∏ j : Fin n, Complex.Gamma (α j + z / 2) * Complex.Gamma (α j - z / 2)‖ ≤
        (∏ j : Fin n, Cα j) * (1 + |z.im|) ^ (2 * (∑ j : Fin n, (α j).re) - (n : ℝ)) *
        Real.exp (-((n : ℝ) * (Real.pi * |z.im| / 2))) := by
      rw [norm_prod]
      exact (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        (fun j _ ↦ (hα_bnd j z hre ((hY_α j).trans hfar)).2)).trans_eq (prod_stirling_fin Cα α h1y)
    have hden_ge : (∏ j : Fin m, cβ j) * (1 + |z.im|) ^ (2 * (∑ j : Fin m, (β j).re) - (m : ℝ)) *
        Real.exp (-((m : ℝ) * (Real.pi * |z.im| / 2))) ≤
        ‖∏ j : Fin m, Complex.Gamma (β j + z / 2) * Complex.Gamma (β j - z / 2)‖ := by
      rw [norm_prod]
      exact (prod_stirling_fin cβ β h1y).symm.trans_le
        (prod_le_prod₀ (fun j _ ↦ by have := hcβ_pos j; positivity)
          (fun j _ ↦ (hβ_bnd j z hre ((hY_β j).trans hfar)).1))
    have hz_ge : (1 + |z.im|) / 2 ≤ ‖z‖ := by linarith [Complex.abs_im_le_norm z]
    rw [gammaRatioKernel_def, norm_mul, norm_div, norm_div]
    have hinv_z : ‖gammaRatioConst α β‖ / ‖z‖ ≤
        2 * (‖gammaRatioConst α β‖ + 1) * (1 + |z.im|) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, div_le_iff₀ (lt_of_lt_of_le (by positivity) hz_ge)]
      calc ‖gammaRatioConst α β‖ ≤ ‖gammaRatioConst α β‖ + 1 := by linarith
        _ = 2 * (‖gammaRatioConst α β‖ + 1) * (1 + |z.im|)⁻¹ * ((1 + |z.im|) / 2) := by
            field_simp [h1y.ne']
        _ ≤ _ := by gcongr
    have hfrac : ‖∏ j : Fin n, Complex.Gamma (α j + z / 2) * Complex.Gamma (α j - z / 2)‖ /
          ‖∏ j : Fin m, Complex.Gamma (β j + z / 2) * Complex.Gamma (β j - z / 2)‖ ≤
        ((∏ j : Fin n, Cα j) / (∏ j : Fin m, cβ j)) *
          (1 + |z.im|) ^ (2 * (∑ j : Fin n, (α j).re) - 2 * (∑ j : Fin m, (β j).re) +
            (m : ℝ) - (n : ℝ)) * Real.exp (Real.pi * ((m : ℝ) - (n : ℝ)) * |z.im| / 2) := by
      have := prod_pos (s := univ) fun j _ ↦ hCα_pos j
      have := prod_pos (s := univ) fun j _ ↦ hcβ_pos j
      refine (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge).trans_eq ?_
      rw [mul_div_mul_comm, mul_div_mul_comm, ← Real.rpow_sub h1y, ← Real.exp_sub]
      congr 2 <;> [congr 1; skip] <;> ring
    calc ‖gammaRatioConst α β‖ / ‖z‖ * _
        ≤ (2 * (‖gammaRatioConst α β‖ + 1) * (1 + |z.im|) ^ (-1 : ℝ)) * _ :=
          mul_le_mul hinv_z hfrac (div_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = C_far * (1 + |z.im|) ^ P * Real.exp (Real.pi * ((m : ℝ) - (n : ℝ)) * |z.im| / 2) := by
          dsimp [C_far]; rw [show (1 + |z.im|) ^ P = (1 + |z.im|) ^ (-1 : ℝ) *
            (1 + |z.im|) ^ (2 * (∑ j : Fin n, (α j).re) - 2 * (∑ j : Fin m, (β j).re) +
              (m : ℝ) - (n : ℝ)) by rw [← Real.rpow_add h1y]; congr 1; dsimp [P]; ring]; ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · push Not at hfar
    have hp_mem : (z.re, z.im) ∈ K := by
      rcases le_or_gt 0 z.im with him0 | him0
      · left; rw [abs_of_nonneg him0] at him hfar; exact ⟨abs_le.mp hre, ⟨him, hfar.le⟩⟩
      · right; rw [abs_of_neg him0] at him hfar; exact ⟨abs_le.mp hre, ⟨by linarith, by linarith⟩⟩
    have hrpow_lo : (1 + Y) ^ (-|P|) ≤ (1 + |z.im|) ^ P :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
        (neg_nonpos.mpr (abs_nonneg P))).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg z.im]) (neg_abs_le P))
    have hexp_lo : Real.exp (-(Real.pi * |(m : ℝ) - (n : ℝ)| * Y / 2)) ≤
        Real.exp (Real.pi * ((m : ℝ) - (n : ℝ)) * |z.im| / 2) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hfar.le (abs_nonneg ((m : ℝ) - (n : ℝ)))
      have := mul_le_mul_of_nonneg_right (neg_abs_le ((m : ℝ) - (n : ℝ))) (abs_nonneg z.im)
      nlinarith [Real.pi_pos]
    calc ‖gammaRatioKernel α β z‖ ≤ M_near := by
          rw [← Complex.re_add_im z]; exact (hp₀_max hp_mem).trans (le_max_left _ _)
      _ = M_near * ((1 + Y) ^ |P| * (1 + Y) ^ (-|P|)) *
            (Real.exp (Real.pi * |(m : ℝ) - (n : ℝ)| * Y / 2) *
              Real.exp (-(Real.pi * |(m : ℝ) - (n : ℝ)| * Y / 2))) := by
          rw [← Real.rpow_add (by dsimp [Y]; linarith), add_neg_cancel, Real.rpow_zero,
            ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, mul_one]
      _ = C_near * (1 + Y) ^ (-|P|) * Real.exp (-(Real.pi * |(m : ℝ) - (n : ℝ)| * Y / 2)) := by
          dsimp [C_near]; ring
      _ ≤ C_near * (1 + |z.im|) ^ P * Real.exp (Real.pi * ((m : ℝ) - (n : ℝ)) * |z.im| / 2) := by
          gcongr
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **Repaired exponential growth bound for Example 5** (`arXiv:2312.03261v1`, line 568):
holds for every `b' > π * (m - n)`. -/
theorem exists_norm_gammaRatioKernel_le_exp_of_gt {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    {a b' : ℝ} (ha : 0 ≤ a) (hα : ∀ j : Fin n, a < 2 * (α j).re)
    (hb' : Real.pi * ((m : ℝ) - (n : ℝ)) < b') :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| < a → 1 < |z.im| →
      ‖gammaRatioKernel α β z‖ < C * Real.exp (b' * |z.im| / 2) := by
  obtain ⟨C₀, _, hstir⟩ := exists_norm_gammaRatioKernel_stirling_le α β ha hα
  let P := 2 * (∑ j : Fin n, (α j).re) - 2 * (∑ j : Fin m, (β j).re) + (m : ℝ) - (n : ℝ) - 1
  let δ := (b' - Real.pi * ((m : ℝ) - (n : ℝ))) / 2
  obtain ⟨K, _, hpoly⟩ := exists_rpow_mul_exp_neg_le_const P (show 0 < δ by dsimp [δ]; linarith)
  refine ⟨C₀ * K + 1, by positivity, fun z hre him ↦ ?_⟩
  have hle : ‖gammaRatioKernel α β z‖ ≤ (C₀ * K) * Real.exp (b' * |z.im| / 2) := by
    calc ‖gammaRatioKernel α β z‖
        ≤ C₀ * (1 + |z.im|) ^ P * Real.exp (Real.pi * ((m : ℝ) - (n : ℝ)) * |z.im| / 2) :=
          hstir z hre.le him.le
      _ = C₀ * ((1 + |z.im|) ^ P * Real.exp (-(δ * |z.im|))) * Real.exp (b' * |z.im| / 2) := by
          rw [show Real.exp (Real.pi * ((m : ℝ) - (n : ℝ)) * |z.im| / 2) =
            Real.exp (-(δ * |z.im|)) * Real.exp (b' * |z.im| / 2) by
            rw [← Real.exp_add]; congr 1; dsimp [δ]; ring]; ring
      _ ≤ C₀ * K * Real.exp (b' * |z.im| / 2) := by gcongr; exact hpoly |z.im| (abs_nonneg z.im)
  linarith [Real.exp_pos (b' * |z.im| / 2)]

/-- **Sharp boundary growth bound for Example 5** (`arXiv:2312.03261v1`, line 568):
when `2 * ∑ Re(α_j) - 2 * ∑ Re(β_j) + m - n - 1 ≤ 0`, the bound holds at `b = π * (m - n)`. -/
theorem exists_norm_gammaRatioKernel_le_exp_exact {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    {a : ℝ} (ha : 0 ≤ a) (hα : ∀ j : Fin n, a < 2 * (α j).re)
    (hpoly : 2 * (∑ j : Fin n, (α j).re) - 2 * (∑ j : Fin m, (β j).re) +
      (m : ℝ) - (n : ℝ) - 1 ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| < a → 1 < |z.im| →
      ‖gammaRatioKernel α β z‖ < C * Real.exp (Real.pi * ((m : ℝ) - (n : ℝ)) * |z.im| / 2) := by
  obtain ⟨C₀, _, hstir⟩ := exists_norm_gammaRatioKernel_stirling_le α β ha hα
  refine ⟨C₀ + 1, by positivity, fun z hre him ↦ ?_⟩
  have hrp : (1 + |z.im|) ^ (2 * (∑ j : Fin n, (α j).re) - 2 * (∑ j : Fin m, (β j).re) +
      (m : ℝ) - (n : ℝ) - 1) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg z.im]) hpoly).trans_eq
      (Real.rpow_zero _)
  have hle : ‖gammaRatioKernel α β z‖ ≤
      C₀ * Real.exp (Real.pi * ((m : ℝ) - (n : ℝ)) * |z.im| / 2) := by
    calc ‖gammaRatioKernel α β z‖
        ≤ C₀ * _ * Real.exp (Real.pi * ((m : ℝ) - (n : ℝ)) * |z.im| / 2) := hstir z hre.le him.le
      _ ≤ C₀ * 1 * Real.exp (Real.pi * ((m : ℝ) - (n : ℝ)) * |z.im| / 2) := by gcongr
      _ = _ := by rw [mul_one]
  linarith [Real.exp_pos (Real.pi * ((m : ℝ) - (n : ℝ)) * |z.im| / 2)]

private lemma real_sinh_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.sinh t := by
  rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show -t ≤ t by linarith)]

/-- **Counterexample to the unguarded boundary rate `b = π(m - n)` in Example 5**
(`arXiv:2312.03261v1`, line 568): at `n = 1, m = 0, α = ![2], β = Fin.elim0`, no constant `C > 0`
satisfies `‖g(z)‖ < C * exp((-π) * |z.im| / 2)` on `|z.re| < 4`, `1 < |z.im|`. -/
theorem not_gammaRatioKernel_bound_at_alpha_two :
    ∀ C : ℝ, 0 < C → ∃ z : ℂ, |z.re| < 4 ∧ 1 < |z.im| ∧
      C * Real.exp ((-Real.pi) * |z.im| / 2) ≤
        ‖gammaRatioKernel ![(2 : ℂ)] Fin.elim0 z‖ := by
  intro C hC
  let y : ℝ := max 2 (2 * Real.sqrt (4 * C / Real.pi + 1))
  have hy_pos : 0 < y := by linarith [le_max_left 2 (2 * Real.sqrt (4 * C / Real.pi + 1))]
  refine ⟨(y : ℂ) * Complex.I, by simp, by
    simp [abs_of_pos hy_pos]; linarith [le_max_left 2 (2 * Real.sqrt (4 * C / Real.pi + 1))], ?_⟩
  set z : ℂ := (y : ℂ) * Complex.I
  have hz_ne : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne') Complex.I_ne_zero
  have hpair : Complex.Gamma ((2 : ℂ) + z / 2) * Complex.Gamma ((2 : ℂ) - z / 2) =
      (z / 2) * (1 - (z / 2) ^ 2) * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (z / 2))) := by
    rw [show (2 : ℂ) + z / 2 = (1 + z / 2) + 1 by ring,
      Complex.Gamma_add_one _ (fun h ↦ by have := congrArg Complex.re h; simp [z] at this),
      show 1 + z / 2 = z / 2 + 1 by ring, Complex.Gamma_add_one _ (div_ne_zero hz_ne two_ne_zero),
      show (2 : ℂ) - z / 2 = (1 - z / 2) + 1 by ring,
      Complex.Gamma_add_one _ (fun h ↦ by have := congrArg Complex.re h; simp [z] at this),
      ← Complex.Gamma_mul_Gamma_one_sub (z / 2)]; ring
  have hg_eq : gammaRatioKernel ![(2 : ℂ)] Fin.elim0 z =
      ((Real.pi : ℂ) / 2) * (1 - (z / 2) ^ 2) / Complex.sin ((Real.pi : ℂ) * (z / 2)) := by
    have hG2 : Complex.Gamma (2 : ℂ) = 1 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one,
        mul_one]
    rw [gammaRatioKernel_def, gammaRatioConst_def]
    simp only [Fin.prod_univ_one, Fin.prod_univ_zero, Matrix.cons_val_zero, hG2, inv_one,
      one_pow, mul_one, div_one, hpair]; field_simp [hz_ne]
  rw [hg_eq, norm_div, norm_mul,
    show ‖((Real.pi : ℂ) / 2)‖ = Real.pi / 2 by
      rw [show ((Real.pi : ℂ) / 2) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)],
    show ‖1 - (z / 2) ^ 2‖ = 1 + y ^ 2 / 4 by
      rw [show 1 - (z / 2) ^ 2 = ((1 + y ^ 2 / 4 : ℝ) : ℂ) by
        dsimp [z]; push_cast; rw [div_pow, mul_pow, Complex.I_sq]; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)],
    show ‖Complex.sin ((Real.pi : ℂ) * (z / 2))‖ = Real.sinh (Real.pi * y / 2) by
      rw [show (Real.pi : ℂ) * (z / 2) = (((Real.pi * y / 2 : ℝ) : ℂ) * Complex.I) by
        dsimp [z]; push_cast; ring, Complex.sin_mul_I, ← Complex.ofReal_sinh, norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (real_sinh_nonneg (by positivity))],
    show |z.im| = y by dsimp [z]; simp [abs_of_pos hy_pos]]
  have hsinh_pos : 0 < Real.sinh (Real.pi * y / 2) := by
    rw [Real.sinh_eq]
    linarith [Real.exp_lt_exp.mpr (show -(Real.pi * y / 2) < Real.pi * y / 2 by
      nlinarith [Real.pi_pos])]
  have hsinh_le : Real.sinh (Real.pi * y / 2) ≤ Real.exp (Real.pi * y / 2) / 2 := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos (-(Real.pi * y / 2))]
  have hnum_ge : C / 2 ≤ (Real.pi / 2) * (1 + y ^ 2 / 4) := by
    have hsq : (2 * Real.sqrt (4 * C / Real.pi + 1)) ^ 2 ≤ y ^ 2 := by
      nlinarith [le_max_right (2 : ℝ) (2 * Real.sqrt (4 * C / Real.pi + 1)),
        Real.sqrt_nonneg (4 * C / Real.pi + 1)]
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have h1 : 4 * C ≤ Real.pi * (y ^ 2 / 4) := by
      linarith [(div_le_iff₀ Real.pi_pos).mp (show 4 * C / Real.pi ≤ y ^ 2 / 4 by linarith)]
    nlinarith [Real.pi_pos]
  rw [show Real.exp ((-Real.pi) * y / 2) = (Real.exp (Real.pi * y / 2))⁻¹ by
    rw [← Real.exp_neg]; congr 1; ring, le_div_iff₀ hsinh_pos]
  calc C * (Real.exp (Real.pi * y / 2))⁻¹ * Real.sinh (Real.pi * y / 2)
      ≤ C * (Real.exp (Real.pi * y / 2))⁻¹ * (Real.exp (Real.pi * y / 2) / 2) := by gcongr
    _ = C / 2 := by have := (Real.exp_pos (Real.pi * y / 2)).ne'; field_simp [this]
    _ ≤ (Real.pi / 2) * (1 + y ^ 2 / 4) := hnum_ge

/-! ### Section 4: Repaired Meijer $G$-Function Identity for Example 5 -/

/-- Corrected upper parameter vector `a_corr - s / 2` of length `n + m + 1`:
`[1 - α_1 - s/2, ..., 1 - α_n - s/2, β_1 - s/2, ..., β_m - s/2, 1 - s/2]`. -/
def meijerGParamsA {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) :
    Fin (n + m + 1) → ℂ := fun i ↦
  if h1 : i.1 < n then 1 - α ⟨i.1, h1⟩ - s / 2
  else if h2 : i.1 < n + m then β ⟨i.1 - n, by omega⟩ - s / 2
  else 1 - s / 2

/-- Unfolding lemma for `meijerGParamsA`. -/
theorem meijerGParamsA_def {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ)
    (i : Fin (n + m + 1)) :
    meijerGParamsA α β s i =
      if h1 : i.1 < n then 1 - α ⟨i.1, h1⟩ - s / 2
      else if h2 : i.1 < n + m then β ⟨i.1 - n, by omega⟩ - s / 2
      else 1 - s / 2 := by rfl

/-- Corrected lower parameter vector `[0, b_corr - s / 2]` of length `n + m + 2`:
`[0, -s/2, α_1 - s/2, ..., α_n - s/2, 1 - β_1 - s/2, ..., 1 - β_m - s/2]`. -/
def meijerGParamsB {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) :
    Fin (n + m + 2) → ℂ := fun i ↦
  if h0 : i.1 = 0 then 0
  else if h1 : i.1 = 1 then -s / 2
  else if h2 : i.1 < n + 2 then α ⟨i.1 - 2, by omega⟩ - s / 2
  else 1 - β ⟨i.1 - (n + 2), by omega⟩ - s / 2

/-- Unfolding lemma for `meijerGParamsB`. -/
theorem meijerGParamsB_def {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ)
    (i : Fin (n + m + 2)) :
    meijerGParamsB α β s i =
      if h0 : i.1 = 0 then 0
      else if h1 : i.1 = 1 then -s / 2
      else if h2 : i.1 < n + 2 then α ⟨i.1 - 2, by omega⟩ - s / 2
      else 1 - β ⟨i.1 - (n + 2), by omega⟩ - s / 2 := by rfl

/-- Paper's printed upper parameter vector (`arXiv:2312.03261v1`, line 581, with last entry `0`
instead of `1`). -/
def meijerGPrintedParamsA {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) :
    Fin (n + m + 1) → ℂ := fun i ↦
  if h1 : i.1 < n then 1 - α ⟨i.1, h1⟩ - s / 2
  else if h2 : i.1 < n + m then β ⟨i.1 - n, by omega⟩ - s / 2
  else -s / 2

/-- Unfolding lemma for `meijerGPrintedParamsA`. -/
theorem meijerGPrintedParamsA_def {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ)
    (i : Fin (n + m + 1)) :
    meijerGPrintedParamsA α β s i =
      if h1 : i.1 < n then 1 - α ⟨i.1, h1⟩ - s / 2
      else if h2 : i.1 < n + m then β ⟨i.1 - n, by omega⟩ - s / 2
      else -s / 2 := by rfl

/-- Paper's printed lower parameter vector (`arXiv:2312.03261v1`, line 582, with second entry
`1 - s/2` instead of `-s/2`). -/
def meijerGPrintedParamsB {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) :
    Fin (n + m + 2) → ℂ := fun i ↦
  if h0 : i.1 = 0 then 0
  else if h1 : i.1 = 1 then 1 - s / 2
  else if h2 : i.1 < n + 2 then α ⟨i.1 - 2, by omega⟩ - s / 2
  else 1 - β ⟨i.1 - (n + 2), by omega⟩ - s / 2

/-- Unfolding lemma for `meijerGPrintedParamsB`. -/
theorem meijerGPrintedParamsB_def {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ)
    (i : Fin (n + m + 2)) :
    meijerGPrintedParamsB α β s i =
      if h0 : i.1 = 0 then 0
      else if h1 : i.1 = 1 then 1 - s / 2
      else if h2 : i.1 < n + 2 then α ⟨i.1 - 2, by omega⟩ - s / 2
      else 1 - β ⟨i.1 - (n + 2), by omega⟩ - s / 2 := by rfl

private lemma prod_fin_cast_split {N a b : ℕ} (h : N = a + b) (f : Fin N → ℂ) :
    (∏ j : Fin N, f j) =
      (∏ j : Fin a, f (Fin.cast h.symm (Fin.castAdd b j))) *
      (∏ j : Fin b, f (Fin.cast h.symm (Fin.natAdd a j))) := by
  subst h; simpa using Fin.prod_univ_add f

private lemma prod_fin_ite_lt {N a b : ℕ} (h : N = a + b) (f : Fin N → ℂ) :
    (∏ j : Fin N, if j.1 < a then f j else 1) =
      ∏ j : Fin a, f (Fin.cast h.symm (Fin.castAdd b j)) := by
  rw [prod_fin_cast_split h]
  have h2 : (∏ j : Fin b, if (Fin.cast h.symm (Fin.natAdd a j)).1 < a then
      f (Fin.cast h.symm (Fin.natAdd a j)) else 1) = 1 :=
    prod_eq_one fun j _ ↦ by simp [show ¬ a + j.1 < a by omega]
  rw [h2, mul_one]; exact prod_congr rfl fun j _ ↦ by simp [j.2]

private lemma prod_fin_ite_ge {N a b : ℕ} (h : N = a + b) (f : Fin N → ℂ) :
    (∏ j : Fin N, if a ≤ j.1 then f j else 1) =
      ∏ j : Fin b, f (Fin.cast h.symm (Fin.natAdd a j)) := by
  rw [prod_fin_cast_split h, prod_eq_one fun j _ ↦ by simp [show ¬ a ≤ j.1 by omega], one_mul]
  exact prod_congr rfl fun j _ ↦ by simp

/-- **Exact integrand identity for Example 5** (repaired Equation (20) of `arXiv:2312.03261v1`):
for `w - s / 2 ∉ -ℕ`,
`Γ(w) * g(2w - s) = (A / 2) * Complex.meijerGKernel (n + 2) n a_corr b_corr w`. -/
theorem gamma_mul_gammaRatioKernel_eq_half_mul_meijerGKernel {n m : ℕ}
    (α : Fin n → ℂ) (β : Fin m → ℂ) (s w : ℂ) (hw : ∀ k : ℕ, w - s / 2 ≠ -(k : ℂ)) :
    Complex.Gamma w * gammaRatioKernel α β (2 * w - s) =
      (gammaRatioConst α β / 2) *
        Complex.meijerGKernel (n + 2) n (meijerGParamsA α β s) (meijerGParamsB α β s) w := by
  have hw0 : w - s / 2 ≠ 0 := by simpa using hw 0
  have hG_ne : Complex.Gamma (w - s / 2) ≠ 0 := Complex.Gamma_ne_zero hw
  have hG1_ne : Complex.Gamma (1 - s / 2 + w) ≠ 0 := by
    rw [show 1 - s / 2 + w = (w - s / 2) + 1 by ring, Complex.Gamma_add_one _ hw0]
    exact mul_ne_zero hw0 hG_ne
  have hG_ratio : Complex.Gamma (w - s / 2) / Complex.Gamma (1 - s / 2 + w) = (w - s / 2)⁻¹ := by
    rw [show 1 - s / 2 + w = (w - s / 2) + 1 by ring, Complex.Gamma_add_one _ hw0,
      mul_comm (w - s / 2), div_mul_eq_div_div, div_self hG_ne, one_div]
  rw [meijerGKernel_eq_div]
  have hB_lt : (∏ j : Fin (n + m + 2),
        if j.1 < n + 2 then Complex.Gamma (meijerGParamsB α β s j + w) else 1) =
      Complex.Gamma w * Complex.Gamma (w - s / 2) *
        ∏ j : Fin n, Complex.Gamma (α j + (2 * w - s) / 2) := by
    rw [prod_fin_ite_lt (show n + m + 2 = (n + 2) + m by omega),
      prod_fin_cast_split (show n + 2 = 2 + n by omega), Fin.prod_univ_two]
    simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, Fin.val_one,
      meijerGParamsB_def, ↓reduceDIte, zero_add, show (1 : ℕ) ≠ 0 by omega,
      show -s / 2 + w = w - s / 2 by ring]
    congr 1; refine prod_congr rfl fun j _ ↦ ?_
    simp only [show 2 + j.1 < n + 2 by omega, show ¬ 2 + j.1 = 0 by omega,
      show ¬ 2 + j.1 = 1 by omega, ↓reduceDIte]
    congr 1; rw [show (⟨2 + j.1 - 2, by omega⟩ : Fin n) = j by ext; simp]; ring
  have hA_lt : (∏ j : Fin (n + m + 1),
        if j.1 < n then Complex.Gamma (1 - meijerGParamsA α β s j - w) else 1) =
      ∏ j : Fin n, Complex.Gamma (α j - (2 * w - s) / 2) := by
    rw [prod_fin_ite_lt (show n + m + 1 = n + (m + 1) by omega)]
    refine prod_congr rfl fun j _ ↦ ?_
    simp only [Fin.val_cast, Fin.val_castAdd, j.2, meijerGParamsA_def, ↓reduceDIte]; congr 1; ring
  have hB_ge : (∏ j : Fin (n + m + 2),
        if n + 2 ≤ j.1 then Complex.Gamma (1 - meijerGParamsB α β s j - w) else 1) =
      ∏ j : Fin m, Complex.Gamma (β j - (2 * w - s) / 2) := by
    rw [prod_fin_ite_ge (show n + m + 2 = (n + 2) + m by omega)]
    refine prod_congr rfl fun j _ ↦ ?_
    simp only [Fin.val_cast, Fin.val_natAdd, show ¬ n + 2 + j.1 = 0 by omega,
      show ¬ n + 2 + j.1 = 1 by omega, show ¬ n + 2 + j.1 < n + 2 by omega,
      meijerGParamsB_def, ↓reduceDIte]
    congr 1; rw [show (⟨n + 2 + j.1 - (n + 2), by omega⟩ : Fin m) = j by ext; simp]; ring
  have hA_ge : (∏ j : Fin (n + m + 1),
        if n ≤ j.1 then Complex.Gamma (meijerGParamsA α β s j + w) else 1) =
      (∏ j : Fin m, Complex.Gamma (β j + (2 * w - s) / 2)) * Complex.Gamma (1 - s / 2 + w) := by
    rw [prod_fin_ite_ge (show n + m + 1 = n + (m + 1) by omega), Fin.prod_univ_add,
      Fin.prod_univ_one]
    congr 1
    · refine prod_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd, show ¬ n + j.1 < n by omega,
        show n + j.1 < n + m by omega, meijerGParamsA_def, ↓reduceDIte]
      congr 1; rw [show (⟨n + j.1 - n, by omega⟩ : Fin m) = j by ext; simp]; ring
    · simp [meijerGParamsA_def]
  rw [hB_lt, hA_lt, hB_ge, hA_ge, gammaRatioKernel_def, prod_mul_distrib, prod_mul_distrib]
  have h2ws_inv : (2 * w - s)⁻¹ = (2 : ℂ)⁻¹ * (w - s / 2)⁻¹ := by
    rw [show 2 * w - s = 2 * (w - s / 2) by ring, mul_inv]
  set P1 := ∏ j : Fin n, Complex.Gamma (α j + (2 * w - s) / 2)
  set P2 := ∏ j : Fin n, Complex.Gamma (α j - (2 * w - s) / 2)
  set Q1 := ∏ j : Fin m, Complex.Gamma (β j + (2 * w - s) / 2)
  set Q2 := ∏ j : Fin m, Complex.Gamma (β j - (2 * w - s) / 2)
  calc Complex.Gamma w * (gammaRatioConst α β / (2 * w - s) * (P1 * P2 / (Q1 * Q2)))
      = (gammaRatioConst α β / 2) *
          ((Complex.Gamma w * (w - s / 2)⁻¹ * P1 * P2) / (Q2 * Q1)) := by
          rw [div_eq_mul_inv (gammaRatioConst α β), h2ws_inv]; ring
    _ = (gammaRatioConst α β / 2) * ((Complex.Gamma w *
          (Complex.Gamma (w - s / 2) / Complex.Gamma (1 - s / 2 + w)) * P1 * P2) / (Q2 * Q1)) := by
          rw [hG_ratio]
    _ = (gammaRatioConst α β / 2) * ((Complex.Gamma w * Complex.Gamma (w - s / 2) * P1 * P2) /
          (Q2 * (Q1 * Complex.Gamma (1 - s / 2 + w)))) := by
          have : ∀ a b c d e : ℂ, c ≠ 0 → a * (b / c) * d / e = a * b * d / (e * c) :=
            fun a b c d e hc ↦ by field_simp [hc]
          rw [mul_assoc (Complex.Gamma w *
            (Complex.Gamma (w - s / 2) / Complex.Gamma (1 - s / 2 + w))),
            this _ _ _ _ _ hG1_ne]; congr 1; ring

/-- **Repaired Example 5 Mellin-Barnes identity on the logarithmic covering** (`γ > s.re / 2`). -/
theorem mellinBarnes_gammaRatioKernel_eq_half_mul_meijerGLogAt {n m : ℕ}
    (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) {γ : ℝ} (hγ : s.re / 2 < γ) (u : ℂ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ y : ℝ,
        Complex.Gamma ((γ : ℂ) + (y : ℂ) * Complex.I) *
          gammaRatioKernel α β (2 * ((γ : ℂ) + (y : ℂ) * Complex.I) - s) *
          Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * u)) =
      (gammaRatioConst α β / 2) *
        meijerGLogAt (n + 2) n (meijerGParamsA α β s) (meijerGParamsB α β s) γ u := by
  rw [meijerGLogAt_def, ← mul_assoc, mul_comm (gammaRatioConst α β / 2), mul_assoc]
  congr 1; rw [← MeasureTheory.integral_const_mul]; congr 1; ext y
  have hw : ∀ k : ℕ, ((γ : ℂ) + (y : ℂ) * Complex.I) - s / 2 ≠ -(k : ℂ) := fun k hk ↦ by
    have := congrArg Complex.re hk; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [gamma_mul_gammaRatioKernel_eq_half_mul_meijerGKernel α β s _ hw, mul_assoc]

/-- **Repaired Example 5 Mellin-Barnes identity on the principal branch** (`γ > s.re / 2`,
`x ≠ 0`), stated directly in terms of canonical `Complex.meijerG`. -/
theorem mellinBarnes_gammaRatioKernel_eq_half_mul_meijerG {n m : ℕ}
    (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) {γ : ℝ} (hγ : s.re / 2 < γ)
    {x : ℂ} (hx : x ≠ 0) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ y : ℝ,
        Complex.Gamma ((γ : ℂ) + (y : ℂ) * Complex.I) *
          gammaRatioKernel α β (2 * ((γ : ℂ) + (y : ℂ) * Complex.I) - s) *
          Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * Complex.log x)) =
      (gammaRatioConst α β / 2) *
        Complex.meijerG (n + m + 1) (n + m + 2) (n + 2) n
          (meijerGParamsA α β s) (meijerGParamsB α β s) (-γ) x := by
  rw [← meijerGLogAt_log_eq_meijerG (n + 2) n (meijerGParamsA α β s) (meijerGParamsB α β s) γ hx]
  exact mellinBarnes_gammaRatioKernel_eq_half_mul_meijerGLogAt α β s hγ (Complex.log x)

end Papers.arxiv_2312_03261
