module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Progress on the union-closed
   conjecture and offsprings in winter 2022-2023", arXiv:2306.12351v1,
   https://arxiv.org/abs/2306.12351. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12351.BinaryEntropyStep
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Base-2 Binary Entropy Bounds and Derivative Properties

This module formalizes the base-2 `InformationTheory.binEntropyBase2` forms of Gilmer's
observation, Lemma 5, and the Chase–Lovett bivariate inequality, together with Figure 3 derivative
properties of $h$ (`NAW.tex:180-203, 255, 272-293`), building on
`Papers.arxiv_2306_12351.BinaryEntropyStep`.
-/

public section

open scoped BigOperators Topology
open Set Filter

namespace InformationTheory

/-- Base-2 binary entropy function $h_2(p) = \mathrm{binEntropy}(p) / \ln 2$. -/
noncomputable def binEntropyBase2 (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

private lemma binEntropyBase2_def (p : ℝ) :
    binEntropyBase2 p = Real.binEntropy p / Real.log 2 := rfl

private lemma binEntropyBase2_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < binEntropyBase2 p :=
  div_pos (Real.binEntropy_pos hp0 hp1) (Real.log_pos one_lt_two)

end InformationTheory

namespace Papers.arxiv_2306_12351

lemma binEntropyBase2_two_inv : InformationTheory.binEntropyBase2 2⁻¹ = 1 := by
  rw [InformationTheory.binEntropyBase2_def, Real.binEntropy_two_inv,
    div_self (Real.log_pos (by norm_num)).ne']

/-- Base-2 form of Gilmer's observation (`NAW.tex:180-182`):
$h(p) \le h(2p - p^2)$ whenever $0 \le p \le \psi$. -/
theorem binEntropyBase2_le_binEntropyBase2_two_mul_sub_sq {p : ℝ} (hp0 : 0 ≤ p)
    (hpψ : p ≤ gilmerThreshold) :
    InformationTheory.binEntropyBase2 p ≤ InformationTheory.binEntropyBase2 (2 * p - p ^ 2) := by
  rw [InformationTheory.binEntropyBase2_def, InformationTheory.binEntropyBase2_def]
  exact div_le_div_of_nonneg_right (binEntropy_le_binEntropy_two_mul_sub_sq hp0 hpψ)
    (Real.log_nonneg (by norm_num))

/-- Base-2 form of **Lemma 5 (`\label{lem:keylemma_boundpsi}`, `NAW.tex:185-187`)**:
For $\phi = \frac{\sqrt{5} + 1}{2}$ and $0 \le x \le 1$, $h(x^2) \ge \phi x h(x)$. -/
theorem binEntropyBase2_sq_ge_goldenRatio_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.goldenRatio * x * InformationTheory.binEntropyBase2 x ≤
      InformationTheory.binEntropyBase2 (x ^ 2) := by
  rw [InformationTheory.binEntropyBase2_def, InformationTheory.binEntropyBase2_def, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (binEntropy_sq_ge_goldenRatio_mul hx0 hx1)
    (Real.log_nonneg (by norm_num))

/-- Base-2 form of the **Chase–Lovett bivariate binary entropy inequality (`NAW.tex:202-203`)**:
For all $x, y \in [0, 1]$, $\frac{\phi}{2} (y h(x) + x h(y)) \le h(x y)$. -/
theorem binEntropyBase2_mul_ge_half_goldenRatio {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (Real.goldenRatio / 2) *
        (y * InformationTheory.binEntropyBase2 x + x * InformationTheory.binEntropyBase2 y) ≤
      InformationTheory.binEntropyBase2 (x * y) := by
  rw [InformationTheory.binEntropyBase2_def, InformationTheory.binEntropyBase2_def,
    InformationTheory.binEntropyBase2_def]
  have hrew : (Real.goldenRatio / 2) *
      (y * (Real.binEntropy x / Real.log 2) + x * (Real.binEntropy y / Real.log 2)) =
      ((Real.goldenRatio / 2) * (y * Real.binEntropy x + x * Real.binEntropy y)) / Real.log 2 := by
    ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (binEntropy_mul_ge_half_goldenRatio hx0 hx1 hy0 hy1)
    (Real.log_nonneg (by norm_num))

/-- Ratio form of the Chase–Lovett bivariate inequality (`NAW.tex:202-203`) for
$f(x, y) = \frac{h(x y)}{h(x) y + h(y) x}$ on $(0, 1)^2$:
$\frac{\phi}{2} \le \frac{h(x y)}{h(x) y + h(y) x}$. -/
theorem half_goldenRatio_le_binEntropyBase2_mul_div {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) :
    Real.goldenRatio / 2 ≤
      InformationTheory.binEntropyBase2 (x * y) /
        (InformationTheory.binEntropyBase2 x * y + InformationTheory.binEntropyBase2 y * x) := by
  have hx_ent : 0 < InformationTheory.binEntropyBase2 x :=
    InformationTheory.binEntropyBase2_pos hx0 hx1
  have hy_ent : 0 < InformationTheory.binEntropyBase2 y :=
    InformationTheory.binEntropyBase2_pos hy0 hy1
  have hden_pos :
      0 < InformationTheory.binEntropyBase2 x * y + InformationTheory.binEntropyBase2 y * x :=
    add_pos (mul_pos hx_ent hy0) (mul_pos hy_ent hx0)
  rw [le_div_iff₀ hden_pos]
  have hmul := binEntropyBase2_mul_ge_half_goldenRatio hx0.le hx1.le hy0.le hy1.le
  linarith

/-! ### 6. Derivative Properties of $h$ (Figure 3, `NAW.tex:255, 272-293`) -/

/-- Exact derivative of the base-2 binary entropy function on $(0, 1)$ (`NAW.tex:255, 272-293`):
$h'(x) = \log_2\!\left(\frac{1 - x}{x}\right) = \frac{\ln(1 - x) - \ln x}{\ln 2}$. -/
theorem hasDerivAt_binEntropyBase2 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt InformationTheory.binEntropyBase2 (Real.logb 2 ((1 - x) / x)) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : x ≠ 1 := hx.2.ne
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hfun : InformationTheory.binEntropyBase2 = fun t : ℝ ↦ Real.binEntropy t / Real.log 2 :=
    funext InformationTheory.binEntropyBase2_def
  rw [hfun]
  refine ((Real.hasDerivAt_binEntropy hx0 hx1).div_const (Real.log 2)).congr_deriv ?_
  rw [Real.logb, Real.log_div h1x hx0]

/-- Formula for `deriv InformationTheory.binEntropyBase2` on $(0, 1)$ (`NAW.tex:255, 272-293`):
$h'(x) = \log_2\!\left(\frac{1 - x}{x}\right)$. -/
theorem deriv_binEntropyBase2_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv InformationTheory.binEntropyBase2 x = Real.logb 2 ((1 - x) / x) :=
  (hasDerivAt_binEntropyBase2 hx).deriv

/-- Continuity of $h'$ on $(0, 1)$ (Figure 3, `NAW.tex:255`). -/
theorem continuousOn_deriv_binEntropyBase2 :
    ContinuousOn (deriv InformationTheory.binEntropyBase2) (Ioo 0 1) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.logb 2 ((1 - x) / x)) (Ioo 0 1) := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hdiv : (1 - x) / x ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx.2.ne') hx0
    simp only [Real.logb]
    have hsubdiv : ContinuousAt (fun t : ℝ ↦ (1 - t) / t) x :=
      (continuousAt_const.sub continuousAt_id).div continuousAt_id hx0
    have hlog : ContinuousAt (fun t : ℝ ↦ Real.log ((1 - t) / t)) x :=
      ContinuousAt.comp (g := Real.log) (f := fun t : ℝ ↦ (1 - t) / t)
        (Real.continuousAt_log hdiv) hsubdiv
    exact (hlog.div_const (Real.log 2)).continuousWithinAt
  exact hcont.congr fun x hx ↦ deriv_binEntropyBase2_eq hx

/-- Strict decrease of $h'$ on $(0, 1)$ (Figure 3, `NAW.tex:255`). -/
theorem strictAntiOn_deriv_binEntropyBase2 :
    StrictAntiOn (deriv InformationTheory.binEntropyBase2) (Ioo 0 1) := by
  intro x hx y hy hxy
  rw [deriv_binEntropyBase2_eq hx, deriv_binEntropyBase2_eq hy]
  have hy_pos : 0 < (1 - y) / y := div_pos (sub_pos.mpr hy.2) hy.1
  have hlt : (1 - y) / y < (1 - x) / x := by
    rw [div_lt_div_iff₀ hy.1 hx.1]
    nlinarith
  exact Real.logb_lt_logb (by norm_num) hy_pos hlt

/-- Vertical-tangent asymptote $h'(x) \to +\infty$ as $x \to 0^+$ (Figure 3,
`NAW.tex:255`). -/
theorem tendsto_deriv_binEntropyBase2_nhdsGT_zero :
    Tendsto (deriv InformationTheory.binEntropyBase2) (nhdsWithin 0 (Ioi 0)) atTop := by
  have hev : (fun x : ℝ ↦ (Real.log (1 - x) - Real.log x) / Real.log 2) =ᶠ[nhdsWithin 0 (Ioi 0)]
      deriv InformationTheory.binEntropyBase2 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
    rw [deriv_binEntropyBase2_eq hx, Real.logb, Real.log_div (sub_ne_zero.mpr hx.2.ne') hx.1.ne']
  refine Tendsto.congr' hev ?_
  have h1 : Tendsto (fun x : ℝ ↦ Real.log (1 - x)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hsub : Tendsto (fun x : ℝ ↦ 1 - x) (nhdsWithin 0 (Ioi 0)) (𝓝 (1 - 0)) :=
      ((continuous_const.sub continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
    have hlog := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
      (by simpa using hsub : Tendsto (fun x : ℝ ↦ 1 - x) (nhdsWithin 0 (Ioi 0)) (𝓝 1))
    simpa [Real.log_one, Function.comp_def] using hlog
  have h2 : Tendsto (fun x : ℝ ↦ -Real.log x) (nhdsWithin 0 (Ioi 0)) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hsum : Tendsto (fun x : ℝ ↦ Real.log (1 - x) - Real.log x)
      (nhdsWithin 0 (Ioi 0)) atTop := by
    simpa [sub_eq_add_neg] using h1.add_atTop h2
  exact hsum.atTop_div_const (Real.log_pos (by norm_num))

end Papers.arxiv_2306_12351
