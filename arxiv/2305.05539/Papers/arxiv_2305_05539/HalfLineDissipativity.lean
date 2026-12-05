module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi C. Huang, "Rellich Inequality via Radial
   Dissipativity", arXiv:2305.05539 (v1), https://arxiv.org/abs/2305.05539. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.HalfLineRellich.Hardy
public import PaperLib.Analysis.Sobolev.HalfLineRellich.Rellich
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Weighted Half-Line Radial Dissipativity and Sharpness

This module formalizes under standard Lean axioms the one-dimensional weighted radial
dissipativity identities, Euclidean radial-Laplacian change-of-dimension formulas, combined
radial-Laplacian pairing identities, and dimensional sharpness witnesses underlying the radial-angle
proof of the Rellich inequality.

## Main declarations

- `Papers.arxiv_2305_05539.re_weightedHalfLineInner_deriv_self`,
  `Papers.arxiv_2305_05539.re_weightedHalfLineInner_deriv_self_nonpos`,
  `Papers.arxiv_2305_05539.re_weightedHalfLineInner_deriv_testFunction_nonpos`,
  `Papers.arxiv_2305_05539.exists_testFunction_re_weightedHalfLineInner_deriv_pos`.
- `Papers.arxiv_2305_05539.re_weightedHalfLineInner_inv_deriv_inv_sq`,
  `Papers.arxiv_2305_05539.re_weightedHalfLineInner_inv_deriv_inv_sq_nonpos`,
  `Papers.arxiv_2305_05539.exists_testFunction_re_weightedHalfLineInner_inv_deriv_inv_sq_pos`.
- `Papers.arxiv_2305_05539.weightedHalfLineInner_weightedRadialLaplacian_self`,
  `Papers.arxiv_2305_05539.re_weightedHalfLineInner_weightedRadialLaplacian_self`,
  `Papers.arxiv_2305_05539.re_weightedHalfLineInner_shifted_radialLaplacian_inv_sq`,
  `Papers.arxiv_2305_05539.laplacian_comp_norm_eq_weightedRadialLaplacian`,
  `Papers.arxiv_2305_05539.re_integral_inner_laplacian_comp_norm`,
  `Papers.arxiv_2305_05539.re_integral_inner_laplacian_comp_norm_nonpos`.
- `Papers.arxiv_2305_05539.weightedRadialLaplacian_sub_one_eq_shifted_add`,
  `Papers.arxiv_2305_05539.re_weightedHalfLineInner_radialLaplacian_inv_sq`,
  `Papers.arxiv_2305_05539.re_weightedHalfLineInner_radialLaplacian_inv_sq_nonpos`,
  `Papers.arxiv_2305_05539.re_weightedHalfLineInner_radialLaplacian_inv_sq_eq_rellichConst`,
  `Papers.arxiv_2305_05539.exists_testFunction_fin_three_halfLine_pairing_pos`.

## Source correspondence

- `Hua-RellichRadialDissipa.ltx` (`arXiv:2305.05539v1`), Section 2:
  - Lines 397--399 and Remark 2.2 (line 417): dissipativity of $\frac{\mathrm{d}}{\mathrm{d}r}$ in
    $L^2(\mathbb{R}_+, r^\alpha\,\mathrm{d}r)$ for $\alpha \ge 0$ and sharpness for $\alpha < 0$.
  - Line 401: first radial pairing inequality
    $\mathrm{Re}\langle r^{-1}\partial_r g, r^{-2} g\rangle_{L_{n-1}^2(\mathbb{R}_+)} \le 0$ for
    $n \ge 4$, together with sharpness for $n < 4$.
  - Lines 402--406: dissipativity of $\partial_r^2 + \frac{(n - 2) - 1}{r}\partial_r$ in
    $L^2(\mathbb{R}_+, r^{(n - 2) - 1}\,\mathrm{d}r)$ and its identification with the Euclidean
    Laplacian on $\mathbb{R}^{n - 2}$ restricted to radial functions.
  - Lines 400--407 and Equation (1.2): combined half-line radial-Laplacian
    pairing identity, exact remainder-square identity with $\mathbf{R}_n = \frac{n(n - 4)}{4}$, and
    failure of half-line nonpositivity at $n = 3$.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Topology InnerProductSpace Laplacian PaperLib
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal Distributions

namespace Papers.arxiv_2305_05539

section PrivateHelpers

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem continuousOn_rpow_Icc_of_pos {a b : ℝ} (ha : 0 < a) (γ : ℝ) :
    ContinuousOn (fun r : ℝ ↦ r ^ γ) (Icc a b) :=
  ContinuousOn.rpow_const continuousOn_id fun r (hr : r ∈ Icc a b) ↦
    Or.inl (lt_of_lt_of_le ha hr.1).ne'

private theorem zero_jets_of_eventuallyEq_zero {g : ℝ → 𝕜} {r : ℝ} (h : g =ᶠ[𝓝 r] 0) :
    g r = 0 ∧ deriv g r = 0 ∧ iteratedDeriv 2 g r = 0 := by
  refine ⟨h.eq_of_nhds, by simpa using h.deriv_eq, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd : deriv g =ᶠ[𝓝 r] (0 : ℝ → 𝕜) := h.deriv.trans (Eventually.of_forall fun _ ↦ by simp)
  simpa using hd.deriv_eq

private theorem hasDerivAt_im_conj_mul {u v : ℝ → 𝕜} {u' v' : 𝕜} {r : ℝ}
    (hu : HasDerivAt u u' r) (hv : HasDerivAt v v' r) :
    HasDerivAt (fun t ↦ RCLike.im (conj (u t) * v t))
      (RCLike.im (conj u' * v r) + RCLike.im (conj (u r) * v')) r := by
  have hfun : (fun t ↦ RCLike.im (conj (u t) * v t)) =
      fun t ↦ RCLike.re (u t) * RCLike.im (v t) - RCLike.im (u t) * RCLike.re (v t) := by
    ext t; simp [RCLike.mul_im, RCLike.conj_im]; ring
  rw [hfun]
  have hure : HasDerivAt (fun t ↦ RCLike.re (u t)) (RCLike.re u') r := by
    simpa only [Function.comp_def, RCLike.reCLM_apply] using
      RCLike.reCLM.hasFDerivAt.comp_hasDerivAt r hu
  have huim : HasDerivAt (fun t ↦ RCLike.im (u t)) (RCLike.im u') r := by
    simpa only [Function.comp_def, RCLike.imCLM_apply] using
      RCLike.imCLM.hasFDerivAt.comp_hasDerivAt r hu
  have hvre : HasDerivAt (fun t ↦ RCLike.re (v t)) (RCLike.re v') r := by
    simpa only [Function.comp_def, RCLike.reCLM_apply] using
      RCLike.reCLM.hasFDerivAt.comp_hasDerivAt r hv
  have hvim : HasDerivAt (fun t ↦ RCLike.im (v t)) (RCLike.im v') r := by
    simpa only [Function.comp_def, RCLike.imCLM_apply] using
      RCLike.imCLM.hasFDerivAt.comp_hasDerivAt r hv
  convert (hure.mul hvim).sub (huim.mul hvre) using 1
  simp [RCLike.mul_im, RCLike.conj_im]; ring

private theorem integrableOn_weighted_conj_mul_of_outside_Ioo (β : ℝ) {u v : ℝ → 𝕜} {a b : ℝ}
    (ha : 0 < a) (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hzero : ∀ r, r ∉ Ioo a b → u r = 0 ∨ v r = 0) :
    MeasureTheory.IntegrableOn (fun r ↦ (r ^ β) • (conj (u r) * v r)) (Ioi (0 : ℝ)) :=
  MeasureTheory.integrableOn_Ioi_of_continuousOn_Icc_of_outside_Ioo
    ((continuousOn_rpow_Icc_of_pos ha β).smul
      ((RCLike.conjCLE.continuous.comp_continuousOn hu).mul hv))
    fun r hr ↦ (hzero r hr).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])

private theorem weightedHalfLineInner_inv_smul_inv_sq_smul (β : ℝ) (u v : ℝ → 𝕜) :
    MeasureTheory.weightedHalfLineInner β (fun r ↦ r⁻¹ • u r) (fun r ↦ (r ^ 2)⁻¹ • v r) =
      MeasureTheory.weightedHalfLineInner (β - 3) u v := by
  rw [MeasureTheory.weightedHalfLineInner_def, MeasureTheory.weightedHalfLineInner_def]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := hr
  have hrpow : r ^ (β - 3) = r ^ β * r⁻¹ * (r ^ 2)⁻¹ := by
    rw [show β - 3 = β - (3 : ℕ) by norm_num, Real.rpow_sub hr0, Real.rpow_natCast]
    field_simp [hr0.ne']
  rw [hrpow, RCLike.real_smul_eq_coe_mul (r⁻¹), RCLike.real_smul_eq_coe_mul ((r ^ 2)⁻¹),
    RingHom.map_mul, RCLike.conj_ofReal, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul]
  push_cast; ring

private theorem weightedHalfLineInner_inv_sq_smul_right (β : ℝ) (u v : ℝ → 𝕜) :
    MeasureTheory.weightedHalfLineInner β u (fun r ↦ (r ^ 2)⁻¹ • v r) =
      MeasureTheory.weightedHalfLineInner (β - 2) u v := by
  rw [MeasureTheory.weightedHalfLineInner_def, MeasureTheory.weightedHalfLineInner_def]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := hr
  have hrpow : r ^ (β - 2) = r ^ β * (r ^ 2)⁻¹ := by
    rw [show β - 2 = β - (2 : ℕ) by norm_num, Real.rpow_sub hr0, Real.rpow_natCast]
    field_simp [hr0.ne']
  rw [hrpow, RCLike.real_smul_eq_coe_mul ((r ^ 2)⁻¹), RCLike.real_smul_eq_coe_mul,
    RCLike.real_smul_eq_coe_mul]
  push_cast; ring

private theorem comp_norm_eventuallyEq_zero {m : ℕ} {g : ℝ → 𝕜}
    (ht : tsupport g ⊆ Set.Ioi (0 : ℝ)) :
    (fun z : EuclideanSpace ℝ (Fin m) ↦ g ‖z‖) =ᶠ[𝓝 0] 0 := by
  have h0 : (0 : ℝ) ∉ tsupport g := fun hmem ↦ lt_irrefl (0 : ℝ) (ht hmem)
  have hnorm0 : Tendsto (fun z : EuclideanSpace ℝ (Fin m) ↦ ‖z‖) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, norm_zero] using
      continuous_norm.continuousAt (x := (0 : EuclideanSpace ℝ (Fin m)))
  exact hnorm0.eventually (notMem_tsupport_iff_eventuallyEq.mp h0)

end PrivateHelpers

/-! ### First-order weighted radial dissipativity -/

section FirstOrderDissipativity

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Exact weighted integration-by-parts identity for $\frac{\mathrm{d}}{\mathrm{d}r}$ in
$L^2(\mathbb{R}_+, r^\alpha\,\mathrm{d}r)$: for every $\alpha \in \mathbb{R}$ and every $C^1$
compactly supported map $g : \mathbb{R} \to \mathbb{K}$ with closed support in $(0, \infty)$,
$\mathrm{Re}\langle g', g\rangle_{L_\alpha^2} = -\frac{\alpha}{2}\|g\|_{L_{\alpha - 1}^2}^2$. -/
theorem re_weightedHalfLineInner_deriv_self (α : ℝ) {g : ℝ → 𝕜}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g)
    (ht : tsupport g ⊆ Set.Ioi (0 : ℝ)) :
    RCLike.re (MeasureTheory.weightedHalfLineInner α (deriv g) g) =
      -(α / 2) * MeasureTheory.weightedHalfLineNorm (α - 1) g ^ 2 := by
  obtain ⟨a, b, ha, _, hzero⟩ :=
    MeasureTheory.exists_pos_Ioo_eventuallyEq_zero_of_tsupport_subset_Ioi hsupp ht
  have hint := integrableOn_weighted_conj_mul_of_outside_Ioo α ha
    hg.continuous.continuousOn (hg.continuous_deriv le_rfl).continuousOn
    fun r hr ↦ Or.inl (hzero r hr).eq_of_nhds
  rw [MeasureTheory.re_weightedHalfLineInner_symm hint,
    MeasureTheory.re_weightedHalfLineInner_of_integrableOn hint,
    MeasureTheory.weightedHalfLineNorm_sq]
  have hibp := MeasureTheory.integral_two_mul_re_conj_mul_deriv_rpow_eq hg hsupp ht α
  have hhalf : (∫ r in Ioi (0 : ℝ), RCLike.re (conj (g r) * deriv g r) * r ^ α) =
      (1 / 2 : ℝ) * ∫ r in Ioi (0 : ℝ), 2 * RCLike.re (conj (g r) * deriv g r) * r ^ α := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hhalf, hibp]; ring

/-- Test-function specialization of `re_weightedHalfLineInner_deriv_self` on
`𝓓(⟨Set.Ioi 0, isOpen_Ioi⟩, 𝕜)`. -/
theorem re_weightedHalfLineInner_deriv_testFunction (α : ℝ)
    (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, 𝕜)) :
    RCLike.re (MeasureTheory.weightedHalfLineInner α (deriv g) g) =
      -(α / 2) * MeasureTheory.weightedHalfLineNorm (α - 1) g ^ 2 :=
  re_weightedHalfLineInner_deriv_self α (g.contDiff.of_le (by simp))
    g.hasCompactSupport g.tsupport_subset

/-- Dissipativity of $\frac{\mathrm{d}}{\mathrm{d}r}$ in $L^2(\mathbb{R}_+, r^\alpha\,\mathrm{d}r)$
for $\alpha \ge 0$: for every $C^1$ compactly supported map $g$ in $(0, \infty)$,
$\mathrm{Re}\langle g', g\rangle_{L_\alpha^2} \le 0$. -/
theorem re_weightedHalfLineInner_deriv_self_nonpos {α : ℝ} (hα : 0 ≤ α) {g : ℝ → 𝕜}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g)
    (ht : tsupport g ⊆ Set.Ioi (0 : ℝ)) :
    RCLike.re (MeasureTheory.weightedHalfLineInner α (deriv g) g) ≤ 0 := by
  rw [re_weightedHalfLineInner_deriv_self α hg hsupp ht]
  linarith [mul_nonneg (div_nonneg hα zero_le_two)
    (sq_nonneg (MeasureTheory.weightedHalfLineNorm (α - 1) g))]

/-- Dissipativity of $\frac{\mathrm{d}}{\mathrm{d}r}$ in $L^2(\mathbb{R}_+, r^\alpha\,\mathrm{d}r)$
for $\alpha \ge 0$ on bundled smooth compactly supported test functions in $(0, \infty)$. -/
theorem re_weightedHalfLineInner_deriv_testFunction_nonpos {α : ℝ} (hα : 0 ≤ α)
    (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, 𝕜)) :
    RCLike.re (MeasureTheory.weightedHalfLineInner α (deriv g) g) ≤ 0 :=
  re_weightedHalfLineInner_deriv_self_nonpos hα (g.contDiff.of_le (by simp))
    g.hasCompactSupport g.tsupport_subset

/-- Sharpness of the weight bound $\alpha \ge 0$ for dissipativity of
$\frac{\mathrm{d}}{\mathrm{d}r}$ in $L^2(\mathbb{R}_+, r^\alpha\,\mathrm{d}r)$: whenever
$\alpha < 0$, there exists a smooth compactly supported real test function $g$ on $(0, \infty)$
with $\mathrm{Re}\langle g', g\rangle_{L_\alpha^2} > 0$. -/
theorem exists_testFunction_re_weightedHalfLineInner_deriv_pos {α : ℝ} (hα : α < 0) :
    ∃ g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ),
      0 < RCLike.re (MeasureTheory.weightedHalfLineInner α (deriv (g : ℝ → ℝ)) g) := by
  obtain ⟨f, hf, hsupp, ht, hpos, _⟩ :=
    MeasureTheory.exists_contDiff_hasCompactSupport_Ioi_pos (α - 1)
  let g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ) := ⟨f, hf, hsupp, ht⟩
  refine ⟨g, ?_⟩
  rw [re_weightedHalfLineInner_deriv_testFunction α g]
  exact mul_pos (by linarith) (pow_pos hpos 2)

/-- Strict dissipativity witness for $\alpha > 0$ on complex-valued test functions: there exists a
smooth compactly supported complex test function $g$ on $(0, \infty)$ such that
$\mathrm{Re}\langle g', g\rangle_{L_\alpha^2} < 0$. -/
theorem exists_testFunction_re_weightedHalfLineInner_deriv_neg {α : ℝ} (hα : 0 < α) :
    ∃ g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ),
      RCLike.re (MeasureTheory.weightedHalfLineInner α (deriv (g : ℝ → ℂ)) g) < 0 := by
  obtain ⟨f, hf, hsupp, ht, hpos, _⟩ :=
    MeasureTheory.exists_contDiff_hasCompactSupport_Ioi_pos (α - 1)
  let fc : ℝ → ℂ := fun r ↦ (f r : ℂ)
  let g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ) :=
    ⟨fc, Complex.ofRealCLM.contDiff.comp hf, hsupp.comp_left Complex.ofReal_zero,
      (tsupport_comp_subset Complex.ofReal_zero f).trans ht⟩
  refine ⟨g, ?_⟩
  rw [re_weightedHalfLineInner_deriv_testFunction α g]
  have hnorm : MeasureTheory.weightedHalfLineNorm (α - 1) (g : ℝ → ℂ) =
      MeasureTheory.weightedHalfLineNorm (α - 1) f := by
    rw [MeasureTheory.weightedHalfLineNorm_def, MeasureTheory.weightedHalfLineNorm_def]
    congr 1
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
      have hg_coe : (g : ℝ → ℂ) r = fc r := rfl
      rw [hg_coe]
      simp [fc, Complex.norm_real]
  rw [hnorm]
  linarith [mul_pos (half_pos hα) (pow_pos hpos 2)]

end FirstOrderDissipativity

/-! ### Shifted first-order radial pairing in dimension $n$ -/

section ShiftedFirstOrderPairing

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Exact weighted radial pairing identity for $\langle r^{-1} g', r^{-2} g\rangle_{L_{n - 1}^2}$:
for every $n \in \mathbb{N}$ and every $C^1$ compactly supported map $g$ in $(0, \infty)$,
$\mathrm{Re}\langle r^{-1} g', r^{-2} g\rangle_{L_{n - 1}^2} =
-\frac{n - 4}{2}\|g\|_{L_{n - 5}^2}^2$. -/
theorem re_weightedHalfLineInner_inv_deriv_inv_sq (n : ℕ) {g : ℝ → 𝕜}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g)
    (ht : tsupport g ⊆ Set.Ioi (0 : ℝ)) :
    RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
      (fun r ↦ r⁻¹ • deriv g r) (fun r ↦ (r ^ 2)⁻¹ • g r)) =
      -(((n : ℝ) - 4) / 2) * MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 5) g ^ 2 := by
  rw [weightedHalfLineInner_inv_smul_inv_sq_smul,
    show ((n : ℝ) - 1) - 3 = (n : ℝ) - 4 by ring,
    re_weightedHalfLineInner_deriv_self ((n : ℝ) - 4) hg hsupp ht,
    show ((n : ℝ) - 4) - 1 = (n : ℝ) - 5 by ring]

/-- Test-function specialization of `re_weightedHalfLineInner_inv_deriv_inv_sq`. -/
theorem re_weightedHalfLineInner_inv_deriv_inv_sq_testFunction (n : ℕ)
    (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, 𝕜)) :
    RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
      (fun r ↦ r⁻¹ • deriv g r) (fun r ↦ (r ^ 2)⁻¹ • g r)) =
      -(((n : ℝ) - 4) / 2) * MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 5) g ^ 2 :=
  re_weightedHalfLineInner_inv_deriv_inv_sq n (g.contDiff.of_le (by simp))
    g.hasCompactSupport g.tsupport_subset

/-- First radial pairing inequality on the half line: for $n \ge 4$ and any $C^1$ compactly
supported map $g$ in $(0, \infty)$,
$\mathrm{Re}\langle r^{-1} g', r^{-2} g\rangle_{L_{n - 1}^2} \le 0$. -/
theorem re_weightedHalfLineInner_inv_deriv_inv_sq_nonpos {n : ℕ} (hn : 4 ≤ n) {g : ℝ → 𝕜}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g)
    (ht : tsupport g ⊆ Set.Ioi (0 : ℝ)) :
    RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
      (fun r ↦ r⁻¹ • deriv g r) (fun r ↦ (r ^ 2)⁻¹ • g r)) ≤ 0 := by
  rw [weightedHalfLineInner_inv_smul_inv_sq_smul]
  have hn_cast : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact re_weightedHalfLineInner_deriv_self_nonpos (by linarith) hg hsupp ht

/-- Test-function specialization of `re_weightedHalfLineInner_inv_deriv_inv_sq_nonpos` for
$n \ge 4$. -/
theorem re_weightedHalfLineInner_inv_deriv_inv_sq_testFunction_nonpos {n : ℕ} (hn : 4 ≤ n)
    (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, 𝕜)) :
    RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
      (fun r ↦ r⁻¹ • deriv g r) (fun r ↦ (r ^ 2)⁻¹ • g r)) ≤ 0 :=
  re_weightedHalfLineInner_inv_deriv_inv_sq_nonpos hn (g.contDiff.of_le (by simp))
    g.hasCompactSupport g.tsupport_subset

/-- Sharpness of $n \ge 4$ in `re_weightedHalfLineInner_inv_deriv_inv_sq_nonpos`: whenever
$n < 4$, there exists a smooth compactly supported real test function $g$ on $(0, \infty)$ such
that $\mathrm{Re}\langle r^{-1} g', r^{-2} g\rangle_{L_{n - 1}^2} > 0$. -/
theorem exists_testFunction_re_weightedHalfLineInner_inv_deriv_inv_sq_pos {n : ℕ} (hn : n < 4) :
    ∃ g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ),
      0 < RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
        (fun r ↦ r⁻¹ • deriv (g : ℝ → ℝ) r) (fun r ↦ (r ^ 2)⁻¹ • (g : ℝ → ℝ) r)) := by
  have hn_cast : (n : ℝ) < (4 : ℝ) := by exact_mod_cast hn
  obtain ⟨g, hg⟩ :=
    exists_testFunction_re_weightedHalfLineInner_deriv_pos (α := (n : ℝ) - 4) (by linarith)
  refine ⟨g, ?_⟩
  rw [weightedHalfLineInner_inv_smul_inv_sq_smul, show ((n : ℝ) - 1) - 3 = (n : ℝ) - 4 by ring]
  exact hg

end ShiftedFirstOrderPairing

/-! ### Second-order radial dissipativity and Euclidean change-of-dimension -/

section SecondOrderAndChangeOfDimension

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Exact Hermitian pairing identity for the weighted radial operator
$\mathfrak{L}_\beta g(r) = g''(r) + \frac{\beta}{r} g'(r)$ in
$L^2(\mathbb{R}_+, r^\beta\,\mathrm{d}r)$: for every $\beta \in \mathbb{R}$ and every $C^2$
compactly supported map $g$ in $(0, \infty)$,
$\langle \mathfrak{L}_\beta g, g\rangle_{L_\beta^2} = -\|g'\|_{L_\beta^2}^2$. -/
theorem weightedHalfLineInner_weightedRadialLaplacian_self (β : ℝ) {g : ℝ → 𝕜}
    (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g)
    (ht : tsupport g ⊆ Set.Ioi (0 : ℝ)) :
    MeasureTheory.weightedHalfLineInner β (MeasureTheory.weightedRadialLaplacian β g) g =
      -((MeasureTheory.weightedHalfLineNorm β (deriv g) ^ 2 : ℝ) : 𝕜) := by
  obtain ⟨a, b, ha, hab, hzero⟩ :=
    MeasureTheory.exists_pos_Ioo_eventuallyEq_zero_of_tsupport_subset_Ioi hsupp ht
  have hg0 : ∀ r, r ∉ Ioo a b → g r = 0 ∧ deriv g r = 0 ∧ iteratedDeriv 2 g r = 0 :=
    fun r hr ↦ zero_jets_of_eventuallyEq_zero (hzero r hr)
  have hdg1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv (n := 1)).mp hg |>.2.2
  have hc_L : ContinuousOn (MeasureTheory.weightedRadialLaplacian β g) (Icc a b) := by
    rw [MeasureTheory.weightedRadialLaplacian_def]
    exact (hg.continuous_iteratedDeriv 2 le_rfl).continuousOn.add
      ((continuousOn_const.div continuousOn_id fun r (hr : r ∈ Icc a b) ↦
        (lt_of_lt_of_le ha hr.1).ne').smul hdg1.continuous.continuousOn)
  have hint := integrableOn_weighted_conj_mul_of_outside_Ioo β ha hc_L hg.continuous.continuousOn
    fun r hr ↦ Or.inr (hg0 r hr).1
  refine RCLike.ext ?_ ?_
  · rw [MeasureTheory.re_weightedHalfLineInner_of_integrableOn hint, map_neg, RCLike.ofReal_re,
      MeasureTheory.weightedHalfLineNorm_sq]
    let Φ : ℝ → ℝ := fun r ↦ RCLike.re (conj (deriv g r) * g r) * r ^ β
    let ψ₁ : ℝ → ℝ :=
      fun r ↦ RCLike.re (conj (MeasureTheory.weightedRadialLaplacian β g r) * g r) * r ^ β
    let ψ₂ : ℝ → ℝ := fun r ↦ ‖deriv g r‖ ^ 2 * r ^ β
    have hc_ψ₁ : ContinuousOn ψ₁ (Icc a b) :=
      (RCLike.reCLM.continuous.comp_continuousOn
        ((RCLike.conjCLE.continuous.comp_continuousOn hc_L).mul hg.continuous.continuousOn)).mul
        (continuousOn_rpow_Icc_of_pos ha β)
    have hc_ψ₂ : ContinuousOn ψ₂ (Icc a b) :=
      ((hdg1.continuous.norm.pow 2).continuousOn).mul (continuousOn_rpow_Icc_of_pos ha β)
    have hi_ψ₁ := MeasureTheory.integrableOn_Ioi_of_continuousOn_Icc_of_outside_Ioo hc_ψ₁
      fun r hr ↦ by simp [ψ₁, (hg0 r hr).1]
    have hi_ψ₂ := MeasureTheory.integrableOn_Ioi_of_continuousOn_Icc_of_outside_Ioo hc_ψ₂
      fun r hr ↦ by simp [ψ₂, (hg0 r hr).2.1]
    have hftc := (MeasureTheory.setIntegral_Ioi_eq_zero_of_hasDerivAt_of_outside_Ioo
      (Φ := Φ) (ψ := ψ₁ + ψ₂) ha hab.le
      (by simp [Φ, (hg0 a (by simp)).1]) (by simp [Φ, (hg0 b (by simp)).1])
      (fun r hr ↦ by simp [ψ₁, ψ₂, (hg0 r hr).1, (hg0 r hr).2.1]) (hc_ψ₁.add hc_ψ₂)
      (fun r hr ↦ by
        have hr_pos : 0 < r := lt_of_lt_of_le ha hr.1
        have hd_g := ((hg.of_le one_le_two).differentiable one_ne_zero r).hasDerivAt
        have hd_dg : HasDerivAt (deriv g) (iteratedDeriv 2 g r) r := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          exact (hdg1.differentiable one_ne_zero r).hasDerivAt
        convert (MeasureTheory.hasDerivAt_re_conj_mul hd_dg hd_g).mul
          (Real.hasDerivAt_rpow_const (x := r) (p := β) (Or.inl hr_pos.ne')) using 1
        dsimp only [Pi.add_apply, ψ₁, ψ₂]
        have hr1 : r ^ (β - 1) = r ^ β / r := by
          rw [show β - 1 = β - (1 : ℕ) by norm_num, Real.rpow_sub hr_pos, Real.rpow_natCast,
            pow_one]
        have hnorm : RCLike.re (conj (deriv g r) * deriv g r) = ‖deriv g r‖ ^ 2 := by
          simp [RCLike.norm_sq_eq_def, RCLike.mul_re, RCLike.conj_im]
        have hre_smul : RCLike.re (conj ((β / r) • deriv g r) * g r) =
            (β / r) * RCLike.re (conj (deriv g r) * g r) := by
          rw [RCLike.real_smul_eq_coe_mul, RingHom.map_mul, RCLike.conj_ofReal, mul_assoc,
            ← RCLike.real_smul_eq_coe_mul, RCLike.smul_re]
        rw [MeasureTheory.weightedRadialLaplacian_apply, map_add, add_mul, map_add, hre_smul,
          hr1, hnorm]
        field_simp [hr_pos.ne']; ring)).2
    have hadd := MeasureTheory.integral_add hi_ψ₁ hi_ψ₂
    dsimp only [Pi.add_apply] at hftc hadd
    rw [hadd] at hftc
    change ∫ r in Ioi (0 : ℝ), ψ₁ r = -(∫ r in Ioi (0 : ℝ), ψ₂ r)
    linarith
  · rw [map_neg, RCLike.ofReal_im, neg_zero, MeasureTheory.weightedHalfLineInner_def]
    have him_comm := RCLike.imCLM.integral_comp_comm hint
    dsimp only [Function.comp_def, RCLike.imCLM_apply] at him_comm
    rw [← him_comm]
    let Φ : ℝ → ℝ := fun r ↦ RCLike.im (conj (deriv g r) * g r) * r ^ β
    let ψ : ℝ → ℝ :=
      fun r ↦ (r ^ β) * RCLike.im (conj (MeasureTheory.weightedRadialLaplacian β g r) * g r)
    have hcongr : (∫ r in Ioi (0 : ℝ),
        RCLike.im ((r ^ β) • (conj (MeasureTheory.weightedRadialLaplacian β g r) * g r))) =
        ∫ r in Ioi (0 : ℝ), ψ r :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by rw [RCLike.smul_im]
    rw [hcongr]
    have hc_ψ : ContinuousOn ψ (Icc a b) :=
      (continuousOn_rpow_Icc_of_pos ha β).mul
        (RCLike.imCLM.continuous.comp_continuousOn
          ((RCLike.conjCLE.continuous.comp_continuousOn hc_L).mul hg.continuous.continuousOn))
    exact (MeasureTheory.setIntegral_Ioi_eq_zero_of_hasDerivAt_of_outside_Ioo
      (Φ := Φ) (ψ := ψ) ha hab.le
      (by simp [Φ, (hg0 a (by simp)).1]) (by simp [Φ, (hg0 b (by simp)).1])
      (fun r hr ↦ by simp [ψ, (hg0 r hr).1]) hc_ψ
      (fun r hr ↦ by
        have hr_pos : 0 < r := lt_of_lt_of_le ha hr.1
        have hd_g := ((hg.of_le one_le_two).differentiable one_ne_zero r).hasDerivAt
        have hd_dg : HasDerivAt (deriv g) (iteratedDeriv 2 g r) r := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          exact (hdg1.differentiable one_ne_zero r).hasDerivAt
        convert (hasDerivAt_im_conj_mul hd_dg hd_g).mul
          (Real.hasDerivAt_rpow_const (x := r) (p := β) (Or.inl hr_pos.ne')) using 1
        dsimp only [ψ]
        have hr1 : r ^ (β - 1) = r ^ β / r := by
          rw [show β - 1 = β - (1 : ℕ) by norm_num, Real.rpow_sub hr_pos, Real.rpow_natCast,
            pow_one]
        have him_self : RCLike.im (conj (deriv g r) * deriv g r) = 0 := by
          simp [RCLike.mul_im, RCLike.conj_im]; ring
        have him_smul : RCLike.im (conj ((β / r) • deriv g r) * g r) =
            (β / r) * RCLike.im (conj (deriv g r) * g r) := by
          rw [RCLike.real_smul_eq_coe_mul, RingHom.map_mul, RCLike.conj_ofReal, mul_assoc,
            ← RCLike.real_smul_eq_coe_mul, RCLike.smul_im]
        rw [MeasureTheory.weightedRadialLaplacian_apply, map_add, add_mul, map_add, him_smul,
          hr1, him_self]
        field_simp [hr_pos.ne']; ring)).2

/-- Test-function specialization of `weightedHalfLineInner_weightedRadialLaplacian_self`. -/
theorem weightedHalfLineInner_weightedRadialLaplacian_testFunction (β : ℝ)
    (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, 𝕜)) :
    MeasureTheory.weightedHalfLineInner β (MeasureTheory.weightedRadialLaplacian β g) g =
      -((MeasureTheory.weightedHalfLineNorm β (deriv g) ^ 2 : ℝ) : 𝕜) :=
  weightedHalfLineInner_weightedRadialLaplacian_self β (g.contDiff.of_le (by simp))
    g.hasCompactSupport g.tsupport_subset

/-- Real-part dissipativity identity
$\mathrm{Re}\langle \mathfrak{L}_\beta g, g\rangle_{L_\beta^2} = -\|g'\|_{L_\beta^2}^2$ for $C^2$
compactly supported maps in $(0, \infty)$. -/
theorem re_weightedHalfLineInner_weightedRadialLaplacian_self (β : ℝ) {g : ℝ → 𝕜}
    (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g)
    (ht : tsupport g ⊆ Set.Ioi (0 : ℝ)) :
    RCLike.re (MeasureTheory.weightedHalfLineInner β
      (MeasureTheory.weightedRadialLaplacian β g) g) =
      -MeasureTheory.weightedHalfLineNorm β (deriv g) ^ 2 := by
  rw [weightedHalfLineInner_weightedRadialLaplacian_self β hg hsupp ht, map_neg, RCLike.ofReal_re]

/-- Test-function specialization of `re_weightedHalfLineInner_weightedRadialLaplacian_self`. -/
theorem re_weightedHalfLineInner_weightedRadialLaplacian_testFunction (β : ℝ)
    (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, 𝕜)) :
    RCLike.re (MeasureTheory.weightedHalfLineInner β
      (MeasureTheory.weightedRadialLaplacian β g) g) =
      -MeasureTheory.weightedHalfLineNorm β (deriv g) ^ 2 :=
  re_weightedHalfLineInner_weightedRadialLaplacian_self β (g.contDiff.of_le (by simp))
    g.hasCompactSupport g.tsupport_subset

/-- Dissipativity inequality $\mathrm{Re}\langle \mathfrak{L}_\beta g, g\rangle_{L_\beta^2} \le 0$
for every $\beta \in \mathbb{R}$ and every $C^2$ compactly supported map $g$ in $(0, \infty)$. -/
theorem re_weightedHalfLineInner_weightedRadialLaplacian_self_nonpos (β : ℝ) {g : ℝ → 𝕜}
    (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g)
    (ht : tsupport g ⊆ Set.Ioi (0 : ℝ)) :
    RCLike.re (MeasureTheory.weightedHalfLineInner β
      (MeasureTheory.weightedRadialLaplacian β g) g) ≤ 0 := by
  rw [re_weightedHalfLineInner_weightedRadialLaplacian_self β hg hsupp ht]
  linarith [sq_nonneg (MeasureTheory.weightedHalfLineNorm β (deriv g))]

/-- Test-function specialization of
`re_weightedHalfLineInner_weightedRadialLaplacian_self_nonpos`. -/
theorem re_weightedHalfLineInner_weightedRadialLaplacian_testFunction_nonpos (β : ℝ)
    (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, 𝕜)) :
    RCLike.re (MeasureTheory.weightedHalfLineInner β
      (MeasureTheory.weightedRadialLaplacian β g) g) ≤ 0 :=
  re_weightedHalfLineInner_weightedRadialLaplacian_self_nonpos β (g.contDiff.of_le (by simp))
    g.hasCompactSupport g.tsupport_subset

/-- Exact shifted radial-Laplacian pairing identity in dimension $n$: for every $n \in \mathbb{N}$
and every $C^2$ compactly supported map $g$ in $(0, \infty)$,
$\mathrm{Re}\left\langle \left(\partial_r^2 + \frac{(n - 2) - 1}{r}\partial_r\right) g,
\frac{g}{r^2}\right\rangle_{L_{n - 1}^2} = -\|g'\|_{L_{(n - 2) - 1}^2}^2$. -/
theorem re_weightedHalfLineInner_shifted_radialLaplacian_inv_sq (n : ℕ) {g : ℝ → 𝕜}
    (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g)
    (ht : tsupport g ⊆ Set.Ioi (0 : ℝ)) :
    RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
      (MeasureTheory.weightedRadialLaplacian (((n : ℝ) - 2) - 1) g)
      (fun r ↦ (r ^ 2)⁻¹ • g r)) =
      -MeasureTheory.weightedHalfLineNorm (((n : ℝ) - 2) - 1) (deriv g) ^ 2 := by
  rw [weightedHalfLineInner_inv_sq_smul_right,
    show ((n : ℝ) - 1) - 2 = ((n : ℝ) - 2) - 1 by ring,
    re_weightedHalfLineInner_weightedRadialLaplacian_self (((n : ℝ) - 2) - 1) hg hsupp ht]

/-- Test-function specialization of `re_weightedHalfLineInner_shifted_radialLaplacian_inv_sq`. -/
theorem re_weightedHalfLineInner_shifted_radialLaplacian_inv_sq_testFunction (n : ℕ)
    (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, 𝕜)) :
    RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
      (MeasureTheory.weightedRadialLaplacian (((n : ℝ) - 2) - 1) g)
      (fun r ↦ (r ^ 2)⁻¹ • g r)) =
      -MeasureTheory.weightedHalfLineNorm (((n : ℝ) - 2) - 1) (deriv g) ^ 2 :=
  re_weightedHalfLineInner_shifted_radialLaplacian_inv_sq n (g.contDiff.of_le (by simp))
    g.hasCompactSupport g.tsupport_subset

/-- Second radial pairing inequality on the half line: for every $n \in \mathbb{N}$ and every $C^2$
compactly supported map $g$ in $(0, \infty)$,
$\mathrm{Re}\left\langle \left(\partial_r^2 + \frac{(n - 2) - 1}{r}\partial_r\right) g,
\frac{g}{r^2}\right\rangle_{L_{n - 1}^2} \le 0$. -/
theorem re_weightedHalfLineInner_shifted_radialLaplacian_inv_sq_nonpos (n : ℕ) {g : ℝ → 𝕜}
    (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g)
    (ht : tsupport g ⊆ Set.Ioi (0 : ℝ)) :
    RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
      (MeasureTheory.weightedRadialLaplacian (((n : ℝ) - 2) - 1) g)
      (fun r ↦ (r ^ 2)⁻¹ • g r)) ≤ 0 := by
  rw [re_weightedHalfLineInner_shifted_radialLaplacian_inv_sq n hg hsupp ht]
  linarith [sq_nonneg (MeasureTheory.weightedHalfLineNorm (((n : ℝ) - 2) - 1) (deriv g))]

/-- Test-function specialization of
`re_weightedHalfLineInner_shifted_radialLaplacian_inv_sq_nonpos`. -/
theorem re_weightedHalfLineInner_shifted_radialLaplacian_inv_sq_testFunction_nonpos (n : ℕ)
    (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, 𝕜)) :
    RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
      (MeasureTheory.weightedRadialLaplacian (((n : ℝ) - 2) - 1) g)
      (fun r ↦ (r ^ 2)⁻¹ • g r)) ≤ 0 :=
  re_weightedHalfLineInner_shifted_radialLaplacian_inv_sq_nonpos n (g.contDiff.of_le (by simp))
    g.hasCompactSupport g.tsupport_subset

/-- Lifting a $C^k$ radial profile $g : \mathbb{R} \to \mathbb{K}$ supported in $(0, \infty)$ to
$y \mapsto g(\|y\|)$ on $\mathbb{R}^m$ preserves global $C^k$ regularity, including across the
origin. -/
theorem contDiff_comp_norm_of_tsupport_subset_Ioi {m : ℕ} {k : WithTop ℕ∞} {g : ℝ → 𝕜}
    (hg : ContDiff ℝ k g) (ht : tsupport g ⊆ Set.Ioi (0 : ℝ)) :
    ContDiff ℝ k (fun y : EuclideanSpace ℝ (Fin m) ↦ g ‖y‖) := by
  refine contDiff_iff_contDiffAt.mpr fun y ↦ ?_
  rcases eq_or_ne y 0 with rfl | hy
  · exact (contDiffAt_const (c := (0 : 𝕜))).congr_of_eventuallyEq
      (comp_norm_eventuallyEq_zero ht)
  · exact hg.contDiffAt.comp y ((contDiffAt_norm ℝ hy).of_le le_top)

/-- Lifting a compactly supported profile $g : \mathbb{R} \to \mathbb{K}$ with support in
$(0, \infty)$ to $y \mapsto g(\|y\|)$ on $\mathbb{R}^m$ produces a compactly supported map on
$\mathbb{R}^m$. -/
theorem hasCompactSupport_comp_norm_of_tsupport_subset_Ioi {m : ℕ} {g : ℝ → 𝕜}
    (hsupp : HasCompactSupport g) (ht : tsupport g ⊆ Set.Ioi (0 : ℝ)) :
    HasCompactSupport (fun y : EuclideanSpace ℝ (Fin m) ↦ g ‖y‖) := by
  obtain ⟨a, b, _, _, hzero⟩ :=
    MeasureTheory.exists_pos_Ioo_eventuallyEq_zero_of_tsupport_subset_Ioi hsupp ht
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) b) fun y hy ↦ ?_
  rw [Function.mem_support] at hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hy (hzero ‖y‖ fun hm ↦ hlt hm.2.le).eq_of_nhds

/-- For any profile $g : \mathbb{R} \to \mathbb{K}$ with closed support contained in $(0, \infty)$,
the radial lift $y \mapsto g(\|y\|)$ on $\mathbb{R}^m$ has closed support contained in
$\mathbb{R}^m \setminus \{0\}$. -/
theorem tsupport_comp_norm_subset_compl_zero {m : ℕ} {g : ℝ → 𝕜}
    (ht : tsupport g ⊆ Set.Ioi (0 : ℝ)) :
    tsupport (fun y : EuclideanSpace ℝ (Fin m) ↦ g ‖y‖) ⊆
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin m))) := by
  intro y hy
  rw [mem_compl_singleton_iff]
  rintro rfl
  exact notMem_tsupport_iff_eventuallyEq.mpr (comp_norm_eventuallyEq_zero ht) hy

private theorem clm_laplacian_comp_norm (m : ℕ) (l : 𝕜 →L[ℝ] ℝ) {g : ℝ → 𝕜}
    (hg : ContDiff ℝ 2 g) {y : EuclideanSpace ℝ (Fin m)} (hy : y ≠ 0) :
    l (Δ (fun z : EuclideanSpace ℝ (Fin m) ↦ g ‖z‖) y) =
      l (MeasureTheory.weightedRadialLaplacian ((m : ℝ) - 1) g ‖y‖) := by
  have hh : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin m) ↦ g ‖z‖) y :=
    hg.contDiffAt.comp y ((contDiffAt_norm ℝ hy).of_le le_top)
  have hclm := hh.laplacian_CLM_comp_left (l := l)
  dsimp only [Function.comp_def] at hclm
  rw [← hclm]
  have hrad := ((l.contDiff.comp hg).contDiffAt (x := ‖y‖)).laplacian_comp_norm hy
  dsimp only [Function.comp_def] at hrad ⊢
  rw [hrad, finrank_euclideanSpace_fin]
  have hdg1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv (n := 1)).mp hg |>.2.2
  have hd1 : deriv (fun r ↦ l (g r)) = fun r ↦ l (deriv g r) := funext fun r ↦
    (l.hasFDerivAt.comp_hasDerivAt r
      ((hg.of_le one_le_two).differentiable one_ne_zero r).hasDerivAt).deriv
  have hd2 : deriv (deriv (fun r ↦ l (g r))) ‖y‖ = l (iteratedDeriv 2 g ‖y‖) := by
    rw [hd1, iteratedDeriv_succ, iteratedDeriv_one]
    exact (l.hasFDerivAt.comp_hasDerivAt ‖y‖
      (hdg1.differentiable one_ne_zero ‖y‖).hasDerivAt).deriv
  rw [hd2, hd1, MeasureTheory.weightedRadialLaplacian_apply, map_add, map_smul, smul_eq_mul]; ring

/-- Pointwise Euclidean radial Laplacian formula on $\mathbb{R}^m \setminus \{0\}$: for any $C^2$
profile $g : \mathbb{R} \to \mathbb{K}$ and any $y \ne 0$ in `EuclideanSpace ℝ (Fin m)`,
$\Delta(z \mapsto g(\|z\|))(y) = (\mathfrak{L}_{m - 1} g)(\|y\|)$. -/
theorem laplacian_comp_norm_eq_weightedRadialLaplacian (m : ℕ) {g : ℝ → 𝕜}
    (hg : ContDiff ℝ 2 g) {y : EuclideanSpace ℝ (Fin m)} (hy : y ≠ 0) :
    Δ (fun z : EuclideanSpace ℝ (Fin m) ↦ g ‖z‖) y =
      MeasureTheory.weightedRadialLaplacian ((m : ℝ) - 1) g ‖y‖ :=
  RCLike.ext (clm_laplacian_comp_norm m RCLike.reCLM hg hy)
    (clm_laplacian_comp_norm m RCLike.imCLM hg hy)

/-- Change-of-dimension polar-coordinate identity on $\mathbb{R}^m$ ($m \ge 1$): for every $C^2$
profile $g : \mathbb{R} \to \mathbb{K}$ with closed support contained in $(0, \infty)$,
$\int_{\mathbb{R}^m} \langle \Delta(g \circ \|\cdot\|)(y), g(\|y\|)\rangle\,\mathrm{d}y =
|\mathbb{S}^{m - 1}| \langle \mathfrak{L}_{m - 1} g, g\rangle_{L_{m - 1}^2}$. -/
theorem integral_inner_laplacian_comp_norm {m : ℕ} (hm : 1 ≤ m) {g : ℝ → 𝕜}
    (hg : ContDiff ℝ 2 g) (ht : tsupport g ⊆ Set.Ioi (0 : ℝ)) :
    (∫ y : EuclideanSpace ℝ (Fin m),
      ⟪Δ (fun z : EuclideanSpace ℝ (Fin m) ↦ g ‖z‖) y, g ‖y‖⟫_𝕜) =
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin m))).toSphere.real
        Set.univ •
      MeasureTheory.weightedHalfLineInner ((m : ℝ) - 1)
        (MeasureTheory.weightedRadialLaplacian ((m : ℝ) - 1) g) g := by
  let E := EuclideanSpace ℝ (Fin m)
  have hnt : Nontrivial E := ⟨⟨EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ), 0, fun h0 ↦ by
    have h1 : (EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ) : E) ⟨0, hm⟩ = 0 := by rw [h0]; rfl
    simp at h1⟩⟩
  let φ : ℝ → 𝕜 :=
    fun r ↦ conj (MeasureTheory.weightedRadialLaplacian ((m : ℝ) - 1) g r) * g r
  have hpt : ∀ y : E, ⟪Δ (fun z : E ↦ g ‖z‖) y, g ‖y‖⟫_𝕜 = φ ‖y‖ := fun y ↦ by
    rcases eq_or_ne y 0 with rfl | hy
    · have hg0 : g 0 = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ lt_irrefl (0 : ℝ) (ht hmem)
      simp [φ, norm_zero, hg0]
    · rw [laplacian_comp_norm_eq_weightedRadialLaplacian m hg hy, RCLike.inner_apply']
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt),
    MeasureTheory.integral_fun_norm_addHaar (μ := MeasureTheory.volume) φ,
    finrank_euclideanSpace_fin, MeasureTheory.Measure.toSphere_real_apply_univ,
    finrank_euclideanSpace_fin, MeasureTheory.weightedHalfLineInner_def,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
    rw [← Real.rpow_natCast r (m - 1), Nat.cast_sub hm, Nat.cast_one]

/-- Real-part change-of-dimension identity on $\mathbb{R}^m$ ($m \ge 1$) relating the Euclidean
Laplacian quadratic form on radial functions to the weighted half-line radial pairing. -/
theorem re_integral_inner_laplacian_comp_norm {m : ℕ} (hm : 1 ≤ m) {g : ℝ → 𝕜}
    (hg : ContDiff ℝ 2 g) (ht : tsupport g ⊆ Set.Ioi (0 : ℝ)) :
    RCLike.re (∫ y : EuclideanSpace ℝ (Fin m),
      ⟪Δ (fun z : EuclideanSpace ℝ (Fin m) ↦ g ‖z‖) y, g ‖y‖⟫_𝕜) =
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin m))).toSphere.real
        Set.univ *
      RCLike.re (MeasureTheory.weightedHalfLineInner ((m : ℝ) - 1)
        (MeasureTheory.weightedRadialLaplacian ((m : ℝ) - 1) g) g) := by
  rw [integral_inner_laplacian_comp_norm hm hg ht, RCLike.smul_re]

/-- Test-function specialization of `re_integral_inner_laplacian_comp_norm`. -/
theorem re_integral_inner_laplacian_comp_norm_testFunction {m : ℕ} (hm : 1 ≤ m)
    (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, 𝕜)) :
    RCLike.re (∫ y : EuclideanSpace ℝ (Fin m),
      ⟪Δ (fun z : EuclideanSpace ℝ (Fin m) ↦ (g : ℝ → 𝕜) ‖z‖) y, (g : ℝ → 𝕜) ‖y‖⟫_𝕜) =
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin m))).toSphere.real
        Set.univ *
      RCLike.re (MeasureTheory.weightedHalfLineInner ((m : ℝ) - 1)
        (MeasureTheory.weightedRadialLaplacian ((m : ℝ) - 1) g) g) :=
  re_integral_inner_laplacian_comp_norm hm (g.contDiff.of_le (by simp)) g.tsupport_subset

/-- Dissipativity of the Euclidean Laplacian on $\mathbb{R}^m$ ($m \ge 1$) restricted to radial
$C^2$ compactly supported functions vanishing near the origin:
$\mathrm{Re}\int_{\mathbb{R}^m} \langle \Delta(g \circ \|\cdot\|)(y), g(\|y\|)\rangle\,\mathrm{d}y
\le 0$. -/
theorem re_integral_inner_laplacian_comp_norm_nonpos {m : ℕ} (hm : 1 ≤ m) {g : ℝ → 𝕜}
    (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g)
    (ht : tsupport g ⊆ Set.Ioi (0 : ℝ)) :
    RCLike.re (∫ y : EuclideanSpace ℝ (Fin m),
      ⟪Δ (fun z : EuclideanSpace ℝ (Fin m) ↦ g ‖z‖) y, g ‖y‖⟫_𝕜) ≤ 0 := by
  rw [re_integral_inner_laplacian_comp_norm hm hg ht]
  exact mul_nonpos_of_nonneg_of_nonpos MeasureTheory.measureReal_nonneg
    (re_weightedHalfLineInner_weightedRadialLaplacian_self_nonpos ((m : ℝ) - 1) hg hsupp ht)

/-- Test-function specialization of `re_integral_inner_laplacian_comp_norm_nonpos`. -/
theorem re_integral_inner_laplacian_comp_norm_testFunction_nonpos {m : ℕ} (hm : 1 ≤ m)
    (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, 𝕜)) :
    RCLike.re (∫ y : EuclideanSpace ℝ (Fin m),
      ⟪Δ (fun z : EuclideanSpace ℝ (Fin m) ↦ (g : ℝ → 𝕜) ‖z‖) y, (g : ℝ → 𝕜) ‖y‖⟫_𝕜) ≤ 0 :=
  re_integral_inner_laplacian_comp_norm_nonpos hm (g.contDiff.of_le (by simp))
    g.hasCompactSupport g.tsupport_subset

end SecondOrderAndChangeOfDimension

/-! ### Combined radial-Laplacian pairing identities and $n = 3$ sharpness -/

section CombinedPairingAndSharpness

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Pointwise dimension-shift decomposition of the radial Laplacian:
$\mathfrak{L}_{n - 1} g(r) = \mathfrak{L}_{(n - 2) - 1} g(r) + \frac{2}{r} g'(r)$. -/
theorem weightedRadialLaplacian_sub_one_eq_shifted_add (n : ℕ) (g : ℝ → 𝕜) (r : ℝ) :
    MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1) g r =
      MeasureTheory.weightedRadialLaplacian (((n : ℝ) - 2) - 1) g r +
        (2 : ℝ) • (r⁻¹ • deriv g r) := by
  rw [MeasureTheory.weightedRadialLaplacian_apply, MeasureTheory.weightedRadialLaplacian_apply,
    smul_smul, add_assoc, ← add_smul]
  congr 2
  rw [div_eq_mul_inv, div_eq_mul_inv]; ring

/-- Exact dissipative synthesis for the radial-Laplacian pairing against $r^{-2} g$ in
$L^2(\mathbb{R}_+, r^{n - 1}\,\mathrm{d}r)$: for every $n \in \mathbb{N}$ and every $C^2$ compactly
supported map $g$ in $(0, \infty)$,
$\mathrm{Re}\langle \mathfrak{L}_{n - 1} g, r^{-2} g\rangle_{L_{n - 1}^2} =
-\left((n - 4)\|g\|_{L_{n - 5}^2}^2 + \|g'\|_{L_{n - 3}^2}^2\right)$. -/
theorem re_weightedHalfLineInner_radialLaplacian_inv_sq (n : ℕ) {g : ℝ → 𝕜}
    (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g)
    (ht : tsupport g ⊆ Set.Ioi (0 : ℝ)) :
    RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
      (MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1) g)
      (fun r ↦ (r ^ 2)⁻¹ • g r)) =
      -(((n : ℝ) - 4) * MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 5) g ^ 2 +
        MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 3) (deriv g) ^ 2) := by
  obtain ⟨a, b, ha, _, hzero⟩ :=
    MeasureTheory.exists_pos_Ioo_eventuallyEq_zero_of_tsupport_subset_Ioi hsupp ht
  have hg0 : ∀ r, r ∉ Ioo a b → g r = 0 := fun r hr ↦ (hzero r hr).eq_of_nhds
  have hdg1 : ContDiff ℝ 1 (deriv g) := (contDiff_succ_iff_deriv (n := 1)).mp hg |>.2.2
  have hc_v : ContinuousOn (fun r ↦ (r ^ 2)⁻¹ • g r) (Icc a b) :=
    ((continuousOn_id.pow 2).inv₀ fun r (hr : r ∈ Icc a b) ↦
      pow_ne_zero 2 (lt_of_lt_of_le ha hr.1).ne').smul hg.continuous.continuousOn
  have hc_Lshift : ContinuousOn
      (MeasureTheory.weightedRadialLaplacian (((n : ℝ) - 2) - 1) g) (Icc a b) := by
    rw [MeasureTheory.weightedRadialLaplacian_def]
    exact (hg.continuous_iteratedDeriv 2 le_rfl).continuousOn.add
      ((continuousOn_const.div continuousOn_id fun r (hr : r ∈ Icc a b) ↦
        (lt_of_lt_of_le ha hr.1).ne').smul hdg1.continuous.continuousOn)
  have hc_inv_dg : ContinuousOn (fun r ↦ r⁻¹ • deriv g r) (Icc a b) :=
    (continuousOn_id.inv₀ fun r (hr : r ∈ Icc a b) ↦
      (lt_of_lt_of_le ha hr.1).ne').smul hdg1.continuous.continuousOn
  have hi1 := integrableOn_weighted_conj_mul_of_outside_Ioo ((n : ℝ) - 1) ha hc_Lshift hc_v
    fun r hr ↦ Or.inr (by simp [hg0 r hr])
  have hi2 := integrableOn_weighted_conj_mul_of_outside_Ioo ((n : ℝ) - 1) ha hc_inv_dg hc_v
    fun r hr ↦ Or.inr (by simp [hg0 r hr])
  have hi2_smul : MeasureTheory.IntegrableOn
      (fun r ↦ (2 : ℝ) • ((r ^ ((n : ℝ) - 1)) • (conj (r⁻¹ • deriv g r) * ((r ^ 2)⁻¹ • g r))))
      (Ioi (0 : ℝ)) := hi2.smul (2 : ℝ)
  have hsplit : MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
      (MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1) g) (fun r ↦ (r ^ 2)⁻¹ • g r) =
      MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
        (MeasureTheory.weightedRadialLaplacian (((n : ℝ) - 2) - 1) g) (fun r ↦ (r ^ 2)⁻¹ • g r) +
      (2 : ℝ) • MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
        (fun r ↦ r⁻¹ • deriv g r) (fun r ↦ (r ^ 2)⁻¹ • g r) := by
    rw [MeasureTheory.weightedHalfLineInner_def, MeasureTheory.weightedHalfLineInner_def,
      MeasureTheory.weightedHalfLineInner_def, ← MeasureTheory.integral_smul,
      ← MeasureTheory.integral_add hi1 hi2_smul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [weightedRadialLaplacian_sub_one_eq_shifted_add n g r, map_add, add_mul, smul_add]
    congr 1
    rw [RCLike.real_smul_eq_coe_mul (2 : ℝ), RingHom.map_mul, RCLike.conj_ofReal,
      RCLike.real_smul_eq_coe_mul (r ^ ((n : ℝ) - 1)), RCLike.real_smul_eq_coe_mul (2 : ℝ),
      RCLike.real_smul_eq_coe_mul (r ^ ((n : ℝ) - 1))]
    ring
  rw [hsplit, map_add, RCLike.smul_re,
    re_weightedHalfLineInner_shifted_radialLaplacian_inv_sq n hg hsupp ht,
    re_weightedHalfLineInner_inv_deriv_inv_sq n (hg.of_le one_le_two) hsupp ht,
    show ((n : ℝ) - 2) - 1 = (n : ℝ) - 3 by ring]
  ring

/-- Test-function specialization of `re_weightedHalfLineInner_radialLaplacian_inv_sq`. -/
theorem re_weightedHalfLineInner_radialLaplacian_inv_sq_testFunction (n : ℕ)
    (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, 𝕜)) :
    RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
      (MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1) g)
      (fun r ↦ (r ^ 2)⁻¹ • g r)) =
      -(((n : ℝ) - 4) * MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 5) g ^ 2 +
        MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 3) (deriv g) ^ 2) :=
  re_weightedHalfLineInner_radialLaplacian_inv_sq n (g.contDiff.of_le (by simp))
    g.hasCompactSupport g.tsupport_subset

/-- Nonpositivity of the combined radial-Laplacian pairing for $n \ge 4$: for every $C^2$
compactly supported map $g$ in $(0, \infty)$,
$\mathrm{Re}\langle \mathfrak{L}_{n - 1} g, r^{-2} g\rangle_{L_{n - 1}^2} \le 0$. -/
theorem re_weightedHalfLineInner_radialLaplacian_inv_sq_nonpos {n : ℕ} (hn : 4 ≤ n) {g : ℝ → 𝕜}
    (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g)
    (ht : tsupport g ⊆ Set.Ioi (0 : ℝ)) :
    RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
      (MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1) g)
      (fun r ↦ (r ^ 2)⁻¹ • g r)) ≤ 0 := by
  rw [re_weightedHalfLineInner_radialLaplacian_inv_sq n hg hsupp ht]
  have hn_cast : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) - 4)
      (sq_nonneg (MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 5) g)),
    sq_nonneg (MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 3) (deriv g))]

/-- Test-function specialization of `re_weightedHalfLineInner_radialLaplacian_inv_sq_nonpos` for
$n \ge 4$. -/
theorem re_weightedHalfLineInner_radialLaplacian_inv_sq_testFunction_nonpos {n : ℕ} (hn : 4 ≤ n)
    (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, 𝕜)) :
    RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
      (MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1) g)
      (fun r ↦ (r ^ 2)⁻¹ • g r)) ≤ 0 :=
  re_weightedHalfLineInner_radialLaplacian_inv_sq_nonpos hn (g.contDiff.of_le (by simp))
    g.hasCompactSupport g.tsupport_subset

/-- Exact Rellich-constant and remainder-square representation of the half-line radial-Laplacian
pairing: for every $n \in \mathbb{N}$ and every $C^2$ compactly supported map $g$ in $(0, \infty)$,
$\mathrm{Re}\langle \mathfrak{L}_{n - 1} g, r^{-2} g\rangle_{L_{n - 1}^2} =
-\left(\mathbf{R}_n \|g\|_{L_{n - 5}^2}^2 +
\left\|g' + \frac{n - 4}{2r} g\right\|_{L_{n - 3}^2}^2\right)$. -/
theorem re_weightedHalfLineInner_radialLaplacian_inv_sq_eq_rellichConst (n : ℕ) {g : ℝ → 𝕜}
    (hg : ContDiff ℝ 2 g) (hsupp : HasCompactSupport g)
    (ht : tsupport g ⊆ Set.Ioi (0 : ℝ)) :
    RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
      (MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1) g)
      (fun r ↦ (r ^ 2)⁻¹ • g r)) =
      -(MeasureTheory.rellichConst n *
          MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 5) g ^ 2 +
        MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 3)
          (fun r ↦ deriv g r + (((n : ℝ) - 4) / (2 * r)) • g r) ^ 2) := by
  have hhardy := MeasureTheory.weighted_hardy_equality_halfLine ((n : ℝ) - 3)
    (hg.of_le one_le_two) hsupp ht
  have hconst : MeasureTheory.hardyConst (((n : ℝ) - 3) + 1) = ((n : ℝ) - 4) / 2 := by
    rw [MeasureTheory.hardyConst_def]; ring
  have hnorm_shift : MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 3) (fun r ↦ r⁻¹ • g r) ^ 2 =
      MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 5) g ^ 2 := by
    rw [MeasureTheory.weightedHalfLineNorm_sq, MeasureTheory.weightedHalfLineNorm_sq]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := hr
    have hrpow : r ^ ((n : ℝ) - 5) = r ^ ((n : ℝ) - 3) / r ^ 2 := by
      rw [show (n : ℝ) - 5 = ((n : ℝ) - 3) - (2 : ℕ) by push_cast; ring,
        Real.rpow_sub hr0, Real.rpow_natCast]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), mul_pow, inv_pow, hrpow]
    field_simp [hr0.ne']
  have hrem_eq : MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 3)
      (fun r ↦ deriv g r + (MeasureTheory.hardyConst (((n : ℝ) - 3) + 1) / r) • g r) =
      MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 3)
        (fun r ↦ deriv g r + (((n : ℝ) - 4) / (2 * r)) • g r) := by
    congr 1; ext r; rw [hconst, div_div]
  rw [hrem_eq, hconst, hnorm_shift] at hhardy
  rw [re_weightedHalfLineInner_radialLaplacian_inv_sq n hg hsupp ht, MeasureTheory.rellichConst_def]
  linarith

/-- Test-function specialization of
`re_weightedHalfLineInner_radialLaplacian_inv_sq_eq_rellichConst`. -/
theorem re_weightedHalfLineInner_radialLaplacian_inv_sq_eq_rellichConst_testFunction (n : ℕ)
    (g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, 𝕜)) :
    RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
      (MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1) g)
      (fun r ↦ (r ^ 2)⁻¹ • g r)) =
      -(MeasureTheory.rellichConst n *
          MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 5) g ^ 2 +
        MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 3)
          (fun r ↦ deriv g r + (((n : ℝ) - 4) / (2 * r)) • g r) ^ 2) :=
  re_weightedHalfLineInner_radialLaplacian_inv_sq_eq_rellichConst n (g.contDiff.of_le (by simp))
    g.hasCompactSupport g.tsupport_subset

/-- Strict negativity witness for $n \ge 4$ on complex-valued test functions: there exists a
smooth compactly supported complex test function $g$ on $(0, \infty)$ for which
$\mathrm{Re}\langle \mathfrak{L}_{n - 1} g, r^{-2} g\rangle_{L_{n - 1}^2} < 0$. -/
theorem exists_testFunction_re_weightedHalfLineInner_radialLaplacian_inv_sq_neg
    {n : ℕ} (hn : 4 ≤ n) :
    ∃ g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ),
      RCLike.re (MeasureTheory.weightedHalfLineInner ((n : ℝ) - 1)
        (MeasureTheory.weightedRadialLaplacian ((n : ℝ) - 1) (g : ℝ → ℂ))
        (fun r ↦ (r ^ 2)⁻¹ • (g : ℝ → ℂ) r)) < 0 := by
  obtain ⟨f, hf, hsupp, ht, _, hdpos⟩ :=
    MeasureTheory.exists_contDiff_hasCompactSupport_Ioi_pos ((n : ℝ) - 3)
  let fc : ℝ → ℂ := fun r ↦ (f r : ℂ)
  let g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ) :=
    ⟨fc, Complex.ofRealCLM.contDiff.comp hf, hsupp.comp_left Complex.ofReal_zero,
      (tsupport_comp_subset Complex.ofReal_zero f).trans ht⟩
  refine ⟨g, ?_⟩
  rw [re_weightedHalfLineInner_radialLaplacian_inv_sq_testFunction n g]
  have hd_eq : MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 3) (deriv (g : ℝ → ℂ)) =
      MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 3) (deriv f) := by
    rw [MeasureTheory.weightedHalfLineNorm_def, MeasureTheory.weightedHalfLineNorm_def]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have hdf : deriv (g : ℝ → ℂ) r = Complex.ofReal (deriv f r) := by
      have hg_coe : (g : ℝ → ℂ) = fc := rfl
      rw [hg_coe]
      simpa only [fc, Function.comp_def, Complex.ofRealCLM_apply] using
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r
          ((hf.of_le (by simp)).differentiable one_ne_zero r).hasDerivAt).deriv
    rw [hdf, Complex.norm_real]
  rw [hd_eq]
  have hn_cast : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) - 4)
      (sq_nonneg (MeasureTheory.weightedHalfLineNorm ((n : ℝ) - 5) (g : ℝ → ℂ))),
    pow_pos hdpos 2]

/-- Sharpness of $n \ge 4$ for nonpositivity of the combined half-line radial-Laplacian pairing:
at $n = 3$, there exists a smooth compactly supported real test function $g$ on $(0, \infty)$ such
that $\mathrm{Re}\langle \mathfrak{L}_2 g, r^{-2} g\rangle_{L_2^2} > 0$. -/
theorem exists_testFunction_fin_three_halfLine_pairing_pos :
    ∃ g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ),
      0 < RCLike.re (MeasureTheory.weightedHalfLineInner ((3 : ℝ) - 1)
        (MeasureTheory.weightedRadialLaplacian ((3 : ℝ) - 1) (g : ℝ → ℝ))
        (fun r ↦ (r ^ 2)⁻¹ • (g : ℝ → ℝ) r)) := by
  let u : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hu_smooth : ContDiff ℝ ∞ (u : ℝ → ℝ) := u.contDiff
  have hu_diff : Differentiable ℝ (u : ℝ → ℝ) :=
    (hu_smooth.of_le (by simp)).differentiable one_ne_zero
  have hdu_cont : Continuous (deriv (u : ℝ → ℝ)) :=
    (hu_smooth.of_le (by simp) : ContDiff ℝ 1 (u : ℝ → ℝ)).continuous_deriv le_rfl
  have hu_zero_of_abs : ∀ t : ℝ, 2 < |t| → (u : ℝ → ℝ) t = 0 := fun t ht ↦ by
    apply image_eq_zero_of_notMem_tsupport
    rw [u.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero]; linarith
  let D : ℝ := ∫ t in (-3 : ℝ)..3, deriv (u : ℝ → ℝ) t ^ 2
  have hD_nonneg : 0 ≤ D :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  let L : ℝ := D + 1
  have hL_ge_one : 1 ≤ L := by dsimp [L]; linarith
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge_one
  have hL_ne : L ≠ 0 := hL_pos.ne'
  let f : ℝ → ℝ := fun r ↦ if 0 < r then √r * (u : ℝ → ℝ) (Real.log r / L) else 0
  have hf_zero_low : ∀ r < Real.exp (-2 * L), f r = 0 := fun r hr ↦ by
    dsimp only [f]; split_ifs with hr0
    · have hlog : Real.log r < -2 * L := (Real.log_lt_iff_lt_exp hr0).mpr hr
      have hdiv : Real.log r / L < -2 := (div_lt_iff₀ hL_pos).mpr (by linarith)
      rw [hu_zero_of_abs _ (by rw [abs_of_neg (by linarith)]; linarith), mul_zero]
    · rfl
  have hf_zero_high : ∀ r > Real.exp (2 * L), f r = 0 := fun r hr ↦ by
    have hr0 : 0 < r := lt_trans (Real.exp_pos _) hr
    dsimp only [f]; split_ifs
    have hlog : 2 * L < Real.log r := (Real.lt_log_iff_exp_lt hr0).mpr hr
    have hdiv : 2 < Real.log r / L := (lt_div_iff₀ hL_pos).mpr (by linarith)
    rw [hu_zero_of_abs _ (lt_of_lt_of_le hdiv (le_abs_self _)), mul_zero]
  have hf_smooth : ContDiff ℝ ∞ f := by
    refine contDiff_iff_contDiffAt.mpr fun r ↦ ?_
    rcases lt_or_ge r (Real.exp (-2 * L)) with hlt | hge
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with s hs using hf_zero_low s hs
    · have hr0 : 0 < r := lt_of_lt_of_le (Real.exp_pos _) hge
      refine ((contDiffAt_id.sqrt hr0.ne').mul (hu_smooth.contDiffAt.comp r
        ((Real.contDiffAt_log.mpr hr0.ne').div_const L))).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hr0] with s hs
      have hs0 : 0 < s := hs; dsimp only [f]; split_ifs; rfl
  have hf_supp_sub : Function.support f ⊆ Icc (Real.exp (-2 * L)) (Real.exp (2 * L)) :=
    fun r hr ↦ ⟨by by_contra hlt; exact hr (hf_zero_low r (lt_of_not_ge hlt)),
      by by_contra hgt; exact hr (hf_zero_high r (lt_of_not_ge hgt))⟩
  have hf_supp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hf_supp_sub
  have hf_tsupp : tsupport f ⊆ Set.Ioi (0 : ℝ) :=
    (closure_minimal hf_supp_sub isClosed_Icc).trans fun _ hr ↦
      lt_of_lt_of_le (Real.exp_pos _) hr.1
  let g : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ) := ⟨f, hf_smooth, hf_supp, hf_tsupp⟩
  refine ⟨g, ?_⟩
  rw [show ((3 : ℝ) - 1) = (((3 : ℕ) : ℝ) - 1) by norm_num,
    re_weightedHalfLineInner_radialLaplacian_inv_sq_testFunction 3 g,
    MeasureTheory.weightedHalfLineNorm_sq, MeasureTheory.weightedHalfLineNorm_sq]
  have hdf_pos : ∀ r > 0, deriv f r = (1 / (2 * √r)) * (u : ℝ → ℝ) (Real.log r / L) +
      √r * (deriv (u : ℝ → ℝ) (Real.log r / L) * (r⁻¹ / L)) := fun r hr0 ↦ by
    have hev : f =ᶠ[𝓝 r] fun s ↦ √s * (u : ℝ → ℝ) (Real.log s / L) := by
      filter_upwards [Ioi_mem_nhds hr0] with s hs
      have hs0 : 0 < s := hs; dsimp only [f]; split_ifs; rfl
    rw [hev.deriv_eq]
    exact ((Real.hasDerivAt_sqrt hr0.ne').mul ((hu_diff (Real.log r / L)).hasDerivAt.comp r
      ((Real.hasDerivAt_log hr0.ne').div_const L))).deriv
  let a := Real.exp (-3 * L)
  let b := Real.exp (3 * L)
  have ha_pos : 0 < a := Real.exp_pos _
  have hab : a ≤ b := Real.exp_le_exp.mpr (by linarith)
  have hout_zero : ∀ r, r ∉ Ioo a b → f r = 0 ∧ deriv f r = 0 := fun r hr ↦ by
    have hev : f =ᶠ[𝓝 r] 0 := by
      rcases le_or_gt r a with hle | hgt
      · filter_upwards [Iio_mem_nhds
          (lt_of_le_of_lt hle (Real.exp_lt_exp.mpr (by linarith : -3 * L < -2 * L)))] with s hs
          using hf_zero_low s hs
      · have hge : b ≤ r := le_of_not_gt fun hrb ↦ hr ⟨hgt, hrb⟩
        filter_upwards [Ioi_mem_nhds
          (lt_of_lt_of_le (Real.exp_lt_exp.mpr (by linarith : 2 * L < 3 * L)) hge)] with s hs
          using hf_zero_high s hs
    exact ⟨hev.eq_of_nhds, by simpa using hev.deriv_eq⟩
  have hdf_cont : Continuous (deriv f) :=
    (hf_smooth.of_le (by simp) : ContDiff ℝ 1 f).continuous_deriv le_rfl
  have hi1 : MeasureTheory.IntegrableOn
      (fun r ↦ ‖f r‖ ^ 2 * r ^ (((3 : ℕ) : ℝ) - 5)) (Ioi 0) :=
    MeasureTheory.integrableOn_Ioi_of_continuousOn_Icc_of_outside_Ioo (b := b)
      (((hf_smooth.continuous.norm.pow 2).continuousOn).mul
        (continuousOn_rpow_Icc_of_pos ha_pos (((3 : ℕ) : ℝ) - 5)))
      fun r hr ↦ by simp [(hout_zero r hr).1]
  have hi2 : MeasureTheory.IntegrableOn
      (fun r ↦ ‖deriv f r‖ ^ 2 * r ^ (((3 : ℕ) : ℝ) - 3)) (Ioi 0) :=
    MeasureTheory.integrableOn_Ioi_of_continuousOn_Icc_of_outside_Ioo (b := b)
      (((hdf_cont.norm.pow 2).continuousOn).mul
        (continuousOn_rpow_Icc_of_pos ha_pos (((3 : ℕ) : ℝ) - 3)))
      fun r hr ↦ by simp [(hout_zero r hr).2]
  let G : ℝ → ℝ := fun r ↦
    ‖f r‖ ^ 2 * r ^ (((3 : ℕ) : ℝ) - 5) - ‖deriv f r‖ ^ 2 * r ^ (((3 : ℕ) : ℝ) - 3)
  have hRHS : -((((3 : ℕ) : ℝ) - 4) *
        (∫ r in Ioi (0 : ℝ), ‖(g : ℝ → ℝ) r‖ ^ 2 * r ^ (((3 : ℕ) : ℝ) - 5)) +
      ∫ r in Ioi (0 : ℝ), ‖deriv (g : ℝ → ℝ) r‖ ^ 2 * r ^ (((3 : ℕ) : ℝ) - 3)) =
      ∫ r in Ioi (0 : ℝ), G r := by
    change -((((3 : ℕ) : ℝ) - 4) *
        (∫ r in Ioi (0 : ℝ), ‖f r‖ ^ 2 * r ^ (((3 : ℕ) : ℝ) - 5)) +
      ∫ r in Ioi (0 : ℝ), ‖deriv f r‖ ^ 2 * r ^ (((3 : ℕ) : ℝ) - 3)) =
      ∫ r in Ioi (0 : ℝ),
        (‖f r‖ ^ 2 * r ^ (((3 : ℕ) : ℝ) - 5) - ‖deriv f r‖ ^ 2 * r ^ (((3 : ℕ) : ℝ) - 3))
    rw [MeasureTheory.integral_sub hi1 hi2]; norm_num; ring
  rw [hRHS, MeasureTheory.setIntegral_Ioi_eq_intervalIntegral_of_outside_Ioo ha_pos hab
    fun r hr ↦ by simp [G, (hout_zero r hr).1, (hout_zero r hr).2]]
  let φ : ℝ → ℝ := fun t ↦ Real.exp (L * t)
  let φ' : ℝ → ℝ := fun t ↦ L * Real.exp (L * t)
  have hφ_deriv : ∀ t ∈ uIcc (-3 : ℝ) 3, HasDerivAt φ (φ' t) t := fun t _ ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ L * s) (L * 1) t := (hasDerivAt_id t).const_mul L
    rw [mul_one] at hd
    simpa only [φ, φ', Function.comp_def, mul_comm (Real.exp (L * t)) L] using
      (Real.hasDerivAt_exp (L * t)).comp t hd
  have hφ'_cont : ContinuousOn φ' (uIcc (-3 : ℝ) 3) :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hG_cont : ContinuousOn G (φ '' uIcc (-3 : ℝ) 3) := by
    refine ((hf_smooth.continuous.norm.pow 2).continuousOn.mul
      (ContinuousOn.rpow_const continuousOn_id fun r hr ↦ ?_)).sub
      ((hdf_cont.norm.pow 2).continuousOn.mul
        (ContinuousOn.rpow_const continuousOn_id fun r hr ↦ ?_)) <;>
      { rcases hr with ⟨t, _, rfl⟩; exact Or.inl (Real.exp_pos (L * t)).ne' }
  rw [show a = φ (-3) by dsimp [φ, a]; ring_nf, show b = φ 3 by dsimp [φ, b]; ring_nf,
    ← intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont hG_cont]
  have hpull : ∀ t : ℝ, (G ∘ φ) t * φ' t =
      (3 / 4 : ℝ) * L * (u : ℝ → ℝ) t ^ 2 - (u : ℝ → ℝ) t * deriv (u : ℝ → ℝ) t -
        (1 / L) * deriv (u : ℝ → ℝ) t ^ 2 := fun t ↦ by
    dsimp only [Function.comp_def, G, φ, φ']
    set r := Real.exp (L * t)
    have hr0 : 0 < r := Real.exp_pos (L * t)
    have hsqrt_ne : √r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
    have hsqrt_sq : √r ^ 2 = r := Real.sq_sqrt hr0.le
    have hlog_t : Real.log r / L = t := by
      dsimp [r]; rw [Real.log_exp, mul_div_cancel_left₀ t hL_ne]
    have hfr : f r = √r * (u : ℝ → ℝ) t := by dsimp only [f]; split_ifs; rw [hlog_t]
    have hdfr : deriv f r * √r =
        (1 / 2 : ℝ) * (u : ℝ → ℝ) t + (1 / L) * deriv (u : ℝ → ℝ) t := by
      rw [hdf_pos r hr0, hlog_t]
      have hsq' : √r * √r = r := by simpa [sq] using hsqrt_sq
      calc
        (1 / (2 * √r) * (u : ℝ → ℝ) t + √r * (deriv (u : ℝ → ℝ) t * (r⁻¹ / L))) * √r
          = (1 / 2) * (u : ℝ → ℝ) t * ((√r)⁻¹ * √r) +
              (√r * √r) * r⁻¹ * (1 / L) * deriv (u : ℝ → ℝ) t := by ring
        _ = (1 / 2) * (u : ℝ → ℝ) t + (1 / L) * deriv (u : ℝ → ℝ) t := by
          rw [inv_mul_cancel₀ hsqrt_ne, hsq', mul_inv_cancel₀ hr0.ne']; ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hfr,
      show r ^ (((3 : ℕ) : ℝ) - 5) = (r ^ 2)⁻¹ by
        rw [show ((3 : ℕ) : ℝ) - 5 = -(2 : ℝ) by norm_num, Real.rpow_neg hr0.le, Real.rpow_two],
      show r ^ (((3 : ℕ) : ℝ) - 3) = 1 by
        rw [show ((3 : ℕ) : ℝ) - 3 = 0 by norm_num, Real.rpow_zero],
      mul_pow, hsqrt_sq, sub_mul,
      show deriv f r ^ 2 * 1 * (L * r) = L * (deriv f r * √r) ^ 2 by rw [mul_pow, hsqrt_sq]; ring,
      hdfr]
    field_simp [hr0.ne', hL_ne]; ring
  simp_rw [hpull]
  have hint_u2 : IntervalIntegrable (fun t ↦ (3 / 4 : ℝ) * L * (u : ℝ → ℝ) t ^ 2)
      MeasureTheory.volume (-3) 3 :=
    (continuous_const.mul (hu_smooth.continuous.pow 2)).intervalIntegrable _ _
  have hint_udu : IntervalIntegrable (fun t ↦ (u : ℝ → ℝ) t * deriv (u : ℝ → ℝ) t)
      MeasureTheory.volume (-3) 3 :=
    (hu_smooth.continuous.mul hdu_cont).intervalIntegrable _ _
  have hint_du2 : IntervalIntegrable (fun t ↦ (1 / L) * deriv (u : ℝ → ℝ) t ^ 2)
      MeasureTheory.volume (-3) 3 :=
    (continuous_const.mul (hdu_cont.pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hint_u2.sub hint_udu) hint_du2,
    intervalIntegral.integral_sub hint_u2 hint_udu,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hcross : ∫ t in (-3 : ℝ)..3, (u : ℝ → ℝ) t * deriv (u : ℝ → ℝ) t = 0 := by
    have hd_half : ∀ t ∈ uIcc (-3 : ℝ) 3,
        HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (u : ℝ → ℝ) s ^ 2)
          ((u : ℝ → ℝ) t * deriv (u : ℝ → ℝ) t) t := fun t _ ↦ by
      convert (((hu_diff t).hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_half hint_udu,
      hu_zero_of_abs 3 (by norm_num), hu_zero_of_abs (-3) (by norm_num)]
    norm_num
  have hu2_ge : 2 ≤ ∫ t in (-3 : ℝ)..3, (u : ℝ → ℝ) t ^ 2 := by
    have hmono : ∫ t in (-1 : ℝ)..1, (u : ℝ → ℝ) t ^ 2 ≤
        ∫ t in (-3 : ℝ)..3, (u : ℝ → ℝ) t ^ 2 :=
      intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) (by norm_num)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((hu_smooth.continuous.pow 2).intervalIntegrable _ _)
    have hcongr : EqOn (fun t ↦ (u : ℝ → ℝ) t ^ 2) (fun _ ↦ (1 : ℝ)) (uIcc (-1 : ℝ) 1) := by
      intro t ht
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have hu1 : (u : ℝ → ℝ) t = 1 := u.one_of_mem_closedBall <| by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]; exact ht
      dsimp only; rw [hu1, one_pow]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const] at hmono
    norm_num at hmono; exact hmono
  have hinvL_D : (1 / L) * D ≤ D :=
    mul_le_of_le_one_left hD_nonneg (div_le_one_of_le₀ hL_ge_one hL_pos.le)
  have hmain_lb : (3 / 2 : ℝ) * (D + 1) ≤
      (3 / 4 : ℝ) * L * ∫ t in (-3 : ℝ)..3, (u : ℝ → ℝ) t ^ 2 := by dsimp [L]; nlinarith
  change 0 < (3 / 4 : ℝ) * L * (∫ t in (-3 : ℝ)..3, (u : ℝ → ℝ) t ^ 2) -
    (∫ t in (-3 : ℝ)..3, (u : ℝ → ℝ) t * deriv (u : ℝ → ℝ) t) - (1 / L) * D
  rw [hcross]; linarith

end CombinedPairingAndSharpness

end Papers.arxiv_2305_05539
