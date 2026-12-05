module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Costabel, "Convergence of a simple
   discretization of the finite Hilbert transformation", arXiv:2303.13693,
   https://arxiv.org/abs/2303.13693v2, DOI: https://doi.org/10.1016/j.camwa.2023.09.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13693.KoppelmanPincus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# $L^p(\Omega)$ Non-Uniqueness ($1 \le p < 2$) and Uniqueness ($p \ge 2$) (Section 2.2)

This module formalizes the $L^p(\Omega)$ non-uniqueness and uniqueness halves of the solvability
dichotomy in Section 2.2 (, lines 200–236) of Martin Costabel's *Convergence of a
simple discretization of the finite Hilbert transformation* (`arXiv:2303.13693v2`):

1. **Non-uniqueness in $L^p(\Omega)$ for $1 \le p < 2$**:
   - `lp_eigenfun_nonuniqueness_lt_two`, `lp_eigenfun_nonuniqueness_of_cayley`, and
     `lp_eigenfun_nonuniqueness_of_mem_Ioo`: for every $\lambda = -i\cot(\pi\alpha)$ inside the
     open $L^p$ spectral lens $1 - \frac{1}{p} < \mathrm{Re}\,\alpha < \frac{1}{p}$ (including
     every $\xi \in (-1, 1)$ via $g_\xi$), the homogeneous equation $(\lambda I - A_\Omega) u = 0$
     has a nontrivial solution in $L^p(a, b)$ (never in $L^2(a, b)$ at $\mathrm{Re}\,\alpha = 1/2$).
   - `lp_nonuniqueness_add_of_lt_two`: adding `lpEigenfun a b α` to any $L^p(a, b)$ solution yields
     a distinct $L^p(a, b)$ solution for the same right-hand side.
2. **Uniqueness in $L^p(\Omega)$ for $p \ge 2$**:
   - `memLp_two_of_le_Ioo`: $L^p(a, b) \subseteq L^2(a, b)$ for $2 \le p \le \infty$.
   - `uniqueness_of_memLp_ge_two` and `uniqueness_of_holder_sie`: solutions in $L^p(a, b)$
     ($2 \le p \le \infty$) or $C^\alpha([a, b])$ ($0 < \alpha \le 1$) are unique.
   - `memLp_const_one_Ioo`: constant function $1 \in L^p(a, b)$.

## Main declarations

- `Papers.arxiv_2303_13693.lpEigenfun_ne_zero_of_mem_Ioo`,
  `Papers.arxiv_2303_13693.genEigenfun_ne_zero_of_mem_Ioo`,
  `Papers.arxiv_2303_13693.toLp_ne_zero_of_ne_zero_Ioo`,
  `Papers.arxiv_2303_13693.finiteHilbertApply_add`,
  `Papers.arxiv_2303_13693.finiteHilbertApply_smul`,
  `Papers.arxiv_2303_13693.lp_eigenfun_nonuniqueness_lt_two`,
  `Papers.arxiv_2303_13693.lp_nonuniqueness_add_of_lt_two`,
  `Papers.arxiv_2303_13693.lp_eigenfun_nonuniqueness_of_cayley`,
  `Papers.arxiv_2303_13693.lp_eigenfun_nonuniqueness_of_mem_Ioo`.
- `Papers.arxiv_2303_13693.memLp_two_of_le_Ioo`,
  `Papers.arxiv_2303_13693.uniqueness_of_memLp_ge_two`,
  `Papers.arxiv_2303_13693.uniqueness_of_holder_sie`,
  `Papers.arxiv_2303_13693.memLp_const_one_Ioo`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 2.2
  (, lines 200–236): non-uniqueness for $p < 2$ and uniqueness for $p \ge 2$.
-/

public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Interval Real
open MeasureTheory Set Filter Topology ContinuousLinearMap

namespace Papers.arxiv_2303_13693

/-! ### 1. Non-Uniqueness in $L^p(\Omega)$ for $1 \le p < 2$ -/

/-- The endpoint-singular eigenfunction `lpEigenfun a b α` vanishes nowhere on `(a, b)`. -/
theorem lpEigenfun_ne_zero_of_mem_Ioo {a b x : ℝ} (hx : x ∈ Ioo a b) (α : ℂ) :
    lpEigenfun a b α x ≠ 0 := by
  rw [lpEigenfun_def]
  exact mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hx.1).ne')))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hx.2).ne')))

/-- The generalized eigenfunction `genEigenfun a b ξ` vanishes nowhere on `(a, b)` for `a < b`. -/
theorem genEigenfun_ne_zero_of_mem_Ioo {a b ξ x : ℝ} (hx : x ∈ Ioo a b) :
    genEigenfun a b ξ x ≠ 0 := by
  have hab : a < b := hx.1.trans hx.2
  rw [genEigenfun_eq_mul_lpEigenfun hx]
  have hpos : 0 < (1 / Real.pi) * Real.sqrt ((b - a) / 2) :=
    mul_pos (one_div_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr (by linarith))
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') (lpEigenfun_ne_zero_of_mem_Ioo hx _)

/-- A function nonvanishing everywhere on `(a, b)` with `a < b` represents a nonzero element
of `Lp ℂ p (volume.restrict (Ioo a b))`. -/
theorem toLp_ne_zero_of_ne_zero_Ioo {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} {u : ℝ → ℂ}
    (hu_mem : MemLp u p (volume.restrict (Ioo a b))) (hu_ne : ∀ x ∈ Ioo a b, u x ≠ 0) :
    hu_mem.toLp u ≠ 0 := by
  intro h0
  have hae : ∀ᵐ x ∂(volume.restrict (Ioo a b)), False := by
    have hcoe : (hu_mem.toLp u : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)] 0 := by
      rw [h0]
      exact Lp.coeFn_zero ℂ p (volume.restrict (Ioo a b))
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hu_mem.coeFn_toLp, hcoe] with x hx h1 h2
    exact hu_ne x hx (h1.symm.trans h2)
  have hbot : volume.restrict (Ioo a b) univ = 0 := by simpa using ae_iff.mp hae
  have hmeas0 : volume (Ioo a b) = 0 := by
    have h1 := measure_mono_null (subset_univ (Ioo a b)) hbot
    rwa [Measure.restrict_apply measurableSet_Ioo, inter_self] at h1
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hmeas0
  linarith

theorem intervalIntegrable_div_sub_of_integrableOn {a b x ε : ℝ} {u : ℝ → ℂ}
    (hu : IntegrableOn u (Ioo a b) volume) (_hx : x ∈ Ioo a b) (hε0 : 0 < ε)
    (hεL : ε < x - a) (hεR : ε < b - x) :
    IntervalIntegrable (fun y : ℝ ↦ u y / ((y : ℂ) - x)) volume a (x - ε) ∧
      IntervalIntegrable (fun y : ℝ ↦ u y / ((y : ℂ) - x)) volume (x + ε) b := by
  have hinv_meas : AEStronglyMeasurable (fun y : ℝ ↦ ((y : ℂ) - x)⁻¹) volume :=
    (Complex.continuous_ofReal.measurable.sub measurable_const |>.inv).aestronglyMeasurable
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
    have hsub : Ioo a (x - ε) ⊆ Ioo a b := Ioo_subset_Ioo_right (by linarith [hε0, hεR])
    have huL : IntegrableOn u (Ioo a (x - ε)) volume := hu.mono_set hsub
    refine (huL.norm.const_mul ε⁻¹).mono' ?_ ?_
    · simp_rw [div_eq_mul_inv]
      exact huL.aestronglyMeasurable.mul hinv_meas.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hden : ε ≤ |y - x| := le_trans (by linarith [hy.2]) (neg_le_abs _)
      have hnorm : ‖(y : ℂ) - x‖ = |y - x| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [norm_div, hnorm, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hε0 hden) (norm_nonneg _)
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
    have hsub : Ioo (x + ε) b ⊆ Ioo a b := Ioo_subset_Ioo_left (by linarith [hε0, hεL])
    have huR : IntegrableOn u (Ioo (x + ε) b) volume := hu.mono_set hsub
    refine (huR.norm.const_mul ε⁻¹).mono' ?_ ?_
    · simp_rw [div_eq_mul_inv]
      exact huR.aestronglyMeasurable.mul hinv_meas.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      have hden : ε ≤ |y - x| := le_trans (by linarith [hy.1]) (le_abs_self _)
      have hnorm : ‖(y : ℂ) - x‖ = |y - x| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [norm_div, hnorm, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hε0 hden) (norm_nonneg _)

/-- Additivity of `finiteHilbertApply` for $L^1(a, b)$ functions with convergent Cauchy
principal values at `x ∈ (a, b)`. -/
theorem finiteHilbertApply_add {a b x : ℝ} (hx : x ∈ Ioo a b) {u₁ u₂ : ℝ → ℂ} {L₁ L₂ : ℂ}
    (hu₁ : IntegrableOn u₁ (Ioo a b) volume) (hu₂ : IntegrableOn u₂ (Ioo a b) volume)
    (hL₁ : Tendsto (fun ε : ℝ ↦
      (∫ y in a..(x - ε), u₁ y / ((y : ℂ) - x)) + (∫ y in (x + ε)..b, u₁ y / ((y : ℂ) - x)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 L₁))
    (hL₂ : Tendsto (fun ε : ℝ ↦
      (∫ y in a..(x - ε), u₂ y / ((y : ℂ) - x)) + (∫ y in (x + ε)..b, u₂ y / ((y : ℂ) - x)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 L₂)) :
    finiteHilbertApply a b (u₁ + u₂) x =
      finiteHilbertApply a b u₁ x + finiteHilbertApply a b u₂ x := by
  have hev : (fun ε : ℝ ↦
      (∫ y in a..(x - ε), (u₁ + u₂) y / ((y : ℂ) - x)) +
        (∫ y in (x + ε)..b, (u₁ + u₂) y / ((y : ℂ) - x))) =ᶠ[nhdsWithin 0 (Ioi 0)]
      fun ε : ℝ ↦
        ((∫ y in a..(x - ε), u₁ y / ((y : ℂ) - x)) +
          (∫ y in (x + ε)..b, u₁ y / ((y : ℂ) - x))) +
        ((∫ y in a..(x - ε), u₂ y / ((y : ℂ) - x)) +
          (∫ y in (x + ε)..b, u₂ y / ((y : ℂ) - x))) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))] with ε hε
    have hεL : ε < x - a := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hεR : ε < b - x := lt_of_lt_of_le hε.2 (min_le_right _ _)
    obtain ⟨h1L, h1R⟩ := intervalIntegrable_div_sub_of_integrableOn hu₁ hx hε.1 hεL hεR
    obtain ⟨h2L, h2R⟩ := intervalIntegrable_div_sub_of_integrableOn hu₂ hx hε.1 hεL hεR
    have hL : (∫ y in a..(x - ε), (u₁ + u₂) y / ((y : ℂ) - x)) =
        (∫ y in a..(x - ε), u₁ y / ((y : ℂ) - x)) +
          (∫ y in a..(x - ε), u₂ y / ((y : ℂ) - x)) := by
      rw [← intervalIntegral.integral_add h1L h2L]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp [Pi.add_apply, add_div]
    have hR : (∫ y in (x + ε)..b, (u₁ + u₂) y / ((y : ℂ) - x)) =
        (∫ y in (x + ε)..b, u₁ y / ((y : ℂ) - x)) +
          (∫ y in (x + ε)..b, u₂ y / ((y : ℂ) - x)) := by
      rw [← intervalIntegral.integral_add h1R h2R]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp [Pi.add_apply, add_div]
    rw [hL, hR]
    ring
  have hsum := (hL₁.add hL₂).congr' hev.symm
  rw [finiteHilbertApply_def, finiteHilbertApply_def, finiteHilbertApply_def,
    cauchyPV_def, cauchyPV_def, cauchyPV_def, hsum.limUnder_eq, hL₁.limUnder_eq,
    hL₂.limUnder_eq, mul_add]

/-- Scalar homogeneity of `finiteHilbertApply` whenever the Cauchy principal value converges. -/
theorem finiteHilbertApply_smul {a b x : ℝ} (c : ℂ) {u : ℝ → ℂ} {L : ℂ}
    (hL : Tendsto (fun ε : ℝ ↦
      (∫ y in a..(x - ε), u y / ((y : ℂ) - x)) + (∫ y in (x + ε)..b, u y / ((y : ℂ) - x)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 L)) :
    finiteHilbertApply a b (fun y ↦ c * u y) x = c * finiteHilbertApply a b u x := by
  have heq : (fun ε : ℝ ↦
      (∫ y in a..(x - ε), (c * u y) / ((y : ℂ) - x)) +
        (∫ y in (x + ε)..b, (c * u y) / ((y : ℂ) - x))) =
      fun ε : ℝ ↦ c * ((∫ y in a..(x - ε), u y / ((y : ℂ) - x)) +
        (∫ y in (x + ε)..b, u y / ((y : ℂ) - x))) := by
    ext ε
    simp_rw [mul_div_assoc, intervalIntegral.integral_const_mul]
    ring
  have hmul : Tendsto (fun ε : ℝ ↦
      (∫ y in a..(x - ε), (c * u y) / ((y : ℂ) - x)) +
        (∫ y in (x + ε)..b, (c * u y) / ((y : ℂ) - x)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (c * L)) := by
    rw [heq]
    exact hL.const_mul c
  rw [finiteHilbertApply_def, finiteHilbertApply_def, cauchyPV_def, cauchyPV_def,
    hmul.limUnder_eq, hL.limUnder_eq]
  ring

theorem re_strip_mem_unitIoo {p : ℝ≥0∞} {α : ℂ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    (hlo : 1 - 1 / p.toReal < α.re) (hhi : α.re < 1 / p.toReal) :
    0 < α.re ∧ α.re < 1 := by
  have hp_top : p ≠ ∞ := (lt_of_lt_of_le hp2 le_top).ne
  have hp1_real : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp1
  have hinv_le : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp1_real (by linarith)
  exact ⟨by linarith, hhi.trans_le hinv_le⟩

/-- Non-uniqueness in $L^p(\Omega)$ for $1 \le p < 2$ (Section 2.2, line 232): for every $\lambda =
-i \cot(\pi\alpha)$ inside the open $L^p$ spectral lens $1 - \frac{1}{p} < \mathrm{Re}\,\alpha <
\frac{1}{p}$, `lpEigenfun a b α` is a nontrivial element of $L^p(a, b)$ solving the homogeneous
equation $(\lambda I - A_\Omega) u = 0$ everywhere on $(a, b)$. -/
theorem lp_eigenfun_nonuniqueness_lt_two {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp2 : p < 2) {α : ℂ} (hlo : 1 - 1 / p.toReal < α.re) (hhi : α.re < 1 / p.toReal)
    {lam : ℂ} (hlam : lam = -Complex.I * Complex.cot (Real.pi * α)) :
    ∃ hu_mem : MemLp (lpEigenfun a b α) p (volume.restrict (Ioo a b)),
      hu_mem.toLp (lpEigenfun a b α) ≠ 0 ∧
      ∀ x ∈ Ioo a b, lpEigenfun a b α x ≠ 0 ∧
        lam * lpEigenfun a b α x - finiteHilbertApply a b (lpEigenfun a b α) x = 0 := by
  have hp_top : p ≠ ∞ := (lt_of_lt_of_le hp2 le_top).ne
  have hu_mem : MemLp (lpEigenfun a b α) p (volume.restrict (Ioo a b)) :=
    (memLp_lpEigenfun_iff hab hp1 hp_top α).mpr ⟨hlo, hhi⟩
  obtain ⟨h0, h1⟩ := re_strip_mem_unitIoo hp1 hp2 hlo hhi
  exact ⟨hu_mem, toLp_ne_zero_of_ne_zero_Ioo hab hu_mem fun x hx ↦
    lpEigenfun_ne_zero_of_mem_Ioo hx α,
    fun x hx ↦ ⟨lpEigenfun_ne_zero_of_mem_Ioo hx α,
      lpEigenfun_satisfies_sie hab h0 h1 hlam hx⟩⟩

/-- Solution non-uniqueness by perturbation in $L^p(\Omega)$ for $1 \le p < 2$ (Section 2.2):
adding `lpEigenfun a b α` to any $L^p(a, b)$ solution `u₀` with convergent Cauchy principal value
produces a distinct $L^p(a, b)$ solution to the same equation $(\lambda I - A_\Omega) u = f$. -/
theorem lp_nonuniqueness_add_of_lt_two {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp2 : p < 2) {α : ℂ} (hlo : 1 - 1 / p.toReal < α.re) (hhi : α.re < 1 / p.toReal)
    {lam : ℂ} (hlam : lam = -Complex.I * Complex.cot (Real.pi * α)) {u₀ f : ℝ → ℂ}
    (hu₀ : MemLp u₀ p (volume.restrict (Ioo a b)))
    (hpv : ∀ x ∈ Ioo a b, ∃ L : ℂ, Tendsto (fun ε : ℝ ↦
      (∫ y in a..(x - ε), u₀ y / ((y : ℂ) - x)) + (∫ y in (x + ε)..b, u₀ y / ((y : ℂ) - x)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 L))
    (hsie : ∀ x ∈ Ioo a b, lam * u₀ x - finiteHilbertApply a b u₀ x = f x) :
    ∃ hu₁ : MemLp (u₀ + lpEigenfun a b α) p (volume.restrict (Ioo a b)),
      hu₁.toLp (u₀ + lpEigenfun a b α) ≠ hu₀.toLp u₀ ∧
      ∀ x ∈ Ioo a b, (u₀ + lpEigenfun a b α) x ≠ u₀ x ∧
        lam * (u₀ + lpEigenfun a b α) x -
          finiteHilbertApply a b (u₀ + lpEigenfun a b α) x = f x := by
  have hp_top : p ≠ ∞ := (lt_of_lt_of_le hp2 le_top).ne
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have heig_mem : MemLp (lpEigenfun a b α) p (volume.restrict (Ioo a b)) :=
    (memLp_lpEigenfun_iff hab hp1 hp_top α).mpr ⟨hlo, hhi⟩
  have hu₁ : MemLp (u₀ + lpEigenfun a b α) p (volume.restrict (Ioo a b)) := hu₀.add heig_mem
  have heig_ne : heig_mem.toLp (lpEigenfun a b α) ≠ 0 :=
    toLp_ne_zero_of_ne_zero_Ioo hab heig_mem fun x hx ↦ lpEigenfun_ne_zero_of_mem_Ioo hx α
  have htoLp_ne : hu₁.toLp (u₀ + lpEigenfun a b α) ≠ hu₀.toLp u₀ := by
    intro heq
    apply heig_ne
    have hadd : hu₀.toLp u₀ + heig_mem.toLp (lpEigenfun a b α) = hu₀.toLp u₀ := by
      have hcoe : hu₁.toLp (u₀ + lpEigenfun a b α) =
          hu₀.toLp u₀ + heig_mem.toLp (lpEigenfun a b α) := by
        apply Lp.ext
        filter_upwards [hu₁.coeFn_toLp, Lp.coeFn_add (hu₀.toLp u₀)
          (heig_mem.toLp (lpEigenfun a b α)), hu₀.coeFn_toLp, heig_mem.coeFn_toLp]
          with x h1 h2 h3 h4
        rw [h1, h2]
        exact (congrArg₂ (· + ·) h3 h4).symm
      rwa [← hcoe]
    exact add_eq_left.mp hadd
  obtain ⟨h0, h1⟩ := re_strip_mem_unitIoo hp1 hp2 hlo hhi
  have hu₀_l1 : IntegrableOn u₀ (Ioo a b) volume := hu₀.integrable hp1
  have heig_l1 : IntegrableOn (lpEigenfun a b α) (Ioo a b) volume := heig_mem.integrable hp1
  refine ⟨hu₁, htoLp_ne, fun x hx ↦ ⟨?_, ?_⟩⟩
  · simp only [Pi.add_apply, ne_eq, add_eq_left]
    exact lpEigenfun_ne_zero_of_mem_Ioo hx α
  · obtain ⟨L₀, hL₀⟩ := hpv x hx
    have hadd_pv := finiteHilbertApply_add hx hu₀_l1 heig_l1 hL₀
      (tendsto_cauchyPV_lpEigenfun hab h0 h1 hx)
    rw [Pi.add_apply, hadd_pv]
    have h1' := hsie x hx
    have h2' := lpEigenfun_satisfies_sie hab h0 h1 hlam hx
    linear_combination h1' + h2'

/-- Non-uniqueness in $L^p(\Omega)$ ($1 \le p < 2$) parametrized by the spectral circle arc
`circleArc α₀` with $1 - \frac{1}{p} < \alpha_0 < \frac{1}{p}$. -/
theorem lp_eigenfun_nonuniqueness_of_cayley {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp2 : p < 2) {α₀ : ℝ} (hlo : 1 - 1 / p.toReal < α₀) (hhi : α₀ < 1 / p.toReal)
    {lam : ℂ} (hlam : lam ∈ circleArc α₀) :
    ∃ α : ℂ, α.re = α₀ ∧
      ∃ hu_mem : MemLp (lpEigenfun a b α) p (volume.restrict (Ioo a b)),
        hu_mem.toLp (lpEigenfun a b α) ≠ 0 ∧
        ∀ x ∈ Ioo a b, lpEigenfun a b α x ≠ 0 ∧
          lam * lpEigenfun a b α x - finiteHilbertApply a b (lpEigenfun a b α) x = 0 := by
  rcases hlam with ⟨hlam1, α, rfl, hcayley⟩
  obtain ⟨h0, h1⟩ := re_strip_mem_unitIoo hp1 hp2 hlo hhi
  have hsin := sin_pi_mul_ne_zero_of_re_Ioo h0 h1
  have hcot := (eq_neg_I_mul_cot_iff hlam1 hsin).mp hcayley
  obtain ⟨hu_mem, hne, hsie⟩ := lp_eigenfun_nonuniqueness_lt_two hab hp1 hp2 hlo hhi hcot
  exact ⟨α, rfl, hu_mem, hne, hsie⟩

/-- On the real spectral cut `(-1, 1)`, the Koppelman–Pincus generalized eigenfunction
`genEigenfun a b ξ` is a nontrivial homogeneous solution in $L^p(a, b)$ for $1 \le p < 2$,
while failing to belong to $L^2(a, b)$ (Section 2.2, line 213). -/
theorem lp_eigenfun_nonuniqueness_of_mem_Ioo {a b ξ : ℝ} (hab : a < b)
    (hξ1 : -1 < ξ) (hξ2 : ξ < 1) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp2 : p < 2) :
    ∃ hu_mem : MemLp (genEigenfun a b ξ) p (volume.restrict (Ioo a b)),
      hu_mem.toLp (genEigenfun a b ξ) ≠ 0 ∧
      ¬ MemLp (genEigenfun a b ξ) 2 (volume.restrict (Ioo a b)) ∧
      ∀ x ∈ Ioo a b, genEigenfun a b ξ x ≠ 0 ∧
        (ξ : ℂ) * genEigenfun a b ξ x - finiteHilbertApply a b (genEigenfun a b ξ) x = 0 := by
  have hp_top : p ≠ ∞ := (lt_of_lt_of_le hp2 le_top).ne
  obtain ⟨hmem_iff, heig⟩ := genEigenfun_memLp_and_eigen hab hξ1 hξ2 hp1 hp_top
  have hu_mem : MemLp (genEigenfun a b ξ) p (volume.restrict (Ioo a b)) := hmem_iff.mpr hp2
  have hnot2 : ¬ MemLp (genEigenfun a b ξ) 2 (volume.restrict (Ioo a b)) := by
    have h2 := (genEigenfun_memLp_and_eigen hab hξ1 hξ2 (p := 2) (by norm_num) (by norm_num)).1
    rw [h2]
    exact lt_irrefl _
  exact ⟨hu_mem,
    toLp_ne_zero_of_ne_zero_Ioo hab hu_mem fun x hx ↦ genEigenfun_ne_zero_of_mem_Ioo hx,
    hnot2, fun x hx ↦ ⟨genEigenfun_ne_zero_of_mem_Ioo hx, by rw [heig x hx, sub_self]⟩⟩

/-! ### 2. Uniqueness in $L^p(\Omega)$ for $p \ge 2$ and in $C^\alpha([a, b])$ -/

/-- Embedding $L^p((a, b); \mathbb{C}) \subseteq L^2((a, b); \mathbb{C})$ for
$2 \le p \le \infty$. -/
theorem memLp_two_of_le_Ioo {a b : ℝ} {p : ℝ≥0∞} (hp2 : 2 ≤ p) {u : ℝ → ℂ}
    (hu : MemLp u p (volume.restrict (Ioo a b))) :
    MemLp u 2 (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  exact hu.mono_exponent hp2

/-- Uniqueness of solutions in $L^p(a, b)$ ($2 \le p \le \infty$) for every $\lambda \in \mathbb{C}$
(Section 2.2, lines 232–233). -/
theorem uniqueness_of_memLp_ge_two {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp2 : 2 ≤ p)
    (lam : ℂ) {u₁ u₂ : ℝ → ℂ}
    (hu₁ : MemLp u₁ p (volume.restrict (Ioo a b)))
    (hu₂ : MemLp u₂ p (volume.restrict (Ioo a b)))
    (heq : (lam • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b)
        ((memLp_two_of_le_Ioo hp2 hu₁).toLp u₁) =
      (lam • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b)
        ((memLp_two_of_le_Ioo hp2 hu₂).toLp u₂)) :
    u₁ =ᵐ[volume.restrict (Ioo a b)] u₂ := by
  have hL2 := injective_sub_finiteHilbertOp hab lam heq
  have h1 := (memLp_two_of_le_Ioo hp2 hu₁).coeFn_toLp
  have h2 := (memLp_two_of_le_Ioo hp2 hu₂).coeFn_toLp
  filter_upwards [h1, h2] with x hx1 hx2
  rw [← hx1, ← hx2, hL2]

/-- Pointwise uniqueness in Hölder spaces $C^\alpha([a, b])$ ($0 < \alpha \le 1$) for the
singular integral equation $(\lambda I - A_\Omega) u = f$ across all $\lambda \in \mathbb{C}$. -/
theorem uniqueness_of_holder_sie {a b : ℝ} (hab : a < b) {K₁ K₂ α : ℝ≥0} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (lam : ℂ) {u₁ u₂ f : ℝ → ℂ}
    (hu₁ : HolderOnWith K₁ α u₁ (Icc a b)) (hu₂ : HolderOnWith K₂ α u₂ (Icc a b))
    (hsie₁ : ∀ x ∈ Ioo a b, lam * u₁ x - finiteHilbertApply a b u₁ x = f x)
    (hsie₂ : ∀ x ∈ Ioo a b, lam * u₂ x - finiteHilbertApply a b u₂ x = f x) :
    EqOn u₁ u₂ (Icc a b) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hc₁ : ContinuousOn u₁ (Icc a b) := hu₁.continuousOn hα0
  have hc₂ : ContinuousOn u₂ (Icc a b) := hu₂.continuousOn hα0
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₁
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₂
  have hm₁ : MemLp u₁ 2 (volume.restrict (Ioo a b)) :=
    MemLp.of_bound ((hc₁.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M₁
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          exact hM₁ x (Ioo_subset_Icc_self hx))
  have hm₂ : MemLp u₂ 2 (volume.restrict (Ioo a b)) :=
    MemLp.of_bound ((hc₂.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M₂
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          exact hM₂ x (Ioo_subset_Icc_self hx))
  have hbr₁ := finiteHilbertOp_ae_eq_finiteHilbertApply hab hα0 hα1 hu₁ hm₁
  have hbr₂ := finiteHilbertOp_ae_eq_finiteHilbertApply hab hα0 hα1 hu₂ hm₂
  have hop_eq : (lam • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b)
      (hm₁.toLp u₁) =
      (lam • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b)
      (hm₂.toLp u₂) := by
    apply Lp.ext
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      Lp.coeFn_sub (lam • hm₁.toLp u₁) (finiteHilbertOp a b (hm₁.toLp u₁)),
      Lp.coeFn_smul lam (hm₁.toLp u₁), hm₁.coeFn_toLp, hbr₁,
      Lp.coeFn_sub (lam • hm₂.toLp u₂) (finiteHilbertOp a b (hm₂.toLp u₂)),
      Lp.coeFn_smul lam (hm₂.toLp u₂), hm₂.coeFn_toLp, hbr₂]
      with x hx ha1 hb1 hc1 hd1 ha2 hb2 hc2 hd2
    change ((((lam • hm₁.toLp u₁ - finiteHilbertOp a b (hm₁.toLp u₁) :
      L2Interval a b) : ℝ → ℂ) x)) =
      ((((lam • hm₂.toLp u₂ - finiteHilbertOp a b (hm₂.toLp u₂) :
      L2Interval a b) : ℝ → ℂ) x))
    rw [ha1, Pi.sub_apply, hb1, Pi.smul_apply, smul_eq_mul, hc1, hd1,
      ha2, Pi.sub_apply, hb2, Pi.smul_apply, smul_eq_mul, hc2, hd2, hsie₁ x hx, hsie₂ x hx]
  have hae : u₁ =ᵐ[volume.restrict (Ioo a b)] u₂ := by
    have hL2 := injective_sub_finiteHilbertOp hab lam hop_eq
    filter_upwards [hm₁.coeFn_toLp, hm₂.coeFn_toLp] with x h1 h2
    rw [← h1, ← h2, hL2]
  have hioo : EqOn u₁ u₂ (Ioo a b) := by
    intro x hx
    by_contra hne
    have hcont_at₁ : ContinuousAt u₁ x := (hc₁ x (Ioo_subset_Icc_self hx)).continuousAt
      (Icc_mem_nhds hx.1 hx.2)
    have hcont_at₂ : ContinuousAt u₂ x := (hc₂ x (Ioo_subset_Icc_self hx)).continuousAt
      (Icc_mem_nhds hx.1 hx.2)
    have hev_ne : ∀ᶠ y in 𝓝 x, u₁ y ≠ u₂ y := by
      simpa [sub_eq_zero] using (hcont_at₁.sub hcont_at₂).eventually_ne (sub_ne_zero.mpr hne)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev_ne
    set δ' : ℝ := min δ (min (x - a) (b - x))
    have hδ' : 0 < δ' := lt_min hδ (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))
    have hsub : Ioo (x - δ') (x + δ') ⊆ Ioo a b := fun y hy ↦ by
      have h1 : δ' ≤ x - a := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : δ' ≤ b - x := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hnull : volume (Ioo (x - δ') (x + δ')) = 0 := by
      have hle : volume (Ioo (x - δ') (x + δ')) ≤
          volume.restrict (Ioo a b) {y : ℝ | u₁ y ≠ u₂ y} := by
        rw [← Measure.restrict_apply_self (μ := volume) (s := Ioo (x - δ') (x + δ'))]
        calc volume.restrict (Ioo (x - δ') (x + δ')) (Ioo (x - δ') (x + δ'))
            ≤ volume.restrict (Ioo a b) (Ioo (x - δ') (x + δ')) :=
              Measure.restrict_mono hsub le_rfl _
          _ ≤ volume.restrict (Ioo a b) {y : ℝ | u₁ y ≠ u₂ y} :=
              measure_mono fun y hy ↦ hball (by
                rw [Real.dist_eq, abs_lt]
                have hle' : δ' ≤ δ := min_le_left _ _
                exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      exact le_antisymm (hle.trans (ae_iff.mp hae).le) bot_le
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull
    linarith
  have hcl : ContinuousOn (fun x : ℝ ↦ u₁ x - u₂ x) (Icc a b) := hc₁.sub hc₂
  have hsub_cl : Icc a b ⊆ closure (Ioo a b) := by rw [closure_Ioo hab.ne]
  intro x hx
  have hmem_cl : x ∈ closure (Ioo a b) := hsub_cl hx
  rw [Metric.mem_closure_iff] at hmem_cl
  have hseq : ∃ s : ℕ → ℝ, (∀ n, s n ∈ Ioo a b) ∧ Tendsto s atTop (𝓝 x) := by
    choose s hs_mem hs_dist using fun n : ℕ ↦
      hmem_cl ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
    refine ⟨s, hs_mem, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    exact lt_trans ((dist_comm x (s n) ▸ (hs_dist n)).trans_le hle) hN
  obtain ⟨s, hs_mem, hs_tend⟩ := hseq
  have h0 : Tendsto (fun n : ℕ ↦ u₁ (s n) - u₂ (s n)) atTop (𝓝 (u₁ x - u₂ x)) :=
    (hcl x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hs_tend, .of_forall fun n ↦ Ioo_subset_Icc_self (hs_mem n)⟩)
  have hconst0 : (fun n : ℕ ↦ u₁ (s n) - u₂ (s n)) = fun _ ↦ (0 : ℂ) := funext fun n ↦ by
    rw [hioo (hs_mem n), sub_self]
  rw [hconst0] at h0
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h0).symm

/-! ### 3. Explicit `koppelmanPincusEquiv` of $1$ and Non-Existence on $[-1, 1]$ ($p \ge 2$) -/

/-- Constant function $1$ lies in $L^p((a, b); \mathbb{C})$ for every
$p : \mathbb{R}_{\ge 0}^\infty$. -/
theorem memLp_const_one_Ioo (a b : ℝ) (p : ℝ≥0∞) :
    MemLp (fun _ : ℝ ↦ (1 : ℂ)) p (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  exact memLp_const (1 : ℂ)


end Papers.arxiv_2303_13693
