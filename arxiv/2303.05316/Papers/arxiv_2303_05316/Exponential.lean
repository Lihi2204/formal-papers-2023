/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amol Sasane, "On a Banach algebra of entire
   functions with a weighted Hadamard multiplication", arXiv:2303.05316,
   https://arxiv.org/abs/2303.05316, DOI: https://doi.org/10.1016/j.jmaa.2023.128000. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Papers.arxiv_2303_05316.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Exponentials and Logarithms in $\mathcal{A}(\mathbf{p})$

This module formalizes Section 6 of Amol Sasane,
*On a Banach algebra of entire functions with a weighted Hadamard multiplication*
(`arXiv:2303.05316`, `6Entire_BA.tex`), establishing the pointwise
bound $\|f(z)\| \le \varepsilon(\|z\|) \|f\|$, pointwise and locally uniform convergence of
norm-convergent sequences, the Taylor series formula for $\exp f$, and surjectivity of the
exponential map onto the unit group of $\mathcal{A}(\mathbf{p})$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2303_05316`.

* `EntireHadamardAlgebra.one_norm_eq_tsum`,
  `EntireHadamardAlgebra.re_one_norm_eq_tsum`,
  `EntireHadamardAlgebra.norm_apply_le_tsum_mul_norm`,
  `EntireHadamardAlgebra.norm_apply_le_one_mul_norm`: evaluation bound
  $\|f(z)\| \le \varepsilon(\|z\|) \|f\|$ and real series representation of $\varepsilon(\|z\|)$.
* `EntireHadamardAlgebra.continuous_eval`,
  `EntireHadamardAlgebra.tendsto_apply_of_tendsto`,
  `EntireHadamardAlgebra.tendstoLocallyUniformly_of_tendsto`: continuity of point
  evaluation, pointwise convergence, and locally uniform convergence of norm-convergent sequences.
* `EntireHadamardAlgebra.continuous_charAlgHom`,
  `EntireHadamardAlgebra.coeff_exp`,
  `EntireHadamardAlgebra.exp_apply`: continuity of coordinate characters and explicit
  Taylor coefficient and power series formulas for `NormedSpace.exp f`.
* `EntireHadamardAlgebra.exp_add`,
  `EntireHadamardAlgebra.isUnit_exp`,
  `EntireHadamardAlgebra.exists_exp_eq_of_isUnit`,
  `EntireHadamardAlgebra.range_exp_eq_isUnit`: multiplicativity of `exp`,
  invertibility of exponentials, existence of logarithms for units, and equality
  $\exp(\mathcal{A}(\mathbf{p})) = \mathcal{A}(\mathbf{p})^{-1}$.

## Source correspondence

* `6Entire_BA.tex`
  (`\section{Exponentials in $\mathcal{A}(\mathbf{p})$}`, lines 658–734):
  - Lemma (lines 662–664): `EntireHadamardAlgebra.one_norm_eq_tsum`,
    `EntireHadamardAlgebra.norm_apply_le_tsum_mul_norm`,
    `EntireHadamardAlgebra.norm_apply_le_one_mul_norm`.
  - Remark on pointwise convergence (line 674):
    `EntireHadamardAlgebra.tendsto_apply_of_tendsto`,
    `EntireHadamardAlgebra.tendstoLocallyUniformly_of_tendsto`.
  - Lemma `\label{7_3_2023_1748}` (lines 676–680): `EntireHadamardAlgebra.coeff_exp`,
    `EntireHadamardAlgebra.exp_apply`.
  - Theorem (lines 716–718): `EntireHadamardAlgebra.exists_exp_eq_of_isUnit`,
    `EntireHadamardAlgebra.range_exp_eq_isUnit`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped Real

namespace Papers.arxiv_2303_05316

namespace EntireHadamardAlgebra

section PointwiseBounds

variable {p : EntireWeight}

private theorem summable_inv_mul_norm_pow (p : EntireWeight) (r : ℝ) (hr : 0 ≤ r) :
    Summable fun k : ℕ ↦ (p.weight k)⁻¹ * r ^ k := by
  simpa [abs_of_nonneg hr] using p.summable_inv_mul_pow r

/-- Evaluation of the multiplicative identity `(1 : 𝒜 p)` at the real radius `‖z‖` equals the
complex cast of the nonnegative series `∑' k, (p.weight k)⁻¹ * ‖z‖ ^ k`. -/
theorem one_norm_eq_tsum (p : EntireWeight) (z : ℂ) :
    (1 : 𝒜 p) (‖z‖ : ℂ) = ↑(∑' k : ℕ, (p.weight k)⁻¹ * ‖z‖ ^ k) := by
  rw [one_apply, Complex.ofReal_tsum]
  exact tsum_congr fun k ↦ by simp

/-- The real part of `(1 : 𝒜 p) (‖z‖ : ℂ)` equals `∑' k, (p.weight k)⁻¹ * ‖z‖ ^ k`. -/
theorem re_one_norm_eq_tsum (p : EntireWeight) (z : ℂ) :
    ((1 : 𝒜 p) (‖z‖ : ℂ)).re = ∑' k : ℕ, (p.weight k)⁻¹ * ‖z‖ ^ k := by
  rw [one_norm_eq_tsum, Complex.ofReal_re]

/-- Pointwise norm bound in terms of the real weight series:
`‖f z‖ ≤ (∑' k : ℕ, (p.weight k)⁻¹ * ‖z‖ ^ k) * ‖f‖`. -/
theorem norm_apply_le_tsum_mul_norm (f : 𝒜 p) (z : ℂ) :
    ‖f z‖ ≤ (∑' k : ℕ, (p.weight k)⁻¹ * ‖z‖ ^ k) * ‖f‖ := by
  have hs_rhs : Summable fun k : ℕ ↦ ((p.weight k)⁻¹ * ‖z‖ ^ k) * ‖f‖ :=
    (summable_inv_mul_norm_pow p ‖z‖ (norm_nonneg z)).mul_right ‖f‖
  have hle : ∀ k : ℕ, ‖f.coeff k * z ^ k‖ ≤ ((p.weight k)⁻¹ * ‖z‖ ^ k) * ‖f‖ := by
    intro k
    have hpos : 0 < p.weight k := p.pos k
    calc
      ‖f.coeff k * z ^ k‖ = ((p.weight k)⁻¹ * ‖z‖ ^ k) * (p.weight k * ‖f.coeff k‖) := by
        rw [norm_mul, norm_pow]; field_simp [hpos.ne']
      _ ≤ ((p.weight k)⁻¹ * ‖z‖ ^ k) * ‖f‖ := by
        gcongr
        exact weight_mul_norm_coeff_le_norm f k
  have hs_norm : Summable fun k : ℕ ↦ ‖f.coeff k * z ^ k‖ :=
    hs_rhs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  calc
    ‖f z‖ = ‖∑' k : ℕ, f.coeff k * z ^ k‖ := by rw [f.tsum_taylor z]
    _ ≤ ∑' k : ℕ, ‖f.coeff k * z ^ k‖ := norm_tsum_le_tsum_norm hs_norm
    _ ≤ ∑' k : ℕ, ((p.weight k)⁻¹ * ‖z‖ ^ k) * ‖f‖ := hs_norm.tsum_le_tsum hle hs_rhs
    _ = (∑' k : ℕ, (p.weight k)⁻¹ * ‖z‖ ^ k) * ‖f‖ := tsum_mul_right

/-- Pointwise norm bound in terms of the identity element evaluated at `‖z‖`:
`‖f z‖ ≤ ((1 : 𝒜 p) (‖z‖ : ℂ)).re * ‖f‖`. -/
theorem norm_apply_le_one_mul_norm (f : 𝒜 p) (z : ℂ) :
    ‖f z‖ ≤ ((1 : 𝒜 p) (‖z‖ : ℂ)).re * ‖f‖ := by
  rw [re_one_norm_eq_tsum]
  exact norm_apply_le_tsum_mul_norm f z

end PointwiseBounds

section Convergence

variable {p : EntireWeight}

private theorem tsum_inv_mul_pow_le_of_le (p : EntireWeight) {r R : ℝ} (hr : 0 ≤ r) (hR : r ≤ R) :
    (∑' k : ℕ, (p.weight k)⁻¹ * r ^ k) ≤ ∑' k : ℕ, (p.weight k)⁻¹ * R ^ k := by
  refine (summable_inv_mul_norm_pow p r hr).tsum_le_tsum (fun k ↦ ?_)
    (summable_inv_mul_norm_pow p R (hr.trans hR))
  have hw : 0 ≤ (p.weight k)⁻¹ := inv_nonneg.mpr (p.nonneg k)
  gcongr

/-- Point evaluation `f ↦ f z` is a continuous map `𝒜 p → ℂ` for every `z : ℂ`. -/
theorem continuous_eval (p : EntireWeight) (z : ℂ) :
    Continuous (fun f : 𝒜 p ↦ f z) := by
  let evalLM : 𝒜 p →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ f z
      map_add' := fun f g ↦ rfl
      map_smul' := fun c f ↦ rfl }
  refine AddMonoidHomClass.continuous_of_bound evalLM (∑' k : ℕ, (p.weight k)⁻¹ * ‖z‖ ^ k) fun f ↦
    norm_apply_le_tsum_mul_norm f z

/-- Norm convergence in `𝒜 p` implies pointwise convergence at every `z : ℂ`. -/
theorem tendsto_apply_of_tendsto {f : ℕ → 𝒜 p} {g : 𝒜 p}
    (hf : Filter.Tendsto f Filter.atTop (𝓝 g)) (z : ℂ) :
    Filter.Tendsto (fun n ↦ f n z) Filter.atTop (𝓝 (g z)) :=
  ((continuous_eval p z).tendsto g).comp hf

/-- Norm convergence in `𝒜 p` implies locally uniform convergence on `ℂ`. -/
theorem tendstoLocallyUniformly_of_tendsto {f : ℕ → 𝒜 p} {g : 𝒜 p}
    (hf : Filter.Tendsto f Filter.atTop (𝓝 g)) :
    TendstoLocallyUniformly (fun n z ↦ f n z) (fun z ↦ g z) Filter.atTop := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε z₀
  refine ⟨Metric.ball z₀ 1, Metric.ball_mem_nhds z₀ zero_lt_one, ?_⟩
  set C : ℝ := ∑' k : ℕ, (p.weight k)⁻¹ * (‖z₀‖ + 1) ^ k
  have hC_nonneg : 0 ≤ C := tsum_nonneg fun k ↦ by
    have := p.nonneg k
    positivity
  have hnorm_tendsto : Filter.Tendsto (fun n ↦ ‖f n - g‖) Filter.atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hf
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ‖f n - g‖ < ε / (C + 1) :=
    hnorm_tendsto.eventually (gt_mem_nhds (div_pos hε (by linarith)))
  refine hev.mono fun n hn y hy ↦ ?_
  have hy_norm : ‖y‖ ≤ ‖z₀‖ + 1 := by
    have hdist : ‖y - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    calc
      ‖y‖ = ‖(y - z₀) + z₀‖ := by ring_nf
      _ ≤ ‖y - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖z₀‖ := by linarith
      _ = ‖z₀‖ + 1 := add_comm _ _
  have htsum_le : (∑' k : ℕ, (p.weight k)⁻¹ * ‖y‖ ^ k) ≤ C :=
    tsum_inv_mul_pow_le_of_le p (norm_nonneg y) hy_norm
  calc
    dist (g y) (f n y) = ‖f n y - g y‖ := by rw [dist_comm, dist_eq_norm]
    _ = ‖(f n - g) y‖ := rfl
    _ ≤ (∑' k : ℕ, (p.weight k)⁻¹ * ‖y‖ ^ k) * ‖f n - g‖ := norm_apply_le_tsum_mul_norm (f n - g) y
    _ ≤ C * ‖f n - g‖ := mul_le_mul_of_nonneg_right htsum_le (norm_nonneg _)
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hn.le hC_nonneg
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith

end Convergence

section ExponentialMap

variable {p : EntireWeight}

/-- Every coordinate character `charAlgHom p k : 𝒜 p →ₐ[ℂ] ℂ` is continuous. -/
theorem continuous_charAlgHom (p : EntireWeight) (k : ℕ) :
    Continuous (charAlgHom p k) := by
  refine AddMonoidHomClass.continuous_of_bound (charAlgHom p k) 1 fun f ↦ ?_
  rw [one_mul]
  exact norm_charAlgHom_apply_le p k f

/-- The `k`-th Taylor coefficient of `NormedSpace.exp f` equals
`Complex.exp ((p.weight k : ℂ) * f.coeff k) / (p.weight k : ℂ)`. -/
@[simp]
theorem coeff_exp (f : 𝒜 p) (k : ℕ) :
    (NormedSpace.exp f).coeff k =
      Complex.exp ((p.weight k : ℂ) * f.coeff k) / (p.weight k : ℂ) := by
  have hk : (p.weight k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (p.ne_zero k)
  have hmap : charAlgHom p k (NormedSpace.exp f) = NormedSpace.exp (charAlgHom p k f) :=
    NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (charAlgHom p k) (continuous_charAlgHom p k) f
      ((NormedSpace.expSeries_radius_eq_top ℂ (𝒜 p)).symm ▸ edist_lt_top _ _)
  rw [charAlgHom_apply, charAlgHom_apply, ← Complex.exp_eq_exp_ℂ] at hmap
  exact (eq_div_iff_mul_eq hk).mpr (by rw [mul_comm, hmap])

/-- Power series formula for `(NormedSpace.exp f) z` at `z : ℂ`. -/
theorem exp_apply (f : 𝒜 p) (z : ℂ) :
    (NormedSpace.exp f) z =
      ∑' k : ℕ, (Complex.exp ((p.weight k : ℂ) * f.coeff k) / (p.weight k : ℂ)) * z ^ k := by
  rw [← (NormedSpace.exp f).tsum_taylor z]
  exact tsum_congr fun k ↦ by rw [coeff_exp]

/-- The exponential map on `𝒜 p` turns addition into multiplication:
`NormedSpace.exp (f + g) = NormedSpace.exp f * NormedSpace.exp g`. -/
theorem exp_add (f g : 𝒜 p) :
    NormedSpace.exp (f + g) = NormedSpace.exp f * NormedSpace.exp g :=
  NormedSpace.exp_add_of_mem_ball (𝕂 := ℂ)
    ((NormedSpace.expSeries_radius_eq_top ℂ (𝒜 p)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ (𝒜 p)).symm ▸ edist_lt_top _ _)

/-- The exponential `NormedSpace.exp f` of any element `f : 𝒜 p` is a unit in `𝒜 p`. -/
theorem isUnit_exp (f : 𝒜 p) : IsUnit (NormedSpace.exp f) :=
  NormedSpace.isUnit_exp_of_mem_ball (𝕂 := ℂ)
    ((NormedSpace.expSeries_radius_eq_top ℂ (𝒜 p)).symm ▸ edist_lt_top _ _)

private theorem norm_complex_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  calc
    ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
    _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |z.re| + |z.im| := by simp [Complex.norm_real]

private theorem abs_le_max_abs_of_le {a x b : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    |x| ≤ max |a| |b| :=
  abs_le.mpr ⟨by linarith [neg_le_abs a, le_max_left |a| |b|],
    hb.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩

/-- Every invertible element `g : 𝒜 p` admits a logarithm `f : 𝒜 p` with
`NormedSpace.exp f = g`. -/
theorem exists_exp_eq_of_isUnit {g : 𝒜 p} (hg : IsUnit g) :
    ∃ f : 𝒜 p, NormedSpace.exp f = g := by
  obtain ⟨δ, hδ, hlow⟩ := isUnit_iff_exists_pos_lower_bound.mp hg
  let a : ℕ → ℂ := fun k ↦ Complex.log ((p.weight k : ℂ) * g.coeff k) / (p.weight k : ℂ)
  have hw_lower : ∀ k : ℕ, δ ≤ ‖(p.weight k : ℂ) * g.coeff k‖ := fun k ↦ by
    have hpos : 0 < p.weight k := p.pos k
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    calc
      δ = p.weight k * (δ / p.weight k) := by field_simp [hpos.ne']
      _ ≤ p.weight k * ‖g.coeff k‖ := mul_le_mul_of_nonneg_left (hlow k) hpos.le
  have hw_ne : ∀ k : ℕ, (p.weight k : ℂ) * g.coeff k ≠ 0 := fun k ↦
    norm_ne_zero_iff.mp (lt_of_lt_of_le hδ (hw_lower k)).ne'
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ p.weight k * ‖a k‖) := by
    refine ⟨max |Real.log δ| |Real.log (‖g‖ + 1)| + π, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hpos : 0 < p.weight k := p.pos k
    have hnorm_a : p.weight k * ‖a k‖ = ‖Complex.log ((p.weight k : ℂ) * g.coeff k)‖ := by
      dsimp only [a]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      field_simp [hpos.ne']
    dsimp only
    rw [hnorm_a]
    have hnorm_w_pos : 0 < ‖(p.weight k : ℂ) * g.coeff k‖ := hδ.trans_le (hw_lower k)
    have hnorm_w_le : ‖(p.weight k : ℂ) * g.coeff k‖ ≤ ‖g‖ + 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      exact (weight_mul_norm_coeff_le_norm g k).trans (by linarith)
    have hlog_re : |((Complex.log ((p.weight k : ℂ) * g.coeff k)).re)| ≤
        max |Real.log δ| |Real.log (‖g‖ + 1)| := by
      rw [Complex.log_re]
      exact abs_le_max_abs_of_le (Real.log_le_log hδ (hw_lower k))
        (Real.log_le_log hnorm_w_pos hnorm_w_le)
    have hlog_im : |((Complex.log ((p.weight k : ℂ) * g.coeff k)).im)| ≤ π :=
      abs_le.mpr ⟨(Complex.neg_pi_lt_log_im _).le, Complex.log_im_le_pi _⟩
    exact (norm_complex_le_abs_re_add_abs_im _).trans (add_le_add hlog_re hlog_im)
  refine ⟨ofSeq a hbdd, ext_coeff fun k ↦ ?_⟩
  have hk : (p.weight k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (p.ne_zero k)
  rw [coeff_exp, coeff_ofSeq]
  dsimp only [a]
  rw [mul_div_cancel₀ _ hk, Complex.exp_log (hw_ne k), mul_div_cancel_left₀ _ hk]

/-- The image of `NormedSpace.exp` on `𝒜 p` equals the group of units `{g : 𝒜 p | IsUnit g}`. -/
theorem range_exp_eq_isUnit (p : EntireWeight) :
    Set.range (NormedSpace.exp : 𝒜 p → 𝒜 p) = {g : 𝒜 p | IsUnit g} := by
  ext g
  refine ⟨?_, fun hg ↦ exists_exp_eq_of_isUnit hg⟩
  rintro ⟨f, rfl⟩
  exact isUnit_exp f

end ExponentialMap

end EntireHadamardAlgebra

end Papers.arxiv_2303_05316
