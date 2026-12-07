module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Areshidze, L. -E. Persson, G. Tephnadze,
   "On the divergence of F\'ejer means with respect to Vilenkin systems on the set of measure
   zero", arXiv:2311.13780 (v2), https://arxiv.org/abs/2311.13780. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Vilenkin.FejerKernel

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Vilenkin Fourier Bridges, Cesàro–Fejér Identities, and Cylinder Polynomials

This module establishes the Vilenkin–Fourier coefficient and Cesàro–Fejér bridges together with
the Section 3 general remark constructing high-frequency Vilenkin polynomials supported on finite
unions of Vilenkin cylinders in `arXiv:2311.13780v2`.

## Main declarations

- `Papers.arxiv_2311_13780.vilenkinFun_radix_add`,
  `Papers.arxiv_2311_13780.fourierCoeff_finsetSum_vilenkinFun`,
  `Papers.arxiv_2311_13780.norm_fourierCoeff_le_eLpNorm`,
  `Papers.arxiv_2311_13780.tendsto_fourierCoeff_of_tendsto_eLpNorm`: frequency-shift,
  coefficient extraction, and `L^q` continuity of Vilenkin–Fourier coefficients.
- `Papers.arxiv_2311_13780.fejerMeanMultiplier`,
  `Papers.arxiv_2311_13780.fejerKernelMultiplier`,
  `Papers.arxiv_2311_13780.fejerMean_eq_sum`,
  `Papers.arxiv_2311_13780.fejerMeanMultiplier_eq_shifted_avg`,
  `Papers.arxiv_2311_13780.fejerMean_succ_eq_mul_fejerMeanMultiplier`,
  `Papers.arxiv_2311_13780.tendsto_fejerMean_iff_tendsto_fejerMeanMultiplier`,
  `Papers.arxiv_2311_13780.tendsto_fejerMean_of_tendsto_partialSum`,
  `Papers.arxiv_2311_13780.not_tendsto_partialSum_of_not_tendsto_fejerMean`: exact
  Cesàro–Fejér summation-by-parts identities and Cesàro regularity.
- `Papers.arxiv_2311_13780.indicator_cylinder_eq_dirichletKernel`,
  `Papers.arxiv_2311_13780.indicator_cylinder_eq_sum_vilenkinFun`,
  `Papers.arxiv_2311_13780.exists_vilenkinPoly_general_remark`: cylinder-indicator formulas
  and Section 3 general remark on Vilenkin polynomials on finite unions of cylinders.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.13780v2`):
- Cesàro–Fejér identities (L259–261) and Cesàro regularity (`Theorem_11111`):
  `Papers.arxiv_2311_13780.fejerMeanMultiplier`,
  `Papers.arxiv_2311_13780.fejerKernelMultiplier`,
  `Papers.arxiv_2311_13780.fejerMean_eq_sum`,
  `Papers.arxiv_2311_13780.fejerMeanMultiplier_eq_shifted_avg`,
  `Papers.arxiv_2311_13780.tendsto_fejerMean_of_tendsto_partialSum`.
- Cylinder indicator formula `\eqref{1dn}` and general remark (L310–320):
  `Papers.arxiv_2311_13780.indicator_cylinder_eq_dirichletKernel`,
  `Papers.arxiv_2311_13780.indicator_cylinder_eq_sum_vilenkinFun`,
  `Papers.arxiv_2311_13780.exists_vilenkinPoly_general_remark`.

## Formalization Notes

Documents the discrepancy at `main.tex` L259–261 between the zero-indexed Cesàro averages
`Vilenkin.fejerMean` / `Vilenkin.fejerKernel` and the triangular-multiplier sums
`fejerMeanMultiplier` / `fejerKernelMultiplier`, together with their exact asymptotic equivalence
`tendsto_fejerMean_iff_tendsto_fejerMeanMultiplier`. See `README.md#formalization-notes`.
-/

public section

open Filter Set Finset MeasureTheory PaperLib
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2311_13780

/-! ### Section 1: Vilenkin Fourier and Cesàro–Fejér Bridges -/

/-- Frequency-shift multiplicative law `\psi_{M_k + u}(x) = \psi_{M_k}(x) \psi_u(x)` for
`u < M_k`. -/
theorem vilenkinFun_radix_add {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {u k : ℕ}
    (hu : u < Vilenkin.radix m k) (x : Vilenkin.Group m) :
    Vilenkin.vilenkinFun m (Vilenkin.radix m k + u) x =
      Vilenkin.vilenkinFun m (Vilenkin.radix m k) x * Vilenkin.vilenkinFun m u x := by
  have h1 : 1 < m k := lt_of_lt_of_le (by decide) (hm k)
  rw [add_comm (Vilenkin.radix m k) u, ← one_mul (Vilenkin.radix m k),
    Vilenkin.vilenkinFun_add_mul_radix hm hu h1 x, pow_one, one_mul,
    ← Vilenkin.vilenkinFun_radix hm k x]

/-- Fourier coefficient extraction for finite Vilenkin polynomials. -/
theorem fourierCoeff_finsetSum_vilenkinFun {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (s : Finset ℕ) (c : ℕ → ℂ) (k : ℕ) :
    Vilenkin.fourierCoeff m hm
        (fun x ↦ ∑ j ∈ s, c j * Vilenkin.vilenkinFun m j x) k =
      if k ∈ s then c k else 0 := by
  classical
  have hint : ∀ j ∈ s, Integrable
      (fun x ↦ (c j * Vilenkin.vilenkinFun m j x) * star (Vilenkin.vilenkinFun m k x))
      (Vilenkin.haarMeasure m hm) := fun j _ ↦ by
    have hm1 : MemLp (fun x ↦ c j * Vilenkin.vilenkinFun m j x *
        star (Vilenkin.vilenkinFun m k x)) 1 (Vilenkin.haarMeasure m hm) :=
      MemLp.of_bound
        ((((Vilenkin.measurable_vilenkinFun m j).const_mul (c j)).mul
          ((continuous_star (R := ℂ)).measurable.comp
            (Vilenkin.measurable_vilenkinFun m k))).aestronglyMeasurable)
        ‖c j‖ (ae_of_all _ fun x ↦ by
          rw [norm_mul, norm_mul, Vilenkin.norm_vilenkinFun, mul_one, norm_star,
            Vilenkin.norm_vilenkinFun, mul_one])
    exact hm1.integrable le_rfl
  rw [Vilenkin.fourierCoeff_def]
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum s hint]
  have hterm : ∀ j ∈ s,
      (∫ x, c j * Vilenkin.vilenkinFun m j x * star (Vilenkin.vilenkinFun m k x)
        ∂Vilenkin.haarMeasure m hm) = if j = k then c j else 0 := fun j _ ↦ by
    simp_rw [mul_assoc]
    rw [integral_const_mul, Vilenkin.integral_vilenkinFun_mul_conj hm j k]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ∈ s
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ ite_eq_right fun h ↦ hjk h)
        (fun hn ↦ absurd hk hn),
      ite_eq_left rfl, ite_eq_left hk]
  · rw [Finset.sum_eq_zero, ite_eq_right hk]
    intro j hj
    exact ite_eq_right (by rintro rfl; exact hk hj)

/-- `L^q` (`q ≥ 1`) bound on Vilenkin–Fourier coefficients: `‖f^(k)‖ ≤ (eLpNorm f q μ).toReal`. -/
theorem norm_fourierCoeff_le_eLpNorm {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {f : Vilenkin.Group m → ℂ}
    (hf : MemLp f q (Vilenkin.haarMeasure m hm)) (k : ℕ) :
    ‖Vilenkin.fourierCoeff m hm f k‖ ≤
      (eLpNorm f q (Vilenkin.haarMeasure m hm)).toReal := by
  have hf1 : Integrable f (Vilenkin.haarMeasure m hm) := hf.integrable hq
  have heq : (∫ x, ‖f x‖ ∂Vilenkin.haarMeasure m hm) =
      (eLpNorm f 1 (Vilenkin.haarMeasure m hm)).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf1.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hf1,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hle : eLpNorm f 1 (Vilenkin.haarMeasure m hm) ≤
      eLpNorm f q (Vilenkin.haarMeasure m hm) :=
    eLpNorm_le_eLpNorm_of_exponent_le hq
  refine (Vilenkin.norm_fourierCoeff_le m hm f k).trans ?_
  rw [heq]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top hle

/-- Convergence of `eLpNorm` (`q ≥ 1`) implies convergence of every Vilenkin–Fourier coefficient. -/
theorem tendsto_fourierCoeff_of_tendsto_eLpNorm {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {F : ℕ → Vilenkin.Group m → ℂ} {f : Vilenkin.Group m → ℂ}
    (hF : ∀ N, MemLp (F N) q (Vilenkin.haarMeasure m hm))
    (hf : MemLp f q (Vilenkin.haarMeasure m hm))
    (htend : Tendsto (fun N ↦ eLpNorm (F N - f) q (Vilenkin.haarMeasure m hm))
      atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun N ↦ Vilenkin.fourierCoeff m hm (F N) k) atTop
      (𝓝 (Vilenkin.fourierCoeff m hm f k)) := by
  have htoReal : Tendsto
      (fun N ↦ (eLpNorm (F N - f) q (Vilenkin.haarMeasure m hm)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htoReal
    (fun _ ↦ norm_nonneg _) fun N ↦ ?_
  rw [← Vilenkin.fourierCoeff_sub hm ((hF N).integrable hq) (hf.integrable hq) k]
  exact norm_fourierCoeff_le_eLpNorm hm hq ((hF N).sub hf) k

/-- Triangular-multiplier Fejér sum `∑_{k=0}^{n-1} (1 - k/n) f^(k) ψ_k(x)` matching the RHS
of `main.tex` L259 and `\eqref{363}`. -/
noncomputable def fejerMeanMultiplier (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (f : Vilenkin.Group m → ℂ) (x : Vilenkin.Group m) : ℂ :=
  ∑ k ∈ Finset.range n,
    (1 - (k : ℂ) / (n : ℂ)) * Vilenkin.fourierCoeff m hm f k * Vilenkin.vilenkinFun m k x

/-- Definitional formula for `fejerMeanMultiplier`. -/
theorem fejerMeanMultiplier_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (f : Vilenkin.Group m → ℂ) (x : Vilenkin.Group m) :
    fejerMeanMultiplier m hm n f x =
      ∑ k ∈ Finset.range n,
        (1 - (k : ℂ) / (n : ℂ)) * Vilenkin.fourierCoeff m hm f k *
          Vilenkin.vilenkinFun m k x := by
  rw [fejerMeanMultiplier]

/-- Base value `fejerMeanMultiplier m hm 0 f x = 0`. -/
@[simp]
theorem fejerMeanMultiplier_zero (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (f : Vilenkin.Group m → ℂ) (x : Vilenkin.Group m) :
    fejerMeanMultiplier m hm 0 f x = 0 := by
  simp [fejerMeanMultiplier_def]

/-- Triangular-multiplier Fejér kernel `∑_{k=0}^{n-1} (1 - k/n) ψ_k(x)` matching the RHS of
`main.tex` L260. -/
noncomputable def fejerKernelMultiplier (m : ℕ → ℕ) (n : ℕ) (x : Vilenkin.Group m) : ℂ :=
  ∑ k ∈ Finset.range n, (1 - (k : ℂ) / (n : ℂ)) * Vilenkin.vilenkinFun m k x

/-- Definitional formula for `fejerKernelMultiplier`. -/
theorem fejerKernelMultiplier_def (m : ℕ → ℕ) (n : ℕ) (x : Vilenkin.Group m) :
    fejerKernelMultiplier m n x =
      ∑ k ∈ Finset.range n, (1 - (k : ℂ) / (n : ℂ)) * Vilenkin.vilenkinFun m k x := by
  rw [fejerKernelMultiplier]

/-- Base value `fejerKernelMultiplier m 0 x = 0`. -/
@[simp]
theorem fejerKernelMultiplier_zero (m : ℕ → ℕ) (x : Vilenkin.Group m) :
    fejerKernelMultiplier m 0 x = 0 := by
  simp [fejerKernelMultiplier_def]

private lemma sum_range_sum_range_eq (a : ℕ → ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range j, a k =
      ∑ k ∈ Finset.range n, ((n - (k + 1) : ℕ) : ℂ) * a k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero,
      zero_mul, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.1 hk
    have hsub : ((n - (k + 1) : ℕ) : ℂ) + 1 = ((n + 1 - (k + 1) : ℕ) : ℂ) := by
      norm_cast
      omega
    rw [← add_one_mul, hsub]

private lemma sum_range_sum_range_succ_eq (a : ℕ → ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (j + 1), a k =
      ∑ k ∈ Finset.range n, ((n - k : ℕ) : ℂ) * a k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ,
      add_comm (∑ k ∈ Finset.range n, a k) (a n), ← add_assoc,
      add_right_comm _ (a n), ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.1 hk
      have hsub : ((n - k : ℕ) : ℂ) + 1 = ((n + 1 - k : ℕ) : ℂ) := by
        norm_cast
        omega
      rw [← add_one_mul, hsub]
    · simp

/-- Exact summation-by-parts formula for the canonical zero-indexed Cesàro Fejér mean:
`Vilenkin.fejerMean m hm n f x = ∑ k < n, (1 - (k + 1) / n) f^(k) ψ_k(x)`. -/
theorem fejerMean_eq_sum (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (f : Vilenkin.Group m → ℂ) (x : Vilenkin.Group m) :
    Vilenkin.fejerMean m hm n f x =
      ∑ k ∈ Finset.range n,
        (1 - ((k + 1 : ℕ) : ℂ) / (n : ℂ)) * Vilenkin.fourierCoeff m hm f k *
          Vilenkin.vilenkinFun m k x := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [Vilenkin.fejerMean_def]
    simp_rw [Vilenkin.partialSum_def]
    rw [sum_range_sum_range_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k + 1 ≤ n := Finset.mem_range.1 hk
    have hcoeff : (n : ℂ)⁻¹ * ((n - (k + 1) : ℕ) : ℂ) = 1 - ((k + 1 : ℕ) : ℂ) / (n : ℂ) := by
      rw [Nat.cast_sub hk_le]
      field_simp [hn_c]
    rw [← mul_assoc, hcoeff, mul_assoc]

/-- Summation-by-parts formula identifying `fejerMeanMultiplier` with the shifted Cesàro average
`n⁻¹ ∑ k < n, S_{k + 1} f(x)`. -/
theorem fejerMeanMultiplier_eq_shifted_avg (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (f : Vilenkin.Group m → ℂ) (x : Vilenkin.Group m) :
    fejerMeanMultiplier m hm n f x =
      (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, Vilenkin.partialSum m hm (k + 1) f x := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [fejerMeanMultiplier_def]
    simp_rw [Vilenkin.partialSum_def]
    rw [sum_range_sum_range_succ_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := (Finset.mem_range.1 hk).le
    have hcoeff : (n : ℂ)⁻¹ * ((n - k : ℕ) : ℂ) = 1 - (k : ℂ) / (n : ℂ) := by
      rw [Nat.cast_sub hk_le]
      field_simp [hn_c]
    rw [← mul_assoc, hcoeff, mul_assoc]

/-- Exact algebraic relation between `Vilenkin.fejerMean` at `n + 1` and `fejerMeanMultiplier` at
`n`: `Vilenkin.fejerMean m hm (n + 1) f x = (n / (n + 1)) * fejerMeanMultiplier m hm n f x`. -/
theorem fejerMean_succ_eq_mul_fejerMeanMultiplier (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (f : Vilenkin.Group m → ℂ) (x : Vilenkin.Group m) :
    Vilenkin.fejerMean m hm (n + 1) f x =
      ((n : ℂ) / ((n + 1 : ℕ) : ℂ)) * fejerMeanMultiplier m hm n f x := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Vilenkin.fejerMean_def]
  · have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [Vilenkin.fejerMean_def, Finset.sum_range_succ', Vilenkin.partialSum_zero, add_zero,
      fejerMeanMultiplier_eq_shifted_avg, ← mul_assoc]
    congr 1
    field_simp [hn_c]

/-- Convergence of the canonical Fejér means `Vilenkin.fejerMean` at `x` is equivalent to
convergence of `fejerMeanMultiplier` at `x`. -/
theorem tendsto_fejerMean_iff_tendsto_fejerMeanMultiplier (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (f : Vilenkin.Group m → ℂ) (x : Vilenkin.Group m) (L : ℂ) :
    Tendsto (fun n ↦ Vilenkin.fejerMean m hm n f x) atTop (𝓝 L) ↔
      Tendsto (fun n ↦ fejerMeanMultiplier m hm n f x) atTop (𝓝 L) := by
  have hrat1 : Tendsto (fun n : ℕ ↦ (n : ℂ) / ((n + 1 : ℕ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have hreal : Tendsto (fun n : ℕ ↦ ((1 : ℝ) + (n : ℝ)⁻¹)⁻¹) atTop (𝓝 (((1 : ℝ) + 0)⁻¹)) :=
      (tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).inv₀
        (by norm_num)
    have hc : Tendsto (fun n : ℕ ↦ ((((1 : ℝ) + (n : ℝ)⁻¹)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      simpa only [Function.comp_def, add_zero, inv_one, Complex.ofReal_one] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal)
    refine hc.congr' (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
    have hn_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hn)
    have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hn)
    have hn1_c : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    push_cast
    field_simp [hn_r, hn_c, hn1_c]
  have hrat2 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) / (n : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have hreal : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 ((1 : ℝ) + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hc : Tendsto (fun n : ℕ ↦ (((1 : ℝ) + (n : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      simpa only [Function.comp_def, add_zero, Complex.ofReal_one] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal)
    refine hc.congr' (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
    have hn_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hn)
    have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hn)
    push_cast
    field_simp [hn_r, hn_c]
  constructor
  · intro hL
    have hshift : Tendsto (fun n ↦ Vilenkin.fejerMean m hm (n + 1) f x) atTop (𝓝 L) :=
      (tendsto_add_atTop_iff_nat 1).2 hL
    have hprod := hrat2.mul hshift
    rw [one_mul] at hprod
    refine hprod.congr' (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
    rw [fejerMean_succ_eq_mul_fejerMeanMultiplier, ← mul_assoc]
    have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hn)
    have hn1_c : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    field_simp [hn_c, hn1_c]
  · intro hL
    rw [← tendsto_add_atTop_iff_nat 1]
    have hprod := hrat1.mul hL
    rw [one_mul] at hprod
    exact hprod.congr fun n ↦ (fejerMean_succ_eq_mul_fejerMeanMultiplier m hm n f x).symm

/-- Cesàro regularity for Vilenkin series: pointwise convergence of `Vilenkin.partialSum m hm n f x`
implies pointwise convergence of `Vilenkin.fejerMean m hm n f x` to the same limit. -/
theorem tendsto_fejerMean_of_tendsto_partialSum (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (f : Vilenkin.Group m → ℂ) (x : Vilenkin.Group m) {L : ℂ}
    (hL : Tendsto (fun n ↦ Vilenkin.partialSum m hm n f x) atTop (𝓝 L)) :
    Tendsto (fun n ↦ Vilenkin.fejerMean m hm n f x) atTop (𝓝 L) := by
  have hces := hL.cesaro_smul
  refine hces.congr fun n ↦ ?_
  rw [Vilenkin.fejerMean_def, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Contrapositive Cesàro regularity: divergence of `Vilenkin.fejerMean` at `x` implies divergence
of `Vilenkin.partialSum` at `x`. -/
theorem not_tendsto_partialSum_of_not_tendsto_fejerMean (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (f : Vilenkin.Group m → ℂ) (x : Vilenkin.Group m)
    (hdiv : ¬ ∃ L : ℂ, Tendsto (fun n ↦ Vilenkin.fejerMean m hm n f x) atTop (𝓝 L)) :
    ¬ ∃ L : ℂ, Tendsto (fun n ↦ Vilenkin.partialSum m hm n f x) atTop (𝓝 L) :=
  fun ⟨L, hL⟩ ↦ hdiv ⟨L, tendsto_fejerMean_of_tendsto_partialSum m hm f x hL⟩

/-! ### Section 2: General Remark on Finite Unions of Vilenkin Cylinders -/

/-- Explicit Dirichlet-kernel formula `\eqref{1dn}` (`main.tex` L318) for the indicator of any
Vilenkin cylinder `I_n(y) = Vilenkin.cylinder m n y`:
`χ_{I_n(y)}(x) = D_{M_n}(x - y) / M_n`. -/
theorem indicator_cylinder_eq_dirichletKernel {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (x y : Vilenkin.Group m) :
    (Vilenkin.cylinder m n y).indicator (fun _ ↦ (1 : ℂ)) x =
      Vilenkin.dirichletKernel m (Vilenkin.radix m n) (x - y) / (Vilenkin.radix m n : ℂ) := by
  have hm_pos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by decide) (hm k)
  have hM_ne : (Vilenkin.radix m n : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Vilenkin.radix_ne_zero hm_pos n)
  rw [Vilenkin.dirichletKernel_radix hm n (x - y)]
  have hmem : x - y ∈ Vilenkin.zeroCylinder m n ↔ x ∈ Vilenkin.cylinder m n y :=
    (Vilenkin.mem_cylinder_iff_sub_mem_zeroCylinder).symm
  by_cases hx : x ∈ Vilenkin.cylinder m n y
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.2 hx), div_self hM_ne]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.1 hx), zero_div]

/-- Explicit Vilenkin polynomial expansion of the indicator function of `Vilenkin.cylinder m n y`
using `\eqref{vil}` (`main.tex` L318–319). -/
theorem indicator_cylinder_eq_sum_vilenkinFun {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ)
    (x y : Vilenkin.Group m) :
    (Vilenkin.cylinder m n y).indicator (fun _ ↦ (1 : ℂ)) x =
      ∑ k ∈ Finset.range (Vilenkin.radix m n),
        ((Vilenkin.radix m n : ℂ)⁻¹ * star (Vilenkin.vilenkinFun m k y)) *
          Vilenkin.vilenkinFun m k x := by
  rw [indicator_cylinder_eq_dirichletKernel hm n x y, Vilenkin.dirichletKernel_def,
    div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Vilenkin.vilenkinFun_sub hm k x y]
  ring

/-- General remark (`main.tex` L310–320): for any finite family of Vilenkin cylinders
`(Vilenkin.cylinder m (r i) (y i))_{i ∈ s}` with union `A` and any threshold `N : ℕ`, there exist
`i₀ > N` and coefficients `c : ℕ → ℂ` supported on `[M_N, M_{i₀})` such that
`P = ∑_{k = M_N}^{M_{i₀}-1} c_k ψ_k` has modulus `1` on `A`, vanishes off `A`, satisfies
`‖c_k‖ ≤ μ(A).toReal`, and satisfies `∫ ‖P‖^p dμ = μ(A).toReal` for every `p > 0`. -/
theorem exists_vilenkinPoly_general_remark {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {ι : Type*}
    (s : Finset ι) (r : ι → ℕ) (y : ι → Vilenkin.Group m) (N : ℕ) :
    ∃ (i₀ : ℕ) (c : ℕ → ℂ),
      N < i₀ ∧
      (∀ k, k ∉ Finset.Ico (Vilenkin.radix m N) (Vilenkin.radix m i₀) → c k = 0) ∧
      (∀ k, ‖c k‖ ≤ (Vilenkin.haarMeasure m hm
        (⋃ i ∈ s, Vilenkin.cylinder m (r i) (y i))).toReal) ∧
      (∀ x ∈ (⋃ i ∈ s, Vilenkin.cylinder m (r i) (y i)),
        ‖∑ k ∈ Finset.Ico (Vilenkin.radix m N) (Vilenkin.radix m i₀),
          c k * Vilenkin.vilenkinFun m k x‖ = 1) ∧
      (∀ x ∉ (⋃ i ∈ s, Vilenkin.cylinder m (r i) (y i)),
        (∑ k ∈ Finset.Ico (Vilenkin.radix m N) (Vilenkin.radix m i₀),
          c k * Vilenkin.vilenkinFun m k x) = 0) ∧
      (∀ {p : ℝ}, 0 < p →
        ∫ x, ‖∑ k ∈ Finset.Ico (Vilenkin.radix m N) (Vilenkin.radix m i₀),
          c k * Vilenkin.vilenkinFun m k x‖ ^ p ∂(Vilenkin.haarMeasure m hm) =
          (Vilenkin.haarMeasure m hm (⋃ i ∈ s, Vilenkin.cylinder m (r i) (y i))).toReal) := by
  classical
  let μ := Vilenkin.haarMeasure m hm
  let A : Set (Vilenkin.Group m) := ⋃ i ∈ s, Vilenkin.cylinder m (r i) (y i)
  have hm_pos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by decide) (hm k)
  let t : ℕ := max N (s.sup r)
  let i₀ : ℕ := t + 1
  have hN_le_t : N ≤ t := le_max_left N _
  have hr_le_t : ∀ i ∈ s, r i ≤ t := fun i hi ↦ (Finset.le_sup hi).trans (le_max_right _ _)
  let χ : Vilenkin.Group m → ℂ := A.indicator fun _ ↦ (1 : ℂ)
  have hA_meas : MeasurableSet A :=
    Finset.measurableSet_biUnion s fun i _ ↦ Vilenkin.measurableSet_cylinder m (r i) (y i)
  have hχ_dep : DependsOn χ (Finset.range t) := by
    intro x z hxz
    have hmem : x ∈ A ↔ z ∈ A := by
      simp only [A, Set.mem_iUnion, exists_prop, Vilenkin.mem_cylinder_iff]
      constructor <;> rintro ⟨i, his, hi⟩ <;> refine ⟨i, his, fun k hk ↦ ?_⟩
      · have hkt : k ∈ (Finset.range t : Set ℕ) :=
          Finset.mem_coe.2 (Finset.mem_range.2 (hk.trans_le (hr_le_t i his)))
        rw [← hxz k hkt]
        exact hi k hk
      · have hkt : k ∈ (Finset.range t : Set ℕ) :=
          Finset.mem_coe.2 (Finset.mem_range.2 (hk.trans_le (hr_le_t i his)))
        rw [hxz k hkt]
        exact hi k hk
    by_cases hx : x ∈ A
    · rw [show χ x = 1 from Set.indicator_of_mem hx _,
        show χ z = 1 from Set.indicator_of_mem (hmem.1 hx) _]
    · rw [show χ x = 0 from Set.indicator_of_notMem hx _,
        show χ z = 0 from Set.indicator_of_notMem (mt hmem.2 hx) _]
  have hχ_int : Integrable χ μ := Vilenkin.integrable_of_dependsOn_range hm hχ_dep
  have hχ_partial : ∀ x : Vilenkin.Group m,
      Vilenkin.partialSum m hm (Vilenkin.radix m t) χ x = χ x := by
    intro x
    rw [Vilenkin.partialSum_radix_eq_setAverage hm t hχ_int x]
    have heq : Set.EqOn χ (fun _ ↦ χ x) (Vilenkin.cylinder m t x) := fun z hz ↦
      hχ_dep fun k hk ↦
        (Vilenkin.mem_cylinder_iff.1 hz k (Finset.mem_range.1 (Finset.mem_coe.1 hk)))
    rw [setIntegral_congr_fun (Vilenkin.measurableSet_cylinder m t x) heq, setIntegral_const,
      Measure.real, Vilenkin.haarMeasure_cylinder hm t x, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
    have hM_ne : (Vilenkin.radix m t : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Vilenkin.radix_ne_zero hm_pos t)
    rw [← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul]
  let c : ℕ → ℂ := fun k ↦
    if k ∈ Finset.Ico (Vilenkin.radix m t) (2 * Vilenkin.radix m t) then
      Vilenkin.fourierCoeff m hm χ (k - Vilenkin.radix m t)
    else 0
  have hMt_ge : Vilenkin.radix m N ≤ Vilenkin.radix m t :=
    Vilenkin.radix_le_radix hm_pos hN_le_t
  have h2Mt_le : 2 * Vilenkin.radix m t ≤ Vilenkin.radix m i₀ := by
    change 2 * Vilenkin.radix m t ≤ m t * Vilenkin.radix m t
    exact Nat.mul_le_mul_right _ (hm t)
  have hsub : Finset.Ico (Vilenkin.radix m t) (2 * Vilenkin.radix m t) ⊆
      Finset.Ico (Vilenkin.radix m N) (Vilenkin.radix m i₀) := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk ⊢
    exact ⟨hMt_ge.trans hk.1, hk.2.trans_le h2Mt_le⟩
  have hP_eq : ∀ x : Vilenkin.Group m,
      (∑ k ∈ Finset.Ico (Vilenkin.radix m N) (Vilenkin.radix m i₀),
        c k * Vilenkin.vilenkinFun m k x) =
      χ x * Vilenkin.vilenkinFun m (Vilenkin.radix m t) x := by
    intro x
    have hsum1 :
        ∑ k ∈ Finset.Ico (Vilenkin.radix m N) (Vilenkin.radix m i₀),
          c k * Vilenkin.vilenkinFun m k x =
        ∑ k ∈ Finset.Ico (Vilenkin.radix m t) (2 * Vilenkin.radix m t),
          Vilenkin.fourierCoeff m hm χ (k - Vilenkin.radix m t) *
            Vilenkin.vilenkinFun m k x := by
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        dsimp only [c]
        rw [ite_eq_left hk]
      · intro k _ hknot
        dsimp only [c]
        rw [ite_eq_right hknot, zero_mul]
    have hsum2 :
        ∑ k ∈ Finset.Ico (Vilenkin.radix m t) (2 * Vilenkin.radix m t),
          Vilenkin.fourierCoeff m hm χ (k - Vilenkin.radix m t) *
            Vilenkin.vilenkinFun m k x =
        ∑ u ∈ Finset.range (Vilenkin.radix m t),
          Vilenkin.fourierCoeff m hm χ u *
            (Vilenkin.vilenkinFun m (Vilenkin.radix m t) x *
              Vilenkin.vilenkinFun m u x) := by
      refine Finset.sum_bij (fun k _ ↦ k - Vilenkin.radix m t) (fun k hk ↦ ?_)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_) (fun u hu ↦ ?_) (fun k hk ↦ ?_)
      · rw [Finset.mem_Ico] at hk
        rw [Finset.mem_range]
        omega
      · rw [Finset.mem_Ico] at hk₁ hk₂
        omega
      · rw [Finset.mem_range] at hu
        refine ⟨u + Vilenkin.radix m t, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
      · rw [Finset.mem_Ico] at hk
        have hlt : k - Vilenkin.radix m t < Vilenkin.radix m t := by omega
        have heq : Vilenkin.radix m t + (k - Vilenkin.radix m t) = k := by omega
        rw [← vilenkinFun_radix_add hm hlt x, heq]
    rw [hsum1, hsum2, ← hχ_partial x, Vilenkin.partialSum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  have hnorm_int : (∫ x, ‖χ x‖ ∂μ) = (μ A).toReal := by
    have hpt : (fun x ↦ ‖χ x‖) = A.indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      by_cases hx : x ∈ A <;> simp [χ, hx]
    rw [hpt, integral_indicator_const (1 : ℝ) hA_meas, Measure.real, smul_eq_mul, mul_one]
  refine ⟨i₀, c, Nat.lt_succ_of_le hN_le_t, fun k hk ↦ ?_, fun k ↦ ?_, fun x hx ↦ ?_,
      fun x hx ↦ ?_, fun {p} hp ↦ ?_⟩
  · by_cases hmem : k ∈ Finset.Ico (Vilenkin.radix m t) (2 * Vilenkin.radix m t)
    · exact absurd (hsub hmem) hk
    · dsimp only [c]
      rw [ite_eq_right hmem]
  · dsimp only [c]
    split_ifs
    · exact (Vilenkin.norm_fourierCoeff_le m hm χ _).trans hnorm_int.le
    · rw [norm_zero]
      exact ENNReal.toReal_nonneg
  · rw [hP_eq x, norm_mul, Vilenkin.norm_vilenkinFun, mul_one]
    have hxA : x ∈ A := hx
    simp [χ, hxA]
  · rw [hP_eq x, show χ x = 0 from Set.indicator_of_notMem hx _, zero_mul]
  · have hpt : (fun x ↦ ‖∑ k ∈ Finset.Ico (Vilenkin.radix m N) (Vilenkin.radix m i₀),
        c k * Vilenkin.vilenkinFun m k x‖ ^ p) = A.indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      rw [hP_eq x, norm_mul, Vilenkin.norm_vilenkinFun, mul_one]
      by_cases hx : x ∈ A
      · simp [χ, hx, Real.one_rpow]
      · simp [χ, hx, Real.zero_rpow hp.ne']
    rw [hpt, integral_indicator_const (1 : ℝ) hA_meas, Measure.real, smul_eq_mul, mul_one]

end Papers.arxiv_2311_13780
